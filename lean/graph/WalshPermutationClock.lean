import WalshPermutationGraph

/-! Exact dyadic-time permutation test, with no row-independence assumption. -/
noncomputable section
open Finset BentFourier BentCayleyBridge
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 600000

def walshClock (r:ℕ) (k:ℤ) : ℝ := (2*(k:ℝ)+1)*Real.pi/(4*2^r)

def walshMap {d:ℕ} (n:Bit d→Bit d→ℤ) (a:Bit d) : Bit d :=
  ∑ p:Bit d,(n a p:ZMod 2) • p

theorem walsh_dot_sum {d:ℕ} {α:Type*} (s:Finset α) (x:α→Bit d) (h:Bit d) :
    dot (∑ p∈s,x p) h=∑ p∈s,dot (x p) h := by
  unfold dot
  simp_rw [Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem walsh_dot_smul {d:ℕ} (a h:Bit d) (k:ZMod 2) :
    dot (k • a) h=k*dot a h := by
  unfold dot
  simp_rw [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem walsh_neg_one_int (n:ℤ) :
    (-1:ℂ)^n=(bsign (n:ZMod 2):ℂ) := by
  rw [neg_one_zpow_eq_ite]
  by_cases h:(n:ZMod 2)=0
  · simp [bsign,h,ZMod.intCast_eq_zero_iff_even.mp h]
  · have hh : ¬ Even n := fun he=>h (ZMod.intCast_eq_zero_iff_even.mpr he)
    simp [bsign,h,hh]

theorem walsh_clock_phase_scalar {d:ℕ} (r:ℕ) (k n:ℤ) (p h:Bit d) :
    Complex.exp (Complex.I * (walshClock r k:ℂ) *
      (2*((2:ℤ)^r*n:ℤ):ℂ)*(ch p h-1)) = ch ((n:ZMod 2) • p) h := by
  rw [walshBinary_cast p h,walshBinary_cast ((n:ZMod 2) • p) h,walsh_dot_smul]
  by_cases he:dot p h=0
  · norm_num [bsign,he]
  · have ho : dot p h=1 := by
      generalize dot p h=z at *
      fin_cases z
      · exfalso; exact he rfl
      · rfl
    rw [ho,mul_one]
    simp only [bsign,one_ne_zero,ite_false,Int.cast_neg,Int.cast_one]
    have hc : Complex.I * (walshClock r k:ℂ) * (2*(((2:ℤ)^r*n:ℤ):ℂ)) * (-1-1) =
        (((-(2*k+1)*n:ℤ):ℂ))*((Real.pi:ℂ)*Complex.I) := by
      unfold walshClock
      push_cast
      field_simp
      ring
    rw [hc,Complex.exp_int_mul,Complex.exp_pi_mul_I,walsh_neg_one_int]
    have hh : (((-(2*k+1)*n:ℤ):ZMod 2))=(n:ZMod 2) := by
      push_cast
      rw [show (2:ZMod 2)=0 by decide]
      simp [show (-1:ZMod 2)=1 by decide]
    rw [hh]; rfl

theorem walsh_graph_clock_phase {d:ℕ} (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S)
    (r:ℕ) (k:ℤ) (n:Bit d→Bit d→ℤ)
    (hn:∀ a p,walshCoeff S a p=(2:ℤ)^r*n a p) (a h:Bit d) :
    SwitchCorrelation.physicalPhase ch S (walshClock r k) (walshJoin a h)=
      SwitchCorrelation.physicalPhase ch S (walshClock r k) (walshJoin a 0)*ch (walshMap n a) h := by
  classical
  unfold SwitchCorrelation.physicalPhase
  rw [walsh_lam S hs a h,walsh_lam S hs a 0]
  have hb (p:Bit d) : ch p 0=1 := by simp [ch]
  simp_rw [hb,mul_one]
  rw [show (∑ r'∈involReps S,ch (walshLift a) r'.val)+
      2*∑ p:Bit d,(walshCoeff S a p:ℂ)*ch p h=
      (∑ r'∈involReps S,ch (walshLift a) r'.val)+2*∑ p:Bit d,(walshCoeff S a p:ℂ)+
      ∑ p:Bit d,2*(walshCoeff S a p:ℂ)*(ch p h-1) by
      simp_rw [mul_assoc (2:ℂ),Finset.mul_sum,mul_sub,mul_one,Finset.sum_sub_distrib]; ring]
  rw [mul_add,Complex.exp_add]
  congr 1
  rw [Finset.mul_sum,Complex.exp_sum]
  have hf (p:Bit d) : Complex.exp (Complex.I * ↑(walshClock r k) *
      (2 * ↑(walshCoeff S a p) * (ch p h - 1))) = ch ((n a p:ZMod 2) • p) h := by
    rw [hn,←mul_assoc,walsh_clock_phase_scalar]
  simp_rw [hf]
  rw [walshMap]
  have hs' (s:Finset (Bit d)) :
      (∏ p∈s,ch ((n a p:ZMod 2) • p) h)=ch (∑ p∈s,(n a p:ZMod 2) • p) h := by
    induction s using Finset.induction_on with
    | empty => simp [ch]
    | insert p s hp ih => rw [Finset.prod_insert hp,Finset.sum_insert hp,ih,ch_add_left]
  exact hs' univ

theorem walsh_graph_dyadic_classification {d:ℕ} (S:Finset (V 4 d))
    (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (r:ℕ) (k:ℤ) (n:Bit d→Bit d→ℤ)
    (hn:∀ a p,walshCoeff S a p=(2:ℤ)^r*n a p) :
    (∀ i j:V 4 d, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 d))).adjMatrix ℂ) (walshClock r k) i j‖^2
       =(Fintype.card (V 4 d):ℝ)⁻¹) ↔ Function.Bijective (walshMap n) :=
  walsh_ordinary_permutation S h0 hs _ _ (walsh_graph_clock_phase S hs r k n hn)

#print axioms walsh_dot_sum
#print axioms walsh_dot_smul
#print axioms walsh_clock_phase_scalar
#print axioms walsh_graph_clock_phase
#print axioms walsh_graph_dyadic_classification
end NaturalClock
