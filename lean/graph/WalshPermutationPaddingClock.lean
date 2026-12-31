import WalshPermutationPadding
import WalshPermutationClock

/-! Full-fibre completion preserves every dyadic permutation clock.
For deeper dimensions the entire physical phase is unchanged. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 600000

theorem full_fiber_clock_scalar {d:ℕ} (r:ℕ) (k:ℤ) (hd:r+2≤d) (p h:Bit d) :
    Complex.exp (Complex.I*(walshClock r k:ℂ)*(2:ℂ)^d*ch h p)=
      Complex.exp (Complex.I*(walshClock r k:ℂ)*(2:ℂ)^d) := by
  obtain ⟨s,hs⟩:=Nat.exists_eq_add_of_le hd
  let n:ℤ := (2*k+1)*(2:ℤ)^s
  have he : Complex.I*(walshClock r k:ℂ)*(2:ℂ)^d=
      (n:ℂ)*((Real.pi:ℂ)*Complex.I) := by
    unfold walshClock n
    rw [hs,pow_add,pow_add]
    push_cast
    field_simp
    ring
  rw [he]
  rcases walsh_binary_pm h p with hh|hh
  · rw [hh,mul_one]
  · rw [hh,show (n:ℂ)*((Real.pi:ℂ)*Complex.I)*(-1)=((-n:ℤ):ℂ)*((Real.pi:ℂ)*Complex.I) by push_cast;ring]
    rw [Complex.exp_int_mul,Complex.exp_int_mul,Complex.exp_pi_mul_I]
    rw [walsh_neg_one_int,walsh_neg_one_int]
    have hn : ((-n:ℤ):ZMod 2)=(n:ZMod 2) := by
      push_cast
      generalize (n:ZMod 2)=z
      fin_cases z <;> rfl
    rw [hn]

theorem full_fiber_deeper_clock {d:ℕ} (r:ℕ) (k:ℤ) (hd:r+3≤d) :
    Complex.exp (Complex.I*(walshClock r k:ℂ)*(2:ℂ)^d)=1 := by
  obtain ⟨s,hs⟩:=Nat.exists_eq_add_of_le hd
  let n:ℤ := 2*((2*k+1)*(2:ℤ)^s)
  have he : Complex.I*(walshClock r k:ℂ)*(2:ℂ)^d=
      (n:ℂ)*((Real.pi:ℂ)*Complex.I) := by
    unfold walshClock n
    rw [hs,pow_add,pow_add]
    push_cast
    field_simp
    ring
  rw [he,Complex.exp_int_mul,Complex.exp_pi_mul_I,walsh_neg_one_int]
  have hn : (n:ZMod 2)=0 := by
    unfold n
    push_cast
    rw [show (2:ZMod 2)=0 by decide,zero_mul]
  simp [hn,bsign]

def padPhase {d:ℕ} (S:Finset (V 4 d)) (r:ℕ) (k:ℤ) (a:Bit d) : ℂ :=
    if a=0 then (Complex.exp (Complex.I*(walshClock r k:ℂ)*(2:ℂ)^d))^(missingParity S).card else 1

theorem completedParity_dyadic_phase {d:ℕ} (S:Finset (V 4 d)) (r:ℕ) (k:ℤ) (hd:r+2≤d)
    (a h:Bit d) :
    SwitchCorrelation.physicalPhase ch (completedParity S) (walshClock r k) (walshJoin a h)=
      SwitchCorrelation.physicalPhase ch S (walshClock r k) (walshJoin a h)*padPhase S r k a := by
  classical
  by_cases ha:a=0
  · subst a
    unfold SwitchCorrelation.physicalPhase padPhase
    rw [completedParity_lam]
    simp only [ite_true]
    rw [mul_add,Complex.exp_add]
    congr 1
    rw [Finset.mul_sum,Complex.exp_sum]
    simp_rw [←mul_assoc,full_fiber_clock_scalar r k hd]
    exact Finset.prod_const _
  · rw [completedParity_high_nonzero S a h ha,padPhase,if_neg ha,mul_one]

theorem completedParity_preserves_permutation {d:ℕ} (S:Finset (V 4 d))
    (h0:0∉S) (hs:∀ x∈S,-x∈S) (r:ℕ) (k:ℤ) (hd:r+2≤d)
    (F:Bit d→Bit d)
    (hphase:∀ a h,SwitchCorrelation.physicalPhase ch S (walshClock r k) (walshJoin a h)=
      SwitchCorrelation.physicalPhase ch S (walshClock r k) (walshJoin a 0)*ch (F a) h) :
    (∀ i j:V 4 d, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(completedParity S):Set (V 4 d))).adjMatrix ℂ)
      (walshClock r k) i j‖^2=(Fintype.card (V 4 d):ℝ)⁻¹) ↔ Function.Bijective F := by
  refine walsh_ordinary_permutation (completedParity S) (completedParity_zero_free S h0)
    (completedParity_symm S hs) _ F ?_
  intro a h
  rw [completedParity_dyadic_phase S r k hd a h,hphase a h,
    completedParity_dyadic_phase S r k hd a 0]
  ring

theorem completedParity_deeper_phase_eq {d:ℕ} (S:Finset (V 4 d)) (r:ℕ) (k:ℤ) (hd:r+3≤d)
    (x:V 4 d) :
    SwitchCorrelation.physicalPhase ch (completedParity S) (walshClock r k) x=
      SwitchCorrelation.physicalPhase ch S (walshClock r k) x := by
  obtain ⟨p,rfl⟩:=(walshJoinEquiv d).surjective x
  change SwitchCorrelation.physicalPhase ch (completedParity S) (walshClock r k) (walshJoin p.1 p.2) = SwitchCorrelation.physicalPhase ch S (walshClock r k) (walshJoin p.1 p.2)
  rw [completedParity_dyadic_phase S r k (by omega : r+2≤d)]
  unfold padPhase
  simp [full_fiber_deeper_clock r k hd]

theorem completedParity_deeper_ium_iff {d:ℕ} (S:Finset (V 4 d))
    (h0:0∉S) (hs:∀ x∈S,-x∈S) (r:ℕ) (k:ℤ) (hd:r+3≤d) :
    (∀ i j:V 4 d, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(completedParity S):Set (V 4 d))).adjMatrix ℂ)
      (walshClock r k) i j‖^2=(Fintype.card (V 4 d):ℝ)⁻¹) ↔
    (∀ i j:V 4 d, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 d))).adjMatrix ℂ)
      (walshClock r k) i j‖^2=(Fintype.card (V 4 d):ℝ)⁻¹) := by
  have hb (x:V 4 d) : (∑ y:V 4 d,ch x y)=if x=0 then (Fintype.card (V 4 d):ℂ) else 0 := by
    rw [vector_sum]; simp [ZMod.card]
  rw [ordinary_uniform_iff_fourier (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit hb
      (completedParity S) (walshClock r k) (SwitchCorrelation.physicalPhase ch S (walshClock r k))
      (completedParity_deeper_phase_eq S r k hd) (completedParity_zero_free S h0) (completedParity_symm S hs),
    ordinary_uniform_iff_fourier (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit hb
      S (walshClock r k) (SwitchCorrelation.physicalPhase ch S (walshClock r k)) (fun _=>rfl) h0 hs]

#print axioms full_fiber_clock_scalar
#print axioms full_fiber_deeper_clock
#print axioms completedParity_dyadic_phase
#print axioms completedParity_preserves_permutation
#print axioms completedParity_deeper_phase_eq
#print axioms completedParity_deeper_ium_iff
end NaturalClock
