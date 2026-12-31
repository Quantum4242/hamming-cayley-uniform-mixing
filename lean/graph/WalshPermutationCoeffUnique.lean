import WalshPermutationBaseThree

/-! Uniqueness of actual parity Fourier coefficients; converts a derived
spectral formula back to the coefficients computed from inverse pairs. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 600000

theorem walshCoeff_zero_direction_general {d:ℕ} (S:Finset (V 4 d)) (a:Bit d) :
    walshCoeff S a 0=0 := by
  unfold walshCoeff
  have he : (pairReps S).filter (fun x=>low x=0)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hl : low x=0 := (Finset.mem_filter.mp hx).2
    have hx':x∈pairReps S := (Finset.mem_filter.mp hx).1
    have ha : x+x=0 := by rw [←double_low,hl,map_zero]
    have hn : -x=x := (eq_neg_of_add_eq_zero_left ha).symm
    have hh := (Finset.mem_filter.mp hx').2
    rw [hn] at hh
    exact (lt_irrefl _) hh
  rw [he]; simp

theorem walsh_row_transform {d:ℕ} (D:ℂ) (C:Bit d→ℤ) (h:Bit d) :
    (∑ p:Bit d,((if p=0 then D else 0)+2*(C p:ℂ))*ch p h) =
      D+2*∑ p:Bit d,(C p:ℂ)*ch p h := by
  classical
  simp_rw [add_mul,Finset.sum_add_distrib,mul_assoc (2:ℂ),←Finset.mul_sum]
  have he : (∑ p:Bit d,(if p=0 then D else 0)*ch p h)=D := by
    rw [Finset.sum_eq_single 0]
    · simp [ch]
    · intro p hp hne; simp [hne]
    · simp
  rw [he]

theorem walsh_coeff_unique {d:ℕ} (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S)
    (a:Bit d) (D:ℂ) (C:Bit d→ℤ) (hc:C 0=0)
    (h:∀ h:Bit d,CayleyPhysical.lam ch S (walshJoin a h)=D+2*∑ p:Bit d,(C p:ℂ)*ch p h) :
    ∀ p,walshCoeff S a p=C p := by
  classical
  let D' : ℂ:=∑ r∈involReps S,ch (walshLift a) r.val
  let U := fun p:Bit d => (if p=0 then D' else 0)+2*(walshCoeff S a p:ℂ)
  let V' := fun p:Bit d => (if p=0 then D else 0)+2*(C p:ℂ)
  have he (h':Bit d): (∑ q:Bit d,U q*ch q h')=∑ q:Bit d,V' q*ch q h' := by
    dsimp [U,V']
    rw [walsh_row_transform,walsh_row_transform,←h h',walsh_lam S hs]
  have hb (u:Bit d) : (∑ y:Bit d,ch u y)=@ite ℂ (u=0) (Classical.propDecidable _) (Fintype.card (Bit d):ℂ) 0 := by
    rw [vector_sum]; by_cases hu:u=0 <;> simp [hu,ZMod.card]
  intro p
  by_cases hp:p=0
  · rw [hp,hc,walshCoeff_zero_direction_general]
  · have hi:=fourier_inversion (G:=Bit d) ch ch_add_left ch_symm hb U p
    have hi':=fourier_inversion (G:=Bit d) ch ch_add_left ch_symm hb V' p
    simp_rw [he] at hi
    have hh := hi.symm.trans hi'
    have hn : (Fintype.card (Bit d):ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    have hu : U p=V' p := mul_left_cancel₀ hn hh
    dsimp [U,V'] at hu
    simp only [if_neg hp,zero_add] at hu
    exact_mod_cast mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) hu

#print axioms walshCoeff_zero_direction_general
#print axioms walsh_row_transform
#print axioms walsh_coeff_unique
end NaturalClock
