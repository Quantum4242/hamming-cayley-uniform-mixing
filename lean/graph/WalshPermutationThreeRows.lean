import WalshPermutationRows

/-! The full-occupation row and the all-time nonnegative locking alternatives
in dimension three. Input conditions concern actual coefficient rows. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 600000

theorem walsh_three_zero_high (S:Finset (V 4 3)) (hs:∀ x∈S,-x∈S)
    (t:ℝ) (hzero:∀ p:Bit 3,walshCoeff S 0 p=if p=0 then 0 else 2) :
    ‖walshHigh (SwitchCorrelation.physicalPhase ch S t) 0 0‖^2 =
      ‖((Complex.exp (↑(28*t)*Complex.I)+7*Complex.exp (↑(-4*t)*Complex.I))/8:ℂ)‖^2 := by
  classical
  let D:ℂ := ∑ r∈involReps S,ch (walshLift (0:Bit 3)) r.val
  have hd : D.im=0 := by
    have he : walshLift (0:Bit 3)=0 := rfl
    unfold D
    rw [he]
    simp [ch]
  have he (h:Bit 3) :
    CayleyPhysical.lam ch S (walshJoin 0 h)=D+(if h=0 then 28 else -4) := by
    rw [walsh_lam S hs]
    change _=_
    have hh : (∑ p:Bit 3,(walshCoeff S 0 p:ℂ)*ch p h)=
      2*((∑ p:Bit 3,ch p h)-1) := by
      have hp (p:Bit 3) : ((if p=0 then (0:ℤ) else 2):ℂ)*ch p h=
        2*ch p h-(if p=0 then 2 else 0) := by
        by_cases h0:p=0
        · subst p; simp [ch]
        · simp [h0]
      calc
        _ = ∑ p:Bit 3, (2*ch p h-(if p=0 then 2 else 0)) := by
          apply Finset.sum_congr rfl
          intro p hp'
          rw [hzero]
          by_cases h0:p=0 <;> simpa [h0] using hp p
        _ = _ := by rw [Finset.sum_sub_distrib,←Finset.mul_sum]; simp; ring
    rw [hh]
    simp_rw [ch_symm _ h]
    rw [vector_sum]
    by_cases h0:h=0 <;> norm_num [h0,D]
  have hp (h:Bit 3) : SwitchCorrelation.physicalPhase ch S t (walshJoin 0 h) =
      Complex.exp (Complex.I*(t:ℂ)*D) *
        (if h=0 then Complex.exp (↑(28*t)*Complex.I)
           else Complex.exp (↑(-4*t)*Complex.I)) := by
    unfold SwitchCorrelation.physicalPhase
    rw [he,mul_add,Complex.exp_add]
    congr 1
    by_cases hz:h=0
    · simp [hz]; congr 1; push_cast; ring
    · simp [hz]; congr 1; push_cast; ring
  have hm : (∑ h:Bit 3, if h=0 then Complex.exp (↑(28*t)*Complex.I)
       else Complex.exp (↑(-4*t)*Complex.I)) =
       Complex.exp (↑(28*t)*Complex.I)+7*Complex.exp (↑(-4*t)*Complex.I) := by
    have hcard : Fintype.card (Bit 3)=8 := by simp [ZMod.card]
    rw [←Finset.sum_erase_add _ _ (mem_univ (0:Bit 3))]
    simp only [ite_true]
    have ht : (∑ x∈(univ:Finset (Bit 3)).erase 0,if x=0 then Complex.exp (↑(28*t)*Complex.I)
          else Complex.exp (↑(-4*t)*Complex.I)) =
        ∑ _x∈(univ:Finset (Bit 3)).erase 0,Complex.exp (↑(-4*t)*Complex.I) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [if_neg (Finset.mem_erase.mp hx).1]
    rw [ht,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (mem_univ _),Finset.card_univ,hcard]
    norm_num; ring
  unfold walshHigh
  have hz (h:Bit 3): ch h 0=1 := by simp [ch]
  simp_rw [hz,mul_one,hp,←Finset.mul_sum]
  rw [hm,norm_mul,norm_inv,norm_pow,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,hd]
  ring

theorem walsh_two_empty_rows (S:Finset (V 4 3)) (hs:∀ x∈S,-x∈S)
    (t:ℝ) (a b:Bit 3) (hab:a≠b)
    (ha:∀ p,walshCoeff S a p=0) (hb:∀ p,walshCoeff S b p=0) :
    2≤ ∑ c:Bit 3,‖walshHigh (SwitchCorrelation.physicalPhase ch S t) c 0‖^2 := by
  classical
  let f := fun c:Bit 3 => ‖walshHigh (SwitchCorrelation.physicalPhase ch S t) c 0‖^2
  have he : ∑ c∈({a,b}:Finset (Bit 3)),f c=2 := by
    rw [Finset.sum_pair hab]
    dsimp [f]
    rw [walsh_high_empty S hs t a ha,walsh_high_empty S hs t b hb]
    norm_num
  rw [←he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)

theorem walsh_empty_and_singleton (S:Finset (V 4 3)) (hs:∀ x∈S,-x∈S)
    (t:ℝ) (a b p:Bit 3) (hab:a≠b) (hp0:p≠0) (ha:∀ q,walshCoeff S a q=0)
    (B:ℤ) (hB:B=2 ∨ B= -2) (hp:∀ q,walshCoeff S b q=if q=p then B else 0) :
    1+(Real.cos (4*t))^2≤∑ c:Bit 3,‖walshHigh (SwitchCorrelation.physicalPhase ch S t) c 0‖^2 := by
  classical
  let f := fun c:Bit 3 => ‖walshHigh (SwitchCorrelation.physicalPhase ch S t) c 0‖^2
  have he : ∑ c∈({a,b}:Finset (Bit 3)),f c=1+(Real.cos (4*t))^2 := by
    rw [Finset.sum_pair hab]
    dsimp [f]
    rw [walsh_high_empty S hs t a ha,walsh_singleton_high S hs t b p B hp0 hp]
    rcases hB with h|h <;> rw [h] <;> push_cast
    · rw [show 2*t*2=4*t by ring]
    · rw [show 2*t*(-2)= -(4*t) by ring,Real.cos_neg]
  rw [←he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)

theorem walsh_all_singleton_rows (S:Finset (V 4 3)) (hs:∀ x∈S,-x∈S)
    (t:ℝ) (hzero:∀ p:Bit 3,walshCoeff S 0 p=if p=0 then 0 else 2)
    (hrows:∀ a:Bit 3,a≠0→∃ p:Bit 3,∃ B:ℤ,p≠0∧(B=2∨B= -2)∧
      (∀ q,walshCoeff S a q=if q=p then B else 0)) :
    (∑ c:Bit 3,‖walshHigh (SwitchCorrelation.physicalPhase ch S t) c 0‖^2)-1=evenRowCost t := by
  classical
  let f := fun c:Bit 3 => ‖walshHigh (SwitchCorrelation.physicalPhase ch S t) c 0‖^2
  have hcard : Fintype.card (Bit 3)=8 := by simp [ZMod.card]
  have hh (a:Bit 3) (ha:a≠0) : f a=(Real.cos (4*t))^2 := by
    obtain ⟨p,B,hp0,hB,hp⟩:=hrows a ha
    dsimp [f]
    rw [walsh_singleton_high S hs t a p B hp0 hp]
    rcases hB with h|h <;> rw [h] <;> push_cast
    · rw [show 2*t*2=4*t by ring]
    · rw [show 2*t*(-2)= -(4*t) by ring,Real.cos_neg]
  change (∑ c:Bit 3,f c)-1=_
  rw [←Finset.sum_erase_add _ _ (mem_univ (0:Bit 3))]
  have he : (∑ c∈(univ:Finset (Bit 3)).erase 0,f c)=
      ∑ _c∈(univ:Finset (Bit 3)).erase 0,(Real.cos (4*t))^2 := by
    apply Finset.sum_congr rfl
    intro c hc
    exact hh c (Finset.mem_erase.mp hc).1
  rw [he,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (mem_univ _),Finset.card_univ,hcard]
  dsimp [f]
  rw [walsh_three_zero_high S hs t hzero]
  norm_num
  rw [add_comm]
  simpa using evenRowCost_trig t

#print axioms walsh_three_zero_high
#print axioms walsh_two_empty_rows
#print axioms walsh_empty_and_singleton
#print axioms walsh_all_singleton_rows
end NaturalClock
