import WalshPermutationBlockLock

/-! Free involution insertions: any low-zero nonidentity directions may be
added, without changing clock permutations or the parity marginal lock. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 700000

theorem involution_connect_symm {d:ℕ} (I:Finset (V 4 d))
    (hI:∀ x∈I,low x=0) : ∀ x∈I,-x∈I := by
  intro x hx
  have he:x+x=0 := by rw [←double_low,hI x hx,map_zero]
  rwa [(eq_neg_of_add_eq_zero_left he).symm]

theorem involution_disjoint {d:ℕ} (S I:Finset (V 4 d))
    (hS:∀ x∈S,low x≠0) (hI:∀ x∈I,low x=0) : Disjoint S I := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hS x hx (hI x hy)

theorem involution_lam_low {d:ℕ} (I:Finset (V 4 d)) (hI:∀ x∈I,low x=0)
    (a h:Bit d) :
    CayleyPhysical.lam ch I (walshJoin a h)=CayleyPhysical.lam ch I (walshJoin a 0) := by
  unfold CayleyPhysical.lam
  apply Finset.sum_congr rfl
  intro x hx
  rw [walshJoin,ch_add_left,ch_symm (double h),walsh_ch_double,hI x hx]
  have he : walshJoin a 0=walshLift a := by simp [walshJoin]
  rw [he]
  simp [ch]

theorem involution_augmented_phase {d:ℕ} (S I:Finset (V 4 d))
    (hS:∀ x∈S,low x≠0) (hI:∀ x∈I,low x=0) (t:ℝ) (a h:Bit d) :
    SwitchCorrelation.physicalPhase ch (S∪I) t (walshJoin a h)=
      SwitchCorrelation.physicalPhase ch S t (walshJoin a h)*
      SwitchCorrelation.physicalPhase ch I t (walshJoin a 0) := by
  unfold SwitchCorrelation.physicalPhase
  have he : CayleyPhysical.lam ch (S∪I) (walshJoin a h)=
      CayleyPhysical.lam ch S (walshJoin a h)+CayleyPhysical.lam ch I (walshJoin a h) := by
    unfold CayleyPhysical.lam
    rw [Finset.sum_union (involution_disjoint S I hS hI)]
  rw [he,involution_lam_low I hI a h,mul_add,Complex.exp_add]

theorem involution_augmented_high_norm {d:ℕ} (S I:Finset (V 4 d))
    (hS:∀ x∈S,low x≠0) (hI:∀ x∈I,low x=0) (t:ℝ) (a v:Bit d) :
    ‖walshHigh (SwitchCorrelation.physicalPhase ch (S∪I) t) a v‖ =
      ‖walshHigh (SwitchCorrelation.physicalPhase ch S t) a v‖ := by
  unfold walshHigh
  simp_rw [involution_augmented_phase S I hS hI t a]
  have he (h:Bit d) : SwitchCorrelation.physicalPhase ch S t (walshJoin a h)*
      SwitchCorrelation.physicalPhase ch I t (walshJoin a 0)*ch h v =
      (SwitchCorrelation.physicalPhase ch S t (walshJoin a h)*ch h v)*
      SwitchCorrelation.physicalPhase ch I t (walshJoin a 0) := by ring
  simp_rw [he,←Finset.sum_mul,←mul_assoc]
  rw [norm_mul,walsh_phase_unit I (involution_connect_symm I hI),mul_one]

theorem baseBlockConn_no_invol {b:ℕ} : ∀ x∈baseBlockConn b,low x≠0 := by
  intro x hx hzero
  obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hk
  have he : blockRead (low (blockEmbed k s)) k=low s := by
    change low (blockRead (blockEmbed k s) k)=low s
    simp [blockEmbed_read]
  rw [hzero,blockRead_zero] at he
  exact baseEven_no_involutions s hs he.symm

theorem completedBlock_no_invol {b:ℕ} : ∀ x∈completedParity (baseBlockConn b),low x≠0 := by
  intro x hx he
  rcases Finset.mem_union.mp hx with hx|hx
  · exact baseBlockConn_no_invol x hx he
  · obtain ⟨p,hp,hpx⟩:=Finset.mem_biUnion.mp hx
    have hn := (Finset.mem_filter.mp hp).2.1
    have hh := (Finset.mem_filter.mp hpx).2
    exact hn (hh.symm.trans he)

def involAugmentedBlock (b:ℕ) (I:Finset (V 4 (b*3))) : Finset (V 4 (b*3)) :=
  completedParity (baseBlockConn b) ∪ I

theorem involAugmentedBlock_zero {b:ℕ} (I:Finset (V 4 (b*3))) (h0:0∉I) :
    0∉involAugmentedBlock b I := by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · exact completedParity_zero_free _ (baseBlockConn_zero b) h
  · exact h0 h

theorem involAugmentedBlock_symm {b:ℕ} (I:Finset (V 4 (b*3)))
    (hI:∀ x∈I,low x=0) : ∀ x∈involAugmentedBlock b I,-x∈involAugmentedBlock b I := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · exact Finset.mem_union_left _ (completedParity_symm _ (baseBlockConn_symm b) x hx)
  · exact Finset.mem_union_right _ (involution_connect_symm I hI x hx)

theorem involAugmentedBlock_every_direction {b:ℕ} (I:Finset (V 4 (b*3)))
    (p:Bit (b*3)) (hp:p≠0) :
    ∃ x∈involAugmentedBlock b I,low x=p := by
  obtain ⟨x,hx,he⟩:=completedParity_every_nonzero (baseBlockConn b) p hp
  exact ⟨x,Finset.mem_union_left _ hx,he⟩

theorem involAugmentedBlock_eighth {b:ℕ} (hb:0<b) (I:Finset (V 4 (b*3))) (h0:0∉I)
    (hI:∀ x∈I,low x=0) (k:ℤ) :
    ∀ i j:V 4 (b*3), ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(involAugmentedBlock b I):Set (V 4 (b*3)))).adjMatrix ℂ)
      (walshClock 1 k) i j‖^2=(Fintype.card (V 4 (b*3)):ℝ)⁻¹ := by
  have ht : 1+2≤b*3 := by omega
  have hh (a h:Bit (b*3)) :
      SwitchCorrelation.physicalPhase ch (involAugmentedBlock b I) (walshClock 1 k) (walshJoin a h)=
      SwitchCorrelation.physicalPhase ch (involAugmentedBlock b I) (walshClock 1 k) (walshJoin a 0)*
       ch (baseBlockPermutation a) h := by
    unfold involAugmentedBlock
    rw [involution_augmented_phase _ _ completedBlock_no_invol hI,
        involution_augmented_phase _ _ completedBlock_no_invol hI,
        completedParity_dyadic_phase (baseBlockConn b) 1 k ht a h,
        completedParity_dyadic_phase (baseBlockConn b) 1 k ht a 0,
        baseBlock_clock_phase]
    ring
  exact (walsh_ordinary_permutation (involAugmentedBlock b I) (involAugmentedBlock_zero I h0)
    (involAugmentedBlock_symm I hI) _ _ hh).mpr (baseBlockPermutation_bijective b)

theorem involAugmentedBlock_cost {b:ℕ} (I:Finset (V 4 (b*3))) (h0:0∉I)
    (hI:∀ x∈I,low x=0) (t:ℝ) :
    parityClockCost (involAugmentedBlock b I) t=
      parityClockCost (completedParity (baseBlockConn b)) t := by
  unfold parityClockCost
  rw [walsh_physical_marginal (involAugmentedBlock b I) (involAugmentedBlock_zero I h0)
      (involAugmentedBlock_symm I hI),
      walsh_physical_marginal (completedParity (baseBlockConn b))
        (completedParity_zero_free _ (baseBlockConn_zero b))
        (completedParity_symm _ (baseBlockConn_symm b))]
  unfold involAugmentedBlock
  simp_rw [involution_augmented_high_norm _ _ completedBlock_no_invol hI]

#print axioms involution_augmented_phase
#print axioms involution_augmented_high_norm
#print axioms completedBlock_no_invol
#print axioms involAugmentedBlock_zero
#print axioms involAugmentedBlock_symm
#print axioms involAugmentedBlock_every_direction
#print axioms involAugmentedBlock_eighth
#print axioms involAugmentedBlock_cost
end NaturalClock
