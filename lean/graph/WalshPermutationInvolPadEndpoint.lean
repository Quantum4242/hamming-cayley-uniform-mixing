import WalshPermutationInvolPad

/-! Exact all-time classification remains valid for every involution
choice, not only the zero-involution all-direction family. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel MeasureTheory
open scoped BigOperators
namespace NaturalClock
set_option maxHeartbeats 600000

theorem involAugmentedBlock_cost_lower {b:ℕ} (hb:0<b) (I:Finset (V 4 (b*3)))
    (h0:0∉I) (hI:∀ x∈I,low x=0) (t:ℝ) :
    (Real.cos (4*t))^2≤parityClockCost (involAugmentedBlock b I) t := by
  rw [involAugmentedBlock_cost I h0 hI]
  exact completedParity_cost_lower (baseBlockConn b) (baseBlockConn_zero b)
      (baseBlockConn_symm b) (baseBlock_hasWitness hb) t

theorem walsh_cost_at_uniform {d:ℕ} (S:Finset (V 4 d)) (t:ℝ)
    (h:∀ g:V 4 d,cayleyProb S t g=(Fintype.card (V 4 d):ℝ)⁻¹) :
    parityClockCost S t=0 := by
  unfold parityClockCost
  simp_rw [h,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  simp only [ZMod.card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  have hc: (4:ℝ)^d=((2:ℝ)^d)^2 := by
    calc
      _ = ((2:ℝ)^2)^d := by norm_num
      _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; omega
  rw [hc]
  have hne : (2:ℝ)^d≠0 := by positivity
  field_simp; ring

theorem walsh_cost_integral_at_uniform {d:ℕ} (S:Finset (V 4 d)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (h:∀ g:V 4 d,(∫ t,cayleyProb S t g ∂μ)=(Fintype.card (V 4 d):ℝ)⁻¹) :
    Integrable (parityClockCost S) μ ∧ (∫ t,parityClockCost S t ∂μ)=0 := by
  classical
  have hi (y:Bit d) : Integrable (fun t=>cayleyProb S t (-walshJoin 0 y)) μ :=
    walsh_prob_integrable S h0 hs μ _
  have hsums : Integrable (fun t=>(∑ y:Bit d,cayleyProb S t (-walshJoin 0 y))) μ :=
    integrable_finsetSum _ (fun y _=>hi y)
  refine ⟨(hsums.const_mul _).sub (integrable_const _),?_⟩
  unfold parityClockCost
  rw [integral_sub (hsums.const_mul _) (integrable_const _),integral_const_mul,
    integral_finsetSum _ (fun y _=>hi y)]
  simp_rw [h]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  simp [ZMod.card]
  have hc: (4:ℝ)^d=((2:ℝ)^d)^2 := by
    calc
      _ = ((2:ℝ)^2)^d := by norm_num
      _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; omega
  rw [hc]
  have hne : (2:ℝ)^d≠0 := by positivity
  field_simp; ring

theorem walsh_clock_of_coszero {t:ℝ} (hcos:Real.cos (4*t)=0) :
    ∃ k:ℤ,t=walshClock 1 k := by
  have hl : SwitchClockLogic.locked t := by
    unfold SwitchClockLogic.locked
    rw [show 8*t=2*(4*t) by ring,Real.cos_two_mul,hcos]
    norm_num
  obtain ⟨k,hk⟩ := (SwitchClockLogic.locked_iff_eighth t).mp hl
  exact ⟨k,by norm_num [walshClock]; exact hk⟩

theorem involAugmentedBlock_all_time_ium {b:ℕ} (hb:0<b) (I:Finset (V 4 (b*3)))
    (h0:0∉I) (hI:∀ x∈I,low x=0) (t:ℝ) :
    (∀ i j:V 4 (b*3), ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(involAugmentedBlock b I):Set (V 4 (b*3)))).adjMatrix ℂ)
      t i j‖^2=(Fintype.card (V 4 (b*3)):ℝ)⁻¹) ↔ ∃ k:ℤ,t=walshClock 1 k := by
  constructor
  · intro h
    have hz:=walsh_cost_at_uniform (involAugmentedBlock b I) t (h 0)
    have hh:=involAugmentedBlock_cost_lower hb I h0 hI t
    rw [hz] at hh
    exact walsh_clock_of_coszero (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))
  · rintro ⟨k,rfl⟩
    exact involAugmentedBlock_eighth hb I h0 hI k

theorem involAugmentedBlock_all_borel {b:ℕ} (hb:0<b) (I:Finset (V 4 (b*3)))
    (h0:0∉I) (hI:∀ x∈I,low x=0) (μ:Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ i j:V 4 (b*3),(∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(involAugmentedBlock b I):Set (V 4 (b*3)))).adjMatrix ℂ)
      t i j‖^2 ∂μ)=(Fintype.card (V 4 (b*3)):ℝ)⁻¹) ↔
      (∀ᵐ t ∂μ,∃ k:ℤ,t=walshClock 1 k) := by
  constructor
  · intro h
    obtain ⟨hi,hz⟩ := walsh_cost_integral_at_uniform (involAugmentedBlock b I)
      (involAugmentedBlock_zero I h0) (involAugmentedBlock_symm I hI) μ (h 0)
    have hnonneg (t:ℝ) : 0≤parityClockCost (involAugmentedBlock b I) t :=
      (sq_nonneg _).trans (involAugmentedBlock_cost_lower hb I h0 hI t)
    filter_upwards [(integral_eq_zero_iff_of_nonneg hnonneg hi).mp hz] with t ht
    change parityClockCost (involAugmentedBlock b I) t=0 at ht
    have hh:=involAugmentedBlock_cost_lower hb I h0 hI t
    rw [ht] at hh
    exact walsh_clock_of_coszero (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))
  · intro h i j
    have ha : ∀ᵐ t ∂μ,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(involAugmentedBlock b I):Set (V 4 (b*3)))).adjMatrix ℂ)
      t i j‖^2=(Fintype.card (V 4 (b*3)):ℝ)⁻¹ := by
      filter_upwards [h] with t ht
      exact (involAugmentedBlock_all_time_ium hb I h0 hI t).mpr ht i j
    rw [integral_congr_ae ha,integral_const]; simp

#print axioms involAugmentedBlock_cost_lower
#print axioms walsh_cost_at_uniform
#print axioms walsh_cost_integral_at_uniform
#print axioms walsh_clock_of_coszero
#print axioms involAugmentedBlock_all_time_ium
#print axioms involAugmentedBlock_all_borel
end NaturalClock
