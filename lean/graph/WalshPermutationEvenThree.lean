import WalshPermutationIncidenceGlobal

/-! End-to-end all-real-time and Borel-law classification for every ordinary
exponent-four Cayley graph on three coordinates with even direction counts.
The permutation label uses literal adjacency, not supplied spectral data. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel MeasureTheory
open scoped BigOperators
namespace NaturalClock
set_option maxHeartbeats 500000

def walshEvenMap (S:Finset (V 4 3)) : Bit 3→Bit 3 :=
  walshMap (fun a p=>walshCoeff S a p/2)

theorem walsh_even_div_two (S:Finset (V 4 3)) (he:∀ p,Even (walshMultiplicity S p)) :
    ∀ a p,walshCoeff S a p=(2:ℤ)^1*(walshCoeff S a p/2) := by
  intro a p
  obtain ⟨n,hn⟩ := walsh_even_multiplicity S he a p
  rw [hn,pow_one]
  omega

theorem walsh_three_cost_clock (S:Finset (V 4 3)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (he:∀ p,Even (walshMultiplicity S p)) (t:ℝ)
    (h:∀ g:V 4 3,cayleyProb S t g=(Fintype.card (V 4 3):ℝ)⁻¹) :
    ∃ k:ℤ,t=walshClock 1 k := by
  have hz : walshThreeCost S t=0 := by
    unfold walshThreeCost
    simp_rw [h,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    norm_num [ZMod.card]
  have hcos := (walsh_three_cost_lock S h0 hs (walsh_even_three_row_case S he) t).2 hz
  have hl : SwitchClockLogic.locked t := by
    unfold SwitchClockLogic.locked
    rw [show 8*t=2*(4*t) by ring,Real.cos_two_mul,hcos]
    norm_num
  obtain ⟨k,hk⟩ := (SwitchClockLogic.locked_iff_eighth t).mp hl
  exact ⟨k,by norm_num [walshClock]; exact hk⟩

theorem walsh_even_three_all_time_ium (S:Finset (V 4 3)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (he:∀ p,Even (walshMultiplicity S p)) (t:ℝ) :
    (∀ i j:V 4 3, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 3))).adjMatrix ℂ) t i j‖^2
       =(Fintype.card (V 4 3):ℝ)⁻¹) ↔
       (∃ k:ℤ,t=walshClock 1 k) ∧ Function.Bijective (walshEvenMap S) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩:=walsh_three_cost_clock S h0 hs he t (h 0)
    refine ⟨⟨k,hk⟩,?_⟩
    rw [hk] at h
    exact (walsh_graph_dyadic_classification S h0 hs 1 k _ (walsh_even_div_two S he)).mp h
  · rintro ⟨⟨k,rfl⟩,h⟩
    exact (walsh_graph_dyadic_classification S h0 hs 1 k _ (walsh_even_div_two S he)).mpr h

theorem walsh_even_three_all_borel (S:Finset (V 4 3)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (he:∀ p,Even (walshMultiplicity S p)) (μ:Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ x y:V 4 3,(∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 3))).adjMatrix ℂ) t x y‖^2 ∂μ)
         =(Fintype.card (V 4 3):ℝ)⁻¹) ↔
      (∀ᵐ t ∂μ,∃ k:ℤ,t=walshClock 1 k) ∧ Function.Bijective (walshEvenMap S) := by
  constructor
  · intro h
    have ht := walsh_three_forces_eighth S h0 hs (walsh_even_three_row_case S he) μ (h 0)
    exact ⟨ht,(walsh_dyadic_borel_iff S h0 hs 1 _ (walsh_even_div_two S he) μ ht).mp h⟩
  · intro ⟨ht,h⟩
    exact (walsh_dyadic_borel_iff S h0 hs 1 _ (walsh_even_div_two S he) μ ht).mpr h

theorem walsh_even_three_positive_existence (S:Finset (V 4 3)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (he:∀ p,Even (walshMultiplicity S p)) :
    (∃ t:ℝ,0<t ∧ ∀ i j:V 4 3, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 3))).adjMatrix ℂ) t i j‖^2
       =(Fintype.card (V 4 3):ℝ)⁻¹) ↔
      Function.Bijective (walshEvenMap S) := by
  constructor
  · rintro ⟨t,ht,h⟩; exact ((walsh_even_three_all_time_ium S h0 hs he t).mp h).2
  · intro h
    refine ⟨Real.pi/8,by positivity,?_⟩
    apply (walsh_even_three_all_time_ium S h0 hs he _).mpr
    exact ⟨⟨0,by norm_num [walshClock]⟩,h⟩

theorem walsh_even_three_uam_iff (S:Finset (V 4 3)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (he:∀ p,Even (walshMultiplicity S p)) :
    (∃ μ:Measure ℝ,IsProbabilityMeasure μ ∧
      ∀ x y:V 4 3,(∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 3))).adjMatrix ℂ) t x y‖^2 ∂μ)
         =(Fintype.card (V 4 3):ℝ)⁻¹) ↔ Function.Bijective (walshEvenMap S) := by
  constructor
  · rintro ⟨μ,hμ,h⟩
    letI : IsProbabilityMeasure μ:=hμ
    exact ((walsh_even_three_all_borel S h0 hs he μ).mp h).2
  · intro h
    let μ := Measure.dirac (Real.pi/8)
    refine ⟨μ,inferInstance,?_⟩
    apply (walsh_even_three_all_borel S h0 hs he μ).mpr
    refine ⟨?_,h⟩
    have htime : Real.pi/8=walshClock 1 0 := by norm_num [walshClock]
    change ∀ᵐ t ∂(Measure.dirac (Real.pi/8)), ∃ k:ℤ,t=walshClock 1 k
    rw [ae_dirac_eq]
    exact ⟨0,htime⟩

#print axioms walsh_even_div_two
#print axioms walsh_three_cost_clock
#print axioms walsh_even_three_all_time_ium
#print axioms walsh_even_three_all_borel
#print axioms walsh_even_three_positive_existence
#print axioms walsh_even_three_uam_iff
end NaturalClock
