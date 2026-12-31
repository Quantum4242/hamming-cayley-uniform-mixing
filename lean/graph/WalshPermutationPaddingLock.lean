import WalshPermutationPaddingClock
import SwitchClockLogic

/-! A nonzero empty row and a nonzero singleton row with coefficient ±2
force eighth-clock support, and survive completion of every absent direction.
This is valid in all dimensions, with actual Borel probability measures. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 600000

def hasEighthWitness {d:ℕ} (S:Finset (V 4 d)) : Prop :=
    ∃ a b p:Bit d,∃ B:ℤ,
      a≠0∧b≠0∧a≠b∧p≠0∧
      (∀ q,walshCoeff S a q=0)∧(B=2∨B= -2)∧
      (∀ q,walshCoeff S b q=if q=p then B else 0)

def parityClockCost {d:ℕ} (S:Finset (V 4 d)) (t:ℝ) : ℝ :=
    (2:ℝ)^d*(∑ y:Bit d,cayleyProb S t (-walshJoin 0 y))-1

theorem completedParity_cost_lower {d:ℕ} (S:Finset (V 4 d))
    (h0:0∉S) (hs:∀ x∈S,-x∈S) (hw:hasEighthWitness S) (t:ℝ) :
    (Real.cos (4*t))^2≤parityClockCost (completedParity S) t := by
  classical
  obtain ⟨a,b,p,B,ha0,hb0,hab,hp0,ha,hB,hb⟩:=hw
  let f := fun c:Bit d=>‖walshHigh (SwitchCorrelation.physicalPhase ch (completedParity S) t) c 0‖^2
  have he : ∑ c∈({a,b}:Finset (Bit d)),f c=1+(Real.cos (4*t))^2 := by
    rw [Finset.sum_pair hab]
    dsimp [f]
    rw [completedParity_marginal_nonzero S a 0 ha0 t,completedParity_marginal_nonzero S b 0 hb0 t,
      walsh_high_empty S hs t a ha,walsh_singleton_high S hs t b p B hp0 hb]
    rcases hB with h|h <;> rw [h] <;> push_cast
    · rw [show 2*t*2=4*t by ring]
    · rw [show 2*t*(-2)= -(4*t) by ring,Real.cos_neg]
  have hle : ∑ c∈({a,b}:Finset (Bit d)),f c≤∑ c:Bit d,f c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  rw [he] at hle
  unfold parityClockCost
  rw [walsh_physical_marginal (completedParity S) (completedParity_zero_free S h0)
    (completedParity_symm S hs)]
  change _≤(∑ c:Bit d,f c)-1
  linarith

theorem walsh_prob_integrable {d:ℕ} (S:Finset (V 4 d)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (μ:Measure ℝ) [IsFiniteMeasure μ] (g:V 4 d) :
    Integrable (fun t=>cayleyProb S t g) μ := by
  classical
  have hb (x:V 4 d) : (∑ y:V 4 d,ch x y)=if x=0 then (Fintype.card (V 4 d):ℂ) else 0 := by
    rw [vector_sum]; simp [ZMod.card]
  have hp : Continuous (fun t=>cayleyProb S t g) := by
    unfold cayleyProb
    simp_rw [ordinary_cayley_adj S h0 hs,CayleyPhysical.evolution_entry (W:=V 4 d)
      ch ch_add_right ch_symm ch_neg hb]
    fun_prop
  refine Integrable.of_bound hp.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t=>?_ )
  have hm := RelationKernel.cayley_mass S hs t 0
  have hn (g:V 4 d): 0≤cayleyProb S t g := sq_nonneg _
  have hm' : ∑ g:V 4 d,cayleyProb S t g=1 := by
    simp_rw [cayleyProb,ordinary_cayley_adj S h0 hs,← Complex.normSq_eq_norm_sq]; exact hm
  rw [Real.norm_of_nonneg (hn _),←hm']
  exact Finset.single_le_sum (fun x _=>hn x) (Finset.mem_univ _)

theorem completedParity_forces_eighth {d:ℕ} (S:Finset (V 4 d))
    (h0:0∉S) (hs:∀ x∈S,-x∈S) (hw:hasEighthWitness S)
    (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (h:∀ g:V 4 d,(∫ t,cayleyProb (completedParity S) t g ∂μ)=(Fintype.card (V 4 d):ℝ)⁻¹) :
    ∀ᵐ t ∂μ,∃ k:ℤ,t=walshClock 1 k := by
  classical
  have hi (y:Bit d) : Integrable (fun t=>cayleyProb (completedParity S) t (-walshJoin 0 y)) μ :=
    walsh_prob_integrable (completedParity S) (completedParity_zero_free S h0)
      (completedParity_symm S hs) μ _
  have hsums : Integrable (fun t=>(∑ y:Bit d,cayleyProb (completedParity S) t (-walshJoin 0 y))) μ :=
    integrable_finsetSum _ (fun y _=>hi y)
  have hcost : Integrable (parityClockCost (completedParity S)) μ :=
    (hsums.const_mul _).sub (integrable_const _)
  have hz : (∫ t,parityClockCost (completedParity S) t ∂μ)=0 := by
    unfold parityClockCost
    rw [integral_sub (hsums.const_mul _) (integrable_const _),integral_const_mul,
      integral_finsetSum _ (fun y _=>hi y)]
    simp_rw [h]
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    simp [ZMod.card]
    have hc: (4:ℝ)^d=((2:ℝ)^d)^2 := by
      rw [←pow_mul,show d*2=2*d by omega,pow_mul]; norm_num
    rw [hc]
    have hne : (2:ℝ)^d≠0 := by positivity
    field_simp; ring
  have hnonneg (t:ℝ) : 0≤parityClockCost (completedParity S) t :=
    (sq_nonneg (Real.cos (4*t))).trans (completedParity_cost_lower S h0 hs hw t)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnonneg hcost).mp hz] with t ht
  have hle := completedParity_cost_lower S h0 hs hw t
  change parityClockCost (completedParity S) t=0 at ht
  rw [ht] at hle
  have hcos : Real.cos (4*t)=0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hl : SwitchClockLogic.locked t := by
    unfold SwitchClockLogic.locked
    rw [show 8*t=2*(4*t) by ring,Real.cos_two_mul,hcos]
    norm_num
  obtain ⟨k,hk⟩ := (SwitchClockLogic.locked_iff_eighth t).mp hl
  exact ⟨k,by norm_num [walshClock]; exact hk⟩

#print axioms completedParity_cost_lower
#print axioms walsh_prob_integrable
#print axioms completedParity_forces_eighth
end NaturalClock
