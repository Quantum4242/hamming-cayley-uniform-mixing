import WalshPermutationThreeRows
import WalshPermutationLaw
import SwitchClockLogic

/-! Three analytically sufficient row patterns for all-time locking of
actual exponent-four Cayley probability laws. The incidence theorem
that every even multiplicity graph has one of these patterns is separate. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace NaturalClock

def walshThreeRowCase (S:Finset (V 4 3)) : Prop :=
    (∃ a b:Bit 3, a≠b ∧ (∀ p,walshCoeff S a p=0) ∧ (∀ p,walshCoeff S b p=0)) ∨
    (∃ a b p:Bit 3, ∃ B:ℤ, a≠b ∧ p≠0 ∧ (∀ q,walshCoeff S a q=0) ∧
      (B=2∨B= -2) ∧ (∀ q,walshCoeff S b q=if q=p then B else 0)) ∨
    ((∀ p:Bit 3,walshCoeff S 0 p=if p=0 then 0 else 2) ∧
      ∀ a:Bit 3,a≠0→∃ p:Bit 3,∃ B:ℤ,p≠0∧(B=2∨B= -2)∧
        (∀ q,walshCoeff S a q=if q=p then B else 0))

def walshThreeCost (S:Finset (V 4 3)) (t:ℝ) : ℝ :=
    (8:ℝ)*(∑ y:Bit 3,cayleyProb S t (-walshJoin 0 y))-1

theorem walsh_three_cost_lock (S:Finset (V 4 3)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (hc:walshThreeRowCase S) (t:ℝ) :
    0≤walshThreeCost S t ∧ (walshThreeCost S t=0 → Real.cos (4*t)=0) := by
  have he : walshThreeCost S t=
      (∑ a:Bit 3,‖walshHigh (SwitchCorrelation.physicalPhase ch S t) a 0‖^2)-1 := by
    unfold walshThreeCost
    have hh:=walsh_physical_marginal S h0 hs t 0
    norm_num at hh
    rw [hh]
  rw [he]
  rcases hc with ⟨a,b,hab,ha,hb⟩|⟨a,b,p,B,hab,hp0,ha,hB,hp⟩|⟨hz,hr⟩
  · have h:=walsh_two_empty_rows S hs t a b hab ha hb
    constructor
    · linarith
    · intro h'; linarith
  · have hh:=walsh_empty_and_singleton S hs t a b p hab hp0 ha B hB hp
    constructor
    · linarith [sq_nonneg (Real.cos (4*t))]
    · intro he'
      by_contra hn
      linarith [sq_pos_of_ne_zero hn]
  · rw [walsh_all_singleton_rows S hs t hz hr]
    exact ⟨evenRowCost_nonnegative t,(evenRowCost_zero t).mp⟩

theorem walsh_three_forces_eighth (S:Finset (V 4 3)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (hc:walshThreeRowCase S) (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (h:∀ g:V 4 3,(∫ t,cayleyProb S t g ∂μ)=(Fintype.card (V 4 3):ℝ)⁻¹) :
    ∀ᵐ t ∂μ,∃ k:ℤ,t=walshClock 1 k := by
  classical
  have hb (x:V 4 3) : (∑ y:V 4 3,ch x y)=if x=0 then (Fintype.card (V 4 3):ℂ) else 0 := by
    rw [vector_sum]; norm_num [ZMod.card]
  have hi (y:Bit 3) : Integrable (fun t=>cayleyProb S t (-walshJoin 0 y)) μ :=
    by
      have hp : Continuous (fun t=>cayleyProb S t (-walshJoin 0 y)) := by
        unfold cayleyProb
        simp_rw [ordinary_cayley_adj S h0 hs,CayleyPhysical.evolution_entry (W:=V 4 3) ch ch_add_right ch_symm ch_neg hb ]
        fun_prop
      refine Integrable.of_bound hp.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t=>?_ )
      have hm := RelationKernel.cayley_mass S hs t 0
      have hn (g:V 4 3): 0≤cayleyProb S t g := sq_nonneg _
      have hm' : ∑ g:V 4 3,cayleyProb S t g=1 := by
        simp_rw [cayleyProb,ordinary_cayley_adj S h0 hs,← Complex.normSq_eq_norm_sq]; exact hm
      rw [Real.norm_of_nonneg (hn _),←hm']
      exact Finset.single_le_sum (fun x _=>hn x) (mem_univ _)
  have hsums : Integrable (fun t=>(∑ y:Bit 3,cayleyProb S t (-walshJoin 0 y))) μ :=
    integrable_finsetSum _ (fun y _=>hi y)
  have hcost : Integrable (walshThreeCost S) μ :=
    (hsums.const_mul 8).sub (integrable_const _)
  have hz : (∫ t,walshThreeCost S t ∂μ)=0 := by
    unfold walshThreeCost
    rw [integral_sub (hsums.const_mul _) (integrable_const _),integral_const_mul,
      integral_finsetSum _ (fun y _=>hi y)]
    simp_rw [h]
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    simp [ZMod.card]
    norm_num
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun t=>(walsh_three_cost_lock S h0 hs hc t).1) hcost).mp hz] with t ht
  have hcos := (walsh_three_cost_lock S h0 hs hc t).2 ht
  have hl : SwitchClockLogic.locked t := by
    unfold SwitchClockLogic.locked
    rw [show 8*t=2*(4*t) by ring,Real.cos_two_mul,hcos]
    norm_num
  obtain ⟨k,hk⟩ := (SwitchClockLogic.locked_iff_eighth t).mp hl
  exact ⟨k,by norm_num [walshClock]; exact hk⟩

#print axioms walsh_three_cost_lock
#print axioms walsh_three_forces_eighth
end NaturalClock
