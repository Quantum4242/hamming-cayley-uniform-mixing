import ThinQuotientEndpoint
import StructuralBorelCore

/-! Independent parity cuts force arbitrary probability laws onto a countable
quarter-period clock, not just finite laws. -/
noncomputable section
open Classical Finset BentFourier MeasureTheory
open scoped BigOperators
namespace ThinQuotient
open NaturalClock SwitchCorrelation RelationKernel

variable {d k:ℕ}

theorem independent_integrable (m:ℕ) (μ:Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (independentObservable m) μ := by
  have hcont : Continuous (independentObservable m) := by unfold independentObservable; fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
  intro t
  rw [Real.norm_of_nonneg (independent_nonneg _ _)]
  unfold independentObservable
  have hle := Real.cos_le_one (2*t)
  have hge := Real.neg_one_le_cos (2*t)
  have hsq : Real.cos (2*t)^2≤1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0≤Real.cos (2*t)+1 by linarith)]
  exact pow_le_one₀ (sq_nonneg _) hsq

theorem independent_borel_law_lock
    (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (h0:0∉connections P I)
    (hs:∀ x∈connections P I,-x∈connections P I)
    (e:TT (M4 d k)) (hne:e.val≠0) (he:∀ r∈I,mixedB e.val r.val=1)
    (hm:(mixedCut P e).Nonempty)
    (h:independentParity (fun j:mixedCut P e=>j.val))
    (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hu:∀ i j, (∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d k))).adjMatrix ℂ) t i j‖^2 ∂μ) =
        1/(Fintype.card (M4 d k):ℝ)) :
    ∀ᵐ t ∂μ,quarter t := by
  have hc:=real_corr_moment mixedB mixed_add mixed_symm mixed_unit mixed_sum
    (connections P I) h0 hs μ (hu 0) e.val hne
  have hr (t:ℝ) : (physicalCorr mixedB (connections P I) t e.val).re =
      (Fintype.card (M4 d k):ℝ)*independentObservable (mixedCut P e).card t := by
    rw [independent_physical_corr P I hp hi hs e he h]
    rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]
  simp_rw [hr,integral_const_mul] at hc
  have hN:(Fintype.card (M4 d k):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hz: (∫ t,independentObservable (mixedCut P e).card t ∂μ)=0 :=
    (mul_eq_zero.mp hc).resolve_left hN
  filter_upwards [(integral_eq_zero_iff_of_nonneg (independent_nonneg _) (independent_integrable _ μ)).mp hz] with t ht
  exact (independent_zero _ (Finset.card_pos.mpr hm) _).mp ht

theorem quarter_countable : ({t:ℝ | quarter t}).Countable := by
  have h : {t:ℝ | quarter t}=Set.range (fun k:ℤ=>(2*(k:ℝ)+1)*Real.pi/4) := by
    ext t
    change quarter t ↔ ∃ k:ℤ, (2*(k:ℝ)+1)*Real.pi/4=t
    rw [quarter_iff_clock]
    exact exists_congr (fun k=>eq_comm)
  rw [h]
  exact Set.countable_range _

theorem no_atomless_quarter (μ:Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : ¬∀ᵐ t ∂μ,quarter t := by
  intro h
  have hn : μ {t:ℝ | quarter t}=0 := quarter_countable.measure_zero μ
  have hc : μ {t:ℝ | quarter t}=1 := by
    have hm : MeasurableSet {t:ℝ | quarter t} := quarter_countable.measurableSet
    have hh := (ae_iff_measure_eq hm.nullMeasurableSet).mp h
    simpa using hh
  rw [hn] at hc
  exact zero_ne_one hc

#print axioms independent_integrable
#print axioms independent_borel_law_lock
#print axioms quarter_countable
#print axioms no_atomless_quarter
end ThinQuotient
