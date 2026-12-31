import CrossBlockRandomOnly

/-! Two distinct readout times suffice and one never suffices.
No atomless probability law can realize the exact uniform mixture. -/
noncomputable section
open Finset Classical NaturalClock SwitchCorrelation SwitchProduct SwitchIntegerData SwitchClockLogic RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace CrossBlock
variable {K:Type} [Fintype K] [DecidableEq K] [Nontrivial K]

theorem explicit_two_clock :
    ∀ x y:K→G,
      (‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(explicitConn:Finset (K→G)):Set (K→G))).adjMatrix ℂ) (Real.pi/8) x y‖^2+
       ‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(explicitConn:Finset (K→G)):Set (K→G))).adjMatrix ℂ) (3*Real.pi/8) x y‖^2)/2
        = (Fintype.card (K→G):ℝ)⁻¹ := by
  let S:Finset (K→G):=explicitConn
  have he:=connections_eq S explicit_symm
  have h := EighthClock.retained_sufficient pairB pairB_add pairB_symm pairB_unit pairB_sum exp4_prod
      (pairReps S) (involReps S) (pair_disjoint S) (invol_disjoint S)
      (by rw [he]; exact explicit_symm) (by rw [he]; exact explicit_nonzero)
  rw [he] at h
  apply h
  intro e hne hc
  change pairB e (EighthClock.displacement (pairReps explicitConn) (involReps explicitConn))=1 at hc
  rw [canonical_char] at hc
  change physicalCorr pairB explicitConn (Real.pi/8) e=0
  rw [plus_same_corr _ _ hc,product_uniform_corr]
  · exact (locked_iff_eighth _).mpr ⟨0,by simp⟩
  · exact hne

theorem explicit_no_atomless (μ:Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ¬∀ x y:K→G,(∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(explicitConn:Finset (K→G)):Set (K→G))).adjMatrix ℂ) t x y‖^2 ∂μ)
      =(Fintype.card (K→G):ℝ)⁻¹ := by
  intro h
  have hae:=explicit_borel_locks μ h
  have hc : ({t:ℝ | locked t}).Countable := by
    have he : {t:ℝ | locked t}=Set.range (fun k:ℤ=>(2*(k:ℝ)+1)*Real.pi/8) := by
      ext t
      change locked t ↔ ∃ k:ℤ,(2*(k:ℝ)+1)*Real.pi/8=t
      rw [locked_iff_eighth]
      exact exists_congr (fun k=>eq_comm)
    rw [he]
    exact Set.countable_range _
  have hn : μ ({t:ℝ | locked t})=0 := hc.measure_zero μ
  have hh : μ ({t:ℝ | locked t}) =1 := by
    have hmeas : MeasurableSet ({t:ℝ | locked t}) := hc.measurableSet
    have hh := (ae_iff_measure_eq hmeas.nullMeasurableSet).mp hae
    simpa using hh
  rw [hn] at hh
  exact zero_ne_one hh

#print axioms explicit_two_clock
#print axioms explicit_no_atomless
end CrossBlock
