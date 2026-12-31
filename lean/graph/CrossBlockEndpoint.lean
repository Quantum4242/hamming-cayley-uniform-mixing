import CrossBlockLock

/-! Entire real-time mixing classification on the arbitrarily coupled
switch family, via its true spectrum at one clock and its true involution
translation. This is a semantically literal criterion; it makes no
assumptions on a spectral-phase oracle or a probability law's support. -/
noncomputable section
open Finset Classical NaturalClock SwitchCorrelation SwitchProduct SwitchIntegerData SwitchClockLogic MeasureTheory
open scoped BigOperators ComplexConjugate
namespace CrossBlock
variable {K:Type} [Fintype K] [DecidableEq K] [Nonempty K]

def canonicalShift (J:Finset (K→G)) : K→G :=
 EighthClock.displacement (pairReps (augmented J)) (involReps (augmented J))

theorem exp4_prod (a:K→G) : (a+a)+(a+a)=0 := by
  funext k
  change (a k+a k)+(a k+a k)=0
  exact (show ∀ z:G,(z+z)+(z+z)=0 by decide) (a k)

def MixedAt (J:Finset (K→G)) (t:ℝ) : Prop :=
  ∀ x y:K→G,‖CyclePilotMatrix.evolution
    ((SimpleGraph.addCayley (↑(augmented J):Set (K→G))).adjMatrix ℂ) t x y‖^2 =
      (Fintype.card (K→G):ℝ)⁻¹

def MixedLaw (J:Finset (K→G)) (μ:Measure ℝ) : Prop :=
  ∀ x y:K→G,(∫ t,‖CyclePilotMatrix.evolution
    ((SimpleGraph.addCayley (↑(augmented J):Set (K→G))).adjMatrix ℂ) t x y‖^2 ∂μ) =
      (Fintype.card (K→G):ℝ)⁻¹

theorem augmented_instant_corr_iff (J:Finset (K→G)) (h0:0∉J)
    (hJ:∀ s∈J,s+s=0) (t:ℝ) :
    MixedAt J t ↔ ∀ e:K→G,e≠0 → physicalCorr pairB (augmented J) t e=0 := by
  have h:=finite_mixture_iff_corr (G:=K→G) (J:=Unit) pairB pairB_add pairB_symm pairB_unit
    pairB_sum _ (augmented_nonzero J h0) (augmented_symm J hJ)
    (fun _=>t) (fun _=>1) (by simp)
  simpa [MixedAt] using h

theorem augmented_instant_locks (J:Finset (K→G)) (h0:0∉J)
    (hJ:∀ s∈J,s+s=0) (t:ℝ) (h:MixedAt J t) : locked t := by
  let k:K:=Classical.choice inferInstance
  have hc:physicalCorr pairB (augmented J) t (embed k lock)=0 :=
    (augmented_instant_corr_iff J h0 hJ t).mp h _ (embed_ne k lock (by decide))
  have hh := augmented_lock_corr J hJ t k
  rw [hc,Complex.zero_re] at hh
  exact (forcing_zero t).mp ((mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (by norm_num)))

theorem augmented_instant_all_time (J:Finset (K→G)) (h0:0∉J)
    (hJ:∀ s∈J,s+s=0) (t:ℝ) :
    MixedAt J t ↔ locked t ∧
      (∀ e:K→G,e≠0 → physicalCorr pairB (augmented J) (Real.pi/8) e=0) := by
  let S:=augmented J
  have hs:=augmented_symm J hJ
  have he:=connections_eq S hs
  have hc (t:ℝ) (ht:locked t) :
      (∀ e:K→G,physicalCorr pairB S t e=physicalCorr pairB S (Real.pi/8) e) ∨
      (∀ e:K→G,physicalCorr pairB S t e=
         pairB e (canonicalShift J)*physicalCorr pairB S (Real.pi/8) e) := by
    have h:=EighthClock.odd_eighth_corr pairB pairB_add pairB_symm pairB_unit exp4_prod
      (pairReps S) (involReps S) (pair_disjoint S) (invol_disjoint S) (by rwa [he]) t ht
    rwa [he] at h
  have hn (e:K→G):pairB e (canonicalShift J)≠0 := by
    intro hz; have hu:=pairB_unit e (canonicalShift J); rw [hz,zero_mul] at hu; exact zero_ne_one hu
  constructor
  · intro h
    have ht:=augmented_instant_locks J h0 hJ t h
    refine ⟨ht,?_⟩
    have hf:∀ e:K→G,e≠0→physicalCorr pairB S t e=0 :=
      (augmented_instant_corr_iff J h0 hJ t).mp h
    rcases hc t ht with hh|hh
    · simp_rw [hh] at hf; exact hf
    · simp_rw [hh,mul_eq_zero,hn,false_or] at hf; exact hf
  · rintro ⟨ht,h⟩
    apply (augmented_instant_corr_iff J h0 hJ t).mpr
    rcases hc t ht with hh|hh <;> intro e he' <;> rw [hh e,h e he'] <;> simp

theorem augmented_borel_all_time (J:Finset (K→G)) (h0:0∉J)
    (hJ:∀ s∈J,s+s=0) :
    (∃ μ:Measure ℝ,IsProbabilityMeasure μ ∧ MixedLaw J μ) ↔
      (∀ e:K→G,e≠0 →pairB e (canonicalShift J)=1→
        physicalCorr pairB (augmented J) (Real.pi/8) e=0) := by
  let S:=augmented J
  have hz:=augmented_nonzero J h0
  have hs:=augmented_symm J hJ
  have he:=connections_eq S hs
  have ht:=EighthClock.odd_eighth_borel_iff pairB pairB_add pairB_symm pairB_unit pairB_sum exp4_prod
     (pairReps S) (involReps S) (pair_disjoint S) (invol_disjoint S) (by rwa [he]) (by rwa [he])
  rw [he] at ht
  change (∃ μ:Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ t ∂μ,locked t) ∧ MixedLaw J μ) ↔ _ at ht
  change (∃ μ:Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ t ∂μ,locked t) ∧ MixedLaw J μ) ↔ (∀ e:K→G,e≠0→pairB e (canonicalShift J)=1→physicalCorr pairB (augmented J) (Real.pi/8) e=0) at ht
  rw [←ht]
  constructor
  · rintro ⟨μ,hμ,h⟩
    letI:IsProbabilityMeasure μ:=hμ
    exact ⟨μ,hμ,augmented_borel_forces_clock J h0 hJ μ h,h⟩
  · rintro ⟨μ,hμ,_,h⟩
    exact ⟨μ,hμ,h⟩

#print axioms augmented_instant_corr_iff
#print axioms augmented_instant_all_time
#print axioms augmented_borel_all_time
end CrossBlock
