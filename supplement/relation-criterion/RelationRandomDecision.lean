import RelationApproxBridge
import DomainConvexTrace
import FiniteSupportBound

/-! Ordinary Borel random-time mixing via the Cayley connection-derived
Laurent feature vector. Only one coordinate per group element, not n²
matrix entries, is used. Reuses the QWM-06 domain trace and Borel reduction. -/
noncomputable section
open Set Finset Classical MeasureTheory
open scoped BigOperators
namespace RelationDecisionBridge
open RelationKernel CyclePilotPhaseCriterion CyclePilotLaurentTime
  CyclePilotSpectralInput CyclePilotLaurentCommonFactors CyclePilotSchanuelRank
  CyclePilotHalfAngle CyclePilotTransverseHit TimeDomain CenteredFaceCore
  OracleAssembly BoundedRows PolynomialReadout ExistentialDecision DomainConvexTrace InverseDecisionStep
variable {G I:Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype I]

def CayleyOrdinaryLaw (C:Finset G) (neg zero:Bool) : Prop :=
  ∃ μ:Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ t ∂μ,t∈domain neg zero) ∧
    ∀ x y:G, (∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) t x y‖^2 ∂μ)=
      1/(Fintype.card G:ℝ)

theorem feature_integrable (C:Finset G) (β:I→ℝ)
    (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (μ:Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun t=>centeredFeature C w (timePhase β t)) μ := by
  have hc := feature_continuous C w
  have ht := timePhase_continuous β
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound (hc.comp ht).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun t=>hM _ (mem_univ _))

theorem feature_integral_entries (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (β:I→ℝ) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ))
    (μ:Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ t,centeredFeature C w (timePhase β t) ∂μ)=0 ↔
    ∀ x y:G, (∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) t x y‖^2 ∂μ)=
      1/(Fintype.card G:ℝ) := by
  have hi := feature_integrable C β w μ
  have hc (g:G) : Integrable (fun t=>centeredFeature C w (timePhase β t) g) μ :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : G=>ℝ) g).integrable_comp hi
  have he (g:G) :
      (∫ t,centeredFeature C w (timePhase β t) ∂μ) g =
      (∫ t,cayleyProb C t g ∂μ)-1/(Fintype.card G:ℝ) := by
    let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : G=>ℝ) g
    change L (∫ t,centeredFeature C w (timePhase β t) ∂μ) = _
    rw [← L.integral_comp_comm hi]
    change (∫ t,centeredFeature C w (timePhase β t) g ∂μ) = _
    have hf : Integrable (fun t=>cayleyProb C t g) μ := by
      convert (hc g).add (integrable_const (1/(Fintype.card G:ℝ))) using 1
      funext t
      simp [feature_time C h0 hs β w hw]
    simp_rw [feature_time C h0 hs β w hw]
    rw [integral_sub hf (integrable_const _),integral_const]
    simp
  constructor
  · intro hh x y
    have hx := he (y-x)
    rw [hh,Pi.zero_apply] at hx
    have H := sub_eq_zero.mp hx.symm
    have hread : (fun t:ℝ=>‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) t x y‖^2) =
        fun t=>cayleyProb C t (y-x) := by
      funext t
      exact congrArg (fun z:ℂ=>‖z‖^2) (NaturalClock.ordinary_translation C h0 hs t x y)
    rw [hread]
    exact H
  · intro hh
    funext g
    have H := hh 0 g
    change (∫ t,cayleyProb C t g ∂μ)=_ at H
    rw [he,H,sub_self]
    rfl

theorem cayley_borel_hull (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (β:I→ℝ) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ))
    (neg zero:Bool) :
    CayleyOrdinaryLaw C neg zero ↔
      (0:G→ℝ)∈convexHull ℝ (domainReadouts β (centeredFeature C w) neg zero) := by
  unfold domainReadouts
  rw [← BorelReduction.borel_iff_hull (fun t:ℝ=>centeredFeature C w (timePhase β t)) (domain neg zero)]
  constructor
  · rintro ⟨μ,hμ,ht,he⟩
    let _ : IsProbabilityMeasure μ := hμ
    exact ⟨μ,hμ,feature_integrable C β w μ,ht,(feature_integral_entries C h0 hs β w hw μ).mpr he⟩
  · rintro ⟨μ,hμ,_,ht,he⟩
    let _ : IsProbabilityMeasure μ := hμ
    exact ⟨μ,hμ,ht,(feature_integral_entries C h0 hs β w hw μ).mp he⟩

/-- The actual finite random-time existence certificate needs only |G|
rows. The optional zero and signed time domains remain explicit. -/
theorem every_cayley_random_trace (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (hSC:SchanuelRank) (zero:Bool) :
    ∃ d:ℕ,0<d ∧ ∃ b:Fin d→CyclePilotSpectralInput.RA,
    ∃ w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→Fin d→ℤ,
    LinearIndependent ℚ (fun j=>(b j:ℝ)) ∧
    (∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=
        (gapFreq (fun j=>(b j:ℝ)) (w i k):ℂ)) ∧
    ∃ Q:List (G→CyclePilotSpectralInput.RA)→Set (Fin d→Circle),
      (∀ rows,RootDescription conjCA (rowTargets (centeredLaurent C w) rows) (freqCA b) (Q rows)) ∧
    ∃ ans:Bool,∃ k:ℕ,k≤Fintype.card G ∧
      Trace (fun rows=>sectionSet ((centeredFeature C w ∘ squarePhase) ''
        augmentZero (Q rows) (centeredFeature C w) (rowSlice rows) zero) (rowSlice rows)) [] ans k ∧
      (∀ neg,ans=true ↔ CayleyOrdinaryLaw C neg zero) := by
  obtain ⟨d,hd,b,w,hb,hw⟩ := local_gap_coordinates (orbitOrders C) (orbitSteps C)
    (orbitSteps_symm C)
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let β := fun i=>(b i:ℝ)
  obtain ⟨Q,hQ,ans,k,hk,tr,ha⟩ := algebraic_domain_trace hSC β hb
    (fun i=>realCA (b i)*imaginaryCA) (fun _=>rfl) (freqCA b) (freqCA_eq b)
    (centeredFeature C w) (feature_continuous C w) (centeredLaurent C w)
    (feature_coe C w) zero
  exact ⟨d,hd,b,w,hb,hw,Q,hQ,ans,k,hk,tr,fun neg=>(ha neg).trans
    (cayley_borel_hull C h0 hs β w hw neg zero).symm⟩

#print axioms feature_integrable
#print axioms feature_integral_entries
#print axioms cayley_borel_hull
#print axioms every_cayley_random_trace
end RelationDecisionBridge
