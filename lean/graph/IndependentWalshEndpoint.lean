import IndependentWalshReadout
import IndependentWalshLaw

/-! End-to-end all-real-time classification for ordinary graphs with
coordinate-axis projected order-four inverse pairs. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge MeasureTheory
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh
open SwitchCorrelation RelationKernel
variable {d k:ℕ}

def allAxisClocks (P:Finset (M4 d k)) (t:ℝ) : Prop :=
  ∀ i a b,a i=0 → Real.cos (4*t*(basisOffsetWalsh P i a b:ℝ))= -1

theorem axis_borel_lock (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hd:∀ s∈P,∃ i:Fin d,low s.1=ebit i)
    (h0:0∉connections P I) (hs:∀ x∈connections P I,-x∈connections P I)
    (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hu:∀ g:M4 d k,(∫ t,cayleyProb (connections P I) t g ∂μ)=1/(Fintype.card (M4 d k):ℝ)):
    ∀ᵐ t ∂μ,allAxisClocks P t :=
  basis_borel_lock _ h0 hs _ _ (basis_spectrum P I hp hi hd) μ hu

theorem axis_ium_iff (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hd:∀ s∈P,∃ i:Fin d,low s.1=ebit i)
    (h0:0∉connections P I) (hs:∀ x∈connections P I,-x∈connections P I)
    (t:ℝ) :
    (∀ x y:M4 d k, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d k))).adjMatrix ℂ) t x y‖^2=
      (Fintype.card (M4 d k):ℝ)⁻¹) ↔
    allAxisClocks P t ∧
      ∀ a y, ‖∑ b:V 2 k, lowPhase (involSpectrum I) (basisOffsetWalsh P) t a b*ch b y‖^2=(2:ℝ)^k := by
  constructor
  · intro hu
    have hLock := basis_instant_lock _ h0 hs _ _ (basis_spectrum P I hp hi hd) t hu
    refine ⟨hLock,?_⟩
    exact (locked_residual_iff _ h0 hs _ _ (basis_spectrum P I hp hi hd) t hLock).mp hu
  · rintro ⟨hLock,hflat⟩
    exact (locked_residual_iff _ h0 hs _ _ (basis_spectrum P I hp hi hd) t hLock).mpr hflat

theorem pure_axis_ium_iff (P:Finset (M4 d 0)) (I:Finset (TT (M4 d 0)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hd:∀ s∈P,∃ i:Fin d,low s.1=ebit i)
    (h0:0∉connections P I) (hs:∀ x∈connections P I,-x∈connections P I)
    (t:ℝ) :
    (∀ x y:M4 d 0, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d 0))).adjMatrix ℂ) t x y‖^2=
      (Fintype.card (M4 d 0):ℝ)⁻¹) ↔ allAxisClocks P t := by
  constructor
  · intro h
    exact (axis_ium_iff P I hp hi hd h0 hs t).mp h |>.1
  · exact locked_pure_uniform _ h0 hs _ _ (basis_spectrum P I hp hi hd) t

theorem pure_axis_borel_iff (P:Finset (M4 d 0)) (I:Finset (TT (M4 d 0)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hd:∀ s∈P,∃ i:Fin d,low s.1=ebit i)
    (h0:0∉connections P I) (hs:∀ x∈connections P I,-x∈connections P I)
    (μ:Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ g:M4 d 0,(∫ t,cayleyProb (connections P I) t g ∂μ)=1/(Fintype.card (M4 d 0):ℝ)) ↔
      ∀ᵐ t ∂μ,allAxisClocks P t := by
  constructor
  · exact axis_borel_lock P I hp hi hd h0 hs μ
  · intro h g
    have he : (fun t=>cayleyProb (connections P I) t g) =ᵐ[μ]
      (fun _=>1/(Fintype.card (M4 d 0):ℝ)) := by
      filter_upwards [h] with t ht
      have hpt:=(pure_axis_ium_iff P I hp hi hd h0 hs t).mpr ht 0 g
      unfold cayleyProb
      simpa [one_div] using hpt
    rw [integral_congr_ae he]
    simp

def activeList (d k:ℕ) : Finset (Fin d × V 2 d × V 2 k) :=
  Finset.univ.filter fun z=>z.2.1 z.1=0

theorem activeList_nonempty (hd:0<d) : (activeList d k).Nonempty := by
  refine ⟨(⟨0,hd⟩,0,0),?_⟩
  simp [activeList]

def axisGcd (P:Finset (M4 d k)) :ℤ :=
  (activeList d k).gcd fun z=>basisOffsetWalsh P z.1 z.2.1 z.2.2

def axisCompatible (P:Finset (M4 d k)):Prop :=
  ∀ i a b,a i=0→∃ c:ℤ, Odd c ∧ basisOffsetWalsh P i a b=axisGcd P*c

theorem axis_clocks_gcd (P:Finset (M4 d k)) (hd:0<d) (t:ℝ):
    allAxisClocks P t ↔ Real.cos (4*t*(axisGcd P:ℝ))= -1 ∧ axisCompatible P := by
  unfold allAxisClocks axisGcd axisCompatible
  have h1 := simultaneous_clock_gcd (activeList d k) (activeList_nonempty hd)
    (fun z=>basisOffsetWalsh P z.1 z.2.1 z.2.2) t
  simpa [axisGcd,activeList,Finset.mem_filter,Finset.mem_univ,true_and,Prod.forall] using h1

theorem axis_no_atomless (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hd:∀ s∈P,∃ i:Fin d,low s.1=ebit i)
    (h0:0∉connections P I) (hs:∀ x∈connections P I,-x∈connections P I)
    (hd0:0<d) (μ:Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]:
    ¬ ∀ g:M4 d k,(∫ t,cayleyProb (connections P I) t g ∂μ)=1/(Fintype.card (M4 d k):ℝ) := by
  intro hu
  have hae:=axis_borel_lock P I hp hi hd h0 hs μ hu
  have hc : ∀ᵐ t ∂μ,Real.cos (4*t*(axisGcd P:ℝ))= -1 := by
    filter_upwards [hae] with t ht
    exact ((axis_clocks_gcd P hd0 t).mp ht).1
  have hg:axisGcd P≠0 := by
    intro hz
    obtain ⟨t,ht⟩ := hc.exists
    norm_num [hz] at ht
  have hcount : ({t:ℝ | Real.cos (4*t*(axisGcd P:ℝ))= -1}).Countable := by
    have he : {t:ℝ | Real.cos (4*t*(axisGcd P:ℝ))= -1} =
      Set.range (fun z:ℤ=>(Real.pi+(z:ℝ)*(2*Real.pi))/(4*(axisGcd P:ℝ))) := by
      ext t
      change Real.cos (4*t*(axisGcd P:ℝ))= -1 ↔ ∃ z:ℤ,(Real.pi+(z:ℝ)*(2*Real.pi))/(4*(axisGcd P:ℝ))=t
      rw [Real.cos_eq_neg_one_iff]
      have hgn:(axisGcd P:ℝ)≠0 := by exact_mod_cast hg
      constructor
      · rintro ⟨z,hz⟩; refine ⟨z,?_⟩; field_simp; linarith
      · rintro ⟨z,hz⟩; refine ⟨z,?_⟩; field_simp at hz; linarith
    rw [he]
    exact Set.countable_range _
  have hμ0:=hcount.measure_zero μ
  have hμ1: μ ({t:ℝ | Real.cos (4*t*(axisGcd P:ℝ))= -1})=1 := by
    have hmeas : MeasurableSet ({t:ℝ | Real.cos (4*t*(axisGcd P:ℝ))= -1}) :=
      hcount.measurableSet
    simpa using (ae_iff_measure_eq hmeas.nullMeasurableSet).mp hc
  rw [hμ0] at hμ1
  exact zero_ne_one hμ1

#print axioms axis_borel_lock
#print axioms axis_ium_iff
#print axioms pure_axis_ium_iff
#print axioms pure_axis_borel_iff
#print axioms axis_clocks_gcd
#print axioms axis_no_atomless
end NaturalClock.IndependentWalsh
