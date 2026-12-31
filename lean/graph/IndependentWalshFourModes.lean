import IndependentWalshDyadic
import StructuralPeriodicCore

/-! Integer spectrum makes the actual periodic probability orbit and its convex
hull compact. Reuse the existing certified compactness bridge; the only
new work is the genuine coordinate-axis spectrum and clock rigidity. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge MeasureTheory
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh
open SwitchCorrelation RelationKernel RelationDecisionBridge
variable {d k:ℕ}

theorem axis_integral_spectrum (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hd:∀ s∈P,∃ i:Fin d,low s.1=ebit i) (x:M4 d k):
    ∃ n:ℤ,CayleyPhysical.lam mixedB (connections P I) x=(n:ℂ) := by
  obtain ⟨⟨⟨a,h⟩,b⟩,rfl⟩:=tripleEquiv.surjective x
  exact ⟨_,basis_spectrum P I hp hi hd a h b⟩

theorem axis_exact_approx_instant (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hd:∀ s∈P,∃ i:Fin d,low s.1=ebit i)
    (h0:0∉connections P I) (hs:∀ x∈connections P I,-x∈connections P I):
    ApproxInstant (connections P I) ↔
    ∃ t:ℝ,0<t∧∀ x y:M4 d k,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d k))).adjMatrix ℂ) t x y‖^2=
      1/(Fintype.card (M4 d k):ℝ) := by
  constructor
  · exact periodic_cayley_approx_instant mixedB mixed_add mixed_symm mixed_unit mixed_sum
      _ h0 hs (axis_integral_spectrum P I hp hi hd)
  · rintro ⟨t,ht,hu⟩ ε hε
    exact ⟨t,ht,fun x y=>by rw [hu x y,sub_self,abs_zero]; exact hε⟩

theorem axis_exact_approx_random (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hd:∀ s∈P,∃ i:Fin d,low s.1=ebit i)
    (h0:0∉connections P I) (hs:∀ x∈connections P I,-x∈connections P I):
    ApproxRandom (connections P I) ↔
      ∃ (J:Type) (_:Fintype J) (t w:J→ℝ), (∀ j,0<t j) ∧ (∀ j,0≤w j) ∧
      (∑ j,w j)=1 ∧ ∀ x y:M4 d k,∑ j,w j*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d k))).adjMatrix ℂ) (t j) x y‖^2=
      1/(Fintype.card (M4 d k):ℝ) := by
  constructor
  · exact periodic_cayley_approx_random mixedB mixed_add mixed_symm mixed_unit mixed_sum
      _ h0 hs (axis_integral_spectrum P I hp hi hd)
  · rintro ⟨J,hJ,t,w,ht,hw,hm,hu⟩ ε hε
    let _ : Fintype J := hJ
    exact ⟨J,hJ,t,w,ht,hw,hm,fun x y=>by rw [hu x y,sub_self,abs_zero]; exact hε⟩

theorem axis_finite_law_lock (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hd:∀ s∈P,∃ i:Fin d,low s.1=ebit i)
    (h0:0∉connections P I) (hs:∀ x∈connections P I,-x∈connections P I)
    {J:Type} [Fintype J] (t w:J→ℝ) (hw:∀ j,0≤w j)
    (hm:∑ j,w j=1)
    (hu:∀ x y:M4 d k,∑ j,w j*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d k))).adjMatrix ℂ) (t j) x y‖^2=
      (Fintype.card (M4 d k):ℝ)⁻¹):
    ∀ j,w j>0→allAxisClocks P (t j) := by
  intro j hj i
  have hc:∑ j,(w j:ℂ)*physicalCorr mixedB (connections P I) (t j) (double (ebit i),0)=0 :=
    (finite_mixture_iff_corr mixedB mixed_add mixed_symm mixed_unit mixed_sum _ h0 hs t w hm).mp hu
      _ (nonzero_shift i)
  have hr:=congrArg Complex.re hc
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re] at hr
  simp_rw [physicalCorr_basis _ _ _ (basis_spectrum P I hp hi hd)] at hr
  have he : (Fintype.card (V 2 d):ℝ)*(∑ j,w j*lockCost (basisOffsetWalsh P) (t j) i)=0 := by
    rw [Finset.mul_sum]
    convert hr using 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hh := (mul_eq_zero.mp he).resolve_left (by positivity)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _=>mul_nonneg (hw x) (lockCost_nonneg _ _ _))] at hh
  exact (lockCost_zero _ _ _).mp ((mul_eq_zero.mp (hh j (Finset.mem_univ j))).resolve_left hj.ne')

theorem pure_axis_approx_modes (P:Finset (M4 d 0)) (I:Finset (TT (M4 d 0)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hd:∀ s∈P,∃ i:Fin d,low s.1=ebit i)
    (h0:0∉connections P I) (hs:∀ x∈connections P I,-x∈connections P I):
    (ApproxInstant (connections P I) ↔ ∃ t:ℝ,0<t∧allAxisClocks P t) ∧
    (ApproxRandom (connections P I) ↔ ∃ t:ℝ,0<t∧allAxisClocks P t) := by
  constructor
  · rw [axis_exact_approx_instant P I hp hi hd h0 hs]
    simp_rw [one_div,pure_axis_ium_iff P I hp hi hd h0 hs]
  · constructor
    · intro h
      obtain ⟨J,hJ,t,w,ht,hw,hm,hu⟩:=(axis_exact_approx_random P I hp hi hd h0 hs).mp h
      let _ : Fintype J:=hJ
      have hpos : ∃ j,w j>0 := by
        by_contra! hn
        have he : ∀ j,w j=0 := fun j=>le_antisymm (hn j) (hw j)
        simp [he] at hm
      obtain ⟨j,hj⟩:=hpos
      refine ⟨t j,ht j,?_⟩
      exact axis_finite_law_lock P I hp hi hd h0 hs t w hw hm (by simpa [one_div] using hu) j hj
    · rintro ⟨t,ht,hlock⟩
      apply (axis_exact_approx_random P I hp hi hd h0 hs).mpr
      refine ⟨Unit,inferInstance,fun _=>t,fun _=>1,fun _=>ht,fun _=>by norm_num,by simp,?_⟩
      intro x y
      simpa [one_div] using (pure_axis_ium_iff P I hp hi hd h0 hs t).mpr hlock x y

theorem pure_axis_four_modes (P:Finset (M4 d 0)) (I:Finset (TT (M4 d 0)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hd:∀ s∈P,∃ i:Fin d,low s.1=ebit i)
    (h0:0∉connections P I) (hs:∀ x∈connections P I,-x∈connections P I)
    (i:Fin d) (s₀:M4 d 0) (hs₀:s₀∈P) (haxis:low s₀.1=ebit i):
    ((∃ t:ℝ,0<t ∧ ∀ x y:M4 d 0,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d 0))).adjMatrix ℂ) t x y‖^2=
      (Fintype.card (M4 d 0):ℝ)⁻¹) ↔ axisCompatible P) ∧
    (CayleyOrdinaryLaw (connections P I) false false ↔ axisCompatible P) ∧
    (ApproxInstant (connections P I) ↔ axisCompatible P) ∧
    (ApproxRandom (connections P I) ↔ axisCompatible P) := by
  obtain ⟨r,hr,hg,hiff⟩:=axis_dyadic_clock P hp i s₀ hs₀ haxis
  have hExists : (∃ t:ℝ,0<t∧allAxisClocks P t) ↔ axisCompatible P := by
    constructor
    · rintro ⟨t,_,ht⟩
      exact ((hiff t).mp ht).2
    · intro h
      refine ⟨Real.pi/(4*(2:ℝ)^r),by positivity,(hiff _).mpr ⟨⟨0,by norm_num⟩,h⟩⟩
  obtain ⟨hAI,hAR⟩:=pure_axis_approx_modes P I hp hi hd h0 hs
  refine ⟨?_,?_,hAI.trans hExists,hAR.trans hExists⟩
  · simp_rw [pure_axis_ium_iff P I hp hi hd h0 hs]
    exact hExists
  · constructor
    · rintro ⟨μ,hμ,_,hu⟩
      letI : IsProbabilityMeasure μ:=hμ
      have hae:=axis_borel_lock P I hp hi hd h0 hs μ (fun g=>hu 0 g)
      obtain ⟨t,ht⟩:=hae.exists
      exact ((hiff t).mp ht).2
    · intro h
      obtain ⟨t,ht,hlock⟩:=hExists.mpr h
      have hu:=(pure_axis_ium_iff P I hp hi hd h0 hs t).mpr hlock
      refine ⟨Measure.dirac t,inferInstance,?_,?_⟩
      · have hm : MeasurableSet {x:ℝ|0<x} := measurableSet_Ioi
        have hae := (ae_dirac_iff (a:=t) hm).mpr ht
        simpa [TimeDomain.domain] using hae
      · intro x y
        rw [integral_dirac]
        simpa [one_div] using hu x y

#print axioms axis_integral_spectrum
#print axioms axis_exact_approx_instant
#print axioms axis_exact_approx_random
#print axioms axis_finite_law_lock
#print axioms pure_axis_approx_modes
#print axioms pure_axis_four_modes
end NaturalClock.IndependentWalsh
