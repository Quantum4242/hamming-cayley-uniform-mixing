import IndependentWalshLock

/-! Measure-level all-time saturation and pure point necessity for the actual
matrix exponential, under the coordinate-basis spectral representation. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge MeasureTheory
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh
open SwitchCorrelation RelationKernel
variable {d k:ℕ}

theorem ebit_nonzero (i:Fin d): (ebit i:V 2 d)≠0 := by
  intro h
  have he:=congrFun h i
  simp [ebit] at he

theorem nonzero_shift (i:Fin d): ((double (ebit i),0):M4 d k)≠0 := by
  intro h
  have he := congrArg Prod.fst h
  exact ebit_nonzero i (double_inj (by simpa using he))

theorem lockCost_bound (W:Fin d→V 2 d→V 2 k→ℤ) (t:ℝ) (i:Fin d) :
    ‖lockCost W t i‖≤(Fintype.card (V 2 d):ℝ)*(Fintype.card (V 2 k):ℝ) := by
  rw [Real.norm_of_nonneg (lockCost_nonneg W t i)]
  unfold lockCost
  have hle (a:V 2 d) (b:V 2 k) : lockSummand W t i a b ≤ 1 := by
    unfold lockSummand
    split <;> simp [Real.cos_le_one]
  calc
    _ ≤ ∑ a:V 2 d,∑ b:V 2 k,(1:ℝ) := Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>hle a b))
    _ = _ := by simp [nsmul_eq_mul]

theorem lockCost_continuous (W:Fin d→V 2 d→V 2 k→ℤ) (i:Fin d):
    Continuous (fun t=>lockCost W t i) := by
  unfold lockCost
  apply continuous_finsetSum _ (fun a _=>continuous_finsetSum _ (fun b _=>?_))
  unfold lockSummand
  by_cases ha:a i=0
  · simp only [ha,if_true]; fun_prop
  · simp only [ha,if_neg]; exact continuous_const

theorem basis_borel_lock (S:Finset (M4 d k)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (D:V 2 d→V 2 k→ℤ) (W:Fin d→V 2 d→V 2 k→ℤ)
    (hlam:∀ a h b,CayleyPhysical.lam mixedB S (charLabel a h b)=
      (signedSpectrum D W a h b:ℂ))
    (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hu:∀ g:M4 d k,(∫ t,cayleyProb S t g ∂μ)=1/(Fintype.card (M4 d k):ℝ)):
    ∀ᵐ t ∂μ,∀ i a b,a i=0→Real.cos (4*t*(W i a b:ℝ))= -1 := by
  have hlock (i:Fin d): ∀ᵐ t ∂μ, ∀ a b,a i=0 → Real.cos (4*t*(W i a b:ℝ))= -1 := by
    have hm:=real_corr_moment mixedB mixed_add mixed_symm mixed_unit mixed_sum
      S h0 hs μ hu (double (ebit i),0) (nonzero_shift i)
    simp_rw [physicalCorr_basis S D W hlam,integral_const_mul] at hm
    have hc:(Fintype.card (V 2 d):ℝ)≠0 := by positivity
    have hz := (mul_eq_zero.mp hm).resolve_left hc
    have hi : Integrable (fun t=>lockCost W t i) μ :=
      Integrable.of_bound (lockCost_continuous W i).aestronglyMeasurable _
        (Filter.Eventually.of_forall (fun t=>lockCost_bound W t i))
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun t=>lockCost_nonneg W t i) hi).mp hz] with t ht
    exact (lockCost_zero W t i).mp ht
  exact ae_all_iff.mpr hlock

theorem basis_instant_lock (S:Finset (M4 d k)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (D:V 2 d→V 2 k→ℤ) (W:Fin d→V 2 d→V 2 k→ℤ)
    (hlam:∀ a h b,CayleyPhysical.lam mixedB S (charLabel a h b)=
      (signedSpectrum D W a h b:ℂ)) (t:ℝ)
    (hu:∀ x y:M4 d k,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) t x y‖^2=
      (Fintype.card (M4 d k):ℝ)⁻¹):
    ∀ i a b,a i=0→Real.cos (4*t*(W i a b:ℝ))= -1 := by
  intro i
  rw [← lockCost_zero]
  have hcorr : physicalCorr mixedB S t (double (ebit i),0)=0 := by
    rw [physical_corr_readout mixedB mixed_add mixed_symm mixed_unit mixed_sum S h0 hs]
    have hp (z:M4 d k): (cayleyProb S t (-z):ℂ)= (Fintype.card (M4 d k):ℂ)⁻¹ := by
      unfold cayleyProb
      rw [hu]
      push_cast
      rfl
    simp_rw [hp,←Finset.mul_sum,mixed_sum]
    have hn:double (ebit i) ≠ (0:V 4 d) := fun h=>ebit_nonzero i (double_inj (by simpa using h))
    simp [hn]
  have hr:=congrArg Complex.re hcorr
  rw [physicalCorr_basis S D W hlam] at hr
  change (Fintype.card (V 2 d):ℝ)*lockCost W t i=0 at hr
  exact (mul_eq_zero.mp hr).resolve_left (by positivity)

#print axioms ebit_nonzero
#print axioms nonzero_shift
#print axioms lockCost_bound
#print axioms lockCost_continuous
#print axioms basis_borel_lock
#print axioms basis_instant_lock
end NaturalClock.IndependentWalsh
