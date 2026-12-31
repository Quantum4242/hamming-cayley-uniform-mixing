import ThinQuotientCircuitBorel
import OddClockQ2

/-! Odd-quarter clock singularity is a common signed autocorrelation:
arbitrary Borel laws on the clock cannot cancel it. Converse uses the
existing layer-flatness criterion on every (positive or negative) odd clock. -/
noncomputable section
open Classical Finset BentFourier MeasureTheory
open scoped BigOperators ComplexConjugate
namespace ThinQuotient
open NaturalClock SwitchCorrelation RelationKernel

variable {G:Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (b:G→G→ℂ)
variable (badd:∀ x y z,b (x+y) z=b x z*b y z)
variable (bsymm:∀ x y,b x y=b y x)
variable (bunit:∀ x y,b x y*conj (b x y)=1)
variable (bsum:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)
variable (h4:∀ x:G,(x+x)+(x+x)=0)

theorem odd_int_pow_sq_one (z:ℂ) (hz:z^2=1) (m:ℤ) (hm:Odd m) : z^m=z := by
  rcases roots_two z hz with h|h
  · rw [h,one_zpow]
  · rw [h,hm.neg_one_zpow]

include badd bsymm bunit in
theorem quarter_phase_int (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (m:ℤ) (x:G) :
    physicalPhase b (connections P I) ((m:ℝ)*(Real.pi/4)) x =
      fullPhase b P I x ^ m := by
  unfold physicalPhase
  rw [← phase_lam b badd bsymm bunit P I hp hi,← Complex.exp_int_mul]
  push_cast
  congr 1
  ring

include badd bsymm bunit bsum h4 in
theorem quarter_flat_iff_derivative (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (h0:0∉connections P I)
    (hs:∀ x∈connections P I,-x∈connections P I)
    (t:ℝ) (ht:quarter t) :
    (∀ i j:G,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set G)).adjMatrix ℂ) t i j‖^2 =
       (Fintype.card G:ℝ)⁻¹) ↔
      Function.Injective (derivativeMap b badd bunit h4 P I) := by
  obtain ⟨k,hk⟩:= (quarter_iff_clock t).mp ht
  let m:ℤ:=2*k+1
  have hm:Odd m := ⟨k,rfl⟩
  have htm:t=(m:ℝ)*(Real.pi/4) := by rw [hk]; push_cast [m]; ring
  rw [htm]
  apply (ordinary_uniform_iff_fourier b badd bsymm bunit bsum _ _
    (fun x=>fullPhase b P I x ^ m) (quarter_phase_int b badd bsymm bunit P I hp hi m) h0 hs).trans
  have hb : ∀ x,∑ y,b x y=(@ite ℂ (x=0) (Classical.propDecidable _) (Fintype.card G:ℂ) 0) := by
    intro x; by_cases h:x=0 <;> simpa [h] using bsum x
  apply layered_flat_iff b badd bsymm bunit hb twoTorsion _
    (fun e=>fullAlpha b P I e ^ m) (fun x=>fullPhase b P I x ^ m)
  · intro x; rw [map_zpow₀,← mul_zpow,fullPhase_unit b badd bsymm bunit h4,one_zpow]
  · intro e; rw [map_zpow₀,← mul_zpow,fullAlpha_unit,one_zpow]
  · intro e x
    rw [phase_derivative b badd bsymm bunit h4,mul_zpow,mul_zpow,
      odd_int_pow_sq_one _ (layer_root2 b badd bunit _ x) _ hm]
  · exact layer_separates b badd bsymm hb h4

include badd bsymm bunit h4 in
theorem derivative_kernel_sign (P:Finset G) (I:Finset (TT G))
    (e:TT G) (hk:derivativeMap b badd bunit h4 P I e=0) :
    (fullAlpha b P I e)^2=1 := by
  have hd (x:G):fullPhase b P I (x+e.val)=fullPhase b P I x*fullAlpha b P I e := by
    rw [phase_derivative b badd bsymm bunit h4,hk]
    change _ * b 0 x = _
    rw [layer_bzero b badd bunit,mul_one]
  have h:=hd e.val
  have h' := hd 0
  rw [e.property] at h
  rw [zero_add] at h'
  rw [h',mul_assoc,← pow_two] at h
  have hN:fullPhase b P I 0≠0 := by
    intro hz; have hh:=fullPhase_unit b badd bsymm bunit h4 P I 0; simp [hz] at hh
  exact mul_left_cancel₀ hN (by simpa using h.symm)

include badd bsymm bunit h4 in
theorem kernel_corr_quarter (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (e:TT G) (hk:derivativeMap b badd bunit h4 P I e=0)
    (t:ℝ) (ht:quarter t) :
    physicalCorr b (connections P I) t e.val=(Fintype.card G:ℂ)*fullAlpha b P I e := by
  obtain ⟨k,hk'⟩:= (quarter_iff_clock t).mp ht
  let m:ℤ:=2*k+1
  have hm:Odd m:=⟨k,rfl⟩
  have htm:t=(m:ℝ)*(Real.pi/4) := by rw [hk']; push_cast [m]; ring
  unfold physicalCorr correlation
  rw [htm]
  simp_rw [quarter_phase_int b badd bsymm bunit P I hp hi m]
  have hd (x:G):fullPhase b P I (x+e.val)=fullPhase b P I x*fullAlpha b P I e := by
    rw [phase_derivative b badd bsymm bunit h4,hk]
    change _ * b 0 x = _
    rw [layer_bzero b badd bunit,mul_one]
  simp_rw [hd,mul_zpow,odd_int_pow_sq_one _ (derivative_kernel_sign b badd bsymm bunit h4 P I e hk) _ hm]
  have hunit (x:G) : fullPhase b P I x ^ m*conj (fullPhase b P I x ^ m)=1 := by
    rw [map_zpow₀,← mul_zpow,fullPhase_unit b badd bsymm bunit h4,one_zpow]
  have he (x:G):fullPhase b P I x ^ m*fullAlpha b P I e*conj (fullPhase b P I x ^ m)=fullAlpha b P I e := by
    rw [mul_right_comm,hunit,one_mul]
  simp_rw [he]
  simp

include badd bsymm bunit bsum h4 in
theorem quarter_borel_iff_derivative (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (h0:0∉connections P I)
    (hs:∀ x∈connections P I,-x∈connections P I)
    (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hclock:∀ᵐ t ∂μ,quarter t) :
    (∀ i j:G, (∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set G)).adjMatrix ℂ) t i j‖^2 ∂μ)=
       1/(Fintype.card G:ℝ)) ↔
      Function.Injective (derivativeMap b badd bunit h4 P I) := by
  constructor
  · intro hu
    by_contra hn
    have hn' : ∃ e:TT G,e≠0 ∧ derivativeMap b badd bunit h4 P I e=0 := by
      by_contra! hh
      apply hn
      intro e f hef
      have hz:derivativeMap b badd bunit h4 P I (e-f)=0 := by rw [map_sub,hef,sub_self]
      by_contra hne
      exact hh (e-f) (sub_ne_zero.mpr hne) hz
    obtain ⟨e,he,hk⟩:=hn'
    have hev:e.val≠0:=fun hh=>he (Subtype.ext hh)
    have hc:=real_corr_moment b badd bsymm bunit bsum (connections P I) h0 hs μ (hu 0) e.val hev
    have hae : (fun t=>(physicalCorr b (connections P I) t e.val).re) =ᵐ[μ]
        fun _=>(Fintype.card G:ℝ)*(fullAlpha b P I e).re := by
      filter_upwards [hclock] with t ht
      rw [kernel_corr_quarter b badd bsymm bunit h4 P I hp hi e hk t ht,← Complex.ofReal_natCast]
      simp [Complex.mul_re]
    rw [integral_congr_ae hae,integral_const] at hc
    simp at hc
    have hN:(Fintype.card G:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    have hα: (fullAlpha b P I e).re=0 := hc
    rcases roots_two _ (derivative_kernel_sign b badd bsymm bunit h4 P I e hk) with h|h <;> simp [h] at hα
  · intro hinj i j
    have hae : (fun t=>‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set G)).adjMatrix ℂ) t i j‖^2) =ᵐ[μ]
         fun _=>1/(Fintype.card G:ℝ) := by
      filter_upwards [hclock] with t ht
      rw [(quarter_flat_iff_derivative b badd bsymm bunit bsum h4 P I hp hi h0 hs t ht).mpr hinj i j,one_div]
    rw [integral_congr_ae hae,integral_const]
    simp

#print axioms odd_int_pow_sq_one
#print axioms quarter_phase_int
#print axioms quarter_flat_iff_derivative
#print axioms derivative_kernel_sign
#print axioms kernel_corr_quarter
#print axioms quarter_borel_iff_derivative
end ThinQuotient
