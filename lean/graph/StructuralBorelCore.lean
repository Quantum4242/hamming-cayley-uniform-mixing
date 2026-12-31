import CayleyCorrelationLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Narrow measure-theoretic API for structural mixing. The two reusable
results have the same hypotheses as the older SwitchBorelSupport generic
lemmas, but derive mass and continuity directly from legacy Cayley theory,
without importing general algebraic decidability. -/
noncomputable section
open Finset Set Classical MeasureTheory NaturalClock RelationKernel SwitchCorrelation
open scoped BigOperators
namespace SwitchCorrelation
variable {G:Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (b:G→G→ℂ)
variable (badd:∀ x y z,b (x+y) z=b x z*b y z)
variable (bsymm:∀ x y,b x y=b y x)
variable (bunit:∀ x y,b x y*starRingEnd ℂ (b x y)=1)
variable (bsum:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)

theorem probability_mass (S:Finset G) (h0:0∉S) (hs:∀ x∈S,-x∈S) (t:ℝ) :
    ∑ g,cayleyProb S t g=1 := by
  unfold cayleyProb
  rw [ordinary_cayley_adj S h0 hs]
  simp_rw [← Complex.normSq_eq_norm_sq]
  exact cayley_mass S hs t 0

include badd bsymm bunit bsum in
theorem probability_continuous (S:Finset G) (h0:0∉S) (hs:∀ x∈S,-x∈S) (g:G) :
    Continuous (fun t=>cayleyProb S t g) := by
  have h (t:ℝ) : cayleyProb S t g =
      (fourierEnergy b (physicalPhase b S t) (-g)).re/(Fintype.card G:ℝ)^2 := by
    have hread:=congrArg Complex.re (physical_fourier_readout b badd bsymm bunit bsum S h0 hs t (-g))
    simp only [neg_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hread
    rw [← hread]
    have hn : (Fintype.card G:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    field_simp
  simp_rw [h]
  unfold fourierEnergy energy physicalPhase
  fun_prop

include badd bsymm bunit bsum in
theorem probability_integrable (S:Finset G) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (μ:Measure ℝ) [IsFiniteMeasure μ] (g:G) :
    Integrable (fun t=>cayleyProb S t g) μ := by
  have hcp := probability_continuous b badd bsymm bunit bsum S h0 hs g
  refine Integrable.of_bound hcp.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t=>?_ )
  have hm := probability_mass S h0 hs t
  have hp : ∀ x:G,0≤cayleyProb S t x := fun x=>sq_nonneg _
  rw [Real.norm_of_nonneg (hp g),←hm]
  exact Finset.single_le_sum (fun x _=>hp x) (mem_univ g)

include badd bsymm bunit bsum in
theorem real_corr_moment (S:Finset G) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (h:∀ g:G,(∫ t,cayleyProb S t g ∂μ)=1/(Fintype.card G:ℝ))
    (e:G) (he:e≠0) :
    (∫ t,(physicalCorr b S t e).re ∂μ)=0 := by
  have hread (t:ℝ):(physicalCorr b S t e).re =
      (Fintype.card G:ℝ)*∑ z:G,cayleyProb S t (-z)*(b (-e) z).re := by
    rw [physical_corr_readout b badd bsymm bunit bsum S h0 hs t e]
    simp [Complex.mul_re,Complex.re_sum]
  simp_rw [hread,integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const,h,← Finset.mul_sum]
    have hz := congrArg Complex.re (bsum (-e))
    simp [Complex.re_sum,he] at hz
    rw [hz,mul_zero,mul_zero]
  · intro z _
    exact (probability_integrable b badd bsymm bunit bsum S h0 hs μ (-z)).mul_const _
#print axioms probability_mass
#print axioms probability_continuous
#print axioms probability_integrable
#print axioms real_corr_moment
end SwitchCorrelation
