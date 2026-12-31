import EighthClockLaw

/-! End-to-end, two-point Borel readout with explicit support and
a criterion quantified over all vertices of the ordinary Cayley graph. -/
noncomputable section
open Finset Classical NaturalClock SwitchCorrelation RelationKernel MeasureTheory
open scoped BigOperators ENNReal
namespace EighthClock
variable {G:Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (b:G→G→ℂ)
variable (ba:∀ x y z,b (x+y) z=b x z*b y z)
variable (bs:∀ x y,b x y=b y x)
variable (bu:∀ x y,b x y*starRingEnd ℂ (b x y)=1)
variable (bo:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)
variable (h4:∀ x:G,(x+x)+(x+x)=0)
variable (P:Finset G) (I:Finset (TT G))
variable (hp:Disjoint P (P.image Neg.neg))
variable (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
variable (hs:∀ x∈connections P I,-x∈connections P I)
variable (hz:0∉connections P I)

def twoClockLaw : Measure ℝ :=
  (1/2:ℝ≥0∞) • Measure.dirac (Real.pi/8) + (1/2:ℝ≥0∞) • Measure.dirac (3*Real.pi/8)

instance twoClockProbability : IsProbabilityMeasure twoClockLaw := by
  constructor
  unfold twoClockLaw
  simp only [Measure.add_apply, MeasurableSet.univ,Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  exact ENNReal.add_halves 1

theorem twoClockSupport : ∀ᵐ t ∂twoClockLaw,SwitchClockLogic.locked t := by
  have h1:SwitchClockLogic.locked (Real.pi/8) :=
    (SwitchClockLogic.locked_iff_eighth _).mpr ⟨0,by simp⟩
  have h3:SwitchClockLogic.locked (3*Real.pi/8) :=
    (SwitchClockLogic.locked_iff_eighth _).mpr ⟨1,by norm_num⟩
  have hm:MeasurableSet {t:ℝ|SwitchClockLogic.locked t} := by
    unfold SwitchClockLogic.locked
    exact (isClosed_eq (by fun_prop : Continuous (fun t:ℝ=>Real.cos (8*t))) continuous_const).measurableSet
  unfold twoClockLaw
  rw [ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff hm).mpr h1) _,
    Measure.ae_smul_measure ((ae_dirac_iff hm).mpr h3) _⟩

include ba bs bu h4 hp hi hs hz bo in
theorem odd_eighth_borel_iff :
    (∃ μ:Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ t ∂μ,SwitchClockLogic.locked t) ∧
      (∀ x y:G,(∫ t,‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(connections P I):Set G)).adjMatrix ℂ) t x y‖^2 ∂μ)=
        (Fintype.card G:ℝ)⁻¹)) ↔
    (∀ e:G,e≠0 → b e (displacement P I)=1 →
      physicalCorr b (connections P I) (Real.pi/8) e=0) := by
  constructor
  · rintro ⟨μ,hm,hc,ha⟩
    letI : IsProbabilityMeasure μ := hm
    exact retained_necessary b ba bs bu bo h4 P I hp hi hs hz μ hc
      (fun g=>by simpa [cayleyProb,one_div] using ha 0 g)
  · intro h
    refine ⟨twoClockLaw,twoClockProbability,twoClockSupport,?_⟩
    intro x y
    have ht (t:ℝ):‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set G)).adjMatrix ℂ) t x y‖^2 =
      cayleyProb (connections P I) t (y-x) := by
      rw [ordinary_translation _ hz hs]; rfl
    simp_rw [ht]
    have hpair:=retained_sufficient b ba bs bu bo h4 P I hp hi hs hz h x y
    simp_rw [ht] at hpair
    unfold twoClockLaw
    rw [integral_add_measure]
    · rw [integral_smul_measure,integral_smul_measure]
      have h1 : (∫ t,cayleyProb (connections P I) t (y-x) ∂Measure.dirac (Real.pi/8))=
        cayleyProb (connections P I) (Real.pi/8) (y-x) := integral_dirac _ _
      have h3 : (∫ t,cayleyProb (connections P I) t (y-x) ∂Measure.dirac (3*Real.pi/8))=
        cayleyProb (connections P I) (3*Real.pi/8) (y-x) := integral_dirac _ _
      rw [h1,h3]
      norm_num [ENNReal.toReal_div,smul_eq_mul]
      linarith
    · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
    · exact (integrable_dirac (by simp)).smul_measure (by norm_num)

#print axioms twoClockSupport
#print axioms odd_eighth_borel_iff
end EighthClock
