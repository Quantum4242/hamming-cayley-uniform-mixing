import EighthClockRankOneParity
import EighthClockInverseDesign

/-! Final rank-one structural theorem in the exact mod-four form.
The phase exponent parity is computed from physical displacement,
and its residue decides instantaneous versus genuinely random mixing. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge SwitchCorrelation RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d:ℕ}
set_option maxHeartbeats 800000

theorem rankOne_modular_borel (S:Finset (V 4 d)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (hr:∀ a:Bit d,rowRankSize (walshCoeff S a)≤2)
    (D:Finset (Bit d)) (a b:Bit d→Bit d) (j:Bit d→ℤ)
    (hD:∀ v∈D,DoubleRow (lowRow (physicalPhase ch S (Real.pi/8)) v) (a v) (b v))
    (hS:∀ v∉D,∃ c,SingletonRow (lowRow (physicalPhase ch S (Real.pi/8)) v) c)
    (hj:∀ v∈D,lowRow (physicalPhase ch S (Real.pi/8)) v (b v)*
      conj (lowRow (physicalPhase ch S (Real.pi/8)) v (a v))=(1/2:ℂ)*eighthRoot (j v)):
    (∃ μ:Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ t ∂μ,SwitchClockLogic.locked t) ∧
      (∀ x y:V 4 d,(∫ t,‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑S:Set (V 4 d))).adjMatrix ℂ) t x y‖^2 ∂μ)=
        (Fintype.card (V 4 d):ℝ)⁻¹)) ↔ (∀ v∈D,(j v:ZMod 4)≠0) := by
  rw [pure_odd_borel_outer_iff S h0 hs]
  constructor
  · intro h v hv
    have hab:=hD v hv
    have hc:=(double_retained_iff _ _ _ (pureShift S) hab).mp (h v).2
    rw [rankOne_pair_phase_parity S hs v (a v) (b v) hr hab (j v) (hj v hv)] at hc
    exact (pair_mod_four_uam _ _ (hj v hv)).mp hc
  · intro h v
    by_cases hv:v∈D
    · have hab:=hD v hv
      have hh:=(pair_mod_four_uam _ _ (hj v hv)).mpr (h v hv)
      rw [←rankOne_pair_phase_parity S hs v (a v) (b v) hr hab (j v) (hj v hv)] at hh
      exact ⟨double_cover _ _ _ hab,(double_retained_iff _ _ _ _ hab).mpr hh⟩
    · obtain ⟨c,hc⟩:=hS v hv
      exact ⟨singleton_cover _ _ hc,fun e he _=>singleton_corr _ _ hc e he⟩

theorem rankOne_modular_ium (S:Finset (V 4 d)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (D:Finset (Bit d)) (a b:Bit d→Bit d) (j:Bit d→ℤ)
    (hD:∀ v∈D,DoubleRow (lowRow (physicalPhase ch S (Real.pi/8)) v) (a v) (b v))
    (hS:∀ v∉D,∃ c,SingletonRow (lowRow (physicalPhase ch S (Real.pi/8)) v) c)
    (hj:∀ v∈D,lowRow (physicalPhase ch S (Real.pi/8)) v (b v)*
      conj (lowRow (physicalPhase ch S (Real.pi/8)) v (a v))=(1/2:ℂ)*eighthRoot (j v)):
    (∀ x y:V 4 d,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 d))).adjMatrix ℂ) (Real.pi/8) x y‖^2 =
      (Fintype.card (V 4 d):ℝ)⁻¹) ↔ (∀ v∈D,(j v:ZMod 4)=2) := by
  rw [physical_sector_ium_iff S h0 hs]
  have he (v:Bit d) (hv:v∈D):
      (lowRow (physicalPhase ch S (Real.pi/8)) v (b v)*
      conj (lowRow (physicalPhase ch S (Real.pi/8)) v (a v))).re=0 ↔
      (j v:ZMod 4)=2 := by
    rw [hj v hv,show ((1/2:ℂ)*eighthRoot (j v)).re=1/2*(eighthRoot (j v)).re by simp [Complex.mul_re],
      mul_eq_zero];norm_num [eighthRoot_real_zero_iff]
  constructor
  · intro h v hv
    exact (he v hv).mp ((double_corr_iff _ _ _ (hD v hv)).mp (h v).2)
  · intro h v
    by_cases hv:v∈D
    · have hab:=hD v hv
      exact ⟨double_cover _ _ _ hab,(double_corr_iff _ _ _ hab).mpr ((he v hv).mpr (h v hv))⟩
    · obtain ⟨c,hc⟩:=hS v hv
      exact ⟨singleton_cover _ _ hc,singleton_corr _ _ hc⟩

#print axioms rankOne_modular_ium
#print axioms rankOne_modular_borel
end EighthClock
