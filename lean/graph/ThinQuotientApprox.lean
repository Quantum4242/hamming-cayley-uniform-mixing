import ThinQuotientComplete
import StructuralPeriodicCore

/-! No limiting cases are added by approximation: mixed exponent-four
adjacency spectra are integral, so reuse the existing compact periodic
probability-orbit and convex-hull theorems. -/
noncomputable section
open Classical Finset BentFourier Module MeasureTheory
open scoped BigOperators ComplexConjugate
namespace ThinQuotient
open NaturalClock SwitchCorrelation

variable {d k:ℕ} {W:Type*} [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) W]

theorem pair_value_integer (a s:M4 d k) :
    ∃ n:ℤ,mixedB a s+mixedB a (-s)=(n:ℂ) := by
  have hh:mixedB a (-s)=conj (mixedB a s) := by
    rw [mixed_symm a (-s),layer_bneg mixedB mixed_add mixed_unit,mixed_symm s a]
  rw [hh]
  rcases roots_four _ (layer_root4 mixedB mixed_add mixed_unit mixed_exp4 a s) with h|h|h|h
  · exact ⟨2,by simp [h]; norm_num⟩
  · exact ⟨-2,by simp [h]; norm_num⟩
  · exact ⟨0,by simp [h,Complex.conj_I]⟩
  · exact ⟨0,by simp [h,Complex.conj_I]⟩

theorem invol_value_integer (a:M4 d k) (r:TT (M4 d k)) :
    ∃ n:ℤ,mixedB a r.val=(n:ℂ) := by
  rw [mixed_symm]
  rcases roots_two _ (layer_root2 mixedB mixed_add mixed_unit r a) with h|h
  · exact ⟨1,by simp [h]⟩
  · exact ⟨-1,by simp [h]⟩

theorem mixed_spectrum_integer (S:Finset (M4 d k)) (hs:∀ x∈S,-x∈S) (a:M4 d k) :
    ∃ n:ℤ,CayleyPhysical.lam mixedB S a=(n:ℂ) := by
  rw [←connections_eq S hs,lam_connections mixedB _ _ (pair_disjoint S) (invol_disjoint S)]
  choose n hn using pair_value_integer a
  choose m hm using invol_value_integer a
  refine ⟨(∑ s∈pairReps S,n s)+(∑ r∈involReps S,m r),?_⟩
  simp_rw [hn,hm,Int.cast_add,Int.cast_sum]

def finiteLaw {L:Type} [Fintype L] (t w:L→ℝ) : Measure ℝ :=
  ∑ j, ENNReal.ofReal (w j) • Measure.dirac (t j)

theorem finiteLaw_probability {L:Type} [Fintype L] (t w:L→ℝ)
    (hw:∀ j,0≤w j) (hm:∑ j,w j=1) : IsProbabilityMeasure (finiteLaw t w) := by
  constructor
  unfold finiteLaw
  rw [← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp_rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _=>hw j),hm,ENNReal.ofReal_one]

theorem finiteLaw_integral {L:Type} [Fintype L] (t w:L→ℝ) (hw:∀ j,0≤w j)
    (f:ℝ→ℝ) : (∫ a,f a ∂finiteLaw t w)=∑ j,w j*f (t j) := by
  unfold finiteLaw
  rw [integral_finsetSum_measure]
  · simp [integral_dirac,ENNReal.toReal_ofReal,hw,smul_eq_mul]
  · intro j _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem mixed_quarter_pos : quarter (Real.pi/4) := by
  rw [quarter_iff_clock]
  exact ⟨0,by norm_num⟩

theorem ordinary_thin_approx_instant_iff
    (S:Finset (M4 d k)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (ρ:V 2 d→ₗ[ZMod 2] W) (hthin:thinHyp (pairReps S) ρ) :
    RelationDecisionBridge.ApproxInstant S ↔
      (outerGram (pairReps S) (fun s=>low s.1)).det≠0 ∧
      (outerGram (involReps S) (fun r=>r.val.2)).det≠0 := by
  constructor
  · intro h
    obtain ⟨t,_,ht⟩:=periodic_cayley_approx_instant mixedB mixed_add mixed_symm mixed_unit mixed_sum
      S h0 hs (mixed_spectrum_integer S hs) h
    exact ((ordinary_thin_instant_iff S h0 hs ρ hthin t).mp ht).2
  · intro h ε hε
    refine ⟨Real.pi/4,by positivity,?_⟩
    have hh:=(ordinary_thin_instant_iff S h0 hs ρ hthin (Real.pi/4)).mpr ⟨mixed_quarter_pos,h⟩
    intro i j; rw [hh i j,sub_self,abs_zero]; exact hε

theorem ordinary_thin_approx_random_iff
    (S:Finset (M4 d k)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (ρ:V 2 d→ₗ[ZMod 2] W) (hthin:thinHyp (pairReps S) ρ) :
    RelationDecisionBridge.ApproxRandom S ↔
      (outerGram (pairReps S) (fun s=>low s.1)).det≠0 ∧
      (outerGram (involReps S) (fun r=>r.val.2)).det≠0 := by
  constructor
  · intro h
    obtain ⟨L,hL,t,w,_,hw,hm,hu⟩:=periodic_cayley_approx_random
      mixedB mixed_add mixed_symm mixed_unit mixed_sum S h0 hs (mixed_spectrum_integer S hs) h
    letI : Fintype L := hL
    let μ:=finiteLaw t w
    letI : IsProbabilityMeasure μ := finiteLaw_probability t w hw hm
    have hb : ∀ i j:M4 d k,(∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) t i j‖^2 ∂μ)=
        1/(Fintype.card (M4 d k):ℝ) := by
      intro i j; rw [show μ=finiteLaw t w from rfl,finiteLaw_integral t w hw,hu]
    exact ((ordinary_thin_borel_iff S h0 hs ρ hthin μ).mp hb).2
  · intro h ε hε
    refine ⟨PUnit,inferInstance,fun _=>Real.pi/4,fun _=>1,fun _=>by positivity,
      fun _=>by norm_num,by simp,?_⟩
    have hh:=(ordinary_thin_instant_iff S h0 hs ρ hthin (Real.pi/4)).mpr ⟨mixed_quarter_pos,h⟩
    intro i j
    simpa [hh i j] using hε

#print axioms mixed_spectrum_integer
#print axioms finiteLaw_probability
#print axioms finiteLaw_integral
#print axioms ordinary_thin_approx_instant_iff
#print axioms ordinary_thin_approx_random_iff
end ThinQuotient
