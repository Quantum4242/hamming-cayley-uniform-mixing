import StructuralBorelCore
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Algebra.Field.Periodic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Exact previously certified operational definitions extracted without
the unrelated general spectral decision machinery. The following periodic
compactness proof bodies are identical to SwitchApproximation. -/
noncomputable section
open Finset Set Classical MeasureTheory
open scoped BigOperators
namespace TimeDomain
def domain (neg zero : Bool) : Set ℝ :=
  {t | 0<t ∨ (neg=true ∧ t<0) ∨ (zero=true ∧ t=0)}

end TimeDomain
namespace RelationDecisionBridge
variable {G:Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

def ApproxInstant (C:Finset G) : Prop :=
  ∀ ε:ℝ,0<ε → ∃ t:ℝ,0<t ∧ ∀ x y:G,
    |‖CyclePilotMatrix.evolution ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) t x y‖^2
      -1/(Fintype.card G:ℝ)|<ε

def ApproxRandom (C:Finset G) : Prop :=
  ∀ ε:ℝ,0<ε→∃ (J:Type) (_:Fintype J) (t p:J→ℝ),
    (∀ j,0<t j) ∧ (∀ j,0≤p j) ∧ (∑ j,p j)=1 ∧
    ∀ x y:G, |(∑ j,p j*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) (t j) x y‖^2)-
      1/(Fintype.card G:ℝ)|<ε

def CayleyOrdinaryLaw (C:Finset G) (neg zero:Bool) : Prop :=
  ∃ μ:Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ t ∂μ,t∈TimeDomain.domain neg zero) ∧
    ∀ x y:G, (∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) t x y‖^2 ∂μ)=
      1/(Fintype.card G:ℝ)

end RelationDecisionBridge

/-! Periodic finite-dimensional physical observables: compactification
removes the gap between arbitrary precision and exact positive-time laws.
This argument applies to any periodic Cayley probability orbit. -/
namespace PeriodicMixing
variable {X D:Type} [Fintype X] [TopologicalSpace D] [CompactSpace D]

def convexReadout (F:D→X→ℝ) (k:ℕ) (a:stdSimplex ℝ (Fin k) × (Fin k→D)) : X→ℝ :=
  ∑ j,a.1.val j • F (a.2 j)

theorem convexReadout_continuous (F:D→X→ℝ) (hF:Continuous F) (k:ℕ) :
    Continuous (convexReadout F k) := by
  unfold convexReadout
  apply continuous_finsetSum _
  intro j hj
  exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).smul
    (hF.comp ((continuous_apply j).comp continuous_snd))

theorem compact_convex_range (F:D→X→ℝ) (hF:Continuous F) :
    IsCompact (convexHull ℝ (Set.range F)) := by
  have he : convexHull ℝ (Set.range F) =
      ⋃ k:Fin (Fintype.card X+2),Set.range (convexReadout F k.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨J,hJ,y,p,hy,hind,hp,hm,hs⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let _ : Fintype J := hJ
      have hj : Fintype.card J≤Fintype.card X+1 := hind.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1 |>.trans (by simp))
      let k : Fin (Fintype.card X+2) := ⟨Fintype.card J,by omega⟩
      let e := Fintype.equivFin J
      choose z hz using fun j=>hy ⟨j,rfl⟩
      have hp' : (fun i:Fin k.val=>p (e.symm i))∈stdSimplex ℝ (Fin k.val) := by
        refine ⟨fun i=>(hp (e.symm i)).le,?_⟩
        rw [Fintype.sum_equiv e.symm _ p (fun _=>rfl),hm]
      refine Set.mem_iUnion.mpr ⟨k,⟨(⟨_,hp'⟩,fun i=>z (e.symm i)),?_⟩⟩
      unfold convexReadout
      change (∑ i:Fin k.val,p (e.symm i) • F (z (e.symm i)))=x
      simp_rw [hz]
      rw [Fintype.sum_equiv e.symm _ (fun j=>p j • y j) (fun _=>rfl),hs]
    · intro hx
      obtain ⟨k,a,rfl⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype a.1.val
        (fun j=>F (a.2 j)) a.1.property.1 a.1.property.2
        (fun j=>⟨a.2 j,rfl⟩) rfl
  rw [he]
  exact isCompact_iUnion (fun k=>isCompact_range (convexReadout_continuous F hF k.val))

variable (F:ℝ→X→ℝ) (P:ℝ) (hp:0<P) (hc:Continuous F)
  (hper:Function.Periodic F P)

include hp hc hper in
theorem periodic_range_compact : IsCompact (Set.range F) := by
  rw [← hper.image_Icc hp 0]
  exact isCompact_Icc.image hc

include hp hc hper in
theorem periodic_hull_compact : IsCompact (convexHull ℝ (Set.range F)) := by
  let D := Set.Icc (0:ℝ) (0+P)
  have hD : IsCompact D := isCompact_Icc
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let f : D→X→ℝ := fun t=>F t.val
  have hr : Set.range f=Set.range F := by
    rw [← hper.image_Icc hp 0]
    ext x
    constructor
    · rintro ⟨⟨t,ht⟩,rfl⟩; exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩; exact ⟨⟨t,ht⟩,rfl⟩
  rw [← hr]
  exact compact_convex_range f (hc.comp continuous_subtype_val)

include hp hc hper in
theorem periodic_limit_instant
    (h:∀ ε:ℝ,0<ε→∃ t:ℝ,0<t∧dist (F t) 0<ε) :
    ∃ t:ℝ,0<t∧F t=0 := by
  have hz : (0:X→ℝ)∈closure (Set.range F) := by
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨t,_,ht⟩:=h ε he
    exact ⟨F t,Set.mem_range_self _,by simpa [dist_comm] using ht⟩
  rw [(periodic_range_compact F P hp hc hper).isClosed.closure_eq] at hz
  obtain ⟨t,ht⟩:=hz
  obtain ⟨u,hu,he⟩:=hper.exists_mem_Ioc hp t 0
  exact ⟨u,hu.1,he.symm.trans ht⟩

include hp hc hper in
theorem periodic_limit_random
    (h:∀ ε:ℝ,0<ε→∃ (J:Type) (_:Fintype J) (t w:J→ℝ),
      (∀ j,0<t j) ∧ (∀ j,0≤w j) ∧ (∑ j,w j)=1 ∧ dist (∑ j,w j • F (t j)) 0<ε) :
    ∃ (J:Type) (_:Fintype J) (t w:J→ℝ),
      (∀ j,0<t j) ∧ (∀ j,0≤w j) ∧ (∑ j,w j)=1 ∧ (∑ j,w j • F (t j))=0 := by
  have hz : (0:X→ℝ)∈closure (convexHull ℝ (Set.range F)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨J,hJ,t,w,_,hw,hm,hh⟩:=h ε he
    let _ : Fintype J := hJ
    refine ⟨∑ j,w j • F (t j),mem_convexHull_of_exists_fintype w
      (fun j=>F (t j)) hw hm (fun j=>⟨t j,rfl⟩) rfl,?_⟩
    simpa [dist_comm] using hh
  rw [(periodic_hull_compact F P hp hc hper).isClosed.closure_eq] at hz
  obtain ⟨J,hJ,y,w,hy,_,hw,hm,hs⟩:=eq_pos_convex_span_of_mem_convexHull hz
  let _ : Fintype J := hJ
  choose t ht using fun j=>hy ⟨j,rfl⟩
  choose u hu he using fun j=>hper.exists_mem_Ioc hp (t j) 0
  refine ⟨J,hJ,u,w,fun j=>(hu j).1,fun j=>(hw j).le,hm,?_⟩
  simpa only [← he,ht] using hs

#print axioms compact_convex_range
#print axioms periodic_limit_instant
#print axioms periodic_limit_random
end PeriodicMixing

namespace SwitchCorrelation
open NaturalClock RelationKernel
variable {G:Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (b:G→G→ℂ)
variable (badd:∀ x y z,b (x+y) z=b x z*b y z)
variable (bsymm:∀ x y,b x y=b y x)
variable (bunit:∀ x y,b x y*starRingEnd ℂ (b x y)=1)
variable (bsum:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)

def realFeature (S:Finset G) (t:ℝ) (g:G) : ℝ :=
  cayleyProb S t g-1/(Fintype.card G:ℝ)

include badd bsymm bunit bsum in
theorem realFeature_continuous (S:Finset G) (h0:0∉S) (hs:∀ x∈S,-x∈S) :
    Continuous (realFeature S) := by
  apply continuous_pi
  intro g
  have h (t:ℝ) : realFeature S t g =
      (fourierEnergy b (physicalPhase b S t) (-g)).re/(Fintype.card G:ℝ)^2-1/(Fintype.card G:ℝ) := by
    have hread:=congrArg Complex.re (physical_fourier_readout b badd bsymm bunit bsum S h0 hs t (-g))
    simp only [neg_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hread
    unfold realFeature
    rw [← hread]
    have hn : (Fintype.card G:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    field_simp
  simp_rw [h]
  unfold fourierEnergy energy physicalPhase
  fun_prop

include badd bsymm bunit bsum in
theorem realFeature_periodic (S:Finset G) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (hInt:∀ a:G,∃ n:ℤ,CayleyPhysical.lam b S a=(n:ℂ)) :
    Function.Periodic (realFeature S) (2*Real.pi) := by
  intro t
  have hph : physicalPhase b S (t+2*Real.pi)=physicalPhase b S t := by
    funext a
    obtain ⟨n,hn⟩:=hInt a
    rw [physicalPhase,physicalPhase,hn]
    push_cast
    rw [show Complex.I*((t:ℂ)+2*(Real.pi:ℂ))*(n:ℂ)=
      Complex.I*(t:ℂ)*(n:ℂ)+(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  funext g
  unfold realFeature
  congr 1
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G:ℂ)≠0))
  simpa only [hph,neg_neg] using
    (physical_fourier_readout b badd bsymm bunit bsum S h0 hs (t+2*Real.pi) (-g)).trans
      (by rw [hph]; simpa only [neg_neg] using (physical_fourier_readout b badd bsymm bunit bsum S h0 hs t (-g)).symm)

theorem realFeature_law {J:Type} [Fintype J] (S:Finset G) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (t w:J→ℝ) (hm:∑ j,w j=1) (x y:G) :
    (∑ j,w j • realFeature S (t j)) (y-x)=
    (∑ j,w j*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set G)).adjMatrix ℂ) (t j) x y‖^2)-
      1/(Fintype.card G:ℝ) := by
  rw [Finset.sum_apply]
  simp_rw [Pi.smul_apply,smul_eq_mul,realFeature,mul_sub,sum_sub_distrib,←sum_mul,
    hm,one_mul,cayleyProb,←ordinary_translation S h0 hs]

include badd bsymm bunit bsum in
theorem periodic_cayley_approx_instant (S:Finset G) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (hInt:∀ a:G,∃ n:ℤ,CayleyPhysical.lam b S a=(n:ℂ))
    (h:RelationDecisionBridge.ApproxInstant S) :
    ∃ t:ℝ,0<t∧∀ x y:G,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set G)).adjMatrix ℂ) t x y‖^2=1/(Fintype.card G:ℝ) := by
  have hh : ∀ ε:ℝ,0<ε→∃ t:ℝ,0<t∧dist (realFeature S t) 0<ε := by
    intro ε he
    obtain ⟨t,ht,happ⟩:=h ε he
    refine ⟨t,ht,?_⟩
    rw [dist_pi_lt_iff he]
    intro g
    simpa [realFeature,cayleyProb,Real.dist_eq] using happ 0 g
  obtain ⟨t,ht,hz⟩:=PeriodicMixing.periodic_limit_instant (realFeature S) (2*Real.pi)
    (by positivity) (realFeature_continuous b badd bsymm bunit bsum S h0 hs)
    (realFeature_periodic b badd bsymm bunit bsum S h0 hs hInt) hh
  refine ⟨t,ht,?_⟩
  intro x y
  have hread := congrFun hz (y-x)
  simp only [realFeature,cayleyProb,Pi.zero_apply,←ordinary_translation S h0 hs,sub_eq_zero] at hread
  exact hread

include badd bsymm bunit bsum in
theorem periodic_cayley_approx_random (S:Finset G) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (hInt:∀ a:G,∃ n:ℤ,CayleyPhysical.lam b S a=(n:ℂ))
    (h:RelationDecisionBridge.ApproxRandom S) :
    ∃ (J:Type) (_:Fintype J) (t w:J→ℝ),
      (∀ j,0<t j) ∧ (∀ j,0≤w j) ∧ (∑ j,w j)=1 ∧
      ∀ x y:G,∑ j,w j*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set G)).adjMatrix ℂ) (t j) x y‖^2=1/(Fintype.card G:ℝ) := by
  have hh : ∀ ε:ℝ,0<ε→∃ (J:Type) (_:Fintype J) (t w:J→ℝ),
    (∀ j,0<t j) ∧ (∀ j,0≤w j) ∧ (∑ j,w j)=1 ∧
      dist (∑ j,w j • realFeature S (t j)) 0<ε := by
    intro ε he
    obtain ⟨J,hJ,t,w,ht,hw,hm,happ⟩:=h ε he
    let _ : Fintype J := hJ
    refine ⟨J,hJ,t,w,ht,hw,hm,?_⟩
    rw [dist_pi_lt_iff he]
    intro g
    have hread:=realFeature_law S h0 hs t w hm 0 g
    rw [sub_zero] at hread
    simpa [Real.dist_eq,hread] using happ 0 g
  obtain ⟨J,hJ,t,w,ht,hw,hm,hz⟩:=PeriodicMixing.periodic_limit_random (realFeature S) (2*Real.pi)
    (by positivity) (realFeature_continuous b badd bsymm bunit bsum S h0 hs)
    (realFeature_periodic b badd bsymm bunit bsum S h0 hs hInt) hh
  let _ : Fintype J := hJ
  refine ⟨J,hJ,t,w,ht,hw,hm,?_⟩
  intro x y
  have hread:=realFeature_law S h0 hs t w hm x y
  rw [hz,Pi.zero_apply] at hread
  exact sub_eq_zero.mp hread.symm

#print axioms realFeature_periodic
#print axioms periodic_cayley_approx_instant
#print axioms periodic_cayley_approx_random
end SwitchCorrelation
