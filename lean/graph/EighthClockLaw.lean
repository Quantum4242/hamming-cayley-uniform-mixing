import EighthClockParity
import StructuralBorelCore

/-! Reduction of arbitrary probability laws supported on odd eighth clocks
to a two-point equal mixture, and an exact retained-character test. -/
noncomputable section
open Finset Classical NaturalClock SwitchCorrelation RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {G:Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (b:G→G→ℂ)
variable (ba:∀ x y z,b (x+y) z=b x z*b y z)
variable (bs:∀ x y,b x y=b y x)
variable (bu:∀ x y,b x y*conj (b x y)=1)
variable (bo:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)
variable (h4:∀ x:G,(x+x)+(x+x)=0)
variable (P:Finset G) (I:Finset (TT G))
variable (hp:Disjoint P (P.image Neg.neg))
variable (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
variable (hs:∀ x∈connections P I,-x∈connections P I)
variable (hz:0∉connections P I)

include ba bs bu in
theorem corr_conj (S:Finset G) (hS:∀ x∈S,-x∈S) (t:ℝ) (e:G) :
    conj (physicalCorr b S t e)=physicalCorr b S t e := by
  have hc (x:G) : conj (physicalPhase b S t x)=physicalPhase b S (-t) x := by
    unfold physicalPhase
    rw [←Complex.exp_conj,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,lam_real b ba bs bu S hS]
    push_cast; congr 1; ring
  calc
    conj (physicalCorr b S t e)=physicalCorr b S (-t) e := by
      unfold physicalCorr correlation
      rw [map_sum]
      apply sum_congr rfl
      intro x _
      rw [map_mul,hc,hc]
    _ = _ := corr_even b ba bs bu S hS t e

include ba bs bu h4 in
theorem displacement_char_sign (e:G) :
    b e (displacement P I)=1 ∨ b e (displacement P I)= -1 := by
  apply roots_two
  rw [bs e _,pow_two,← ba,displacement_torsion b ba bs bu h4 P I,layer_bzero b ba bu]

include ba bs bu h4 hp hi hs hz bo in
theorem retained_necessary (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hclock:∀ᵐ t ∂μ,SwitchClockLogic.locked t)
    (h:∀ g:G,(∫ t,cayleyProb (connections P I) t g ∂μ)=1/(Fintype.card G:ℝ)) :
    ∀ e:G,e≠0 → b e (displacement P I)=1 →
      physicalCorr b (connections P I) (Real.pi/8) e=0 := by
  intro e he hsign
  have hae : ∀ᵐ t ∂μ,(physicalCorr b (connections P I) t e).re=
      (physicalCorr b (connections P I) (Real.pi/8) e).re := by
    filter_upwards [hclock] with t ht
    rcases odd_eighth_corr b ba bs bu h4 P I hp hi hs t ht with h1|h2
    · rw [h1 e]
    · rw [h2 e,hsign,one_mul]
  have hm := real_corr_moment b ba bs bu bo (connections P I) hz hs μ h e he
  rw [integral_congr_ae hae,integral_const] at hm
  have hre : (physicalCorr b (connections P I) (Real.pi/8) e).re=0 := by simpa using hm
  have hc:=corr_conj b ba bs bu (connections P I) hs (Real.pi/8) e
  apply Complex.ext
  · simpa using hre
  · have him:=congrArg Complex.im hc
    simp only [Complex.conj_im] at him
    simp; linarith

include ba bs bu h4 hp hi hs hz bo in
theorem retained_sufficient
    (h:∀ e:G,e≠0 → b e (displacement P I)=1 →
      physicalCorr b (connections P I) (Real.pi/8) e=0) :
    ∀ x y:G,
      (‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(connections P I):Set G)).adjMatrix ℂ) (Real.pi/8) x y‖^2+
       ‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(connections P I):Set G)).adjMatrix ℂ) (3*Real.pi/8) x y‖^2)/2
        = (Fintype.card G:ℝ)⁻¹ := by
  let w:Fin 2→ℝ:=fun _=>1/2
  let t:Fin 2→ℝ:=fun j=>if j=0 then Real.pi/8 else 3*Real.pi/8
  have hw: ∑ j,w j=1 := by norm_num [w,Fin.sum_univ_two]
  have hmix: ∀ x y:G,∑ j,w j*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set G)).adjMatrix ℂ) (t j) x y‖^2 =
      (Fintype.card G:ℝ)⁻¹ := by
    apply (finite_mixture_iff_corr b ba bs bu bo _ hz hs t w hw).mpr
    intro e he
    rw [Fin.sum_univ_two]
    simp only [w,t,Fin.isValue,if_pos rfl,show (1:Fin 2)≠0 by decide,if_false]
    have hshift:physicalCorr b (connections P I) (3*Real.pi/8) e=
        b e (displacement P I)*physicalCorr b (connections P I) (Real.pi/8) e := by
      rw [show 3*Real.pi/8= -(Real.pi/8)+Real.pi/2 by ring,
        half_shift_corr b ba bs bu h4 P I hp hi,corr_even b ba bs bu _ hs]
    rw [hshift]
    rcases displacement_char_sign b ba bs bu h4 P I e with hh|hh
    · simp [hh,h e he hh]
    · rw [hh]; ring
  intro x y
  have hxy:=hmix x y
  rw [Fin.sum_univ_two] at hxy
  simp only [w,t,Fin.isValue,if_pos rfl,show (1:Fin 2)≠0 by decide,if_false] at hxy
  linarith

#print axioms corr_conj
#print axioms retained_necessary
#print axioms retained_sufficient
end EighthClock
