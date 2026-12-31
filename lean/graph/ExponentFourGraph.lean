import ExponentFourProduct

/-! Physical ordinary Cayley graph theorem at π/4 from the layer derivative. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace NaturalClock
variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (b:G→G→ℂ)
variable (badd:∀ x y z,b (x+y) z=b x z*b y z)
variable (bsymm:∀ x y,b x y=b y x)
variable (bunit:∀ x y,b x y*conj (b x y)=1)
variable (bsum:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)
variable (h4:∀ x:G,(x+x)+(x+x)=0)

def connections (P:Finset G) (I:Finset (TT G)) : Finset G :=
  (P ∪ P.image Neg.neg) ∪ I.image Subtype.val

theorem lam_connections (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val)) (x:G) :
    CayleyPhysical.lam b (connections P I) x =
      (∑ s∈P, (b x s+b x (-s)))+∑ r∈I,b x r.val := by
  unfold CayleyPhysical.lam connections
  rw [Finset.sum_union hi,Finset.sum_union hp,Finset.sum_image neg_injective.injOn
    (f:=fun z => b x z) (g:=Neg.neg)]
  rw [Finset.sum_image (f:=fun z=>b x z) Subtype.val_injective.injOn,
    Finset.sum_add_distrib]

include badd bsymm bunit in
theorem phase_lam (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val)) (x:G) :
    Complex.exp (Complex.I*((Real.pi/4:ℝ):ℂ) *
      CayleyPhysical.lam b (connections P I) x)=fullPhase b P I x := by
  rw [lam_connections b P I hp hi]
  have ht : Complex.I*((Real.pi/4:ℝ):ℂ)=clockC := by
    unfold clockC
    push_cast
    ring
  rw [ht,mul_add,Complex.exp_add,Finset.mul_sum,Finset.mul_sum,Complex.exp_sum,Complex.exp_sum]
  unfold fullPhase pairPhase involPhase
  have hneg (s:G) : b x (-s)=conj (b x s) := by
    rw [bsymm x (-s),layer_bneg b badd bunit,bsymm s x]
  simp_rw [hneg]

include badd bsymm bunit bsum in
theorem ordinary_uniform_iff_fourier (S:Finset G) (t:ℝ) (f:G→ℂ)
    (hphase:∀ x,Complex.exp (Complex.I*(t:ℂ)*CayleyPhysical.lam b S x)=f x)
    (h0:0∉S) (hs:∀ x∈S,-x∈S) :
    (∀ i j,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set G)).adjMatrix ℂ) t i j‖^2=(Fintype.card G:ℝ)⁻¹)
      ↔ ∀ z,fourierEnergy b f z=(Fintype.card G:ℂ) := by
  classical
  have hBR (a x y:G) : b a (x+y)=b a x*b a y := by
    rw [bsymm a (x+y),badd,bsymm x a,bsymm y a]
  have hBneg (a x:G) : b a (-x)=b (-a) x := by
    rw [bsymm a (-x),layer_bneg b badd bunit,layer_bneg b badd bunit,bsymm x a]
  have hrow (z:G) :
      ‖CyclePilotMatrix.evolution (CayleyPhysical.adj S) t 0 (-z)‖^2 =
        (Fintype.card G:ℝ)⁻¹ ↔ fourierEnergy b f z=(Fintype.card G:ℂ) := by
    rw [CayleyPhysical.evolution_entry b hBR bsymm hBneg bsum S t 0 (-z)]
    simp_rw [CayleyPhysical.F,CayleyPhysical.G,neg_neg,hphase,
      bsymm _ 0,layer_bzero b badd bunit,one_mul]
    have hh (k:G) : f k * ((Fintype.card G:ℂ)⁻¹*b k z) =
        (Fintype.card G:ℂ)⁻¹ * (f k*b k z) := by ring
    simp_rw [hh, ← Finset.mul_sum]
    unfold fourierEnergy energy
    rw [Complex.mul_conj,← Complex.sq_norm,norm_mul,mul_pow,norm_inv,Complex.norm_natCast,
      ← Complex.ofReal_natCast,Complex.ofReal_inj]
    have hn : (Fintype.card G:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith
  constructor
  · intro h z
    have he := h 0 (-z)
    rw [ordinary_cayley_adj S h0 hs] at he
    exact (hrow z).mp he
  · intro h i j
    rw [ordinary_cayley_adj S h0 hs]
    unfold CyclePilotMatrix.evolution
    rw [cayley_exp_translation S _ i j]
    have he := (hrow (-(j-i))).mpr (h (-(j-i)))
    simpa only [neg_neg,CyclePilotMatrix.evolution] using he

include badd bsymm bunit bsum h4 in
theorem exponent_four_graph_criterion (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (h0:0∉connections P I) (hs:∀ x∈connections P I,-x∈connections P I) :
    (∀ i j,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set G)).adjMatrix ℂ) (Real.pi/4) i j‖^2=
      (Fintype.card G:ℝ)⁻¹) ↔
      Function.Injective (derivativeMap b badd bunit h4 P I) :=
  (ordinary_uniform_iff_fourier b badd bsymm bunit bsum (connections P I)
    (Real.pi/4) (fullPhase b P I) (phase_lam b badd bsymm bunit P I hp hi) h0 hs).trans
      (fullPhase_flat_iff b badd bsymm bunit (by intro x; by_cases h : x=0 <;> simpa [h] using bsum x) h4 P I)

#print axioms lam_connections
#print axioms phase_lam
#print axioms ordinary_uniform_iff_fourier
#print axioms exponent_four_graph_criterion
end NaturalClock
