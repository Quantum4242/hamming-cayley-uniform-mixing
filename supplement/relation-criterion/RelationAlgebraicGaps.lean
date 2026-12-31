import RelationPhaseAnchor
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Local spectra and Fourier coefficients belong to the actual algebraic
closure of the rationals. This is crucial: factor tests over all of ℂ would
not be the arithmetic decision problem. -/
noncomputable section
open Finset Classical AddChar ZMod BentFourier Polynomial
open scoped BigOperators ComplexConjugate
namespace RelationKernel

abbrev CA := algebraicClosure ℚ ℂ
abbrev RA := algebraicClosure ℚ ℝ

theorem chi_power {n:ℕ} [NeZero n] (a : ZMod n) : chi a ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp [nsmul_eq_mul,ZMod.natCast_self]

theorem chi_algebraic {n:ℕ} [NeZero n] (a : ZMod n) : chi a ∈ CA := by
  apply mem_algebraicClosure_iff.mpr
  refine ⟨X^n-C (1:ℚ), X_pow_sub_C_ne_zero (NeZero.pos n) _, ?_⟩
  simp [chi_power]

def chiCA {n:ℕ} [NeZero n] (a:ZMod n) : CA := ⟨chi a,chi_algebraic a⟩

theorem conj_chi {n:ℕ} [NeZero n] (a:ZMod n) : conj (chi a)=chi (-a) := by
  change conj ((ZMod.toCircle a:Circle):ℂ)=((ZMod.toCircle (-a):Circle):ℂ)
  rw [map_neg_eq_inv,Circle.coe_inv_eq_conj]

/-- Algebraic field coefficient with no branch choices. -/
def localCoeff {n:ℕ} [NeZero n] (k x : ZMod n) : CA :=
  (n:CA)⁻¹ * chiCA (k*(-x))

theorem localCoeff_coe {n:ℕ} [NeZero n] (k x:ZMod n) :
    (localCoeff k x : ℂ)=(n:ℂ)⁻¹*chi (k*(-x)) := by
  change algebraMap CA ℂ (localCoeff k x) = _
  simp [localCoeff,chiCA]

theorem localCoeff_conj {n:ℕ} [NeZero n] (k x:ZMod n) :
    (localCoeff (-k) x : ℂ)=conj (localCoeff k x : ℂ) := by
  rw [localCoeff_coe,localCoeff_coe,map_mul,map_inv₀,conj_chi]
  simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (orders:ι→ℕ) [∀ i,NeZero (orders i)]
variable (S:∀ i,Finset (ZMod (orders i)))

def localLambdaCA (i:ι) (k:ZMod (orders i)) : CA :=
  ∑ x∈S i, chiCA (k*x)

theorem localLambdaCA_coe (i:ι) (k:ZMod (orders i)) :
    (localLambdaCA orders S i k:ℂ)=localLambda orders S i k := by
  change algebraMap CA ℂ (localLambdaCA orders S i k)=_
  simp [localLambdaCA,localLambda,chiCA]

theorem localLambda_real (hs:∀ i x,x∈S i → -x∈S i)
    (i:ι) (k:ZMod (orders i)) :
    conj (localLambda orders S i k)=localLambda orders S i k := by
  unfold localLambda
  rw [map_sum]
  simp_rw [conj_chi,← mul_neg]
  apply Finset.sum_bij (fun x _=>-x)
  · intro a ha; exact hs i a ha
  · intro a ha b hb h; exact neg_injective h
  · intro b hb; exact ⟨-b,hs i b hb,neg_neg b⟩
  · intros; rfl

theorem gapLambda_real (hs:∀ i x,x∈S i → -x∈S i)
    (i:ι) (k:ZMod (orders i)) :
    ((gapLambda orders S i k).re:ℂ)=gapLambda orders S i k := by
  apply Complex.conj_eq_iff_re.mp
  simp [gapLambda,localLambda_real orders S hs]

theorem gapLambda_mem_RA (hs:∀ i x,x∈S i → -x∈S i)
    (i:ι) (k:ZMod (orders i)) :
    (gapLambda orders S i k).re ∈ RA := by
  apply (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)).mp
  change ((gapLambda orders S i k).re:ℂ) ∈ CA
  rw [gapLambda_real orders S hs]
  have h := (localLambdaCA orders S i k-localLambdaCA orders S i 0).property
  have hc : ((localLambdaCA orders S i k-localLambdaCA orders S i 0:CA):ℂ) =
      gapLambda orders S i k := by
    exact congrArg₂ Sub.sub (localLambdaCA_coe orders S i k) (localLambdaCA_coe orders S i 0)
  exact hc ▸ h

def gapReal (hs:∀ i x,x∈S i → -x∈S i)
    (i:ι) (k:ZMod (orders i)) : RA :=
  ⟨(gapLambda orders S i k).re,gapLambda_mem_RA orders S hs i k⟩

theorem gapReal_coe (hs:∀ i x,x∈S i → -x∈S i)
    (i:ι) (k:ZMod (orders i)) :
    ((gapReal orders S hs i k:ℝ):ℂ)=gapLambda orders S i k :=
  gapLambda_real orders S hs i k

#print axioms chi_algebraic
#print axioms localCoeff_coe
#print axioms localCoeff_conj
#print axioms localLambdaCA_coe
#print axioms localLambda_real
#print axioms gapLambda_mem_RA
#print axioms gapReal_coe
end RelationKernel
