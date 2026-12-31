import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! General actual matrix-exponential pushforward along an equitable partition.
    Does not depend on Hamming graph or on choices of generators. -/
noncomputable section
open Finset NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators
namespace NaturalClock

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem pow_intertwine (A : Matrix V V ℂ) (B : Matrix W W ℂ)
    (S : Matrix V W ℂ) (h : A*S=S*B) (k : ℕ) :
    A^k*S=S*B^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem exp_intertwine (A : Matrix V V ℂ) (B : Matrix W W ℂ)
    (S : Matrix V W ℂ) (h : A*S=S*B) :
    exp A * S = S * exp B := by
  let R : Matrix V V ℂ →+ Matrix V W ℂ :=
    ⟨⟨fun X => X*S, by simp⟩, fun X Y => Matrix.add_mul X Y S⟩
  let L : Matrix W W ℂ →+ Matrix V W ℂ :=
    ⟨⟨fun Y => S*Y, by simp⟩, fun X Y => Matrix.mul_add S X Y⟩
  have hcR : Continuous R := continuous_id.matrix_mul continuous_const
  have hcL : Continuous L := continuous_const.matrix_mul continuous_id
  have hA := (exp_series_hasSum_exp' (𝕂 := ℂ) A).map R hcR
  have hB := (exp_series_hasSum_exp' (𝕂 := ℂ) B).map L hcL
  have he (k : ℕ) : R ((k.factorial : ℂ)⁻¹ • A^k) =
      L ((k.factorial : ℂ)⁻¹ • B^k) := by
    change (((k.factorial : ℂ)⁻¹ • A^k) * S) = S * ((k.factorial : ℂ)⁻¹ • B^k)
    rw [Matrix.smul_mul, Matrix.mul_smul, pow_intertwine A B S h]
  change HasSum (fun k : ℕ => R ((k.factorial : ℂ)⁻¹ • A^k)) (exp A * S) at hA
  change HasSum (fun k : ℕ => L ((k.factorial : ℂ)⁻¹ • B^k)) (S * exp B) at hB
  rw [show (fun k : ℕ => R ((k.factorial : ℂ)⁻¹ • A^k)) =
    (fun k : ℕ => L ((k.factorial : ℂ)⁻¹ • B^k)) by funext k; exact he k] at hA
  exact hA.unique hB

def incidence (π : V → W) : Matrix V W ℂ :=
  fun x w => if π x=w then 1 else 0

theorem incidence_readout (π : V → W) (A : Matrix V V ℂ) (B : Matrix W W ℂ)
    (h : A * incidence π = incidence π * B) (x : V) (w : W) :
    (exp B) (π x) w =
      ∑ y ∈ (Finset.univ.filter fun z => π z=w), exp A x y := by
  have he := congrArg (fun T : Matrix V W ℂ => T x w)
    (exp_intertwine A B (incidence π) h)
  simp only [Matrix.mul_apply, incidence, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul] at he
  rw [← Finset.sum_filter] at he
  rw [Finset.sum_eq_single (π x)] at he
  · simpa using he.symm
  · intro b hb hbne
    simp [Ne.symm hbne]
  · simp

theorem scaled_incidence_readout (π : V → W) (A : Matrix V V ℂ)
    (B : Matrix W W ℂ) (h : A*incidence π=incidence π*B) (c : ℂ) (x:V) (w:W) :
    (exp (c • B)) (π x) w =
      ∑ y ∈ (Finset.univ.filter fun z => π z=w), exp (c • A) x y := by
  apply incidence_readout
  rw [Matrix.smul_mul, Matrix.mul_smul,h]

#print axioms pow_intertwine
#print axioms exp_intertwine
#print axioms incidence_readout
#print axioms scaled_incidence_readout
end NaturalClock
