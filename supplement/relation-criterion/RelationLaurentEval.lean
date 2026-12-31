import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Analysis.Complex.Circle
import Mathlib.FieldTheory.AlgebraicClosure

/-! Generic Laurent evaluation interface for independent clocks.
The representation and evaluation follow the existing QWM06
CyclePilotLaurentTime module, factored here to avoid spectral-graph dependencies.
-/
noncomputable section
namespace RelationLaurentEval
open Finset
open scoped BigOperators ComplexConjugate

abbrev CA := ↥(algebraicClosure ℚ ℂ)
abbrev Laurent (K ν : Type*) [Semiring K] := AddMonoidAlgebra K (ν → ℤ)
variable {ν K : Type*} [Fintype ν] [Field K] [Algebra K ℂ]

def wordPhase (z : ν → Circle) (a : ν → ℤ) : Circle :=
  ∏ i, (z i) ^ (a i)

theorem wordPhase_zero (z : ν → Circle) : wordPhase z 0 = 1 := by
  simp [wordPhase]

theorem wordPhase_add (z : ν → Circle) (a b : ν → ℤ) :
    wordPhase z (a + b) = wordPhase z a * wordPhase z b := by
  simp only [wordPhase, Pi.add_apply, zpow_add]
  exact Finset.prod_mul_distrib

def phaseMonoidHom (z : ν → Circle) : Multiplicative (ν → ℤ) →* ℂ where
  toFun a := (wordPhase z a.toAdd : ℂ)
  map_one' := by change (wordPhase z 0 : ℂ)=1; rw [wordPhase_zero,Circle.coe_one]
  map_mul' a b := by
    change (wordPhase z (a.toAdd + b.toAdd) : ℂ) =
      (wordPhase z a.toAdd : ℂ)*(wordPhase z b.toAdd : ℂ)
    rw [wordPhase_add, Circle.coe_mul]

def eval (z : ν → Circle) : Laurent K ν →ₐ[K] ℂ :=
  AddMonoidAlgebra.lift K ℂ (ν → ℤ) (phaseMonoidHom z)

theorem eval_sum (z : ν → Circle) (p : Laurent K ν) :
    eval z p = ∑ a ∈ p.coeff.support, algebraMap K ℂ (p.coeff a) * (wordPhase z a : ℂ) := by
  rfl

@[simp] theorem eval_single (z : ν → Circle) (a : ν → ℤ) (c : K) :
    eval z (AddMonoidAlgebra.single a c : Laurent K ν) =
      algebraMap K ℂ c * (wordPhase z a : ℂ) := by
  rw [eval, AddMonoidAlgebra.lift_single, Algebra.smul_def]
  rfl

omit [Fintype ν] in
theorem circle_exp_sum (S : Finset ν) (f : ν → ℝ) :
    Circle.exp (∑ i∈S,f i) = ∏ i∈S,Circle.exp (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha,Circle.exp_add,ih]

def freq (β : ν → ℝ) (a : ν → ℤ) : ℝ := ∑ i, (a i : ℝ) * β i

def timePhase (β : ν → ℝ) (t : ℝ) : ν → Circle := fun i => Circle.exp (β i * t)

theorem wordPhase_time (β : ν → ℝ) (a : ν → ℤ) (t : ℝ) :
    wordPhase (timePhase β t) a = Circle.exp (freq β a * t) := by
  unfold wordPhase timePhase freq
  simp_rw [← Circle.exp_intCast_mul,← circle_exp_sum,
    show ∀ i,(a i:ℝ)*(β i*t)=((a i:ℝ)*β i)*t by intro; ring,← sum_mul]

theorem eval_single_time (β : ν → ℝ) (t : ℝ) (a : ν → ℤ) (c : K) :
    eval (timePhase β t) (AddMonoidAlgebra.single a c : Laurent K ν) =
      algebraMap K ℂ c * Complex.exp ((freq β a * t : ℝ) * Complex.I) := by
  rw [eval_single,wordPhase_time,Circle.coe_exp]

theorem eval_sum_time (β : ν → ℝ) (t : ℝ) (p : Laurent K ν) :
    eval (timePhase β t) p =
      ∑ a ∈ p.coeff.support, algebraMap K ℂ (p.coeff a) *
        Complex.exp ((freq β a * t : ℝ) * Complex.I) := by
  simp only [eval_sum, wordPhase_time, Circle.coe_exp]

theorem ca_algebraMap (c : CA) : algebraMap CA ℂ c = (c : ℂ) := rfl

/-! Reciprocal-evaluation interface adapted from QWM06
CyclePilotLaurentStar; also restrict complex conjugation to CA. -/

theorem wordPhase_neg (z : ν → Circle) (a : ν → ℤ) :
    wordPhase z (-a) = (wordPhase z a)⁻¹ := by
  simp [wordPhase, zpow_neg, Finset.prod_inv_distrib]

theorem wordPhase_neg_coe (z : ν → Circle) (a : ν → ℤ) :
    (wordPhase z (-a) : ℂ) = conj (wordPhase z a : ℂ) := by
  rw [wordPhase_neg, Circle.coe_inv_eq_conj]

def reverse (σ : K ≃+* K) : Laurent K ν ≃+* Laurent K ν :=
  (AddMonoidAlgebra.mapDomainRingEquiv K (AddEquiv.neg (ν → ℤ))).trans
    (AddMonoidAlgebra.mapRingEquiv (ν → ℤ) σ)

omit [Fintype ν] [Algebra K ℂ] in
@[simp] theorem reverse_single (σ : K ≃+* K) (a : ν → ℤ) (c : K) :
    reverse σ (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (-a) (σ c) := by
  simp [reverse]

theorem eval_reverse (σ : K ≃+* K)
    (hσ : ∀ c,algebraMap K ℂ (σ c)=conj (algebraMap K ℂ c))
    (z : ν → Circle) (p : Laurent K ν) :
    eval z (reverse σ p) = conj (eval z p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [map_add,hp,hq]
  | single a c => rw [reverse_single,eval_single,eval_single,hσ,wordPhase_neg,Circle.coe_inv_eq_conj,map_mul]

theorem caConj_mem (c : CA) : conj (c : ℂ) ∈ algebraicClosure ℚ ℂ := by
  exact (map_mem_algebraicClosure_iff (Complex.conjAe.restrictScalars ℚ).toAlgHom).2 c.2

def caConj : CA ≃+* CA where
  toFun c := ⟨conj (c : ℂ), caConj_mem c⟩
  invFun c := ⟨conj (c : ℂ), caConj_mem c⟩
  left_inv c := by ext; simp
  right_inv c := by ext; simp
  map_mul' c d := by ext; simp
  map_add' c d := by ext; simp

theorem caConj_algebraMap (c : CA) :
    algebraMap CA ℂ (caConj c) = conj (algebraMap CA ℂ c) := rfl

theorem eval_reverse_ca (z : ν → Circle) (p : Laurent CA ν) :
    eval z (reverse caConj p) = conj (eval z p) :=
  eval_reverse caConj caConj_algebraMap z p

#print axioms wordPhase_neg_coe
#print axioms eval_reverse
#print axioms caConj
#print axioms eval_reverse_ca
#print axioms wordPhase_add
#print axioms eval_single
#print axioms eval_sum
#print axioms wordPhase_time
#print axioms eval_single_time
#print axioms eval_sum_time
#print axioms ca_algebraMap
end RelationLaurentEval
