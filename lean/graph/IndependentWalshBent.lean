import IndependentWalshDyadic
import Mathlib.Algebra.Ring.Int.Parity

/-! Explicit hyperbolic quadratic support. Every Walsh coefficient has the
same prescribed dyadic valuation. This is the reusable algebraic core of the
sharp fastest-clock construction. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge AddChar
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh

def bentSupport (n:ℕ) : Finset (V 2 n×V 2 n) :=
  Finset.univ.filter fun x=>dot x.1 x.2=1

def bentWalsh (a b:V 2 n):ℤ :=
  ∑ x∈bentSupport n, bsign (dot a x.1+dot b x.2)

def bentQuotient (r:ℕ) (a b:V 2 (r+1)):ℤ :=
  if a=0 ∧ b=0 then (2:ℤ)^(r+1)-1 else -bsign (dot a b)

theorem ch_dot (a b:V 2 n):ch a b=chi (dot a b) := char_mul_sum _ _

theorem bent_full_sum (a b:V 2 n):
    (∑ x:V 2 n×V 2 n,(bsign (dot a x.1+dot b x.2):ℂ))=
      if a=0 ∧ b=0 then (2:ℂ)^n*(2:ℂ)^n else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [bsign_char,map_add_eq_mul (ZMod.stdAddChar (N:=2)),←ch_dot]
  simp_rw [←Finset.mul_sum,vector_sum,←Finset.sum_mul,vector_sum]
  by_cases ha:a=0 <;> by_cases hb:b=0 <;> simp [ha,hb]

theorem bent_twisted_sum (a b:V 2 n):
    (∑ x:V 2 n×V 2 n,(bsign (dot a x.1+dot b x.2+dot x.1 x.2):ℂ))=
      (2:ℂ)^n*(bsign (dot a b):ℂ) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have hh (v u:V 2 n):dot a u+dot b v+dot u v=dot (a+v) u+dot b v := by
    rw [dot_add_l,dot_symm u v]
    abel
  simp_rw [hh,bsign_char,map_add_eq_mul (ZMod.stdAddChar (N:=2)),
    ←ch_dot,←Finset.sum_mul,vector_sum]
  rw [Finset.sum_eq_single (-a)]
  · simp only [add_neg_cancel,if_true]
    have h0 : -a=a := by funext i; change -(a i)=a i; generalize a i=z; fin_cases z <;> rfl
    rw [h0,ch_symm b a]
    unfold ch; rw [char_mul_sum]; norm_num
  · intro v hv hne
    rw [if_neg (fun h=>hne (eq_neg_of_add_eq_zero_right h)),zero_mul]
  · simp

theorem bent_indicator_split (a b:V 2 n) :
    2*(bentWalsh a b:ℂ)=
      (∑ x:V 2 n×V 2 n,(bsign (dot a x.1+dot b x.2):ℂ)) -
      ∑ x:V 2 n×V 2 n,(bsign (dot a x.1+dot b x.2+dot x.1 x.2):ℂ) := by
  unfold bentWalsh bentSupport
  rw [Int.cast_sum,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  rw [bsign_add (dot a x.1+dot b x.2) (dot x.1 x.2),Int.cast_mul]
  generalize dot a x.1+dot b x.2=y
  generalize dot x.1 x.2=z
  fin_cases z
  · change (if (0:ZMod 2)=1 then (2:ℂ)*(bsign y:ℂ) else 0)=
      (bsign y:ℂ)-(bsign y:ℂ)*(bsign (0:ZMod 2):ℂ)
    norm_num [bsign]
  · change (if (1:ZMod 2)=1 then (2:ℂ)*(bsign y:ℂ) else 0)=
      (bsign y:ℂ)-(bsign y:ℂ)*(bsign (1:ZMod 2):ℂ)
    norm_num [bsign]; split <;> simp_all <;> ring

theorem bentWalsh_formula (r:ℕ) (a b:V 2 (r+1)):
    bentWalsh a b=(2:ℤ)^r*bentQuotient r a b := by
  have hh:=bent_indicator_split a b
  rw [bent_full_sum,bent_twisted_sum] at hh
  apply Int.cast_injective (α:=ℂ)
  push_cast
  unfold bentQuotient
  by_cases ha:a=0 ∧ b=0
  · rcases ha with ⟨rfl,rfl⟩
    simp [dot,bsign,pow_succ] at hh ⊢
    linear_combination hh/2
  · simp [ha,pow_succ] at hh ⊢
    linear_combination hh/2

theorem bentQuotient_odd (r:ℕ) (a b:V 2 (r+1)): Odd (bentQuotient r a b) := by
  unfold bentQuotient
  split_ifs
  · refine ⟨(2:ℤ)^r-1,?_⟩
    rw [pow_succ]
    ring
  · unfold bsign
    split <;> norm_num [Int.odd_iff]

theorem bentWalsh_odd_scale (r:ℕ) (a b:V 2 (r+1)):
    ∃ c:ℤ,Odd c ∧ bentWalsh a b=(2:ℤ)^r*c :=
  ⟨bentQuotient r a b,bentQuotient_odd r a b,bentWalsh_formula r a b⟩

#print axioms bent_full_sum
#print axioms bent_twisted_sum
#print axioms bent_indicator_split
#print axioms bentWalsh_formula
#print axioms bentQuotient_odd
#print axioms bentWalsh_odd_scale
end NaturalClock.IndependentWalsh
