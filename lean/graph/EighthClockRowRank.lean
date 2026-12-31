import EighthClockQuadratic
import Mathlib.GroupTheory.Index

/-! Every actual high spectral row has an exact radical-support energy
formula. In rank zero or one the only possible squared magnitude is
respectively 0 or 1, and 0 or 1/2. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge SwitchCorrelation
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d:ℕ}
set_option maxHeartbeats 800000

def gramHom (n:Bit d→ℤ) : Bit d→+Bit d where
  toFun:=gramMap n
  map_zero':=gramMap_zero n
  map_add':=gramMap_add n

def polar (n:Bit d→ℤ) (x y:Bit d) : ℂ := ch (gramMap n x) y

theorem polar_zero (n:Bit d→ℤ) (y:Bit d) : polar n 0 y=1 := by
  unfold polar
  rw [gramMap_zero]
  simp [ch]

theorem polar_add (n:Bit d→ℤ) (x z y:Bit d) :
    polar n (x+z) y=polar n x y*polar n z y := by
  unfold polar; rw [gramMap_add,ch_add_left]

theorem polar_add_right (n:Bit d→ℤ) (x y z:Bit d) :
    polar n x (y+z)=polar n x y*polar n x z := by
  unfold polar; rw [ch_add_right]

theorem polar_radical_eq_kernel (n:Bit d→ℤ) :
    radical (polar n) (polar_zero n) (polar_add n)=(gramHom n).ker := by
  ext x
  rw [mem_radical,AddMonoidHom.mem_ker]
  change (∀ y:Bit d,ch (gramMap n x) y=1) ↔ gramMap n x=0
  constructor
  · intro h
    by_contra hn
    have hh:=vector_sum (gramMap n x)
    simp_rw [h] at hh
    simp [hn,ZMod.card,Fintype.card_fun] at hh
  · intro h; rw [h]; simp [ch]

def modulatedRow (n:Bit d→ℤ) (v h:Bit d) : ℂ :=
  quadraticRow n h*ch h v

theorem modulated_unit (n:Bit d→ℤ) (v h:Bit d) :
    modulatedRow n v h*conj (modulatedRow n v h)=1 := by
  unfold modulatedRow
  rw [map_mul]
  calc
    _=(quadraticRow n h*conj (quadraticRow n h))*(ch h v*conj (ch h v)) := by ring
    _=_ := by rw [quadraticRow_unit,walsh_ch_unit,one_mul]

theorem modulated_polar (n:Bit d→ℤ) (v x y:Bit d) :
    modulatedRow n v (x+y)=modulatedRow n v x*modulatedRow n v y*polar n x y := by
  unfold modulatedRow polar
  rw [quadraticRow_polar,ch_add_left]
  ring

def rowRankSize (n:Bit d→ℤ) : ℕ := Nat.card (gramHom n).range

theorem rank_size_pos (n:Bit d→ℤ) : rowRankSize n>0 := by
  unfold rowRankSize
  exact Nat.card_pos

theorem radical_rank_mul (n:Bit d→ℤ) :
    Fintype.card (radical (polar n) (polar_zero n) (polar_add n))*rowRankSize n=
      Fintype.card (Bit d) := by
  unfold rowRankSize
  have h:=AddSubgroup.card_ker_mul_card_range (gramHom n)
  rw [←polar_radical_eq_kernel] at h
  simpa only [Nat.card_eq_fintype_card] using h

theorem energy_at_rank (n:Bit d→ℤ) (v:Bit d) :
    energy (modulatedRow n v) =
      if ∀ x:radical (polar n) (polar_zero n) (polar_add n),modulatedRow n v x=1
      then (Fintype.card (Bit d):ℂ)*(Fintype.card (radical (polar n) (polar_zero n) (polar_add n)):ℂ)
      else 0 :=
  energy_radical_dichotomy (polar n) (polar_zero n) (polar_add n) (modulatedRow n v)
    (modulated_unit n v) (modulated_polar n v) (polar_add_right n)

theorem actual_high_row_norm (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S) (a v:Bit d) :
    ‖walshHigh (physicalPhase ch S (Real.pi/8)) a v‖^2 =
      if ∀ x:radical (polar (walshCoeff S a)) (polar_zero _) (polar_add _),
        modulatedRow (walshCoeff S a) v x=1
      then (rowRankSize (walshCoeff S a):ℝ)⁻¹ else 0 := by
  classical
  let n:=walshCoeff S a
  let f:=physicalPhase ch S (Real.pi/8)
  have hcard : (Fintype.card (Bit d):ℝ)=(2:ℝ)^d := by simp [Fintype.card_fun,ZMod.card]
  have hn:(2:ℝ)^d≠0:=by positivity
  have hp: (∑ h:Bit d,f (walshJoin a h)*ch h v)=
      f (walshJoin a 0)*(∑ h:Bit d,modulatedRow n v h) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    dsimp [f,n]
    rw [phase_q_model S hs,modulatedRow];ring
  have hnorm:‖f (walshJoin a 0)‖=1:=walsh_phase_unit S hs _ _
  have hE := energy_at_rank n v
  unfold energy at hE
  rw [Complex.mul_conj,←Complex.sq_norm] at hE
  unfold walshHigh
  rw [hp,norm_mul,norm_inv,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,norm_mul,hnorm,one_mul,mul_pow]
  by_cases h:∀ x:radical (polar n) (polar_zero n) (polar_add n),modulatedRow n v x=1
  · rw [if_pos h] at hE
    rw [if_pos h]
    have ha:(‖∑ h:Bit d,modulatedRow n v h‖^2)=
        (Fintype.card (Bit d):ℝ)*(Fintype.card (radical (polar n) (polar_zero n) (polar_add n)):ℝ) := by
      exact_mod_cast hE
    rw [ha,hcard]
    have hm: (Fintype.card (radical (polar n) (polar_zero n) (polar_add n)):ℝ)*
        (rowRankSize n:ℝ)=(2:ℝ)^d := by
      rw [←hcard]; exact_mod_cast radical_rank_mul n
    have hr:(rowRankSize n:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt (rank_size_pos n))
    change ((2:ℝ)^d)⁻¹^2*((2:ℝ)^d*(Fintype.card (radical (polar n) (polar_zero n) (polar_add n)):ℝ))=(rowRankSize n:ℝ)⁻¹
    field_simp [hn,hr]
    linear_combination hm
  · rw [if_neg h] at hE
    rw [if_neg h]
    have hz:‖∑ h:Bit d,modulatedRow n v h‖^2=0:=by exact_mod_cast hE
    rw [hz,mul_zero]

#print axioms polar_radical_eq_kernel
#print axioms radical_rank_mul
#print axioms energy_at_rank
#print axioms actual_high_row_norm
end EighthClock
