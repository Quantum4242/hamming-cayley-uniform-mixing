import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Common finite quadratic Fourier lemma for Q1 and Q2. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace NaturalClock

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem character_sum (f : G → ℂ)
    (hf : ∀ x y, f (x+y) = f x * f y) :
    (∑ x, f x) = if ∀ x, f x = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨y,hy⟩ := h
    have he := Fintype.sum_equiv (Equiv.addRight y)
      (fun x : G => f (x+y)) f (fun x => rfl)
    have hh : (∑ x, f x) * (f y - 1) = 0 := by
      rw [mul_sub, mul_one, Finset.sum_mul]
      simp_rw [← hf] 
      rw [he, sub_self]
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hy)

variable (B : G → G → ℂ)
variable (hB0 : ∀ y, B 0 y = 1)
variable (hBadd : ∀ x z y, B (x+z) y = B x y * B z y)

def radical : AddSubgroup G where
  carrier := {x | ∀ y, B x y = 1}
  zero_mem' := hB0
  add_mem' := by
    intro x z hx hz y
    exact (hBadd x z y).trans (by rw [hx y,hz y,one_mul])
  neg_mem' := by
    intro x hx y
    have h := hBadd (-x) x y
    rw [neg_add_cancel,hB0,hx y,mul_one] at h
    exact h.symm

instance radicalFintype : Fintype (radical B hB0 hBadd) := Fintype.ofFinite _

omit [Fintype G] in
@[simp] theorem mem_radical (x:G) :
    x ∈ radical B hB0 hBadd ↔ ∀ y, B x y=1 := Iff.rfl

def energy (f : G → ℂ) : ℂ := (∑ x, f x) * conj (∑ x, f x)

theorem energy_correlation (f : G → ℂ) :
    energy f = ∑ h : G, ∑ y : G, f (h+y) * conj (f y) := by
  classical
  unfold energy
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    (∑ x : G, ∑ y : G, f x * conj (f y)) =
        ∑ y : G, ∑ x : G, f x * conj (f y) := Finset.sum_comm
    _ = ∑ y : G, ∑ h : G, f (h+y) * conj (f y) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact (Fintype.sum_equiv (Equiv.addRight y)
        (fun h : G => f (h+y) * conj (f y))
        (fun x => f x * conj (f y)) (fun h => rfl)).symm
    _ = _ := Finset.sum_comm

theorem energy_quadratic (f : G → ℂ)
    (hunit : ∀ y, f y * conj (f y) = 1)
    (hf : ∀ x y, f (x+y) = f x * f y * B x y)
    (hBaddR : ∀ x y z, B x (y+z) = B x y * B x z) :
    energy f = (Fintype.card G : ℂ) *
      (∑ x : radical B hB0 hBadd, f x) := by
  classical
  rw [energy_correlation]
  have hh (h y:G) : f (h+y) * conj (f y) = f h * B h y := by
    rw [hf]
    calc
      f h * f y * B h y * conj (f y) = f h * B h y * (f y * conj (f y)) := by ring
      _ = _ := by rw [hunit,mul_one]
  simp_rw [hh, ← Finset.mul_sum, character_sum (B _) (hBaddR _)]
  simp_rw [mul_ite, mul_zero, mul_comm _ (Fintype.card G : ℂ)]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_subtype _ (by simp [mem_radical]) f

theorem energy_radical_dichotomy (f : G → ℂ)
    (hunit : ∀ y, f y * conj (f y) = 1)
    (hf : ∀ x y, f (x+y) = f x * f y * B x y)
    (hBaddR : ∀ x y z, B x (y+z) = B x y * B x z) :
    energy f = if ∀ x : radical B hB0 hBadd, f x = 1
      then (Fintype.card G : ℂ) * (Fintype.card (radical B hB0 hBadd) : ℂ) else 0 := by
  classical
  rw [energy_quadratic B hB0 hBadd f hunit hf hBaddR]
  have hh (x y : radical B hB0 hBadd) : f (↑(x+y)) = f x * f y := by
    change f ((x:G)+(y:G)) = _
    rw [hf,(mem_radical B hB0 hBadd x).mp x.property y,mul_one]
  rw [character_sum (fun x : radical B hB0 hBadd => f x) hh]
  split_ifs <;> simp

theorem energy_card_iff (f : G → ℂ)
    (hzero : f 0 = 1)
    (hunit : ∀ y, f y * conj (f y) = 1)
    (hf : ∀ x y, f (x+y) = f x * f y * B x y)
    (hBaddR : ∀ x y z, B x (y+z) = B x y * B x z) :
    energy f = (Fintype.card G : ℂ) ↔ Fintype.card (radical B hB0 hBadd) = 1 := by
  classical
  rw [energy_radical_dichotomy B hB0 hBadd f hunit hf hBaddR]
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases h : ∀ x : radical B hB0 hBadd, f x = 1
  · rw [ite_eq_left h]
    constructor
    · intro he
      have hc : (Fintype.card G : ℂ) * (Fintype.card (radical B hB0 hBadd) : ℂ) =
          (Fintype.card G : ℂ) * 1 := by simpa using he
      exact_mod_cast mul_left_cancel₀ hn hc
    · intro hc
      rw [hc, Nat.cast_one, mul_one]
  · rw [ite_eq_right h]
    constructor
    · intro he
      exact (hn he.symm).elim
    · intro hc
      exfalso
      apply h
      obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp hc
      intro y
      have hy : y = 0 := (hx y).trans (hx 0).symm
      simpa [hy] using hzero

#print axioms character_sum
#print axioms energy_correlation
#print axioms energy_quadratic
#print axioms energy_radical_dichotomy
#print axioms energy_card_iff
end NaturalClock
