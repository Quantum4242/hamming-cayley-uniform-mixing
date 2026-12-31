import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-! Simultaneous odd-clock criterion via Bézout for arbitrary finite integer Walsh lists. -/
noncomputable section
open Finset Classical
namespace NaturalClock.IndependentWalsh
variable {ι : Type*} [DecidableEq ι]

def oddScaled (x:ℝ) (w:ℤ) : Prop := ∃ z:ℤ, Odd z ∧ x*(w:ℝ)=(z:ℝ)

theorem scaled_gcd_integral (s:Finset ι) (W:ι→ℤ) (x:ℝ)
    (h:∀ i∈s, ∃ z:ℤ, x*(W i:ℝ)=(z:ℝ)) :
    ∃ z:ℤ, x*((s.gcd W:ℤ):ℝ)=(z:ℝ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert a s ha ih =>
    obtain ⟨z, hz⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨v, hv⟩ := ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))
    refine ⟨z*Int.gcdA (W a) (s.gcd W)+v*Int.gcdB (W a) (s.gcd W), ?_⟩
    rw [Finset.gcd_insert, ← Int.coe_gcd, Int.gcd_eq_gcd_ab]
    push_cast
    linear_combination (Int.gcdA (W a) (s.gcd W):ℝ)*hz+
      (Int.gcdB (W a) (s.gcd W):ℝ)*hv

theorem oddScaled_gcd_iff (s:Finset ι) (hs:s.Nonempty) (W:ι→ℤ) (x:ℝ) :
    (∀ i∈s, oddScaled x (W i)) ↔
      oddScaled x (s.gcd W) ∧ (∀ i∈s, ∃ c:ℤ, Odd c ∧ W i = s.gcd W*c) := by
  constructor
  · intro h
    obtain ⟨v,hv⟩:=scaled_gcd_integral s W x (fun i hi=>by obtain ⟨z,_,hz⟩:=h i hi; exact ⟨z,hz⟩)
    have hc (i:ι) (hi:i∈s) : ∃ c:ℤ, Odd (v*c) ∧ W i=s.gcd W*c := by
      obtain ⟨c,hc⟩:=Finset.gcd_dvd (f:=W) hi
      obtain ⟨z,hodd,hz⟩:=h i hi
      have hEq : v*c=z := by
        apply Int.cast_injective (α:=ℝ)
        push_cast
        rw [← hv,← hz,hc]
        push_cast
        ring
      exact ⟨c,hEq.symm ▸ hodd,hc⟩
    obtain ⟨i,hi⟩:=hs
    obtain ⟨c,hvc,_⟩:=hc i hi
    refine ⟨⟨v,(Int.odd_mul.mp hvc).1,hv⟩,fun j hj=>?_⟩
    obtain ⟨e,he,he'⟩:=hc j hj
    exact ⟨e,(Int.odd_mul.mp he).2,he'⟩
  · rintro ⟨⟨v,hv,hve⟩,h⟩ i hi
    obtain ⟨c,hc,hce⟩:=h i hi
    refine ⟨v*c,Int.odd_mul.mpr ⟨hv,hc⟩,?_⟩
    rw [hce]
    push_cast
    rw [← mul_assoc,hve]

theorem cos_oddScaled (t:ℝ) (w:ℤ) :
    Real.cos (4*t*(w:ℝ)) = -1 ↔ oddScaled (4*t/Real.pi) w := by
  rw [Real.cos_eq_neg_one_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨2*k+1,⟨k,by ring⟩,?_⟩
    push_cast
    field_simp [Real.pi_ne_zero]
    linarith
  · rintro ⟨z,⟨k,hk⟩,hz⟩
    refine ⟨k,?_⟩
    rw [hk] at hz
    push_cast at hz
    field_simp [Real.pi_ne_zero] at hz
    linarith

theorem simultaneous_clock_gcd (s:Finset ι) (hs:s.Nonempty) (W:ι→ℤ) (t:ℝ) :
    (∀ i∈s, Real.cos (4*t*(W i:ℝ))= -1) ↔
      Real.cos (4*t*((s.gcd W:ℤ):ℝ))= -1 ∧
      (∀ i∈s, ∃ c:ℤ, Odd c ∧ W i=s.gcd W*c) := by
  simp_rw [cos_oddScaled]
  exact oddScaled_gcd_iff s hs W (4*t/Real.pi)

theorem gcd_dyadic {g:ℤ} {m:ℕ} (hg:0≤g) (hd:g∣(2:ℤ)^m) :
    ∃ r≤m, g=(2:ℤ)^r := by
  have hn : g.natAbs ∣ (2:ℕ)^m := by
    have hn':=Int.natAbs_dvd_natAbs.mpr hd
    simpa using hn'
  obtain ⟨r,hr,he⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp hn
  refine ⟨r,hr,?_⟩
  have hac : (g.natAbs:ℤ)=g:=Int.natAbs_of_nonneg hg
  exact hac.symm.trans (by exact_mod_cast he)

theorem clock_dyadic_iff (r:ℕ) (t:ℝ) :
    Real.cos (4*t*((2:ℤ)^r:ℝ)) = -1 ↔ ∃ k:ℤ, t=(2*(k:ℝ)+1)*Real.pi/(4*(2:ℝ)^r) := by
  rw [Real.cos_eq_neg_one_iff]
  push_cast
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    field_simp
    linarith
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    rw [hk]
    field_simp
    ring

#print axioms scaled_gcd_integral
#print axioms oddScaled_gcd_iff
#print axioms simultaneous_clock_gcd
#print axioms gcd_dyadic
#print axioms clock_dyadic_iff
end NaturalClock.IndependentWalsh
