import InvolutionMomentRankOne
import QuadraticGauss

/-! Reusable Fourier-surjectivity criterion with a small total nontrivial bias. -/
noncomputable section
open Finset BentFourier BentCayleyBridge
open scoped BigOperators ComplexConjugate
namespace NaturalClock.Moment

def bias {Q : Type*} [Fintype Q] (F : Q → Word 5) (a : Word 5) : ℂ :=
  ∑ q, ch a (F q)

theorem bias_zero {Q : Type*} [Fintype Q] (F : Q → Word 5) :
    bias F 0 = Fintype.card Q := by simp [bias, ch]

theorem surjective_of_bias_bound {Q : Type*} [Fintype Q] [Nonempty Q]
    (F : Q → Word 5) (S : Finset (Word 5)) (h0 : 0 ∉ S) (hc : S.card ≤ 7)
    (hvanish : ∀ a : Word 5, a≠0 → a ∉ S → bias F a =0)
    (hbound : ∀ a ∈ S, ‖bias F a‖ ≤ (Fintype.card Q : ℝ)/8) :
    Function.Surjective F := by
  classical
  intro w
  by_contra! hn
  let g : Word 5 → ℂ := fun a => ch a (-w) * bias F a
  have htotal : ∑ a, g a = 0 := by
    unfold g bias
    simp_rw [Finset.mul_sum, ← ch_add_right]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro q hq
    simp_rw [ch_symm _ (-w+F q)]
    rw [vector_sum]
    have hne : -w+F q ≠ 0 := by
      rw [add_comm,← sub_eq_add_neg,sub_ne_zero]
      exact hn q
    rw [if_neg hne] 
  have hg0 : g 0 = Fintype.card Q := by simp [g,bias_zero,ch]
  have hsum : (∑ a ∈ S, g a) + g 0 = 0 := by
    rw [show (∑ a ∈ S, g a) = ∑ a ∈ (Finset.univ.erase 0),g a from
      Finset.sum_subset (by intro a ha; exact Finset.mem_erase.mpr ⟨fun he=>h0 (he ▸ ha),Finset.mem_univ _⟩) (by
        intro a ha hna
        simp [g, hvanish a (Finset.mem_erase.mp ha).1 hna])]
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ (0:Word 5)), htotal]
  have hnrm : ‖∑ a ∈ S,g a‖ = (Fintype.card Q : ℝ) := by
    have he : ∑ a ∈ S,g a = -(Fintype.card Q : ℂ) := by
      rw [hg0] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    rw [he,norm_neg,Complex.norm_natCast]
  have hle : ‖∑ a ∈ S,g a‖ ≤ (Fintype.card Q : ℝ)/8 * S.card := by
    calc
      _ ≤ ∑ a ∈ S, ‖g a‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ S, (Fintype.card Q : ℝ)/8 := by
        apply Finset.sum_le_sum
        intro a ha
        have hh := hbound a ha
        have he : ‖g a‖=‖bias F a‖ := by
          unfold g; rw [norm_mul,ch_norm,one_mul]
        rwa [he]
      _ = _ := by simp [mul_comm]
  have hp : 0 < (Fintype.card Q : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hc' : (S.card:ℝ)≤7 := by exact_mod_cast hc
  rw [hnrm] at hle
  nlinarith

/-- A rank-six lower bound on the quadratic polar form is enough: its
radical occupies at most 1/64, so the normalized quadratic bias is ≤1/8. -/
theorem quadratic_bias_bound {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (B : Q → Q → ℂ) (hB0 : ∀ y, B 0 y=1)
    (hBadd : ∀ x z y, B (x+z) y=B x y*B z y)
    (hBr : ∀ x y z, B x (y+z)=B x y*B x z)
    (f : Q → ℂ) (hunit : ∀ y, f y*conj (f y)=1)
    (hf : ∀ x y, f (x+y)=f x*f y*B x y)
    (hc : 64 * Fintype.card (radical B hB0 hBadd) ≤ Fintype.card Q) :
    ‖∑ q, f q‖ ≤ (Fintype.card Q : ℝ)/8 := by
  have he := energy_radical_dichotomy B hB0 hBadd f hunit hf hBr
  have he' : ‖∑ q,f q‖^2 ≤ (Fintype.card Q : ℝ) *
      (Fintype.card (radical B hB0 hBadd) : ℝ) := by
    have he0 : ‖energy f‖ = ‖∑ q,f q‖^2 := by
      unfold energy
      rw [norm_mul, Complex.norm_conj]
      ring
    rw [← he0, he]
    split_ifs
    · simp [norm_mul]
    · simp
      positivity
  have hc' : 64 * (Fintype.card (radical B hB0 hBadd) : ℝ) ≤ Fintype.card Q := by
    exact_mod_cast hc
  have hp : 0 ≤ (Fintype.card Q : ℝ) := Nat.cast_nonneg _
  have hh : ‖∑ q,f q‖^2 ≤ ((Fintype.card Q : ℝ)/8)^2 := by
    have hh' := mul_le_mul_of_nonneg_left hc' hp
    nlinarith
  nlinarith [norm_nonneg (∑ q,f q)]

#print axioms surjective_of_bias_bound
#print axioms quadratic_bias_bound
end NaturalClock.Moment
