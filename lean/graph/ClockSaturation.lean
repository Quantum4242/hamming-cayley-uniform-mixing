import OddClockQ2

/-! Saturated half-correlation: all-time necessary constraints preserved under random clocks.
The finite group Fourier bridge is reused from LayeredCorrelation. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace NaturalClock

theorem unit_re_gap (z : ℂ) (h : z * conj z = 1) :
    0 ≤ 1 + z.re := by
  have hn : ‖z‖^2=1 := by
    simpa [norm_mul, Complex.norm_conj, pow_two] using congrArg norm h
  have hn1 : ‖z‖=1 := by nlinarith [norm_nonneg z]
  have hab : |z.re|≤1 := hn1 ▸ Complex.abs_re_le_norm z
  linarith [(abs_le.mp hab).1]

theorem unit_re_gap_zero (z:ℂ) (h:z*conj z=1) :
    1+z.re=0 ↔ z = -1 := by
  constructor
  · intro he
    have hr:z.re = -1 := by linarith
    have hs : z.re*z.re+z.im*z.im=1 := by
      have hm := congrArg Complex.re h
      simpa [Complex.mul_re, Complex.conj_re, Complex.conj_im, sub_neg_eq_add] using hm
    have hi:z.im=0 := by rw [hr] at hs; nlinarith
    apply Complex.ext <;> simp [hr,hi]
  · intro he; simp [he]

def saturatedCost {I:Type*} [Fintype I] (z:I→ℂ) : ℝ :=
  ∑ i, (1+(z i).re)

theorem saturatedCost_nonneg {I:Type*} [Fintype I] (z:I→ℂ)
    (hu:∀ i,z i*conj (z i)=1) :
    0≤saturatedCost z := by
  exact Finset.sum_nonneg (fun i _=>unit_re_gap _ (hu i))

theorem saturatedCost_zero {I:Type*} [Fintype I] (z:I→ℂ)
    (hu:∀ i,z i*conj (z i)=1) :
    saturatedCost z=0 ↔ ∀ i,z i = -1 := by
  unfold saturatedCost
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => unit_re_gap _ (hu i))]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' (fun i=>unit_re_gap_zero _ (hu i))

theorem weighted_saturation {I J:Type*} [Fintype I] [Fintype J]
    (w:J→ℝ) (hw:∀ j,0≤w j) (z:J→I→ℂ)
    (hu:∀ j i,z j i*conj (z j i)=1) :
    (∑ j,w j*saturatedCost (z j))=0 ↔
    ∀ j,w j>0 → ∀ i,z j i = -1 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun j _=>mul_nonneg (hw j) (saturatedCost_nonneg _ (hu j)))]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro he j hj
    exact (saturatedCost_zero _ (hu j)).mp ((mul_eq_zero.mp (he j)).resolve_left hj.ne')
  · intro he j
    by_cases hj:w j=0
    · simp [hj]
    · rw [(saturatedCost_zero _ (hu j)).mpr (he j (lt_of_le_of_ne (hw j) (fun h => hj h.symm))),mul_zero]

#print axioms unit_re_gap
#print axioms unit_re_gap_zero
#print axioms saturatedCost_nonneg
#print axioms saturatedCost_zero
#print axioms weighted_saturation
end NaturalClock
