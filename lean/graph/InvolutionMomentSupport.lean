import InvolutionMomentQuadratic

/-! Ordinary zero-free supports for the Boolean polynomial moment proof. -/
noncomputable section
open Finset
open scoped BigOperators
namespace NaturalClock.Moment

def support0 {d : ℕ} (f : Word d → ZMod 2) : Finset (Word d) :=
  univ.filter (fun x => x ≠ 0 ∧ f x = 1)

theorem support0_zero_free {d : ℕ} (f : Word d → ZMod 2) : 0 ∉ support0 f := by
  simp [support0]

theorem first_support0 {d : ℕ} (f : Word d → ZMod 2) (i : Fin d) :
    first (support0 f) i = firstFun f i := by
  classical
  unfold first support0 firstFun
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h0 : x=0
  · subst x
    simp [bitLift]
  · by_cases h1 : f x=1
    · simp [h0,h1,bitLift_mul,bitLift]
    · have hz : f x=0 := by
        generalize he : f x = y at *
        fin_cases y
        · rfl
        · exact False.elim (h1 rfl)
      simp [h0,h1,hz,bitLift]

theorem second_support0 {d : ℕ} (f : Word d → ZMod 2) (i j : Fin d) :
    second (support0 f) i j = secondFun f i j := by
  classical
  unfold second support0 secondFun
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h0 : x=0
  · subst x
    simp
  · by_cases h1 : f x=1
    · simp [h0,h1]
    · have hz : f x=0 := by
        generalize he : f x = y at *
        fin_cases y
        · rfl
        · exact False.elim (h1 rfl)
      simp [h0,h1,hz]

/-- The Boolean perturbation proof works on actual ordinary zero-free sets. -/
theorem quadratic_support_toggle_preserves_binary {d : ℕ} (hd : 5 ≤ d)
    (f : Word d → ZMod 2)
    (P : Finset (Finset (Fin d))) (c : Finset (Fin d) → ZMod 2)
    (hP : ∀ s ∈ P, s.card ≤ 2) (i j : Fin d) :
    second (support0 (f + poly P c)) i j = second (support0 f) i j := by
  simp_rw [second_support0]
  exact quadratic_toggle_preserves_binary hd f P c hP i j

/-- The fixed four-variable quadratic support needed in the rank-zero base.
Indices are zero-based, so the exceptional coordinate is 0. -/
def star (x : Word 5) : ZMod 2 :=
  x 1 * x 2 + x 3 * x 4

theorem star_poly :
    star = poly ({({1,2}:Finset (Fin 5)),({3,4}:Finset (Fin 5))}) (fun _ => 1) := by
  funext x
  unfold star poly
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, one_mul, one_mul,
    show mono ({1,2}:Finset (Fin 5)) x = x 1*x 2 by
      rw [mono_insert]; simp [mono],
    show mono ({3,4}:Finset (Fin 5)) x = x 3*x 4 by
      rw [mono_insert]; simp [mono]]

theorem star_second_zero (i j : Fin 5) : second (support0 star) i j=0 := by
  rw [second_support0, star_poly]
  apply quadratic_binary_gram_zero (by omega)
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> decide

/-- A single explicit 32-word base witness, not a classification by enumeration.
The moment count is small fixed arithmetic; Gram vanishing is symbolic. -/
theorem star_first (i : Fin 5) :
    first (support0 star) i = if i=0 then 2 else 0 := by
  rw [first_support0]
  fin_cases i <;> decide

#print axioms first_support0
#print axioms second_support0
#print axioms quadratic_support_toggle_preserves_binary
#print axioms star_second_zero
#print axioms star_first
end NaturalClock.Moment
