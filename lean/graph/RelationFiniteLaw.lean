import RelationPresentation

/-! Shared two-time collision kernel controls finite random observation laws.
The statement is at actual Cayley probabilities, with no time grid premise. -/
noncomputable section
open Finset Classical
open scoped BigOperators
namespace RelationKernel
variable {G I : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
variable [Fintype I]

def mixture (w:I→ℝ) (p:I→G→ℝ) : G→ℝ :=
  fun g => ∑ i,w i*p i g

theorem centeredGram_symm (p q:G→ℝ) : centeredGram p q=centeredGram q p := by
  unfold centeredGram
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem centeredGram_mixture_left (w:I→ℝ) (p:I→G→ℝ) (q:G→ℝ) (hw:∑ i,w i=1) :
    centeredGram (mixture w p) q = ∑ i,w i*centeredGram (p i) q := by
  have h (g:G) : mixture w p g - 1/(Fintype.card G:ℝ) =
      ∑ i,w i*(p i g-1/(Fintype.card G:ℝ)) := by
    simp [mixture,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw]
  unfold centeredGram
  simp_rw [h,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro g hg
  ring

theorem centeredGram_mixture_right (w:I→ℝ) (p:I→G→ℝ) (q:G→ℝ) (hw:∑ i,w i=1) :
    centeredGram q (mixture w p) = ∑ i,w i*centeredGram q (p i) := by
  rw [centeredGram_symm q,centeredGram_mixture_left w p q hw]
  simp_rw [centeredGram_symm q]

theorem finite_law_Gram (w:I→ℝ) (p:I→G→ℝ) (hw:∑ i,w i=1) :
    (∑ i,∑ j,w i*w j*centeredGram (p i) (p j))=0 ↔
      ∀ g,mixture w p g=1/(Fintype.card G:ℝ) := by
  rw [← centeredGram_diag_iff]
  simp_rw [centeredGram_mixture_left w p (mixture w p) hw,
    centeredGram_mixture_right w p _ hw,Finset.mul_sum,mul_assoc]

def cayleyProb (S:Finset G) (t:ℝ) (g:G) : ℝ :=
  ‖CyclePilotMatrix.evolution ((SimpleGraph.addCayley (↑S:Set G)).adjMatrix ℂ) t 0 g‖^2

theorem every_cayley_joint_Gram (S:Finset G) (h0:0∉S) (hs:∀ x∈S,-x∈S) (t u:ℝ) :
    jointCollision (orbitMap S) (localAmp (orbitOrders S) (orbitSteps S) t)
      (localAmp (orbitOrders S) (orbitSteps S) u) =
    (centeredGram (cayleyProb S t) (cayleyProb S u):ℂ) := by
  have h := actual_joint_Gram (orbitOrders S) (orbitMap S) (orbitSteps S)
    (orbitSteps_zero S h0) (orbitSteps_symm S) (orbitMap_inj S)
    (by rw [orbit_target_eq S hs]; exact h0) t u
  rw [orbit_target_eq S hs] at h
  exact h

/-- Exact scalar certificate for any specified finite observation law
on any ordinary finite abelian Cayley graph. Positivity is an additional
physical-law condition, but this equality holds even for signed coefficients. -/
theorem every_cayley_finite_law (S:Finset G) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (t:I→ℝ) (w:I→ℝ) (hw:∑ i,w i=1) :
    (∑ i,∑ j,(w i:ℂ)*(w j:ℂ)*jointCollision (orbitMap S)
      (localAmp (orbitOrders S) (orbitSteps S) (t i))
      (localAmp (orbitOrders S) (orbitSteps S) (t j)))=0 ↔
    ∀ x y:G, ∑ i,w i * ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set G)).adjMatrix ℂ) (t i) x y‖^2 =
      1/(Fintype.card G:ℝ) := by
  simp_rw [every_cayley_joint_Gram S h0 hs]
  -- exact_mod_cast turns the entire real scalar quadratic form into the
  -- complex representation used by the joint relation table.
  have hcast : (∑ i,∑ j,(w i:ℂ)*(w j:ℂ)*(centeredGram (cayleyProb S (t i)) (cayleyProb S (t j)):ℂ)) =
      ((∑ i,∑ j,w i*w j*centeredGram (cayleyProb S (t i)) (cayleyProb S (t j)) : ℝ):ℂ) := by
    push_cast
    rfl
  rw [hcast,Complex.ofReal_eq_zero,finite_law_Gram w (fun i=>cayleyProb S (t i)) hw]
  unfold mixture cayleyProb
  constructor
  · intro h x y
    rw [Finset.sum_congr rfl (fun i _ => congrArg (fun z : ℂ => w i * ‖z‖^2)
      (NaturalClock.ordinary_translation S h0 hs (t i) x y))]
    exact h (y-x)
  · intro h g
    exact h 0 g

#print axioms centeredGram_mixture_left
#print axioms finite_law_Gram
#print axioms every_cayley_joint_Gram
#print axioms every_cayley_finite_law
end RelationKernel
