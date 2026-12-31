import RelationCyclicSource
import CayleyTranslation
import Mathlib.Analysis.Matrix.Normed

/-! End-to-end bridge from a cyclic-product connection presentation to
the ordinary simple Cayley graph's actual real-time probability kernel. -/
noncomputable section
open Finset Classical
open scoped BigOperators Matrix Matrix.Norms.Operator ComplexConjugate
namespace RelationKernel
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem cayley_mass (S : Finset G) (hs : ∀ x∈S,-x∈S) (t : ℝ) (x : G) :
    ∑ g : G, Complex.normSq (CyclePilotMatrix.evolution (CayleyPhysical.adj S) t x g) = 1 := by
  let A : Matrix G G ℂ := CayleyPhysical.adj S
  have hA : star A=A := by
    ext i j
    change conj (if i-j∈S then (1:ℂ) else 0) = (if j-i∈S then 1 else 0)
    have he : i-j∈S ↔ j-i∈S := by
      constructor <;> intro hx
      · simpa only [neg_sub] using hs _ hx
      · simpa only [neg_sub] using hs _ hx
    by_cases h:i-j∈S
    · simp [h,he.mp h]
    · have hn : j-i∉S := fun hh => h (he.mpr hh)
      simp [h,hn]
  let B : Matrix G G ℂ := (Complex.I*(t:ℂ)) • A
  have hskew : star B = -B := by
    unfold B
    rw [star_smul,hA]
    simp [Complex.conj_I,Complex.conj_ofReal,neg_smul]
  have hstar : star (NormedSpace.exp B) = NormedSpace.exp (-B) := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
      ← Matrix.star_eq_conjTranspose,hskew]
  have hu : NormedSpace.exp B * star (NormedSpace.exp B) = 1 := by
    rw [hstar, ← Matrix.exp_add_of_commute B (-B) (Commute.refl B).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hh := congrArg (fun M : Matrix G G ℂ => M x x) hu
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj,Matrix.one_apply,ite_true] at hh
  change (∑ g : G, ((Complex.normSq (CyclePilotMatrix.evolution
    (CayleyPhysical.adj S) t x g)):ℂ)) = 1 at hh
  exact_mod_cast hh

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (orders : ι → ℕ) [∀ i,NeZero (orders i)]
variable (π : CyclicProduct orders →+ G)
variable (S : ∀ i,Finset (ZMod (orders i)))

def targetDirs : Finset G := (sourceDirections orders S).image π

theorem target_symm (hs : ∀ i x,x∈S i → -x∈S i) :
    ∀ x∈targetDirs orders π S,-x∈targetDirs orders π S := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨-v,source_symm orders S hs v hv,map_neg π v⟩

theorem quotient_amplitude (h0:∀ i,0∉S i)
    (hinj : Set.InjOn π ↑(sourceDirections orders S)) (t:ℝ) (g:G) :
    CyclePilotMatrix.evolution (CayleyPhysical.adj (targetDirs orders π S)) t 0 g =
      fiberSum π (prodFun (localAmp orders S t)) g := by
  have h := NaturalClock.cayley_quotient_evolution π (sourceDirections orders S)
    hinj (Complex.I*(t:ℂ)) 0 g
  rw [map_zero] at h
  unfold targetDirs CyclePilotMatrix.evolution
  rw [h]
  unfold fiberSum
  rw [← Finset.sum_subtype (Finset.univ.filter fun x : CyclicProduct orders => π x=g) (by simp)]
  apply Finset.sum_congr rfl
  intro x hx
  exact source_evolution orders S h0 t x

theorem quotient_prob (h0:∀ i,0∉S i)
    (hinj : Set.InjOn π ↑(sourceDirections orders S)) (t:ℝ) (g:G) :
    prob π (localAmp orders S t) g =
      ‖CyclePilotMatrix.evolution (CayleyPhysical.adj (targetDirs orders π S)) t 0 g‖^2 := by
  unfold prob
  rw [← quotient_amplitude orders π S h0 hinj,Complex.normSq_eq_norm_sq]

theorem quotient_mass (h0:∀ i,0∉S i)
    (hs : ∀ i x,x∈S i → -x∈S i)
    (hinj : Set.InjOn π ↑(sourceDirections orders S)) (t:ℝ) :
    ∑ g,prob π (localAmp orders S t) g = 1 := by
  simp_rw [quotient_prob orders π S h0 hinj,← Complex.normSq_eq_norm_sq]
  exact cayley_mass _ (target_symm orders π S hs) t 0

theorem actual_joint_Gram (h0:∀ i,0∉S i)
    (hs : ∀ i x,x∈S i → -x∈S i)
    (hinj : Set.InjOn π ↑(sourceDirections orders S))
    (hn : 0∉targetDirs orders π S) (t u:ℝ) :
    jointCollision π (localAmp orders S t) (localAmp orders S u) =
      (centeredGram (fun g => ‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(targetDirs orders π S):Set G)).adjMatrix ℂ) t 0 g‖^2)
        (fun g => ‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(targetDirs orders π S):Set G)).adjMatrix ℂ) u 0 g‖^2):ℂ) := by
  rw [jointCollision_centered π _ _ (quotient_mass orders π S h0 hs hinj t)
    (quotient_mass orders π S h0 hs hinj u)]
  rw [NaturalClock.ordinary_cayley_adj _ hn (target_symm orders π S hs)]
  congr 1
  apply congrArg₂ centeredGram
  · exact funext (quotient_prob orders π S h0 hinj t)
  · exact funext (quotient_prob orders π S h0 hinj u)

/-- An actual all-pairs ordinary Cayley graph mixing criterion at every real
time in terms of only the zero relation code and its local cyclic tables. -/
theorem actual_joint_uniform_iff (h0 : ∀ i,0∉S i)
    (hs : ∀ i x,x∈S i → -x∈S i)
    (hinj : Set.InjOn π ↑(sourceDirections orders S))
    (hn : 0∉targetDirs orders π S) (t:ℝ) :
    (jointCollision π (localAmp orders S t) (localAmp orders S t)=0) ↔
      ∀ x y : G, ‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(targetDirs orders π S):Set G)).adjMatrix ℂ) t x y‖^2 =
      1/(Fintype.card G:ℝ) := by
  rw [jointCollision_uniform_iff π _ (quotient_mass orders π S h0 hs hinj t)]
  simp_rw [quotient_prob orders π S h0 hinj,
    ← NaturalClock.ordinary_cayley_adj _ hn (target_symm orders π S hs)]
  constructor
  · intro h x y
    rw [NaturalClock.ordinary_translation _ hn (target_symm orders π S hs)]
    exact h (y-x)
  · intro h g
    exact h 0 g

#print axioms cayley_mass
#print axioms quotient_amplitude
#print axioms quotient_prob
#print axioms quotient_mass
#print axioms actual_joint_Gram
#print axioms actual_joint_uniform_iff
end RelationKernel
