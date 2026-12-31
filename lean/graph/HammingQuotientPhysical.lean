import HammingFourier
import CayleyQuotient
import CosetQuadratic

/-! Actual simple Hamming quotient dynamics at every real time.
The quotient map is injective on single-coordinate directions and does not
identify a direction with zero; minimum code distance three ensures this. -/
noncomputable section
open Finset BentFourier Classical
open scoped BigOperators
namespace NaturalClock
variable {q d : ℕ} [NeZero q]

theorem hamDirections_iff (x : V q d) :
    x∈hamDirections ↔ ∃ i : Fin d, x i≠0 ∧ ∀ j : Fin d, j≠i → x j=0 := by
  constructor
  · intro h
    obtain ⟨⟨i,z⟩,_,rfl⟩ := Finset.mem_image.mp h
    refine ⟨i, ?_,?_⟩
    · simpa [axis] using z.property
    · intro j hj
      simp [axis,hj]
  · rintro ⟨i,hi,hj⟩
    refine Finset.mem_image.mpr ⟨(i,⟨x i,hi⟩),mem_univ _,?_⟩
    funext j
    by_cases h : j=i
    · simp [axis,h]
    · simp [axis,h,hj j h]

theorem ham_zero : (0:V q d) ∉ hamDirections := by
  simp [hamDirections_iff]

theorem ham_symm (x : V q d) (hx : x∈hamDirections) : -x∈hamDirections := by
  rw [hamDirections_iff] at hx ⊢
  obtain ⟨i,hi,hj⟩ := hx
  exact ⟨i,by simpa using hi,by intro j h; simp [hj j h]⟩

variable {W : Type*} [Fintype W] [DecidableEq W] [AddCommGroup W]

theorem hamming_quotient_readout (π : V q d →+ W)
    (hinj : Set.InjOn π ↑(hamDirections (q:=q) (d:=d)))
    (h0 : 0∉(hamDirections (q:=q) (d:=d)).image π)
    (t : ℝ) (w : W) :
    CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(hamDirections.image π) : Set W)).adjMatrix ℂ)
        t 0 w =
      ∑ y ∈ (Finset.univ.filter fun z => π z=w),
        ((q:ℂ)^d)⁻¹ * ∏ i : Fin d, scalarStep q t (y i) := by
  classical
  unfold CyclePilotMatrix.evolution
  have h := ordinary_quotient_readout π hamDirections hinj ham_zero h0 ham_symm
    (Complex.I*(t:ℂ)) 0 w
  rw [map_zero, ordinary_cayley_adj hamDirections ham_zero ham_symm] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro y hy
  exact ham_evolution t y

#print axioms hamDirections_iff
#print axioms ham_zero
#print axioms ham_symm
#print axioms hamming_quotient_readout
end NaturalClock
