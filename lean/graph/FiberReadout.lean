import HammingClockPhase
import Mathlib.GroupTheory.Index

/-! Exact quotient fiber and normalized energy readout; no new graph assumptions. -/
noncomputable section
open Finset Classical BentFourier
open scoped BigOperators ComplexConjugate
namespace NaturalClock
variable {G W : Type*} [Fintype G] [Fintype W] [AddCommGroup G] [AddCommGroup W]

instance kerFinite (π : G →+ W) : Fintype π.ker := Fintype.ofFinite _

def fiberEquiv (π : G →+ W) (v : G) : π.ker ≃ {y : G // π y = π v} where
  toFun x := ⟨x.val+v, by simp [map_add, AddMonoidHom.mem_ker.mp x.property]⟩
  invFun y := ⟨y.val-v, by simp [AddMonoidHom.mem_ker,map_sub,y.property]⟩
  left_inv := by intro x; apply Subtype.ext; exact add_sub_cancel_right _ _
  right_inv := by intro y; apply Subtype.ext; exact sub_add_cancel _ _

theorem fiber_sum (π : G →+ W) (f : G → ℂ) (v : G) :
    (∑ y ∈ Finset.univ.filter (fun y => π y=π v), f y) =
      ∑ x : π.ker, f (x.val+v) := by
  classical
  letI : Fintype {y : G // π y=π v} := Fintype.ofFinite _
  rw [Finset.sum_subtype (p:=fun y : G => π y=π v) _ (by simp) f]
  exact (Fintype.sum_equiv (fiberEquiv π v)
    (fun x : π.ker => f (x.val+v)) (fun y : {y // π y=π v} => f y.val)
    (fun x => rfl)).symm

theorem kernel_card (π : G →+ W) (hπ : Function.Surjective π) :
    Fintype.card π.ker * Fintype.card W = Fintype.card G := by
  simpa only [Nat.card_eq_fintype_card] using AddSubgroup.card_ker_mul_card_of_surjective hπ

theorem energy_of_sum (f : G → ℂ) :
    energy f = (Complex.normSq (∑ x, f x) : ℂ) :=
  Complex.mul_conj _

variable {q d : ℕ} [NeZero q] [DecidableEq W]

abbrev quotientGraph (π : V q d →+ W) : SimpleGraph W :=
  SimpleGraph.addCayley (↑(hamDirections.image π) : Set W)

theorem quotient_coset_amplitude (π : V q d →+ W)
    (hinj : Set.InjOn π ↑(hamDirections (q:=q) (d:=d)))
    (h0 : 0∉(hamDirections (q:=q) (d:=d)).image π)
    (t : ℝ) (γ ζ : ℂ) (hphase : ∀ z : ZMod q, scalarStep q t z=γ*rootPhase ζ z)
    (v : V q d) :
    CyclePilotMatrix.evolution ((quotientGraph π).adjMatrix ℂ) t 0 (π v) =
      (((q:ℂ)^d)⁻¹ * γ^d) *
          ∑ x : π.ker, hammingPhase ζ (x.val+v) := by
  calc
    _ = (((q:ℂ)^d)⁻¹*γ^d) *
      ∑ y∈Finset.univ.filter (fun z => π z=π v), hammingPhase ζ y :=
        hamming_quotient_phase π hinj h0 t γ ζ hphase (π v)
    _ = _ := by
      congr 1
      convert fiber_sum π (hammingPhase ζ) v using 1
      apply Finset.sum_congr (by ext; simp)
      intro x hx; rfl

theorem scale_norm (γ : ℂ) (hγ : Complex.normSq γ = (q:ℝ)) :
    Complex.normSq (((q:ℂ)^d)⁻¹*γ^d) = ((q:ℝ)^d)⁻¹ := by
  rw [Complex.normSq_mul, Complex.normSq_inv, map_pow, map_pow, hγ,
    Complex.normSq_natCast]
  have h : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp
  ring

theorem quotient_probability_iff (π : V q d →+ W)
    (hπ : Function.Surjective π)
    (hinj : Set.InjOn π ↑(hamDirections (q:=q) (d:=d)))
    (h0 : 0∉(hamDirections (q:=q) (d:=d)).image π)
    (t : ℝ) (γ ζ : ℂ) (hphase : ∀ z : ZMod q, scalarStep q t z=γ*rootPhase ζ z)
    (hγ : Complex.normSq γ=(q:ℝ)) (v : V q d) :
    ‖CyclePilotMatrix.evolution ((quotientGraph π).adjMatrix ℂ) t 0 (π v)‖^2 =
      (Fintype.card W : ℝ)⁻¹ ↔
      energy (cosetPhase π.ker (hammingPhase ζ) v) = (Fintype.card π.ker : ℂ) := by
  rw [quotient_coset_amplitude π hinj h0 t γ ζ hphase, Complex.sq_norm,
    Complex.normSq_mul, scale_norm γ hγ, energy_of_sum]
  have hc : (Fintype.card π.ker : ℝ)*(Fintype.card W : ℝ)=(q:ℝ)^d := by
    exact_mod_cast (show Fintype.card π.ker * Fintype.card W = q^d by
      simpa [Fintype.card_fun,ZMod.card] using kernel_card π hπ)
  have hW : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq : (q:ℝ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
  change ((q:ℝ)^d)⁻¹*Complex.normSq (∑ x : π.ker, hammingPhase ζ (x.val+v)) =
    (Fintype.card W : ℝ)⁻¹ ↔
      (Complex.normSq (∑ x : π.ker, hammingPhase ζ (x.val+v)) : ℂ) =
        (Fintype.card π.ker : ℂ)
  rw [← Complex.ofReal_natCast, Complex.ofReal_inj]
  constructor
  · intro h
    apply (mul_right_cancel₀ hW)
    field_simp at h
    linarith
  · intro h
    rw [h, ← hc]
    field_simp

#print axioms fiber_sum
#print axioms kernel_card
#print axioms quotient_coset_amplitude
#print axioms scale_norm
#print axioms quotient_probability_iff
end NaturalClock
