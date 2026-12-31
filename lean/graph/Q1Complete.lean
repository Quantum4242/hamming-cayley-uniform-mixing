import Q1Quaternary

/-! Unified original Question 1 statement for all natural Hamming clocks.
    No assumption that the quotient code is free; no enumeration of codes. -/
noncomputable section
open Finset Classical BentFourier
open scoped BigOperators
namespace NaturalClock

def standardClock (q:ℕ) : ℝ := if q=3 then 2*Real.pi/9 else Real.pi/4
def standardPhase (q:ℕ) : ℂ := if q=2 then Complex.I else if q=3 then ternaryRoot else -1

variable {q d:ℕ} [NeZero q]
variable {W:Type*} [Fintype W] [DecidableEq W] [AddCommGroup W]

/-- In the original quotient graph, checking only its zero-coset weight phase
sum is sufficient, for every alphabet with a natural complete graph IUM time. -/
theorem Q1_complete (hq : q=2 ∨ q=3 ∨ q=4) (π : V q d →+ W)
    (hπ:Function.Surjective π) (hm:minDistanceThree π) :
    uniformAt π (standardClock q) ↔
      energy (cosetPhase π.ker (hammingPhase (standardPhase q)) 0) =
        (Fintype.card π.ker:ℂ) := by
  rcases hq with h2|h3|h4
  · subst q
    have h := (binary_Q1 π hπ hm).2
    have hh := quotient_probability_iff π hπ (ham_inj_of_distance π hm)
      (ham_nonzero_image_of_distance π hm) (Real.pi/4) binaryScale Complex.I
      binary_scalar binaryScale_norm 0
    exact h.trans (by simpa [uniformReturn,standardClock,standardPhase] using hh)
  · subst q
    have h := (ternary_Q1 π hπ hm).2
    have hh := quotient_probability_iff π hπ (ham_inj_of_distance π hm)
      (ham_nonzero_image_of_distance π hm) (2*Real.pi/9) ternaryScale ternaryRoot
      ternary_scalar ternaryScale_norm 0
    exact h.trans (by simpa [uniformReturn,standardClock,standardPhase] using hh)
  · subst q
    have h := (quaternary_Q1 π hπ hm).2
    have hh := quotient_probability_iff π hπ (ham_inj_of_distance π hm)
      (ham_nonzero_image_of_distance π hm) (Real.pi/4) quaternaryScale (-1)
      quaternary_scalar quaternaryScale_norm 0
    exact h.trans (by simpa [uniformReturn,standardClock,standardPhase] using hh)

theorem quaternaryCriterion_explicit (C:AddSubgroup (V 4 d)) :
    quaternaryCriterion C ↔ lowCode C=torsionCode C ∧
      ∀ x:lowCode C, (∀ y:lowCode C,dot x.val y.val=0) → x=0 := by
  unfold quaternaryCriterion
  constructor
  · rintro ⟨he,hc⟩
    refine ⟨he,?_⟩
    intro x hx
    obtain ⟨z,hz⟩ := Fintype.card_eq_one_iff.mp hc
    let u : orthRad (lowCode C) := ⟨x,hx⟩
    exact congrArg Subtype.val ((hz u).trans (hz 0).symm)
  · rintro ⟨he,hn⟩
    refine ⟨he,Fintype.card_eq_one_iff.mpr ⟨0,?_⟩⟩
    intro x
    exact Subtype.ext (hn x.val x.property)

theorem hammingPhase_weight (ζ:ℂ) (x:V q d) :
    hammingPhase ζ x=ζ^(weight x) := by
  unfold hammingPhase rootPhase weight
  rw [← Finset.prod_const (s:=Finset.univ.filter fun i => x i≠0), Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : x i=0 <;> simp [h]

/-- Literal weight-distribution version of Godsil–Zhan Question 1. -/
theorem Q1_weight_distribution (hq : q=2 ∨ q=3 ∨ q=4) (π : V q d →+ W)
    (hπ:Function.Surjective π) (hm:minDistanceThree π) :
    uniformAt π (standardClock q) ↔
      energy (fun x:π.ker => standardPhase q ^ weight x.val) =
        (Fintype.card π.ker:ℂ) := by
  rw [Q1_complete hq π hπ hm]
  have hf : cosetPhase π.ker (hammingPhase (standardPhase q)) 0 =
      (fun x:π.ker => standardPhase q ^ weight x.val) := by
    funext x
    simp [cosetPhase,hammingPhase_weight]
  rw [hf]

#print axioms Q1_complete
#print axioms hammingPhase_weight
#print axioms Q1_weight_distribution
#print axioms quaternaryCriterion_explicit
end NaturalClock
