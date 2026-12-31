import CayleyTranslation

/-! End-to-end natural-clock Q1 for binary and ternary Hamming quotients.
    Exact return-probability criterion and nondegenerate dot-product criterion. -/
noncomputable section
open Finset Classical BentFourier AddChar
open scoped BigOperators
namespace NaturalClock
variable {q d:ℕ} [NeZero q]

def dot (x y : V q d) : ZMod q := ∑ i, x i*y i

theorem char_mul_sum {ι:Type*} (s:Finset ι) (f:ι→ZMod q) :
    (∏ i∈s, chi (f i))=chi (∑ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,ih]
    exact (map_add_eq_mul (ZMod.stdAddChar (N:=q)) _ _).symm

theorem binaryPair_char (a b:ZMod 2) : binaryPair a b=chi (a*b) := by
  have h : chi (1:ZMod 2)=(-1:ℂ) := by
    change ZMod.stdAddChar (1:ZMod 2) = -1
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    change Complex.exp (2*(Real.pi:ℂ)*Complex.I*((1:ZMod 2).val:ℂ)/2) = -1
    rw [show (1:ZMod 2).val=1 by decide, Nat.cast_one,mul_one]
    rw [show 2*(Real.pi:ℂ)*Complex.I/2=(Real.pi:ℂ)*Complex.I by ring]
    exact Complex.exp_pi_mul_I
  fin_cases a <;> fin_cases b
  · change (1:ℂ)=chi (0:ZMod 2); exact (map_zero_eq_one _).symm
  · change (1:ℂ)=chi (0:ZMod 2); exact (map_zero_eq_one _).symm
  · change (1:ℂ)=chi (0:ZMod 2); exact (map_zero_eq_one _).symm
  · change (-1:ℂ)=chi (1:ZMod 2); exact h.symm

theorem binaryPolar_dot (x y:V 2 d) : binaryPolar x y=chi (dot x y) := by
  unfold binaryPolar dot
  simp_rw [binaryPair_char]
  exact char_mul_sum _ _

theorem ternaryPolar_dot (x y:V 3 d) : ternaryPolar x y=chi (2*dot x y) := by
  unfold ternaryPolar dot
  simp_rw [ternaryPair]
  rw [char_mul_sum,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_assoc _ _ _

theorem chi_eq_one_iff (s:ZMod q) : chi s=1 ↔ s=0 := by
  change ZMod.stdAddChar s=1 ↔ s=0
  rw [← (ZMod.stdAddChar (N:=q)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff]

theorem binaryPolar_one (x y:V 2 d) : binaryPolar x y=1 ↔ dot x y=0 := by
  rw [binaryPolar_dot,chi_eq_one_iff]

theorem ternaryPolar_one (x y:V 3 d) : ternaryPolar x y=1 ↔ dot x y=0 := by
  rw [ternaryPolar_dot,chi_eq_one_iff,mul_eq_zero]
  exact or_iff_right (by decide : (2:ZMod 3)≠0)

variable {W:Type*} [Fintype W] [DecidableEq W] [AddCommGroup W]

def dotNondegenerate (π:V q d →+ W) : Prop :=
  ∀ x : π.ker, (∀ y : π.ker, dot x.val y.val=0) → x=0

theorem radical_card_iff {q d:ℕ} [NeZero q] (π : V q d →+ W)
    (B : V q d → V q d → ℂ) (hB0 : ∀ y, B 0 y=1)
    (hBL : ∀ x z y, B (x+z) y=B x y*B z y)
    (hB : ∀ x y, B x y=1 ↔ dot x y=0) :
    Fintype.card (radical (restrictPair π.ker B) (restrictZero π.ker B hB0)
        (restrictAdd π.ker B hBL)) = 1 ↔ dotNondegenerate π := by
  classical
  constructor
  · intro h x hx
    obtain ⟨z,hz⟩ := Fintype.card_eq_one_iff.mp h
    let u : radical (restrictPair π.ker B) (restrictZero π.ker B hB0)
        (restrictAdd π.ker B hBL) := ⟨x,fun y => (hB _ _).mpr (hx y)⟩
    exact congrArg Subtype.val ((hz u).trans (hz 0).symm)
  · intro h
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨0,fun x => Subtype.ext ?_⟩
    exact h x.val (fun y => (hB _ _).mp (x.property y))

def uniformAt (π : V q d →+ W) (t:ℝ) : Prop :=
  ∀ x y:W, ‖CyclePilotMatrix.evolution ((quotientGraph π).adjMatrix ℂ) t x y‖^2 =
    (Fintype.card W:ℝ)⁻¹

def uniformReturn (π:V q d →+ W) (t:ℝ) : Prop :=
  ‖CyclePilotMatrix.evolution ((quotientGraph π).adjMatrix ℂ) t 0 0‖^2 =
    (Fintype.card W:ℝ)⁻¹

theorem quadratic_quotient_classification (π : V q d →+ W)
    (hπ : Function.Surjective π) (hm : minDistanceThree π)
    (t:ℝ) (γ ζ:ℂ) (hphase : ∀ z:ZMod q, scalarStep q t z=γ*rootPhase ζ z)
    (hγ:Complex.normSq γ=(q:ℝ))
    (B : V q d → V q d → ℂ)
    (hB0:∀ y, B 0 y=1)
    (hBL:∀ x z y,B (x+z) y=B x y*B z y)
    (hBR:∀ x y z,B x (y+z)=B x y*B x z)
    (hB:∀ x y,B x y=1 ↔ dot x y=0)
    (hf0:hammingPhase ζ (0:V q d)=1)
    (hunit:∀ y:V q d,hammingPhase ζ y*starRingEnd ℂ (hammingPhase ζ y)=1)
    (hf:∀ x y:V q d,hammingPhase ζ (x+y)=hammingPhase ζ x*hammingPhase ζ y*B x y) :
    (uniformAt π t ↔ dotNondegenerate π) ∧
      (uniformReturn π t ↔ dotNondegenerate π) := by
  have hentry (v:V q d) : ‖CyclePilotMatrix.evolution ((quotientGraph π).adjMatrix ℂ) t 0 (π v)‖^2 =
      (Fintype.card W:ℝ)⁻¹ ↔ dotNondegenerate π :=
    (quotient_probability_iff π hπ (ham_inj_of_distance π hm)
      (ham_nonzero_image_of_distance π hm) t γ ζ hphase hγ v).trans
      ((coset_card_iff π.ker B hB0 hBL hBR (hammingPhase ζ) v hf0 hunit hf).trans
        (radical_card_iff π B hB0 hBL hB))
  have hr : uniformReturn π t ↔ dotNondegenerate π := by
    simpa [uniformReturn] using hentry 0
  refine ⟨?_, hr⟩
  constructor
  · intro h
    exact hr.mp (h 0 0)
  · intro h x y
    rw [quotient_translation π hm t x y]
    obtain ⟨v,hv⟩ := hπ (y-x)
    rw [← hv]
    exact (hentry v).mpr h

theorem binary_Q1 (π : V 2 d →+ W)
    (hπ : Function.Surjective π) (hm:minDistanceThree π) :
    (uniformAt π (Real.pi/4) ↔ dotNondegenerate π) ∧
      (uniformAt π (Real.pi/4) ↔ uniformReturn π (Real.pi/4)) := by
  obtain ⟨h,r⟩ := quadratic_quotient_classification π hπ hm _ binaryScale Complex.I
    binary_scalar binaryScale_norm binaryPolar binary_vec_zero binary_vec_add_left
    binary_vec_add_right binaryPolar_one binary_phase_zero binary_phase_unit binary_vec_polar
  exact ⟨h,h.trans r.symm⟩

theorem ternary_Q1 (π : V 3 d →+ W)
    (hπ : Function.Surjective π) (hm:minDistanceThree π) :
    (uniformAt π (2*Real.pi/9) ↔ dotNondegenerate π) ∧
      (uniformAt π (2*Real.pi/9) ↔ uniformReturn π (2*Real.pi/9)) := by
  obtain ⟨h,r⟩ := quadratic_quotient_classification π hπ hm _ ternaryScale ternaryRoot
    ternary_scalar ternaryScale_norm ternaryPolar ternary_vec_zero ternary_vec_add_left
    ternary_vec_add_right ternaryPolar_one ternary_phase_zero ternary_phase_unit ternary_vec_polar
  exact ⟨h,h.trans r.symm⟩

#print axioms binaryPolar_one
#print axioms ternaryPolar_one
#print axioms radical_card_iff
#print axioms quadratic_quotient_classification
#print axioms binary_Q1
#print axioms ternary_Q1
end NaturalClock
