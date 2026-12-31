import QuadraticGauss

/-! Twisting by the character induced by a coset shift does not alter
the nondegeneracy test. This gives the actual zero-coset check at the
quadratic Fourier level, without coset enumeration. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace NaturalClock
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable (C : AddSubgroup G) [Fintype C]
variable (B : G → G → ℂ)
variable (hB0 : ∀ y, B 0 y=1)
variable (hBL : ∀ x z y, B (x+z) y=B x y*B z y)
variable (hBR : ∀ x y z, B x (y+z)=B x y*B x z)

def restrictPair (x y : C) : ℂ := B x y
include hB0 in
theorem restrictZero (y : C) : restrictPair C B 0 y=1 := hB0 y
include hBL in
theorem restrictAdd (x z y : C) :
    restrictPair C B (x+z) y=restrictPair C B x y*restrictPair C B z y :=
  hBL x z y
include hBR in
theorem restrictAddR (x y z : C) :
    restrictPair C B x (y+z)=restrictPair C B x y*restrictPair C B x z :=
  hBR x y z

def cosetPhase (f : G → ℂ) (v : G) (x : C) : ℂ := f ((x:G)+v)
def twistedPhase (f : G → ℂ) (v : G) (x : C) : ℂ := f x * B x v

theorem coset_energy_eq (f : G → ℂ) (v : G)
    (hunit : ∀ y, f y*conj (f y)=1)
    (hf : ∀ x y, f (x+y)=f x*f y*B x y) :
    energy (cosetPhase C f v) = energy (twistedPhase C B f v) := by
  have hh (x:C) : cosetPhase C f v x= f v * twistedPhase C B f v x := by
    unfold cosetPhase twistedPhase
    rw [hf]
    ring
  unfold energy
  simp_rw [hh, ← Finset.mul_sum, map_mul]
  calc
    _ = (f v * conj (f v)) *
        ((∑ x : C, twistedPhase C B f v x) * conj (∑ x : C, twistedPhase C B f v x)) := by ring
    _ = _ := by rw [hunit,one_mul]

theorem twisted_unit (f : G → ℂ) (v : G)
    (hunit : ∀ y, f y*conj (f y)=1)
    (hf : ∀ x y, f (x+y)=f x*f y*B x y)
    (x : C) : twistedPhase C B f v x * conj (twistedPhase C B f v x) = 1 := by
  have hh : cosetPhase C f v x = f v*twistedPhase C B f v x := by
    unfold cosetPhase twistedPhase
    rw [hf]
    ring
  have he := hunit ((x:G)+v)
  change cosetPhase C f v x * conj (cosetPhase C f v x)=1 at he
  rw [hh,map_mul] at he
  have he' : (f v*conj (f v))*(twistedPhase C B f v x*conj (twistedPhase C B f v x))=1 := by
    convert he using 1 <;> ring
  rwa [hunit,one_mul] at he'

include hBR in
theorem coset_card_iff (f : G → ℂ) (v : G)
    (hz : f 0=1)
    (hunit : ∀ y, f y*conj (f y)=1)
    (hf : ∀ x y, f (x+y)=f x*f y*B x y) :
    energy (cosetPhase C f v) = (Fintype.card C : ℂ) ↔
      Fintype.card (radical (restrictPair C B) (restrictZero C B hB0)
        (restrictAdd C B hBL)) = 1 := by
  rw [coset_energy_eq C B f v hunit hf]
  apply energy_card_iff
  · unfold twistedPhase
    change f 0*B 0 v=1
    rw [hz,hB0,one_mul]
  · exact twisted_unit C B f v hunit hf
  · intro x y
    unfold twistedPhase restrictPair
    change f ((x:G)+(y:G)) * B ((x:G)+(y:G)) v =
      f x*B x v*(f y*B y v)*B x y
    rw [hf,hBL]
    ring
  · exact restrictAddR C B hBR

include hB0 hBL hBR in
theorem zero_coset_suffices (f : G → ℂ)
    (hz : f 0=1)
    (hunit : ∀ y, f y*conj (f y)=1)
    (hf : ∀ x y, f (x+y)=f x*f y*B x y) :
    (∀ v : G, energy (cosetPhase C f v) = (Fintype.card C : ℂ)) ↔
      energy (cosetPhase C f 0) = (Fintype.card C : ℂ) := by
  constructor
  · intro h
    exact h 0
  · intro h v
    exact (coset_card_iff C B hB0 hBL hBR f v hz hunit hf).mpr
      ((coset_card_iff C B hB0 hBL hBR f 0 hz hunit hf).mp h)

#print axioms coset_energy_eq
#print axioms twisted_unit
#print axioms coset_card_iff
#print axioms zero_coset_suffices
end NaturalClock
