import ClockSaturation

/-! Exact single-sector Fourier reduction, reusable after a saturated parity lock. -/
noncomputable section
open Finset Classical BentFourier
open scoped BigOperators
namespace NaturalClock

theorem unique_sector_readout {A B:Type*} [Fintype A] [Fintype B] [AddCommGroup A]
    (c:A→A→ℂ) (orth:∀ x,∑ h,c x h=if x=0 then (Fintype.card A:ℂ) else 0)
    (u:A→A) (hu:Function.Injective u) (z a₀:A) (hz:u a₀+z=0)
    (F:A→B→ℂ) :
    (∑ a:A,∑ b:B,∑ h:A,F a b*c (u a+z) h) =
      (Fintype.card A:ℂ)*(∑ b:B,F a₀ b) := by
  classical
  have hh (a:A) : u a+z=0 ↔ a=a₀ := by
    constructor
    · intro he
      apply hu
      have h : u a+z=u a₀+z := he.trans hz.symm
      exact add_right_cancel h
    · rintro rfl; exact hz
  simp_rw [← Finset.mul_sum,orth,hh]
  rw [Finset.sum_eq_single a₀]
  · simp [← Finset.sum_mul, mul_comm]
  · intro a _ ha; simp [ha]
  · simp

theorem basis_binary_readout {d k:ℕ}
    (z c₀:V 2 d) (F:V 2 d→V 2 k→ℂ) :
    (∑ a:V 2 d,∑ b:V 2 k,∑ h:V 2 d,F a b*ch (a+c₀+z) h) =
      (2:ℂ)^d*(∑ b:V 2 k,F (-c₀-z) b) := by
  classical
  have ho : ∀ x:V 2 d,(∑ h,ch x h)=(@ite ℂ (x=0) (Classical.propDecidable _) (Fintype.card (V 2 d):ℂ) 0) := by
    intro x
    rw [vector_sum]
    by_cases hx:x=0 <;> simp [hx,Fintype.card_fun,ZMod.card]
  have hi:Function.Injective (fun a:V 2 d=>a+c₀) := fun a b h=>add_right_cancel h
  have hz:(-c₀-z+c₀)+z=0 := by abel
  have h:=unique_sector_readout ch ho (fun a:V 2 d=>a+c₀) hi z (-c₀-z) hz F
  simpa [Fintype.card_fun,ZMod.card] using h

#print axioms unique_sector_readout
#print axioms basis_binary_readout
end NaturalClock
