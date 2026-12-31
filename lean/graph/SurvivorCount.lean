import QuaternaryFiber
import Mathlib.GroupTheory.OrderOfElement

/-! Exact survivor cardinal by two finite character sums, and parity. -/
noncomputable section
open Finset Classical BentFourier
open scoped BigOperators
namespace NaturalClock
variable {d : ℕ} (S : AddSubgroup (V 2 d)) [Fintype S]

def orthRad : AddSubgroup S where
  carrier := {x | ∀ y:S, dot x.val y.val=0}
  zero_mem' := by intro y; rw [dot_symm]; exact dot_zero_r _
  add_mem' := by
    intro x z hx hz y
    change dot (x.val+z.val) y.val=0
    rw [dot_add_l,hx y,hz y,zero_add]
  neg_mem' := by
    intro x hx y
    have h := dot_add_l (-x.val) x.val y.val
    rw [neg_add_cancel,dot_symm 0,dot_zero_r,hx y,add_zero] at h
    exact h.symm

instance orthRadFintype : Fintype (orthRad S) := Fintype.ofFinite _

def good (a:V 2 d) (b:S) : Prop := ∀ t:S, dot (a+b.val) t.val=0

def goodSet (a:V 2 d) : Finset S := Finset.univ.filter (good S a)

theorem good_count (a:V 2 d) :
    ((goodSet S a).card:ℤ) = ∑ t:orthRad S, bsign (dot a t.val.val) := by
  have h1 : (∑ b:S, ∑ t:S, bsign (dot (a+b.val) t.val)) =
      (Fintype.card S : ℤ)*((goodSet S a).card:ℤ) := by
    simp_rw [bsign_sum_subgroup]
    unfold goodSet
    rw [Finset.card_eq_sum_ones, Nat.cast_sum,Finset.mul_sum]
    simp only [Nat.cast_one, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : good S a t
    · have h' : ∀ b:S,dot (a+t.val) b.val=0 := h
      rw [ite_eq_left h',ite_eq_left h,mul_one]
    · have h' : ¬∀ b:S,dot (a+t.val) b.val=0 := h
      rw [ite_eq_right h',ite_eq_right h]
  have h2 : (∑ b:S, ∑ t:S, bsign (dot (a+b.val) t.val)) =
      (Fintype.card S : ℤ)*∑ t:orthRad S, bsign (dot a t.val.val) := by
    rw [Finset.sum_comm]
    simp_rw [dot_add_l,bsign_add,← Finset.mul_sum]
    have h (t:S) : (∑ b:S, bsign (dot b.val t.val)) =
        if ∀ b:S,dot t.val b.val=0 then (Fintype.card S:ℤ) else 0 := by
      simp_rw [dot_symm _ t.val]
      exact bsign_sum_subgroup S t.val
    simp_rw [h]
    have h' (t:S) : bsign (dot a t.val) *
        (if ∀ b:S,dot t.val b.val=0 then (Fintype.card S:ℤ) else 0) =
        if ∀ b:S,dot t.val b.val=0 then (Fintype.card S:ℤ)*bsign (dot a t.val) else 0 := by
      split_ifs <;> ring
    simp_rw [h']
    rw [← Finset.sum_filter,← Finset.mul_sum]
    congr 1
    exact Finset.sum_subtype _ (by simp [orthRad]) _
  exact mul_left_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card S≠0))
    (h1.symm.trans h2)

theorem good_count_dichotomy (a:V 2 d) :
    (goodSet S a).card = 0 ∨ (goodSet S a).card = Fintype.card (orthRad S) := by
  have h := good_count S a
  let T : AddSubgroup (V 2 d) := (orthRad S).map S.subtype
  have hinj : Function.Injective (fun x : orthRad S => (⟨x.val.val, AddSubgroup.mem_map.mpr
      ⟨x.val,x.property,rfl⟩⟩ : T)) := by
    intro x y h
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun t:T => t.val) h
  have hsurj : Function.Surjective (fun x : orthRad S => (⟨x.val.val, AddSubgroup.mem_map.mpr
      ⟨x.val,x.property,rfl⟩⟩ : T)) := by
    intro t
    obtain ⟨u,hu,he⟩ := AddSubgroup.mem_map.mp t.property
    exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  letI : Fintype T := Fintype.ofFinite _
  let e : orthRad S ≃ T := Equiv.ofBijective _ ⟨hinj,hsurj⟩
  have hs := Fintype.sum_equiv e (fun x : orthRad S => bsign (dot a x.val.val))
    (fun t:T => bsign (dot a t.val)) (fun _ => rfl)
  rw [hs,bsign_sum_subgroup] at h
  split_ifs at h
  · right
    exact_mod_cast h.trans (congrArg (fun n:ℕ => (n:ℤ)) (Fintype.card_congr e).symm)
  · left
    exact_mod_cast h

theorem good_count_one (a:V 2 d) (h : Fintype.card (orthRad S)=1) :
    (goodSet S a).card=1 := by
  obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp h
  have hz (t:orthRad S) : t=0 := (hx t).trans (hx 0).symm
  have he := good_count S a
  simp_rw [hz,show (0:orthRad S).val.val=0 from rfl,dot_zero_r,bsign] at he
  simpa [h] using he

-- A signed sum of ±1 has the same parity as the number of summands.
theorem signed_count_mod2 {ι:Type*} (s:Finset ι) (f:ι→ℤ)
    (h : ∀ x∈s, f x=1 ∨ f x= -1) :
    (((∑ x∈s,f x):ℤ):ZMod 2) = (s.card:ZMod 2) := by
  rw [Int.cast_sum,Finset.card_eq_sum_ones,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rcases h x hx with he|he <;> rw [he] <;> decide

theorem orthRad_even (h : Fintype.card (orthRad S)≠1) :
    2∣Fintype.card (orthRad S) := by
  have hne : ∃ x:orthRad S,x≠0 := by
    by_contra! hh
    exact h (Fintype.card_eq_one_iff.mpr ⟨0,hh⟩)
  obtain ⟨r,hr⟩ := hne
  have hr2 : (2:ℕ) • r=0 := by
    apply Subtype.ext; apply Subtype.ext; funext i
    change (2:ℕ) • r.val.val i=0
    rw [two_nsmul]
    generalize r.val.val i = z
    fin_cases z <;> decide
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hr2
  have hord : addOrderOf r=2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1|h2
    · exact False.elim (hr (AddMonoid.addOrderOf_eq_one_iff.mp h1))
    · exact h2
  have hcard := AddSubgroup.card_dvd_of_le (le_top : AddSubgroup.zmultiples r ≤ ⊤)
  rw [Nat.card_zmultiples,hord,AddSubgroup.card_top,Nat.card_eq_fintype_card] at hcard
  exact hcard

#print axioms good_count
#print axioms good_count_dichotomy
#print axioms good_count_one
#print axioms signed_count_mod2
#print axioms orthRad_even
end NaturalClock
