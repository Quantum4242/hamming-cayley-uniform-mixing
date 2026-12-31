import InvolutionMomentXor

/-! Constructive induction for ordinary subset moment syndromes. 
The dimension-extension step needs no cardinality enumeration. -/
noncomputable section
open Finset
open scoped BigOperators
namespace NaturalClock.Moment

section FiniteExponentTwo
variable {G : Type*} [DecidableEq G] [Fintype G] [AddCommGroup G]
variable (htwo : ∀ x : G, x+x = 0)

private theorem away_from_small (s : Finset G) (h : s.card < Fintype.card G) :
    ∃ x : G, x ∉ s := by
  by_contra! hn
  have he : s = univ := Finset.eq_univ_of_forall hn
  rw [he, card_univ] at h
  omega

include htwo

private theorem cancel_two (a b c : G) (h : a+b=c) : b=a+c := by
  rw [← h, ← add_assoc, htwo, zero_add]

private theorem triangle_sums (u v : G) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ({u,v,u+v} : Finset G).card = 3 ∧
      (∑ r ∈ ({u,v,u+v} : Finset G), r) = 0 := by
  have h1 : u ≠ u+v := by
    intro h
    apply hv
    have := cancel_two htwo u v u h.symm
    simpa [htwo] using this
  have h2 : v ≠ u+v := by
    intro h
    apply hu
    have hh : v+u=v := by simpa [add_comm] using h.symm
    simpa [htwo] using cancel_two htwo v u v hh
  constructor
  · rw [Finset.card_insert_of_notMem (by simp [huv,h1]),
        Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]
  · rw [Finset.sum_insert (by simp [huv,h1]), Finset.sum_insert (by simp [h2]),
      Finset.sum_singleton]
    rw [← add_assoc, htwo]
/-- In any finite elementary binary group of order >8, every pair of a
cardinality residue mod four and a vector sum is achieved by a genuine subset. -/
theorem subset_card_xor (hsize : 8 < Fintype.card G) (k : ZMod 4) (x : G) :
    ∃ S : Finset G, (S.card : ZMod 4) = k ∧ (∑ r ∈ S, r) = x := by
  obtain ⟨u, hu⟩ := away_from_small ({0,x} : Finset G) (by
    have h := Finset.card_insert_le (s := ({x} : Finset G)) 0
    simp at h
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  obtain ⟨v, hv⟩ := away_from_small ({0,x,u,x+u} : Finset G) (by
    calc
      _ ≤ 4 := by
        have hs := Finset.card_insert_le 0 ({x,u,x+u}:Finset G)
        have ht := Finset.card_insert_le x ({u,x+u}:Finset G)
        have hr := Finset.card_insert_le u ({x+u}:Finset G)
        simp at hr
        omega
      _ < _ := by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  have huv : u ≠ v := Ne.symm hv.2.2.1
  fin_cases k
  · by_cases hx : x = 0
    · exact ⟨∅, by change ((0:ℕ):ZMod 4)=0; decide, by simp [hx]⟩
    · have ha : x+u+v ≠ 0 := by
        intro h
        apply hv.2.2.2
        have hh := cancel_two htwo (x+u) v 0 h
        simpa using hh
      have hb : u ≠ x+u+v := by
        intro h
        apply hv.2.1
        have hh : (x+u)+v=(x+u)+x := by
          rw [← h]
          calc
            u = u+(x+x) := by rw [htwo, add_zero]
            _ = (x+u)+x := by abel
        exact add_left_cancel hh
      have hc : v ≠ x+u+v := by
        intro h
        apply hu.2
        have hh : x+u=0 := by
          apply add_right_cancel (b := v)
          simpa [h.symm]
        have hh' := cancel_two htwo x u 0 hh
        simpa using hh'
      refine ⟨{0,u,v,x+u+v}, ?_, ?_⟩
      · have hcard : ({(0:G),u,v,x+u+v} : Finset G).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm hu.1, Ne.symm hv.1, Ne.symm ha]),
            Finset.card_insert_of_notMem (by simp [huv,hb]),
            Finset.card_insert_of_notMem (by simp [hc]), Finset.card_singleton]
        rw [hcard]
        change ((4:ℕ):ZMod 4)=0
        decide
      · have hs : (∑ r ∈ ({(0:G),u,v,x+u+v} : Finset G), r) = u+v+(x+u+v) := by
          rw [Finset.sum_insert (by simp [Ne.symm hu.1, Ne.symm hv.1, Ne.symm ha]),
              Finset.sum_insert (by simp [huv,hb]), Finset.sum_insert (by simp [hc]), Finset.sum_singleton]
          abel
        rw [hs]
        calc
          _ = x+(u+u)+(v+v) := by abel
          _ = x := by simp [htwo]
  · exact ⟨{x}, by rw [Finset.card_singleton]; change (1:ZMod 4)=1; rfl, by simp⟩
  · by_cases hx : x = 0
    · obtain ⟨w, hw⟩ := away_from_small ({0,u,v,u+v} : Finset G) (by
        calc
          _ ≤ 4 := by
            have hs := Finset.card_insert_le 0 ({u,v,u+v}:Finset G)
            have ht := Finset.card_insert_le u ({v,u+v}:Finset G)
            have hr := Finset.card_insert_le v ({u+v}:Finset G)
            simp at hr
            omega
          _ < _ := by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      obtain ⟨z, hz⟩ := away_from_small
          ({0,u,v,u+v,w,w+u,w+v,w+(u+v)} : Finset G) (by
        calc
          _ ≤ 8 := by
            have h0 := Finset.card_insert_le 0 ({u,v,u+v,w,w+u,w+v,w+(u+v)}:Finset G)
            have h1 := Finset.card_insert_le u ({v,u+v,w,w+u,w+v,w+(u+v)}:Finset G)
            have h2 := Finset.card_insert_le v ({u+v,w,w+u,w+v,w+(u+v)}:Finset G)
            have h3 := Finset.card_insert_le (u+v) ({w,w+u,w+v,w+(u+v)}:Finset G)
            have h4 := Finset.card_insert_le w ({w+u,w+v,w+(u+v)}:Finset G)
            have h5 := Finset.card_insert_le (w+u) ({w+v,w+(u+v)}:Finset G)
            have h6 := Finset.card_insert_le (w+v) ({w+(u+v)}:Finset G)
            simp at h6
            omega
          _ < _ := hsize)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      let S : Finset G := {u,v,u+v}
      let T : Finset G := {w,z,w+z}
      have hS := triangle_sums htwo u v hu.1 hv.1 huv
      have hT := triangle_sums htwo w z hw.1 hz.1 (Ne.symm hz.2.2.2.2.1)
      have hd : Disjoint S T := by
        apply Finset.disjoint_left.mpr
        intro r hr ht
        change r ∈ ({u,v,u+v}:Finset G) at hr
        change r ∈ ({w,z,w+z}:Finset G) at ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr ht
        rcases hr with h | h | h <;> subst r
        · rcases ht with h | h | h
          · exact hw.2.1 h.symm
          · exact hz.2.1 h.symm
          · exact hz.2.2.2.2.2.1 (cancel_two htwo w z u h.symm)
        · rcases ht with h | h | h
          · exact hw.2.2.1 h.symm
          · exact hz.2.2.1 h.symm
          · exact hz.2.2.2.2.2.2.1 (cancel_two htwo w z v h.symm)
        · rcases ht with h | h | h
          · exact hw.2.2.2 h.symm
          · exact hz.2.2.2.1 h.symm
          · exact hz.2.2.2.2.2.2.2 (cancel_two htwo w z (u+v) h.symm)
      refine ⟨S ∪ T, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hd]
        change ((S.card+T.card : ℕ) : ZMod 4) = 2
        rw [show S.card=3 from hS.1, show T.card=3 from hT.1]
        change ((6:ℕ):ZMod 4)=2
        decide
      · rw [Finset.sum_union hd, hx]
        change (∑ r ∈ S, r) + (∑ r ∈ T, r) = 0
        rw [hS.2, hT.2, add_zero]
    · refine ⟨{0,x}, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simpa using Ne.symm hx), Finset.card_singleton]
        change ((2:ℕ):ZMod 4)=2
        decide
      · rw [Finset.sum_insert (by simp [Ne.symm hx]), Finset.sum_singleton, zero_add]
  · have h1 : x+u ≠ x+v := by
      intro h
      exact huv (add_left_cancel h)
    have h2 : x+u ≠ x+u+v := by
      intro h
      exact hv.1 (add_left_cancel (show (x+u)+v=(x+u)+0 by simpa using h.symm))
    have h3 : x+v ≠ x+u+v := by
      intro h
      have hh : (x+v)+u=(x+v)+0 := by
        calc
          _ = x+u+v := by abel
          _ = x+v := h.symm
          _ = _ := by simp
      exact hu.1 (add_left_cancel hh)
    refine ⟨{x+u,x+v,x+u+v}, ?_, ?_⟩
    · have hcard : ({x+u,x+v,x+u+v}:Finset G).card=3 := by
        rw [Finset.card_insert_of_notMem (by simp [h1,h2]),
            Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
      rw [hcard]
      change ((3:ℕ):ZMod 4)=3
      decide
    · have hs : (∑ r ∈ ({x+u,x+v,x+u+v}:Finset G), r) =
          (x+u)+(x+v)+(x+u+v) := by
        rw [Finset.sum_insert (by simp [h1,h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]
        abel
      rw [hs]
      calc
        _ = x+(x+x)+(u+u)+(v+v) := by abel
        _ = x := by simp [htwo]
end FiniteExponentTwo

#print axioms subset_card_xor
end NaturalClock.Moment
