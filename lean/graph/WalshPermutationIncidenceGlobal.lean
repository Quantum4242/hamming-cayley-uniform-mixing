import WalshPermutationIncidence
import WalshPermutationRowLock

/-! Global incidence count: seven nonzero directions, each with at most
one nonzero low row. Counting these incidences forces exactly the
three row-pattern alternatives used by the all-time locking argument. -/
noncomputable section
open Finset BentFourier BentCayleyBridge
open scoped BigOperators
namespace NaturalClock
set_option maxHeartbeats 500000

def threeNonzero : Finset (Bit 3) := Finset.univ.erase 0

theorem threeNonzero_card : threeNonzero.card=7 := by
  unfold threeNonzero
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  simp [ZMod.card]

theorem mem_threeNonzero (a:Bit 3) : a∈threeNonzero ↔ a≠0 := by simp [threeNonzero]

def walshRow (S:Finset (V 4 3)) (a:Bit 3) : Finset (Bit 3) :=
  threeNonzero.filter (fun p=>walshCoeff S a p≠0)

theorem walshRow_empty_coeff (S:Finset (V 4 3)) (a:Bit 3)
    (ha:(walshRow S a).card=0) :
    ∀ p,walshCoeff S a p=0 := by
  intro p
  by_cases hp:p=0
  · rw [hp,walshCoeff_zero_direction]
  · by_contra h
    have he:p∈walshRow S a := Finset.mem_filter.mpr ⟨(mem_threeNonzero p).mpr hp,h⟩
    have hz := Finset.card_eq_zero.mp ha
    rw [hz] at he
    simp at he

theorem walshColumn_card_formula (S:Finset (V 4 3)) (p:Bit 3) :
    (walshColumn S p).card=∑ a∈threeNonzero,if walshCoeff S a p≠0 then 1 else 0 := by
  rw [show walshColumn S p=threeNonzero.filter (fun a=>walshCoeff S a p≠0) by
    ext a; simp [walshColumn,mem_threeNonzero],Finset.card_filter]

theorem walsh_incidence_total (S:Finset (V 4 3)) :
    (∑ a∈threeNonzero,(walshRow S a).card)=(∑ p∈threeNonzero,(walshColumn S p).card) := by
  simp_rw [walshRow,Finset.card_filter,walshColumn_card_formula]
  exact Finset.sum_comm

theorem walshColumn_le_one (S:Finset (V 4 3)) (he:∀ p,Even (walshMultiplicity S p))
    (p:Bit 3) (hp:p∈threeNonzero) : (walshColumn S p).card≤1 := by
  rw [(walsh_local_geometry S p ((mem_threeNonzero p).mp hp) (he p)).2.1]
  split <;> omega

theorem walsh_row_singleton_coeff (S:Finset (V 4 3)) (he:∀ p,Even (walshMultiplicity S p))
    (a:Bit 3) (ha:a≠0) (hc:(walshRow S a).card=1) :
    ∃ p:Bit 3,∃ B:ℤ,p≠0 ∧ (B=2∨B= -2) ∧
       ∀ q,walshCoeff S a q=if q=p then B else 0 := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
  have hm : p∈walshRow S a := by simp [hp]
  have h0 : p≠0 := (mem_threeNonzero p).mp ((Finset.mem_filter.mp hm).1)
  have hcol : a∈walshColumn S p := by
    simp [walshColumn,ha,(Finset.mem_filter.mp hm).2]
  have hB := (walsh_local_geometry S p h0 (he p)).2.2 a hcol
  refine ⟨p,walshCoeff S a p,h0,hB,?_⟩
  intro q
  by_cases hq:q=p
  · simp [hq]
  · rw [if_neg hq]
    by_cases hz:q=0
    · simp [hz,walshCoeff_zero_direction]
    · by_contra hc'
      have hm' : q∈walshRow S a := Finset.mem_filter.mpr ⟨(mem_threeNonzero q).mpr hz,hc'⟩
      rw [hp] at hm'
      exact hq (Finset.mem_singleton.mp hm')

-- Elementary saturation of a sum of lower (or upper) unit bounds.
theorem unit_sum_lower_saturation {A:Type*} (s:Finset A) (f:A→ℕ)
    (hf:∀ x∈s,1≤f x) (hs:(∑ x∈s,f x)≤s.card) :
    ∀ x∈s,f x=1 := by
  intro x hx
  by_contra hn
  have hlt : (∑ _x∈s, (1:ℕ)) < ∑ y∈s,f y :=
    Finset.sum_lt_sum hf ⟨x,hx,by have hh:=hf x hx; omega⟩
  simp at hlt
  omega

theorem unit_sum_upper_saturation {A:Type*} (s:Finset A) (f:A→ℕ)
    (hf:∀ x∈s,f x≤1) (hs:s.card≤(∑ x∈s,f x)) :
    ∀ x∈s,f x=1 := by
  intro x hx
  by_contra hn
  have hlt : (∑ y∈s,f y) < ∑ _x∈s, (1:ℕ) :=
    Finset.sum_lt_sum hf ⟨x,hx,by have hh:=hf x hx; omega⟩
  simp at hlt
  omega

theorem walsh_even_three_row_case (S:Finset (V 4 3)) (he:∀ p,Even (walshMultiplicity S p)) :
    walshThreeRowCase S := by
  classical
  let row : Bit 3→ℕ := fun a=>(walshRow S a).card
  let col : Bit 3→ℕ := fun p=>(walshColumn S p).card
  have hc (p:Bit 3) (hp:p∈threeNonzero) : col p≤1 := walshColumn_le_one S he p hp
  have ht : (∑ a∈threeNonzero,row a)=(∑ p∈threeNonzero,col p) := walsh_incidence_total S
  have hsum : (∑ a∈threeNonzero,row a)≤7 := by
    rw [ht]
    calc
      _ ≤ ∑ _p∈threeNonzero,(1:ℕ) := Finset.sum_le_sum hc
      _ = 7 := by simp [threeNonzero_card]
  by_cases hex:∃ a∈threeNonzero,row a=0
  · obtain ⟨a,ha,ha0⟩:=hex
    by_cases hex':∃ b∈threeNonzero.erase a,row b=0
    · obtain ⟨b,hb,hb0⟩:=hex'
      exact Or.inl ⟨a,b,(Finset.mem_erase.mp hb).1.symm,
        walshRow_empty_coeff S a ha0,walshRow_empty_coeff S b hb0⟩
    · have hnon (b:Bit 3) (hb:b∈threeNonzero.erase a) : 1≤row b := by
        by_contra hn
        exact hex' ⟨b,hb,by omega⟩
      have hs : ∃ b∈threeNonzero.erase a,row b=1 := by
        by_contra hn
        have hlarge (b:Bit 3) (hb:b∈threeNonzero.erase a) : 2≤row b := by
          have h0:=hnon b hb
          have h1:row b≠1 := fun h=>hn ⟨b,hb,h⟩
          omega
        have h12 : 12≤∑ b∈threeNonzero.erase a,row b := by
          calc
            12 = ∑ _b∈threeNonzero.erase a,(2:ℕ) := by
                rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem ha,threeNonzero_card]
                norm_num
            _ ≤ _ := Finset.sum_le_sum hlarge
        have hh := Finset.sum_erase_add threeNonzero row ha
        omega
      obtain ⟨b,hb,hb1⟩:=hs
      have hb0:b≠0 := (mem_threeNonzero b).mp (Finset.mem_erase.mp hb).2
      obtain ⟨p,B,hp,hB,hrow⟩:=walsh_row_singleton_coeff S he b hb0 hb1
      exact Or.inr (Or.inl ⟨a,b,p,B,(Finset.mem_erase.mp hb).1.symm,hp,
        walshRow_empty_coeff S a ha0,hB,hrow⟩)
  · have hmin (a:Bit 3) (ha:a∈threeNonzero) : 1≤row a := by
      by_contra hn; exact hex ⟨a,ha,by omega⟩
    have harr : ∀ a∈threeNonzero,row a=1 := unit_sum_lower_saturation threeNonzero row
      hmin (by rwa [threeNonzero_card])
    have hs7 : (∑ a∈threeNonzero,row a)=7 := by
      calc
        _ = ∑ _a∈threeNonzero,(1:ℕ) := Finset.sum_congr rfl harr
        _ = 7 := by simp [threeNonzero_card]
    have hc1 : ∀ p∈threeNonzero,col p=1 :=
      unit_sum_upper_saturation threeNonzero col hc (by rw [←ht,hs7,threeNonzero_card])
    apply Or.inr; apply Or.inr
    constructor
    · intro p
      by_cases hp:p=0
      · simp [hp,walshCoeff_zero_direction]
      · rw [if_neg hp,walshCoeff_zero_row]
        have hh := hc1 p ((mem_threeNonzero p).mpr hp)
        have hgeom := (walsh_local_geometry S p hp (he p)).2.1
        change (walshColumn S p).card=1 at hh
        rw [hh] at hgeom
        have htwo : walshMultiplicity S p=2 := by
          by_contra hn; simp [hn] at hgeom
        simp [htwo]
    · intro a ha
      exact walsh_row_singleton_coeff S he a ha (harr a ((mem_threeNonzero a).mpr ha))

#print axioms threeNonzero_card
#print axioms walshRow_empty_coeff
#print axioms walsh_incidence_total
#print axioms walshColumn_le_one
#print axioms walsh_row_singleton_coeff
#print axioms unit_sum_lower_saturation
#print axioms unit_sum_upper_saturation
#print axioms walsh_even_three_row_case
end NaturalClock
