import ThinQuotientEndpoint

/-! Exact circuit kernel count and symbolically evaluated cut observable. -/
noncomputable section
open Classical Finset BentFourier
open scoped BigOperators
namespace ThinQuotient
open NaturalClock SwitchCorrelation

variable {J:Type*} [Fintype J] [DecidableEq J]
variable {d k:ℕ}

def allOdd (u:J→Fin 4) : Prop := ∀ j,u j=1 ∨ u j=3
def oddFlip (u:J→Fin 4) : J→Fin 4 := fun j=>if u j=1 then 3 else 1
def diffWord (u v:J→Fin 4) : J→Fin 4 := fun j=>if u j=v j then 0 else 2

theorem oddFlip_odd (u:J→Fin 4) (hu:allOdd u) : allOdd (oddFlip u) := by
  intro j; rcases hu j with h|h <;> simp [oddFlip,h]

theorem oddFlip_ne [Nonempty J] (u:J→Fin 4) (hu:allOdd u) : oddFlip u≠u := by
  intro h; let j:J:=Classical.choice inferInstance
  have hh:=congrFun h j
  rcases hu j with h|h <;> simp [oddFlip,h] at hh

theorem diff_even (u v:J→Fin 4) : parityMask (diffWord u v)=0 := by
  funext j; by_cases h:u j=v j <;> simp [parityMask,diffWord,h] <;> decide

theorem odd_relation_diff (s:J→M4 d k) (u v:J→Fin 4) (hu:allOdd u) (hv:allOdd v) :
    relationValue s u + relationValue s (diffWord u v)=relationValue s v := by
  unfold relationValue
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have he:=mixed_exp4 (s j)
  rcases hu j with hh|hh <;> rcases hv j with hv|hv
  · have hd:diffWord u v j=0 := by simp [diffWord,hh,hv]
    rw [hh,hv,hd]; change (1:ℕ) • s j + (0:ℕ) • s j=(1:ℕ) • s j
    simp
  · have hd:diffWord u v j=2 := by simp [diffWord,hh,hv]
    rw [hh,hv,hd]; change (1:ℕ) • s j + (2:ℕ) • s j=(3:ℕ) • s j
    rw [← add_nsmul]
  · have hd:diffWord u v j=2 := by simp [diffWord,hh,hv]
    rw [hh,hv,hd]; change (3:ℕ) • s j + (2:ℕ) • s j=(1:ℕ) • s j
    rw [← add_nsmul]
    have h4:(4:ℕ) • s j=0 := by
      change (2+2:ℕ) • s j=0
      rw [add_nsmul,two_nsmul]; exact he
    rw [show (3:ℕ)+2=4+1 by decide,add_nsmul,h4,zero_add]
  · have hd:diffWord u v j=0 := by simp [diffWord,hh,hv]
    rw [hh,hv,hd]; change (3:ℕ) • s j + (0:ℕ) • s j=(3:ℕ) • s j
    simp

theorem flip_diff (u:J→Fin 4) (hu:allOdd u) : diffWord u (oddFlip u)=fun _=>2 := by
  funext j; rcases hu j with hj|hj <;> simp [diffWord,oddFlip,hj]

theorem oddFlip_relation (s:J→M4 d k) (h:circuitParity s) (u:J→Fin 4)
    (hu:allOdd u) (hz:relationValue s u=0) : relationValue s (oddFlip u)=0 := by
  have hh:=odd_relation_diff s u (oddFlip u) hu (oddFlip_odd u hu)
  rw [hz,flip_diff u hu,circuit_double_word s h,add_zero] at hh
  exact hh.symm

theorem circuit_odd_pair (s:J→M4 d k) (h:circuitParity s) (u v:J→Fin 4)
    (hu:allOdd u) (hv:allOdd v) (hzu:relationValue s u=0) (hzv:relationValue s v=0) :
    v=u ∨ v=oddFlip u := by
  have hd:=odd_relation_diff s u v hu hv
  rw [hzu,hzv,zero_add] at hd
  rcases circuit_even_relation s h (diffWord u v) hd (diff_even u v) with h0|h2
  · left; funext j
    have hh:=congrFun h0 j
    by_contra hn
    simp [diffWord,Ne.symm hn] at hh
  · right; funext j
    have hh:=congrFun h2 j
    rcases hu j with h1|h1 <;> rcases hv j with h3|h3 <;> simp [diffWord,oddFlip,h1,h3] at hh ⊢

theorem odd_coeff (u:J→Fin 4) (hu:allOdd u) (t:ℝ) :
    relationCoeff t u=(-Complex.I*(Real.cos (2*t):ℂ)*(Real.sin (2*t):ℂ))^(Fintype.card J) := by
  unfold relationCoeff
  have hh (j:J) : cutCoeff t (u j)=-Complex.I*(Real.cos (2*t):ℂ)*(Real.sin (2*t):ℂ) := by
    rcases hu j with h|h <;> simp [cutCoeff,h]
  simp_rw [hh,Finset.prod_const,Finset.card_univ]

theorem zero_coeff (t:ℝ) :
    relationCoeff t (0:J→Fin 4)=((Real.cos (2*t):ℂ)^2)^(Fintype.card J) := by
  simp [relationCoeff,cutCoeff]

theorem two_coeff (t:ℝ) :
    relationCoeff t (fun _:J=> (2:Fin 4))=(-((Real.sin (2*t):ℂ)^2))^(Fintype.card J) := by
  simp [relationCoeff,cutCoeff]

theorem nonempty_odd_ne_zero [Nonempty J] (u:J→Fin 4) (hu:allOdd u) : u≠0 := by
  intro h; let j:J:=Classical.choice inferInstance; have hh:=congrFun h j
  rcases hu j with hj|hj <;> simp [hj] at hh

theorem nonempty_odd_ne_two [Nonempty J] (u:J→Fin 4) (hu:allOdd u) : u≠fun _=>2 := by
  intro h; let j:J:=Classical.choice inferInstance; have hh:=congrFun h j
  rcases hu j with hj|hj <;> simp [hj] at hh

theorem nonempty_zero_ne_two [Nonempty J] : (0:J→Fin 4)≠fun _=>2 := by
  intro h; let j:J:=Classical.choice inferInstance; have hh:=congrFun h j
  change (0:Fin 4)=2 at hh
  exact (by decide : (0:Fin 4)≠2) hh

def hasOddRelation (s:J→M4 d k) : Prop := ∃ u:J→Fin 4,allOdd u ∧ relationValue s u=0

theorem circuit_filtered [Nonempty J] (s:J→M4 d k) (h:circuitParity s) (t:ℝ) :
    (∑ u:J→Fin 4, if relationValue s u=0 then relationCoeff t u else 0) =
    ((Real.cos (2*t):ℂ)^2)^(Fintype.card J)+(-((Real.sin (2*t):ℂ)^2))^(Fintype.card J)+
      if hasOddRelation s then 2*(-Complex.I*(Real.cos (2*t):ℂ)*(Real.sin (2*t):ℂ))^(Fintype.card J)
      else 0 := by
  classical
  rw [← Finset.sum_filter]
  by_cases ho:hasOddRelation s
  · obtain ⟨u,hu,huz⟩:=ho
    have hset : (Finset.univ.filter (fun v:J→Fin 4=>relationValue s v=0)) =
        {0,(fun _=>2),u,oddFlip u} := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hz
        rcases circuit_relation_shape s h v hz with h0|h2|hv
        · exact Or.inl h0
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (circuit_odd_pair s h u v hu hv huz hz))
      · rintro (rfl|rfl|rfl|rfl)
        · exact relation_zero_word _
        · exact circuit_double_word s h
        · exact huz
        · exact oddFlip_relation s h u hu huz
    rw [hset]
    have hHo : hasOddRelation s := ⟨u,hu,huz⟩
    have hzt := nonempty_zero_ne_two (J:=J)
    have huz' := nonempty_odd_ne_zero u hu
    have hut := nonempty_odd_ne_two u hu
    have hfz := nonempty_odd_ne_zero (oddFlip u) (oddFlip_odd u hu)
    have hft := nonempty_odd_ne_two (oddFlip u) (oddFlip_odd u hu)
    have hfu := oddFlip_ne u hu
    simp [Finset.sum_insert,hzt,huz'.symm,hut.symm,hfz.symm,hft.symm,hfu.symm,
      zero_coeff,two_coeff,odd_coeff u hu,odd_coeff (oddFlip u) (oddFlip_odd u hu),hHo]
    ring
  · have hset : (Finset.univ.filter (fun v:J→Fin 4=>relationValue s v=0)) =
        {0,(fun _=>2)} := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hz
        rcases circuit_relation_shape s h v hz with h0|h2|hv
        · exact Or.inl h0
        · exact Or.inr h2
        · exact (ho ⟨v,hv,hz⟩).elim
      · rintro (rfl|rfl)
        · exact relation_zero_word _
        · exact circuit_double_word s h
    rw [hset]
    simp [Finset.sum_insert,nonempty_zero_ne_two (J:=J),zero_coeff,two_coeff,ho]

#print axioms odd_relation_diff
#print axioms oddFlip_relation
#print axioms circuit_odd_pair
#print axioms odd_coeff
#print axioms circuit_filtered
end ThinQuotient
