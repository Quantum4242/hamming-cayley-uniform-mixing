import InvolutionMomentHighBias

/-! Full ordinary zero-free moment realization for all dimensions d≥5.
The proof uses a quadratic bias bound, not an enumeration of subsets. -/
noncomputable section
open Finset BentFourier
open scoped BigOperators
namespace NaturalClock.Moment

def atom (x : Word 5) : Word 5 → ZMod 2 := fun r=>if r=x then 1 else 0

theorem secondFun_atom (x : Word 5) (i j : Fin 5) :
    secondFun (atom x) i j=x i*x j := by
  classical
  unfold secondFun atom
  simp [mul_ite,Finset.sum_ite_eq']

theorem secondFun_scale (t : ZMod 2) (f : Word 5 → ZMod 2) (i j : Fin 5) :
    secondFun (fun x=>t*f x) i j=t*secondFun f i j := by
  unfold secondFun
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _=>by ring)

theorem secondFun_sum {ι : Type*} (s : Finset ι) (f : ι → Word 5 → ZMod 2)
    (i j : Fin 5) :
    secondFun (∑ k ∈ s,f k) i j=∑ k ∈ s,secondFun (f k) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [secondFun]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk,Finset.sum_insert hk,secondFun_add,ih]

def atomPair (i j : Fin 5) : Word 5 → ZMod 2 :=
  atom (delta i+delta j)+atom (delta i)+atom (delta j)

theorem secondFun_atomPair (i j a b : Fin 5) :
    secondFun (atomPair i j) a b =
      delta i a*delta j b+delta j a*delta i b := by
  unfold atomPair
  simp_rw [secondFun_add,secondFun_atom,Pi.add_apply]
  have h : ∀ x : ZMod 2,x+x=0 := by
    intro x; fin_cases x <;> decide
  calc
    _ = delta i a*delta j b+delta j a*delta i b+
          (delta i a*delta i b+delta i a*delta i b)+
          (delta j a*delta j b+delta j a*delta j b) := by ring
    _ = _ := by simp [h]

def synth (M : Fin 5 → Word 5) : Word 5 → ZMod 2 :=
  (∑ i : Fin 5,fun x=>M i i * atom (delta i) x)+
  (∑ i : Fin 5, ∑ j ∈ univ.filter (fun j : Fin 5 => i<j),fun x=>M i j*atomPair i j x)

theorem synth_gram (M : Fin 5 → Word 5) (hs : ∀ i j, M i j=M j i) (a b : Fin 5) :
    secondFun (synth M) a b=M a b := by
  classical
  unfold synth
  simp_rw [secondFun_add,secondFun_sum,secondFun_scale,secondFun_atom,secondFun_atomPair]
  -- A fixed 5-by-5 matrix identity, not a search through target matrices.
  simp_rw [Finset.sum_filter]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_succ,delta] <;> first | rfl | exact hs _ _ | ring

/-- Every binary symmetric Gram with at least two different nonzero
columns admits arbitrary compatible mod-four first moments. -/
theorem highRank_five (M : Fin 5 → Word 5) (hs : ∀ i j,M i j=M j i)
    (L : Fin 5 → ZMod 4) (hL : ∀ i,lowScalar (L i)=M i i)
    (i j : Fin 5) (hi : M i≠0) (hj : M j≠0) (hij : M i≠M j) :
    ∃ I : Finset (Word 5),0∉I ∧ (∀ k,first I k=L k) ∧
      ∀ a b,second I a b=M a b := by
  let f := synth M
  have hf : ∀ a b,secondFun f a b=M a b := synth_gram M hs
  have hc (i : Fin 5) : gramCol f i=M i := by
    funext j; rw [show gramCol f i j=secondFun f j i from rfl,hf,hs]
  have hsurj := highCorrection_surj f i j (by rw [hc]; exact hi)
    (by rw [hc]; exact hj) (by rw [hc,hc]; exact hij)
  let w : Word 5 := fun k=>halfScalar (L k-firstFun f k)
  have hw (k : Fin 5) : doubleScalar (w k)=L k-firstFun f k := by
    apply double_half_scalar
    rw [map_sub,hL,firstFun_low,hf,sub_self]
  obtain ⟨c,hc'⟩ := hsurj w
  let I := support0 (f+evalQ c)
  refine ⟨I,support0_zero_free _,?_,?_⟩
  · intro k
    have hev : lowScalar (corr4 f (evalQ c) k)=0 :=
      corr4_even f (evalQ c) k (evalQ_gram_zero c k k)
    have he := double_half_scalar (corr4 f (evalQ c) k) hev
    have hck := congrFun hc' k
    change corr2 f (evalQ c) k = w k at hck
    change doubleScalar (corr2 f (evalQ c) k) = corr4 f (evalQ c) k at he
    rw [hck,hw] at he
    unfold corr4 at he
    have hf' : firstFun (f+evalQ c) k=L k := by linear_combination -he
    exact (first_support0 (f+evalQ c) k).trans hf'
  · intro a b
    have hgram : secondFun (f+evalQ c) a b = M a b := by
      rw [secondFun_add,evalQ_gram_zero,add_zero,hf]
    exact (second_support0 (f+evalQ c) a b).trans hgram

/-- Low-rank split without matrix rank computations: a symmetric binary
matrix whose nonzero columns are all equal is either zero or uu^T. -/
theorem lowGram_split (M : Fin 5 → Word 5) (hs : ∀ i j,M i j=M j i)
    (h : ¬∃ i j : Fin 5, M i≠0 ∧ M j≠0 ∧ M i≠M j) :
    (∀ i j,M i j=0) ∨ ∃ u : Word 5,u≠0 ∧ ∀ i j,M i j=u i*u j := by
  classical
  by_cases h0 : ∀ i,M i=0
  · left; intro i j; rw [h0]; rfl
  · push Not at h0
    obtain ⟨p,hp⟩ := h0
    let u := M p
    have hc (i : Fin 5) : M i=0 ∨ M i=u := by
      by_cases hi : M i=0
      · exact Or.inl hi
      · right
        by_contra hn
        exact h ⟨i,p,hi,hp,hn⟩
    obtain ⟨q,hq⟩ := exists_one hp
    have huq : u q=1 := hq
    have hMq : M q p=1 := (hs q p).trans huq
    have hqU : M q=u := by
      rcases hc q with he|he
      · rw [he] at hMq; exact False.elim (zero_ne_one hMq)
      · exact he
    have hup : u p=1 := by rw [← hqU]; exact hMq
    refine Or.inr ⟨u,hp,?_⟩
    intro i j
    have huI : u i=M i p := hs p i
    rcases hc i with he|he
    · have hUi : u i=0 := by rw [huI,he];rfl
      rw [he,hUi,zero_mul]
      rfl
    · have hUi : u i=1 := by rw [huI,he,hup]
      rw [he,hUi,one_mul]

/-- Full five-dimensional ordinary subset moment image. -/
theorem allMoments_five : AllMoments 5 := by
  intro L B
  let M : Fin 5 → Word 5 := fun i j=>
    if i=j then lowScalar (L i) else if i<j then B i j else B j i
  have hM (i j : Fin 5) : M i j=M j i := by
    by_cases h : i=j
    · subst j; rfl
    · rcases lt_or_gt_of_ne h with hlt|hlt
      · simp [M,h,Ne.symm h,hlt,not_lt_of_ge hlt.le]
      · simp [M,h,Ne.symm h,hlt,not_lt_of_ge hlt.le]
  have hL (i : Fin 5) : lowScalar (L i)=M i i := by simp [M]
  have hend :
      ∃ I : Finset (Word 5),0∉I ∧ (∀ i,first I i=L i) ∧ ∀ i j,second I i j=M i j := by
    by_cases h : ∃ i j : Fin 5, M i≠0 ∧ M j≠0 ∧ M i≠M j
    · obtain ⟨i,j,hi,hj,hij⟩ := h
      exact highRank_five M hM L hL i j hi hj hij
    · rcases lowGram_split M hM h with hz|⟨u,hu,he⟩
      · let w : Word 5 := fun i=>halfScalar (L i)
        have hh (i : Fin 5) : doubleScalar (w i)=L i := by
          apply double_half_scalar
          rw [hL,hz]
        obtain ⟨I,hI,hI1,hI2⟩ := rankZero_five w
        refine ⟨I,hI,?_,?_⟩
        · intro i; rw [hI1,hh]
        · intro i j; rw [hI2,hz]
      · let w : Word 5 := fun i=>halfScalar (L i-bitLift (u i))
        have hh (i : Fin 5) : doubleScalar (w i)=L i-bitLift (u i) := by
          apply double_half_scalar
          rw [map_sub,hL,low_bitLift,he]
          have h' : u i*u i=u i := by
            generalize u i=z
            fin_cases z
            · change (0:ZMod 2)*0=0; decide
            · change (1:ZMod 2)*1=1; decide
          rw [h',sub_self]
        obtain ⟨I,hI,hI1,hI2⟩ := rankOne_five u w hu
        refine ⟨I,hI,?_,?_⟩
        · intro i; rw [hI1,hh]; ring
        · intro i j; rw [hI2,he]
  obtain ⟨I,hI,hIl,hIb⟩ := hend
  refine ⟨I,hI,hIl,?_⟩
  intro i j hij
  rw [hIb]
  simp [M,hij.ne,hij]

theorem allMoments_ge_five {d : ℕ} (hd : 5≤d) : AllMoments d :=
  allMoments_from_five allMoments_five hd

theorem inverse_design_ge_five {d : ℕ} (hd : 5≤d) {K : Type*}
    (a b : K → Word d) (j : K → ZMod 4) :
    (∃ I : Finset (Word d), 0 ∉ I ∧
      ∀ v, j v - (phaseMoment I (b v) - phaseMoment I (a v)) = 2) ↔
    (∃ (L : Fin d → ZMod 4) (B : Fin d → Fin d → ZMod 2),
      ∀ v, j v - phaseLinear L B (a v) (b v) = 2) :=
  inverse_design_iff (allMoments_ge_five hd) a b j

#print axioms synth_gram
#print axioms highRank_five
#print axioms lowGram_split
#print axioms allMoments_five
#print axioms allMoments_ge_five
#print axioms inverse_design_ge_five
end NaturalClock.Moment
