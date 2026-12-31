import IndependentWalshEndpoint

/-! Walsh inversion on the actual occupied offset fibers forces the joint gcd
to be a power of two. We sum over all low labels with coordinate i erased;
this duplicates each quotient character, which does not affect dyadic divisibility. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge AddChar
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh
variable {d k:ℕ}

def eraseBit (i:Fin d) (a:V 2 d):V 2 d := Function.update a i 0
def offset (i:Fin d) (s:M4 d k):V 2 d×V 2 k := (eraseBit i (high s.1),s.2)

theorem erase_at (i:Fin d) (a:V 2 d):eraseBit i a i=0 := by simp [eraseBit]
theorem erase_else (i j:Fin d) (a:V 2 d) (h:j≠i):eraseBit i a j=a j := by
  simp [eraseBit,Function.update_of_ne h]

theorem ch_erase (i:Fin d) (a h:V 2 d):ch (eraseBit i a) h=ch a (eraseBit i h) := by
  unfold ch
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj:j=i
  · subst j; simp [erase_at]
  · rw [erase_else _ _ _ hj,erase_else _ _ _ hj]

theorem lift_axis_char (i:Fin d) (a:V 2 d) (ha:a i=0):
    ch (lift a) (lift (ebit i))=1 := by
  unfold ch
  apply Finset.prod_eq_one
  intro j _
  by_cases hj:j=i
  · subst j; change chi (liftBit (a i)*liftBit ((ebit i) i))=1
    simp [ha,liftBit]
  · have h : ebit i j=0:=Pi.single_eq_of_ne hj 1
    change chi (liftBit (a j)*liftBit ((ebit i) j))=1
    simp [h,liftBit]

def offsetChar (z x:V 2 d×V 2 k):ℂ := ch z.1 x.1*ch z.2 x.2

theorem offsetChar_real_sign (z x:V 2 d×V 2 k):
    offsetChar z x=(bsign (dot z.1 x.1+dot z.2 x.2):ℂ) := by
  unfold offsetChar ch dot
  rw [bsign_char,char_mul_sum,char_mul_sum]
  exact (map_add_eq_mul (ZMod.stdAddChar (N:=2)) _ _).symm

theorem offset_pairing (i:Fin d) (a:V 2 d) (b:V 2 k) (s:M4 d k)
    (hs:low s.1=ebit i):
    mixedB (charLabel (eraseBit i a) 0 b) s=offsetChar (a,b) (offset i s) := by
  unfold charLabel mixedB
  simp only [Prod.fst,Prod.snd,map_zero,add_zero]
  have he:lift (ebit i)+double (high s.1)=s.1 := by
    rw [←hs]
    exact bitsEquiv.right_inv s.1
  rw [←he,ch_add_right,lift_axis_char _ _ (erase_at i a),one_mul,
    ch_symm (lift (eraseBit i a)),ch_double,low_lift,
    ch_symm (high s.1),ch_erase]
  rfl

theorem offset_square (z x:V 2 d×V 2 k):offsetChar z x^2=1 := by
  rw [offsetChar_real_sign]
  unfold bsign
  split <;> norm_num

theorem offset_sign (i:Fin d) (a:V 2 d) (b:V 2 k) (s:M4 d k)
    (hs:low s.1=ebit i):
    (signedChar (mixedB (charLabel (eraseBit i a) 0 b) s):ℂ)=offsetChar (a,b) (offset i s) := by
  rw [offset_pairing i a b s hs,signedChar_of_square_one _ (offset_square _ _)]

theorem offset_add (z x y:V 2 d×V 2 k):offsetChar z x*offsetChar z y=offsetChar z (x+y) := by
  simp only [offsetChar,Prod.fst_add,Prod.snd_add,ch_add_right]
  ring

theorem offset_ne_sum (x y:V 2 d×V 2 k):x+y=0 ↔ x=y := by
  have hself (z:V 2 d×V 2 k):z+z=0 := by
    apply Prod.ext <;> funext j
    · change z.1 j+z.1 j=0; generalize z.1 j=v; fin_cases v <;> rfl
    · change z.2 j+z.2 j=0; generalize z.2 j=v; fin_cases v <;> rfl
  constructor
  · intro h; exact add_right_cancel (h.trans (hself y).symm)
  · rintro rfl; exact hself x

theorem offset_sum (x:V 2 d×V 2 k):
    ∑ z:V 2 d×V 2 k,offsetChar z x=if x=0 then ((2:ℂ)^d*(2:ℂ)^k) else 0 := by
  rw [Fintype.sum_prod_type]
  unfold offsetChar
  simp_rw [←Finset.mul_sum,ch_symm _ x.2,vector_sum,←Finset.sum_mul,ch_symm _ x.1,vector_sum]
  rcases x with ⟨u,v⟩
  by_cases hu:u=0 <;> by_cases hv:v=0 <;> simp [hu,hv,Prod.ext_iff]

theorem offset_orthogonality (x y:V 2 d×V 2 k):
    ∑ z:V 2 d×V 2 k,offsetChar z x*offsetChar z y=
      if x=y then ((2:ℂ)^d*(2:ℂ)^k) else 0 := by
  simp_rw [offset_add,offset_sum,offset_ne_sum]

theorem same_offset_pair (i:Fin d) (s t:M4 d k)
    (hs:low s.1=ebit i) (ht:low t.1=ebit i) (he:offset i s=offset i t):
    s=t ∨ s= -t := by
  have hhigh : ∀ j:Fin d,j≠i→high s.1 j=high t.1 j := by
    intro j hj
    have hh:=congrFun (congrArg Prod.fst he) j
    simpa [offset,erase_else _ _ _ hj] using hh
  have hbin:s.2=t.2:=congrArg (fun x:V 2 d×V 2 k=>x.2) he
  have hlow (j:Fin d):lowScalar (s.1 j)=lowScalar (t.1 j) := by
    exact congrFun (hs.trans ht.symm) j
  have hlow0 (j:Fin d) (hj:j≠i):lowScalar (t.1 j)=0 := by
    have hh:=congrFun ht j
    change lowScalar (t.1 j)=ebit i j at hh
    simpa [ebit,Pi.single_eq_of_ne hj] using hh
  have hcoords (j:Fin d) (hj:j≠i):s.1 j=t.1 j := by
    have heq:=scalar_encode_decode (s.1 j)
    rw [hlow j, show highBit (s.1 j)=highBit (t.1 j) from hhigh j hj,
      scalar_encode_decode] at heq
    exact heq.symm
  by_cases hsame:s.1 i=t.1 i
  · left; apply Prod.ext
    · funext j; by_cases hj:j=i
      · subst j; exact hsame
      · exact hcoords j hj
    · exact hbin
  · right; apply Prod.ext
    · funext j
      change s.1 j= -t.1 j
      by_cases hj:j=i
      · subst j
        have hs1:lowScalar (s.1 i)=1 := by
          have hh:=congrFun hs i; change lowScalar (s.1 i)=ebit i i at hh; simpa [ebit] using hh
        have ht1:lowScalar (t.1 i)=1 := by
          have hh:=congrFun ht i; change lowScalar (t.1 i)=ebit i i at hh; simpa [ebit] using hh
        generalize s.1 i=x at hsame hs1 ⊢
        generalize t.1 i=y at hsame ht1 ⊢
        fin_cases x <;> fin_cases y <;> first
        | rfl
        | exact False.elim (hsame rfl)
        | change (0:ZMod 2)=1 at hs1; exact False.elim (zero_ne_one hs1)
        | change (0:ZMod 2)=1 at ht1; exact False.elim (zero_ne_one ht1)
      · rw [hcoords j hj]
        have hh:=hlow0 j hj
        generalize t.1 j=x at hh ⊢
        fin_cases x <;> first
        | rfl
        | change (1:ZMod 2)=0 at hh; exact False.elim (one_ne_zero hh)
    · rw [hbin]
      funext j
      change t.2 j= -t.2 j
      generalize t.2 j=x
      fin_cases x <;> rfl

theorem offset_injective_on (P:Finset (M4 d k)) (hp:Disjoint P (P.image Neg.neg))
    (i:Fin d): Set.InjOn (offset (d:=d) (k:=k) i) (↑(P.filter fun s=>low s.1=ebit i):Set (M4 d k)) := by
  intro s hs t ht he
  have hs':s∈P ∧ low s.1=ebit i:=Finset.mem_filter.mp hs
  have ht':t∈P ∧ low t.1=ebit i:=Finset.mem_filter.mp ht
  rcases same_offset_pair i s t hs'.2 ht'.2 he with he'|he'
  · exact he'
  · exact False.elim (Finset.disjoint_left.mp hp hs'.1
      (Finset.mem_image.mpr ⟨t,ht'.1,he'.symm⟩))

theorem axis_gcd_dvd_two_power (P:Finset (M4 d k))
    (hp:Disjoint P (P.image Neg.neg)) (i:Fin d)
    (s₀:M4 d k) (hs₀:s₀∈P) (haxis:low s₀.1=ebit i):
    axisGcd P∣(2:ℤ)^(d+k) := by
  let F := P.filter fun s=>low s.1=ebit i
  have hs₀F : s₀∈F := Finset.mem_filter.mpr ⟨hs₀,haxis⟩
  have hterm (z:V 2 d×V 2 k): axisGcd P∣
      basisOffsetWalsh P i (eraseBit i z.1) z.2*bsign (dot z.1 (offset i s₀).1+dot z.2 (offset i s₀).2) := by
    apply dvd_mul_of_dvd_left
    unfold axisGcd
    apply Finset.gcd_dvd (b:=(i,eraseBit i z.1,z.2))
    simp [activeList,erase_at]
  have hdvd := Finset.dvd_sum (fun z (_:z∈(Finset.univ:Finset (V 2 d×V 2 k)))=>hterm z)
  have hSum : (∑ z:V 2 d×V 2 k,
      basisOffsetWalsh P i (eraseBit i z.1) z.2*
        bsign (dot z.1 (offset i s₀).1+dot z.2 (offset i s₀).2)) = (2:ℤ)^(d+k) := by
    apply Int.cast_injective (α:=ℂ)
    push_cast
    simp_rw [←offsetChar_real_sign]
    have he (z:V 2 d×V 2 k): (basisOffsetWalsh P i (eraseBit i z.1) z.2:ℂ)=
        ∑ s∈F,offsetChar z (offset i s) := by
      unfold basisOffsetWalsh F
      rw [Int.cast_sum]
      apply Finset.sum_congr rfl
      intro s hs
      exact offset_sign i z.1 z.2 s (Finset.mem_filter.mp hs).2
    simp_rw [he,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [offset_orthogonality]
    rw [Finset.sum_eq_single s₀]
    · simp [pow_add]
    · intro s hs hne
      rw [if_neg (fun h=>hne (offset_injective_on P hp i hs hs₀F h))]
    · exact fun h=>False.elim (h hs₀F)
  rw [←hSum]
  exact hdvd

theorem axis_gcd_dyadic (P:Finset (M4 d k))
    (hp:Disjoint P (P.image Neg.neg)) (i:Fin d)
    (s₀:M4 d k) (hs₀:s₀∈P) (haxis:low s₀.1=ebit i):
    ∃ r≤d+k,axisGcd P=(2:ℤ)^r :=
  gcd_dyadic (Int.finsetGcd_nonneg) (axis_gcd_dvd_two_power P hp i s₀ hs₀ haxis)

theorem axis_dyadic_clock (P:Finset (M4 d k)) (hp:Disjoint P (P.image Neg.neg))
    (i:Fin d) (s₀:M4 d k) (hs₀:s₀∈P) (haxis:low s₀.1=ebit i) :
    ∃ r≤d+k,axisGcd P=(2:ℤ)^r ∧
      ∀ t:ℝ,allAxisClocks P t ↔
        (∃ j:ℤ,t=(2*(j:ℝ)+1)*Real.pi/(4*(2:ℝ)^r)) ∧ axisCompatible P := by
  obtain ⟨r,hr,hg⟩ := axis_gcd_dyadic P hp i s₀ hs₀ haxis
  refine ⟨r,hr,hg,fun t=>?_⟩
  rw [axis_clocks_gcd P (Nat.zero_lt_of_lt i.isLt),hg]
  rw [Int.cast_pow]
  exact and_congr (clock_dyadic_iff r t) Iff.rfl

#print axioms offset_pairing
#print axioms offset_sign
#print axioms offset_orthogonality
#print axioms same_offset_pair
#print axioms offset_injective_on
#print axioms axis_gcd_dvd_two_power
#print axioms axis_gcd_dyadic
#print axioms axis_dyadic_clock
end NaturalClock.IndependentWalsh
