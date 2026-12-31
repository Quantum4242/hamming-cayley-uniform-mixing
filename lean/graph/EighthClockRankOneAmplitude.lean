import EighthClockInvolutionPhase

/-! The rank-one row coefficient has an exact two-term Gauss value, not
merely a norm. A translation by the unique nonzero image coset avoids
any choice of quadratic-form canonical coordinates. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge SwitchCorrelation
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d:ℕ}
set_option maxHeartbeats 800000

theorem polar_symm (n:Bit d→ℤ) (x y:Bit d):polar n x y=polar n y x := by
  unfold polar gramMap
  rw [walshBinary_cast,walshBinary_cast,walsh_dot_sum,walsh_dot_sum]
  congr 2
  simp_rw [walsh_dot_smul]
  apply Finset.sum_congr rfl
  intro p _;ring

theorem rankOne_image (n:Bit d→ℤ) (hr:rowRankSize n=2):
    ∃ u:Bit d, gramMap n u≠0 ∧ ∀ h:Bit d,gramMap n h=0 ∨ gramMap n h=gramMap n u := by
  obtain ⟨w,hw,hu⟩:∃! w:(gramHom n).range,w≠0 :=
    (Nat.card_eq_two_iff' (0:(gramHom n).range)).mp hr
  obtain ⟨u,he⟩:=w.property
  refine ⟨u,?_,?_⟩
  · intro hz
    apply hw
    exact Subtype.ext (by simpa [gramHom,hz] using he.symm)
  · intro h
    by_cases hh:gramMap n h=0
    · exact Or.inl hh
    · right
      let z : (gramHom n).range := ⟨gramMap n h,⟨h,rfl⟩⟩
      have hz:z≠0 := by intro hh';apply hh;exact congrArg Subtype.val hh'
      have hzu:=hu z hz
      have hv:=congrArg Subtype.val hzu
      exact hv.trans he.symm

theorem modulated_zero (n:Bit d→ℤ) (v:Bit d):modulatedRow n v 0=1 := by
  unfold modulatedRow quadraticRow qExp dot
  simp [bitInt,ch]

theorem polar_from_kernel (n:Bit d→ℤ) (x y:Bit d) (h:gramMap n x=0):
    polar n x y=1 := by rw [polar,h];simp [ch]

theorem rankOne_polar_self (n:Bit d→ℤ) (u:Bit d) (hu:gramMap n u≠0)
    (hr:∀ h:Bit d,gramMap n h=0 ∨ gramMap n h=gramMap n u):
    polar n u u= -1 := by
  rcases walsh_binary_pm (gramMap n u) u with hh|hh
  · exfalso
    have h : ∀ y:Bit d,polar n u y=1 := by
      intro y
      rcases hr y with h1|h2
      · rw [polar_symm];exact polar_from_kernel n y u h1
      · rw [polar_symm];unfold polar;rw [h2];exact hh
    apply hu
    have hn:(u:Bit d)∈radical (polar n) (polar_zero n) (polar_add n):=(mem_radical _ _ _ _).mpr h
    rw [polar_radical_eq_kernel,AddMonoidHom.mem_ker] at hn
    exact hn
  · exact hh

theorem rankOne_high_value (n:Bit d→ℤ) (v:Bit d) (hr:rowRankSize n=2)
    (hcompat:∀ x:radical (polar n) (polar_zero n) (polar_add n),modulatedRow n v x=1) :
    ∃ c:ℂ,(c=Complex.I ∨ c= -Complex.I) ∧
      (∑ h:Bit d,modulatedRow n v h)=(Fintype.card (Bit d):ℂ)*(1+c)/2 := by
  obtain ⟨u,hu,him⟩:=rankOne_image n hr
  let c:=modulatedRow n v u
  have hc : c^2= -1 := by
    have h:=modulated_polar n v u u
    rw [bit_add_self,modulated_zero,rankOne_polar_self n u hu him,←pow_two] at h
    dsimp [c]
    linear_combination h
  have hc' : c=Complex.I ∨ c= -Complex.I := by
    have hh:(c-Complex.I)*(c+Complex.I)=0:=by linear_combination hc-Complex.I_sq
    rcases mul_eq_zero.mp hh with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hker (x:Bit d) (hx:gramMap n x=0):modulatedRow n v x=1 := by
    apply hcompat ⟨x,?_⟩
    rw [polar_radical_eq_kernel,AddMonoidHom.mem_ker];exact hx
  have hh (h:Bit d):modulatedRow n v h+modulatedRow n v (h+u)=1+c := by
    rcases him h with h0|h1
    · rw [hker h h0,modulated_polar n v h u,hker h h0,polar_from_kernel n h u h0]
      simp [c]
    · have hz:gramMap n (h+u)=0 := by rw [gramMap_add,h1,bit_add_self]
      have he:modulatedRow n v h=c := by
        rw [show h=(h+u)+u by rw [add_assoc,bit_add_self,add_zero],
          modulated_polar n v (h+u) u,hker _ hz,polar_from_kernel _ _ _ hz]
        simp [c]
      rw [he,hker _ hz,add_comm]
  have he:=Fintype.sum_equiv (Equiv.addRight u)
      (fun h:Bit d=>modulatedRow n v (h+u)) (fun h:Bit d=>modulatedRow n v h) (fun h=>rfl)
  have hs : (∑ h:Bit d,modulatedRow n v h)+(∑ h:Bit d,modulatedRow n v h)=
      (Fintype.card (Bit d):ℂ)*(1+c) := by
    nth_rw 2 [←he]
    rw [←Finset.sum_add_distrib]
    simp_rw [hh,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  exact ⟨c,hc',by linear_combination hs/2⟩

theorem rankOne_actual_amplitude (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S)
    (a v:Bit d) (hr:rowRankSize (walshCoeff S a)=2)
    (hn:walshHigh (physicalPhase ch S (Real.pi/8)) a v≠0):
    ∃ c:ℂ,(c=Complex.I ∨ c= -Complex.I) ∧
      walshHigh (physicalPhase ch S (Real.pi/8)) a v=
      physicalPhase ch S (Real.pi/8) (walshJoin a 0)*(1+c)/2 := by
  let n:=walshCoeff S a
  have hcompat:∀ x:radical (polar n) (polar_zero n) (polar_add n),modulatedRow n v x=1 := by
    by_contra h
    have hh:=actual_high_row_norm S hs a v
    rw [if_neg h] at hh
    exact hn (squared_zero _ hh)
  obtain ⟨c,hc,hv⟩:=rankOne_high_value n v hr hcompat
  refine ⟨c,hc,?_⟩
  unfold walshHigh
  have hp : (∑ h:Bit d,physicalPhase ch S (Real.pi/8) (walshJoin a h)*ch h v)=
    physicalPhase ch S (Real.pi/8) (walshJoin a 0)*(∑ h:Bit d,modulatedRow n v h) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [phase_q_model S hs,modulatedRow]
    dsimp [n];ring
  rw [hp,hv]
  have hcard : (Fintype.card (Bit d):ℂ)=(2:ℂ)^d := by simp [Fintype.card_fun,ZMod.card]
  rw [hcard]
  have hn':(2:ℂ)^d≠0:=pow_ne_zero _ (by norm_num)
  field_simp

#print axioms rankOne_image
#print axioms rankOne_polar_self
#print axioms rankOne_high_value
#print axioms rankOne_actual_amplitude
end EighthClock
