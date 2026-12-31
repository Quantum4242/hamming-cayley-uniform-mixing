import IndependentWalshDyadic

/-! Sharp fastest-clock obstruction, via the complete fiber Parseval identity.
Working with all characters duplicates quotient characters, so the two
constant characters are subtracted explicitly. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh
variable {d k:ℕ}

def axisFiber (P:Finset (M4 d k)) (i:Fin d) : Finset (M4 d k) :=
  P.filter fun s=>low s.1=ebit i

abbrev BLabels (d k:ℕ) := V 2 d×V 2 k

def fullWalsh (P:Finset (M4 d k)) (i:Fin d) (z:BLabels d k):ℤ :=
  basisOffsetWalsh P i (eraseBit i z.1) z.2

theorem fullWalsh_fourier (P:Finset (M4 d k)) (i:Fin d) (z:BLabels d k):
    (fullWalsh P i z:ℂ)=∑ s∈axisFiber P i,offsetChar z (offset i s) := by
  unfold fullWalsh basisOffsetWalsh axisFiber
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact offset_sign i z.1 z.2 s (Finset.mem_filter.mp hs).2

theorem label_card : Fintype.card (BLabels d k) = 2^(d+k) := by
  simp [Fintype.card_prod,Fintype.card_fun,ZMod.card,pow_add]

theorem fullWalsh_parseval (P:Finset (M4 d k))
    (hp:Disjoint P (P.image Neg.neg)) (i:Fin d):
    (∑ z:BLabels d k,fullWalsh P i z^2)= (2:ℤ)^(d+k)*(axisFiber P i).card := by
  apply Int.cast_injective (α:=ℂ)
  push_cast
  simp_rw [fullWalsh_fourier,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (a:M4 d k) (ha:a∈axisFiber P i):
      (∑ z:BLabels d k, ∑ b∈axisFiber P i,offsetChar z (offset i a)*offsetChar z (offset i b))=
        (2:ℂ)^d*(2:ℂ)^k := by
    rw [Finset.sum_comm]
    simp_rw [offset_orthogonality]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hne
      rw [if_neg (fun he=>hne ((offset_injective_on P hp i) ha hb he).symm)]
    · exact fun h=>False.elim (h ha)
  rw [Finset.sum_congr rfl h]
  simp [pow_add,mul_comm]

theorem fullWalsh_at_zero (P:Finset (M4 d k)) (i:Fin d) :
    fullWalsh P i 0=(axisFiber P i).card := by
  apply Int.cast_injective (α:=ℂ)
  push_cast
  simp [fullWalsh_fourier,offsetChar,BentFourier.ch,axisFiber]

theorem fullWalsh_at_ebit (P:Finset (M4 d k)) (i:Fin d) :
    fullWalsh P i (ebit i,0)=(axisFiber P i).card := by
  have hz : eraseBit i (ebit i)=0 := by
    funext j
    by_cases hj:j=i
    · subst j; exact erase_at i _
    · rw [erase_else _ _ _ hj]
      exact Pi.single_eq_of_ne hj 1
  have hz' : eraseBit i (0:V 2 d)=0 := by simp [eraseBit]
  have he : fullWalsh P i (ebit i,0)=fullWalsh P i 0 := by
    unfold fullWalsh; rw [hz]; change basisOffsetWalsh P i 0 0 = basisOffsetWalsh P i (eraseBit i 0) 0
    rw [hz']
  exact he.trans (fullWalsh_at_zero P i)

theorem fiber_size_le (P:Finset (M4 d k)) (hp:Disjoint P (P.image Neg.neg)) (i:Fin d):
    (axisFiber P i).card ≤ 2^(d+k) := by
  rw [←label_card (d:=d) (k:=k),←Fintype.card_coe]
  exact Fintype.card_le_of_injective
    (fun s:axisFiber P i=>offset i s.val)
    (fun s t he=>Subtype.ext ((offset_injective_on P hp i) s.property t.property he))

theorem fullWalsh_sq_lower (P:Finset (M4 d k)) (i:Fin d) (r:ℕ)
    (hcompat:axisCompatible P) (hg:axisGcd P=(2:ℤ)^r) (z:BLabels d k):
    (2:ℤ)^(2*r)≤fullWalsh P i z^2 := by
  obtain ⟨v,hv,hq⟩:=hcompat i (eraseBit i z.1) z.2 (erase_at i _)
  rw [hg] at hq
  unfold fullWalsh
  rw [hq,mul_pow,←pow_mul,Nat.mul_comm r 2]
  have hn : v≠0 := fun h=>by norm_num [h] at hv
  have hv2 : 1≤v^2 := by
    rcases lt_or_gt_of_ne hn with h|h
    · have h':v≤ -1:=by omega
      nlinarith
    · have h':1≤v:=by omega
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hv2 (show 0≤(2:ℤ)^(2*r) by positivity)]

theorem sharp_obstruction_axis (P:Finset (M4 d k))
    (hp:Disjoint P (P.image Neg.neg)) (i:Fin d) (r:ℕ)
    (hr:0<r) (hcompat:axisCompatible P) (hg:axisGcd P=(2:ℤ)^r):
    2*r+3≤d+k := by
  let N:ℤ := (2:ℤ)^(d+k)
  let c:ℤ := (axisFiber P i).card
  let g2:ℤ := (2:ℤ)^(2*r)
  have hparse : ∑ z:BLabels d k,fullWalsh P i z^2=N*c:=fullWalsh_parseval P hp i
  have hN : 0<N := by unfold N; positivity
  have hg2 : 4≤g2 := by
    unfold g2
    calc
      (4:ℤ)=(2:ℤ)^2 := by norm_num
      _≤_ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hbound (z:BLabels d k) : g2≤fullWalsh P i z^2 := fullWalsh_sq_lower P i r hcompat hg z
  have hsum : N*g2≤N*c := by
    calc
      N*g2 = ∑ z:BLabels d k,g2 := by simp [N,pow_add,nsmul_eq_mul]
      _≤_ := by rw [←hparse]; exact Finset.sum_le_sum (fun z _=>hbound z)
  have hgc:g2≤c:=le_of_mul_le_mul_left hsum hN
  have hcN:c≤N:=by unfold c N; exact_mod_cast fiber_size_le P hp i
  have hN4 : 4≤N:=hg2.trans (hgc.trans hcN)
  let e:BLabels d k:=(ebit i,0)
  have he : e≠0 := by
    intro h
    exact ebit_nonzero i (congrArg Prod.fst h)
  let T:Finset (BLabels d k):=(Finset.univ.erase 0).erase e
  have hmem : e∈(Finset.univ:Finset (BLabels d k)).erase 0 := by simp [he]
  have hcT : (T.card:ℤ)=N-2 := by
    have h0 : (0:BLabels d k)∈Finset.univ:=Finset.mem_univ _
    have hN' : (Fintype.card (BLabels d k):ℤ)=N := by simp [N,pow_add]
    have hh : T.card+2=Fintype.card (BLabels d k) := by
      unfold T
      rw [Finset.card_erase_of_mem hmem,Finset.card_erase_of_mem h0,Finset.card_univ]
      have hpos: 2≤Fintype.card (BLabels d k) := by rw [←hN'] at hN4; exact_mod_cast (show (2:ℤ)≤(Fintype.card (BLabels d k):ℤ) by omega)
      omega
    omega
  have hsT : (∑ z∈T,fullWalsh P i z^2)=N*c-2*c^2 := by
    have heq1:=Finset.sum_erase_add (s:=(Finset.univ:Finset (BLabels d k)).erase 0)
      (fun z=>fullWalsh P i z^2) hmem
    have heq0:=Finset.sum_erase_add (s:=(Finset.univ:Finset (BLabels d k)))
      (fun z=>fullWalsh P i z^2) (Finset.mem_univ 0)
    change (∑ z∈T,fullWalsh P i z^2)+fullWalsh P i e^2=_ at heq1
    rw [show fullWalsh P i e=c from fullWalsh_at_ebit P i] at heq1
    rw [fullWalsh_at_zero P i,hparse] at heq0
    change (∑ z∈Finset.univ.erase 0,fullWalsh P i z^2)+c^2=N*c at heq0
    linarith
  have hineq : (N-2)*g2≤N*c-2*c^2 := by
    calc
      _ = ∑ z∈T,g2 := by rw [Finset.sum_const,nsmul_eq_mul,hcT]
      _ ≤ _ := by rw [←hsT]; exact Finset.sum_le_sum (fun z _=>hbound z)
  have hsquare : 8*(N*c-2*c^2)≤N^2 := by nlinarith [sq_nonneg (N-4*c)]
  by_contra hn
  have hNle : N≤4*g2 := by
    unfold N g2
    rw [show (4:ℤ)=(2:ℤ)^2 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hNN : N^2≤4*g2*N := by nlinarith [mul_le_mul_of_nonneg_right hNle hN.le]
  have hmul : 8*((N-2)*g2)≤N^2 := by linarith
  have hNg : (N-4)*g2≤0 := by nlinarith
  have hNle4 : N≤4 := by
    have hpos:0<g2:=by omega
    by_contra h
    have hh:0<(N-4)*g2:=mul_pos (by omega) hpos
    linarith
  have hN4' : N=4 := le_antisymm hNle4 hN4
  rw [hN4'] at hmul
  nlinarith

#print axioms fullWalsh_fourier
#print axioms label_card
#print axioms fullWalsh_parseval
#print axioms fullWalsh_at_zero
#print axioms fullWalsh_at_ebit
#print axioms fiber_size_le
#print axioms fullWalsh_sq_lower
#print axioms sharp_obstruction_axis
end NaturalClock.IndependentWalsh
