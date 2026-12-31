import IndependentWalshBent
import IndependentWalshSharpBound

/-! Ordinary coordinate-axis graph construction from embedded hyperbolic
quadratic supports. Includes arbitrary extra unused coordinates. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge AddChar
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh
variable {d n:ℕ}

abbrev AxisEmbed (n:ℕ) (i:Fin d) := Fin n ⊕ Fin n ↪ {j:Fin d // j≠i}

theorem axisEmbed_exists (i:Fin d) (hd:2*n+1≤d):Nonempty (AxisEmbed n i) := by
  apply Function.Embedding.nonempty_of_card_le
  have hc:=Fintype.card_subtype_compl (fun j:Fin d=>j=i)
  simp only [Fintype.card_fin,Fintype.card_subtype_eq] at hc
  rw [Fintype.card_sum,hc]
  simp only [Fintype.card_fin]
  omega

def axisEmbedChoose (i:Fin d) (hd:2*n+1≤d):AxisEmbed n i :=
  Classical.choice (axisEmbed_exists i hd)

def bitPair (x:V 2 n×V 2 n) : Fin n ⊕ Fin n → ZMod 2 :=
  Sum.elim x.1 x.2

def putOffset {i:Fin d} (e:AxisEmbed n i) (x:V 2 n×V 2 n):V 2 d :=
  fun j=>∑ p:Fin n⊕Fin n, if (e p).val=j then bitPair x p else 0

theorem putOffset_at {i:Fin d} (e:AxisEmbed n i) (x:V 2 n×V 2 n) (p:Fin n⊕Fin n):
    putOffset e x (e p).val=bitPair x p := by
  unfold putOffset
  rw [Finset.sum_eq_single p]
  · simp
  · intro q hq hne
    rw [if_neg (fun he=>hne (e.injective (Subtype.ext he)))]
  · simp

theorem putOffset_axis_zero {i:Fin d} (e:AxisEmbed n i) (x:V 2 n×V 2 n):
    putOffset e x i=0 := by
  unfold putOffset
  exact Finset.sum_eq_zero fun p _=>if_neg (e p).property

theorem putOffset_inj {i:Fin d} (e:AxisEmbed n i):Function.Injective (putOffset e) := by
  intro x y h
  apply Prod.ext <;> funext j
  · have he:=congrFun h (e (Sum.inl j)).val
    rw [putOffset_at,putOffset_at] at he
    exact he
  · have he:=congrFun h (e (Sum.inr j)).val
    rw [putOffset_at,putOffset_at] at he
    exact he

def pullLeft {i:Fin d} (e:AxisEmbed n i) (a:V 2 d):V 2 n:= fun p=>a (e (Sum.inl p)).val
def pullRight {i:Fin d} (e:AxisEmbed n i) (a:V 2 d):V 2 n:= fun p=>a (e (Sum.inr p)).val

theorem dot_putOffset {i:Fin d} (e:AxisEmbed n i) (x:V 2 n×V 2 n) (a:V 2 d):
    dot a (putOffset e x)=dot (pullLeft e a) x.1+dot (pullRight e a) x.2 := by
  unfold dot putOffset
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (p:Fin n⊕Fin n): (∑ j:Fin d,a j*(if (e p).val=j then bitPair x p else 0))=
      a (e p).val*bitPair x p := by
    rw [Finset.sum_eq_single (e p).val]
    · simp
    · intro j hj hne; rw [if_neg (Ne.symm hne),mul_zero]
    · simp
  simp_rw [hh]
  rw [Fintype.sum_sum_type]
  rfl

def axisRep {i:Fin d} (e:AxisEmbed n i) (x:V 2 n×V 2 n):M4 d 0 :=
  (lift (ebit i)+double (putOffset e x),0)

theorem axisRep_low {i:Fin d} (e:AxisEmbed n i) (x:V 2 n×V 2 n):
    low (axisRep e x).1=ebit i := by
  unfold axisRep
  funext j
  exact scalar_low_encode (ebit i j) (putOffset e x j)

theorem axisRep_high {i:Fin d} (e:AxisEmbed n i) (x:V 2 n×V 2 n):
    high (axisRep e x).1=putOffset e x := by
  unfold axisRep
  funext j
  exact scalar_high_encode (ebit i j) (putOffset e x j)

theorem axisRep_axis_coord {i:Fin d} (e:AxisEmbed n i) (x:V 2 n×V 2 n):
    (axisRep e x).1 i=1 := by
  unfold axisRep
  change liftBit (ebit i i)+doubleScalar (putOffset e x i)=1
  rw [putOffset_axis_zero]
  simp [ebit,liftBit,show (1:ZMod 2)≠0 by decide]

theorem axisRep_inj {i:Fin d} (e:AxisEmbed n i):Function.Injective (axisRep e) := by
  intro x y h
  have he:=congrArg (fun z:M4 d 0=>high z.1) h
  rw [axisRep_high,axisRep_high] at he
  exact putOffset_inj e he

def bentPairReps (E:∀ i:Fin d,AxisEmbed n i) : Finset (M4 d 0) :=
  Finset.univ.biUnion fun i=>(bentSupport n).image (axisRep (E i))

theorem bentPairRep_mem (E:∀ i:Fin d,AxisEmbed n i) (s:M4 d 0):
    s∈bentPairReps E ↔ ∃ (i:Fin d) (x:V 2 n×V 2 n), x∈bentSupport n ∧ axisRep (E i) x=s := by
  simp [bentPairReps,Finset.mem_biUnion,Finset.mem_image]

theorem bentRep_direction (E:∀ i:Fin d,AxisEmbed n i):
    ∀ s∈bentPairReps E,∃ i:Fin d,low s.1=ebit i := by
  intro s hs
  obtain ⟨i,x,hx,rfl⟩ := (bentPairRep_mem E s).mp hs
  exact ⟨i,axisRep_low _ _⟩

theorem binary_neg_eq {m:ℕ} (a:V 2 m):-a=a := by
  funext i
  change -(a i)=a i
  generalize a i=z
  fin_cases z <;> rfl

theorem bentPairReps_disjoint (E:∀ i:Fin d,AxisEmbed n i):
    Disjoint (bentPairReps E) ((bentPairReps E).image Neg.neg) := by
  apply Finset.disjoint_left.mpr
  intro s hs hns
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hns
  obtain ⟨i,x,hx,hx'⟩:=(bentPairRep_mem E (-t)).mp hs
  obtain ⟨j,y,hy,hy'⟩:=(bentPairRep_mem E t).mp ht
  have he:axisRep (E i) x= -axisRep (E j) y := by rw [hx',hy']
  have hl:=congrArg (fun z:M4 d 0=>low z.1) he
  change low (axisRep (E i) x).1=low (-(axisRep (E j) y).1) at hl
  rw [map_neg,binary_neg_eq,axisRep_low,axisRep_low] at hl
  have hij:=ebit_inj hl
  subst j
  have hcoord:=congrArg (fun z:M4 d 0=>z.1 i) he
  change (axisRep (E i) x).1 i= -(axisRep (E i) y).1 i at hcoord
  rw [axisRep_axis_coord,axisRep_axis_coord] at hcoord
  exact (by decide : (1:ZMod 4)≠ -1) hcoord

theorem axisFiber_bentPairReps (E:∀ i:Fin d,AxisEmbed n i) (i:Fin d):
    axisFiber (bentPairReps E) i=(bentSupport n).image (axisRep (E i)) := by
  ext s
  constructor
  · intro hs
    obtain ⟨hmem,hlo⟩:=Finset.mem_filter.mp hs
    obtain ⟨j,x,hx,rfl⟩:=(bentPairRep_mem E s).mp hmem
    rw [axisRep_low] at hlo
    have he:=ebit_inj hlo
    subst j
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  · intro hs
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hs
    exact Finset.mem_filter.mpr ⟨(bentPairRep_mem E _).mpr ⟨i,x,hx,rfl⟩,axisRep_low _ _⟩

theorem eraseBit_eq_of_zero (i:Fin d) (a:V 2 d) (ha:a i=0):eraseBit i a=a := by
  funext j
  by_cases hj:j=i
  · subst j; exact (erase_at i a).trans ha.symm
  · exact erase_else _ _ _ hj

theorem bentRep_Walsh (E:∀ i:Fin d,AxisEmbed n i) (i:Fin d) (a:V 2 d) (b:V 2 0)
    (ha:a i=0):
    basisOffsetWalsh (bentPairReps E) i a b=bentWalsh (pullLeft (E i) a) (pullRight (E i) a) := by
  unfold basisOffsetWalsh
  change (∑ s∈axisFiber (bentPairReps E) i, signedChar (mixedB (charLabel a 0 b) s))=_
  rw [axisFiber_bentPairReps,Finset.sum_image (axisRep_inj (E i)).injOn]
  unfold bentWalsh
  apply Finset.sum_congr rfl
  intro x hx
  apply Int.cast_injective (α:=ℂ)
  have hs:=offset_sign i a b (axisRep (E i) x) (axisRep_low _ _)
  rw [eraseBit_eq_of_zero i a ha,offsetChar_real_sign] at hs
  rw [hs]
  have ho:offset i (axisRep (E i) x)=(putOffset (E i) x,0) := by
    unfold offset
    rw [axisRep_high,eraseBit_eq_of_zero i _ (putOffset_axis_zero _ _)]
    rfl
  rw [ho]
  simp only [Prod.fst,Prod.snd,dot_zero_r,add_zero,dot_putOffset]

theorem scale_odd_clock (r:ℕ) (w:ℤ) (v:ℤ) (hv:Odd v)
    (hw:w=(2:ℤ)^r*v):
    Real.cos (4*(Real.pi/(4*(2:ℝ)^r))*(w:ℝ))= -1 := by
  apply (cos_oddScaled _ _).mpr
  refine ⟨v,hv,?_⟩
  rw [hw]
  push_cast
  field_simp [Real.pi_ne_zero]

theorem bentReps_clock (r:ℕ) (E:∀ i:Fin d,AxisEmbed (r+1) i):
    allAxisClocks (bentPairReps E) (Real.pi/(4*(2:ℝ)^r)) := by
  intro i a b ha
  rw [bentRep_Walsh E i a b ha]
  obtain ⟨v,hv,hw⟩:=bentWalsh_odd_scale r (pullLeft (E i) a) (pullRight (E i) a)
  exact scale_odd_clock r _ v hv hw

theorem pairOnly_symm (P:Finset (M4 d 0)) :
    ∀ s∈connections P (∅:Finset (TT (M4 d 0))),-s∈connections P (∅:Finset (TT (M4 d 0))) := by
  intro s hs
  unfold connections at hs ⊢
  simp only [Finset.image_empty,Finset.union_empty] at hs ⊢
  rcases Finset.mem_union.mp hs with hs|hs
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s,hs,rfl⟩)
  · obtain ⟨t,ht,he⟩:=Finset.mem_image.mp hs
    rw [←he,neg_neg]
    exact Finset.mem_union_left _ ht

theorem pairOnly_nonzero (P:Finset (M4 d 0))
    (hd:∀ s∈P,∃ i:Fin d, low s.1=ebit i):
    0∉connections P (∅:Finset (TT (M4 d 0))) := by
  intro h
  unfold connections at h
  simp only [Finset.image_empty,Finset.union_empty] at h
  have hP : (0:M4 d 0)∈P := by
    rcases Finset.mem_union.mp h with h|h
    · exact h
    · obtain ⟨t,ht,he⟩:=Finset.mem_image.mp h
      have hz:t=0:=neg_eq_zero.mp he
      exact hz ▸ ht
  obtain ⟨i,hi⟩:=hd 0 hP
  exact ebit_nonzero i (by simpa using hi.symm)

theorem bent_construct_actual (r:ℕ) (hd:2*r+3≤d):
    ∃ P:Finset (M4 d 0),Disjoint P (P.image Neg.neg) ∧
      (∀ s∈P,∃ i:Fin d,low s.1=ebit i) ∧
      (∀ x y:M4 d 0, ‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(connections P ∅):Set (M4 d 0))).adjMatrix ℂ)
        (Real.pi/(4*(2:ℝ)^r)) x y‖^2=(Fintype.card (M4 d 0):ℝ)⁻¹) := by
  let E:∀ i:Fin d,AxisEmbed (r+1) i:=fun i=>axisEmbedChoose i (by omega)
  let P:=bentPairReps E
  refine ⟨P,bentPairReps_disjoint E,bentRep_direction E,?_⟩
  exact (pure_axis_ium_iff P ∅ (bentPairReps_disjoint E) (by simp)
    (bentRep_direction E) (pairOnly_nonzero P (bentRep_direction E))
    (pairOnly_symm P) _).mpr (bentReps_clock r E)

#print axioms axisEmbed_exists
#print axioms putOffset_at
#print axioms putOffset_axis_zero
#print axioms dot_putOffset
#print axioms axisRep_inj
#print axioms bentPairReps_disjoint
#print axioms axisFiber_bentPairReps
#print axioms bentRep_Walsh
#print axioms scale_odd_clock
#print axioms bent_construct_actual
end NaturalClock.IndependentWalsh
