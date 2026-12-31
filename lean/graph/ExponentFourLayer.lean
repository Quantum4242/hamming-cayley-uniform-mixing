import ExponentFourPhase

/-! Intrinsic character derivative map on two-torsion. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace NaturalClock
variable {G:Type*} [Fintype G] [AddCommGroup G]

def twoTorsion : AddSubgroup G where
  carrier := {g | g+g=0}
  zero_mem' := by simp
  add_mem' := by
    intro g h hg hh
    change (g+h)+(g+h)=0
    rw [show (g+h)+(g+h)=(g+g)+(h+h) by abel,hg,hh,zero_add]
  neg_mem' := by
    intro g hg
    change -g+-g=0
    rw [show -g+-g=-(g+g) by abel,hg,neg_zero]

instance twoTorsionFintype : Fintype (twoTorsion (G:=G)) := Fintype.ofFinite _

abbrev TT (G : Type*) [AddCommGroup G] := ↥(twoTorsion (G:=G))

variable (b:G→G→ℂ)
variable (badd:∀ x y z,b (x+y) z=b x z*b y z)
variable (bsymm:∀ x y,b x y=b y x)
variable (bunit:∀ x y,b x y*conj (b x y)=1)
variable (bsum:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)
variable (h4:∀ x:G,(x+x)+(x+x)=0)

include badd bunit in
theorem layer_bzero (s:G) : b 0 s=1 := by
  have h := badd 0 0 s
  rw [zero_add] at h
  have hn : b 0 s≠0 := by intro hz; have hu:=bunit 0 s; simp [hz] at hu
  apply mul_left_cancel₀ hn
  simpa using h.symm

include badd bunit in
theorem layer_bneg (x y:G) : b (-x) y=conj (b x y) := by
  have h := badd x (-x) y
  rw [add_neg_cancel,layer_bzero b badd bunit] at h
  have hn : b x y≠0 := by intro hz; have hu:=bunit x y; simp [hz] at hu
  apply mul_left_cancel₀ hn
  rw [← h,bunit]

include badd bunit in
theorem layer_root2 (t:TT G) (s:G) : (b t.val s)^2=1 := by
  have h := badd t.val t.val s
  rw [show t.val+t.val=0 from t.property,layer_bzero b badd bunit] at h
  simpa [pow_two] using h.symm

include badd bunit h4 in
theorem layer_root4 (x s:G) : (b x s)^4=1 := by
  have h := badd (x+x) (x+x) s
  rw [h4 x,layer_bzero b badd bunit,badd] at h
  linear_combination -h

def twice (s:G) : TT G := ⟨s+s,h4 s⟩

def bitAction (v:TT G) : ZMod 2 →+ TT G where
  toFun z := if z=0 then 0 else v
  map_zero' := by simp
  map_add' := by
    intro x y
    have hv : v+v=0 := Subtype.ext v.property
    fin_cases x <;> fin_cases y
    · change (0:TT G)=0+0; simp
    · change v=0+v; simp
    · change v=v+0; simp
    · change (0:TT G)=v+v; exact hv.symm

include badd bunit in
def flipBit (s:G) : TT G →+ ZMod 2 where
  toFun t := if b t.val s=1 then 0 else 1
  map_zero' := by change (if b 0 s=1 then 0 else 1)=0; rw [layer_bzero b badd bunit]; simp
  map_add' := by
    intro t u
    rcases roots_two _ (layer_root2 b badd bunit t s) with ht|ht <;>
      rcases roots_two _ (layer_root2 b badd bunit u s) with hu|hu <;>
      change (if b (t.val+u.val) s=1 then (0:ZMod 2) else 1)=
        (if b t.val s=1 then 0 else 1)+(if b u.val s=1 then 0 else 1) <;>
      rw [badd,ht,hu] <;> norm_num <;> try decide

def pairTerm (s:G) : TT G →+ TT G := (bitAction (twice h4 s)).comp (flipBit b badd bunit s)
def involTerm (r:TT G) : TT G →+ TT G := (bitAction r).comp (flipBit b badd bunit r.val)

def derivativeMap (P:Finset G) (I:Finset (TT G)) : TT G →+ TT G where
  toFun t := (∑ s∈P,pairTerm b badd bunit h4 s t)+(∑ r∈I,involTerm b badd bunit r t)
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add,Finset.sum_add_distrib]
    abel

def pairAlpha (t:TT G) (s:G) : ℂ := if b t.val s=1 then 1 else -1
def involAlpha (t r:TT G) : ℂ := if b t.val r.val=1 then 1 else -Complex.I

include badd bsymm bunit h4 in
theorem pair_derivative (s x:G) (t:TT G) :
    pairPhase (b (x+t.val) s)=
      pairPhase (b x s)*pairAlpha b t s*b (pairTerm b badd bunit h4 s t).val x := by
  rcases roots_two _ (layer_root2 b badd bunit t s) with ht|ht
  · rw [badd,ht,mul_one]
    have he : pairTerm b badd bunit h4 s t=0 := by
      unfold pairTerm flipBit bitAction
      change (if (if b t.val s=1 then (0:ZMod 2) else 1)=0 then 0 else twice h4 s)=0
      rw [ht]; simp
    rw [he]
    simp [pairAlpha,ht,layer_bzero b badd bunit]
  · rw [badd,ht,mul_neg_one,pair_neg _ (layer_root4 b badd bunit h4 x s)]
    have he : pairTerm b badd bunit h4 s t=twice h4 s := by
      unfold pairTerm flipBit bitAction
      change (if (if b t.val s=1 then (0:ZMod 2) else 1)=0 then 0 else twice h4 s)=twice h4 s
      rw [ht]; norm_num
    rw [he]
    change _ = pairPhase (b x s)*pairAlpha b t s*b (s+s) x
    rw [badd,bsymm s x,← pow_two]
    norm_num [pairAlpha,ht]

include badd bsymm bunit in
theorem invol_derivative (r t:TT G) (x:G) :
    involPhase (b (x+t.val) r.val)=
      involPhase (b x r.val)*involAlpha b t r*b (involTerm b badd bunit r t).val x := by
  rcases roots_two _ (layer_root2 b badd bunit t r.val) with ht|ht
  · rw [badd,ht,mul_one]
    have he : involTerm b badd bunit r t=0 := by
      unfold involTerm flipBit bitAction
      change (if (if b t.val r.val=1 then (0:ZMod 2) else 1)=0 then 0 else r)=0
      rw [ht]; simp
    rw [he]
    simp [involAlpha,ht,layer_bzero b badd bunit]
  · rw [badd,ht,mul_neg_one,invol_neg _ (by rw [bsymm]; exact layer_root2 b badd bunit r x)]
    have he : involTerm b badd bunit r t=r := by
      unfold involTerm flipBit bitAction
      change (if (if b t.val r.val=1 then (0:ZMod 2) else 1)=0 then 0 else r)=r
      rw [ht]; norm_num
    rw [he,bsymm r.val x]
    norm_num [involAlpha,ht]

#print axioms layer_root2
#print axioms layer_root4
#print axioms derivativeMap
#print axioms pair_derivative
#print axioms invol_derivative
end NaturalClock
