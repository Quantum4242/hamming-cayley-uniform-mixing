import InvolutionMomentCoeff
import QuadraticGauss

/-! Six explicit independent symplectic directions in the quadratic polar
coefficient space.  The only fixed finite certificate concerns subsets of five
coordinate labels, never a search through graph or involution subsets. -/
noncomputable section
open Finset BentFourier
open scoped BigOperators
namespace NaturalClock.Moment

theorem mono_union {d : ℕ} (s t : Finset (Fin d)) (x : Word d) :
    mono s x * mono t x=mono (s∪t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mono]
  | insert i s hi ih =>
      rw [Finset.insert_union,mono_insert,mono_insert, mul_assoc,ih]

theorem mono_sum_full {d : ℕ} :
    (∑ x : Word d,mono univ x)=1 := by
  unfold mono
  rw [← Fintype.prod_sum (fun (_ : Fin d) (z : ZMod 2)=>z)]
  have h : (∑ z : ZMod 2,z)=1 := by decide
  simp [h]

theorem mono_sum_indicator {d : ℕ} (s : Finset (Fin d)) :
    (∑ x : Word d,mono s x)=if s=univ then 1 else 0 := by
  classical
  split_ifs with h
  · subst s; exact mono_sum_full
  · apply mono_sum_missing
    have hc := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h)
    simpa using hc

theorem polar_units (a : Word 5) (s t : Index) (hs : s.card≤2) (ht : t.card≤2) :
    polarB a (coeffUnit s) (coeffUnit t) =
      ∑ i, a i * (if insert i (s∪t)=univ then 1 else 0) := by
  classical
  unfold polarB NaturalClock.dot
  rw [evalQ_unit s hs,evalQ_unit t ht]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mono_sum_indicator (insert i (s∪t)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [mono_insert, ← mono_union]
  ring

def pairBase : Fin 6 → Index :=
  ![{1,2},{3,4},{1,3},{2,4},{1,4},{2,3}]

def dualPair : Fin 6 → Fin 6 := ![1,0,3,2,5,4]

def coordPair (p : Fin 5) (k : Fin 6) : Index :=
  (pairBase k).map (Equiv.swap 0 p).toEmbedding

theorem coordPair_small (p : Fin 5) (k : Fin 6) : (coordPair p k).card≤2 := by
  unfold coordPair
  rw [Finset.card_map]
  fin_cases k <;> decide

theorem dualPair_involutive (k : Fin 6) : dualPair (dualPair k)=k := by
  fin_cases k <;> decide

theorem coordPair_complement (p : Fin 5) (k l : Fin 6) (i : Fin 5) :
    insert i (coordPair p k ∪ coordPair p l)=univ ↔ l=dualPair k ∧ i=p := by
  -- 900 tiny set identities, evaluated by the kernel. No walk enumeration.
  revert p k l i
  decide

theorem polar_pair (a : Word 5) (p : Fin 5) (k l : Fin 6) :
    polarB a (coeffUnit (coordPair p k)) (coeffUnit (coordPair p l)) =
      if l=dualPair k then a p else 0 := by
  classical
  rw [polar_units _ _ _ (coordPair_small p k) (coordPair_small p l)]
  simp_rw [coordPair_complement]
  by_cases h : l=dualPair k
  · simp [h,mul_ite,Finset.sum_ite_eq']
  · simp [h]

def polarShift (p : Fin 5) (v : Word 6) : Coeff :=
  ∑ k, fun s => v k * coeffUnit (coordPair p k) s

theorem polarB_scalarL (a : Word 5) (z : ZMod 2) (c r : Coeff) :
    polarB a (fun s=>z*c s) r = z*polarB a c r := by
  fin_cases z
  · change polarB a (fun s=>0*c s) r = 0*_
    have h : (fun s : Index => 0*c s)=(0:Coeff) := by funext s; simp
    rw [h,zero_mul,polarB_zeroL]
  · change polarB a (fun s=>1*c s) r = 1*_
    simp

theorem polarB_sumL {ι : Type*} (s : Finset ι) (c : ι → Coeff) (a : Word 5) (r : Coeff) :
    polarB a (∑ i ∈ s,c i) r = ∑ i ∈ s,polarB a (c i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polarB_zeroL]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,polarB_addL,ih]

theorem polarShift_read (a : Word 5) (p : Fin 5) (hp : a p=1)
    (v : Word 6) (j : Fin 6) :
    polarB a (polarShift p v) (coeffUnit (coordPair p (dualPair j)))=v j := by
  classical
  unfold polarShift
  rw [polarB_sumL]
  simp_rw [polarB_scalarL,polar_pair,hp]
  have he (i : Fin 6) : dualPair j=dualPair i ↔ i=j := by
    constructor
    · intro h
      have h' := congrArg dualPair h
      rw [dualPair_involutive,dualPair_involutive] at h'
      exact h'.symm
    · rintro rfl; rfl
  simp [he,mul_ite,Finset.sum_ite_eq']

theorem radical_rank_six_bound (a : Word 5) (ha : a≠0) :
    64 * Fintype.card (radical (polarChar a) (polarChar_zeroL a) (polarChar_addL a))
      ≤ Fintype.card Coeff := by
  classical
  obtain ⟨p,hp⟩ := exists_one ha
  let R := radical (polarChar a) (polarChar_zeroL a) (polarChar_addL a)
  let ϕ : Word 6 × R → Coeff := fun x=>polarShift p x.1 + x.2.val
  have hinj : Function.Injective ϕ := by
    intro x y h
    have hv : x.1=y.1 := by
      funext j
      let c := coeffUnit (coordPair p (dualPair j))
      have hx : polarB a x.2.val c=0 := by
        have hh := (mem_radical _ _ _ _).mp x.2.property c
        exact (NaturalClock.chi_eq_one_iff _).mp hh
      have hy : polarB a y.2.val c=0 := by
        have hh := (mem_radical _ _ _ _).mp y.2.property c
        exact (NaturalClock.chi_eq_one_iff _).mp hh
      have hh := congrArg (fun q=>polarB a q c) h
      change polarB a (polarShift p x.1+x.2.val) c =
        polarB a (polarShift p y.1+y.2.val) c at hh
      rw [polarB_addL,polarB_addL,hx,hy,add_zero,add_zero] at hh
      exact (polarShift_read a p hp x.1 j).symm.trans (hh.trans (polarShift_read a p hp y.1 j))
    have hr : x.2=y.2 := by
      apply Subtype.ext
      change polarShift p x.1+x.2.val=polarShift p y.1+y.2.val at h
      rw [hv] at h
      exact add_left_cancel h
    exact Prod.ext hv hr
  have hc := Fintype.card_le_of_injective ϕ hinj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hc
  rw [show 2^6=64 by decide] at hc
  exact hc

#print axioms polar_units
#print axioms coordPair_complement
#print axioms polarShift_read
#print axioms radical_rank_six_bound
end NaturalClock.Moment
