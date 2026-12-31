import SwitchIntegerBase

/-! Eight-element fibres reduce fixed-block verification by a factor of eight.
The table checker performs no search over connection subsets. -/
open Finset
namespace SwitchIntegerData

def high (a:G) : L := ⟨a.1.val/2+2*(a.2.1.val/2)+4*(a.2.2.val/2),by
  have h1:=a.1.val_lt; have h2:=a.2.1.val_lt; have h3:=a.2.2.val_lt; omega⟩
def join (l h:L) : G :=
  (((l.val%2+2*(h.val%2):ℕ):ZMod 4),((l.val/2)%2+2*((h.val/2)%2):ℕ),
    (l.val/4+2*(h.val/4):ℕ))
theorem join_low : ∀ l h:L, low (join l h)=l := by decide
theorem join_high : ∀ l h:L, high (join l h)=h := by decide
theorem join_inv : ∀ a:G, join (low a) (high a)=a := by decide

def fastCount (e:G) (l:L) (j:Fin 8) : ℤ :=
 ((univ.filter fun h:L=>gap (join l h) e %8=j.val).card:ℤ)
def fastReduced (e:G) (l:L) (j:Fin 4) : ℤ :=
 fastCount e l ⟨j.val,by omega⟩-fastCount e l ⟨j.val+4,by omega⟩
theorem count_eq_fast (e:G) (l:L) (j:Fin 8) :
    blockCount e l j=fastCount e l j := by
  unfold blockCount fastCount
  congr 1
  apply Finset.card_bij (fun a _=>high a)
  · intro a ha
    have hh := (Finset.mem_filter.mp ha).2
    simp only [mem_filter,mem_univ,true_and]
    rw [←hh.1,join_inv]
    exact hh.2
  · intro a ha c hc he
    have ha' := (Finset.mem_filter.mp ha).2.1
    have hc' := (Finset.mem_filter.mp hc).2.1
    rw [←join_inv a,←join_inv c,ha',hc',he]
  · intro h hh
    refine ⟨join l h,?_,join_high l h⟩
    exact Finset.mem_filter.mpr ⟨mem_univ _,join_low l h,(Finset.mem_filter.mp hh).2⟩

theorem reduced_eq_fast (e:G) (l:L) (j:Fin 4) :
    reduced e l j=fastReduced e l j := by
  simp [reduced,fastReduced,count_eq_fast]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem odd_table_fast : ∀ e:G, evenD e=false → ∀ l:L, ∀ j:Fin 4,
    fastReduced e l j=(if j=0 then expected e l else 0) := by decide

theorem odd_table (e:G) (he:evenD e=false) (l:L) (j:Fin 4) :
    reduced e l j=(if j=0 then expected e l else 0) := by
  rw [reduced_eq_fast,odd_table_fast e he l j]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem even_table : ∀ e:G,e≠0 → evenD e=true → ∀ j:Fin 4, totalReduced e j=0 := by decide

#print axioms count_eq_fast
#print axioms odd_table
#print axioms even_table
end SwitchIntegerData
