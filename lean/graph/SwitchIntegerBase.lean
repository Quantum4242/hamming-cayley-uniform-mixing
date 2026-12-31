import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Fixed integer connection-block certificate. The only finite calculation
is for the fixed 26-edge connection seed; involution choices are symbolic. -/
open Finset
namespace SwitchIntegerData
abbrev G := ZMod 4 × ZMod 4 × ZMod 4
abbrev L := Fin 8
abbrev R := Fin 7

def dot (a s:G) : ZMod 4 := a.1*s.1+a.2.1*s.2.1+a.2.2*s.2.2
def realRoot (z:ZMod 4) : ℤ := if z=0 then 1 else if z=2 then -1 else 0
def reps : Finset G := {(1,2,0), (1,2,2), (2,1,0), (0,1,2), (1,1,2), (3,1,2), (0,0,1), (0,2,1), (2,1,1), (0,3,1), (1,1,1), (3,1,1), (1,3,1)}
def baseHalf (a:G) : ℤ := ∑ s∈reps,realRoot (dot a s)
def idx (a:G) : Fin 64 := ⟨a.1.val+4*a.2.1.val+16*a.2.2.val,by
  have h1:=a.1.val_lt; have h2:=a.2.1.val_lt; have h3:=a.2.2.val_lt; omega⟩
def ofIdx (k:Fin 64) : G := (((k.val%4:ℕ):ZMod 4),((k.val/4)%4:ℕ), (k.val/16:ℕ))
def levelTable : Array ℤ := #[13,2,-1,2,-2,1,2,-1,-5,2,1,2,-2,-1,2,1,-2,-3,2,-1,-1,2,1,2,2,3,-2,1,1,-2,-1,-2,-1,-2,-3,-2,-2,-1,2,1,1,-2,-5,-2,-2,1,2,-1,-2,-1,2,-3,1,-2,-1,-2,2,1,-2,3,-1,2,1,2]
def fastHalf (a:G) : ℤ := levelTable[idx a |>.val]!
def low (a:G) : L := ⟨a.1.val%2+2*(a.2.1.val%2)+4*(a.2.2.val%2),by omega⟩
def evenD (e:G) : Bool := low e==0
def lock : G := (0,2,2)
def EE : G := (1,0,1)
def HH : G := (1,2,3)
def gap (a e:G) : ℤ := fastHalf (a+e)-fastHalf a

def cls (e:G) : Nat := if e=EE ∨ e= -EE then 1 else if e=HH ∨ e= -HH then 2 else 0
def evenLow (l:L) : Bool := l.val==0 || l.val==3 || l.val==5 || l.val==6
def A (l:L) : ℤ := if l.val%2=0 then 1 else -1
def B (l:L) : ℤ := if l.val/4=0 then 1 else -1
def expected (e:G) (l:L) : ℤ := if evenLow l then
  if cls e=1 then 8 else if cls e=2 then -8*A l*B l else 0 else 0

def blockCount (e:G) (l:L) (j:Fin 8) : ℤ :=
  ((univ.filter fun a:G => low a=l ∧ gap a e % 8 = j.val).card:ℤ)
def reduced (e:G) (l:L) (j:Fin 4) : ℤ :=
  blockCount e l ⟨j.val,by omega⟩-blockCount e l ⟨j.val+4,by omega⟩
def totalCount (e:G) (j:Fin 8) : ℤ :=
  ((univ.filter fun a:G=>gap a e % 8=j.val).card:ℤ)
def totalReduced (e:G) (j:Fin 4) : ℤ :=
  totalCount e ⟨j.val,by omega⟩-totalCount e ⟨j.val+4,by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem level_verified : ∀ a:G, baseHalf a = fastHalf a := by decide
theorem index_inv : ∀ a:G, ofIdx (idx a)=a := by decide
theorem idx_inv : ∀ k:Fin 64, idx (ofIdx k)=k := by decide

-- A finite table, not a scan through the 128 possible graph connection sets.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lock_gaps : ∀ a:G, gap a lock=0 ∨ gap a lock=4 ∨ gap a lock= -4 ∨
    gap a lock=12 ∨ gap a lock= -12 := by decide
def absCount (j:ℤ) : ℕ := (univ.filter fun a:G=>gap a lock=j).card
theorem lock_counts : absCount 0=32 ∧ absCount 4=15 ∧ absCount (-4)=15 ∧
    absCount 12=1 ∧ absCount (-12)=1 := by decide


#print axioms level_verified
#print axioms lock_counts
end SwitchIntegerData
