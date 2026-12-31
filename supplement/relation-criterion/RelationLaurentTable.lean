import RelationGapCoordinates
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! The finite local tables over the algebraic Laurent coefficient ring.
Map through arbitrary ring homomorphisms; no spectral projector or
whole-graph diagonalization enters these polynomial definitions. -/
noncomputable section
open Finset Classical AddChar ZMod BentFourier AddMonoidAlgebra
open scoped BigOperators ComplexConjugate
namespace RelationKernel

section Map
variable {ι G R T : Type*} [Fintype ι] [DecidableEq ι]
variable {H:ι→Type*} [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
variable [∀ i,AddCommGroup (H i)] [Fintype G] [DecidableEq G] [AddCommGroup G]
variable [CommSemiring R] [CommSemiring T]

theorem map_fiberProd (f:R→+*T) (π:(∀ i,H i)→+G) (a:∀ i,H i→R) (g:G) :
    f (fiberSum π (prodFun a) g)=fiberSum π (prodFun (fun i x=>f (a i x))) g := by
  simp [fiberSum,prodFun,map_sum,map_prod]

theorem map_localTable (f:R→+*T) (a b c d:∀ i,H i→R)
    (i:ι) (u v w:H i) :
    f (localTable a b c d i u v w)=
    localTable (fun i x=>f (a i x)) (fun i x=>f (b i x))
      (fun i x=>f (c i x)) (fun i x=>f (d i x)) i u v w := by
  simp [localTable,map_mul,map_sum]

theorem map_jointTable (f:R→+*T) (π:(∀ i,H i)→+G) (a b c d:∀ i,H i→R) :
    f (jointTable π a b c d)=jointTable π (fun i x=>f (a i x))
      (fun i x=>f (b i x)) (fun i x=>f (c i x)) (fun i x=>f (d i x)) := by
  simp [jointTable,map_sum,map_prod,map_localTable]

end Map

section Laurent
variable {ι G E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E]
variable [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (orders:ι→ℕ) [∀ i,NeZero (orders i)]
variable (π:CyclicProduct orders→+G)

abbrev RelLaurent (E:Type*) [AddCommGroup E] := AddMonoidAlgebra CA E

def localLaurent (w:∀ i,ZMod (orders i)→E) (i:ι) (x:ZMod (orders i)) : RelLaurent E :=
  ∑ k : ZMod (orders i), single (w i k) (localCoeff k x)

def localLaurentAdj (w:∀ i,ZMod (orders i)→E) (i:ι) (x:ZMod (orders i)) : RelLaurent E :=
  ∑ k : ZMod (orders i), single (-w i k) (localCoeff (-k) x)

/-- Diagonal and two-clock collision use the SAME relation-code contraction.
Use two disjoint word embeddings in E for the two-clock polynomial. -/
def collisionLaurent (w v:∀ i,ZMod (orders i)→E) : RelLaurent E :=
  (Fintype.card G:RelLaurent E) *
    jointTable π (localLaurent orders w) (localLaurentAdj orders w)
      (localLaurent orders v) (localLaurentAdj orders v) - 1

def probLaurent (w:∀ i,ZMod (orders i)→E) (g:G): RelLaurent E :=
  fiberSum π (prodFun (localLaurent orders w)) g *
    fiberSum π (prodFun (localLaurentAdj orders w)) g

/-- Map a Laurent expression to arbitrary compatible phase readouts. -/
theorem map_localLaurent (f:RelLaurent E→+*ℂ) (z:E→ℂ)
    (hf:∀ v c,f (single v c)= (c:ℂ)*z v)
    (w:∀ i,ZMod (orders i)→E) (i:ι) (x:ZMod (orders i)) :
    f (localLaurent orders w i x)=phaseAmp orders (fun i k=>z (w i k)) i x := by
  simp [localLaurent,phaseAmp,map_sum,hf,localCoeff_coe,mul_comm]

theorem map_localLaurentAdj (f:RelLaurent E→+*ℂ) (z:E→ℂ)
    (hf:∀ v c,f (single v c)= (c:ℂ)*z v)
    (hz:∀ v,z (-v)=conj (z v))
    (w:∀ i,ZMod (orders i)→E) (i:ι) (x:ZMod (orders i)) :
    f (localLaurentAdj orders w i x)=conj (phaseAmp orders (fun i k=>z (w i k)) i x) := by
  unfold localLaurentAdj phaseAmp
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hf,localCoeff_conj,hz,map_mul,localCoeff_coe]
  ring

theorem map_collisionLaurent (f:RelLaurent E→+*ℂ) (z:E→ℂ)
    (hf:∀ v c,f (single v c)= (c:ℂ)*z v)
    (hz:∀ v,z (-v)=conj (z v))
    (w v:∀ i,ZMod (orders i)→E) :
    f (collisionLaurent orders π w v)=
    jointCollision π (phaseAmp orders (fun i k=>z (w i k)))
      (phaseAmp orders (fun i k=>z (v i k))) := by
  simp only [collisionLaurent,map_sub,map_mul,map_natCast,map_one,map_jointTable,
    map_localLaurent orders f z hf,map_localLaurentAdj orders f z hf hz,
    jointCollision]
  rfl

theorem map_probLaurent (f:RelLaurent E→+*ℂ) (z:E→ℂ)
    (hf:∀ v c,f (single v c)= (c:ℂ)*z v)
    (hz:∀ v,z (-v)=conj (z v))
    (w:∀ i,ZMod (orders i)→E) (g:G) :
    f (probLaurent orders π w g)=
      (prob π (phaseAmp orders (fun i k=>z (w i k))) g:ℂ) := by
  simp only [probLaurent,map_mul,map_fiberProd,map_localLaurent orders f z hf,
    map_localLaurentAdj orders f z hf hz]
  exact (cast_prob π _ g).symm

#print axioms map_jointTable
#print axioms map_localLaurent
#print axioms map_localLaurentAdj
#print axioms map_collisionLaurent
#print axioms map_probLaurent
end Laurent
end RelationKernel
