import CrossBlockEndpoint

/-! The arbitrary coupling enters only through the binary low labels.
This exact contraction uses 8^b low rows, each a product of fixed
eight-term fibre sums, in place of a sum over the full 64^b group. -/
noncomputable section
open Finset Classical NaturalClock SwitchCorrelation SwitchProduct SwitchIntegerData SwitchClockLogic
open scoped BigOperators ComplexConjugate
namespace CrossBlock
variable {K:Type} [Fintype K] [DecidableEq K] [Nonempty K]
set_option maxHeartbeats 1000000

def tupleJoin (l h:K→L) : K→G := fun k=>join (l k) (h k)
def tupleLow (a:K→G) : K→L := fun k=>low (a k)
def tupleHigh (a:K→G) : K→L := fun k=>high (a k)

def tupleEquiv : ((K→L)×(K→L)) ≃ (K→G) where
  toFun p:=tupleJoin p.1 p.2
  invFun a:=(tupleLow a,tupleHigh a)
  left_inv p:=by
    apply Prod.ext <;> funext k
    · exact join_low _ _
    · exact join_high _ _
  right_inv a:=by funext k; exact join_inv _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem torsion_dot_low : ∀ (a s:G),s+s=0→dot a s=dot (join (low a) 0) s := by decide

theorem coupling_low (J:Finset (K→G)) (hJ:∀ s∈J,s+s=0) (t:ℝ) (a:K→G) :
    couplingPhase J t a=couplingPhase J t (tupleJoin (tupleLow a) 0) := by
  have hh : (∑ s∈J,pairB a s)=∑ s∈J,pairB (tupleJoin (tupleLow a) 0) s := by
    apply Finset.sum_congr rfl
    intro s hs
    unfold pairB
    apply Finset.prod_congr rfl
    intro k _
    have hk := congrFun (hJ s hs) k
    change s k+s k=0 at hk
    change b (a k) (s k)=b (join (low (a k)) 0) (s k)
    rw [b,b,torsion_dot_low _ _ hk]
  unfold couplingPhase
  rw [hh]

theorem tupleLow_join (l h:K→L) : tupleLow (tupleJoin l h)=l := by funext k; exact join_low _ _

theorem tupleLow_shift (l h:K→L) (e:K→G) :
     tupleLow (tupleJoin l h+e)=tupleLow (tupleJoin l 0+e) := by
  funext k
  change low (join (l k) (h k)+e k)=low (join (l k) 0+e k)
  rw [add_low,join_low]

def lowCoupling (J:Finset (K→G)) (t:ℝ) (l:K→L) : ℂ :=
  couplingPhase J t (tupleJoin l 0)

def fibreCorr (t:ℝ) (e:G) (l:L) : ℂ :=
   ∑ h:L,root t ^ gap (join l h) e

theorem bare_atom (a e:G) (t:ℝ) :
    physicalPhase b (conn ∅) t (a+e)*conj (physicalPhase b (conn ∅) t a)
      =root t ^ gap a e := by
  rw [root_pow]
  unfold physicalPhase
  rw [lam_exact,lam_exact]
  simp only [Finset.sum_empty,add_zero, Int.cast_mul,Int.cast_ofNat]
  rw [←Complex.exp_conj,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,map_mul,Complex.conj_ofNat,
    map_intCast,←Complex.exp_add]
  congr 1
  unfold gap
  push_cast
  ring

theorem augmented_contracted_corr (J:Finset (K→G)) (hJ:∀ s∈J,s+s=0) (t:ℝ) (e:K→G) :
    physicalCorr pairB (augmented J) t e =
      ∑ l:K→L,
        lowCoupling J t (tupleLow (tupleJoin l 0+e))*conj (lowCoupling J t l)*
           ∏ k,fibreCorr t (e k) (l k) := by
  unfold physicalCorr correlation
  rw [← Fintype.sum_equiv (tupleEquiv (K:=K))
    (fun p=>physicalPhase pairB (augmented J) t (tupleJoin p.1 p.2+e)*
      conj (physicalPhase pairB (augmented J) t (tupleJoin p.1 p.2))) _ (fun _=>rfl),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  have hh (h:K→L):
    physicalPhase pairB (augmented J) t (tupleJoin l h+e)*conj (physicalPhase pairB (augmented J) t (tupleJoin l h)) =
      lowCoupling J t (tupleLow (tupleJoin l 0+e))*conj (lowCoupling J t l) *
      ∏ k,root t ^ gap (join (l k) (h k)) (e k) := by
    rw [phase_augmented J hJ,phase_augmented J hJ,
      coupling_low J hJ t (tupleJoin l h+e),coupling_low J hJ t (tupleJoin l h),
      tupleLow_shift,tupleLow_join,←show lowCoupling J t (tupleLow (tupleJoin l 0+e))= _ from rfl,
      ←show lowCoupling J t l= _ from rfl]
    unfold bare
    rw [product_phase,product_phase,map_mul,map_prod]
    have hm:
      (∏ k,root t ^ gap (join (l k) (h k)) (e k)) =
       (∏ k,physicalPhase b (conn ∅) t ((tupleJoin l h+e) k)) *
       ∏ k,conj (physicalPhase b (conn ∅) t (tupleJoin l h k)) := by
       rw [←Finset.prod_mul_distrib]
       apply Finset.prod_congr rfl
       intro k _
       exact (bare_atom _ _ _).symm
    rw [hm]; unfold lowCoupling; ring
  simp_rw [hh,←Finset.mul_sum]
  congr 1
  exact (Fintype.prod_sum (fun k (h:L)=>root t ^ gap (join (l k) h) (e k))).symm

#print axioms torsion_dot_low
#print axioms coupling_low
#print axioms bare_atom
#print axioms augmented_contracted_corr
end CrossBlock
