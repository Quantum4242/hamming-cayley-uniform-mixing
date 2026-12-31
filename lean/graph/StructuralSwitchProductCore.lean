import StructuralSwitchFamilyCore

/-! Physical Fourier autocorrelations factor over arbitrary finite Cartesian
products of the literal switch graphs with a common observation time. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace SwitchProduct
open SwitchIntegerData SwitchCorrelation NaturalClock
variable {K:Type} [Fintype K] [DecidableEq K]
set_option maxHeartbeats 1000000

def pairB (a z:K→G) : ℂ := ∏ k,b (a k) (z k)
theorem pairB_add (a e z:K→G) : pairB (a+e) z=pairB a z*pairB e z := by
  simp [pairB,Pi.add_apply,b_add,Finset.prod_mul_distrib]
theorem pairB_symm (a z:K→G) : pairB a z=pairB z a := by
  unfold pairB
  exact Finset.prod_congr rfl (fun k _=>b_symm _ _)
theorem pairB_unit (a z:K→G) : pairB a z*conj (pairB a z)=1 := by
  simp [pairB,map_prod,← Finset.prod_mul_distrib,b_unit]
theorem pairB_sum (a:K→G) : ∑ z:K→G,pairB a z=
    if a=0 then (Fintype.card (K→G):ℂ) else 0 := by
  classical
  unfold pairB
  rw [← Fintype.prod_sum]
  simp_rw [b_sum]
  split_ifs with h
  · subst a; simp [Fintype.card_fun]
  · have he : ∃ k,a k≠0 := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨k,hk⟩:=he
    apply Finset.prod_eq_zero (mem_univ k)
    simp [hk]

def embed (k:K) (s:G) : K→G := Pi.single k s
theorem embed_inj (k:K) : Function.Injective (embed k) := by
  intro a b h
  simpa [embed] using congrFun h k
theorem embed_apply (k j:K) (s:G) : embed k s j=if j=k then s else 0 := by
  by_cases h:j=k
  · subst j; simp [embed]
  · simp [embed,Pi.single_apply,h]
theorem embed_neg (k:K) (s:G) : -embed k s=embed k (-s) := by
  funext j
  rw [embed_apply,Pi.neg_apply,embed_apply]
  split_ifs <;> simp

def productConn (I:K→Finset R) : Finset (K→G) :=
  univ.biUnion (fun k=>(conn (I k)).image (embed k))

theorem product_nonzero (I:K→Finset R) : 0∉productConn I := by
  intro h
  obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp h
  obtain ⟨s,hs,he⟩:=Finset.mem_image.mp hk
  have hz:s=0:=by simpa [embed] using congrFun he k
  exact conn_nonzero (I k) (hz ▸ hs)
theorem product_symm (I:K→Finset R) : ∀ z∈productConn I,-z∈productConn I := by
  intro z hz
  obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp hz
  obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hk
  exact Finset.mem_biUnion.mpr ⟨k,mem_univ _,Finset.mem_image.mpr
    ⟨-s,conn_symm (I k) s hs,(embed_neg k s).symm⟩⟩

theorem product_disjoint (I:K→Finset R) (k j:K) (hne:k≠j) :
    Disjoint ((conn (I k)).image (embed k)) ((conn (I j)).image (embed j)) := by
  apply Finset.disjoint_left.mpr
  rintro z hk hj
  obtain ⟨s,hs,hz⟩:=Finset.mem_image.mp hk
  obtain ⟨u,hu,hr⟩:=Finset.mem_image.mp hj
  have hv := congrFun (hz.trans hr.symm) k
  rw [embed_apply,embed_apply,if_pos rfl,if_neg hne] at hv
  exact conn_nonzero (I k) (hv ▸ hs)

theorem b_embed (a:K→G) (k:K) (s:G) : pairB a (embed k s)=b (a k) s := by
  unfold pairB
  rw [Finset.prod_eq_single k]
  · simp [embed]
  · intro j hj hne
    rw [embed_apply,if_neg hne,b,SwitchIntegerData.dot];simp
  · simp

theorem product_lam (I:K→Finset R) (a:K→G) :
    CayleyPhysical.lam pairB (productConn I) a = ∑ k,CayleyPhysical.lam b (conn (I k)) (a k) := by
  unfold productConn CayleyPhysical.lam
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_image (embed_inj k).injOn]
    simp_rw [b_embed]
  · intro k hk j hj hne
    exact product_disjoint I k j hne

theorem product_phase (I:K→Finset R) (t:ℝ) (a:K→G) :
    physicalPhase pairB (productConn I) t a =
    ∏ k,physicalPhase b (conn (I k)) t (a k) := by
  unfold physicalPhase
  rw [product_lam,Finset.mul_sum,Complex.exp_sum]

theorem product_corr (I:K→Finset R) (t:ℝ) (e:K→G) :
    physicalCorr pairB (productConn I) t e=
    ∏ k,physicalCorr b (conn (I k)) t (e k) := by
  unfold physicalCorr NaturalClock.correlation
  simp_rw [product_phase,map_prod,← Finset.prod_mul_distrib,Pi.add_apply]
  exact (Fintype.prod_sum (fun k (x:G)=>physicalPhase b (conn (I k)) t (x+e k) * conj (physicalPhase b (conn (I k)) t x))).symm

theorem corr_zero_displacement (I:Finset R) (t:ℝ) :
    physicalCorr b (conn I) t 0=64 := by
  rw [phase_corr_exact]
  simp [delta,gap,Fintype.card_prod,ZMod.card]

#print axioms pairB_sum
#print axioms product_nonzero
#print axioms product_symm
#print axioms product_lam
#print axioms product_corr
#print axioms corr_zero_displacement
def normCorr (I:Finset R) (t:ℝ) (e:G) : ℂ := physicalCorr b (conn I) t e/64
theorem normCorr_zero (I:Finset R) (t:ℝ) : normCorr I t 0=1 := by
  rw [normCorr,corr_zero_displacement]; norm_num
theorem norm_product (I:K→Finset R) (t:ℝ) (e:K→G) :
    physicalCorr pairB (productConn I) t e =
      (64:ℂ)^(Fintype.card K)*∏ k,normCorr (I k) t (e k) := by
  rw [product_corr]
  have h (k:K):physicalCorr b (conn (I k)) t (e k)=64*normCorr (I k) t (e k) := by
    unfold normCorr; ring
  simp_rw [h,Finset.prod_mul_distrib,Finset.prod_const]
  simp


theorem embed_ne (k:K) (e:G) (he:e≠0) : embed k e≠0 := by
  intro h
  apply he
  simpa [embed] using congrFun h k
theorem prod_single (I:K→Finset R) (t:ℝ) (k:K) (e:G) :
    (∏ j,normCorr (I j) t (embed k e j))=normCorr (I k) t e := by
  rw [Finset.prod_eq_single k]
  · simp [embed]
  · intro j hj hne
    rw [embed_apply,if_neg hne,normCorr_zero]
  · simp

#print axioms norm_product
#print axioms embed_ne
#print axioms prod_single
end SwitchProduct
