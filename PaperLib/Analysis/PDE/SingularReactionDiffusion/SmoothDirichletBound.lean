/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.CollarSobolevShift

import PaperLib.Analysis.PDE.SingularReactionDiffusion.CollarPushforward
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Analysis.PDE.EllipticAnalytic.ConcentricH2
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Global Higher-Order Dirichlet Elliptic Regularity on Real-Analytic Bounded Domains

Combines interior concentric-ball $H^2$ regularity (`exists_setIntegral_hessian_sq_le_laplacian`)
and higher-order collar strip Sobolev shifts (`exists_collar_strip_higher_order_bound`) with
Green's energy anchor (`integral_planarGradSq_le_l2_add_laplacian`) to prove global $H^k$
Dirichlet shift estimates ($k \ge 2$) on real-analytic bounded planar domains with connected
boundary:

* `PaperLib.SingularReactionDiffusion.exists_planar_hk_dirichlet_bound_of_collar`
* `PaperLib.SingularReactionDiffusion.exists_planar_hk_dirichlet_bound`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.
-/

public section

noncomputable section

namespace PaperLib.SingularReactionDiffusion

open InnerProductSpace Laplacian TauCeti _root_.TauCeti.PDE
open PaperLib.PDE _root_.MeasureTheory Metric Set Filter
open scoped ContDiff InnerProductSpace Topology

section GlobalHigherOrderDirichlet

private lemma nat_le_top_enat_sdb (k : ℕ) : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp

private lemma cont_integrableOn_of_isBounded {s : Set (ℝ × ℝ)} (hs : Bornology.IsBounded s)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f s :=
  (hf.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure

private lemma integrableOn_sq_sdb {s : Set (ℝ × ℝ)} (hs : Bornology.IsBounded s)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn (fun p ↦ f p ^ 2) s :=
  cont_integrableOn_of_isBounded hs (hf.pow 2)

private lemma contDiff_deriv_sdb {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) := by
  have heq : deriv g = fun t ↦ fderiv ℝ g t 1 :=
    funext fun t ↦ (hg.differentiable (by decide) t).hasFDerivAt.hasDerivAt.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hg.fderiv_right (by simp))

private lemma contDiff_planarLaplacian {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (planarLaplacian g) := by
  have heq : planarLaplacian g = fun p ↦
      planarIteratedPartial 2 0 g p.1 p.2 + planarIteratedPartial 0 2 g p.1 p.2 :=
    funext fun p ↦ planarLaplacian_def g p
  rw [heq]
  exact (contDiff_planarIteratedPartial hg 2 0).add (contDiff_planarIteratedPartial hg 0 2)

private lemma measurePreserving_eucTwoToProd :
    MeasurePreserving eucTwoToProd volume volume := by
  have heq : eucTwoToProd =
      (@MeasurableEquiv.finTwoArrow ℝ _) ∘ (@WithLp.ofLp 2 (Fin 2 → ℝ)) := by
    ext x <;> rfl
  rw [heq]
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma setIntegral_planarEucSet_eq (s : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    ∫ x in planarEucSet s, f (eucTwoToProd x) = ∫ pt in s, f pt :=
  measurePreserving_eucTwoToProd.setIntegral_preimage_emb
    eucTwoEquivProd.toHomeomorph.toMeasurableEquiv.measurableEmbedding f s

private lemma setIntegral_image_eucTwoToProd_eq (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f : ℝ × ℝ → ℝ) :
    ∫ pt in eucTwoToProd '' A, f pt = ∫ x in A, f (eucTwoToProd x) := by
  have hpre : planarEucSet (eucTwoToProd '' A) = A := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
      have : y = x := by
        simpa [prodToEucTwo_eucTwoToProd] using congrArg prodToEucTwo hyx
      exact this ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [← setIntegral_planarEucSet_eq, hpre]

private lemma setIntegral_union_le_of_nonneg {s t : Set (ℝ × ℝ)} (hs_m : MeasurableSet s)
    (ht_m : MeasurableSet t) {f : ℝ × ℝ → ℝ} (hf_nn : ∀ pt, 0 ≤ f pt)
    (hs_int : IntegrableOn f s) (ht_int : IntegrableOn f t) :
    ∫ pt in s ∪ t, f pt ≤ (∫ pt in s, f pt) + ∫ pt in t, f pt := by
  rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right (ht_m.diff hs_m)
    hs_int (ht_int.mono_set Set.sdiff_subset)]
  exact add_le_add_right
    (setIntegral_mono_set ht_int (ae_of_all _ hf_nn) (Eventually.of_forall Set.sdiff_subset)) _

private lemma hasDerivAt_fst_planar {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x y : ℝ) :
    HasDerivAt (fun s ↦ g (s, y)) (planarPartialX g x y) x := by
  rw [planarPartialX_def]
  exact ((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide) x).hasDerivAt

private lemma hasDerivAt_snd_planar {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x y : ℝ) :
    HasDerivAt (fun t ↦ g (x, t)) (planarPartialY g x y) y := by
  rw [planarPartialY_def]
  exact ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) y).hasDerivAt

private lemma fderiv_comp_euc_basis {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    fderiv ℝ (g ∘ eucTwoToProd) x (b 0) = planarPartialX g (x 0) (x 1) ∧
      fderiv ℝ (g ∘ eucTwoToProd) x (b 1) = planarPartialY g (x 0) (x 1) := by
  intro b
  have hcd := hg.comp eucTwoEquivProd.contDiff
  have hfd0 : HasFDerivAt (g ∘ eucTwoToProd) (fderiv ℝ (g ∘ eucTwoToProd) x)
      (prodToEucTwo (x 0, x 1)) :=
    (prodToEucTwo_eucTwoToProd x) ▸ (hcd.differentiable (by decide) x).hasFDerivAt
  have hγ : ∀ (i : Fin 2) (v : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ),
      HasDerivAt γ v t → (∀ k, prodToEucTwo v k = b i k) →
      HasDerivAt (fun s ↦ prodToEucTwo (γ s)) (b i) t := fun i v γ t h1 hk ↦
    (eucTwoEquivProd.symm.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv
      (by ext k; simpa [prodToEucTwo_def] using hk k)
  constructor
  · exact (hfd0.comp_hasDerivAt (x 0) (hγ 0 (1, 0) (fun s ↦ (s, x 1)) (x 0)
      ((hasDerivAt_id (x 0)).prodMk (hasDerivAt_const (x 0) (x 1)))
      (fun k ↦ by
        fin_cases k <;> simp [prodToEucTwo_def, b, EuclideanSpace.basisFun_apply]))).unique
      (hasDerivAt_fst_planar hg (x 0) (x 1))
  · exact (hfd0.comp_hasDerivAt (x 1) (hγ 1 (0, 1) (fun t ↦ (x 0, t)) (x 1)
      ((hasDerivAt_const (x 1) (x 0)).prodMk (hasDerivAt_id (x 1)))
      (fun k ↦ by
        fin_cases k <;> simp [prodToEucTwo_def, b, EuclideanSpace.basisFun_apply]))).unique
      (hasDerivAt_snd_planar hg (x 0) (x 1))

private lemma hessian_comp_euc_basis {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let w := g ∘ eucTwoToProd
    fderiv ℝ (fun y ↦ fderiv ℝ w y (b 0)) x (b 0) = planarIteratedPartial 2 0 g (x 0) (x 1) ∧
      fderiv ℝ (fun y ↦ fderiv ℝ w y (b 0)) x (b 1) = planarIteratedPartial 1 1 g (x 0) (x 1) ∧
      fderiv ℝ (fun y ↦ fderiv ℝ w y (b 1)) x (b 0) = planarIteratedPartial 1 1 g (x 0) (x 1) ∧
      fderiv ℝ (fun y ↦ fderiv ℝ w y (b 1)) x (b 1) =
        planarIteratedPartial 0 2 g (x 0) (x 1) := by
  intro b w
  have hw0 : (fun y ↦ fderiv ℝ w y (b 0)) =
      (fun p : ℝ × ℝ ↦ planarIteratedPartial 1 0 g p.1 p.2) ∘ eucTwoToProd :=
    funext fun y ↦ (fderiv_comp_euc_basis hg y).1.trans (by simp [eucTwoToProd_def])
  have hw1 : (fun y ↦ fderiv ℝ w y (b 1)) =
      (fun p : ℝ × ℝ ↦ planarIteratedPartial 0 1 g p.1 p.2) ∘ eucTwoToProd :=
    funext fun y ↦ (fderiv_comp_euc_basis hg y).2.trans (by simp [eucTwoToProd_def])
  obtain ⟨h00, h10⟩ := fderiv_comp_euc_basis (contDiff_planarIteratedPartial hg 1 0) x
  obtain ⟨h01, h11⟩ := fderiv_comp_euc_basis (contDiff_planarIteratedPartial hg 0 1) x
  rw [hw0, hw1]
  exact ⟨h00.trans (planarIteratedPartial_succ_left hg 1 0 (x 0) (x 1)).symm,
    h10.trans (planarIteratedPartial_succ_right hg 1 0 (x 0) (x 1)).symm,
    h01.trans (planarIteratedPartial_succ_left hg 0 1 (x 0) (x 1)).symm,
    h11.trans (planarIteratedPartial_succ_right hg 0 1 (x 0) (x 1)).symm⟩

private lemma laplacian_comp_euc_eq {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (g ∘ eucTwoToProd) x = planarLaplacian g (eucTwoToProd x) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := g ∘ eucTwoToProd
  have hcd : ContDiff ℝ (⊤ : ℕ∞) w := hg.comp eucTwoEquivProd.contDiff
  change Δ w x = planarLaplacian g (eucTwoToProd x)
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis w b) x, Fin.sum_univ_two,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, planarLaplacian_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have heval : ∀ v : EuclideanSpace ℝ (Fin 2),
      ((fderiv ℝ (fderiv ℝ w) x) v) v = fderiv ℝ (fun y ↦ fderiv ℝ w y v) x v := fun v ↦
    (DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      (((hcd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
        (by decide) x).hasFDerivAt)).fderiv v).symm
  obtain ⟨h00, -, -, h11⟩ := hessian_comp_euc_basis hg x
  rw [heval (b 0), heval (b 1), h00, h11, eucTwoToProd_def]


private lemma planarIteratedPartial_comp_sdb {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (α₁ α₂ β₁ β₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (fun p ↦ planarIteratedPartial β₁ β₂ g p.1 p.2) x y =
      planarIteratedPartial (β₁ + α₁) (β₂ + α₂) g x y := by
  induction α₁ generalizing x y with
  | zero =>
      rw [Nat.add_zero]
      induction α₂ generalizing x y with
      | zero => simp
      | succ α₂ ih₂ =>
          rw [planarIteratedPartial_succ_right (contDiff_planarIteratedPartial hg β₁ β₂) 0 α₂ x y,
            show planarPartialY (fun p ↦ planarIteratedPartial 0 α₂
                (fun q ↦ planarIteratedPartial β₁ β₂ g q.1 q.2) p.1 p.2) x y =
              planarPartialY (fun p ↦ planarIteratedPartial β₁ (β₂ + α₂) g p.1 p.2) x y from
              congrArg (fun h ↦ planarPartialY h x y) (funext fun p ↦ ih₂ p.1 p.2),
            ← planarIteratedPartial_succ_right hg β₁ (β₂ + α₂) x y, Nat.add_assoc]
  | succ α₁ ih₁ =>
      rw [planarIteratedPartial_succ_left (contDiff_planarIteratedPartial hg β₁ β₂) α₁ α₂ x y,
        show planarPartialX (fun p ↦ planarIteratedPartial α₁ α₂
            (fun q ↦ planarIteratedPartial β₁ β₂ g q.1 q.2) p.1 p.2) x y =
          planarPartialX (fun p ↦ planarIteratedPartial (β₁ + α₁) (β₂ + α₂) g p.1 p.2) x y from
          congrArg (fun h ↦ planarPartialX h x y) (funext fun p ↦ ih₁ p.1 p.2),
        ← planarIteratedPartial_succ_left hg (β₁ + α₁) (β₂ + α₂) x y, Nat.add_assoc]

private lemma planarIteratedPartial_planarLaplacian_sdb {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (α₁ α₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (planarLaplacian g) x y =
      planarLaplacian (fun p ↦ planarIteratedPartial α₁ α₂ g p.1 p.2) (x, y) := by
  have h1 : planarLaplacian g = fun p : ℝ × ℝ ↦
      planarIteratedPartial 2 0 g p.1 p.2 + planarIteratedPartial 0 2 g p.1 p.2 :=
    funext fun p ↦ planarLaplacian_def g p
  rw [h1, planarIteratedPartial_fun_add (contDiff_planarIteratedPartial hg 2 0)
    (contDiff_planarIteratedPartial hg 0 2) α₁ α₂ x y, planarLaplacian_def,
    planarIteratedPartial_comp_sdb hg α₁ α₂ 2 0 x y,
    planarIteratedPartial_comp_sdb hg α₁ α₂ 0 2 x y,
    planarIteratedPartial_comp_sdb hg 2 0 α₁ α₂ x y,
    planarIteratedPartial_comp_sdb hg 0 2 α₁ α₂ x y]
  simp only [Nat.add_comm 2 α₁, Nat.add_comm 2 α₂, Nat.zero_add, Nat.add_zero]

private lemma continuous_finsetSum_sdb {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun p ↦ ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_sq_sum_le_sdb {S : Set (ℝ × ℝ)} {ι : Type*} (t : Finset ι)
    (hS : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) {g : ι → ℝ × ℝ → ℝ}
    (hg_cont : ∀ i ∈ t, Continuous (g i)) :
    ∫ p in S, (∑ i ∈ t, g i p) ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ t, ∫ p in S, g i p ^ 2 := by
  have hmono := setIntegral_mono_on
    (integrableOn_sq_sdb hS_bdd (continuous_finsetSum_sdb t hg_cont))
    (cont_integrableOn_of_isBounded hS_bdd
      (continuous_const.mul (continuous_finsetSum_sdb t fun i hi ↦ (hg_cont i hi).pow 2)))
    hS fun p _ ↦ sq_sum_le_card_mul_sum_sq (s := t) (f := fun i ↦ g i p)
  have hint : ∀ i ∈ t, IntegrableOn (fun p ↦ g i p ^ 2) S := fun i hi ↦
    integrableOn_sq_sdb hS_bdd (hg_cont i hi)
  have hcm : ∫ p in S, ((t.card : ℝ) * ∑ i ∈ t, g i p ^ 2) =
      (t.card : ℝ) * ∑ i ∈ t, ∫ p in S, g i p ^ 2 := by
    rw [integral_const_mul, MeasureTheory.integral_finsetSum t hint]
  exact hcm ▸ hmono

private lemma integral_sq_nonneg_sdb {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} :
    0 ≤ ∫ p in S, f p ^ 2 := by
  by_cases h : IntegrableOn (fun p ↦ f p ^ 2) S
  · exact integral_nonneg fun _ ↦ sq_nonneg _
  · rw [integral_undef h]

private def multiIdxFinset (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun p ↦ p.1 + p.2 ≤ k)

private lemma sum_multiIdxFinset_eq (k : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ multiIdxFinset k, f p.1 p.2 =
      ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁), f α₁ α₂ := by
  rw [multiIdxFinset, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun α₁ hα₁ ↦ ?_
  have hα₁_le : α₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα₁)
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext α₂; simp only [Finset.mem_filter, Finset.mem_range]; omega)
    fun _ _ ↦ rfl

private lemma collar_double_sum_nonneg (d : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ m q, 0 ≤ f m q) :
    0 ≤ ∑ m ∈ Finset.range (d + 1), ∑ q ∈ Finset.range (d + 1 - m), f m q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _

private lemma collar_single_le_double_sum {d m q : ℕ} (hmq : m + q ≤ d) {f : ℕ → ℕ → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) :
    f m q ≤ ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1 - a), f a b :=
  (Finset.single_le_sum (f := fun b ↦ f m b) (fun b _ ↦ hf m b)
    (Finset.mem_range.mpr (by omega))).trans
    (Finset.single_le_sum (f := fun a ↦ ∑ b ∈ Finset.range (d + 1 - a), f a b)
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hf a b) (Finset.mem_range.mpr (by omega)))

private lemma collar_double_sum_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : ℕ → ℕ → ℝ}
    (hf : ∀ m q, 0 ≤ f m q) :
    ∑ m ∈ Finset.range (d₁ + 1), ∑ q ∈ Finset.range (d₁ + 1 - m), f m q ≤
      ∑ m ∈ Finset.range (d₂ + 1), ∑ q ∈ Finset.range (d₂ + 1 - m), f m q :=
  (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega)) (fun _ _ _ ↦ hf _ _)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _))

private lemma setIntegral_sq_le_of_abs_sum_multiIdx {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) (k : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {g : ℕ → ℕ → ℝ × ℝ → ℝ} (hg : ∀ a b, Continuous (g a b)) {C : ℝ} (_hC : 0 ≤ C)
    (hpt : ∀ p ∈ S, |f p| ≤
      C * ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a), |g a b p|) :
    ∫ p in S, f p ^ 2 ≤
      C ^ 2 * max ((multiIdxFinset k).card : ℝ) 1 *
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a), ∫ p in S, g a b p ^ 2 := by
  let N_c : ℝ := (multiIdxFinset k).card
  have hpt_sq : ∀ p ∈ S, f p ^ 2 ≤
      C ^ 2 * N_c * ∑ α ∈ multiIdxFinset k, g α.1 α.2 p ^ 2 := fun p hp ↦ by
    have habs := hpt p hp
    rw [← sum_multiIdxFinset_eq k] at habs
    have hsq1 : f p ^ 2 ≤ (C * ∑ α ∈ multiIdxFinset k, |g α.1 α.2 p|) ^ 2 := by
      rw [← sq_abs (f p)]; exact sq_le_sq' (by linarith [abs_nonneg (f p)]) habs
    have hcs := sq_sum_le_card_mul_sum_sq (s := multiIdxFinset k) (f := fun α ↦ |g α.1 α.2 p|)
    simp only [sq_abs] at hcs
    calc f p ^ 2 ≤ C ^ 2 * (∑ α ∈ multiIdxFinset k, |g α.1 α.2 p|) ^ 2 := by nlinarith [hsq1]
      _ ≤ C ^ 2 * (N_c * ∑ α ∈ multiIdxFinset k, g α.1 α.2 p ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg C)
      _ = _ := by ring
  have hR_cont : Continuous (fun p ↦ C ^ 2 * N_c * ∑ α ∈ multiIdxFinset k, g α.1 α.2 p ^ 2) :=
    continuous_const.mul (continuous_finsetSum_sdb _ fun α _ ↦ (hg α.1 α.2).pow 2)
  have hmono := setIntegral_mono_on (integrableOn_sq_sdb hS_bdd hf)
    (cont_integrableOn_of_isBounded hS_bdd hR_cont) hS hpt_sq
  have hint : ∀ α ∈ multiIdxFinset k, IntegrableOn (fun p ↦ g α.1 α.2 p ^ 2) S := fun α _ ↦
    integrableOn_sq_sdb hS_bdd (hg α.1 α.2)
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ hint,
    sum_multiIdxFinset_eq k (fun a b ↦ ∫ p in S, g a b p ^ 2)] at hmono
  have hsum_nn := collar_double_sum_nonneg k (fun a b ↦ ∫ p in S, g a b p ^ 2)
    (fun _ _ ↦ integral_sq_nonneg_sdb)
  exact hmono.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg C)) hsum_nn)


private lemma eucBall_image_measurable_sdb (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    MeasurableSet (eucTwoToProd '' ball x₀ r) := by
  have heq : eucTwoToProd '' ball x₀ r = eucTwoEquivProd.symm ⁻¹' ball x₀ r := by
    ext p; constructor
    · rintro ⟨x, hx, rfl⟩
      change prodToEucTwo (eucTwoToProd x) ∈ ball x₀ r
      rw [prodToEucTwo_eucTwoToProd]; exact hx
    · intro hp; exact ⟨eucTwoEquivProd.symm p, hp, eucTwoToProd_prodToEucTwo p⟩
  rw [heq]; exact measurableSet_ball.preimage eucTwoEquivProd.symm.continuous.measurable

private lemma setIntegral_iUnion_fin_le_sum_sdb {N : ℕ} {A : Fin N → Set (ℝ × ℝ)}
    (hAm : ∀ i, MeasurableSet (A i)) (hAb : ∀ i, Bornology.IsBounded (A i))
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hf_nn : ∀ pt, 0 ≤ f pt) :
    ∫ pt in ⋃ i : Fin N, A i, f pt ≤ ∑ i : Fin N, ∫ pt in A i, f pt := by
  have hgen : ∀ s : Finset (Fin N),
      ∫ pt in ⋃ i ∈ s, A i, f pt ≤ ∑ i ∈ s, ∫ pt in A i, f pt := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
        have hbt : Bornology.IsBounded (⋃ j ∈ t, A j) :=
          (Bornology.isBounded_biUnion (Finset.finite_toSet t)).mpr fun j _ ↦ hAb j
        have hu := setIntegral_union_le_of_nonneg (hAm i)
          (Finset.measurableSet_biUnion t fun j _ ↦ hAm j) hf_nn
          (cont_integrableOn_of_isBounded (hAb i) hf)
          (cont_integrableOn_of_isBounded hbt hf)
        linarith only [hu, ih]
  simpa using hgen Finset.univ

private lemma ball_hessian_partial_bound_sdb {Ω : Set (ℝ × ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (γ₁ γ₂ : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2)) {r Ch2 : ℝ} (hr : 0 < r)
    (hCh2 : 0 ≤ Ch2) (hsub : closedBall x₀ (2 * r) ⊆ planarEucSet Ω)
    (hh2 : ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) {R ρ : ℝ}, 0 < R → 0 < ρ →
      ∀ {U : Set (EuclideanSpace ℝ (Fin 2))}, IsOpen U → closedBall x₀ (R + ρ) ⊆ U →
        ∀ {w : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) w U →
          ∫ x in ball x₀ R, ∑ i : Fin 2, ∑ j : Fin 2,
              (fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin 2) ℝ j)) x
                (EuclideanSpace.basisFun (Fin 2) ℝ i)) ^ 2 ≤
            Ch2 * ((∫ x in ball x₀ (R + ρ), Δ w x ^ 2) +
              ρ⁻¹ ^ 4 * ∫ x in ball x₀ (R + ρ), w x ^ 2)) :
    ∫ pt in eucTwoToProd '' ball x₀ r,
        (planarIteratedPartial (γ₁ + 2) γ₂ v pt.1 pt.2 ^ 2 +
          planarIteratedPartial (γ₁ + 1) (γ₂ + 1) v pt.1 pt.2 ^ 2 +
          planarIteratedPartial γ₁ (γ₂ + 2) v pt.1 pt.2 ^ 2) ≤
      Ch2 * ((∫ pt in Ω, planarIteratedPartial γ₁ γ₂ (planarLaplacian v) pt.1 pt.2 ^ 2) +
        r⁻¹ ^ 4 * ∫ pt in Ω, planarIteratedPartial γ₁ γ₂ v pt.1 pt.2 ^ 2) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ planarIteratedPartial γ₁ γ₂ v p.1 p.2
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_planarIteratedPartial hv γ₁ γ₂
  let wE : EuclideanSpace ℝ (Fin 2) → ℝ := g ∘ eucTwoToProd
  have hwE_cd : ContDiff ℝ (⊤ : ℕ∞) wE := hg_cd.comp eucTwoEquivProd.contDiff
  have hsub' : closedBall x₀ (r + r) ⊆ planarEucSet Ω := by simpa only [two_mul] using hsub
  have hH2 := hh2 x₀ hr hr (hΩ_open.preimage eucTwoEquivProd.continuous) hsub' hwE_cd.contDiffOn
  have hB_eq : eucTwoToProd '' ball x₀ (r + r) ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩; exact hsub' (ball_subset_closedBall hx)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hL_eq : ∫ pt in eucTwoToProd '' ball x₀ r,
        (planarIteratedPartial (γ₁ + 2) γ₂ v pt.1 pt.2 ^ 2 +
          planarIteratedPartial (γ₁ + 1) (γ₂ + 1) v pt.1 pt.2 ^ 2 +
          planarIteratedPartial γ₁ (γ₂ + 2) v pt.1 pt.2 ^ 2) ≤
      ∫ x in ball x₀ r, ∑ a : Fin 2, ∑ b : Fin 2,
        (fderiv ℝ (fun y ↦ fderiv ℝ wE y (e b)) x (e a)) ^ 2 := by
    have ht_cont : ∀ a b : Fin 2, Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (fderiv ℝ (fun y ↦ fderiv ℝ wE y (e b)) x (e a)) ^ 2) := fun a b ↦ by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ wE y (e b)) :=
        (ContinuousLinearMap.apply ℝ ℝ (e b)).contDiff.comp (hwE_cd.fderiv_right (by simp))
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ wE y (e b)) x (e a)) :=
        (ContinuousLinearMap.apply ℝ ℝ (e a)).contDiff.comp (h1.fderiv_right (by simp))
      exact h2.continuous.pow 2
    have hR_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∑ a : Fin 2, ∑ b : Fin 2, (fderiv ℝ (fun y ↦ fderiv ℝ wE y (e b)) x (e a)) ^ 2) := by
      simp only [Fin.sum_univ_two]
      exact ((ht_cont 0 0).add (ht_cont 0 1)).add ((ht_cont 1 0).add (ht_cont 1 1))
    rw [setIntegral_image_eucTwoToProd_eq]
    refine setIntegral_mono_on
      (((((contDiff_planarIteratedPartial hv (γ₁ + 2) γ₂).continuous.comp
          eucTwoEquivProd.continuous |>.pow 2).add
        ((contDiff_planarIteratedPartial hv (γ₁ + 1) (γ₂ + 1)).continuous.comp
          eucTwoEquivProd.continuous |>.pow 2)).add
        ((contDiff_planarIteratedPartial hv γ₁ (γ₂ + 2)).continuous.comp
          eucTwoEquivProd.continuous |>.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ r) |>.mono_set ball_subset_closedBall)
      (hR_cont.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r) |>.mono_set
        ball_subset_closedBall)
      measurableSet_ball fun x _ ↦ ?_
    obtain ⟨h00, h10, -, h11⟩ := hessian_comp_euc_basis hg_cd x
    have h00' : planarIteratedPartial 2 0 g (x 0) (x 1) =
        planarIteratedPartial (γ₁ + 2) γ₂ v (x 0) (x 1) :=
      (planarIteratedPartial_comp_sdb hv 2 0 γ₁ γ₂ (x 0) (x 1)).trans
        (by rw [Nat.add_comm γ₁ 2, Nat.add_zero])
    have h10' : planarIteratedPartial 1 1 g (x 0) (x 1) =
        planarIteratedPartial (γ₁ + 1) (γ₂ + 1) v (x 0) (x 1) :=
      planarIteratedPartial_comp_sdb hv 1 1 γ₁ γ₂ (x 0) (x 1)
    have h11' : planarIteratedPartial 0 2 g (x 0) (x 1) =
        planarIteratedPartial γ₁ (γ₂ + 2) v (x 0) (x 1) :=
      (planarIteratedPartial_comp_sdb hv 0 2 γ₁ γ₂ (x 0) (x 1)).trans
        (by rw [Nat.add_zero, Nat.add_comm γ₂ 2])
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [e]
    rw [h00, h10, h11, h00', h10', h11', eucTwoToProd_def]
    linarith only [sq_nonneg (fderiv ℝ (fun y ↦ fderiv ℝ wE y (e 1)) x (e 0))]
  have hR1 : ∫ x in ball x₀ (r + r), (Δ wE x) ^ 2 ≤
      ∫ pt in Ω, planarIteratedPartial γ₁ γ₂ (planarLaplacian v) pt.1 pt.2 ^ 2 := by
    have hlap_eq : ∫ x in ball x₀ (r + r), (Δ wE x) ^ 2 =
        ∫ pt in eucTwoToProd '' ball x₀ (r + r),
          planarIteratedPartial γ₁ γ₂ (planarLaplacian v) pt.1 pt.2 ^ 2 := by
      rw [setIntegral_image_eucTwoToProd_eq]
      refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
      rw [laplacian_comp_euc_eq hg_cd x,
        ← planarIteratedPartial_planarLaplacian_sdb hv γ₁ γ₂ (eucTwoToProd x).1
          (eucTwoToProd x).2]
    rw [hlap_eq]
    exact setIntegral_mono_set (integrableOn_sq_sdb hΩ_bdd
        (contDiff_planarIteratedPartial (contDiff_planarLaplacian hv) γ₁ γ₂).continuous)
      (ae_of_all _ fun _ ↦ sq_nonneg _) hB_eq.eventuallySubset
  have hR2 : ∫ x in ball x₀ (r + r), (wE x) ^ 2 ≤
      ∫ pt in Ω, planarIteratedPartial γ₁ γ₂ v pt.1 pt.2 ^ 2 := by
    have himg := setIntegral_image_eucTwoToProd_eq (ball x₀ (r + r)) (fun pt ↦ g pt ^ 2)
    have hsub := setIntegral_mono_set (integrableOn_sq_sdb hΩ_bdd hg_cd.continuous)
      (ae_of_all _ fun _ ↦ sq_nonneg _) hB_eq.eventuallySubset
    exact himg.symm.trans_le hsub
  have hr4 : 0 ≤ r⁻¹ ^ 4 := by positivity
  exact (hL_eq.trans hH2).trans
    (mul_le_mul_of_nonneg_left (add_le_add hR1 (mul_le_mul_of_nonneg_left hR2 hr4)) hCh2)

private lemma exists_planar_order_succ_dirichlet_step {Ω : Set (ℝ × ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ} (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) (d : ℕ) :
    ∃ C > 0, ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → SatisfiesPlanarDirichletBC Ω v →
      (∑ α₁ ∈ Finset.range (d + 3), ∑ α₂ ∈ Finset.range (d + 3 - α₁),
        ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2) ≤
      C * ((∑ α₁ ∈ Finset.range (d + 2), ∑ α₂ ∈ Finset.range (d + 2 - α₁),
          ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2) +
        ∑ β₁ ∈ Finset.range (d + 1), ∑ β₂ ∈ Finset.range (d + 1 - β₁),
          ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2) := by
  let ψ := boundaryCollarMap2D X Y
  have hcol' := isAnalyticCollarExtension2D_iff.mp hcol
  have hchart := isBoundaryCollarChart2D_iff.mp hcol'.1
  have hρ₀ : 0 < ρ₀ := hchart.2.1
  have hψ_cd := contDiff_boundaryCollarMap2D hchart.2.2.2.2.1 hchart.2.2.2.2.2.1
  let Q₁ : Set (ℝ × ℝ) := Ioo 0 (ρ₀ / 3) ×ˢ Ico 0 L
  have hQ₁_m : MeasurableSet Q₁ := measurableSet_Ioo.prod measurableSet_Ico
  have hQ₁_bdd : Bornology.IsBounded Q₁ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 ρ₀ ×ˢ Icc 0 L)).isBounded.subset
      (Set.prod_mono (fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans (by linarith)⟩) Ico_subset_Icc_self)
  have hQ₁_col : Ioo 0 (ρ₀ / 3) ⊆ Icc (-ρ₀) ρ₀ := fun _ hx ↦
    ⟨by linarith [hx.1, hρ₀], by linarith [hx.2, hρ₀]⟩
  have hψQ₁_sub : ψ '' Q₁ ⊆ Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact hchart.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, ⟨⟨hp.1.1, hp.1.2.le.trans (by linarith)⟩, hp.2⟩,
      rfl⟩
  have hψQ₁_m : MeasurableSet (ψ '' Q₁) := hQ₁_m.image_of_continuousOn_injOn
    hψ_cd.continuous.continuousOn (hcol'.2.2.2.2.1.mono (Set.prod_mono hQ₁_col Subset.rfl))
  obtain ⟨N, x₀, r, hr_pos, hr_sub, hcov⟩ :=
    exists_interior_ball_cover_union_collar hΩ_open hΩ_bdd hcol
      (by positivity : 0 < ρ₀ / 3) (by linarith : ρ₀ / 3 < ρ₀)
  obtain ⟨Ccol, _, hstrip⟩ := exists_collar_strip_higher_order_bound hΩ_bdd hcol d
  obtain ⟨Cinv, hCinv, hinv⟩ := exists_collar_chain_inverse_bound hchart.1
    hchart.2.2.2.2.1 hchart.2.2.2.2.2.1 hchart.2.2.2.2.2.2.2.1 hchart.2.2.2.2.2.2.2.2.1
    hchart.2.2.2.2.2.2.2.2.2.1 (a := 0) (b := ρ₀ / 3)
    (fun ρ hρ θ ↦ by
      linarith [(hcol'.2.2.1 ρ ⟨by linarith [hρ.1, hρ₀], by linarith [hρ.2, hρ₀]⟩ θ).1])
    (d + 2)
  obtain ⟨Ch2, hCh2_nn, hh2⟩ := _root_.TauCeti.PDE.exists_setIntegral_hessian_sq_le_laplacian 2
  let N_idx : ℕ := (multiIdxFinset (d + 2)).card
  let invR4 : ℝ := ∑ i : Fin N, (r i)⁻¹ ^ 4
  let C_ball : ℝ := (N_idx : ℝ) * ((Ch2 + 1) * ((N : ℝ) + invR4 + 1)) + 1
  let C_col : ℝ := (3 / 2 : ℝ) * Cinv ^ 2 * max (N_idx : ℝ) 1 * Ccol
  refine ⟨N_idx * (C_col + C_ball + 1) + 1, by positivity, fun v hv hbc ↦ ?_⟩
  let E_rhs : ℝ := (∑ α₁ ∈ Finset.range (d + 2), ∑ α₂ ∈ Finset.range (d + 2 - α₁),
      ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2) +
    ∑ β₁ ∈ Finset.range (d + 1), ∑ β₂ ∈ Finset.range (d + 1 - β₁),
      ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2
  have hEv_nn : 0 ≤ ∑ α₁ ∈ Finset.range (d + 2), ∑ α₂ ∈ Finset.range (d + 2 - α₁),
      ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2 :=
    collar_double_sum_nonneg (d + 1) _ fun _ _ ↦ integral_sq_nonneg_sdb
  have hElap_nn : 0 ≤ ∑ β₁ ∈ Finset.range (d + 1), ∑ β₂ ∈ Finset.range (d + 1 - β₁),
      ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2 :=
    collar_double_sum_nonneg d _ fun _ _ ↦ integral_sq_nonneg_sdb
  have hErhs_nn : 0 ≤ E_rhs := add_nonneg hEv_nn hElap_nn
  have hstrip_v := hstrip v hv hbc
  have hcollar_α : ∀ α₁ α₂ : ℕ, α₁ + α₂ ≤ d + 2 →
      ∫ pt in ψ '' Q₁, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2 ≤ C_col * E_rhs :=
    fun α₁ α₂ hα ↦ by
      have hg_cont : Continuous (fun p ↦ planarIteratedPartial α₁ α₂ v (ψ p).1 (ψ p).2 ^ 2) :=
        ((contDiff_planarIteratedPartial hv α₁ α₂).continuous.comp hψ_cd.continuous).pow 2
      have hle_col := setIntegral_collar_image_le (hchart.2.2.2.2.1.of_le (by simp))
        (hchart.2.2.2.2.2.1.of_le (by simp)) hchart.2.2.2.2.2.2.2.2.2.1
        measurableSet_Ioo measurableSet_Ico
        (hcol'.2.2.2.2.1.mono (Set.prod_mono hQ₁_col Subset.rfl))
        (fun p hp ↦ by linarith [(hcol'.2.2.1 p.1 (hQ₁_col hp.1) p.2).1])
        (fun p hp ↦ (hcol'.2.2.1 p.1 (hQ₁_col hp.1) p.2).2)
        (g := fun pt ↦ planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2)
        (fun _ _ ↦ sq_nonneg _) (cont_integrableOn_of_isBounded hQ₁_bdd hg_cont)
      have hsq := setIntegral_sq_le_of_abs_sum_multiIdx hQ₁_m hQ₁_bdd (d + 2)
        ((contDiff_planarIteratedPartial hv α₁ α₂).continuous.comp hψ_cd.continuous)
        (fun a b ↦ (contDiff_planarIteratedPartial (hv.comp hψ_cd) a b).continuous) hCinv.le
        fun (p : ℝ × ℝ) (hp : p ∈ Q₁) ↦ hinv v hv α₁ α₂ hα p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2
      have h2 : Cinv ^ 2 * max (N_idx : ℝ) 1 * ∑ m ∈ Finset.range (d + 3),
            ∑ q ∈ Finset.range (d + 3 - m),
              ∫ p in Q₁, planarIteratedPartial m q (v ∘ ψ) p.1 p.2 ^ 2 ≤
          Cinv ^ 2 * max (N_idx : ℝ) 1 * (Ccol * E_rhs) :=
        mul_le_mul_of_nonneg_left hstrip_v (by positivity)
      exact hle_col.trans ((mul_le_mul_of_nonneg_left (hsq.trans h2) (by positivity)).trans_eq
        (by dsimp [C_col]; ring))
  have hBi_sub : ∀ i : Fin N, eucTwoToProd '' ball (x₀ i) (r i) ⊆ Ω := fun i _ ⟨x, hx, hxq⟩ ↦
    hxq ▸ hr_sub i (ball_subset_closedBall (ball_subset_ball (by linarith [hr_pos i]) hx))
  have hball_triple : ∀ γ₁ γ₂ : ℕ, γ₁ + γ₂ ≤ d → ∀ i : Fin N,
      ∫ pt in eucTwoToProd '' ball (x₀ i) (r i),
          (planarIteratedPartial (γ₁ + 2) γ₂ v pt.1 pt.2 ^ 2 +
            planarIteratedPartial (γ₁ + 1) (γ₂ + 1) v pt.1 pt.2 ^ 2 +
            planarIteratedPartial γ₁ (γ₂ + 2) v pt.1 pt.2 ^ 2) ≤
        (Ch2 + 1) * (1 + (r i)⁻¹ ^ 4) * E_rhs := fun γ₁ γ₂ hγ i ↦ by
    have hhess := ball_hessian_partial_bound_sdb hΩ_open hΩ_bdd hv γ₁ γ₂ (x₀ i) (hr_pos i)
      hCh2_nn (hr_sub i) hh2
    have hlap_le : ∫ pt in Ω, planarIteratedPartial γ₁ γ₂ (planarLaplacian v) pt.1 pt.2 ^ 2 ≤
        E_rhs :=
      (collar_single_le_double_sum (d := d) hγ
        (f := fun a b ↦ ∫ pt in Ω, planarIteratedPartial a b (planarLaplacian v) pt.1 pt.2 ^ 2)
        fun _ _ ↦ integral_sq_nonneg_sdb).trans (le_add_of_nonneg_left hEv_nn)
    have hv_le : ∫ pt in Ω, planarIteratedPartial γ₁ γ₂ v pt.1 pt.2 ^ 2 ≤ E_rhs :=
      (collar_single_le_double_sum (d := d + 1) (by omega)
        (f := fun a b ↦ ∫ pt in Ω, planarIteratedPartial a b v pt.1 pt.2 ^ 2)
        fun _ _ ↦ integral_sq_nonneg_sdb).trans (le_add_of_nonneg_right hElap_nn)
    have hri : 0 ≤ (r i)⁻¹ ^ 4 := by positivity
    have hadd : (∫ pt in Ω, planarIteratedPartial γ₁ γ₂ (planarLaplacian v) pt.1 pt.2 ^ 2) +
          (r i)⁻¹ ^ 4 * ∫ pt in Ω, planarIteratedPartial γ₁ γ₂ v pt.1 pt.2 ^ 2 ≤
        (1 + (r i)⁻¹ ^ 4) * E_rhs := by
      have hmul := mul_le_mul_of_nonneg_left hv_le hri
      linarith only [hlap_le, hmul]
    have _hr1 : 0 ≤ 1 + (r i)⁻¹ ^ 4 := by linarith only [hri]
    have hCh1 : Ch2 ≤ Ch2 + 1 := le_add_of_nonneg_right zero_le_one
    exact hhess.trans ((mul_le_mul hCh1 hadd
      (add_nonneg integral_sq_nonneg_sdb (mul_nonneg hri integral_sq_nonneg_sdb))
      (by positivity)).trans_eq (by ring))
  have hball_α : ∀ α₁ α₂ : ℕ, α₁ + α₂ ≤ d + 2 → ∀ i : Fin N,
      ∫ pt in eucTwoToProd '' ball (x₀ i) (r i), planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2 ≤
        (Ch2 + 1) * (1 + (r i)⁻¹ ^ 4) * E_rhs := fun α₁ α₂ hα i ↦ by
    have hBi_bdd := hΩ_bdd.subset (hBi_sub i)
    by_cases hlow : α₁ + α₂ ≤ d + 1
    · have hsub := setIntegral_mono_set (integrableOn_sq_sdb hΩ_bdd
          (contDiff_planarIteratedPartial hv α₁ α₂).continuous)
        (ae_of_all _ fun _ ↦ sq_nonneg _) (hBi_sub i).eventuallySubset
      have hle_sum : ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2 ≤ E_rhs :=
        (collar_single_le_double_sum (d := d + 1) hlow
          (f := fun a b ↦ ∫ pt in Ω, planarIteratedPartial a b v pt.1 pt.2 ^ 2)
          fun _ _ ↦ integral_sq_nonneg_sdb).trans (le_add_of_nonneg_right hElap_nn)
      have hri : 0 ≤ (r i)⁻¹ ^ 4 := by positivity
      have hC1 : (1 : ℝ) ≤ (Ch2 + 1) * (1 + (r i)⁻¹ ^ 4) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      exact hsub.trans (hle_sum.trans (le_mul_of_one_le_left hErhs_nn hC1))
    · have htop : α₁ + α₂ = d + 2 := by omega
      have hcases : (2 ≤ α₁) ∨ (1 ≤ α₁ ∧ 1 ≤ α₂) ∨ (2 ≤ α₂) := by omega
      have hb_triple : ∀ γ₁ γ₂ : ℕ,
          (∀ pt : ℝ × ℝ, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2 ≤
            planarIteratedPartial (γ₁ + 2) γ₂ v pt.1 pt.2 ^ 2 +
              planarIteratedPartial (γ₁ + 1) (γ₂ + 1) v pt.1 pt.2 ^ 2 +
              planarIteratedPartial γ₁ (γ₂ + 2) v pt.1 pt.2 ^ 2) →
          γ₁ + γ₂ ≤ d →
          ∫ pt in eucTwoToProd '' ball (x₀ i) (r i), planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2 ≤
            (Ch2 + 1) * (1 + (r i)⁻¹ ^ 4) * E_rhs := fun γ₁ γ₂ hpt hγ ↦ by
        have h1 := setIntegral_mono_on (integrableOn_sq_sdb hBi_bdd
            (contDiff_planarIteratedPartial hv α₁ α₂).continuous)
          (cont_integrableOn_of_isBounded hBi_bdd
            ((((contDiff_planarIteratedPartial hv (γ₁ + 2) γ₂).continuous.pow 2).add
              ((contDiff_planarIteratedPartial hv (γ₁ + 1) (γ₂ + 1)).continuous.pow 2)).add
              ((contDiff_planarIteratedPartial hv γ₁ (γ₂ + 2)).continuous.pow 2)))
          (eucBall_image_measurable_sdb (x₀ i) (r i)) fun pt _ ↦ hpt pt
        exact h1.trans (hball_triple γ₁ γ₂ hγ i)
      rcases hcases with hα₁ | ⟨hα₁, hα₂⟩ | hα₂
      · obtain ⟨γ₁, rfl⟩ : ∃ γ₁, α₁ = γ₁ + 2 := ⟨α₁ - 2, by omega⟩
        exact hb_triple γ₁ α₂ (fun pt ↦ by
          linarith [sq_nonneg (planarIteratedPartial (γ₁ + 1) (α₂ + 1) v pt.1 pt.2),
            sq_nonneg (planarIteratedPartial γ₁ (α₂ + 2) v pt.1 pt.2)]) (by omega)
      · obtain ⟨γ₁, rfl⟩ : ∃ γ₁, α₁ = γ₁ + 1 := ⟨α₁ - 1, by omega⟩
        obtain ⟨γ₂, rfl⟩ : ∃ γ₂, α₂ = γ₂ + 1 := ⟨α₂ - 1, by omega⟩
        exact hb_triple γ₁ γ₂ (fun pt ↦ by
          linarith [sq_nonneg (planarIteratedPartial (γ₁ + 2) γ₂ v pt.1 pt.2),
            sq_nonneg (planarIteratedPartial γ₁ (γ₂ + 2) v pt.1 pt.2)]) (by omega)
      · obtain ⟨γ₂, rfl⟩ : ∃ γ₂, α₂ = γ₂ + 2 := ⟨α₂ - 2, by omega⟩
        exact hb_triple α₁ γ₂ (fun pt ↦ by
          linarith [sq_nonneg (planarIteratedPartial (α₁ + 2) γ₂ v pt.1 pt.2),
            sq_nonneg (planarIteratedPartial (α₁ + 1) (γ₂ + 1) v pt.1 pt.2)]) (by omega)
  have hΩ_α : ∀ α₁ α₂ : ℕ, α₁ + α₂ ≤ d + 2 →
      ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2 ≤ (C_col + C_ball + 1) * E_rhs :=
    fun α₁ α₂ hα ↦ by
      let f_α : ℝ × ℝ → ℝ := fun pt ↦ planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2
      have hf_cont : Continuous f_α := (contDiff_planarIteratedPartial hv α₁ α₂).continuous.pow 2
      have hBi_m := fun i ↦ eucBall_image_measurable_sdb (x₀ i) (r i)
      have hBi_bdd := fun i ↦ hΩ_bdd.subset (hBi_sub i)
      have hunion_bdd : Bornology.IsBounded (⋃ i : Fin N, eucTwoToProd '' ball (x₀ i) (r i)) := by
        simpa using (Bornology.isBounded_biUnion Set.finite_univ).mpr fun i _ ↦ hBi_bdd i
      have hcov_int := setIntegral_mono_set
        (cont_integrableOn_of_isBounded ((hΩ_bdd.subset hψQ₁_sub).union hunion_bdd) hf_cont)
        (ae_of_all _ fun _ ↦ sq_nonneg _) hcov.eventuallySubset
      have hsplit_union := setIntegral_union_le_of_nonneg hψQ₁_m (MeasurableSet.iUnion hBi_m)
        (fun _ ↦ sq_nonneg _) (cont_integrableOn_of_isBounded (hΩ_bdd.subset hψQ₁_sub) hf_cont)
        (cont_integrableOn_of_isBounded hunion_bdd hf_cont)
      have hballs_sum := setIntegral_iUnion_fin_le_sum_sdb hBi_m hBi_bdd hf_cont
        fun _ ↦ sq_nonneg _
      have hballs_le : ∑ i : Fin N, ∫ pt in eucTwoToProd '' ball (x₀ i) (r i), f_α pt ≤
          C_ball * E_rhs := by
        have hterm := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hball_α α₁ α₂ hα i
        have hrhs_b : ∑ i : Fin N, (Ch2 + 1) * (1 + (r i)⁻¹ ^ 4) * E_rhs =
            (Ch2 + 1) * ((N : ℝ) + invR4) * E_rhs := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          rfl
        have hN1 : (1 : ℝ) ≤ N_idx := by
          have h0 : (0, 0) ∈ multiIdxFinset (d + 2) := by simp [multiIdxFinset]
          exact_mod_cast Finset.card_pos.mpr ⟨(0, 0), h0⟩
        have _hinv_nn : 0 ≤ invR4 := Finset.sum_nonneg fun _ _ ↦ by positivity
        have hC_b : (Ch2 + 1) * ((N : ℝ) + invR4) ≤ C_ball := by
          have h1 : (N : ℝ) + invR4 ≤ (N : ℝ) + invR4 + 1 := by linarith
          have h2 : (Ch2 + 1) * ((N : ℝ) + invR4) ≤ (Ch2 + 1) * ((N : ℝ) + invR4 + 1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : (Ch2 + 1) * ((N : ℝ) + invR4 + 1) ≤
              (N_idx : ℝ) * ((Ch2 + 1) * ((N : ℝ) + invR4 + 1)) :=
            le_mul_of_one_le_left (by positivity) hN1
          dsimp only [C_ball]; linarith only [h2, h3]
        exact hterm.trans ((le_of_eq hrhs_b).trans (mul_le_mul_of_nonneg_right hC_b hErhs_nn))
      have hcol_le := hcollar_α α₁ α₂ hα
      have hle1 : (C_col + C_ball) * E_rhs ≤ (C_col + C_ball + 1) * E_rhs :=
        mul_le_mul_of_nonneg_right (by linarith) hErhs_nn
      linarith only [hcov_int, hsplit_union, hballs_sum, hballs_le, hcol_le, hle1]
  rw [← sum_multiIdxFinset_eq (d + 2)]
  have hsum := Finset.sum_le_sum (s := multiIdxFinset (d + 2))
    (f := fun p ↦ ∫ pt in Ω, planarIteratedPartial p.1 p.2 v pt.1 pt.2 ^ 2)
    (g := fun _ ↦ (C_col + C_ball + 1) * E_rhs) fun p hp ↦
      hΩ_α p.1 p.2 (Finset.mem_filter.mp hp).2
  refine hsum.trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, N_idx]
  have hN_le : (N_idx : ℝ) * (C_col + C_ball + 1) ≤ (N_idx : ℝ) * (C_col + C_ball + 1) + 1 := by
    linarith
  calc (N_idx : ℝ) * ((C_col + C_ball + 1) * E_rhs)
      = ((N_idx : ℝ) * (C_col + C_ball + 1)) * E_rhs := by ring
    _ ≤ ((N_idx : ℝ) * (C_col + C_ball + 1) + 1) * E_rhs :=
        mul_le_mul_of_nonneg_right hN_le hErhs_nn

/-- **Global higher-order Dirichlet $H^k$ shift estimate on collar-admissible bounded open planar
domains**: for every $k \ge 2$, $\sum_{|\alpha| \le k} \int_\Omega (\partial^\alpha v)^2 \le
C_k (\int_\Omega v^2 + \sum_{|\beta| \le k - 2} \int_\Omega (\partial^\beta \Delta v)^2)$
whenever $v \in C^\infty(\mathbb{R}^2)$ vanishes on $\partial\Omega$. -/
theorem exists_planar_hk_dirichlet_bound_of_collar {Ω : Set (ℝ × ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ} (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ C > 0, ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v →
      SatisfiesPlanarDirichletBC Ω v →
      (∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
        ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2) ≤
      C * ((∫ pt in Ω, v pt ^ 2) +
        ∑ β₁ ∈ Finset.range (k - 2 + 1), ∑ β₂ ∈ Finset.range (k - 2 + 1 - β₁),
          ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction d with
  | zero =>
      obtain ⟨C0, hC0, hstep0⟩ := exists_planar_order_succ_dirichlet_step hΩ_open hΩ_bdd hcol 0
      refine ⟨C0 * 2 + 1, by positivity, fun v hv hbc ↦ ?_⟩
      have h1 := hstep0 v hv hbc
      have hgrad := integral_planarGradSq_le_l2_add_laplacian hΩ_open hΩ_bdd hv hbc
      have hlow : (∑ α₁ ∈ Finset.range 2, ∑ α₂ ∈ Finset.range (2 - α₁),
            ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2) +
          ∑ β₁ ∈ Finset.range 1, ∑ β₂ ∈ Finset.range (1 - β₁),
            ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2 ≤
          2 * ((∫ pt in Ω, v pt ^ 2) + ∫ pt in Ω, planarLaplacian v pt ^ 2) := by
        have hsum_v : ∑ α₁ ∈ Finset.range 2, ∑ α₂ ∈ Finset.range (2 - α₁),
              ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2 =
            (∫ pt in Ω, v pt ^ 2) + (∫ pt in Ω, planarPartialY v pt.1 pt.2 ^ 2) +
              ∫ pt in Ω, planarPartialX v pt.1 pt.2 ^ 2 := by
          rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero,
            show 2 - 1 = 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
            Finset.sum_range_one]
          simp only [planarIteratedPartial_zero_zero, planarIteratedPartial_zero_one,
            planarIteratedPartial_one_zero]
        have hsum_lap : ∑ β₁ ∈ Finset.range 1, ∑ β₂ ∈ Finset.range (1 - β₁),
              ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2 =
            ∫ pt in Ω, planarLaplacian v pt ^ 2 := by
          simp [planarIteratedPartial_def]
        have hx_cont : Continuous (fun pt : ℝ × ℝ ↦ planarPartialX v pt.1 pt.2) := by
          have heq : (fun pt : ℝ × ℝ ↦ planarPartialX v pt.1 pt.2) =
              fun pt ↦ planarIteratedPartial 1 0 v pt.1 pt.2 :=
            funext fun pt ↦ (planarIteratedPartial_one_zero v pt.1 pt.2).symm
          rw [heq]; exact (contDiff_planarIteratedPartial hv 1 0).continuous
        have hy_cont : Continuous (fun pt : ℝ × ℝ ↦ planarPartialY v pt.1 pt.2) := by
          have heq : (fun pt : ℝ × ℝ ↦ planarPartialY v pt.1 pt.2) =
              fun pt ↦ planarIteratedPartial 0 1 v pt.1 pt.2 :=
            funext fun pt ↦ (planarIteratedPartial_zero_one v pt.1 pt.2).symm
          rw [heq]; exact (contDiff_planarIteratedPartial hv 0 1).continuous
        have hadd_int : (∫ pt in Ω, planarPartialX v pt.1 pt.2 ^ 2) +
              (∫ pt in Ω, planarPartialY v pt.1 pt.2 ^ 2) =
            ∫ pt in Ω, (planarPartialX v pt.1 pt.2 ^ 2 + planarPartialY v pt.1 pt.2 ^ 2) :=
          (integral_add (integrableOn_sq_sdb hΩ_bdd hx_cont)
            (integrableOn_sq_sdb hΩ_bdd hy_cont)).symm
        rw [hsum_v, hsum_lap]
        linarith only [hadd_int, hgrad]
      have hrhs_eq : ∑ β₁ ∈ Finset.range 1, ∑ β₂ ∈ Finset.range (1 - β₁),
            ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2 =
          ∫ pt in Ω, planarLaplacian v pt ^ 2 := by simp [planarIteratedPartial_def]
      rw [hrhs_eq]
      have hnn : 0 ≤ (∫ pt in Ω, v pt ^ 2) + ∫ pt in Ω, planarLaplacian v pt ^ 2 :=
        add_nonneg integral_sq_nonneg_sdb integral_sq_nonneg_sdb
      exact h1.trans ((mul_le_mul_of_nonneg_left hlow hC0.le).trans (by nlinarith only [hC0, hnn]))
  | succ d ih =>
      obtain ⟨Cprev, hCprev, hprev⟩ := ih (by omega)
      obtain ⟨Cs, hCs, hstep⟩ :=
        exists_planar_order_succ_dirichlet_step hΩ_open hΩ_bdd hcol (d + 1)
      refine ⟨Cs * (Cprev + 1), by positivity, fun v hv hbc ↦ ?_⟩
      have h1 := hstep v hv hbc
      have h2 := hprev v hv hbc
      have hlap_mono : ∑ β₁ ∈ Finset.range (d + 1), ∑ β₂ ∈ Finset.range (d + 1 - β₁),
            ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2 ≤
          ∑ β₁ ∈ Finset.range (d + 2), ∑ β₂ ∈ Finset.range (d + 2 - β₁),
            ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2 :=
        collar_double_sum_mono (by omega) fun _ _ ↦ integral_sq_nonneg_sdb
      have h2' := h2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlap_mono) hCprev.le)
      have hle : ∑ β₁ ∈ Finset.range (d + 2), ∑ β₂ ∈ Finset.range (d + 2 - β₁),
            ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2 ≤
          (∫ pt in Ω, v pt ^ 2) +
            ∑ β₁ ∈ Finset.range (d + 2), ∑ β₂ ∈ Finset.range (d + 2 - β₁),
              ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2 :=
        le_add_of_nonneg_left integral_sq_nonneg_sdb
      have hcomb : (∑ α₁ ∈ Finset.range (d + 1 + 2), ∑ α₂ ∈ Finset.range (d + 1 + 2 - α₁),
            ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2) +
          ∑ β₁ ∈ Finset.range (d + 1 + 1), ∑ β₂ ∈ Finset.range (d + 1 + 1 - β₁),
            ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2 ≤
          (Cprev + 1) * ((∫ pt in Ω, v pt ^ 2) +
            ∑ β₁ ∈ Finset.range (d + 2), ∑ β₂ ∈ Finset.range (d + 2 - β₁),
              ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2) :=
        calc _ ≤ Cprev * ((∫ pt in Ω, v pt ^ 2) + _) + ((∫ pt in Ω, v pt ^ 2) + _) :=
              add_le_add h2' hle
          _ = _ := by ring
      exact h1.trans ((mul_le_mul_of_nonneg_left hcomb hCs.le).trans_eq (by ring))

/-- **Global higher-order Dirichlet $H^k$ shift estimate on real-analytic bounded planar domains
with connected boundary**: for every $k \ge 2$, $\sum_{|\alpha| \le k} \int_\Omega
(\partial^\alpha v)^2 \le C_k (\int_\Omega v^2 + \sum_{|\beta| \le k - 2} \int_\Omega
(\partial^\beta \Delta v)^2)$ for all smooth $v$ vanishing on $\partial\Omega$. -/
theorem exists_planar_hk_dirichlet_bound {Ω : Set (ℝ × ℝ)}
    (hΩ : IsAnalyticBoundedDomain2D Ω) (hfr : IsConnected (frontier Ω))
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ C > 0, ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v →
      SatisfiesPlanarDirichletBC Ω v →
      (∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
        ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2) ≤
      C * ((∫ pt in Ω, v pt ^ 2) +
        ∑ β₁ ∈ Finset.range (k - 2 + 1), ∑ β₂ ∈ Finset.range (k - 2 + 1 - β₁),
          ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2) := by
  have hΩ' := isAnalyticBoundedDomain2D_iff.mp hΩ
  obtain ⟨L, ρ₀, X, Y, χ, hcol⟩ := exists_analyticCollarExtension2D hΩ hfr
  exact exists_planar_hk_dirichlet_bound_of_collar hΩ'.2.1 hΩ'.2.2.1 hcol k hk

end GlobalHigherOrderDirichlet

end PaperLib.SingularReactionDiffusion

end
