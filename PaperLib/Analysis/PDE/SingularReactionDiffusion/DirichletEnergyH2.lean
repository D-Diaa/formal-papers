/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.CollarCalculus

import PaperLib.Analysis.PDE.SingularReactionDiffusion.CollarPushforward
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Green's Identity, Reaction-Diffusion Energy Bounds, and Collar Box $H^2$ Estimate

Establishes Green's first identity, $\varepsilon$-explicit reaction-diffusion $L^2$ and $H^1$
energy bounds, and periodic-Dirichlet $H^2$ estimates on the boundary collar box on bounded open
planar domains:

1. **Green's first identity and reaction-diffusion energy bounds**:
   `integral_planarGradSq_eq_neg_laplacian_mul`,
   `reactionDiffusion_l2_h1_bound_of_integrable`, `reactionDiffusion_l2_h1_bound`, and
   `integral_planarGradSq_le_l2_add_laplacian`.
2. **Periodic-Dirichlet collar box $H^2$ estimate**: `exists_collar_box_h2_bound` bounding all
   three second partials $(\partial_\rho^2 w)^2 + (\partial_\rho \partial_\theta w)^2 +
   (\partial_\theta^2 w)^2$ on $[0, \rho_0] \times [0, L)$ via two-directional integration by
   parts.

## Main declarations

* `PaperLib.SingularReactionDiffusion.integral_planarGradSq_eq_neg_laplacian_mul`
* `PaperLib.SingularReactionDiffusion.reactionDiffusion_l2_h1_bound_of_integrable`
* `PaperLib.SingularReactionDiffusion.reactionDiffusion_l2_h1_bound`
* `PaperLib.SingularReactionDiffusion.integral_planarGradSq_le_l2_add_laplacian`
* `PaperLib.SingularReactionDiffusion.exists_collar_box_h2_bound`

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
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Euclidean-Planar Bridges, Green's Identity, and Reaction-Diffusion Energy Bounds -/

section GreenAndEnergy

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

private lemma grad_dot_comp_euc_eq {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∇ (g ∘ eucTwoToProd) x : EuclideanSpace ℝ (Fin 2)) ⬝ᵥ
        (∇ (g ∘ eucTwoToProd) x : EuclideanSpace ℝ (Fin 2)) =
      planarPartialX g (x 0) (x 1) ^ 2 + planarPartialY g (x 0) (x 1) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := g ∘ eucTwoToProd
  change (∇ w x).ofLp ⬝ᵥ (∇ w x).ofLp = _
  have hcd : ContDiff ℝ (⊤ : ℕ∞) w := hg.comp eucTwoEquivProd.contDiff
  have hfd := hasGradientAt_iff_hasFDerivAt.mp (hcd.differentiable (by decide) x).hasGradientAt
  have hinn : ∀ v, ⟪∇ w x, v⟫_ℝ = fderiv ℝ w x v := fun v ↦
    DFunLike.congr_fun (hfd.unique (hcd.differentiable (by decide) x).hasFDerivAt) v
  obtain ⟨hx0, hx1⟩ := fderiv_comp_euc_basis hg x
  have hc0 : ∇ w x 0 = planarPartialX g (x 0) (x 1) := by
    rw [← hx0, ← hinn (b 0), EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, b, EuclideanSpace.basisFun_apply]
  have hc1 : ∇ w x 1 = planarPartialY g (x 0) (x 1) := by
    rw [← hx1, ← hinn (b 1), EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, b, EuclideanSpace.basisFun_apply]
  simp only [dotProduct, Fin.sum_univ_two, hc0, hc1, sq]

private lemma memLp_two_of_continuous_on_bdd {E : Type*} [NormedAddCommGroup E]
    {ΩE : Set (EuclideanSpace ℝ (Fin 2))} (hOm : MeasurableSet ΩE)
    (hbdd : Bornology.IsBounded ΩE) [IsFiniteMeasure (volume.restrict ΩE)]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Continuous f) :
    MemLp f 2 (volume.restrict ΩE) := by
  obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound (hf.continuousOn.aestronglyMeasurable hOm) M
    ((ae_restrict_iff' hOm).2 (ae_of_all _ fun x hx ↦ hM x (subset_closure hx)))

/-- **Green's first identity on bounded open planar domains**: for any smooth $r \in
C^\infty(\mathbb{R}^2)$ vanishing on $\partial\Omega$,
$\int_\Omega ((\partial_x r)^2 + (\partial_y r)^2)\,dx = \int_\Omega (-\Delta r) r\,dx$. -/
theorem integral_planarGradSq_eq_neg_laplacian_mul {Ω : Set (ℝ × ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {r : ℝ × ℝ → ℝ} (hr : ContDiff ℝ (⊤ : ℕ∞) r) (hbc : SatisfiesPlanarDirichletBC Ω r) :
    ∫ pt in Ω, (planarPartialX r pt.1 pt.2 ^ 2 + planarPartialY r pt.1 pt.2 ^ 2) =
      ∫ pt in Ω, (-planarLaplacian r pt) * r pt := by
  set ΩE : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := planarOpensOfOpen hΩ_open
  have heq : (ΩE : Set (EuclideanSpace ℝ (Fin 2))) = prodToEucTwo '' Ω := by
    ext x
    exact ⟨fun hx ↦ ⟨eucTwoToProd x, hx, prodToEucTwo_eucTwoToProd x⟩,
      fun ⟨_, hp, hpx⟩ ↦ hpx ▸ hp⟩
  have hΩE_bdd : Bornology.IsBounded (ΩE : Set (EuclideanSpace ℝ (Fin 2))) :=
    heq ▸ eucTwoEquivProd.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ_bdd
  have hOm : MeasurableSet (ΩE : Set (EuclideanSpace ℝ (Fin 2))) := ΩE.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (ΩE : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 hΩE_bdd.measure_lt_top.ne
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := r ∘ eucTwoToProd
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := hr.comp eucTwoEquivProd.contDiff
  have hw0 : ∀ x ∈ frontier (ΩE : Set (EuclideanSpace ℝ (Fin 2))), w x = 0 := fun x hx ↦ by
    have himg : eucTwoEquivProd.toHomeomorph '' (ΩE : Set (EuclideanSpace ℝ (Fin 2))) = Ω := by
      ext p; exact ⟨fun ⟨_, hy, hyp⟩ ↦ hyp ▸ hy,
        fun hp ↦ ⟨prodToEucTwo p, hp, eucTwoToProd_prodToEucTwo p⟩⟩
    have hfr_im : eucTwoEquivProd.toHomeomorph '' frontier (ΩE : Set (EuclideanSpace ℝ (Fin 2))) =
        frontier Ω :=
      (eucTwoEquivProd.toHomeomorph.image_frontier _).trans (by rw [himg])
    exact hbc (eucTwoToProd x) (hfr_im ▸ ⟨x, hx, rfl⟩)
  have hv_lp := memLp_two_of_continuous_on_bdd hOm hΩE_bdd hw_cd.continuous
  have hg_lp := memLp_two_of_continuous_on_bdd hOm hΩE_bdd
    (hw_cd.gradient_right (m := (⊤ : ℕ∞)) (by simp)).continuous
  have hΔ_lp := memLp_two_of_continuous_on_bdd hOm hΩE_bdd
    (show Continuous (Δ w) from (funext (laplacian_comp_euc_eq hr)).symm ▸
      (contDiff_planarLaplacian hr).continuous.comp eucTwoEquivProd.continuous)
  obtain ⟨u1, hu1_v, hu1_g⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (hw_cd.contDiffOn.of_le (nat_le_top_enat_sdb 1)) hv_lp hg_lp
  let u0 : W1p0 volume ΩE 2 :=
    ⟨u1, W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top hΩE_bdd
      hw_cd.continuous.continuousOn hw0 hu1_v⟩
  have hgreen := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
    (hw_cd.contDiffOn.of_le (nat_le_top_enat_sdb 2)) hu1_v hΔ_lp u0
  rw [energyFormH1_one_zero_zero_apply] at hgreen
  have hlhs : ∫ x in (ΩE : Set (EuclideanSpace ℝ (Fin 2))),
        W1p.gradient u1 x ⬝ᵥ W1p.gradient u1 x =
      ∫ pt in Ω, (planarPartialX r pt.1 pt.2 ^ 2 + planarPartialY r pt.1 pt.2 ^ 2) := by
    rw [← setIntegral_planarEucSet_eq]
    refine integral_congr_ae ?_
    filter_upwards [hu1_g] with x hx
    rw [hx, grad_dot_comp_euc_eq hr x, eucTwoToProd_def]
  have hrhs : ∫ x in (ΩE : Set (EuclideanSpace ℝ (Fin 2))),
        -Δ w x * W1p.value (u0 : W1p volume ΩE 2) x =
      ∫ pt in Ω, (-planarLaplacian r pt) * r pt := by
    rw [← setIntegral_planarEucSet_eq]
    refine integral_congr_ae ?_
    filter_upwards [hu1_v] with x hx
    have hx' : W1p.value (u0 : W1p volume ΩE 2) x = w x := hx
    rw [hx', laplacian_comp_euc_eq hr x]; rfl
  exact hlhs.symm.trans (hgreen.trans hrhs)

/-- **Reaction-diffusion $L^2$ and $H^1$ energy bounds** for smooth homogeneous-Dirichlet
functions under square-integrability of $g := -\varepsilon^2 \Delta r + b r$ on $\Omega$. -/
theorem reactionDiffusion_l2_h1_bound_of_integrable {Ω : Set (ℝ × ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {ε cb : ℝ} (hε : 0 < ε) (hcb : 0 < cb)
    {b : ℝ × ℝ → ℝ} (hb_cont : ContinuousOn b Ω) (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt)
    {r : ℝ × ℝ → ℝ} (hr : ContDiff ℝ (⊤ : ℕ∞) r) (hbc : SatisfiesPlanarDirichletBC Ω r)
    (hg_int : IntegrableOn (fun pt ↦ reactionDiffusionOp2D ε b r pt ^ 2) Ω) :
    (∫ pt in Ω, r pt ^ 2 ≤ cb⁻¹ ^ 2 * ∫ pt in Ω, reactionDiffusionOp2D ε b r pt ^ 2) ∧
      (∫ pt in Ω, (planarPartialX r pt.1 pt.2 ^ 2 + planarPartialY r pt.1 pt.2 ^ 2) ≤
        (cb * ε ^ 2)⁻¹ * ∫ pt in Ω, reactionDiffusionOp2D ε b r pt ^ 2) := by
  let g : ℝ × ℝ → ℝ := reactionDiffusionOp2D ε b r
  have hOm : MeasurableSet Ω := hΩ_open.measurableSet
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
  have hΔ_cont := (contDiff_planarLaplacian hr).continuous
  have hg_cont : ContinuousOn g Ω :=
    ((continuous_const.mul hΔ_cont).continuousOn.add
      (hb_cont.mul hr.continuous.continuousOn)).congr fun pt _ ↦
      (reactionDiffusionOp2D_def ε b r pt).symm
  have hg_lp : MemLp g 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq (hg_cont.aestronglyMeasurable hOm)).2 hg_int
  obtain ⟨Mr, hMr⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
    hr.continuous.continuousOn
  have hr_lp : MemLp r 2 (volume.restrict Ω) :=
    MemLp.of_bound (hr.continuous.continuousOn.aestronglyMeasurable hOm) Mr
      ((ae_restrict_iff' hOm).2 (ae_of_all _ fun pt hpt ↦ hMr pt (subset_closure hpt)))
  have hgr_int : IntegrableOn (fun pt ↦ g pt * r pt) Ω := hg_lp.integrable_mul hr_lp
  have hlapr_int := cont_integrableOn_of_isBounded hΩ_bdd (hΔ_cont.neg.mul hr.continuous)
  have hrsq_int := integrableOn_sq_sdb hΩ_bdd hr.continuous
  have hbr_eq : ∀ pt, b pt * r pt ^ 2 =
      g pt * r pt - ε ^ 2 * ((-planarLaplacian r pt) * r pt) := fun pt ↦ by
    dsimp only [g]; rw [reactionDiffusionOp2D_def]; ring
  have hbr_int : IntegrableOn (fun pt ↦ b pt * r pt ^ 2) Ω :=
    (funext hbr_eq) ▸ hgr_int.sub (hlapr_int.const_mul (ε ^ 2))
  have hident : ∫ pt in Ω, g pt * r pt =
      ε ^ 2 * (∫ pt in Ω, (planarPartialX r pt.1 pt.2 ^ 2 + planarPartialY r pt.1 pt.2 ^ 2)) +
        ∫ pt in Ω, b pt * r pt ^ 2 := by
    have h1_int : IntegrableOn (fun pt ↦ ε ^ 2 * ((-planarLaplacian r pt) * r pt)) Ω :=
      hlapr_int.const_mul (ε ^ 2)
    have hsum : (fun pt ↦ g pt * r pt) =
        fun pt ↦ ε ^ 2 * ((-planarLaplacian r pt) * r pt) + b pt * r pt ^ 2 :=
      funext fun pt ↦ by rw [hbr_eq pt]; ring
    rw [hsum, integral_add h1_int hbr_int]
    have hcm : ∫ pt in Ω, ε ^ 2 * ((-planarLaplacian r pt) * r pt) =
        ε ^ 2 * ∫ pt in Ω, (-planarLaplacian r pt) * r pt := integral_const_mul _ _
    rw [hcm, integral_planarGradSq_eq_neg_laplacian_mul hΩ_open hΩ_bdd hr hbc]
  have hb_mono : cb * ∫ pt in Ω, r pt ^ 2 ≤ ∫ pt in Ω, b pt * r pt ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hrsq_int.const_mul cb) hbr_int hOm fun pt hpt ↦
      mul_le_mul_of_nonneg_right (hb_lo pt hpt) (sq_nonneg _)
  have hyoung : ∫ pt in Ω, g pt * r pt ≤
      (2 * cb)⁻¹ * (∫ pt in Ω, g pt ^ 2) + (cb / 2) * ∫ pt in Ω, r pt ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hg_int.const_mul (2 * cb)⁻¹) (hrsq_int.const_mul (cb / 2))]
    refine setIntegral_mono_on hgr_int
      ((hg_int.const_mul (2 * cb)⁻¹).add (hrsq_int.const_mul (cb / 2))) hOm fun pt _ ↦ ?_
    have hsq : 0 ≤ (2 * cb)⁻¹ * (g pt - cb * r pt) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
    have hexp : (2 * cb)⁻¹ * (g pt - cb * r pt) ^ 2 =
        (2 * cb)⁻¹ * g pt ^ 2 + (cb / 2) * r pt ^ 2 - g pt * r pt := by
      field_simp [hcb.ne']; ring
    linarith only [hsq, hexp]
  have hgrad_nn : 0 ≤
      ∫ pt in Ω, (planarPartialX r pt.1 pt.2 ^ 2 + planarPartialY r pt.1 pt.2 ^ 2) :=
    setIntegral_nonneg hOm fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hrsq_nn : 0 ≤ ∫ pt in Ω, r pt ^ 2 := setIntegral_nonneg hOm fun _ _ ↦ sq_nonneg _
  have hgsq_nn : 0 ≤ ∫ pt in Ω, g pt ^ 2 := setIntegral_nonneg hOm fun _ _ ↦ sq_nonneg _
  have hcomb : ε ^ 2 *
        (∫ pt in Ω, (planarPartialX r pt.1 pt.2 ^ 2 + planarPartialY r pt.1 pt.2 ^ 2)) +
      (cb / 2) * (∫ pt in Ω, r pt ^ 2) ≤ (2 * cb)⁻¹ * ∫ pt in Ω, g pt ^ 2 := by
    linarith only [hident, hb_mono, hyoung]
  constructor
  · have h1 : (cb / 2) * (∫ pt in Ω, r pt ^ 2) ≤ (2 * cb)⁻¹ * ∫ pt in Ω, g pt ^ 2 := by
      nlinarith only [hcomb, sq_nonneg ε, hgrad_nn]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * cb⁻¹)).trans_eq
      (by dsimp only [g]; field_simp [hcb.ne']) |>.trans_eq' (by field_simp [hcb.ne'])
  · have hhalf : (2 * cb)⁻¹ ≤ cb⁻¹ := by rw [mul_inv, mul_comm]; linarith [inv_pos.mpr hcb]
    have h1 : ε ^ 2 *
        (∫ pt in Ω, (planarPartialX r pt.1 pt.2 ^ 2 + planarPartialY r pt.1 pt.2 ^ 2)) ≤
        cb⁻¹ * ∫ pt in Ω, g pt ^ 2 := by
      nlinarith only [hcomb, hrsq_nn, hcb, mul_le_mul_of_nonneg_right hhalf hgsq_nn]
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg ε))).trans_eq'
      (by field_simp [hε2]) |>.trans_eq (by
        dsimp only [g]; rw [← mul_assoc, mul_inv, mul_comm (ε ^ 2)⁻¹ cb⁻¹])

/-- **Reaction-diffusion $L^2$ and $H^1$ energy bounds** for smooth homogeneous-Dirichlet
functions when $b$ is continuous on $\overline{\Omega}$. -/
theorem reactionDiffusion_l2_h1_bound {Ω : Set (ℝ × ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {ε cb : ℝ} (hε : 0 < ε) (hcb : 0 < cb)
    {b : ℝ × ℝ → ℝ} (hb_cont : ContinuousOn b (closure Ω)) (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt)
    {r : ℝ × ℝ → ℝ} (hr : ContDiff ℝ (⊤ : ℕ∞) r) (hbc : SatisfiesPlanarDirichletBC Ω r) :
    (∫ pt in Ω, r pt ^ 2 ≤ cb⁻¹ ^ 2 * ∫ pt in Ω, reactionDiffusionOp2D ε b r pt ^ 2) ∧
      (∫ pt in Ω, (planarPartialX r pt.1 pt.2 ^ 2 + planarPartialY r pt.1 pt.2 ^ 2) ≤
        (cb * ε ^ 2)⁻¹ * ∫ pt in Ω, reactionDiffusionOp2D ε b r pt ^ 2) := by
  have h1 : ContinuousOn (fun pt ↦ -(ε ^ 2) * planarLaplacian r pt + b pt * r pt)
      (closure Ω) :=
    (continuous_const.mul (contDiff_planarLaplacian hr).continuous).continuousOn.add
      (hb_cont.mul hr.continuous.continuousOn)
  have hg_cont : ContinuousOn (fun pt ↦ reactionDiffusionOp2D ε b r pt ^ 2) (closure Ω) :=
    (h1.pow 2).congr fun pt _ ↦ by simp only [Pi.pow_apply, reactionDiffusionOp2D_def]
  exact reactionDiffusion_l2_h1_bound_of_integrable hΩ_open hΩ_bdd hε hcb
    (hb_cont.mono subset_closure) hb_lo hr hbc
    ((hg_cont.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure)

/-- Unweighted Dirichlet gradient bound $\int_\Omega |\nabla v|^2 \le \int_\Omega v^2 +
\int_\Omega (\Delta v)^2$ for smooth functions vanishing on $\partial\Omega$. -/
theorem integral_planarGradSq_le_l2_add_laplacian {Ω : Set (ℝ × ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hbc : SatisfiesPlanarDirichletBC Ω v) :
    ∫ pt in Ω, (planarPartialX v pt.1 pt.2 ^ 2 + planarPartialY v pt.1 pt.2 ^ 2) ≤
      (∫ pt in Ω, v pt ^ 2) + ∫ pt in Ω, planarLaplacian v pt ^ 2 := by
  rw [integral_planarGradSq_eq_neg_laplacian_mul hΩ_open hΩ_bdd hv hbc]
  have hΔ := (contDiff_planarLaplacian hv).continuous
  have h1 := cont_integrableOn_of_isBounded hΩ_bdd (hΔ.neg.mul hv.continuous)
  have h2 := integrableOn_sq_sdb hΩ_bdd hv.continuous
  have h3 := integrableOn_sq_sdb hΩ_bdd hΔ
  rw [← integral_add h2 h3]
  refine setIntegral_mono_on h1 (h2.add h3) hΩ_open.measurableSet fun pt _ ↦ ?_
  nlinarith only [sq_nonneg (v pt + planarLaplacian v pt), sq_nonneg (v pt),
    sq_nonneg (planarLaplacian v pt)]

end GreenAndEnergy

/-! ### 2. Safe Collar Coefficients and Periodic-Dirichlet Collar Box $H^2$ Estimate -/

section CollarBoxH2

private def safeCollarJac (X Y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / 4 + (collarJacobian X Y p.1 p.2 - 1 / 4) *
    Real.smoothTransition (8 * collarJacobian X Y p.1 p.2 - 2)

private lemma contDiff_collarCurvature_sdb {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) : ContDiff ℝ (⊤ : ℕ∞) (collarCurvature X Y) := by
  have heq : collarCurvature X Y =
      fun θ ↦ deriv X θ * deriv (deriv Y) θ - deriv Y θ * deriv (deriv X) θ := by
    ext θ; rw [collarCurvature_def, iteratedDeriv_succ', iteratedDeriv_one,
      iteratedDeriv_succ', iteratedDeriv_one]
  rw [heq]
  exact ((contDiff_deriv_sdb hX).mul (contDiff_deriv_sdb (contDiff_deriv_sdb hY))).sub
    ((contDiff_deriv_sdb hY).mul (contDiff_deriv_sdb (contDiff_deriv_sdb hX)))

private lemma contDiff_collarJac_uncurry {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ collarJacobian X Y p.1 p.2) :=
  (show (fun p : ℝ × ℝ ↦ collarJacobian X Y p.1 p.2) =
      fun p ↦ 1 - p.1 * collarCurvature X Y p.2 from
      funext fun p ↦ collarJacobian_def X Y p.1 p.2) ▸
    contDiff_const.sub (contDiff_fst.mul ((contDiff_collarCurvature_sdb hX hY).comp contDiff_snd))

private lemma safeCollarJac_ge (X Y : ℝ → ℝ) (p : ℝ × ℝ) : 1 / 4 ≤ safeCollarJac X Y p := by
  dsimp only [safeCollarJac]
  rcases le_or_gt (collarJacobian X Y p.1 p.2) (1 / 4) with hle | hgt
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
  · linarith [mul_nonneg (show 0 ≤ collarJacobian X Y p.1 p.2 - 1 / 4 by linarith)
      (Real.smoothTransition.nonneg (8 * collarJacobian X Y p.1 p.2 - 2))]

private lemma safeCollarJac_eq_of_ge {X Y : ℝ → ℝ} {p : ℝ × ℝ}
    (h : 3 / 8 ≤ collarJacobian X Y p.1 p.2) :
    safeCollarJac X Y p = collarJacobian X Y p.1 p.2 := by
  dsimp only [safeCollarJac]; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

private lemma contDiff_safeCollarJac {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) : ContDiff ℝ (⊤ : ℕ∞) (safeCollarJac X Y) :=
  have hJ := contDiff_collarJac_uncurry hX hY
  contDiff_const.add ((hJ.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hJ).sub contDiff_const)))

private lemma contDiff_inv_safeCollarJac {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (safeCollarJac X Y p)⁻¹) :=
  (contDiff_safeCollarJac hX hY).inv fun p ↦ ne_of_gt (by linarith [safeCollarJac_ge X Y p])

private lemma deriv_periodic_sdb {g : ℝ → ℝ} {L : ℝ} (hg : Function.Periodic g L) (θ : ℝ) :
    deriv g (θ + L) = deriv g θ := by
  have hs := deriv_comp_add_const g L θ
  rw [funext hg] at hs; exact hs.symm

private lemma safeCollarJac_periodic_snd {X Y : ℝ → ℝ} {L : ℝ} (hX : Function.Periodic X L)
    (hY : Function.Periodic Y L) (ρ θ : ℝ) :
    safeCollarJac X Y (ρ, θ + L) = safeCollarJac X Y (ρ, θ) := by
  have hd2 : ∀ {g : ℝ → ℝ}, Function.Periodic g L →
      iteratedDeriv 2 g (θ + L) = iteratedDeriv 2 g θ := fun {g} hg ↦ by
    have hs := congrFun (iteratedDeriv_comp_add_const 2 g L) θ
    rw [funext hg] at hs; exact hs.symm
  have hκ : collarCurvature X Y (θ + L) = collarCurvature X Y θ := by
    simp only [collarCurvature_def, deriv_periodic_sdb hX θ, deriv_periodic_sdb hY θ,
      hd2 hX, hd2 hY]
  have hJ : collarJacobian X Y ρ (θ + L) = collarJacobian X Y ρ θ := by
    simp only [collarJacobian_def, hκ]
  simp only [safeCollarJac, hJ]

/-- **Periodic-Dirichlet collar box $H^2$ estimate**: for any smooth $w$ on $\mathbb{R}^2$ that
is $L$-periodic in $\theta$ and vanishes at $\rho = 0$ and $\rho = \rho_0$, the $L^2$ norm of
all second partial derivatives on $[0, \rho_0] \times [0, L)$ is controlled by
$\partial_\rho^2 w + J^{-2} \partial_\theta^2 w$ and $\nabla w$. -/
theorem exists_collar_box_h2_bound {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) :
    ∃ C > 0, ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w →
      (∀ ρ θ : ℝ, w (ρ, θ + L) = w (ρ, θ)) →
      (∀ θ : ℝ, w (0, θ) = 0) →
      (∀ θ : ℝ, w (ρ₀, θ) = 0) →
      ∫ p in Icc 0 ρ₀ ×ˢ Ico 0 L,
          (planarIteratedPartial 2 0 w p.1 p.2 ^ 2 +
            planarIteratedPartial 1 1 w p.1 p.2 ^ 2 +
            planarIteratedPartial 0 2 w p.1 p.2 ^ 2) ≤
        C * ∫ p in Icc 0 ρ₀ ×ˢ Ico 0 L,
          ((planarIteratedPartial 2 0 w p.1 p.2 +
              (collarJacobian X Y p.1 p.2)⁻¹ ^ 2 *
                planarIteratedPartial 0 2 w p.1 p.2) ^ 2 +
            planarPartialX w p.1 p.2 ^ 2 + planarPartialY w p.1 p.2 ^ 2) := by
  have hcol' := isAnalyticCollarExtension2D_iff.mp hcol
  have hchart := isBoundaryCollarChart2D_iff.mp hcol'.1
  have hL : 0 < L := hchart.1
  have hρ₀ : 0 < ρ₀ := hchart.2.1
  have hX_cd := hchart.2.2.2.2.1
  have hY_cd := hchart.2.2.2.2.2.1
  let a : ℝ × ℝ → ℝ := fun p ↦ (safeCollarJac X Y p)⁻¹ ^ 2
  have ha_cd : ContDiff ℝ (⊤ : ℕ∞) a := (contDiff_inv_safeCollarJac hX_cd hY_cd).pow 2
  have ha_per : ∀ ρ θ : ℝ, a (ρ, θ + L) = a (ρ, θ) := fun ρ θ ↦ by
    simp only [a, safeCollarJac_periodic_snd hchart.2.2.2.2.2.2.2.1 hchart.2.2.2.2.2.2.2.2.1 ρ θ]
  have ha_eq : ∀ ρ ∈ Icc 0 ρ₀, ∀ θ : ℝ, a (ρ, θ) = (collarJacobian X Y ρ θ)⁻¹ ^ 2 :=
    fun ρ hρ θ ↦ by
      have hJ := (hcol'.2.2.1 ρ ⟨by linarith [hρ.1, hρ₀], hρ.2⟩ θ).1
      dsimp only [a]; rw [safeCollarJac_eq_of_ge (p := (ρ, θ)) (by linarith)]
  have ha_lo : ∀ ρ ∈ Icc 0 ρ₀, ∀ θ : ℝ, 4 / 9 ≤ a (ρ, θ) := fun ρ hρ θ ↦ by
    rw [ha_eq ρ hρ θ]
    have hJ := hcol'.2.2.1 ρ ⟨by linarith [hρ.1, hρ₀], hρ.2⟩ θ
    have hJ_pos : 0 < collarJacobian X Y ρ θ := by linarith [hJ.1]
    have hinv : 2 / 3 ≤ (collarJacobian X Y ρ θ)⁻¹ := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      have h1 : 2 * collarJacobian X Y ρ θ ≤ 3 := by linarith [hJ.2]
      calc (2 : ℝ) = (2 * collarJacobian X Y ρ θ) * (collarJacobian X Y ρ θ)⁻¹ := by
            field_simp [hJ_pos.ne']
        _ ≤ 3 * (collarJacobian X Y ρ θ)⁻¹ := by gcongr
        _ = (collarJacobian X Y ρ θ)⁻¹ * 3 := mul_comm _ _
    nlinarith only [hinv]
  let K_box : Set (ℝ × ℝ) := Icc 0 ρ₀ ×ˢ Icc 0 L
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mx, hMx⟩ := hK_cpt.exists_bound_of_continuousOn
    (contDiff_planarIteratedPartial ha_cd 1 0).continuous.continuousOn
  obtain ⟨My, hMy⟩ := hK_cpt.exists_bound_of_continuousOn
    (contDiff_planarIteratedPartial ha_cd 0 1).continuous.continuousOn
  let Ma : ℝ := max 1 (max Mx My)
  have hMa_pos : 0 < Ma := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Q : Set (ℝ × ℝ) := Icc 0 ρ₀ ×ˢ Ico 0 L
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Ico
  have hQ_bdd : Bornology.IsBounded Q :=
    hK_cpt.isBounded.subset (Set.prod_mono Subset.rfl Ico_subset_Icc_self)
  have ha_grad_bd : ∀ p ∈ Q,
      |planarPartialX a p.1 p.2| ≤ Ma ∧ |planarPartialY a p.1 p.2| ≤ Ma := fun p hp ↦ by
    have hpK : p ∈ K_box := ⟨hp.1, Ico_subset_Icc_self hp.2⟩
    exact ⟨(by simpa [Real.norm_eq_abs] using hMx p hpK : |planarPartialX a p.1 p.2| ≤ Mx).trans
        ((le_max_left _ _).trans (le_max_right _ _)),
      (by simpa [Real.norm_eq_abs] using hMy p hpK : |planarPartialY a p.1 p.2| ≤ My).trans
        ((le_max_right _ _).trans (le_max_right _ _))⟩
  let K_c : ℝ := max 1 (30 * Ma ^ 2)
  refine ⟨(81 / 16 : ℝ) * K_c, by positivity, fun w hw hper hw0 hwρ₀ ↦ ?_⟩
  let F₁ : ℝ × ℝ → ℝ := fun p ↦
    (planarPartialY a p.1 p.2 * planarIteratedPartial 2 0 w p.1 p.2 +
      a p * planarIteratedPartial 2 1 w p.1 p.2) * planarPartialY w p.1 p.2 +
      a p * planarIteratedPartial 2 0 w p.1 p.2 * planarIteratedPartial 0 2 w p.1 p.2
  let F₂ : ℝ × ℝ → ℝ := fun p ↦
    (planarPartialX a p.1 p.2 * planarIteratedPartial 1 1 w p.1 p.2 +
      a p * planarIteratedPartial 2 1 w p.1 p.2) * planarPartialY w p.1 p.2 +
      a p * planarIteratedPartial 1 1 w p.1 p.2 ^ 2
  have hwx_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ planarPartialX w p.1 p.2) := by
    simpa using contDiff_planarIteratedPartial hw 1 0
  have hwy_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ planarPartialY w p.1 p.2) := by
    simpa using contDiff_planarIteratedPartial hw 0 1
  have hF₁_cont : Continuous F₁ :=
    ((((by simpa using contDiff_planarIteratedPartial ha_cd 0 1 :
        ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ planarPartialY a p.1 p.2)).continuous.mul
        (contDiff_planarIteratedPartial hw 2 0).continuous).add
      (ha_cd.continuous.mul (contDiff_planarIteratedPartial hw 2 1).continuous)).mul
        hwy_cd.continuous).add
      ((ha_cd.continuous.mul (contDiff_planarIteratedPartial hw 2 0).continuous).mul
        (contDiff_planarIteratedPartial hw 0 2).continuous)
  have hF₂_cont : Continuous F₂ :=
    ((((by simpa using contDiff_planarIteratedPartial ha_cd 1 0 :
        ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ planarPartialX a p.1 p.2)).continuous.mul
        (contDiff_planarIteratedPartial hw 1 1).continuous).add
      (ha_cd.continuous.mul (contDiff_planarIteratedPartial hw 2 1).continuous)).mul
        hwy_cd.continuous).add
      (ha_cd.continuous.mul ((contDiff_planarIteratedPartial hw 1 1).continuous.pow 2))
  have hF₁_zero : ∫ p in Q, F₁ p = 0 := by
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
    rw [hvol]
    change ∫ p in Icc 0 ρ₀ ×ˢ Ico 0 L, F₁ p ∂volume.prod volume = 0
    rw [setIntegral_prod F₁ (cont_integrableOn_of_isBounded hQ_bdd hF₁_cont)]
    refine (setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (0 : ℝ)) fun ρ _ ↦ ?_).trans
      (by simp)
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    let Φ₁ : ℝ → ℝ := fun θ ↦ a (ρ, θ) * planarIteratedPartial 2 0 w ρ θ * planarPartialY w ρ θ
    have hderiv₁ : ∀ θ ∈ uIcc 0 L, HasDerivAt Φ₁ (F₁ (ρ, θ)) θ := fun θ _ ↦ by
      have hd_a := hasDerivAt_snd_planar ha_cd ρ θ
      have hd_w20 : HasDerivAt (fun t ↦ planarIteratedPartial 2 0 w ρ t)
          (planarIteratedPartial 2 1 w ρ θ) θ :=
        (planarIteratedPartial_succ_right hw 2 0 ρ θ) ▸
          hasDerivAt_snd_planar (contDiff_planarIteratedPartial hw 2 0) ρ θ
      have hd_wy : HasDerivAt (fun t ↦ planarPartialY w ρ t)
          (planarIteratedPartial 0 2 w ρ θ) θ :=
        (planarIteratedPartial_succ_right hw 0 1 ρ θ) ▸ by
          simpa using hasDerivAt_snd_planar (contDiff_planarIteratedPartial hw 0 1) ρ θ
      exact ((hd_a.mul hd_w20).mul hd_wy).congr_deriv (by dsimp only [F₁]; simp only [Pi.mul_apply])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₁
      ((hF₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L)]
    have hp_a : a (ρ, L) = a (ρ, 0) := by simpa using ha_per ρ 0
    have hp_20 : planarIteratedPartial 2 0 w ρ L = planarIteratedPartial 2 0 w ρ 0 := by
      simpa using planarIteratedPartial_periodic_snd hper 2 0 ρ 0
    have hp_01 : planarPartialY w ρ L = planarPartialY w ρ 0 := by
      simpa using planarIteratedPartial_periodic_snd hper 0 1 ρ 0
    dsimp only [Φ₁]; rw [hp_a, hp_20, hp_01, sub_self]
  have hF₂_zero : ∫ p in Q, F₂ p = 0 := by
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
    have hswap : ∫ (q : ℝ × ℝ) in Ico 0 L ×ˢ Icc 0 ρ₀, F₂ q.swap ∂volume.prod volume =
        ∫ (p : ℝ × ℝ) in Q, F₂ p := by
      simpa [Q, hvol] using
        setIntegral_prod_swap (Icc 0 ρ₀) (Ico 0 L) F₂ (μ := volume) (ν := volume)
    rw [← hswap]
    have hswap_bdd : Bornology.IsBounded (Ico 0 L ×ˢ Icc 0 ρ₀) :=
      (isCompact_Icc.prod isCompact_Icc).isBounded.subset
        (Set.prod_mono Ico_subset_Icc_self Subset.rfl)
    rw [setIntegral_prod (fun q : ℝ × ℝ ↦ F₂ q.swap)
      (cont_integrableOn_of_isBounded hswap_bdd (hF₂_cont.comp continuous_swap))]
    refine (setIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ (0 : ℝ)) fun θ _ ↦ ?_).trans
      (by simp)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hρ₀.le]
    let Φ₂ : ℝ → ℝ :=
      fun ρ ↦ a (ρ, θ) * planarIteratedPartial 1 1 w ρ θ * planarPartialY w ρ θ
    have hderiv₂ : ∀ ρ ∈ uIcc 0 ρ₀, HasDerivAt Φ₂ (F₂ (ρ, θ)) ρ := fun ρ _ ↦ by
      have hd_a := hasDerivAt_fst_planar ha_cd ρ θ
      have hd_w11 : HasDerivAt (fun s ↦ planarIteratedPartial 1 1 w s θ)
          (planarIteratedPartial 2 1 w ρ θ) ρ :=
        (planarIteratedPartial_succ_left hw 1 1 ρ θ) ▸
          hasDerivAt_fst_planar (contDiff_planarIteratedPartial hw 1 1) ρ θ
      have hd_wy : HasDerivAt (fun s ↦ planarPartialY w s θ)
          (planarIteratedPartial 1 1 w ρ θ) ρ :=
        (planarIteratedPartial_succ_left hw 0 1 ρ θ) ▸ by
          simpa using hasDerivAt_fst_planar (contDiff_planarIteratedPartial hw 0 1) ρ θ
      exact ((hd_a.mul hd_w11).mul hd_wy).congr_deriv
        (by dsimp only [F₂]; simp only [Pi.mul_apply]; ring)
    change ∫ ρ in 0..ρ₀, F₂ (ρ, θ) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₂
      ((hF₂_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 ρ₀)]
    have hwy0 : planarPartialY w 0 θ = 0 := by rw [planarPartialY_def, funext hw0, deriv_const]
    have hwyρ₀ : planarPartialY w ρ₀ θ = 0 := by rw [planarPartialY_def, funext hwρ₀, deriv_const]
    simp [Φ₂, hwy0, hwyρ₀]
  let P_sq : ℝ × ℝ → ℝ := fun p ↦
    (planarIteratedPartial 2 0 w p.1 p.2 + a p * planarIteratedPartial 0 2 w p.1 p.2) ^ 2
  let R_int : ℝ × ℝ → ℝ := fun p ↦
    P_sq p - 2 * F₁ p + 2 * F₂ p +
      K_c * (planarPartialX w p.1 p.2 ^ 2 + planarPartialY w p.1 p.2 ^ 2)
  let L_int : ℝ × ℝ → ℝ := fun p ↦
    (16 / 81 : ℝ) * (planarIteratedPartial 2 0 w p.1 p.2 ^ 2 +
      planarIteratedPartial 1 1 w p.1 p.2 ^ 2 + planarIteratedPartial 0 2 w p.1 p.2 ^ 2)
  have hP_cont : Continuous P_sq :=
    ((contDiff_planarIteratedPartial hw 2 0).continuous.add
      (ha_cd.continuous.mul (contDiff_planarIteratedPartial hw 0 2).continuous)).pow 2
  have hgrad_cont : Continuous (fun p : ℝ × ℝ ↦
      planarPartialX w p.1 p.2 ^ 2 + planarPartialY w p.1 p.2 ^ 2) :=
    (hwx_cd.continuous.pow 2).add (hwy_cd.continuous.pow 2)
  have hR_cont : Continuous R_int :=
    ((hP_cont.sub (continuous_const.mul hF₁_cont)).add (continuous_const.mul hF₂_cont)).add
      (continuous_const.mul hgrad_cont)
  have hL_cont : Continuous L_int :=
    continuous_const.mul
      ((((contDiff_planarIteratedPartial hw 2 0).continuous.pow 2).add
        ((contDiff_planarIteratedPartial hw 1 1).continuous.pow 2)).add
          ((contDiff_planarIteratedPartial hw 0 2).continuous.pow 2))
  have hpt : ∀ p ∈ Q, L_int p ≤ R_int p := fun p hp ↦ by
    have ha_ge : 4 / 9 ≤ a p := ha_lo p.1 hp.1 p.2
    obtain ⟨hax_le, hay_le⟩ := ha_grad_bd p hp
    have hax_sq : planarPartialX a p.1 p.2 ^ 2 ≤ Ma ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos hMa_pos])
    have hay_sq : planarPartialY a p.1 p.2 ^ 2 ≤ Ma ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos hMa_pos])
    have hKc_ge : 30 * Ma ^ 2 ≤ K_c := le_max_right _ _
    have hKc_nn : 0 ≤ K_c := zero_le_one.trans (le_max_left _ _)
    let u20 := planarIteratedPartial 2 0 w p.1 p.2
    let u11 := planarIteratedPartial 1 1 w p.1 p.2
    let u02 := planarIteratedPartial 0 2 w p.1 p.2
    let uy := planarPartialY w p.1 p.2
    let ux := planarPartialX w p.1 p.2
    let ax := planarPartialX a p.1 p.2
    let ay := planarPartialY a p.1 p.2
    have hcancel : P_sq p - 2 * F₁ p + 2 * F₂ p =
        u20 ^ 2 + a p ^ 2 * u02 ^ 2 + 2 * a p * u11 ^ 2 +
          2 * ax * u11 * uy - 2 * ay * u20 * uy := by
      dsimp only [P_sq, F₁, F₂, u20, u11, u02, uy, ax, ay]; ring
    have ha2' : 16 / 81 * u02 ^ 2 ≤ a p ^ 2 * u02 ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [ha_ge]) (sq_nonneg u02)
    have h11' : 8 / 9 * u11 ^ 2 ≤ 2 * a p * u11 ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [ha_ge]) (sq_nonneg u11)
    have hax_bnd : -2 * ax * u11 * uy ≤ 4 / 9 * u11 ^ 2 + 9 / 4 * ax ^ 2 * uy ^ 2 := by
      linarith only [sq_nonneg (2 / 3 * u11 + 3 / 2 * ax * uy)]
    have hay_bnd : 2 * ay * u20 * uy ≤ 1 / 2 * u20 ^ 2 + 2 * ay ^ 2 * uy ^ 2 := by
      nlinarith only [sq_nonneg (u20 - 2 * ay * uy)]
    have hmix_uy : (9 / 4 * ax ^ 2 + 2 * ay ^ 2) * uy ^ 2 ≤ K_c * uy ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hax_sq, hay_sq, hKc_ge]) (sq_nonneg uy)
    have hgrad_pos : 0 ≤ K_c * ux ^ 2 := mul_nonneg hKc_nn (sq_nonneg ux)
    dsimp only [L_int, R_int]
    change (16 / 81 : ℝ) * (u20 ^ 2 + u11 ^ 2 + u02 ^ 2) ≤
      P_sq p - 2 * F₁ p + 2 * F₂ p + K_c * (ux ^ 2 + uy ^ 2)
    rw [hcancel]
    linarith only [ha2', h11', hax_bnd, hay_bnd, hmix_uy, hgrad_pos,
      sq_nonneg u20, sq_nonneg u11, sq_nonneg u02]
  have hint_le := setIntegral_mono_on (cont_integrableOn_of_isBounded hQ_bdd hL_cont)
    (cont_integrableOn_of_isBounded hQ_bdd hR_cont) hQ_meas hpt
  have hP_int := cont_integrableOn_of_isBounded hQ_bdd hP_cont
  have hF₁_int := cont_integrableOn_of_isBounded hQ_bdd hF₁_cont
  have hF₂_int := cont_integrableOn_of_isBounded hQ_bdd hF₂_cont
  have hgrad_int := cont_integrableOn_of_isBounded hQ_bdd hgrad_cont
  have hR_eval : ∫ p in Q, R_int p =
      (∫ p in Q, P_sq p) + K_c * ∫ p in Q,
        (planarPartialX w p.1 p.2 ^ 2 + planarPartialY w p.1 p.2 ^ 2) := by
    have h1 := integral_add ((hP_int.sub (hF₁_int.const_mul 2)).add (hF₂_int.const_mul 2))
      (hgrad_int.const_mul K_c)
    have h2 := integral_add (hP_int.sub (hF₁_int.const_mul 2)) (hF₂_int.const_mul 2)
    have h3 := integral_sub hP_int (hF₁_int.const_mul 2)
    change ∫ p in Q, ((P_sq p - 2 * F₁ p) + 2 * F₂ p) +
        K_c * (planarPartialX w p.1 p.2 ^ 2 + planarPartialY w p.1 p.2 ^ 2) = _
    erw [h1, h2, h3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, hF₁_zero, hF₂_zero]; ring
  rw [hR_eval, show ∫ p in Q, L_int p = (16 / 81 : ℝ) * ∫ p in Q,
      (planarIteratedPartial 2 0 w p.1 p.2 ^ 2 +
        planarIteratedPartial 1 1 w p.1 p.2 ^ 2 +
        planarIteratedPartial 0 2 w p.1 p.2 ^ 2) from integral_const_mul _ _] at hint_le
  have hP_eq_col : ∫ p in Q, P_sq p = ∫ p in Q,
      (planarIteratedPartial 2 0 w p.1 p.2 +
        (collarJacobian X Y p.1 p.2)⁻¹ ^ 2 * planarIteratedPartial 0 2 w p.1 p.2) ^ 2 :=
    setIntegral_congr_fun hQ_meas fun p hp ↦ by dsimp only [P_sq]; rw [ha_eq p.1 hp.1 p.2]
  have hP_col_int : IntegrableOn (fun p : ℝ × ℝ ↦
      (planarIteratedPartial 2 0 w p.1 p.2 +
        (collarJacobian X Y p.1 p.2)⁻¹ ^ 2 * planarIteratedPartial 0 2 w p.1 p.2) ^ 2) Q :=
    hP_int.congr_fun (fun p hp ↦ by dsimp only [P_sq]; rw [ha_eq p.1 hp.1 p.2]) hQ_meas
  have hKc_ge1 : 1 ≤ K_c := le_max_left _ _
  have hP_nn : 0 ≤ ∫ p in Q, P_sq p := setIntegral_nonneg hQ_meas fun _ _ ↦ sq_nonneg _
  have hrhs_le : (∫ p in Q, P_sq p) + K_c * ∫ p in Q,
        (planarPartialX w p.1 p.2 ^ 2 + planarPartialY w p.1 p.2 ^ 2) ≤
      K_c * ∫ p in Q, ((planarIteratedPartial 2 0 w p.1 p.2 +
        (collarJacobian X Y p.1 p.2)⁻¹ ^ 2 * planarIteratedPartial 0 2 w p.1 p.2) ^ 2 +
        planarPartialX w p.1 p.2 ^ 2 + planarPartialY w p.1 p.2 ^ 2) := by
    have hsplit : (fun p : ℝ × ℝ ↦ (planarIteratedPartial 2 0 w p.1 p.2 +
          (collarJacobian X Y p.1 p.2)⁻¹ ^ 2 * planarIteratedPartial 0 2 w p.1 p.2) ^ 2 +
          planarPartialX w p.1 p.2 ^ 2 + planarPartialY w p.1 p.2 ^ 2) =
        fun p ↦ (planarIteratedPartial 2 0 w p.1 p.2 +
          (collarJacobian X Y p.1 p.2)⁻¹ ^ 2 * planarIteratedPartial 0 2 w p.1 p.2) ^ 2 +
          (planarPartialX w p.1 p.2 ^ 2 + planarPartialY w p.1 p.2 ^ 2) :=
      funext fun _ ↦ by ring
    rw [hsplit, integral_add hP_col_int hgrad_int, ← hP_eq_col]
    nlinarith only [hKc_ge1, hP_nn]
  linarith only [hint_le, hrhs_le]

end CollarBoxH2

end PaperLib.SingularReactionDiffusion

end
