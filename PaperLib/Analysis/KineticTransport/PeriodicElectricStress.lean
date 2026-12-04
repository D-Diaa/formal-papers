/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.PeriodicBox
public import PaperLib.Analysis.KineticTransport.PeriodicVlasovPoisson
public import PaperLib.Analysis.KineticTransport.VlasovMoments

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Periodic Electrostatic Stress Integration by Parts and Potential-Pairing Evolution

In Lean with standard axioms, stationary and evolutionary periodic electrostatic identities on
$[0, L]^d$ required for Brenier's modulated energy identity:

1. **Parametric box-integral differentiation**: dominated differentiation under $\int_{[0, L]^d}$ on
   convex time sets $I \subseteq \mathbb{R}$, together with joint spacetime continuity of spatial
   gradients and mixed partial derivatives $\nabla_x \partial_t \psi$ for $C^2$ potentials.
2. **Stationary $C^2$ Clairaut Maxwell-stress identity**:
   `KineticTransport.setIntegral_periodicBox_neg_laplacian_mul_inner_neg_grad`, proving
   $-\int_{[0, L]^d} (-\Delta \delta\varphi)\langle u_e, -\nabla\delta\varphi\rangle\, dx =
   \int_{[0, L]^d} (\langle D u_e \, \delta E, \delta E\rangle -
   \frac{1}{2}(\nabla \cdot u_e)\|\delta E\|^2)\, dx$ using only $C^2$ regularity of $\delta\varphi$
   and $C^1$ regularity of $u_e$ (avoiding third derivatives of $\delta\varphi$).
3. **Electrostatic cross and Euler–Poisson self-energy evolution**:
   `KineticTransport.hasDerivWithinAt_periodicBox_electric_cross` and
   `KineticTransport.hasDerivWithinAt_periodicBox_electric_ep_self`, differentiating
   $\int_{[0, L]^d} \langle \nabla\varphi, \nabla\psi_e\rangle\, dx$ and
   $\frac{1}{2}\int_{[0, L]^d} \|\nabla\psi_e\|^2\, dx$ via Green's identity against the Vlasov and
   Euler–Poisson continuity equations without assuming any Poisson PDE on $\partial_t \varphi$ or
   $\partial_t \psi_e$.

## Main declarations

* `KineticTransport.hasDerivWithinAt_setIntegral_periodicBox`.
* `KineticTransport.setIntegral_periodicBox_neg_laplacian_mul_inner_neg_grad`.
* `KineticTransport.hasDerivWithinAt_periodicBox_electric_cross`,
  `KineticTransport.hasDerivWithinAt_periodicBox_electric_ep_self`.
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open Filter Function MeasureTheory Metric Module Set Topology
open PaperLib.Analysis.KineticTransport
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Parametric Differentiation on Periodic Boxes -/

section ParametricBoxCalculus

/-- Dominated differentiation of a periodic box integral $\int_{[0, L]^d} g(s, x)\, dx$ along a
convex time domain $I \subseteq \mathbb{R}$. -/
theorem hasDerivWithinAt_setIntegral_periodicBox {d : ℕ} {L : ℝ} (hL : 0 < L)
    {I : Set ℝ} (hI_conv : Convex ℝ I) {g g' : ℝ → Ed(d) → ℝ}
    (hg_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ g p.1 p.2) (I ×ˢ univ))
    (hg'_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ g' p.1 p.2) (I ×ˢ univ))
    (hg_deriv : ∀ s ∈ I, ∀ x, HasDerivWithinAt (fun r ↦ g r x) (g' s x) I s)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ ∫ x in periodicBox d L, g s x)
      (∫ x in periodicBox d L, g' t x) I t := by
  classical
  by_cases hI_nt : I.Nontrivial
  · obtain ⟨a, b, _, htab, hKI, hK_nhds⟩ :=
      exists_Icc_subset_nhdsWithin_of_convex hI_conv hI_nt ht
    let K := Icc a b
    have hcomp : IsCompact (K ×ˢ periodicBox d L) := isCompact_Icc.prod (isCompact_periodicBox d L)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
      (hg'_cont.mono fun p hp ↦ ⟨hKI hp.1, mem_univ _⟩)
    let μ : Measure (Ed(d)) := volume.restrict (periodicBox d L)
    have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using measure_periodicBox_lt_top d L⟩
    let F : ℝ → Ed(d) → ℝ := fun s x ↦ if x ∈ periodicBox d L then g s x else 0
    let F' : ℝ → Ed(d) → ℝ := fun s x ↦ if x ∈ periodicBox d L then g' s x else 0
    have h_eq : ∀ s, (∫ x in periodicBox d L, g s x) = ∫ x, F s x ∂μ := fun s ↦ by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_periodicBox d L)] with x hx
      dsimp only [F]; split_ifs; rfl
    have h'_eq : (∫ x in periodicBox d L, g' t x) = ∫ x, F' t x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_periodicBox d L)] with x hx
      dsimp only [F']; split_ifs; rfl
    simp_rw [h_eq, h'_eq]
    refine hasDerivWithinAt_integral_of_dominated_nhdsWithin (μ := μ) (I := I) (K := K)
      (F := F) (F' := F') (bound := fun _ ↦ C) htab (convex_Icc a b) hK_nhds ?_ ?_ ?_
      (integrable_const C) ?_
    · exact fun s hs ↦ ((hg_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨hKI hs, mem_univ _⟩).aestronglyMeasurable).indicator
        (measurableSet_periodicBox d L) |>.congr (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ periodicBox d L
          · dsimp only [F]; rw [indicator_of_mem hx]; split_ifs; rfl
          · dsimp only [F]; rw [indicator_of_notMem hx]; split_ifs; rfl)
    · have hgt : IntegrableOn (fun x ↦ g t x) (periodicBox d L) :=
        (hg_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨ht, mem_univ _⟩).continuousOn.integrableOn_compact (isCompact_periodicBox d L)
      refine hgt.congr_fun (fun x hx ↦ ?_) (measurableSet_periodicBox d L)
      dsimp only [F]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hx h).symm
    · refine fun s hs x ↦ ?_
      by_cases hx : x ∈ periodicBox d L
      · dsimp only [F']; split_ifs; exact hC (s, x) ⟨hs, hx⟩
      · dsimp only [F']; split_ifs
        rw [norm_zero]
        exact (norm_nonneg _).trans (hC (t, 0) ⟨htab, zero_mem_periodicBox hL.le⟩)
    · refine fun s hs x ↦ ?_
      by_cases hx : x ∈ periodicBox d L
      · dsimp only [F, F']; split_ifs
        exact (hg_deriv s (hKI hs) x).mono hKI
      · dsimp only [F, F']; split_ifs
        exact hasDerivWithinAt_const s K (0 : ℝ)
  · have hI_eq : I = {t} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht, fun y hy ↦ by_contra fun hne ↦ hI_nt ⟨y, hy, t, ht, hne⟩⟩
    rw [hI_eq, hasDerivWithinAt_iff_tendsto_slope]
    simp

/-- `UniqueDiffOn` for $I \times E$ when $I \subseteq \mathbb{R}$ is convex and nontrivial. -/
theorem uniqueDiffOn_prod_univ_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_nt : I.Nontrivial) :
    UniqueDiffOn ℝ (I ×ˢ (univ : Set E)) := by
  refine UniqueDiffOn.prod (fun t ht ↦ ?_) uniqueDiffOn_univ
  obtain ⟨a, b, hab, htab, hsub, _⟩ := exists_Icc_subset_nhdsWithin_of_convex hI_conv hI_nt ht
  exact (uniqueDiffOn_Icc hab t htab).mono hsub

/-- Joint continuity of $\nabla_x \psi$ on $I \times \mathbb{R}^d$ for a $C^2$ potential $\psi$. -/
theorem continuousOn_spatialGrad_c2 {d : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_nt : I.Nontrivial) {ψ : ℝ → Ed(d) → ℝ}
    (hψ_cd : ContDiffOn ℝ 2 (fun p : ℝ × Ed(d) ↦ ψ p.1 p.2) (I ×ˢ univ))
    (hψ_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ ψ p.1 p.2) (t, x)) :
    ContinuousOn (fun p : ℝ × Ed(d) ↦ spatialGrad d (ψ p.1) p.2) (I ×ˢ univ) := by
  let Φ : ℝ × Ed(d) → ℝ := fun p ↦ ψ p.1 p.2
  let S : Set (ℝ × Ed(d)) := I ×ˢ univ
  have hUD := uniqueDiffOn_prod_univ_convex (E := Ed(d)) hI_conv hI_nt
  have hΦ_d1 : ContinuousOn (fderiv ℝ Φ) S := by
    refine (hψ_cd.continuousOn_fderivWithin hUD (by norm_num)).congr fun p hp ↦ ?_
    exact ((hψ_diff p.1 hp.1 p.2).fderivWithin (hUD p hp)).symm
  have hcoord : ∀ i : Fin d, ContinuousOn (fun p : ℝ × Ed(d) ↦ spatialGrad d (ψ p.1) p.2 i) S :=
    fun i ↦ by
      refine (hΦ_d1.clm_apply
        (continuousOn_const (c := ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))).congr
        fun p hp ↦ ?_
      rw [spatialGrad_apply]
      have hcomp := ((hψ_diff p.1 hp.1 p.2).hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv
      exact congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hcomp
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
    (continuousOn_pi.mpr hcoord)

/-- Joint continuity of $\nabla_x (\partial_t \psi)$ on $I \times \mathbb{R}^d$ for a $C^2$
potential $\psi$. -/
theorem continuousOn_spatialGrad_time_deriv_c2 {d : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_nt : I.Nontrivial) {ψ : ℝ → Ed(d) → ℝ}
    (hψ_cd : ContDiffOn ℝ 2 (fun p : ℝ × Ed(d) ↦ ψ p.1 p.2) (I ×ˢ univ))
    (hψ_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ ψ p.1 p.2) (t, x)) :
    ContinuousOn (fun p : ℝ × Ed(d) ↦ spatialGrad d (fun y ↦ deriv (fun s ↦ ψ s y) p.1) p.2)
      (I ×ˢ univ) := by
  let Ψ : ℝ × Ed(d) → ℝ := fun p ↦ ψ p.1 p.2
  let S : Set (ℝ × Ed(d)) := I ×ˢ univ
  have hUD := uniqueDiffOn_prod_univ_convex (E := Ed(d)) hI_conv hI_nt
  have hdt_cdOn : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) ↦ deriv (fun s ↦ ψ s p.2) p.1) S := by
    have hΨ_d1 : ContDiffOn ℝ 1 (fderivWithin ℝ Ψ S) S := hψ_cd.fderivWithin hUD (by norm_num)
    exact (hΨ_d1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : Ed(d)))))).congr fun q hq ↦ by
      rw [(hψ_diff q.1 hq.1 q.2).fderivWithin (hUD q hq)]
      have harg : HasDerivAt (fun s : ℝ ↦ (s, q.2)) (1, (0 : Ed(d))) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact ((hψ_diff q.1 hq.1 q.2).hasFDerivAt.comp_hasDerivAt q.1 harg).deriv
  have hdt_d := hdt_cdOn.continuousOn_fderivWithin hUD le_rfl
  have hcoord : ∀ i : Fin d, ContinuousOn (fun p : ℝ × Ed(d) ↦
      spatialGrad d (fun y ↦ deriv (fun s ↦ ψ s y) p.1) p.2 i) S := fun i ↦ by
    refine (hdt_d.clm_apply
      (continuousOn_const (c := ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))))).congr
      fun p hp ↦ ?_
    rw [spatialGrad_apply]
    have hd_x : ContDiff ℝ 1 (fun y ↦ deriv (fun s ↦ ψ s y) p.1) := by
      rw [← contDiffOn_univ]
      exact hdt_cdOn.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hp.1, mem_univ _⟩
    have harg : HasFDerivWithinAt (fun y : Ed(d) ↦ (p.1, y))
        (ContinuousLinearMap.inr ℝ ℝ (Ed(d))) univ p.2 :=
      (hasFDerivWithinAt_const p.1 p.2 univ).prodMk (hasFDerivWithinAt_id p.2 univ)
    have h1 : HasFDerivWithinAt (fun y ↦ deriv (fun s ↦ ψ s y) p.1)
        ((fderivWithin ℝ (fun q : ℝ × Ed(d) ↦ deriv (fun s ↦ ψ s q.2) q.1) S p).comp
          (ContinuousLinearMap.inr ℝ ℝ (Ed(d)))) univ p.2 := by
      have hd_p := ((hdt_cdOn p hp).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
      have hsub : Set.MapsTo (fun y : Ed(d) ↦ (p.1, y)) univ S := fun _ _ ↦ ⟨hp.1, mem_univ _⟩
      exact hd_p.comp p.2 harg hsub
    rw [hasFDerivWithinAt_univ] at h1
    have heq := h1.unique (hd_x.differentiable one_ne_zero p.2).hasFDerivAt
    exact congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) heq.symm
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
    (continuousOn_pi.mpr hcoord)

/-- Joint continuity of $\partial_t g$ on $I \times \mathbb{R}^d$ for a $C^1$ scalar field $g$. -/
theorem continuousOn_time_deriv_scalar_c1 {d : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_nt : I.Nontrivial) {g : ℝ → Ed(d) → ℝ}
    (hg_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) ↦ g p.1 p.2) (I ×ˢ univ))
    (hg_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ g p.1 p.2) (t, x)) :
    ContinuousOn (fun p : ℝ × Ed(d) ↦ deriv (fun s ↦ g s p.2) p.1) (I ×ˢ univ) := by
  let G : ℝ × Ed(d) → ℝ := fun p ↦ g p.1 p.2
  let S : Set (ℝ × Ed(d)) := I ×ˢ univ
  have hUD := uniqueDiffOn_prod_univ_convex (E := Ed(d)) hI_conv hI_nt
  have hG_d : ContinuousOn (fderiv ℝ G) S := by
    refine (hg_cd.continuousOn_fderivWithin hUD le_rfl).congr fun p hp ↦ ?_
    exact ((hg_diff p.1 hp.1 p.2).fderivWithin (hUD p hp)).symm
  refine (hG_d.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : Ed(d)))))).congr fun p hp ↦ ?_
  have harg : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, (0 : Ed(d))) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact ((hg_diff p.1 hp.1 p.2).hasFDerivAt.comp_hasDerivAt p.1 harg).deriv

/-- Joint continuity of $\partial_t u$ on $I \times \mathbb{R}^d$ for a $C^1$ vector field $u$. -/
theorem continuousOn_time_deriv_vec_c1 {d : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_nt : I.Nontrivial) {u : ℝ → Ed(d) → Ed(d)}
    (hu_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) ↦ u p.1 p.2) (I ×ˢ univ))
    (hu_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ u p.1 p.2) (t, x)) :
    ContinuousOn (fun p : ℝ × Ed(d) ↦ deriv (fun s ↦ u s p.2) p.1) (I ×ˢ univ) := by
  let U : ℝ × Ed(d) → Ed(d) := fun p ↦ u p.1 p.2
  let S : Set (ℝ × Ed(d)) := I ×ˢ univ
  have hUD := uniqueDiffOn_prod_univ_convex (E := Ed(d)) hI_conv hI_nt
  have hU_d : ContinuousOn (fderiv ℝ U) S := by
    refine (hu_cd.continuousOn_fderivWithin hUD le_rfl).congr fun p hp ↦ ?_
    exact ((hu_diff p.1 hp.1 p.2).fderivWithin (hUD p hp)).symm
  refine (hU_d.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : Ed(d)))))).congr fun p hp ↦ ?_
  have harg : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, (0 : Ed(d))) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact ((hu_diff p.1 hp.1 p.2).hasFDerivAt.comp_hasDerivAt p.1 harg).deriv

/-- Joint continuity of $(D_x u(t, x))\, w(t, x)$ on $I \times \mathbb{R}^d$ for a $C^1$ vector
field $u$ and continuous direction $w$. -/
theorem continuousOn_spatial_fderiv_vec_c1 {d : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_nt : I.Nontrivial) {u : ℝ → Ed(d) → Ed(d)}
    (hu_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) ↦ u p.1 p.2) (I ×ˢ univ))
    (hu_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ u p.1 p.2) (t, x))
    (w : ℝ × Ed(d) → Ed(d)) (hw : ContinuousOn w (I ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Ed(d) ↦ fderiv ℝ (u p.1) p.2 (w p)) (I ×ˢ univ) := by
  let U : ℝ × Ed(d) → Ed(d) := fun p ↦ u p.1 p.2
  let S : Set (ℝ × Ed(d)) := I ×ˢ univ
  have hUD := uniqueDiffOn_prod_univ_convex (E := Ed(d)) hI_conv hI_nt
  have hU_d : ContinuousOn (fderiv ℝ U) S := by
    refine (hu_cd.continuousOn_fderivWithin hUD le_rfl).congr fun p hp ↦ ?_
    exact ((hu_diff p.1 hp.1 p.2).fderivWithin (hUD p hp)).symm
  have harg_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ ((0 : ℝ), w p)) S :=
    continuousOn_const.prodMk hw
  refine (hU_d.clm_apply harg_c).congr fun p hp ↦ ?_
  have harg : HasFDerivAt (fun y : Ed(d) ↦ (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ (Ed(d))) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hcomp := ((hu_diff p.1 hp.1 p.2).hasFDerivAt.comp p.2 harg).fderiv
  exact congrArg (fun L : Ed(d) →L[ℝ] Ed(d) ↦ L (w p)) hcomp

/-- Time derivative within $I$ of a differentiable spacetime vector field $u$. -/
theorem hasDerivWithinAt_c1_vec {d : ℕ} {I : Set ℝ} {u : ℝ → Ed(d) → Ed(d)}
    (hu_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ u p.1 p.2) (t, x))
    {t : ℝ} (ht : t ∈ I) (x : Ed(d)) :
    HasDerivWithinAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) I t := by
  have harg : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : Ed(d))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hda : DifferentiableAt ℝ (fun s ↦ u s x) t := by
    simpa only [Function.comp_def] using (hu_diff t ht x).comp t harg.differentiableAt
  exact hda.hasDerivAt.hasDerivWithinAt

/-- Time derivative within $I$ of a differentiable spacetime scalar field $g$. -/
theorem hasDerivWithinAt_c1_scalar {d : ℕ} {I : Set ℝ} {g : ℝ → Ed(d) → ℝ}
    (hg_diff : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ g p.1 p.2) (t, x))
    {t : ℝ} (ht : t ∈ I) (x : Ed(d)) :
    HasDerivWithinAt (fun s ↦ g s x) (deriv (fun s ↦ g s x) t) I t := by
  have harg : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : Ed(d))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hda : DifferentiableAt ℝ (fun s ↦ g s x) t := by
    simpa only [Function.comp_def] using (hg_diff t ht x).comp t harg.differentiableAt
  exact hda.hasDerivAt.hasDerivWithinAt

/-- Finite-sum closure of `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_finsetSum {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) {f : ι → ℝ → E} {f' : ι → E} {A : Set ℝ} {t : ℝ}
    (h : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) A t) :
    HasDerivWithinAt (fun r ↦ ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) A t := by
  classical
  induction s using Finset.induction with
  | empty => simp [hasDerivWithinAt_const]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end ParametricBoxCalculus

/-! ### 2. Stationary $C^2$ Clairaut Electric Stress Identity -/

section ClairautStress

/-- Electric Maxwell-stress integration-by-parts identity using only $C^2$ Clairaut symmetry of
$\delta\varphi$:
$-\int_{[0, L]^d} (-\Delta \delta\varphi) \langle u_e, -\nabla \delta\varphi\rangle\, dx =
\int_{[0, L]^d} \bigl(\langle D u_e \, \delta E, \delta E\rangle - \frac{1}{2}(\nabla \cdot u_e)
\|\delta E\|^2\bigr)\, dx$. -/
theorem setIntegral_periodicBox_neg_laplacian_mul_inner_neg_grad {d : ℕ} {L : ℝ} (hL : 0 < L)
    {u_e : Ed(d) → Ed(d)} {δφ : Ed(d) → ℝ}
    (hu : ContDiff ℝ 1 u_e) (hδφ : ContDiff ℝ 2 δφ)
    (hu_per : IsBoxPeriodic d L u_e) (hδφ_per : IsBoxPeriodic d L δφ) :
    -∫ x in periodicBox d L,
        (-spatialLaplacian d δφ x) * ⟪u_e x, -spatialGrad d δφ x⟫ =
      ∫ x in periodicBox d L,
        (⟪fderiv ℝ u_e x (-spatialGrad d δφ x), -spatialGrad d δφ x⟫ -
          (1 / 2 : ℝ) * spatialDiv d u_e x * ‖-spatialGrad d δφ x‖ ^ 2) := by
  have hK := isCompact_periodicBox d L
  have hgrad_cd : ContDiff ℝ 1 (spatialGrad d δφ) := contDiff_spatialGrad hδφ (by norm_num)
  have hgrad_per : IsBoxPeriodic d L (spatialGrad d δφ) := hδφ_per.spatialGrad
  have hid_j : ∀ j : Fin d,
      ∫ x in periodicBox d L,
        fderiv ℝ (fun y ↦ spatialGrad d δφ y j) x (EuclideanSpace.single j 1) *
          ⟪u_e x, spatialGrad d δφ x⟫ =
      -∫ x in periodicBox d L,
        spatialGrad d δφ x j *
          (⟪fderiv ℝ u_e x (EuclideanSpace.single j 1), spatialGrad d δφ x⟫ +
            ⟪u_e x, fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1)⟫) := fun j ↦ by
    have hgj_cd : ContDiff ℝ 1 (fun y ↦ spatialGrad d δφ y j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hgrad_cd
    have hin_cd : ContDiff ℝ 1 (fun y ↦ ⟪u_e y, spatialGrad d δφ y⟫) := hu.inner ℝ hgrad_cd
    have hibp := setIntegral_periodicBox_mul_fderiv_eq_neg hL hgj_cd hin_cd
      (hgrad_per.comp (fun v : Ed(d) ↦ v j)) (hu_per.inner hgrad_per) j
    have hin_fd : ∀ x, fderiv ℝ (fun y ↦ ⟪u_e y, spatialGrad d δφ y⟫) x
        (EuclideanSpace.single j 1) =
        ⟪fderiv ℝ u_e x (EuclideanSpace.single j 1), spatialGrad d δφ x⟫ +
          ⟪u_e x, fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1)⟫ := fun x ↦ by
      have hu_d : HasFDerivAt u_e (fderiv ℝ u_e x) x :=
        (hu.differentiable one_ne_zero x).hasFDerivAt
      have hg_d : HasFDerivAt (spatialGrad d δφ) (fderiv ℝ (spatialGrad d δφ) x) x :=
        (hgrad_cd.differentiable one_ne_zero x).hasFDerivAt
      have hd := hu_d.inner ℝ hg_d
      rw [hd.fderiv]
      simp [fderivInnerCLM_apply, real_inner_comm]
      ring
    have hcomm_rhs : ∫ x in periodicBox d L,
        spatialGrad d δφ x j * fderiv ℝ (fun y ↦ ⟪u_e y, spatialGrad d δφ y⟫) x
          (EuclideanSpace.single j 1) =
        ∫ x in periodicBox d L, spatialGrad d δφ x j *
          (⟪fderiv ℝ u_e x (EuclideanSpace.single j 1), spatialGrad d δφ x⟫ +
            ⟪u_e x, fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1)⟫) :=
      setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ by rw [hin_fd x]
    have hibp' := congrArg Neg.neg hibp
    rw [neg_neg] at hibp'
    rw [← hibp', hcomm_rhs]
  have hclairaut : ∀ (x : Ed(d)) (i j : Fin d),
      fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1) i =
        fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single i 1) j := fun x i j ↦ by
    have hs : IsSymmSndFDerivAt ℝ δφ x := (hδφ.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
    have hcmp : ∀ k m : Fin d, fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single k 1) m =
        fderiv ℝ (fderiv ℝ δφ) x (EuclideanSpace.single k 1) (EuclideanSpace.single m 1) :=
      fun k m ↦ by
        rw [← fderiv_coord_apply (hgrad_cd.differentiable one_ne_zero x) m]
        have heq : (fun y ↦ spatialGrad d δφ y m) =
            fun y ↦ fderiv ℝ δφ y (EuclideanSpace.single m 1) := rfl
        rw [heq]
        have h1 : ContDiffAt ℝ 1 (fderiv ℝ δφ) x :=
          (hδφ.contDiffAt (n := 2)).fderiv_right (by norm_num)
        have hres := ((h1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
          (hasFDerivAt_const (EuclideanSpace.single m (1 : ℝ)) x)).fderiv
        have hres' : fderiv ℝ (fun y ↦ fderiv ℝ δφ y (EuclideanSpace.single m 1)) x =
            (fderiv ℝ (fderiv ℝ δφ) x).flip (EuclideanSpace.single m 1) := by
          rw [hres, ContinuousLinearMap.comp_zero, zero_add]
        exact congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1)) hres'
    rw [hcmp j i, hcmp i j]
    exact hs (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hsym_term : ∀ j : Fin d,
      ∫ x in periodicBox d L,
        spatialGrad d δφ x j *
          ⟪u_e x, fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1)⟫ =
      ∫ x in periodicBox d L,
        -(1 / 2 : ℝ) * spatialDiv d u_e x * (spatialGrad d δφ x j) ^ 2 := fun j ↦ by
    have hint_k : ∀ k ∈ Finset.univ, IntegrableOn (fun x ↦
        u_e x k * (spatialGrad d δφ x j *
          fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1) k)) (periodicBox d L) :=
      fun k _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hu.continuous).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hgrad_cd.continuous).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
            ((hgrad_cd.continuous_fderiv one_ne_zero).clm_apply
              continuous_const)))).continuousOn.integrableOn_compact hK
    have hsplit_inner : ∫ x in periodicBox d L,
        spatialGrad d δφ x j *
          ⟪u_e x, fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1)⟫ =
        ∑ k : Fin d, ∫ x in periodicBox d L,
          u_e x k * (spatialGrad d δφ x j *
            fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1) k) := by
      have hcon : ∫ x in periodicBox d L,
          spatialGrad d δφ x j *
            ⟪u_e x, fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1)⟫ =
          ∫ x in periodicBox d L, ∑ k : Fin d,
            u_e x k * (spatialGrad d δφ x j *
              fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1) k) := by
        refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]; ring
      rw [hcon, integral_finsetSum _ hint_k]
    have hterm_k : ∀ k : Fin d,
        ∫ x in periodicBox d L,
          u_e x k * (spatialGrad d δφ x j *
            fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1) k) =
        -(1 / 2 : ℝ) * ∫ x in periodicBox d L,
          fderiv ℝ (fun y ↦ u_e y k) x (EuclideanSpace.single k 1) *
            (spatialGrad d δφ x j) ^ 2 := fun k ↦ by
      have hgj_cd : ContDiff ℝ 1 (fun y ↦ spatialGrad d δφ y j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hgrad_cd
      have hgj_per : IsBoxPeriodic d L (fun y ↦ spatialGrad d δφ y j) :=
        hgrad_per.comp (fun v : Ed(d) ↦ v j)
      have huk_cd : ContDiff ℝ 1 (fun y ↦ u_e y k) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hu
      have huk_per : IsBoxPeriodic d L (fun y ↦ u_e y k) := hu_per.comp (fun v : Ed(d) ↦ v k)
      have hibp := setIntegral_periodicBox_mul_fderiv_eq_neg hL huk_cd (hgj_cd.mul hgj_cd)
        huk_per (hgj_per.mul hgj_per) k
      have hfd_sq : ∀ x, fderiv ℝ (fun y ↦ spatialGrad d δφ y j * spatialGrad d δφ y j) x
          (EuclideanSpace.single k 1) =
          2 * (spatialGrad d δφ x j *
            fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1) k) := fun x ↦ by
        rw [fderiv_fun_mul (hgj_cd.differentiable one_ne_zero x)
          (hgj_cd.differentiable one_ne_zero x)]
        simp only [add_apply, smul_apply, smul_eq_mul]
        rw [fderiv_coord_apply (hgrad_cd.differentiable one_ne_zero x) j, hclairaut x j k]
        ring
      have h1 : ∫ x in periodicBox d L, u_e x k * (spatialGrad d δφ x j *
          fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1) k) =
          (1 / 2 : ℝ) * ∫ x in periodicBox d L, u_e x k *
            fderiv ℝ (fun y ↦ spatialGrad d δφ y j * spatialGrad d δφ y j) x
              (EuclideanSpace.single k 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
        rw [hfd_sq x]; ring
      rw [h1, hibp]
      have h2 : ∫ x in periodicBox d L,
            fderiv ℝ (fun y ↦ u_e y k) x (EuclideanSpace.single k 1) *
              (spatialGrad d δφ x j * spatialGrad d δφ x j) =
          ∫ x in periodicBox d L,
            fderiv ℝ (fun y ↦ u_e y k) x (EuclideanSpace.single k 1) *
              (spatialGrad d δφ x j) ^ 2 :=
        setIntegral_congr_fun (measurableSet_periodicBox d L) fun _ _ ↦ by ring
      rw [h2]; ring
    rw [hsplit_inner]
    have hint_k2 : ∀ k ∈ Finset.univ, IntegrableOn (fun x ↦
        -(1 / 2 : ℝ) * (fderiv ℝ (fun y ↦ u_e y k) x (EuclideanSpace.single k 1) *
          (spatialGrad d δφ x j) ^ 2)) (periodicBox d L) := fun k _ ↦
      ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hu).continuous_fderiv
        one_ne_zero).clm_apply continuous_const |>.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hgrad_cd.continuous).pow 2) |>.const_mul
        (-(1 / 2 : ℝ))).continuousOn.integrableOn_compact hK
    have hcon_sum : ∑ k : Fin d, ∫ x in periodicBox d L,
          u_e x k * (spatialGrad d δφ x j *
            fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1) k) =
        ∑ k : Fin d, ∫ x in periodicBox d L,
          -(1 / 2 : ℝ) * (fderiv ℝ (fun y ↦ u_e y k) x (EuclideanSpace.single k 1) *
            (spatialGrad d δφ x j) ^ 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hterm_k k, ← integral_const_mul]
    rw [hcon_sum, ← integral_finsetSum _ hint_k2]
    refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
    rw [spatialDiv_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint_lap_j : ∀ j ∈ Finset.univ, IntegrableOn (fun x ↦
      fderiv ℝ (fun y ↦ spatialGrad d δφ y j) x (EuclideanSpace.single j 1) *
        ⟪u_e x, spatialGrad d δφ x⟫) (periodicBox d L) := fun j _ ↦
    ((((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hgrad_cd).continuous_fderiv
      one_ne_zero).clm_apply continuous_const |>.mul
      (hu.continuous.inner hgrad_cd.continuous)).continuousOn.integrableOn_compact hK
  have hint_a : ∀ j ∈ Finset.univ, IntegrableOn (fun x ↦
      spatialGrad d δφ x j *
        ⟪fderiv ℝ u_e x (EuclideanSpace.single j 1), spatialGrad d δφ x⟫) (periodicBox d L) :=
    fun j _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hgrad_cd.continuous).mul
      (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
        hgrad_cd.continuous)).continuousOn.integrableOn_compact hK
  have hint_b : ∀ j ∈ Finset.univ, IntegrableOn (fun x ↦
      spatialGrad d δφ x j *
        ⟪u_e x, fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1)⟫) (periodicBox d L) :=
    fun j _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hgrad_cd.continuous).mul
      (hu.continuous.inner
        ((hgrad_cd.continuous_fderiv one_ne_zero).clm_apply
          continuous_const))).continuousOn.integrableOn_compact hK
  have hint_c : ∀ j ∈ Finset.univ, IntegrableOn (fun x ↦
      -(1 / 2 : ℝ) * spatialDiv d u_e x * (spatialGrad d δφ x j) ^ 2) (periodicBox d L) :=
    fun j _ ↦ ((continuous_const.mul (contDiff_spatialDiv hu
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hgrad_cd.continuous).pow
        2)).continuousOn.integrableOn_compact hK
  have hlhs_expand : -∫ x in periodicBox d L,
      (-spatialLaplacian d δφ x) * ⟪u_e x, -spatialGrad d δφ x⟫ =
      -∑ j : Fin d, ∫ x in periodicBox d L,
        fderiv ℝ (fun y ↦ spatialGrad d δφ y j) x (EuclideanSpace.single j 1) *
          ⟪u_e x, spatialGrad d δφ x⟫ := by
    have hcon : ∫ x in periodicBox d L,
        (-spatialLaplacian d δφ x) * ⟪u_e x, -spatialGrad d δφ x⟫ =
        ∫ x in periodicBox d L, ∑ j : Fin d,
          fderiv ℝ (fun y ↦ spatialGrad d δφ y j) x (EuclideanSpace.single j 1) *
            ⟪u_e x, spatialGrad d δφ x⟫ := by
      refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
      rw [← spatialDiv_spatialGrad_eq_spatialLaplacian, spatialDiv_apply, inner_neg_right,
        neg_mul_neg, Finset.sum_mul]
    rw [hcon, integral_finsetSum _ hint_lap_j]
  rw [hlhs_expand]
  have hsum_id : -∑ j : Fin d, ∫ x in periodicBox d L,
        fderiv ℝ (fun y ↦ spatialGrad d δφ y j) x (EuclideanSpace.single j 1) *
          ⟪u_e x, spatialGrad d δφ x⟫ =
      ∑ j : Fin d,
        ((∫ x in periodicBox d L, spatialGrad d δφ x j *
          ⟪fderiv ℝ u_e x (EuclideanSpace.single j 1), spatialGrad d δφ x⟫) +
        (∫ x in periodicBox d L, -(1 / 2 : ℝ) * spatialDiv d u_e x *
          (spatialGrad d δφ x j) ^ 2)) := by
    have hsplit : ∀ j : Fin d,
        ∫ x in periodicBox d L,
          spatialGrad d δφ x j *
            (⟪fderiv ℝ u_e x (EuclideanSpace.single j 1), spatialGrad d δφ x⟫ +
              ⟪u_e x, fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1)⟫) =
        (∫ x in periodicBox d L,
          spatialGrad d δφ x j *
            ⟪fderiv ℝ u_e x (EuclideanSpace.single j 1), spatialGrad d δφ x⟫) +
        (∫ x in periodicBox d L,
          spatialGrad d δφ x j *
            ⟪u_e x, fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1)⟫) := fun j ↦ by
      have hmul : (fun x ↦ spatialGrad d δφ x j *
          (⟪fderiv ℝ u_e x (EuclideanSpace.single j 1), spatialGrad d δφ x⟫ +
            ⟪u_e x, fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1)⟫)) =
          fun x ↦ spatialGrad d δφ x j *
            ⟪fderiv ℝ u_e x (EuclideanSpace.single j 1), spatialGrad d δφ x⟫ +
          spatialGrad d δφ x j *
            ⟪u_e x, fderiv ℝ (spatialGrad d δφ) x (EuclideanSpace.single j 1)⟫ :=
        funext fun _ ↦ mul_add _ _ _
      rw [hmul, integral_add (hint_a j (Finset.mem_univ j)) (hint_b j (Finset.mem_univ j))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hid_j j, neg_neg, hsplit j, hsym_term j]
  rw [hsum_id, Finset.sum_add_distrib, ← integral_finsetSum _ hint_a,
    ← integral_finsetSum _ hint_c]
  have hrhs_1 : ∫ x in periodicBox d L, ∑ j : Fin d,
      spatialGrad d δφ x j *
        ⟪fderiv ℝ u_e x (EuclideanSpace.single j 1), spatialGrad d δφ x⟫ =
      ∫ x in periodicBox d L, ⟪fderiv ℝ u_e x (-spatialGrad d δφ x), -spatialGrad d δφ x⟫ := by
    refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
    have hexp : spatialGrad d δφ x =
        ∑ j : Fin d, spatialGrad d δφ x j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
    calc ∑ j : Fin d, spatialGrad d δφ x j *
          ⟪fderiv ℝ u_e x (EuclideanSpace.single j 1), spatialGrad d δφ x⟫
        = ∑ j : Fin d, ⟪fderiv ℝ u_e x (spatialGrad d δφ x j • EuclideanSpace.single j 1),
            spatialGrad d δφ x⟫ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, real_inner_smul_left]
      _ = ⟪fderiv ℝ u_e x (∑ j : Fin d, spatialGrad d δφ x j • EuclideanSpace.single j 1),
            spatialGrad d δφ x⟫ := by
          rw [← sum_inner, ← map_sum]
      _ = ⟪fderiv ℝ u_e x (spatialGrad d δφ x), spatialGrad d δφ x⟫ := by rw [← hexp]
  have hrhs_2 : ∫ x in periodicBox d L, ∑ j : Fin d,
      -(1 / 2 : ℝ) * spatialDiv d u_e x * (spatialGrad d δφ x j) ^ 2 =
      ∫ x in periodicBox d L,
        -((1 / 2 : ℝ) * spatialDiv d u_e x * ‖-spatialGrad d δφ x‖ ^ 2) := by
    refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
    rw [norm_neg, EuclideanSpace.norm_sq_eq, ← Finset.mul_sum]
    simp_rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [hrhs_1, hrhs_2]
  have hint_tot1 : IntegrableOn (fun x ↦
      ⟪fderiv ℝ u_e x (-spatialGrad d δφ x), -spatialGrad d δφ x⟫) (periodicBox d L) :=
    (((hu.continuous_fderiv one_ne_zero).clm_apply
      hgrad_cd.continuous.neg).inner hgrad_cd.continuous.neg).continuousOn.integrableOn_compact
      hK
  have hint_tot2 : IntegrableOn (fun x ↦
      (1 / 2 : ℝ) * spatialDiv d u_e x * ‖-spatialGrad d δφ x‖ ^ 2) (periodicBox d L) :=
    ((continuous_const.mul (contDiff_spatialDiv hu
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).mul
      (hgrad_cd.continuous.neg.norm.pow 2)).continuousOn.integrableOn_compact hK
  have hneg_tot2 : IntegrableOn (fun x ↦
      -((1 / 2 : ℝ) * spatialDiv d u_e x * ‖-spatialGrad d δφ x‖ ^ 2)) (periodicBox d L) :=
    hint_tot2.neg
  rw [← integral_add hint_tot1 hneg_tot2]
  exact setIntegral_congr_fun (measurableSet_periodicBox d L) fun _ _ ↦ by ring

end ClairautStress

/-! ### 3. Periodic Electrostatic Cross and Self-Energy Evolution -/

section ElectricEvolution

private lemma continuousOn_neg_div_ep_flux {d : ℕ} {L : ℝ} {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_nt : I.Nontrivial)
    {ρ_e : ℝ → Ed(d) → ℝ} {u_e : ℝ → Ed(d) → Ed(d)} {ψ_e : ℝ → Ed(d) → ℝ}
    (hep : IsPeriodicPressurelessEPOn d L ρ_e u_e ψ_e I) :
    ContinuousOn (fun p : ℝ × Ed(d) ↦ -spatialDiv d (fun y ↦ ρ_e p.1 y • u_e p.1 y) p.2)
      (I ×ˢ univ) := by
  have hprod_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) ↦ ρ_e p.1 p.2 • u_e p.1 p.2) (I ×ˢ univ) :=
    hep.hρ_cd.smul hep.hu_cd
  have hUD := uniqueDiffOn_prod_univ_convex (E := Ed(d)) hI_conv hI_nt
  have hdiff_prod : ∀ s ∈ I, ∀ x,
      DifferentiableAt ℝ (fun p : ℝ × Ed(d) ↦ ρ_e p.1 p.2 • u_e p.1 p.2) (s, x) :=
    fun s hs x ↦ (hep.hρ_diff s hs x).smul (hep.hu_diff s hs x)
  have hfd_cont : ContinuousOn (fderiv ℝ (fun p : ℝ × Ed(d) ↦ ρ_e p.1 p.2 • u_e p.1 p.2))
      (I ×ˢ univ) := by
    refine (hprod_cd.continuousOn_fderivWithin hUD le_rfl).congr fun p hp ↦ ?_
    exact ((hdiff_prod p.1 hp.1 p.2).fderivWithin (hUD p hp)).symm
  have hcoord : ∀ j : Fin d, ContinuousOn (fun p : ℝ × Ed(d) ↦
      fderiv ℝ (fun y ↦ (ρ_e p.1 y • u_e p.1 y) j) p.2 (EuclideanSpace.single j 1))
      (I ×ˢ univ) := fun j ↦ by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
      (hfd_cont.clm_apply
        (continuousOn_const (c := ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)))))).congr
      fun p hp ↦ ?_
    have harg : HasFDerivAt (fun y : Ed(d) ↦ (p.1, y))
        (ContinuousLinearMap.inr ℝ ℝ (Ed(d))) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hd_y : DifferentiableAt ℝ (fun y ↦ ρ_e p.1 y • u_e p.1 y) p.2 :=
      (hdiff_prod p.1 hp.1 p.2).comp p.2 harg.differentiableAt
    rw [fderiv_coord_apply hd_y j]
    have hcomp := ((hdiff_prod p.1 hp.1 p.2).hasFDerivAt.comp p.2 harg).fderiv
    exact congrArg (fun L : Ed(d) →L[ℝ] Ed(d) ↦ L (EuclideanSpace.single j 1) j) hcomp
  exact (continuousOn_finsetSum _ fun j _ ↦ hcoord j).neg

/-- Time derivative of the periodic electrostatic cross pairing
$\int_{[0, L]^d} \langle \nabla\varphi(s, x), \nabla\psi_e(s, x)\rangle\, dx$ along coupled
Vlasov–Poisson and Euler–Poisson solutions. -/
theorem hasDerivWithinAt_periodicBox_electric_cross {d : ℕ} {L : ℝ} (hL : 0 < L)
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {φ : ℝ → Ed(d) → ℝ} {I : Set ℝ}
    (vp : IsPeriodicVlasovPoissonOn d L f φ I)
    {ρ_e : ℝ → Ed(d) → ℝ} {u_e : ℝ → Ed(d) → Ed(d)} {ψ_e : ℝ → Ed(d) → ℝ}
    (hep : IsPeriodicPressurelessEPOn d L ρ_e u_e ψ_e I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ ∫ x in periodicBox d L,
        ⟪spatialGrad d (φ s) x, spatialGrad d (ψ_e s) x⟫)
      (∫ x in periodicBox d L,
        (-⟪vlasovMomentumDensity d f t x, -spatialGrad d (ψ_e t) x⟫ -
          ρ_e t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫)) I t := by
  by_cases hI_nt : I.Nontrivial
  · have hK := isCompact_periodicBox d L
    have hgrad_φ_cont := continuousOn_spatialGrad_of_vp vp hI_nt
    have hgrad_ψ_cont := continuousOn_spatialGrad_c2 vp.hI_conv hI_nt hep.hψ_cd hep.hψ_diff
    have hdt_grad_φ :=
      continuousOn_spatialGrad_time_deriv_c2 vp.hI_conv hI_nt vp.hφ_cd vp.hφ_diff
    have hdt_grad_ψ :=
      continuousOn_spatialGrad_time_deriv_c2 vp.hI_conv hI_nt hep.hψ_cd hep.hψ_diff
    have hD_dtφ_ψ : HasDerivWithinAt
        (fun s ↦ ∫ x in periodicBox d L, ⟪spatialGrad d (φ s) x, spatialGrad d (ψ_e t) x⟫)
        (∫ x in periodicBox d L,
          ⟪spatialGrad d (fun y ↦ deriv (fun r ↦ φ r y) t) x, spatialGrad d (ψ_e t) x⟫) I t := by
      let g : ℝ → Ed(d) → ℝ := fun s x ↦ ⟪spatialGrad d (φ s) x, spatialGrad d (ψ_e t) x⟫
      let g' : ℝ → Ed(d) → ℝ := fun s x ↦
        ⟪spatialGrad d (fun y ↦ deriv (fun r ↦ φ r y) s) x, spatialGrad d (ψ_e t) x⟫
      have hg_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ g p.1 p.2) (I ×ˢ univ) :=
        hgrad_φ_cont.inner (hgrad_ψ_cont.comp (continuousOn_const.prodMk continuousOn_snd)
          fun _ _ ↦ ⟨ht, mem_univ _⟩)
      have hg'_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ g' p.1 p.2) (I ×ˢ univ) :=
        hdt_grad_φ.inner (hgrad_ψ_cont.comp (continuousOn_const.prodMk continuousOn_snd)
          fun _ _ ↦ ⟨ht, mem_univ _⟩)
      refine hasDerivWithinAt_setIntegral_periodicBox hL vp.hI_conv hg_c hg'_c ?_ ht
      intro s hs x
      exact ((hasDerivWithinAt_spatialGrad_of_contDiffOn vp.hI_conv hI_nt vp.hφ_cd vp.hφ_diff hs
        x).inner ℝ (hasDerivWithinAt_const s I (spatialGrad d (ψ_e t) x))).congr_deriv
        (by rw [inner_zero_right, zero_add])
    have hD_cross_fixed : HasDerivWithinAt
        (fun s ↦ ∫ x in periodicBox d L, ⟪spatialGrad d (φ s) x, spatialGrad d (ψ_e s) x⟫)
        ((∫ x in periodicBox d L,
            ⟪spatialGrad d (fun y ↦ deriv (fun r ↦ φ r y) t) x, spatialGrad d (ψ_e t) x⟫) +
          (∫ x in periodicBox d L,
            ⟪spatialGrad d (φ t) x, spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) t) x⟫))
        I t := by
      have hg'_c : ContinuousOn (fun p : ℝ × Ed(d) ↦
          ⟪spatialGrad d (fun y ↦ deriv (fun r ↦ φ r y) p.1) p.2, spatialGrad d (ψ_e p.1) p.2⟫ +
          ⟪spatialGrad d (φ p.1) p.2,
            spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) p.1) p.2⟫) (I ×ˢ univ) :=
        (hdt_grad_φ.inner hgrad_ψ_cont).add (hgrad_φ_cont.inner hdt_grad_ψ)
      have hderiv : ∀ s ∈ I, ∀ x, HasDerivWithinAt
          (fun r ↦ ⟪spatialGrad d (φ r) x, spatialGrad d (ψ_e r) x⟫)
          (⟪spatialGrad d (fun y ↦ deriv (fun r ↦ φ r y) s) x, spatialGrad d (ψ_e s) x⟫ +
            ⟪spatialGrad d (φ s) x, spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) s) x⟫) I s :=
        fun s hs x ↦ by
          have hd := (hasDerivWithinAt_spatialGrad_of_contDiffOn vp.hI_conv hI_nt vp.hφ_cd
            vp.hφ_diff hs x).inner ℝ (hasDerivWithinAt_spatialGrad_of_contDiffOn vp.hI_conv hI_nt
            hep.hψ_cd hep.hψ_diff hs x)
          exact hd.congr_deriv (add_comm _ _)
      have hbox := hasDerivWithinAt_setIntegral_periodicBox hL vp.hI_conv
        (hgrad_φ_cont.inner hgrad_ψ_cont) hg'_c hderiv ht
      have hI1 : IntegrableOn (fun x ↦
          ⟪spatialGrad d (fun y ↦ deriv (fun r ↦ φ r y) t) x, spatialGrad d (ψ_e t) x⟫)
          (periodicBox d L) :=
        ((hdt_grad_φ.inner hgrad_ψ_cont).comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨ht, mem_univ _⟩).continuousOn.integrableOn_compact hK
      have hI2 : IntegrableOn (fun x ↦
          ⟪spatialGrad d (φ t) x, spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) t) x⟫)
          (periodicBox d L) :=
        ((hgrad_φ_cont.inner hdt_grad_ψ).comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨ht, mem_univ _⟩).continuousOn.integrableOn_compact hK
      rwa [integral_add hI1 hI2] at hbox
    let c₀ := periodicBackgroundDensity d L (f 0)
    have hφ_t : ContDiff ℝ 2 (φ t) := by
      rw [← contDiffOn_univ]
      exact vp.hφ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
    have hψ_t : ContDiff ℝ 2 (ψ_e t) := by
      rw [← contDiffOn_univ]
      exact hep.hψ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
    have hρ_cont : ContinuousOn (fun p : ℝ × Ed(d) ↦ vlasovMacroscopicDensity d f p.1 p.2)
        (I ×ˢ univ) := by
      simpa [vlasovMacroscopicDensity_def] using
        continuousOn_integral_vel_of_compactSupport vp.hI_conv vp.hf_cd.continuousOn vp.hf_supp
    have hdivJ_cont : ContinuousOn
        (fun p : ℝ × Ed(d) ↦ -spatialDiv d (vlasovMomentumDensity d f p.1) p.2) (I ×ˢ univ) := by
      have hcoord : ∀ j : Fin d, ContinuousOn
          (fun p : ℝ × Ed(d) ↦ fderiv ℝ (fun y ↦ vlasovMomentumDensity d f p.1 y j) p.2
            (EuclideanSpace.single j 1)) (I ×ˢ univ) := fun j ↦ by
        refine (continuousOn_fderiv_integral_vel_mul vp hI_nt (fun v ↦ v j)
          (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff (EuclideanSpace.single j 1)).congr
          fun p hp ↦ ?_
        have heq : (fun y ↦ vlasovMomentumDensity d f p.1 y j) =
            fun y ↦ ∫ v : Ed(d), v j * f p.1 y v := funext fun y ↦
          vlasovMomentumDensity_coord d f p.1 y (integrable_vel_of_vp vp hp.1 y).2.1 j
        rw [heq]
      exact (continuousOn_finsetSum _ fun j _ ↦ hcoord j).neg
    have h_green_φ : ∀ s ∈ I,
        (∫ x in periodicBox d L, ⟪spatialGrad d (φ s) x, spatialGrad d (ψ_e t) x⟫) =
        ∫ x in periodicBox d L, ψ_e t x * (vlasovMacroscopicDensity d f s x - c₀) := by
      intro s hs
      have hgr := setIntegral_periodicBox_mul_neg_laplacian_eq_inner_grad vp.hL
        (hψ_t.of_le (by norm_num)) (by
          rw [← contDiffOn_univ]
          exact vp.hφ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hs, mem_univ _⟩)
        (hep.hψ_per t ht) (vp.hφ_per s hs)
      have hcomm : ∫ x in periodicBox d L, ⟪spatialGrad d (φ s) x, spatialGrad d (ψ_e t) x⟫ =
          ∫ x in periodicBox d L, ⟪spatialGrad d (ψ_e t) x, spatialGrad d (φ s) x⟫ :=
        setIntegral_congr_fun (measurableSet_periodicBox d L) fun _ _ ↦ real_inner_comm _ _
      rw [hcomm, ← hgr]
      refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
      rw [vp.h_poisson s hs x]
    have hD_φ_rhs : HasDerivWithinAt
        (fun s ↦ ∫ x in periodicBox d L, ψ_e t x * (vlasovMacroscopicDensity d f s x - c₀))
        (∫ x in periodicBox d L,
          ψ_e t x * (-spatialDiv d (vlasovMomentumDensity d f t) x)) I t := by
      let g : ℝ → Ed(d) → ℝ := fun s x ↦ ψ_e t x * (vlasovMacroscopicDensity d f s x - c₀)
      let g' : ℝ → Ed(d) → ℝ := fun s x ↦ ψ_e t x * (-spatialDiv d (vlasovMomentumDensity d f s) x)
      have hg_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ g p.1 p.2) (I ×ˢ univ) :=
        (hψ_t.continuous.comp continuous_snd).continuousOn.mul (hρ_cont.sub continuousOn_const)
      have hg'_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ g' p.1 p.2) (I ×ˢ univ) :=
        (hψ_t.continuous.comp continuous_snd).continuousOn.mul hdivJ_cont
      refine hasDerivWithinAt_setIntegral_periodicBox hL vp.hI_conv hg_c hg'_c ?_ ht
      intro s hs x
      have hρ_d : HasDerivWithinAt (fun r ↦ vlasovMacroscopicDensity d f r x - c₀)
          (-spatialDiv d (vlasovMomentumDensity d f s) x) I s := by
        have hd := (hasDerivWithinAt_vlasovMacroscopicDensity vp.hI_conv vp.hf_cd vp.hf_diff
          vp.hf_supp vp.h_vlasov hs x).sub (hasDerivWithinAt_const s I c₀)
        exact hd.congr_deriv (sub_zero _)
      exact (hρ_d.const_mul (ψ_e t x)).congr (fun _ _ ↦ rfl) rfl
    have hD_φ_lhs := hD_φ_rhs.congr h_green_φ (h_green_φ t ht)
    obtain ⟨a, b, hab, htab, hsub, _⟩ :=
      exists_Icc_subset_nhdsWithin_of_convex vp.hI_conv hI_nt ht
    have hterm1_eq : ∫ x in periodicBox d L,
          ⟪spatialGrad d (fun y ↦ deriv (fun r ↦ φ r y) t) x, spatialGrad d (ψ_e t) x⟫ =
        ∫ x in periodicBox d L, ψ_e t x * (-spatialDiv d (vlasovMomentumDensity d f t) x) :=
      (uniqueDiffOn_Icc hab t htab).eq_deriv _ (hD_dtφ_ψ.mono hsub) (hD_φ_lhs.mono hsub)
    have hterm1_ibp : ∫ x in periodicBox d L,
          ψ_e t x * (-spatialDiv d (vlasovMomentumDensity d f t) x) =
        ∫ x in periodicBox d L, (-⟪vlasovMomentumDensity d f t x, -spatialGrad d (ψ_e t) x⟫) := by
      have hm := contDiff_moments_of_vp vp ht
      have hm_per := isBoxPeriodic_moments_of_vp vp ht
      have h1 := setIntegral_periodicBox_mul_div_eq_neg_inner_grad hL
        (hψ_t.of_le (by norm_num)) hm.2.1 (hep.hψ_per t ht) hm_per.2.1
      have hcon1 : ∫ x in periodicBox d L,
            ψ_e t x * (-spatialDiv d (vlasovMomentumDensity d f t) x) =
          -∫ x in periodicBox d L, ψ_e t x * spatialDiv d (vlasovMomentumDensity d f t) x := by
        rw [← integral_neg]
        exact setIntegral_congr_fun (measurableSet_periodicBox d L) fun _ _ ↦ by ring
      rw [hcon1, h1, neg_neg]
      refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
      rw [inner_neg_right, neg_neg, real_inner_comm]
    have hD_dtψ_φ : HasDerivWithinAt
        (fun s ↦ ∫ x in periodicBox d L, ⟪spatialGrad d (φ t) x, spatialGrad d (ψ_e s) x⟫)
        (∫ x in periodicBox d L,
          ⟪spatialGrad d (φ t) x, spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) t) x⟫) I t := by
      let g : ℝ → Ed(d) → ℝ := fun s x ↦ ⟪spatialGrad d (φ t) x, spatialGrad d (ψ_e s) x⟫
      let g' : ℝ → Ed(d) → ℝ := fun s x ↦
        ⟪spatialGrad d (φ t) x, spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) s) x⟫
      have hg_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ g p.1 p.2) (I ×ˢ univ) :=
        (hgrad_φ_cont.comp (continuousOn_const.prodMk continuousOn_snd)
          fun _ _ ↦ ⟨ht, mem_univ _⟩).inner hgrad_ψ_cont
      have hg'_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ g' p.1 p.2) (I ×ˢ univ) :=
        (hgrad_φ_cont.comp (continuousOn_const.prodMk continuousOn_snd)
          fun _ _ ↦ ⟨ht, mem_univ _⟩).inner hdt_grad_ψ
      refine hasDerivWithinAt_setIntegral_periodicBox hL vp.hI_conv hg_c hg'_c ?_ ht
      intro s hs x
      exact ((hasDerivWithinAt_const s I (spatialGrad d (φ t) x)).inner ℝ
        (hasDerivWithinAt_spatialGrad_of_contDiffOn vp.hI_conv hI_nt hep.hψ_cd hep.hψ_diff hs
          x)).congr_deriv (by rw [inner_zero_left, add_zero])
    have h_green_ψ : ∀ s ∈ I,
        (∫ x in periodicBox d L, ⟪spatialGrad d (φ t) x, spatialGrad d (ψ_e s) x⟫) =
        ∫ x in periodicBox d L,
          φ t x * (ρ_e s x - (L ^ d)⁻¹ * ∫ y in periodicBox d L, ρ_e 0 y) := by
      intro s hs
      have hgr := setIntegral_periodicBox_mul_neg_laplacian_eq_inner_grad vp.hL
        (hφ_t.of_le (by norm_num)) (by
          rw [← contDiffOn_univ]
          exact hep.hψ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hs, mem_univ _⟩)
        (vp.hφ_per t ht) (hep.hψ_per s hs)
      rw [← hgr]
      refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
      rw [hep.h_poisson s hs x]
    have hdiv_flux_e_cont := continuousOn_neg_div_ep_flux vp.hI_conv hI_nt hep
    have hD_ψ_rhs : HasDerivWithinAt
        (fun s ↦ ∫ x in periodicBox d L,
          φ t x * (ρ_e s x - (L ^ d)⁻¹ * ∫ y in periodicBox d L, ρ_e 0 y))
        (∫ x in periodicBox d L, φ t x * (-spatialDiv d (fun y ↦ ρ_e t y • u_e t y) x)) I t := by
      let c_e := (L ^ d)⁻¹ * ∫ y in periodicBox d L, ρ_e 0 y
      let g : ℝ → Ed(d) → ℝ := fun s x ↦ φ t x * (ρ_e s x - c_e)
      let g' : ℝ → Ed(d) → ℝ := fun s x ↦ φ t x * (-spatialDiv d (fun y ↦ ρ_e s y • u_e s y) x)
      have hg_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ g p.1 p.2) (I ×ˢ univ) :=
        (hφ_t.continuous.comp continuous_snd).continuousOn.mul
          (hep.hρ_cd.continuousOn.sub continuousOn_const)
      have hg'_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ g' p.1 p.2) (I ×ˢ univ) :=
        (hφ_t.continuous.comp continuous_snd).continuousOn.mul hdiv_flux_e_cont
      refine hasDerivWithinAt_setIntegral_periodicBox hL vp.hI_conv hg_c hg'_c ?_ ht
      intro s hs x
      have hρ_d : HasDerivWithinAt (fun r ↦ ρ_e r x - c_e)
          (-spatialDiv d (fun y ↦ ρ_e s y • u_e s y) x) I s := by
        have hd := (hasDerivWithinAt_c1_scalar hep.hρ_diff hs x).sub
          (hasDerivWithinAt_const s I c_e)
        refine hd.congr_deriv ?_
        have heq := hep.h_cont s hs x
        linarith
      exact (hρ_d.const_mul (φ t x)).congr (fun _ _ ↦ rfl) rfl
    have hD_ψ_lhs := hD_ψ_rhs.congr h_green_ψ (h_green_ψ t ht)
    have hterm2_eq : ∫ x in periodicBox d L,
          ⟪spatialGrad d (φ t) x, spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) t) x⟫ =
        ∫ x in periodicBox d L, φ t x * (-spatialDiv d (fun y ↦ ρ_e t y • u_e t y) x) :=
      (uniqueDiffOn_Icc hab t htab).eq_deriv _ (hD_dtψ_φ.mono hsub) (hD_ψ_lhs.mono hsub)
    have hterm2_ibp : ∫ x in periodicBox d L,
          φ t x * (-spatialDiv d (fun y ↦ ρ_e t y • u_e t y) x) =
        ∫ x in periodicBox d L, (-(ρ_e t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫)) := by
      have hρe_t : ContDiff ℝ 1 (ρ_e t) := by
        rw [← contDiffOn_univ]
        exact hep.hρ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
      have hu_t : ContDiff ℝ 1 (u_e t) := by
        rw [← contDiffOn_univ]
        exact hep.hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
      have h1 := setIntegral_periodicBox_mul_div_eq_neg_inner_grad hL
        (hφ_t.of_le (by norm_num)) (hρe_t.smul hu_t)
        (vp.hφ_per t ht) ((hep.hρ_per t ht).smul (hep.hu_per t ht))
      have hcon1 : ∫ x in periodicBox d L,
            φ t x * (-spatialDiv d (fun y ↦ ρ_e t y • u_e t y) x) =
          -∫ x in periodicBox d L, φ t x * spatialDiv d (ρ_e t • u_e t) x := by
        rw [← integral_neg]
        refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun _ _ ↦ ?_
        rw [neg_mul_eq_mul_neg]
        rfl
      rw [hcon1, h1, neg_neg]
      refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
      change ⟪spatialGrad d (φ t) x, ρ_e t x • u_e t x⟫ = _
      rw [real_inner_smul_right, inner_neg_right, real_inner_comm]
      ring
    have hm := contDiff_moments_of_vp vp ht
    have hI1 : IntegrableOn (fun x ↦
        -⟪vlasovMomentumDensity d f t x, -spatialGrad d (ψ_e t) x⟫) (periodicBox d L) := by
      have hc : Continuous (fun x ↦
          -⟪vlasovMomentumDensity d f t x, -spatialGrad d (ψ_e t) x⟫) :=
        (hm.2.1.continuous.inner (contDiff_spatialGrad hψ_t
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.neg).neg
      exact hc.continuousOn.integrableOn_compact hK
    have hρe_t : ContDiff ℝ 1 (ρ_e t) := by
      rw [← contDiffOn_univ]
      exact hep.hρ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
    have hu_t : ContDiff ℝ 1 (u_e t) := by
      rw [← contDiffOn_univ]
      exact hep.hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
    have hI2 : IntegrableOn (fun x ↦
        -(ρ_e t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫)) (periodicBox d L) := by
      have hc : Continuous (fun x ↦ -(ρ_e t x * ⟪u_e t x, -spatialGrad d (φ t) x⟫)) :=
        (hρe_t.continuous.mul (hu_t.continuous.inner
          (contDiff_spatialGrad hφ_t
            (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.neg)).neg
      exact hc.continuousOn.integrableOn_compact hK
    rw [hterm1_eq, hterm1_ibp, hterm2_eq, hterm2_ibp, ← integral_add hI1 hI2] at hD_cross_fixed
    exact hD_cross_fixed.congr_deriv
      (setIntegral_congr_fun (measurableSet_periodicBox d L) fun _ _ ↦ by ring)
  · have hI_eq : I = {t} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht, fun y hy ↦ by_contra fun hne ↦ hI_nt ⟨y, hy, t, ht, hne⟩⟩
    rw [hI_eq, hasDerivWithinAt_iff_tendsto_slope]
    simp

/-- Time derivative of the periodic Euler–Poisson electrostatic self-energy
$\frac{1}{2}\int_{[0, L]^d} \|\nabla\psi_e(s, x)\|^2\, dx$. -/
theorem hasDerivWithinAt_periodicBox_electric_ep_self {d : ℕ} {L : ℝ} (hL : 0 < L)
    {I : Set ℝ} (hI_conv : Convex ℝ I)
    {ρ_e : ℝ → Ed(d) → ℝ} {u_e : ℝ → Ed(d) → Ed(d)} {ψ_e : ℝ → Ed(d) → ℝ}
    (hep : IsPeriodicPressurelessEPOn d L ρ_e u_e ψ_e I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ∫ x in periodicBox d L, ‖spatialGrad d (ψ_e s) x‖ ^ 2)
      (∫ x in periodicBox d L, (-(ρ_e t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫))) I t := by
  by_cases hI_nt : I.Nontrivial
  · have hgrad_ψ_cont := continuousOn_spatialGrad_c2 hI_conv hI_nt hep.hψ_cd hep.hψ_diff
    have hdt_grad_ψ := continuousOn_spatialGrad_time_deriv_c2 hI_conv hI_nt hep.hψ_cd hep.hψ_diff
    have hD_self : HasDerivWithinAt
        (fun s ↦ (1 / 2 : ℝ) * ∫ x in periodicBox d L, ‖spatialGrad d (ψ_e s) x‖ ^ 2)
        (∫ x in periodicBox d L,
          ⟪spatialGrad d (ψ_e t) x, spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) t) x⟫) I t := by
      have hg_c : ContinuousOn
          (fun p : ℝ × Ed(d) ↦ (1 / 2 : ℝ) * ‖spatialGrad d (ψ_e p.1) p.2‖ ^ 2) (I ×ˢ univ) :=
        continuousOn_const.mul (hgrad_ψ_cont.norm.pow 2)
      have hg'_c : ContinuousOn (fun p : ℝ × Ed(d) ↦
          ⟪spatialGrad d (ψ_e p.1) p.2,
            spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) p.1) p.2⟫) (I ×ˢ univ) :=
        hgrad_ψ_cont.inner hdt_grad_ψ
      have hderiv : ∀ s ∈ I, ∀ x, HasDerivWithinAt
          (fun r ↦ (1 / 2 : ℝ) * ‖spatialGrad d (ψ_e r) x‖ ^ 2)
          ⟪spatialGrad d (ψ_e s) x, spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) s) x⟫ I s :=
        fun s hs x ↦ by
          have hg := hasDerivWithinAt_spatialGrad_of_contDiffOn hI_conv hI_nt hep.hψ_cd
            hep.hψ_diff hs x
          simpa [real_inner_comm] using (hg.norm_sq).const_mul (1 / 2 : ℝ)
      have hbox := hasDerivWithinAt_setIntegral_periodicBox hL hI_conv hg_c hg'_c hderiv ht
      exact hbox.congr (fun s _ ↦ (integral_const_mul _ _).symm) (integral_const_mul _ _).symm
    have hD_fixed : HasDerivWithinAt
        (fun s ↦ ∫ x in periodicBox d L, ⟪spatialGrad d (ψ_e t) x, spatialGrad d (ψ_e s) x⟫)
        (∫ x in periodicBox d L,
          ⟪spatialGrad d (ψ_e t) x, spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) t) x⟫) I t := by
      let g : ℝ → Ed(d) → ℝ := fun s x ↦ ⟪spatialGrad d (ψ_e t) x, spatialGrad d (ψ_e s) x⟫
      let g' : ℝ → Ed(d) → ℝ := fun s x ↦
        ⟪spatialGrad d (ψ_e t) x, spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) s) x⟫
      have hg_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ g p.1 p.2) (I ×ˢ univ) :=
        (hgrad_ψ_cont.comp (continuousOn_const.prodMk continuousOn_snd)
          fun _ _ ↦ ⟨ht, mem_univ _⟩).inner hgrad_ψ_cont
      have hg'_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ g' p.1 p.2) (I ×ˢ univ) :=
        (hgrad_ψ_cont.comp (continuousOn_const.prodMk continuousOn_snd)
          fun _ _ ↦ ⟨ht, mem_univ _⟩).inner hdt_grad_ψ
      refine hasDerivWithinAt_setIntegral_periodicBox hL hI_conv hg_c hg'_c ?_ ht
      intro s hs x
      exact ((hasDerivWithinAt_const s I (spatialGrad d (ψ_e t) x)).inner ℝ
        (hasDerivWithinAt_spatialGrad_of_contDiffOn hI_conv hI_nt hep.hψ_cd hep.hψ_diff hs
          x)).congr_deriv (by rw [inner_zero_left, add_zero])
    have hψ_t : ContDiff ℝ 2 (ψ_e t) := by
      rw [← contDiffOn_univ]
      exact hep.hψ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
    have h_green : ∀ s ∈ I,
        (∫ x in periodicBox d L, ⟪spatialGrad d (ψ_e t) x, spatialGrad d (ψ_e s) x⟫) =
        ∫ x in periodicBox d L,
          ψ_e t x * (ρ_e s x - (L ^ d)⁻¹ * ∫ y in periodicBox d L, ρ_e 0 y) := by
      intro s hs
      have hgr := setIntegral_periodicBox_mul_neg_laplacian_eq_inner_grad hL
        (hψ_t.of_le (by norm_num)) (by
          rw [← contDiffOn_univ]
          exact hep.hψ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hs, mem_univ _⟩)
        (hep.hψ_per t ht) (hep.hψ_per s hs)
      rw [← hgr]
      refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
      rw [hep.h_poisson s hs x]
    have hdiv_flux_e_cont := continuousOn_neg_div_ep_flux hI_conv hI_nt hep
    have hD_rhs : HasDerivWithinAt
        (fun s ↦ ∫ x in periodicBox d L,
          ψ_e t x * (ρ_e s x - (L ^ d)⁻¹ * ∫ y in periodicBox d L, ρ_e 0 y))
        (∫ x in periodicBox d L, ψ_e t x * (-spatialDiv d (fun y ↦ ρ_e t y • u_e t y) x)) I t := by
      let c_e := (L ^ d)⁻¹ * ∫ y in periodicBox d L, ρ_e 0 y
      let g : ℝ → Ed(d) → ℝ := fun s x ↦ ψ_e t x * (ρ_e s x - c_e)
      let g' : ℝ → Ed(d) → ℝ := fun s x ↦ ψ_e t x * (-spatialDiv d (fun y ↦ ρ_e s y • u_e s y) x)
      have hg_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ g p.1 p.2) (I ×ˢ univ) :=
        (hψ_t.continuous.comp continuous_snd).continuousOn.mul
          (hep.hρ_cd.continuousOn.sub continuousOn_const)
      have hg'_c : ContinuousOn (fun p : ℝ × Ed(d) ↦ g' p.1 p.2) (I ×ˢ univ) :=
        (hψ_t.continuous.comp continuous_snd).continuousOn.mul hdiv_flux_e_cont
      refine hasDerivWithinAt_setIntegral_periodicBox hL hI_conv hg_c hg'_c ?_ ht
      intro s hs x
      have hρ_d : HasDerivWithinAt (fun r ↦ ρ_e r x - c_e)
          (-spatialDiv d (fun y ↦ ρ_e s y • u_e s y) x) I s := by
        have hd := (hasDerivWithinAt_c1_scalar hep.hρ_diff hs x).sub
          (hasDerivWithinAt_const s I c_e)
        refine hd.congr_deriv ?_
        have heq := hep.h_cont s hs x
        linarith
      exact (hρ_d.const_mul (ψ_e t x)).congr (fun _ _ ↦ rfl) rfl
    have hD_lhs := hD_rhs.congr h_green (h_green t ht)
    obtain ⟨a, b, hab, htab, hsub, _⟩ := exists_Icc_subset_nhdsWithin_of_convex hI_conv hI_nt ht
    have heq_deriv : ∫ x in periodicBox d L,
          ⟪spatialGrad d (ψ_e t) x, spatialGrad d (fun y ↦ deriv (fun r ↦ ψ_e r y) t) x⟫ =
        ∫ x in periodicBox d L, ψ_e t x * (-spatialDiv d (fun y ↦ ρ_e t y • u_e t y) x) :=
      (uniqueDiffOn_Icc hab t htab).eq_deriv _ (hD_fixed.mono hsub) (hD_lhs.mono hsub)
    have hibp : ∫ x in periodicBox d L, ψ_e t x * (-spatialDiv d (fun y ↦ ρ_e t y • u_e t y) x) =
        ∫ x in periodicBox d L, (-(ρ_e t x * ⟪u_e t x, -spatialGrad d (ψ_e t) x⟫)) := by
      have hρe_t : ContDiff ℝ 1 (ρ_e t) := by
        rw [← contDiffOn_univ]
        exact hep.hρ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
      have hu_t : ContDiff ℝ 1 (u_e t) := by
        rw [← contDiffOn_univ]
        exact hep.hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨ht, mem_univ _⟩
      have h1 := setIntegral_periodicBox_mul_div_eq_neg_inner_grad hL
        (hψ_t.of_le (by norm_num)) (hρe_t.smul hu_t)
        (hep.hψ_per t ht) ((hep.hρ_per t ht).smul (hep.hu_per t ht))
      have hcon1 : ∫ x in periodicBox d L,
            ψ_e t x * (-spatialDiv d (fun y ↦ ρ_e t y • u_e t y) x) =
          -∫ x in periodicBox d L, ψ_e t x * spatialDiv d (ρ_e t • u_e t) x := by
        rw [← integral_neg]
        refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun _ _ ↦ ?_
        rw [neg_mul_eq_mul_neg]
        rfl
      rw [hcon1, h1, neg_neg]
      refine setIntegral_congr_fun (measurableSet_periodicBox d L) fun x _ ↦ ?_
      change ⟪spatialGrad d (ψ_e t) x, ρ_e t x • u_e t x⟫ = _
      rw [real_inner_smul_right, inner_neg_right, real_inner_comm]
      ring
    rwa [heq_deriv, hibp] at hD_self
  · have hI_eq : I = {t} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht, fun y hy ↦ by_contra fun hne ↦ hI_nt ⟨y, hy, t, ht, hne⟩⟩
    rw [hI_eq, hasDerivWithinAt_iff_tendsto_slope]
    simp

end ElectricEvolution

end KineticTransport
