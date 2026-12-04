/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.DimensionFreeRiesz.Directional
public import PaperLib.Analysis.Fourier.DimensionFreeRiesz.Slicing

import TauCeti.Analysis.Fourier.RieszTransform.Kernel
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Stein's Dimension-Free $L^p$ Bounds for Euclidean Riesz Transforms

Let $E$ be a finite-dimensional real inner product space equipped with Lebesgue measure (`volume`).
By the Duoandikoetxea–Rubio de Francia Gaussian method of rotations, the Euclidean gradient Riesz
transform $\nabla (-\Delta)^{-1/2}$ (`TauCeti.rieszGrad`, with coordinates given by the Riesz
transforms $R_{e_j}$ along the standard orthonormal basis $(e_j)$ of $\mathbb{R}^d$) and each
directional Riesz transform $R_v$ ($v \in E$) satisfy strong-type $L^p$ bounds ($1 < p < \infty$)
with constants depending **only** on the exponent $p$ and completely independent of the dimension
$d = \dim_{\mathbb{R}} E$.

## Main declarations

* `TauCeti.rieszGrad`: the full Euclidean gradient Riesz transform
  $f \mapsto (R_{e_j} f)_{j \in \mathrm{Fin}\,d}$ from $L^2(\mathbb{R}^d, \mathbb{C})$ into
  $L^2(\mathbb{R}^d, \ell^2_d(\mathbb{C}))$, together with `TauCeti.rieszGrad_def`,
  `TauCeti.rieszGrad_zero`, `TauCeti.rieszGrad_apply_coord`,
  `TauCeti.norm_sq_rieszGrad_apply_ae`, `TauCeti.norm_rieszGrad_eq_norm`, and
  `TauCeti.norm_rieszGrad_le_one`.
* `TauCeti.exists_dimFree_eLpNorm_rieszGrad_le`,
  `TauCeti.exists_dimFree_strongType_rieszGrad`: Stein's dimension-free $L^p$ ($1 < p < \infty$)
  seminorm bound and unique continuous $\mathbb{C}$-linear $L^p$ extension for `rieszGrad`, with
  constant $M_p > 0$ quantified outside the dimension $d$.
* `TauCeti.exists_dimFree_eLpNorm_rieszTransform_le`,
  `TauCeti.exists_dimFree_strongType_rieszTransform`: Stein's dimension-free $L^p$
  ($1 < p < \infty$) seminorm bound and unique continuous $\mathbb{C}$-linear $L^p$ extension for
  `rieszTransform` across all finite-dimensional real inner product spaces $E$ and directions
  $v \in E$.
* `TauCeti.norm_rieszGrad_eq_one`, `TauCeti.exists_nontrivial_dimFree_rieszGrad`,
  `TauCeti.not_exists_eLpNorm_rieszGrad_top_le`: Plancherel isometry for $d \ge 1$, nontrivial
  $L^p$ witness, and $p = \infty$ endpoint sharpness witness.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory ProbabilityTheory Real Set Topology
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal Real

namespace TauCeti

/-! ### 1. Complex Strong-Type $L^p$ Extension from $L^2 \cap L^p$ -/

section ComplexStrongTypeExtension

private theorem lp_clm_complex_eq_of_ae_on_L2
    {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {T : Lp ℂ 2 μ →L[ℂ] Lp F 2 μ}
    {S₁ S₂ : Lp ℂ p μ →L[ℂ] Lp F p μ}
    (hS₁ : ∀ (f : Lp ℂ 2 μ) (hf : MemLp (f : α → ℂ) p μ),
      (S₁ (hf.toLp (f : α → ℂ)) : α → F) =ᵐ[μ] (T f : α → F))
    (hS₂ : ∀ (f : Lp ℂ 2 μ) (hf : MemLp (f : α → ℂ) p μ),
      (S₂ (hf.toLp (f : α → ℂ)) : α → F) =ᵐ[μ] (T f : α → F)) :
    S₁ = S₂ := by
  ext1 u
  refine congrFun (S₁.continuous.ext_on (dense_lpTwoSubmodule hp_top) S₂.continuous
    fun v hv ↦ ?_) u
  have hv2 : MemLp (v : α → ℂ) 2 μ := (mem_lpTwoSubmodule v).mp hv
  let f2 : Lp ℂ 2 μ := hv2.toLp (v : α → ℂ)
  have hf2p : MemLp (f2 : α → ℂ) p μ := (Lp.memLp v).ae_eq hv2.coeFn_toLp.symm
  rw [← show hf2p.toLp (f2 : α → ℂ) = v from Lp.ext (hf2p.coeFn_toLp.trans hv2.coeFn_toLp)]
  exact Lp.ext ((hS₁ f2 hf2p).trans (hS₂ f2 hf2p).symm)

private theorem exists_unique_complex_strongTypeExtension
    {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : Lp ℂ 2 μ →L[ℂ] Lp F 2 μ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (C : ℝ≥0)
    (hT : ∀ f : Lp ℂ 2 μ, MemLp (f : α → ℂ) p μ →
      eLpNorm (T f : α → F) p μ ≤ C * eLpNorm (f : α → ℂ) p μ) :
    ∃! T_p : Lp ℂ p μ →L[ℂ] Lp F p μ,
      ‖T_p‖ ≤ (C : ℝ) ∧
      ∀ (f : Lp ℂ 2 μ) (hf : MemLp (f : α → ℂ) p μ),
        (T_p (hf.toLp (f : α → ℂ)) : α → F) =ᵐ[μ] (T f : α → F) := by
  let T_ℝ : Lp ℂ 2 μ →L[ℝ] Lp F 2 μ := T.restrictScalars ℝ
  let T_ext_ℝ : Lp ℂ p μ →L[ℝ] Lp F p μ := T_ℝ.strongTypeExtension C hT hp_top
  have hsmul_ℂ : ∀ (c : ℂ) (x : Lp ℂ p μ), T_ext_ℝ (c • x) = c • T_ext_ℝ x := fun c x ↦ by
    refine congrFun ((T_ext_ℝ.continuous.comp (continuous_const_smul c)).ext_on
      (dense_lpTwoSubmodule hp_top) ((continuous_const_smul c).comp T_ext_ℝ.continuous)
      fun u hu ↦ ?_) x
    have hu2 : MemLp (u : α → ℂ) 2 μ := (mem_lpTwoSubmodule u).mp hu
    let f2 : Lp ℂ 2 μ := hu2.toLp (u : α → ℂ)
    have hf2p : MemLp (f2 : α → ℂ) p μ := (Lp.memLp u).ae_eq hu2.coeFn_toLp.symm
    have hcf2p : MemLp ((c • f2 : Lp ℂ 2 μ) : α → ℂ) p μ :=
      (hf2p.const_smul c).ae_eq (Lp.coeFn_smul c f2).symm
    have hu_eq : hf2p.toLp (f2 : α → ℂ) = u := Lp.ext (hf2p.coeFn_toLp.trans hu2.coeFn_toLp)
    have hcu_eq : hcf2p.toLp ((c • f2 : Lp ℂ 2 μ) : α → ℂ) = c • u :=
      Lp.ext (by
        filter_upwards [hcf2p.coeFn_toLp, Lp.coeFn_smul c f2, hu2.coeFn_toLp,
          Lp.coeFn_smul c u] with z h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply])
    have hLHS := T_ℝ.strongTypeExtension_apply_of_memLp C hT hp_top (c • f2) hcf2p
    have hRHS := T_ℝ.strongTypeExtension_apply_of_memLp C hT hp_top f2 hf2p
    rw [hcu_eq] at hLHS; rw [hu_eq] at hRHS
    change (T_ext_ℝ (c • u) : α → F) =ᵐ[μ] _ at hLHS
    change (T_ext_ℝ u : α → F) =ᵐ[μ] _ at hRHS
    dsimp only [Function.comp_apply]
    refine Lp.ext ?_
    filter_upwards [hLHS, hRHS, Lp.coeFn_smul c (T_ext_ℝ u), Lp.coeFn_smul c (T f2)] with
      z hz1 hz2 hz3 hz4
    have hTc : (T_ℝ (c • f2) : α → F) z = (c • T f2 : Lp F 2 μ) z := by
      change (T (c • f2) : α → F) z = (c • T f2 : Lp F 2 μ) z
      rw [map_smul]
    rw [hz1, hTc, hz4, Pi.smul_apply, hz3, Pi.smul_apply, hz2]; rfl
  let T_p : Lp ℂ p μ →L[ℂ] Lp F p μ :=
    { toLinearMap := { toFun := T_ext_ℝ, map_add' := T_ext_ℝ.map_add, map_smul' := hsmul_ℂ }
      cont := T_ext_ℝ.continuous }
  have hTp_norm : ‖T_p‖ ≤ (C : ℝ) := ContinuousLinearMap.opNorm_le_bound T_p C.coe_nonneg fun x ↦
    (T_ext_ℝ.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (T_ℝ.norm_strongTypeExtension_le C hT hp_top) (norm_nonneg x))
  have hTp_ae : ∀ (f : Lp ℂ 2 μ) (hf : MemLp (f : α → ℂ) p μ),
      (T_p (hf.toLp (f : α → ℂ)) : α → F) =ᵐ[μ] (T f : α → F) :=
    fun f hf ↦ T_ℝ.strongTypeExtension_apply_of_memLp C hT hp_top f hf
  exact ⟨T_p, ⟨hTp_norm, hTp_ae⟩,
    fun S ⟨_, hS_ae⟩ ↦ lp_clm_complex_eq_of_ae_on_L2 hp_top hS_ae hTp_ae⟩

end ComplexStrongTypeExtension

/-! ### 2. The Euclidean Gradient Riesz Transform `rieszGrad` -/

section RieszGrad

/-- Isometric $\mathbb{C}$-linear inclusion into the $j$-th coordinate of $\ell^2_d(\mathbb{C})$. -/
def piLpTwoSingleComplexCLM (d : ℕ) (j : Fin d) :
    ℂ →L[ℂ] PiLp 2 (fun _ : Fin d ↦ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ @PiLp.single 2 (Fin d) (fun _ : Fin d ↦ ℂ) _ _ j v
      map_add' := fun u v ↦ by ext k; by_cases h : k = j <;> simp [h]
      map_smul' := fun c v ↦ by ext k; by_cases h : k = j <;> simp [h] }
    1 (fun v ↦ by
      change ‖@PiLp.single 2 (Fin d) (fun _ : Fin d ↦ ℂ) _ _ j v‖ ≤ 1 * ‖v‖
      rw [one_mul, PiLp.norm_single])

/-- Coordinate inclusion `piLpTwoSingleComplexCLM` evaluates to `PiLp.single`. -/
@[simp, grind =]
theorem piLpTwoSingleComplexCLM_apply (d : ℕ) (j : Fin d) (v : ℂ) :
    piLpTwoSingleComplexCLM d j v = @PiLp.single 2 (Fin d) (fun _ : Fin d ↦ ℂ) _ _ j v := by
  rw [piLpTwoSingleComplexCLM, LinearMap.mkContinuous_apply]
  rfl

/-- The **Euclidean gradient Riesz transform**
$\nabla (-\Delta)^{-1/2} : L^2(\mathbb{R}^d, \mathbb{C}) \to
  L^2(\mathbb{R}^d, \ell^2_d(\mathbb{C}))$
with $j$-th coordinate given by the Riesz transform $R_{e_j}$ along the standard basis vector
$e_j = \mathrm{EuclideanSpace.single}\,j\,1$. -/
def rieszGrad (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp (PiLp 2 (fun _ : Fin d ↦ ℂ)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ∑ j : Fin d,
    ((piLpTwoSingleComplexCLM d j).compLpL 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).comp
      (rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)))

/-- Unfolded definition of `rieszGrad` as the coordinate sum over `j : Fin d`. -/
theorem rieszGrad_def (d : ℕ) :
    rieszGrad d =
      ∑ j : Fin d,
        ((piLpTwoSingleComplexCLM d j).compLpL 2
          (volume : Measure (EuclideanSpace ℝ (Fin d)))).comp
          (rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ))) :=
  (rfl)

/-- In dimension $0$, the gradient Riesz transform vanishes identically. -/
@[simp, grind =]
theorem rieszGrad_zero : rieszGrad 0 = 0 := by
  simp [rieszGrad_def]

/-- Almost-everywhere coordinate evaluation of `rieszGrad`: for almost every $x \in \mathbb{R}^d$
and every $j \in \mathrm{Fin}\,d$, $((\mathrm{rieszGrad}\,d\,f)\,x)_j = (R_{e_j} f)(x)$. -/
theorem rieszGrad_apply_coord (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ j : Fin d,
      (rieszGrad d f : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin d ↦ ℂ)) x j =
        (rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) f :
          EuclideanSpace ℝ (Fin d) → ℂ) x := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  have hcomp_all : ∀ᵐ x ∂μ, ∀ k : Fin d,
      (((piLpTwoSingleComplexCLM d k).compLpL 2 μ
        (rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ)) f)) :
        EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin d ↦ ℂ)) x =
        @PiLp.single 2 (Fin d) (fun _ : Fin d ↦ ℂ) _ _ k
          (rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ)) f x) :=
    ae_all_iff.mpr fun k ↦
      ((piLpTwoSingleComplexCLM d k).coeFn_compLpL
        (rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ)) f)).mono fun x hx ↦ by
          simpa [piLpTwoSingleComplexCLM_apply] using hx
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin d ↦
      (piLpTwoSingleComplexCLM d k).compLpL 2 μ
        (rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ)) f)),
    hcomp_all] with x hsum hcomp j
  have happly_fn : rieszGrad d f =
      ∑ k : Fin d, (piLpTwoSingleComplexCLM d k).compLpL 2 μ
        (rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ)) f) := by
    rw [rieszGrad_def, sum_apply]; rfl
  have happly_j : ∀ s : Finset (Fin d),
      (∑ k ∈ s, ((piLpTwoSingleComplexCLM d k).compLpL 2 μ
        (rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ)) f)) x) j =
        ∑ k ∈ s, (((piLpTwoSingleComplexCLM d k).compLpL 2 μ
          (rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ)) f)) x) j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [happly_fn, hsum, happly_j Finset.univ]
  have hterm : ∑ k : Fin d, (((piLpTwoSingleComplexCLM d k).compLpL 2 μ
      (rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ)) f)) x) j =
      ∑ k : Fin d,
        if j = k then rieszTransform ℂ (EuclideanSpace.single k (1 : ℝ)) f x else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hcomp k, PiLp.single_apply]
  simp [hterm]

/-- Pointwise $\ell^2_d$ norm-square identity for `rieszGrad`:
$\lVert (\mathrm{rieszGrad}\,d\,f)(x) \rVert^2 = \sum_{j = 1}^d \lvert (R_{e_j} f)(x) \rvert^2$
almost everywhere on $\mathbb{R}^d$. -/
theorem norm_sq_rieszGrad_apply_ae (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ‖(rieszGrad d f : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin d ↦ ℂ)) x‖ ^ 2 =
        ∑ j : Fin d,
          ‖(rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) f :
            EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
  filter_upwards [rieszGrad_apply_coord d f] with x hx
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hx j]

private theorem l2_norm_sq_eq_integral_euclidean {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ}
    (g : Lp H 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖g‖ ^ 2 = ∫ x, ‖(g : EuclideanSpace ℝ (Fin d) → H) x‖ ^ 2
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have h1 : ‖g‖ ^ 2 = (⟪g, g⟫_ℂ).re := by
    simpa only [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) g)
  rw [h1, L2.inner_def]
  have hre := (Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)).symm
  refine (show (∫ x, ⟪g x, g x⟫_ℂ).re = _ from hre).trans
    (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  change (⟪g x, g x⟫_ℂ).re = ‖g x‖ ^ 2
  simpa only [RCLike.re_to_complex] using
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (g x)).symm

private theorem euclidean_basis_eq_single (d : ℕ) (j : Fin d) :
    EuclideanSpace.basisFun (Fin d) ℝ j = EuclideanSpace.single j (1 : ℝ) :=
  EuclideanSpace.basisFun_apply (Fin d) ℝ j

/-- Plancherel isometry for `rieszGrad` in positive dimension $d \ge 1$:
$\lVert \mathrm{rieszGrad}\,d\,f \rVert_{L^2} = \lVert f \rVert_{L^2}$ for every
$f \in L^2(\mathbb{R}^d, \mathbb{C})$. -/
@[simp, grind =]
theorem norm_rieszGrad_eq_norm {d : ℕ} (hd : 0 < d)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖rieszGrad d f‖ = ‖f‖ := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hint_j : ∀ j : Fin d,
      Integrable (fun x ↦
        ‖(rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) f :
          EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) μ := fun j ↦
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) f))
  have hsq : ‖rieszGrad d f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral_euclidean (rieszGrad d f),
      integral_congr_ae (norm_sq_rieszGrad_apply_ae d f),
      integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    have hsum_eq : (∑ j : Fin d,
        ∫ x, ‖(rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) f :
          EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂μ) =
        ∑ j : Fin d,
          ‖rieszTransform ℂ (EuclideanSpace.basisFun (Fin d) ℝ j) f‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← l2_norm_sq_eq_integral_euclidean, euclidean_basis_eq_single]
    rw [hsum_eq, sum_norm_rieszTransform_apply_sq (EuclideanSpace.basisFun (Fin d) ℝ) f]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For every dimension $d \in \mathbb{N}$ (including $d = 0$), `rieszGrad d` is a contraction on
$L^2(\mathbb{R}^d, \mathbb{C})$. -/
theorem norm_rieszGrad_le_one (d : ℕ) : ‖rieszGrad d‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul, norm_rieszGrad_eq_norm hd]

/-- In every positive dimension $d \ge 1$, the operator norm of `rieszGrad d` on
$L^2(\mathbb{R}^d, \mathbb{C})$ equals $1$. -/
theorem norm_rieszGrad_eq_one {d : ℕ} (hd : 0 < d) : ‖rieszGrad d‖ = 1 := by
  refine le_antisymm (norm_rieszGrad_le_one d) ?_
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hB_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) B :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hB_fin : (volume : Measure (EuclideanSpace ℝ (Fin d))) B < ∞ :=
    measure_ball_lt_top
  let f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    indicatorConstLp 2 measurableSet_ball hB_fin.ne (1 : ℂ)
  have hf_ne : f ≠ 0 := by
    rw [← norm_pos_iff, norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    simp only [norm_one, one_mul, one_div]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hB_pos.ne' hB_fin.ne) _
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  have hle := (rieszGrad d).le_opNorm f
  rw [norm_rieszGrad_eq_norm hd f] at hle
  exact (le_mul_iff_one_le_left hf_pos).mp hle

end RieszGrad

/-! ### 3. Gaussian Pairing Identity and Stein's Dimension-Free $L^p$ Bounds -/

section SteinDimensionFree

/-- **Gaussian pairing identity for Riesz transforms**: for every finite-dimensional real inner
product space $E$, direction $v \in E$, and functions $f, g \in L^2(E, \mathbb{C})$,
$$\langle g, R_v f \rangle_{L^2(E)} = \sqrt{\frac{\pi}{2}} \int_E \langle y, v \rangle_{\mathbb{R}}
  \langle g, H_y f \rangle_{L^2(E)}\,d\gamma_E(y).$$ -/
private theorem inner_rieszTransform_eq_sqrt_pi_div_two_mul_integral_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (v : E) (f g : Lp ℂ 2 (volume : Measure E)) :
    ⟪g, rieszTransform ℂ v f⟫_ℂ =
      (√(π / 2) : ℂ) *
        ∫ y : E, (⟪y, v⟫_ℝ : ℂ) * ⟪g, dirHilbertTransform ℂ y f⟫_ℂ ∂(stdGaussian E) := by
  let μ : Measure E := volume
  let γ : Measure E := stdGaussian E
  let φ : E → ℂ := fun ξ ↦
    ⟪(𝓕 g : Lp ℂ 2 μ) ξ, (𝓕 f : Lp ℂ 2 μ) ξ⟫_ℂ
  have hφ_int : Integrable φ μ := L2.integrable_inner (𝓕 g) (𝓕 f)
  have hy_int : Integrable (fun y : E ↦ ⟪y, v⟫_ℝ) γ := by
    have hmem : MemLp (fun y : E ↦ ⟪y, v⟫_ℝ) 1 γ :=
      (eLpNorm_inner_stdGaussian_eq v 1).trans_lt <|
        ENNReal.mul_lt_top eNorm_lt_top
          (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).eLpNorm_lt_top
    exact memLp_one_iff_integrable.mp hmem
  let Φ : E × E → ℂ := fun p ↦ (⟪p.1, v⟫_ℝ : ℂ) * dirHilbertSymbol p.1 p.2 * φ p.2
  have hΦ_meas : AEStronglyMeasurable Φ (γ.prod μ) := by
    have hm1 : Measurable (fun p : E × E ↦ (⟪p.1, v⟫_ℝ : ℂ) * dirHilbertSymbol p.1 p.2) :=
      (Complex.measurable_ofReal.comp
        (continuous_fst.inner continuous_const).measurable).mul measurable_uncurry_dirHilbertSymbol
    exact hm1.aestronglyMeasurable.mul (hφ_int.aestronglyMeasurable.comp_snd)
  have hΦ_int : Integrable Φ (γ.prod μ) := by
    have hdom : Integrable (fun p : E × E ↦ ‖⟪p.1, v⟫_ℝ‖ * ‖φ p.2‖) (γ.prod μ) :=
      hy_int.norm.mul_prod hφ_int.norm
    refine hdom.mono' hΦ_meas (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real]
    calc ‖⟪p.1, v⟫_ℝ‖ * ‖dirHilbertSymbol p.1 p.2‖ * ‖φ p.2‖
        ≤ ‖⟪p.1, v⟫_ℝ‖ * 1 * ‖φ p.2‖ := by
          gcongr
          exact norm_dirHilbertSymbol_le_one p.1 p.2
      _ = ‖⟪p.1, v⟫_ℝ‖ * ‖φ p.2‖ := by ring
  have hLHS : ⟪g, rieszTransform ℂ v f⟫_ℂ =
      (√(π / 2) : ℂ) * ∫ ξ : E, (∫ y : E, Φ (y, ξ) ∂γ) ∂μ := by
    rw [rieszTransform_def, Lp.inner_fourierMultiplierCLM_apply]
    have hcongr : (fun ξ : E ↦
        (rieszSymbolLp v : E → ℂ) ξ * φ ξ) =ᵐ[μ]
        fun ξ : E ↦ (√(π / 2) : ℂ) * ∫ y : E, Φ (y, ξ) ∂γ := by
      filter_upwards [coeFn_rieszSymbolLp v] with ξ hξ
      rw [hξ, rieszSymbol_eq_sqrt_pi_div_two_mul_integral_stdGaussian v ξ, mul_assoc]
      congr 1
      dsimp only [Φ]
      rw [← integral_mul_const]
    rw [integral_congr_ae hcongr, integral_const_mul]
  rw [hLHS, ← integral_integral_swap hΦ_int]
  congr 1
  have hae_y : ∀ᵐ y : E ∂γ,
      (∫ ξ : E, Φ (y, ξ) ∂μ) = (⟪y, v⟫_ℝ : ℂ) * ⟪g, dirHilbertTransform ℂ y f⟫_ℂ := by
    refine Eventually.of_forall fun y ↦ ?_
    rw [dirHilbertTransform_def, Lp.inner_fourierMultiplierCLM_apply]
    dsimp only [Φ]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dirHilbertSymbolLp y] with ξ hξ
    rw [hξ]
  exact integral_congr_ae hae_y

/-- **Stein's dimension-free $L^p$ bound ($1 < p < \infty$) for the Euclidean gradient Riesz
transform**: for every exponent $1 < p < \infty$ (`p : ℝ≥0∞`), there exists $M_p > 0$ depending
**only on $p$** such that for **every** dimension $d \in \mathbb{N}$ and every
$f \in L^2(\mathbb{R}^d, \mathbb{C})$,
$$\lVert \nabla (-\Delta)^{-1/2} f \rVert_{L^p(\mathbb{R}^d, \ell^2_d(\mathbb{C}))}
  \le M_p \lVert f \rVert_{L^p(\mathbb{R}^d, \mathbb{C})}.$$ -/
theorem exists_dimFree_eLpNorm_rieszGrad_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ M_p : ℝ≥0, 0 < M_p ∧
      ∀ (d : ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        eLpNorm (rieszGrad d f) p volume ≤ M_p * eLpNorm f p volume := by
  let p' : ℝ≥0∞ := p.conjExponent
  have hpp' : p.HolderConjugate p' := .conjExponent hp1.le
  have hp'1 : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').mp hp_top.lt_top
  have hp'_top : p' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).mpr hp1).ne
  obtain ⟨h_p, hhp_pos, hH_bound⟩ := exists_dimFree_eLpNorm_dirHilbertTransform_le hp1 hp_top
  have hm_lt : eLpNorm (id : ℝ → ℝ) p' (gaussianReal 0 1) < ∞ :=
    (memLp_id_gaussianReal' p' hp'_top).eLpNorm_lt_top
  let m_p' : ℝ≥0 := (eLpNorm (id : ℝ → ℝ) p' (gaussianReal 0 1)).toNNReal
  have hm_coe : (m_p' : ℝ≥0∞) = eLpNorm (id : ℝ → ℝ) p' (gaussianReal 0 1) :=
    ENNReal.coe_toNNReal hm_lt.ne
  let c_pi : ℝ≥0 := ⟨√(π / 2), Real.sqrt_nonneg _⟩
  let M_p : ℝ≥0 := max (2 * c_pi * m_p' * h_p) 1
  have hMp_pos : 0 < M_p := zero_lt_one.trans_le (le_max_right _ 1)
  have hMp_ge : ((2 * c_pi * m_p' * h_p : ℝ≥0) : ℝ≥0∞) ≤ M_p :=
    ENNReal.coe_le_coe.mpr (le_max_left _ 1)
  refine ⟨M_p, hMp_pos, fun d f ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let F := PiLp 2 (fun _ : Fin d ↦ ℂ)
  let μ : Measure E := volume
  let γ : Measure E := stdGaussian E
  refine (Lp.aestronglyMeasurable (rieszGrad d f)).eLpNorm_le_of_forall_enorm_integral_inner_le
    (𝕜 := ℂ) (q' := p') hp_top fun G s hs_fin hG_supp hG_top ↦ ?_
  have hG_mem2 : MemLp G 2 μ :=
    hG_top.mono_exponent_of_measure_support_ne_top hG_supp hs_fin le_top
  let G₂ : Lp F 2 μ := hG_mem2.toLp G
  have hG₂_ae : (G₂ : E → F) =ᵐ[μ] G := hG_mem2.coeFn_toLp
  let projCLM : Fin d → (F →L[ℂ] ℂ) := fun j ↦
    @PiLp.proj 2 ℂ (Fin d) (fun _ : Fin d ↦ ℂ) _ _ _ j
  let G_coord : Fin d → Lp ℂ 2 μ := fun j ↦ (projCLM j).compLpL 2 μ G₂
  have hG_coord_ae : ∀ j : Fin d, (G_coord j : E → ℂ) =ᵐ[μ] fun x ↦ G x j := fun j ↦ by
    filter_upwards [(projCLM j).coeFn_compLpL G₂, hG₂_ae] with x hx1 hx2
    have hx1' : (G_coord j : E → ℂ) x = projCLM j ((G₂ : E → F) x) := hx1
    rw [hx1', hx2]
    rfl
  have hconj_pair : conj (∫ x : E, ⟪(rieszGrad d f : E → F) x, G x⟫_ℂ ∂μ) =
      ∑ j : Fin d, ⟪G_coord j, rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) f⟫_ℂ := by
    have hpt : ∀ᵐ x : E ∂μ, ⟪(rieszGrad d f : E → F) x, G x⟫_ℂ =
        ∑ j : Fin d,
          ⟪(rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) f : E → ℂ) x,
            (G_coord j : E → ℂ) x⟫_ℂ := by
      filter_upwards [rieszGrad_apply_coord d f,
        ae_all_iff.mpr hG_coord_ae] with x hrf hgc
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hrf j, hgc j]
    rw [integral_congr_ae hpt,
      integral_finsetSum Finset.univ fun j _ ↦
        L2.integrable_inner (rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) f) (G_coord j),
      map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← L2.inner_def, inner_conj_symm]
  have hy_single_int : ∀ j : Fin d,
      Integrable (fun y : E ↦ ⟪y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) γ := fun j ↦ by
    have hmem : MemLp (fun y : E ↦ ⟪y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) 1 γ :=
      (eLpNorm_inner_stdGaussian_eq (EuclideanSpace.single j (1 : ℝ)) 1).trans_lt <|
        ENNReal.mul_lt_top eNorm_lt_top
          (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).eLpNorm_lt_top
    exact memLp_one_iff_integrable.mp hmem
  have hinner_meas : ∀ j : Fin d,
      AEStronglyMeasurable (fun y : E ↦ ⟪G_coord j, dirHilbertTransform ℂ y f⟫_ℂ) γ := fun j ↦ by
    have hcont_off : ContinuousOn
        (fun y : E ↦ ⟪G_coord j, dirHilbertTransform ℂ y f⟫_ℂ) {0}ᶜ := fun y hy ↦ by
      have ht : Tendsto (fun z : E ↦ ⟪G_coord j, dirHilbertTransform ℂ z f⟫_ℂ) (𝓝 y)
          (𝓝 ⟪G_coord j, dirHilbertTransform ℂ y f⟫_ℂ) :=
        ((continuous_const.inner continuous_id).tendsto _).comp
          (tendsto_dirHilbertTransform_apply hy f)
      exact ContinuousAt.continuousWithinAt ht
    have hm_piece : Measurable
        (Set.piecewise {0}ᶜ (fun y : E ↦ ⟪G_coord j, dirHilbertTransform ℂ y f⟫_ℂ) 0) :=
      hcont_off.measurable_piecewise continuousOn_const
        isClosed_singleton.isOpen_compl.measurableSet
    refine hm_piece.aestronglyMeasurable.congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy0 : y = 0
    · subst hy0; simp [Set.piecewise]
    · exact Set.piecewise_eq_of_mem _ _ _ (mem_compl_singleton_iff.mpr hy0)
  have hgauss_sum : (∑ j : Fin d,
      ⟪G_coord j, rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) f⟫_ℂ) =
      (√(π / 2) : ℂ) * ∫ y : E,
        (∫ x : E, (∑ j : Fin d, star (G x j) * (y j : ℂ)) *
          (dirHilbertTransform ℂ y f : E → ℂ) x ∂μ) ∂γ := by
    have hcoord_eq : ∀ j : Fin d,
        ⟪G_coord j, rieszTransform ℂ (EuclideanSpace.single j (1 : ℝ)) f⟫_ℂ =
          (√(π / 2) : ℂ) * ∫ y : E,
            (y j : ℂ) * ⟪G_coord j, dirHilbertTransform ℂ y f⟫_ℂ ∂γ := fun j ↦ by
      rw [inner_rieszTransform_eq_sqrt_pi_div_two_mul_integral_stdGaussian]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    simp_rw [hcoord_eq, ← Finset.mul_sum]
    congr 1
    have hint_term : ∀ j : Fin d,
        Integrable (fun y : E ↦ (y j : ℂ) * ⟪G_coord j, dirHilbertTransform ℂ y f⟫_ℂ) γ :=
      fun j ↦ by
        have hy_j : Integrable (fun y : E ↦ y j) γ := by
          have hlin : (fun y : E ↦ y j) =
              fun y : E ↦ ⟪y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
            ext y; rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
          rw [hlin]
          exact hy_single_int j
        refine (hy_j.norm.mul_const (‖G_coord j‖ * ‖f‖)).mono'
          ((Complex.measurable_ofReal.comp
            (EuclideanSpace.proj j).continuous.measurable).aestronglyMeasurable.mul
            (hinner_meas j))
          (.of_forall fun y ↦ ?_)
        rw [norm_mul, Complex.norm_real]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖⟪G_coord j, dirHilbertTransform ℂ y f⟫_ℂ‖
            ≤ ‖G_coord j‖ * ‖dirHilbertTransform ℂ y f‖ := norm_inner_le_norm _ _
          _ ≤ ‖G_coord j‖ * (1 * ‖f‖) := by
              gcongr
              exact (dirHilbertTransform ℂ y).le_opNorm f |>.trans
                (mul_le_mul_of_nonneg_right (norm_dirHilbertTransform_le_one y) (norm_nonneg f))
          _ = ‖G_coord j‖ * ‖f‖ := by ring
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_term j]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hterm_y : ∀ j : Fin d,
        (y j : ℂ) * ⟪G_coord j, dirHilbertTransform ℂ y f⟫_ℂ =
          ∫ x : E, star (G x j) * (y j : ℂ) * (dirHilbertTransform ℂ y f : E → ℂ) x ∂μ := fun j ↦ by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hG_coord_ae j] with x hx
      rw [hx, RCLike.inner_apply]
      change (y j : ℂ) * ((dirHilbertTransform ℂ y f : E → ℂ) x * star (G x j)) =
        star (G x j) * (y j : ℂ) * (dirHilbertTransform ℂ y f : E → ℂ) x
      ring
    simp_rw [hterm_y]
    have hint_x : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun x : E ↦
          star (G x j) * (y j : ℂ) * (dirHilbertTransform ℂ y f : E → ℂ) x) μ := fun j _ ↦ by
      have hint_inner := L2.integrable_inner (𝕜 := ℂ) (G_coord j) (dirHilbertTransform ℂ y f)
      refine (hint_inner.const_mul (y j : ℂ)).congr ?_
      filter_upwards [hG_coord_ae j] with x hx
      rw [RCLike.inner_apply, hx]
      change (y j : ℂ) * ((dirHilbertTransform ℂ y f : E → ℂ) x * star (G x j)) =
        star (G x j) * (y j : ℂ) * (dirHilbertTransform ℂ y f : E → ℂ) x
      ring
    rw [← integral_finsetSum Finset.univ hint_x]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Finset.sum_mul]
  have henorm_conj : ‖∫ x : E, ⟪(rieszGrad d f : E → F) x, G x⟫_ℂ ∂μ‖ₑ =
      ‖conj (∫ x : E, ⟪(rieszGrad d f : E → F) x, G x⟫_ℂ ∂μ)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
  rw [henorm_conj, hconj_pair, hgauss_sum, eNorm_mul]
  let Ψ : E → E → ℂ := fun y x ↦ ∑ j : Fin d, star (G x j) * (y j : ℂ)
  have hΨ_prod_meas : AEStronglyMeasurable (Function.uncurry Ψ) (γ.prod μ) := by
    have hsum : Function.uncurry Ψ =
        ∑ j : Fin d, fun pq : E × E ↦ star (G pq.2 j) * (pq.1 j : ℂ) := by
      ext ⟨y, x⟩
      simp [Ψ, Function.uncurry, Finset.sum_apply]
    rw [hsum]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ ?_
    have hmG : AEStronglyMeasurable (fun pq : E × E ↦ star (G pq.2 j)) (γ.prod μ) :=
      (continuous_star.comp_aestronglyMeasurable
        ((projCLM j).continuous.comp_aestronglyMeasurable
          hG_top.aestronglyMeasurable)).comp_snd
    have hmY : AEStronglyMeasurable (fun pq : E × E ↦ (pq.1 j : ℂ)) (γ.prod μ) :=
      (Complex.measurable_ofReal.comp
        ((EuclideanSpace.proj j).continuous.measurable.comp measurable_fst)).aestronglyMeasurable
    exact hmG.mul hmY
  have hslice_bound : ∀ y : E,
      ‖∫ x : E, Ψ y x * (dirHilbertTransform ℂ y f : E → ℂ) x ∂μ‖ₑ ≤
        eLpNorm (Ψ y) p' μ * (h_p * eLpNorm f p μ) := fun y ↦ by
    calc ‖∫ x : E, Ψ y x * (dirHilbertTransform ℂ y f : E → ℂ) x ∂μ‖ₑ
        ≤ eLpNorm (Ψ y) p' μ * eLpNorm (dirHilbertTransform ℂ y f) p μ :=
          enorm_integral_mul_le
      _ ≤ eLpNorm (Ψ y) p' μ * (h_p * eLpNorm f p μ) := by
          gcongr
          exact hH_bound y f
  have hswap : MeasurePreserving Prod.swap (μ.prod γ) (γ.prod μ) := Measure.measurePreserving_swap
  have hΨ_swap_meas : AEStronglyMeasurable (Function.uncurry fun x y ↦ Ψ y x) (μ.prod γ) :=
    hΨ_prod_meas.comp_measurePreserving hswap
  have hiter_eq : eLpNorm (fun y : E ↦ eLpNorm (Ψ y) p' μ) p' γ =
      eLpNorm (fun x : E ↦ eLpNorm (fun y : E ↦ Ψ y x) p' γ) p' μ := by
    have h1 := (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hΨ_prod_meas (p := p')).symm
    have h2 := TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hΨ_swap_meas (p := p')
    have h3 : eLpNorm (Function.uncurry Ψ) p' (γ.prod μ) =
        eLpNorm (Function.uncurry fun x y ↦ Ψ y x) p' (μ.prod γ) :=
      (eLpNorm_comp_measurePreserving hΨ_prod_meas hswap).symm
    exact h1.trans (h3.trans h2)
  have hiter_le : eLpNorm (fun y : E ↦ eLpNorm (Ψ y) p' μ) p' γ ≤
      2 * m_p' * eLpNorm G p' μ := by
    rw [hiter_eq]
    have hpt_x : ∀ x : E,
        eLpNorm (fun y : E ↦ Ψ y x) p' γ ≤ (2 * m_p' : ℝ≥0) * ‖G x‖ₑ := fun x ↦ by
      refine (eLpNorm_complexInner_stdGaussian_le (G x) hp'1.le).trans_eq ?_
      rw [ENNReal.coe_mul, ENNReal.coe_ofNat, hm_coe]
    have hsec_x_meas : AEStronglyMeasurable (fun x : E ↦ eLpNorm (fun y : E ↦ Ψ y x) p' γ) μ :=
      hΨ_swap_meas.eLpNorm_prod_right
    calc eLpNorm (fun x : E ↦ eLpNorm (fun y : E ↦ Ψ y x) p' γ) p' μ
        ≤ eLpNorm (fun x : E ↦ (2 * m_p' : ℝ≥0) * ‖G x‖ₑ) p' μ :=
          eLpNorm_mono_eNorm hsec_x_meas fun x ↦ by
            rw [eNorm_eq_self, eNorm_eq_self]
            exact hpt_x x
      _ = 2 * m_p' * eLpNorm G p' μ := by
          rw [eLpNorm_const_mul_ennreal hG_top.aestronglyMeasurable.eNorm.aestronglyMeasurable,
            eLpNorm_eNorm G hG_top.aestronglyMeasurable, ENNReal.coe_mul, ENNReal.coe_ofNat]
  let I_fn : E → ℂ := fun y ↦ ∫ x : E, Ψ y x * (dirHilbertTransform ℂ y f : E → ℂ) x ∂μ
  have hA_meas : AEStronglyMeasurable (fun y : E ↦ eLpNorm (Ψ y) p' μ) γ :=
    hΨ_prod_meas.eLpNorm_prod_right
  have hA_one_le_p' : ∫⁻ y : E, eLpNorm (Ψ y) p' μ ∂γ ≤
      eLpNorm (fun y : E ↦ eLpNorm (Ψ y) p' μ) p' γ := by
    have h1 : ∫⁻ y : E, eLpNorm (Ψ y) p' μ ∂γ =
        eLpNorm (fun y : E ↦ eLpNorm (Ψ y) p' μ) 1 γ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hA_meas]
      simp only [eNorm_eq_self]
    rw [h1]
    simpa only [measure_univ, ENNReal.one_rpow, mul_one] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp'1.le hA_meas
  have hc_pi_eq : ‖(√(π / 2) : ℂ)‖ₑ = (c_pi : ℝ≥0∞) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_coe_nnreal]
    rfl
  calc ‖(√(π / 2) : ℂ)‖ₑ * ‖∫ y : E, I_fn y ∂γ‖ₑ
      ≤ (c_pi : ℝ≥0∞) * ∫⁻ y : E, ‖I_fn y‖ₑ ∂γ := by
        rw [hc_pi_eq]
        exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm I_fn) bot_le
    _ ≤ (c_pi : ℝ≥0∞) * ∫⁻ y : E, eLpNorm (Ψ y) p' μ * (h_p * eLpNorm f p μ) ∂γ := by
        gcongr with y
        exact hslice_bound y
    _ = (c_pi : ℝ≥0∞) * ((∫⁻ y : E, eLpNorm (Ψ y) p' μ ∂γ) * (h_p * eLpNorm f p μ)) := by
        rw [lintegral_mul_const'' _ hA_meas.aemeasurable]
    _ ≤ (c_pi : ℝ≥0∞) * ((2 * m_p' * eLpNorm G p' μ) * (h_p * eLpNorm f p μ)) := by
        gcongr
        exact hA_one_le_p'.trans hiter_le
    _ = ((2 * c_pi * m_p' * h_p : ℝ≥0) : ℝ≥0∞) * eLpNorm f p μ * eLpNorm G p' μ := by
        push_cast
        ring
    _ ≤ M_p * eLpNorm f p μ * eLpNorm G p' μ := by
        gcongr

/-- **Stein's dimension-free strong-type $L^p$ extension ($1 < p < \infty$) for `rieszGrad`**:
for every $1 < p < \infty$, there exists $M_p > 0$ depending **only on $p$** such that in every
dimension $d \in \mathbb{N}$, `rieszGrad d` extends uniquely from $L^2 \cap L^p$ to a continuous
$\mathbb{C}$-linear operator
$L^p(\mathbb{R}^d, \mathbb{C}) \to L^p(\mathbb{R}^d, \ell^2_d(\mathbb{C}))$
of operator norm at most $M_p$. -/
theorem exists_dimFree_strongType_rieszGrad {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ M_p : ℝ, 0 < M_p ∧
      ∀ (d : ℕ) [Fact (1 ≤ p)],
        ∃! T : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
            Lp (PiLp 2 (fun _ : Fin d ↦ ℂ)) p (volume : Measure (EuclideanSpace ℝ (Fin d))),
          ‖T‖ ≤ M_p ∧
          ∀ (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (hf : MemLp (f : EuclideanSpace ℝ (Fin d) → ℂ) p volume),
            (T (hf.toLp (f : EuclideanSpace ℝ (Fin d) → ℂ)) :
              EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin d ↦ ℂ)) =ᵐ[volume]
              (rieszGrad d f : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin d ↦ ℂ)) := by
  obtain ⟨M_nn, hM_pos, hM_bd⟩ := exists_dimFree_eLpNorm_rieszGrad_le hp1 hp_top
  refine ⟨(M_nn : ℝ), NNReal.coe_pos.mpr hM_pos, fun d _ ↦ ?_⟩
  exact exists_unique_complex_strongTypeExtension (rieszGrad d) hp_top M_nn
    fun f _ ↦ hM_bd d f

/-- **Stein's dimension-free $L^p$ bound ($1 < p < \infty$) for directional Riesz transforms**:
for every exponent $1 < p < \infty$, there exists $M_p > 0$ depending **only on $p$** such that
for **every** finite-dimensional real inner product space $E$, every direction $v \in E$, and
every $f \in L^2(E, \mathbb{C})$,
$$\lVert R_v f \rVert_{L^p(E)} \le M_p \lVert v \rVert \lVert f \rVert_{L^p(E)}.$$ -/
theorem exists_dimFree_eLpNorm_rieszTransform_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ M_p : ℝ≥0, 0 < M_p ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (v : E) (f : Lp ℂ 2 (volume : Measure E)),
        eLpNorm (rieszTransform ℂ v f) p volume ≤ M_p * ‖v‖₊ * eLpNorm f p volume := by
  obtain ⟨M_p, hMp_pos, hgrad⟩ := exists_dimFree_eLpNorm_rieszGrad_le hp1 hp_top
  refine ⟨M_p, hMp_pos, fun {E} _ _ _ _ _ v f ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · rw [rieszTransform_zero, zero_apply,
      eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 (volume : Measure E)), eLpNorm_zero]
    exact zero_le
  let d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos_iff.mpr ⟨⟨v, 0, hv⟩⟩
  let j₀ : Fin d := ⟨0, hd_pos⟩
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hortho : Orthonormal ℝ (({j₀} : Set (Fin d)).domRestrict fun _ : Fin d ↦ u) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b := Subtype.ext (a.2.trans b.2.symm)
    subst hab
    simp [hu_norm]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin d).symm
  have hb₀ : b j₀ = u := hb j₀ (mem_singleton j₀)
  let Φ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := b.repr.symm
  have hΦ_single : Φ (EuclideanSpace.single j₀ (1 : ℝ)) = u := by
    rw [← hb₀]
    apply b.repr.injective
    simp [Φ, OrthonormalBasis.repr_self]
  let f_E : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Lp.compMeasurePreserving Φ Φ.measurePreserving f
  have hf_norm : eLpNorm (f_E : EuclideanSpace ℝ (Fin d) → ℂ) p volume =
      eLpNorm (f : E → ℂ) p volume := by
    rw [eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving f Φ.measurePreserving),
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) Φ.measurePreserving]
  have hu_riesz : eLpNorm (rieszTransform ℂ u f) p volume ≤ M_p * eLpNorm f p volume := by
    have hinter := rieszTransform_compMeasurePreserving_linearIsometry (F := ℂ) Φ
      (EuclideanSpace.single j₀ (1 : ℝ)) f
    rw [hΦ_single] at hinter
    have hnorm_eq : eLpNorm (rieszTransform ℂ (EuclideanSpace.single j₀ (1 : ℝ)) f_E) p volume =
        eLpNorm (rieszTransform ℂ u f) p volume := by
      rw [hinter, eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving _ Φ.measurePreserving),
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) Φ.measurePreserving]
    have hcoord_le : eLpNorm (rieszTransform ℂ (EuclideanSpace.single j₀ (1 : ℝ)) f_E) p volume ≤
        eLpNorm (rieszGrad d f_E) p volume := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [rieszGrad_apply_coord d f_E] with x hx
      rw [← hx j₀]
      exact PiLp.norm_apply_le
        ((rieszGrad d f_E : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin d ↦ ℂ)) x) j₀
    rw [← hnorm_eq, ← hf_norm]
    exact hcoord_le.trans (hgrad d f_E)
  have hv_eq : v = ‖v‖ • u := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hLHS_eq : eLpNorm (rieszTransform ℂ v f) p volume =
      (‖v‖₊ : ℝ≥0∞) * eLpNorm (rieszTransform ℂ u f) p volume := by
    conv_lhs => rw [hv_eq]
    rw [rieszTransform_smul, smul_apply,
      eLpNorm_congr_ae (Lp.coeFn_smul (‖v‖ : ℂ) (rieszTransform ℂ u f)), eLpNorm_const_smul,
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v), ofReal_norm,
      eNorm_eq_nnNorm]
  rw [hLHS_eq]
  calc (‖v‖₊ : ℝ≥0∞) * eLpNorm (rieszTransform ℂ u f) p volume
      ≤ (‖v‖₊ : ℝ≥0∞) * (M_p * eLpNorm f p volume) := by gcongr
    _ = M_p * ‖v‖₊ * eLpNorm f p volume := by ring

/-- **Stein's dimension-free strong-type $L^p$ extension ($1 < p < \infty$) for `rieszTransform`**:
for every $1 < p < \infty$, there exists $M_p > 0$ depending **only on $p$** such that on every
finite-dimensional real inner product space $E$ and along every direction $v \in E$,
`rieszTransform ℂ v` extends uniquely from $L^2 \cap L^p$ to a continuous $\mathbb{C}$-linear
operator $L^p(E, \mathbb{C}) \to L^p(E, \mathbb{C})$ of operator norm at most $M_p \lVert v \rVert$.
-/
theorem exists_dimFree_strongType_rieszTransform {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ M_p : ℝ, 0 < M_p ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ p)] (v : E),
        ∃! T : Lp ℂ p (volume : Measure E) →L[ℂ] Lp ℂ p (volume : Measure E),
          ‖T‖ ≤ M_p * ‖v‖ ∧
          ∀ (f : Lp ℂ 2 (volume : Measure E)) (hf : MemLp (f : E → ℂ) p volume),
            (T (hf.toLp (f : E → ℂ)) : E → ℂ) =ᵐ[volume]
              (rieszTransform ℂ v f : E → ℂ) := by
  obtain ⟨M_nn, hM_pos, hM_bd⟩ := exists_dimFree_eLpNorm_rieszTransform_le hp1 hp_top
  refine ⟨(M_nn : ℝ), NNReal.coe_pos.mpr hM_pos, fun {E} _ _ _ _ _ _ v ↦ ?_⟩
  let K : ℝ≥0 := M_nn * ‖v‖₊
  have hK_coe : (K : ℝ) = (M_nn : ℝ) * ‖v‖ := by simp [K]
  rw [← hK_coe]
  exact exists_unique_complex_strongTypeExtension (rieszTransform ℂ v) hp_top K fun f _ ↦ by
    simpa [K, ENNReal.coe_mul] using hM_bd v f

end SteinDimensionFree

/-! ### 4. Nontriviality and Endpoint ($p = \infty$) Sharpness Witnesses -/

section Witnesses

/-- **Nontriviality witness for `rieszGrad` and Stein's dimension-free $L^p$ bound**: for every
exponent $1 < p < \infty$, there exists $M_p > 0$ uniform in $d$ together with a concrete nonzero
input $f \in L^2(\mathbb{R}^2, \mathbb{C}) \cap L^p(\mathbb{R}^2, \mathbb{C})$ on $2$-dimensional
Euclidean space whose gradient Riesz transform is nonzero in both $L^2$ and $L^p$ and satisfies
$0 < \lVert \mathrm{rieszGrad}\,2\,f \rVert_{L^p} \le M_p \lVert f \rVert_{L^p} < \infty$. -/
theorem exists_nontrivial_dimFree_rieszGrad {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ M_p : ℝ≥0, 0 < M_p ∧
      (∀ (d : ℕ) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        eLpNorm (rieszGrad d g) p volume ≤ M_p * eLpNorm g p volume) ∧
      ∃ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
        MemLp (f : EuclideanSpace ℝ (Fin 2) → ℂ) p volume ∧
        0 < eLpNorm (rieszGrad 2 f) p volume ∧
        eLpNorm (rieszGrad 2 f) p volume ≤ M_p * eLpNorm f p volume ∧
        M_p * eLpNorm f p volume < ∞ := by
  obtain ⟨M_p, hMp_pos, hbd⟩ := exists_dimFree_eLpNorm_rieszGrad_le hp1 hp_top
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hB_pos : 0 < μ B := Metric.measure_ball_pos μ 0 zero_lt_one
  have hB_fin : μ B < ∞ := measure_ball_lt_top
  let f : Lp ℂ 2 μ := indicatorConstLp 2 measurableSet_ball hB_fin.ne (1 : ℂ)
  have hf_p : MemLp (f : EuclideanSpace ℝ (Fin 2) → ℂ) p μ :=
    (memLp_indicator_const p measurableSet_ball.nullMeasurableSet (1 : ℂ) (.inr hB_fin.ne)).ae_eq
      (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_ball) (hμs := hB_fin.ne)
        (c := (1 : ℂ))).symm
  have hf_ne : f ≠ 0 := by
    rw [← norm_pos_iff, norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    simp only [norm_one, one_mul, one_div]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hB_pos.ne' hB_fin.ne) _
  have hrg_ne : rieszGrad 2 f ≠ 0 := by
    rw [← norm_pos_iff, norm_rieszGrad_eq_norm two_pos]
    exact norm_pos_iff.mpr hf_ne
  have hrg_pos : 0 < eLpNorm (rieszGrad 2 f) p μ := by
    by_contra hnot
    have h0 : eLpNorm (rieszGrad 2 f) p μ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    have hae0 := (eLpNorm_eq_zero_iff (zero_lt_one.trans hp1).ne').mp h0
    exact hrg_ne (Lp.ext (hae0.trans (Lp.coeFn_zero _ 2 μ).symm))
  exact ⟨M_p, hMp_pos, hbd, f, hf_p, hrg_pos, hbd 2 f,
    ENNReal.mul_lt_top ENNReal.coe_lt_top hf_p.eLpNorm_lt_top⟩

/-- **Endpoint sharpness at $p = \infty$**: `rieszGrad 1` is **unbounded** from $L^\infty$ to
$L^\infty$ on $L^2(\mathbb{R}, \mathbb{C}) \cap L^\infty(\mathbb{R}, \mathbb{C})$, showing that the
hypothesis $p \neq \infty$ in `exists_dimFree_eLpNorm_rieszGrad_le` cannot be dropped. -/
theorem not_exists_eLpNorm_rieszGrad_top_le :
    ¬ ∃ M : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
        eLpNorm (rieszGrad 1 f) ∞ volume ≤ M * eLpNorm f ∞ volume := by
  rintro ⟨M, hM⟩
  let Φ : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  have hΦ_one : Φ (1 : ℝ) = EuclideanSpace.single 0 (1 : ℝ) := by
    ext i
    rw [Subsingleton.elim i 0]
    change ((OrthonormalBasis.singleton (Fin 1) ℝ).repr (1 : ℝ)) 0 =
      (EuclideanSpace.single 0 (1 : ℝ)) 0
    rw [OrthonormalBasis.singleton_repr, PiLp.single_eq_same]
  have h1D_bound : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (rieszTransform ℂ (1 : ℝ) g) ∞ volume ≤ M * eLpNorm g ∞ volume := fun g ↦ by
    let f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
      Lp.compMeasurePreserving Φ.symm Φ.symm.measurePreserving g
    have hf_eq : Lp.compMeasurePreserving Φ Φ.measurePreserving f = g := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving f Φ.measurePreserving,
        Φ.measurePreserving.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving g Φ.symm.measurePreserving)] with x h₁ h₂
      have h₂' : (f : EuclideanSpace ℝ (Fin 1) → ℂ) (Φ x) = g (Φ.symm (Φ x)) := h₂
      rw [h₁, Function.comp_apply, h₂', Φ.symm_apply_apply]
    have hg_top : eLpNorm (f : EuclideanSpace ℝ (Fin 1) → ℂ) ∞ volume =
        eLpNorm (g : ℝ → ℂ) ∞ volume := by
      rw [eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving g Φ.symm.measurePreserving),
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g) Φ.symm.measurePreserving]
    have hinter := rieszTransform_compMeasurePreserving_linearIsometry (F := ℂ) Φ (1 : ℝ) f
    rw [hΦ_one, hf_eq] at hinter
    have hR_top : eLpNorm (rieszTransform ℂ (1 : ℝ) g) ∞ volume ≤
        eLpNorm (rieszGrad 1 f) ∞ volume := by
      rw [hinter, eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving _ Φ.measurePreserving),
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) Φ.measurePreserving]
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [rieszGrad_apply_coord 1 f] with y hy
      rw [← hy 0]
      exact PiLp.norm_apply_le
        ((rieszGrad 1 f : EuclideanSpace ℝ (Fin 1) → PiLp 2 (fun _ : Fin 1 ↦ ℂ)) y) 0
    rw [← hg_top]
    exact hR_top.trans (hM f)
  let R : ℝ := Real.exp (π * ((M : ℝ) + 2))
  have hR_pos : 0 < R := Real.exp_pos _
  let s : Set ℝ := Icc (-R) 0
  have hs_comp : IsCompact s := isCompact_Icc
  have hs_fin : (volume : Measure ℝ) s < ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  let g : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hs_fin.ne (1 : ℂ)
  have hg_top_le : eLpNorm (g : ℝ → ℂ) ∞ volume ≤ 1 := by
    rw [eLpNorm_congr_ae (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc)
      (hμs := hs_fin.ne) (c := (1 : ℂ))),
      eLpNorm_exponent_top (aestronglyMeasurable_const.indicator measurableSet_Icc)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, eNorm_one]
    · rw [indicator_of_notMem hx, eNorm_zero]; exact zero_le_one
  have hg_supp : ∀ᵐ x : ℝ ∂volume, x ∉ s → (g : ℝ → ℂ) x = 0 := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc)
      (hμs := hs_fin.ne) (c := (1 : ℂ))] with x hx hxs
    rw [hx, indicator_of_notMem hxs]
  have hc1 : rieszConst ℝ = 1 / π := by
    rw [rieszConst_def, Module.finrank_self]
    norm_num
  have hae_rep := ae_rieszTransform_eq_integral (E := ℝ) (F := ℂ) (1 : ℝ) g hs_comp hg_supp
  have hae_bound := ae_le_eLpNormEssSup (f := (rieszTransform ℂ (1 : ℝ) g : ℝ → ℂ)) (μ := volume)
  have hIoo_pos : 0 < (volume : Measure ℝ) (Ioo (0 : ℝ) 1) := by
    rw [Real.volume_Ioo]; norm_num
  have hae_comb : ∀ᵐ x : ℝ ∂volume,
      x ∈ Ioo (0 : ℝ) 1 →
        ENNReal.ofReal ((M : ℝ) + 2) ≤ eLpNorm (rieszTransform ℂ (1 : ℝ) g) ∞ volume := by
    filter_upwards [hae_rep, hae_bound] with x hrep hbd hxIoo
    have hxs : x ∉ s := fun hmem ↦ hxIoo.1.not_ge hmem.2
    have hval := hrep hxs
    have hint_eq : (∫ y : ℝ, rieszKernel (1 : ℝ) (x - y) • (g : ℝ → ℂ) y) =
        ((π⁻¹ * Real.log ((x + R) / x) : ℝ) : ℂ) := by
      have hcongr : (fun y : ℝ ↦ rieszKernel (1 : ℝ) (x - y) • (g : ℝ → ℂ) y) =ᵐ[volume]
          s.indicator (fun y : ℝ ↦ ((π⁻¹ * (x - y)⁻¹ : ℝ) : ℂ)) := by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc)
          (hμs := hs_fin.ne) (c := (1 : ℂ))] with y hy
        rw [hy]
        by_cases hys : y ∈ s
        · rw [indicator_of_mem hys, indicator_of_mem hys, Complex.real_smul, mul_one]
          congr 1
          have hxy_pos : 0 < x - y := by linarith [hxIoo.1, hys.2]
          rw [rieszKernel_apply, hc1, Module.finrank_self, real_inner_comm, RCLike.inner_apply,
            conj_trivial, mul_one, Real.norm_of_nonneg hxy_pos.le]
          field_simp [Real.pi_pos.ne', hxy_pos.ne']
        · rw [indicator_of_notMem hys, smul_zero, indicator_of_notMem hys]
      rw [integral_congr_ae hcongr, integral_indicator measurableSet_Icc, integral_complex_ofReal]
      congr 1
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -R ≤ (0 : ℝ)),
        intervalIntegral.integral_const_mul]
      congr 1
      have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u⁻¹) x (a := -R) (b := 0)
      simp only [sub_zero, sub_neg_eq_add] at hcomp
      rw [hcomp, integral_inv_of_pos hxIoo.1 (add_pos hxIoo.1 hR_pos)]
    rw [hval, hint_eq] at hbd
    have hlog_ge : (M : ℝ) + 2 ≤ π⁻¹ * Real.log ((x + R) / x) := by
      have hx_pos : 0 < x := hxIoo.1
      have hx_lt : x < 1 := hxIoo.2
      have hquot : R ≤ (x + R) / x := by
        rw [le_div_iff₀ hx_pos]
        nlinarith
      have hlog_R : π * ((M : ℝ) + 2) ≤ Real.log ((x + R) / x) := by
        calc π * ((M : ℝ) + 2) = Real.log R := (Real.log_exp _).symm
          _ ≤ Real.log ((x + R) / x) := Real.log_le_log hR_pos hquot
      rw [inv_mul_eq_div, le_div_iff₀ Real.pi_pos]
      linarith
    have hnorm_ge : ENNReal.ofReal ((M : ℝ) + 2) ≤ ‖((π⁻¹ * Real.log ((x + R) / x) : ℝ) : ℂ)‖ₑ := by
      rw [← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (le_trans (by positivity) hlog_ge)]
      exact ENNReal.ofReal_le_ofReal hlog_ge
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact hnorm_ge.trans hbd
  -- Pick a point in `Ioo 0 1` where `hae_comb` holds
  have hex : ∃ x ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((M : ℝ) + 2) ≤ eLpNorm (rieszTransform ℂ (1 : ℝ) g) ∞ volume := by
    by_contra hno
    push Not at hno
    have hnull : (volume : Measure ℝ) (Ioo (0 : ℝ) 1) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_comb] with x hx hx_mem
      exact (hno x hx_mem).not_ge (hx hx_mem)
    exact hIoo_pos.ne' hnull
  obtain ⟨_, _, hge⟩ := hex
  have hle : eLpNorm (rieszTransform ℂ (1 : ℝ) g) ∞ volume ≤ M := by
    calc eLpNorm (rieszTransform ℂ (1 : ℝ) g) ∞ volume
        ≤ M * eLpNorm g ∞ volume := h1D_bound g
      _ ≤ M * 1 := by gcongr
      _ = M := mul_one _
  have hlt : (M : ℝ≥0∞) < ENNReal.ofReal ((M : ℝ) + 2) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  exact (hlt.trans_le (hge.trans hle)).false

end Witnesses

end TauCeti

end
