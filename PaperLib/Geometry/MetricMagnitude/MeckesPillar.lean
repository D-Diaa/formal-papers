module

public import PaperLib.Geometry.MetricMagnitude.PositiveDefinite
public import Mathlib.Analysis.Normed.Lp.PiLp

import PaperLib.Geometry.MetricMagnitude.SeparableEmbedding
import PaperLib.Geometry.MetricMagnitude.SphericalEmbedding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Meckes and Bretagnolle–Dacunha-Castelle–Krivine $L_1$-Embedding Theorems

This module proves under standard Lean axioms two classical theorems on isometric linear
embeddings into $L_1([0, 1])$, together with their standard normed-space consequences, explicit
elementary base cases, and hypothesis-sharpness counterexamples.

## Main declarations

* `Metric.meckes_separable_posDef_normedSpace_linearIsometry_L1`: Meckes's $L_1$-embedding theorem
  (Meckes 2013, Corollary 3.5), stating that every separable positive definite real normed space
  embeds linearly isometrically into $L_1([0, 1])$.
* `Metric.bretagnolle_dacunhaCastelle_krivine_piLp_linearIsometry_L1`: the
  Bretagnolle–Dacunha-Castelle–Krivine theorem (1966; Meckes 2013, Corollary 3.5 / Example 3.6),
  stating that $\ell_p^N$ embeds linearly isometrically into $L_1([0, 1])$ for all $1 \le p \le 2$
  and $N \in \mathbb{N}$.
* `Metric.isPosDef_iff_nonempty_linearIsometry_L1`: equivalence between positive definiteness and
  linear isometric embeddability into $L_1([0, 1])$ for separable real normed spaces.
* `Metric.isPosDef_piLp_of_one_le_of_le_two`, `Metric.isPosDefAt_piLp_of_one_le_of_le_two`:
  positive definiteness of $\ell_p^N$ for $1 \le p \le 2$.
* `Metric.exists_finiteDim_subspace_linearIsometryEquiv_L1_of_finiteDimensional_isPosDef`,
  `Metric.exists_finiteDim_subspace_linearIsometryEquiv_L1_of_isometry_L1`: existence of a
  finite-dimensional linear subspace $W \le L_1([0, 1])$ linearly isometric to any
  finite-dimensional real normed space that is positive definite or admits a (not necessarily
  linear) metric isometry into $L_1([0, 1])$.
* `Metric.nonempty_piLp_one_linearIsometry_L1`, `Metric.nonempty_real_linearIsometry_L1`: explicit
  base cases under standard Lean axioms for $p = 1$ and $V = \mathbb{R}$.
* `Metric.not_isPosDef_piLp_top_fin_four`, `Metric.not_exists_isometry_piLp_top_fin_four_L1`,
  `Metric.not_exists_injective_isometry_firstCoordIntPair_L1`: sharpness counterexamples under
  standard Lean axioms via the five-point $K_{3,2}$ configuration in $\ell_\infty^4$ and the
  non-separated pseudo-metric space `MagnitudeHomology.FirstCoordIntPair`.
-/

@[expose] public section

namespace Metric

open TopologicalSpace PaperLib
open scoped ENNReal NNReal

universe u

/-! ### Private positive-semidefinite and Bernstein subordination helpers -/

private lemma isPosDef_posSemidef_exp_neg_norm
    {V : Type u} [NormedAddCommGroup V] (hpd : IsPosDef V) :
    Matrix.PosSemidef (fun x y : V ↦ Real.exp (-‖x - y‖)) := by
  classical
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun x y ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩
  · simp [norm_sub_rev]
  · let F : Finset V := Finset.univ.image v
    let g : ι → ↥F := fun i ↦ ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
    have hsub : Matrix.PosSemidef
        ((MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-1))).submatrix g g) :=
      (hpd F).posSemidef.submatrix g
    have hnn := (TauCeti.posSemidef_iff_finite_sum.mp hsub).2 id c
    refine hnn.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hentry : (Real.exp (-1)) ^ dist (g i) (g j) = Real.exp (-‖v i - v j‖) := by
      rw [Subtype.dist_eq, dist_eq_norm, ← Real.exp_mul, neg_one_mul]
    simp [hentry]

private lemma posSemidef_exp_neg_rpow_of_posSemidef_exp_neg_mul
    {X : Type*} {ψ : X → X → ℝ} (hsymm : ∀ x y, ψ x y = ψ y x)
    (hnn : ∀ x y, 0 ≤ ψ x y)
    (hpd : ∀ c : ℝ, 0 ≤ c → Matrix.PosSemidef (fun x y : X ↦ Real.exp (-c * ψ x y)))
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Matrix.PosSemidef (fun x y : X ↦ Real.exp (-t * (ψ x y) ^ s)) := by
  let f : ℝ → ℝ := fun w ↦ Real.exp (-t * w ^ s)
  have hf : TauCeti.IsContinuousCompletelyMonotoneOnIoi f :=
    TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow ht hs0 hs1
  let μ : MeasureTheory.Measure ℝ≥0 := TauCeti.bernsteinMeasure f
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun x y ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩
  · simp [hsymm x y]
  · have hrep : ∀ i j : ι,
        Real.exp (-t * (ψ (v i) (v j)) ^ s) =
          ∫ r : ℝ≥0, Real.exp (-(r : ℝ) * ψ (v i) (v j)) ∂μ := fun i j ↦ by
      have hlap := (TauCeti.laplaceTransform_bernsteinMeasure hf (hnn (v i) (v j))).symm
      rw [TauCeti.laplaceTransform_apply] at hlap
      refine hlap.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_))
      exact congrArg Real.exp (by ring)
    have hint : ∀ i j : ι, MeasureTheory.Integrable
        (fun r : ℝ≥0 ↦ star (c i) * Real.exp (-(r : ℝ) * ψ (v i) (v j)) * c j) μ := fun i j ↦ by
      have hcont : Continuous (fun r : ℝ≥0 ↦ Real.exp (-(r : ℝ) * ψ (v i) (v j))) := by
        fun_prop
      have hexp_int : MeasureTheory.Integrable
          (fun r : ℝ≥0 ↦ Real.exp (-(r : ℝ) * ψ (v i) (v j))) μ := by
        refine (MeasureTheory.integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun r ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.2) (hnn (v i) (v j)))
      exact (hexp_int.const_mul (star (c i))).mul_const (c j)
    have hsum : (∑ i : ι, ∑ j : ι, star (c i) * Real.exp (-t * (ψ (v i) (v j)) ^ s) * c j) =
        ∫ r : ℝ≥0,
          (∑ i : ι, ∑ j : ι, star (c i) * Real.exp (-(r : ℝ) * ψ (v i) (v j)) * c j) ∂μ := by
      calc
        _ = ∑ i : ι, ∑ j : ι,
              ∫ r : ℝ≥0, star (c i) * Real.exp (-(r : ℝ) * ψ (v i) (v j)) * c j ∂μ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hrep i j, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
        _ = ∑ i : ι, ∫ r : ℝ≥0,
              (∑ j : ι, star (c i) * Real.exp (-(r : ℝ) * ψ (v i) (v j)) * c j) ∂μ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
        _ = ∫ r : ℝ≥0,
              (∑ i : ι, ∑ j : ι, star (c i) * Real.exp (-(r : ℝ) * ψ (v i) (v j)) * c j) ∂μ :=
            (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
              MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint i j).symm
    rw [hsum]
    exact MeasureTheory.integral_nonneg fun r ↦
      (TauCeti.posSemidef_iff_finite_sum.mp (hpd (r : ℝ) r.2)).2 v c

open scoped ComplexOrder in
private lemma posSemidef_exp_neg_mul_sq_sub {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosSemidef (fun a b : ℝ ↦ Real.exp (-c * (a - b) ^ 2)) := by
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun a b ↦ ?_, fun {ι : Type} _ v x ↦ ?_⟩
  · simp only [star_trivial]
    congr 1
    ring
  · have hC := (TauCeti.posSemidef_iff_finite_sum.mp
      (TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := ℝ) hc)).2 v (fun i ↦ (x i : ℂ))
    have heq : (∑ i : ι, ∑ j : ι,
          star (x i : ℂ) * Complex.exp (-(c * ‖v i - v j‖ ^ 2 : ℝ)) * (x j : ℂ)) =
        ((∑ i : ι, ∑ j : ι, star (x i) * Real.exp (-c * (v i - v j) ^ 2) * x j : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : c * ‖v i - v j‖ ^ 2 = c * (v i - v j) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
      rw [harg, ← Complex.ofReal_neg, neg_mul, ← Complex.ofReal_exp]
      simp [RCLike.star_def]
    rw [heq] at hC
    exact (RCLike.ofReal_nonneg (K := ℂ)).mp hC

/-! ### Canonical $L_1$-embedding theorems -/

/-- **Meckes $L_1$-embedding theorem**: every separable positive definite real normed space embeds
linearly isometrically into $L_1([0, 1])$ (Meckes 2013). -/
theorem meckes_separable_posDef_normedSpace_linearIsometry_L1
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [SeparableSpace V]
    (hpd : IsPosDef V) :
    Nonempty (V →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hK : Matrix.PosSemidef (fun x y : V ↦ Real.exp (-‖x - y‖)) :=
    isPosDef_posSemidef_exp_neg_norm hpd
  refine nonempty_linearIsometry_L1_iff_forall_finiteDimensional.mpr fun W _ ↦ ?_
  have hW : Matrix.PosSemidef (fun x y : W ↦ Real.exp (-‖x - y‖)) := by
    have heq : (fun x y : W ↦ Real.exp (-‖x - y‖)) =
        Matrix.submatrix (fun x y : V ↦ Real.exp (-‖x - y‖)) Subtype.val Subtype.val := by
      ext x y
      rfl
    rw [heq]
    exact hK.submatrix Subtype.val
  exact nonempty_linearIsometry_L1_of_finiteDimensional_of_posSemidef_exp_neg_norm hW

/-- **Bretagnolle–Dacunha-Castelle–Krivine $L_1$-embedding theorem for $\ell_p^N$**: for every
real exponent $1 \le p \le 2$ and dimension $N \in \mathbb{N}$, the space $\ell_p^N$ embeds
linearly isometrically into $L_1([0, 1])$ (Bretagnolle–Dacunha-Castelle–Krivine 1966; Meckes
2013). -/
theorem bretagnolle_dacunhaCastelle_krivine_piLp_linearIsometry_L1
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (N : ℕ) :
    Nonempty (PiLp (ENNReal.ofReal p) (fun _ : Fin N ↦ ℝ) →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  let E := PiLp (ENNReal.ofReal p) (fun _ : Fin N ↦ ℝ)
  have hp_pos : 0 < p := by linarith
  have hcoord : ∀ t : ℝ, 0 ≤ t →
      Matrix.PosSemidef (fun a b : ℝ ↦ Real.exp (-t * |a - b| ^ p)) := fun t ht ↦ by
    have h1 := posSemidef_exp_neg_rpow_of_posSemidef_exp_neg_mul
      (ψ := fun a b : ℝ ↦ (a - b) ^ 2) (s := p / 2)
      (fun a b ↦ by ring) (fun a b ↦ sq_nonneg _)
      (fun _ hc ↦ posSemidef_exp_neg_mul_sq_sub hc) ht (by positivity) (by linarith)
    have heq : (fun a b : ℝ ↦ Real.exp (-t * ((a - b) ^ 2) ^ (p / 2))) =
        fun a b : ℝ ↦ Real.exp (-t * |a - b| ^ p) := by
      ext a b
      have hsq : (a - b) ^ 2 = |a - b| ^ (2 : ℝ) := by
        rw [← sq_abs, Real.rpow_two]
      have hmul : 2 * (p / 2) = p := by ring
      rw [hsq, ← Real.rpow_mul (abs_nonneg _), hmul]
    rwa [heq] at h1
  have hp_sum : ∀ t : ℝ, 0 ≤ t →
      Matrix.PosSemidef (fun x y : E ↦ Real.exp (-t * ‖x - y‖ ^ p)) := fun t ht ↦ by
    have hprod : Matrix.PosSemidef
        (fun x y : E ↦ ∏ i ∈ (Finset.univ : Finset (Fin N)),
          Real.exp (-t * |(x - y) i| ^ p)) := by
      refine TauCeti.posSemidef_schur_finset_prod fun i _ ↦ ?_
      have heq : (fun x y : E ↦ Real.exp (-t * |(x - y) i| ^ p)) =
          Matrix.submatrix (fun a b : ℝ ↦ Real.exp (-t * |a - b| ^ p))
            (fun x : E ↦ x i) (fun x : E ↦ x i) := by
        ext x y
        rfl
      rw [heq]
      exact (hcoord t ht).submatrix (fun x : E ↦ x i)
    have hprod_eq : (fun x y : E ↦ ∏ i ∈ (Finset.univ : Finset (Fin N)),
          Real.exp (-t * |(x - y) i| ^ p)) =
        fun x y : E ↦ Real.exp (-t * ‖x - y‖ ^ p) := by
      ext x y
      rw [← Real.exp_sum]
      congr 1
      have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
      have hnorm : ‖x - y‖ = (∑ i : Fin N, |(x - y) i| ^ p) ^ (1 / p) := by
        rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hp_pos), htoReal]
        simp_rw [Real.norm_eq_abs]
      have hsum_nn : 0 ≤ ∑ i : Fin N, |(x - y) i| ^ p :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
      rw [hnorm, ← Real.rpow_mul hsum_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
        Finset.mul_sum]
    rwa [hprod_eq] at hprod
  have hnorm_pd : Matrix.PosSemidef (fun x y : E ↦ Real.exp (-‖x - y‖)) := by
    have h1 := posSemidef_exp_neg_rpow_of_posSemidef_exp_neg_mul
      (ψ := fun x y : E ↦ ‖x - y‖ ^ p)
      (fun x y ↦ by rw [norm_sub_rev])
      (fun x y ↦ Real.rpow_nonneg (norm_nonneg _) p)
      hp_sum zero_le_one (by positivity) (inv_le_one_of_one_le₀ hp1)
    have heq : (fun x y : E ↦ Real.exp (-1 * (‖x - y‖ ^ p) ^ p⁻¹)) =
        fun x y : E ↦ Real.exp (-‖x - y‖) := by
      ext x y
      rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one, neg_one_mul]
    rwa [heq] at h1
  exact nonempty_linearIsometry_L1_of_finiteDimensional_of_posSemidef_exp_neg_norm hnorm_pd

/-! ### Standard consequences -/

/-- A separable real normed space is positive definite if and only if it embeds linearly
isometrically into $L_1([0, 1])$. -/
theorem isPosDef_iff_nonempty_linearIsometry_L1
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [SeparableSpace V] :
    IsPosDef V ↔
      Nonempty (V →ₗᵢ[ℝ]
        MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  ⟨meckes_separable_posDef_normedSpace_linearIsometry_L1,
    fun ⟨f⟩ ↦ f.isometry.isPosDef isPosDef_lp_one_Icc⟩

/-- For $1 \le p \le 2$ and every $N \in \mathbb{N}$, the finite-dimensional space $\ell_p^N$ is
positive definite. -/
theorem isPosDef_piLp_of_one_le_of_le_two
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {N : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    IsPosDef (PiLp (ENNReal.ofReal p) (fun _ : Fin N ↦ ℝ)) := by
  obtain ⟨f⟩ := bretagnolle_dacunhaCastelle_krivine_piLp_linearIsometry_L1 hp1 hp2 N
  exact f.isometry.isPosDef isPosDef_lp_one_Icc

/-- For $1 \le p \le 2$, every $N \in \mathbb{N}$, and every scale $t > 0$, the space $\ell_p^N$ is
positive definite at scale $t$. -/
theorem isPosDefAt_piLp_of_one_le_of_le_two
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {N : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {t : ℝ} (ht : 0 < t) :
    IsPosDefAt (PiLp (ENNReal.ofReal p) (fun _ : Fin N ↦ ℝ)) t := by
  obtain ⟨f⟩ := bretagnolle_dacunhaCastelle_krivine_piLp_linearIsometry_L1 hp1 hp2 N
  exact f.isometry.isPosDefAt (isPosDefAt_lp_one_Icc ht)

/-- Every finite-dimensional positive definite real normed space is linearly isometric to a
finite-dimensional subspace of $L_1([0, 1])$. -/
theorem exists_finiteDim_subspace_linearIsometryEquiv_L1_of_finiteDimensional_isPosDef
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hpd : IsPosDef V) :
    ∃ W : Submodule ℝ (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))),
      FiniteDimensional ℝ W ∧ Nonempty (V ≃ₗᵢ[ℝ] W) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨f⟩ := meckes_separable_posDef_normedSpace_linearIsometry_L1 hpd
  refine ⟨LinearMap.range f.toLinearMap, inferInstance, ⟨?_⟩⟩
  exact
    { LinearEquiv.ofInjective f.toLinearMap f.injective with
      norm_map' := f.norm_map }

/-- Every finite-dimensional real normed space admitting a (not necessarily linear) metric isometry
into $L_1([0, 1])$ is linearly isometric to a finite-dimensional subspace of $L_1([0, 1])$. -/
theorem exists_finiteDim_subspace_linearIsometryEquiv_L1_of_isometry_L1
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hf : ∃ f : V → MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      Isometry f) :
    ∃ W : Submodule ℝ (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))),
      FiniteDimensional ℝ W ∧ Nonempty (V ≃ₗᵢ[ℝ] W) := by
  obtain ⟨f, hiso⟩ := hf
  exact exists_finiteDim_subspace_linearIsometryEquiv_L1_of_finiteDimensional_isPosDef
    (hiso.isPosDef isPosDef_lp_one_Icc)

/-! ### Base cases and hypothesis-sharpness counterexamples -/

/-- Base case ($p = 1$): for every $N \in \mathbb{N}$, $\ell_1^N$ admits an explicit linear
isometry into $L_1([0, 1])$. -/
theorem nonempty_piLp_one_linearIsometry_L1 (N : ℕ) :
    Nonempty (PiLp 1 (fun _ : Fin N ↦ ℝ) →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  ⟨piLpOneToLpOneIcc N⟩

private def realToPiLpOne : ℝ →ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 1 ↦ ℝ) where
  toFun r := WithLp.toLp 1 (fun _ ↦ r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' r := by
    rw [PiLp.norm_eq_of_L1]
    simp only [Fin.sum_univ_one]
    rfl

/-- Base case ($V = \mathbb{R}$): the real line admits an explicit linear isometry into
$L_1([0, 1])$. -/
theorem nonempty_real_linearIsometry_L1 :
    Nonempty (ℝ →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  ⟨(piLpOneToLpOneIcc 1).comp realToPiLpOne⟩

private noncomputable def k32Point : Fin 5 → PiLp ⊤ (fun _ : Fin 4 ↦ ℝ)
  | ⟨0, _⟩ => WithLp.toLp ⊤ ![1 / 4, -1 / 4, -1 / 4, 0]
  | ⟨1, _⟩ => WithLp.toLp ⊤ ![-1 / 4, 1 / 4, -1 / 4, 0]
  | ⟨2, _⟩ => WithLp.toLp ⊤ ![-1 / 4, -1 / 4, 1 / 4, 0]
  | ⟨3, _⟩ => WithLp.toLp ⊤ ![0, 0, 0, 1 / 4]
  | ⟨4, _⟩ => WithLp.toLp ⊤ ![0, 0, 0, -1 / 4]

private lemma piLp_top_fin4_dist_eq (x y : PiLp ⊤ (fun _ : Fin 4 ↦ ℝ)) :
    dist x y = max (max |x 0 - y 0| |x 1 - y 1|) (max |x 2 - y 2| |x 3 - y 3|) := by
  rw [dist_eq_norm, PiLp.norm_eq_ciSup]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun k ↦ ?_
    fin_cases k <;> simp [Real.norm_eq_abs]
  · have hle : ∀ k : Fin 4, |x k - y k| ≤ ⨆ i : Fin 4, ‖(x - y) i‖ := fun k ↦ by
      simpa [Real.norm_eq_abs] using
        le_ciSup (f := fun i : Fin 4 ↦ ‖(x - y) i‖) (Set.finite_range _).bddAbove k
    exact max_le (max_le (hle 0) (hle 1)) (max_le (hle 2) (hle 3))

private lemma dist_k32Point (i j : Fin 5) :
    dist (k32Point i) (k32Point j) =
      if i = j then 0 else if (i.1 < 3) = (j.1 < 3) then (1 / 2 : ℝ) else 1 / 4 := by
  fin_cases i <;> fin_cases j <;>
    simp only [piLp_top_fin4_dist_eq, k32Point, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    norm_num

private lemma k32Point_injective : Function.Injective k32Point := by
  intro i j hij
  by_contra hne
  have hdist : dist (k32Point i) (k32Point j) = 0 := by rw [hij, dist_self]
  rw [dist_k32Point] at hdist
  simp only [hne, ↓reduceIte] at hdist
  split_ifs at hdist <;> norm_num at hdist

/-- Sharpness counterexample ($p = \infty$): the normed space $\ell_\infty^4$ is not positive
definite, witnessed by the five-point $K_{3,2}$ configuration with edges of length $1/4$ and
non-edges of length $1/2$. -/
theorem not_isPosDef_piLp_top_fin_four :
    ¬ IsPosDef (PiLp ⊤ (fun _ : Fin 4 ↦ ℝ)) := by
  intro hpd
  let Z : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i j ↦ (Real.exp (-1)) ^ dist (k32Point i) (k32Point j)
  have hZ : Z.PosDef := hpd.posDef_of_injective k32Point_injective
  let v : Fin 5 → ℝ := ![2, 2, 2, -3, -3]
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [v] at h0
  have hpos : 0 < star v ⬝ᵥ Z.mulVec v := hZ.dotProduct_mulVec_pos hv
  let q : ℝ := Real.exp (-1 / 4)
  have hq_pow : (Real.exp (-1)) ^ (1 / 4 : ℝ) = q := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hq_sq : (Real.exp (-1)) ^ (1 / 2 : ℝ) = q ^ 2 := by
    rw [← Real.exp_mul, sq, ← Real.exp_add]
    congr 1
    ring
  have hZ_apply : ∀ i j : Fin 5,
      Z i j = if i = j then 1 else if (i.1 < 3) = (j.1 < 3) then q ^ 2 else q := by
    intro i j
    simp only [Z, Matrix.of_apply, dist_k32Point]
    split_ifs
    · simp
    · exact hq_sq
    · exact hq_pow
  have hquad : star v ⬝ᵥ Z.mulVec v = 6 * (1 - q) * (5 - 7 * q) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_five, hZ_apply, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    ring
  have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_quarter_lt : Real.exp (1 / 4) < 7 / 5 := by
    have hpow : (Real.exp (1 / 4)) ^ 4 < (7 / 5 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      norm_num
      linarith
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow
  have h5_lt_7q : 5 < 7 * q := by
    have hq_pos : 0 < q := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hexp_quarter_lt
      (mul_pos (by norm_num : (0 : ℝ) < 5) hq_pos)
    have hcancel : Real.exp (1 / 4) * (5 * q) = 5 := by
      have hexp0 : Real.exp (1 / 4) * q = 1 := by
        rw [← Real.exp_add]
        norm_num
      linarith [hexp0]
    linarith
  have hneg : 6 * (1 - q) * (5 - 7 * q) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr hq_lt_one))
      (sub_neg.mpr h5_lt_7q)
  linarith

/-- Sharpness counterexample ($p = \infty$): the normed space $\ell_\infty^4$ admits no metric
isometry (and in particular no linear isometry) into $L_1([0, 1])$. -/
theorem not_exists_isometry_piLp_top_fin_four_L1 :
    ¬ ∃ f : PiLp ⊤ (fun _ : Fin 4 ↦ ℝ) →
        MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      Isometry f := by
  rintro ⟨f, hf⟩
  exact not_isPosDef_piLp_top_fin_four (hf.isPosDef isPosDef_lp_one_Icc)

/-- Sharpness counterexample (non-separation): the finite pseudo-metric space
`MagnitudeHomology.FirstCoordIntPair` is not positive definite (`not_isPosDef_firstCoordIntPair`)
and admits no injective isometry into $L_1([0, 1])$. -/
theorem not_exists_injective_isometry_firstCoordIntPair_L1 :
    ¬ ∃ f : MagnitudeHomology.FirstCoordIntPair →
        MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      Isometry f ∧ Function.Injective f := by
  rintro ⟨f, hf, hinj⟩
  exact not_isPosDef_firstCoordIntPair
    (isPosDefAt_of_isometry_of_injective hf hinj isPosDef_lp_one_Icc)

end Metric
