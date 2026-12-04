/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import PaperLib.Topology.Grassmannian.GapMetric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Projection.Gap

/-!
# Euclidean Product Subspaces, Symplectic Adjoints, and SCD Derivatives

Euclidean subspace planes, symplectic adjoint duality, the graphical smoothness locus, primal
and adjoint subspace-containing (SC) derivatives, and the SCD property:

1. **Euclidean product and adjoint subspaces**: `SubspacePlane`, `euclideanProdEquiv`,
   `toEuclideanL2`, `toProductSubspace`, `ofProductSubspace`, `symplecticSwapEquiv`,
   `adjointSubspace` (isometry and involutivity), `rangePairSubspace`, and `rangeGraphSubspace`.
2. **Graphical smoothness locus, SC derivatives, and SCD property**: `graphProd`,
   `graphicallySmoothLocus`, `tangentSubspace`, `primalSCDeriv`, `adjointSCDeriv`, closed-graph
   properties, coderivative inclusion `adjointSCDeriv_subset_innerLimitingCoderivative`,
   `HasSCDPropertyAt`, `HasSCDPropertyAround`, `IsSCDMapping`, compactness characterizations,
   and single-valued continuous/Lipschitz Bouligand Jacobian formulas.

## Main declarations
- `VariationalAnalysis.SubspacePlane`, `VariationalAnalysis.euclideanProdEquiv`,
  `VariationalAnalysis.toEuclideanL2`, `VariationalAnalysis.toProductSubspace`,
  `VariationalAnalysis.ofProductSubspace`, `VariationalAnalysis.symplecticSwapEquiv`,
  `VariationalAnalysis.adjointSubspace`, `VariationalAnalysis.rangePairSubspace`,
  `VariationalAnalysis.rangeGraphSubspace`.
- `VariationalAnalysis.graphProd`, `VariationalAnalysis.graphicallySmoothLocus`,
  `VariationalAnalysis.tangentSubspace`, `VariationalAnalysis.primalSCDeriv`,
  `VariationalAnalysis.adjointSCDeriv`, `VariationalAnalysis.HasSCDPropertyAt`,
  `VariationalAnalysis.HasSCDPropertyAround`, `VariationalAnalysis.IsSCDMapping`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

noncomputable section

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α] {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))
    (by simpa using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hbc))

private lemma mem_innerFrechetNormalCone_of_forall_inner_nonpos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {S : Set H} {x w : H} (hx : x ∈ S) (hw : ∀ v ∈ posTangentConeAt S x, ⟪w, v⟫_ℝ ≤ 0) :
    w ∈ innerFrechetNormalCone S x := by
  rw [mem_innerFrechetNormalCone_iff, mem_frechetNormalCone_iff_exists_pos]
  refine ⟨hx, fun ε hε ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hex : ∀ k : ℕ, ∃ y ∈ S, ‖y - x‖ < (1 : ℝ) / ((k : ℝ) + 1) ∧
      ε * ‖y - x‖ < ⟪w, y - x⟫_ℝ := fun k ↦ hnot ((1 : ℝ) / ((k : ℝ) + 1)) (inv_nat_pos k)
  choose y hyS hynorm hyinner using hex
  have hy_ne : ∀ k, y k ≠ x := fun k heq ↦ by
    have h1 := hyinner k; rw [heq, sub_self, norm_zero, inner_zero_right, mul_zero] at h1
    exact lt_irrefl 0 h1
  let t : ℕ → ℝ := fun k ↦ ‖y k - x‖
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.2 (sub_ne_zero.2 (hy_ne k))
  let d : ℕ → H := fun k ↦ (t k)⁻¹ • (y k - x)
  have hd_sphere : ∀ k, d k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2
      (ht_pos k).le), inv_mul_cancel₀ (ht_pos k).ne']
  obtain ⟨v, _, φ, hφ, hv_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hd_sphere
  have ht_lim : Tendsto (t ∘ φ) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ ↦ (ht_pos _).le) (fun k ↦ (hynorm (φ k)).le)
      (tendsto_inv_nat.comp hφ.tendsto_atTop)
  have hv_mem : v ∈ posTangentConeAt S x :=
    mem_posTangentConeAt_iff_exists_seq_pos.2 ⟨t ∘ φ, d ∘ φ, fun k ↦ ht_pos (φ k), ht_lim,
      hv_lim, fun k ↦ by
        simp only [Function.comp_apply, d, smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne',
          one_smul, add_sub_cancel]
        exact hyS (φ k)⟩
  have hge : ε ≤ ⟪w, v⟫_ℝ := by
    refine ge_of_tendsto ((innerSL ℝ w).continuous.tendsto v |>.comp hv_lim)
      (.of_forall fun k ↦ ?_)
    have h1 := hyinner (φ k)
    change ε * t (φ k) < ⟪w, y (φ k) - x⟫_ℝ at h1
    change ε ≤ ⟪w, d (φ k)⟫_ℝ
    dsimp only [d]
    rw [real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ (ht_pos (φ k))]
    linarith
  linarith [hw v hv_mem]

private lemma tendsto_slope_of_hasFDerivAt {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {Φ : E₁ → E₂} {DΦ : E₁ →L[ℝ] E₂} {x v : E₁} (hΦ : HasFDerivAt Φ DΦ x)
    {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)))
    {vk : ℕ → E₁} (hvk : Tendsto vk atTop (𝓝 v)) :
    Tendsto (fun k ↦ (t k)⁻¹ • (Φ (x + t k • vk k) - Φ x)) atTop (𝓝 (DΦ v)) := by
  have h1 : Tendsto (fun k ↦ DΦ (vk k - v)) atTop (𝓝 0) := by
    have h0 := (DΦ.continuous.tendsto (v - v)).comp (hvk.sub_const v)
    simpa only [sub_self, map_zero, Function.comp_def] using h0
  have h2 : Tendsto (fun k ↦ (t k)⁻¹ • (Φ (x + t k • vk k) - Φ x - DΦ (t k • vk k)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∃ C : ℝ, 0 < C ∧ ∀ k, ‖vk k‖ ≤ C := by
      obtain ⟨R, hR⟩ := (hvk.cauchySeq.isBounded_range).exists_pos_norm_le
      exact ⟨R, hR.1, fun k ↦ hR.2 (vk k) ⟨k, rfl⟩⟩
    rcases hbd with ⟨C, hC, hvk_le⟩
    have h_littleO := hΦ.isLittleO
    rw [Asymptotics.isLittleO_iff] at h_littleO
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (h_littleO (div_pos (half_pos hε) hC))
    have hhk_lim : Tendsto (fun k ↦ t k • vk k) atTop (𝓝 (0 : E₁)) := by
      simpa using ht_lim.smul hvk
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hhk_lim.eventually (Metric.ball_mem_nhds 0 hδ))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hmem : x + t k • vk k ∈ Metric.ball x δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hN k hk
    have herr : ‖Φ (x + t k • vk k) - Φ x - DΦ (t k • vk k)‖ ≤
        (ε / 2 / C) * ‖t k • vk k‖ := by
      simpa [add_sub_cancel_left] using hball hmem
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le)]
    calc (t k)⁻¹ * ‖Φ (x + t k • vk k) - Φ x - DΦ (t k • vk k)‖
        ≤ (t k)⁻¹ * ((ε / 2 / C) * ‖t k • vk k‖) :=
          mul_le_mul_of_nonneg_left herr (inv_nonneg.2 (ht_pos k).le)
      _ = (ε / 2 / C) * ‖vk k‖ := by
          rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le]
          field_simp [(ht_pos k).ne']
      _ ≤ (ε / 2 / C) * C := mul_le_mul_of_nonneg_left (hvk_le k) (by positivity)
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) hC.ne'
      _ < ε := half_lt_self hε
  have hdiff : Tendsto (fun k ↦ DΦ (vk k - v) +
      (t k)⁻¹ • (Φ (x + t k • vk k) - Φ x - DΦ (t k • vk k))) atTop (𝓝 0) := by
    simpa using h1.add h2
  have heq : (fun k ↦ (t k)⁻¹ • (Φ (x + t k • vk k) - Φ x)) =
      fun k ↦ DΦ v + (DΦ (vk k - v) +
        (t k)⁻¹ • (Φ (x + t k • vk k) - Φ x - DΦ (t k • vk k))) := by
    funext k
    simp only [map_sub, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]
    abel
  rw [heq]
  simpa using tendsto_const_nhds.add hdiff

/-! ### Part 1: Euclidean Product Subspaces, Symplectic Swap, and Adjoint Subspaces -/

section SubspacePlanes

/-- Compact metric space of `n`-dimensional linear subspaces of `ℝ^(n + m)` equipped with the
Kato projection-gap metric. -/
abbrev SubspacePlane (n m : ℕ) : Type :=
  TauCeti.finiteGrassmannian.WithGap ℝ n (n + m)

/-- Canonical linear isometry equivalence between `EuclideanSpace ℝ (Fin (n + m))` and the
`L²` product `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`. -/
def euclideanProdEquiv (n m : ℕ) :
    EuclideanSpace ℝ (Fin (n + m)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 _)

/-- Definitional formula for `euclideanProdEquiv`. -/
theorem euclideanProdEquiv_def (n m : ℕ) :
    euclideanProdEquiv n m =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
        (PiLp.sumPiLpEquivProdLpPiLp 2 _) := rfl

@[simp, grind =]
theorem euclideanProdEquiv_apply_fst {n m : ℕ} (x : EuclideanSpace ℝ (Fin (n + m))) (i : Fin n) :
    (euclideanProdEquiv n m x).fst i = x (Fin.castAdd m i) := rfl

@[simp, grind =]
theorem euclideanProdEquiv_apply_snd {n m : ℕ} (x : EuclideanSpace ℝ (Fin (n + m))) (j : Fin m) :
    (euclideanProdEquiv n m x).snd j = x (Fin.natAdd n j) := rfl

theorem euclideanProdEquiv_symm_mk_eq {n m : ℕ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    euclideanProdEquiv n m ((euclideanProdEquiv n m).symm p) = p :=
  (euclideanProdEquiv n m).apply_symm_apply p

@[simp, grind =]
theorem euclideanProdEquiv_symm_apply_castAdd {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (euclideanProdEquiv n m).symm (WithLp.toLp 2 (u, v)) (Fin.castAdd m i) = u i := by
  rw [← euclideanProdEquiv_apply_fst, euclideanProdEquiv_symm_mk_eq]
  rfl

@[simp, grind =]
theorem euclideanProdEquiv_symm_apply_natAdd {n m : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (euclideanProdEquiv n m).symm (WithLp.toLp 2 (u, v)) (Fin.natAdd n j) = v j := by
  rw [← euclideanProdEquiv_apply_snd, euclideanProdEquiv_symm_mk_eq]
  rfl

/-- Submodule of `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))` corresponding
to `L : SubspacePlane n m`. -/
def toEuclideanL2 {n m : ℕ} (L : SubspacePlane n m) :
    Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
  (TauCeti.finiteGrassmannian.ofWithGap L).toEuclidean.map (euclideanProdEquiv n m).toLinearMap

/-- Definitional formula for `toEuclideanL2`. -/
theorem toEuclideanL2_def {n m : ℕ} (L : SubspacePlane n m) :
    toEuclideanL2 L =
      (TauCeti.finiteGrassmannian.ofWithGap L).toEuclidean.map
        (euclideanProdEquiv n m).toLinearMap := rfl

@[simp, grind =]
theorem mem_toEuclideanL2_iff {n m : ℕ} (L : SubspacePlane n m)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    p ∈ toEuclideanL2 L ↔
      (euclideanProdEquiv n m).symm p ∈ (TauCeti.finiteGrassmannian.ofWithGap L).toEuclidean := by
  rw [toEuclideanL2_def, Submodule.mem_map]
  exact ⟨fun ⟨x, hx, hxp⟩ ↦ by subst hxp; simpa using hx,
    fun hx ↦ ⟨(euclideanProdEquiv n m).symm p, hx, (euclideanProdEquiv n m).apply_symm_apply p⟩⟩

/-- `toEuclideanL2 L` has dimension `n`. -/
theorem finrank_toEuclideanL2 {n m : ℕ} (L : SubspacePlane n m) :
    Module.finrank ℝ (toEuclideanL2 L) = n := by
  rw [toEuclideanL2_def, (euclideanProdEquiv n m).toLinearEquiv.finrank_map_eq,
    TauCeti.finiteGrassmannian.finrank_toEuclidean]

/-- `toEuclideanL2` is injective on `SubspacePlane n m`. -/
theorem toEuclideanL2_injective {n m : ℕ} :
    Function.Injective (toEuclideanL2 (n := n) (m := m)) := by
  intro L₁ L₂ h
  apply TauCeti.finiteGrassmannian.ofWithGap.injective
  apply TauCeti.finiteGrassmannian.toEuclidean_injective
  exact Submodule.map_injective_of_injective (euclideanProdEquiv n m).injective h

/-- Distance from a point `z` in the `L²` product space to `toEuclideanL2 L` equals the norm of
its orthogonal projection onto `(toEuclideanL2 L)ᗮ`. -/
theorem infDist_toEuclideanL2_eq_norm_orthogonal_starProjection {n m : ℕ}
    (L : SubspacePlane n m)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    Metric.infDist z (toEuclideanL2 L : Set _) = ‖(toEuclideanL2 L)ᗮ.starProjection z‖ := by
  rw [(toEuclideanL2 L)ᗮ.norm_starProjection_eq_infDist z, Submodule.orthogonal_orthogonal]

/-- Submodule of `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)` corresponding to
`L : SubspacePlane n m`. -/
def toProductSubspace {n m : ℕ} (L : SubspacePlane n m) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (TauCeti.finiteGrassmannian.ofWithGap L).toEuclidean.map
    ((WithLp.linearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))).toLinearMap ∘ₗ
      (euclideanProdEquiv n m).toLinearMap)

/-- Definitional formula for `toProductSubspace`. -/
theorem toProductSubspace_def {n m : ℕ} (L : SubspacePlane n m) :
    toProductSubspace L =
      (TauCeti.finiteGrassmannian.ofWithGap L).toEuclidean.map
        ((WithLp.linearEquiv 2 ℝ
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))).toLinearMap ∘ₗ
          (euclideanProdEquiv n m).toLinearMap) := rfl

@[simp, grind =]
theorem mem_toProductSubspace_iff {n m : ℕ} (L : SubspacePlane n m)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    p ∈ toProductSubspace L ↔ WithLp.toLp 2 p ∈ toEuclideanL2 L := by
  rw [toProductSubspace_def, Submodule.mem_map, mem_toEuclideanL2_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro hx; exact ⟨(euclideanProdEquiv n m).symm (WithLp.toLp 2 p), hx, by simp⟩

/-- `toProductSubspace L` has dimension `n`. -/
theorem finrank_toProductSubspace {n m : ℕ} (L : SubspacePlane n m) :
    Module.finrank ℝ (toProductSubspace L) = n := by
  rw [toProductSubspace_def, Submodule.map_comp, ← toEuclideanL2_def,
    (WithLp.linearEquiv 2 ℝ _).finrank_map_eq, finrank_toEuclideanL2]

/-- `toProductSubspace` is injective on `SubspacePlane n m`. -/
theorem toProductSubspace_injective {n m : ℕ} :
    Function.Injective (toProductSubspace (n := n) (m := m)) := by
  intro L₁ L₂ h
  apply toEuclideanL2_injective
  ext p
  rw [← mem_toProductSubspace_iff, ← mem_toProductSubspace_iff, h]

/-- `SetLike` instance viewing `L : TauCeti.finiteGrassmannian.WithGap ℝ n (n + m)` as an
`n`-dimensional linear subspace of `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`. -/
scoped instance instSetLikeWithGapProd (n m : ℕ) :
    SetLike (TauCeti.finiteGrassmannian.WithGap ℝ n (n + m))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) where
  coe L := (toProductSubspace L : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
  coe_injective _ _ h := toProductSubspace_injective (SetLike.coe_injective h)

@[simp, grind =]
theorem mem_subspacePlane_iff {n m : ℕ} (L : SubspacePlane n m)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    p ∈ L ↔ p ∈ toProductSubspace L := Iff.rfl

/-- `(0, 0)` belongs to every `L : SubspacePlane n m`. -/
theorem zero_mem_subspacePlane {n m : ℕ} (L : SubspacePlane n m) :
    ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin m))) ∈ L :=
  (toProductSubspace L).zero_mem

/-- Every `L : SubspacePlane n m` is closed under addition. -/
theorem add_mem_subspacePlane {n m : ℕ} (L : SubspacePlane n m)
    {p q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} (hp : p ∈ L) (hq : q ∈ L) :
    p + q ∈ L :=
  (toProductSubspace L).add_mem hp hq

/-- Every `L : SubspacePlane n m` is closed under scalar multiplication. -/
theorem smul_mem_subspacePlane {n m : ℕ} (L : SubspacePlane n m) (c : ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} (hp : p ∈ L) :
    c • p ∈ L :=
  (toProductSubspace L).smul_mem c hp

/-- Linear equivalence between `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)` and
coordinate vectors `Fin (n + m) → ℝ`. -/
def prodToCoordLinearEquiv (n m : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] (Fin (n + m) → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))).symm.trans
    ((euclideanProdEquiv n m).symm.toLinearEquiv.trans
      (WithLp.linearEquiv 2 ℝ (Fin (n + m) → ℝ)))

/-- Construct `L : SubspacePlane n m` from an `n`-dimensional submodule of
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)`. -/
def ofProductSubspace {n m : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hW : Module.finrank ℝ W = n) : SubspacePlane n m :=
  TauCeti.finiteGrassmannian.toWithGap
    ⟨W.map (prodToCoordLinearEquiv n m).toLinearMap,
      ((prodToCoordLinearEquiv n m).finrank_map_eq W).trans hW⟩

/-- Definitional formula for `ofProductSubspace`. -/
theorem ofProductSubspace_def {n m : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hW : Module.finrank ℝ W = n) :
    ofProductSubspace W hW = TauCeti.finiteGrassmannian.toWithGap
      ⟨W.map (prodToCoordLinearEquiv n m).toLinearMap,
        ((prodToCoordLinearEquiv n m).finrank_map_eq W).trans hW⟩ := rfl

@[simp, grind =]
theorem toProductSubspace_ofProductSubspace {n m : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hW : Module.finrank ℝ W = n) :
    toProductSubspace (ofProductSubspace W hW) = W := by
  ext p
  rw [mem_toProductSubspace_iff, mem_toEuclideanL2_iff, ofProductSubspace_def,
    TauCeti.finiteGrassmannian.ofWithGap_toWithGap, TauCeti.finiteGrassmannian.mem_toEuclidean,
    Submodule.mem_map]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have hqp' : q = p := (prodToCoordLinearEquiv n m).injective hqp
    subst hqp'
    exact hq
  · intro hp
    exact ⟨p, hp, rfl⟩

@[simp, grind =]
theorem ofProductSubspace_toProductSubspace {n m : ℕ} (L : SubspacePlane n m) :
    ofProductSubspace (toProductSubspace L) (finrank_toProductSubspace L) = L :=
  toProductSubspace_injective (toProductSubspace_ofProductSubspace _ _)

@[grind =]
theorem mem_ofProductSubspace_iff {n m : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hW : Module.finrank ℝ W = n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    p ∈ ofProductSubspace W hW ↔ p ∈ W := by
  rw [mem_subspacePlane_iff, toProductSubspace_ofProductSubspace]

/-- Symplectic swap linear isometry equivalence
`EuclideanSpace ℝ (Fin (n + m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + n))` sending
`(u*, v*) ↦ (-v*, u*)`. -/
def symplecticSwapEquiv (n m : ℕ) :
    EuclideanSpace ℝ (Fin (n + m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
  (euclideanProdEquiv n m).trans
    (((LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m)))).trans
      (LinearIsometryEquiv.withLpProdComm 2 ℝ _ _)).trans
      (euclideanProdEquiv m n).symm)

/-- Definitional formula for `symplecticSwapEquiv`. -/
theorem symplecticSwapEquiv_def (n m : ℕ) :
    symplecticSwapEquiv n m =
      (euclideanProdEquiv n m).trans
        (((LinearIsometryEquiv.withLpProdCongr 2
          (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
          (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m)))).trans
          (LinearIsometryEquiv.withLpProdComm 2 ℝ _ _)).trans
          (euclideanProdEquiv m n).symm) := rfl

@[simp, grind =]
theorem symplecticSwapEquiv_apply_toLp {n m : ℕ}
    (uStar : EuclideanSpace ℝ (Fin n)) (vStar : EuclideanSpace ℝ (Fin m)) :
    symplecticSwapEquiv n m ((euclideanProdEquiv n m).symm (WithLp.toLp 2 (uStar, vStar))) =
      (euclideanProdEquiv m n).symm (WithLp.toLp 2 (-vStar, uStar)) := by
  simp [symplecticSwapEquiv_def]

@[simp, grind =]
theorem symplecticSwapEquiv_symm_apply_toLp {n m : ℕ}
    (vStar : EuclideanSpace ℝ (Fin m)) (uStar : EuclideanSpace ℝ (Fin n)) :
    (symplecticSwapEquiv n m).symm ((euclideanProdEquiv m n).symm (WithLp.toLp 2 (vStar, uStar))) =
      (euclideanProdEquiv n m).symm (WithLp.toLp 2 (uStar, -vStar)) := by
  rw [LinearIsometryEquiv.symm_apply_eq, symplecticSwapEquiv_apply_toLp, neg_neg]

/-- Adjoint subspace `L* : SubspacePlane m n` of `L : SubspacePlane n m`, obtained by applying
`symplecticSwapEquiv n m` to the orthogonal complement `Lᗮ`. -/
def adjointSubspace {n m : ℕ} (L : SubspacePlane n m) : SubspacePlane m n :=
  TauCeti.finiteGrassmannian.toWithGap
    (TauCeti.finiteGrassmannian.mapLinearIsometryEquiv (symplecticSwapEquiv n m)
      (TauCeti.finiteGrassmannian.rankCongr (Nat.add_sub_cancel_left n m)
        (TauCeti.finiteGrassmannian.ofWithGap L).orthogonal))

/-- Definitional formula for `adjointSubspace`. -/
theorem adjointSubspace_def {n m : ℕ} (L : SubspacePlane n m) :
    adjointSubspace L =
      TauCeti.finiteGrassmannian.toWithGap
        (TauCeti.finiteGrassmannian.mapLinearIsometryEquiv (symplecticSwapEquiv n m)
          (TauCeti.finiteGrassmannian.rankCongr (Nat.add_sub_cancel_left n m)
            (TauCeti.finiteGrassmannian.ofWithGap L).orthogonal)) := rfl

/-- Membership characterization of `adjointSubspace L` in terms of the orthogonal complement of
`toEuclideanL2 L`: `(-v*, u*) ∈ adjointSubspace L ↔ WithLp.toLp 2 (u*, v*) ∈ (toEuclideanL2 L)ᗮ`. -/
theorem mem_adjointSubspace_iff {n m : ℕ} (L : SubspacePlane n m)
    (vStar : EuclideanSpace ℝ (Fin m)) (uStar : EuclideanSpace ℝ (Fin n)) :
    (-vStar, uStar) ∈ adjointSubspace L ↔
      WithLp.toLp 2 (uStar, vStar) ∈ (toEuclideanL2 L)ᗮ := by
  rw [mem_subspacePlane_iff, mem_toProductSubspace_iff, mem_toEuclideanL2_iff,
    adjointSubspace_def, TauCeti.finiteGrassmannian.ofWithGap_toWithGap,
    TauCeti.finiteGrassmannian.mapLinearIsometryEquiv_apply,
    TauCeti.finiteGrassmannian.toEuclidean_mapLinearIsometry, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hx_eq⟩
    rw [TauCeti.finiteGrassmannian.toEuclidean_rankCongr,
      TauCeti.finiteGrassmannian.toEuclidean_orthogonal, Submodule.mem_orthogonal] at hx
    have hx' : x = (euclideanProdEquiv n m).symm (WithLp.toLp 2 (uStar, vStar)) := by
      have h1 := congrArg (symplecticSwapEquiv n m).symm hx_eq
      simpa using h1
    subst hx'
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [mem_toEuclideanL2_iff] at hz
    rw [← (euclideanProdEquiv n m).symm.inner_map_map]
    exact hx _ hz
  · intro hz
    rw [Submodule.mem_orthogonal] at hz
    refine ⟨(euclideanProdEquiv n m).symm (WithLp.toLp 2 (uStar, vStar)), ?_,
      symplecticSwapEquiv_apply_toLp uStar vStar⟩
    rw [TauCeti.finiteGrassmannian.toEuclidean_rankCongr,
      TauCeti.finiteGrassmannian.toEuclidean_orthogonal, Submodule.mem_orthogonal]
    intro x hx
    have hx' : euclideanProdEquiv n m x ∈ toEuclideanL2 L := by
      rw [mem_toEuclideanL2_iff]; simpa using hx
    have h1 := hz _ hx'
    rw [← (euclideanProdEquiv n m).inner_map_map]
    simpa using h1

/-- Membership characterization of `adjointSubspace L` without leading negation on `vStar`:
`(v*, u*) ∈ adjointSubspace L ↔ WithLp.toLp 2 (u*, -v*) ∈ (toEuclideanL2 L)ᗮ`. -/
theorem mem_adjointSubspace_iff' {n m : ℕ} (L : SubspacePlane n m)
    (vStar : EuclideanSpace ℝ (Fin m)) (uStar : EuclideanSpace ℝ (Fin n)) :
    (vStar, uStar) ∈ adjointSubspace L ↔
      WithLp.toLp 2 (uStar, -vStar) ∈ (toEuclideanL2 L)ᗮ := by
  simpa using mem_adjointSubspace_iff L (-vStar) uStar

/-- Inner-product characterization of `adjointSubspace L`:
`(-v*, u*) ∈ adjointSubspace L` iff `⟪u*, u⟫_ℝ + ⟪v*, v⟫_ℝ = 0` for all `(u, v) ∈ L`. -/
theorem mem_adjointSubspace_iff_forall_inner {n m : ℕ} (L : SubspacePlane n m)
    (vStar : EuclideanSpace ℝ (Fin m)) (uStar : EuclideanSpace ℝ (Fin n)) :
    (-vStar, uStar) ∈ adjointSubspace L ↔
      ∀ u v, (u, v) ∈ L → ⟪uStar, u⟫_ℝ + ⟪vStar, v⟫_ℝ = 0 := by
  rw [mem_adjointSubspace_iff, Submodule.mem_orthogonal]
  constructor
  · intro h u v huv
    have h1 := h (WithLp.toLp 2 (u, v)) ((mem_toProductSubspace_iff L (u, v)).1 huv)
    simpa [WithLp.prod_inner_apply, real_inner_comm] using h1
  · intro h z hz
    have hz' : (z.fst, z.snd) ∈ L := (mem_toProductSubspace_iff L (z.fst, z.snd)).2 hz
    simpa [WithLp.prod_inner_apply, real_inner_comm] using h z.fst z.snd hz'

/-- Symplectic inner-product characterization of `adjointSubspace L`:
`(v*, u*) ∈ adjointSubspace L` iff `⟪u*, u⟫_ℝ - ⟪v*, v⟫_ℝ = 0` for all `(u, v) ∈ L`. -/
theorem mem_adjointSubspace_iff_sub_inner {n m : ℕ} (L : SubspacePlane n m)
    (vStar : EuclideanSpace ℝ (Fin m)) (uStar : EuclideanSpace ℝ (Fin n)) :
    (vStar, uStar) ∈ adjointSubspace L ↔
      ∀ u v, (u, v) ∈ L → ⟪uStar, u⟫_ℝ - ⟪vStar, v⟫_ℝ = 0 := by
  simpa [sub_eq_add_neg] using mem_adjointSubspace_iff_forall_inner L (-vStar) uStar

/-- `adjointSubspace` is a metric isometry from `SubspacePlane n m` to `SubspacePlane m n`. -/
theorem isometry_adjointSubspace {n m : ℕ} :
    Isometry (adjointSubspace (n := n) (m := m)) := by
  refine Isometry.of_dist_eq fun L₁ L₂ ↦ ?_
  simp only [adjointSubspace_def, TauCeti.finiteGrassmannian.dist_withGap,
    TauCeti.finiteGrassmannian.ofWithGap_toWithGap,
    TauCeti.finiteGrassmannian.gapDist_mapLinearIsometryEquiv,
    TauCeti.finiteGrassmannian.gapDist_rankCongr,
    TauCeti.finiteGrassmannian.gapDist_orthogonal]

/-- `adjointSubspace` is an involution: `adjointSubspace (adjointSubspace L) = L`. -/
@[simp, grind =]
theorem adjointSubspace_adjointSubspace {n m : ℕ} (L : SubspacePlane n m) :
    adjointSubspace (adjointSubspace L) = L := by
  refine SetLike.ext fun ⟨u, v⟩ ↦ ?_
  rw [mem_subspacePlane_iff (adjointSubspace (adjointSubspace L)), mem_toProductSubspace_iff,
    mem_subspacePlane_iff L, mem_toProductSubspace_iff]
  have h1 : WithLp.toLp 2 (u, v) ∈ toEuclideanL2 (adjointSubspace (adjointSubspace L)) ↔
      WithLp.toLp 2 (v, -u) ∈ (toEuclideanL2 (adjointSubspace L))ᗮ := by
    rw [← mem_toProductSubspace_iff]
    exact mem_adjointSubspace_iff' (adjointSubspace L) u v
  rw [h1, Submodule.mem_orthogonal]
  conv_rhs => rw [← (toEuclideanL2 L).orthogonal_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro h z hz
    have hz' : (-z.snd, z.fst) ∈ adjointSubspace L :=
      (mem_adjointSubspace_iff L z.snd z.fst).2 hz
    have hinner := h (WithLp.toLp 2 (-z.snd, z.fst))
      ((mem_toProductSubspace_iff (adjointSubspace L) (-z.snd, z.fst)).1 hz')
    rw [WithLp.prod_inner_apply] at hinner ⊢
    change ⟪-z.snd, v⟫_ℝ + ⟪z.fst, -u⟫_ℝ = 0 at hinner
    change ⟪z.fst, u⟫_ℝ + ⟪z.snd, v⟫_ℝ = 0
    rw [inner_neg_left, inner_neg_right] at hinner
    linarith
  · intro h z hz
    have hz' : (-(-z.fst), z.snd) ∈ adjointSubspace L := by
      simpa using (mem_toProductSubspace_iff (adjointSubspace L) (z.fst, z.snd)).2 hz
    have hz'' := (mem_adjointSubspace_iff L (-z.fst) z.snd).1 hz'
    have hinner := h _ hz''
    rw [WithLp.prod_inner_apply] at hinner ⊢
    change ⟪z.snd, u⟫_ℝ + ⟪-z.fst, v⟫_ℝ = 0 at hinner
    change ⟪z.fst, v⟫_ℝ + ⟪z.snd, -u⟫_ℝ = 0
    rw [inner_neg_left] at hinner
    rw [inner_neg_right]
    linarith

/-- The `n`-dimensional range subspace `{(A u, B u) | u}` in `SubspacePlane n m` associated to an
injective pair of continuous linear maps `A : E n →L[ℝ] E n` and `B : E n →L[ℝ] E m`. -/
def rangePairSubspace {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hinj : Function.Injective (fun u ↦ (A u, B u))) : SubspacePlane n m :=
  ofProductSubspace (LinearMap.range (A.toLinearMap.prod B.toLinearMap)) <| by
    have hinjL : Function.Injective (A.toLinearMap.prod B.toLinearMap) := hinj
    rw [LinearMap.range_eq_map, (Submodule.equivMapOfInjective _ hinjL ⊤).finrank_eq.symm]
    simp

/-- Definitional formula for `rangePairSubspace`. -/
theorem rangePairSubspace_def {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hinj : Function.Injective (fun u ↦ (A u, B u))) :
    rangePairSubspace A B hinj =
      ofProductSubspace (LinearMap.range (A.toLinearMap.prod B.toLinearMap)) (by
        have hinjL : Function.Injective (A.toLinearMap.prod B.toLinearMap) := hinj
        rw [LinearMap.range_eq_map, (Submodule.equivMapOfInjective _ hinjL ⊤).finrank_eq.symm]
        simp) := rfl

@[grind =]
theorem mem_rangePairSubspace_iff {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hinj : Function.Injective (fun u ↦ (A u, B u)))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    p ∈ rangePairSubspace A B hinj ↔ ∃ u, (A u, B u) = p := by
  rw [rangePairSubspace, mem_ofProductSubspace_iff, LinearMap.mem_range]; rfl

/-- The `n`-dimensional graph subspace `{(u, A u) | u}` in `SubspacePlane n m` of a continuous
linear map `A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)`. -/
def rangeGraphSubspace {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) : SubspacePlane n m :=
  rangePairSubspace (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) A
    (fun _ _ h ↦ (Prod.ext_iff.1 h).1)

/-- Definitional formula for `rangeGraphSubspace`. -/
theorem rangeGraphSubspace_def {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    rangeGraphSubspace A =
      rangePairSubspace (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) A
        (fun _ _ h ↦ (Prod.ext_iff.1 h).1) := rfl

@[grind =]
theorem mem_rangeGraphSubspace_iff {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    p ∈ rangeGraphSubspace A ↔ A p.1 = p.2 :=
  (mem_rangePairSubspace_iff (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) A
    (fun _ _ h ↦ (Prod.ext_iff.1 h).1) p).trans
    ⟨fun ⟨u, hu⟩ ↦ by cases hu; rfl, fun h ↦ ⟨p.1, Prod.ext rfl h⟩⟩

/-- Continuity of `rangeGraphSubspace` with respect to the operator norm and Kato gap metric. -/
@[fun_prop]
theorem continuous_rangeGraphSubspace {n m : ℕ} :
    Continuous (rangeGraphSubspace (n := n) (m := m)) := by
  let M : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) → Matrix (Fin n) (Fin m) ℝ :=
    fun A ↦ Matrix.of fun i j ↦ (A (EuclideanSpace.single i (1 : ℝ))) j
  have hM_cont : Continuous M := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace.single i (1 : ℝ))).continuous)
  have heq : rangeGraphSubspace (n := n) (m := m) =
      fun A ↦ TauCeti.finiteGrassmannian.toWithGap (TauCeti.finiteGrassmannian.graph (M A)) := by
    funext A
    refine SetLike.ext fun ⟨u, v⟩ ↦ ?_
    rw [mem_rangeGraphSubspace_iff, mem_subspacePlane_iff, mem_toProductSubspace_iff,
      mem_toEuclideanL2_iff, TauCeti.finiteGrassmannian.ofWithGap_toWithGap,
      TauCeti.finiteGrassmannian.mem_toEuclidean, TauCeti.finiteGrassmannian.mem_graph_iff]
    have hu : u = ∑ i : Fin n, u i • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      simp [EuclideanSpace.single, Pi.single_apply]
    constructor
    · intro huv
      dsimp only at huv
      subst huv
      ext j
      conv_lhs => rw [hu, map_sum]
      simp [M, Matrix.vecMul, dotProduct]
    · intro hv
      ext j
      have hj := congrFun hv j
      dsimp only
      conv_lhs => rw [hu, map_sum]
      simpa [M, Matrix.vecMul, dotProduct] using hj.symm
  rw [heq]
  simp_rw [← TauCeti.finiteGrassmannian.withGapHomeomorph_symm_apply]
  exact TauCeti.finiteGrassmannian.withGapHomeomorph.symm.continuous.comp
    (TauCeti.finiteGrassmannian.continuous_graph.comp hM_cont)

/-- The adjoint subspace of `rangeGraphSubspace A` is `rangeGraphSubspace (adjoint A)`. -/
@[simp]
theorem adjointSubspace_rangeGraphSubspace {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    adjointSubspace (rangeGraphSubspace A) =
      rangeGraphSubspace (ContinuousLinearMap.adjoint A) := by
  rw [SetLike.ext_iff]
  rintro ⟨vStar, uStar⟩
  rw [mem_adjointSubspace_iff_sub_inner]
  constructor
  · intro h
    rw [mem_rangeGraphSubspace_iff]
    dsimp only
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (sub_eq_zero.1 (h u (A u) ((mem_rangeGraphSubspace_iff A (u, A u)).2 rfl))).symm
  · intro h u v huv
    rw [mem_rangeGraphSubspace_iff] at h huv
    dsimp only at h huv
    rw [← h, ← huv, ContinuousLinearMap.adjoint_inner_left, sub_self]

end SubspacePlanes

/-! ### Part 2: Graphical Smoothness Locus, SC Derivatives, and SCD Property -/

section SCDerivatives

/-- Graph of `F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))` embedded in the
`L²` product inner product space `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`.
-/
def graphProd {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
  WithLp.toLp 2 '' SetValuedMap.graph F

/-- Definitional formula for `graphProd`. -/
theorem graphProd_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    graphProd F = WithLp.toLp 2 '' SetValuedMap.graph F := rfl

@[simp, grind =]
theorem mem_graphProd_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    p ∈ graphProd F ↔ p.snd ∈ F p.fst := by
  rw [graphProd_def, mem_image]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ by subst hqp; exact hq,
    fun hp ↦ ⟨(p.fst, p.snd), hp, rfl⟩⟩

/-- Graphical smoothness locus of `F`: points `(x, y) ∈ graph F` where the Bouligand tangent cone
`posTangentConeAt (SetValuedMap.graph F) (x, y)` is an `n`-dimensional linear subspace. -/
def graphicallySmoothLocus {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {p | p ∈ SetValuedMap.graph F ∧
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      (W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) =
        posTangentConeAt (SetValuedMap.graph F) p ∧ Module.finrank ℝ W = n}

/-- Definitional formula for `graphicallySmoothLocus`. -/
theorem graphicallySmoothLocus_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    graphicallySmoothLocus F =
      {p | p ∈ SetValuedMap.graph F ∧
        ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
          (W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) =
            posTangentConeAt (SetValuedMap.graph F) p ∧ Module.finrank ℝ W = n} := rfl

@[simp, grind =]
theorem mem_graphicallySmoothLocus_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    p ∈ graphicallySmoothLocus F ↔
      p ∈ SetValuedMap.graph F ∧
        ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
          (W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) =
            posTangentConeAt (SetValuedMap.graph F) p ∧ Module.finrank ℝ W = n := Iff.rfl

/-- Every point in `graphicallySmoothLocus F` lies in `SetValuedMap.graph F`. -/
theorem graphicallySmoothLocus_subset_graph {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    graphicallySmoothLocus F ⊆ SetValuedMap.graph F := fun _ hp ↦ hp.1

/-- The `n`-dimensional tangent subspace `T_{gph F}(x, y) : SubspacePlane n m` at a graphically
smooth point `(x, y) ∈ graphicallySmoothLocus F` (defaulting to `rangeGraphSubspace 0` outside the
graphical smoothness locus). -/
def tangentSubspace {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : SubspacePlane n m := by
  classical
  exact if h : (x, y) ∈ graphicallySmoothLocus F then
    ofProductSubspace h.2.choose h.2.choose_spec.2
  else
    rangeGraphSubspace 0

/-- At `(x, y) ∈ graphicallySmoothLocus F`, `toProductSubspace (tangentSubspace F x y)` equals
`posTangentConeAt (SetValuedMap.graph F) (x, y)`. -/
theorem toProductSubspace_tangentSubspace {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (h : (x, y) ∈ graphicallySmoothLocus F) :
    (toProductSubspace (tangentSubspace F x y) :
        Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) =
      posTangentConeAt (SetValuedMap.graph F) (x, y) := by
  classical
  rw [tangentSubspace, dite_eq_left h, toProductSubspace_ofProductSubspace]
  exact h.2.choose_spec.1

/-- Membership in `tangentSubspace F x y` at a graphically smooth point `(x, y)`. -/
theorem mem_tangentSubspace_iff {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (h : (x, y) ∈ graphicallySmoothLocus F)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    p ∈ tangentSubspace F x y ↔ p ∈ posTangentConeAt (SetValuedMap.graph F) (x, y) := by
  rw [mem_subspacePlane_iff, ← SetLike.mem_coe, toProductSubspace_tangentSubspace h]

/-- Uniqueness identification for `tangentSubspace F x y` given any `n`-dimensional submodule
equal to `posTangentConeAt (SetValuedMap.graph F) (x, y)`. -/
theorem tangentSubspace_eq_ofProductSubspace {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (hxy : y ∈ F x)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hW_eq : (W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) =
      posTangentConeAt (SetValuedMap.graph F) (x, y))
    (hW_dim : Module.finrank ℝ W = n) :
    tangentSubspace F x y = ofProductSubspace W hW_dim := by
  have hmem : (x, y) ∈ graphicallySmoothLocus F := ⟨hxy, W, hW_eq, hW_dim⟩
  refine SetLike.ext fun p ↦ ?_
  rw [mem_tangentSubspace_iff hmem, mem_ofProductSubspace_iff, ← SetLike.mem_coe, hW_eq]

/-- Primal subspace-containing (SC) derivative `𝒮 F(x, y) ⊆ SubspacePlane n m` of `F` at
`(x, y)`, consisting of Kato gap-metric limits of `tangentSubspace F (x_k) (y_k)` along
sequences `(x_k, y_k) → (x, y)` in `graphicallySmoothLocus F`. -/
def primalSCDeriv {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Set (SubspacePlane n m) :=
  {L | ∃ p : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
    (∀ k, p k ∈ graphicallySmoothLocus F) ∧
    Tendsto p atTop (𝓝 (x, y)) ∧
    Tendsto (fun k ↦ tangentSubspace F (p k).1 (p k).2) atTop (𝓝 L)}

/-- Definitional formula for `primalSCDeriv`. -/
theorem primalSCDeriv_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    primalSCDeriv F x y =
      {L | ∃ p : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        (∀ k, p k ∈ graphicallySmoothLocus F) ∧
        Tendsto p atTop (𝓝 (x, y)) ∧
        Tendsto (fun k ↦ tangentSubspace F (p k).1 (p k).2) atTop (𝓝 L)} := rfl

@[simp, grind =]
theorem mem_primalSCDeriv_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (L : SubspacePlane n m) :
    L ∈ primalSCDeriv F x y ↔
      ∃ p : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        (∀ k, p k ∈ graphicallySmoothLocus F) ∧
        Tendsto p atTop (𝓝 (x, y)) ∧
        Tendsto (fun k ↦ tangentSubspace F (p k).1 (p k).2) atTop (𝓝 L) := Iff.rfl

/-- If `primalSCDeriv F x y` is nonempty, then `(x, y)` lies in `closure (SetValuedMap.graph F)`.
-/
theorem mem_closure_graph_of_mem_primalSCDeriv {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} {L : SubspacePlane n m}
    (hL : L ∈ primalSCDeriv F x y) :
    (x, y) ∈ closure (SetValuedMap.graph F) := by
  rcases hL with ⟨p, hp_smooth, hp_lim, _⟩
  exact mem_closure_of_tendsto hp_lim (.of_forall fun k ↦ (hp_smooth k).1)

/-- Adjoint subspace-containing (SC) derivative `𝒮* F(x, y) ⊆ SubspacePlane m n` of `F` at
`(x, y)`, defined as the image of `primalSCDeriv F x y` under `adjointSubspace`. -/
def adjointSCDeriv {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Set (SubspacePlane m n) :=
  adjointSubspace '' primalSCDeriv F x y

/-- Definitional formula for `adjointSCDeriv`. -/
theorem adjointSCDeriv_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    adjointSCDeriv F x y = adjointSubspace '' primalSCDeriv F x y := rfl

@[simp, grind =]
theorem mem_adjointSCDeriv_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (LStar : SubspacePlane m n) :
    LStar ∈ adjointSCDeriv F x y ↔ adjointSubspace LStar ∈ primalSCDeriv F x y := by
  rw [adjointSCDeriv_def, mem_image]
  exact ⟨fun ⟨L, hL, hEq⟩ ↦ by subst hEq; rwa [adjointSubspace_adjointSubspace],
    fun h ↦ ⟨adjointSubspace LStar, h, adjointSubspace_adjointSubspace LStar⟩⟩

/-- Existential membership characterization of `adjointSCDeriv`. -/
theorem mem_adjointSCDeriv_iff_exists {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (LStar : SubspacePlane m n) :
    LStar ∈ adjointSCDeriv F x y ↔ ∃ L ∈ primalSCDeriv F x y, adjointSubspace L = LStar :=
  Iff.rfl

/-- Graph closedness of `primalSCDeriv F` in `(E n × E m) × SubspacePlane n m`. -/
theorem isClosed_graph_primalSCDeriv {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    IsClosed (SetValuedMap.graph (Function.uncurry (primalSCDeriv F))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq lim hseq hlim
  have hxy : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 lim.1) :=
    (continuous_fst.tendsto lim).comp hlim
  have hL : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 lim.2) :=
    (continuous_snd.tendsto lim).comp hlim
  choose p hp_smooth hp_xy hp_L using fun k ↦
    (hseq k : (seq k).2 ∈ primalSCDeriv F (seq k).1.1 (seq k).1.2)
  choose j hj_xy hj_L using fun k : ℕ ↦ show ∃ j,
      dist (p k j) (seq k).1 < (1 : ℝ) / ((k : ℝ) + 1) ∧
      dist (tangentSubspace F (p k j).1 (p k j).2) (seq k).2 < (1 : ℝ) / ((k : ℝ) + 1) from
    (((hp_xy k).eventually (Metric.ball_mem_nhds (seq k).1 (inv_nat_pos k))).and
      ((hp_L k).eventually (Metric.ball_mem_nhds (seq k).2 (inv_nat_pos k)))).exists
  refine ⟨fun k ↦ p k (j k), fun k ↦ hp_smooth k (j k),
    tendsto_of_dist_lt_one_div hj_xy hxy, tendsto_of_dist_lt_one_div hj_L hL⟩

/-- Graph closedness of `adjointSCDeriv F` in `(E n × E m) × SubspacePlane m n`. -/
theorem isClosed_graph_adjointSCDeriv {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    IsClosed (SetValuedMap.graph (Function.uncurry (adjointSCDeriv F))) := by
  have hpre : SetValuedMap.graph (Function.uncurry (adjointSCDeriv F)) =
      (Prod.map id adjointSubspace) ⁻¹'
        SetValuedMap.graph (Function.uncurry (primalSCDeriv F)) := by
    ext ⟨⟨x, y⟩, LStar⟩
    simp [SetValuedMap.mem_graph_iff]
  rw [hpre]
  exact (isClosed_graph_primalSCDeriv F).preimage
    (continuous_id.prodMap isometry_adjointSubspace.continuous)

/-- Every element `(v*, u*)` of an adjoint SC derivative subspace `L* ∈ 𝒮* F(x, y)` satisfies
`u* ∈ innerLimitingCoderivative F x y v*`. -/
theorem adjointSCDeriv_subset_innerLimitingCoderivative {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    {LStar : SubspacePlane m n} (hLStar : LStar ∈ adjointSCDeriv F x y)
    (vStar : EuclideanSpace ℝ (Fin m)) (uStar : EuclideanSpace ℝ (Fin n))
    (hmem : (vStar, uStar) ∈ LStar) :
    uStar ∈ innerLimitingCoderivative F x y vStar := by
  set L := adjointSubspace LStar
  have hL : L ∈ primalSCDeriv F x y := (mem_adjointSCDeriv_iff F x y LStar).1 hLStar
  have hw_orth : WithLp.toLp 2 (uStar, -vStar) ∈ (toEuclideanL2 L)ᗮ :=
    (mem_adjointSubspace_iff' L vStar uStar).1 (by simpa [L] using hmem)
  rcases hL with ⟨p, hp_smooth, hp_lim, hL_lim⟩
  let w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 (uStar, -vStar)
  let Lk : ℕ → SubspacePlane n m := fun k ↦ tangentSubspace F (p k).1 (p k).2
  let wk : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    fun k ↦ (toEuclideanL2 (Lk k))ᗮ.starProjection w
  have hwk_lim : Tendsto wk atTop (𝓝 w) := by
    have hof_lim : Tendsto (fun k ↦ TauCeti.finiteGrassmannian.ofWithGap (Lk k)) atTop
        (𝓝 (TauCeti.finiteGrassmannian.ofWithGap L)) := by
      rw [← TauCeti.finiteGrassmannian.withGapHomeomorph_apply L]
      exact ((TauCeti.finiteGrassmannian.withGapHomeomorph.continuous.tendsto L).comp
        hL_lim).congr fun k ↦ TauCeti.finiteGrassmannian.withGapHomeomorph_apply (Lk k)
    have hproj_lim : Tendsto
        (fun k ↦ TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap (Lk k)))
        atTop
        (𝓝 (TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap L))) :=
      (TauCeti.finiteGrassmannian.continuous_starProjectionMap.tendsto _).comp hof_lim
    let e := (euclideanProdEquiv n m).toContinuousLinearEquiv
    have hwk_eq (M : SubspacePlane n m) :
        (toEuclideanL2 M)ᗮ.starProjection w =
          w - e (TauCeti.finiteGrassmannian.starProjectionMap
            (TauCeti.finiteGrassmannian.ofWithGap M) (e.symm w)) := by
      rw [Submodule.starProjection_orthogonal_val]
      congr 1
      have hmap : toEuclideanL2 M =
          (TauCeti.finiteGrassmannian.ofWithGap M).toEuclidean.map
            (euclideanProdEquiv n m).toLinearMap := rfl
      rw [hmap, (TauCeti.finiteGrassmannian.ofWithGap M).toEuclidean.starProjection_map_apply
        (euclideanProdEquiv n m) w, TauCeti.finiteGrassmannian.starProjectionMap_def]
      rfl
    simp_rw [wk, hwk_eq]
    have hw_eq : w = w - e (TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap L) (e.symm w)) := by
      rw [← hwk_eq L, Submodule.starProjection_eq_self_iff.2 hw_orth]
    nth_rw 3 [hw_eq]
    exact tendsto_const_nhds.sub ((e.continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + m))) (e.symm w)).continuous.tendsto
        _).comp hproj_lim))
  have hreg : ∀ k, (wk k).fst ∈
      innerRegularCoderivative F (p k).1 (p k).2 (-(wk k).snd) := by
    intro k
    have hwk_orth : wk k ∈ (toEuclideanL2 (Lk k))ᗮ := Submodule.starProjection_apply_mem _ w
    let eLp := (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).symm
    have hgraph_eq : graphProd F = eLp '' SetValuedMap.graph F := rfl
    have hmem_prod : WithLp.toLp 2 (p k) ∈ graphProd F :=
      (mem_graphProd_iff F (WithLp.toLp 2 (p k))).2 (hp_smooth k).1
    have htan_eq : posTangentConeAt (graphProd F) (WithLp.toLp 2 (p k)) =
        (toEuclideanL2 (Lk k) : Set _) := by
      have hsub₁ : eLp '' posTangentConeAt (SetValuedMap.graph F) (p k) ⊆
          posTangentConeAt (graphProd F) (WithLp.toLp 2 (p k)) := by
        rw [hgraph_eq]
        exact image_posTangentConeAt_subset eLp.toContinuousLinearMap (SetValuedMap.graph F) (p k)
      have hsub₂ : posTangentConeAt (graphProd F) (WithLp.toLp 2 (p k)) ⊆
          eLp '' posTangentConeAt (SetValuedMap.graph F) (p k) := by
        have hpre := image_posTangentConeAt_subset eLp.symm.toContinuousLinearMap
          (graphProd F) (WithLp.toLp 2 (p k))
        rintro z hz
        refine ⟨eLp.symm z, ?_, eLp.apply_symm_apply z⟩
        have hz' : eLp.symm z ∈ eLp.symm '' posTangentConeAt (graphProd F) (WithLp.toLp 2 (p k)) :=
          mem_image_of_mem _ hz
        have himg := hpre hz'
        have hS : (eLp.symm '' graphProd F) = SetValuedMap.graph F := by
          ext ⟨a, b⟩; simp [eLp, graphProd]
        change eLp.symm z ∈ posTangentConeAt (eLp.symm '' graphProd F)
          (eLp.symm (WithLp.toLp 2 (p k))) at himg
        rw [hS] at himg
        exact himg
      rw [Subset.antisymm hsub₂ hsub₁]
      ext z
      rw [mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [SetLike.mem_coe, ← mem_toProductSubspace_iff, ← mem_subspacePlane_iff,
          mem_tangentSubspace_iff (hp_smooth k)]
        exact hq
      · intro hz
        refine ⟨(z.fst, z.snd), ?_, rfl⟩
        rw [← mem_tangentSubspace_iff (hp_smooth k), mem_subspacePlane_iff,
          mem_toProductSubspace_iff]
        exact hz
    have hfre_prod : wk k ∈ innerFrechetNormalCone (graphProd F) (WithLp.toLp 2 (p k)) := by
      refine mem_innerFrechetNormalCone_of_forall_inner_nonpos hmem_prod fun v hv ↦ ?_
      rw [htan_eq, SetLike.mem_coe] at hv
      rw [Submodule.mem_orthogonal] at hwk_orth
      rw [real_inner_comm]
      exact (hwk_orth v hv).le
    rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff]
    have hpre_fre : (innerSL ℝ (wk k)).comp eLp.toContinuousLinearMap ∈
        frechetNormalCone (SetValuedMap.graph F) (p k) := by
      rw [mem_innerFrechetNormalCone_iff] at hfre_prod
      have hS : graphProd F = eLp.symm ⁻¹' SetValuedMap.graph F := by
        ext z; rw [mem_preimage, mem_graphProd_iff]; rfl
      rw [hS, mem_frechetNormalCone_preimage_iff] at hfre_prod
      simpa [eLp] using hfre_prod
    convert hpre_fre using 1
    refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, WithLp.prod_inner_apply]
    simp [eLp, real_inner_comm, sub_eq_add_neg]
  have hfst : Tendsto (fun k ↦ (wk k).fst) atTop (𝓝 uStar) := by
    have h1 := ((WithLp.fstL 2 ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).continuous.tendsto w).comp hwk_lim
    exact h1
  have hsnd : Tendsto (fun k ↦ -(wk k).snd) atTop (𝓝 vStar) := by
    have h1 := (((WithLp.sndL 2 ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).continuous.tendsto w).comp
      hwk_lim).neg
    simpa [w] using h1
  exact mem_innerLimitingCoderivative_iff_exists_seq.2
    ⟨fun k ↦ (p k).1, fun k ↦ (wk k).fst, fun k ↦ (p k).2, fun k ↦ -(wk k).snd, hreg,
      (continuous_fst.tendsto (x, y)).comp hp_lim,
      (continuous_snd.tendsto (x, y)).comp hp_lim, hsnd, hfst⟩

/-- `F` has the SCD property at `(x, y)` if `(x, y) ∈ graph F` and `adjointSCDeriv F x y` is
nonempty. -/
def HasSCDPropertyAt {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  (x, y) ∈ SetValuedMap.graph F ∧ (adjointSCDeriv F x y).Nonempty

/-- Definitional formula for `HasSCDPropertyAt`. -/
theorem hasSCDPropertyAt_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasSCDPropertyAt F x y =
      ((x, y) ∈ SetValuedMap.graph F ∧ (adjointSCDeriv F x y).Nonempty) := rfl

@[simp, grind =]
theorem hasSCDPropertyAt_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasSCDPropertyAt F x y ↔
      (x, y) ∈ SetValuedMap.graph F ∧ (adjointSCDeriv F x y).Nonempty := Iff.rfl

/-- `F` has the SCD property around `(x, y)` if `(x, y) ∈ graph F` and `F` has the SCD property at
all graph points in some neighborhood of `(x, y)`. -/
def HasSCDPropertyAround {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  (x, y) ∈ SetValuedMap.graph F ∧
    ∃ W ∈ 𝓝 (x, y), ∀ x' y', (x', y') ∈ SetValuedMap.graph F ∩ W → HasSCDPropertyAt F x' y'

/-- Definitional formula for `HasSCDPropertyAround`. -/
theorem hasSCDPropertyAround_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasSCDPropertyAround F x y =
      ((x, y) ∈ SetValuedMap.graph F ∧
        ∃ W ∈ 𝓝 (x, y), ∀ x' y', (x', y') ∈ SetValuedMap.graph F ∩ W → HasSCDPropertyAt F x' y') :=
  rfl

@[simp, grind =]
theorem hasSCDPropertyAround_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasSCDPropertyAround F x y ↔
      (x, y) ∈ SetValuedMap.graph F ∧
        ∃ W ∈ 𝓝 (x, y), ∀ x' y', (x', y') ∈ SetValuedMap.graph F ∩ W → HasSCDPropertyAt F x' y' :=
  Iff.rfl

/-- `HasSCDPropertyAround F x y` implies `HasSCDPropertyAt F x y`. -/
theorem HasSCDPropertyAround.hasSCDPropertyAt {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (h : HasSCDPropertyAround F x y) : HasSCDPropertyAt F x y := by
  obtain ⟨hxy, W, hW, hforall⟩ := h
  exact hforall x y ⟨hxy, mem_of_mem_nhds hW⟩

/-- `F` is an SCD mapping if it has the SCD property at every point of its graph. -/
def IsSCDMapping {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ x y, (x, y) ∈ SetValuedMap.graph F → HasSCDPropertyAt F x y

/-- Definitional formula for `IsSCDMapping`. -/
theorem isSCDMapping_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    IsSCDMapping F = ∀ x y, (x, y) ∈ SetValuedMap.graph F → HasSCDPropertyAt F x y := rfl

@[simp, grind =]
theorem isSCDMapping_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))) :
    IsSCDMapping F ↔ ∀ x y, (x, y) ∈ SetValuedMap.graph F → HasSCDPropertyAt F x y := Iff.rfl

/-- If `F` has the SCD property around every point of its graph, then `F` is an SCD mapping. -/
theorem isSCDMapping_of_forall_hasSCDPropertyAround {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (h : ∀ x y, (x, y) ∈ SetValuedMap.graph F → HasSCDPropertyAround F x y) :
    IsSCDMapping F :=
  fun x y hxy ↦ (h x y hxy).hasSCDPropertyAt

/-- `HasSCDPropertyAt F x y` is equivalent to `(x, y) ∈ graph F` together with nonemptiness of
`primalSCDeriv F x y`. -/
theorem hasSCDPropertyAt_iff_nonempty_primalSCDeriv {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasSCDPropertyAt F x y ↔
      (x, y) ∈ SetValuedMap.graph F ∧ (primalSCDeriv F x y).Nonempty := by
  rw [hasSCDPropertyAt_iff, adjointSCDeriv_def, Set.image_nonempty]

/-- Compactness characterization of the SCD property: `HasSCDPropertyAt F x y` holds iff
`(x, y) ∈ graph F` and `(x, y) ∈ closure (graphicallySmoothLocus F)`. -/
theorem hasSCDPropertyAt_iff_mem_closure_graphicallySmoothLocus {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasSCDPropertyAt F x y ↔
      (x, y) ∈ SetValuedMap.graph F ∧ (x, y) ∈ closure (graphicallySmoothLocus F) := by
  rw [hasSCDPropertyAt_iff_nonempty_primalSCDeriv]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨L, p, hp_smooth, hp_lim, _⟩
    exact mem_closure_of_tendsto hp_lim (.of_forall hp_smooth)
  · intro hcl
    rw [mem_closure_iff_seq_limit] at hcl
    rcases hcl with ⟨p, hp_smooth, hp_lim⟩
    obtain ⟨L, _, φ, hφ, hL_lim⟩ :=
      isCompact_univ.tendsto_subseq (fun k ↦ mem_univ (tangentSubspace F (p k).1 (p k).2))
    exact ⟨L, p ∘ φ, fun k ↦ hp_smooth (φ k), hp_lim.comp hφ.tendsto_atTop, hL_lim⟩

/-! #### Single-Valued Continuous and Locally Lipschitz SC Derivative Formulas -/

private lemma posTangentConeAt_singleton_of_hasFDerivAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : HasFDerivAt f A x) :
    posTangentConeAt (SetValuedMap.graph (fun z ↦ {f z})) (x, f x) =
      (toProductSubspace (rangeGraphSubspace A) :
        Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) := by
  ext ⟨v, w⟩
  rw [SetLike.mem_coe, ← mem_subspacePlane_iff, mem_rangeGraphSubspace_iff]
  dsimp only
  constructor
  · intro hvw
    rw [mem_posTangentConeAt_iff_exists_seq_pos] at hvw
    rcases hvw with ⟨t, d, ht_pos, ht_lim, hd_lim, hmem⟩
    have hfx_eq : ∀ k, f (x + t k • (d k).1) = f x + t k • (d k).2 := by
      intro k
      have hk := hmem k
      rw [Prod.add_def, Prod.smul_mk, SetValuedMap.mem_graph_iff, mem_singleton_iff] at hk
      exact hk.symm
    have hslope : Tendsto (fun k ↦ (t k)⁻¹ • (f (x + t k • (d k).1) - f x))
        atTop (𝓝 (A v)) :=
      tendsto_slope_of_hasFDerivAt hf ht_pos ht_lim ((continuous_fst.tendsto (v, w)).comp hd_lim)
    have hslope_eq : (fun k ↦ (t k)⁻¹ • (f (x + t k • (d k).1) - f x)) = fun k ↦ (d k).2 := by
      funext k
      rw [hfx_eq k, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]
    rw [hslope_eq] at hslope
    exact tendsto_nhds_unique hslope ((continuous_snd.tendsto (v, w)).comp hd_lim)
  · rintro rfl
    refine mem_posTangentConeAt_iff_exists_seq_pos.2 ⟨fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1),
      fun k : ℕ ↦ (v, (((k : ℝ) + 1 : ℝ)) • (f (x + ((1 : ℝ) / ((k : ℝ) + 1)) • v) - f x)),
      inv_nat_pos, tendsto_inv_nat, ?_, fun k ↦ ?_⟩
    · refine tendsto_const_nhds.prodMk_nhds ?_
      have hslope := tendsto_slope_of_hasFDerivAt hf inv_nat_pos tendsto_inv_nat
        (tendsto_const_nhds (x := v))
      simpa [one_div] using hslope
    · rw [Prod.add_def, Prod.smul_mk, SetValuedMap.mem_graph_iff, mem_singleton_iff]
      have hk : ((1 : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = 1 :=
        one_div_mul_cancel (by positivity)
      rw [smul_smul, hk, one_smul, add_sub_cancel]

/-- Every Fréchet differentiable point `(x, f x)` of a single-valued map `f` belongs to
`graphicallySmoothLocus (fun z ↦ {f z})` with `tangentSubspace = rangeGraphSubspace (fderiv ℝ f x)`.
-/
theorem mem_graphicallySmoothLocus_singleton_of_differentiableAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    (x, f x) ∈ graphicallySmoothLocus (fun z ↦ {f z}) ∧
      tangentSubspace (fun z ↦ {f z}) x (f x) = rangeGraphSubspace (fderiv ℝ f x) := by
  have htan : posTangentConeAt (SetValuedMap.graph (fun z ↦ {f z})) (x, f x) =
      (toProductSubspace (rangeGraphSubspace (fderiv ℝ f x)) :
        Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
    posTangentConeAt_singleton_of_hasFDerivAt hf.hasFDerivAt
  refine ⟨⟨rfl, toProductSubspace (rangeGraphSubspace (fderiv ℝ f x)), htan.symm,
    finrank_toProductSubspace _⟩, ?_⟩
  rw [tangentSubspace_eq_ofProductSubspace rfl
    (toProductSubspace (rangeGraphSubspace (fderiv ℝ f x))) htan.symm (finrank_toProductSubspace _),
    ofProductSubspace_toProductSubspace]

/-- For a map `f` continuous at `x`, every Bouligand Jacobian matrix `A ∈ bouligandJacobian f x`
yields `rangeGraphSubspace A ∈ primalSCDeriv (fun z ↦ {f z}) x (f x)`. -/
theorem rangeGraphSubspace_mem_primalSCDeriv_of_continuousAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hcont : ContinuousAt f x) :
    rangeGraphSubspace '' bouligandJacobian f x ⊆
      primalSCDeriv (fun z ↦ {f z}) x (f x) := by
  rintro L ⟨A, ⟨u, hux, hud, huf⟩, rfl⟩
  refine ⟨fun k ↦ (u k, f (u k)),
    fun k ↦ (mem_graphicallySmoothLocus_singleton_of_differentiableAt (hud k)).1,
    hux.prodMk_nhds (hcont.tendsto.comp hux), ?_⟩
  have heq : (fun k ↦ tangentSubspace (fun z ↦ {f z}) (u k) (f (u k))) =
      fun k ↦ rangeGraphSubspace (fderiv ℝ f (u k)) :=
    funext fun k ↦ (mem_graphicallySmoothLocus_singleton_of_differentiableAt (hud k)).2
  rw [heq]
  exact (continuous_rangeGraphSubspace.tendsto A).comp huf

/-- For a map `f` continuous on a neighborhood `U ∈ 𝓝 x`, every Bouligand Jacobian matrix
`A ∈ bouligandJacobian f x` yields `rangeGraphSubspace A ∈ primalSCDeriv (fun z ↦ {f z}) x (f x)`.
-/
theorem rangeGraphSubspace_mem_primalSCDeriv_of_continuousOn {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ 𝓝 x) (hcont : ContinuousOn f U) :
    rangeGraphSubspace '' bouligandJacobian f x ⊆
      primalSCDeriv (fun z ↦ {f z}) x (f x) :=
  rangeGraphSubspace_mem_primalSCDeriv_of_continuousAt (hcont.continuousAt hU)

private lemma exists_clm_graph_of_submodule_bound {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (W : Submodule ℝ (E₁ × E₂)) (hW_dim : Module.finrank ℝ W = Module.finrank ℝ E₁)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ v w, (v, w) ∈ W → ‖w‖ ≤ C * ‖v‖) :
    ∃ A : E₁ →L[ℝ] E₂, (∀ v, (v, A v) ∈ W) ∧ ‖A‖ ≤ C := by
  let fstW : W →ₗ[ℝ] E₁ := (LinearMap.fst ℝ E₁ E₂).comp W.subtype
  have hfst_inj : Function.Injective fstW := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨v, w⟩, hvw⟩ hv0
    change v = 0 at hv0
    have hw0 : ‖w‖ ≤ C * ‖v‖ := hbd v w hvw
    rw [hv0, norm_zero, mul_zero, norm_le_zero_iff] at hw0
    ext <;> simp [hv0, hw0]
  have hfst_bij : Function.Bijective fstW :=
    ⟨hfst_inj, (fstW.injective_iff_surjective_of_finrank_eq_finrank hW_dim).1 hfst_inj⟩
  let eW : E₁ ≃ₗ[ℝ] W := (LinearEquiv.ofBijective fstW hfst_bij).symm
  let A : E₁ →L[ℝ] E₂ := ((LinearMap.snd ℝ E₁ E₂).comp
    (W.subtype.comp eW.toLinearMap)).toContinuousLinearMap
  have hA_eq : ∀ v : E₁, (v, A v) ∈ W := fun v ↦ by
    have hv1 : (eW v : E₁ × E₂).1 = v := (LinearEquiv.ofBijective fstW hfst_bij).apply_symm_apply v
    have hmemW := (eW v).2
    rwa [show (v, A v) = (eW v : E₁ × E₂) from Prod.ext hv1.symm rfl]
  exact ⟨A, hA_eq, ContinuousLinearMap.opNorm_le_bound A hC fun v ↦ hbd v (A v) (hA_eq v)⟩

/-- If `f` is locally Lipschitz at `x₀` and `(x₀, f x₀)` is graphically smooth for `z ↦ {f z}`,
then `f` is Fréchet differentiable at `x₀` and `‖fderiv ℝ f x₀‖ ≤ K` for any local Lipschitz
constant `K`. -/
theorem differentiableAt_of_mem_graphicallySmoothLocus_of_lipschitzOnWith {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ≥0} {U : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ 𝓝 x₀) (hLip : LipschitzOnWith K f U)
    (hsmooth : (x₀, f x₀) ∈ graphicallySmoothLocus (fun z ↦ {f z})) :
    DifferentiableAt ℝ f x₀ ∧ ‖fderiv ℝ f x₀‖ ≤ K := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  rcases hsmooth with ⟨_, W, hW_eq, hW_dim⟩
  have hnorm_bd : ∀ (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)),
      (v, w) ∈ W → ‖w‖ ≤ (K : ℝ) * ‖v‖ := by
    intro v w hvw
    rw [← SetLike.mem_coe, hW_eq, mem_posTangentConeAt_iff_exists_seq_pos] at hvw
    rcases hvw with ⟨t, d, ht_pos, ht_lim, hd_lim, hmem⟩
    have hv_lim : Tendsto (fun k ↦ (d k).1) atTop (𝓝 v) :=
      (continuous_fst.tendsto (v, w)).comp hd_lim
    have hw_lim : Tendsto (fun k ↦ (d k).2) atTop (𝓝 w) :=
      (continuous_snd.tendsto (v, w)).comp hd_lim
    have hxt_lim : Tendsto (fun k ↦ x₀ + t k • (d k).1) atTop (𝓝 x₀) := by
      simpa using tendsto_const_nhds.add (ht_lim.smul hv_lim)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hxt_lim.eventually (Metric.ball_mem_nhds x₀ hr))
    refine le_of_tendsto_of_tendsto' (hw_lim.comp (tendsto_add_atTop_nat N)).norm
      ((hv_lim.comp (tendsto_add_atTop_nat N)).norm.const_mul (K : ℝ)) fun k ↦ ?_
    have hk := hmem (k + N)
    rw [Prod.add_def, Prod.smul_mk, SetValuedMap.mem_graph_iff, mem_singleton_iff] at hk
    have hfx_eq : f (x₀ + t (k + N) • (d (k + N)).1) - f x₀ =
        t (k + N) • (d (k + N)).2 := by
      rw [← hk, add_sub_cancel_left]
    have hdist := hLip.dist_le_mul (x₀ + t (k + N) • (d (k + N)).1)
      (hball (hN (k + N) (Nat.le_add_left N k))) x₀ (mem_of_mem_nhds hU)
    rw [dist_eq_norm, dist_eq_norm, hfx_eq, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_of_nonneg (ht_pos (k + N)).le, mul_left_comm] at hdist
    exact (mul_le_mul_iff_right₀ (ht_pos (k + N))).1 hdist
  obtain ⟨A, hA_eq, hA_norm⟩ := exists_clm_graph_of_submodule_bound W
    (by rw [hW_dim, finrank_euclideanSpace_fin]) K.coe_nonneg hnorm_bd
  have hHasFDeriv : HasFDerivAt f A x₀ := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hex : ∀ k : ℕ, ∃ z : EuclideanSpace ℝ (Fin n),
        ‖z - x₀‖ < min r ((1 : ℝ) / ((k : ℝ) + 1)) ∧
        ε * ‖z - x₀‖ < ‖f z - f x₀ - A (z - x₀)‖ := by
      intro k
      have hfreq := hnot.and_eventually (Metric.ball_mem_nhds x₀
        (lt_min hr (inv_nat_pos k)))
      obtain ⟨z, hz1, hz2⟩ := hfreq.exists
      exact ⟨z, by simpa [Metric.mem_ball, dist_eq_norm] using hz2, lt_of_not_ge hz1⟩
    choose z hz_norm hz_err using hex
    have hz_ne : ∀ k, z k ≠ x₀ := fun k heq ↦ by
      have h1 := hz_err k
      rw [heq, sub_self, map_zero, sub_self, sub_zero, norm_zero, mul_zero, norm_zero] at h1
      exact lt_irrefl 0 h1
    let t : ℕ → ℝ := fun k ↦ ‖z k - x₀‖
    have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.2 (sub_ne_zero.2 (hz_ne k))
    let vk : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (t k)⁻¹ • (z k - x₀)
    let wk : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (t k)⁻¹ • (f (z k) - f x₀)
    have hvk_sphere : ∀ k, vk k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le), inv_mul_cancel₀ (ht_pos k).ne']
    have hwk_cb : ∀ k, wk k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (K : ℝ) := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le)]
      have hdist := hLip.dist_le_mul (z k)
        (hball (Metric.mem_ball.2 ((dist_eq_norm _ _).trans_lt
          ((hz_norm k).trans_le (min_le_left _ _)))))
        x₀ (mem_of_mem_nhds hU)
      rw [dist_eq_norm, dist_eq_norm] at hdist
      calc (t k)⁻¹ * ‖f (z k) - f x₀‖ ≤ (t k)⁻¹ * ((K : ℝ) * t k) :=
            mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 (ht_pos k).le)
        _ = (K : ℝ) := by field_simp [(ht_pos k).ne']
    obtain ⟨v₀, _, φ₁, hφ₁, hv₀_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hvk_sphere
    obtain ⟨w₀, _, φ₂, hφ₂, hw₀_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (K : ℝ)).tendsto_subseq
        (fun k ↦ hwk_cb (φ₁ k))
    let φ := φ₁ ∘ φ₂
    have hφ : StrictMono φ := hφ₁.comp hφ₂
    have hp₀_lim : Tendsto (fun k ↦ (vk (φ k), wk (φ k))) atTop (𝓝 (v₀, w₀)) :=
      (hv₀_lim.comp hφ₂.tendsto_atTop).prodMk_nhds hw₀_lim
    have ht_lim : Tendsto (t ∘ φ) atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero (fun _ ↦ (ht_pos _).le)
        (fun k ↦ (hz_norm (φ k)).le.trans (min_le_right _ _))
        (tendsto_inv_nat.comp hφ.tendsto_atTop)
    have hp₀_tan : (v₀, w₀) ∈
        posTangentConeAt (SetValuedMap.graph (fun z ↦ {f z})) (x₀, f x₀) :=
      mem_posTangentConeAt_iff_exists_seq_pos.2 ⟨t ∘ φ, fun k ↦ (vk (φ k), wk (φ k)),
        fun k ↦ ht_pos (φ k), ht_lim, hp₀_lim, fun k ↦ by
          rw [Prod.add_def, Prod.smul_mk, SetValuedMap.mem_graph_iff, mem_singleton_iff]
          simp only [Function.comp_apply, vk, wk, smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne',
            one_smul, add_sub_cancel]⟩
    have hp₀_W : (v₀, w₀) ∈ W := by rw [← SetLike.mem_coe, hW_eq]; exact hp₀_tan
    have hp₀_eq : w₀ = A v₀ := by
      have hsub : ((0 : EuclideanSpace ℝ (Fin n)), w₀ - A v₀) ∈ W := by
        convert W.sub_mem hp₀_W (hA_eq v₀) using 1
        ext <;> simp
      have h0 := hnorm_bd 0 (w₀ - A v₀) hsub
      rw [norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
      exact h0
    have herr_lim : Tendsto (fun k ↦ ‖wk (φ k) - A (vk (φ k))‖) atTop (𝓝 ‖w₀ - A v₀‖) :=
      (hw₀_lim.sub ((A.continuous.tendsto v₀).comp (hv₀_lim.comp hφ₂.tendsto_atTop))).norm
    have hge : ε ≤ ‖w₀ - A v₀‖ := by
      refine ge_of_tendsto herr_lim (.of_forall fun k ↦ ?_)
      have hk := hz_err (φ k)
      change ε * t (φ k) < ‖f (z (φ k)) - f x₀ - A (z (φ k) - x₀)‖ at hk
      have hdiff_eq : wk (φ k) - A (vk (φ k)) =
          (t (φ k))⁻¹ • (f (z (φ k)) - f x₀ - A (z (φ k) - x₀)) := by
        dsimp only [vk, wk]
        rw [map_smul, ← smul_sub]
      rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos (φ k)).le),
        ← div_eq_inv_mul, le_div_iff₀ (ht_pos (φ k))]
      exact hk.le
    rw [hp₀_eq, sub_self, norm_zero] at hge
    linarith
  exact ⟨hHasFDeriv.differentiableAt, hHasFDeriv.fderiv ▸ hA_norm⟩

/-- Exact primal SC derivative formula for a single-valued locally Lipschitz map:
`primalSCDeriv (fun z ↦ {f z}) x (f x) = rangeGraphSubspace '' bouligandJacobian f x`. -/
theorem primalSCDeriv_singleton_eq_of_locallyLipschitzAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : LocallyLipschitzAt f x) :
    primalSCDeriv (fun z ↦ {f z}) x (f x) = rangeGraphSubspace '' bouligandJacobian f x := by
  refine Subset.antisymm ?_ (rangeGraphSubspace_mem_primalSCDeriv_of_continuousAt hf.continuousAt)
  obtain ⟨K, r, hr, hLip⟩ := hf.exists_ball_lipschitzOnWith
  rintro L ⟨p, hp_smooth, hp_lim, hL_lim⟩
  have hfst_lim : Tendsto (fun k ↦ (p k).1) atTop (𝓝 x) :=
    (continuous_fst.tendsto (x, f x)).comp hp_lim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hfst_lim.eventually (Metric.ball_mem_nhds x hr))
  have hpy_eq : ∀ k, (p k).2 = f (p k).1 := fun k ↦ (hp_smooth k).1
  have hdiff : ∀ k, DifferentiableAt ℝ f (p (k + N)).1 ∧
      ‖fderiv ℝ f (p (k + N)).1‖ ≤ (K : ℝ) := by
    intro k
    have hball_nhds : Metric.ball x r ∈ 𝓝 (p (k + N)).1 :=
      Metric.isOpen_ball.mem_nhds (hN (k + N) (Nat.le_add_left N k))
    have hsm : ((p (k + N)).1, f (p (k + N)).1) ∈ graphicallySmoothLocus (fun z ↦ {f z}) := by
      have h0 := hp_smooth (k + N)
      rwa [show p (k + N) = ((p (k + N)).1, f (p (k + N)).1) from
        Prod.ext rfl (hpy_eq (k + N))] at h0
    exact differentiableAt_of_mem_graphicallySmoothLocus_of_lipschitzOnWith hball_nhds hLip hsm
  let z₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) := 0
  obtain ⟨A, _, φ, hφ, hA_lim⟩ := (isCompact_closedBall z₀ (K : ℝ)).tendsto_subseq
    (fun k ↦ Metric.mem_closedBall.2 (by simpa [z₀, dist_zero_right] using (hdiff k).2))
  have hA_mem : A ∈ bouligandJacobian f x :=
    ⟨fun k ↦ (p (φ k + N)).1,
      (hfst_lim.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop,
      fun k ↦ (hdiff (φ k)).1, hA_lim⟩
  have hL_sub : Tendsto (fun k ↦ tangentSubspace (fun z ↦ {f z}) (p (φ k + N)).1 (p (φ k + N)).2)
      atTop (𝓝 L) :=
    (hL_lim.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop
  have hL_graph : Tendsto (fun k ↦ tangentSubspace (fun z ↦ {f z}) (p (φ k + N)).1 (p (φ k + N)).2)
      atTop (𝓝 (rangeGraphSubspace A)) := by
    have heq : (fun k ↦ tangentSubspace (fun z ↦ {f z}) (p (φ k + N)).1 (p (φ k + N)).2) =
        fun k ↦ rangeGraphSubspace (fderiv ℝ f (p (φ k + N)).1) := by
      funext k
      rw [hpy_eq (φ k + N)]
      exact (mem_graphicallySmoothLocus_singleton_of_differentiableAt (hdiff (φ k)).1).2
    rw [heq]
    exact (continuous_rangeGraphSubspace.tendsto A).comp hA_lim
  exact ⟨A, hA_mem, (tendsto_nhds_unique hL_sub hL_graph).symm⟩

/-- Exact adjoint SC derivative formula for a single-valued locally Lipschitz map:
`adjointSCDeriv (fun z ↦ {f z}) x (f x) = (fun A ↦ rangeGraphSubspace A†) '' bouligandJacobian f x`.
-/
theorem adjointSCDeriv_singleton_eq_of_locallyLipschitzAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : LocallyLipschitzAt f x) :
    adjointSCDeriv (fun z ↦ {f z}) x (f x) =
      (fun A ↦ rangeGraphSubspace (ContinuousLinearMap.adjoint A)) '' bouligandJacobian f x := by
  rw [adjointSCDeriv_def, primalSCDeriv_singleton_eq_of_locallyLipschitzAt hf, Set.image_image]
  simp only [adjointSubspace_rangeGraphSubspace]

/-- Every single-valued map `f` that is locally Lipschitz at `x` has the SCD property at
`(x, f x)`. -/
theorem hasSCDPropertyAt_of_locallyLipschitzAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : LocallyLipschitzAt f x) :
    HasSCDPropertyAt (fun z ↦ {f z}) x (f x) := by
  obtain ⟨K, r, hr, hLip⟩ := hf.exists_ball_lipschitzOnWith
  rw [hasSCDPropertyAt_iff_nonempty_primalSCDeriv,
    primalSCDeriv_singleton_eq_of_locallyLipschitzAt hf]
  exact ⟨rfl, (nonempty_bouligandJacobian (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    hLip).image rangeGraphSubspace⟩

/-- Every single-valued map `f` that is Lipschitz on an open neighborhood `U` of `x` has the SCD
property around `(x, f x)`. -/
theorem hasSCDPropertyAround_of_lipschitzOnWith {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ≥0} {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hxU : x ∈ U) (hLip : LipschitzOnWith K f U) :
    HasSCDPropertyAround (fun z ↦ {f z}) x (f x) := by
  refine ⟨rfl, U ×ˢ univ, (hU.prod isOpen_univ).mem_nhds ⟨hxU, mem_univ _⟩, ?_⟩
  rintro x' y' ⟨hy', hx'U, _⟩
  change y' = f x' at hy'
  subst hy'
  exact hasSCDPropertyAt_of_locallyLipschitzAt (hLip.locallyLipschitzAt (hU.mem_nhds hx'U))

end SCDerivatives

end

end VariationalAnalysis
