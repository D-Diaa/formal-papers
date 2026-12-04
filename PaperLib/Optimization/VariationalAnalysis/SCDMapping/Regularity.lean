/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.SCDMapping.SubspaceOperations

/-!
# Parametric SCD Regularity and Outer Semicontinuity

Parametric regularity of submodules in general normed spaces and of adjoint SC derivative
subspaces on `SubspacePlane`, regularity moduli, finiteness equivalences, and outer
semicontinuity along the graph:

1. **Normed-space parametric submodule regularity**: `IsParamRegularSubmodule`,
   `paramRegSubmoduleModulus`, `norm_le_paramRegSubmoduleModulus`,
   `isParamRegularSubmodule_of_paramRegSubmoduleModulus_lt_top` (over any
   `NontriviallyNormedField 𝕜`), and `isParamRegularSubmodule_iff_paramRegSubmoduleModulus_lt_top`
   (for closed submodules in proper spaces over `RCLike 𝕜`).
2. **Parametric subspace regularity and regularity moduli**: `IsParamRegularSubspace`,
   `paramRegModulus`, `scdParamRegModulus`, `IsSCDParamRegularAt`, bridge identities to the
   general submodule API (`isParamRegularSubspace_iff_isParamRegularSubmodule`,
   `paramRegModulus_eq_paramRegSubmoduleModulus`), and pointwise norm bounds
   (`norm_le_paramRegModulus`, `norm_le_scdParamRegModulus`).
3. **Finiteness characterization and outer semicontinuity**:
   `isSCDParamRegularAt_iff_scdParamRegModulus_lt_top` and `limsup_scdParamRegModulus_le`.

## Main declarations
- `VariationalAnalysis.IsParamRegularSubmodule`, `VariationalAnalysis.paramRegSubmoduleModulus`,
  `VariationalAnalysis.norm_le_paramRegSubmoduleModulus`,
  `VariationalAnalysis.isParamRegularSubmodule_of_paramRegSubmoduleModulus_lt_top`,
  `VariationalAnalysis.isParamRegularSubmodule_iff_paramRegSubmoduleModulus_lt_top`.
- `VariationalAnalysis.IsParamRegularSubspace`, `VariationalAnalysis.paramRegModulus`,
  `VariationalAnalysis.scdParamRegModulus`, `VariationalAnalysis.IsSCDParamRegularAt`.
- `VariationalAnalysis.isParamRegularSubspace_iff_isParamRegularSubmodule`,
  `VariationalAnalysis.paramRegModulus_eq_paramRegSubmoduleModulus`.
- `VariationalAnalysis.norm_le_paramRegModulus`, `VariationalAnalysis.norm_le_scdParamRegModulus`.
- `VariationalAnalysis.isSCDParamRegularAt_iff_scdParamRegModulus_lt_top`,
  `VariationalAnalysis.limsup_scdParamRegModulus_le`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal ENNReal Pointwise InnerProductSpace VariationalAnalysis

namespace VariationalAnalysis

noncomputable section

private lemma norm_le_norm_withLp_prod' {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (x : E₁) (y : E₂) :
    ‖(x, y)‖ ≤ ‖WithLp.toLp 2 (x, y)‖ := by
  have hsq : ‖(x, y)‖ ^ 2 ≤ ‖WithLp.toLp 2 (x, y)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change max ‖x‖ ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2
    rcases le_total ‖x‖ ‖y‖ with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma norm_withLp_prod_le_add' {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (x : E₁) (y : E₂) :
    ‖WithLp.toLp 2 (x, y)‖ ≤ ‖x‖ + ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2
  nlinarith [norm_nonneg x, norm_nonneg y]

/-! ### 1. Parametric Regularity of Submodules in Normed Spaces -/

/-- A submodule `W : Submodule 𝕜 (Z × (X × Y))` is parametrically regular if `(z, (x, 0)) ∈ W`
implies `z = 0` and `x = 0`. -/
def IsParamRegularSubmodule {𝕜 Z X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid Z] [Module 𝕜 Z] [AddCommMonoid X] [Module 𝕜 X] [AddCommMonoid Y] [Module 𝕜 Y]
    (W : Submodule 𝕜 (Z × (X × Y))) : Prop :=
  ∀ (z : Z) (x : X), (z, (x, (0 : Y))) ∈ W → z = 0 ∧ x = 0

/-- Definitional formula for `IsParamRegularSubmodule`. -/
theorem isParamRegularSubmodule_def {𝕜 Z X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid Z] [Module 𝕜 Z] [AddCommMonoid X] [Module 𝕜 X] [AddCommMonoid Y] [Module 𝕜 Y]
    (W : Submodule 𝕜 (Z × (X × Y))) :
    IsParamRegularSubmodule W =
      ∀ (z : Z) (x : X), (z, (x, (0 : Y))) ∈ W → z = 0 ∧ x = 0 := rfl

@[simp, grind =]
theorem isParamRegularSubmodule_iff {𝕜 Z X Y : Type*} [Semiring 𝕜]
    [AddCommMonoid Z] [Module 𝕜 Z] [AddCommMonoid X] [Module 𝕜 X] [AddCommMonoid Y] [Module 𝕜 Y]
    (W : Submodule 𝕜 (Z × (X × Y))) :
    IsParamRegularSubmodule W ↔
      ∀ (z : Z) (x : X), (z, (x, (0 : Y))) ∈ W → z = 0 ∧ x = 0 := Iff.rfl

/-- Parametric regularity modulus `κ(W) = sup {‖(z, x)‖₂ | (z, (x, y)) ∈ W, ‖y‖ ≤ 1}` in `ℝ≥0∞`
for a submodule `W : Submodule 𝕜 (Z × (X × Y))` of a product of normed spaces. -/
def paramRegSubmoduleModulus {𝕜 Z X Y : Type*} [Semiring 𝕜]
    [NormedAddCommGroup Z] [Module 𝕜 Z]
    [NormedAddCommGroup X] [Module 𝕜 X]
    [NormedAddCommGroup Y] [Module 𝕜 Y]
    (W : Submodule 𝕜 (Z × (X × Y))) : ℝ≥0∞ :=
  ⨆ (z : Z) (x : X) (y : Y) (_ : (z, (x, y)) ∈ W) (_ : ‖y‖ ≤ 1),
    (‖WithLp.toLp 2 (z, x)‖₊ : ℝ≥0∞)

/-- Definitional formula for `paramRegSubmoduleModulus`. -/
theorem paramRegSubmoduleModulus_def {𝕜 Z X Y : Type*} [Semiring 𝕜]
    [NormedAddCommGroup Z] [Module 𝕜 Z]
    [NormedAddCommGroup X] [Module 𝕜 X]
    [NormedAddCommGroup Y] [Module 𝕜 Y]
    (W : Submodule 𝕜 (Z × (X × Y))) :
    paramRegSubmoduleModulus W =
      ⨆ (z : Z) (x : X) (y : Y) (_ : (z, (x, y)) ∈ W) (_ : ‖y‖ ≤ 1),
        (‖WithLp.toLp 2 (z, x)‖₊ : ℝ≥0∞) := rfl

/-- Pointwise norm bound by `paramRegSubmoduleModulus W`. -/
theorem norm_le_paramRegSubmoduleModulus {𝕜 Z X Y : Type*} [Semiring 𝕜]
    [NormedAddCommGroup Z] [Module 𝕜 Z]
    [NormedAddCommGroup X] [Module 𝕜 X]
    [NormedAddCommGroup Y] [Module 𝕜 Y]
    {W : Submodule 𝕜 (Z × (X × Y))} {z : Z} {x : X} {y : Y}
    (hmem : (z, (x, y)) ∈ W) (hy : ‖y‖ ≤ 1) :
    (‖WithLp.toLp 2 (z, x)‖₊ : ℝ≥0∞) ≤ paramRegSubmoduleModulus W :=
  le_iSup₂_of_le z x (le_iSup₂_of_le y hmem (le_iSup_of_le hy le_rfl))

/-- Finiteness of `paramRegSubmoduleModulus W` implies `IsParamRegularSubmodule W` in any normed
spaces over a nontrivially normed field `𝕜`. -/
theorem isParamRegularSubmodule_of_paramRegSubmoduleModulus_lt_top {𝕜 Z X Y : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {W : Submodule 𝕜 (Z × (X × Y))} (hlt : paramRegSubmoduleModulus W < ⊤) :
    IsParamRegularSubmodule W := by
  intro z x hmem
  let M : ℝ≥0 := (paramRegSubmoduleModulus W).toNNReal
  have hM : (M : ℝ≥0∞) = paramRegSubmoduleModulus W := ENNReal.coe_toNNReal hlt.ne
  have hzero : ‖WithLp.toLp 2 (z, x)‖ = 0 := by
    by_contra hne0
    have hpos : 0 < ‖WithLp.toLp 2 (z, x)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (((M : ℝ) + 1) / ‖WithLp.toLp 2 (z, x)‖)
    have hsmul_mem : (c • z, (c • x, (0 : Y))) ∈ W := by
      have h1 : (c • z, (c • x, (0 : Y))) = c • (z, (x, (0 : Y))) := by
        simp [Prod.smul_mk]
      rw [h1]
      exact W.smul_mem c hmem
    have hle := norm_le_paramRegSubmoduleModulus hsmul_mem (by simp)
    rw [← hM, ENNReal.coe_le_coe] at hle
    have hle_real : ‖WithLp.toLp 2 (c • z, c • x)‖ ≤ (M : ℝ) := hle
    have hnorm_smul : ‖WithLp.toLp 2 (c • z, c • x)‖ = ‖c‖ * ‖WithLp.toLp 2 (z, x)‖ := by
      have h1 : WithLp.toLp 2 (c • z, c • x) = c • WithLp.toLp 2 (z, x) := rfl
      rw [h1, norm_smul]
    rw [hnorm_smul] at hle_real
    have hgt : (M : ℝ) + 1 < ‖c‖ * ‖WithLp.toLp 2 (z, x)‖ := (div_lt_iff₀ hpos).1 hc
    linarith
  rw [norm_eq_zero] at hzero
  exact ⟨congrArg WithLp.fst hzero, congrArg WithLp.snd hzero⟩

/-- For a closed submodule `W` of a product of proper normed spaces over `RCLike 𝕜`, parametric
regularity is equivalent to finiteness of `paramRegSubmoduleModulus W`. -/
theorem isParamRegularSubmodule_iff_paramRegSubmoduleModulus_lt_top {𝕜 Z X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [ProperSpace Z]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [ProperSpace Y]
    {W : Submodule 𝕜 (Z × (X × Y))} (hW : IsClosed (W : Set (Z × (X × Y)))) :
    IsParamRegularSubmodule W ↔ paramRegSubmoduleModulus W < ⊤ := by
  refine ⟨fun hreg ↦ ?_, isParamRegularSubmodule_of_paramRegSubmoduleModulus_lt_top⟩
  by_contra hnot
  rw [not_lt, top_le_iff] at hnot
  have hex : ∀ k : ℕ, ∃ (z : Z) (x : X) (y : Y),
      (z, (x, y)) ∈ W ∧ ‖y‖ ≤ 1 ∧ (k : ℝ) < ‖WithLp.toLp 2 (z, x)‖ := by
    intro k
    have hlt : ((k : ℝ≥0) : ℝ≥0∞) < paramRegSubmoduleModulus W := by
      rw [hnot]; exact ENNReal.coe_lt_top
    rw [paramRegSubmoduleModulus_def] at hlt
    obtain ⟨z, hlt1⟩ := lt_iSup_iff.1 hlt
    obtain ⟨x, hlt2⟩ := lt_iSup_iff.1 hlt1
    obtain ⟨y, hlt3⟩ := lt_iSup_iff.1 hlt2
    obtain ⟨hmem, hlt4⟩ := lt_iSup_iff.1 hlt3
    obtain ⟨hy, hlt5⟩ := lt_iSup_iff.1 hlt4
    exact ⟨z, x, y, hmem, hy, ENNReal.coe_lt_coe.1 hlt5⟩
  choose z x y hmem hy hgt using hex
  let w : ℕ → Z × (X × Y) := fun k ↦ (z k, (x k, y k))
  let s : ℕ → ℝ := fun k ↦ ‖w k‖
  have hs_ge : ∀ k : ℕ, (k : ℝ) / 2 ≤ s k := by
    intro k
    have h1 : ‖WithLp.toLp 2 (z k, x k)‖ ≤ 2 * s k := by
      have hz : ‖z k‖ ≤ s k := le_max_left _ _
      have hx : ‖x k‖ ≤ s k := (le_max_left _ _).trans (le_max_right _ _)
      linarith [norm_withLp_prod_le_add' (z k) (x k)]
    linarith [hgt k]
  have hs_lim : Tendsto s atTop atTop :=
    tendsto_atTop_mono hs_ge (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs_lim.eventually (eventually_gt_atTop (0 : ℝ)))
  let wN : ℕ → Z × (X × Y) := fun k ↦ ((s (k + N) : 𝕜)⁻¹) • w (k + N)
  have hwN_mem : ∀ k, wN k ∈ (W : Set (Z × (X × Y))) := fun k ↦ W.smul_mem _ (hmem (k + N))
  have hwN_norm : ∀ k, ‖wN k‖ = 1 := by
    intro k
    have hs_pos : 0 < s (k + N) := hN (k + N) (Nat.le_add_left N k)
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hs_pos, inv_mul_cancel₀ hs_pos.ne']
  have hwN_cb : ∀ k, wN k ∈ Metric.closedBall (0 : Z × (X × Y)) 1 := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hwN_norm k]
  obtain ⟨wBar, _, φ, hφ, hw_lim⟩ :=
    (isCompact_closedBall (0 : Z × (X × Y)) 1).tendsto_subseq hwN_cb
  have hwBar_mem : wBar ∈ W := hW.mem_of_tendsto hw_lim (Eventually.of_forall fun k ↦ hwN_mem (φ k))
  have hwBar_norm : ‖wBar‖ = 1 := by
    have h1 : Tendsto (fun k ↦ ‖wN (φ k)‖) atTop (𝓝 ‖wBar‖) := hw_lim.norm
    simp_rw [hwN_norm] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hyBar : wBar.2.2 = 0 := by
    rw [← norm_eq_zero]
    have hlim1 : Tendsto (fun k ↦ ‖(wN (φ k)).2.2‖) atTop (𝓝 ‖wBar.2.2‖) :=
      (((continuous_snd.comp continuous_snd).tendsto wBar).comp hw_lim).norm
    have hlim0 : Tendsto (fun k ↦ ‖(wN (φ k)).2.2‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (tendsto_inv_atTop_zero.comp
          ((hs_lim.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop))
      have hs_pos : 0 < s (φ k + N) := hN (φ k + N) (Nat.le_add_left N _)
      change ‖((s (φ k + N) : 𝕜)⁻¹) • y (φ k + N)‖ ≤ (s (φ k + N))⁻¹
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hs_pos]
      exact mul_le_of_le_one_right (inv_nonneg.2 hs_pos.le) (hy (φ k + N))
    exact tendsto_nhds_unique hlim1 hlim0
  have hwBar_eq : (wBar.1, (wBar.2.1, (0 : Y))) = wBar := by
    ext <;> simp [hyBar]
  rw [← hwBar_eq] at hwBar_mem
  obtain ⟨hz0, hx0⟩ := hreg wBar.1 wBar.2.1 hwBar_mem
  have hw0 : wBar = 0 := by
    ext <;> simp [hz0, hx0, hyBar]
  rw [hw0, norm_zero] at hwBar_norm
  exact zero_ne_one hwBar_norm

/-! ### 2. Parametric Subspace Regularity and Regularity Moduli on `SubspacePlane` -/

/-- A subspace `L* : SubspacePlane m (n + m)` is parametrically regular if
`(z*, (x*, 0)) ∈ L*` implies `z* = 0` and `x* = 0`. -/
def IsParamRegularSubspace {n m : ℕ} (LStar : SubspacePlane m (n + m)) : Prop :=
  ∀ (zStar : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)),
    (zStar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar, 0))) ∈ LStar →
      zStar = 0 ∧ xStar = 0

/-- Definitional formula for `IsParamRegularSubspace`. -/
theorem isParamRegularSubspace_def {n m : ℕ} (LStar : SubspacePlane m (n + m)) :
    IsParamRegularSubspace LStar =
      ∀ (zStar : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)),
        (zStar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar, 0))) ∈ LStar →
          zStar = 0 ∧ xStar = 0 := rfl

@[simp, grind =]
theorem isParamRegularSubspace_iff {n m : ℕ} (LStar : SubspacePlane m (n + m)) :
    IsParamRegularSubspace LStar ↔
      ∀ (zStar : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)),
        (zStar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar, 0))) ∈ LStar →
          zStar = 0 ∧ xStar = 0 := Iff.rfl

/-- Regularity modulus `κ(L*) = sup {‖(z*, x*)‖₂ | (z*, (x*, y*)) ∈ L*, ‖y*‖ ≤ 1}` in `ℝ≥0∞`.
-/
def paramRegModulus {n m : ℕ} (LStar : SubspacePlane m (n + m)) : ℝ≥0∞ :=
  ⨆ (zStar : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n))
    (yStar : EuclideanSpace ℝ (Fin m))
    (_ : (zStar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar, yStar))) ∈ LStar)
    (_ : ‖yStar‖ ≤ 1),
    (‖WithLp.toLp 2 (zStar, xStar)‖₊ : ℝ≥0∞)

/-- Definitional formula for `paramRegModulus`. -/
theorem paramRegModulus_def {n m : ℕ} (LStar : SubspacePlane m (n + m)) :
    paramRegModulus LStar =
      ⨆ (zStar : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n))
        (yStar : EuclideanSpace ℝ (Fin m))
        (_ : (zStar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar, yStar))) ∈ LStar)
        (_ : ‖yStar‖ ≤ 1),
        (‖WithLp.toLp 2 (zStar, xStar)‖₊ : ℝ≥0∞) := rfl

private def unpackParamProductEquiv (n m : ℕ) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n + m))) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin m) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
  (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))).prodCongr
    ((euclideanProdEquiv n m).toLinearEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).toLinearEquiv)

private lemma mem_map_unpackParamProductEquiv_iff {n m : ℕ} (LStar : SubspacePlane m (n + m))
    (zStar : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n))
    (yStar : EuclideanSpace ℝ (Fin m)) :
    (zStar, (xStar, yStar)) ∈
        (toProductSubspace LStar).map (unpackParamProductEquiv n m).toLinearMap ↔
      (zStar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar, yStar))) ∈ LStar := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨q, hq, hEq⟩
    have hq_eq : q = (unpackParamProductEquiv n m).symm (zStar, (xStar, yStar)) :=
      (unpackParamProductEquiv n m).injective (by simpa using hEq)
    rw [hq_eq] at hq
    exact (mem_subspacePlane_iff LStar _).2 hq
  · intro hmem
    refine ⟨(zStar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar, yStar))),
      (mem_subspacePlane_iff LStar _).1 hmem, ?_⟩
    ext <;> simp [unpackParamProductEquiv]

/-- Bridge between `IsParamRegularSubspace LStar` and the general normed-space predicate
`IsParamRegularSubmodule`. -/
theorem isParamRegularSubspace_iff_isParamRegularSubmodule {n m : ℕ}
    (LStar : SubspacePlane m (n + m)) :
    IsParamRegularSubspace LStar ↔
      IsParamRegularSubmodule
        ((toProductSubspace LStar).map
          (((LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))).prodCongr
            ((euclideanProdEquiv n m).toLinearEquiv.trans
              (WithLp.prodContinuousLinearEquiv 2 ℝ
                (EuclideanSpace ℝ (Fin n))
                (EuclideanSpace ℝ (Fin m))).toLinearEquiv)).toLinearMap)) := by
  change IsParamRegularSubspace LStar ↔
    IsParamRegularSubmodule
      ((toProductSubspace LStar).map (unpackParamProductEquiv n m).toLinearMap)
  rw [isParamRegularSubspace_iff, isParamRegularSubmodule_iff]
  constructor <;> intro h zStar xStar hmem
  · exact h zStar xStar ((mem_map_unpackParamProductEquiv_iff LStar zStar xStar 0).1 hmem)
  · exact h zStar xStar ((mem_map_unpackParamProductEquiv_iff LStar zStar xStar 0).2 hmem)

/-- Bridge between `paramRegModulus LStar` and the general normed-space modulus
`paramRegSubmoduleModulus`. -/
theorem paramRegModulus_eq_paramRegSubmoduleModulus {n m : ℕ}
    (LStar : SubspacePlane m (n + m)) :
    paramRegModulus LStar =
      paramRegSubmoduleModulus
        ((toProductSubspace LStar).map
          (((LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))).prodCongr
            ((euclideanProdEquiv n m).toLinearEquiv.trans
              (WithLp.prodContinuousLinearEquiv 2 ℝ
                (EuclideanSpace ℝ (Fin n))
                (EuclideanSpace ℝ (Fin m))).toLinearEquiv)).toLinearMap)) := by
  change paramRegModulus LStar =
    paramRegSubmoduleModulus
      ((toProductSubspace LStar).map (unpackParamProductEquiv n m).toLinearMap)
  rw [paramRegModulus_def, paramRegSubmoduleModulus_def]
  refine iSup_congr fun zStar ↦ iSup_congr fun xStar ↦ iSup_congr fun yStar ↦ ?_
  by_cases hmem : (zStar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar, yStar))) ∈ LStar
  · have hmem' := (mem_map_unpackParamProductEquiv_iff LStar zStar xStar yStar).2 hmem
    rw [iSup_pos hmem, iSup_pos hmem']
  · have hmem' : (zStar, (xStar, yStar)) ∉
        (toProductSubspace LStar).map (unpackParamProductEquiv n m).toLinearMap :=
      fun h ↦ hmem ((mem_map_unpackParamProductEquiv_iff LStar zStar xStar yStar).1 h)
    rw [iSup_neg hmem, iSup_neg hmem']

/-- SCD regularity modulus `scd reg F(p, z) = sup_{L* ∈ 𝒮* F(p, z)} κ(L*)` in `ℝ≥0∞`. -/
def scdParamRegModulus {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin (n + m)) → Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin (n + m))) (z : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ⨆ LStar ∈ adjointSCDeriv F p z, paramRegModulus LStar

/-- Definitional formula for `scdParamRegModulus`. -/
theorem scdParamRegModulus_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin (n + m)) → Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin (n + m))) (z : EuclideanSpace ℝ (Fin m)) :
    scdParamRegModulus F p z =
      ⨆ LStar ∈ adjointSCDeriv F p z, paramRegModulus LStar := rfl

/-- Pointwise norm bound by `paramRegModulus LStar`. -/
theorem norm_le_paramRegModulus {n m : ℕ} {LStar : SubspacePlane m (n + m)}
    {zStar : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin m)}
    (hmem : (zStar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar, yStar))) ∈ LStar)
    (hy : ‖yStar‖ ≤ 1) :
    (‖WithLp.toLp 2 (zStar, xStar)‖₊ : ℝ≥0∞) ≤ paramRegModulus LStar :=
  le_iSup₂_of_le zStar xStar (le_iSup₂_of_le yStar hmem (le_iSup_of_le hy le_rfl))

/-- Pointwise norm bound by `scdParamRegModulus F p z`. -/
theorem norm_le_scdParamRegModulus {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin (n + m)) → Set (EuclideanSpace ℝ (Fin m))}
    {p : EuclideanSpace ℝ (Fin (n + m))} {z : EuclideanSpace ℝ (Fin m)}
    {LStar : SubspacePlane m (n + m)} (hLStar : LStar ∈ adjointSCDeriv F p z)
    {zStar : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}
    {yStar : EuclideanSpace ℝ (Fin m)}
    (hmem : (zStar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar, yStar))) ∈ LStar)
    (hy : ‖yStar‖ ≤ 1) :
    (‖WithLp.toLp 2 (zStar, xStar)‖₊ : ℝ≥0∞) ≤ scdParamRegModulus F p z :=
  (norm_le_paramRegModulus hmem hy).trans (le_iSup₂_of_le LStar hLStar le_rfl)

/-- `F : E (n + m) → Set (E m)` is SCD-regular at `(p, z)` if it has the SCD property at `(p, z)`
and every `L* ∈ 𝒮* F(p, z)` is parametrically regular. -/
def IsSCDParamRegularAt {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin (n + m)) → Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin (n + m))) (z : EuclideanSpace ℝ (Fin m)) : Prop :=
  HasSCDPropertyAt F p z ∧ ∀ LStar ∈ adjointSCDeriv F p z, IsParamRegularSubspace LStar

/-- Definitional formula for `IsSCDParamRegularAt`. -/
theorem isSCDParamRegularAt_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin (n + m)) → Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin (n + m))) (z : EuclideanSpace ℝ (Fin m)) :
    IsSCDParamRegularAt F p z =
      (HasSCDPropertyAt F p z ∧ ∀ LStar ∈ adjointSCDeriv F p z, IsParamRegularSubspace LStar) :=
  rfl

@[simp, grind =]
theorem isSCDParamRegularAt_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin (n + m)) → Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin (n + m))) (z : EuclideanSpace ℝ (Fin m)) :
    IsSCDParamRegularAt F p z ↔
      HasSCDPropertyAt F p z ∧ ∀ LStar ∈ adjointSCDeriv F p z, IsParamRegularSubspace LStar :=
  Iff.rfl

/-! ### 3. Finiteness Characterization and Outer Semicontinuity -/

private lemma exists_singular_subspace_of_unbounded {n m : ℕ}
    (LStar : ℕ → SubspacePlane m (n + m))
    (zStar : ℕ → EuclideanSpace ℝ (Fin m)) (xStar : ℕ → EuclideanSpace ℝ (Fin n))
    (yStar : ℕ → EuclideanSpace ℝ (Fin m))
    (hmem : ∀ k, (zStar k, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar k, yStar k))) ∈
      LStar k)
    (hy : ∀ k, ‖yStar k‖ ≤ 1)
    (hunb : Tendsto (fun k ↦ ‖WithLp.toLp 2 (zStar k, xStar k)‖) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (LBar : SubspacePlane m (n + m))
      (zBar : EuclideanSpace ℝ (Fin m)) (xBar : EuclideanSpace ℝ (Fin n)),
      StrictMono φ ∧
      Tendsto (LStar ∘ φ) atTop (𝓝 LBar) ∧
      (zBar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xBar, 0))) ∈ LBar ∧
      ¬ (zBar = 0 ∧ xBar = 0) := by
  let w : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n + m)) :=
    fun k ↦ (zStar k, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar k, yStar k)))
  let r : ℕ → ℝ := fun k ↦ ‖WithLp.toLp 2 (w k)‖
  have hr_ge : ∀ k, ‖WithLp.toLp 2 (zStar k, xStar k)‖ ≤ r k := by
    intro k
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖zStar k‖ ^ 2 + ‖xStar k‖ ^ 2 ≤
      ‖zStar k‖ ^ 2 + ‖(euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar k, yStar k))‖ ^ 2
    rw [(euclideanProdEquiv n m).symm.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    change ‖zStar k‖ ^ 2 + ‖xStar k‖ ^ 2 ≤ ‖zStar k‖ ^ 2 + (‖xStar k‖ ^ 2 + ‖yStar k‖ ^ 2)
    linarith [sq_nonneg ‖yStar k‖]
  have hr_lim : Tendsto r atTop atTop := tendsto_atTop_mono hr_ge hunb
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr_lim.eventually (eventually_gt_atTop (0 : ℝ)))
  let wN : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n + m)) :=
    fun k ↦ (r (k + N))⁻¹ • w (k + N)
  have hwN_mem : ∀ k, wN k ∈ LStar (k + N) :=
    fun k ↦ smul_mem_subspacePlane (LStar (k + N)) _ (hmem (k + N))
  have hwN_norm : ∀ k, ‖WithLp.toLp 2 (wN k)‖ = 1 := by
    intro k
    have hr_pos : 0 < r (k + N) := hN (k + N) (Nat.le_add_left N k)
    have h1 : WithLp.toLp 2 (wN k) = (r (k + N))⁻¹ • WithLp.toLp 2 (w (k + N)) := rfl
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
      inv_mul_cancel₀ hr_pos.ne']
  have hwN_cb : ∀ k, wN k ∈ Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n + m))) 1 := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_norm_withLp_prod' (wN k).1 (wN k).2).trans_eq (hwN_norm k)
  obtain ⟨LBar, _, φ₁, hφ₁, hL_lim⟩ :=
    isCompact_univ.tendsto_subseq (fun k ↦ mem_univ (LStar (k + N)))
  obtain ⟨wBar, _, φ₂, hφ₂, hw_lim⟩ :=
    (isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n + m))) 1).tendsto_subseq
      (fun k ↦ hwN_cb (φ₁ k))
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k) + N
  have hψ : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ₁ (hφ₂ hab)) N
  have hL_ψ : Tendsto (LStar ∘ ψ) atTop (𝓝 LBar) :=
    hL_lim.comp hφ₂.tendsto_atTop
  have hw_mem : wBar ∈ LBar :=
    mem_of_tendsto_of_mem hL_ψ (fun k ↦ hwN_mem (φ₁ (φ₂ k))) hw_lim
  let zBar := wBar.1
  let xyBar := euclideanProdEquiv n m wBar.2
  let xBar := xyBar.fst
  let yBar := xyBar.snd
  have hyBar : yBar = 0 := by
    rw [← norm_eq_zero]
    have hy_lim : Tendsto (fun k ↦ ‖(r (ψ k))⁻¹ • yStar (ψ k)‖) atTop (𝓝 ‖yBar‖) := by
      have h1 : Tendsto (fun k ↦ (wN (φ₁ (φ₂ k))).2) atTop (𝓝 wBar.2) :=
        (continuous_snd.tendsto wBar).comp hw_lim
      have h2 := ((euclideanProdEquiv n m).continuous.tendsto wBar.2).comp h1
      have h3 := (((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m))).continuous.tendsto xyBar).comp h2).norm
      refine h3.congr fun k ↦ ?_
      change ‖(euclideanProdEquiv n m ((r (ψ k))⁻¹ •
        (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar (ψ k), yStar (ψ k))))).snd‖ =
        ‖(r (ψ k))⁻¹ • yStar (ψ k)‖
      rw [map_smul, euclideanProdEquiv_symm_mk_eq]
      rfl
    have hy_zero : Tendsto (fun k ↦ ‖(r (ψ k))⁻¹ • yStar (ψ k)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (tendsto_inv_atTop_zero.comp (hr_lim.comp hψ.tendsto_atTop))
      have hr_pos : 0 < r (ψ k) := hN (ψ k) (Nat.le_add_left N _)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
      exact mul_le_of_le_one_right (inv_nonneg.2 hr_pos.le) (hy (ψ k))
    exact tendsto_nhds_unique hy_lim hy_zero
  have hwBar_eq : wBar = (zBar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xBar, 0))) := by
    ext
    · rfl
    · have hxy_eq : xyBar = WithLp.toLp 2 (xBar, 0) := by
        rw [← hyBar]
        rfl
      dsimp only [xyBar] at hxy_eq
      rw [← (euclideanProdEquiv n m).symm_apply_apply wBar.2, hxy_eq]
  have hwBar_norm : ‖WithLp.toLp 2 wBar‖ = 1 := by
    have h1 : Tendsto (fun k ↦ ‖WithLp.toLp 2 (wN (φ₁ (φ₂ k)))‖)
        atTop (𝓝 ‖WithLp.toLp 2 wBar‖) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin (n + m)))).symm.continuous.tendsto
        wBar |>.comp hw_lim).norm
    simp_rw [hwN_norm] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hne : ¬ (zBar = 0 ∧ xBar = 0) := by
    rintro ⟨hz0, hx0⟩
    have h0 : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin m))) =
        0 := rfl
    have hw0 : WithLp.toLp 2 wBar = 0 := by
      rw [hwBar_eq, hz0, hx0, h0, map_zero]
      rfl
    rw [hw0, norm_zero] at hwBar_norm
    exact zero_ne_one hwBar_norm
  rw [hwBar_eq] at hw_mem
  exact ⟨ψ, LBar, zBar, xBar, hψ, hL_ψ, hw_mem, hne⟩

private lemma forall_isParamRegularSubspace_iff_scdParamRegModulus_lt_top {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin (n + m)) → Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin (n + m))) (z : EuclideanSpace ℝ (Fin m)) :
    (∀ LStar ∈ adjointSCDeriv F p z, IsParamRegularSubspace LStar) ↔
      scdParamRegModulus F p z < ⊤ := by
  constructor
  · intro hreg
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    have hex : ∀ k : ℕ, ∃ (LStar : SubspacePlane m (n + m))
        (zStar : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n))
        (yStar : EuclideanSpace ℝ (Fin m)),
        LStar ∈ adjointSCDeriv F p z ∧
        (zStar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar, yStar))) ∈ LStar ∧
        ‖yStar‖ ≤ 1 ∧
        (k : ℝ) < ‖WithLp.toLp 2 (zStar, xStar)‖ := by
      intro k
      have hlt : ((k : ℝ≥0) : ℝ≥0∞) < scdParamRegModulus F p z := by
        rw [hnot]; exact ENNReal.coe_lt_top
      rw [scdParamRegModulus_def] at hlt
      obtain ⟨LStar, hlt1⟩ := lt_iSup_iff.1 hlt
      obtain ⟨hLStar, hlt2⟩ := lt_iSup_iff.1 hlt1
      rw [paramRegModulus_def] at hlt2
      obtain ⟨zStar, hlt3⟩ := lt_iSup_iff.1 hlt2
      obtain ⟨xStar, hlt4⟩ := lt_iSup_iff.1 hlt3
      obtain ⟨yStar, hlt5⟩ := lt_iSup_iff.1 hlt4
      obtain ⟨hmem, hlt6⟩ := lt_iSup_iff.1 hlt5
      obtain ⟨hy, hlt7⟩ := lt_iSup_iff.1 hlt6
      exact ⟨LStar, zStar, xStar, yStar, hLStar, hmem, hy, ENNReal.coe_lt_coe.1 hlt7⟩
    choose LStar zStar xStar yStar hLStar hmem hy hgt using hex
    have hunb : Tendsto (fun k ↦ ‖WithLp.toLp 2 (zStar k, xStar k)‖) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hgt k).le) tendsto_natCast_atTop_atTop
    obtain ⟨φ, LBar, zBar, xBar, hφ, hL_lim, hmemBar, hne⟩ :=
      exists_singular_subspace_of_unbounded LStar zStar xStar yStar hmem hy hunb
    have hLBar_mem : LBar ∈ adjointSCDeriv F p z := by
      have hseq : ∀ k, ((p, z), LStar (φ k)) ∈
          SetValuedMap.graph (Function.uncurry (adjointSCDeriv F)) :=
        fun k ↦ hLStar (φ k)
      have hlim : Tendsto (fun k ↦ ((p, z), LStar (φ k))) atTop (𝓝 ((p, z), LBar)) :=
        tendsto_const_nhds.prodMk_nhds hL_lim
      exact (isClosed_graph_adjointSCDeriv F).mem_of_tendsto hlim (Eventually.of_forall hseq)
    exact hne (hreg LBar hLBar_mem zBar xBar hmemBar)
  · intro hlt LStar hLStar zStar xStar hmem
    let M : ℝ≥0 := (scdParamRegModulus F p z).toNNReal
    have hM : (M : ℝ≥0∞) = scdParamRegModulus F p z := ENNReal.coe_toNNReal hlt.ne
    have hzero : ‖WithLp.toLp 2 (zStar, xStar)‖ = 0 := by
      by_contra hne0
      have hpos : 0 < ‖WithLp.toLp 2 (zStar, xStar)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)
      let c : ℝ := ((M : ℝ) + 1) / ‖WithLp.toLp 2 (zStar, xStar)‖
      have hc_pos : 0 < c := by positivity
      have hsmul_mem : (c • zStar, (euclideanProdEquiv n m).symm
          (WithLp.toLp 2 (c • xStar, (0 : EuclideanSpace ℝ (Fin m))))) ∈ LStar := by
        have h0 : WithLp.toLp 2 (c • xStar, (0 : EuclideanSpace ℝ (Fin m))) =
            c • WithLp.toLp 2 (xStar, (0 : EuclideanSpace ℝ (Fin m))) := by
          change WithLp.toLp 2 (c • xStar, (0 : EuclideanSpace ℝ (Fin m))) =
            WithLp.toLp 2 (c • xStar, c • (0 : EuclideanSpace ℝ (Fin m)))
          rw [smul_zero]
        have h1 : (c • zStar, (euclideanProdEquiv n m).symm
            (WithLp.toLp 2 (c • xStar, (0 : EuclideanSpace ℝ (Fin m))))) =
            c • (zStar, (euclideanProdEquiv n m).symm
              (WithLp.toLp 2 (xStar, (0 : EuclideanSpace ℝ (Fin m))))) := by
          refine Prod.ext rfl ?_
          change (euclideanProdEquiv n m).symm
              (WithLp.toLp 2 (c • xStar, (0 : EuclideanSpace ℝ (Fin m)))) =
            c • (euclideanProdEquiv n m).symm
              (WithLp.toLp 2 (xStar, (0 : EuclideanSpace ℝ (Fin m))))
          rw [h0, map_smul]
        rw [h1]
        exact smul_mem_subspacePlane LStar c hmem
      have hle := norm_le_scdParamRegModulus hLStar hsmul_mem (by simp)
      rw [← hM, ENNReal.coe_le_coe] at hle
      have hle_real : ‖WithLp.toLp 2 (c • zStar, c • xStar)‖ ≤ (M : ℝ) := hle
      have hnorm_smul : ‖WithLp.toLp 2 (c • zStar, c • xStar)‖ =
          c * ‖WithLp.toLp 2 (zStar, xStar)‖ := by
        have h1 : WithLp.toLp 2 (c • zStar, c • xStar) = c • WithLp.toLp 2 (zStar, xStar) := rfl
        rw [h1, norm_smul, Real.norm_of_nonneg hc_pos.le]
      rw [hnorm_smul] at hle_real
      have hc_mul : c * ‖WithLp.toLp 2 (zStar, xStar)‖ = (M : ℝ) + 1 :=
        div_mul_cancel₀ _ hpos.ne'
      linarith
    rw [norm_eq_zero] at hzero
    exact ⟨congrArg WithLp.fst hzero, congrArg WithLp.snd hzero⟩

/-- Equivalence between parametric SCD regularity `IsSCDParamRegularAt F p z` and finiteness of
the SCD regularity modulus `scdParamRegModulus F p z < ⊤`. -/
theorem isSCDParamRegularAt_iff_scdParamRegModulus_lt_top {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin (n + m)) → Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin (n + m))) (z : EuclideanSpace ℝ (Fin m)) :
    IsSCDParamRegularAt F p z ↔ HasSCDPropertyAt F p z ∧ scdParamRegModulus F p z < ⊤ := by
  rw [isSCDParamRegularAt_iff]
  exact and_congr_right fun _ ↦
    forall_isParamRegularSubspace_iff_scdParamRegModulus_lt_top F p z

/-- Outer semicontinuity of the SCD regularity modulus along `SetValuedMap.graph F`. -/
theorem limsup_scdParamRegModulus_le {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin (n + m)) → Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin (n + m))) (z : EuclideanSpace ℝ (Fin m)) :
    Filter.limsup (fun q : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin m) ↦
        scdParamRegModulus F q.1 q.2)
      (𝓝[SetValuedMap.graph F] (p, z)) ≤ scdParamRegModulus F p z := by
  classical
  by_cases htop : scdParamRegModulus F p z = ⊤
  · rw [htop]; exact le_top
  by_contra hnot
  rw [not_le] at hnot
  obtain ⟨γ, hγ1, hγ2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hnot
  have hfreq : ∃ᶠ q in 𝓝[SetValuedMap.graph F] (p, z),
      (γ : ℝ≥0∞) < scdParamRegModulus F q.1 q.2 := by
    by_contra hnf
    rw [not_frequently] at hnf
    exact not_le_of_gt hγ2 (sInf_le (hnf.mono fun _ ↦ not_lt.1))
  rw [frequently_nhdsWithin_iff] at hfreq
  have hex : ∀ k : ℕ, ∃ (q : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin m))
      (LStar : SubspacePlane m (n + m))
      (zStar : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n))
      (yStar : EuclideanSpace ℝ (Fin m)),
      dist q (p, z) < (1 : ℝ) / ((k : ℝ) + 1) ∧
      q ∈ SetValuedMap.graph F ∧
      LStar ∈ adjointSCDeriv F q.1 q.2 ∧
      (zStar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar, yStar))) ∈ LStar ∧
      ‖yStar‖ ≤ 1 ∧
      (γ : ℝ) < ‖WithLp.toLp 2 (zStar, xStar)‖ := by
    intro k
    have h1 := hfreq.and_eventually (Metric.ball_mem_nhds (p, z)
      (by positivity : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1)))
    obtain ⟨q, ⟨hq_gt, hq_F⟩, hq_ball⟩ := h1.exists
    rw [scdParamRegModulus_def] at hq_gt
    obtain ⟨LStar, hlt1⟩ := lt_iSup_iff.1 hq_gt
    obtain ⟨hLStar, hlt2⟩ := lt_iSup_iff.1 hlt1
    rw [paramRegModulus_def] at hlt2
    obtain ⟨zStar, hlt3⟩ := lt_iSup_iff.1 hlt2
    obtain ⟨xStar, hlt4⟩ := lt_iSup_iff.1 hlt3
    obtain ⟨yStar, hlt5⟩ := lt_iSup_iff.1 hlt4
    obtain ⟨hmem, hlt6⟩ := lt_iSup_iff.1 hlt5
    obtain ⟨hy, hlt7⟩ := lt_iSup_iff.1 hlt6
    exact ⟨q, LStar, zStar, xStar, yStar, Metric.mem_ball.1 hq_ball, hq_F, hLStar, hmem, hy,
      ENNReal.coe_lt_coe.1 hlt7⟩
  choose q LStar zStar xStar yStar hq_dist hq_F hLStar hmem hy hgt using hex
  have hq_lim : Tendsto q atTop (𝓝 (p, z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hq_dist k).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le
  by_cases hbdd : ∃ C : ℝ, ∀ k, ‖WithLp.toLp 2 (zStar k, xStar k)‖ ≤ C
  · rcases hbdd with ⟨C, hC⟩
    let w : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n + m)) :=
      fun k ↦ (zStar k, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar k, yStar k)))
    have hw_cb : ∀ k, w k ∈ Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n + m))) (C + 1) := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx_le : ‖xStar k‖ ≤ ‖WithLp.toLp 2 (zStar k, xStar k)‖ :=
        (le_max_right ‖zStar k‖ ‖xStar k‖).trans (norm_le_norm_withLp_prod' (zStar k) (xStar k))
      have h1 : ‖(euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar k, yStar k))‖ ≤ C + 1 := by
        rw [(euclideanProdEquiv n m).symm.norm_map]
        calc ‖WithLp.toLp 2 (xStar k, yStar k)‖
            ≤ ‖xStar k‖ + ‖yStar k‖ := norm_withLp_prod_le_add' (xStar k) (yStar k)
          _ ≤ ‖WithLp.toLp 2 (zStar k, xStar k)‖ + ‖yStar k‖ := add_le_add_left hx_le _
          _ ≤ C + 1 := add_le_add (hC k) (hy k)
      have hz_le : ‖zStar k‖ ≤ C + 1 :=
        ((le_max_left ‖zStar k‖ ‖xStar k‖).trans
          (norm_le_norm_withLp_prod' (zStar k) (xStar k))).trans ((hC k).trans (by linarith))
      exact max_le hz_le h1
    obtain ⟨LBar, _, φ₁, hφ₁, hL_lim⟩ :=
      isCompact_univ.tendsto_subseq (fun k ↦ mem_univ (LStar k))
    obtain ⟨wBar, _, φ₂, hφ₂, hw_lim⟩ :=
      (isCompact_closedBall
        (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n + m))) (C + 1)).tendsto_subseq
        (fun k ↦ hw_cb (φ₁ k))
    let ψ := φ₁ ∘ φ₂
    have hψ : StrictMono ψ := hφ₁.comp hφ₂
    have hL_ψ : Tendsto (LStar ∘ ψ) atTop (𝓝 LBar) := hL_lim.comp hφ₂.tendsto_atTop
    have hLBar_mem : LBar ∈ adjointSCDeriv F p z :=
      (isClosed_graph_adjointSCDeriv F).mem_of_tendsto
        ((hq_lim.comp hψ.tendsto_atTop).prodMk_nhds hL_ψ)
        (Eventually.of_forall fun k ↦ hLStar (ψ k))
    have hwBar_mem : wBar ∈ LBar :=
      mem_of_tendsto_of_mem hL_ψ (fun k ↦ hmem (ψ k)) hw_lim
    let zBar := wBar.1
    let xyBar := euclideanProdEquiv n m wBar.2
    let xBar := xyBar.fst
    let yBar := xyBar.snd
    have hyBar_norm : ‖yBar‖ ≤ 1 := by
      have hy_lim : Tendsto (fun k ↦ ‖yStar (ψ k)‖) atTop (𝓝 ‖yBar‖) := by
        have h1 : Tendsto (fun k ↦ (w (ψ k)).2) atTop (𝓝 wBar.2) :=
          (continuous_snd.tendsto wBar).comp hw_lim
        have h2 := ((euclideanProdEquiv n m).continuous.tendsto wBar.2).comp h1
        have h3 := (((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin m))).continuous.tendsto xyBar).comp h2).norm
        refine h3.congr fun k ↦ ?_
        change ‖(euclideanProdEquiv n m
          ((euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar (ψ k), yStar (ψ k))))).snd‖ =
          ‖yStar (ψ k)‖
        rw [euclideanProdEquiv_symm_mk_eq]
        rfl
      exact le_of_tendsto hy_lim (Eventually.of_forall fun k ↦ hy (ψ k))
    have hzx_norm : (γ : ℝ) ≤ ‖WithLp.toLp 2 (zBar, xBar)‖ := by
      have hzx_lim : Tendsto (fun k ↦ ‖WithLp.toLp 2 (zStar (ψ k), xStar (ψ k))‖)
          atTop (𝓝 ‖WithLp.toLp 2 (zBar, xBar)‖) := by
        have h1 : Tendsto (fun k ↦ (w (ψ k)).1) atTop (𝓝 zBar) :=
          (continuous_fst.tendsto wBar).comp hw_lim
        have h2 : Tendsto (fun k ↦ (w (ψ k)).2) atTop (𝓝 wBar.2) :=
          (continuous_snd.tendsto wBar).comp hw_lim
        have h3 := ((euclideanProdEquiv n m).continuous.tendsto wBar.2).comp h2
        have h4 := ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin m))).continuous.tendsto xyBar).comp h3
        have h5 := ((WithLp.prodContinuousLinearEquiv 2 ℝ
          (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))).symm.continuous.tendsto
          (zBar, xBar) |>.comp (h1.prodMk_nhds h4)).norm
        refine h5.congr fun k ↦ ?_
        change ‖WithLp.toLp 2 (zStar (ψ k), (euclideanProdEquiv n m
          ((euclideanProdEquiv n m).symm (WithLp.toLp 2 (xStar (ψ k), yStar (ψ k))))).fst)‖ =
          ‖WithLp.toLp 2 (zStar (ψ k), xStar (ψ k))‖
        rw [euclideanProdEquiv_symm_mk_eq]
        rfl
      exact ge_of_tendsto hzx_lim (Eventually.of_forall fun k ↦ (hgt (ψ k)).le)
    have hwBar_eq : wBar = (zBar, (euclideanProdEquiv n m).symm (WithLp.toLp 2 (xBar, yBar))) := by
      ext
      · rfl
      · have hxy_eq : xyBar = WithLp.toLp 2 (xBar, yBar) := rfl
        dsimp only [xyBar] at hxy_eq
        rw [← (euclideanProdEquiv n m).symm_apply_apply wBar.2, hxy_eq]
    rw [hwBar_eq] at hwBar_mem
    have hmod_le := norm_le_scdParamRegModulus hLBar_mem hwBar_mem hyBar_norm
    have hmod_lt : scdParamRegModulus F p z < (‖WithLp.toLp 2 (zBar, xBar)‖₊ : ℝ≥0∞) :=
      hγ1.trans_le (ENNReal.coe_le_coe.2 hzx_norm)
    exact (not_le_of_gt hmod_lt) hmod_le
  · push Not at hbdd
    choose φ hφ_gt using fun C : ℝ ↦ hbdd C
    let idx : ℕ → ℕ :=
      Nat.rec (φ 1)
        (fun k acc ↦ φ (max ((k + 2 : ℕ) : ℝ) (‖WithLp.toLp 2 (zStar acc, xStar acc)‖ + 1)))
    have hidx_gt : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) < ‖WithLp.toLp 2 (zStar (idx k), xStar (idx k))‖ := by
      intro k
      cases k with
      | zero => simpa [idx] using hφ_gt 1
      | succ k => exact (le_max_left _ _).trans_lt (hφ_gt _)
    have hidx_tendsto : Tendsto idx atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      let S := Finset.range (M + 1)
      have hSne : S.Nonempty := ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ M)⟩
      let B := S.sup' hSne (fun i ↦ ‖WithLp.toLp 2 (zStar i, xStar i)‖)
      obtain ⟨N, hN⟩ := exists_nat_ge B
      refine ⟨N, fun k hk ↦ Classical.byContradiction fun hlt ↦ ?_⟩
      have hk_mem : idx k ∈ S :=
        Finset.mem_range.2 ((Nat.lt_of_not_ge hlt).trans (Nat.lt_succ_self M))
      have hle_B : ‖WithLp.toLp 2 (zStar (idx k), xStar (idx k))‖ ≤ B :=
        Finset.le_sup' (fun i ↦ ‖WithLp.toLp 2 (zStar i, xStar i)‖) hk_mem
      have h1 : B < ((k + 1 : ℕ) : ℝ) :=
        hN.trans_lt (Nat.cast_lt.2 (Nat.lt_succ_of_le hk))
      linarith [hidx_gt k]
    have hunb_seq : Tendsto (fun k ↦ ‖WithLp.toLp 2 (zStar (idx k), xStar (idx k))‖) atTop atTop :=
      tendsto_atTop_mono
        (fun k ↦ le_trans (by exact_mod_cast Nat.le_succ k) (hidx_gt k).le)
        tendsto_natCast_atTop_atTop
    obtain ⟨ψ, LBar, zBar, xBar, hψ, hL_lim, hmemBar, hne⟩ :=
      exists_singular_subspace_of_unbounded (LStar ∘ idx) (zStar ∘ idx) (xStar ∘ idx)
        (yStar ∘ idx) (fun k ↦ hmem (idx k)) (fun k ↦ hy (idx k)) hunb_seq
    have hLBar_mem : LBar ∈ adjointSCDeriv F p z := by
      have hseq : ∀ k, ((q (idx (ψ k))), LStar (idx (ψ k))) ∈
          SetValuedMap.graph (Function.uncurry (adjointSCDeriv F)) :=
        fun k ↦ hLStar (idx (ψ k))
      have hlim : Tendsto (fun k ↦ (q (idx (ψ k)), LStar (idx (ψ k))))
          atTop (𝓝 ((p, z), LBar)) :=
        ((hq_lim.comp hidx_tendsto).comp hψ.tendsto_atTop).prodMk_nhds hL_lim
      exact (isClosed_graph_adjointSCDeriv F).mem_of_tendsto hlim (Eventually.of_forall hseq)
    have hreg := (forall_isParamRegularSubspace_iff_scdParamRegModulus_lt_top F p z).2
      (lt_top_iff_ne_top.2 htop)
    exact hne (hreg LBar hLBar_mem zBar xBar hmemBar)

end

end VariationalAnalysis

