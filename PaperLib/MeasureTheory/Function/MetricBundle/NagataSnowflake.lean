/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import PaperLib.MeasureTheory.Function.MetricBundle.SnowflakeEmbedding
public import PaperLib.Topology.Coarse.AssouadNagataDimension

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Snowflake Embeddings from Finite Assouad--Nagata Dimension

This module under standard Lean axioms proves the Naor--Silberman snowflake embedding theorem for
separable pseudometric spaces of finite Assouad--Nagata dimension, deduces that metric bundles
whose typical fiber is separable with finite Assouad--Nagata dimension are snowflake metric
bundles, establishes the sharpness of the separability hypothesis on the discrete power set of
$\mathbb{R}$, and provides the one-dimensional positive definite matrix witness
`Matrix.PosDefMatrix (Fin 1) ≃ᵢ ℝ`.

## Main definitions

- `PaperLib.Matrix.PosDefMatrix.finOneIsometryEquivReal`: explicit isometric identification
  $\mathrm{PD}_1 \simeq_i \mathbb{R}$.

## Main results

- `PaperLib.Metric.exists_isSnowflakeEmbedding_lp_two_of_hasAssouadNagataDimLE`: every separable
  pseudometric space with `Metric.HasAssouadNagataDimLE n X` admits an $\alpha$-snowflake
  embedding into $\ell^2(\mathbb{N}, \mathbb{R})$ for every $\alpha \in (0, 1)$.
- `PaperLib.Metric.exists_isSnowflakeEmbedding_lp_two_of_assouadNagataDim_lt_top`: finite-dimension
  corollary for `Metric.assouadNagataDim X < ⊤`.
- `PaperLib.MeasureTheory.MetricBundle.IsSnowflake.of_hasAssouadNagataDimLE`,
  `PaperLib.MeasureTheory.MetricBundle.IsSnowflake.of_assouadNagataDim_lt_top`: finite
  Assouad--Nagata dimension of a separable typical fiber implies `MetricBundle.IsSnowflake`.
- `PaperLib.MeasureTheory.assouadNagataDim_zero_and_not_isSnowflake_discrete_setReal`: sharpness
  witness showing that `Set ℝ` with the discrete `0`--`1` metric has Assouad--Nagata dimension `0`
  yet admits no snowflake embedding into $\ell^2(\mathbb{N}, \mathbb{R})$.
- `PaperLib.Matrix.PosDefMatrix.finOneIsometryEquivReal_apply`,
  `PaperLib.Matrix.PosDefMatrix.finOneIsometryEquivReal_symm_apply_val`,
  `PaperLib.Matrix.PosDefMatrix.assouadNagataDim_finOne`,
  `PaperLib.Matrix.PosDefMatrix.assouadNagataDim_finOne_lt_top`,
  `PaperLib.Matrix.PosDefMatrix.exists_isSnowflakeEmbedding_finOne`: API, finite-dimension, and
  snowflake results for $\mathrm{PD}_1$.

## References

- A. Naor and L. Silberman, *Poincaré inequalities, embeddings, and wild groups*,
  Compos. Math. **147** (2011), 1546–1572, doi:10.1112/s0010437x11005343.
- U. Lang and T. Schlichenmaier, *Nagata dimension, quasisymmetric embeddings, and Lipschitz
  extensions*, Int. Math. Res. Not. **2005**(58), 3625–3655,
  doi:10.48550/arxiv.math/0410048.
- P. Assouad, *Plongements lipschitziens dans $\mathbb{R}^n$*, Bull. Soc. Math. France **111**
  (1983), 429–448, doi:10.24033/bsmf.1997.
-/

public section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal

namespace PaperLib.Metric

open _root_.Metric

/-! ### Helper Lemmas for the Naor--Silberman Construction -/

section Helpers

/-- Linear isometric embedding `lp (fun _ : ι ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2` for any
countable index type `ι`. -/
private lemma exists_linearIsometry_lpTwo_of_countable {ι : Type*} [Countable ι] :
    Nonempty (lp (fun _ : ι ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  classical
  rcases Countable.exists_injective_nat ι with ⟨e, he⟩
  let extFun : lp (fun _ : ι ↦ ℝ) 2 → (ℕ → ℝ) := fun f n ↦
    if hn : ∃ i : ι, e i = n then f hn.choose else 0
  have hext_apply : ∀ (f : lp (fun _ : ι ↦ ℝ) 2) (i : ι), extFun f (e i) = f i := fun f i ↦ by
    have hex : ∃ j : ι, e j = e i := ⟨i, rfl⟩
    simp only [extFun, hex, ↓reduceDIte]
    rw [he hex.choose_spec]
  have hext_zero : ∀ (f : lp (fun _ : ι ↦ ℝ) 2) (n : ℕ), n ∉ Set.range e → extFun f n = 0 :=
    fun f n hn ↦ by
      simp only [extFun, Set.mem_range] at hn ⊢
      rw [dite_eq_right hn]
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hext_mem : ∀ f : lp (fun _ : ι ↦ ℝ) 2, Memℓp (extFun f) 2 := fun f ↦ by
    rw [memℓp_gen_iff h2pos]
    have hsum : Summable (fun i : ι ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal) :=
      (memℓp_gen_iff h2pos).mp f.2
    have hsub_eq : (fun n : Set.range e ↦ ‖extFun f n.1‖ ^ (2 : ℝ≥0∞).toReal) =
        (fun i : ι ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal) ∘ (Equiv.ofInjective e he).symm := by
      funext n
      rcases n with ⟨m, i, rfl⟩
      simp only [Function.comp_apply, Equiv.ofInjective_symm_apply, hext_apply]
    have hsum_sub : Summable (fun n : Set.range e ↦ ‖extFun f n.1‖ ^ (2 : ℝ≥0∞).toReal) := by
      rw [hsub_eq]
      exact hsum.comp_injective (Equiv.ofInjective e he).symm.injective
    have hind : Summable ((Set.range e).indicator fun n ↦ ‖extFun f n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (summable_subtype_iff_indicator (s := Set.range e)).mp hsum_sub
    refine hind.congr fun n ↦ ?_
    by_cases hn : n ∈ Set.range e
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn, hext_zero f n hn, norm_zero, Real.zero_rpow h2pos.ne']
  exact ⟨{
    toFun := fun f ↦ ⟨extFun f, hext_mem f⟩
    map_add' := fun f g ↦ by
      ext n
      by_cases hn : n ∈ Set.range e
      · rcases hn with ⟨i, rfl⟩
        simp only [lp.coeFn_add, Pi.add_apply, hext_apply]
      · simp only [lp.coeFn_add, Pi.add_apply, hext_zero _ n hn, add_zero]
    map_smul' := fun c f ↦ by
      ext n
      by_cases hn : n ∈ Set.range e
      · rcases hn with ⟨i, rfl⟩
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hext_apply]
      · simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          hext_zero _ n hn, mul_zero]
    norm_map' := fun f ↦ by
      rw [lp.norm_eq_tsum_rpow h2pos, lp.norm_eq_tsum_rpow h2pos]
      congr 1
      refine tsum_eq_tsum_of_ne_zero_bij (fun i ↦ e i.1) (fun _ _ h ↦ Subtype.ext (he h)) ?_ ?_
      · intro n hn
        have hmem : n ∈ Set.range e := by
          by_contra hnot
          apply hn
          change ‖extFun f n‖ ^ (2 : ℝ≥0∞).toReal = 0
          rw [hext_zero f n hnot, norm_zero, Real.zero_rpow h2pos.ne']
        rcases hmem with ⟨i, rfl⟩
        refine ⟨⟨i, ?_⟩, rfl⟩
        change ‖f i‖ ^ (2 : ℝ≥0∞).toReal ≠ 0
        intro hzero
        apply hn
        change ‖extFun f (e i)‖ ^ (2 : ℝ≥0∞).toReal = 0
        rwa [hext_apply]
      · intro ⟨i, _⟩
        change ‖extFun f (e i)‖ ^ (2 : ℝ≥0∞).toReal = ‖f i‖ ^ (2 : ℝ≥0∞).toReal
        rw [hext_apply] }⟩

/-- Splitting equivalence `Bool × ℕ ≃ ℤ` sending `(false, m) ↦ -m` and `(true, m) ↦ m + 1`. -/
private def boolProdNatEquivInt : Bool × ℕ ≃ ℤ where
  toFun
    | (false, m) => -(m : ℤ)
    | (true, m) => (m : ℤ) + 1
  invFun k := if 0 < k then (true, (k - 1).toNat) else (false, (-k).toNat)
  left_inv
    | (false, m) => by simp
    | (true, m) => by simp
  right_inv k := by
    by_cases hk : 0 < k
    · simp [hk]
    · simp [hk]; omega

/-- Dyadic two-sided geometric series bound for `∑_{k ∈ ℤ} ((2^k)^{α - 1} min(d, 2^k))^2`. -/
private lemma summable_and_tsum_le_dyadic_min {α d : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd : 0 < d) :
    Summable (fun k : ℤ ↦ (((2 : ℝ) ^ k) ^ (α - 1) * min d ((2 : ℝ) ^ k)) ^ 2) ∧
      ∑' k : ℤ, (((2 : ℝ) ^ k) ^ (α - 1) * min d ((2 : ℝ) ^ k)) ^ 2 ≤
        ((1 - (2 : ℝ) ^ (-(2 * α)))⁻¹ + (1 - (2 : ℝ) ^ (2 * (α - 1)))⁻¹) * d ^ (2 * α) := by
  let g : ℤ → ℝ := fun k ↦ (((2 : ℝ) ^ k) ^ (α - 1) * min d ((2 : ℝ) ^ k)) ^ 2
  let k₀ : ℤ := ⌊Real.logb 2 d⌋
  have h2gt1 : (1 : ℝ) < 2 := one_lt_two
  have h2pos : (0 : ℝ) < 2 := zero_lt_two
  have hk₀_le : (2 : ℝ) ^ k₀ ≤ d := by
    rw [← Real.rpow_intCast (2 : ℝ) k₀, ← Real.rpow_logb h2pos h2gt1.ne' hd]
    exact Real.rpow_le_rpow_of_exponent_le h2gt1.le (Int.floor_le (Real.logb 2 d))
  have hd_lt : d < (2 : ℝ) ^ (k₀ + 1) := by
    rw [← Real.rpow_intCast (2 : ℝ) (k₀ + 1), ← Real.rpow_logb h2pos h2gt1.ne' hd]
    push_cast
    exact Real.rpow_lt_rpow_of_exponent_lt h2gt1 (Int.lt_floor_add_one (Real.logb 2 d))
  let r₁ : ℝ := (2 : ℝ) ^ (-(2 * α))
  let r₂ : ℝ := (2 : ℝ) ^ (2 * (α - 1))
  have hr₁_nonneg : 0 ≤ r₁ := (Real.rpow_pos_of_pos h2pos _).le
  have hr₁_lt : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg h2gt1 (by linarith)
  have hr₂_nonneg : 0 ≤ r₂ := (Real.rpow_pos_of_pos h2pos _).le
  have hr₂_lt : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg h2gt1 (by linarith)
  have hleft : ∀ m : ℕ, g (k₀ + -(m : ℤ)) ≤ d ^ (2 * α) * r₁ ^ m := fun m ↦ by
    have hk_le : (2 : ℝ) ^ (k₀ + -(m : ℤ)) ≤ (2 : ℝ) ^ k₀ :=
      zpow_le_zpow_right₀ h2gt1.le (by omega)
    have hmin : min d ((2 : ℝ) ^ (k₀ + -(m : ℤ))) = (2 : ℝ) ^ (k₀ + -(m : ℤ)) :=
      min_eq_right (hk_le.trans hk₀_le)
    have hpos_k : 0 < (2 : ℝ) ^ (k₀ + -(m : ℤ)) := zpow_pos h2pos _
    have hpow_eq : g (k₀ + -(m : ℤ)) = ((2 : ℝ) ^ k₀) ^ (2 * α) * r₁ ^ m := by
      dsimp only [g, r₁]
      rw [hmin]
      have h1 : ((2 : ℝ) ^ (k₀ + -(m : ℤ))) ^ (α - 1) * (2 : ℝ) ^ (k₀ + -(m : ℤ)) =
          ((2 : ℝ) ^ (k₀ + -(m : ℤ))) ^ α := by
        conv_lhs => rhs; rw [← Real.rpow_one ((2 : ℝ) ^ (k₀ + -(m : ℤ)))]
        rw [← Real.rpow_add hpos_k]
        ring_nf
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hpos_k.le, Nat.cast_ofNat,
        show α * 2 = 2 * α by ring, zpow_add₀ h2pos.ne',
        Real.mul_rpow (zpow_pos h2pos k₀).le (zpow_pos h2pos _).le,
        zpow_neg, zpow_natCast, Real.inv_rpow (pow_nonneg h2pos.le m),
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul h2pos.le, ← Real.rpow_neg h2pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
      congr 2
      ring
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (zpow_pos h2pos k₀).le hk₀_le (by positivity))
      (pow_nonneg hr₁_nonneg m)
  have hright : ∀ m : ℕ, g (k₀ + ((m : ℤ) + 1)) ≤ d ^ (2 * α) * r₂ ^ m := fun m ↦ by
    have hk_ge : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ (k₀ + ((m : ℤ) + 1)) :=
      zpow_le_zpow_right₀ h2gt1.le (by omega)
    have hmin : min d ((2 : ℝ) ^ (k₀ + ((m : ℤ) + 1))) = d :=
      min_eq_left (hd_lt.le.trans hk_ge)
    have hpos_k : 0 < (2 : ℝ) ^ (k₀ + ((m : ℤ) + 1)) := zpow_pos h2pos _
    have hpow_eq : g (k₀ + ((m : ℤ) + 1)) =
        (((2 : ℝ) ^ (k₀ + 1)) ^ (2 * (α - 1)) * d ^ 2) * r₂ ^ m := by
      dsimp only [g, r₂]
      rw [hmin, mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ (k₀ + ((m : ℤ) + 1))) ^ (α - 1)) 2,
        ← Real.rpow_mul hpos_k.le, Nat.cast_ofNat, show (α - 1) * 2 = 2 * (α - 1) by ring,
        show k₀ + ((m : ℤ) + 1) = (k₀ + 1) + (m : ℤ) by ring,
        zpow_add₀ h2pos.ne', Real.mul_rpow (zpow_pos h2pos _).le (zpow_pos h2pos _).le,
        zpow_natCast, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul h2pos.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ (2 * (α - 1))) m, ← Real.rpow_mul h2pos.le]
      rw [show (m : ℝ) * (2 * (α - 1)) = 2 * (α - 1) * (m : ℝ) by ring]
      ring
    rw [hpow_eq]
    have hbase : ((2 : ℝ) ^ (k₀ + 1)) ^ (2 * (α - 1)) * d ^ 2 ≤ d ^ (2 * α) := by
      have h1 : ((2 : ℝ) ^ (k₀ + 1)) ^ (2 * (α - 1)) ≤ d ^ (2 * (α - 1)) :=
        Real.rpow_le_rpow_of_nonpos hd hd_lt.le (by linarith)
      calc ((2 : ℝ) ^ (k₀ + 1)) ^ (2 * (α - 1)) * d ^ 2
          ≤ d ^ (2 * (α - 1)) * d ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg d)
        _ = d ^ (2 * α) := by
            rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd, Nat.cast_ofNat]
            congr 1; ring
    exact mul_le_mul_of_nonneg_right hbase (pow_nonneg hr₂_nonneg m)
  have hsum_L : Summable (fun m : ℕ ↦ g (k₀ + -(m : ℤ))) :=
    ((summable_geometric_of_lt_one hr₁_nonneg hr₁_lt).mul_left (d ^ (2 * α))).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) hleft
  have hsum_R : Summable (fun m : ℕ ↦ g (k₀ + ((m : ℤ) + 1))) :=
    ((summable_geometric_of_lt_one hr₂_nonneg hr₂_lt).mul_left (d ^ (2 * α))).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) hright
  let e : Bool × ℕ ≃ ℤ := boolProdNatEquivInt.trans (Equiv.addLeft k₀)
  have hsum_branch : ∀ b : Bool, Summable (fun m : ℕ ↦ g (e (b, m))) := by
    rintro (_ | _)
    · exact hsum_L
    · exact hsum_R
  have hsum_e : Summable (fun p : Bool × ℕ ↦ g (e p)) := by
    rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
    exact ⟨hsum_branch, Summable.of_finite⟩
  have hsum_g : Summable g := e.summable_iff.mp hsum_e
  refine ⟨hsum_g, ?_⟩
  have htsum_eq : ∑' k : ℤ, g k =
      (∑' m : ℕ, g (k₀ + -(m : ℤ))) + (∑' m : ℕ, g (k₀ + ((m : ℤ) + 1))) := by
    rw [← e.tsum_eq g, hsum_e.tsum_prod' hsum_branch, tsum_fintype, Fintype.sum_bool, add_comm]
    rfl
  have hL_le : ∑' m : ℕ, g (k₀ + -(m : ℤ)) ≤ d ^ (2 * α) * (1 - r₁)⁻¹ := by
    calc ∑' m : ℕ, g (k₀ + -(m : ℤ))
        ≤ ∑' m : ℕ, d ^ (2 * α) * r₁ ^ m :=
          hsum_L.tsum_le_tsum hleft
            ((summable_geometric_of_lt_one hr₁_nonneg hr₁_lt).mul_left (d ^ (2 * α)))
      _ = d ^ (2 * α) * (1 - r₁)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr₁_nonneg hr₁_lt]
  have hR_le : ∑' m : ℕ, g (k₀ + ((m : ℤ) + 1)) ≤ d ^ (2 * α) * (1 - r₂)⁻¹ := by
    calc ∑' m : ℕ, g (k₀ + ((m : ℤ) + 1))
        ≤ ∑' m : ℕ, d ^ (2 * α) * r₂ ^ m :=
          hsum_R.tsum_le_tsum hright
            ((summable_geometric_of_lt_one hr₂_nonneg hr₂_lt).mul_left (d ^ (2 * α)))
      _ = d ^ (2 * α) * (1 - r₂)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr₂_nonneg hr₂_lt]
  rw [htsum_eq]
  linarith

/-- Truncated distance bump `x ↦ max 0 (2^k / 3 - infDist x U)`. -/
private noncomputable def dyadicBump {X : Type*} [PseudoMetricSpace X] (k : ℤ) (U : Set X)
    (x : X) : ℝ :=
  max 0 ((2 : ℝ) ^ k / 3 - _root_.Metric.infDist x U)

private lemma dyadicBump_nonneg {X : Type*} [PseudoMetricSpace X] (k : ℤ) (U : Set X) (x : X) :
    0 ≤ dyadicBump k U x :=
  le_max_left 0 _

private lemma dyadicBump_le {X : Type*} [PseudoMetricSpace X] (k : ℤ) (U : Set X) (x : X) :
    dyadicBump k U x ≤ (2 : ℝ) ^ k / 3 :=
  max_le (by positivity) (sub_le_self _ _root_.Metric.infDist_nonneg)

private lemma abs_dyadicBump_sub_le_min {X : Type*} [PseudoMetricSpace X] (k : ℤ) (U : Set X)
    (x y : X) :
    |dyadicBump k U x - dyadicBump k U y| ≤ min (dist x y) ((2 : ℝ) ^ k / 3) := by
  refine le_min ?_ ?_
  · have hlip : |_root_.Metric.infDist x U - _root_.Metric.infDist y U| ≤ dist x y := by
      have h := (_root_.Metric.lipschitz_infDist_pt U).dist_le_mul x y
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h
    have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
        simp [ha, hb, abs_le] <;>
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    calc |dyadicBump k U x - dyadicBump k U y|
        ≤ |((2 : ℝ) ^ k / 3 - _root_.Metric.infDist x U) -
            ((2 : ℝ) ^ k / 3 - _root_.Metric.infDist y U)| :=
          hmax _ _
      _ = |_root_.Metric.infDist x U - _root_.Metric.infDist y U| := by
          rw [show ((2 : ℝ) ^ k / 3 - _root_.Metric.infDist x U) -
              ((2 : ℝ) ^ k / 3 - _root_.Metric.infDist y U) =
            -(_root_.Metric.infDist x U - _root_.Metric.infDist y U) by ring, abs_neg]
      _ ≤ dist x y := hlip
  · rw [abs_le]
    exact ⟨by linarith [dyadicBump_nonneg k U x, dyadicBump_le k U y],
      by linarith [dyadicBump_nonneg k U y, dyadicBump_le k U x]⟩

private lemma dyadicBump_eq_of_mem {X : Type*} [PseudoMetricSpace X] (k : ℤ) {U : Set X} {x : X}
    (hx : x ∈ U) : dyadicBump k U x = (2 : ℝ) ^ k / 3 := by
  dsimp only [dyadicBump]
  rw [_root_.Metric.infDist_zero_of_mem hx, sub_zero]
  exact max_eq_right (by positivity)

private lemma dyadicBump_eq_zero_of_forall_le_dist {X : Type*} [PseudoMetricSpace X] (k : ℤ)
    {U : Set X} (hUne : U.Nonempty) {y : X} (hy : ∀ u ∈ U, (2 : ℝ) ^ k / 3 ≤ dist y u) :
    dyadicBump k U y = 0 := by
  dsimp only [dyadicBump]
  have hinf : (2 : ℝ) ^ k / 3 ≤ _root_.Metric.infDist y U := (_root_.Metric.le_infDist hUne).mpr hy
  exact max_eq_left (sub_nonpos.mpr hinf)

/-- In a separable pseudometric space, the nonempty members of any `r`-disjoint family (`r > 0`)
form a countable set. -/
private lemma countable_nonempty_of_isScaleDisjointFamily {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] {r : ℝ} (hr : 0 < r) {𝒰 : Set (Set X)}
    (hsep : IsScaleDisjointFamily r 𝒰) : Countable {U ∈ 𝒰 | U.Nonempty} := by
  choose pt hpt using fun U : {U ∈ 𝒰 | U.Nonempty} ↦ U.2.2
  have hpair :
      Pairwise (Disjoint on fun U : {U ∈ 𝒰 | U.Nonempty} ↦
        _root_.Metric.ball (pt U) (r / 3)) := by
    intro U V hUV
    change Disjoint (_root_.Metric.ball (pt U) (r / 3)) (_root_.Metric.ball (pt V) (r / 3))
    rw [Set.disjoint_left]
    intro z hzU hzV
    rw [_root_.Metric.mem_ball] at hzU hzV
    have hgt : r < dist (pt U) (pt V) :=
      hsep U.2.1 V.2.1 (fun h ↦ hUV (Subtype.ext h)) (pt U) (hpt U) (pt V) (hpt V)
    have htri : dist (pt U) (pt V) < r / 3 + r / 3 :=
      (dist_triangle (pt U) z (pt V)).trans_lt (by
        rw [dist_comm (pt U) z]
        exact add_lt_add hzU hzV)
    linarith
  exact hpair.countable_of_isOpen_disjoint (fun _ ↦ _root_.Metric.isOpen_ball)
    (fun U ↦ ⟨pt U, _root_.Metric.mem_ball_self (by positivity)⟩)

/-- For a `2^k`-disjoint family, at most one nonempty member has strictly positive `dyadicBump` at
a given point `z`. -/
private lemma dyadicBump_unique_pos_of_isScaleDisjointFamily {X : Type*} [PseudoMetricSpace X]
    {k : ℤ} {𝒰 : Set (Set X)} (hsep : IsScaleDisjointFamily ((2 : ℝ) ^ k) 𝒰) (z : X)
    {U V : {U ∈ 𝒰 | U.Nonempty}} (hU : 0 < dyadicBump k U.1 z) (hV : 0 < dyadicBump k V.1 z) :
    U = V := by
  have hinfU : _root_.Metric.infDist z U.1 < (2 : ℝ) ^ k / 3 := by
    dsimp only [dyadicBump] at hU
    rcases lt_max_iff.mp hU with h0 | hlt
    · exact False.elim (lt_irrefl 0 h0)
    · linarith
  have hinfV : _root_.Metric.infDist z V.1 < (2 : ℝ) ^ k / 3 := by
    dsimp only [dyadicBump] at hV
    rcases lt_max_iff.mp hV with h0 | hlt
    · exact False.elim (lt_irrefl 0 h0)
    · linarith
  obtain ⟨u, huU, hzu⟩ := (_root_.Metric.infDist_lt_iff U.2.2).mp hinfU
  obtain ⟨v, hvV, hzv⟩ := (_root_.Metric.infDist_lt_iff V.2.2).mp hinfV
  have huv : dist u v ≤ (2 : ℝ) ^ k := by
    have htri : dist u v ≤ dist z u + dist z v := by
      rw [← dist_comm u z]; exact dist_triangle u z v
    linarith [zpow_pos (zero_lt_two (α := ℝ)) k]
  exact Subtype.ext (hsep.eq_of_dist_le U.2.1 V.2.1 huU hvV huv)

/-- Single-layer summability and 2-term upper bound for `dyadicBump` differences across a
`2^k`-disjoint color class. -/
private lemma summable_and_tsum_le_dyadicBump_layer {X : Type*} [PseudoMetricSpace X]
    {α : ℝ} {k : ℤ} {𝒰 : Set (Set X)} (hsep : IsScaleDisjointFamily ((2 : ℝ) ^ k) 𝒰)
    (x y : X) :
    let f : {U ∈ 𝒰 | U.Nonempty} → ℝ := fun U ↦
      (((2 : ℝ) ^ k) ^ (α - 1) * (dyadicBump k U.1 x - dyadicBump k U.1 y)) ^ 2
    Summable f ∧
      ∑' U : {U ∈ 𝒰 | U.Nonempty}, f U ≤
        2 * (((2 : ℝ) ^ k) ^ (α - 1) * min (dist x y) ((2 : ℝ) ^ k)) ^ 2 := by
  classical
  intro f
  let F₁ : Finset {U ∈ 𝒰 | U.Nonempty} :=
    if hx : ∃ U : {U ∈ 𝒰 | U.Nonempty}, 0 < dyadicBump k U.1 x then {hx.choose} else ∅
  let F₂ : Finset {U ∈ 𝒰 | U.Nonempty} :=
    if hy : ∃ U : {U ∈ 𝒰 | U.Nonempty}, 0 < dyadicBump k U.1 y then {hy.choose} else ∅
  let F : Finset {U ∈ 𝒰 | U.Nonempty} := F₁ ∪ F₂
  have hF_card : F.card ≤ 2 := by
    have h1 : F₁.card ≤ 1 := by
      by_cases hx : ∃ U : {U ∈ 𝒰 | U.Nonempty}, 0 < dyadicBump k U.1 x <;> simp [F₁, hx]
    have h2 : F₂.card ≤ 1 := by
      by_cases hy : ∃ U : {U ∈ 𝒰 | U.Nonempty}, 0 < dyadicBump k U.1 y <;> simp [F₂, hy]
    exact (Finset.card_union_le F₁ F₂).trans (by omega)
  have hsupp : ∀ U : {U ∈ 𝒰 | U.Nonempty}, U ∉ F → f U = 0 := fun U hUF ↦ by
    have hUx : dyadicBump k U.1 x = 0 := by
      by_contra hne
      have hpos : 0 < dyadicBump k U.1 x :=
        lt_of_le_of_ne (dyadicBump_nonneg k U.1 x) (Ne.symm hne)
      have hex : ∃ V : {U ∈ 𝒰 | U.Nonempty}, 0 < dyadicBump k V.1 x := ⟨U, hpos⟩
      have heq : U = hex.choose :=
        dyadicBump_unique_pos_of_isScaleDisjointFamily hsep x hpos hex.choose_spec
      exact hUF (Finset.mem_union_left F₂ (by simp [F₁, hex, heq]))
    have hUy : dyadicBump k U.1 y = 0 := by
      by_contra hne
      have hpos : 0 < dyadicBump k U.1 y :=
        lt_of_le_of_ne (dyadicBump_nonneg k U.1 y) (Ne.symm hne)
      have hex : ∃ V : {U ∈ 𝒰 | U.Nonempty}, 0 < dyadicBump k V.1 y := ⟨U, hpos⟩
      have heq : U = hex.choose :=
        dyadicBump_unique_pos_of_isScaleDisjointFamily hsep y hpos hex.choose_spec
      exact hUF (Finset.mem_union_right F₁ (by simp [F₂, hex, heq]))
    simp [f, hUx, hUy]
  have hterm : ∀ U : {U ∈ 𝒰 | U.Nonempty},
      f U ≤ (((2 : ℝ) ^ k) ^ (α - 1) * min (dist x y) ((2 : ℝ) ^ k)) ^ 2 := fun U ↦ by
    have h2k : 0 < (2 : ℝ) ^ k := zpow_pos (zero_lt_two (α := ℝ)) k
    have habs : |((2 : ℝ) ^ k) ^ (α - 1) * (dyadicBump k U.1 x - dyadicBump k U.1 y)| ≤
        ((2 : ℝ) ^ k) ^ (α - 1) * min (dist x y) ((2 : ℝ) ^ k) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h2k _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos h2k _).le
      exact (abs_dyadicBump_sub_le_min k U.1 x y).trans
        (min_le_min_left (dist x y) (by linarith))
    change (((2 : ℝ) ^ k) ^ (α - 1) * (dyadicBump k U.1 x - dyadicBump k U.1 y)) ^ 2 ≤ _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp]
  calc ∑ U ∈ F, f U
      ≤ ∑ _U ∈ F, (((2 : ℝ) ^ k) ^ (α - 1) * min (dist x y) ((2 : ℝ) ^ k)) ^ 2 :=
        Finset.sum_le_sum fun U _ ↦ hterm U
    _ = (F.card : ℝ) * (((2 : ℝ) ^ k) ^ (α - 1) * min (dist x y) ((2 : ℝ) ^ k)) ^ 2 := by simp
    _ ≤ 2 * (((2 : ℝ) ^ k) ^ (α - 1) * min (dist x y) ((2 : ℝ) ^ k)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hF_card) (sq_nonneg _)

end Helpers

/-! ### Naor--Silberman Snowflake Embedding Theorem -/

section NaorSilberman

/-- **Naor--Silberman snowflake embedding theorem**: every separable pseudometric space `X` of
Assouad--Nagata dimension at most `n` admits an $\alpha$-snowflake embedding into
$\ell^2(\mathbb{N}, \mathbb{R})$ for every $\alpha \in (0, 1)$. -/
theorem exists_isSnowflakeEmbedding_lp_two_of_hasAssouadNagataDimLE
    {X : Type*} [PseudoMetricSpace X] [SeparableSpace X] {n : ℕ}
    (hX : HasAssouadNagataDimLE n X) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ h : X → lp (fun _ : ℕ ↦ ℝ) 2, IsSnowflakeEmbedding α h := by
  classical
  by_cases hemp : IsEmpty X
  · exact ⟨fun x ↦ IsEmpty.elim hemp x,
      hα0, hα1.le, 1, 1, zero_lt_one, le_rfl, fun x ↦ IsEmpty.elim hemp x⟩
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hemp
  obtain ⟨c₀, hc₀, hcol⟩ := hasAssouadNagataDimLE_iff_coloring.mp hX
  let C : ℝ := max c₀ 1
  have hC1 : 1 ≤ C := le_max_right c₀ 1
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have h2pos : (0 : ℝ) < 2 := zero_lt_two
  choose 𝒰 h𝒰₀ using fun k : ℤ ↦ hcol ((2 : ℝ) ^ k) (zpow_pos h2pos k)
  have h𝒰 : ∀ k : ℤ, HasMetricColoring ((2 : ℝ) ^ k) (C * (2 : ℝ) ^ k) n (𝒰 k) := fun k ↦
    (h𝒰₀ k).mono_bound (mul_le_mul_of_nonneg_right (le_max_left c₀ 1) (zpow_pos h2pos k).le)
  let 𝒩 : ℤ → Fin (n + 1) → Set (Set X) := fun k i ↦ {U ∈ 𝒰 k i | U.Nonempty}
  let ι : Type _ := Σ p : ℤ × Fin (n + 1), 𝒩 p.1 p.2
  have : ∀ p : ℤ × Fin (n + 1), Countable (𝒩 p.1 p.2) := fun p ↦
    countable_nonempty_of_isScaleDisjointFamily (zpow_pos h2pos p.1) ((h𝒰 p.1).2.1 p.2)
  have hι_cnt : Countable ι := inferInstance
  let diffCoord : X → X → ι → ℝ := fun x y q ↦
    ((2 : ℝ) ^ q.1.1) ^ (α - 1) * (dyadicBump q.1.1 q.2.1 x - dyadicBump q.1.1 q.2.1 y)
  let B : ℝ := (1 - (2 : ℝ) ^ (-(2 * α)))⁻¹ + (1 - (2 : ℝ) ^ (2 * (α - 1)))⁻¹
  have hB_pos : 0 < B := by
    have h1 : (2 : ℝ) ^ (-(2 * α)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have h2 : (2 : ℝ) ^ (2 * (α - 1)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hp1 : 0 < (1 - (2 : ℝ) ^ (-(2 * α)))⁻¹ := inv_pos.mpr (sub_pos.mpr h1)
    have hp2 : 0 < (1 - (2 : ℝ) ^ (2 * (α - 1)))⁻¹ := inv_pos.mpr (sub_pos.mpr h2)
    linarith
  let C_sq : ℝ := 2 * ((n : ℝ) + 1) * B
  have hC_sq_pos : 0 < C_sq := by positivity
  have hupper : ∀ x y : X, Summable (fun q : ι ↦ (diffCoord x y q) ^ 2) ∧
      ∑' q : ι, (diffCoord x y q) ^ 2 ≤ C_sq * dist x y ^ (2 * α) := fun x y ↦ by
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
    · have hzero : ∀ q : ι, (diffCoord x y q) ^ 2 = 0 := fun q ↦ by
        have hle := abs_dyadicBump_sub_le_min q.1.1 q.2.1 x y
        rw [← hd0] at hle
        have habs0 : |dyadicBump q.1.1 q.2.1 x - dyadicBump q.1.1 q.2.1 y| = 0 :=
          le_antisymm (hle.trans (min_le_left 0 _)) (abs_nonneg _)
        dsimp only [diffCoord]
        rw [abs_eq_zero.mp habs0, mul_zero, zero_pow two_ne_zero]
      simp only [hzero, summable_zero, tsum_zero, true_and]
      positivity
    · let M : ℤ → ℝ := fun k ↦ (((2 : ℝ) ^ k) ^ (α - 1) * min (dist x y) ((2 : ℝ) ^ k)) ^ 2
      have hM_dyadic := summable_and_tsum_le_dyadic_min hα0 hα1 hdpos
      have hinner : ∀ p : ℤ × Fin (n + 1),
          Summable (fun U : 𝒩 p.1 p.2 ↦ (diffCoord x y ⟨p, U⟩) ^ 2) ∧
            ∑' U : 𝒩 p.1 p.2, (diffCoord x y ⟨p, U⟩) ^ 2 ≤ 2 * M p.1 := fun ⟨k, i⟩ ↦
        summable_and_tsum_le_dyadicBump_layer ((h𝒰 k).2.1 i) x y
      have houter_bound : Summable (fun p : ℤ × Fin (n + 1) ↦ 2 * M p.1) := by
        rw [summable_prod_of_nonneg (fun _ ↦ mul_nonneg zero_le_two (sq_nonneg _))]
        refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        exact (hM_dyadic.1.mul_left 2).mul_left ((n : ℝ) + 1)
      have houter : Summable (fun p : ℤ × Fin (n + 1) ↦
          ∑' U : 𝒩 p.1 p.2, (diffCoord x y ⟨p, U⟩) ^ 2) :=
        houter_bound.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
          (fun p ↦ (hinner p).2)
      have hsum_all : Summable (fun q : ι ↦ (diffCoord x y q) ^ 2) :=
        (summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun p ↦ (hinner p).1, houter⟩
      refine ⟨hsum_all, ?_⟩
      rw [hsum_all.tsum_sigma' (fun p ↦ (hinner p).1)]
      calc ∑' p : ℤ × Fin (n + 1), ∑' U : 𝒩 p.1 p.2, (diffCoord x y ⟨p, U⟩) ^ 2
          ≤ ∑' p : ℤ × Fin (n + 1), 2 * M p.1 :=
            houter.tsum_le_tsum (fun p ↦ (hinner p).2) houter_bound
        _ = ∑' k : ℤ, ∑' _i : Fin (n + 1), 2 * M k :=
            houter_bound.tsum_prod' fun _ ↦ Summable.of_finite
        _ = ((n : ℝ) + 1) * (2 * ∑' k : ℤ, M k) := by
            simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_add, Nat.cast_one, tsum_mul_left]
        _ ≤ ((n : ℝ) + 1) * (2 * (B * dist x y ^ (2 * α))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hM_dyadic.2 zero_le_two) (by positivity)
        _ = C_sq * dist x y ^ (2 * α) := by dsimp only [C_sq]; ring
  have h2toReal : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hΦ_mem : ∀ x : X, Memℓp (diffCoord x x₀) 2 := fun x ↦ by
    rw [memℓp_gen_iff h2toReal]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (hupper x x₀).1
  let Φ : X → lp (fun _ : ι ↦ ℝ) 2 := fun x ↦ ⟨diffCoord x x₀, hΦ_mem x⟩
  have hΦ_sub : ∀ (x y : X) (q : ι), (Φ x - Φ y) q = diffCoord x y q := fun x y q ↦ by
    change diffCoord x x₀ q - diffCoord y x₀ q = diffCoord x y q
    dsimp only [diffCoord]
    ring
  let c_low : ℝ := (1 / 3 : ℝ) * (4 * C) ^ (-α)
  have hc_low_pos : 0 < c_low := by positivity
  let C_hi : ℝ := max c_low √C_sq
  have hΦ_snow : IsSnowflakeEmbedding α Φ := by
    refine ⟨hα0, hα1.le, c_low, C_hi, hc_low_pos, le_max_left _ _, fun x y ↦ ⟨?_, ?_⟩⟩
    · rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
      · rw [← hd0, Real.zero_rpow hα0.ne', mul_zero]
        exact dist_nonneg
      · let d : ℝ := dist x y
        let k : ℤ := ⌈Real.logb 2 (d / (2 * C))⌉ - 1
        have hpos_arg : 0 < d / (2 * C) := by positivity
        have hk_lt : (k : ℝ) < Real.logb 2 (d / (2 * C)) := by
          dsimp only [k]; push_cast
          linarith [Int.ceil_lt_add_one (Real.logb 2 (d / (2 * C)))]
        have hk_ge : Real.logb 2 (d / (2 * C)) ≤ (k : ℝ) + 1 := by
          dsimp only [k]; push_cast
          linarith [Int.le_ceil (Real.logb 2 (d / (2 * C)))]
        have h2k_lt : C * (2 : ℝ) ^ k < d / 2 := by
          have h1 : (2 : ℝ) ^ k < d / (2 * C) := by
            rw [← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_logb h2pos one_lt_two.ne' hpos_arg]
            exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hk_lt
          have h2 := mul_lt_mul_of_pos_left h1 hCpos
          rwa [show C * (d / (2 * C)) = d / 2 by field_simp [hCpos.ne']] at h2
        have hd_le_2k : d / (4 * C) ≤ (2 : ℝ) ^ k := by
          have h1 : d / (2 * C) ≤ (2 : ℝ) ^ (k + 1) := by
            rw [← Real.rpow_intCast (2 : ℝ) (k + 1),
              ← Real.rpow_logb h2pos one_lt_two.ne' hpos_arg]
            push_cast
            exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le hk_ge
          rw [zpow_add_one₀ two_ne_zero] at h1
          have hdiv : d / (4 * C) = (d / (2 * C)) / 2 := by ring
          linarith
        obtain ⟨U, hU_union, hxU⟩ := (h𝒰 k).2.2 x
        rcases mem_iUnion.mp hU_union with ⟨i, hUi⟩
        let U' : 𝒩 k i := ⟨U, hUi, ⟨x, hxU⟩⟩
        let q : ι := ⟨(k, i), U'⟩
        have hbx : dyadicBump k U x = (2 : ℝ) ^ k / 3 := dyadicBump_eq_of_mem k hxU
        have hby : dyadicBump k U y = 0 := by
          refine dyadicBump_eq_zero_of_forall_le_dist k ⟨x, hxU⟩ fun u huU ↦ ?_
          have hxu : dist x u ≤ C * (2 : ℝ) ^ k := (h𝒰 k).1 i U hUi x hxU u huU
          have htri : d ≤ dist x u + dist y u := by
            dsimp only [d]; rw [dist_comm y u]; exact dist_triangle x u y
          have h1C : (2 : ℝ) ^ k ≤ C * (2 : ℝ) ^ k :=
            le_mul_of_one_le_left (zpow_pos h2pos k).le hC1
          linarith [zpow_pos h2pos k]
        have hcoord : |diffCoord x y q| = (1 / 3 : ℝ) * ((2 : ℝ) ^ k) ^ α := by
          dsimp only [diffCoord, q, U']
          rw [hbx, hby, sub_zero, abs_of_pos (by positivity)]
          calc ((2 : ℝ) ^ k) ^ (α - 1) * ((2 : ℝ) ^ k / 3)
              = (1 / 3 : ℝ) * (((2 : ℝ) ^ k) ^ (α - 1) * ((2 : ℝ) ^ k) ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = (1 / 3 : ℝ) * ((2 : ℝ) ^ k) ^ α := by
                rw [← Real.rpow_add (zpow_pos h2pos k)]; ring_nf
        have hnorm_ge : |diffCoord x y q| ≤ dist (Φ x) (Φ y) := by
          rw [dist_eq_norm, ← hΦ_sub x y q, ← Real.norm_eq_abs]
          exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (Φ x - Φ y) q
        have hrpow_le : c_low * d ^ α ≤ (1 / 3 : ℝ) * ((2 : ℝ) ^ k) ^ α := by
          have hpow : (d / (4 * C)) ^ α ≤ ((2 : ℝ) ^ k) ^ α :=
            Real.rpow_le_rpow (by positivity) hd_le_2k hα0.le
          have hdiv : (d / (4 * C)) ^ α = (4 * C) ^ (-α) * d ^ α := by
            rw [div_eq_mul_inv, Real.mul_rpow hdpos.le (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
          dsimp only [c_low]
          rw [mul_assoc, ← hdiv]
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
        exact (hrpow_le.trans_eq hcoord.symm).trans hnorm_ge
    · have hnorm_sq : dist (Φ x) (Φ y) = √(∑' q : ι, (diffCoord x y q) ^ 2) := by
        rw [dist_eq_norm, lp.norm_eq_tsum_rpow h2toReal, Real.sqrt_eq_rpow]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, hΦ_sub, Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq]
      calc √(∑' q : ι, (diffCoord x y q) ^ 2)
          ≤ √(C_sq * dist x y ^ (2 * α)) := Real.sqrt_le_sqrt (hupper x y).2
        _ = √C_sq * dist x y ^ α := by
            rw [Real.sqrt_mul hC_sq_pos.le,
              show dist x y ^ (2 * α) = (dist x y ^ α) ^ 2 by
                rw [mul_comm, Real.rpow_mul dist_nonneg, Real.rpow_two],
              Real.sqrt_sq (Real.rpow_nonneg dist_nonneg α)]
        _ ≤ C_hi * dist x y ^ α :=
            mul_le_mul_of_nonneg_right (le_max_right c_low √C_sq)
              (Real.rpow_nonneg dist_nonneg α)
  obtain ⟨emb⟩ := exists_linearIsometry_lpTwo_of_countable (ι := ι)
  exact ⟨emb ∘ Φ, hΦ_snow.comp_isometry_left emb.isometry⟩

/-- Every separable pseudometric space `X` with finite Assouad--Nagata dimension
(`Metric.assouadNagataDim X < ⊤`) admits an $\alpha$-snowflake embedding into
$\ell^2(\mathbb{N}, \mathbb{R})$ for every $\alpha \in (0, 1)$. -/
theorem exists_isSnowflakeEmbedding_lp_two_of_assouadNagataDim_lt_top
    {X : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    (hX : assouadNagataDim X < ⊤) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ h : X → lp (fun _ : ℕ ↦ ℝ) 2, IsSnowflakeEmbedding α h := by
  have hne : ¬ assouadNagataDim X = ⊤ := hX.ne
  rw [assouadNagataDim_eq_top_iff] at hne
  push Not at hne
  obtain ⟨n, hn⟩ := hne
  exact exists_isSnowflakeEmbedding_lp_two_of_hasAssouadNagataDimLE hn hα.1 hα.2

end NaorSilberman

end PaperLib.Metric

/-! ### Snowflake Metric Bundles from Finite Assouad--Nagata Dimension -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section SnowflakeBundleNagata

variable {Ω E X : Type*} [TopologicalSpace Ω] [TopologicalSpace E] [MetricSpace X]

/-- Any metric bundle whose typical fiber `X` is separable and satisfies
`Metric.HasAssouadNagataDimLE n X` is a snowflake metric bundle. -/
theorem MetricBundle.IsSnowflake.of_hasAssouadNagataDimLE [SeparableSpace X] {n : ℕ}
    (B : MetricBundle Ω E X) (hX : _root_.Metric.HasAssouadNagataDimLE n X) :
    B.IsSnowflake := by
  obtain ⟨h, hh⟩ := PaperLib.Metric.exists_isSnowflakeEmbedding_lp_two_of_hasAssouadNagataDimLE
    hX (α := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨1 / 2, h, hh⟩

/-- Any metric bundle whose typical fiber `X` is separable and has finite Assouad--Nagata
dimension (`Metric.assouadNagataDim X < ⊤`) is a snowflake metric bundle. -/
theorem MetricBundle.IsSnowflake.of_assouadNagataDim_lt_top [SeparableSpace X]
    (B : MetricBundle Ω E X) (hX : _root_.Metric.assouadNagataDim X < ⊤) :
    B.IsSnowflake := by
  obtain ⟨h, hh⟩ := PaperLib.Metric.exists_isSnowflakeEmbedding_lp_two_of_assouadNagataDim_lt_top
    hX (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨1 / 2, h, hh⟩

/-- Sharpness witness for the separability hypothesis in Naor--Silberman's theorem: equipped with
the discrete `0`--`1` metric, `Set ℝ` has Assouad--Nagata dimension `0` yet admits no
$\alpha$-snowflake embedding into $\ell^2(\mathbb{N}, \mathbb{R})$ for any $\alpha \in \mathbb{R}$.
-/
theorem assouadNagataDim_zero_and_not_isSnowflake_discrete_setReal :
    let _ : MetricSpace (Set ℝ) := discreteZeroOneMetricSpace (Set ℝ)
    _root_.Metric.assouadNagataDim (Set ℝ) = 0 ∧
      ¬ ∃ (α : ℝ) (h : Set ℝ → lp (fun _ : ℕ ↦ ℝ) 2), PaperLib.Metric.IsSnowflakeEmbedding α h := by
  intro mSet
  refine ⟨?_, ?_⟩
  · have : IsUltrametricDist (Set ℝ) :=
      ⟨fun a b c ↦ by
        change (@ite ℝ (a = c) (Classical.propDecidable _) 0 1) ≤
          max (@ite ℝ (a = b) (Classical.propDecidable _) 0 1)
            (@ite ℝ (b = c) (Classical.propDecidable _) 0 1)
        split_ifs <;> simp_all⟩
    exact _root_.Metric.assouadNagataDim_of_isUltrametricDist
  · simpa only [← MetricBundle.isSnowflake_iff (MetricBundle.trivial ℝ (Set ℝ))] using
      not_isSnowflake_trivial_real_discrete_setReal

end SnowflakeBundleNagata

end PaperLib.MeasureTheory

/-! ### Unconditional One-Dimensional Positive Definite Matrix Witness -/

namespace PaperLib.Matrix.PosDefMatrix

open _root_.Matrix _root_.Matrix.PosDefMatrix

/-- Explicit isometric equivalence `PosDefMatrix (Fin 1) ≃ᵢ ℝ` sending a `1 × 1` positive definite
matrix `P` to `Real.log (P 0 0)`. -/
@[expose] noncomputable def finOneIsometryEquivReal : PosDefMatrix (Fin 1) ≃ᵢ ℝ where
  toFun P := Real.log ((P : _root_.Matrix (Fin 1) (Fin 1) ℝ) 0 0)
  invFun t := ⟨_root_.Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp t),
    _root_.Matrix.PosDef.diagonal fun _ ↦ Real.exp_pos t⟩
  left_inv P := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [_root_.Matrix.diagonal_apply_eq, Real.exp_log P.prop.diag_pos]
  right_inv t := by
    simp only [_root_.Matrix.diagonal_apply_eq, Real.log_exp]
  isometry_toFun := Isometry.of_dist_eq fun P Q ↦ by
    let p : ℝ := (P : _root_.Matrix (Fin 1) (Fin 1) ℝ) 0 0
    let q : ℝ := (Q : _root_.Matrix (Fin 1) (Fin 1) ℝ) 0 0
    have hp : 0 < p := P.prop.diag_pos
    have hq : 0 < q := Q.prop.diag_pos
    let A : _root_.Matrix (Fin 1) (Fin 1) ℝ := _root_.Matrix.diagonal (fun _ : Fin 1 ↦ (√p)⁻¹)
    have hA : IsUnit A := by
      rw [_root_.Matrix.isUnit_iff_isUnit_det, _root_.Matrix.det_diagonal, Fin.prod_univ_one]
      exact (inv_ne_zero (Real.sqrt_pos.mpr hp).ne').isUnit
    have hcongrP : congr A hA P = 1 := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [coe_congr, coe_one, A, _root_.Matrix.mul_apply, _root_.Matrix.transpose_apply,
        _root_.Matrix.diagonal_apply_eq, Fin.sum_univ_one, _root_.Matrix.one_apply_eq]
      change (√p)⁻¹ * p * (√p)⁻¹ = 1
      have hsq : √p ^ 2 = p := Real.sq_sqrt hp.le
      have hne : √p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      field_simp [hne]
      exact hsq.symm
    have hcongrQ_val : (congr A hA Q : _root_.Matrix (Fin 1) (Fin 1) ℝ) =
        _root_.Matrix.diagonal (fun _ : Fin 1 ↦ q / p) := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [coe_congr, A, _root_.Matrix.mul_apply, _root_.Matrix.transpose_apply,
        _root_.Matrix.diagonal_apply_eq, Fin.sum_univ_one]
      change (√p)⁻¹ * q * (√p)⁻¹ = q / p
      have hsq : √p ^ 2 = p := Real.sq_sqrt hp.le
      have hne : √p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      field_simp [hne]
      nlinarith
    have hdistPQ :
        dist P Q = frobNorm (cfc Real.log (_root_.Matrix.diagonal (fun _ : Fin 1 ↦ q / p))) := by
      rw [← dist_congr A hA P Q, hcongrP, dist_comm, dist_one_right_eq_frobNorm, hcongrQ_val]
    have hexp : _root_.Matrix.diagonal (fun _ : Fin 1 ↦ q / p) =
        NormedSpace.exp (_root_.Matrix.diagonal (fun _ : Fin 1 ↦ Real.log (q / p))) := by
      rw [_root_.Matrix.exp_diagonal]
      congr 1
      ext i
      simp [← Real.exp_eq_exp_ℝ, Real.exp_log (div_pos hq hp)]
    rw [hdistPQ, hexp, IsHermitian.cfc_log_exp
        (_root_.Matrix.isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)),
      frobNorm_def, frobNormSq_def]
    simp only [Fin.sum_univ_one, _root_.Matrix.diagonal_apply_eq, Real.sqrt_sq_eq_abs,
      Real.log_div hq.ne' hp.ne', Real.dist_eq]
    exact abs_sub_comm (Real.log p) (Real.log q)

@[simp, grind =]
theorem finOneIsometryEquivReal_apply (P : PosDefMatrix (Fin 1)) :
    finOneIsometryEquivReal P = Real.log ((P : _root_.Matrix (Fin 1) (Fin 1) ℝ) 0 0) :=
  rfl

@[simp, grind =]
theorem finOneIsometryEquivReal_symm_apply_val (t : ℝ) :
    (finOneIsometryEquivReal.symm t : _root_.Matrix (Fin 1) (Fin 1) ℝ) =
      _root_.Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp t) :=
  rfl

/-- `PosDefMatrix (Fin 1)` has exact Assouad--Nagata dimension `1`. -/
@[simp]
theorem assouadNagataDim_finOne : _root_.Metric.assouadNagataDim (PosDefMatrix (Fin 1)) = 1 :=
  finOneIsometryEquivReal.assouadNagataDim_eq.trans _root_.Metric.assouadNagataDim_real

/-- `PosDefMatrix (Fin 1)` has finite Assouad--Nagata dimension. -/
theorem assouadNagataDim_finOne_lt_top :
    _root_.Metric.assouadNagataDim (PosDefMatrix (Fin 1)) < ⊤ := by
  rw [assouadNagataDim_finOne]
  exact WithTop.coe_lt_top 1

/-- Under standard Lean axioms, snowflake embedding witness for `PosDefMatrix (Fin 1)`: for every
$\alpha \in (0, 1]$, `PosDefMatrix (Fin 1)` admits an $\alpha$-snowflake embedding into
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem exists_isSnowflakeEmbedding_finOne {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ h : PosDefMatrix (Fin 1) → lp (fun _ : ℕ ↦ ℝ) 2,
      PaperLib.Metric.IsSnowflakeEmbedding α h := by
  rcases hα1.lt_or_eq with hlt | rfl
  · exact PaperLib.Metric.exists_isSnowflakeEmbedding_lp_two_of_assouadNagataDim_lt_top
      assouadNagataDim_finOne_lt_top ⟨hα0, hlt⟩
  · refine ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 ∘ finOneIsometryEquivReal,
      PaperLib.Metric.isSnowflakeEmbedding_of_isometry ?_⟩
    refine (Isometry.of_dist_eq fun x y ↦ ?_).comp finOneIsometryEquivReal.isometry
    rw [dist_eq_norm, ← lp.single_sub (E := fun _ : ℕ ↦ ℝ) 2 0 x y, dist_eq_norm]
    exact lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (x - y)

end PaperLib.Matrix.PosDefMatrix
