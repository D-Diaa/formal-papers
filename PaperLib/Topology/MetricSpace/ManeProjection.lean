/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Topology.MetricSpace.BoxDimension

import Mathlib.Analysis.Normed.Module.HahnBanach
import PaperLib.Topology.MetricSpace.ProductBoxDimension

/-!
# Mañé's Projection Theorem in Real Normed Spaces

This module establishes Lipschitz image and difference-set upper box-counting dimension bounds,
computes the exact upper box-counting dimension of Euclidean unit cubes $[0, 1]^m$ and closed
Euclidean balls in $\mathbb{R}^m$, deduces the empty-interior criterion for subsets of
$\mathbb{R}^m$ of upper box-counting dimension strictly less than $m$, and proves Mañé's projection
theorem in arbitrary real normed spaces via rank-one Hahn--Banach perturbations and the Baire
category theorem, together with sharpness obstructions at $m = 0$ and $m = 1$.

## Main results

* `LipschitzOnWith.upperBoxDim_image_le`, `LipschitzWith.upperBoxDim_image_le`,
  `LipschitzOnWith.hasFiniteUpperBoxDim_image`, `LipschitzOnWith.realUpperBoxDim_image_le`:
  Lipschitz non-increase of power-law and logarithmic upper box-counting dimensions on subsets.
* `Metric.upperBoxDim_sub_le_two_mul`, `Metric.realUpperBoxDim_sub_le_two_mul`:
  difference-set upper box-counting dimension bound
  $\overline{\dim}_{\mathrm{B}}(A - A) \le 2 \overline{\dim}_{\mathrm{B}}(A)$.
* `Metric.upperBoxDim_pi_Icc_zero_one`, `Metric.upperBoxDim_closedBall_euclideanSpace`,
  `Metric.interior_eq_empty_of_upperBoxDim_lt`: exact evaluation on $[0, 1]^m$ and closed
  Euclidean balls $\overline{B}(c, r)$ ($r > 0$), and the empty-interior criterion.
* `Metric.dense_injOn_continuousLinearMap_of_upperBoxDim_sub_lt`,
  `Metric.dense_injOn_continuousLinearMap_of_two_mul_upperBoxDim_lt`,
  `Metric.exists_continuousLinearMap_injOn_of_two_mul_upperBoxDim_lt`,
  `Metric.dense_injOn_continuousLinearMap_of_two_mul_realUpperBoxDim_lt`,
  `Metric.exists_continuousLinearMap_injOn_of_two_mul_realUpperBoxDim_lt`:
  Mañé's projection theorem (operator-norm density and continuous inverse on $L(K)$).
* `Metric.not_exists_continuousLinearMap_injOn_zero_of_nontrivial`,
  `Metric.not_exists_continuous_injOn_unitCircle_real`: base-case obstruction at $m = 0$ and
  one-dimensional Borsuk--Ulam sharpness obstruction on $S^1 \subseteq \mathbb{R}^2$.

## References

* R. Mañé, *On the dimension of the compact invariant sets of certain non-linear maps*, in
  *Dynamical Systems and Turbulence, Warwick 1980*, Lecture Notes in Mathematics **898**,
  Springer, 1981, pp. 230--242, `doi:10.1007/bfb0091916`.
* J. C. Robinson, *Dimensions, Embeddings, and Attractors*, Cambridge Tracts in Mathematics
  **186**, Cambridge University Press, 2010, `doi:10.1017/cbo9780511933912`, Theorem 6.2.

## Tags

upper box-counting dimension, Mañé projection theorem, Lipschitz map, Baire category
-/

public section

open Bornology Filter Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Lipschitz Upper Box-Counting Dimension Bounds -/

namespace LipschitzOnWith

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma isBounded_image_of_isBounded {K : ℝ≥0} {f : X → Y} {S : Set X}
    (hf : LipschitzOnWith K f S) (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (f '' S) := by
  rcases Metric.isBounded_iff.mp hS with ⟨D, hD⟩
  refine Metric.isBounded_iff.mpr ⟨(K : ℝ) * max D 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hf.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_left ((hD hx hy).trans (le_max_left D 0)) K.coe_nonneg)

/-- A $K$-Lipschitz map on $S \subseteq X$ does not increase upper box-counting dimension:
$\overline{\dim}_{\mathrm{B}}(f(S)) \le \overline{\dim}_{\mathrm{B}}(S)$. -/
theorem upperBoxDim_image_le {K : ℝ≥0} {f : X → Y} {S : Set X} (hf : LipschitzOnWith K f S) :
    Metric.upperBoxDim (f '' S) ≤ Metric.upperBoxDim S := by
  by_cases hS_bdd : Bornology.IsBounded S
  · let L : ℝ≥0 := max K 1
    have hL_one : (1 : ℝ≥0) ≤ L := le_max_right K 1
    have hL_pos : 0 < L := zero_lt_one.trans_le hL_one
    have hfL : LipschitzOnWith L f S := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
      (hf.dist_le_mul x hx y hy).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left K 1)) dist_nonneg)
    rw [Metric.upperBoxDim_def S]
    refine le_iInf₂ fun s ⟨C, hC⟩ ↦
      Metric.upperBoxDim_le_of_hasBoxScaling (C := C * L ^ (s : ℝ)) ?_
    rw [Metric.hasBoxScaling_iff] at hC ⊢
    refine ⟨isBounded_image_of_isBounded hf hS_bdd, fun ε hε0 hε1 ↦ ?_⟩
    let ε' : ℝ≥0 := ε / L
    have hε_eq : ε = L * ε' := by
      dsimp [ε']; ext; have hL_ne : (L : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hL_pos).ne'
      push_cast; field_simp [hL_ne]
    have hcov : Metric.coveringNumber ε (f '' S) ≤ Metric.coveringNumber ε' S :=
      hε_eq ▸ Metric.coveringNumber_image_le_of_lipschitzOnWith hfL
    have hscale : C * ε'⁻¹ ^ (s : ℝ) = (C * L ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
      dsimp [ε']; rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow, ← mul_assoc]
    exact (ENat.toENNReal_mono hcov).trans
      ((hC.2 (div_pos hε0 hL_pos) ((div_le_self zero_le hL_one).trans hε1)).trans_eq
        (congrArg ENNReal.ofNNReal hscale))
  · exact (Metric.upperBoxDim_eq_top_of_not_isBounded hS_bdd) ▸ le_top

/-- A $K$-Lipschitz map on $S \subseteq X$ preserves finiteness of upper box-counting dimension. -/
theorem hasFiniteUpperBoxDim_image {K : ℝ≥0} {f : X → Y} {S : Set X}
    (hf : LipschitzOnWith K f S) (hS : Metric.HasFiniteUpperBoxDim S) :
    Metric.HasFiniteUpperBoxDim (f '' S) := by
  rw [Metric.hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top] at hS ⊢
  exact hf.upperBoxDim_image_le.trans_lt hS

/-- Under `Metric.HasFiniteUpperBoxDim S`, a $K$-Lipschitz map on $S$ does not increase the
real-valued upper box-counting dimension `Metric.realUpperBoxDim`. -/
theorem realUpperBoxDim_image_le {K : ℝ≥0} {f : X → Y} {S : Set X}
    (hf : LipschitzOnWith K f S) (hS : Metric.HasFiniteUpperBoxDim S) :
    Metric.realUpperBoxDim (f '' S) ≤ Metric.realUpperBoxDim S := by
  rw [Metric.realUpperBoxDim_eq_toReal_upperBoxDim (hf.hasFiniteUpperBoxDim_image hS),
    Metric.realUpperBoxDim_eq_toReal_upperBoxDim hS]
  exact ENNReal.toReal_mono (Metric.hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mp hS).ne
    hf.upperBoxDim_image_le

end LipschitzOnWith

namespace LipschitzWith

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A globally $K$-Lipschitz map $f : X \to Y$ does not increase upper box-counting dimension:
$\overline{\dim}_{\mathrm{B}}(f(S)) \le \overline{\dim}_{\mathrm{B}}(S)$. -/
theorem upperBoxDim_image_le {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (S : Set X) :
    Metric.upperBoxDim (f '' S) ≤ Metric.upperBoxDim S :=
  hf.lipschitzOnWith.upperBoxDim_image_le

end LipschitzWith

namespace Metric

/-! ### 2. Difference-Set Upper Box-Counting Dimension Bound -/

section DifferenceSet

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma lipschitzWith_two_sub : LipschitzWith 2 (fun p : E × E ↦ p.1 - p.2) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_ofNat, two_mul, Prod.dist_eq]
    have h1 : dist (p.1 - p.2) (q.1 - q.2) ≤ dist p.1 q.1 + dist p.2 q.2 := by
      simpa only [dist_eq_norm, sub_sub_sub_comm] using norm_sub_le (p.1 - q.1) (p.2 - q.2)
    exact h1.trans (add_le_add (le_max_left _ _) (le_max_right _ _))

/-- In any seminormed additive commutative group $E$, the difference set $A - A$ satisfies
$\overline{\dim}_{\mathrm{B}}(A - A) \le 2 \overline{\dim}_{\mathrm{B}}(A)$. -/
theorem upperBoxDim_sub_le_two_mul (A : Set E) :
    upperBoxDim (A - A) ≤ 2 * upperBoxDim A := by
  have himg : (fun p : E × E ↦ p.1 - p.2) '' (A ×ˢ A) = A - A := image_prod (· - ·)
  exact himg ▸ (lipschitzWith_two_sub.upperBoxDim_image_le (A ×ˢ A)).trans
    ((upperBoxDim_prod_le A A).trans_eq (two_mul (upperBoxDim A)).symm)

/-- For any subset $A \subseteq E$ of finite upper box-counting dimension in a seminormed additive
commutative group, $A - A$ also has finite upper box-counting dimension and satisfies
$\overline{\dim}_{\mathrm{B}}(A - A) \le 2 \overline{\dim}_{\mathrm{B}}(A)$ in $\mathbb{R}$. -/
theorem realUpperBoxDim_sub_le_two_mul {A : Set E} (hA : HasFiniteUpperBoxDim A) :
    HasFiniteUpperBoxDim (A - A) ∧ realUpperBoxDim (A - A) ≤ 2 * realUpperBoxDim A := by
  have h2_ne : (2 * upperBoxDim A : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mp hA).ne
  have hsub_fin : HasFiniteUpperBoxDim (A - A) := hasFiniteUpperBoxDim_iff_upperBoxDim_lt_top.mpr
    ((upperBoxDim_sub_le_two_mul A).trans_lt h2_ne.lt_top)
  refine ⟨hsub_fin, ?_⟩
  rw [realUpperBoxDim_eq_toReal_upperBoxDim hsub_fin, realUpperBoxDim_eq_toReal_upperBoxDim hA,
    ← ENNReal.toReal_ofNat, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono h2_ne (upperBoxDim_sub_le_two_mul A)

end DifferenceSet

/-! ### 3. Euclidean Cubes, Closed Balls, and the Empty-Interior Criterion -/

section EuclideanBoxDim

private lemma lipschitzWith_one_finCons (m : ℕ) :
    LipschitzWith 1 (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    refine Fin.cases ?_ (fun j ↦ ?_)
    · simpa only [Fin.cons_zero, Prod.dist_eq] using le_max_left (dist p.1 q.1) (dist p.2 q.2)
    · simpa only [Fin.cons_succ, Prod.dist_eq] using
        (dist_le_pi_dist p.2 q.2 j).trans (le_max_right (dist p.1 q.1) (dist p.2 q.2))

private lemma upperBoxDim_pi_Icc_zero_one_le (m : ℕ) :
    upperBoxDim (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ≤ (m : ℝ≥0∞) := by
  induction m with
  | zero =>
    have hsub : (Set.univ.pi fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1).Subsingleton :=
      fun x _ y _ ↦ Subsingleton.elim x y
    rw [hsub.finite.upperBoxDim_eq_zero, Nat.cast_zero]
  | succ m ih =>
    let cube : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1
    let consMap : ℝ × (Fin m → ℝ) → (Fin (m + 1) → ℝ) :=
      fun p ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2
    have hsub : (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1) ⊆
        consMap '' (Set.Icc (0 : ℝ) 1 ×ˢ cube) := fun x hx ↦
      ⟨(x 0, Fin.tail x), ⟨hx 0 (mem_univ 0), fun j _ ↦ hx j.succ (mem_univ _)⟩,
        Fin.cons_self_tail x⟩
    calc upperBoxDim (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1)
      _ ≤ upperBoxDim (Set.Icc (0 : ℝ) 1 ×ˢ cube) :=
          (upperBoxDim_mono hsub).trans ((lipschitzWith_one_finCons m).upperBoxDim_image_le _)
      _ ≤ upperBoxDim (Set.Icc (0 : ℝ) 1) + upperBoxDim cube := upperBoxDim_prod_le _ _
      _ ≤ 1 + (m : ℝ≥0∞) := by rw [upperBoxDim_Icc_zero_one]; gcongr
      _ = ((m + 1 : ℕ) : ℝ≥0∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

private lemma le_upperBoxDim_pi_Icc_zero_one (m : ℕ) :
    (m : ℝ≥0∞) ≤ upperBoxDim (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := by
  let cube : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1
  rw [upperBoxDim_def cube]; refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  by_contra! hs_lt
  -- Step 1: Choose a large grid resolution `n` and scale `ε = (3 * n)⁻¹`.
  have hms_pos : 0 < (m : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs_lt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hms_pos).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      ((C : ℝ) * (3 : ℝ) ^ (s : ℝ)))
  let n : ℕ := max N 1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hn_real_pos : (0 : ℝ) < n := by positivity
  let ε : ℝ≥0 := (3 * (n : ℝ≥0))⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hn_pos))
  have hε_le_one : ε ≤ 1 := inv_le_one_of_one_le₀ <|
    (mul_one (1 : ℝ≥0)).symm.trans_le (mul_le_mul' (by norm_num) (Nat.one_le_cast.mpr hn_pos))
  -- Step 2: Embed a `(2 * ε)`-separated `(n + 1)^m`-point grid `G` into `cube`.
  let g : (Fin m → Fin (n + 1)) → (Fin m → ℝ) := fun w i ↦ ((w i : ℕ) : ℝ) / (n : ℝ)
  let G : Set (Fin m → ℝ) := range g
  have hG_sub : G ⊆ cube := by
    rintro _ ⟨w, rfl⟩ i _
    have hwi : ((w i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (w i).isLt
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn_real_pos.le, (div_le_one hn_real_pos).mpr hwi⟩
  have hg_inj : Function.Injective g := fun w₁ w₂ hgw ↦ by
    funext i; have h1 := congrArg (· * (n : ℝ)) (congrFun hgw i)
    rw [div_mul_cancel₀ _ hn_real_pos.ne', div_mul_cancel₀ _ hn_real_pos.ne'] at h1
    exact Fin.ext (Nat.cast_injective h1)
  have hG_sep : IsSeparated (2 * ε) G := by
    rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne
    obtain ⟨i, hi_ne⟩ := Function.ne_iff.mp (fun h ↦ hne (congrArg g h))
    have hdiff_ge_one : (1 : ℝ) ≤ |((w₁ i : ℕ) : ℝ) - ((w₂ i : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi_ne) with hlt | hgt
      · have hle : ((w₁ i : ℕ) : ℝ) + 1 ≤ ((w₂ i : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have hle : ((w₂ i : ℕ) : ℝ) + 1 ≤ ((w₁ i : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hdist_ge : 1 / (n : ℝ) ≤ dist (g w₁) (g w₂) := by
      refine le_trans ?_ (dist_le_pi_dist (g w₁) (g w₂) i)
      dsimp [g]; rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn_real_pos]
      exact div_le_div_of_nonneg_right hdiff_ge_one hn_real_pos.le
    have h2ε_lt : ((2 * ε : ℝ≥0) : ℝ) < dist (g w₁) (g w₂) := by
      have h2ε_eq : ((2 * ε : ℝ≥0) : ℝ) = 2 / (3 * (n : ℝ)) := by dsimp [ε]; push_cast; ring
      exact h2ε_eq.symm ▸ ((div_lt_div_iff₀ (by positivity) hn_real_pos).mpr
        (by linarith)).trans_le hdist_ge
    rw [edist_dist]
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr h2ε_lt).trans_eq' (by simp)
  -- Step 3: Compare `(n + 1)^m ≤ coveringNumber ε cube ≤ C * (3 * n)^s` to contradict `s < m`.
  have hG_card : G.encard = (((n + 1) ^ m : ℕ) : ℕ∞) := by
    dsimp [G]; rw [← image_univ, hg_inj.injOn.encard_image, encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_pi]
    simp [Fintype.card_fin]
  have hcov_ge : (((n + 1) ^ m : ℕ) : ℕ∞) ≤ coveringNumber ε cube :=
    hG_card.symm.trans_le <| (hG_sep.encard_le_packingNumber hG_sub).trans <|
      (packingNumber_two_mul_le_externalCoveringNumber ε _).trans
        (externalCoveringNumber_le_coveringNumber ε _)
  have hcomb : ((((n + 1) ^ m : ℕ) : ℕ∞) : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) :=
    (ENat.toENNReal_mono hcov_ge).trans ((hasBoxScaling_iff.mp hC).2 hε_pos hε_le_one)
  rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
  have hcomb_real : ((n : ℝ) + 1) ^ m ≤ (C : ℝ) * (3 : ℝ) ^ (s : ℝ) * (n : ℝ) ^ (s : ℝ) := by
    rw [show (ε⁻¹ : ℝ≥0) = 3 * (n : ℝ≥0) from inv_inv _, NNReal.mul_rpow] at hcomb
    push_cast at hcomb; linarith
  have hmul_gt := mul_lt_mul_of_pos_right (hN n (le_max_left N 1))
    (Real.rpow_pos_of_pos hn_real_pos (s : ℝ))
  rw [Function.comp_apply, ← Real.rpow_add hn_real_pos, sub_add_cancel, Real.rpow_natCast]
    at hmul_gt
  linarith [pow_le_pow_left₀ hn_real_pos.le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) m]

/-- The upper box-counting dimension of the unit cube $[0, 1]^m$ equipped with the $\ell^\infty$
supremum metric is $m$. -/
theorem upperBoxDim_pi_Icc_zero_one (m : ℕ) :
    upperBoxDim (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) = (m : ℝ≥0∞) :=
  le_antisymm (upperBoxDim_pi_Icc_zero_one_le m) (le_upperBoxDim_pi_Icc_zero_one m)

private lemma dist_toLp_le_sqrt_mul {m : ℕ} (x y : Fin m → ℝ) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 y) ≤
      Real.sqrt (m : ℝ) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin m, ‖(WithLp.toLp 2 x - WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m)) i‖ ^ 2 ≤
      (m : ℝ) * ‖x - y‖ ^ 2 := by
    change ∑ i : Fin m, ‖(x - y) i‖ ^ 2 ≤ (m : ℝ) * ‖x - y‖ ^ 2
    exact (Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x - y) i) 2).trans_eq (by simp)
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (norm_nonneg _)])

private lemma dist_le_dist_toLp {m : ℕ} (x y : Fin m → ℝ) :
    dist x y ≤ dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 y) := by
  rw [dist_pi_le_iff dist_nonneg]; intro i
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (x i - y i))]
  refine Real.sqrt_le_sqrt ?_; change ‖(x - y) i‖ ^ 2 ≤ ∑ j : Fin m, ‖(x - y) j‖ ^ 2
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(x - y) j‖) (Finset.mem_univ i)

/-- Every closed ball $\overline{B}(c, r)$ of positive radius $r > 0$ in Euclidean space
$\mathbb{R}^m$ has upper box-counting dimension $m$. -/
theorem upperBoxDim_closedBall_euclideanSpace {m : ℕ} (c : EuclideanSpace ℝ (Fin m))
    {r : ℝ} (hr : 0 < r) :
    upperBoxDim (Metric.closedBall c r) = (m : ℝ≥0∞) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have hsub : (Metric.closedBall c r).Subsingleton := fun x _ y _ ↦ Subsingleton.elim x y
    rw [hsub.finite.upperBoxDim_eq_zero, Nat.cast_zero]
  · have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    let cube : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1
    refine le_antisymm ?_ ?_
    · -- Step 1: Cover `closedBall c r` by a Lipschitz affine image of the unit cube.
      let φ_out : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m) :=
        fun x ↦ c + (2 * r) • WithLp.toLp 2 (x - fun _ ↦ (1 / 2 : ℝ))
      have hlip_out : LipschitzWith (Real.toNNReal (2 * r * Real.sqrt (m : ℝ))) φ_out :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [Real.coe_toNNReal _ (by positivity)]
          have hdist : dist (φ_out x) (φ_out y) =
              (2 * r) * dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 y) := by
            dsimp [φ_out]; rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul,
              Real.norm_of_nonneg (by positivity), dist_eq_norm]
            congr 2; ext i; simp [sub_sub_sub_cancel_right]
          exact (hdist ▸ mul_le_mul_of_nonneg_left (dist_toLp_le_sqrt_mul x y)
            (by positivity)).trans_eq (by ring)
      have hsub_out : Metric.closedBall c r ⊆ φ_out '' cube := fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        refine ⟨fun i ↦ ((z - c) i + r) / (2 * r), fun i _ ↦ ?_, ?_⟩
        · have hpi : |(z - c) i| ≤ dist ((z - c).ofLp) 0 := by
            simpa [dist_eq_norm] using norm_le_pi_norm ((z - c).ofLp) i
          have h0 : dist (WithLp.toLp 2 ((z - c).ofLp) : EuclideanSpace ℝ (Fin m))
              (WithLp.toLp 2 0) = ‖z - c‖ := by simp [dist_eq_norm]
          have hi_abs := abs_le.mp (hpi.trans ((dist_le_dist_toLp _ 0).trans (h0.le.trans hz)))
          exact ⟨div_nonneg (by linarith) (by positivity),
            (div_le_one (by positivity)).mpr (by linarith)⟩
        · ext i; change c i + (2 * r) * (((z - c) i + r) / (2 * r) - 1 / 2) = z i
          have h2r_ne : (2 * r : ℝ) ≠ 0 := by positivity
          have hcalc : (2 * r) * (((z - c) i + r) / (2 * r) - 1 / 2) = z i - c i := by
            field_simp [h2r_ne]; change (z i - c i + r) - r = z i - c i; ring
          linarith
      exact (upperBoxDim_mono hsub_out).trans
        ((hlip_out.upperBoxDim_image_le cube).trans_eq (upperBoxDim_pi_Icc_zero_one m))
    · -- Step 2: Embed a bi-Lipschitz scaled copy of `cube` inside `closedBall c r`.
      let s : ℝ := r / Real.sqrt (m : ℝ)
      have hs_pos : 0 < s := div_pos hr hsqrt_pos
      let φ_in : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m) := fun x ↦ c + s • WithLp.toLp 2 x
      have hbi_in : BiLipschitzWith (Real.toNNReal s⁻¹) (Real.toNNReal r) φ_in := by
        rw [biLipschitzWith_iff_dist]; intro x y
        rw [Real.coe_toNNReal _ (inv_nonneg.mpr hs_pos.le), Real.coe_toNNReal _ hr.le]
        have hdist : dist (φ_in x) (φ_in y) =
            s * dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 y) := by
          dsimp [φ_in]; rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul,
            Real.norm_of_nonneg hs_pos.le, dist_eq_norm]
        exact ⟨by rw [hdist, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
                  exact dist_le_dist_toLp x y,
          by rw [hdist]
             refine (mul_le_mul_of_nonneg_left (dist_toLp_le_sqrt_mul x y) hs_pos.le).trans_eq ?_
             dsimp [s]; rw [← mul_assoc, div_mul_cancel₀ _ hsqrt_pos.ne']⟩
      have hsub_in : φ_in '' cube ⊆ Metric.closedBall c r := by
        rintro _ ⟨x, hx, rfl⟩; rw [Metric.mem_closedBall]
        have hx_dist : dist x 0 ≤ 1 := (dist_pi_le_iff zero_le_one).mpr fun i ↦ by
          rcases hx i (mem_univ i) with ⟨h0, h1⟩; simpa [Real.dist_eq, abs_of_nonneg h0] using h1
        have hle := ((biLipschitzWith_iff_dist.mp hbi_in) x 0).2
        rw [Real.coe_toNNReal _ hr.le, show φ_in 0 = c by simp [φ_in]] at hle
        exact hle.trans (mul_le_of_le_one_right hr.le hx_dist)
      calc (m : ℝ≥0∞) = upperBoxDim cube := (upperBoxDim_pi_Icc_zero_one m).symm
        _ = upperBoxDim (φ_in '' cube) := (hbi_in.biLipschitzOnWith.upperBoxDim_image).symm
        _ ≤ upperBoxDim (Metric.closedBall c r) := upperBoxDim_mono hsub_in

/-- Any subset $S \subseteq \mathbb{R}^m$ with $\overline{\dim}_{\mathrm{B}}(S) < m$ has empty
interior. -/
theorem interior_eq_empty_of_upperBoxDim_lt {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : upperBoxDim S < (m : ℝ≥0∞)) :
    interior S = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨ε, hε, hball⟩
  have hsub : Metric.closedBall x (ε / 2) ⊆ S :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  exact hS.not_ge ((upperBoxDim_closedBall_euclideanSpace x (half_pos hε)) ▸ upperBoxDim_mono hsub)

end EuclideanBoxDim

/-! ### 4. Mañé's Projection Theorem in Real Normed Spaces -/

private lemma two_mul_upperBoxDim_lt_of_realUpperBoxDim_lt {Y : Type*} [PseudoMetricSpace Y]
    {K : Set Y} {m : ℕ} (hfin : HasFiniteUpperBoxDim K)
    (hdim : 2 * realUpperBoxDim K < (m : ℝ)) :
    2 * upperBoxDim K < (m : ℝ≥0∞) := by
  rw [upperBoxDim_eq_ofReal_realUpperBoxDim hfin, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_natCast m]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [realUpperBoxDim_nonneg K])).mpr hdim

section ManeProjection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma lipschitzOnWith_rankOne_ratio {m : ℕ}
    (T₀ : X →L[ℝ] EuclideanSpace ℝ (Fin m)) (f : X →L[ℝ] ℝ) (hf_norm : ‖f‖ ≤ 1)
    {D : Set X} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ v ∈ D, ‖T₀ v‖ ≤ M) (k : ℕ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun v : X ↦ (-(f v)⁻¹) • T₀ v)
      {v ∈ D | ((k : ℝ) + 1)⁻¹ ≤ |f v|} := by
  let c : ℝ := (k : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  let L_real : ℝ := c * ‖T₀‖ + c ^ 2 * M
  refine ⟨Real.toNNReal L_real,
    LipschitzOnWith.of_dist_le_mul fun u ⟨_, hfu_ge⟩ v ⟨hvD, hfv_ge⟩ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have hfu_pos : 0 < |f u| := (inv_pos.mpr hc_pos).trans_le hfu_ge
  have hfv_pos : 0 < |f v| := (inv_pos.mpr hc_pos).trans_le hfv_ge
  have hfu_inv : |(f u)⁻¹| ≤ c := abs_inv (f u) ▸ (inv_le_comm₀ hfu_pos hc_pos).mpr hfu_ge
  have hfv_inv : |(f v)⁻¹| ≤ c := abs_inv (f v) ▸ (inv_le_comm₀ hfv_pos hc_pos).mpr hfv_ge
  have hdiff : (-(f u)⁻¹) • T₀ u - (-(f v)⁻¹) • T₀ v =
      -((f u)⁻¹ • T₀ (u - v) + ((f u)⁻¹ - (f v)⁻¹) • T₀ v) := by
    rw [map_sub, smul_sub, sub_smul, neg_smul, neg_smul]; abel
  rw [dist_eq_norm, dist_eq_norm, hdiff, norm_neg]
  have hterm1 : ‖(f u)⁻¹ • T₀ (u - v)‖ ≤ c * ‖T₀‖ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hfu_inv (T₀.le_opNorm (u - v)) (norm_nonneg _) hc_pos.le
  have hinv_diff : |(f u)⁻¹ - (f v)⁻¹| ≤ c ^ 2 * ‖u - v‖ := by
    have h1 : (f u)⁻¹ - (f v)⁻¹ = (f v - f u) * (f u)⁻¹ * (f v)⁻¹ := by
      field_simp [abs_pos.mp hfu_pos, abs_pos.mp hfv_pos]
    rw [h1, abs_mul, abs_mul, abs_sub_comm, ← map_sub]
    have hf_sub : |f (u - v)| ≤ ‖u - v‖ := Real.norm_eq_abs (f (u - v)) ▸
      (f.le_opNorm (u - v)).trans
        ((mul_le_mul_of_nonneg_right hf_norm (norm_nonneg _)).trans_eq (one_mul _))
    exact (mul_le_mul (mul_le_mul hf_sub hfu_inv (abs_nonneg _) (norm_nonneg _))
      hfv_inv (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm2 : ‖((f u)⁻¹ - (f v)⁻¹) • T₀ v‖ ≤ c ^ 2 * M * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hinv_diff (hM v hvD) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp [L_real]; ring))

private lemma exists_rankOne_perturbation {m : ℕ}
    (T₀ : X →L[ℝ] EuclideanSpace ℝ (Fin m)) (f : X →L[ℝ] ℝ) (hf_norm : ‖f‖ ≤ 1)
    {D : Set X} (hD_comp : IsCompact D) (hD_dim : upperBoxDim D < (m : ℝ≥0∞))
    {η : ℝ} (hη : 0 < η) :
    ∃ T : X →L[ℝ] EuclideanSpace ℝ (Fin m),
      ‖T - T₀‖ < η ∧ ∀ v ∈ D, T v = 0 ↔ T₀ v = 0 ∧ f v = 0 := by
  -- Step 1: Bound `T₀` on `D` and show each ratio locus `C k = Φ '' B k` is nowhere dense.
  obtain ⟨M, hM⟩ := (hD_comp.image T₀.continuous).isBounded.exists_pos_norm_le
  have hM_bound : ∀ v ∈ D, ‖T₀ v‖ ≤ M := fun v hv ↦ hM.2 (T₀ v) (mem_image_of_mem T₀ hv)
  let B : ℕ → Set X := fun k ↦ {v ∈ D | ((k : ℝ) + 1)⁻¹ ≤ |f v|}
  let Φ : X → EuclideanSpace ℝ (Fin m) := fun v ↦ (-(f v)⁻¹) • T₀ v
  let C : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun k ↦ Φ '' B k
  have hC_compl : ∀ k : ℕ, IsOpen (C k)ᶜ ∧ Dense (C k)ᶜ := fun k ↦ by
    have hBk_comp : IsCompact (B k) :=
      hD_comp.inter_right (isClosed_le continuous_const (continuous_abs.comp f.continuous))
    obtain ⟨K_k, hlip⟩ := lipschitzOnWith_rankOne_ratio T₀ f hf_norm hM.1.le hM_bound k
    have hint : interior (C k) = ∅ := interior_eq_empty_of_upperBoxDim_lt
      ((hlip.upperBoxDim_image_le.trans (upperBoxDim_mono fun _ hv ↦ hv.1)).trans_lt hD_dim)
    exact ⟨(hBk_comp.image_of_continuousOn hlip.continuousOn).isClosed.isOpen_compl,
      dense_iff_closure_eq.mpr (by rw [closure_compl, hint, compl_empty])⟩
  -- Step 2: Apply Baire category in `ℝ^m` to pick `w` with `‖w‖ < η` outside `⋃ k, C k`.
  have hdense : Dense (⋂ k : ℕ, (C k)ᶜ) :=
    dense_iInter_of_isOpen_nat (fun k ↦ (hC_compl k).1) (fun k ↦ (hC_compl k).2)
  obtain ⟨w, hw_ball, hw_inter⟩ := hdense.inter_open_nonempty
    (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) η) Metric.isOpen_ball ⟨0, Metric.mem_ball_self hη⟩
  rw [Metric.mem_ball, dist_zero_right] at hw_ball
  -- Step 3: Perturb by `T = T₀ + f ⊗ w`.
  refine ⟨T₀ + f.smulRight w, ?_, fun v hvD ↦ ?_⟩
  · rw [add_sub_cancel_left]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun x ↦ ?_).trans_lt hw_ball
    rw [ContinuousLinearMap.smulRight_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_right ((f.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hf_norm (norm_nonneg x))) (norm_nonneg w)).trans_eq (by ring)
  · refine ⟨fun hTv ↦ ?_, fun ⟨hT₀v, hfv⟩ ↦ by simp [hT₀v, hfv]⟩
    have hsum : T₀ v + f v • w = 0 := hTv
    have hfv0 : f v = 0 := by
      by_contra hfv_ne; obtain ⟨k, hk⟩ := exists_nat_gt |f v|⁻¹
      have hvB : v ∈ B k :=
        ⟨hvD, (inv_le_comm₀ (by positivity) (abs_pos.mpr hfv_ne)).mpr (by linarith)⟩
      have hw_eq : w = Φ v := by
        calc w = ((f v)⁻¹ * f v) • w := by rw [inv_mul_cancel₀ hfv_ne, one_smul]
          _ = (f v)⁻¹ • (-T₀ v) := by rw [mul_smul, eq_neg_of_add_eq_zero_right hsum]
          _ = Φ v := by dsimp [Φ]; rw [smul_neg, neg_smul]
      exact mem_iInter.mp hw_inter k ⟨v, hvB, hw_eq.symm⟩
    exact ⟨by simpa [hfv0] using hsum, hfv0⟩

private lemma exists_list_perturbation {m : ℕ}
    (fs : List (X →L[ℝ] ℝ)) (hfs : ∀ f ∈ fs, ‖f‖ ≤ 1)
    (T₀ : X →L[ℝ] EuclideanSpace ℝ (Fin m))
    {D : Set X} (hD_comp : IsCompact D) (hD_dim : upperBoxDim D < (m : ℝ≥0∞))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : X →L[ℝ] EuclideanSpace ℝ (Fin m),
      ‖T - T₀‖ < δ ∧ ∀ v ∈ D, T v = 0 ↔ T₀ v = 0 ∧ ∀ f ∈ fs, f v = 0 := by
  induction fs generalizing T₀ δ with
  | nil => exact ⟨T₀, by simpa using hδ, fun v _ ↦ by simp⟩
  | cons f fs ih =>
    obtain ⟨T₁, hT₁_norm, hT₁_zero⟩ :=
      exists_rankOne_perturbation T₀ f (hfs f List.mem_cons_self) hD_comp hD_dim (half_pos hδ)
    obtain ⟨T, hT_norm, hT_zero⟩ :=
      ih (fun g hg ↦ hfs g (List.mem_cons_of_mem f hg)) T₁ (half_pos hδ)
    refine ⟨T, ?_, fun v hvD ↦ by rw [hT_zero v hvD, hT₁_zero v hvD]; simp [and_assoc]⟩
    exact (sub_add_sub_cancel T T₁ T₀ ▸ norm_add_le (T - T₁) (T₁ - T₀)).trans_lt
      ((add_lt_add hT_norm hT₁_norm).trans_eq (add_halves δ))

private lemma isOpen_forall_ne_zero {m : ℕ} {D : Set X} (hD_comp : IsCompact D) :
    IsOpen {T : X →L[ℝ] EuclideanSpace ℝ (Fin m) | ∀ v ∈ D, T v ≠ 0} := by
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · simp
  · rw [Metric.isOpen_iff]; intro T₀ hT₀
    obtain ⟨v₀, hv₀D, hv₀_min⟩ :=
      hD_comp.exists_isMinOn hD_ne (continuous_norm.comp T₀.continuous).continuousOn
    have hμ_pos : 0 < ‖T₀ v₀‖ := norm_pos_iff.mpr (hT₀ v₀ hv₀D)
    obtain ⟨R, hR_pos, hR_bound⟩ := hD_comp.isBounded.exists_pos_norm_le
    refine ⟨‖T₀ v₀‖ / (2 * R), div_pos hμ_pos (by positivity), fun T hT v hvD hTv0 ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hT
    have hdiff_le : ‖(T - T₀) v‖ ≤ ‖T₀ v₀‖ / 2 := ((T - T₀).le_opNorm v).trans <|
      (mul_le_mul hT.le (hR_bound v hvD) (norm_nonneg v) (by positivity)).trans_eq
        (by field_simp [hR_pos.ne'])
    have hmin_v : ‖T₀ v₀‖ ≤ ‖T₀ v‖ := hv₀_min hvD
    have htri : ‖T₀ v‖ ≤ ‖(T - T₀) v‖ := by
      rw [show T₀ v = -(T - T₀) v by simp [hTv0], norm_neg]
    linarith

private lemma dense_forall_ne_zero {m : ℕ} {D : Set X}
    (hD_comp : IsCompact D) (h0D : (0 : X) ∉ D) (hD_dim : upperBoxDim D < (m : ℝ≥0∞)) :
    Dense {T : X →L[ℝ] EuclideanSpace ℝ (Fin m) | ∀ v ∈ D, T v ≠ 0} := by
  rw [Metric.dense_iff]; intro T₀ δ hδ; classical
  choose f hf_norm hf_eval using fun z : X ↦ exists_dual_vector'' ℝ z
  let Z₀ : Set X := D ∩ {v : X | T₀ v = 0}
  have hZ₀_comp : IsCompact Z₀ := hD_comp.inter_right (isClosed_eq T₀.continuous continuous_const)
  have hZ₀_cov : Z₀ ⊆ ⋃ z ∈ Z₀, {v : X | f z v ≠ 0} := fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, by
    change f z z ≠ 0; rw [hf_eval z]; exact norm_ne_zero_iff.mpr fun h ↦ h0D (h ▸ hz.1)⟩
  obtain ⟨s, _, hs_fin, hs_cov⟩ := hZ₀_comp.elim_finite_subcover_image
    (fun z _ ↦ isOpen_ne_fun (f z).continuous continuous_const) hZ₀_cov
  let fs : List (X →L[ℝ] ℝ) := hs_fin.toFinset.toList.map f
  have hfs_norm : ∀ g ∈ fs, ‖g‖ ≤ 1 := fun g hg ↦ by
    rcases List.mem_map.mp hg with ⟨z, _, rfl⟩; exact hf_norm z
  obtain ⟨T, hT_norm, hT_zero⟩ := exists_list_perturbation fs hfs_norm T₀ hD_comp hD_dim hδ
  refine ⟨T, by rwa [Metric.mem_ball, dist_eq_norm], fun v hvD hTv ↦ ?_⟩
  rcases (hT_zero v hvD).mp hTv with ⟨hT₀v, hfs_v⟩
  rcases mem_iUnion₂.mp (hs_cov ⟨hvD, hT₀v⟩) with ⟨z, hzs, hVz⟩
  exact hVz (hfs_v (f z)
    (List.mem_map.mpr ⟨z, Finset.mem_toList.mpr (hs_fin.mem_toFinset.mpr hzs), rfl⟩))

/-- **Mañé's Projection Theorem (difference-set hypothesis)**: For any compact subset $K$ of a
real normed space $X$ and any $m \in \mathbb{N}$ with $\overline{\dim}_{\mathrm{B}}(K - K) < m$,
the continuous linear maps $L : X \to \mathbb{R}^m$ injective on $K$ are dense in the operator norm
topology. -/
theorem dense_injOn_continuousLinearMap_of_upperBoxDim_sub_lt {K : Set X} {m : ℕ}
    (hK : IsCompact K) (hdim : upperBoxDim (K - K) < (m : ℝ≥0∞)) :
    Dense {L : X →L[ℝ] EuclideanSpace ℝ (Fin m) | Set.InjOn L K} := by
  let P : ℕ → Set (X × X) := fun n ↦ {p ∈ K ×ˢ K | ((n : ℝ) + 1)⁻¹ ≤ ‖p.1 - p.2‖}
  let D : ℕ → Set X := fun n ↦ (fun p : X × X ↦ p.1 - p.2) '' P n
  have hD_props : ∀ n : ℕ, IsCompact (D n) ∧ (0 : X) ∉ D n ∧ upperBoxDim (D n) < (m : ℝ≥0∞) :=
    fun n ↦ by
      have hPn_comp : IsCompact (P n) := (hK.prod hK).inter_right
        (isClosed_le continuous_const (continuous_norm.comp (continuous_fst.sub continuous_snd)))
      have h0_notMem : (0 : X) ∉ D n := fun ⟨p, ⟨_, hp_norm⟩, hp0⟩ ↦ by
        dsimp only at hp0; rw [hp0, norm_zero] at hp_norm
        linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
      have hDn_sub : D n ⊆ K - K := by
        rintro _ ⟨p, ⟨⟨hp1, hp2⟩, _⟩, rfl⟩; exact Set.sub_mem_sub hp1 hp2
      exact ⟨hPn_comp.image (continuous_fst.sub continuous_snd), h0_notMem,
        (upperBoxDim_mono hDn_sub).trans_lt hdim⟩
  have hdense_inter :
      Dense (⋂ n : ℕ, {L : X →L[ℝ] EuclideanSpace ℝ (Fin m) | ∀ v ∈ D n, L v ≠ 0}) :=
    dense_iInter_of_isOpen_nat (fun n ↦ isOpen_forall_ne_zero (hD_props n).1)
      (fun n ↦ dense_forall_ne_zero (hD_props n).1 (hD_props n).2.1 (hD_props n).2.2)
  refine hdense_inter.mono fun L hL x hxK y hyK hLxy ↦ ?_
  by_contra hxy
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x - y‖⁻¹
  exact mem_iInter.mp hL n (x - y)
    ⟨(x, y), ⟨⟨hxK, hyK⟩, (inv_le_comm₀ (by positivity) hnorm_pos).mpr (by linarith)⟩, rfl⟩
    (by rw [map_sub, hLxy, sub_self])

/-- **Mañé's Projection Theorem (box-dimension hypothesis)**: For any compact subset $K$ of a real
normed space $X$ and any $m \in \mathbb{N}$ satisfying $2 \overline{\dim}_{\mathrm{B}}(K) < m$,
the continuous linear maps $L : X \to \mathbb{R}^m$ injective on $K$ are dense in the operator norm
topology. -/
theorem dense_injOn_continuousLinearMap_of_two_mul_upperBoxDim_lt {K : Set X} {m : ℕ}
    (hK : IsCompact K) (hdim : 2 * upperBoxDim K < (m : ℝ≥0∞)) :
    Dense {L : X →L[ℝ] EuclideanSpace ℝ (Fin m) | Set.InjOn L K} :=
  dense_injOn_continuousLinearMap_of_upperBoxDim_sub_lt hK
    ((upperBoxDim_sub_le_two_mul K).trans_lt hdim)

private lemma exists_continuousOn_inverse_of_isCompact_injOn {m : ℕ} {K : Set X}
    (hK : IsCompact K) {L : X →L[ℝ] EuclideanSpace ℝ (Fin m)} (hL : Set.InjOn L K) :
    ∃ L_inv : EuclideanSpace ℝ (Fin m) → X,
      Set.MapsTo L_inv (L '' K) K ∧ ContinuousOn L_inv (L '' K) ∧
      (∀ x ∈ K, L_inv (L x) = x) ∧ (∀ z ∈ L '' K, L (L_inv z) = z) := by
  classical
  let L_inv : EuclideanSpace ℝ (Fin m) → X := Function.invFunOn L K
  have hmaps : Set.MapsTo L_inv (L '' K) K := fun _ hz ↦ Function.invFunOn_mem hz
  have hright : ∀ z ∈ L '' K, L (L_inv z) = z := fun _ hz ↦ Function.invFunOn_eq hz
  have hleft : ∀ x ∈ K, L_inv (L x) = x := fun x hx ↦
    hL (Function.invFunOn_apply_mem hx) hx (Function.invFunOn_apply_eq hx)
  refine ⟨L_inv, hmaps, continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_isClosed.mpr fun F hF ↦ ?_), hleft, hright⟩
  have hpre : ((L '' K).domRestrict L_inv) ⁻¹' F =
      (Subtype.val : L '' K → EuclideanSpace ℝ (Fin m)) ⁻¹' (L '' (K ∩ F)) := by
    ext ⟨z, hz⟩; simp only [mem_preimage, Set.domRestrict_apply]
    exact ⟨fun hzF ↦ ⟨L_inv z, ⟨hmaps hz, hzF⟩, hright z hz⟩,
      fun ⟨x, ⟨hxK, hxF⟩, hzx⟩ ↦ hzx ▸ (hleft x hxK).symm ▸ hxF⟩
  exact hpre ▸ ((hK.inter_right hF).image L.continuous).isClosed.preimage continuous_subtype_val

/-- **Mañé's Projection Theorem (existence and continuous inverse)**: For any compact subset $K$
of a real normed space $X$ and any $m \in \mathbb{N}$ satisfying
$2 \overline{\dim}_{\mathrm{B}}(K) < m$, there exists a continuous linear map
$L : X \to \mathbb{R}^m$ injective on $K$ admitting a continuous inverse on $L(K)$. -/
theorem exists_continuousLinearMap_injOn_of_two_mul_upperBoxDim_lt {K : Set X} {m : ℕ}
    (hK : IsCompact K) (hdim : 2 * upperBoxDim K < (m : ℝ≥0∞)) :
    ∃ L : X →L[ℝ] EuclideanSpace ℝ (Fin m), Set.InjOn L K ∧
      ∃ L_inv : EuclideanSpace ℝ (Fin m) → X,
        Set.MapsTo L_inv (L '' K) K ∧ ContinuousOn L_inv (L '' K) ∧
        (∀ x ∈ K, L_inv (L x) = x) ∧ (∀ z ∈ L '' K, L (L_inv z) = z) :=
  let ⟨L, hL⟩ := (dense_injOn_continuousLinearMap_of_two_mul_upperBoxDim_lt hK hdim).nonempty
  ⟨L, hL, exists_continuousOn_inverse_of_isCompact_injOn hK hL⟩

/-- **Mañé's Projection Theorem (real-valued box-dimension density)**: For any compact subset $K$
of finite upper box-counting dimension in a real normed space $X$ and any $m \in \mathbb{N}$ with
$2 \overline{\dim}^{\mathrm{log}}_{\mathrm{B}}(K) < m$, the continuous linear maps
$L : X \to \mathbb{R}^m$ injective on $K$ are dense in the operator norm topology. -/
theorem dense_injOn_continuousLinearMap_of_two_mul_realUpperBoxDim_lt {K : Set X} {m : ℕ}
    (hK : IsCompact K) (hfin : HasFiniteUpperBoxDim K) (hdim : 2 * realUpperBoxDim K < (m : ℝ)) :
    Dense {L : X →L[ℝ] EuclideanSpace ℝ (Fin m) | Set.InjOn L K} :=
  dense_injOn_continuousLinearMap_of_two_mul_upperBoxDim_lt hK
    (two_mul_upperBoxDim_lt_of_realUpperBoxDim_lt hfin hdim)

/-- **Mañé's Projection Theorem (real-valued box-dimension existence and inverse)**: For any
compact subset $K$ of finite upper box-counting dimension in a real normed space $X$ and any
$m \in \mathbb{N}$ with $2 \overline{\dim}^{\mathrm{log}}_{\mathrm{B}}(K) < m$, there exists a
continuous linear map $L : X \to \mathbb{R}^m$ injective on $K$ admitting a continuous inverse on
$L(K)$. -/
theorem exists_continuousLinearMap_injOn_of_two_mul_realUpperBoxDim_lt {K : Set X} {m : ℕ}
    (hK : IsCompact K) (hfin : HasFiniteUpperBoxDim K) (hdim : 2 * realUpperBoxDim K < (m : ℝ)) :
    ∃ L : X →L[ℝ] EuclideanSpace ℝ (Fin m), Set.InjOn L K ∧
      ∃ L_inv : EuclideanSpace ℝ (Fin m) → X,
        Set.MapsTo L_inv (L '' K) K ∧ ContinuousOn L_inv (L '' K) ∧
        (∀ x ∈ K, L_inv (L x) = x) ∧ (∀ z ∈ L '' K, L (L_inv z) = z) :=
  exists_continuousLinearMap_injOn_of_two_mul_upperBoxDim_lt hK
    (two_mul_upperBoxDim_lt_of_realUpperBoxDim_lt hfin hdim)

end ManeProjection

/-! ### 5. Base Cases and Dimension-Sharpness Obstructions -/

section Sharpness

/-- Zero-dimensional obstruction: if $K \subseteq X$ contains two distinct points $x \ne y$, then
no continuous linear map $L : X \to \mathbb{R}^0$ is injective on $K$. -/
theorem not_exists_continuousLinearMap_injOn_zero_of_nontrivial
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {x y : X} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    ¬ ∃ L : X →L[ℝ] EuclideanSpace ℝ (Fin 0), Set.InjOn L K :=
  fun ⟨L, hL⟩ ↦ hxy (hL hx hy (Subsingleton.elim (L x) (L y)))

private noncomputable def unitCircleParam (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma continuous_unitCircleParam : Continuous unitCircleParam :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi (Fin.forall_fin_two.mpr ⟨Real.continuous_cos, Real.continuous_sin⟩))

private lemma norm_unitCircleParam (θ : ℝ) : ‖unitCircleParam θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖Real.cos θ‖ ^ 2 + ‖Real.sin θ‖ ^ 2) = 1; simp [Real.cos_sq_add_sin_sq]

/-- Sharpness of $2 \overline{\dim}_{\mathrm{B}}(K) < m$ at $m = 1$: on the unit circle
$S^1 = \{z \in \mathbb{R}^2 : \|z\| = 1\}$ (which is compact of box-counting dimension $1$,
violating $2 \cdot 1 < 1$), no continuous map $f : \mathbb{R}^2 \to \mathbb{R}$ is injective on
$S^1$. -/
theorem not_exists_continuous_injOn_unitCircle_real :
    ¬ ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      Continuous f ∧ Set.InjOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rintro ⟨f, hf_cont, hf_inj⟩
  let g : ℝ → ℝ := fun θ ↦ f (unitCircleParam θ) - f (-unitCircleParam θ)
  have hg_cont : Continuous g :=
    (hf_cont.comp continuous_unitCircleParam).sub (hf_cont.comp continuous_unitCircleParam.neg)
  have hpi_eq : unitCircleParam Real.pi = -unitCircleParam 0 := by
    ext i; refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ k.elim0) j) i
    · change Real.cos Real.pi = -Real.cos 0; simp
    · change Real.sin Real.pi = -Real.sin 0; simp
  have hg_pi : g Real.pi = -g 0 := by dsimp [g]; rw [hpi_eq, neg_neg]; ring
  have h0_mem : (0 : ℝ) ∈ g '' Set.Icc 0 Real.pi := by
    rcases le_total (g 0) 0 with hle | hge
    · exact intermediate_value_Icc Real.pi_pos.le hg_cont.continuousOn
        ⟨hle, by rw [hg_pi]; linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hg_cont.continuousOn
        ⟨by rw [hg_pi]; linarith, hge⟩
  rcases h0_mem with ⟨θ, _, hgθ⟩
  have hmem_pos : unitCircleParam θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; exact norm_unitCircleParam θ
  have hmem_neg : -unitCircleParam θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_neg]; exact norm_unitCircleParam θ
  have hne : unitCircleParam θ ≠ -unitCircleParam θ := fun heq ↦ by
    have hnorm2 : ‖unitCircleParam θ - (-unitCircleParam θ)‖ = 2 := by
      rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat, norm_unitCircleParam, mul_one]
    rw [← heq, sub_self, norm_zero] at hnorm2; norm_num at hnorm2
  exact hne (hf_inj hmem_pos hmem_neg (sub_eq_zero.mp hgθ))

end Sharpness

end Metric

end
