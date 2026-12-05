module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic
public import PaperLib.Probability.RandomMatrix.InhomogeneousBernoulliNormCore1

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace PaperLib.Probability.RandomMatrix.InhomogeneousBernoulliNorm

/-!
# Trace-Moment and Symmetrization Core for Inhomogeneous Random Matrices

This module develops the intermediate trace-moment and symmetrization results used for
spectral norm bounds of inhomogeneous symmetric random matrices.

## Main results

- `radAvg_opNorm_pow_two_mul_le`, `radAvg_trace_pow_two_mul_le`: `2p`-th operator-norm and
  trace moment bounds for `(2p) × (2p)` symmetric Rademacher matrices via a `1/4`-net argument.
- `canonicalEvenWalkCount_le`: combinatorial upper bound on canonical even closed walk counts.
- `integral_walk_prod_le_of_symm_dist`, `sum_shape_weights_le`,
  `integral_trace_pow_two_mul_le_of_symm_dist`: trace `2p`-th moment bound for symmetric
  random matrices with independent bounded entries having vanishing odd moments.
- `integral_opNorm_pow_two_mul_le_symm`, `iIndepFun_symmetrized_upperEntry`,
  `integral_symmetrized_odd_pow_eq_zero`, `integral_symmetrized_sq_eq_two_mul`:
  symmetrization inequality for `2p`-th operator-norm moments and independence/moment
  identities for the symmetrized matrix `X₁ - X₂`.
-/

/-! ### Rademacher `1/4`-Net Bounds and Canonical Even Walk Counts -/

/-- Bilinear `1/4`-net bound for the `ℓ²` operator norm of a real matrix. -/
lemma l2_opNorm_le_two_mul_of_quarter_net {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (N : Finset (EuclideanSpace ℝ (Fin d)))
    (hN_ball : ∀ x ∈ N, ‖x‖ ≤ 1)
    (hN_cover : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ N, ∀ y ∈ N, |⟪x, A.toEuclideanLin y⟫| ≤ M) :
    ‖A‖ ≤ 2 * M := by
  set T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hAT : ‖A‖ = ‖T‖ := rfl
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      |⟪x, T y⟫| ≤ M + (1 / 2) * ‖T‖ := by
    intro x y hx hy
    obtain ⟨x', hx'N, hxx'⟩ := hN_cover x hx
    obtain ⟨y', hy'N, hyy'⟩ := hN_cover y hy
    have hy' : ‖y'‖ ≤ 1 := hN_ball y' hy'N
    have hdecomp : ⟪x, T y⟫ = ⟪x', T y'⟫ + ⟪x - x', T y'⟫ + ⟪x, T (y - y')⟫ := by
      rw [inner_sub_left, map_sub, inner_sub_right]
      ring
    have h1 : |⟪x', T y'⟫| ≤ M := hbound x' hx'N y' hy'N
    have h2 : |⟪x - x', T y'⟫| ≤ (1 / 4) * ‖T‖ := by
      calc |⟪x - x', T y'⟫|
          ≤ ‖x - x'‖ * ‖T y'‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x - x'‖ * (‖T‖ * ‖y'‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm y') (norm_nonneg _)
        _ ≤ (1 / 4) * (‖T‖ * 1) := by gcongr
        _ = (1 / 4) * ‖T‖ := by ring
    have h3 : |⟪x, T (y - y')⟫| ≤ (1 / 4) * ‖T‖ := by
      calc |⟪x, T (y - y')⟫|
          ≤ ‖x‖ * ‖T (y - y')‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖T‖ * ‖y - y'‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
        _ ≤ 1 * (‖T‖ * (1 / 4)) := by gcongr
        _ = (1 / 4) * ‖T‖ := by ring
    calc |⟪x, T y⟫|
        = |⟪x', T y'⟫ + ⟪x - x', T y'⟫ + ⟪x, T (y - y')⟫| := by rw [hdecomp]
      _ ≤ |⟪x', T y'⟫ + ⟪x - x', T y'⟫| + |⟪x, T (y - y')⟫| := abs_add_le _ _
      _ ≤ |⟪x', T y'⟫| + |⟪x - x', T y'⟫| + |⟪x, T (y - y')⟫| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ M + (1 / 4) * ‖T‖ + (1 / 4) * ‖T‖ := by linarith
      _ = M + (1 / 2) * ‖T‖ := by ring
  have hT_le : ‖T‖ ≤ M + (1 / 2) * ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (by positivity) fun y => ?_
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      set u : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
      have hu : ‖u‖ ≤ 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hy_pos.ne']
      have hTu : ‖T u‖ ≤ M + (1 / 2) * ‖T‖ := by
        by_cases hTu0 : T u = 0
        · simp only [hTu0, norm_zero, one_div]
          positivity
        · have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu0
          set v : EuclideanSpace ℝ (Fin d) := ‖T u‖⁻¹ • T u
          have hv : ‖v‖ ≤ 1 := by
            simp [v, norm_smul, inv_mul_cancel₀ hTu_pos.ne']
          have hv_inner : ⟪v, T u⟫ = ‖T u‖ := by
            simp [v, inner_smul_left, sq, inv_mul_cancel_left₀ hTu_pos.ne']
          calc ‖T u‖
              = |⟪v, T u⟫| := by rw [hv_inner, abs_of_nonneg (norm_nonneg _)]
            _ ≤ M + (1 / 2) * ‖T‖ := hinner v u hv hu
      have hTy : ‖T y‖ = ‖y‖ * ‖T u‖ := by
        have hy_eq : y = ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hy_pos.ne']
        conv_lhs => rw [hy_eq, map_smul, norm_smul, Real.norm_of_nonneg hy_pos.le]
      rw [hTy]
      nlinarith
  linarith

/-- Quadratic form of `radMatrix ω` as a Rademacher linear form with squared coefficient sum `≤ 2`
whenever `‖x‖ ≤ 1` and `‖y‖ ≤ 1`. -/
lemma exists_radMatrix_inner_coeffs {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ a : Sym2 (Fin d) → ℝ,
      (∑ e : Sym2 (Fin d), (a e) ^ 2 ≤ 2) ∧
      ∀ ω : Sym2 (Fin d) → Bool,
        ⟪x, (radMatrix ω).toEuclideanLin y⟫ = ∑ e : Sym2 (Fin d), a e * rademacherSign (ω e) := by
  refine ⟨fun e => ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => s(p.1, p.2) = e),
    x p.1 * y p.2, ?_, ?_⟩
  · have hx_sq : ∑ i : Fin d, (x i) ^ 2 ≤ 1 := by
      have h1 : ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg x]
    have hy_sq : ∑ j : Fin d, (y j) ^ 2 ≤ 1 := by
      have h1 : ‖y‖ ^ 2 = ∑ j : Fin d, (y j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg y]
    calc
      ∑ e : Sym2 (Fin d),
          (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => s(p.1, p.2) = e),
            x p.1 * y p.2) ^ 2
          ≤ ∑ e : Sym2 (Fin d),
              2 * ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => s(p.1, p.2) = e),
                (x p.1 * y p.2) ^ 2 := by
        apply Finset.sum_le_sum
        intro e _
        induction e using Sym2.ind with
        | _ i j =>
          by_cases hij : i = j
          · subst hij
            have hfilt : Finset.univ.filter (fun p : Fin d × Fin d => s(p.1, p.2) = s(i, i)) =
                {(i, i)} := by
              ext ⟨a, b⟩
              simp
            rw [hfilt]
            simp only [Finset.sum_singleton]
            nlinarith [sq_nonneg (x i * y i)]
          · have hfilt : Finset.univ.filter (fun p : Fin d × Fin d => s(p.1, p.2) = s(i, j)) =
                {(i, j), (j, i)} := by
              ext ⟨a, b⟩
              simp
            have hne : (i, j) ≠ (j, i) := fun h => hij (Prod.mk.inj h).1
            rw [hfilt, Finset.sum_pair hne, Finset.sum_pair hne]
            nlinarith [sq_nonneg (x i * y j - x j * y i)]
      _ = 2 * ∑ e : Sym2 (Fin d),
            ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => s(p.1, p.2) = e),
              (x p.1 * y p.2) ^ 2 := by
        rw [← Finset.mul_sum]
      _ = 2 * ∑ p : Fin d × Fin d, (x p.1 * y p.2) ^ 2 := by
        rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      _ = 2 * ((∑ i : Fin d, (x i) ^ 2) * (∑ j : Fin d, (y j) ^ 2)) := by
        rw [Fintype.sum_prod_type]
        simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 2 := by
        have hx0 : 0 ≤ ∑ i : Fin d, (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hy0 : 0 ≤ ∑ j : Fin d, (y j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
  · intro ω
    calc
      ⟪x, (radMatrix ω).toEuclideanLin y⟫
          = ∑ i : Fin d, ((radMatrix ω).toEuclideanLin y) i * x i := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      _ = ∑ i : Fin d, ∑ j : Fin d, x i * y j * rademacherSign (ω s(i, j)) := by
        apply Finset.sum_congr rfl
        intro i _
        have hmv : ((radMatrix ω).toEuclideanLin y) i =
            ∑ j : Fin d, rademacherSign (ω s(i, j)) * y j := by
          simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, radMatrix]
        rw [hmv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ p : Fin d × Fin d, x p.1 * y p.2 * rademacherSign (ω s(p.1, p.2)) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ e : Sym2 (Fin d),
            ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => s(p.1, p.2) = e),
              x p.1 * y p.2 * rademacherSign (ω s(p.1, p.2)) := by
        rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      _ = ∑ e : Sym2 (Fin d),
            (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => s(p.1, p.2) = e),
              x p.1 * y p.2) * rademacherSign (ω e) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp]

/-- Upper bound on the `2p`-th operator-norm moment of the `(2p) × (2p)` Rademacher matrix. -/
lemma radAvg_opNorm_pow_two_mul_le {p : ℕ} (hp : 0 < p) :
    radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool => ‖radMatrix ω‖ ^ (2 * p)) ≤
      (1458 : ℝ) ^ (2 * p) * (p : ℝ) ^ p := by
  obtain ⟨N, hN_ball, hN_cover, hN_card⟩ := exists_quarter_net_closedBall (2 * p)
  have h2p_ne : 2 * p ≠ 0 := by omega
  have hpointwise : ∀ ω : Sym2 (Fin (2 * p)) → Bool,
      ‖radMatrix ω‖ ^ (2 * p) ≤
        (2 : ℝ) ^ (2 * p) *
          ∑ x ∈ N, ∑ y ∈ N, ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p) := by
    intro ω
    set S : ℝ := ∑ x ∈ N, ∑ y ∈ N, ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p)
    have hterm_nonneg : ∀ x y, 0 ≤ ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p) := fun x y => by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) p
    have hS_nonneg : 0 ≤ S :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hterm_nonneg x y
    set M : ℝ := S ^ ((1 : ℝ) / (2 * p : ℕ))
    have hM_nonneg : 0 ≤ M := Real.rpow_nonneg hS_nonneg _
    have hM_pow : M ^ (2 * p) = S := by
      dsimp [M]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS_nonneg]
      have hne : ((2 * p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2p_ne
      rw [one_div_mul_cancel hne, Real.rpow_one]
    have hbound : ∀ x ∈ N, ∀ y ∈ N, |⟪x, (radMatrix ω).toEuclideanLin y⟫| ≤ M := by
      intro x hx y hy
      refine le_of_pow_le_pow_left₀ h2p_ne hM_nonneg ?_
      rw [hM_pow, pow_mul, sq_abs, ← pow_mul]
      have h1 : ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p) ≤
          ∑ y' ∈ N, ⟪x, (radMatrix ω).toEuclideanLin y'⟫ ^ (2 * p) :=
        Finset.single_le_sum (fun y' _ => hterm_nonneg x y') hy
      have h2 : ∑ y' ∈ N, ⟪x, (radMatrix ω).toEuclideanLin y'⟫ ^ (2 * p) ≤ S :=
        Finset.single_le_sum (fun x' _ => Finset.sum_nonneg fun y' _ => hterm_nonneg x' y') hx
      exact le_trans h1 h2
    have hnorm : ‖radMatrix ω‖ ≤ 2 * M :=
      l2_opNorm_le_two_mul_of_quarter_net (radMatrix ω) N hN_ball hN_cover hM_nonneg hbound
    calc
      ‖radMatrix ω‖ ^ (2 * p) ≤ (2 * M) ^ (2 * p) :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm (2 * p)
      _ = (2 : ℝ) ^ (2 * p) * M ^ (2 * p) := mul_pow 2 M (2 * p)
      _ = (2 : ℝ) ^ (2 * p) * S := by rw [hM_pow]
  have hterm : ∀ x ∈ N, ∀ y ∈ N,
      radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool => ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p)) ≤
        (2 : ℝ) ^ p * (6 : ℝ) ^ (2 * p) * (p : ℝ) ^ p := by
    intro x hx y hy
    obtain ⟨a, ha_sum, ha_eq⟩ := exists_radMatrix_inner_coeffs x y (hN_ball x hx) (hN_ball y hy)
    let b : Sym2 (Fin (2 * p)) → ℝ := fun e => a e / Real.sqrt 2
    have hb_sum : ∑ e : Sym2 (Fin (2 * p)), (b e) ^ 2 ≤ 1 := by
      have hsq : ∀ e, (b e) ^ 2 = (a e) ^ 2 / 2 := fun e => by
        simp [b, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simp_rw [hsq, ← Finset.sum_div]
      linarith
    have hlin : ∀ ω : Sym2 (Fin (2 * p)) → Bool,
        ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p) =
          (2 : ℝ) ^ p * (∑ e : Sym2 (Fin (2 * p)), b e * rademacherSign (ω e)) ^ (2 * p) := by
      intro ω
      have h1 : ⟪x, (radMatrix ω).toEuclideanLin y⟫ =
          Real.sqrt 2 * ∑ e : Sym2 (Fin (2 * p)), b e * rademacherSign (ω e) := by
        rw [ha_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
        dsimp [b]
        field_simp [hsqrt]
      rw [h1, mul_pow, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have havg_eq :
        radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool => ⟪x,
            (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p)) =
          (2 : ℝ) ^ p *
            radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool =>
              (∑ e : Sym2 (Fin (2 * p)), b e * rademacherSign (ω e)) ^ (2 * p)) := by
      unfold radAvg
      have hsum_eq :
          ∑ ω : Sym2 (Fin (2 * p)) → Bool, ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p) =
            (2 : ℝ) ^ p *
              ∑ ω : Sym2 (Fin (2 * p)) → Bool,
                (∑ e : Sym2 (Fin (2 * p)), b e * rademacherSign (ω e)) ^ (2 * p) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => hlin ω
      rw [hsum_eq]
      ring
    rw [havg_eq]
    have hrad := radAvg_linear_pow_two_mul_le hp b hb_sum
    have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ p := by positivity
    calc
      (2 : ℝ) ^ p *
          radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool =>
            (∑ e : Sym2 (Fin (2 * p)), b e * rademacherSign (ω e)) ^ (2 * p))
        ≤ (2 : ℝ) ^ p * ((6 : ℝ) ^ (2 * p) * (p : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left hrad h2p
      _ = (2 : ℝ) ^ p * (6 : ℝ) ^ (2 * p) * (p : ℝ) ^ p := by ring
  have havg_le :
      radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool => ‖radMatrix ω‖ ^ (2 * p)) ≤
        (2 : ℝ) ^ (2 * p) *
          ∑ x ∈ N, ∑ y ∈ N,
            radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool =>
              ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p)) := by
    unfold radAvg
    have hc_nonneg : (0 : ℝ) ≤ ((Fintype.card (Sym2 (Fin (2 * p)) → Bool) : ℝ))⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have hswap :
        ∑ ω : Sym2 (Fin (2 * p)) → Bool,
            ∑ x ∈ N, ∑ y ∈ N, ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p) =
          ∑ x ∈ N, ∑ y ∈ N,
            ∑ ω : Sym2 (Fin (2 * p)) → Bool, ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hrhs_eq :
        (2 : ℝ) ^ (2 * p) *
            ∑ x ∈ N, ∑ y ∈ N,
              ((Fintype.card (Sym2 (Fin (2 * p)) → Bool) : ℝ))⁻¹ *
                ∑ ω : Sym2 (Fin (2 * p)) → Bool,
                  ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p) =
          ((Fintype.card (Sym2 (Fin (2 * p)) → Bool) : ℝ))⁻¹ *
            ∑ ω : Sym2 (Fin (2 * p)) → Bool,
              (2 : ℝ) ^ (2 * p) *
                ∑ x ∈ N, ∑ y ∈ N, ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p) := by
      rw [← Finset.mul_sum, hswap]
      trans (2 : ℝ) ^ (2 * p) *
          (((Fintype.card (Sym2 (Fin (2 * p)) → Bool) : ℝ))⁻¹ *
            ∑ x ∈ N, ∑ y ∈ N,
              ∑ ω : Sym2 (Fin (2 * p)) → Bool, ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p))
      · congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
      · ring
    rw [hrhs_eq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => hpointwise ω) hc_nonneg
  have hsum_le :
      ∑ x ∈ N, ∑ y ∈ N,
          radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool =>
            ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p)) ≤
        (N.card : ℝ) * (N.card : ℝ) * ((2 : ℝ) ^ p * (6 : ℝ) ^ (2 * p) * (p : ℝ) ^ p) := by
    calc
      ∑ x ∈ N, ∑ y ∈ N,
          radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool =>
            ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p))
        ≤ ∑ x ∈ N, ∑ _y ∈ N, ((2 : ℝ) ^ p * (6 : ℝ) ^ (2 * p) * (p : ℝ) ^ p) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hterm x hx y hy
      _ = (N.card : ℝ) * ((N.card : ℝ) * ((2 : ℝ) ^ p * (6 : ℝ) ^ (2 * p) * (p : ℝ) ^ p)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (N.card : ℝ) * (N.card : ℝ) * ((2 : ℝ) ^ p * (6 : ℝ) ^ (2 * p) * (p : ℝ) ^ p) := by
          ring
  have hcard_real : (N.card : ℝ) ≤ (9 : ℝ) ^ (2 * p) := by
    exact_mod_cast hN_card
  have hconst_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ p * (6 : ℝ) ^ (2 * p) * (p : ℝ) ^ p := by
    positivity
  have hNsq : (N.card : ℝ) * (N.card : ℝ) ≤ (9 : ℝ) ^ (2 * p) * (9 : ℝ) ^ (2 * p) :=
    mul_le_mul hcard_real hcard_real (Nat.cast_nonneg _) (by positivity)
  have hpow_const :
      (2 : ℝ) ^ (2 * p) * ((9 : ℝ) ^ (2 * p) * (9 : ℝ) ^ (2 * p)) *
          ((2 : ℝ) ^ p * (6 : ℝ) ^ (2 * p)) ≤
        (1458 : ℝ) ^ (2 * p) := by
    have hlhs :
        (2 : ℝ) ^ (2 * p) * ((9 : ℝ) ^ (2 * p) * (9 : ℝ) ^ (2 * p)) *
            ((2 : ℝ) ^ p * (6 : ℝ) ^ (2 * p)) =
          (1889568 : ℝ) ^ p := by
      have h1 : (2 : ℝ) ^ (2 * p) = (4 : ℝ) ^ p := by rw [pow_mul]; norm_num
      have h2 : (9 : ℝ) ^ (2 * p) = (81 : ℝ) ^ p := by rw [pow_mul]; norm_num
      have h3 : (6 : ℝ) ^ (2 * p) = (36 : ℝ) ^ p := by rw [pow_mul]; norm_num
      rw [h1, h2, h3]
      calc
        (4 : ℝ) ^ p * ((81 : ℝ) ^ p * (81 : ℝ) ^ p) * ((2 : ℝ) ^ p * (36 : ℝ) ^ p)
          = (4 * (81 * 81) * (2 * 36) : ℝ) ^ p := by
            rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
        _ = (1889568 : ℝ) ^ p := by norm_num
    have hrhs : (1458 : ℝ) ^ (2 * p) = (2125764 : ℝ) ^ p := by
      rw [pow_mul]
      norm_num
    rw [hlhs, hrhs]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) p
  calc
    radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool => ‖radMatrix ω‖ ^ (2 * p))
      ≤ (2 : ℝ) ^ (2 * p) *
          ∑ x ∈ N, ∑ y ∈ N,
            radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool =>
              ⟪x, (radMatrix ω).toEuclideanLin y⟫ ^ (2 * p)) := havg_le
    _ ≤ (2 : ℝ) ^ (2 * p) *
          ((N.card : ℝ) * (N.card : ℝ) * ((2 : ℝ) ^ p * (6 : ℝ) ^ (2 * p) * (p : ℝ) ^ p)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (2 : ℝ) ^ (2 * p) *
          ((9 : ℝ) ^ (2 * p) * (9 : ℝ) ^ (2 * p) *
            ((2 : ℝ) ^ p * (6 : ℝ) ^ (2 * p) * (p : ℝ) ^ p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNsq hconst_nonneg) (by positivity)
    _ = ((2 : ℝ) ^ (2 * p) * ((9 : ℝ) ^ (2 * p) * (9 : ℝ) ^ (2 * p)) *
          ((2 : ℝ) ^ p * (6 : ℝ) ^ (2 * p))) * (p : ℝ) ^ p := by ring
    _ ≤ (1458 : ℝ) ^ (2 * p) * (p : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right hpow_const (by positivity)

/-- Upper bound on the `2p`-th trace moment of the `(2p) × (2p)` symmetric Rademacher matrix. -/
lemma radAvg_trace_pow_two_mul_le {p : ℕ} (hp : 0 < p) :
    radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool => ((radMatrix ω) ^ (2 * p)).trace) ≤
      (2 * p : ℝ) * (1458 : ℝ) ^ (2 * p) * (p : ℝ) ^ p := by
  calc
    radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool => ((radMatrix ω) ^ (2 * p)).trace)
        ≤ radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool =>
            ((2 * p : ℕ) : ℝ) * ‖radMatrix ω‖ ^ (2 * p)) := by
          unfold radAvg
          gcongr with ω _
          exact trace_pow_two_mul_le_card_mul_opNorm_pow (radMatrix ω) (isSymm_radMatrix ω) p
    _ = (2 * p : ℝ) * radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool => ‖radMatrix ω‖ ^ (2 * p)) := by
          unfold radAvg
          rw [← Finset.mul_sum]
          push_cast
          ring
    _ ≤ (2 * p : ℝ) * ((1458 : ℝ) ^ (2 * p) * (p : ℝ) ^ p) := by
          exact mul_le_mul_of_nonneg_left (radAvg_opNorm_pow_two_mul_le hp) (by positivity)
    _ = (2 * p : ℝ) * (1458 : ℝ) ^ (2 * p) * (p : ℝ) ^ p := by ring

/-- Key combinatorial walk-count bound: for every `p ≥ 1` and `1 ≤ m ≤ p + 1`,
`canonicalEvenWalkCount p m ≤ 2916 ^ (2 * p) * p ^ (p + 1 - m)`. -/
lemma canonicalEvenWalkCount_le {p m : ℕ} (hp : 0 < p) (hm1 : 1 ≤ m) (hmp : m ≤ p + 1) :
    (canonicalEvenWalkCount p m : ℝ) ≤ (2916 : ℝ) ^ (2 * p) * (p : ℝ) ^ (p + 1 - m) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp_pos m
  have hterm :
      (canonicalEvenWalkCount p m : ℝ) * (p : ℝ) ^ m ≤
        (2 * (p : ℝ)) * (1458 : ℝ) ^ (2 * p) * (p : ℝ) ^ p := by
    calc
      (canonicalEvenWalkCount p m : ℝ) * (p : ℝ) ^ m
          ≤ ∑ k ∈ Finset.Icc 1 (p + 1), (canonicalEvenWalkCount p k : ℝ) * (p : ℝ) ^ k :=
        Finset.single_le_sum
          (f := fun k => (canonicalEvenWalkCount p k : ℝ) * (p : ℝ) ^ k)
          (fun k _ => by positivity) (Finset.mem_Icc.mpr ⟨hm1, hmp⟩)
      _ ≤ radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool => ((radMatrix ω) ^ (2 * p)).trace) :=
        sum_canonicalEvenWalkCount_mul_pow_le_radAvg_trace hp
      _ ≤ (2 * (p : ℝ)) * (1458 : ℝ) ^ (2 * p) * (p : ℝ) ^ p :=
        radAvg_trace_pow_two_mul_le hp
  have h2_le : (2 : ℝ) * (1458 : ℝ) ^ (2 * p) ≤ (2916 : ℝ) ^ (2 * p) := by
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * p) := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (2 * p) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (2 : ℝ) * (1458 : ℝ) ^ (2 * p)
          ≤ (2 : ℝ) ^ (2 * p) * (1458 : ℝ) ^ (2 * p) := by gcongr
      _ = (2 * 1458 : ℝ) ^ (2 * p) := (mul_pow 2 1458 (2 * p)).symm
      _ = (2916 : ℝ) ^ (2 * p) := by norm_num
  have hpow : (p : ℝ) ^ (p + 1) = (p : ℝ) ^ (p + 1 - m) * (p : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmp]
  apply le_of_mul_le_mul_right _ hpm_pos
  calc
    (canonicalEvenWalkCount p m : ℝ) * (p : ℝ) ^ m
        ≤ (2 * (p : ℝ)) * (1458 : ℝ) ^ (2 * p) * (p : ℝ) ^ p := hterm
    _ = ((2 : ℝ) * (1458 : ℝ) ^ (2 * p)) * (p : ℝ) ^ (p + 1) := by
      rw [pow_succ]; ring
    _ ≤ (2916 : ℝ) ^ (2 * p) * (p : ℝ) ^ (p + 1) := by gcongr
    _ = (2916 : ℝ) ^ (2 * p) * (p : ℝ) ^ (p + 1 - m) * (p : ℝ) ^ m := by
      rw [hpow]; ring

/-! ### Section 4: Moment Bound for Symmetrically Distributed Bounded Matrices -/

/-- For a bounded random variable `Z` with `|Z| ≤ M` a.s., `E[Z^(2a)] ≤ M^(2a - 2) * E[Z^2]`
for every `a ≥ 1`. -/
lemma integral_pow_two_mul_le_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hZ_meas : AEMeasurable Z μ) (hZ_bdd : ∀ᵐ ω ∂μ, |Z ω| ≤ M) {a : ℕ} (ha : 1 ≤ a) :
    ∫ ω, (Z ω) ^ (2 * a) ∂μ ≤ M ^ (2 * a - 2) * ∫ ω, (Z ω) ^ 2 ∂μ := by
  have hint_pow : Integrable (fun ω => (Z ω) ^ (2 * a)) μ := by
    refine Integrable.of_bound (hZ_meas.pow_const (2 * a)).aestronglyMeasurable (M ^ (2 * a)) ?_
    filter_upwards [hZ_bdd] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω (2 * a)
  have hint_sq : Integrable (fun ω => (Z ω) ^ 2) μ := by
    refine Integrable.of_bound (hZ_meas.pow_const 2).aestronglyMeasurable (M ^ 2) ?_
    filter_upwards [hZ_bdd] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hle : ∀ᵐ ω ∂μ, (Z ω) ^ (2 * a) ≤ M ^ (2 * a - 2) * (Z ω) ^ 2 := by
    filter_upwards [hZ_bdd] with ω hω
    calc
      (Z ω) ^ (2 * a) = (Z ω) ^ (2 * a - 2) * (Z ω) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ |Z ω| ^ (2 * a - 2) * (Z ω) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← abs_pow]
        exact le_abs_self _
      _ ≤ M ^ (2 * a - 2) * (Z ω) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hω _) (sq_nonneg _)
  calc
    ∫ ω, (Z ω) ^ (2 * a) ∂μ ≤ ∫ ω, M ^ (2 * a - 2) * (Z ω) ^ 2 ∂μ :=
      integral_mono_ae hint_pow (hint_sq.const_mul _) hle
    _ = M ^ (2 * a - 2) * ∫ ω, (Z ω) ^ 2 ∂μ := integral_const_mul _ _

/-- Single-walk expectation bound for a symmetric random matrix `Y` with independent symmetrically
distributed bounded entries: odd walks have expectation `0`, and even walks satisfy
`E[∏_t Y_{u(t), u(t+1)}] ≤ M^(2p - 2|E(u)|) ∏_{e ∈ E(u)} E[Y_e^2]`. -/
lemma integral_walk_prod_le_of_symm_dist {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p : ℕ} (hp : 1 ≤ p)
    {Y : Ω → Matrix (Fin n) (Fin n) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hY_meas : AEStronglyMeasurable Y μ)
    (hY_symm : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    (hY_ind : iIndepFun (fun e : Sym2 (Fin n) => fun ω => upperEntry (Y ω) e) μ)
    (hY_bdd : ∀ i j, ∀ᵐ ω ∂μ, |Y ω i j| ≤ M)
    (hY_odd : ∀ e : Sym2 (Fin n), ∀ a : ℕ, ∫ ω, (upperEntry (Y ω) e) ^ (2 * a + 1) ∂μ = 0)
    (u : Fin (2 * p) → Fin n) :
    ∫ ω, ∏ t : Fin (2 * p), Y ω (u t) (u (nextIdx (by omega) t)) ∂μ ≤
      if IsEvenWalk (by omega : 0 < 2 * p) u then
        M ^ (2 * p - 2 * (walkEdgeSet (by omega : 0 < 2 * p) u).card) *
          ∏ e ∈ walkEdgeSet (by omega : 0 < 2 * p) u, ∫ ω, (upperEntry (Y ω) e) ^ 2 ∂μ
      else 0 := by
  have hk : 0 < 2 * p := by omega
  have h_ae_eq :
      (fun ω => ∏ t : Fin (2 * p), Y ω (u t) (u (nextIdx hk t))) =ᵐ[μ]
      (fun ω => ∏ e ∈ walkEdgeSet hk u, (upperEntry (Y ω) e) ^ (walkEdgeMult hk u e)) := by
    filter_upwards [hY_symm] with ω hω
    exact prod_walk_eq_prod_edgeSet hk hω u
  rw [integral_congr_ae h_ae_eq]
  have h_meas_entry : ∀ e : Sym2 (Fin n), AEStronglyMeasurable (fun ω => upperEntry (Y ω) e) μ := by
    intro e
    refine Sym2.ind (fun i j => ?_) e
    have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A (min i j) (max i j)) :=
      (continuous_apply (max i j)).comp (continuous_apply (min i j))
    exact hcont.comp_aestronglyMeasurable hY_meas
  have h_bdd_entry : ∀ e : Sym2 (Fin n), ∀ᵐ ω ∂μ, |upperEntry (Y ω) e| ≤ M := by
    intro e
    refine Sym2.ind (fun i j => ?_) e
    exact hY_bdd (min i j) (max i j)
  have h_ind_pow :
      iIndepFun (fun e : Sym2 (Fin n) => fun ω => (upperEntry (Y ω) e) ^ (walkEdgeMult hk u e)) μ :=
    hY_ind.comp (fun e x => x ^ (walkEdgeMult hk u e))
      (fun e => measurable_id.pow_const (walkEdgeMult hk u e))
  have h_meas_pow :
      ∀ e : Sym2 (Fin n),
        AEStronglyMeasurable (fun ω => (upperEntry (Y ω) e) ^ (walkEdgeMult hk u e)) μ :=
    fun e => (continuous_pow (walkEdgeMult hk u e)).comp_aestronglyMeasurable (h_meas_entry e)
  have h_mult_zero : ∀ e : Sym2 (Fin n), e ∉ walkEdgeSet hk u → walkEdgeMult hk u e = 0 := by
    intro e he
    rw [walkEdgeMult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ ht
    exact he (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
  have h_prod_univ : ∀ ω,
      ∏ e ∈ walkEdgeSet hk u, (upperEntry (Y ω) e) ^ (walkEdgeMult hk u e) =
      ∏ e : Sym2 (Fin n), (upperEntry (Y ω) e) ^ (walkEdgeMult hk u e) := by
    intro ω
    refine Finset.prod_subset (Finset.subset_univ _) fun e _ he => ?_
    rw [h_mult_zero e he, pow_zero]
  simp_rw [h_prod_univ]
  rw [h_ind_pow.integral_fun_prod_eq_prod_integral h_meas_pow]
  have h_int_prod_subset :
      ∏ e : Sym2 (Fin n), ∫ ω, (upperEntry (Y ω) e) ^ (walkEdgeMult hk u e) ∂μ =
      ∏ e ∈ walkEdgeSet hk u, ∫ ω, (upperEntry (Y ω) e) ^ (walkEdgeMult hk u e) ∂μ := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun e _ he => ?_).symm
    rw [h_mult_zero e he]
    simp
  rw [h_int_prod_subset]
  by_cases heven : IsEvenWalk hk u
  · rw [ite_eq_left heven]
    have h_ge_two : ∀ e ∈ walkEdgeSet hk u, 2 ≤ walkEdgeMult hk u e := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
      have hpos : 0 < walkEdgeMult hk u (walkEdge hk u t) :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩
      rcases heven (walkEdge hk u t) with ⟨a, ha⟩
      omega
    have h_le :
        ∏ e ∈ walkEdgeSet hk u, ∫ ω, (upperEntry (Y ω) e) ^ (walkEdgeMult hk u e) ∂μ ≤
        ∏ e ∈ walkEdgeSet hk u,
          (M ^ (walkEdgeMult hk u e - 2) * ∫ ω, (upperEntry (Y ω) e) ^ 2 ∂μ) := by
      refine Finset.prod_le_prod₀ (fun e _ => ?_) (fun e he => ?_)
      · exact integral_nonneg fun ω => (heven e).pow_nonneg _
      · rcases heven e with ⟨a, ha⟩
        have hge := h_ge_two e he
        have h2a : walkEdgeMult hk u e = 2 * a := by omega
        rw [h2a]
        exact integral_pow_two_mul_le_of_bdd hM (h_meas_entry e).aemeasurable
          (h_bdd_entry e) (by omega)
    have h_sum_sub :
        ∑ e ∈ walkEdgeSet hk u, (walkEdgeMult hk u e - 2) =
        2 * p - 2 * (walkEdgeSet hk u).card := by
      have hsum := sum_walkEdgeMult hk u
      have hadd :
          ∑ e ∈ walkEdgeSet hk u, (walkEdgeMult hk u e - 2) + 2 * (walkEdgeSet hk u).card =
          ∑ e ∈ walkEdgeSet hk u, walkEdgeMult hk u e := by
        have h1 : 2 * (walkEdgeSet hk u).card = ∑ _e ∈ walkEdgeSet hk u, 2 := by
          simp [mul_comm]
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        have := h_ge_two e he
        omega
      omega
    calc
      ∏ e ∈ walkEdgeSet hk u, ∫ ω, (upperEntry (Y ω) e) ^ (walkEdgeMult hk u e) ∂μ
          ≤ ∏ e ∈ walkEdgeSet hk u,
              (M ^ (walkEdgeMult hk u e - 2) * ∫ ω, (upperEntry (Y ω) e) ^ 2 ∂μ) := h_le
      _ = (∏ e ∈ walkEdgeSet hk u, M ^ (walkEdgeMult hk u e - 2)) *
            ∏ e ∈ walkEdgeSet hk u, ∫ ω, (upperEntry (Y ω) e) ^ 2 ∂μ := Finset.prod_mul_distrib
      _ = M ^ (∑ e ∈ walkEdgeSet hk u, (walkEdgeMult hk u e - 2)) *
            ∏ e ∈ walkEdgeSet hk u, ∫ ω, (upperEntry (Y ω) e) ^ 2 ∂μ := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = M ^ (2 * p - 2 * (walkEdgeSet hk u).card) *
            ∏ e ∈ walkEdgeSet hk u, ∫ ω, (upperEntry (Y ω) e) ^ 2 ∂μ := by
          rw [h_sum_sub]
  · rw [ite_eq_right heven]
    simp only [IsEvenWalk, not_forall] at heven
    rcases heven with ⟨e, he_odd⟩
    have he_mem : e ∈ walkEdgeSet hk u := by
      by_contra hnot
      exact he_odd (by rw [h_mult_zero e hnot]; exact ⟨0, rfl⟩)
    rcases Nat.not_even_iff_odd.mp he_odd with ⟨a, ha⟩
    have hzero : ∫ ω, (upperEntry (Y ω) e) ^ (walkEdgeMult hk u e) ∂μ = 0 := by
      rw [ha]
      exact hY_odd e a
    rw [Finset.prod_eq_zero he_mem hzero]

/-- Fixed-shape weight sum bound: for a canonical even walk `s` of length `2 * p` on `m` vertices
and symmetric nonnegative weights `w i j ≤ M^2` with row sums `≤ τ^2`, summing the walk weight
over all injective embeddings `φ : Fin m ↪ Fin n` is at most
`n * (τ^2)^(m - 1) * (M^2)^(p + 1 - m)`. -/
lemma sum_shape_weights_le {n p m : ℕ} (hp : 1 ≤ p)
    {s : Fin (2 * p) → Fin m} (hcan : IsCanonicalWalk s)
    (heven : IsEvenWalk (by omega : 0 < 2 * p) s)
    {w : Matrix (Fin n) (Fin n) ℝ} {M τ : ℝ} (hM : 0 ≤ M) (_hτ : 0 ≤ τ)
    (hw_symm : w.IsSymm) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hw_bdd : ∀ i j, w i j ≤ M ^ 2) (hw_row : ∀ i, ∑ j : Fin n, w i j ≤ τ ^ 2) :
    ∑ φ : Fin m ↪ Fin n,
      M ^ (2 * p - 2 * (walkEdgeSet (by omega : 0 < 2 * p) (fun t => φ (s t))).card) *
        ∏ e ∈ walkEdgeSet (by omega : 0 < 2 * p) (fun t => φ (s t)), upperEntry w e ≤
      (n : ℝ) * (τ ^ 2) ^ (m - 1) * (M ^ 2) ^ (p + 1 - m) := by
  have hk : 0 < 2 * p := by omega
  have hp0 : 0 < p := by omega
  obtain ⟨hm1, hmp, hE_lo, hE_hi⟩ := card_vert_and_edge_of_canonicalEvenWalk hp0 hcan heven
  obtain ⟨parent, hparent_lt, hparent_mem⟩ := exists_parent_of_isCanonicalWalk hk hcan
  set E : Finset (Sym2 (Fin m)) := walkEdgeSet hk s
  let f : {j : Fin m // 0 < j.val} → Sym2 (Fin m) := fun j => s(parent j.1 j.2, j.1)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h2
    · have lt1 := hparent_lt j₁.1 j₁.2
      have lt2 := hparent_lt j₂.1 j₂.2
      rw [h1] at lt1
      rw [← h2] at lt2
      exact absurd (lt_trans lt1 lt2) (lt_irrefl _)
  set T : Finset (Sym2 (Fin m)) := Finset.univ.image f
  have hT_sub : T ⊆ E := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    exact hparent_mem j.1 j.2
  have hT_card : T.card = m - 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun j : Fin m => 0 < j.val) =
        Finset.univ.erase ⟨0, by omega⟩ := by
      ext j
      simp [Fin.ext_iff, Nat.pos_iff_ne_zero]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcard_sdiff : (E \ T).card = E.card - (m - 1) := by
    have h1 : (E \ T).card + T.card = E.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hT_sub]
    omega
  have hupper_nonneg : ∀ e : Sym2 (Fin n), 0 ≤ upperEntry w e := by
    intro e
    induction e using Sym2.ind with
    | _ i j =>
      rw [upperEntry_mk_of_isSymm hw_symm]
      exact hw_nonneg i j
  have hupper_bdd : ∀ e : Sym2 (Fin n), upperEntry w e ≤ M ^ 2 := by
    intro e
    induction e using Sym2.ind with
    | _ i j =>
      rw [upperEntry_mk_of_isSymm hw_symm]
      exact hw_bdd i j
  have hterm : ∀ φ : Fin m ↪ Fin n,
      M ^ (2 * p - 2 * (walkEdgeSet hk (fun t => φ (s t))).card) *
        ∏ e ∈ walkEdgeSet hk (fun t => φ (s t)), upperEntry w e ≤
      (M ^ 2) ^ (p + 1 - m) *
        ∏ j : {j : Fin m // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1) := by
    intro φ
    have hEdge_img : walkEdgeSet hk (fun t => φ (s t)) = E.image (Sym2.map φ) := by
      ext e
      simp only [E, walkEdgeSet, Finset.mem_image, Finset.mem_univ, true_and, walkEdge]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨s(s t, s (nextIdx hk t)), ⟨t, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, rfl⟩
    have hmap_inj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
    rw [hEdge_img, Finset.card_image_of_injective _ hmap_inj,
      Finset.prod_image (fun a _ b _ hab => hmap_inj hab)]
    rw [← Finset.prod_sdiff hT_sub]
    have hprod_sdiff :
        ∏ e ∈ E \ T, upperEntry w (Sym2.map φ e) ≤ (M ^ 2) ^ (E \ T).card := by
      have hsub : ∀ s' : Finset (Sym2 (Fin m)),
          ∏ e ∈ s', upperEntry w (Sym2.map φ e) ≤ (M ^ 2) ^ s'.card := by
        intro s'
        induction s' using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.prod_insert ha]
          have hcard : (insert a s').card = s'.card + 1 := by simp [ha]
          rw [hcard, pow_succ']
          exact mul_le_mul (hupper_bdd _) ih
            (Finset.prod_nonneg fun e _ => hupper_nonneg _) (sq_nonneg M)
      exact hsub (E \ T)
    have hprod_T :
        ∏ e ∈ T, upperEntry w (Sym2.map φ e) =
          ∏ j : {j : Fin m // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1) := by
      rw [Finset.prod_image (fun a _ b _ hab => hf_inj hab)]
      refine Finset.prod_congr rfl fun j _ => ?_
      change upperEntry w s(φ (parent j.1 j.2), φ j.1) = w (φ (parent j.1 j.2)) (φ j.1)
      exact upperEntry_mk_of_isSymm hw_symm _ _
    rw [hprod_T]
    have htree_nonneg :
        0 ≤ ∏ j : {j : Fin m // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1) :=
      Finset.prod_nonneg fun j _ => hw_nonneg _ _
    have hexp : 2 * p - 2 * E.card = 2 * (p - E.card) := by omega
    have hexp_sum : (p - E.card) + (E.card - (m - 1)) = p + 1 - m := by omega
    calc
      M ^ (2 * p - 2 * E.card) *
          ((∏ e ∈ E \ T, upperEntry w (Sym2.map φ e)) *
            ∏ j : {j : Fin m // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1))
          ≤ M ^ (2 * p - 2 * E.card) *
              ((M ^ 2) ^ (E \ T).card *
                ∏ j : {j : Fin m // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1)) := by
            gcongr
      _ = (M ^ 2) ^ (p - E.card) * (M ^ 2) ^ (E.card - (m - 1)) *
            ∏ j : {j : Fin m // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1) := by
            rw [hexp, pow_mul, hcard_sdiff, mul_assoc]
      _ = (M ^ 2) ^ (p + 1 - m) *
            ∏ j : {j : Fin m // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1) := by
            rw [← pow_add, hexp_sum]
  calc
    ∑ φ : Fin m ↪ Fin n,
        M ^ (2 * p - 2 * (walkEdgeSet hk (fun t => φ (s t))).card) *
          ∏ e ∈ walkEdgeSet hk (fun t => φ (s t)), upperEntry w e
        ≤ ∑ φ : Fin m ↪ Fin n,
            (M ^ 2) ^ (p + 1 - m) *
              ∏ j : {j : Fin m // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1) :=
      Finset.sum_le_sum fun φ _ => hterm φ
    _ = (M ^ 2) ^ (p + 1 - m) *
          ∑ φ : Fin m ↪ Fin n,
            ∏ j : {j : Fin m // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1) := by
      rw [← Finset.mul_sum]
    _ ≤ (M ^ 2) ^ (p + 1 - m) *
          ∑ φ : Fin m → Fin n,
            ∏ j : {j : Fin m // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Finset.sum_image (f := fun φ : Fin m → Fin n =>
          ∏ j : {j : Fin m // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1))
        (g := fun φ : Fin m ↪ Fin n => (φ : Fin m → Fin n))
        (fun a _ b _ h => DFunLike.coe_injective h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun φ _ _ => Finset.prod_nonneg fun j _ => hw_nonneg _ _)
    _ ≤ (M ^ 2) ^ (p + 1 - m) * ((n : ℝ) * (τ ^ 2) ^ (m - 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact sum_tree_weights_le hm1 hw_nonneg (sq_nonneg τ) hw_row parent hparent_lt
    _ = (n : ℝ) * (τ ^ 2) ^ (m - 1) * (M ^ 2) ^ (p + 1 - m) := by ring

/-- Trace moment bound for a symmetric random matrix `Y` with independent symmetrically
distributed entries (`E[Y_e^{2a+1}] = 0`), entrywise bound `|Y_e| ≤ M` a.s., and row variance
sum `∑_j E[Y_{ij}^2] ≤ τ^2`. -/
lemma integral_trace_pow_two_mul_le_of_symm_dist {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n p : ℕ) (hp : 1 ≤ p)
    (Y : Ω → Matrix (Fin n) (Fin n) ℝ) (M τ : ℝ) (hM : 0 ≤ M) (hτ : 0 ≤ τ)
    (hY_meas : AEStronglyMeasurable Y μ)
    (hY_symm : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    (hY_ind : iIndepFun (fun e : Sym2 (Fin n) => fun ω => upperEntry (Y ω) e) μ)
    (hY_bdd : ∀ i j, ∀ᵐ ω ∂μ, |Y ω i j| ≤ M)
    (hY_odd : ∀ e : Sym2 (Fin n), ∀ a : ℕ, ∫ ω, (upperEntry (Y ω) e) ^ (2 * a + 1) ∂μ = 0)
    (hY_row : ∀ i : Fin n, ∑ j : Fin n, ∫ ω, (Y ω i j) ^ 2 ∂μ ≤ τ ^ 2) :
    ∫ ω, ((Y ω) ^ (2 * p)).trace ∂μ ≤
      (n : ℝ) * (2916 * (τ + M * Real.sqrt p)) ^ (2 * p) := by
  have hk : 0 < 2 * p := by omega
  have hp_pos : 0 < p := by omega
  have hY_entry_meas : ∀ i j : Fin n, AEStronglyMeasurable (fun ω => Y ω i j) μ := by
    intro i j
    let f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => A i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact f.continuous_of_finiteDimensional.comp_aestronglyMeasurable hY_meas
  have hY_all_bdd : ∀ᵐ ω ∂μ, ∀ i j : Fin n, |Y ω i j| ≤ M :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hY_bdd i j
  have hwalk_int : ∀ u : Fin (2 * p) → Fin n,
      Integrable (fun ω => ∏ t : Fin (2 * p), Y ω (u t) (u (nextIdx hk t))) μ := by
    intro u
    refine Integrable.of_bound
      (Finset.aestronglyMeasurable_fun_prod Finset.univ fun t _ => hY_entry_meas _ _)
      (M ^ (2 * p)) ?_
    filter_upwards [hY_all_bdd] with ω hω
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc
      ∏ t : Fin (2 * p), |Y ω (u t) (u (nextIdx hk t))|
        ≤ ∏ _t : Fin (2 * p), M :=
          Finset.prod_le_prod₀ (fun t _ => abs_nonneg _) (fun t _ => hω _ _)
      _ = M ^ (2 * p) := by simp
  have htrace_eq :
      ∫ ω, ((Y ω) ^ (2 * p)).trace ∂μ =
        ∑ u : Fin (2 * p) → Fin n,
          ∫ ω, ∏ t : Fin (2 * p), Y ω (u t) (u (nextIdx hk t)) ∂μ := by
    simp_rw [trace_pow_eq_sum_walks hk]
    have hsum_int : ∀ s : Finset (Fin (2 * p) → Fin n),
        Integrable (fun ω => ∑ u ∈ s, ∏ t : Fin (2 * p), Y ω (u t) (u (nextIdx hk t))) μ ∧
        ∫ ω, (∑ u ∈ s, ∏ t : Fin (2 * p), Y ω (u t) (u (nextIdx hk t))) ∂μ =
          ∑ u ∈ s, ∫ ω, ∏ t : Fin (2 * p), Y ω (u t) (u (nextIdx hk t)) ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨by simp, by simp⟩
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hwalk_int a).add ih.1, by rw [integral_add (hwalk_int a) ih.1, ih.2]⟩
    exact (hsum_int Finset.univ).2
  let w : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∫ ω, (Y ω i j) ^ 2 ∂μ
  have hw_symm : w.IsSymm := by
    ext i j
    dsimp [w]
    refine integral_congr_ae ?_
    filter_upwards [hY_symm] with ω hω
    rw [hω.apply j i]
  have hw_nonneg : ∀ i j, 0 ≤ w i j := fun i j => integral_nonneg fun ω => sq_nonneg _
  have hw_bdd : ∀ i j, w i j ≤ M ^ 2 := by
    intro i j
    have hsq_int : Integrable (fun ω => (Y ω i j) ^ 2) μ := by
      refine Integrable.of_bound ((hY_entry_meas i j).pow 2) (M ^ 2) ?_
      filter_upwards [hY_bdd i j] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (Y ω i j), sq_abs (Y ω i j)]
    calc
      w i j = ∫ ω, (Y ω i j) ^ 2 ∂μ := rfl
      _ ≤ ∫ _ω, M ^ 2 ∂μ := by
        refine integral_mono_ae hsq_int (integrable_const _) ?_
        filter_upwards [hY_bdd i j] with ω hω
        nlinarith [abs_nonneg (Y ω i j), sq_abs (Y ω i j)]
      _ = M ^ 2 := by simp
  have hw_row : ∀ i, ∑ j : Fin n, w i j ≤ τ ^ 2 := hY_row
  have hupper_w : ∀ e : Sym2 (Fin n), upperEntry w e = ∫ ω, (upperEntry (Y ω) e) ^ 2 ∂μ := by
    intro e
    induction e using Sym2.ind with
    | _ i j => rfl
  let walkWeight : (Fin (2 * p) → Fin n) → ℝ := fun u =>
    M ^ (2 * p - 2 * (walkEdgeSet hk u).card) * ∏ e ∈ walkEdgeSet hk u, upperEntry w e
  have hsum_even :
      ∫ ω, ((Y ω) ^ (2 * p)).trace ∂μ ≤
        ∑ u ∈ Finset.univ.filter (IsEvenWalk hk), walkWeight u := by
    rw [htrace_eq]
    calc
      ∑ u : Fin (2 * p) → Fin n,
          ∫ ω, ∏ t : Fin (2 * p), Y ω (u t) (u (nextIdx hk t)) ∂μ
        ≤ ∑ u : Fin (2 * p) → Fin n,
            if IsEvenWalk hk u then walkWeight u else 0 := by
          refine Finset.sum_le_sum fun u _ => ?_
          simpa only [walkWeight, hupper_w] using
            integral_walk_prod_le_of_symm_dist hp hM hY_meas hY_symm hY_ind hY_bdd hY_odd u
      _ = ∑ u ∈ Finset.univ.filter (IsEvenWalk hk), walkWeight u := by
          rw [Finset.sum_filter]
  let S : (m : ℕ) → Finset (Fin (2 * p) → Fin m) := fun m =>
    Finset.univ.filter fun s => IsCanonicalWalk s ∧ IsEvenWalk hk s
  let T : Finset (Σ m : ℕ, (Fin (2 * p) → Fin m) × (Fin m ↪ Fin n)) :=
    (Finset.Icc 1 (p + 1)).sigma fun m => S m ×ˢ Finset.univ
  have hcard_vert : ∀ {m : ℕ} (s : Fin (2 * p) → Fin m) (φ : Fin m ↪ Fin n),
      IsCanonicalWalk s → (walkVertSet (fun t => φ (s t))).card = m := by
    intro m s φ hcan
    have himg : walkVertSet (fun t => φ (s t)) = Finset.univ.image φ := by
      ext x
      simp only [walkVertSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨s t, rfl⟩
      · rintro ⟨j, rfl⟩
        rcases hcan.1 j with ⟨t, rfl⟩
        exact ⟨t, rfl⟩
    rw [himg, Finset.card_image_of_injective _ φ.injective, Finset.card_fin]
  have huniq_eq : ∀ {m : ℕ} (s₁ s₂ : Fin (2 * p) → Fin m) (φ₁ φ₂ : Fin m ↪ Fin n),
      IsCanonicalWalk s₁ → IsCanonicalWalk s₂ →
      (fun t => φ₁ (s₁ t)) = (fun t => φ₂ (s₂ t)) → s₁ = s₂ ∧ φ₁ = φ₂ := by
    intro m s₁ s₂ φ₁ φ₂ hcan₁ hcan₂ hEq
    let u : Fin (2 * p) → Fin n := fun t => φ₁ (s₁ t)
    have hfac₁ : ∀ t, u t = φ₁ (s₁ t) := fun _ => rfl
    have hfac₂ : ∀ t, u t = φ₂ (s₂ t) := fun t => congr_fun hEq t
    have hm : (walkVertSet u).card = m := hcard_vert s₁ φ₁ hcan₁
    clear hEq
    clear_value u
    subst hm
    rcases existsUnique_canonical_factorization hk u with ⟨s₀, φ₀, _, _, huniq⟩
    have h1 := huniq s₁ φ₁ hcan₁ hfac₁
    have h2 := huniq s₂ φ₂ hcan₂ hfac₂
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  have hsum_canon :
      ∑ u ∈ Finset.univ.filter (IsEvenWalk hk), walkWeight u =
        ∑ m ∈ Finset.Icc 1 (p + 1),
          ∑ s ∈ S m, ∑ φ : Fin m ↪ Fin n, walkWeight (fun t => φ (s t)) := by
    have hT_eq :
        ∑ x ∈ T, walkWeight (fun t => x.2.2 (x.2.1 t)) =
          ∑ m ∈ Finset.Icc 1 (p + 1),
            ∑ s ∈ S m, ∑ φ : Fin m ↪ Fin n, walkWeight (fun t => φ (s t)) := by
      simp only [T, Finset.sum_sigma, Finset.sum_product]
    rw [← hT_eq]
    symm
    refine Finset.sum_bij (fun x _ => fun t => x.2.2 (x.2.1 t)) ?_ ?_ ?_ ?_
    · rintro ⟨m, s, φ⟩ hx
      simp only [T, Finset.mem_sigma, Finset.mem_product, S, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true] at hx
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (isEvenWalk_comp_emb_iff hk s φ).mpr hx.2.2⟩
    · rintro ⟨m₁, s₁, φ₁⟩ hx₁ ⟨m₂, s₂, φ₂⟩ hx₂ hEq
      simp only [T, Finset.mem_sigma, Finset.mem_product, S, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true] at hx₁ hx₂
      have hm₁ : (walkVertSet (fun t => φ₁ (s₁ t))).card = m₁ := hcard_vert s₁ φ₁ hx₁.2.1
      have hm₂ : (walkVertSet (fun t => φ₂ (s₂ t))).card = m₂ := hcard_vert s₂ φ₂ hx₂.2.1
      have hm : m₁ = m₂ := by rw [← hm₁, ← hm₂, hEq]
      subst hm
      rcases huniq_eq s₁ s₂ φ₁ φ₂ hx₁.2.1 hx₂.2.1 hEq with ⟨rfl, rfl⟩
      rfl
    · intro u hu
      rw [Finset.mem_filter] at hu
      rcases existsUnique_canonical_factorization hk u with ⟨s, φ, hcan, hfac, _⟩
      have heven_s : IsEvenWalk hk s := by
        rw [← isEvenWalk_comp_emb_iff hk s φ]
        have hfun : (fun t => φ (s t)) = u := funext fun t => (hfac t).symm
        rw [hfun]
        exact hu.2
      have hbounds := card_vert_and_edge_of_canonicalEvenWalk hp_pos hcan heven_s
      refine ⟨⟨(walkVertSet u).card, s, φ⟩, ?_, funext fun t => (hfac t).symm⟩
      simp only [T, Finset.mem_sigma, Finset.mem_product, S, Finset.mem_filter,
        Finset.mem_univ, Finset.mem_Icc, true_and, and_true]
      exact ⟨⟨hbounds.1, hbounds.2.1⟩, hcan, heven_s⟩
    · intro _ _
      rfl
  have hbinom :
      ∑ m ∈ Finset.Icc 1 (p + 1), (τ ^ 2) ^ (m - 1) * (M ^ 2 * (p : ℝ)) ^ (p + 1 - m) ≤
        (τ + M * Real.sqrt p) ^ (2 * p) := by
    have hreindex :
        ∑ m ∈ Finset.Icc 1 (p + 1), (τ ^ 2) ^ (m - 1) * (M ^ 2 * (p : ℝ)) ^ (p + 1 - m) =
          ∑ j ∈ Finset.range (p + 1), (τ ^ 2) ^ j * (M ^ 2 * (p : ℝ)) ^ (p - j) := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm; congr 2; omega
    rw [hreindex]
    calc
      ∑ j ∈ Finset.range (p + 1), (τ ^ 2) ^ j * (M ^ 2 * (p : ℝ)) ^ (p - j)
        ≤ ∑ j ∈ Finset.range (p + 1),
            (τ ^ 2) ^ j * (M ^ 2 * (p : ℝ)) ^ (p - j) * (p.choose j : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hchoose : (1 : ℝ) ≤ (p.choose j : ℝ) := by
            exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          nlinarith [show 0 ≤ (τ ^ 2) ^ j * (M ^ 2 * (p : ℝ)) ^ (p - j) by positivity]
      _ = (τ ^ 2 + M ^ 2 * (p : ℝ)) ^ p := (add_pow _ _ _).symm
      _ ≤ ((τ + M * Real.sqrt p) ^ 2) ^ p := by
          refine pow_le_pow_left₀ (by positivity) ?_ p
          have hsq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
          nlinarith [mul_nonneg hτ (mul_nonneg hM (Real.sqrt_nonneg (p : ℝ)))]
      _ = (τ + M * Real.sqrt p) ^ (2 * p) := by rw [← pow_mul]
  calc
    ∫ ω, ((Y ω) ^ (2 * p)).trace ∂μ
      ≤ ∑ u ∈ Finset.univ.filter (IsEvenWalk hk), walkWeight u := hsum_even
    _ = ∑ m ∈ Finset.Icc 1 (p + 1),
          ∑ s ∈ S m, ∑ φ : Fin m ↪ Fin n, walkWeight (fun t => φ (s t)) := hsum_canon
    _ ≤ ∑ m ∈ Finset.Icc 1 (p + 1),
          ∑ _s ∈ S m, (n : ℝ) * (τ ^ 2) ^ (m - 1) * (M ^ 2) ^ (p + 1 - m) := by
        refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun s hs => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact sum_shape_weights_le hp hs.1 hs.2 hM hτ hw_symm hw_nonneg hw_bdd hw_row
    _ = ∑ m ∈ Finset.Icc 1 (p + 1),
          (canonicalEvenWalkCount p m : ℝ) * ((n : ℝ) * (τ ^ 2) ^ (m - 1) * (M ^ 2) ^ (p
              + 1 - m)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [canonicalEvenWalkCount, hp_pos, S]
    _ ≤ ∑ m ∈ Finset.Icc 1 (p + 1),
          ((2916 : ℝ) ^ (2 * p) * (p : ℝ) ^ (p + 1 - m)) *
            ((n : ℝ) * (τ ^ 2) ^ (m - 1) * (M ^ 2) ^ (p + 1 - m)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        exact mul_le_mul_of_nonneg_right
          (canonicalEvenWalkCount_le hp_pos hm.1 hm.2) (by positivity)
    _ = (n : ℝ) * (2916 : ℝ) ^ (2 * p) *
          ∑ m ∈ Finset.Icc 1 (p + 1), (τ ^ 2) ^ (m - 1) * (M ^ 2 * (p : ℝ)) ^ (p + 1 - m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_pow]
        ring
    _ ≤ (n : ℝ) * (2916 : ℝ) ^ (2 * p) * (τ + M * Real.sqrt p) ^ (2 * p) := by
        exact mul_le_mul_of_nonneg_left hbinom (by positivity)
    _ = (n : ℝ) * (2916 * (τ + M * Real.sqrt p)) ^ (2 * p) := by
        rw [mul_pow]
        ring

/-! ### Section 5: Symmetrization Reduction for `2p`-th Moments -/

/-- Symmetrization inequality for `2p`-th moments of operator norms: if `X` is centered
(`∫ ω, X ω i j ∂μ = 0`) and a.s. bounded, then
`E[‖X‖^{2p}] ≤ E_{μ × μ}[‖X ω₁ - X ω₂‖^{2p}]`. -/
lemma integral_opNorm_pow_two_mul_le_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n p : ℕ) (hp : 1 ≤ p)
    (X : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hX_meas : AEStronglyMeasurable X μ)
    (hX_bdd : ∃ B : ℝ, ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B)
    (hX_mean : ∀ i j, ∫ ω, X ω i j ∂μ = 0) :
    ∫ ω, ‖X ω‖ ^ (2 * p) ∂μ ≤
      ∫ z : Ω × Ω, ‖X z.1 - X z.2‖ ^ (2 * p) ∂(μ.prod μ) := by
  rcases hX_bdd with ⟨B₀, hB₀⟩
  let B : ℝ := max B₀ 0
  have hB_nonneg : 0 ≤ B := le_max_right B₀ 0
  have hB : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B :=
    hB₀.mono fun ω hω => le_trans hω (le_max_left B₀ 0)
  have hX_int : Integrable X μ := Integrable.of_bound hX_meas B hB
  have hμ1 : μ.real Set.univ = 1 := by simp [Measure.real]
  have hX_int_zero : ∫ ω, X ω ∂μ = 0 := by
    ext i j
    let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun A => A i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } 1 fun A => by
        change ‖A i j‖ ≤ 1 * ‖A‖
        rw [one_mul, Real.norm_eq_abs]
        let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
        let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
        have hei : ‖ei‖ = 1 := by simp [ei]
        have hej : ‖ej‖ = 1 := by simp [ej]
        have hinner : ⟪ei, A.toEuclideanLin ej⟫ = A i j := by
          simp [ei, ej, EuclideanSpace.inner_single_left, Matrix.mulVec, dotProduct,
            Pi.single_apply]
        rw [← hinner]
        calc |⟪ei, A.toEuclideanLin ej⟫|
            ≤ ‖ei‖ * ‖A.toEuclideanLin ej‖ := abs_real_inner_le_norm _ _
          _ = ‖A.toEuclideanLin ej‖ := by rw [hei, one_mul]
          _ ≤ ‖A‖ * ‖ej‖ := by
              rw [Matrix.l2_opNorm_def]
              exact ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm ej
          _ = ‖A‖ := by rw [hej, mul_one]
    have hL : L (∫ ω, X ω ∂μ) = ∫ ω, L (X ω) ∂μ := (L.integral_comp_comm hX_int).symm
    exact hL.trans (hX_mean i j)
  have hpow_tangent : ∀ (a x : ℝ) (k : ℕ), 0 ≤ a → 0 ≤ x → 1 ≤ k →
      a ^ k + (k : ℝ) * a ^ (k - 1) * (x - a) ≤ x ^ k := by
    intro a x k ha hx hk
    have hgeom : x ^ k - a ^ k = (x - a) * ∑ i ∈ Finset.range k, x ^ i * a ^ (k - 1 - i) := by
      rw [mul_comm, geom_sum₂_mul]
    have hsum_const : (k : ℝ) * a ^ (k - 1) = ∑ _i ∈ Finset.range k, a ^ (k - 1) := by
      simp
    rcases le_total a x with hax | hxa
    · have hsum_le : (k : ℝ) * a ^ (k - 1) ≤ ∑ i ∈ Finset.range k, x ^ i * a ^ (k - 1 - i) := by
        rw [hsum_const]
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hpow_eq : a ^ (k - 1) = a ^ i * a ^ (k - 1 - i) := by
          rw [← pow_add, show i + (k - 1 - i) = k - 1 by omega]
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hax i) (pow_nonneg ha _)
      have hmul : (x - a) * ((k : ℝ) * a ^ (k - 1)) ≤
          (x - a) * ∑ i ∈ Finset.range k, x ^ i * a ^ (k - 1 - i) :=
        mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hax)
      linarith
    · have hsum_le : ∑ i ∈ Finset.range k, x ^ i * a ^ (k - 1 - i) ≤ (k : ℝ) * a ^ (k - 1) := by
        rw [hsum_const]
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hpow_eq : a ^ (k - 1) = a ^ i * a ^ (k - 1 - i) := by
          rw [← pow_add, show i + (k - 1 - i) = k - 1 by omega]
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxa i) (pow_nonneg ha _)
      have hmul : (a - x) * ∑ i ∈ Finset.range k, x ^ i * a ^ (k - 1 - i) ≤
          (a - x) * ((k : ℝ) * a ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hxa)
      linarith
  have hpointwise : ∀ ω₁ : Ω,
      ‖X ω₁‖ ^ (2 * p) ≤ ∫ ω₂, ‖X ω₁ - X ω₂‖ ^ (2 * p) ∂μ := by
    intro ω₁
    have hsub_eq : ∫ ω₂, (X ω₁ - X ω₂) ∂μ = X ω₁ := by
      rw [integral_sub (integrable_const (X ω₁)) hX_int, integral_const, hX_int_zero,
        hμ1, one_smul, sub_zero]
    have hnorm_le : ‖X ω₁‖ ≤ ∫ ω₂, ‖X ω₁ - X ω₂‖ ∂μ := by
      calc ‖X ω₁‖ = ‖∫ ω₂, (X ω₁ - X ω₂) ∂μ‖ := by rw [hsub_eq]
        _ ≤ ∫ ω₂, ‖X ω₁ - X ω₂‖ ∂μ := norm_integral_le_integral_norm _
    have hsub_norm_int : Integrable (fun ω₂ => ‖X ω₁ - X ω₂‖) μ := by
      refine Integrable.of_bound ((aestronglyMeasurable_const.sub hX_meas).norm) (‖X ω₁‖ + B) ?_
      filter_upwards [hB] with ω₂ hω₂
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact le_trans (norm_sub_le _ _) (add_le_add le_rfl hω₂)
    have hsub_pow_int : Integrable (fun ω₂ => ‖X ω₁ - X ω₂‖ ^ (2 * p)) μ := by
      refine Integrable.of_bound
        (((aestronglyMeasurable_const.sub hX_meas).norm).pow (2 * p))
        ((‖X ω₁‖ + B) ^ (2 * p)) ?_
      filter_upwards [hB] with ω₂ hω₂
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (le_trans (norm_sub_le _ _) (add_le_add le_rfl hω₂)) _
    let m : ℝ := ∫ ω₂, ‖X ω₁ - X ω₂‖ ∂μ
    have hm_nonneg : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
    have hsub_m_int : Integrable (fun ω₂ => ‖X ω₁ - X ω₂‖ - m) μ :=
      hsub_norm_int.sub (integrable_const m)
    have hmul_int :
        Integrable (fun ω₂ => ((2 * p : ℕ) : ℝ) * m ^ (2 * p - 1) * (‖X ω₁ - X ω₂‖ - m)) μ :=
      hsub_m_int.const_mul _
    have hlin_int : Integrable
        (fun ω₂ => m ^ (2 * p) + ((2 * p : ℕ) : ℝ) * m ^ (2 * p - 1) * (‖X ω₁ - X ω₂‖ - m)) μ :=
      (integrable_const _).add hmul_int
    have hlin_eq :
        ∫ ω₂, (m ^ (2 * p) + ((2 * p : ℕ) : ℝ) * m ^ (2 * p - 1) * (‖X ω₁ - X ω₂‖ - m)) ∂μ =
          m ^ (2 * p) := by
      rw [integral_add (integrable_const _) hmul_int,
        integral_const, hμ1, smul_eq_mul, one_mul,
        integral_const_mul, integral_sub hsub_norm_int (integrable_const m),
        integral_const, hμ1, smul_eq_mul, one_mul]
      change m ^ (2 * p) + ((2 * p : ℕ) : ℝ) * m ^ (2 * p - 1) * (m - m) = m ^ (2 * p)
      rw [sub_self, mul_zero, add_zero]
    calc ‖X ω₁‖ ^ (2 * p)
        ≤ m ^ (2 * p) := pow_le_pow_left₀ (norm_nonneg _) hnorm_le _
      _ = ∫ ω₂, (m ^ (2 * p) + ((2 * p : ℕ) : ℝ) * m ^ (2 * p - 1) * (‖X ω₁ - X ω₂‖ - m)) ∂μ :=
          hlin_eq.symm
      _ ≤ ∫ ω₂, ‖X ω₁ - X ω₂‖ ^ (2 * p) ∂μ := by
          refine integral_mono hlin_int hsub_pow_int fun ω₂ => ?_
          exact hpow_tangent m ‖X ω₁ - X ω₂‖ (2 * p) hm_nonneg (norm_nonneg _) (by omega)
  have h_lhs_int : Integrable (fun ω => ‖X ω‖ ^ (2 * p)) μ := by
    refine Integrable.of_bound (hX_meas.norm.pow (2 * p)) (B ^ (2 * p)) ?_
    filter_upwards [hB] with ω hω
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω _
  have h_prod_meas :
      AEStronglyMeasurable (fun z : Ω × Ω => ‖X z.1 - X z.2‖ ^ (2 * p)) (μ.prod μ) := by
    have h1 : AEStronglyMeasurable (fun z : Ω × Ω => X z.1) (μ.prod μ) :=
      hX_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : AEStronglyMeasurable (fun z : Ω × Ω => X z.2) (μ.prod μ) :=
      hX_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (h1.sub h2).norm.pow (2 * p)
  have h_prod_int : Integrable (fun z : Ω × Ω => ‖X z.1 - X z.2‖ ^ (2 * p)) (μ.prod μ) := by
    refine Integrable.of_bound h_prod_meas ((2 * B) ^ (2 * p)) ?_
    have h1 : ∀ᵐ z : Ω × Ω ∂(μ.prod μ), ‖X z.1‖ ≤ B :=
      Measure.quasiMeasurePreserving_fst.ae hB
    have h2 : ∀ᵐ z : Ω × Ω ∂(μ.prod μ), ‖X z.2‖ ≤ B :=
      Measure.quasiMeasurePreserving_snd.ae hB
    filter_upwards [h1, h2] with z hz1 hz2
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    calc ‖X z.1 - X z.2‖ ≤ ‖X z.1‖ + ‖X z.2‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add hz1 hz2
      _ = 2 * B := by ring
  rw [MeasureTheory.integral_prod _ h_prod_int]
  exact integral_mono h_lhs_int h_prod_int.integral_prod_left hpointwise

/-- Symmetrizing `X` via an independent copy preserves mutual independence of upper-triangular
entries on `μ.prod μ`. -/
lemma iIndepFun_symmetrized_upperEntry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (X : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hX_meas : AEStronglyMeasurable X μ)
    (hX_ind : iIndepFun (fun e : Sym2 (Fin n) => fun ω => upperEntry (X ω) e) μ) :
    iIndepFun (fun e : Sym2 (Fin n) => fun z : Ω × Ω => upperEntry (X z.1 - X z.2) e)
      (μ.prod μ) := by
  have hupper_cont : ∀ e : Sym2 (Fin n),
      Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => upperEntry A e) := by
    intro e
    induction e using Sym2.ind with
    | _ i j =>
      let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun A => A (min i j) (max i j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact L.continuous_of_finiteDimensional
  have hf_aem : ∀ e : Sym2 (Fin n), AEMeasurable (fun ω => upperEntry (X ω) e) μ := fun e =>
    ((hupper_cont e).comp_aestronglyMeasurable hX_meas).aemeasurable
  let g : Sym2 (Fin n) → Ω → ℝ := fun e => (hf_aem e).mk (fun ω => upperEntry (X ω) e)
  have hg_meas : ∀ e : Sym2 (Fin n), Measurable (g e) := fun e => (hf_aem e).measurable_mk
  have hg_ae : ∀ e : Sym2 (Fin n), (fun ω => upperEntry (X ω) e) =ᵐ[μ] g e := fun e =>
    (hf_aem e).ae_eq_mk
  have hg_ind : iIndepFun g μ := (iIndepFun_congr hg_ae).mp hX_ind
  let P : Sym2 (Fin n) → Ω × Ω → ℝ × ℝ := fun e z => (g e z.1, g e z.2)
  have hP_meas : ∀ e : Sym2 (Fin n), Measurable (P e) := fun e =>
    ((hg_meas e).comp measurable_fst).prodMk ((hg_meas e).comp measurable_snd)
  have hP_ind : iIndepFun P (μ.prod μ) := by
    rw [iIndepFun_iff_iIndep]
    let C : Set (Set (ℝ × ℝ)) :=
      Set.image2 (· ×ˢ ·) {s : Set ℝ | MeasurableSet s} {t : Set ℝ | MeasurableSet t}
    refine iIndepSets.iIndep (π := fun e => (P e ⁻¹' ·) '' C)
      (fun e => (hP_meas e).comap_le)
      (fun e => isPiSystem_prod.comap (P e))
      (fun e => by rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]) ?_
    rw [iIndepSets_iff]
    intro S f hf
    have hex : ∀ e : Sym2 (Fin n), e ∈ S →
        ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧
          f e = (g e ⁻¹' A) ×ˢ (g e ⁻¹' B) := by
      intro e he
      rcases hf e he with ⟨_, ⟨A, hA, B, hB, rfl⟩, hfeq⟩
      exact ⟨A, B, hA, hB, hfeq.symm⟩
    choose A B hA hB hf_eq using hex
    let A' : Sym2 (Fin n) → Set ℝ := fun e => if he : e ∈ S then A e he else Set.univ
    let B' : Sym2 (Fin n) → Set ℝ := fun e => if he : e ∈ S then B e he else Set.univ
    have hA' : ∀ e ∈ S, MeasurableSet (A' e) := fun e he => by simp [A', he, hA e he]
    have hB' : ∀ e ∈ S, MeasurableSet (B' e) := fun e he => by simp [B', he, hB e he]
    have hfe : ∀ e ∈ S, f e = (g e ⁻¹' A' e) ×ˢ (g e ⁻¹' B' e) := fun e he => by
      simp [A', B', he, hf_eq e he]
    have hinter : (⋂ e ∈ S, f e) = (⋂ e ∈ S, g e ⁻¹' A' e) ×ˢ (⋂ e ∈ S, g e ⁻¹' B' e) := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_iInter, Set.mem_prod]
      constructor
      · intro h
        exact ⟨fun e he => ((hfe e he ▸ h e he).1), fun e he => ((hfe e he ▸ h e he).2)⟩
      · rintro ⟨h1, h2⟩ e he
        rw [hfe e he]
        exact ⟨h1 e he, h2 e he⟩
    rw [hinter, Measure.prod_prod,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hg_ind S hA',
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hg_ind S hB',
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e he => ?_
    rw [hfe e he, Measure.prod_prod]
  have hsub_ind : iIndepFun (fun e => (fun p : ℝ × ℝ => p.1 - p.2) ∘ P e) (μ.prod μ) :=
    hP_ind.comp (fun _ p => p.1 - p.2) (fun _ => measurable_fst.sub measurable_snd)
  refine (iIndepFun_congr fun e => ?_).mp hsub_ind
  have h1 : ∀ᵐ z : Ω × Ω ∂(μ.prod μ), upperEntry (X z.1) e = g e z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (hg_ae e)
  have h2 : ∀ᵐ z : Ω × Ω ∂(μ.prod μ), upperEntry (X z.2) e = g e z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (hg_ae e)
  filter_upwards [h1, h2] with z hz1 hz2
  change g e z.1 - g e z.2 = upperEntry (X z.1 - X z.2) e
  rw [← hz1, ← hz2]
  induction e using Sym2.ind with
  | _ i j => rfl

/-- Every odd moment of `upperEntry (X z.1 - X z.2) e` vanishes under `μ.prod μ`. -/
lemma integral_symmetrized_odd_pow_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (X : Ω → Matrix (Fin n) (Fin n) ℝ) {K : ℝ} (_hK : 0 ≤ K)
    (_hX_meas : AEStronglyMeasurable X μ)
    (_hX_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (e : Sym2 (Fin n)) (a : ℕ) :
    ∫ z : Ω × Ω, (upperEntry (X z.1 - X z.2) e) ^ (2 * a + 1) ∂(μ.prod μ) = 0 := by
  induction e using Sym2.ind with
  | _ i j =>
    have hmp : MeasurePreserving (MeasurableEquiv.prodComm : Ω × Ω ≃ᵐ Ω × Ω)
        (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
    have hswap :
        ∫ z : Ω × Ω, (upperEntry (X z.2 - X z.1) s(i, j)) ^ (2 * a + 1) ∂(μ.prod μ) =
          ∫ z : Ω × Ω, (upperEntry (X z.1 - X z.2) s(i, j)) ^ (2 * a + 1) ∂(μ.prod μ) :=
      hmp.integral_comp' (fun z : Ω × Ω => (upperEntry (X z.1 - X z.2) s(i, j)) ^ (2 * a + 1))
    have hneg : ∀ z : Ω × Ω,
        (upperEntry (X z.2 - X z.1) s(i, j)) ^ (2 * a + 1) =
          -((upperEntry (X z.1 - X z.2) s(i, j)) ^ (2 * a + 1)) := by
      intro z
      have hsub : upperEntry (X z.2 - X z.1) s(i, j) = -upperEntry (X z.1 - X z.2) s(i, j) := by
        change (X z.2 - X z.1) (min i j) (max i j) = -((X z.1 - X z.2) (min i j) (max i j))
        simp [Matrix.sub_apply]
      rw [hsub, Odd.neg_pow ⟨a, rfl⟩]
    simp_rw [hneg, integral_neg] at hswap
    linarith

/-- For centered bounded `X`, `E[(X₁ i j - X₂ i j)^2] = 2 * E[(X i j)^2]`. -/
lemma integral_symmetrized_sq_eq_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (X : Ω → Matrix (Fin n) (Fin n) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hX_meas : AEStronglyMeasurable X μ)
    (hX_mean : ∀ i j, ∫ ω, X ω i j ∂μ = 0)
    (hX_bdd : ∀ i j, ∀ᵐ ω ∂μ, |X ω i j| ≤ K)
    (i j : Fin n) :
    ∫ z : Ω × Ω, (X z.1 i j - X z.2 i j) ^ 2 ∂(μ.prod μ) =
      2 * ∫ ω, (X ω i j) ^ 2 ∂μ := by
  set f : Ω → ℝ := fun ω => X ω i j
  have hf_meas : AEStronglyMeasurable f μ := by
    let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => A i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact L.continuous_of_finiteDimensional.comp_aestronglyMeasurable hX_meas
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound hf_meas K ?_
    filter_upwards [hX_bdd i j] with ω hω
    simpa [Real.norm_eq_abs] using hω
  have hf_sq_int : Integrable (fun ω => (f ω) ^ 2) μ := by
    refine Integrable.of_bound (hf_meas.pow 2) (K ^ 2) ?_
    filter_upwards [hX_bdd i j] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (f ω), abs_nonneg (f ω)]
  have hg_int : Integrable (fun z : Ω × Ω => (f z.1 - f z.2) ^ 2) (μ.prod μ) := by
    refine Integrable.of_bound ((hf_meas.comp_fst.sub hf_meas.comp_snd).pow 2) ((2 * K) ^ 2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hX_bdd i j),
      Measure.quasiMeasurePreserving_snd.ae (hX_bdd i j)] with z h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsub : |f z.1 - f z.2| ≤ 2 * K := by
      calc |f z.1 - f z.2| ≤ |f z.1| + |f z.2| := abs_sub _ _
        _ ≤ K + K := add_le_add h1 h2
        _ = 2 * K := by ring
    nlinarith [sq_abs (f z.1 - f z.2), abs_nonneg (f z.1 - f z.2)]
  change ∫ z : Ω × Ω, (f z.1 - f z.2) ^ 2 ∂(μ.prod μ) = 2 * ∫ ω, (f ω) ^ 2 ∂μ
  rw [MeasureTheory.integral_prod _ hg_int]
  have hinner : ∀ ω₁ : Ω,
      ∫ ω₂, (f ω₁ - f ω₂) ^ 2 ∂μ = (f ω₁) ^ 2 + ∫ ω₂, (f ω₂) ^ 2 ∂μ := by
    intro ω₁
    have hexp : (fun ω₂ => (f ω₁ - f ω₂) ^ 2) =
        (fun ω₂ => ((f ω₁) ^ 2 - (2 * f ω₁) * f ω₂) + (f ω₂) ^ 2) := by
      ext ω₂; ring
    have h1 : Integrable (fun ω₂ => (f ω₁) ^ 2 - (2 * f ω₁) * f ω₂) μ :=
      (integrable_const ((f ω₁) ^ 2)).sub (hf_int.const_mul (2 * f ω₁))
    rw [hexp, integral_add h1 hf_sq_int,
      integral_sub (integrable_const ((f ω₁) ^ 2)) (hf_int.const_mul (2 * f ω₁)),
      integral_const_mul]
    simp [integral_const, f, hX_mean i j]
  simp_rw [hinner]
  rw [integral_add hf_sq_int (integrable_const _)]
  simp [integral_const]
  ring

end PaperLib.Probability.RandomMatrix.InhomogeneousBernoulliNorm
