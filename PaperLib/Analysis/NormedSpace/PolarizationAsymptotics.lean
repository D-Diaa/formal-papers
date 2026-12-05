module

public import PaperLib.Analysis.NormedSpace.Polarization

import PaperLib.Analysis.BanachLocalTheory.DvoretzkySection
import PaperLib.Geometry.Convex.Plank.BanachPlank
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# Asymptotic Linear Polarization Constants, Cube Averaging, and Equality Rigidity

Unified real and complex (`[RCLike 𝕜]`) extensions of linear polarization theory, Fekete
supermultiplicativity and convergence of `c_n(X)^{1/n}` to `c(X)`, finiteness of `c(X)` if and
only if `X` is finite-dimensional via cube log-averaging and John's ellipsoid, and low-dimensional
equality rigidity in the real Hilbert polarization problem.

## Main declarations

- `NormedSpace.polarizationConst_rclike_le_pow`, `NormedSpace.polarizationConst_rclike_ne_top`:
  Ball's universal `n ^ n` bound over `[RCLike 𝕜]` via `RCLike.reCLM`.
- `NormedSpace.polarizationConst_le_iSup_finiteDimensional_rclike`,
  `InnerProductSpace.polarizationConst_submodule_le_rclike`,
  `InnerProductSpace.polarizationConst_eq_iSup_finiteDimensional_rclike`,
  `NormedSpace.polarizationConst_le_of_continuousLinearEquiv_rclike`,
  `NormedSpace.polarizationConst_le_banachMazurDist_mul_rclike`,
  `NormedSpace.polarizationConst_euclidean_le_of_not_finiteDimensional_rclike`,
  `NormedSpace.polarizationConst_le_rpow_mul_euclidean_rclike`,
  `InnerProductSpace.rpow_le_polarizationConst_euclidean_rclike`: unified `[RCLike 𝕜]` subspace,
  Banach–Mazur transfer, Dvoretzky lower, and John upper Euclidean comparisons.
- `NormedSpace.polarizationConst_euclidean_real_le_exp_mul_dim_pow`,
  `NormedSpace.polarizationConst_euclidean_le_exp_mul_dim_pow`,
  `NormedSpace.exists_pow_ge_polarizationConst_of_finiteDimensional`,
  `NormedSpace.isBoundedUnder_polarizationConst_rpow_of_finiteDimensional`: finite-dimensional
  exponential bounds via 1D cube log-averaging.
- `NormedSpace.polarizationConst_mul_le_add`,
  `NormedSpace.superadditive_log_polarizationConst`,
  `NormedSpace.tendsto_polarizationConst_rpow_of_isBoundedUnder`,
  `NormedSpace.tendsto_polarizationConst_rpow_of_finiteDimensional`,
  `NormedSpace.tendsto_polarizationConst_rpow_atTop_of_not_finiteDimensional_rclike`,
  `NormedSpace.finiteDimensional_iff_isBoundedUnder_polarizationConst_rpow`,
  `NormedSpace.finiteDimensional_iff_not_tendsto_polarizationConst_rpow_atTop`: Fekete
  supermultiplicativity, convergence of `c_n(X)^{1/n}` to `c(X)`, and finite-dimensional
  characterization.
- `InnerProductSpace.RealPolarizationEqualityRigidityAt`,
  `InnerProductSpace.realPolarizationEqualityRigidityAt_def`,
  `InnerProductSpace.realPolarizationEqualityRigidityAt_zero`,
  `InnerProductSpace.realPolarizationEqualityRigidityAt_one`,
  `InnerProductSpace.realPolarizationEqualityRigidityAt_two`,
  `InnerProductSpace.exists_not_orthonormal_prod_abs_inner_le_three_fourths`,
  `NormedSpace.asymptoticPolarizationConst_real`: equality rigidity for the real Hilbert
  polarization inequality, a non-orthonormal 2D witness, and the real asymptotic constant.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Private Helpers -/

private lemma amgm_prod_pow_le {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    {S : ℝ} (hsum : ∑ i, a i ≤ S) : ∏ i : Fin n, a i ≤ (S / n) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n ↦ (1 : ℝ) / n)
    a (fun _ _ ↦ by positivity) (by simp [hn_pos.ne']) (fun i _ ↦ ha i)
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _)
    (hamgm.trans <| by rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
                       exact div_le_div_of_nonneg_right hsum hn_pos.le) n)
  rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i), one_div_mul_cancel hn_pos.ne', Real.rpow_one]

private lemma prod_nonneg_le_rpow_of_sum_sq_le_one {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx2 : ∑ i : Fin n, x i ^ 2 ≤ 1) :
    ∏ i : Fin n, x i ≤ (n : ℝ) ^ (-(n : ℝ) / 2) := by
  have hsq : (∏ i : Fin n, x i) ^ 2 ≤ (1 / (n : ℝ)) ^ n :=
    (le_of_eq (by rw [← Finset.prod_pow])).trans
      (amgm_prod_pow_le hn (fun i ↦ sq_nonneg (x i)) hx2)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ hx0 i), Real.sqrt_eq_rpow, one_div, inv_pow,
    ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg n), ← Real.rpow_mul (Nat.cast_nonneg n),
    show -(n : ℝ) * (1 / 2) = -(n : ℝ) / 2 by ring] at hsqrt

private lemma ennreal_ofReal_rpow_neg_div_two {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal ((n : ℝ) ^ (-(n : ℝ) / 2)) = ((n : ℝ≥0∞) ^ ((n : ℝ) / 2))⁻¹ := by
  rw [show (-(n : ℝ)) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg n),
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _),
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (by positivity), ENNReal.ofReal_natCast]

private lemma tendsto_ennreal_ofReal_one_sub_pow (n : ℕ) :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((1 : ℝ) - 1 / ((k : ℝ) + 2)) ^ n)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow n; rw [sub_zero, one_pow] at h1
  simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal h1

private lemma tendsto_ennreal_add_inv_pow_mul (a : ℝ) (n : ℕ) {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ (ENNReal.ofReal (a + 1 / ((k : ℝ) + 1))) ^ n * b)
      atTop (𝓝 ((ENNReal.ofReal a) ^ n * b)) :=
  ENNReal.Tendsto.mul_const ((ENNReal.continuous_pow n).continuousAt.tendsto.comp
    (ENNReal.tendsto_ofReal <| by simpa only [add_zero] using
      (tendsto_const_nhds (x := a)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
    (Or.inr hb)

private lemma one_sub_div_add_two_mem (k : ℕ) :
    0 < (1 : ℝ) - 1 / ((k : ℝ) + 2) ∧ (1 : ℝ) - 1 / ((k : ℝ) + 2) < 1 := by
  have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]⟩

private lemma continuousLinearEquiv_opNorm_pos {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [Nontrivial F] (T : E ≃L[𝕜] F) : 0 < ‖(T : E →L[𝕜] F)‖ :=
  norm_pos_iff.mpr fun h0 ↦ let ⟨y, hy⟩ := exists_ne (0 : F)
    hy (by simpa using congrArg (fun L : E →L[𝕜] F ↦ L (T.symm y)) h0)

private lemma forall_strongDual_iff_unit {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {n : ℕ} (M : ℝ≥0∞) :
    (∀ ψ : Fin n → StrongDual 𝕜 X, ENNReal.ofReal (∏ i : Fin n, ‖ψ i‖) ≤
      M * ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖ψ i x‖)) ↔
    (∀ φ : Fin n → StrongDual 𝕜 X, (∀ i, ‖φ i‖ = 1) →
      1 ≤ M * ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) := by
  refine ⟨fun h φ hφ ↦ by simpa [hφ] using h φ, fun h ψ ↦ ?_⟩
  by_cases hzero : ∃ i : Fin n, ψ i = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), ENNReal.ofReal_zero]; exact bot_le
  · push Not at hzero
    let φ : Fin n → StrongDual 𝕜 X := fun i ↦ (‖ψ i‖ : 𝕜)⁻¹ • ψ i
    let c : ℝ := ∏ i : Fin n, ‖ψ i‖
    have hc_pos : 0 < c := Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hzero i)
    have hsup_eq : (⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) =
        (ENNReal.ofReal c)⁻¹ *
          ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖ψ i x‖) := by
      simp only [ENNReal.mul_iSup]; refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
      rw [← ENNReal.ofReal_inv_of_pos hc_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
      congr 1; rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [φ, norm_inv]
    have hmul := (mul_le_mul_right (h φ fun i ↦ by
      simp [φ, norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzero i))])
      (ENNReal.ofReal c)).trans_eq' (mul_one _)
    rw [hsup_eq, mul_left_comm M (ENNReal.ofReal c)⁻¹, ← mul_assoc (ENNReal.ofReal c),
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top,
      one_mul] at hmul
    exact hmul

private lemma polarizationConst_le_of_forall_unit {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : ℕ} {M : ℝ≥0∞} (hM : 0 < M)
    (h : ∀ φ : Fin n → StrongDual 𝕜 X, (∀ i, ‖φ i‖ = 1) →
      1 ≤ M * ⨆ x ∈ closedBall (0 : X) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) :
    PaperLib.NormedSpace.polarizationConst 𝕜 n X ≤ M :=
  PaperLib.NormedSpace.polarizationConst_le_of_forall hM ((forall_strongDual_iff_unit M).mpr h)

private structure RealView (𝕜 X : Type*) where
  val : X

private instance {𝕜 X : Type*} [Zero X] : Zero (RealView 𝕜 X) := ⟨⟨0⟩⟩

private instance {𝕜 X : Type*} [Add X] : Add (RealView 𝕜 X) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance {𝕜 X : Type*} [Neg X] : Neg (RealView 𝕜 X) := ⟨fun x ↦ ⟨-x.val⟩⟩

private instance {𝕜 X : Type*} [Sub X] : Sub (RealView 𝕜 X) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance {𝕜 X : Type*} [SMul ℕ X] : SMul ℕ (RealView 𝕜 X) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

private instance {𝕜 X : Type*} [SMul ℤ X] : SMul ℤ (RealView 𝕜 X) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

private instance {𝕜 X : Type*} [AddCommGroup X] : AddCommGroup (RealView 𝕜 X) where
  add_assoc x y z := congrArg RealView.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg RealView.mk (zero_add x.val)
  add_zero x := congrArg RealView.mk (add_zero x.val)
  nsmul := (· • ·)
  nsmul_zero x := congrArg RealView.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg RealView.mk (succ_nsmul x.val n)
  sub_eq_add_neg x y := congrArg RealView.mk (sub_eq_add_neg x.val y.val)
  zsmul := zsmulRec
  neg_add_cancel x := congrArg RealView.mk (neg_add_cancel x.val)
  add_comm x y := congrArg RealView.mk (add_comm x.val y.val)

private instance {𝕜 X : Type*} [NormedAddCommGroup X] : NormedAddCommGroup (RealView 𝕜 X) where
  norm x := ‖x.val‖
  dist x y := dist x.val y.val
  dist_self x := dist_self x.val
  dist_comm x y := dist_comm x.val y.val
  dist_triangle x y z := dist_triangle x.val y.val z.val
  edist_dist x y := edist_dist x.val y.val
  eq_of_dist_eq_zero h := congrArg RealView.mk (eq_of_dist_eq_zero h)
  dist_eq x y := NormedAddCommGroup.dist_eq x.val y.val

private instance {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    NormedSpace ℝ (RealView 𝕜 X) where
  smul c x := ⟨(c : 𝕜) • x.val⟩
  one_smul x := congrArg RealView.mk (by change ((1 : ℝ) : 𝕜) • x.val = x.val; simp)
  mul_smul a b x := congrArg RealView.mk (by
    change ((a * b : ℝ) : 𝕜) • x.val = (a : 𝕜) • (b : 𝕜) • x.val
    simp [mul_smul])
  smul_zero a := congrArg RealView.mk (smul_zero _)
  smul_add a x y := congrArg RealView.mk (smul_add _ _ _)
  add_smul a b x := congrArg RealView.mk (by
    change ((a + b : ℝ) : 𝕜) • x.val = (a : 𝕜) • x.val + (b : 𝕜) • x.val
    simp [add_smul])
  zero_smul x := congrArg RealView.mk (by change ((0 : ℝ) : 𝕜) • x.val = 0; simp)
  norm_smul_le c x := by
    change ‖(c : 𝕜) • x.val‖ ≤ ‖c‖ * ‖x.val‖
    rw [norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]

private noncomputable def reCLMRealView {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (φ : StrongDual 𝕜 X) : StrongDual ℝ (RealView 𝕜 X) where
  toFun x := RCLike.reCLM (φ x.val)
  map_add' x y := by rw [show (x + y).val = x.val + y.val from rfl, map_add, map_add]
  map_smul' c x := by
    change RCLike.re (φ ((c : 𝕜) • x.val)) = c * RCLike.re (φ x.val)
    rw [map_smul, smul_eq_mul, RCLike.re_ofReal_mul]
  cont := RCLike.reCLM.continuous.comp (φ.continuous.comp
    (Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ h ↦ h⟩))

namespace NormedSpace

open PaperLib.NormedSpace

private lemma opNorm_reCLMRealView_eq {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (φ : StrongDual 𝕜 X) : ‖reCLMRealView φ‖ = ‖φ‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x ↦ ?_
    rw [Real.norm_eq_abs]
    exact (RCLike.abs_re_le_norm (φ x.val)).trans (φ.le_opNorm x.val)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rcases eq_or_ne (φ x) 0 with hx0 | hxne
    · rw [hx0, norm_zero]; positivity
    · let c : 𝕜 := ((‖φ x‖ : ℝ) : 𝕜) * (φ x)⁻¹
      have hc_norm : ‖c‖ = 1 := by
        simp [c, norm_mul, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxne)]
      have hre : RCLike.re (φ (c • x)) = ‖φ x‖ := by
        rw [map_smul, smul_eq_mul]; simp [c, mul_assoc, inv_mul_cancel₀ hxne]
      have hle := (reCLMRealView φ).le_opNorm ⟨c • x⟩
      change ‖RCLike.re (φ (c • x))‖ ≤ ‖reCLMRealView φ‖ * ‖c • x‖ at hle
      rwa [Real.norm_eq_abs, hre, abs_of_nonneg (norm_nonneg (φ x)), norm_smul, hc_norm,
        one_mul] at hle

private lemma polarizationConst_le_realView {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (n : ℕ) :
    polarizationConst 𝕜 n X ≤ polarizationConst ℝ n (RealView 𝕜 X) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases subsingleton_or_nontrivial X with hsub | hnontriv
    · rw [polarizationConst_eq_zero_of_subsingleton hn]; exact bot_le
    · have : Nontrivial (RealView 𝕜 X) :=
        let ⟨x, y, hxy⟩ := exists_pair_ne X; ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg RealView.val h)⟩⟩
      refine polarizationConst_le_of_forall
        (lt_of_lt_of_le zero_lt_one (one_le_polarizationConst (𝕜 := ℝ) n)) fun φ ↦ ?_
      let ψ : Fin n → StrongDual ℝ (RealView 𝕜 X) := fun i ↦ reCLMRealView (φ i)
      have hnorm : ∏ i : Fin n, ‖φ i‖ = ∏ i : Fin n, ‖ψ i‖ :=
        Finset.prod_congr rfl fun i _ ↦ (opNorm_reCLMRealView_eq (φ i)).symm
      have hpol := prod_norm_le_polarizationConst_mul_iSup
        (polarizationConst_real_ne_top (X := RealView 𝕜 X) n) ψ
      rw [← hnorm] at hpol
      refine hpol.trans ?_
      gcongr
      refine iSup₂_le fun (x : RealView 𝕜 X) hx ↦ (le_iSup₂
        (f := fun y _ ↦ ENNReal.ofReal (∏ i : Fin n, ‖φ i y‖)) x.val hx).trans' ?_
      exact ENNReal.ofReal_le_ofReal <| Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun i _ ↦ by simpa [ψ, reCLMRealView, Real.norm_eq_abs] using
          RCLike.abs_re_le_norm (φ i x.val)

/-- **Ball's universal Banach polarization bound (`[RCLike 𝕜]`)**: for any normed space `X` over
`𝕜 ∈ {ℝ, ℂ}` and `n : ℕ`, `polarizationConst 𝕜 n X ≤ (n : ℝ≥0∞) ^ n`. -/
theorem polarizationConst_rclike_le_pow {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (n : ℕ) :
    polarizationConst 𝕜 n X ≤ (n : ℝ≥0∞) ^ n :=
  (polarizationConst_le_realView n).trans (polarizationConst_real_le_pow n)

/-- For every normed space `X` over `𝕜 ∈ {ℝ, ℂ}` and `n : ℕ`, `polarizationConst 𝕜 n X ≠ ⊤`. -/
theorem polarizationConst_rclike_ne_top {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (n : ℕ) :
    polarizationConst 𝕜 n X ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
    (polarizationConst_rclike_le_pow n)

end NormedSpace

/-! ### 2. Unified `[RCLike 𝕜]` Subspace, Transfer, Dvoretzky, and John Comparisons -/

section RCLikeTransferAndEuclidean

open NormedSpace PaperLib.NormedSpace TauCeti

private lemma polarizationConst_le_mul_of_pullback_rclike {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hE_pos : 0 < polarizationConst 𝕜 n E)
    (h : ∀ φ : Fin n → StrongDual 𝕜 F, ∃ ψ : Fin n → StrongDual 𝕜 E,
      (∀ i, ‖φ i‖ ≤ C₁ * ‖ψ i‖) ∧ (⨆ x ∈ closedBall (0 : E) 1,
        ENNReal.ofReal (∏ i : Fin n, ‖ψ i x‖)) ≤ (ENNReal.ofReal C₂) ^ n *
          ⨆ y ∈ closedBall (0 : F) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i y‖)) :
    polarizationConst 𝕜 n F ≤
      (ENNReal.ofReal (C₁ * C₂)) ^ n * polarizationConst 𝕜 n E := by
  refine polarizationConst_le_of_forall (ENNReal.mul_pos
    (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (mul_pos hC₁ hC₂)) n).ne' hE_pos.ne') fun φ ↦ ?_
  obtain ⟨ψ, hnorm_i, hsup⟩ := h φ
  have h1 : ENNReal.ofReal (∏ i : Fin n, ‖φ i‖) ≤
      ENNReal.ofReal C₁ ^ n * ENNReal.ofReal (∏ i : Fin n, ‖ψ i‖) := by
    rw [← ENNReal.ofReal_pow hC₁.le, ← ENNReal.ofReal_mul (pow_nonneg hC₁.le n)]
    exact ENNReal.ofReal_le_ofReal
      ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hnorm_i i).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]))
  refine h1.trans <| (mul_le_mul_right ((prod_norm_le_polarizationConst_mul_iSup
    (polarizationConst_rclike_ne_top n) ψ).trans (mul_le_mul_right hsup _)) _).trans_eq ?_
  rw [ENNReal.ofReal_mul hC₁.le, mul_pow]; ring

private lemma iSup_closedBall_prod_le_of_scaled_norm {𝕜 E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (ψ : Fin n → E → 𝕜)
    (φ : Fin n → F → 𝕜) [NormedField 𝕜] (h : ∀ x ∈ closedBall (0 : E) 1,
      ∃ y ∈ closedBall (0 : F) 1, ∀ i, ‖ψ i x‖ = C * ‖φ i y‖) :
    (⨆ x ∈ closedBall (0 : E) 1, ENNReal.ofReal (∏ i : Fin n, ‖ψ i x‖)) ≤
      ENNReal.ofReal C ^ n *
        ⨆ y ∈ closedBall (0 : F) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i y‖) := by
  refine iSup₂_le fun x hx ↦ ?_; obtain ⟨y, hy, heval⟩ := h x hx
  rw [show ∏ i : Fin n, ‖ψ i x‖ = C ^ n * ∏ i : Fin n, ‖φ i y‖ from
    (Finset.prod_congr rfl fun i _ ↦ heval i).trans
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]),
    ENNReal.ofReal_mul (pow_nonneg hC n), ENNReal.ofReal_pow hC]
  exact mul_le_mul_right
    (le_iSup₂ (f := fun z _ ↦ ENNReal.ofReal (∏ i : Fin n, ‖φ i z‖)) y hy) _

/-- Finite-dimensional subspace reduction over `[RCLike 𝕜]`: `polarizationConst 𝕜 n X` is bounded
above by the supremum of `polarizationConst 𝕜 n S` over subspaces `S` of dimension at most `n`. -/
theorem _root_.NormedSpace.polarizationConst_le_iSup_finiteDimensional_rclike {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] (n : ℕ) : polarizationConst 𝕜 n X ≤
      ⨆ S : {S : Submodule 𝕜 X // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S ≤ n},
        polarizationConst 𝕜 n S := by
  let FSub := {S : Submodule 𝕜 X // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S ≤ n}
  set U := ⨆ S : FSub, polarizationConst 𝕜 n S
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [polarizationConst_zero]
    exact le_trans (by simp) (le_iSup (fun S : FSub ↦ polarizationConst 𝕜 0 S)
      ⟨⊥, inferInstance, by simp⟩)
  · rcases subsingleton_or_nontrivial X with hsub | hnontriv
    · rw [polarizationConst_eq_zero_of_subsingleton hn]; exact bot_le
    · have hU_pos : 0 < U := by
        obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
        let S₀ : Submodule 𝕜 X := Submodule.span 𝕜 {x₀}
        have : Nontrivial S₀ :=
          ⟨⟨⟨x₀, Submodule.subset_span (Set.mem_singleton x₀)⟩, 0, by simp [hx₀]⟩⟩
        exact lt_of_lt_of_le zero_lt_one
          ((one_le_polarizationConst (𝕜 := 𝕜) (X := S₀) n).trans
            (le_iSup (fun S : FSub ↦ polarizationConst 𝕜 n S) ⟨S₀,
              FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton x₀),
              (finrank_span_le_card ({x₀} : Set X)).trans (by simp; omega)⟩))
      refine polarizationConst_le_of_forall_unit hU_pos fun φ hφ ↦ le_of_tendsto
        (tendsto_ennreal_ofReal_one_sub_pow n) (Eventually.of_forall fun k ↦ ?_)
      let r : ℝ := 1 - 1 / ((k : ℝ) + 2); obtain ⟨hr0, hr1⟩ := one_sub_div_add_two_mem k
      have hex : ∀ i : Fin n, ∃ x ∈ closedBall (0 : X) 1, r < ‖φ i x‖ := fun i ↦
        let ⟨_, ⟨x, hx, rfl⟩, hy⟩ := exists_lt_of_lt_csSup
          ((nonempty_closedBall.mpr zero_le_one).image fun y ↦ ‖φ i y‖)
          (by rw [(φ i).sSup_unitClosedBall_eq_norm, hφ i]; exact hr1)
        ⟨x, hx, hy⟩
      choose x hx_ball hx_val using hex
      let S : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x)
      let ψ : Fin n → StrongDual 𝕜 S := fun i ↦ (φ i).comp S.subtypeL
      have hψ_ge : ∀ i, r ≤ ‖ψ i‖ := fun i ↦ (hx_val i).le.trans
        (((ψ i).le_opNorm ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩).trans
          (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp (hx_ball i))))
      refine (ENNReal.ofReal_le_ofReal ((by simp : r ^ n = ∏ _ : Fin n, r).trans_le
        (Finset.prod_le_prod₀ (fun _ _ ↦ hr0.le) fun i _ ↦ hψ_ge i))).trans
        ((prod_norm_le_polarizationConst_mul_iSup (polarizationConst_rclike_ne_top (X := S) n)
          ψ).trans (mul_le_mul' (le_iSup (fun T : FSub ↦ polarizationConst 𝕜 n T.1)
            ⟨S, FiniteDimensional.span_of_finite 𝕜 (Set.finite_range x),
              (finrank_range_le_card x).trans (by simp)⟩)
            (iSup₂_le fun y hy ↦ le_iSup₂ (f := fun z _ ↦
              ENNReal.ofReal (∏ i : Fin n, ‖φ i z‖)) (y : X)
                (by simpa [mem_closedBall_zero_iff] using hy))))

/-- On a real or complex inner product space `X`, every finite-dimensional subspace `S` satisfies
`polarizationConst 𝕜 n S ≤ polarizationConst 𝕜 n X`. -/
theorem _root_.InnerProductSpace.polarizationConst_submodule_le_rclike {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] (S : Submodule 𝕜 X) [FiniteDimensional 𝕜 S]
    (n : ℕ) : polarizationConst 𝕜 n S ≤ polarizationConst 𝕜 n X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases subsingleton_or_nontrivial X with hsub | hnontriv
    · have : Subsingleton S := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
      rw [polarizationConst_eq_zero_of_subsingleton hn]; exact bot_le
    · refine (polarizationConst_le_mul_of_pullback_rclike zero_lt_one zero_lt_one
          (lt_of_lt_of_le zero_lt_one (one_le_polarizationConst (𝕜 := 𝕜) (X := X) n))
          fun φ ↦ ?_).trans_eq (by simp)
      let P : X →L[𝕜] S := S.orthogonalProjectionOnto
      refine ⟨fun i ↦ (φ i).comp P, fun i ↦ ?_, ?_⟩
      · rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
        simpa [P, S.orthogonalProjectionOnto_mem_subspace_eq_self y] using
          ((φ i).comp P).le_opNorm (y : X)
      · rw [ENNReal.ofReal_one, one_pow, one_mul]
        exact iSup₂_le fun x hx ↦ le_iSup₂ (f := fun y _ ↦ ENNReal.ofReal
          (∏ i : Fin n, ‖φ i y‖)) (P x) (by rw [mem_closedBall_zero_iff]; exact
            ((P.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x)
              S.orthogonalProjectionOnto_norm_le)).trans (mem_closedBall_zero_iff.mp hx))

/-- On a real or complex inner product space `X`, `polarizationConst 𝕜 n X` equals the supremum of
`polarizationConst 𝕜 n S` over all subspaces `S` of dimension at most `n`. -/
theorem _root_.InnerProductSpace.polarizationConst_eq_iSup_finiteDimensional_rclike {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] (n : ℕ) :
    polarizationConst 𝕜 n X =
      ⨆ S : {S : Submodule 𝕜 X // FiniteDimensional 𝕜 S ∧ Module.finrank 𝕜 S ≤ n},
        polarizationConst 𝕜 n S :=
  le_antisymm (polarizationConst_le_iSup_finiteDimensional_rclike n)
    (iSup_le fun ⟨S, hS, _⟩ ↦
      @InnerProductSpace.polarizationConst_submodule_le_rclike 𝕜 X _ _ _ S hS n)

/-- **Banach–Mazur transfer inequality (`[RCLike 𝕜]`)**: if `T : E ≃L[𝕜] F` is a continuous linear
isomorphism, then
`polarizationConst 𝕜 n F ≤ (‖T‖ * ‖T⁻¹‖) ^ n * polarizationConst 𝕜 n E`. -/
theorem _root_.NormedSpace.polarizationConst_le_of_continuousLinearEquiv_rclike {𝕜 E F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (T : E ≃L[𝕜] F) (n : ℕ) : polarizationConst 𝕜 n F ≤
      (ENNReal.ofReal (‖(T : E →L[𝕜] F)‖ * ‖(T.symm : F →L[𝕜] E)‖)) ^ n *
        polarizationConst 𝕜 n E := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases subsingleton_or_nontrivial F with hsub | hnontriv
    · rw [polarizationConst_eq_zero_of_subsingleton hn]; exact bot_le
    · obtain ⟨y₀, hy₀⟩ := exists_ne (0 : F)
      have : Nontrivial E :=
        ⟨⟨T.symm y₀, 0, fun h ↦ hy₀ (by simpa using congrArg T h)⟩⟩
      have hT_pos := continuousLinearEquiv_opNorm_pos T
      refine (polarizationConst_le_mul_of_pullback_rclike (continuousLinearEquiv_opNorm_pos T.symm)
          hT_pos (lt_of_lt_of_le zero_lt_one (one_le_polarizationConst (𝕜 := 𝕜) (X := E) n))
          fun φ ↦ ?_).trans_eq (by rw [mul_comm ‖(T.symm : F →L[𝕜] E)‖])
      let ψ : Fin n → StrongDual 𝕜 E := fun i ↦ (φ i).comp (T : E →L[𝕜] F)
      refine ⟨ψ, fun i ↦ ?_, iSup_closedBall_prod_le_of_scaled_norm hT_pos.le
        (fun i x ↦ ψ i x) (fun i y ↦ φ i y) fun x hx ↦
          ⟨((‖(T : E →L[𝕜] F)‖⁻¹ : ℝ) : 𝕜) • T x, ?_, fun i ↦ ?_⟩⟩
      · rw [show φ i = (ψ i).comp (T.symm : F →L[𝕜] E) by ext y; simp [ψ], mul_comm]
        exact (ψ i).opNorm_comp_le _
      · rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.mpr hT_pos.le)]
        exact (mul_le_mul_of_nonneg_left (((T : E →L[𝕜] F).le_opNorm x).trans
          (mul_le_of_le_one_right hT_pos.le (mem_closedBall_zero_iff.mp hx)))
            (inv_nonneg.mpr hT_pos.le)).trans_eq (inv_mul_cancel₀ hT_pos.ne')
      · simp only [ψ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_smul,
          norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hT_pos.le), ← mul_assoc,
          mul_inv_cancel₀ hT_pos.ne', one_mul]

/-- Banach–Mazur distance transfer for `NormedSpace.polarizationConst` between isomorphic
normed spaces over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem _root_.NormedSpace.polarizationConst_le_banachMazurDist_mul_rclike {𝕜 E F : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (h : Nonempty (E ≃L[𝕜] F)) (n : ℕ) : polarizationConst 𝕜 n F ≤
      (ENNReal.ofReal (banachMazurDist 𝕜 E F)) ^ n * polarizationConst 𝕜 n E := by
  refine ge_of_tendsto (tendsto_ennreal_add_inv_pow_mul _ n (polarizationConst_rclike_ne_top n))
    (Eventually.of_forall fun k ↦ ?_)
  have : Nonempty (E ≃L[𝕜] F) := h
  obtain ⟨T, hT⟩ := (banachMazurDist_lt_iff (𝕜 := 𝕜) (E := E) (F := F)).mp
    (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
  exact (polarizationConst_le_of_continuousLinearEquiv_rclike T n).trans
    (mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hT.le) n) _)

/-- **Unified Dvoretzky lower bound (`[RCLike 𝕜]`)**: every infinite-dimensional normed space
`X` over `𝕜 ∈ {ℝ, ℂ}` satisfies
`polarizationConst 𝕜 n (EuclideanSpace 𝕜 (Fin n)) ≤ polarizationConst 𝕜 n X`. -/
theorem _root_.NormedSpace.polarizationConst_euclidean_le_of_not_finiteDimensional_rclike
    {𝕜 : Type} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : ¬ FiniteDimensional 𝕜 X) (n : ℕ) :
    polarizationConst 𝕜 n (EuclideanSpace 𝕜 (Fin n)) ≤ polarizationConst 𝕜 n X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let E₂ := EuclideanSpace 𝕜 (Fin n)
    have hXdual : ¬ FiniteDimensional 𝕜 (StrongDual 𝕜 X) := fun _ ↦
      hX (FiniteDimensional.of_injective (inclusionInDoubleDualLi 𝕜 (E := X)).toLinearMap
        (inclusionInDoubleDualLi 𝕜 (E := X)).injective)
    have : Nontrivial X := not_subsingleton_iff_nontrivial.mp fun _ ↦ hX inferInstance
    simpa only [ENNReal.ofReal_one, one_pow, one_mul] using ge_of_tendsto
      (tendsto_ennreal_add_inv_pow_mul 1 n (polarizationConst_rclike_ne_top n))
      (Eventually.of_forall fun k : ℕ ↦ by
        obtain ⟨G, _, hG_dim, hG_eq, hG_dist⟩ :=
          exists_almost_euclidean_submodule_rclike_of_not_finiteDimensional
            hXdual n (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
        have : Nonempty (E₂ ≃L[𝕜] G) := hG_eq
        have : Nontrivial E₂ := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0,
          fun h ↦ by simpa using congrArg (fun v ↦ v ⟨0, hn⟩) h⟩⟩
        have : Nontrivial G := by rw [← Module.finrank_pos_iff (R := 𝕜), hG_dim]; exact hn
        obtain ⟨T, hT⟩ := (banachMazurDist_lt_iff (𝕜 := 𝕜) (E := E₂) (F := G)).mp hG_dist
        have hT_pos := continuousLinearEquiv_opNorm_pos T
        have hT_comm : ‖(T.symm : G →L[𝕜] E₂)‖ * ‖(T : E₂ →L[𝕜] G)‖ < 1 + 1 / ((k : ℝ) + 1) := by
          rwa [mul_comm]
        refine (polarizationConst_le_mul_of_pullback_rclike
            (continuousLinearEquiv_opNorm_pos T.symm) hT_pos
            (lt_of_lt_of_le zero_lt_one (one_le_polarizationConst (𝕜 := 𝕜) (X := X) n))
            fun φ ↦ ?_).trans (mul_le_mul_left
              (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hT_comm.le) n) _)
        let u : Fin n → E₂ := fun i ↦ (InnerProductSpace.toDual 𝕜 E₂).symm (φ i)
        let ψ : Fin n → StrongDual 𝕜 X := fun i ↦ (T (u i)).1
        refine ⟨ψ, fun i ↦ (by simp [u] : ‖φ i‖ = ‖T.symm (T (u i))‖).trans_le
          ((T.symm : G →L[𝕜] E₂).le_opNorm _), iSup_closedBall_prod_le_of_scaled_norm hT_pos.le
          (fun i x ↦ ψ i x) (fun i y ↦ φ i y) fun x hx ↦ ?_⟩
        let fx : StrongDual 𝕜 E₂ :=
          (ContinuousLinearMap.apply 𝕜 𝕜 x).comp (G.subtypeL.comp (T : E₂ →L[𝕜] G))
        let wx := (InnerProductSpace.toDual 𝕜 E₂).symm fx
        have hfx : ‖fx‖ ≤ ‖(T : E₂ →L[𝕜] G)‖ := ContinuousLinearMap.opNorm_le_bound _
          (norm_nonneg _) fun w ↦ ((T w).1.le_opNorm x).trans <| (mul_le_of_le_one_right
            (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)).trans ((T : E₂ →L[𝕜] G).le_opNorm w)
        refine ⟨((‖(T : E₂ →L[𝕜] G)‖⁻¹ : ℝ) : 𝕜) • wx, ?_, fun i ↦ ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal,
            abs_of_nonneg (inv_nonneg.mpr hT_pos.le)]
          exact (mul_le_mul_of_nonneg_left (by simpa [wx] using hfx)
            (inv_nonneg.mpr hT_pos.le)).trans_eq (inv_mul_cancel₀ hT_pos.ne')
        · have hnorm_eq : ‖ψ i x‖ = ‖φ i wx‖ := by
            change ‖fx (u i)‖ = ‖φ i wx‖
            rw [← InnerProductSpace.toDual_symm_apply]
            change ‖inner 𝕜 wx (u i)‖ = ‖φ i wx‖
            rw [← inner_conj_symm wx (u i), RCLike.norm_conj]
            simp only [u, InnerProductSpace.toDual_symm_apply]
          rw [hnorm_eq, map_smul, norm_smul, RCLike.norm_ofReal,
            abs_of_nonneg (inv_nonneg.mpr hT_pos.le), ← mul_assoc,
            mul_inv_cancel₀ hT_pos.ne', one_mul])

private lemma polarizationConst_euclidean_fin_le_of_le_rclike {𝕜 : Type*} [RCLike 𝕜]
    {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    polarizationConst 𝕜 k (EuclideanSpace 𝕜 (Fin m)) ≤
      polarizationConst 𝕜 k (EuclideanSpace 𝕜 (Fin n)) := by
  let ι : EuclideanSpace 𝕜 (Fin m) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin n ↦ if h : j.1 < m then x ⟨j.1, h⟩ else 0
      map_add' := fun x y ↦ by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun c x ↦ by ext j; dsimp; split_ifs <;> simp
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp only [EuclideanSpace.norm_sq_eq]
        have hs : (∑ j : Fin n, ‖if h : j.1 < m then x ⟨j.1, h⟩ else 0‖ ^ 2) =
            ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < m,
              ‖if h : j.1 < m then x ⟨j.1, h⟩ else 0‖ ^ 2 := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        refine hs.trans (Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
          (fun i _ ↦ ⟨Fin.castLE hmn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])) }
  rw [PaperLib.LinearIsometryEquiv.polarizationConst_congr ι.equivRange k]
  exact @InnerProductSpace.polarizationConst_submodule_le_rclike 𝕜 (EuclideanSpace 𝕜 (Fin n)) _ _ _
    (LinearMap.range ι.toLinearMap) inferInstance k

private lemma polarizationConst_le_rpow_mul_euclidean_of_finrank_le_rclike {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] {n : ℕ}
    (hdim : Module.finrank 𝕜 X ≤ n) : polarizationConst 𝕜 n X ≤
      (n : ℝ≥0∞) ^ ((n : ℝ) / 2) * polarizationConst 𝕜 n (EuclideanSpace 𝕜 (Fin n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · set m := Module.finrank 𝕜 X
    rcases Nat.eq_zero_or_pos m with hm0 | _
    · have : Subsingleton X := Module.finrank_zero_iff.mp hm0
      rw [polarizationConst_eq_zero_of_subsingleton hn]; exact bot_le
    · have hdist : banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin m)) X ≤ √(m : ℝ) := by
        rw [banachMazurDist_comm]; exact banachMazurDist_euclideanSpace_le_sqrt_finrank
      have hrpow_eq : (ENNReal.ofReal √(n : ℝ)) ^ n = (n : ℝ≥0∞) ^ ((n : ℝ) / 2) := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg n), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg n), mul_comm (1 / 2 : ℝ), mul_one_div,
          ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (by positivity),
          ENNReal.ofReal_natCast]
      exact ((polarizationConst_le_banachMazurDist_mul_rclike
          ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [m])⟩ n).trans
        (mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hdist.trans
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr hdim)))) n)
          (polarizationConst_euclidean_fin_le_of_le_rclike hdim n))).trans_eq (by rw [hrpow_eq])

/-- **Unified John-ellipsoid Euclidean upper comparison (`[RCLike 𝕜]`)**: for every normed space
`X` over `𝕜 ∈ {ℝ, ℂ}` and `n : ℕ`,
`polarizationConst 𝕜 n X ≤ n ^ (n / 2) * polarizationConst 𝕜 n ℓ_2^n`. -/
theorem _root_.NormedSpace.polarizationConst_le_rpow_mul_euclidean_rclike {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (n : ℕ) : polarizationConst 𝕜 n X ≤
      (n : ℝ≥0∞) ^ ((n : ℝ) / 2) * polarizationConst 𝕜 n (EuclideanSpace 𝕜 (Fin n)) :=
  (polarizationConst_le_iSup_finiteDimensional_rclike n).trans <| iSup_le fun ⟨S, hS, hd⟩ ↦
    @polarizationConst_le_rpow_mul_euclidean_of_finrank_le_rclike 𝕜 S _ _ _ hS n hd

/-- Unconditional lower bound `n ^ (n / 2) ≤ polarizationConst 𝕜 n (EuclideanSpace 𝕜 (Fin n))`
over `𝕜 ∈ {ℝ, ℂ}`, witnessed by the standard orthonormal basis. -/
theorem _root_.InnerProductSpace.rpow_le_polarizationConst_euclidean_rclike {𝕜 : Type*} [RCLike 𝕜]
    (n : ℕ) : (n : ℝ≥0∞) ^ ((n : ℝ) / 2) ≤
      polarizationConst 𝕜 n (EuclideanSpace 𝕜 (Fin n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let φ : Fin n → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin n)) := fun i ↦
      InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace.single i (1 : 𝕜))
    have hφ : ∀ i, ‖φ i‖ = 1 := fun i ↦ by simp [φ]
    have hsup : (⨆ x ∈ closedBall (0 : EuclideanSpace 𝕜 (Fin n)) 1,
        ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) ≤
        ((n : ℝ≥0∞) ^ ((n : ℝ) / 2))⁻¹ := iSup₂_le fun x hx ↦ by
      refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ennreal_ofReal_rpow_neg_div_two hn)
      have hx2 : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ 1 := by
        have h := pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2
        rwa [EuclideanSpace.norm_sq_eq, one_pow] at h
      refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans_le
        (prod_nonneg_le_rpow_of_sum_sq_le_one hn (fun i ↦ norm_nonneg (x i)) hx2)
      simp [φ, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    have hpol := (prod_norm_le_polarizationConst_mul_iSup
      (polarizationConst_rclike_ne_top (𝕜 := 𝕜) (X := EuclideanSpace 𝕜 (Fin n)) n) φ).trans
      (mul_le_mul_right hsup _)
    rw [show ENNReal.ofReal (∏ i : Fin n, ‖φ i‖) = 1 by simp [hφ]] at hpol
    have hc0 : (n : ℝ≥0∞) ^ ((n : ℝ) / 2) ≠ 0 :=
      (ENNReal.rpow_pos (Nat.cast_pos.mpr hn) (ENNReal.natCast_ne_top n)).ne'
    have hctop : (n : ℝ≥0∞) ^ ((n : ℝ) / 2) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top n)
    have hm := mul_le_mul_left hpol ((n : ℝ≥0∞) ^ ((n : ℝ) / 2))
    rwa [one_mul, mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, mul_one] at hm

end RCLikeTransferAndEuclidean

/-! ### 3. Cube Log-Averaging and Finite-Dimensional Bounds -/

section CubeAveraging

open NormedSpace PaperLib.NormedSpace TauCeti

private lemma two_mul_log_le_integral_log_interval (a : ℝ) :
    -2 ≤ ∫ s in a..(a + 2), Real.log |s| := by
  have hcongr : ∫ s in a..(a + 2), Real.log |s| = ∫ s in a..(a + 2), Real.log s :=
    intervalIntegral.integral_congr fun s _ ↦ Real.log_abs s
  rw [hcongr, integral_log]
  suffices h : 0 ≤ (a + 2) * Real.log (a + 2) - a * Real.log a by linarith
  have hmul_log_ge : ∀ p : ℝ, 0 < p → p - 1 ≤ p * Real.log p := fun p hp ↦ by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hp.le
    rw [mul_neg, mul_sub, mul_inv_cancel₀ hp.ne', mul_one] at h2
    linarith
  have hmul_log_nonneg : ∀ p : ℝ, 1 ≤ p → 0 ≤ p * Real.log p := fun p hp ↦
    mul_nonneg (by positivity) (Real.log_nonneg hp)
  have hmul_log_mono : ∀ p q : ℝ, 1 ≤ p → p ≤ q → p * Real.log p ≤ q * Real.log q :=
    fun p q hp hpq ↦ mul_le_mul hpq (Real.log_le_log (by positivity) hpq)
      (Real.log_nonneg hp) (by linarith)
  rcases lt_trichotomy a (-2) with ha_lt | rfl | ha_gt
  · set p := -a; set q := -(a + 2)
    have hq_pos : 0 < q := by linarith
    have hp_gt : 2 < p := by linarith
    have hrew : (a + 2) * Real.log (a + 2) - a * Real.log a = p * Real.log p - q * Real.log q := by
      have h1 : Real.log (a + 2) = Real.log q := by
        rw [show q = -(a + 2) from rfl, Real.log_neg_eq_log]
      have h2 : Real.log a = Real.log p := by
        rw [show p = -a from rfl, Real.log_neg_eq_log]
      rw [h1, h2]; dsimp [p, q]; ring
    rw [hrew]
    rcases le_or_gt q 1 with hq1 | hq1
    · have hq_nonpos : q * Real.log q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hq_pos.le (Real.log_nonpos hq_pos.le hq1)
      linarith [hmul_log_nonneg p (by linarith)]
    · linarith [hmul_log_mono q p hq1.le (by linarith)]
  · have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    norm_num [Real.log_neg_eq_log]; positivity
  · rcases le_or_gt 0 a with ha_nn | ha_neg
    · rcases le_or_gt a 1 with ha1 | ha1
      · rcases eq_or_lt_of_le ha_nn with rfl | ha_pos
        · have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          norm_num; positivity
        · have ha_nonpos : a * Real.log a ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ha_nn (Real.log_nonpos ha_nn ha1)
          linarith [hmul_log_nonneg (a + 2) (by linarith)]
      · linarith [hmul_log_mono a (a + 2) ha1.le (by linarith)]
    · set p := -a; set q := a + 2
      have hp_pos : 0 < p := by linarith
      have hq_pos : 0 < q := by linarith
      have hrew : (a + 2) * Real.log (a + 2) - a * Real.log a =
          q * Real.log q + p * Real.log p := by
        have h2 : Real.log a = Real.log p := by rw [show p = -a from rfl, Real.log_neg_eq_log]
        rw [h2]; dsimp [p, q]; ring
      rw [hrew]
      linarith [hmul_log_ge p hp_pos, hmul_log_ge q hq_pos]

private lemma intervalIntegrable_log_abs_add (r : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log |t + r|) volume (-1) 1 := by
  have h := (intervalIntegral.intervalIntegrable_log' (a := -1 + r) (b := 1 + r)).comp_add_right r
  rw [add_sub_cancel_right, add_sub_cancel_right] at h
  exact (intervalIntegrable_congr fun t _ ↦ (Real.log_abs _).symm).mp h

private lemma two_mul_log_sub_one_le_integral_log_abs_affine {a c : ℝ} (ha : a ≠ 0) :
    2 * (Real.log |a| - 1) ≤ ∫ t in (-1 : ℝ)..1, Real.log |a * t + c| := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hdecomp : ∀ᵐ t ∂volume,
      Real.log |a * t + c| = Real.log |a| + Real.log |t + c / a| := by
    have hs : ({-(c / a)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton _
    filter_upwards [hs] with t ht
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    have ht0 : t + c / a ≠ 0 := fun h ↦ ht (eq_neg_of_add_eq_zero_left h)
    have hmul : a * t + c = a * (t + c / a) := by field_simp [ha]
    rw [hmul, abs_mul, Real.log_mul ha_pos.ne' (abs_pos.mpr ht0).ne']
  rw [intervalIntegral.integral_congr_ae (hdecomp.mono fun t ht _ ↦ ht),
    intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_log_abs_add (c / a)),
    intervalIntegral.integral_const, smul_eq_mul, show (1 : ℝ) - -1 = 2 by norm_num]
  have hshift : ∫ t in (-1 : ℝ)..1, Real.log |t + c / a| =
      ∫ s in (-1 + c / a)..(-1 + c / a + 2), Real.log |s| := by
    rw [intervalIntegral.integral_comp_add_right (fun s ↦ Real.log |s|) (c / a)]; ring_nf
  linarith [two_mul_log_le_integral_log_interval (-1 + c / a), hshift]

private lemma two_mul_log_sub_one_le_integral_log_abs_affine_add_eps {a c ε : ℝ}
    (ha : a ≠ 0) (hε : 0 < ε) :
    2 * (Real.log |a| - 1) ≤ ∫ t in (-1 : ℝ)..1, Real.log (|a * t + c| + ε) := by
  have hs : ({-(c / a)} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton _
  have hdecomp : (fun t : ℝ ↦ Real.log |a| + Real.log |t + c / a|) =ᵐ[
      volume.restrict (Set.Ioc (-1) 1)] fun t : ℝ ↦ Real.log |a * t + c| := by
    filter_upwards [ae_restrict_of_ae hs] with t ht
    rw [Set.mem_singleton_iff] at ht
    have ht0 : t + c / a ≠ 0 := fun h0 ↦ ht (eq_neg_of_add_eq_zero_left h0)
    have hmul : a * t + c = a * (t + c / a) := by field_simp [ha]
    rw [hmul, abs_mul, Real.log_mul (abs_pos.mpr ha).ne' (abs_pos.mpr ht0).ne']
  have hint_l : IntervalIntegrable (fun t : ℝ ↦ Real.log |a * t + c|) volume (-1) 1 :=
    ((intervalIntegrable_const (c := Real.log |a|)).add
      (intervalIntegrable_log_abs_add (c / a))).congr_ae (by rwa [Set.uIoc_of_le (by norm_num)])
  have hcont_r : Continuous fun t : ℝ ↦ Real.log (|a * t + c| + ε) :=
    Continuous.log (by fun_prop) fun t ↦ by positivity
  have hint_r : IntervalIntegrable (fun t : ℝ ↦ Real.log (|a * t + c| + ε)) volume (-1) 1 :=
    hcont_r.continuousOn.intervalIntegrable
  have hmono : (fun t : ℝ ↦ Real.log |a * t + c|) ≤ᵐ[volume]
      fun t : ℝ ↦ Real.log (|a * t + c| + ε) := by
    filter_upwards [hs] with t ht
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    have hpos : 0 < |a * t + c| := abs_pos.mpr fun h0 ↦ ht <| by
      have hmul : a * (t + c / a) = 0 := by
        calc a * (t + c / a) = a * t + c := by field_simp [ha]
          _ = 0 := h0
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left ha)
    exact Real.log_le_log hpos (by linarith)
  exact (two_mul_log_sub_one_le_integral_log_abs_affine ha).trans
    (intervalIntegral.integral_mono_ae (by norm_num) hint_l hint_r hmono)

private lemma prod_add_sub_prod_le {n : ℕ} {a : Fin n → ℝ} {B ε : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haB : ∀ i, a i ≤ B) (hε : 0 ≤ ε) :
    ∏ i : Fin n, (a i + ε) - ∏ i : Fin n, a i ≤ (B + ε) ^ n - B ^ n := by
  have haux : ∀ s : Finset (Fin n),
      ∏ i ∈ s, (a i + ε) - ∏ i ∈ s, a i ≤ (B + ε) ^ s.card - B ^ s.card := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.card_insert_of_notMem hk,
        pow_succ', pow_succ']
      have hP_le : ∏ i ∈ s, a i ≤ B ^ s.card := by
        calc ∏ i ∈ s, a i ≤ ∏ _i ∈ s, B :=
              Finset.prod_le_prod₀ (fun i _ ↦ ha0 i) fun i _ ↦ haB i
          _ = B ^ s.card := Finset.prod_const _
      have hP_nn : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg fun i _ ↦ ha0 i
      have hB_nn : 0 ≤ B := (ha0 k).trans (haB k)
      have hdiff_nn : 0 ≤ ∏ i ∈ s, (a i + ε) - ∏ i ∈ s, a i :=
        sub_nonneg.mpr (Finset.prod_le_prod₀ (fun i _ ↦ ha0 i) fun i _ ↦ by linarith)
      nlinarith [haB k]
  simpa using haux Finset.univ

private lemma exists_coord_abs_ge_inv_sqrt {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1)))
    (hu : ‖u‖ = 1) : ∃ j₀ : Fin (m + 1), (√((m : ℝ) + 1))⁻¹ ≤ |u j₀| := by
  by_contra! hlt
  have hsq : ∀ j, u j ^ 2 < ((m : ℝ) + 1)⁻¹ := fun j ↦ by
    have hj := pow_lt_pow_left₀ (hlt j) (abs_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [sq_abs, inv_pow, Real.sq_sqrt (by positivity)] at hj
  have hsum_lt : ∑ j : Fin (m + 1), u j ^ 2 < 1 := by
    calc ∑ j : Fin (m + 1), u j ^ 2
        < ∑ _j : Fin (m + 1), ((m : ℝ) + 1)⁻¹ :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hsq j
      _ = ((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hsum_eq : ∑ j : Fin (m + 1), u j ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  linarith

private lemma exists_mem_cube_prod_abs_inner_ge {m n : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin (m + 1))) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ x₀ ∈ Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Icc (-1 : ℝ) 1),
      (Real.exp 1 * √((m : ℝ) + 1)) ^ (-(n : ℝ)) ≤
        ∏ i : Fin n, |⟪u i, WithLp.toLp 2 x₀⟫| := by
  let cube : Set (Fin (m + 1) → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc (-1 : ℝ) 1)
  have hcube_compact : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcube_nonempty : cube.Nonempty := ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, by simp⟩
  have hcont_prod : Continuous fun x : Fin (m + 1) → ℝ ↦
      ∏ i : Fin n, |⟪u i, WithLp.toLp 2 x⟫| :=
    continuous_finsetProd Finset.univ fun i _ ↦
      (continuous_const.inner (PiLp.continuous_toLp 2 _)).abs
  obtain ⟨x₀, hx₀, hx₀_max⟩ := hcube_compact.exists_isMaxOn hcube_nonempty hcont_prod.continuousOn
  refine ⟨x₀, hx₀, ?_⟩
  let S : ℝ := ∏ i : Fin n, |⟪u i, WithLp.toLp 2 x₀⟫|
  let B : ℝ := √((m : ℝ) + 1)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hnorm_cube : ∀ x ∈ cube, ‖WithLp.toLp 2 x‖ ≤ B := fun x hx ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin (m + 1), ‖x j‖ ^ 2 ≤ ∑ _j : Fin (m + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hj := hx j (Set.mem_univ j)
            rw [Real.norm_eq_abs, sq_abs]
            nlinarith [hj.1, hj.2]
      _ = (m : ℝ) + 1 := by simp
  have h_eps : ∀ ε : ℝ, 0 < ε → (Real.exp 1 * B) ^ (-(n : ℝ)) ≤
      S + ((B + ε) ^ n - B ^ n) := fun ε hε ↦ by
    let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)
    have hμ_icc : μ (Set.Icc (-1 : ℝ) 1) = 1 := by
      simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
        Set.inter_self, Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num,
        ENNReal.ofReal_ofNat]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    have hμ_prob : IsProbabilityMeasure μ :=
      ⟨by simpa [μ, Measure.restrict_apply MeasurableSet.univ] using hμ_icc⟩
    let P : Measure (Fin (m + 1) → ℝ) := Measure.pi (fun _ ↦ μ)
    let P' : Measure (Fin m → ℝ) := Measure.pi (fun _ ↦ μ)
    have hP_cube : P cube = 1 := by
      change (Measure.pi fun _ ↦ μ) (Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1) = 1
      rw [Measure.pi_pi]
      simp [hμ_icc]
    have hP_res : P.restrict cube = P :=
      Measure.restrict_eq_self_of_ae_mem <| by
        rw [ae_iff, show {a | a ∉ cube} = cubeᶜ from rfl,
          measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
            (measure_ne_top P cube), hP_cube, measure_univ, tsub_self]
    let g : Fin n → (Fin (m + 1) → ℝ) → ℝ :=
      fun i x ↦ Real.log (|⟪u i, WithLp.toLp 2 x⟫| + ε)
    have hg_cont : ∀ i, Continuous (g i) := fun i ↦
      Continuous.log (by fun_prop) fun x ↦ by positivity
    have hg_int : ∀ i, Integrable (g i) P := fun i ↦ by
      rw [← hP_res]
      exact (hg_cont i).continuousOn.integrableOn_compact hcube_compact
    have hg_single : ∀ i, Real.log B⁻¹ - 1 ≤ ∫ x, g i x ∂P := fun i ↦ by
      obtain ⟨j₀, hj₀⟩ := exists_coord_abs_ge_inv_sqrt (u i) (hu i)
      let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j₀).symm
      have hem : MeasurePreserving e (μ.prod P') P :=
        (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) j₀).symm
      have hge_int : Integrable (fun z : ℝ × (Fin m → ℝ) ↦ g i (e z)) (μ.prod P') :=
        (hem.integrable_comp_emb e.measurableEmbedding).mpr (hg_int i)
      rw [← hem.integral_comp' (g i), integral_prod_symm _ hge_int]
      have hinner_eval : ∀ (t : ℝ) (y : Fin m → ℝ),
          ⟪u i, WithLp.toLp 2 (e (t, y))⟫ =
            u i j₀ * t + ∑ k : Fin m, u i (j₀.succAbove k) * y k := fun t y ↦ by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
        rw [Fin.sum_univ_succAbove _ j₀]
        simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_comm]
      have hline : ∀ y : Fin m → ℝ, Real.log B⁻¹ - 1 ≤ ∫ t, g i (e (t, y)) ∂μ := fun y ↦ by
        have hint_eq : ∫ t, g i (e (t, y)) ∂μ =
            2⁻¹ * ∫ t in (-1 : ℝ)..1, Real.log (|u i j₀ * t +
              ∑ k : Fin m, u i (j₀.succAbove k) * y k| + ε) := by
          simp only [g, hinner_eval, μ, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
            ENNReal.toReal_ofNat]
          rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
        rw [hint_eq]
        have ha_ne : u i j₀ ≠ 0 := fun h0 ↦ by
          have hj₀' : B⁻¹ ≤ 0 := by rw [h0, abs_zero] at hj₀; exact hj₀
          exact (inv_pos.mpr hB_pos).not_ge hj₀'
        have h1d := two_mul_log_sub_one_le_integral_log_abs_affine_add_eps ha_ne
          (c := ∑ k : Fin m, u i (j₀.succAbove k) * y k) hε
        have hlog_ge : Real.log B⁻¹ ≤ Real.log |u i j₀| :=
          Real.log_le_log (inv_pos.mpr hB_pos) (by simpa [B] using hj₀)
        linarith
      calc Real.log B⁻¹ - 1 = ∫ _y : Fin m → ℝ, (Real.log B⁻¹ - 1) ∂P' := by
            rw [integral_const]; simp
        _ ≤ ∫ y : Fin m → ℝ, ∫ t, g i (e (t, y)) ∂μ ∂P' :=
            integral_mono (integrable_const _) hge_int.integral_prod_right hline
    have hsum_int : (n : ℝ) * (Real.log B⁻¹ - 1) ≤ ∫ x, ∑ i : Fin n, g i x ∂P := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hg_int i]
      calc (n : ℝ) * (Real.log B⁻¹ - 1) = ∑ _i : Fin n, (Real.log B⁻¹ - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, ∫ x, g i x ∂P := Finset.sum_le_sum fun i _ ↦ hg_single i
    have hM_pos : 0 < S + ((B + ε) ^ n - B ^ n) := by
      have hS_nn : 0 ≤ S := Finset.prod_nonneg fun i _ ↦ abs_nonneg _
      have h1 : 0 < (B + ε) ^ n - B ^ n :=
        sub_pos.mpr (pow_lt_pow_left₀ (by linarith) hB_pos.le hn.ne')
      linarith
    have hupper : ∫ x, ∑ i : Fin n, g i x ∂P ≤
        Real.log (S + ((B + ε) ^ n - B ^ n)) := by
      have hpt : ∀ x ∈ cube, ∑ i : Fin n, g i x ≤ Real.log (S + ((B + ε) ^ n - B ^ n)) :=
        fun x hx ↦ by
        rw [← Real.log_prod fun i _ ↦ by positivity]
        refine Real.log_le_log (Finset.prod_pos fun i _ ↦ by positivity) ?_
        have hle_B : ∀ i : Fin n, |⟪u i, WithLp.toLp 2 x⟫| ≤ B := fun i ↦
          (abs_real_inner_le_norm _ _).trans <| by
            rw [hu i, one_mul]; exact hnorm_cube x hx
        have hdiff := prod_add_sub_prod_le (fun i ↦ abs_nonneg (⟪u i, WithLp.toLp 2 x⟫)) hle_B hε.le
        have hS_x : ∏ i : Fin n, |⟪u i, WithLp.toLp 2 x⟫| ≤ S := hx₀_max hx
        linarith
      rw [← hP_res]
      calc ∫ x in cube, ∑ i : Fin n, g i x ∂P
          ≤ ∫ _x in cube, Real.log (S + ((B + ε) ^ n - B ^ n)) ∂P :=
            setIntegral_mono_on (integrable_finsetSum Finset.univ fun i _ ↦ (hg_int i).integrableOn)
              (integrable_const _) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hpt
        _ = Real.log (S + ((B + ε) ^ n - B ^ n)) := by
            simp [Measure.real, hP_cube]
    have hlog_le : (n : ℝ) * (Real.log B⁻¹ - 1) ≤ Real.log (S + ((B + ε) ^ n - B ^ n)) :=
      hsum_int.trans hupper
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hM_pos] at hexp
    refine le_trans (le_of_eq ?_) hexp
    calc (Real.exp 1 * B) ^ (-(n : ℝ))
        = ((Real.exp 1 * B)⁻¹) ^ (n : ℕ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
      _ = Real.exp (Real.log B⁻¹ - 1) ^ (n : ℕ) := by
          congr 1; rw [Real.exp_sub, Real.exp_log (inv_pos.mpr hB_pos), div_eq_mul_inv,
            mul_inv, mul_comm]
      _ = Real.exp ((n : ℝ) * (Real.log B⁻¹ - 1)) := by
          rw [← Real.exp_nat_mul]
  have hlim : Tendsto (fun k : ℕ ↦ S + ((B + 1 / ((k : ℝ) + 1)) ^ n - B ^ n)) atTop (𝓝 S) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := ((tendsto_const_nhds (x := B)).add h0).pow n
    rw [add_zero] at h1
    have h2 := tendsto_const_nhds (x := S) |>.add (h1.sub (tendsto_const_nhds (x := B ^ n)))
    simpa only [sub_self, add_zero] using h2
  exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ h_eps (1 / ((k : ℝ) + 1)) (by positivity))

/-- Exponential dimension bound on real Euclidean spaces:
`polarizationConst ℝ n (EuclideanSpace ℝ (Fin d)) ≤ (Real.exp 1 * d) ^ n`. -/
theorem _root_.NormedSpace.polarizationConst_euclidean_real_le_exp_mul_dim_pow (n d : ℕ) :
    polarizationConst ℝ n (EuclideanSpace ℝ (Fin d)) ≤
      (ENNReal.ofReal (Real.exp 1 * d)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [polarizationConst_eq_zero_of_subsingleton hn]; exact bot_le
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hC_pos : 0 < Real.exp 1 * (m.succ : ℝ) := by positivity
      refine polarizationConst_le_of_forall_unit
        (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hC_pos) n) fun φ hφ ↦ ?_
      let u : Fin n → EuclideanSpace ℝ (Fin (m + 1)) :=
        fun i ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm (φ i)
      have hu : ∀ i, ‖u i‖ = 1 := fun i ↦ by simpa [u] using hφ i
      obtain ⟨x₀, hx₀, hprod⟩ := exists_mem_cube_prod_abs_inner_ge u hu
      let B : ℝ := √((m : ℝ) + 1)
      have hB_pos : 0 < B := Real.sqrt_pos.mpr hm1
      let v : EuclideanSpace ℝ (Fin (m + 1)) := B⁻¹ • WithLp.toLp 2 x₀
      have hv_ball : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le)]
        have hnorm_x₀ : ‖WithLp.toLp 2 x₀‖ ≤ B := by
          rw [PiLp.norm_eq_of_L2]
          refine Real.sqrt_le_sqrt ?_
          calc ∑ j : Fin (m + 1), ‖x₀ j‖ ^ 2 ≤ ∑ _j : Fin (m + 1), (1 : ℝ) :=
                Finset.sum_le_sum fun j _ ↦ by
                  have hj := hx₀ j (Set.mem_univ j)
                  rw [Real.norm_eq_abs, sq_abs]
                  nlinarith [hj.1, hj.2]
            _ = (m : ℝ) + 1 := by simp
        exact (mul_le_mul_of_nonneg_left hnorm_x₀ (inv_nonneg.mpr hB_pos.le)).trans_eq
          (inv_mul_cancel₀ hB_pos.ne')
      have hv_prod : (Real.exp 1 * ((m : ℝ) + 1)) ^ (-(n : ℝ)) ≤ ∏ i : Fin n, ‖φ i v‖ := by
        have hinner : ∀ i : Fin n, ‖φ i v‖ = B⁻¹ * |⟪u i, WithLp.toLp 2 x₀⟫| := fun i ↦ by
          have h1 : φ i v = B⁻¹ * ⟪u i, WithLp.toLp 2 x₀⟫ := by
            simp only [v, map_smul, smul_eq_mul]
            congr 1
            simp [u, InnerProductSpace.toDual_symm_apply]
          rw [h1, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hB_pos)]
        rw [Finset.prod_congr rfl fun i _ ↦ hinner i, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc (Real.exp 1 * ((m : ℝ) + 1)) ^ (-(n : ℝ))
            = (B * (Real.exp 1 * B)) ^ (-(n : ℝ)) := by
              congr 1; dsimp [B]; rw [mul_left_comm, Real.mul_self_sqrt hm1.le]
          _ = B ^ (-(n : ℝ)) * (Real.exp 1 * B) ^ (-(n : ℝ)) :=
              Real.mul_rpow hB_pos.le (by positivity)
          _ = B⁻¹ ^ n * (Real.exp 1 * B) ^ (-(n : ℝ)) := by
              rw [Real.rpow_neg hB_pos.le, Real.rpow_natCast, inv_pow]
          _ ≤ B⁻¹ ^ n * ∏ i : Fin n, |⟪u i, WithLp.toLp 2 x₀⟫| :=
              mul_le_mul_of_nonneg_left hprod (pow_nonneg (inv_nonneg.mpr hB_pos.le) n)
      have hB_sup := (ENNReal.ofReal_le_ofReal hv_prod).trans (le_iSup₂ (f := fun y _ ↦
        ENNReal.ofReal (∏ i : Fin n, ‖φ i y‖)) v hv_ball)
      have hcast : (m.succ : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hCm : 0 < Real.exp 1 * ((m : ℝ) + 1) := by positivity
      have henn_eq : (ENNReal.ofReal (Real.exp 1 * (m.succ : ℝ))) ^ n *
          ENNReal.ofReal ((Real.exp 1 * ((m : ℝ) + 1)) ^ (-(n : ℝ))) = 1 := by
        rw [hcast, ← ENNReal.ofReal_pow hCm.le, ← ENNReal.ofReal_mul (pow_nonneg hCm.le n),
          ← Real.rpow_natCast, ← Real.rpow_add hCm, add_neg_cancel, Real.rpow_zero,
          ENNReal.ofReal_one]
      calc (1 : ℝ≥0∞)
          = (ENNReal.ofReal (Real.exp 1 * (m.succ : ℝ))) ^ n *
              ENNReal.ofReal ((Real.exp 1 * ((m : ℝ) + 1)) ^ (-(n : ℝ))) := henn_eq.symm
        _ ≤ (ENNReal.ofReal (Real.exp 1 * (m.succ : ℝ))) ^ n *
              ⨆ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
                ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖) := by gcongr

/-- Exponential dimension bound on real and complex Euclidean spaces (`[RCLike 𝕜]`):
`polarizationConst 𝕜 n (EuclideanSpace 𝕜 (Fin d)) ≤ (Real.exp 1 * 2 * d) ^ n`. -/
theorem _root_.NormedSpace.polarizationConst_euclidean_le_exp_mul_dim_pow {𝕜 : Type*} [RCLike 𝕜]
    (n d : ℕ) :
    polarizationConst 𝕜 n (EuclideanSpace 𝕜 (Fin d)) ≤
      (ENNReal.ofReal (Real.exp 1 * 2 * d)) ^ n := by
  let ι : RealView 𝕜 (EuclideanSpace 𝕜 (Fin d)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d * 2)) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun k : Fin (d * 2) ↦
        let p := (finProdFinEquiv (m := d) (n := 2)).symm k
        if p.2 = 0 then RCLike.re (x.val.ofLp p.1) else RCLike.im (x.val.ofLp p.1)
      map_add' := fun x y ↦ by
        ext k; dsimp; split_ifs <;> simp [show (x + y).val = x.val + y.val from rfl]
      map_smul' := fun c x ↦ by
        ext k; dsimp
        have hsm : (c • x).val = (c : 𝕜) • x.val := rfl
        rw [hsm]
        split_ifs <;> simp [RCLike.smul_re, RCLike.smul_im]
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq]
        change ∑ k : Fin (d * 2), ‖if ((finProdFinEquiv (m := d) (n := 2)).symm k).2 = 0 then
            RCLike.re (x.val.ofLp ((finProdFinEquiv (m := d) (n := 2)).symm k).1) else
            RCLike.im (x.val.ofLp ((finProdFinEquiv (m := d) (n := 2)).symm k).1)‖ ^ 2 = ‖x.val‖ ^ 2
        rw [EuclideanSpace.norm_sq_eq x.val,
          (finProdFinEquiv (m := d) (n := 2)).symm.sum_comp (fun p : Fin d × Fin 2 ↦
            ‖if p.2 = 0 then RCLike.re (x.val.ofLp p.1) else RCLike.im (x.val.ofLp p.1)‖ ^ 2),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_two]
        simp only [↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
        rw [RCLike.norm_sq_eq_def, ← sq, ← sq] }
  have h1 : polarizationConst 𝕜 n (EuclideanSpace 𝕜 (Fin d)) ≤
      polarizationConst ℝ n (RealView 𝕜 (EuclideanSpace 𝕜 (Fin d))) :=
    polarizationConst_le_realView n
  have h2 : polarizationConst ℝ n (RealView 𝕜 (EuclideanSpace 𝕜 (Fin d))) ≤
      polarizationConst ℝ n (EuclideanSpace ℝ (Fin (d * 2))) := by
    rw [PaperLib.LinearIsometryEquiv.polarizationConst_congr ι.equivRange n]
    exact @InnerProductSpace.polarizationConst_submodule_le_rclike ℝ
      (EuclideanSpace ℝ (Fin (d * 2))) _ _ _ (LinearMap.range ι.toLinearMap) inferInstance n
  have h3 := polarizationConst_euclidean_real_le_exp_mul_dim_pow n (d * 2)
  refine h1.trans (h2.trans (h3.trans_eq ?_))
  congr 2; push_cast; ring

/-- For any finite-dimensional normed space `X` over `𝕜 ∈ {ℝ, ℂ}`, `c_n(X)` grows at most
exponentially in `n`. -/
theorem _root_.NormedSpace.exists_pow_ge_polarizationConst_of_finiteDimensional {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, polarizationConst 𝕜 n X ≤ (ENNReal.ofReal C) ^ n := by
  set d := Module.finrank 𝕜 X
  refine ⟨√(d : ℝ) * (Real.exp 1 * 2 * d), by positivity, fun n ↦ ?_⟩
  have hbm : banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin d)) X ≤ √(d : ℝ) := by
    rw [banachMazurDist_comm]; exact banachMazurDist_euclideanSpace_le_sqrt_finrank
  have hne : Nonempty (EuclideanSpace 𝕜 (Fin d) ≃L[𝕜] X) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr (by simp [d])
  calc polarizationConst 𝕜 n X
      ≤ (ENNReal.ofReal (banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin d)) X)) ^ n *
          polarizationConst 𝕜 n (EuclideanSpace 𝕜 (Fin d)) :=
        polarizationConst_le_banachMazurDist_mul_rclike hne n
    _ ≤ (ENNReal.ofReal √(d : ℝ)) ^ n * (ENNReal.ofReal (Real.exp 1 * 2 * d)) ^ n :=
        mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hbm) n)
          (polarizationConst_euclidean_le_exp_mul_dim_pow n d)
    _ = (ENNReal.ofReal (√(d : ℝ) * (Real.exp 1 * 2 * d))) ^ n := by
        rw [← mul_pow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg d)]

end CubeAveraging

/-! ### 4. Fekete Supermultiplicativity, Convergence, and Dimension Dichotomy -/

section FeketeAndConvergence

open NormedSpace PaperLib.NormedSpace

/-- **Supermultiplicativity of linear polarization constants**: for every normed space `X` over
`𝕜 ∈ {ℝ, ℂ}` and `m, n : ℕ`, `c_m(X) * c_n(X) ≤ c_{m + n}(X)`. -/
theorem _root_.NormedSpace.polarizationConst_mul_le_add {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (m n : ℕ) :
    polarizationConst 𝕜 m X * polarizationConst 𝕜 n X ≤ polarizationConst 𝕜 (m + n) X := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rcases subsingleton_or_nontrivial X with hsub | hnontriv
      · rw [polarizationConst_eq_zero_of_subsingleton hm, zero_mul]; exact bot_le
      · have hm0 : polarizationConst 𝕜 m X ≠ 0 :=
          (lt_of_lt_of_le zero_lt_one (one_le_polarizationConst m)).ne'
        rw [← ENNReal.inv_le_inv, ENNReal.mul_inv (Or.inl hm0)
          (Or.inl (polarizationConst_rclike_ne_top m)), inv_polarizationConst_eq_iInf_iSup,
          inv_polarizationConst_eq_iInf_iSup, inv_polarizationConst_eq_iInf_iSup]
        let S (k : ℕ) (φ : Fin k → sphere (0 : StrongDual 𝕜 X) 1) : ℝ≥0∞ :=
          ⨆ x : sphere (0 : X) 1, ENNReal.ofReal (∏ i : Fin k, ‖(φ i).1 x.1‖)
        have hS_le : ∀ k φ, S k φ ≤ 1 := fun k φ ↦ iSup_le fun x ↦ ENNReal.ofReal_le_one.mpr <|
          Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
            ((φ i).1.le_opNorm x.1).trans_eq (by
              rw [mem_sphere_zero_iff_norm.mp (φ i).2, mem_sphere_zero_iff_norm.mp x.2, mul_one])
        have hS_ne_top : ∀ k φ, S k φ ≠ ⊤ :=
          fun k φ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hS_le k φ)
        obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
        obtain ⟨φ₀, hφ₀, _⟩ := exists_dual_vector 𝕜 x₀ (norm_ne_zero_iff.mpr hx₀)
        let s₀ : sphere (0 : StrongDual 𝕜 X) 1 := ⟨φ₀, mem_sphere_zero_iff_norm.mpr hφ₀⟩
        have : Nonempty (Fin m → sphere (0 : StrongDual 𝕜 X) 1) := ⟨fun _ ↦ s₀⟩
        have : Nonempty (Fin n → sphere (0 : StrongDual 𝕜 X) 1) := ⟨fun _ ↦ s₀⟩
        have hiInf_ne_top : (⨅ ψ : Fin n → sphere (0 : StrongDual 𝕜 X) 1, S n ψ) ≠ ⊤ :=
          ne_top_of_le_ne_top (hS_ne_top n fun _ ↦ s₀) (iInf_le _ _)
        have hpair : ∀ (φ : Fin m → sphere (0 : StrongDual 𝕜 X) 1)
            (ψ : Fin n → sphere (0 : StrongDual 𝕜 X) 1),
            (⨅ χ : Fin (m + n) → sphere (0 : StrongDual 𝕜 X) 1, S (m + n) χ) ≤
              S m φ * S n ψ := fun φ ψ ↦ by
          let χ : Fin (m + n) → sphere (0 : StrongDual 𝕜 X) 1 := Fin.append φ ψ
          refine (iInf_le (S (m + n)) χ).trans (iSup_le fun x ↦ ?_)
          have hprod : ∏ i : Fin (m + n), ‖(χ i).1 x.1‖ =
              (∏ i : Fin m, ‖(φ i).1 x.1‖) * (∏ j : Fin n, ‖(ψ j).1 x.1‖) := by
            simp [χ, Fin.prod_univ_add]
          rw [hprod, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
          exact mul_le_mul' (le_iSup (fun y : sphere (0 : X) 1 ↦
              ENNReal.ofReal (∏ i : Fin m, ‖(φ i).1 y.1‖)) x)
            (le_iSup (fun y : sphere (0 : X) 1 ↦
              ENNReal.ofReal (∏ j : Fin n, ‖(ψ j).1 y.1‖)) x)
        have h1 : ∀ φ : Fin m → sphere (0 : StrongDual 𝕜 X) 1,
            (⨅ χ : Fin (m + n) → sphere (0 : StrongDual 𝕜 X) 1, S (m + n) χ) ≤
              S m φ * (⨅ ψ : Fin n → sphere (0 : StrongDual 𝕜 X) 1, S n ψ) := fun φ ↦ by
          rw [ENNReal.mul_iInf (fun h ↦ absurd h (hS_ne_top m φ))]
          exact le_iInf fun ψ ↦ hpair φ ψ
        rw [ENNReal.iInf_mul (fun h ↦ absurd h hiInf_ne_top)]
        exact le_iInf h1

/-- Superadditivity of `n ↦ Real.log (polarizationConst 𝕜 n X).toReal` on nontrivial normed spaces
over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem _root_.NormedSpace.superadditive_log_polarizationConst {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] (m n : ℕ) :
    Real.log (polarizationConst 𝕜 m X).toReal + Real.log (polarizationConst 𝕜 n X).toReal ≤
      Real.log (polarizationConst 𝕜 (m + n) X).toReal := by
  have hm_pos : 0 < (polarizationConst 𝕜 m X).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one (one_le_polarizationConst m)).ne'
      (polarizationConst_rclike_ne_top m)
  have hn_pos : 0 < (polarizationConst 𝕜 n X).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one (one_le_polarizationConst n)).ne'
      (polarizationConst_rclike_ne_top n)
  rw [← Real.log_mul hm_pos.ne' hn_pos.ne']
  exact Real.log_le_log (mul_pos hm_pos hn_pos) <| by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (polarizationConst_rclike_ne_top (m + n))
      (polarizationConst_mul_le_add m n)

/-- **General Fekete convergence**: whenever `(c_k(X)^{1/k})_{k ≥ 1}` is bounded above on a
normed space `X` over `𝕜 ∈ {ℝ, ℂ}`, the limit `lim_{k → ∞} c_k(X)^{1/k}` exists and equals
`asymptoticPolarizationConst 𝕜 X`. -/
theorem _root_.NormedSpace.tendsto_polarizationConst_rpow_of_isBoundedUnder {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ)))) :
    Tendsto (fun k : ℕ ↦ (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ)))
      Filter.atTop (𝓝 (asymptoticPolarizationConst 𝕜 X).toReal) := by
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · have hzero : ∀ᶠ k : ℕ in Filter.atTop,
        (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ)) = 0 :=
      (Filter.eventually_gt_atTop 0).mono fun k hk ↦ by
        rw [polarizationConst_eq_zero_of_subsingleton hk, ENNReal.toReal_zero,
          Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hk.ne'))]
    have ht : Tendsto (fun k : ℕ ↦ (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ)))
        Filter.atTop (𝓝 0) := tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
    rwa [asymptoticPolarizationConst_eq_zero_of_subsingleton, ENNReal.toReal_zero]
  · let u : ℕ → ℝ := fun k ↦ -Real.log (polarizationConst 𝕜 k X).toReal
    have hu_sub : Subadditive u := fun m n ↦ by
      dsimp [u]; linarith [superadditive_log_polarizationConst (𝕜 := 𝕜) (X := X) m n]
    obtain ⟨B, hB⟩ := hbdd
    rw [Filter.eventually_map, Filter.eventually_atTop] at hB
    obtain ⟨N, hN⟩ := hB
    let B' := max B (max 1 (Finset.sup' (Finset.range (N + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun k ↦ (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ))))
    have hB'_pos : 0 < B' := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_max_right _ _))
    have hle_B' : ∀ k : ℕ, 0 < k → (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ)) ≤ B' :=
      fun k hk ↦ by
      rcases le_or_gt N k with hkN | hkN
      · exact (hN k hkN).trans (le_max_left _ _)
      · exact (Finset.le_sup' (fun j ↦ (polarizationConst 𝕜 j X).toReal ^ (1 / (j : ℝ)))
          (Finset.mem_range.mpr (by omega))).trans
          (le_trans (le_max_right _ _) (le_max_right _ _))
    have hu_bdd : BddBelow (Set.range fun k : ℕ ↦ u k / (k : ℝ)) := by
      refine ⟨-Real.log B', Set.forall_mem_range.mpr fun k ↦ ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Nat.cast_zero, div_zero]
        have h1 : 1 ≤ B' := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith [Real.log_nonneg h1]
      · have hpos : 0 < (polarizationConst 𝕜 k X).toReal :=
          ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one (one_le_polarizationConst k)).ne'
            (polarizationConst_rclike_ne_top k)
        have hlog_le : Real.log ((polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ))) ≤
            Real.log B' := Real.log_le_log (Real.rpow_pos_of_pos hpos _) (hle_B' k hk)
        rw [Real.log_rpow hpos, one_div, inv_mul_eq_div] at hlog_le
        dsimp [u]; rw [neg_div]; linarith
    have hlim := hu_sub.tendsto_lim hu_bdd
    have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-(u k / (k : ℝ)))) Filter.atTop
        (𝓝 (Real.exp (-hu_sub.lim))) := Real.continuous_exp.continuousAt.tendsto.comp hlim.neg
    have ht : Tendsto (fun k : ℕ ↦ (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ)))
        Filter.atTop (𝓝 (Real.exp (-hu_sub.lim))) := by
      refine hexp.congr' ((Filter.eventually_gt_atTop 0).mono fun k _ ↦ ?_)
      have hpos : 0 < (polarizationConst 𝕜 k X).toReal :=
        ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one (one_le_polarizationConst k)).ne'
          (polarizationConst_rclike_ne_top k)
      dsimp [u]
      rw [neg_div, neg_neg, Real.rpow_def_of_pos hpos, one_div, ← div_eq_mul_inv]
    have ht_enn : Tendsto (fun k : ℕ ↦ (polarizationConst 𝕜 k X) ^ (1 / (k : ℝ)))
        Filter.atTop (𝓝 (ENNReal.ofReal (Real.exp (-hu_sub.lim)))) := by
      refine (ENNReal.tendsto_ofReal ht).congr fun k ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal (polarizationConst_rclike_ne_top k)]
    have hasymp : asymptoticPolarizationConst 𝕜 X = ENNReal.ofReal (Real.exp (-hu_sub.lim)) := by
      rw [asymptoticPolarizationConst_def, ht_enn.limsup_eq]
    rwa [hasymp, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **Upper bound on `c_k(X)^{1/k}` gives `IsBoundedUnder`**. -/
theorem _root_.NormedSpace.isBoundedUnder_polarizationConst_rpow_of_finiteDimensional
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ))) := by
  obtain ⟨C, hC, hpow⟩ := exists_pow_ge_polarizationConst_of_finiteDimensional (𝕜 := 𝕜) (X := X)
  refine ⟨max C 1, Filter.eventually_map.mpr <| (Filter.eventually_gt_atTop 0).mono fun k hk ↦ ?_⟩
  have hle : (polarizationConst 𝕜 k X).toReal ≤ C ^ k := by
    have h1 := ENNReal.toReal_mono (by simp) (hpow k)
    rwa [← ENNReal.ofReal_pow hC, ENNReal.toReal_ofReal (pow_nonneg hC k)] at h1
  calc (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ))
      ≤ (C ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hle (by positivity)
    _ = C := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
    _ ≤ max C 1 := le_max_left _ _

/-- **Finite-dimensional Fekete convergence**: for every finite-dimensional normed space `X` over
`𝕜 ∈ {ℝ, ℂ}`, `c_k(X)^{1/k}` converges to `asymptoticPolarizationConst 𝕜 X`. -/
theorem _root_.NormedSpace.tendsto_polarizationConst_rpow_of_finiteDimensional {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] :
    Tendsto (fun k : ℕ ↦ (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ)))
      Filter.atTop (𝓝 (asymptoticPolarizationConst 𝕜 X).toReal) :=
  tendsto_polarizationConst_rpow_of_isBoundedUnder
    isBoundedUnder_polarizationConst_rpow_of_finiteDimensional

/-- **Infinite-dimensional divergence**: for every infinite-dimensional normed space `X` over
`𝕜 ∈ {ℝ, ℂ}`, `c_k(X)^{1/k} → +∞` as `k → ∞`. -/
theorem _root_.NormedSpace.tendsto_polarizationConst_rpow_atTop_of_not_finiteDimensional_rclike
    {𝕜 : Type} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : ¬ FiniteDimensional 𝕜 X) :
    Tendsto (fun k : ℕ ↦ (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ)))
      Filter.atTop Filter.atTop := by
  have hsqrt : Tendsto (fun k : ℕ ↦ √(k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ((Filter.eventually_gt_atTop 0).mono fun k hk ↦ ?_) hsqrt
  have hle : ((k : ℝ≥0∞) ^ ((k : ℝ) / 2)) ≤ polarizationConst 𝕜 k X :=
    (InnerProductSpace.rpow_le_polarizationConst_euclidean_rclike k).trans
      (polarizationConst_euclidean_le_of_not_finiteDimensional_rclike hX k)
  have hreal : (k : ℝ) ^ ((k : ℝ) / 2) ≤ (polarizationConst 𝕜 k X).toReal := by
    rw [← ENNReal.ofReal_natCast k, ENNReal.ofReal_rpow_of_pos (Nat.cast_pos.mpr hk)] at hle
    have h1 := ENNReal.toReal_mono (polarizationConst_rclike_ne_top k) hle
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg k) _)] at h1
  calc √(k : ℝ) = ((k : ℝ) ^ ((k : ℝ) / 2)) ^ (1 / (k : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg k)]
        congr 1; field_simp [(Nat.cast_pos.mpr hk).ne']
    _ ≤ (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg k) _) hreal (by positivity)

/-- **Characterization of finite-dimensionality via boundedness of `c_k(X)^{1/k}`**. -/
theorem _root_.NormedSpace.finiteDimensional_iff_isBoundedUnder_polarizationConst_rpow
    {𝕜 : Type} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    FiniteDimensional 𝕜 X ↔ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ))) :=
  ⟨fun _ ↦ isBoundedUnder_polarizationConst_rpow_of_finiteDimensional, fun hbdd ↦ by
    by_contra hinf
    exact not_isBoundedUnder_of_tendsto_atTop
      (tendsto_polarizationConst_rpow_atTop_of_not_finiteDimensional_rclike hinf) hbdd⟩

/-- **Characterization of finite-dimensionality via non-divergence of `c_k(X)^{1/k}`**:
`c(X) < ∞` iff `X` is finite-dimensional. -/
theorem _root_.NormedSpace.finiteDimensional_iff_not_tendsto_polarizationConst_rpow_atTop
    {𝕜 : Type} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    FiniteDimensional 𝕜 X ↔
      ¬ Tendsto (fun k : ℕ ↦ (polarizationConst 𝕜 k X).toReal ^ (1 / (k : ℝ)))
          Filter.atTop Filter.atTop :=
  ⟨fun _ ht ↦ not_isBoundedUnder_of_tendsto_atTop ht
      isBoundedUnder_polarizationConst_rpow_of_finiteDimensional,
    fun hnot ↦ by_contra fun hinf ↦
      hnot (tendsto_polarizationConst_rpow_atTop_of_not_finiteDimensional_rclike hinf)⟩

end FeketeAndConvergence

/-! ### 5. Equality Rigidity in the Real Polarization Problem and Sharpness Witnesses -/

namespace InnerProductSpace

/-- Equality rigidity at dimension `n` for the real Hilbert polarization inequality:
unit vectors `u₁, ..., uₙ ∈ ℝⁿ` whose product of inner products with every unit vector `v` is at
most `n ^ (-n / 2)` must be orthonormal. -/
def RealPolarizationEqualityRigidityAt (n : ℕ) : Prop :=
  ∀ u : Fin n → EuclideanSpace ℝ (Fin n), (∀ i, ‖u i‖ = 1) →
    (∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∏ i, |⟪u i, v⟫| ≤ (n : ℝ) ^ (-(n : ℝ) / 2)) →
    Orthonormal ℝ u

/-- Unfolding lemma for `InnerProductSpace.RealPolarizationEqualityRigidityAt`. -/
theorem realPolarizationEqualityRigidityAt_def (n : ℕ) :
    RealPolarizationEqualityRigidityAt n ↔
      ∀ u : Fin n → EuclideanSpace ℝ (Fin n), (∀ i, ‖u i‖ = 1) →
        (∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
          ∏ i, |⟪u i, v⟫| ≤ (n : ℝ) ^ (-(n : ℝ) / 2)) →
        Orthonormal ℝ u := Iff.rfl

/-- Trivial `n = 0` case of `RealPolarizationEqualityRigidityAt`. -/
theorem realPolarizationEqualityRigidityAt_zero : RealPolarizationEqualityRigidityAt 0 :=
  fun _ hu _ ↦ ⟨hu, fun i ↦ Fin.elim0 i⟩

/-- Unconditional `n = 1` case of `RealPolarizationEqualityRigidityAt`. -/
theorem realPolarizationEqualityRigidityAt_one : RealPolarizationEqualityRigidityAt 1 :=
  fun _ hu _ ↦ ⟨hu, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩

/-- Unconditional `n = 2` equality rigidity in the real Hilbert polarization inequality: testing
the normalized sum/difference `‖u 0 + sgn • u 1‖⁻¹ • (u 0 + sgn • u 1)` yields
`(1 + |⟪u 0, u 1⟫|) / 2 ≤ 1 / 2`, forcing `⟪u 0, u 1⟫ = 0`. -/
theorem realPolarizationEqualityRigidityAt_two : RealPolarizationEqualityRigidityAt 2 :=
  fun u hu hle ↦ by
  refine ⟨hu, fun i j hij ↦ ?_⟩
  have h01 : ⟪u 0, u 1⟫ = 0 := by
    let c : ℝ := ⟪u 0, u 1⟫
    let sgn : ℝ := if 0 ≤ c then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_mul : sgn * c = |c| := by
      dsimp [sgn]; split_ifs with hc
      · rw [one_mul, abs_of_nonneg hc]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hc)]
    let w : EuclideanSpace ℝ (Fin 2) := u 0 + sgn • u 1
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 + |c|) := by
      dsimp [w]
      rw [norm_add_sq_real, hu 0, norm_smul, hu 1, mul_one, Real.norm_eq_abs, one_pow,
        sq_abs, hsgn_sq, inner_smul_right, show ⟪u 0, u 1⟫ = c from rfl, hsgn_mul]
      ring
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hw_sq; linarith [abs_nonneg c]
    let v : EuclideanSpace ℝ (Fin 2) := ‖w‖⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have h0w : ⟪u 0, w⟫ = 1 + |c| := by
      dsimp [w]; rw [inner_add_right, real_inner_self_eq_norm_sq, hu 0, one_pow,
        inner_smul_right, show ⟪u 0, u 1⟫ = c from rfl, hsgn_mul]
    have h1w : ⟪u 1, w⟫ = sgn * (1 + |c|) := by
      dsimp [w]; rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu 1, one_pow,
        mul_one, show ⟪u 1, u 0⟫ = c from (real_inner_comm (u 1) (u 0)).symm]
      calc c + sgn = sgn + sgn ^ 2 * c := by rw [hsgn_sq, one_mul]; ring
        _ = sgn * (1 + sgn * c) := by ring
        _ = sgn * (1 + |c|) := by rw [hsgn_mul]
    have hprod_v : ∏ k : Fin 2, |⟪u k, v⟫| = (1 + |c|) / 2 := by
      rw [Fin.prod_univ_two]
      simp only [v, inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hw_pos), h0w, h1w]
      have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have h1c_nn : 0 ≤ 1 + |c| := by positivity
      rw [hsgn_abs, one_mul, abs_of_nonneg h1c_nn]
      calc ‖w‖⁻¹ * (1 + |c|) * (‖w‖⁻¹ * (1 + |c|))
          = (1 + |c|) ^ 2 / ‖w‖ ^ 2 := by ring
        _ = (1 + |c|) ^ 2 / (2 * (1 + |c|)) := by rw [hw_sq]
        _ = (1 + |c|) / 2 := by
            have h1c_pos : 0 < 1 + |c| := by linarith [abs_nonneg c]
            field_simp [h1c_pos.ne']
    have hv_le := hle v hv_norm
    rw [hprod_v] at hv_le
    norm_num at hv_le
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg c))
  fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]

/-- **Sharpness witness for `RealPolarizationEqualityRigidityAt 2`**: weakening the bound
`2 ^ (-2 / 2) = 1 / 2` to `3 / 4` admits non-orthonormal unit vectors `(1, 0)` and `(1/2, √3/2)`. -/
theorem exists_not_orthonormal_prod_abs_inner_le_three_fourths :
    ∃ u : Fin 2 → EuclideanSpace ℝ (Fin 2), (∀ i, ‖u i‖ = 1) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 → ∏ i, |⟪u i, v⟫| ≤ 3 / 4) ∧
      ¬ Orthonormal ℝ u := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, √3 / 2]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![u₀, u₁]
  refine ⟨u, fun i ↦ ?_, fun v hv ↦ ?_, fun horth ↦ ?_⟩
  · fin_cases i
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [u, u₀]
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hu1 : (u ⟨1, by decide⟩).ofLp 0 = 1 / 2 ∧ (u ⟨1, by decide⟩).ofLp 1 = √3 / 2 :=
        ⟨rfl, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hu1.1, hu1.2, div_pow, div_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
  · have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hv
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hi0 : ⟪u 0, v⟫ = v 0 := by
      simp [u, u₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hi1 : ⟪u 1, v⟫ = (1 / 2) * v 0 + (√3 / 2) * v 1 := by
      simp [u, u₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    rw [Fin.prod_univ_two, hi0, hi1, ← abs_mul, abs_le]
    have hsq1 : 0 ≤ (v 0 - √3 * v 1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (√3 * v 0 + v 1) ^ 2 := sq_nonneg _
    have hsqrt3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    constructor <;> nlinarith
  · have h01 := horth.2 (by decide : (0 : Fin 2) ≠ 1)
    have hcalc : ⟪u 0, u 1⟫ = 1 / 2 := by
      simp [u, u₀, u₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    linarith

end InnerProductSpace

namespace NormedSpace

open PaperLib.NormedSpace

/-- Concrete `[Nontrivial]` witness: on `ℝ`, `c_n(ℝ) = 1` for all `n` and
`asymptoticPolarizationConst ℝ ℝ = 1`. -/
theorem asymptoticPolarizationConst_real :
    asymptoticPolarizationConst ℝ ℝ = 1 := by
  have hpol : ∀ n : ℕ, polarizationConst ℝ n ℝ = 1 := fun n ↦ by
    refine le_antisymm ?_ (one_le_polarizationConst n)
    refine polarizationConst_le_of_forall_unit zero_lt_one fun φ hφ ↦ ?_
    have h1 : ∀ i : Fin n, ‖φ i (1 : ℝ)‖ = 1 := fun i ↦ by
      have hle : ‖φ i (1 : ℝ)‖ ≤ 1 := by simpa [hφ i] using (φ i).le_opNorm (1 : ℝ)
      have hge : ‖φ i‖ ≤ ‖φ i (1 : ℝ)‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
          rw [show φ i x = x * φ i 1 by simpa [smul_eq_mul] using (φ i).map_smul x (1 : ℝ),
            norm_mul, mul_comm]
      exact le_antisymm hle (by rwa [hφ i] at hge)
    have hsup : (1 : ℝ≥0∞) ≤ ⨆ x ∈ closedBall (0 : ℝ) 1, ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖) :=
      (by simp [h1] : (1 : ℝ≥0∞) = ENNReal.ofReal (∏ i : Fin n, ‖φ i (1 : ℝ)‖)).trans_le
        (le_iSup₂ (f := fun x _ ↦ ENNReal.ofReal (∏ i : Fin n, ‖φ i x‖)) (1 : ℝ) (by simp))
    simpa using hsup
  have ht : Tendsto (fun k : ℕ ↦ (polarizationConst ℝ k ℝ) ^ (1 / (k : ℝ)))
      Filter.atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop 0).mono fun k _ ↦ ?_)
    simp [hpol k]
  rw [asymptoticPolarizationConst_def, ht.limsup_eq]

end NormedSpace
