module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

import PaperLib.Analysis.OperatorTheory.WoldDecomposition.Basic
import PaperLib.Analysis.OperatorDilation.MonotoneLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite-Rank Perturbations of `C_{0.}` Contractions (Benhida–Timotin)

A bounded contraction `T : H →L[ℂ] H` (`‖T‖ ≤ 1`) on a complex Hilbert space `H` is of class
`C_{0.}` if `(T ^ n) x → 0` as `n → ∞` for every `x : H`. This module proves the finite-rank
perturbation stability theorem of Benhida and Timotin (2000): for every finite-dimensional
subspace `K : Submodule ℂ H`, letting `Q := Kᗮ.starProjection = 1 - K.starProjection`, both
`Q ∘L T` and `T ∘L Q` remain `C_{0.}` contractions.

## Main declarations

* `PaperLib.ContinuousLinearMap.tendsto_pow_zero_comp_of_rankOne_perp`: rank-one case
  (`K = span ℂ {e}` for a unit vector `e`).
* `PaperLib.ContinuousLinearMap.tendsto_pow_zero_orthogonalComplement_comp`:
  `((Kᗮ.starProjection ∘L T) ^ n) x → 0`.
* `PaperLib.ContinuousLinearMap.tendsto_pow_zero_comp_orthogonalComplement`:
  `((T ∘L Kᗮ.starProjection) ^ n) x → 0`.
* `PaperLib.ContinuousLinearMap.tendsto_pow_zero_one_sub_starProjection_comp`:
  `(((1 - K.starProjection) ∘L T) ^ n) x → 0`.
* `PaperLib.ContinuousLinearMap.tendsto_pow_zero_comp_one_sub_starProjection`:
  `((T ∘L (1 - K.starProjection)) ^ n) x → 0`.

## Examples

Section 3 records anonymous `example` declarations illustrating the hypotheses and scope of the
theorem: a nontrivial positive example for the backward shift on `lp (fun _ : ℕ ↦ ℂ) 2`,
sharpness of the contraction bound `‖T‖ ≤ 1` and of the `C_{0.}` hypothesis on
`EuclideanSpace ℂ (Fin 2)`, and sharpness of the finite-dimensionality assumption on `K` on
`lp (fun _ : ℕ ↦ ℂ) 2`.

## References

* Chafiq Benhida and Dan Timotin, *Finite rank perturbations of contractions*,
  Integral Equations and Operator Theory (2000).
* Béla Sz.-Nagy, Ciprian Foiaş, Hari Bercovici, and László Kérchy,
  *Harmonic Analysis of Operators on Hilbert Space*, 2nd ed., Springer, 2010,
  DOI `10.1007/978-1-4419-6094-8`.
* Tomas Ya. Azizov, Jussi Behrndt, Peter Jonas, and Carsten Trunk,
  *Compact and Finite Rank Perturbations of Closed Linear Operators and Relations in Hilbert
  Spaces*, Integral Equations and Operator Theory 63 (2009), no. 2, 151–163,
  DOI `10.1007/s00020-008-1650-1`.
* László Kérchy, *Shift-type invariant subspaces of contractions*,
  Journal of Functional Analysis 246 (2007), no. 2, 281–301,
  DOI `10.1016/j.jfa.2007.01.011`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Section 1: Parseval Identity on `UnitAddCircle` and Asymptotic Vigier Reduction -/

section Helpers

private lemma norm_pow_apply_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S : H →L[ℂ] H} (hS : ‖S‖ ≤ 1) (n : ℕ) (y : H) : ‖(S ^ n) y‖ ≤ ‖y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_def, comp_apply]
    exact ((S.le_of_opNorm_le hS _).trans_eq (one_mul _)).trans ih

private lemma summable_z_pow_smul_pow {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {S : H →L[ℂ] H} (hS : ‖S‖ ≤ 1) {e : H} (he : ‖e‖ = 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ z ^ n • (S ^ n) e := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n ↦ ?_
  rw [norm_smul, norm_pow]
  calc ‖z‖ ^ n * ‖(S ^ n) e‖ ≤ ‖z‖ ^ n * ‖e‖ :=
        mul_le_mul_of_nonneg_left (norm_pow_apply_le hS n e) (pow_nonneg (norm_nonneg z) n)
    _ = ‖z‖ ^ n := by rw [he, mul_one]

private theorem inner_conj_fourier_mul_fourier (m n : ℤ) :
    ∫ t : UnitAddCircle,
        starRingEnd ℂ (fourier (T := 1) m t) * fourier (T := 1) n t
          ∂AddCircle.haarAddCircle =
      if m = n then 1 else 0 := by
  have h1 := ContinuousMap.inner_toLp (AddCircle.haarAddCircle (T := 1)) (fourier m) (fourier n)
  have h2 : ⟪ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ (fourier m),
      ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ (fourier n)⟫_ℂ =
      if m = n then 1 else 0 :=
    orthonormal_iff_ite.mp (orthonormal_fourier (T := 1)) m n
  rw [h1] at h2
  simpa only [mul_comm] using h2

private lemma continuous_tsum_pow_toCircle
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {x : ℕ → H} {M : ℝ} (hM : ∀ n : ℕ, ‖x n‖ ≤ M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun t : UnitAddCircle ↦
      ∑' n : ℕ, ((r : ℂ) ^ n * (AddCircle.toCircle t : ℂ) ^ n) • x n := by
  have hsum_u : Summable fun n : ℕ ↦ r ^ n * M :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right M
  refine continuous_tsum (fun n ↦ ?_) hsum_u (fun n t ↦ ?_)
  · have heq : (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ) ^ n) =
        fun t ↦ fourier (T := 1) (n : ℤ) t := funext fun t ↦ by
      rw [fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
    exact (continuous_const.mul (heq ▸ map_continuous (fourier (T := 1) (n : ℤ)))).smul
      continuous_const
  · rw [norm_smul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
      Circle.norm_coe, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left (hM n) (pow_nonneg hr0 n)

private theorem integral_haarAddCircle_tsum_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : ℕ → H} {M : ℝ} (hM : ∀ n : ℕ, ‖x n‖ ≤ M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ t : UnitAddCircle,
        ‖∑' n : ℕ, ((r : ℂ) ^ n * (AddCircle.toCircle t : ℂ) ^ n) • x n‖ ^ 2
          ∂AddCircle.haarAddCircle =
      ∑' n : ℕ, r ^ (2 * n) * ‖x n‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg (x 0)).trans (hM 0)
  have hsum_u : Summable fun n : ℕ ↦ r ^ n * M :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right M
  have hf_eq : ∀ (n : ℕ) (t : UnitAddCircle),
      (AddCircle.toCircle t : ℂ) ^ n = fourier (T := 1) (n : ℤ) t := fun n t ↦ by
    rw [fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
  let g : ℕ → UnitAddCircle → H := fun n t ↦
    ((r : ℂ) ^ n * fourier (T := 1) (n : ℤ) t) • x n
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦
    (continuous_const.mul (map_continuous (fourier (T := 1) (n : ℤ)))).smul continuous_const
  have hg_bound : ∀ (n : ℕ) (t : UnitAddCircle), ‖g n t‖ ≤ r ^ n * M := fun n t ↦ by
    have hfn : ‖fourier (T := 1) (n : ℤ) t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
    rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, hfn, mul_one]
    exact mul_le_mul_of_nonneg_left (hM n) (pow_nonneg hr0 n)
  have hg_summable : ∀ t : UnitAddCircle, Summable (fun n : ℕ ↦ g n t) := fun t ↦
    Summable.of_norm_bounded hsum_u fun n ↦ hg_bound n t
  let F : UnitAddCircle → H := fun t ↦ ∑' n : ℕ, g n t
  simp_rw [show ∀ t : UnitAddCircle,
      ∑' n : ℕ, ((r : ℂ) ^ n * (AddCircle.toCircle t : ℂ) ^ n) • x n = F t from fun t ↦
    tsum_congr fun n ↦ by rw [hf_eq n t]]
  let S : ℕ → UnitAddCircle → H := fun N t ↦ ∑ n ∈ Finset.range N, g n t
  have hS_cont : ∀ N : ℕ, Continuous (S N) := fun N ↦
    continuous_finsetSum _ fun n _ ↦ hg_cont n
  let C : ℝ := ∑' n : ℕ, r ^ n * M
  have hS_bound : ∀ (N : ℕ) (t : UnitAddCircle), ‖S N t‖ ^ 2 ≤ C ^ 2 := fun N t ↦ by
    have hnorm : ‖S N t‖ ≤ C := (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun n _ ↦ hg_bound n t).trans <|
        hsum_u.sum_le_tsum (Finset.range N) fun n _ ↦ mul_nonneg (pow_nonneg hr0 n) hM0
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hS_int : ∀ N : ℕ,
      ∫ t : UnitAddCircle, ‖S N t‖ ^ 2 ∂AddCircle.haarAddCircle =
        ∑ m ∈ Finset.range N, r ^ (2 * m) * ‖x m‖ ^ 2 := fun N ↦ by
    have hint_inner :
        Integrable (fun t : UnitAddCircle ↦ ⟪S N t, S N t⟫_ℂ) AddCircle.haarAddCircle :=
      ((hS_cont N).inner (hS_cont N)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsq_re : (fun t : UnitAddCircle ↦ ‖S N t‖ ^ 2) =
        fun t ↦ RCLike.reCLM ⟪S N t, S N t⟫_ℂ := funext fun t ↦
      norm_sq_eq_re_inner (𝕜 := ℂ) (S N t)
    rw [hsq_re, RCLike.reCLM.integral_comp_comm hint_inner]
    let term : ℕ → ℕ → UnitAddCircle → ℂ := fun m n t ↦
      ((r : ℂ) ^ m * (r : ℂ) ^ n * ⟪x m, x n⟫_ℂ) *
        (starRingEnd ℂ (fourier (T := 1) (m : ℤ) t) * fourier (T := 1) (n : ℤ) t)
    have hexpand : ∀ t : UnitAddCircle,
        ⟪S N t, S N t⟫_ℂ = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, term m n t := fun t ↦ by
      dsimp only [S]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [g, term, inner_smul_left, inner_smul_right, map_mul, map_pow, Complex.conj_ofReal]
      ring
    have hterm_cont : ∀ m n : ℕ, Continuous (term m n) := fun m n ↦
      continuous_const.mul (((map_continuous (fourier (T := 1) (m : ℤ))).star).mul
        (map_continuous (fourier (T := 1) (n : ℤ))))
    have hterm_int : ∀ m n : ℕ, Integrable (term m n) AddCircle.haarAddCircle := fun m n ↦
      (hterm_cont m n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have houter_int : ∀ m : ℕ,
        Integrable (fun t : UnitAddCircle ↦ ∑ n ∈ Finset.range N, term m n t)
          AddCircle.haarAddCircle := fun m ↦
      (continuous_finsetSum _ fun n _ ↦ hterm_cont m n).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun m _ ↦ houter_int m]
    have hinner_sum :
        (∑ m ∈ Finset.range N, ∫ t : UnitAddCircle, ∑ n ∈ Finset.range N, term m n t
            ∂AddCircle.haarAddCircle) =
          ∑ m ∈ Finset.range N, (r : ℂ) ^ (2 * m) * ⟪x m, x m⟫_ℂ := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [integral_finsetSum _ fun n _ ↦ hterm_int m n]
      have hterm : ∀ n ∈ Finset.range N,
          ∫ t : UnitAddCircle, term m n t ∂AddCircle.haarAddCircle =
            if n = m then (r : ℂ) ^ (2 * m) * ⟪x m, x m⟫_ℂ else 0 := fun n _ ↦ by
        dsimp only [term]
        rw [integral_const_mul, inner_conj_fourier_mul_fourier (m : ℤ) (n : ℤ)]
        by_cases hmn : n = m
        · subst hmn; simp [← pow_add, two_mul]
        · simp [hmn, show (m : ℤ) ≠ (n : ℤ) by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [hm, ↓reduceIte]
    rw [hinner_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsq : (⟪x m, x m⟫_ℂ).re = ‖x m‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (x m)).symm
    rw [RCLike.reCLM_apply, ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsq, two_mul, pow_add]
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hsum_rhs : Summable fun n : ℕ ↦ r ^ (2 * n) * ‖x n‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_right (M ^ 2))
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM n) 2)
      (pow_nonneg (sq_nonneg r) n)
  have hlim_lhs :
      Tendsto (fun N : ℕ ↦ ∫ t : UnitAddCircle, ‖S N t‖ ^ 2 ∂AddCircle.haarAddCircle)
        atTop (𝓝 (∫ t : UnitAddCircle, ‖F t‖ ^ 2 ∂AddCircle.haarAddCircle)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C ^ 2)
      (fun N ↦ ((hS_cont N).norm.pow 2).aestronglyMeasurable) (integrable_const (C ^ 2))
      (fun N ↦ ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hS_bound N t)
      (ae_of_all _ fun t ↦ (hg_summable t).hasSum.tendsto_sum_nat.norm.pow 2)
  exact tendsto_nhds_unique (hlim_lhs.congr fun N ↦ hS_int N) hsum_rhs.hasSum.tendsto_sum_nat

private theorem exists_posSqrt_sotLimit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : H →L[ℂ] H} (hR : ‖R‖ ≤ 1) :
    ∃ D : H →L[ℂ] H, 0 ≤ D ∧
      (∀ x : H, Tendsto (fun n : ℕ ↦ ‖(R ^ n) x‖ ^ 2) atTop (𝓝 (‖D x‖ ^ 2))) ∧
      (∀ (n : ℕ) (x : H), ‖D x‖ ^ 2 ≤ ‖(R ^ n) x‖ ^ 2) ∧
      (∀ (n : ℕ) (x : H), ‖D ((R ^ n) x)‖ = ‖D x‖) := by
  let Aseq : ℕ → H →L[ℂ] H := fun n ↦ (R† ^ n) ∘L (R ^ n)
  have hAseq_eq : ∀ n : ℕ, Aseq n = (R ^ n)† ∘L (R ^ n) := fun n ↦ by
    dsimp only [Aseq]
    rw [← star_eq_adjoint, ← star_eq_adjoint, ← star_pow]
  have hAseq_quad : ∀ (n : ℕ) (x : H), RCLike.re ⟪Aseq n x, x⟫_ℂ = ‖(R ^ n) x‖ ^ 2 := fun n x ↦ by
    rw [hAseq_eq n, comp_apply, adjoint_inner_left, norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hpos : ∀ n : ℕ, 0 ≤ Aseq n := fun n ↦ by
    rw [hAseq_eq n, nonneg_iff_isPositive (𝕜 := ℂ)]
    exact isPositive_adjoint_comp_self (R ^ n)
  have hanti : Antitone Aseq := antitone_nat_of_succ_le fun n ↦ by
    rw [_root_.ContinuousLinearMap.le_def, isPositive_def']
    refine ⟨((nonneg_iff_isPositive (𝕜 := ℂ)).mp (hpos n)).isSelfAdjoint.sub
      ((nonneg_iff_isPositive (𝕜 := ℂ)).mp (hpos (n + 1))).isSelfAdjoint, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, hAseq_quad, hAseq_quad,
      sub_nonneg]
    have hstep : ‖(R ^ (n + 1)) x‖ ≤ ‖(R ^ n) x‖ := by
      rw [pow_succ', mul_def, comp_apply]
      exact (R.le_of_opNorm_le hR _).trans_eq (one_mul _)
    exact pow_le_pow_left₀ (norm_nonneg _) hstep 2
  have h0sa : IsSelfAdjoint (0 : H →L[ℂ] H) := IsSelfAdjoint.zero _
  obtain ⟨A, -, hAlim, hAle, h0le⟩ := exists_sotLimit_of_antitone_bddBelow h0sa hanti hpos
  let D : H →L[ℂ] H := A.posSqrt
  have hD_quad : ∀ x : H, ‖D x‖ ^ 2 = RCLike.re ⟪A x, x⟫_ℂ := fun x ↦ norm_posSqrt_apply_sq h0le x
  have hD_tend : ∀ x : H, Tendsto (fun n : ℕ ↦ ‖(R ^ n) x‖ ^ 2) atTop (𝓝 (‖D x‖ ^ 2)) :=
    fun x ↦ by
      have hre : Tendsto (fun n : ℕ ↦ RCLike.re ⟪Aseq n x, x⟫_ℂ) atTop
          (𝓝 (RCLike.re ⟪A x, x⟫_ℂ)) :=
        (RCLike.continuous_re.tendsto _).comp ((hAlim x).inner (tendsto_const_nhds (x := x)))
      simpa only [hAseq_quad, hD_quad] using hre
  have hD_le : ∀ (n : ℕ) (x : H), ‖D x‖ ^ 2 ≤ ‖(R ^ n) x‖ ^ 2 := fun n x ↦ by
    have hdiff := (_root_.ContinuousLinearMap.le_def.mp (hAle n)).re_inner_nonneg_left x
    rw [sub_apply, inner_sub_left, map_sub, hAseq_quad, ← hD_quad, sub_nonneg] at hdiff
    exact hdiff
  have hDR : ∀ x : H, ‖D (R x)‖ = ‖D x‖ := fun x ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ ‖(R ^ (n + 1)) x‖ ^ 2) atTop (𝓝 (‖D x‖ ^ 2)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (hD_tend x)
    have h2 : Tendsto (fun n : ℕ ↦ ‖(R ^ (n + 1)) x‖ ^ 2) atTop (𝓝 (‖D (R x)‖ ^ 2)) :=
      (hD_tend (R x)).congr fun n ↦ by
        rw [show (R ^ n) (R x) = (R ^ (n + 1)) x by rw [← comp_apply, ← mul_def, ← pow_succ]]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (tendsto_nhds_unique h2 h1)
  have hDR_pow : ∀ (n : ℕ) (x : H), ‖D ((R ^ n) x)‖ = ‖D x‖ := fun n x ↦ by
    induction n generalizing x with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_def, comp_apply, hDR, ih]
  exact ⟨D, posSqrt_nonneg A, hD_tend, hD_le, hDR_pow⟩

private theorem norm_pow_eval_series_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_norm : ‖T‖ ≤ 1) {e : H} (he : ‖e‖ = 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    let R := (Submodule.span ℂ {e})ᗮ.starProjection ∘L T
    ‖∑' n : ℕ, z ^ n • (R ^ n) e‖ ≤ 2 * ‖∑' n : ℕ, z ^ n • (T ^ n) e‖ := by
  intro R
  have hR_norm : ‖R‖ ≤ 1 := (opNorm_comp_le _ _).trans <| by
    calc ‖(Submodule.span ℂ {e})ᗮ.starProjection‖ * ‖T‖
        ≤ 1 * 1 := mul_le_mul (Submodule.starProjection_norm_le _) hT_norm
          (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hu_summable := summable_z_pow_smul_pow hT_norm he hz
  have hw_summable := summable_z_pow_smul_pow hR_norm he hz
  let u : H := ∑' n : ℕ, z ^ n • (T ^ n) e
  let w : H := ∑' n : ℕ, z ^ n • (R ^ n) e
  let c : ℂ := ⟪e, T w⟫_ℂ
  have hT_split : ∀ y : H, T y = ⟪e, T y⟫_ℂ • e + R y := fun y ↦ by
    have hQ : (Submodule.span ℂ {e})ᗮ.starProjection (T y) = T y - ⟪e, T y⟫_ℂ • e := by
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℂ he]
    dsimp only [R]; rw [comp_apply, hQ]; abel
  have hR_orth : ∀ y : H, ⟪e, R y⟫_ℂ = 0 := fun y ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Submodule.starProjection_apply_mem _ _)
  have hu_eq : u - z • T u = e := by
    have hsplit : u = z ^ 0 • (T ^ 0) e + ∑' n : ℕ, z ^ (n + 1) • (T ^ (n + 1)) e :=
      hu_summable.tsum_eq_zero_add
    have hTu : z • T u = ∑' n : ℕ, z ^ (n + 1) • (T ^ (n + 1)) e := by
      dsimp only [u]
      rw [T.map_tsum hu_summable, ← (hu_summable.mapL T).tsum_const_smul z]
      refine tsum_congr fun n ↦ ?_
      rw [map_smul, smul_smul, mul_comm z (z ^ n),
        show z ^ n * z = z ^ (n + 1) by rw [← pow_succ],
        show T ((T ^ n) e) = (T ^ (n + 1)) e by rw [← comp_apply, ← mul_def, ← pow_succ']]
    nth_rw 1 [hsplit]; rw [hTu]; simp
  have hRw_eq : z • R w = w - e := by
    have hsplit : w = z ^ 0 • (R ^ 0) e + ∑' n : ℕ, z ^ (n + 1) • (R ^ (n + 1)) e :=
      hw_summable.tsum_eq_zero_add
    have hRw : z • R w = ∑' n : ℕ, z ^ (n + 1) • (R ^ (n + 1)) e := by
      dsimp only [w]
      rw [R.map_tsum hw_summable, ← (hw_summable.mapL R).tsum_const_smul z]
      refine tsum_congr fun n ↦ ?_
      rw [map_smul, smul_smul, mul_comm z (z ^ n),
        show z ^ n * z = z ^ (n + 1) by rw [← pow_succ],
        show R ((R ^ n) e) = (R ^ (n + 1)) e by rw [← comp_apply, ← mul_def, ← pow_succ']]
    nth_rw 2 [hsplit]; rw [hRw]; simp
  have hw_u : w = (1 - z * c) • u := by
    let v : H := (1 - z * c) • u - w
    have hv_eq : v - z • T v = 0 := by
      have h1 : (1 - z * c) • (u - z • T u) = (1 - z * c) • e := by rw [hu_eq]
      have h2 : w - z • T w = (1 - z * c) • e := by
        calc w - z • T w = w - z • (c • e + R w) := by rw [hT_split w]
          _ = w - (z * c) • e - z • R w := by rw [smul_add, smul_smul]; abel
          _ = w - (z * c) • e - (w - e) := by rw [hRw_eq]
          _ = (1 - z * c) • e := by rw [sub_smul, one_smul]; abel
      calc v - z • T v
          = ((1 - z * c) • u - z • T ((1 - z * c) • u)) - (w - z • T w) := by
            dsimp only [v]; rw [map_sub, smul_sub]; abel
        _ = (1 - z * c) • (u - z • T u) - (w - z • T w) := by
            rw [map_smul, smul_comm z (1 - z * c), smul_sub]
        _ = 0 := by rw [h1, h2, sub_self]
    have hv0 : v = 0 := by
      have hle : ‖v‖ ≤ ‖z‖ * ‖v‖ := by
        have hveq : v = z • T v := sub_eq_zero.mp hv_eq
        calc ‖v‖ = ‖z • T v‖ := by nth_rw 1 [hveq]
          _ = ‖z‖ * ‖T v‖ := norm_smul z (T v)
          _ ≤ ‖z‖ * ‖v‖ := mul_le_mul_of_nonneg_left
            ((T.le_of_opNorm_le hT_norm v).trans_eq (one_mul _)) (norm_nonneg z)
      by_contra hne
      have hlt : ‖z‖ * ‖v‖ < 1 * ‖v‖ := mul_lt_mul_of_pos_right hz (norm_pos_iff.mpr hne)
      linarith
    exact (sub_eq_zero.mp hv0).symm
  have hw_sq : ‖w‖ ^ 2 = 1 + ‖w - e‖ ^ 2 := by
    have horth : ⟪e, w - e⟫_ℂ = 0 := by rw [← hRw_eq, inner_smul_right, hR_orth w, mul_zero]
    have heq : w = e + (w - e) := (add_sub_cancel e w).symm
    nth_rw 1 [heq]; simp only [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e (w - e) horth, he, one_mul]
  have hTw_sq : ‖T w‖ ^ 2 = ‖c‖ ^ 2 + ‖R w‖ ^ 2 := by
    have horth : ⟪c • e, R w⟫_ℂ = 0 := by rw [inner_smul_left, hR_orth w, mul_zero]
    rw [hT_split w]; simp only [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • e) (R w) horth,
      norm_smul, he, mul_one]
  have hT_ineq : ‖c‖ ^ 2 + ‖R w‖ ^ 2 ≤ 1 + ‖w - e‖ ^ 2 := by
    rw [← hTw_sq, ← hw_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((T.le_of_opNorm_le hT_norm w).trans_eq (one_mul _)) 2
  have hzc_sq : ‖z * c‖ ^ 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hT_ineq (sq_nonneg ‖z‖)
    have hRw_norm : ‖z‖ ^ 2 * ‖R w‖ ^ 2 = ‖w - e‖ ^ 2 := by rw [← mul_pow, ← norm_smul, hRw_eq]
    have hzc_norm : ‖z‖ ^ 2 * ‖c‖ ^ 2 = ‖z * c‖ ^ 2 := by rw [← mul_pow, ← norm_mul]
    have : ‖z * c‖ ^ 2 + (1 - ‖z‖ ^ 2) * ‖w - e‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
    have : 0 ≤ (1 - ‖z‖ ^ 2) * ‖w - e‖ ^ 2 :=
      mul_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)
    nlinarith [norm_nonneg z]
  have hzc_le : ‖z * c‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hzc_sq
  have h1zc : ‖1 - z * c‖ ≤ 2 := (norm_sub_le 1 (z * c)).trans (by rw [norm_one]; linarith)
  calc ‖w‖ = ‖(1 - z * c) • u‖ := by rw [hw_u]
    _ = ‖1 - z * c‖ * ‖u‖ := norm_smul _ _
    _ ≤ 2 * ‖u‖ := mul_le_mul_of_nonneg_right h1zc (norm_nonneg _)

end Helpers

/-! ### Section 2: Rank-One and Finite-Rank Benhida–Timotin Theorems -/

section MainTheorems

/-- **Rank-one perturbation of a `C_{0.}` contraction** (Benhida–Timotin). Let `H` be a complex
Hilbert space, `T : H →L[ℂ] H` a contraction (`‖T‖ ≤ 1`) such that `(T ^ n) x → 0` for every
`x : H`, and `e : H` a unit vector (`‖e‖ = 1`). Letting
`Q := (Submodule.span ℂ {e})ᗮ.starProjection` and `R := Q ∘L T`, we have `(R ^ n) x → 0` as
`n → ∞` for every `x : H`. -/
theorem tendsto_pow_zero_comp_of_rankOne_perp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_norm : ‖T‖ ≤ 1)
    (hT_c0 : ∀ x : H, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0))
    {e : H} (he : ‖e‖ = 1) (x : H) :
    Tendsto (fun n : ℕ ↦ (((Submodule.span ℂ {e})ᗮ.starProjection ∘L T) ^ n) x) atTop (𝓝 0) := by
  let Q : H →L[ℂ] H := (Submodule.span ℂ {e})ᗮ.starProjection
  let R : H →L[ℂ] H := Q ∘L T
  have hR_norm : ‖R‖ ≤ 1 := (opNorm_comp_le Q T).trans <| by
    calc ‖Q‖ * ‖T‖ ≤ 1 * 1 :=
          mul_le_mul (Submodule.starProjection_norm_le _) hT_norm (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  obtain ⟨D, -, hD_tend, hD_le, hDR_pow⟩ := exists_posSqrt_sotLimit hR_norm
  have hpow_le : ∀ (S : H →L[ℂ] H), ‖S‖ ≤ 1 → ∀ n : ℕ, ‖(S ^ n) e‖ ≤ 1 := fun S hS n ↦ by
    simpa only [he] using norm_pow_apply_le hS n e
  have hDe_sq : ‖D e‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    have hTe_sq : Tendsto (fun n : ℕ ↦ ‖(T ^ n) e‖ ^ 2) atTop (𝓝 0) := by
      simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (hT_c0 e).norm.pow 2
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hTe_sq (ε / 8) (by positivity)
    let δ : ℝ := min (1 / 2) (ε / (16 * ((N : ℝ) + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    let r : ℝ := 1 - δ
    have hr0 : 0 ≤ r := by linarith
    have hr1 : r < 1 := by linarith
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hpt_le : ∀ t : UnitAddCircle,
        ‖∑' n : ℕ, ((r : ℂ) ^ n * (AddCircle.toCircle t : ℂ) ^ n) • (R ^ n) e‖ ^ 2 ≤
          4 * ‖∑' n : ℕ, ((r : ℂ) ^ n * (AddCircle.toCircle t : ℂ) ^ n) • (T ^ n) e‖ ^ 2 :=
      fun t ↦ by
        let z : ℂ := (r : ℂ) * (AddCircle.toCircle t : ℂ)
        have hz : ‖z‖ < 1 := by
          dsimp only [z]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, mul_one]
          exact hr1
        simp_rw [← mul_pow (r : ℂ) (AddCircle.toCircle t : ℂ)]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_pow_eval_series_le hT_norm he hz) 2
        nlinarith
    have hint_fn : ∀ (S : H →L[ℂ] H), ‖S‖ ≤ 1 →
        Integrable (fun t : UnitAddCircle ↦
          ‖∑' n : ℕ, ((r : ℂ) ^ n * (AddCircle.toCircle t : ℂ) ^ n) • (S ^ n) e‖ ^ 2)
          AddCircle.haarAddCircle := fun S hS ↦
      ((continuous_tsum_pow_toCircle (hpow_le S hS) hr0 hr1).norm.pow 2)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have htsum_ineq :
        ∑' n : ℕ, r ^ (2 * n) * ‖(R ^ n) e‖ ^ 2 ≤
          4 * ∑' n : ℕ, r ^ (2 * n) * ‖(T ^ n) e‖ ^ 2 := by
      rw [← integral_haarAddCircle_tsum_norm_sq (hpow_le R hR_norm) hr0 hr1,
        ← integral_haarAddCircle_tsum_norm_sq (hpow_le T hT_norm) hr0 hr1, ← integral_const_mul]
      exact integral_mono (hint_fn R hR_norm) ((hint_fn T hT_norm).const_mul 4) hpt_le
    have hsum_bd : ∀ (S : H →L[ℂ] H), ‖S‖ ≤ 1 →
        Summable fun n : ℕ ↦ r ^ (2 * n) * ‖(S ^ n) e‖ ^ 2 := fun S hS ↦ by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (sq_nonneg r) hr2)
      rw [pow_mul]
      have h1 : ‖(S ^ n) e‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hpow_le S hS n) 2
      exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg r) n) h1
    have hsum_R := hsum_bd R hR_norm
    have hsum_T := hsum_bd T hT_norm
    have hsum_De : Summable fun n : ℕ ↦ r ^ (2 * n) * ‖D e‖ ^ 2 :=
      ((summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_right (‖D e‖ ^ 2)).congr
        fun n ↦ by rw [pow_mul]
    have hDe_lower : (1 - r ^ 2)⁻¹ * ‖D e‖ ^ 2 ≤ ∑' n : ℕ, r ^ (2 * n) * ‖(R ^ n) e‖ ^ 2 := by
      calc (1 - r ^ 2)⁻¹ * ‖D e‖ ^ 2
          = (∑' n : ℕ, (r ^ 2) ^ n) * ‖D e‖ ^ 2 := by
            rw [tsum_geometric_of_lt_one (sq_nonneg r) hr2]
        _ = ∑' n : ℕ, r ^ (2 * n) * ‖D e‖ ^ 2 := by
            rw [← tsum_mul_right]; exact tsum_congr fun n ↦ by rw [pow_mul]
        _ ≤ ∑' n : ℕ, r ^ (2 * n) * ‖(R ^ n) e‖ ^ 2 :=
            hsum_De.tsum_le_tsum (fun n ↦
              mul_le_mul_of_nonneg_left (hD_le n e) (pow_nonneg hr0 (2 * n))) hsum_R
    have h1mr2_pos : 0 < 1 - r ^ 2 := sub_pos.mpr hr2
    have hDe_upper : ‖D e‖ ^ 2 ≤ 4 * (1 - r ^ 2) * ∑' n : ℕ, r ^ (2 * n) * ‖(T ^ n) e‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hDe_lower.trans htsum_ineq) h1mr2_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ h1mr2_pos.ne', one_mul] at hmul
      linarith
    have hT_tail : ∑' n : ℕ, r ^ (2 * n) * ‖(T ^ n) e‖ ^ 2 ≤
        (N : ℝ) + (ε / 8) * (1 - r ^ 2)⁻¹ := by
      rw [← hsum_T.sum_add_tsum_nat_add N]
      have hhead : ∑ n ∈ Finset.range N, r ^ (2 * n) * ‖(T ^ n) e‖ ^ 2 ≤ (N : ℝ) := by
        calc ∑ n ∈ Finset.range N, r ^ (2 * n) * ‖(T ^ n) e‖ ^ 2
            ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
              have hTn : ‖(T ^ n) e‖ ^ 2 ≤ 1 := by
                simpa using pow_le_pow_left₀ (norm_nonneg _) (hpow_le T hT_norm n) 2
              exact (mul_le_of_le_one_right (pow_nonneg hr0 (2 * n)) hTn).trans
                (pow_le_one₀ hr0 hr1.le)
          _ = (N : ℝ) := by simp
      have htail : ∑' k : ℕ, r ^ (2 * (k + N)) * ‖(T ^ (k + N)) e‖ ^ 2 ≤
          (ε / 8) * (1 - r ^ 2)⁻¹ := by
        have hsum_shift : Summable fun k : ℕ ↦ r ^ (2 * (k + N)) * ‖(T ^ (k + N)) e‖ ^ 2 :=
          (summable_nat_add_iff N).mpr hsum_T
        have hsum_geom : Summable fun k : ℕ ↦ (ε / 8) * (r ^ 2) ^ k :=
          (summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left (ε / 8)
        calc ∑' k : ℕ, r ^ (2 * (k + N)) * ‖(T ^ (k + N)) e‖ ^ 2
            ≤ ∑' k : ℕ, (ε / 8) * (r ^ 2) ^ k := hsum_shift.tsum_le_tsum (fun k ↦ by
              have hk := hN (k + N) (Nat.le_add_left N k)
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk
              have hpow_le_r : r ^ (2 * (k + N)) ≤ (r ^ 2) ^ k := by
                rw [mul_add, pow_add, pow_mul]
                exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg r) k) (pow_le_one₀ hr0 hr1.le)
              calc r ^ (2 * (k + N)) * ‖(T ^ (k + N)) e‖ ^ 2
                  ≤ (r ^ 2) ^ k * (ε / 8) :=
                    mul_le_mul hpow_le_r hk.le (sq_nonneg _) (pow_nonneg (sq_nonneg r) k)
                _ = (ε / 8) * (r ^ 2) ^ k := mul_comm _ _) hsum_geom
          _ = (ε / 8) * (1 - r ^ 2)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2]
      exact add_le_add hhead htail
    have h1mr2_le : 1 - r ^ 2 ≤ 2 * δ := by
      have : 1 - r ^ 2 = 2 * δ - δ ^ 2 := by dsimp only [r]; ring
      linarith [sq_nonneg δ]
    have hδ_bound : δ ≤ ε / (16 * ((N : ℝ) + 1)) := min_le_right _ _
    have hN_term : 4 * (1 - r ^ 2) * (N : ℝ) < ε / 2 := by
      have h1 : 4 * (1 - r ^ 2) * (N : ℝ) ≤ 8 * δ * (N : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have h2 : 8 * δ * (N : ℝ) ≤ 8 * (ε / (16 * ((N : ℝ) + 1))) * (N : ℝ) := by gcongr
      have h3 : 8 * (ε / (16 * ((N : ℝ) + 1))) * (N : ℝ) < ε / 2 := by
        have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [show 8 * (ε / (16 * ((N : ℝ) + 1))) * (N : ℝ) =
            (ε / 2) * ((N : ℝ) / ((N : ℝ) + 1)) by field_simp; ring]
        exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one hposN).mpr (by linarith))
      linarith
    calc ‖D e‖ ^ 2
        ≤ 4 * (1 - r ^ 2) * ∑' n : ℕ, r ^ (2 * n) * ‖(T ^ n) e‖ ^ 2 := hDe_upper
      _ ≤ 4 * (1 - r ^ 2) * ((N : ℝ) + (ε / 8) * (1 - r ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hT_tail (by positivity)
      _ = 4 * (1 - r ^ 2) * (N : ℝ) + ε / 2 := by field_simp [h1mr2_pos.ne']; ring
      _ < ε := by linarith
  have hDe0 : D e = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hDe_sq)
  have hDRe0 : ∀ n : ℕ, D ((R ^ n) e) = 0 := fun n ↦ by
    rw [← norm_eq_zero, hDR_pow n e, hDe0, norm_zero]
  have hR_sub : ∀ y : H, R y = T y - ⟪e, T y⟫_ℂ • e := fun y ↦ by
    dsimp only [R, Q]
    rw [comp_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℂ he]
  have hDR_eq_DT : ∀ (n : ℕ) (y : H), D ((R ^ n) y) = D ((T ^ n) y) := fun n ↦ by
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      have hTsucc : (T ^ (n + 1)) y = (T ^ n) (T y) := by rw [pow_succ, mul_def, comp_apply]
      rw [pow_succ, mul_def, comp_apply, hR_sub y, map_sub, map_smul, map_sub, map_smul,
        hDRe0 n, smul_zero, sub_zero, ih (T y), ← hTsucc]
  have hDx0 : ‖D x‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    have htend0 : Tendsto (fun n : ℕ ↦ ‖D‖ * ‖(T ^ n) x‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul (hT_c0 x).norm
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 fun n ↦ by
      rw [← hDR_pow n x, hDR_eq_DT n x]
      exact D.le_opNorm _
  have hRx_sq : Tendsto (fun n : ℕ ↦ ‖(R ^ n) x‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hDx0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hD_tend x
  have hRx_norm : Tendsto (fun n : ℕ ↦ ‖(R ^ n) x‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hRx_sq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hRx_norm

private theorem orthogonalComplement_starProjection_eq_comp_rankOne
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Submodule ℂ H) [FiniteDimensional ℂ K] {e : H} (he : e ∈ K) :
    let E₁ : Submodule ℂ H := Submodule.span ℂ {e}
    let K₁ : Submodule ℂ H := K ⊓ E₁ᗮ
    Kᗮ.starProjection = K₁ᗮ.starProjection ∘L E₁ᗮ.starProjection := by
  intro E₁ K₁
  have hE₁_le : E₁ ≤ K := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he)
  have hK_sup : E₁ ⊔ K₁ = K := by
    simpa only [K₁, inf_comm] using Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hE₁_le
  have hK₁_orth : K₁.IsOrtho E₁ := (Submodule.isOrtho_orthogonal_left E₁).mono_left inf_le_right
  have hK_proj : K.starProjection = E₁.starProjection + K₁.starProjection := by
    ext v
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · exact K.add_mem (hE₁_le (E₁.starProjection_apply_mem v))
        (Submodule.mem_inf.mp (K₁.starProjection_apply_mem v)).1
    · intro w hw
      rw [← hK_sup, Submodule.mem_sup] at hw
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hw
      have hw₁K₁ : ⟪K₁.starProjection v, w₁⟫_ℂ = 0 :=
        (Submodule.isOrtho_iff_inner_eq.mp hK₁_orth) _ (K₁.starProjection_apply_mem v) _ hw₁
      have hw₂E₁ : ⟪E₁.starProjection v, w₂⟫_ℂ = 0 :=
        (Submodule.isOrtho_iff_inner_eq.mp hK₁_orth.symm) _ (E₁.starProjection_apply_mem v) _ hw₂
      rw [add_apply, inner_add_right,
        show v - (E₁.starProjection v + K₁.starProjection v) =
          (v - E₁.starProjection v) - K₁.starProjection v by abel,
        inner_sub_left, E₁.starProjection_inner_eq_zero v w₁ hw₁, hw₁K₁, sub_zero, zero_add,
        show (v - E₁.starProjection v) - K₁.starProjection v =
          (v - K₁.starProjection v) - E₁.starProjection v by abel,
        inner_sub_left, K₁.starProjection_inner_eq_zero v w₂ hw₂, hw₂E₁, sub_zero]
  ext v
  simp only [Submodule.starProjection_orthogonal_val, comp_apply, map_sub, hK_proj, add_apply]
  have hK₁E₁ : K₁.starProjection (E₁.starProjection v) = 0 := by
    have h0 := congr($(hK₁_orth.starProjection_comp_starProjection) v)
    simpa only [comp_apply, zero_apply] using h0
  rw [hK₁E₁, sub_zero]
  abel

private theorem tendsto_pow_zero_orthogonalComplement_comp_aux :
    ∀ (d : ℕ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {T : H →L[ℂ] H}, ‖T‖ ≤ 1 →
      (∀ x : H, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0)) →
      ∀ (K : Submodule ℂ H) [FiniteDimensional ℂ K], Module.finrank ℂ K = d →
      ∀ x : H, Tendsto (fun n : ℕ ↦ ((Kᗮ.starProjection ∘L T) ^ n) x) atTop (𝓝 0) := by
  intro d
  induction d with
  | zero =>
    intro H _ _ _ T _ hT_c0 K _ hdim x
    have hKbot : K = ⊥ := Submodule.finrank_eq_zero.mp hdim
    have hQ : Kᗮ.starProjection = ContinuousLinearMap.id ℂ H := by
      ext v
      have hKv : K.starProjection v = 0 := by
        rw [← Submodule.mem_bot (R := ℂ), ← hKbot]
        exact K.starProjection_apply_mem v
      rw [Submodule.starProjection_orthogonal_val, hKv, sub_zero, id_apply]
    simpa only [hQ, id_comp] using hT_c0 x
  | succ d ih =>
    intro H _ _ _ T hT_norm hT_c0 K _ hdim x
    have hK_ne : K ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdim
      exact Nat.zero_ne_add_one d hdim
    obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
    let e : H := (‖v‖⁻¹ : ℂ) • v
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have heK : e ∈ K := K.smul_mem _ hvK
    let E₁ : Submodule ℂ H := Submodule.span ℂ {e}
    let K₁ : Submodule ℂ H := K ⊓ E₁ᗮ
    have hE₁_le : E₁ ≤ K := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heK)
    have : FiniteDimensional ℂ K₁ := Submodule.finiteDimensional_of_le inf_le_left
    have hfin_add := Submodule.finrank_add_inf_finrank_orthogonal (𝕜 := ℂ) hE₁_le
    have hE₁_dim : Module.finrank ℂ E₁ = 1 :=
      finrank_span_singleton (norm_ne_zero_iff.mp (by rw [he_norm]; exact one_ne_zero))
    have hK₁_dim : Module.finrank ℂ K₁ = d := by
      rw [hE₁_dim, hdim, show E₁ᗮ ⊓ K = K₁ by rw [inf_comm]] at hfin_add
      omega
    let R₁ : H →L[ℂ] H := E₁ᗮ.starProjection ∘L T
    have hR₁_norm : ‖R₁‖ ≤ 1 := (opNorm_comp_le _ _).trans <| by
      calc ‖E₁ᗮ.starProjection‖ * ‖T‖ ≤ 1 * 1 :=
            mul_le_mul (Submodule.starProjection_norm_le _) hT_norm (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hR₁_c0 := tendsto_pow_zero_comp_of_rankOne_perp hT_norm hT_c0 he_norm
    have hcomp : Kᗮ.starProjection ∘L T = K₁ᗮ.starProjection ∘L R₁ := by
      dsimp only [R₁]
      rw [← comp_assoc, ← orthogonalComplement_starProjection_eq_comp_rankOne K heK]
    rw [hcomp]
    exact ih hR₁_norm hR₁_c0 K₁ hK₁_dim x

/-- **Benhida–Timotin finite-rank perturbation theorem** (left-perturbed form `Q ∘L T`).
For a contraction `T : H →L[ℂ] H` on a complex Hilbert space satisfying `(T ^ n) x → 0` for all
`x : H` and any finite-dimensional subspace `K : Submodule ℂ H`, letting `Q := Kᗮ.starProjection`,
we have `((Q ∘L T) ^ n) x → 0` as `n → ∞` for every `x : H`. -/
theorem tendsto_pow_zero_orthogonalComplement_comp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_norm : ‖T‖ ≤ 1)
    (hT_c0 : ∀ x : H, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0))
    (K : Submodule ℂ H) [FiniteDimensional ℂ K] (x : H) :
    Tendsto (fun n : ℕ ↦ ((Kᗮ.starProjection ∘L T) ^ n) x) atTop (𝓝 0) :=
  tendsto_pow_zero_orthogonalComplement_comp_aux (Module.finrank ℂ K) hT_norm hT_c0 K rfl x

private lemma comp_pow_succ_eq_comp_pow_comp {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (T Q : H →L[ℂ] H) (m : ℕ) :
    (T ∘L Q) ^ (m + 1) = T ∘L ((Q ∘L T) ^ m) ∘L Q := by
  induction m with
  | zero => ext y; simp
  | succ m ih =>
    calc (T ∘L Q) ^ (m + 2)
        = (T ∘L Q) ∘L ((T ∘L Q) ^ (m + 1)) := by rw [pow_succ', mul_def]
      _ = (T ∘L Q) ∘L (T ∘L ((Q ∘L T) ^ m) ∘L Q) := by rw [ih]
      _ = T ∘L ((Q ∘L T) ∘L ((Q ∘L T) ^ m)) ∘L Q := by simp only [comp_assoc]
      _ = T ∘L ((Q ∘L T) ^ (m + 1)) ∘L Q := by
          rw [show (Q ∘L T) ∘L ((Q ∘L T) ^ m) = (Q ∘L T) ^ (m + 1) by rw [← mul_def, ← pow_succ']]

/-- **Benhida–Timotin finite-rank perturbation theorem** (right-perturbed form `T ∘L Q`).
Under the same hypotheses as `tendsto_pow_zero_orthogonalComplement_comp`, we also have
`((T ∘L Kᗮ.starProjection) ^ n) x → 0` as `n → ∞` for every `x : H`. -/
theorem tendsto_pow_zero_comp_orthogonalComplement
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_norm : ‖T‖ ≤ 1)
    (hT_c0 : ∀ x : H, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0))
    (K : Submodule ℂ H) [FiniteDimensional ℂ K] (x : H) :
    Tendsto (fun n : ℕ ↦ ((T ∘L Kᗮ.starProjection) ^ n) x) atTop (𝓝 0) := by
  let Q : H →L[ℂ] H := Kᗮ.starProjection
  have hlim_shift : Tendsto (fun m : ℕ ↦ ((T ∘L Q) ^ (m + 1)) x) atTop (𝓝 0) := by
    have hQT := tendsto_pow_zero_orthogonalComplement_comp hT_norm hT_c0 K (Q x)
    have hT0 : Tendsto (fun m : ℕ ↦ T (((Q ∘L T) ^ m) (Q x))) atTop (𝓝 0) := by
      change Tendsto (T ∘ fun m : ℕ ↦ ((Kᗮ.starProjection ∘L T) ^ m) (Q x)) atTop (𝓝 0)
      simpa only [map_zero] using (T.continuous.tendsto 0).comp hQT
    exact hT0.congr fun m ↦ by rw [comp_pow_succ_eq_comp_pow_comp, comp_apply, comp_apply]
  exact (tendsto_add_atTop_iff_nat 1).mp hlim_shift

/-- `(1 - K.starProjection)` form of `tendsto_pow_zero_orthogonalComplement_comp`. -/
theorem tendsto_pow_zero_one_sub_starProjection_comp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_norm : ‖T‖ ≤ 1)
    (hT_c0 : ∀ x : H, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0))
    (K : Submodule ℂ H) [FiniteDimensional ℂ K] (x : H) :
    Tendsto (fun n : ℕ ↦ (((1 - K.starProjection) ∘L T) ^ n) x) atTop (𝓝 0) := by
  simpa only [← Submodule.starProjection_orthogonal'] using
    tendsto_pow_zero_orthogonalComplement_comp hT_norm hT_c0 K x

/-- `(1 - K.starProjection)` form of `tendsto_pow_zero_comp_orthogonalComplement`. -/
theorem tendsto_pow_zero_comp_one_sub_starProjection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_norm : ‖T‖ ≤ 1)
    (hT_c0 : ∀ x : H, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0))
    (K : Submodule ℂ H) [FiniteDimensional ℂ K] (x : H) :
    Tendsto (fun n : ℕ ↦ ((T ∘L (1 - K.starProjection)) ^ n) x) atTop (𝓝 0) := by
  simpa only [← Submodule.starProjection_orthogonal'] using
    tendsto_pow_zero_comp_orthogonalComplement hT_norm hT_c0 K x

end MainTheorems

/-! ### Section 3: Concrete Positive and Sharpness Examples -/

section Witnesses

private theorem lp_single_inner_eq_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    ⟪lp.single 2 k (1 : ℂ), f⟫_ℂ = f k := by
  rw [lp.inner_single_left]; simp

/- Positive example on `lp (fun _ : ℕ ↦ ℂ) 2`: for the backward shift `T = natRightShift†`
and rank-one subspace `K = Submodule.span ℂ {lp.single 2 0 1}`, `Q ∘L T ≠ T` is non-nilpotent, yet
both `((Q ∘L T) ^ n) f → 0` and `((T ∘L Q) ^ n) f → 0` for every `f`. -/
example :
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (0 : ℕ) (1 : ℂ)
    let K : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := Submodule.span ℂ {e₀}
    let Q := Kᗮ.starProjection
    let T := natRightShift†
    ‖T‖ ≤ 1 ∧
      (∀ f : lp (fun _ : ℕ ↦ ℂ) 2, Tendsto (fun n : ℕ ↦ (T ^ n) f) atTop (𝓝 0)) ∧
      FiniteDimensional ℂ K ∧
      Q ∘L T ≠ T ∧
      (∀ n : ℕ, (Q ∘L T) ^ n ≠ 0) ∧
      (∀ f : lp (fun _ : ℕ ↦ ℂ) 2, Tendsto (fun n : ℕ ↦ ((Q ∘L T) ^ n) f) atTop (𝓝 0)) ∧
      (∀ f : lp (fun _ : ℕ ↦ ℂ) 2, Tendsto (fun n : ℕ ↦ ((T ∘L Q) ^ n) f) atTop (𝓝 0)) := by
  intro e₀ K Q T
  have hT_norm : ‖T‖ ≤ 1 := by
    dsimp only [T]; rw [LinearIsometryEquiv.norm_map]
    refine opNorm_le_bound _ zero_le_one fun f ↦ ?_
    have hdist := isUnilateralShift_natRightShift.isometry.dist_eq f 0
    rw [map_zero, dist_zero_right, dist_zero_right] at hdist
    linarith [hdist]
  have hT_c0 := isUnilateralShift_natRightShift.tendsto_adjoint_pow_zero
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
  have hQ_apply : ∀ (f : lp (fun _ : ℕ ↦ ℂ) 2), Q f = f - (f 0) • e₀ := fun f ↦ by
    dsimp only [Q, K]
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℂ he₀_norm,
      lp.inner_single_left]
    simp [e₀]
  have hQT_ne : Q ∘L T ≠ T := by
    intro heq
    let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (1 : ℕ) (1 : ℂ)
    have h1 := congr($heq e₁)
    have hTe₁ : T e₁ = e₀ := by
      dsimp only [T]; rw [adjoint_natRightShift]
      ext (_ | n) <;> simp [e₁, e₀]
    rw [comp_apply, hTe₁, Submodule.starProjection_orthogonalComplement_singleton_eq_zero e₀] at h1
    exact (by rw [← norm_ne_zero_iff, he₀_norm]; exact one_ne_zero : e₀ ≠ 0) h1.symm
  have hQT_pow_ne : ∀ n : ℕ, (Q ∘L T) ^ n ≠ 0 := by
    let e : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun k ↦ lp.single 2 k (1 : ℂ)
    have hstep : ∀ k : ℕ, (Q ∘L T) (e (k + 2)) = e (k + 1) := fun k ↦ by
      have hTe : T (e (k + 2)) = e (k + 1) := by
        dsimp only [T]; rw [adjoint_natRightShift]
        ext n; simp only [e, natLeftShift_apply, lp.single_apply]
        by_cases hn : n = k + 1
        · subst hn; simp
        · simp [hn]
      rw [comp_apply, hTe, hQ_apply, show e (k + 1) 0 = 0 by simp [e], zero_smul, sub_zero]
    have hpow_e : ∀ n : ℕ, ((Q ∘L T) ^ n) (e (n + 1)) = e 1 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_def, comp_apply, hstep n, ih]
    intro n h0
    have h1 : e 1 = 0 := by rw [← hpow_e n, h0, zero_apply]
    have hnorm : ‖e 1‖ = 1 := by simp [e, lp.norm_single]
    rw [h1, norm_zero] at hnorm
    norm_num at hnorm
  exact ⟨hT_norm, hT_c0, inferInstance, hQT_ne, hQT_pow_ne,
    tendsto_pow_zero_orthogonalComplement_comp hT_norm hT_c0 K,
    tendsto_pow_zero_comp_orthogonalComplement hT_norm hT_c0 K⟩

/- Sharpness example for the contraction bound `‖T‖ ≤ 1`: on `EuclideanSpace ℂ (Fin 2)`,
the nilpotent operator `T` with `T e₀ = 0`, `T e₁ = 2 • e₀` satisfies `T ^ 2 = 0` (hence
`T ∈ C_{0.}`) and `‖T‖ = 2 > 1`, while for `K = Submodule.span ℂ {e₀ - e₁}`, both
`((Q ∘L T) ^ n) (e₀ + e₁) = e₀ + e₁ ↛ 0` and `((T ∘L Q) ^ n) e₀ = e₀ ↛ 0`. -/
example :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (2 : ℂ) • (innerSL ℂ e₁).smulRight e₀
    let K : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀ - e₁}
    let Q := Kᗮ.starProjection
    1 < ‖T‖ ∧
      (∀ x : EuclideanSpace ℂ (Fin 2), Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0)) ∧
      FiniteDimensional ℂ K ∧
      ¬ Tendsto (fun n : ℕ ↦ ((Q ∘L T) ^ n) (e₀ + e₁)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ ((T ∘L Q) ^ n) e₀) atTop (𝓝 0) := by
  intro e₀ e₁ T K Q
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hTe₀ : T e₀ = 0 := by simp [T, he₁₀]
  have hTe₁ : T e₁ = (2 : ℂ) • e₀ := by simp [T, e₁]
  have hT_norm : 1 < ‖T‖ := by
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    have hTe₁_norm : ‖T e₁‖ = 2 := by
      rw [hTe₁, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num, show ‖e₀‖ = 1 by simp [e₀], mul_one]
    have hle : 2 ≤ ‖T‖ := by simpa only [hTe₁_norm, he₁_norm, mul_one] using T.le_opNorm e₁
    linarith
  have hT_sq : T ^ 2 = 0 := by
    ext x
    simp only [sq, mul_def, comp_apply, zero_apply]
    rw [show T x = ((2 : ℂ) * ⟪e₁, x⟫_ℂ) • e₀ by simp [T, smul_smul], map_smul, hTe₀, smul_zero]
  have hT_c0 : ∀ x, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0) := fun x ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, mul_def, comp_apply, hT_sq, zero_apply, map_zero]
  have hw_orth : e₀ + e₁ ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, inner_add_right,
      inner_add_right, he₀₀, he₀₁, he₁₀, he₁₁]
    ring
  have hQ_fix : Q (e₀ + e₁) = e₀ + e₁ := Submodule.starProjection_eq_self_iff.mpr hw_orth
  have hQ_sub : Q (e₀ - e₁) = 0 :=
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero (e₀ - e₁)
  have hQ_e₀ : Q e₀ = (2⁻¹ : ℂ) • (e₀ + e₁) := by
    have hsplit : e₀ = (2⁻¹ : ℂ) • (e₀ + e₁) + (2⁻¹ : ℂ) • (e₀ - e₁) := by
      ext i
      fin_cases i
      · simp [e₀, e₁]; norm_num
      · simp [e₀, e₁]
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, map_smul, hQ_fix, hQ_sub, smul_zero, add_zero]
  have hQT_fix : (Q ∘L T) (e₀ + e₁) = e₀ + e₁ := by
    rw [comp_apply, map_add, hTe₀, hTe₁, zero_add, map_smul, hQ_e₀, smul_smul]; norm_num
  have hTQ_fix : (T ∘L Q) e₀ = e₀ := by
    rw [comp_apply, hQ_e₀, map_smul, map_add, hTe₀, hTe₁, zero_add, smul_smul]; norm_num
  have hQT_pow : ∀ n : ℕ, ((Q ∘L T) ^ n) (e₀ + e₁) = e₀ + e₁ := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [pow_succ', mul_def, comp_apply, ih, hQT_fix]
  have hTQ_pow : ∀ n : ℕ, ((T ∘L Q) ^ n) e₀ = e₀ := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [pow_succ', mul_def, comp_apply, ih, hTQ_fix]
  have hw_ne : e₀ + e₁ ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
    simp [e₀, e₁] at h0'
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
    simp [e₀] at h0'
  refine ⟨hT_norm, hT_c0, inferInstance, ?_, ?_⟩
  · intro hlim
    exact hw_ne (tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hQT_pow n).symm) hlim)
  · intro hlim
    exact he₀_ne (tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hTQ_pow n).symm) hlim)

/- Sharpness example for the `C_{0.}` assumption: on `EuclideanSpace ℂ (Fin 2)`, `T = 1`
is a contraction and `K = ⊥` is finite-dimensional, yet neither `((Q ∘L T) ^ n) e₀` nor
`((T ∘L Q) ^ n) e₀` converges to `0`. -/
example :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    let K : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := ⊥
    let Q := Kᗮ.starProjection
    ‖T‖ ≤ 1 ∧
      FiniteDimensional ℂ K ∧
      ¬ Tendsto (fun n : ℕ ↦ (T ^ n) e₀) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ ((Q ∘L T) ^ n) e₀) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ ((T ∘L Q) ^ n) e₀) atTop (𝓝 0) := by
  intro e₀ T K Q
  have hQ : Q = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    ext x
    have hKx : K.starProjection x = 0 := by
      rw [← Submodule.mem_bot (R := ℂ)]; exact K.starProjection_apply_mem x
    rw [Submodule.starProjection_orthogonal_val, hKx, sub_zero, id_apply]
  have hT_norm : ‖T‖ ≤ 1 := by
    dsimp only [T]; exact opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
    simp [e₀] at h0'
  have hnot : ¬ Tendsto (fun _ : ℕ ↦ e₀) atTop (𝓝 0) := fun h ↦
    he₀_ne (tendsto_nhds_unique tendsto_const_nhds h)
  refine ⟨hT_norm, inferInstance, ?_, ?_, ?_⟩
  · simpa [T] using hnot
  · refine fun h ↦ hnot (h.congr fun n ↦ ?_); simp [Q, T, hQ]
  · refine fun h ↦ hnot (h.congr fun n ↦ ?_); simp [Q, T, hQ]

section InfiniteDimWitness

private def infBlockStart (m : ℕ) : ℕ := 8 * (2 ^ m - 1)

private def infBlockIdx (k : ℕ) : ℕ := Nat.log 2 (k / 8 + 1)

private lemma infBlockStart_mono (m : ℕ) : infBlockStart m ≤ infBlockStart (m + 1) := by
  dsimp only [infBlockStart]
  have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
  omega

private theorem infBlockStart_le_and_lt (k : ℕ) :
    infBlockStart (infBlockIdx k) ≤ k ∧ k < infBlockStart (infBlockIdx k + 1) := by
  have hle : 2 ^ infBlockIdx k ≤ k / 8 + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
  have hlt : k / 8 + 1 < 2 ^ (infBlockIdx k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  dsimp only [infBlockStart]; omega

private theorem infBlockIdx_eq_of_bounds {k m : ℕ}
    (hm1 : infBlockStart m ≤ k) (hm2 : k < infBlockStart (m + 1)) :
    infBlockIdx k = m := by
  dsimp only [infBlockStart] at hm1 hm2
  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, Nat.succ_ne_zero _⟩)).mpr ⟨by omega, by omega⟩

private def infAngle (k : ℕ) : ℝ := Real.pi / ((2 : ℝ) ^ (infBlockIdx k + 4))

private def infIsBlockEnd (k : ℕ) : Bool :=
  decide (k + 1 = infBlockStart (infBlockIdx k + 1))

private theorem rot_norm_sq (θ : ℝ) (u v : ℂ) :
    ‖(Real.cos θ : ℂ) * u - (Real.sin θ : ℂ) * v‖ ^ 2 +
      ‖(Real.sin θ : ℂ) * u + (Real.cos θ : ℂ) * v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  nlinarith [Real.cos_sq_add_sin_sq θ]

private def infWitnessFun (f : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    let k := n / 2
    let c : ℂ := (Real.cos (infAngle k) : ℂ)
    let s : ℂ := (Real.sin (infAngle k) : ℂ)
    if n % 2 = 0 then c * f (2 * k) - s * f (2 * k + 1)
    else if infIsBlockEnd k then 0 else s * f (2 * k) + c * f (2 * k + 1)

private theorem infWitnessFun_sum_range_le (f : lp (fun _ : ℕ ↦ ℂ) 2) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * (N + 1)), ‖infWitnessFun f i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hsplit : ∀ (g : ℕ → ℝ) (M : ℕ),
      ∑ i ∈ Finset.range (2 * M), g i = ∑ k ∈ Finset.range M, (g (2 * k) + g (2 * k + 1)) := by
    intro g M; induction M with
    | zero => simp
    | succ M ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have hpair : ∀ k : ℕ,
      ‖infWitnessFun f (2 * (k + 1))‖ ^ 2 + ‖infWitnessFun f (2 * (k + 1) + 1)‖ ^ 2 ≤
        ‖f (2 * k)‖ ^ 2 + ‖f (2 * k + 1)‖ ^ 2 := fun k ↦ by
    rw [show 2 * (k + 1) = (2 * k) + 2 by omega, show (2 * k) + 2 + 1 = (2 * k + 1) + 2 by omega]
    dsimp only [infWitnessFun]
    rw [show (2 * k) / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
      show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega]
    simp only [↓reduceIte, Nat.one_ne_zero]
    by_cases hend : infIsBlockEnd k = true
    · simp only [hend, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, ↓reduceIte]
      have hrot := rot_norm_sq (infAngle k) (f (2 * k)) (f (2 * k + 1))
      linarith [sq_nonneg ‖(Real.sin (infAngle k) : ℂ) * f (2 * k) +
        (Real.cos (infAngle k) : ℂ) * f (2 * k + 1)‖]
    · simp only [hend]
      exact (rot_norm_sq (infAngle k) (f (2 * k)) (f (2 * k + 1))).le
  have hlhs :
      ∑ i ∈ Finset.range (2 * (N + 1)), ‖infWitnessFun f i‖ ^ 2 =
        ∑ k ∈ Finset.range N,
          (‖infWitnessFun f (2 * (k + 1))‖ ^ 2 + ‖infWitnessFun f (2 * (k + 1) + 1)‖ ^ 2) := by
    rw [hsplit (fun i ↦ ‖infWitnessFun f i‖ ^ 2) (N + 1), Finset.sum_range_succ']
    simp only [infWitnessFun, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
  have hrhs : ∑ k ∈ Finset.range N, (‖f (2 * k)‖ ^ 2 + ‖f (2 * k + 1)‖ ^ 2) ≤ ‖f‖ ^ 2 := by
    rw [← hsplit (fun i ↦ ‖f i‖ ^ 2) N]
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
      lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f (Finset.range (2 * N))
  calc ∑ i ∈ Finset.range (2 * (N + 1)), ‖infWitnessFun f i‖ ^ 2
      = ∑ k ∈ Finset.range N,
          (‖infWitnessFun f (2 * (k + 1))‖ ^ 2 + ‖infWitnessFun f (2 * (k + 1) + 1)‖ ^ 2) := hlhs
    _ ≤ ∑ k ∈ Finset.range N, (‖f (2 * k)‖ ^ 2 + ‖f (2 * k + 1)‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hpair k
    _ ≤ ‖f‖ ^ 2 := hrhs

private lemma infWitnessFun_summable_norm_sq (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable fun i : ℕ ↦ ‖infWitnessFun f i‖ ^ 2 := by
  refine summable_of_sum_range_le (c := ‖f‖ ^ 2) (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  have hmono : ∑ i ∈ Finset.range n, ‖infWitnessFun f i‖ ^ 2 ≤
      ∑ i ∈ Finset.range (2 * (n + 1)), ‖infWitnessFun f i‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ sq_nonneg _
  exact hmono.trans (infWitnessFun_sum_range_le f n)

private def infWitnessOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨infWitnessFun f, (memℓp_gen_iff (by norm_num)).mpr <| by
        simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
          infWitnessFun_summable_norm_sq f⟩
      map_add' := fun f g ↦ by
        ext (_ | _ | n)
        · dsimp only [lp.coeFn_add, Pi.add_apply, infWitnessFun]; ring
        · dsimp only [lp.coeFn_add, Pi.add_apply, infWitnessFun]; ring
        · dsimp only [lp.coeFn_add, Pi.add_apply, infWitnessFun]
          split_ifs <;> ring
      map_smul' := fun c f ↦ by
        ext (_ | _ | n)
        · simp [infWitnessFun]
        · simp [infWitnessFun]
        · dsimp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, infWitnessFun]
          split_ifs <;> ring }
    1 fun f ↦ by
      rw [one_mul]
      have htsum : ∑' i : ℕ, ‖infWitnessFun f i‖ ^ 2 ≤ ‖f‖ ^ 2 :=
        Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) fun n ↦
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ sq_nonneg _).trans (infWitnessFun_sum_range_le f n)
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hmem : Memℓp (infWitnessFun f) 2 := (memℓp_gen_iff (by norm_num)).mpr
        (by simpa only [h2, Real.rpow_two] using infWitnessFun_summable_norm_sq f)
      have hnorm_sq : ‖(⟨infWitnessFun f, hmem⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 =
          ∑' i : ℕ, ‖infWitnessFun f i‖ ^ 2 := by
        simpa only [h2, Real.rpow_two] using
          lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ⟨infWitnessFun f, hmem⟩
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm_sq ▸ htsum)

private lemma infWitnessOp_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    infWitnessOp f n = infWitnessFun f n := rfl

private theorem infWitnessOp_apply_single_even (k : ℕ) :
    infWitnessOp (lp.single 2 (2 * k) (1 : ℂ)) =
      (Real.cos (infAngle k) : ℂ) • lp.single 2 (2 * (k + 1)) (1 : ℂ) +
        (if infIsBlockEnd k then 0 else (Real.sin (infAngle k) : ℂ)) •
          lp.single 2 (2 * (k + 1) + 1) (1 : ℂ) := by
  ext n; rcases n with _ | _ | n
  · simp only [infWitnessOp_apply, infWitnessFun, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, lp.single_apply]
    rw [Pi.single_eq_of_ne (show (0 : ℕ) ≠ 2 * (k + 1) by omega),
      Pi.single_eq_of_ne (show (0 : ℕ) ≠ 2 * (k + 1) + 1 by omega)]
    ring
  · simp only [infWitnessOp_apply, infWitnessFun, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, lp.single_apply]
    rw [Pi.single_eq_of_ne (show (1 : ℕ) ≠ 2 * (k + 1) by omega),
      Pi.single_eq_of_ne (show (1 : ℕ) ≠ 2 * (k + 1) + 1 by omega)]
    ring
  · simp only [infWitnessOp_apply, infWitnessFun, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, lp.single_apply]
    rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
    · simp only [show (2 * r) % 2 = 0 by omega, show (2 * r) / 2 = r by omega, ↓reduceIte]
      by_cases hrk : r = k
      · subst hrk; rw [Pi.single_eq_same, Pi.single_eq_of_ne (by omega),
          show 2 * r + 2 = 2 * (r + 1) by omega, Pi.single_eq_same,
          Pi.single_eq_of_ne (show 2 * (r + 1) ≠ 2 * (r + 1) + 1 by omega)]; ring
      · rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega),
          Pi.single_eq_of_ne (show 2 * r + 2 ≠ 2 * (k + 1) by omega),
          Pi.single_eq_of_ne (show 2 * r + 2 ≠ 2 * (k + 1) + 1 by omega)]; simp
    · simp only [show (2 * r + 1) % 2 ≠ 0 by omega, show (2 * r + 1) / 2 = r by omega, ↓reduceIte]
      by_cases hrk : r = k
      · subst hrk; rw [Pi.single_eq_same, Pi.single_eq_of_ne (by omega),
          Pi.single_eq_of_ne (show 2 * r + 1 + 2 ≠ 2 * (r + 1) by omega),
          show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega, Pi.single_eq_same]
        split_ifs <;> simp
      · rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega),
          Pi.single_eq_of_ne (show 2 * r + 1 + 2 ≠ 2 * (k + 1) by omega),
          Pi.single_eq_of_ne (show 2 * r + 1 + 2 ≠ 2 * (k + 1) + 1 by omega)]; simp

private theorem infWitnessOp_apply_single_odd (k : ℕ) :
    infWitnessOp (lp.single 2 (2 * k + 1) (1 : ℂ)) =
      (-(Real.sin (infAngle k) : ℂ)) • lp.single 2 (2 * (k + 1)) (1 : ℂ) +
        (if infIsBlockEnd k then 0 else (Real.cos (infAngle k) : ℂ)) •
          lp.single 2 (2 * (k + 1) + 1) (1 : ℂ) := by
  ext n; rcases n with _ | _ | n
  · simp only [infWitnessOp_apply, infWitnessFun, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, lp.single_apply]
    rw [Pi.single_eq_of_ne (show (0 : ℕ) ≠ 2 * (k + 1) by omega),
      Pi.single_eq_of_ne (show (0 : ℕ) ≠ 2 * (k + 1) + 1 by omega)]
    ring
  · simp only [infWitnessOp_apply, infWitnessFun, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, lp.single_apply]
    rw [Pi.single_eq_of_ne (show (1 : ℕ) ≠ 2 * (k + 1) by omega),
      Pi.single_eq_of_ne (show (1 : ℕ) ≠ 2 * (k + 1) + 1 by omega)]
    ring
  · simp only [infWitnessOp_apply, infWitnessFun, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, lp.single_apply]
    rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
    · simp only [show (2 * r) % 2 = 0 by omega, show (2 * r) / 2 = r by omega, ↓reduceIte]
      by_cases hrk : r = k
      · subst hrk; rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_same,
          show 2 * r + 2 = 2 * (r + 1) by omega, Pi.single_eq_same,
          Pi.single_eq_of_ne (show 2 * (r + 1) ≠ 2 * (r + 1) + 1 by omega)]; ring
      · rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega),
          Pi.single_eq_of_ne (show 2 * r + 2 ≠ 2 * (k + 1) by omega),
          Pi.single_eq_of_ne (show 2 * r + 2 ≠ 2 * (k + 1) + 1 by omega)]; simp
    · simp only [show (2 * r + 1) % 2 ≠ 0 by omega, show (2 * r + 1) / 2 = r by omega, ↓reduceIte]
      by_cases hrk : r = k
      · subst hrk; rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_same,
          Pi.single_eq_of_ne (show 2 * r + 1 + 2 ≠ 2 * (r + 1) by omega),
          show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega, Pi.single_eq_same]
        split_ifs <;> simp
      · rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega),
          Pi.single_eq_of_ne (show 2 * r + 1 + 2 ≠ 2 * (k + 1) by omega),
          Pi.single_eq_of_ne (show 2 * r + 1 + 2 ≠ 2 * (k + 1) + 1 by omega)]; simp

private theorem infWitnessOp_block_annihilates (m : ℕ) :
    (infWitnessOp ^ (infBlockStart (m + 1) - infBlockStart m))
      (lp.single 2 (2 * infBlockStart m) (1 : ℂ)) = 0 := by
  let S₀ := infBlockStart m
  let L := infBlockStart (m + 1) - infBlockStart m
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
  have hL_eq : L = 2 ^ (m + 3) := by dsimp only [L, infBlockStart]; omega
  have hSL : S₀ + L = infBlockStart (m + 1) := by dsimp only [S₀, L, infBlockStart]; omega
  let α : ℝ := Real.pi / ((2 : ℝ) ^ (m + 4))
  have hα : ∀ j : ℕ, j < L → infAngle (S₀ + j) = α := fun j hj ↦ by
    dsimp only [infAngle, α]
    rw [infBlockIdx_eq_of_bounds (m := m) (by dsimp only [S₀]; omega) (by omega)]
  have hrot : ∀ j : ℕ, j < L →
      (infWitnessOp ^ j) (lp.single 2 (2 * S₀) (1 : ℂ)) =
        (Real.cos (j * α) : ℂ) • lp.single 2 (2 * (S₀ + j)) (1 : ℂ) +
          (Real.sin (j * α) : ℂ) • lp.single 2 (2 * (S₀ + j) + 1) (1 : ℂ) := by
    intro j hj
    induction j with
    | zero => simp [S₀]
    | succ j ih =>
      have hj' : j < L := Nat.lt_of_succ_lt hj
      have hend : infIsBlockEnd (S₀ + j) = false := by
        dsimp only [infIsBlockEnd]
        rw [decide_eq_false_iff_not,
          infBlockIdx_eq_of_bounds (m := m) (by dsimp only [S₀]; omega) (by omega)]
        omega
      rw [pow_succ', mul_def, comp_apply, ih hj', map_add, map_smul, map_smul,
        infWitnessOp_apply_single_even, infWitnessOp_apply_single_odd, hend, hα j hj']
      simp only [Bool.false_eq_true, ↓reduceIte, show S₀ + j + 1 = S₀ + (j + 1) by omega]
      have hcos_real : Real.cos (j * α) * Real.cos α + Real.sin (j * α) * -Real.sin α =
          Real.cos ((j + 1 : ℕ) * α) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.cos_add]; ring
      have hsin_real : Real.cos (j * α) * Real.sin α + Real.sin (j * α) * Real.cos α =
          Real.sin ((j + 1 : ℕ) * α) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]; ring
      have hcos : (Real.cos (j * α) : ℂ) * (Real.cos α : ℂ) +
          (Real.sin (j * α) : ℂ) * -(Real.sin α : ℂ) = (Real.cos ((j + 1 : ℕ) * α) : ℂ) := by
        exact_mod_cast hcos_real
      have hsin : (Real.cos (j * α) : ℂ) * (Real.sin α : ℂ) +
          (Real.sin (j * α) : ℂ) * (Real.cos α : ℂ) = (Real.sin ((j + 1 : ℕ) * α) : ℂ) := by
        exact_mod_cast hsin_real
      rw [← hcos, ← hsin]; module
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  obtain ⟨L', hLL'⟩ := Nat.exists_eq_succ_of_ne_zero hL_pos.ne'
  have hL'_lt : L' < L := by omega
  have hend_last : infIsBlockEnd (S₀ + L') = true := by
    dsimp only [infIsBlockEnd]
    rw [decide_eq_true_eq,
      infBlockIdx_eq_of_bounds (m := m) (by dsimp only [S₀]; omega) (by omega)]
    omega
  have hfinal_angle : ((L' : ℝ) * α) + α = Real.pi / 2 := by
    have h1 : (L' : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hLL'.symm
    calc (L' : ℝ) * α + α = (L : ℝ) * α := by rw [← h1]; ring
      _ = (2 ^ (m + 3) : ℝ) * (Real.pi / (2 ^ (m + 4) : ℝ)) := by rw [hL_eq]; push_cast; rfl
      _ = Real.pi / 2 := by
          rw [show (2 : ℝ) ^ (m + 4) = (2 : ℝ) ^ (m + 3) * 2 by ring]; field_simp
  change (infWitnessOp ^ L) (lp.single 2 (2 * S₀) (1 : ℂ)) = 0
  rw [hLL', pow_succ', mul_def, comp_apply, hrot L' hL'_lt, map_add, map_smul, map_smul,
    infWitnessOp_apply_single_even, infWitnessOp_apply_single_odd, hend_last, hα L' hL'_lt]
  simp only [↓reduceIte, zero_smul, add_zero, smul_smul]
  have hcos_zero_real : Real.cos (L' * α) * Real.cos α + Real.sin (L' * α) * -Real.sin α = 0 := by
    rw [mul_neg, ← sub_eq_add_neg, ← Real.cos_add, hfinal_angle, Real.cos_pi_div_two]
  have hcos_zero :
      (Real.cos (L' * α) : ℂ) * (Real.cos α : ℂ) +
        (Real.sin (L' * α) : ℂ) * -(Real.sin α : ℂ) = 0 := by exact_mod_cast hcos_zero_real
  rw [← add_smul, hcos_zero, zero_smul]

private theorem infWitnessOp_single_eventually_zero (j : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (infWitnessOp ^ n) (lp.single 2 j (1 : ℂ)) = 0 := by
  let p : ℕ := j / 2
  let m : ℕ := infBlockIdx p
  obtain ⟨hp_le, hp_lt⟩ := infBlockStart_le_and_lt p
  let N₁ : ℕ := infBlockStart (m + 1) - p
  have hpow_N₁ : ∃ c : ℂ,
      (infWitnessOp ^ N₁) (lp.single 2 j (1 : ℂ)) =
        c • lp.single 2 (2 * infBlockStart (m + 1)) (1 : ℂ) := by
    have hstep_gen : ∀ (k : ℕ) (u : lp (fun _ : ℕ ↦ ℂ) 2),
        (∃ a b : ℂ, u = a • lp.single 2 (2 * k) (1 : ℂ) + b • lp.single 2 (2 * k + 1) (1 : ℂ)) →
        ∃ a' b' : ℂ, infWitnessOp u =
          a' • lp.single 2 (2 * (k + 1)) (1 : ℂ) +
            b' • lp.single 2 (2 * (k + 1) + 1) (1 : ℂ) := by
      rintro k u ⟨a, b, rfl⟩
      rw [map_add, map_smul, map_smul, infWitnessOp_apply_single_even,
        infWitnessOp_apply_single_odd]
      refine ⟨a * Real.cos (infAngle k) - b * Real.sin (infAngle k),
        a * (if infIsBlockEnd k then 0 else Real.sin (infAngle k)) +
          b * (if infIsBlockEnd k then 0 else Real.cos (infAngle k)), ?_⟩
      split_ifs <;> module
    have hstep_end : ∀ (k : ℕ) (u : lp (fun _ : ℕ ↦ ℂ) 2), infIsBlockEnd k = true →
        (∃ a b : ℂ, u = a • lp.single 2 (2 * k) (1 : ℂ) + b • lp.single 2 (2 * k + 1) (1 : ℂ)) →
        ∃ a' : ℂ, infWitnessOp u = a' • lp.single 2 (2 * (k + 1)) (1 : ℂ) := by
      rintro k u hend ⟨a, b, rfl⟩
      rw [map_add, map_smul, map_smul, infWitnessOp_apply_single_even,
        infWitnessOp_apply_single_odd, hend]
      refine ⟨a * Real.cos (infAngle k) - b * Real.sin (infAngle k), ?_⟩
      simp only [↓reduceIte]; module
    have hbase : ∃ a b : ℂ, (lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) =
        a • lp.single 2 (2 * p) (1 : ℂ) + b • lp.single 2 (2 * p + 1) (1 : ℂ) := by
      rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hp : p = r := by dsimp only [p]; omega
        exact ⟨1, 0, by rw [hp, one_smul, zero_smul, add_zero, two_mul]⟩
      · have hp : p = r := by dsimp only [p]; omega
        exact ⟨0, 1, by rw [hp, zero_smul, one_smul, zero_add]⟩
    have hN₁_pos : 0 < N₁ := by dsimp only [N₁, m]; omega
    obtain ⟨N₁', hN₁'⟩ := Nat.exists_eq_succ_of_ne_zero hN₁_pos.ne'
    have hiter : ∀ t : ℕ, ∃ a b : ℂ,
        (infWitnessOp ^ t) (lp.single 2 j (1 : ℂ)) =
          a • lp.single 2 (2 * (p + t)) (1 : ℂ) + b • lp.single 2 (2 * (p + t) + 1) (1 : ℂ) := by
      intro t; induction t with
      | zero => simpa using hbase
      | succ t ih =>
        rw [pow_succ', mul_def, comp_apply, show p + (t + 1) = p + t + 1 by omega]
        exact hstep_gen (p + t) _ ih
    have hp_lt_m : p < infBlockStart (m + 1) := hp_lt
    have hsub : p + N₁' + 1 = infBlockStart (m + 1) := by dsimp only [N₁] at hN₁'; omega
    have hend_last : infIsBlockEnd (p + N₁') = true := by
      dsimp only [infIsBlockEnd]
      rw [decide_eq_true_eq,
        infBlockIdx_eq_of_bounds (m := m) (hp_le.trans (Nat.le_add_right p N₁')) (by omega)]
      omega
    rw [hN₁', pow_succ', mul_def, comp_apply]
    obtain ⟨a', ha'⟩ := hstep_end (p + N₁') _ hend_last (hiter N₁')
    rw [hsub] at ha'
    exact ⟨a', ha'⟩
  obtain ⟨c, hc⟩ := hpow_N₁
  let N₂ : ℕ := infBlockStart (m + 2) - infBlockStart (m + 1)
  refine ⟨N₁ + N₂, fun n hn ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show r + (N₁ + N₂) = r + N₂ + N₁ by omega, pow_add, pow_add, mul_def, mul_def, comp_apply,
    comp_apply, hc, map_smul, map_smul, infWitnessOp_block_annihilates (m + 1)]
  simp only [map_zero, smul_zero]

private theorem infWitnessOp_tendsto_zero (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun n : ℕ ↦ (infWitnessOp ^ n) f) atTop (𝓝 0) := by
  have hnorm_le : ‖infWitnessOp‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf_sum : HasSum (fun j : ℕ ↦ f j • lp.single 2 j (1 : ℂ)) f := by
    have hsingle : ∀ j : ℕ, f j • (lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) =
        lp.single 2 j (f j) := fun j ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one]
    simp_rw [hsingle]
    exact lp.hasSum_single (by simp) f
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hf_sum.tendsto_sum_nat (ε / 2) (by positivity)
  let f_head : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ j ∈ Finset.range N₀, f j • lp.single 2 j (1 : ℂ)
  have htail_norm : ‖f - f_head‖ < ε / 2 := by
    have hdist := hN₀ N₀ le_rfl; rwa [dist_comm, dist_eq_norm] at hdist
  choose Ns hNs using fun j (_ : j ∈ Finset.range N₀) ↦ infWitnessOp_single_eventually_zero j
  let N₁ : ℕ := (Finset.range N₀).sup fun j ↦ if hj : j ∈ Finset.range N₀ then Ns j hj else 0
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hhead_zero : (infWitnessOp ^ n) f_head = 0 := by
    dsimp only [f_head]; rw [map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : Ns j hj ≤ N₁ := by
      dsimp only [N₁]
      have hle := Finset.le_sup (f := fun i ↦ if hi : i ∈ Finset.range N₀ then Ns i hi else 0) hj
      simpa [hj] using hle
    rw [map_smul, hNs j hj n (hj_le.trans hn), smul_zero]
  rw [dist_zero_right]
  have hsplit : (infWitnessOp ^ n) f =
      (infWitnessOp ^ n) f_head + (infWitnessOp ^ n) (f - f_head) := by
    rw [← map_add, add_sub_cancel]
  rw [hsplit, hhead_zero, zero_add]
  exact ((norm_pow_apply_le hnorm_le n (f - f_head)).trans_lt htail_norm).trans (by linarith)

private theorem infAngle_sum_one_sub_cos_lt (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 - Real.cos (infAngle k)) < 1 / 2 := by
  let M : ℕ := infBlockIdx n + 1
  have hn_le : n ≤ infBlockStart M := (infBlockStart_le_and_lt n).2.le
  have hblock : ∀ m : ℕ,
      ∑ k ∈ Finset.Ico (infBlockStart m) (infBlockStart (m + 1)),
        (1 - Real.cos (infAngle k)) < 1 / ((2 : ℝ) ^ (m + 2)) := fun m ↦ by
    have hterm : ∀ k ∈ Finset.Ico (infBlockStart m) (infBlockStart (m + 1)),
        1 - Real.cos (infAngle k) < 1 / ((2 : ℝ) ^ (2 * m + 5)) := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      have hidx : infBlockIdx k = m := infBlockIdx_eq_of_bounds hk.1 hk.2
      have hα_pos : 0 < infAngle k := by dsimp only [infAngle]; positivity
      have hα_lt : infAngle k < 1 / ((2 : ℝ) ^ (m + 2)) := by
        dsimp only [infAngle]
        rw [hidx, show (2 : ℝ) ^ (m + 4) = 4 * (2 : ℝ) ^ (m + 2) by ring]
        calc Real.pi / (4 * (2 : ℝ) ^ (m + 2)) < 4 / (4 * (2 : ℝ) ^ (m + 2)) :=
              div_lt_div_of_pos_right Real.pi_lt_four (by positivity)
          _ = 1 / ((2 : ℝ) ^ (m + 2)) := by field_simp
      have h1cos : 1 - Real.cos (infAngle k) = 2 * Real.sin (infAngle k / 2) ^ 2 := by
        have h := Real.cos_two_mul (infAngle k / 2)
        rw [show 2 * (infAngle k / 2) = infAngle k by ring] at h
        linarith [Real.cos_sq_add_sin_sq (infAngle k / 2)]
      have hsin_sq : Real.sin (infAngle k / 2) ^ 2 ≤ (infAngle k / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (infAngle k / 2)), ← sq_abs (infAngle k / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      have hsq_lt : (infAngle k) ^ 2 / 2 < 1 / ((2 : ℝ) ^ (2 * m + 5)) := by
        have h1 : (infAngle k) ^ 2 < (1 / ((2 : ℝ) ^ (m + 2))) ^ 2 :=
          pow_lt_pow_left₀ hα_lt hα_pos.le two_ne_zero
        calc (infAngle k) ^ 2 / 2 < (1 / ((2 : ℝ) ^ (m + 2))) ^ 2 / 2 := by linarith
          _ = 1 / ((2 : ℝ) ^ (2 * m + 5)) := by
            rw [div_pow, one_pow, ← pow_mul, show (m + 2) * 2 = 2 * m + 4 by ring, div_div,
              ← pow_succ]
      linarith
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
    have hcard : (Finset.Ico (infBlockStart m) (infBlockStart (m + 1))).card = 2 ^ (m + 3) := by
      rw [Nat.card_Ico]; dsimp only [infBlockStart]; omega
    have hnonempty : (Finset.Ico (infBlockStart m) (infBlockStart (m + 1))).Nonempty := by
      rw [Finset.nonempty_Ico]; dsimp only [infBlockStart]; omega
    calc ∑ k ∈ Finset.Ico (infBlockStart m) (infBlockStart (m + 1)),
            (1 - Real.cos (infAngle k))
        < ∑ _k ∈ Finset.Ico (infBlockStart m) (infBlockStart (m + 1)),
            (1 / ((2 : ℝ) ^ (2 * m + 5))) := Finset.sum_lt_sum_of_nonempty hnonempty hterm
      _ = (2 : ℝ) ^ (m + 3) * (1 / ((2 : ℝ) ^ (2 * m + 5))) := by simp [hcard]
      _ = 1 / ((2 : ℝ) ^ (m + 2)) := by
          rw [show 2 * m + 5 = (m + 3) + (m + 2) by omega, pow_add]
          field_simp; ring
  have hpart : ∀ L : ℕ,
      ∑ k ∈ Finset.range (infBlockStart L), (1 - Real.cos (infAngle k)) =
        ∑ m ∈ Finset.range L,
          ∑ k ∈ Finset.Ico (infBlockStart m) (infBlockStart (m + 1)),
            (1 - Real.cos (infAngle k)) := fun L ↦ by
    induction L with
    | zero => simp [infBlockStart]
    | succ L ih =>
      rw [Finset.sum_range_succ, ← ih, Finset.range_eq_Ico, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) (infBlockStart_mono L)]
  have hgeom : ∀ L : ℕ, ∑ m ∈ Finset.range L, (1 / ((2 : ℝ) ^ (m + 2))) < 1 / 2 := fun L ↦ by
    have hsum : ∑ m ∈ Finset.range L, (1 / ((2 : ℝ) ^ (m + 2))) =
        (1 / 2) * (1 - (1 / 2 : ℝ) ^ L) := by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ, ih, one_div, inv_pow,
          show (2 : ℝ) ^ (L + 2) = 4 * (2 : ℝ) ^ L by ring]
        have h1 : (2⁻¹ : ℝ) ^ (L + 1) = (2 * (2 : ℝ) ^ L)⁻¹ := by
          rw [inv_pow, show (2 : ℝ) ^ (L + 1) = 2 * 2 ^ L by ring]
        rw [h1]; field_simp; ring
    rw [hsum]
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ L by positivity]
  calc ∑ k ∈ Finset.range n, (1 - Real.cos (infAngle k))
      ≤ ∑ k ∈ Finset.range (infBlockStart M), (1 - Real.cos (infAngle k)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn_le)
          fun k _ _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
    _ = ∑ m ∈ Finset.range M,
          ∑ k ∈ Finset.Ico (infBlockStart m) (infBlockStart (m + 1)),
            (1 - Real.cos (infAngle k)) := hpart M
    _ < ∑ m ∈ Finset.range M, (1 / ((2 : ℝ) ^ (m + 2))) :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
          fun m _ ↦ hblock m
    _ < 1 / 2 := hgeom M

private theorem prod_cos_infAngle_ge_half (n : ℕ) :
    (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.range n, Real.cos (infAngle k) := by
  have hweier : ∀ (a : ℕ → ℝ), (∀ k, 0 ≤ a k) → (∀ k, a k ≤ 1) → ∀ m : ℕ,
      1 - ∑ k ∈ Finset.range m, a k ≤ ∏ k ∈ Finset.range m, (1 - a k) := fun a ha0 ha1 m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have h2 := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (ha1 m))
      have h3 : 0 ≤ (∑ k ∈ Finset.range m, a k) * a m :=
        mul_nonneg (Finset.sum_nonneg fun k _ ↦ ha0 k) (ha0 m)
      linarith
  let a : ℕ → ℝ := fun k ↦ 1 - Real.cos (infAngle k)
  have ha0 : ∀ k : ℕ, 0 ≤ a k := fun k ↦ sub_nonneg.mpr (Real.cos_le_one _)
  have ha1 : ∀ k : ℕ, a k ≤ 1 := fun k ↦ by
    have hpos : 0 ≤ Real.cos (infAngle k) := Real.cos_nonneg_of_mem_Icc ⟨by
      have : 0 ≤ infAngle k := by dsimp only [infAngle]; positivity
      linarith [Real.pi_pos], by
      dsimp only [infAngle]
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (infBlockIdx k + 4) :=
        le_self_pow₀ (by norm_num) (by omega)
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hpow⟩
    dsimp only [a]; linarith
  have hw := hweier a ha0 ha1 n
  have hprod : ∏ k ∈ Finset.range n, (1 - a k) = ∏ k ∈ Finset.range n, Real.cos (infAngle k) :=
    Finset.prod_congr rfl fun k _ ↦ by dsimp only [a]; ring
  rw [hprod] at hw
  linarith [infAngle_sum_one_sub_cos_lt n]

end InfiniteDimWitness

/- Sharpness example for finite dimensionality of `K`: on `lp (fun _ : ℕ ↦ ℂ) 2`, there
exists a contraction `T` (`‖T‖ ≤ 1`) with `(T ^ n) f → 0` for all `f` and a closed
infinite-dimensional subspace `K` (`IsClosed (K : Set _)` and `¬ FiniteDimensional ℂ K`) such
that, for `Q := Kᗮ.starProjection`, neither `((Q ∘L T) ^ n) e₀` nor `((T ∘L Q) ^ n) e₀` converges
to `0`. -/
example :
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (0 : ℕ) (1 : ℂ)
    let K : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
      { carrier := {f | ∀ k : ℕ, f (2 * k) = 0}
        add_mem' := fun hf hg k ↦ by simp [hf k, hg k]
        zero_mem' := fun _ ↦ by simp
        smul_mem' := fun c _ hf k ↦ by simp [hf k] }
    let Q := Kᗮ.starProjection
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ‖T‖ ≤ 1 ∧
      (∀ f : lp (fun _ : ℕ ↦ ℂ) 2, Tendsto (fun n : ℕ ↦ (T ^ n) f) atTop (𝓝 0)) ∧
      IsClosed (K : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ¬ FiniteDimensional ℂ K ∧
      ¬ Tendsto (fun n : ℕ ↦ ((Q ∘L T) ^ n) e₀) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ ((T ∘L Q) ^ n) e₀) atTop (𝓝 0) := by
  intro e₀ K Q
  let T := infWitnessOp
  have hT_norm : ‖T‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hT_c0 := infWitnessOp_tendsto_zero
  have hK_closed : IsClosed (K : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    have hcarrier : (K : Set (lp (fun _ : ℕ ↦ ℂ) 2)) =
        ⋂ k : ℕ, (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f (2 * k)) ⁻¹' {0} := by
      ext f
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      rfl
    rw [hcarrier]
    refine isClosed_iInter fun k ↦ isClosed_singleton.preimage ?_
    let φ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ := innerSL ℂ (lp.single 2 (2 * k) (1 : ℂ))
    have hφ_eq : (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f (2 * k)) = φ := funext fun f ↦ by
      simp [φ, lp_single_inner_eq_apply]
    exact hφ_eq ▸ φ.continuous
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_inf : ¬ FiniteDimensional ℂ K := by
    intro hfin
    let d := Module.finrank ℂ K
    let v : Fin (d + 1) → K := fun i ↦ ⟨lp.single 2 (2 * (i : ℕ) + 1) (1 : ℂ), fun k ↦ by
      simp only [lp.single_apply, Pi.single_apply]; split_ifs with h <;> [omega; rfl]⟩
    have hv_orth : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]; intro i j
      change ⟪(v i : lp (fun _ : ℕ ↦ ℂ) 2), (v j : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ = if i = j then 1 else 0
      dsimp only [v]
      rw [lp_single_inner_eq_apply, lp.single_apply, Pi.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; ext; omega
      · exfalso; apply h1; omega
      · rfl
    have hle := hv_orth.linearIndependent.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle; omega
  have hQ_single_even : ∀ k : ℕ, Q (lp.single 2 (2 * k) (1 : ℂ)) = lp.single 2 (2 * k) (1 : ℂ) :=
    fun k ↦ Submodule.starProjection_eq_self_iff.mpr fun g hg ↦ by
      change ⟪g, lp.single 2 (2 * k) (1 : ℂ)⟫_ℂ = 0
      rw [lp.inner_single_right, hg k, inner_zero_left]
  have hQ_single_odd : ∀ k : ℕ, Q (lp.single 2 (2 * k + 1) (1 : ℂ)) = 0 := fun k ↦ by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    intro m; simp only [lp.single_apply, Pi.single_apply]; split_ifs with h <;> [omega; rfl]
  have hQT_pow : ∀ n : ℕ,
      ((Q ∘L T) ^ n) e₀ =
        ((∏ k ∈ Finset.range n, Real.cos (infAngle k) : ℝ) : ℂ) •
          lp.single 2 (2 * n) (1 : ℂ) := fun n ↦ by
    induction n with
    | zero => simp [e₀]
    | succ n ih =>
      rw [pow_succ', mul_def, comp_apply, ih, comp_apply, map_smul, map_smul]
      dsimp only [T]
      rw [infWitnessOp_apply_single_even, map_add, map_smul, map_smul, hQ_single_even,
        hQ_single_odd, smul_zero, add_zero, smul_smul, Finset.prod_range_succ, Complex.ofReal_mul]
  have hQT_norm : ∀ n : ℕ, (1 / 2 : ℝ) ≤ ‖((Q ∘L T) ^ n) e₀‖ := fun n ↦ by
    rw [hQT_pow n, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]
    exact (prod_cos_infAngle_ge_half n).trans (le_abs_self _)
  have hTQ_norm : ∀ n : ℕ, (1 / 2 : ℝ) ≤ ‖((T ∘L Q) ^ n) e₀‖ := fun n ↦ by
    cases n with
    | zero =>
      simp [e₀, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num
    | succ n =>
      have hQe₀ : Q e₀ = e₀ := hQ_single_even 0
      rw [comp_pow_succ_eq_comp_pow_comp, comp_apply, comp_apply, hQe₀, hQT_pow n, map_smul]
      dsimp only [T]
      rw [infWitnessOp_apply_single_even]
      let y : lp (fun _ : ℕ ↦ ℂ) 2 :=
        ((∏ k ∈ Finset.range n, Real.cos (infAngle k) : ℝ) : ℂ) •
          ((Real.cos (infAngle n) : ℂ) • lp.single 2 (2 * (n + 1)) (1 : ℂ) +
            (if infIsBlockEnd n then 0 else (Real.sin (infAngle n) : ℂ)) •
              lp.single 2 (2 * (n + 1) + 1) (1 : ℂ))
      have hcoord : y (2 * (n + 1)) =
          ((∏ k ∈ Finset.range (n + 1), Real.cos (infAngle k) : ℝ) : ℂ) := by
        dsimp only [y]
        simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          lp.single_apply, Pi.single_apply, ↓reduceIte,
          show 2 * (n + 1) ≠ 2 * (n + 1) + 1 by omega, mul_one, mul_zero, add_zero,
          Finset.prod_range_succ, Complex.ofReal_mul]
      have hle_norm : ‖y (2 * (n + 1))‖ ≤ ‖y‖ :=
        lp.norm_apply_le_norm (by norm_num) y (2 * (n + 1))
      rw [hcoord, Complex.norm_real, Real.norm_eq_abs] at hle_norm
      exact (prod_cos_infAngle_ge_half (n + 1)).trans ((le_abs_self _).trans hle_norm)
  refine ⟨T, hT_norm, hT_c0, hK_closed, hK_inf, ?_, ?_⟩
  · intro hlim
    have hnorm := hlim.norm; simp only [norm_zero] at hnorm
    linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm hQT_norm]
  · intro hlim
    have hnorm := hlim.norm; simp only [norm_zero] at hnorm
    linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm hTQ_norm]

end Witnesses

end PaperLib.ContinuousLinearMap
