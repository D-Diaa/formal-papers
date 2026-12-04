module

public import PaperLib.Optimization.RobustControl.Rellich.Global
public import PaperLib.Optimization.RobustControl.HInftyCertificate
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Gram Singular-Value Rellich Branches and Boyd–Balakrishnan Transfer Consequences

Application of Rellich's real-analytic Hermitian eigenvalue perturbation theorem to Gram matrices
`G(ω) = T(ω)ᴴ * T(ω)` of entrywise real-analytic transfer matrices
`T : ℝ → Matrix (Fin p) (Fin m) ℂ`:
existence of global nonnegative real-analytic Gram branches on `[a, b]` and `[0, +∞)`,
unconditional `C^2` peak regularity at local maxima of `ω ↦ ‖T ω‖`, global finiteness of
positive-norm non-analytic frequencies on `[0, +∞)` under regularity at infinity, and a `2 × 2`
transverse Hermitian crossing example with non-differentiable Euclidean operator norm.

## Main declarations

- `RobustControl.exists_gram_rellich_branches_at`,
  `RobustControl.exists_gram_rellich_branches_Icc`,
  `RobustControl.exists_gram_rellich_branches_Ici_zero`: nonnegative real-analytic Gram eigenvalue
  branches with `‖T ω‖ ^ 2 = max_i λ_i ω` derived directly from entrywise real-analytic `T`.
- `RobustControl.l2_opNorm_contDiffAt_two_of_isLocalMax`,
  `RobustControl.finite_not_analyticAt_l2_opNorm_Icc`,
  `RobustControl.finite_not_analyticAt_l2_opNorm_Ici_zero`: unconditional Boyd–Balakrishnan `C^2`
  peak regularity and finiteness of positive-norm non-analytic frequencies on `[a, b]` and
  `[0, +∞)`.
- `RobustControl.crossingHermitianMatrix`, `RobustControl.crossingHermitianMatrix_isHermitian`,
  `RobustControl.crossingHermitianMatrix_analytic`,
  `RobustControl.crossingHermitianMatrix_charpoly`,
  `RobustControl.crossingHermitianMatrix_l2_opNorm`,
  `RobustControl.not_differentiableAt_crossingHermitianMatrix_norm_zero`: explicit `2 × 2`
  transverse Hermitian crossing witness with entire branches `1 ± ω` and norm `1 + |ω|`
  non-differentiable at `0`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Polynomial Set
open scoped Matrix Matrix.Norms.L2Operator Real Topology InnerProductSpace

namespace RobustControl

private lemma rayleigh_gram_bounds {p m : ℕ} [NeZero m] (M : Matrix (Fin p) (Fin m) ℂ)
    {μ : Fin m → ℝ}
    (hfac : ((Mᴴ * M).charpoly) = ∏ i, (X - C ((μ i : ℝ) : ℂ))) :
    (∀ i, 0 ≤ μ i) ∧ ‖M‖ ^ 2 = finMaxFun Finset.univ Finset.univ_nonempty (fun i _ ↦ μ i) 0 := by
  have hmem : ∀ i, 0 ≤ μ i ∧ μ i ≤ ‖M‖ ^ 2 := fun i ↦ by
    have hrt : ((Mᴴ * M).charpoly).IsRoot (μ i : ℂ) := by
      rw [hfac, IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨v, hv0, hmv⟩ := exists_nonzero_mulVec_of_charpoly_isRoot hrt
    let w : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 v
    have hw0 : w ≠ 0 := fun h ↦ hv0 (congr_arg WithLp.ofLp h)
    have hwpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    have hGw : (Mᴴ * M).toEuclideanLin w = (μ i : ℂ) • w := by
      apply WithLp.ofLp_injective 2
      simpa [w, Matrix.toLpLin_apply] using hmv
    have hinner :
        ⟪M.toEuclideanLin w, M.toEuclideanLin w⟫_ℂ = ⟪w, (Mᴴ * M).toEuclideanLin w⟫_ℂ := by
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one]
        using M.inner_toEuclideanLin_toEuclideanLin 1 w
    rw [hGw, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    have hreal : ‖M.toEuclideanLin w‖ ^ 2 = μ i * ‖w‖ ^ 2 := by
      exact_mod_cast (by simpa [mul_comm, Complex.ofReal_pow] using hinner :
        ((‖M.toEuclideanLin w‖ ^ 2 : ℝ) : ℂ) = ((μ i * ‖w‖ ^ 2 : ℝ) : ℂ))
    have hnorm_le : ‖M.toEuclideanLin w‖ ≤ ‖M‖ * ‖w‖ := M.l2_opNorm_mulVec w
    have hsq_le : ‖M.toEuclideanLin w‖ ^ 2 ≤ (‖M‖ * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    refine ⟨?_, ?_⟩
    · nlinarith [sq_nonneg ‖M.toEuclideanLin w‖]
    · rw [hreal, mul_pow] at hsq_le
      nlinarith
  refine ⟨fun i ↦ (hmem i).1, le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ (hmem i).2)⟩
  obtain ⟨v, hv1, heig, -⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self M
  have hv0 : v.ofLp ≠ 0 := fun h ↦ by
    have : v = 0 := WithLp.ofLp_injective 2 h
    simp [this] at hv1
  have hmulvec : (Matrix.scalar (Fin m) ((‖M‖ ^ 2 : ℝ) : ℂ) - (Mᴴ * M)).mulVec v.ofLp = 0 := by
    have h1 := congr_arg WithLp.ofLp heig
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_smul] at h1
    rw [Matrix.sub_mulVec]
    ext i
    have hi := congrFun h1 i
    simp [Matrix.scalar_apply, hi]
  have hdet : ((Mᴴ * M).charpoly).eval ((‖M‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [Matrix.eval_charpoly]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v.ofLp, hv0, hmulvec⟩
  rw [hfac, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hdet
  obtain ⟨i₀, _, hi₀⟩ := hdet
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero, Complex.ofReal_inj] at hi₀
  rw [hi₀]
  exact Finset.le_sup' (fun i ↦ μ i) (Finset.mem_univ i₀)

/-- **Local Gram Rellich Branches**: for any `p × m` transfer matrix `T` (`m ≠ 0`) entrywise
real-analytic at `ω₀`, there exist `δ > 0` and nonnegative real-analytic branches `λ_i` on
`(ω₀ - δ, ω₀ + δ)` with `‖T ω‖ ^ 2 = max_i λ_i ω`. -/
theorem exists_gram_rellich_branches_at {p m : ℕ} [NeZero m]
    {T : ℝ → Matrix (Fin p) (Fin m) ℂ} {ω₀ : ℝ}
    (hT : ∀ i j, AnalyticAt ℝ (fun ω ↦ T ω i j) ω₀) :
    ∃ δ, 0 < δ ∧ ∃ lam : Fin m → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) (Ioo (ω₀ - δ) (ω₀ + δ))) ∧
      (∀ ω ∈ Ioo (ω₀ - δ) (ω₀ + δ), ∀ i, 0 ≤ lam i ω) ∧
      ∀ ω ∈ Ioo (ω₀ - δ) (ω₀ + δ),
        ‖T ω‖ ^ 2 = finMaxFun Finset.univ Finset.univ_nonempty lam ω := by
  let G : ℝ → Matrix (Fin m) (Fin m) ℂ := fun ω ↦ (T ω)ᴴ * T ω
  have hGana : ∀ i j, AnalyticAt ℝ (fun ω ↦ G ω i j) ω₀ := fun i j ↦ by
    have heq : (fun ω ↦ G ω i j) =
        fun ω ↦ ∑ k : Fin p, Complex.conjCLE (T ω k i) * T ω k j := by
      ext ω; simp [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq]
    exact Finset.analyticAt_fun_sum _ fun k _ ↦
      ((Complex.conjCLE.analyticAt _).comp (hT k i)).mul (hT k j)
  obtain ⟨δ, hδ, lam, hana, hfac⟩ :=
    exists_analyticOnNhd_charpoly_eq_prod_of_isHermitian hGana
      (Filter.Eventually.of_forall fun ω ↦ Matrix.isHermitian_conjTranspose_mul_self (T ω))
  refine ⟨δ, hδ, lam, hana, fun ω hω i ↦ (rayleigh_gram_bounds (T ω) (hfac ω hω)).1 i,
    fun ω hω ↦ (rayleigh_gram_bounds (T ω) (hfac ω hω)).2⟩

/-- **Gram Rellich Branches on `[a, b]`**: for `m ≠ 0` and `T` entrywise real-analytic on an open
neighborhood `U ⊇ [a, b]`, yields an open neighborhood `V ⊆ U` of `[a, b]` and global
real-analytic Gram branches `λ_i` with `0 ≤ λ_i ω` and `‖T ω‖ ^ 2 = max_i λ_i ω` on `V`. -/
theorem exists_gram_rellich_branches_Icc {p m : ℕ} [NeZero m]
    {T : ℝ → Matrix (Fin p) (Fin m) ℂ} {U : Set ℝ} {a b : ℝ}
    (hab : a ≤ b) (hUo : IsOpen U) (hU : Icc a b ⊆ U)
    (hT : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ T ω i j) U) :
    ∃ V : Set ℝ, IsOpen V ∧ Icc a b ⊆ V ∧ V ⊆ U ∧ ∃ lam : Fin m → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) V) ∧
      (∀ ω ∈ V, ∀ i, 0 ≤ lam i ω) ∧
      ∀ ω ∈ V, ‖T ω‖ ^ 2 = finMaxFun Finset.univ Finset.univ_nonempty lam ω := by
  let G : ℝ → Matrix (Fin m) (Fin m) ℂ := fun ω ↦ (T ω)ᴴ * T ω
  have hGana : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ G ω i j) U := fun i j ω hω ↦ by
    have heq : (fun t ↦ G t i j) =
        fun t ↦ ∑ k : Fin p, Complex.conjCLE (T t k i) * T t k j := by
      ext t; simp [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq]
    exact Finset.analyticAt_fun_sum _ fun k _ ↦
      ((Complex.conjCLE.analyticAt _).comp (hT k i ω hω)).mul (hT k j ω hω)
  obtain ⟨V, hVo, hIV, hVU, lam, hana, hfac⟩ :=
    exists_analyticOnNhd_charpoly_eq_prod_Icc_nhd hab hUo hU hGana
      fun ω _ ↦ Matrix.isHermitian_conjTranspose_mul_self (T ω)
  exact ⟨V, hVo, hIV, hVU, lam, hana,
    fun ω hω i ↦ (rayleigh_gram_bounds (T ω) (hfac ω hω)).1 i,
    fun ω hω ↦ (rayleigh_gram_bounds (T ω) (hfac ω hω)).2⟩

/-- **Global Gram Rellich Branches on `[0, +∞)`** (`\label{cor:rc-gram-singular-branches}(1)`):
for `m ≠ 0` and `T` entrywise real-analytic on an open neighborhood `U` of `[0, +∞)`, there exist
real-analytic branches `λ_1, …, λ_m` on an open neighborhood `V ⊆ U` of `[0, +∞)` satisfying
`0 ≤ λ_i ω` and `‖T ω‖ ^ 2 = max_i λ_i ω` for all `ω ≥ 0`. -/
theorem exists_gram_rellich_branches_Ici_zero {p m : ℕ} [NeZero m]
    {T : ℝ → Matrix (Fin p) (Fin m) ℂ} {U : Set ℝ}
    (hUo : IsOpen U) (hUIci : Ici (0 : ℝ) ⊆ U)
    (hT : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ T ω i j) U) :
    ∃ V : Set ℝ, IsOpen V ∧ Ici (0 : ℝ) ⊆ V ∧ V ⊆ U ∧ ∃ lam : Fin m → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) V) ∧
      (∀ ω ∈ Ici (0 : ℝ), ∀ i, 0 ≤ lam i ω) ∧
      ∀ ω ∈ Ici (0 : ℝ), ‖T ω‖ ^ 2 = finMaxFun Finset.univ Finset.univ_nonempty lam ω := by
  let G : ℝ → Matrix (Fin m) (Fin m) ℂ := fun ω ↦ (T ω)ᴴ * T ω
  have hGana : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ G ω i j) U := fun i j ω hω ↦ by
    have heq : (fun t ↦ G t i j) =
        fun t ↦ ∑ k : Fin p, Complex.conjCLE (T t k i) * T t k j := by
      ext t; simp [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq]
    exact Finset.analyticAt_fun_sum _ fun k _ ↦
      ((Complex.conjCLE.analyticAt _).comp (hT k i ω hω)).mul (hT k j ω hω)
  obtain ⟨V, hVo, hIV, hVU, lam, hana, hfac⟩ :=
    exists_analyticOnNhd_charpoly_eq_prod_Ici_zero hUo hUIci hGana
      (fun ω _ ↦ Matrix.isHermitian_conjTranspose_mul_self (T ω))
  exact ⟨V, hVo, hIV, hVU, lam, hana,
    fun ω hω i ↦ (rayleigh_gram_bounds (T ω) (hfac ω hω)).1 i,
    fun ω hω ↦ (rayleigh_gram_bounds (T ω) (hfac ω hω)).2⟩

/-- **Unconditional Boyd–Balakrishnan Peak Regularity**
(`\label{thm:rc-boyd-balakrishnan-halfline}(2)`): if `T : ℝ → Matrix (Fin p) (Fin m) ℂ` is
entrywise real-analytic at `ω₀`, and `ω₀` is a local maximum of `ω ↦ ‖T ω‖` with `0 < ‖T ω₀‖`,
then `ω ↦ ‖T ω‖` is `C^2` on a neighborhood of `ω₀` and `deriv (fun t ↦ ‖T t‖) ω₀ = 0`. -/
theorem l2_opNorm_contDiffAt_two_of_isLocalMax {p m : ℕ}
    {T : ℝ → Matrix (Fin p) (Fin m) ℂ} {ω₀ : ℝ}
    (hT : ∀ i j, AnalyticAt ℝ (fun ω ↦ T ω i j) ω₀)
    (hmax : IsLocalMax (fun ω ↦ ‖T ω‖) ω₀) (hpos : 0 < ‖T ω₀‖) :
    (∀ᶠ ω in 𝓝 ω₀, ContDiffAt ℝ 2 (fun ω ↦ ‖T ω‖) ω) ∧ deriv (fun ω ↦ ‖T ω‖) ω₀ = 0 := by
  by_cases hm : m = 0
  · subst hm
    have h0 : ‖T ω₀‖ = 0 := by
      rw [Matrix.l2_opNorm_def]; exact norm_eq_zero.mpr (Subsingleton.elim _ _)
    exact False.elim (hpos.ne' h0)
  · have : NeZero m := ⟨hm⟩
    obtain ⟨δ, hδ, lam, hana, -, hsq⟩ := exists_gram_rellich_branches_at hT
    have heq_norm : (fun ω ↦ ‖T ω‖) =ᶠ[𝓝 ω₀]
        fun ω ↦ Real.sqrt (finMaxFun Finset.univ Finset.univ_nonempty lam ω) := by
      filter_upwards [Ioo_mem_nhds (by linarith : ω₀ - δ < ω₀) (by linarith : ω₀ < ω₀ + δ)]
        with ω hω
      rw [← hsq ω hω, Real.sqrt_sq (norm_nonneg _)]
    have hmax_sq : IsLocalMax (finMaxFun Finset.univ Finset.univ_nonempty lam) ω₀ := by
      filter_upwards [hmax, Ioo_mem_nhds (by linarith : ω₀ - δ < ω₀)
        (by linarith : ω₀ < ω₀ + δ)] with ω hω hIoo
      rw [← hsq ω hIoo, ← hsq ω₀ ⟨by linarith, by linarith⟩]
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    have hpos_sq : 0 < finMaxFun Finset.univ Finset.univ_nonempty lam ω₀ := by
      rw [← hsq ω₀ ⟨by linarith, by linarith⟩]; exact sq_pos_of_pos hpos
    have hcd : ContDiffAt ℝ 2 (fun ω ↦ ‖T ω‖) ω₀ :=
      (boydBalakrishnan_sqrt_contDiffAt_two Finset.univ_nonempty
        (fun i _ ↦ hana i ω₀ ⟨by linarith, by linarith⟩) hmax_sq hpos_sq).congr_of_eventuallyEq
        heq_norm
    exact ⟨hcd.eventually (by decide), IsLocalMax.deriv_eq_zero hmax⟩

/-- **Finiteness of Non-Analytic Frequencies on `[a, b]`**: for any transfer matrix `T` entrywise
real-analytic on an open neighborhood `U` of `[a, b]`, the positive-norm frequencies in `[a, b]` at
which `t ↦ ‖T t‖` fails to be real-analytic form a finite set. -/
theorem finite_not_analyticAt_l2_opNorm_Icc {p m : ℕ}
    {T : ℝ → Matrix (Fin p) (Fin m) ℂ} {U : Set ℝ} {a b : ℝ}
    (hUo : IsOpen U) (hU : Icc a b ⊆ U)
    (hT : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ T ω i j) U) :
    {ω ∈ Icc a b | 0 < ‖T ω‖ ∧ ¬ AnalyticAt ℝ (fun t ↦ ‖T t‖) ω}.Finite := by
  by_cases hab : a ≤ b
  · by_cases hm : m = 0
    · subst hm
      have hempty : {ω ∈ Icc a b | 0 < ‖T ω‖ ∧ ¬ AnalyticAt ℝ (fun t ↦ ‖T t‖) ω} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hpos _
        have h0 : ‖T ω‖ = 0 := by
          rw [Matrix.l2_opNorm_def]; exact norm_eq_zero.mpr (Subsingleton.elim _ _)
        exact hpos.ne' h0
      rw [hempty]; exact Set.finite_empty
    · have : NeZero m := ⟨hm⟩
      obtain ⟨V, hVo, hIV, _, lam, hana, -, hsq⟩ :=
        exists_gram_rellich_branches_Icc hab hUo hU hT
      have hfin := finite_not_analyticAt_sqrt_finMaxFun (a := a) (b := b)
        Finset.univ_nonempty (f := lam) (fun i _ ω hω ↦ hana i ω (hIV hω))
      refine hfin.subset fun ω ⟨hωIcc, hpos, hnot⟩ ↦ ?_
      have hev : (fun t ↦ ‖T t‖) =ᶠ[𝓝 ω]
          fun t ↦ Real.sqrt (finMaxFun Finset.univ Finset.univ_nonempty lam t) := by
        filter_upwards [hVo.mem_nhds (hIV hωIcc)] with t ht
        rw [← hsq t ht, Real.sqrt_sq (norm_nonneg _)]
      refine ⟨hωIcc, ?_, fun han ↦ hnot (han.congr hev.symm)⟩
      rw [← hsq ω (hIV hωIcc)]; exact sq_pos_of_pos hpos
  · have : Icc a b = ∅ := Icc_eq_empty hab
    exact (Set.finite_empty.subset fun _ h ↦ by simpa [this] using h.1)

/-- **Global Finiteness of Nonsmooth Frequencies on `[0, +∞)`**
(`\label{thm:rc-boyd-balakrishnan-halfline}(3)`): if `T` is entrywise real-analytic on an open
neighborhood `U` of `[0, +∞)` and regular at infinity (`T(1/u) = T_\infty(u)` for small `u > 0`
with `T_\infty` entrywise real-analytic at `0`), then the positive-norm frequencies in `[0, +∞)` at
which `t ↦ ‖T t‖` fails to be real-analytic form a finite set. -/
theorem finite_not_analyticAt_l2_opNorm_Ici_zero {p m : ℕ}
    {T Tinf : ℝ → Matrix (Fin p) (Fin m) ℂ} {U : Set ℝ}
    (hUo : IsOpen U) (hUIci : Ici (0 : ℝ) ⊆ U)
    (hT : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ T ω i j) U)
    (hTinf : ∀ i j, AnalyticAt ℝ (fun u ↦ Tinf u i j) 0)
    (δ : ℝ) (hδ : 0 < δ) (hTinf_eq : ∀ u ∈ Ioo 0 δ, T (1 / u) = Tinf u) :
    {ω ∈ Ici (0 : ℝ) | 0 < ‖T ω‖ ∧ ¬ AnalyticAt ℝ (fun t ↦ ‖T t‖) ω}.Finite := by
  by_cases hm : m = 0
  · subst hm
    have hempty : {ω ∈ Ici (0 : ℝ) | 0 < ‖T ω‖ ∧ ¬ AnalyticAt ℝ (fun t ↦ ‖T t‖) ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hpos _
      have h0 : ‖T ω‖ = 0 := by
        rw [Matrix.l2_opNorm_def]; exact norm_eq_zero.mpr (Subsingleton.elim _ _)
      exact hpos.ne' h0
    rw [hempty]; exact Set.finite_empty
  · have : NeZero m := ⟨hm⟩
    obtain ⟨δ₁, hδ₁, μ, hμ_ana, -, hμ_sq⟩ := exists_gram_rellich_branches_at hTinf
    let δ₀ := min δ (δ₁ / 2)
    have hδ₀ : 0 < δ₀ := lt_min hδ (half_pos hδ₁)
    have hbad_fin : {u ∈ Icc 0 δ₀ |
        0 < finMaxFun Finset.univ Finset.univ_nonempty μ u ∧
        ¬ AnalyticAt ℝ
          (fun t ↦ Real.sqrt (finMaxFun Finset.univ Finset.univ_nonempty μ t)) u}.Finite :=
      finite_not_analyticAt_sqrt_finMaxFun Finset.univ_nonempty fun i _ u hu ↦
        hμ_ana i u ⟨by linarith [hu.1], by linarith [hu.2, min_le_right δ (δ₁ / 2)]⟩
    let Spos := {u ∈ Icc 0 δ₀ |
      0 < finMaxFun Finset.univ Finset.univ_nonempty μ u ∧
      ¬ AnalyticAt ℝ (fun t ↦ Real.sqrt (finMaxFun Finset.univ Finset.univ_nonempty μ t)) u} ∩ Ioi 0
    have hSpos_fin : Spos.Finite := hbad_fin.inter_of_left _
    obtain ⟨δ₂, hδ₂, hδ₂_le, hclean⟩ : ∃ δ₂, 0 < δ₂ ∧ δ₂ ≤ δ₀ ∧
        ∀ u ∈ Ioo 0 δ₂, 0 < ‖Tinf u‖ → AnalyticAt ℝ (fun v ↦ ‖Tinf v‖) u := by
      classical
      let F : Finset ℝ := hSpos_fin.toFinset
      obtain ⟨δ₂, hδ₂, hδ₂_le, hF_clean⟩ : ∃ δ₂, 0 < δ₂ ∧ δ₂ ≤ δ₀ ∧ ∀ u ∈ Ioo 0 δ₂, u ∉ F := by
        by_cases hne : F.Nonempty
        · let m₀ := F.min' hne
          have hm₀ : m₀ ∈ Spos := hSpos_fin.mem_toFinset.mp (F.min'_mem hne)
          exact ⟨min δ₀ m₀, lt_min hδ₀ hm₀.2, min_le_left _ _, fun u hu huF ↦ by
            have := F.min'_le u huF; linarith [hu.2, min_le_right δ₀ m₀]⟩
        · exact ⟨δ₀, hδ₀, le_rfl, fun u _ huF ↦ hne ⟨u, huF⟩⟩
      refine ⟨δ₂, hδ₂, hδ₂_le, fun u hu hpos ↦ ?_⟩
      have hu_Ioo1 : u ∈ Ioo (0 - δ₁) (0 + δ₁) :=
        ⟨by linarith [hu.1], by linarith [hu.2, hδ₂_le, min_le_right δ (δ₁ / 2)]⟩
      have hev_norm : (fun v ↦ ‖Tinf v‖) =ᶠ[𝓝 u]
          fun v ↦ Real.sqrt (finMaxFun Finset.univ Finset.univ_nonempty μ v) := by
        filter_upwards [Ioo_mem_nhds hu_Ioo1.1 hu_Ioo1.2] with v hv
        rw [← hμ_sq v hv, Real.sqrt_sq (norm_nonneg _)]
      have hsq_pos : 0 < finMaxFun Finset.univ Finset.univ_nonempty μ u := by
        rw [← hμ_sq u hu_Ioo1]; exact sq_pos_of_pos hpos
      have han_sqrt : AnalyticAt ℝ
          (fun t ↦ Real.sqrt (finMaxFun Finset.univ Finset.univ_nonempty μ t)) u := by
        by_contra hnot
        exact hF_clean u hu (hSpos_fin.mem_toFinset.mpr ⟨⟨⟨hu.1.le, hu.2.le.trans hδ₂_le⟩,
          hsq_pos, hnot⟩, hu.1⟩)
      exact han_sqrt.congr hev_norm.symm
    let Ω : ℝ := 1 / δ₂
    have hΩ : 0 < Ω := one_div_pos.mpr hδ₂
    refine (finite_not_analyticAt_l2_opNorm_Icc (a := 0) (b := Ω) hUo
      ((Icc_subset_Ici_self).trans hUIci) hT).subset fun ω ⟨hω0, hpos, hnot⟩ ↦ ?_
    refine ⟨⟨hω0, ?_⟩, hpos, hnot⟩
    by_contra hlt; push Not at hlt
    have hinv_mem : 1 / ω ∈ Ioo 0 δ₂ :=
      ⟨one_div_pos.mpr (hΩ.trans hlt),
        (one_div_lt_one_div_of_lt hΩ hlt).trans_eq (by simp [Ω])⟩
    have hinv_pos : 0 < ‖Tinf (1 / ω)‖ := by
      rw [← hTinf_eq (1 / ω) ⟨hinv_mem.1, hinv_mem.2.trans_le (hδ₂_le.trans (min_le_left _ _))⟩,
        one_div_one_div]
      exact hpos
    have han_Tinf := hclean (1 / ω) hinv_mem hinv_pos
    have hev_T : (fun t ↦ ‖T t‖) =ᶠ[𝓝 ω] fun t ↦ ‖Tinf (1 / t)‖ := by
      filter_upwards [Ioi_mem_nhds hlt] with t ht
      have ht_mem : 1 / t ∈ Ioo 0 δ :=
        ⟨one_div_pos.mpr (hΩ.trans ht),
          ((one_div_lt_one_div_of_lt hΩ ht).trans_eq (by simp [Ω])).trans_le
            (hδ₂_le.trans (min_le_left _ _))⟩
      rw [← hTinf_eq (1 / t) ht_mem, one_div_one_div]
    have han_inv : AnalyticAt ℝ (fun t : ℝ ↦ 1 / t) ω :=
      analyticAt_const.div analyticAt_id (hΩ.trans hlt).ne'
    exact hnot ((han_Tinf.comp_of_eq han_inv rfl).congr hev_T.symm)

/-! ## Transverse Crossing Witness -/

/-- Canonical `2 × 2` transverse Hermitian crossing `ω ↦ [[1, ω], [ω, 1]]`
(`\label{ex:rc-rellich-crossing}`). -/
def crossingHermitianMatrix (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 1 else (ω : ℂ)

/-- Pointwise Hermiticity of `crossingHermitianMatrix`. -/
lemma crossingHermitianMatrix_isHermitian (ω : ℝ) :
    (crossingHermitianMatrix ω).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossingHermitianMatrix]

/-- Entire real-analyticity of each entry of `crossingHermitianMatrix`. -/
lemma crossingHermitianMatrix_analytic (i j : Fin 2) :
    AnalyticOnNhd ℝ (fun ω ↦ crossingHermitianMatrix ω i j) univ := fun ω _ ↦ by
  fin_cases i <;> fin_cases j <;> simp only [crossingHermitianMatrix, Matrix.of_apply]
  · exact analyticAt_const
  · exact Complex.ofRealCLM.analyticAt ω
  · exact Complex.ofRealCLM.analyticAt ω
  · exact analyticAt_const

/-- Exact entire factorization `det(X I₂ - A(ω)) = (X - (1 + ω))(X - (1 - ω))` for
`crossingHermitianMatrix`. -/
theorem crossingHermitianMatrix_charpoly (ω : ℝ) :
    (crossingHermitianMatrix ω).charpoly =
      (X - C ((1 + ω : ℝ) : ℂ)) * (X - C ((1 - ω : ℝ) : ℂ)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Matrix.charpoly_fin_two]
  simp only [crossingHermitianMatrix, Matrix.trace, Matrix.diag, Matrix.det_fin_two,
    Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ite_true, h01, h10, ite_false,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    map_add, map_sub, map_mul, map_one]
  ring

/-- Exact Euclidean operator norm `‖crossingHermitianMatrix ω‖ = 1 + |ω|` for all `ω : ℝ`. -/
theorem crossingHermitianMatrix_l2_opNorm (ω : ℝ) :
    ‖crossingHermitianMatrix ω‖ = 1 + |ω| := by
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 + ω else 1 - ω
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hv0 : v 0 = 1 + ω := by simp [v]
  have hv1 : v 1 = 1 - ω := by simp [v]
  have hfac : ((crossingHermitianMatrix ω)ᴴ * crossingHermitianMatrix ω).charpoly =
      ∏ i : Fin 2, (X - C ((v i ^ 2 : ℝ) : ℂ)) := by
    have hH := (crossingHermitianMatrix_isHermitian ω).eq
    rw [hH, ← pow_two, Matrix.charpoly_fin_two]
    simp only [sq, crossingHermitianMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace,
      Matrix.diag, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, ite_true, h01, h10, ite_false,
      Fin.prod_univ_two, v, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, map_mul, map_add, map_sub, map_one]
    ring
  have hgram := (rayleigh_gram_bounds (crossingHermitianMatrix ω) hfac).2
  have hmax : finMaxFun Finset.univ Finset.univ_nonempty (fun i _ ↦ v i ^ 2) 0 = (1 + |ω|) ^ 2 := by
    refine le_antisymm ((finMaxFun_le_iff Finset.univ_nonempty _ _ _).mpr fun i _ ↦ ?_) ?_
    · fin_cases i
      · change v 0 ^ 2 ≤ (1 + |ω|) ^ 2; rw [hv0]
        rcases le_total 0 ω with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h]; nlinarith
      · change v 1 ^ 2 ≤ (1 + |ω|) ^ 2; rw [hv1]
        rcases le_total 0 ω with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_nonpos h]; nlinarith
    · rcases le_total 0 ω with h | h
      · have h0 := le_finMaxFun Finset.univ_nonempty (fun i _ ↦ v i ^ 2)
          (Finset.mem_univ (0 : Fin 2)) 0
        rwa [hv0, ← abs_of_nonneg h] at h0
      · have h1 := le_finMaxFun Finset.univ_nonempty (fun i _ ↦ v i ^ 2)
          (Finset.mem_univ (1 : Fin 2)) 0
        rwa [hv1, show (1 - ω) ^ 2 = (1 + |ω|) ^ 2 by rw [abs_of_nonpos h]; ring] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (hgram.trans hmax)

/-- Sharpness witness (`\label{ex:rc-rellich-crossing}`): `ω ↦ ‖crossingHermitianMatrix ω‖` is
not differentiable at the non-maximizing crossing `ω = 0`. -/
theorem not_differentiableAt_crossingHermitianMatrix_norm_zero :
    ¬ DifferentiableAt ℝ (fun ω ↦ ‖crossingHermitianMatrix ω‖) 0 := by
  intro hdiff
  have hdiff' : DifferentiableAt ℝ (fun ω : ℝ ↦ 1 + |ω|) 0 := by
    simpa only [crossingHermitianMatrix_l2_opNorm] using hdiff
  have hdiff_abs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    simpa using hdiff'.sub (differentiableAt_const (1 : ℝ))
  exact not_differentiableAt_abs_zero hdiff_abs

end RobustControl
end
