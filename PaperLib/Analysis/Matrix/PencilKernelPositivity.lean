module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import PaperLib.Analysis.Matrix.PencilPickMeasure
import PaperLib.Analysis.Matrix.ResolventContour
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Instances.Matrix

/-!
# Positivity of Even Derivatives of Hermitian Matrix Pencil Traces

For Hermitian matrices `X, Y : Matrix ι ι ℂ`, combining the Pick-function positivity of resolvent
contour moments (`PaperLib.Matrix.re_circleIntegral_resolvent_pow_nonneg`) with contour projection,
integration by parts, and Neumann expansion yields nonnegativity of the `(2k)`-th derivative at
`t = 0` of `t ↦ Re tr((X + t • Y)_+^(2k - 1))` when `X` is invertible. Applying this result to a
`2 × 2` Hermitian block dilation removes the invertibility hypothesis and gives nonnegativity of
the `(2k)`-th derivative at `t = 0` of `t ↦ Re tr(((X + t • Y - u • 1)^2 + ε^2 • 1)^(k - 1/2))`.

## Main results

* `PaperLib.Matrix.re_iteratedDeriv_even_trace_cfc_posPart_pow_nonneg`: nonnegativity of the
  `(2k)`-th derivative at `t = 0` of `Re tr(cfc (fun x ↦ (max x 0) ^ (2 * k - 1)) (X + t • Y))`
  for invertible Hermitian `X` and Hermitian `Y`.
* `PaperLib.Matrix.re_iteratedDeriv_even_trace_cfc_sq_add_rpow_nonneg`: nonnegativity of the
  `(2k)`-th derivative at `t = 0` of
  `Re tr(cfc (fun x ↦ ((x - u) ^ 2 + ε ^ 2) ^ (k - 1 / 2)) (X + t • Y))`
  for Hermitian `X, Y`, `u : ℝ`, and `ε > 0`.

## References

* O. Heinävaara, *Tracial joint spectral measures*, *Invent. Math.* 239(2) (2025), 505–526,
  DOI:10.1007/s00222-024-01311-0.
-/

public section

noncomputable section

open scoped Matrix ComplexConjugate Real
open Complex Filter Matrix MeasureTheory Metric PaperLib Polynomial Set Topology

namespace PaperLib.Matrix

private lemma real_smul_eq_complex_smul {ι : Type*} (t : ℝ) (Y : Matrix ι ι ℂ) :
    t • Y = (t : ℂ) • Y := by
  ext i j
  simp [Complex.real_smul]

private lemma isHermitian_add_real_smul {ι : Type*} {X Y : Matrix ι ι ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (t : ℝ) :
    (X + t • Y).IsHermitian := by
  rw [real_smul_eq_complex_smul, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq, hY.eq]

private def blockDilation {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℂ) (u ε : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks (H - (u : ℂ) • 1) ((ε : ℂ) • 1) ((ε : ℂ) • 1) (-(H - (u : ℂ) • 1))

private lemma isHermitian_blockDilation {ι : Type*} [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (u ε : ℝ) :
    (blockDilation H u ε).IsHermitian := by
  rw [blockDilation, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal, hH.eq]

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma iteratedDeriv_zero_of_hasSum_ball
    {g : ℝ → ℝ} {c : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hg : ∀ t ∈ Metric.ball (0 : ℝ) R, HasSum (fun n : ℕ ↦ t ^ n * c n) (g t)) (n : ℕ) :
    iteratedDeriv n g 0 = (n.factorial : ℝ) * c n := by
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hr_le : ENNReal.ofReal R ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr_lt ↦ ?_
    induction r with
    | top => exact absurd hr_lt (not_lt_of_ge le_top)
    | coe r =>
      have hrR : (r : ℝ) < R := by
        simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal hR.le] using
          ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hr_lt
      have hsum := hg (r : ℝ) (by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg r.coe_nonneg]; exact hrR)
      have hnorm0 : Tendsto (fun m : ℕ ↦ ‖(r : ℝ) ^ m * c m‖) atTop (𝓝 0) := by
        simpa using hsum.summable.tendsto_atTop_zero.norm
      refine p.le_radius_of_tendsto (hnorm0.congr fun m ↦ ?_)
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Real.norm_of_nonneg r.coe_nonneg, mul_comm]
  have hp : HasFPowerSeriesOnBall g p 0 (ENNReal.ofReal R) := by
    refine ⟨hr_le, ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
    rw [zero_add]
    refine (hg y (by
      simpa [Metric.mem_eball, Metric.mem_ball, edist_dist,
        ENNReal.ofReal_lt_ofReal_iff hR] using hy)).congr_fun
      fun m ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hfac := hp.factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul] at hfac
  rw [iteratedDeriv_eq_iteratedFDeriv]
  exact hfac.symm

private lemma det_fromBlocks_diagonal_of_ne_zero
    {a b c d : ι → ℂ} (ha : ∀ i, a i ≠ 0) :
    (Matrix.fromBlocks (Matrix.diagonal a) (Matrix.diagonal b)
      (Matrix.diagonal c) (Matrix.diagonal d)).det =
    ∏ i : ι, (a i * d i - b i * c i) := by
  have hmulL : Matrix.diagonal (fun i ↦ (a i)⁻¹) * Matrix.diagonal a = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, ha, Matrix.one_apply]
  have hmulR : Matrix.diagonal a * Matrix.diagonal (fun i ↦ (a i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, ha, Matrix.one_apply]
  let _ : Invertible (Matrix.diagonal a) :=
    Invertible.mk (Matrix.diagonal (fun i ↦ (a i)⁻¹)) hmulL hmulR
  have hinv : ⅟(Matrix.diagonal a) = Matrix.diagonal (fun i ↦ (a i)⁻¹) := rfl
  rw [Matrix.det_fromBlocks₁₁, hinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    show Matrix.diagonal d - Matrix.diagonal (fun i ↦ c i * (a i)⁻¹ * b i) =
      Matrix.diagonal (fun i ↦ d i - c i * (a i)⁻¹ * b i) by
      ext i j; by_cases hij : i = j <;> simp [hij],
    Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hai := ha i
  field_simp [hai]

private lemma det_fromBlocks_diagonal (a b c d : ι → ℂ) :
    (Matrix.fromBlocks (Matrix.diagonal a) (Matrix.diagonal b)
      (Matrix.diagonal c) (Matrix.diagonal d)).det =
    ∏ i : ι, (a i * d i - b i * c i) := by
  set F : ℂ → ℂ := fun t ↦
    (Matrix.fromBlocks (Matrix.diagonal (fun i ↦ a i + t)) (Matrix.diagonal b)
      (Matrix.diagonal c) (Matrix.diagonal d)).det
  set G : ℂ → ℂ := fun t ↦ ∏ i : ι, ((a i + t) * d i - b i * c i)
  have hF_cont : Continuous F := by
    refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun s ↦ ?_)
    cases r with
    | inl i =>
      cases s with
      | inl j =>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
        split_ifs
        · exact continuous_const.add continuous_id
        · exact continuous_const
      | inr j =>
        simp only [Matrix.fromBlocks_apply₁₂]
        exact continuous_const
    | inr i =>
      cases s with
      | inl j =>
        simp only [Matrix.fromBlocks_apply₂₁]
        exact continuous_const
      | inr j =>
        simp only [Matrix.fromBlocks_apply₂₂]
        exact continuous_const
  have hG_cont : Continuous G := by dsimp [G]; fun_prop
  have hEq : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F t = G t := by
    have hall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i : ι, a i + t ≠ 0 := by
      refine Filter.eventually_all.mpr fun i ↦ ?_
      by_cases hi : a i = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa [hi] using ht
      · exact nhdsWithin_le_nhds
          ((isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hi))
    filter_upwards [hall] with t ht
    exact det_fromBlocks_diagonal_of_ne_zero ht
  have hlimF : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) :=
    hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimG : Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 (G 0)) :=
    hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : F 0 = G 0 := tendsto_nhds_unique (hlimF.congr' hEq) hlimG
  simpa [F, G] using h0

private lemma charpoly_roots_blockDilation {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (blockDilation H u ε).charpoly.roots =
      Finset.univ.val.map (fun i ↦ (Real.sqrt ((hH.eigenvalues i - u) ^ 2 + ε ^ 2) : ℂ)) +
      Finset.univ.val.map (fun i ↦ (-(Real.sqrt ((hH.eigenvalues i - u) ^ 2 + ε ^ 2) : ℂ))) := by
  set r : ι → ℝ := fun i ↦ Real.sqrt ((hH.eigenvalues i - u) ^ 2 + ε ^ 2)
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hU_diag : Uᴴ * H * U = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    simp only [U, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU_mul, Matrix.one_mul, Matrix.mul_one]
    rfl
  set W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks U 0 0 U
  have hW_mul : Wᴴ * W = 1 := by
    simp [W, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hU_mul,
      Matrix.fromBlocks_one]
  have hW_det : Wᴴ.det * W.det = 1 := by
    rw [← Matrix.det_mul, hW_mul, Matrix.det_one]
  have hpoly : (blockDilation H u ε).charpoly =
      ((Finset.univ.val.map (fun i ↦ (r i : ℂ)) +
        Finset.univ.val.map (fun i ↦ (-(r i : ℂ)))).map (fun α ↦ X - C α)).prod := by
    apply Polynomial.funext
    intro ζ
    have hconj_det : (ζ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - blockDilation H u ε).det =
        (Wᴴ * (ζ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - blockDilation H u ε) * W).det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hW_det, one_mul]
    have hsub_blocks : ζ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - blockDilation H u ε =
        Matrix.fromBlocks
          (ζ • (1 : Matrix ι ι ℂ) - (H - (u : ℂ) • 1))
          (-(ε : ℂ) • (1 : Matrix ι ι ℂ))
          (-(ε : ℂ) • (1 : Matrix ι ι ℂ))
          (ζ • (1 : Matrix ι ι ℂ) + (H - (u : ℂ) • 1)) := by
      ext (i | i) (j | j) <;> simp [blockDilation, Matrix.one_apply]; ring
    have h11 : Uᴴ * (ζ • (1 : Matrix ι ι ℂ) - (H - (u : ℂ) • 1)) * U =
        Matrix.diagonal (fun i ↦ ζ - ((hH.eigenvalues i - u : ℝ) : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU_mul, hU_diag]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have h22 : Uᴴ * (ζ • (1 : Matrix ι ι ℂ) + (H - (u : ℂ) • 1)) * U =
        Matrix.diagonal (fun i ↦ ζ + ((hH.eigenvalues i - u : ℝ) : ℂ)) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU_mul, hU_diag]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have h12 : Uᴴ * (-(ε : ℂ) • (1 : Matrix ι ι ℂ)) * U =
        Matrix.diagonal (fun _ : ι ↦ -(ε : ℂ)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hconj_eq : Wᴴ * (ζ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - blockDilation H u ε) * W =
        Matrix.fromBlocks
          (Matrix.diagonal (fun i ↦ ζ - ((hH.eigenvalues i - u : ℝ) : ℂ)))
          (Matrix.diagonal (fun _ : ι ↦ -(ε : ℂ)))
          (Matrix.diagonal (fun _ : ι ↦ -(ε : ℂ)))
          (Matrix.diagonal (fun i ↦ ζ + ((hH.eigenvalues i - u : ℝ) : ℂ))) := by
      rw [hsub_blocks, show Wᴴ = Matrix.fromBlocks Uᴴ 0 0 Uᴴ by
        simp [W, Matrix.fromBlocks_conjTranspose],
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h11, h22, h12]
    rw [charpoly_eval_eq_det_smul_sub, hconj_det, hconj_eq, det_fromBlocks_diagonal,
      Multiset.map_add, Multiset.prod_add, Polynomial.eval_mul, Polynomial.eval_multiset_prod,
      Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_map,
      Multiset.map_map]
    change ∏ i : ι, _ = (Finset.univ.val.map _).prod * (Finset.univ.val.map _).prod
    rw [← Finset.prod_eq_multiset_prod, ← Finset.prod_eq_multiset_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hr_sq : ((r i : ℂ)) ^ 2 = ((hH.eigenvalues i - u : ℝ) : ℂ) ^ 2 + (ε : ℂ) ^ 2 := by
      have hreal : (r i) ^ 2 = (hH.eigenvalues i - u) ^ 2 + ε ^ 2 :=
        Real.sq_sqrt (by positivity)
      exact_mod_cast hreal
    simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination hr_sq
  rw [hpoly, Polynomial.roots_multiset_prod_X_sub_C]

end Helpers

/-- **Positivity of even derivatives of positive-part power traces for Hermitian pencils.**
For Hermitian matrices `X, Y : Matrix ι ι ℂ` with `IsUnit X.det` and any `k ≥ 1`, the `(2k)`-th
derivative at `t = 0` of `t ↦ Re tr(cfc (fun x ↦ (max x 0) ^ (2 * k - 1)) (X + t • Y))` is
nonnegative. -/
theorem re_iteratedDeriv_even_trace_cfc_posPart_pow_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hXdet : IsUnit X.det) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ iteratedDeriv (2 * k) (fun t : ℝ ↦
      Complex.re (cfc (fun x : ℝ ↦ (max x 0) ^ (2 * k - 1)) (X + t • Y)).trace) 0 := by
  classical
  have hX_eig_ne : ∀ i : ι, hX.eigenvalues i ≠ 0 := by
    intro i hi
    have h0_unit : IsUnit ((0 : ℂ) • (1 : Matrix ι ι ℂ) - X).det := by
      rw [zero_smul, zero_sub, Matrix.det_neg]
      exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))).mul hXdet
    have h0_not : (0 : ℂ) ∉ X.charpoly.roots :=
      (notMem_charpoly_roots_iff_isUnit_det X 0).mpr h0_unit
    apply h0_not
    rw [IsHermitian.charpoly_roots_eq_map_eigenvalues hX]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩
  set posIdx : Finset ι := Finset.univ.filter (fun i ↦ 0 < hX.eigenvalues i)
  set a : ℝ := if h : posIdx.Nonempty then (posIdx.inf' h hX.eigenvalues) / 2 else 1
  have ha_pos : 0 < a := by
    dsimp [a]
    split_ifs with h
    · linarith [(Finset.lt_inf'_iff h).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2]
    · exact zero_lt_one
  have ha_lt : ∀ i : ι, 0 < hX.eigenvalues i → a < hX.eigenvalues i := fun i hi ↦ by
    have hmem : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hne : posIdx.Nonempty := ⟨i, hmem⟩
    dsimp [a]
    simp only [hne, ↓reduceDIte]
    linarith [Finset.inf'_le hX.eigenvalues hmem]
  set b : ℝ := max a (if h : (Finset.univ : Finset ι).Nonempty then
    Finset.univ.sup' h hX.eigenvalues else 0) + 1
  have hab : a < b := by
    dsimp [b]; linarith [le_max_left a (if h : (Finset.univ : Finset ι).Nonempty
    then Finset.univ.sup' h hX.eigenvalues else 0)]
  have hb_gt : ∀ i : ι, hX.eigenvalues i < b := fun i ↦ by
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hle := Finset.le_sup' hX.eigenvalues (Finset.mem_univ i)
    dsimp [b]
    simp only [hne, ↓reduceDIte]
    linarith [le_max_right a (Finset.univ.sup' hne hX.eigenvalues)]
  set c₀ : ℝ := (a + b) / 2
  set r₀ : ℝ := (b - a) / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hpos : 0 < c₀ - r₀ := by dsimp [c₀, r₀]; linarith
  have hball_re : ∀ z ∈ Metric.closedBall (c₀ : ℂ) r₀, 0 < z.re := fun z hz ↦ by
    have hd : ‖z - (c₀ : ℂ)‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hre : |z.re - c₀| ≤ r₀ := by
      simpa using (Complex.abs_re_le_norm (z - (c₀ : ℂ))).trans hd
    linarith [(abs_le.mp hre).1]
  have heigs : ∀ i : ι, 0 < hX.eigenvalues i →
      (hX.eigenvalues i : ℂ) ∈ Metric.ball (c₀ : ℂ) r₀ := fun i hi ↦ by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]
    constructor <;> dsimp [c₀, r₀] <;> linarith [ha_lt i hi, hb_gt i]
  set U : Set ℂ := Metric.ball (c₀ : ℂ) r₀ ∪ {z : ℂ | z.re < 0}
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.union (isOpen_lt Complex.continuous_re continuous_const)
  have hX_roots_U : ∀ η ∈ X.charpoly.roots, η ∈ U := fun η hη ↦ by
    rw [IsHermitian.charpoly_roots_eq_map_eigenvalues hX] at hη
    rcases Multiset.mem_map.mp hη with ⟨i, _, rfl⟩
    rcases lt_or_gt_of_ne (hX_eig_ne i) with hneg | hpos_i
    · exact Or.inr (by simpa using hneg)
    · exact Or.inl (heigs i hpos_i)
  have havoid_U : ∀ {A : Matrix ι ι ℂ}, (∀ η ∈ A.charpoly.roots, η ∈ U) →
      ∀ η ∈ A.charpoly.roots, η ∉ Metric.sphere (c₀ : ℂ) r₀ := fun hU η hη hsph ↦
    (hU η hη).elim (fun hb ↦ (ne_of_lt (Metric.mem_ball.mp hb)) (Metric.mem_sphere.mp hsph))
      (fun (hn : η.re < 0) ↦ by linarith [hball_re η (Metric.sphere_subset_closedBall hsph)])
  have hunit : ∀ ζ ∈ Metric.sphere (c₀ : ℂ) r₀, IsUnit (ζ • (1 : Matrix ι ι ℂ) - X).det :=
    fun ζ hζ ↦ (notMem_charpoly_roots_iff_isUnit_det X ζ).mp fun hm ↦ havoid_U hX_roots_U ζ hm hζ
  obtain ⟨δ, hδ, hroots_pert⟩ := exists_ball_roots_subset_of_isOpen X Y hU_open hX_roots_U
  obtain ⟨ε, hε, _, hsum_C⟩ := exists_hasSum_circleIntegral_resolvent_trace X Y hr₀ hunit
    (f := fun z : ℂ ↦ z ^ (2 * k - 1)) (continuousOn_id.pow (2 * k - 1))
  set R : ℝ := min δ ε
  have hR : 0 < R := lt_min hδ hε
  set a_coeff : ℕ → ℂ := fun m ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z in C((c₀ : ℂ), r₀), z ^ (2 * k - 1) *
      ((((z • (1 : Matrix ι ι ℂ) - X)⁻¹ * Y) ^ m * (z • (1 : Matrix ι ι ℂ) - X)⁻¹).trace)
  set g : ℝ → ℝ := fun t ↦
    Complex.re (cfc (fun x : ℝ ↦ (max x 0) ^ (2 * k - 1)) (X + t • Y)).trace
  have hsum_R : ∀ t ∈ Metric.ball (0 : ℝ) R,
      HasSum (fun m : ℕ ↦ t ^ m * (a_coeff m).re) (g t) := fun t ht ↦ by
    have ht_norm : ‖(t : ℂ)‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using ht
    have ht_δ : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      simpa [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le ht_norm (min_le_left δ ε)
    have ht_ε : (t : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
      simpa [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le ht_norm (min_le_right δ ε)
    have hXt : (X + t • Y).IsHermitian := isHermitian_add_real_smul hX hY t
    have hroots_t : ∀ η ∈ (X + t • Y).charpoly.roots, η ∈ U := by
      rw [real_smul_eq_complex_smul]
      exact hroots_pert (t : ℂ) ht_δ
    have hci : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C((c₀ : ℂ), r₀), ζ ^ (2 * k - 1) *
          ((ζ • (1 : Matrix ι ι ℂ) - (X + (t : ℂ) • Y))⁻¹).trace =
        (cfc (fun x : ℝ ↦ (max x 0) ^ (2 * k - 1)) (X + t • Y)).trace := by
      have hf_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ ζ ^ (2 * k - 1))
          (Metric.closedBall (c₀ : ℂ) r₀) := differentiableOn_id.pow (2 * k - 1)
      rw [← real_smul_eq_complex_smul,
        circleIntegral_mul_trace_inv_smul_sub (X + t • Y) hr₀ (havoid_U hroots_t) hf_diff,
        IsHermitian.charpoly_roots_eq_map_eigenvalues hXt, hXt.trace_cfc]
      rw [Multiset.filter_map, Multiset.map_map]
      change ∑ i ∈ Finset.univ.filter (fun i ↦ (hXt.eigenvalues i : ℂ) ∈ Metric.ball (c₀ : ℂ) r₀),
          ((hXt.eigenvalues i : ℂ) ^ (2 * k - 1)) =
        ∑ i : ι, (((max (hXt.eigenvalues i) 0) ^ (2 * k - 1) : ℝ) : ℂ)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hmem
      · have hpos_i : 0 < hXt.eigenvalues i := by
          simpa using hball_re (hXt.eigenvalues i : ℂ) (Metric.ball_subset_closedBall hmem)
        rw [max_eq_left hpos_i.le, Complex.ofReal_pow]
      · have hmem_roots : (hXt.eigenvalues i : ℂ) ∈ (X + t • Y).charpoly.roots := by
          rw [IsHermitian.charpoly_roots_eq_map_eigenvalues hXt]
          exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have hneg_i : hXt.eigenvalues i < 0 := by
          simpa using (hroots_t _ hmem_roots).resolve_left hmem
        rw [max_eq_right hneg_i.le, zero_pow (by omega : 2 * k - 1 ≠ 0), Complex.ofReal_zero]
    have hre_sum := Complex.reCLM.hasSum (hsum_C (t : ℂ) ht_ε)
    rw [hci] at hre_sum
    refine hre_sum.congr_fun fun m ↦ ?_
    simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.re_ofReal_mul, a_coeff]
  have hderiv : iteratedDeriv (2 * k) g 0 = ((2 * k).factorial : ℝ) * (a_coeff (2 * k)).re :=
    iteratedDeriv_zero_of_hasSum_ball hR hsum_R (2 * k)
  have hibp := circleIntegral_pow_mul_trace_resolvent_ibp X Y hr₀ hunit
    (p := 2 * k - 1) (m := 2 * k)
  have hibp_scaled : ((2 * k : ℕ) : ℂ) * a_coeff (2 * k) =
      ((2 * k - 1 : ℕ) : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C((c₀ : ℂ), r₀), z ^ (2 * k - 2) *
          (((z • (1 : Matrix ι ι ℂ) - X)⁻¹ * Y) ^ (2 * k)).trace) := by
    have h1 := congrArg (fun z : ℂ ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ * z) hibp
    dsimp [a_coeff]
    have hsub : 2 * k - 1 - 1 = 2 * k - 2 := by omega
    rw [hsub] at h1
    linear_combination h1
  have hibp_re : ((2 * k : ℕ) : ℝ) * (a_coeff (2 * k)).re =
      ((2 * k - 1 : ℕ) : ℝ) * Complex.re ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C((c₀ : ℂ), r₀), z ^ (2 * k - 2) *
          (((z • (1 : Matrix ι ι ℂ) - X)⁻¹ * Y) ^ (2 * k)).trace) := by
    have h1 := congrArg Complex.re hibp_scaled
    simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using h1
  have hfac_eq : ((2 * k).factorial : ℝ) = ((2 * k - 1).factorial : ℝ) * ((2 * k : ℕ) : ℝ) := by
    have hnat : (2 * k).factorial = (2 * k) * (2 * k - 1).factorial := by
      have h := Nat.factorial_succ (2 * k - 1)
      rwa [show 2 * k - 1 + 1 = 2 * k by omega] at h
    rw [hnat, Nat.cast_mul, mul_comm]
  have hpick := re_circleIntegral_resolvent_pow_nonneg hX hY hXdet hr₀ hpos heigs hk
  change 0 ≤ iteratedDeriv (2 * k) g 0
  rw [hderiv, hfac_eq, mul_assoc, hibp_re]
  positivity

/-- **Positivity of even derivatives of regularized kernel traces for Hermitian pencils.**
For Hermitian matrices `X, Y : Matrix ι ι ℂ`, any real shift `u`, regularization `ε > 0`, and
integer `k ≥ 1`, the `(2k)`-th derivative at `t = 0` of
`t ↦ Re tr(cfc (fun x ↦ ((x - u) ^ 2 + ε ^ 2) ^ (k - 1 / 2)) (X + t • Y))` is nonnegative. -/
theorem re_iteratedDeriv_even_trace_cfc_sq_add_rpow_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (u : ℝ) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ iteratedDeriv (2 * k) (fun t : ℝ ↦
      Complex.re (cfc (fun x : ℝ ↦ ((x - u) ^ 2 + ε ^ 2) ^ ((k : ℝ) - 1 / 2))
        (X + t • Y)).trace) 0 := by
  set Xtilde : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := blockDilation X u ε
  set Ytilde : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Matrix.fromBlocks Y 0 0 (-Y)
  have hXtilde : Xtilde.IsHermitian := isHermitian_blockDilation hX u ε
  have hYtilde : Ytilde.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_neg, hY.eq]
  have hXtilde_det : IsUnit Xtilde.det := by
    have h0_not : (0 : ℂ) ∉ Xtilde.charpoly.roots := by
      rw [charpoly_roots_blockDilation hX u hε]
      intro hmem
      rcases Multiset.mem_add.mp hmem with h1 | h2
      · rcases Multiset.mem_map.mp h1 with ⟨i, _, hi⟩
        have hr_pos : 0 < Real.sqrt ((hX.eigenvalues i - u) ^ 2 + ε ^ 2) :=
          Real.sqrt_pos.mpr (by positivity)
        exact hr_pos.ne' (Complex.ofReal_eq_zero.mp hi)
      · rcases Multiset.mem_map.mp h2 with ⟨i, _, hi⟩
        have hr_pos : 0 < Real.sqrt ((hX.eigenvalues i - u) ^ 2 + ε ^ 2) :=
          Real.sqrt_pos.mpr (by positivity)
        exact hr_pos.ne' (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hi))
    have hneg_unit : IsUnit ((0 : ℂ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - Xtilde).det :=
      (notMem_charpoly_roots_iff_isUnit_det Xtilde 0).mp h0_not
    rw [zero_smul, zero_sub, Matrix.det_neg] at hneg_unit
    exact isUnit_of_mul_isUnit_right hneg_unit
  have hne : 2 * k - 1 ≠ 0 := by omega
  have hfun_eq : (fun t : ℝ ↦
      Complex.re (cfc (fun x : ℝ ↦ ((x - u) ^ 2 + ε ^ 2) ^ ((k : ℝ) - 1 / 2))
        (X + t • Y)).trace) =
      (fun t : ℝ ↦
        Complex.re (cfc (fun x : ℝ ↦ (max x 0) ^ (2 * k - 1)) (Xtilde + t • Ytilde)).trace) := by
    funext t
    have hXt : (X + t • Y).IsHermitian := isHermitian_add_real_smul hX hY t
    have hblock_eq : Xtilde + t • Ytilde = blockDilation (X + t • Y) u ε := by
      ext (i | i) (j | j) <;> simp [Xtilde, Ytilde, blockDilation, Complex.real_smul] <;> ring
    have hM_herm : (Xtilde + t • Ytilde).IsHermitian :=
      isHermitian_add_real_smul hXtilde hYtilde t
    have hroots : Finset.univ.val.map (fun j : ι ⊕ ι ↦ (hM_herm.eigenvalues j : ℂ)) =
        Finset.univ.val.map (fun i ↦
          (Real.sqrt ((hXt.eigenvalues i - u) ^ 2 + ε ^ 2) : ℂ)) +
        Finset.univ.val.map (fun i ↦
          (-(Real.sqrt ((hXt.eigenvalues i - u) ^ 2 + ε ^ 2) : ℂ))) := by
      rw [← IsHermitian.charpoly_roots_eq_map_eigenvalues hM_herm, hblock_eq]
      exact charpoly_roots_blockDilation hXt u hε
    have hsum_eq := congrArg (fun s : Multiset ℂ ↦
      (s.map (fun z : ℂ ↦ (max z.re 0) ^ (2 * k - 1))).sum) hroots
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map] at hsum_eq
    have hLHS : (Finset.univ.val.map ((fun z : ℂ ↦ (max z.re 0) ^ (2 * k - 1)) ∘
        fun j : ι ⊕ ι ↦ (hM_herm.eigenvalues j : ℂ))).sum =
        Complex.re (cfc (fun x : ℝ ↦ (max x 0) ^ (2 * k - 1)) (Xtilde + t • Ytilde)).trace := by
      rw [hM_herm.trace_cfc, Complex.re_sum]
      change ∑ j : ι ⊕ ι, _ = _
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (max (hM_herm.eigenvalues j : ℂ).re 0) ^ (2 * k - 1) =
        (((max (hM_herm.eigenvalues j) 0) ^ (2 * k - 1) : ℝ) : ℂ).re
      rw [Complex.ofReal_re, Complex.ofReal_re]
    have hRHS : (Finset.univ.val.map ((fun z : ℂ ↦ (max z.re 0) ^ (2 * k - 1)) ∘
        fun i : ι ↦ (Real.sqrt ((hXt.eigenvalues i - u) ^ 2 + ε ^ 2) : ℂ))).sum +
        (Finset.univ.val.map ((fun z : ℂ ↦ (max z.re 0) ^ (2 * k - 1)) ∘
        fun i : ι ↦ (-(Real.sqrt ((hXt.eigenvalues i - u) ^ 2 + ε ^ 2) : ℂ)))).sum =
        Complex.re (cfc (fun x : ℝ ↦ ((x - u) ^ 2 + ε ^ 2) ^ ((k : ℝ) - 1 / 2))
          (X + t • Y)).trace := by
      rw [hXt.trace_cfc, Complex.re_sum]
      change (∑ i : ι, _) + (∑ i : ι, _) = _
      have hzero : (∑ i : ι,
          (max (-(Real.sqrt ((hXt.eigenvalues i - u) ^ 2 + ε ^ 2) : ℂ)).re 0) ^ (2 * k - 1)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hr_nonneg : 0 ≤ Real.sqrt ((hXt.eigenvalues i - u) ^ 2 + ε ^ 2) :=
            Real.sqrt_nonneg _
          rw [Complex.neg_re, Complex.ofReal_re, max_eq_right (neg_nonpos.mpr hr_nonneg),
            zero_pow hne]
      rw [show (∑ i : ι, ((fun z : ℂ ↦ (max z.re 0) ^ (2 * k - 1)) ∘
          fun i : ι ↦ (-(Real.sqrt ((hXt.eigenvalues i - u) ^ 2 + ε ^ 2) : ℂ))) i) = 0 from hzero,
        add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      set s : ℝ := (hXt.eigenvalues i - u) ^ 2 + ε ^ 2
      have hs_pos : 0 < s := by positivity
      have hexp : (1 / 2 : ℝ) * ((2 * k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 / 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring
      change (max (Real.sqrt s : ℂ).re 0) ^ (2 * k - 1) = ((s ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ).re
      rw [Complex.ofReal_re, Complex.ofReal_re, max_eq_left (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le, hexp]
    rw [← hLHS, hsum_eq, hRHS]
  rw [hfun_eq]
  exact re_iteratedDeriv_even_trace_cfc_posPart_pow_nonneg hXtilde hYtilde hXtilde_det hk

end PaperLib.Matrix

end
