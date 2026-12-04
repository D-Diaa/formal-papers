module

public import PaperLib.Analysis.IntegralEquation.VolterraSeries.Defs
public import PaperLib.Analysis.IntegralEquation.VolterraSeries.ShiftedChebyshev

/-!
# Shifted-Chebyshev Universal Approximation of Quadratic Volterra Operators

This module establishes qualitative and quantitative uniform approximation of causal second-degree
quadratic convolution Volterra operators on `[0, T]` (`0 < T`) by finite separable shifted
first-kind Chebyshev expansions:

1. **Separable output factorization**: for any coefficient vector `c : Fin m → ℝ`, coefficient
   matrix `C : Fin m → Fin m → ℝ`, and continuous input `x : ℝ → ℝ`, `volterraConvQuad` applied to
   the univariate expansion `∑ i, c i * shiftedT T i` and bivariate tensor-product expansion
   `∑ i, ∑ j, C i j * shiftedT T i ⊗ shiftedT T j` reduces pointwise on `ℝ` to a linear combination
   and quadratic form in the `m` scalar channels `volterraConvLinear (shiftedT T i) x t`.
2. **Universal uniform approximation with symmetric second-order weights**: whenever `0 < T`,
   `x, y, K₁` are continuous on `ℝ`, `K₂` is jointly continuous on `ℝ × ℝ`, and
   `y t = volterraConvQuad K₁ K₂ x t` on `[0, T]`, for every tolerance `η > 0` there exists `M ≥ 1`
   such that every truncation order `m ≥ M` admits `c : Fin m → ℝ` and a symmetric matrix
   `C : Matrix (Fin m) (Fin m) ℝ` achieving `volterraQuadSupResidual T x y ... < η` (and `≤ η`);
   consequently, the infimum uniform residual over order-`m` shifted-Chebyshev models tends to `0`
   as `m → ∞`, whereas non-vanishing initial output `y 0 ≠ 0` forces a uniform positive residual
   floor across all orders `m`.
3. **Quantitative polynomial-error transfer for finite-rank separable kernels**: when `K₁` is
   approximated on `[0, T]` within `ε₁` by a polynomial of degree at most `m - 1` (`1 ≤ m`) and
   `K₂` agrees on `[0, T] × [0, T]` with a rank-`r` separable sum `∑ l : Fin r, g l s₁ * h l s₂`
   whose factors are bounded by `(Mg, Mh)` and approximated within `(εg, εh)` by polynomials of
   degree at most `m - 1`, symmetrizing the tensor-product Chebyshev matrix against
   `symmetrizeKernel K₂` yields symmetric `C` with uniform residual bounded by
   `T * Mx * ε₁ + T ^ 2 * Mx ^ 2 * (r * (Mg * εh + Mh * εg + εg * εh))` (vanishing identically
   when `K₁` and the separable factors of `K₂` are polynomials of degree `< m`).

## Main results

* `PaperLib.MeasureTheory.volterraConvQuad_sum_shiftedT_eq`
* `PaperLib.MeasureTheory.exists_shiftedT_volterraQuadSupResidual_lt`
* `PaperLib.MeasureTheory.exists_shiftedT_volterraQuadSupResidual_le`
* `PaperLib.MeasureTheory.exists_shiftedT_abs_sub_volterraConvLinear_le`
* `PaperLib.MeasureTheory.tendsto_ciInf_shiftedT_volterraQuadSupResidual_zero`
* `PaperLib.MeasureTheory.one_le_ciInf_shiftedT_volterraQuadSupResidual_one_add_id`
* `PaperLib.MeasureTheory.exists_shiftedT_volterraQuadSupResidual_le_of_sum_mul_poly_approx`
* `PaperLib.MeasureTheory.exists_shiftedT_volterraQuadSupResidual_le_of_mul_poly_approx`
* `PaperLib.MeasureTheory.exists_shiftedT_volterraQuadSupResidual_eq_zero_of_sum_mul_poly`

## References

* Stephen Boyd, L. O. Chua, C. A. Desoer, *Analytical Foundations of Volterra Series*, IMA Journal
  of Mathematical Control and Information 1(3), 243–282, 1984, DOI `10.1093/imamci/1.3.243`.
* R. J. P. de Figueiredo, *The Volterra and Wiener theories of nonlinear systems*, Proceedings of
  the IEEE 70(3), 316–317, 1982, DOI `10.1109/proc.1982.12307`.
* G. Palm, T. Poggio, *The Volterra Representation and the Wiener Expansion: Validity and
  Pitfalls*, SIAM Journal on Applied Mathematics 33(2), 195–216, 1977, DOI `10.1137/0133012`.
* A. H. Bhrawy, A. S. Alofi, *The operational matrix of fractional integration for shifted
  Chebyshev polynomials*, Applied Mathematics Letters 26(1), 25–31, 2013,
  DOI `10.1016/j.aml.2012.01.027`.
* Lloyd N. Trefethen, *Approximation Theory and Approximation Practice, Extended Edition*, SIAM,
  2019, DOI `10.1137/1.9781611975949`.
* Mourad E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, DOI `10.1017/cbo9781107325982`.
* Herbert Stahl, Vilmos Totik, *General Orthogonal Polynomials*, Cambridge University Press, 1992,
  DOI `10.1017/cbo9780511759420`.
-/

public section

open MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### 1. Continuity and Matrix-Symmetrization Helpers for Shifted-Chebyshev Kernels -/

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_shiftedT (T : ℝ) {m : ℕ} (c : Fin m → ℝ) :
    Continuous (fun s ↦ ∑ i : Fin m, c i * Polynomial.Chebyshev.shiftedT T i s) :=
  continuous_sum_finset _ fun i _ ↦
    continuous_const.mul (Polynomial.Chebyshev.continuous_shiftedT T i)

private lemma continuous_uncurry_sum_tensor_shiftedT (T : ℝ) {m : ℕ} (C : Fin m → Fin m → ℝ) :
    Continuous
      (fun s₁ s₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
        C i j * Polynomial.Chebyshev.shiftedT T i s₁ *
          Polynomial.Chebyshev.shiftedT T j s₂).uncurry :=
  continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun j _ ↦
    (continuous_const.mul ((Polynomial.Chebyshev.continuous_shiftedT T i).comp continuous_fst)).mul
      ((Polynomial.Chebyshev.continuous_shiftedT T j).comp continuous_snd)

private lemma isSymm_symmetrizeMatrix {m : ℕ} (C₀ : Fin m → Fin m → ℝ) :
    (Matrix.of fun i j ↦ (C₀ i j + C₀ j i) / 2).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [Matrix.of_apply, add_comm]

private lemma sum_symmetrizeMatrix_tensor_shiftedT_eq (T : ℝ) {m : ℕ} (C₀ : Fin m → Fin m → ℝ)
    (s₁ s₂ : ℝ) :
    (∑ i : Fin m, ∑ j : Fin m,
        (Matrix.of fun i' j' ↦ (C₀ i' j' + C₀ j' i') / 2) i j *
          Polynomial.Chebyshev.shiftedT T i s₁ * Polynomial.Chebyshev.shiftedT T j s₂) =
      symmetrizeKernel
        (fun u₁ u₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
          C₀ i j * Polynomial.Chebyshev.shiftedT T i u₁ *
            Polynomial.Chebyshev.shiftedT T j u₂) s₁ s₂ := by
  have hswap :
      (∑ i : Fin m, ∑ j : Fin m,
          C₀ j i * Polynomial.Chebyshev.shiftedT T i s₁ *
            Polynomial.Chebyshev.shiftedT T j s₂) =
        ∑ i : Fin m, ∑ j : Fin m,
          C₀ i j * Polynomial.Chebyshev.shiftedT T i s₂ *
            Polynomial.Chebyshev.shiftedT T j s₁ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsplit :
      (∑ i : Fin m, ∑ j : Fin m,
          ((C₀ i j + C₀ j i) / 2) *
            Polynomial.Chebyshev.shiftedT T i s₁ * Polynomial.Chebyshev.shiftedT T j s₂) =
        ((∑ i : Fin m, ∑ j : Fin m,
            C₀ i j * Polynomial.Chebyshev.shiftedT T i s₁ *
              Polynomial.Chebyshev.shiftedT T j s₂) +
          ∑ i : Fin m, ∑ j : Fin m,
            C₀ j i * Polynomial.Chebyshev.shiftedT T i s₁ *
              Polynomial.Chebyshev.shiftedT T j s₂) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp only [Matrix.of_apply]
  rw [hsplit, hswap, symmetrizeKernel_apply]

private lemma abs_symmetrizeKernel_sub_symm_tensor_shiftedT_le {T E : ℝ} {m : ℕ}
    {K₂ : ℝ → ℝ → ℝ} {C₀ : Fin m → Fin m → ℝ}
    (hC₀ : ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T,
      |K₂ s₁ s₂ - ∑ i : Fin m, ∑ j : Fin m,
        C₀ i j * Polynomial.Chebyshev.shiftedT T i s₁ *
          Polynomial.Chebyshev.shiftedT T j s₂| ≤ E)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc 0 T) (hs₂ : s₂ ∈ Set.Icc 0 T) :
    |symmetrizeKernel K₂ s₁ s₂ - ∑ i : Fin m, ∑ j : Fin m,
      (Matrix.of fun i' j' ↦ (C₀ i' j' + C₀ j' i') / 2) i j *
        Polynomial.Chebyshev.shiftedT T i s₁ * Polynomial.Chebyshev.shiftedT T j s₂| ≤ E := by
  let Φ : ℝ → ℝ → ℝ := fun u₁ u₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
    C₀ i j * Polynomial.Chebyshev.shiftedT T i u₁ * Polynomial.Chebyshev.shiftedT T j u₂
  rw [sum_symmetrizeMatrix_tensor_shiftedT_eq, symmetrizeKernel_apply, symmetrizeKernel_apply,
    show (K₂ s₁ s₂ + K₂ s₂ s₁) / 2 - (Φ s₁ s₂ + Φ s₂ s₁) / 2 =
      ((K₂ s₁ s₂ - Φ s₁ s₂) + (K₂ s₂ s₁ - Φ s₂ s₁)) / 2 by ring,
    abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have h1 : |K₂ s₁ s₂ - Φ s₁ s₂| ≤ E := hC₀ s₁ hs₁ s₂ hs₂
  have h2 : |K₂ s₂ s₁ - Φ s₂ s₁| ≤ E := hC₀ s₂ hs₂ s₁ hs₁
  linarith [abs_add_le (K₂ s₁ s₂ - Φ s₁ s₂) (K₂ s₂ s₁ - Φ s₂ s₁)]

/-! ### 2. Separable Output Formula and Universal Shifted-Chebyshev Volterra Approximation -/

/-- Pointwise separable factorization of `volterraConvQuad` for finite shifted-Chebyshev linear and
bivariate tensor-product kernels: for continuous `x`, the quadratic Volterra response reduces to a
linear combination and quadratic form in the `m` first-order channel outputs
`volterraConvLinear (shiftedT T i) x t`. -/
theorem volterraConvQuad_sum_shiftedT_eq (T : ℝ) {m : ℕ} (c : Fin m → ℝ)
    (C : Fin m → Fin m → ℝ) {x : ℝ → ℝ} (hx : Continuous x) (t : ℝ) :
    volterraConvQuad (fun s ↦ ∑ i : Fin m, c i * Polynomial.Chebyshev.shiftedT T i s)
      (fun s₁ s₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
        C i j * Polynomial.Chebyshev.shiftedT T i s₁ *
          Polynomial.Chebyshev.shiftedT T j s₂) x t =
      (∑ i : Fin m, c i * volterraConvLinear (Polynomial.Chebyshev.shiftedT T i) x t) +
        ∑ i : Fin m, ∑ j : Fin m,
          C i j * volterraConvLinear (Polynomial.Chebyshev.shiftedT T i) x t *
            volterraConvLinear (Polynomial.Chebyshev.shiftedT T j) x t := by
  rw [volterraConvQuad_apply,
    volterraConvLinear_sum_kernel Finset.univ
      (fun i s ↦ c i * Polynomial.Chebyshev.shiftedT T i s)
      (fun i _ ↦ continuous_const.mul (Polynomial.Chebyshev.continuous_shiftedT T i)) hx t,
    volterraConvBilinear_sum_mul_eq Finset.univ Finset.univ C
      (fun i ↦ Polynomial.Chebyshev.shiftedT T i)
      (fun j ↦ Polynomial.Chebyshev.shiftedT T j)
      (fun i _ ↦ Polynomial.Chebyshev.continuous_shiftedT T i)
      (fun j _ ↦ Polynomial.Chebyshev.continuous_shiftedT T j) hx t]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    volterraConvLinear_mul_kernel (c i) (Polynomial.Chebyshev.shiftedT T i) x t

/-- Universal strict shifted-Chebyshev approximation of causal quadratic Volterra operators on
`[0, T]` (`0 < T`): if `x, y, K₁` are continuous, `K₂` is jointly continuous, and
`y t = volterraConvQuad K₁ K₂ x t` for all `t ∈ [0, T]`, then for every `η > 0` there exists
`M ≥ 1` such that every truncation order `m ≥ M` admits coefficients `c : Fin m → ℝ` and a
symmetric matrix `C : Matrix (Fin m) (Fin m) ℝ` with uniform residual strictly below `η`. -/
theorem exists_shiftedT_volterraQuadSupResidual_lt {T : ℝ} (hT : 0 < T)
    {x y K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hy : Continuous y)
    (hK₁ : Continuous K₁) (hK₂ : Continuous K₂.uncurry)
    (hy_eq : ∀ t ∈ Set.Icc 0 T, y t = volterraConvQuad K₁ K₂ x t) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M, ∃ (c : Fin m → ℝ) (C : Matrix (Fin m) (Fin m) ℝ),
      C.IsSymm ∧
        volterraQuadSupResidual T x y
          (fun s ↦ ∑ i : Fin m, c i * Polynomial.Chebyshev.shiftedT T i s)
          (fun s₁ s₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
            C i j * Polynomial.Chebyshev.shiftedT T i s₁ *
              Polynomial.Chebyshev.shiftedT T j s₂) < η := by
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le) (continuous_abs.comp hx).continuousOn
  set Mx : ℝ := |x t_max|
  have hMx : 0 ≤ Mx := abs_nonneg (x t_max)
  have hx_le : ∀ s ∈ Set.Icc 0 T, |x s| ≤ Mx :=
    fun s hs ↦ isMaxOn_iff.mp ht_max s hs
  set D : ℝ := T * (Mx + 1) + T ^ 2 * (Mx + 1) ^ 2
  have hD_pos : 0 < D := by positivity
  set ε : ℝ := η / (2 * D)
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨M₁, hM₁_one, hM₁⟩ :=
    Polynomial.Chebyshev.exists_shiftedT_approx_of_continuousOn hT hK₁.continuousOn hε
  obtain ⟨M₂, _, hM₂⟩ :=
    Polynomial.Chebyshev.exists_tensor_shiftedT_approx_of_continuousOn hT hK₂.continuousOn hε
  refine ⟨max M₁ M₂, le_max_of_le_left hM₁_one, fun m hm ↦ ?_⟩
  obtain ⟨c, hc⟩ := hM₁ m ((le_max_left M₁ M₂).trans hm)
  obtain ⟨C₀, hC₀⟩ :=
    hM₂ m ((le_max_right M₁ M₂).trans hm) m ((le_max_right M₁ M₂).trans hm)
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ (C₀ i j + C₀ j i) / 2
  refine ⟨c, C, isSymm_symmetrizeMatrix C₀, ?_⟩
  have hres_le :
      volterraQuadSupResidual T x y
        (fun s ↦ ∑ i : Fin m, c i * Polynomial.Chebyshev.shiftedT T i s)
        (fun s₁ s₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
          C i j * Polynomial.Chebyshev.shiftedT T i s₁ *
            Polynomial.Chebyshev.shiftedT T j s₂) ≤
        T * Mx * ε + T ^ 2 * Mx ^ 2 * ε := by
    refine (volterraQuadSupResidual_le_iff hT.le hx hy (continuous_sum_shiftedT T c)
      (continuous_uncurry_sum_tensor_shiftedT T C)).mpr fun t ht ↦ ?_
    rw [hy_eq t ht, ← volterraConvQuad_symmetrizeKernel K₁ hK₂ hx t]
    exact abs_volterraConvQuad_sub_le hx hK₁ (continuous_sum_shiftedT T c)
      (continuous_uncurry_symmetrizeKernel hK₂) (continuous_uncurry_sum_tensor_shiftedT T C)
      hx_le (fun s hs ↦ (hc s hs).le)
      (fun s₁ hs₁ s₂ hs₂ ↦ abs_symmetrizeKernel_sub_symm_tensor_shiftedT_le
        (fun u₁ hu₁ u₂ hu₂ ↦ (hC₀ u₁ hu₁ u₂ hu₂).le) hs₁ hs₂) ht
  have hcoeff_le : T * Mx + T ^ 2 * Mx ^ 2 ≤ D := by
    have h1 : T * Mx ≤ T * (Mx + 1) := mul_le_mul_of_nonneg_left (by linarith) hT.le
    have h2 : Mx ^ 2 ≤ (Mx + 1) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have h3 : T ^ 2 * Mx ^ 2 ≤ T ^ 2 * (Mx + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg T)
    exact add_le_add h1 h3
  calc
    volterraQuadSupResidual T x y
        (fun s ↦ ∑ i : Fin m, c i * Polynomial.Chebyshev.shiftedT T i s)
        (fun s₁ s₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
          C i j * Polynomial.Chebyshev.shiftedT T i s₁ *
            Polynomial.Chebyshev.shiftedT T j s₂)
      ≤ T * Mx * ε + T ^ 2 * Mx ^ 2 * ε := hres_le
    _ = (T * Mx + T ^ 2 * Mx ^ 2) * ε := by ring
    _ ≤ D * ε := mul_le_mul_of_nonneg_right hcoeff_le hε.le
    _ = η / 2 := by
      dsimp only [ε]
      field_simp [hD_pos.ne']
    _ < η := by linarith

/-- Universal shifted-Chebyshev approximation of causal quadratic Volterra operators on `[0, T]`
(`0 < T`) in non-strict `≤ η` form: for every `η > 0`, there exists `M ≥ 1` such that every
truncation order `m ≥ M` admits `c : Fin m → ℝ` and symmetric `C : Matrix (Fin m) (Fin m) ℝ` with
uniform residual at most `η`. -/
theorem exists_shiftedT_volterraQuadSupResidual_le {T : ℝ} (hT : 0 < T)
    {x y K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hy : Continuous y)
    (hK₁ : Continuous K₁) (hK₂ : Continuous K₂.uncurry)
    (hy_eq : ∀ t ∈ Set.Icc 0 T, y t = volterraConvQuad K₁ K₂ x t) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M, ∃ (c : Fin m → ℝ) (C : Matrix (Fin m) (Fin m) ℝ),
      C.IsSymm ∧
        volterraQuadSupResidual T x y
          (fun s ↦ ∑ i : Fin m, c i * Polynomial.Chebyshev.shiftedT T i s)
          (fun s₁ s₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
            C i j * Polynomial.Chebyshev.shiftedT T i s₁ *
              Polynomial.Chebyshev.shiftedT T j s₂) ≤ η := by
  obtain ⟨M, hM₁, hM⟩ := exists_shiftedT_volterraQuadSupResidual_lt hT hx hy hK₁ hK₂ hy_eq hη
  refine ⟨M, hM₁, fun m hm ↦ ?_⟩
  obtain ⟨c, C, hCsym, hlt⟩ := hM m hm
  exact ⟨c, C, hCsym, hlt.le⟩

/-- Pointwise separable channel-output form of universal shifted-Chebyshev Volterra approximation on
`[0, T]` (`0 < T`): for every `η > 0`, all sufficiently large truncation orders `m ≥ M` admit
`c : Fin m → ℝ` and symmetric `C : Matrix (Fin m) (Fin m) ℝ` such that `y t` is uniformly within
`η` on `[0, T]` of the linear-plus-quadratic form in `volterraConvLinear (shiftedT T i) x t`. -/
theorem exists_shiftedT_abs_sub_volterraConvLinear_le {T : ℝ} (hT : 0 < T)
    {x y K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hy : Continuous y)
    (hK₁ : Continuous K₁) (hK₂ : Continuous K₂.uncurry)
    (hy_eq : ∀ t ∈ Set.Icc 0 T, y t = volterraConvQuad K₁ K₂ x t) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M, ∃ (c : Fin m → ℝ) (C : Matrix (Fin m) (Fin m) ℝ),
      C.IsSymm ∧ ∀ t ∈ Set.Icc 0 T,
        |y t -
          ((∑ i : Fin m, c i * volterraConvLinear (Polynomial.Chebyshev.shiftedT T i) x t) +
            ∑ i : Fin m, ∑ j : Fin m,
              C i j * volterraConvLinear (Polynomial.Chebyshev.shiftedT T i) x t *
                volterraConvLinear (Polynomial.Chebyshev.shiftedT T j) x t)| ≤ η := by
  obtain ⟨M, hM₁, hM⟩ := exists_shiftedT_volterraQuadSupResidual_le hT hx hy hK₁ hK₂ hy_eq hη
  refine ⟨M, hM₁, fun m hm ↦ ?_⟩
  obtain ⟨c, C, hCsym, hle⟩ := hM m hm
  refine ⟨c, C, hCsym, fun t ht ↦ ?_⟩
  rw [← volterraConvQuad_sum_shiftedT_eq T c C hx t]
  exact (volterraQuadSupResidual_le_iff hT.le hx hy (continuous_sum_shiftedT T c)
    (continuous_uncurry_sum_tensor_shiftedT T C)).mp hle t ht

/-- Asymptotic vanishing of the best uniform residual over order-`m` shifted-Chebyshev quadratic
Volterra models on `[0, T]` (`0 < T`) when `y` is generated on `[0, T]` by a continuous causal
quadratic Volterra operator `volterraConvQuad K₁ K₂ x`. -/
theorem tendsto_ciInf_shiftedT_volterraQuadSupResidual_zero {T : ℝ} (hT : 0 < T)
    {x y K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hy : Continuous y)
    (hK₁ : Continuous K₁) (hK₂ : Continuous K₂.uncurry)
    (hy_eq : ∀ t ∈ Set.Icc 0 T, y t = volterraConvQuad K₁ K₂ x t) :
    Filter.Tendsto
      (fun m : ℕ ↦ ⨅ p : (Fin m → ℝ) × (Fin m → Fin m → ℝ),
        volterraQuadSupResidual T x y
          (fun s ↦ ∑ i : Fin m, p.1 i * Polynomial.Chebyshev.shiftedT T i s)
          (fun s₁ s₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
            p.2 i j * Polynomial.Chebyshev.shiftedT T i s₁ *
              Polynomial.Chebyshev.shiftedT T j s₂))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨M, _, hM⟩ := exists_shiftedT_volterraQuadSupResidual_lt hT hx hy hK₁ hK₂ hy_eq hη
  refine ⟨M, fun m hm ↦ ?_⟩
  obtain ⟨c, C, _, hlt⟩ := hM m hm
  let F : (Fin m → ℝ) × (Fin m → Fin m → ℝ) → ℝ := fun p ↦
    volterraQuadSupResidual T x y
      (fun s ↦ ∑ i : Fin m, p.1 i * Polynomial.Chebyshev.shiftedT T i s)
      (fun s₁ s₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
        p.2 i j * Polynomial.Chebyshev.shiftedT T i s₁ *
          Polynomial.Chebyshev.shiftedT T j s₂)
  have hbdd : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact volterraQuadSupResidual_nonneg T x y _ _
  have hnonneg : 0 ≤ ⨅ p, F p :=
    le_ciInf fun p ↦ volterraQuadSupResidual_nonneg T x y _ _
  have hle : ⨅ p, F p ≤ F (c, C) := ciInf_le hbdd (c, C)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hle.trans_lt hlt

/-- Sharpness witness showing that the Volterra realizability hypothesis `hy_eq` cannot be omitted
from `tendsto_ciInf_shiftedT_volterraQuadSupResidual_zero`: for `y t = 1 + t` on `[0, 1]` and any
continuous input `x`, the infimum uniform residual over all order-`m` shifted-Chebyshev models is
at least `1` for every `m : ℕ`. -/
theorem one_le_ciInf_shiftedT_volterraQuadSupResidual_one_add_id {x : ℝ → ℝ} (hx : Continuous x)
    (m : ℕ) :
    1 ≤ ⨅ p : (Fin m → ℝ) × (Fin m → Fin m → ℝ),
      volterraQuadSupResidual 1 x (fun t ↦ 1 + t)
        (fun s ↦ ∑ i : Fin m, p.1 i * Polynomial.Chebyshev.shiftedT 1 i s)
        (fun s₁ s₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
          p.2 i j * Polynomial.Chebyshev.shiftedT 1 i s₁ *
            Polynomial.Chebyshev.shiftedT 1 j s₂) :=
  le_ciInf fun p ↦ (one_le_volterraQuadSupResidual_one_add_id hx
    (continuous_sum_shiftedT 1 p.1) (continuous_uncurry_sum_tensor_shiftedT 1 p.2)).1

/-! ### 3. Quantitative Separable Polynomial-Error Transfer to Quadratic Volterra Residual -/

/-- Quantitative finite-rank separable polynomial-error transfer to the quadratic Volterra uniform
residual on `[0, T]` (`0 < T`, `1 ≤ m`): if `|x| ≤ Mx` on `[0, T]`, `K₁` is uniformly approximated
on `[0, T]` within `ε₁` by `p₁ ∈ Polynomial.degreeLE ℝ ↑(m - 1)`, and `K₂` agrees on
`[0, T] × [0, T]` with `∑ l : Fin r, g l s₁ * h l s₂` where `(g l, h l)` are bounded by `(Mg, Mh)`
and approximated within `(εg, εh)` on `[0, T]` by `(pg l, ph l) ∈ Polynomial.degreeLE ℝ ↑(m - 1)`,
then symmetrizing the tensor-product Chebyshev matrix against `symmetrizeKernel K₂` produces
`c : Fin m → ℝ` and symmetric `C : Matrix (Fin m) (Fin m) ℝ` achieving uniform residual at most
`T * Mx * ε₁ + T ^ 2 * Mx ^ 2 * (r * (Mg * εh + Mh * εg + εg * εh))`. -/
theorem exists_shiftedT_volterraQuadSupResidual_le_of_sum_mul_poly_approx
    {T : ℝ} (hT : 0 < T) {r m : ℕ} (hm : 1 ≤ m)
    {x y K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ}
    (hx : Continuous x) (hK₁ : Continuous K₁) (hK₂ : Continuous K₂.uncurry)
    (hy_eq : ∀ t ∈ Set.Icc 0 T, y t = volterraConvQuad K₁ K₂ x t)
    {Mx : ℝ} (hx_le : ∀ t ∈ Set.Icc 0 T, |x t| ≤ Mx)
    {p₁ : Polynomial ℝ} (hp₁ : p₁ ∈ Polynomial.degreeLE ℝ ↑(m - 1))
    {ε₁ : ℝ} (hp₁_approx : ∀ s ∈ Set.Icc 0 T, |K₁ s - p₁.eval s| ≤ ε₁)
    {g h : Fin r → ℝ → ℝ}
    (hK₂_eq : ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T,
      K₂ s₁ s₂ = ∑ l : Fin r, g l s₁ * h l s₂)
    {pg ph : Fin r → Polynomial ℝ}
    (hpg : ∀ l : Fin r, pg l ∈ Polynomial.degreeLE ℝ ↑(m - 1))
    (hph : ∀ l : Fin r, ph l ∈ Polynomial.degreeLE ℝ ↑(m - 1))
    {Mg Mh εg εh : ℝ}
    (hg_bdd : ∀ l : Fin r, ∀ s₁ ∈ Set.Icc 0 T, |g l s₁| ≤ Mg)
    (hh_bdd : ∀ l : Fin r, ∀ s₂ ∈ Set.Icc 0 T, |h l s₂| ≤ Mh)
    (hg_approx : ∀ l : Fin r, ∀ s₁ ∈ Set.Icc 0 T, |g l s₁ - (pg l).eval s₁| ≤ εg)
    (hh_approx : ∀ l : Fin r, ∀ s₂ ∈ Set.Icc 0 T, |h l s₂ - (ph l).eval s₂| ≤ εh) :
    ∃ (c : Fin m → ℝ) (C : Matrix (Fin m) (Fin m) ℝ),
      C.IsSymm ∧
        volterraQuadSupResidual T x y
          (fun s ↦ ∑ i : Fin m, c i * Polynomial.Chebyshev.shiftedT T i s)
          (fun s₁ s₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
            C i j * Polynomial.Chebyshev.shiftedT T i s₁ *
              Polynomial.Chebyshev.shiftedT T j s₂) ≤
          T * Mx * ε₁ + T ^ 2 * Mx ^ 2 * ((r : ℝ) * (Mg * εh + Mh * εg + εg * εh)) := by
  obtain ⟨c, hc⟩ :=
    Polynomial.Chebyshev.exists_shiftedT_approx_of_poly_approx hT.ne' hm hp₁ hp₁_approx
  obtain ⟨C₀, hC₀⟩ :=
    Polynomial.Chebyshev.exists_tensor_shiftedT_approx_of_sum_mul_poly_approx
      hT.ne' hm hm hK₂_eq hpg hph hg_bdd hh_bdd hg_approx hh_approx
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ (C₀ i j + C₀ j i) / 2
  refine ⟨c, C, isSymm_symmetrizeMatrix C₀, ?_⟩
  have hy_sym : ∀ t ∈ Set.Icc 0 T, y t = volterraConvQuad K₁ (symmetrizeKernel K₂) x t :=
    fun t ht ↦ (hy_eq t ht).trans (volterraConvQuad_symmetrizeKernel K₁ hK₂ hx t).symm
  exact volterraQuadSupResidual_le_of_eqOn hT.le hx hK₁ (continuous_sum_shiftedT T c)
    (continuous_uncurry_symmetrizeKernel hK₂) (continuous_uncurry_sum_tensor_shiftedT T C)
    hy_sym hx_le hc (fun s₁ hs₁ s₂ hs₂ ↦
      abs_symmetrizeKernel_sub_symm_tensor_shiftedT_le hC₀ hs₁ hs₂)

/-- Rank-one separable specialization of
`exists_shiftedT_volterraQuadSupResidual_le_of_sum_mul_poly_approx`: when
`K₂ s₁ s₂ = g s₁ * h s₂` on `[0, T] × [0, T]` (`0 < T`, `1 ≤ m`), polynomial approximations of
`K₁`, `g`, and `h` of degree at most `m - 1` transfer to a symmetric order-`m` shifted-Chebyshev
quadratic Volterra model with uniform residual bounded by
`T * Mx * ε₁ + T ^ 2 * Mx ^ 2 * (Mg * εh + Mh * εg + εg * εh)`. -/
theorem exists_shiftedT_volterraQuadSupResidual_le_of_mul_poly_approx
    {T : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {x y K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ}
    (hx : Continuous x) (hK₁ : Continuous K₁) (hK₂ : Continuous K₂.uncurry)
    (hy_eq : ∀ t ∈ Set.Icc 0 T, y t = volterraConvQuad K₁ K₂ x t)
    {Mx : ℝ} (hx_le : ∀ t ∈ Set.Icc 0 T, |x t| ≤ Mx)
    {p₁ : Polynomial ℝ} (hp₁ : p₁ ∈ Polynomial.degreeLE ℝ ↑(m - 1))
    {ε₁ : ℝ} (hp₁_approx : ∀ s ∈ Set.Icc 0 T, |K₁ s - p₁.eval s| ≤ ε₁)
    {g h : ℝ → ℝ}
    (hK₂_eq : ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T, K₂ s₁ s₂ = g s₁ * h s₂)
    {pg ph : Polynomial ℝ}
    (hpg : pg ∈ Polynomial.degreeLE ℝ ↑(m - 1))
    (hph : ph ∈ Polynomial.degreeLE ℝ ↑(m - 1))
    {Mg Mh εg εh : ℝ}
    (hg_bdd : ∀ s₁ ∈ Set.Icc 0 T, |g s₁| ≤ Mg)
    (hh_bdd : ∀ s₂ ∈ Set.Icc 0 T, |h s₂| ≤ Mh)
    (hg_approx : ∀ s₁ ∈ Set.Icc 0 T, |g s₁ - pg.eval s₁| ≤ εg)
    (hh_approx : ∀ s₂ ∈ Set.Icc 0 T, |h s₂ - ph.eval s₂| ≤ εh) :
    ∃ (c : Fin m → ℝ) (C : Matrix (Fin m) (Fin m) ℝ),
      C.IsSymm ∧
        volterraQuadSupResidual T x y
          (fun s ↦ ∑ i : Fin m, c i * Polynomial.Chebyshev.shiftedT T i s)
          (fun s₁ s₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
            C i j * Polynomial.Chebyshev.shiftedT T i s₁ *
              Polynomial.Chebyshev.shiftedT T j s₂) ≤
          T * Mx * ε₁ + T ^ 2 * Mx ^ 2 * (Mg * εh + Mh * εg + εg * εh) := by
  obtain ⟨c, C, hCsym, hle⟩ :=
    exists_shiftedT_volterraQuadSupResidual_le_of_sum_mul_poly_approx
      hT hm hx hK₁ hK₂ hy_eq hx_le hp₁ hp₁_approx
      (r := 1) (g := fun _ ↦ g) (h := fun _ ↦ h)
      (fun s₁ hs₁ s₂ hs₂ ↦ by simpa using hK₂_eq s₁ hs₁ s₂ hs₂)
      (fun _ ↦ hpg) (fun _ ↦ hph)
      (fun _ ↦ hg_bdd) (fun _ ↦ hh_bdd) (fun _ ↦ hg_approx) (fun _ ↦ hh_approx)
  exact ⟨c, C, hCsym, by simpa only [Nat.cast_one, one_mul] using hle⟩

/-- Exact zero-residual shifted-Chebyshev realization for polynomial kernels of degree `< m`
(`0 < T`, `1 ≤ m`): when `K₁` agrees on `[0, T]` with `p₁ ∈ Polynomial.degreeLE ℝ ↑(m - 1)` and
`K₂` agrees on `[0, T] × [0, T]` with a finite sum of products of polynomials in
`Polynomial.degreeLE ℝ ↑(m - 1)`, there exist `c : Fin m → ℝ` and symmetric
`C : Matrix (Fin m) (Fin m) ℝ` with zero uniform residual on `[0, T]`. -/
theorem exists_shiftedT_volterraQuadSupResidual_eq_zero_of_sum_mul_poly
    {T : ℝ} (hT : 0 < T) {r m : ℕ} (hm : 1 ≤ m)
    {x y K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ}
    (hx : Continuous x) (hK₁ : Continuous K₁) (hK₂ : Continuous K₂.uncurry)
    (hy_eq : ∀ t ∈ Set.Icc 0 T, y t = volterraConvQuad K₁ K₂ x t)
    {p₁ : Polynomial ℝ} (hp₁ : p₁ ∈ Polynomial.degreeLE ℝ ↑(m - 1))
    (hK₁_eq : ∀ s ∈ Set.Icc 0 T, K₁ s = p₁.eval s)
    {pg ph : Fin r → Polynomial ℝ}
    (hpg : ∀ l : Fin r, pg l ∈ Polynomial.degreeLE ℝ ↑(m - 1))
    (hph : ∀ l : Fin r, ph l ∈ Polynomial.degreeLE ℝ ↑(m - 1))
    (hK₂_eq : ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T,
      K₂ s₁ s₂ = ∑ l : Fin r, (pg l).eval s₁ * (ph l).eval s₂) :
    ∃ (c : Fin m → ℝ) (C : Matrix (Fin m) (Fin m) ℝ),
      C.IsSymm ∧
        volterraQuadSupResidual T x y
          (fun s ↦ ∑ i : Fin m, c i * Polynomial.Chebyshev.shiftedT T i s)
          (fun s₁ s₂ ↦ ∑ i : Fin m, ∑ j : Fin m,
            C i j * Polynomial.Chebyshev.shiftedT T i s₁ *
              Polynomial.Chebyshev.shiftedT T j s₂) = 0 := by
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le) (continuous_abs.comp hx).continuousOn
  have hpg_cont : Continuous (fun s ↦ ∑ l : Fin r, |(pg l).eval s|) :=
    continuous_sum_finset _ fun l _ ↦ by
      obtain ⟨A, hA⟩ := Polynomial.Chebyshev.exists_shiftedT_eq_eval_of_degreeLE hT.ne' hm (hpg l)
      have heq : (fun s ↦ |(pg l).eval s|) =
          fun s ↦ |∑ i : Fin m, A i * Polynomial.Chebyshev.shiftedT T i s| :=
        funext fun s ↦ congrArg abs (hA s)
      rw [heq]
      exact (continuous_sum_shiftedT T A).abs
  have hph_cont : Continuous (fun s ↦ ∑ l : Fin r, |(ph l).eval s|) :=
    continuous_sum_finset _ fun l _ ↦ by
      obtain ⟨A, hA⟩ := Polynomial.Chebyshev.exists_shiftedT_eq_eval_of_degreeLE hT.ne' hm (hph l)
      have heq : (fun s ↦ |(ph l).eval s|) =
          fun s ↦ |∑ i : Fin m, A i * Polynomial.Chebyshev.shiftedT T i s| :=
        funext fun s ↦ congrArg abs (hA s)
      rw [heq]
      exact (continuous_sum_shiftedT T A).abs
  obtain ⟨sg, _, hsg⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le) hpg_cont.continuousOn
  obtain ⟨sh, _, hsh⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le) hph_cont.continuousOn
  obtain ⟨c, C, hCsym, hle⟩ :=
    exists_shiftedT_volterraQuadSupResidual_le_of_sum_mul_poly_approx
      hT hm hx hK₁ hK₂ hy_eq
      (Mx := |x t_max|) (fun s hs ↦ isMaxOn_iff.mp ht_max s hs)
      hp₁ (ε₁ := 0) (fun s hs ↦ by simp [hK₁_eq s hs])
      (g := fun l s ↦ (pg l).eval s) (h := fun l s ↦ (ph l).eval s) hK₂_eq hpg hph
      (Mg := ∑ l : Fin r, |(pg l).eval sg|) (Mh := ∑ l : Fin r, |(ph l).eval sh|)
      (εg := 0) (εh := 0)
      (fun l s hs ↦ (Finset.single_le_sum (fun i _ ↦ abs_nonneg ((pg i).eval s))
        (Finset.mem_univ l)).trans (isMaxOn_iff.mp hsg s hs))
      (fun l s hs ↦ (Finset.single_le_sum (fun i _ ↦ abs_nonneg ((ph i).eval s))
        (Finset.mem_univ l)).trans (isMaxOn_iff.mp hsh s hs))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  refine ⟨c, C, hCsym, le_antisymm ?_ (volterraQuadSupResidual_nonneg T x y _ _)⟩
  simpa using hle

end PaperLib.MeasureTheory
