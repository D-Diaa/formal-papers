module

public import PaperLib.Probability.Gaussian.Product.MultivariateGamma
import PaperLib.Probability.Gaussian.Product.TraceWalkExpansion
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Moments.Basic

/-!
# Moment Product Inequalities for Multivariate Gamma Distributions

This module proves mixed polynomial moment integrability and the strong and weak moment product
inequalities for Krishnamoorthy--Parthasarathy multivariate gamma random vectors and finite
coordinatewise sums of mutually independent multivariate gamma random vectors whose scale matrices
become entrywise nonnegative after conjugation by a common diagonal sign matrix.

## Main declarations

- `PaperLib.ProbabilityTheory.HasMultivariateGammaLaw.integrable_prod_pow`: all mixed polynomial
  moments $\omega \mapsto \prod_{i \in s} X_i(\omega)^{n_i}$ of a multivariate gamma random vector
  are integrable.
- `PaperLib.ProbabilityTheory.HasMultivariateGammaLaw.strong_moment_mul_le_of_nonneg_entries`:
  strong moment product inequality across any partition $(I, I^c)$ when $A$ has nonnegative
  entries.
- `PaperLib.ProbabilityTheory.HasMultivariateGammaLaw.strong_moment_mul_le`: strong moment product
  inequality when $S A S$ has nonnegative off-diagonal entries for some diagonal sign matrix $S$.
- `PaperLib.ProbabilityTheory.HasMultivariateGammaLaw.prod_moment_le`: weak moment product
  inequality $\prod_i \mathbb{E}[X_i^{n_i}] \le \mathbb{E}[\prod_i X_i^{n_i}]$ under the same
  diagonal-sign nonnegativity hypothesis.
- `PaperLib.ProbabilityTheory.strong_moment_mul_le_sum_indep`: integrability and strong moment
  product inequality for coordinatewise sums $Z_i = \sum_k Y_{k, i}$ of mutually independent
  multivariate gamma random vectors sharing a common diagonal sign matrix $S$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Matrix MatrixOrder NNReal Nat Topology

namespace PaperLib.ProbabilityTheory

/-! ### Strong Moment Product Inequality and Independent Sum Extension -/

section StrongMomentInequality

/-- Polynomial integrability from local MGF finiteness on `[0, ε)^ι`: if `Z` has `AEMeasurable`
almost surely nonnegative coordinates and `ω ↦ exp (∑ i, t i * Z i ω)` is integrable for every
`t ∈ [0, ε)^ι`, then every mixed polynomial moment `ω ↦ ∏ i ∈ s, Z i ω ^ n i` is `P`-integrable
and its `ℝ≥0∞` moment series equals the `ENNReal.ofReal` MGF on `[0, ε)^ι`. -/
private lemma integrable_prod_pow_and_mgf_series_of_mgf_local
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ι → Ω → ℝ}
    (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ Z i ω)
    {ε : ℝ} (hε : 0 < ε)
    (hint_exp : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → (∀ i, t i < ε) →
      Integrable (fun ω ↦ Real.exp (∑ i, t i * Z i ω)) P) :
    (∀ (s : Finset ι) (n : ι → ℕ), Integrable (fun ω ↦ ∏ i ∈ s, Z i ω ^ n i) P) ∧
      (∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → (∀ i, t i < ε) →
        ENNReal.ofReal (∫ ω, Real.exp (∑ i, t i * Z i ω) ∂P) =
          ∑' n : ι → ℕ,
            ENNReal.ofReal (∫ ω, (∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ))) ∂P) *
              ENNReal.ofReal (∏ i : ι, t i ^ n i)) := by
  classical
  have hae_all : ∀ᵐ ω ∂P, ∀ i : ι, 0 ≤ Z i ω := ae_all_iff.mpr hZ_nonneg
  have hexp_lintegral (t : ι → ℝ) (ht₀ : ∀ i, 0 ≤ t i) (htε : ∀ i, t i < ε) :
      ENNReal.ofReal (∫ ω, Real.exp (∑ i, t i * Z i ω) ∂P) =
        ∑' n : ι → ℕ,
          (∫⁻ ω, ENNReal.ofReal (∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ))) ∂P) *
            ENNReal.ofReal (∏ i : ι, t i ^ n i) := by
    have hint := hint_exp t ht₀ htε
    have hl_eq : ENNReal.ofReal (∫ ω, Real.exp (∑ i, t i * Z i ω) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, t i * Z i ω)) ∂P :=
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    rw [hl_eq]
    have hae_series : ∀ᵐ ω ∂P,
        ENNReal.ofReal (Real.exp (∑ i, t i * Z i ω)) =
          ∑' n : ι → ℕ,
            ENNReal.ofReal (∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ))) *
              ENNReal.ofReal (∏ i : ι, t i ^ n i) := by
      filter_upwards [hae_all] with ω hω
      rw [ofReal_exp_sum_eq_tsum_pi (fun i ↦ mul_nonneg (ht₀ i) (hω i))]
      refine tsum_congr fun n ↦ ?_
      have hprod_z : 0 ≤ ∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ)) :=
        Finset.prod_nonneg fun i _ ↦ div_nonneg (pow_nonneg (hω i) _) (Nat.cast_nonneg _)
      rw [← ENNReal.ofReal_mul hprod_z]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_pow]
      ring
    rw [lintegral_congr_ae hae_series, lintegral_tsum]
    · refine tsum_congr fun n ↦ ?_
      exact lintegral_mul_const'' _
        ((Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
          ((hZ_meas i).pow_const (n i)).div_const ((n i)! : ℝ)).ennreal_ofReal)
    · intro n
      exact (((Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
        ((hZ_meas i).pow_const (n i)).div_const ((n i)! : ℝ)).ennreal_ofReal).mul_const _)
  have hint_univ (n : ι → ℕ) :
      Integrable (fun ω ↦ ∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ))) P := by
    let t₀ : ι → ℝ := fun _ ↦ ε / 2
    have ht₀_pos : 0 < ε / 2 := half_pos hε
    have ht₀_lt : ε / 2 < ε := half_lt_self hε
    have htot_lt : ∑' m : ι → ℕ,
        (∫⁻ ω, ENNReal.ofReal (∏ i : ι, (Z i ω ^ m i / ((m i)! : ℝ))) ∂P) *
          ENNReal.ofReal (∏ i : ι, t₀ i ^ m i) < ⊤ := by
      rw [← hexp_lintegral t₀ (fun _ ↦ ht₀_pos.le) (fun _ ↦ ht₀_lt)]
      exact ENNReal.ofReal_lt_top
    have hn_lt :
        (∫⁻ ω, ENNReal.ofReal (∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ))) ∂P) *
          ENNReal.ofReal (∏ i : ι, t₀ i ^ n i) < ⊤ :=
      (le_tsum (fun m : ι → ℕ ↦
        (∫⁻ ω, ENNReal.ofReal (∏ i : ι, (Z i ω ^ m i / ((m i)! : ℝ))) ∂P) *
          ENNReal.ofReal (∏ i : ι, t₀ i ^ m i)) n).trans_lt htot_lt
    have hlint_lt : ∫⁻ ω, ENNReal.ofReal (∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ))) ∂P < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hpow_ne : ENNReal.ofReal (∏ i : ι, t₀ i ^ n i) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ ↦ pow_pos ht₀_pos (n i))).ne'
      rw [htop, ENNReal.top_mul hpow_ne] at hn_lt
      exact lt_irrefl ⊤ hn_lt
    have haemeas : AEStronglyMeasurable
        (fun ω ↦ ∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ))) P :=
      (Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
        ((hZ_meas i).pow_const (n i)).div_const ((n i)! : ℝ)).aestronglyMeasurable
    refine ⟨haemeas, ?_⟩
    have hae_enorm : ∀ᵐ ω ∂P,
        ‖∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ))‖ₑ =
          ENNReal.ofReal (∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ))) := by
      filter_upwards [hae_all] with ω hω
      have hnn : 0 ≤ ∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ)) :=
        Finset.prod_nonneg fun i _ ↦ div_nonneg (pow_nonneg (hω i) _) (Nat.cast_nonneg _)
      rw [Real.eNorm_eq_ofReal hnn]
    rw [HasFiniteIntegral, lintegral_congr_ae hae_enorm]
    exact hlint_lt
  refine ⟨fun s n ↦ ?_, fun t ht₀ htε ↦ ?_⟩
  · let n' : ι → ℕ := fun i ↦ if i ∈ s then n i else 0
    have hmul := (hint_univ n').const_mul (∏ i : ι, ((n' i)! : ℝ))
    refine hmul.congr ?_
    filter_upwards [] with ω
    have h1 : (∏ i : ι, ((n' i)! : ℝ)) * (∏ i : ι, (Z i ω ^ n' i / ((n' i)! : ℝ))) =
        ∏ i : ι, Z i ω ^ n' i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hne : ((n' i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact mul_div_cancel₀ _ hne
    rw [h1]
    have hleft : (∏ i ∈ s, Z i ω ^ n i) = ∏ i ∈ s, Z i ω ^ n' i :=
      Finset.prod_congr rfl fun i hi ↦ by simp [n', hi]
    rw [hleft]
    symm
    refine Finset.prod_subset (f := fun i ↦ Z i ω ^ n' i) (Finset.subset_univ s) fun i _ his ↦ ?_
    simp [n', his]
  · rw [hexp_lintegral t ht₀ htε]
    refine tsum_congr fun n ↦ ?_
    congr 1
    exact (ofReal_integral_eq_lintegral_ofReal (hint_univ n) (by
      filter_upwards [hae_all] with ω hω
      exact Finset.prod_nonneg fun i _ ↦
        div_nonneg (pow_nonneg (hω i) _) (Nat.cast_nonneg _))).symm

/-- Core trace-walk power-series theorem: if `Z` has `AEMeasurable` almost surely nonnegative
coordinates and its MGF on `[0, r₀)^ι` (`r₀ > 0`) equals
`∏ k : κ, (1 - A k * diagonal t).det ^ (-α k)` with `α k ≥ 0`, `(A k).PosSemidef`, and
`A k i j ≥ 0` entrywise, then `Z` satisfies the strong moment product inequality across every
subset `I : Finset ι`. -/
private lemma strong_moment_mul_le_of_mgf_prod_det
    {ι κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ι → Ω → ℝ}
    (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ Z i ω)
    {α : κ → ℝ} (hα : ∀ k, 0 ≤ α k)
    {A : κ → Matrix ι ι ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    (hA_nonneg : ∀ k i j, 0 ≤ A k i j)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hmgf : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → (∀ i, t i < r₀) →
      Integrable (fun ω ↦ Real.exp (∑ i, t i * Z i ω)) P ∧
        ∫ ω, Real.exp (∑ i, t i * Z i ω) ∂P =
          ∏ k : κ, (1 - A k * Matrix.diagonal t).det ^ (-α k))
    (I : Finset ι) (n : ι → ℕ) :
    (∫ ω, (∏ i ∈ I, Z i ω ^ n i) ∂P) * (∫ ω, (∏ i ∈ Iᶜ, Z i ω ^ n i) ∂P) ≤
      ∫ ω, (∏ i : ι, Z i ω ^ n i) ∂P := by
  let M_tr : ℝ := 1 + ∑ k : κ, ∑ i : ι, A k i i
  have hM_tr_pos : 0 < M_tr := by
    have hnn : 0 ≤ ∑ k : κ, ∑ i : ι, A k i i :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ (hA_psd k).diag_nonneg
    linarith
  let r₁ : ℝ := min r₀ M_tr⁻¹
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (inv_pos.mpr hM_tr_pos)
  have hr₁_le_r₀ : r₁ ≤ r₀ := min_le_left _ _
  have hr₁_le_inv : r₁ ≤ M_tr⁻¹ := min_le_right _ _
  have htrace_lt_one (k : κ) (t : ι → ℝ) (ht₀ : ∀ i, 0 ≤ t i) (ht₁ : ∀ i, t i < r₁) :
      (A k * Matrix.diagonal t).trace < 1 := by
    have htr_eq : (A k * Matrix.diagonal t).trace = ∑ i : ι, A k i i * t i := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    rw [htr_eq]
    calc
      ∑ i : ι, A k i i * t i
          ≤ ∑ i : ι, A k i i * r₁ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ht₁ i).le (hA_psd k).diag_nonneg
      _ = (∑ i : ι, A k i i) * r₁ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k' : κ, ∑ i : ι, A k' i i) * M_tr⁻¹ := by
            refine mul_le_mul ?_ hr₁_le_inv (le_of_lt hr₁_pos) ?_
            · exact Finset.single_le_sum
                (f := fun k' : κ ↦ ∑ i : ι, A k' i i)
                (fun k' _ ↦ Finset.sum_nonneg fun i _ ↦ (hA_psd k').diag_nonneg)
                (Finset.mem_univ k)
            · exact Finset.sum_nonneg fun k' _ ↦
                Finset.sum_nonneg fun i _ ↦ (hA_psd k').diag_nonneg
      _ < M_tr * M_tr⁻¹ := by
            refine mul_lt_mul_of_pos_right ?_ (inv_pos.mpr hM_tr_pos)
            linarith [show M_tr = 1 + ∑ k' : κ, ∑ i : ι, A k' i i from rfl]
      _ = 1 := mul_inv_cancel₀ hM_tr_pos.ne'
  have hmgf_sub (J : Finset ι) (u : J → ℝ) (hu₀ : ∀ i, 0 ≤ u i) (hu₁ : ∀ i, u i < r₁) :
      Integrable (fun ω ↦ Real.exp (∑ i : J, u i * Z i.1 ω)) P ∧
        ∫ ω, Real.exp (∑ i : J, u i * Z i.1 ω) ∂P =
          ∏ k : κ,
            (1 - (A k).submatrix (Subtype.val : J → ι) Subtype.val *
              Matrix.diagonal u).det ^ (-α k) := by
    let t : ι → ℝ := fun i ↦ if hi : i ∈ J then u ⟨i, hi⟩ else 0
    have ht₀ (i : ι) : 0 ≤ t i := by
      by_cases hi : i ∈ J
      · simp [t, hi, hu₀ ⟨i, hi⟩]
      · simp [t, hi]
    have ht₁ (i : ι) : t i < r₁ := by
      by_cases hi : i ∈ J
      · simp [t, hi, hu₁ ⟨i, hi⟩]
      · simp [t, hi, hr₁_pos]
    have hsum_eq (ω : Ω) : ∑ i : J, u i * Z i.1 ω = ∑ i : ι, t i * Z i ω := by
      have hJ : (∑ i : J, u i * Z i.1 ω) = ∑ i ∈ J, t i * Z i ω := by
        rw [← Finset.sum_coe_sort J (fun i ↦ t i * Z i ω)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [t, i.2]
      rw [hJ]
      refine Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ ?_
      simp [t, hiJ]
    have hdet_J (k : κ) :
        (1 - A k * Matrix.diagonal t).det =
          (1 - (A k).submatrix (Subtype.val : J → ι) Subtype.val * Matrix.diagonal u).det := by
      let es : {x // x ∈ J} ⊕ {x // x ∉ J} ≃ ι := Equiv.sumCompl (fun x ↦ x ∈ J)
      let M : Matrix ι ι ℝ := 1 - A k * Matrix.diagonal t
      have hM_blocks : M.submatrix es es =
          Matrix.fromBlocks (M.submatrix Subtype.val Subtype.val) 0
            (M.submatrix Subtype.val Subtype.val) 1 := by
        ext (i | i) (j | j)
        · rfl
        · dsimp [es, M]
          have hij : (i : ι) ≠ (j : ι) := fun heq ↦ j.2 (heq ▸ i.2)
          simp only [Matrix.one_apply_ne hij, Matrix.mul_diagonal, t, j.2, ↓reduceDIte, mul_zero,
            sub_zero]
        · rfl
        · dsimp [es, M]
          simp only [Matrix.one_apply, Subtype.ext_iff, Matrix.mul_diagonal, t, j.2, ↓reduceDIte,
            mul_zero, sub_zero]
      rw [← Matrix.det_submatrix_equiv_self es M, hM_blocks, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_one, mul_one]
      congr 1
      ext i j
      simp only [M, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, Subtype.ext_iff,
        Matrix.mul_diagonal, t, j.2, ↓reduceDIte]
    rcases hmgf t ht₀ (fun i ↦ (ht₁ i).trans_le hr₁_le_r₀) with ⟨hint, hval⟩
    have hfun : (fun ω ↦ Real.exp (∑ i : J, u i * Z i.1 ω)) =
        fun ω ↦ Real.exp (∑ i : ι, t i * Z i ω) := by ext ω; rw [hsum_eq]
    rw [hfun]
    refine ⟨hint, hval.trans ?_⟩
    exact Finset.prod_congr rfl fun k _ ↦ by rw [hdet_J k]
  obtain ⟨_, hser_full⟩ := integrable_prod_pow_and_mgf_series_of_mgf_local
    hZ_meas hZ_nonneg hr₁_pos (fun t ht₀ ht₁ ↦ (hmgf t ht₀ (fun i ↦ (ht₁ i).trans_le hr₁_le_r₀)).1)
  obtain ⟨_, hser_I⟩ := integrable_prod_pow_and_mgf_series_of_mgf_local
    (Z := fun i : I ↦ Z i.1) (fun i ↦ hZ_meas i.1) (fun i ↦ hZ_nonneg i.1) hr₁_pos
    (fun u hu₀ hu₁ ↦ (hmgf_sub I u hu₀ hu₁).1)
  obtain ⟨_, hser_Ic⟩ := integrable_prod_pow_and_mgf_series_of_mgf_local
    (Z := fun i : (Iᶜ : Finset ι) ↦ Z i.1) (fun i ↦ hZ_meas i.1) (fun i ↦ hZ_nonneg i.1) hr₁_pos
    (fun u hu₀ hu₁ ↦ (hmgf_sub Iᶜ u hu₀ hu₁).1)
  let c₁ : (ι → ℕ) → ℝ≥0∞ := fun p ↦
    if hp : ∑ i : ι, p i = 0 then 0
    else
      ENNReal.ofReal (∑ k : κ, α k * crossingWalkCoeff (A k) I (∑ i : ι, p i - 1) p)
  let b_cross : (ι → ℕ) → ℝ≥0∞ := fun p ↦
    ∑' l : ℕ,
      (ENNReal.ofReal ((l ! : ℝ)⁻¹)) *
        ∑' w : {w : Fin l → (ι → ℕ) // ∑ r : Fin l, w r = p},
          ∏ r : Fin l, c₁ (w.1 r)
  have hb_cross_zero : b_cross 0 = 1 := by
    dsimp [b_cross]
    rw [tsum_eq_single 0]
    · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, ENNReal.ofReal_one, one_mul]
      have huniq : Unique {w : Fin 0 → (ι → ℕ) // ∑ r : Fin 0, w r = 0} :=
        { default := ⟨fun r ↦ Fin.elim0 r, by simp⟩
          uniq := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r) }
      rw [tsum_fintype, Fintype.sum_unique]
      simp
    · intro l hl
      suffices hsum_zero :
          (∑' w : {w : Fin l → (ι → ℕ) // ∑ r : Fin l, w r = 0}, ∏ r : Fin l, c₁ (w.1 r)) = 0 by
        rw [hsum_zero, mul_zero]
      rw [tsum_eq_zero_iff]
      rintro ⟨w, hw⟩
      have hl_pos : 0 < l := Nat.pos_of_ne_zero hl
      have hw0 : w ⟨0, hl_pos⟩ = 0 := by
        ext i
        have hsum_i : ∑ r : Fin l, w r i = 0 := by
          simpa using congr_fun hw i
        exact Finset.sum_eq_zero_iff.mp hsum_i ⟨0, hl_pos⟩ (Finset.mem_univ _)
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hl_pos⟩) ?_
      simp [c₁, hw0]
  let a_full : (ι → ℕ) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (∫ ω, (∏ i : ι, (Z i ω ^ p i / ((p i)! : ℝ))) ∂P)
  let a_prod : (ι → ℕ) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal
      ((∫ ω, (∏ i : I, (Z i.1 ω ^ p i.1 / ((p i.1)! : ℝ))) ∂P) *
        (∫ ω, (∏ i : (Iᶜ : Finset ι), (Z i.1 ω ^ p i.1 / ((p i.1)! : ℝ))) ∂P))
  have hprod_series_eq (t : ι → ℝ) (ht₀ : ∀ i, 0 ≤ t i) (ht₁ : ∀ i, t i < r₁) :
      (ENNReal.ofReal (∫ ω, Real.exp (∑ i : I, t i.1 * Z i.1 ω) ∂P)) *
        (ENNReal.ofReal (∫ ω, Real.exp (∑ i : (Iᶜ : Finset ι), t i.1 * Z i.1 ω) ∂P)) =
        ∑' p : ι → ℕ, a_prod p * ENNReal.ofReal (∏ i : ι, t i ^ p i) := by
    rw [hser_I (fun i ↦ t i.1) (fun i ↦ ht₀ i.1) (fun i ↦ ht₁ i.1),
      hser_Ic (fun i ↦ t i.1) (fun i ↦ ht₀ i.1) (fun i ↦ ht₁ i.1),
      ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← tsum_prod]
    let splitPi : (I → ℕ) × ((Iᶜ : Finset ι) → ℕ) ≃ (ι → ℕ) :=
      { toFun := fun ⟨p₁, p₂⟩ i ↦
          if hi : i ∈ I then p₁ ⟨i, hi⟩ else p₂ ⟨i, Finset.mem_compl.mpr hi⟩
        invFun := fun p ↦ ⟨fun i ↦ p i.1, fun i ↦ p i.1⟩
        left_inv := fun ⟨p₁, p₂⟩ ↦ by
          ext ⟨i, hi⟩
          · simp [hi]
          · have hnot : i ∉ I := Finset.mem_compl.mp hi
            simp [hnot]
        right_inv := fun p ↦ by
          ext i
          by_cases hi : i ∈ I <;> simp [hi] }
    rw [← Equiv.tsum_eq splitPi.symm]
    refine tsum_congr fun p ↦ ?_
    dsimp [splitPi, a_prod]
    have hae_all : ∀ᵐ ω ∂P, ∀ i : ι, 0 ≤ Z i ω := ae_all_iff.mpr hZ_nonneg
    have hnn₁ : 0 ≤ ∫ ω, (∏ i : I, (Z i.1 ω ^ p i.1 / ((p i.1)! : ℝ))) ∂P :=
      integral_nonneg_of_ae (by
        filter_upwards [hae_all] with ω hω
        exact Finset.prod_nonneg fun i _ ↦
          div_nonneg (pow_nonneg (hω i.1) _) (Nat.cast_nonneg _))
    have hnn₂ : 0 ≤ ∫ ω, (∏ i : (Iᶜ : Finset ι), (Z i.1 ω ^ p i.1 / ((p i.1)! : ℝ))) ∂P :=
      integral_nonneg_of_ae (by
        filter_upwards [hae_all] with ω hω
        exact Finset.prod_nonneg fun i _ ↦
          div_nonneg (pow_nonneg (hω i.1) _) (Nat.cast_nonneg _))
    have ht_prod : (∏ i : I, t i.1 ^ p i.1) * (∏ i : (Iᶜ : Finset ι), t i.1 ^ p i.1) =
        ∏ i : ι, t i ^ p i := by
      rw [Finset.prod_coe_sort I (fun i ↦ t i ^ p i),
        Finset.prod_coe_sort Iᶜ (fun i ↦ t i ^ p i), Finset.prod_mul_prod_compl]
    have ht_nn₁ : 0 ≤ ∏ i : I, t i.1 ^ p i.1 :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (ht₀ i.1) _
    calc
      ENNReal.ofReal (∫ ω, (∏ i : I, (Z i.1 ω ^ p i.1 / ((p i.1)! : ℝ))) ∂P) *
          ENNReal.ofReal (∏ i : I, t i.1 ^ p i.1) *
          (ENNReal.ofReal (∫ ω, (∏ i : (Iᶜ : Finset ι), (Z i.1 ω ^ p i.1 / ((p i.1)! : ℝ))) ∂P) *
            ENNReal.ofReal (∏ i : (Iᶜ : Finset ι), t i.1 ^ p i.1))
          = (ENNReal.ofReal (∫ ω, (∏ i : I, (Z i.1 ω ^ p i.1 / ((p i.1)! : ℝ))) ∂P) *
              ENNReal.ofReal
                (∫ ω, (∏ i : (Iᶜ : Finset ι), (Z i.1 ω ^ p i.1 / ((p i.1)! : ℝ))) ∂P)) *
            (ENNReal.ofReal (∏ i : I, t i.1 ^ p i.1) *
              ENNReal.ofReal (∏ i : (Iᶜ : Finset ι), t i.1 ^ p i.1)) := by ring
      _ = ENNReal.ofReal
            ((∫ ω, (∏ i : I, (Z i.1 ω ^ p i.1 / ((p i.1)! : ℝ))) ∂P) *
              (∫ ω, (∏ i : (Iᶜ : Finset ι), (Z i.1 ω ^ p i.1 / ((p i.1)! : ℝ))) ∂P)) *
            ENNReal.ofReal (∏ i : ι, t i ^ p i) := by
          rw [← ENNReal.ofReal_mul hnn₁, ← ENNReal.ofReal_mul ht_nn₁, ht_prod]
  have hcross_eq (t : ι → ℝ) (ht₀ : ∀ i, 0 ≤ t i) (ht₁ : ∀ i, t i < r₁) :
      ENNReal.ofReal (∫ ω, Real.exp (∑ i : ι, t i * Z i ω) ∂P) =
        (ENNReal.ofReal (∫ ω, Real.exp (∑ i : I, t i.1 * Z i.1 ω) ∂P) *
          ENNReal.ofReal (∫ ω, Real.exp (∑ i : (Iᶜ : Finset ι), t i.1 * Z i.1 ω) ∂P)) *
          (∑' p : ι → ℕ, b_cross p * ENNReal.ofReal (∏ i : ι, t i ^ p i)) := by
    have hsub_tr_lt (J : Finset ι) (k : κ) :
        ((A k).submatrix (Subtype.val : J → ι) Subtype.val *
          Matrix.diagonal (fun i : J ↦ t i.1)).trace < 1 := by
      have hle : ((A k).submatrix (Subtype.val : J → ι) Subtype.val *
          Matrix.diagonal (fun i : J ↦ t i.1)).trace ≤ (A k * Matrix.diagonal t).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.submatrix_apply]
        rw [Finset.sum_coe_sort J (fun i ↦ A k i i * t i)]
        exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
          mul_nonneg (hA_psd k).diag_nonneg (ht₀ i)
      exact hle.trans_lt (htrace_lt_one k t ht₀ ht₁)
    have hdet_k (k : κ) :=
      det_one_sub_mul_diagonal_pos_and_neg_log_eq_tsum (hA_psd k) ht₀ (htrace_lt_one k t ht₀ ht₁)
    have hdet_I (k : κ) :=
      det_one_sub_mul_diagonal_pos_and_neg_log_eq_tsum ((hA_psd k).submatrix _)
        (fun i : I ↦ ht₀ i.1) (hsub_tr_lt I k)
    have hdet_Ic (k : κ) :=
      det_one_sub_mul_diagonal_pos_and_neg_log_eq_tsum ((hA_psd k).submatrix _)
        (fun i : (Iᶜ : Finset ι) ↦ ht₀ i.1) (hsub_tr_lt Iᶜ k)
    let g_cross : κ → ℕ → ℝ := fun k m ↦
      ∑ p ∈ Finset.piAntidiag (Finset.univ : Finset ι) (m + 1),
        crossingWalkCoeff (A k) I m p * ∏ i : ι, t i ^ p i
    have hg_nonneg (k : κ) (m : ℕ) : 0 ≤ g_cross k m :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (crossingWalkCoeff_nonneg (hA_nonneg k) I m p)
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg (ht₀ i) _)
    have hg_hasSum (k : κ) :
        HasSum (g_cross k)
          ((-Real.log (1 - A k * Matrix.diagonal t).det) -
            (-Real.log (1 - (A k).submatrix (Subtype.val : I → ι) Subtype.val *
              Matrix.diagonal (fun i : I ↦ t i.1)).det) -
            (-Real.log (1 - (A k).submatrix (Subtype.val : (Iᶜ : Finset ι) → ι) Subtype.val *
              Matrix.diagonal (fun i : (Iᶜ : Finset ι) ↦ t i.1)).det)) := by
      have hdiff := ((hdet_k k).2.sub (hdet_I k).2).sub (hdet_Ic k).2
      refine hdiff.congr_fun fun m ↦ ?_
      have hsplit := trace_pow_div_eq_add_crossingWalkCoeff (A k) I t m
      change ∑ p ∈ Finset.piAntidiag (Finset.univ : Finset ι) (m + 1),
          crossingWalkCoeff (A k) I m p * ∏ i : ι, t i ^ p i = _
      linarith
    let S_cross : ℝ := ∑ k : κ, α k * ∑' m : ℕ, g_cross k m
    have hS_cross_nonneg : 0 ≤ S_cross :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα k) (tsum_nonneg (hg_nonneg k))
    have hc₁_tsum :
        (∑' p : ι → ℕ, c₁ p * ENNReal.ofReal (∏ i : ι, t i ^ p i)) =
          ENNReal.ofReal S_cross := by
      have hrew_S : ENNReal.ofReal S_cross =
          ∑' m : ℕ,
            ∑ p ∈ Finset.piAntidiag (Finset.univ : Finset ι) (m + 1),
              ENNReal.ofReal (∑ k : κ, α k * crossingWalkCoeff (A k) I m p) *
                ENNReal.ofReal (∏ i : ι, t i ^ p i) := by
        dsimp [S_cross]
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (hα k) (tsum_nonneg (hg_nonneg k)))]
        have hk_eq (k : κ) :
            ENNReal.ofReal (α k * ∑' m : ℕ, g_cross k m) =
              ∑' m : ℕ, ENNReal.ofReal (α k * g_cross k m) := by
          rw [← tsum_mul_left,
            ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (hα k) (hg_nonneg k m))
              ((hg_hasSum k).summable.mul_left (α k))]
        simp_rw [hk_eq]
        rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
        refine tsum_congr fun m ↦ ?_
        have hsum_k :
            (∑ k : κ, ENNReal.ofReal (α k * g_cross k m)) =
              ENNReal.ofReal (∑ k : κ, α k * g_cross k m) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hα k) (hg_nonneg k m)).symm
        rw [hsum_k]
        have hexp_g : (∑ k : κ, α k * g_cross k m) =
            ∑ p ∈ Finset.piAntidiag (Finset.univ : Finset ι) (m + 1),
              (∑ k : κ, α k * crossingWalkCoeff (A k) I m p) * ∏ i : ι, t i ^ p i := by
          simp_rw [g_cross, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
        rw [hexp_g, ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          exact ENNReal.ofReal_mul (Finset.sum_nonneg fun k _ ↦
            mul_nonneg (hα k) (crossingWalkCoeff_nonneg (hA_nonneg k) I m p))
        · intro p _
          exact mul_nonneg (Finset.sum_nonneg fun k _ ↦
            mul_nonneg (hα k) (crossingWalkCoeff_nonneg (hA_nonneg k) I m p))
            (Finset.prod_nonneg fun i _ ↦ pow_nonneg (ht₀ i) _)
      let sigmaEquiv : (Σ d : ℕ, {p : ι → ℕ // ∑ i, p i = d}) ≃ (ι → ℕ) :=
        { toFun := fun q ↦ q.2.1
          invFun := fun p ↦ ⟨∑ i, p i, ⟨p, rfl⟩⟩
          left_inv := fun ⟨d, p, hp⟩ ↦ by subst d; rfl
          right_inv := fun _ ↦ rfl }
      rw [hrew_S, ← Equiv.tsum_eq sigmaEquiv]
      simp only [sigmaEquiv, Equiv.coe_fn_mk]
      let F : ℕ → ℝ≥0∞ := fun d ↦
        ∑' p : {p : ι → ℕ // ∑ i, p i = d},
          c₁ p.1 * ENNReal.ofReal (∏ i, t i ^ p.1 i)
      rw [tsum_sigma (fun (d : ℕ) (p : {p : ι → ℕ // ∑ i, p i = d}) ↦
          c₁ p.1 * ENNReal.ofReal (∏ i, t i ^ p.1 i))]
      change ∑' d : ℕ, F d = _
      have hzero_term : F 0 = 0 := by
        rw [tsum_eq_zero_iff]
        rintro ⟨p, hp⟩
        have hc0 : c₁ p = 0 := by dsimp [c₁]; split_ifs; rfl
        simp [hc0]
      let posEquiv : {d : ℕ | d ≠ 0} ≃ ℕ :=
        { toFun := fun d ↦ d.1 - 1
          invFun := fun m ↦ ⟨m + 1, Nat.succ_ne_zero m⟩
          left_inv := fun ⟨d, hd⟩ ↦
            Subtype.ext (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd))
          right_inv := fun m ↦ Nat.add_sub_cancel m 1 }
      rw [tsum_eq_add_tsum_ite (f := F) 0, hzero_term, zero_add]
      calc
        (∑' d : ℕ, @ite ℝ≥0∞ (d = 0) (Classical.propDecidable (d = 0)) 0 (F d))
            = ∑' x : {d : ℕ | d ≠ 0}, F x.1 := by
              rw [tsum_subtype]
              refine tsum_congr fun d ↦ ?_
              by_cases hd : d = 0 <;> simp [Set.indicator, hd]
        _ = ∑' m : ℕ, F (m + 1) := by
              rw [← Equiv.tsum_eq posEquiv (fun m ↦ F (m + 1))]
              refine tsum_congr fun ⟨d, hd⟩ ↦ ?_
              dsimp [posEquiv]
              rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd)]
        _ = _ := ?_
      refine tsum_congr fun m ↦ ?_
      let e : {p : ι → ℕ // ∑ i, p i = m + 1} ≃
          Finset.piAntidiag (Finset.univ : Finset ι) (m + 1) :=
        { toFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_piAntidiag.mpr ⟨hp, fun _ _ ↦ Finset.mem_univ _⟩⟩
          invFun := fun ⟨p, hp⟩ ↦ ⟨p, (Finset.mem_piAntidiag.mp hp).1⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [← Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset ι) (m + 1)),
        ← tsum_fintype (L := .unconditional _), ← Equiv.tsum_eq e]
      refine tsum_congr fun ⟨p, hp⟩ ↦ ?_
      have hp_ne : ∑ i : ι, p i ≠ 0 := by omega
      have hp_sub : ∑ i : ι, p i - 1 = m := by omega
      dsimp [e, c₁]
      split_ifs with h
      · exact absurd h hp_ne
      · rw [hp_sub]
    have hpow_tsum : ∀ l : ℕ,
        (∑' p : ι → ℕ, c₁ p * ENNReal.ofReal (∏ i : ι, t i ^ p i)) ^ l =
          ∑' p : ι → ℕ,
            (∑' w : {w : Fin l → (ι → ℕ) // ∑ r : Fin l, w r = p},
              ∏ r : Fin l, c₁ (w.1 r)) *
              ENNReal.ofReal (∏ i : ι, t i ^ p i) := by
      intro l
      induction l with
      | zero =>
        rw [pow_zero]
        symm
        rw [tsum_eq_single 0]
        · have huniq : Unique {w : Fin 0 → (ι → ℕ) // ∑ r : Fin 0, w r = 0} :=
            { default := ⟨fun r ↦ Fin.elim0 r, by simp⟩
              uniq := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r) }
          rw [tsum_fintype, Fintype.sum_unique]
          simp
        · intro p hp
          have hempty : IsEmpty {w : Fin 0 → (ι → ℕ) // ∑ r : Fin 0, w r = p} :=
            ⟨fun ⟨_, hw⟩ ↦ hp (by simpa using hw.symm)⟩
          simp
      | succ l ihl =>
        rw [pow_succ, ihl, ← ENNReal.tsum_mul_right]
        simp_rw [← ENNReal.tsum_mul_left]
        rw [← tsum_prod]
        let stepEquiv :
            (Σ p : ι → ℕ, {w : Fin (l + 1) → (ι → ℕ) // ∑ r : Fin (l + 1), w r = p}) ≃
              (Σ q : (ι → ℕ) × (ι → ℕ), {w : Fin l → (ι → ℕ) // ∑ r : Fin l, w r = q.1}) :=
          { toFun := fun ⟨_, ⟨w, hw⟩⟩ ↦
              ⟨(∑ r : Fin l, w r.castSucc, w (Fin.last l)), ⟨fun r ↦ w r.castSucc, rfl⟩⟩
            invFun := fun ⟨q, ⟨u, hu⟩⟩ ↦
              ⟨q.1 + q.2, ⟨Fin.snoc u q.2, by
                rw [Fin.sum_univ_castSucc]
                simp [hu]⟩⟩
            left_inv := fun ⟨p, ⟨w, hw⟩⟩ ↦ by
              have hw' : Fin.snoc (fun r : Fin l ↦ w r.castSucc) (w (Fin.last l)) = w :=
                Fin.snoc_init_self w
              have hp : (∑ r : Fin l, w r.castSucc) + w (Fin.last l) = p := by
                rw [← Fin.sum_univ_castSucc, hw]
              refine Sigma.ext hp ?_
              rw [Subtype.heq_iff_coe_heq]
              · exact heq_of_eq hw'
              · rfl
              · exact heq_of_eq (funext fun x ↦ by dsimp only; rw [hp])
            right_inv := fun ⟨⟨q₁, q₂⟩, ⟨u, hu⟩⟩ ↦ by
              dsimp only at hu
              subst q₁
              ext <;> simp }
        have hlhs :
            (∑' q : (ι → ℕ) × (ι → ℕ),
              ((∑' u : {u : Fin l → (ι → ℕ) // ∑ r : Fin l, u r = q.1}, ∏ r : Fin l, c₁ (u.1 r)) *
                ENNReal.ofReal (∏ i, t i ^ q.1 i)) *
                (c₁ q.2 * ENNReal.ofReal (∏ i, t i ^ q.2 i))) =
              ∑' s : (Σ q : (ι → ℕ) × (ι → ℕ), {u : Fin l → (ι → ℕ) // ∑ r : Fin l, u r = q.1}),
                (∏ r : Fin l, c₁ (s.2.1 r)) * c₁ s.1.2 *
                  ENNReal.ofReal (∏ i, t i ^ (s.1.1 + s.1.2) i) := by
          rw [tsum_sigma']
          refine tsum_congr fun ⟨q₁, q₂⟩ ↦ ?_
          simp_rw [ENNReal.tsum_mul_right]
          have hpow_add :
              ENNReal.ofReal (∏ i, t i ^ q₁ i) * ENNReal.ofReal (∏ i, t i ^ q₂ i) =
                ENNReal.ofReal (∏ i, t i ^ (q₁ + q₂) i) := by
            rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ pow_nonneg (ht₀ i) _),
              ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← pow_add, Pi.add_apply]
          calc
            ((∑' u : {u : Fin l → (ι → ℕ) // ∑ r : Fin l, u r = q₁},
                  ∏ r : Fin l, c₁ (u.1 r)) *
                ENNReal.ofReal (∏ i, t i ^ q₁ i)) *
                (c₁ q₂ * ENNReal.ofReal (∏ i, t i ^ q₂ i))
                = ((∑' u : {u : Fin l → (ι → ℕ) // ∑ r : Fin l, u r = q₁},
                      ∏ r : Fin l, c₁ (u.1 r)) * c₁ q₂) *
                  (ENNReal.ofReal (∏ i, t i ^ q₁ i) * ENNReal.ofReal (∏ i, t i ^ q₂ i)) := by ring
            _ = _ := by rw [hpow_add]
        rw [hlhs, ← Equiv.tsum_eq stepEquiv, tsum_sigma']
        refine tsum_congr fun p ↦ ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun ⟨w, hw⟩ ↦ ?_
        dsimp [stepEquiv]
        have hp : (∑ r : Fin l, w r.castSucc) + w (Fin.last l) = p := by
          rw [← Fin.sum_univ_castSucc, hw]
        have hprod_w : (∏ r : Fin l, c₁ (w r.castSucc)) * c₁ (w (Fin.last l)) =
            ∏ r : Fin (l + 1), c₁ (w r) :=
          (Fin.prod_univ_castSucc (fun r : Fin (l + 1) ↦ c₁ (w r))).symm
        simp_rw [← Pi.add_apply]
        rw [hp, hprod_w]
    have hexp_Scross :
        ENNReal.ofReal (Real.exp S_cross) =
          ∑' p : ι → ℕ, b_cross p * ENNReal.ofReal (∏ i : ι, t i ^ p i) := by
      rw [ofReal_exp_eq_tsum hS_cross_nonneg]
      have hterm_l (l : ℕ) :
          ENNReal.ofReal (S_cross ^ l / (l ! : ℝ)) =
            ENNReal.ofReal ((l ! : ℝ)⁻¹) *
              (∑' p : ι → ℕ, c₁ p * ENNReal.ofReal (∏ i : ι, t i ^ p i)) ^ l := by
        rw [hc₁_tsum, div_eq_inv_mul,
          ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
          ENNReal.ofReal_pow hS_cross_nonneg]
      simp_rw [hterm_l, hpow_tsum, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun p ↦ ?_
      simp_rw [← mul_assoc]
      rw [← ENNReal.tsum_mul_right]
    have hdet_factor :
        (∏ k : κ, (1 - A k * Matrix.diagonal t).det ^ (-α k)) =
          (∏ k : κ,
              (1 - (A k).submatrix (Subtype.val : I → ι) Subtype.val *
                Matrix.diagonal (fun i : I ↦ t i.1)).det ^ (-α k)) *
            (∏ k : κ,
              (1 - (A k).submatrix (Subtype.val : (Iᶜ : Finset ι) → ι) Subtype.val *
                Matrix.diagonal (fun i : (Iᶜ : Finset ι) ↦ t i.1)).det ^ (-α k)) *
            Real.exp S_cross := by
      have hk_factor (k : κ) :
          (1 - A k * Matrix.diagonal t).det ^ (-α k) =
            ((1 - (A k).submatrix (Subtype.val : I → ι) Subtype.val *
                Matrix.diagonal (fun i : I ↦ t i.1)).det ^ (-α k)) *
              ((1 - (A k).submatrix (Subtype.val : (Iᶜ : Finset ι) → ι) Subtype.val *
                Matrix.diagonal (fun i : (Iᶜ : Finset ι) ↦ t i.1)).det ^ (-α k)) *
              Real.exp (α k * ∑' m : ℕ, g_cross k m) := by
        rw [Real.rpow_def_of_pos (hdet_k k).1, Real.rpow_def_of_pos (hdet_I k).1,
          Real.rpow_def_of_pos (hdet_Ic k).1, ← Real.exp_add, ← Real.exp_add, (hg_hasSum k).tsum_eq]
        congr 1
        ring
      simp_rw [hk_factor]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum]
    have hmgf_t := (hmgf t ht₀ (fun i ↦ (ht₁ i).trans_le hr₁_le_r₀)).2
    have hmgf_I_t := (hmgf_sub I (fun i ↦ t i.1) (fun i ↦ ht₀ i.1) (fun i ↦ ht₁ i.1)).2
    have hmgf_Ic_t := (hmgf_sub Iᶜ (fun i ↦ t i.1) (fun i ↦ ht₀ i.1) (fun i ↦ ht₁ i.1)).2
    have hpos_I : 0 ≤ ∫ ω, Real.exp (∑ i : I, t i.1 * Z i.1 ω) ∂P :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hpos_Ic : 0 ≤ ∫ ω, Real.exp (∑ i : (Iᶜ : Finset ι), t i.1 * Z i.1 ω) ∂P :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    rw [hmgf_t, hdet_factor, ← hmgf_I_t, ← hmgf_Ic_t,
      ENNReal.ofReal_mul (mul_nonneg hpos_I hpos_Ic), ENNReal.ofReal_mul hpos_I, hexp_Scross]
  let δ : (ι → ℕ) → ℝ≥0∞ := fun p ↦
    ∑' kl : {kl : (ι → ℕ) × (ι → ℕ) // kl.1 + kl.2 = p ∧ kl.2 ≠ 0},
      a_prod kl.1.1 * b_cross kl.1.2
  have hcoeff_eq : ∀ p : ι → ℕ, a_full p = a_prod p + δ p := by
    refine eq_of_tsum_prod_pow_eq_ennreal hr₁_pos (fun t ht₀ ht₁ ↦ ?_) (fun t ht₀ ht₁ ↦ ?_)
    · have hlhs := hser_full t ht₀ ht₁
      rw [hcross_eq t ht₀ ht₁, hprod_series_eq t ht₀ ht₁] at hlhs
      have hprod_ofReal (p : ι → ℕ) :
          ENNReal.ofReal (∏ i : ι, t i ^ p i) = ∏ i : ι, (ENNReal.ofReal (t i)) ^ p i := by
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ pow_nonneg (ht₀ i) _]
        exact Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_pow (ht₀ i) (p i)
      simp_rw [hprod_ofReal] at hlhs ⊢
      rw [← hlhs, tsum_mul_tsum_pi_ennreal_eq_add, hb_cross_zero]
      refine tsum_congr fun p ↦ ?_
      rw [mul_one]
    · rw [← hser_full t ht₀ ht₁]
      exact ENNReal.ofReal_lt_top
  have hn_le : a_prod n ≤ a_full n := by
    rw [hcoeff_eq n]
    exact le_self_add
  have hae_all : ∀ᵐ ω ∂P, ∀ i : ι, 0 ≤ Z i ω := ae_all_iff.mpr hZ_nonneg
  have hnn_full : 0 ≤ ∫ ω, (∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ))) ∂P :=
    integral_nonneg_of_ae (by
      filter_upwards [hae_all] with ω hω
      exact Finset.prod_nonneg fun i _ ↦
        div_nonneg (pow_nonneg (hω i) _) (Nat.cast_nonneg _))
  have hreal_le :
      (∫ ω, (∏ i : I, (Z i.1 ω ^ n i.1 / ((n i.1)! : ℝ))) ∂P) *
        (∫ ω, (∏ i : (Iᶜ : Finset ι), (Z i.1 ω ^ n i.1 / ((n i.1)! : ℝ))) ∂P) ≤
        ∫ ω, (∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ))) ∂P :=
    (ENNReal.ofReal_le_ofReal_iff hnn_full).mp hn_le
  have hclear_sub (J : Finset ι) :
      (∫ ω, (∏ i : J, (Z i.1 ω ^ n i.1 / ((n i.1)! : ℝ))) ∂P) *
        (∏ i ∈ J, ((n i)! : ℝ)) =
        ∫ ω, (∏ i ∈ J, Z i ω ^ n i) ∂P := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Finset.prod_coe_sort J (fun i ↦ Z i ω ^ n i / ((n i)! : ℝ)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hclear_full :
      (∫ ω, (∏ i : ι, (Z i ω ^ n i / ((n i)! : ℝ))) ∂P) *
        (∏ i : ι, ((n i)! : ℝ)) =
        ∫ ω, (∏ i : ι, Z i ω ^ n i) ∂P := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hfac_pos : 0 ≤ ∏ i : ι, ((n i)! : ℝ) :=
    Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hmul_le := mul_le_mul_of_nonneg_right hreal_le hfac_pos
  have hlhs_eq :
      ((∫ ω, (∏ i : I, (Z i.1 ω ^ n i.1 / ((n i.1)! : ℝ))) ∂P) *
        (∫ ω, (∏ i : (Iᶜ : Finset ι), (Z i.1 ω ^ n i.1 / ((n i.1)! : ℝ))) ∂P)) *
        (∏ i : ι, ((n i)! : ℝ)) =
      (∫ ω, (∏ i ∈ I, Z i ω ^ n i) ∂P) * (∫ ω, (∏ i ∈ Iᶜ, Z i ω ^ n i) ∂P) := by
    rw [← Finset.prod_mul_prod_compl I (fun i ↦ ((n i)! : ℝ))]
    calc
      ((∫ ω, (∏ i : I, (Z i.1 ω ^ n i.1 / ((n i.1)! : ℝ))) ∂P) *
          (∫ ω, (∏ i : (Iᶜ : Finset ι), (Z i.1 ω ^ n i.1 / ((n i.1)! : ℝ))) ∂P)) *
          ((∏ i ∈ I, ((n i)! : ℝ)) * (∏ i ∈ Iᶜ, ((n i)! : ℝ)))
          = ((∫ ω, (∏ i : I, (Z i.1 ω ^ n i.1 / ((n i.1)! : ℝ))) ∂P) *
              (∏ i ∈ I, ((n i)! : ℝ))) *
            ((∫ ω, (∏ i : (Iᶜ : Finset ι), (Z i.1 ω ^ n i.1 / ((n i.1)! : ℝ))) ∂P) *
              (∏ i ∈ Iᶜ, ((n i)! : ℝ))) := by ring
      _ = (∫ ω, (∏ i ∈ I, Z i ω ^ n i) ∂P) * (∫ ω, (∏ i ∈ Iᶜ, Z i ω ^ n i) ∂P) := by
            rw [hclear_sub I, hclear_sub Iᶜ]
  rwa [hlhs_eq, hclear_full] at hmul_le

namespace HasMultivariateGammaLaw

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {X : ι → Ω → ℝ} {α : ℝ} {A : Matrix ι ι ℝ} {P : Measure Ω}

/-- Every mixed polynomial moment `ω ↦ ∏ i ∈ s, X i ω ^ n i` of a multivariate gamma random vector
is integrable. -/
theorem integrable_prod_pow (h : HasMultivariateGammaLaw X α A P) (s : Finset ι) (n : ι → ℕ) :
    Integrable (fun ω ↦ ∏ i ∈ s, X i ω ^ n i) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  rcases h.exists_mgf_eq with ⟨ε, hε, hmgf⟩
  exact (integrable_prod_pow_and_mgf_series_of_mgf_local h.aemeasurable h.ae_nonneg hε
    (fun t ht₀ htε ↦ (hmgf t fun i ↦ by rw [abs_of_nonneg (ht₀ i)]; exact htε i).1)).1 s n

/-- **Strong moment product inequality for multivariate gamma distributions (nonnegative entries)**:
if `HasMultivariateGammaLaw X α A P` and all entries of `A` are nonnegative, then for every
subset `I : Finset ι` and exponent vector `n : ι → ℕ`,
`(∫ ω, ∏ i ∈ I, X i ω ^ n i ∂P) * (∫ ω, ∏ i ∈ Iᶜ, X i ω ^ n i ∂P) ≤ ∫ ω, ∏ i, X i ω ^ n i ∂P`. -/
theorem strong_moment_mul_le_of_nonneg_entries (h : HasMultivariateGammaLaw X α A P)
    (hA_nonneg : ∀ i j, 0 ≤ A i j) (I : Finset ι) (n : ι → ℕ) :
    (∫ ω, (∏ i ∈ I, X i ω ^ n i) ∂P) * (∫ ω, (∏ i ∈ Iᶜ, X i ω ^ n i) ∂P) ≤
      ∫ ω, (∏ i : ι, X i ω ^ n i) ∂P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  rcases h.exists_mgf_eq with ⟨ε, hε, hmgf⟩
  refine strong_moment_mul_le_of_mgf_prod_det (κ := Unit)
    h.aemeasurable h.ae_nonneg (α := fun _ ↦ α) (fun _ ↦ h.shape_nonneg)
    (A := fun _ ↦ A) (fun _ ↦ h.posSemidef) (fun _ ↦ hA_nonneg) hε
    (fun t ht₀ htε ↦ ?_) I n
  rcases hmgf t (fun i ↦ by rw [abs_of_nonneg (ht₀ i)]; exact htε i) with ⟨hint, hval⟩
  exact ⟨hint, by simpa using hval⟩

/-- **Strong moment product inequality for multivariate gamma distributions**: if
`HasMultivariateGammaLaw X α A P` and there exists a diagonal sign matrix `S` such that all
off-diagonal entries of `S * A * S` are nonnegative, then for every subset `I : Finset ι` and
exponent vector `n : ι → ℕ`,
`(∫ ω, ∏ i ∈ I, X i ω ^ n i ∂P) * (∫ ω, ∏ i ∈ Iᶜ, X i ω ^ n i ∂P) ≤ ∫ ω, ∏ i, X i ω ^ n i ∂P`. -/
theorem strong_moment_mul_le (h : HasMultivariateGammaLaw X α A P)
    (hS : ∃ S : Matrix ι ι ℝ, PaperLib.Matrix.IsDiagSignMatrix S ∧
      ∀ i j, i ≠ j → 0 ≤ (S * A * S) i j)
    (I : Finset ι) (n : ι → ℕ) :
    (∫ ω, (∏ i ∈ I, X i ω ^ n i) ∂P) * (∫ ω, (∏ i ∈ Iᶜ, X i ω ^ n i) ∂P) ≤
      ∫ ω, (∏ i : ι, X i ω ^ n i) ∂P := by
  rcases hS with ⟨S, hS_sign, hS_off⟩
  have hconj := h.conj_diagSignMatrix hS_sign
  have hS_all : ∀ i j, 0 ≤ (S * A * S) i j :=
    (hS_sign.forall_nonneg_conj_iff h.posSemidef).mpr hS_off
  exact hconj.strong_moment_mul_le_of_nonneg_entries hS_all I n

/-- **Weak moment product inequality for multivariate gamma distributions**: if
`HasMultivariateGammaLaw X α A P` and there exists a diagonal sign matrix `S` such that all
off-diagonal entries of `S * A * S` are nonnegative, then for every `n : ι → ℕ`,
`(∏ i : ι, ∫ ω, X i ω ^ n i ∂P) ≤ ∫ ω, (∏ i : ι, X i ω ^ n i) ∂P`. -/
theorem prod_moment_le (h : HasMultivariateGammaLaw X α A P)
    (hS : ∃ S : Matrix ι ι ℝ, PaperLib.Matrix.IsDiagSignMatrix S ∧
      ∀ i j, i ≠ j → 0 ≤ (S * A * S) i j)
    (n : ι → ℕ) :
    (∏ i : ι, ∫ ω, X i ω ^ n i ∂P) ≤ ∫ ω, (∏ i : ι, X i ω ^ n i) ∂P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hsub : ∀ J : Finset ι,
      (∏ i ∈ J, ∫ ω, X i ω ^ n i ∂P) ≤ ∫ ω, (∏ i ∈ J, X i ω ^ n i) ∂P := by
    intro J
    induction J using Finset.induction with
    | empty => simp
    | insert i₀ s hi₀ ih =>
      rw [Finset.prod_insert hi₀]
      have hae_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω := h.ae_nonneg
      have hi₀_nn : 0 ≤ ∫ ω, X i₀ ω ^ n i₀ ∂P :=
        integral_nonneg_of_ae (by filter_upwards [hae_nn i₀] with ω hω using pow_nonneg hω _)
      have hprod_le :
          (∫ ω, X i₀ ω ^ n i₀ ∂P) * (∏ i ∈ s, ∫ ω, X i ω ^ n i ∂P) ≤
            (∫ ω, X i₀ ω ^ n i₀ ∂P) * (∫ ω, (∏ i ∈ s, X i ω ^ n i) ∂P) :=
        mul_le_mul_of_nonneg_left ih hi₀_nn
      let J' := insert i₀ s
      let f : J' → ι := Subtype.val
      have hf : Function.Injective f := Subtype.val_injective
      have hJ' : HasMultivariateGammaLaw (fun k ω ↦ X (f k) ω) α (A.submatrix f f) P :=
        h.submatrix hf
      rcases hS with ⟨S, hS_sign, hS_off⟩
      rcases PaperLib.Matrix.isDiagSignMatrix_iff.mp hS_sign with ⟨sv, hsv, rfl⟩
      let S' : Matrix J' J' ℝ := Matrix.diagonal (fun k ↦ sv (f k))
      have hS'_sign : PaperLib.Matrix.IsDiagSignMatrix S' :=
        PaperLib.Matrix.isDiagSignMatrix_diagonal_iff.mpr fun k ↦ hsv (f k)
      have hS'_off : ∀ k₁ k₂ : J', k₁ ≠ k₂ → 0 ≤ (S' * A.submatrix f f * S') k₁ k₂ := by
        intro k₁ k₂ hne
        have hne' : f k₁ ≠ f k₂ := fun heq ↦ hne (hf heq)
        have hval := hS_off (f k₁) (f k₂) hne'
        simpa [S', Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply] using hval
      let I₀ : Finset J' := {⟨i₀, Finset.mem_insert_self i₀ s⟩}
      have hstrong := hJ'.strong_moment_mul_le ⟨S', hS'_sign, hS'_off⟩ I₀ (fun k ↦ n (f k))
      have hI₀_eq :
          (∫ ω, (∏ k ∈ I₀, X (f k) ω ^ n (f k)) ∂P) = ∫ ω, X i₀ ω ^ n i₀ ∂P := by
        simp [I₀, f]
      have hI₀c_eq :
          (∫ ω, (∏ k ∈ I₀ᶜ, X (f k) ω ^ n (f k)) ∂P) = ∫ ω, (∏ i ∈ s, X i ω ^ n i) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        have himg : (I₀ᶜ : Finset J').image f = s := by
          ext j
          simp only [I₀, f, Finset.mem_image, Finset.mem_compl, Finset.mem_singleton,
            Subtype.ext_iff]
          constructor
          · rintro ⟨⟨x, hx⟩, hne, rfl⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact (hne rfl).elim
            · exact hxs
          · intro hj
            exact ⟨⟨j, Finset.mem_insert_of_mem hj⟩, fun hjeq ↦ hi₀ (hjeq ▸ hj), rfl⟩
        dsimp only
        rw [← himg, Finset.prod_image fun a _ b _ hab ↦ hf hab]
      have huniv_eq :
          (∫ ω, (∏ k : J', X (f k) ω ^ n (f k)) ∂P) =
            ∫ ω, (∏ i ∈ J', X i ω ^ n i) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        exact Finset.prod_coe_sort J' fun i ↦ X i ω ^ n i
      rw [hI₀_eq, hI₀c_eq, huniv_eq] at hstrong
      exact hprod_le.trans hstrong
  simpa using hsub Finset.univ

end HasMultivariateGammaLaw

/-- **Strong moment product inequality for independent sums of multivariate gamma vectors**:
let `Y : κ → ι → Ω → ℝ` be a finite family of mutually independent random vectors
(`iIndepFun (fun k ω i ↦ Y k i ω) P`) such that each `Y k` satisfies
`HasMultivariateGammaLaw (Y k) (α k) (A k) P` and there exists a common diagonal sign matrix `S`
for which all off-diagonal entries of `S * A k * S` are nonnegative for every `k : κ`. Then for
the coordinatewise sum `Z i ω := ∑ k : κ, Y k i ω`, every mixed polynomial moment
`ω ↦ ∏ i, Z i ω ^ n i` is integrable and satisfies the strong moment product inequality
`(∫ ω, ∏ i ∈ I, Z i ω ^ n i ∂P) * (∫ ω, ∏ i ∈ Iᶜ, Z i ω ^ n i ∂P) ≤ ∫ ω, ∏ i, Z i ω ^ n i ∂P`
for every `I : Finset ι` and `n : ι → ℕ`. -/
theorem strong_moment_mul_le_sum_indep {ι κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [MeasurableSpace Ω] {P : Measure Ω} {Y : κ → ι → Ω → ℝ} {α : κ → ℝ}
    {A : κ → Matrix ι ι ℝ}
    (hindep : iIndepFun (fun k ω i ↦ Y k i ω) P)
    (hY : ∀ k, HasMultivariateGammaLaw (Y k) (α k) (A k) P)
    (hS : ∃ S : Matrix ι ι ℝ, PaperLib.Matrix.IsDiagSignMatrix S ∧
      ∀ k i j, i ≠ j → 0 ≤ (S * A k * S) i j)
    (I : Finset ι) (n : ι → ℕ) :
    Integrable (fun ω ↦ ∏ i : ι, (∑ k : κ, Y k i ω) ^ n i) P ∧
      (∫ ω, (∏ i ∈ I, (∑ k : κ, Y k i ω) ^ n i) ∂P) *
        (∫ ω, (∏ i ∈ Iᶜ, (∑ k : κ, Y k i ω) ^ n i) ∂P) ≤
        ∫ ω, (∏ i : ι, (∑ k : κ, Y k i ω) ^ n i) ∂P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases hS with ⟨S, hS_sign, hS_off⟩
  let A' : κ → Matrix ι ι ℝ := fun k ↦ S * A k * S
  have hY' (k : κ) : HasMultivariateGammaLaw (Y k) (α k) (A' k) P :=
    (hY k).conj_diagSignMatrix hS_sign
  have hA'_nonneg (k : κ) (i j : ι) : 0 ≤ A' k i j :=
    (hS_sign.forall_nonneg_conj_iff (hY k).posSemidef).mpr (hS_off k) i j
  choose ε hε_pos hmgf_k using fun k ↦ (hY' k).exists_mgf_eq
  let r₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Option κ ↦
    match k with
    | none => 1
    | some k' => ε k')
  have hr₀_pos : 0 < r₀ := by
    rw [Finset.lt_inf'_iff]
    rintro (_ | k) _
    · exact zero_lt_one
    · exact hε_pos k
  have hr₀_le (k : κ) : r₀ ≤ ε k :=
    Finset.inf'_le (f := fun x : Option κ ↦ match x with | none => 1 | some k' => ε k')
      (Finset.mem_univ (some k))
  let Z : ι → Ω → ℝ := fun i ω ↦ ∑ k : κ, Y k i ω
  have hZ_meas (i : ι) : AEMeasurable (Z i) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ (hY k).aemeasurable i
  have hZ_nonneg (i : ι) : ∀ᵐ ω ∂P, 0 ≤ Z i ω := by
    have hae_k : ∀ᵐ ω ∂P, ∀ k : κ, 0 ≤ Y k i ω := ae_all_iff.mpr fun k ↦ (hY k).ae_nonneg i
    filter_upwards [hae_k] with ω hω
    exact Finset.sum_nonneg fun k _ ↦ hω k
  have hmgf_Z (t : ι → ℝ) (ht₀ : ∀ i, 0 ≤ t i) (htr : ∀ i, t i < r₀) :
      Integrable (fun ω ↦ Real.exp (∑ i : ι, t i * Z i ω)) P ∧
        ∫ ω, Real.exp (∑ i : ι, t i * Z i ω) ∂P =
          ∏ k : κ, (1 - A' k * Matrix.diagonal t).det ^ (-α k) := by
    let g : (ι → ℝ) → ℝ := fun v ↦ ∑ i : ι, t i * v i
    have hg_meas : Measurable g :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
    let W : κ → Ω → ℝ := fun k ω ↦ ∑ i : ι, t i * Y k i ω
    have hW_indep : iIndepFun W P := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hW_meas (k : κ) : AEMeasurable (W k) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ((hY k).aemeasurable i).const_mul (t i)
    have ht_bound (k : κ) (i : ι) : |t i| < ε k := by
      rw [abs_of_nonneg (ht₀ i)]
      exact (htr i).trans_le (hr₀_le k)
    have hW_int (k : κ) : Integrable (fun ω ↦ Real.exp (1 * W k ω)) P := by
      simpa [W] using (hmgf_k k t (ht_bound k)).1
    have hsum_Z (ω : Ω) : (∑ i : ι, t i * Z i ω) = ∑ k : κ, W k ω := by
      simp_rw [Z, Finset.mul_sum]
      exact Finset.sum_comm
    have hint_finset : ∀ s : Finset κ,
        Integrable (fun ω ↦ Real.exp (1 * (∑ k ∈ s, W k) ω)) P := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, Pi.zero_apply, mul_zero, Real.exp_zero]
        exact integrable_const 1
      | insert k₀ s hk₀ ih =>
        rw [Finset.sum_insert hk₀]
        have hind_step : W k₀ ⟂ᵢ[P] (∑ k ∈ s, W k) :=
          (hW_indep.indepFun_finsetSum_of_notMem₀ hW_meas hk₀).symm
        exact hind_step.integrable_exp_mul_add (hW_int k₀) ih
    have hint_Z : Integrable (fun ω ↦ Real.exp (∑ i : ι, t i * Z i ω)) P := by
      have h1 := hint_finset Finset.univ
      refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
      simp [hsum_Z ω]
    have hmgf_sum := hW_indep.mgf_sum₀ hW_meas Finset.univ (t := 1)
    have hlhs : mgf (∑ k ∈ (Finset.univ : Finset κ), W k) P 1 =
        ∫ ω, Real.exp (∑ i : ι, t i * Z i ω) ∂P := by
      rw [mgf]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp [hsum_Z ω]
    have hrhs : (∏ k ∈ (Finset.univ : Finset κ), mgf (W k) P 1) =
        ∏ k : κ, (1 - A' k * Matrix.diagonal t).det ^ (-α k) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk_eq := (hmgf_k k t (ht_bound k)).2
      simpa [mgf, W] using hk_eq
    rw [hlhs, hrhs] at hmgf_sum
    exact ⟨hint_Z, hmgf_sum⟩
  refine ⟨?_, ?_⟩
  · exact (integrable_prod_pow_and_mgf_series_of_mgf_local hZ_meas hZ_nonneg hr₀_pos
      (fun t ht₀ htr ↦ (hmgf_Z t ht₀ htr).1)).1 Finset.univ n
  · exact strong_moment_mul_le_of_mgf_prod_det hZ_meas hZ_nonneg
      (fun k ↦ (hY' k).shape_nonneg) (fun k ↦ (hY' k).posSemidef) hA'_nonneg
      hr₀_pos hmgf_Z I n

end StrongMomentInequality

end PaperLib.ProbabilityTheory

end

end
