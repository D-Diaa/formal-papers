module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs

import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.GaussianOSE
import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Column-Submatrix Restriction and Rank-Distortion Lower Bound for Oblivious Subspace Embeddings

This module proves under standard Lean axioms that oblivious subspace embeddings are closed under
column-submatrix restriction and satisfy an explicit rank-distortion row-dimension lower bound
`(1 / 10 ^ 9) * min m (r / ε ^ 2) ≤ s` for `2 ≤ r ≤ m`, `0 < ε < 1 / 2`, and `0 < δ < 1 / 3`:

1. **Column-submatrix restriction (`Matrix.IsObliviousSubspaceEmbedding.submatrix_cols`)**:
   pushing forward an `(r, ε, δ)`-oblivious subspace embedding `μ` on `Matrix (Fin s) (Fin m) ℝ`
   along extraction of the leading `m₀ ≤ m` columns produces an `(r, ε, δ)`-oblivious subspace
   embedding on `Matrix (Fin s) (Fin m₀) ℝ`.
2. **Rank-distortion lower bound
   (`Matrix.IsObliviousSubspaceEmbedding.rank_div_eps_sq_le_of_two_le`)**: combines
   column-submatrix restriction to an intermediate ambient dimension `m₀`, polymorphic standard
   Gaussian Gram concentration via a `(1 / 4)`-net and chi-squared tail bounds, Fubini extraction
   of a deterministic sketch matrix `S`, orthogonal decomposition along a kernel subspace
   `K ≤ ker S.toEuclideanLin`, bilinear polarization of the norm-preservation inequalities, and
   shifted orthonormal inner-product anti-concentration on `stdGaussian K`.

## Main declarations

- `Matrix.IsObliviousSubspaceEmbedding.submatrix_cols`
- `Matrix.IsObliviousSubspaceEmbedding.rank_div_eps_sq_le_of_two_le`
-/

public section

namespace Matrix

open MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator InnerProductSpace ENNReal NNReal

/-! ### 1. Column-submatrix restriction -/

/-- Pushing forward an `(r, ε, δ)`-oblivious subspace embedding on `Matrix (Fin s) (Fin m) ℝ`
along restriction to the first `m₀ ≤ m` columns yields an `(r, ε, δ)`-oblivious subspace embedding
on `Matrix (Fin s) (Fin m₀) ℝ`. -/
theorem IsObliviousSubspaceEmbedding.submatrix_cols {s m m₀ r : ℕ}
    {μ : MeasureTheory.Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) (hm₀ : m₀ ≤ m) :
    IsObliviousSubspaceEmbedding
      (μ.map (fun S : Matrix (Fin s) (Fin m) ℝ ↦ S.submatrix id (Fin.castLE hm₀))) r ε δ := by
  have hprob_μ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let f : Matrix (Fin s) (Fin m) ℝ → Matrix (Fin s) (Fin m₀) ℝ :=
    fun S ↦ S.submatrix id (Fin.castLE hm₀)
  have hf_cont : Continuous f :=
    continuous_matrix fun i j ↦ (continuous_apply (Fin.castLE hm₀ j)).comp (continuous_apply i)
  have hf_meas : Measurable f := hf_cont.measurable
  have hprob_map : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr hprob_μ
  let J : Matrix (Fin m) (Fin m₀) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hm₀)
  have hJ_ortho : Jᵀ * J = 1 := by
    ext j₁ j₂
    simp [J, Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hm₀).eq_iff]
  have hf_mul (S : Matrix (Fin s) (Fin m) ℝ) : f S = S * J := by
    ext i j
    simp [f, J, Matrix.mul_apply, Matrix.one_apply]
  rw [isObliviousSubspaceEmbedding_iff_orthonormal_cols] at hμ ⊢
  refine ⟨hprob_map, hμ.2.1, hμ.2.2.1, hμ.2.2.2.1, hμ.2.2.2.2.1, fun U hU ↦ ?_⟩
  have hJU_ortho : (J * U)ᵀ * (J * U) = 1 := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᵀ, hJ_ortho, Matrix.mul_one, hU]
  have hgood_meas : MeasurableSet
      {T : Matrix (Fin s) (Fin m₀) ℝ |
        T.IsNormSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε} :=
    measurableSet_setOf_isNormSubspaceEmbedding _ ε
  have hsub :
      {S : Matrix (Fin s) (Fin m) ℝ |
        S.IsNormSubspaceEmbedding (LinearMap.range (J * U).toEuclideanLin) ε} ⊆
      f ⁻¹' {T : Matrix (Fin s) (Fin m₀) ℝ |
        T.IsNormSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε} := by
    intro S hS
    refine ⟨hS.nonneg, hS.lt_one, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hnorm_U : ‖U.toEuclideanLin x‖ = ‖x‖ := by
      have hq := U.inner_toEuclideanLin_toEuclideanLin 1 x
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        conjTranspose_eq_transpose_of_trivial, hU] at hq
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq
    have hnorm_JU : ‖(J * U).toEuclideanLin x‖ = ‖x‖ := by
      have hq := (J * U).inner_toEuclideanLin_toEuclideanLin 1 x
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        conjTranspose_eq_transpose_of_trivial, hJU_ortho] at hq
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq
    have hmem : (J * U).toEuclideanLin x ∈ LinearMap.range (J * U).toEuclideanLin := ⟨x, rfl⟩
    have hb := hS.2.2 ((J * U).toEuclideanLin x) hmem
    have hact : (f S).toEuclideanLin (U.toEuclideanLin x) =
        S.toEuclideanLin ((J * U).toEuclideanLin x) := by
      rw [hf_mul S]
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rwa [hact, hnorm_U, ← hnorm_JU]
  have hmap_eq :
      (μ.map f).real {T : Matrix (Fin s) (Fin m₀) ℝ |
        T.IsNormSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε} =
      μ.real (f ⁻¹' {T : Matrix (Fin s) (Fin m₀) ℝ |
        T.IsNormSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε}) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hf_meas hgood_meas]
  rw [hmap_eq]
  exact (hμ.2.2.2.2.2 (J * U) hJU_ortho).trans (measureReal_mono hsub)

/-! ### 2. Gaussian Gram concentration and ball anti-concentration helpers -/

section RankHelpers

private lemma exists_finrank_eq_submodule_euclidean {m r : ℕ} (hrm : r ≤ m) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin m)), Module.finrank ℝ W = r := by
  let v : Fin r → EuclideanSpace ℝ (Fin m) :=
    fun j ↦ EuclideanSpace.single (Fin.castLE hrm j) (1 : ℝ)
  have hv_lin : LinearIndependent ℝ v := by
    have hb := (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.linearIndependent.comp
      (Fin.castLE hrm) (Fin.castLE_injective hrm)
    convert hb using 1
    funext j
    simp [v, EuclideanSpace.basisFun_apply]
  refine ⟨Submodule.span ℝ (Set.range v), ?_⟩
  rw [finrank_span_eq_card hv_lin, Fintype.card_fin]

private lemma isObliviousSubspaceEmbedding_rank_le {m s r : ℕ}
    {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) (hrm : r ≤ m) (hδ1 : δ < 1) :
    r ≤ s := by
  obtain ⟨W, hW⟩ := exists_finrank_eq_submodule_euclidean hrm
  have hpos : 0 < μ.real {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε} :=
    lt_of_lt_of_le (sub_pos.mpr hδ1) (hμ.prob_subspace_ge hW)
  have hne : {S : Matrix (Fin s) (Fin m) ℝ | S.IsNormSubspaceEmbedding W ε}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨S, hS⟩ := hne
  have hinj : Function.Injective (S.toEuclideanLin.domRestrict W) :=
    fun ⟨_x, hx⟩ ⟨_y, hy⟩ hxy ↦ Subtype.ext (hS.injOn hx hy hxy)
  have hfin : Module.finrank ℝ W ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin s)) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rwa [hW, finrank_euclideanSpace_fin] at hfin

private lemma exists_slice_le_of_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (hE : MeasurableSet E) {δ : ℝ}
    (hprod : (μ.prod ν) E ≤ ENNReal.ofReal δ) :
    ∃ a : α, ν (Prod.mk a ⁻¹' E) ≤ ENNReal.ofReal δ := by
  by_contra hnot
  push Not at hnot
  let g : α → ℝ≥0∞ := fun a ↦ ν (Prod.mk a ⁻¹' E) - ENNReal.ofReal δ
  have hf_meas : Measurable (fun a : α ↦ ν (Prod.mk a ⁻¹' E)) :=
    measurable_measure_prodMk_left hE
  have hg_meas : Measurable g := hf_meas.sub measurable_const
  have hadd : ∀ a : α, ν (Prod.mk a ⁻¹' E) = ENNReal.ofReal δ + g a := fun a ↦
    (add_tsub_cancel_of_le (hnot a).le).symm
  have hint : ∫⁻ a, ν (Prod.mk a ⁻¹' E) ∂μ = ENNReal.ofReal δ + ∫⁻ a, g a ∂μ := by
    calc
      ∫⁻ a, ν (Prod.mk a ⁻¹' E) ∂μ = ∫⁻ a, (ENNReal.ofReal δ + g a) ∂μ :=
        lintegral_congr hadd
      _ = (∫⁻ _ : α, ENNReal.ofReal δ ∂μ) + ∫⁻ a, g a ∂μ :=
        lintegral_add_left measurable_const _
      _ = ENNReal.ofReal δ + ∫⁻ a, g a ∂μ := by
        rw [lintegral_const, measure_univ, mul_one]
  rw [Measure.prod_apply hE, hint] at hprod
  have hg0 : ∫⁻ a, g a ∂μ = 0 := by
    have hle : ENNReal.ofReal δ + ∫⁻ a, g a ∂μ ≤ ENNReal.ofReal δ + 0 := by
      simpa using hprod
    exact nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle)
  have hae : g =ᵐ[μ] 0 := (lintegral_eq_zero_iff hg_meas).mp hg0
  have hne : ∃ a : α, g a = 0 := by
    by_contra hall
    push Not at hall
    have hzero : μ Set.univ = 0 := by
      have hsub : (Set.univ : Set α) ⊆ {a | g a ≠ 0} := fun a _ ↦ hall a
      exact measure_mono_null hsub hae
    rw [measure_univ] at hzero
    exact one_ne_zero hzero
  obtain ⟨a, ha⟩ := hne
  have hpos : 0 < g a := tsub_pos_of_lt (hnot a)
  exact hpos.ne' ha

private lemma integrable_id_chiSquaredMeasure (d : ℕ) :
    Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.cast_zero, TauCeti.Probability.chiSquaredMeasure_zero]
    exact integrable_dirac (by simp)
  · have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hq : -((d : ℝ) / 2) < (1 : ℝ) := by linarith
    have hrpow : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ))
        (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hdpos 1).mpr hq
    refine hrpow.congr ?_
    filter_upwards [TauCeti.Probability.ae_nonneg_chiSquaredMeasure (d : ℝ)] with x _
    exact Real.rpow_one x

private lemma chiSquaredMeasure_ge_le_div {d : ℕ} {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real {x : ℝ | t ≤ x} ≤ (d : ℝ) / t := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (TauCeti.Probability.ae_nonneg_chiSquaredMeasure (d : ℝ))
    (integrable_id_chiSquaredMeasure d) t
  rw [TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg d)] at hmarkov
  have hle : t * (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real {x : ℝ | t ≤ x} ≤
      (d : ℝ) := by
    simpa [Measure.real_def] using hmarkov
  exact (le_div_iff₀' ht).mpr hle

private lemma stdGaussian_real_norm_sq_preimage {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : Set ℝ} (hS : MeasurableSet S) :
    (stdGaussian E).real {x : E | ‖x‖ ^ 2 ∈ S} =
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ E : ℝ)).real S := by
  rw [← TauCeti.Probability.stdGaussian_map_norm_sq E, Measure.real_def, Measure.real_def,
    Measure.map_apply (measurable_norm.pow_const 2) hS]
  rfl

private lemma map_add_prod_stdGaussian_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : Submodule ℝ E) :
    ((stdGaussian Kᗮ).prod (stdGaussian K)).map (fun p : Kᗮ × K ↦ (p.1 : E) + (p.2 : E)) =
      stdGaussian E := by
  let F : Bool → Submodule ℝ E := fun b ↦ if b then Kᗮ else K
  have hF : Pairwise fun i j : Bool ↦ F i ⟂ F j := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact Submodule.isOrtho_orthogonal_right K
    · exact Submodule.isOrtho_orthogonal_left K
    · exact absurd rfl hij
  have hindep :
      IndepFun (Kᗮ.orthogonalProjectionOnto) (K.orthogonalProjectionOnto) (stdGaussian E) := by
    have hi := TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian F hF
    simpa [F] using hi.indepFun (show true ≠ false by decide)
  have hprod :
      (stdGaussian E).map
          (fun x ↦ (Kᗮ.orthogonalProjectionOnto x, K.orthogonalProjectionOnto x)) =
        (stdGaussian Kᗮ).prod (stdGaussian K) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      Kᗮ.orthogonalProjectionOnto.continuous.measurable.aemeasurable
      K.orthogonalProjectionOnto.continuous.measurable.aemeasurable] at hindep
    rw [hindep, Submodule.map_orthogonalProjectionOnto_stdGaussian,
      Submodule.map_orthogonalProjectionOnto_stdGaussian]
  have hadd_meas : Measurable (fun p : Kᗮ × K ↦ (p.1 : E) + (p.2 : E)) :=
    (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd) |>.measurable
  have hproj_meas :
      Measurable (fun x : E ↦ (Kᗮ.orthogonalProjectionOnto x, K.orthogonalProjectionOnto x)) :=
    Kᗮ.orthogonalProjectionOnto.continuous.measurable.prodMk
      K.orthogonalProjectionOnto.continuous.measurable
  rw [← hprod, Measure.map_map hadd_meas hproj_meas]
  have hcomp :
      (fun p : Kᗮ × K ↦ (p.1 : E) + (p.2 : E)) ∘
        (fun x : E ↦ (Kᗮ.orthogonalProjectionOnto x, K.orthogonalProjectionOnto x)) = id := by
    funext x
    simp only [Function.comp_apply, id_eq]
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := K) x
    rw [add_comm] at hsum
    simp [Submodule.coe_orthogonalProjectionOnto_apply]
  rw [hcomp, Measure.map_id]

private lemma map_pi_stdGaussian_linearCombination {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    (Measure.pi (fun _ : Fin n ↦ stdGaussian E)).map
        (fun x : Fin n → E ↦ ∑ j : Fin n, u j • x j) =
      stdGaussian E := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let μ : Measure (Fin n → E) := Measure.pi (fun _ : Fin n ↦ stdGaussian E)
  let f : (Fin n → E) → E := fun x ↦ ∑ j : Fin n, u j • x j
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hf_cont.measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun z : E ↦ Complex.exp (⟪z, t⟫_ℝ * Complex.I))
      (μ.map f))]
  have hrew : (fun x : Fin n → E ↦ Complex.exp (⟪f x, t⟫_ℝ * Complex.I)) =
      fun x : Fin n → E ↦ ∏ j : Fin n, Complex.exp (⟪x j, u j • t⟫_ℝ * Complex.I) := by
    funext x
    simp only [f, sum_inner, real_inner_smul_left, real_inner_smul_right,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Complex.exp_sum]
  rw [hrew, integral_fintype_prod_eq_prod
    (f := fun (j : Fin n) (y : E) ↦ Complex.exp (⟪y, u j • t⟫_ℝ * Complex.I))]
  have hterm : ∀ j : Fin n,
      (∫ y : E, Complex.exp (⟪y, u j • t⟫_ℝ * Complex.I) ∂stdGaussian E) =
        Complex.exp (-((u j : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 / 2)) := fun j ↦ by
    have hnorm : (‖u j • t‖ : ℂ) ^ 2 = (u j : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, Complex.ofReal_mul, mul_pow,
        ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    rw [← charFun_apply, charFun_stdGaussian, hnorm]
    congr 1
    ring
  simp_rw [hterm, ← Complex.exp_sum]
  have hu_sq : ∑ j : Fin n, u j ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hsum_eq : ∑ j : Fin n, -((u j : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 / 2) =
      -((‖t‖ : ℂ) ^ 2 / 2) := by
    calc ∑ j : Fin n, -((u j : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 / 2)
        = -((∑ j : Fin n, (u j : ℂ) ^ 2) * (‖t‖ : ℂ) ^ 2 / 2) := by
            simp only [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      _ = -(((∑ j : Fin n, u j ^ 2 : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2 / 2) := by
            push_cast
            rfl
      _ = -((‖t‖ : ℂ) ^ 2 / 2) := by rw [hu_sq, Complex.ofReal_one, one_mul]
  rw [hsum_eq, charFun_stdGaussian]
  congr 1
  ring

private lemma pi_stdGaussian_gram_bad_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 1 ≤ n) (hdim : 999 * n ≤ Module.finrank ℝ E) :
    (Measure.pi (fun _ : Fin n ↦ stdGaussian E)).real
      {x : Fin n → E |
        ¬ ∀ a : EuclideanSpace ℝ (Fin n),
          (1 / 2 : ℝ) * Real.sqrt (Module.finrank ℝ E : ℝ) * ‖a‖ ≤ ‖∑ j, a j • x j‖ ∧
          ‖∑ j, a j • x j‖ ≤ (3 / 2 : ℝ) * Real.sqrt (Module.finrank ℝ E : ℝ) * ‖a‖} ≤ 1 / 200 := by
  let D : ℕ := Module.finrank ℝ E
  have hD_ge : 999 ≤ D := le_trans (by omega : 999 ≤ 999 * n) hdim
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hsqrtD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  let b := stdOrthonormalBasis ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) := b.repr
  let M : (Fin n → E) → Matrix (Fin D) (Fin n) ℝ := fun x ↦
    Matrix.of fun i j ↦ (1 / Real.sqrt (D : ℝ)) * (e (x j)).ofLp i
  have hM_apply (x : Fin n → E) (a : EuclideanSpace ℝ (Fin n)) :
      (M x).toEuclideanLin a = e ((1 / Real.sqrt (D : ℝ)) • ∑ j : Fin n, a j • x j) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [M, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.of_apply,
      map_smul, map_sum, PiLp.smul_apply, smul_eq_mul]
    change ∑ j : Fin n, (1 / Real.sqrt (D : ℝ)) * (e (x j)).ofLp i * a j =
      (1 / Real.sqrt (D : ℝ)) * (∑ j : Fin n, a j • e (x j)).ofLp i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hM_norm (x : Fin n → E) (a : EuclideanSpace ℝ (Fin n)) :
      ‖(M x).toEuclideanLin a‖ = (1 / Real.sqrt (D : ℝ)) * ‖∑ j : Fin n, a j • x j‖ := by
    rw [hM_apply, e.norm_map, norm_smul, Real.norm_of_nonneg (by positivity)]
  obtain ⟨N, hN_card, hN_unit, hN_net⟩ := exists_unitSphere_quarter_net n
  let badSet : EuclideanSpace ℝ (Fin n) → Set (Fin n → E) := fun u ↦
    {x | ‖(M x).toEuclideanLin u‖ ^ 2 < 1 - 1 / 4 ∨ 1 + 1 / 4 < ‖(M x).toEuclideanLin u‖ ^ 2}
  let badTarget : Set (Fin n → E) :=
    {x : Fin n → E |
      ¬ ∀ a : EuclideanSpace ℝ (Fin n),
        (1 / 2 : ℝ) * Real.sqrt (D : ℝ) * ‖a‖ ≤ ‖∑ j, a j • x j‖ ∧
        ‖∑ j, a j • x j‖ ≤ (3 / 2 : ℝ) * Real.sqrt (D : ℝ) * ‖a‖}
  have hsub : badTarget ⊆ ⋃ u ∈ N, badSet u := by
    intro x hx
    by_contra hnot
    apply hx
    have hM_net : ∀ u ∈ N, |‖(M x).toEuclideanLin u‖ ^ 2 - 1| ≤ (1 / 2 : ℝ) / 2 := by
      intro u hu
      have hxu : x ∉ badSet u := fun hc ↦ hnot (Set.mem_iUnion₂.mpr ⟨u, hu, hc⟩)
      simp only [badSet, Set.mem_ofPred_eq, not_or, not_lt] at hxu
      exact abs_le.mpr ⟨by linarith [hxu.1], by linarith [hxu.2]⟩
    have hH : ‖(M x)ᵀ * M x - 1‖ ≤ 1 / 2 :=
      l2_opNorm_sub_one_le_of_net (M x) hN_unit hN_net (by norm_num) hM_net
    have hU : (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1 = 1 := by simp
    have hH1 : ‖(M x * (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ *
        (M x * (1 : Matrix (Fin n) (Fin n) ℝ)) - 1‖ ≤ 1 / 2 := by
      rw [Matrix.mul_one]
      exact hH
    have hSE := isNormSubspaceEmbedding_of_l2_opNorm_sub_one_le (S := M x)
      (U := (1 : Matrix (Fin n) (Fin n) ℝ)) hU (by norm_num) (by norm_num) hH1
    intro a
    have ha_mem : a ∈ LinearMap.range (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin :=
      ⟨a, by simp [toEuclideanLin, toLpLin_one]⟩
    have ha := hSE.2.2 a ha_mem
    rw [hM_norm] at ha
    have hlo : (1 / 2 : ℝ) * Real.sqrt (D : ℝ) * ‖a‖ ≤ ‖∑ j, a j • x j‖ := by
      have hmul := mul_le_mul_of_nonneg_left ha.1 hsqrtD_pos.le
      have hcancel : Real.sqrt (D : ℝ) * ((1 / Real.sqrt (D : ℝ)) * ‖∑ j, a j • x j‖) =
          ‖∑ j, a j • x j‖ := by field_simp [hsqrtD_pos.ne']
      rw [hcancel] at hmul
      linarith [hmul]
    have hhi : ‖∑ j, a j • x j‖ ≤ (3 / 2 : ℝ) * Real.sqrt (D : ℝ) * ‖a‖ := by
      have hmul := mul_le_mul_of_nonneg_left ha.2 hsqrtD_pos.le
      have hcancel : Real.sqrt (D : ℝ) * ((1 / Real.sqrt (D : ℝ)) * ‖∑ j, a j • x j‖) =
          ‖∑ j, a j • x j‖ := by field_simp [hsqrtD_pos.ne']
      rw [hcancel] at hmul
      linarith [hmul]
    exact ⟨hlo, hhi⟩
  let μ : Measure (Fin n → E) := Measure.pi (fun _ : Fin n ↦ stdGaussian E)
  have : IsProbabilityMeasure μ :=
    show IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ stdGaussian E) from inferInstance
  have hbad_u : ∀ u ∈ N, μ.real (badSet u) ≤
      2 * Real.exp (-(D : ℝ) * ((1 / 4 : ℝ) ^ 2 / 2 - (1 / 4 : ℝ) ^ 3 / 3) / 2) :=
    fun u hu ↦ by
    let f : (Fin n → E) → E := fun x ↦ ∑ j : Fin n, u j • x j
    have hf_cont : Continuous f := by
      dsimp only [f]
      fun_prop
    have hmap_lin : μ.map f = stdGaussian E := map_pi_stdGaussian_linearCombination (hN_unit u hu)
    have hmap_sq : μ.map (fun x ↦ ‖f x‖ ^ 2) = TauCeti.Probability.chiSquaredMeasure (D : ℝ) := by
      rw [show (fun x ↦ ‖f x‖ ^ 2) = (fun y : E ↦ ‖y‖ ^ 2) ∘ f from rfl,
        ← Measure.map_map (measurable_norm.pow_const 2) hf_cont.measurable,
        hmap_lin, TauCeti.Probability.stdGaussian_map_norm_sq E]
    let S_tail : Set ℝ := {z : ℝ | z < (1 - 1 / 4) * (D : ℝ) ∨ (1 + 1 / 4) * (D : ℝ) < z}
    have hS_meas : MeasurableSet S_tail :=
      (isOpen_lt continuous_id continuous_const).union
        (isOpen_lt continuous_const continuous_id) |>.measurableSet
    have hbad_eq : badSet u = (fun x ↦ ‖f x‖ ^ 2) ⁻¹' S_tail := by
      ext x
      simp only [badSet, S_tail, Set.mem_preimage, Set.mem_ofPred_eq, hM_norm]
      have hsq : ((1 / Real.sqrt (D : ℝ)) * ‖f x‖) ^ 2 = ‖f x‖ ^ 2 / (D : ℝ) := by
        rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hD_pos.le, mul_comm, ← div_eq_mul_inv]
      rw [hsq, div_lt_iff₀ hD_pos, lt_div_iff₀ hD_pos]
    have hmeas_sq : Measurable (fun x : Fin n → E ↦ ‖f x‖ ^ 2) :=
      ((continuous_pow 2).comp hf_cont.norm).measurable
    rw [hbad_eq, Measure.real_def, ← Measure.map_apply hmeas_sq hS_meas,
      hmap_sq, ← Measure.real_def]
    exact chiSquaredMeasure_strict_two_sided_le_exp hD_pos.le (by norm_num) (by norm_num)
  have hexp_le : Real.exp (-(D : ℝ) * ((1 / 4 : ℝ) ^ 2 / 2 - (1 / 4 : ℝ) ^ 3 / 3) / 2) ≤
      (Real.exp (-13 : ℝ)) ^ n := by
    have h13 : -(D : ℝ) * ((1 / 4 : ℝ) ^ 2 / 2 - (1 / 4 : ℝ) ^ 3 / 3) / 2 ≤ -13 * (n : ℝ) := by
      have hdim' : 999 * (n : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdim
      linarith
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-13 : ℝ)]
    exact Real.exp_le_exp.mpr h13
  have hexp_13 : Real.exp (-13 : ℝ) ≤ 1 / 8192 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8192 : (8192 : ℝ) ≤ Real.exp 13 := by
      calc (8192 : ℝ) = (2 : ℝ) ^ 13 := by norm_num
        _ ≤ (Real.exp 1) ^ 13 := pow_le_pow_left₀ (by norm_num) h2 13
        _ = Real.exp 13 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h8192
  have hbase_le : (10 : ℝ) * Real.exp (-13 : ℝ) ≤ 10 / 8192 := by linarith
  have hpow_le : ((10 : ℝ) * Real.exp (-13 : ℝ)) ^ n ≤ 10 / 8192 := by
    have hle1 : (10 : ℝ) * Real.exp (-13 : ℝ) ≤ 1 := by linarith
    calc ((10 : ℝ) * Real.exp (-13 : ℝ)) ^ n
        ≤ ((10 : ℝ) * Real.exp (-13 : ℝ)) ^ 1 := pow_le_pow_of_le_one (by positivity) hle1 hn
      _ = (10 : ℝ) * Real.exp (-13 : ℝ) := pow_one _
      _ ≤ 10 / 8192 := hbase_le
  calc μ.real badTarget
      ≤ μ.real (⋃ u ∈ N, badSet u) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ u ∈ N, μ.real (badSet u) := measureReal_biUnion_finset_le N badSet
    _ ≤ ∑ _u ∈ N,
        (2 * Real.exp (-(D : ℝ) * ((1 / 4 : ℝ) ^ 2 / 2 - (1 / 4 : ℝ) ^ 3 / 3) / 2)) :=
        Finset.sum_le_sum fun u hu ↦ hbad_u u hu
    _ = (N.card : ℝ) *
        (2 * Real.exp (-(D : ℝ) * ((1 / 4 : ℝ) ^ 2 / 2 - (1 / 4 : ℝ) ^ 3 / 3) / 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((10 ^ n : ℕ) : ℝ) * (2 * (Real.exp (-13 : ℝ)) ^ n) := by gcongr
    _ = 2 * ((10 : ℝ) * Real.exp (-13 : ℝ)) ^ n := by
        push_cast
        rw [mul_pow]
        ring
    _ ≤ 2 * (10 / 8192 : ℝ) := by gcongr
    _ ≤ 1 / 200 := by norm_num

private lemma integral_exp_neg_mul_sq_gaussianReal {α m : ℝ} (hα : 0 ≤ α) :
    ∫ z : ℝ, Real.exp (-α * (z - m) ^ 2) ∂gaussianReal 0 1 ≤ 1 / Real.sqrt (1 + 2 * α) := by
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  let β : ℝ := (1 + 2 * α) / 2
  let m' : ℝ := 2 * α * m / (1 + 2 * α)
  have h12α : 0 < 1 + 2 * α := by linarith
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hpt : ∀ z : ℝ,
      gaussianPDFReal 0 1 z * Real.exp (-α * (z - m) ^ 2) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-β * (z - m') ^ 2) := fun z ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hdiff : -β * (z - m') ^ 2 - (-(z ^ 2 / 2) + -α * (z - m) ^ 2) =
        α * m ^ 2 / (1 + 2 * α) := by
      dsimp only [β, m']
      field_simp [h12α.ne']
      ring
    have hnn : 0 ≤ α * m ^ 2 / (1 + 2 * α) := by positivity
    linarith
  have hRHS_int :
      Integrable (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-β * (z - m') ^ 2)) :=
    ((integrable_exp_neg_mul_sq hβ_pos).comp_sub_right m').const_mul _
  have hLHS_meas : AEStronglyMeasurable
      (fun z : ℝ ↦ gaussianPDFReal 0 1 z * Real.exp (-α * (z - m) ^ 2)) volume := by
    have hcont : Continuous (fun z : ℝ ↦ gaussianPDFReal 0 1 z * Real.exp (-α * (z - m) ^ 2)) := by
      rw [gaussianPDFReal_def]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hLHS_int :
      Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z * Real.exp (-α * (z - m) ^ 2)) := by
    refine hRHS_int.mono' hLHS_meas (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by rw [gaussianPDFReal_def]; positivity)]
    exact hpt z
  calc
    ∫ z : ℝ, gaussianPDFReal 0 1 z • Real.exp (-α * (z - m) ^ 2)
      = ∫ z : ℝ, gaussianPDFReal 0 1 z * Real.exp (-α * (z - m) ^ 2) := by
          simp [smul_eq_mul]
    _ ≤ ∫ z : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-β * (z - m') ^ 2) :=
          integral_mono hLHS_int hRHS_int hpt
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, Real.exp (-β * (z - m') ^ 2) :=
          integral_const_mul _ _
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, Real.exp (-β * z ^ 2) := by
          rw [integral_sub_right_eq_self (fun z : ℝ ↦ Real.exp (-β * z ^ 2)) m']
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / β) := by
          rw [integral_gaussian β]
    _ = 1 / Real.sqrt (1 + 2 * α) := by
          have hpi_div : Real.pi / β = (2 * Real.pi) / (1 + 2 * α) := by
            dsimp [β]
            field_simp [h12α.ne']
          have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          rw [hpi_div, Real.sqrt_div (by positivity)]
          field_simp [hsqrt_ne]

private lemma stdGaussian_closedBall_measureReal_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ Module.finrank ℝ E) (c : E) {R : ℝ} (hR : 0 < R) :
    (stdGaussian E).real (Metric.closedBall c R) ≤
      (2 * R / Real.sqrt (Module.finrank ℝ E : ℝ)) ^ Module.finrank ℝ E := by
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hdim
  let α : ℝ := (n : ℝ) / (2 * R ^ 2)
  have hα_pos : 0 < α := by positivity
  let f : E → ℝ := fun y ↦ Real.exp (-α * ‖y - c‖ ^ 2)
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hf_int : Integrable f (stdGaussian E) :=
    Integrable.of_bound hf_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_pos.le) (sq_nonneg _))
  have hf_nn : 0 ≤ᵐ[stdGaussian E] f := Filter.Eventually.of_forall fun y ↦ (Real.exp_pos _).le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nn hf_int (Real.exp (-α * R ^ 2))
  have hsub : Metric.closedBall c R ⊆ {y : E | Real.exp (-α * R ^ 2) ≤ f y} := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hsq : ‖y - c‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hball_le : Real.exp (-α * R ^ 2) * (stdGaussian E).real (Metric.closedBall c R) ≤
      ∫ y : E, f y ∂stdGaussian E := by
    have hmono := mul_le_mul_of_nonneg_left (measureReal_mono (μ := stdGaussian E) hsub)
      (Real.exp_pos (-α * R ^ 2)).le
    simpa [Measure.real_def] using hmono.trans hmarkov
  let b := stdOrthonormalBasis ℝ E
  have hnorm_sq : ∀ x : Fin n → ℝ,
      ‖(∑ i : Fin n, x i • b i) - c‖ ^ 2 = ∑ i : Fin n, (x i - (b.repr c).ofLp i) ^ 2 :=
    fun x ↦ by
    have hc : c = ∑ i : Fin n, (b.repr c).ofLp i • b i := (b.sum_repr c).symm
    have hdiff : (∑ i : Fin n, x i • b i) - c = ∑ i : Fin n, (x i - (b.repr c).ofLp i) • b i := by
      conv_lhs => rw [hc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_smul]
    rw [hdiff, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    have hterm : ∀ j : Fin n, (b.repr ((x j - (b.repr c).ofLp j) • b j)).ofLp i =
        if j = i then x i - (b.repr c).ofLp i else 0 := fun j ↦ by
      rw [map_smul, OrthonormalBasis.repr_self, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, hji, Ne.symm hji]
    simp_rw [hterm]
    simp
  have hint_prod :
      ∫ y : E, f y ∂stdGaussian E ≤ (1 / Real.sqrt (1 + 2 * α)) ^ n := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map]
    · have hexp_prod :
          (fun x : Fin n → ℝ ↦ f (∑ i : Fin n, x i • b i)) =
            fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-α * (x i - (b.repr c).ofLp i) ^ 2) := by
        funext x
        simp only [f, hnorm_sq, Finset.mul_sum, ← Finset.sum_neg_distrib, neg_mul, Real.exp_sum]
      rw [hexp_prod, integral_fintype_prod_eq_prod
        (f := fun (i : Fin n) (z : ℝ) ↦ Real.exp (-α * (z - (b.repr c).ofLp i) ^ 2))]
      calc
        ∏ i : Fin n, ∫ z : ℝ, Real.exp (-α * (z - (b.repr c).ofLp i) ^ 2) ∂gaussianReal 0 1
          ≤ ∏ _i : Fin n, (1 / Real.sqrt (1 + 2 * α)) :=
              Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
                fun i _ ↦ integral_exp_neg_mul_sq_gaussianReal hα_pos.le
        _ = (1 / Real.sqrt (1 + 2 * α)) ^ n := by simp
    · exact (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).smul measurable_const).aemeasurable
    · exact hf_cont.aestronglyMeasurable
  have hmul : (stdGaussian E).real (Metric.closedBall c R) ≤
      Real.exp (α * R ^ 2) * (1 / Real.sqrt (1 + 2 * α)) ^ n := by
    have h1 := hball_le.trans hint_prod
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (α * R ^ 2)).le
    rw [← mul_assoc, ← Real.exp_add, show α * R ^ 2 + -α * R ^ 2 = 0 by ring,
      Real.exp_zero, one_mul] at h2
    exact h2
  have hexp_eq : Real.exp (α * R ^ 2) = (Real.exp (1 / 2 : ℝ)) ^ n := by
    have hαR : α * R ^ 2 = (n : ℝ) * (1 / 2 : ℝ) := by
      dsimp [α]
      field_simp [hR.ne']
    rw [hαR, Real.exp_nat_mul]
  have hsqrt_le : 1 / Real.sqrt (1 + 2 * α) ≤ R / Real.sqrt (n : ℝ) := by
    have hge : (n : ℝ) / R ^ 2 ≤ 1 + 2 * α := by
      dsimp [α]
      have : (n : ℝ) / R ^ 2 = 2 * ((n : ℝ) / (2 * R ^ 2)) := by ring
      linarith
    have hsq_le : Real.sqrt ((n : ℝ) / R ^ 2) ≤ Real.sqrt (1 + 2 * α) := Real.sqrt_le_sqrt hge
    have hsqrt_eq : Real.sqrt ((n : ℝ) / R ^ 2) = Real.sqrt (n : ℝ) / R := by
      rw [Real.sqrt_div hn_pos.le, Real.sqrt_sq hR.le]
    rw [hsqrt_eq] at hsq_le
    calc
      1 / Real.sqrt (1 + 2 * α) ≤ 1 / (Real.sqrt (n : ℝ) / R) :=
        one_div_le_one_div_of_le (by positivity) hsq_le
      _ = R / Real.sqrt (n : ℝ) := by rw [one_div_div]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc
    (stdGaussian E).real (Metric.closedBall c R)
      ≤ (Real.exp (1 / 2 : ℝ)) ^ n * (R / Real.sqrt (n : ℝ)) ^ n := by
          refine hmul.trans ?_
          rw [hexp_eq]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsqrt_le n)
            (pow_nonneg (Real.exp_pos _).le n)
    _ = (Real.exp (1 / 2 : ℝ) * R / Real.sqrt (n : ℝ)) ^ n := by
          rw [← mul_pow]
          congr 1
          ring
    _ ≤ (2 * R / Real.sqrt (n : ℝ)) ^ n := by
          gcongr

end RankHelpers

/-! ### 3. Rank-distortion lower bound for `2 ≤ r` -/

private lemma exists_good_sketchMatrix_span_prob_ge
    {s m₀ n : ℕ} {μ₀ : Measure (Matrix (Fin s) (Fin m₀) ℝ)} {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ0 : 0 ≤ δ) (hn_le : n + 1 ≤ m₀)
    (hμ₀ : IsObliviousSubspaceEmbedding μ₀ (n + 1) ε δ) :
    ∃ S₀ : Matrix (Fin s) (Fin m₀) ℝ, ∃ E_S₀ : Set ((Fin n → EuclideanSpace ℝ (Fin m₀)) ×
        EuclideanSpace ℝ (Fin m₀)),
      MeasurableSet E_S₀ ∧
      (∀ (x : Fin n → EuclideanSpace ℝ (Fin m₀)) (y : EuclideanSpace ℝ (Fin m₀)),
        (x, y) ∈ E_S₀ ↔
          S₀.IsNormSubspaceEmbedding
            (Submodule.span ℝ
              (Set.range (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin m₀)) x y))) ε) ∧
      1 - δ ≤ ((Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin m₀)))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin m₀)))).real E_S₀ := by
  have : IsProbabilityMeasure μ₀ := hμ₀.isProbabilityMeasure
  let E₀ := EuclideanSpace ℝ (Fin m₀)
  let γ_x : Measure (Fin n → E₀) := Measure.pi (fun _ : Fin n ↦ stdGaussian E₀)
  let γ₀ : Measure E₀ := stdGaussian E₀
  let ν₀ : Measure ((Fin n → E₀) × E₀) := γ_x.prod γ₀
  let Egood : Set (Matrix (Fin s) (Fin m₀) ℝ × ((Fin n → E₀) × E₀)) :=
    {p | ∀ q : Fin (n + 1) → ℚ,
      let v : E₀ := ∑ j : Fin (n + 1), (q j : ℝ) • Fin.snoc (α := fun _ ↦ E₀) p.2.1 p.2.2 j
      (1 - ε) * ‖v‖ ≤ ‖p.1.toEuclideanLin v‖ ∧ ‖p.1.toEuclideanLin v‖ ≤ (1 + ε) * ‖v‖}
  have hsnoc_cont (j : Fin (n + 1)) :
      Continuous (fun xy : (Fin n → E₀) × E₀ ↦ Fin.snoc (α := fun _ ↦ E₀) xy.1 xy.2 j) := by
    induction j using Fin.lastCases with
    | last =>
      simp_rw [Fin.snoc_last]
      exact continuous_snd
    | cast k =>
      simp_rw [Fin.snoc_castSucc]
      exact (continuous_apply k).comp continuous_fst
  have hEgood_closed : IsClosed Egood := by
    have hEgood_eq : Egood = ⋂ q : Fin (n + 1) → ℚ,
        {p : Matrix (Fin s) (Fin m₀) ℝ × ((Fin n → E₀) × E₀) |
          let v : E₀ :=
            ∑ j : Fin (n + 1), (q j : ℝ) • Fin.snoc (α := fun _ ↦ E₀) p.2.1 p.2.2 j
          (1 - ε) * ‖v‖ ≤ ‖p.1.toEuclideanLin v‖ ∧
            ‖p.1.toEuclideanLin v‖ ≤ (1 + ε) * ‖v‖} := by
      ext p
      simp [Egood]
    rw [hEgood_eq]
    refine isClosed_iInter fun q ↦ ?_
    have hv_cont : Continuous (fun p : Matrix (Fin s) (Fin m₀) ℝ × ((Fin n → E₀) × E₀) ↦
        ∑ j : Fin (n + 1), (q j : ℝ) • Fin.snoc (α := fun _ ↦ E₀) p.2.1 p.2.2 j) := by
      fun_prop
    have hSv_cont : Continuous (fun p : Matrix (Fin s) (Fin m₀) ℝ × ((Fin n → E₀) × E₀) ↦
        ‖p.1.toEuclideanLin
          (∑ j : Fin (n + 1), (q j : ℝ) • Fin.snoc (α := fun _ ↦ E₀) p.2.1 p.2.2 j)‖) := by
      refine Continuous.norm ?_
      refine (PiLp.continuous_toLp 2 (fun _ : Fin s ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      change Continuous (fun p : Matrix (Fin s) (Fin m₀) ℝ × ((Fin n → E₀) × E₀) ↦
        ∑ l : Fin m₀, p.1 i l * WithLp.ofLp
          (∑ j : Fin (n + 1), (q j : ℝ) • Fin.snoc (α := fun _ ↦ E₀) p.2.1 p.2.2 j) l)
      fun_prop
    exact (isClosed_le (continuous_const.mul hv_cont.norm) hSv_cont).inter
      (isClosed_le hSv_cont (continuous_const.mul hv_cont.norm))
  have hEgood_meas : MeasurableSet Egood := hEgood_closed.measurableSet
  have hEgood_iff : ∀ (S₀ : Matrix (Fin s) (Fin m₀) ℝ) (x : Fin n → E₀) (y : E₀),
      (S₀, (x, y)) ∈ Egood ↔
        S₀.IsNormSubspaceEmbedding
          (Submodule.span ℝ (Set.range (Fin.snoc (α := fun _ ↦ E₀) x y))) ε := by
    intro S₀ x y
    let W : Submodule ℝ E₀ := Submodule.span ℝ (Set.range (Fin.snoc (α := fun _ ↦ E₀) x y))
    constructor
    · intro hS₀
      refine ⟨hε0, hε1, fun v hv ↦ ?_⟩
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
      let g : (Fin (n + 1) → ℝ) → E₀ :=
        fun c ↦ ∑ j : Fin (n + 1), c j • Fin.snoc (α := fun _ ↦ E₀) x y j
      have hg_cont : Continuous g := by fun_prop
      let T : Set (Fin (n + 1) → ℝ) :=
        {c | (1 - ε) * ‖g c‖ ≤ ‖S₀.toEuclideanLin (g c)‖ ∧
          ‖S₀.toEuclideanLin (g c)‖ ≤ (1 + ε) * ‖g c‖}
      have hT_closed : IsClosed T := by
        have hSg : Continuous (fun c ↦ ‖S₀.toEuclideanLin (g c)‖) :=
          (S₀.toEuclideanLin.continuous_of_finiteDimensional.comp hg_cont).norm
        exact (isClosed_le (continuous_const.mul hg_cont.norm) hSg).inter
          (isClosed_le hSg (continuous_const.mul hg_cont.norm))
      have hdense : DenseRange (Pi.map (fun _ : Fin (n + 1) ↦ ((↑) : ℚ → ℝ))) :=
        DenseRange.piMap fun _ ↦ Rat.denseRange_cast
      have hsub_T : Set.range (Pi.map (fun _ : Fin (n + 1) ↦ ((↑) : ℚ → ℝ))) ⊆ T := by
        rintro _ ⟨q, rfl⟩
        exact hS₀ q
      have huniv_T : Set.univ ⊆ T := by
        rw [← hdense.closure_range]
        exact hT_closed.closure_subset_iff.mpr hsub_T
      exact huniv_T (Set.mem_univ a)
    · intro hS₀ q
      have hv : (∑ j : Fin (n + 1), (q j : ℝ) • Fin.snoc (α := fun _ ↦ E₀) x y j) ∈ W :=
        Submodule.sum_mem W fun j _ ↦ W.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
      exact hS₀.2.2 _ hv
  have hslice_xy : ∀ xy : (Fin n → E₀) × E₀,
      μ₀ {S₀ : Matrix (Fin s) (Fin m₀) ℝ | (S₀, xy) ∈ Egoodᶜ} ≤ ENNReal.ofReal δ := by
    rintro ⟨x, y⟩
    let W : Submodule ℝ E₀ := Submodule.span ℝ (Set.range (Fin.snoc (α := fun _ ↦ E₀) x y))
    have hrank_W : Module.finrank ℝ W ≤ n + 1 := by
      have hcard : (Set.range (Fin.snoc (α := fun _ ↦ E₀) x y)).toFinset.card ≤ n + 1 := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans_eq (Finset.card_fin (n + 1))
      exact (finrank_span_le_card (Set.range (Fin.snoc (α := fun _ ↦ E₀) x y))).trans hcard
    have hprob_W : 1 - δ ≤ μ₀.real {S₀ : Matrix (Fin s) (Fin m₀) ℝ | (S₀, (x, y)) ∈ Egood} := by
      have heq : {S₀ : Matrix (Fin s) (Fin m₀) ℝ | (S₀, (x, y)) ∈ Egood} =
          {S₀ : Matrix (Fin s) (Fin m₀) ℝ | S₀.IsNormSubspaceEmbedding W ε} := by
        ext S₀; exact hEgood_iff S₀ x y
      rw [heq]
      exact (hμ₀.mono_rank hrank_W hn_le).prob_subspace_ge rfl
    have hgood_meas : MeasurableSet {S₀ : Matrix (Fin s) (Fin m₀) ℝ | (S₀, (x, y)) ∈ Egood} :=
      hEgood_meas.preimage (measurable_id.prodMk measurable_const)
    have hcompl_real : μ₀.real {S₀ : Matrix (Fin s) (Fin m₀) ℝ | (S₀, (x, y)) ∈ Egoodᶜ} ≤ δ := by
      have hcompl_eq : {S₀ : Matrix (Fin s) (Fin m₀) ℝ | (S₀, (x, y)) ∈ Egoodᶜ} =
          {S₀ : Matrix (Fin s) (Fin m₀) ℝ | (S₀, (x, y)) ∈ Egood}ᶜ := rfl
      rw [hcompl_eq, measureReal_compl hgood_meas, probReal_univ]
      linarith only [hprob_W]
    have henn := ENNReal.ofReal_le_ofReal hcompl_real
    rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at henn
  have hprod_le : (μ₀.prod ν₀) Egoodᶜ ≤ ENNReal.ofReal δ := by
    rw [Measure.prod_apply_symm hEgood_meas.compl]
    calc
      ∫⁻ xy, μ₀ ((fun S₀ ↦ (S₀, xy)) ⁻¹' Egoodᶜ) ∂ν₀
        ≤ ∫⁻ _ : (Fin n → E₀) × E₀, ENNReal.ofReal δ ∂ν₀ := lintegral_mono hslice_xy
      _ = ENNReal.ofReal δ := by rw [lintegral_const, measure_univ, mul_one]
  obtain ⟨S₀, hS₀_enn⟩ := exists_slice_le_of_prod_le hEgood_meas.compl hprod_le
  have hmeas_S₀ : MeasurableSet (Prod.mk S₀ ⁻¹' Egood) :=
    hEgood_meas.preimage (measurable_const.prodMk measurable_id)
  have hS₀_good : 1 - δ ≤ ν₀.real (Prod.mk S₀ ⁻¹' Egood) := by
    have hcompl_le : ν₀.real (Prod.mk S₀ ⁻¹' Egoodᶜ) ≤ δ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS₀_enn
      rwa [ENNReal.toReal_ofReal hδ0, ← Measure.real_def] at h
    have hcompl_eq : (Prod.mk S₀ ⁻¹' Egoodᶜ : Set ((Fin n → E₀) × E₀)) =
        (Prod.mk S₀ ⁻¹' Egood)ᶜ := rfl
    rw [hcompl_eq, measureReal_compl hmeas_S₀, probReal_univ] at hcompl_le
    linarith only [hcompl_le]
  exact ⟨S₀, Prod.mk S₀ ⁻¹' Egood, hmeas_S₀, fun x y ↦ hEgood_iff S₀ x y, hS₀_good⟩

private lemma stdGaussian_ker_slice_le_one_tenth
    {s m₀ n : ℕ} (hn1 : 1 ≤ n) (S₀ : Matrix (Fin s) (Fin m₀) ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt_third : ε < 1 / 3)
    (hk_pos : 0 < (Module.finrank ℝ (LinearMap.ker S₀.toEuclideanLin) : ℝ))
    (hk_le_m₀ : Module.finrank ℝ (LinearMap.ker S₀.toEuclideanLin) ≤ m₀)
    (hm₀_div_k : (m₀ : ℝ) / (Module.finrank ℝ (LinearMap.ker S₀.toEuclideanLin) : ℝ) ≤ 1000 / 999)
    (hε2_m₀ : ε ^ 2 * (m₀ : ℝ) < 2 / 10 ^ 6 * (n : ℝ))
    (x : Fin n → EuclideanSpace ℝ (Fin m₀))
    (hx_good : ∀ a : EuclideanSpace ℝ (Fin n),
      (1 / 2 : ℝ) * Real.sqrt (m₀ : ℝ) * ‖a‖ ≤ ‖∑ j, a j • x j‖ ∧
        ‖∑ j, a j • x j‖ ≤ (3 / 2 : ℝ) * Real.sqrt (m₀ : ℝ) * ‖a‖)
    (hv_good : ∀ a : EuclideanSpace ℝ (Fin n),
      (1 / 2 : ℝ) * Real.sqrt (Module.finrank ℝ (LinearMap.ker S₀.toEuclideanLin) : ℝ) * ‖a‖ ≤
        ‖∑ j, a j • (LinearMap.ker S₀.toEuclideanLin).orthogonalProjectionOnto (x j)‖ ∧
        ‖∑ j, a j • (LinearMap.ker S₀.toEuclideanLin).orthogonalProjectionOnto (x j)‖ ≤
          (3 / 2 : ℝ) * Real.sqrt (Module.finrank ℝ (LinearMap.ker S₀.toEuclideanLin) : ℝ) * ‖a‖)
    (u : (LinearMap.ker S₀.toEuclideanLin)ᗮ)
    (hu_good : ‖u‖ ^ 2 ≤ (m₀ : ℝ) / 10) :
    (stdGaussian (LinearMap.ker S₀.toEuclideanLin)).real
      {w : LinearMap.ker S₀.toEuclideanLin |
        ‖w‖ ^ 2 ≤ 2 * (Module.finrank ℝ (LinearMap.ker S₀.toEuclideanLin) : ℝ) ∧
        S₀.IsNormSubspaceEmbedding
          (Submodule.span ℝ (Set.range (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin m₀)) x
            ((u : EuclideanSpace ℝ (Fin m₀)) + (w : EuclideanSpace ℝ (Fin m₀)))))) ε} ≤ 1 / 10 := by
  let E₀ := EuclideanSpace ℝ (Fin m₀)
  let K : Submodule ℝ E₀ := LinearMap.ker S₀.toEuclideanLin
  let k : ℕ := Module.finrank ℝ K
  have hk_pos' : (0 : ℝ) < (k : ℝ) := hk_pos
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := lt_of_lt_of_le hk_pos' (by exact_mod_cast hk_le_m₀)
  have hm₀_div_k' : (m₀ : ℝ) / (k : ℝ) ≤ 1000 / 999 := hm₀_div_k
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E₀ :=
    { toFun := fun a ↦ ∑ j : Fin n, a j • x j
      map_add' := fun a b ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  let B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] K :=
    { toFun := fun a ↦ ∑ j : Fin n, a j • K.orthogonalProjectionOnto (x j)
      map_add' := fun a b ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hB_eq : ∀ a : EuclideanSpace ℝ (Fin n), B a = K.orthogonalProjectionOnto (A a) := fun a ↦ by
    simp [B, A, map_sum, map_smul]
  have hB_inj : Function.Injective B := by
    intro a₁ a₂ hEq
    rw [← sub_eq_zero]
    have hsub : B (a₁ - a₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hlo := (hv_good (a₁ - a₂)).1
    change (1 / 2 : ℝ) * Real.sqrt (k : ℝ) * ‖a₁ - a₂‖ ≤ ‖B (a₁ - a₂)‖ at hlo
    rw [hsub, norm_zero] at hlo
    have hpos_coeff : 0 < (1 / 2 : ℝ) * Real.sqrt (k : ℝ) := by positivity
    have hnorm_le : ‖a₁ - a₂‖ ≤ 0 := nonpos_of_mul_nonpos_right hlo hpos_coeff
    exact norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _))
  let L : Submodule ℝ K := LinearMap.range B
  have hL_dim : Module.finrank ℝ L = n := by
    dsimp only [L]
    rw [LinearMap.finrank_range_of_inj hB_inj, finrank_euclideanSpace_fin]
  have hB_bij : Function.Bijective B.rangeRestrict :=
    ⟨fun a b h ↦ hB_inj (congrArg Subtype.val h), B.surjective_rangeRestrict⟩
  let eB : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (LinearEquiv.ofBijective B.rangeRestrict hB_bij).symm
  have heB_B : ∀ z : L, B (eB z) = (z : K) := fun z ↦
    congrArg Subtype.val ((LinearEquiv.ofBijective B.rangeRestrict hB_bij).apply_symm_apply z)
  let φ : L →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦
        ⟪S₀.toEuclideanLin (A (eB z)), S₀.toEuclideanLin (u : E₀)⟫_ℝ - ⟪A (eB z), (u : E₀)⟫_ℝ
      map_add' := fun z₁ z₂ ↦ by simp only [map_add, inner_add_left]; ring
      map_smul' := fun c z ↦ by
        simp only [map_smul, inner_smul_left, starRingEnd_apply, star_trivial, RingHom.id_apply]
        ring }
  let w₀ : L := (InnerProductSpace.toDual ℝ L).symm φ.toContinuousLinearMap
  have hw₀_apply : ∀ a : EuclideanSpace ℝ (Fin n),
      ⟪w₀, (⟨B a, LinearMap.mem_range_self B a⟩ : L)⟫_ℝ =
        ⟪S₀.toEuclideanLin (A a), S₀.toEuclideanLin (u : E₀)⟫_ℝ - ⟪A a, (u : E₀)⟫_ℝ := by
    intro a
    rw [InnerProductSpace.toDual_symm_apply]
    change φ ⟨B a, LinearMap.mem_range_self B a⟩ = _
    have ha : eB ⟨B a, LinearMap.mem_range_self B a⟩ = a := by
      apply hB_inj
      exact heB_B ⟨B a, LinearMap.mem_range_self B a⟩
    simp [φ, ha]
  let R : ℝ := 18 * ε * (m₀ : ℝ) / Real.sqrt (k : ℝ)
  have hR_pos : 0 < R := by positivity
  have hslice_sub :
      {w : K | ‖w‖ ^ 2 ≤ 2 * (k : ℝ) ∧
        S₀.IsNormSubspaceEmbedding
          (Submodule.span ℝ (Set.range (Fin.snoc (α := fun _ ↦ E₀) x ((u : E₀) + (w : E₀)))))
          ε} ⊆
        L.orthogonalProjectionOnto ⁻¹' Metric.closedBall w₀ R := by
    rintro w ⟨hw_good, hSE_norm⟩
    let W := Submodule.span ℝ (Set.range (Fin.snoc (α := fun _ ↦ E₀) x ((u : E₀) + (w : E₀))))
    have hSE : S₀.IsSubspaceEmbedding W (3 * ε) :=
      hSE_norm.to_isSubspaceEmbedding_of_lt hε_lt_third
    let z_diff : L := L.orthogonalProjectionOnto w - w₀
    let a : EuclideanSpace ℝ (Fin n) := eB z_diff
    have hBa : (⟨B a, LinearMap.mem_range_self B a⟩ : L) = z_diff := Subtype.ext (heB_B z_diff)
    have hA_mem : A a ∈ W := by
      change (∑ j : Fin n, a j • x j) ∈ W
      exact Submodule.sum_mem W fun j _ ↦ W.smul_mem _
        (Submodule.subset_span ⟨Fin.castSucc j, by simp⟩)
    have hy_mem : ((u : E₀) + (w : E₀)) ∈ W :=
      Submodule.subset_span ⟨Fin.last n, by simp⟩
    have hSw : S₀.toEuclideanLin (w : E₀) = 0 := w.2
    have hinner_diff : ‖z_diff‖ ^ 2 =
        ⟪A a, (u : E₀) + (w : E₀)⟫_ℝ -
          ⟪S₀.toEuclideanLin (A a), S₀.toEuclideanLin ((u : E₀) + (w : E₀))⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      calc
        ⟪z_diff, z_diff⟫_ℝ
          = ⟪(⟨B a, LinearMap.mem_range_self B a⟩ : L), L.orthogonalProjectionOnto w - w₀⟫_ℝ := by
              rw [hBa]
        _ = ⟪(⟨B a, LinearMap.mem_range_self B a⟩ : L), L.orthogonalProjectionOnto w⟫_ℝ -
              ⟪(⟨B a, LinearMap.mem_range_self B a⟩ : L), w₀⟫_ℝ := inner_sub_right _ _ _
        _ = ⟪B a, w⟫_ℝ - ⟪w₀, (⟨B a, LinearMap.mem_range_self B a⟩ : L)⟫_ℝ := by
              rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm w₀]
        _ = ⟪B a, w⟫_ℝ -
              (⟪S₀.toEuclideanLin (A a), S₀.toEuclideanLin (u : E₀)⟫_ℝ - ⟪A a, (u : E₀)⟫_ℝ) := by
              rw [hw₀_apply a]
        _ = ⟪A a, (w : E₀)⟫_ℝ -
              (⟪S₀.toEuclideanLin (A a), S₀.toEuclideanLin (u : E₀)⟫_ℝ - ⟪A a, (u : E₀)⟫_ℝ) := by
              rw [hB_eq a, real_inner_comm, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
                real_inner_comm]
        _ = ⟪A a, (u : E₀) + (w : E₀)⟫_ℝ -
              ⟪S₀.toEuclideanLin (A a), S₀.toEuclideanLin ((u : E₀) + (w : E₀))⟫_ℝ := by
              rw [map_add, hSw, add_zero, inner_add_right]
              ring
    have hinner_bound : ‖z_diff‖ ^ 2 ≤ (3 * ε) * ‖A a‖ * ‖(u : E₀) + (w : E₀)‖ := by
      rw [hinner_diff]
      exact (le_abs_self _).trans (hSE.abs_inner_sub_le hA_mem hy_mem)
    have hAa_le : ‖A a‖ ≤ (3 / 2 : ℝ) * Real.sqrt (m₀ : ℝ) * ‖a‖ := (hx_good a).2
    have hy_le : ‖(u : E₀) + (w : E₀)‖ ≤ 2 * Real.sqrt (m₀ : ℝ) := by
      have huw_inner : ⟪(u : E₀), (w : E₀)⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact u.2 (w : E₀) w.2
      have huw_sq : ‖(u : E₀) + (w : E₀)‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, huw_inner]; simp
      have hk_le' : (k : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hk_le_m₀
      have hsq4 : ‖(u : E₀) + (w : E₀)‖ ^ 2 ≤ (2 * Real.sqrt (m₀ : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m₀), huw_sq]
        linarith only [hu_good, hw_good, hk_le']
      nlinarith only [hsq4, norm_nonneg ((u : E₀) + (w : E₀)), Real.sqrt_nonneg (m₀ : ℝ)]
    have ha_le : ‖a‖ ≤ (2 / Real.sqrt (k : ℝ)) * ‖z_diff‖ := by
      have hlo := (hv_good a).1
      change (1 / 2 : ℝ) * Real.sqrt (k : ℝ) * ‖a‖ ≤ ‖B a‖ at hlo
      have hnorm_Ba : ‖B a‖ = ‖z_diff‖ := by
        have := congrArg Subtype.val hBa
        simpa using congrArg norm this
      rw [hnorm_Ba] at hlo
      have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 / Real.sqrt (k : ℝ))
      have hcancel :
          (2 / Real.sqrt (k : ℝ)) * ((1 / 2 : ℝ) * Real.sqrt (k : ℝ) * ‖a‖) = ‖a‖ := by
        field_simp [Real.sqrt_pos.mpr hk_pos' |>.ne']
      linarith only [hmul, hcancel]
    have hsq_R : ‖z_diff‖ ^ 2 ≤ R * ‖z_diff‖ := by
      calc
        ‖z_diff‖ ^ 2 ≤ (3 * ε) * ‖A a‖ * ‖(u : E₀) + (w : E₀)‖ := hinner_bound
        _ ≤ (3 * ε) *
              ((3 / 2 : ℝ) * Real.sqrt (m₀ : ℝ) * ((2 / Real.sqrt (k : ℝ)) * ‖z_diff‖)) *
              (2 * Real.sqrt (m₀ : ℝ)) := by
            have hA_bound : ‖A a‖ ≤ (3 / 2 : ℝ) * Real.sqrt (m₀ : ℝ) *
                ((2 / Real.sqrt (k : ℝ)) * ‖z_diff‖) :=
              hAa_le.trans (mul_le_mul_of_nonneg_left ha_le (by positivity))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hA_bound (by positivity)) hy_le
              (norm_nonneg _) (by positivity)
        _ = R * ‖z_diff‖ := by
            dsimp [R]
            have hsqrt_m₀ : Real.sqrt (m₀ : ℝ) ^ 2 = (m₀ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m₀)
            field_simp [Real.sqrt_pos.mpr hk_pos' |>.ne']
            rw [hsqrt_m₀]
            ring
    have hnorm_le_R : ‖z_diff‖ ≤ R := by
      rcases eq_or_lt_of_le (norm_nonneg z_diff) with h0 | hpos
      · rw [← h0]; exact hR_pos.le
      · exact le_of_mul_le_mul_right (by simpa [sq] using hsq_R) hpos
    simpa [Metric.mem_closedBall, dist_eq_norm, z_diff] using hnorm_le_R
  have hmap_L : (stdGaussian K).map L.orthogonalProjectionOnto = stdGaussian L :=
    Submodule.map_orthogonalProjectionOnto_stdGaussian L
  have hball_meas : MeasurableSet (Metric.closedBall w₀ R) :=
    Metric.isClosed_closedBall.measurableSet
  have hmono : (stdGaussian K).real
      {w : K | ‖w‖ ^ 2 ≤ 2 * (k : ℝ) ∧
        S₀.IsNormSubspaceEmbedding
          (Submodule.span ℝ (Set.range (Fin.snoc (α := fun _ ↦ E₀) x ((u : E₀) + (w : E₀)))))
          ε} ≤
      (stdGaussian L).real (Metric.closedBall w₀ R) := by
    have h1 := measureReal_mono (μ := stdGaussian K) hslice_sub (measure_ne_top _ _)
    refine h1.trans_eq ?_
    rw [Measure.real_def, Measure.real_def, ← hmap_L,
      Measure.map_apply L.orthogonalProjectionOnto.continuous.measurable hball_meas]
  have hball := stdGaussian_closedBall_measureReal_le (E := L) (by omega) w₀ hR_pos
  rw [hL_dim] at hball
  have h2R_le : 2 * R / Real.sqrt (n : ℝ) ≤ 1 / 10 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq : (2 * R / Real.sqrt (n : ℝ)) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      have heq : (2 * R / Real.sqrt (n : ℝ)) ^ 2 =
          1296 * (ε ^ 2 * (m₀ : ℝ)) * ((m₀ : ℝ) / (k : ℝ)) / (n : ℝ) := by
        dsimp [R]
        rw [div_pow, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le,
          Real.sq_sqrt hk_pos'.le]
        field_simp [hn_pos.ne', hk_pos'.ne']
        ring
      rw [heq, div_le_iff₀ hn_pos]
      calc 1296 * (ε ^ 2 * (m₀ : ℝ)) * ((m₀ : ℝ) / (k : ℝ))
          ≤ 1296 * (2 / 10 ^ 6 * (n : ℝ)) * (1000 / 999) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hε2_m₀.le (by norm_num))
              hm₀_div_k' (by positivity) (by positivity)
        _ = (1296 * (2 / 10 ^ 6) * (1000 / 999)) * (n : ℝ) := by ring
        _ ≤ (1 / 10 : ℝ) ^ 2 * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
  have hpow_le : (2 * R / Real.sqrt (n : ℝ)) ^ n ≤ 1 / 10 := by
    calc (2 * R / Real.sqrt (n : ℝ)) ^ n
        ≤ (1 / 10 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) h2R_le n
      _ ≤ (1 / 10 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn1
      _ = 1 / 10 := pow_one _
  exact hmono.trans (hball.trans hpow_le)

/-- Rank-distortion lower bound for oblivious subspace embeddings: any `(r, ε, δ)`-oblivious
subspace embedding into `ℝ^s` on `ℝ^m` with `2 ≤ r ≤ m`, `0 < ε < 1 / 2`, and `0 < δ < 1 / 3`
requires `s ≥ (1 / 10 ^ 9) * min m (r / ε ^ 2)`. -/
theorem IsObliviousSubspaceEmbedding.rank_div_eps_sq_le_of_two_le
    {m s r : ℕ} {μ : Measure (Matrix (Fin s) (Fin m) ℝ)} {ε δ : ℝ}
    (hr : 2 ≤ r) (hrm : r ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3)
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) :
    (1 / 10 ^ 9 : ℝ) * min (m : ℝ) ((r : ℝ) / ε ^ 2) ≤ (s : ℝ) := by
  have hrs : r ≤ s := isObliviousSubspaceEmbedding_rank_le hμ hrm (by linarith only [hδ1])
  by_contra hlt
  push Not at hlt
  have hmin_lt_m : (10 ^ 9 : ℝ) * (s : ℝ) < (m : ℝ) := by
    have h1 := hlt.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    linarith only [h1]
  have hmin_lt_r : (10 ^ 9 : ℝ) * (s : ℝ) < (r : ℝ) / ε ^ 2 := by
    have h1 := hlt.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    linarith only [h1]
  have hε_lt_third : ε < 1 / 3 := by
    have hrs' : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have h1 : (10 ^ 9 : ℝ) * (r : ℝ) < (r : ℝ) / ε ^ 2 := by nlinarith only [hrs', hmin_lt_r]
    have h2 : (10 ^ 9 : ℝ) * (r : ℝ) * ε ^ 2 < (r : ℝ) := (lt_div_iff₀ (sq_pos_of_pos hε0)).mp h1
    have h3 : (10 ^ 9 : ℝ) * ε ^ 2 < 1 := by nlinarith only [hr_pos, h2]
    nlinarith only [h3]
  let m₀ : ℕ := 1000 * s
  let n : ℕ := r - 1
  have hm₀_le_m : m₀ ≤ m := by
    have hm₀_lt : (m₀ : ℝ) < (m : ℝ) := by
      have : (m₀ : ℝ) = 1000 * (s : ℝ) := by push_cast [m₀]; rfl
      linarith only [this, hmin_lt_m, show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s]
    exact_mod_cast hm₀_lt.le
  have hn1 : 1 ≤ n := by omega
  have hn_add : n + 1 = r := by omega
  have hr_le_2n : (r : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * n)
  have hr_le_m₀ : r ≤ m₀ := by omega
  have hm₀_ge_n : 1000 * n ≤ m₀ := by omega
  have hε2_m₀ : ε ^ 2 * (m₀ : ℝ) < 2 / 10 ^ 6 * (n : ℝ) := by
    have hm₀_real : (10 ^ 6 : ℝ) * (m₀ : ℝ) = (10 ^ 9 : ℝ) * (s : ℝ) := by
      push_cast [m₀]; ring
    have hdiv : (10 ^ 6 : ℝ) * (m₀ : ℝ) < (2 * (n : ℝ)) / ε ^ 2 := by
      calc (10 ^ 6 : ℝ) * (m₀ : ℝ) = (10 ^ 9 : ℝ) * (s : ℝ) := hm₀_real
        _ < (r : ℝ) / ε ^ 2 := hmin_lt_r
        _ ≤ (2 * (n : ℝ)) / ε ^ 2 := div_le_div_of_nonneg_right hr_le_2n (sq_nonneg ε)
    have hmul := (lt_div_iff₀ (sq_pos_of_pos hε0)).mp hdiv
    linarith only [hmul]
  -- Step 1: Restrict `μ` to `m₀` columns and extract a good deterministic matrix `S₀`.
  let μ₀ : Measure (Matrix (Fin s) (Fin m₀) ℝ) :=
    μ.map (fun S ↦ S.submatrix id (Fin.castLE hm₀_le_m))
  have hμ₀ : IsObliviousSubspaceEmbedding μ₀ (n + 1) ε δ := by
    simpa only [hn_add] using hμ.submatrix_cols hm₀_le_m
  let E₀ := EuclideanSpace ℝ (Fin m₀)
  let γ_x : Measure (Fin n → E₀) := Measure.pi (fun _ : Fin n ↦ stdGaussian E₀)
  let γ₀ : Measure E₀ := stdGaussian E₀
  let ν₀ : Measure ((Fin n → E₀) × E₀) := γ_x.prod γ₀
  obtain ⟨S₀, E_S₀, hE_S₀_meas, hE_S₀_iff, hS₀_good⟩ :=
    exists_good_sketchMatrix_span_prob_ge hε0.le (hε1.trans (by norm_num)) hδ0.le
      (hn_add.symm ▸ hr_le_m₀) hμ₀
  -- Step 2: Decompose `E₀ = Kᗮ ⊕ K` with `K = ker S₀.toEuclideanLin`.
  let K : Submodule ℝ E₀ := LinearMap.ker S₀.toEuclideanLin
  let k : ℕ := Module.finrank ℝ K
  let d : ℕ := Module.finrank ℝ Kᗮ
  have hdk_eq : k + d = m₀ := by
    have h := Submodule.finrank_add_finrank_orthogonal K
    simpa [E₀, k, d, finrank_euclideanSpace_fin] using h
  have hrange_le : Module.finrank ℝ (LinearMap.range S₀.toEuclideanLin) ≤ s := by
    have h := Submodule.finrank_le (LinearMap.range S₀.toEuclideanLin)
    simpa [finrank_euclideanSpace_fin] using h
  have hrn : Module.finrank ℝ (LinearMap.range S₀.toEuclideanLin) + k = m₀ := by
    have h := LinearMap.finrank_range_add_finrank_ker S₀.toEuclideanLin
    simpa [E₀, K, k, finrank_euclideanSpace_fin] using h
  have hds : d ≤ s := by omega
  have hk_ge_n : 999 * n ≤ k := by omega
  have hk_ge_1998 : 1998 ≤ k := by omega
  have hd_mul : 1000 * d ≤ m₀ := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm₀_div_k : (m₀ : ℝ) / (k : ℝ) ≤ 1000 / 999 := by
    have h999 : (999 : ℝ) * (m₀ : ℝ) ≤ 1000 * (k : ℝ) := by
      exact_mod_cast (by omega : 999 * m₀ ≤ 1000 * k)
    rw [div_le_div_iff₀ hk_pos (by norm_num)]
    linarith only [h999]
  let addMap : Kᗮ × K → E₀ := fun p ↦ (p.1 : E₀) + (p.2 : E₀)
  have hadd_cont : Continuous addMap :=
    (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
  let μ_uw : Measure (Kᗮ × K) := (stdGaussian Kᗮ).prod (stdGaussian K)
  let μ_full : Measure ((Fin n → E₀) × (Kᗮ × K)) := γ_x.prod μ_uw
  have hmap_full : μ_full.map (Prod.map id addMap) = ν₀ := by
    dsimp only [μ_full, μ_uw, ν₀]
    rw [← Measure.map_prod_map γ_x ((stdGaussian Kᗮ).prod (stdGaussian K))
      measurable_id hadd_cont.measurable, Measure.map_id, map_add_prod_stdGaussian_eq K]
  let G₀ : Set ((Fin n → E₀) × (Kᗮ × K)) := Prod.map id addMap ⁻¹' E_S₀
  have hG₀_meas : MeasurableSet G₀ :=
    hE_S₀_meas.preimage (measurable_id.prodMap hadd_cont.measurable)
  have hG₀_gt : 2 / 3 < μ_full.real G₀ := by
    have hreal_eq : μ_full.real G₀ = ν₀.real E_S₀ := by
      dsimp only [G₀]
      rw [← hmap_full, Measure.real_def, Measure.real_def,
        Measure.map_apply (measurable_id.prodMap hadd_cont.measurable) hE_S₀_meas]
    rw [hreal_eq]
    linarith only [hS₀_good, hδ1]
  -- Step 3: Typical events on `x`, `K.orthogonalProjectionOnto ∘ x`, `u`, and `w`.
  let Good_x : Set (Fin n → E₀) :=
    {x | ∀ a : EuclideanSpace ℝ (Fin n),
      (1 / 2 : ℝ) * Real.sqrt (m₀ : ℝ) * ‖a‖ ≤ ‖∑ j, a j • x j‖ ∧
        ‖∑ j, a j • x j‖ ≤ (3 / 2 : ℝ) * Real.sqrt (m₀ : ℝ) * ‖a‖}
  have hGood_x_closed : IsClosed Good_x := by
    have hEq : Good_x = ⋂ a : EuclideanSpace ℝ (Fin n), {x : Fin n → E₀ |
        (1 / 2 : ℝ) * Real.sqrt (m₀ : ℝ) * ‖a‖ ≤ ‖∑ j, a j • x j‖ ∧
          ‖∑ j, a j • x j‖ ≤ (3 / 2 : ℝ) * Real.sqrt (m₀ : ℝ) * ‖a‖} := by
      ext x; simp [Good_x]
    rw [hEq]
    refine isClosed_iInter fun a ↦ ?_
    have hcont : Continuous (fun x : Fin n → E₀ ↦ ‖∑ j : Fin n, a j • x j‖) := by fun_prop
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hGood_x_bad : γ_x.real Good_xᶜ ≤ 1 / 200 := by
    have hbad := pi_stdGaussian_gram_bad_le (E := E₀) hn1
      (by simpa [E₀, finrank_euclideanSpace_fin] using (by omega : 999 * n ≤ m₀))
    change (Measure.pi fun _ : Fin n ↦ stdGaussian E₀).real
      {x : Fin n → E₀ | ¬ ∀ a : EuclideanSpace ℝ (Fin n),
        (1 / 2 : ℝ) * Real.sqrt (m₀ : ℝ) * ‖a‖ ≤ ‖∑ j, a j • x j‖ ∧
          ‖∑ j, a j • x j‖ ≤ (3 / 2 : ℝ) * Real.sqrt (m₀ : ℝ) * ‖a‖} ≤ 1 / 200
    simpa [E₀, finrank_euclideanSpace_fin] using hbad
  let projPi : (Fin n → E₀) → (Fin n → K) := fun x j ↦ K.orthogonalProjectionOnto (x j)
  have hprojPi_cont : Continuous projPi :=
    continuous_pi fun j ↦ K.orthogonalProjectionOnto.continuous.comp (continuous_apply j)
  let Good_v_K : Set (Fin n → K) :=
    {v | ∀ a : EuclideanSpace ℝ (Fin n),
      (1 / 2 : ℝ) * Real.sqrt (k : ℝ) * ‖a‖ ≤ ‖∑ j, a j • v j‖ ∧
        ‖∑ j, a j • v j‖ ≤ (3 / 2 : ℝ) * Real.sqrt (k : ℝ) * ‖a‖}
  have hGood_v_K_closed : IsClosed Good_v_K := by
    have hEq : Good_v_K = ⋂ a : EuclideanSpace ℝ (Fin n), {v : Fin n → K |
        (1 / 2 : ℝ) * Real.sqrt (k : ℝ) * ‖a‖ ≤ ‖∑ j, a j • v j‖ ∧
          ‖∑ j, a j • v j‖ ≤ (3 / 2 : ℝ) * Real.sqrt (k : ℝ) * ‖a‖} := by
      ext v; simp [Good_v_K]
    rw [hEq]
    refine isClosed_iInter fun a ↦ ?_
    have hcont : Continuous (fun v : Fin n → K ↦ ‖∑ j : Fin n, a j • v j‖) := by fun_prop
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  let Good_v : Set (Fin n → E₀) := projPi ⁻¹' Good_v_K
  have hGood_v_closed : IsClosed Good_v := hGood_v_K_closed.preimage hprojPi_cont
  have hGood_v_bad : γ_x.real Good_vᶜ ≤ 1 / 200 := by
    have hpi_map : γ_x.map projPi = Measure.pi (fun _ : Fin n ↦ stdGaussian K) := by
      have hmeas : ∀ _ : Fin n, AEMeasurable K.orthogonalProjectionOnto (stdGaussian E₀) :=
        fun _ ↦ K.orthogonalProjectionOnto.continuous.measurable.aemeasurable
      rw [Measure.pi_map_pi hmeas]
      simp_rw [Submodule.map_orthogonalProjectionOnto_stdGaussian K]
    have hcompl_eq : Good_vᶜ = projPi ⁻¹' Good_v_Kᶜ := rfl
    rw [hcompl_eq, Measure.real_def, ← Measure.map_apply hprojPi_cont.measurable
      hGood_v_K_closed.measurableSet.compl, hpi_map, ← Measure.real_def]
    exact pi_stdGaussian_gram_bad_le (E := K) hn1 hk_ge_n
  let Good_u : Set Kᗮ := {u | ‖u‖ ^ 2 ≤ (m₀ : ℝ) / 10}
  have hGood_u_closed : IsClosed Good_u :=
    isClosed_le (continuous_norm.pow 2) continuous_const
  have hGood_u_bad : (stdGaussian Kᗮ).real Good_uᶜ ≤ 1 / 100 := by
    have hm_u : MeasurableSet {z : ℝ | (m₀ : ℝ) / 10 ≤ z} :=
      (isClosed_le continuous_const continuous_id).measurableSet
    have hsub_u : Good_uᶜ ⊆ {u : Kᗮ | ‖u‖ ^ 2 ∈ {z : ℝ | (m₀ : ℝ) / 10 ≤ z}} :=
      fun u hu ↦ le_of_lt (by simpa [Good_u] using hu)
    refine (measureReal_mono hsub_u).trans ?_
    rw [stdGaussian_real_norm_sq_preimage (E := Kᗮ) hm_u]
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    refine (chiSquaredMeasure_ge_le_div (by positivity : (0 : ℝ) < (m₀ : ℝ) / 10)).trans ?_
    have hd_le : 1000 * (d : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hd_mul
    change (d : ℝ) / ((m₀ : ℝ) / 10) ≤ 1 / 100
    rw [div_div_eq_mul_div, div_le_div_iff₀ hm₀_pos (by norm_num)]
    linarith only [hd_le]
  let Good_w : Set K := {w | ‖w‖ ^ 2 ≤ 2 * (k : ℝ)}
  have hGood_w_closed : IsClosed Good_w :=
    isClosed_le (continuous_norm.pow 2) continuous_const
  have hGood_w_bad : (stdGaussian K).real Good_wᶜ ≤ 1 / 200 := by
    have hm_w : MeasurableSet {z : ℝ | (1 + (1 : ℝ)) * (k : ℝ) ≤ z} :=
      (isClosed_le continuous_const continuous_id).measurableSet
    have hsub_w : Good_wᶜ ⊆ {w : K | ‖w‖ ^ 2 ∈ {z : ℝ | (1 + (1 : ℝ)) * (k : ℝ) ≤ z}} :=
      fun w hw ↦ by
        simp only [Good_w, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hw
        change (1 + (1 : ℝ)) * (k : ℝ) ≤ ‖w‖ ^ 2
        linarith only [hw]
    refine (measureReal_mono hsub_w).trans ?_
    rw [stdGaussian_real_norm_sq_preimage (E := K) hm_w]
    have htail := chiSquaredMeasure_ge_le_exp (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) ≤ 1)
    refine htail.trans ?_
    have hexp_le : -(k : ℝ) * ((1 : ℝ) ^ 2 / 2 - (1 : ℝ) ^ 3 / 3) / 2 ≤ -8 := by
      have hk' : (1998 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_1998
      linarith only [hk']
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h256 : (256 : ℝ) ≤ Real.exp 8 := by
      calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
        _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
        _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp8 : Real.exp (-8 : ℝ) ≤ 1 / 256 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h256
    exact (Real.exp_le_exp.mpr hexp_le).trans (hexp8.trans (by norm_num))
  -- Step 4: Bound the typical part `G_typ` of `G₀` via `stdGaussian_ker_slice_le_one_tenth`.
  let Good_xu : Set ((Fin n → E₀) × Kᗮ) := (Good_x ∩ Good_v) ×ˢ Good_u
  let G_typ : Set ((Fin n → E₀) × (Kᗮ × K)) :=
    {p | (p.1, p.2.1) ∈ Good_xu ∧ p.2.2 ∈ Good_w} ∩ G₀
  have hG_typ_meas : MeasurableSet G_typ := by
    have h1 : MeasurableSet {p : (Fin n → E₀) × (Kᗮ × K) | (p.1, p.2.1) ∈ Good_xu} :=
      ((hGood_x_closed.measurableSet.inter hGood_v_closed.measurableSet).prod
        hGood_u_closed.measurableSet).preimage
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h2 : MeasurableSet {p : (Fin n → E₀) × (Kᗮ × K) | p.2.2 ∈ Good_w} :=
      hGood_w_closed.measurableSet.preimage (measurable_snd.comp measurable_snd)
    exact (h1.inter h2).inter hG₀_meas
  have hslice_typ : ∀ (x : Fin n → E₀) (u : Kᗮ),
      (stdGaussian K) {w : K | (x, (u, w)) ∈ G_typ} ≤ ENNReal.ofReal (1 / 10 : ℝ) := by
    intro x u
    by_cases hxu : (x, u) ∈ Good_xu
    · rcases hxu with ⟨⟨hx_good, hv_good⟩, hu_good⟩
      have hreal_slice := stdGaussian_ker_slice_le_one_tenth hn1 S₀ hε0 hε_lt_third hk_pos
        (by omega : k ≤ m₀) hm₀_div_k hε2_m₀ x hx_good hv_good u hu_good
      have hsub_slice : {w : K | (x, (u, w)) ∈ G_typ} ⊆
          {w : K | ‖w‖ ^ 2 ≤ 2 * (k : ℝ) ∧
            S₀.IsNormSubspaceEmbedding
              (Submodule.span ℝ (Set.range (Fin.snoc (α := fun _ ↦ E₀) x ((u : E₀) + (w : E₀)))))
              ε} := fun w ⟨⟨_, hw_good⟩, hw_G₀⟩ ↦
        ⟨hw_good, (hE_S₀_iff x ((u : E₀) + (w : E₀))).mp hw_G₀⟩
      have henn := ENNReal.ofReal_le_ofReal
        ((measureReal_mono (μ := stdGaussian K) hsub_slice (measure_ne_top _ _)).trans hreal_slice)
      rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at henn
    · have hemp : {w : K | (x, (u, w)) ∈ G_typ} = ∅ := by
        ext w; simp [G_typ, hxu]
      rw [hemp, measure_empty]
      exact bot_le
  have hG_typ_le : μ_full.real G_typ ≤ 1 / 10 := by
    have henn_typ : μ_full G_typ ≤ ENNReal.ofReal (1 / 10 : ℝ) := by
      dsimp only [μ_full, μ_uw]
      rw [Measure.prod_apply hG_typ_meas]
      calc
        ∫⁻ x, ((stdGaussian Kᗮ).prod (stdGaussian K)) (Prod.mk x ⁻¹' G_typ) ∂γ_x
          ≤ ∫⁻ _ : Fin n → E₀, ENNReal.ofReal (1 / 10 : ℝ) ∂γ_x := by
            refine lintegral_mono fun x ↦ ?_
            have hGx_meas : MeasurableSet (Prod.mk x ⁻¹' G_typ) :=
              hG_typ_meas.preimage (measurable_const.prodMk measurable_id)
            rw [Measure.prod_apply hGx_meas]
            calc
              ∫⁻ u, (stdGaussian K) (Prod.mk u ⁻¹' (Prod.mk x ⁻¹' G_typ)) ∂stdGaussian Kᗮ
                ≤ ∫⁻ _ : Kᗮ, ENNReal.ofReal (1 / 10 : ℝ) ∂stdGaussian Kᗮ :=
                  lintegral_mono fun u ↦ hslice_typ x u
              _ = ENNReal.ofReal (1 / 10 : ℝ) := by rw [lintegral_const, measure_univ, mul_one]
        _ = ENNReal.ofReal (1 / 10 : ℝ) := by rw [lintegral_const, measure_univ, mul_one]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn_typ
    rwa [ENNReal.toReal_ofReal (by norm_num), ← Measure.real_def] at h
  -- Step 5: Union bound over typical failure sets contradicts `2 / 3 < μ_full.real G₀`.
  have hG₀_sub : G₀ ⊆
      G_typ ∪ (Good_xᶜ ×ˢ Set.univ) ∪ (Good_vᶜ ×ˢ Set.univ) ∪
        (Set.univ ×ˢ (Good_uᶜ ×ˢ Set.univ)) ∪ (Set.univ ×ˢ (Set.univ ×ˢ Good_wᶜ)) := by
    intro ⟨x, u, w⟩ hmem
    by_cases hx : x ∈ Good_x
    · by_cases hv : x ∈ Good_v
      · by_cases hu : u ∈ Good_u
        · by_cases hw : w ∈ Good_w
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨⟨hx, hv⟩, hu⟩, hw⟩, hmem⟩)))
          · exact Or.inr ⟨trivial, trivial, hw⟩
        · exact Or.inl (Or.inr ⟨trivial, hu, trivial⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hv, trivial⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, trivial⟩)))
  have hG₀_le : μ_full.real G₀ ≤ 1 / 8 := by
    have h1 := measureReal_mono (μ := μ_full) hG₀_sub (measure_ne_top _ _)
    have h2 := measureReal_union_le (μ := μ_full)
      (G_typ ∪ (Good_xᶜ ×ˢ Set.univ) ∪ (Good_vᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Good_uᶜ ×ˢ Set.univ)))
      (Set.univ ×ˢ (Set.univ ×ˢ Good_wᶜ))
    have h3 := measureReal_union_le (μ := μ_full)
      (G_typ ∪ (Good_xᶜ ×ˢ Set.univ) ∪ (Good_vᶜ ×ˢ Set.univ))
      (Set.univ ×ˢ (Good_uᶜ ×ˢ Set.univ))
    have h4 := measureReal_union_le (μ := μ_full)
      (G_typ ∪ (Good_xᶜ ×ˢ Set.univ)) (Good_vᶜ ×ˢ Set.univ)
    have h5 := measureReal_union_le (μ := μ_full) G_typ (Good_xᶜ ×ˢ Set.univ)
    have hm1 : μ_full.real (Good_xᶜ ×ˢ Set.univ) ≤ 1 / 200 := by
      simpa [μ_full, Measure.real_def, Measure.prod_prod] using hGood_x_bad
    have hm2 : μ_full.real (Good_vᶜ ×ˢ Set.univ) ≤ 1 / 200 := by
      simpa [μ_full, Measure.real_def, Measure.prod_prod] using hGood_v_bad
    have hm3 : μ_full.real (Set.univ ×ˢ (Good_uᶜ ×ˢ Set.univ)) ≤ 1 / 100 := by
      simpa [μ_full, μ_uw, Measure.real_def, Measure.prod_prod] using hGood_u_bad
    have hm4 : μ_full.real (Set.univ ×ˢ (Set.univ ×ˢ Good_wᶜ)) ≤ 1 / 200 := by
      simpa [μ_full, μ_uw, Measure.real_def, Measure.prod_prod] using hGood_w_bad
    linarith only [h1, h2, h3, h4, h5, hm1, hm2, hm3, hm4, hG_typ_le]
  linarith only [hG₀_gt, hG₀_le]

end Matrix
