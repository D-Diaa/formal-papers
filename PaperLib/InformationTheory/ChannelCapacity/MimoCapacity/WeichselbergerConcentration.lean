module

public import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerResolvent

import PaperLib.InformationTheory.MimoCapacity.ResolventCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Poincare

/-!
# Gaussian Poincaré Variance Bounds and Resolvent Calculus for Weichselberger MIMO Channels

This module develops directional derivative calculus and $O(1/N)$ Gaussian Poincaré variance bounds
for the random Weichselberger MIMO resolvent observables `weichselbergerGamma` and
`weichselbergerPsi` under `weichselbergerMeasure`. All
results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.weichselbergerDirEta`: unit-scaled complex direction vector for
  real/imaginary
  coordinate perturbations (`1/√2` or `i/√2`).
* `PaperLib.InformationTheory.weichselbergerGramDirDeriv`: directional derivative of the
  Weichselberger
  received Gram matrix along a single real/imaginary channel coordinate.

## Main results

* `PaperLib.InformationTheory.sum_col_norm_sq_res_le`,
  `PaperLib.InformationTheory.weichselbergerPsi_coe_eq_sub_quad`,
  `PaperLib.InformationTheory.weichselbergerPsi_eq_sub_quad`,
  `PaperLib.InformationTheory.weichselbergerPsi_le_diag_re`,
  `PaperLib.InformationTheory.weichselbergerRes_quad_Qcol_le`,
  `PaperLib.InformationTheory.weichselbergerLeaveOne_dual_quad_le`
  (`\label{lem:mimo-weichselberger-concentration-bounds}`).
* `PaperLib.InformationTheory.contDiff_weichselbergerHadamard_entry`,
  `PaperLib.InformationTheory.contDiff_weichselbergerRes_real`,
  `PaperLib.InformationTheory.contDiff_weichselbergerLeaveOne_inv_real`,
  `PaperLib.InformationTheory.weichselbergerHadamard_dir_eq`,
  `PaperLib.InformationTheory.weichselbergerSample_dir_ne`,
  `PaperLib.InformationTheory.hasDerivAt_weichselbergerRes_dir`
  (`\label{lem:mimo-weichselberger-resolvent-deriv}`).
* `PaperLib.InformationTheory.variance_weichselbergerGamma_le`,
  `PaperLib.InformationTheory.variance_weichselbergerPsi_le`
  (`\label{thm:mimo-weichselberger-poincare}`).

## References

* R. Couillet, M. Debbah, and J. W. Silverstein, *A deterministic equivalent for the analysis of
  correlated MIMO multiple access channels*, IEEE Trans. Inf. Theory 57(6) (2011), 3493–3514.
* A.-A. Lu, X. Gao, and C. Xiao, *Free deterministic equivalents for the analysis of MIMO multiple
  access channel for arbitrary antenna configurations*, IEEE Trans. Inf. Theory 62(8) (2016),
  4604–4629.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace PaperLib.InformationTheory

/-! ### 1. Matrix calculus, PSD Cauchy–Schwarz, and resolvent bounds -/

private lemma continuous_finset_sum_h {X ι M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_h {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_h {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_h s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_sum2_congr {X α β : Type*} [MeasurableSpace X] {μ : Measure X}
    [Fintype α] [Fintype β] {f g : α → β → X → ℂ} {c : α → β → ℂ}
    (hf : ∀ a b, Integrable (fun x ↦ c a b * f a b x) μ)
    (hg : ∀ a b, Integrable (fun x ↦ c a b * g a b x) μ)
    (heq : ∀ a b, ∫ x, f a b x ∂μ = ∫ x, g a b x ∂μ) :
    ∫ x, ∑ a, ∑ b, c a b * f a b x ∂μ = ∫ x, ∑ a, ∑ b, c a b * g a b x ∂μ := by
  rw [integral_finset_sum_h Finset.univ fun a _ ↦
      integrable_finset_sum_h Finset.univ fun b _ ↦ hf a b,
    integral_finset_sum_h Finset.univ fun a _ ↦
      integrable_finset_sum_h Finset.univ fun b _ ↦ hg a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finset_sum_h Finset.univ fun b _ ↦ hf a b,
    integral_finset_sum_h Finset.univ fun b _ ↦ hg a b]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [integral_const_mul, integral_const_mul, heq a b]

private lemma sum3_rotate {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]

private lemma sum4_rotate {α β δ M : Type*} {γ : α → Type*} [Fintype α] [Fintype β]
    [∀ a, Fintype (γ a)] [Fintype δ] [AddCommMonoid M] (f : (a : α) → β → γ a → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by
  rw [Finset.sum_congr rfl fun a _ ↦ sum3_rotate (f a), Finset.sum_comm]

private def matrixEntryCLM {m : Type*} [Fintype m] [DecidableEq m] (a b : m) :
    Matrix m m ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ (Matrix.norm_apply_le_l2_opNorm M a b).trans_eq (one_mul _).symm)

private def matrixSingleCLM {m : Type*} [Fintype m] [DecidableEq m] (a b : m) :
    ℂ →L[ℝ] Matrix m m ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z • Matrix.single a b (1 : ℂ), map_add' := fun _ _ ↦ add_smul _ _ _
      map_smul' := fun r z ↦ by
        ext i j; simp only [RingHom.id_apply, Complex.real_smul, Matrix.smul_apply, smul_eq_mul]
        ring }
    ‖(Matrix.single a b (1 : ℂ)
      : Matrix m m ℂ)‖ (fun z ↦ (norm_smul_le z _).trans_eq (mul_comm _ _))

private lemma matrix_eq_sum_single {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) :
    M = ∑ a : m, ∑ b : m, matrixSingleCLM a b (M a b) := by
  ext i j
  simp only [matrixSingleCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j] <;> simp_all
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma contDiff_matrix_of_entries {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [DecidableEq m] {r : WithTop ℕ∞} {A : E → Matrix m m ℂ}
    (hA : ∀ a b, ContDiff ℝ r (fun x ↦ A x a b)) : ContDiff ℝ r A := by
  rw [show A = fun x ↦ ∑ a : m, ∑ b : m, matrixSingleCLM a b (A x a b) from
    funext fun x ↦ matrix_eq_sum_single (A x)]
  exact ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ (matrixSingleCLM a b).contDiff.comp (hA a b)

private lemma contDiff_matrix_entry {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [DecidableEq m] {r : WithTop ℕ∞} {A : E → Matrix m m ℂ}
    (hA : ContDiff ℝ r A) (a b : m) : ContDiff ℝ r (fun x ↦ A x a b) :=
  (matrixEntryCLM a b).contDiff.comp hA

private lemma hasDerivAt_matrix_of_entries {L : ℕ} {A : ℝ → Matrix (Fin L) (Fin L) ℂ}
    {A' : Matrix (Fin L) (Fin L) ℂ} {t₀ : ℝ}
    (hA : ∀ a b, HasDerivAt (fun t ↦ A t a b) (A' a b) t₀) : HasDerivAt A A' t₀ := by
  rw [show A = fun t ↦ ∑ a : Fin L, ∑ b : Fin L, matrixSingleCLM a b (A t a b) from
    funext fun t ↦ matrix_eq_sum_single (A t), matrix_eq_sum_single A']
  exact HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
    (matrixSingleCLM a b).hasFDerivAt.comp_hasDerivAt t₀ (hA a b)

private lemma hasDerivAt_matrix_entry {L : ℕ} {A : ℝ → Matrix (Fin L) (Fin L) ℂ}
    {A' : Matrix (Fin L) (Fin L) ℂ} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (a b : Fin L) : HasDerivAt (fun t ↦ A t a b) (A' a b) t₀ :=
  (matrixEntryCLM a b).hasFDerivAt.comp_hasDerivAt t₀ hA

private lemma integral_matrix_apply {α m : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype m] [DecidableEq m] {F : α → Matrix m m ℂ} (hF : Integrable F μ) (a b : m) :
    (∫ x, F x ∂μ) a b = ∫ x, F x a b ∂μ := ((matrixEntryCLM a b).integral_comp_comm hF).symm

private lemma integrable_matrix_of_entry_bound {α m : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [Fintype m] [DecidableEq m] {F : α → Matrix m m ℂ} (hcont : Continuous F)
    (hbd : ∃ C : ℝ, ∀ x a b, ‖F x a b‖ ≤ C) : Integrable F μ := by
  obtain ⟨C, hC⟩ := hbd
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (∑ a : m, ∑ b : m, max C 0 * ‖(Matrix.single a b (1 : ℂ) : Matrix m m ℂ)‖)
    (ae_of_all _ fun x ↦ ?_)
  conv_lhs => rw [matrix_eq_sum_single (F x)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ ↦ (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hC x a b).trans (le_max_left C 0)) (norm_nonneg _))))

private lemma integrable_one_sub_of_entry_le_one {α m : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [Fintype m] [DecidableEq m] {F : α → Matrix m m ℂ} (hcont : Continuous F)
    (hbd : ∀ x a b, ‖F x a b‖ ≤ 1) : Integrable (fun x ↦ (1 : Matrix m m ℂ) - F x) μ :=
  integrable_matrix_of_entry_bound (continuous_const.sub hcont) ⟨2, fun x a b ↦
    (norm_sub_le _ _).trans <| by
      have h1 : ‖(1 : Matrix m m ℂ) a b‖ ≤ 1 := by
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      linarith [hbd x a b]⟩

private lemma one_sub_one_add_inv_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hu : IsUnit (1 + A)) :
    (1 : Matrix m m ℂ) - (1 + A)⁻¹ = A * (1 + A)⁻¹ := by
  have hmul : (1 + A) * (1 + A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [Matrix.add_mul, Matrix.one_mul] at hmul; exact (eq_sub_of_add_eq' hmul).symm

private lemma norm_mat_mul_le_of_entry_le_one {m n p : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (i : m) (j : p) (hB : ∀ l, ‖B l j‖ ≤ 1) :
    ‖(A * B) i j‖ ≤ ∑ l : n, ‖A i l‖ := by
  rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hB l) (norm_nonneg _)).trans_eq (mul_one _)

private lemma star_dotProduct_self_re_eq_sum_norm_sq {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma star_dotProduct_self_re_nonneg {n : Type*} [Fintype n] (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  rw [star_dotProduct_self_re_eq_sum_norm_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma star_mulVec_dotProduct_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (M : Matrix m m ℂ) (u v : n → ℂ) :
    star (A *ᵥ u) ⬝ᵥ (M *ᵥ (A *ᵥ v)) = star u ⬝ᵥ ((Aᴴ * M * A) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma star_mulVec_dotProduct_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (v : n → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private lemma col_eq_mulVec_single {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (j : n) : A.col j = A *ᵥ Pi.single j (1 : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma conjTranspose_mul_mul_apply {m n : Type*} [Fintype m]
    (A : Matrix m n ℂ) (M : Matrix m m ℂ) (i j : n) :
    (Aᴴ * M * A) i j = star (A.col i) ⬝ᵥ (M *ᵥ A.col j) := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Matrix.col_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private lemma posSemidef_cauchy_schwarz {m : Type*} [Fintype m]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (x y : m → ℂ) :
    ‖star x ⬝ᵥ (R *ᵥ y)‖ ^ 2 ≤ (star x ⬝ᵥ (R *ᵥ x)).re * (star y ⬝ᵥ (R *ᵥ y)).re := by
  classical
  set S : Matrix m m ℂ := CFC.sqrt R
  have hsq : S * S = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
  have hdot : ∀ u v : m → ℂ, star u ⬝ᵥ (R *ᵥ v) = star (S *ᵥ u) ⬝ᵥ (S *ᵥ v) := fun u v ↦ by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hS, hsq]
  rw [hdot x y, hdot x x, hdot y y, star_dotProduct_self_re_eq_sum_norm_sq,
    star_dotProduct_self_re_eq_sum_norm_sq]
  have h1 : ‖star (S *ᵥ x) ⬝ᵥ (S *ᵥ y)‖ ≤ ∑ i, ‖(S *ᵥ x) i‖ * ‖(S *ᵥ y) i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.star_apply, norm_mul, norm_star])
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖(S *ᵥ x) i‖) (fun i ↦ ‖(S *ᵥ y) i‖))

private lemma norm_quad_res_le_sqrt_prod {m : Type*} [Fintype m] {R : Matrix m m ℂ}
    (hR : R.PosSemidef) {u v : m → ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hu : (star u ⬝ᵥ (R *ᵥ u)).re ≤ a) (hv : (star v ⬝ᵥ (R *ᵥ v)).re ≤ b) :
    ‖star u ⬝ᵥ (R *ᵥ v)‖ ≤ Real.sqrt a * Real.sqrt b := by
  rw [← Real.sqrt_mul ha, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt ((posSemidef_cauchy_schwarz hR u v).trans
    (mul_le_mul hu hv (hR.re_dotProduct_nonneg v) ha))

private lemma posSemidef_mul_self_le_smul {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} {c : ℝ} (hA : A.PosSemidef)
    (hAc : ((c : ℂ) • (1 : Matrix m m ℂ) - A).PosSemidef) :
    ((c : ℂ) • A - A * A).PosSemidef := by
  set S : Matrix m m ℂ := CFC.sqrt A
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have heq : (c : ℂ) • A - A * A = S * ((c : ℂ) • (1 : Matrix m m ℂ) - A) * S := by
    rw [← hsq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [heq]; simpa only [hS] using hAc.mul_mul_conjTranspose_same S

private lemma re_dotProduct_le_of_posSemidef_sub {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hAB : (B - A).PosSemidef) (v : m → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
  have hq : 0 ≤ (star v ⬝ᵥ ((B - A) *ᵥ v)).re := hAB.re_dotProduct_nonneg v
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hq; linarith

private lemma re_dotProduct_res_le_self {m : Type*} [Fintype m] [DecidableEq m]
    {R : Matrix m m ℂ} (hR1 : (1 - R).PosSemidef) (u : m → ℂ) :
    (star u ⬝ᵥ (R *ᵥ u)).re ≤ (star u ⬝ᵥ u).re := by
  simpa only [Matrix.one_mulVec] using re_dotProduct_le_of_posSemidef_sub hR1 u

private lemma re_dotProduct_res_single_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {R : Matrix m m ℂ} (hR1 : (1 - R).PosSemidef) (b : m) :
    (star (Pi.single b (1 : ℂ)) ⬝ᵥ (R *ᵥ Pi.single b (1 : ℂ))).re ≤ 1 := by
  simpa [dotProduct, Pi.single_apply] using re_dotProduct_res_le_self hR1 (Pi.single b (1 : ℂ))

private lemma norm_star_dot_res_le {m : Type*} [Fintype m] [DecidableEq m]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (hR1 : (1 - R).PosSemidef) (u v : m → ℂ) :
    ‖star u ⬝ᵥ (R *ᵥ v)‖ ≤ Real.sqrt ((star u ⬝ᵥ u).re) * Real.sqrt ((star v ⬝ᵥ v).re) :=
  norm_quad_res_le_sqrt_prod hR (star_dotProduct_self_re_nonneg u)
    (re_dotProduct_res_le_self hR1 u) (re_dotProduct_res_le_self hR1 v)

private lemma norm_entry_le_one_of_posSemidef {m : Type*} [Finite m] [DecidableEq m]
    {R : Matrix m m ℂ} (hR : R.PosSemidef) (hR1 : (1 - R).PosSemidef) (a b : m) :
    ‖R a b‖ ≤ 1 := by
  let _ : Fintype m := Fintype.ofFinite m
  rw [show R a b = star (Pi.single a (1 : ℂ)) ⬝ᵥ (R *ᵥ Pi.single b (1 : ℂ)) by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]]
  simpa [dotProduct, Pi.single_apply] using
    norm_star_dot_res_le hR hR1 (Pi.single a 1) (Pi.single b 1)

private lemma single_conjTranspose {p q : Type*} [DecidableEq p] [DecidableEq q] (i : p) (j : q) :
    (Matrix.single i j (1 : ℂ) : Matrix p q ℂ)ᴴ = Matrix.single j i (1 : ℂ) := by
  ext r s; simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
  by_cases h : i = s ∧ j = r <;> simp [h, and_comm]

private lemma mul_single_mul_apply {p q r s : Type*} [Fintype q] [Fintype r] [DecidableEq q]
    [DecidableEq r] (A : Matrix p q ℂ) (B : Matrix r s ℂ) (i : q) (j : r) (a : p) (b : s) :
    (A * Matrix.single i j (1 : ℂ) * B) a b = A a i * B j b := by
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro y _ hy; rw [Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm hy], zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Unit-scaled complex perturbation direction `(√2)⁻¹` (`false`) or `i (√2)⁻¹` (`true`). -/
def weichselbergerDirEta (b : Bool) : ℂ :=
  if b then Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- Evaluation of `weichselbergerDirEta` at `false` (real coordinate direction `1/√2`). -/
@[simp]
theorem weichselbergerDirEta_false :
    weichselbergerDirEta false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp [weichselbergerDirEta]

/-- Evaluation of `weichselbergerDirEta` at `true` (imaginary coordinate direction `i/√2`). -/
@[simp]
theorem weichselbergerDirEta_true :
    weichselbergerDirEta true = Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp [weichselbergerDirEta]

/-- Norm bound `‖weichselbergerDirEta b‖ ≤ 1`. -/
theorem norm_weichselbergerDirEta_le_one (b : Bool) : ‖weichselbergerDirEta b‖ ≤ 1 := by
  have hsq : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
  cases b <;> simp only [weichselbergerDirEta, Bool.false_eq_true, ↓reduceIte, norm_mul,
    Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg 2))] <;>
    exact inv_le_one_of_one_le₀ hsq

private lemma sum_bool_two_re_dirEta_mul_sq (c : ℂ) :
    (2 * (weichselbergerDirEta false * c).re) ^ 2 + (2 * (weichselbergerDirEta true * c).re) ^ 2 =
      2 * ‖c‖ ^ 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [weichselbergerDirEta, Bool.false_eq_true, ↓reduceIte, Complex.I_mul, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [hne]; nlinarith [hsq]

private lemma stein_dirEta (conj : Bool) (A B : ℂ) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((weichselbergerDirEta false * A + star (weichselbergerDirEta false) * B) +
        (if conj then -Complex.I else Complex.I) * (weichselbergerDirEta true * A +
          star (weichselbergerDirEta true) * B)) =
      if conj then A else B := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
  cases conj <;>
    (simp only [weichselbergerDirEta, Bool.false_eq_true, ↓reduceIte, Complex.star_def, map_mul,
      Complex.conj_I,
      Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
     field_simp [hne]; rw [hsq]; ring_nf; simp only [Complex.I_sq]; ring)

private lemma fderiv_single_eq_of_hasDerivAt {α E : Type*} [Finite α] [DecidableEq α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (α → ℝ) → E} {x : α → ℝ} {p : α} {D : E}
    (hf : DifferentiableAt ℝ f x)
    (hD : HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single p (1 : ℝ))) D 0) :
    fderiv ℝ f x (Pi.single p (1 : ℝ)) = D := by
  let _ : Fintype α := Fintype.ofFinite α
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single p (1 : ℝ)) (Pi.single p (1 : ℝ)) 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single p (1 : ℝ) : α → ℝ)).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single p (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hfx.comp_hasDerivAt (0 : ℝ) hline).unique hD

private lemma realPairToComplex_single {ι : Type*} [DecidableEq ι] (idx : ι) (b : Bool) (j : ι) :
    realPairToComplex (Pi.single (idx, b) (1 : ℝ)) j = if j =
      idx then weichselbergerDirEta b else 0 := by
  by_cases h : j = idx
  · subst h; cases b <;> simp [realPairToComplex_apply, weichselbergerDirEta, div_eq_inv_mul,
    mul_comm]
  · simp [realPairToComplex_apply, h]

private lemma dotProduct_res_vecMulVec_res {L : ℕ} (R : Matrix (Fin L) (Fin L) ℂ)
    (u v a w : Fin L → ℂ) :
    star u ⬝ᵥ ((R * Matrix.vecMulVec a (star w) * R) *ᵥ v) =
      (star u ⬝ᵥ (R *ᵥ a)) * (star w ⬝ᵥ (R *ᵥ v)) := by
  have hmv : Matrix.vecMulVec a (star w) *ᵥ (R *ᵥ v) = (star w ⬝ᵥ (R *ᵥ v)) • a := by
    ext p; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmv,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]

/-- Spectral-norm column sum bound `∑ i', ‖uᴴ R f_{i'}‖² ≤ cF² (uᴴ R u).re` for `0 ⪯ R ⪯ 1`. -/
theorem sum_col_norm_sq_res_le {L N : ℕ} (FRk : Matrix (Fin L) (Fin N) ℂ)
    {cF : ℝ} (hcF : 0 ≤ cF)
    (hFR : (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - FRkᴴ * FRk).PosSemidef)
    {R : Matrix (Fin L) (Fin L) ℂ} (hR : R.PosSemidef) (hR1 : (1 - R).PosSemidef)
    (u : Fin L → ℂ) :
    ∑ i' : Fin N, ‖star u ⬝ᵥ (R *ᵥ FRk.col i')‖ ^ 2 ≤ cF ^ 2 * (star u ⬝ᵥ (R *ᵥ u)).re := by
  have hRh : Rᴴ = R := hR.isHermitian.eq
  have hentry : ∀ i' : Fin N, ‖star u ⬝ᵥ (R *ᵥ FRk.col i')‖ ^ 2 = ‖(FRkᴴ *ᵥ (R *ᵥ u)) i'‖ ^ 2 :=
    fun i' ↦ by
      have h1 : star (star u ⬝ᵥ (R *ᵥ FRk.col i')) = (FRkᴴ *ᵥ (R *ᵥ u)) i' := by
        calc star (star u ⬝ᵥ (R *ᵥ FRk.col i')) = star (R *ᵥ FRk.col i') ⬝ᵥ u := by
              simp [dotProduct, mul_comm]
          _ = star (FRk.col i') ⬝ᵥ (R *ᵥ u) := by
              rw [Matrix.star_mulVec, hRh, ← Matrix.dotProduct_mulVec]
          _ = (FRkᴴ *ᵥ (R *ᵥ u)) i' := by
            simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      rw [← h1, norm_star]
  simp_rw [hentry]; rw [← star_dotProduct_self_re_eq_sum_norm_sq]
  have hFR_adj : (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) -
    (FRkᴴ)ᴴ * FRkᴴ).PosSemidef :=
    by simpa only [Matrix.conjTranspose_conjTranspose] using
      posSemidef_mul_conjTranspose_le_of_conjTranspose_mul_le hcF hFR
  calc (star (FRkᴴ *ᵥ (R *ᵥ u)) ⬝ᵥ (FRkᴴ *ᵥ (R *ᵥ u))).re
      ≤ cF ^ 2 * (star (R *ᵥ u) ⬝ᵥ (R *ᵥ u)).re := re_dotProduct_conjTranspose_mul_le hFR_adj _
    _ = cF ^ 2 * (star u ⬝ᵥ ((R * R) *ᵥ u)).re := by rw [star_mulVec_dotProduct_self, hRh]
    _ ≤ cF ^ 2 * (star u ⬝ᵥ (R *ᵥ u)).re := mul_le_mul_of_nonneg_left
        (re_dotProduct_le_of_posSemidef_sub (posSemidef_mul_self_le_self_of_le_one hR hR1) u)
        (sq_nonneg cF)

private lemma sum_dirEta_weighted_le {α β : Type*} [Fintype α] [Fintype β]
    {a c : ℝ} (hc : 0 ≤ c) {w : α → β → ℝ} (hw : ∀ i j, w i j ^ 2 ≤ c)
    {u : α → ℂ} {v : β → ℂ} {su sv : ℝ}
    (hu : ∑ i : α, ‖u i‖ ^ 2 ≤ su) (hv : ∑ j : β, ‖v j‖ ^ 2 ≤ sv)
    {f : α → β → Bool → ℝ} {sgn : ℝ} (hsgn : |sgn| = 1)
    (hf : ∀ i j b, f i j b =
      2 * (weichselbergerDirEta b * (((sgn * a * w i j : ℝ) : ℂ) * u i * v j)).re) :
    ∑ i : α, ∑ j : β, ∑ b : Bool, (f i j b) ^ 2 ≤ (2 * a ^ 2) * c * su * sv := by
  have hsu : 0 ≤ su := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hu
  have hrew : ∑ i : α, ∑ j : β, ∑ b : Bool, (f i j b) ^ 2 =
      ∑ i : α, ∑ j : β, (2 * a ^ 2) * (w i j) ^ 2 * ‖u i‖ ^ 2 * ‖v j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_bool, add_comm, hf i j false, hf i j true, sum_bool_two_re_dirEta_mul_sq]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, hsgn, sq_abs]; ring
  have hprod : (2 * a ^ 2) * c * (∑ i : α, ‖u i‖ ^ 2) * (∑ j : β, ‖v j‖ ^ 2) =
      ∑ i : α, ∑ j : β, (2 * a ^ 2) * c * ‖u i‖ ^ 2 * ‖v j‖ ^ 2 := by
    rw [show (2 * a ^ 2) * c * (∑ i : α, ‖u i‖ ^ 2) =
        ∑ i : α, (2 * a ^ 2) * c * ‖u i‖ ^ 2 by rw [Finset.mul_sum], Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have h1 : ∑ i : α, ∑ j : β, (2 * a ^ 2) * (w i j) ^ 2 * ‖u i‖ ^ 2 * ‖v j‖ ^ 2 ≤
      (2 * a ^ 2) * c * (∑ i : α, ‖u i‖ ^ 2) * (∑ j : β, ‖v j‖ ^ 2) := by
    rw [hprod]; refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [show (2 * a ^ 2) * (w i j) ^ 2 * ‖u i‖ ^ 2 * ‖v j‖ ^ 2 =
          ((2 * a ^ 2) * ‖u i‖ ^ 2 * ‖v j‖ ^ 2) * (w i j) ^ 2 by ring,
      show (2 * a ^ 2) * c * ‖u i‖ ^ 2 * ‖v j‖ ^ 2 =
          ((2 * a ^ 2) * ‖u i‖ ^ 2 * ‖v j‖ ^ 2) * c by ring]
    exact mul_le_mul_of_nonneg_left (hw i j) (by positivity)
  rw [hrew]; exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hv
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))

private lemma variance_le_of_sum_fderiv_sq_le {K N : ℕ} {n : Fin K → ℕ}
    {f : WeichselbergerSample K N n → ℝ} {C : ℝ} (hcont : Continuous f)
    (hcd : ContDiff ℝ 1 (fun x ↦ f (realToWeichselberger K N n x)))
    (hfb : ∃ A : ℝ, ∀ x, |f (realToWeichselberger K N n x)| ≤ A)
    (hgrad : ∀ x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ,
      ∑ p, (fderiv ℝ (fun y ↦ f (realToWeichselberger K N n y)) x (Pi.single p 1)) ^ 2 ≤ C) :
    ProbabilityTheory.variance f (weichselbergerMeasure K N n) ≤ C := by
  let ι := (k' : Fin K) × Fin N × Fin (n k')
  let g : (ι × Bool → ℝ) → ℝ := fun x ↦ f (realToWeichselberger K N n x)
  rw [show weichselbergerMeasure K N n = (complexGaussianRealPi ι).map (realToWeichselberger K N n)
    from by rw [weichselbergerMeasure_def, map_realToWeichselberger_eq],
    ProbabilityTheory.variance_map hcont.aemeasurable
      (measurable_realToWeichselberger K N n).aemeasurable, complexGaussianRealPi_def]
  change ProbabilityTheory.variance g
      (Measure.pi fun _ : ι × Bool ↦ ProbabilityTheory.gaussianReal 0 1) ≤ C
  have hdb : ∃ B : ℝ, ∀ x p, |fderiv ℝ g x (Pi.single p 1)| ≤ B :=
    ⟨Real.sqrt (max C 0), fun x p ↦ by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (((Finset.single_le_sum (fun q _ ↦ sq_nonneg _)
        (Finset.mem_univ p)).trans (hgrad x)).trans (le_max_left C 0))⟩
  have hint : ∀ p : ι × Bool, Integrable (fun x ↦ (fderiv ℝ g x (Pi.single p 1)) ^ 2)
      (Measure.pi fun _ : ι × Bool ↦ ProbabilityTheory.gaussianReal 0 1) := fun p ↦ by
    obtain ⟨B, hB⟩ := hdb
    exact Integrable.of_bound
      (((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2).aestronglyMeasurable
      (B ^ 2) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.2 (by rw [abs_of_nonneg ((abs_nonneg _).trans (hB x p))]; exact hB x p))
  calc _ ≤ ∑ p : ι × Bool, ∫ x, (fderiv ℝ g x (Pi.single p 1)) ^ 2
            ∂(Measure.pi fun _ : ι × Bool ↦ ProbabilityTheory.gaussianReal 0 1) :=
          TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi hcd hfb hdb
    _ = ∫ x, ∑ p : ι × Bool, (fderiv ℝ g x (Pi.single p 1)) ^ 2
          ∂(Measure.pi fun _ : ι × Bool ↦ ProbabilityTheory.gaussianReal 0 1) :=
        (integral_finset_sum_h Finset.univ fun p _ ↦ hint p).symm
    _ ≤ ∫ _x, C ∂(Measure.pi fun _ : ι × Bool ↦ ProbabilityTheory.gaussianReal 0 1) :=
        integral_mono (integrable_finset_sum_h Finset.univ fun p _ ↦ hint p)
          (integrable_const C) hgrad
    _ = C := by simp

/-! ### 2. Weichselberger resolvent smoothness, bounds, and directional derivatives -/

section WeichselbergerHelpers

variable {K L N : ℕ} {n : Fin K → ℕ}
  (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
  (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
  {σsq : ℝ} {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ}

private lemma weichselbergerTerm_posSemidef (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (j : Fin K) :
    (FR j * weichselbergerHadamard (Ωtilde j) (H j) * Q j *
      (weichselbergerHadamard (Ωtilde j) (H j))ᴴ * (FR j)ᴴ).PosSemidef := by
  rw [show FR j * weichselbergerHadamard (Ωtilde j) (H j) * Q j *
      (weichselbergerHadamard (Ωtilde j) (H j))ᴴ * (FR j)ᴴ =
      (FR j * weichselbergerHadamard (Ωtilde j) (H j)) * Q j *
        (FR j * weichselbergerHadamard (Ωtilde j) (H j))ᴴ by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
  exact (hQ j).mul_mul_conjTranspose_same _

/-- Complex Woodbury identity expressing `(weichselbergerPsi ... : ℂ)` via `weichselbergerRes`. -/
theorem weichselbergerPsi_coe_eq_sub_quad (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (m : Fin (n k)) :
    let w := (FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k).col m
    (weichselbergerPsi FR Ωtilde σsq Q H k m : ℂ) =
      Q k m m - ((σsq⁻¹ : ℝ) : ℂ) * (star w ⬝ᵥ (weichselbergerRes FR Ωtilde σsq Q H *ᵥ w)) := by
  intro w
  have hSk : (CFC.sqrt (Q k))ᴴ = CFC.sqrt (Q k) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q k))).isHermitian.eq
  have hpsd : (CFC.sqrt (Q k) * weichselbergerDualRes FR Ωtilde σsq Q H k *
      CFC.sqrt (Q k)).PosSemidef := by
    simpa only [hSk] using
      (weichselbergerDualRes_posDef FR Ωtilde hσ.le hQ H k).posSemidef.mul_mul_conjTranspose_same
        (CFC.sqrt (Q k))
  have hreal : (weichselbergerPsi FR Ωtilde σsq Q H k m : ℂ) =
      (CFC.sqrt (Q k) * weichselbergerDualRes FR Ωtilde σsq Q H k * CFC.sqrt (Q k)) m m := by
    apply Complex.ext <;>
      simp [weichselbergerPsi_def, (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := m))).2.symm]
  have hW1 := congrArg (fun M : Matrix (Fin (n k)) (Fin (n k)) ℂ ↦ M m m)
    (weichselbergerDualRes_eq_sub_res FR Ωtilde hσ hQ H k)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hW1
  rw [hreal, ← hW1, ← conjTranspose_mul_mul_apply (FR k * weichselbergerHadamard (Ωtilde k) (H k) *
    Q k)]
  simp only [Matrix.conjTranspose_mul, (hQ k).isHermitian.eq, Matrix.mul_assoc]

/-- Real Woodbury identity expressing `weichselbergerPsi` via `weichselbergerRes`. -/
theorem weichselbergerPsi_eq_sub_quad (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (m : Fin (n k)) :
    let w := (FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k).col m
    weichselbergerPsi FR Ωtilde σsq Q H k m =
      (Q k m m).re - σsq⁻¹ * (star w ⬝ᵥ (weichselbergerRes FR Ωtilde σsq Q H *ᵥ w)).re := by
  simpa only [Complex.ofReal_re, Complex.sub_re, Complex.re_ofReal_mul] using
    congrArg Complex.re (weichselbergerPsi_coe_eq_sub_quad FR Ωtilde hσ hQ H k m)

/-- Diagonal upper bound `weichselbergerPsi FR Ωtilde σsq Q H k m ≤ (Q k m m).re`. -/
theorem weichselbergerPsi_le_diag_re (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (m : Fin (n k)) :
    weichselbergerPsi FR Ωtilde σsq Q H k m ≤ (Q k m m).re := by
  rw [weichselbergerPsi_eq_sub_quad FR Ωtilde hσ hQ H k m]
  have hnn := (weichselbergerRes_posDef FR Ωtilde hσ.le hQ H).posSemidef.re_dotProduct_nonneg
    ((FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k).col m)
  simp only [RCLike.re_to_complex] at hnn
  nlinarith [inv_nonneg.2 hσ.le]

/-- Resolvent quadratic-form bound on columns of `FR k * G_k * Q k`. -/
theorem weichselbergerRes_quad_Qcol_le (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (m : Fin (n k)) :
    let w := (FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k).col m
    (star w ⬝ᵥ (weichselbergerRes FR Ωtilde σsq Q H *ᵥ w)).re ≤ σsq * (Q k m m).re := by
  intro w; have hnn := weichselbergerPsi_nonneg FR Ωtilde hσ.le hQ H k m
  rw [weichselbergerPsi_eq_sub_quad FR Ωtilde hσ hQ H k m] at hnn
  have hmul := mul_le_mul_of_nonneg_left
    (show σsq⁻¹ * (star w ⬝ᵥ (weichselbergerRes FR Ωtilde σsq Q H *ᵥ w)).re ≤ (Q k m m).re by
      linarith) hσ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at hmul

/-- Leave-one-out resolvent quadratic-form bound along `B_k D_k v`. -/
theorem weichselbergerLeaveOne_dual_quad_le (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (v : Fin (n k) → ℂ) :
    let B := FR k * weichselbergerHadamard (Ωtilde k) (H k) * CFC.sqrt (Q k)
    let D := weichselbergerDualRes FR Ωtilde σsq Q H k
    (star (B *ᵥ (D *ᵥ v)) ⬝ᵥ
        ((weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹ *ᵥ (B *ᵥ (D *ᵥ v)))).re ≤
      σsq * (star v ⬝ᵥ v).re := by
  intro B D; set Winv := (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹
  have hS : (CFC.sqrt (Q k))ᴴ = CFC.sqrt (Q k) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q k))).isHermitian.eq
  set X : Matrix (Fin (n k)) (Fin (n k)) ℂ := ((σsq⁻¹ : ℝ) : ℂ) • (Bᴴ * Winv * B)
  have hWinv_psd := (weichselbergerLeaveOneGram_posDef FR Ωtilde hσ.le hQ H k).inv.posSemidef
  have hX_psd : X.PosSemidef :=
    posSemidef_smul_real (hWinv_psd.conjTranspose_mul_mul_same B) (inv_nonneg.2 hσ.le)
  have hD_eq : D = (1 + X)⁻¹ := by
    rw [show D = _ from weichselbergerDualRes_def FR Ωtilde σsq Q H k]
    simp only [X, B, Matrix.conjTranspose_mul, hS, Matrix.mul_assoc]; rfl
  have h1_sub : ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - D * X * D).PosSemidef := by
    rw [show (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - D * X * D =
        ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - D) + (D - D * X * D) by abel]
    exact (weichselbergerDualRes_le_one FR Ωtilde hσ.le hQ H k).add
      (hD_eq ▸ posSemidef_one_add_inv_mul_mul_inv_le hX_psd)
  have hle := re_dotProduct_le_of_posSemidef_sub h1_sub v
  have hmat : D * X * D = ((σsq⁻¹ : ℝ) : ℂ) • (Dᴴ * (Bᴴ * Winv * B) * D) := by
    rw [(weichselbergerDualRes_posDef FR Ωtilde hσ.le hQ H k).isHermitian.eq]
    simp only [X, Matrix.mul_smul, Matrix.smul_mul]; rfl
  rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
    ← star_mulVec_dotProduct_mulVec D, ← star_mulVec_dotProduct_mulVec B, Matrix.one_mulVec] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hσ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at hmul

private lemma isUnit_one_add_dualGram (hσ : 0 ≤ σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    IsUnit ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) +
      ((σsq⁻¹ : ℝ) : ℂ) • (CFC.sqrt (Q k) * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ *
        (FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹ * FR k *
        weichselbergerHadamard (Ωtilde k) (H k) * CFC.sqrt (Q k))) := by
  have hD := weichselbergerDualRes_posDef FR Ωtilde hσ hQ H k; rw [weichselbergerDualRes_def] at hD
  have hdet := hD.det_pos.ne'; rw [Matrix.det_nonsing_inv] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h0 ↦ by
    rw [h0, Ring.inverse_zero] at hdet; exact hdet rfl)

/-- Smoothness of each entry of `weichselbergerHadamard` in the real Gaussian coordinates. -/
theorem contDiff_weichselbergerHadamard_entry (k : Fin K) (i : Fin N) (m : Fin (n k)) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ ↦
        weichselbergerHadamard (Ωtilde k) (realToWeichselberger K N n x k) i m) := by
  simp only [weichselbergerHadamard_apply, realToWeichselberger_apply]
  exact contDiff_const.mul (((ContinuousLinearMap.proj (R := ℝ)
    (⟨k, i, m⟩ : (k : Fin K) × Fin N × Fin (n k))).comp (realPairToComplexCLM _)).contDiff)

private lemma contDiff_weichselbergerTerm_entry (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (k : Fin K) (a b : Fin L) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ ↦
        (FR k * weichselbergerHadamard (Ωtilde k) (realToWeichselberger K N n x k) * Q k *
          (weichselbergerHadamard (Ωtilde k) (realToWeichselberger K N n x k))ᴴ *
          (FR k)ᴴ) a b) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact ContDiff.sum fun i _ ↦ (ContDiff.sum fun m _ ↦ (ContDiff.sum fun m' _ ↦
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_weichselbergerHadamard_entry Ωtilde k j
      m')).mul contDiff_const).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
        (contDiff_weichselbergerHadamard_entry Ωtilde k i m))).mul contDiff_const

/-- Smoothness of `weichselbergerRes` in the real Gaussian coordinates. -/
theorem contDiff_weichselbergerRes_real (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ ↦
        weichselbergerRes FR Ωtilde σsq Q (realToWeichselberger K N n x)) := by
  simp_rw [weichselbergerRes_def]
  refine contDiff_matrix_inv (contDiff_const.add (contDiff_matrix_of_entries fun a b ↦ ?_)) fun x ↦
    (Matrix.PosDef.one.add_posSemidef
      (weichselbergerGram_posSemidef FR Ωtilde hσ.le hQ (realToWeichselberger K N n x))).isUnit
  simp only [weichselbergerGram_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact contDiff_const.mul
    (ContDiff.sum fun k _ ↦ contDiff_weichselbergerTerm_entry FR Ωtilde Q k a b)

/-- Smoothness of `(weichselbergerLeaveOneGram ... k)⁻¹` in the real Gaussian coordinates. -/
theorem contDiff_weichselbergerLeaveOne_inv_real (hσ : 0 < σsq)
    (hQ : ∀ k, (Q k).PosSemidef) (k : Fin K) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ ↦
        (weichselbergerLeaveOneGram FR Ωtilde σsq Q (realToWeichselberger K N n x) k)⁻¹) := by
  refine contDiff_matrix_inv (contDiff_matrix_of_entries fun a b ↦ ?_) fun x ↦
    (weichselbergerLeaveOneGram_posDef FR Ωtilde hσ.le hQ (realToWeichselberger K N n x) k).isUnit
  simp only [weichselbergerLeaveOneGram_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  exact contDiff_const.add (contDiff_const.mul
    (ContDiff.sum fun k' _ ↦ contDiff_weichselbergerTerm_entry FR Ωtilde Q k' a b))

/-- Rank-one update of `weichselbergerHadamard` along a single real/imaginary coordinate. -/
theorem weichselbergerHadamard_dir_eq
    (x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ)
    (k' : Fin K) (i' : Fin N) (m' : Fin (n k')) (b : Bool) (t : ℝ) :
    weichselbergerHadamard (Ωtilde k')
        (realToWeichselberger K N n (x + t • Pi.single (⟨k', i', m'⟩, b) (1 : ℝ)) k') =
      weichselbergerHadamard (Ωtilde k') (realToWeichselberger K N n x k') +
        ((t : ℂ) * ((Ωtilde k' i' m' : ℂ) * weichselbergerDirEta b)) • Matrix.single i' m' (1 : ℂ)
          := by
  ext i m
  simp only [weichselbergerHadamard_apply, realToWeichselberger_apply, realPairToComplex_add,
    realPairToComplex_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    realPairToComplex_single, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single,
    Matrix.of_apply]
  by_cases h : i = i' ∧ m = m'
  · rcases h with ⟨rfl, rfl⟩; simp only [↓reduceIte, and_self, mul_one]; ring
  · have hne : (⟨k', i, m⟩ : (k : Fin K) × Fin N × Fin (n k)) ≠ ⟨k', i', m'⟩ := fun heq ↦ h <| by
      have h2 := eq_of_heq (Sigma.ext_iff.1 heq).2
      exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    have hne' : ¬(i' = i ∧ m' = m) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
    simp [hne, hne']

/-- Invariance of user `k`'s channel under perturbations of another user `k' ≠ k`. -/
theorem weichselbergerSample_dir_ne
    (x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ)
    {k k' : Fin K} (hkk' : k ≠ k') (i' : Fin N) (m' : Fin (n k')) (b : Bool) (t : ℝ) :
    realToWeichselberger K N n (x + t • Pi.single (⟨k', i', m'⟩, b) (1 : ℝ)) k =
      realToWeichselberger K N n x k := by
  ext i m
  have hne : (⟨k, i, m⟩ : (k : Fin K) × Fin N × Fin (n k)) ≠ ⟨k', i', m'⟩ := fun h ↦
    hkk' (Sigma.ext_iff.1 h).1
  simp [realToWeichselberger_apply, realPairToComplex_single, hne]

/-- Directional derivative of `weichselbergerGram` along a single real/imaginary coordinate. -/
def weichselbergerGramDirDeriv (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) (k' : Fin K) (i' : Fin N) (m' : Fin (n k'))
    (b : Bool) : Matrix (Fin L) (Fin L) ℂ :=
  let a : Fin L → ℂ := (FR k').col i'
  let w : Fin L → ℂ := (FR k' * weichselbergerHadamard (Ωtilde k') (H k') * Q k').col m'
  ((σsq⁻¹ : ℝ) : ℂ) • ((Ωtilde k' i' m' : ℂ) •
    (weichselbergerDirEta b • Matrix.vecMulVec a (star w) +
      star (weichselbergerDirEta b) • Matrix.vecMulVec w (star a)))

/-- Rank-two sandwich expansion of `R * weichselbergerGramDirDeriv ... * R` for any matrix `R`. -/
theorem mul_weichselbergerGramDirDeriv_mul (σsq : ℝ) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (H : WeichselbergerSample K N n) (k' : Fin K) (i' : Fin N) (m' : Fin (n k'))
    (b : Bool) (R : Matrix (Fin L) (Fin L) ℂ) :
    let a : Fin L → ℂ := (FR k').col i'
    let w : Fin L → ℂ := (FR k' * weichselbergerHadamard (Ωtilde k') (H k') * Q k').col m'
    R * weichselbergerGramDirDeriv FR Ωtilde σsq Q H k' i' m' b * R =
      ((σsq⁻¹ * Ωtilde k' i' m' : ℝ) : ℂ) •
        (weichselbergerDirEta b • (R * Matrix.vecMulVec a (star w) * R) +
          star (weichselbergerDirEta b) • (R * Matrix.vecMulVec w (star a) * R)) := by
  simp only [weichselbergerGramDirDeriv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, smul_smul, Complex.ofReal_mul]

private lemma hasDerivAt_weichselbergerTerm_dir (hQ : ∀ k, (Q k).PosSemidef)
    (x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ)
    (k' : Fin K) (i' : Fin N) (m' : Fin (n k')) (b : Bool) (k : Fin K) :
    let H := realToWeichselberger K N n x
    let a : Fin L → ℂ := (FR k').col i'
    let w : Fin L → ℂ := (FR k' * weichselbergerHadamard (Ωtilde k') (H k') * Q k').col m'
    HasDerivAt
      (fun t : ℝ ↦
        let Ht := realToWeichselberger K N n (x + t • Pi.single (⟨k', i', m'⟩, b) (1 : ℝ))
        FR k * weichselbergerHadamard (Ωtilde k) (Ht k) * Q k *
          (weichselbergerHadamard (Ωtilde k) (Ht k))ᴴ * (FR k)ᴴ)
      (if k = k' then (Ωtilde k' i' m' : ℂ) •
        (weichselbergerDirEta b • Matrix.vecMulVec a (star w) +
          star (weichselbergerDirEta b) • Matrix.vecMulVec w (star a))
       else 0) 0 := by
  intro H a w
  by_cases hkk' : k = k'
  · subst hkk'; simp only [↓reduceIte]; refine hasDerivAt_matrix_of_entries fun p q ↦ ?_
    set G := weichselbergerHadamard (Ωtilde k) (H k)
    set c : ℂ := (Ωtilde k i' m' : ℂ) * weichselbergerDirEta b
    set E : Matrix (Fin N) (Fin (n k)) ℂ := Matrix.single i' m' (1 : ℂ)
    have hfn : ∀ t : ℝ, (FR k * weichselbergerHadamard (Ωtilde k)
          (realToWeichselberger K N n (x + t • Pi.single (⟨k, i', m'⟩, b) (1 : ℝ)) k) * Q k *
          (weichselbergerHadamard (Ωtilde k)
            (realToWeichselberger K N n (x + t • Pi.single (⟨k, i', m'⟩, b) (1 : ℝ)) k))ᴴ *
          (FR k)ᴴ) p q = (FR k * G * Q k * Gᴴ * (FR k)ᴴ) p q +
          (t : ℂ) * (c * (FR k * E * Q k * Gᴴ * (FR k)ᴴ) p q +
            star c * (FR k * G * Q k * Eᴴ * (FR k)ᴴ) p q) +
          ((t : ℂ) * (t : ℂ)) * (c * star c * (FR k * E * Q k * Eᴴ * (FR k)ᴴ) p q) := fun t ↦ by
      rw [weichselbergerHadamard_dir_eq Ωtilde x k i' m' b t]
      have hGadj : (G + ((t : ℂ) * c) • E)ᴴ = Gᴴ + ((t : ℂ) * star c) • Eᴴ := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_mul',
          Complex.star_def, Complex.conj_ofReal]
      rw [hGadj]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [hfn]
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (t : ℂ)) (0 : ℂ) 0 := by simpa using h1.fun_mul h1
    refine (((h1.mul_const _).const_add _).fun_add (h2.mul_const _)).congr_deriv ?_
    simp only [one_mul, zero_mul, add_zero]
    have hE1 : (FR k * E * Q k * Gᴴ * (FR k)ᴴ) p q = a p * star (w q) := by
      rw [Matrix.mul_assoc (FR k * E) (Q k), Matrix.mul_assoc (FR k * E) (Q k * Gᴴ),
        mul_single_mul_apply]
      have hadj : (FR k * G * Q k)ᴴ = Q k * Gᴴ * (FR k)ᴴ := by
        simp only [Matrix.conjTranspose_mul, (hQ k).isHermitian.eq, Matrix.mul_assoc]
      rw [← hadj]; rfl
    have hE2 : (FR k * G * Q k * Eᴴ * (FR k)ᴴ) p q = w p * star (a q) := by
      rw [single_conjTranspose, mul_single_mul_apply]; rfl
    rw [hE1, hE2]
    simp only [c, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]; ring
  · simp only [hkk', ↓reduceIte]
    simp_rw [weichselbergerSample_dir_ne x hkk' i' m' b]; exact hasDerivAt_const 0 _

/-- Exact directional derivative of `weichselbergerRes` along a real/imaginary coordinate. -/
theorem hasDerivAt_weichselbergerRes_dir (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ)
    (k' : Fin K) (i' : Fin N) (m' : Fin (n k')) (b : Bool) :
    let H := realToWeichselberger K N n x
    let R := weichselbergerRes FR Ωtilde σsq Q H
    HasDerivAt
      (fun t : ℝ ↦ weichselbergerRes FR Ωtilde σsq Q
        (realToWeichselberger K N n (x + t • Pi.single (⟨k', i', m'⟩, b) (1 : ℝ))))
      (-(R * weichselbergerGramDirDeriv FR Ωtilde σsq Q H k' i' m' b * R)) 0 := by
  intro H R
  have hG : HasDerivAt (fun t : ℝ ↦ weichselbergerGram FR Ωtilde σsq Q
      (realToWeichselberger K N n (x + t • Pi.single (⟨k', i', m'⟩, b) (1 : ℝ))))
      (weichselbergerGramDirDeriv FR Ωtilde σsq Q H k' i' m' b) 0 := by
    have hrew : ∀ t : ℝ, weichselbergerGram FR Ωtilde σsq Q
        (realToWeichselberger K N n (x + t • Pi.single (⟨k', i', m'⟩, b) (1 : ℝ))) =
        σsq⁻¹ • ∑ k : Fin K,
          let Ht := realToWeichselberger K N n (x + t • Pi.single (⟨k', i', m'⟩, b) (1 : ℝ))
          FR k * weichselbergerHadamard (Ωtilde k) (Ht k) * Q k *
            (weichselbergerHadamard (Ωtilde k) (Ht k))ᴴ * (FR k)ᴴ := fun t ↦ by
      rw [weichselbergerGram_def]; ext p q; simp [Complex.real_smul]
    simp_rw [hrew]
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      hasDerivAt_weichselbergerTerm_dir FR Ωtilde hQ x k' i' m' b k
    rw [Finset.sum_ite_eq' Finset.univ k',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ k') h] at hsum
    refine (hsum.const_smul σsq⁻¹).congr_deriv ?_
    ext p q; simp [weichselbergerGramDirDeriv, Complex.real_smul, H]
  simp_rw [weichselbergerRes_def]
  have hunit : IsUnit (1 + weichselbergerGram FR Ωtilde σsq Q
      (realToWeichselberger K N n (x + (0 : ℝ) • Pi.single (⟨k', i', m'⟩, b) (1 : ℝ)))) := by
    simpa only [zero_smul, add_zero] using
      (Matrix.PosDef.one.add_posSemidef (weichselbergerGram_posSemidef FR Ωtilde hσ.le hQ H)).isUnit
  simpa only [zero_smul, add_zero, R, H, weichselbergerRes_def] using
    hasDerivAt_matrix_inv (hG.const_add 1) hunit

private lemma re_dotProduct_res_gramDirDeriv_res (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k' : Fin K) (i' : Fin N) (m' : Fin (n k')) (b : Bool)
    (u : Fin L → ℂ) :
    let R := weichselbergerRes FR Ωtilde σsq Q H
    let a : Fin L → ℂ := (FR k').col i'
    let w : Fin L → ℂ := (FR k' * weichselbergerHadamard (Ωtilde k') (H k') * Q k').col m'
    (star u ⬝ᵥ ((R * weichselbergerGramDirDeriv FR Ωtilde σsq Q H k' i' m' b * R) *ᵥ u)).re =
      2 * (weichselbergerDirEta b * (((σsq⁻¹ * Ωtilde k' i' m' : ℝ) : ℂ) *
        (star u ⬝ᵥ (R *ᵥ a)) * (star w ⬝ᵥ (R *ᵥ u)))).re := by
  intro R a w
  have hRh : Rᴴ = R := (weichselbergerRes_posDef FR Ωtilde hσ.le hQ H).isHermitian.eq
  have hconj : ∀ x y : Fin L → ℂ, star (star x ⬝ᵥ (R *ᵥ y)) = star y ⬝ᵥ (R *ᵥ x) := fun x y ↦ by
    calc star (star x ⬝ᵥ (R *ᵥ y)) = star (R *ᵥ y) ⬝ᵥ x := by simp [dotProduct, mul_comm]
      _ = star y ⬝ᵥ (R *ᵥ x) := by rw [Matrix.star_mulVec, hRh, ← Matrix.dotProduct_mulVec]
  rw [mul_weichselbergerGramDirDeriv_mul, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_res_vecMulVec_res, dotProduct_res_vecMulVec_res, ← hconj w u,
    ← hconj u a]
  set z : ℂ := weichselbergerDirEta b * ((star u ⬝ᵥ (R *ᵥ a)) * (star w ⬝ᵥ (R *ᵥ u)))
  simp only [smul_eq_mul]
  rw [show weichselbergerDirEta b * ((star u ⬝ᵥ (R *ᵥ a)) * (star w ⬝ᵥ (R *ᵥ u))) +
      star (weichselbergerDirEta b) * (star (star w ⬝ᵥ (R *ᵥ u)) * star (star u ⬝ᵥ (R *ᵥ a))) =
        z + star z from by
    simp only [z, star_mul']; ring, Complex.re_ofReal_mul, Complex.add_re, Complex.star_def,
    Complex.conj_re, show weichselbergerDirEta b * (((σsq⁻¹ * Ωtilde k' i' m' : ℝ) : ℂ) *
      (star u ⬝ᵥ (R *ᵥ a)) * (star w ⬝ᵥ (R *ᵥ u))) =
      ((σsq⁻¹ * Ωtilde k' i' m' : ℝ) : ℂ) * z from by simp only [z]; ring,
    Complex.re_ofReal_mul]; ring

private lemma hasDerivAt_re_quad_res_const (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ)
    (k' : Fin K) (i' : Fin N) (m' : Fin (n k')) (b : Bool) (u : Fin L → ℂ) :
    let H := realToWeichselberger K N n x
    let R := weichselbergerRes FR Ωtilde σsq Q H
    HasDerivAt
      (fun t : ℝ ↦ (star u ⬝ᵥ (weichselbergerRes FR Ωtilde σsq Q
        (realToWeichselberger K N n (x + t • Pi.single (⟨k', i', m'⟩, b) 1)) *ᵥ u)).re)
      (-(2 * (weichselbergerDirEta b * (((σsq⁻¹ * Ωtilde k' i' m' : ℝ) : ℂ) *
        (star u ⬝ᵥ (R *ᵥ (FR k').col i')) *
        (star ((FR k' * weichselbergerHadamard (Ωtilde k') (H k') * Q k').col m') ⬝ᵥ
          (R *ᵥ u)))).re)) 0 := by
  intro H R
  have hR_dir := hasDerivAt_weichselbergerRes_dir FR Ωtilde hσ hQ x k' i' m' b
  have hdot : HasDerivAt
      (fun t : ℝ ↦ star u ⬝ᵥ (weichselbergerRes FR Ωtilde σsq Q
        (realToWeichselberger K N n (x + t • Pi.single (⟨k', i', m'⟩, b) 1)) *ᵥ u))
      (star u ⬝ᵥ ((-(R * weichselbergerGramDirDeriv FR Ωtilde σsq Q H k' i' m' b * R)) *ᵥ u))
      0 := by
    simp only [dotProduct, Matrix.mulVec]
    exact HasDerivAt.fun_sum fun l _ ↦ (HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_matrix_entry hR_dir l j).mul_const _).const_mul _
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdot).congr_deriv ?_
  rw [Complex.reCLM_apply, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re,
    re_dotProduct_res_gramDirDeriv_res FR Ωtilde hσ hQ H k' i' m' b u]

private lemma sum_m_norm_sq_res_le (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    {cQ : ℝ} (hcQ : 0 ≤ cQ)
    (hQle : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k' : Fin K) (u : Fin L → ℂ) :
    let R := weichselbergerRes FR Ωtilde σsq Q H
    let G' := weichselbergerHadamard (Ωtilde k') (H k')
    ∑ m' : Fin (n k'), ‖star ((FR k' * G' * Q k').col m') ⬝ᵥ (R *ᵥ u)‖ ^ 2 ≤
      cQ * σsq * (star u ⬝ᵥ (R *ᵥ u)).re := by
  intro R G'; set v : Fin (n k') → ℂ := (G'ᴴ * (FR k')ᴴ) *ᵥ (R *ᵥ u)
  have hQh : (Q k')ᴴ = Q k' := (hQ k').isHermitian.eq
  have hentry : ∀ m' : Fin (n k'),
      star ((FR k' * G' * Q k').col m') ⬝ᵥ (R *ᵥ u) = (Q k' *ᵥ v) m' := fun m' ↦ by
    have hadj : (FR k' * G' * Q k')ᴴ = Q k' * (G'ᴴ * (FR k')ᴴ) := by
      simp only [Matrix.conjTranspose_mul, hQh, Matrix.mul_assoc]
    calc star ((FR k' * G' * Q k').col m') ⬝ᵥ (R *ᵥ u)
        = ((FR k' * G' * Q k')ᴴ *ᵥ (R *ᵥ u)) m' := by
            simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
      _ = (Q k' *ᵥ v) m' := by rw [hadj, ← Matrix.mulVec_mulVec]
  simp_rw [hentry]; rw [← star_dotProduct_self_re_eq_sum_norm_sq, star_mulVec_dotProduct_self, hQh]
  have hstep1 := re_dotProduct_le_of_posSemidef_sub
    (posSemidef_mul_self_le_smul (hQ k') (hQle k')) v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hstep1
  have hvQ : (star v ⬝ᵥ (Q k' *ᵥ v)).re =
      (star (R *ᵥ u) ⬝ᵥ ((FR k' * G' * Q k' * G'ᴴ * (FR k')ᴴ) *ᵥ (R *ᵥ u))).re := by
    rw [show FR k' * G' * Q k' * G'ᴴ * (FR k')ᴴ = (G'ᴴ * (FR k')ᴴ)ᴴ * Q k' * (G'ᴴ * (FR k')ᴴ) by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc],
      ← star_mulVec_dotProduct_mulVec]
  have hsub : (weichselbergerGram FR Ωtilde σsq Q H -
      ((σsq⁻¹ : ℝ) : ℂ) • (FR k' * G' * Q k' * G'ᴴ * (FR k')ᴴ)).PosSemidef := by
    rw [weichselbergerGram_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k'),
      smul_add, add_sub_cancel_left]
    exact posSemidef_smul_real (Matrix.posSemidef_sum _ fun j _ ↦
      weichselbergerTerm_posSemidef FR Ωtilde hQ H j) (inv_nonneg.2 hσ.le)
  have hstep2 := re_dotProduct_le_of_posSemidef_sub hsub (R *ᵥ u)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hstep2
  have hstep3 : (star (R *ᵥ u) ⬝ᵥ (weichselbergerGram FR Ωtilde σsq Q H *ᵥ (R *ᵥ u))).re ≤
      (star u ⬝ᵥ (R *ᵥ u)).re := by
    rw [star_mulVec_dotProduct_mulVec,
      (weichselbergerRes_posDef FR Ωtilde hσ.le hQ H).isHermitian.eq]
    have hpsd := posSemidef_one_add_inv_mul_mul_inv_le
      (weichselbergerGram_posSemidef FR Ωtilde hσ.le hQ H)
    rw [← weichselbergerRes_def] at hpsd; exact re_dotProduct_le_of_posSemidef_sub hpsd u
  have hterm_bd : (star (R *ᵥ u) ⬝ᵥ ((FR k' * G' * Q k' * G'ᴴ * (FR k')ᴴ) *ᵥ (R *ᵥ u))).re ≤
      σsq * (star u ⬝ᵥ (R *ᵥ u)).re := by
    have hmul := mul_le_mul_of_nonneg_left (hstep2.trans hstep3) hσ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at hmul
  calc (star v ⬝ᵥ ((Q k' * Q k') *ᵥ v)).re ≤ cQ * (star v ⬝ᵥ (Q k' *ᵥ v)).re := hstep1
    _ ≤ cQ * (σsq * (star u ⬝ᵥ (R *ᵥ u)).re) := by
        rw [hvQ]; exact mul_le_mul_of_nonneg_left hterm_bd hcQ
    _ = cQ * σsq * (star u ⬝ᵥ (R *ᵥ u)).re := by ring

private lemma hasDerivAt_weichselbergerPsi_same_k (hσ : 0 < σsq) (hQ_psd : ∀ k, (Q k).PosSemidef)
    (x : ((k : Fin K) × Fin N × Fin (n k)) × Bool → ℝ)
    (k : Fin K) (i' : Fin N) (m m' : Fin (n k)) (b : Bool) :
    let H := realToWeichselberger K N n x
    let R := weichselbergerRes FR Ωtilde σsq Q H
    let Sk := CFC.sqrt (Q k)
    let Dk := weichselbergerDualRes FR Ωtilde σsq Q H k
    let z : Fin L → ℂ := (FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k).col m
    HasDerivAt (fun t : ℝ ↦ weichselbergerPsi FR Ωtilde σsq Q
        (realToWeichselberger K N n (x + t • Pi.single (⟨k, i', m'⟩, b) 1)) k m)
      (2 * (weichselbergerDirEta b * ((((-1 : ℝ) * σsq⁻¹ * Ωtilde k i' m' : ℝ) : ℂ) *
        (star z ⬝ᵥ (R *ᵥ (FR k).col i')) * ((Sk * Dk * Sk) m' m))).re) 0 := by
  intro H R Sk Dk z
  let Φt : ℝ → WeichselbergerSample K N n :=
    fun t ↦ realToWeichselberger K N n (x + t • Pi.single (⟨k, i', m'⟩, b) 1)
  have hR_dir := hasDerivAt_weichselbergerRes_dir FR Ωtilde hσ hQ_psd x k i' m' b
  set δz : Fin L → ℂ := ((Ωtilde k i' m' : ℂ) * weichselbergerDirEta b * Q k m' m) • (FR k).col i'
  have hz_t : ∀ t : ℝ, (FR k * weichselbergerHadamard (Ωtilde k) (Φt t k) * Q k).col m =
      z + (t : ℂ) • δz := fun t ↦ by
    ext l; rw [weichselbergerHadamard_dir_eq Ωtilde x k i' m' b t]
    simp only [Matrix.col_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, δz, z,
      mul_single_mul_apply]; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
  have hz_dir : ∀ l : Fin L, HasDerivAt
      (fun t : ℝ ↦ (FR k * weichselbergerHadamard (Ωtilde k) (Φt t k) * Q k).col m l)
      (δz l) 0 := fun l ↦ by
    simp_rw [hz_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [one_mul] using (h1.mul_const (δz l)).const_add (z l)
  have hdot : HasDerivAt
      (fun t : ℝ ↦
        let zt := (FR k * weichselbergerHadamard (Ωtilde k) (Φt t k) * Q k).col m
        star zt ⬝ᵥ (weichselbergerRes FR Ωtilde σsq Q (Φt t) *ᵥ zt))
      (star δz ⬝ᵥ (R *ᵥ z) + star z ⬝ᵥ (R *ᵥ δz) +
        star z ⬝ᵥ ((-(R * weichselbergerGramDirDeriv FR Ωtilde σsq Q H k i' m' b * R)) *ᵥ z))
      0 := by
    simp only [dotProduct, Matrix.mulVec]
    refine (HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hz_dir l)).fun_mul
        (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
          (hasDerivAt_matrix_entry hR_dir l j).fun_mul (hz_dir j))).congr_deriv ?_
    have hz0 : (FR k * weichselbergerHadamard (Ωtilde k) (Φt 0 k) * Q k).col m = z := by
      simp [Φt, z, H]
    simp only [Function.comp_apply, hz0, zero_smul, add_zero, Pi.star_apply, Complex.star_def,
      Matrix.neg_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change starRingEnd ℂ (δz l) * (R l j * z j) +
      starRingEnd ℂ (z l) *
        (-(R * weichselbergerGramDirDeriv FR Ωtilde σsq Q H k i' m' b * R) l j * z j +
        R l j * δz j) = _; ring
  simp_rw [weichselbergerPsi_eq_sub_quad FR Ωtilde hσ hQ_psd _ k m]
  refine (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdot).const_mul σsq⁻¹).const_sub
    _).congr_deriv ?_
  have hRh : Rᴴ = R := (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd H).isHermitian.eq
  have hsym : star δz ⬝ᵥ (R *ᵥ z) = star (star z ⬝ᵥ (R *ᵥ δz)) := by
    calc star δz ⬝ᵥ (R *ᵥ z) = (star δz ᵥ* R) ⬝ᵥ z := by rw [← Matrix.dotProduct_mulVec]
      _ = star (R *ᵥ δz) ⬝ᵥ z := by rw [Matrix.star_mulVec, hRh]
      _ = star (star z ⬝ᵥ (R *ᵥ δz)) := by simp [dotProduct, mul_comm]
  have hterm1 : (star δz ⬝ᵥ (R *ᵥ z) + star z ⬝ᵥ (R *ᵥ δz)).re =
      2 * (weichselbergerDirEta b * (((Ωtilde k i' m' : ℝ) : ℂ) * (star z ⬝ᵥ (R *ᵥ (FR k).col i')) *
        Q k m' m)).re := by
    rw [hsym, Complex.add_re, Complex.star_def, Complex.conj_re,
      show star z ⬝ᵥ (R *ᵥ δz) = weichselbergerDirEta b * (((Ωtilde k i' m' : ℝ) : ℂ) *
        (star z ⬝ᵥ (R *ᵥ (FR k).col i')) * Q k m' m) from by
        simp only [δz, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring]; ring
  have hwood : Q k m' m - ((σsq⁻¹ : ℝ) : ℂ) *
      (star ((FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k).col m') ⬝ᵥ (R *ᵥ z)) =
      (Sk * Dk * Sk) m' m := by
    have hW1 := congrArg (fun M : Matrix (Fin (n k)) (Fin (n k)) ℂ ↦ M m' m)
      (weichselbergerDualRes_eq_sub_res FR Ωtilde hσ hQ_psd H k)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hW1
    rw [← hW1, ← conjTranspose_mul_mul_apply (FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k)]
    simp only [R, Matrix.conjTranspose_mul, (hQ_psd k).isHermitian.eq, Matrix.mul_assoc]
  rw [Complex.reCLM_apply, Complex.add_re, hterm1, Matrix.neg_mulVec, dotProduct_neg,
    Complex.neg_re, re_dotProduct_res_gramDirDeriv_res FR Ωtilde hσ hQ_psd H k i' m' b z]
  have hsub_re : ∀ u v : ℂ, -(σsq⁻¹ * (2 * u.re + -(2 * v.re))) =
      2 * (-(((σsq⁻¹ : ℝ) : ℂ) * (u - v))).re := fun u v ↦ by
    rw [Complex.neg_re, Complex.re_ofReal_mul, Complex.sub_re]; ring
  rw [hsub_re]; congr 2; rw [← hwood]; push_cast; ring

end WeichselbergerHelpers

/-! ### 3. Gaussian Poincaré variance bounds (`O(1/N)`) -/

/-- **$O(1/N)$ Gaussian Poincaré variance bound for `weichselbergerGamma`.** Under independent
standard complex Gaussian channels, `Var(γ_{k,i}) ≤ 2 K σ⁻⁶ c_Ω c_F⁶ c_Q / N`. -/
theorem variance_weichselbergerGamma_le
    {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (hN_pos : 1 ≤ N)
    {cF : ℝ} (hcF : 0 ≤ cF)
    (hFR_le : ∀ k, (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (FR k)ᴴ * FR k).PosSemidef)
    {cΩ : ℝ} (hcΩ : 0 ≤ cΩ)
    (hΩ_le : ∀ k i m, (N : ℝ) * (Ωtilde k i m) ^ 2 ≤ cΩ)
    {cQ : ℝ} (hcQ : 0 ≤ cQ)
    (hQ_psd : ∀ k, (Q k).PosSemidef)
    (hQ_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef)
    (k : Fin K) (i : Fin N) :
    ProbabilityTheory.variance
      (fun H ↦ weichselbergerGamma FR Ωtilde σsq Q H k i)
      (weichselbergerMeasure K N n) ≤
      2 * (K : ℝ) * σsq⁻¹ ^ 3 * cΩ * cF ^ 6 * cQ / (N : ℝ) := by
  have hg_cd : ContDiff ℝ 1
      (fun x : ((k' : Fin K) × Fin N × Fin (n k')) × Bool → ℝ ↦
        weichselbergerGamma FR Ωtilde σsq Q (realToWeichselberger K N n x) k i) := by
    have hR : ContDiff ℝ 1 _ :=
      (contDiff_weichselbergerRes_real FR Ωtilde hσ hQ_psd).of_le le_top
    simp_rw [weichselbergerGamma_def]
    refine contDiff_const.mul (Complex.reCLM.contDiff.comp ?_)
    simp only [dotProduct, Matrix.mulVec]
    exact ContDiff.sum fun l _ ↦ contDiff_const.mul (ContDiff.sum fun j _ ↦
      (contDiff_matrix_entry hR l j).mul contDiff_const)
  refine variance_le_of_sum_fderiv_sq_le
    (continuous_weichselbergerGamma FR Ωtilde hσ.le hQ_psd k i) hg_cd
    ⟨σsq⁻¹ * cF ^ 2, fun x ↦ by
      rw [abs_of_nonneg (weichselbergerGamma_nonneg FR Ωtilde hσ.le hQ_psd _ k i)]
      exact weichselbergerGamma_le FR Ωtilde hσ.le hQ_psd _ k i (hFR_le k)⟩ fun x ↦ ?_
  set H := realToWeichselberger K N n x; set R := weichselbergerRes FR Ωtilde σsq Q H
  set u : Fin L → ℂ := (FR k).col i; have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
  have hu_R_le : (star u ⬝ᵥ (R *ᵥ u)).re ≤ cF ^ 2 := by
    have h1 := weichselbergerGamma_le FR Ωtilde hσ.le hQ_psd H k i (hFR_le k)
    rw [weichselbergerGamma_def] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hσ.le
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul, one_mul] at hmul
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  refine (Finset.sum_le_sum (g := fun _ : Fin K ↦ 2 * σsq⁻¹ ^ 3 * cΩ * cF ^ 6 * cQ / (N : ℝ))
    fun k' _ ↦ ?_).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  rw [Fintype.sum_prod_type]
  have hsi : ∑ i' : Fin N, ‖star u ⬝ᵥ (R *ᵥ (FR k').col i')‖ ^ 2 ≤ cF ^ 4 :=
    (sum_col_norm_sq_res_le (FR k') hcF (hFR_le k')
      (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd H).posSemidef
      (weichselbergerRes_le_one FR Ωtilde hσ.le hQ_psd H) u).trans
      ((mul_le_mul_of_nonneg_left hu_R_le (sq_nonneg cF)).trans_eq (by ring))
  have hsm : ∑ m' : Fin (n k'),
      ‖star ((FR k' * weichselbergerHadamard (Ωtilde k') (H k') * Q k').col m') ⬝ᵥ
        (R *ᵥ u)‖ ^ 2 ≤ cQ * σsq * cF ^ 2 :=
    (sum_m_norm_sq_res_le FR Ωtilde hσ hQ_psd hcQ hQ_le H k' u).trans
      (mul_le_mul_of_nonneg_left hu_R_le (by positivity))
  refine (sum_dirEta_weighted_le (a := σsq⁻¹ ^ 2) (by positivity)
    (fun i' m' ↦ (le_div_iff₀' hN_real).2 (hΩ_le k' i' m')) hsi hsm (sgn := -1) (by norm_num)
    fun i' m' b ↦ by
      refine fderiv_single_eq_of_hasDerivAt (hg_cd.differentiable one_ne_zero x) ?_
      simp_rw [weichselbergerGamma_def]
      refine ((hasDerivAt_re_quad_res_const FR Ωtilde hσ hQ_psd x k' i' m' b u).const_mul
        σsq⁻¹).congr_deriv ?_
      rw [mul_neg, mul_left_comm, ← mul_neg, ← Complex.re_ofReal_mul, ← Complex.neg_re]
      congr 2; push_cast; ring).trans_eq ?_
  field_simp [hσ.ne', hN_real.ne']

/-- **$O(1/N)$ Gaussian Poincaré variance bound for `weichselbergerPsi`.** Under independent
standard complex Gaussian channels, `Var(ψ_{k,m}) ≤ 2 K σ⁻² c_Ω c_F² c_Q³ / N`. -/
theorem variance_weichselbergerPsi_le
    {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) (hN_pos : 1 ≤ N)
    {cF : ℝ} (hcF : 0 ≤ cF)
    (hFR_le : ∀ k, (((cF ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (FR k)ᴴ * FR k).PosSemidef)
    {cΩ : ℝ} (hcΩ : 0 ≤ cΩ)
    (hΩ_le : ∀ k i m, (N : ℝ) * (Ωtilde k i m) ^ 2 ≤ cΩ)
    {cQ : ℝ} (hcQ : 0 ≤ cQ)
    (hQ_psd : ∀ k, (Q k).PosSemidef)
    (hQ_le : ∀ k, ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k).PosSemidef)
    (k : Fin K) (m : Fin (n k)) :
    ProbabilityTheory.variance
      (fun H ↦ weichselbergerPsi FR Ωtilde σsq Q H k m)
      (weichselbergerMeasure K N n) ≤
      2 * (K : ℝ) * σsq⁻¹ * cΩ * cF ^ 2 * cQ ^ 3 / (N : ℝ) := by
  have hp_cd : ContDiff ℝ 1
      (fun x : ((k' : Fin K) × Fin N × Fin (n k')) × Bool → ℝ ↦
        weichselbergerPsi FR Ωtilde σsq Q (realToWeichselberger K N n x) k m) := by
    have hR : ContDiff ℝ 1 _ :=
      (contDiff_weichselbergerRes_real FR Ωtilde hσ hQ_psd).of_le le_top
    have hw : ∀ l : Fin L, ContDiff ℝ 1 (fun x : ((k' : Fin K) × Fin N × Fin (n k')) × Bool → ℝ ↦
        (FR k * weichselbergerHadamard (Ωtilde k) (realToWeichselberger K N n x k) * Q k).col m l)
          :=
      fun l ↦ by
        simp only [Matrix.col_apply, Matrix.mul_apply]
        exact ContDiff.sum fun m' _ ↦ (ContDiff.sum fun j _ ↦ contDiff_const.mul
          ((contDiff_weichselbergerHadamard_entry Ωtilde k j m').of_le le_top)).mul contDiff_const
    simp_rw [weichselbergerPsi_eq_sub_quad FR Ωtilde hσ hQ_psd _ k m]
    refine contDiff_const.sub (contDiff_const.mul (Complex.reCLM.contDiff.comp ?_))
    simp only [dotProduct, Matrix.mulVec]
    exact ContDiff.sum fun l _ ↦ (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
      (hw l)).mul (ContDiff.sum fun j _ ↦ (contDiff_matrix_entry hR l j).mul (hw j))
  refine variance_le_of_sum_fderiv_sq_le
    (continuous_weichselbergerPsi FR Ωtilde hσ.le hQ_psd k m) hp_cd
    ⟨cQ, fun x ↦ by
      rw [abs_of_nonneg (weichselbergerPsi_nonneg FR Ωtilde hσ.le hQ_psd _ k m)]
      exact weichselbergerPsi_le FR Ωtilde hσ.le hQ_psd _ k m (hQ_le k)⟩ fun x ↦ ?_
  set H := realToWeichselberger K N n x; set R := weichselbergerRes FR Ωtilde σsq Q H
  set Sk := CFC.sqrt (Q k); set Dk := weichselbergerDualRes FR Ωtilde σsq Q H k
  set z : Fin L → ℂ := (FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k).col m
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
  have hSk : Skᴴ = Sk := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q k))).isHermitian.eq
  have hSksq : Sk * Sk = Q k := CFC.sqrt_mul_sqrt_self (Q k) (hQ_psd k).nonneg
  have hz_R_le : (star z ⬝ᵥ (R *ᵥ z)).re ≤ σsq * cQ := by
    have hQmm : (Q k m m).re ≤ cQ := by
      have hdiag := (Complex.nonneg_iff.mp ((hQ_le k).diag_nonneg (i := m))).1
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Complex.sub_re, Complex.ofReal_re] at hdiag; linarith
    exact (weichselbergerRes_quad_Qcol_le FR Ωtilde hσ hQ_psd H k m).trans
      (mul_le_mul_of_nonneg_left hQmm hσ.le)
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  refine (Finset.sum_le_sum (g := fun _ : Fin K ↦ 2 * σsq⁻¹ * cΩ * cF ^ 2 * cQ ^ 3 / (N : ℝ))
    fun k' _ ↦ ?_).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  rw [Fintype.sum_prod_type]
  have hsi : ∑ i' : Fin N, ‖star z ⬝ᵥ (R *ᵥ (FR k').col i')‖ ^ 2 ≤ cF ^ 2 * (σsq * cQ) :=
    (sum_col_norm_sq_res_le (FR k') hcF (hFR_le k')
      (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd H).posSemidef
      (weichselbergerRes_le_one FR Ωtilde hσ.le hQ_psd H) z).trans
      (mul_le_mul_of_nonneg_left hz_R_le (sq_nonneg cF))
  by_cases hkk' : k' = k
  · rcases hkk'.symm with rfl
    have hA_psd : (Sk * Dk * Sk).PosSemidef := by
      have hDk_psd := (weichselbergerDualRes_posDef FR Ωtilde hσ.le hQ_psd H k).posSemidef
      simpa only [hSk] using hDk_psd.mul_mul_conjTranspose_same Sk
    have hA_le_cQ : ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) -
      Sk * Dk * Sk).PosSemidef := by
      have h1D : (Q k - Sk * Dk * Sk).PosSemidef := by
        simpa only [hSk, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSksq] using
          (weichselbergerDualRes_le_one FR Ωtilde hσ.le hQ_psd H k).mul_mul_conjTranspose_same Sk
      rw [show (cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Sk * Dk * Sk =
          ((cQ : ℂ) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) - Q k) + (Q k - Sk * Dk * Sk) by abel]
      exact (hQ_le k).add h1D
    have hsm : ∑ m' : Fin (n k), ‖(Sk * Dk * Sk) m' m‖ ^ 2 ≤ cQ ^ 2 := by
      have hcol : ∑ m' : Fin (n k), ‖(Sk * Dk * Sk) m' m‖ ^ 2 =
          (star (Pi.single m (1 : ℂ)) ⬝ᵥ
            (((Sk * Dk * Sk) * (Sk * Dk * Sk)) *ᵥ Pi.single m (1 : ℂ))).re := by
        rw [show ∑ m' : Fin (n k), ‖(Sk * Dk * Sk) m' m‖ ^ 2 =
            (star ((Sk * Dk * Sk).col m) ⬝ᵥ (Sk * Dk * Sk).col m).re by
          rw [star_dotProduct_self_re_eq_sum_norm_sq]; rfl,
          col_eq_mulVec_single, star_mulVec_dotProduct_self, hA_psd.isHermitian.eq]
      rw [hcol]
      have hsq := re_dotProduct_le_of_posSemidef_sub
        (posSemidef_mul_self_le_smul hA_psd hA_le_cQ) (Pi.single m (1 : ℂ))
      have hlin := re_dotProduct_le_of_posSemidef_sub hA_le_cQ (Pi.single m (1 : ℂ))
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hsq hlin
      rw [show (star (Pi.single m (1 : ℂ) : Fin (n k) → ℂ) ⬝ᵥ
          ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) *ᵥ Pi.single m (1 : ℂ))).re = 1 by
        simp [dotProduct, Pi.single_apply], mul_one] at hlin
      nlinarith
    refine (sum_dirEta_weighted_le (a := σsq⁻¹) (by positivity)
      (fun i' m' ↦ (le_div_iff₀' hN_real).2 (hΩ_le k i' m')) hsi hsm (sgn := -1) (by norm_num)
      fun i' m' b ↦ fderiv_single_eq_of_hasDerivAt (hp_cd.differentiable one_ne_zero x)
        (hasDerivAt_weichselbergerPsi_same_k FR Ωtilde hσ hQ_psd x k i' m m' b)).trans_eq ?_
    field_simp [hσ.ne', hN_real.ne']
  · have hsm : ∑ m' : Fin (n k'),
        ‖star ((FR k' * weichselbergerHadamard (Ωtilde k') (H k') * Q k').col m') ⬝ᵥ
          (R *ᵥ z)‖ ^ 2 ≤ cQ * σsq * (σsq * cQ) :=
      (sum_m_norm_sq_res_le FR Ωtilde hσ hQ_psd hcQ hQ_le H k' z).trans
        (mul_le_mul_of_nonneg_left hz_R_le (by positivity))
    refine (sum_dirEta_weighted_le (a := σsq⁻¹ ^ 2) (by positivity)
      (fun i' m' ↦ (le_div_iff₀' hN_real).2 (hΩ_le k' i' m')) hsi hsm (sgn := 1) (by norm_num)
      fun i' m' b ↦ by
        refine fderiv_single_eq_of_hasDerivAt (hp_cd.differentiable one_ne_zero x) ?_
        simp_rw [weichselbergerPsi_eq_sub_quad FR Ωtilde hσ hQ_psd _ k m,
          weichselbergerSample_dir_ne x (Ne.symm hkk') i' m' b]
        refine (((hasDerivAt_re_quad_res_const FR Ωtilde hσ hQ_psd x k' i' m' b
          z).const_mul σsq⁻¹).const_sub _).congr_deriv ?_
        rw [mul_neg, neg_neg, mul_left_comm, ← Complex.re_ofReal_mul]; congr 2; push_cast; ring
      ).trans_eq ?_
    field_simp [hσ.ne', hN_real.ne']

/-! ### 4. Concrete `Fin 2` non-vacuity witness -/

/-- **Concrete `Fin 2` witness** for the Gaussian Poincaré variance bounds on a nontrivial
$2 \times 2$ Weichselberger channel with non-diagonal Hermitian PSD transmit covariance `Q` and
non-uniform variance profile `Ωtilde`. -/
private theorem exists_weichselbergerConcentration_witness :
    ∃ (FR : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (Ωtilde : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ)
      (Q : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ),
      Nontrivial (Fin 2) ∧
      (∀ (k : Fin 1) (i : Fin 2),
        ProbabilityTheory.variance
          (fun H ↦ weichselbergerGamma FR Ωtilde 1 Q H k i)
          (weichselbergerMeasure 1 2 (fun _ ↦ 2)) ≤
          2 * (1 : ℝ) * (1 : ℝ)⁻¹ ^ 3 * 8 * 1 ^ 6 * 3 / (2 : ℝ)) ∧
      (∀ (k : Fin 1) (m : Fin 2),
        ProbabilityTheory.variance
          (fun H ↦ weichselbergerPsi FR Ωtilde 1 Q H k m)
          (weichselbergerMeasure 1 2 (fun _ ↦ 2)) ≤
          2 * (1 : ℝ) * (1 : ℝ)⁻¹ * 8 * 1 ^ 2 * 3 ^ 3 / (2 : ℝ)) := by
  let FR : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let Ωtilde : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 2], ![2, 1]]
  let Q0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
  let Q : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Q0
  have hFR : ∀ k : Fin 1, (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (FR k)ᴴ * FR k).PosSemidef := fun _ ↦ by
    simpa [FR] using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef)
  have hΩ : ∀ (k : Fin 1) (i m : Fin 2), (2 : ℝ) * (Ωtilde k i m) ^ 2 ≤ 8 := fun k i m ↦ by
    fin_cases k; fin_cases i <;> fin_cases m <;> norm_num [Ωtilde]
  have hQ_psd : ∀ k : Fin 1, (Q k).PosSemidef := fun k ↦ by
    have hfac : Q0 = (Matrix.of ![![1, 0], ![1, -Complex.I]])ᴴ *
        Matrix.of ![![1, 0], ![1, -Complex.I]] := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Q0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; norm_num
    rw [show Q k = Q0 from rfl, hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hQ_le : ∀ k : Fin 1, (((3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Q k).PosSemidef :=
    fun k ↦ by
      have hfac : (((3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Q0) =
          (Matrix.of ![![0, 1], ![1, Complex.I]])ᴴ * Matrix.of ![![0, 1], ![1, Complex.I]] := by
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [Q0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> norm_num
      rw [show Q k = Q0 from rfl, hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  refine ⟨FR, Ωtilde, Q, inferInstance,
    fun k i ↦ by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using
        variance_weichselbergerGamma_le FR Ωtilde Q zero_lt_one (by decide) zero_le_one hFR
          (by norm_num) hΩ (by norm_num) hQ_psd hQ_le k i,
    fun k m ↦ by
      simpa only [Nat.cast_one, Nat.cast_ofNat] using
        variance_weichselbergerPsi_le FR Ωtilde Q zero_lt_one (by decide) zero_le_one hFR
          (by norm_num) hΩ (by norm_num) hQ_psd hQ_le k m⟩

end PaperLib.InformationTheory
