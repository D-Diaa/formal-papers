module

public import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerResolvent
public import PaperLib.InformationTheory.MimoCapacity.CdsFixedPoint

import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerConcentration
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
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Exact Complex Gaussian Stein Identities for Weichselberger MIMO Resolvents

This module proves the exact complex Gaussian integration-by-parts (Stein) identity for the
receive-side resolvent `1 - weichselbergerRes` under `weichselbergerMeasure`.
All results are proved under standard Lean axioms.

## Main results

* `PaperLib.InformationTheory.integral_one_sub_weichselbergerRes_eq`
  (`\label{thm:mimo-weichselberger-stein-res}`).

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

/-! ### 1. Private matrix integration and quadratic-form helpers -/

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
    (simp only [weichselbergerDirEta_false, weichselbergerDirEta_true, Bool.false_eq_true,
      ↓reduceIte, Complex.star_def, map_mul, Complex.conj_I, Complex.ofReal_inv, map_inv₀,
      Complex.conj_ofReal]
     field_simp [hne]; rw [hsq]; ring_nf; simp only [Complex.I_sq]; ring)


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


private lemma isUnit_one_add_dualGram {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    {σsq : ℝ} {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ}
    (hσ : 0 ≤ σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) :
    IsUnit ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) +
      ((σsq⁻¹ : ℝ) : ℂ) • (CFC.sqrt (Q k) * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ *
        (FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹ * FR k *
        weichselbergerHadamard (Ωtilde k) (H k) * CFC.sqrt (Q k))) := by
  have hD := weichselbergerDualRes_posDef FR Ωtilde hσ hQ H k; rw [weichselbergerDualRes_def] at hD
  have hdet := hD.det_pos.ne'; rw [Matrix.det_nonsing_inv] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h0 ↦ by
    rw [h0, Ring.inverse_zero] at hdet; exact hdet rfl)


/-! ### 2. Exact Complex Gaussian Integration-by-Parts (Stein) identities -/

private lemma integrable_coord_mul_h {α : Type*} [Fintype α] {f : (α → ℝ) → ℂ}
    (hf : Continuous f) {A : ℝ} (hA : ∀ x, ‖f x‖ ≤ A) (p : α) :
    Integrable (fun x : α → ℝ ↦ (x p : ℂ) * f x)
      (Measure.pi fun _ : α ↦ ProbabilityTheory.gaussianReal 0 1) :=
  (((measurePreserving_eval (fun _ : α ↦ ProbabilityTheory.gaussianReal 0 1)
    p).integrable_comp_of_integrable
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).mul_const
    (max A 0)).mono' ((Complex.continuous_ofReal.comp (continuous_apply p)).mul
    hf).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hA x).trans (le_max_left A 0)) (abs_nonneg _))

private lemma integral_coord_mul_eq_of_hasDerivAt {α : Type*} [Fintype α] [DecidableEq α]
    {f d : (α → ℝ) → ℂ} (hf : Continuous f) (hd : Continuous d) (p : α)
    (hbf : ∃ A : ℝ, ∀ x, ‖f x‖ ≤ A) (hbd : ∃ B : ℝ, ∀ x, ‖d x‖ ≤ B)
    (hderiv : ∀ x, HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single p 1)) (d x) 0) :
    ∫ x, (x p : ℂ) * f x ∂(Measure.pi fun _ : α ↦ ProbabilityTheory.gaussianReal 0 1) =
      ∫ x, d x ∂(Measure.pi fun _ : α ↦ ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨A, hA⟩ := hbf; obtain ⟨B, hB⟩ := hbd
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  rw [← TauCeti.integral_integral_update_pi (fun _ : α ↦ γ) p (integrable_coord_mul_h hf hA p),
    ← TauCeti.integral_integral_update_pi (fun _ : α ↦ γ) p
      (Integrable.of_bound hd.aestronglyMeasurable B (ae_of_all _ hB))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  let g : ℝ → ℂ := fun y ↦ f (Function.update x p y)
  have hg_hd : ∀ y : ℝ, HasDerivAt g (d (Function.update x p y)) y := fun y ↦ by
    have hcomp := (show HasDerivAt (fun u : ℝ ↦ f (Function.update x p y + u • Pi.single p 1))
      (d (Function.update x p y)) (-y + y) from by
        rw [neg_add_cancel]; exact hderiv _).comp_const_add (-y) y
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [g]; congr 1; ext q
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp]
  have hcont_upd : Continuous (fun y : ℝ ↦ Function.update x p y) :=
    continuous_pi fun q ↦ by
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self]; exact continuous_id
      · simpa only [Function.update_of_ne hqp] using continuous_const
  have hxg : Integrable (fun y : ℝ ↦ (y - 0) • g y) γ :=
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).mul_const (max A 0)).mono'
      (((continuous_id.sub continuous_const).smul (hf.comp hcont_upd)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [sub_zero, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hA _).trans (le_max_left A 0)) (abs_nonneg y))
  have hdg : Integrable (deriv g) γ :=
    Integrable.of_bound ((show deriv g = fun y ↦ d (Function.update x p y) from
        funext fun y ↦ (hg_hd y).deriv) ▸ (hd.comp hcont_upd).aestronglyMeasurable)
      B (ae_of_all _ fun y ↦ by rw [(hg_hd y).deriv]; exact hB _)
  have hst := TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
    0 1 g (fun y ↦ (hg_hd y).differentiableAt) hxg hdg
  simp only [sub_zero, NNReal.coe_one, one_smul, Complex.real_smul, g, fun y ↦ (hg_hd y).deriv]
    at hst
  simpa only [Function.update_self] using hst

private lemma integral_complexCoord_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (conj : Bool)
    {f a b : (ι × Bool → ℝ) → ℂ} (hf : Continuous f) (ha : Continuous a) (hb : Continuous b)
    (i : ι) (hbf : ∃ A : ℝ, ∀ x, ‖f x‖ ≤ A) (hba : ∃ B : ℝ, ∀ x, ‖a x‖ ≤ B)
    (hbb : ∃ B : ℝ, ∀ x, ‖b x‖ ≤ B)
    (hderiv : ∀ x (c : Bool), HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single (i, c) 1))
      (weichselbergerDirEta c * a x + star (weichselbergerDirEta c) * b x) 0) :
    ∫ x, (if conj then star (realPairToComplex x i) else realPairToComplex x i) * f x
        ∂complexGaussianRealPi ι =
      ∫ x, (if conj then a x else b x) ∂complexGaussianRealPi ι := by
  obtain ⟨A, hA⟩ := hbf; obtain ⟨Ba, hBa⟩ := hba; obtain ⟨Bb, hBb⟩ := hbb
  rw [complexGaussianRealPi_def]; set s : ℂ := if conj then -Complex.I else Complex.I
  let d : Bool → (ι × Bool → ℝ) → ℂ :=
    fun c x ↦ weichselbergerDirEta c * a x + star (weichselbergerDirEta c) * b x
  have hd_cont : ∀ c, Continuous (d c) := fun c ↦
    (continuous_const.mul ha).add (continuous_const.mul hb)
  have hd_bd : ∀ c x, ‖d c x‖ ≤ max Ba 0 + max Bb 0 := fun c x ↦
    (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left ((hBa x).trans (le_max_left _ 0))
        (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_right (norm_weichselbergerDirEta_le_one c)
          (le_max_right _ _)).trans_eq (one_mul _)))
      (by rw [norm_mul, norm_star]; exact (mul_le_mul_of_nonneg_left ((hBb x).trans
        (le_max_left _ 0))
          (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_right (norm_weichselbergerDirEta_le_one c)
          (le_max_right _ _)).trans_eq (one_mul _))))
  have hexp : ∀ x, (if conj then star (realPairToComplex x i) else realPairToComplex x i) * f x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((x (i, false) : ℂ) * f x + s * ((x (i, true) : ℂ) * f x)) := fun x ↦ by
    cases conj <;> simp only [s, Bool.false_eq_true, ↓reduceIte, realPairToComplex_apply,
      Complex.star_def, map_add, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_I,
      div_eq_inv_mul, Complex.ofReal_inv] <;> ring
  simp_rw [hexp]
  rw [integral_const_mul, integral_add (integrable_coord_mul_h hf hA (i, false))
      ((integrable_coord_mul_h hf hA (i, true)).const_mul s), integral_const_mul,
    integral_coord_mul_eq_of_hasDerivAt hf (hd_cont false) (i, false) ⟨A, hA⟩
      ⟨_, hd_bd false⟩ (fun x ↦ hderiv x false),
    integral_coord_mul_eq_of_hasDerivAt hf (hd_cont true) (i, true) ⟨A, hA⟩
      ⟨_, hd_bd true⟩ (fun x ↦ hderiv x true),
    ← integral_const_mul,
    ← integral_add
      (Integrable.of_bound (hd_cont false).aestronglyMeasurable _ (ae_of_all _ (hd_bd false)))
      ((Integrable.of_bound (hd_cont true).aestronglyMeasurable _
        (ae_of_all _ (hd_bd true))).const_mul s),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ stein_dirEta conj (a x) (b x))

private lemma integrable_norm_realPairToComplex {ι : Type*} [Fintype ι] (idx : ι) :
    Integrable (fun x : ι × Bool → ℝ ↦ ‖realPairToComplex x idx‖) (complexGaussianRealPi ι) := by
  rw [complexGaussianRealPi_def]
  have ha : ∀ c : Bool, Integrable (fun x : ι × Bool → ℝ ↦ |x (idx, c)|)
      (Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1) := fun c ↦
    (measurePreserving_eval (fun _ : ι × Bool ↦ ProbabilityTheory.gaussianReal 0 1)
      (idx, c)).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  refine ((ha false).add (ha true)).mono'
    (((continuous_apply idx).comp continuous_realPairToComplex).norm.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), realPairToComplex_apply, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact (div_le_self (norm_nonneg _)
    (by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num)).trans
    ((norm_add_le _ _).trans (by simp [Complex.norm_I]))

section SteinHelpers

variable {K L N : ℕ} {n : Fin K → ℕ}
  (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
  (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
  {σsq : ℝ} {Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ}

private lemma norm_QGHFR_res_entry_le (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (m : Fin (n k)) (b : Fin L) :
    ‖(Q k * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ *
      weichselbergerRes FR Ωtilde σsq Q H) m b‖ ≤ Real.sqrt (σsq * (Q k m m).re) := by
  have hadj : (FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k)ᴴ =
      Q k * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ := by
    simp only [Matrix.conjTranspose_mul, (hQ k).isHermitian.eq, Matrix.mul_assoc]
  have hdot : (Q k * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ *
      weichselbergerRes FR Ωtilde σsq Q H) m b =
      star ((FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k).col m) ⬝ᵥ
        (weichselbergerRes FR Ωtilde σsq Q H *ᵥ Pi.single b (1 : ℂ)) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [show star ((FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k).col m l) =
        (Q k * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ) m l from by rw [← hadj]; rfl]
  rw [hdot]
  simpa only [Real.sqrt_one, mul_one] using norm_quad_res_le_sqrt_prod
    (weichselbergerRes_posDef FR Ωtilde hσ.le hQ H).posSemidef
    (mul_nonneg hσ.le (Complex.nonneg_iff.mp ((hQ k).diag_nonneg (i := m))).1)
    (weichselbergerRes_quad_Qcol_le FR Ωtilde hσ hQ H k m)
    (re_dotProduct_res_single_le_one (weichselbergerRes_le_one FR Ωtilde hσ.le hQ H) b)

private lemma weichselbergerRes_stein_entry (hσ : 0 < σsq) (hQ_psd : ∀ k, (Q k).PosSemidef)
    (k : Fin K) (i : Fin N) (m : Fin (n k)) (b : Fin L) :
    let ι := (k' : Fin K) × Fin N × Fin (n k')
    let Φ := realToWeichselberger K N n
    ∫ x, realPairToComplex x ⟨k, i, m⟩ *
        ((Q k * (weichselbergerHadamard (Ωtilde k) (Φ x k))ᴴ * (FR k)ᴴ *
          weichselbergerRes FR Ωtilde σsq Q (Φ x)) m b) ∂complexGaussianRealPi ι =
      ∫ x, (Ωtilde k i m : ℂ) * (weichselbergerPsi FR Ωtilde σsq Q (Φ x) k m : ℂ) *
        (((FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q (Φ x)) i b)
          ∂complexGaussianRealPi ι := by
  intro ι Φ
  have hR_c : Continuous (fun x ↦ weichselbergerRes FR Ωtilde σsq Q (Φ x)) :=
    (continuous_weichselbergerRes FR Ωtilde hσ.le hQ_psd).comp
      (continuous_realToWeichselberger K N n)
  have hG_c : Continuous (fun x ↦ weichselbergerHadamard (Ωtilde k) (Φ x k)) :=
    continuous_matrix fun j m' ↦ (contDiff_weichselbergerHadamard_entry Ωtilde k j m').continuous
  let f : (ι × Bool → ℝ) → ℂ := fun x ↦
    (Q k * (weichselbergerHadamard (Ωtilde k) (Φ x k))ᴴ * (FR k)ᴴ *
      weichselbergerRes FR Ωtilde σsq Q (Φ x)) m b
  let da : (ι × Bool → ℝ) → ℂ := fun x ↦
    let R := weichselbergerRes FR Ωtilde σsq Q (Φ x)
    let w := (FR k * weichselbergerHadamard (Ωtilde k) (Φ x k) * Q k).col m;
    -(((σsq⁻¹ * Ωtilde k i m : ℝ) : ℂ) *
      (star w ⬝ᵥ (R *ᵥ (FR k).col i)) * (star w ⬝ᵥ (R *ᵥ Pi.single b (1 : ℂ))))
  let db : (ι × Bool → ℝ) → ℂ := fun x ↦
    (Ωtilde k i m : ℂ) * (weichselbergerPsi FR Ωtilde σsq Q (Φ x) k m : ℂ) *
      (((FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q (Φ x)) i b)
  have hf_c : Continuous f :=
    (continuous_apply b).comp ((continuous_apply m).comp
      (((continuous_const.matrix_mul hG_c.matrix_conjTranspose).matrix_mul
        continuous_const).matrix_mul
        hR_c))
  have ha_c : Continuous da := by
    have hw_c : ∀ l : Fin L, Continuous (fun x ↦
        (FR k * weichselbergerHadamard (Ωtilde k) (Φ x k) * Q k).col m l) := fun l ↦
      (continuous_apply m).comp ((continuous_apply l).comp
        ((continuous_const.matrix_mul hG_c).matrix_mul continuous_const))
    refine (((continuous_const.mul ?_).mul ?_).neg)
    · simp only [dotProduct, Matrix.mulVec]
      exact continuous_finset_sum_h Finset.univ fun l _ ↦ (continuous_star.comp (hw_c l)).mul
        (continuous_finset_sum_h Finset.univ fun j _ ↦
          ((continuous_apply j).comp ((continuous_apply l).comp hR_c)).mul continuous_const)
    · simp only [dotProduct, Matrix.mulVec]
      exact continuous_finset_sum_h Finset.univ fun l _ ↦ (continuous_star.comp (hw_c l)).mul
        (continuous_finset_sum_h Finset.univ fun j _ ↦
          ((continuous_apply j).comp ((continuous_apply l).comp hR_c)).mul continuous_const)
  have hb_c : Continuous db :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_weichselbergerPsi FR Ωtilde hσ.le hQ_psd k m).comp
        (continuous_realToWeichselberger K N n)))).mul
      ((continuous_apply b).comp ((continuous_apply i).comp (continuous_const.matrix_mul hR_c)))
  set na := Real.sqrt ((star ((FR k).col i) ⬝ᵥ (FR k).col i).re)
  set nq := Real.sqrt (σsq * (Q k m m).re)
  have hq_nn : 0 ≤ σsq * (Q k m m).re :=
    mul_nonneg hσ.le (Complex.nonneg_iff.mp ((hQ_psd k).diag_nonneg (i := m))).1
  have ha_bd : ∀ x, ‖da x‖ ≤ |σsq⁻¹ * Ωtilde k i m| * (nq * na * nq) := fun x ↦ by
    set H := Φ x; set R := weichselbergerRes FR Ωtilde σsq Q H
    have hR_psd := (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd H).posSemidef
    have hR_le1 := weichselbergerRes_le_one FR Ωtilde hσ.le hQ_psd H
    have h1 := norm_quad_res_le_sqrt_prod hR_psd hq_nn
      (weichselbergerRes_quad_Qcol_le FR Ωtilde hσ hQ_psd H k m)
      (re_dotProduct_res_le_self hR_le1 ((FR k).col i))
    have h2 : ‖star ((FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k).col m) ⬝ᵥ
        (R *ᵥ Pi.single b (1 : ℂ))‖ ≤ nq := by
      simpa only [Real.sqrt_one, mul_one] using norm_quad_res_le_sqrt_prod hR_psd hq_nn
        (weichselbergerRes_quad_Qcol_le FR Ωtilde hσ hQ_psd H k m)
          (re_dotProduct_res_single_le_one hR_le1 b)
    simp only [da, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← abs_mul]
    rw [mul_assoc (|σsq⁻¹ * Ωtilde k i m|)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      (abs_nonneg _)
  have hb_bd : ∀ x, ‖db x‖ ≤ |Ωtilde k i m| * max (Q k m m).re 0 * na := fun x ↦ by
    set H := Φ x; set R := weichselbergerRes FR Ωtilde σsq Q H
    have h3 : ‖((FR k)ᴴ * R) i b‖ ≤ na := by
      have hdot : ((FR k)ᴴ * R) i b = star ((FR k).col i) ⬝ᵥ (R *ᵥ Pi.single b (1 : ℂ)) := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Pi.single_apply]
      rw [hdot]; simpa only [Real.sqrt_one, mul_one] using norm_quad_res_le_sqrt_prod
        (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd H).posSemidef
        (star_dotProduct_self_re_nonneg _)
        (re_dotProduct_res_le_self (weichselbergerRes_le_one FR Ωtilde hσ.le hQ_psd H) _)
        (re_dotProduct_res_single_le_one (weichselbergerRes_le_one FR Ωtilde hσ.le hQ_psd H) b)
    have h4 : |weichselbergerPsi FR Ωtilde σsq Q H k m| ≤ max (Q k m m).re 0 := by
      rw [abs_of_nonneg (weichselbergerPsi_nonneg FR Ωtilde hσ.le hQ_psd H k m)]
      exact (weichselbergerPsi_le_diag_re FR Ωtilde hσ hQ_psd H k m).trans (le_max_left _ 0)
    simp only [db, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)) h3 (norm_nonneg _)
      (by positivity)
  have hderiv : ∀ x (c : Bool), HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single (⟨k, i, m⟩, c) 1))
      (weichselbergerDirEta c * da x + star (weichselbergerDirEta c) * db x) 0 := fun x c ↦ by
    set H := Φ x; set R := weichselbergerRes FR Ωtilde σsq Q H
    set w := (FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k).col m
    let Φt : ℝ → WeichselbergerSample K N n := fun t ↦ Φ (x + t • Pi.single (⟨k, i, m⟩, c) 1)
    have hR_dir := hasDerivAt_weichselbergerRes_dir FR Ωtilde hσ hQ_psd x k i m c
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
    have hY_dir : ∀ l : Fin L, HasDerivAt
        (fun t : ℝ ↦ (Q k * (weichselbergerHadamard (Ωtilde k) (Φt t k))ᴴ * (FR k)ᴴ) m l)
        ((Ωtilde k i m : ℂ) * star (weichselbergerDirEta c) * Q k m m * (FR k)ᴴ i l) 0 := fun l ↦ by
      have hlin : ∀ t : ℝ, (Q k * (weichselbergerHadamard (Ωtilde k) (Φt t k))ᴴ * (FR k)ᴴ) m l =
          (Q k * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ) m l +
            (t : ℂ) * ((Ωtilde k i m : ℂ) * star (weichselbergerDirEta c) * Q k m m * (FR k)ᴴ i l)
              := fun t ↦ by
        rw [weichselbergerHadamard_dir_eq Ωtilde x k i m c t]
        have hGadj : (weichselbergerHadamard (Ωtilde k) (H k) +
            ((t : ℂ) * ((Ωtilde k i m : ℂ) * weichselbergerDirEta c)) •
              Matrix.single i m (1 : ℂ))ᴴ =
            (weichselbergerHadamard (Ωtilde k) (H k))ᴴ +
              ((t : ℂ) * ((Ωtilde k i m : ℂ) * star (weichselbergerDirEta c))) •
                Matrix.single m i (1 : ℂ) := by
          simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, single_conjTranspose,
            star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [hGadj]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_single_mul_apply]; ring
      simp_rw [hlin]; simpa only [one_mul] using (h1.mul_const _).const_add _
    have hf_hd : HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single (⟨k, i, m⟩, c) 1))
        (∑ l : Fin L,
          ((Ωtilde k i m : ℂ) * star (weichselbergerDirEta c) * Q k m m * (FR k)ᴴ i l * R l b +
          (Q k * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ) m l *
            (-(R * weichselbergerGramDirDeriv FR Ωtilde σsq Q H k i m c * R)) l b)) 0 := by
      simp only [f, Matrix.mul_apply]
      refine (HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
        (hY_dir l).fun_mul (hasDerivAt_matrix_entry hR_dir l b)).congr_deriv ?_
      refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [Φt, zero_smul, add_zero]; rfl
    refine hf_hd.congr_deriv ?_; rw [Finset.sum_add_distrib]
    have hsum1 : ∑ l : Fin L,
      (Ωtilde k i m : ℂ) * star (weichselbergerDirEta c) * Q k m m * (FR k)ᴴ i l *
        R l b = star (weichselbergerDirEta c) * ((Ωtilde k i m : ℂ) * Q k m m * (((FR k)ᴴ * R) i b))
          := by
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hadj : (FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k)ᴴ =
        Q k * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ := by
      simp only [Matrix.conjTranspose_mul, (hQ_psd k).isHermitian.eq, Matrix.mul_assoc]
    have hsum2 : ∑ l : Fin L, (Q k * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ) m l *
          (-(R * weichselbergerGramDirDeriv FR Ωtilde σsq Q H k i m c * R)) l b =
        -(star w ⬝ᵥ ((R * weichselbergerGramDirDeriv FR Ωtilde σsq Q H k i m c * R) *ᵥ
          Pi.single b (1 : ℂ))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.neg_apply,
        mul_neg, Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun l _ ↦ by
        rw [show star (w l) = (Q k * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ *
          (FR k)ᴴ) m l from by rw [← hadj]; rfl]
    have hRδR : star w ⬝ᵥ ((R * weichselbergerGramDirDeriv FR Ωtilde σsq Q H k i m c * R) *ᵥ
        Pi.single b (1 : ℂ)) =
        ((σsq⁻¹ * Ωtilde k i m : ℝ) : ℂ) *
          (weichselbergerDirEta c * ((star w ⬝ᵥ (R *ᵥ (FR k).col i)) *
            (star w ⬝ᵥ (R *ᵥ Pi.single b (1 : ℂ)))) +
          star (weichselbergerDirEta c) * ((star w ⬝ᵥ (R *ᵥ w)) * (((FR k)ᴴ * R) i b))) := by
      rw [mul_weichselbergerGramDirDeriv_mul, Matrix.smul_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_add, dotProduct_smul,
        dotProduct_smul, dotProduct_res_vecMulVec_res, dotProduct_res_vecMulVec_res,
        show star ((FR k).col i) ⬝ᵥ (R *ᵥ Pi.single b (1 : ℂ)) = ((FR k)ᴴ * R) i b by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
            Pi.single_apply]]
      simp only [smul_eq_mul]; rfl
    dsimp only [da, db]; rw [hsum1, hsum2, hRδR, weichselbergerPsi_coe_eq_sub_quad FR Ωtilde hσ
      hQ_psd H k m]
    push_cast; ring
  simpa only [Bool.false_eq_true,
    ↓reduceIte] using integral_complexCoord_mul_eq false hf_c ha_c hb_c
    ⟨k, i, m⟩ ⟨_, fun x ↦ norm_QGHFR_res_entry_le FR Ωtilde hσ hQ_psd (Φ x) k m b⟩
    ⟨_, ha_bd⟩ ⟨_, hb_bd⟩ hderiv

end SteinHelpers

/-- **Exact complex Gaussian Stein identity for the receive-side resolvent `1 - R(H)`.**
Under `weichselbergerMeasure K N n`, `𝔼[1 - R(H)] = 𝔼[cdsRMat FR Ω σsq (ψ(H)) * R(H)]`,
where `Ω k i m = (Ωtilde k i m)^2`. -/
theorem integral_one_sub_weichselbergerRes_eq
    {K L N : ℕ} {n : Fin K → ℕ}
    (FR : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (Ωtilde : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq)
    (hQ_psd : ∀ k, (Q k).PosSemidef) :
    let Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ :=
      fun k ↦ Matrix.of fun i m ↦ (Ωtilde k i m) ^ 2
    ∫ H, ((1 : Matrix (Fin L) (Fin L) ℂ) - weichselbergerRes FR Ωtilde σsq Q H)
        ∂weichselbergerMeasure K N n =
      ∫ H, cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Q H) *
        weichselbergerRes FR Ωtilde σsq Q H
        ∂weichselbergerMeasure K N n := by
  intro Ω; let ι := (k' : Fin K) × Fin N × Fin (n k'); let Φ := realToWeichselberger K N n
  have hR_bd : ∀ H a b, ‖weichselbergerRes FR Ωtilde σsq Q H a b‖ ≤ 1 := fun H a b ↦
    norm_entry_le_one_of_posSemidef (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd H).posSemidef
      (weichselbergerRes_le_one FR Ωtilde hσ.le hQ_psd H) a b
  have hint_lhs := integrable_one_sub_of_entry_le_one (μ := weichselbergerMeasure K N n)
    (continuous_weichselbergerRes FR Ωtilde hσ.le hQ_psd) hR_bd
  have hcont_rhs : Continuous (fun H ↦ cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Q H) *
      weichselbergerRes FR Ωtilde σsq Q H) := by
    refine Continuous.matrix_mul (continuous_matrix fun a b ↦ ?_)
      (continuous_weichselbergerRes FR Ωtilde hσ.le hQ_psd)
    simp only [cdsRMat_def, Matrix.smul_apply, Matrix.sum_apply, rank1Cov_apply, smul_eq_mul]
    exact continuous_const.mul (continuous_finset_sum_h Finset.univ fun k _ ↦
      continuous_finset_sum_h Finset.univ fun i _ ↦
        ((Complex.continuous_ofReal.comp (continuous_finset_sum_h Finset.univ fun m _ ↦
          continuous_const.mul (continuous_weichselbergerPsi FR Ωtilde hσ.le hQ_psd k m))).mul
          continuous_const).mul continuous_const)
  have hint_rhs : Integrable (fun H ↦ cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Q H) *
      weichselbergerRes FR Ωtilde σsq Q H) (weichselbergerMeasure K N n) := by
    refine integrable_matrix_of_entry_bound hcont_rhs
      ⟨∑ l : Fin L, σsq⁻¹ * ∑ k : Fin K, ∑ i : Fin N,
        (∑ m : Fin (n k), Ω k i m * max (Q k m m).re 0) *
          (∑ a' : Fin L, ‖FR k a' i‖) * ‖FR k l i‖, fun H a b ↦
      (norm_mat_mul_le_of_entry_le_one _ _ a b (fun l ↦ hR_bd H l b)).trans
        (Finset.sum_le_sum fun l _ ↦ ?_)⟩
    rw [cdsRMat_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hσ.le)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
      (inv_nonneg.2 hσ.le)
    rw [rank1Cov_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hΩ_nn : ∀ m : Fin (n k), 0 ≤ Ω k i m := fun m ↦ sq_nonneg (Ωtilde k i m)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
      abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hΩ_nn m)
        (weichselbergerPsi_nonneg FR Ωtilde hσ.le hQ_psd H k m))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
        ((weichselbergerPsi_le_diag_re FR Ωtilde hσ hQ_psd H k m).trans (le_max_left _ 0))
          (hΩ_nn m))
      (Finset.single_le_sum (f := fun a' ↦ ‖FR k a' i‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ a))
      (norm_nonneg _) (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hΩ_nn m) (le_max_right _ _)))
      (norm_nonneg _)
  ext a b
  have hcont_lhs_ab : Continuous (fun H : WeichselbergerSample K N n ↦
      ((1 : Matrix (Fin L) (Fin L) ℂ) - weichselbergerRes FR Ωtilde σsq Q H) a b) :=
    (matrixEntryCLM a b).continuous.comp
      (continuous_const.sub (continuous_weichselbergerRes FR Ωtilde hσ.le hQ_psd))
  have hcont_rhs_ab : Continuous (fun H : WeichselbergerSample K N n ↦
      (cdsRMat FR Ω σsq (weichselbergerPsi FR Ωtilde σsq Q H) *
        weichselbergerRes FR Ωtilde σsq Q H) a b) :=
    (matrixEntryCLM a b).continuous.comp hcont_rhs
  rw [integral_matrix_apply hint_lhs a b, integral_matrix_apply hint_rhs a b,
    show weichselbergerMeasure K N n = (complexGaussianRealPi ι).map Φ by
      rw [weichselbergerMeasure_def, map_realToWeichselberger_eq],
    integral_map (measurable_realToWeichselberger K N n).aemeasurable
      hcont_lhs_ab.aestronglyMeasurable,
    integral_map (measurable_realToWeichselberger K N n).aemeasurable
      hcont_rhs_ab.aestronglyMeasurable]
  have hlhs_exp : ∀ x, ((1 : Matrix (Fin L) (Fin L) ℂ) -
      weichselbergerRes FR Ωtilde σsq Q (Φ x)) a b =
      ((σsq⁻¹ : ℝ) : ℂ) * ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k),
        (FR k a i * (Ωtilde k i m : ℂ)) * (realPairToComplex x ⟨k, i, m⟩ *
          (Q k * (weichselbergerHadamard (Ωtilde k) (Φ x k))ᴴ * (FR k)ᴴ *
            weichselbergerRes FR Ωtilde σsq Q (Φ x)) m b) := fun x ↦ by
    set H := Φ x; set M := weichselbergerGram FR Ωtilde σsq Q H
    set R := weichselbergerRes FR Ωtilde σsq Q H
    have h1R : (1 : Matrix (Fin L) (Fin L) ℂ) - R = M * R := by
      rw [show R = (1 + M)⁻¹ from weichselbergerRes_def FR Ωtilde σsq Q H]
      exact one_sub_one_add_inv_eq (Matrix.PosDef.one.add_posSemidef
        (weichselbergerGram_posSemidef FR Ωtilde hσ.le hQ_psd H)).isUnit
    rw [h1R, show M = ((σsq⁻¹ : ℝ) : ℂ) • ∑ k : Fin K,
        FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k *
          (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ from
      weichselbergerGram_def FR Ωtilde σsq Q H, Matrix.smul_mul, Matrix.sum_mul,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    set Y := Q k * (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ * R
    rw [show FR k * weichselbergerHadamard (Ωtilde k) (H k) * Q k *
        (weichselbergerHadamard (Ωtilde k) (H k))ᴴ * (FR k)ᴴ * R =
        FR k * (weichselbergerHadamard (Ωtilde k) (H k) * Y) by simp only [Y, Matrix.mul_assoc]]
    simp only [Matrix.mul_apply, weichselbergerHadamard_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      simp only [H, Φ, realToWeichselberger_apply]; ring
  rw [integral_congr_ae (ae_of_all _ hlhs_exp), integral_const_mul]
  have hR_c := (continuous_weichselbergerRes FR Ωtilde hσ.le hQ_psd).comp
    (continuous_realToWeichselberger K N n)
  have hint_term : ∀ (k : Fin K) (i : Fin N) (m : Fin (n k)),
      Integrable (fun x ↦ (FR k a i * (Ωtilde k i m : ℂ)) * (realPairToComplex x ⟨k, i, m⟩ *
        (Q k * (weichselbergerHadamard (Ωtilde k) (Φ x k))ᴴ * (FR k)ᴴ *
          weichselbergerRes FR Ωtilde σsq Q (Φ x)) m b)) (complexGaussianRealPi ι) := fun k i m ↦ by
    refine Integrable.const_mul ?_ _
    have hG_c : Continuous (fun x ↦ weichselbergerHadamard (Ωtilde k) (Φ x k)) :=
      continuous_matrix fun j m' ↦ (contDiff_weichselbergerHadamard_entry Ωtilde k j m').continuous
    have hcont_f : Continuous (fun x ↦ realPairToComplex x ⟨k, i, m⟩ *
        (Q k * (weichselbergerHadamard (Ωtilde k) (Φ x k))ᴴ * (FR k)ᴴ *
          weichselbergerRes FR Ωtilde σsq Q (Φ x)) m b) :=
      ((continuous_apply (⟨k, i, m⟩ : ι)).comp continuous_realPairToComplex).mul
        ((continuous_apply b).comp ((continuous_apply m).comp
          (((continuous_const.matrix_mul hG_c.matrix_conjTranspose).matrix_mul
            continuous_const).matrix_mul hR_c)))
    exact ((integrable_norm_realPairToComplex (⟨k, i, m⟩ : ι)).mul_const
      (Real.sqrt (σsq * (Q k m m).re))).mono' hcont_f.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left
          (norm_QGHFR_res_entry_le FR Ωtilde hσ hQ_psd (Φ x) k m b) (norm_nonneg _))
  have hrhs_term : ∀ (k : Fin K) (i : Fin N) (m : Fin (n k)),
      Integrable (fun x ↦ (FR k a i * (Ωtilde k i m : ℂ)) *
        ((Ωtilde k i m : ℂ) * (weichselbergerPsi FR Ωtilde σsq Q (Φ x) k m : ℂ) *
          (((FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q (Φ x)) i b)))
        (complexGaussianRealPi ι) := fun k i m ↦ by
    have hcont : Continuous (fun x ↦ (FR k a i * (Ωtilde k i m : ℂ)) *
        ((Ωtilde k i m : ℂ) * (weichselbergerPsi FR Ωtilde σsq Q (Φ x) k m : ℂ) *
          (((FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q (Φ x)) i b))) :=
      continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_weichselbergerPsi FR Ωtilde hσ.le hQ_psd k m).comp
          (continuous_realToWeichselberger K N n)))).mul
        ((continuous_apply b).comp ((continuous_apply i).comp (continuous_const.matrix_mul hR_c))))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (‖FR k a i * (Ωtilde k i m : ℂ)‖ * (‖(Ωtilde k i m : ℂ)‖ * max (Q k m m).re 0 *
        (∑ l : Fin L, ‖(FR k)ᴴ i l‖))) (ae_of_all _ fun x ↦ ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (weichselbergerPsi_nonneg FR Ωtilde hσ.le hQ_psd (Φ x) k m)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
      ((weichselbergerPsi_le_diag_re FR Ωtilde hσ hQ_psd (Φ x) k m).trans (le_max_left _ 0))
      (abs_nonneg _)) (norm_mat_mul_le_of_entry_le_one _ _ i b fun l ↦ hR_bd (Φ x) l b)
      (norm_nonneg _) (by positivity)) (by positivity)
  have hstep : ∫ x, ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k),
        (FR k a i * (Ωtilde k i m : ℂ)) * (realPairToComplex x ⟨k, i, m⟩ *
          (Q k * (weichselbergerHadamard (Ωtilde k) (Φ x k))ᴴ * (FR k)ᴴ *
            weichselbergerRes FR Ωtilde σsq Q (Φ x)) m b) ∂complexGaussianRealPi ι =
      ∫ x, ∑ k : Fin K, ∑ i : Fin N, ∑ m : Fin (n k),
        (FR k a i * (Ωtilde k i m : ℂ)) * ((Ωtilde k i m : ℂ) *
          (weichselbergerPsi FR Ωtilde σsq Q (Φ x) k m : ℂ) *
          (((FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q (Φ x)) i b))
        ∂complexGaussianRealPi ι := by
    rw [integral_finset_sum_h Finset.univ fun k _ ↦ integrable_finset_sum_h Finset.univ fun i _ ↦
        integrable_finset_sum_h Finset.univ fun m _ ↦ hint_term k i m,
      integral_finset_sum_h Finset.univ fun k _ ↦ integrable_finset_sum_h Finset.univ fun i _ ↦
        integrable_finset_sum_h Finset.univ fun m _ ↦ hrhs_term k i m]
    exact Finset.sum_congr rfl fun k _ ↦ integral_sum2_congr (hint_term k) (hrhs_term k)
      fun i m ↦ weichselbergerRes_stein_entry FR Ωtilde hσ hQ_psd k i m b
  rw [hstep, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Matrix.mul_apply, cdsRMat_def, Matrix.smul_apply, Matrix.sum_apply, rank1Cov_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, Complex.star_def, Ω, Matrix.of_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_rotate (f := fun k i m l ↦ ((σsq⁻¹ : ℝ) : ℂ) * (FR k a i * (Ωtilde k i m : ℂ) *
    ((Ωtilde k i m : ℂ) * (weichselbergerPsi FR Ωtilde σsq Q (Φ x) k m : ℂ) *
      (starRingEnd ℂ (FR k l i) * weichselbergerRes FR Ωtilde σsq Q (Φ x) l b))))]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-! ### 3. Concrete `Fin 2` non-vacuity witness -/

/-- **Concrete `Fin 2` witness** for the receive-side complex Gaussian Stein identity on a
nontrivial $2 \times 2$ Weichselberger channel with non-diagonal Hermitian PSD transmit covariance
`Q` and non-uniform variance profile `Ωtilde`. -/
private theorem exists_weichselbergerStein_witness :
    Nontrivial (Fin 2) ∧
      let FR : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
      let Ωtilde : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 2], ![2, 1]]
      let Q : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ :=
        fun _ ↦ Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
      (∫ H, ((1 : Matrix (Fin 2) (Fin 2) ℂ) - weichselbergerRes FR Ωtilde 1 Q H)
          ∂weichselbergerMeasure 1 2 (fun _ ↦ 2) =
        ∫ H, cdsRMat FR (fun k ↦ Matrix.of fun i m ↦ (Ωtilde k i m) ^ 2) 1
          (weichselbergerPsi FR Ωtilde 1 Q H) * weichselbergerRes FR Ωtilde 1 Q H
          ∂weichselbergerMeasure 1 2 (fun _ ↦ 2)) := by
  refine ⟨inferInstance, ?_⟩
  let FR : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let Ωtilde : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 2], ![2, 1]]
  let Q0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]
  let Q : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Q0
  have hQ_psd : ∀ k : Fin 1, (Q k).PosSemidef := fun k ↦ by
    have hfac : Q0 = (Matrix.of ![![1, 0], ![1, -Complex.I]])ᴴ *
        Matrix.of ![![1, 0], ![1, -Complex.I]] := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Q0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; norm_num
    rw [show Q k = Q0 from rfl, hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  exact integral_one_sub_weichselbergerRes_eq FR Ωtilde Q zero_lt_one hQ_psd

end PaperLib.InformationTheory
