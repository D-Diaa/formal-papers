module

public import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerResolvent

import PaperLib.InformationTheory.ChannelCapacity.MimoCapacity.WeichselbergerConcentration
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
# Entrywise Dual-Resolvent Stein Identity and Directional Calculus for Weichselberger MIMO Channels

This module proves the entrywise complex Gaussian integration-by-parts (Stein) identity and
uniform entry bounds for the transmit-side dual resolvent `weichselbergerDualRes` under
`complexGaussianRealPi`, under standard Lean axioms.
All results are proved under standard Lean axioms.

## Main results

* `PaperLib.InformationTheory.norm_FRH_Winv_BD_mulVec_le`,
  `PaperLib.InformationTheory.weichselbergerDualRes_stein_entry`
  (`\label{thm:mimo-weichselberger-dual-stein-entry}`).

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
open scoped BigOperators ComplexOrder Matrix MatrixOrder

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

section MatrixNormHelpers
open scoped Matrix.Norms.L2Operator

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

private lemma hasDerivAt_matrix_inv_entry {L : ℕ} {A : ℝ → Matrix (Fin L) (Fin L) ℂ}
    {A' : Matrix (Fin L) (Fin L) ℂ} {t₀ : ℝ}
    (hA : ∀ r s, HasDerivAt (fun t ↦ A t r s) (A' r s) t₀) (hu : IsUnit (A t₀))
    (r s : Fin L) :
    HasDerivAt (fun t ↦ (A t)⁻¹ r s) (-((A t₀)⁻¹ * A' * (A t₀)⁻¹) r s) t₀ :=
  hasDerivAt_matrix_entry (hasDerivAt_matrix_inv (hasDerivAt_matrix_of_entries hA) hu) r s

end MatrixNormHelpers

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

/-- Uniform entry bound on `(FR k)ᴴ * W_k⁻¹ * B_k * D_k *ᵥ v`. -/
theorem norm_FRH_Winv_BD_mulVec_le (hσ : 0 < σsq) (hQ : ∀ k, (Q k).PosSemidef)
    (H : WeichselbergerSample K N n) (k : Fin K) (i : Fin N) (v : Fin (n k) → ℂ) :
    let S := CFC.sqrt (Q k)
    let B := FR k * weichselbergerHadamard (Ωtilde k) (H k) * S
    let Winv := (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹
    let D := weichselbergerDualRes FR Ωtilde σsq Q H k
    ‖(((FR k)ᴴ * Winv * B * D) *ᵥ v) i‖ ≤
      Real.sqrt ((star ((FR k).col i) ⬝ᵥ (FR k).col i).re) *
        Real.sqrt (σsq * (star v ⬝ᵥ v).re) := by
  intro S B Winv D
  have hdot : (((FR k)ᴴ * Winv * B * D) *ᵥ v) i =
      star ((FR k).col i) ⬝ᵥ (Winv *ᵥ (B *ᵥ (D *ᵥ v))) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [hdot]
  exact norm_quad_res_le_sqrt_prod
    (weichselbergerLeaveOneGram_posDef FR Ωtilde hσ.le hQ H k).inv.posSemidef
    (star_dotProduct_self_re_nonneg _)
    (re_dotProduct_res_le_self (weichselbergerLeaveOneGram_inv_le_one FR Ωtilde hσ.le hQ H k) _)
    (weichselbergerLeaveOne_dual_quad_le FR Ωtilde hσ hQ H k v)

/-- Entrywise complex Gaussian Stein identity for the transmit-side dual resolvent. -/
theorem weichselbergerDualRes_stein_entry (hσ : 0 < σsq) (hQ_psd : ∀ k, (Q k).PosSemidef)
    (k : Fin K) (i : Fin N) (m q : Fin (n k)) :
    let ι := (k' : Fin K) × Fin N × Fin (n k')
    let Φ := realToWeichselberger K N n
    let S := CFC.sqrt (Q k)
    ∫ x, star (realPairToComplex x ⟨k, i, m⟩) *
        (((FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹ *
          (FR k * weichselbergerHadamard (Ωtilde k) (Φ x k) * S) *
          weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) i q) ∂complexGaussianRealPi ι =
      ∫ x, (Ωtilde k i m : ℂ) *
        (((FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q (Φ x) * FR k) i i) *
        ((S * weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) m q)
          ∂complexGaussianRealPi ι := by
  intro ι Φ S
  have hW_c : Continuous (fun x ↦
      (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹) := by
    have hWg_c : Continuous (fun x ↦ weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k) := by
      simp_rw [weichselbergerLeaveOneGram_def]
      refine continuous_const.add
        ((continuous_finset_sum_h _ fun j _ ↦ ?_).const_smul ((σsq⁻¹ : ℝ) : ℂ))
      have hGj : Continuous (fun x ↦ weichselbergerHadamard (Ωtilde j) (Φ x j)) :=
        continuous_matrix fun a b ↦ (contDiff_weichselbergerHadamard_entry Ωtilde j a b).continuous
      have hGjH : Continuous (fun x ↦ (weichselbergerHadamard (Ωtilde j) (Φ x j))ᴴ) :=
        continuous_matrix fun a b ↦ continuous_star.comp
          ((continuous_apply a).comp ((continuous_apply b).comp hGj))
      exact (((continuous_const.matrix_mul hGj).matrix_mul continuous_const).matrix_mul
        hGjH).matrix_mul continuous_const
    have hdet_ne : ∀ x, (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k).det ≠ 0 := fun x ↦
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (weichselbergerLeaveOneGram_posDef FR Ωtilde hσ.le hQ_psd (Φ x) k).isUnit).ne_zero
    have hinv_eq : (fun x ↦ (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹) =
        fun x ↦ ((weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k).det)⁻¹ •
          (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k).adjugate := by
      funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact (hWg_c.matrix_det.inv₀ hdet_ne).smul hWg_c.matrix_adjugate
  have hD_c := (continuous_weichselbergerDualRes FR Ωtilde hσ.le hQ_psd k).comp
    (continuous_realToWeichselberger K N n)
  have hR_c := (continuous_weichselbergerRes FR Ωtilde hσ.le hQ_psd).comp
    (continuous_realToWeichselberger K N n)
  have hG_c : Continuous (fun x ↦ weichselbergerHadamard (Ωtilde k) (Φ x k)) :=
    continuous_matrix fun j m' ↦ (contDiff_weichselbergerHadamard_entry Ωtilde k j m').continuous
  let g : (ι × Bool → ℝ) → ℂ := fun x ↦
    ((FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹ *
      (FR k * weichselbergerHadamard (Ωtilde k) (Φ x k) * S) *
      weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) i q
  let da : (ι × Bool → ℝ) → ℂ := fun x ↦
    (Ωtilde k i m : ℂ) * (((FR k)ᴴ * weichselbergerRes FR Ωtilde σsq Q (Φ x) * FR k) i i) *
      ((S * weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) m q)
  let db : (ι × Bool → ℝ) → ℂ := fun x ↦
    let Winv := (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹
    let B := FR k * weichselbergerHadamard (Ωtilde k) (Φ x k) * S
    let D := weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k;
    -(((σsq⁻¹ * Ωtilde k i m : ℝ) : ℂ) *
      (((FR k)ᴴ * Winv * B * D * S) i m) * (((FR k)ᴴ * Winv * B * D) i q))
  have hSk : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Q k))).isHermitian.eq
  have hSksq : S * S = Q k := CFC.sqrt_mul_sqrt_self (Q k) (hQ_psd k).nonneg
  have hM_c : Continuous (fun x ↦ (FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹ *
      (FR k * weichselbergerHadamard (Ωtilde k) (Φ x k) * S) *
      weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) :=
    ((continuous_const.matrix_mul hW_c).matrix_mul
      ((continuous_const.matrix_mul hG_c).matrix_mul continuous_const)).matrix_mul hD_c
  have hg_c : Continuous g := (continuous_apply q).comp ((continuous_apply i).comp hM_c)
  have ha_c : Continuous da :=
    (continuous_const.mul ((continuous_apply i).comp ((continuous_apply i).comp
      ((continuous_const.matrix_mul hR_c).matrix_mul continuous_const)))).mul
      ((continuous_apply q).comp ((continuous_apply m).comp (continuous_const.matrix_mul hD_c)))
  have hb_c : Continuous db :=
    ((continuous_const.mul ((continuous_apply m).comp ((continuous_apply i).comp
      (hM_c.matrix_mul continuous_const)))).mul hg_c).neg
  set na := Real.sqrt ((star ((FR k).col i) ⬝ᵥ (FR k).col i).re)
  set nq := Real.sqrt (Q k m m).re; set nσ := Real.sqrt σsq
  have hSm_norm : (star (S.col m) ⬝ᵥ S.col m).re = (Q k m m).re := by
    rw [col_eq_mulVec_single, star_mulVec_dotProduct_self, hSk, hSksq]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hg_bd : ∀ x, ‖g x‖ ≤ na * nσ := fun x ↦ by
    have hmv : g x = (((FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φ x) k)⁻¹ *
        (FR k * weichselbergerHadamard (Ωtilde k) (Φ x k) * S) *
        weichselbergerDualRes FR Ωtilde σsq Q (Φ x) k) *ᵥ Pi.single q (1 : ℂ)) i := by
      simp [g, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hq1 : (star (Pi.single q (1 : ℂ) : Fin (n k) → ℂ) ⬝ᵥ Pi.single q (1 : ℂ)).re = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [hmv]
    simpa only [hq1, mul_one] using
      norm_FRH_Winv_BD_mulVec_le FR Ωtilde hσ hQ_psd (Φ x) k i (Pi.single q (1 : ℂ))
  have ha_bd : ∀ x, ‖da x‖ ≤ |Ωtilde k i m| * na ^ 2 * nq := fun x ↦ by
    set H := Φ x; set D := weichselbergerDualRes FR Ωtilde σsq Q H k
    set R := weichselbergerRes FR Ωtilde σsq Q H
    have h1 : ‖((FR k)ᴴ * R * FR k) i i‖ ≤ na ^ 2 := by
      rw [conjTranspose_mul_mul_apply, sq]
      exact norm_star_dot_res_le (weichselbergerRes_posDef FR Ωtilde hσ.le hQ_psd H).posSemidef
        (weichselbergerRes_le_one FR Ωtilde hσ.le hQ_psd H) _ _
    have h2 : ‖(S * D) m q‖ ≤ nq := by
      have hdot : (S * D) m q = star (S.col m) ⬝ᵥ (D *ᵥ Pi.single q (1 : ℂ)) := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [show star (S.col m r) = S m r from by
            have := congrArg (fun M : Matrix (Fin (n k)) (Fin (n k)) ℂ ↦ M m r) hSk
            simpa [Matrix.conjTranspose_apply, Matrix.col_apply] using this]
      have hb := norm_star_dot_res_le
        (weichselbergerDualRes_posDef FR Ωtilde hσ.le hQ_psd H k).posSemidef
        (weichselbergerDualRes_le_one FR Ωtilde hσ.le hQ_psd H k) (S.col m) (Pi.single q 1)
      rw [hSm_norm, show (star (Pi.single q (1 : ℂ) : Fin (n k) → ℂ) ⬝ᵥ Pi.single q (1 : ℂ)).re = 1
        by simp [dotProduct, Pi.single_apply], Real.sqrt_one, mul_one] at hb
      rwa [hdot]
    simp only [da, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (norm_nonneg _)
      (by positivity)
  have hb_bd : ∀ x, ‖db x‖ ≤ |σsq⁻¹ * Ωtilde k i m| * (na * (nσ * nq)) * (na * nσ) := fun x ↦ by
    set H := Φ x; set Winv := (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹
    set B := FR k * weichselbergerHadamard (Ωtilde k) (H k) * S
    set D := weichselbergerDualRes FR Ωtilde σsq Q H k
    have h3 : ‖((FR k)ᴴ * Winv * B * D * S) i m‖ ≤ na * (nσ * nq) := by
      have hb := norm_FRH_Winv_BD_mulVec_le FR Ωtilde hσ hQ_psd H k i (S.col m)
      rw [hSm_norm, Real.sqrt_mul hσ.le] at hb; exact hb
    simp only [db, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) (hg_bd x) (norm_nonneg _)
      (by positivity)
  have hderiv : ∀ x (c : Bool), HasDerivAt (fun t : ℝ ↦ g (x + t • Pi.single (⟨k, i, m⟩, c) 1))
      (weichselbergerDirEta c * da x + star (weichselbergerDirEta c) * db x) 0 := fun x c ↦ by
    set H := Φ x; set Winv := (weichselbergerLeaveOneGram FR Ωtilde σsq Q H k)⁻¹
    set B := FR k * weichselbergerHadamard (Ωtilde k) (H k) * S
    set D := weichselbergerDualRes FR Ωtilde σsq Q H k
    set R := weichselbergerRes FR Ωtilde σsq Q H
    let Φt : ℝ → WeichselbergerSample K N n := fun t ↦ Φ (x + t • Pi.single (⟨k, i, m⟩, c) 1)
    have hW_const : ∀ t : ℝ, weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φt t) k =
        weichselbergerLeaveOneGram FR Ωtilde σsq Q H k := fun t ↦ by
      simp only [weichselbergerLeaveOneGram_def]; congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [Φt, Φ, H]; rw [weichselbergerSample_dir_ne x (Finset.ne_of_mem_erase hj) i m c t]
    set E : Matrix (Fin N) (Fin (n k)) ℂ := Matrix.single i m (1 : ℂ)
    set δB : Matrix (Fin L) (Fin (n k)) ℂ :=
      ((Ωtilde k i m : ℂ) * weichselbergerDirEta c) • (FR k * E * S)
    have hBt : ∀ t : ℝ, FR k * weichselbergerHadamard (Ωtilde k) (Φt t k) * S =
        B + (t : ℂ) • δB := fun t ↦ by
      dsimp only [Φt, Φ, H, B]; rw [weichselbergerHadamard_dir_eq Ωtilde x k i m c t]
      simp only [δB, E, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (t : ℂ)) (0 : ℂ) 0 := by simpa using h1.fun_mul h1
    set δX : Matrix (Fin (n k)) (Fin (n k)) ℂ :=
      ((σsq⁻¹ : ℝ) : ℂ) • (δBᴴ * Winv * B + Bᴴ * Winv * δB)
    have hX_dir : ∀ r s : Fin (n k), HasDerivAt
        (fun t : ℝ ↦ ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) +
          ((σsq⁻¹ : ℝ) : ℂ) • (S * (weichselbergerHadamard (Ωtilde k) (Φt t k))ᴴ * (FR k)ᴴ *
            (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φt t) k)⁻¹ * FR k *
            weichselbergerHadamard (Ωtilde k) (Φt t k) * S)) r s) (δX r s) 0 := fun r s ↦ by
      have hfn : ∀ t : ℝ, ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) +
          ((σsq⁻¹ : ℝ) : ℂ) • (S * (weichselbergerHadamard (Ωtilde k) (Φt t k))ᴴ * (FR k)ᴴ *
            (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φt t) k)⁻¹ * FR k *
            weichselbergerHadamard (Ωtilde k) (Φt t k) * S)) r s =
          ((1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) + ((σsq⁻¹ : ℝ) : ℂ) • (Bᴴ * Winv * B)) r s +
            (t : ℂ) * δX r s + ((t : ℂ) * (t : ℂ)) * (((σsq⁻¹ : ℝ) : ℂ) * (δBᴴ * Winv * δB) r s) :=
          fun t ↦ by
        rw [hW_const t]
        have hmat : S * (weichselbergerHadamard (Ωtilde k) (Φt t k))ᴴ * (FR k)ᴴ * Winv * FR k *
            weichselbergerHadamard (Ωtilde k) (Φt t k) * S =
            (FR k * weichselbergerHadamard (Ωtilde k) (Φt t k) * S)ᴴ * Winv *
              (FR k * weichselbergerHadamard (Ωtilde k) (Φt t k) * S) := by
          simp only [Matrix.conjTranspose_mul, hSk, Matrix.mul_assoc]
        rw [hmat, hBt t, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, δX]; ring
      simp_rw [hfn]; simpa only [one_mul, zero_mul, add_zero] using
        (((h1.mul_const _).const_add _).fun_add (h2.mul_const _))
    have hD_dir : ∀ r : Fin (n k), HasDerivAt
        (fun t : ℝ ↦ weichselbergerDualRes FR Ωtilde σsq Q (Φt t) k r q)
        ((-(D * δX * D)) r q) 0 := fun r ↦ by
      simp_rw [weichselbergerDualRes_def]
      simpa only [Φt, zero_smul, add_zero, D, H, S, weichselbergerDualRes_def,
        Matrix.neg_apply] using
        hasDerivAt_matrix_inv_entry hX_dir
          (isUnit_one_add_dualGram FR Ωtilde hσ.le hQ_psd (Φt 0) k) r q
    have hA_dir : ∀ r : Fin (n k), HasDerivAt
        (fun t : ℝ ↦ ((FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φt t) k)⁻¹ *
          (FR k * weichselbergerHadamard (Ωtilde k) (Φt t k) * S)) i r)
        (((FR k)ᴴ * Winv * δB) i r) 0 := fun r ↦ by
      have hlin : ∀ t : ℝ, ((FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φt t) k)⁻¹ *
            (FR k * weichselbergerHadamard (Ωtilde k) (Φt t k) * S)) i r =
          ((FR k)ᴴ * Winv * B) i r + (t : ℂ) * ((FR k)ᴴ * Winv * δB) i r := fun t ↦ by
        rw [hW_const t, hBt t, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
      simp_rw [hlin]; simpa only [one_mul] using (h1.mul_const _).const_add _
    have hg_hd : HasDerivAt (fun t : ℝ ↦ g (x + t • Pi.single (⟨k, i, m⟩, c) 1))
        (((FR k)ᴴ * Winv * δB * D) i q - ((FR k)ᴴ * Winv * B * D * δX * D) i q) 0 := by
      have hfg : ∀ t : ℝ, g (x + t • Pi.single (⟨k, i, m⟩, c) 1) =
          ∑ r : Fin (n k), ((FR k)ᴴ * (weichselbergerLeaveOneGram FR Ωtilde σsq Q (Φt t) k)⁻¹ *
            (FR k * weichselbergerHadamard (Ωtilde k) (Φt t k) * S)) i r *
              weichselbergerDualRes FR Ωtilde σsq Q (Φt t) k r q := fun _ ↦ Matrix.mul_apply
      simp_rw [hfg]
      refine (HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦
        (hA_dir r).fun_mul (hD_dir r)).congr_deriv ?_
      have h1m : ((FR k)ᴴ * Winv * δB * D) i q =
          ∑ r : Fin (n k), ((FR k)ᴴ * Winv * δB) i r * D r q := Matrix.mul_apply
      have h2m : ((FR k)ᴴ * Winv * B * D * δX * D) i q =
          ∑ r : Fin (n k), ((FR k)ᴴ * Winv * B) i r * (D * δX * D) r q := by
        rw [Matrix.mul_assoc ((FR k)ᴴ * Winv * B) D, Matrix.mul_assoc ((FR k)ᴴ * Winv * B) (D * δX)]
        exact Matrix.mul_apply
      rw [h1m, h2m, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Φt, zero_smul, add_zero, Matrix.neg_apply, mul_neg, sub_eq_add_neg]; rfl
    refine hg_hd.congr_deriv ?_
    have hδBh : δBᴴ =
      ((Ωtilde k i m : ℂ) * star (weichselbergerDirEta c)) • (S * Matrix.single m i (1 : ℂ) *
        (FR k)ᴴ) := by
      simp only [δB, E, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hSk,
        single_conjTranspose, star_mul', Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
    have hsplit_mat : (FR k)ᴴ * Winv * δB * D - (FR k)ᴴ * Winv * B * D * δX * D =
        (FR k)ᴴ * (Winv - ((σsq⁻¹ : ℝ) : ℂ) • (Winv * B * D * Bᴴ * Winv)) * δB * D -
          ((σsq⁻¹ : ℝ) : ℂ) • ((FR k)ᴴ * Winv * B * D * δBᴴ * Winv * B * D) := by
      dsimp only [δX]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_add, Matrix.mul_assoc]
      abel
    have hsplit : ((FR k)ᴴ * Winv * δB * D) i q - ((FR k)ᴴ * Winv * B * D * δX * D) i q =
        ((FR k)ᴴ * (Winv - ((σsq⁻¹ : ℝ) : ℂ) • (Winv * B * D * Bᴴ * Winv)) * δB * D) i q -
          ((σsq⁻¹ : ℝ) : ℂ) * ((FR k)ᴴ * Winv * B * D * δBᴴ * Winv * B * D) i q := by
      simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun M : Matrix (Fin N) (Fin (n k)) ℂ ↦ M i q) hsplit_mat
    rw [hsplit, weichselbergerRes_eq_woodbury FR Ωtilde hσ hQ_psd H k]
    have ht1 : ((FR k)ᴴ * R * δB * D) i q =
        weichselbergerDirEta c * ((Ωtilde k i m : ℂ) * (((FR k)ᴴ * R * FR k) i i) * ((S * D) m q))
          := by
      rw [show (FR k)ᴴ * R * δB * D = ((Ωtilde k i m : ℂ) * weichselbergerDirEta c) •
        (((FR k)ᴴ * R * FR k) * E * (S * D)) by
          simp only [δB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc],
        Matrix.smul_apply, smul_eq_mul, mul_single_mul_apply]; ring
    have ht2 : ((FR k)ᴴ * Winv * B * D * δBᴴ * Winv * B * D) i q =
        star (weichselbergerDirEta c) * ((Ωtilde k i m : ℂ) * (((FR k)ᴴ * Winv * B * D * S) i m) *
          (((FR k)ᴴ * Winv * B * D) i q)) := by
      rw [show (FR k)ᴴ * Winv * B * D * δBᴴ * Winv * B * D =
        ((Ωtilde k i m : ℂ) * star (weichselbergerDirEta c)) • (((FR k)ᴴ * Winv * B * D * S) *
          Matrix.single m i (1 : ℂ) * ((FR k)ᴴ * Winv * B * D)) by
            simp only [hδBh, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc],
        Matrix.smul_apply, smul_eq_mul, mul_single_mul_apply]; ring
    dsimp only [da, db]; rw [ht1, ht2]; push_cast; ring
  simpa only [↓reduceIte] using integral_complexCoord_mul_eq true hg_c ha_c hb_c ⟨k, i, m⟩
    ⟨_, hg_bd⟩ ⟨_, ha_bd⟩ ⟨_, hb_bd⟩ hderiv

end SteinHelpers

end PaperLib.InformationTheory
