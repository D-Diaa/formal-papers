module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Moments.SubGaussian.Matrix

/-!
# Bilinear Euclidean Operator Norm Bounds and Symmetric Sub-Gaussian Matrix Concentration

Deterministic bilinear-form inequalities in the Euclidean matrix operator norm together with
non-asymptotic sub-Gaussian operator-norm tail bounds for symmetric and hollow symmetric real
random matrices with mutually independent upper-triangular entries (Roman Vershynin,
*High-Dimensional Probability*, Cambridge University Press, Theorem 4.4.5).

## Main declarations

* `Matrix.abs_dotProduct_mulVec_le_l2_opNorm`, `Matrix.abs_sum_sum_mul_le_l2_opNorm`:
  Cauchy–Schwarz bilinear bounds `|x ⬝ᵥ (A *ᵥ y)| ≤ ‖A‖ * √(∑ i, x i ^ 2) * √(∑ j, y j ^ 2)`
  and `|∑ i, ∑ j, x i * A i j * y j| ≤ ‖A‖ * √(∑ i, x i ^ 2) * √(∑ j, y j ^ 2)` in the Euclidean
  `ℓ₂` operator norm.
* `Matrix.l2_opNorm_transpose_real`: real transpose isometry `‖Aᵀ‖ = ‖A‖` in the Euclidean `ℓ₂`
  operator norm.
* `ProbabilityTheory.measureReal_symm_l2_opNorm_gt_le`: non-asymptotic Gaussian tail bound
  `μ.real {ω | 32 * K * (√(card ι) + t) < ‖M ω‖} ≤ 4 * exp (-t²)` for symmetric real random
  matrices with independent sub-Gaussian upper-triangular entries (`i ≤ j`).
* `ProbabilityTheory.measureReal_hollow_symm_l2_opNorm_gt_le`: corresponding operator-norm tail
  bound for zero-diagonal (hollow) symmetric real random matrices with independent sub-Gaussian
  strictly upper-triangular entries (`i < j`).
* `ProbabilityTheory.exists_hollow_symm_rademacher_l2_opNorm_tail_fin_two`: concrete `Fin 2`
  hollow symmetric Rademacher witness satisfying all hypotheses of
  `ProbabilityTheory.measureReal_hollow_symm_l2_opNorm_gt_le` with `‖M ω‖ = 1` almost everywhere.
* `Matrix.l2_opNorm_ones_sub_one`: exact operator norm `‖J_ι - 1‖ = card ι - 1` for the
  deterministic hollow all-ones matrix on a nonempty finite index type `ι`, demonstrating linear
  `Θ(|ι|)` growth when the centered sub-Gaussian hypothesis is dropped.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### 1. Deterministic Bilinear Bounds and Real Transpose Isometry -/

namespace Matrix

section BilinearBound

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma norm_euclideanSpace_equiv_symm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖(EuclideanSpace.equiv ι ℝ).symm v‖ = Real.sqrt (∑ i, (v i) ^ 2) := by
  have hsq : ‖(EuclideanSpace.equiv ι ℝ).symm v‖ ^ 2 = ∑ i, (v i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Euclidean operator-norm bound for real matrix bilinear forms.**
For any real rectangular matrix `A : Matrix m n ℝ` and coordinate vectors `x : m → ℝ` and
`y : n → ℝ`, `|x ⬝ᵥ (A *ᵥ y)| ≤ ‖A‖ * √(∑ i, x i ^ 2) * √(∑ j, y j ^ 2)` in the Euclidean `ℓ₂`
operator norm. -/
theorem abs_dotProduct_mulVec_le_l2_opNorm [DecidableEq n] (A : Matrix m n ℝ)
    (x : m → ℝ) (y : n → ℝ) :
    |dotProduct x (A *ᵥ y)| ≤
      ‖A‖ * Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ j, (y j) ^ 2) := by
  let xe : EuclideanSpace ℝ m := (EuclideanSpace.equiv m ℝ).symm x
  let ye : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm y
  let aye : EuclideanSpace ℝ m := (EuclideanSpace.equiv m ℝ).symm (A *ᵥ ye)
  have hinner : ⟪xe, aye⟫ = dotProduct x (A *ᵥ y) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, xe, aye, ye]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact mul_comm _ _
  calc
    |dotProduct x (A *ᵥ y)| = |⟪xe, aye⟫| := by rw [hinner]
    _ ≤ ‖xe‖ * ‖aye‖ := abs_real_inner_le_norm xe aye
    _ ≤ ‖xe‖ * (‖A‖ * ‖ye‖) :=
      mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec A ye) (norm_nonneg xe)
    _ = ‖A‖ * ‖xe‖ * ‖ye‖ := by ring
    _ = ‖A‖ * Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ j, (y j) ^ 2) := by
      rw [norm_euclideanSpace_equiv_symm x, norm_euclideanSpace_equiv_symm y]

/-- Expanded double-sum form of `Matrix.abs_dotProduct_mulVec_le_l2_opNorm`:
`|∑ i, ∑ j, x i * A i j * y j| ≤ ‖A‖ * √(∑ i, x i ^ 2) * √(∑ j, y j ^ 2)`. -/
theorem abs_sum_sum_mul_le_l2_opNorm [DecidableEq n] (A : Matrix m n ℝ)
    (x : m → ℝ) (y : n → ℝ) :
    |∑ i, ∑ j, x i * A i j * y j| ≤
      ‖A‖ * Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ j, (y j) ^ 2) := by
  have hsum : (∑ i, ∑ j, x i * A i j * y j) = dotProduct x (A *ᵥ y) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hsum]
  exact abs_dotProduct_mulVec_le_l2_opNorm A x y

/-- Transposition preserves the Euclidean `ℓ₂` operator norm of any real rectangular matrix. -/
theorem l2_opNorm_transpose_real [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A

end BilinearBound

/-! ### 2. Deterministic Sharpness Witness: Hollow All-Ones Matrix -/

section HollowAllOnes

/-- **Operator norm of the deterministic hollow all-ones matrix.**
On any nonempty finite index type `ι`, the zero-diagonal symmetric all-ones matrix
`J_ι - I_ι = Matrix.of (fun _ _ ↦ 1) - 1` has Euclidean `ℓ₂` operator norm equal to
`Fintype.card ι - 1`, exhibiting linear growth in the dimension when entries are non-centered. -/
theorem l2_opNorm_ones_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ‖(Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) - 1)‖ = (Fintype.card ι : ℝ) - 1 := by
  let A : Matrix ι ι ℝ := Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) - 1
  change ‖A‖ = (Fintype.card ι : ℝ) - 1
  rcases Nat.eq_or_lt_of_le (Fintype.card_pos (α := ι)) with hcard | hcard
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.symm.le
    have hA0 : A = 0 := by
      ext i j
      rw [Subsingleton.elim i j]
      simp [A]
    rw [hA0, norm_zero, ← hcard]
    norm_num
  · have hN1 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
      have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard.le
      linarith
    refine le_antisymm ?_ ?_
    · rw [cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ hN1 fun x ↦ ?_
      have hx_nonneg : 0 ≤ ((Fintype.card ι : ℝ) - 1) * ‖x‖ := mul_nonneg hN1 (norm_nonneg x)
      rw [← sq_le_sq₀ (norm_nonneg _) hx_nonneg]
      let S : ℝ := ∑ j : ι, x j
      have hcoord : ∀ i : ι, (toEuclideanCLM (n := ι) (𝕜 := ℝ) A x) i = S - x i := by
        intro i
        change (A *ᵥ x.ofLp) i = S - x.ofLp i
        rw [sub_mulVec, one_mulVec, Pi.sub_apply]
        simp [S, mulVec, dotProduct]
      have hnorm_lhs :
          ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) A x‖ ^ 2 = ∑ i : ι, (S - x i) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]
      have hcs : S ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (x i) ^ 2 := by
        simpa [S] using
          (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i ↦ x i))
      have hexp : (∑ i : ι, (S - x i) ^ 2) =
          ((Fintype.card ι : ℝ) - 2) * S ^ 2 + ∑ i : ι, (x i) ^ 2 := by
        have h1 : (∑ i : ι, (S - x i) ^ 2) =
            (∑ _i : ι, S ^ 2) - 2 * S * (∑ i : ι, x i) + ∑ i : ι, (x i) ^ 2 := by
          calc
            (∑ i : ι, (S - x i) ^ 2) = ∑ i : ι, (S ^ 2 - 2 * S * x i + (x i) ^ 2) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
            _ = (∑ _i : ι, S ^ 2) - (∑ i : ι, 2 * S * x i) + ∑ i : ι, (x i) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            _ = (∑ _i : ι, S ^ 2) - 2 * S * (∑ i : ι, x i) + ∑ i : ι, (x i) ^ 2 := by
              rw [← Finset.mul_sum]
        rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (Fintype.card ι : ℝ) * S ^ 2 - 2 * S * S + ∑ i : ι, (x i) ^ 2 = _
        ring
      have hN2 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 2 := by
        have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
        linarith
      rw [hnorm_lhs, hexp, mul_pow, EuclideanSpace.real_norm_sq_eq]
      calc
        ((Fintype.card ι : ℝ) - 2) * S ^ 2 + ∑ i : ι, (x i) ^ 2
            ≤ ((Fintype.card ι : ℝ) - 2) * ((Fintype.card ι : ℝ) * ∑ i : ι, (x i) ^ 2) +
              ∑ i : ι, (x i) ^ 2 := by
          gcongr
        _ = ((Fintype.card ι : ℝ) - 1) ^ 2 * ∑ i : ι, (x i) ^ 2 := by ring
    · let u : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (fun _ ↦ 1)
      have hu_norm : ‖u‖ = Real.sqrt (Fintype.card ι) := by
        rw [norm_euclideanSpace_equiv_symm]
        simp
      have hu_pos : 0 < ‖u‖ := by
        rw [hu_norm]
        exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      have hAu : (EuclideanSpace.equiv ι ℝ).symm (A *ᵥ u) =
          ((Fintype.card ι : ℝ) - 1) • u := by
        ext i
        simp [A, u, sub_mulVec, mulVec, dotProduct]
      have hle := Matrix.l2_opNorm_mulVec A u
      rw [hAu, norm_smul, Real.norm_of_nonneg hN1] at hle
      exact le_of_mul_le_mul_right hle hu_pos

end HollowAllOnes

end Matrix

/-! ### 3. Symmetric and Hollow Symmetric Sub-Gaussian Operator Norm Concentration -/

namespace ProbabilityTheory

section SymmetricConcentration

/-- Extending a mutually independent family indexed by `{x : α // P x}` with deterministic zeros
outside `P` yields a mutually independent family on the full index type `α`. -/
private lemma iIndepFun_dite_zero {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : α → Prop) [DecidablePred P] (f : {x : α // P x} → Ω → ℝ)
    (hf : iIndepFun f μ) :
    iIndepFun (fun (x : α) (ω : Ω) ↦ if h : P x then f ⟨x, h⟩ ω else 0) μ := by
  classical
  let g : α → Ω → ℝ := fun x ω ↦ if h : P x then f ⟨x, h⟩ ω else 0
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let T : Finset {x : α // P x} := S.subtype P
  have hT_meas : ∀ p ∈ T, MeasurableSet (sets p.1) := fun p hp ↦
    hsets p.1 (Finset.mem_subtype.mp hp)
  have hindT := hf.measure_inter_preimage_eq_mul T hT_meas
  have hsplit_inter :
      (⋂ x ∈ S, g x ⁻¹' sets x) =
        (⋂ x ∈ S.filter P, g x ⁻¹' sets x) ∩
          (⋂ x ∈ S.filter (fun x ↦ ¬ P x), g x ⁻¹' sets x) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun x hx ↦ h x hx.1, fun x hx ↦ h x hx.1⟩
    · intro ⟨h1, h2⟩ x hx
      by_cases hPx : P x
      · exact h1 x ⟨hx, hPx⟩
      · exact h2 x ⟨hx, hPx⟩
  have hsplit_prod :
      (∏ x ∈ S, μ (g x ⁻¹' sets x)) =
        (∏ x ∈ S.filter P, μ (g x ⁻¹' sets x)) *
          (∏ x ∈ S.filter (fun x ↦ ¬ P x), μ (g x ⁻¹' sets x)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S P]
  have hg_pos : ∀ (x : α) (hPx : P x), g x = f ⟨x, hPx⟩ := fun x hPx ↦ by
    funext ω
    simp [g, hPx]
  have hg_neg : ∀ (x : α) (hnP : ¬ P x), g x = fun _ ↦ 0 := fun x hnP ↦ by
    funext ω
    simp [g, hnP]
  have hpos_inter :
      (⋂ x ∈ S.filter P, g x ⁻¹' sets x) = ⋂ p ∈ T, f p ⁻¹' sets p.1 := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_filter, T, Finset.mem_subtype, Subtype.forall]
    constructor
    · intro h x hPx hxS
      have hgx := h x ⟨hxS, hPx⟩
      rwa [hg_pos x hPx] at hgx
    · intro h x ⟨hxS, hPx⟩
      rw [hg_pos x hPx]
      exact h x hPx hxS
  have hpos_prod :
      (∏ x ∈ S.filter P, μ (g x ⁻¹' sets x)) = ∏ p ∈ T, μ (f p ⁻¹' sets p.1) := by
    refine Finset.prod_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_subtype.mpr (Finset.mem_filter.mp hx).1
    · intro x₁ _ x₂ _ h
      exact congrArg Subtype.val h
    · intro p hp
      exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hp, p.2⟩, Subtype.eta p p.2⟩
    · intro x hx
      have hPx : P x := (Finset.mem_filter.mp hx).2
      rw [hg_pos x hPx]
  rw [hsplit_inter, hsplit_prod, hpos_inter, hpos_prod, ← hindT]
  by_cases hzero_all : ∀ x ∈ S.filter (fun x ↦ ¬ P x), (0 : ℝ) ∈ sets x
  · have hinter_univ : (⋂ x ∈ S.filter (fun x ↦ ¬ P x), g x ⁻¹' sets x) = Set.univ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_univ, iff_true]
      intro x hx
      have hnP : ¬ P x := (Finset.mem_filter.mp hx).2
      rw [hg_neg x hnP]
      exact hzero_all x hx
    have hprod_one : (∏ x ∈ S.filter (fun x ↦ ¬ P x), μ (g x ⁻¹' sets x)) = 1 := by
      refine Finset.prod_eq_one fun x hx ↦ ?_
      have hnP : ¬ P x := (Finset.mem_filter.mp hx).2
      have hpre : g x ⁻¹' sets x = Set.univ := by
        ext ω
        rw [hg_neg x hnP]
        simpa using hzero_all x hx
      rw [hpre, measure_univ]
    rw [hinter_univ, Set.inter_univ, hprod_one, mul_one]
  · push Not at hzero_all
    rcases hzero_all with ⟨x₀, hx₀, h0not⟩
    have hnP₀ : ¬ P x₀ := (Finset.mem_filter.mp hx₀).2
    have hpre₀ : g x₀ ⁻¹' sets x₀ = ∅ := by
      ext ω
      rw [hg_neg x₀ hnP₀]
      simp [h0not]
    have hinter_empty : (⋂ x ∈ S.filter (fun x ↦ ¬ P x), g x ⁻¹' sets x) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨x₀, hx₀, ?_⟩
      rw [hpre₀]
      exact Set.notMem_empty ω
    have hprod_zero : (∏ x ∈ S.filter (fun x ↦ ¬ P x), μ (g x ⁻¹' sets x)) = 0 :=
      Finset.prod_eq_zero hx₀ (by rw [hpre₀, measure_empty])
    rw [hinter_empty, Set.inter_empty, measure_empty, hprod_zero, mul_zero]

private lemma hasSubgaussianMGF_const_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ≥0) :
    HasSubgaussianMGF (fun _ : Ω ↦ (0 : ℝ)) c μ := by
  refine ⟨by simp, fun s ↦ ?_⟩
  change mgf 0 μ s ≤ Real.exp (c * s ^ 2 / 2)
  rw [mgf_zero_fun, Measure.real, measure_univ, ENNReal.toReal_one]
  exact Real.one_le_exp (by positivity)

/-- **Operator-norm concentration for symmetric sub-Gaussian random matrices**
(Vershynin, *High-Dimensional Probability*, Theorem 4.4.5).
Let `M : Ω → Matrix ι ι ℝ` be a symmetric random matrix on a finite linearly ordered index type
`ι` whose upper-triangular entries `{M_{i, j} : i ≤ j}` are mutually independent and have
sub-Gaussian moment-generating functions with variance proxy `K²`. Then for every `t ≥ 0`,
`μ.real {ω | 32 * K * (√(card ι) + t) < ‖M ω‖} ≤ 4 * exp (-t²)`. -/
theorem measureReal_symm_l2_opNorm_gt_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [LinearOrder ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → Matrix ι ι ℝ} {K : ℝ≥0} {t : ℝ}
    (hsym : ∀ ω, (M ω).IsSymm)
    (hindep : iIndepFun (fun p : {ij : ι × ι // ij.1 ≤ ij.2} ↦ fun ω ↦ M ω p.1.1 p.1.2) μ)
    (hsubG : ∀ i j : ι, i ≤ j → HasSubgaussianMGF (fun ω ↦ M ω i j) (K ^ 2) μ)
    (ht : 0 ≤ t) :
    μ.real {ω | 32 * (K : ℝ) * (Real.sqrt (Fintype.card ι) + t) < ‖M ω‖} ≤
      4 * Real.exp (-(t ^ 2)) := by
  let Mpos : Ω → Matrix ι ι ℝ := fun ω ↦ Matrix.of fun i j ↦ if i ≤ j then M ω i j else 0
  let Mstrict : Ω → Matrix ι ι ℝ := fun ω ↦ Matrix.of fun i j ↦ if i < j then M ω i j else 0
  have hdecomp : ∀ ω, M ω = Mpos ω + (Mstrict ω)ᵀ := by
    intro ω
    ext i j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Mpos, Mstrict, Matrix.of_apply]
    rcases le_or_gt i j with hij | hij
    · have hnot : ¬ j < i := not_lt.mpr hij
      simp [hij, hnot]
    · have hnot : ¬ i ≤ j := not_le.mpr hij
      simp [hij, hnot, (hsym ω).apply j i]
  have hindep_pos : iIndepFun (fun p : ι × ι ↦ fun ω ↦ Mpos ω p.1 p.2) μ := by
    have hdite := iIndepFun_dite_zero (fun p : ι × ι ↦ p.1 ≤ p.2)
      (fun p ω ↦ M ω p.1.1 p.1.2) hindep
    refine hdite.congr fun p ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    by_cases hp : p.1 ≤ p.2 <;> simp [Mpos, hp]
  have hindep_strict_sub :
      iIndepFun (fun p : {ij : ι × ι // ij.1 < ij.2} ↦ fun ω ↦ M ω p.1.1 p.1.2) μ := by
    let emb : {ij : ι × ι // ij.1 < ij.2} → {ij : ι × ι // ij.1 ≤ ij.2} :=
      fun p ↦ ⟨p.1, p.2.le⟩
    have hemb : Function.Injective emb := by
      rintro ⟨ij₁, h₁⟩ ⟨ij₂, h₂⟩ h
      have hij : ij₁ = ij₂ := congrArg Subtype.val h
      subst hij
      rfl
    exact hindep.precomp hemb
  have hindep_strict : iIndepFun (fun p : ι × ι ↦ fun ω ↦ Mstrict ω p.1 p.2) μ := by
    have hdite := iIndepFun_dite_zero (fun p : ι × ι ↦ p.1 < p.2)
      (fun p ω ↦ M ω p.1.1 p.1.2) hindep_strict_sub
    refine hdite.congr fun p ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    by_cases hp : p.1 < p.2 <;> simp [Mstrict, hp]
  have hzero_subG : HasSubgaussianMGF (fun _ : Ω ↦ (0 : ℝ)) (K ^ 2) μ :=
    hasSubgaussianMGF_const_zero μ (K ^ 2)
  have hsubG_pos : ∀ i j : ι, HasSubgaussianMGF (fun ω ↦ Mpos ω i j) (K ^ 2) μ := by
    intro i j
    by_cases hij : i ≤ j
    · simpa [Mpos, hij] using hsubG i j hij
    · simpa [Mpos, hij] using hzero_subG
  have hsubG_strict : ∀ i j : ι, HasSubgaussianMGF (fun ω ↦ Mstrict ω i j) (K ^ 2) μ := by
    intro i j
    by_cases hij : i < j
    · simpa [Mstrict, hij] using hsubG i j hij.le
    · simpa [Mstrict, hij] using hzero_subG
  have htail_pos := hindep_pos.measureReal_matrix_l2_opNorm_gt_le hsubG_pos ht
  have htail_strict := hindep_strict.measureReal_matrix_l2_opNorm_gt_le hsubG_strict ht
  let B : ℝ := 8 * (K : ℝ) * (Real.sqrt (Fintype.card ι) + Real.sqrt (Fintype.card ι) + t)
  have hB_le : B ≤ 16 * (K : ℝ) * (Real.sqrt (Fintype.card ι) + t) := by
    have hK0 : (0 : ℝ) ≤ K := NNReal.coe_nonneg K
    dsimp [B]
    nlinarith
  have hsub_event :
      {ω | 32 * (K : ℝ) * (Real.sqrt (Fintype.card ι) + t) < ‖M ω‖} ⊆
        {ω | B < ‖Mpos ω‖} ∪ {ω | B < ‖Mstrict ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hnorm : ‖M ω‖ ≤ ‖Mpos ω‖ + ‖Mstrict ω‖ := by
      rw [hdecomp ω]
      exact (norm_add_le (Mpos ω) (Mstrict ω)ᵀ).trans_eq
        (by rw [Matrix.l2_opNorm_transpose_real])
    linarith [hnot.1, hnot.2]
  calc
    μ.real {ω | 32 * (K : ℝ) * (Real.sqrt (Fintype.card ι) + t) < ‖M ω‖}
        ≤ μ.real ({ω | B < ‖Mpos ω‖} ∪ {ω | B < ‖Mstrict ω‖}) :=
      measureReal_mono hsub_event (measure_ne_top _ _)
    _ ≤ μ.real {ω | B < ‖Mpos ω‖} + μ.real {ω | B < ‖Mstrict ω‖} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(t ^ 2)) + 2 * Real.exp (-(t ^ 2)) :=
      add_le_add htail_pos htail_strict
    _ = 4 * Real.exp (-(t ^ 2)) := by ring

/-- **Operator-norm concentration for hollow symmetric sub-Gaussian random matrices.**
Let `M : Ω → Matrix ι ι ℝ` be a symmetric random matrix with zero diagonal (`M ω i i = 0`) on a
finite linearly ordered index type `ι` whose strictly upper-triangular entries
`{M_{i, j} : i < j}` are mutually independent and have sub-Gaussian moment-generating functions
with variance proxy `K²`. Then for every `t ≥ 0`,
`μ.real {ω | 32 * K * (√(card ι) + t) < ‖M ω‖} ≤ 4 * exp (-t²)`. -/
theorem measureReal_hollow_symm_l2_opNorm_gt_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [LinearOrder ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → Matrix ι ι ℝ} {K : ℝ≥0} {t : ℝ}
    (hsym : ∀ ω, (M ω).IsSymm)
    (hdiag : ∀ ω (i : ι), M ω i i = 0)
    (hindep : iIndepFun (fun p : {ij : ι × ι // ij.1 < ij.2} ↦ fun ω ↦ M ω p.1.1 p.1.2) μ)
    (hsubG : ∀ i j : ι, i < j → HasSubgaussianMGF (fun ω ↦ M ω i j) (K ^ 2) μ)
    (ht : 0 ≤ t) :
    μ.real {ω | 32 * (K : ℝ) * (Real.sqrt (Fintype.card ι) + t) < ‖M ω‖} ≤
      4 * Real.exp (-(t ^ 2)) := by
  have hindep_le :
      iIndepFun (fun p : {ij : ι × ι // ij.1 ≤ ij.2} ↦ fun ω ↦ M ω p.1.1 p.1.2) μ := by
    let P : {ij : ι × ι // ij.1 ≤ ij.2} → Prop := fun p ↦ p.1.1 < p.1.2
    let e : {q : {ij : ι × ι // ij.1 ≤ ij.2} // P q} → {ij : ι × ι // ij.1 < ij.2} :=
      fun q ↦ ⟨q.1.1, q.2⟩
    have he : Function.Injective e := by
      rintro ⟨⟨ij₁, hle₁⟩, hlt₁⟩ ⟨⟨ij₂, hle₂⟩, hlt₂⟩ h
      have hij : ij₁ = ij₂ := congrArg Subtype.val h
      subst hij
      rfl
    have hind_sub : iIndepFun (fun q : {q // P q} ↦ fun ω ↦ M ω q.1.1.1 q.1.1.2) μ :=
      hindep.precomp he
    have hdite := iIndepFun_dite_zero P (fun q ω ↦ M ω q.1.1.1 q.1.1.2) hind_sub
    refine hdite.congr fun p ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    by_cases hp : P p
    · simp [hp]
    · have heq : p.1.1 = p.1.2 := le_antisymm p.2 (not_lt.mp hp)
      simp [hp, heq, hdiag ω p.1.2]
  have hsubG_le : ∀ i j : ι, i ≤ j → HasSubgaussianMGF (fun ω ↦ M ω i j) (K ^ 2) μ := by
    intro i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact hsubG i j hlt
    · simp_rw [hdiag _ i]
      exact hasSubgaussianMGF_const_zero μ (K ^ 2)
  exact measureReal_symm_l2_opNorm_gt_le hsym hindep_le hsubG_le ht

end SymmetricConcentration

/-! ### 4. Concrete `Fin 2` Hollow Symmetric Rademacher Witness -/

section Witness

private lemma hasSubgaussianMGF_id_rademacherMeasure :
    HasSubgaussianMGF (fun ω : ℝ ↦ ω) 1 TauCeti.Probability.rademacherMeasure := by
  refine ⟨TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure, fun t ↦ ?_⟩
  change mgf id TauCeti.Probability.rademacherMeasure t ≤ _
  rw [TauCeti.Probability.mgf_id_rademacherMeasure]
  simpa using Real.cosh_le_exp_half_sq t

private lemma subsingleton_strictUpper_fin_two :
    Subsingleton {ij : Fin 2 × Fin 2 // ij.1 < ij.2} := by
  refine ⟨fun ⟨⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩, h₁⟩ ⟨⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩, h₂⟩ ↦ ?_⟩
  have hlt₁ : i₁ < j₁ := h₁
  have hlt₂ : i₂ < j₂ := h₂
  have hi : i₁ = i₂ := by omega
  have hj : j₁ = j₂ := by omega
  subst hi hj
  rfl

private lemma l2_opNorm_offDiag_fin_two (s : ℝ) :
    ‖Matrix.of (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else s)‖ = |s| := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else s
  change ‖B‖ = |s|
  refine le_antisymm ?_ ?_
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg s) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg s) (norm_nonneg x))]
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, sq_abs, EuclideanSpace.real_norm_sq_eq]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B x) 0 = s * x 1 := by
      change (B *ᵥ x.ofLp) 0 = s * x.ofLp 1
      simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B x) 1 = s * x 0 := by
      change (B *ᵥ x.ofLp) 1 = s * x.ofLp 0
      simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1]
    linarith
  · let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [e₀]
    have he₀ : ‖e₀‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg e₀), he₀_sq, Real.sqrt_one]
    have hBe₀_sq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (B *ᵥ e₀)‖ ^ 2 = s ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hb0 : (B *ᵥ e₀.ofLp) 0 = 0 := by
        simp [B, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hb1 : (B *ᵥ e₀.ofLp) 1 = s := by
        simp [B, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change (B *ᵥ e₀.ofLp) 0 ^ 2 + (B *ᵥ e₀.ofLp) 1 ^ 2 = s ^ 2
      rw [hb0, hb1]
      ring
    have hBe₀ : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (B *ᵥ e₀)‖ = |s| := by
      rw [← Real.sqrt_sq_eq_abs, ← hBe₀_sq, Real.sqrt_sq (norm_nonneg _)]
    have hle := Matrix.l2_opNorm_mulVec B e₀
    rwa [hBe₀, he₀, mul_one] at hle

/-- **Non-vacuity witness (`Fin 2` hollow symmetric Rademacher matrix).**
Under the Rademacher probability measure on `ℝ`, the `2 × 2` hollow symmetric matrix with
off-diagonal entries equal to the Rademacher sign `ω ∈ {-1, +1}` satisfies all hypotheses of
`ProbabilityTheory.measureReal_hollow_symm_l2_opNorm_gt_le` with `K = 1`, has `‖M ω‖ = 1`
almost everywhere, and obeys the concentration bound for every `t ≥ 0`. -/
theorem exists_hollow_symm_rademacher_l2_opNorm_tail_fin_two :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ ω, (M ω).IsSymm) ∧
      (∀ ω (i : Fin 2), M ω i i = 0) ∧
      iIndepFun (fun p : {ij : Fin 2 × Fin 2 // ij.1 < ij.2} ↦ fun ω ↦ M ω p.1.1 p.1.2) μ ∧
      (∀ i j : Fin 2, i < j → HasSubgaussianMGF (fun ω ↦ M ω i j) ((1 : ℝ≥0) ^ 2) μ) ∧
      (∀ᵐ ω ∂μ, ‖M ω‖ = 1) ∧
      (∀ t : ℝ, 0 ≤ t →
        μ.real {ω | 32 * ((1 : ℝ≥0) : ℝ) * (Real.sqrt (Fintype.card (Fin 2)) + t) < ‖M ω‖} ≤
          4 * Real.exp (-(t ^ 2))) := by
  let μ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ω ↦ Matrix.of fun i j ↦ if i = j then 0 else ω
  have hsym : ∀ ω, (M ω).IsSymm := fun ω ↦ by
    ext i j
    simp [M, eq_comm]
  have hdiag : ∀ ω (i : Fin 2), M ω i i = 0 := fun ω i ↦ by simp [M]
  have hindep :
      iIndepFun (fun p : {ij : Fin 2 × Fin 2 // ij.1 < ij.2} ↦ fun ω ↦ M ω p.1.1 p.1.2) μ := by
    have _ : Subsingleton {ij : Fin 2 × Fin 2 // ij.1 < ij.2} := subsingleton_strictUpper_fin_two
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · simp
    · have hS : S = {p₀} := by
        ext q
        simp [Subsingleton.elim q p₀, hp₀]
      simp [hS]
  have hsubG : ∀ i j : Fin 2, i < j →
      HasSubgaussianMGF (fun ω ↦ M ω i j) ((1 : ℝ≥0) ^ 2) μ := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    simpa only [M, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, one_pow] using
      hasSubgaussianMGF_id_rademacherMeasure
  refine ⟨μ, inferInstance, M, hsym, hdiag, hindep, hsubG, ?_, ?_⟩
  · filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := μ) (ε := id) Measure.map_id] with ω hω
    change ‖Matrix.of (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else ω)‖ = 1
    rw [l2_opNorm_offDiag_fin_two]
    rcases hω with h1 | hneg1
    · change |id ω| = 1
      rw [h1]
      norm_num
    · change |id ω| = 1
      rw [hneg1]
      norm_num
  · intro t ht
    exact measureReal_hollow_symm_l2_opNorm_gt_le hsym hdiag hindep hsubG ht

end Witness

end ProbabilityTheory
