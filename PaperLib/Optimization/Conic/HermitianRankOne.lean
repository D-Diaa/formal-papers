/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.HermitianSemidefinite

import Mathlib.Analysis.Matrix.Spectrum
import PaperLib.Analysis.Matrix.HermitianRankOne
import PaperLib.Optimization.Conic.SeparableHermitianSDP

/-!
# Complex Hermitian Barvinok–Pataki Rank Reduction and Rank-One Specialization

Over `ℂ`, the real vector space `Matrix.HermFrobenius r` of `r × r` Hermitian matrices has real
dimension `r ^ 2` (`Matrix.HermFrobenius.finrank_eq_card_sq`). Whenever `Fintype.card ι < r ^ 2`,
any `ι`-indexed family of real Hermitian trace functionals has a nontrivial common kernel on
`HermFrobenius (Fin r)`, enabling an algorithmic Barvinok–Pataki rank reduction step that preserves
all trace constraints while nondecreasing a bounded-above linear trace objective.

Iterating this reduction yields a positive semidefinite matrix `X'` satisfying `X'.rank ^ 2 ≤ |ι|`.
When `Fintype.card ι ≤ 3`, this forces `X'.rank ≤ 1`, so `X' = Matrix.vecMulVec z (star z)` for a
complex vector `z : N → ℂ`. A Pauli-identity family on `Fin 2` shows that three constraints are
sharp.

## Main declarations

- `PaperLib.Optimization.Conic.exists_posSemidef_rank_sq_le_of_hermTraceInner_bddAbove`:
  Barvinok–Pataki rank bound `X'.rank ^ 2 ≤ Fintype.card ι` preserving exact equality on all `ι`
  Hermitian trace constraints under an objective upper bound on that equality slice.
- `PaperLib.Optimization.Conic.exists_vecMulVec_of_hermTraceInner_bddAbove`: rank-1 outer-product
  reduction `vecMulVec z (star z)` when `Fintype.card ι ≤ 3`.
- `PaperLib.Optimization.Conic.exists_vecMulVec_of_isMax_hermTraceInner`: maximizer specialization
  when `Fintype.card ι ≤ 3`.
- `PaperLib.Optimization.Conic.exists_four_hermTraceInner_no_vecMulVec_fin_two`: sharpness of the
  three-constraint threshold on `Fin 2` via four Pauli-identity Hermitian trace constraints
  satisfied by `X = (1 / 2 : ℝ) • 1` with no rank-1 outer-product solution.
-/

public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace PaperLib.Optimization.Conic

open _root_.Matrix

/-! ### Barvinok–Pataki Complex Hermitian PSD Rank Reduction -/

section RankOneReduction

private lemma exists_mul_conjTranspose_self_fin_rank {N : Type*} [Fintype N]
    {X : Matrix N N ℂ} (hX : X.PosSemidef) :
    ∃ V : Matrix N (Fin X.rank) ℂ, X = V * Vᴴ := by
  classical
  let hH := hX.isHermitian
  let μ := hH.eigenvalues
  let U : Matrix N N ℂ := hH.eigenvectorUnitary
  have hcard : Fintype.card {i // μ i ≠ 0} = X.rank := hH.rank_eq_card_non_zero_eigs.symm
  let e : Fin X.rank ≃ {i // μ i ≠ 0} := (Fintype.equivFinOfCardEq hcard).symm
  let V : Matrix N (Fin X.rank) ℂ :=
    Matrix.of fun i j ↦ U i (e j).1 * ((Real.sqrt (μ (e j).1) : ℝ) : ℂ)
  refine ⟨V, ?_⟩
  have hspec : U * Matrix.diagonal (RCLike.ofReal ∘ μ) * Uᴴ = X := by
    simpa only [U, μ, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose] using hH.spectral_theorem.symm
  conv_lhs => rw [← hspec]
  symm
  ext i i'
  simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hterm (j : Fin X.rank) :
      U i (e j).1 * ((Real.sqrt (μ (e j).1) : ℝ) : ℂ) *
        star (U i' (e j).1 * ((Real.sqrt (μ (e j).1) : ℝ) : ℂ)) =
        U i (e j).1 * (μ (e j).1 : ℂ) * star (U i' (e j).1) := by
    rw [star_mul, RCLike.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (μ (e j).1) : ℝ) : ℂ) * ((Real.sqrt (μ (e j).1) : ℝ) : ℂ) =
        (μ (e j).1 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hX.eigenvalues_nonneg _)]
    calc
      U i (e j).1 * ((Real.sqrt (μ (e j).1) : ℝ) : ℂ) *
          (((Real.sqrt (μ (e j).1) : ℝ) : ℂ) * star (U i' (e j).1))
          = U i (e j).1 * (((Real.sqrt (μ (e j).1) : ℝ) : ℂ) *
              ((Real.sqrt (μ (e j).1) : ℝ) : ℂ)) * star (U i' (e j).1) := by ring
      _ = U i (e j).1 * (μ (e j).1 : ℂ) * star (U i' (e j).1) := by rw [hsq]
  simp_rw [hterm]
  rw [Equiv.sum_comp e fun s ↦ U i s.1 * (μ s.1 : ℂ) * star (U i' s.1)]
  have hsub : (∑ s : {i // μ i ≠ 0}, U i s.1 * (μ s.1 : ℂ) * star (U i' s.1)) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ μ k ≠ 0), U i k * (μ k : ℂ) * star (U i' k) := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter fun k ↦ μ k ≠ 0)]
    exact Finset.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) (fun _ ↦ by simp)
      (fun _ _ ↦ rfl)
  rw [hsub]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
  have hk0 : μ k = 0 := by simpa using hk
  simp [hk0]

private lemma hermTraceInner_mul_conjTranspose {N R : Type*} [Fintype N] [Fintype R]
    (A : Matrix N N ℂ) (V : Matrix N R ℂ) (Z : Matrix R R ℂ) :
    hermTraceInner A (V * Z * Vᴴ) = hermTraceInner (Vᴴ * A * V) Z := by
  rw [hermTraceInner_def, hermTraceInner_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle (A * V) Z Vᴴ, Matrix.mul_assoc Vᴴ A V]

private lemma rank_reduction_step {N ι : Type*} [Fintype N] [Fintype ι]
    {A₀ : Matrix N N ℂ} {A : ι → Matrix N N ℂ} {X : Matrix N N ℂ}
    (hX : X.PosSemidef) (hgt : Fintype.card ι < X.rank ^ 2)
    (hBdd : ∃ M : ℝ, ∀ Y : Matrix N N ℂ, Y.PosSemidef →
      (∀ i : ι, hermTraceInner (A i) Y = hermTraceInner (A i) X) →
        hermTraceInner A₀ Y ≤ M) :
    ∃ X' : Matrix N N ℂ, X'.PosSemidef ∧ X'.rank < X.rank ∧
      (∀ i : ι, hermTraceInner (A i) X' = hermTraceInner (A i) X) ∧
      hermTraceInner A₀ X ≤ hermTraceInner A₀ X' := by
  classical
  set r := X.rank
  have hr_pos : 0 < r := by
    by_contra! hr0
    have hr_eq : r = 0 := Nat.eq_zero_of_le_zero hr0
    rw [hr_eq] at hgt
    norm_num at hgt
  obtain ⟨V, hXV⟩ := exists_mul_conjTranspose_self_fin_rank hX
  let Φ : HermFrobenius (Fin r) →ₗ[ℝ] (ι → ℝ) :=
    { toFun Y := fun i ↦ hermTraceInner (Vᴴ * A i * V) Y.toMatrix
      map_add' _ _ := by ext i; simp [map_add, hermTraceInner_add_right]
      map_smul' _ _ := by ext i; simp [map_smul, hermTraceInner_smul_right] }
  have hker_ne_bot : LinearMap.ker Φ ≠ ⊥ := by
    have hadd := LinearMap.finrank_range_add_finrank_ker Φ
    have hrange : Module.finrank ℝ (LinearMap.range Φ) ≤ Fintype.card ι :=
      (Submodule.finrank_le _).trans_eq (by simp)
    have hdom : Fintype.card ι < Module.finrank ℝ (HermFrobenius (Fin r)) := by
      rw [HermFrobenius.finrank_eq_card_sq, Fintype.card_fin]
      exact hgt
    intro hbot
    rw [hbot, finrank_bot] at hadd
    omega
  obtain ⟨Y₀, hY₀_ker, hY₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  let Y₁ := if 0 ≤ hermTraceInner (Vᴴ * A₀ * V) Y₀.toMatrix then Y₀ else -Y₀
  have ⟨hY₁_ker, hY₁_ne, hY₁_tr⟩ :
      Φ Y₁ = 0 ∧ Y₁ ≠ 0 ∧ 0 ≤ hermTraceInner (Vᴴ * A₀ * V) Y₁.toMatrix := by
    by_cases hs : 0 ≤ hermTraceInner (Vᴴ * A₀ * V) Y₀.toMatrix
    · simp [Y₁, hs, LinearMap.mem_ker.mp hY₀_ker, hY₀_ne]
    · simp only [Y₁, hs, ↓reduceIte, map_neg, neg_eq_zero, hermTraceInner_neg_right]
      exact ⟨LinearMap.mem_ker.mp hY₀_ker, neg_ne_zero.mpr hY₀_ne, by linarith⟩
  have hΦ_eq (Z : HermFrobenius (Fin r)) (hΦ : Φ Z = 0) (i : ι) :
      hermTraceInner (Vᴴ * A i * V) Z.toMatrix = 0 := congrFun hΦ i
  have hY_exists : ∃ Y : HermFrobenius (Fin r), Y ≠ 0 ∧ Φ Y = 0 ∧
      0 ≤ hermTraceInner (Vᴴ * A₀ * V) Y.toMatrix ∧ ¬ Y.toMatrix.PosSemidef := by
    by_cases hpsd : Y₁.toMatrix.PosSemidef
    · rcases eq_or_lt_of_le hY₁_tr with hzero | hpos
      · refine ⟨-Y₁, neg_ne_zero.mpr hY₁_ne, by simp [hY₁_ker], by simp [← hzero], fun hn ↦ ?_⟩
        open scoped MatrixOrder in
        exact hY₁_ne <| HermFrobenius.toMatrix_eq_zero_iff.mp <| le_antisymm
          (by rw [Matrix.le_iff, zero_sub]; simpa only [map_neg] using hn)
          (Matrix.nonneg_iff_posSemidef.mpr hpsd)
      · obtain ⟨M, hM⟩ := hBdd
        let t := max 0 ((M - hermTraceInner A₀ X + 1) / hermTraceInner (Vᴴ * A₀ * V) Y₁.toMatrix)
        have htrW (B : Matrix N N ℂ) : hermTraceInner B (V * (1 + t • Y₁.toMatrix) * Vᴴ) =
            hermTraceInner B X + t * hermTraceInner (Vᴴ * B * V) Y₁.toMatrix := by
          rw [hermTraceInner_mul_conjTranspose, hermTraceInner_add_right, hermTraceInner_smul_right,
            ← hermTraceInner_mul_conjTranspose B V 1, Matrix.mul_one, ← hXV]
        have hWM := hM (V * (1 + t • Y₁.toMatrix) * Vᴴ)
          ((Matrix.PosSemidef.one.add (hpsd.smul (le_max_left _ _))).mul_mul_conjTranspose_same V)
          (fun i ↦ by rw [htrW, hΦ_eq Y₁ hY₁_ker i, mul_zero, add_zero])
        rw [htrW] at hWM
        have hdiv := mul_le_mul_of_nonneg_right (show (M - hermTraceInner A₀ X + 1) /
          hermTraceInner (Vᴴ * A₀ * V) Y₁.toMatrix ≤ t from le_max_right _ _) hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at hdiv
        linarith
    · exact ⟨Y₁, hY₁_ne, hY₁_ker, hY₁_tr, hpsd⟩
  obtain ⟨Y, -, hY_ker, hY_tr, hY_not_psd⟩ := hY_exists
  have hY_herm := Y.isHermitian_toMatrix
  have hfin_ne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
  let lamMin := Finset.univ.inf' hfin_ne hY_herm.eigenvalues
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hfin_ne hY_herm.eigenvalues
  have hlamMin_le (i : Fin r) : lamMin ≤ hY_herm.eigenvalues i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have hlamMin_neg : lamMin < 0 := by
    by_contra! hn
    exact hY_not_psd
      (hY_herm.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hn.trans (hlamMin_le i))
  let tStar := -lamMin⁻¹
  have htStar_pos : 0 < tStar := neg_pos.mpr (inv_lt_zero.mpr hlamMin_neg)
  let Z : Matrix (Fin r) (Fin r) ℂ := 1 + tStar • Y.toMatrix
  let U := hY_herm.eigenvectorUnitary
  let d : Fin r → ℂ := fun i ↦ ((1 + tStar * hY_herm.eigenvalues i : ℝ) : ℂ)
  have hZ_spec : Z = (U : Matrix (Fin r) (Fin r) ℂ) * Matrix.diagonal d *
      (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    have hUU : (U : Matrix (Fin r) (Fin r) ℂ) * star (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Unitary.coe_mul_star_self U
    have hsmul : tStar • Y.toMatrix = (U : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun i ↦ ((tStar * hY_herm.eigenvalues i : ℝ) : ℂ)) *
        star (U : Matrix (Fin r) (Fin r) ℂ) := by
      conv_lhs => rw [hY_herm.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
    calc Z = (U : Matrix (Fin r) (Fin r) ℂ) * 1 * star (U : Matrix (Fin r) (Fin r) ℂ) +
          tStar • Y.toMatrix := by dsimp [Z]; rw [Matrix.mul_one, hUU]
      _ = (U : Matrix (Fin r) (Fin r) ℂ) * Matrix.diagonal d *
          (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
        rw [hsmul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_one,
          Matrix.diagonal_add, ← Matrix.star_eq_conjTranspose]
        congr 2; ext i; simp [d]
  have hZ_psd : Z.PosSemidef := by
    rw [hZ_spec]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.posSemidef_diagonal_iff.mpr
      fun i ↦ ?_) (U : Matrix (Fin r) (Fin r) ℂ)
    have hmul := mul_le_mul_of_nonneg_left (hlamMin_le i) htStar_pos.le
    have hprod : tStar * lamMin = -1 := by dsimp [tStar]; field_simp [hlamMin_neg.ne]
    exact RCLike.nonneg_iff.mpr ⟨by simp [d]; linarith, by simp [d]⟩
  have hZ_rank : Z.rank < r := by
    have hU : IsUnit (U : Matrix (Fin r) (Fin r) ℂ) := Unitary.isUnit_coe
    rw [hZ_spec, Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (by simpa [Matrix.star_eq_conjTranspose] using hU.star)),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
      Matrix.rank_diagonal, Fintype.card_subtype]
    have hi₀_zero : d i₀ = 0 := by
      have hval : 1 + tStar * hY_herm.eigenvalues i₀ = 0 := by
        rw [← hi₀]; dsimp [tStar]; field_simp [hlamMin_neg.ne]; ring
      dsimp [d]; rw [hval, Complex.ofReal_zero]
    exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun h ↦ (Finset.mem_filter.mp
        (show i₀ ∈ Finset.univ.filter (fun i : Fin r ↦ d i ≠ 0) by
          rw [h]; exact Finset.mem_univ i₀)).2 hi₀_zero⟩)).trans_eq (Finset.card_fin r)
  have htrX' (B : Matrix N N ℂ) : hermTraceInner B (V * Z * Vᴴ) =
      hermTraceInner B X + tStar * hermTraceInner (Vᴴ * B * V) Y.toMatrix := by
    rw [hermTraceInner_mul_conjTranspose, hermTraceInner_add_right, hermTraceInner_smul_right,
      ← hermTraceInner_mul_conjTranspose B V 1, Matrix.mul_one, ← hXV]
  refine ⟨V * Z * Vᴴ, hZ_psd.mul_mul_conjTranspose_same V,
    (Matrix.rank_mul_le_left _ _).trans_lt ((Matrix.rank_mul_le_right _ _).trans_lt hZ_rank),
    fun i ↦ by rw [htrX', hΦ_eq Y hY_ker i, mul_zero, add_zero],
    by rw [htrX']; nlinarith⟩

/-- **Barvinok–Pataki complex Hermitian PSD rank bound**: given a finite family
`A : ι → Matrix N N ℂ`, a positive semidefinite matrix `X`, and an upper bound on
`hermTraceInner A₀ Y` over all positive semidefinite matrices `Y` matching `X` on every
`hermTraceInner (A i)`, there exists a positive
semidefinite `X'` with `X'.rank ≤ X.rank`, `X'.rank ^ 2 ≤ Fintype.card ι`, exact equality
`hermTraceInner (A i) X' = hermTraceInner (A i) X` for all `i : ι`, and
`hermTraceInner A₀ X ≤ hermTraceInner A₀ X'`. -/
theorem exists_posSemidef_rank_sq_le_of_hermTraceInner_bddAbove
    {N ι : Type*} [Fintype N] [Fintype ι]
    {A₀ : Matrix N N ℂ} {A : ι → Matrix N N ℂ} {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (hBdd : ∃ M : ℝ, ∀ Y : Matrix N N ℂ, Y.PosSemidef →
      (∀ i : ι, hermTraceInner (A i) Y = hermTraceInner (A i) X) →
        hermTraceInner A₀ Y ≤ M) :
    ∃ X' : Matrix N N ℂ, X'.PosSemidef ∧ X'.rank ≤ X.rank ∧
      X'.rank ^ 2 ≤ Fintype.card ι ∧
      (∀ i : ι, hermTraceInner (A i) X' = hermTraceInner (A i) X) ∧
      hermTraceInner A₀ X ≤ hermTraceInner A₀ X' := by
  classical
  suffices h : ∀ (r : ℕ) (X : Matrix N N ℂ), X.rank ≤ r → X.PosSemidef →
      (∃ M : ℝ, ∀ Y : Matrix N N ℂ, Y.PosSemidef →
        (∀ i : ι, hermTraceInner (A i) Y = hermTraceInner (A i) X) →
          hermTraceInner A₀ Y ≤ M) →
      ∃ X' : Matrix N N ℂ, X'.PosSemidef ∧ X'.rank ≤ X.rank ∧
        X'.rank ^ 2 ≤ Fintype.card ι ∧
        (∀ i : ι, hermTraceInner (A i) X' = hermTraceInner (A i) X) ∧
        hermTraceInner A₀ X ≤ hermTraceInner A₀ X' from
    h X.rank X (le_refl _) hX hBdd
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro X hr hX hBddX
    by_cases hsq : X.rank ^ 2 ≤ Fintype.card ι
    · exact ⟨X, hX, le_refl _, hsq, fun _ ↦ rfl, le_refl _⟩
    · have hgt : Fintype.card ι < X.rank ^ 2 := Nat.lt_of_not_le hsq
      obtain ⟨X₁, hX₁, hr₁, heq₁, h₀₁⟩ := rank_reduction_step hX hgt hBddX
      have hBddX₁ : ∃ M : ℝ, ∀ Y : Matrix N N ℂ, Y.PosSemidef →
          (∀ i : ι, hermTraceInner (A i) Y = hermTraceInner (A i) X₁) →
            hermTraceInner A₀ Y ≤ M := by
        obtain ⟨M, hM⟩ := hBddX
        exact ⟨M, fun Y hY hYe ↦ hM Y hY fun i ↦ (hYe i).trans (heq₁ i)⟩
      obtain ⟨X', hX', hr', hsq', heq', h₀'⟩ :=
        ih X₁.rank (lt_of_lt_of_le hr₁ hr) X₁ (le_refl _) hX₁ hBddX₁
      exact ⟨X', hX', hr'.trans hr₁.le, hsq', fun i ↦ (heq' i).trans (heq₁ i), h₀₁.trans h₀'⟩

/-- **Complex Hermitian positive semidefinite rank-1 reduction**: when `Fintype.card ι ≤ 3` and
`hermTraceInner A₀ Y` is bounded above over all positive semidefinite `Y` matching `X` on
`hermTraceInner (A i)` for all `i : ι`, there exists `z : N → ℂ` whose rank-1 outer product
`vecMulVec z (star z)` preserves every trace functional `hermTraceInner (A i)` and achieves at
least `hermTraceInner A₀ X`. -/
theorem exists_vecMulVec_of_hermTraceInner_bddAbove {N ι : Type*} [Fintype N] [Fintype ι]
    {A₀ : Matrix N N ℂ} {A : ι → Matrix N N ℂ} {X : Matrix N N ℂ}
    (hι : Fintype.card ι ≤ 3) (hX : X.PosSemidef)
    (hBdd : ∃ M : ℝ, ∀ Y : Matrix N N ℂ, Y.PosSemidef →
      (∀ i : ι, hermTraceInner (A i) Y = hermTraceInner (A i) X) →
        hermTraceInner A₀ Y ≤ M) :
    ∃ z : N → ℂ,
      (∀ i : ι, hermTraceInner (A i) (Matrix.vecMulVec z (star z)) =
        hermTraceInner (A i) X) ∧
      hermTraceInner A₀ X ≤ hermTraceInner A₀ (Matrix.vecMulVec z (star z)) := by
  obtain ⟨X', hX', -, hsq, heq, h₀⟩ :=
    exists_posSemidef_rank_sq_le_of_hermTraceInner_bddAbove hX hBdd
  have hrk : X'.rank ≤ 1 := by
    have hsq3 : X'.rank ^ 2 ≤ 3 := hsq.trans hι
    nlinarith
  obtain ⟨z, rfl⟩ := hX'.exists_vecMulVec_self_star_of_rank_le_one hrk
  exact ⟨z, heq, h₀⟩

/-- Maximizer specialization of
`PaperLib.Optimization.Conic.exists_vecMulVec_of_hermTraceInner_bddAbove`. -/
theorem exists_vecMulVec_of_isMax_hermTraceInner {N ι : Type*} [Fintype N] [Fintype ι]
    {A₀ : Matrix N N ℂ} {A : ι → Matrix N N ℂ} {X : Matrix N N ℂ}
    (hι : Fintype.card ι ≤ 3) (hX : X.PosSemidef)
    (hmax : ∀ Y : Matrix N N ℂ, Y.PosSemidef →
      (∀ i : ι, hermTraceInner (A i) Y = hermTraceInner (A i) X) →
        hermTraceInner A₀ Y ≤ hermTraceInner A₀ X) :
    ∃ z : N → ℂ,
      (∀ i : ι, hermTraceInner (A i) (Matrix.vecMulVec z (star z)) =
        hermTraceInner (A i) X) ∧
      hermTraceInner A₀ X ≤ hermTraceInner A₀ (Matrix.vecMulVec z (star z)) :=
  exists_vecMulVec_of_hermTraceInner_bddAbove hι hX ⟨hermTraceInner A₀ X, hmax⟩

end RankOneReduction

/-! ### Four-Constraint Sharpness on `Fin 2` -/

section Sharpness

/-- Sharpness of the three-constraint threshold on `Matrix (Fin 2) (Fin 2) ℂ`: there exist four
Hermitian Pauli-identity matrices `A₁, A₂, A₃, A₄` and a rank-2 positive semidefinite matrix `X`
satisfying `hermTraceInner A₁ X = 0`, `hermTraceInner A₂ X = 0`, `hermTraceInner A₃ X = 0`, and
`hermTraceInner A₄ X = 1`, while no rank-1 outer product `vecMulVec z (star z)` satisfies all four
trace equalities. -/
theorem exists_four_hermTraceInner_no_vecMulVec_fin_two :
    ∃ A₁ A₂ A₃ A₄ X : Matrix (Fin 2) (Fin 2) ℂ,
      A₁.IsHermitian ∧ A₂.IsHermitian ∧ A₃.IsHermitian ∧ A₄.IsHermitian ∧ X.PosSemidef ∧
      hermTraceInner A₁ X = 0 ∧ hermTraceInner A₂ X = 0 ∧ hermTraceInner A₃ X = 0 ∧
      hermTraceInner A₄ X = 1 ∧
      ¬ ∃ z : Fin 2 → ℂ,
        hermTraceInner A₁ (Matrix.vecMulVec z (star z)) = 0 ∧
        hermTraceInner A₂ (Matrix.vecMulVec z (star z)) = 0 ∧
        hermTraceInner A₃ (Matrix.vecMulVec z (star z)) = 0 ∧
        hermTraceInner A₄ (Matrix.vecMulVec z (star z)) = 1 := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  let A₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  let A₃ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]
  let A₄ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let X : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • 1
  refine ⟨A₁, A₂, A₃, A₄, X,
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; fin_cases i <;> simp),
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, Matrix.conjTranspose_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A₃, Matrix.conjTranspose_apply],
    Matrix.isHermitian_one,
    Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    by simp [hermTraceInner_def, Matrix.trace, Fin.sum_univ_two, A₁, X],
    by simp [hermTraceInner_def, Matrix.trace, Fin.sum_univ_two, A₂, X],
    by simp [hermTraceInner_def, Matrix.trace, Fin.sum_univ_two, A₃, X],
    by simp [hermTraceInner_def, Matrix.trace, A₄, X], ?_⟩
  rintro ⟨z, hz₁, hz₂, hz₃, hz₄⟩
  simp only [hermTraceInner_vecMulVec_self_star_right, dotProduct, Pi.star_apply, RCLike.star_def,
    mulVec, Fin.sum_univ_two, Fin.isValue, diagonal_apply_eq, cons_val_zero, one_mul, ne_eq,
    zero_ne_one, not_false_eq_true, diagonal_apply_ne, zero_mul, add_zero, one_ne_zero,
    cons_val_one, cons_val_fin_one, neg_mul, zero_add, mul_neg, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, sub_neg_eq_add, Complex.neg_re, neg_add_rev, of_apply,
    cons_val', Complex.I_re, Complex.I_im, zero_sub, Complex.mul_im, neg_neg, one_apply_eq,
    one_apply_ne, A₁, A₂, A₃, A₄] at hz₁ hz₂ hz₃ hz₄
  have hbf : ((z 0).re * (z 0).re + (z 0).im * (z 0).im) *
      ((z 1).re * (z 1).re + (z 1).im * (z 1).im) =
      ((z 0).re * (z 1).re + (z 0).im * (z 1).im) ^ 2 +
      ((z 0).re * (z 1).im - (z 0).im * (z 1).re) ^ 2 := by ring
  nlinarith

end Sharpness

end PaperLib.Optimization.Conic
