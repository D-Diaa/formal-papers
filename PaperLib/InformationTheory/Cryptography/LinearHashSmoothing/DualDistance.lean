module

public import PaperLib.InformationTheory.Cryptography.LinearHashSmoothing.ConditionalEntropy
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix

import PaperLib.InformationTheory.Coding.SingletonBound
import PaperLib.InformationTheory.Coding.WeightShell
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Linear-Hash Smoothing and Dual Distance Criterion

This module defines the linear-hash distribution `PaperLib.InformationTheory.linearHashPMF` of a
probability mass function on `Fin n → F` under a generator matrix `G : Matrix (Fin m) (Fin n) F`,
proves uniformity invariance and uniform $r$-subset privacy from dual minimum distance / column
linear independence, establishes the random-generator dual-codeword probability and union bounds,
and provides concrete sharpness results over `ZMod 2`.

## Main declarations

* `PaperLib.InformationTheory.linearHashPMF`, `PaperLib.InformationTheory.linearHashPMF_def`,
  `PaperLib.InformationTheory.linearHashPMF_apply`: the linear-hash distribution
  $\mathcal{H}(p_X, G)$ and its explicit sum formula
  $\mathcal{H}(p_X, G)(\tilde{x}) = |F|^{-m} \sum_{k \in F^m} p_X(\tilde{x} - k G)$.
* `PaperLib.InformationTheory.linearHashPMF_uniform`: uniformity invariance
  $\mathcal{H}(U_{F^n}, G) = U_{F^n}$.
* `PaperLib.InformationTheory.no_nonzero_mem_euclideanDual_hammingNorm_le_iff`,
  `PaperLib.InformationTheory.no_nonzero_mem_euclideanDual_hammingNorm_le_iff_card_eq`:
  equivalence between dual minimum Hamming weight strictly exceeding `r` and linear independence
  of every subset of at most `r` (or exactly `r` when `r ≤ n`) columns of `G`.
* `PaperLib.InformationTheory.support_marginalPMF_uniform`: full support of coordinate-subset
  marginals of the uniform distribution on `Fin n → F`.
* `PaperLib.InformationTheory.linearHashPMF_condSlicePMF_uniform_eq_uniform`,
  `PaperLib.InformationTheory.linearHashPMF_condSlicePMF_uniform_eq_uniform_of_card_eq`,
  `PaperLib.InformationTheory.linearHashPMF_condSlicePMF_uniform_eq_uniform_of_dual`: uniform
  $r$-subset privacy $\mathcal{H}(U_{F^n \mid X_R = z}, G) = U_{F^n}$ whenever `R.card ≤ r` (or
  `R.card = r`).
* `PaperLib.InformationTheory.card_filter_mem_euclideanDual`,
  `PaperLib.InformationTheory.prob_mem_euclideanDual`: exact count $|F|^{m(n - 1)}$ and fraction
  $|F|^{-m}$ of matrices `G` whose dual code contains a given nonzero vector `x`.
* `PaperLib.InformationTheory.natCard_filter_exists_mem_euclideanDual_hammingNorm_le`,
  `PaperLib.InformationTheory.card_filter_exists_mem_euclideanDual_hammingNorm_le`,
  `PaperLib.InformationTheory.natCard_filter_not_forall_linearIndependent_col_le`,
  `PaperLib.InformationTheory.prob_not_forall_linearIndependent_col_le`: union bounds on the
  cardinality and fraction of generator matrices with dual minimum weight at most `r`
  (equivalently, failing `r`-column linear independence).
* `PaperLib.InformationTheory.forall_fin_four_zmod_two_not_two_col_linearIndependent`: concrete
  sharpness result (`m = 2, n = 4, r = 2`) over `ZMod 2`.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace PaperLib.InformationTheory

section LinearHash

/-- The linear-hash distribution $\mathcal{H}(p_X, G)$ on `Fin n → F`, defined as the law of
$X + K G$ where $X \sim p_X$ and $K \sim \mathrm{Unif}(F^m)$ are independent. -/
noncomputable def linearHashPMF {F : Type*} [Ring F] [Fintype F] {m n : ℕ}
    (pX : PMF (Fin n → F)) (G : Matrix (Fin m) (Fin n) F) : PMF (Fin n → F) :=
  pX.bind fun x ↦ (PMF.uniformFintype (Fin m → F)).map fun k ↦ x + k ᵥ* G

/-- Definitional unfolding of `linearHashPMF`. -/
theorem linearHashPMF_def {F : Type*} [Ring F] [Fintype F] {m n : ℕ}
    (pX : PMF (Fin n → F)) (G : Matrix (Fin m) (Fin n) F) :
    linearHashPMF pX G =
      pX.bind fun x ↦ (PMF.uniformFintype (Fin m → F)).map fun k ↦ x + k ᵥ* G := by
  rfl

/-- Pointwise evaluation of `linearHashPMF pX G` at `xTilde : Fin n → F`:
$\mathcal{H}(p_X, G)(\tilde{x}) = |F|^{-m} \sum_{k \in F^m} p_X(\tilde{x} - k G)$. -/
@[simp, grind =]
theorem linearHashPMF_apply {F : Type*} [Ring F] [Fintype F] {m n : ℕ}
    (pX : PMF (Fin n → F)) (G : Matrix (Fin m) (Fin n) F) (xTilde : Fin n → F) :
    linearHashPMF pX G xTilde =
      ((Fintype.card F ^ m : ℕ) : ℝ≥0∞)⁻¹ * ∑ k : Fin m → F, pX (xTilde - k ᵥ* G) := by
  classical
  rw [linearHashPMF_def, PMF.bind_apply, tsum_fintype]
  have hinner : ∀ x : Fin n → F,
      ((PMF.uniformFintype (Fin m → F)).map (fun k ↦ x + k ᵥ* G)) xTilde =
        ∑ k : Fin m → F,
          if xTilde = x + k ᵥ* G then ((Fintype.card F ^ m : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun x ↦ by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [PMF.uniformFintype_apply, Fintype.card_fin]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsingle :
      (∑ x : Fin n → F,
        pX x * if xTilde = x + k ᵥ* G then ((Fintype.card F ^ m : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        pX (xTilde - k ᵥ* G) * ((Fintype.card F ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_eq_single (xTilde - k ᵥ* G)]
    · rw [ite_eq_left (sub_add_cancel xTilde (k ᵥ* G)).symm]
    · intro x _ hx
      have hne : xTilde ≠ x + k ᵥ* G := fun h ↦ hx (eq_sub_iff_add_eq.mpr h.symm)
      rw [ite_eq_right hne, mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hsingle, mul_comm]

/-- **Uniformity invariance of linear hashing**: for any generator matrix
`G : Matrix (Fin m) (Fin n) F`, hashing the uniform distribution on `Fin n → F` yields the
uniform distribution on `Fin n → F`. -/
theorem linearHashPMF_uniform {F : Type*} [Ring F] [Fintype F] {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) F) :
    linearHashPMF (PMF.uniformFintype (Fin n → F)) G =
      PMF.uniformFintype (Fin n → F) := by
  ext xTilde
  rw [linearHashPMF_apply]
  simp only [PMF.uniformFintype_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hne : ((Fintype.card F ^ m : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero m Fintype.card_ne_zero)
  rw [ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _), one_mul]

end LinearHash

section UniformSubsetPrivacy

/-- **Dual distance and column linear independence**: the Euclidean dual of the row space of
`G : Matrix (Fin m) (Fin n) F` contains no nonzero codeword of Hamming weight at most `r` if and
only if every subset of at most `r` columns of `G` is linearly independent over `F`. -/
theorem no_nonzero_mem_euclideanDual_hammingNorm_le_iff
    {F : Type*} [Field F] [DecidableEq F] {m n r : ℕ} (G : Matrix (Fin m) (Fin n) F) :
    (∀ x ∈ G.generatedBy.euclideanDual, x ≠ 0 → r < hammingNorm x) ↔
      ∀ R : Finset (Fin n), R.card ≤ r → LinearIndependent F (fun j : R ↦ G.col j.1) := by
  have hH : TauCeti.LinearCode.IsParityCheckMatrix G.generatedBy.euclideanDual G := by
    rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy]
    exact Matrix.isParityCheckMatrix_checkedBy G
  have hneg := not_congr
    (TauCeti.LinearCode.exists_ne_zero_mem_and_hammingNorm_le_iff_finset hH r)
  push Not at hneg
  exact hneg

/-- Exact-size column independence variant of `no_nonzero_mem_euclideanDual_hammingNorm_le_iff`:
for `r ≤ n`, the Euclidean dual of the row space of `G : Matrix (Fin m) (Fin n) F` has no nonzero
codeword of Hamming weight at most `r` if and only if every `r`-element subset of columns of `G` is
linearly independent over `F`. -/
theorem no_nonzero_mem_euclideanDual_hammingNorm_le_iff_card_eq
    {F : Type*} [Field F] [DecidableEq F] {m n r : ℕ} (hr : r ≤ n)
    (G : Matrix (Fin m) (Fin n) F) :
    (∀ x ∈ G.generatedBy.euclideanDual, x ≠ 0 → r < hammingNorm x) ↔
      ∀ R : Finset (Fin n), R.card = r → LinearIndependent F (fun j : R ↦ G.col j.1) := by
  rw [no_nonzero_mem_euclideanDual_hammingNorm_le_iff]
  refine ⟨fun h R hR ↦ h R hR.le, fun h R hR ↦ ?_⟩
  have hle_univ : r ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hr
  obtain ⟨R', hRR', hR'⟩ := Finset.exists_superset_card_eq hR hle_univ
  refine (h R' hR').comp (fun j : R ↦ ⟨j.1, hRR' j.2⟩) fun j₁ j₂ hj ↦ ?_
  cases j₁
  cases j₂
  simp_all

/-- Every coordinate-subset marginal of the uniform distribution on `Fin n → F` has full support
`Set.univ`. -/
@[simp]
theorem support_marginalPMF_uniform {F : Type*} [Fintype F] [Nonempty F] {n : ℕ}
    (R : Finset (Fin n)) :
    (marginalPMF (PMF.uniformFintype (Fin n → F)) R).support = Set.univ := by
  classical
  ext z
  simp only [Set.mem_univ, iff_true]
  rw [marginalPMF_def, PMF.mem_support_map_iff]
  refine ⟨fun i ↦ if hi : i ∈ R then z ⟨i, hi⟩ else Classical.arbitrary F, ?_, ?_⟩
  · simp
  · ext ⟨i, hi⟩
    simp [hi]

private lemma card_filter_restrict_eq {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} (R : Finset (Fin n)) (z : R → A) :
    (Finset.univ.filter fun x : Fin n → A ↦ (fun i : R ↦ x i.1) = z).card =
      Fintype.card A ^ (n - R.card) := by
  let e : {x : Fin n → A // (fun i : R ↦ x i.1) = z} ≃ (↥(Rᶜ) → A) :=
    { toFun := fun x i ↦ x.1 i.1
      invFun := fun y ↦
        ⟨fun i ↦ if hi : i ∈ R then z ⟨i, hi⟩ else y ⟨i, Finset.mem_compl.mpr hi⟩,
          funext fun ⟨i, hi⟩ ↦ dite_eq_left hi⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
        by_cases hi : i ∈ R
        · simp only [dite_eq_left hi]
          exact (congrFun x.2 ⟨i, hi⟩).symm
        · simp only [dite_eq_right hi])
      right_inv := fun y ↦ funext fun ⟨i, hi⟩ ↦ dite_eq_right (Finset.mem_compl.mp hi) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin]

private lemma condSlicePMF_uniform_apply {F : Type*} [Fintype F] [Nonempty F] [DecidableEq F]
    {n : ℕ} (R : Finset (Fin n)) (z : R → F)
    (hz : z ∈ (marginalPMF (PMF.uniformFintype (Fin n → F)) R).support) (x : Fin n → F) :
    condSlicePMF (PMF.uniformFintype (Fin n → F)) R z hz x =
      if (fun i : R ↦ x i.1) = z then
        ((Fintype.card F ^ (n - R.card) : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  set u : PMF (Fin n → F) := PMF.uniformFintype (Fin n → F)
  have hmarg : marginalPMF u R z =
      ((Fintype.card F ^ (n - R.card) : ℕ) : ℝ≥0∞) *
        ((Fintype.card F ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [marginalPMF_apply_fintype]
    have hsum : (∑ x' : Fin n → F,
        @ite ℝ≥0∞ ((fun i : R ↦ x' i.1) = z) (Classical.propDecidable _) (u x') 0) =
        ∑ _x' ∈ Finset.univ.filter (fun x' : Fin n → F ↦ (fun i : R ↦ x' i.1) = z),
          ((Fintype.card F ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      by_cases hx' : (fun i : R ↦ x' i.1) = z
      · rw [ite_eq_left hx', ite_eq_left hx', PMF.uniformFintype_apply,
          Fintype.card_fun, Fintype.card_fin]
      · rw [ite_eq_right hx', ite_eq_right hx']
    rw [hsum, Finset.sum_const, card_filter_restrict_eq, nsmul_eq_mul]
  rw [condSlicePMF_apply]
  by_cases hx : (fun i : R ↦ x i.1) = z
  · rw [ite_eq_left hx, ite_eq_left hx, hmarg]
    have hu : u x = ((Fintype.card F ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
      simp [u, PMF.uniformFintype_apply]
    set b : ℝ≥0∞ := ((Fintype.card F ^ n : ℕ) : ℝ≥0∞)⁻¹
    have hb0 : b ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hbtop : b ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero n Fintype.card_ne_zero))
    rw [hu, div_eq_mul_inv, ENNReal.mul_inv (Or.inr hbtop) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm _ b⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel hb0 hbtop, one_mul]
  · rw [ite_eq_right hx, ite_eq_right hx]

private lemma linearHashPMF_condSlicePMF_uniform_eq_uniform_aux
    {F : Type*} [Field F] [Fintype F] {m n : ℕ} (G : Matrix (Fin m) (Fin n) F)
    (R : Finset (Fin n)) (hli : LinearIndependent F (fun j : R ↦ G.col j.1)) (z : R → F)
    (hz : z ∈ (marginalPMF (PMF.uniformFintype (Fin n → F)) R).support) :
    linearHashPMF (condSlicePMF (PMF.uniformFintype (Fin n → F)) R z hz) G =
      PMF.uniformFintype (Fin n → F) := by
  classical
  let A : Matrix R (Fin m) F := Matrix.of fun i s ↦ G s i.1
  let T : (Fin m → F) →ₗ[F] (R → F) := A.mulVecLin
  have hA_row : A.row = fun j : R ↦ G.col j.1 := rfl
  have hli' : LinearIndependent F A.row := hA_row ▸ hli
  have hrng_dim : Module.finrank F (LinearMap.range T) = R.card := by
    have hrank : Module.finrank F (LinearMap.range T) = A.rank := rfl
    rw [hrank, Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli', Fintype.card_coe]
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hrng_dim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hRm : R.card ≤ m := by omega
  have hker_dim : Module.finrank F (LinearMap.ker T) = m - R.card := by omega
  have hsurj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [hrng_dim, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  ext xTilde
  rw [linearHashPMF_apply]
  let w : R → F := fun i ↦ xTilde i.1 - z i
  have hcond : ∀ k : Fin m → F, ((fun i : R ↦ (xTilde - k ᵥ* G) i.1) = z) ↔ T k = w := by
    intro k
    rw [funext_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    have hTi : T k i = (k ᵥ* G) i.1 := by
      simp [T, A, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    rw [Pi.sub_apply, ← hTi]
    dsimp only [w]
    rw [sub_eq_iff_eq_add, eq_comm, add_comm, ← eq_sub_iff_add_eq]
  obtain ⟨k₀, hk₀⟩ := hsurj w
  let eKer : {k : Fin m → F // T k = w} ≃ LinearMap.ker T :=
    { toFun := fun k ↦ ⟨k.1 - k₀, by rw [LinearMap.mem_ker, map_sub, k.2, hk₀, sub_self]⟩
      invFun := fun u ↦ ⟨u.1 + k₀, by rw [map_add, LinearMap.mem_ker.mp u.2, zero_add, hk₀]⟩
      left_inv := fun k ↦ Subtype.ext (sub_add_cancel k.1 k₀)
      right_inv := fun u ↦ Subtype.ext (add_sub_cancel_right u.1 k₀) }
  have hfib_card : (Finset.univ.filter fun k : Fin m → F ↦ T k = w).card =
      Fintype.card F ^ (m - R.card) := by
    rw [← Fintype.card_subtype, Fintype.card_congr eKer, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker T), Nat.card_eq_fintype_card,
      hker_dim]
  have hsum_k : (∑ k : Fin m → F,
      condSlicePMF (PMF.uniformFintype (Fin n → F)) R z hz (xTilde - k ᵥ* G)) =
      ((Fintype.card F ^ (m - R.card) : ℕ) : ℝ≥0∞) *
        ((Fintype.card F ^ (n - R.card) : ℕ) : ℝ≥0∞)⁻¹ := by
    have hrewrite : (∑ k : Fin m → F,
        condSlicePMF (PMF.uniformFintype (Fin n → F)) R z hz (xTilde - k ᵥ* G)) =
        ∑ _k ∈ Finset.univ.filter (fun k : Fin m → F ↦ T k = w),
          ((Fintype.card F ^ (n - R.card) : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [condSlicePMF_uniform_apply]
      by_cases hk : T k = w
      · rw [ite_eq_left ((hcond k).mpr hk), ite_eq_left hk]
      · rw [ite_eq_right (mt (hcond k).mp hk), ite_eq_right hk]
    rw [hrewrite, Finset.sum_const, hfib_card, nsmul_eq_mul]
  rw [hsum_k, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin]
  have hRn : R.card ≤ n := by simpa using R.card_le_univ
  set q : ℕ := Fintype.card F
  have hqm : q ^ m = q ^ R.card * q ^ (m - R.card) := by
    rw [← pow_add, Nat.add_sub_of_le hRm]
  have hqn : q ^ n = q ^ R.card * q ^ (n - R.card) := by
    rw [← pow_add, Nat.add_sub_of_le hRn]
  have hqR_ne : ((q ^ R.card : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
  have hqmR_ne : ((q ^ (m - R.card) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
  rw [hqm, hqn, Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hqR_ne) (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.mul_inv (Or.inl hqR_ne) (Or.inl (ENNReal.natCast_ne_top _))]
  calc
    (((q ^ R.card : ℕ) : ℝ≥0∞)⁻¹ * ((q ^ (m - R.card) : ℕ) : ℝ≥0∞)⁻¹) *
        (((q ^ (m - R.card) : ℕ) : ℝ≥0∞) * ((q ^ (n - R.card) : ℕ) : ℝ≥0∞)⁻¹)
        = ((q ^ R.card : ℕ) : ℝ≥0∞)⁻¹ *
            (((q ^ (m - R.card) : ℕ) : ℝ≥0∞)⁻¹ * ((q ^ (m - R.card) : ℕ) : ℝ≥0∞)) *
            ((q ^ (n - R.card) : ℕ) : ℝ≥0∞)⁻¹ := by ring
    _ = ((q ^ R.card : ℕ) : ℝ≥0∞)⁻¹ * ((q ^ (n - R.card) : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.inv_mul_cancel hqmR_ne (ENNReal.natCast_ne_top _), mul_one]

/-- **Uniform $r$-subset privacy from column linear independence**: if every subset of at most
`r` columns of `G : Matrix (Fin m) (Fin n) F` is linearly independent over `F`, then for every
`R : Finset (Fin n)` with `R.card ≤ r` and every supported `z : R → F`, hashing the conditional
uniform slice `condSlicePMF (PMF.uniformFintype (Fin n → F)) R z hz` yields
`PMF.uniformFintype (Fin n → F)`. -/
theorem linearHashPMF_condSlicePMF_uniform_eq_uniform
    {F : Type*} [Field F] [Fintype F] {m n r : ℕ} (G : Matrix (Fin m) (Fin n) F)
    (hCol : ∀ R : Finset (Fin n), R.card ≤ r → LinearIndependent F (fun j : R ↦ G.col j.1))
    (R : Finset (Fin n)) (hR : R.card ≤ r) (z : R → F)
    (hz : z ∈ (marginalPMF (PMF.uniformFintype (Fin n → F)) R).support) :
    linearHashPMF (condSlicePMF (PMF.uniformFintype (Fin n → F)) R z hz) G =
      PMF.uniformFintype (Fin n → F) :=
  linearHashPMF_condSlicePMF_uniform_eq_uniform_aux G R (hCol R hR) z hz

/-- Exact-size variant of `linearHashPMF_condSlicePMF_uniform_eq_uniform`: if every `r`-element
subset of columns of `G : Matrix (Fin m) (Fin n) F` is linearly independent over `F`, then for
every `R : Finset (Fin n)` with `R.card = r` and every supported `z : R → F`, hashing the
conditional uniform slice `condSlicePMF (PMF.uniformFintype (Fin n → F)) R z hz` yields
`PMF.uniformFintype (Fin n → F)`. -/
theorem linearHashPMF_condSlicePMF_uniform_eq_uniform_of_card_eq
    {F : Type*} [Field F] [Fintype F] {m n r : ℕ} (G : Matrix (Fin m) (Fin n) F)
    (hCol : ∀ R : Finset (Fin n), R.card = r → LinearIndependent F (fun j : R ↦ G.col j.1))
    (R : Finset (Fin n)) (hR : R.card = r) (z : R → F)
    (hz : z ∈ (marginalPMF (PMF.uniformFintype (Fin n → F)) R).support) :
    linearHashPMF (condSlicePMF (PMF.uniformFintype (Fin n → F)) R z hz) G =
      PMF.uniformFintype (Fin n → F) :=
  linearHashPMF_condSlicePMF_uniform_eq_uniform_aux G R (hCol R hR) z hz

/-- **Uniform $r$-subset privacy from dual distance**: if the Euclidean dual of the row space of
`G : Matrix (Fin m) (Fin n) F` contains no nonzero codeword of Hamming weight at most `r`, then for
every `R : Finset (Fin n)` with `R.card ≤ r` and every supported `z : R → F`, hashing the
conditional uniform slice `condSlicePMF (PMF.uniformFintype (Fin n → F)) R z hz` yields
`PMF.uniformFintype (Fin n → F)`. -/
theorem linearHashPMF_condSlicePMF_uniform_eq_uniform_of_dual
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m n r : ℕ}
    (G : Matrix (Fin m) (Fin n) F)
    (hDual : ∀ x ∈ G.generatedBy.euclideanDual, x ≠ 0 → r < hammingNorm x)
    (R : Finset (Fin n)) (hR : R.card ≤ r) (z : R → F)
    (hz : z ∈ (marginalPMF (PMF.uniformFintype (Fin n → F)) R).support) :
    linearHashPMF (condSlicePMF (PMF.uniformFintype (Fin n → F)) R z hz) G =
      PMF.uniformFintype (Fin n → F) :=
  linearHashPMF_condSlicePMF_uniform_eq_uniform G
    ((no_nonzero_mem_euclideanDual_hammingNorm_le_iff G).mp hDual) R hR z hz

end UniformSubsetPrivacy

section DualTailBound

private lemma mem_euclideanDual_generatedBy_iff {F : Type*} [Field F] {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) F) (x : Fin n → F) :
    x ∈ G.generatedBy.euclideanDual ↔ ∀ i : Fin m, ∑ j : Fin n, G i j * x j = 0 := by
  rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff, funext_iff]
  simp [Matrix.mulVec, dotProduct]

private lemma card_matrix_fin {F : Type*} [Fintype F] (m n : ℕ) :
    Fintype.card (Matrix (Fin m) (Fin n) F) = Fintype.card F ^ (m * n) := by
  let e : Matrix (Fin m) (Fin n) F ≃ (Fin m → Fin n → F) := Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

/-- For any nonzero vector `x : Fin n → F`, the number of `m × n` matrices `G` over `F` whose row
space is orthogonal to `x` is `|F| ^ (m * (n - 1))`. -/
theorem card_filter_mem_euclideanDual {F : Type*} [Field F] [Fintype F]
    {m n : ℕ} {x : Fin n → F} (hx : x ≠ 0) :
    (@Finset.filter (Matrix (Fin m) (Fin n) F)
      (fun G ↦ x ∈ G.generatedBy.euclideanDual) (Classical.decPred _) Finset.univ).card =
      Fintype.card F ^ (m * (n - 1)) := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  let ι' := {j : Fin n // j ≠ j₀}
  have hcard_ι' : Fintype.card ι' = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  trans (Finset.univ : Finset (Matrix (Fin m) ι' F)).card
  · refine Finset.card_bij
      (s := (@Finset.filter (Matrix (Fin m) (Fin n) F)
        (fun G ↦ x ∈ G.generatedBy.euclideanDual) (Classical.decPred _) Finset.univ))
      (t := (Finset.univ : Finset (Matrix (Fin m) ι' F)))
      (fun G _ ↦ Matrix.of fun i j ↦ G i j.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro G₁ hG₁ G₂ hG₂ h
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hG₁ hG₂
      simp only [Finset.mem_univ, true_and, mem_euclideanDual_generatedBy_iff] at hG₁ hG₂
      ext i j
      by_cases hj : j = j₀
      · rw [hj]
        have h1 := hG₁ i
        have h2 := hG₂ i
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ G₁ i k * x k) (Finset.mem_univ j₀)] at h1
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ G₂ i k * x k) (Finset.mem_univ j₀)] at h2
        have hsum_eq : (∑ k ∈ Finset.univ.erase j₀, G₁ i k * x k) =
            ∑ k ∈ Finset.univ.erase j₀, G₂ i k * x k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk' : k ≠ j₀ := (Finset.mem_erase.mp hk).1
            have hentry : G₁ i k = G₂ i k := by simpa using congrFun (congrFun h i) ⟨k, hk'⟩
            rw [hentry]
        rw [hsum_eq] at h1
        exact mul_right_cancel₀ hj₀ (add_right_cancel (h1.trans h2.symm))
      · have hij := congrFun (congrFun h i) ⟨j, hj⟩
        simpa using hij
    · intro H _
      let G : Matrix (Fin m) (Fin n) F := Matrix.of fun i j ↦
        if h : j = j₀ then -(∑ k : ι', H i k * x k.1) * (x j₀)⁻¹ else H i ⟨j, h⟩
      refine ⟨G, ?_, ?_⟩
      · rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        simp only [Finset.mem_univ, true_and, mem_euclideanDual_generatedBy_iff]
        intro i
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ G i j * x j) (Finset.mem_univ j₀)]
        have hj₀_val : G i j₀ * x j₀ = -(∑ k : ι', H i k * x k.1) := by
          dsimp only [G]
          rw [Matrix.of_apply, dite_eq_left rfl, mul_assoc, inv_mul_cancel₀ hj₀, mul_one]
        have hrest : (∑ j ∈ Finset.univ.erase j₀, G i j * x j) = ∑ k : ι', H i k * x k.1 := by
          refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : ι'))
            (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro j₁ _ j₂ _ h
            exact Subtype.ext_iff.mp h
          · intro k _
            exact ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩
          · intro j hj
            have hj' : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            simp [G, hj']
        rw [hj₀_val, hrest, neg_add_cancel]
      · ext i j
        simp [G, j.2]
  · let e : Matrix (Fin m) ι' F ≃ (Fin m → ι' → F) := Equiv.refl _
    rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, hcard_ι', ← pow_mul, mul_comm]

/-- For any nonzero vector `x : Fin n → F`, the fraction of `m × n` matrices `G` over `F` with
`x ∈ G.generatedBy.euclideanDual` equals `|F| ^ (-m)`. -/
theorem prob_mem_euclideanDual {F : Type*} [Field F] [Fintype F]
    {m n : ℕ} {x : Fin n → F} (hx : x ≠ 0) :
    ((@Finset.filter (Matrix (Fin m) (Fin n) F)
        (fun G ↦ x ∈ G.generatedBy.euclideanDual) (Classical.decPred _) Finset.univ).card : ℝ) /
      (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ) =
      ((Fintype.card F : ℝ) ^ m)⁻¹ := by
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn
    exact hx (Subsingleton.elim x 0)
  rw [card_filter_mem_euclideanDual hx, card_matrix_fin]
  have hmn : m * n = m * (n - 1) + m := by
    calc
      m * n = m * (n - 1 + 1) := by rw [Nat.sub_add_cancel hn_pos]
      _ = m * (n - 1) + m := by rw [mul_add, mul_one]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  rw [hmn, pow_add, div_mul_cancel_left₀ (pow_ne_zero _ hq_ne)]

/-- Cardinality union bound: the number of `m × n` matrices `G` over `F` whose dual code contains
a nonzero codeword of Hamming weight at most `r` is at most
`|F| ^ (m * (n - 1)) * ∑ i ∈ Finset.Icc 1 r, n.choose i * (|F| - 1) ^ i`. -/
theorem natCard_filter_exists_mem_euclideanDual_hammingNorm_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (m n r : ℕ) :
    (@Finset.filter (Matrix (Fin m) (Fin n) F)
      (fun G ↦ ∃ x ∈ G.generatedBy.euclideanDual, x ≠ 0 ∧ hammingNorm x ≤ r)
      (Classical.decPred _) Finset.univ).card ≤
      Fintype.card F ^ (m * (n - 1)) *
        ∑ i ∈ Finset.Icc 1 r, n.choose i * (Fintype.card F - 1) ^ i := by
  let W : Finset (Fin n → F) := (Finset.Icc 1 r).biUnion (TauCeti.weightShell (Fin n) F)
  have hW_mem : ∀ x : Fin n → F, x ∈ W ↔ x ≠ 0 ∧ hammingNorm x ≤ r := by
    intro x
    simp only [W, Finset.mem_biUnion, Finset.mem_Icc, TauCeti.mem_weightShell]
    constructor
    · rintro ⟨i, ⟨hi1, hir⟩, rfl⟩
      exact ⟨hammingNorm_pos_iff.mp hi1, hir⟩
    · rintro ⟨hx0, hxr⟩
      exact ⟨hammingNorm x, ⟨hammingNorm_pos_iff.mpr hx0, hxr⟩, rfl⟩
  have hW_card : W.card = ∑ i ∈ Finset.Icc 1 r, n.choose i * (Fintype.card F - 1) ^ i := by
    rw [Finset.card_biUnion (TauCeti.pairwiseDisjoint_weightShell (Fin n) F _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.card_weightShell, Fintype.card_fin]
  have hsub : (@Finset.filter (Matrix (Fin m) (Fin n) F)
      (fun G ↦ ∃ x ∈ G.generatedBy.euclideanDual, x ≠ 0 ∧ hammingNorm x ≤ r)
      (Classical.decPred _) Finset.univ) ⊆
      W.biUnion fun x ↦ @Finset.filter (Matrix (Fin m) (Fin n) F)
        (fun G ↦ x ∈ G.generatedBy.euclideanDual) (Classical.decPred _) Finset.univ := by
    intro G hG
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hG
    obtain ⟨x, hxG, hx0, hxr⟩ := hG.2
    exact Finset.mem_biUnion.mpr ⟨x, (hW_mem x).mpr ⟨hx0, hxr⟩,
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ G, hxG⟩⟩
  calc
    (@Finset.filter (Matrix (Fin m) (Fin n) F)
        (fun G ↦ ∃ x ∈ G.generatedBy.euclideanDual, x ≠ 0 ∧ hammingNorm x ≤ r)
        (Classical.decPred _) Finset.univ).card
        ≤ (W.biUnion fun x ↦ @Finset.filter (Matrix (Fin m) (Fin n) F)
            (fun G ↦ x ∈ G.generatedBy.euclideanDual)
            (Classical.decPred _) Finset.univ).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ W, (@Finset.filter (Matrix (Fin m) (Fin n) F)
          (fun G ↦ x ∈ G.generatedBy.euclideanDual)
          (Classical.decPred _) Finset.univ).card := Finset.card_biUnion_le
    _ = ∑ _x ∈ W, Fintype.card F ^ (m * (n - 1)) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          exact card_filter_mem_euclideanDual ((hW_mem x).mp hx).1
    _ = Fintype.card F ^ (m * (n - 1)) *
          ∑ i ∈ Finset.Icc 1 r, n.choose i * (Fintype.card F - 1) ^ i := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, hW_card]

/-- **Union bound on dual minimum distance**: the fraction of `m × n` matrices `G` over `F` whose
dual code contains a nonzero codeword of Hamming weight at most `r` is at most
$|F|^{-m} \sum_{i=1}^r \binom{n}{i} (|F| - 1)^i$. -/
theorem card_filter_exists_mem_euclideanDual_hammingNorm_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (m n r : ℕ) :
    ((@Finset.filter (Matrix (Fin m) (Fin n) F)
        (fun G ↦ ∃ x ∈ G.generatedBy.euclideanDual, x ≠ 0 ∧ hammingNorm x ≤ r)
        (Classical.decPred _) Finset.univ).card : ℝ) /
      (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ) ≤
      ((Fintype.card F : ℝ) ^ m)⁻¹ *
        ∑ i ∈ Finset.Icc 1 r, (n.choose i : ℝ) * ((Fintype.card F : ℝ) - 1) ^ i := by
  by_cases hn : n = 0
  · subst hn
    have hzero : (@Finset.filter (Matrix (Fin m) (Fin 0) F)
        (fun G ↦ ∃ x ∈ G.generatedBy.euclideanDual, x ≠ 0 ∧ hammingNorm x ≤ r)
        (Classical.decPred _) Finset.univ).card = 0 := by
      rw [Finset.card_eq_zero, @Finset.filter_eq_empty_iff _ _ (Classical.decPred _)]
      rintro G _ ⟨x, _, hx0, _⟩
      exact hx0 (Subsingleton.elim x 0)
    have hsum0 : (∑ i ∈ Finset.Icc 1 r,
        ((0 : ℕ).choose i : ℝ) * ((Fintype.card F : ℝ) - 1) ^ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [Nat.choose_eq_zero_of_lt hi1, Nat.cast_zero, zero_mul]
    rw [hzero, Nat.cast_zero, zero_div, hsum0, mul_zero]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hcast : ((@Finset.filter (Matrix (Fin m) (Fin n) F)
        (fun G ↦ ∃ x ∈ G.generatedBy.euclideanDual, x ≠ 0 ∧ hammingNorm x ≤ r)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
        (Fintype.card F : ℝ) ^ (m * (n - 1)) *
          ∑ i ∈ Finset.Icc 1 r, (n.choose i : ℝ) * ((Fintype.card F : ℝ) - 1) ^ i := by
      have h := (Nat.cast_le (α := ℝ)).mpr
        (natCard_filter_exists_mem_euclideanDual_hammingNorm_le (F := F) m n r)
      push_cast [Nat.cast_sub Fintype.card_pos] at h
      exact h
    rw [card_matrix_fin]
    have hmn : m * n = m * (n - 1) + m := by
      calc
        m * n = m * (n - 1 + 1) := by rw [Nat.sub_add_cancel hn_pos]
        _ = m * (n - 1) + m := by rw [mul_add, mul_one]
    set q : ℝ := (Fintype.card F : ℝ)
    have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
    have hdenom_pos : 0 < ((Fintype.card F ^ (m * n) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos Fintype.card_pos _)
    rw [div_le_iff₀ hdenom_pos]
    push_cast
    calc
      ((@Finset.filter (Matrix (Fin m) (Fin n) F)
          (fun G ↦ ∃ x ∈ G.generatedBy.euclideanDual, x ≠ 0 ∧ hammingNorm x ≤ r)
          (Classical.decPred _) Finset.univ).card : ℝ)
          ≤ q ^ (m * (n - 1)) *
              ∑ i ∈ Finset.Icc 1 r, (n.choose i : ℝ) * (q - 1) ^ i := hcast
      _ = (q ^ (m * (n - 1)) * (q ^ m * (q ^ m)⁻¹)) *
            ∑ i ∈ Finset.Icc 1 r, (n.choose i : ℝ) * (q - 1) ^ i := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hq_pos.ne'), mul_one]
      _ = ((q ^ m)⁻¹ * ∑ i ∈ Finset.Icc 1 r, (n.choose i : ℝ) * (q - 1) ^ i) *
            (q ^ (m * (n - 1)) * q ^ m) := by ring
      _ = ((q ^ m)⁻¹ * ∑ i ∈ Finset.Icc 1 r, (n.choose i : ℝ) * (q - 1) ^ i) *
            q ^ (m * n) := by rw [← pow_add, ← hmn]

private lemma filter_not_forall_linearIndependent_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (m n r : ℕ) :
    (@Finset.filter (Matrix (Fin m) (Fin n) F)
      (fun G ↦ ¬ ∀ R : Finset (Fin n), R.card ≤ r → LinearIndependent F (fun j : R ↦ G.col j.1))
      (Classical.decPred _) Finset.univ) =
      @Finset.filter (Matrix (Fin m) (Fin n) F)
        (fun G ↦ ∃ x ∈ G.generatedBy.euclideanDual, x ≠ 0 ∧ hammingNorm x ≤ r)
        (Classical.decPred _) Finset.univ := by
  ext G
  simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]
  rw [← not_iff_not]
  push Not
  exact (no_nonzero_mem_euclideanDual_hammingNorm_le_iff G (r := r)).symm

/-- Cardinality union bound for column dependence: the number of `m × n` matrices `G` over `F`
failing `r`-column linear independence is at most
`|F| ^ (m * (n - 1)) * ∑ i ∈ Finset.Icc 1 r, n.choose i * (|F| - 1) ^ i`. -/
theorem natCard_filter_not_forall_linearIndependent_col_le
    {F : Type*} [Field F] [Fintype F] (m n r : ℕ) :
    (@Finset.filter (Matrix (Fin m) (Fin n) F)
      (fun G ↦ ¬ ∀ R : Finset (Fin n), R.card ≤ r → LinearIndependent F (fun j : R ↦ G.col j.1))
      (Classical.decPred _) Finset.univ).card ≤
      Fintype.card F ^ (m * (n - 1)) *
        ∑ i ∈ Finset.Icc 1 r, n.choose i * (Fintype.card F - 1) ^ i := by
  classical
  rw [filter_not_forall_linearIndependent_eq]
  exact natCard_filter_exists_mem_euclideanDual_hammingNorm_le m n r

/-- Probability union bound for column dependence: the fraction of `m × n` matrices `G` over `F`
failing `r`-column linear independence is at most
$|F|^{-m} \sum_{i=1}^r \binom{n}{i} (|F| - 1)^i$. -/
theorem prob_not_forall_linearIndependent_col_le
    {F : Type*} [Field F] [Fintype F] (m n r : ℕ) :
    ((@Finset.filter (Matrix (Fin m) (Fin n) F)
        (fun G ↦ ¬ ∀ R : Finset (Fin n), R.card ≤ r →
          LinearIndependent F (fun j : R ↦ G.col j.1))
        (Classical.decPred _) Finset.univ).card : ℝ) /
      (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ) ≤
      ((Fintype.card F : ℝ) ^ m)⁻¹ *
        ∑ i ∈ Finset.Icc 1 r, (n.choose i : ℝ) * ((Fintype.card F : ℝ) - 1) ^ i := by
  classical
  rw [filter_not_forall_linearIndependent_eq]
  exact card_filter_exists_mem_euclideanDual_hammingNorm_le m n r

end DualTailBound

section Witnesses

/-- **Positive witness (`m = 2, n = 4, r = 1` over `ZMod 2`)**: exhibits a `2 × 4` binary
generator matrix `G` with all columns nonzero, verifying that every `≤ 1`-column subset is linearly
independent, every nonzero codeword in `G.generatedBy.euclideanDual` has Hamming weight `> 1`, and
hashing the conditional uniform distribution given coordinate `0` yields the uniform distribution on
`Fin 4 → ZMod 2`. -/
private theorem exists_fin_four_zmod_two_lhs_dual_witness :
    ∃ G : Matrix (Fin 2) (Fin 4) (ZMod 2),
      (∀ R : Finset (Fin 4), R.card ≤ 1 →
        LinearIndependent (ZMod 2) (fun j : R ↦ G.col j.1)) ∧
      (∀ x ∈ G.generatedBy.euclideanDual, x ≠ 0 → 1 < hammingNorm x) ∧
      (∀ (z : ({0} : Finset (Fin 4)) → ZMod 2)
        (hz : z ∈ (marginalPMF (PMF.uniformFintype (Fin 4 → ZMod 2)) {0}).support),
        linearHashPMF
          (condSlicePMF (PMF.uniformFintype (Fin 4 → ZMod 2)) {0} z hz) G =
          PMF.uniformFintype (Fin 4 → ZMod 2)) := by
  let G : Matrix (Fin 2) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then 0 else 1
  have hcol_ne : ∀ j : Fin 4, G.col j ≠ 0 := by
    intro j hj
    fin_cases j
    · have h0 := congrFun hj 0; revert h0; decide
    · have h1 := congrFun hj 1; revert h1; decide
    · have h0 := congrFun hj 0; revert h0; decide
    · have h0 := congrFun hj 0; revert h0; decide
  have hCol : ∀ R : Finset (Fin 4), R.card ≤ 1 →
      LinearIndependent (ZMod 2) (fun j : R ↦ G.col j.1) := by
    intro R hR
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hR with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      exact linearIndependent_empty_type
    · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Fintype.linearIndependent_iff]
      intro c hc ⟨j, hj⟩
      obtain rfl := Finset.mem_singleton.mp hj
      simp only [Finset.univ_unique, Finset.default_singleton, Finset.sum_singleton,
        smul_eq_zero] at hc
      exact hc.resolve_right (hcol_ne _)
  refine ⟨G, hCol, (no_nonzero_mem_euclideanDual_hammingNorm_le_iff G).mpr hCol, fun z hz ↦ ?_⟩
  exact linearHashPMF_condSlicePMF_uniform_eq_uniform G hCol {0} (by decide) z hz

/-- **Sharpness witness (`m = 2, n = 4, r = 2` over `ZMod 2`)**: no `2 × 4` matrix over `ZMod 2`
has all `≤ 2`-column subsets linearly independent, and every `2 × 4` matrix over `ZMod 2` has a
nonzero dual codeword of Hamming weight at most `2`. -/
theorem forall_fin_four_zmod_two_not_two_col_linearIndependent
    (G : Matrix (Fin 2) (Fin 4) (ZMod 2)) :
    (¬ ∀ R : Finset (Fin 4), R.card ≤ 2 →
      LinearIndependent (ZMod 2) (fun j : R ↦ G.col j.1)) ∧
    (∃ x ∈ G.generatedBy.euclideanDual, x ≠ 0 ∧ hammingNorm x ≤ 2) := by
  have hnot : ¬ ∀ R : Finset (Fin 4), R.card ≤ 2 →
      LinearIndependent (ZMod 2) (fun j : R ↦ G.col j.1) := by
    intro h
    have hnz : ∀ j : Fin 4, G.col j ≠ 0 := fun j ↦
      (h {j} (by simp)).ne_zero ⟨j, Finset.mem_singleton_self j⟩
    let V := {v : Fin 2 → ZMod 2 // v ≠ 0}
    have hcard : Fintype.card V < Fintype.card (Fin 4) := by decide
    obtain ⟨j₁, j₂, hjne, hcol_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin 4 ↦ (⟨G.col j, hnz j⟩ : V)) hcard
    have hcol : G.col j₁ = G.col j₂ := Subtype.ext_iff.mp hcol_eq
    have hli2 := h {j₁, j₂} (Finset.card_le_two)
    rw [Fintype.linearIndependent_iff] at hli2
    have hsum : ∑ j : ({j₁, j₂} : Finset (Fin 4)), (1 : ZMod 2) • G.col j.1 = 0 := by
      rw [Finset.sum_coe_sort ({j₁, j₂} : Finset (Fin 4)) (fun j ↦ (1 : ZMod 2) • G.col j),
        Finset.sum_pair hjne, one_smul, one_smul, ← hcol, ← two_smul (ZMod 2),
        show (2 : ZMod 2) = 0 by decide, zero_smul]
    have h10 : (1 : ZMod 2) = 0 := hli2 (fun _ ↦ 1) hsum ⟨j₁, Finset.mem_insert_self j₁ _⟩
    exact one_ne_zero h10
  have hdual : ¬ ∀ x ∈ G.generatedBy.euclideanDual, x ≠ 0 → 2 < hammingNorm x :=
    (not_congr (no_nonzero_mem_euclideanDual_hammingNorm_le_iff G (r := 2))).mpr hnot
  push Not at hdual
  exact ⟨hnot, hdual⟩

end Witnesses

end PaperLib.InformationTheory
