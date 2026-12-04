module

public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.NormedField

import PaperLib.LinearAlgebra.Determinant.Compound
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Uniformizer

/-!
# Nonarchimedean Singular Values, Eigenvalue Moduli, and Benoist Limit Formula

This file develops nonarchimedean Cartan/Smith singular values, canonical eigenvalue moduli over
`AlgebraicClosure K`, proximality/biproximality predicates, and the nonarchimedean Benoist
eigenvalue-limit formula for square matrices over a nonarchimedean local field `K`.

## Main declarations

* **Cartan decomposition & minor norms**: `Matrix.exists_cartan_decomposition`,
  `Matrix.maxMinorNorm`, `Matrix.maxMinorNorm_def`, `Matrix.maxMinorNorm_nonneg`,
  `Matrix.maxMinorNorm_zero`, `Matrix.maxMinorNorm_eq_norm_compound`, `Matrix.maxMinorNorm_mul_le`,
  `Matrix.maxMinorNorm_mul_left_unit`, `Matrix.maxMinorNorm_mul_right_unit`.
* **Nonarchimedean singular values**: `Matrix.nonarchSingularValues`,
  `Matrix.nonarchSingularValues_def`, `Matrix.nonarchSingularValues_nonneg`,
  `Matrix.nonarchSingularValues_antitone`, `Matrix.prod_nonarchSingularValues_take_eq_maxMinorNorm`,
  `Matrix.nonarchSingularValues_eq_of_cartan`, `Matrix.nonarchSingularValues_pos_of_isUnit`,
  `Matrix.nonarchSingularValues_zero_eq_norm`, `Matrix.prod_nonarchSingularValues_eq_norm_det`,
  `Matrix.nonarchSingularValues_inv`, `Matrix.nonarchSingularValues_last_inv_eq_norm_inv`,
  `Matrix.nonarchSingularValues_diagonal`, `Matrix.nonarchSingularValues_diagonal_of_antitone`.
* **Eigenvalue moduli & proximality**: `Matrix.nonarchEigenModuliMultiset`,
  `Matrix.nonarchEigenModuli`, `Matrix.nonarchEigenModuli_def`, `Matrix.nonarchEigenModuli_nonneg`,
  `Matrix.nonarchEigenModuli_antitone`, `Matrix.nonarchEigenModuli_conj`,
  `Matrix.nonarchEigenModuli_diagonal`, `Matrix.nonarchEigenModuli_diagonal_of_antitone`,
  `Matrix.prod_nonarchEigenModuli_eq_norm_det`, `Matrix.nonarchEigenModuli_pos_of_isUnit`,
  `Matrix.nonarchEigenModuli_pow`, `Matrix.nonarchEigenModuli_inv`,
  `Matrix.IsNonarchProximal`, `Matrix.IsNonarchBiproximal`.
* **Benoist limit formula & `ℚ_[2]` witnesses**: `Matrix.tendsto_maxMinorNorm_pow_root`,
  `Matrix.tendsto_nonarchSingularValues_pow_root`,
  `Matrix.isNonarchProximal_of_exp_singularValue_gap`,
  `Matrix.exists_isNonarchBiproximal_padicTwo`,
  `Matrix.not_isNonarchProximal_padicTwo_one`,
  `Matrix.exists_isNonarchProximal_not_biproximal_padicTwo`.
-/

@[expose] public section
noncomputable section

open Finset Filter ValuativeRel IsNonarchimedeanLocalField
open scoped Matrix.Norms.Elementwise NNReal Topology

namespace Matrix

/-! ### Ultrametric matrix norms, permutations, and antitone helpers -/

section Helpers

private lemma norm_sum_le_of_forall_le {F ι : Type*} [NormedField F] [IsUltrametricDist F]
    (s : Finset ι) (f : ι → F) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_mul_le_of_isUltrametricDist {F l m n : Type*} [NormedField F]
    [IsUltrametricDist F] [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m F) (B : Matrix m n F) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  (Matrix.norm_le_iff (mul_nonneg (norm_nonneg A) (norm_nonneg B))).mpr fun i j ↦ by
    rw [Matrix.mul_apply]
    refine norm_sum_le_of_forall_le Finset.univ (fun k ↦ A i k * B k j)
      (mul_nonneg (norm_nonneg A) (norm_nonneg B)) fun k _ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
      (norm_nonneg _) (norm_nonneg _)

private lemma norm_pow_le_of_isUltrametricDist {F m : Type*} [NormedField F]
    [IsUltrametricDist F] [Fintype m] [DecidableEq m]
    (A : Matrix m m F) {p : ℕ} (hp : 1 ≤ p) : ‖A ^ p‖ ≤ ‖A‖ ^ p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le_of_isUltrametricDist (A ^ (r + 1)) A).trans
      (mul_le_mul_of_nonneg_right (ih (Nat.succ_le_succ (Nat.zero_le r))) (norm_nonneg A))

private lemma norm_one_eq_one_of_nonempty {F m : Type*} [NormedField F] [Fintype m] [DecidableEq m]
    [Nonempty m] : ‖(1 : Matrix m m F)‖ = 1 :=
  le_antisymm ((Matrix.norm_le_iff zero_le_one).mpr fun i j ↦ by
    by_cases h : i = j <;> simp [h, Matrix.one_apply]) <| by
    obtain ⟨i⟩ := ‹Nonempty m›
    have h := Matrix.norm_apply_le_norm (1 : Matrix m m F) (i := i) (j := i)
    rwa [Matrix.one_apply_eq, norm_one] at h

private lemma norm_multiset_prod {F : Type*} [NormedField F] (s : Multiset F) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]

private def permMat (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  (1 : Matrix (Fin n) (Fin n) R).submatrix σ id

private def permGL (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    GL (Fin n) R :=
  Matrix.nonsingInvUnit (permMat R σ) (by
    rw [permMat, Matrix.det_permute, Matrix.det_one, mul_one]
    exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom R))

private lemma permMat_mul_mul_permMat_symm {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) :
    permMat R σ * M * permMat R σ.symm = M.submatrix σ σ := by
  ext i j
  have hL : ∀ k, (permMat R σ * M) i k = M (σ i) k := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [permMat, Matrix.one_apply]
    · intro b _ hb; simp [permMat, Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Matrix.mul_apply]; simp_rw [hL]
  rw [Finset.sum_eq_single (σ j)]
  · simp [permMat, Matrix.one_apply]
  · intro b _ hb
    have hne : σ.symm b ≠ j := fun h ↦ hb (by rw [← h, Equiv.apply_symm_apply])
    simp [permMat, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma permMat_mul_permMat_symm {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : permMat R σ * permMat R σ.symm = 1 := by
  have h := permMat_mul_mul_permMat_symm σ (1 : Matrix (Fin n) (Fin n) R)
  rw [Matrix.mul_one] at h
  exact h.trans (by ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, σ.injective.eq_iff])

private lemma antitone_eq_of_prefix_prod_eq {n : ℕ} {a b : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (ha : Antitone a) (hb : Antitone b)
    (hprod : ∀ (k : ℕ) (hk : k ≤ n),
      ∏ j : Fin k, a (Fin.castLE hk j) = ∏ j : Fin k, b (Fin.castLE hk j)) : a = b := by
  funext i
  have hlt : i.1 ≤ n := i.2.le; have hsucc : i.1 + 1 ≤ n := i.2
  have h1 := hprod i.1 hlt; have h2 := hprod (i.1 + 1) hsucc
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc] at h2
  have hlast : Fin.castLE hsucc (Fin.last i.1) = i := Fin.ext rfl
  have h2' : (∏ j : Fin i.1, a (Fin.castLE hlt j)) * a i =
      (∏ j : Fin i.1, b (Fin.castLE hlt j)) * b i := by
    simpa [Fin.castLE_castSucc, hlast] using h2
  by_cases hzero : ∏ j : Fin i.1, a (Fin.castLE hlt j) = 0
  · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hzero
    obtain ⟨j', -, hj'⟩ := Finset.prod_eq_zero_iff.mp (h1.symm.trans hzero)
    exact (le_antisymm ((ha (Fin.le_def.mpr j.2.le)).trans_eq hj) (ha0 i)).trans
      (le_antisymm ((hb (Fin.le_def.mpr j'.2.le)).trans_eq hj') (hb0 i)).symm
  · rw [h1] at h2'; exact mul_left_cancel₀ (h1 ▸ hzero) h2'

private lemma le_orderEmb_val {n k : ℕ} (e : Fin k ↪o Fin n) (j : Fin k) : j.1 ≤ (e j).1 := by
  rcases k with _ | k
  · exact j.elim0
  · induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : (e i.castSucc).1 < (e i.succ).1 := e.strictMono Fin.castSucc_lt_succ
      simp only [Fin.val_castSucc, Fin.val_succ] at hlt ih ⊢; omega

private lemma prod_finset_le_prefix_prod_of_antitone {n k : ℕ} (hk : k ≤ n) {f : Fin n → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf : Antitone f) {s : Finset (Fin n)} (hs : s.card = k) :
    ∏ i ∈ s, f i ≤ ∏ j : Fin k, f (Fin.castLE hk j) := by
  let e : Fin k ↪o Fin n := (s.orderIsoOfFin hs).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hprod : ∏ i ∈ s, f i = ∏ j : Fin k, f (e j) := by
    rw [← Finset.prod_coe_sort s f]
    exact ((s.orderIsoOfFin hs).toEquiv.prod_comp (fun x : s ↦ f x.1)).symm
  rw [hprod]
  gcongr with j _
  · exact fun j _ ↦ hf0 (e j)
  · exact hf (show j.1 ≤ (e j).1 from le_orderEmb_val e j)

private lemma antitone_eq_of_multiset_eq {n : ℕ} {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b)
    (hm : Multiset.ofList (List.ofFn a) = Multiset.ofList (List.ofFn b)) : a = b := by
  have hpa : (List.ofFn a).Pairwise (· ≥ ·) := List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
    simp only [List.getElem_ofFn]; exact ha (Fin.le_def.mpr hij.le)
  have hpb : (List.ofFn b).Pairwise (· ≥ ·) := List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
    simp only [List.getElem_ofFn]; exact hb (Fin.le_def.mpr hij.le)
  have hlist := (Multiset.coe_eq_coe.mp hm).eq_of_pairwise
    (fun _ _ _ _ hxy hyx ↦ le_antisymm hyx hxy) hpa hpb
  funext i; simpa using congrArg (fun l : List ℝ ↦ l[i.1]?) hlist

private lemma multiset_ofFn_eq_univ_map {n : ℕ} (f : Fin n → ℝ) :
    Multiset.ofList (List.ofFn f) = Finset.univ.val.map f := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe]; rfl

private lemma multiset_map_perm_univ {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finset.univ.val.map σ = Finset.univ.val := by
  have h : (Finset.univ : Finset (Fin n)).map σ.toEmbedding = Finset.univ := by ext x; simp
  have hval := congrArg Finset.val h; rwa [Finset.map_val] at hval

private lemma tendsto_rpow_inv_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ c ^ ((m : ℝ)⁻¹)) atTop (nhds 1) := by
  simpa only [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

end Helpers

/-! ### Nonarchimedean Cartan decomposition, minor norms, and singular values -/

section NonarchSingularValues

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Nonarchimedean Cartan (Smith) decomposition.** Every square matrix `A` over a
nonarchimedean local field `K` admits `L, Q ∈ GL_n(𝒪[K])` and a diagonal `s : Fin n → K` with
antitone normalized absolute values such that `L * A * Q = diagonal s`. -/
theorem exists_cartan_decomposition {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ (L Q : GL (Fin n) 𝒪[K]) (s : Fin n → K),
      Antitone (fun i ↦ (TauCeti.normalizedAbsoluteValue K (s i) : ℝ)) ∧
      L.1.map (algebraMap 𝒪[K] K) * A * Q.1.map (algebraMap 𝒪[K] K) = diagonal s := by
  let _ := TauCeti.normalizedNormedField K
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer K
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
  have hπ_lt : ‖(π : K)‖ < 1 := by
    rw [TauCeti.normalizedNormedField_norm_def, ← hϖπ,
      TauCeti.normalizedAbsoluteValue_irreducible hϖ]
    have hq : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
    push_cast; exact inv_lt_one_of_one_lt₀ hq
  have hpos : (0 : ℝ) < (‖A‖ + 1)⁻¹ := inv_pos.mpr (by linarith [norm_nonneg A])
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos hπ_lt
  have hmem : ∀ i j : Fin n, (π : K) ^ m * A i j ∈ 𝒪[K] := fun i j ↦ by
    rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
    have hle : ‖(π : K) ^ m * A i j‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      calc ‖(π : K)‖ ^ m * ‖A i j‖ ≤ (‖A‖ + 1)⁻¹ * (‖A‖ + 1) :=
            mul_le_mul hm.le ((Matrix.norm_apply_le_norm A).trans (by linarith))
              (norm_nonneg _) hpos.le
        _ = 1 := inv_mul_cancel₀ (by linarith [norm_nonneg A])
    rw [TauCeti.normalizedNormedField_norm_def] at hle; exact_mod_cast hle
  let B : Matrix (Fin n) (Fin n) 𝒪[K] := Matrix.of fun i j ↦ ⟨(π : K) ^ m * A i j, hmem i j⟩
  obtain ⟨L₀, Q₀, t, hL₀, hQ₀, ht, hSNF⟩ :=
    Matrix.exists_smith_normal_form_of_isDiscreteValuationRing B
  refine ⟨Matrix.nonsingInvUnit L₀ hL₀, Matrix.nonsingInvUnit Q₀ hQ₀,
    fun i ↦ ((π : K) ^ m)⁻¹ * (t i : K), ?_, ?_⟩
  · intro i j hij
    obtain ⟨c, hc⟩ := ht hij
    have hc_le : (TauCeti.normalizedAbsoluteValue K (c : K) : ℝ) ≤ 1 := by
      exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one (c : K)).mp c.2
    have htj : (t j : K) = (t i : K) * (c : K) := congrArg Subtype.val hc
    simp only [map_mul, NNRat.cast_mul, htj]
    calc _ ≤ (TauCeti.normalizedAbsoluteValue K (((π : K) ^ m)⁻¹) : ℝ) *
              ((TauCeti.normalizedAbsoluteValue K (t i : K) : ℝ) * 1) := by gcongr
      _ = _ := by rw [mul_one]
  · have hBmap : B.map (algebraMap 𝒪[K] K) = ((π : K) ^ m) • A := by ext i j; rfl
    have hmap := congrArg (Matrix.map · (algebraMap 𝒪[K] K)) hSNF
    simp only [Matrix.map_mul, hBmap, Matrix.mul_smul, Matrix.smul_mul] at hmap
    have hsc := congrArg ((((π : K) ^ m)⁻¹ : K) • ·) hmap
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero m π.ne_zero), one_smul] at hsc
    refine hsc.trans (by ext i j; by_cases hij : i = j <;> simp [hij]; rfl)

/-- The maximal normalized absolute value of all `k × k` minors of `A : Matrix (Fin n) (Fin n) K`.
Returns `1` for `k = 0` and `0` for `k > n`. -/
def maxMinorNorm (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  (((Finset.univ : Finset ((Fin k → Fin n) × (Fin k → Fin n))).sup
    (fun p ↦ (TauCeti.normalizedAbsoluteValue K (A.submatrix p.1 p.2).det : ℝ≥0)) : ℝ≥0) : ℝ)

/-- Definitional formula for `Matrix.maxMinorNorm`. -/
theorem maxMinorNorm_def (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    maxMinorNorm k A =
      (((Finset.univ : Finset ((Fin k → Fin n) × (Fin k → Fin n))).sup
        (fun p ↦ (TauCeti.normalizedAbsoluteValue K (A.submatrix p.1 p.2).det : ℝ≥0)) : ℝ≥0) :
        ℝ) :=
  rfl

/-- `Matrix.maxMinorNorm` is always nonnegative. -/
theorem maxMinorNorm_nonneg (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    0 ≤ maxMinorNorm k A :=
  NNReal.coe_nonneg _

/-- Every `k × k` minor of `A` has normalized absolute value at most `maxMinorNorm k A`. -/
theorem normalizedAbsoluteValue_det_submatrix_le_maxMinorNorm {k n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (f g : Fin k → Fin n) :
    (TauCeti.normalizedAbsoluteValue K (A.submatrix f g).det : ℝ) ≤ maxMinorNorm k A := by
  rw [maxMinorNorm_def]
  exact_mod_cast Finset.le_sup (f := fun p : (Fin k → Fin n) × (Fin k → Fin n) ↦
    (TauCeti.normalizedAbsoluteValue K (A.submatrix p.1 p.2).det : ℝ≥0)) (Finset.mem_univ (f, g))

/-- `maxMinorNorm k A ≤ r` (for `0 ≤ r`) iff every `k × k` minor has absolute value `≤ r`. -/
theorem maxMinorNorm_le_iff {k n : ℕ} {A : Matrix (Fin n) (Fin n) K} {r : ℝ} (hr : 0 ≤ r) :
    maxMinorNorm k A ≤ r ↔
      ∀ f g : Fin k → Fin n, (TauCeti.normalizedAbsoluteValue K (A.submatrix f g).det : ℝ) ≤ r := by
  lift r to ℝ≥0 using hr
  rw [maxMinorNorm_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact ⟨fun h f g ↦ by exact_mod_cast h (f, g) (Finset.mem_univ _),
    fun h p _ ↦ by exact_mod_cast h p.1 p.2⟩

/-- The `0 × 0` maximal minor norm of any square matrix is `1`. -/
@[simp, grind =]
theorem maxMinorNorm_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : maxMinorNorm 0 A = 1 :=
  le_antisymm ((maxMinorNorm_le_iff zero_le_one).mpr fun _ _ ↦ by simp)
    (by simpa using normalizedAbsoluteValue_det_submatrix_le_maxMinorNorm A Fin.elim0 Fin.elim0)

private lemma det_submatrix_eq_sign_mul_orderEmb {R : Type*} [CommRing R] {k n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (f g : Fin k → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (ef eg : Fin k ↪o Fin n) (σ τ : Equiv.Perm (Fin k)),
      (A.submatrix f g).det =
        (Equiv.Perm.sign σ : R) * (Equiv.Perm.sign τ : R) * (A.submatrix ef eg).det := by
  let σ := Tuple.sort f; let τ := Tuple.sort g
  let ef : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono (f ∘ σ)
    ((Tuple.monotone_sort f).strictMono_of_injective (hf.comp σ.injective))
  let eg : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono (g ∘ τ)
    ((Tuple.monotone_sort g).strictMono_of_injective (hg.comp τ.injective))
  refine ⟨ef, eg, σ.symm, τ.symm, ?_⟩
  have hsub : A.submatrix f g = ((A.submatrix ef eg).submatrix id τ.symm).submatrix σ.symm id := by
    ext i j; simp [ef, eg]
  rw [hsub, Matrix.det_permute, Matrix.det_permute']; ring

/-- The maximal `k × k` minor norm of `A` equals the elementwise norm of `Matrix.compound k A`
under `TauCeti.normalizedNormedField K`. -/
theorem maxMinorNorm_eq_norm_compound (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    let _ := TauCeti.normalizedNormedField K
    maxMinorNorm k A = ‖Matrix.compound k A‖ := by
  let _ := TauCeti.normalizedNormedField K
  refine le_antisymm ?_ ((Matrix.norm_le_iff (maxMinorNorm_nonneg k A)).mpr fun r c ↦ by
    rw [Matrix.compound_apply, TauCeti.normalizedNormedField_norm_def]
    exact normalizedAbsoluteValue_det_submatrix_le_maxMinorNorm A _ _)
  rw [maxMinorNorm_le_iff (norm_nonneg _)]
  intro f g
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · obtain ⟨ef, eg, σ, τ, hdet⟩ := det_submatrix_eq_sign_mul_orderEmb A f g hf hg
      let equiv : (Fin k ↪o Fin n) ≃ Fin (n.choose k) :=
        Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv n k)
      have hcomp : Matrix.compound k A (equiv ef) (equiv eg) = (A.submatrix ef eg).det := by
        rw [Matrix.compound_apply]
        change (A.submatrix (equiv.symm (equiv ef)) (equiv.symm (equiv eg))).det = _
        rw [equiv.symm_apply_apply, equiv.symm_apply_apply]
      have hsign : ∀ π : Equiv.Perm (Fin k), ‖((Equiv.Perm.sign π : ℤ) : K)‖ = 1 := fun π ↦ by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      rw [← TauCeti.normalizedNormedField_norm_def, hdet, norm_mul, norm_mul, hsign σ, hsign τ,
        one_mul, one_mul, ← hcomp]
      exact Matrix.norm_apply_le_norm (Matrix.compound k A)
    · obtain ⟨j₁, j₂, hjeq, hjne⟩ := Function.not_injective_iff.mp hg
      rw [Matrix.det_zero_of_column_eq hjne (fun i ↦ by simp [hjeq]), map_zero, NNRat.cast_zero]
      exact norm_nonneg _
  · obtain ⟨i₁, i₂, hieq, hine⟩ := Function.not_injective_iff.mp hf
    rw [Matrix.det_zero_of_row_eq hine (by ext j; simp [hieq]), map_zero, NNRat.cast_zero]
    exact norm_nonneg _

/-- **Submultiplicativity of maximal minor norms.** Over a nonarchimedean local field `K`,
`maxMinorNorm k (A * B) ≤ maxMinorNorm k A * maxMinorNorm k B`. -/
theorem maxMinorNorm_mul_le (k : ℕ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    maxMinorNorm k (A * B) ≤ maxMinorNorm k A * maxMinorNorm k B := by
  let _ := TauCeti.normalizedNormedField K
  have := TauCeti.normalizedNormedField_isUltrametricDist K
  rw [maxMinorNorm_eq_norm_compound, maxMinorNorm_eq_norm_compound,
    maxMinorNorm_eq_norm_compound, Matrix.compound_mul]
  exact norm_mul_le_of_isUltrametricDist (Matrix.compound k A) (Matrix.compound k B)

private lemma maxMinorNorm_map_integer_le_one (k : ℕ) {n : ℕ} (U : Matrix (Fin n) (Fin n) 𝒪[K]) :
    maxMinorNorm k (U.map (algebraMap 𝒪[K] K)) ≤ 1 := by
  rw [maxMinorNorm_le_iff zero_le_one]
  intro f g
  have hsub : (U.map (algebraMap 𝒪[K] K)).submatrix f g =
      (algebraMap 𝒪[K] K).mapMatrix (U.submatrix f g) := by ext i j; rfl
  rw [hsub, ← RingHom.map_det]
  exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp
    (U.submatrix f g).det.2

/-- Left multiplication by an integral unimodular matrix preserves `maxMinorNorm`. -/
theorem maxMinorNorm_mul_left_unit (k : ℕ) {n : ℕ} (L : GL (Fin n) 𝒪[K])
    (A : Matrix (Fin n) (Fin n) K) :
    maxMinorNorm k (L.1.map (algebraMap 𝒪[K] K) * A) = maxMinorNorm k A := by
  have hle : ∀ (U : GL (Fin n) 𝒪[K]) (M : Matrix (Fin n) (Fin n) K),
      maxMinorNorm k (U.1.map (algebraMap 𝒪[K] K) * M) ≤ maxMinorNorm k M := fun U M ↦
    (maxMinorNorm_mul_le k _ _).trans <| by
      simpa using mul_le_mul_of_nonneg_right (maxMinorNorm_map_integer_le_one k U.1)
        (maxMinorNorm_nonneg k M)
  refine le_antisymm (hle L A) (le_trans (le_of_eq (congrArg (maxMinorNorm k) ?_).symm) (hle L⁻¹ _))
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, Units.inv_mul,
    Matrix.map_one (algebraMap 𝒪[K] K) (map_zero _) (map_one _), Matrix.one_mul]

/-- Right multiplication by an integral unimodular matrix preserves `maxMinorNorm`. -/
theorem maxMinorNorm_mul_right_unit (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (Q : GL (Fin n) 𝒪[K]) :
    maxMinorNorm k (A * Q.1.map (algebraMap 𝒪[K] K)) = maxMinorNorm k A := by
  have hle : ∀ (M : Matrix (Fin n) (Fin n) K) (U : GL (Fin n) 𝒪[K]),
      maxMinorNorm k (M * U.1.map (algebraMap 𝒪[K] K)) ≤ maxMinorNorm k M := fun M U ↦
    (maxMinorNorm_mul_le k _ _).trans <| by
      simpa using mul_le_mul_of_nonneg_left (maxMinorNorm_map_integer_le_one k U.1)
        (maxMinorNorm_nonneg k M)
  refine le_antisymm (hle A Q) (le_trans (le_of_eq (congrArg (maxMinorNorm k) ?_).symm) (hle _ Q⁻¹))
  rw [Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv,
    Matrix.map_one (algebraMap 𝒪[K] K) (map_zero _) (map_one _), Matrix.mul_one]

private lemma maxMinorNorm_diagonal_of_antitone {n k : ℕ} (hk : k ≤ n) {s : Fin n → K}
    (hs : Antitone (fun i ↦ (TauCeti.normalizedAbsoluteValue K (s i) : ℝ))) :
    maxMinorNorm k (diagonal s) =
      ∏ j : Fin k, (TauCeti.normalizedAbsoluteValue K (s (Fin.castLE hk j)) : ℝ) := by
  refine le_antisymm ((maxMinorNorm_le_iff (Finset.prod_nonneg fun _ _ ↦
      NNRat.cast_nonneg _)).mpr fun f g ↦ ?_) ?_
  · by_cases hf : Function.Injective f
    · by_cases hsub : ∀ i : Fin k, ∃ j : Fin k, f i = g j
      · choose σ hσ using hsub
        let eσ : Equiv.Perm (Fin k) := Equiv.ofBijective σ
          (Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦ hf (by rw [hσ i₁, hσ i₂, h]))
        have hmat : (diagonal s).submatrix f g =
            ((diagonal s).submatrix f f).submatrix id eσ.symm := by
          ext i j; simp only [Matrix.submatrix_apply, id_eq]
          have hj : f (eσ.symm j) = g j := by
            have := hσ (eσ.symm j); rwa [show σ (eσ.symm j) = j from eσ.apply_symm_apply j] at this
          by_cases hij : f i = g j
          · rw [hf (hij.trans hj.symm)]; simp [hj]
          · have hidx : i ≠ eσ.symm j := fun h ↦ hij (h ▸ hj)
            simp [hij, hidx, hf.eq_iff]
        have hdet_norm : (TauCeti.normalizedAbsoluteValue K ((diagonal s).submatrix f g).det : ℝ) =
            ∏ j : Fin k, (TauCeti.normalizedAbsoluteValue K (s (f j)) : ℝ) := by
          let _ := TauCeti.normalizedNormedField K
          rw [← TauCeti.normalizedNormedField_norm_def, hmat, Matrix.det_permute', norm_mul,
            show ‖((Equiv.Perm.sign eσ.symm : ℤ) : K)‖ = 1 by
              rcases Int.units_eq_one_or (Equiv.Perm.sign eσ.symm) with h | h <;> simp [h],
            one_mul, Matrix.det_submatrix_diagonal s hf, norm_prod]
          simp [TauCeti.normalizedNormedField_norm_def]
        rw [hdet_norm, ← Finset.prod_image (f := fun i ↦
          (TauCeti.normalizedAbsoluteValue K (s i) : ℝ)) (fun _ _ _ _ hab ↦ hf hab)]
        exact prod_finset_le_prefix_prod_of_antitone hk (fun _ ↦ NNRat.cast_nonneg _) hs
          (by rw [Finset.card_image_of_injective _ hf, Finset.card_fin])
      · push Not at hsub; obtain ⟨i, hi⟩ := hsub
        rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j ↦ by simp [hi j]), map_zero, NNRat.cast_zero]
        exact Finset.prod_nonneg fun _ _ ↦ NNRat.cast_nonneg _
    · obtain ⟨i₁, i₂, hieq, hine⟩ := Function.not_injective_iff.mp hf
      rw [Matrix.det_zero_of_row_eq hine (by ext j; simp [hieq]), map_zero, NNRat.cast_zero]
      exact Finset.prod_nonneg fun _ _ ↦ NNRat.cast_nonneg _
  · have hle := normalizedAbsoluteValue_det_submatrix_le_maxMinorNorm (diagonal s)
      (Fin.castLE hk) (Fin.castLE hk)
    rw [Matrix.det_submatrix_diagonal s (Fin.castLE_injective hk), map_prod] at hle
    exact le_of_eq_of_le (map_prod (NNRat.castHom ℝ) _ _).symm hle

/-- The nonarchimedean singular values of `A : Matrix (Fin n) (Fin n) K`, extracted from a Cartan
decomposition `L * A * Q = diagonal s` with antitone diagonal norms and uniquely determined by
`Matrix.maxMinorNorm`. -/
def nonarchSingularValues {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : ℝ :=
  (TauCeti.normalizedAbsoluteValue K
    ((exists_cartan_decomposition A).choose_spec.choose_spec.choose i) : ℝ)

/-- Definitional formula for `Matrix.nonarchSingularValues`. -/
theorem nonarchSingularValues_def {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    nonarchSingularValues A i =
      (TauCeti.normalizedAbsoluteValue K
        ((exists_cartan_decomposition A).choose_spec.choose_spec.choose i) : ℝ) :=
  rfl

/-- Nonarchimedean singular values are nonnegative. -/
theorem nonarchSingularValues_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    0 ≤ nonarchSingularValues A i :=
  NNRat.cast_nonneg _

/-- Nonarchimedean singular values are ordered in nonincreasing (antitone) order. -/
theorem nonarchSingularValues_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Antitone (nonarchSingularValues A) :=
  (exists_cartan_decomposition A).choose_spec.choose_spec.choose_spec.1

/-- **Minor-maximum characterization of nonarchimedean singular values.** For every `k ≤ n`, the
product of the first `k` nonarchimedean singular values of `A` equals `maxMinorNorm k A`. -/
theorem prod_nonarchSingularValues_take_eq_maxMinorNorm {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) :
    ∏ j : Fin k, nonarchSingularValues A (Fin.castLE hk j) = maxMinorNorm k A := by
  have hspec := (exists_cartan_decomposition A).choose_spec.choose_spec.choose_spec
  have hdiag : maxMinorNorm k
      (diagonal (exists_cartan_decomposition A).choose_spec.choose_spec.choose) =
      maxMinorNorm k A := by
    rw [← hspec.2, maxMinorNorm_mul_right_unit, maxMinorNorm_mul_left_unit]
  rw [← hdiag, maxMinorNorm_diagonal_of_antitone hk hspec.1]; rfl

/-- **Uniqueness of nonarchimedean singular values from any Cartan decomposition.** If
`L * A * Q = diagonal s` with `L, Q ∈ GL_n(𝒪[K])` and antitone `‖s ·‖`, then
`nonarchSingularValues A i = ‖s i‖`. -/
theorem nonarchSingularValues_eq_of_cartan {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    {L Q : GL (Fin n) 𝒪[K]} {s : Fin n → K}
    (hs : Antitone (fun i ↦ (TauCeti.normalizedAbsoluteValue K (s i) : ℝ)))
    (h : L.1.map (algebraMap 𝒪[K] K) * A * Q.1.map (algebraMap 𝒪[K] K) = diagonal s)
    (i : Fin n) :
    nonarchSingularValues A i = (TauCeti.normalizedAbsoluteValue K (s i) : ℝ) :=
  congrFun (antitone_eq_of_prefix_prod_eq (nonarchSingularValues_nonneg A)
    (fun _ ↦ NNRat.cast_nonneg _) (nonarchSingularValues_antitone A) hs fun k hk ↦ by
      rw [prod_nonarchSingularValues_take_eq_maxMinorNorm hk A,
        ← maxMinorNorm_mul_left_unit k L A, ← maxMinorNorm_mul_right_unit k _ Q, h,
        maxMinorNorm_diagonal_of_antitone hk hs]) i

/-- Left multiplication by `L : GL (Fin n) 𝒪[K]` preserves nonarchimedean singular values. -/
theorem nonarchSingularValues_mul_left_unit {n : ℕ} (L : GL (Fin n) 𝒪[K])
    (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    nonarchSingularValues (L.1.map (algebraMap 𝒪[K] K) * A) i = nonarchSingularValues A i :=
  congrFun (antitone_eq_of_prefix_prod_eq (nonarchSingularValues_nonneg _)
    (nonarchSingularValues_nonneg _) (nonarchSingularValues_antitone _)
    (nonarchSingularValues_antitone _) fun k hk ↦ by
      rw [prod_nonarchSingularValues_take_eq_maxMinorNorm hk,
        prod_nonarchSingularValues_take_eq_maxMinorNorm hk, maxMinorNorm_mul_left_unit]) i

/-- Right multiplication by `Q : GL (Fin n) 𝒪[K]` preserves nonarchimedean singular values. -/
theorem nonarchSingularValues_mul_right_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (Q : GL (Fin n) 𝒪[K]) (i : Fin n) :
    nonarchSingularValues (A * Q.1.map (algebraMap 𝒪[K] K)) i = nonarchSingularValues A i :=
  congrFun (antitone_eq_of_prefix_prod_eq (nonarchSingularValues_nonneg _)
    (nonarchSingularValues_nonneg _) (nonarchSingularValues_antitone _)
    (nonarchSingularValues_antitone _) fun k hk ↦ by
      rw [prod_nonarchSingularValues_take_eq_maxMinorNorm hk,
        prod_nonarchSingularValues_take_eq_maxMinorNorm hk, maxMinorNorm_mul_right_unit]) i

/-- The product of all nonarchimedean singular values of `A` equals `‖A.det‖`. -/
theorem prod_nonarchSingularValues_eq_norm_det {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    let _ := TauCeti.normalizedNormedField K
    ∏ i : Fin n, nonarchSingularValues A i = ‖A.det‖ := by
  let _ := TauCeti.normalizedNormedField K
  obtain ⟨L, Q, s, hs, h⟩ := exists_cartan_decomposition A
  have hsv : ∀ i, nonarchSingularValues A i = ‖s i‖ := fun i ↦ by
    rw [nonarchSingularValues_eq_of_cartan hs h i, TauCeti.normalizedNormedField_norm_def]
  have hunit_det : ∀ U : GL (Fin n) 𝒪[K], ‖(U.1.map (algebraMap 𝒪[K] K)).det‖ = 1 := fun U ↦ by
    have hu : IsUnit U.1.det := (Matrix.isUnit_iff_isUnit_det U.1).mp U.isUnit
    have hmap : U.1.map (algebraMap 𝒪[K] K) = (algebraMap 𝒪[K] K).mapMatrix U.1 := rfl
    rw [hmap, ← RingHom.map_det, TauCeti.normalizedNormedField_norm_def]
    exact_mod_cast TauCeti.normalizedAbsoluteValue_coe_unit hu.unit
  simp_rw [hsv, ← norm_prod, ← Matrix.det_diagonal, ← h, Matrix.det_mul, norm_mul,
    hunit_det L, hunit_det Q, one_mul, mul_one]

/-- Every nonarchimedean singular value of an invertible matrix is strictly positive. -/
theorem nonarchSingularValues_pos_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : IsUnit A) (i : Fin n) : 0 < nonarchSingularValues A i := by
  let _ := TauCeti.normalizedNormedField K
  have hprod : ∏ j : Fin n, nonarchSingularValues A j ≠ 0 := by
    rw [prod_nonarchSingularValues_eq_norm_det]
    exact norm_ne_zero_iff.mpr ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  exact lt_of_le_of_ne (nonarchSingularValues_nonneg A i)
    (Ne.symm fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0))

/-- For `n > 0`, the largest nonarchimedean singular value equals the elementwise matrix norm
`‖A‖` under `Matrix.Norms.Elementwise` and `TauCeti.normalizedNormedField K`. -/
theorem nonarchSingularValues_zero_eq_norm {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K) :
    let _ := TauCeti.normalizedNormedField K
    nonarchSingularValues A ⟨0, hn⟩ = ‖A‖ := by
  let _ := TauCeti.normalizedNormedField K
  have h1 := prod_nonarchSingularValues_take_eq_maxMinorNorm (k := 1) hn A
  rw [Fin.prod_univ_one] at h1
  change nonarchSingularValues A ⟨0, hn⟩ = maxMinorNorm 1 A at h1
  rw [h1]
  refine le_antisymm ((maxMinorNorm_le_iff (norm_nonneg A)).mpr fun f g ↦ by
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, ← TauCeti.normalizedNormedField_norm_def]
    exact Matrix.norm_apply_le_norm A)
    ((Matrix.norm_le_iff (maxMinorNorm_nonneg 1 A)).mpr fun i j ↦ by
      rw [TauCeti.normalizedNormedField_norm_def]
      simpa [Matrix.det_fin_one] using normalizedAbsoluteValue_det_submatrix_le_maxMinorNorm A
        (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ j))

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma permGL_val_map {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permGL 𝒪[K] σ).1.map (algebraMap 𝒪[K] K) = permMat K σ := by
  ext i j
  change algebraMap 𝒪[K] K ((1 : Matrix (Fin n) (Fin n) 𝒪[K]) (σ i) j) =
    (1 : Matrix (Fin n) (Fin n) K) (σ i) j
  by_cases h : σ i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

/-- **Inversion law for nonarchimedean singular values.** For `g : GL (Fin n) K`,
`nonarchSingularValues (g⁻¹).1 i = (nonarchSingularValues g.1 i.rev)⁻¹`. -/
theorem nonarchSingularValues_inv {n : ℕ} (g : GL (Fin n) K) (i : Fin n) :
    nonarchSingularValues (g⁻¹).1 i = (nonarchSingularValues g.1 i.rev)⁻¹ := by
  obtain ⟨L, Q, s, hs, h⟩ := exists_cartan_decomposition g.1
  have hs_ne : ∀ j : Fin n, s j ≠ 0 := fun j hj ↦ by
    have hpos := nonarchSingularValues_pos_of_isUnit g.isUnit j
    rw [nonarchSingularValues_eq_of_cartan hs h j, hj, map_zero, NNRat.cast_zero] at hpos
    exact lt_irrefl 0 hpos
  let J : GL (Fin n) 𝒪[K] := permGL 𝒪[K] Fin.revPerm
  have hunit_mul : ∀ U : GL (Fin n) 𝒪[K],
      U.1.map (algebraMap 𝒪[K] K) * (U⁻¹).1.map (algebraMap 𝒪[K] K) = 1 := fun U ↦ by
    rw [← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one (algebraMap 𝒪[K] K) (map_zero _) (map_one _)]
  have hinv_diag : (Q⁻¹).1.map (algebraMap 𝒪[K] K) * (g⁻¹).1 * (L⁻¹).1.map (algebraMap 𝒪[K] K) =
      diagonal (fun j ↦ (s j)⁻¹) := by
    have hmul : diagonal s *
        ((Q⁻¹).1.map (algebraMap 𝒪[K] K) * (g⁻¹).1 * (L⁻¹).1.map (algebraMap 𝒪[K] K)) = 1 := by
      rw [← h]
      calc L.1.map (algebraMap 𝒪[K] K) * g.1 * Q.1.map (algebraMap 𝒪[K] K) *
              ((Q⁻¹).1.map (algebraMap 𝒪[K] K) * (g⁻¹).1 * (L⁻¹).1.map (algebraMap 𝒪[K] K))
            = L.1.map (algebraMap 𝒪[K] K) * (g.1 * (g⁻¹).1) * (L⁻¹).1.map (algebraMap 𝒪[K] K) := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Q.1.map _), hunit_mul Q,
                Matrix.one_mul]
        _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, hunit_mul L]
    have hleft : diagonal (fun j ↦ (s j)⁻¹) * diagonal s = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b; by_cases hab : a = b
      · subst hab; simp [inv_mul_cancel₀ (hs_ne a)]
      · simp [Matrix.one_apply_ne hab, hab]
    rw [← Matrix.one_mul (_ * _ * _), ← hleft, Matrix.mul_assoc, hmul, Matrix.mul_one]
  have hrev_symm : (Fin.revPerm (n := n)).symm = Fin.revPerm := by ext x; simp
  have hcartan : (J * Q⁻¹).1.map (algebraMap 𝒪[K] K) * (g⁻¹).1 *
      (L⁻¹ * J).1.map (algebraMap 𝒪[K] K) = diagonal (fun j ↦ (s j.rev)⁻¹) := by
    calc (J * Q⁻¹).1.map (algebraMap 𝒪[K] K) * (g⁻¹).1 * (L⁻¹ * J).1.map (algebraMap 𝒪[K] K)
          = J.1.map (algebraMap 𝒪[K] K) *
              ((Q⁻¹).1.map (algebraMap 𝒪[K] K) * (g⁻¹).1 * (L⁻¹).1.map (algebraMap 𝒪[K] K)) *
              J.1.map (algebraMap 𝒪[K] K) := by
            simp only [Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]
      _ = diagonal (fun j ↦ (s j.rev)⁻¹) := by
            rw [hinv_diag, permGL_val_map]
            nth_rw 2 [← hrev_symm]
            rw [permMat_mul_mul_permMat_symm, Matrix.submatrix_diagonal_equiv]; rfl
  have hanti : Antitone (fun j : Fin n ↦
      (TauCeti.normalizedAbsoluteValue K ((s j.rev)⁻¹) : ℝ)) := fun a b hab ↦ by
    simp only [map_inv₀, NNRat.cast_inv]
    have hpos : (0 : ℝ) < (TauCeti.normalizedAbsoluteValue K (s a.rev) : ℝ) := by
      rw [← nonarchSingularValues_eq_of_cartan hs h a.rev]
      exact nonarchSingularValues_pos_of_isUnit g.isUnit a.rev
    have hrev_le : b.rev ≤ a.rev := Fin.rev_le_rev.mpr hab
    exact (inv_le_inv₀ (lt_of_lt_of_le hpos (hs hrev_le)) hpos).mpr (hs hrev_le)
  rw [nonarchSingularValues_eq_of_cartan hanti hcartan i,
    nonarchSingularValues_eq_of_cartan hs h i.rev, map_inv₀, NNRat.cast_inv]

/-- For `n > 0` and `g : GL (Fin n) K`, the reciprocal of the smallest nonarchimedean singular
value equals `‖(g⁻¹).1‖`. -/
theorem nonarchSingularValues_last_inv_eq_norm_inv {n : ℕ} (hn : 0 < n) (g : GL (Fin n) K) :
    let _ := TauCeti.normalizedNormedField K
    (nonarchSingularValues g.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)⁻¹ = ‖(g⁻¹).1‖ := by
  let _ := TauCeti.normalizedNormedField K
  have hrev : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    ext; simp [Fin.val_rev]
  rw [← hrev, ← nonarchSingularValues_inv g ⟨0, hn⟩, nonarchSingularValues_zero_eq_norm hn]

/-- The nonarchimedean singular values of a diagonal matrix are the antitone sort of the
normalized absolute values of its diagonal entries. -/
theorem nonarchSingularValues_diagonal {n : ℕ} (d : Fin n → K) :
    let f : Fin n → ℝ := fun i ↦ (TauCeti.normalizedAbsoluteValue K (d i) : ℝ)
    nonarchSingularValues (diagonal d) = f ∘ Tuple.sortDesc f := by
  intro f; let σ : Equiv.Perm (Fin n) := Tuple.sortDesc f
  have hcartan : (permGL 𝒪[K] σ).1.map (algebraMap 𝒪[K] K) * diagonal d *
      (permGL 𝒪[K] σ.symm).1.map (algebraMap 𝒪[K] K) = diagonal (d ∘ σ) := by
    rw [permGL_val_map, permGL_val_map, permMat_mul_mul_permMat_symm,
      Matrix.submatrix_diagonal_equiv]
  exact funext (nonarchSingularValues_eq_of_cartan (Tuple.antitone_sortDesc f) hcartan)

/-- When a diagonal matrix already has antitone diagonal norms, its nonarchimedean singular values
are simply those diagonal norms. -/
theorem nonarchSingularValues_diagonal_of_antitone {n : ℕ} {d : Fin n → K}
    (hd : Antitone (fun i ↦ (TauCeti.normalizedAbsoluteValue K (d i) : ℝ))) (i : Fin n) :
    nonarchSingularValues (diagonal d) i = (TauCeti.normalizedAbsoluteValue K (d i) : ℝ) :=
  nonarchSingularValues_eq_of_cartan (L := 1) (Q := 1) hd (by simp) i

end NonarchSingularValues

/-! ### Upper-triangularization over algebraically closed fields -/

section UpperTriangular

private def liftBlock {R : Type*} [Zero R] [One R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

private lemma liftBlock_one {R : Type*} [Zero R] [One R] {m : ℕ} :
    liftBlock (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [liftBlock]
  · simp [liftBlock, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
  · simp [liftBlock, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
  · by_cases h : i' = j'
    · subst h; simp [liftBlock]
    · simp [liftBlock, Matrix.one_apply_ne h, Matrix.one_apply_ne ((Fin.succ_injective _).ne h)]

private lemma liftBlock_mul {R : Type*} [Semiring R] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) : liftBlock (A * B) = liftBlock A * liftBlock B := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftBlock, Matrix.mul_apply]

private lemma exists_conj_isUpperTriangular {L : Type*} [Field L] [IsAlgClosed L]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) L) :
    ∃ (P : GL (Fin n) L) (T : Matrix (Fin n) (Fin n) L),
      T.IsUpperTriangular ∧ P.1 * A * (P⁻¹).1 = T := by
  induction n with
  | zero => exact ⟨1, A, fun i ↦ i.elim0, by simp⟩
  | succ m ih =>
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A.mulVecLin
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Module.End.hasEigenvalue_iff.mp hμ)
    have hv_eq : A.mulVec v = μ • v := by simpa [Module.End.mem_eigenspace_iff] using hv_mem
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span L ({v} : Set (Fin (m + 1) → L)))
    have hdimW : Module.finrank L W = m := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hW
      rw [finrank_span_singleton hv0, Module.finrank_pi, Fintype.card_fin] at hadd; omega
    let bW : Module.Basis (Fin m) L W := (Module.finBasis L W).reindex (finCongr hdimW)
    let u : Fin (m + 1) → (Fin (m + 1) → L) := Fin.cons v (fun j ↦ (bW j : Fin (m + 1) → L))
    have hu_ind : LinearIndependent L u := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_succ] at hc
      have hmem : c 0 • v ∈ Submodule.span L ({v} : Set (Fin (m + 1) → L)) ⊓ W :=
        ⟨Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v)),
          eq_neg_of_add_eq_zero_left hc ▸ W.neg_mem (W.sum_mem fun j _ ↦ W.smul_mem _ (bW j).2)⟩
      rw [hW.inf_eq_bot, Submodule.mem_bot] at hmem
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hmem).resolve_right hv0
      have hcW : ∑ j : Fin m, c j.succ • bW j = 0 := Subtype.ext (by simpa [u, hc0] using hc)
      exact Fin.cases hc0 (Fintype.linearIndependent_iff.mp bW.linearIndependent _ hcW)
    have hu_span : ⊤ ≤ Submodule.span L (Set.range u) := fun x _ ↦ by
      have hx : x ∈ Submodule.span L ({v} : Set (Fin (m + 1) → L)) ⊔ W :=
        hW.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      refine Submodule.add_mem _ ?_ ?_
      · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩)
      · have hw_val := congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩).symm
        simp only [Submodule.coe_sum, SetLike.val_smul] at hw_val; rw [hw_val]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, by simp [u]⟩)
    let b := Module.Basis.mk hu_ind hu_span; let e0 := Pi.basisFun L (Fin (m + 1))
    let Q := e0.toMatrix b; let P1 := b.toMatrix e0
    have hP1Q : P1 * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b e0
    let P1u : GL (Fin (m + 1)) L := ⟨P1, Q, hP1Q, Module.Basis.toMatrix_mul_toMatrix_flip e0 b⟩
    set B := P1 * A * Q
    have hB_col0 : ∀ i : Fin m, B i.succ 0 = 0 := fun i ↦ by
      have hQ0 : ∀ k, Q k 0 = v k := fun k ↦ by simp [Q, e0, b, u, Module.Basis.toMatrix_apply]
      have hAQ0 : ∀ k, (A * Q) k 0 = μ * Q k 0 := fun k ↦ by
        rw [Matrix.mul_apply, show ∑ l, A k l * Q l 0 = A.mulVec v k by
          simp [Matrix.mulVec, dotProduct, hQ0], hv_eq, Pi.smul_apply, smul_eq_mul, hQ0]
      rw [show B = P1 * (A * Q) from Matrix.mul_assoc P1 A Q, Matrix.mul_apply,
        show ∑ k, P1 i.succ k * (A * Q) k 0 = μ * (P1 * Q) i.succ 0 by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hAQ0 k]; ring,
        hP1Q, Matrix.one_apply_ne (Fin.succ_ne_zero i), mul_zero]
    obtain ⟨R, T', hT', hRB⟩ := ih (B.submatrix Fin.succ Fin.succ)
    let Rlift : GL (Fin (m + 1)) L :=
      ⟨liftBlock R.1, liftBlock (R⁻¹).1,
        by rw [← liftBlock_mul, Units.mul_inv, liftBlock_one],
        by rw [← liftBlock_mul, Units.inv_mul, liftBlock_one]⟩
    refine ⟨Rlift * P1u, Rlift.1 * B * (Rlift⁻¹).1, ?_, ?_⟩
    · intro i j hij
      refine Fin.cases (fun hlt ↦ (Fin.not_lt_zero j hlt).elim) (fun i' hlt ↦ ?_) i hij
      refine Fin.cases (fun _ ↦ ?_) (fun j' hlt' ↦ ?_) j hlt
      · change (liftBlock R.1 * B * liftBlock (R⁻¹).1) i'.succ 0 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_succ,
          Finset.sum_eq_zero fun k _ ↦ by simp [liftBlock], add_zero,
          show (liftBlock R.1 * B) i'.succ 0 = 0 by
            rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [liftBlock, hB_col0], zero_mul]
      · change (liftBlock R.1 * B * liftBlock (R⁻¹).1) i'.succ j'.succ = 0
        have hentry : (liftBlock R.1 * B * liftBlock (R⁻¹).1) i'.succ j'.succ =
            (R.1 * B.submatrix Fin.succ Fin.succ * (R⁻¹).1) i' j' := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ,
            show (liftBlock R.1 * B) i'.succ 0 * liftBlock (R⁻¹).1 0 j'.succ = 0 by
              simp [liftBlock], zero_add, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ by
            rw [show (liftBlock R.1 * B) i'.succ k.succ =
              (R.1 * B.submatrix Fin.succ Fin.succ) i' k by
                rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]; simp [liftBlock]]; rfl
        rw [hentry, hRB]; exact hT' (Fin.succ_lt_succ_iff.mp hlt')
    · have hinv : ((Rlift * P1u)⁻¹).1 = Q * (Rlift⁻¹).1 := by rw [_root_.mul_inv_rev]; rfl
      rw [Units.val_mul, hinv]
      change Rlift.1 * P1 * A * (Q * (Rlift⁻¹).1) = Rlift.1 * (P1 * A * Q) * (Rlift⁻¹).1
      simp only [Matrix.mul_assoc]

private lemma det_submatrix_eq_zero_of_isUpperTriangular_of_lt {R : Type*} [CommRing R] {n k : ℕ}
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular)
    {r c : Fin k ↪o Fin n} {t : Fin k} (ht : c t < r t) :
    (T.submatrix r c).det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hex : ∃ u : Fin k, c u < r (σ u) := by
    by_contra hall; push Not at hall
    let S : Finset (Fin k) := Finset.univ.filter (fun v : Fin k ↦ t ≤ v)
    let S' : Finset (Fin k) := Finset.univ.filter (fun u : Fin k ↦ t < u)
    have hsub : S.image σ.symm ⊆ S' := fun u hu ↦ by
      obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hu
      have htv : t ≤ v := (Finset.mem_filter.mp hv).2
      have hlt : c t < c (σ.symm v) :=
        lt_of_lt_of_le ht ((r.monotone htv).trans (by simpa using hall (σ.symm v)))
      rw [← hvu]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.lt_iff_lt.mp hlt⟩
    have hssub : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.le⟩,
        fun hEq ↦ by
          have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
          rw [← hEq] at htS; exact lt_irrefl t (Finset.mem_filter.mp htS).2⟩
    have hcard : S.card ≤ S'.card := by
      rw [← Finset.card_image_of_injective S σ.symm.injective]
      exact Finset.card_le_card hsub
    exact (Finset.card_lt_card hssub).not_ge hcard
  obtain ⟨u, hu⟩ := hex
  rw [Finset.prod_eq_zero (Finset.mem_univ u) (hT hu), smul_zero]

end UpperTriangular

/-! ### Nonarchimedean eigenvalue moduli, proximality, and Benoist limit formula -/

section NonarchEigenModuli

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The multiset of extended absolute values of the `n` roots (with multiplicity) of `A.charpoly`
in `AlgebraicClosure K`. -/
def nonarchEigenModuliMultiset {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Multiset ℝ :=
  let _ := TauCeti.algebraicExtensionNormedField K (AlgebraicClosure K)
  (A.map (algebraMap K (AlgebraicClosure K))).charpoly.roots.map norm

/-- Cardinality of `Matrix.nonarchEigenModuliMultiset`. -/
@[simp]
theorem card_nonarchEigenModuliMultiset {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    (nonarchEigenModuliMultiset A).card = n := by
  rw [nonarchEigenModuliMultiset, Multiset.card_map,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

/-- The nonarchimedean eigenvalue moduli of `A : Matrix (Fin n) (Fin n) K`, defined as the
antitone-sorted tuple of extended absolute values (`TauCeti.algebraicExtensionNormedField`) of the
`n` roots (with multiplicity) of `A.charpoly` in `AlgebraicClosure K`. -/
def nonarchEigenModuli {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : ℝ :=
  ((nonarchEigenModuliMultiset A).sort (· ≥ ·)).get
    ⟨i.1, by rw [Multiset.length_sort, card_nonarchEigenModuliMultiset]; exact i.2⟩

/-- Definitional formula for `Matrix.nonarchEigenModuli`. -/
theorem nonarchEigenModuli_def {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    nonarchEigenModuli A i =
      ((nonarchEigenModuliMultiset A).sort (· ≥ ·)).get
        ⟨i.1, by rw [Multiset.length_sort, card_nonarchEigenModuliMultiset]; exact i.2⟩ :=
  rfl

private lemma multiset_ofFn_nonarchEigenModuli {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Multiset.ofList (List.ofFn (nonarchEigenModuli A)) = nonarchEigenModuliMultiset A := by
  have hlist : List.ofFn (nonarchEigenModuli A) = (nonarchEigenModuliMultiset A).sort (· ≥ ·) := by
    apply List.ext_getElem
    · rw [List.length_ofFn, Multiset.length_sort, card_nonarchEigenModuliMultiset]
    · intro i _ _; simp [nonarchEigenModuli]
  rw [hlist, Multiset.sort_eq]

/-- Nonarchimedean eigenvalue moduli are nonnegative. -/
theorem nonarchEigenModuli_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    0 ≤ nonarchEigenModuli A i := by
  let _ := TauCeti.algebraicExtensionNormedField K (AlgebraicClosure K)
  have hmem : nonarchEigenModuli A i ∈ nonarchEigenModuliMultiset A := by
    rw [← Multiset.mem_sort (· ≥ ·)]; exact List.get_mem _ _
  obtain ⟨α, -, hα⟩ := Multiset.mem_map.mp hmem
  rw [← hα]; exact norm_nonneg α

/-- Nonarchimedean eigenvalue moduli are ordered in nonincreasing (antitone) order. -/
theorem nonarchEigenModuli_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Antitone (nonarchEigenModuli A) := fun i j hij ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hp := Multiset.pairwise_sort (nonarchEigenModuliMultiset A) (· ≥ ·)
    rw [List.pairwise_iff_getElem] at hp
    exact hp i.1 j.1 (by rw [Multiset.length_sort, card_nonarchEigenModuliMultiset]; exact i.2)
      (by rw [Multiset.length_sort, card_nonarchEigenModuliMultiset]; exact j.2) hlt

private lemma nonarchEigenModuli_eq_of_multiset {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    {s : Fin n → ℝ} (hs : Antitone s)
    (hm : Multiset.ofList (List.ofFn s) = nonarchEigenModuliMultiset A) :
    nonarchEigenModuli A = s :=
  antitone_eq_of_multiset_eq (nonarchEigenModuli_antitone A) hs
    ((multiset_ofFn_nonarchEigenModuli A).trans hm.symm)

/-- Nonarchimedean eigenvalue moduli are invariant under matrix similarity `h * A * h⁻¹`. -/
theorem nonarchEigenModuli_conj {n : ℕ} (h : GL (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (i : Fin n) : nonarchEigenModuli (h.1 * A * (h⁻¹).1) i = nonarchEigenModuli A i := by
  have hchar : ((h.1 * A * (h⁻¹).1).map (algebraMap K (AlgebraicClosure K))).charpoly =
      (A.map (algebraMap K (AlgebraicClosure K))).charpoly := by
    simp only [Matrix.map_mul]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one (algebraMap K (AlgebraicClosure K)) (map_zero _) (map_one _), Matrix.one_mul]
  have hm : nonarchEigenModuliMultiset (h.1 * A * (h⁻¹).1) = nonarchEigenModuliMultiset A := by
    unfold nonarchEigenModuliMultiset; rw [hchar]
  exact congrFun (nonarchEigenModuli_eq_of_multiset (nonarchEigenModuli_antitone A)
    ((multiset_ofFn_nonarchEigenModuli A).trans hm.symm)) i

private lemma nonarchEigenModuliMultiset_of_conj_isUpperTriangular {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {P : GL (Fin n) (AlgebraicClosure K)}
    {T : Matrix (Fin n) (Fin n) (AlgebraicClosure K)} (hT : T.IsUpperTriangular)
    (hconj : P.1 * A.map (algebraMap K (AlgebraicClosure K)) * (P⁻¹).1 = T) :
    let _ := TauCeti.algebraicExtensionNormedField K (AlgebraicClosure K)
    nonarchEigenModuliMultiset A = Finset.univ.val.map (fun i ↦ ‖T i i‖) := by
  let _ := TauCeti.algebraicExtensionNormedField K (AlgebraicClosure K)
  have hchar : (A.map (algebraMap K (AlgebraicClosure K))).charpoly = T.charpoly := by
    rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hroots : T.charpoly.roots = Finset.univ.val.map (fun i ↦ T i i) := by
    rw [Matrix.charpoly_of_isUpperTriangular T hT]
    have hne : (∏ i : Fin n, (Polynomial.X - Polynomial.C (T i i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (T i i)
    rw [Polynomial.roots_prod _ _ hne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [nonarchEigenModuliMultiset, hchar, hroots, Multiset.map_map]; rfl

/-- The nonarchimedean eigenvalue moduli of a diagonal matrix are the antitone sort of the
normalized absolute values of its diagonal entries. -/
theorem nonarchEigenModuli_diagonal {n : ℕ} (d : Fin n → K) :
    let f : Fin n → ℝ := fun i ↦ (TauCeti.normalizedAbsoluteValue K (d i) : ℝ)
    nonarchEigenModuli (diagonal d) = f ∘ Tuple.sortDesc f := by
  intro f
  let _ := TauCeti.algebraicExtensionNormedField K (AlgebraicClosure K)
  have hmap : (diagonal d).map (algebraMap K (AlgebraicClosure K)) =
      diagonal (fun i ↦ algebraMap K (AlgebraicClosure K) (d i)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hm := nonarchEigenModuliMultiset_of_conj_isUpperTriangular (A := diagonal d) (P := 1)
    (Matrix.blockTriangular_diagonal (fun i ↦ algebraMap K (AlgebraicClosure K) (d i)))
    (by simp [hmap])
  have hm' : nonarchEigenModuliMultiset (diagonal d) = Finset.univ.val.map f := by
    refine hm.trans (congrArg (Multiset.map · Finset.univ.val) ?_)
    funext i; simp [f, TauCeti.algebraicExtensionNormedField_norm_algebraMap]
  refine nonarchEigenModuli_eq_of_multiset (Tuple.antitone_sortDesc f) ?_
  rw [hm', multiset_ofFn_eq_univ_map, ← Multiset.map_map, multiset_map_perm_univ]

/-- When a diagonal matrix already has antitone diagonal norms, its nonarchimedean eigenvalue
moduli are simply those diagonal norms. -/
theorem nonarchEigenModuli_diagonal_of_antitone {n : ℕ} {d : Fin n → K}
    (hd : Antitone (fun i ↦ (TauCeti.normalizedAbsoluteValue K (d i) : ℝ))) (i : Fin n) :
    nonarchEigenModuli (diagonal d) i = (TauCeti.normalizedAbsoluteValue K (d i) : ℝ) := by
  set f : Fin n → ℝ := fun j ↦ (TauCeti.normalizedAbsoluteValue K (d j) : ℝ)
  have hsort : f ∘ Tuple.sortDesc f = f := by
    refine antitone_eq_of_multiset_eq (Tuple.antitone_sortDesc f) hd ?_
    rw [multiset_ofFn_eq_univ_map, multiset_ofFn_eq_univ_map, ← Multiset.map_map,
      multiset_map_perm_univ]
  exact congrFun ((nonarchEigenModuli_diagonal d).trans hsort) i

/-- The product of all nonarchimedean eigenvalue moduli of `A` equals `‖A.det‖`. -/
theorem prod_nonarchEigenModuli_eq_norm_det {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    let _ := TauCeti.normalizedNormedField K
    ∏ i : Fin n, nonarchEigenModuli A i = ‖A.det‖ := by
  let _ := TauCeti.normalizedNormedField K
  let _ := TauCeti.algebraicExtensionNormedField K (AlgebraicClosure K)
  have hprod : ∏ i : Fin n, nonarchEigenModuli A i = (nonarchEigenModuliMultiset A).prod := by
    rw [← multiset_ofFn_nonarchEigenModuli, Multiset.prod_coe, List.prod_ofFn]
  rw [hprod, nonarchEigenModuliMultiset, ← norm_multiset_prod, ← Matrix.det_eq_prod_roots_charpoly]
  have hmap : A.map (algebraMap K (AlgebraicClosure K)) =
      (algebraMap K (AlgebraicClosure K)).mapMatrix A := rfl
  rw [hmap, ← RingHom.map_det, TauCeti.algebraicExtensionNormedField_norm_algebraMap]; rfl

/-- Every nonarchimedean eigenvalue modulus of an invertible matrix is strictly positive. -/
theorem nonarchEigenModuli_pos_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : IsUnit A) (i : Fin n) : 0 < nonarchEigenModuli A i := by
  let _ := TauCeti.normalizedNormedField K
  have hprod : ∏ j : Fin n, nonarchEigenModuli A j ≠ 0 := by
    rw [prod_nonarchEigenModuli_eq_norm_det]
    exact norm_ne_zero_iff.mpr ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  exact lt_of_le_of_ne (nonarchEigenModuli_nonneg A i)
    (Ne.symm fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0))

private lemma map_pow_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) : (A ^ m).map φ = (A.map φ) ^ m := by
  change φ.mapMatrix (A ^ m) = (φ.mapMatrix A) ^ m
  exact map_pow φ.mapMatrix A m

private lemma conj_pow_eq {R : Type*} [CommRing R] {n : ℕ} (P : GL (Fin n) R)
    (A T : Matrix (Fin n) (Fin n) R) (h : P.1 * A * (P⁻¹).1 = T) (m : ℕ) :
    P.1 * (A ^ m) * (P⁻¹).1 = T ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih, ← h]
    calc P.1 * (A ^ m * A) * (P⁻¹).1
          = (P.1 * A ^ m * ((P⁻¹).1 * P.1)) * A * (P⁻¹).1 := by
            rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (P.1 * A ^ m * (P⁻¹).1) * (P.1 * A * (P⁻¹).1) := by simp only [Matrix.mul_assoc]

/-- **Power law for nonarchimedean eigenvalue moduli.** For every `m : ℕ`,
`nonarchEigenModuli (A ^ m) i = (nonarchEigenModuli A i) ^ m`. -/
theorem nonarchEigenModuli_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (m : ℕ) (i : Fin n) :
    nonarchEigenModuli (A ^ m) i = (nonarchEigenModuli A i) ^ m := by
  let _ := TauCeti.algebraicExtensionNormedField K (AlgebraicClosure K)
  obtain ⟨P, T, hT, hconj⟩ := exists_conj_isUpperTriangular
    (A.map (algebraMap K (AlgebraicClosure K)))
  have hconj_pow : P.1 * (A ^ m).map (algebraMap K (AlgebraicClosure K)) * (P⁻¹).1 = T ^ m := by
    rw [map_pow_eq]; exact conj_pow_eq P _ T hconj m
  have hm_rel : nonarchEigenModuliMultiset (A ^ m) =
      (nonarchEigenModuliMultiset A).map (· ^ m) := by
    rw [nonarchEigenModuliMultiset_of_conj_isUpperTriangular (hT.pow m) hconj_pow,
      nonarchEigenModuliMultiset_of_conj_isUpperTriangular hT hconj, Multiset.map_map]
    refine congrArg (Multiset.map · Finset.univ.val) (funext fun j ↦ ?_)
    simp [Matrix.pow_apply_diag_of_isUpperTriangular hT m j]
  have hanti : Antitone (fun j ↦ (nonarchEigenModuli A j) ^ m) := fun a b hab ↦
    pow_le_pow_left₀ (nonarchEigenModuli_nonneg A b) (nonarchEigenModuli_antitone A hab) m
  refine congrFun (nonarchEigenModuli_eq_of_multiset hanti ?_) i
  rw [hm_rel, ← multiset_ofFn_nonarchEigenModuli A, multiset_ofFn_eq_univ_map,
    multiset_ofFn_eq_univ_map, Multiset.map_map]; rfl

/-- **Inversion law for nonarchimedean eigenvalue moduli.** For `g : GL (Fin n) K`,
`nonarchEigenModuli (g⁻¹).1 i = (nonarchEigenModuli g.1 i.rev)⁻¹`. -/
theorem nonarchEigenModuli_inv {n : ℕ} (g : GL (Fin n) K) (i : Fin n) :
    nonarchEigenModuli (g⁻¹).1 i = (nonarchEigenModuli g.1 i.rev)⁻¹ := by
  let _ := TauCeti.algebraicExtensionNormedField K (AlgebraicClosure K)
  obtain ⟨P, T, hT, hconj⟩ := exists_conj_isUpperTriangular
    (g.1.map (algebraMap K (AlgebraicClosure K)))
  have hT_unit : IsUnit T := hconj ▸
    (P.isUnit.mul (g.isUnit.map (algebraMap K (AlgebraicClosure K)).mapMatrix)).mul P⁻¹.isUnit
  have _ : Invertible T := hT_unit.invertible
  have hTinv : T⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hT
  have hTinv_diag : ∀ j : Fin n, T⁻¹ j j = (T j j)⁻¹ := fun j ↦
    eq_inv_of_mul_eq_one_left (Matrix.inv_apply_diag_mul_of_isUpperTriangular hT j)
  have hconj_inv : P.1 * (g⁻¹).1.map (algebraMap K (AlgebraicClosure K)) * (P⁻¹).1 = T⁻¹ := by
    have hmul : T * (P.1 * (g⁻¹).1.map (algebraMap K (AlgebraicClosure K)) * (P⁻¹).1) = 1 := by
      rw [← hconj]
      calc P.1 * g.1.map (algebraMap K (AlgebraicClosure K)) * (P⁻¹).1 *
              (P.1 * (g⁻¹).1.map (algebraMap K (AlgebraicClosure K)) * (P⁻¹).1)
            = P.1 * ((g.1 * (g⁻¹).1).map (algebraMap K (AlgebraicClosure K))) * (P⁻¹).1 := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (P⁻¹).1 P.1, Units.inv_mul,
                Matrix.one_mul, Matrix.map_mul]
        _ = 1 := by
              rw [Units.mul_inv,
                Matrix.map_one (algebraMap K (AlgebraicClosure K)) (map_zero _) (map_one _),
                Matrix.mul_one, Units.mul_inv]
    have hTleft := Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT_unit)
    rw [← Matrix.one_mul (_ * _ * _), ← hTleft, Matrix.mul_assoc, hmul, Matrix.mul_one]
  have hm_rel : nonarchEigenModuliMultiset (g⁻¹).1 =
      (nonarchEigenModuliMultiset g.1).map (·⁻¹) := by
    rw [nonarchEigenModuliMultiset_of_conj_isUpperTriangular hTinv hconj_inv,
      nonarchEigenModuliMultiset_of_conj_isUpperTriangular hT hconj, Multiset.map_map]
    refine congrArg (Multiset.map · Finset.univ.val) (funext fun j ↦ ?_)
    simp [hTinv_diag j]
  have hanti : Antitone (fun j : Fin n ↦ (nonarchEigenModuli g.1 j.rev)⁻¹) := fun a b hab ↦ by
    have hpos := nonarchEigenModuli_pos_of_isUnit g.isUnit a.rev
    have hrev : b.rev ≤ a.rev := Fin.rev_le_rev.mpr hab
    exact (inv_le_inv₀ (lt_of_lt_of_le hpos (nonarchEigenModuli_antitone g.1 hrev)) hpos).mpr
      (nonarchEigenModuli_antitone g.1 hrev)
  refine congrFun (nonarchEigenModuli_eq_of_multiset hanti ?_) i
  rw [hm_rel, ← multiset_ofFn_nonarchEigenModuli g.1, multiset_ofFn_eq_univ_map,
    multiset_ofFn_eq_univ_map, Multiset.map_map]
  change Finset.univ.val.map ((fun j ↦ (nonarchEigenModuli g.1 j)⁻¹) ∘ Fin.revPerm) = _
  rw [← Multiset.map_map, multiset_map_perm_univ]; rfl

/-- A matrix `g : GL (Fin n) K` is `j`-proximal (`1 ≤ j < n`) if its `j`-th largest eigenvalue
modulus is strictly larger than its `(j + 1)`-th largest (0-indexed: `ℓ_j < ℓ_{j-1}`). -/
def IsNonarchProximal (j : ℕ) {n : ℕ} (g : GL (Fin n) K) : Prop :=
  ∃ (hj1 : 1 ≤ j) (hjn : j < n),
    nonarchEigenModuli g.1 ⟨j, hjn⟩ < nonarchEigenModuli g.1 ⟨j - 1, by omega⟩

/-- Definitional formula for `Matrix.IsNonarchProximal`. -/
theorem isNonarchProximal_def (j : ℕ) {n : ℕ} (g : GL (Fin n) K) :
    IsNonarchProximal j g ↔
      ∃ (hj1 : 1 ≤ j) (hjn : j < n),
        nonarchEigenModuli g.1 ⟨j, hjn⟩ < nonarchEigenModuli g.1 ⟨j - 1, by omega⟩ :=
  Iff.rfl

/-- Characterization of `Matrix.IsNonarchProximal`. -/
@[simp, grind =]
theorem isNonarchProximal_iff (j : ℕ) {n : ℕ} (g : GL (Fin n) K) :
    IsNonarchProximal j g ↔
      ∃ (hj1 : 1 ≤ j) (hjn : j < n),
        nonarchEigenModuli g.1 ⟨j, hjn⟩ < nonarchEigenModuli g.1 ⟨j - 1, by omega⟩ :=
  Iff.rfl

/-- A matrix `g : GL (Fin n) K` is `j`-biproximal if both `g` and `g⁻¹` are `j`-proximal. -/
def IsNonarchBiproximal (j : ℕ) {n : ℕ} (g : GL (Fin n) K) : Prop :=
  IsNonarchProximal j g ∧ IsNonarchProximal j g⁻¹

/-- Definitional formula for `Matrix.IsNonarchBiproximal`. -/
theorem isNonarchBiproximal_def (j : ℕ) {n : ℕ} (g : GL (Fin n) K) :
    IsNonarchBiproximal j g ↔ IsNonarchProximal j g ∧ IsNonarchProximal j g⁻¹ :=
  Iff.rfl

/-- Characterization of `Matrix.IsNonarchBiproximal`. -/
@[simp, grind =]
theorem isNonarchBiproximal_iff (j : ℕ) {n : ℕ} (g : GL (Fin n) K) :
    IsNonarchBiproximal j g ↔ IsNonarchProximal j g ∧ IsNonarchProximal j g⁻¹ :=
  Iff.rfl

/-- `IsNonarchProximal` is invariant under conjugation. -/
theorem isNonarchProximal_conj (j : ℕ) {n : ℕ} (h g : GL (Fin n) K) :
    IsNonarchProximal j (h * g * h⁻¹) ↔ IsNonarchProximal j g := by
  simp only [isNonarchProximal_iff, Units.val_mul, nonarchEigenModuli_conj]

/-- `IsNonarchBiproximal` is symmetric under inversion. -/
theorem isNonarchBiproximal_inv_iff (j : ℕ) {n : ℕ} (g : GL (Fin n) K) :
    IsNonarchBiproximal j g⁻¹ ↔ IsNonarchBiproximal j g := by
  simp only [isNonarchBiproximal_iff, inv_inv, and_comm]

/-- `IsNonarchBiproximal` is invariant under conjugation. -/
theorem isNonarchBiproximal_conj (j : ℕ) {n : ℕ} (h g : GL (Fin n) K) :
    IsNonarchBiproximal j (h * g * h⁻¹) ↔ IsNonarchBiproximal j g := by
  have hinv : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
  rw [isNonarchBiproximal_iff, isNonarchBiproximal_iff, hinv,
    isNonarchProximal_conj, isNonarchProximal_conj]

end NonarchEigenModuli

/-! ### Nonarchimedean Benoist limit formula and proximality criterion -/

section BenoistLimit

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma exists_upperTriangular_scaling {m : ℕ}
    (T : Matrix (Fin m) (Fin m) (AlgebraicClosure K)) (hT : T.IsUpperTriangular)
    {M : ℝ} (hM_pos : 0 < M)
    (hdiag_le : ∀ i : Fin m,
      let _ := TauCeti.algebraicExtensionNormedField K (AlgebraicClosure K); ‖T i i‖ ≤ M)
    (hdiag_eq : ∃ i₀ : Fin m,
      let _ := TauCeti.algebraicExtensionNormedField K (AlgebraicClosure K); ‖T i₀ i₀‖ = M) :
    ∃ (D Dinv : Matrix (Fin m) (Fin m) (AlgebraicClosure K)),
      Dinv * D = 1 ∧ D * Dinv = 1 ∧
      ∀ p : ℕ, 1 ≤ p →
        let _ := TauCeti.algebraicExtensionNormedField K (AlgebraicClosure K)
        ‖(Dinv * T * D) ^ p‖ = M ^ p := by
  let L := AlgebraicClosure K
  let _ := TauCeti.algebraicExtensionNormedField K L
  have := TauCeti.algebraicExtensionNormedField_isUltrametricDist K L
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer K
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
  have hπ_lt : ‖algebraMap K L (π : K)‖ < 1 := by
    rw [TauCeti.algebraicExtensionNormedField_norm_algebraMap, ← hϖπ,
      TauCeti.normalizedAbsoluteValue_irreducible hϖ]
    have hq : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
    push_cast; exact inv_lt_one_of_one_lt₀ hq
  have hpos : 0 < M / (‖T‖ + 1) := div_pos hM_pos (by linarith [norm_nonneg T])
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hpos hπ_lt
  set δ : L := (algebraMap K L (π : K)) ^ r
  have hδ0 : δ ≠ 0 := pow_ne_zero r ((map_ne_zero _).mpr π.ne_zero)
  have hδ_le1 : ‖δ‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ_lt.le
  have hδ_bound : ‖δ‖ * ‖T‖ ≤ M := by
    rw [norm_pow]
    calc ‖algebraMap K L (π : K)‖ ^ r * ‖T‖
          ≤ (M / (‖T‖ + 1)) * (‖T‖ + 1) := mul_le_mul hr.le (by linarith) (norm_nonneg _) hpos.le
      _ = M := div_mul_cancel₀ M (by linarith [norm_nonneg T])
  let D : Matrix (Fin m) (Fin m) L := diagonal (fun i ↦ δ ^ i.1)
  let Dinv : Matrix (Fin m) (Fin m) L := diagonal (fun i ↦ (δ ^ i.1)⁻¹)
  have hDD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j
    · subst h; simp [inv_mul_cancel₀ (pow_ne_zero i.1 hδ0)]
    · simp [Matrix.one_apply_ne h, h]
  have hDD' : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j
    · subst h; simp [mul_inv_cancel₀ (pow_ne_zero i.1 hδ0)]
    · simp [Matrix.one_apply_ne h, h]
  set U := Dinv * T * D
  have hU_entry : ∀ i j : Fin m, U i j = (δ ^ i.1)⁻¹ * T i j * δ ^ j.1 := fun i j ↦ by
    simp [U, D, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hU_tri : U.IsUpperTriangular := fun i j hij ↦ by rw [hU_entry, hT hij, mul_zero, zero_mul]
  have hU_diag : ∀ i : Fin m, U i i = T i i := fun i ↦ by
    rw [hU_entry, mul_comm _ (T i i), mul_assoc, inv_mul_cancel₀ (pow_ne_zero i.1 hδ0), mul_one]
  have hU_norm : ‖U‖ ≤ M := (Matrix.norm_le_iff hM_pos.le).mpr fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hpow : (δ ^ i.1)⁻¹ * δ ^ j.1 = δ ^ (j.1 - i.1) := by
        rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero i.1 hδ0), ← pow_add,
          Nat.add_sub_of_le (Fin.le_def.mp hij.le)]
      rw [hU_entry, mul_right_comm, hpow, norm_mul, norm_pow]
      calc ‖δ‖ ^ (j.1 - i.1) * ‖T i j‖ ≤ ‖δ‖ ^ 1 * ‖T‖ :=
            mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hδ_le1 (by omega))
              (Matrix.norm_apply_le_norm T) (norm_nonneg _) (by positivity)
        _ ≤ M := by simpa using hδ_bound
    · rw [hU_diag i]; exact hdiag_le i
    · rw [hU_tri hij, norm_zero]; exact hM_pos.le
  refine ⟨D, Dinv, hDD, hDD', fun p hp ↦ le_antisymm
    ((norm_pow_le_of_isUltrametricDist U hp).trans (pow_le_pow_left₀ (norm_nonneg U) hU_norm p)) ?_⟩
  obtain ⟨i₀, hi₀⟩ := hdiag_eq
  calc M ^ p = ‖T i₀ i₀‖ ^ p := by rw [hi₀]
    _ = ‖(U ^ p) i₀ i₀‖ := by
          rw [Matrix.pow_apply_diag_of_isUpperTriangular hU_tri p i₀, hU_diag i₀, norm_pow]
    _ ≤ ‖U ^ p‖ := Matrix.norm_apply_le_norm (U ^ p)

private lemma maxMinorNorm_eq_norm_compound_map_algClosure (k : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    let _ := TauCeti.algebraicExtensionNormedField K (AlgebraicClosure K)
    maxMinorNorm k A = ‖Matrix.compound k (A.map (algebraMap K (AlgebraicClosure K)))‖ := by
  let L := AlgebraicClosure K
  let _ := TauCeti.normalizedNormedField K
  let _ := TauCeti.algebraicExtensionNormedField K L
  rw [maxMinorNorm_eq_norm_compound, ← Matrix.map_compound]
  refine le_antisymm ((Matrix.norm_le_iff (norm_nonneg _)).mpr fun r c ↦ ?_)
    ((Matrix.norm_le_iff (norm_nonneg _)).mpr fun r c ↦ ?_)
  · have h := Matrix.norm_apply_le_norm ((Matrix.compound k A).map (algebraMap K L))
      (i := r) (j := c)
    rwa [Matrix.map_apply, TauCeti.algebraicExtensionNormedField_norm_algebraMap,
      ← TauCeti.normalizedNormedField_norm_def] at h
  · rw [Matrix.map_apply, TauCeti.algebraicExtensionNormedField_norm_algebraMap,
      ← TauCeti.normalizedNormedField_norm_def]
    exact Matrix.norm_apply_le_norm (Matrix.compound k A)

private lemma exists_compound_upperTriangular_bounds {n : ℕ} (g : GL (Fin n) K) {k : ℕ}
    (hk : k ≤ n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℕ, 1 ≤ p →
      C⁻¹ * (∏ j : Fin k, nonarchEigenModuli g.1 (Fin.castLE hk j)) ^ p ≤
        maxMinorNorm k (g.1 ^ p) ∧
      maxMinorNorm k (g.1 ^ p) ≤
        C * (∏ j : Fin k, nonarchEigenModuli g.1 (Fin.castLE hk j)) ^ p := by
  let L := AlgebraicClosure K
  let _ := TauCeti.algebraicExtensionNormedField K L
  have := TauCeti.algebraicExtensionNormedField_isUltrametricDist K L
  set Mk : ℝ := ∏ j : Fin k, nonarchEigenModuli g.1 (Fin.castLE hk j)
  have hMk_pos : 0 < Mk := Finset.prod_pos fun j _ ↦ nonarchEigenModuli_pos_of_isUnit g.isUnit _
  obtain ⟨P, T, hT, hconj⟩ := exists_conj_isUpperTriangular (g.1.map (algebraMap K L))
  let _ : LinearOrder (Fin k ↪o Fin n) :=
    LinearOrder.lift' (fun e : Fin k ↪o Fin n ↦ toLex (e : Fin k → Fin n))
      (fun a b h ↦ by ext i; exact congrArg Fin.val (congrFun (toLex.injective h) i))
  let equiv : (Fin k ↪o Fin n) ≃ Fin (n.choose k) :=
    Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv n k)
  let ordIso : Fin (n.choose k) ≃o (Fin k ↪o Fin n) := Fintype.orderIsoFinOfCardEq
    (Fin k ↪o Fin n) (by rw [Fintype.card_congr equiv, Fintype.card_fin])
  let σ : Equiv.Perm (Fin (n.choose k)) := ordIso.toEquiv.trans equiv
  set Tk := permMat L σ * Matrix.compound k T * permMat L σ.symm
  have hTk_entry : ∀ i j : Fin (n.choose k),
      Tk i j = (T.submatrix (ordIso i) (ordIso j)).det := fun i j ↦ by
    rw [show Tk = (Matrix.compound k T).submatrix σ σ from permMat_mul_mul_permMat_symm σ _,
      Matrix.submatrix_apply, Matrix.compound_apply]
    change (T.submatrix (equiv.symm (equiv (ordIso i))) (equiv.symm (equiv (ordIso j)))).det = _
    rw [equiv.symm_apply_apply, equiv.symm_apply_apply]
  have hTk_tri : Tk.IsUpperTriangular := fun i j hij ↦ by
    rw [hTk_entry]
    obtain ⟨t, -, ht⟩ := show toLex ((ordIso j : Fin k ↪o Fin n) : Fin k → Fin n) <
        toLex ((ordIso i : Fin k ↪o Fin n) : Fin k → Fin n) from ordIso.strictMono hij
    exact det_submatrix_eq_zero_of_isUpperTriangular_of_lt hT ht
  have hTk_diag : ∀ i : Fin (n.choose k),
      ‖Tk i i‖ = ∏ t : Fin k, ‖T (ordIso i t) (ordIso i t)‖ := fun i ↦ by
    have hsub_tri : (T.submatrix (ordIso i) (ordIso i)).IsUpperTriangular :=
      fun a b hab ↦ hT ((ordIso i).strictMono hab)
    rw [hTk_entry, Matrix.det_of_isUpperTriangular hsub_tri, norm_prod]; rfl
  let τ : Equiv.Perm (Fin n) := Tuple.sortDesc (fun i ↦ ‖T i i‖)
  have hT_sort : ∀ i : Fin n, ‖T (τ i) (τ i)‖ = nonarchEigenModuli g.1 i := fun i ↦
    (congrFun (nonarchEigenModuli_eq_of_multiset (Tuple.antitone_sortDesc (fun i ↦ ‖T i i‖)) <| by
      rw [nonarchEigenModuliMultiset_of_conj_isUpperTriangular hT hconj,
        multiset_ofFn_eq_univ_map, ← Multiset.map_map, multiset_map_perm_univ]) i).symm
  have hdiag_le : ∀ i : Fin (n.choose k), ‖Tk i i‖ ≤ Mk := fun i ↦ by
    rw [hTk_diag]
    have hinj : Function.Injective (fun t : Fin k ↦ τ.symm (ordIso i t)) :=
      fun _ _ h ↦ (ordIso i).injective (τ.symm.injective h)
    rw [show ∏ t : Fin k, ‖T (ordIso i t) (ordIso i t)‖ =
        ∏ x ∈ Finset.univ.image (fun t : Fin k ↦ τ.symm (ordIso i t)),
          nonarchEigenModuli g.1 x by
      rw [Finset.prod_image (fun _ _ _ _ hab ↦ hinj hab)]
      exact Finset.prod_congr rfl fun t _ ↦ by rw [← hT_sort, Equiv.apply_symm_apply]]
    exact prod_finset_le_prefix_prod_of_antitone hk (nonarchEigenModuli_nonneg g.1)
      (nonarchEigenModuli_antitone g.1)
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin])
  have hdiag_eq : ∃ i₀ : Fin (n.choose k), ‖Tk i₀ i₀‖ = Mk := by
    have hinj : Function.Injective (fun j : Fin k ↦ τ (Fin.castLE hk j)) :=
      fun _ _ h ↦ Fin.castLE_injective hk (τ.injective h)
    let s₀ : Finset (Fin n) := Finset.univ.image (fun j : Fin k ↦ τ (Fin.castLE hk j))
    have hs₀ : s₀.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let e₀ : Fin k ↪o Fin n :=
      (s₀.orderIsoOfFin hs₀).toOrderEmbedding.trans (OrderEmbedding.subtype _)
    refine ⟨ordIso.symm e₀, ?_⟩
    rw [hTk_diag, ordIso.apply_symm_apply, show ∏ t : Fin k, ‖T (e₀ t) (e₀ t)‖ =
        ∏ x ∈ s₀, ‖T x x‖ by
      rw [← Finset.prod_coe_sort s₀ (fun x ↦ ‖T x x‖)]
      exact (s₀.orderIsoOfFin hs₀).toEquiv.prod_comp (fun x : s₀ ↦ ‖T x.1 x.1‖),
      Finset.prod_image (fun _ _ _ _ hab ↦ hinj hab)]
    exact Finset.prod_congr rfl fun j _ ↦ hT_sort (Fin.castLE hk j)
  obtain ⟨D, Dinv, hDD, hDD', hUpow⟩ :=
    exists_upperTriangular_scaling Tk hTk_tri hMk_pos hdiag_le hdiag_eq
  set W := Dinv * permMat L σ * Matrix.compound k P.1
  set Winv := Matrix.compound k (P⁻¹).1 * permMat L σ.symm * D
  have hWW : W * Winv = 1 := by
    calc W * Winv = Dinv * (permMat L σ * permMat L σ.symm) * D := by
            simp only [W, Winv, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.compound k P.1),
              ← Matrix.compound_mul, Units.mul_inv, Matrix.compound_one, Matrix.one_mul]
      _ = 1 := by rw [permMat_mul_permMat_symm, Matrix.mul_one, hDD]
  have hWinvW : Winv * W = 1 := by
    have hσ' : permMat L σ.symm * permMat L σ = 1 := by simpa using permMat_mul_permMat_symm σ.symm
    calc Winv * W = Matrix.compound k (P⁻¹).1 * (permMat L σ.symm * permMat L σ) *
            Matrix.compound k P.1 := by
            simp only [W, Winv, Matrix.mul_assoc, ← Matrix.mul_assoc D Dinv, hDD', Matrix.one_mul]
      _ = 1 := by
            rw [hσ', Matrix.mul_one, ← Matrix.compound_mul, Units.inv_mul, Matrix.compound_one]
  have hC_ge1 : (1 : ℝ) ≤ ‖W‖ * ‖Winv‖ := by
    have : Nonempty (Fin (n.choose k)) := ⟨⟨0, Nat.choose_pos hk⟩⟩
    calc (1 : ℝ) = ‖W * Winv‖ := by rw [hWW, norm_one_eq_one_of_nonempty]
      _ ≤ ‖W‖ * ‖Winv‖ := norm_mul_le_of_isUltrametricDist W Winv
  have hconj_comp : ∀ p : ℕ,
      W * Matrix.compound k ((g.1 ^ p).map (algebraMap K L)) * Winv = (Dinv * Tk * D) ^ p :=
    fun p ↦ by
      have h1 : W * Matrix.compound k (g.1.map (algebraMap K L)) * Winv = Dinv * Tk * D := by
        calc W * Matrix.compound k (g.1.map (algebraMap K L)) * Winv
              = Dinv * permMat L σ * (Matrix.compound k P.1 *
                  Matrix.compound k (g.1.map (algebraMap K L)) * Matrix.compound k (P⁻¹).1) *
                  permMat L σ.symm * D := by simp only [W, Winv, Matrix.mul_assoc]
          _ = Dinv * Tk * D := by
                rw [← Matrix.compound_mul, ← Matrix.compound_mul, hconj]
                simp only [Tk, Matrix.mul_assoc]
      have hpow : Matrix.compound k ((g.1 ^ p).map (algebraMap K L)) =
          (Matrix.compound k (g.1.map (algebraMap K L))) ^ p := by
        rw [map_pow_eq]
        induction p with
        | zero => simp | succ p ih => rw [pow_succ, pow_succ, Matrix.compound_mul, ih]
      rw [hpow]; exact conj_pow_eq (⟨W, Winv, hWW, hWinvW⟩ : GL (Fin (n.choose k)) L) _ _ h1 p
  refine ⟨‖W‖ * ‖Winv‖, hC_ge1, fun p hp ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one hC_ge1), ← hUpow p hp, ← hconj_comp p,
      maxMinorNorm_eq_norm_compound_map_algClosure]
    calc ‖W * Matrix.compound k ((g.1 ^ p).map (algebraMap K L)) * Winv‖
          ≤ ‖W‖ * ‖Matrix.compound k ((g.1 ^ p).map (algebraMap K L))‖ * ‖Winv‖ :=
            (norm_mul_le_of_isUltrametricDist _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le_of_isUltrametricDist _ _) (norm_nonneg _))
      _ = (‖W‖ * ‖Winv‖) * ‖Matrix.compound k ((g.1 ^ p).map (algebraMap K L))‖ := by ring
  · have hrec : Matrix.compound k ((g.1 ^ p).map (algebraMap K L)) =
        Winv * (Dinv * Tk * D) ^ p * W := by
      rw [← hconj_comp p]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Winv W, hWinvW, Matrix.one_mul,
        Matrix.mul_one]
    rw [maxMinorNorm_eq_norm_compound_map_algClosure, hrec]
    calc ‖Winv * (Dinv * Tk * D) ^ p * W‖
          ≤ ‖Winv‖ * ‖(Dinv * Tk * D) ^ p‖ * ‖W‖ :=
            (norm_mul_le_of_isUltrametricDist _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le_of_isUltrametricDist _ _) (norm_nonneg _))
      _ = (‖W‖ * ‖Winv‖) * Mk ^ p := by rw [hUpow p hp]; ring

/-- **Benoist limit formula for maximal minor norms.** For `g : GL (Fin n) K` and `k ≤ n`,
`(maxMinorNorm k (g.1 ^ m)) ^ (m : ℝ)⁻¹` converges to the product of the first `k` eigenvalue
moduli of `g`. -/
theorem tendsto_maxMinorNorm_pow_root {n : ℕ} (g : GL (Fin n) K) {k : ℕ} (hk : k ≤ n) :
    Tendsto (fun m : ℕ ↦ (maxMinorNorm k (g.1 ^ m)) ^ ((m : ℝ)⁻¹)) atTop
      (nhds (∏ j : Fin k, nonarchEigenModuli g.1 (Fin.castLE hk j))) := by
  set Mk : ℝ := ∏ j : Fin k, nonarchEigenModuli g.1 (Fin.castLE hk j)
  have hMk_pos : 0 < Mk := Finset.prod_pos fun j _ ↦ nonarchEigenModuli_pos_of_isUnit g.isUnit _
  obtain ⟨C, hC_ge1, hbounds⟩ := exists_compound_upperTriangular_bounds g hk
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  have hrpow_eq : ∀ {a : ℝ} {m : ℕ}, 0 ≤ a → 1 ≤ m →
      (a * Mk ^ m) ^ ((m : ℝ)⁻¹) = a ^ ((m : ℝ)⁻¹) * Mk := fun {a m} ha hm ↦ by
    rw [Real.mul_rpow ha (pow_nonneg hMk_pos.le m), ← Real.rpow_natCast Mk m,
      ← Real.rpow_mul hMk_pos.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [one_mul] using (tendsto_rpow_inv_nat (inv_pos.mpr hC_pos)).mul_const Mk)
    (by simpa [one_mul] using (tendsto_rpow_inv_nat hC_pos).mul_const Mk) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [← hrpow_eq (inv_nonneg.mpr hC_pos.le) hm]
    exact Real.rpow_le_rpow (by positivity) (hbounds m hm).1 (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [← hrpow_eq hC_pos.le hm]
    exact Real.rpow_le_rpow (maxMinorNorm_nonneg k _) (hbounds m hm).2 (by positivity)

/-- **Nonarchimedean Benoist limit formula.** For every `g : GL (Fin n) K` and `i : Fin n`,
`(nonarchSingularValues (g.1 ^ m) i) ^ (m : ℝ)⁻¹ → nonarchEigenModuli g.1 i` as `m → ∞`. -/
theorem tendsto_nonarchSingularValues_pow_root {n : ℕ} (g : GL (Fin n) K) (i : Fin n) :
    Tendsto (fun m : ℕ ↦ (nonarchSingularValues (g.1 ^ m) i) ^ ((m : ℝ)⁻¹)) atTop
      (nhds (nonarchEigenModuli g.1 i)) := by
  have hlt : i.1 ≤ n := i.2.le; have hsucc : i.1 + 1 ≤ n := i.2
  have hden_pos : 0 < ∏ j : Fin i.1, nonarchEigenModuli g.1 (Fin.castLE hlt j) :=
    Finset.prod_pos fun j _ ↦ nonarchEigenModuli_pos_of_isUnit g.isUnit _
  have hdiv := (tendsto_maxMinorNorm_pow_root g hsucc).div
    (tendsto_maxMinorNorm_pow_root g hlt) hden_pos.ne'
  have hlast : Fin.castLE hsucc (Fin.last i.1) = i := Fin.ext rfl
  rw [show (∏ j : Fin (i.1 + 1), nonarchEigenModuli g.1 (Fin.castLE hsucc j)) /
      (∏ j : Fin i.1, nonarchEigenModuli g.1 (Fin.castLE hlt j)) = nonarchEigenModuli g.1 i by
    rw [Fin.prod_univ_castSucc]; simp only [Fin.castLE_castSucc, hlast]
    exact mul_div_cancel_left₀ _ hden_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m _
  change (maxMinorNorm (i.1 + 1) (g.1 ^ m)) ^ ((m : ℝ)⁻¹) /
      (maxMinorNorm i.1 (g.1 ^ m)) ^ ((m : ℝ)⁻¹) = _
  rw [← Real.div_rpow (maxMinorNorm_nonneg _ _) (maxMinorNorm_nonneg _ _)]
  congr 1
  rw [← prod_nonarchSingularValues_take_eq_maxMinorNorm hsucc,
    ← prod_nonarchSingularValues_take_eq_maxMinorNorm hlt, Fin.prod_univ_castSucc]
  simp only [Fin.castLE_castSucc, hlast]
  have hpos_m : 0 < ∏ j : Fin i.1, nonarchSingularValues (g.1 ^ m) (Fin.castLE hlt j) :=
    Finset.prod_pos fun j _ ↦ nonarchSingularValues_pos_of_isUnit (g.isUnit.pow m) _
  exact mul_div_cancel_left₀ _ hpos_m.ne'

/-- **Exponential singular-value gap implies proximality.** If `1 ≤ j < n` and the ratio
`σ_{j-1}(g^m) / σ_j(g^m)` grows at least exponentially in `m`, then `g` is `j`-proximal. -/
theorem isNonarchProximal_of_exp_singularValue_gap {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (g : GL (Fin n) K)
    (hgap : ∃ c > 0, ∃ ε > 0, ∀ m : ℕ,
      c * Real.exp (ε * m) ≤
        nonarchSingularValues (g.1 ^ m) ⟨j - 1, by omega⟩ /
          nonarchSingularValues (g.1 ^ m) ⟨j, hjn⟩) :
    IsNonarchProximal j g := by
  obtain ⟨c, hc, ε, hε, hle⟩ := hgap
  have hden_pos : 0 < nonarchEigenModuli g.1 ⟨j, hjn⟩ :=
    nonarchEigenModuli_pos_of_isUnit g.isUnit ⟨j, hjn⟩
  have hlim_rhs : Tendsto (fun m : ℕ ↦
      (nonarchSingularValues (g.1 ^ m) ⟨j - 1, by omega⟩ /
        nonarchSingularValues (g.1 ^ m) ⟨j, hjn⟩) ^ ((m : ℝ)⁻¹)) atTop
      (nhds (nonarchEigenModuli g.1 ⟨j - 1, by omega⟩ / nonarchEigenModuli g.1 ⟨j, hjn⟩)) :=
    ((tendsto_nonarchSingularValues_pow_root g ⟨j - 1, by omega⟩).div
      (tendsto_nonarchSingularValues_pow_root g ⟨j, hjn⟩) hden_pos.ne').congr fun m ↦
      (Real.div_rpow (nonarchSingularValues_nonneg _ _) (nonarchSingularValues_nonneg _ _) _).symm
  have hle_ev : ∀ᶠ m : ℕ in atTop, c ^ ((m : ℝ)⁻¹) * Real.exp ε ≤
      (nonarchSingularValues (g.1 ^ m) ⟨j - 1, by omega⟩ /
        nonarchSingularValues (g.1 ^ m) ⟨j, hjn⟩) ^ ((m : ℝ)⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hpow := Real.rpow_le_rpow (by positivity) (hle m)
      (inv_nonneg.mpr (Nat.cast_nonneg m))
    rwa [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), mul_one] at hpow
  have hexp_le := le_of_tendsto_of_tendsto
    (by simpa [one_mul] using (tendsto_rpow_inv_nat hc).mul_const (Real.exp ε)) hlim_rhs hle_ev
  exact ⟨hj1, hjn, (one_lt_div hden_pos).mp (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hε) hexp_le)⟩

end BenoistLimit

/-! ### Concrete witnesses over `ℚ_[2]` -/

section PadicTwoWitnesses

private lemma normalizedAbsoluteValue_padicTwo_two :
    (TauCeti.normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2]) : ℝ) = (2 : ℝ)⁻¹ := by
  have hcoe : ((TauCeti.normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2]) : ℝ≥0) : ℝ) =
      (TauCeti.normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2]) : ℝ) := by norm_cast
  rw [← hcoe, Padic.normalizedAbsoluteValue_eq_nnnorm]; simpa using (Padic.norm_p (p := 2))

/-- Positive `ℚ_[2]` witness: `diag(1, 2) ∈ GL_2(ℚ_[2])` has singular values `1, 1/2` and is
`1`-biproximal. -/
theorem exists_isNonarchBiproximal_padicTwo :
    ∃ g : GL (Fin 2) ℚ_[2],
      nonarchSingularValues g.1 0 = 1 ∧ nonarchSingularValues g.1 1 = (2 : ℝ)⁻¹ ∧
        IsNonarchBiproximal 1 g := by
  let d : Fin 2 → ℚ_[2] := ![1, 2]
  let g : GL (Fin 2) ℚ_[2] := Matrix.nonsingInvUnit (diagonal d) (by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact isUnit_iff_ne_zero.mpr (by norm_num [d]))
  have h2 := normalizedAbsoluteValue_padicTwo_two
  have hlt21 : (TauCeti.normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2]) : ℝ) <
      (TauCeti.normalizedAbsoluteValue ℚ_[2] (1 : ℚ_[2]) : ℝ) := by
    rw [h2, map_one, NNRat.cast_one]; norm_num
  have hd : Antitone (fun i : Fin 2 ↦ (TauCeti.normalizedAbsoluteValue ℚ_[2] (d i) : ℝ)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact le_rfl | exact hlt21.le | exact absurd hab (by decide)
  have hsv : ∀ i, nonarchSingularValues g.1 i =
      (TauCeti.normalizedAbsoluteValue ℚ_[2] (d i) : ℝ) :=
    nonarchSingularValues_diagonal_of_antitone hd
  have heig : ∀ i, nonarchEigenModuli g.1 i =
      (TauCeti.normalizedAbsoluteValue ℚ_[2] (d i) : ℝ) :=
    nonarchEigenModuli_diagonal_of_antitone hd
  refine ⟨g, by simp [hsv, d], by simpa [hsv, d] using h2, ⟨le_rfl, by omega, ?_⟩,
    ⟨le_rfl, by omega, ?_⟩⟩
  · change nonarchEigenModuli g.1 1 < nonarchEigenModuli g.1 0; rw [heig 1, heig 0]; exact hlt21
  · rw [nonarchEigenModuli_inv, nonarchEigenModuli_inv]
    change (nonarchEigenModuli g.1 0)⁻¹ < (nonarchEigenModuli g.1 1)⁻¹
    rw [heig 0, heig 1]
    exact (inv_lt_inv₀ (by simp [d]) (by rw [show d 1 = 2 from rfl, h2]; norm_num)).mpr hlt21

/-- Negative `ℚ_[2]` witness: the identity matrix `1 ∈ GL_2(ℚ_[2])` is neither `1`-proximal nor
`1`-biproximal. -/
theorem not_isNonarchProximal_padicTwo_one :
    ¬ IsNonarchProximal 1 (1 : GL (Fin 2) ℚ_[2]) ∧
      ¬ IsNonarchBiproximal 1 (1 : GL (Fin 2) ℚ_[2]) := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) = diagonal (fun _ : Fin 2 ↦ (1 : ℚ_[2])) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hnot : ¬ IsNonarchProximal 1 (1 : GL (Fin 2) ℚ_[2]) := fun h ↦ by
    obtain ⟨_, _, hlt⟩ := (isNonarchProximal_iff 1 _).mp h
    have hlt' : nonarchEigenModuli (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 <
        nonarchEigenModuli (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) 0 := hlt
    rw [h1, nonarchEigenModuli_diagonal_of_antitone (fun _ _ _ ↦ le_rfl),
      nonarchEigenModuli_diagonal_of_antitone (fun _ _ _ ↦ le_rfl)] at hlt'
    exact lt_irrefl _ hlt'
  exact ⟨hnot, fun hb ↦ hnot hb.1⟩

/-- Strict separation witness over `ℚ_[2]`: `diag(1, 2, 2) ∈ GL_3(ℚ_[2])` is `1`-proximal
(`1/2 < 1`) but not `1`-biproximal (its inverse has eigenvalue moduli `2, 2, 1`). -/
theorem exists_isNonarchProximal_not_biproximal_padicTwo :
    ∃ g : GL (Fin 3) ℚ_[2], IsNonarchProximal 1 g ∧ ¬ IsNonarchBiproximal 1 g := by
  let d : Fin 3 → ℚ_[2] := ![1, 2, 2]
  let g : GL (Fin 3) ℚ_[2] := Matrix.nonsingInvUnit (diagonal d) (by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact isUnit_iff_ne_zero.mpr (by norm_num [d]))
  have hlt21 : (TauCeti.normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2]) : ℝ) <
      (TauCeti.normalizedAbsoluteValue ℚ_[2] (1 : ℚ_[2]) : ℝ) := by
    rw [normalizedAbsoluteValue_padicTwo_two, map_one, NNRat.cast_one]; norm_num
  have hd : Antitone (fun i : Fin 3 ↦ (TauCeti.normalizedAbsoluteValue ℚ_[2] (d i) : ℝ)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact le_rfl | exact hlt21.le | exact absurd hab (by decide)
  have heig : ∀ i : Fin 3, nonarchEigenModuli g.1 i =
      (TauCeti.normalizedAbsoluteValue ℚ_[2] (d i) : ℝ) :=
    nonarchEigenModuli_diagonal_of_antitone hd
  refine ⟨g, ⟨le_rfl, by omega, ?_⟩, fun hb ↦ ?_⟩
  · change nonarchEigenModuli g.1 1 < nonarchEigenModuli g.1 0; rw [heig 1, heig 0]; exact hlt21
  · obtain ⟨_, _, hlt⟩ := (isNonarchProximal_iff 1 g⁻¹).mp hb.2
    rw [nonarchEigenModuli_inv, nonarchEigenModuli_inv] at hlt
    have hlt' : (nonarchEigenModuli g.1 1)⁻¹ < (nonarchEigenModuli g.1 2)⁻¹ := hlt
    rw [heig 1, heig 2] at hlt'; exact lt_irrefl _ hlt'

end PadicTwoWitnesses

end Matrix
