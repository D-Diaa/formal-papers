module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Mathlib.FieldTheory.Galois.NormalBasis

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Taussky–Zassenhaus Symmetric Intertwiners, Quadratic-Residue Normal Bases, and Companion Symmetry

Over any field $K$, a monic $p \in K[X]$ of degree $s$ assigns to each functional
$\varphi : K[X]/(p) \to_K K$ on `AdjoinRoot p` the symmetric Hankel matrix
`Matrix.companionIntertwiner s p φ` with $(i, j)$-entry $\varphi(\alpha^{i + j})$
($\alpha = \mathrm{AdjoinRoot.root}\,p$). This module develops:
- classification and automatic symmetry of companion transpose intertwiners, invertibility for
  irreducible $p$, and Taussky–Zassenhaus with $s - 1$ linear constraints;
- quadratic-residue Frobenius normal bases for finite fields with $|F| \equiv 3 \pmod 4$;
- shift and Frobenius bilinear symmetries for companion matrices ($\mathbb{N}$-powers and
  `Matrix.companionGL` $\mathbb{Z}$-powers) plus concrete witnesses over $\mathbb{Q}$ and
  $\mathbb{F}_3$.

## Main declarations

- `Matrix.companionIntertwiner`, `Matrix.companionIntertwinerLinearMap`,
  `Matrix.isSymm_companionIntertwiner`, `Matrix.companionIntertwiner_mul_companion`,
  `Matrix.injective_companionIntertwinerLinearMap`, `Matrix.ker_companionIntertwinerLinearMap`,
  `Matrix.isSymm_of_mul_companion_eq_transpose_mul`,
  `Matrix.exists_companionIntertwiner_of_mul_companion_eq`,
  `Matrix.mul_companion_eq_transpose_mul_iff_exists_companionIntertwiner`: Hankel intertwiners and
  classification.
- `Matrix.isUnit_det_companionIntertwiner_of_irreducible`,
  `Matrix.exists_isSymm_isUnit_det_intertwine_companion_of_constraints`,
  `Matrix.exists_isSymm_isUnit_det_intertwine_of_similar_companion`: invertibility and
  Taussky–Zassenhaus with $s - 1$ constraints.
- `FiniteField.exists_basis_frobenius_quadraticResidues`,
  `FiniteField.exists_normalBasis_quadraticResidues`: quadratic-residue Frobenius normal bases.
- `Matrix.dotProduct_pow_mulVec_shift`, `Matrix.dotProduct_companion_pow_shift`,
  `Matrix.dotProduct_zpow_mulVec_shift`, `Matrix.dotProduct_companionGL_zpow_shift`,
  `Matrix.dotProduct_companion_pow_frobenius_of_constraints`,
  `Matrix.exists_taussky_symm_shift_frobenius`: companion shift and Frobenius symmetries.
- `Matrix.companionIntertwiner_rat_sq_add_one_witness`,
  `Matrix.exists_nonzero_singular_companionIntertwiner_X_sq`,
  `Matrix.taussky_zmod_three_witness`: positive, sharpness, and finite-field witnesses.
-/

@[expose] public section


open PaperLib PaperLib.Matrix
open Polynomial

namespace Matrix

/-! ### Hankel-type symmetric intertwiners of companion matrices -/

section CompanionIntertwiner

variable {K : Type*} [Field K]

/-- For $p \in K[X]$, $s \in \mathbb{N}$, and $\varphi : K[X]/(p) \to_K K$, the $s \times s$
Hankel matrix with $(i, j)$-entry $\varphi(\alpha^{i + j})$, $\alpha = \mathrm{AdjoinRoot.root}\,p$.
-/
noncomputable def companionIntertwiner (s : ℕ) (p : K[X]) (φ : AdjoinRoot p →ₗ[K] K) :
    Matrix (Fin s) (Fin s) K :=
  Matrix.of fun i j ↦ φ (AdjoinRoot.root p ^ (i.1 + j.1))

/-- Definitional unfolding of `Matrix.companionIntertwiner`. -/
lemma companionIntertwiner_def (s : ℕ) (p : K[X]) (φ : AdjoinRoot p →ₗ[K] K) :
    companionIntertwiner s p φ = Matrix.of fun i j ↦ φ (AdjoinRoot.root p ^ (i.1 + j.1)) := rfl

/-- Entrywise evaluation of `Matrix.companionIntertwiner`. -/
@[simp, grind =]
lemma companionIntertwiner_apply (s : ℕ) (p : K[X]) (φ : AdjoinRoot p →ₗ[K] K) (i j : Fin s) :
    companionIntertwiner s p φ i j = φ (AdjoinRoot.root p ^ (i.1 + j.1)) := rfl

/-- `Matrix.companionIntertwiner s p φ` is always symmetric. -/
@[simp]
theorem isSymm_companionIntertwiner (s : ℕ) (p : K[X]) (φ : AdjoinRoot p →ₗ[K] K) :
    (companionIntertwiner s p φ).IsSymm := by
  ext i j; rw [transpose_apply, companionIntertwiner_apply, companionIntertwiner_apply, add_comm]

private noncomputable def adjoinRootBasis {s : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = s) : Module.Basis (Fin s) K (AdjoinRoot p) :=
  (AdjoinRoot.powerBasis hp.ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim hp.ne_zero).trans hdeg))

private lemma adjoinRootBasis_apply {s : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = s)
    (k : Fin s) : adjoinRootBasis hp hdeg k = AdjoinRoot.root p ^ k.1 := by
  simp [adjoinRootBasis]

private lemma adjoinRoot_root_pow_eq_neg_sum {s : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = s) :
    AdjoinRoot.root p ^ s = -∑ k : Fin s, p.coeff k.1 • AdjoinRoot.root p ^ k.1 := by
  have hpoly : p = X ^ s + ∑ k : Fin s, C (p.coeff k.1) * X ^ k.1 := by
    have hc : p.coeff s = 1 := by rw [← hdeg, coeff_natDegree, hp.leadingCoeff]
    exact (charpoly_companion_of_coeff hc (degree_le_of_natDegree_le hdeg.le)).symm.trans
      (charpoly_companion_eq s p)
  have hzero : aeval (AdjoinRoot.root p) (X ^ s + ∑ k : Fin s, C (p.coeff k.1) * X ^ k.1) = 0 := by
    rw [← hpoly, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [map_add, map_pow, aeval_X, map_sum] at hzero
  have hsum : (∑ k : Fin s, aeval (AdjoinRoot.root p) (C (p.coeff k.1) * X ^ k.1)) =
      ∑ k : Fin s, p.coeff k.1 • AdjoinRoot.root p ^ k.1 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]
  rw [hsum] at hzero; exact eq_neg_of_add_eq_zero_left hzero

private lemma companionIntertwiner_mul_companion_apply {s : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = s) (φ : AdjoinRoot p →ₗ[K] K) (i j : Fin s) :
    (companionIntertwiner s p φ * companion s p) i j = φ (AdjoinRoot.root p ^ (i.1 + j.1 + 1)) := by
  rw [Matrix.mul_apply]
  by_cases hj : j.1 + 1 < s
  · rw [Finset.sum_eq_single (⟨j.1 + 1, hj⟩ : Fin s)]
    · rw [companionIntertwiner_apply, companion_apply, ite_eq_left hj, ite_eq_left rfl, mul_one,
        add_assoc]
    · intro k _ hk
      rw [companion_apply, ite_eq_left hj, ite_eq_right (fun h ↦ hk (Fin.ext h)), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hsum : (∑ k : Fin s, companionIntertwiner s p φ i k * companion s p k j) =
        ∑ k : Fin s, (-p.coeff k.1) * φ (AdjoinRoot.root p ^ (i.1 + k.1)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [companionIntertwiner_apply, companion_apply, ite_eq_right hj, mul_comm]
    have hlin : (∑ k : Fin s, (-p.coeff k.1) * φ (AdjoinRoot.root p ^ (i.1 + k.1))) =
        φ (AdjoinRoot.root p ^ i.1 * (-∑ k : Fin s, p.coeff k.1 • AdjoinRoot.root p ^ k.1)) := by
      rw [mul_neg, Finset.mul_sum, map_neg, map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_smul_comm, map_smul, smul_eq_mul, ← pow_add, neg_mul]
    rw [hsum, hlin, ← adjoinRoot_root_pow_eq_neg_sum hp hdeg, ← pow_add,
      show i.1 + s = i.1 + j.1 + 1 by omega]

/-- For monic $p \in K[X]$ of degree $s$ and $\varphi : K[X]/(p) \to_K K$,
`companionIntertwiner s p φ` satisfies $S C_s(p) = C_s(p)^{\mathsf{T}} S$. -/
theorem companionIntertwiner_mul_companion {s : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = s) (φ : AdjoinRoot p →ₗ[K] K) :
    companionIntertwiner s p φ * companion s p =
      (companion s p)ᵀ * companionIntertwiner s p φ := by
  ext i j
  rw [companionIntertwiner_mul_companion_apply hp hdeg φ i j]
  have htr : ((companion s p)ᵀ * companionIntertwiner s p φ) i j =
      (companionIntertwiner s p φ * companion s p) j i := by
    have h := congrFun (congrFun (transpose_mul (companionIntertwiner s p φ) (companion s p)) i) j
    rw [(isSymm_companionIntertwiner s p φ).eq] at h; exact h.symm
  rw [htr, companionIntertwiner_mul_companion_apply hp hdeg φ j i, add_comm j.1 i.1]

/-- The $K$-linear map sending $\varphi : K[X]/(p) \to_K K$ to
`Matrix.companionIntertwiner s p φ`. -/
noncomputable def companionIntertwinerLinearMap (s : ℕ) (p : K[X]) :
    (AdjoinRoot p →ₗ[K] K) →ₗ[K] Matrix (Fin s) (Fin s) K where
  toFun := companionIntertwiner s p
  map_add' φ ψ := by ext i j; simp
  map_smul' c φ := by ext i j; simp

/-- Definitional unfolding of `Matrix.companionIntertwinerLinearMap`. -/
lemma companionIntertwinerLinearMap_def (s : ℕ) (p : K[X]) :
    (companionIntertwinerLinearMap s p : (AdjoinRoot p →ₗ[K] K) → Matrix (Fin s) (Fin s) K) =
      companionIntertwiner s p := rfl

/-- Evaluation of `Matrix.companionIntertwinerLinearMap` on $\varphi$. -/
@[simp, grind =]
lemma companionIntertwinerLinearMap_apply (s : ℕ) (p : K[X]) (φ : AdjoinRoot p →ₗ[K] K) :
    companionIntertwinerLinearMap s p φ = companionIntertwiner s p φ := rfl

/-- For monic $p \in K[X]$ of degree $s$, `companionIntertwinerLinearMap s p` is injective. -/
theorem injective_companionIntertwinerLinearMap {s : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = s) : Function.Injective (companionIntertwinerLinearMap s p) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  cases s with
  | zero => exact (adjoinRootBasis hp hdeg).ext fun k ↦ Fin.elim0 k
  | succ d =>
    refine (adjoinRootBasis hp hdeg).ext fun k ↦ ?_
    have h0 := congrFun (congrFun hφ 0) k
    rw [companionIntertwinerLinearMap_apply, companionIntertwiner_apply, Fin.val_zero, zero_add,
      Matrix.zero_apply] at h0
    rw [adjoinRootBasis_apply, LinearMap.zero_apply]; exact h0

/-- For monic $p \in K[X]$ of degree $s$, `companionIntertwinerLinearMap s p` has trivial kernel. -/
@[simp]
theorem ker_companionIntertwinerLinearMap {s : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = s) : LinearMap.ker (companionIntertwinerLinearMap s p) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (injective_companionIntertwinerLinearMap hp hdeg)

private lemma companion_transpose_mul_apply {s : ℕ} {p : K[X]} (M : Matrix (Fin s) (Fin s) K)
    {i : ℕ} (hi : i + 1 < s) (j : Fin s) :
    ((companion s p)ᵀ * M) ⟨i, by omega⟩ j = M ⟨i + 1, hi⟩ j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i + 1, hi⟩ : Fin s)]
  · rw [transpose_apply, companion_apply, ite_eq_left hi, ite_eq_left rfl, one_mul]
  · intro k _ hk
    rw [transpose_apply, companion_apply, ite_eq_left hi,
      ite_eq_right (fun h ↦ hk (Fin.ext h)), zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma intertwiner_entry_shift {s : ℕ} {p : K[X]} {S : Matrix (Fin s) (Fin s) K}
    (hS : S * companion s p = (companion s p)ᵀ * S) {i j : ℕ} (hi : i + 1 < s) (hj : j + 1 < s) :
    S ⟨i, by omega⟩ ⟨j + 1, hj⟩ = S ⟨i + 1, hi⟩ ⟨j, by omega⟩ := by
  have hent := congrFun (congrFun hS ⟨i, by omega⟩) ⟨j, by omega⟩
  rw [companion_transpose_mul_apply S hi ⟨j, by omega⟩, Matrix.mul_apply,
    Finset.sum_eq_single (⟨j + 1, hj⟩ : Fin s)] at hent
  · rwa [companion_apply, ite_eq_left hj, ite_eq_left rfl, mul_one] at hent
  · intro k _ hk
    rw [companion_apply, ite_eq_left hj, ite_eq_right (fun h ↦ hk (Fin.ext h)), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Taussky–Zassenhaus characterization**: Over any field $K$ and for monic $p \in K[X]$ of
degree $s$, every $S \in M_s(K)$ satisfying $S C_s(p) = C_s(p)^{\mathsf{T}} S$ equals
`companionIntertwiner s p φ` for some $\varphi : K[X]/(p) \to_K K$. -/
theorem exists_companionIntertwiner_of_mul_companion_eq {s : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = s) {S : Matrix (Fin s) (Fin s) K}
    (hS : S * companion s p = (companion s p)ᵀ * S) :
    ∃ φ : AdjoinRoot p →ₗ[K] K, companionIntertwiner s p φ = S := by
  cases s with
  | zero => exact ⟨0, by ext i; exact Fin.elim0 i⟩
  | succ d =>
    let b := adjoinRootBasis hp hdeg
    let φ : AdjoinRoot p →ₗ[K] K := b.constr K (fun k : Fin (d + 1) ↦ S 0 k)
    refine ⟨φ, ?_⟩
    have hT := companionIntertwiner_mul_companion hp hdeg φ
    have hrow : ∀ i : ℕ, (hi : i < d + 1) → ∀ j : Fin (d + 1),
        companionIntertwiner (d + 1) p φ ⟨i, hi⟩ j = S ⟨i, hi⟩ j := by
      intro i
      induction i with
      | zero =>
        intro _ j
        change companionIntertwiner (d + 1) p φ 0 j = S 0 j
        rw [companionIntertwiner_apply, Fin.val_zero, zero_add, ← adjoinRootBasis_apply hp hdeg j]
        exact b.constr_basis K (fun k : Fin (d + 1) ↦ S 0 k) j
      | succ i ih =>
        intro hi j
        have hi0 : i < d + 1 := by omega
        by_cases hj : j.1 + 1 < d + 1
        · rw [← intertwiner_entry_shift hT (i := i) (j := j.1) hi hj,
            ← intertwiner_entry_shift hS (i := i) (j := j.1) hi hj]
          exact ih hi0 ⟨j.1 + 1, hj⟩
        · have hjl : j = Fin.last d := Fin.ext (by rw [Fin.val_last]; omega)
          subst hjl
          have hTeq := congrFun (congrFun hT ⟨i, hi0⟩) (Fin.last d)
          have hSeq := congrFun (congrFun hS ⟨i, hi0⟩) (Fin.last d)
          rw [companion_transpose_mul_apply _ hi (Fin.last d)] at hTeq hSeq
          rw [← hTeq, ← hSeq, Matrix.mul_apply, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [ih hi0 k]
    ext i j; exact hrow i.1 i.2 j

/-- **Taussky–Zassenhaus automatic symmetry**: For monic $p \in K[X]$ of degree $s$, every
$S \in M_s(K)$ satisfying $S C_s(p) = C_s(p)^{\mathsf{T}} S$ is automatically symmetric. -/
theorem isSymm_of_mul_companion_eq_transpose_mul {s : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = s) {S : Matrix (Fin s) (Fin s) K}
    (hS : S * companion s p = (companion s p)ᵀ * S) : S.IsSymm := by
  obtain ⟨φ, rfl⟩ := exists_companionIntertwiner_of_mul_companion_eq hp hdeg hS
  exact isSymm_companionIntertwiner s p φ

/-- Complete characterization of companion transpose intertwiners: for monic $p \in K[X]$ of degree
$s$, $S C_s(p) = C_s(p)^{\mathsf{T}} S$ iff $S = \mathrm{companionIntertwiner}(s, p, \varphi)$ for
some $\varphi : K[X]/(p) \to_K K$. -/
theorem mul_companion_eq_transpose_mul_iff_exists_companionIntertwiner {s : ℕ} {p : K[X]}
    (hp : p.Monic) (hdeg : p.natDegree = s) (S : Matrix (Fin s) (Fin s) K) :
    S * companion s p = (companion s p)ᵀ * S ↔
      ∃ φ : AdjoinRoot p →ₗ[K] K, companionIntertwiner s p φ = S :=
  ⟨exists_companionIntertwiner_of_mul_companion_eq hp hdeg,
    fun ⟨φ, hφ⟩ ↦ hφ ▸ companionIntertwiner_mul_companion hp hdeg φ⟩

/-- **Invertibility for irreducible polynomials**: When $p \in K[X]$ is monic irreducible of degree
$s$, every nonzero $\varphi : K[X]/(p) \to_K K$ yields an invertible intertwiner
`companionIntertwiner s p φ`. -/
theorem isUnit_det_companionIntertwiner_of_irreducible {s : ℕ} {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = s) (hirr : Irreducible p) {φ : AdjoinRoot p →ₗ[K] K} (hφ : φ ≠ 0) :
    IsUnit (companionIntertwiner s p φ).det := by
  have : Fact (Irreducible p) := ⟨hirr⟩
  let b := adjoinRootBasis hp hdeg
  have hker : ∀ v : Fin s → K, companionIntertwiner s p φ *ᵥ v = 0 → v = 0 := by
    intro v hv; by_contra hv0
    let u : AdjoinRoot p := ∑ j : Fin s, v j • b j
    have hu0 : u ≠ 0 := fun hu ↦
      hv0 (funext (Fintype.linearIndependent_iff.mp b.linearIndependent v hu))
    have hmul_pow : ∀ i : Fin s, φ (b i * u) = 0 := fun i ↦ by
      have hrow := congrFun hv i
      rw [mulVec, dotProduct, Pi.zero_apply] at hrow
      rw [Finset.mul_sum, map_sum]
      calc ∑ j : Fin s, φ (b i * (v j • b j))
          = ∑ j : Fin s, companionIntertwiner s p φ i j * v j :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [mul_smul_comm, map_smul, smul_eq_mul, adjoinRootBasis_apply,
                adjoinRootBasis_apply, ← pow_add, mul_comm, companionIntertwiner_apply]
        _ = 0 := hrow
    have hmul_all : ∀ w : AdjoinRoot p, φ (w * u) = 0 := fun w ↦ by
      rw [← b.sum_repr w, Finset.sum_mul, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_mul_assoc, map_smul, hmul_pow i, smul_zero]
    apply hφ; ext z; rw [LinearMap.zero_apply]
    have hz := hmul_all (z * u⁻¹); rwa [mul_assoc, inv_mul_cancel₀ hu0, mul_one] at hz
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  exact hv0 (hker v hv)

/-- **Taussky–Zassenhaus theorem with $s - 1$ linear constraints (companion case)**: For $s \ge 1$,
monic irreducible $p \in K[X]$ of degree $s$, and $s - 1$ functionals $f_k : M_s(K) \to_K K$, there
exists symmetric invertible $S \in M_s(K)$ with $S C_s(p) = C_s(p)^{\mathsf{T}} S$ and
$f_k(S) = 0$ for all $k < s - 1$. -/
theorem exists_isSymm_isUnit_det_intertwine_companion_of_constraints {s : ℕ} (hs : 0 < s)
    {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = s) (hirr : Irreducible p)
    (f : Fin (s - 1) → (Matrix (Fin s) (Fin s) K →ₗ[K] K)) :
    ∃ S : Matrix (Fin s) (Fin s) K,
      S.IsSymm ∧ IsUnit S.det ∧ S * companion s p = (companion s p)ᵀ * S ∧
        ∀ k : Fin (s - 1), f k S = 0 := by
  have : Module.Finite K (AdjoinRoot p) := hp.finite_adjoinRoot
  have hfinDual : Module.finrank K (AdjoinRoot p →ₗ[K] K) = s := by
    rw [Subspace.dual_finrank_eq, Module.finrank_eq_card_basis (adjoinRootBasis hp hdeg),
      Fintype.card_fin]
  let L : (AdjoinRoot p →ₗ[K] K) →ₗ[K] (Fin (s - 1) → K) :=
    LinearMap.pi fun k ↦ (f k).comp (companionIntertwinerLinearMap s p)
  have hlt : Module.finrank K (Fin (s - 1) → K) < Module.finrank K (AdjoinRoot p →ₗ[K] K) := by
    rw [Module.finrank_fin_fun, hfinDual]; omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot); omega
  obtain ⟨φ, hφ_ker, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨companionIntertwiner s p φ, isSymm_companionIntertwiner s p φ,
    isUnit_det_companionIntertwiner_of_irreducible hp hdeg hirr hφ_ne,
    companionIntertwiner_mul_companion hp hdeg φ, fun k ↦ ?_⟩
  simpa only [L, LinearMap.pi_apply, LinearMap.comp_apply, companionIntertwinerLinearMap_apply,
    Pi.zero_apply] using congrFun (LinearMap.mem_ker.mp hφ_ker) k

/-- **Taussky–Zassenhaus theorem with $s - 1$ linear constraints (similar-to-companion case)**: If
$P M = C_s(p) P$ with $\det P \in K^\times$ for monic irreducible $p \in K[X]$ of degree $s \ge 1$,
then for any $s - 1$ functionals $f_k : M_s(K) \to_K K$, there exists symmetric invertible $S$ with
$S M = M^{\mathsf{T}} S$ and $f_k(S) = 0$ for all $k < s - 1$. -/
theorem exists_isSymm_isUnit_det_intertwine_of_similar_companion {s : ℕ} (hs : 0 < s)
    {p : K[X]} (hp : p.Monic) (hdeg : p.natDegree = s) (hirr : Irreducible p)
    {M P : Matrix (Fin s) (Fin s) K} (hP : IsUnit P.det) (hPM : P * M = companion s p * P)
    (f : Fin (s - 1) → (Matrix (Fin s) (Fin s) K →ₗ[K] K)) :
    ∃ S : Matrix (Fin s) (Fin s) K,
      S.IsSymm ∧ IsUnit S.det ∧ S * M = Mᵀ * S ∧ ∀ k : Fin (s - 1), f k S = 0 := by
  let congP : Matrix (Fin s) (Fin s) K →ₗ[K] Matrix (Fin s) (Fin s) K :=
    { toFun := fun T ↦ Pᵀ * T * P
      map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A ↦ by simp }
  obtain ⟨T, hTsymm, hTunit, hTinter, hTf⟩ :=
    exists_isSymm_isUnit_det_intertwine_companion_of_constraints hs hp hdeg hirr
      (fun k ↦ (f k).comp congP)
  refine ⟨Pᵀ * T * P, ?_, ?_, ?_, fun k ↦ hTf k⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hTsymm.eq, Matrix.mul_assoc]
  · rw [det_mul, det_mul, det_transpose]; exact (hP.mul hTunit).mul hP
  · have hPMt : Mᵀ * Pᵀ = Pᵀ * (companion s p)ᵀ := by
      have h := congrArg transpose hPM; rwa [transpose_mul, transpose_mul] at h
    calc (Pᵀ * T * P) * M = Pᵀ * T * (P * M) := by rw [Matrix.mul_assoc]
      _ = Pᵀ * (T * companion s p) * P := by rw [hPM]; simp only [Matrix.mul_assoc]
      _ = (Pᵀ * (companion s p)ᵀ) * T * P := by rw [hTinter]; simp only [Matrix.mul_assoc]
      _ = Mᵀ * (Pᵀ * T * P) := by rw [← hPMt]; simp only [Matrix.mul_assoc]

end CompanionIntertwiner

end Matrix

/-! ### Quadratic-residue Frobenius normal bases in finite fields of order $q \equiv 3 \pmod 4$ -/

namespace FiniteField

section QRNormalBasis

/-- For a finite field $F$ of order $q \equiv 3 \pmod 4$ with prime characteristic $p$ and degree
$s = [F : \mathbb{F}_p]$, there exists $x \in \mathrm{QR}(F)$ whose Frobenius orbit
$(x^{p^i})_{0 \le i < s}$ forms an $\mathbb{F}_p$-basis of $F$ inside $\mathrm{QR}(F)$. -/
theorem exists_basis_frobenius_quadraticResidues (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (hq : Fintype.card F % 4 = 3) :
    ∃ (x : F) (b : Module.Basis (Fin (Module.finrank (ZMod p) F)) (ZMod p) F),
      x ∈ quadraticResidues F ∧ (∀ i, b i = x ^ (p ^ i.1)) ∧
        (∀ i, b i ∈ quadraticResidues F) := by
  have hp_prime : Nat.Prime p := Fact.out
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hring : ringChar F = p := ringChar.eq F p
  let e : Fin (Module.finrank (ZMod p) F) ≃ Gal(F / ZMod p) :=
    Equiv.ofBijective _ (bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) F)
  let nb := (IsGalois.normalBasis (ZMod p) F).reindex e.symm
  let y : F := IsGalois.normalBasis (ZMod p) F 1
  have hnb_apply : ∀ i : Fin (Module.finrank (ZMod p) F), nb i = y ^ (p ^ i.1) := fun i ↦ by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, IsGalois.normalBasis_apply]
    change (frobeniusAlgEquivOfAlgebraic (ZMod p) F ^ i.1) y = y ^ (p ^ i.1)
    rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card p]
  have hy0 : y ≠ 0 := (IsGalois.normalBasis (ZMod p) F).ne_zero 1
  have hodd_p : Odd p :=
    hp_prime.odd_of_ne_two (hring ▸ ringChar_ne_two_of_card_mod_four_eq_three hq)
  have hpow_qr : ∀ {z : F}, z ∈ quadraticResidues F → ∀ k : ℕ, z ^ k ∈ quadraticResidues F := by
    intro z hz k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact mul_mem_quadraticResidues ih hz
  by_cases hyqr : y ∈ quadraticResidues F
  · exact ⟨y, nb, hyqr, hnb_apply, fun i ↦ hnb_apply i ▸ hpow_qr hyqr (p ^ i.1)⟩
  · have hynr : y ∈ quadraticNonResidues F :=
      mem_quadraticNonResidues_iff.mpr
        ⟨hy0, fun hsq ↦ hyqr (mem_quadraticResidues_iff.mpr ⟨hy0, hsq⟩)⟩
    have hneg_qr : -y ∈ quadraticResidues F :=
      (mem_quadraticResidues_neg_iff_mem_quadraticNonResidues hq y).mpr hynr
    let nb' := nb.map (LinearEquiv.neg (ZMod p))
    have hnb'_apply : ∀ i : Fin (Module.finrank (ZMod p) F), nb' i = (-y) ^ (p ^ i.1) := fun i ↦ by
      rw [Module.Basis.map_apply, LinearEquiv.neg_apply, hnb_apply i,
        (hodd_p.pow (n := i.1)).neg_pow]
    exact ⟨-y, nb', hneg_qr, hnb'_apply, fun i ↦ hnb'_apply i ▸ hpow_qr hneg_qr (p ^ i.1)⟩

/-- **Quadratic-residue Frobenius normal basis theorem**: For a finite field $F$ with
$|F| \equiv 3 \pmod 4$, prime characteristic $p$, and degree $s = [F : \mathbb{F}_p]$, there exists
$x \in \mathrm{QR}(F)$ whose conjugates $(x^{p^i})_{0 \le i < s}$ are $\mathbb{F}_p$-linearly
independent, span $F$, and lie in $\mathrm{QR}(F)$. -/
theorem exists_normalBasis_quadraticResidues (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (hq : Fintype.card F % 4 = 3) :
    ∃ x ∈ quadraticResidues F,
      LinearIndependent (ZMod p) (fun i : Fin (Module.finrank (ZMod p) F) ↦ x ^ (p ^ i.1)) ∧
      Submodule.span (ZMod p)
        (Set.range fun i : Fin (Module.finrank (ZMod p) F) ↦ x ^ (p ^ i.1)) = ⊤ ∧
      ∀ i : Fin (Module.finrank (ZMod p) F), x ^ (p ^ i.1) ∈ quadraticResidues F := by
  obtain ⟨x, b, hx, hb_eq, hb_qr⟩ := exists_basis_frobenius_quadraticResidues F (p := p) hq
  have hfun : (fun i : Fin (Module.finrank (ZMod p) F) ↦ x ^ (p ^ i.1)) = ⇑b :=
    funext fun i ↦ (hb_eq i).symm
  exact ⟨x, hx, hfun ▸ b.linearIndependent, hfun ▸ b.span_eq, fun i ↦ hb_eq i ▸ hb_qr i⟩

end QRNormalBasis

end FiniteField

/-! ### Companion shift and Frobenius bilinear symmetry identities -/

namespace Matrix

section ShiftAndFrobenius

/-- **Companion bilinear shift symmetry ($\mathbb{N}$ powers)**: If $S C = C^{\mathsf{T}} S$ over a
commutative ring $R$, then for $n \le b$,
$(C^a u) \cdot (S (C^b v)) = (C^{a + n} u) \cdot (S (C^{b - n} v))$. -/
theorem dotProduct_pow_mulVec_shift {R : Type*} [CommRing R] {s : ℕ}
    {C S : Matrix (Fin s) (Fin s) R} (hSC : S * C = Cᵀ * S) (u v : Fin s → R)
    {a b n : ℕ} (hnb : n ≤ b) :
    dotProduct (C ^ a *ᵥ u) (S *ᵥ (C ^ b *ᵥ v)) =
      dotProduct (C ^ (a + n) *ᵥ u) (S *ᵥ (C ^ (b - n) *ᵥ v)) := by
  have hpow : ∀ m : ℕ, S * C ^ m = (C ^ m)ᵀ * S := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hSC, ← Matrix.mul_assoc,
        ← transpose_mul, ← pow_succ']; rfl
  have hbm : b = n + (b - n) := (Nat.add_sub_of_le hnb).symm
  calc dotProduct (C ^ a *ᵥ u) (S *ᵥ (C ^ b *ᵥ v))
      = dotProduct (C ^ a *ᵥ u) ((S * C ^ n) *ᵥ (C ^ (b - n) *ᵥ v)) := by
        conv_lhs => rw [hbm, pow_add, ← mulVec_mulVec]
        rw [mulVec_mulVec]
    _ = dotProduct (C ^ a *ᵥ u) ((C ^ n)ᵀ *ᵥ (S *ᵥ (C ^ (b - n) *ᵥ v))) := by
        rw [hpow n, ← mulVec_mulVec]
    _ = dotProduct (C ^ (a + n) *ᵥ u) (S *ᵥ (C ^ (b - n) *ᵥ v)) := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, ← pow_add, add_comm n a]

/-- **Companion bilinear even-power shift symmetry ($\mathbb{N}$ powers)**: Specialization of
`Matrix.dotProduct_pow_mulVec_shift` to exponents $2 k, 2 l, 2 n$. -/
theorem dotProduct_companion_pow_shift {R : Type*} [CommRing R] {s : ℕ} {π : R[X]}
    {S : Matrix (Fin s) (Fin s) R} (hSC : S * companion s π = (companion s π)ᵀ * S)
    (u : Fin s → R) {k l n : ℕ} (hnl : n ≤ l) :
    dotProduct (companion s π ^ (2 * k) *ᵥ u) (S *ᵥ (companion s π ^ (2 * l) *ᵥ u)) =
      dotProduct (companion s π ^ (2 * (k + n)) *ᵥ u)
        (S *ᵥ (companion s π ^ (2 * (l - n)) *ᵥ u)) := by
  have h := dotProduct_pow_mulVec_shift hSC u u (a := 2 * k) (b := 2 * l) (n := 2 * n) (by omega)
  rwa [show 2 * k + 2 * n = 2 * (k + n) by omega, show 2 * l - 2 * n = 2 * (l - n) by omega] at h

/-- **Companion bilinear shift symmetry ($\mathbb{Z}$ powers in $\mathrm{GL}$)**: If
$S g = g^{\mathsf{T}} S$ for $g \in \mathrm{GL}_s(R)$, then for all $a, b, n \in \mathbb{Z}$,
$(g^a u) \cdot (S (g^b v)) = (g^{a + n} u) \cdot (S (g^{b - n} v))$. -/
theorem dotProduct_zpow_mulVec_shift {R : Type*} [CommRing R] {s : ℕ}
    {g : GL (Fin s) R} {S : Matrix (Fin s) (Fin s) R}
    (hSg : S * g.val = g.valᵀ * S) (u v : Fin s → R) (a b n : ℤ) :
    dotProduct ((g ^ a).val *ᵥ u) (S *ᵥ ((g ^ b).val *ᵥ v)) =
      dotProduct ((g ^ (a + n)).val *ᵥ u) (S *ᵥ ((g ^ (b - n)).val *ᵥ v)) := by
  have hinv : S * (g⁻¹).val = (g⁻¹).valᵀ * S := by
    have hmul := congrArg (fun M ↦ (g⁻¹).valᵀ * M * (g⁻¹).val) hSg
    rw [Matrix.mul_assoc (g⁻¹).valᵀ, Matrix.mul_assoc S, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc (g⁻¹).valᵀ g.valᵀ, ← transpose_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one, Matrix.one_mul] at hmul
    exact hmul.symm
  have hzpow : ∀ m : ℤ, S * (g ^ m).val = (g ^ m).valᵀ * S := fun m ↦ by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hcomm : g * g ^ (k : ℤ) = g ^ ((k : ℤ) + 1) := by rw [← zpow_one_add, add_comm]
      rw [zpow_add, zpow_one, Units.val_mul, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hSg,
        ← Matrix.mul_assoc, ← transpose_mul, ← Units.val_mul, hcomm, zpow_add, zpow_one,
        Units.val_mul]
    | pred k ih =>
      have hcomm : g⁻¹ * g ^ (-(k : ℤ)) = g ^ (-(k : ℤ) - 1) := by
        rw [← zpow_neg_one, ← zpow_add, sub_eq_add_neg, add_comm]
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, hinv, ← Matrix.mul_assoc, ← transpose_mul, ← Units.val_mul, hcomm,
        sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul]
  have hb_eq : b = n + (b - n) := by ring
  calc dotProduct ((g ^ a).val *ᵥ u) (S *ᵥ ((g ^ b).val *ᵥ v))
      = dotProduct ((g ^ a).val *ᵥ u) ((S * (g ^ n).val) *ᵥ ((g ^ (b - n)).val *ᵥ v)) := by
        conv_lhs => rw [hb_eq, zpow_add, Units.val_mul, ← mulVec_mulVec]
        rw [mulVec_mulVec]
    _ = dotProduct ((g ^ a).val *ᵥ u) ((g ^ n).valᵀ *ᵥ (S *ᵥ ((g ^ (b - n)).val *ᵥ v))) := by
        rw [hzpow n, ← mulVec_mulVec]
    _ = dotProduct ((g ^ (a + n)).val *ᵥ u) (S *ᵥ ((g ^ (b - n)).val *ᵥ v)) := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, ← Units.val_mul, ← zpow_add,
          add_comm n a]

/-- **CompanionGL shift symmetry ($\mathbb{Z}$ powers)**: Specialization of
`Matrix.dotProduct_zpow_mulVec_shift` to `Matrix.companionGL d π hπ0`. -/
theorem dotProduct_companionGL_zpow_shift {R : Type*} [CommRing R] {d : ℕ} {π : R[X]}
    (hπ0 : IsUnit (π.coeff 0)) {S : Matrix (Fin (d + 1)) (Fin (d + 1)) R}
    (hSC : S * companion (d + 1) π = (companion (d + 1) π)ᵀ * S)
    (u v : Fin (d + 1) → R) (a b n : ℤ) :
    let g := companionGL d π hπ0
    dotProduct ((g ^ a).val *ᵥ u) (S *ᵥ ((g ^ b).val *ᵥ v)) =
      dotProduct ((g ^ (a + n)).val *ᵥ u) (S *ᵥ ((g ^ (b - n)).val *ᵥ v)) :=
  dotProduct_zpow_mulVec_shift (g := companionGL d π hπ0) (by simpa using hSC) u v a b n

private lemma dotProduct_single_zero_companionIntertwiner_aeval {K : Type*} [Field K] {d : ℕ}
    {π : K[X]} (hπ : π.Monic) (hdeg : π.natDegree = d + 1) (φ : AdjoinRoot π →ₗ[K] K)
    (q : K[X]) :
    dotProduct (Pi.single 0 1)
        (companionIntertwiner (d + 1) π φ *ᵥ (aeval (companion (d + 1) π) q *ᵥ Pi.single 0 1)) =
      φ (AdjoinRoot.mk π q) := by
  let r : K[X] := q %ₘ π
  have hr_deg : r.degree < (d + 1 : ℕ) := by
    rw [← hdeg, ← degree_eq_natDegree hπ.ne_zero]; exact degree_modByMonic_lt q hπ
  have hπ_eval : aeval (companion (d + 1) π) π = 0 :=
    (aeval_companion_eq_zero_iff_dvd hπ (by rw [degree_eq_natDegree hπ.ne_zero, hdeg]) π).mpr
      dvd_rfl
  have hq_eval : aeval (companion (d + 1) π) q = aeval (companion (d + 1) π) r := by
    have h := congrArg (aeval (companion (d + 1) π)) (modByMonic_add_div q π)
    rw [map_add, map_mul, hπ_eval, zero_mul, add_zero] at h; exact h.symm
  have hvec : aeval (companion (d + 1) π) q *ᵥ Pi.single 0 1 =
      fun j : Fin (d + 1) ↦ r.coeff j.1 := by
    ext j; rw [hq_eval]; exact aeval_companion_mulVec_single_zero_of_degree_lt π hr_deg j
  have hmk : AdjoinRoot.mk π q = AdjoinRoot.mk π r :=
    AdjoinRoot.mk_eq_mk.mpr ⟨q /ₘ π, sub_eq_of_eq_add' (modByMonic_add_div q π).symm⟩
  have hr_sum : r = ∑ j : Fin (d + 1), Polynomial.C (r.coeff j.1) * X ^ j.1 := by
    ext n; rw [coeff_sum_fin_C_mul_X_pow]; split_ifs with hn
    · rfl
    · exact coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hr_deg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hn)))
  have hmk_sum : AdjoinRoot.mk π q =
      ∑ j : Fin (d + 1), r.coeff j.1 • AdjoinRoot.root π ^ j.1 := by
    rw [hmk]; conv_lhs => rw [hr_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def,
        AdjoinRoot.algebraMap_eq]
  rw [hvec, dotProduct, Fintype.sum_eq_single (0 : Fin (d + 1)) fun j hj ↦ by
      rw [Pi.single_eq_of_ne hj, zero_mul],
    Pi.single_eq_same, one_mul, mulVec, dotProduct, hmk_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [companionIntertwiner_apply, Fin.val_zero, zero_add, map_smul, smul_eq_mul, mul_comm]

private lemma dotProduct_companionIntertwiner_pow_single_zero {K : Type*} [Field K] {d : ℕ}
    {π : K[X]} (hπ : π.Monic) (hdeg : π.natDegree = d + 1) (φ : AdjoinRoot π →ₗ[K] K)
    (a b : ℕ) :
    dotProduct (companion (d + 1) π ^ a *ᵥ Pi.single 0 1)
        (companionIntertwiner (d + 1) π φ *ᵥ (companion (d + 1) π ^ b *ᵥ Pi.single 0 1)) =
      φ (AdjoinRoot.root π ^ (a + b)) := by
  have hshift := dotProduct_pow_mulVec_shift (companionIntertwiner_mul_companion hπ hdeg φ)
    (Pi.single 0 1) (Pi.single 0 1) (a := 0) (b := a + b) (n := a) (Nat.le_add_right a b)
  rw [zero_add, Nat.add_sub_cancel_left] at hshift
  rw [← hshift, pow_zero, one_mulVec,
    show companion (d + 1) π ^ (a + b) = aeval (companion (d + 1) π) (X ^ (a + b) : K[X]) by
      rw [map_pow, aeval_X],
    dotProduct_single_zero_companionIntertwiner_aeval hπ hdeg φ (X ^ (a + b)),
    map_pow, AdjoinRoot.mk_X]

private lemma dotProduct_companionIntertwiner_zpow_single_zero {K : Type*} [Field K] {d : ℕ}
    {π : K[X]} [Fact (Irreducible π)] (hπ : π.Monic) (hdeg : π.natDegree = d + 1)
    (hπ0 : IsUnit (π.coeff 0)) (φ : AdjoinRoot π →ₗ[K] K) (a b : ℤ) :
    let g := companionGL d π hπ0
    dotProduct ((g ^ a).val *ᵥ Pi.single 0 1)
        (companionIntertwiner (d + 1) π φ *ᵥ ((g ^ b).val *ᵥ Pi.single 0 1)) =
      φ (AdjoinRoot.root π ^ (a + b)) := by
  intro g
  have hSg : companionIntertwiner (d + 1) π φ * g.val =
      g.valᵀ * companionIntertwiner (d + 1) π φ := by
    simpa [g] using companionIntertwiner_mul_companion hπ hdeg φ
  have hroot_ne : AdjoinRoot.root π ≠ 0 := fun h0 ↦ hπ0.ne_zero <| by
    have hev := AdjoinRoot.eval₂_root π; rw [h0, eval₂_at_zero] at hev
    exact (AdjoinRoot.coe_injective' (f := π)) (hev.trans (map_zero _).symm)
  have hshift := dotProduct_zpow_mulVec_shift hSg (Pi.single 0 1) (Pi.single 0 1) 0 (a + b) a
  rw [zero_add, add_sub_cancel_left] at hshift; rw [← hshift]
  generalize hm_def : a + b = m
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    have hg0 : (g ^ (0 : ℤ)).val = companion (d + 1) π ^ 0 := by simp
    have hgm : (g ^ (m : ℤ)).val = companion (d + 1) π ^ m := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_companionGL]
    rw [hg0, hgm, zpow_natCast]
    simpa only [zero_add] using dotProduct_companionIntertwiner_pow_single_zero hπ hdeg φ 0 m
  · have hneg : 0 ≤ -m := by omega
    lift -m to ℕ using hneg with k hk
    rw [show m = -(k : ℤ) by omega]
    obtain ⟨q, hq_mk⟩ : ∃ q : K[X], AdjoinRoot.mk π q = AdjoinRoot.root π ^ (-(k : ℤ)) :=
      AdjoinRoot.mk_surjective (AdjoinRoot.root π ^ (-(k : ℤ)))
    have hdvd : π ∣ X ^ k * q - 1 := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, hq_mk, map_one,
        ← zpow_natCast, ← zpow_add₀ hroot_ne, add_neg_cancel, zpow_zero, sub_self]
    have hCq : companion (d + 1) π ^ k * aeval (companion (d + 1) π) q = 1 := by
      have hzero := (aeval_companion_eq_zero_iff_dvd hπ
        (by rw [degree_eq_natDegree hπ.ne_zero, hdeg]) (X ^ k * q - 1)).mpr hdvd
      rwa [map_sub, map_mul, map_pow, aeval_X, map_one, sub_eq_zero] at hzero
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) K := (g ^ (-(k : ℤ))).val
    have hcomm : M * companion (d + 1) π ^ k = 1 := by
      change (g ^ (-(k : ℤ))).val * companion (d + 1) π ^ k = 1
      rw [← coe_companionGL d π hπ0, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
        ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    have hg_eq : M = aeval (companion (d + 1) π) q := by
      rw [← Matrix.mul_one M, ← hCq, ← Matrix.mul_assoc, hcomm, Matrix.one_mul]
    rw [zpow_zero, Units.val_one, one_mulVec]
    change dotProduct (Pi.single 0 1) (companionIntertwiner (d + 1) π φ *ᵥ (M *ᵥ Pi.single 0 1)) = _
    rw [hg_eq, dotProduct_single_zero_companionIntertwiner_aeval hπ hdeg φ q, hq_mk]

private lemma frobenius_invariant_of_normalBasis_constraints {p d : ℕ} [Fact p.Prime]
    {π : (ZMod p)[X]} [Fact (Irreducible π)] (hπ : π.Monic)
    {x : AdjoinRoot π} (hb : Module.Basis (Fin (d + 1)) (ZMod p) (AdjoinRoot π))
    (hb_eq : ∀ i : Fin (d + 1), hb i = x ^ (p ^ i.1))
    {φ : AdjoinRoot π →ₗ[ZMod p] ZMod p}
    (hconst : ∀ i : Fin d, φ (x ^ (p ^ (i.1 + 1))) = φ (x ^ (p ^ i.1)))
    (z : AdjoinRoot π) : φ (z ^ p) = φ z := by
  have : Module.Finite (ZMod p) (AdjoinRoot π) := hπ.finite_adjoinRoot
  have hfinrank : Module.finrank (ZMod p) (AdjoinRoot π) = d + 1 := by
    rw [Module.finrank_eq_card_basis hb, Fintype.card_fin]
  let : Fintype (AdjoinRoot π) := Module.fintypeOfFintype hb
  have hcard : Fintype.card (AdjoinRoot π) = p ^ (d + 1) := by
    rw [← FiniteField.pow_finrank_eq_card p (AdjoinRoot π), hfinrank]
  have hconst_all : ∀ i : Fin (d + 1), φ (x ^ (p ^ i.1)) = φ x := fun i ↦ by
    induction i using Fin.induction with
    | zero => simp
    | succ k ih => rw [Fin.val_succ, hconst k, ← Fin.val_castSucc, ih]
  let frobL := (FiniteField.frobeniusAlgHom (ZMod p) (AdjoinRoot π)).toLinearMap
  have hfrob_eq : ∀ w : AdjoinRoot π, frobL w = w ^ p := fun w ↦ by
    change w ^ Fintype.card (ZMod p) = w ^ p; rw [ZMod.card p]
  have hcomp : φ.comp frobL = φ := hb.ext fun i ↦ by
    rw [LinearMap.comp_apply, hfrob_eq, hb_eq i, ← pow_mul, ← pow_succ]
    by_cases hi : i.1 + 1 < d + 1
    · rw [hconst_all ⟨i.1 + 1, hi⟩, hconst_all i]
    · rw [show i.1 + 1 = d + 1 by omega, ← hcard, FiniteField.pow_card, hconst_all i]
  simpa only [LinearMap.comp_apply, hfrob_eq] using LinearMap.congr_fun hcomp z

/-- **Frobenius bilinear symmetry from normal-basis constraints**: For prime $p$, monic irreducible
$\pi \in \mathbb{F}_p[X]$ of degree $d + 1$, a Frobenius-orbit basis $(x^{p^i})_{0 \le i \le d}$ of
`AdjoinRoot π`, and $\varphi$ constant on the basis, `companionIntertwiner (d + 1) π φ` satisfies
Frobenius bilinear symmetry on all natural powers of `companion (d + 1) π` acting on $e_0$. -/
theorem dotProduct_companion_pow_frobenius_of_constraints {p d : ℕ} [Fact p.Prime]
    {π : (ZMod p)[X]} (hπ : π.Monic) (hdeg : π.natDegree = d + 1) (hirr : Irreducible π)
    {x : AdjoinRoot π} (hb : Module.Basis (Fin (d + 1)) (ZMod p) (AdjoinRoot π))
    (hb_eq : ∀ i : Fin (d + 1), hb i = x ^ (p ^ i.1))
    {φ : AdjoinRoot π →ₗ[ZMod p] ZMod p}
    (hconst : ∀ i : Fin d, φ (x ^ (p ^ (i.1 + 1))) = φ (x ^ (p ^ i.1))) (a b : ℕ) :
    dotProduct (companion (d + 1) π ^ a *ᵥ Pi.single 0 1)
        (companionIntertwiner (d + 1) π φ *ᵥ (companion (d + 1) π ^ b *ᵥ Pi.single 0 1)) =
      dotProduct (companion (d + 1) π ^ (p * a) *ᵥ Pi.single 0 1)
        (companionIntertwiner (d + 1) π φ *ᵥ (companion (d + 1) π ^ (p * b) *ᵥ Pi.single 0 1)) := by
  have : Fact (Irreducible π) := ⟨hirr⟩
  rw [dotProduct_companionIntertwiner_pow_single_zero hπ hdeg φ a b,
    dotProduct_companionIntertwiner_pow_single_zero hπ hdeg φ (p * a) (p * b),
    ← mul_add, mul_comm p (a + b), pow_mul,
    frobenius_invariant_of_normalBasis_constraints hπ hb hb_eq hconst]

/-- **Companion shift and Frobenius bilinear symmetry existence theorem**: For prime $p$,
$p^{d + 1} \equiv 3 \pmod 4$, and monic irreducible $\pi \in \mathbb{F}_p[X]$ of degree $d + 1$,
there exists symmetric invertible $S \in M_{d + 1}(\mathbb{F}_p)$ intertwining $C = C_{d + 1}(\pi)$
with $C^{\mathsf{T}}$ whose cyclic-vector pairing on $e_0$ satisfies shift and Frobenius symmetries
for $\mathbb{N}$-powers of $C$ and (when $\pi(0) \in \mathbb{F}_p^\times$) $\mathbb{Z}$-powers of
`Matrix.companionGL`. -/
theorem exists_taussky_symm_shift_frobenius {p d : ℕ} [Fact p.Prime]
    (hq : p ^ (d + 1) % 4 = 3) {π : (ZMod p)[X]} (hπ : π.Monic) (hdeg : π.natDegree = d + 1)
    (hirr : Irreducible π) :
    ∃ S : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p),
      S.IsSymm ∧ IsUnit S.det ∧ S * companion (d + 1) π = (companion (d + 1) π)ᵀ * S ∧
        (∀ k l n : ℕ, n ≤ l →
          dotProduct (companion (d + 1) π ^ (2 * k) *ᵥ Pi.single 0 1)
              (S *ᵥ (companion (d + 1) π ^ (2 * l) *ᵥ Pi.single 0 1)) =
            dotProduct (companion (d + 1) π ^ (2 * (k + n)) *ᵥ Pi.single 0 1)
              (S *ᵥ (companion (d + 1) π ^ (2 * (l - n)) *ᵥ Pi.single 0 1))) ∧
        (∀ a b : ℕ,
          dotProduct (companion (d + 1) π ^ a *ᵥ Pi.single 0 1)
              (S *ᵥ (companion (d + 1) π ^ b *ᵥ Pi.single 0 1)) =
            dotProduct (companion (d + 1) π ^ (p * a) *ᵥ Pi.single 0 1)
              (S *ᵥ (companion (d + 1) π ^ (p * b) *ᵥ Pi.single 0 1))) ∧
        (∀ hπ0 : IsUnit (π.coeff 0),
          let g := companionGL d π hπ0
          (∀ a b n : ℤ,
            dotProduct ((g ^ a).val *ᵥ Pi.single 0 1) (S *ᵥ ((g ^ b).val *ᵥ Pi.single 0 1)) =
              dotProduct ((g ^ (a + n)).val *ᵥ Pi.single 0 1)
                (S *ᵥ ((g ^ (b - n)).val *ᵥ Pi.single 0 1))) ∧
          (∀ a b : ℤ,
            dotProduct ((g ^ a).val *ᵥ Pi.single 0 1) (S *ᵥ ((g ^ b).val *ᵥ Pi.single 0 1)) =
              dotProduct ((g ^ ((p : ℤ) * a)).val *ᵥ Pi.single 0 1)
                (S *ᵥ ((g ^ ((p : ℤ) * b)).val *ᵥ Pi.single 0 1)))) := by
  have : Fact (Irreducible π) := ⟨hirr⟩
  let pb := adjoinRootBasis hπ hdeg
  have : Module.Finite (ZMod p) (AdjoinRoot π) := hπ.finite_adjoinRoot
  have hfinrank : Module.finrank (ZMod p) (AdjoinRoot π) = d + 1 := by
    rw [Module.finrank_eq_card_basis pb, Fintype.card_fin]
  let : Fintype (AdjoinRoot π) := Module.fintypeOfFintype pb
  have hcard : Fintype.card (AdjoinRoot π) = p ^ (d + 1) := by
    rw [← FiniteField.pow_finrank_eq_card p (AdjoinRoot π), hfinrank]
  obtain ⟨x, b₀, _, hb₀_eq, _⟩ :=
    FiniteField.exists_basis_frobenius_quadraticResidues (AdjoinRoot π) (p := p) (hcard ▸ hq)
  let b := b₀.reindex (finCongr hfinrank)
  have hb_eq : ∀ i : Fin (d + 1), b i = x ^ (p ^ i.1) := fun i ↦ by simp [b, hb₀_eq]
  let rowZeroToDual : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) →ₗ[ZMod p]
      (AdjoinRoot π →ₗ[ZMod p] ZMod p) :=
    { toFun := fun M ↦ pb.constr (ZMod p) (fun k : Fin (d + 1) ↦ M 0 k)
      map_add' := fun M N ↦ pb.ext fun k ↦ by
        simp only [LinearMap.add_apply, Matrix.add_apply, pb.constr_basis]
      map_smul' := fun c M ↦ pb.ext fun k ↦ by
        simp only [RingHom.id_apply, LinearMap.smul_apply, Matrix.smul_apply, pb.constr_basis] }
  have hrowZero : ∀ φ : AdjoinRoot π →ₗ[ZMod p] ZMod p,
      rowZeroToDual (companionIntertwiner (d + 1) π φ) = φ := fun φ ↦ pb.ext fun k ↦ by
    change (pb.constr (ZMod p) fun j : Fin (d + 1) ↦ companionIntertwiner (d + 1) π φ 0 j) (pb k) =
      φ (pb k)
    rw [pb.constr_basis, companionIntertwiner_apply, Fin.val_zero, zero_add, adjoinRootBasis_apply]
  let f : Fin d → (Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) →ₗ[ZMod p] ZMod p) := fun i ↦
    (LinearMap.applyₗ (R := ZMod p) (x ^ (p ^ (i.1 + 1)) - x ^ (p ^ i.1))).comp rowZeroToDual
  obtain ⟨S, hSsymm, hSunit, hSinter, hSf⟩ :=
    exists_isSymm_isUnit_det_intertwine_companion_of_constraints (Nat.succ_pos d) hπ hdeg hirr f
  obtain ⟨φ, rfl⟩ := exists_companionIntertwiner_of_mul_companion_eq hπ hdeg hSinter
  have hconst : ∀ i : Fin d, φ (x ^ (p ^ (i.1 + 1))) = φ (x ^ (p ^ i.1)) := fun i ↦ by
    have hi := hSf i
    change rowZeroToDual (companionIntertwiner (d + 1) π φ)
      (x ^ (p ^ (i.1 + 1)) - x ^ (p ^ i.1)) = 0 at hi
    rwa [hrowZero φ, map_sub, sub_eq_zero] at hi
  refine ⟨companionIntertwiner (d + 1) π φ, hSsymm, hSunit, hSinter,
    fun k l n hnl ↦ dotProduct_companion_pow_shift hSinter (Pi.single 0 1) hnl,
    fun a m ↦ dotProduct_companion_pow_frobenius_of_constraints hπ hdeg hirr b hb_eq hconst a m,
    fun hπ0 ↦ ⟨fun a m n ↦
        dotProduct_companionGL_zpow_shift hπ0 hSinter (Pi.single 0 1) (Pi.single 0 1) a m n,
      fun a m ↦ ?_⟩⟩
  rw [dotProduct_companionIntertwiner_zpow_single_zero hπ hdeg hπ0 φ a m,
    dotProduct_companionIntertwiner_zpow_single_zero hπ hdeg hπ0 φ ((p : ℤ) * a) ((p : ℤ) * m),
    ← mul_add, mul_comm (p : ℤ) (a + m), zpow_mul, zpow_natCast,
    frobenius_invariant_of_normalBasis_constraints hπ b hb_eq hconst]

end ShiftAndFrobenius

/-! ### Concrete positive, sharpness, and finite-field witnesses -/

section Witnesses

/-- Concrete positive witness over `ℚ`: for $p = X^2 + 1 \in \mathbb{Q}[X]$, $S = \mathrm{diag}(1,
-1)$ is symmetric, invertible, intertwines $C_2(p)$ with $C_2(p)^{\mathsf{T}}$, and realizes
`companionIntertwiner 2 p φ`. -/
theorem companionIntertwiner_rat_sq_add_one_witness :
    let p : ℚ[X] := X ^ 2 + 1
    let S : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, -1]]
    p.Monic ∧ p.natDegree = 2 ∧ Irreducible p ∧
      S.IsSymm ∧ IsUnit S.det ∧ S * companion 2 p = (companion 2 p)ᵀ * S ∧
      ∃ φ : AdjoinRoot p →ₗ[ℚ] ℚ, companionIntertwiner 2 p φ = S := by
  dsimp only; set p : ℚ[X] := X ^ 2 + 1
  set S : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, -1]]
  have hmon : p.Monic := by simpa [p] using monic_X_pow_add_C (1 : ℚ) (n := 2) two_ne_zero
  have hdeg : p.natDegree = 2 := by simp [p]
  have hirr : Irreducible p :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x hx ↦ by
      rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hx; nlinarith [sq_nonneg x]
  have hsymm : S.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hdet : IsUnit S.det := by rw [isUnit_iff_ne_zero]; simp [S, Matrix.det_fin_two]
  have hinter : S * companion 2 p = (companion 2 p)ᵀ * S := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, p, Matrix.mul_apply, Fin.sum_univ_two, companion_apply]
  exact ⟨hmon, hdeg, hirr, hsymm, hdet, hinter,
    exists_companionIntertwiner_of_mul_companion_eq hmon hdeg hinter⟩

/-- Sharpness witness for `Matrix.isUnit_det_companionIntertwiner_of_irreducible`: for $p = X^2 \in
\mathbb{Q}[X]$, there exists nonzero $\varphi$ whose intertwiner is nonzero yet singular. -/
theorem exists_nonzero_singular_companionIntertwiner_X_sq :
    ∃ φ : AdjoinRoot (X ^ 2 : ℚ[X]) →ₗ[ℚ] ℚ,
      φ ≠ 0 ∧ companionIntertwiner 2 (X ^ 2 : ℚ[X]) φ ≠ 0 ∧
        (companionIntertwiner 2 (X ^ 2 : ℚ[X]) φ).det = 0 := by
  let p : ℚ[X] := X ^ 2
  let S : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, 0]]
  have hinter : S * companion 2 p = (companion 2 p)ᵀ * S := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, p, Matrix.mul_apply, Fin.sum_univ_two, companion_apply]
  obtain ⟨φ, hφ⟩ := exists_companionIntertwiner_of_mul_companion_eq
    (monic_X_pow (R := ℚ) 2) (natDegree_X_pow (R := ℚ) 2) hinter
  have hS_ne : S ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [S] at h00
  have hφ_ne : φ ≠ 0 := fun h ↦ hS_ne (by rw [← hφ, h]; ext i j; simp)
  exact ⟨φ, hφ_ne, hφ.symm ▸ hS_ne, hφ.symm ▸ (by simp [S, Matrix.det_fin_two])⟩

/-- Concrete $s = 3, p = 3$ witness ($3^3 = 27 \equiv 3 \pmod 4$): for $\pi = X^3 + 2 X + 1 \in
\mathbb{F}_3[X]$, $S = \begin{psmallmatrix} 0 & 0 & 1 \\ 0 & 1 & 0 \\ 1 & 0 & 1 \end{psmallmatrix}$
is symmetric, invertible, intertwines $C_3(\pi)$ with $C_3(\pi)^{\mathsf{T}}$, and satisfies shift
and Frobenius bilinear symmetries on $C_3(\pi)^k e_0$. -/
theorem taussky_zmod_three_witness :
    let π : (ZMod 3)[X] := X ^ 3 + 2 * X + 1
    let S : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 1]]
    π.Monic ∧ π.natDegree = 3 ∧ Irreducible π ∧
      S.IsSymm ∧ IsUnit S.det ∧ S * companion 3 π = (companion 3 π)ᵀ * S ∧
      (∀ k l n : ℕ, n ≤ l →
        dotProduct (companion 3 π ^ (2 * k) *ᵥ Pi.single 0 1)
            (S *ᵥ (companion 3 π ^ (2 * l) *ᵥ Pi.single 0 1)) =
          dotProduct (companion 3 π ^ (2 * (k + n)) *ᵥ Pi.single 0 1)
            (S *ᵥ (companion 3 π ^ (2 * (l - n)) *ᵥ Pi.single 0 1))) ∧
      (∀ a b : ℕ,
        dotProduct (companion 3 π ^ a *ᵥ Pi.single 0 1)
            (S *ᵥ (companion 3 π ^ b *ᵥ Pi.single 0 1)) =
          dotProduct (companion 3 π ^ (3 * a) *ᵥ Pi.single 0 1)
            (S *ᵥ (companion 3 π ^ (3 * b) *ᵥ Pi.single 0 1))) := by
  dsimp only; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  set π : (ZMod 3)[X] := X ^ 3 + 2 * X + 1
  set S : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 1]]
  have hdeg_tail : (2 * X + 1 : (ZMod 3)[X]).natDegree < 3 := by
    have h1 : (2 * X : (ZMod 3)[X]).natDegree ≤ 1 := by
      rw [show (2 : (ZMod 3)[X]) = C 2 from rfl]
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
    exact (natDegree_add_le _ _).trans_lt (by rw [natDegree_one]; omega)
  have hmon : π.Monic := by
    rw [show π = X ^ 3 + (2 * X + 1) by ring]
    exact (monic_X_pow 3).add_of_left
      ((degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg_tail)).trans_eq
        (degree_X_pow 3).symm)
  have hdeg : π.natDegree = 3 := by
    rw [show π = X ^ 3 + (2 * X + 1) by ring,
      natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  have hirr : Irreducible π :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x hx ↦ by
      rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_mul, eval_ofNat, eval_X, eval_one] at hx
      fin_cases x <;> change _ = (0 : ZMod 3) at hx <;> cases hx
  have hsymm : S.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hdet : IsUnit S.det := by rw [isUnit_iff_ne_zero]; simp [S, Matrix.det_fin_three]
  have hπc : π.coeff 0 = 1 ∧ π.coeff 1 = 2 ∧ π.coeff 2 = 0 :=
    ⟨by simp [π], by simp [π, coeff_one, show (2 : (ZMod 3)[X]) = C 2 from rfl],
      by simp [π, coeff_one, show (2 : (ZMod 3)[X]) = C 2 from rfl]⟩
  have hneg2 : (-2 : ZMod 3) = 1 := rfl
  have hinter : S * companion 3 π = (companion 3 π)ᵀ * S := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_three, companion_apply, hπc.1, hπc.2.1, hπc.2.2,
        hneg2]
  obtain ⟨φ, hφ⟩ := exists_companionIntertwiner_of_mul_companion_eq hmon hdeg hinter
  have hφ0 : φ 1 = 0 := by simpa [companionIntertwiner_apply, S] using congrFun (congrFun hφ 0) 0
  have hφ1 : φ (AdjoinRoot.root π) = 0 := by
    simpa [companionIntertwiner_apply, S] using congrFun (congrFun hφ 0) 1
  have h3zero : (3 : AdjoinRoot π) = 0 := by
    have h3z : (3 : ZMod 3) = 0 := rfl
    simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.of π) h3z
  have hα3 : AdjoinRoot.root π ^ 3 = AdjoinRoot.root π + 2 := by
    have h0 : aeval (AdjoinRoot.root π) π = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [π, map_add, map_pow, map_mul, map_ofNat, aeval_X, map_one] at h0
    linear_combination h0 - (AdjoinRoot.root π + 1) * h3zero
  have hφ_frob : ∀ z : AdjoinRoot π, φ (z ^ 3) = φ z := by
    let frobL := (FiniteField.frobeniusAlgHom (ZMod 3) (AdjoinRoot π)).toLinearMap
    have hfrob_eq : ∀ w : AdjoinRoot π, frobL w = w ^ 3 := fun w ↦ by
      change w ^ Fintype.card (ZMod 3) = w ^ 3; rw [ZMod.card 3]
    have hcomp : φ.comp frobL = φ := (adjoinRootBasis hmon hdeg).ext fun k ↦ by
      rw [LinearMap.comp_apply, hfrob_eq, adjoinRootBasis_apply]
      fin_cases k
      · simp
      · change φ ((AdjoinRoot.root π ^ 1) ^ 3) = φ (AdjoinRoot.root π ^ 1)
        rw [pow_one, hα3, map_add,
          show (2 : AdjoinRoot π) = (2 : ZMod 3) • (1 : AdjoinRoot π) by
            rw [Algebra.smul_def, mul_one]; exact (map_ofNat (algebraMap (ZMod 3) _) 2).symm,
          map_smul, hφ0, smul_zero, add_zero]
      · have hα6 : (AdjoinRoot.root π ^ 2) ^ 3 =
            AdjoinRoot.root π ^ 2 + AdjoinRoot.root π + 1 := by
          calc (AdjoinRoot.root π ^ 2) ^ 3 = (AdjoinRoot.root π ^ 3) ^ 2 := by ring
            _ = (AdjoinRoot.root π + 2) ^ 2 := by rw [hα3]
            _ = AdjoinRoot.root π ^ 2 + AdjoinRoot.root π + 1 +
                  (AdjoinRoot.root π + 1) * 3 := by ring
            _ = AdjoinRoot.root π ^ 2 + AdjoinRoot.root π + 1 := by rw [h3zero, mul_zero, add_zero]
        change φ ((AdjoinRoot.root π ^ 2) ^ 3) = φ (AdjoinRoot.root π ^ 2)
        rw [hα6, map_add, map_add, hφ0, hφ1, add_zero, add_zero]
    intro z; simpa only [LinearMap.comp_apply, hfrob_eq] using LinearMap.congr_fun hcomp z
  refine ⟨hmon, hdeg, hirr, hsymm, hdet, hinter,
    fun k l n hnl ↦ dotProduct_companion_pow_shift hinter (Pi.single 0 1) hnl, fun a m ↦ ?_⟩
  rw [← hφ, dotProduct_companionIntertwiner_pow_single_zero hmon hdeg φ a m,
    dotProduct_companionIntertwiner_pow_single_zero hmon hdeg φ (3 * a) (3 * m),
    ← mul_add, mul_comm 3 (a + m), pow_mul, hφ_frob]

end Witnesses

end Matrix
