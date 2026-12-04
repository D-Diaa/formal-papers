/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticLocal
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SphericalEigenvector

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Archimedean Cartan Decomposition and Unitary Satake Growth

Building on `PaperLib.NumberTheory.Automorphic.AdelicSatake`,
`PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar`, and
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticLocal`, this module establishes the
local non-archimedean Cartan decomposition and explicit polynomial Satake root bounds for unitary
representations over arbitrary number fields $F$:

1. **Non-archimedean Cartan decomposition**:
   `AutomorphicForm.RankinSelberg.CuspidalStandardL.glTranspose`,
   `AutomorphicForm.RankinSelberg.CuspidalStandardL.exists_cartan_glIntSubgroup`, and
   `AutomorphicForm.RankinSelberg.CuspidalStandardL.exists_hyperspecial_mul_eq_transpose`.
2. **Polynomial unitary Satake root bounds**:
   `AutomorphicForm.RankinSelberg.CuspidalStandardL.norm_satake_le_absNorm_pow_of_unitary`.

## Main declarations

- `AutomorphicForm.RankinSelberg.CuspidalStandardL.glTranspose`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.exists_cartan_glIntSubgroup`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.exists_hyperspecial_mul_eq_transpose`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.norm_satake_le_absNorm_pow_of_unitary`

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm
open PaperLib.AutomorphicForm

namespace PaperLib

open Complex Filter IsDedekindDomain Matrix _root_.NumberField Polynomial ValuativeRel
open TauCeti
open scoped BigOperators InnerProductSpace MatrixGroups _root_.NumberField nonZeroDivisors Topology
open scoped WithZero

open AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.CuspidalStandardL

/-! ### 1. Non-Archimedean Cartan Decomposition and Hyperspecial Compactness -/

section CartanDecomposition

private lemma mem_localHyperspecialSubgroup_iff_glInt {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} (g : GL (Fin n) (v.adicCompletion F)) :
    g ∈ localHyperspecialSubgroup F n v ↔ g ∈ Dynamics.glIntSubgroup (v.adicCompletion F) n :=
  SetLike.ext_iff.mp
    (AdelicRankinSelberg.QuotientHaar.localHyperspecialSubgroup_eq_glIntSubgroup F n v) g

/-- Matrix transpose anti-involution on $\mathrm{GL}_n(K)$. -/
def glTranspose {K : Type*} [CommRing K] {n : ℕ} (g : GL (Fin n) K) : GL (Fin n) K where
  val := g.val.transpose
  inv := (g⁻¹ : GL (Fin n) K).val.transpose
  val_inv := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]

/-- Underlying matrix of `glTranspose g`. -/
@[simp, grind =]
theorem coe_glTranspose {K : Type*} [CommRing K] {n : ℕ} (g : GL (Fin n) K) :
    (glTranspose g).val = g.val.transpose := by
  rfl

/-- Transpose of `1` in $\mathrm{GL}_n(K)$ is `1`. -/
@[simp, grind =]
theorem glTranspose_one {K : Type*} [CommRing K] {n : ℕ} :
    glTranspose (1 : GL (Fin n) K) = 1 := by
  apply Units.ext
  exact Matrix.transpose_one

/-- Continuity of `glTranspose` on $\mathrm{GL}_n(K)$ over any topological commutative ring $K$. -/
theorem continuous_glTranspose {K : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    {n : ℕ} :
    Continuous (glTranspose (K := K) (n := n)) := by
  rw [Units.continuous_iff]
  have hmat_tr :
      Continuous (Matrix.transpose : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K) :=
    continuous_matrix fun i j ↦
      (continuous_apply i).comp (continuous_apply (A := fun _ : Fin n ↦ Fin n → K) j)
  have hval : (Units.val ∘ glTranspose (K := K) (n := n)) = Matrix.transpose ∘ Units.val := rfl
  have hinv : (fun g : GL (Fin n) K ↦ ((glTranspose g)⁻¹ : GL (Fin n) K).val) =
      Matrix.transpose ∘ Units.val ∘ Inv.inv := rfl
  rw [hval, hinv]
  exact ⟨hmat_tr.comp Units.continuous_val,
    hmat_tr.comp (Units.continuous_val.comp continuous_inv)⟩

private lemma glTranspose_mem_glIntSubgroup {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {g : GL (Fin n) K} (hg : g ∈ Dynamics.glIntSubgroup K n) :
    glTranspose g ∈ Dynamics.glIntSubgroup K n :=
  ⟨fun i j ↦ hg.1 j i, fun i j ↦ hg.2 j i⟩

/-- Transpose of a product in $\mathrm{GL}_n(K)$ reverses multiplication order. -/
theorem glTranspose_mul {K : Type*} [CommRing K] {n : ℕ} (a b : GL (Fin n) K) :
    glTranspose (a * b) = glTranspose b * glTranspose a := by
  apply Units.ext
  exact Matrix.transpose_mul a.val b.val

/-- Transpose commutes with inversion in $\mathrm{GL}_n(K)$. -/
theorem glTranspose_inv {K : Type*} [CommRing K] {n : ℕ} (a : GL (Fin n) K) :
    glTranspose a⁻¹ = (glTranspose a)⁻¹ := by
  apply Units.ext
  rfl

/-- Transpose on $\mathrm{GL}_n(K)$ is involutive. -/
@[simp, grind =]
theorem glTranspose_glTranspose {K : Type*} [CommRing K] {n : ℕ} (a : GL (Fin n) K) :
    glTranspose (glTranspose a) = a := by
  apply Units.ext
  exact Matrix.transpose_transpose a.val

/-- `localHyperspecialSubgroup F n v` is stable under `glTranspose`. -/
theorem glTranspose_mem_localHyperspecialSubgroup {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} {g : GL (Fin n) (v.adicCompletion F)}
    (hg : g ∈ localHyperspecialSubgroup F n v) :
    glTranspose g ∈ localHyperspecialSubgroup F n v :=
  (mem_localHyperspecialSubgroup_iff_glInt _).mpr
    (glTranspose_mem_glIntSubgroup ((mem_localHyperspecialSubgroup_iff_glInt g).mp hg))

private lemma permMatrix_glInt {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    ∃ P : GL (Fin n) K, P ∈ Dynamics.glIntSubgroup K n ∧
      (P : Matrix (Fin n) (Fin n) K) = σ.permMatrix K := by
  let P : GL (Fin n) K :=
    { val := σ.permMatrix K
      inv := σ⁻¹.permMatrix K
      val_inv := by
        rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
      inv_val := by
        rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one] }
  have hmem (τ : Equiv.Perm (Fin n)) (i j : Fin n) : τ.permMatrix K i j ∈ 𝒪[K] := by
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  exact ⟨P, ⟨hmem σ, hmem σ⁻¹⟩, rfl⟩

private lemma mul_permMatrix_transpose_apply {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (A * (σ.permMatrix K).transpose) i j = A i (σ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · rw [Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply]
    simp
  · intro m _ hm
    rw [Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply]
    simp [hm.symm]
  · intro hj
    exact (hj (Finset.mem_univ (σ j))).elim

private lemma colZeroElim_glInt {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    (c : Fin n → K) (hc : ∀ i, c i ∈ 𝒪[K]) :
    ∃ L : GL (Fin (n + 1)) K, L ∈ Dynamics.glIntSubgroup K (n + 1) ∧
      (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
        Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then
          Fin.cases 0 (fun i' ↦ -c i') i else 0 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then Fin.cases 0 (fun i' ↦ -c i') i else 0
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then Fin.cases 0 c i else 0
  have h0s : ∀ k : Fin n, (0 : Fin (n + 1)) ≠ k.succ := fun k ↦ (Fin.succ_ne_zero k).symm
  have hMN : M * N = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [M, N, h0s]
      · simp [M, N, h0s, Fin.succ_ne_zero]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [M, N, Fin.succ_ne_zero]
      · simp only [M, N, Matrix.of_apply, Matrix.one_apply, Fin.succ_ne_zero, h0s,
          ↓reduceIte, Fin.cases_succ, Fin.succ_inj, mul_zero, zero_add]
        rw [Finset.sum_eq_single i']
        · simp
        · intro k _ hki
          have hne : i' ≠ k := hki.symm
          simp [hne]
        · intro hi'
          exact (hi' (Finset.mem_univ i')).elim
  have hNM : N * M = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [M, N, h0s]
      · simp [M, N, h0s, Fin.succ_ne_zero]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [M, N, Fin.succ_ne_zero]
      · simp only [M, N, Matrix.of_apply, Matrix.one_apply, Fin.succ_ne_zero, h0s,
          ↓reduceIte, Fin.cases_succ, Fin.succ_inj, mul_zero, zero_add]
        rw [Finset.sum_eq_single i']
        · simp
        · intro k _ hki
          have hne : i' ≠ k := hki.symm
          simp [hne]
        · intro hi'
          exact (hi' (Finset.mem_univ i')).elim
  let L : GL (Fin (n + 1)) K := ⟨M, N, hMN, hNM⟩
  refine ⟨L, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, rfl⟩
  · simp only [L, M, Matrix.of_apply]
    split_ifs
    · exact one_mem _
    · exact Fin.cases (zero_mem _) (fun i' ↦ neg_mem (hc i')) i
    · exact zero_mem _
  · change N i j ∈ 𝒪[K]
    simp only [N, Matrix.of_apply]
    split_ifs
    · exact one_mem _
    · exact Fin.cases (zero_mem _) hc i
    · exact zero_mem _

private lemma blockEmbed_glInt {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    (k : GL (Fin n) K) (hk : k ∈ Dynamics.glIntSubgroup K n) :
    ∃ K' : GL (Fin (n + 1)) K, K' ∈ Dynamics.glIntSubgroup K (n + 1) ∧
      (K' : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
        Matrix.of fun i j ↦ Fin.cases (if j = 0 then 1 else 0)
          (fun i' ↦ Fin.cases 0 (fun j' ↦ (k : Matrix (Fin n) (Fin n) K) i' j') j) i := by
  let emb (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j ↦ Fin.cases (if j = 0 then 1 else 0)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i
  have h0s : ∀ m : Fin n, (0 : Fin (n + 1)) ≠ m.succ := fun m ↦ (Fin.succ_ne_zero m).symm
  have hemb_mul (A B : Matrix (Fin n) (Fin n) K) : emb A * emb B = emb (A * B) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [emb]
      · simp [emb, Fin.succ_ne_zero]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [emb]
      · simp [emb, Matrix.mul_apply]
  have hemb_one : emb 1 = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [emb, Matrix.one_apply]
      · simp [emb, Matrix.one_apply, h0s]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [emb, Matrix.one_apply, Fin.succ_ne_zero]
      · simp [emb, Matrix.one_apply, Fin.succ_inj]
  let K' : GL (Fin (n + 1)) K :=
    { val := emb k
      inv := emb (k⁻¹ : GL (Fin n) K)
      val_inv := by
        rw [hemb_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, hemb_one]
      inv_val := by
        rw [hemb_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, hemb_one] }
  refine ⟨K', ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, rfl⟩
  · change emb k i j ∈ 𝒪[K]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [emb, Matrix.of_apply, Fin.cases_zero]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact Fin.cases (by simp [emb]) (fun j' ↦ by simpa [emb] using hk.1 i' j') j
  · change emb (k⁻¹ : GL (Fin n) K) i j ∈ 𝒪[K]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [emb, Matrix.of_apply, Fin.cases_zero]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact Fin.cases (by simp [emb]) (fun j' ↦ by simpa [emb] using hk.2 i' j') j

/-- **Valuative Cartan Decomposition**: every $h \in \mathrm{GL}_n(K)$ over a valuative field $K$
factors as $h = k_1 \cdot \mathrm{diagonalGL}(d) \cdot k_2$ with
$k_1, k_2 \in \mathrm{GL}_n(\mathcal{O}_K)$ and $d : \mathrm{Fin}\,n \to K^\times$. -/
theorem exists_cartan_glIntSubgroup {K : Type*} [Field K] [ValuativeRel K] :
    ∀ {n : ℕ} (h : GL (Fin n) K),
      ∃ (k₁ k₂ : GL (Fin n) K) (d : Fin n → Kˣ),
        k₁ ∈ Dynamics.glIntSubgroup K n ∧
        k₂ ∈ Dynamics.glIntSubgroup K n ∧
        h = k₁ * diagonalGL d * k₂
  | 0, h => by
    refine ⟨1, 1, Fin.elim0, one_mem _, one_mem _, ?_⟩
    apply Units.ext
    refine Matrix.ext fun i ↦ Fin.elim0 i
  | n + 1, h => by
    classical
    have h0s : ∀ m : Fin n, (0 : Fin (n + 1)) ≠ m.succ := fun m ↦ (Fin.succ_ne_zero m).symm
    obtain ⟨p₀, -, hp₀_max⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1)))
      (fun p ↦ ValuativeRel.valuation K
        ((h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p.1 p.2))
      Finset.univ_nonempty
    have hp₀_ne : (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p₀.1 p₀.2 ≠ 0 := by
      intro h0
      have hall : ∀ i j, (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j = 0 := by
        intro i j
        have hle := hp₀_max (i, j) (Finset.mem_univ _)
        rw [h0, map_zero, nonpos_iff_eq_zero] at hle
        exact (ValuativeRel.valuation K).zero_iff.mp hle
      have hmul0 : (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K).mulVec (Pi.single 0 1) = 0 := by
        rw [Matrix.mulVec_single]
        funext i
        simp [hall i 0]
      have hsing := Matrix.mulVec_injective_of_isUnit h.isUnit
        (hmul0.trans (Matrix.mulVec_zero _).symm)
      simpa using congrFun hsing 0
    obtain ⟨PL, hPL_mem, hPL_eq⟩ := permMatrix_glInt (K := K) (Equiv.swap (0 : Fin (n + 1)) p₀.1)
    obtain ⟨PR, hPR_mem, hPR_eq⟩ := permMatrix_glInt (K := K) (Equiv.swap (0 : Fin (n + 1)) p₀.2)
    let h₁ : GL (Fin (n + 1)) K := PL * h * glTranspose PR
    have hh₁_apply (i j : Fin (n + 1)) :
        (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j =
          (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
            ((Equiv.swap (0 : Fin (n + 1)) p₀.1) i)
            ((Equiv.swap (0 : Fin (n + 1)) p₀.2) j) := by
      change (PL.val * h.val * PR.val.transpose) i j = _
      rw [hPR_eq, mul_permMatrix_transpose_apply, hPL_eq, Equiv.Perm.permMatrix,
        PEquiv.toMatrix_toPEquiv_mul]
      rfl
    have hh₁_00 : (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 =
        (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) p₀.1 p₀.2 := by
      rw [hh₁_apply 0 0]
      simp
    have hh₁_00_ne : (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 ≠ 0 := by
      rwa [hh₁_00]
    have hpos : 0 < ValuativeRel.valuation K
        ((h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0) :=
      zero_lt_iff.mpr ((ValuativeRel.valuation K).ne_zero_iff.mpr hh₁_00_ne)
    let cCol : Fin n → K := fun i' ↦
      (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i'.succ 0 /
        (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0
    have hcCol_int : ∀ i', cCol i' ∈ 𝒪[K] := by
      intro i'
      rw [Valuation.mem_integer_iff, map_div₀]
      refine (div_le_one₀ hpos).mpr ?_
      rw [hh₁_00, hh₁_apply i'.succ 0]
      exact hp₀_max (_, _) (Finset.mem_univ _)
    let cRow : Fin n → K := fun j' ↦
      (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j'.succ /
        (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0
    have hcRow_int : ∀ j', cRow j' ∈ 𝒪[K] := by
      intro j'
      rw [Valuation.mem_integer_iff, map_div₀]
      refine (div_le_one₀ hpos).mpr ?_
      rw [hh₁_00, hh₁_apply 0 j'.succ]
      exact hp₀_max (_, _) (Finset.mem_univ _)
    obtain ⟨L, hL_mem, hL_eq⟩ := colZeroElim_glInt cCol hcCol_int
    obtain ⟨R, hR_mem, hR_eq⟩ := colZeroElim_glInt cRow hcRow_int
    let h₂ : GL (Fin (n + 1)) K := L * h₁
    have hh₂_row0 (j : Fin (n + 1)) :
        (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j =
          (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j := by
      rw [Units.val_mul, hL_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [h0s, Fin.succ_ne_zero]
    have hh₂_col0 (i' : Fin n) :
        (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i'.succ 0 = 0 := by
      rw [Units.val_mul, hL_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.cases_succ, Fin.succ_inj]
      rw [Finset.sum_eq_single i']
      · simp [cCol, div_mul_cancel₀ _ hh₁_00_ne]
      · intro k _ hki
        have hne : i' ≠ k := hki.symm
        simp [hne]
      · intro hi'
        exact (hi' (Finset.mem_univ i')).elim
    let h₃ : GL (Fin (n + 1)) K := h₂ * glTranspose R
    have hh₃_00 : (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 =
        (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 := by
      change (h₂.val * R.val.transpose) 0 0 = _
      rw [hR_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [hh₂_row0, h0s]
    have hh₃_row0 (j' : Fin n) :
        (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j'.succ = 0 := by
      change (h₂.val * R.val.transpose) 0 j'.succ = 0
      rw [hR_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte,
        Fin.cases_succ, Fin.succ_inj, hh₂_row0]
      rw [Finset.sum_eq_single j']
      · simp [cRow, mul_div_cancel₀ _ hh₁_00_ne]
      · intro k _ hkj
        have hne : j' ≠ k := hkj.symm
        simp [hne]
      · intro hj'
        exact (hj' (Finset.mem_univ j')).elim
    have hh₃_col0 (i' : Fin n) :
        (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i'.succ 0 = 0 := by
      change (h₂.val * R.val.transpose) i'.succ 0 = 0
      rw [hR_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [hh₂_col0 i', h0s]
    let B : Matrix (Fin n) (Fin n) K :=
      (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix Fin.succ Fin.succ
    have hdet_h₃ : (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).det =
        (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 * B.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hzero : ∑ i' : Fin n,
          (-1 : K) ^ (i'.succ : ℕ) *
            (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i'.succ 0 *
            ((h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix i'.succ.succAbove Fin.succ).det
          = 0 :=
        Finset.sum_eq_zero fun i' _ ↦ by
          rw [hh₃_col0 i', mul_zero, zero_mul]
      rw [hzero, add_zero]
      simp [B]
    have hB_det_unit : IsUnit B.det := by
      rw [isUnit_iff_ne_zero]
      intro hB0
      have hdet0 : (h₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).det = 0 := by
        rw [hdet_h₃, hB0, mul_zero]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp h₃.isUnit).ne_zero hdet0
    let B_gl : GL (Fin n) K :=
      { val := B
        inv := B⁻¹
        val_inv := Matrix.mul_nonsing_inv B hB_det_unit
        inv_val := Matrix.nonsing_inv_mul B hB_det_unit }
    obtain ⟨u₁', u₂', d', hu₁', hu₂', hB_eq⟩ := exists_cartan_glIntSubgroup B_gl
    obtain ⟨U₁, hU₁_mem, hU₁_eq⟩ := blockEmbed_glInt u₁' hu₁'
    obtain ⟨U₂, hU₂_mem, hU₂_eq⟩ := blockEmbed_glInt u₂' hu₂'
    let d₀ : Kˣ := Units.mk0 ((h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0) hh₁_00_ne
    let d : Fin (n + 1) → Kˣ := Fin.cons d₀ d'
    have hh₃_eq : h₃ = U₁ * diagonalGL d * U₂ := by
      apply Units.ext
      have hrhs : (U₁ * diagonalGL d * U₂).val = U₁.val * ((diagonalGL d).val * U₂.val) := by
        rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc]
      rw [hrhs]
      refine Matrix.ext fun i j ↦ ?_
      rw [coe_diagonalGL, Matrix.mul_apply, Fin.sum_univ_succ]
      simp_rw [Matrix.diagonal_mul, hU₁_eq, hU₂_eq]
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rw [hh₃_00]
          simp [d, d₀]
        · rw [hh₃_row0 j']
          simp [Fin.succ_ne_zero]
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rw [hh₃_col0 i']
          simp [Fin.succ_ne_zero]
        · simp only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero,
            ↓reduceIte, mul_zero, zero_add, Fin.cons_succ, d]
          have hB_ij : B i' j' = (u₁'.val * ((diagonalGL d').val * u₂'.val)) i' j' := by
            have h1 := congrArg (fun M ↦ M i' j') (congrArg Units.val hB_eq)
            simpa [B_gl, Units.val_mul, Matrix.mul_assoc] using h1
          rw [coe_diagonalGL, Matrix.mul_apply] at hB_ij
          simp_rw [Matrix.diagonal_mul] at hB_ij
          exact hB_ij
    let k₁ : GL (Fin (n + 1)) K := PL⁻¹ * L⁻¹ * U₁
    let k₂ : GL (Fin (n + 1)) K := U₂ * (glTranspose R)⁻¹ * (glTranspose PR)⁻¹
    have hk₁_mem : k₁ ∈ Dynamics.glIntSubgroup K (n + 1) :=
      mul_mem (mul_mem (inv_mem hPL_mem) (inv_mem hL_mem)) hU₁_mem
    have hk₂_mem : k₂ ∈ Dynamics.glIntSubgroup K (n + 1) :=
      mul_mem (mul_mem hU₂_mem (inv_mem (glTranspose_mem_glIntSubgroup hR_mem)))
        (inv_mem (glTranspose_mem_glIntSubgroup hPR_mem))
    refine ⟨k₁, k₂, d, hk₁_mem, hk₂_mem, ?_⟩
    have hh_from_h₃ : h = PL⁻¹ * L⁻¹ * h₃ * (glTranspose R)⁻¹ * (glTranspose PR)⁻¹ := by
      dsimp only [h₃, h₂, h₁]
      group
    rw [hh_from_h₃, hh₃_eq]
    dsimp only [k₁, k₂]
    group

/-- **Double-Coset Transpose Symmetry (`mᵀ ∈ K_v m K_v`)**: for every finite place $v$ of $F$ and
every $m \in \mathrm{GL}_n(F_v)$, there exist $u_1, u_2 \in K_v$ such that
$m^{\mathsf{T}} = u_1 m u_2$. -/
theorem exists_hyperspecial_mul_eq_transpose {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (m : GL (Fin n) (v.adicCompletion F)) :
    ∃ u₁ u₂ : localHyperspecialSubgroup F n v,
      glTranspose m = u₁.1 * m * u₂.1 := by
  obtain ⟨k₁, k₂, d, hk₁, hk₂, hm⟩ := exists_cartan_glIntSubgroup m
  have hdiag : glTranspose (diagonalGL d) = diagonalGL d := by
    apply Units.ext
    change (diagonalGL d).val.transpose = (diagonalGL d).val
    rw [coe_diagonalGL, Matrix.diagonal_transpose]
  have hk₁' : k₁ ∈ localHyperspecialSubgroup F n v :=
    (mem_localHyperspecialSubgroup_iff_glInt k₁).mpr hk₁
  have hk₂' : k₂ ∈ localHyperspecialSubgroup F n v :=
    (mem_localHyperspecialSubgroup_iff_glInt k₂).mpr hk₂
  have hk₁T : glTranspose k₁ ∈ localHyperspecialSubgroup F n v :=
    glTranspose_mem_localHyperspecialSubgroup hk₁'
  have hk₂T : glTranspose k₂ ∈ localHyperspecialSubgroup F n v :=
    glTranspose_mem_localHyperspecialSubgroup hk₂'
  refine ⟨⟨glTranspose k₂ * k₁⁻¹, mul_mem hk₂T (inv_mem hk₁')⟩,
    ⟨k₂⁻¹ * glTranspose k₁, mul_mem (inv_mem hk₂') hk₁T⟩, ?_⟩
  have hmT : glTranspose m = glTranspose k₂ * diagonalGL d * glTranspose k₁ := by
    rw [hm, glTranspose_mul, glTranspose_mul, hdiag, mul_assoc]
  change glTranspose m = (glTranspose k₂ * k₁⁻¹) * m * (k₂⁻¹ * glTranspose k₁)
  rw [hmT, hm]
  group

end CartanDecomposition

/-! ### 2. Polynomial Unitary Satake Root Bounds -/

section SphericalBounds

variable {F : Type*} [Field F] [NumberField F]

/-- **Polynomial Unitary Satake Root Bound**: for any $n \ge 1$ and any unitary representation $\pi$
with `HasUnramifiedSatakeParameter π v α`, every Satake root satisfies
$\|\alpha_j\| \le (\mathrm{Ideal.absNorm}\,v.\mathrm{asIdeal})^{n^2 + n}$. -/
theorem norm_satake_le_absNorm_pow_of_unitary {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin n → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v α) (j : Fin n) :
    ‖(α j : ℂ)‖ ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 + n : ℕ)) := by
  have hu : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
  have hq_two : 2 ≤ Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq_pos : 0 < Ideal.absNorm v.asIdeal := zero_lt_two.trans_le hq_two
  have hq_one : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ Ideal.absNorm v.asIdeal)
  by_cases hlt1 : ‖(α j : ℂ)‖ ≤ 1
  · exact hlt1.trans (one_le_pow₀ hq_one)
  · push Not at hlt1
    obtain ⟨x₀, hinv, hx₀, heig⟩ := (hasUnramifiedSatakeParameter_iff π v α).mp hα
    obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    have hesymm_le : ∀ k : Fin n,
        ‖MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ))
          (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))‖ ≤
          ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) := by
      intro k
      obtain ⟨hfin, hk_eq⟩ := heig ϖ hϖ k
      let fq : Fintype (localHyperspecialSubgroup F n v ⧸
          sphericalDoubleCosetStab F n v ϖ (k.1 + 1)) := @Fintype.ofFinite _ hfin
      have hcard_le : (@Finset.univ _ fq).card ≤ (Ideal.absNorm v.asIdeal) ^ (n ^ 2) := by
        have hc : (@Finset.univ _ fq).card =
            Nat.card (localHyperspecialSubgroup F n v ⧸
              sphericalDoubleCosetStab F n v ϖ (k.1 + 1)) := by
          rw [Finset.card_univ, ← @Nat.card_eq_fintype_card _ fq]
        rw [hc]
        exact AdelicRankinSelberg.QuotientHaar.card_quotient_sphericalDoubleCosetStab_le hϖ
          (k.1 + 1)
      have hsum_norm :
          ‖(@Finset.univ _ fq).sum
            (sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ (k.1 + 1))‖ ≤
            ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) * ‖x₀‖ := by
        calc
          ‖(@Finset.univ _ fq).sum
              (sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ (k.1 + 1))‖
            ≤ (@Finset.univ _ fq).sum fun q ↦
                ‖sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ (k.1 + 1) q‖ :=
              norm_sum_le _ _
          _ = (@Finset.univ _ fq).sum fun _ ↦ ‖x₀‖ := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              obtain ⟨u, rfl⟩ := Quotient.exists_rep q
              rw [sphericalCosetTerm_mk, hu.norm_map]
          _ = ((@Finset.univ _ fq).card : ℝ) * ‖x₀‖ := by
              simp
          _ ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) * ‖x₀‖ := by
              gcongr
              exact_mod_cast hcard_le
      rw [hk_eq, norm_smul, norm_mul] at hsum_norm
      have hexp_nonneg : 0 ≤ (((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) := by
        positivity
      have hq_pow_ge_one : 1 ≤ ‖(Ideal.absNorm v.asIdeal : ℂ) ^
          ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_natCast_cpow_of_pos hq_pos, Complex.ofReal_re]
        exact Real.one_le_rpow hq_one hexp_nonneg
      have hle_mul :
          ‖MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))‖ * ‖x₀‖ ≤
            ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) * ‖x₀‖ := by
        calc
          ‖MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))‖ * ‖x₀‖
            ≤ (‖(Ideal.absNorm v.asIdeal : ℂ) ^
                ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)‖ *
              ‖MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ))
                (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))‖) * ‖x₀‖ := by
                gcongr
                exact le_mul_of_one_le_left (norm_nonneg _) hq_pow_ge_one
          _ ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) * ‖x₀‖ := hsum_norm
      exact le_of_mul_le_mul_right hle_mul hx₀_pos
    let z : ℂ := ((α j : ℂ))⁻¹
    have hαj_ne : (α j : ℂ) ≠ 0 := Units.ne_zero (α j)
    have hz_norm : ‖z‖ = ‖(α j : ℂ)‖⁻¹ := norm_inv (α j : ℂ)
    have hz_le_one : ‖z‖ ≤ 1 := by
      rw [hz_norm]
      exact inv_le_one_of_one_le₀ hlt1.le
    have heval0 : (unramifiedSatakeInvPoly (fun i : Fin n ↦ (α i : ℂ))).eval z = 0 := by
      rw [unramifiedSatakeInvPoly_def, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [z, hαj_ne]
    have hdeg : (unramifiedSatakeInvPoly (fun i : Fin n ↦ (α i : ℂ))).natDegree < n + 1 := by
      rw [unramifiedSatakeInvPoly_def]
      refine Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans ?_)
      calc
        ∑ i ∈ (Finset.univ : Finset (Fin n)),
            (1 - C (α i : ℂ) * X).natDegree
          ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)), 1 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
        _ = n := by simp
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ'] at heval0
    have h0_coeff : (unramifiedSatakeInvPoly (fun i : Fin n ↦ (α i : ℂ))).coeff 0 * z ^ 0 = 1 := by
      rw [pow_zero, mul_one, Polynomial.coeff_zero_eq_eval_zero,
        eval_zero_unramifiedSatakeInvPoly]
    rw [h0_coeff] at heval0
    have hone_eq : (1 : ℂ) = -∑ k ∈ Finset.range n,
        (unramifiedSatakeInvPoly (fun i : Fin n ↦ (α i : ℂ))).coeff (k + 1) * z ^ (k + 1) :=
      eq_neg_of_add_eq_zero_right heval0
    have hone_le : (1 : ℝ) ≤ ((n : ℝ) * ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ))) * ‖z‖ := by
      calc
        (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖∑ k ∈ Finset.range n,
              (unramifiedSatakeInvPoly (fun i : Fin n ↦ (α i : ℂ))).coeff (k + 1) *
                z ^ (k + 1)‖ := by
              rw [hone_eq, norm_neg]
        _ ≤ ∑ k ∈ Finset.range n,
              ‖(unramifiedSatakeInvPoly (fun i : Fin n ↦ (α i : ℂ))).coeff (k + 1) *
                z ^ (k + 1)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range n,
              ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) * ‖z‖ := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_lt : k < n := Finset.mem_range.mp hk
              rw [norm_mul, coeff_unramifiedSatakeInvPoly, norm_mul, norm_pow, norm_neg, norm_one,
                one_pow, one_mul, norm_pow, pow_succ']
              have hpow_le : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_le_one
              calc
                ‖MvPolynomial.aeval (fun i : Fin n ↦ (α i : ℂ))
                    (MvPolynomial.esymm (Fin n) ℂ (k + 1))‖ * (‖z‖ * ‖z‖ ^ k)
                  ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) * (‖z‖ * 1) := by
                    gcongr
                    exact hesymm_le ⟨k, hk_lt⟩
                _ = ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) * ‖z‖ := by ring
        _ = ((n : ℝ) * ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ))) * ‖z‖ := by
              simp [mul_assoc]
    have hnorm_pos : 0 < ‖(α j : ℂ)‖ := zero_lt_one.trans hlt1
    have hαj_le_n : ‖(α j : ℂ)‖ ≤ (n : ℝ) * ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) := by
      rw [hz_norm] at hone_le
      have hmul := mul_le_mul_of_nonneg_right hone_le hnorm_pos.le
      rwa [one_mul, inv_mul_cancel_right₀ hnorm_pos.ne'] at hmul
    have hn_le_qpow : (n : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ n := by
      have hn_nat : n ≤ (Ideal.absNorm v.asIdeal) ^ n :=
        (Nat.lt_pow_self (by omega : 1 < 2)).le.trans (Nat.pow_le_pow_left hq_two n)
      exact_mod_cast hn_nat
    calc
      ‖(α j : ℂ)‖ ≤ (n : ℝ) * ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) := hαj_le_n
      _ ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ n) *
            ((Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 : ℕ)) := by
            gcongr
      _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2 + n : ℕ) := by
            rw [← pow_add, add_comm]

end SphericalBounds

end AutomorphicForm.RankinSelberg.CuspidalStandardL

end PaperLib
