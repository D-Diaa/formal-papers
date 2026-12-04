/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenWeierstrass

import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Length
import Mathlib.Tactic.Ring

/-!
# Presentation-Independent Initial Fitting Ideals over Commutative Rings and DVRs

Formalizes the foundational commutative-algebraic theory of the $0$-th (initial) Fitting ideal
$\mathrm{Fitt}_{0}^{R}(M)$ of a finitely presented module $M$ over a commutative ring $R$, proved
strictly from standard Lean axioms:

1. **Minor Ideals and Fitting's Lemma**:
   defines the $n \times n$ minor ideal `fittBaseMinorIdeal A` of an $n \times m$ relation matrix
   $A$, proves its invariance under elementary presentation moves (column span changes, row
   permutations, adding redundant generators), and deduces presentation independence of
   `fittBaseFitt0 R M`.
2. **Exact Evaluations and Functoriality**:
   computes $\mathrm{Fitt}_{0}^{R}(R / I) = I$ for every finitely generated ideal $I$, proves
   multiplicativity $\mathrm{Fitt}_{0}^{R}(M \times N) = \mathrm{Fitt}_{0}^{R}(M) \cdot
   \mathrm{Fitt}_{0}^{R}(N)$ via block-diagonal determinant expansion, and proves localization
   compatibility $\mathrm{Fitt}_{0}^{R}(M) \cdot S^{-1}R = \mathrm{Fitt}_{0}^{S^{-1}R}(S^{-1}M)$.
3. **Exact DVR Formula**:
   proves $\mathrm{Fitt}_{0}^{D}(N) = \mathfrak{m}_{D}^{\mathrm{length}_{D}(N)}$ for every finitely
   generated torsion module $N$ over a discrete valuation ring $D$.
-/

open IsLocalRing IsDiscreteValuationRing
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

public section

/-! ### 1. Finite-Product Localization Helper -/

/-- Localization at any submonoid $S \subseteq R$ commutes with finite products of $R$-modules. -/
noncomputable def fittBaseLocalizedPiEquiv {R : Type*} [CommRing R] (S : Submonoid R)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Type*)
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] :
    LocalizedModule S (∀ i, F i) ≃ₗ[Localization S] (∀ i, LocalizedModule S (F i)) :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun i ↦ LocalizedModule.map S (LinearMap.proj i))
    ⟨fun x y hxy ↦ LocalizedModule.induction_on₂ (fun a b sa sb hxy ↦ by
      have hi : ∀ i, ∃ u : S, (u : R) • ((sb : R) • a i) = (u : R) • ((sa : R) • b i) := fun i ↦ by
        have h1 := congr_fun hxy i
        rw [LinearMap.pi_apply, LinearMap.pi_apply, LocalizedModule.map_mk,
          LocalizedModule.map_mk, LinearMap.proj_apply, LinearMap.proj_apply,
          LocalizedModule.mk_eq] at h1
        exact h1
      choose u hu using hi
      rw [LocalizedModule.mk_eq]
      refine ⟨∏ i, u i, funext fun i ↦ ?_⟩
      obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ i)
      have hval : ((∏ j, u j : S) : R) = (u i : R) * (w : R) := by
        simpa using congr_arg Subtype.val hw
      change ((∏ j, u j : S) : R) • ((sb : R) • a i) = ((∏ j, u j : S) : R) • ((sa : R) • b i)
      rw [hval, mul_comm, mul_smul, mul_smul, hu i]) x y hxy,
    fun y ↦ by
      have hex : ∀ i, ∃ p : F i × S, LocalizedModule.mk p.1 p.2 = y i := fun i ↦
        LocalizedModule.induction_on (fun a s ↦ ⟨(a, s), rfl⟩) (y i)
      choose p hp using hex
      let Sprod : S := ∏ j, (p j).2
      refine ⟨LocalizedModule.mk (fun i ↦ (∏ j ∈ Finset.univ.erase i, ((p j).2 : R)) • (p i).1)
        Sprod, funext fun i ↦ ?_⟩
      rw [LinearMap.pi_apply, LocalizedModule.map_mk, ← hp i, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      have hprod : ((p i).2 : R) * (∏ j ∈ Finset.univ.erase i, ((p j).2 : R)) = (Sprod : R) := by
        have hcoe : (Sprod : R) = ∏ j, ((p j).2 : R) := map_prod S.subtype (fun j ↦ (p j).2) _
        rw [hcoe]
        exact Finset.mul_prod_erase Finset.univ (fun j ↦ ((p j).2 : R)) (Finset.mem_univ i)
      change (1 : R) • (((p i).2 : R) • ((∏ j ∈ Finset.univ.erase i, ((p j).2 : R)) • (p i).1)) =
        (1 : R) • ((Sprod : R) • (p i).1)
      rw [one_smul, one_smul, ← mul_smul, hprod]⟩

/-- Evaluation of `fittBaseLocalizedPiEquiv` on a fraction `LocalizedModule.mk v s`. -/
@[simp]
theorem fittBase_localizedPiEquiv_mk {R : Type*} [CommRing R] (S : Submonoid R)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Type*)
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] (v : ∀ i, F i) (s : S) (i : ι) :
    fittBaseLocalizedPiEquiv S F (LocalizedModule.mk v s) i = LocalizedModule.mk (v i) s := by
  rw [fittBaseLocalizedPiEquiv]
  change (LinearMap.pi fun j ↦ LocalizedModule.map S (LinearMap.proj j))
    (LocalizedModule.mk v s) i = _
  rw [LinearMap.pi_apply, LocalizedModule.map_mk, LinearMap.proj_apply]

/-! ### 2. Minor Ideals and Fitting's Lemma -/

/-- The **minor ideal** of an $n \times m$ matrix $A$ over a commutative ring $R$, generated by
all $n \times n$ minors $\det(A \circ (\mathrm{id}, \sigma))$ ($\sigma : \mathrm{Fin}\, n \to
\mathrm{Fin}\, m$). -/
@[expose]
def fittBaseMinorIdeal {R : Type*} [CommRing R] {n m : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    Ideal R :=
  Ideal.span { d : R | ∃ σ : Fin n → Fin m, (A.submatrix id σ).det = d }

/-- For a square $n \times n$ matrix $A$, `fittBaseMinorIdeal A = Ideal.span {A.det}`. -/
@[simp]
theorem fittBase_minorIdeal_square {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : fittBaseMinorIdeal A = Ideal.span {A.det} := by
  refine le_antisymm ?_
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨id, by simp⟩))
  rw [fittBaseMinorIdeal, Ideal.span_le]
  rintro d ⟨σ, rfl⟩
  by_cases hinj : Function.Injective σ
  · let e : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
    have hsub : A.submatrix id σ = A.submatrix id e := rfl
    rw [hsub, Matrix.det_permute' e A]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
    have h0 : (A.submatrix id σ).det = 0 :=
      Matrix.det_zero_of_column_eq (M := A.submatrix id σ) hne fun k ↦ congr_arg (A k) hij
    rw [h0]; exact Ideal.zero_mem _

private lemma fittBase_minorIdeal_mul_le {R : Type*} [CommRing R] {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₂) R) (B : Matrix (Fin m₂) (Fin m₁) R) :
    fittBaseMinorIdeal (A * B) ≤ fittBaseMinorIdeal A := by
  rw [fittBaseMinorIdeal, Ideal.span_le]
  rintro d ⟨σ, rfl⟩
  let C : Matrix (Fin m₂) (Fin n) R := B.submatrix id σ
  have hEq : (A * B).submatrix id σ = A * C := by ext i j; simp [C, Matrix.mul_apply]
  rw [hEq, ← Matrix.det_transpose, Matrix.transpose_mul]
  have hcol : ∀ i : Fin n, (Cᵀ * Aᵀ) i = ∑ k : Fin m₂, C k i • Aᵀ k := fun i ↦ by
    ext j; simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply]
  have hdet : (Cᵀ * Aᵀ).det =
      ∑ τ : Fin n → Fin m₂, (∏ i : Fin n, C (τ i) i) * (A.submatrix id τ).det := by
    change Matrix.detRowAlternating.toMultilinearMap (fun i ↦ (Cᵀ * Aᵀ) i) = _
    simp_rw [hcol]
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    have htr : Matrix.detRowAlternating.toMultilinearMap (fun i ↦ Aᵀ (τ i)) =
        (A.submatrix id τ).det := by
      rw [← Matrix.det_transpose]; rfl
    simpa [smul_eq_mul] using congr_arg ((∏ i : Fin n, C (τ i) i) * ·) htr
  rw [hdet]
  exact Ideal.sum_mem _ fun τ _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨τ, rfl⟩)

private lemma fittBase_minorIdeal_eq_of_range_eq {R : Type*} [CommRing R] {n m₁ m₂ : ℕ}
    {A₁ : Matrix (Fin n) (Fin m₁) R} {A₂ : Matrix (Fin n) (Fin m₂) R}
    (h : LinearMap.range A₁.mulVecLin = LinearMap.range A₂.mulVecLin) :
    fittBaseMinorIdeal A₁ = fittBaseMinorIdeal A₂ := by
  have hle : ∀ {k₁ k₂ : ℕ} (X : Matrix (Fin n) (Fin k₁) R) (Y : Matrix (Fin n) (Fin k₂) R),
      LinearMap.range X.mulVecLin ≤ LinearMap.range Y.mulVecLin →
      fittBaseMinorIdeal X ≤ fittBaseMinorIdeal Y := fun X Y hXY ↦ by
    have hcol : ∀ j, ∃ v : Fin _ → R, Y.mulVec v = X.col j := fun j ↦
      hXY ⟨Pi.single j 1, funext fun i ↦ by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    choose v hv using hcol
    let B : Matrix (Fin _) (Fin _) R := Matrix.of fun k j ↦ v j k
    have hX : X = Y * B := by
      ext i j
      simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct] using (congr_fun (hv j) i).symm
    rw [hX]; exact fittBase_minorIdeal_mul_le Y B
  exact le_antisymm (hle A₁ A₂ h.le) (hle A₂ A₁ h.symm.le)

private lemma fittBase_minorIdeal_reindex_rows {R : Type*} [CommRing R] {n m : ℕ}
    (e : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin m) R) :
    fittBaseMinorIdeal (A.submatrix e id) = fittBaseMinorIdeal A := by
  have hle : ∀ (p : Equiv.Perm (Fin n)) (B : Matrix (Fin n) (Fin m) R),
      fittBaseMinorIdeal (B.submatrix p id) ≤ fittBaseMinorIdeal B := fun p B ↦ by
    rw [fittBaseMinorIdeal, Ideal.span_le]
    rintro d ⟨σ, rfl⟩
    have hsub : (B.submatrix p id).submatrix id σ = (B.submatrix id σ).submatrix p id := rfl
    rw [hsub, Matrix.det_permute]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨σ, rfl⟩)
  refine le_antisymm (hle e A) ?_
  have hback : A = (A.submatrix e id).submatrix e.symm id := by ext i j; simp
  conv_lhs => rw [hback]
  exact hle e.symm (A.submatrix e id)

private lemma fittBase_minorIdeal_add_gen {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (c : Fin n → R) :
    let A' : Matrix (Fin (n + 1)) (Fin (m + 1)) R := Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.lastCases (1 : R) (fun _ ↦ 0) j)
        (fun i₀ ↦ Fin.lastCases (-c i₀) (fun j₀ ↦ A i₀ j₀) j) i
    fittBaseMinorIdeal A' = fittBaseMinorIdeal A := by
  intro A'
  refine le_antisymm ?_ ?_
  · rw [fittBaseMinorIdeal, fittBaseMinorIdeal, Ideal.span_le]
    rintro d ⟨τ, rfl⟩
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := A'.submatrix id τ
    by_cases hdup : ∃ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ ∧ τ j₁ = Fin.last m ∧ τ j₂ = Fin.last m
    · obtain ⟨j₁, j₂, hne, h1, h2⟩ := hdup
      have h0 : M.det = 0 := Matrix.det_zero_of_column_eq (M := M) hne fun k ↦ by
        simp [M, h1, h2]
      rw [h0]; exact Ideal.zero_mem _
    · rw [Matrix.det_succ_row M (Fin.last n)]
      refine Ideal.sum_mem _ fun j _ ↦ ?_
      by_cases hj : τ j = Fin.last m
      · have hlt : ∀ k : Fin n, (τ (j.succAbove k)).1 < m := fun k ↦
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (τ (j.succAbove k)).2) fun heq ↦
            hdup ⟨j, j.succAbove k, (Fin.succAbove_ne j k).symm, hj, Fin.ext heq⟩
        let σ : Fin n → Fin m := fun k ↦ ⟨(τ (j.succAbove k)).1, hlt k⟩
        have hsub : M.submatrix (Fin.last n).succAbove j.succAbove = A.submatrix id σ := by
          ext a b
          have hτb : τ (j.succAbove b) = (σ b).castSucc := Fin.ext rfl
          simp [M, A', hτb, Fin.succAbove_last]
        rw [hsub]
        exact Ideal.mul_mem_left _ _
          (Ideal.subset_span (show (A.submatrix id σ).det ∈
            { d : R | ∃ σ : Fin n → Fin m, (A.submatrix id σ).det = d } from ⟨σ, rfl⟩))
      · obtain ⟨j₀, hj₀⟩ := Fin.exists_castSucc_eq.mpr hj
        have h0 : M (Fin.last n) j = 0 := by simp [M, A', ← hj₀]
        rw [h0, mul_zero, zero_mul]; exact Ideal.zero_mem _
  · rw [fittBaseMinorIdeal, fittBaseMinorIdeal, Ideal.span_le]
    rintro d ⟨σ, rfl⟩
    let τ : Fin (n + 1) → Fin (m + 1) := Fin.lastCases (Fin.last m) (fun k ↦ (σ k).castSucc)
    have hdet : (A'.submatrix id τ).det = (A.submatrix id σ).det := by
      rw [Matrix.det_succ_row _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
      · have hsub : (A'.submatrix id τ).submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
            A.submatrix id σ := by ext a b; simp [A', τ, Fin.succAbove_last]
        have hsign : (-1 : R) ^ ((Fin.last n : Fin (n + 1)).1 + (Fin.last n : Fin (n + 1)).1) =
            1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        have hentry : (A'.submatrix id τ) (Fin.last n) (Fin.last n) = 1 := by simp [A', τ]
        rw [hsub, hentry, mul_one, mul_comm, hsign, mul_one]
      · intro j _ hjn
        obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hjn
        have h0 : (A'.submatrix id τ) (Fin.last n) j₀.castSucc = 0 := by simp [A', τ]
        rw [h0, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact Ideal.subset_span ⟨τ, hdet⟩

private def fittBase_piFinSumEquiv (R : Type*) [CommRing R] (n k : ℕ) :
    ((Fin n → R) × (Fin k → R)) ≃ₗ[R] (Fin (n + k) → R) :=
  { toFun := fun p i ↦ Sum.elim p.1 p.2 ((finSumFinEquiv (m := n) (n := k)).symm i)
    invFun := fun v ↦ (fun i ↦ v (finSumFinEquiv (m := n) (n := k) (Sum.inl i)),
      fun j ↦ v (finSumFinEquiv (m := n) (n := k) (Sum.inr j)))
    left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
    right_inv := fun v ↦ funext fun i ↦ by
      obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := n) (n := k)).surjective i
      cases s <;> simp
    map_add' := fun _ _ ↦ funext fun i ↦ by
      obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := n) (n := k)).surjective i
      cases s <;> simp
    map_smul' := fun _ _ ↦ funext fun i ↦ by
      obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := n) (n := k)).surjective i
      cases s <;> simp }

private lemma fittBase_minorIdeal_eq_of_presentations {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n₁ m₁ n₂ m₂ : ℕ}
    {π₁ : (Fin n₁ → R) →ₗ[R] M} {A₁ : Matrix (Fin n₁) (Fin m₁) R}
    (hπ₁ : Function.Surjective π₁) (hker₁ : LinearMap.range A₁.mulVecLin = LinearMap.ker π₁)
    {π₂ : (Fin n₂ → R) →ₗ[R] M} {A₂ : Matrix (Fin n₂) (Fin m₂) R}
    (hπ₂ : Function.Surjective π₂) (hker₂ : LinearMap.range A₂.mulVecLin = LinearMap.ker π₂) :
    fittBaseMinorIdeal A₁ = fittBaseMinorIdeal A₂ := by
  have hstep : ∀ {n m : ℕ} (π : (Fin n → R) →ₗ[R] M) (A : Matrix (Fin n) (Fin m) R)
      (_ : Function.Surjective π) (_ : LinearMap.range A.mulVecLin = LinearMap.ker π)
      (k : ℕ) (w : Fin k → M),
      ∃ (B : Matrix (Fin (n + k)) (Fin (m + k)) R),
        LinearMap.range B.mulVecLin =
          LinearMap.ker (LinearMap.comp (π.coprod (Fintype.linearCombination R w))
            (fittBase_piFinSumEquiv R n k).symm.toLinearMap) ∧
        fittBaseMinorIdeal B = fittBaseMinorIdeal A := by
    intro n m π A hπ hker k
    induction k with
    | zero =>
      intro w
      refine ⟨A, ?_, rfl⟩
      rw [hker]; ext v
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.coprod_apply, fittBase_piFinSumEquiv, LinearEquiv.coe_symm_mk]
      have h0 : Fintype.linearCombination R w
          (fun j : Fin 0 ↦ v (finSumFinEquiv (m := n) (n := 0) (Sum.inr j))) = 0 := by
        simp [Fintype.linearCombination_apply]
      rw [h0, add_zero]
      have hv : (fun i : Fin n ↦ v (finSumFinEquiv (m := n) (n := 0) (Sum.inl i))) = v :=
        funext fun _ ↦ rfl
      rw [hv]
    | succ k ih =>
      intro w
      obtain ⟨B, hBker, hBmin⟩ := ih (fun i ↦ w i.castSucc)
      obtain ⟨c, hc⟩ := hπ (w (Fin.last k))
      let c' : Fin (n + k) → R := fun i ↦ if hi : i.1 < n then c ⟨i.1, hi⟩ else 0
      let B' : Matrix (Fin (n + k + 1)) (Fin (m + k + 1)) R := Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases (1 : R) (fun _ ↦ 0) j)
          (fun i₀ ↦ Fin.lastCases (-c' i₀) (fun j₀ ↦ B i₀ j₀) j) i
      refine ⟨B', ?_, (fittBase_minorIdeal_add_gen B c').trans hBmin⟩
      let πk : (Fin (n + k) → R) →ₗ[R] M :=
        (π.coprod (Fintype.linearCombination R fun i : Fin k ↦ w i.castSucc)).comp
          (fittBase_piFinSumEquiv R n k).symm.toLinearMap
      have hπk_c' : πk c' = w (Fin.last k) := by
        rw [← hc]
        have h1 : (fittBase_piFinSumEquiv R n k).symm c' = (c, 0) :=
          Prod.ext (funext fun i ↦ by simp [c', fittBase_piFinSumEquiv, finSumFinEquiv])
            (funext fun j ↦ by simp [c', fittBase_piFinSumEquiv, finSumFinEquiv])
        change (π.coprod _) ((fittBase_piFinSumEquiv R n k).symm c') = π c
        rw [h1]; simp
      have hπ_split : ∀ v : Fin (n + k + 1) → R,
          ((π.coprod (Fintype.linearCombination R w)).comp
            (fittBase_piFinSumEquiv R n (k + 1)).symm.toLinearMap) v =
          πk (fun i ↦ v i.castSucc) + v (Fin.last (n + k)) • w (Fin.last k) := fun v ↦ by
        simp only [πk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coprod_apply,
          fittBase_piFinSumEquiv, LinearEquiv.coe_symm_mk, Fintype.linearCombination_apply,
          Fin.sum_univ_castSucc, add_assoc]
        rfl
      ext v
      rw [LinearMap.mem_ker, hπ_split, LinearMap.mem_range]
      constructor
      · rintro ⟨u, rfl⟩
        have hlast : B'.mulVecLin u (Fin.last (n + k)) = u (Fin.last (m + k)) := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, B']
        have hcast : (fun i : Fin (n + k) ↦ B'.mulVecLin u i.castSucc) =
            B.mulVecLin (fun j ↦ u j.castSucc) - u (Fin.last (m + k)) • c' := funext fun i ↦ by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, B', sub_eq_add_neg, mul_comm]
        rw [hlast, hcast, map_sub, map_smul, hπk_c']
        have hB0 : πk (B.mulVecLin fun j ↦ u j.castSucc) = 0 :=
          (LinearMap.mem_ker).mp (hBker ▸ ⟨fun j ↦ u j.castSucc, rfl⟩)
        rw [hB0, zero_sub, neg_add_cancel]
      · intro hv
        have hmem : (fun i : Fin (n + k) ↦ v i.castSucc) + v (Fin.last (n + k)) • c' ∈
            LinearMap.ker πk := by
          rw [LinearMap.mem_ker, map_add, map_smul, hπk_c']; exact hv
        obtain ⟨u₀, hu₀⟩ := hBker.symm ▸ hmem
        refine ⟨Fin.lastCases (v (Fin.last (n + k))) u₀, funext fun i ↦ ?_⟩
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · change ∑ j : Fin (m + k + 1), B' (Fin.last (n + k)) j *
              Fin.lastCases (v (Fin.last (n + k))) u₀ j = v (Fin.last (n + k))
          rw [Fin.sum_univ_castSucc]
          simp [B']
        · have hi₀ := congr_fun hu₀ i₀
          change ∑ j : Fin (m + k + 1), B' i₀.castSucc j *
              Fin.lastCases (v (Fin.last (n + k))) u₀ j = v i₀.castSucc
          rw [Fin.sum_univ_castSucc]
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, B', Matrix.of_apply,
            Fin.lastCases_castSucc, Fin.lastCases_last, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul] at hi₀ ⊢
          rw [hi₀]; ring
  obtain ⟨B₁, hB₁ker, hB₁min⟩ := hstep π₁ A₁ hπ₁ hker₁ n₂ (fun j ↦ π₂ (Pi.single j 1))
  obtain ⟨B₂, hB₂ker, hB₂min⟩ := hstep π₂ A₂ hπ₂ hker₂ n₁ (fun i ↦ π₁ (Pi.single i 1))
  let eSwap : Fin (n₁ + n₂) ≃ Fin (n₂ + n₁) :=
    (finSumFinEquiv (m := n₁) (n := n₂)).symm.trans
      ((Equiv.sumComm (Fin n₁) (Fin n₂)).trans (finSumFinEquiv (m := n₂) (n := n₁)))
  let B₂' : Matrix (Fin (n₁ + n₂)) (Fin (m₂ + n₁)) R := B₂.submatrix eSwap id
  have hker_eq : LinearMap.range B₁.mulVecLin = LinearMap.range B₂'.mulVecLin := by
    rw [hB₁ker]
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    have hEq_π : ∀ u : Fin (n₁ + n₂) → R,
        (π₁.coprod (Fintype.linearCombination R fun j ↦ π₂ (Pi.single j 1)))
          ((fittBase_piFinSumEquiv R n₁ n₂).symm u) =
        (π₂.coprod (Fintype.linearCombination R fun i ↦ π₁ (Pi.single i 1)))
          ((fittBase_piFinSumEquiv R n₂ n₁).symm (u ∘ eSwap.symm)) := fun u ↦ by
      have h1 : ∀ f : Fin n₁ → R, Fintype.linearCombination R (fun i ↦ π₁ (Pi.single i 1)) f =
          π₁ f := fun f ↦ by
        rw [Fintype.linearCombination_apply]
        calc ∑ i, f i • π₁ (Pi.single i 1) = π₁ (∑ i, f i • Pi.single i 1) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
          _ = π₁ f := congr_arg π₁ (funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply])
      have h2 : ∀ g : Fin n₂ → R, Fintype.linearCombination R (fun j ↦ π₂ (Pi.single j 1)) g =
          π₂ g := fun g ↦ by
        rw [Fintype.linearCombination_apply]
        calc ∑ j, g j • π₂ (Pi.single j 1) = π₂ (∑ j, g j • Pi.single j 1) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ (map_smul _ _ _).symm
          _ = π₂ g := congr_arg π₂ (funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply])
      simp only [LinearMap.coprod_apply, h1, h2, fittBase_piFinSumEquiv, LinearEquiv.coe_symm_mk]
      rw [add_comm]
      congr 1 <;> (congr 1; ext i; simp [eSwap])
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hEq_π v]
    have hB₂v : (v ∘ eSwap.symm) ∈ LinearMap.range B₂.mulVecLin ↔
        (π₂.coprod (Fintype.linearCombination R fun i ↦ π₁ (Pi.single i 1)))
          ((fittBase_piFinSumEquiv R n₂ n₁).symm (v ∘ eSwap.symm)) = 0 := by
      rw [hB₂ker]; rfl
    rw [← hB₂v, LinearMap.mem_range]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, funext fun i ↦ by
      simpa [B₂', Matrix.mulVec, dotProduct] using congr_fun hw (eSwap i)⟩,
      fun ⟨w, hw⟩ ↦ ⟨w, funext fun i ↦ by
        simpa [B₂', Matrix.mulVec, dotProduct] using congr_fun hw (eSwap.symm i)⟩⟩
  have hB₂'_min : fittBaseMinorIdeal B₂' = fittBaseMinorIdeal B₂ := by
    let eCast : Fin (n₁ + n₂) ≃ Fin (n₂ + n₁) := finCongr (Nat.add_comm n₁ n₂)
    let p : Equiv.Perm (Fin (n₂ + n₁)) := eCast.symm.trans eSwap
    have hB₂'eq : ∀ σ : Fin (n₁ + n₂) → Fin (m₂ + n₁),
        (B₂'.submatrix id σ).det =
          ((B₂.submatrix p id).submatrix id (σ ∘ eCast.symm)).det := fun σ ↦ by
      rw [← Matrix.det_reindex_self eCast (B₂'.submatrix id σ)]; rfl
    have hmin_eq : fittBaseMinorIdeal B₂' = fittBaseMinorIdeal (B₂.submatrix p id) := by
      refine le_antisymm ?_ ?_
      · rw [fittBaseMinorIdeal, Ideal.span_le]
        rintro d ⟨σ, rfl⟩
        rw [hB₂'eq σ]; exact Ideal.subset_span ⟨σ ∘ eCast.symm, rfl⟩
      · rw [fittBaseMinorIdeal, Ideal.span_le]
        rintro d ⟨τ, rfl⟩
        have hτ : τ = (τ ∘ eCast) ∘ eCast.symm := funext fun i ↦ by simp
        rw [hτ, ← hB₂'eq (τ ∘ eCast)]
        exact Ideal.subset_span ⟨τ ∘ eCast, rfl⟩
    rw [hmin_eq, fittBase_minorIdeal_reindex_rows]
  rw [← hB₁min, fittBase_minorIdeal_eq_of_range_eq hker_eq, hB₂'_min, hB₂min]

/-- Canonical **initial ($0$-th) Fitting ideal** $\mathrm{Fitt}_{0}^{R}(M)$ of a finitely
presented $R$-module $M$ (defined to be $\bot$ if $M$ admits no finite presentation). By Fitting's
Lemma (`fittBase_fitt0_eq_minorIdeal`), its value is independent of the choice of presentation. -/
@[expose]
noncomputable def fittBaseFitt0 (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : Ideal R :=
  @dite _ (∃ (n m : ℕ) (π : (Fin n → R) →ₗ[R] M) (A : Matrix (Fin n) (Fin m) R),
      Function.Surjective π ∧ LinearMap.range A.mulVecLin = LinearMap.ker π)
    (Classical.propDecidable _)
    (fun h ↦ fittBaseMinorIdeal
      (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))))
    (fun _ ↦ ⊥)

/-- **Fitting's Lemma**: for any finite presentation $R^{m} \xrightarrow{A} R^{n}
\xrightarrow{\pi} M \to 0$, $\mathrm{Fitt}_{0}^{R}(M) = \mathrm{fittBaseMinorIdeal}(A)$. -/
theorem fittBase_fitt0_eq_minorIdeal {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n m : ℕ} (π : (Fin n → R) →ₗ[R] M) (A : Matrix (Fin n) (Fin m) R)
    (hπ : Function.Surjective π) (hker : LinearMap.range A.mulVecLin = LinearMap.ker π) :
    fittBaseFitt0 R M = fittBaseMinorIdeal A := by
  have hex : ∃ (n₀ m₀ : ℕ) (π₀ : (Fin n₀ → R) →ₗ[R] M) (A₀ : Matrix (Fin n₀) (Fin m₀) R),
      Function.Surjective π₀ ∧ LinearMap.range A₀.mulVecLin = LinearMap.ker π₀ :=
    ⟨n, m, π, A, hπ, hker⟩
  unfold fittBaseFitt0
  split_ifs with h
  · have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec h)))
    exact fittBase_minorIdeal_eq_of_presentations hsp.1 hsp.2 hπ hker
  · exact absurd hex h

/-- Every finitely generated module over a Noetherian ring admits a finite presentation. -/
theorem fittBase_exists_finPres_of_noetherian {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (n m : ℕ) (π : (Fin n → R) →ₗ[R] M) (A : Matrix (Fin n) (Fin m) R),
      Function.Surjective π ∧ LinearMap.range A.mulVecLin = LinearMap.ker π := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let π : (Fin s.card → R) →ₗ[R] M := Fintype.linearCombination R (fun i ↦ (e i).1)
  have hπ : Function.Surjective π := fun x ↦ by
    have hx : x ∈ Submodule.span R (Set.range fun i ↦ (e i).1) := by
      have hr : Set.range (fun i : Fin s.card ↦ (e i).1) = (s : Set M) := by
        ext y; simp only [Set.mem_range, Finset.mem_coe]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
      rw [hr, hs]; exact Submodule.mem_top
    rw [← Fintype.range_linearCombination] at hx; exact hx
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (LinearMap.ker π)
  let et : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let A : Matrix (Fin s.card) (Fin t.card) R := Matrix.of fun i j ↦ (et j).1 i
  refine ⟨s.card, t.card, π, A, hπ, ?_⟩
  have hcol : ∀ j : Fin t.card, A.mulVecLin (Pi.single j 1) = (et j).1 := fun j ↦
    funext fun i ↦ by
      simp [A, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← ht]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    have hu : A.mulVecLin u = ∑ j : Fin t.card, u j • (et j).1 := by
      have hu' : u = ∑ j : Fin t.card, u j • Pi.single j 1 := funext fun j ↦ by
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu', map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hcol j]
    rw [hu]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (et j).2)
  · rw [Submodule.span_le]
    intro v hv
    exact ⟨Pi.single (et.symm ⟨v, hv⟩) 1, by rw [hcol]; simp⟩

/-! ### 3. Exact Evaluations, Functoriality, and DVR Formula -/

/-- The $0$-th Fitting ideal of any subsingleton module is $\top$. -/
@[simp]
theorem fittBase_fitt0_of_subsingleton (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Subsingleton M] : fittBaseFitt0 R M = ⊤ := by
  let π : (Fin 0 → R) →ₗ[R] M := 0
  let A : Matrix (Fin 0) (Fin 0) R := Matrix.of fun i _ ↦ i.elim0
  have hker : LinearMap.range A.mulVecLin = LinearMap.ker π := by
    ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, funext fun i ↦ i.elim0⟩⟩
  rw [fittBase_fitt0_eq_minorIdeal π A (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩) hker,
    fittBase_minorIdeal_square]
  simp

/-- The $0$-th Fitting ideal is invariant under $R$-linear equivalence. -/
theorem fittBase_fitt0_of_linearEquiv {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) : fittBaseFitt0 R M = fittBaseFitt0 R N := by
  by_cases hM : ∃ (n m : ℕ) (π : (Fin n → R) →ₗ[R] M) (A : Matrix (Fin n) (Fin m) R),
      Function.Surjective π ∧ LinearMap.range A.mulVecLin = LinearMap.ker π
  · obtain ⟨n, m, π, A, hπ, hker⟩ := hM
    rw [fittBase_fitt0_eq_minorIdeal π A hπ hker,
      fittBase_fitt0_eq_minorIdeal (e.toLinearMap.comp π) A (e.surjective.comp hπ)
        (by rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, hker])]
  · have hN : ¬ ∃ (n m : ℕ) (π : (Fin n → R) →ₗ[R] N) (A : Matrix (Fin n) (Fin m) R),
        Function.Surjective π ∧ LinearMap.range A.mulVecLin = LinearMap.ker π := by
      rintro ⟨n, m, π, A, hπ, hker⟩
      exact hM ⟨n, m, e.symm.toLinearMap.comp π, A, e.symm.surjective.comp hπ,
        by rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, hker]⟩
    unfold fittBaseFitt0
    rw [dite_eq_right_of_eq_false (eq_false hM), dite_eq_right_of_eq_false (eq_false hN)]

/-- **Initial Fitting Ideal of a Cyclic Quotient**:
for every finitely generated ideal $I \le R$, $\mathrm{Fitt}_{0}^{R}(R / I) = I$. -/
theorem fittBase_fitt0_quot_fg {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) :
    fittBaseFitt0 R (R ⧸ I) = I := by
  obtain ⟨s, hs⟩ := hI
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let π : (Fin 1 → R) →ₗ[R] (R ⧸ I) :=
    { toFun := fun v ↦ Ideal.Quotient.mk I (v 0)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ rfl }
  let A : Matrix (Fin 1) (Fin s.card) R := Matrix.of fun _ j ↦ (e j).1
  have hπ : Function.Surjective π := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨fun _ ↦ r, rfl⟩
  have hker : LinearMap.range A.mulVecLin = LinearMap.ker π := by
    ext v
    rw [LinearMap.mem_ker]
    change (∃ u : Fin s.card → R, A.mulVec u = v) ↔ Ideal.Quotient.mk I (v 0) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hs]
    constructor
    · rintro ⟨u, rfl⟩
      have h0 : A.mulVec u 0 = ∑ j : Fin s.card, (e j).1 * u j := rfl
      rw [h0]
      exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span (e j).2)
    · intro hv
      have hv' : v 0 ∈ Submodule.span R (Set.range fun j : Fin s.card ↦ (e j).1) := by
        have hr : Set.range (fun j : Fin s.card ↦ (e j).1) = (s : Set R) := by
          ext y; simp only [Set.mem_range, Finset.mem_coe]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
        rw [hr]; exact hv
      rw [← Fintype.range_linearCombination] at hv'
      obtain ⟨u, hu⟩ := hv'
      refine ⟨u, funext fun i ↦ ?_⟩
      rw [Fin.eq_zero i, ← hu, Fintype.linearCombination_apply]
      simp [Matrix.mulVec, dotProduct, A, mul_comm]
  rw [fittBase_fitt0_eq_minorIdeal π A hπ hker, fittBaseMinorIdeal, ← hs]
  congr 1; ext d; simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨σ, rfl⟩
    rw [Matrix.det_unique]; exact (e (σ 0)).2
  · intro hd
    exact ⟨fun _ ↦ e.symm ⟨d, hd⟩, by rw [Matrix.det_unique]; simp [A]⟩

/-- **Multiplicativity of Initial Fitting Ideals on Direct Products**:
for finitely presented $R$-modules $M$ and $N$,
$\mathrm{Fitt}_{0}^{R}(M \times N) = \mathrm{Fitt}_{0}^{R}(M) \cdot \mathrm{Fitt}_{0}^{R}(N)$. -/
theorem fittBase_fitt0_prod {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    {n₁ m₁ n₂ m₂ : ℕ}
    (π₁ : (Fin n₁ → R) →ₗ[R] M) (A₁ : Matrix (Fin n₁) (Fin m₁) R)
    (hπ₁ : Function.Surjective π₁) (hker₁ : LinearMap.range A₁.mulVecLin = LinearMap.ker π₁)
    (π₂ : (Fin n₂ → R) →ₗ[R] N) (A₂ : Matrix (Fin n₂) (Fin m₂) R)
    (hπ₂ : Function.Surjective π₂) (hker₂ : LinearMap.range A₂.mulVecLin = LinearMap.ker π₂) :
    fittBaseFitt0 R (M × N) = fittBaseFitt0 R M * fittBaseFitt0 R N := by
  let eR : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let eC : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
  let C : Matrix (Fin (n₁ + n₂)) (Fin (m₁ + m₂)) R := (Matrix.fromBlocks A₁ 0 0 A₂).reindex eR eC
  let π : (Fin (n₁ + n₂) → R) →ₗ[R] (M × N) :=
    (π₁.prodMap π₂).comp (fittBase_piFinSumEquiv R n₁ n₂).symm.toLinearMap
  have hπ : Function.Surjective π :=
    (hπ₁.prodMap hπ₂).comp (fittBase_piFinSumEquiv R n₁ n₂).symm.surjective
  have hker : LinearMap.range C.mulVecLin = LinearMap.ker π := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    have hsplit : π v = (π₁ (fun i ↦ v (eR (Sum.inl i))), π₂ (fun j ↦ v (eR (Sum.inr j)))) := rfl
    rw [hsplit, Prod.ext_iff]
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : (fun i ↦ C.mulVec u (eR (Sum.inl i))) =
          A₁.mulVec (fun j ↦ u (eC (Sum.inl j))) := funext fun i ↦ by
        simp [C, Matrix.mulVec, dotProduct, ← eC.sum_comp, Fintype.sum_sum_type]
      have h2 : (fun i ↦ C.mulVec u (eR (Sum.inr i))) =
          A₂.mulVec (fun j ↦ u (eC (Sum.inr j))) := funext fun i ↦ by
        simp [C, Matrix.mulVec, dotProduct, ← eC.sum_comp, Fintype.sum_sum_type]
      exact ⟨(LinearMap.mem_ker).mp (hker₁ ▸ ⟨_, h1.symm⟩),
        (LinearMap.mem_ker).mp (hker₂ ▸ ⟨_, h2.symm⟩)⟩
    · rintro ⟨h1, h2⟩
      dsimp only at h1 h2
      obtain ⟨u₁, hu₁⟩ :=
        hker₁.symm ▸ (show (fun i ↦ v (eR (Sum.inl i))) ∈ LinearMap.ker π₁ from h1)
      obtain ⟨u₂, hu₂⟩ :=
        hker₂.symm ▸ (show (fun j ↦ v (eR (Sum.inr j))) ∈ LinearMap.ker π₂ from h2)
      refine ⟨fun k ↦ Sum.elim u₁ u₂ (eC.symm k), funext fun i ↦ ?_⟩
      obtain ⟨s, rfl⟩ := eR.surjective i
      cases s with
      | inl i₁ =>
        simpa [C, Matrix.mulVec, dotProduct, ← eC.sum_comp, Fintype.sum_sum_type] using
          congr_fun hu₁ i₁
      | inr i₂ =>
        simpa [C, Matrix.mulVec, dotProduct, ← eC.sum_comp, Fintype.sum_sum_type] using
          congr_fun hu₂ i₂
  rw [fittBase_fitt0_eq_minorIdeal π C hπ hker, fittBase_fitt0_eq_minorIdeal π₁ A₁ hπ₁ hker₁,
    fittBase_fitt0_eq_minorIdeal π₂ A₂ hπ₂ hker₂]
  refine le_antisymm ?_ ?_
  · rw [fittBaseMinorIdeal, Ideal.span_le]
    rintro d ⟨σ, rfl⟩
    let σ' : Fin n₁ ⊕ Fin n₂ → Fin m₁ ⊕ Fin m₂ := eC.symm ∘ σ ∘ eR
    let M₀ : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) R :=
      Matrix.of fun i j ↦ Matrix.fromBlocks A₁ 0 0 A₂ i (σ' j)
    have hdetM : (C.submatrix id σ).det = M₀.det := by
      rw [← Matrix.det_reindex_self eR.symm (C.submatrix id σ)]
      congr 1; ext i j; simp [C, M₀, σ']
    rw [hdetM]
    let S₁ : Finset (Fin n₁ ⊕ Fin n₂) := Finset.univ.filter fun j ↦ (σ' j).isLeft
    let S₂ : Finset (Fin n₁ ⊕ Fin n₂) := Finset.univ.filter fun j ↦ ¬ (σ' j).isLeft
    by_cases hcard : S₁.card = n₁
    · have hcard₂ : S₂.card = n₂ := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n₁ ⊕ Fin n₂))) (p := fun j ↦ (σ' j).isLeft)
        simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hsum
        change S₁.card + S₂.card = n₁ + n₂ at hsum
        omega
      let e₁ : Fin n₁ ≃ S₁ := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
      let e₂ : Fin n₂ ≃ S₂ := (Fintype.equivFinOfCardEq (by simp [hcard₂])).symm
      let ρ : Equiv.Perm (Fin n₁ ⊕ Fin n₂) :=
        Equiv.ofBijective (Sum.elim (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1))
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ by
            cases x with
            | inl i =>
              cases y with
              | inl i' => exact congr_arg Sum.inl (e₁.injective (Subtype.ext hxy))
              | inr j' =>
                dsimp only [Sum.elim] at hxy
                have h1 := (Finset.mem_filter.mp (e₁ i).2).2
                have h2 := (Finset.mem_filter.mp (e₂ j').2).2
                exact absurd (hxy ▸ h1) h2
            | inr j =>
              cases y with
              | inl i' =>
                dsimp only [Sum.elim] at hxy
                have h1 := (Finset.mem_filter.mp (e₁ i').2).2
                have h2 := (Finset.mem_filter.mp (e₂ j).2).2
                exact absurd (hxy.symm ▸ h1) h2
              | inr j' => exact congr_arg Sum.inr (e₂.injective (Subtype.ext hxy)), rfl⟩)
      have hleft : ∀ i : Fin n₁, ∃ a : Fin m₁, σ' (ρ (Sum.inl i)) = Sum.inl a := fun i ↦ by
        have hl : (σ' (e₁ i).1).isLeft = true := (Finset.mem_filter.mp (e₁ i).2).2
        cases h : σ' (e₁ i).1 with
        | inl a => exact ⟨a, by change σ' (e₁ i).1 = Sum.inl a; exact h⟩
        | inr b => simp [h] at hl
      have hright : ∀ j : Fin n₂, ∃ b : Fin m₂, σ' (ρ (Sum.inr j)) = Sum.inr b := fun j ↦ by
        have hr : ¬ (σ' (e₂ j).1).isLeft = true := (Finset.mem_filter.mp (e₂ j).2).2
        cases h : σ' (e₂ j).1 with
        | inl a => simp [h] at hr
        | inr b => exact ⟨b, by change σ' (e₂ j).1 = Sum.inr b; exact h⟩
      choose σ₁ hσ₁ using hleft
      choose σ₂ hσ₂ using hright
      have hblk : M₀.submatrix id ρ = Matrix.fromBlocks (A₁.submatrix id σ₁) 0 0
          (A₂.submatrix id σ₂) := by
        ext i j; cases i <;> cases j <;> simp [M₀, hσ₁, hσ₂]
      have hdet_mul : (M₀.submatrix id ρ).det =
          (A₁.submatrix id σ₁).det * (A₂.submatrix id σ₂).det := by
        rw [hblk, Matrix.det_fromBlocks_zero₂₁]
      rw [Matrix.det_permute' ρ M₀] at hdet_mul
      have hM0 : M₀.det = (Equiv.Perm.sign ρ : R) *
          ((A₁.submatrix id σ₁).det * (A₂.submatrix id σ₂).det) := by
        rw [← hdet_mul, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
          Units.val_one, Int.cast_one, one_mul]
      rw [hM0]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul
        (Ideal.subset_span ⟨σ₁, rfl⟩) (Ideal.subset_span ⟨σ₂, rfl⟩))
    · have hM0 : M₀.det = 0 := by
        rw [Matrix.det_apply]
        refine Finset.sum_eq_zero fun τ _ ↦ ?_
        suffices ∃ j : Fin n₁ ⊕ Fin n₂, M₀ (τ j) j = 0 by
          obtain ⟨j, hj⟩ := this
          have hprod0 : (∏ i : Fin n₁ ⊕ Fin n₂, M₀ (τ i) i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) hj
          rw [hprod0, smul_zero]
        by_contra hall
        push Not at hall
        have hsame : ∀ j, (τ j).isLeft = (σ' j).isLeft := fun j ↦ by
          have hj := hall j
          cases h1 : τ j <;> cases h2 : σ' j <;> simp [M₀, h1, h2] at hj ⊢
        have hbij : S₁.card = n₁ := by
          have hinj1 : (S₁.image τ).card = S₁.card :=
            Finset.card_image_of_injective _ τ.injective
          have hsub1 : S₁.image τ ⊆ Finset.univ.image Sum.inl := fun x hx ↦ by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            have hl : (τ j).isLeft = true := by rw [hsame j]; exact (Finset.mem_filter.mp hj).2
            cases h : τ j with
            | inl a => exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
            | inr b => simp [h] at hl
          have hle1 : S₁.card ≤ n₁ := by
            rw [← hinj1]
            exact (Finset.card_le_card hsub1).trans
              (by rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp)
          have hinj2 : (S₂.image τ).card = S₂.card :=
            Finset.card_image_of_injective _ τ.injective
          have hsub2 : S₂.image τ ⊆ Finset.univ.image Sum.inr := fun x hx ↦ by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            have hr : ¬ (τ j).isLeft = true := by rw [hsame j]; exact (Finset.mem_filter.mp hj).2
            cases h : τ j with
            | inl a => simp [h] at hr
            | inr b => exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
          have hle2 : S₂.card ≤ n₂ := by
            rw [← hinj2]
            exact (Finset.card_le_card hsub2).trans
              (by rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp)
          have hsum := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n₁ ⊕ Fin n₂))) (p := fun j ↦ (σ' j).isLeft)
          simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hsum
          change S₁.card + S₂.card = n₁ + n₂ at hsum
          omega
        exact hcard hbij
      rw [hM0]; exact Ideal.zero_mem _
  · rw [fittBaseMinorIdeal, fittBaseMinorIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro d ⟨_, ⟨σ₁, rfl⟩, _, ⟨σ₂, rfl⟩, rfl⟩
    let σ : Fin (n₁ + n₂) → Fin (m₁ + m₂) := eC ∘ Sum.map σ₁ σ₂ ∘ eR.symm
    have hdet : (C.submatrix id σ).det = (A₁.submatrix id σ₁).det * (A₂.submatrix id σ₂).det := by
      rw [← Matrix.det_reindex_self eR.symm (C.submatrix id σ)]
      have hblk : (C.submatrix id σ).reindex eR.symm eR.symm =
          Matrix.fromBlocks (A₁.submatrix id σ₁) 0 0 (A₂.submatrix id σ₂) := by
        ext i j; cases i <;> cases j <;> simp [C, σ]
      rw [hblk, Matrix.det_fromBlocks_zero₂₁]
    exact Ideal.subset_span ⟨σ, hdet⟩

/-- **Localization Compatibility of Initial Fitting Ideals**:
for any finitely presented $R$-module $M$ and multiplicative submonoid $S \subseteq R$,
$\mathrm{Fitt}_{0}^{R}(M) \cdot S^{-1}R = \mathrm{Fitt}_{0}^{S^{-1}R}(S^{-1}M)$. -/
theorem fittBase_fitt0_map_localization {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submonoid R) {n m : ℕ} (π : (Fin n → R) →ₗ[R] M) (A : Matrix (Fin n) (Fin m) R)
    (hπ : Function.Surjective π) (hker : LinearMap.range A.mulVecLin = LinearMap.ker π) :
    (fittBaseFitt0 R M).map (algebraMap R (Localization S)) =
      fittBaseFitt0 (Localization S) (LocalizedModule S M) := by
  let L := Localization S
  let e0 := IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S R)
    (Algebra.linearMap R L)
  let eR : LocalizedModule S R ≃ₗ[L] L :=
    LinearEquiv.ofBijective (e0.toLinearMap.extendScalarsOfIsLocalization S L) e0.bijective
  let eFun : ∀ k : ℕ, LocalizedModule S (Fin k → R) ≃ₗ[L] (Fin k → L) := fun k ↦
    (fittBaseLocalizedPiEquiv S (fun _ : Fin k ↦ R)).trans
      (LinearEquiv.piCongrRight fun _ ↦ eR)
  have heFun_mk : ∀ (k : ℕ) (v : Fin k → R) (i : Fin k),
      eFun k (LocalizedModule.mk v 1) i = algebraMap R L (v i) := fun k v i ↦ by
    change eR (fittBaseLocalizedPiEquiv S (fun _ : Fin k ↦ R) (LocalizedModule.mk v 1) i) = _
    rw [fittBase_localizedPiEquiv_mk]
    change e0 (LocalizedModule.mkLinearMap S R (v i)) = Algebra.linearMap R L (v i)
    exact IsLocalizedModule.linearEquiv_apply S _ _ (v i)
  let πS : (Fin n → L) →ₗ[L] LocalizedModule S M :=
    (LocalizedModule.map S π).comp (eFun n).symm.toLinearMap
  let AS : Matrix (Fin n) (Fin m) L := A.map (algebraMap R L)
  have hπS : Function.Surjective πS :=
    (LocalizedModule.map_surjective S π hπ).comp (eFun n).symm.surjective
  have hAS_eq : AS.mulVecLin =
      (eFun n).toLinearMap.comp ((LocalizedModule.map S A.mulVecLin).comp
        (eFun m).symm.toLinearMap) := by
    refine LinearMap.ext fun u ↦ ?_
    obtain ⟨z, rfl⟩ := (eFun m).surjective u
    refine LocalizedModule.induction_on (fun v s ↦ ?_) z
    have hmk : LocalizedModule.mk v s =
        (Localization.mk (1 : R) s : L) • LocalizedModule.mk v 1 := by
      rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
    rw [hmk, map_smul, map_smul, map_smul]; congr 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LocalizedModule.map_mk]
    ext i
    rw [heFun_mk n (A.mulVecLin v) i]
    simp only [AS, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      heFun_mk m v, map_sum, map_mul]
  have hkerS : LinearMap.range AS.mulVecLin = LinearMap.ker πS := by
    have hex : Function.Exact (LocalizedModule.map S A.mulVecLin) (LocalizedModule.map S π) :=
      LocalizedModule.map_exact S A.mulVecLin π (LinearMap.exact_iff.mpr hker.symm)
    have hEq_ex := LinearMap.exact_iff.mp hex
    ext w
    rw [hAS_eq, LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩
      simp only [πS, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
      exact (LinearMap.mem_ker).mp (hEq_ex.symm ▸ ⟨(eFun m).symm u, rfl⟩)
    · intro hw
      have hmem : (eFun n).symm w ∈ LinearMap.range (LocalizedModule.map S A.mulVecLin) :=
        hEq_ex ▸ hw
      obtain ⟨z, hz⟩ := hmem
      refine ⟨eFun m z, ?_⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, hz, LinearEquiv.apply_symm_apply]
  rw [fittBase_fitt0_eq_minorIdeal π A hπ hker, fittBase_fitt0_eq_minorIdeal πS AS hπS hkerS,
    fittBaseMinorIdeal, fittBaseMinorIdeal, Ideal.map_span]
  congr 1; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    refine ⟨σ, ?_⟩
    change ((algebraMap R L).mapMatrix (A.submatrix id σ)).det = _
    exact (RingHom.map_det (algebraMap R L) (A.submatrix id σ)).symm
  · rintro ⟨σ, rfl⟩
    refine ⟨(A.submatrix id σ).det, ⟨σ, rfl⟩, ?_⟩
    change algebraMap R L (A.submatrix id σ).det =
      ((algebraMap R L).mapMatrix (A.submatrix id σ)).det
    exact RingHom.map_det (algebraMap R L) (A.submatrix id σ)

/-- **Exact Initial Fitting Ideal over a Discrete Valuation Ring**:
for every finitely generated torsion module $N$ over a discrete valuation ring $D$,
$\mathrm{Fitt}_{0}^{D}(N) = \mathfrak{m}_{D}^{\mathrm{length}_{D}(N)}$. -/
theorem fittBase_fitt0_dvr {D N : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [AddCommGroup N] [Module D N] [Module.Finite D N] (hN : Module.IsTorsion D N) :
    fittBaseFitt0 D N = maximalIdeal D ^ (Module.length D N).toNat := by
  have hpi : ∀ (k : ℕ) (F : Fin k → Type _) [∀ i, AddCommGroup (F i)] [∀ i, Module D (F i)]
      [∀ i, Module.Finite D (F i)],
      fittBaseFitt0 D (∀ i, F i) = ∏ i, fittBaseFitt0 D (F i) := by
    intro k
    induction k with
    | zero =>
      intro F _ _ _
      rw [Fin.prod_univ_zero, fittBase_fitt0_of_subsingleton, Ideal.one_eq_top]
    | succ k ih =>
      intro F _ _ _
      let eqv : (∀ i : Fin (k + 1), F i) ≃ₗ[D] F 0 × (∀ i : Fin k, F i.succ) :=
        { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      obtain ⟨n₁, m₁, π₁, A₁, hπ₁, hk₁⟩ :=
        fittBase_exists_finPres_of_noetherian (R := D) (M := F 0)
      obtain ⟨n₂, m₂, π₂, A₂, hπ₂, hk₂⟩ :=
        fittBase_exists_finPres_of_noetherian (R := D) (M := ∀ i : Fin k, F i.succ)
      rw [fittBase_fitt0_of_linearEquiv eqv, fittBase_fitt0_prod π₁ A₁ hπ₁ hk₁ π₂ A₂ hπ₂ hk₂,
        ih (fun i ↦ F i.succ), Fin.prod_univ_succ]
  obtain ⟨ι, _, q, hq, e, ⟨eqv⟩⟩ := Module.equiv_directSum_of_isTorsion hN
  let idx : Fin (Fintype.card ι) → ι := (Fintype.equivFin ι).symm
  let eqv1 : N ≃ₗ[D] (∀ i : Fin (Fintype.card ι), D ⧸ Ideal.span {q (idx i) ^ e (idx i)}) :=
    (eqv.trans (DirectSum.linearEquivFunOnFintype D _ _)).trans
      (LinearEquiv.piCongrLeft D _ (Fintype.equivFin ι).symm).symm
  rw [fittBase_fitt0_of_linearEquiv eqv1, eqv1.length_eq, hpi, Module.length_pi_of_fintype]
  have hcyc : ∀ i : Fin (Fintype.card ι),
      fittBaseFitt0 D (D ⧸ Ideal.span {q (idx i) ^ e (idx i)}) = maximalIdeal D ^ e (idx i) :=
    fun i ↦ by
      rw [fittBase_fitt0_quot_fg _ (IsNoetherian.noetherian _),
        ← Ideal.span_singleton_pow, ← (irreducible_iff_uniformizer (q (idx i))).mp (hq (idx i))]
  have hlen : ∀ i : Fin (Fintype.card ι),
      Module.length D (D ⧸ Ideal.span {q (idx i) ^ e (idx i)}) = (e (idx i) : ℕ∞) := fun i ↦ by
    rw [weierPrep_length_quotient_span_singleton, AddValuation.map_pow,
      addVal_uniformizer (hq (idx i)), nsmul_eq_mul, mul_one]
  simp_rw [hcyc, hlen, Finset.prod_pow_eq_pow_sum]
  rw [← Nat.cast_sum, ENat.toNat_natCast]

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
