/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SphericalEigenvector

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Local Nonarchimedean Iwasawa Factorization and Smith Normal Form

Under standard Lean axioms, this module develops the foundational local nonarchimedean matrix
factorizations on $\mathrm{GL}_n(F_v)$ at a finite place $v$ of a number field $F$:

1. **Coweight diagonals and upper-triangular unipotents**:
   `AutomorphicForm.RankinSelberg.coweightDiag`,
   `AutomorphicForm.RankinSelberg.coe_coweightDiag`,
   `AutomorphicForm.RankinSelberg.IsUpperUnipotent`,
   `AutomorphicForm.RankinSelberg.isUpperUnipotent_iff`,
   `AutomorphicForm.RankinSelberg.isUpperUnipotent_one`,
   `AutomorphicForm.RankinSelberg.isUpperUnipotent_mul`, and
   `AutomorphicForm.RankinSelberg.isUpperUnipotent_inv`.
2. **Hyperspecial valuation criterion and local Iwasawa decomposition**:
   `AutomorphicForm.RankinSelberg.mem_localHyperspecialSubgroup_iff` and
   `AutomorphicForm.RankinSelberg.local_iwasawa_decomp`.
3. **Nonarchimedean Smith normal form**:
   `AutomorphicForm.RankinSelberg.exists_smith_normal_form_of_integral`.

## Main declarations

- `AutomorphicForm.RankinSelberg.coweightDiag`,
  `AutomorphicForm.RankinSelberg.coe_coweightDiag`,
  `AutomorphicForm.RankinSelberg.IsUpperUnipotent`,
  `AutomorphicForm.RankinSelberg.isUpperUnipotent_iff`,
  `AutomorphicForm.RankinSelberg.isUpperUnipotent_one`,
  `AutomorphicForm.RankinSelberg.isUpperUnipotent_mul`,
  `AutomorphicForm.RankinSelberg.isUpperUnipotent_inv`.
- `AutomorphicForm.RankinSelberg.mem_localHyperspecialSubgroup_iff`,
  `AutomorphicForm.RankinSelberg.local_iwasawa_decomp`,
  `AutomorphicForm.RankinSelberg.exists_smith_normal_form_of_integral`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm

namespace PaperLib

open IsDedekindDomain Matrix _root_.NumberField ValuativeRel
open TauCeti
open scoped BigOperators MatrixGroups _root_.NumberField WithZero

namespace AutomorphicForm.RankinSelberg

attribute [local instance] Classical.propDecidable

section LocalIwasawaAndSmith

variable {F : Type*} [Field F] [NumberField F]

/-- Diagonal matrix $\varpi_v^\lambda = \mathrm{diag}(\varpi_v^{\lambda_0}, \dots,
\varpi_v^{\lambda_{n - 1}}) \in \mathrm{GL}_n(F_v)$ associated to a uniformizer $\varpi_v$ and a
coweight $\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
def coweightDiag {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (lam : Fin n → ℤ) : GL (Fin n) (v.adicCompletion F) :=
  diagonalGL (fun i ↦ ϖ ^ lam i)

@[simp, grind =]
theorem coe_coweightDiag {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (lam : Fin n → ℤ) :
    (coweightDiag ϖ lam : Matrix (Fin n) (Fin n) (v.adicCompletion F)) =
      Matrix.diagonal (fun i ↦ ((ϖ ^ lam i : (v.adicCompletion F)ˣ) : v.adicCompletion F)) := by
  unfold coweightDiag
  exact coe_diagonalGL (fun i ↦ ϖ ^ lam i)

private lemma coweightDiag_neg {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (lam : Fin n → ℤ) :
    (coweightDiag ϖ lam)⁻¹ = coweightDiag ϖ (-lam) := by
  have hprod : coweightDiag ϖ (-lam) * coweightDiag ϖ lam = 1 := by
    apply Units.ext
    refine Matrix.ext fun a b ↦ ?_
    rw [Units.val_mul, coe_coweightDiag, coe_coweightDiag, Matrix.diagonal_mul_diagonal]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq, Pi.neg_apply]
      have hu : (ϖ ^ (-lam a)) * (ϖ ^ lam a) = 1 := by
        rw [← _root_.zpow_add, neg_add_cancel, zpow_zero]
      exact congrArg Units.val hu
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
  exact inv_eq_of_mul_eq_one_left hprod

/-- Predicate asserting that $u \in \mathrm{GL}_n(R)$ is upper-triangular unipotent ($u_{i, i} = 1$
and $u_{i, j} = 0$ for $j < i$). -/
def IsUpperUnipotent {n : ℕ} {R : Type*} [CommRing R] (u : GL (Fin n) R) : Prop :=
  (∀ i : Fin n, u.val i i = 1) ∧ ∀ i j : Fin n, j < i → u.val i j = 0

theorem isUpperUnipotent_iff {n : ℕ} {R : Type*} [CommRing R] (u : GL (Fin n) R) :
    IsUpperUnipotent u ↔
      (∀ i : Fin n, u.val i i = 1) ∧ ∀ i j : Fin n, j < i → u.val i j = 0 := by
  rfl

/-- The identity matrix is upper-triangular unipotent. -/
theorem isUpperUnipotent_one {n : ℕ} {R : Type*} [CommRing R] :
    IsUpperUnipotent (1 : GL (Fin n) R) := by
  refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
  · change (1 : Matrix (Fin n) (Fin n) R) i i = 1
    exact Matrix.one_apply_eq i
  · change (1 : Matrix (Fin n) (Fin n) R) i j = 0
    exact Matrix.one_apply_ne hji.ne'

/-- Upper-triangular unipotent matrices are closed under multiplication. -/
theorem isUpperUnipotent_mul {n : ℕ} {R : Type*} [CommRing R]
    {u₁ u₂ : GL (Fin n) R} (hu₁ : IsUpperUnipotent u₁) (hu₂ : IsUpperUnipotent u₂) :
    IsUpperUnipotent (u₁ * u₂) := by
  refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
  · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hu₁.1 i, hu₂.1 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hu₁.2 i k hlt, zero_mul]
      · rw [hu₂.2 k i hgt, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k < i
    · rw [hu₁.2 i k hki, zero_mul]
    · have hik : i ≤ k := not_lt.mp hki
      rw [hu₂.2 k j (hji.trans_le hik), mul_zero]

/-- Over a field, upper-triangular unipotent matrices are closed under inversion. -/
theorem isUpperUnipotent_inv {n : ℕ} {K : Type*} [Field K]
    {u : GL (Fin n) K} (hu : IsUpperUnipotent u) :
    IsUpperUnipotent u⁻¹ := by
  have hlow : ∀ d : ℕ, ∀ i j : Fin n, j < i → j.1 < d → (u⁻¹).val i j = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ j _ hd
      omega
    | succ d ih =>
      intro i j hji hd
      have hmul := congrFun (congrFun (Units.inv_mul u) i) j
      rw [Matrix.mul_apply, Matrix.one_apply_ne hji.ne'] at hmul
      rw [Finset.sum_eq_single j] at hmul
      · rw [hu.1 j, mul_one] at hmul
        exact hmul
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · rw [ih i k (hlt.trans hji) (by
            have : k.1 < j.1 := hlt
            omega), zero_mul]
        · rw [hu.2 k j hgt, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
  have hsub : ∀ i j : Fin n, j < i → (u⁻¹).val i j = 0 :=
    fun i j hji ↦ hlow (j.1 + 1) i j hji (Nat.lt_succ_self _)
  refine ⟨fun i ↦ ?_, hsub⟩
  have hmul := congrFun (congrFun (Units.mul_inv u) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i] at hmul
  · rw [hu.1 i, one_mul] at hmul
    exact hmul
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hu.2 i k hlt, zero_mul]
    · rw [hsub k i hgt, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma isUnit_integer_iff_valued_eq_one (v : HeightOneSpectrum (𝓞 F))
    (x : 𝒪[v.adicCompletion F]) :
    IsUnit x ↔ Valued.v (x : v.adicCompletion F) = 1 := by
  have hsub : (𝒪[v.adicCompletion F] : Set (v.adicCompletion F)) =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
    rw [v.integer_eq_adicCompletionIntegers (K := F)]
    rfl
  have hx_le : Valued.v (x : v.adicCompletion F) ≤ 1 := by
    have hm : (x : v.adicCompletion F) ∈ (v.adicCompletionIntegers F : Set _) := hsub ▸ x.2
    exact hm
  constructor
  · rintro ⟨u, rfl⟩
    have huinv_le : Valued.v ((u⁻¹.1 : 𝒪[v.adicCompletion F]) : v.adicCompletion F) ≤ 1 := by
      have hm : ((u⁻¹.1 : 𝒪[v.adicCompletion F]) : v.adicCompletion F) ∈
          (v.adicCompletionIntegers F : Set _) := hsub ▸ u⁻¹.1.2
      exact hm
    have hprod : Valued.v (u.1 : v.adicCompletion F) *
        Valued.v ((u⁻¹.1 : 𝒪[v.adicCompletion F]) : v.adicCompletion F) = 1 := by
      rw [← map_mul]
      have hmul1 : (u.1 : v.adicCompletion F) * (u⁻¹.1 : v.adicCompletion F) = 1 :=
        congrArg Subtype.val (Units.mul_inv u)
      rw [hmul1, map_one]
    refine le_antisymm hx_le ?_
    by_contra hlt
    push Not at hlt
    have hpos : 0 < Valued.v ((u⁻¹.1 : 𝒪[v.adicCompletion F]) : v.adicCompletion F) := by
      refine zero_lt_iff.mpr fun hz ↦ ?_
      rw [hz, mul_zero] at hprod
      exact zero_ne_one hprod
    have hlt_prod := (mul_lt_mul_of_pos_right hlt hpos).trans_le (by simpa using huinv_le)
    rw [hprod] at hlt_prod
    exact lt_irrefl 1 hlt_prod
  · intro hv1
    have hx0 : (x : v.adicCompletion F) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv1
      exact zero_ne_one hv1
    have hvinv : Valued.v ((x : v.adicCompletion F)⁻¹) = 1 := by
      rw [map_inv₀, hv1, inv_one]
    have hinv_mem : (x : v.adicCompletion F)⁻¹ ∈ 𝒪[v.adicCompletion F] := by
      change (x : v.adicCompletion F)⁻¹ ∈ (𝒪[v.adicCompletion F] : Set _)
      rw [hsub]
      exact le_of_eq hvinv
    exact ⟨⟨x, ⟨(x : v.adicCompletion F)⁻¹, hinv_mem⟩,
      Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩

/-- Valuation characterization of the hyperspecial maximal compact subgroup
$K_v = \mathrm{GL}_n(\mathcal{O}_{F_v}) \le \mathrm{GL}_n(F_v)$. -/
theorem mem_localHyperspecialSubgroup_iff {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (g : GL (Fin n) (v.adicCompletion F)) :
    g ∈ localHyperspecialSubgroup F n v ↔
      (∀ i j : Fin n, Valued.v (g.val i j) ≤ 1) ∧
      Valued.v (Matrix.det g.val) = 1 := by
  rw [localHyperspecialSubgroup_def]
  constructor
  · rintro ⟨k_int, rfl⟩
    have hg : ∀ i j, Valued.v ((Matrix.GeneralLinearGroup.map
        (v.adicCompletionIntegers F).subtype k_int).val i j) ≤ 1 :=
      fun i j ↦ (k_int.val i j).2
    have hgi : ∀ i j, Valued.v (((Matrix.GeneralLinearGroup.map
        (v.adicCompletionIntegers F).subtype k_int)⁻¹).val i j) ≤ 1 :=
      fun i j ↦ ((k_int⁻¹).val i j).2
    have hdet_le : ∀ (M : Matrix (Fin n) (Fin n) (v.adicCompletion F)),
        (∀ i j, Valued.v (M i j) ≤ 1) → Valued.v (Matrix.det M) ≤ 1 := by
      intro M hM
      rw [Matrix.det_apply]
      have hs : ∀ s : Finset (Equiv.Perm (Fin n)),
          Valued.v (∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i) ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert σ s₀ hσ ih =>
          rw [Finset.sum_insert hσ]
          refine (Valuation.map_add _ _ _).trans (max_le ?_ ih)
          have hsign : Valued.v (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i) =
              Valued.v (∏ i : Fin n, M (σ i) i) := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs1 | hs1
            · rw [hs1, one_smul]
            · rw [hs1, Units.neg_smul, one_smul, Valuation.map_neg]
          rw [hsign, map_prod]
          exact Finset.prod_le_one (fun i _ ↦ hM (σ i) i)
      exact hs Finset.univ
    refine ⟨hg, le_antisymm (hdet_le _ hg) ?_⟩
    have hmul : Valued.v (Matrix.det (Matrix.GeneralLinearGroup.map
        (v.adicCompletionIntegers F).subtype k_int).val) *
        Valued.v (Matrix.det ((Matrix.GeneralLinearGroup.map
          (v.adicCompletionIntegers F).subtype k_int)⁻¹).val) = 1 := by
      rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
    have hle_inv := hdet_le _ hgi
    by_contra hlt
    push Not at hlt
    have hpos : 0 < Valued.v (Matrix.det ((Matrix.GeneralLinearGroup.map
        (v.adicCompletionIntegers F).subtype k_int)⁻¹).val) := by
      refine zero_lt_iff.mpr fun hz ↦ ?_
      rw [hz, mul_zero] at hmul
      exact zero_ne_one hmul
    have hlt_prod := (mul_lt_mul_of_pos_right hlt hpos).trans_le (by simpa using hle_inv)
    rw [hmul] at hlt_prod
    exact lt_irrefl 1 hlt_prod
  · rintro ⟨hg, hdet1⟩
    let M_int : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
      fun i j ↦ ⟨g.val i j, hg i j⟩
    have hdet_coe : ((Matrix.det M_int : v.adicCompletionIntegers F) : v.adicCompletion F) =
        Matrix.det g.val :=
      RingHom.map_det (v.adicCompletionIntegers F).subtype M_int
    have hdet_unit : IsUnit (Matrix.det M_int) := by
      rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one, hdet_coe]
      exact hdet1
    let k_int : GL (Fin n) (v.adicCompletionIntegers F) :=
      { val := M_int
        inv := M_int⁻¹
        val_inv := Matrix.mul_nonsing_inv M_int hdet_unit
        inv_val := Matrix.nonsing_inv_mul M_int hdet_unit }
    refine ⟨k_int, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    rfl

private def permGL (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) R where
  val := σ.permMatrix R
  inv := (σ⁻¹).permMatrix R
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private lemma permGL_mem_hyperspecial {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    (σ : Equiv.Perm (Fin n)) :
    permGL (v.adicCompletion F) σ ∈ localHyperspecialSubgroup F n v := by
  rw [mem_localHyperspecialSubgroup_iff]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · change Valued.v (σ.toPEquiv.toMatrix i j : v.adicCompletion F) ≤ 1
    rw [PEquiv.toMatrix_apply]
    by_cases h : j ∈ σ.toPEquiv i
    · simp only [h, ↓reduceIte, map_one, le_refl]
    · simp only [h, ↓reduceIte, map_zero]
      exact zero_le
  · change Valued.v (Matrix.det (σ.permMatrix (v.adicCompletion F))) = 1
    rw [Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs1 | hs1
    · rw [hs1, Units.val_one, Int.cast_one, map_one]
    · rw [hs1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Valuation.map_neg,
        map_one]

private lemma mul_permGL_apply {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (M * (permGL R σ).val) i j = M i (σ.symm j) := by
  change (M i ᵥ* σ.permMatrix R) j = M i (σ.symm j)
  rw [Matrix.vecMul_permMatrix]
  rfl

private lemma permGL_mul_apply {n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((permGL R σ).val * M) i j = M (σ i) j := by
  change (σ.permMatrix R *ᵥ fun k ↦ M k j) i = M (σ i) j
  rw [Matrix.permMatrix_mulVec]
  rfl

private def singleTransvection {n : ℕ} {R : Type*} [CommRing R]
    {p q : Fin n} (hpq : p ≠ q) (c : R) : GL (Fin n) R where
  val := 1 + Matrix.single p q c
  inv := 1 + Matrix.single p q (-c)
  val_inv := by
    have hmul : Matrix.single p q c * Matrix.single p q (-c) = 0 :=
      Matrix.single_mul_single_of_ne _ _ _ _ hpq.symm _
    calc (1 + Matrix.single p q c) * (1 + Matrix.single p q (-c))
        = 1 + (Matrix.single p q c + Matrix.single p q (-c)) +
            Matrix.single p q c * Matrix.single p q (-c) := by noncomm_ring
      _ = 1 := by
          rw [hmul, add_zero, ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]
  inv_val := by
    have hmul : Matrix.single p q (-c) * Matrix.single p q c = 0 :=
      Matrix.single_mul_single_of_ne _ _ _ _ hpq.symm _
    calc (1 + Matrix.single p q (-c)) * (1 + Matrix.single p q c)
        = 1 + (Matrix.single p q (-c) + Matrix.single p q c) +
            Matrix.single p q (-c) * Matrix.single p q c := by noncomm_ring
      _ = 1 := by
          rw [hmul, add_zero, ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]

private lemma singleTransvection_mem_hyperspecial {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {p q : Fin n} (hpq : p ≠ q) {c : v.adicCompletion F} (hc : Valued.v c ≤ 1) :
    singleTransvection hpq c ∈ localHyperspecialSubgroup F n v := by
  rw [localHyperspecialSubgroup_def]
  let c_int : v.adicCompletionIntegers F := ⟨c, hc⟩
  refine ⟨singleTransvection hpq c_int, Units.ext (Matrix.ext fun a b ↦ ?_)⟩
  change (((1 + Matrix.single p q c_int) a b : v.adicCompletionIntegers F) :
    v.adicCompletion F) = (1 + Matrix.single p q c) a b
  rw [Matrix.add_apply, Matrix.add_apply, Subring.coe_add]
  congr 1
  · by_cases hab : a = b
    · subst hab
      simp
    · simp [Matrix.one_apply_ne hab]
  · rw [Matrix.single, Matrix.single, Matrix.of_apply, Matrix.of_apply]
    by_cases h : p = a ∧ q = b
    · rcases h with ⟨rfl, rfl⟩
      simp [c_int]
    · simp only [h, ↓reduceIte, ZeroMemClass.coe_zero]

private lemma mul_singleTransvection_apply {n : ℕ} {R : Type*} [CommRing R]
    {p q : Fin n} (hpq : p ≠ q) (c : R) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (M * (singleTransvection hpq c).val) i j =
      if j = q then M i q + M i p * c else M i j := by
  change (M * (1 + Matrix.single p q c)) i j = _
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  by_cases hjq : j = q
  · subst hjq
    simp only [↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single p]
    · simp [Matrix.single]
    · intro k _ hkp
      simp [Matrix.single, hkp.symm]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  · simp only [hjq, ↓reduceIte]
    have hsum0 : (∑ k : Fin n, M i k * Matrix.single p q c k j) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [Matrix.single, Ne.symm hjq]
    rw [hsum0, add_zero]

private lemma singleTransvection_mul_apply {n : ℕ} {R : Type*} [CommRing R]
    {p q : Fin n} (hpq : p ≠ q) (c : R) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((singleTransvection hpq c).val * M) i j =
      if i = p then M p j + c * M q j else M i j := by
  change ((1 + Matrix.single p q c) * M) i j = _
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  by_cases hip : i = p
  · subst hip
    simp only [↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single q]
    · simp [Matrix.single]
    · intro k _ hkq
      simp [Matrix.single, hkq.symm]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  · simp only [hip, ↓reduceIte]
    have hsum0 : (∑ k : Fin n, Matrix.single p q c i k * M k j) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [Matrix.single, Ne.symm hip]
    rw [hsum0, add_zero]

/-! ### 1. Local Nonarchimedean Iwasawa Decomposition -/

private lemma exists_upperTriangular_mul_hyperspecial {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    (g : GL (Fin n) (v.adicCompletion F)) :
    ∃ k ∈ localHyperspecialSubgroup F n v,
      ∀ i j : Fin n, j < i → (g * k).val i j = 0 := by
  have hstep : ∀ m : ℕ, m ≤ n →
      ∃ k ∈ localHyperspecialSubgroup F n v,
        ∀ i j : Fin n, n - m ≤ i.1 → j < i → (g * k).val i j = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, Subgroup.one_mem _, fun i _ hi _ ↦ ?_⟩
      omega
    | succ m ih =>
      intro hmn
      obtain ⟨k₀, hk₀, hg₀⟩ := ih (by omega)
      set g₀ := g * k₀
      let r : Fin n := ⟨n - (m + 1), by omega⟩
      let cols : Finset (Fin n) := Finset.filter (fun j : Fin n ↦ j ≤ r) Finset.univ
      have hcols_card : cols.card = r.1 + 1 := by
        let emb_cols : Fin (r.1 + 1) ↪ Fin n :=
          ⟨fun t ↦ ⟨t.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
        have heq : cols = Finset.map emb_cols Finset.univ := by
          ext j
          simp only [cols, emb_cols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.le_def]
          refine ⟨fun hj ↦ ⟨⟨j.1, by omega⟩, rfl⟩, fun ⟨t, ht⟩ ↦ ?_⟩
          rw [← ht]
          have ht2 : t.1 < n - (m + 1) + 1 := t.2
          change t.1 ≤ n - (m + 1)
          omega
        rw [heq, Finset.card_map, Finset.card_fin]
      let lt_r : Finset (Fin n) := Finset.filter (fun i : Fin n ↦ i < r) Finset.univ
      have hlt_card : lt_r.card = r.1 := by
        let emb_lt : Fin r.1 ↪ Fin n :=
          ⟨fun t ↦ ⟨t.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
        have heq : lt_r = Finset.map emb_lt Finset.univ := by
          ext i
          simp only [lt_r, emb_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.lt_def]
          refine ⟨fun hi ↦ ⟨⟨i.1, by omega⟩, rfl⟩, fun ⟨t, ht⟩ ↦ ?_⟩
          rw [← ht]
          exact t.2
        rw [heq, Finset.card_map, Finset.card_fin]
      have hex_nz : ∃ j ∈ cols, g₀.val r j ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have hdet0 : Matrix.det g₀.val = 0 := by
          rw [Matrix.det_apply]
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          let img : Finset (Fin n) := cols.map ⟨σ, σ.injective⟩
          have hnot_sub : ¬ img ⊆ lt_r := by
            intro hsub
            have hle := Finset.card_le_card hsub
            rw [Finset.card_map, hcols_card, hlt_card] at hle
            omega
          obtain ⟨i₀, hi_img, hi_not_lt⟩ := Finset.not_subset.mp hnot_sub
          obtain ⟨j₀, hj₀_cols, rfl⟩ := Finset.mem_map.mp hi_img
          have hj₀_le : j₀ ≤ r := (Finset.mem_filter.mp hj₀_cols).2
          have hr_le : r ≤ σ j₀ := by
            by_contra hlt
            push Not at hlt
            exact hi_not_lt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          have hzero_term : g₀.val (σ j₀) j₀ = 0 := by
            rcases eq_or_lt_of_le hr_le with heq | hgt
            · rw [← heq]
              exact hall0 j₀ hj₀_cols
            · exact hg₀ (σ j₀) j₀ (by
                have hgt_val : n - (m + 1) < (σ j₀).1 := hgt
                omega) (hj₀_le.trans_lt hgt)
          have hprod0 : (∏ i : Fin n, g₀.val (σ i) i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) hzero_term
          rw [hprod0, smul_zero]
        exact (Matrix.isUnits_det_units g₀).ne_zero hdet0
      obtain ⟨j_w, hjw_cols, hjw_nz⟩ := hex_nz
      let nz_cols : Finset (Fin n) := cols.filter (fun j ↦ g₀.val r j ≠ 0)
      have hnz_ne : nz_cols.Nonempty := ⟨j_w, Finset.mem_filter.mpr ⟨hjw_cols, hjw_nz⟩⟩
      obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
        Finset.exists_max_image nz_cols (fun j ↦ Valued.v (g₀.val r j)) hnz_ne
      have hj₀_cols : j₀ ∈ cols := (Finset.mem_filter.mp hj₀_mem).1
      have hj₀_nz : g₀.val r j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
      have hj₀_le : j₀ ≤ r := (Finset.mem_filter.mp hj₀_cols).2
      have hj₀_max_all : ∀ j ∈ cols, Valued.v (g₀.val r j) ≤ Valued.v (g₀.val r j₀) := by
        intro j hj
        by_cases hjz : g₀.val r j = 0
        · rw [hjz, map_zero]
          exact zero_le
        · exact hj₀_max j (Finset.mem_filter.mpr ⟨hj, hjz⟩)
      let k_sw := permGL (v.adicCompletion F) (Equiv.swap j₀ r)
      have hksw_mem : k_sw ∈ localHyperspecialSubgroup F n v :=
        permGL_mem_hyperspecial v (Equiv.swap j₀ r)
      set g₁ := g₀ * k_sw
      have hg₁_rr : g₁.val r r = g₀.val r j₀ := by
        change (g₀.val * k_sw.val) r r = g₀.val r j₀
        rw [mul_permGL_apply, Equiv.symm_swap, Equiv.swap_apply_right]
      have hg₁_rr_nz : g₁.val r r ≠ 0 := hg₁_rr.symm ▸ hj₀_nz
      have hg₁_le_cols : ∀ j ∈ cols, Valued.v (g₁.val r j) ≤ Valued.v (g₁.val r r) := by
        intro j hj
        have hsw_mem : (Equiv.swap j₀ r).symm j ∈ cols := by
          rw [Equiv.symm_swap]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases hjj₀ : j = j₀
          · subst hjj₀
            rw [Equiv.swap_apply_left]
          · by_cases hjr : j = r
            · subst hjr
              rw [Equiv.swap_apply_right]
              exact hj₀_le
            · rw [Equiv.swap_apply_of_ne_of_ne hjj₀ hjr]
              exact (Finset.mem_filter.mp hj).2
        change Valued.v ((g₀.val * k_sw.val) r j) ≤ _
        rw [mul_permGL_apply, hg₁_rr]
        exact hj₀_max_all _ hsw_mem
      have hg₁_low : ∀ i j : Fin n, n - m ≤ i.1 → j < i → g₁.val i j = 0 := by
        intro i j hi hji
        change (g₀.val * k_sw.val) i j = 0
        rw [mul_permGL_apply, Equiv.symm_swap]
        refine hg₀ i _ hi ?_
        have hri : r < i := Fin.lt_def.mpr (by
          change n - (m + 1) < i.1
          omega)
        by_cases hjj₀ : j = j₀
        · subst hjj₀
          rw [Equiv.swap_apply_left]
          exact hri
        · by_cases hjr : j = r
          · subst hjr
            rw [Equiv.swap_apply_right]
            exact hj₀_le.trans_lt hri
          · rw [Equiv.swap_apply_of_ne_of_ne hjj₀ hjr]
            exact hji
      have hclear : ∀ t : ℕ, t ≤ r.1 →
          ∃ k_c ∈ localHyperspecialSubgroup F n v,
            (g₁ * k_c).val r r = g₁.val r r ∧
            (∀ j : Fin n, j.1 < r.1 → t ≤ j.1 → (g₁ * k_c).val r j = g₁.val r j) ∧
            (∀ j : Fin n, j.1 < t → (g₁ * k_c).val r j = 0) ∧
            (∀ i j : Fin n, n - m ≤ i.1 → j < i → (g₁ * k_c).val i j = 0) := by
        intro t
        induction t with
        | zero =>
          intro _
          exact ⟨1, Subgroup.one_mem _, by simp, fun _ _ _ ↦ by simp,
            fun _ hj ↦ by omega, fun i j hi hji ↦ by simpa using hg₁_low i j hi hji⟩
        | succ t iht =>
          intro htr
          obtain ⟨k_t, hkt_mem, hrr, hkeep, hzero_lt, hlow_t⟩ := iht (by omega)
          let q : Fin n := ⟨t, by omega⟩
          have hrq : r ≠ q := fun h ↦ by
            have hv := congrArg Fin.val h
            dsimp only [r, q] at hv
            have htr_v : t + 1 ≤ n - (m + 1) := htr
            omega
          have hqt_eq : (g₁ * k_t).val r q = g₁.val r q := hkeep q htr le_rfl
          let c : v.adicCompletion F := -((g₁ * k_t).val r q / (g₁ * k_t).val r r)
          have hc_le : Valued.v c ≤ 1 := by
            dsimp only [c]
            rw [Valuation.map_neg, Valuation.map_div, hqt_eq, hrr]
            have hvpos : 0 < Valued.v (g₁.val r r) :=
              zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg₁_rr_nz)
            exact (div_le_one₀ hvpos).mpr
              (hg₁_le_cols q (Finset.mem_filter.mpr ⟨Finset.mem_univ q,
                Fin.le_def.mpr (Nat.le_of_succ_le htr)⟩))
          let tr := singleTransvection hrq c
          have htr_mem : tr ∈ localHyperspecialSubgroup F n v :=
            singleTransvection_mem_hyperspecial hrq hc_le
          refine ⟨k_t * tr, Subgroup.mul_mem _ hkt_mem htr_mem, ?_, ?_, ?_, ?_⟩
          · rw [← mul_assoc]
            change ((g₁ * k_t).val * tr.val) r r = g₁.val r r
            rw [mul_singleTransvection_apply]
            simp only [hrq, ↓reduceIte]
            exact hrr
          · intro j hjr htj
            rw [← mul_assoc]
            change ((g₁ * k_t).val * tr.val) r j = g₁.val r j
            have hjq : j ≠ q := fun h ↦ by
              have hv := congrArg Fin.val h
              dsimp only [q] at hv
              omega
            rw [mul_singleTransvection_apply]
            simp only [hjq, ↓reduceIte]
            exact hkeep j hjr (by omega)
          · intro j hjt
            rw [← mul_assoc]
            change ((g₁ * k_t).val * tr.val) r j = 0
            rw [mul_singleTransvection_apply]
            by_cases hjq : j = q
            · subst hjq
              simp only [↓reduceIte]
              dsimp only [c]
              have hrr' : (g₁ * k_t).val r r ≠ 0 := hrr.symm ▸ hg₁_rr_nz
              rw [mul_neg, mul_div_cancel₀ _ hrr', add_neg_cancel]
            · simp only [hjq, ↓reduceIte]
              have hlt_t : j.1 < t := by
                have hne_val : j.1 ≠ t := fun hv ↦ hjq (Fin.ext hv)
                omega
              exact hzero_lt j hlt_t
          · intro i j hi hji
            rw [← mul_assoc]
            change ((g₁ * k_t).val * tr.val) i j = 0
            rw [mul_singleTransvection_apply]
            by_cases hjq : j = q
            · subst hjq
              simp only [↓reduceIte]
              have hqi : q < i := hji
              have hri : r < i := Fin.lt_def.mpr (by
                change n - (m + 1) < i.1
                omega)
              rw [hlow_t i q hi hqi, hlow_t i r hi hri, zero_mul, add_zero]
            · simp only [hjq, ↓reduceIte]
              exact hlow_t i j hi hji
      obtain ⟨k_c, hkc_mem, _, _, hzero_r, hlow_c⟩ := hclear r.1 le_rfl
      refine ⟨k₀ * k_sw * k_c,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hk₀ hksw_mem) hkc_mem, ?_⟩
      intro i j hi hji
      have hassoc : g * (k₀ * k_sw * k_c) = g₁ * k_c := by
        dsimp only [g₁, g₀]
        group
      rw [hassoc]
      by_cases hir : i = r
      · subst hir
        exact hzero_r j hji
      · have hir_val : i.1 ≠ n - (m + 1) := fun hv ↦ hir (Fin.ext hv)
        exact hlow_c i j (by omega) hji
  obtain ⟨k, hk, hup⟩ := hstep n le_rfl
  exact ⟨k, hk, fun i j hji ↦ hup i j (by omega) hji⟩

/-- Local nonarchimedean Iwasawa decomposition of $\mathrm{GL}_n(F_v)$: existence of
$g = u \cdot \varpi_v^\lambda \cdot k$ with $u$ upper-triangular unipotent and $k \in K_v$,
together with uniqueness of the coweight $\lambda \in \mathbb{Z}^n$. -/
theorem local_iwasawa_decomp {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (g : GL (Fin n) (v.adicCompletion F)) :
    (∃ (u : GL (Fin n) (v.adicCompletion F)) (lam : Fin n → ℤ)
      (k : GL (Fin n) (v.adicCompletion F)),
      IsUpperUnipotent u ∧ k ∈ localHyperspecialSubgroup F n v ∧
        g = u * coweightDiag ϖ lam * k) ∧
    (∀ (u₁ u₂ : GL (Fin n) (v.adicCompletion F)) (lam₁ lam₂ : Fin n → ℤ)
      (k₁ k₂ : GL (Fin n) (v.adicCompletion F)),
      IsUpperUnipotent u₁ → IsUpperUnipotent u₂ →
      k₁ ∈ localHyperspecialSubgroup F n v → k₂ ∈ localHyperspecialSubgroup F n v →
      u₁ * coweightDiag ϖ lam₁ * k₁ = u₂ * coweightDiag ϖ lam₂ * k₂ → lam₁ = lam₂) := by
  have hϖ_val : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1 : ℤ) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  have hϖ_zpow : ∀ m : ℤ,
      Valued.v ((ϖ ^ m : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
        WithZero.exp (-m) := by
    intro m
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ_val, ← WithZero.exp_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id, mul_neg, mul_one]
  constructor
  · obtain ⟨k₀, hk₀, hup⟩ := exists_upperTriangular_mul_hyperspecial v g
    set b := g * k₀
    have hdet_b : Matrix.det b.val = ∏ i : Fin n, b.val i i :=
      Matrix.det_of_isUpperTriangular fun i j hij ↦ hup i j hij
    have hb_diag_nz : ∀ i : Fin n, b.val i i ≠ 0 := by
      intro i h0
      apply (Matrix.isUnits_det_units b).ne_zero
      rw [hdet_b]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    let lam : Fin n → ℤ := fun i ↦ -WithZero.log (Valued.v (b.val i i))
    have hval_b : ∀ i : Fin n, Valued.v (b.val i i) = WithZero.exp (-lam i) := by
      intro i
      dsimp only [lam]
      rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr (hb_diag_nz i))]
    let d_unit : Fin n → (v.adicCompletion F)ˣ :=
      fun i ↦ Units.mk0 (b.val i i) (hb_diag_nz i) * ϖ ^ (-lam i)
    have hd_val : ∀ i : Fin n, Valued.v (d_unit i : v.adicCompletion F) = 1 := by
      intro i
      dsimp only [d_unit]
      rw [Units.val_mul, map_mul, Units.val_mk0, hval_b i, hϖ_zpow (-lam i), neg_neg,
        ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    have hd_mem : diagonalGL d_unit ∈ localHyperspecialSubgroup F n v := by
      rw [mem_localHyperspecialSubgroup_iff]
      refine ⟨fun i j ↦ ?_, ?_⟩
      · rw [coe_diagonalGL]
        by_cases hij : i = j
        · subst hij
          simp [hd_val i]
        · simp [Matrix.diagonal_apply_ne _ hij]
      · rw [coe_diagonalGL, Matrix.det_diagonal, map_prod]
        exact Finset.prod_eq_one fun i _ ↦ hd_val i
    let diag_b : GL (Fin n) (v.adicCompletion F) :=
      diagonalGL (fun i ↦ Units.mk0 (b.val i i) (hb_diag_nz i))
    have hdiag_eq : coweightDiag ϖ lam * diagonalGL d_unit = diag_b := by
      apply Units.ext
      refine Matrix.ext fun i j ↦ ?_
      rw [Units.val_mul, coe_coweightDiag, coe_diagonalGL, coe_diagonalGL,
        Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Units.val_mk0]
        dsimp only [d_unit]
        have hmul_u : (ϖ ^ lam i) * (Units.mk0 (b.val i i) (hb_diag_nz i) * ϖ ^ (-lam i)) =
            Units.mk0 (b.val i i) (hb_diag_nz i) := by
          rw [mul_comm (Units.mk0 _ _), ← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
            one_mul]
        exact congrArg Units.val hmul_u
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
    let u : GL (Fin n) (v.adicCompletion F) := b * diag_b⁻¹
    have hu : IsUpperUnipotent u := by
      have hinv_diag : (diag_b⁻¹).val = Matrix.diagonal (fun k ↦ (b.val k k)⁻¹) := by
        have hprod :
            diag_b * diagonalGL (fun k ↦ (Units.mk0 (b.val k k) (hb_diag_nz k))⁻¹) = 1 := by
          apply Units.ext
          refine Matrix.ext fun i j ↦ ?_
          rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
          by_cases hij : i = j
          · subst hij
            simp [mul_inv_cancel₀ (hb_diag_nz i)]
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
        rw [inv_eq_of_mul_eq_one_right hprod, coe_diagonalGL]
        rfl
      refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
      · rw [Units.val_mul, hinv_diag, Matrix.mul_diagonal]
        exact mul_inv_cancel₀ (hb_diag_nz i)
      · rw [Units.val_mul, hinv_diag, Matrix.mul_diagonal, hup i j hji, zero_mul]
    refine ⟨u, lam, diagonalGL d_unit * k₀⁻¹, hu,
      Subgroup.mul_mem _ hd_mem (Subgroup.inv_mem _ hk₀), ?_⟩
    have hmul_eq : u * coweightDiag ϖ lam * (diagonalGL d_unit * k₀⁻¹) =
        b * (diag_b⁻¹ * (coweightDiag ϖ lam * diagonalGL d_unit)) * k₀⁻¹ := by
      dsimp only [u]
      group
    rw [hmul_eq, hdiag_eq, inv_mul_cancel, mul_one]
    dsimp only [b]
    group
  · intro u₁ u₂ lam₁ lam₂ k₁ k₂ hu₁ hu₂ hk₁ hk₂ heq
    have hle_of : ∀ (v₁ v₂ : GL (Fin n) (v.adicCompletion F)) (l₁ l₂ : Fin n → ℤ)
        (c₁ c₂ : GL (Fin n) (v.adicCompletion F)),
        IsUpperUnipotent v₁ → IsUpperUnipotent v₂ →
        c₁ ∈ localHyperspecialSubgroup F n v → c₂ ∈ localHyperspecialSubgroup F n v →
        v₁ * coweightDiag ϖ l₁ * c₁ = v₂ * coweightDiag ϖ l₂ * c₂ →
        ∀ i : Fin n, l₂ i ≤ l₁ i := by
      intro v₁ v₂ l₁ l₂ c₁ c₂ hv₁ hv₂ hc₁ hc₂ hrel i
      let w := v₂⁻¹ * v₁
      have hw : IsUpperUnipotent w := isUpperUnipotent_mul (isUpperUnipotent_inv hv₂) hv₁
      let c := c₂ * c₁⁻¹
      have hc : c ∈ localHyperspecialSubgroup F n v :=
        Subgroup.mul_mem _ hc₂ (Subgroup.inv_mem _ hc₁)
      have hconj : (coweightDiag ϖ l₂)⁻¹ * w * coweightDiag ϖ l₁ = c := by
        dsimp only [w, c]
        calc (coweightDiag ϖ l₂)⁻¹ * (v₂⁻¹ * v₁) * coweightDiag ϖ l₁
            = (coweightDiag ϖ l₂)⁻¹ * v₂⁻¹ * (v₁ * coweightDiag ϖ l₁ * c₁) * c₁⁻¹ := by group
          _ = (coweightDiag ϖ l₂)⁻¹ * v₂⁻¹ * (v₂ * coweightDiag ϖ l₂ * c₂) * c₁⁻¹ := by rw [hrel]
          _ = c₂ * c₁⁻¹ := by group
      have hc_le : Valued.v (c.val i i) ≤ 1 :=
        (mem_localHyperspecialSubgroup_iff c).mp hc |>.1 i i
      have hentry : ((coweightDiag ϖ l₂)⁻¹ * w * coweightDiag ϖ l₁).val i i =
          ((ϖ ^ (l₁ i - l₂ i) : (v.adicCompletion F)ˣ) : v.adicCompletion F) := by
        rw [coweightDiag_neg, Units.val_mul, Units.val_mul, coe_coweightDiag, coe_coweightDiag,
          Matrix.mul_diagonal, Matrix.diagonal_mul, hw.1 i, mul_one, Pi.neg_apply]
        have hmul_u : (ϖ ^ (-l₂ i)) * (ϖ ^ l₁ i) = ϖ ^ (l₁ i - l₂ i) := by
          rw [← _root_.zpow_add]
          congr 1
          omega
        exact congrArg Units.val hmul_u
      rw [← hconj, hentry, hϖ_zpow (l₁ i - l₂ i), ← WithZero.exp_zero, WithZero.exp_le_exp] at hc_le
      omega
    ext i
    exact le_antisymm
      (hle_of u₂ u₁ lam₂ lam₁ k₂ k₁ hu₂ hu₁ hk₂ hk₁ heq.symm i)
      (hle_of u₁ u₂ lam₁ lam₂ k₁ k₂ hu₁ hu₂ hk₁ hk₂ heq i)

/-! ### 2. Nonarchimedean Smith Normal Form -/

private lemma valued_mul_le_one {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {A B : Matrix (Fin n) (Fin n) (v.adicCompletion F)}
    (hA : ∀ i j, Valued.v (A i j) ≤ 1) (hB : ∀ i j, Valued.v (B i j) ≤ 1)
    (i j : Fin n) :
    Valued.v ((A * B) i j) ≤ 1 := by
  rw [Matrix.mul_apply]
  have hs : ∀ s : Finset (Fin n), Valued.v (∑ l ∈ s, A i l * B l j) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s₀ has ih =>
      rw [Finset.sum_insert has]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ih)
      rw [map_mul]
      exact mul_le_one' (hA i a) (hB a j)
  exact hs Finset.univ

/-- Nonarchimedean Smith normal form: every integral matrix $h \in \mathrm{GL}_n(F_v)$ factors as
$h = k_1 \cdot \varpi_v^a \cdot k_2$ with $k_1, k_2 \in K_v$ and an antitone exponent tuple
$a_0 \ge \dots \ge a_{n - 1} \ge 0$ in $\mathbb{N}$. -/
theorem exists_smith_normal_form_of_integral {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    {h : GL (Fin n) (v.adicCompletion F)} (hh : ∀ i j : Fin n, Valued.v (h.val i j) ≤ 1) :
    ∃ (k₁ k₂ : GL (Fin n) (v.adicCompletion F)) (a : Fin n → ℕ),
      k₁ ∈ localHyperspecialSubgroup F n v ∧
      k₂ ∈ localHyperspecialSubgroup F n v ∧
      Antitone a ∧
      h = k₁ * coweightDiag ϖ (fun i ↦ (a i : ℤ)) * k₂ := by
  have hϖ_val : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1 : ℤ) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  have hblock : ∀ m : ℕ, m ≤ n →
      ∃ (p₁ p₂ : GL (Fin n) (v.adicCompletion F)) (b : Fin n → ℕ),
        p₁ ∈ localHyperspecialSubgroup F n v ∧
        p₂ ∈ localHyperspecialSubgroup F n v ∧
        (∀ i : Fin n, i.1 < m → (p₁ * h * p₂).val i i = (ϖ : v.adicCompletion F) ^ (b i)) ∧
        (∀ i j : Fin n, (i.1 < m ∨ j.1 < m) → i ≠ j → (p₁ * h * p₂).val i j = 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, 1, fun _ ↦ 0, Subgroup.one_mem _, Subgroup.one_mem _,
        fun _ hi ↦ by omega, fun _ _ hij _ ↦ ?_⟩
      rcases hij with hi | hj
      · omega
      · omega
    | succ m ih =>
      intro hmn
      obtain ⟨p₁, p₂, b₀, hp₁, hp₂, hdiag₀, hoff₀⟩ := ih (by omega)
      set g₀ := p₁ * h * p₂
      have hg₀_int : ∀ i j : Fin n, Valued.v (g₀.val i j) ≤ 1 := by
        intro i j
        exact valued_mul_le_one
          (valued_mul_le_one ((mem_localHyperspecialSubgroup_iff p₁).mp hp₁).1 hh)
          ((mem_localHyperspecialSubgroup_iff p₂).mp hp₂).1 i j
      let r : Fin n := ⟨m, hmn⟩
      let blk : Finset (Fin n × Fin n) :=
        Finset.filter (fun p : Fin n × Fin n ↦ r ≤ p.1 ∧ r ≤ p.2) Finset.univ
      have hex_nz : ∃ p ∈ blk, g₀.val p.1 p.2 ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have hdet0 : Matrix.det g₀.val = 0 := by
          rw [Matrix.det_apply]
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          have hzero_r : g₀.val (σ r) r = 0 := by
            by_cases hlt : (σ r).1 < m
            · exact hoff₀ (σ r) r (Or.inl hlt) fun heq ↦ by
                rw [heq] at hlt
                exact lt_irrefl m hlt
            · exact hall0 (σ r, r)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (not_lt.mp hlt), le_rfl⟩)
          have hprod0 : (∏ i : Fin n, g₀.val (σ i) i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r) hzero_r
          rw [hprod0, smul_zero]
        exact (Matrix.isUnits_det_units g₀).ne_zero hdet0
      obtain ⟨pw, hpw_blk, hpw_nz⟩ := hex_nz
      let nz_blk := blk.filter (fun p ↦ g₀.val p.1 p.2 ≠ 0)
      obtain ⟨p_max, hp_mem, hp_max⟩ :=
        Finset.exists_max_image nz_blk (fun p ↦ Valued.v (g₀.val p.1 p.2))
          ⟨pw, Finset.mem_filter.mpr ⟨hpw_blk, hpw_nz⟩⟩
      rcases p_max with ⟨i₀, j₀⟩
      have hij_blk : (i₀, j₀) ∈ blk := (Finset.mem_filter.mp hp_mem).1
      have hij_nz : g₀.val i₀ j₀ ≠ 0 := (Finset.mem_filter.mp hp_mem).2
      have hri₀ : r ≤ i₀ := (Finset.mem_filter.mp hij_blk).2.1
      have hrj₀ : r ≤ j₀ := (Finset.mem_filter.mp hij_blk).2.2
      have hmax_all : ∀ i j : Fin n, r ≤ i → r ≤ j →
          Valued.v (g₀.val i j) ≤ Valued.v (g₀.val i₀ j₀) := by
        intro i j hi hj
        by_cases hz : g₀.val i j = 0
        · rw [hz, map_zero]
          exact zero_le
        · exact hp_max (i, j)
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩, hz⟩)
      let swL := permGL (v.adicCompletion F) (Equiv.swap r i₀)
      let swR := permGL (v.adicCompletion F) (Equiv.swap j₀ r)
      have hswL_mem : swL ∈ localHyperspecialSubgroup F n v :=
        permGL_mem_hyperspecial v (Equiv.swap r i₀)
      have hswR_mem : swR ∈ localHyperspecialSubgroup F n v :=
        permGL_mem_hyperspecial v (Equiv.swap j₀ r)
      have hswap_lt_L : ∀ i : Fin n, i.1 < m → Equiv.swap r i₀ i = i := by
        intro i hi
        have hir : i ≠ r := fun h ↦ by
          rw [h] at hi
          exact lt_irrefl m hi
        have hii₀ : i ≠ i₀ := fun h ↦ by
          have hv : m ≤ i.1 := h ▸ hri₀
          omega
        exact Equiv.swap_apply_of_ne_of_ne hir hii₀
      have hswap_lt_R : ∀ j : Fin n, j.1 < m → (Equiv.swap j₀ r).symm j = j := by
        intro j hj
        rw [Equiv.symm_swap]
        have hjr : j ≠ r := fun h ↦ by
          rw [h] at hj
          exact lt_irrefl m hj
        have hjj₀ : j ≠ j₀ := fun h ↦ by
          have hv : m ≤ j.1 := h ▸ hrj₀
          omega
        exact Equiv.swap_apply_of_ne_of_ne hjj₀ hjr
      set g₁ := swL * g₀ * swR
      have hg₁_entry : ∀ i j : Fin n,
          g₁.val i j = g₀.val (Equiv.swap r i₀ i) ((Equiv.swap j₀ r).symm j) := by
        intro i j
        rw [Units.val_mul, Units.val_mul, mul_permGL_apply, permGL_mul_apply]
      have hg₁_rr : g₁.val r r = g₀.val i₀ j₀ := by
        rw [hg₁_entry, Equiv.swap_apply_left, Equiv.symm_swap, Equiv.swap_apply_right]
      have hg₁_rr_nz : g₁.val r r ≠ 0 := hg₁_rr.symm ▸ hij_nz
      have hg₁_diag : ∀ i : Fin n, i.1 < m → g₁.val i i = (ϖ : v.adicCompletion F) ^ (b₀ i) := by
        intro i hi
        rw [hg₁_entry, hswap_lt_L i hi, hswap_lt_R i hi]
        exact hdiag₀ i hi
      have hg₁_off : ∀ i j : Fin n, (i.1 < m ∨ j.1 < m) → i ≠ j → g₁.val i j = 0 := by
        intro i j hij hne
        rw [hg₁_entry]
        rcases hij with hi | hj
        · rw [hswap_lt_L i hi]
          refine hoff₀ i _ (Or.inl hi) fun heq ↦ hne ?_
          by_cases hjlt : j.1 < m
          · rw [hswap_lt_R j hjlt] at heq
            exact heq
          · have hj_ge : r ≤ (Equiv.swap j₀ r).symm j := by
              rw [Equiv.symm_swap]
              by_cases h1 : j = j₀
              · subst h1
                rw [Equiv.swap_apply_left]
              · by_cases h2 : j = r
                · subst h2
                  rw [Equiv.swap_apply_right]
                  exact hrj₀
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                  exact Fin.le_def.mpr (not_lt.mp hjlt)
            have hv : m ≤ i.1 := heq.symm ▸ hj_ge
            omega
        · rw [hswap_lt_R j hj]
          refine hoff₀ _ j (Or.inr hj) fun heq ↦ hne ?_
          by_cases hilt : i.1 < m
          · rw [hswap_lt_L i hilt] at heq
            exact heq
          · have hi_ge : r ≤ Equiv.swap r i₀ i := by
              by_cases h1 : i = r
              · subst h1
                rw [Equiv.swap_apply_left]
                exact hri₀
              · by_cases h2 : i = i₀
                · subst h2
                  rw [Equiv.swap_apply_right]
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                  exact Fin.le_def.mpr (not_lt.mp hilt)
            have hv : m ≤ j.1 := heq ▸ hi_ge
            omega
      have hg₁_max : ∀ i j : Fin n, r ≤ i → r ≤ j →
          Valued.v (g₁.val i j) ≤ Valued.v (g₁.val r r) := by
        intro i j hi hj
        rw [hg₁_entry, hg₁_rr]
        refine hmax_all _ _ ?_ ?_
        · by_cases h1 : i = r
          · subst h1
            rw [Equiv.swap_apply_left]
            exact hri₀
          · by_cases h2 : i = i₀
            · subst h2
              rw [Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              exact hi
        · rw [Equiv.symm_swap]
          by_cases h1 : j = j₀
          · subst h1
            rw [Equiv.swap_apply_left]
          · by_cases h2 : j = r
            · subst h2
              rw [Equiv.swap_apply_right]
              exact hrj₀
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              exact hj
      -- Clear row `r` for columns `j > r`
      have hclear_row : ∀ t : ℕ, t ≤ n - (m + 1) →
          ∃ qR ∈ localHyperspecialSubgroup F n v,
            (g₁ * qR).val r r = g₁.val r r ∧
            (∀ i : Fin n, i.1 < m → (g₁ * qR).val i i = (ϖ : v.adicCompletion F) ^ (b₀ i)) ∧
            (∀ i j : Fin n, (i.1 < m ∨ j.1 < m) → i ≠ j → (g₁ * qR).val i j = 0) ∧
            (∀ i j : Fin n, r ≤ i → r ≤ j →
              Valued.v ((g₁ * qR).val i j) ≤ Valued.v (g₁.val r r)) ∧
            (∀ j : Fin n, m < j.1 → j.1 < m + 1 + t → (g₁ * qR).val r j = 0) := by
        intro t
        induction t with
        | zero =>
          intro _
          exact ⟨1, Subgroup.one_mem _, by simp, fun i hi ↦ by simpa using hg₁_diag i hi,
            fun i j hij hne ↦ by simpa using hg₁_off i j hij hne,
            fun i j hi hj ↦ by simpa using hg₁_max i j hi hj, fun _ h1 h2 ↦ by omega⟩
        | succ t iht =>
          intro ht_le
          obtain ⟨qR₀, hqR₀, hrr, hdiag_t, hoff_t, hmax_t, hrow_t⟩ := iht (by omega)
          let q : Fin n := ⟨m + 1 + t, by omega⟩
          have hrq : r ≠ q := fun h ↦ by
            have hv := congrArg Fin.val h
            dsimp only [r, q] at hv
            omega
          let c : v.adicCompletion F := -((g₁ * qR₀).val r q / (g₁ * qR₀).val r r)
          have hc_le : Valued.v c ≤ 1 := by
            dsimp only [c]
            rw [Valuation.map_neg, Valuation.map_div, hrr]
            exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg₁_rr_nz))).mpr
              (hmax_t r q le_rfl (Fin.le_def.mpr (by
                change m ≤ m + 1 + t
                omega)))
          let tr := singleTransvection hrq c
          have htr_mem : tr ∈ localHyperspecialSubgroup F n v :=
            singleTransvection_mem_hyperspecial hrq hc_le
          refine ⟨qR₀ * tr, Subgroup.mul_mem _ hqR₀ htr_mem, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← mul_assoc, Units.val_mul, mul_singleTransvection_apply]
            simp only [hrq, ↓reduceIte]
            exact hrr
          · intro i hi
            have hiq : i ≠ q := fun h ↦ by
              have hv := congrArg Fin.val h
              dsimp only [q] at hv
              omega
            rw [← mul_assoc, Units.val_mul, mul_singleTransvection_apply]
            simp only [hiq, ↓reduceIte]
            exact hdiag_t i hi
          · intro i j hij hne
            rw [← mul_assoc, Units.val_mul, mul_singleTransvection_apply]
            by_cases hjq : j = q
            · subst hjq
              simp only [↓reduceIte]
              have hi_lt : i.1 < m := hij.resolve_right (by
                change ¬ m + 1 + t < m
                omega)
              have hir : i ≠ r := fun h ↦ by
                rw [h] at hi_lt
                exact lt_irrefl m hi_lt
              rw [hoff_t i q (Or.inl hi_lt) hne, hoff_t i r (Or.inl hi_lt) hir, zero_mul, add_zero]
            · simp only [hjq, ↓reduceIte]
              exact hoff_t i j hij hne
          · intro i j hi hj
            rw [← mul_assoc, Units.val_mul, mul_singleTransvection_apply]
            by_cases hjq : j = q
            · subst hjq
              simp only [↓reduceIte]
              refine (Valuation.map_add _ _ _).trans (max_le (hmax_t i q hi hj) ?_)
              rw [map_mul]
              exact (mul_le_of_le_one_right' hc_le).trans (hmax_t i r hi le_rfl)
            · simp only [hjq, ↓reduceIte]
              exact hmax_t i j hi hj
          · intro j hj1 hj2
            rw [← mul_assoc, Units.val_mul, mul_singleTransvection_apply]
            by_cases hjq : j = q
            · subst hjq
              simp only [↓reduceIte]
              dsimp only [c]
              have hrr' : (g₁ * qR₀).val r r ≠ 0 := hrr.symm ▸ hg₁_rr_nz
              rw [mul_neg, mul_div_cancel₀ _ hrr', add_neg_cancel]
            · simp only [hjq, ↓reduceIte]
              have hj_lt : j.1 < m + 1 + t := by
                have hne_v : j.1 ≠ m + 1 + t := fun hv ↦ hjq (Fin.ext hv)
                omega
              exact hrow_t j hj1 hj_lt
      obtain ⟨qR, hqR_mem, hrr2, hdiag2, hoff2, hmax2, hrow2⟩ := hclear_row (n - (m + 1)) le_rfl
      set g₂ := g₁ * qR
      have hg₂_row_r : ∀ j : Fin n, j ≠ r → g₂.val r j = 0 := by
        intro j hjr
        by_cases hjlt : j.1 < m
        · exact hoff2 r j (Or.inr hjlt) hjr.symm
        · have hjgt : m < j.1 := by
            have hne_v : j.1 ≠ m := fun hv ↦ hjr (Fin.ext hv)
            omega
          exact hrow2 j hjgt (by omega)
      -- Clear column `r` for rows `i > r`
      have hclear_col : ∀ t : ℕ, t ≤ n - (m + 1) →
          ∃ qL ∈ localHyperspecialSubgroup F n v,
            (qL * g₂).val r r = g₁.val r r ∧
            (∀ i : Fin n, i.1 < m → (qL * g₂).val i i = (ϖ : v.adicCompletion F) ^ (b₀ i)) ∧
            (∀ i j : Fin n, (i.1 < m ∨ j.1 < m) → i ≠ j → (qL * g₂).val i j = 0) ∧
            (∀ j : Fin n, j ≠ r → (qL * g₂).val r j = 0) ∧
            (∀ i : Fin n, r ≤ i → Valued.v ((qL * g₂).val i r) ≤ Valued.v (g₁.val r r)) ∧
            (∀ i : Fin n, m < i.1 → i.1 < m + 1 + t → (qL * g₂).val i r = 0) := by
        intro t
        induction t with
        | zero =>
          intro _
          exact ⟨1, Subgroup.one_mem _, by simpa using hrr2,
            fun i hi ↦ by simpa using hdiag2 i hi,
            fun i j hij hne ↦ by simpa using hoff2 i j hij hne,
            fun j hjr ↦ by simpa using hg₂_row_r j hjr,
            fun i hi ↦ by simpa using hmax2 i r hi le_rfl,
            fun _ h1 h2 ↦ by omega⟩
        | succ t iht =>
          intro ht_le
          obtain ⟨qL₀, hqL₀, hrr_c, hdiag_c, hoff_c, hrow_c, hmax_c, hcol_c⟩ := iht (by omega)
          let p : Fin n := ⟨m + 1 + t, by omega⟩
          have hpr : p ≠ r := fun h ↦ by
            have hv := congrArg Fin.val h
            dsimp only [p, r] at hv
            omega
          let c : v.adicCompletion F := -((qL₀ * g₂).val p r / (qL₀ * g₂).val r r)
          have hc_le : Valued.v c ≤ 1 := by
            dsimp only [c]
            rw [Valuation.map_neg, Valuation.map_div, hrr_c]
            exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg₁_rr_nz))).mpr
              (hmax_c p (Fin.le_def.mpr (by
                change m ≤ m + 1 + t
                omega)))
          let tr := singleTransvection hpr c
          have htr_mem : tr ∈ localHyperspecialSubgroup F n v :=
            singleTransvection_mem_hyperspecial hpr hc_le
          refine ⟨tr * qL₀, Subgroup.mul_mem _ htr_mem hqL₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [mul_assoc, Units.val_mul, singleTransvection_mul_apply]
            have hrp : r ≠ p := hpr.symm
            simp only [hrp, ↓reduceIte]
            exact hrr_c
          · intro i hi
            have hip : i ≠ p := fun h ↦ by
              have hv := congrArg Fin.val h
              dsimp only [p] at hv
              omega
            rw [mul_assoc, Units.val_mul, singleTransvection_mul_apply]
            simp only [hip, ↓reduceIte]
            exact hdiag_c i hi
          · intro i j hij hne
            rw [mul_assoc, Units.val_mul, singleTransvection_mul_apply]
            by_cases hip : i = p
            · subst hip
              simp only [↓reduceIte]
              have hj_lt : j.1 < m := hij.resolve_left (by
                change ¬ m + 1 + t < m
                omega)
              have hjr : j ≠ r := fun h ↦ by
                rw [h] at hj_lt
                exact lt_irrefl m hj_lt
              rw [hoff_c p j (Or.inr hj_lt) hne, hrow_c j hjr, mul_zero, add_zero]
            · simp only [hip, ↓reduceIte]
              exact hoff_c i j hij hne
          · intro j hjr
            have hrp : r ≠ p := hpr.symm
            rw [mul_assoc, Units.val_mul, singleTransvection_mul_apply]
            simp only [hrp, ↓reduceIte]
            exact hrow_c j hjr
          · intro i hi
            rw [mul_assoc, Units.val_mul, singleTransvection_mul_apply]
            by_cases hip : i = p
            · subst hip
              simp only [↓reduceIte]
              dsimp only [c]
              have hrr' : (qL₀ * g₂).val r r ≠ 0 := hrr_c.symm ▸ hg₁_rr_nz
              rw [neg_mul, div_mul_cancel₀ _ hrr', add_neg_cancel, map_zero]
              exact zero_le
            · simp only [hip, ↓reduceIte]
              exact hmax_c i hi
          · intro i hi1 hi2
            rw [mul_assoc, Units.val_mul, singleTransvection_mul_apply]
            by_cases hip : i = p
            · subst hip
              simp only [↓reduceIte]
              dsimp only [c]
              have hrr' : (qL₀ * g₂).val r r ≠ 0 := hrr_c.symm ▸ hg₁_rr_nz
              rw [neg_mul, div_mul_cancel₀ _ hrr', add_neg_cancel]
            · simp only [hip, ↓reduceIte]
              have hi_lt : i.1 < m + 1 + t := by
                have hne_v : i.1 ≠ m + 1 + t := fun hv ↦ hip (Fin.ext hv)
                omega
              exact hcol_c i hi1 hi_lt
      obtain ⟨qL, hqL_mem, hrr3, hdiag3, hoff3, hrow3, _, hcol3⟩ :=
        hclear_col (n - (m + 1)) le_rfl
      set g₃ := qL * g₂
      have hg₃_col_r : ∀ i : Fin n, i ≠ r → g₃.val i r = 0 := by
        intro i hir
        by_cases hilt : i.1 < m
        · exact hoff3 i r (Or.inl hilt) hir
        · have higt : m < i.1 := by
            have hne_v : i.1 ≠ m := fun hv ↦ hir (Fin.ext hv)
            omega
          exact hcol3 i higt (by omega)
      -- Scale row `r` by unit so diagonal entry at `r` becomes `ϖ ^ b_r`
      have hg₁_rr_le1 : Valued.v (g₁.val r r) ≤ 1 := by
        rw [hg₁_rr]
        exact hg₀_int i₀ j₀
      let e_r : ℤ := -WithZero.log (Valued.v (g₁.val r r))
      have he_r_nonneg : 0 ≤ e_r := by
        have hexp_eq : Valued.v (g₁.val r r) = WithZero.exp (-e_r) := by
          dsimp only [e_r]
          rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hg₁_rr_nz)]
        rw [hexp_eq, ← WithZero.exp_zero, WithZero.exp_le_exp] at hg₁_rr_le1
        omega
      let b_r : ℕ := e_r.toNat
      have he_r_cast : e_r = (b_r : ℤ) := (Int.toNat_of_nonneg he_r_nonneg).symm
      let u_scale : (v.adicCompletion F)ˣ :=
        (ϖ ^ (b_r : ℤ)) * (Units.mk0 (g₁.val r r) hg₁_rr_nz)⁻¹
      have hu_scale_val : Valued.v (u_scale : v.adicCompletion F) = 1 := by
        dsimp only [u_scale]
        rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ_val,
          ← WithZero.exp_zsmul, Units.val_inv_eq_inv_val, map_inv₀, Units.val_mk0]
        have hexp_rr : Valued.v (g₁.val r r) = WithZero.exp (-(b_r : ℤ)) := by
          rw [← he_r_cast]
          dsimp only [e_r]
          rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hg₁_rr_nz)]
        rw [hexp_rr, ← WithZero.exp_neg, ← WithZero.exp_add]
        simp only [zsmul_eq_mul, Int.cast_id, mul_neg, mul_one, neg_neg, neg_add_cancel,
          WithZero.exp_zero]
      let d_sc : GL (Fin n) (v.adicCompletion F) :=
        diagonalGL (fun i ↦ if i = r then u_scale else 1)
      have hd_sc_mem : d_sc ∈ localHyperspecialSubgroup F n v := by
        rw [mem_localHyperspecialSubgroup_iff]
        refine ⟨fun i j ↦ ?_, ?_⟩
        · rw [coe_diagonalGL]
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq]
            by_cases hir : i = r
            · simp [hir, hu_scale_val]
            · simp [hir]
          · simp [Matrix.diagonal_apply_ne _ hij]
        · rw [coe_diagonalGL, Matrix.det_diagonal, map_prod]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          by_cases hir : i = r
          · simp [hir, hu_scale_val]
          · simp [hir]
      let b_next : Fin n → ℕ := fun i ↦ if i = r then b_r else b₀ i
      refine ⟨d_sc * qL * swL * p₁, p₂ * swR * qR, b_next,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hd_sc_mem hqL_mem) hswL_mem)
          hp₁,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hp₂ hswR_mem) hqR_mem, ?_, ?_⟩
      · intro i hi
        have hassoc : (d_sc * qL * swL * p₁) * h * (p₂ * swR * qR) = d_sc * g₃ := by
          dsimp only [g₃, g₂, g₁, g₀]
          group
        rw [hassoc, Units.val_mul, coe_diagonalGL, Matrix.diagonal_mul]
        by_cases hir : i = r
        · subst hir
          dsimp only [b_next]
          simp only [↓reduceIte, hrr3]
          dsimp only [u_scale]
          rw [Units.val_mul, mul_assoc, Units.val_inv_eq_inv_val, Units.val_mk0,
            inv_mul_cancel₀ hg₁_rr_nz, mul_one, Units.val_zpow_eq_zpow_val, zpow_natCast]
        · have hilt : i.1 < m := by
            have hne_v : i.1 ≠ m := fun hv ↦ hir (Fin.ext hv)
            omega
          dsimp only [b_next]
          simp only [hir, ↓reduceIte, Units.val_one, one_mul]
          exact hdiag3 i hilt
      · intro i j hij hne
        have hassoc : (d_sc * qL * swL * p₁) * h * (p₂ * swR * qR) = d_sc * g₃ := by
          dsimp only [g₃, g₂, g₁, g₀]
          group
        rw [hassoc, Units.val_mul, coe_diagonalGL, Matrix.diagonal_mul]
        by_cases hir : i = r
        · subst hir
          rw [hrow3 j hne.symm, mul_zero]
        · by_cases hjr : j = r
          · subst hjr
            rw [hg₃_col_r i hir, mul_zero]
          · have hij_lt : i.1 < m ∨ j.1 < m := by
              rcases hij with hi | hj
              · have hne_v : i.1 ≠ m := fun hv ↦ hir (Fin.ext hv)
                exact Or.inl (by omega)
              · have hne_v : j.1 ≠ m := fun hv ↦ hjr (Fin.ext hv)
                exact Or.inr (by omega)
            rw [hoff3 i j hij_lt hne, mul_zero]
  obtain ⟨p₁, p₂, b, hp₁, hp₂, hdiag_all, hoff_all⟩ := hblock n le_rfl
  have hdiag_eq : p₁ * h * p₂ = coweightDiag ϖ (fun i ↦ (b i : ℤ)) := by
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    rw [coe_coweightDiag]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, hdiag_all i i.2, Units.val_zpow_eq_zpow_val, zpow_natCast]
    · rw [Matrix.diagonal_apply_ne _ hij, hoff_all i j (Or.inl i.2) hij]
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc b
  let a : Fin n → ℕ := b ∘ σ
  have ha_anti : Antitone a := Tuple.antitone_sortDesc b
  have hconj : permGL (v.adicCompletion F) σ * coweightDiag ϖ (fun i ↦ (b i : ℤ)) *
      (permGL (v.adicCompletion F) σ)⁻¹ = coweightDiag ϖ (fun i ↦ (a i : ℤ)) := by
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    have hperm_inv : ((permGL (v.adicCompletion F) σ)⁻¹ : GL (Fin n) (v.adicCompletion F)) =
        permGL (v.adicCompletion F) (σ⁻¹) := rfl
    rw [Units.val_mul, Units.val_mul, hperm_inv, mul_permGL_apply, permGL_mul_apply]
    have hsymm : (σ⁻¹).symm j = σ j := rfl
    rw [hsymm, coe_coweightDiag, coe_coweightDiag]
    by_cases hij : i = j
    · subst hij
      simp [a]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (σ.injective.ne hij)]
  let k₁ := p₁⁻¹ * (permGL (v.adicCompletion F) σ)⁻¹
  let k₂ := permGL (v.adicCompletion F) σ * p₂⁻¹
  refine ⟨k₁, k₂, a,
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hp₁) (Subgroup.inv_mem _ (permGL_mem_hyperspecial v σ)),
    Subgroup.mul_mem _ (permGL_mem_hyperspecial v σ) (Subgroup.inv_mem _ hp₂), ha_anti, ?_⟩
  rw [← hconj]
  dsimp only [k₁, k₂]
  calc h = p₁⁻¹ * (p₁ * h * p₂) * p₂⁻¹ := by group
    _ = p₁⁻¹ * coweightDiag ϖ (fun i ↦ (b i : ℤ)) * p₂⁻¹ := by rw [hdiag_eq]
    _ = p₁⁻¹ * (permGL (v.adicCompletion F) σ)⁻¹ *
          (permGL (v.adicCompletion F) σ * coweightDiag ϖ (fun i ↦ (b i : ℤ)) *
            (permGL (v.adicCompletion F) σ)⁻¹) *
          (permGL (v.adicCompletion F) σ * p₂⁻¹) := by group

end LocalIwasawaAndSmith

end AutomorphicForm.RankinSelberg

end PaperLib
