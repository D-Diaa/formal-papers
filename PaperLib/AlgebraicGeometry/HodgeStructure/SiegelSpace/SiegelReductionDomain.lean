/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.NumberTheory.Modular
public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Siegel Reduction Domains, Minkowski–Siegel Reduction, and the Siegel Property

Siegel reduction theory following Borel (1969, Ch. I–II), Siegel (1943), and Faltings–Chai (Ch. V):
abstract Iwasawa decompositions and `siegelSet`, Borel–Harish-Chandra finite covering and the
Siegel property, Schur-complement Jacobi decomposition and Minkowski–Siegel reduction, `Sp(2g, ℝ)`
action on `Matrix.SiegelUpperHalfSpace` (`inv_mem_symplecticGroup`, `spAct_mul`,
`siegelUpperHalfDomain`), `SL(2, ℝ)` Iwasawa realization and `SL(2, ℤ)` Siegel property, plus
ground evaluations and counterexamples.
-/

public section

namespace PaperLib.SiegelSpace

open Matrix UpperHalfPlane ModularGroup
open scoped MatrixGroups Modular

/-! ### 1. Abstract Iwasawa Decompositions and General Siegel Sets -/

/-- Data for an Iwasawa decomposition `G = N · A · K` with simple root characters on `A`. -/
structure IwasawaSplitting (G : Type*) (α : Type*) where
  /-- Unipotent subgroup carrier `N ⊆ G`. -/
  unipotent : Set G
  /-- Split torus subgroup carrier `A ⊆ G`. -/
  torus : Set G
  /-- Maximal compact subgroup carrier `K ⊆ G`. -/
  maximalCompact : Set G
  /-- Simple root characters `a ↦ a^r` evaluated on elements of `G`. -/
  simpleRoot : α → G → ℝ
  /-- Unipotent factor projection `g ↦ n(g)`. -/
  projN : G → G
  /-- Split torus factor projection `g ↦ a(g)`. -/
  projA : G → G
  /-- Maximal compact factor projection `g ↦ k(g)`. -/
  projK : G → G

/-- Axioms stating that `I` is a valid Iwasawa decomposition `G = N · A · K` with multiplicative
closure of `N, A, K` and unique factor projections on `N · A · K`. -/
@[expose] def IsIwasawaDecomposition {G α : Type*} [Group G] (I : IwasawaSplitting G α) : Prop :=
  (∀ g, g = I.projN g * I.projA g * I.projK g) ∧
  (∀ g, I.projN g ∈ I.unipotent ∧ I.projA g ∈ I.torus ∧ I.projK g ∈ I.maximalCompact) ∧
  (∀ a ∈ I.torus, ∀ r, 0 < I.simpleRoot r a) ∧
  (∀ r a₁ a₂, a₁ ∈ I.torus → a₂ ∈ I.torus →
    I.simpleRoot r (a₁ * a₂) = I.simpleRoot r a₁ * I.simpleRoot r a₂) ∧
  (1 ∈ I.unipotent ∧ 1 ∈ I.torus ∧ 1 ∈ I.maximalCompact) ∧
  ((∀ n₁ ∈ I.unipotent, ∀ n₂ ∈ I.unipotent, n₁ * n₂ ∈ I.unipotent) ∧
    (∀ a₁ ∈ I.torus, ∀ a₂ ∈ I.torus, a₁ * a₂ ∈ I.torus) ∧
    (∀ k₁ ∈ I.maximalCompact, ∀ k₂ ∈ I.maximalCompact, k₁ * k₂ ∈ I.maximalCompact)) ∧
  (∀ n ∈ I.unipotent, ∀ a ∈ I.torus, ∀ k ∈ I.maximalCompact,
    I.projN (n * a * k) = n ∧ I.projA (n * a * k) = a ∧ I.projK (n * a * k) = k)

/-- The Borel split-torus cone `A_t = {a ∈ A | ∀ r, a^r ≤ t}`. -/
@[expose] def splitTorusCone {G α : Type*} (I : IwasawaSplitting G α) (t : ℝ) : Set G :=
  {a | a ∈ I.torus ∧ ∀ r, I.simpleRoot r a ≤ t}

/-- General Iwasawa-type Siegel set `𝔖_{Ω, t} = Ω · A_t · K`. -/
@[expose] def siegelSet {G α : Type*} [Mul G] (I : IwasawaSplitting G α) (Ω : Set G) (t : ℝ) :
    Set G :=
  {g | ∃ n ∈ Ω, ∃ a ∈ splitTorusCone I t, ∃ k ∈ I.maximalCompact, g = n * a * k}

/-- Monotonicity of `siegelSet I Ω t` in both `Ω` and `t`. -/
@[gcongr] theorem siegelSet_mono {G α : Type*} [Mul G] {I : IwasawaSplitting G α} {Ω₁ Ω₂ : Set G}
    {t₁ t₂ : ℝ} (hΩ : Ω₁ ⊆ Ω₂) (ht : t₁ ≤ t₂) : siegelSet I Ω₁ t₁ ⊆ siegelSet I Ω₂ t₂ :=
  fun _ ⟨n, hn, a, ⟨ha, hr⟩, k, hk, h⟩ ↦ ⟨n, hΩ hn, a, ⟨ha, fun r ↦ (hr r).trans ht⟩, k, hk, h⟩

/-- Right invariance of `siegelSet I Ω t` under multiplication by `K`. -/
theorem siegelSet_mul_compact_mem {G α : Type*} [Semigroup G] {I : IwasawaSplitting G α}
    (hKmul : ∀ k₁ ∈ I.maximalCompact, ∀ k₂ ∈ I.maximalCompact, k₁ * k₂ ∈ I.maximalCompact)
    {Ω : Set G} {t : ℝ} {g k' : G} (hg : g ∈ siegelSet I Ω t) (hk' : k' ∈ I.maximalCompact) :
    g * k' ∈ siegelSet I Ω t := by
  rcases hg with ⟨n, hn, a, ha, k, hk, rfl⟩
  exact ⟨n, hn, a, ha, k * k', hKmul k hk k' hk', by rw [mul_assoc]⟩

/-- When `α` is nonempty and `t ≤ 0`, `siegelSet I Ω t = ∅` for any Iwasawa decomposition. -/
theorem siegelSet_eq_empty_of_nonpos {G α : Type*} [Group G] [Nonempty α]
    {I : IwasawaSplitting G α} (hI : IsIwasawaDecomposition I) (Ω : Set G) {t : ℝ} (ht : t ≤ 0) :
    siegelSet I Ω t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, a, ⟨ha, hr⟩, _, _, _⟩ ↦
  let ⟨r₀⟩ := ‹Nonempty α›; (hI.2.2.1 a ha r₀).not_ge ((hr r₀).trans ht)

/-- Every simple root of a valid Iwasawa decomposition evaluates to `1` at `1 ∈ A`. -/
theorem simpleRoot_one {G α : Type*} [Group G] {I : IwasawaSplitting G α}
    (hI : IsIwasawaDecomposition I) (r : α) : I.simpleRoot r 1 = 1 := by
  have h1 : (1 : G) ∈ I.torus := hI.2.2.2.2.1.2.1
  have hpos := hI.2.2.1 1 h1 r; have hmul := hI.2.2.2.1 r 1 1 h1 h1
  rw [one_mul] at hmul; nlinarith

/-- If `1 ∈ Ω` and `1 ≤ t`, then `1 ∈ siegelSet I Ω t`. -/
theorem one_mem_siegelSet {G α : Type*} [Group G] {I : IwasawaSplitting G α}
    (hI : IsIwasawaDecomposition I) {Ω : Set G} (hΩ : (1 : G) ∈ Ω) {t : ℝ} (ht : 1 ≤ t) :
    (1 : G) ∈ siegelSet I Ω t :=
  ⟨1, hΩ, 1, ⟨hI.2.2.2.2.1.2.1, fun r ↦ by rw [simpleRoot_one hI r]; exact ht⟩,
    1, hI.2.2.2.2.1.2.2, by simp⟩

/-! ### 2. Borel–Harish-Chandra Finite Covering and Abstract Siegel Property -/

/-- Borel–Harish-Chandra finite covering property: `G = Γ · C · S` for a finite set `C`. -/
@[expose] def CoversQuotientByFiniteSiegel {G : Type*} [Group G] (Γ : Subgroup G) (S : Set G)
    (C : Finset G) : Prop :=
  ∀ g : G, ∃ γ ∈ Γ, ∃ c ∈ C, ∃ s ∈ S, g = γ * c * s

/-- Finite-index descent of Borel–Harish-Chandra covering (Borel 1969, Prop. 15.6). -/
theorem coversQuotientByFiniteSiegel_of_finiteCosets {G : Type*} [Group G] [DecidableEq G]
    {Γ₁ Γ : Subgroup G} {R C : Finset G} {S : Set G}
    (hR : ∀ γ ∈ Γ, ∃ γ₁ ∈ Γ₁, ∃ r ∈ R, γ = γ₁ * r)
    (hcov : CoversQuotientByFiniteSiegel Γ S C) :
    CoversQuotientByFiniteSiegel Γ₁ S (R.biUnion fun r ↦ C.image (r * ·)) := fun g ↦ by
  obtain ⟨γ, hγ, c, hc, s, hs, rfl⟩ := hcov g
  obtain ⟨γ₁, hγ₁, r, hr, rfl⟩ := hR γ hγ
  exact ⟨γ₁, hγ₁, r * c, Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩,
    s, hs, by simp [mul_assoc]⟩

/-- Commensurability invariance of finite Siegel covering. -/
theorem coversQuotientByFiniteSiegel_of_commensurable {G : Type*} [Group G] [DecidableEq G]
    {Γ₁ Γ₂ : Subgroup G} {R C : Finset G} {S : Set G}
    (hR : ∀ γ ∈ Γ₁, ∃ γ₀ ∈ Γ₁ ⊓ Γ₂, ∃ r ∈ R, γ = γ₀ * r)
    (hcov : CoversQuotientByFiniteSiegel Γ₁ S C) :
    CoversQuotientByFiniteSiegel Γ₂ S (R.biUnion fun r ↦ C.image (r * ·)) := fun g ↦
  let ⟨γ, hγ, c, hc, s, hs, h⟩ := coversQuotientByFiniteSiegel_of_finiteCosets hR hcov g
  ⟨γ, hγ.2, c, hc, s, hs, h⟩

/-- Pairwise Siegel property: only finitely many `γ ∈ Γ` satisfy `(γ · S₁) ∩ S₂ ≠ ∅`. -/
@[expose] def HasPairwiseSiegelProperty {G : Type*} [Mul G] (Γ S₁ S₂ : Set G) : Prop :=
  {γ ∈ Γ | ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, γ * s₁ = s₂}.Finite

/-- The Siegel property: finiteness of `{γ ∈ Γ | (γ · S) ∩ S ≠ ∅}`. -/
@[expose] def HasSiegelProperty {G : Type*} [Mul G] (Γ S : Set G) : Prop :=
  HasPairwiseSiegelProperty Γ S S

/-- Monotonicity of `HasSiegelProperty` under shrinking `Γ` and `S`. -/
theorem hasSiegelProperty_of_subset {G : Type*} [Mul G] {Γ₁ Γ₂ S₁ S₂ : Set G}
    (hΓ : Γ₁ ⊆ Γ₂) (hS : S₁ ⊆ S₂) (h : HasSiegelProperty Γ₂ S₂) : HasSiegelProperty Γ₁ S₁ :=
  h.subset fun _ ⟨hγ, s₁, hs₁, s₂, hs₂, heq⟩ ↦ ⟨hΓ hγ, s₁, hS hs₁, s₂, hS hs₂, heq⟩

/-- Left-translation invariance of the pairwise Siegel property across cusp translates `c · S`. -/
theorem hasPairwiseSiegelProperty_left_translate {G : Type*} [Group G] {Γ S₁ S₂ : Set G}
    (c₁ c₂ : G) (h : HasPairwiseSiegelProperty ((fun γ ↦ c₂⁻¹ * γ * c₁) '' Γ) S₁ S₂) :
    HasPairwiseSiegelProperty Γ ((c₁ * ·) '' S₁) ((c₂ * ·) '' S₂) := by
  have hinj : Function.Injective (fun γ : G ↦ c₂⁻¹ * γ * c₁) :=
    fun _ _ hxy ↦ mul_left_cancel (mul_right_cancel hxy)
  refine Set.Finite.of_finite_image (f := fun γ ↦ c₂⁻¹ * γ * c₁) (h.subset ?_) hinj.injOn
  rintro _ ⟨γ, ⟨hγ, _, ⟨s₁, hs₁, rfl⟩, _, ⟨s₂, hs₂, rfl⟩, heq⟩, rfl⟩
  dsimp only at heq
  exact ⟨⟨γ, hγ, rfl⟩, s₁, hs₁, s₂, hs₂, by rw [mul_assoc, mul_assoc, heq, inv_mul_cancel_left]⟩

/-- Finite union stability of `HasSiegelProperty`. -/
theorem hasSiegelProperty_biUnion {G ι : Type*} [Mul G] {Γ : Set G} (F : Finset ι)
    (S : ι → Set G) (hpair : ∀ i ∈ F, ∀ j ∈ F, HasPairwiseSiegelProperty Γ (S i) (S j)) :
    HasSiegelProperty Γ (⋃ i ∈ F, S i) := by
  refine (F.finite_toSet.biUnion fun i hi ↦
    F.finite_toSet.biUnion fun j hj ↦ hpair i hi j hj).subset ?_
  rintro γ ⟨hγ, s₁, hs₁, s₂, hs₂, heq⟩
  simp only [Set.mem_iUnion, exists_prop] at hs₁ hs₂ ⊢
  rcases hs₁ with ⟨i, hi, hsi⟩; rcases hs₂ with ⟨j, hj, hsj⟩
  exact ⟨i, hi, j, hj, hγ, s₁, hsi, s₂, hsj, heq⟩

/-- Finite-target embedding criterion for `HasSiegelProperty`. -/
theorem hasSiegelProperty_of_injOn_finite_target {G β : Type*} [Mul G] {Γ S : Set G}
    {f : G → β} {B : Set β} (hB : B.Finite) (hinj : Set.InjOn f Γ)
    (hbound : ∀ γ ∈ Γ, (∃ s₁ ∈ S, ∃ s₂ ∈ S, γ * s₁ = s₂) → f γ ∈ B) :
    HasSiegelProperty Γ S := by
  refine Set.Finite.of_finite_image (f := f) (hB.subset ?_) (hinj.mono fun _ h ↦ h.1)
  rintro _ ⟨γ, ⟨hγ, hover⟩, rfl⟩; exact hbound γ hγ hover

/-! ### 3. Jacobi Decomposition and Minkowski–Siegel Reduction of Positive-Definite Matrices -/

/-- A real `n × n` matrix is unit upper triangular if `U i i = 1` and `U i j = 0` for `j < i`. -/
@[expose] def IsUnitUpperTriangular {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i : Fin n, U i i = 1) ∧ (∀ i j : Fin n, j < i → U i j = 0)

/-- The identity matrix is unit upper triangular. -/
@[simp] theorem isUnitUpperTriangular_one {n : ℕ} :
    IsUnitUpperTriangular (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨fun i ↦ by simp, fun i j hji ↦ by simp [ne_of_gt hji]⟩

/-- Every unit upper-triangular matrix has determinant `1`. -/
theorem det_eq_one_of_isUnitUpperTriangular {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsUnitUpperTriangular U) : U.det = 1 :=
  (Matrix.det_of_isUpperTriangular fun i j h ↦ hU.2 i j h).trans
    (Finset.prod_eq_one fun i _ ↦ hU.1 i)

/-- Positivity predicate for diagonal entries `d : Fin n → ℝ`. -/
@[expose] def PosDiag {n : ℕ} (d : Fin n → ℝ) : Prop := ∀ i : Fin n, 0 < d i

/-- The Jacobi/Cholesky symmetric matrix `Uᵀ * diag(d) * U`. -/
@[expose] def jacobiMatrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Uᵀ * Matrix.diagonal d * U

/-- Entrywise expansion of `jacobiMatrix U d`. -/
theorem jacobiMatrix_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (i j : Fin n) :
    jacobiMatrix U d i j = ∑ k : Fin n, U k i * d k * U k j := by
  simp [jacobiMatrix, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]

/-- `jacobiMatrix U d` is positive definite whenever `U` is unit upper triangular and `d > 0`. -/
theorem jacobiMatrix_posDef {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : IsUnitUpperTriangular U) (hd : PosDiag d) : (jacobiMatrix U d).PosDef := by
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, det_eq_one_of_isUnitUpperTriangular hU]; exact isUnit_one
  simpa only [jacobiMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal hd).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr hU_unit)

/-- Exact determinant formula `det (Uᵀ * diag(d) * U) = ∏ i, d i`. -/
theorem det_jacobiMatrix {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : IsUnitUpperTriangular U) : (jacobiMatrix U d).det = ∏ i : Fin n, d i := by
  simp [jacobiMatrix, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    det_eq_one_of_isUnitUpperTriangular hU]

/-- Diagonal entry expansion `(Uᵀ diag(d) U)_{i, i} = d i + ∑ k < i, d k * U_{k, i}^2`. -/
theorem jacobiMatrix_diag_eq_sum {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : IsUnitUpperTriangular U) (i : Fin n) :
    jacobiMatrix U d i i = d i + ∑ k ∈ Finset.univ.filter (· < i), d k * (U k i) ^ 2 := by
  rw [jacobiMatrix_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hU.1 i,
    show 1 * d i * 1 = d i by ring]
  congr 1
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (· < i)) (s₂ := Finset.univ.erase i)
      (fun k hk ↦ Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hk).2, Finset.mem_univ k⟩)
      (fun k hk hnk ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnk
        rw [hU.2 k i (lt_of_le_of_ne hnk hk.symm)]; ring)]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Existence of the Jacobi/Cholesky decomposition `Y = Uᵀ diag(d) U` for every real positive
definite `n × n` matrix `Y`, proved by Schur-complement induction on `n`. -/
theorem exists_jacobi_decomposition :
    ∀ {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}, Y.PosDef →
      ∃ U d, IsUnitUpperTriangular U ∧ PosDiag d ∧ Y = jacobiMatrix U d
  | 0, Y, _ =>
    ⟨1, fun i ↦ Fin.elim0 i, isUnitUpperTriangular_one, fun i ↦ Fin.elim0 i,
      Matrix.ext fun i ↦ Fin.elim0 i⟩
  | n + 1, Y, hY => by
    have hYsymm : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hY.isHermitian
    have hy0_pos : 0 < Y 0 0 := hY.diag_pos
    let y0 : ℝ := Y 0 0; let v : Fin n → ℝ := fun j ↦ Y 0 j.succ
    let u0 : Fin n → ℝ := fun j ↦ v j / y0
    have hv_eq : ∀ j : Fin n, y0 * u0 j = v j := fun j ↦ mul_div_cancel₀ (v j) hy0_pos.ne'
    have hY_row : ∀ j : Fin n, Y j.succ 0 = v j := fun j ↦ by
      simpa [v, Matrix.transpose_apply] using congrFun (congrFun hYsymm.eq 0) j.succ
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ Y i.succ j.succ - y0 * u0 i * u0 j
    have hS_symm : S.IsSymm := Matrix.ext fun i j ↦ by
      have h1 : Y j.succ i.succ = Y i.succ j.succ := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hYsymm.eq i.succ) j.succ
      simp only [Matrix.transpose_apply, S, Matrix.of_apply, h1]; ring
    have hS_posDef : S.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr hS_symm) fun w hw ↦ ?_
      let s0 : ℝ := ∑ k : Fin n, u0 k * w k; let x : Fin (n + 1) → ℝ := Fin.cons (-s0) w
      have hxpos : 0 < x ⬝ᵥ (Y *ᵥ x) := by
        simpa using hY.dotProduct_mulVec_pos fun hx0 ↦
          hw (funext fun j ↦ by simpa [x] using congrFun hx0 j.succ)
      have hvw : ∑ j : Fin n, v j * w j = y0 * s0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← hv_eq j]; ring
      have hquad : x ⬝ᵥ (Y *ᵥ x) = w ⬝ᵥ (S *ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ]
        have hrow0 : Y 0 0 * (-s0) + ∑ k : Fin n, Y 0 k.succ * w k = 0 := by
          change y0 * (-s0) + ∑ k : Fin n, v k * w k = 0; rw [hvw]; ring
        have htail :
            ∑ j : Fin n, w j * (Y j.succ 0 * (-s0) + ∑ k : Fin n, Y j.succ k.succ * w k) =
              -(y0 * s0 * s0) + ∑ j : Fin n, ∑ k : Fin n, w j * (Y j.succ k.succ * w k) := by
          simp_rw [hY_row, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          rw [show ∑ j : Fin n, w j * (v j * (-s0)) = (∑ j : Fin n, v j * w j) * (-s0) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hvw]; ring
        have hS_eval : ∑ j : Fin n, w j * ∑ k : Fin n, S j k * w k =
            (∑ j : Fin n, ∑ k : Fin n, w j * (Y j.succ k.succ * w k)) - y0 * s0 * s0 := by
          simp only [S, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
          congr 1; change ∑ j : Fin n, ∑ k : Fin n, w j * (y0 * u0 j * u0 k * w k) =
            y0 * (∑ j : Fin n, u0 j * w j) * (∑ k : Fin n, u0 k * w k)
          rw [show y0 * (∑ j : Fin n, u0 j * w j) = ∑ j : Fin n, y0 * (u0 j * w j) from
            Finset.mul_sum _ _ _, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hrow0, mul_zero, zero_add, htail, hS_eval]; ring
      simpa only [star_trivial] using hquad ▸ hxpos
    obtain ⟨U', d', hU', hd', hS_eq⟩ := exists_jacobi_decomposition hS_posDef
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 u0 j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U' i' j') j) i
    refine ⟨U, Fin.cons y0 d',
      ⟨fun i ↦ Fin.cases (by simp [U]) (fun i' ↦ by simpa [U] using hU'.1 i') i, fun i j ↦
        Fin.cases (fun h ↦ (Fin.not_lt_zero j h).elim) (fun i' ↦ Fin.cases (fun _ ↦ by simp [U])
          (fun j' hji' ↦ by simpa [U] using hU'.2 i' j' (Fin.succ_lt_succ_iff.mp hji')) j) i⟩,
      fun i ↦ Fin.cases hy0_pos hd' i, Matrix.ext fun i j ↦ ?_⟩
    rw [jacobiMatrix_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [U, y0]
    · simp only [U, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ, Matrix.of_apply,
        zero_mul, Finset.sum_const_zero, add_zero, one_mul]; exact (hv_eq j').symm
    · simp only [U, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ, Matrix.of_apply,
        mul_zero, Finset.sum_const_zero, add_zero, mul_one]; rw [hY_row i', ← hv_eq i']; ring
    · have hSij := congrFun (congrFun hS_eq i') j'
      rw [jacobiMatrix_apply] at hSij; simp only [S, Matrix.of_apply] at hSij
      simp only [U, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ, Matrix.of_apply]
      linarith

/-- Siegel reduction predicate on positive-definite `n × n` real matrices (Borel 1969, §1.3). -/
@[expose] def IsSiegelReducedPosDef {n : ℕ} (t u : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ U d, IsUnitUpperTriangular U ∧ PosDiag d ∧ Y = jacobiMatrix U d ∧
    (∀ i j : Fin n, i < j → |U i j| ≤ u) ∧
    (∀ (i : Fin n) (h : i.1 + 1 < n), d i ≤ t * d ⟨i.1 + 1, h⟩)

/-- Every Siegel-reduced matrix is positive definite. -/
theorem IsSiegelReducedPosDef.posDef {n : ℕ} {t u : ℝ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : IsSiegelReducedPosDef t u Y) : Y.PosDef :=
  let ⟨_, _, hU, hd, h, _, _⟩ := hY; h ▸ jacobiMatrix_posDef hU hd

/-- Iterated diagonal ratio bound: `d i ≤ t ^ (j - i) * d j` for `i ≤ j`. -/
theorem diag_le_pow_mul_of_adjacent {n : ℕ} {d : Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hstep : ∀ (i : Fin n) (h : i.1 + 1 < n), d i ≤ t * d ⟨i.1 + 1, h⟩)
    {i j : Fin n} (hij : i ≤ j) : d i ≤ t ^ (j.1 - i.1) * d j := by
  have haux : ∀ k : ℕ, ∀ (j : Fin n), j.1 = i.1 + k → d i ≤ t ^ k * d j := fun k ↦ by
    induction k with
    | zero => intro j hj; have hij' : i = j := Fin.ext (by omega); subst hij'; simp
    | succ k ih =>
      intro j hj
      have hlt : i.1 + k < n := by omega
      have hlt1 : i.1 + k + 1 < n := by omega
      have h2 : d ⟨i.1 + k, hlt⟩ ≤ t * d j := by
        simpa [show (⟨i.1 + k + 1, hlt1⟩ : Fin n) = j from Fin.ext hj.symm] using
          hstep ⟨i.1 + k, hlt⟩ hlt1
      calc d i ≤ t ^ k * d ⟨i.1 + k, hlt⟩ := ih ⟨i.1 + k, hlt⟩ rfl
        _ ≤ t ^ k * (t * d j) := mul_le_mul_of_nonneg_left h2 (pow_nonneg ht k)
        _ = t ^ (k + 1) * d j := by rw [pow_succ]; ring
  exact haux (j.1 - i.1) j (by have : i.1 ≤ j.1 := hij; omega)

/-- Lower bound `d i ≤ (Uᵀ diag(d) U)_{i, i}`. -/
theorem jacobi_diag_le_matrix_diag {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : IsUnitUpperTriangular U) (hd : PosDiag d) (i : Fin n) : d i ≤ jacobiMatrix U d i i := by
  rw [jacobiMatrix_diag_eq_sum hU i]; linarith [Finset.sum_nonneg
    fun k (_ : k ∈ Finset.univ.filter (· < i)) ↦ mul_nonneg (hd k).le (sq_nonneg (U k i))]

/-- Upper diagonal comparison `(Uᵀ diag(d) U)_{i, i} ≤ (1 + i * u^2 * t^i) * d i`. -/
theorem matrix_diag_le_jacobi_diag {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    {t u : ℝ} (ht : 1 ≤ t) (hU : IsUnitUpperTriangular U) (hd : PosDiag d)
    (hUb : ∀ i j : Fin n, i < j → |U i j| ≤ u)
    (hdb : ∀ (i : Fin n) (h : i.1 + 1 < n), d i ≤ t * d ⟨i.1 + 1, h⟩) (i : Fin n) :
    jacobiMatrix U d i i ≤ (1 + (i.1 : ℝ) * u ^ 2 * t ^ i.1) * d i := by
  rw [jacobiMatrix_diag_eq_sum hU i]
  have hcard : (Finset.univ.filter (fun k : Fin n ↦ k < i)).card ≤ i.1 := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective, ← Finset.card_range i.1]
    exact Finset.card_le_card fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
  have ht0 : 0 ≤ t := by linarith
  have hsum : ∑ k ∈ Finset.univ.filter (· < i), d k * (U k i) ^ 2 ≤
      ((Finset.univ.filter (fun k : Fin n ↦ k < i)).card : ℝ) * (t ^ i.1 * u ^ 2 * d i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hki : k < i := (Finset.mem_filter.mp hk).2
    have hdk := (diag_le_pow_mul_of_adjacent ht0 hdb hki.le).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (Nat.sub_le i.1 k.1)) (hd i).le)
    have hsq : (U k i) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs (U k i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hUb k i hki) 2
    linarith [mul_le_mul hdk hsq (sq_nonneg _) (mul_nonneg (pow_nonneg ht0 _) (hd i).le)]
  have hcardR : ((Finset.univ.filter (fun k : Fin n ↦ k < i)).card : ℝ) ≤ (i.1 : ℝ) := by
    exact_mod_cast hcard
  have hsum2 := hsum.trans (mul_le_mul_of_nonneg_right hcardR
    (mul_nonneg (mul_nonneg (pow_nonneg ht0 _) (sq_nonneg u)) (hd i).le))
  linarith [show (i.1 : ℝ) * (t ^ i.1 * u ^ 2 * d i) = (i.1 : ℝ) * u ^ 2 * t ^ i.1 * d i by ring]

/-- Explicit Hermite–Minkowski / Siegel determinant-diagonal constant
`∏ i : Fin n, (1 + i * u^2 * t^i)`. -/
@[expose] def siegelDiagDetConst (n : ℕ) (t u : ℝ) : ℝ :=
  ∏ i : Fin n, (1 + (i.1 : ℝ) * u ^ 2 * t ^ i.1)

/-- Hermite–Minkowski / Siegel determinant-diagonal inequality (Borel 1969, Prop. 1.7(i)):
`det Y ≤ ∏ i, Y i i ≤ siegelDiagDetConst n t u * det Y`. -/
theorem siegelReducedPosDef_prod_diag_bounds {n : ℕ} {t u : ℝ} (ht : 1 ≤ t)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : IsSiegelReducedPosDef t u Y) :
    Y.det ≤ (∏ i : Fin n, Y i i) ∧
      (∏ i : Fin n, Y i i) ≤ siegelDiagDetConst n t u * Y.det := by
  rcases hY with ⟨U, d, hU, hd, rfl, hUb, hdb⟩
  rw [det_jacobiMatrix hU, siegelDiagDetConst, ← Finset.prod_mul_distrib]
  exact ⟨Finset.prod_le_prod₀ (fun i _ ↦ (hd i).le) fun i _ ↦ jacobi_diag_le_matrix_diag hU hd i,
    Finset.prod_le_prod₀ (fun i _ ↦ (hd i).le.trans (jacobi_diag_le_matrix_diag hU hd i))
      fun i _ ↦ matrix_diag_le_jacobi_diag ht hU hd hUb hdb i⟩

/-- Minkowski (Lagrange–Gauss) reduction predicate for a `2 × 2` real positive-definite matrix. -/
@[expose] def IsMinkowskiReducedTwo (Y : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  Y.PosDef ∧ Y 0 0 ≤ Y 1 1 ∧ 2 * |Y 0 1| ≤ Y 0 0

/-- Every Minkowski-reduced `2 × 2` matrix is Siegel `(4/3, 1/2)`-reduced (Borel 1969, Thm. 1.4). -/
theorem isSiegelReducedPosDef_of_isMinkowskiReducedTwo {Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hY : IsMinkowskiReducedTwo Y) : IsSiegelReducedPosDef (4 / 3) (1 / 2) Y := by
  rcases hY with ⟨hpos, hdiag, hoff⟩
  have h10 : Y 1 0 = Y 0 1 := by
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hpos.isHermitian).eq 0) 1
  have ha : 0 < Y 0 0 := hpos.diag_pos
  let u01 : ℝ := Y 0 1 / Y 0 0; let d1 : ℝ := Y 1 1 - (Y 0 1) ^ 2 / Y 0 0
  have hu01_abs : |u01| ≤ 1 / 2 := by rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; linarith
  have hsq : (Y 0 1) ^ 2 ≤ (Y 0 0 / 2) ^ 2 := by
    rw [← sq_abs (Y 0 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have hd1_ge : (3 / 4 : ℝ) * Y 0 0 ≤ d1 := by
    have : (Y 0 1) ^ 2 / Y 0 0 ≤ Y 0 0 / 4 := by rw [div_le_iff₀ ha]; nlinarith
    dsimp only [d1]; linarith
  refine ⟨!![1, u01; 0, 1], ![Y 0 0, d1],
    ⟨fun i ↦ by fin_cases i <;> simp, fun i j hji ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩,
    fun i ↦ by fin_cases i <;> simp [ha, show 0 < d1 by linarith], ?_,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i hi ↦ by have : i = 0 := Fin.ext (by omega); subst this; change Y 0 0 ≤ (4/3)*d1; linarith⟩
  ext i j; rw [jacobiMatrix_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [u01, d1, h10] <;> field_simp [ha.ne']; ring

/-- Complete Lagrange–Gauss / Minkowski reduction for `2 × 2` real positive-definite matrices:
every positive-definite `Y` is `SL(2, ℤ)`-equivalent to a Minkowski-reduced matrix. -/
theorem exists_sl2Z_minkowskiReducedTwo {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.PosDef) :
    ∃ g : SL(2, ℤ),
      IsMinkowskiReducedTwo (((g : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)ᵀ * Y *
        ((g : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)) := by
  have h10 : Y 1 0 = Y 0 1 := by
    have hsymm := Matrix.isHermitian_iff_isSymm.mp hY.isHermitian
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm.eq 0) 1
  have ha : 0 < Y 0 0 := hY.diag_pos; have hdet_pos : 0 < Y.det := hY.det_pos
  have hsq_sqrt : Real.sqrt Y.det ^ 2 = Y 0 0 * Y 1 1 - Y 0 1 ^ 2 := by
    rw [Real.sq_sqrt hdet_pos.le, Matrix.det_fin_two, h10]; ring
  let τY : ℍ := ⟨⟨-Y 0 1 / Y 0 0, Real.sqrt Y.det / Y 0 0⟩,
    div_pos (Real.sqrt_pos.mpr hdet_pos) ha⟩
  obtain ⟨h, hh⟩ := ModularGroup.exists_smul_mem_fd τY
  let g : SL(2, ℤ) := h⁻¹; refine ⟨g, ?_⟩
  let G : Matrix (Fin 2) (Fin 2) ℝ := (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  have hG_det : G.det = 1 := by
    change ((Int.castRingHom ℝ).mapMatrix (g : Matrix (Fin 2) (Fin 2) ℤ)).det = 1
    rw [← RingHom.map_det, g.prop, map_one]
  have hGt_pos : (Gᵀ * Y * G).PosDef := by
    rw [show Gᵀ = Gᴴ by rw [Matrix.conjTranspose_eq_transpose_of_trivial]]
    exact hY.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det G).mpr (by rw [hG_det]; exact isUnit_one)))
  let p : ℝ := (g 0 0 : ℝ); let q : ℝ := (g 0 1 : ℝ)
  let r : ℝ := (g 1 0 : ℝ); let s : ℝ := (g 1 1 : ℝ)
  have hh_expl : (h : Matrix (Fin 2) (Fin 2) ℤ) = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
    simpa [g] using congrArg Subtype.val (Matrix.SpecialLinearGroup.SL2_inv_expl g)
  have hY' : (Gᵀ * Y * G) 0 0 = Y 0 0 * p ^ 2 + 2 * Y 0 1 * p * r + Y 1 1 * r ^ 2 ∧
      (Gᵀ * Y * G) 1 1 = Y 0 0 * q ^ 2 + 2 * Y 0 1 * q * s + Y 1 1 * s ^ 2 ∧
      (Gᵀ * Y * G) 0 1 = Y 0 0 * p * q + Y 0 1 * (p * s + q * r) + Y 1 1 * r * s := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [G, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Fin.sum_univ_two, h10, eq_intCast, p, q, r, s] <;> ring
  let numC : ℂ := (s : ℂ) * (τY : ℂ) + ((-q : ℝ) : ℂ)
  let denC : ℂ := ((-r : ℝ) : ℂ) * (τY : ℂ) + (p : ℂ)
  have hhz : ((h • τY : ℍ) : ℂ) = numC / denC := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [numC, denC, p, q, r, s, congrFun (congrFun hh_expl 0) 0, congrFun (congrFun hh_expl 0) 1,
      congrFun (congrFun hh_expl 1) 0, congrFun (congrFun hh_expl 1) 1]
  have hden_normSq : Complex.normSq denC = (Gᵀ * Y * G) 0 0 / Y 0 0 := by
    simp only [denC, τY, Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
    rw [hY'.1]; field_simp [ha.ne']; linear_combination r ^ 2 * hsq_sqrt
  have hnum_normSq : Complex.normSq numC = (Gᵀ * Y * G) 1 1 / Y 0 0 := by
    simp only [numC, τY, Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
    rw [hY'.2.1]; field_simp [ha.ne']; linear_combination s ^ 2 * hsq_sqrt
  have hre_num_den : (numC * starRingEnd ℂ denC).re = -(Gᵀ * Y * G) 0 1 / Y 0 0 := by
    simp only [numC, denC, τY, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero]
    rw [hY'.2.2]; field_simp [ha.ne']; linear_combination -(s * r) * hsq_sqrt
  have hY'00_pos : 0 < (Gᵀ * Y * G) 0 0 := hGt_pos.diag_pos
  have hnorm_ge : 1 ≤ Complex.normSq (numC / denC) := hhz ▸ hh.1
  have hre_le : |(numC / denC).re| ≤ 1 / 2 := hhz ▸ hh.2
  refine ⟨hGt_pos, ?_, ?_⟩
  · rwa [map_div₀, hnum_normSq, hden_normSq, div_div_div_cancel_right₀ ha.ne',
      one_le_div hY'00_pos] at hnorm_ge
  · rw [show (numC / denC).re = (numC * starRingEnd ℂ denC).re / Complex.normSq denC by
        rw [Complex.div_re]; simp [Complex.normSq_apply]; ring,
      hre_num_den, hden_normSq, div_div_div_cancel_right₀ ha.ne', abs_div, abs_neg,
      abs_of_pos hY'00_pos, div_le_iff₀ hY'00_pos] at hre_le
    change 2 * |(Gᵀ * Y * G) 0 1| ≤ (Gᵀ * Y * G) 0 0; linarith

/-- Every `2 × 2` real positive-definite matrix is `SL(2, ℤ)`-equivalent to a Siegel
`(4/3, 1/2)`-reduced matrix. -/
theorem exists_sl2Z_siegelReducedPosDef {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.PosDef) :
    ∃ g : SL(2, ℤ), IsSiegelReducedPosDef (4 / 3) (1 / 2)
      (((g : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)ᵀ * Y *
        ((g : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)) :=
  let ⟨g, hg⟩ := exists_sl2Z_minkowskiReducedTwo hY
  ⟨g, isSiegelReducedPosDef_of_isMinkowskiReducedTwo hg⟩

/-! ### 4. Symplectic Action on the Siegel Upper Half-Space and Higher-Genus Siegel Domains -/

/-- Upper-left `g × g` block `A` of a `2g × 2g` matrix. -/
@[expose] def spBlockA {g : ℕ} {R : Type*} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    Matrix (Fin g) (Fin g) R := M.toBlocks₁₁

/-- Upper-right `g × g` block `B` of a `2g × 2g` matrix. -/
@[expose] def spBlockB {g : ℕ} {R : Type*} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    Matrix (Fin g) (Fin g) R := M.toBlocks₁₂

/-- Lower-left `g × g` block `C` of a `2g × 2g` matrix. -/
@[expose] def spBlockC {g : ℕ} {R : Type*} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    Matrix (Fin g) (Fin g) R := M.toBlocks₂₁

/-- Lower-right `g × g` block `D` of a `2g × 2g` matrix. -/
@[expose] def spBlockD {g : ℕ} {R : Type*} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    Matrix (Fin g) (Fin g) R := M.toBlocks₂₂

/-- Block symplectic identities: `A Bᵀ = B Aᵀ`, `C Dᵀ = D Cᵀ`, and `A Dᵀ - B Cᵀ = 1`. -/
theorem symplectic_block_identities {g : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R}
    (hM : M ∈ Matrix.symplecticGroup (Fin g) R) :
    spBlockA M * (spBlockB M)ᵀ = spBlockB M * (spBlockA M)ᵀ ∧
    spBlockC M * (spBlockD M)ᵀ = spBlockD M * (spBlockC M)ᵀ ∧
    spBlockA M * (spBlockD M)ᵀ - spBlockB M * (spBlockC M)ᵀ = 1 := by
  have hMJ : M * Matrix.J (Fin g) R * Mᵀ = Matrix.J (Fin g) R := SymplecticGroup.mem_iff.mp hM
  rw [← Matrix.fromBlocks_toBlocks M, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hMJ
  simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, zero_add, add_zero,
    Matrix.neg_mul] at hMJ
  have h11 := congrArg Matrix.toBlocks₁₁ hMJ; have h12 := congrArg Matrix.toBlocks₁₂ hMJ
  have h22 := congrArg Matrix.toBlocks₂₂ hMJ
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₂] at h11 h12 h22
  refine ⟨(sub_eq_zero.mp (by simpa [spBlockA, spBlockB, sub_eq_add_neg, add_comm] using h11)).symm,
    (sub_eq_zero.mp (by simpa [spBlockC, spBlockD, sub_eq_add_neg, add_comm] using h22)).symm, ?_⟩
  simpa [spBlockA, spBlockB, spBlockC, spBlockD, sub_eq_add_neg, add_comm] using
    congrArg Neg.neg h12

/-- Transpose symplectic block identities: `Aᵀ C = Cᵀ A`, `Bᵀ D = Dᵀ B`, `Aᵀ D - Cᵀ B = 1`. -/
theorem symplectic_transpose_block_identities {g : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R}
    (hM : M ∈ Matrix.symplecticGroup (Fin g) R) :
    (spBlockA M)ᵀ * spBlockC M = (spBlockC M)ᵀ * spBlockA M ∧
    (spBlockB M)ᵀ * spBlockD M = (spBlockD M)ᵀ * spBlockB M ∧
    (spBlockA M)ᵀ * spBlockD M - (spBlockC M)ᵀ * spBlockB M = 1 := by
  obtain ⟨h1, h2, h3⟩ := symplectic_block_identities (SymplecticGroup.transpose_mem hM)
  simpa [spBlockA, spBlockB, spBlockC, spBlockD, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.toBlocks₂₂] using And.intro h1 (And.intro h2 h3)

/-- Unipotent Siegel parabolic element `fromBlocks 1 B 0 1`. -/
@[expose] def siegelUnipotent {g : ℕ} (B : Matrix (Fin g) (Fin g) ℝ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ := Matrix.fromBlocks 1 B 0 1

/-- If `B` is symmetric, then `siegelUnipotent B ∈ symplecticGroup (Fin g) ℝ`. -/
theorem siegelUnipotent_mem_symplecticGroup {g : ℕ} {B : Matrix (Fin g) (Fin g) ℝ}
    (hB : B.IsSymm) : siegelUnipotent B ∈ Matrix.symplecticGroup (Fin g) ℝ := by
  rw [SymplecticGroup.mem_iff, siegelUnipotent, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [hB.eq]

/-- Levi Siegel parabolic element `fromBlocks A 0 0 (Aᵀ)⁻¹` for `A : GL (Fin g) ℝ`. -/
@[expose] noncomputable def siegelLevi {g : ℕ} (A : Matrix.GeneralLinearGroup (Fin g) ℝ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ :=
  Matrix.fromBlocks (A : Matrix (Fin g) (Fin g) ℝ) 0 0 ((A : Matrix (Fin g) (Fin g) ℝ)ᵀ)⁻¹

/-- Every `siegelLevi A` lies in `symplecticGroup (Fin g) ℝ`. -/
theorem siegelLevi_mem_symplecticGroup {g : ℕ} (A : Matrix.GeneralLinearGroup (Fin g) ℝ) :
    siegelLevi A ∈ Matrix.symplecticGroup (Fin g) ℝ := by
  rw [SymplecticGroup.mem_iff, siegelLevi, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have hdetA := (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  have hinvT : (A.valᵀ)⁻¹ᵀ = A.val⁻¹ := by
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  have hinv2 : (A.valᵀ)⁻¹ * A.valᵀ = 1 :=
    Matrix.nonsing_inv_mul _ (by simpa [Matrix.det_transpose] using hdetA)
  simp [hinvT, Matrix.mul_nonsing_inv _ hdetA, hinv2]

/-- The complex automorphy factor `C * τ + D` for `M ∈ Sp(2g, ℝ)` and `τ ∈ 𝔖_g`. -/
@[expose] def spDenom {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) : Matrix (Fin g) (Fin g) ℂ :=
  (spBlockC M).map Complex.ofRealHom * τ.val + (spBlockD M).map Complex.ofRealHom

/-- For every `M ∈ Sp(2g, ℝ)` and `τ ∈ 𝔖_g`, `C * τ + D` is invertible (Siegel 1943, §1). -/
theorem isUnit_spDenom {g : ℕ} {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin g) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    IsUnit (spDenom M τ) := by
  obtain ⟨_, hCD, hADBC⟩ := symplectic_block_identities hM
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro z₁ z₂ hz; by_contra hne
  let z := z₁ - z₂; let Cc := (spBlockC M).map Complex.ofRealHom
  let Dc := (spBlockD M).map Complex.ofRealHom; let w := Ccᵀ *ᵥ z; let u := Dcᵀ *ᵥ z
  have hu_eq : u = -(τ.val *ᵥ w) := eq_neg_of_add_eq_zero_right (by
    have h1 : (spDenom M τ)ᵀ *ᵥ z = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
    rw [show (spDenom M τ)ᵀ = τ.val * Ccᵀ + Dcᵀ by
      simp only [spDenom, Cc, Dc, Matrix.transpose_add, Matrix.transpose_mul, τ.isSymm.eq],
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at h1; exact h1)
  have hw_zero : w = 0 := by
    by_contra hw_ne
    have hpos := τ.isSiegelUpperHalf.im_star_dotProduct_mulVec_pos hw_ne
    have hpair : star w ⬝ᵥ (τ.val *ᵥ w) = -(star z ⬝ᵥ ((Cc * Dcᵀ) *ᵥ z)) := by
      have hstarCc : (Ccᵀ)ᴴ = Cc := Matrix.ext fun _ _ ↦ by
        simp [Cc, Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [show τ.val *ᵥ w = -u by rw [hu_eq, neg_neg], dotProduct_neg]; congr 1
      change star (Ccᵀ *ᵥ z) ⬝ᵥ (Dcᵀ *ᵥ z) = star z ⬝ᵥ ((Cc * Dcᵀ) *ᵥ z)
      rw [Matrix.star_mulVec, hstarCc, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    let X : Matrix (Fin g) (Fin g) ℝ := spBlockC M * (spBlockD M)ᵀ
    have hXh : (X.map Complex.ofRealHom)ᴴ = X.map Complex.ofRealHom := Matrix.ext fun i j ↦ by
      have hXsymm : Xᵀ = X := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hCD.symm]
      simpa [Matrix.conjTranspose_apply, Complex.ofRealHom_eq_coe] using
        congrArg Complex.ofReal (congrFun (congrFun hXsymm i) j)
    have him_zero : (star z ⬝ᵥ ((Cc * Dcᵀ) *ᵥ z)).im = 0 := by
      rw [show Cc * Dcᵀ = X.map Complex.ofRealHom by
        simp [Cc, Dc, X, Matrix.map_mul, Matrix.transpose_map]]
      have hconj : star (star z ⬝ᵥ (X.map Complex.ofRealHom *ᵥ z)) =
          star z ⬝ᵥ (X.map Complex.ofRealHom *ᵥ z) := by
        rw [show star (star z ⬝ᵥ (X.map Complex.ofRealHom *ᵥ z)) =
            star (X.map Complex.ofRealHom *ᵥ z) ⬝ᵥ z by simp [dotProduct, mul_comm],
          Matrix.star_mulVec, hXh, Matrix.dotProduct_mulVec]
      have := congrArg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    rw [hpair, Complex.neg_im, him_zero, neg_zero] at hpos; exact lt_irrefl 0 hpos
  have hu_zero : u = 0 := by rw [hu_eq, hw_zero, Matrix.mulVec_zero, neg_zero]
  have h1 : (spBlockA M).map Complex.ofRealHom * Dcᵀ -
      (spBlockB M).map Complex.ofRealHom * Ccᵀ = 1 := by
    simpa [Cc, Dc, Matrix.map_sub, Matrix.map_mul, Matrix.transpose_map] using
      congrArg (Matrix.map · Complex.ofRealHom) hADBC
  exact sub_ne_zero.mpr hne (by
    change z = 0; rw [← Matrix.one_mulVec z, ← h1, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    change (spBlockA M).map Complex.ofRealHom *ᵥ u - (spBlockB M).map Complex.ofRealHom *ᵥ w = 0
    rw [hu_zero, hw_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_self])

/-- Raw fractional-linear formula `(A τ + B)(C τ + D)⁻¹` on `Matrix (Fin g) (Fin g) ℂ`. -/
@[expose] noncomputable def spActRaw {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) : Matrix (Fin g) (Fin g) ℂ :=
  ((spBlockA M).map Complex.ofRealHom * τ.val + (spBlockB M).map Complex.ofRealHom) *
    (spDenom M τ)⁻¹

/-- Symplectic action preserves `Matrix.IsSiegelUpperHalf` and transforms imaginary parts by
`Im(M • τ) = ((C τ + D)ᵀ)⁻¹ (Im τ) (C τ̄ + D)⁻¹`. -/
theorem isSiegelUpperHalf_spActRaw {g : ℕ} {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin g) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    (spActRaw M τ).IsSiegelUpperHalf ∧
      ((spActRaw M τ).map Complex.im).map Complex.ofRealHom =
        ((spDenom M τ)ᵀ)⁻¹ * (τ.im.map Complex.ofRealHom) *
          ((spDenom M τ).map (starRingEnd ℂ))⁻¹ := by
  obtain ⟨hAC, hBD, hADCB⟩ := symplectic_transpose_block_identities hM
  let Ac := (spBlockA M).map Complex.ofRealHom; let Bc := (spBlockB M).map Complex.ofRealHom
  let Cc := (spBlockC M).map Complex.ofRealHom; let Dc := (spBlockD M).map Complex.ofRealHom
  let N := Ac * τ.val + Bc; let Q := spDenom M τ
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp (isUnit_spDenom hM τ)
  have hQt_det : IsUnit Qᵀ.det := by simpa [Matrix.det_transpose] using hQ_det
  have hAcCc : Acᵀ * Cc = Ccᵀ * Ac := by
    simpa [Ac, Cc, Matrix.map_mul, Matrix.transpose_map] using
      congrArg (Matrix.map · Complex.ofRealHom) hAC
  have hBcDc : Bcᵀ * Dc = Dcᵀ * Bc := by
    simpa [Bc, Dc, Matrix.map_mul, Matrix.transpose_map] using
      congrArg (Matrix.map · Complex.ofRealHom) hBD
  have hAcDc : Acᵀ * Dc - Ccᵀ * Bc = 1 := by
    simpa [Ac, Bc, Cc, Dc, Matrix.map_sub, Matrix.map_mul, Matrix.transpose_map] using
      congrArg (Matrix.map · Complex.ofRealHom) hADCB
  have hAD : Acᵀ * Dc = 1 + Ccᵀ * Bc := eq_add_of_sub_eq hAcDc
  have hDA : Dcᵀ * Ac = 1 + Bcᵀ * Cc := eq_add_of_sub_eq (by
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using congrArg Matrix.transpose hAcDc)
  have hQT : Qᵀ = τ.val * Ccᵀ + Dcᵀ := by
    simp only [Q, spDenom, Cc, Dc, Matrix.transpose_add, Matrix.transpose_mul, τ.isSymm.eq]
  have hNT : Nᵀ = τ.val * Acᵀ + Bcᵀ := by
    simp only [N, Matrix.transpose_add, Matrix.transpose_mul, τ.isSymm.eq]
  have hpair_id : ∀ Z : Matrix (Fin g) (Fin g) ℂ,
      Nᵀ * (Cc * Z + Dc) - Qᵀ * (Ac * Z + Bc) = τ.val - Z := fun Z ↦ by
    have h1 : τ.val * (Acᵀ * (Cc * Z)) = τ.val * (Ccᵀ * (Ac * Z)) := by
      rw [← Matrix.mul_assoc Acᵀ, hAcCc, Matrix.mul_assoc]
    have h2 : τ.val * (Acᵀ * Dc) = τ.val + τ.val * (Ccᵀ * Bc) := by
      rw [hAD, Matrix.mul_add, Matrix.mul_one]
    have h3 : Dcᵀ * (Ac * Z) = Z + Bcᵀ * (Cc * Z) := by
      rw [← Matrix.mul_assoc Dcᵀ, hDA, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [hNT, hQT]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, h1, h2, h3, hBcDc]
    abel
  have hsymm : (N * Q⁻¹).IsSymm := by
    have hcomm : Qᵀ * N = Nᵀ * Q := (sub_eq_zero.mp (by
      simpa [N, Q, spDenom] using hpair_id τ.val)).symm
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      ← Matrix.mul_one (Qᵀ⁻¹ * Nᵀ), ← Matrix.mul_nonsing_inv Q hQ_det, ← Matrix.mul_assoc,
      Matrix.mul_assoc Qᵀ⁻¹, ← hcomm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Qᵀ hQt_det,
      Matrix.one_mul]
  let τbar := τ.val.map (starRingEnd ℂ); let Nbar := N.map (starRingEnd ℂ)
  let Qbar := Q.map (starRingEnd ℂ)
  have hQbar_det : IsUnit Qbar.det := by
    rw [show Qbar.det = starRingEnd ℂ Q.det by simpa [Qbar] using
      (RingHom.map_det (starRingEnd ℂ) Q).symm]; exact hQ_det.map (starRingEnd ℂ)
  have hNbar : Nbar = Ac * τbar + Bc := Matrix.ext fun _ _ ↦ by
    simp [Nbar, N, Ac, Bc, τbar, Matrix.mul_apply]
  have hQbar : Qbar = Cc * τbar + Dc := Matrix.ext fun _ _ ↦ by
    simp [Qbar, Q, spDenom, Cc, Dc, τbar, Matrix.mul_apply]
  have hQbar_inv : (Q⁻¹).map (starRingEnd ℂ) = Qbar⁻¹ :=
    (Matrix.inv_eq_right_inv (by
      rw [show Qbar * (Q⁻¹).map (starRingEnd ℂ) = (Q * Q⁻¹).map (starRingEnd ℂ) from
        Matrix.ext fun _ _ ↦ by simp [Qbar, Matrix.mul_apply], Matrix.mul_nonsing_inv Q hQ_det]
      exact Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _))).symm
  have hdiff_eq : (N * Q⁻¹) - (N * Q⁻¹).map (starRingEnd ℂ) = Qᵀ⁻¹ * (τ.val - τbar) * Qbar⁻¹ := by
    rw [Matrix.map_mul, hQbar_inv, ← hsymm.eq, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      show Qᵀ⁻¹ * Nᵀ = Qᵀ⁻¹ * (Nᵀ * Qbar) * Qbar⁻¹ by
        rw [Matrix.mul_assoc Qᵀ⁻¹, Matrix.mul_assoc Nᵀ, Matrix.mul_nonsing_inv Qbar hQbar_det,
          Matrix.mul_one],
      show Nbar * Qbar⁻¹ = Qᵀ⁻¹ * (Qᵀ * Nbar) * Qbar⁻¹ by
        rw [← Matrix.mul_assoc Qᵀ⁻¹ Qᵀ, Matrix.nonsing_inv_mul Qᵀ hQt_det, Matrix.one_mul],
      ← Matrix.sub_mul, ← Matrix.mul_sub, hQbar, hNbar, hpair_id τbar]
  have h2I_sub : ∀ Z : Matrix (Fin g) (Fin g) ℂ,
      Z - Z.map (starRingEnd ℂ) = (2 * Complex.I) • (Z.map Complex.im).map Complex.ofRealHom := by
    intro Z; ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofRealHom_eq_coe]; apply Complex.ext <;> simp; ring
  have him_eq : ((N * Q⁻¹).map Complex.im).map Complex.ofRealHom =
      Qᵀ⁻¹ * (τ.im.map Complex.ofRealHom) * Qbar⁻¹ := by
    have h1 := hdiff_eq; rw [h2I_sub (N * Q⁻¹), h2I_sub τ.val, ← τ.im_def] at h1
    exact smul_right_injective (Matrix (Fin g) (Fin g) ℂ) (show (2 : ℂ) * Complex.I ≠ 0 by simp)
      (by simpa only [Matrix.mul_smul, Matrix.smul_mul] using h1)
  have hpos_im : ((N * Q⁻¹).map Complex.im).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (hsymm.map Complex.im)) fun x hx ↦ ?_
    let xc : Fin g → ℂ := fun i ↦ (x i : ℂ); let v : Fin g → ℂ := Qbar⁻¹ *ᵥ xc
    have hv_ne : v ≠ 0 := fun hv0 ↦ hx (funext fun i ↦ by
      have h1 : Qbar *ᵥ v = xc := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Qbar hQbar_det, Matrix.one_mulVec]
      rw [hv0, Matrix.mulVec_zero] at h1; exact Complex.ofReal_injective (congrFun h1.symm i))
    have hquad_c : ((x ⬝ᵥ ((N * Q⁻¹).map Complex.im *ᵥ x) : ℝ) : ℂ) =
        star v ⬝ᵥ (τ.im.map Complex.ofRealHom *ᵥ v) := by
      have hQinv_h : (Qbar⁻¹)ᴴ = Qᵀ⁻¹ := by
        rw [← (Matrix.ext fun _ _ ↦ by simp [Qbar, Matrix.conjTranspose_apply,
          Matrix.transpose_apply] : Qbarᴴ = Qᵀ), Matrix.conjTranspose_nonsing_inv]
      rw [show ((x ⬝ᵥ ((N * Q⁻¹).map Complex.im *ᵥ x) : ℝ) : ℂ) =
          star xc ⬝ᵥ (((N * Q⁻¹).map Complex.im).map Complex.ofRealHom *ᵥ xc) by
        simp [xc, dotProduct, Matrix.mulVec, Complex.ofRealHom_eq_coe], him_eq, ← hQinv_h]
      simp only [v, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    have hquad_re : (star v ⬝ᵥ (τ.im.map Complex.ofRealHom *ᵥ v)).re =
        (fun i ↦ (v i).re) ⬝ᵥ (τ.im *ᵥ fun i ↦ (v i).re) +
          (fun i ↦ (v i).im) ⬝ᵥ (τ.im *ᵥ fun i ↦ (v i).im) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
        Complex.ofRealHom_eq_coe, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
    simp only [star_trivial]
    rw [show x ⬝ᵥ ((N * Q⁻¹).map Complex.im *ᵥ x) = _ by
      simpa [hquad_re] using congrArg Complex.re hquad_c]
    have hτim : τ.im.PosDef := τ.im_def.symm ▸ τ.posDef_im
    rcases (by by_contra! h; exact hv_ne (funext fun i ↦
        Complex.ext (congrFun h.1 i) (congrFun h.2 i)) :
        (fun i ↦ (v i).re) ≠ 0 ∨ (fun i ↦ (v i).im) ≠ 0) with hre_ne | him_ne
    · exact add_pos_of_pos_of_nonneg (hτim.dotProduct_mulVec_pos hre_ne)
        (hτim.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (hτim.posSemidef.dotProduct_mulVec_nonneg _)
        (hτim.dotProduct_mulVec_pos him_ne)
  exact ⟨Matrix.isSiegelUpperHalf_iff.mpr ⟨hsymm, hpos_im⟩, him_eq⟩

/-- Bundled symplectic fractional-linear action `M • τ = (A τ + B)(C τ + D)⁻¹`. -/
@[expose] noncomputable def spAct {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (hM : M ∈ Matrix.symplecticGroup (Fin g) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    Matrix.SiegelUpperHalfSpace (Fin g) :=
  Matrix.SiegelUpperHalfSpace.ofIsSiegelUpperHalf (isSiegelUpperHalf_spActRaw hM τ).1

/-- Underlying matrix of `spAct M hM τ`. -/
@[simp] theorem val_spAct {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (hM : M ∈ Matrix.symplecticGroup (Fin g) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    (spAct M hM τ).val = spActRaw M τ := Matrix.SiegelUpperHalfSpace.val_ofIsSiegelUpperHalf _

/-- Determinant transformation law `det (Im (M • τ)) = det (Im τ) / ‖det (C τ + D)‖ ^ 2`. -/
theorem det_im_spAct {g : ℕ} {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin g) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    (spAct M hM τ).im.det = τ.im.det / Complex.normSq (spDenom M τ).det := by
  have hdet_c := congrArg Matrix.det (isSiegelUpperHalf_spActRaw hM τ).2
  have hdet_lhs : (((spActRaw M τ).map Complex.im).map Complex.ofRealHom).det =
      ((spAct M hM τ).im.det : ℂ) := by
    rw [Matrix.SiegelUpperHalfSpace.im_def, val_spAct]
    exact (RingHom.map_det Complex.ofRealHom ((spActRaw M τ).map Complex.im)).symm
  have hdet_tau : (τ.im.map Complex.ofRealHom).det = (τ.im.det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom τ.im).symm
  rw [hdet_lhs, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
    Matrix.det_transpose, hdet_tau, show ((spDenom M τ).map (starRingEnd ℂ)).det =
      starRingEnd ℂ (spDenom M τ).det by
        simpa using (RingHom.map_det (starRingEnd ℂ) (spDenom M τ)).symm,
    Ring.inverse_eq_inv'] at hdet_c
  have hnsq : (spDenom M τ).det * starRingEnd ℂ (spDenom M τ).det =
      (Complex.normSq (spDenom M τ).det : ℂ) := by
    simpa [mul_comm] using Complex.mul_conj (spDenom M τ).det
  exact Complex.ofReal_injective (by
    rw [Complex.ofReal_div, hdet_c, div_eq_mul_inv, ← hnsq, mul_inv]; ring)

/-- Action of the identity matrix `1 ∈ Sp(2g, ℝ)` fixes every `τ ∈ 𝔖_g`. -/
@[simp] theorem spAct_one {g : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    spAct (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Submonoid.one_mem _) τ = τ := by
  ext i j; rw [val_spAct, spActRaw, spDenom, spBlockA, spBlockB, spBlockC, spBlockD,
    ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]; simp

/-- Action of the symplectic involution `J` recovers `SiegelUpperHalfSpace.weylInv`. -/
@[simp] theorem spAct_J {g : ℕ} (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    spAct (Matrix.J (Fin g) ℝ) (SymplecticGroup.J_mem (Fin g) ℝ) τ = τ.weylInv := by
  ext i j; have hneg1 : ((-1 : Matrix (Fin g) (Fin g) ℝ).map Complex.ofRealHom) = -1 := by
    ext r s; by_cases hrs : r = s <;> simp [hrs]
  simp [spActRaw, spDenom, Matrix.J, spBlockA, spBlockB, spBlockC, spBlockD,
    SiegelUpperHalfSpace.val_weylInv, hneg1]

/-- Action of `siegelUnipotent B` is real symmetric translation `τ ↦ τ + B`. -/
@[simp] theorem spAct_siegelUnipotent {g : ℕ} {B : Matrix (Fin g) (Fin g) ℝ} (hB : B.IsSymm)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    spAct (siegelUnipotent B) (siegelUnipotent_mem_symplecticGroup hB) τ = τ.vaddSymm B hB := by
  ext i j; simp [spActRaw, spDenom, siegelUnipotent, spBlockA, spBlockB, spBlockC, spBlockD]

/-- Automorphy factor of a unipotent Siegel parabolic element is the identity matrix. -/
@[simp] theorem spDenom_siegelUnipotent {g : ℕ} (B : Matrix (Fin g) (Fin g) ℝ)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) : spDenom (siegelUnipotent B) τ = 1 := by
  ext i j; simp [spDenom, siegelUnipotent, spBlockC, spBlockD]

/-- Automorphy factor of a Levi Siegel parabolic element is `(Aᵀ)⁻¹`. -/
@[simp] theorem spDenom_siegelLevi {g : ℕ} (A : Matrix.GeneralLinearGroup (Fin g) ℝ)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    spDenom (siegelLevi A) τ = (A.valᵀ)⁻¹.map Complex.ofRealHom := by
  ext i j; simp [spDenom, siegelLevi, spBlockC, spBlockD]

/-- Automorphy factor of a block matrix `fromBlocks A B C D` is `C τ + D`. -/
@[simp] theorem spDenom_fromBlocks {g : ℕ} (A B C D : Matrix (Fin g) (Fin g) ℝ)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    spDenom (Matrix.fromBlocks A B C D) τ =
      C.map Complex.ofRealHom * τ.val + D.map Complex.ofRealHom := by
  simp [spDenom, spBlockC, spBlockD]

/-- The inverse of a real symplectic matrix lies in `symplecticGroup (Fin g) ℝ`. -/
theorem inv_mem_symplecticGroup {g : ℕ} {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin g) ℝ) : M⁻¹ ∈ Matrix.symplecticGroup (Fin g) ℝ :=
  SymplecticGroup.coe_inv' ⟨M, hM⟩ ▸ (⟨M, hM⟩⁻¹ : Matrix.symplecticGroup (Fin g) ℝ).2

private theorem mapC_add {g : ℕ} (X Y : Matrix (Fin g) (Fin g) ℝ) :
    (X + Y).map Complex.ofRealHom = X.map Complex.ofRealHom + Y.map Complex.ofRealHom :=
  Matrix.ext fun _ _ ↦ by simp

private theorem mapC_mul {g : ℕ} (X Y : Matrix (Fin g) (Fin g) ℝ) :
    (X * Y).map Complex.ofRealHom = X.map Complex.ofRealHom * Y.map Complex.ofRealHom :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply]

/-- Action of `siegelLevi A` recovers `SiegelUpperHalfSpace.conjGL A`. -/
@[simp] theorem spAct_siegelLevi {g : ℕ} (A : Matrix.GeneralLinearGroup (Fin g) ℝ)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    spAct (siegelLevi A) (siegelLevi_mem_symplecticGroup A) τ = τ.conjGL A := by
  have hdetAt : IsUnit A.valᵀ.det := by
    simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  have hinv : ((A.valᵀ)⁻¹.map Complex.ofRealHom)⁻¹ = A.valᵀ.map Complex.ofRealHom :=
    Matrix.inv_eq_right_inv (by
      rw [← mapC_mul, Matrix.nonsing_inv_mul _ hdetAt]
      exact Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _))
  ext i j; rw [val_spAct, spActRaw, spDenom_siegelLevi, hinv]
  simp [siegelLevi, spBlockA, spBlockB, SiegelUpperHalfSpace.val_conjGL,
    show (⇑Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal from rfl]

private theorem spMul_fromBlocks {g : ℕ} (M₁ M₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) :
    M₁ * M₂ = Matrix.fromBlocks
      (spBlockA M₁ * spBlockA M₂ + spBlockB M₁ * spBlockC M₂)
      (spBlockA M₁ * spBlockB M₂ + spBlockB M₁ * spBlockD M₂)
      (spBlockC M₁ * spBlockA M₂ + spBlockD M₁ * spBlockC M₂)
      (spBlockC M₁ * spBlockB M₂ + spBlockD M₁ * spBlockD M₂) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M₁, ← Matrix.fromBlocks_toBlocks M₂,
    Matrix.fromBlocks_multiply]
  rfl

/-- Cocycle identity `spDenom (M₁ * M₂) τ = spDenom M₁ (spAct M₂ hM₂ τ) * spDenom M₂ τ`. -/
theorem spDenom_mul {g : ℕ} {M₁ M₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hM₂ : M₂ ∈ Matrix.symplecticGroup (Fin g) ℝ) (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    spDenom (M₁ * M₂) τ = spDenom M₁ (spAct M₂ hM₂ τ) * spDenom M₂ τ := by
  have hQ₂ := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_spDenom hM₂ τ)
  rw [spDenom, spDenom, val_spAct, spActRaw, spMul_fromBlocks M₁ M₂]
  simp only [spBlockC, spBlockD, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
    mapC_add, mapC_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hQ₂, Matrix.mul_one]
  change _ = _ + (spBlockD M₁).map Complex.ofRealHom *
    ((spBlockC M₂).map Complex.ofRealHom * τ.val + (spBlockD M₂).map Complex.ofRealHom)
  simp only [spBlockC, spBlockD, Matrix.mul_add]; abel

/-- Left-action associativity of `spAct` for `Sp(2g, ℝ)` on `𝔖_g`. -/
theorem spAct_mul {g : ℕ} {M₁ M₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hM₁ : M₁ ∈ Matrix.symplecticGroup (Fin g) ℝ) (hM₂ : M₂ ∈ Matrix.symplecticGroup (Fin g) ℝ)
    (τ : Matrix.SiegelUpperHalfSpace (Fin g)) :
    spAct (M₁ * M₂) (mul_mem hM₁ hM₂) τ = spAct M₁ hM₁ (spAct M₂ hM₂ τ) := by
  have hQ₂ := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_spDenom hM₂ τ)
  have hnum : (spBlockA (M₁ * M₂)).map Complex.ofRealHom * τ.val +
        (spBlockB (M₁ * M₂)).map Complex.ofRealHom =
      ((spBlockA M₁).map Complex.ofRealHom * (spAct M₂ hM₂ τ).val +
        (spBlockB M₁).map Complex.ofRealHom) * spDenom M₂ τ := by
    rw [spMul_fromBlocks M₁ M₂, val_spAct, spActRaw]
    simp only [spBlockA, spBlockB, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      mapC_add, mapC_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ₂, Matrix.mul_one]
    change _ = _ + (spBlockB M₁).map Complex.ofRealHom *
      ((spBlockC M₂).map Complex.ofRealHom * τ.val + (spBlockD M₂).map Complex.ofRealHom)
    simp only [spBlockB, Matrix.mul_add]; abel
  ext i j
  rw [val_spAct, spActRaw, val_spAct, spActRaw, hnum, spDenom_mul hM₂, Matrix.mul_inv_rev,
    Matrix.mul_assoc, ← Matrix.mul_assoc (spDenom M₂ τ), Matrix.mul_nonsing_inv _ hQ₂,
    Matrix.one_mul]

/-- Higher-genus Siegel reduction domain `𝔖_g(t, u, v) ⊆ 𝔖_g` (Siegel 1943, §5). -/
@[expose] def siegelUpperHalfDomain (g : ℕ) (t u v : ℝ) :
    Set (Matrix.SiegelUpperHalfSpace (Fin g)) :=
  {τ | (∀ i j : Fin g, |τ.re i j| ≤ u) ∧
    ∃ U d, IsUnitUpperTriangular U ∧ PosDiag d ∧ τ.im = jacobiMatrix U d ∧
      (∀ i j : Fin g, i < j → |U i j| ≤ u) ∧
      (∀ (i : Fin g) (h : i.1 + 1 < g), d i ≤ t * d ⟨i.1 + 1, h⟩) ∧
      (∀ h : 0 < g, v ≤ d ⟨0, h⟩)}

/-- Lower bound on `det (Im τ)` on `siegelUpperHalfDomain g t u v` (`0 < t`, `0 < v`). -/
theorem det_im_ge_of_mem_siegelUpperHalfDomain {g : ℕ} {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    {τ : Matrix.SiegelUpperHalfSpace (Fin g)} (hτ : τ ∈ siegelUpperHalfDomain g t u v) :
    v ^ g * t ^ (-(∑ i : Fin g, (i.1 : ℤ))) ≤ τ.im.det := by
  rcases hτ with ⟨_, U, d, hU, hd, him, _, hdb, hdv⟩; rw [him, det_jacobiMatrix hU]
  have hterm : ∀ i : Fin g, v * t ^ (-(i.1 : ℤ)) ≤ d i := fun i ↦ by
    have hg : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
    have h0i : (⟨0, hg⟩ : Fin g) ≤ i := Nat.zero_le i.1
    have hstep : d ⟨0, hg⟩ ≤ t ^ i.1 * d i := by
      simpa using diag_le_pow_mul_of_adjacent ht.le hdb h0i
    rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos ht i.1), mul_comm]
    exact (hdv hg).trans hstep
  have hprod_zpow : ∀ s : Finset (Fin g), ∏ i ∈ s, t ^ (-(i.1 : ℤ)) =
      t ^ (-(∑ i ∈ s, (i.1 : ℤ))) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih => rw [Finset.prod_cons, Finset.sum_cons, ih, neg_add, zpow_add₀ ht.ne']
  rw [show v ^ g * t ^ (-(∑ i : Fin g, (i.1 : ℤ))) = ∏ i : Fin g, (v * t ^ (-(i.1 : ℤ))) by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod_zpow]]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg hv.le (zpow_nonneg ht.le _)) fun i _ ↦ hterm i

/-! ### 5. `SL(2, ℝ)` Iwasawa Decomposition, Covering, and Full Siegel Property for `SL(2, ℤ)` -/

/-- Classical Siegel set `𝔖_{t, u} = {z ∈ ℍ | t ≤ Im z ∧ |Re z| ≤ u}`. -/
@[expose] def upperHalfSiegelSet (t u : ℝ) : Set ℍ := {z : ℍ | t ≤ z.im ∧ |z.re| ≤ u}

/-- Unipotent shear matrix `[[1, x], [0, 1]]` in `SL(2, ℝ)`. -/
@[expose] def sl2Unipotent (x : ℝ) : SL(2, ℝ) := ⟨!![1, x; 0, 1], by simp⟩

/-- Split torus diagonal matrix `[[√y, 0], [0, (√y)⁻¹]]` in `SL(2, ℝ)` for `y > 0`. -/
@[expose] noncomputable def sl2Torus (y : ℝ) : SL(2, ℝ) :=
  if hy : 0 < y then
    ⟨!![Real.sqrt y, 0; 0, (Real.sqrt y)⁻¹], by
      simp [Matrix.det_fin_two, (Real.sqrt_pos.mpr hy).ne']⟩
  else 1

/-- Explicit Iwasawa decomposition datum `N · A · K` on `SL(2, ℝ)` with simple root
`α(a(y)) = y⁻¹ = (a 1 1) ^ 2`. -/
@[expose] noncomputable def sl2IwasawaSplitting : IwasawaSplitting SL(2, ℝ) Unit where
  unipotent := Set.range sl2Unipotent
  torus := {a : SL(2, ℝ) | ∃ y > 0, a = sl2Torus y}
  maximalCompact := {k : SL(2, ℝ) | k • UpperHalfPlane.I = UpperHalfPlane.I}
  simpleRoot := fun _ a ↦ (a 1 1) ^ 2
  projN := fun g ↦ sl2Unipotent (g • UpperHalfPlane.I).re
  projA := fun g ↦ sl2Torus (g • UpperHalfPlane.I).im
  projK := fun g ↦ (sl2Torus (g • UpperHalfPlane.I).im)⁻¹ *
    (sl2Unipotent (g • UpperHalfPlane.I).re)⁻¹ * g

/-- Action of `sl2Unipotent x * sl2Torus y` (`y > 0`) on `I ∈ ℍ` yields `x + i y`. -/
theorem sl2Unipotent_mul_sl2Torus_smul_I (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ((sl2Unipotent x * sl2Torus y) • UpperHalfPlane.I : ℍ) = ⟨⟨x, y⟩, hy⟩ := by
  have hmul : ((sl2Unipotent x * sl2Torus y : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.sqrt y, x * (Real.sqrt y)⁻¹; 0, (Real.sqrt y)⁻¹] := by
    rw [Matrix.SpecialLinearGroup.coe_mul]; ext i j
    simp only [sl2Unipotent, sl2Torus, hy, ↓reduceDIte, Matrix.mul_fin_two]
    fin_cases i <;> fin_cases j <;> simp
  refine UpperHalfPlane.ext (by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, congrFun (congrFun hmul 0) 0,
      congrFun (congrFun hmul 0) 1, congrFun (congrFun hmul 1) 0, congrFun (congrFun hmul 1) 1,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, UpperHalfPlane.coe_I,
      Complex.ofReal_zero, zero_mul, zero_add]
    have hs' : (Real.sqrt y : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hy).ne'
    have hsq : (Real.sqrt y : ℂ) * (Real.sqrt y : ℂ) = (y : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hy.le
    rw [show ({ re := x, im := y } : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I by
      apply Complex.ext <;> simp]
    push_cast; field_simp [hs']; linear_combination Complex.I * hsq)

/-- Evaluating `sl2Unipotent` at `0` gives the identity matrix `1 ∈ SL(2, ℝ)`. -/
@[simp] theorem sl2Unipotent_zero : sl2Unipotent 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Unipotent]

/-- The simple root character of `sl2IwasawaSplitting` on `projA g` equals `(Im (g • I))⁻¹`. -/
@[simp] theorem sl2IwasawaSplitting_simpleRoot_projA (g : SL(2, ℝ)) (r : Unit) :
    sl2IwasawaSplitting.simpleRoot r (sl2IwasawaSplitting.projA g) = (g • UpperHalfPlane.I).im⁻¹ :=
  by have hy := (g • UpperHalfPlane.I).im_pos; simp [sl2IwasawaSplitting, sl2Torus, hy, inv_pow,
    Real.sq_sqrt hy.le]

/-- `sl2IwasawaSplitting` is a valid Iwasawa decomposition of `SL(2, ℝ)`. -/
theorem isIwasawaDecomposition_sl2 : IsIwasawaDecomposition sl2IwasawaSplitting := by
  refine ⟨fun g ↦ by simp [sl2IwasawaSplitting, mul_assoc], fun g ↦ ⟨⟨_, rfl⟩,
    ⟨_, (g • UpperHalfPlane.I).im_pos, rfl⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change ((sl2Torus (g • UpperHalfPlane.I).im)⁻¹ *
      (sl2Unipotent (g • UpperHalfPlane.I).re)⁻¹ * g) • UpperHalfPlane.I = UpperHalfPlane.I
    rw [← _root_.mul_inv_rev, mul_smul]
    have h1 : (sl2Unipotent (g • UpperHalfPlane.I).re * sl2Torus (g • UpperHalfPlane.I).im) •
        UpperHalfPlane.I = g • UpperHalfPlane.I := by
      rw [sl2Unipotent_mul_sl2Torus_smul_I _ (g • UpperHalfPlane.I).im_pos]
      exact UpperHalfPlane.ext (by simp [Complex.ext_iff])
    exact (congrArg _ h1.symm).trans (inv_smul_smul _ _)
  · rintro a ⟨y, hy, rfl⟩ _; have := Real.sqrt_pos.mpr hy
    simp only [sl2IwasawaSplitting, sl2Torus, hy, ↓reduceDIte, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]; positivity
  · rintro _ _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
    change ((sl2Torus y₁ * sl2Torus y₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 =
      ((sl2Torus y₁ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 *
        ((sl2Torus y₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2
    rw [Matrix.SpecialLinearGroup.coe_mul]; simp only [sl2Torus, hy₁, hy₂, ↓reduceDIte,
      Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      zero_add]; ring
  · exact ⟨⟨0, sl2Unipotent_zero⟩,
      ⟨1, zero_lt_one, by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Torus]⟩,
      by simp [sl2IwasawaSplitting]⟩
  · refine ⟨fun _ ⟨x₁, h₁⟩ _ ⟨x₂, h₂⟩ ↦ ⟨x₁ + x₂, by
      subst h₁ h₂; ext i j; rw [Matrix.SpecialLinearGroup.coe_mul]
      simp only [sl2Unipotent, Matrix.mul_fin_two]
      fin_cases i <;> fin_cases j <;> simp [add_comm]⟩,
      fun _ ⟨y₁, hy₁, h₁⟩ _ ⟨y₂, hy₂, h₂⟩ ↦ ⟨y₁ * y₂, mul_pos hy₁ hy₂, by
        subst h₁ h₂; ext i j; rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [sl2Torus, hy₁, hy₂, mul_pos hy₁ hy₂, ↓reduceDIte, Matrix.mul_fin_two]
        fin_cases i <;> fin_cases j <;> simp [Real.sqrt_mul hy₁.le, mul_comm]⟩,
      fun k₁ hk₁ k₂ hk₂ ↦ by change (k₁ * k₂) • UpperHalfPlane.I = _; rw [mul_smul, hk₂, hk₁]⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, hy, rfl⟩ k hk
    have hact : ((sl2Unipotent x * sl2Torus y * k) • UpperHalfPlane.I : ℍ) = ⟨⟨x, y⟩, hy⟩ := by
      rw [mul_smul, show k • UpperHalfPlane.I = UpperHalfPlane.I from hk,
        sl2Unipotent_mul_sl2Torus_smul_I x hy]
    refine ⟨by simp [sl2IwasawaSplitting, hact], by simp [sl2IwasawaSplitting, hact], ?_⟩
    simp only [sl2IwasawaSplitting, hact]; change (sl2Torus y)⁻¹ * (sl2Unipotent x)⁻¹ *
      (sl2Unipotent x * sl2Torus y * k) = k; group

/-- Orbit-projection bridge: the image of the abstract Iwasawa Siegel set on `SL(2, ℝ)` under
`g ↦ g • I` is precisely `upperHalfSiegelSet t u` (`0 < t`). -/
theorem image_siegelSet_sl2_eq_upperHalfSiegelSet {t u : ℝ} (ht : 0 < t) :
    (fun g : SL(2, ℝ) ↦ g • UpperHalfPlane.I) ''
      siegelSet sl2IwasawaSplitting (sl2Unipotent '' Set.Icc (-u) u) t⁻¹ =
        upperHalfSiegelSet t u := by
  ext z; constructor
  · rintro ⟨g, ⟨_, ⟨x, hx, rfl⟩, a, ⟨⟨y, hy, rfl⟩, ha⟩, k, hk, rfl⟩, rfl⟩
    have hact : ((sl2Unipotent x * sl2Torus y * k) • UpperHalfPlane.I : ℍ) = ⟨⟨x, y⟩, hy⟩ := by
      rw [mul_smul, show k • UpperHalfPlane.I = _ from hk, sl2Unipotent_mul_sl2Torus_smul_I x hy]
    have hay : y⁻¹ ≤ t⁻¹ := by
      simpa [sl2IwasawaSplitting, sl2Torus, hy, inv_pow, Real.sq_sqrt hy.le] using ha ()
    dsimp only; rw [hact]; exact ⟨(inv_le_inv₀ hy ht).mp hay, abs_le.mpr hx⟩
  · rintro ⟨hty, hxu⟩; have hy : 0 < z.im := lt_of_lt_of_le ht hty
    refine ⟨sl2Unipotent z.re * sl2Torus z.im * 1, ⟨sl2Unipotent z.re, ⟨z.re, abs_le.mp hxu, rfl⟩,
      sl2Torus z.im, ⟨⟨z.im, hy, rfl⟩, fun _ ↦ ?_⟩, 1, by simp [sl2IwasawaSplitting], rfl⟩, ?_⟩
    · simpa [sl2IwasawaSplitting, sl2Torus, hy, inv_pow, Real.sq_sqrt hy.le] using
        (inv_le_inv₀ hy ht).mpr hty
    · dsimp only; rw [mul_one, sl2Unipotent_mul_sl2Torus_smul_I z.re hy]
      exact UpperHalfPlane.ext (by simp [Complex.ext_iff])

/-- The classical modular fundamental domain lies in `upperHalfSiegelSet (√3 / 2) (1 / 2)`. -/
theorem fd_subset_upperHalfSiegelSet :
    ModularGroup.fd ⊆ upperHalfSiegelSet (Real.sqrt 3 / 2) (1 / 2) := fun z hz ↦ by
  refine ⟨?_, hz.2⟩
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  nlinarith [z.im_pos, Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Borel–Harish-Chandra covering for `SL(2, ℤ) \ ℍ`. -/
theorem exists_sl2Z_mem_upperHalfSiegelSet (z : ℍ) :
    ∃ γ : SL(2, ℤ), γ • z ∈ upperHalfSiegelSet (Real.sqrt 3 / 2) (1 / 2) :=
  let ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd z; ⟨γ, fd_subset_upperHalfSiegelSet hγ⟩

/-- Borel–Harish-Chandra covering for `SL(2, ℤ)` lifted to `SL(2, ℝ)` via `sl2IwasawaSplitting`. -/
theorem coversQuotientByFiniteSiegel_sl2Z :
    CoversQuotientByFiniteSiegel (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).range
      (siegelSet sl2IwasawaSplitting (sl2Unipotent '' Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
        (Real.sqrt 3 / 2)⁻¹) {1} := fun g ↦ by
  obtain ⟨γ, hγ⟩ := exists_sl2Z_mem_upperHalfSiegelSet (g • UpperHalfPlane.I)
  rw [← image_siegelSet_sl2_eq_upperHalfSiegelSet (by positivity)] at hγ
  rcases hγ with ⟨s, hs, hs_eq⟩; dsimp only at hs_eq
  let γR : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  have hact : (γR * g) • UpperHalfPlane.I = s • UpperHalfPlane.I := by
    rw [mul_smul, hs_eq]; exact UpperHalfPlane.ext (by
      simp only [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [γR])
  refine ⟨γR⁻¹, inv_mem ⟨γ, rfl⟩, 1, Finset.mem_singleton_self 1, s * (s⁻¹ * (γR * g)),
    siegelSet_mul_compact_mem isIwasawaDecomposition_sl2.2.2.2.2.2.1.2.2 hs
      (by change (s⁻¹ * (γR * g)) • UpperHalfPlane.I = _; rw [mul_smul, hact, inv_smul_smul]),
    by simp only [mul_one]; group⟩

/-- Auxiliary bottom-row bound for `γ ∈ SL(2, ℤ)` with `γ 1 0 ≠ 0` overlapping `𝔖_{t, u}`. -/
private theorem sl2Z_bottom_row_bounds {t u : ℝ} (ht : 0 < t) {γ : SL(2, ℤ)}
    (hc : γ 1 0 ≠ 0) {z : ℍ} (hz : z ∈ upperHalfSiegelSet t u)
    (hγz : γ • z ∈ upperHalfSiegelSet t u) :
    |(γ 1 0 : ℝ)| ≤ 1 / t ∧ |(γ 1 1 : ℝ)| ≤ (u + 1) / t := by
  have hc_ge_one : (1 : ℝ) ≤ |(γ 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  have hc_sq_ge : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
  have him_eq : (γ • z).im = z.im / Complex.normSq ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) := by
    simpa [ModularGroup.denom_apply] using ModularGroup.im_smul_eq_div_normSq γ z
  have hnsq_eq : Complex.normSq ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) =
      ((γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ)) ^ 2 + (γ 1 0 : ℝ) ^ 2 * z.im ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    change (((γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ)) * ((γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ)) +
      (γ 1 0 : ℝ) * z.im * ((γ 1 0 : ℝ) * z.im)) = _; ring
  have hnsq_pos : 0 < Complex.normSq ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) := by
    rw [hnsq_eq]; linarith [mul_pos (by linarith : (0 : ℝ) < (γ 1 0 : ℝ) ^ 2)
      (sq_pos_of_pos z.im_pos), sq_nonneg ((γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ))]
  have hnsq_le : ((γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ)) ^ 2 + (γ 1 0 : ℝ) ^ 2 * z.im ^ 2 ≤
      z.im / t := by
    rw [← hnsq_eq, le_div_iff₀ ht]; have h1 := hγz.1; rw [him_eq, le_div_iff₀ hnsq_pos] at h1
    linarith
  have hcz_le : (γ 1 0 : ℝ) ^ 2 * z.im ≤ 1 / t := le_of_mul_le_mul_right (by
    simpa [sq, mul_assoc, div_eq_mul_inv, mul_comm] using (show (γ 1 0 : ℝ) ^ 2 * z.im ^ 2 ≤
      z.im / t by linarith [sq_nonneg ((γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ))])) z.im_pos
  have hc_bound : |(γ 1 0 : ℝ)| ≤ 1 / t := by
    have h2 : |(γ 1 0 : ℝ)| ^ 2 ≤ (1 / t) ^ 2 := by
      rw [sq_abs, div_pow, one_pow, le_div_iff₀ (sq_pos_of_pos ht)]
      linarith [(le_div_iff₀ ht).mp ((mul_le_mul_of_nonneg_left hz.1 (sq_nonneg _)).trans hcz_le)]
    nlinarith [abs_nonneg (γ 1 0 : ℝ), div_pos one_pos ht]
  have hcxd_le : |(γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ)| ≤ 1 / t := by
    have h2 : z.im / t ≤ (1 / t) ^ 2 := by
      rw [div_pow, one_pow, sq, ← div_div, div_le_div_iff_of_pos_right ht]
      linarith [mul_le_mul_of_nonneg_right hc_sq_ge z.im_pos.le]
    have h1 : |(γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ)| ^ 2 ≤ (1 / t) ^ 2 := by
      rw [sq_abs]; linarith [mul_nonneg (sq_nonneg (γ 1 0 : ℝ)) (sq_nonneg z.im)]
    nlinarith [abs_nonneg ((γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ)), div_pos one_pos ht]
  have htri := abs_sub ((γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ)) ((γ 1 0 : ℝ) * z.re)
  rw [add_sub_cancel_left] at htri
  have hcx : |(γ 1 0 : ℝ) * z.re| ≤ (1 / t) * u := by
    rw [abs_mul]; exact mul_le_mul hc_bound hz.2 (abs_nonneg _) (div_nonneg zero_le_one ht.le)
  exact ⟨hc_bound, by linarith [show 1 / t + (1 / t) * u = (u + 1) / t by ring]⟩

/-- Quantitative entry bounds for any `γ ∈ SL(2, ℤ)` overlapping `upperHalfSiegelSet t u`. -/
theorem sl2Z_overlap_entry_bounds {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) {γ : SL(2, ℤ)}
    (hover : ∃ z ∈ upperHalfSiegelSet t u, γ • z ∈ upperHalfSiegelSet t u) :
    |(γ 1 0 : ℝ)| ≤ 1 / t ∧ |(γ 1 1 : ℝ)| ≤ max 1 ((u + 1) / t) ∧
    |(γ 0 0 : ℝ)| ≤ max 1 ((u + 1) / t) ∧ |(γ 0 1 : ℝ)| ≤ max (2 * u) (((u + 1) / t) ^ 2 + 1) := by
  rcases hover with ⟨z, hz, hγz⟩
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.prop
  by_cases hc : γ 1 0 = 0
  · have hprod : γ 0 0 * γ 1 1 = 1 := by rw [hc, mul_zero, sub_zero] at hdet; exact hdet
    have ha_abs : |γ 0 0| = 1 :=
      Int.eq_one_of_mul_eq_one_right (abs_nonneg _) (by rw [← abs_mul, hprod]; simp)
    have hd_abs : |γ 1 1| = 1 := by
      have h1 : |γ 0 0| * |γ 1 1| = 1 := by rw [← abs_mul, hprod]; simp
      rwa [ha_abs, one_mul] at h1
    have had_eq : γ 0 0 = γ 1 1 := by
      rcases eq_or_eq_neg_of_abs_eq ha_abs with h1 | h1 <;>
        rcases eq_or_eq_neg_of_abs_eq hd_abs with h2 | h2 <;> simp [h1, h2] at hprod ⊢
    have hre_shift : (γ • z).re = z.re + (γ 0 0 * γ 0 1 : ℝ) := by
      have hcoe : ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / (γ 1 1 : ℂ) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [hc]
      have hsq : (γ 1 1 : ℝ) * (γ 1 1 : ℝ) = 1 := by
        exact_mod_cast (show (γ 1 1 : ℤ) * γ 1 1 = 1 by rw [← sq, ← sq_abs, hd_abs]; norm_num)
      have hd_ne : (γ 1 1 : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one hsq
      change ((γ • z : ℍ) : ℂ).re = (z : ℂ).re + _
      rw [show ((γ • z : ℍ) : ℂ).re = ((γ 0 0 : ℝ) * (z : ℂ).re + (γ 0 1 : ℝ)) / (γ 1 1 : ℝ) by
            simpa only [show (γ 1 1 : ℂ) = ((γ 1 1 : ℝ) : ℂ) from rfl, Complex.div_ofReal_re,
              Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
              sub_zero] using congrArg Complex.re hcoe,
        add_div, mul_div_right_comm, had_eq, div_self hd_ne, one_mul, div_eq_mul_inv,
        inv_eq_of_mul_eq_one_right hsq, mul_comm (γ 0 1 : ℝ)]
    have hb_le : |(γ 0 1 : ℝ)| ≤ 2 * u := by
      have h1 : |(γ 0 0 : ℝ) * (γ 0 1 : ℝ)| ≤ 2 * u := by
        rw [show (γ 0 0 : ℝ) * (γ 0 1 : ℝ) = (γ • z).re - z.re by linarith]
        linarith [abs_sub (γ • z).re z.re, hγz.2, hz.2]
      rwa [abs_mul, show |(γ 0 0 : ℝ)| = 1 by exact_mod_cast ha_abs, one_mul] at h1
    exact ⟨by rw [hc]; simp [ht.le],
      by rw [show |(γ 1 1 : ℝ)| = 1 by exact_mod_cast hd_abs]; exact le_max_left _ _,
      by rw [show |(γ 0 0 : ℝ)| = 1 by exact_mod_cast ha_abs]; exact le_max_left _ _,
      hb_le.trans (le_max_left _ _)⟩
  · obtain ⟨hc_bound, hd_bound⟩ := sl2Z_bottom_row_bounds ht hc hz hγz
    have hinv_expl : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![γ 1 1, -γ 0 1; -γ 1 0, γ 0 0] :=
      congrArg Subtype.val (Matrix.SpecialLinearGroup.SL2_inv_expl γ)
    have hinv10 : (γ⁻¹ : SL(2, ℤ)) 1 0 = -γ 1 0 := congrFun (congrFun hinv_expl 1) 0
    have hinv11 : (γ⁻¹ : SL(2, ℤ)) 1 1 = γ 0 0 := congrFun (congrFun hinv_expl 1) 1
    have ha_bound : |(γ 0 0 : ℝ)| ≤ (u + 1) / t := by
      rw [← hinv11]
      exact (sl2Z_bottom_row_bounds ht (hinv10 ▸ neg_ne_zero.mpr hc) hγz (by simpa using hz)).2
    have hb_bound : |(γ 0 1 : ℝ)| ≤ ((u + 1) / t) ^ 2 + 1 := by
      have hc_ge_one : (1 : ℝ) ≤ |(γ 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
      have hdetR : (γ 0 1 : ℝ) * (γ 1 0 : ℝ) = (γ 0 0 : ℝ) * (γ 1 1 : ℝ) - 1 := by
        have : (γ 0 0 : ℝ) * (γ 1 1 : ℝ) - (γ 0 1 : ℝ) * (γ 1 0 : ℝ) = 1 := by exact_mod_cast hdet
        linarith
      have hprod_le : |(γ 0 1 : ℝ)| * |(γ 1 0 : ℝ)| ≤ ((u + 1) / t) ^ 2 + 1 := by
        rw [← abs_mul, hdetR]
        refine (show |(γ 0 0 : ℝ) * (γ 1 1 : ℝ) - 1| ≤ |(γ 0 0 : ℝ)| * |(γ 1 1 : ℝ)| + 1 by
          simpa [abs_mul, abs_one] using abs_sub ((γ 0 0 : ℝ) * (γ 1 1 : ℝ)) 1).trans ?_
        rw [sq]; have hnonneg : 0 ≤ (u + 1) / t := div_nonneg (by linarith) ht.le; gcongr
      nlinarith [abs_nonneg (γ 0 1 : ℝ)]
    exact ⟨hc_bound, hd_bound.trans (le_max_right _ _), ha_bound.trans (le_max_right _ _),
      hb_bound.trans (le_max_right _ _)⟩

/-- **The Siegel Property for `SL(2, ℤ)`** (Siegel 1943; Borel 1969, Ch. I–II): for every
`t > 0` and `u ≥ 0`, only finitely many `γ ∈ SL(2, ℤ)` satisfy
`(γ • 𝔖_{t, u}) ∩ 𝔖_{t, u} ≠ ∅`. -/
theorem sl2Z_siegelProperty {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    {γ : SL(2, ℤ) | ∃ z ∈ upperHalfSiegelSet t u, γ • z ∈ upperHalfSiegelSet t u}.Finite := by
  let B : ℝ := max (max (1 / t) (max 1 ((u + 1) / t))) (max (2 * u) (((u + 1) / t) ^ 2 + 1))
  let M : ℤ := ⌈B⌉
  refine Set.Finite.of_finite_image (f := fun γ : SL(2, ℤ) ↦ (γ : Matrix (Fin 2) (Fin 2) ℤ))
    ((Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc (-M) M).subset ?_)
    Subtype.coe_injective.injOn
  rintro _ ⟨γ, hover, rfl⟩; obtain ⟨hc, hd, ha, hb⟩ := sl2Z_overlap_entry_bounds ht hu hover
  have hbound : ∀ n : ℤ, |(n : ℝ)| ≤ B → n ∈ Set.Icc (-M) M := fun n hn ↦ by
    have h1 := abs_le.mp (hn.trans (Int.le_ceil B))
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  intro i _ j _; fin_cases i <;> fin_cases j
  · exact hbound (γ 0 0) (ha.trans ((le_max_right _ _).trans (le_max_left _ _)))
  · exact hbound (γ 0 1) (hb.trans (le_max_right _ _))
  · exact hbound (γ 1 0) (hc.trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact hbound (γ 1 1) (hd.trans ((le_max_right _ _).trans (le_max_left _ _)))

/-- Lifted Siegel property on `SL(2, ℝ)` for `siegelSet sl2IwasawaSplitting`. -/
theorem sl2Z_hasSiegelProperty_iwasawa {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    HasSiegelProperty (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).range.carrier
      (siegelSet sl2IwasawaSplitting (sl2Unipotent '' Set.Icc (-u) u) t⁻¹) := by
  have himg := image_siegelSet_sl2_eq_upperHalfSiegelSet (t := t) (u := u) ht
  refine ((sl2Z_siegelProperty ht hu).image
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))).subset ?_
  rintro g ⟨⟨γ, rfl⟩, s₁, hs₁, s₂, hs₂, heq⟩
  refine ⟨γ, ⟨s₁ • UpperHalfPlane.I, himg.symm ▸ ⟨s₁, hs₁, rfl⟩, ?_⟩, rfl⟩
  have hγR : ∀ z : ℍ, Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ • z = γ • z := fun z ↦
    UpperHalfPlane.ext (by rw [UpperHalfPlane.coe_specialLinearGroup_apply,
      UpperHalfPlane.coe_specialLinearGroup_apply]; simp)
  rw [← himg]
  exact ⟨s₂, hs₂, (by rw [← hγR, ← mul_smul, heq] : γ • (s₁ • UpperHalfPlane.I) = _).symm⟩

/-! ### 6. Ground Evaluations and Sharpness Counterexamples -/

/-- Closed `0`-binder ground evaluation for `SL(2, ℤ) \ ℍ`: `i` lies in `ModularGroup.fd` and
`upperHalfSiegelSet (√3 / 2) (1 / 2)`, `S` stabilizes `i`, and `T ^ 2` moves `i` outside. -/
theorem sl2Z_keyhole_ground_evaluation :
    UpperHalfPlane.I ∈ ModularGroup.fd ∧
    UpperHalfPlane.I ∈ upperHalfSiegelSet (Real.sqrt 3 / 2) (1 / 2) ∧
    ModularGroup.S • UpperHalfPlane.I ∈ upperHalfSiegelSet (Real.sqrt 3 / 2) (1 / 2) ∧
    (ModularGroup.T ^ (2 : ℤ)) • UpperHalfPlane.I ∉
      upperHalfSiegelSet (Real.sqrt 3 / 2) (1 / 2) := by
  have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := UpperHalfPlane.ext (by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [ModularGroup.S])
  refine ⟨ModularGroup.I_mem_fd, fd_subset_upperHalfSiegelSet ModularGroup.I_mem_fd,
    by rw [hSI]; exact fd_subset_upperHalfSiegelSet ModularGroup.I_mem_fd, fun hmem ↦ ?_⟩
  have hre := hmem.2; rw [ModularGroup.re_T_zpow_smul] at hre; norm_num at hre

private theorem jacobi_two_posDef {u d₀ d₁ : ℝ} (h₀ : 0 < d₀) (h₁ : 0 < d₁) :
    (jacobiMatrix !![(1 : ℝ), u; 0, 1] ![d₀, d₁]).PosDef :=
  jacobiMatrix_posDef
    ⟨fun i ↦ by fin_cases i <;> simp, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    fun i ↦ by fin_cases i <;> simp [h₀, h₁]

/-- Concrete non-diagonal `2 × 2` period matrix in `Matrix.SiegelUpperHalfSpace (Fin 2)` with
`Re τ = [[1/2, 1/4], [1/4, -1/2]]` and `Im τ = [[2, 1/2], [1/2, 3]]`. -/
@[expose] noncomputable def sp4ConcretePeriod : Matrix.SiegelUpperHalfSpace (Fin 2) :=
  Matrix.SiegelUpperHalfSpace.ofIsSiegelUpperHalf
    (τ := !![(1 / 2 : ℂ) + 2 * Complex.I, (1 / 4 : ℂ) + (1 / 2 : ℂ) * Complex.I;
             (1 / 4 : ℂ) + (1 / 2 : ℂ) * Complex.I, (-1 / 2 : ℂ) + 3 * Complex.I])
    (Matrix.isSiegelUpperHalf_iff.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, by
      rw [show (!![(1 / 2 : ℂ) + 2 * Complex.I, (1 / 4 : ℂ) + (1 / 2 : ℂ) * Complex.I;
          (1 / 4 : ℂ) + (1 / 2 : ℂ) * Complex.I, (-1 / 2 : ℂ) + 3 * Complex.I].map Complex.im) =
          jacobiMatrix !![(1 : ℝ), 1 / 4; 0, 1] ![(2 : ℝ), 23 / 8] by
        ext i j; rw [jacobiMatrix_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> norm_num]
      exact jacobi_two_posDef (by norm_num) (by norm_num)⟩)

/-- Closed `0`-binder ground evaluation for `Sp(4, ℤ) \ 𝔖_2`: `imagOne` and `sp4ConcretePeriod`
lie in `siegelUpperHalfDomain 2 (4 / 3) (1 / 2) (√3 / 2)`, `det (Im sp4ConcretePeriod) = 23 / 4`,
and `spAct J` fixes `imagOne`. -/
theorem sp4Z_siegelDomain_ground_evaluation :
    (SiegelUpperHalfSpace.imagOne : SiegelUpperHalfSpace (Fin 2)) ∈
      siegelUpperHalfDomain 2 (4 / 3) (1 / 2) (Real.sqrt 3 / 2) ∧
    sp4ConcretePeriod ∈ siegelUpperHalfDomain 2 (4 / 3) (1 / 2) (Real.sqrt 3 / 2) ∧
    sp4ConcretePeriod.im.det = 23 / 4 ∧
    spAct (Matrix.J (Fin 2) ℝ) (SymplecticGroup.J_mem (Fin 2) ℝ)
      SiegelUpperHalfSpace.imagOne = SiegelUpperHalfSpace.imagOne := by
  have hsqrt_le : Real.sqrt 3 / 2 ≤ 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  refine ⟨⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [SiegelUpperHalfSpace.re_apply],
      1, fun _ ↦ 1, isUnitUpperTriangular_one, fun _ ↦ zero_lt_one,
      by ext i j; rw [jacobiMatrix_apply, Fin.sum_univ_two]
         fin_cases i <;> fin_cases j <;> simp [SiegelUpperHalfSpace.im_apply, Matrix.one_apply],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun _ _ ↦ by norm_num,
      fun _ ↦ hsqrt_le⟩,
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;>
        simp [sp4ConcretePeriod, SiegelUpperHalfSpace.re_apply] <;> norm_num,
      !![(1 : ℝ), 1 / 4; 0, 1], ![(2 : ℝ), 23 / 8],
      ⟨fun i ↦ by fin_cases i <;> norm_num,
        fun i j hji ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩,
      fun i ↦ by fin_cases i <;> norm_num,
      by ext i j; rw [jacobiMatrix_apply, Fin.sum_univ_two]
         fin_cases i <;> fin_cases j <;>
           simp [sp4ConcretePeriod, SiegelUpperHalfSpace.im_apply] <;> norm_num,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num,
      fun i hi ↦ by have : i = 0 := Fin.ext (by omega); subst this; norm_num,
      fun _ ↦ by change Real.sqrt 3 / 2 ≤ 2; linarith⟩,
    by rw [Matrix.det_fin_two]; simp [sp4ConcretePeriod, SiegelUpperHalfSpace.im_apply]; norm_num,
    by rw [spAct_J]; ext i j; simp only [SiegelUpperHalfSpace.val_weylInv,
         SiegelUpperHalfSpace.val_imagOne, show (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
           (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) from
           Matrix.inv_eq_right_inv (by simp [smul_smul])]; simp⟩

/-- Leading `(0, 0)` imaginary-part entry of `sp4ConcretePeriod` equals `2`. -/
theorem sp4ConcretePeriod_im_zero_zero : sp4ConcretePeriod.im 0 0 = 2 := by
  simp [sp4ConcretePeriod, SiegelUpperHalfSpace.im_apply]

/-- Closed `0`-binder ground evaluation for `2 × 2` Minkowski reduction and sharpness of
`2 * |Y 0 1| ≤ Y 0 0`. -/
theorem minkowskiReducedTwo_ground_and_sharpness :
    IsMinkowskiReducedTwo !![(2 : ℝ), 1; 1, 2] ∧
    IsSiegelReducedPosDef (4 / 3) (1 / 2) !![(2 : ℝ), 1; 1, 2] ∧
    (!![(2 : ℝ), 3 / 2; 3 / 2, 2]).PosDef ∧
    ¬ IsMinkowskiReducedTwo !![(2 : ℝ), 3 / 2; 3 / 2, 2] := by
  have h1 : IsMinkowskiReducedTwo !![(2 : ℝ), 1; 1, 2] := ⟨by
    rw [show !![(2 : ℝ), 1; 1, 2] = jacobiMatrix !![(1 : ℝ), 1 / 2; 0, 1] ![(2 : ℝ), 3 / 2] by
      ext i j; rw [jacobiMatrix_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> norm_num]
    exact jacobi_two_posDef (by norm_num) (by norm_num), by norm_num, by norm_num⟩
  exact ⟨h1, isSiegelReducedPosDef_of_isMinkowskiReducedTwo h1, by
    rw [show !![(2 : ℝ), 3 / 2; 3 / 2, 2] =
          jacobiMatrix !![(1 : ℝ), 3 / 4; 0, 1] ![(2 : ℝ), 7 / 8] by
      ext i j; rw [jacobiMatrix_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> norm_num]
    exact jacobi_two_posDef (by norm_num) (by norm_num), fun h ↦ by have := h.2.2; norm_num at this⟩

/-- Sharpness counterexample 1: at `t = 0`, infinitely many lower unipotent matrices
`[[1, 0], [n, 1]]` overlap `upperHalfSiegelSet 0 (1 / 2)`. -/
theorem sl2Z_siegelProperty_infinite_at_height_zero :
    {γ : SL(2, ℤ) |
      ∃ z ∈ upperHalfSiegelSet 0 (1 / 2), γ • z ∈ upperHalfSiegelSet 0 (1 / 2)}.Infinite := by
  let f : ℕ → SL(2, ℤ) := fun n ↦ ⟨!![1, 0; (n : ℤ), 1], by simp⟩
  refine (Set.infinite_range_of_injective (f := f) fun m n h ↦ by
    simpa [f] using congrArg (fun g : SL(2, ℤ) ↦ g 1 0) h).mono ?_
  rintro _ ⟨n, rfl⟩; let y : ℝ := 1 / ((n : ℝ) + 1); have hy : 0 < y := by positivity
  let z : ℍ := ⟨⟨0, y⟩, hy⟩; refine ⟨z, ⟨hy.le, by simp [z]⟩, ⟨(f n • z).im_pos.le, ?_⟩⟩
  have hcoe : ((f n • z : ℍ) : ℂ) = (z : ℂ) / ((n : ℂ) * (z : ℂ) + 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [f]
  have hre : (f n • z).re = (n : ℝ) * y ^ 2 / (1 + (n : ℝ) ^ 2 * y ^ 2) := by
    change ((f n • z : ℍ) : ℂ).re = _; rw [hcoe]
    simp only [z, Complex.div_re, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, Complex.one_re, Complex.add_im, Complex.mul_im, Complex.one_im,
      Complex.normSq_apply]; ring
  rw [hre, abs_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_left (by positivity) zero_lt_one (by nlinarith)).trans ?_
  rw [div_one]; simp only [y, div_pow, one_pow, mul_div_assoc', mul_one,
    div_le_iff₀ (show 0 < ((n : ℝ) + 1) ^ 2 by positivity)]; nlinarith [sq_nonneg ((n : ℝ) - 1)]

/-- Sharpness counterexample 2: dropping `|Re z| ≤ u` breaks the Siegel property. -/
theorem sl2Z_siegelProperty_infinite_unbounded_re :
    {γ : SL(2, ℤ) | ∃ z : ℍ, 1 ≤ z.im ∧ 1 ≤ (γ • z).im}.Infinite := by
  refine (Set.infinite_range_of_injective (f := fun n : ℤ ↦ ModularGroup.T ^ n) fun m n h ↦ by
    have hre := congrArg (fun g : SL(2, ℤ) ↦ (g • UpperHalfPlane.I).re) h
    simp only [ModularGroup.re_T_zpow_smul, UpperHalfPlane.I_re, zero_add] at hre
    exact Int.cast_injective hre).mono ?_
  rintro _ ⟨n, rfl⟩; refine ⟨UpperHalfPlane.I, by simp, ?_⟩
  change 1 ≤ (ModularGroup.T ^ n • UpperHalfPlane.I).im; rw [ModularGroup.im_T_zpow_smul]; simp

/-- Sharpness counterexample 3: the height threshold `√3 / 2` in `fd_subset_upperHalfSiegelSet`
is exact—witnessed by `ρ = -1/2 + (√3 / 2) i`. -/
theorem keyhole_height_bound_sharp {t : ℝ} (ht : Real.sqrt 3 / 2 < t) :
    ¬ ModularGroup.fd ⊆ upperHalfSiegelSet t (1 / 2) := fun hsub ↦ by
  have h := (hsub ModularGroup.ρ_mem_fd).1; simp [UpperHalfPlane.ρ] at h; linarith

end PaperLib.SiegelSpace
