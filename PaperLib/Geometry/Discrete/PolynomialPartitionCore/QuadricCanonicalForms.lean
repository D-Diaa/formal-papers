module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.SurfaceLineMultiplicity

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Canonical Quadric Surface Line Classification

This module classifies all real lines contained in the five canonical non-degenerate or
irreducible diagonal quadric normal forms in `ℝ³` under standard Lean axioms:
1. `QuadricLineClass`: the four geometric line-configuration regimes on a quadric surface
   (at most one line, parallel rulings, conical rulings, or two infinite doubly-ruled families).
2. `affineSubst` and `quadricDiag` with transfer lemmas (`quadricLineClass_of_C_mul`,
   `quadricLineClass_of_affineSubst`).
3. Complete line classification for the five canonical forms: ellipsoid, one-sheet / two-sheet
   hyperboloid and cone, elliptic cylinder, hyperbolic paraboloid / cylinder, and parabolic
   cylinder.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

open Finset Filter Set
open scoped Matrix

/-- Geometric line-configuration dichotomy for a real surface `P : MvPolynomial (Fin 3) ℝ`:
at most one real line lies in `{y | eval y P = 0}`, all lines are parallel, all lines pass
through a single cone vertex, or the lines decompose into two infinite families of pairwise
disjoint lines where each line in one family is disjoint from at most finitely many (in fact, at
most one) line in the other. -/
def QuadricLineClass (P : MvPolynomial (Fin 3) ℝ) : Prop :=
  ((linesInZeroLocus P).Finite ∧ (linesInZeroLocus P).ncard ≤ 1) ∨
  (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∀ ℓ ∈ linesInZeroLocus P, ℓ.direction = Submodule.span ℝ {v}) ∨
  (∃ p₀ : Fin 3 → ℝ, ∀ ℓ ∈ linesInZeroLocus P, p₀ ∈ ℓ) ∨
  (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
    (∀ ℓ ∈ linesInZeroLocus P, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
    (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
    (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
    (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
    (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
    (∀ ℓ₁ ∈ ℱ₁, {ℓ₂ ∈ ℱ₂ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂}.Finite ∧
      {ℓ₂ ∈ ℱ₂ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂}.ncard ≤ 1) ∧
    (∀ ℓ₂ ∈ ℱ₂, {ℓ₁ ∈ ℱ₁ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂}.Finite ∧
      {ℓ₁ ∈ ℱ₁ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂}.ncard ≤ 1) ∧
    ℱ₁.Infinite ∧ ℱ₂.Infinite)

/-- Definitional expansion of `QuadricLineClass`. -/
theorem quadricLineClass_def (P : MvPolynomial (Fin 3) ℝ) :
    QuadricLineClass P =
      (((linesInZeroLocus P).Finite ∧ (linesInZeroLocus P).ncard ≤ 1) ∨
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∀ ℓ ∈ linesInZeroLocus P, ℓ.direction = Submodule.span ℝ {v}) ∨
      (∃ p₀ : Fin 3 → ℝ, ∀ ℓ ∈ linesInZeroLocus P, p₀ ∈ ℓ) ∨
      (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
        (∀ ℓ ∈ linesInZeroLocus P, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
        (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
        (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
        (∀ ℓ₁ ∈ ℱ₁, {ℓ₂ ∈ ℱ₂ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂}.Finite ∧
          {ℓ₂ ∈ ℱ₂ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂}.ncard ≤ 1) ∧
        (∀ ℓ₂ ∈ ℱ₂, {ℓ₁ ∈ ℱ₁ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂}.Finite ∧
          {ℓ₁ ∈ ℱ₁ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂}.ncard ≤ 1) ∧
        ℱ₁.Infinite ∧ ℱ₂.Infinite)) := by
  unfold QuadricLineClass; rfl

/-- Characterization of `QuadricLineClass`. -/
theorem quadricLineClass_iff (P : MvPolynomial (Fin 3) ℝ) :
    QuadricLineClass P ↔
      ((linesInZeroLocus P).Finite ∧ (linesInZeroLocus P).ncard ≤ 1) ∨
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∀ ℓ ∈ linesInZeroLocus P, ℓ.direction = Submodule.span ℝ {v}) ∨
      (∃ p₀ : Fin 3 → ℝ, ∀ ℓ ∈ linesInZeroLocus P, p₀ ∈ ℓ) ∨
      (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
        (∀ ℓ ∈ linesInZeroLocus P, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
        (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
        (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
        (∀ ℓ₁ ∈ ℱ₁, {ℓ₂ ∈ ℱ₂ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂}.Finite ∧
          {ℓ₂ ∈ ℱ₂ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂}.ncard ≤ 1) ∧
        (∀ ℓ₂ ∈ ℱ₂, {ℓ₁ ∈ ℱ₁ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂}.Finite ∧
          {ℓ₁ ∈ ℱ₁ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂}.ncard ≤ 1) ∧
        ℱ₁.Infinite ∧ ℱ₂.Infinite) := by
  unfold QuadricLineClass; exact Iff.rfl

/-- Affine change of variables `X ↦ M *ᵥ X + v₀` on trivariate real polynomials. -/
noncomputable def affineSubst (M : Matrix (Fin 3) (Fin 3) ℝ) (v₀ : Fin 3 → ℝ) :
    MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval fun i ↦
    (∑ j : Fin 3, MvPolynomial.C (M i j) * MvPolynomial.X j) + MvPolynomial.C (v₀ i)

/-- Definitional expansion of `affineSubst`. -/
theorem affineSubst_def (M : Matrix (Fin 3) (Fin 3) ℝ) (v₀ : Fin 3 → ℝ) :
    affineSubst M v₀ = MvPolynomial.aeval fun i ↦
      (∑ j : Fin 3, MvPolynomial.C (M i j) * MvPolynomial.X j) + MvPolynomial.C (v₀ i) := by
  unfold affineSubst; rfl

/-- Evaluation of `affineSubst M v₀ P` at `x` equals evaluation of `P` at `M *ᵥ x + v₀`. -/
@[simp, grind =]
theorem eval_affineSubst (M : Matrix (Fin 3) (Fin 3) ℝ) (v₀ x : Fin 3 → ℝ)
    (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.eval x (affineSubst M v₀ P) = MvPolynomial.eval (M *ᵥ x + v₀) P := by
  rw [← MvPolynomial.aeval_eq_eval]
  have h : (MvPolynomial.aeval x : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] ℝ).comp (affineSubst M v₀) =
      MvPolynomial.aeval (M *ᵥ x + v₀) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [affineSubst_def, Matrix.mulVec, dotProduct]
  exact AlgHom.congr_fun h P

private noncomputable def affineSubstEquiv (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (hMN : M * N = 1) (hNM : N * M = 1) (v₀ : Fin 3 → ℝ) :
    MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  have h1 : (affineSubst M v₀).comp (affineSubst N (-(N *ᵥ v₀))) =
      AlgHom.id ℝ (MvPolynomial (Fin 3) ℝ) := by
    apply MvPolynomial.algHom_ext
    intro i
    apply MvPolynomial.funext
    intro x
    simp only [AlgHom.comp_apply, AlgHom.id_apply, eval_affineSubst, MvPolynomial.eval_X]
    have hx : N *ᵥ (M *ᵥ x + v₀) + -(N *ᵥ v₀) = x := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
      abel
    exact congrFun hx i
  have h2 : (affineSubst N (-(N *ᵥ v₀))).comp (affineSubst M v₀) =
      AlgHom.id ℝ (MvPolynomial (Fin 3) ℝ) := by
    apply MvPolynomial.algHom_ext
    intro i
    apply MvPolynomial.funext
    intro x
    simp only [AlgHom.comp_apply, AlgHom.id_apply, eval_affineSubst, MvPolynomial.eval_X]
    have hx : M *ᵥ (N *ᵥ x + -(N *ᵥ v₀)) + v₀ = x := by
      rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
      abel
    exact congrFun hx i
  AlgEquiv.ofAlgHom (affineSubst M v₀) (affineSubst N (-(N *ᵥ v₀))) h1 h2

private noncomputable def affineSpaceEquiv (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (hMN : M * N = 1) (hNM : N * M = 1) (v₀ : Fin 3 → ℝ) :
    (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ) where
  toFun x := M *ᵥ x + v₀
  invFun y := N *ᵥ y + -(N *ᵥ v₀)
  left_inv x := by
    dsimp only; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]; abel
  right_inv y := by
    dsimp only
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]; abel
  linear := LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' N)
    (LinearMap.ext fun x ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hMN])
    (LinearMap.ext fun x ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hNM])
  map_vadd' p v := by
    change M *ᵥ (v + p) + v₀ = (Matrix.toLin' M) v +ᵥ (M *ᵥ p + v₀)
    simp only [Matrix.toLin'_apply, vadd_eq_add, Matrix.mulVec_add]
    abel

/-- Nonzero scalar multiplication preserves `QuadricLineClass`. -/
theorem quadricLineClass_of_C_mul {r : ℝ} (hr : r ≠ 0) {P : MvPolynomial (Fin 3) ℝ}
    (h : QuadricLineClass (MvPolynomial.C r * P)) : QuadricLineClass P := by
  have heq : linesInZeroLocus (MvPolynomial.C r * P) = linesInZeroLocus P := by
    ext ℓ
    simp only [mem_linesInZeroLocus_iff, Set.subset_def, Set.mem_ofPred_eq, map_mul,
      MvPolynomial.eval_C, mul_eq_zero, hr, false_or]
  dsimp only [QuadricLineClass] at h ⊢
  rwa [← heq]

/-- Invertible affine change of variables preserves irreducibility. -/
theorem irreducible_affineSubst {M N : Matrix (Fin 3) (Fin 3) ℝ}
    (hMN : M * N = 1) (hNM : N * M = 1) (v₀ : Fin 3 → ℝ)
    {P : MvPolynomial (Fin 3) ℝ} (hP : Irreducible P) :
    Irreducible (affineSubst M v₀ P) := by
  let e := affineSubstEquiv M N hMN hNM v₀
  change Irreducible (e P)
  constructor
  · intro hu
    exact hP.not_isUnit (by simpa [e.symm_apply_apply] using hu.map e.symm.toRingHom)
  · intro a b hab
    have h' : P = e.symm a * e.symm b := by
      have hcon := congrArg e.symm hab
      simpa [e.symm_apply_apply, map_mul] using hcon
    rcases hP.isUnit_or_isUnit h' with ha | hb
    · exact Or.inl (by simpa [e.apply_symm_apply] using ha.map e.toRingHom)
    · exact Or.inr (by simpa [e.apply_symm_apply] using hb.map e.toRingHom)

/-- Multiplication by `-1` preserves irreducibility. -/
theorem irreducible_neg_one_mul {Q : MvPolynomial (Fin 3) ℝ} (hQ : Irreducible Q) :
    Irreducible (MvPolynomial.C (-1 : ℝ) * Q) := by
  have hc2 : (MvPolynomial.C (-1 : ℝ) : MvPolynomial (Fin 3) ℝ) * MvPolynomial.C (-1) = 1 := by
    rw [← map_mul]; simp
  have huC : IsUnit (MvPolynomial.C (-1 : ℝ) : MvPolynomial (Fin 3) ℝ) :=
    ⟨⟨MvPolynomial.C (-1), MvPolynomial.C (-1), hc2, hc2⟩, rfl⟩
  constructor
  · intro hu
    have hq : MvPolynomial.C (-1 : ℝ) * (MvPolynomial.C (-1 : ℝ) * Q) = Q := by
      rw [← mul_assoc, hc2, one_mul]
    exact hQ.not_isUnit (hq ▸ huC.mul hu)
  · intro a b hab
    have h' : Q = (MvPolynomial.C (-1 : ℝ) * a) * b := by
      calc Q = MvPolynomial.C (-1 : ℝ) * (MvPolynomial.C (-1 : ℝ) * Q) := by
            rw [← mul_assoc, hc2, one_mul]
        _ = MvPolynomial.C (-1 : ℝ) * (a * b) := by rw [hab]
        _ = (MvPolynomial.C (-1 : ℝ) * a) * b := by ring
    rcases hQ.isUnit_or_isUnit h' with ha | hb
    · have ha' : MvPolynomial.C (-1 : ℝ) * (MvPolynomial.C (-1 : ℝ) * a) = a := by
        rw [← mul_assoc, hc2, one_mul]
      exact Or.inl (ha' ▸ huC.mul ha)
    · exact Or.inr hb

private lemma map_affineSpaceEquiv_mem_lines_iff (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (hMN : M * N = 1) (hNM : N * M = 1) (v₀ : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) :
    ℓ.map (affineSpaceEquiv M N hMN hNM v₀).toAffineMap ∈ linesInZeroLocus P ↔
      ℓ ∈ linesInZeroLocus (affineSubst M v₀ P) := by
  let T := affineSpaceEquiv M N hMN hNM v₀
  change ℓ.map T.toAffineMap ∈ linesInZeroLocus P ↔ ℓ ∈ linesInZeroLocus (affineSubst M v₀ P)
  rw [mem_linesInZeroLocus_iff, mem_linesInZeroLocus_iff, AffineSubspace.map_direction]
  have hfin : Module.finrank ℝ (Submodule.map T.toAffineMap.linear ℓ.direction) =
      Module.finrank ℝ ℓ.direction :=
    T.linear.finrank_map_eq ℓ.direction
  have hsub : (↑(ℓ.map T.toAffineMap) : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y P = 0} ↔
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | MvPolynomial.eval y (affineSubst M v₀ P) = 0} := by
    simp only [Set.subset_def, SetLike.mem_coe, AffineSubspace.mem_map, Set.mem_ofPred_eq]
    constructor
    · intro h x hx
      rw [eval_affineSubst]
      exact h (T x) ⟨x, hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩
      simpa [T, affineSpaceEquiv, eval_affineSubst] using h x hx
  rw [hfin, hsub]

/-- Invertible affine change of variables preserves `QuadricLineClass`. -/
theorem quadricLineClass_of_affineSubst (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (hMN : M * N = 1) (hNM : N * M = 1) (v₀ : Fin 3 → ℝ) {P : MvPolynomial (Fin 3) ℝ}
    (h : QuadricLineClass (affineSubst M v₀ P)) : QuadricLineClass P := by
  let T := affineSpaceEquiv M N hMN hNM v₀
  let φ : AffineSubspace ℝ (Fin 3 → ℝ) ≃ AffineSubspace ℝ (Fin 3 → ℝ) :=
    { toFun := fun ℓ ↦ ℓ.map T.toAffineMap
      invFun := fun ℓ ↦ ℓ.map T.symm.toAffineMap
      left_inv := fun ℓ ↦ AffineSubspace.ext fun x ↦ by
        simp only [AffineSubspace.mem_map]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ ↦ by
            rw [← hzx]; change T.symm (T z) ∈ ℓ; rw [T.symm_apply_apply]; exact hz,
          fun hx ↦ ⟨T x, ⟨x, hx, rfl⟩, T.symm_apply_apply x⟩⟩
      right_inv := fun ℓ ↦ AffineSubspace.ext fun x ↦ by
        simp only [AffineSubspace.mem_map]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ ↦ by
            rw [← hzx]; change T (T.symm z) ∈ ℓ; rw [T.apply_symm_apply]; exact hz,
          fun hx ↦ ⟨T.symm x, ⟨x, hx, rfl⟩, T.apply_symm_apply x⟩⟩ }
  have hφ_mem (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) :
      φ ℓ ∈ linesInZeroLocus P ↔ ℓ ∈ linesInZeroLocus (affineSubst M v₀ P) :=
    map_affineSpaceEquiv_mem_lines_iff M N hMN hNM v₀ P ℓ
  have hφ_mem' (ℓ : AffineSubspace ℝ (Fin 3 → ℝ)) :
      ℓ ∈ linesInZeroLocus P ↔ φ.symm ℓ ∈ linesInZeroLocus (affineSubst M v₀ P) := by
    rw [← hφ_mem (φ.symm ℓ), φ.apply_symm_apply]
  have himage : linesInZeroLocus P = φ '' linesInZeroLocus (affineSubst M v₀ P) := by
    ext ℓ; exact ⟨fun hℓ ↦ ⟨φ.symm ℓ, (hφ_mem' ℓ).mp hℓ, φ.apply_symm_apply ℓ⟩,
      fun ⟨m, hm, hme⟩ ↦ hme ▸ (hφ_mem m).mpr hm⟩
  have hdisj {a b : AffineSubspace ℝ (Fin 3 → ℝ)} :
      Disjoint (φ a : Set (Fin 3 → ℝ)) (φ b) ↔ Disjoint (a : Set (Fin 3 → ℝ)) b := by
    simp only [Set.disjoint_left, SetLike.mem_coe, φ, Equiv.coe_fn_mk, AffineSubspace.mem_map]
    exact ⟨fun h x hxa hxb ↦ h ⟨x, hxa, rfl⟩ ⟨x, hxb, rfl⟩,
      fun h _ ⟨x, hxa, hx⟩ ⟨y, hxb, hy⟩ ↦ h hxa (T.injective (hx.trans hy.symm) ▸ hxb)⟩
  rcases h with ⟨hfin, hnc⟩ | ⟨v, hv, hdir⟩ | ⟨p₀, hp₀⟩ |
    ⟨ℱ₁, ℱ₂, hcov, hd1, hd2, hdj1, hdj2, hcr1, hcr2, hinf1, hinf2⟩
  · refine Or.inl ⟨himage ▸ hfin.image φ, ?_⟩
    rw [himage, Set.ncard_image_of_injective _ φ.injective]
    exact hnc
  · refine Or.inr (Or.inl ⟨T.linear v, fun h0 ↦ hv (T.linear.injective (by simp [h0])),
      fun ℓ hℓ ↦ ?_⟩)
    have hℓ' := hdir (φ.symm ℓ) ((hφ_mem' ℓ).mp hℓ)
    rw [← φ.apply_symm_apply ℓ]
    change (AffineSubspace.map T.toAffineMap (φ.symm ℓ)).direction = _
    rw [AffineSubspace.map_direction, hℓ', Submodule.map_span, Set.image_singleton]
    rfl
  · refine Or.inr (Or.inr (Or.inl ⟨T p₀, fun ℓ hℓ ↦ ?_⟩))
    have hℓ' := hp₀ (φ.symm ℓ) ((hφ_mem' ℓ).mp hℓ)
    rw [← φ.apply_symm_apply ℓ]
    exact AffineSubspace.mem_map.mpr ⟨p₀, hℓ', rfl⟩
  · refine Or.inr (Or.inr (Or.inr ⟨φ '' ℱ₁, φ '' ℱ₂, fun ℓ hℓ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hinf1.image φ.injective.injOn, hinf2.image φ.injective.injOn⟩))
    · rcases hcov (φ.symm ℓ) ((hφ_mem' ℓ).mp hℓ) with h1 | h2
      · exact Or.inl ⟨φ.symm ℓ, h1, φ.apply_symm_apply ℓ⟩
      · exact Or.inr ⟨φ.symm ℓ, h2, φ.apply_symm_apply ℓ⟩
    · rintro _ ⟨ℓ, hℓ, rfl⟩
      have hdim : Module.finrank ℝ (φ ℓ).direction = Module.finrank ℝ ℓ.direction :=
        (congrArg (fun S : Submodule ℝ (Fin 3 → ℝ) ↦ Module.finrank ℝ S)
          (AffineSubspace.map_direction T.toAffineMap ℓ)).trans
            (T.linear.finrank_map_eq ℓ.direction)
      rw [hdim, hd1 ℓ hℓ]
    · rintro _ ⟨ℓ, hℓ, rfl⟩
      have hdim : Module.finrank ℝ (φ ℓ).direction = Module.finrank ℝ ℓ.direction :=
        (congrArg (fun S : Submodule ℝ (Fin 3 → ℝ) ↦ Module.finrank ℝ S)
          (AffineSubspace.map_direction T.toAffineMap ℓ)).trans
            (T.linear.finrank_map_eq ℓ.direction)
      rw [hdim, hd2 ℓ hℓ]
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hdisj.mpr (hdj1 a ha b hb (fun h ↦ hab (congrArg φ h)))
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hdisj.mpr (hdj2 a ha b hb (fun h ↦ hab (congrArg φ h)))
    · rintro _ ⟨ℓ₁, hℓ₁, rfl⟩
      have hset : {ℓ₂ ∈ φ '' ℱ₂ | Disjoint (φ ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂} =
          φ '' {ℓ₂ ∈ ℱ₂ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂} := by
        ext m; constructor
        · rintro ⟨⟨ℓ₂, hℓ₂, rfl⟩, hd⟩; exact ⟨ℓ₂, ⟨hℓ₂, hdisj.mp hd⟩, rfl⟩
        · rintro ⟨ℓ₂, ⟨hℓ₂, hd⟩, rfl⟩; exact ⟨⟨ℓ₂, hℓ₂, rfl⟩, hdisj.mpr hd⟩
      rw [hset, Set.ncard_image_of_injective _ φ.injective]
      exact ⟨(hcr1 ℓ₁ hℓ₁).1.image φ, (hcr1 ℓ₁ hℓ₁).2⟩
    · rintro _ ⟨ℓ₂, hℓ₂, rfl⟩
      have hset : {ℓ₁ ∈ φ '' ℱ₁ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) (φ ℓ₂)} =
          φ '' {ℓ₁ ∈ ℱ₁ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂} := by
        ext m; constructor
        · rintro ⟨⟨ℓ₁, hℓ₁, rfl⟩, hd⟩; exact ⟨ℓ₁, ⟨hℓ₁, hdisj.mp hd⟩, rfl⟩
        · rintro ⟨ℓ₁, ⟨hℓ₁, hd⟩, rfl⟩; exact ⟨⟨ℓ₁, hℓ₁, rfl⟩, hdisj.mpr hd⟩
      rw [hset, Set.ncard_image_of_injective _ φ.injective]
      exact ⟨(hcr2 ℓ₂ hℓ₂).1.image φ, (hcr2 ℓ₂ hℓ₂).2⟩

/-- Diagonal trivariate quadratic polynomial `∑ i, d i * X i ^ 2 + ∑ i, b i * X i + c`. -/
noncomputable def quadricDiag (d b : Fin 3 → ℝ) (c : ℝ) : MvPolynomial (Fin 3) ℝ :=
  (∑ i : Fin 3, MvPolynomial.C (d i) * MvPolynomial.X i ^ 2) +
    (∑ i : Fin 3, MvPolynomial.C (b i) * MvPolynomial.X i) + MvPolynomial.C c

/-- Definitional expansion of `quadricDiag`. -/
theorem quadricDiag_def (d b : Fin 3 → ℝ) (c : ℝ) :
    quadricDiag d b c = (∑ i : Fin 3, MvPolynomial.C (d i) * MvPolynomial.X i ^ 2) +
      (∑ i : Fin 3, MvPolynomial.C (b i) * MvPolynomial.X i) + MvPolynomial.C c := by
  unfold quadricDiag; rfl

/-- Evaluation of `quadricDiag d b c` at `x`. -/
@[simp, grind =]
theorem eval_quadricDiag (d b : Fin 3 → ℝ) (c : ℝ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (quadricDiag d b c) =
      (∑ i : Fin 3, d i * x i ^ 2) + (∑ i : Fin 3, b i * x i) + c := by
  simp [quadricDiag_def]

private lemma exists_point_dir_of_finrank_one {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hd : Module.finrank ℝ ℓ.direction = 1) : ∃ x v : Fin 3 → ℝ, x ∈ ℓ ∧ v ∈ ℓ.direction ∧
      v ≠ 0 ∧ ∀ y : Fin 3 → ℝ, y ∈ ℓ ↔ ∃ t : ℝ, y = fun i ↦ x i + t * v i := by
  obtain ⟨x, hx⟩ : (ℓ : Set (Fin 3 → ℝ)).Nonempty := by_contra fun h ↦ by
    rw [Set.not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at h
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hd; omega
  obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hd ▸ zero_lt_one)
  have hdir : ℝ ∙ v.1 = ℓ.direction :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2))
      ((finrank_span_singleton (Subtype.coe_ne_coe.mpr hv0)).trans hd.symm)
  refine ⟨x, v.1, hx, v.2, Subtype.coe_ne_coe.mpr hv0, fun y ↦ ?_⟩
  have hmem : x -ᵥ y ∈ ℓ.direction ↔ x -ᵥ y ∈ ℝ ∙ v.1 := by rw [hdir]
  rw [← AffineSubspace.vsub_left_mem_direction_iff_mem hx, hmem, Submodule.mem_span_singleton]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨-t, funext fun i ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ⟨-t, funext fun i ↦ ?_⟩⟩ <;>
    (have hi := congrFun ht i; simp only [vsub_eq_sub, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply] at hi ⊢; linarith)

private lemma quadricDiag_line_eqs {d b : Fin 3 → ℝ} {c : ℝ} {ℓ : AffineSubspace ℝ (Fin 3 → ℝ)}
    (hℓ : ℓ ∈ linesInZeroLocus (quadricDiag d b c)) :
    ∃ p v : Fin 3 → ℝ, p ∈ ℓ ∧ v ≠ 0 ∧ ℓ.direction = ℝ ∙ v ∧
      (∀ y, y ∈ ℓ ↔ ∃ t : ℝ, y = fun i ↦ p i + t * v i) ∧
      (∑ i : Fin 3, d i * v i ^ 2 = 0) ∧
      (∑ i : Fin 3, (2 * d i * p i + b i) * v i = 0) ∧
      ((∑ i : Fin 3, d i * p i ^ 2) + (∑ i : Fin 3, b i * p i) + c = 0) := by
  rw [mem_linesInZeroLocus_iff] at hℓ
  obtain ⟨p, v, hp, hv_mem, hv_ne, hline⟩ := exists_point_dir_of_finrank_one hℓ.1
  have hdir : ℓ.direction = ℝ ∙ v :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
      ((finrank_span_singleton hv_ne).trans hℓ.1.symm)).symm
  have hev (t : ℝ) : (∑ i : Fin 3, d i * (p i + t * v i) ^ 2) +
      (∑ i : Fin 3, b i * (p i + t * v i)) + c = 0 := by
    have hm : (fun i ↦ p i + t * v i) ∈ ℓ := (hline _).mpr ⟨t, rfl⟩
    simpa [eval_quadricDiag] using hℓ.2 hm
  have h0 := hev 0
  have h1 := hev 1
  have hm1 := hev (-1)
  simp only [zero_mul, add_zero, one_mul, neg_one_mul] at h0 h1 hm1
  have hv2 : ∑ i : Fin 3, d i * v i ^ 2 = 0 := by
    have hs : (∑ i : Fin 3, d i * (p i + v i) ^ 2 + ∑ i : Fin 3, b i * (p i + v i) + c) +
        (∑ i : Fin 3, d i * (p i + -v i) ^ 2 + ∑ i : Fin 3, b i * (p i + -v i) + c) -
        2 * (∑ i : Fin 3, d i * p i ^ 2 + ∑ i : Fin 3, b i * p i + c) =
        2 * ∑ i : Fin 3, d i * v i ^ 2 := by
      simp only [Fin.sum_univ_three]; ring
    linarith
  have hv1 : ∑ i : Fin 3, (2 * d i * p i + b i) * v i = 0 := by
    have hs : (∑ i : Fin 3, d i * (p i + v i) ^ 2 + ∑ i : Fin 3, b i * (p i + v i) + c) -
        (∑ i : Fin 3, d i * (p i + -v i) ^ 2 + ∑ i : Fin 3, b i * (p i + -v i) + c) =
        2 * ∑ i : Fin 3, (2 * d i * p i + b i) * v i := by
      simp only [Fin.sum_univ_three]; ring
    linarith
  exact ⟨p, v, hp, hv_ne, hdir, hline, hv2, hv1, h0⟩

/-- Canonical ellipsoid / empty / point quadric `x₀² + x₁² + x₂² + c = 0` contains no real
lines. -/
theorem quadricLineClass_ellipsoid (c : ℝ) :
    QuadricLineClass (quadricDiag ![1, 1, 1] 0 c) := by
  refine Or.inl ?_
  have hempty : linesInZeroLocus (quadricDiag ![1, 1, 1] 0 c) = ∅ := by
    ext ℓ; simp only [Set.mem_empty_iff_false, iff_false]
    intro hℓ
    obtain ⟨_, v, _, hv_ne, _, _, hv2, _, _⟩ := quadricDiag_line_eqs hℓ
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul] at hv2
    exact hv_ne (funext fun i ↦ by fin_cases i <;> dsimp <;> nlinarith)
  rw [hempty]
  exact ⟨Set.finite_empty, by simp⟩

private noncomputable def h1Line (u w : ℝ) : AffineSubspace ℝ (Fin 3 → ℝ) :=
  AffineSubspace.mk' ![u, w, 0] (ℝ ∙ ![-w, u, 1])

private noncomputable def h2Line (u w : ℝ) : AffineSubspace ℝ (Fin 3 → ℝ) :=
  AffineSubspace.mk' ![u, w, 0] (ℝ ∙ ![w, -u, 1])

private lemma mem_h1Line_iff {u w : ℝ} {x : Fin 3 → ℝ} :
    x ∈ h1Line u w ↔ x 0 = u - x 2 * w ∧ x 1 = w + x 2 * u := by
  rw [h1Line, AffineSubspace.mem_mk']
  simp only [Submodule.mem_span_singleton, vsub_eq_sub]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrFun ht 0; have h1 := congrFun ht 1; have h2 := congrFun ht 2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have ht_eq : t = x 2 := by linarith
    subst ht_eq
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨x 2, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [hx0, hx1]

private lemma mem_h2Line_iff {u w : ℝ} {x : Fin 3 → ℝ} :
    x ∈ h2Line u w ↔ x 0 = u + x 2 * w ∧ x 1 = w - x 2 * u := by
  rw [h2Line, AffineSubspace.mem_mk']
  simp only [Submodule.mem_span_singleton, vsub_eq_sub]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrFun ht 0; have h1 := congrFun ht 1; have h2 := congrFun ht 2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have ht_eq : t = x 2 := by linarith
    subst ht_eq
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨x 2, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [hx0, hx1]

private lemma h1Line_inter_h2Line {u w u' w' : ℝ}
    (huw : u ^ 2 + w ^ 2 = 1) (huw' : u' ^ 2 + w' ^ 2 = 1)
    (hne : u' ≠ -u ∨ w' ≠ -w) :
    ∃ x : Fin 3 → ℝ, x ∈ h1Line u w ∧ x ∈ h2Line u' w' := by
  have hsum : u + u' ≠ 0 ∨ w + w' ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl (fun e ↦ h (by linarith))
    · exact Or.inr (fun e ↦ h (by linarith))
  by_cases hu : u + u' ≠ 0
  · let t : ℝ := (w' - w) / (u + u')
    refine ⟨![u - t * w, w + t * u, t], mem_h1Line_iff.mpr ⟨rfl, rfl⟩,
      mem_h2Line_iff.mpr ⟨?_, ?_⟩⟩
    · have h0 : (u - t * w) - (u' + t * w') = 0 := by
        calc (u - t * w) - (u' + t * w')
            = ((u ^ 2 + w ^ 2) - (u' ^ 2 + w' ^ 2)) / (u + u') := by
              dsimp [t]; field_simp [hu]; ring
          _ = 0 := by rw [huw, huw']; ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val]; linarith
    · have h1 : (w + t * u) - (w' - t * u') = 0 := by
        dsimp [t]; field_simp [hu]; ring
      simp only [Matrix.cons_val_one, Matrix.cons_val]; linarith
  · have hw : w + w' ≠ 0 := hsum.resolve_left hu
    let t : ℝ := (u - u') / (w + w')
    refine ⟨![u - t * w, w + t * u, t], mem_h1Line_iff.mpr ⟨rfl, rfl⟩,
      mem_h2Line_iff.mpr ⟨?_, ?_⟩⟩
    · have h0 : (u - t * w) - (u' + t * w') = 0 := by
        dsimp [t]; field_simp [hw]; ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val]; linarith
    · have h1 : (w + t * u) - (w' - t * u') = 0 := by
        calc (w + t * u) - (w' - t * u')
            = ((u ^ 2 + w ^ 2) - (u' ^ 2 + w' ^ 2)) / (w + w') := by
              dsimp [t]; field_simp [hw]; ring
          _ = 0 := by rw [huw, huw']; ring
      simp only [Matrix.cons_val_one, Matrix.cons_val]; linarith

private lemma quadricLineClass_hyperboloid_unit :
    QuadricLineClass (quadricDiag ![1, 1, -1] 0 (-1)) := by
  let ℱ₁ : Set (AffineSubspace ℝ (Fin 3 → ℝ)) :=
    {ℓ | ∃ u w : ℝ, u ^ 2 + w ^ 2 = 1 ∧ ℓ = h1Line u w}
  let ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)) :=
    {ℓ | ∃ u w : ℝ, u ^ 2 + w ^ 2 = 1 ∧ ℓ = h2Line u w}
  refine Or.inr (Or.inr (Or.inr ⟨ℱ₁, ℱ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))
  · intro ℓ hℓ
    obtain ⟨p, v, _, hv_ne, _, hline, hv2, hv1, h0⟩ := quadricDiag_line_eqs hℓ
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, neg_one_mul, zero_mul, add_zero, Pi.zero_apply] at hv2 hv1 h0
    have hv2_ne : v 2 ≠ 0 := fun hz ↦ hv_ne (funext fun i ↦ by
      fin_cases i <;> dsimp <;> nlinarith)
    let p' : Fin 3 → ℝ := fun i ↦ p i + (-p 2 / v 2) * v i
    let v' : Fin 3 → ℝ := fun i ↦ (1 / v 2) * v i
    have hp'2 : p' 2 = 0 := by simp [p']; field_simp [hv2_ne]; ring
    have hv'2 : v' 2 = 1 := by simp [v', hv2_ne]
    have hp'_eq : p' 0 ^ 2 + p' 1 ^ 2 = 1 := by
      have hp'm : p' ∈ ℓ := (hline p').mpr ⟨-p 2 / v 2, rfl⟩
      have hℓ' := (mem_linesInZeroLocus_iff _ _).mp hℓ
      have hev := hℓ'.2 hp'm
      simp only [Set.mem_ofPred_eq, eval_quadricDiag, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, one_mul, neg_one_mul, Pi.zero_apply, zero_mul,
        add_zero, hp'2] at hev
      linarith
    have hv'_eq : v' 0 ^ 2 + v' 1 ^ 2 = 1 := by
      simp only [v']; field_simp [hv2_ne]; nlinarith
    have hdot : p' 0 * v' 0 + p' 1 * v' 1 = 0 := by
      have hm : (fun i ↦ p' i + v' i) ∈ ℓ :=
        (hline _).mpr ⟨(-p 2 + 1) / v 2, funext fun i ↦ by simp [p', v']; ring⟩
      have hℓ' := (mem_linesInZeroLocus_iff _ _).mp hℓ
      have hev := hℓ'.2 hm
      simp only [Set.mem_ofPred_eq, eval_quadricDiag, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, one_mul, neg_one_mul, Pi.zero_apply, zero_mul,
        add_zero, hp'2, hv'2] at hev
      nlinarith
    have hdet_sq : (p' 0 * v' 1 - p' 1 * v' 0) ^ 2 = 1 := by nlinarith
    have hdet : p' 0 * v' 1 - p' 1 * v' 0 = 1 ∨ p' 0 * v' 1 - p' 1 * v' 0 = -1 := by
      rcases mul_eq_zero.mp (by linarith :
        (p' 0 * v' 1 - p' 1 * v' 0 - 1) * (p' 0 * v' 1 - p' 1 * v' 0 + 1) = 0) with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hline' (y : Fin 3 → ℝ) : y ∈ ℓ ↔ ∃ t : ℝ, y = fun i ↦ p' i + t * v' i := by
      rw [hline y]
      refine ⟨fun ⟨t, ht⟩ ↦ ⟨(t + p 2 / v 2) * v 2, funext fun i ↦ ?_⟩,
        fun ⟨s, hs⟩ ↦ ⟨-p 2 / v 2 + s / v 2, funext fun i ↦ ?_⟩⟩
      · rw [ht]; simp only [p', v']; field_simp [hv2_ne]; ring
      · rw [hs]; simp only [p', v']; field_simp [hv2_ne]; ring
    rcases hdet with hd | hd
    · refine Or.inl ⟨p' 0, p' 1, hp'_eq, AffineSubspace.ext fun y ↦ ?_⟩
      have hv0 : v' 0 = -p' 1 := calc
        v' 0 = v' 0 * (p' 0 ^ 2 + p' 1 ^ 2) := by rw [hp'_eq, mul_one]
        _ = p' 0 * (p' 0 * v' 0 + p' 1 * v' 1) - p' 1 * (p' 0 * v' 1 - p' 1 * v' 0) := by ring
        _ = -p' 1 := by rw [hdot, hd]; ring
      have hv1 : v' 1 = p' 0 := calc
        v' 1 = v' 1 * (p' 0 ^ 2 + p' 1 ^ 2) := by rw [hp'_eq, mul_one]
        _ = p' 1 * (p' 0 * v' 0 + p' 1 * v' 1) + p' 0 * (p' 0 * v' 1 - p' 1 * v' 0) := by ring
        _ = p' 0 := by rw [hdot, hd]; ring
      rw [hline' y, mem_h1Line_iff]
      constructor
      · rintro ⟨t, rfl⟩; simp [hp'2, hv'2, hv0, hv1]; ring
      · rintro ⟨hy0, hy1⟩; refine ⟨y 2, funext fun i ↦ ?_⟩
        fin_cases i <;> simp [hp'2, hv'2, hv0, hv1, hy0, hy1]; ring
    · refine Or.inr ⟨p' 0, p' 1, hp'_eq, AffineSubspace.ext fun y ↦ ?_⟩
      have hv0 : v' 0 = p' 1 := calc
        v' 0 = v' 0 * (p' 0 ^ 2 + p' 1 ^ 2) := by rw [hp'_eq, mul_one]
        _ = p' 0 * (p' 0 * v' 0 + p' 1 * v' 1) - p' 1 * (p' 0 * v' 1 - p' 1 * v' 0) := by ring
        _ = p' 1 := by rw [hdot, hd]; ring
      have hv1 : v' 1 = -p' 0 := calc
        v' 1 = v' 1 * (p' 0 ^ 2 + p' 1 ^ 2) := by rw [hp'_eq, mul_one]
        _ = p' 1 * (p' 0 * v' 0 + p' 1 * v' 1) + p' 0 * (p' 0 * v' 1 - p' 1 * v' 0) := by ring
        _ = -p' 0 := by rw [hdot, hd]; ring
      rw [hline' y, mem_h2Line_iff]
      constructor
      · rintro ⟨t, rfl⟩; simp [hp'2, hv'2, hv0, hv1]; ring
      · rintro ⟨hy0, hy1⟩; refine ⟨y 2, funext fun i ↦ ?_⟩
        fin_cases i <;> simp [hp'2, hv'2, hv0, hv1, hy0, hy1]; ring
  · rintro _ ⟨u, w, _, rfl⟩
    rw [h1Line, AffineSubspace.direction_mk']
    exact finrank_span_singleton (fun h ↦ by simpa using congrFun h 2)
  · rintro _ ⟨u, w, _, rfl⟩
    rw [h2Line, AffineSubspace.direction_mk']
    exact finrank_span_singleton (fun h ↦ by simpa using congrFun h 2)
  · rintro _ ⟨u, w, _, rfl⟩ _ ⟨u', w', _, rfl⟩ hne
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [SetLike.mem_coe, mem_h1Line_iff] at hx hx'
    have hsq : (1 + x 2 ^ 2) * ((u - u') ^ 2 + (w - w') ^ 2) = 0 := by
      calc (1 + x 2 ^ 2) * ((u - u') ^ 2 + (w - w') ^ 2)
          = ((u - x 2 * w) - (u' - x 2 * w')) ^ 2 +
              ((w + x 2 * u) - (w' + x 2 * u')) ^ 2 := by ring
        _ = 0 := by rw [← hx.1, ← hx'.1, ← hx.2, ← hx'.2]; ring
    have hp : 0 < 1 + x 2 ^ 2 := by positivity
    have h0 := (mul_eq_zero.mp hsq).resolve_left hp.ne'
    have hu : u = u' := by nlinarith
    have hw : w = w' := by nlinarith
    exact hne (by rw [hu, hw])
  · rintro _ ⟨u, w, _, rfl⟩ _ ⟨u', w', _, rfl⟩ hne
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [SetLike.mem_coe, mem_h2Line_iff] at hx hx'
    have hsq : (1 + x 2 ^ 2) * ((u - u') ^ 2 + (w - w') ^ 2) = 0 := by
      calc (1 + x 2 ^ 2) * ((u - u') ^ 2 + (w - w') ^ 2)
          = ((u + x 2 * w) - (u' + x 2 * w')) ^ 2 +
              ((w - x 2 * u) - (w' - x 2 * u')) ^ 2 := by ring
        _ = 0 := by rw [← hx.1, ← hx'.1, ← hx.2, ← hx'.2]; ring
    have hp : 0 < 1 + x 2 ^ 2 := by positivity
    have h0 := (mul_eq_zero.mp hsq).resolve_left hp.ne'
    have hu : u = u' := by nlinarith
    have hw : w = w' := by nlinarith
    exact hne (by rw [hu, hw])
  · rintro _ ⟨u, w, huw, rfl⟩
    have hsub : {ℓ₂ ∈ ℱ₂ | Disjoint (h1Line u w : Set (Fin 3 → ℝ)) ℓ₂} ⊆
        {h2Line (-u) (-w)} := by
      rintro _ ⟨⟨u', w', huw', rfl⟩, hdisj⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hne' : u' ≠ -u ∨ w' ≠ -w := by
        by_contra h0; push Not at h0; exact hne (by rw [h0.1, h0.2])
      obtain ⟨x, hx1, hx2⟩ := h1Line_inter_h2Line huw huw' hne'
      exact Set.disjoint_left.mp hdisj hx1 hx2
    exact ⟨(Set.finite_singleton _).subset hsub,
      (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)⟩
  · rintro _ ⟨u', w', huw', rfl⟩
    have hsub : {ℓ₁ ∈ ℱ₁ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) (h2Line u' w')} ⊆
        {h1Line (-u') (-w')} := by
      rintro _ ⟨⟨u, w, huw, rfl⟩, hdisj⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hne' : u' ≠ -u ∨ w' ≠ -w := by
        by_contra h0; push Not at h0
        exact hne (by rw [show u = -u' by linarith, show w = -w' by linarith])
      obtain ⟨x, hx1, hx2⟩ := h1Line_inter_h2Line huw huw' hne'
      exact Set.disjoint_left.mp hdisj hx1 hx2
    exact ⟨(Set.finite_singleton _).subset hsub,
      (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)⟩
  · have hinj : Function.Injective (fun t : ℝ ↦
        h1Line ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2))) := fun t₁ t₂ h ↦ by
      dsimp only at h
      have hmem : ![(1 - t₁ ^ 2) / (1 + t₁ ^ 2), 2 * t₁ / (1 + t₁ ^ 2), 0] ∈
          h1Line ((1 - t₂ ^ 2) / (1 + t₂ ^ 2)) (2 * t₂ / (1 + t₂ ^ 2)) := by
        rw [← h]; exact mem_h1Line_iff.mpr ⟨by simp, by simp⟩
      rw [mem_h1Line_iff] at hmem
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, sub_zero,
        add_zero] at hmem
      have hp1 : 0 < 1 + t₁ ^ 2 := by positivity
      have hp2 : 0 < 1 + t₂ ^ 2 := by positivity
      have e1 : (1 - t₁ ^ 2) * (1 + t₂ ^ 2) = (1 - t₂ ^ 2) * (1 + t₁ ^ 2) := by
        have := hmem.1; field_simp [hp1.ne', hp2.ne'] at this; linarith
      have e2 : 2 * t₁ * (1 + t₂ ^ 2) = 2 * t₂ * (1 + t₁ ^ 2) := by
        have := hmem.2; field_simp [hp1.ne', hp2.ne'] at this; linarith
      have hsq : t₁ ^ 2 = t₂ ^ 2 := by linear_combination -e1 / 2
      have hdif : 2 * (t₁ - t₂) * (1 + t₁ ^ 2) = 0 := by rw [← hsq] at e2; linarith
      rcases mul_eq_zero.mp hdif with h0 | h0 <;> linarith
    refine Set.infinite_of_injective_forall_mem hinj fun t ↦
      ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2), ?_, rfl⟩
    have hp : 0 < 1 + t ^ 2 := by positivity
    field_simp [hp.ne']; ring
  · have hinj : Function.Injective (fun t : ℝ ↦
        h2Line ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2))) := fun t₁ t₂ h ↦ by
      dsimp only at h
      have hmem : ![(1 - t₁ ^ 2) / (1 + t₁ ^ 2), 2 * t₁ / (1 + t₁ ^ 2), 0] ∈
          h2Line ((1 - t₂ ^ 2) / (1 + t₂ ^ 2)) (2 * t₂ / (1 + t₂ ^ 2)) := by
        rw [← h]; exact mem_h2Line_iff.mpr ⟨by simp, by simp⟩
      rw [mem_h2Line_iff] at hmem
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero,
        sub_zero] at hmem
      have hp1 : 0 < 1 + t₁ ^ 2 := by positivity
      have hp2 : 0 < 1 + t₂ ^ 2 := by positivity
      have e1 : (1 - t₁ ^ 2) * (1 + t₂ ^ 2) = (1 - t₂ ^ 2) * (1 + t₁ ^ 2) := by
        have := hmem.1; field_simp [hp1.ne', hp2.ne'] at this; linarith
      have e2 : 2 * t₁ * (1 + t₂ ^ 2) = 2 * t₂ * (1 + t₁ ^ 2) := by
        have := hmem.2; field_simp [hp1.ne', hp2.ne'] at this; linarith
      have hsq : t₁ ^ 2 = t₂ ^ 2 := by linear_combination -e1 / 2
      have hdif : 2 * (t₁ - t₂) * (1 + t₁ ^ 2) = 0 := by rw [← hsq] at e2; linarith
      rcases mul_eq_zero.mp hdif with h0 | h0 <;> linarith
    refine Set.infinite_of_injective_forall_mem hinj fun t ↦
      ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2), ?_, rfl⟩
    have hp : 0 < 1 + t ^ 2 := by positivity
    field_simp [hp.ne']; ring

/-- Canonical `(1, 1, -1)` quadrics `x₀² + x₁² - x₂² + c = 0` satisfy `QuadricLineClass`
(cone when `c = 0`, two-sheet hyperboloid when `c > 0`, one-sheet hyperboloid when `c < 0`). -/
theorem quadricLineClass_hyperboloid (c : ℝ) :
    QuadricLineClass (quadricDiag ![1, 1, -1] 0 c) := by
  by_cases hc0 : c = 0
  · subst hc0
    refine Or.inr (Or.inr (Or.inl ⟨0, fun ℓ hℓ ↦ ?_⟩))
    obtain ⟨p, v, hp, hv_ne, _, hline, hv2, hv1, h0⟩ := quadricDiag_line_eqs hℓ
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, neg_one_mul, zero_mul, add_zero, Pi.zero_apply] at hv2 hv1 h0
    have hv2_ne : v 2 ≠ 0 := fun hz ↦ hv_ne (funext fun i ↦ by
      fin_cases i <;> dsimp <;> nlinarith)
    have hsq : (p 2 * v 0 - p 0 * v 2) ^ 2 + (p 2 * v 1 - p 1 * v 2) ^ 2 = 0 := by
      calc (p 2 * v 0 - p 0 * v 2) ^ 2 + (p 2 * v 1 - p 1 * v 2) ^ 2
          = p 2 ^ 2 * (v 0 ^ 2 + v 1 ^ 2) - p 2 * v 2 * (2 * p 0 * v 0 + 2 * p 1 * v 1) +
              v 2 ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by ring
        _ = p 2 ^ 2 * v 2 ^ 2 - p 2 * v 2 * (2 * p 2 * v 2) + v 2 ^ 2 * p 2 ^ 2 := by
              rw [show v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2 by linarith,
                show 2 * p 0 * v 0 + 2 * p 1 * v 1 = 2 * p 2 * v 2 by linarith,
                show p 0 ^ 2 + p 1 ^ 2 = p 2 ^ 2 by linarith]
        _ = 0 := by ring
    have he0 : p 0 = p 2 / v 2 * v 0 := by
      have : p 2 * v 0 - p 0 * v 2 = 0 := by nlinarith
      field_simp [hv2_ne]; linarith
    have he1 : p 1 = p 2 / v 2 * v 1 := by
      have : p 2 * v 1 - p 1 * v 2 = 0 := by nlinarith
      field_simp [hv2_ne]; linarith
    refine (hline 0).mpr ⟨-p 2 / v 2, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [he0, he1, hv2_ne] <;> ring
  · by_cases hpos : 0 < c
    · refine Or.inl ?_
      have hempty : linesInZeroLocus (quadricDiag ![1, 1, -1] 0 c) = ∅ := by
        ext ℓ; simp only [Set.mem_empty_iff_false, iff_false]
        intro hℓ
        obtain ⟨p, v, _, hv_ne, _, _, hv2, hv1, h0⟩ := quadricDiag_line_eqs hℓ
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_mul, neg_one_mul, zero_mul, add_zero, Pi.zero_apply] at hv2 hv1 h0
        have hv2_ne : v 2 ≠ 0 := fun hz ↦ hv_ne (funext fun i ↦ by
          fin_cases i <;> dsimp <;> nlinarith)
        have hsq : (p 2 * v 0 - p 0 * v 2) ^ 2 + (p 2 * v 1 - p 1 * v 2) ^ 2 = -c * v 2 ^ 2 := by
          calc (p 2 * v 0 - p 0 * v 2) ^ 2 + (p 2 * v 1 - p 1 * v 2) ^ 2
              = p 2 ^ 2 * (v 0 ^ 2 + v 1 ^ 2) - p 2 * v 2 * (2 * p 0 * v 0 + 2 * p 1 * v 1) +
                  v 2 ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by ring
            _ = p 2 ^ 2 * v 2 ^ 2 - p 2 * v 2 * (2 * p 2 * v 2) +
                  v 2 ^ 2 * (p 2 ^ 2 - c) := by
                  rw [show v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2 by linarith,
                    show 2 * p 0 * v 0 + 2 * p 1 * v 1 = 2 * p 2 * v 2 by linarith,
                    show p 0 ^ 2 + p 1 ^ 2 = p 2 ^ 2 - c by linarith]
            _ = -c * v 2 ^ 2 := by ring
        have hneg : -c * v 2 ^ 2 < 0 := by
          have : 0 < c * v 2 ^ 2 := mul_pos hpos (sq_pos_of_ne_zero hv2_ne)
          linarith
        nlinarith [sq_nonneg (p 2 * v 0 - p 0 * v 2), sq_nonneg (p 2 * v 1 - p 1 * v 2)]
      rw [hempty]; exact ⟨Set.finite_empty, by simp⟩
    · have hneg : 0 < -c := by
        rcases lt_trichotomy c 0 with h | h | h <;> first | linarith | contradiction
      let s := Real.sqrt (-c)
      have hs : 0 < s := Real.sqrt_pos.mpr hneg
      have hs2 : s ^ 2 = -c := Real.sq_sqrt hneg.le
      let M : Matrix (Fin 3) (Fin 3) ℝ := s • 1
      let N : Matrix (Fin 3) (Fin 3) ℝ := s⁻¹ • 1
      have hMN : M * N = 1 := by simp [M, N, hs.ne']
      have hNM : N * M = 1 := by simp [M, N, hs.ne']
      refine quadricLineClass_of_affineSubst M N hMN hNM 0 ?_
      refine quadricLineClass_of_C_mul (r := (-c)⁻¹) (inv_ne_zero hneg.ne') ?_
      have heq : MvPolynomial.C (-c)⁻¹ * affineSubst M 0 (quadricDiag ![1, 1, -1] 0 c) =
          quadricDiag ![1, 1, -1] 0 (-1) := by
        apply MvPolynomial.funext; intro x
        simp only [map_mul, MvPolynomial.eval_C, eval_affineSubst, eval_quadricDiag,
          Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_mul, neg_one_mul, Pi.zero_apply, zero_mul, add_zero, M, Matrix.smul_mulVec,
          Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
        calc (-c)⁻¹ * ((s * x 0) ^ 2 + (s * x 1) ^ 2 + -(s * x 2) ^ 2 + c)
            = (-c)⁻¹ * (s ^ 2 * (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2) + c) := by ring
          _ = (-c)⁻¹ * ((-c) * (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2) + c) := by rw [hs2]
          _ = x 0 ^ 2 + x 1 ^ 2 + -x 2 ^ 2 + -1 := by field_simp [hneg.ne']; ring
      rw [heq]
      exact quadricLineClass_hyperboloid_unit

private lemma not_isUnit_linear_mv {a : Fin 3 → ℝ} {c : ℝ} (ha : a ≠ 0) :
    ¬ IsUnit ((∑ i : Fin 3, MvPolynomial.C (a i) * MvPolynomial.X i) + MvPolynomial.C c) := by
  let L : MvPolynomial (Fin 3) ℝ :=
    (∑ i : Fin 3, MvPolynomial.C (a i) * MvPolynomial.X i) + MvPolynomial.C c
  have hL_ne : L ≠ 0 := fun h0 ↦ ha <| funext fun i ↦ by
    have hv0 := congrArg (MvPolynomial.eval (0 : Fin 3 → ℝ)) h0
    have hvi := congrArg (MvPolynomial.eval (Pi.single i 1)) h0
    simp only [L, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, mul_zero, sum_const_zero, zero_add, map_zero] at hv0 hvi
    have hs : (∑ j : Fin 3, a j * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) = a i := by
      rw [Fintype.sum_eq_single i]
      · simp
      · intro j hj; simp [Pi.single_eq_of_ne hj]
    rw [hs, hv0, add_zero] at hvi
    exact hvi
  intro hu
  have h0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hL_ne).mp hu
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  apply ha; funext i; change a i = 0
  have hv0 := congrArg (MvPolynomial.eval (0 : Fin 3 → ℝ)) hc
  have hvi := congrArg (MvPolynomial.eval (Pi.single i 1)) hc
  simp only [L, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Pi.zero_apply, mul_zero, sum_const_zero, zero_add] at hv0 hvi
  have hs : (∑ j : Fin 3, a j * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) = a i := by
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hj; simp [Pi.single_eq_of_ne hj]
  rw [hs] at hvi
  have hzero : a i + c = c := hvi.trans hv0.symm
  linarith

/-- Canonical `(1, 1, 0)` quadrics `x₀² + x₁² + b₂ x₂ + c = 0` satisfy `QuadricLineClass`
(elliptic paraboloid or elliptic cylinder). -/
theorem quadricLineClass_elliptic_cyl (b₂ c : ℝ) :
    QuadricLineClass (quadricDiag ![1, 1, 0] ![0, 0, b₂] c) := by
  by_cases hb : b₂ ≠ 0
  · refine Or.inl ?_
    have hempty : linesInZeroLocus (quadricDiag ![1, 1, 0] ![0, 0, b₂] c) = ∅ := by
      ext ℓ; simp only [Set.mem_empty_iff_false, iff_false]
      intro hℓ
      obtain ⟨p, v, _, hv_ne, _, _, hv2, hv1, _⟩ := quadricDiag_line_eqs hℓ
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_mul, zero_mul, add_zero] at hv2 hv1
      have hv0 : v 0 = 0 := by nlinarith
      have hv1' : v 1 = 0 := by nlinarith
      rw [hv0, hv1'] at hv1
      have hv2' : v 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hb
      exact hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hempty]; exact ⟨Set.finite_empty, by simp⟩
  · push Not at hb; subst hb
    by_cases hc : 0 < c
    · refine Or.inl ?_
      have hempty : linesInZeroLocus (quadricDiag ![1, 1, 0] ![0, 0, 0] c) = ∅ := by
        ext ℓ; simp only [Set.mem_empty_iff_false, iff_false]
        intro hℓ
        obtain ⟨_, _, _, _, _, _, _, _, h0⟩ := quadricDiag_line_eqs hℓ
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_mul, zero_mul, add_zero] at h0
        nlinarith
      rw [hempty]; exact ⟨Set.finite_empty, by simp⟩
    · by_cases hc0 : c = 0
      · subst hc0
        refine Or.inl ?_
        let zAxis : AffineSubspace ℝ (Fin 3 → ℝ) := AffineSubspace.mk' 0 (ℝ ∙ ![0, 0, 1])
        have hsub : linesInZeroLocus (quadricDiag ![1, 1, 0] ![0, 0, 0] 0) ⊆ {zAxis} := by
          intro ℓ hℓ
          rw [Set.mem_singleton_iff]
          obtain ⟨p, v, _, hv_ne, hdir, hline, hv2, _, h0⟩ := quadricDiag_line_eqs hℓ
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            one_mul, zero_mul, add_zero] at hv2 h0
          have hv0 : v 0 = 0 := by nlinarith
          have hv1 : v 1 = 0 := by nlinarith
          have hp0 : p 0 = 0 := by nlinarith
          have hp1 : p 1 = 0 := by nlinarith
          have hv2_ne : v 2 ≠ 0 := fun h ↦ hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
          refine AffineSubspace.ext fun y ↦ ?_
          dsimp only [zAxis]
          rw [hline y, AffineSubspace.mem_mk']
          simp only [Submodule.mem_span_singleton, vsub_eq_sub, sub_zero]
          constructor
          · rintro ⟨t, rfl⟩; refine ⟨p 2 + t * v 2, funext fun i ↦ ?_⟩
            fin_cases i <;> simp [hp0, hp1, hv0, hv1]
          · rintro ⟨s, hs⟩; refine ⟨(s - p 2) / v 2, funext fun i ↦ ?_⟩
            have hi := congrFun hs i
            fin_cases i
            · dsimp at hi ⊢; rw [hp0, hv0]; linarith
            · dsimp at hi ⊢; rw [hp1, hv1]; linarith
            · dsimp at hi ⊢; rw [← hi]; field_simp [hv2_ne]; ring
        exact ⟨(Set.finite_singleton _).subset hsub,
          (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)⟩
      · refine Or.inr (Or.inl ⟨![0, 0, 1], fun h ↦ by simpa using congrFun h 2, fun ℓ hℓ ↦ ?_⟩)
        obtain ⟨_, v, _, hv_ne, hdir, _, hv2, _, _⟩ := quadricDiag_line_eqs hℓ
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_mul, zero_mul, add_zero] at hv2
        have hv0 : v 0 = 0 := by nlinarith
        have hv1 : v 1 = 0 := by nlinarith
        have hv2_ne : v 2 ≠ 0 := fun h ↦ hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
        have hv_in : v ∈ ℝ ∙ ![0, 0, (1 : ℝ)] := Submodule.mem_span_singleton.mpr
          ⟨v 2, funext fun i ↦ by fin_cases i <;> simp [hv0, hv1]⟩
        rw [hdir]
        exact Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_in))
          ((finrank_span_singleton hv_ne).trans
            (finrank_span_singleton (fun h ↦ by simpa using congrFun h 2)).symm)

private noncomputable def hpLine1 (a : ℝ) : AffineSubspace ℝ (Fin 3 → ℝ) :=
  AffineSubspace.mk' ![a, 0, a ^ 2] (ℝ ∙ ![1, 1, 2 * a])

private noncomputable def hpLine2 (b : ℝ) : AffineSubspace ℝ (Fin 3 → ℝ) :=
  AffineSubspace.mk' ![b, 0, b ^ 2] (ℝ ∙ ![1, -1, 2 * b])

private lemma mem_hpLine1_iff {a : ℝ} {x : Fin 3 → ℝ} :
    x ∈ hpLine1 a ↔ x 0 - x 1 = a ∧ x 2 = a * (x 0 + x 1) := by
  rw [hpLine1, AffineSubspace.mem_mk']
  simp only [Submodule.mem_span_singleton, vsub_eq_sub]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrFun ht 0; have h1 := congrFun ht 1; have h2 := congrFun ht 2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have ht_eq : t = x 1 := by linarith
    subst ht_eq
    refine ⟨by linarith, ?_⟩
    calc x 2 = x 1 * (2 * a) + a ^ 2 := by linarith
      _ = a * ((a + x 1) + x 1) := by ring
      _ = a * (x 0 + x 1) := by rw [show a + x 1 = x 0 by linarith]
  · rintro ⟨h01, h2⟩
    refine ⟨x 1, funext fun i ↦ ?_⟩
    fin_cases i
    · change x 1 * 1 = x 0 - a; linarith
    · change x 1 * 1 = x 1 - 0; ring
    · change x 1 * (2 * a) = x 2 - a ^ 2
      calc x 1 * (2 * a) = a * ((a + x 1) + x 1) - a ^ 2 := by ring
        _ = a * (x 0 + x 1) - a ^ 2 := by rw [show a + x 1 = x 0 by linarith]
        _ = x 2 - a ^ 2 := by rw [h2]

private lemma mem_hpLine2_iff {b : ℝ} {x : Fin 3 → ℝ} :
    x ∈ hpLine2 b ↔ x 0 + x 1 = b ∧ x 2 = b * (x 0 - x 1) := by
  rw [hpLine2, AffineSubspace.mem_mk']
  simp only [Submodule.mem_span_singleton, vsub_eq_sub]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrFun ht 0; have h1 := congrFun ht 1; have h2 := congrFun ht 2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have ht_eq : t = -x 1 := by linarith
    subst ht_eq
    refine ⟨by linarith, ?_⟩
    calc x 2 = -x 1 * (2 * b) + b ^ 2 := by linarith
      _ = b * ((b - x 1) - x 1) := by ring
      _ = b * (x 0 - x 1) := by rw [show b - x 1 = x 0 by linarith]
  · rintro ⟨h01, h2⟩
    refine ⟨-x 1, funext fun i ↦ ?_⟩
    fin_cases i
    · change -x 1 * 1 = x 0 - b; linarith
    · change -x 1 * -1 = x 1 - 0; ring
    · change -x 1 * (2 * b) = x 2 - b ^ 2
      calc -x 1 * (2 * b) = b * ((b - x 1) - x 1) - b ^ 2 := by ring
        _ = b * (x 0 - x 1) - b ^ 2 := by rw [show b - x 1 = x 0 by linarith]
        _ = x 2 - b ^ 2 := by rw [h2]

private lemma quadricLineClass_hyperbolic_paraboloid :
    QuadricLineClass (quadricDiag ![1, -1, 0] ![0, 0, -1] 0) := by
  let ℱ₁ : Set (AffineSubspace ℝ (Fin 3 → ℝ)) := {ℓ | ∃ a : ℝ, ℓ = hpLine1 a}
  let ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)) := {ℓ | ∃ b : ℝ, ℓ = hpLine2 b}
  refine Or.inr (Or.inr (Or.inr ⟨ℱ₁, ℱ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))
  · intro ℓ hℓ
    obtain ⟨p, v, _, hv_ne, _, hline, hv2, hv1, h0⟩ := quadricDiag_line_eqs hℓ
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, neg_one_mul, zero_mul, add_zero] at hv2 hv1 h0
    have hv0_ne : v 0 ≠ 0 := fun h ↦ by
      have hv1z : v 1 = 0 := by rw [h] at hv2; nlinarith
      have hv2z : v 2 = 0 := by
        simp only [h, hv1z, mul_zero, add_zero, zero_add] at hv1; linarith
      exact hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
    rcases mul_eq_zero.mp (by linarith : (v 1 - v 0) * (v 1 + v 0) = 0) with hs | hs
    · have hv10 : v 1 = v 0 := by linarith
      have hv20 : v 2 = 2 * (p 0 - p 1) * v 0 := by rw [hv10] at hv1; linarith
      refine Or.inl ⟨p 0 - p 1, AffineSubspace.ext fun y ↦ ?_⟩
      rw [hline y, mem_hpLine1_iff]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨by dsimp only; rw [hv10]; ring, ?_⟩
        dsimp only
        calc p 2 + t * v 2
            = (p 0 ^ 2 - p 1 ^ 2) + t * (2 * (p 0 - p 1) * v 0) := by
              rw [hv20, show p 2 = p 0 ^ 2 - p 1 ^ 2 by linarith]
          _ = (p 0 - p 1) * ((p 0 + t * v 0) + (p 1 + t * v 0)) := by ring
          _ = (p 0 - p 1) * ((p 0 + t * v 0) + (p 1 + t * v 1)) := by rw [hv10]
      · rintro ⟨hy01, hy2⟩
        refine ⟨(y 0 - p 0) / v 0, funext fun i ↦ ?_⟩
        fin_cases i
        · dsimp; field_simp [hv0_ne]; ring
        · dsimp; rw [hv10]; field_simp [hv0_ne]; linarith
        · dsimp; rw [hv20]; field_simp [hv0_ne]
          symm
          calc p 2 + (y 0 - p 0) * 2 * (p 0 - p 1)
              = (p 0 ^ 2 - p 1 ^ 2) + (y 0 - p 0) * (2 * (p 0 - p 1)) := by
                rw [show p 2 = p 0 ^ 2 - p 1 ^ 2 by linarith]; ring
            _ = (p 0 - p 1) * (y 0 + (y 0 - (p 0 - p 1))) := by ring
            _ = (p 0 - p 1) * (y 0 + y 1) := by rw [show y 0 - (p 0 - p 1) = y 1 by linarith]
            _ = y 2 := by rw [← hy2]
    · have hv10 : v 1 = -v 0 := by linarith
      have hv20 : v 2 = 2 * (p 0 + p 1) * v 0 := by rw [hv10] at hv1; linarith
      refine Or.inr ⟨p 0 + p 1, AffineSubspace.ext fun y ↦ ?_⟩
      rw [hline y, mem_hpLine2_iff]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨by dsimp only; rw [hv10]; ring, ?_⟩
        dsimp only
        calc p 2 + t * v 2
            = (p 0 ^ 2 - p 1 ^ 2) + t * (2 * (p 0 + p 1) * v 0) := by
              rw [hv20, show p 2 = p 0 ^ 2 - p 1 ^ 2 by linarith]
          _ = (p 0 + p 1) * ((p 0 + t * v 0) - (p 1 + t * (-v 0))) := by ring
          _ = (p 0 + p 1) * ((p 0 + t * v 0) - (p 1 + t * v 1)) := by rw [hv10]
      · rintro ⟨hy01, hy2⟩
        refine ⟨(y 0 - p 0) / v 0, funext fun i ↦ ?_⟩
        fin_cases i
        · dsimp; field_simp [hv0_ne]; ring
        · dsimp; rw [hv10]; field_simp [hv0_ne]; linarith
        · dsimp; rw [hv20]; field_simp [hv0_ne]
          symm
          calc p 2 + (y 0 - p 0) * 2 * (p 0 + p 1)
              = (p 0 ^ 2 - p 1 ^ 2) + (y 0 - p 0) * (2 * (p 0 + p 1)) := by
                rw [show p 2 = p 0 ^ 2 - p 1 ^ 2 by linarith]; ring
            _ = (p 0 + p 1) * (y 0 - ((p 0 + p 1) - y 0)) := by ring
            _ = (p 0 + p 1) * (y 0 - y 1) := by rw [show (p 0 + p 1) - y 0 = y 1 by linarith]
            _ = y 2 := by rw [← hy2]
  · rintro _ ⟨a, rfl⟩
    rw [hpLine1, AffineSubspace.direction_mk']
    exact finrank_span_singleton (fun h ↦ by simpa using congrFun h 0)
  · rintro _ ⟨b, rfl⟩
    rw [hpLine2, AffineSubspace.direction_mk']
    exact finrank_span_singleton (fun h ↦ by simpa using congrFun h 0)
  · rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ hne
    rw [Set.disjoint_left]; intro x hx hx'
    rw [SetLike.mem_coe, mem_hpLine1_iff] at hx hx'
    exact hne (by rw [show a = a' by linarith])
  · rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ hne
    rw [Set.disjoint_left]; intro x hx hx'
    rw [SetLike.mem_coe, mem_hpLine2_iff] at hx hx'
    exact hne (by rw [show b = b' by linarith])
  · rintro _ ⟨a, rfl⟩
    have hempty : {ℓ₂ ∈ ℱ₂ | Disjoint (hpLine1 a : Set (Fin 3 → ℝ)) ℓ₂} = ∅ := by
      ext m; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨b, rfl⟩, hd⟩
      let x : Fin 3 → ℝ := ![(a + b) / 2, (b - a) / 2, a * b]
      have h1 : x ∈ hpLine1 a := mem_hpLine1_iff.mpr (by dsimp [x]; constructor <;> ring)
      have h2 : x ∈ hpLine2 b := mem_hpLine2_iff.mpr (by dsimp [x]; constructor <;> ring)
      exact Set.disjoint_left.mp hd h1 h2
    rw [hempty]; exact ⟨Set.finite_empty, by simp⟩
  · rintro _ ⟨b, rfl⟩
    have hempty : {ℓ₁ ∈ ℱ₁ | Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) (hpLine2 b)} = ∅ := by
      ext m; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨a, rfl⟩, hd⟩
      let x : Fin 3 → ℝ := ![(a + b) / 2, (b - a) / 2, a * b]
      have h1 : x ∈ hpLine1 a := mem_hpLine1_iff.mpr (by dsimp [x]; constructor <;> ring)
      have h2 : x ∈ hpLine2 b := mem_hpLine2_iff.mpr (by dsimp [x]; constructor <;> ring)
      exact Set.disjoint_left.mp hd h1 h2
    rw [hempty]; exact ⟨Set.finite_empty, by simp⟩
  · refine Set.infinite_of_injective_forall_mem (fun a₁ a₂ h ↦ ?_) fun a ↦ ⟨a, rfl⟩
    have hm : ![a₁, 0, a₁ ^ 2] ∈ hpLine1 a₂ := by
      rw [← show hpLine1 a₁ = hpLine1 a₂ from h]
      exact mem_hpLine1_iff.mpr ⟨by simp, by simp; ring⟩
    rw [mem_hpLine1_iff] at hm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hm
    linarith
  · refine Set.infinite_of_injective_forall_mem (fun b₁ b₂ h ↦ ?_) fun b ↦ ⟨b, rfl⟩
    have hm : ![b₁, 0, b₁ ^ 2] ∈ hpLine2 b₂ := by
      rw [← show hpLine2 b₁ = hpLine2 b₂ from h]
      exact mem_hpLine2_iff.mpr ⟨by simp, by simp; ring⟩
    rw [mem_hpLine2_iff] at hm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hm
    linarith

/-- Irreducible `(1, -1, 0)` quadrics `x₀² - x₁² + b₂ x₂ + c = 0` satisfy `QuadricLineClass`
(hyperbolic cylinder or hyperbolic paraboloid). -/
theorem quadricLineClass_hyperbolic {b₂ c : ℝ}
    (hIrr : Irreducible (quadricDiag ![1, -1, 0] ![0, 0, b₂] c)) :
    QuadricLineClass (quadricDiag ![1, -1, 0] ![0, 0, b₂] c) := by
  by_cases hb : b₂ = 0
  · subst hb
    by_cases hc : c = 0
    · subst hc
      exfalso
      let F₁ := (∑ i : Fin 3, MvPolynomial.C (![1, -1, 0] i) * MvPolynomial.X i) +
        MvPolynomial.C (0 : ℝ)
      let F₂ := (∑ i : Fin 3, MvPolynomial.C (![1, 1, 0] i) * MvPolynomial.X i) +
        MvPolynomial.C (0 : ℝ)
      have hfac : quadricDiag ![1, -1, 0] ![0, 0, 0] 0 = F₁ * F₂ := by
        apply MvPolynomial.funext; intro x
        simp [F₁, F₂, eval_quadricDiag, Fin.sum_univ_three]; ring
      rw [hfac] at hIrr
      rcases hIrr.isUnit_or_isUnit rfl with hu | hu
      · exact not_isUnit_linear_mv (a := ![1, -1, 0]) (c := 0)
          (fun h ↦ by simpa using congrFun h 0) hu
      · exact not_isUnit_linear_mv (a := ![1, 1, 0]) (c := 0)
          (fun h ↦ by simpa using congrFun h 0) hu
    · refine Or.inr (Or.inl ⟨![0, 0, 1], fun h ↦ by simpa using congrFun h 2, fun ℓ hℓ ↦ ?_⟩)
      obtain ⟨p, v, _, hv_ne, hdir, _, hv2, hv1, h0⟩ := quadricDiag_line_eqs hℓ
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_mul, neg_one_mul, zero_mul, add_zero] at hv2 hv1 h0
      have hv0 : v 0 = 0 := by
        by_contra h0ne
        rcases mul_eq_zero.mp (by linarith : (v 1 - v 0) * (v 1 + v 0) = 0) with hs | hs
        · have hv10 : v 1 = v 0 := by linarith
          have hp01 : p 0 = p 1 := by
            have : 2 * (p 0 - p 1) * v 0 = 0 := by rw [hv10] at hv1; linarith
            linarith [(mul_eq_zero.mp this).resolve_right h0ne]
          rw [hp01] at h0; exact hc (by linarith)
        · have hv10 : v 1 = -v 0 := by linarith
          have hp01 : p 0 = -p 1 := by
            have : 2 * (p 0 + p 1) * v 0 = 0 := by rw [hv10] at hv1; linarith
            linarith [(mul_eq_zero.mp this).resolve_right h0ne]
          rw [hp01] at h0; exact hc (by linarith)
      have hv1' : v 1 = 0 := sq_eq_zero_iff.mp (by rw [hv0] at hv2; linarith)
      have hv2_ne : v 2 ≠ 0 := fun h ↦ hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
      have hv_in : v ∈ ℝ ∙ ![0, 0, (1 : ℝ)] := Submodule.mem_span_singleton.mpr
        ⟨v 2, funext fun i ↦ by fin_cases i <;> simp [hv0, hv1']⟩
      rw [hdir]
      exact Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_in))
        ((finrank_span_singleton hv_ne).trans
          (finrank_span_singleton (fun h ↦ by simpa using congrFun h 2)).symm)
  · let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -b₂⁻¹]
    let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -b₂]
    let v₀ : Fin 3 → ℝ := ![0, 0, -c * b₂⁻¹]
    have hMN : M * N = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, N, hb]
    have hNM : N * M = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, N, hb]
    refine quadricLineClass_of_affineSubst M N hMN hNM v₀ ?_
    have heq : affineSubst M v₀ (quadricDiag ![1, -1, 0] ![0, 0, b₂] c) =
        quadricDiag ![1, -1, 0] ![0, 0, -1] 0 := by
      apply MvPolynomial.funext; intro x
      simp only [eval_affineSubst, eval_quadricDiag, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, one_mul, neg_one_mul, zero_mul, add_zero,
        Pi.add_apply, M, v₀, Matrix.mulVec_diagonal]
      field_simp [hb]; ring
    rw [heq]
    exact quadricLineClass_hyperbolic_paraboloid

/-- Irreducible `(1, 0, 0)` quadrics `x₀² + b₁ x₁ + b₂ x₂ + c = 0` satisfy `QuadricLineClass`
(parabolic cylinder when `(b₁, b₂) ≠ (0, 0)`, empty real locus when `b₁ = b₂ = 0` and `0 < c`,
or impossible when reducible). -/
theorem quadricLineClass_parabolic_cyl {b₁ b₂ c : ℝ}
    (hIrr : Irreducible (quadricDiag ![1, 0, 0] ![0, b₁, b₂] c)) :
    QuadricLineClass (quadricDiag ![1, 0, 0] ![0, b₁, b₂] c) := by
  by_cases hb : b₁ = 0 ∧ b₂ = 0
  · obtain ⟨rfl, rfl⟩ := hb
    by_cases hc : 0 < c
    · refine Or.inl ?_
      have hempty : linesInZeroLocus (quadricDiag ![1, 0, 0] ![0, 0, 0] c) = ∅ := by
        ext ℓ; simp only [Set.mem_empty_iff_false, iff_false]
        intro hℓ
        obtain ⟨_, _, _, _, _, _, _, _, h0⟩ := quadricDiag_line_eqs hℓ
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_mul, zero_mul, add_zero] at h0
        nlinarith
      rw [hempty]; exact ⟨Set.finite_empty, by simp⟩
    · exfalso
      have hc_le : c ≤ 0 := le_of_not_gt hc
      let s := Real.sqrt (-c)
      have hs2 : s ^ 2 = -c := Real.sq_sqrt (by linarith)
      let F₁ := (∑ i : Fin 3, MvPolynomial.C (![1, 0, 0] i) * MvPolynomial.X i) +
        MvPolynomial.C (-s)
      let F₂ := (∑ i : Fin 3, MvPolynomial.C (![1, 0, 0] i) * MvPolynomial.X i) +
        MvPolynomial.C s
      have hfac : quadricDiag ![1, 0, 0] ![0, 0, 0] c = F₁ * F₂ := by
        apply MvPolynomial.funext; intro x
        simp only [F₁, F₂, eval_quadricDiag, map_mul, map_add, MvPolynomial.eval_X,
          MvPolynomial.eval_C, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, one_mul, zero_mul, add_zero]
        linarith [show (x 0 + -s) * (x 0 + s) = x 0 ^ 2 - s ^ 2 by ring]
      rw [hfac] at hIrr
      rcases hIrr.isUnit_or_isUnit rfl with hu | hu
      · exact not_isUnit_linear_mv (a := ![1, 0, 0]) (c := -s)
          (fun h ↦ by simpa using congrFun h 0) hu
      · exact not_isUnit_linear_mv (a := ![1, 0, 0]) (c := s)
          (fun h ↦ by simpa using congrFun h 0) hu
  · have hb_ne : b₁ ≠ 0 ∨ b₂ ≠ 0 := not_and_or.mp hb
    let dir : Fin 3 → ℝ := ![0, -b₂, b₁]
    have hdir_ne : dir ≠ 0 := fun h ↦ by
      rcases hb_ne with h1 | h2
      · exact h1 (by simpa [dir] using congrFun h 2)
      · exact h2 (neg_eq_zero.mp (by simpa [dir] using congrFun h 1))
    refine Or.inr (Or.inl ⟨dir, hdir_ne, fun ℓ hℓ ↦ ?_⟩)
    obtain ⟨_, v, _, hv_ne, hdir, _, hv2, hv1, _⟩ := quadricDiag_line_eqs hℓ
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, zero_mul, add_zero] at hv2 hv1
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp hv2
    have hv_dot : b₁ * v 1 + b₂ * v 2 = 0 := by
      simp only [hv0, mul_zero, zero_add] at hv1; linarith
    have hv_in : v ∈ ℝ ∙ dir := by
      rw [Submodule.mem_span_singleton]
      rcases hb_ne with h1 | h2
      · refine ⟨v 2 / b₁, funext fun i ↦ ?_⟩
        fin_cases i
        · dsimp [dir]; simp [hv0]
        · dsimp [dir]; field_simp [h1]; linarith
        · dsimp [dir]; field_simp [h1]
      · refine ⟨-(v 1 / b₂), funext fun i ↦ ?_⟩
        fin_cases i
        · dsimp [dir]; simp [hv0]
        · dsimp [dir]; field_simp [h2]
        · dsimp [dir]; field_simp [h2]; linarith
    rw [hdir]
    exact Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_in))
      ((finrank_span_singleton hv_ne).trans (finrank_span_singleton hdir_ne).symm)

end PaperLib.PlanarIncidence.PolynomialPartitionCore
