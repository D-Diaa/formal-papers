/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Loop
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import TauCeti.Algebra.Lie.Free.Grading
public import TauCeti.Algebra.Lie.Graded.Quotient
public import TauCeti.Algebra.Lie.Presentation.Serre.Triangular
public import TauCeti.Algebra.Lie.UniversalEnveloping.Grading
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.RingTheory.DividedPowers.Associative

import TauCeti.Algebra.Module.Rat

/-!
# Root-Lattice Grading of a Serre Presentation

For a finite index set `B` and integer matrix `A : Matrix B B ℤ`, this module constructs the
`B →₀ ℤ`-grading of the Serre-presented Lie algebra `L = Matrix.ToLieAlgebra ℚ A` and its
universal enveloping algebra `U = UniversalEnvelopingAlgebra ℚ L`, assigning degree `0` to `Hᵢ`,
`Finsupp.single i 1` to `Eᵢ`, and `-Finsupp.single i 1` to `Fᵢ`. The triangular Lie subalgebras
and simple-root complement `serreNPlusExcluding` built from this grading are developed downstream
in `KostantTriangular.TriangularSubalgebras`.

Using the homogeneous quotient grading of `FreeLieAlgebra ℚ (CartanMatrix.Generators B)` by the
homogeneous Serre ideal `CartanMatrix.Relations.toIdeal ℚ A`, we establish the internal
`B →₀ ℤ`-gradings `serreLieDeg A` on `L` and `serreUEADeg A` on `U` (`isInternal_serreLieDeg`,
`isInternal_serreUEADeg`), together with `GradedLieAlgebra` and `GradedAlgebra` instances and the
root-degree predicates `IsPositiveRootDeg`, `IsNegativeRootDeg`, and `IsPositiveRootDegExcluding`.

## Main declarations

* `AlgebraicGeometry.Parahoric.serreGenDeg`: generator degree map on `CartanMatrix.Generators B`.
* `AlgebraicGeometry.Parahoric.IsPositiveRootDeg`, `AlgebraicGeometry.Parahoric.IsNegativeRootDeg`,
  `AlgebraicGeometry.Parahoric.natToIntRootDeg`,
  `AlgebraicGeometry.Parahoric.IsPositiveRootDegExcluding`: positive, negative, and simple-root
  excluded root-degree predicates on `B →₀ ℤ`.
* `AlgebraicGeometry.Parahoric.serreLieDeg`: the `(B →₀ ℤ)`-grading of `Matrix.ToLieAlgebra ℚ A`.
* `AlgebraicGeometry.Parahoric.isInternal_serreLieDeg`: `DirectSum.IsInternal (serreLieDeg A)`.
* `AlgebraicGeometry.Parahoric.serreUEADeg`: the `(B →₀ ℤ)`-grading of
  `UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)`.
* `AlgebraicGeometry.Parahoric.isInternal_serreUEADeg`: `DirectSum.IsInternal (serreUEADeg A)`.
-/

public section

open scoped DirectSum

namespace AlgebraicGeometry.Parahoric

open CartanMatrix LieAlgebra LieSubalgebra TauCeti

section RootDegrees

variable {B : Type}

/-- The `(B →₀ ℤ)`-degree of a Serre generator: `0` for `Hᵢ`, `single i 1` for `Eᵢ`, and
`-single i 1` for `Fᵢ`. -/
noncomputable def serreGenDeg : Generators B → (B →₀ ℤ)
  | .H _ => 0
  | .E i => Finsupp.single i 1
  | .F i => -Finsupp.single i 1

@[simp]
theorem serreGenDeg_H (i : B) : serreGenDeg (Generators.H i) = 0 := (rfl)

@[simp]
theorem serreGenDeg_E (i : B) : serreGenDeg (Generators.E i) = Finsupp.single i 1 := (rfl)

@[simp]
theorem serreGenDeg_F (i : B) : serreGenDeg (Generators.F i) = -Finsupp.single i 1 := (rfl)

/-- Predicate asserting that `γ : B →₀ ℤ` is a nonzero nonnegative combination of simple roots. -/
structure IsPositiveRootDeg (γ : B →₀ ℤ) : Prop where
  /-- The root degree `γ` is nonzero. -/
  ne_zero : γ ≠ 0
  /-- Every coordinate of `γ` is nonnegative. -/
  nonneg : ∀ i : B, 0 ≤ γ i

/-- Predicate asserting that `γ : B →₀ ℤ` is a nonzero nonpositive combination of simple roots. -/
structure IsNegativeRootDeg (γ : B →₀ ℤ) : Prop where
  /-- The root degree `γ` is nonzero. -/
  ne_zero : γ ≠ 0
  /-- Every coordinate of `γ` is nonpositive. -/
  nonpos : ∀ i : B, γ i ≤ 0

/-- Embed a nonnegative root vector `B →₀ ℕ` into `B →₀ ℤ`. -/
noncomputable def natToIntRootDeg (γ : B →₀ ℕ) : B →₀ ℤ :=
  γ.mapRange Int.ofNat rfl

@[simp]
theorem natToIntRootDeg_apply (γ : B →₀ ℕ) (i : B) :
    natToIntRootDeg γ i = (γ i : ℤ) := by
  simp [natToIntRootDeg]

@[simp]
theorem natToIntRootDeg_zero : natToIntRootDeg (0 : B →₀ ℕ) = 0 := by
  ext i; simp

@[simp]
theorem natToIntRootDeg_add (γ₁ γ₂ : B →₀ ℕ) :
    natToIntRootDeg (γ₁ + γ₂) = natToIntRootDeg γ₁ + natToIntRootDeg γ₂ := by
  ext i; simp

@[simp]
theorem natToIntRootDeg_single (i : B) (n : ℕ) :
    natToIntRootDeg (Finsupp.single i n) = Finsupp.single i (n : ℤ) := by
  classical
  ext j
  by_cases hij : i = j <;> simp [hij]

/-- The embedding `natToIntRootDeg : (B →₀ ℕ) → (B →₀ ℤ)` is injective. -/
theorem natToIntRootDeg_injective : Function.Injective (natToIntRootDeg (B := B)) := by
  intro γ₁ γ₂ h
  ext i
  have hi := DFunLike.congr_fun h i
  simp only [natToIntRootDeg_apply] at hi
  exact Int.ofNat.inj hi

/-- A root degree `γ : B →₀ ℤ` is positive iff it is the image of a nonzero `δ : B →₀ ℕ`. -/
theorem isPositiveRootDeg_iff_exists_nat (γ : B →₀ ℤ) :
    IsPositiveRootDeg γ ↔ ∃ δ : B →₀ ℕ, δ ≠ 0 ∧ natToIntRootDeg δ = γ := by
  constructor
  · rintro ⟨h0, hnonneg⟩
    refine ⟨γ.mapRange Int.toNat rfl, ?_, ?_⟩
    · intro h
      apply h0
      ext i
      have hi : (γ i).toNat = 0 := by simpa using DFunLike.congr_fun h i
      have hge := hnonneg i
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    · ext i
      simp only [natToIntRootDeg_apply, Finsupp.mapRange_apply]
      exact Int.toNat_of_nonneg (hnonneg i)
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨fun h => hδ (natToIntRootDeg_injective (by simpa using h)), fun i => ?_⟩
    simp only [natToIntRootDeg_apply]
    exact Int.natCast_nonneg _

/-- A root degree `γ` is negative iff `-γ` is positive. -/
theorem isNegativeRootDeg_iff_neg (γ : B →₀ ℤ) :
    IsNegativeRootDeg γ ↔ IsPositiveRootDeg (-γ) := by
  constructor
  · rintro ⟨h0, hle⟩
    exact ⟨neg_ne_zero.2 h0, fun i => Left.nonneg_neg_iff.2 (hle i)⟩
  · rintro ⟨h0, hge⟩
    exact ⟨neg_ne_zero.1 h0, fun i => Left.nonneg_neg_iff.1 (hge i)⟩

/-- Positive root degrees are closed under addition. -/
theorem isPositiveRootDeg_add {γ₁ γ₂ : B →₀ ℤ}
    (h1 : IsPositiveRootDeg γ₁) (h2 : IsPositiveRootDeg γ₂) :
    IsPositiveRootDeg (γ₁ + γ₂) := by
  refine ⟨?_, fun i => add_nonneg (h1.2 i) (h2.2 i)⟩
  intro h0
  apply h1.1
  ext i
  have hi : γ₁ i + γ₂ i = 0 := by simpa using DFunLike.congr_fun h0 i
  have h1i := h1.2 i
  have h2i := h2.2 i
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

/-- Each simple root degree `Finsupp.single i 1` is a positive root degree. -/
theorem isPositiveRootDeg_single (i : B) : IsPositiveRootDeg (Finsupp.single i (1 : ℤ)) := by
  classical
  refine ⟨Finsupp.single_ne_zero.2 one_ne_zero, fun j => ?_⟩
  by_cases hij : i = j <;> simp [hij]

/-- Predicate asserting that `γ : B →₀ ℤ` is a positive root degree other than
`Finsupp.single i 1`. -/
structure IsPositiveRootDegExcluding (i : B) (γ : B →₀ ℤ) : Prop where
  /-- `γ` is a positive root degree. -/
  pos : IsPositiveRootDeg γ
  /-- `γ` is distinct from the simple root `Finsupp.single i 1`. -/
  ne_single : γ ≠ Finsupp.single i 1

private theorem isPositiveRootDeg_disjoint_zero :
    Disjoint {γ : B →₀ ℤ | IsPositiveRootDeg γ} {0} :=
  Set.disjoint_singleton_right.2 fun h => h.1 rfl

private theorem isNegativeRootDeg_disjoint_zero :
    Disjoint {γ : B →₀ ℤ | IsNegativeRootDeg γ} {0} :=
  Set.disjoint_singleton_right.2 fun h => h.1 rfl

private theorem isNegativeRootDeg_disjoint_isPositiveRootDeg :
    Disjoint {γ : B →₀ ℤ | IsNegativeRootDeg γ} {γ : B →₀ ℤ | IsPositiveRootDeg γ} := by
  rw [Set.disjoint_left]
  intro γ hneg hpos
  apply hpos.1
  ext i
  have h1 := hneg.2 i
  have h2 := hpos.2 i
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

private theorem isPositiveRootDegExcluding_add_left {i : B} {γ₁ γ₂ : B →₀ ℤ}
    (h1 : IsPositiveRootDeg γ₁) (h2 : IsPositiveRootDeg γ₂) :
    IsPositiveRootDegExcluding i (γ₁ + γ₂) := by
  classical
  refine ⟨isPositiveRootDeg_add h1 h2, fun heq => ?_⟩
  have h1i : γ₁ i + γ₂ i = 1 := by
    simpa using DFunLike.congr_fun heq i
  have h1le := h1.2 i
  have h2le := h2.2 i
  have hcases : (γ₁ i = 0 ∧ γ₂ i = 1) ∨ (γ₁ i = 1 ∧ γ₂ i = 0) := by omega
  rcases hcases with ⟨h10, h21⟩ | ⟨h11, h20⟩
  · have h2eq : γ₂ = Finsupp.single i 1 := by
      ext j
      by_cases hij : i = j
      · subst hij; simp [h21]
      · have hj : γ₁ j + γ₂ j = 0 := by simpa [hij] using DFunLike.congr_fun heq j
        have h1j := h1.2 j
        have h2j := h2.2 j
        simp [hij]
        omega
    apply h1.1
    ext j
    have hj := DFunLike.congr_fun heq j
    rw [h2eq] at hj
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hj ⊢
    omega
  · have h1eq : γ₁ = Finsupp.single i 1 := by
      ext j
      by_cases hij : i = j
      · subst hij; simp [h11]
      · have hj : γ₁ j + γ₂ j = 0 := by simpa [hij] using DFunLike.congr_fun heq j
        have h1j := h1.2 j
        have h2j := h2.2 j
        simp [hij]
        omega
    apply h2.1
    ext j
    have hj := DFunLike.congr_fun heq j
    rw [h1eq] at hj
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hj ⊢
    omega

end RootDegrees

section FreeGrading

variable {B : Type}

/-- The `(B →₀ ℤ)`-degree of a bracketed word in `FreeMagma (Generators B)`. -/
private noncomputable def serreWordDeg : FreeMagma (Generators B) → (B →₀ ℤ)
  | .of g => serreGenDeg g
  | .mul u v => serreWordDeg u + serreWordDeg v

@[simp]
private theorem serreWordDeg_of (g : Generators B) :
    serreWordDeg (FreeMagma.of g) = serreGenDeg g := rfl

@[simp]
private theorem serreWordDeg_mul (u v : FreeMagma (Generators B)) :
    serreWordDeg (u * v) = serreWordDeg u + serreWordDeg v := rfl

/-- Homogeneous pieces of `FreeLieAlgebra ℚ (Generators B)` under the `(B →₀ ℤ)`-grading. -/
private noncomputable def freeSerreDeg (γ : B →₀ ℤ) :
    Submodule ℚ (FreeLieAlgebra ℚ (Generators B)) :=
  Submodule.span ℚ
    (TauCeti.FreeLieAlgebra.word ℚ '' {w : FreeMagma (Generators B) | serreWordDeg w = γ})

private theorem word_mem_freeSerreDeg (w : FreeMagma (Generators B)) :
    TauCeti.FreeLieAlgebra.word ℚ w ∈ freeSerreDeg (serreWordDeg w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

private theorem of_mem_freeSerreDeg (g : Generators B) :
    FreeLieAlgebra.of ℚ g ∈ freeSerreDeg (serreGenDeg g) := by
  simpa only [TauCeti.FreeLieAlgebra.word_of, serreWordDeg_of] using
    word_mem_freeSerreDeg (FreeMagma.of g)

private theorem iSup_freeSerreDeg_eq_top :
    (⨆ γ : B →₀ ℤ, freeSerreDeg γ) = ⊤ := by
  apply top_unique
  rw [← TauCeti.FreeLieAlgebra.span_range_word ℚ (Generators B), Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact le_iSup freeSerreDeg (serreWordDeg w) (word_mem_freeSerreDeg w)

attribute [local instance] LieRing.ofAssociativeRing in
private instance freeSerreDeg_gradedBracket :
    SetLike.GradedBracket (freeSerreDeg (B := B)) (freeSerreDeg (B := B)) where
  bracket_mem := by
    intro γ₁ γ₂ x y hx hy
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (freeSerreDeg (γ₁ + γ₂)) _ _
      (LieAlgebra.ad ℚ (FreeLieAlgebra ℚ (Generators B))).toLinearMap ?_ x y hx hy
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [LieHom.coe_toLinearMap, LieAlgebra.ad_apply, ← TauCeti.FreeLieAlgebra.word_mul]
    have h := word_mem_freeSerreDeg (u * v)
    have hu' : serreWordDeg u = γ₁ := hu
    have hv' : serreWordDeg v = γ₂ := hv
    simpa only [serreWordDeg_mul, hu', hv', vadd_eq_add] using h

private noncomputable def freeSerreLoopLift :
    FreeLieAlgebra ℚ (Generators B) →ₗ⁅ℚ⁆
      LieAlgebra.loopAlgebra ℚ (B →₀ ℤ) (FreeLieAlgebra ℚ (Generators B)) :=
  FreeLieAlgebra.lift ℚ fun g =>
    AddMonoidAlgebra.single (serreGenDeg g) 1 ⊗ₜ[ℚ] FreeLieAlgebra.of ℚ g

private theorem freeSerreLoopLift_word (w : FreeMagma (Generators B)) :
    freeSerreLoopLift (TauCeti.FreeLieAlgebra.word ℚ w) =
      AddMonoidAlgebra.single (serreWordDeg w) 1 ⊗ₜ[ℚ] TauCeti.FreeLieAlgebra.word ℚ w := by
  induction w with
  | ih1 g => simp [freeSerreLoopLift]
  | ih2 u v hu hv =>
    rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie, hu, hv,
      LieAlgebra.ExtendScalars.bracket_tmul]
    simp only [AddMonoidAlgebra.single_mul_single, one_mul, serreWordDeg_mul]

private theorem freeSerreLoopLift_homogeneous_coeff (γ : B →₀ ℤ)
    {x : FreeLieAlgebra ℚ (Generators B)} (hx : x ∈ freeSerreDeg γ) :
    LieAlgebra.LoopAlgebra.toFinsupp ℚ (B →₀ ℤ) (FreeLieAlgebra ℚ (Generators B))
      (freeSerreLoopLift x) = Finsupp.single γ x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have hw' : serreWordDeg w = γ := hw
    rw [freeSerreLoopLift_word, LieAlgebra.LoopAlgebra.toFinsupp_single_tmul, hw']
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, Finsupp.single_add]
  | smul r x _ hx => simp only [map_smul, hx, Finsupp.smul_single]

private theorem freeSerreDeg_iSupIndep : iSupIndep (freeSerreDeg (B := B)) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum γ hγ
  have h := congrArg
    (fun x => LieAlgebra.LoopAlgebra.toFinsupp ℚ (B →₀ ℤ) (FreeLieAlgebra ℚ (Generators B))
      (freeSerreLoopLift x)) hsum
  simp only [map_sum, map_zero] at h
  have hsingle : (∑ δ ∈ s, Finsupp.single δ (v δ)) = 0 := by
    calc (∑ δ ∈ s, Finsupp.single δ (v δ)) =
        ∑ δ ∈ s, LieAlgebra.LoopAlgebra.toFinsupp ℚ (B →₀ ℤ) (FreeLieAlgebra ℚ (Generators B))
          (freeSerreLoopLift (v δ)) := by
            apply Finset.sum_congr rfl
            intro δ hδ
            exact (freeSerreLoopLift_homogeneous_coeff δ (hv δ hδ)).symm
      _ = 0 := h
  have hcoeff := congrArg (fun f : (B →₀ ℤ) →₀ FreeLieAlgebra ℚ (Generators B) => f γ) hsingle
  simpa [Finsupp.single_apply, hγ] using hcoeff

private noncomputable def freeSerreGrading [DecidableEq B] :
    TauCeti.InternalGrading ℚ (FreeLieAlgebra ℚ (Generators B)) (B →₀ ℤ) where
  piece := freeSerreDeg
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    freeSerreDeg_iSupIndep iSup_freeSerreDeg_eq_top

private theorem ad_pow_mem_freeSerreDeg {γ δ : B →₀ ℤ} {x y : FreeLieAlgebra ℚ (Generators B)}
    (hx : x ∈ freeSerreDeg γ) (hy : y ∈ freeSerreDeg δ) (n : ℕ) :
    (LieAlgebra.ad ℚ (FreeLieAlgebra ℚ (Generators B)) x ^ n) y ∈
      freeSerreDeg (n • γ + δ) := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    have hmem := SetLike.GradedBracket.bracket_mem hx ih
    have hdeg : γ + (n • γ + δ) = (n + 1) • γ + δ := by
      rw [add_smul, one_smul]
      abel
    rwa [vadd_eq_add, hdeg] at hmem

private theorem relator_homogeneous [DecidableEq B] (A : Matrix B B ℤ)
    {x : FreeLieAlgebra ℚ (Generators B)} (hx : x ∈ Relations.toSet ℚ A) :
    ∃ γ : B →₀ ℤ, x ∈ freeSerreDeg γ := by
  simp only [Relations.toSet, Set.mem_union, Set.mem_range, Prod.exists] at hx
  rcases hx with (((((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) |
      ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩)
  · refine ⟨0, ?_⟩
    simp only [Relations.HH, Function.uncurry, Function.comp_apply]
    simpa only [serreGenDeg_H, vadd_eq_add, add_zero] using SetLike.GradedBracket.bracket_mem
      (of_mem_freeSerreDeg (Generators.H i)) (of_mem_freeSerreDeg (Generators.H j))
  · by_cases hij : i = j
    · subst hij
      refine ⟨0, ?_⟩
      simp only [Relations.EF, Function.uncurry, Function.comp_apply, ↓reduceIte]
      have h1 : ⁅FreeLieAlgebra.of ℚ (Generators.E i), FreeLieAlgebra.of ℚ (Generators.F i)⁆ ∈
          freeSerreDeg 0 := by
        simpa only [serreGenDeg_E, serreGenDeg_F, vadd_eq_add, add_neg_cancel] using
          SetLike.GradedBracket.bracket_mem
            (of_mem_freeSerreDeg (Generators.E i)) (of_mem_freeSerreDeg (Generators.F i))
      exact sub_mem h1 (of_mem_freeSerreDeg (Generators.H i))
    · refine ⟨Finsupp.single i 1 + (-Finsupp.single j 1), ?_⟩
      simp only [Relations.EF, Function.uncurry, Function.comp_apply, hij, ↓reduceIte]
      exact SetLike.GradedBracket.bracket_mem
        (of_mem_freeSerreDeg (Generators.E i)) (of_mem_freeSerreDeg (Generators.F j))
  · refine ⟨Finsupp.single j 1, ?_⟩
    simp only [Relations.HE, Function.uncurry, Function.comp_apply]
    have h1 : ⁅FreeLieAlgebra.of ℚ (Generators.H i), FreeLieAlgebra.of ℚ (Generators.E j)⁆ ∈
        freeSerreDeg (Finsupp.single j 1) := by
      simpa only [serreGenDeg_H, serreGenDeg_E, vadd_eq_add, zero_add] using
        SetLike.GradedBracket.bracket_mem
          (of_mem_freeSerreDeg (Generators.H i)) (of_mem_freeSerreDeg (Generators.E j))
    exact sub_mem h1 (zsmul_mem (of_mem_freeSerreDeg (Generators.E j)) _)
  · refine ⟨-Finsupp.single j 1, ?_⟩
    simp only [Relations.HF, Function.uncurry, Function.comp_apply]
    have h1 : ⁅FreeLieAlgebra.of ℚ (Generators.H i), FreeLieAlgebra.of ℚ (Generators.F j)⁆ ∈
        freeSerreDeg (-Finsupp.single j 1) := by
      simpa only [serreGenDeg_H, serreGenDeg_F, vadd_eq_add, zero_add] using
        SetLike.GradedBracket.bracket_mem
          (of_mem_freeSerreDeg (Generators.H i)) (of_mem_freeSerreDeg (Generators.F j))
    exact add_mem h1 (zsmul_mem (of_mem_freeSerreDeg (Generators.F j)) _)
  · refine ⟨(-A i j).toNat • Finsupp.single i 1 + (Finsupp.single i 1 + Finsupp.single j 1), ?_⟩
    simp only [Relations.adE, Function.uncurry, Function.comp_apply]
    exact ad_pow_mem_freeSerreDeg (of_mem_freeSerreDeg (Generators.E i))
      (SetLike.GradedBracket.bracket_mem
        (of_mem_freeSerreDeg (Generators.E i)) (of_mem_freeSerreDeg (Generators.E j))) _
  · refine ⟨(-A i j).toNat • (-Finsupp.single i 1) +
        (-Finsupp.single i 1 + -Finsupp.single j 1), ?_⟩
    simp only [Relations.adF, Function.uncurry, Function.comp_apply]
    exact ad_pow_mem_freeSerreDeg (of_mem_freeSerreDeg (Generators.F i))
      (SetLike.GradedBracket.bracket_mem
        (of_mem_freeSerreDeg (Generators.F i)) (of_mem_freeSerreDeg (Generators.F j))) _

private theorem isHomogeneous_toIdeal [DecidableEq B] (A : Matrix B B ℤ) :
    DirectSum.SetLike.IsHomogeneous (freeSerreGrading (B := B)).piece
      (Relations.toIdeal ℚ A).toSubmodule := by
  classical
  let G := freeSerreGrading (B := B)
  let I : LieIdeal ℚ (FreeLieAlgebra ℚ (Generators B)) := Relations.toIdeal ℚ A
  let H : LieIdeal ℚ (FreeLieAlgebra ℚ (Generators B)) :=
    { carrier := {x | ∀ γ : B →₀ ℤ,
        (DirectSum.decompose G.piece x γ : FreeLieAlgebra ℚ (Generators B)) ∈ I}
      add_mem' := fun {x y} hx hy γ => by
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
        exact I.add_mem (hx γ) (hy γ)
      zero_mem' := fun γ => by simp
      smul_mem' := fun c {x} hx γ => by
        rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul]
        exact I.smul_mem c (hx γ)
      lie_mem := fun {x y} hy γ => by
        induction x using DirectSum.Decomposition.inductionOn G.piece with
        | zero => simp
        | add x₁ x₂ hx₁ hx₂ =>
          rw [add_lie, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
          exact I.add_mem hx₁ hx₂
        | @homogeneous δ x =>
          have hfin : ∀ s : Finset (B →₀ ℤ),
              (DirectSum.decompose G.piece
                ⁅(x : FreeLieAlgebra ℚ (Generators B)),
                  ∑ ε ∈ s, (DirectSum.decompose G.piece y ε :
                    FreeLieAlgebra ℚ (Generators B))⁆ γ :
                FreeLieAlgebra ℚ (Generators B)) ∈ I := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert ε s hε ih =>
              rw [Finset.sum_insert hε, lie_add, DirectSum.decompose_add, DirectSum.add_apply,
                Submodule.coe_add]
              refine I.add_mem ?_ ih
              have hbr :
                  ⁅(x : FreeLieAlgebra ℚ (Generators B)),
                    (DirectSum.decompose G.piece y ε : FreeLieAlgebra ℚ (Generators B))⁆ ∈
                    freeSerreDeg (δ + ε) :=
                SetLike.GradedBracket.bracket_mem
                  (show (x : FreeLieAlgebra ℚ (Generators B)) ∈ freeSerreDeg δ from x.property)
                  (show (DirectSum.decompose G.piece y ε : FreeLieAlgebra ℚ (Generators B)) ∈
                    freeSerreDeg ε from (DirectSum.decompose G.piece y ε).property)
              by_cases hδε : δ + ε = γ
              · subst hδε
                rw [DirectSum.decompose_of_mem_same G.piece hbr]
                exact I.lie_mem (hy ε)
              · rw [DirectSum.decompose_of_mem_ne G.piece hbr hδε]
                exact I.zero_mem
          have hy' : y = ∑ ε ∈ (DirectSum.decompose G.piece y).support,
              (DirectSum.decompose G.piece y ε : FreeLieAlgebra ℚ (Generators B)) :=
            (DirectSum.sum_support_decompose G.piece y).symm
          rw [hy']
          exact hfin _ }
  have hle : I ≤ H := by
    change LieSubmodule.lieSpan ℚ _ (Relations.toSet ℚ A) ≤ H
    rw [LieSubmodule.lieSpan_le]
    intro x hx γ
    obtain ⟨δ, hδ⟩ := relator_homogeneous A hx
    by_cases hδγ : δ = γ
    · subst hδγ
      rw [DirectSum.decompose_of_mem_same G.piece hδ]
      exact LieSubmodule.subset_lieSpan hx
    · rw [DirectSum.decompose_of_mem_ne G.piece hδ hδγ]
      exact I.zero_mem
  intro γ x hx
  exact hle hx γ

end FreeGrading

section SerreGrading

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

/-- The `(B →₀ ℤ)`-grading of `Matrix.ToLieAlgebra ℚ A`, where `Hᵢ` has degree `0`, `Eᵢ` has
degree `Finsupp.single i 1`, and `Fᵢ` has degree `-Finsupp.single i 1`. -/
noncomputable def serreLieDeg (γ : B →₀ ℤ) : Submodule ℚ (Matrix.ToLieAlgebra ℚ A) :=
  (freeSerreDeg γ).map (serreMk ℚ A).toLinearMap

/-- `Matrix.ToLieAlgebra ℚ A` is the internal direct sum of its `(B →₀ ℤ)`-graded pieces. -/
theorem isInternal_serreLieDeg : DirectSum.IsInternal (serreLieDeg A) := by
  classical
  let G := freeSerreGrading (B := B)
  let I := (Relations.toIdeal ℚ A).toSubmodule
  have hI : DirectSum.SetLike.IsHomogeneous G.piece I := isHomogeneous_toIdeal A
  let f : FreeLieAlgebra ℚ (Generators B) →ₗ[ℚ] Matrix.ToLieAlgebra ℚ A :=
    (serreMk ℚ A).toLinearMap
  have hker : LinearMap.ker f = I := by
    ext x
    change x ∈ (serreMk ℚ A).ker ↔ x ∈ Relations.toIdeal ℚ A
    rw [ker_serreMk]
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.2 (serreMk_surjective ℚ A)
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (G.isInternal.submodule_iSupIndep.map_of_ker_inf_iSup_le f ?_) ?_
  · rw [hker]
    intro x ⟨hxI, _⟩
    rw [← DirectSum.sum_support_decompose G.piece x]
    exact Submodule.sum_mem _ fun γ _ => Submodule.mem_iSup_of_mem γ
      ⟨hI γ hxI, (DirectSum.decompose G.piece x γ).property⟩
  · have hsup : (⨆ γ : B →₀ ℤ, serreLieDeg A γ) =
        (⨆ γ : B →₀ ℤ, freeSerreDeg γ).map f := by
      simp only [serreLieDeg, Submodule.map_iSup, f]
    rw [hsup, iSup_freeSerreDeg_eq_top, Submodule.map_top, hrange]

/-- The `(B →₀ ℤ)`-graded Lie pieces `serreLieDeg A` are lattice-independent. -/
theorem iSupIndep_serreLieDeg : iSupIndep (serreLieDeg A) :=
  ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (serreLieDeg A)).1
    (isInternal_serreLieDeg A)).1

/-- The `GradedLieAlgebra` structure on `Matrix.ToLieAlgebra ℚ A` for `serreLieDeg A`. -/
noncomputable instance instGradedLieAlgebraSerreLieDeg :
    GradedLieAlgebra (serreLieDeg A) where
  toDecomposition := (isInternal_serreLieDeg A).chooseDecomposition
  toGradedBracket :=
    { bracket_mem := fun {γ₁ γ₂ x y} hx hy => by
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        exact ⟨⁅x', y'⁆, SetLike.GradedBracket.bracket_mem hx' hy',
          LieHom.map_lie (serreMk ℚ A) x' y'⟩ }

/-- `serreH ℚ A i` lies in degree `0`. -/
theorem serreH_mem_serreLieDeg (i : B) : serreH ℚ A i ∈ serreLieDeg A 0 :=
  ⟨FreeLieAlgebra.of ℚ (Generators.H i), of_mem_freeSerreDeg (Generators.H i),
    serreMk_of_H ℚ A i⟩

/-- `serreE ℚ A i` lies in degree `Finsupp.single i 1`. -/
theorem serreE_mem_serreLieDeg (i : B) : serreE ℚ A i ∈ serreLieDeg A (Finsupp.single i 1) :=
  ⟨FreeLieAlgebra.of ℚ (Generators.E i), of_mem_freeSerreDeg (Generators.E i),
    serreMk_of_E ℚ A i⟩

/-- `serreF ℚ A i` lies in degree `-Finsupp.single i 1`. -/
theorem serreF_mem_serreLieDeg (i : B) : serreF ℚ A i ∈ serreLieDeg A (-Finsupp.single i 1) :=
  ⟨FreeLieAlgebra.of ℚ (Generators.F i), of_mem_freeSerreDeg (Generators.F i),
    serreMk_of_F ℚ A i⟩

/-- The `(B →₀ ℤ)`-grading of `UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)` induced
from `serreLieDeg A`. -/
noncomputable abbrev serreUEADeg (γ : B →₀ ℤ) :
    Submodule ℚ (UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)) :=
  TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (serreLieDeg A) γ

/-- `UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)` is the internal direct sum of
`serreUEADeg A`. -/
theorem isInternal_serreUEADeg : DirectSum.IsInternal (serreUEADeg A) :=
  TauCeti.UniversalEnvelopingAlgebra.isInternal_homogeneousSubmodule (serreLieDeg A)

/-- The `GradedAlgebra` structure on `UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)`
for `serreUEADeg A`. -/
noncomputable instance instGradedAlgebraSerreUEADeg :
    GradedAlgebra (serreUEADeg A) :=
  TauCeti.UniversalEnvelopingAlgebra.gradedAlgebra (serreLieDeg A)

/-- The canonical inclusion `ι` sends `serreLieDeg A γ` into `serreUEADeg A γ`. -/
theorem ι_mem_serreUEADeg {γ : B →₀ ℤ} {x : Matrix.ToLieAlgebra ℚ A}
    (hx : x ∈ serreLieDeg A γ) :
    UniversalEnvelopingAlgebra.ι ℚ x ∈ serreUEADeg A γ :=
  TauCeti.UniversalEnvelopingAlgebra.ι_mem_homogeneousSubmodule (serreLieDeg A) hx

/-- Every divided power of a degree-`γ` Lie element lies in degree `n • γ`. -/
theorem dividedPower_ι_mem_serreUEADeg {γ : B →₀ ℤ} {x : Matrix.ToLieAlgebra ℚ A}
    (hx : x ∈ serreLieDeg A γ) (n : ℕ) :
    Associative.dividedPower n (UniversalEnvelopingAlgebra.ι ℚ x) ∈ serreUEADeg A (n • γ) := by
  rw [Associative.dividedPower_def]
  exact Submodule.smul_mem _ _ (SetLike.pow_mem_graded n (ι_mem_serreUEADeg A hx))

/-- Every divided power of `Eᵢ` lies in degree `n • Finsupp.single i 1`. -/
theorem dividedPower_serreE_mem_serreUEADeg (i : B) (n : ℕ) :
    Associative.dividedPower n (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) ∈
      serreUEADeg A (n • Finsupp.single i 1) :=
  dividedPower_ι_mem_serreUEADeg A (serreE_mem_serreLieDeg A i) n

/-- Every divided power of `Fᵢ` lies in degree `n • (-Finsupp.single i 1)`. -/
theorem dividedPower_serreF_mem_serreUEADeg (i : B) (n : ℕ) :
    Associative.dividedPower n (UniversalEnvelopingAlgebra.ι ℚ (serreF ℚ A i)) ∈
      serreUEADeg A (n • (-Finsupp.single i 1)) :=
  dividedPower_ι_mem_serreUEADeg A (serreF_mem_serreLieDeg A i) n

attribute [local instance] TauCeti.moduleNNRat in
/-- Every binomial coefficient in `Hᵢ` lies in degree `0`. -/
theorem ringChoose_serreH_mem_serreUEADeg (i : B) (n : ℕ) :
    Ring.choose (UniversalEnvelopingAlgebra.ι ℚ (serreH ℚ A i)) n ∈ serreUEADeg A 0 := by
  let S : Subalgebra ℚ (UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)) :=
    { carrier := serreUEADeg A 0
      mul_mem' := fun {a b} ha hb => by
        change a ∈ serreUEADeg A 0 at ha
        change b ∈ serreUEADeg A 0 at hb
        change a * b ∈ serreUEADeg A 0
        simpa only [add_zero] using SetLike.mul_mem_graded ha hb
      one_mem' := SetLike.one_mem_graded (serreUEADeg A)
      add_mem' := fun ha hb => (serreUEADeg A 0).add_mem ha hb
      zero_mem' := (serreUEADeg A 0).zero_mem
      algebraMap_mem' := fun r => SetLike.algebraMap_mem_graded (serreUEADeg A) r }
  have hmem : UniversalEnvelopingAlgebra.ι ℚ (serreH ℚ A i) ∈ S :=
    ι_mem_serreUEADeg A (serreH_mem_serreLieDeg A i)
  have hpoch : ∀ k : ℕ,
      (descPochhammer ℤ k).smeval (UniversalEnvelopingAlgebra.ι ℚ (serreH ℚ A i)) ∈ S := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul]
      refine S.mul_mem ih ?_
      simp only [Polynomial.smeval_sub, Polynomial.smeval_X, pow_one, Polynomial.smeval_natCast,
        pow_zero, nsmul_eq_mul, mul_one]
      exact S.sub_mem hmem (S.natCast_mem k)
  have hfact := Ring.descPochhammer_eq_factorial_smul_choose
    (UniversalEnvelopingAlgebra.ι ℚ (serreH ℚ A i)) n
  have hq : ((n.factorial : ℚ)⁻¹ •
      (descPochhammer ℤ n).smeval (UniversalEnvelopingAlgebra.ι ℚ (serreH ℚ A i))) ∈ S :=
    S.smul_mem (hpoch n) _
  rw [hfact, ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (by exact_mod_cast n.factorial_ne_zero)] at hq
  exact hq

end SerreGrading

end AlgebraicGeometry.Parahoric
