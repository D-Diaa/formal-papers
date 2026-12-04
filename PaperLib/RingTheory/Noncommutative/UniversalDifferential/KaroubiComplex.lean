/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.CyclicQuotient
public import PaperLib.Algebra.DifferentialGraded.Commutative
public import TauCeti.NoncommutativeGeometry.UniversalDifferential.Cycle

import PaperLib.RingTheory.Noncommutative.UniversalDifferential.UniversalProperty
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Karoubi's Noncommutative de Rham Complex, Closed Graded Traces, and Cyclic Duality

Karoubi's noncommutative de Rham complex `DR•(Ω) = Ω ⧸ [Ω, Ω]_gr` of an internally `ℤ`-graded DG
`k`-algebra `(Ω, d)`, classification of degree-`n`-supported closed graded traces on `(Ω, d)` via
`DR^n(Ω) ⧸ d̄(DR^{n-1}(Ω))`, cyclic cocycle duality for Connes' universal forms `(Ω•(A), d)` in all
degrees, and `2 × 2` matrix noncommutativity and trace witnesses.

## Main definitions

* `PaperLib.RingTheory.Noncommutative.gradedCommutatorSubmodule`,
  `PaperLib.RingTheory.Noncommutative.gradedCommutatorPiece`,
  `PaperLib.RingTheory.Noncommutative.KaroubiDeRham`,
  `PaperLib.RingTheory.Noncommutative.KaroubiDeRham.pieceEquiv`,
  `PaperLib.RingTheory.Noncommutative.KaroubiDeRham.differential`,
  `PaperLib.RingTheory.Noncommutative.KaroubiDeRham.Cohomology`,
  `PaperLib.RingTheory.Noncommutative.KaroubiDeRham.map`: graded commutator submodules,
  Karoubi's noncommutative de Rham complex, homogeneous decomposition, descended differential,
  cohomology, and DG-algebra functoriality.
* `PaperLib.RingTheory.Noncommutative.closedGradedTraceSubmodule`,
  `PaperLib.RingTheory.Noncommutative.TruncatedDeRham`,
  `PaperLib.RingTheory.Noncommutative.closedGradedTraceEquiv`: degree-`n`-supported closed
  graded traces and their duality with the truncated de Rham quotient `DR^n(Ω) ⧸ d̄(DR^{n-1}(Ω))`.
* `PaperLib.RingTheory.Noncommutative.UniversalForms.cyclicCocyclesEquivClosedGradedTraceSucc`,
  `PaperLib.RingTheory.Noncommutative.UniversalForms.truncatedDeRhamDualEquivCyclicCocyclesSucc`,
  `PaperLib.RingTheory.Noncommutative.UniversalForms.karoubiPieceZeroEquiv`,
  `PaperLib.RingTheory.Noncommutative.UniversalForms.closedGradedTraceZeroEquiv`,
  `PaperLib.RingTheory.Noncommutative.UniversalForms.karoubiPieceZeroMatrixEquiv`: cyclic cocycle
  duality in positive degrees and degree-zero / `2 × 2` matrix splittings on `Ω•(A)`.

## Main results

* `PaperLib.RingTheory.Noncommutative.gradedCommutatorSubmodule_eq_bot_iff`,
  `PaperLib.RingTheory.Noncommutative.gradedCommutatorSubmodule_trivialGrading_eq_bot`:
  vanishing of `[Ω, Ω]_gr` characterizes Koszul graded-commutativity and holds for trivial gradings.
* `PaperLib.RingTheory.Noncommutative.isHomogeneous_gradedCommutatorSubmodule`,
  `PaperLib.RingTheory.Noncommutative.KaroubiDeRham.isInternal_piece`,
  `PaperLib.RingTheory.Noncommutative.IsDGAlgebra.map_mem_gradedCommutatorSubmodule`,
  `PaperLib.RingTheory.Noncommutative.KaroubiDeRham.boundaries_le_cycles`: homogeneity,
  internal direct-sum decomposition, differential stability, and `d̄² = 0`.
* In `PaperLib.RingTheory.Noncommutative.UniversalForms`:
  `nontrivial_closedGradedTraceSubmodule_zero`,
  `gradedCommutatorSubmodule_matrix_fin_two_ne_bot`, `not_isGradedCommutative_matrix_fin_two`,
  `nontrivial_karoubiDeRham_matrix_fin_two`: nontriviality and `2 × 2` matrix noncommutativity
  witnesses.

## References

* M. Karoubi, *Homologie cyclique et K-théorie*, Astérisque, vol. 149, Société Mathématique de
  France, 1987, Chapitre I.
* A. Connes, *Non-commutative differential geometry*, Publications Mathématiques de l'IHÉS,
  vol. 62, pp. 257–360, 1985, Part II, Section 1.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Grundlehren der mathematischen Wissenschaften,
  vol. 301, Springer-Verlag, Berlin, 1998, Section 2.6.
* [C. A. Weibel, *The K-book: an introduction to algebraic K-theory*][Weibel2013] (2013), American
  Mathematical Society, Ch. III, ISBN 978-0-8218-9132-2.

## Tags

noncommutative de Rham complex, Karoubi complex, closed graded trace, cyclic cohomology,
universal differential forms
-/

public section

open scoped DirectSum

open TauCeti

namespace PaperLib.RingTheory.Noncommutative

/-! ### Graded commutator submodule and homogeneity -/

section GradedCommutator

variable {k Ω : Type*} [CommRing k] [Ring Ω] [Algebra k Ω]

private lemma map_sub_negOnePow_eq_zero_iff {M : Type*} [AddCommGroup M] [Module k M]
    (τ : Ω →ₗ[k] M) (p q : ℤ) (x y : Ω) :
    τ (x * y - (p * q).negOnePow • (y * x)) = 0 ↔
      τ (x * y) = (p * q).negOnePow • τ (y * x) := by
  rw [map_sub, Units.smul_def, map_zsmul, sub_eq_zero, Units.smul_def]

/-- The **graded commutator `k`-submodule** `[Ω, Ω]_gr` of homogeneous Koszul commutators. -/
@[expose] def gradedCommutatorSubmodule (𝒜 : ℤ → Submodule k Ω) : Submodule k Ω :=
  Submodule.span k
    {z | ∃ p q x y, x ∈ 𝒜 p ∧ y ∈ 𝒜 q ∧ x * y - (p * q).negOnePow • (y * x) = z}

/-- Explicit `Submodule.span` formula for `gradedCommutatorSubmodule`. -/
theorem gradedCommutatorSubmodule_def (𝒜 : ℤ → Submodule k Ω) :
    gradedCommutatorSubmodule 𝒜 =
      Submodule.span k
        {z | ∃ p q x y, x ∈ 𝒜 p ∧ y ∈ 𝒜 q ∧ x * y - (p * q).negOnePow • (y * x) = z} :=
  rfl

/-- Homogeneous Koszul commutators belong to `gradedCommutatorSubmodule 𝒜`. -/
theorem mul_sub_negOnePow_mem_gradedCommutatorSubmodule {𝒜 : ℤ → Submodule k Ω} {p q : ℤ}
    {x y : Ω} (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) :
    x * y - (p * q).negOnePow • (y * x) ∈ gradedCommutatorSubmodule 𝒜 :=
  Submodule.subset_span ⟨p, q, x, y, hx, hy, rfl⟩

/-- `τ : Ω →ₗ[k] M` kills `gradedCommutatorSubmodule 𝒜` iff it is Koszul graded-tracial. -/
theorem gradedCommutatorSubmodule_le_ker_iff {𝒜 : ℤ → Submodule k Ω} {M : Type*}
    [AddCommGroup M] [Module k M] (τ : Ω →ₗ[k] M) :
    gradedCommutatorSubmodule 𝒜 ≤ LinearMap.ker τ ↔
      ∀ {p q : ℤ} {x y : Ω},
        x ∈ 𝒜 p → y ∈ 𝒜 q → τ (x * y) = (p * q).negOnePow • τ (y * x) := by
  rw [gradedCommutatorSubmodule_def, Submodule.span_le]
  constructor
  · intro h p q x y hx hy
    exact (map_sub_negOnePow_eq_zero_iff τ p q x y).mp
      (LinearMap.mem_ker.mp (h ⟨p, q, x, y, hx, hy, rfl⟩))
  · rintro h _ ⟨p, q, x, y, hx, hy, rfl⟩
    exact LinearMap.mem_ker.mpr ((map_sub_negOnePow_eq_zero_iff τ p q x y).mpr (h hx hy))

/-- `gradedCommutatorSubmodule 𝒜` vanishes iff `𝒜` is Koszul graded-commutative. -/
@[simp, grind =]
theorem gradedCommutatorSubmodule_eq_bot_iff {𝒜 : ℤ → Submodule k Ω} :
    gradedCommutatorSubmodule 𝒜 = ⊥ ↔ IsGradedCommutative 𝒜 := by
  rw [← le_bot_iff, ← LinearMap.ker_id (R := k) (M := Ω),
    gradedCommutatorSubmodule_le_ker_iff (LinearMap.id : Ω →ₗ[k] Ω), isGradedCommutative_iff]
  exact ⟨fun h p q x y hx hy ↦ h hx hy, fun h {p q x y} hx hy ↦ h p q x y hx hy⟩

/-- The degree-`n` homogeneous graded commutator `k`-submodule (`p + q = n`). -/
@[expose] def gradedCommutatorPiece (𝒜 : ℤ → Submodule k Ω) (n : ℤ) : Submodule k Ω :=
  Submodule.span k
    {z | ∃ p q x y, x ∈ 𝒜 p ∧ y ∈ 𝒜 q ∧ p + q = n ∧ x * y - (p * q).negOnePow • (y * x) = z}

/-- Explicit `Submodule.span` formula for `gradedCommutatorPiece 𝒜 n`. -/
theorem gradedCommutatorPiece_def (𝒜 : ℤ → Submodule k Ω) (n : ℤ) :
    gradedCommutatorPiece 𝒜 n =
      Submodule.span k
        {z | ∃ p q x y,
          x ∈ 𝒜 p ∧ y ∈ 𝒜 q ∧ p + q = n ∧ x * y - (p * q).negOnePow • (y * x) = z} :=
  rfl

/-- Degree-`n` homogeneous Koszul commutators lie in `gradedCommutatorPiece 𝒜 n`. -/
theorem mul_sub_negOnePow_mem_gradedCommutatorPiece {𝒜 : ℤ → Submodule k Ω} {p q n : ℤ} {x y : Ω}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hpq : p + q = n) :
    x * y - (p * q).negOnePow • (y * x) ∈ gradedCommutatorPiece 𝒜 n :=
  Submodule.subset_span ⟨p, q, x, y, hx, hy, hpq, rfl⟩

/-- `τ : Ω →ₗ[k] M` kills `gradedCommutatorPiece 𝒜 n` iff it is Koszul tracial in degree `n`. -/
theorem gradedCommutatorPiece_le_ker_iff {𝒜 : ℤ → Submodule k Ω} {n : ℤ} {M : Type*}
    [AddCommGroup M] [Module k M] (τ : Ω →ₗ[k] M) :
    gradedCommutatorPiece 𝒜 n ≤ LinearMap.ker τ ↔
      ∀ {p q : ℤ} {x y : Ω},
        x ∈ 𝒜 p → y ∈ 𝒜 q → p + q = n → τ (x * y) = (p * q).negOnePow • τ (y * x) := by
  rw [gradedCommutatorPiece_def, Submodule.span_le]
  constructor
  · intro h p q x y hx hy hpq
    exact (map_sub_negOnePow_eq_zero_iff τ p q x y).mp
      (LinearMap.mem_ker.mp (h ⟨p, q, x, y, hx, hy, hpq, rfl⟩))
  · rintro h _ ⟨p, q, x, y, hx, hy, hpq, rfl⟩
    exact LinearMap.mem_ker.mpr ((map_sub_negOnePow_eq_zero_iff τ p q x y).mpr (h hx hy hpq))

private theorem gradedCommutatorPiece_le_gradedCommutatorSubmodule (𝒜 : ℤ → Submodule k Ω)
    (n : ℤ) : gradedCommutatorPiece 𝒜 n ≤ gradedCommutatorSubmodule 𝒜 :=
  Submodule.span_mono fun _ h ↦ by
    obtain ⟨p, q, x, y, hx, hy, _, hw⟩ := h
    exact ⟨p, q, x, y, hx, hy, hw⟩

section GradedAlgebra

variable (𝒜 : ℤ → Submodule k Ω) [GradedAlgebra 𝒜]

private theorem gradedCommutatorPiece_le_piece (n : ℤ) : gradedCommutatorPiece 𝒜 n ≤ 𝒜 n := by
  rw [gradedCommutatorPiece_def, Submodule.span_le]
  rintro _ ⟨p, q, x, y, hx, hy, rfl, rfl⟩
  refine sub_mem (SetLike.mul_mem_graded hx hy) ?_
  rw [Units.smul_def, add_comm p q]
  exact zsmul_mem (SetLike.mul_mem_graded hy hx) _

variable {𝒜} in
/-- Homogeneous components of `z ∈ [Ω, Ω]_gr` lie in `gradedCommutatorPiece 𝒜 n`. -/
theorem decompose_mem_gradedCommutatorPiece {z : Ω} (hz : z ∈ gradedCommutatorSubmodule 𝒜)
    (n : ℤ) : (DirectSum.decompose 𝒜 z n : Ω) ∈ gradedCommutatorPiece 𝒜 n := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨p, q, x, y, hx, hy, rfl⟩ := hw
    have hw_mem := gradedCommutatorPiece_le_piece 𝒜 (p + q)
      (mul_sub_negOnePow_mem_gradedCommutatorPiece hx hy rfl)
    by_cases h : p + q = n
    · subst h
      rw [DirectSum.decompose_of_mem_same 𝒜 hw_mem]
      exact mul_sub_negOnePow_mem_gradedCommutatorPiece hx hy rfl
    · rw [DirectSum.decompose_of_mem_ne 𝒜 hw_mem h]
      exact zero_mem _
  | zero => simp
  | add _ _ _ _ hx hy => simpa using add_mem hx hy
  | smul r _ _ hx => simpa [DirectSum.smul_apply] using Submodule.smul_mem _ r hx

/-- `[Ω, Ω]_gr` is homogeneous with respect to the internal grading `𝒜`. -/
theorem isHomogeneous_gradedCommutatorSubmodule :
    DirectSum.SetLike.IsHomogeneous 𝒜 (gradedCommutatorSubmodule 𝒜) :=
  fun r _ hz ↦ gradedCommutatorPiece_le_gradedCommutatorSubmodule 𝒜 r
    (decompose_mem_gradedCommutatorPiece hz r)

/-- `𝒜 n ⊓ gradedCommutatorSubmodule 𝒜` equals `gradedCommutatorPiece 𝒜 n`. -/
theorem inf_gradedCommutatorSubmodule_eq_gradedCommutatorPiece (n : ℤ) :
    𝒜 n ⊓ gradedCommutatorSubmodule 𝒜 = gradedCommutatorPiece 𝒜 n := by
  refine le_antisymm (fun z hz ↦ ?_) (le_inf (gradedCommutatorPiece_le_piece 𝒜 n)
    (gradedCommutatorPiece_le_gradedCommutatorSubmodule 𝒜 n))
  have hdec := decompose_mem_gradedCommutatorPiece hz.2 n
  rwa [DirectSum.decompose_of_mem_same 𝒜 hz.1] at hdec

/-- Preimage of `[Ω, Ω]_gr` in `𝒜 n` equals the preimage of `gradedCommutatorPiece 𝒜 n`. -/
theorem comap_subtype_gradedCommutatorSubmodule_eq (n : ℤ) :
    (gradedCommutatorSubmodule 𝒜).comap (𝒜 n).subtype =
      (gradedCommutatorPiece 𝒜 n).comap (𝒜 n).subtype := by
  ext x
  change (x : Ω) ∈ gradedCommutatorSubmodule 𝒜 ↔ (x : Ω) ∈ gradedCommutatorPiece 𝒜 n
  rw [← inf_gradedCommutatorSubmodule_eq_gradedCommutatorPiece 𝒜 n, Submodule.mem_inf]
  exact ⟨fun hx ↦ ⟨x.2, hx⟩, fun hx ↦ hx.2⟩

end GradedAlgebra

section DifferentialStability

variable {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}

/-- Graded Leibniz identity `d([x, y]_gr) = [d x, y]_gr + (-1)^p • [x, d y]_gr`. -/
theorem IsDGAlgebra.map_gradedCommutator (hΩ : IsDGAlgebra 𝒜 d) {p q : ℤ} {x y : Ω}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) :
    d (x * y - (p * q).negOnePow • (y * x)) =
      (d x * y - ((p + 1) * q).negOnePow • (y * d x)) +
        p.negOnePow • (x * d y - (p * (q + 1)).negOnePow • (d y * x)) := by
  have h1 : (p * q).negOnePow * q.negOnePow = ((p + 1) * q).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨0, by ring⟩
  have h2 : p.negOnePow * (p * (q + 1)).negOnePow = (p * q).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨p, by ring⟩
  rw [map_sub, hΩ.leibniz hx y, Units.smul_def (p * q).negOnePow, map_zsmul, ← Units.smul_def,
    hΩ.leibniz hy x, smul_add, smul_smul, h1, smul_sub, smul_smul, h2]
  abel

/-- Differential stability of `[Ω, Ω]_gr`: `d` maps `gradedCommutatorSubmodule 𝒜` into itself. -/
theorem IsDGAlgebra.map_mem_gradedCommutatorSubmodule (hΩ : IsDGAlgebra 𝒜 d) {z : Ω}
    (hz : z ∈ gradedCommutatorSubmodule 𝒜) : d z ∈ gradedCommutatorSubmodule 𝒜 := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨p, q, x, y, hx, hy, rfl⟩ := hw
    rw [IsDGAlgebra.map_gradedCommutator hΩ hx hy]
    refine add_mem (mul_sub_negOnePow_mem_gradedCommutatorSubmodule (hΩ.map_mem hx) hy) ?_
    rw [Units.smul_def p.negOnePow]
    exact zsmul_mem (mul_sub_negOnePow_mem_gradedCommutatorSubmodule hx (hΩ.map_mem hy)) _
  | zero => simp
  | add _ _ _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul r _ _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

end DifferentialStability

/-! ### Karoubi's noncommutative de Rham complex, cohomology, and functoriality -/

/-- **Karoubi's noncommutative de Rham complex** `DR•(Ω) = Ω ⧸ [Ω, Ω]_gr`. -/
@[expose] def KaroubiDeRham (𝒜 : ℤ → Submodule k Ω) : Type _ := Ω ⧸ gradedCommutatorSubmodule 𝒜

namespace KaroubiDeRham

/-- Additive commutative group structure on `KaroubiDeRham 𝒜`. -/
instance instAddCommGroup (𝒜 : ℤ → Submodule k Ω) : AddCommGroup (KaroubiDeRham 𝒜) :=
  Submodule.Quotient.addCommGroup _

/-- `k`-module structure on `KaroubiDeRham 𝒜`. -/
instance instModule (𝒜 : ℤ → Submodule k Ω) : Module k (KaroubiDeRham 𝒜) :=
  Submodule.Quotient.module _

/-- Default zero element of `KaroubiDeRham 𝒜`. -/
instance instInhabited (𝒜 : ℤ → Submodule k Ω) : Inhabited (KaroubiDeRham 𝒜) := ⟨0⟩

/-- The canonical surjective `k`-linear projection `π_DR : Ω →ₗ[k] KaroubiDeRham 𝒜`. -/
@[expose] def mk (𝒜 : ℤ → Submodule k Ω) : Ω →ₗ[k] KaroubiDeRham 𝒜 :=
  (gradedCommutatorSubmodule 𝒜).mkQ

/-- Definitional unfolding of `KaroubiDeRham.mk 𝒜` as the quotient projection `mkQ`. -/
theorem mk_def (𝒜 : ℤ → Submodule k Ω) : mk 𝒜 = (gradedCommutatorSubmodule 𝒜).mkQ := rfl

/-- Surjectivity of `KaroubiDeRham.mk 𝒜`. -/
theorem mk_surjective (𝒜 : ℤ → Submodule k Ω) : Function.Surjective (mk 𝒜) :=
  Submodule.mkQ_surjective _

/-- The kernel of `KaroubiDeRham.mk 𝒜` is `gradedCommutatorSubmodule 𝒜`. -/
@[simp, grind =]
theorem ker_mk (𝒜 : ℤ → Submodule k Ω) :
    LinearMap.ker (mk 𝒜) = gradedCommutatorSubmodule 𝒜 :=
  Submodule.ker_mkQ _

/-- `KaroubiDeRham.mk 𝒜 ω = 0` iff `ω ∈ gradedCommutatorSubmodule 𝒜`. -/
@[simp, grind =]
theorem mk_eq_zero_iff {𝒜 : ℤ → Submodule k Ω} {ω : Ω} :
    mk 𝒜 ω = 0 ↔ ω ∈ gradedCommutatorSubmodule 𝒜 :=
  Submodule.Quotient.mk_eq_zero _

/-- Koszul graded-commutativity of homogeneous products modulo `[Ω, Ω]_gr`. -/
theorem mk_mul_comm {𝒜 : ℤ → Submodule k Ω} {p q : ℤ} {x y : Ω} (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) :
    mk 𝒜 (x * y) = (p * q).negOnePow • mk 𝒜 (y * x) := by
  rw [Units.smul_def, ← map_zsmul, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff, ← Units.smul_def]
  exact mul_sub_negOnePow_mem_gradedCommutatorSubmodule hx hy

/-- Extensionality for `k`-linear maps out of `KaroubiDeRham 𝒜` via `KaroubiDeRham.mk 𝒜`. -/
@[ext]
theorem hom_ext {𝒜 : ℤ → Submodule k Ω} {M : Type*} [AddCommMonoid M] [Module k M]
    {f g : KaroubiDeRham 𝒜 →ₗ[k] M} (h : ∀ ω : Ω, f (mk 𝒜 ω) = g (mk 𝒜 ω)) : f = g :=
  LinearMap.ext fun x ↦ by
    obtain ⟨ω, rfl⟩ := mk_surjective 𝒜 x
    exact h ω

/-- Universal descent of a Koszul graded-tracial `k`-linear map `τ : Ω →ₗ[k] M`. -/
@[expose] def lift {𝒜 : ℤ → Submodule k Ω} {M : Type*} [AddCommGroup M] [Module k M]
    (τ : Ω →ₗ[k] M)
    (hτ : ∀ {p q : ℤ} {x y : Ω}, x ∈ 𝒜 p → y ∈ 𝒜 q → τ (x * y) = (p * q).negOnePow • τ (y * x)) :
    KaroubiDeRham 𝒜 →ₗ[k] M :=
  (gradedCommutatorSubmodule 𝒜).liftQ τ ((gradedCommutatorSubmodule_le_ker_iff τ).mpr hτ)

/-- Evaluation of `KaroubiDeRham.lift τ hτ` on `KaroubiDeRham.mk 𝒜 ω`. -/
@[simp, grind =]
theorem lift_mk {𝒜 : ℤ → Submodule k Ω} {M : Type*} [AddCommGroup M] [Module k M] (τ : Ω →ₗ[k] M)
    (hτ : ∀ {p q : ℤ} {x y : Ω}, x ∈ 𝒜 p → y ∈ 𝒜 q → τ (x * y) = (p * q).negOnePow • τ (y * x))
    (ω : Ω) : lift τ hτ (mk 𝒜 ω) = τ ω :=
  rfl

/-- The degree-`p` homogeneous `k`-submodule `DR^p(Ω) = π_DR(Ω^p)` of `KaroubiDeRham 𝒜`. -/
@[expose] def piece (𝒜 : ℤ → Submodule k Ω) (p : ℤ) : Submodule k (KaroubiDeRham 𝒜) :=
  (𝒜 p).map (mk 𝒜)

/-- Definitional formula for `KaroubiDeRham.piece 𝒜 p` as `(𝒜 p).map (mk 𝒜)`. -/
theorem piece_def (𝒜 : ℤ → Submodule k Ω) (p : ℤ) : piece 𝒜 p = (𝒜 p).map (mk 𝒜) := rfl

/-- Membership characterization for `KaroubiDeRham.piece 𝒜 p` as the image of `𝒜 p`. -/
theorem mem_piece_iff {𝒜 : ℤ → Submodule k Ω} {p : ℤ} {x : KaroubiDeRham 𝒜} :
    x ∈ piece 𝒜 p ↔ ∃ ω ∈ 𝒜 p, mk 𝒜 ω = x :=
  Submodule.mem_map

/-- Projection of a degree-`p` homogeneous element lands in `KaroubiDeRham.piece 𝒜 p`. -/
theorem mk_mem_piece (𝒜 : ℤ → Submodule k Ω) {p : ℤ} {ω : Ω} (hω : ω ∈ 𝒜 p) :
    mk 𝒜 ω ∈ piece 𝒜 p :=
  Submodule.mem_map_of_mem hω

/-- Canonical `k`-linear equivalence `DR^p(Ω) ≃ₗ[k] Ω^p ⧸ (Ω^p ∩ [Ω, Ω]_gr)`. -/
@[expose] noncomputable def pieceEquiv (𝒜 : ℤ → Submodule k Ω) (p : ℤ) :
    piece 𝒜 p ≃ₗ[k] 𝒜 p ⧸ (gradedCommutatorSubmodule 𝒜).comap (𝒜 p).subtype :=
  (LinearEquiv.ofBijective
    (((gradedCommutatorSubmodule 𝒜).comap (𝒜 p).subtype).liftQ
      (((mk 𝒜).comp (𝒜 p).subtype).codRestrict (piece 𝒜 p) fun x ↦ mk_mem_piece 𝒜 x.2)
      fun _ hx ↦ LinearMap.mem_ker.mpr <| Subtype.ext <| mk_eq_zero_iff.mpr hx)
    ⟨LinearMap.ker_eq_bot.mp <| Submodule.ker_liftQ_eq_bot _ _ _ fun _ hx ↦
        mk_eq_zero_iff.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hx)),
     by
       rintro ⟨_, ω, hω, rfl⟩
       exact ⟨Submodule.Quotient.mk ⟨ω, hω⟩, rfl⟩⟩).symm

/-- Coercion of `(pieceEquiv 𝒜 p).symm` evaluated on a quotient class in `𝒜 p`. -/
@[simp, grind =]
theorem coe_pieceEquiv_symm_mk (𝒜 : ℤ → Submodule k Ω) (p : ℤ) (x : 𝒜 p) :
    ((pieceEquiv 𝒜 p).symm (Submodule.Quotient.mk x) : KaroubiDeRham 𝒜) = mk 𝒜 (x : Ω) :=
  rfl

/-- Evaluation of `KaroubiDeRham.pieceEquiv 𝒜 p` on the image of `ω ∈ 𝒜 p`. -/
@[simp, grind =]
theorem pieceEquiv_mk (𝒜 : ℤ → Submodule k Ω) (p : ℤ) {ω : Ω} (hω : ω ∈ 𝒜 p) :
    pieceEquiv 𝒜 p ⟨mk 𝒜 ω, mk_mem_piece 𝒜 hω⟩ = Submodule.Quotient.mk ⟨ω, hω⟩ :=
  (LinearEquiv.symm_apply_eq _).mpr <| Subtype.ext <| (coe_pieceEquiv_symm_mk 𝒜 p ⟨ω, hω⟩).symm

/-- The homogeneous pieces `KaroubiDeRham.piece 𝒜` form an internal direct sum `⨁_p DR^p(Ω)`. -/
theorem isInternal_piece (𝒜 : ℤ → Submodule k Ω) [GradedAlgebra 𝒜] :
    DirectSum.IsInternal (piece 𝒜) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine iSupIndep.map_of_ker_inf_iSup_le
      (DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep (mk 𝒜) fun m hm ↦ ?_
    classical
    rw [← DirectSum.sum_support_decompose 𝒜 m]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i
      ⟨?_, (DirectSum.decompose 𝒜 m i).2⟩
    rw [ker_mk]
    exact isHomogeneous_gradedCommutatorSubmodule 𝒜 i (ker_mk 𝒜 ▸ hm.1)
  · change ⨆ i, (𝒜 i).map (mk 𝒜) = ⊤
    rw [← Submodule.map_iSup, (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top,
      Submodule.map_top, LinearMap.range_eq_top]
    exact mk_surjective 𝒜

section Differential

variable {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}

/-- The descended `k`-linear differential `d̄ : DR•(Ω) →ₗ[k] DR•(Ω)` on `KaroubiDeRham 𝒜`. -/
@[expose] def differential (hΩ : IsDGAlgebra 𝒜 d) : KaroubiDeRham 𝒜 →ₗ[k] KaroubiDeRham 𝒜 :=
  Submodule.mapQ (gradedCommutatorSubmodule 𝒜) (gradedCommutatorSubmodule 𝒜) d
    fun _ hz ↦ IsDGAlgebra.map_mem_gradedCommutatorSubmodule hΩ hz

/-- Definitional formula for `KaroubiDeRham.differential hΩ` via `Submodule.mapQ`. -/
theorem differential_def (hΩ : IsDGAlgebra 𝒜 d) :
    differential hΩ = Submodule.mapQ (gradedCommutatorSubmodule 𝒜) (gradedCommutatorSubmodule 𝒜) d
      (fun _ hz ↦ IsDGAlgebra.map_mem_gradedCommutatorSubmodule hΩ hz) :=
  rfl

/-- `KaroubiDeRham.differential hΩ` commutes with `KaroubiDeRham.mk 𝒜`. -/
@[simp, grind =]
theorem differential_mk (hΩ : IsDGAlgebra 𝒜 d) (ω : Ω) :
    differential hΩ (mk 𝒜 ω) = mk 𝒜 (d ω) :=
  rfl

/-- Uniqueness of the descended differential on `KaroubiDeRham 𝒜`. -/
theorem eq_differential (hΩ : IsDGAlgebra 𝒜 d) {D : KaroubiDeRham 𝒜 →ₗ[k] KaroubiDeRham 𝒜}
    (hD : ∀ ω : Ω, D (mk 𝒜 ω) = mk 𝒜 (d ω)) : D = differential hΩ :=
  hom_ext fun ω ↦ (hD ω).trans (differential_mk hΩ ω).symm

/-- `KaroubiDeRham.differential hΩ` maps `DR^p(Ω)` into `DR^{p+1}(Ω)`. -/
theorem differential_mem_piece (hΩ : IsDGAlgebra 𝒜 d) {p : ℤ} {x : KaroubiDeRham 𝒜}
    (hx : x ∈ piece 𝒜 p) : differential hΩ x ∈ piece 𝒜 (p + 1) := by
  obtain ⟨ω, hω, rfl⟩ := hx
  exact ⟨d ω, hΩ.map_mem hω, differential_mk hΩ ω⟩

/-- The descended differential `KaroubiDeRham.differential hΩ` squares to zero. -/
@[simp, grind =]
theorem differential_differential (hΩ : IsDGAlgebra 𝒜 d) (x : KaroubiDeRham 𝒜) :
    differential hΩ (differential hΩ x) = 0 := by
  obtain ⟨ω, rfl⟩ := mk_surjective 𝒜 x
  rw [differential_mk, differential_mk, hΩ.sq_zero, map_zero]

/-- Degree-`p` component `d̄_p : DR^p(Ω) →ₗ[k] DR^{p+1}(Ω)` of Karoubi's de Rham differential. -/
@[expose] def pieceDifferential (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) :
    piece 𝒜 p →ₗ[k] piece 𝒜 (p + 1) :=
  ((differential hΩ).comp (piece 𝒜 p).subtype).codRestrict (piece 𝒜 (p + 1)) fun x ↦
    differential_mem_piece hΩ x.2

/-- Coercion of `KaroubiDeRham.pieceDifferential hΩ p x` equals `differential hΩ x`. -/
@[simp, grind =]
theorem coe_pieceDifferential_apply (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) (x : piece 𝒜 p) :
    (pieceDifferential hΩ p x : KaroubiDeRham 𝒜) = differential hΩ (x : KaroubiDeRham 𝒜) :=
  rfl

/-- Degree-`p` Karoubi de Rham cocycles `ker(d̄ : DR^p(Ω) → DR^{p+1}(Ω))`. -/
@[expose] def cycles (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) : Submodule k (piece 𝒜 p) :=
  LinearMap.ker (pieceDifferential hΩ p)

/-- Definitional formula for `KaroubiDeRham.cycles hΩ p` as `ker (pieceDifferential hΩ p)`. -/
theorem cycles_def (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) :
    cycles hΩ p = LinearMap.ker (pieceDifferential hΩ p) :=
  rfl

/-- Membership characterization for `KaroubiDeRham.cycles hΩ p` via `differential hΩ`. -/
@[simp, grind =]
theorem mem_cycles_iff (hΩ : IsDGAlgebra 𝒜 d) {p : ℤ} {x : piece 𝒜 p} :
    x ∈ cycles hΩ p ↔ differential hΩ (x : KaroubiDeRham 𝒜) = 0 := by
  simp [cycles_def, Subtype.ext_iff]

/-- Degree-`p` Karoubi de Rham coboundaries `im(d̄ : DR^{p-1}(Ω) → DR^p(Ω))` inside `DR^p(Ω)`. -/
@[expose] def boundaries (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) : Submodule k (piece 𝒜 p) :=
  ((piece 𝒜 (p - 1)).map (differential hΩ)).comap (piece 𝒜 p).subtype

/-- Definitional formula for `KaroubiDeRham.boundaries hΩ p` as the image of degree `p - 1`. -/
theorem boundaries_def (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) :
    boundaries hΩ p = ((piece 𝒜 (p - 1)).map (differential hΩ)).comap (piece 𝒜 p).subtype :=
  rfl

/-- Membership characterization for `KaroubiDeRham.boundaries hΩ p` via `differential hΩ`. -/
theorem mem_boundaries_iff (hΩ : IsDGAlgebra 𝒜 d) {p : ℤ} {x : piece 𝒜 p} :
    x ∈ boundaries hΩ p ↔ ∃ y ∈ piece 𝒜 (p - 1), differential hΩ y = (x : KaroubiDeRham 𝒜) :=
  Submodule.mem_map

/-- An element of `piece 𝒜 p` equal to `differential hΩ y` for `y ∈ piece 𝒜 (p - 1)` lies in
`boundaries hΩ p`. -/
theorem mem_boundaries_of_eq_differential (hΩ : IsDGAlgebra 𝒜 d) {p : ℤ} {x : piece 𝒜 p}
    {y : KaroubiDeRham 𝒜} (hy : y ∈ piece 𝒜 (p - 1)) (hxy : differential hΩ y = x) :
    x ∈ boundaries hΩ p :=
  (mem_boundaries_iff hΩ).mpr ⟨y, hy, hxy⟩

/-- Every Karoubi de Rham coboundary is a Karoubi de Rham cocycle. -/
theorem boundaries_le_cycles (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) : boundaries hΩ p ≤ cycles hΩ p :=
  fun _ hx ↦
    let ⟨_, _, hy⟩ := (mem_boundaries_iff hΩ).mp hx
    (mem_cycles_iff hΩ).mpr (by rw [← hy, differential_differential])

/-- Degree-`p` **Karoubi de Rham cohomology** `HDR^p(Ω, d) = ker d̄_p ⧸ im d̄_{p-1}`. -/
@[expose] def Cohomology (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) : Type _ :=
  cycles hΩ p ⧸ (boundaries hΩ p).comap (cycles hΩ p).subtype

/-- Additive commutative group structure on `KaroubiDeRham.Cohomology hΩ p`. -/
instance instAddCommGroupCohomology (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) :
    AddCommGroup (Cohomology hΩ p) :=
  Submodule.Quotient.addCommGroup _

/-- `k`-module structure on `KaroubiDeRham.Cohomology hΩ p`. -/
instance instModuleCohomology (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) : Module k (Cohomology hΩ p) :=
  Submodule.Quotient.module _

/-- Default zero element of `KaroubiDeRham.Cohomology hΩ p`. -/
instance instInhabitedCohomology (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) :
    Inhabited (Cohomology hΩ p) :=
  ⟨0⟩

/-- Canonical quotient projection from degree-`p` Karoubi de Rham cycles onto `Cohomology hΩ p`. -/
@[expose] def cohomologyMk (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) : cycles hΩ p →ₗ[k] Cohomology hΩ p :=
  ((boundaries hΩ p).comap (cycles hΩ p).subtype).mkQ

/-- Surjectivity of `KaroubiDeRham.cohomologyMk hΩ p`. -/
theorem cohomologyMk_surjective (hΩ : IsDGAlgebra 𝒜 d) (p : ℤ) :
    Function.Surjective (cohomologyMk hΩ p) :=
  Submodule.mkQ_surjective _

/-- A Karoubi de Rham cycle has zero cohomology class iff it lies in `boundaries hΩ p`. -/
@[simp, grind =]
theorem cohomologyMk_eq_zero_iff (hΩ : IsDGAlgebra 𝒜 d) {p : ℤ} {z : cycles hΩ p} :
    cohomologyMk hΩ p z = 0 ↔ (z : piece 𝒜 p) ∈ boundaries hΩ p :=
  Submodule.Quotient.mk_eq_zero _

end Differential

end KaroubiDeRham

section Functoriality

variable {Ω' Ω'' : Type*} [Ring Ω'] [Algebra k Ω'] [Ring Ω''] [Algebra k Ω'']
  {𝒜 : ℤ → Submodule k Ω} {𝒜' : ℤ → Submodule k Ω'} {𝒜'' : ℤ → Submodule k Ω''}
  [GradedAlgebra 𝒜] [GradedAlgebra 𝒜'] [GradedAlgebra 𝒜'']
  {d : Ω →ₗ[k] Ω} {d' : Ω' →ₗ[k] Ω'} {d'' : Ω'' →ₗ[k] Ω''}
  {hΩ : IsDGAlgebra 𝒜 d} {hΩ' : IsDGAlgebra 𝒜' d'} {hΩ'' : IsDGAlgebra 𝒜'' d''}

/-- DG-algebra morphisms preserve the graded commutator submodule. -/
theorem DGAlgHom.map_mem_gradedCommutatorSubmodule (Φ : DGAlgHom hΩ hΩ') {z : Ω}
    (hz : z ∈ gradedCommutatorSubmodule 𝒜) : Φ z ∈ gradedCommutatorSubmodule 𝒜' := by
  have hle : gradedCommutatorSubmodule 𝒜 ≤
      LinearMap.ker ((KaroubiDeRham.mk 𝒜').comp Φ.toGradedAlgHom.toAlgHom.toLinearMap) :=
    (gradedCommutatorSubmodule_le_ker_iff _).mpr fun hx hy ↦ by
      simpa using KaroubiDeRham.mk_mul_comm
        (GradedFunLike.map_mem Φ hx) (GradedFunLike.map_mem Φ hy)
  exact KaroubiDeRham.mk_eq_zero_iff.mp (LinearMap.mem_ker.mp (hle hz))

namespace KaroubiDeRham

/-- Functorial `k`-linear map `DR•(Φ)` on Karoubi complexes induced by `Φ : DGAlgHom hΩ hΩ'`. -/
@[expose] def map (Φ : DGAlgHom hΩ hΩ') : KaroubiDeRham 𝒜 →ₗ[k] KaroubiDeRham 𝒜' :=
  Submodule.mapQ (gradedCommutatorSubmodule 𝒜) (gradedCommutatorSubmodule 𝒜')
    Φ.toGradedAlgHom.toAlgHom.toLinearMap
    fun _ hz ↦ DGAlgHom.map_mem_gradedCommutatorSubmodule Φ hz

/-- Definitional formula for `KaroubiDeRham.map Φ` via `Submodule.mapQ`. -/
theorem map_def (Φ : DGAlgHom hΩ hΩ') :
    map Φ = Submodule.mapQ (gradedCommutatorSubmodule 𝒜) (gradedCommutatorSubmodule 𝒜')
      Φ.toGradedAlgHom.toAlgHom.toLinearMap
      (fun _ hz ↦ DGAlgHom.map_mem_gradedCommutatorSubmodule Φ hz) :=
  rfl

/-- Evaluation of `KaroubiDeRham.map Φ` on `KaroubiDeRham.mk 𝒜 ω`. -/
@[simp, grind =]
theorem map_mk (Φ : DGAlgHom hΩ hΩ') (ω : Ω) : map Φ (mk 𝒜 ω) = mk 𝒜' (Φ ω) := rfl

/-- `KaroubiDeRham.map Φ` preserves homogeneous pieces `piece 𝒜 p → piece 𝒜' p`. -/
theorem map_mem_piece (Φ : DGAlgHom hΩ hΩ') {p : ℤ} {x : KaroubiDeRham 𝒜} (hx : x ∈ piece 𝒜 p) :
    map Φ x ∈ piece 𝒜' p := by
  obtain ⟨ω, hω, rfl⟩ := hx
  exact ⟨Φ ω, GradedFunLike.map_mem Φ hω, map_mk Φ ω⟩

/-- `KaroubiDeRham.map Φ` intertwines the descended Karoubi de Rham differentials. -/
@[simp, grind =]
theorem differential_map (Φ : DGAlgHom hΩ hΩ') (x : KaroubiDeRham 𝒜) :
    differential hΩ' (map Φ x) = map Φ (differential hΩ x) := by
  obtain ⟨ω, rfl⟩ := mk_surjective 𝒜 x
  simp [Φ.map_d]

/-- Functorial identity law `DR•(id) = id` on `KaroubiDeRham 𝒜`. -/
@[simp]
theorem map_id (hΩ : IsDGAlgebra 𝒜 d) : map (DGAlgHom.id hΩ) = LinearMap.id :=
  hom_ext fun _ ↦ by simp

/-- Functorial composition law `DR•(Ψ ∘ Φ) = DR•(Ψ) ∘ₗ DR•(Φ)`. -/
theorem map_comp (Ψ : DGAlgHom hΩ' hΩ'') (Φ : DGAlgHom hΩ hΩ') :
    map (Ψ.comp Φ) = (map Ψ).comp (map Φ) :=
  hom_ext fun _ ↦ by simp

end KaroubiDeRham

end Functoriality

end GradedCommutator

/-- For the trivial grading `trivialGrading k k` on a commutative ring `k`, the graded commutator
submodule vanishes. -/
theorem gradedCommutatorSubmodule_trivialGrading_eq_bot (k : Type*) [CommRing k] :
    gradedCommutatorSubmodule (k := k) (Ω := k) (trivialGrading k k) = ⊥ :=
  (gradedCommutatorSubmodule_eq_bot_iff (k := k) (Ω := k)
    (𝒜 := trivialGrading k k)).mpr inferInstance

/-! ### Closed graded traces supported in degree `n` and truncated de Rham duality -/

section ClosedGradedTraces

variable {k Ω : Type*} [CommRing k] [Ring Ω] [Algebra k Ω]

/-- The `k`-submodule `𝒯^n_cl(Ω, d; M)` of closed graded traces supported in degree `n`. -/
@[expose] def closedGradedTraceSubmodule (𝒜 : ℤ → Submodule k Ω) (d : Ω →ₗ[k] Ω) (M : Type*)
    [AddCommGroup M] [Module k M] (n : ℕ) : Submodule k (Ω →ₗ[k] M) where
  carrier := {τ | IsClosedGradedTrace 𝒜 d n τ ∧ ∀ p : ℤ, p ≠ (n : ℤ) → ∀ x ∈ 𝒜 p, τ x = 0}
  zero_mem' := ⟨⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩, fun _ _ _ _ ↦ rfl⟩
  add_mem' h₁ h₂ :=
    ⟨⟨fun hx ↦ by simp [h₁.1.map_map_eq_zero hx, h₂.1.map_map_eq_zero hx],
      fun hx hy hpq ↦ by simp [h₁.1.map_mul_comm hx hy hpq, h₂.1.map_mul_comm hx hy hpq, smul_add]⟩,
     fun p hp x hx ↦ by simp [h₁.2 p hp x hx, h₂.2 p hp x hx]⟩
  smul_mem' r τ hτ :=
    ⟨⟨fun hx ↦ by simp [hτ.1.map_map_eq_zero hx],
      fun hx hy hpq ↦ by simp [hτ.1.map_mul_comm hx hy hpq, Units.smul_def, smul_comm r]⟩,
     fun p hp x hx ↦ by simp [hτ.2 p hp x hx]⟩

/-- Carrier characterization of `closedGradedTraceSubmodule 𝒜 d M n`. -/
theorem closedGradedTraceSubmodule_def (𝒜 : ℤ → Submodule k Ω) (d : Ω →ₗ[k] Ω) (M : Type*)
    [AddCommGroup M] [Module k M] (n : ℕ) :
    (closedGradedTraceSubmodule 𝒜 d M n : Set (Ω →ₗ[k] M)) =
      {τ | IsClosedGradedTrace 𝒜 d n τ ∧ ∀ p : ℤ, p ≠ (n : ℤ) → ∀ x ∈ 𝒜 p, τ x = 0} :=
  rfl

variable {M : Type*} [AddCommGroup M] [Module k M]

/-- Membership characterization for `closedGradedTraceSubmodule 𝒜 d M n`. -/
theorem mem_closedGradedTraceSubmodule_iff {𝒜 : ℤ → Submodule k Ω} {d : Ω →ₗ[k] Ω} {n : ℕ}
    {τ : Ω →ₗ[k] M} :
    τ ∈ closedGradedTraceSubmodule 𝒜 d M n ↔
      IsClosedGradedTrace 𝒜 d n τ ∧ ∀ p : ℤ, p ≠ (n : ℤ) → ∀ x ∈ 𝒜 p, τ x = 0 :=
  Iff.rfl

/-- Every element of `closedGradedTraceSubmodule 𝒜 d M n` is a closed graded trace of degree `n`. -/
theorem isClosedGradedTrace_of_mem_closedGradedTraceSubmodule {𝒜 : ℤ → Submodule k Ω}
    {d : Ω →ₗ[k] Ω} {n : ℕ} {τ : Ω →ₗ[k] M} (hτ : τ ∈ closedGradedTraceSubmodule 𝒜 d M n) :
    IsClosedGradedTrace 𝒜 d n τ :=
  hτ.1

/-- Every element of `closedGradedTraceSubmodule 𝒜 d M n` vanishes on homogeneous elements of degree
`p ≠ n`. -/
theorem apply_eq_zero_of_mem_closedGradedTraceSubmodule {𝒜 : ℤ → Submodule k Ω}
    {d : Ω →ₗ[k] Ω} {n : ℕ} {τ : Ω →ₗ[k] M} (hτ : τ ∈ closedGradedTraceSubmodule 𝒜 d M n)
    {p : ℤ} (hp : p ≠ (n : ℤ)) {x : Ω} (hx : x ∈ 𝒜 p) : τ x = 0 :=
  hτ.2 p hp x hx

section Truncated

variable {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}

/-- The **truncated noncommutative de Rham quotient** `DR^n(Ω) ⧸ d̄(DR^{n-1}(Ω))` in degree `n`. -/
@[expose] def TruncatedDeRham (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) : Type _ :=
  KaroubiDeRham.piece 𝒜 n ⧸
    ((KaroubiDeRham.piece 𝒜 (n - 1)).map (KaroubiDeRham.differential hΩ)).comap
      (KaroubiDeRham.piece 𝒜 n).subtype

namespace TruncatedDeRham

/-- Additive commutative group structure on `TruncatedDeRham hΩ n`. -/
instance instAddCommGroup (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) : AddCommGroup (TruncatedDeRham hΩ n) :=
  Submodule.Quotient.addCommGroup _

/-- `k`-module structure on `TruncatedDeRham hΩ n`. -/
instance instModule (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) : Module k (TruncatedDeRham hΩ n) :=
  Submodule.Quotient.module _

/-- Default zero element of `TruncatedDeRham hΩ n`. -/
instance instInhabited (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) : Inhabited (TruncatedDeRham hΩ n) := ⟨0⟩

/-- Canonical `k`-linear quotient projection `DR^n(Ω) →ₗ[k] TruncatedDeRham hΩ n`. -/
@[expose] def mk (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) :
    KaroubiDeRham.piece 𝒜 n →ₗ[k] TruncatedDeRham hΩ n :=
  (((KaroubiDeRham.piece 𝒜 (n - 1)).map (KaroubiDeRham.differential hΩ)).comap
    (KaroubiDeRham.piece 𝒜 n).subtype).mkQ

/-- Surjectivity of `TruncatedDeRham.mk hΩ n`. -/
theorem mk_surjective (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) : Function.Surjective (mk hΩ n) :=
  Submodule.mkQ_surjective _

/-- `TruncatedDeRham.mk hΩ n x = 0` iff `x` lies in `d̄(DR^{n-1}(Ω))`. -/
@[simp, grind =]
theorem mk_eq_zero_iff (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) {x : KaroubiDeRham.piece 𝒜 n} :
    mk hΩ n x = 0 ↔
      (x : KaroubiDeRham 𝒜) ∈ (KaroubiDeRham.piece 𝒜 (n - 1)).map (KaroubiDeRham.differential hΩ) :=
  Submodule.Quotient.mk_eq_zero _

/-- The degree-`n` homogeneous truncated de Rham projection `Ω →ₗ[k] TruncatedDeRham hΩ n`. -/
@[expose] noncomputable def proj (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) :
    Ω →ₗ[k] TruncatedDeRham hΩ n :=
  ((mk hΩ n).comp (((KaroubiDeRham.mk 𝒜).comp (𝒜 n).subtype).codRestrict
      (KaroubiDeRham.piece 𝒜 n) fun x ↦ KaroubiDeRham.mk_mem_piece 𝒜 x.2)).comp <|
    (DirectSum.component k ℤ (fun i ↦ 𝒜 i) n).comp (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

/-- On `x ∈ 𝒜 n`, `TruncatedDeRham.proj hΩ n x` is the quotient class of `KaroubiDeRham.mk 𝒜 x`. -/
@[simp, grind =]
theorem proj_of_mem_same (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) {x : Ω} (hx : x ∈ 𝒜 n) :
    proj hΩ n x = mk hΩ n ⟨KaroubiDeRham.mk 𝒜 x, KaroubiDeRham.mk_mem_piece 𝒜 hx⟩ := by
  simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem 𝒜 hx, ← DirectSum.lof_eq_of k, DirectSum.component.lof_self]
  rfl

/-- `TruncatedDeRham.proj hΩ n` vanishes on homogeneous elements of degree `p ≠ n`. -/
theorem proj_of_mem_ne (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) {p : ℤ} (hp : p ≠ (n : ℤ)) {x : Ω}
    (hx : x ∈ 𝒜 p) : proj hΩ n x = 0 := by
  simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem 𝒜 hx, ← DirectSum.lof_eq_of k,
    DirectSum.component.of, dite_eq_right hp, map_zero, map_zero]

/-- `TruncatedDeRham.proj hΩ n` kills `d x` for every `x ∈ 𝒜 (n - 1)`. -/
@[simp, grind =]
theorem proj_differential_of_mem_pred (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) {x : Ω}
    (hx : x ∈ 𝒜 ((n : ℤ) - 1)) : proj hΩ n (d x) = 0 := by
  rw [proj_of_mem_same hΩ n (by simpa using hΩ.map_mem hx), mk_eq_zero_iff]
  exact ⟨KaroubiDeRham.mk 𝒜 x, KaroubiDeRham.mk_mem_piece 𝒜 hx, KaroubiDeRham.differential_mk hΩ x⟩

/-- Koszul graded-traciality of `TruncatedDeRham.proj hΩ n` in total degree `p + q = n`. -/
theorem proj_mul_comm (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) {p q : ℤ} {x y : Ω}
    (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q) (hpq : p + q = n) :
    proj hΩ n (x * y) = (p * q).negOnePow • proj hΩ n (y * x) := by
  have hxy : x * y ∈ 𝒜 n := hpq ▸ SetLike.mul_mem_graded hx hy
  have hyx : y * x ∈ 𝒜 n := (add_comm q p ▸ hpq) ▸ SetLike.mul_mem_graded hy hx
  rw [proj_of_mem_same hΩ n hxy, proj_of_mem_same hΩ n hyx, Units.smul_def, ← map_zsmul,
    ← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  change KaroubiDeRham.mk 𝒜 (x * y) - (p * q).negOnePow.val • KaroubiDeRham.mk 𝒜 (y * x) ∈ _
  rw [KaroubiDeRham.mk_mul_comm hx hy, Units.smul_def, sub_self]
  exact zero_mem _

/-- Extensionality for `k`-linear maps out of `TruncatedDeRham hΩ n` on `𝒜 n`. -/
@[ext]
theorem hom_ext {N : Type*} [AddCommMonoid N] [Module k N]
    {hΩ : IsDGAlgebra 𝒜 d} {n : ℕ} {f g : TruncatedDeRham hΩ n →ₗ[k] N}
    (h : ∀ x ∈ 𝒜 n, f (proj hΩ n x) = g (proj hΩ n x)) : f = g :=
  LinearMap.ext fun q ↦ by
    obtain ⟨y, rfl⟩ := mk_surjective hΩ n q
    obtain ⟨x, hx, hmk⟩ := y.2
    rw [show y = ⟨KaroubiDeRham.mk 𝒜 x, KaroubiDeRham.mk_mem_piece 𝒜 hx⟩ from Subtype.ext hmk.symm,
      ← proj_of_mem_same hΩ n hx]
    exact h x hx

end TruncatedDeRham

private theorem gradedCommutatorSubmodule_le_ker_of_mem_closedGradedTraceSubmodule (n : ℕ)
    (τ : closedGradedTraceSubmodule 𝒜 d M n) :
    gradedCommutatorSubmodule 𝒜 ≤ LinearMap.ker τ.1 := fun z hz ↦ by
  classical
  rw [LinearMap.mem_ker, ← DirectSum.sum_support_decompose 𝒜 z, map_sum,
    Finset.sum_eq_single (n : ℤ)
      (fun j _ hj ↦ apply_eq_zero_of_mem_closedGradedTraceSubmodule τ.2 hj
        (DirectSum.decompose 𝒜 z j).2)
      fun hn ↦ by rw [DFinsupp.notMem_support_iff.mp hn, Submodule.coe_zero, map_zero]]
  exact LinearMap.mem_ker.mp <|
    ((gradedCommutatorPiece_le_ker_iff τ.1).mpr τ.2.1.map_mul_comm)
      (decompose_mem_gradedCommutatorPiece hz n)

private def closedGradedTraceToTruncated (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ)
    (τ : closedGradedTraceSubmodule 𝒜 d M n) : TruncatedDeRham hΩ n →ₗ[k] M :=
  have hker := gradedCommutatorSubmodule_le_ker_of_mem_closedGradedTraceSubmodule n τ
  (KaroubiDeRham.boundaries hΩ n).liftQ
    (((gradedCommutatorSubmodule 𝒜).liftQ τ.1 hker).comp (KaroubiDeRham.piece 𝒜 n).subtype)
    fun x hx ↦ by
      obtain ⟨_, ⟨y, hy, rfl⟩, hdu⟩ := Submodule.mem_map.mp hx
      rw [KaroubiDeRham.differential_mk] at hdu
      change ((gradedCommutatorSubmodule 𝒜).liftQ τ.1 hker)
        ((KaroubiDeRham.piece 𝒜 n).subtype x) = 0
      rw [← hdu]
      exact τ.2.1.map_map_eq_zero hy

private theorem closedGradedTraceToTruncated_comp_proj (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ)
    (τ : closedGradedTraceSubmodule 𝒜 d M n) (ω : Ω) :
    closedGradedTraceToTruncated hΩ n τ (TruncatedDeRham.proj hΩ n ω) = τ.1 ω := by
  induction ω using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero, map_zero, map_zero]
  | @homogeneous p x =>
    by_cases hp : p = (n : ℤ)
    · subst hp
      rw [TruncatedDeRham.proj_of_mem_same hΩ n x.2]
      rfl
    · rw [TruncatedDeRham.proj_of_mem_ne hΩ n hp x.2, map_zero,
        apply_eq_zero_of_mem_closedGradedTraceSubmodule τ.2 hp x.2]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem comp_proj_mem_closedGradedTraceSubmodule (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ)
    (φ : TruncatedDeRham hΩ n →ₗ[k] M) :
    φ.comp (TruncatedDeRham.proj hΩ n) ∈ closedGradedTraceSubmodule 𝒜 d M n :=
  ⟨⟨fun hx ↦ by simp [TruncatedDeRham.proj_differential_of_mem_pred hΩ n hx],
    fun hx hy hpq ↦ by simp [TruncatedDeRham.proj_mul_comm hΩ n hx hy hpq, Units.smul_def]⟩,
   fun p hp x hx ↦ by simp [TruncatedDeRham.proj_of_mem_ne hΩ n hp hx]⟩

/-- **Closed Graded Trace Classification**: `(TruncatedDeRham hΩ n →ₗ[k] M) ≃ₗ[k] 𝒯^n_cl`. -/
noncomputable def closedGradedTraceEquiv (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ) :
    (TruncatedDeRham hΩ n →ₗ[k] M) ≃ₗ[k] closedGradedTraceSubmodule 𝒜 d M n :=
  LinearEquiv.ofLinearMap
    { toFun := fun φ ↦
        ⟨φ.comp (TruncatedDeRham.proj hΩ n), comp_proj_mem_closedGradedTraceSubmodule hΩ n φ⟩
      map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl }
    { toFun := closedGradedTraceToTruncated hΩ n
      map_add' := fun _ _ ↦ TruncatedDeRham.hom_ext fun x hx ↦ by
        rw [LinearMap.add_apply, TruncatedDeRham.proj_of_mem_same hΩ n hx]
        rfl
      map_smul' := fun _ _ ↦ TruncatedDeRham.hom_ext fun x hx ↦ by
        rw [LinearMap.smul_apply, RingHom.id_apply, TruncatedDeRham.proj_of_mem_same hΩ n hx]
        rfl }
    (LinearMap.ext fun τ ↦ Subtype.ext <| LinearMap.ext fun ω ↦
      closedGradedTraceToTruncated_comp_proj hΩ n τ ω)
    (LinearMap.ext fun φ ↦ TruncatedDeRham.hom_ext fun x hx ↦ by
      change closedGradedTraceToTruncated hΩ n ⟨φ.comp (TruncatedDeRham.proj hΩ n), _⟩
        (TruncatedDeRham.proj hΩ n x) = φ (TruncatedDeRham.proj hΩ n x)
      rw [TruncatedDeRham.proj_of_mem_same hΩ n hx]
      exact congrArg φ (TruncatedDeRham.proj_of_mem_same hΩ n hx))

/-- `closedGradedTraceEquiv hΩ n φ` acts on `Ω` by `φ.comp (TruncatedDeRham.proj hΩ n)`. -/
@[simp, grind =]
theorem coe_closedGradedTraceEquiv_apply (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ)
    (φ : TruncatedDeRham hΩ n →ₗ[k] M) :
    (closedGradedTraceEquiv hΩ n φ : Ω →ₗ[k] M) = φ.comp (TruncatedDeRham.proj hΩ n) := by
  change (⟨φ.comp (TruncatedDeRham.proj hΩ n), _⟩ : closedGradedTraceSubmodule 𝒜 d M n).1 = _
  rfl

/-- Pointwise evaluation of `closedGradedTraceEquiv hΩ n φ` on `ω : Ω`. -/
@[grind =]
theorem closedGradedTraceEquiv_apply_apply (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ)
    (φ : TruncatedDeRham hΩ n →ₗ[k] M) (ω : Ω) :
    (closedGradedTraceEquiv hΩ n φ : Ω →ₗ[k] M) ω = φ (TruncatedDeRham.proj hΩ n ω) := by
  simp

/-- Evaluation of `(closedGradedTraceEquiv hΩ n).symm τ` on a degree-`n` quotient class. -/
@[simp, grind =]
theorem closedGradedTraceEquiv_symm_mk (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ)
    (τ : closedGradedTraceSubmodule 𝒜 d M n) {x : Ω} (hx : x ∈ 𝒜 n) :
    (closedGradedTraceEquiv hΩ n).symm τ
      (TruncatedDeRham.mk hΩ n ⟨KaroubiDeRham.mk 𝒜 x, KaroubiDeRham.mk_mem_piece 𝒜 hx⟩) =
      (τ : Ω →ₗ[k] M) x := by
  change closedGradedTraceToTruncated hΩ n τ _ = _
  rfl

/-- On `x ∈ 𝒜 n`, `(closedGradedTraceEquiv hΩ n).symm τ (proj hΩ n x)` equals `τ x`. -/
@[grind =]
theorem closedGradedTraceEquiv_symm_proj_of_mem (hΩ : IsDGAlgebra 𝒜 d) (n : ℕ)
    (τ : closedGradedTraceSubmodule 𝒜 d M n) {x : Ω} (hx : x ∈ 𝒜 n) :
    (closedGradedTraceEquiv hΩ n).symm τ (TruncatedDeRham.proj hΩ n x) = (τ : Ω →ₗ[k] M) x := by
  simp [hx]

end Truncated

end ClosedGradedTraces

/-! ### Specialization to universal differential forms and cyclic cocycle duality -/

namespace UniversalForms

open TauCeti.UniversalForms

noncomputable section

local notation "Ω•[" k ", " A "]" => ⨁ m, TauCeti.UniversalForms k A m
local notation "DR[" k ", " A "]" => KaroubiDeRham (k := k) (Ω := Ω•[k, A]) (grading k A)
local notation "DR⁰[" k ", " A "]" => KaroubiDeRham.piece (k := k) (Ω := Ω•[k, A]) (grading k A) 0
local notation "πDR[" k ", " A "]" => KaroubiDeRham.mk (k := k) (Ω := Ω•[k, A]) (grading k A)
local notation "𝒯cl[" k ", " A ", " M ", " n "]" =>
  closedGradedTraceSubmodule (k := k) (Ω := Ω•[k, A]) (grading k A) (differential k A) M n
local notation "Multilin[" k ", " A ", " M ", " d "]" =>
  MultilinearMap (RingHom.id k) (fun _ : Fin d ↦ A) M

section AlgebraDuality

private theorem trace_one_eq_zero {k A M : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    [AddCommGroup M] [Module k M] (ψ : Multilin[k, A, M, 1]) : trace ψ (1 : Ω•[k, A]) = 0 := by
  rw [one_def, trace_of_word, Unitization.snd_one]
  exact ψ.map_coord_zero 0 (Fin.cons_zero _ _)

variable {k A M : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] [AddCommGroup M] [Module k M]

/-- For every cyclic `n`-cocycle `φ`, `TauCeti.UniversalForms.trace φ` lies in `𝒯cl[k, A, M, n]`. -/
theorem trace_mem_closedGradedTraceSubmodule {n : ℕ} (φ : cyclicCocycles k A M n) :
    trace ((φ : cyclicCochains k A M n) : Multilin[k, A, M, n + 1]) ∈ 𝒯cl[k, A, M, n] := by
  refine ⟨isClosedGradedTrace_trace φ, fun p hp x hx ↦ ?_⟩
  rcases eq_of_mem_grading hx with rfl | ⟨m, ω, rfl, rfl⟩
  · exact map_zero _
  · exact trace_of_of_ne _ (fun h ↦ hp (by exact_mod_cast h)) ω

/-- Positive-degree closed graded traces on `Ω•(A)` equal `trace (cycleCharacter ...)`. -/
theorem eq_trace_cycleCharacter_of_mem_closedGradedTraceSubmodule_succ (n : ℕ)
    {τ : Ω•[k, A] →ₗ[k] M} (hτ : τ ∈ 𝒯cl[k, A, M, n + 1]) :
    τ = trace (cycleCharacter (R := k) (Ω := Ω•[k, A]) (differential k A) τ (ι k A) (n + 1)) := by
  refine DirectSum.linearMap_ext k fun m ↦ LinearMap.ext fun ω ↦ ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
  by_cases hm : m = n + 1
  · subst hm
    -- Step 1: decompose `ω` into `(x.fst • 1 + x.snd) da₀ ⋯ daₙ` and kill the exact `1`-term.
    induction ω using induction_on k A with
    | hword x a =>
      rw [word_eq_smul_one_add, map_add, DirectSum.of_smul, map_add, map_add, map_smul, map_smul]
      have h1 : τ (DirectSum.of _ (n + 1) (word k A 1 a)) = 0 :=
        of_word_one_eq_differential (k := k) (A := A) a ▸
          hτ.1.map_map_eq_zero (by simpa using of_mem_grading _)
      have h2 : trace (cycleCharacter (R := k) (Ω := Ω•[k, A]) (differential k A) τ (ι k A) (n + 1))
          (DirectSum.of _ (n + 1) (word k A 1 a)) = 0 := by
        rw [of_word_one_eq_differential, trace_differential]
      -- Step 2: match the remaining `ι(x.snd) da₀ ⋯ daₙ` term via `cycleForm_ι`.
      rw [h1, h2, smul_zero, zero_add, zero_add, trace_of_word, Unitization.snd_inr,
        cycleCharacter_apply, cycleForm_ι, Fin.cons_zero, Fin.tail_cons]
    | hadd ω η hω hη => simp only [map_add, hω, hη]
  · rw [apply_eq_zero_of_mem_closedGradedTraceSubmodule hτ (by exact_mod_cast hm)
      (of_mem_grading ω), trace_of_of_ne _ hm ω]

/-- `k`-linear map sending a degree-`n` closed graded trace on `Ω•(A)` to its cyclic `n`-cocycle. -/
@[expose] def closedGradedTraceToCyclicCocycle (n : ℕ) :
    𝒯cl[k, A, M, n] →ₗ[k] cyclicCocycles k A M n where
  toFun τ := cycleCocycle (isDGAlgebra k A) ι_mem_grading τ.2.1
  map_add' _ _ := Subtype.ext <| Subtype.ext <| MultilinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := Subtype.ext <| Subtype.ext <| MultilinearMap.ext fun _ ↦ by simp

/-- **Positive-Degree Cyclic / Closed Graded Trace Duality**: `Z^{n+1}_λ(A; M) ≃ₗ[k] 𝒯^{n+1}_cl`. -/
@[expose] def cyclicCocyclesEquivClosedGradedTraceSucc (n : ℕ) :
    cyclicCocycles k A M (n + 1) ≃ₗ[k] 𝒯cl[k, A, M, n + 1] :=
  LinearEquiv.ofLinearMap
    { toFun := fun φ ↦ ⟨trace ((φ : cyclicCochains k A M (n + 1)) : Multilin[k, A, M, n + 2]),
        trace_mem_closedGradedTraceSubmodule φ⟩
      map_add' := fun _ _ ↦ Subtype.ext <| trace_add _ _
      map_smul' := fun c _ ↦ Subtype.ext <| trace_smul c _ }
    (closedGradedTraceToCyclicCocycle (n + 1))
    (LinearMap.ext fun τ ↦ Subtype.ext <| by
      change trace ((cycleCocycle (isDGAlgebra k A) ι_mem_grading τ.2.1 :
        cyclicCochains k A M (n + 1)) : Multilin[k, A, M, n + 2]) = τ.1
      rw [coe_cycleCocycle]
      exact (eq_trace_cycleCharacter_of_mem_closedGradedTraceSubmodule_succ n τ.2).symm)
    (LinearMap.ext fun φ ↦ cycleCocycle_trace φ)

/-- The underlying linear map of `cyclicCocyclesEquivClosedGradedTraceSucc n φ` is `trace φ`. -/
@[simp, grind =]
theorem coe_cyclicCocyclesEquivClosedGradedTraceSucc_apply (n : ℕ)
    (φ : cyclicCocycles k A M (n + 1)) :
    (cyclicCocyclesEquivClosedGradedTraceSucc (k := k) (A := A) (M := M) n φ : Ω•[k, A] →ₗ[k] M) =
      trace ((φ : cyclicCochains k A M (n + 1)) : Multilin[k, A, M, n + 2]) :=
  rfl

/-- The inverse of `cyclicCocyclesEquivClosedGradedTraceSucc n` takes `τ` to its `cycleCocycle`. -/
@[simp, grind =]
theorem cyclicCocyclesEquivClosedGradedTraceSucc_symm_apply (n : ℕ) (τ : 𝒯cl[k, A, M, n + 1]) :
    (cyclicCocyclesEquivClosedGradedTraceSucc (k := k) (A := A) (M := M) n).symm τ =
      cycleCocycle (isDGAlgebra k A) ι_mem_grading τ.2.1 :=
  rfl

/-- **Karoubi De Rham / Cyclic Cocycle Duality**: `(DR^{n+1}(A) ⧸ d̄(DR^n) →ₗ M) ≃ₗ Z^{n+1}_λ`. -/
@[expose] def truncatedDeRhamDualEquivCyclicCocyclesSucc (n : ℕ) :
    (TruncatedDeRham (isDGAlgebra k A) (n + 1) →ₗ[k] M) ≃ₗ[k] cyclicCocycles k A M (n + 1) :=
  (closedGradedTraceEquiv (M := M) (isDGAlgebra k A) (n + 1)).trans
    (cyclicCocyclesEquivClosedGradedTraceSucc n).symm

/-- Definitional factorization of `truncatedDeRhamDualEquivCyclicCocyclesSucc n`. -/
theorem truncatedDeRhamDualEquivCyclicCocyclesSucc_def (n : ℕ) :
    truncatedDeRhamDualEquivCyclicCocyclesSucc (k := k) (A := A) (M := M) n =
      (closedGradedTraceEquiv (M := M) (isDGAlgebra k A) (n + 1)).trans
        (cyclicCocyclesEquivClosedGradedTraceSucc n).symm :=
  rfl

/-- Evaluation of `truncatedDeRhamDualEquivCyclicCocyclesSucc n φ` on a tuple `a`. -/
@[simp, grind =]
theorem coe_truncatedDeRhamDualEquivCyclicCocyclesSucc_apply_apply (n : ℕ)
    (φ : TruncatedDeRham (isDGAlgebra k A) (n + 1) →ₗ[k] M) (a : Fin (n + 2) → A) :
    ((truncatedDeRhamDualEquivCyclicCocyclesSucc n φ : cyclicCochains k A M (n + 1)) :
      Multilin[k, A, M, n + 2]) a =
      φ (TruncatedDeRham.proj (isDGAlgebra k A) (n + 1)
        (cycleForm (R := k) (Ω := Ω•[k, A]) (differential k A) (ι k A) (n + 1) a)) := by
  simp [truncatedDeRhamDualEquivCyclicCocyclesSucc_def, cycleCharacter_apply]

/-- Precomposing `(truncatedDeRhamDualEquivCyclicCocyclesSucc n).symm φ` with
`TruncatedDeRham.proj (isDGAlgebra k A) (n + 1)` recovers `TauCeti.UniversalForms.trace φ`. -/
@[grind =]
theorem truncatedDeRhamDualEquivCyclicCocyclesSucc_symm_comp_proj (n : ℕ)
    (φ : cyclicCocycles k A M (n + 1)) :
    ((truncatedDeRhamDualEquivCyclicCocyclesSucc n).symm φ).comp
        (TruncatedDeRham.proj (isDGAlgebra k A) (n + 1)) =
      trace ((φ : cyclicCochains k A M (n + 1)) : Multilin[k, A, M, n + 2]) := by
  rw [← coe_closedGradedTraceEquiv_apply, truncatedDeRhamDualEquivCyclicCocyclesSucc_def,
    LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
    coe_cyclicCocyclesEquivClosedGradedTraceSucc_apply]

/-- Pointwise evaluation of `(truncatedDeRhamDualEquivCyclicCocyclesSucc n).symm φ` on `proj ω`. -/
@[simp, grind =]
theorem truncatedDeRhamDualEquivCyclicCocyclesSucc_symm_proj (n : ℕ)
    (φ : cyclicCocycles k A M (n + 1)) (ω : Ω•[k, A]) :
    (truncatedDeRhamDualEquivCyclicCocyclesSucc n).symm φ
      (TruncatedDeRham.proj (isDGAlgebra k A) (n + 1) ω) =
      trace ((φ : cyclicCochains k A M (n + 1)) : Multilin[k, A, M, n + 2]) ω :=
  LinearMap.congr_fun (truncatedDeRhamDualEquivCyclicCocyclesSucc_symm_comp_proj n φ) ω

/-! ### Degree-zero Karoubi piece and closed graded trace splitting -/

private theorem mul_sub_mul_of_zero_eq_ι_commutator (ω₁ ω₂ : UniversalForms k A 0) :
    DirectSum.of _ 0 ω₁ * DirectSum.of _ 0 ω₂ - DirectSum.of _ 0 ω₂ * DirectSum.of _ 0 ω₁ =
      ι k A ((zeroEquiv k A ω₁).snd * (zeroEquiv k A ω₂).snd -
        (zeroEquiv k A ω₂).snd * (zeroEquiv k A ω₁).snd) := by
  obtain ⟨x₁, rfl⟩ := (zeroEquiv k A).symm.surjective ω₁
  obtain ⟨x₂, rfl⟩ := (zeroEquiv k A).symm.surjective ω₂
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, zeroEquiv_symm_apply,
    zeroEquiv_symm_apply, of_word_mul_of_word, of_word_mul_of_word,
    ← map_sub (DirectSum.of (UniversalForms k A) 0), word_def, word_def,
    ← TensorProduct.sub_tmul, ι_apply, word_def]
  congr 2
  ext
  · simp [mul_comm]
  · simp only [Unitization.toProd_sub, Prod.snd_sub, Unitization.snd_mul, Unitization.inr_sub,
      Unitization.inr_mul, Unitization.fst_inr, Unitization.snd_inr, zero_smul, add_zero, zero_add]
    abel

private def karoubiMkΙ : A →ₗ[k] DR⁰[k, A] where
  toFun a := ⟨πDR[k, A] (ι k A a), KaroubiDeRham.mk_mem_piece _ (ι_mem_grading a)⟩
  map_add' a b := Subtype.ext <| by
    change πDR[k, A] (ι k A (a + b)) = _
    rw [map_add, map_add]
    rfl
  map_smul' r a := Subtype.ext <| by
    change πDR[k, A] (ι k A (r • a)) = _
    simp

private theorem karoubiMkΙ_mul_comm (a b : A) :
    karoubiMkΙ (k := k) (A := A) (a * b) = karoubiMkΙ (k := k) (A := A) (b * a) := by
  apply Subtype.ext
  change πDR[k, A] (ι k A (a * b)) = πDR[k, A] (ι k A (b * a))
  rw [(ι k A).map_mul, (ι k A).map_mul]
  simpa using KaroubiDeRham.mk_mul_comm (k := k) (Ω := Ω•[k, A]) (𝒜 := grading k A)
    (ι_mem_grading a) (ι_mem_grading b)

private theorem gradedCommutatorPiece_zero_le_map_ι :
    gradedCommutatorPiece (k := k) (Ω := Ω•[k, A]) (grading k A) 0 ≤
      (commutatorSubmodule k A).map (LinearMap.ofClass (ι k A)) := by
  rw [gradedCommutatorPiece_def, Submodule.span_le]
  rintro _ ⟨p, q, u, v, hu, hv, hpq, rfl⟩
  rcases eq_of_mem_grading hu with rfl | ⟨n₁, ω₁, rfl, rfl⟩
  · rw [zero_mul, mul_zero, smul_zero, sub_self]
    exact zero_mem _
  rcases eq_of_mem_grading hv with rfl | ⟨n₂, ω₂, rfl, rfl⟩
  · rw [mul_zero, zero_mul, smul_zero, sub_self]
    exact zero_mem _
  obtain ⟨rfl, rfl⟩ : n₁ = 0 ∧ n₂ = 0 := by omega
  rw [Nat.cast_zero, zero_mul, Int.negOnePow_zero, one_smul,
    mul_sub_mul_of_zero_eq_ι_commutator]
  exact ⟨_, mul_sub_mul_mem_commutatorSubmodule k A _ _, rfl⟩

/-- In degree `0`, `Ω^0(A) ∩ [Ω•(A), Ω•(A)]_gr` coincides with `ι([A, A]_k) = (0, [A, A]_k)`. -/
theorem mem_grading_zero_inf_gradedCommutatorSubmodule_iff {x : Ω•[k, A]} :
    x ∈ grading k A 0 ⊓ gradedCommutatorSubmodule (k := k) (Ω := Ω•[k, A]) (grading k A) ↔
      ∃ c ∈ commutatorSubmodule k A, ι k A c = x := by
  constructor
  · intro hx
    rw [inf_gradedCommutatorSubmodule_eq_gradedCommutatorPiece
      (k := k) (Ω := Ω•[k, A]) (grading k A) 0] at hx
    obtain ⟨c, hc, hEq⟩ := gradedCommutatorPiece_zero_le_map_ι hx
    exact ⟨c, hc, hEq⟩
  · rintro ⟨c, hc, rfl⟩
    have hle : commutatorSubmodule k A ≤ LinearMap.ker (karoubiMkΙ (k := k) (A := A)) :=
      (commutatorSubmodule_le_ker_iff _).mpr karoubiMkΙ_mul_comm
    exact ⟨ι_mem_grading c, (KaroubiDeRham.mk_eq_zero_iff (k := k) (Ω := Ω•[k, A])).mp
      (congrArg Subtype.val (LinearMap.mem_ker.mp (hle hc)))⟩

/-- Coordinate characterization of `DirectSum.of (UniversalForms k A) 0 ω ∈ [Ω•(A), Ω•(A)]_gr`. -/
theorem of_zero_mem_gradedCommutatorSubmodule_iff {ω : UniversalForms k A 0} :
    DirectSum.of (UniversalForms k A) 0 ω ∈
        gradedCommutatorSubmodule (k := k) (Ω := Ω•[k, A]) (grading k A) ↔
      (zeroEquiv k A ω).fst = 0 ∧ (zeroEquiv k A ω).snd ∈ commutatorSubmodule k A := by
  have h0 : DirectSum.of _ 0 ω ∈ gradedCommutatorSubmodule (k := k) (Ω := Ω•[k, A]) (grading k A) ↔
      DirectSum.of _ 0 ω ∈ grading k A 0 ⊓ gradedCommutatorSubmodule (k := k) (Ω := Ω•[k, A])
        (grading k A) := ⟨fun h ↦ ⟨of_mem_grading ω, h⟩, fun h ↦ h.2⟩
  rw [h0, mem_grading_zero_inf_gradedCommutatorSubmodule_iff]
  refine ⟨fun ⟨c, hc, hEq⟩ ↦ ?_, fun ⟨hfst, hsnd⟩ ↦
    ⟨_, hsnd, by simp [of_zero_eq_smul_one_add_ι ω, hfst]⟩⟩
  rw [ι_apply, ← zeroEquiv_symm_apply] at hEq
  simpa [DirectSum.of_injective 0 hEq.symm] using hc

private def toScalarCyclicQuotient : Ω•[k, A] →ₗ[k] k × cyclicQuotient k A :=
  (augmentation k A).toGradedAlgHom.toAlgHom.toLinearMap.prod <|
    ((cyclicQuotientMk k A).comp (Unitization.sndHom k k A)).comp <|
      (zeroEquiv k A).toLinearMap.comp (DirectSum.component k ℕ (UniversalForms k A) 0)

private theorem toScalarCyclicQuotient_of_zero (ω : UniversalForms k A 0) :
    toScalarCyclicQuotient (DirectSum.of _ 0 ω) =
      ((zeroEquiv k A ω).fst, cyclicQuotientMk k A (zeroEquiv k A ω).snd) := by
  refine Prod.ext (augmentation_of_zero ω) ?_
  simp [toScalarCyclicQuotient, ← DirectSum.lof_eq_of k]

private theorem toScalarCyclicQuotient_of_ne_zero {m : ℕ} (hm : m ≠ 0) (ω : UniversalForms k A m) :
    toScalarCyclicQuotient (DirectSum.of _ m ω) = 0 := by
  rcases m with _ | m
  · exact absurd rfl hm
  · refine Prod.ext (augmentation_of_succ m ω) ?_
    simp [toScalarCyclicQuotient, ← DirectSum.lof_eq_of k, DirectSum.component.of]

private theorem toScalarCyclicQuotient_mul_comm {p q : ℤ} {x y : Ω•[k, A]}
    (hx : x ∈ grading k A p) (hy : y ∈ grading k A q) :
    toScalarCyclicQuotient (x * y) = (p * q).negOnePow • toScalarCyclicQuotient (y * x) := by
  rcases eq_of_mem_grading hx with rfl | ⟨n₁, ω₁, rfl, rfl⟩
  · simp
  rcases eq_of_mem_grading hy with rfl | ⟨n₂, ω₂, rfl, rfl⟩
  · simp
  by_cases h : n₁ = 0 ∧ n₂ = 0
  · rcases h with ⟨rfl, rfl⟩
    rw [Nat.cast_zero, zero_mul, Int.negOnePow_zero, one_smul, ← sub_eq_zero, ← map_sub,
      mul_sub_mul_of_zero_eq_ι_commutator, ι_apply, toScalarCyclicQuotient_of_zero]
    simp [cyclicQuotientMk_mul_comm]
  · rw [of_mul_of, of_mul_of, toScalarCyclicQuotient_of_ne_zero (by omega),
      toScalarCyclicQuotient_of_ne_zero (by omega), smul_zero]

private def karoubiMkZero : UniversalForms k A 0 →ₗ[k] DR⁰[k, A] where
  toFun ω := ⟨πDR[k, A] (DirectSum.of _ 0 ω), KaroubiDeRham.mk_mem_piece _ (of_mem_grading ω)⟩
  map_add' ω₁ ω₂ := Subtype.ext <| by
    change πDR[k, A] (DirectSum.of _ 0 (ω₁ + ω₂)) = _
    simp
  map_smul' r ω := Subtype.ext <| by
    change πDR[k, A] (DirectSum.of _ 0 (r • ω)) = _
    rw [DirectSum.of_smul, map_smul]
    rfl

private def fromScalarCyclicQuotient : k × cyclicQuotient k A →ₗ[k] DR⁰[k, A] where
  toFun p := p.1 • karoubiMkZero (word k A 1 Fin.elim0) +
    cyclicQuotientLift karoubiMkΙ karoubiMkΙ_mul_comm p.2
  map_add' _ _ := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]
    abel
  map_smul' _ _ := by simp [mul_smul, smul_add]

private def karoubiPieceZeroToProd : DR⁰[k, A] →ₗ[k] k × cyclicQuotient k A where
  toFun y := KaroubiDeRham.lift (k := k) (Ω := Ω•[k, A]) (𝒜 := grading k A)
    toScalarCyclicQuotient toScalarCyclicQuotient_mul_comm y.1
  map_add' x y := map_add _ x.1 y.1
  map_smul' r x := map_smul _ r x.1

private theorem fromScalarCyclicQuotient_apply (r : k) (a : A) :
    (fromScalarCyclicQuotient (r, cyclicQuotientMk k A a) : DR[k, A]) =
      πDR[k, A] (r • 1 + ι k A a) := by
  rw [fromScalarCyclicQuotient, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
    SetLike.val_smul, cyclicQuotientLift_mk]
  change r • πDR[k, A] (DirectSum.of _ 0 (word k A 1 Fin.elim0)) + πDR[k, A] (ι k A a) = _
  rw [← one_def, ← map_smul, ← map_add]

variable (k A) in
/-- **Degree-Zero Karoubi Piece Splitting**: `DR^0(A) ≃ₗ[k] k × cyclicQuotient k A`. -/
def karoubiPieceZeroEquiv : DR⁰[k, A] ≃ₗ[k] k × cyclicQuotient k A :=
  LinearEquiv.ofLinearMap karoubiPieceZeroToProd fromScalarCyclicQuotient
    (LinearMap.ext fun ⟨r, q⟩ ↦ by
      obtain ⟨a, rfl⟩ := cyclicQuotientMk_surjective k A q
      change KaroubiDeRham.lift (k := k) (Ω := Ω•[k, A]) (𝒜 := grading k A)
        toScalarCyclicQuotient toScalarCyclicQuotient_mul_comm
        (fromScalarCyclicQuotient (r, cyclicQuotientMk k A a)).1 = _
      rw [fromScalarCyclicQuotient_apply, KaroubiDeRham.lift_mk, map_add, map_smul, one_def,
        ι_apply, toScalarCyclicQuotient_of_zero, toScalarCyclicQuotient_of_zero]
      ext <;> simp)
    (LinearMap.ext fun y ↦ Subtype.ext <| by
      obtain ⟨x, hx, hmk⟩ := y.2
      obtain ⟨ω, rfl⟩ := mem_grading_zero_iff.mp hx
      rw [show y = karoubiMkZero ω from Subtype.ext hmk.symm]
      change (fromScalarCyclicQuotient (toScalarCyclicQuotient (DirectSum.of _ 0 ω))).1 = _
      rw [toScalarCyclicQuotient_of_zero, fromScalarCyclicQuotient_apply,
        ← of_zero_eq_smul_one_add_ι]
      rfl)

/-- Evaluation of `karoubiPieceZeroEquiv k A` on the Karoubi class of a `0`-form `ω`. -/
@[simp, grind =]
theorem karoubiPieceZeroEquiv_mk_of_zero (ω : UniversalForms k A 0) :
    karoubiPieceZeroEquiv k A ⟨πDR[k, A] (DirectSum.of _ 0 ω),
      KaroubiDeRham.mk_mem_piece _ (of_mem_grading ω)⟩ =
      ((zeroEquiv k A ω).fst, cyclicQuotientMk k A (zeroEquiv k A ω).snd) :=
  toScalarCyclicQuotient_of_zero ω

/-- Coercion of `(karoubiPieceZeroEquiv k A).symm` evaluated on `(r, cyclicQuotientMk k A a)`. -/
@[simp, grind =]
theorem coe_karoubiPieceZeroEquiv_symm_apply (r : k) (a : A) :
    ((karoubiPieceZeroEquiv k A).symm (r, cyclicQuotientMk k A a) : DR[k, A]) =
      πDR[k, A] (r • 1 + ι k A a) :=
  fromScalarCyclicQuotient_apply r a

private def unitTrace : M →ₗ[k] Ω•[k, A] →ₗ[k] M where
  toFun m₀ :=
    (LinearMap.toSpanSingleton k M m₀).comp (augmentation k A).toGradedAlgHom.toAlgHom.toLinearMap
  map_add' _ _ := LinearMap.ext fun _ ↦ smul_add _ _ _
  map_smul' r m₀ := LinearMap.ext fun z ↦ by
    change augmentation k A z • (r • m₀) = r • (augmentation k A z • m₀)
    rw [smul_comm]

private theorem unitTrace_of_ne_zero (m₀ : M) {m : ℕ} (hm : m ≠ 0) (ω : UniversalForms k A m) :
    unitTrace m₀ (DirectSum.of _ m ω) = 0 := by
  rcases m with _ | m
  · exact absurd rfl hm
  · change augmentation k A (DirectSum.of _ (m + 1) ω) • m₀ = 0
    rw [augmentation_of_succ, zero_smul]

private theorem unitTrace_one (m₀ : M) : unitTrace (k := k) (A := A) m₀ 1 = m₀ := by
  change augmentation k A 1 • m₀ = m₀
  rw [augmentation_one, one_smul]

private theorem unitTrace_ι (m₀ : M) (a : A) : unitTrace m₀ (ι k A a) = 0 := by
  change augmentation k A (ι k A a) • m₀ = 0
  rw [augmentation_ι, zero_smul]

private theorem unitTrace_mem_closedGradedTraceSubmodule (m₀ : M) :
    unitTrace (k := k) (A := A) m₀ ∈ 𝒯cl[k, A, M, 0] := by
  refine ⟨⟨fun {x} hx ↦ ?_, fun {p q x y} hx hy _ ↦ ?_⟩, fun p hp x hx ↦ ?_⟩
  · rw [Nat.cast_zero, zero_sub, grading_of_neg (by omega), Submodule.mem_bot] at hx
    simp [hx]
  · rcases eq_of_mem_grading hx with rfl | ⟨n₁, ω₁, rfl, rfl⟩
    · simp
    rcases eq_of_mem_grading hy with rfl | ⟨n₂, ω₂, rfl, rfl⟩
    · simp
    obtain ⟨rfl, rfl⟩ : n₁ = 0 ∧ n₂ = 0 := by omega
    rw [Nat.cast_zero, zero_mul, Int.negOnePow_zero, one_smul, ← sub_eq_zero, ← map_sub,
      mul_sub_mul_of_zero_eq_ι_commutator, unitTrace_ι]
  · rcases eq_of_mem_grading hx with rfl | ⟨m, ω, rfl, rfl⟩
    · exact map_zero _
    · exact unitTrace_of_ne_zero m₀ (by omega) ω

private def toScalarAndZeroCocycle : 𝒯cl[k, A, M, 0] →ₗ[k] M × cyclicCocycles k A M 0 where
  toFun τ := (τ.1 1, closedGradedTraceToCyclicCocycle 0 τ)
  map_add' τ₁ τ₂ := Prod.ext rfl (map_add (closedGradedTraceToCyclicCocycle 0) τ₁ τ₂)
  map_smul' c τ := Prod.ext rfl (map_smul (closedGradedTraceToCyclicCocycle 0) c τ)

private def fromScalarAndZeroCocycle : M × cyclicCocycles k A M 0 →ₗ[k] 𝒯cl[k, A, M, 0] where
  toFun p := ⟨unitTrace p.1 + trace ((p.2 : cyclicCochains k A M 0) : Multilin[k, A, M, 1]),
    add_mem (unitTrace_mem_closedGradedTraceSubmodule p.1)
      (trace_mem_closedGradedTraceSubmodule p.2)⟩
  map_add' _ _ := Subtype.ext <| by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, trace_add]
    abel
  map_smul' _ _ := Subtype.ext <| by simp [trace_smul, smul_add]

private theorem toScalarAndZeroCocycle_fromScalarAndZeroCocycle
    (p : M × cyclicCocycles k A M 0) :
    toScalarAndZeroCocycle (fromScalarAndZeroCocycle p) = p := by
  rcases p with ⟨m₀, φ⟩
  refine Prod.ext ?_ ?_
  · change (unitTrace (k := k) (A := A) m₀ +
      trace ((φ : cyclicCochains k A M 0) : Multilin[k, A, M, 1])) 1 = m₀
    rw [LinearMap.add_apply, unitTrace_one, trace_one_eq_zero, add_zero]
  · refine Subtype.ext <| Subtype.ext <| MultilinearMap.ext fun a ↦ ?_
    change ((closedGradedTraceToCyclicCocycle 0 (fromScalarAndZeroCocycle (m₀, φ)) :
      cyclicCochains k A M 0) : Multilin[k, A, M, 1]) a = _
    rw [closedGradedTraceToCyclicCocycle, LinearMap.coe_mk, AddHom.coe_mk, coe_cycleCocycle,
      cycleCharacter_apply, cycleForm_zero_apply]
    change (unitTrace (k := k) (A := A) m₀ +
      trace ((φ : cyclicCochains k A M 0) : Multilin[k, A, M, 1])) (ι k A (a 0)) = _
    rw [LinearMap.add_apply, unitTrace_ι, zero_add, trace_ι]
    congr 1
    funext i
    rw [Subsingleton.elim (α := Fin 1) i 0]

private theorem fromScalarAndZeroCocycle_toScalarAndZeroCocycle (τ : 𝒯cl[k, A, M, 0]) :
    fromScalarAndZeroCocycle (toScalarAndZeroCocycle τ) = τ := by
  refine Subtype.ext <| DirectSum.linearMap_ext k fun m ↦ LinearMap.ext fun ω ↦ ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
  have hcoe : ((closedGradedTraceToCyclicCocycle 0 τ : cyclicCochains k A M 0) :
      Multilin[k, A, M, 1]) =
      cycleCharacter (R := k) (Ω := Ω•[k, A]) (differential k A) τ.1 (ι k A) 0 := by
    rw [closedGradedTraceToCyclicCocycle, LinearMap.coe_mk, AddHom.coe_mk, coe_cycleCocycle]
  change unitTrace (k := k) (A := A) (τ.1 1) (DirectSum.of _ m ω) +
    trace (((closedGradedTraceToCyclicCocycle 0 τ : cyclicCochains k A M 0) :
      Multilin[k, A, M, 1])) (DirectSum.of _ m ω) = τ.1 (DirectSum.of _ m ω)
  rw [hcoe]
  rcases m with _ | m
  · rw [of_zero_eq_smul_one_add_ι ω, map_add, map_smul, unitTrace_one, unitTrace_ι,
      add_zero, map_add, map_smul, trace_one_eq_zero, smul_zero, zero_add, trace_ι,
      cycleCharacter_apply, cycleForm_zero_apply, map_add, map_smul]
  · simp [unitTrace_of_ne_zero _ (Nat.succ_ne_zero m),
      trace_of_of_ne _ (Nat.succ_ne_zero m),
      apply_eq_zero_of_mem_closedGradedTraceSubmodule τ.2 (p := (m + 1 : ℕ)) (by omega)
        (of_mem_grading ω)]

variable (k A M) in
/-- **Degree-Zero Closed Graded Trace Splitting**: `𝒯^0_cl(Ω•(A); M) ≃ₗ[k] M × Z^0_λ(A; M)`. -/
def closedGradedTraceZeroEquiv : 𝒯cl[k, A, M, 0] ≃ₗ[k] M × cyclicCocycles k A M 0 :=
  LinearEquiv.ofLinearMap toScalarAndZeroCocycle fromScalarAndZeroCocycle
    (LinearMap.ext toScalarAndZeroCocycle_fromScalarAndZeroCocycle)
    (LinearMap.ext fromScalarAndZeroCocycle_toScalarAndZeroCocycle)

/-- The first component of `closedGradedTraceZeroEquiv k A M τ` evaluates `τ` at `1`. -/
@[simp, grind =]
theorem closedGradedTraceZeroEquiv_apply_fst (τ : 𝒯cl[k, A, M, 0]) :
    (closedGradedTraceZeroEquiv k A M τ).1 = (τ : Ω•[k, A] →ₗ[k] M) 1 := by
  change (toScalarAndZeroCocycle τ).1 = _
  rfl

/-- Second component of `closedGradedTraceZeroEquiv k A M τ` is the degree-`0` `cycleCocycle`. -/
@[simp, grind =]
theorem closedGradedTraceZeroEquiv_apply_snd (τ : 𝒯cl[k, A, M, 0]) :
    (closedGradedTraceZeroEquiv k A M τ).2 =
      cycleCocycle (isDGAlgebra k A) ι_mem_grading τ.2.1 := by
  change (toScalarAndZeroCocycle τ).2 = _
  rfl

/-- Evaluating `(closedGradedTraceZeroEquiv k A M).symm (m₀, φ)` at `1` recovers `m₀`. -/
@[simp, grind =]
theorem closedGradedTraceZeroEquiv_symm_apply_one (m₀ : M) (φ : cyclicCocycles k A M 0) :
    ((closedGradedTraceZeroEquiv k A M).symm (m₀, φ) : Ω•[k, A] →ₗ[k] M) 1 = m₀ := by
  simpa only [closedGradedTraceZeroEquiv_apply_fst] using
    congrArg Prod.fst ((closedGradedTraceZeroEquiv k A M).apply_symm_apply (m₀, φ))

/-- Evaluating `(closedGradedTraceZeroEquiv k A M).symm (m₀, φ)` at `ι k A a` recovers `φ a`. -/
@[simp, grind =]
theorem closedGradedTraceZeroEquiv_symm_apply_ι (m₀ : M) (φ : cyclicCocycles k A M 0) (a : A) :
    ((closedGradedTraceZeroEquiv k A M).symm (m₀, φ) : Ω•[k, A] →ₗ[k] M) (ι k A a) =
      ((φ : cyclicCochains k A M 0) : Multilin[k, A, M, 1]) (fun _ ↦ a) := by
  change (unitTrace (k := k) (A := A) m₀ +
    trace ((φ : cyclicCochains k A M 0) : Multilin[k, A, M, 1])) (ι k A a) = _
  rw [LinearMap.add_apply, unitTrace_ι, zero_add, trace_ι]

end AlgebraDuality

/-! ### Nontrivial trace and `2 × 2` matrix witnesses -/

section MatrixWitnesses

local notation "M₂[" k "]" => Matrix (Fin 2) (Fin 2) k

/-- Over any nontrivial `k`-module `M`, the degree-`0` closed graded trace submodule on `Ω•(A)` is
nontrivial. -/
theorem nontrivial_closedGradedTraceSubmodule_zero (k A M : Type*) [CommRing k] [NonUnitalRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] [AddCommGroup M] [Module k M]
    [Nontrivial M] :
    Nontrivial (closedGradedTraceSubmodule (grading k A) (differential k A) M 0) :=
  (closedGradedTraceZeroEquiv k A M).symm.injective.nontrivial

/-- Over any nontrivial commutative ring `k`, `[Ω•(M_2(k)), Ω•(M_2(k))]_gr ≠ ⊥`. -/
theorem gradedCommutatorSubmodule_matrix_fin_two_ne_bot (k : Type*) [CommRing k] [Nontrivial k] :
    gradedCommutatorSubmodule (k := k) (Ω := Ω•[k, M₂[k]]) (grading k M₂[k]) ≠ ⊥ := by
  intro hbot
  let E₀₁ : M₂[k] := Matrix.single 0 1 1
  let E₁₀ : M₂[k] := Matrix.single 1 0 1
  have hmem := mul_sub_negOnePow_mem_gradedCommutatorSubmodule (k := k) (Ω := Ω•[k, M₂[k]])
    (𝒜 := grading k M₂[k]) (ι_mem_grading E₀₁) (ι_mem_grading E₁₀)
  rw [hbot, Submodule.mem_bot, zero_mul, Int.negOnePow_zero, one_smul,
    ← (ι k M₂[k]).map_mul, ← (ι k M₂[k]).map_mul, ← map_sub (ι k M₂[k])] at hmem
  simpa [ι_apply, E₀₁, E₁₀] using
    congrArg (fun z : Ω•[k, M₂[k]] ↦ (zeroEquiv k M₂[k] (z 0)).snd 0 0) hmem

/-- Over any nontrivial commutative ring `k`, `Ω•(M_2(k))` is not Koszul graded-commutative. -/
theorem not_isGradedCommutative_matrix_fin_two (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ IsGradedCommutative (grading k M₂[k]) := fun hcomm ↦
  gradedCommutatorSubmodule_matrix_fin_two_ne_bot k <|
    (gradedCommutatorSubmodule_eq_bot_iff (k := k) (Ω := Ω•[k, M₂[k]])
      (𝒜 := grading k M₂[k])).mpr hcomm

/-- Explicit `k`-linear equivalence `DR^0(M_2(k)) ≃ₗ[k] k × k` via matrix trace. -/
@[expose] def karoubiPieceZeroMatrixEquiv (k : Type*) [CommRing k] : DR⁰[k, M₂[k]] ≃ₗ[k] k × k :=
  (karoubiPieceZeroEquiv k M₂[k]).trans
    ((LinearEquiv.refl k k).prodCongr (Matrix.cyclicQuotientTraceEquiv (Fin 2) k))

/-- Definitional factorization of `karoubiPieceZeroMatrixEquiv k` via matrix trace. -/
theorem karoubiPieceZeroMatrixEquiv_def (k : Type*) [CommRing k] :
    karoubiPieceZeroMatrixEquiv k = (karoubiPieceZeroEquiv k M₂[k]).trans
      ((LinearEquiv.refl k k).prodCongr (Matrix.cyclicQuotientTraceEquiv (Fin 2) k)) :=
  rfl

/-- Evaluation of `karoubiPieceZeroMatrixEquiv k` on the Karoubi class of a `0`-form `ω`. -/
@[simp, grind =]
theorem karoubiPieceZeroMatrixEquiv_mk_of_zero {k : Type*} [CommRing k]
    (ω : UniversalForms k M₂[k] 0) :
    karoubiPieceZeroMatrixEquiv k
      ⟨πDR[k, M₂[k]] (DirectSum.of _ 0 ω), KaroubiDeRham.mk_mem_piece _ (of_mem_grading ω)⟩ =
      ((zeroEquiv k M₂[k] ω).fst, (zeroEquiv k M₂[k] ω).snd.trace) := by
  simp [karoubiPieceZeroMatrixEquiv_def]

/-- Coercion of `(karoubiPieceZeroMatrixEquiv k).symm (r, s)` in `KaroubiDeRham`. -/
@[simp, grind =]
theorem coe_karoubiPieceZeroMatrixEquiv_symm_apply {k : Type*} [CommRing k] (r s : k) :
    ((karoubiPieceZeroMatrixEquiv k).symm (r, s) : DR[k, M₂[k]]) =
      πDR[k, M₂[k]] (r • 1 + ι k M₂[k] (Matrix.single 0 0 s)) := by
  change ((karoubiPieceZeroEquiv k M₂[k]).symm
    (r, (Matrix.cyclicQuotientTraceEquiv (Fin 2) k).symm s) : DR[k, M₂[k]]) = _
  rw [Matrix.cyclicQuotientTraceEquiv_symm_eq_mk_single (0 : Fin 2) s,
    coe_karoubiPieceZeroEquiv_symm_apply]

/-- Over any nontrivial commutative ring `k`, `DR•(Matrix (Fin 2) (Fin 2) k)` is nontrivial. -/
theorem nontrivial_karoubiDeRham_matrix_fin_two (k : Type*) [CommRing k] [Nontrivial k] :
    Nontrivial DR[k, M₂[k]] :=
  ⟨0, ((karoubiPieceZeroMatrixEquiv k).symm (1, 0)).1, fun h ↦
    one_ne_zero (α := k) <| by
      have hx0 : (0 : DR⁰[k, M₂[k]]) = (karoubiPieceZeroMatrixEquiv k).symm (1, 0) :=
        Subtype.ext h
      have h0 := congrArg (fun x ↦ (karoubiPieceZeroMatrixEquiv k x).1) hx0
      simpa using h0.symm⟩

end MatrixWitnesses

end

end UniversalForms

end PaperLib.RingTheory.Noncommutative
