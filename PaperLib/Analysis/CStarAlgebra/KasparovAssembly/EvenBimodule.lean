/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.KasparovBimodule.Operations

/-!
# Even (`ℤ/2ℤ`-Graded) Kasparov `(A, B)`-Bimodules and Even Fredholm Equivalence

This module develops `ℤ/2ℤ`-graded (even) Kasparov `(A, B)`-bimodules on Hilbert `C*`-modules
(`CStarModule B E`, covering right Hilbert `B₀`-modules via `B = B₀ᵐᵒᵖ` and complex Hilbert
spaces via `B = ℂ` without separability or `σ`-unitality assumptions), unitary equivalence,
operator homotopy, degree-`1` perturbations, real-part symmetrization, contravariant pullback,
orthogonal direct sums, canonical equivalence with Connes' even Fredholm modules
`TauCeti.EvenFredholmModule`, and nontrivial witnesses on `ℓ²(ℕ, ℂ) ⊕ ℓ²(ℕ, ℂ)`. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.CStarModule.EvenKasparovBimodule`: even (`ℤ/2ℤ`-graded) Kasparov `(A, B)`-bimodule
  `(φ, F, γ)` extending `CStarModule.KasparovBimodule` with a self-adjoint involutive grading `γ`.
* `PaperLib.CStarModule.EvenKasparovBimodule.IsSelfAdjointCycle`,
  `PaperLib.CStarModule.EvenKasparovBimodule.IsDegenerate`: self-adjointness and degeneracy
  predicates for even Kasparov bimodules.
* `PaperLib.CStarModule.EvenKasparovBimodule.ofDegenerate`,
  `PaperLib.CStarModule.EvenKasparovBimodule.instZero`: degenerate constructor and zero cycle
  `(0, 0, 1)`.
* `PaperLib.CStarModule.EvenKasparovBimodule.conj`,
  `PaperLib.CStarModule.EvenKasparovBimodule.UnitarilyEquiv`,
  `PaperLib.CStarModule.EvenKasparovBimodule.OperatorHomotopic`: unitary conjugation, unitary
  equivalence, and graded norm-continuous operator homotopy.
* `PaperLib.CStarModule.EvenKasparovBimodule.perturb`,
  `PaperLib.CStarModule.EvenKasparovBimodule.perturbOfMemCompactIdeal`,
  `PaperLib.CStarModule.EvenKasparovBimodule.perturbOfSelfAdjoint`,
  `PaperLib.CStarModule.EvenKasparovBimodule.symmetrize`: degree-`1` relatively compact
  perturbations and real-part symmetrization.
* `PaperLib.CStarModule.EvenKasparovBimodule.comap`,
  `PaperLib.CStarModule.EvenKasparovBimodule.directSum`: contravariant pullback and orthogonal
  block-diagonal direct sum.
* `PaperLib.CStarModule.EvenKasparovBimodule.toEvenFredholmModule`,
  `PaperLib.CStarModule.EvenKasparovBimodule.ofEvenFredholmModule`,
  `PaperLib.CStarModule.EvenKasparovBimodule.selfAdjointEquivEvenFredholmModule`,
  `PaperLib.CStarModule.EvenKasparovBimodule.toEvenFredholmModuleOfRealPart`: canonical bijection
  and real-part functor at `B = ℂ` into `TauCeti.EvenFredholmModule A H`.

## Main results

* `PaperLib.CStarModule.EvenKasparovBimodule.equivalence_unitarilyEquiv`,
  `PaperLib.CStarModule.EvenKasparovBimodule.equivalence_operatorHomotopic`,
  `PaperLib.CStarModule.EvenKasparovBimodule.OperatorHomotopic.conj`: equivalence-relation laws and
  unitary equivariance for graded unitary equivalence and operator homotopy.
* `PaperLib.CStarModule.EvenKasparovBimodule.operatorHomotopic_perturb`,
  `PaperLib.CStarModule.EvenKasparovBimodule.operatorHomotopic_symmetrize`,
  `PaperLib.CStarModule.EvenKasparovBimodule.isSelfAdjointCycle_symmetrize`: homotopy invariance of
  degree-`1` perturbations and symmetrization to a self-adjoint even cycle.
* `PaperLib.CStarModule.EvenKasparovBimodule.UnitarilyEquiv.comap`,
  `PaperLib.CStarModule.EvenKasparovBimodule.OperatorHomotopic.comap`,
  `PaperLib.CStarModule.EvenKasparovBimodule.UnitarilyEquiv.directSum`,
  `PaperLib.CStarModule.EvenKasparovBimodule.OperatorHomotopic.directSum`,
  `PaperLib.CStarModule.EvenKasparovBimodule.comap_directSum`: functoriality and compatibility of
  pullback and direct sums.
* `PaperLib.CStarModule.EvenKasparovBimodule.toEvenFredholmModuleOfRealPart_eq_symmetrize`:
  compatibility of the real-part even Fredholm module construction with `symmetrize`.
* `PaperLib.CStarModule.exists_even_isDegenerate_and_not_isDegenerate_lp_nat`,
  `PaperLib.CStarModule.exists_even_isSelfAdjointCycle_and_not_isSelfAdjointCycle_lp_nat`:
  non-vacuity and non-tautology witnesses on `ℓ²(ℕ, ℂ) ⊕ ℓ²(ℕ, ℂ)`.

## References

* G. G. Kasparov, *The operator K-functor and extensions of C*-algebras*, Izv. Akad. Nauk SSSR
  Ser. Mat. **44** (1980), no. 3, 571–636 (English transl.: Math. USSR-Izv. **16** (1981),
  no. 3, 513–572), MR582160.
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., MSRI Publications **5**, Cambridge
  University Press (1998), Chapter VIII, §17, ISBN 0-521-63532-2.
* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter IV, §1,
  ISBN 0-12-185860-X.
* E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, London Mathematical
  Society Lecture Note Series **210**, Cambridge University Press (1995), Chapter 1,
  ISBN 0-521-47910-X.
* N. Higson and J. Roe, *Analytic K-Homology*, Oxford Mathematical Monographs, Oxford University
  Press (2000), Chapter 8, ISBN 0-19-851176-0.

## Tags

kasparov bimodule, even fredholm module, kk-theory, hilbert c*-module, operator homotopy
-/

public section

open scoped ComplexOrder
open WithCStarModule
open _root_.CStarModule

namespace PaperLib.CStarModule

private lemma map_mul_eq_neg_mul_map {R S F : Type*} [Ring R] [Ring S] [FunLike F R S]
    [NonUnitalRingHomClass F R S] (f : F) {γ op : R} (h : γ * op = -(op * γ)) :
    f γ * f op = -(f op * f γ) := by
  rw [← map_mul, h, map_neg, map_mul]

private lemma grading_mul_realPart_eq_neg {R : Type*} [Ring R] [StarRing R] [Module ℂ R]
    [SMulCommClass ℂ R R] [IsScalarTower ℂ R R] {γ F : R} (hγ : IsSelfAdjoint γ)
    (hγF : γ * F = -(F * γ)) :
    γ * ((2 : ℂ)⁻¹ • (F + star F)) = -(((2 : ℂ)⁻¹ • (F + star F)) * γ) := by
  have hstar := hγ.mul_star_eq_neg_star_mul hγF
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hγF, hstar, ← smul_neg, neg_add]

section Definitions

variable (A : Type*) [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
variable (B E : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

/-- An even (`ℤ/2ℤ`-graded) Kasparov `(A, B)`-bimodule `(φ, F, γ)` on a Hilbert `C*`-module `E`
over `B`: an odd `KasparovBimodule A B E` equipped with a self-adjoint involutive grading
`γ ∈ 𝓛_B(E)` commuting with `φ(a)` for every `a : A` and anticommuting with `F`. -/
@[ext] structure EvenKasparovBimodule extends KasparovBimodule A B E where
  /-- The `ℤ/2ℤ`-grading operator `γ ∈ 𝓛_B(E)`. -/
  grading : AdjointableEnd B E
  /-- Self-adjointness `γ* = γ` of the grading operator. -/
  isSelfAdjoint_grading : IsSelfAdjoint grading
  /-- Involutivity `γ² = 1` of the grading operator. -/
  grading_mul_grading : grading * grading = 1
  /-- Degree-`0` condition `γ φ(a) = φ(a) γ` for every `a : A`. -/
  commute_grading_rep (a : A) : Commute grading (rep a)
  /-- Degree-`1` anticommutation `γ F = -F γ` between the grading and the Fredholm operator. -/
  grading_mul_operator : grading * operator = -(operator * grading)

end Definitions

namespace EvenKasparovBimodule

section Basic

variable {A B E : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

/-- The grading operator of an even Kasparov `(A, B)`-bimodule equals its adjoint. -/
@[simp, grind =] theorem star_grading (M : EvenKasparovBimodule A B E) :
    star M.grading = M.grading := M.isSelfAdjoint_grading.star_eq

/-- An even Kasparov `(A, B)`-bimodule `(φ, F, γ)` is self-adjoint if `IsSelfAdjoint F`. -/
@[expose] def IsSelfAdjointCycle (M : EvenKasparovBimodule A B E) : Prop :=
  M.toKasparovBimodule.IsSelfAdjointCycle

/-- Definitional expansion of `PaperLib.CStarModule.EvenKasparovBimodule.IsSelfAdjointCycle`. -/
lemma isSelfAdjointCycle_def (M : EvenKasparovBimodule A B E) :
    M.IsSelfAdjointCycle = M.toKasparovBimodule.IsSelfAdjointCycle := rfl

/-- Characterization of `EvenKasparovBimodule.IsSelfAdjointCycle` as `IsSelfAdjoint M.operator`. -/
@[grind =] lemma isSelfAdjointCycle_iff {M : EvenKasparovBimodule A B E} :
    M.IsSelfAdjointCycle ↔ IsSelfAdjoint M.operator := Iff.rfl

/-- The Fredholm operator of a self-adjoint even Kasparov `(A, B)`-bimodule equals its adjoint. -/
lemma IsSelfAdjointCycle.star_operator {M : EvenKasparovBimodule A B E}
    (hM : M.IsSelfAdjointCycle) : star M.operator = M.operator := hM.star_eq

/-- An even Kasparov `(A, B)`-bimodule `(φ, F, γ)` is degenerate if `(φ, F)` is degenerate. -/
@[expose] def IsDegenerate (M : EvenKasparovBimodule A B E) : Prop :=
  M.toKasparovBimodule.IsDegenerate

/-- Definitional expansion of `PaperLib.CStarModule.EvenKasparovBimodule.IsDegenerate`. -/
lemma isDegenerate_def (M : EvenKasparovBimodule A B E) :
    M.IsDegenerate = M.toKasparovBimodule.IsDegenerate := rfl

/-- Characterization of `EvenKasparovBimodule.IsDegenerate` via exact vanishing of the three
Kasparov defects for every `a : A`. -/
@[grind =] lemma isDegenerate_iff {M : EvenKasparovBimodule A B E} :
    M.IsDegenerate ↔ ∀ a : A, (M.operator - star M.operator) * M.rep a = 0 ∧
      (M.operator * M.operator - 1) * M.rep a = 0 ∧
      M.operator * M.rep a - M.rep a * M.operator = 0 := Iff.rfl

/-- Construct an even Kasparov `(A, B)`-bimodule from exact vanishing of the three Kasparov
defects together with a compatible `ℤ/2ℤ`-grading `γ`. -/
@[expose] def ofDegenerate (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E) (F γ : AdjointableEnd B E)
    (hskew : ∀ a, (F - star F) * φ a = 0) (hsq : ∀ a, (F * F - 1) * φ a = 0)
    (hcomm : ∀ a, F * φ a - φ a * F = 0) (hγ : IsSelfAdjoint γ) (hγγ : γ * γ = 1)
    (hγφ : ∀ a, Commute γ (φ a)) (hγF : γ * F = -(F * γ)) : EvenKasparovBimodule A B E :=
  ⟨KasparovBimodule.ofDegenerate φ F hskew hsq hcomm, γ, hγ, hγγ, hγφ, hγF⟩

@[simp, grind =] lemma ofDegenerate_toKasparovBimodule (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E)
    (F γ : AdjointableEnd B E) (hskew hsq hcomm hγ hγγ hγφ hγF) :
    (ofDegenerate φ F γ hskew hsq hcomm hγ hγγ hγφ hγF).toKasparovBimodule =
      KasparovBimodule.ofDegenerate φ F hskew hsq hcomm := rfl

@[simp, grind =] lemma ofDegenerate_grading (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E)
    (F γ : AdjointableEnd B E) (hskew hsq hcomm hγ hγγ hγφ hγF) :
    (ofDegenerate φ F γ hskew hsq hcomm hγ hγγ hγφ hγF).grading = γ := rfl

/-- Every even Kasparov `(A, B)`-bimodule built via `ofDegenerate` is degenerate. -/
theorem isDegenerate_ofDegenerate (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E)
    (F γ : AdjointableEnd B E) (hskew : ∀ a, (F - star F) * φ a = 0)
    (hsq : ∀ a, (F * F - 1) * φ a = 0) (hcomm : ∀ a, F * φ a - φ a * F = 0)
    (hγ : IsSelfAdjoint γ) (hγγ : γ * γ = 1) (hγφ : ∀ a, Commute γ (φ a))
    (hγF : γ * F = -(F * γ)) :
    (ofDegenerate φ F γ hskew hsq hcomm hγ hγγ hγφ hγF).IsDegenerate :=
  KasparovBimodule.isDegenerate_ofDegenerate φ F hskew hsq hcomm

/-- The zero even Kasparov `(A, B)`-bimodule `(0, 0, 1)` on `E`. -/
instance instZero : Zero (EvenKasparovBimodule A B E) where
  zero := ⟨0, 1, .one _, mul_one 1, fun _ ↦ Commute.one_left _, by simp⟩

@[simp, grind =] lemma zero_toKasparovBimodule :
    (0 : EvenKasparovBimodule A B E).toKasparovBimodule = 0 := rfl

@[simp, grind =] lemma zero_grading : (0 : EvenKasparovBimodule A B E).grading = 1 := rfl

/-- The zero even Kasparov `(A, B)`-bimodule is degenerate. -/
@[simp] theorem isDegenerate_zero : (0 : EvenKasparovBimodule A B E).IsDegenerate :=
  KasparovBimodule.isDegenerate_zero

/-- The zero even Kasparov `(A, B)`-bimodule is self-adjoint. -/
@[simp] theorem isSelfAdjointCycle_zero : (0 : EvenKasparovBimodule A B E).IsSelfAdjointCycle :=
  KasparovBimodule.isSelfAdjointCycle_zero

end Basic

section UnitaryEquiv

variable {A B E₁ E₂ E₃ : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul B E₁] [CStarModule B E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul B E₂] [CStarModule B E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [SMul B E₃] [CStarModule B E₃]

/-- Transport `(φ, F, γ)` along `U : UnitaryEquiv B E₁ E₂` to `(U φ(·) U*, U F U*, U γ U*)`. -/
@[expose] def conj (M : EvenKasparovBimodule A B E₁) (U : UnitaryEquiv B E₁ E₂) :
    EvenKasparovBimodule A B E₂ :=
  ⟨M.toKasparovBimodule.conj U, U.conjStarAlgEquiv M.grading,
    M.isSelfAdjoint_grading.map U.conjStarAlgEquiv,
    by rw [← map_mul, M.grading_mul_grading, map_one],
    fun a ↦ (M.commute_grading_rep a).map U.conjStarAlgEquiv,
    by exact map_mul_eq_neg_mul_map U.conjStarAlgEquiv M.grading_mul_operator⟩

@[simp, grind =] lemma conj_toKasparovBimodule (M : EvenKasparovBimodule A B E₁)
    (U : UnitaryEquiv B E₁ E₂) :
    (M.conj U).toKasparovBimodule = M.toKasparovBimodule.conj U := rfl

@[simp, grind =] lemma conj_rep_apply (M : EvenKasparovBimodule A B E₁)
    (U : UnitaryEquiv B E₁ E₂) (a : A) : (M.conj U).rep a = U.conjStarAlgEquiv (M.rep a) := rfl

@[simp, grind =] lemma conj_grading (M : EvenKasparovBimodule A B E₁)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U).grading = U.conjStarAlgEquiv M.grading := rfl

/-- Unitary conjugation along `UnitaryEquiv.refl` is the identity. -/
@[simp, grind =] theorem conj_refl (M : EvenKasparovBimodule A B E₁) :
    M.conj (UnitaryEquiv.refl : UnitaryEquiv B E₁ E₁) = M :=
  EvenKasparovBimodule.ext (by ext1 a; simp) (by simp) (by simp)

/-- Unitary conjugation is functorial with respect to `UnitaryEquiv.trans`. -/
theorem conj_trans (M : EvenKasparovBimodule A B E₁) (U : UnitaryEquiv B E₁ E₂)
    (V : UnitaryEquiv B E₂ E₃) : (M.conj U).conj V = M.conj (U.trans V) := by
  ext <;> rfl

/-- Conjugating by `U` and then `U.symm` recovers `M`. -/
@[simp, grind =] theorem conj_conj_symm (M : EvenKasparovBimodule A B E₁)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U).conj U.symm = M :=
  EvenKasparovBimodule.ext (NonUnitalStarAlgHom.ext fun a ↦ U.conjStarAlgEquiv.left_inv (M.rep a))
    (U.conjStarAlgEquiv.left_inv M.operator) (U.conjStarAlgEquiv.left_inv M.grading)

/-- Conjugating by `U.symm` and then `U` recovers `M`. -/
@[simp, grind =] theorem conj_symm_conj (M : EvenKasparovBimodule A B E₂)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U.symm).conj U = M := by
  simpa using M.conj_conj_symm U.symm

/-- Unitary conjugation preserves self-adjointness of even Kasparov cycles. -/
@[simp, grind =] theorem isSelfAdjointCycle_conj_iff (M : EvenKasparovBimodule A B E₁)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U).IsSelfAdjointCycle ↔ M.IsSelfAdjointCycle :=
  M.toKasparovBimodule.isSelfAdjointCycle_conj_iff U

/-- Unitary conjugation preserves degeneracy of even Kasparov cycles. -/
@[simp, grind =] theorem isDegenerate_conj_iff (M : EvenKasparovBimodule A B E₁)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U).IsDegenerate ↔ M.IsDegenerate :=
  M.toKasparovBimodule.isDegenerate_conj_iff U

/-- Unitary equivalence of even Kasparov `(A, B)`-bimodules (`∃ U, M₁.conj U = M₂`). -/
@[expose] def UnitarilyEquiv (M₁ : EvenKasparovBimodule A B E₁)
    (M₂ : EvenKasparovBimodule A B E₂) : Prop :=
  ∃ U : UnitaryEquiv B E₁ E₂, M₁.conj U = M₂

/-- Definitional expansion of `PaperLib.CStarModule.EvenKasparovBimodule.UnitarilyEquiv`. -/
lemma unitarilyEquiv_def (M₁ : EvenKasparovBimodule A B E₁)
    (M₂ : EvenKasparovBimodule A B E₂) :
    UnitarilyEquiv M₁ M₂ = ∃ U : UnitaryEquiv B E₁ E₂, M₁.conj U = M₂ := rfl

/-- Characterization of `EvenKasparovBimodule.UnitarilyEquiv` via existence of a conjugating
unitary equivalence `U : UnitaryEquiv B E₁ E₂`. -/
@[grind =] lemma unitarilyEquiv_iff {M₁ : EvenKasparovBimodule A B E₁}
    {M₂ : EvenKasparovBimodule A B E₂} :
    UnitarilyEquiv M₁ M₂ ↔ ∃ U : UnitaryEquiv B E₁ E₂, M₁.conj U = M₂ := Iff.rfl

/-- Unitary equivalence of even Kasparov bimodules implies unitary equivalence of their underlying
odd Kasparov bimodules. -/
theorem UnitarilyEquiv.toKasparovBimodule {M₁ : EvenKasparovBimodule A B E₁}
    {M₂ : EvenKasparovBimodule A B E₂} (h : UnitarilyEquiv M₁ M₂) :
    M₁.toKasparovBimodule.UnitarilyEquiv M₂.toKasparovBimodule := by
  obtain ⟨U, rfl⟩ := h; exact ⟨U, rfl⟩

/-- Reflexivity of unitary equivalence on even Kasparov bimodules. -/
@[refl] theorem UnitarilyEquiv.refl (M : EvenKasparovBimodule A B E₁) : UnitarilyEquiv M M :=
  ⟨UnitaryEquiv.refl, M.conj_refl⟩

/-- Symmetry of unitary equivalence on even Kasparov bimodules. -/
@[symm] theorem UnitarilyEquiv.symm {M₁ : EvenKasparovBimodule A B E₁}
    {M₂ : EvenKasparovBimodule A B E₂} (h : UnitarilyEquiv M₁ M₂) : UnitarilyEquiv M₂ M₁ := by
  obtain ⟨U, rfl⟩ := h; exact ⟨U.symm, M₁.conj_conj_symm U⟩

/-- Transitivity of unitary equivalence on even Kasparov bimodules. -/
@[trans] theorem UnitarilyEquiv.trans {M₁ : EvenKasparovBimodule A B E₁}
    {M₂ : EvenKasparovBimodule A B E₂} {M₃ : EvenKasparovBimodule A B E₃}
    (h₁₂ : UnitarilyEquiv M₁ M₂) (h₂₃ : UnitarilyEquiv M₂ M₃) : UnitarilyEquiv M₁ M₃ := by
  obtain ⟨U, rfl⟩ := h₁₂; obtain ⟨V, rfl⟩ := h₂₃
  exact ⟨U.trans V, (M₁.conj_trans U V).symm⟩

/-- `UnitarilyEquiv` is an equivalence relation on `EvenKasparovBimodule A B E₁`. -/
theorem equivalence_unitarilyEquiv :
    Equivalence (UnitarilyEquiv :
      EvenKasparovBimodule A B E₁ → EvenKasparovBimodule A B E₁ → Prop) :=
  ⟨UnitarilyEquiv.refl, UnitarilyEquiv.symm, UnitarilyEquiv.trans⟩

/-- Unitary equivalence preserves self-adjointness of even Kasparov cycles. -/
theorem UnitarilyEquiv.isSelfAdjointCycle_iff {M₁ : EvenKasparovBimodule A B E₁}
    {M₂ : EvenKasparovBimodule A B E₂} (h : UnitarilyEquiv M₁ M₂) :
    M₁.IsSelfAdjointCycle ↔ M₂.IsSelfAdjointCycle :=
  h.toKasparovBimodule.isSelfAdjointCycle_iff

/-- Unitary equivalence preserves degeneracy of even Kasparov cycles. -/
theorem UnitarilyEquiv.isDegenerate_iff {M₁ : EvenKasparovBimodule A B E₁}
    {M₂ : EvenKasparovBimodule A B E₂} (h : UnitarilyEquiv M₁ M₂) :
    M₁.IsDegenerate ↔ M₂.IsDegenerate :=
  h.toKasparovBimodule.isDegenerate_iff

end UnitaryEquiv

section OperatorHomotopy

variable {A B E : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

/-- Operator homotopy of even Kasparov `(A, B)`-bimodules `M₀` and `M₁` on `E`:
`M₀.rep = M₁.rep`, `M₀.grading = M₁.grading`, and a norm-continuous path
`F : C(unitInterval, AdjointableEnd B E)` from `M₀.operator` to `M₁.operator` anticommuting with
`M₀.grading` and satisfying the three Kasparov compactness conditions at every `t`. -/
@[expose] def OperatorHomotopic (M₀ M₁ : EvenKasparovBimodule A B E) : Prop :=
  M₀.rep = M₁.rep ∧ M₀.grading = M₁.grading ∧
    ∃ F : C(unitInterval, AdjointableEnd B E),
      F 0 = M₀.operator ∧ F 1 = M₁.operator ∧
      (∀ t : unitInterval, M₀.grading * F t = -(F t * M₀.grading)) ∧
      ∀ (t : unitInterval) (a : A),
        (F t - star (F t)) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
        (F t * F t - 1) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
        F t * M₀.rep a - M₀.rep a * F t ∈ AdjointableEnd.compactIdeal B E

/-- Definitional expansion of `PaperLib.CStarModule.EvenKasparovBimodule.OperatorHomotopic`. -/
lemma operatorHomotopic_def (M₀ M₁ : EvenKasparovBimodule A B E) :
    OperatorHomotopic M₀ M₁ =
      (M₀.rep = M₁.rep ∧ M₀.grading = M₁.grading ∧
        ∃ F : C(unitInterval, AdjointableEnd B E),
          F 0 = M₀.operator ∧ F 1 = M₁.operator ∧
          (∀ t : unitInterval, M₀.grading * F t = -(F t * M₀.grading)) ∧
          ∀ (t : unitInterval) (a : A),
            (F t - star (F t)) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
            (F t * F t - 1) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
            F t * M₀.rep a - M₀.rep a * F t ∈ AdjointableEnd.compactIdeal B E) := rfl

/-- Characterization of `EvenKasparovBimodule.OperatorHomotopic` in terms of a norm-continuous
graded path of Fredholm operators in `AdjointableEnd B E`. -/
@[grind =] lemma operatorHomotopic_iff {M₀ M₁ : EvenKasparovBimodule A B E} :
    OperatorHomotopic M₀ M₁ ↔
      M₀.rep = M₁.rep ∧ M₀.grading = M₁.grading ∧
        ∃ F : C(unitInterval, AdjointableEnd B E),
          F 0 = M₀.operator ∧ F 1 = M₁.operator ∧
          (∀ t : unitInterval, M₀.grading * F t = -(F t * M₀.grading)) ∧
          ∀ (t : unitInterval) (a : A),
            (F t - star (F t)) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
            (F t * F t - 1) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
            F t * M₀.rep a - M₀.rep a * F t ∈ AdjointableEnd.compactIdeal B E := Iff.rfl

/-- Operator homotopy of even Kasparov bimodules implies operator homotopy of their underlying odd
Kasparov bimodules. -/
theorem OperatorHomotopic.toKasparovBimodule {M₀ M₁ : EvenKasparovBimodule A B E}
    (h : OperatorHomotopic M₀ M₁) :
    PaperLib.CStarModule.KasparovBimodule.OperatorHomotopic
      M₀.toKasparovBimodule M₁.toKasparovBimodule := by
  obtain ⟨hrep, _, F, h0, h1, _, hF⟩ := h
  exact PaperLib.CStarModule.KasparovBimodule.operatorHomotopic_iff.mpr ⟨hrep, F, h0, h1, hF⟩

/-- Reflexivity of operator homotopy on even Kasparov bimodules. -/
@[refl] theorem OperatorHomotopic.refl (M : EvenKasparovBimodule A B E) : OperatorHomotopic M M :=
  ⟨rfl, rfl, ContinuousMap.const unitInterval M.operator, rfl, rfl,
    fun _ ↦ M.grading_mul_operator, fun _ a ↦
      ⟨M.skew_mem_compactIdeal a, M.mul_self_sub_one_mem_compactIdeal a,
        M.commutator_mem_compactIdeal a⟩⟩

/-- Symmetry of operator homotopy on even Kasparov bimodules via `Path.symm`. -/
@[symm] theorem OperatorHomotopic.symm {M₀ M₁ : EvenKasparovBimodule A B E}
    (h : OperatorHomotopic M₀ M₁) : OperatorHomotopic M₁ M₀ := by
  obtain ⟨hrep, hgrad, F, h0, h1, hanti, hF⟩ := h
  let p : Path M₀.operator M₁.operator := ⟨F, h0, h1⟩
  refine ⟨hrep.symm, hgrad.symm, p.symm.toContinuousMap, p.symm.source, p.symm.target,
    fun t ↦ ?_, fun t a ↦ ?_⟩
  · rw [← hgrad]; exact hanti (unitInterval.symm t)
  · rw [← hrep]; exact hF (unitInterval.symm t) a

/-- Transitivity of operator homotopy on even Kasparov bimodules via `Path.trans`. -/
@[trans] theorem OperatorHomotopic.trans {M₀ M₁ M₂ : EvenKasparovBimodule A B E}
    (h₀₁ : OperatorHomotopic M₀ M₁) (h₁₂ : OperatorHomotopic M₁ M₂) :
    OperatorHomotopic M₀ M₂ := by
  obtain ⟨hrep₀₁, hgrad₀₁, F₁, h₁0, h₁1, hanti₁, hF₁⟩ := h₀₁
  obtain ⟨hrep₁₂, hgrad₁₂, F₂, h₂0, h₂1, hanti₂, hF₂⟩ := h₁₂
  let p := (⟨F₁, h₁0, h₁1⟩ : Path M₀.operator M₁.operator).trans ⟨F₂, h₂0, h₂1⟩
  refine ⟨hrep₀₁.trans hrep₁₂, hgrad₀₁.trans hgrad₁₂, p.toContinuousMap,
    p.source, p.target, fun t ↦ ?_, fun t a ↦ ?_⟩
  · change M₀.grading * p t = -(p t * M₀.grading)
    rw [Path.trans_apply]; split_ifs
    · exact hanti₁ _
    · rw [hgrad₀₁]; exact hanti₂ _
  · change (p t - star (p t)) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
      (p t * p t - 1) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
      p t * M₀.rep a - M₀.rep a * p t ∈ AdjointableEnd.compactIdeal B E
    rw [Path.trans_apply]; split_ifs
    · exact hF₁ _ a
    · rw [hrep₀₁]; exact hF₂ _ a

/-- `OperatorHomotopic` is an equivalence relation on `EvenKasparovBimodule A B E`. -/
theorem equivalence_operatorHomotopic :
    Equivalence (OperatorHomotopic :
      EvenKasparovBimodule A B E → EvenKasparovBimodule A B E → Prop) :=
  ⟨OperatorHomotopic.refl, OperatorHomotopic.symm, OperatorHomotopic.trans⟩

/-- Operator homotopy of even Kasparov bimodules is preserved under unitary conjugation. -/
theorem OperatorHomotopic.conj {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B E'] [CStarModule B E']
    {M₀ M₁ : EvenKasparovBimodule A B E} (h : OperatorHomotopic M₀ M₁)
    (U : UnitaryEquiv B E E') : OperatorHomotopic (M₀.conj U) (M₁.conj U) := by
  obtain ⟨hrep, hgrad, F, h0, h1, hanti, hF⟩ := h
  let cU : C(AdjointableEnd B E, AdjointableEnd B E') :=
    ⟨U.conjStarAlgEquiv, U.continuous_conjStarAlgEquiv⟩
  refine ⟨by ext1 a; simp [hrep], by rw [conj_grading, conj_grading, hgrad], cU.comp F,
    by change U.conjStarAlgEquiv (F 0) = U.conjStarAlgEquiv M₀.operator; rw [h0],
    by change U.conjStarAlgEquiv (F 1) = U.conjStarAlgEquiv M₁.operator; rw [h1],
    fun t ↦ map_mul_eq_neg_mul_map U.conjStarAlgEquiv (hanti t),
    fun t a ↦ AdjointableEnd.conjStarAlgEquiv_pair_compact U
      (hF t a).1 (hF t a).2.1 (hF t a).2.2⟩

end OperatorHomotopy

section PerturbAndSymmetrize

variable {A B E : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [InvolutiveStar A]
  [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

private lemma grading_mul_add_smul_eq_neg {γ F K : AdjointableEnd B E}
    (hγF : γ * F = -(F * γ)) (hγK : γ * K = -(K * γ)) (c : ℂ) :
    γ * (F + c • K) = -((F + c • K) * γ) := by
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hγF, hγK, smul_neg, neg_add]

variable [StarOrderedRing B]

/-- Relatively compact degree-`1` perturbation `(φ, F + K, γ)` of an even Kasparov
`(A, B)`-bimodule when `K φ(a) ∈ 𝓚_B(E)`, `φ(a) K ∈ 𝓚_B(E)`, and `γ K = -K γ`. -/
@[expose] def perturb (M : EvenKasparovBimodule A B E) (K : AdjointableEnd B E)
    (hK₁ : ∀ a, K * M.rep a ∈ AdjointableEnd.compactIdeal B E)
    (hK₂ : ∀ a, M.rep a * K ∈ AdjointableEnd.compactIdeal B E)
    (hγK : M.grading * K = -(K * M.grading)) : EvenKasparovBimodule A B E :=
  ⟨PaperLib.CStarModule.KasparovBimodule.perturb M.toKasparovBimodule K hK₁ hK₂,
    M.grading, M.isSelfAdjoint_grading,
    M.grading_mul_grading, M.commute_grading_rep, by
      rw [PaperLib.CStarModule.KasparovBimodule.perturb_operator, mul_add, add_mul,
        M.grading_mul_operator, hγK, neg_add]⟩

@[simp, grind =] lemma perturb_toKasparovBimodule (M : EvenKasparovBimodule A B E)
    (K : AdjointableEnd B E) (hK₁ hK₂ hγK) :
    (M.perturb K hK₁ hK₂ hγK).toKasparovBimodule =
      PaperLib.CStarModule.KasparovBimodule.perturb M.toKasparovBimodule K hK₁ hK₂ := rfl

@[simp, grind =] lemma perturb_grading (M : EvenKasparovBimodule A B E) (K : AdjointableEnd B E)
    (hK₁ hK₂ hγK) : (M.perturb K hK₁ hK₂ hγK).grading = M.grading := rfl

/-- Any relatively compact degree-`1` perturbation `(φ, F + K, γ)` is operator homotopic to
`(φ, F, γ)` via the affine path `t ↦ F + t • K`. -/
theorem operatorHomotopic_perturb (M : EvenKasparovBimodule A B E) (K : AdjointableEnd B E)
    (hK₁ : ∀ a, K * M.rep a ∈ AdjointableEnd.compactIdeal B E)
    (hK₂ : ∀ a, M.rep a * K ∈ AdjointableEnd.compactIdeal B E)
    (hγK : M.grading * K = -(K * M.grading)) :
    OperatorHomotopic M (M.perturb K hK₁ hK₂ hγK) := by
  refine ⟨rfl, rfl, PaperLib.CStarModule.KasparovBimodule.perturbPath M.toKasparovBimodule K,
    by simp, by simp, fun t ↦ ?_,
    PaperLib.CStarModule.KasparovBimodule.perturb_step_defects M.toKasparovBimodule K hK₁ hK₂⟩
  rw [PaperLib.CStarModule.KasparovBimodule.perturbPath_apply, ← Complex.coe_smul]
  exact grading_mul_add_smul_eq_neg M.grading_mul_operator hγK (t : ℂ)

/-- Perturbation of an even Kasparov `(A, B)`-bimodule by `K ∈ AdjointableEnd.compactIdeal B E`
satisfying `γ K = -K γ`. -/
@[expose] def perturbOfMemCompactIdeal (M : EvenKasparovBimodule A B E) {K : AdjointableEnd B E}
    (hK : K ∈ AdjointableEnd.compactIdeal B E) (hγK : M.grading * K = -(K * M.grading)) :
    EvenKasparovBimodule A B E :=
  M.perturb K (fun a ↦ (AdjointableEnd.compactIdeal B E).mul_mem_right K (M.rep a) hK)
    (fun a ↦ (AdjointableEnd.compactIdeal B E).mul_mem_left (M.rep a) K hK) hγK

@[simp, grind =] lemma perturbOfMemCompactIdeal_toKasparovBimodule
    (M : EvenKasparovBimodule A B E) {K : AdjointableEnd B E}
    (hK : K ∈ AdjointableEnd.compactIdeal B E) (hγK : M.grading * K = -(K * M.grading)) :
    (M.perturbOfMemCompactIdeal hK hγK).toKasparovBimodule =
      PaperLib.CStarModule.KasparovBimodule.perturbOfMemCompactIdeal M.toKasparovBimodule hK := rfl

@[simp, grind =] lemma perturbOfMemCompactIdeal_operator (M : EvenKasparovBimodule A B E)
    {K : AdjointableEnd B E} (hK : K ∈ AdjointableEnd.compactIdeal B E)
    (hγK : M.grading * K = -(K * M.grading)) :
    (M.perturbOfMemCompactIdeal hK hγK).operator = M.operator + K := rfl

@[simp, grind =] lemma perturbOfMemCompactIdeal_grading (M : EvenKasparovBimodule A B E)
    {K : AdjointableEnd B E} (hK : K ∈ AdjointableEnd.compactIdeal B E)
    (hγK : M.grading * K = -(K * M.grading)) :
    (M.perturbOfMemCompactIdeal hK hγK).grading = M.grading := rfl

/-- Perturbing an even Kasparov bimodule by a degree-`1` `K ∈ compactIdeal B E` gives an affine
operator homotopy. -/
theorem operatorHomotopic_perturbOfMemCompactIdeal (M : EvenKasparovBimodule A B E)
    {K : AdjointableEnd B E} (hK : K ∈ AdjointableEnd.compactIdeal B E)
    (hγK : M.grading * K = -(K * M.grading)) :
    OperatorHomotopic M (M.perturbOfMemCompactIdeal hK hγK) :=
  M.operatorHomotopic_perturb K _ _ hγK

/-- Perturbation of an even Kasparov `(A, B)`-bimodule by a self-adjoint `K` with
`K φ(a) ∈ 𝓚_B(E)` for every `a : A` and `γ K = -K γ`. -/
@[expose] def perturbOfSelfAdjoint (M : EvenKasparovBimodule A B E) (K : AdjointableEnd B E)
    (hKsa : IsSelfAdjoint K) (hK₁ : ∀ a, K * M.rep a ∈ AdjointableEnd.compactIdeal B E)
    (hγK : M.grading * K = -(K * M.grading)) : EvenKasparovBimodule A B E :=
  ⟨PaperLib.CStarModule.KasparovBimodule.perturbOfSelfAdjoint M.toKasparovBimodule K hKsa hK₁,
    M.grading, M.isSelfAdjoint_grading, M.grading_mul_grading, M.commute_grading_rep, by
      rw [PaperLib.CStarModule.KasparovBimodule.perturbOfSelfAdjoint_operator, mul_add, add_mul,
        M.grading_mul_operator, hγK, neg_add]⟩

@[simp, grind =] lemma perturbOfSelfAdjoint_toKasparovBimodule (M : EvenKasparovBimodule A B E)
    (K : AdjointableEnd B E) (hKsa hK₁ hγK) :
    (M.perturbOfSelfAdjoint K hKsa hK₁ hγK).toKasparovBimodule =
      PaperLib.CStarModule.KasparovBimodule.perturbOfSelfAdjoint
        M.toKasparovBimodule K hKsa hK₁ := rfl

@[simp, grind =] lemma perturbOfSelfAdjoint_grading (M : EvenKasparovBimodule A B E)
    (K : AdjointableEnd B E) (hKsa hK₁ hγK) :
    (M.perturbOfSelfAdjoint K hKsa hK₁ hγK).grading = M.grading := rfl

/-- Perturbing an even Kasparov bimodule by a self-adjoint degree-`1` relatively compact operator
gives an affine operator homotopy. -/
theorem operatorHomotopic_perturbOfSelfAdjoint (M : EvenKasparovBimodule A B E)
    (K : AdjointableEnd B E) (hKsa : IsSelfAdjoint K)
    (hK₁ : ∀ a, K * M.rep a ∈ AdjointableEnd.compactIdeal B E)
    (hγK : M.grading * K = -(K * M.grading)) :
    OperatorHomotopic M (M.perturbOfSelfAdjoint K hKsa hK₁ hγK) :=
  M.operatorHomotopic_perturb K hK₁
    (PaperLib.CStarModule.KasparovBimodule.rep_mul_mem_compactIdeal_of_isSelfAdjoint
      M.toKasparovBimodule hKsa hK₁) hγK

private lemma grading_mul_skew_eq_neg (M : EvenKasparovBimodule A B E) :
    M.grading * ((-(2 : ℂ)⁻¹) • (M.operator - star M.operator)) =
      -(((-(2 : ℂ)⁻¹) • (M.operator - star M.operator)) * M.grading) := by
  have hstar := M.isSelfAdjoint_grading.mul_star_eq_neg_star_mul M.grading_mul_operator
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, M.grading_mul_operator, hstar,
    ← smul_neg, neg_sub_neg, neg_sub]

/-- Real-part symmetrization `(φ, (2 : ℂ)⁻¹ • (F + F*), γ)` of an even Kasparov
`(A, B)`-bimodule. -/
@[expose] noncomputable def symmetrize (M : EvenKasparovBimodule A B E) :
    EvenKasparovBimodule A B E :=
  ⟨PaperLib.CStarModule.KasparovBimodule.symmetrize M.toKasparovBimodule,
    M.grading, M.isSelfAdjoint_grading, M.grading_mul_grading,
    M.commute_grading_rep, by
      rw [PaperLib.CStarModule.KasparovBimodule.symmetrize_operator]
      exact grading_mul_realPart_eq_neg M.isSelfAdjoint_grading M.grading_mul_operator⟩

@[simp, grind =] lemma symmetrize_toKasparovBimodule (M : EvenKasparovBimodule A B E) :
    M.symmetrize.toKasparovBimodule =
      PaperLib.CStarModule.KasparovBimodule.symmetrize M.toKasparovBimodule := rfl

@[simp, grind =] lemma symmetrize_grading (M : EvenKasparovBimodule A B E) :
    M.symmetrize.grading = M.grading := rfl

/-- The symmetrized even Kasparov bimodule `M.symmetrize` is always a self-adjoint cycle. -/
@[simp] theorem isSelfAdjointCycle_symmetrize (M : EvenKasparovBimodule A B E) :
    M.symmetrize.IsSelfAdjointCycle :=
  PaperLib.CStarModule.KasparovBimodule.isSelfAdjointCycle_symmetrize M.toKasparovBimodule

/-- If `M` is already self-adjoint, `M.symmetrize = M`. -/
@[simp] theorem symmetrize_eq_self {M : EvenKasparovBimodule A B E} (hM : M.IsSelfAdjointCycle) :
    M.symmetrize = M := by
  have hodd := PaperLib.CStarModule.KasparovBimodule.symmetrize_eq_self hM
  exact EvenKasparovBimodule.ext (congrArg KasparovBimodule.rep hodd)
    (congrArg KasparovBimodule.operator hodd) rfl

/-- Every even Kasparov `(A, B)`-bimodule `M` is operator homotopic to `M.symmetrize` via
`t ↦ (1 - t) • F + t • ((2 : ℂ)⁻¹ • (F + F*))`. -/
theorem operatorHomotopic_symmetrize (M : EvenKasparovBimodule A B E) :
    OperatorHomotopic M M.symmetrize := by
  refine ⟨rfl, rfl, PaperLib.CStarModule.KasparovBimodule.symmetrizePath M.toKasparovBimodule,
    by simp, by simp, fun t ↦ ?_,
    PaperLib.CStarModule.KasparovBimodule.symmetrizePath_defects M.toKasparovBimodule⟩
  rw [PaperLib.CStarModule.KasparovBimodule.symmetrizePath_eq_add_skew M.toKasparovBimodule t,
    ← Complex.coe_smul]
  exact grading_mul_add_smul_eq_neg M.grading_mul_operator (grading_mul_skew_eq_neg M) (t : ℂ)

end PerturbAndSymmetrize

section ComapAndDirectSum

variable {A A' A'' B E E₁ E₂ F₁ F₂ : Type*}
  [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalNonAssocSemiring A'] [Module ℂ A'] [Star A']
  [NonUnitalNonAssocSemiring A''] [Module ℂ A''] [Star A'']
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul B E₁] [CStarModule B E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul B E₂] [CStarModule B E₂]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul B F₁] [CStarModule B F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul B F₂] [CStarModule B F₂]

/-- Contravariant pullback `(φ ∘ ψ, F, γ)` of an even Kasparov `(A, B)`-bimodule along `ψ`. -/
@[expose] def comap (M : EvenKasparovBimodule A B E) (ψ : A' →⋆ₙₐ[ℂ] A) :
    EvenKasparovBimodule A' B E :=
  ⟨M.toKasparovBimodule.comap ψ, M.grading, M.isSelfAdjoint_grading, M.grading_mul_grading,
    fun a' ↦ M.commute_grading_rep (ψ a'), M.grading_mul_operator⟩

@[simp, grind =] lemma comap_toKasparovBimodule (M : EvenKasparovBimodule A B E)
    (ψ : A' →⋆ₙₐ[ℂ] A) :
    (M.comap ψ).toKasparovBimodule = M.toKasparovBimodule.comap ψ := rfl

@[simp, grind =] lemma comap_grading (M : EvenKasparovBimodule A B E)
    (ψ : A' →⋆ₙₐ[ℂ] A) : (M.comap ψ).grading = M.grading := rfl

/-- Pulling back along the identity `⋆`-homomorphism is the identity. -/
@[simp, grind =] theorem comap_id (M : EvenKasparovBimodule A B E) :
    M.comap (NonUnitalStarAlgHom.id ℂ A) = M := by
  ext <;> rfl

/-- Contravariant functoriality of `EvenKasparovBimodule.comap`. -/
theorem comap_comp (M : EvenKasparovBimodule A B E) (ψ : A' →⋆ₙₐ[ℂ] A)
    (χ : A'' →⋆ₙₐ[ℂ] A') : M.comap (ψ.comp χ) = (M.comap ψ).comap χ := by
  ext <;> rfl

/-- Pullback preserves self-adjointness of even Kasparov cycles. -/
@[simp, grind =] theorem isSelfAdjointCycle_comap_iff (M : EvenKasparovBimodule A B E)
    (ψ : A' →⋆ₙₐ[ℂ] A) :
    (M.comap ψ).IsSelfAdjointCycle ↔ M.IsSelfAdjointCycle := Iff.rfl

/-- Pullback along any `⋆`-homomorphism preserves degeneracy of even Kasparov bimodules. -/
theorem IsDegenerate.comap {M : EvenKasparovBimodule A B E} (hM : M.IsDegenerate)
    (ψ : A' →⋆ₙₐ[ℂ] A) : (M.comap ψ).IsDegenerate :=
  KasparovBimodule.IsDegenerate.comap hM ψ

/-- Pullback commutes with unitary conjugation on even Kasparov bimodules. -/
theorem comap_conj (M : EvenKasparovBimodule A B E₁) (ψ : A' →⋆ₙₐ[ℂ] A)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U).comap ψ = (M.comap ψ).conj U := by
  ext <;> rfl

/-- Pullback preserves unitary equivalence of even Kasparov bimodules. -/
theorem UnitarilyEquiv.comap {M₁ : EvenKasparovBimodule A B E₁}
    {M₂ : EvenKasparovBimodule A B E₂}
    (h : UnitarilyEquiv M₁ M₂) (ψ : A' →⋆ₙₐ[ℂ] A) :
    UnitarilyEquiv (M₁.comap ψ) (M₂.comap ψ) := by
  obtain ⟨U, rfl⟩ := h; exact ⟨U, (M₁.comap_conj ψ U).symm⟩

/-- Pullback preserves operator homotopy of even Kasparov bimodules. -/
theorem OperatorHomotopic.comap {M₀ M₁ : EvenKasparovBimodule A B E}
    (h : OperatorHomotopic M₀ M₁) (ψ : A' →⋆ₙₐ[ℂ] A) :
    OperatorHomotopic (M₀.comap ψ) (M₁.comap ψ) := by
  obtain ⟨hrep, hgrad, F, h0, h1, hanti, hF⟩ := h
  refine ⟨?_, hgrad, F, h0, h1, hanti, fun t a' ↦ hF t (ψ a')⟩
  ext1 a'; exact DFunLike.congr_fun hrep (ψ a')

/-- Orthogonal block-diagonal direct sum `(φ₁ ⊕ φ₂, F₁ ⊕ F₂, γ₁ ⊕ γ₂)` on `C⋆ᵐᵒᵈ(B, E₁ × E₂)`. -/
@[expose] noncomputable def directSum (M₁ : EvenKasparovBimodule A B E₁)
    (M₂ : EvenKasparovBimodule A B E₂) :
    EvenKasparovBimodule A B C⋆ᵐᵒᵈ(B, E₁ × E₂) where
  toKasparovBimodule := M₁.toKasparovBimodule.directSum M₂.toKasparovBimodule
  grading := AdjointableMap.prodMap M₁.grading M₂.grading
  isSelfAdjoint_grading := by
    let f := AdjointableMap.prodMapStarAlgHom (A := B) (E₁ := E₁) (E₂ := E₂)
    change star (f (M₁.grading, M₂.grading)) = f (M₁.grading, M₂.grading)
    rw [← map_star]; exact congrArg f (Prod.ext M₁.star_grading M₂.star_grading)
  grading_mul_grading := by
    let f := AdjointableMap.prodMapStarAlgHom (A := B) (E₁ := E₁) (E₂ := E₂)
    change f (M₁.grading, M₂.grading) * f (M₁.grading, M₂.grading) = 1
    rw [← map_mul, show (M₁.grading, M₂.grading) * (M₁.grading, M₂.grading) = 1 from
      Prod.ext M₁.grading_mul_grading M₂.grading_mul_grading, map_one]
  commute_grading_rep a := by
    let f := AdjointableMap.prodMapStarAlgHom (A := B) (E₁ := E₁) (E₂ := E₂)
    change f (M₁.grading, M₂.grading) * f (M₁.rep a, M₂.rep a) =
      f (M₁.rep a, M₂.rep a) * f (M₁.grading, M₂.grading)
    rw [← map_mul, ← map_mul]
    exact congrArg f (Prod.ext (M₁.commute_grading_rep a).eq (M₂.commute_grading_rep a).eq)
  grading_mul_operator := by
    let f := AdjointableMap.prodMapStarAlgHom (A := B) (E₁ := E₁) (E₂ := E₂)
    change f (M₁.grading, M₂.grading) * f (M₁.operator, M₂.operator) =
      -(f (M₁.operator, M₂.operator) * f (M₁.grading, M₂.grading))
    rw [← map_mul, ← map_mul, ← map_neg f]
    exact congrArg f (Prod.ext M₁.grading_mul_operator M₂.grading_mul_operator)

@[simp, grind =] lemma directSum_toKasparovBimodule (M₁ : EvenKasparovBimodule A B E₁)
    (M₂ : EvenKasparovBimodule A B E₂) :
    (EvenKasparovBimodule.directSum M₁ M₂).toKasparovBimodule =
      M₁.toKasparovBimodule.directSum M₂.toKasparovBimodule := rfl

@[simp, grind =] lemma directSum_rep_apply (M₁ : EvenKasparovBimodule A B E₁)
    (M₂ : EvenKasparovBimodule A B E₂) (a : A) :
    (EvenKasparovBimodule.directSum M₁ M₂).rep a =
      AdjointableMap.prodMap (M₁.rep a) (M₂.rep a) := rfl

@[simp, grind =] lemma directSum_grading (M₁ : EvenKasparovBimodule A B E₁)
    (M₂ : EvenKasparovBimodule A B E₂) :
    (EvenKasparovBimodule.directSum M₁ M₂).grading =
      AdjointableMap.prodMap M₁.grading M₂.grading := rfl

/-- A direct sum of even Kasparov bimodules is self-adjoint iff both summands are self-adjoint. -/
@[simp, grind =] theorem isSelfAdjointCycle_directSum_iff (M₁ : EvenKasparovBimodule A B E₁)
    (M₂ : EvenKasparovBimodule A B E₂) :
    (EvenKasparovBimodule.directSum M₁ M₂).IsSelfAdjointCycle ↔
      M₁.IsSelfAdjointCycle ∧ M₂.IsSelfAdjointCycle :=
  M₁.toKasparovBimodule.isSelfAdjointCycle_directSum_iff M₂.toKasparovBimodule

/-- A direct sum of even Kasparov bimodules is degenerate iff both summands are degenerate. -/
@[simp, grind =] theorem isDegenerate_directSum_iff (M₁ : EvenKasparovBimodule A B E₁)
    (M₂ : EvenKasparovBimodule A B E₂) :
    (EvenKasparovBimodule.directSum M₁ M₂).IsDegenerate ↔
      M₁.IsDegenerate ∧ M₂.IsDegenerate :=
  M₁.toKasparovBimodule.isDegenerate_directSum_iff M₂.toKasparovBimodule

/-- Block-diagonal unitary conjugation distributes over `EvenKasparovBimodule.directSum`. -/
theorem conj_directSum (M₁ : EvenKasparovBimodule A B E₁) (M₂ : EvenKasparovBimodule A B E₂)
    (U₁ : UnitaryEquiv B E₁ F₁) (U₂ : UnitaryEquiv B E₂ F₂) :
    (EvenKasparovBimodule.directSum M₁ M₂).conj (U₁.prodMap U₂) =
      EvenKasparovBimodule.directSum (M₁.conj U₁) (M₂.conj U₂) := by
  have hodd := M₁.toKasparovBimodule.conj_directSum M₂.toKasparovBimodule U₁ U₂
  exact EvenKasparovBimodule.ext (congrArg KasparovBimodule.rep hodd)
    (congrArg KasparovBimodule.operator hodd)
    (UnitaryEquiv.conjStarAlgEquiv_prodMap U₁ U₂ M₁.grading M₂.grading)

/-- Orthogonal direct sums preserve unitary equivalence of even Kasparov bimodules. -/
theorem UnitarilyEquiv.directSum
    {M₁ : EvenKasparovBimodule A B E₁} {N₁ : EvenKasparovBimodule A B F₁}
    {M₂ : EvenKasparovBimodule A B E₂} {N₂ : EvenKasparovBimodule A B F₂}
    (h₁ : UnitarilyEquiv M₁ N₁) (h₂ : UnitarilyEquiv M₂ N₂) :
    UnitarilyEquiv (EvenKasparovBimodule.directSum M₁ M₂)
      (EvenKasparovBimodule.directSum N₁ N₂) := by
  obtain ⟨U₁, rfl⟩ := h₁; obtain ⟨U₂, rfl⟩ := h₂
  exact ⟨U₁.prodMap U₂, conj_directSum M₁ M₂ U₁ U₂⟩

/-- Orthogonal direct sums preserve operator homotopy of even Kasparov bimodules. -/
theorem OperatorHomotopic.directSum {M₁ N₁ : EvenKasparovBimodule A B E₁}
    {M₂ N₂ : EvenKasparovBimodule A B E₂}
    (h₁ : OperatorHomotopic M₁ N₁) (h₂ : OperatorHomotopic M₂ N₂) :
    OperatorHomotopic (EvenKasparovBimodule.directSum M₁ M₂)
      (EvenKasparovBimodule.directSum N₁ N₂) := by
  obtain ⟨hr₁, hg₁, F₁, h₁0, h₁1, hanti₁, hF₁⟩ := h₁
  obtain ⟨hr₂, hg₂, F₂, h₂0, h₂1, hanti₂, hF₂⟩ := h₂
  refine ⟨by ext1 a; simp only [directSum_rep_apply, hr₁, hr₂],
    by simp only [directSum_grading, hg₁, hg₂],
    AdjointableMap.prodMapContinuousMap.comp (F₁.prodMk F₂),
    by simp [h₁0, h₂0], by simp [h₁1, h₂1], fun t ↦ ?_,
    fun t a ↦ AdjointableEnd.prodMap_pair_compact (hF₁ t a).1 (hF₁ t a).2.1 (hF₁ t a).2.2
      (hF₂ t a).1 (hF₂ t a).2.1 (hF₂ t a).2.2⟩
  let f := AdjointableMap.prodMapStarAlgHom (A := B) (E₁ := E₁) (E₂ := E₂)
  change f (M₁.grading, M₂.grading) * f (F₁ t, F₂ t) =
    -(f (F₁ t, F₂ t) * f (M₁.grading, M₂.grading))
  rw [← map_mul, ← map_mul, ← map_neg f]
  exact congrArg f (Prod.ext (hanti₁ t) (hanti₂ t))

/-- Pullback commutes with orthogonal direct sums of even Kasparov bimodules. -/
theorem comap_directSum (M₁ : EvenKasparovBimodule A B E₁)
    (M₂ : EvenKasparovBimodule A B E₂) (ψ : A' →⋆ₙₐ[ℂ] A) :
    (EvenKasparovBimodule.directSum M₁ M₂).comap ψ =
      EvenKasparovBimodule.directSum (M₁.comap ψ) (M₂.comap ψ) := by
  ext <;> rfl

end ComapAndDirectSum

section EvenFredholmModuleEquiv

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Convert a self-adjoint even Kasparov `(A, ℂ)`-bimodule on `H` to
`TauCeti.EvenFredholmModule A H`. -/
@[expose] noncomputable def toEvenFredholmModule (M : EvenKasparovBimodule A ℂ H)
    (hM : M.IsSelfAdjointCycle) : TauCeti.EvenFredholmModule A H :=
  ⟨M.toKasparovBimodule.toFredholmModule hM,
    AdjointableEnd.complexToCLMStarAlgEquiv (H := H) M.grading,
    M.isSelfAdjoint_grading.map (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)),
    by rw [← map_mul, M.grading_mul_grading, map_one],
    fun a ↦ (M.commute_grading_rep a).map (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)),
    by exact map_mul_eq_neg_mul_map _ M.grading_mul_operator⟩

@[simp, grind =] lemma toEvenFredholmModule_toFredholmModule (M : EvenKasparovBimodule A ℂ H)
    (hM : M.IsSelfAdjointCycle) :
    (M.toEvenFredholmModule hM).toFredholmModule = M.toKasparovBimodule.toFredholmModule hM := rfl

@[simp, grind =] lemma toEvenFredholmModule_grading (M : EvenKasparovBimodule A ℂ H)
    (hM : M.IsSelfAdjointCycle) : (M.toEvenFredholmModule hM).grading =
      AdjointableEnd.complexToCLMStarAlgEquiv (H := H) M.grading := rfl

/-- Convert any `TauCeti.EvenFredholmModule A H` to a self-adjoint even Kasparov `(A, ℂ)`-bimodule
on `H`. -/
@[expose] noncomputable def ofEvenFredholmModule (F : TauCeti.EvenFredholmModule A H) :
    EvenKasparovBimodule A ℂ H :=
  ⟨KasparovBimodule.ofFredholmModule F.toFredholmModule,
    (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).symm F.grading,
    F.isSelfAdjoint_grading.map (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).symm,
    by rw [← map_mul, F.grading_mul_grading, map_one],
    fun a ↦ (F.commute_grading_rep a).map
      (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).symm,
    by exact map_mul_eq_neg_mul_map _ F.grading_mul_operator⟩

@[simp, grind =] lemma ofEvenFredholmModule_toKasparovBimodule
    (F : TauCeti.EvenFredholmModule A H) :
    (ofEvenFredholmModule F).toKasparovBimodule =
      KasparovBimodule.ofFredholmModule F.toFredholmModule := rfl

@[simp, grind =] lemma ofEvenFredholmModule_grading (F : TauCeti.EvenFredholmModule A H) :
    (ofEvenFredholmModule F).grading =
      (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).symm F.grading := rfl

/-- Every even Kasparov `(A, ℂ)`-bimodule converted from `TauCeti.EvenFredholmModule A H` is
self-adjoint. -/
@[simp] theorem isSelfAdjointCycle_ofEvenFredholmModule (F : TauCeti.EvenFredholmModule A H) :
    (ofEvenFredholmModule F).IsSelfAdjointCycle :=
  KasparovBimodule.isSelfAdjointCycle_ofFredholmModule F.toFredholmModule

/-- Canonical bijection between self-adjoint even Kasparov `(A, ℂ)`-bimodules on `H` and
Connes' even Fredholm modules `TauCeti.EvenFredholmModule A H`. -/
@[expose] noncomputable def selfAdjointEquivEvenFredholmModule :
    {M : EvenKasparovBimodule A ℂ H // M.IsSelfAdjointCycle} ≃
      TauCeti.EvenFredholmModule A H where
  toFun M := M.1.toEvenFredholmModule M.2
  invFun F := ⟨ofEvenFredholmModule F, isSelfAdjointCycle_ofEvenFredholmModule F⟩
  left_inv M := Subtype.ext <| EvenKasparovBimodule.ext
    (NonUnitalStarAlgHom.ext fun a ↦
      (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).left_inv (M.1.rep a))
    ((AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).left_inv M.1.operator)
    ((AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).left_inv M.1.grading)
  right_inv F := TauCeti.EvenFredholmModule.ext
    (NonUnitalStarAlgHom.ext fun a ↦
      (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).right_inv (F.rep a))
    ((AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).right_inv F.operator)
    ((AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).right_inv F.grading)

/-- Definitional formula for coercion of
`PaperLib.CStarModule.EvenKasparovBimodule.selfAdjointEquivEvenFredholmModule`. -/
lemma selfAdjointEquivEvenFredholmModule_def :
    ⇑(selfAdjointEquivEvenFredholmModule (A := A) (H := H)) =
      fun M ↦ M.1.toEvenFredholmModule M.2 := rfl

@[simp, grind =] lemma selfAdjointEquivEvenFredholmModule_apply
    (M : {M : EvenKasparovBimodule A ℂ H // M.IsSelfAdjointCycle}) :
    selfAdjointEquivEvenFredholmModule M = M.1.toEvenFredholmModule M.2 := rfl

@[simp, grind =] lemma selfAdjointEquivEvenFredholmModule_symm_apply
    (F : TauCeti.EvenFredholmModule A H) : selfAdjointEquivEvenFredholmModule.symm F =
      ⟨ofEvenFredholmModule F, isSelfAdjointCycle_ofEvenFredholmModule F⟩ := rfl

/-- The underlying bimodule of `selfAdjointEquivEvenFredholmModule.symm F` is
`ofEvenFredholmModule F`. -/
lemma selfAdjointEquivEvenFredholmModule_symm_coe (F : TauCeti.EvenFredholmModule A H) :
    (selfAdjointEquivEvenFredholmModule.symm F).1 = ofEvenFredholmModule F := rfl

/-- Any even Kasparov `(A, ℂ)`-bimodule on `H` induces a `TauCeti.EvenFredholmModule A H` via
`TauCeti.EvenFredholmModule.ofRealPart`. -/
@[expose] noncomputable def toEvenFredholmModuleOfRealPart (M : EvenKasparovBimodule A ℂ H) :
    TauCeti.EvenFredholmModule A H :=
  ⟨M.toKasparovBimodule.toFredholmModuleOfRealPart,
    AdjointableEnd.complexToCLMStarAlgEquiv (H := H) M.grading,
    M.isSelfAdjoint_grading.map (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)),
    by rw [← map_mul, M.grading_mul_grading, map_one],
    fun a ↦ by
      rw [M.toKasparovBimodule.toFredholmModuleOfRealPart_rep_apply]
      exact (M.commute_grading_rep a).map (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)),
    by
      let φ := AdjointableEnd.complexToCLMStarAlgEquiv (H := H)
      have hγF : φ M.grading * φ M.operator = -(φ M.operator * φ M.grading) :=
        map_mul_eq_neg_mul_map φ M.grading_mul_operator
      rw [M.toKasparovBimodule.toFredholmModuleOfRealPart_operator, realPart_apply_coe,
        ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      exact grading_mul_realPart_eq_neg (M.isSelfAdjoint_grading.map φ) hγF⟩

@[simp, grind =] lemma toEvenFredholmModuleOfRealPart_toFredholmModule
    (M : EvenKasparovBimodule A ℂ H) :
    M.toEvenFredholmModuleOfRealPart.toFredholmModule =
      M.toKasparovBimodule.toFredholmModuleOfRealPart := rfl

@[simp, grind =] lemma toEvenFredholmModuleOfRealPart_grading (M : EvenKasparovBimodule A ℂ H) :
    M.toEvenFredholmModuleOfRealPart.grading =
      AdjointableEnd.complexToCLMStarAlgEquiv (H := H) M.grading := rfl

/-- Over an involutive `⋆`-algebra `A'`, `toEvenFredholmModuleOfRealPart` agrees with
`M.symmetrize.toEvenFredholmModule`. -/
theorem toEvenFredholmModuleOfRealPart_eq_symmetrize {A' : Type*}
    [NonUnitalNonAssocSemiring A'] [Module ℂ A'] [InvolutiveStar A']
    (M : EvenKasparovBimodule A' ℂ H) : M.toEvenFredholmModuleOfRealPart =
      M.symmetrize.toEvenFredholmModule M.isSelfAdjointCycle_symmetrize := by
  have hodd := M.toKasparovBimodule.toFredholmModuleOfRealPart_eq_symmetrize
  exact TauCeti.EvenFredholmModule.ext (congrArg TauCeti.FredholmModule.rep hodd)
    (congrArg TauCeti.FredholmModule.operator hodd) rfl

end EvenFredholmModuleEquiv

end EvenKasparovBimodule

section OffDiagHelpers

private lemma cstarProd_ext {E : Type*} {x y : C⋆ᵐᵒᵈ(ℂ, E × E)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithCStarModule.equiv ℂ (E × E)).injective (Prod.ext h₁ h₂)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CStarModule ℂ E]

private noncomputable def offDiagSwap (T : AdjointableEnd ℂ E) :
    AdjointableEnd ℂ C⋆ᵐᵒᵈ(ℂ, E × E) :=
  ((AdjointableMap.inl ℂ E E).comp T).comp (AdjointableMap.snd ℂ E E) +
    ((AdjointableMap.inr ℂ E E).comp T.symm).comp (AdjointableMap.fst ℂ E E)

@[local simp] private lemma offDiagSwap_fst (T : AdjointableEnd ℂ E) (x : C⋆ᵐᵒᵈ(ℂ, E × E)) :
    (offDiagSwap T x).fst = T x.snd := by
  simp [offDiagSwap]

@[local simp] private lemma offDiagSwap_snd (T : AdjointableEnd ℂ E) (x : C⋆ᵐᵒᵈ(ℂ, E × E)) :
    (offDiagSwap T x).snd = T.symm x.fst := by
  simp [offDiagSwap]

private lemma isSelfAdjoint_offDiagSwap (T : AdjointableEnd ℂ E) :
    IsSelfAdjoint (offDiagSwap T) := by
  have hfst : (AdjointableMap.inl ℂ E E).symm = AdjointableMap.fst ℂ E E := rfl
  have hsnd : (AdjointableMap.inr ℂ E E).symm = AdjointableMap.snd ℂ E E := rfl
  rw [IsSelfAdjoint, offDiagSwap, star_add, AdjointableMap.star_def, AdjointableMap.star_def]
  simp only [AdjointableMap.symm_comp, ← hfst, ← hsnd, AdjointableMap.symm_symm,
    AdjointableMap.comp_assoc]
  rw [add_comm]

private lemma offDiagSwap_mul_self (T : AdjointableEnd ℂ E) :
    offDiagSwap T * offDiagSwap T = AdjointableMap.prodMap (T * star T) (star T * T) :=
  AdjointableMap.ext fun _ ↦ cstarProd_ext
    (by simp [AdjointableMap.mul_apply, AdjointableMap.star_apply])
    (by simp [AdjointableMap.mul_apply, AdjointableMap.star_apply])

private lemma offDiagSwap_mem_compactIdeal {T : AdjointableEnd ℂ E}
    (hT : T ∈ AdjointableEnd.compactIdeal ℂ E) :
    offDiagSwap T ∈ AdjointableEnd.compactIdeal ℂ C⋆ᵐᵒᵈ(ℂ, E × E) := by
  have hTs : T.symm ∈ AdjointableEnd.compactIdeal ℂ E := by
    rw [← AdjointableMap.star_def, AdjointableEnd.star_mem_compactIdeal_iff]
    exact hT
  rw [offDiagSwap]
  exact (AdjointableEnd.compactIdeal ℂ C⋆ᵐᵒᵈ(ℂ, E × E)).add_mem
    (AdjointableEnd.comp_mem_compactIdeal _ _ hT)
    (AdjointableEnd.comp_mem_compactIdeal _ _ hTs)

variable (E) in
private noncomputable def stdEvenGrading : AdjointableEnd ℂ C⋆ᵐᵒᵈ(ℂ, E × E) :=
  AdjointableMap.prodMap (1 : AdjointableEnd ℂ E) (-1 : AdjointableEnd ℂ E)

@[local simp] private lemma stdEvenGrading_fst (x : C⋆ᵐᵒᵈ(ℂ, E × E)) :
    (stdEvenGrading E x).fst = x.fst := by
  simp [stdEvenGrading]

@[local simp] private lemma stdEvenGrading_snd (x : C⋆ᵐᵒᵈ(ℂ, E × E)) :
    (stdEvenGrading E x).snd = -x.snd := by
  simp [stdEvenGrading]

private lemma isSelfAdjoint_stdEvenGrading : IsSelfAdjoint (stdEvenGrading E) := by
  change star (AdjointableMap.prodMapStarAlgHom (1, -1)) =
    AdjointableMap.prodMapStarAlgHom (1, -1)
  rw [← map_star]; simp

private lemma stdEvenGrading_mul_offDiagSwap (T : AdjointableEnd ℂ E) :
    stdEvenGrading E * offDiagSwap T = -(offDiagSwap T * stdEvenGrading E) :=
  AdjointableMap.ext fun _ ↦ cstarProd_ext (by simp) (by simp)

variable (E) in
private noncomputable def degenerateSwapEven :
    EvenKasparovBimodule ℂ ℂ C⋆ᵐᵒᵈ(ℂ, E × E) :=
  EvenKasparovBimodule.ofDegenerate
    (scalarStarRep ℂ C⋆ᵐᵒᵈ(ℂ, E × E))
    (offDiagSwap (1 : AdjointableEnd ℂ E))
    (stdEvenGrading E)
    (fun _ ↦ by rw [(isSelfAdjoint_offDiagSwap (1 : AdjointableEnd ℂ E)).star_eq, sub_self,
      zero_mul])
    (fun _ ↦ by rw [offDiagSwap_mul_self, star_one, mul_one,
      show AdjointableMap.prodMap (1 : AdjointableEnd ℂ E) 1 = 1 from AdjointableMap.prodMap_id,
      sub_self, zero_mul])
    (fun _ ↦ AdjointableMap.ext fun _ ↦ by simp)
    isSelfAdjoint_stdEvenGrading
    (AdjointableMap.ext fun _ ↦ cstarProd_ext (by simp) (by simp))
    (fun _ ↦ AdjointableMap.ext fun _ ↦ by simp)
    (stdEvenGrading_mul_offDiagSwap (1 : AdjointableEnd ℂ E))

private lemma degenerateSwapEven_operator :
    (degenerateSwapEven E).operator = offDiagSwap (1 : AdjointableEnd ℂ E) := rfl

private lemma degenerateSwapEven_grading :
    (degenerateSwapEven E).grading = stdEvenGrading E := rfl

end OffDiagHelpers

section Witnesses

private noncomputable def degenerateEvenLpNat :
    EvenKasparovBimodule ℂ ℂ C⋆ᵐᵒᵈ(ℂ, lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) :=
  degenerateSwapEven (lp (fun _ : ℕ ↦ ℂ) 2)

private lemma degenerateEvenLpNat_rep_ne_zeroRep :
    degenerateEvenLpNat.rep ≠ KasparovBimodule.zeroRep := fun h0 ↦ by
  let v := AdjointableMap.inl ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)
    AdjointableEnd.lpNatBasisZero
  have h1 : degenerateEvenLpNat.rep 1 v = 0 := by
    rw [h0, KasparovBimodule.zeroRep_apply, AdjointableMap.zero_apply]
  change scalarStarRep ℂ _ 1 v = 0 at h1
  rw [scalarStarRep_apply, AdjointableMap.smul_apply', AdjointableMap.one_apply, one_smul] at h1
  have hfst : v.fst = 0 := by rw [h1, WithCStarModule.zero_fst]
  rw [AdjointableMap.inl_fst] at hfst
  exact AdjointableEnd.lpNatBasisZero_ne_zero hfst

private noncomputable def offDiagRankOne :
    AdjointableEnd ℂ C⋆ᵐᵒᵈ(ℂ, lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) :=
  offDiagSwap (AdjointableMap.rankOne ℂ AdjointableEnd.lpNatBasisZero
    AdjointableEnd.lpNatBasisZero)

private lemma offDiagRankOne_mem_compactIdeal :
    offDiagRankOne ∈
      AdjointableEnd.compactIdeal ℂ C⋆ᵐᵒᵈ(ℂ, lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) :=
  offDiagSwap_mem_compactIdeal AdjointableEnd.rankOne_lpNatBasisZero_mem_and_ne_zero.1

private noncomputable def rankTwoDefectEvenLpNat :
    EvenKasparovBimodule ℂ ℂ C⋆ᵐᵒᵈ(ℂ, lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) :=
  degenerateEvenLpNat.perturbOfMemCompactIdeal
    ((AdjointableEnd.compactIdeal ℂ _).neg_mem offDiagRankOne_mem_compactIdeal)
    (by
      rw [degenerateEvenLpNat, degenerateSwapEven_grading, mul_neg, neg_mul, offDiagRankOne,
        stdEvenGrading_mul_offDiagSwap, neg_neg])

private lemma rankTwoDefectEvenLpNat_operator_eq :
    rankTwoDefectEvenLpNat.operator = offDiagSwap rankOneDefectKasparovLpNat.operator := by
  refine AdjointableMap.ext fun x ↦ cstarProd_ext ?_ ?_
  · rw [offDiagSwap_fst, rankOneDefectKasparovLpNat_operator, AdjointableMap.sub_apply',
      AdjointableMap.one_apply, sub_eq_add_neg, rankTwoDefectEvenLpNat,
      EvenKasparovBimodule.perturbOfMemCompactIdeal_operator, degenerateEvenLpNat,
      degenerateSwapEven_operator, offDiagRankOne, AdjointableMap.add_apply,
      AdjointableMap.neg_apply, WithCStarModule.add_fst, WithCStarModule.neg_fst,
      offDiagSwap_fst, offDiagSwap_fst, AdjointableMap.one_apply]
    rfl
  · rw [offDiagSwap_snd, ← AdjointableMap.star_def,
      isSelfAdjointCycle_rankOneDefectKasparovLpNat.star_eq, rankOneDefectKasparovLpNat_operator,
      AdjointableMap.sub_apply', AdjointableMap.one_apply, sub_eq_add_neg, rankTwoDefectEvenLpNat,
      EvenKasparovBimodule.perturbOfMemCompactIdeal_operator, degenerateEvenLpNat,
      degenerateSwapEven_operator, offDiagRankOne, AdjointableMap.add_apply,
      AdjointableMap.neg_apply, WithCStarModule.add_snd, WithCStarModule.neg_snd,
      offDiagSwap_snd, offDiagSwap_snd, ← AdjointableMap.star_def, ← AdjointableMap.star_def,
      star_one, AdjointableMap.star_rankOne, AdjointableMap.one_apply]
    rfl

private lemma isSelfAdjointCycle_rankTwoDefectEvenLpNat :
    rankTwoDefectEvenLpNat.IsSelfAdjointCycle := by
  rw [EvenKasparovBimodule.isSelfAdjointCycle_iff, rankTwoDefectEvenLpNat_operator_eq]
  exact isSelfAdjoint_offDiagSwap _

private lemma not_isDegenerate_rankTwoDefectEvenLpNat :
    ¬ rankTwoDefectEvenLpNat.IsDegenerate := fun hdeg ↦ by
  have hsq := (hdeg 1).2.1
  have hrep : rankTwoDefectEvenLpNat.rep =
      scalarStarRep ℂ C⋆ᵐᵒᵈ(ℂ, lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) := rfl
  rw [rankTwoDefectEvenLpNat_operator_eq, hrep, scalarStarRep_apply, offDiagSwap_mul_self,
    isSelfAdjointCycle_rankOneDefectKasparovLpNat.star_eq] at hsq
  have hprod : AdjointableMap.prodMap
      (rankOneDefectKasparovLpNat.operator * rankOneDefectKasparovLpNat.operator - 1)
      (rankOneDefectKasparovLpNat.operator * rankOneDefectKasparovLpNat.operator - 1) = 0 :=
    AdjointableMap.ext fun x ↦ cstarProd_ext
      (by simpa [AdjointableMap.sub_apply'] using congrArg Prod.fst (DFunLike.congr_fun hsq x))
      (by simpa [AdjointableMap.sub_apply'] using congrArg Prod.snd (DFunLike.congr_fun hsq x))
  have hfst := (AdjointableMap.prodMap_eq_zero_iff.mp hprod).1
  refine not_isDegenerate_rankOneDefectKasparovLpNat fun z ↦ ⟨?_, ?_, ?_⟩
  · rw [isSelfAdjointCycle_rankOneDefectKasparovLpNat.star_eq]
    exact AdjointableMap.ext fun _ ↦ by simp
  · rw [rankOneDefectKasparovLpNat_rep, scalarStarRep_apply]
    refine AdjointableMap.ext fun x ↦ ?_
    rw [AdjointableMap.mul_apply, AdjointableMap.smul_apply', AdjointableMap.one_apply,
      map_smul, hfst, AdjointableMap.zero_apply, smul_zero]
  · exact AdjointableMap.ext fun _ ↦ by simp

/-- Positive and negative witnesses for `EvenKasparovBimodule.IsDegenerate` on
`ℓ²(ℕ, ℂ) ⊕ ℓ²(ℕ, ℂ)`. -/
theorem exists_even_isDegenerate_and_not_isDegenerate_lp_nat :
    (∃ M : EvenKasparovBimodule ℂ ℂ C⋆ᵐᵒᵈ(ℂ, lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
      M.rep ≠ KasparovBimodule.zeroRep ∧ M.IsDegenerate) ∧
    (∃ M : EvenKasparovBimodule ℂ ℂ C⋆ᵐᵒᵈ(ℂ, lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
      M.IsSelfAdjointCycle ∧ ¬ M.IsDegenerate) :=
  ⟨⟨degenerateEvenLpNat, degenerateEvenLpNat_rep_ne_zeroRep,
    EvenKasparovBimodule.isDegenerate_ofDegenerate _ _ _ _ _ _ _ _ _ _⟩,
   ⟨rankTwoDefectEvenLpNat, isSelfAdjointCycle_rankTwoDefectEvenLpNat,
    not_isDegenerate_rankTwoDefectEvenLpNat⟩⟩

/-- Positive and negative witnesses for `EvenKasparovBimodule.IsSelfAdjointCycle` on
`ℓ²(ℕ, ℂ) ⊕ ℓ²(ℕ, ℂ)`. -/
theorem exists_even_isSelfAdjointCycle_and_not_isSelfAdjointCycle_lp_nat :
    (∃ M : EvenKasparovBimodule ℂ ℂ C⋆ᵐᵒᵈ(ℂ, lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
      M.IsSelfAdjointCycle) ∧
    (∃ M : EvenKasparovBimodule ℂ ℂ C⋆ᵐᵒᵈ(ℂ, lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
      ¬ M.IsSelfAdjointCycle) := by
  refine ⟨⟨rankTwoDefectEvenLpNat, isSelfAdjointCycle_rankTwoDefectEvenLpNat⟩, ?_⟩
  let K := Complex.I • offDiagRankOne
  have hK := AdjointableEnd.smul_mem_compactIdeal Complex.I offDiagRankOne_mem_compactIdeal
  have hγK : degenerateEvenLpNat.grading * K = -(K * degenerateEvenLpNat.grading) := by
    rw [degenerateEvenLpNat, degenerateSwapEven_grading, mul_smul_comm, smul_mul_assoc,
      offDiagRankOne, stdEvenGrading_mul_offDiagSwap, smul_neg]
  refine ⟨degenerateEvenLpNat.perturbOfMemCompactIdeal hK hγK, fun hsa ↦ ?_⟩
  rw [EvenKasparovBimodule.isSelfAdjointCycle_iff, IsSelfAdjoint,
    EvenKasparovBimodule.perturbOfMemCompactIdeal_operator] at hsa
  have hstar : star (degenerateEvenLpNat.operator + K) = degenerateEvenLpNat.operator - K := by
    rw [star_add, degenerateEvenLpNat, degenerateSwapEven_operator,
      (isSelfAdjoint_offDiagSwap _).star_eq, star_smul, Complex.star_def, Complex.conj_I,
      offDiagRankOne, (isSelfAdjoint_offDiagSwap _).star_eq, neg_smul, sub_eq_add_neg]; rfl
  rw [hstar] at hsa
  have h2K : K + K = 0 := by
    have hsub := sub_eq_zero.mpr hsa.symm
    rwa [show (degenerateEvenLpNat.operator + K) -
      (degenerateEvenLpNat.operator - K) = K + K by abel] at hsub
  let v := AdjointableMap.inr ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)
    AdjointableEnd.lpNatBasisZero
  have heval : ((K + K) v).fst = 0 := by rw [h2K]; rfl
  have hkv : (offDiagRankOne v).fst = AdjointableEnd.lpNatBasisZero := by
    rw [offDiagRankOne, offDiagSwap_fst, AdjointableMap.inr_snd,
      AdjointableMap.rankOne_apply, AdjointableEnd.inner_lpNatBasisZero_self, one_smul]
  have hval : ((K + K) v).fst = (2 * Complex.I) • AdjointableEnd.lpNatBasisZero := by
    change Complex.I • (offDiagRankOne v).fst + Complex.I • (offDiagRankOne v).fst = _
    rw [hkv, ← add_smul, two_mul]
  rw [hval, smul_eq_zero] at heval
  exact heval.elim (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    AdjointableEnd.lpNatBasisZero_ne_zero

end Witnesses

end PaperLib.CStarModule
