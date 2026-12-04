module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Low-Degree Galois Cohomology Invariants, Tate Local Duality, and Euler–Poincaré Classes

This module defines low-degree homological invariants, exact-sequence $1$-cocycle rank-nullity
identities, Tate local duality, archimedean defects, and local and global Euler–Poincaré
characteristic classes on canonical Mathlib group representations `A : Rep k G` and their
group cohomology spaces `groupCohomology A i` ($i = 0, 1, 2$). All three `Prop`-valued mixin
classes (`GaloisCohomology.SatisfiesTateLocalDuality`,
`GaloisCohomology.SatisfiesLocalEulerPoincare`, and
`GaloisCohomology.SatisfiesGlobalEulerPoincare`) carry explicit `FiniteDimensional` guards so
that infinite-dimensional spaces (where `Module.finrank` defaults to `0`) cannot vacuously
satisfy dimension identities.

## Main declarations

- `GaloisCohomology.localEulerPoincareChar`, `GaloisCohomology.expectedLocalH1Dim`,
  `GaloisCohomology.cocycleOneFormula`: integer Euler–Poincaré and $1$-cocycle dimension
  invariants of `A : Rep k G`.
- `GaloisCohomology.finiteDimensional_groupCohomology_one_of_cocycles₁`,
  `GaloisCohomology.finiteDimensional_coboundaries₁_of_cocycles₁`,
  `GaloisCohomology.finiteDimensional_groupCohomology_zero_of_finiteDimensional`,
  `GaloisCohomology.finiteDimensional_coboundaries₁_of_finiteDimensional_V`,
  `GaloisCohomology.finrank_groupCohomology_zero_eq_finrank_invariants`,
  `GaloisCohomology.finrank_coboundaries₁_add_finrank_groupCohomology_zero`,
  `GaloisCohomology.finrank_groupCohomology_one_add_finrank_coboundaries₁`,
  `GaloisCohomology.finrank_cocycles₁_add_finrank_groupCohomology_zero`,
  `GaloisCohomology.natCast_finrank_cocycles₁_eq_cocycleOneFormula`: low-degree
  finite-dimensionality and rank-nullity identities for
  $0 \to H^0(G, A) \to A \to Z^1(G, A) \to H^1(G, A) \to 0$.
- `GaloisCohomology.SatisfiesTateLocalDuality`, `GaloisCohomology.SatisfiesLocalEulerPoincare`:
  finite-dimensionality-guarded `Prop` mixin classes for Tate local duality and Tate's local
  Euler–Poincaré characteristic formula.
- `GaloisCohomology.signedArchimedeanDefect`, `GaloisCohomology.archimedeanDefect`,
  `GaloisCohomology.natCast_archimedeanDefect`,
  `GaloisCohomology.SatisfiesGlobalEulerPoincare`: archimedean local invariant defects along a
  decomposition homomorphism `f : Gv →* G` and the finite-dimensionality-guarded global
  Euler–Poincaré characteristic mixin class.
- `GaloisCohomology.exists_nontrivial_satisfiesTateLocalDuality`,
  `GaloisCohomology.exists_nontrivial_not_satisfiesTateLocalDuality`,
  `GaloisCohomology.exists_nontrivial_satisfiesLocalEulerPoincare`,
  `GaloisCohomology.exists_nontrivial_not_satisfiesLocalEulerPoincare`,
  `GaloisCohomology.exists_nontrivial_satisfiesGlobalEulerPoincare`,
  `GaloisCohomology.exists_nontrivial_not_satisfiesGlobalEulerPoincare`: nontrivial positive
  and negative finite-group representation witnesses over finite prime fields.
-/

@[expose] public section

namespace GaloisCohomology

section LocalHomologicalInvariants

universe u

open CategoryTheory groupCohomology

variable {k G : Type u} [Field k] [Group G]

/-- The local Euler–Poincaré characteristic
$\chi(G, A) := \dim_k H^0(G, A) - \dim_k H^1(G, A) + \dim_k H^2(G, A) \in \mathbb{Z}$
of a $k$-linear group representation $A : \mathrm{Rep}\,k\,G$. -/
noncomputable def localEulerPoincareChar (A : Rep.{u} k G) : ℤ :=
  (Module.finrank k (groupCohomology A 0) : ℤ) -
    (Module.finrank k (groupCohomology A 1) : ℤ) +
    (Module.finrank k (groupCohomology A 2) : ℤ)

/-- Definitional unfolding of `GaloisCohomology.localEulerPoincareChar`. -/
lemma localEulerPoincareChar_def :
    localEulerPoincareChar.{u} (k := k) (G := G) = fun A ↦
      (Module.finrank k (groupCohomology A 0) : ℤ) -
        (Module.finrank k (groupCohomology A 1) : ℤ) +
        (Module.finrank k (groupCohomology A 2) : ℤ) := rfl

/-- Pointwise evaluation of `GaloisCohomology.localEulerPoincareChar`. -/
@[simp, grind =]
lemma localEulerPoincareChar_apply (A : Rep.{u} k G) :
    localEulerPoincareChar A =
      (Module.finrank k (groupCohomology A 0) : ℤ) -
        (Module.finrank k (groupCohomology A 1) : ℤ) +
        (Module.finrank k (groupCohomology A 2) : ℤ) := rfl

/-- The expected first group cohomology dimension
$\dim_k H^0(G, A) + \dim_k H^2(G, A) + d_v \cdot \dim_k A \in \mathbb{Z}$
of a $k$-linear representation $A : \mathrm{Rep}\,k\,G$ at local degree $d_v \in \mathbb{N}$. -/
noncomputable def expectedLocalH1Dim (A : Rep.{u} k G) (localDegree : ℕ) : ℤ :=
  (Module.finrank k (groupCohomology A 0) : ℤ) +
    (Module.finrank k (groupCohomology A 2) : ℤ) +
    (localDegree : ℤ) * (Module.finrank k A.V : ℤ)

/-- Definitional unfolding of `GaloisCohomology.expectedLocalH1Dim`. -/
lemma expectedLocalH1Dim_def :
    expectedLocalH1Dim.{u} (k := k) (G := G) = fun (A : Rep.{u} k G) (localDegree : ℕ) ↦
      (Module.finrank k (groupCohomology A 0) : ℤ) +
        (Module.finrank k (groupCohomology A 2) : ℤ) +
        (localDegree : ℤ) * (Module.finrank k A.V : ℤ) := rfl

/-- Pointwise evaluation of `GaloisCohomology.expectedLocalH1Dim`. -/
@[simp, grind =]
lemma expectedLocalH1Dim_apply (A : Rep.{u} k G) (localDegree : ℕ) :
    expectedLocalH1Dim A localDegree =
      (Module.finrank k (groupCohomology A 0) : ℤ) +
        (Module.finrank k (groupCohomology A 2) : ℤ) +
        (localDegree : ℤ) * (Module.finrank k A.V : ℤ) := rfl

/-- The exact-sequence $1$-cocycle dimension expression
$z^1(G, A) := \dim_k H^1(G, A) + (\dim_k A - \dim_k H^0(G, A)) \in \mathbb{Z}$
associated to $0 \to H^0(G, A) \to A \to Z^1(G, A) \to H^1(G, A) \to 0$. -/
noncomputable def cocycleOneFormula (A : Rep.{u} k G) : ℤ :=
  (Module.finrank k (groupCohomology A 1) : ℤ) +
    ((Module.finrank k A.V : ℤ) - (Module.finrank k (groupCohomology A 0) : ℤ))

/-- Definitional unfolding of `GaloisCohomology.cocycleOneFormula`. -/
lemma cocycleOneFormula_def :
    cocycleOneFormula.{u} (k := k) (G := G) = fun A ↦
      (Module.finrank k (groupCohomology A 1) : ℤ) +
        ((Module.finrank k A.V : ℤ) - (Module.finrank k (groupCohomology A 0) : ℤ)) := rfl

/-- Pointwise evaluation of `GaloisCohomology.cocycleOneFormula`. -/
@[simp, grind =]
lemma cocycleOneFormula_apply (A : Rep.{u} k G) :
    cocycleOneFormula A =
      (Module.finrank k (groupCohomology A 1) : ℤ) +
        ((Module.finrank k A.V : ℤ) - (Module.finrank k (groupCohomology A 0) : ℤ)) := rfl

variable (A : Rep.{u} k G)

/-- The $k$-dimension of $H^0(G, A)$ (`groupCohomology A 0`) equals the $k$-dimension of the
invariant submodule $A^G$ (`Representation.invariants`). -/
theorem finrank_groupCohomology_zero_eq_finrank_invariants :
    Module.finrank k (groupCohomology A 0) = Module.finrank k A.ρ.invariants :=
  (H0Iso A).toLinearEquiv.finrank_eq

/-- The kernel of the $1$-cocycle projection `H1π A : cocycles₁ A ⟶ groupCohomology A 1` is the
preimage of `coboundaries₁ A` under the subtype inclusion `cocycles₁ A ↪ (G → A)`. -/
theorem ker_H1π_eq_comap_coboundaries₁ :
    LinearMap.ker (H1π A).hom = (coboundaries₁ A).comap (cocycles₁ A).subtype := by
  ext x
  exact H1π_eq_zero_iff x

/-- The $k$-dimension of $\ker(\mathrm{H1\pi}_A)$ equals the $k$-dimension of the $1$-coboundary
submodule `coboundaries₁ A`. -/
theorem finrank_ker_H1π_eq_finrank_coboundaries₁ :
    Module.finrank k (LinearMap.ker (H1π A).hom) = Module.finrank k (coboundaries₁ A) := by
  rw [ker_H1π_eq_comap_coboundaries₁]
  exact (Submodule.comapSubtypeEquivOfLe (coboundaries₁_le_cocycles₁ A)).finrank_eq

/-- When the $1$-cocycle submodule `cocycles₁ A` is finite-dimensional over $k$, the first group
cohomology space `groupCohomology A 1` is finite-dimensional over $k$. -/
theorem finiteDimensional_groupCohomology_one_of_cocycles₁
    [FiniteDimensional k (cocycles₁ A)] :
    FiniteDimensional k (groupCohomology A 1) :=
  LinearMap.finiteDimensional_of_surjective (H1π A).hom
    (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective (H1π A)).mp inferInstance))

/-- When the $1$-cocycle submodule `cocycles₁ A` is finite-dimensional over $k$, the
$1$-coboundary submodule `coboundaries₁ A` is finite-dimensional over $k$. -/
theorem finiteDimensional_coboundaries₁_of_cocycles₁
    [FiniteDimensional k (cocycles₁ A)] :
    FiniteDimensional k (coboundaries₁ A) :=
  Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe (coboundaries₁_le_cocycles₁ A))

/-- Rank-nullity identity for the $1$-cocycle quotient projection
$\pi_1 : Z^1(G, A) \twoheadrightarrow H^1(G, A)$ when $Z^1(G, A)$ is finite-dimensional:
$\dim_k H^1(G, A) + \dim_k B^1(G, A) = \dim_k Z^1(G, A)$. -/
theorem finrank_groupCohomology_one_add_finrank_coboundaries₁
    [FiniteDimensional k (cocycles₁ A)] :
    Module.finrank k (groupCohomology A 1) + Module.finrank k (coboundaries₁ A) =
      Module.finrank k (cocycles₁ A) := by
  have hsurj : Function.Surjective (H1π A).hom :=
    (ModuleCat.epi_iff_surjective (H1π A)).mp inferInstance
  have hrange : LinearMap.range (H1π A).hom = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (H1π A).hom
  rw [hrange, finrank_top, finrank_ker_H1π_eq_finrank_coboundaries₁] at hrn
  exact hrn

end LocalHomologicalInvariants

section FiniteDimensionalLocalRankNullity

universe u

open groupCohomology

variable {k G : Type u} [Field k] [Group G] (A : Rep.{u} k G) [FiniteDimensional k A.V]

/-- For any finite-dimensional representation $A : \mathrm{Rep}\,k\,G$, the $0$-th group
cohomology space `groupCohomology A 0` is finite-dimensional over $k$. -/
theorem finiteDimensional_groupCohomology_zero_of_finiteDimensional :
    FiniteDimensional k (groupCohomology A 0) :=
  Module.Finite.equiv (H0Iso A).toLinearEquiv.symm

/-- For any finite-dimensional representation $A : \mathrm{Rep}\,k\,G$, the $1$-coboundary
submodule `coboundaries₁ A` is finite-dimensional over $k$. -/
theorem finiteDimensional_coboundaries₁_of_finiteDimensional_V :
    FiniteDimensional k (coboundaries₁ A) :=
  LinearMap.finiteDimensional_range (d₀₁ A).hom

/-- For any finite-dimensional representation $A : \mathrm{Rep}\,k\,G$, the $0$-th group cohomology
dimension satisfies $\dim_k H^0(G, A) \le \dim_k A$. -/
theorem finrank_groupCohomology_zero_le :
    Module.finrank k (groupCohomology A 0) ≤ Module.finrank k A.V := by
  rw [finrank_groupCohomology_zero_eq_finrank_invariants]
  exact Submodule.finrank_le A.ρ.invariants

/-- Rank-nullity identity for the $0$-th group cohomology differential
$d_{0,1} : A \to (G \to A)$ on a finite-dimensional representation $A$:
$\dim_k B^1(G, A) + \dim_k H^0(G, A) = \dim_k A$. -/
theorem finrank_coboundaries₁_add_finrank_groupCohomology_zero :
    Module.finrank k (coboundaries₁ A) + Module.finrank k (groupCohomology A 0) =
      Module.finrank k A.V := by
  rw [finrank_groupCohomology_zero_eq_finrank_invariants, ← d₀₁_ker_eq_invariants]
  exact LinearMap.finrank_range_add_finrank_ker (d₀₁ A).hom

/-- For any finite-dimensional representation $A : \mathrm{Rep}\,k\,G$, the coboundary dimension
$\dim_k A - \dim_k H^0(G, A)$ is non-negative, so $\dim_k H^1(G, A) \le z^1(G, A)$ in
$\mathbb{Z}$. -/
theorem finrank_groupCohomology_one_le_cocycleOneFormula :
    (Module.finrank k (groupCohomology A 1) : ℤ) ≤ cocycleOneFormula A := by
  have hle : (Module.finrank k (groupCohomology A 0) : ℤ) ≤ (Module.finrank k A.V : ℤ) :=
    Nat.cast_le.mpr (finrank_groupCohomology_zero_le A)
  rw [cocycleOneFormula_apply]
  linarith

/-- For any finite-dimensional representation $A : \mathrm{Rep}\,k\,G$, `cocycleOneFormula A` is
non-negative. -/
theorem cocycleOneFormula_nonneg : 0 ≤ cocycleOneFormula A :=
  (Nat.cast_nonneg _).trans (finrank_groupCohomology_one_le_cocycleOneFormula A)

/-- Exact-sequence dimension identity
$\dim_k Z^1(G, A) + \dim_k H^0(G, A) = \dim_k H^1(G, A) + \dim_k A$ derived from
$0 \to H^0(G, A) \to A \xrightarrow{d_{0,1}} Z^1(G, A) \xrightarrow{\pi_1} H^1(G, A) \to 0$ when
both $A$ and $Z^1(G, A)$ are finite-dimensional over $k$. -/
theorem finrank_cocycles₁_add_finrank_groupCohomology_zero
    [FiniteDimensional k (cocycles₁ A)] :
    Module.finrank k (cocycles₁ A) + Module.finrank k (groupCohomology A 0) =
      Module.finrank k (groupCohomology A 1) + Module.finrank k A.V := by
  have h1 := finrank_coboundaries₁_add_finrank_groupCohomology_zero A
  have h2 := finrank_groupCohomology_one_add_finrank_coboundaries₁ A
  omega

/-- For any finite-dimensional representation $A : \mathrm{Rep}\,k\,G$ with finite-dimensional
$1$-cocycle space `cocycles₁ A`, the integer-cast dimension $(\dim_k Z^1(G, A) : \mathbb{Z})$
equals `cocycleOneFormula A`. -/
theorem natCast_finrank_cocycles₁_eq_cocycleOneFormula
    [FiniteDimensional k (cocycles₁ A)] :
    (Module.finrank k (cocycles₁ A) : ℤ) = cocycleOneFormula A := by
  have h := finrank_cocycles₁_add_finrank_groupCohomology_zero A
  rw [cocycleOneFormula_apply]
  omega

/-- For any finite-dimensional representation $A : \mathrm{Rep}\,k\,G$ of a finite group $G$,
$(\dim_k Z^1(G, A) : \mathbb{Z})$ equals `cocycleOneFormula A`. -/
theorem natCast_finrank_cocycles₁_eq_cocycleOneFormula_of_finite [Finite G] :
    (Module.finrank k (cocycles₁ A) : ℤ) = cocycleOneFormula A :=
  natCast_finrank_cocycles₁_eq_cocycleOneFormula A

end FiniteDimensionalLocalRankNullity

section TateDualityAndLocalEulerPoincare

universe u

open CategoryTheory groupCohomology

variable {k G : Type u} [Field k] [Group G]

/-- Mixin class asserting Tate local duality in dimension form for a $k$-linear representation
$A : \mathrm{Rep}\,k\,G$ with dual representation $A_{\mathrm{dual}}$: both $H^2(G, A)$ and
$H^0(G, A_{\mathrm{dual}})$ are finite-dimensional over $k$ and
$\dim_k H^2(G, A) = \dim_k H^0(G, A_{\mathrm{dual}})$. -/
class SatisfiesTateLocalDuality (A dualTwist : Rep.{u} k G) : Prop where
  /-- Finite-dimensionality of the second group cohomology space $H^2(G, A)$ over $k$. -/
  finiteDimensional_h2 : FiniteDimensional k (groupCohomology A 2)
  /-- Finite-dimensionality of the zeroth group cohomology space $H^0(G, A_{\mathrm{dual}})$
  over $k$. -/
  finiteDimensional_h0_dual : FiniteDimensional k (groupCohomology dualTwist 0)
  /-- Equality of the second cohomology dimension of $A$ and the zeroth cohomology dimension of
  $A_{\mathrm{dual}}$. -/
  finrank_h2_eq_finrank_h0_dual :
    Module.finrank k (groupCohomology A 2) = Module.finrank k (groupCohomology dualTwist 0)

/-- Equivalence unfolding `GaloisCohomology.SatisfiesTateLocalDuality` into its
finite-dimensionality guards and dimension equality. -/
@[simp, grind =]
lemma satisfiesTateLocalDuality_iff (A dualTwist : Rep.{u} k G) :
    SatisfiesTateLocalDuality A dualTwist ↔
      FiniteDimensional k (groupCohomology A 2) ∧
        FiniteDimensional k (groupCohomology dualTwist 0) ∧
        Module.finrank k (groupCohomology A 2) =
          Module.finrank k (groupCohomology dualTwist 0) :=
  ⟨fun h ↦ ⟨h.finiteDimensional_h2, h.finiteDimensional_h0_dual,
    h.finrank_h2_eq_finrank_h0_dual⟩,
    fun ⟨h2, h0, heq⟩ ↦ ⟨h2, h0, heq⟩⟩

/-- Constructs `SatisfiesTateLocalDuality A dualTwist` from finite-dimensionality of $H^2(G, A)$
and $H^0(G, A_{\mathrm{dual}})$ together with equality of their $k$-dimensions. -/
theorem SatisfiesTateLocalDuality.of_finrank_eq {A dualTwist : Rep.{u} k G}
    [h2 : FiniteDimensional k (groupCohomology A 2)]
    [h0 : FiniteDimensional k (groupCohomology dualTwist 0)]
    (heq : Module.finrank k (groupCohomology A 2) =
      Module.finrank k (groupCohomology dualTwist 0)) :
    SatisfiesTateLocalDuality A dualTwist :=
  ⟨h2, h0, heq⟩

/-- Under `SatisfiesTateLocalDuality A dualTwist`, the invariant submodule $(A_{\mathrm{dual}})^G$
is finite-dimensional over $k$. -/
theorem SatisfiesTateLocalDuality.finiteDimensional_invariants_dual
    {A dualTwist : Rep.{u} k G} [h : SatisfiesTateLocalDuality A dualTwist] :
    FiniteDimensional k dualTwist.ρ.invariants := by
  have : FiniteDimensional k (groupCohomology dualTwist 0) := h.finiteDimensional_h0_dual
  exact Module.Finite.equiv (H0Iso dualTwist).toLinearEquiv

/-- Characterization of `GaloisCohomology.SatisfiesTateLocalDuality` in terms of the invariant
submodule `dualTwist.ρ.invariants`. -/
theorem satisfiesTateLocalDuality_iff_invariants (A dualTwist : Rep.{u} k G) :
    SatisfiesTateLocalDuality A dualTwist ↔
      FiniteDimensional k (groupCohomology A 2) ∧
        FiniteDimensional k dualTwist.ρ.invariants ∧
        Module.finrank k (groupCohomology A 2) =
          Module.finrank k dualTwist.ρ.invariants := by
  rw [satisfiesTateLocalDuality_iff, finrank_groupCohomology_zero_eq_finrank_invariants]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    Module.Finite.equiv_iff (H0Iso dualTwist).toLinearEquiv

/-- Under Tate local duality on a finite-dimensional dual representation `dualTwist`,
$\dim_k H^2(G, A) \le \dim_k A_{\mathrm{dual}}$. -/
theorem finrank_groupCohomology_two_le_of_tateLocalDuality (A dualTwist : Rep.{u} k G)
    [FiniteDimensional k dualTwist.V] [SatisfiesTateLocalDuality A dualTwist] :
    Module.finrank k (groupCohomology A 2) ≤ Module.finrank k dualTwist.V := by
  rw [SatisfiesTateLocalDuality.finrank_h2_eq_finrank_h0_dual (A := A) (dualTwist := dualTwist),
    finrank_groupCohomology_zero_eq_finrank_invariants]
  exact Submodule.finrank_le dualTwist.ρ.invariants

/-- Mixin class asserting Tate's local Euler–Poincaré characteristic formula for a
finite-dimensional $k$-linear representation $A : \mathrm{Rep}\,k\,G$ with finite-dimensional
$H^1(G, A)$ and $H^2(G, A)$ at local degree $d_v \in \mathbb{N}$:
$\dim_k H^1(G, A) - \dim_k H^0(G, A) - \dim_k H^2(G, A) = d_v \cdot \dim_k A$ in $\mathbb{Z}$. -/
class SatisfiesLocalEulerPoincare (A : Rep.{u} k G) (localDegree : ℕ) : Prop where
  /-- Finite-dimensionality of the underlying representation space $A$ over $k$. -/
  finiteDimensional_V : FiniteDimensional k A.V
  /-- Finite-dimensionality of the first group cohomology space $H^1(G, A)$ over $k$. -/
  finiteDimensional_h1 : FiniteDimensional k (groupCohomology A 1)
  /-- Finite-dimensionality of the second group cohomology space $H^2(G, A)$ over $k$. -/
  finiteDimensional_h2 : FiniteDimensional k (groupCohomology A 2)
  /-- Tate's local Euler–Poincaré dimension identity in $\mathbb{Z}$. -/
  h1_sub_h0_sub_h2_eq :
    (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 0) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) =
      (localDegree : ℤ) * (Module.finrank k A.V : ℤ)

/-- Under `SatisfiesLocalEulerPoincare A localDegree`, the zeroth group cohomology space
$H^0(G, A)$ is finite-dimensional over $k$. -/
theorem SatisfiesLocalEulerPoincare.finiteDimensional_h0
    {A : Rep.{u} k G} {localDegree : ℕ} [h : SatisfiesLocalEulerPoincare A localDegree] :
    FiniteDimensional k (groupCohomology A 0) := by
  have : FiniteDimensional k A.V := h.finiteDimensional_V
  exact finiteDimensional_groupCohomology_zero_of_finiteDimensional A

/-- Constructs `SatisfiesLocalEulerPoincare A localDegree` from finite-dimensionality of $A$,
$H^1(G, A)$, and $H^2(G, A)$ together with the local Euler–Poincaré dimension identity. -/
theorem SatisfiesLocalEulerPoincare.of_eq {A : Rep.{u} k G} {localDegree : ℕ}
    [hV : FiniteDimensional k A.V]
    [h1 : FiniteDimensional k (groupCohomology A 1)]
    [h2 : FiniteDimensional k (groupCohomology A 2)]
    (heq : (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 0) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) =
      (localDegree : ℤ) * (Module.finrank k A.V : ℤ)) :
    SatisfiesLocalEulerPoincare A localDegree :=
  ⟨hV, h1, h2, heq⟩

/-- Equivalence unfolding `GaloisCohomology.SatisfiesLocalEulerPoincare` into its
finite-dimensionality guards and Euler–Poincaré identity. -/
@[simp, grind =]
lemma satisfiesLocalEulerPoincare_iff (A : Rep.{u} k G) (localDegree : ℕ) :
    SatisfiesLocalEulerPoincare A localDegree ↔
      FiniteDimensional k A.V ∧
        FiniteDimensional k (groupCohomology A 1) ∧
        FiniteDimensional k (groupCohomology A 2) ∧
        (Module.finrank k (groupCohomology A 1) : ℤ) -
          (Module.finrank k (groupCohomology A 0) : ℤ) -
          (Module.finrank k (groupCohomology A 2) : ℤ) =
          (localDegree : ℤ) * (Module.finrank k A.V : ℤ) :=
  ⟨fun h ↦ ⟨h.finiteDimensional_V, h.finiteDimensional_h1, h.finiteDimensional_h2,
    h.h1_sub_h0_sub_h2_eq⟩,
    fun ⟨hV, h1, h2, heq⟩ ↦ ⟨hV, h1, h2, heq⟩⟩

/-- Alternating-sign characterization of `GaloisCohomology.SatisfiesLocalEulerPoincare`:
$A$, $H^1(G, A)$, and $H^2(G, A)$ are finite-dimensional over $k$ and
$\dim_k H^0(G, A) - \dim_k H^1(G, A) + \dim_k H^2(G, A) = - d_v \cdot \dim_k A$. -/
theorem satisfiesLocalEulerPoincare_iff_alt (A : Rep.{u} k G) (localDegree : ℕ) :
    SatisfiesLocalEulerPoincare A localDegree ↔
      FiniteDimensional k A.V ∧
        FiniteDimensional k (groupCohomology A 1) ∧
        FiniteDimensional k (groupCohomology A 2) ∧
        (Module.finrank k (groupCohomology A 0) : ℤ) -
          (Module.finrank k (groupCohomology A 1) : ℤ) +
          (Module.finrank k (groupCohomology A 2) : ℤ) =
          -(localDegree : ℤ) * (Module.finrank k A.V : ℤ) := by
  rw [satisfiesLocalEulerPoincare_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Characterization of `GaloisCohomology.SatisfiesLocalEulerPoincare` in terms of
`GaloisCohomology.localEulerPoincareChar`: $A$, $H^1(G, A)$, and $H^2(G, A)$ are
finite-dimensional over $k$ and $\chi(G, A) = - d_v \cdot \dim_k A$. -/
theorem satisfiesLocalEulerPoincare_iff_localEulerPoincareChar
    (A : Rep.{u} k G) (localDegree : ℕ) :
    SatisfiesLocalEulerPoincare A localDegree ↔
      FiniteDimensional k A.V ∧
        FiniteDimensional k (groupCohomology A 1) ∧
        FiniteDimensional k (groupCohomology A 2) ∧
        localEulerPoincareChar A = -(localDegree : ℤ) * (Module.finrank k A.V : ℤ) :=
  satisfiesLocalEulerPoincare_iff_alt A localDegree

end TateDualityAndLocalEulerPoincare

section GlobalArchimedeanDefects

universe u

variable {k G Gv : Type u} [Field k] [Group G] [Group Gv]

/-- The signed integer archimedean Euler–Poincaré defect
$\delta_\infty^{\mathbb{Z}}(A, f, d_{F^+}) := d_{F^+}(\dim_k A - \dim_k (f^* A)^{G_v}) \in
\mathbb{Z}$ of a representation $A : \mathrm{Rep}\,k\,G$ along a group homomorphism
$f : G_v \to* G$ at real place count $d_{F^+} \in \mathbb{N}$. -/
noncomputable def signedArchimedeanDefect (A : Rep.{u} k G) (f : Gv →* G)
    (realPlaceCount : ℕ) : ℤ :=
  (realPlaceCount : ℤ) *
    ((Module.finrank k A.V : ℤ) -
      (Module.finrank k (Representation.invariants (A.ρ.comp f)) : ℤ))

/-- Definitional unfolding of `GaloisCohomology.signedArchimedeanDefect`. -/
lemma signedArchimedeanDefect_def :
    signedArchimedeanDefect.{u} (k := k) (G := G) (Gv := Gv) =
      fun (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ) ↦
        (realPlaceCount : ℤ) *
          ((Module.finrank k A.V : ℤ) -
            (Module.finrank k (Representation.invariants (A.ρ.comp f)) : ℤ)) := rfl

/-- Pointwise evaluation of `GaloisCohomology.signedArchimedeanDefect`. -/
@[simp, grind =]
lemma signedArchimedeanDefect_apply (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ) :
    signedArchimedeanDefect A f realPlaceCount =
      (realPlaceCount : ℤ) *
        ((Module.finrank k A.V : ℤ) -
          (Module.finrank k (Representation.invariants (A.ρ.comp f)) : ℤ)) := rfl

/-- The natural-number archimedean Euler–Poincaré defect
$\delta_\infty(A, f, d_{F^+}) := d_{F^+} (\dim_k A - \dim_k (f^* A)^{G_v}) \in \mathbb{N}$ of
$A : \mathrm{Rep}\,k\,G$ along $f : G_v \to* G$, which casts without truncation to
`signedArchimedeanDefect` when $A$ is finite-dimensional (`natCast_archimedeanDefect`). -/
noncomputable def archimedeanDefect (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ) : ℕ :=
  realPlaceCount *
    (Module.finrank k A.V - Module.finrank k (Representation.invariants (A.ρ.comp f)))

/-- Definitional unfolding of `GaloisCohomology.archimedeanDefect`. -/
lemma archimedeanDefect_def :
    archimedeanDefect.{u} (k := k) (G := G) (Gv := Gv) =
      fun (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ) ↦
        realPlaceCount *
          (Module.finrank k A.V -
            Module.finrank k (Representation.invariants (A.ρ.comp f))) := rfl

/-- Pointwise evaluation of `GaloisCohomology.archimedeanDefect`. -/
@[simp, grind =]
lemma archimedeanDefect_apply (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ) :
    archimedeanDefect A f realPlaceCount =
      realPlaceCount *
        (Module.finrank k A.V -
          Module.finrank k (Representation.invariants (A.ρ.comp f))) := rfl

/-- Global $G$-invariants $A^G$ form a $k$-submodule of the pulled-back $G_v$-invariants
$(f^* A)^{G_v}$ along any group homomorphism $f : G_v \to* G$. -/
theorem invariants_le_comp_invariants (A : Rep.{u} k G) (f : Gv →* G) :
    A.ρ.invariants ≤ Representation.invariants (A.ρ.comp f) :=
  fun _ hx g ↦ hx (f g)

end GlobalArchimedeanDefects

section FiniteDimensionalGlobalDefects

universe u

variable {k G Gv : Type u} [Field k] [Group G] [Group Gv] (A : Rep.{u} k G) (f : Gv →* G)
  [FiniteDimensional k A.V]

/-- For any finite-dimensional representation $A : \mathrm{Rep}\,k\,G$ and homomorphism
$f : G_v \to* G$, $\dim_k H^0(G, A) \le \dim_k (f^* A)^{G_v}$. -/
theorem finrank_groupCohomology_zero_le_finrank_comp_invariants :
    Module.finrank k (groupCohomology A 0) ≤
      Module.finrank k (Representation.invariants (A.ρ.comp f)) := by
  rw [finrank_groupCohomology_zero_eq_finrank_invariants]
  exact Submodule.finrank_mono (invariants_le_comp_invariants A f)

/-- For any finite-dimensional representation $A : \mathrm{Rep}\,k\,G$ and homomorphism
$f : G_v \to* G$, the pulled-back invariant subspace satisfies
$\dim_k (f^* A)^{G_v} \le \dim_k A$. -/
theorem finrank_comp_invariants_le :
    Module.finrank k (Representation.invariants (A.ρ.comp f)) ≤ Module.finrank k A.V :=
  Submodule.finrank_le _

/-- For any finite-dimensional representation $A : \mathrm{Rep}\,k\,G$ and homomorphism
$f : G_v \to* G$, the invariant codimension $\dim_k A - \dim_k (f^* A)^{G_v}$ is non-negative in
$\mathbb{Z}$. -/
theorem sub_finrank_comp_invariants_nonneg :
    0 ≤ (Module.finrank k A.V : ℤ) -
      (Module.finrank k (Representation.invariants (A.ρ.comp f)) : ℤ) :=
  sub_nonneg.mpr (Nat.cast_le.mpr (finrank_comp_invariants_le A f))

/-- For any finite-dimensional representation $A : \mathrm{Rep}\,k\,G$, casting
`archimedeanDefect A f realPlaceCount` to $\mathbb{Z}$ equals
`signedArchimedeanDefect A f realPlaceCount` without natural-number subtraction truncation. -/
theorem natCast_archimedeanDefect (realPlaceCount : ℕ) :
    (archimedeanDefect A f realPlaceCount : ℤ) = signedArchimedeanDefect A f realPlaceCount := by
  rw [archimedeanDefect_apply, signedArchimedeanDefect_apply, Nat.cast_mul,
    Nat.cast_sub (finrank_comp_invariants_le A f)]

end FiniteDimensionalGlobalDefects

section GlobalEulerPoincareClass

universe u

open CategoryTheory groupCohomology

variable {k G Gv : Type u} [Field k] [Group G] [Group Gv]

/-- Mixin class asserting the global Euler–Poincaré characteristic formula for a
finite-dimensional global representation $A : \mathrm{Rep}\,k\,G$ with finite-dimensional
$H^1(G, A)$ and $H^2(G, A)$, decomposition homomorphism $f : G_v \to* G$, and real place count
$d_{F^+} \in \mathbb{N}$:
$\dim_k H^1(G, A) - \dim_k H^2(G, A) - \dim_k H^0(G, A) = d_{F^+}(\dim_k A - \dim_k (f^* A)^{G_v})$
in $\mathbb{Z}$. -/
class SatisfiesGlobalEulerPoincare (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ) :
    Prop where
  /-- Finite-dimensionality of the underlying representation space $A$ over $k$. -/
  finiteDimensional_V : FiniteDimensional k A.V
  /-- Finite-dimensionality of the first group cohomology space $H^1(G, A)$ over $k$. -/
  finiteDimensional_h1 : FiniteDimensional k (groupCohomology A 1)
  /-- Finite-dimensionality of the second group cohomology space $H^2(G, A)$ over $k$. -/
  finiteDimensional_h2 : FiniteDimensional k (groupCohomology A 2)
  /-- Global Euler–Poincaré dimension identity in $\mathbb{Z}$. -/
  h1_sub_h2_sub_h0_eq :
    (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) -
      (Module.finrank k (groupCohomology A 0) : ℤ) =
      (realPlaceCount : ℤ) *
        ((Module.finrank k A.V : ℤ) -
          (Module.finrank k (Representation.invariants (A.ρ.comp f)) : ℤ))

/-- Under `SatisfiesGlobalEulerPoincare A f realPlaceCount`, the zeroth group cohomology space
$H^0(G, A)$ is finite-dimensional over $k$. -/
theorem SatisfiesGlobalEulerPoincare.finiteDimensional_h0
    {A : Rep.{u} k G} {f : Gv →* G} {realPlaceCount : ℕ}
    [h : SatisfiesGlobalEulerPoincare A f realPlaceCount] :
    FiniteDimensional k (groupCohomology A 0) := by
  have : FiniteDimensional k A.V := h.finiteDimensional_V
  exact finiteDimensional_groupCohomology_zero_of_finiteDimensional A

/-- Under `SatisfiesGlobalEulerPoincare A f realPlaceCount`, the pulled-back invariant submodule
$(f^* A)^{G_v}$ is finite-dimensional over $k$. -/
theorem SatisfiesGlobalEulerPoincare.finiteDimensional_comp_invariants
    {A : Rep.{u} k G} {f : Gv →* G} {realPlaceCount : ℕ}
    [h : SatisfiesGlobalEulerPoincare A f realPlaceCount] :
    FiniteDimensional k (Representation.invariants (A.ρ.comp f)) := by
  have : FiniteDimensional k A.V := h.finiteDimensional_V
  infer_instance

/-- Constructs `SatisfiesGlobalEulerPoincare A f realPlaceCount` from finite-dimensionality of
$A$, $H^1(G, A)$, and $H^2(G, A)$ together with the global Euler–Poincaré dimension identity. -/
theorem SatisfiesGlobalEulerPoincare.of_eq
    {A : Rep.{u} k G} {f : Gv →* G} {realPlaceCount : ℕ}
    [hV : FiniteDimensional k A.V]
    [h1 : FiniteDimensional k (groupCohomology A 1)]
    [h2 : FiniteDimensional k (groupCohomology A 2)]
    (heq : (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) -
      (Module.finrank k (groupCohomology A 0) : ℤ) =
      (realPlaceCount : ℤ) *
        ((Module.finrank k A.V : ℤ) -
          (Module.finrank k (Representation.invariants (A.ρ.comp f)) : ℤ))) :
    SatisfiesGlobalEulerPoincare A f realPlaceCount :=
  ⟨hV, h1, h2, heq⟩

/-- Equivalence unfolding `GaloisCohomology.SatisfiesGlobalEulerPoincare` into its
finite-dimensionality guards and global Euler–Poincaré identity. -/
@[simp, grind =]
lemma satisfiesGlobalEulerPoincare_iff
    (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ) :
    SatisfiesGlobalEulerPoincare A f realPlaceCount ↔
      FiniteDimensional k A.V ∧
        FiniteDimensional k (groupCohomology A 1) ∧
        FiniteDimensional k (groupCohomology A 2) ∧
        (Module.finrank k (groupCohomology A 1) : ℤ) -
          (Module.finrank k (groupCohomology A 2) : ℤ) -
          (Module.finrank k (groupCohomology A 0) : ℤ) =
          (realPlaceCount : ℤ) *
            ((Module.finrank k A.V : ℤ) -
              (Module.finrank k (Representation.invariants (A.ρ.comp f)) : ℤ)) :=
  ⟨fun h ↦ ⟨h.finiteDimensional_V, h.finiteDimensional_h1, h.finiteDimensional_h2,
    h.h1_sub_h2_sub_h0_eq⟩,
    fun ⟨hV, h1, h2, heq⟩ ↦ ⟨hV, h1, h2, heq⟩⟩

/-- Characterization of `GaloisCohomology.SatisfiesGlobalEulerPoincare` in terms of
`GaloisCohomology.signedArchimedeanDefect`. -/
theorem satisfiesGlobalEulerPoincare_iff_signedArchimedeanDefect
    (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ) :
    SatisfiesGlobalEulerPoincare A f realPlaceCount ↔
      FiniteDimensional k A.V ∧
        FiniteDimensional k (groupCohomology A 1) ∧
        FiniteDimensional k (groupCohomology A 2) ∧
        (Module.finrank k (groupCohomology A 1) : ℤ) -
          (Module.finrank k (groupCohomology A 2) : ℤ) -
          (Module.finrank k (groupCohomology A 0) : ℤ) =
          signedArchimedeanDefect A f realPlaceCount :=
  satisfiesGlobalEulerPoincare_iff A f realPlaceCount

/-- Characterization of `GaloisCohomology.SatisfiesGlobalEulerPoincare` in terms of the
natural-number defect `GaloisCohomology.archimedeanDefect`. -/
theorem satisfiesGlobalEulerPoincare_iff_archimedeanDefect
    (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ) :
    SatisfiesGlobalEulerPoincare A f realPlaceCount ↔
      FiniteDimensional k A.V ∧
        FiniteDimensional k (groupCohomology A 1) ∧
        FiniteDimensional k (groupCohomology A 2) ∧
        (Module.finrank k (groupCohomology A 1) : ℤ) -
          (Module.finrank k (groupCohomology A 2) : ℤ) -
          (Module.finrank k (groupCohomology A 0) : ℤ) =
          (archimedeanDefect A f realPlaceCount : ℤ) := by
  rw [satisfiesGlobalEulerPoincare_iff_signedArchimedeanDefect]
  refine and_congr_right fun hV ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have : FiniteDimensional k A.V := hV
  rw [natCast_archimedeanDefect]

end GlobalEulerPoincareClass

section RepresentationWitnesses

open CategoryTheory groupCohomology

private def cyclicGenTwo : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)

private lemma mem_zpowers_cyclicGenTwo (x : Multiplicative (ZMod 2)) :
    x ∈ Subgroup.zpowers cyclicGenTwo := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  refine ⟨k, ?_⟩
  change cyclicGenTwo ^ k = x
  rw [cyclicGenTwo, ← ofAdd_zsmul, zsmul_one, hk, ofAdd_toAdd]

private lemma finiteDimensional_cyclic_h1 {k : Type} [Field k]
    (A : Rep k (Multiplicative (ZMod 2))) [hV : FiniteDimensional k A.V] :
    FiniteDimensional k (groupCohomology A 1) := by
  have : FiniteDimensional k (Rep.FiniteCyclicGroup.subCompNormHom A cyclicGenTwo).X₂ := hV
  have : FiniteDimensional k (Rep.FiniteCyclicGroup.subCompNormHom A cyclicGenTwo).homology :=
    ShortComplex.finite_homology _
  exact Module.Finite.equiv
    (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A cyclicGenTwo
      mem_zpowers_cyclicGenTwo 1 (by decide)).toLinearEquiv.symm

private lemma finiteDimensional_cyclic_h2 {k : Type} [Field k]
    (A : Rep k (Multiplicative (ZMod 2))) [hV : FiniteDimensional k A.V] :
    FiniteDimensional k (groupCohomology A 2) := by
  have : FiniteDimensional k (Rep.FiniteCyclicGroup.normHomCompSub A cyclicGenTwo).X₂ := hV
  have : FiniteDimensional k (Rep.FiniteCyclicGroup.normHomCompSub A cyclicGenTwo).homology :=
    ShortComplex.finite_homology _
  exact Module.Finite.equiv
    (Rep.FiniteCyclicGroup.groupCohomologyIsoEven A cyclicGenTwo
      mem_zpowers_cyclicGenTwo 2 (by decide)).toLinearEquiv.symm

private lemma finrank_shortComplex_of_zero {k : Type} [Field k] (S : ShortComplex (ModuleCat k))
    [FiniteDimensional k S.X₂] (hf : S.f.hom = 0) (hg : S.g.hom = 0) :
    Module.finrank k S.homology = Module.finrank k S.X₂ := by
  have h := S.finrank_homology_add_finrank_range_f
  rw [hf, hg, LinearMap.range_zero, LinearMap.ker_zero, finrank_bot, finrank_top, add_zero] at h
  exact h

private noncomputable def trivRepF2CyclicTwo : Rep (ZMod 2) (Multiplicative (ZMod 2)) :=
  Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)

private lemma sub_eq_zero_trivRepF2CyclicTwo :
    (Rep.FiniteCyclicGroup.subCompNormHom trivRepF2CyclicTwo cyclicGenTwo).f.hom = 0 :=
  LinearMap.ext sub_self

private lemma norm_eq_zero_trivRepF2CyclicTwo :
    (Rep.FiniteCyclicGroup.subCompNormHom trivRepF2CyclicTwo cyclicGenTwo).g.hom = 0 := by
  apply LinearMap.ext
  intro (x : ZMod 2)
  change ∑ _g : Multiplicative (ZMod 2), x = 0
  revert x
  decide

private lemma finiteDimensional_trivRepF2CyclicTwo_V :
    FiniteDimensional (ZMod 2) trivRepF2CyclicTwo.V :=
  inferInstanceAs (FiniteDimensional (ZMod 2) (ZMod 2))

private lemma finiteDimensional_trivRepF2CyclicTwo_h0 :
    FiniteDimensional (ZMod 2) (groupCohomology trivRepF2CyclicTwo 0) := by
  have : FiniteDimensional (ZMod 2) trivRepF2CyclicTwo.V := finiteDimensional_trivRepF2CyclicTwo_V
  exact finiteDimensional_groupCohomology_zero_of_finiteDimensional trivRepF2CyclicTwo

private lemma finrank_trivRepF2CyclicTwo_V :
    Module.finrank (ZMod 2) trivRepF2CyclicTwo.V = 1 :=
  Module.finrank_self (ZMod 2)

private lemma finrank_trivRepF2CyclicTwo_h0 :
    Module.finrank (ZMod 2) (groupCohomology trivRepF2CyclicTwo 0) = 1 := by
  rw [finrank_groupCohomology_zero_eq_finrank_invariants]
  have htop : trivRepF2CyclicTwo.ρ.invariants = ⊤ := top_unique fun _ _ _ ↦ rfl
  rw [htop, finrank_top, finrank_trivRepF2CyclicTwo_V]

private lemma finrank_trivRepF2CyclicTwo_h1 :
    Module.finrank (ZMod 2) (groupCohomology trivRepF2CyclicTwo 1) = 1 := by
  have : FiniteDimensional (ZMod 2)
      (Rep.FiniteCyclicGroup.subCompNormHom trivRepF2CyclicTwo cyclicGenTwo).X₂ :=
    finiteDimensional_trivRepF2CyclicTwo_V
  rw [(Rep.FiniteCyclicGroup.groupCohomologyIsoOdd trivRepF2CyclicTwo cyclicGenTwo
    mem_zpowers_cyclicGenTwo 1 (by decide)).toLinearEquiv.finrank_eq,
    finrank_shortComplex_of_zero _ sub_eq_zero_trivRepF2CyclicTwo norm_eq_zero_trivRepF2CyclicTwo]
  exact Module.finrank_self (ZMod 2)

private lemma finrank_trivRepF2CyclicTwo_h2 :
    Module.finrank (ZMod 2) (groupCohomology trivRepF2CyclicTwo 2) = 1 := by
  have : FiniteDimensional (ZMod 2)
      (Rep.FiniteCyclicGroup.normHomCompSub trivRepF2CyclicTwo cyclicGenTwo).X₂ :=
    finiteDimensional_trivRepF2CyclicTwo_V
  rw [(Rep.FiniteCyclicGroup.groupCohomologyIsoEven trivRepF2CyclicTwo cyclicGenTwo
    mem_zpowers_cyclicGenTwo 2 (by decide)).toLinearEquiv.finrank_eq,
    finrank_shortComplex_of_zero _ norm_eq_zero_trivRepF2CyclicTwo sub_eq_zero_trivRepF2CyclicTwo]
  exact Module.finrank_self (ZMod 2)

private noncomputable def coindRepF2CyclicTwo : Rep (ZMod 2) (Multiplicative (ZMod 2)) :=
  Rep.coind (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype
    (Rep.trivial (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2))) (ZMod 2))

private lemma nontrivial_coindRepF2CyclicTwo : Nontrivial coindRepF2CyclicTwo.V := by
  refine ⟨⟨0, Submodule.zero_mem _⟩,
    ⟨fun _ ↦ 1, by simp [Representation.mem_coindV]⟩, fun h ↦ ?_⟩
  exact zero_ne_one (congrArg (fun x : coindRepF2CyclicTwo.V ↦ x.1 1) h)

private lemma finrank_coindRepF2CyclicTwo_h2 :
    Module.finrank (ZMod 2) (groupCohomology coindRepF2CyclicTwo 2) = 0 := by
  have hzero : Limits.IsZero (groupCohomology coindRepF2CyclicTwo 2) :=
    (isZero_groupCohomology_succ_of_subsingleton
      (Rep.trivial (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2))) (ZMod 2)) 1).of_iso
      (groupCohomology.coindIso _ 2)
  exact ModuleCat.finrank_eq_zero_of_isZero hzero

private def signRepHomF3 : Multiplicative (ZMod 2) →* (ZMod 3 →ₗ[ZMod 3] ZMod 3) where
  toFun g := if Multiplicative.toAdd g = 0 then LinearMap.id else -LinearMap.id
  map_one' := rfl
  map_mul' a b := by ext; revert a b; decide

private def signRepF3 : Rep (ZMod 3) (Multiplicative (ZMod 2)) :=
  Rep.of signRepHomF3

private lemma signRepF3_invariants_eq_bot : signRepF3.ρ.invariants = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦ by
    have hneg : ∀ y : ZMod 3, -y = y → y = 0 := by decide
    exact (Submodule.mem_bot (R := ZMod 3)).mpr (hneg x (hx cyclicGenTwo))

private lemma signRepF3_sub_apply (x : ZMod 3) :
    (signRepF3.applyAsHom cyclicGenTwo - 𝟙 signRepF3).hom x = x := by
  change signRepHomF3 cyclicGenTwo x - x = x
  revert x
  decide

private lemma finiteDimensional_signRepF3_V :
    FiniteDimensional (ZMod 3) signRepF3.V :=
  inferInstanceAs (FiniteDimensional (ZMod 3) (ZMod 3))

private lemma finrank_signRepF3_V : Module.finrank (ZMod 3) signRepF3.V = 1 :=
  Module.finrank_self (ZMod 3)

private lemma finrank_signRepF3_invariants_id :
    Module.finrank (ZMod 3)
      (Representation.invariants (signRepF3.ρ.comp (MonoidHom.id (Multiplicative (ZMod 2))))) =
      0 := by
  have hcomp : signRepF3.ρ.comp (MonoidHom.id (Multiplicative (ZMod 2))) = signRepF3.ρ := rfl
  rw [hcomp, signRepF3_invariants_eq_bot, finrank_bot]

private lemma finrank_signRepF3_h0 :
    Module.finrank (ZMod 3) (groupCohomology signRepF3 0) = 0 := by
  rw [finrank_groupCohomology_zero_eq_finrank_invariants, signRepF3_invariants_eq_bot, finrank_bot]

private lemma finrank_signRepF3_h1 :
    Module.finrank (ZMod 3) (groupCohomology signRepF3 1) = 0 := by
  rw [(Rep.FiniteCyclicGroup.groupCohomologyIsoOdd signRepF3 cyclicGenTwo
    mem_zpowers_cyclicGenTwo 1 (by decide)).toLinearEquiv.finrank_eq]
  set S := Rep.FiniteCyclicGroup.subCompNormHom signRepF3 cyclicGenTwo
  have : FiniteDimensional (ZMod 3) S.X₂ := finiteDimensional_signRepF3_V
  have h := S.finrank_homology_add_finrank_range_f
  have hrange : LinearMap.range S.f.hom = ⊤ :=
    top_unique fun y _ ↦ ⟨y, signRepF3_sub_apply y⟩
  have hle : Module.finrank (ZMod 3) (LinearMap.ker S.g.hom) ≤ Module.finrank (ZMod 3) S.X₂ :=
    Submodule.finrank_le _
  rw [hrange, finrank_top] at h
  omega

private lemma finrank_signRepF3_h2 :
    Module.finrank (ZMod 3) (groupCohomology signRepF3 2) = 0 := by
  rw [(Rep.FiniteCyclicGroup.groupCohomologyIsoEven signRepF3 cyclicGenTwo
    mem_zpowers_cyclicGenTwo 2 (by decide)).toLinearEquiv.finrank_eq]
  set S := Rep.FiniteCyclicGroup.normHomCompSub signRepF3 cyclicGenTwo
  have : FiniteDimensional (ZMod 3) S.X₂ := finiteDimensional_signRepF3_V
  have h := S.finrank_homology_add_finrank_range_f
  have hker : LinearMap.ker S.g.hom = ⊥ :=
    eq_bot_iff.mpr fun y hy ↦ (Submodule.mem_bot (R := ZMod 3)).mpr
      ((signRepF3_sub_apply y).symm.trans (LinearMap.mem_ker.mp hy))
  rw [hker, finrank_bot] at h
  omega

/-- Positive representation witness: there exist a field $k$, a nontrivial group $G$, and a
nontrivial $k$-representation $A$ of $G$ satisfying `SatisfiesTateLocalDuality A A`. -/
theorem exists_nontrivial_satisfiesTateLocalDuality :
    ∃ (k G : Type) (hk : Field k) (hG : Group G) (A : @Rep.{0} k G hk.toSemiring hG.toMonoid),
      Nontrivial G ∧ Nontrivial A.V ∧ @SatisfiesTateLocalDuality k G hk hG A A := by
  refine ⟨ZMod 2, Multiplicative (ZMod 2), inferInstance, inferInstance,
    trivRepF2CyclicTwo, inferInstance, ?_, ?_⟩
  · exact inferInstanceAs (Nontrivial (ZMod 2))
  · have : FiniteDimensional (ZMod 2) trivRepF2CyclicTwo.V := finiteDimensional_trivRepF2CyclicTwo_V
    exact ⟨finiteDimensional_cyclic_h2 trivRepF2CyclicTwo, finiteDimensional_trivRepF2CyclicTwo_h0,
      finrank_trivRepF2CyclicTwo_h2.trans finrank_trivRepF2CyclicTwo_h0.symm⟩

/-- Negative representation witness: there exist a field $k$, a nontrivial group $G$, and
nontrivial $k$-representations $A, B$ of $G$ failing `SatisfiesTateLocalDuality A B`. -/
theorem exists_nontrivial_not_satisfiesTateLocalDuality :
    ∃ (k G : Type) (hk : Field k) (hG : Group G) (A B : @Rep.{0} k G hk.toSemiring hG.toMonoid),
      Nontrivial G ∧ Nontrivial A.V ∧ Nontrivial B.V ∧
        ¬ @SatisfiesTateLocalDuality k G hk hG A B := by
  refine ⟨ZMod 2, Multiplicative (ZMod 2), inferInstance, inferInstance,
    coindRepF2CyclicTwo, trivRepF2CyclicTwo, inferInstance, nontrivial_coindRepF2CyclicTwo,
    ?_, ?_⟩
  · exact inferInstanceAs (Nontrivial (ZMod 2))
  · intro h
    have heq := h.finrank_h2_eq_finrank_h0_dual
    rw [finrank_coindRepF2CyclicTwo_h2, finrank_trivRepF2CyclicTwo_h0] at heq
    exact zero_ne_one heq

/-- Positive representation witness: there exist a field $k$, a nontrivial group $G$, a
nontrivial $k$-representation $A$ of $G$, and a local degree $d \in \mathbb{N}$ satisfying
`SatisfiesLocalEulerPoincare A d`. -/
theorem exists_nontrivial_satisfiesLocalEulerPoincare :
    ∃ (k G : Type) (hk : Field k) (hG : Group G) (A : @Rep.{0} k G hk.toSemiring hG.toMonoid)
      (d : ℕ), Nontrivial G ∧ Nontrivial A.V ∧ @SatisfiesLocalEulerPoincare k G hk hG A d := by
  refine ⟨ZMod 3, Multiplicative (ZMod 2), inferInstance, inferInstance,
    signRepF3, 0, inferInstance, ?_, ?_⟩
  · exact inferInstanceAs (Nontrivial (ZMod 3))
  · have : FiniteDimensional (ZMod 3) signRepF3.V := finiteDimensional_signRepF3_V
    refine ⟨this, finiteDimensional_cyclic_h1 signRepF3, finiteDimensional_cyclic_h2 signRepF3, ?_⟩
    rw [finrank_signRepF3_h1, finrank_signRepF3_h0, finrank_signRepF3_h2, finrank_signRepF3_V]
    decide

/-- Negative representation witness: there exist a field $k$, a nontrivial group $G$, a
nontrivial $k$-representation $A$ of $G$, and a local degree $d \in \mathbb{N}$ failing
`SatisfiesLocalEulerPoincare A d`. -/
theorem exists_nontrivial_not_satisfiesLocalEulerPoincare :
    ∃ (k G : Type) (hk : Field k) (hG : Group G) (A : @Rep.{0} k G hk.toSemiring hG.toMonoid)
      (d : ℕ), Nontrivial G ∧ Nontrivial A.V ∧ ¬ @SatisfiesLocalEulerPoincare k G hk hG A d := by
  refine ⟨ZMod 2, Multiplicative (ZMod 2), inferInstance, inferInstance,
    trivRepF2CyclicTwo, 1, inferInstance, ?_, ?_⟩
  · exact inferInstanceAs (Nontrivial (ZMod 2))
  · intro h
    have heq := h.h1_sub_h0_sub_h2_eq
    rw [finrank_trivRepF2CyclicTwo_h1, finrank_trivRepF2CyclicTwo_h0,
      finrank_trivRepF2CyclicTwo_h2, finrank_trivRepF2CyclicTwo_V] at heq
    omega

/-- Positive representation witness: there exist a field $k$, nontrivial groups $G, G_v$, a
nontrivial $k$-representation $A$ of $G$, a homomorphism $f : G_v \to* G$, and $r \in \mathbb{N}$
satisfying `SatisfiesGlobalEulerPoincare A f r`. -/
theorem exists_nontrivial_satisfiesGlobalEulerPoincare :
    ∃ (k G Gv : Type) (hk : Field k) (hG : Group G) (hGv : Group Gv)
      (A : @Rep.{0} k G hk.toSemiring hG.toMonoid)
      (f : @MonoidHom Gv G hGv.toMulOne hG.toMulOne) (r : ℕ),
      Nontrivial G ∧ Nontrivial Gv ∧ Nontrivial A.V ∧
        @SatisfiesGlobalEulerPoincare k G Gv hk hG hGv A f r := by
  refine ⟨ZMod 3, Multiplicative (ZMod 2), Multiplicative (ZMod 2), inferInstance, inferInstance,
    inferInstance, signRepF3, MonoidHom.id _, 0, inferInstance, inferInstance, ?_, ?_⟩
  · exact inferInstanceAs (Nontrivial (ZMod 3))
  · have : FiniteDimensional (ZMod 3) signRepF3.V := finiteDimensional_signRepF3_V
    refine ⟨this, finiteDimensional_cyclic_h1 signRepF3, finiteDimensional_cyclic_h2 signRepF3, ?_⟩
    rw [finrank_signRepF3_h1, finrank_signRepF3_h2, finrank_signRepF3_h0, finrank_signRepF3_V,
      finrank_signRepF3_invariants_id]
    decide

/-- Negative representation witness: there exist a field $k$, nontrivial groups $G, G_v$, a
nontrivial $k$-representation $A$ of $G$, a homomorphism $f : G_v \to* G$, and $r \in \mathbb{N}$
failing `SatisfiesGlobalEulerPoincare A f r`. -/
theorem exists_nontrivial_not_satisfiesGlobalEulerPoincare :
    ∃ (k G Gv : Type) (hk : Field k) (hG : Group G) (hGv : Group Gv)
      (A : @Rep.{0} k G hk.toSemiring hG.toMonoid)
      (f : @MonoidHom Gv G hGv.toMulOne hG.toMulOne) (r : ℕ),
      Nontrivial G ∧ Nontrivial Gv ∧ Nontrivial A.V ∧
        ¬ @SatisfiesGlobalEulerPoincare k G Gv hk hG hGv A f r := by
  refine ⟨ZMod 3, Multiplicative (ZMod 2), Multiplicative (ZMod 2), inferInstance, inferInstance,
    inferInstance, signRepF3, MonoidHom.id _, 1, inferInstance, inferInstance, ?_, ?_⟩
  · exact inferInstanceAs (Nontrivial (ZMod 3))
  · intro h
    have heq := h.h1_sub_h2_sub_h0_eq
    rw [finrank_signRepF3_h1, finrank_signRepF3_h2, finrank_signRepF3_h0, finrank_signRepF3_V,
      finrank_signRepF3_invariants_id] at heq
    omega

end RepresentationWitnesses

end GaloisCohomology
