module

public import PaperLib.Algebra.Lie.OuterAction
public import PaperLib.RingTheory.OreLocalization.ConductorIdeal
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition

import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
import TauCeti.Algebra.Lie.UniversalEnveloping.Antipode
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Noetherian.Basic
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Noetherianity, Subalgebra Descent, and Abelian Enveloping Algebras

This module develops structural Noetherianity properties of universal enveloping algebras
`UniversalEnvelopingAlgebra R L` under standard Lean axioms:

1. **Opposite symmetry and left/right equivalence**: the principal anti-automorphism
   `UniversalEnvelopingAlgebra.antipodeEquiv` identifies `UniversalEnvelopingAlgebra R L` with its
   multiplicative opposite `(UniversalEnvelopingAlgebra R L)ᵐᵒᵖ`, establishing the equivalence
   between left Noetherianity (`IsNoetherianRing`) and right Noetherianity
   (`IsRightNoetherianRing`).
2. **Relative PBW retraction and Sierra–Walton subalgebra descent** (S. Sierra and C. Walton,
   *Adv. Math.* 262 (2014)): whenever a Lie subalgebra `B : LieSubalgebra R L` admits a
   complementary `R`-submodule `A` with both `A` and `B` free over `R`, projecting onto the
   degree-zero complement component of `LieSubalgebra.relativePBWBasis` yields a right
   `UniversalEnvelopingAlgebra R B`-linear retraction `relativePBWRetraction`. Consequently every
   left ideal `I` of `UniversalEnvelopingAlgebra R B` satisfies
   `Ideal.comap φ (Ideal.map φ I) = I` along `φ = map R B.incl`, transferring left and right
   Noetherianity from `UniversalEnvelopingAlgebra R L` to `UniversalEnvelopingAlgebra R B` (and
   hence to every Lie subalgebra and injective Lie homomorphic preimage over a field).
3. **Abelian characterization and witnesses** (R. K. Amayo and I. Stewart, *Infinite-Dimensional
   Lie Algebras*, Noordhoff (1974); J. Dixmier, *Enveloping Algebras*, AMS (1996)): over a field
   `K`, the enveloping algebra of an abelian Lie algebra `L` is Noetherian if and only if `L` is
   finite-dimensional, witnessed positively by `LieAlgebra.AbelianLie (Fin n → ℚ)` and negatively
   by `LieAlgebra.AbelianLie (ℕ →₀ ℚ)`.
4. **Amayo–Stewart / Sierra–Walton conjecture**: `LieAlgebra.EnvelopingNoetherianConjecture K`
   formulates the open conjecture that no infinite-dimensional Lie algebra over `K` has a
   Noetherian universal enveloping algebra.

## Main declarations

- **Opposite and two-sided Noetherianity**:
  `UniversalEnvelopingAlgebra.isNoetherianRing_mulOpposite_iff`,
  `UniversalEnvelopingAlgebra.isRightNoetherianRing_iff_isNoetherianRing`,
  `UniversalEnvelopingAlgebra.isRightNoetherianRing_of_isNoetherianRing`,
  `UniversalEnvelopingAlgebra.isNoetherianRing_of_isRightNoetherianRing`,
  `UniversalEnvelopingAlgebra.isNoetherianRing_and_isRightNoetherianRing_iff`.
- **Relative PBW retraction and ideal contraction**:
  `UniversalEnvelopingAlgebra.relativePBWRetraction`,
  `UniversalEnvelopingAlgebra.relativePBWRetraction_def`,
  `UniversalEnvelopingAlgebra.relativePBWRetraction_relativePBWBasis`,
  `UniversalEnvelopingAlgebra.relativePBWRetraction_pbwMonomial_mul_map`,
  `UniversalEnvelopingAlgebra.relativePBWRetraction_map`,
  `UniversalEnvelopingAlgebra.relativePBWRetraction_mul_map`,
  `UniversalEnvelopingAlgebra.comap_map_incl_eq_self`,
  `UniversalEnvelopingAlgebra.idealMapInclOrderEmbedding`,
  `UniversalEnvelopingAlgebra.idealMapInclOrderEmbedding_apply`.
- **Subalgebra and injective-homomorphism descent**:
  `UniversalEnvelopingAlgebra.isNoetherianRing_of_free_compl`,
  `UniversalEnvelopingAlgebra.isRightNoetherianRing_of_free_compl`,
  `UniversalEnvelopingAlgebra.isNoetherianRing_of_lieSubalgebra`,
  `UniversalEnvelopingAlgebra.isRightNoetherianRing_of_lieSubalgebra`,
  `UniversalEnvelopingAlgebra.isNoetherianRing_of_injective`,
  `UniversalEnvelopingAlgebra.isRightNoetherianRing_of_injective`.
- **Abelian characterization and witnesses**:
  `UniversalEnvelopingAlgebra.not_isNoetherianRing_of_isLieAbelian`,
  `UniversalEnvelopingAlgebra.not_isRightNoetherianRing_of_isLieAbelian`,
  `UniversalEnvelopingAlgebra.isNoetherianRing_iff_finiteDimensional_of_isLieAbelian`,
  `UniversalEnvelopingAlgebra.isNoetherianRing_and_isRightNoetherianRing_of_finiteDimensional`,
  `UniversalEnvelopingAlgebra.not_isNoetherianRing_abelianLie_finsupp_nat_rat`,
  `UniversalEnvelopingAlgebra.not_isRightNoetherianRing_abelianLie_finsupp_nat_rat`,
  `UniversalEnvelopingAlgebra.isNoetherianRing_abelianLie_fin_rat`.
- **Enveloping Noetherianity conjecture**:
  `LieAlgebra.EnvelopingNoetherianConjecture`,
  `LieAlgebra.envelopingNoetherianConjecture_def`,
  `LieAlgebra.envelopingNoetherianConjecture_iff`.
-/

public section

universe u v w w₁ w₂

namespace UniversalEnvelopingAlgebra

section Opposite

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The multiplicative opposite of `UniversalEnvelopingAlgebra R L` is left Noetherian if and only
if `UniversalEnvelopingAlgebra R L` itself is left Noetherian, via the principal anti-isomorphism
`antipodeEquiv`. -/
theorem isNoetherianRing_mulOpposite_iff :
    IsNoetherianRing (UniversalEnvelopingAlgebra R L)ᵐᵒᵖ ↔
      IsNoetherianRing (UniversalEnvelopingAlgebra R L) :=
  ⟨fun _ ↦ isNoetherianRing_of_ringEquiv _ (antipodeEquiv (L := L) R).symm.toRingEquiv,
    fun _ ↦ isNoetherianRing_of_ringEquiv _ (antipodeEquiv (L := L) R).toRingEquiv⟩

/-- The universal enveloping algebra `UniversalEnvelopingAlgebra R L` is right Noetherian if and
only if it is left Noetherian. -/
theorem isRightNoetherianRing_iff_isNoetherianRing :
    IsRightNoetherianRing (UniversalEnvelopingAlgebra R L) ↔
      IsNoetherianRing (UniversalEnvelopingAlgebra R L) := by
  rw [isRightNoetherianRing_iff_isNoetherianRing_mulOpposite, isNoetherianRing_mulOpposite_iff]

/-- Every left-Noetherian universal enveloping algebra is also right Noetherian. -/
theorem isRightNoetherianRing_of_isNoetherianRing
    [IsNoetherianRing (UniversalEnvelopingAlgebra R L)] :
    IsRightNoetherianRing (UniversalEnvelopingAlgebra R L) :=
  isRightNoetherianRing_iff_isNoetherianRing.mpr ‹_›

/-- Every right-Noetherian universal enveloping algebra is also left Noetherian. -/
theorem isNoetherianRing_of_isRightNoetherianRing
    (h : IsRightNoetherianRing (UniversalEnvelopingAlgebra R L)) :
    IsNoetherianRing (UniversalEnvelopingAlgebra R L) :=
  isRightNoetherianRing_iff_isNoetherianRing.mp h

/-- Two-sided Noetherianity of `UniversalEnvelopingAlgebra R L` is equivalent to left
Noetherianity alone. -/
theorem isNoetherianRing_and_isRightNoetherianRing_iff :
    IsNoetherianRing (UniversalEnvelopingAlgebra R L) ∧
        IsRightNoetherianRing (UniversalEnvelopingAlgebra R L) ↔
      IsNoetherianRing (UniversalEnvelopingAlgebra R L) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, isRightNoetherianRing_iff_isNoetherianRing.mpr h⟩⟩

end Opposite

section RelativeRetraction

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
  (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
  {ιA : Type w₁} {ιB : Type w₂} (bA : Module.Basis ιA R A) (bB : Module.Basis ιB R B)
  [LinearOrder ιA] [LinearOrder ιB]

/-- The `R`-linear retraction
`UniversalEnvelopingAlgebra R L →ₗ[R] UniversalEnvelopingAlgebra R B` projecting along the
positive-degree complement monomials of `B.relativePBWBasis hA bA bB`: each basis vector `(α, β)`
is sent to `bB.pbwBasis β` when `α = 0` and to `0` otherwise. -/
noncomputable def relativePBWRetraction :
    UniversalEnvelopingAlgebra R L →ₗ[R] UniversalEnvelopingAlgebra R B :=
  (B.relativePBWBasis hA bA bB).constr R
    (fun p ↦ if p.1 = 0 then bB.pbwBasis p.2 else 0)

theorem relativePBWRetraction_def :
    relativePBWRetraction B hA bA bB =
      (B.relativePBWBasis hA bA bB).constr R
        (fun p ↦ if p.1 = 0 then bB.pbwBasis p.2 else 0) := by
  rfl

/-- Evaluation of `relativePBWRetraction` on a relative PBW basis element `(α, β)`. -/
@[simp]
theorem relativePBWRetraction_relativePBWBasis (α : ιA →₀ ℕ) (β : ιB →₀ ℕ) :
    relativePBWRetraction B hA bA bB (B.relativePBWBasis hA bA bB (α, β)) =
      if α = 0 then bB.pbwBasis β else 0 := by
  simp [relativePBWRetraction]

/-- On the product of an ordered complement PBW monomial attached to `α` with the image of an
arbitrary `u : UniversalEnvelopingAlgebra R B`, `relativePBWRetraction` returns `u` when `α = 0`
and vanishes when `α ≠ 0`. -/
theorem relativePBWRetraction_pbwMonomial_mul_map
    (α : ιA →₀ ℕ) (u : UniversalEnvelopingAlgebra R B) :
    relativePBWRetraction B hA bA bB
      (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial R L (fun i ↦ (bA i : L))
        (α.toMultiset.sort (· ≤ ·)) *
          TauCeti.UniversalEnvelopingAlgebra.map R B.incl u) =
      if α = 0 then u else 0 := by
  let mα : UniversalEnvelopingAlgebra R L :=
    TauCeti.UniversalEnvelopingAlgebra.pbwMonomial R L (fun i ↦ (bA i : L))
      (α.toMultiset.sort (· ≤ ·))
  let lhs : UniversalEnvelopingAlgebra R B →ₗ[R] UniversalEnvelopingAlgebra R B :=
    (relativePBWRetraction B hA bA bB).comp
      ((LinearMap.mulLeft R mα).comp
        (TauCeti.UniversalEnvelopingAlgebra.map R B.incl).toLinearMap)
  let rhs : UniversalEnvelopingAlgebra R B →ₗ[R] UniversalEnvelopingAlgebra R B :=
    if α = 0 then LinearMap.id else 0
  have heq : lhs = rhs := by
    apply bB.pbwBasis.ext
    intro β
    dsimp [lhs, rhs, mα]
    rw [← B.relativePBWBasis_apply hA bA bB α β, relativePBWRetraction_relativePBWBasis]
    split_ifs <;> rfl
  have hu := LinearMap.congr_fun heq u
  dsimp [lhs, rhs, mα] at hu
  rw [hu]
  split_ifs <;> rfl

/-- `relativePBWRetraction` is a left inverse to `map R B.incl`. -/
@[simp]
theorem relativePBWRetraction_map (u : UniversalEnvelopingAlgebra R B) :
    relativePBWRetraction B hA bA bB (TauCeti.UniversalEnvelopingAlgebra.map R B.incl u) = u := by
  have h := relativePBWRetraction_pbwMonomial_mul_map B hA bA bB 0 u
  simpa [TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_nil] using h

/-- `relativePBWRetraction` is right `UniversalEnvelopingAlgebra R B`-linear along `map R B.incl`:
`π₀ (y * φ w) = π₀ y * w` for all `y ∈ U(L)` and `w ∈ U(B)`. -/
theorem relativePBWRetraction_mul_map
    (y : UniversalEnvelopingAlgebra R L) (w : UniversalEnvelopingAlgebra R B) :
    relativePBWRetraction B hA bA bB
      (y * TauCeti.UniversalEnvelopingAlgebra.map R B.incl w) =
      relativePBWRetraction B hA bA bB y * w := by
  let φ := TauCeti.UniversalEnvelopingAlgebra.map R B.incl
  let lhs : UniversalEnvelopingAlgebra R L →ₗ[R] UniversalEnvelopingAlgebra R B :=
    (relativePBWRetraction B hA bA bB).comp (LinearMap.mulRight R (φ w))
  let rhs : UniversalEnvelopingAlgebra R L →ₗ[R] UniversalEnvelopingAlgebra R B :=
    (LinearMap.mulRight R w).comp (relativePBWRetraction B hA bA bB)
  have heq : lhs = rhs := by
    apply (B.relativePBWBasis hA bA bB).ext
    rintro ⟨α, β⟩
    dsimp [lhs, rhs]
    rw [relativePBWRetraction_relativePBWBasis, B.relativePBWBasis_apply hA bA bB α β,
      mul_assoc, ← map_mul, relativePBWRetraction_pbwMonomial_mul_map]
    split_ifs <;> simp
  exact LinearMap.congr_fun heq y

end RelativeRetraction

section SubalgebraDescent

section CommRing

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- When `B : LieSubalgebra R L` admits a free `R`-module complement `A` and `B` itself is free
over `R`, every left ideal `I` of `UniversalEnvelopingAlgebra R B` contracts back to itself from
its extension `Ideal.map (map R B.incl).toRingHom I` in `UniversalEnvelopingAlgebra R L`. -/
theorem comap_map_incl_eq_self
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    [Module.Free R A] [Module.Free R B]
    (I : Ideal (UniversalEnvelopingAlgebra R B)) :
    Ideal.comap (TauCeti.UniversalEnvelopingAlgebra.map R B.incl).toRingHom
      (Ideal.map (TauCeti.UniversalEnvelopingAlgebra.map R B.incl).toRingHom I) = I := by
  let _ : LinearOrder (Module.Free.ChooseBasisIndex R A) :=
    IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder (Module.Free.ChooseBasisIndex R B) :=
    IsWellOrder.linearOrder WellOrderingRel
  let bA := Module.Free.chooseBasis R A
  let bB := Module.Free.chooseBasis R B
  let π₀ := relativePBWRetraction B hA bA bB
  let φ := (TauCeti.UniversalEnvelopingAlgebra.map R B.incl).toRingHom
  refine le_antisymm ?_ (fun x hx ↦ Ideal.mem_map_of_mem φ hx)
  let K : Ideal (UniversalEnvelopingAlgebra R L) :=
    { carrier := {z | ∀ y : UniversalEnvelopingAlgebra R L, π₀ (y * z) ∈ I}
      zero_mem' := fun y ↦ by simp
      add_mem' := fun {z₁ z₂} hz₁ hz₂ y ↦ by
        rw [mul_add, map_add]
        exact I.add_mem (hz₁ y) (hz₂ y)
      smul_mem' := fun u {z} hz y ↦ by
        rw [smul_eq_mul, ← mul_assoc]
        exact hz (y * u) }
  have hmap : Ideal.map φ I ≤ K := by
    rw [Ideal.map, Ideal.span_le]
    rintro _ ⟨w, hw, rfl⟩ y
    change π₀ (y * TauCeti.UniversalEnvelopingAlgebra.map R B.incl w) ∈ I
    rw [relativePBWRetraction_mul_map B hA bA bB y w]
    exact I.mul_mem_left (π₀ y) hw
  intro x hx
  have hφx : φ x ∈ K := hmap hx
  have h1 := hφx 1
  simpa [one_mul, φ, π₀] using h1

/-- Order embedding of left ideals of `UniversalEnvelopingAlgebra R B` into left ideals of
`UniversalEnvelopingAlgebra R L` given by extension along `map R B.incl`, when `B` is free over
`R` with a free `R`-module complement `A`. -/
noncomputable def idealMapInclOrderEmbedding
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    [Module.Free R A] [Module.Free R B] :
    Ideal (UniversalEnvelopingAlgebra R B) ↪o Ideal (UniversalEnvelopingAlgebra R L) where
  toFun := Ideal.map (TauCeti.UniversalEnvelopingAlgebra.map R B.incl).toRingHom
  inj' I J hIJ := by
    rw [← comap_map_incl_eq_self B hA I, hIJ, comap_map_incl_eq_self B hA J]
  map_rel_iff' {I J} := by
    constructor
    · intro hIJ
      rw [← comap_map_incl_eq_self B hA I, ← comap_map_incl_eq_self B hA J]
      exact Ideal.comap_mono hIJ
    · exact Ideal.map_mono

@[simp]
theorem idealMapInclOrderEmbedding_apply
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    [Module.Free R A] [Module.Free R B]
    (I : Ideal (UniversalEnvelopingAlgebra R B)) :
    idealMapInclOrderEmbedding B hA I =
      Ideal.map (TauCeti.UniversalEnvelopingAlgebra.map R B.incl).toRingHom I := by
  rfl

/-- **Sierra–Walton subalgebra descent (relative free-complement form)**: if
`B : LieSubalgebra R L` is free over `R` and admits a free `R`-module complement `A` in `L`, then
left Noetherianity of `UniversalEnvelopingAlgebra R L` descends to
`UniversalEnvelopingAlgebra R B`. -/
theorem isNoetherianRing_of_free_compl
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    [Module.Free R A] [Module.Free R B]
    [IsNoetherianRing (UniversalEnvelopingAlgebra R L)] :
    IsNoetherianRing (UniversalEnvelopingAlgebra R B) := by
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro c
  have hL : IsNoetherian (UniversalEnvelopingAlgebra R L) (UniversalEnvelopingAlgebra R L) :=
    isNoetherianRing_iff.mp ‹_›
  let e := idealMapInclOrderEmbedding B hA
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hL (e.toOrderHom.comp c)
  exact ⟨n, fun m hm ↦ e.injective (hn m hm)⟩

/-- Right Noetherianity of `UniversalEnvelopingAlgebra R L` descends to
`UniversalEnvelopingAlgebra R B` whenever `B` is free over `R` with a free `R`-module complement
`A` in `L`. -/
theorem isRightNoetherianRing_of_free_compl
    (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
    [Module.Free R A] [Module.Free R B]
    (hL : IsRightNoetherianRing (UniversalEnvelopingAlgebra R L)) :
    IsRightNoetherianRing (UniversalEnvelopingAlgebra R B) := by
  have : IsNoetherianRing (UniversalEnvelopingAlgebra R L) :=
    isNoetherianRing_of_isRightNoetherianRing hL
  have : IsNoetherianRing (UniversalEnvelopingAlgebra R B) :=
    isNoetherianRing_of_free_compl B hA
  exact isRightNoetherianRing_of_isNoetherianRing

end CommRing

section Field

variable {K : Type u} {L : Type v} {M : Type w}
  [Field K] [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]

/-- **Sierra–Walton subalgebra descent**: over a field `K`, if `UniversalEnvelopingAlgebra K L` is
left Noetherian, then `UniversalEnvelopingAlgebra K B` is left Noetherian for every Lie subalgebra
`B : LieSubalgebra K L`. -/
theorem isNoetherianRing_of_lieSubalgebra
    (B : LieSubalgebra K L) [IsNoetherianRing (UniversalEnvelopingAlgebra K L)] :
    IsNoetherianRing (UniversalEnvelopingAlgebra K B) := by
  obtain ⟨A, hA⟩ := (B : Submodule K L).exists_isCompl
  exact isNoetherianRing_of_free_compl B hA.symm

/-- Over a field `K`, right Noetherianity of `UniversalEnvelopingAlgebra K L` descends to every
Lie subalgebra `B : LieSubalgebra K L`. -/
theorem isRightNoetherianRing_of_lieSubalgebra
    (B : LieSubalgebra K L) (hL : IsRightNoetherianRing (UniversalEnvelopingAlgebra K L)) :
    IsRightNoetherianRing (UniversalEnvelopingAlgebra K B) := by
  have : IsNoetherianRing (UniversalEnvelopingAlgebra K L) :=
    isNoetherianRing_of_isRightNoetherianRing hL
  have : IsNoetherianRing (UniversalEnvelopingAlgebra K B) :=
    isNoetherianRing_of_lieSubalgebra B
  exact isRightNoetherianRing_of_isNoetherianRing

/-- Over a field `K`, an injective Lie algebra homomorphism `f : L →ₗ⁅K⁆ M` transfers left
Noetherianity of `UniversalEnvelopingAlgebra K M` back to `UniversalEnvelopingAlgebra K L`. -/
theorem isNoetherianRing_of_injective
    (f : L →ₗ⁅K⁆ M) (hf : Function.Injective f)
    [IsNoetherianRing (UniversalEnvelopingAlgebra K M)] :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) := by
  have : IsNoetherianRing (UniversalEnvelopingAlgebra K f.range) :=
    isNoetherianRing_of_lieSubalgebra f.range
  exact isNoetherianRing_of_ringEquiv _
    (TauCeti.UniversalEnvelopingAlgebra.mapEquiv K (LieEquiv.ofInjective f hf)).symm.toRingEquiv

/-- Over a field `K`, an injective Lie algebra homomorphism `f : L →ₗ⁅K⁆ M` transfers right
Noetherianity of `UniversalEnvelopingAlgebra K M` back to `UniversalEnvelopingAlgebra K L`. -/
theorem isRightNoetherianRing_of_injective
    (f : L →ₗ⁅K⁆ M) (hf : Function.Injective f)
    (hM : IsRightNoetherianRing (UniversalEnvelopingAlgebra K M)) :
    IsRightNoetherianRing (UniversalEnvelopingAlgebra K L) := by
  have : IsNoetherianRing (UniversalEnvelopingAlgebra K M) :=
    isNoetherianRing_of_isRightNoetherianRing hM
  have : IsNoetherianRing (UniversalEnvelopingAlgebra K L) :=
    isNoetherianRing_of_injective f hf
  exact isRightNoetherianRing_of_isNoetherianRing

end Field

end SubalgebraDescent

section AbelianAndWitnesses

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]

/-- Every infinite-dimensional abelian Lie algebra over a field `K` has a non-left-Noetherian
universal enveloping algebra. -/
theorem not_isNoetherianRing_of_isLieAbelian [IsLieAbelian L]
    (h : ¬ FiniteDimensional K L) :
    ¬ IsNoetherianRing (UniversalEnvelopingAlgebra K L) := by
  intro hnoeth
  let b := Module.Basis.ofVectorSpace K L
  let e := TauCeti.UniversalEnvelopingAlgebra.mvPolynomialEquiv K L b
  have hpoly : IsNoetherianRing (MvPolynomial (Module.Basis.ofVectorSpaceIndex K L) K) :=
    isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv
  have : Finite (Module.Basis.ofVectorSpaceIndex K L) :=
    ((MvPolynomial.isNoetherianRing_iff).mp hpoly).2
  exact h (Module.Finite.of_basis b)

/-- Every infinite-dimensional abelian Lie algebra over a field `K` has a non-right-Noetherian
universal enveloping algebra. -/
theorem not_isRightNoetherianRing_of_isLieAbelian [IsLieAbelian L]
    (h : ¬ FiniteDimensional K L) :
    ¬ IsRightNoetherianRing (UniversalEnvelopingAlgebra K L) := by
  rw [isRightNoetherianRing_iff_isNoetherianRing]
  exact not_isNoetherianRing_of_isLieAbelian h

/-- Over a field `K`, the universal enveloping algebra of an abelian Lie algebra `L` is left
Noetherian if and only if `L` is finite-dimensional over `K`. -/
theorem isNoetherianRing_iff_finiteDimensional_of_isLieAbelian [IsLieAbelian L] :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) ↔ FiniteDimensional K L :=
  ⟨fun hnoeth ↦ by
      by_contra hinf
      exact not_isNoetherianRing_of_isLieAbelian hinf hnoeth,
    fun _ ↦ TauCeti.UniversalEnvelopingAlgebra.isNoetherianRing_universalEnvelopingAlgebra K L⟩

/-- Over a field `K`, every finite-dimensional Lie algebra `L` has a both left- and
right-Noetherian universal enveloping algebra. -/
theorem isNoetherianRing_and_isRightNoetherianRing_of_finiteDimensional
    [FiniteDimensional K L] :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) ∧
      IsRightNoetherianRing (UniversalEnvelopingAlgebra K L) := by
  have h := TauCeti.UniversalEnvelopingAlgebra.isNoetherianRing_universalEnvelopingAlgebra K L
  exact ⟨h, isRightNoetherianRing_iff_isNoetherianRing.mpr h⟩

/-- Concrete negative witness: the countable-dimensional abelian `ℚ`-Lie algebra
`LieAlgebra.AbelianLie (ℕ →₀ ℚ)` does not have a left-Noetherian universal enveloping algebra. -/
theorem not_isNoetherianRing_abelianLie_finsupp_nat_rat :
    ¬ IsNoetherianRing (UniversalEnvelopingAlgebra ℚ (LieAlgebra.AbelianLie (ℕ →₀ ℚ))) := by
  apply not_isNoetherianRing_of_isLieAbelian
  intro hfin
  have : FiniteDimensional ℚ (ℕ →₀ ℚ) :=
    Module.Finite.equiv (LieAlgebra.AbelianLie.linearEquiv ℚ (ℕ →₀ ℚ)).symm
  let b : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  let _ : Fintype ℕ := FiniteDimensional.fintypeBasisIndex b
  exact not_finite ℕ

/-- Concrete negative witness: `UniversalEnvelopingAlgebra ℚ (LieAlgebra.AbelianLie (ℕ →₀ ℚ))` is
not right Noetherian. -/
theorem not_isRightNoetherianRing_abelianLie_finsupp_nat_rat :
    ¬ IsRightNoetherianRing (UniversalEnvelopingAlgebra ℚ (LieAlgebra.AbelianLie (ℕ →₀ ℚ))) := by
  rw [isRightNoetherianRing_iff_isNoetherianRing]
  exact not_isNoetherianRing_abelianLie_finsupp_nat_rat

/-- Concrete positive witness: for every `n : ℕ`, the `n`-dimensional abelian `ℚ`-Lie algebra
`LieAlgebra.AbelianLie (Fin n → ℚ)` has a left-Noetherian universal enveloping algebra. -/
theorem isNoetherianRing_abelianLie_fin_rat (n : ℕ) :
    IsNoetherianRing (UniversalEnvelopingAlgebra ℚ (LieAlgebra.AbelianLie (Fin n → ℚ))) := by
  have : FiniteDimensional ℚ (LieAlgebra.AbelianLie (Fin n → ℚ)) :=
    Module.Finite.equiv (LieAlgebra.AbelianLie.linearEquiv ℚ (Fin n → ℚ))
  exact TauCeti.UniversalEnvelopingAlgebra.isNoetherianRing_universalEnvelopingAlgebra ℚ _

end AbelianAndWitnesses

end UniversalEnvelopingAlgebra

namespace LieAlgebra

/-- **Amayo–Stewart / Sierra–Walton enveloping Noetherianity conjecture**: over a field `K`, no
infinite-dimensional `K`-Lie algebra has a left-Noetherian universal enveloping algebra
(R. K. Amayo and I. Stewart, *Infinite-Dimensional Lie Algebras*, Noordhoff (1974), Question 2.7;
S. Sierra and C. Walton, *Adv. Math.* 262 (2014), Conjecture 0.1). -/
def EnvelopingNoetherianConjecture (K : Type u) [Field K] : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra K L],
    ¬ FiniteDimensional K L → ¬ IsNoetherianRing (UniversalEnvelopingAlgebra K L)

theorem envelopingNoetherianConjecture_def (K : Type u) [Field K] :
    EnvelopingNoetherianConjecture K =
      (∀ (L : Type u) [LieRing L] [LieAlgebra K L],
        ¬ FiniteDimensional K L → ¬ IsNoetherianRing (UniversalEnvelopingAlgebra K L)) := by
  rfl

@[simp, grind =]
theorem envelopingNoetherianConjecture_iff {K : Type u} [Field K] :
    EnvelopingNoetherianConjecture K ↔
      ∀ (L : Type u) [LieRing L] [LieAlgebra K L],
        ¬ FiniteDimensional K L → ¬ IsNoetherianRing (UniversalEnvelopingAlgebra K L) := by
  rfl

end LieAlgebra

end
