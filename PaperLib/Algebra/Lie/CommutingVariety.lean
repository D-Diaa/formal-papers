module

public import PaperLib.Algebra.Lie.Reductive
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Lie.Sl2.SlodowySlice.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Commuting Varieties, Centralizers, Regular Elements, and Slodowy Slices

Foundational Lie-theoretic API built on canonical `LieAlgebra.centralizerSubalgebra`,
`IsNilpotent (LieAlgebra.ad K L A)`, and `TauCeti.slodowySlice` carriers for element and common
centralizers, commuting varieties, regular elements, regular commuting pairs and their zero fiber,
Slodowy/Kostant slice functoriality, matrix conjugation equivalences, and positive/negative
witnesses over `ℚ`, all proved under standard Lean axioms.

## Main definitions

* `LieAlgebra.centralizerSubalgebraEquiv`, `LieAlgebra.commonCentralizer`,
  `LieAlgebra.commonCentralizerEquiv`: functoriality of `LieAlgebra.centralizerSubalgebra` and
  joint centralizer Lie subalgebras `centralizerSubalgebra R A ⊓ centralizerSubalgebra R B`.
* `LieAlgebra.IsCommutingPair`, `LieAlgebra.CommutingVariety`: the commuting relation
  `⁅p.1, p.2⁆ = 0` and commuting variety `{p : L × L | IsCommutingPair p}`.
* `LieAlgebra.IsRegularLieElem`: regularity of rank `r`, defined by
  `Module.finrank K (centralizerSubalgebra K A) = r`.
* `LieAlgebra.IsRegularCommutingPair`, `LieAlgebra.IsRegularCommutingPairZeroFiber`,
  `LieAlgebra.HasRegularCoordinate`: regular commuting pairs of rank `r`, their jointly
  adjoint-nilpotent zero fiber (via `IsNilpotent (ad K L ·)`), and pairs with a regular coordinate.
* `LieAlgebra.slodowySliceEquiv`, `LieAlgebra.mem_slodowySlice_map_iff`,
  `LieAlgebra.image_slodowySlice`: translation bijection and Lie-isomorphism equivariance for the
  canonical affine slice `TauCeti.slodowySlice R e f`.
* `LieAlgebra.conjMatrixLieEquiv`: conjugation by `g : GL ι R` on `Matrix ι ι R`.
-/

public section

namespace LieAlgebra

/-! ### Section 1: Element and common centralizers -/

section Centralizers

variable (R : Type*) {L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- Every element belongs to its own centralizer subalgebra. -/
theorem self_mem_centralizerSubalgebra (A : L) : A ∈ centralizerSubalgebra R A := by
  rw [mem_centralizerSubalgebra_iff, lie_self]

/-- The centralizer subalgebra of `0` is the entire Lie algebra. -/
@[simp]
theorem centralizerSubalgebra_zero : centralizerSubalgebra R (0 : L) = ⊤ := by
  ext C
  simp [mem_centralizerSubalgebra_iff]

/-- A Lie algebra equivalence transports element centralizers. -/
theorem map_centralizerSubalgebra (e : L ≃ₗ⁅R⁆ L') (A : L) :
    (centralizerSubalgebra R A).map (e : L →ₗ⁅R⁆ L') = centralizerSubalgebra R (e A) := by
  ext y
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, mem_centralizerSubalgebra_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← e.map_lie, hx, map_zero]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    apply e.toLinearEquiv.injective
    change e ⁅A, e.symm y⁆ = e 0
    rw [e.map_lie, e.apply_symm_apply, hy, map_zero]

/-- A Lie algebra equivalence restricts to an equivalence of element centralizers. -/
def centralizerSubalgebraEquiv (e : L ≃ₗ⁅R⁆ L') (A : L) :
    centralizerSubalgebra R A ≃ₗ⁅R⁆ centralizerSubalgebra R (e A) :=
  LieEquiv.ofSubalgebras (centralizerSubalgebra R A) (centralizerSubalgebra R (e A)) e
    (map_centralizerSubalgebra R e A)

/-- Forward evaluation of `centralizerSubalgebraEquiv`. -/
@[simp]
theorem centralizerSubalgebraEquiv_apply (e : L ≃ₗ⁅R⁆ L') (A : L)
    (x : centralizerSubalgebra R A) :
    (centralizerSubalgebraEquiv R e A x : L') = e x := by rfl

/-- Inverse evaluation of `centralizerSubalgebraEquiv`. -/
@[simp]
theorem centralizerSubalgebraEquiv_symm_apply (e : L ≃ₗ⁅R⁆ L') (A : L)
    (y : centralizerSubalgebra R (e A)) :
    ((centralizerSubalgebraEquiv R e A).symm y : L) = e.symm y := by rfl

/-- `finrank` of an element centralizer is invariant under Lie algebra equivalences. -/
theorem finrank_centralizerSubalgebra_map (e : L ≃ₗ⁅R⁆ L') (A : L) :
    Module.finrank R (centralizerSubalgebra R (e A)) =
      Module.finrank R (centralizerSubalgebra R A) :=
  ((centralizerSubalgebraEquiv R e A).toLinearEquiv.finrank_eq).symm

/-- The `finrank` of `centralizerSubalgebra R A` equals the `finrank` of
`LinearMap.ker (ad R L A)`. -/
theorem finrank_centralizerSubalgebra_eq_finrank_ker_ad (A : L) :
    Module.finrank R (centralizerSubalgebra R A) =
      Module.finrank R (LinearMap.ker (ad R L A)) :=
  (LinearEquiv.ofEq _ _ (centralizerSubalgebra_toSubmodule R A)).finrank_eq

/-- The common centralizer `centralizerSubalgebra R A ⊓ centralizerSubalgebra R B` of `A, B : L`.
-/
def commonCentralizer (A B : L) : LieSubalgebra R L :=
  centralizerSubalgebra R A ⊓ centralizerSubalgebra R B

/-- Unfolding identity for `commonCentralizer`. -/
theorem commonCentralizer_def (A B : L) :
    commonCentralizer R A B = centralizerSubalgebra R A ⊓ centralizerSubalgebra R B := by rfl

/-- Membership characterization for `commonCentralizer`. -/
@[simp]
theorem mem_commonCentralizer_iff (A B C : L) :
    C ∈ commonCentralizer R A B ↔ ⁅A, C⁆ = 0 ∧ ⁅B, C⁆ = 0 := by
  rw [commonCentralizer_def, LieSubalgebra.mem_inf, mem_centralizerSubalgebra_iff,
    mem_centralizerSubalgebra_iff]

/-- The common centralizer is symmetric in its two arguments. -/
theorem commonCentralizer_comm (A B : L) :
    commonCentralizer R A B = commonCentralizer R B A := by ext C; simp [and_comm]

/-- The common centralizer of `A` and `0` is `centralizerSubalgebra R A`. -/
@[simp]
theorem commonCentralizer_zero_right (A : L) :
    commonCentralizer R A 0 = centralizerSubalgebra R A := by
  ext C
  simp [mem_centralizerSubalgebra_iff]

/-- The common centralizer of `0` and `B` is `centralizerSubalgebra R B`. -/
@[simp]
theorem commonCentralizer_zero_left (B : L) :
    commonCentralizer R 0 B = centralizerSubalgebra R B := by
  ext C
  simp [mem_centralizerSubalgebra_iff]

/-- If `centralizerSubalgebra R A` is abelian and `B ∈ centralizerSubalgebra R A`, then
`commonCentralizer R A B = centralizerSubalgebra R A`. -/
theorem commonCentralizer_eq_left_of_isAbelian {A B : L}
    (hAb : IsLieAbelian (centralizerSubalgebra R A)) (hB : B ∈ centralizerSubalgebra R A) :
    commonCentralizer R A B = centralizerSubalgebra R A := by
  ext C
  simp only [mem_commonCentralizer_iff, mem_centralizerSubalgebra_iff, and_iff_left_iff_imp]
  intro hC
  exact congrArg Subtype.val (hAb.trivial ⟨B, hB⟩ ⟨C, (mem_centralizerSubalgebra_iff R A C).mpr hC⟩)

/-- A Lie algebra equivalence transports common centralizers. -/
theorem map_commonCentralizer (e : L ≃ₗ⁅R⁆ L') (A B : L) :
    (commonCentralizer R A B).map (e : L →ₗ⁅R⁆ L') = commonCentralizer R (e A) (e B) := by
  ext y
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, mem_commonCentralizer_iff]
  constructor
  · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
    exact ⟨by rw [← e.map_lie, hxA, map_zero], by rw [← e.map_lie, hxB, map_zero]⟩
  · rintro ⟨hyA, hyB⟩
    refine ⟨e.symm y, ⟨?_, ?_⟩, e.apply_symm_apply y⟩
    · apply e.toLinearEquiv.injective
      change e ⁅A, e.symm y⁆ = e 0
      rw [e.map_lie, e.apply_symm_apply, hyA, map_zero]
    · apply e.toLinearEquiv.injective
      change e ⁅B, e.symm y⁆ = e 0
      rw [e.map_lie, e.apply_symm_apply, hyB, map_zero]

/-- A Lie algebra equivalence restricts to an equivalence of common centralizers. -/
def commonCentralizerEquiv (e : L ≃ₗ⁅R⁆ L') (A B : L) :
    commonCentralizer R A B ≃ₗ⁅R⁆ commonCentralizer R (e A) (e B) :=
  LieEquiv.ofSubalgebras (commonCentralizer R A B) (commonCentralizer R (e A) (e B)) e
    (map_commonCentralizer R e A B)

/-- Forward evaluation of `commonCentralizerEquiv`. -/
@[simp]
theorem commonCentralizerEquiv_apply (e : L ≃ₗ⁅R⁆ L') (A B : L)
    (x : commonCentralizer R A B) :
    (commonCentralizerEquiv R e A B x : L') = e x := by rfl

/-- Inverse evaluation of `commonCentralizerEquiv`. -/
@[simp]
theorem commonCentralizerEquiv_symm_apply (e : L ≃ₗ⁅R⁆ L') (A B : L)
    (y : commonCentralizer R (e A) (e B)) :
    ((commonCentralizerEquiv R e A B).symm y : L) = e.symm y := by rfl

/-- `finrank` of a common centralizer is invariant under Lie algebra equivalences. -/
theorem finrank_commonCentralizer_map (e : L ≃ₗ⁅R⁆ L') (A B : L) :
    Module.finrank R (commonCentralizer R (e A) (e B)) =
      Module.finrank R (commonCentralizer R A B) :=
  ((commonCentralizerEquiv R e A B).toLinearEquiv.finrank_eq).symm

end Centralizers

/-! ### Section 2: Commuting pairs, commuting variety, regularity, and adjoint nilpotency -/

section CommutingPairs

variable {L L' : Type*}

/-- Predicate asserting that `p : L × L` commutes under the Lie bracket. -/
def IsCommutingPair [Bracket L L] [Zero L] (p : L × L) : Prop :=
  ⁅p.1, p.2⁆ = 0

/-- Unapplied definition of `IsCommutingPair`. -/
theorem isCommutingPair_def [Bracket L L] [Zero L] :
    (IsCommutingPair (L := L)) = fun p ↦ ⁅p.1, p.2⁆ = 0 := by rfl

/-- Characterization of `IsCommutingPair`. -/
@[simp]
theorem isCommutingPair_iff [Bracket L L] [Zero L] (p : L × L) :
    IsCommutingPair p ↔ ⁅p.1, p.2⁆ = 0 := by rfl

/-- The commuting variety `{p : L × L | IsCommutingPair p}` of a Lie algebra `L`. -/
def CommutingVariety (L : Type*) [Bracket L L] [Zero L] : Set (L × L) :=
  {p : L × L | IsCommutingPair p}

/-- Unfolding identity for `CommutingVariety`. -/
theorem commutingVariety_def (L : Type*) [Bracket L L] [Zero L] :
    CommutingVariety L = {p : L × L | IsCommutingPair p} := by rfl

/-- Membership characterization for `CommutingVariety`. -/
@[simp]
theorem mem_commutingVariety_iff [Bracket L L] [Zero L] (p : L × L) :
    p ∈ CommutingVariety L ↔ IsCommutingPair p := by rfl

/-- Symmetry of `IsCommutingPair` in a Lie ring. -/
theorem IsCommutingPair.symm [LieRing L] {p : L × L} (hp : IsCommutingPair p) :
    IsCommutingPair p.swap := by
  simp only [isCommutingPair_iff, Prod.fst_swap, Prod.snd_swap]
  rw [← lie_skew, hp, neg_zero]

/-- Every element commutes with itself. -/
theorem isCommutingPair_self [LieRing L] (A : L) : IsCommutingPair (A, A) := by simp

/-- `IsCommutingPair` is preserved and reflected by Lie algebra equivalences. -/
theorem isCommutingPair_map_iff {R : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') (p : L × L) :
    IsCommutingPair (e p.1, e p.2) ↔ IsCommutingPair p := by
  simp only [isCommutingPair_iff, ← e.map_lie]
  exact ⟨fun h ↦ e.toLinearEquiv.injective (by change e _ = e 0; rw [h, map_zero]),
    fun h ↦ by rw [h, map_zero]⟩

/-- `CommutingVariety` is preserved and reflected by Lie algebra equivalences. -/
theorem map_mem_commutingVariety_iff {R : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') (p : L × L) :
    (e p.1, e p.2) ∈ CommutingVariety L' ↔ p ∈ CommutingVariety L :=
  isCommutingPair_map_iff e p

end CommutingPairs

section RegularityAndNilpotency

variable (K : Type*) {L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [LieRing L'] [LieAlgebra K L']

/-- An element `A : L` is regular of rank `r` if
`Module.finrank K (centralizerSubalgebra K A) = r`. -/
def IsRegularLieElem (r : ℕ) (A : L) : Prop :=
  Module.finrank K (centralizerSubalgebra K A) = r

/-- Unapplied definition of `IsRegularLieElem`. -/
theorem isRegularLieElem_def (r : ℕ) :
    (IsRegularLieElem K (L := L) r) =
      fun A ↦ Module.finrank K (centralizerSubalgebra K A) = r := by
  rfl

/-- Characterization of `IsRegularLieElem`. -/
@[simp]
theorem isRegularLieElem_iff (r : ℕ) (A : L) :
    IsRegularLieElem K r A ↔ Module.finrank K (centralizerSubalgebra K A) = r := by rfl

/-- Regularity of rank `r` is invariant under Lie algebra equivalences. -/
theorem isRegularLieElem_map_iff (e : L ≃ₗ⁅K⁆ L') (r : ℕ) (A : L) :
    IsRegularLieElem K r (e A) ↔ IsRegularLieElem K r A := by
  simp only [isRegularLieElem_iff, finrank_centralizerSubalgebra_map]

private lemma linearEquiv_conj_pow {M N : Type*} [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] (e : M ≃ₗ[K] N) (f : Module.End K M) (m : ℕ) :
    (e.conj f) ^ m = e.conj (f ^ m) := by
  induction m with
  | zero => ext x; simp [LinearEquiv.conj_apply]
  | succ m ih =>
    ext x
    rw [pow_succ, pow_succ, mul_apply_eq_comp, ih]
    simp [LinearEquiv.conj_apply]

/-- Adjoint nilpotency `IsNilpotent (ad K L A)` is preserved and reflected by Lie algebra
equivalences. -/
theorem isNilpotent_ad_map_iff (e : L ≃ₗ⁅K⁆ L') (A : L) :
    IsNilpotent (ad K L' (e A)) ↔ IsNilpotent (ad K L A) := by
  change (∃ m : ℕ, (ad K L' (e A)) ^ m = 0) ↔ ∃ m : ℕ, (ad K L A) ^ m = 0
  simp only [← conj_ad_apply e A, linearEquiv_conj_pow]
  constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨m, ?_⟩
  · exact e.toLinearEquiv.conj.injective (by rw [hm, map_zero])
  · rw [hm, map_zero]

/-- A pair `p : L × L` is a regular commuting pair of rank `r` if it commutes and its common
centralizer has `K`-dimension `r`. -/
def IsRegularCommutingPair (r : ℕ) (p : L × L) : Prop :=
  IsCommutingPair p ∧ Module.finrank K (commonCentralizer K p.1 p.2) = r

/-- Unapplied definition of `IsRegularCommutingPair`. -/
theorem isRegularCommutingPair_def (r : ℕ) :
    (IsRegularCommutingPair K (L := L) r) =
      fun p ↦ IsCommutingPair p ∧ Module.finrank K (commonCentralizer K p.1 p.2) = r := by rfl

/-- Characterization of `IsRegularCommutingPair`. -/
@[simp]
theorem isRegularCommutingPair_iff (r : ℕ) (p : L × L) :
    IsRegularCommutingPair K r p ↔
      IsCommutingPair p ∧ Module.finrank K (commonCentralizer K p.1 p.2) = r := by rfl

/-- Swapping coordinates preserves `IsRegularCommutingPair`. -/
theorem isRegularCommutingPair_symm {r : ℕ} {p : L × L}
    (hp : IsRegularCommutingPair K r p) : IsRegularCommutingPair K r p.swap := by
  refine ⟨hp.1.symm, ?_⟩
  rw [Prod.fst_swap, Prod.snd_swap, commonCentralizer_comm]
  exact hp.2

/-- `(A, 0)` is a regular commuting pair of rank `r` iff `A` is regular of rank `r`. -/
theorem isRegularCommutingPair_zero_right_iff (r : ℕ) (A : L) :
    IsRegularCommutingPair K r (A, (0 : L)) ↔ IsRegularLieElem K r A := by
  rw [isRegularCommutingPair_iff, isRegularLieElem_iff, commonCentralizer_zero_right]
  simp

/-- If `A` is regular of rank `r` with abelian centralizer and commutes with `B`, then `(A, B)`
is a regular commuting pair of rank `r`. -/
theorem isRegularCommutingPair_of_isRegularLieElem_of_isAbelian {r : ℕ} {A B : L}
    (hreg : IsRegularLieElem K r A) (hAb : IsLieAbelian (centralizerSubalgebra K A))
    (hcomm : IsCommutingPair (A, B)) : IsRegularCommutingPair K r (A, B) := by
  refine ⟨hcomm, ?_⟩
  have hB : B ∈ centralizerSubalgebra K A := (mem_centralizerSubalgebra_iff K A B).mpr hcomm
  rw [commonCentralizer_eq_left_of_isAbelian K hAb hB]
  exact hreg

/-- `IsRegularCommutingPair` is preserved and reflected by Lie algebra equivalences. -/
theorem isRegularCommutingPair_map_iff (e : L ≃ₗ⁅K⁆ L') (r : ℕ) (p : L × L) :
    IsRegularCommutingPair K r (e p.1, e p.2) ↔ IsRegularCommutingPair K r p := by
  simp only [isRegularCommutingPair_iff, isCommutingPair_map_iff, finrank_commonCentralizer_map]

/-- Regular commuting pairs of rank `r` in the zero fiber (both coordinates adjoint-nilpotent). -/
def IsRegularCommutingPairZeroFiber (r : ℕ) (p : L × L) : Prop :=
  IsRegularCommutingPair K r p ∧ IsNilpotent (ad K L p.1) ∧ IsNilpotent (ad K L p.2)

/-- Unapplied definition of `IsRegularCommutingPairZeroFiber`. -/
theorem isRegularCommutingPairZeroFiber_def (r : ℕ) :
    (IsRegularCommutingPairZeroFiber K (L := L) r) =
      fun p ↦ IsRegularCommutingPair K r p ∧
        IsNilpotent (ad K L p.1) ∧ IsNilpotent (ad K L p.2) := by rfl

/-- Characterization of `IsRegularCommutingPairZeroFiber`. -/
@[simp]
theorem isRegularCommutingPairZeroFiber_iff (r : ℕ) (p : L × L) :
    IsRegularCommutingPairZeroFiber K r p ↔
      IsRegularCommutingPair K r p ∧
        IsNilpotent (ad K L p.1) ∧ IsNilpotent (ad K L p.2) := by rfl

/-- Swapping coordinates preserves `IsRegularCommutingPairZeroFiber`. -/
theorem isRegularCommutingPairZeroFiber_symm {r : ℕ} {p : L × L}
    (hp : IsRegularCommutingPairZeroFiber K r p) :
    IsRegularCommutingPairZeroFiber K r p.swap :=
  ⟨isRegularCommutingPair_symm K hp.1, hp.2.2, hp.2.1⟩

/-- `IsRegularCommutingPairZeroFiber` is invariant under Lie algebra equivalences. -/
theorem isRegularCommutingPairZeroFiber_map_iff (e : L ≃ₗ⁅K⁆ L') (r : ℕ) (p : L × L) :
    IsRegularCommutingPairZeroFiber K r (e p.1, e p.2) ↔
      IsRegularCommutingPairZeroFiber K r p := by
  simp only [isRegularCommutingPairZeroFiber_iff, isRegularCommutingPair_map_iff,
    isNilpotent_ad_map_iff]

/-- Predicate asserting that at least one coordinate of `p : L × L` is regular of rank `r`. -/
def HasRegularCoordinate (r : ℕ) (p : L × L) : Prop :=
  IsRegularLieElem K r p.1 ∨ IsRegularLieElem K r p.2

/-- Unapplied definition of `HasRegularCoordinate`. -/
theorem hasRegularCoordinate_def (r : ℕ) :
    (HasRegularCoordinate K (L := L) r) =
      fun p ↦ IsRegularLieElem K r p.1 ∨ IsRegularLieElem K r p.2 := by rfl

/-- Characterization of `HasRegularCoordinate`. -/
@[simp]
theorem hasRegularCoordinate_iff (r : ℕ) (p : L × L) :
    HasRegularCoordinate K r p ↔ IsRegularLieElem K r p.1 ∨ IsRegularLieElem K r p.2 := by rfl

/-- `HasRegularCoordinate` is preserved and reflected by Lie algebra equivalences. -/
theorem hasRegularCoordinate_map_iff (e : L ≃ₗ⁅K⁆ L') (r : ℕ) (p : L × L) :
    HasRegularCoordinate K r (e p.1, e p.2) ↔ HasRegularCoordinate K r p := by
  simp only [hasRegularCoordinate_iff, isRegularLieElem_map_iff]

end RegularityAndNilpotency

/-! ### Section 3: Functoriality and translation equivalence of `TauCeti.slodowySlice` -/

section SlodowySlice

variable (R : Type*) {L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- Translation by `e` identifies `centralizerSubalgebra R f` with `TauCeti.slodowySlice R e f`.
-/
theorem add_mem_slodowySlice_iff (e f C : L) :
    e + C ∈ TauCeti.slodowySlice R e f ↔ C ∈ centralizerSubalgebra R f := by
  rw [TauCeti.mem_slodowySlice, add_sub_cancel_left, mem_centralizerSubalgebra_iff]

/-- Affine translation equivalence between `TauCeti.slodowySlice R e f` and
`centralizerSubalgebra R f`. -/
def slodowySliceEquiv (e f : L) : TauCeti.slodowySlice R e f ≃ centralizerSubalgebra R f where
  toFun A := ⟨A.1 - e, (mem_centralizerSubalgebra_iff R f _).mpr
    ((TauCeti.mem_slodowySlice (R := R) (e := e) (f := f)).mp A.2)⟩
  invFun C := ⟨e + C.1, (add_mem_slodowySlice_iff R e f C.1).mpr C.2⟩
  left_inv A := Subtype.ext (add_sub_cancel e A.1)
  right_inv C := Subtype.ext (add_sub_cancel_left e C.1)

/-- Forward evaluation of `slodowySliceEquiv`. -/
@[simp]
theorem slodowySliceEquiv_apply (e f : L) (A : TauCeti.slodowySlice R e f) :
    (slodowySliceEquiv R e f A : L) = (A : L) - e := by rfl

/-- Inverse evaluation of `slodowySliceEquiv`. -/
@[simp]
theorem slodowySliceEquiv_symm_apply (e f : L) (C : centralizerSubalgebra R f) :
    ((slodowySliceEquiv R e f).symm C : L) = e + (C : L) := by rfl

/-- Membership in `TauCeti.slodowySlice` is equivariant under Lie algebra equivalences. -/
theorem mem_slodowySlice_map_iff (φ : L ≃ₗ⁅R⁆ L') (e f A : L) :
    φ A ∈ TauCeti.slodowySlice R (φ e) (φ f) ↔ A ∈ TauCeti.slodowySlice R e f := by
  simp only [TauCeti.mem_slodowySlice, ← map_sub, ← φ.map_lie]
  exact ⟨fun h ↦ φ.toLinearEquiv.injective (by change φ _ = φ 0; rw [h, map_zero]),
    fun h ↦ by rw [h, map_zero]⟩

/-- A Lie algebra equivalence maps `TauCeti.slodowySlice R e f` onto
`TauCeti.slodowySlice R (φ e) (φ f)`. -/
theorem image_slodowySlice (φ : L ≃ₗ⁅R⁆ L') (e f : L) :
    φ '' (TauCeti.slodowySlice R e f : Set L) =
      (TauCeti.slodowySlice R (φ e) (φ f) : Set L') := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_slodowySlice_map_iff R φ e f x).mpr hx
  · intro hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    change φ.symm y ∈ TauCeti.slodowySlice R e f
    rw [← mem_slodowySlice_map_iff R φ e f, φ.apply_symm_apply]
    exact hy

end SlodowySlice

/-! ### Section 4: Associative adjoint nilpotency and matrix conjugation -/

section AssociativeAndMatrix

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma pow_mulLeft_eq {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a : A) (k : ℕ) : (LinearMap.mulLeft R a) ^ k = LinearMap.mulLeft R (a ^ k) := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    ext x
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
      pow_succ', ← mul_assoc, LinearMap.mulLeft_apply]

private lemma pow_mulRight_eq {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a : A) (k : ℕ) : (LinearMap.mulRight R a) ^ k = LinearMap.mulRight R (a ^ k) := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    ext x
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulRight_apply, LinearMap.mulRight_apply,
      pow_succ, mul_assoc, LinearMap.mulRight_apply]

/-- Every nilpotent element of an associative `R`-algebra is adjoint-nilpotent for the
commutator Lie algebra structure. -/
theorem isNilpotent_ad_of_pow_eq_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {a : A} {k : ℕ} (hk : a ^ k = 0) : IsNilpotent (ad R A a) := by
  have had : ad R A a = LinearMap.mulLeft R a - LinearMap.mulRight R a :=
    congrFun (ad_eq_lmul_left_sub_lmul_right (R := R) A) a
  rw [had]
  have hcomm : Commute (LinearMap.mulLeft R a) (LinearMap.mulRight R a) := by
    ext x; simp [mul_apply_eq_comp, mul_assoc]
  exact hcomm.isNilpotent_sub
    ⟨k, by rw [pow_mulLeft_eq, hk]; ext x; simp⟩
    ⟨k, by rw [pow_mulRight_eq, hk]; ext x; simp⟩

section MatrixConjugation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- Conjugation by `g : GL ι R` as a Lie algebra equivalence on `Matrix ι ι R`. -/
def conjMatrixLieEquiv (g : GL ι R) : Matrix ι ι R ≃ₗ⁅R⁆ Matrix ι ι R where
  toFun A := (g : Matrix ι ι R) * A * (g⁻¹ : GL ι R)
  invFun A := (g⁻¹ : GL ι R) * A * (g : Matrix ι ι R)
  left_inv A := by
    simp only [Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
  right_inv A := by
    simp only [Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by simp
  map_lie' {A B} := by
    simp only [LieRing.of_associative_ring_bracket, Matrix.mul_sub, Matrix.sub_mul]
    have hmul : ∀ X Y : Matrix ι ι R,
        ((g : Matrix ι ι R) * X * (g⁻¹ : GL ι R)) *
            ((g : Matrix ι ι R) * Y * (g⁻¹ : GL ι R)) =
          (g : Matrix ι ι R) * (X * Y) * (g⁻¹ : GL ι R) := fun X Y ↦ by
      calc
        ((g : Matrix ι ι R) * X * (g⁻¹ : GL ι R)) *
            ((g : Matrix ι ι R) * Y * (g⁻¹ : GL ι R))
            = (g : Matrix ι ι R) * X * (((g⁻¹ : GL ι R) : Matrix ι ι R) *
                (g : Matrix ι ι R)) * Y * (g⁻¹ : GL ι R) := by simp [Matrix.mul_assoc]
        _ = (g : Matrix ι ι R) * (X * Y) * (g⁻¹ : GL ι R) := by
              rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
                Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one]
              simp [Matrix.mul_assoc]
    rw [hmul A B, hmul B A]

/-- Forward evaluation of `conjMatrixLieEquiv`. -/
@[simp]
theorem conjMatrixLieEquiv_apply (g : GL ι R) (A : Matrix ι ι R) :
    conjMatrixLieEquiv g A = (g : Matrix ι ι R) * A * (g⁻¹ : GL ι R) := by rfl

/-- Inverse evaluation of `conjMatrixLieEquiv`. -/
theorem conjMatrixLieEquiv_symm_apply (g : GL ι R) (A : Matrix ι ι R) :
    (conjMatrixLieEquiv g).symm A = (g⁻¹ : GL ι R) * A * (g : Matrix ι ι R) := by rfl

/-- Matrix-inverse form of `conjMatrixLieEquiv_apply`. -/
theorem conjMatrixLieEquiv_apply_inv (g : GL ι R) (A : Matrix ι ι R) :
    conjMatrixLieEquiv g A = (g : Matrix ι ι R) * A * (g : Matrix ι ι R)⁻¹ := by
  rw [conjMatrixLieEquiv_apply, Matrix.GeneralLinearGroup.coe_inv]

/-- Conjugation by `1 : GL ι R` is the identity Lie equivalence. -/
@[simp]
theorem conjMatrixLieEquiv_one : conjMatrixLieEquiv (1 : GL ι R) = LieEquiv.refl := by
  ext A; simp

/-- Conjugation by a product in `GL ι R` composes the corresponding Lie equivalences. -/
theorem conjMatrixLieEquiv_mul (g h : GL ι R) :
    conjMatrixLieEquiv (g * h) = (conjMatrixLieEquiv h).trans (conjMatrixLieEquiv g) := by
  ext A; simp [Matrix.mul_assoc]

/-- The inverse of `conjMatrixLieEquiv g` is `conjMatrixLieEquiv g⁻¹`. -/
@[simp]
theorem conjMatrixLieEquiv_symm (g : GL ι R) :
    (conjMatrixLieEquiv g).symm = conjMatrixLieEquiv g⁻¹ := by
  ext A; simp [conjMatrixLieEquiv_symm_apply]

/-- `conjMatrixLieEquiv g` coincides with Mathlib's `Matrix.lieConj`. -/
theorem conjMatrixLieEquiv_eq_lieConj (g : GL ι R) :
    conjMatrixLieEquiv g = Matrix.lieConj (g : Matrix ι ι R) g.invertible := by
  ext A; rw [conjMatrixLieEquiv_apply_inv, Matrix.lieConj_apply]

end MatrixConjugation

/-! ### Section 5: Explicit positive and negative non-vacuity witnesses -/

section Witnesses

private def mat2H : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.single 0 0 1 - Matrix.single 1 1 1

private def mat2E : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1

private def mat2F : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1

private lemma mat2E_sq : mat2E ^ 2 = 0 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [mat2E, Matrix.mul_apply, Matrix.single]

private lemma mat2F_sq : mat2F ^ 2 = 0 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [mat2F, Matrix.mul_apply, Matrix.single]

private lemma isSl2Triple_mat2 : IsSl2Triple mat2H mat2E mat2F where
  h_ne_zero h := by
    have h00 : mat2H 0 0 = 0 := by rw [h]; rfl
    norm_num [mat2H, Matrix.single] at h00
  lie_e_f := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat2H, mat2E, mat2F, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
        Matrix.single]
  lie_h_e_nsmul := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat2H, mat2E, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single,
        two_smul]
  lie_h_f_nsmul := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat2H, mat2F, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single,
        two_smul]
    norm_num

private lemma mem_centralizerSubalgebra_mat2E_iff (C : Matrix (Fin 2) (Fin 2) ℚ) :
    C ∈ centralizerSubalgebra ℚ mat2E ↔ C 1 0 = 0 ∧ C 1 1 = C 0 0 := by
  rw [mem_centralizerSubalgebra_iff, LieRing.of_associative_ring_bracket]
  constructor
  · intro h
    have h00 : (mat2E * C - C * mat2E) 0 0 = 0 := by rw [h]; rfl
    have h01 : (mat2E * C - C * mat2E) 0 1 = 0 := by rw [h]; rfl
    have h00' : C 1 0 = 0 := by
      simpa [mat2E, Matrix.mul_apply, Matrix.single] using h00
    have h01' : C 1 1 - C 0 0 = 0 := by
      simpa [mat2E, Matrix.mul_apply, Matrix.single] using h01
    exact ⟨h00', sub_eq_zero.mp h01'⟩
  · rintro ⟨h10, h11⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat2E, Matrix.mul_apply, Matrix.single, h10, h11]

private def mat2ECentralizerEquiv : centralizerSubalgebra ℚ mat2E ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun C := ![C.1 0 0, C.1 0 1]
  invFun v := ⟨Matrix.of fun i j ↦
      if i = j then v 0 else if i = 0 ∧ j = 1 then v 1 else 0,
    (mem_centralizerSubalgebra_mat2E_iff _).mpr ⟨by simp, by simp⟩⟩
  left_inv C := by
    rcases (mem_centralizerSubalgebra_mat2E_iff C.1).mp C.2 with ⟨h10, h11⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11]
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' C₁ C₂ := by ext i; fin_cases i <;> simp
  map_smul' r C := by ext i; fin_cases i <;> simp

private lemma isLieAbelian_centralizerSubalgebra_mat2E :
    IsLieAbelian (centralizerSubalgebra ℚ mat2E) := by
  refine ⟨fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ ?_⟩
  rcases (mem_centralizerSubalgebra_mat2E_iff A).mp hA with ⟨hA10, hA11⟩
  rcases (mem_centralizerSubalgebra_mat2E_iff B).mp hB with ⟨hB10, hB11⟩
  apply Subtype.ext
  change ⁅A, B⁆ = 0
  rw [LieRing.of_associative_ring_bracket]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA10, hA11, hB10, hB11] <;> ring

private lemma ad_mat2H_pow_mat2E (m : ℕ) :
    ((ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) mat2H) ^ m) mat2E = ((2 : ℚ) ^ m) • mat2E := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, ad_apply,
      isSl2Triple_mat2.lie_h_e_nsmul, pow_succ', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    push_cast
    ring

/-- Positive non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℚ`: there exists an `sl₂`-triple
`(h, e, f)` with adjoint-nilpotent `e, f` whose affine Slodowy slice `TauCeti.slodowySlice ℚ f e`
contains both `f` and `f + e`. -/
theorem exists_isSl2Triple_and_slodowySlice_matrix2_rat :
    ∃ h e f : Matrix (Fin 2) (Fin 2) ℚ,
      IsSl2Triple h e f ∧
      IsNilpotent (ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) e) ∧
      IsNilpotent (ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) f) ∧
      f ∈ TauCeti.slodowySlice ℚ f e ∧ f + e ∈ TauCeti.slodowySlice ℚ f e := by
  refine ⟨mat2H, mat2E, mat2F, isSl2Triple_mat2,
    isNilpotent_ad_of_pow_eq_zero mat2E_sq, isNilpotent_ad_of_pow_eq_zero mat2F_sq,
    TauCeti.self_mem_slodowySlice, ?_⟩
  rw [add_mem_slodowySlice_iff]
  exact self_mem_centralizerSubalgebra ℚ mat2E

/-- Positive non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℚ`: there exists a nonzero regular
adjoint-nilpotent element `e` of rank `2` with abelian centralizer, giving a `2`-regular commuting
pair `(e, e)` in the zero fiber with a regular coordinate. -/
theorem exists_isRegularCommutingPairZeroFiber_matrix2_rat :
    ∃ e : Matrix (Fin 2) (Fin 2) ℚ,
      e ≠ 0 ∧ IsRegularLieElem ℚ 2 e ∧ IsLieAbelian (centralizerSubalgebra ℚ e) ∧
      IsRegularCommutingPair ℚ 2 (e, e) ∧
      IsRegularCommutingPairZeroFiber ℚ 2 (e, e) ∧
      HasRegularCoordinate ℚ 2 (e, e) := by
  have hreg : IsRegularLieElem ℚ 2 mat2E := by
    rw [isRegularLieElem_iff, mat2ECentralizerEquiv.finrank_eq, Module.finrank_fin_fun]
  have hnil : IsNilpotent (ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) mat2E) :=
    isNilpotent_ad_of_pow_eq_zero mat2E_sq
  have hpair : IsRegularCommutingPair ℚ 2 (mat2E, mat2E) :=
    isRegularCommutingPair_of_isRegularLieElem_of_isAbelian ℚ hreg
      isLieAbelian_centralizerSubalgebra_mat2E (isCommutingPair_self mat2E)
  exact ⟨mat2E, isSl2Triple_mat2.e_ne_zero, hreg, isLieAbelian_centralizerSubalgebra_mat2E, hpair,
    ⟨hpair, hnil, hnil⟩, Or.inl hreg⟩

private def mat3N : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.single 0 1 1 + Matrix.single 1 2 1

private def mat3M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.single 0 2 1

private lemma mat3N_sq : mat3N ^ 2 = mat3M := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [mat3N, mat3M, Matrix.mul_apply, Matrix.single]

private lemma mat3N_cube : mat3N ^ 3 = 0 := by
  rw [pow_succ, mat3N_sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [mat3N, mat3M, Matrix.mul_apply, Matrix.single]

private lemma mat3M_sq : mat3M ^ 2 = 0 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [mat3M, Matrix.mul_apply, Matrix.single]

/-- Positive non-vacuity witness on `Matrix (Fin 3) (Fin 3) ℚ`: there exists a commuting pair
`(A, B)` of distinct nonzero adjoint-nilpotent matrices. -/
theorem exists_commuting_adNilpotent_pair_matrix3_rat :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℚ,
      A ≠ 0 ∧ B ≠ 0 ∧ A ≠ B ∧
      (A, B) ∈ CommutingVariety (Matrix (Fin 3) (Fin 3) ℚ) ∧
      IsNilpotent (ad ℚ (Matrix (Fin 3) (Fin 3) ℚ) A) ∧
      IsNilpotent (ad ℚ (Matrix (Fin 3) (Fin 3) ℚ) B) := by
  have hA_ne : mat3N ≠ 0 := fun h ↦ by
    have h01 : mat3N 0 1 = 0 := by rw [h]; rfl
    norm_num [mat3N, Matrix.single] at h01
  have hB_ne : mat3M ≠ 0 := fun h ↦ by
    have h02 : mat3M 0 2 = 0 := by rw [h]; rfl
    norm_num [mat3M, Matrix.single] at h02
  have hAB_ne : mat3N ≠ mat3M := fun h ↦ by
    have h01 : mat3N 0 1 = mat3M 0 1 := by rw [h]
    norm_num [mat3N, mat3M, Matrix.single] at h01
  have hcomm : IsCommutingPair (mat3N, mat3M) := by
    rw [isCommutingPair_iff, LieRing.of_associative_ring_bracket, ← mat3N_sq]
    simp [sq, mul_assoc]
  exact ⟨mat3N, mat3M, hA_ne, hB_ne, hAB_ne, hcomm,
    isNilpotent_ad_of_pow_eq_zero mat3N_cube, isNilpotent_ad_of_pow_eq_zero mat3M_sq⟩

/-- Negative witness on `Matrix (Fin 2) (Fin 2) ℚ`: the nonzero matrices `(mat2H, mat2E)` do not
lie in `CommutingVariety`. -/
theorem exists_not_mem_commutingVariety_matrix2_rat :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ,
      A ≠ 0 ∧ B ≠ 0 ∧ (A, B) ∉ CommutingVariety (Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨mat2H, mat2E, isSl2Triple_mat2.h_ne_zero, isSl2Triple_mat2.e_ne_zero, fun h ↦ ?_⟩
  rw [mem_commutingVariety_iff, isCommutingPair_iff] at h
  have h01 : ⁅mat2H, mat2E⁆ 0 1 = 0 := by rw [h]; rfl
  rw [isSl2Triple_mat2.lie_h_e_nsmul] at h01
  norm_num [mat2E, Matrix.single] at h01

/-- Negative witness on `Matrix (Fin 2) (Fin 2) ℚ`: the nonzero semisimple matrix `mat2H` is not
adjoint-nilpotent. -/
theorem exists_not_isNilpotent_ad_matrix2_rat :
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ,
      A ≠ 0 ∧ ¬ IsNilpotent (ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) A) := by
  refine ⟨mat2H, isSl2Triple_mat2.h_ne_zero, ?_⟩
  rintro ⟨m, hm⟩
  have h0 : ((ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) mat2H) ^ m) mat2E = 0 := by rw [hm]; rfl
  rw [ad_mat2H_pow_mat2E] at h0
  have h01 : (((2 : ℚ) ^ m) • mat2E) 0 1 = 0 := by rw [h0]; rfl
  simp [mat2E, Matrix.single] at h01

/-- Negative witness on `Matrix (Fin 2) (Fin 2) ℚ`: the nonzero scalar matrix `1` has centralizer
dimension `4 ≠ 2` and therefore fails `IsRegularLieElem ℚ 2`. -/
theorem exists_not_isRegularLieElem_matrix2_rat :
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ, A ≠ 0 ∧ ¬ IsRegularLieElem ℚ 2 A := by
  refine ⟨1, one_ne_zero, fun h ↦ ?_⟩
  rw [isRegularLieElem_iff] at h
  have htop : centralizerSubalgebra ℚ (1 : Matrix (Fin 2) (Fin 2) ℚ) = ⊤ := by
    ext C
    simp [mem_centralizerSubalgebra_iff, LieRing.of_associative_ring_bracket]
  rw [htop] at h
  have h4 : Module.finrank ℚ (⊤ : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)) = 4 := by
    have heq : Module.finrank ℚ (⊤ : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)) =
        Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
      exact (LieSubalgebra.topEquiv (R := ℚ) (L :=
        Matrix (Fin 2) (Fin 2) ℚ)).toLinearEquiv.finrank_eq
    rw [heq, Module.finrank_matrix]
    norm_num
  omega

/-- Negative witness on `Matrix (Fin 2) (Fin 2) ℚ`: for the standard `sl₂`-triple `(h, e, f)`,
the Cartan element `h` does not belong to `TauCeti.slodowySlice ℚ f e`. -/
theorem exists_not_mem_slodowySlice_matrix2_rat :
    ∃ h e f : Matrix (Fin 2) (Fin 2) ℚ,
      IsSl2Triple h e f ∧ h ∉ TauCeti.slodowySlice ℚ f e := by
  refine ⟨mat2H, mat2E, mat2F, isSl2Triple_mat2, fun hmem ↦ ?_⟩
  rw [TauCeti.mem_slodowySlice, lie_sub, ← lie_skew mat2E mat2H,
    isSl2Triple_mat2.lie_h_e_nsmul, isSl2Triple_mat2.lie_e_f] at hmem
  have h00 : (-(2 • mat2E) - mat2H) 0 0 = 0 := by rw [hmem]; rfl
  norm_num [mat2H, mat2E, Matrix.single] at h00

end Witnesses

end AssociativeAndMatrix

end LieAlgebra

namespace IsSl2Triple

variable {R : Type*} {L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- A Lie algebra equivalence transports an `sl₂`-triple to an `sl₂`-triple. -/
theorem map_lieEquiv (φ : L ≃ₗ⁅R⁆ L') {h e f : L} (t : IsSl2Triple h e f) :
    IsSl2Triple (φ h) (φ e) (φ f) where
  h_ne_zero hh := t.h_ne_zero (φ.toLinearEquiv.injective (by change φ h = φ 0; rw [hh, map_zero]))
  lie_e_f := by rw [← φ.map_lie, t.lie_e_f]
  lie_h_e_nsmul := by rw [← φ.map_lie, t.lie_h_e_nsmul, map_nsmul]
  lie_h_f_nsmul := by rw [← φ.map_lie, t.lie_h_f_nsmul, map_neg, map_nsmul]

end IsSl2Triple

end
