module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.FiveLemma

/-!
# Rees Filtrations, Five-Lemma Induction, and Pullback-Square Criteria

Quasi-coherent modules on `𝔸¹_- / 𝔾_m` and `𝔸¹_+ / 𝔾_m` via the Rees equivalence
(`DecreasingFiltration`, `IncreasingFiltration`), twisting, sign reversal (`i ↦ -i`), filtered
linear maps, five-lemma induction, pullback-square criteria, and arithmetic invertibility.

## Main declarations

- `DecreasingFiltration`, `stepIter`, `stepLe`, `ofSubmodules`, `gradedPiece`, `twist`,
  `twistGradedPieceEquiv`, `quotientAt`, `pieceQuotient`, `pieceQuotientEquivQuotientAt`,
  `IncreasingFiltration`, `HasLowerBound`, `HasLowerBound.twist`, `toIncreasing`, `toDecreasing`,
  `IncreasingFiltration.colimit_ext`.
- `FilteredLinearMap`, `FilteredLinearMap.gradedMap`, `FilteredLinearMap.quotientMap`,
  `FilteredLinearMap.pieceQuotientMap`,
  `FilteredLinearMap.bijective_pieceQuotientMap_of_gradedMap_bijective`,
  `FilteredLinearMap.bijective_quotientMap_of_gradedMap_bijective`.
- `IncFilteredLinearMap`, `IncFilteredLinearMap.gradedMap`, `IncFilteredLinearMap.colimitMap`,
  `IncFilteredLinearMap.twist`, `IncFilteredLinearMap.bijective_map_of_gradedMap_bijective`,
  `IncFilteredLinearMap.bijective_colimitMap_of_bijective_map`,
  `IncFilteredLinearMap.bijective_colimitMap_of_gradedMap_bijective`.
- `LinearMap.squarePullback`, `LinearMap.squareToPullback`, `LinearMap.squareQuotientMap`,
  `LinearMap.isPullback_iff_quotient_injective`, `LinearMap.isPullback_iff_quotient_bijective`,
  `FilteredLinearMap.pullbackEquivOfQuotientBijective`,
  `FilteredLinearMap.pullbackEquivOfGradedBijective`, `isUnit_neg_intCast_of_algebra_rat`,
  `isUnit_neg_intCast_of_coprime_prime`, and `[Nontrivial]` witnesses (`ℤ`, `ℚ`, `ZMod p`).
-/

@[expose] public section

universe u v
open scoped DirectSum

namespace AlgebraicGeometry

section Decreasing

/-- A decreasing `ℤ`-indexed filtration on an `R`-module `underlying` (modeling a quasi-coherent
module on `𝔸¹_- / 𝔾_m` via the Rees equivalence). -/
structure DecreasingFiltration (R : Type u) [CommRing R] where
  /-- Degree-`i` filtered piece. -/
  piece : ℤ → Type v
  /-- Additive commutative group structure on each `piece i`. -/
  [addCommGroup : ∀ i : ℤ, AddCommGroup (piece i)]
  /-- `R`-module structure on each `piece i`. -/
  [module : ∀ i : ℤ, Module R (piece i)]
  /-- Transition map `piece (i + 1) →ₗ[R] piece i`. -/
  step (i : ℤ) : piece (i + 1) →ₗ[R] piece i
  /-- Underlying `R`-module (`M^{-∞}`). -/
  underlying : Type v
  /-- Additive commutative group structure on `underlying`. -/
  [underlyingAddCommGroup : AddCommGroup underlying]
  /-- `R`-module structure on `underlying`. -/
  [underlyingModule : Module R underlying]
  /-- Canonical map `piece i →ₗ[R] underlying`. -/
  toUnderlying (i : ℤ) : piece i →ₗ[R] underlying
  /-- Compatibility of `toUnderlying` with `step`. -/
  toUnderlying_step : ∀ (i : ℤ) (x : piece (i + 1)),
    toUnderlying i (step i x) = toUnderlying (i + 1) x

attribute [instance] DecreasingFiltration.addCommGroup DecreasingFiltration.underlyingAddCommGroup
attribute [instance 1100] DecreasingFiltration.module DecreasingFiltration.underlyingModule
attribute [simp, grind =] DecreasingFiltration.toUnderlying_step

namespace DecreasingFiltration
variable {R : Type u} [CommRing R]

/-- Transport equivalence `F.piece i ≃ₗ[R] F.piece j` along an index equality `i = j`. -/
def castPiece (F : DecreasingFiltration R) {i j : ℤ} (h : i = j) :
    F.piece i ≃ₗ[R] F.piece j := by
  subst h; exact LinearEquiv.refl R (F.piece i)

@[simp] theorem castPiece_refl (F : DecreasingFiltration R) (i : ℤ) (x : F.piece i) :
    F.castPiece rfl x = x := rfl

@[simp] theorem castPiece_castPiece (F : DecreasingFiltration R) {i j k : ℤ} (h₁ : i = j)
    (h₂ : j = k) (x : F.piece i) :
    F.castPiece h₂ (F.castPiece h₁ x) = F.castPiece (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

@[simp, grind =] theorem toUnderlying_castPiece (F : DecreasingFiltration R) {i j : ℤ} (h : i = j)
    (x : F.piece i) : F.toUnderlying j (F.castPiece h x) = F.toUnderlying i x := by subst h; rfl

private theorem castPiece_step (F : DecreasingFiltration R) {i i' j : ℤ} (hi : i = i')
    (hj : i' + 1 = j) (x : F.piece j) :
    F.castPiece hi.symm (F.step i' (F.castPiece hj.symm x)) =
      F.step i (F.castPiece (by omega) x) := by subst hi; rfl

/-- Iterated `n`-step transition map `F.piece (i + n) →ₗ[R] F.piece i`. -/
def stepIter (F : DecreasingFiltration R) :
    (n : ℕ) → (i : ℤ) → F.piece (i + n) →ₗ[R] F.piece i
  | 0, i => (F.castPiece (show i + ((0 : ℕ) : ℤ) = i from by omega)).toLinearMap
  | n + 1, i => (F.stepIter n i).comp ((F.step (i + n)).comp
      (F.castPiece (show i + ((n + 1 : ℕ) : ℤ) = (i + n) + 1 from by omega)).toLinearMap)

theorem stepIter_zero (F : DecreasingFiltration R) (i : ℤ) (x : F.piece (i + (0 : ℕ))) :
    F.stepIter 0 i x = F.castPiece (by omega) x := rfl

theorem stepIter_succ (F : DecreasingFiltration R) (n : ℕ) (i : ℤ)
    (x : F.piece (i + ((n + 1 : ℕ) : ℤ))) :
    F.stepIter (n + 1) i x = F.stepIter n i (F.step (i + n) (F.castPiece (by omega) x)) := rfl

@[simp, grind =] theorem toUnderlying_stepIter (F : DecreasingFiltration R) (n : ℕ) (i : ℤ)
    (x : F.piece (i + n)) : F.toUnderlying i (F.stepIter n i x) = F.toUnderlying (i + n) x := by
  induction n generalizing i with
  | zero => rw [stepIter_zero, toUnderlying_castPiece]
  | succ n ih => rw [stepIter_succ, ih, toUnderlying_step, toUnderlying_castPiece]

/-- `F.stepIter n i` is injective whenever `F.step j` is injective for all `i ≤ j < i + n`. -/
theorem stepIter_injective (F : DecreasingFiltration R) (n : ℕ) (i : ℤ)
    (hstep : ∀ j, i ≤ j → j < i + n → Function.Injective (F.step j)) :
    Function.Injective (F.stepIter n i) := by
  induction n with
  | zero => exact (F.castPiece _).injective
  | succ n ih =>
      intro _ _ hxy
      exact (F.castPiece _).injective (hstep (i + n) (by omega) (by omega)
        (ih (fun j h1 h2 ↦ hstep j h1 (by omega)) hxy))

private theorem stepIter_eq_of_eq (F : DecreasingFiltration R) {m n : ℕ} (hmn : m = n) (i : ℤ)
    {k : ℤ} (hk : i + (n : ℤ) = k) (x : F.piece k) :
    F.stepIter m i (F.castPiece (by omega) x) = F.stepIter n i (F.castPiece hk.symm x) := by
  subst hmn; rfl

private theorem stepIter_step_cast (F : DecreasingFiltration R) (k : ℕ) {i b d : ℤ}
    (hb : i + (k : ℤ) = b) (hd : b + 1 = d) (x : F.piece d) :
    F.stepIter k i (F.castPiece hb.symm (F.step b (F.castPiece hd.symm x))) =
      F.stepIter k i (F.step (i + k) (F.castPiece (by omega) x)) := by subst hb; rfl

private theorem stepIter_comp_stepIter (F : DecreasingFiltration R) (m n : ℕ) (i j : ℤ)
    (hj : i + (m : ℤ) = j) (x : F.piece (j + n)) :
    F.stepIter m i (F.castPiece hj.symm (F.stepIter n j x)) =
      F.stepIter (m + n) i (F.castPiece (by omega) x) := by
  induction n with
  | zero => rw [stepIter_zero, castPiece_castPiece]; subst hj; rfl
  | succ n ih =>
      rw [stepIter_succ, ih (F.step (j + n) (F.castPiece (by omega) x))]
      have h1 : F.stepIter (m + (n + 1)) i (F.castPiece (by omega) x) =
          F.stepIter (m + n) i (F.step (i + ((m + n : ℕ) : ℤ)) (F.castPiece (by omega) x)) := by
        change F.stepIter ((m + n) + 1) i _ = _; rw [stepIter_succ, castPiece_castPiece]
      rw [h1]; exact stepIter_step_cast F (m + n) (by omega) (by omega) x

/-- Transition map `F.piece j →ₗ[R] F.piece i` for any `i ≤ j`. -/
def stepLe (F : DecreasingFiltration R) {i j : ℤ} (h : i ≤ j) : F.piece j →ₗ[R] F.piece i :=
  (F.stepIter (j - i).toNat i).comp (F.castPiece (by omega)).toLinearMap

@[simp] theorem stepLe_refl (F : DecreasingFiltration R) (i : ℤ) (x : F.piece i) :
    F.stepLe le_rfl x = x := by
  change F.stepIter (i - i).toNat i (F.castPiece _ x) = x
  rw [stepIter_eq_of_eq F (show (i - i).toNat = 0 from by omega) i (by omega) x,
    stepIter_zero, castPiece_castPiece, castPiece_refl]

@[simp] theorem stepLe_add_one (F : DecreasingFiltration R) (i : ℤ) (x : F.piece (i + 1)) :
    F.stepLe (by omega : i ≤ i + 1) x = F.step i x := by
  change F.stepIter ((i + 1) - i).toNat i (F.castPiece _ x) = F.step i x
  rw [stepIter_eq_of_eq F (show ((i + 1) - i).toNat = 1 from by omega) i (by omega) x,
    stepIter_succ, stepIter_zero, castPiece_castPiece,
    castPiece_step F (by omega) (by omega) x, castPiece_refl]

/-- Transitivity of transition maps `F.stepLe hij` and `F.stepLe hjk`. -/
theorem stepLe_trans (F : DecreasingFiltration R) {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k)
    (x : F.piece k) : F.stepLe hij (F.stepLe hjk x) = F.stepLe (hij.trans hjk) x := by
  change F.stepIter (j - i).toNat i (F.castPiece _ (F.stepIter (k - j).toNat j
    (F.castPiece _ x))) = F.stepIter (k - i).toNat i (F.castPiece _ x)
  rw [stepIter_comp_stepIter F (j - i).toNat (k - j).toNat i j (by omega) _, castPiece_castPiece]
  exact stepIter_eq_of_eq F (by omega) i (by omega) x

@[simp, grind =] theorem toUnderlying_stepLe (F : DecreasingFiltration R) {i j : ℤ} (h : i ≤ j)
    (x : F.piece j) : F.toUnderlying i (F.stepLe h x) = F.toUnderlying j x := by simp [stepLe]

/-- `F.stepLe h` is injective whenever `F.step k` is injective for all `i ≤ k < j`. -/
theorem stepLe_injective (F : DecreasingFiltration R) {i j : ℤ} (h : i ≤ j)
    (hstep : ∀ k, i ≤ k → k < j → Function.Injective (F.step k)) :
    Function.Injective (F.stepLe h) :=
  (F.stepIter_injective (j - i).toNat i fun k h1 h2 ↦ hstep k h1 (by omega)).comp
    (F.castPiece _).injective

/-- Decreasing filtration on `M` induced by an antitone family `F : ℤ → Submodule R M`. -/
def ofSubmodules {M : Type v} [AddCommGroup M] [Module R M] (F : ℤ → Submodule R M)
    (hF : Antitone F) : DecreasingFiltration R where
  piece i := F i; step i := Submodule.inclusion (hF (by omega : i ≤ i + 1))
  underlying := M; toUnderlying i := (F i).subtype; toUnderlying_step _ _ := rfl

@[simp, grind =] theorem ofSubmodules_step_apply {M : Type v} [AddCommGroup M] [Module R M]
    (F : ℤ → Submodule R M) (hF : Antitone F) (i : ℤ) (x : F (i + 1)) :
    ((ofSubmodules F hF).step i x : F i) = ⟨x.1, hF (by omega : i ≤ i + 1) x.2⟩ := rfl

@[simp, grind =] theorem ofSubmodules_toUnderlying_apply {M : Type v} [AddCommGroup M] [Module R M]
    (F : ℤ → Submodule R M) (hF : Antitone F) (i : ℤ) (x : F i) :
    (ofSubmodules F hF).toUnderlying i x = (x : M) := rfl

/-- Transition maps of `ofSubmodules F hF` are injective. -/
theorem ofSubmodules_step_injective {M : Type v} [AddCommGroup M] [Module R M]
    (F : ℤ → Submodule R M) (hF : Antitone F) (i : ℤ) :
    Function.Injective ((ofSubmodules F hF).step i) :=
  Submodule.inclusion_injective (hF (by omega : i ≤ i + 1))

/-- The degree-`i` associated graded quotient `F.piece i ⧸ range (F.step i)`. -/
abbrev gradedPiece (F : DecreasingFiltration R) (i : ℤ) : Type v :=
  F.piece i ⧸ LinearMap.range (F.step i)

/-- Canonical quotient projection `F.piece i →ₗ[R] F.gradedPiece i`. -/
def gradedMk (F : DecreasingFiltration R) (i : ℤ) : F.piece i →ₗ[R] F.gradedPiece i :=
  (LinearMap.range (F.step i)).mkQ

/-- Surjectivity of `F.gradedMk i`. -/
theorem gradedMk_surjective (F : DecreasingFiltration R) (i : ℤ) :
    Function.Surjective (F.gradedMk i) := Submodule.mkQ_surjective _

@[simp, grind =] theorem gradedMk_eq_zero_iff (F : DecreasingFiltration R) (i : ℤ)
    (x : F.piece i) : F.gradedMk i x = 0 ↔ x ∈ LinearMap.range (F.step i) :=
  Submodule.Quotient.mk_eq_zero _

/-- Shift (twist) a decreasing filtration `F` by `k : ℤ`: `(F.twist k).piece i = F.piece
(i + k)`. -/
def twist (F : DecreasingFiltration R) (k : ℤ) : DecreasingFiltration R where
  piece i := F.piece (i + k)
  step i := (F.step (i + k)).comp (F.castPiece (Int.add_right_comm i 1 k)).toLinearMap
  underlying := F.underlying; toUnderlying i := F.toUnderlying (i + k)
  toUnderlying_step i x := by simp only [LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, toUnderlying_step, toUnderlying_castPiece]

@[simp, grind =] theorem twist_step_apply (F : DecreasingFiltration R) (k i : ℤ)
    (x : F.piece ((i + 1) + k)) :
    (F.twist k).step i x = F.step (i + k) (F.castPiece (Int.add_right_comm i 1 k) x) := rfl

@[simp, grind =] theorem twist_toUnderlying_apply (F : DecreasingFiltration R) (k i : ℤ)
    (x : F.piece (i + k)) : (F.twist k).toUnderlying i x = F.toUnderlying (i + k) x := rfl

/-- Degree shift induces `(F.twist k).gradedPiece i ≃ₗ[R] F.gradedPiece (i + k)`. -/
def twistGradedPieceEquiv (F : DecreasingFiltration R) (k i : ℤ) :
    (F.twist k).gradedPiece i ≃ₗ[R] F.gradedPiece (i + k) :=
  Submodule.quotEquivOfEq _ _ (by
    ext y; refine ⟨fun ⟨x, hx⟩ ↦ ⟨_, hx⟩, fun ⟨x, hx⟩ ↦
      ⟨(F.castPiece (Int.add_right_comm i 1 k)).symm x, ?_⟩⟩
    rw [twist_step_apply, LinearEquiv.apply_symm_apply]; exact hx)

@[simp, grind =] theorem twistGradedPieceEquiv_mk (F : DecreasingFiltration R) (k i : ℤ)
    (x : F.piece (i + k)) :
    F.twistGradedPieceEquiv k i ((F.twist k).gradedMk i x) = F.gradedMk (i + k) x := rfl

@[simp, grind =] theorem twistGradedPieceEquiv_symm_mk (F : DecreasingFiltration R) (k i : ℤ)
    (x : F.piece (i + k)) :
    (F.twistGradedPieceEquiv k i).symm (F.gradedMk (i + k) x) = (F.twist k).gradedMk i x := rfl

/-- The quotient `F.underlying ⧸ range (F.toUnderlying i)` representing `M^{-∞} / M^i`. -/
abbrev quotientAt (F : DecreasingFiltration R) (i : ℤ) : Type v :=
  F.underlying ⧸ LinearMap.range (F.toUnderlying i)

/-- Canonical quotient projection `F.underlying →ₗ[R] F.quotientAt i`. -/
def quotientMk (F : DecreasingFiltration R) (i : ℤ) : F.underlying →ₗ[R] F.quotientAt i :=
  (LinearMap.range (F.toUnderlying i)).mkQ

/-- Surjectivity of `F.quotientMk i`. -/
theorem quotientMk_surjective (F : DecreasingFiltration R) (i : ℤ) :
    Function.Surjective (F.quotientMk i) := Submodule.mkQ_surjective _

/-- The truncated quotient `F.piece a ⧸ range (F.stepLe h)` representing `M^a / M^b`
(`a ≤ b`). -/
abbrev pieceQuotient (F : DecreasingFiltration R) (a b : ℤ) (h : a ≤ b) : Type v :=
  F.piece a ⧸ LinearMap.range (F.stepLe h)

/-- Canonical quotient projection `F.piece a →ₗ[R] F.pieceQuotient a b h`. -/
def pieceQuotientMk (F : DecreasingFiltration R) {a b : ℤ} (h : a ≤ b) :
    F.piece a →ₗ[R] F.pieceQuotient a b h := (LinearMap.range (F.stepLe h)).mkQ

/-- Surjectivity of `F.pieceQuotientMk h`. -/
theorem pieceQuotientMk_surjective (F : DecreasingFiltration R) {a b : ℤ} (h : a ≤ b) :
    Function.Surjective (F.pieceQuotientMk h) := Submodule.mkQ_surjective _

/-- When `F.toUnderlying a` is bijective, `F.pieceQuotient a b h` is canonically `R`-linearly
equivalent to `F.quotientAt b`. -/
noncomputable def pieceQuotientEquivQuotientAt (F : DecreasingFiltration R) {a b : ℤ}
    (h : a ≤ b) (ha : Function.Bijective (F.toUnderlying a)) :
    F.pieceQuotient a b h ≃ₗ[R] F.quotientAt b :=
  Submodule.Quotient.equiv (LinearMap.range (F.stepLe h)) (LinearMap.range (F.toUnderlying b))
    (LinearEquiv.ofBijective (F.toUnderlying a) ha) (by
      ext z; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe,
        LinearEquiv.ofBijective_apply]
      refine ⟨fun ⟨_, ⟨y, hy⟩, hz⟩ ↦
          ⟨y, by rw [← hz, ← hy, F.toUnderlying_stepLe]⟩,
        fun ⟨y, hy⟩ ↦ ⟨F.stepLe h y, ⟨y, rfl⟩, by rw [F.toUnderlying_stepLe, hy]⟩⟩)

@[simp, grind =] theorem pieceQuotientEquivQuotientAt_mk (F : DecreasingFiltration R) {a b : ℤ}
    (h : a ≤ b) (ha : Function.Bijective (F.toUnderlying a)) (x : F.piece a) :
    F.pieceQuotientEquivQuotientAt h ha (F.pieceQuotientMk h x) =
      F.quotientMk b (F.toUnderlying a x) := rfl

end DecreasingFiltration

end Decreasing

section Increasing

/-- An increasing `ℤ`-indexed filtration of `R`-modules (modeling a quasi-coherent module on
`𝔸¹_+ / 𝔾_m` via the Rees equivalence). -/
structure IncreasingFiltration (R : Type u) [CommRing R] where
  /-- Degree-`i` filtered piece. -/
  piece : ℤ → Type v
  /-- Additive commutative group structure on each `piece i`. -/
  [addCommGroup : ∀ i : ℤ, AddCommGroup (piece i)]
  /-- `R`-module structure on each `piece i`. -/
  [module : ∀ i : ℤ, Module R (piece i)]
  /-- Transition map `piece i →ₗ[R] piece (i + 1)`. -/
  step (i : ℤ) : piece i →ₗ[R] piece (i + 1)

attribute [instance] IncreasingFiltration.addCommGroup
attribute [instance 1100] IncreasingFiltration.module

namespace IncreasingFiltration
variable {R : Type u} [CommRing R]

/-- Transport equivalence `G.piece i ≃ₗ[R] G.piece j` along an index equality `i = j`. -/
def castPiece (G : IncreasingFiltration R) {i j : ℤ} (h : i = j) :
    G.piece i ≃ₗ[R] G.piece j := by
  subst h; exact LinearEquiv.refl R (G.piece i)

@[simp] theorem castPiece_refl (G : IncreasingFiltration R) (i : ℤ) (x : G.piece i) :
    G.castPiece rfl x = x := rfl

@[simp] theorem castPiece_castPiece (G : IncreasingFiltration R) {i j k : ℤ} (h₁ : i = j)
    (h₂ : j = k) (x : G.piece i) :
    G.castPiece h₂ (G.castPiece h₁ x) = G.castPiece (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

private theorem castPiece_step (G : IncreasingFiltration R) {a b c : ℤ} (hab : a = b)
    (hbc : b + 1 = c) (x : G.piece a) :
    G.castPiece hbc (G.step b (G.castPiece hab x)) = G.castPiece (by omega) (G.step a x) := by
  subst hab; rfl

/-- Incoming transition map `G.piece (i - 1) →ₗ[R] G.piece i` along `(i - 1) + 1 = i`. -/
def prevStep (G : IncreasingFiltration R) (i : ℤ) : G.piece (i - 1) →ₗ[R] G.piece i :=
  (G.castPiece (Int.sub_add_cancel i 1)).toLinearMap.comp (G.step (i - 1))

/-- The degree-`i` associated graded quotient `G.piece i ⧸ range (G.prevStep i)`. -/
abbrev gradedPiece (G : IncreasingFiltration R) (i : ℤ) : Type v :=
  G.piece i ⧸ LinearMap.range (G.prevStep i)

/-- Canonical quotient projection `G.piece i →ₗ[R] G.gradedPiece i`. -/
def gradedMk (G : IncreasingFiltration R) (i : ℤ) : G.piece i →ₗ[R] G.gradedPiece i :=
  (LinearMap.range (G.prevStep i)).mkQ

/-- Surjectivity of `G.gradedMk i`. -/
theorem gradedMk_surjective (G : IncreasingFiltration R) (i : ℤ) :
    Function.Surjective (G.gradedMk i) := Submodule.mkQ_surjective _

@[simp, grind =] theorem gradedMk_eq_zero_iff (G : IncreasingFiltration R) (i : ℤ)
    (x : G.piece i) : G.gradedMk i x = 0 ↔ x ∈ LinearMap.range (G.prevStep i) :=
  Submodule.Quotient.mk_eq_zero _

/-- Shift (twist) an increasing filtration `G` by `k : ℤ`: `(G.twist k).piece i = G.piece
(i + k)`. -/
def twist (G : IncreasingFiltration R) (k : ℤ) : IncreasingFiltration R where
  piece i := G.piece (i + k)
  step i := (G.castPiece (Int.add_right_comm i k 1)).toLinearMap.comp (G.step (i + k))

@[simp, grind =] theorem twist_step_apply (G : IncreasingFiltration R) (k i : ℤ)
    (x : G.piece (i + k)) :
    (G.twist k).step i x = G.castPiece (Int.add_right_comm i k 1) (G.step (i + k) x) := rfl

@[simp] theorem twist_castPiece (G : IncreasingFiltration R) (k : ℤ) {a b : ℤ} (h : a = b)
    (x : G.piece (a + k)) : (G.twist k).castPiece h x = G.castPiece (by omega) x := by subst h; rfl

private theorem twist_prevStep_eq (G : IncreasingFiltration R) (k i : ℤ)
    (x : G.piece ((i - 1) + k)) : (G.twist k).prevStep i x =
      G.prevStep (i + k) (G.castPiece (by omega : (i - 1) + k = i + k - 1) x) := by
  have h1 : (G.twist k).prevStep i x =
      G.castPiece (by omega : ((i - 1) + 1) + k = i + k) ((G.twist k).step (i - 1) x) :=
    twist_castPiece G k (Int.sub_add_cancel i 1) ((G.twist k).step (i - 1) x)
  rw [h1, twist_step_apply, castPiece_castPiece]
  exact (G.castPiece_step (by omega) (by omega) x).symm

/-- Degree shift induces `(G.twist k).gradedPiece i ≃ₗ[R] G.gradedPiece (i + k)`. -/
def twistGradedPieceEquiv (G : IncreasingFiltration R) (k i : ℤ) :
    (G.twist k).gradedPiece i ≃ₗ[R] G.gradedPiece (i + k) :=
  Submodule.quotEquivOfEq _ _ (by
    ext y
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨G.castPiece (by omega) x,
        (G.twist_prevStep_eq k i x).symm.trans hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨G.castPiece (by omega) x, ?_⟩⟩
    rw [G.twist_prevStep_eq k i, castPiece_castPiece, castPiece_refl]; exact hx)

@[simp, grind =] theorem twistGradedPieceEquiv_mk (G : IncreasingFiltration R) (k i : ℤ)
    (x : G.piece (i + k)) :
    G.twistGradedPieceEquiv k i ((G.twist k).gradedMk i x) = G.gradedMk (i + k) x := rfl

@[simp, grind =] theorem twistGradedPieceEquiv_symm_mk (G : IncreasingFiltration R) (k i : ℤ)
    (x : G.piece (i + k)) :
    (G.twistGradedPieceEquiv k i).symm (G.gradedMk (i + k) x) = (G.twist k).gradedMk i x := rfl

/-- Hodge–Tate weight lower bound: `G.piece i` is a `Subsingleton` for all `i < w`. -/
def HasLowerBound (G : IncreasingFiltration R) (w : ℤ) : Prop :=
  ∀ i < w, Subsingleton (G.piece i)

/-- Definitional unfolding of `HasLowerBound`. -/
theorem hasLowerBound_def (G : IncreasingFiltration R) (w : ℤ) :
    G.HasLowerBound w = (∀ i < w, Subsingleton (G.piece i)) := rfl

@[grind =] theorem hasLowerBound_iff (G : IncreasingFiltration R) (w : ℤ) :
    G.HasLowerBound w ↔ ∀ i < w, Subsingleton (G.piece i) := Iff.rfl

/-- Twisting an increasing filtration by `k` shifts a Hodge–Tate lower bound `w` to `w - k`. -/
theorem HasLowerBound.twist {G : IncreasingFiltration R} {w : ℤ} (h : G.HasLowerBound w)
    (k : ℤ) : (G.twist k).HasLowerBound (w - k) := fun i hi ↦ h (i + k) (by omega)

@[simp] theorem hasLowerBound_twist_iff (G : IncreasingFiltration R) (w k : ℤ) :
    (G.twist k).HasLowerBound (w - k) ↔ G.HasLowerBound w :=
  ⟨fun h i hi ↦ @Equiv.subsingleton _ _ (G.castPiece (by omega : i = (i - k) + k)).toEquiv
    (h (i - k) (by omega)), fun h ↦ h.twist k⟩

/-- Relation submodule in `⨁ i : ℤ, G.piece i` equating `x` with `G.step i x`. -/
def colimitSubmodule (G : IncreasingFiltration R) : Submodule R (⨁ i : ℤ, G.piece i) :=
  Submodule.span R (Set.range fun p : Σ i : ℤ, G.piece i ↦
    DirectSum.lof R ℤ G.piece p.1 p.2 - DirectSum.lof R ℤ G.piece (p.1 + 1) (G.step p.1 p.2))

/-- Canonical colimit `R`-module `colim_{i : ℤ} G.piece i` of an increasing filtration. -/
abbrev colimit (G : IncreasingFiltration R) : Type v :=
  (⨁ i : ℤ, G.piece i) ⧸ G.colimitSubmodule

/-- Canonical `R`-linear insertion `G.piece i →ₗ[R] G.colimit`. -/
def toColimit (G : IncreasingFiltration R) (i : ℤ) : G.piece i →ₗ[R] G.colimit :=
  G.colimitSubmodule.mkQ.comp (DirectSum.lof R ℤ G.piece i)

@[simp, grind =] theorem toColimit_step (G : IncreasingFiltration R) (i : ℤ) (x : G.piece i) :
    G.toColimit (i + 1) (G.step i x) = G.toColimit i x := by
  symm; change G.colimitSubmodule.mkQ (DirectSum.lof R ℤ G.piece i x) =
    G.colimitSubmodule.mkQ (DirectSum.lof R ℤ G.piece (i + 1) (G.step i x))
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨⟨i, x⟩, rfl⟩

@[simp, grind =] theorem toColimit_castPiece (G : IncreasingFiltration R) {i j : ℤ} (h : i = j)
    (x : G.piece i) : G.toColimit j (G.castPiece h x) = G.toColimit i x := by subst h; rfl

/-- Two `R`-linear maps out of `G.colimit` are equal if they agree on every `G.toColimit i`. -/
theorem colimit_ext (G : IncreasingFiltration R) {M : Type*} [AddCommGroup M] [Module R M]
    {φ ψ : G.colimit →ₗ[R] M}
    (h : ∀ (i : ℤ) (x : G.piece i), φ (G.toColimit i x) = ψ (G.toColimit i x)) :
    φ = ψ := by
  ext i x; exact h i x

/-- Canonical sign-reversal conversion from increasing to decreasing filtrations via `i ↦ -i`,
with underlying module `G.colimit`. -/
def toDecreasing (G : IncreasingFiltration R) : DecreasingFiltration R where
  piece i := G.piece (-i); step i := (G.castPiece (by omega)).toLinearMap.comp (G.step (-(i + 1)))
  underlying := G.colimit; toUnderlying i := G.toColimit (-i)
  toUnderlying_step i x := by
    change G.toColimit (-i) (G.castPiece (by omega) (G.step (-(i + 1)) x)) =
      G.toColimit (-(i + 1)) x
    rw [toColimit_castPiece, toColimit_step]

@[simp, grind =] theorem toDecreasing_step_apply (G : IncreasingFiltration R) (i : ℤ)
    (x : G.piece (-(i + 1))) :
    G.toDecreasing.step i x = G.castPiece (by omega) (G.step (-(i + 1)) x) := rfl

@[simp, grind =] theorem toDecreasing_toUnderlying_apply (G : IncreasingFiltration R) (i : ℤ)
    (x : G.piece (-i)) : G.toDecreasing.toUnderlying i x = G.toColimit (-i) x := rfl

@[simp] theorem toDecreasing_castPiece (G : IncreasingFiltration R) {a b : ℤ} (h : a = b)
    (x : G.piece (-a)) :
    G.toDecreasing.castPiece h x = G.castPiece (congrArg Neg.neg h) x := by subst h; rfl

/-- Sign reversal identifies `G.toDecreasing.gradedPiece i` with `G.gradedPiece (-i)`. -/
def toDecreasingGradedPieceEquiv (G : IncreasingFiltration R) (i : ℤ) :
    G.toDecreasing.gradedPiece i ≃ₗ[R] G.gradedPiece (-i) :=
  Submodule.quotEquivOfEq _ _ (by
    have hcast : ∀ x : G.piece (-(i + 1)), G.toDecreasing.step i x =
        G.prevStep (-i) (G.castPiece (by omega : -(i + 1) = -i - 1) x) := fun x ↦
      (G.castPiece_step (by omega) (by omega) x).symm
    ext y; refine ⟨fun ⟨x, hx⟩ ↦ ⟨G.castPiece (by omega) x, (hcast x).symm.trans hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨G.castPiece (by omega) x, ?_⟩⟩
    rw [hcast, castPiece_castPiece, castPiece_refl]; exact hx)

@[simp, grind =] theorem toDecreasingGradedPieceEquiv_mk (G : IncreasingFiltration R) (i : ℤ)
    (x : G.piece (-i)) :
    G.toDecreasingGradedPieceEquiv i (G.toDecreasing.gradedMk i x) = G.gradedMk (-i) x := rfl

end IncreasingFiltration

namespace DecreasingFiltration
variable {R : Type u} [CommRing R]

/-- Canonical sign-reversal conversion from decreasing to increasing filtrations via `i ↦ -i`. -/
def toIncreasing (F : DecreasingFiltration R) : IncreasingFiltration R where
  piece i := F.piece (-i)
  step i := (F.step (-(i + 1))).comp (F.castPiece (by omega)).toLinearMap

@[simp, grind =] theorem toIncreasing_step_apply (F : DecreasingFiltration R) (i : ℤ)
    (x : F.piece (-i)) :
    F.toIncreasing.step i x = F.step (-(i + 1)) (F.castPiece (by omega) x) := rfl

@[simp] theorem toIncreasing_castPiece (F : DecreasingFiltration R) {a b : ℤ} (h : a = b)
    (x : F.piece (-a)) :
    F.toIncreasing.castPiece h x = F.castPiece (congrArg Neg.neg h) x := by subst h; rfl

/-- Sign reversal identifies `F.toIncreasing.gradedPiece i` with `F.gradedPiece (-i)`. -/
def toIncreasingGradedPieceEquiv (F : DecreasingFiltration R) (i : ℤ) :
    F.toIncreasing.gradedPiece i ≃ₗ[R] F.gradedPiece (-i) :=
  Submodule.quotEquivOfEq _ _ (by
    have hcast : ∀ x : F.piece (-(i - 1)), F.toIncreasing.prevStep i x =
        F.step (-i) (F.castPiece (by omega : -(i - 1) = -i + 1) x) := by
      intro x; change F.toIncreasing.castPiece (Int.sub_add_cancel i 1)
        (F.step (-((i - 1) + 1)) (F.castPiece _ x)) = F.step (-i) (F.castPiece _ x)
      rw [toIncreasing_castPiece]; exact F.castPiece_step (by omega) (by omega) x
    ext y; refine ⟨fun ⟨x, hx⟩ ↦ ⟨F.castPiece (by omega) x, (hcast x).symm.trans hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨F.castPiece (by omega) x, ?_⟩⟩
    rw [hcast, castPiece_castPiece, castPiece_refl]; exact hx)

@[simp, grind =] theorem toIncreasingGradedPieceEquiv_mk (F : DecreasingFiltration R) (i : ℤ)
    (x : F.piece (-i)) :
    F.toIncreasingGradedPieceEquiv i (F.toIncreasing.gradedMk i x) = F.gradedMk (-i) x := rfl

/-- Double sign reversal on a decreasing filtration identifies degree-`i` pieces canonically. -/
def toIncreasingToDecreasingPieceEquiv (F : DecreasingFiltration R) (i : ℤ) :
    F.toIncreasing.toDecreasing.piece i ≃ₗ[R] F.piece i := F.castPiece (neg_neg i)

end DecreasingFiltration

/-- Double sign reversal on an increasing filtration identifies degree-`i` pieces canonically. -/
def IncreasingFiltration.toDecreasingToIncreasingPieceEquiv {R : Type u} [CommRing R]
    (G : IncreasingFiltration R) (i : ℤ) :
    G.toDecreasing.toIncreasing.piece i ≃ₗ[R] G.piece i := G.castPiece (neg_neg i)

end Increasing

section FilteredMaps

variable {R : Type u} [CommRing R]

private theorem exact_zero_of_injective {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (g : A →ₗ[R] B) (hg : Function.Injective g) :
    Function.Exact (0 : PUnit.{1} →ₗ[R] A) g := fun z ↦
  ⟨fun hz ↦ ⟨(), ((injective_iff_map_eq_zero g).mp hg z hz).symm⟩,
    fun ⟨⟨⟩, hx⟩ ↦ by rw [← hx, LinearMap.zero_apply, map_zero]⟩

/-- A morphism of decreasing filtrations `F₁ → F₂`: degree-wise maps `map i` and
`underlyingMap` commuting with `step` and `toUnderlying`. -/
@[ext] structure FilteredLinearMap (F₁ F₂ : DecreasingFiltration R) where
  /-- Degree-`i` linear map `F₁.piece i →ₗ[R] F₂.piece i`. -/
  map (i : ℤ) : F₁.piece i →ₗ[R] F₂.piece i
  /-- Map on underlying modules `F₁.underlying →ₗ[R] F₂.underlying`. -/
  underlyingMap : F₁.underlying →ₗ[R] F₂.underlying
  /-- Commutation with transition maps `step`. -/
  map_step : ∀ (i : ℤ) (x : F₁.piece (i + 1)),
    map i (F₁.step i x) = F₂.step i (map (i + 1) x)
  /-- Commutation with `toUnderlying`. -/
  underlyingMap_toUnderlying : ∀ (i : ℤ) (x : F₁.piece i),
    underlyingMap (F₁.toUnderlying i x) = F₂.toUnderlying i (map i x)

attribute [simp, grind =] FilteredLinearMap.map_step FilteredLinearMap.underlyingMap_toUnderlying

namespace FilteredLinearMap

/-- Identity filtered linear map on `F`. -/
def id (F : DecreasingFiltration R) : FilteredLinearMap F F where
  map _ := LinearMap.id; underlyingMap := LinearMap.id
  map_step _ _ := rfl; underlyingMap_toUnderlying _ _ := rfl

/-- Composition of filtered linear maps. -/
def comp {F₁ F₂ F₃ : DecreasingFiltration R} (g : FilteredLinearMap F₂ F₃)
    (f : FilteredLinearMap F₁ F₂) : FilteredLinearMap F₁ F₃ where
  map i := (g.map i).comp (f.map i); underlyingMap := g.underlyingMap.comp f.underlyingMap
  map_step _ _ := by simp
  underlyingMap_toUnderlying _ _ := by simp

@[simp] theorem id_map (F : DecreasingFiltration R) (i : ℤ) (x : F.piece i) :
    (id F).map i x = x := rfl

@[simp] theorem id_underlyingMap (F : DecreasingFiltration R) (x : F.underlying) :
    (id F).underlyingMap x = x := rfl

@[simp] theorem comp_map {F₁ F₂ F₃ : DecreasingFiltration R} (g : FilteredLinearMap F₂ F₃)
    (f : FilteredLinearMap F₁ F₂) (i : ℤ) (x : F₁.piece i) :
    (g.comp f).map i x = g.map i (f.map i x) := rfl

@[simp] theorem comp_underlyingMap {F₁ F₂ F₃ : DecreasingFiltration R}
    (g : FilteredLinearMap F₂ F₃) (f : FilteredLinearMap F₁ F₂) (x : F₁.underlying) :
    (g.comp f).underlyingMap x = g.underlyingMap (f.underlyingMap x) := rfl

variable {F₁ F₂ : DecreasingFiltration R}

@[simp, grind =] theorem map_castPiece (f : FilteredLinearMap F₁ F₂) {i j : ℤ} (h : i = j)
    (x : F₁.piece i) :
    f.map j (F₁.castPiece h x) = F₂.castPiece h (f.map i x) := by subst h; rfl

@[simp, grind =] theorem map_stepIter (f : FilteredLinearMap F₁ F₂) (n : ℕ) (i : ℤ)
    (x : F₁.piece (i + n)) :
    f.map i (F₁.stepIter n i x) = F₂.stepIter n i (f.map (i + n) x) := by
  induction n generalizing i with
  | zero =>
      rw [DecreasingFiltration.stepIter_zero, DecreasingFiltration.stepIter_zero, map_castPiece]
  | succ n ih => rw [DecreasingFiltration.stepIter_succ, ih, map_step, map_castPiece]; rfl

@[simp, grind =] theorem map_stepLe (f : FilteredLinearMap F₁ F₂) {a b : ℤ} (h : a ≤ b)
    (x : F₁.piece b) : f.map a (F₁.stepLe h x) = F₂.stepLe h (f.map b x) := by
  simp [DecreasingFiltration.stepLe]

/-- Induced `R`-linear map on associated graded pieces `F₁.gradedPiece i →ₗ[R]
F₂.gradedPiece i`. -/
def gradedMap (f : FilteredLinearMap F₁ F₂) (i : ℤ) :
    F₁.gradedPiece i →ₗ[R] F₂.gradedPiece i :=
  Submodule.mapQ (LinearMap.range (F₁.step i)) (LinearMap.range (F₂.step i)) (f.map i)
    (by rintro _ ⟨x, rfl⟩; exact ⟨f.map (i + 1) x, (f.map_step i x).symm⟩)

@[simp, grind =] theorem gradedMap_mk (f : FilteredLinearMap F₁ F₂) (i : ℤ)
    (x : F₁.piece i) :
    f.gradedMap i (F₁.gradedMk i x) = F₂.gradedMk i (f.map i x) := rfl

/-- Induced `R`-linear map on underlying quotients
`F₁.quotientAt i →ₗ[R] F₂.quotientAt i`. -/
def quotientMap (f : FilteredLinearMap F₁ F₂) (i : ℤ) :
    F₁.quotientAt i →ₗ[R] F₂.quotientAt i :=
  Submodule.mapQ (LinearMap.range (F₁.toUnderlying i)) (LinearMap.range (F₂.toUnderlying i))
    f.underlyingMap (by
      rintro _ ⟨x, rfl⟩; exact ⟨f.map i x, (f.underlyingMap_toUnderlying i x).symm⟩)

@[simp, grind =] theorem quotientMap_mk (f : FilteredLinearMap F₁ F₂) (i : ℤ)
    (x : F₁.underlying) :
    f.quotientMap i (F₁.quotientMk i x) = F₂.quotientMk i (f.underlyingMap x) := rfl

/-- Induced `R`-linear map on truncated quotients `F₁.pieceQuotient a b h →ₗ[R]
F₂.pieceQuotient a b h`. -/
def pieceQuotientMap (f : FilteredLinearMap F₁ F₂) {a b : ℤ} (h : a ≤ b) :
    F₁.pieceQuotient a b h →ₗ[R] F₂.pieceQuotient a b h :=
  Submodule.mapQ (LinearMap.range (F₁.stepLe h)) (LinearMap.range (F₂.stepLe h)) (f.map a)
    (by rintro _ ⟨x, rfl⟩; exact ⟨f.map b x, (f.map_stepLe h x).symm⟩)

@[simp, grind =] theorem pieceQuotientMap_mk (f : FilteredLinearMap F₁ F₂) {a b : ℤ}
    (h : a ≤ b) (x : F₁.piece a) :
    f.pieceQuotientMap h (F₁.pieceQuotientMk h x) = F₂.pieceQuotientMk h (f.map a x) := rfl

/-- Degree-shift (twist) functor on filtered linear maps. -/
def twist (f : FilteredLinearMap F₁ F₂) (k : ℤ) :
    FilteredLinearMap (F₁.twist k) (F₂.twist k) where
  map i := f.map (i + k)
  underlyingMap := f.underlyingMap
  map_step i (x : F₁.piece ((i + 1) + k)) := by
    change f.map (i + k) (F₁.step (i + k) (F₁.castPiece (Int.add_right_comm i 1 k) x)) =
      F₂.step (i + k) (F₂.castPiece (Int.add_right_comm i 1 k) (f.map ((i + 1) + k) x))
    rw [map_step, map_castPiece]
  underlyingMap_toUnderlying i x := f.underlyingMap_toUnderlying (i + k) x

@[simp, grind =] theorem twist_map_apply (f : FilteredLinearMap F₁ F₂) (k i : ℤ)
    (x : F₁.piece (i + k)) : (f.twist k).map i x = f.map (i + k) x := rfl

@[simp, grind =] theorem twist_underlyingMap (f : FilteredLinearMap F₁ F₂) (k : ℤ) :
    (f.twist k).underlyingMap = f.underlyingMap := rfl

private theorem pieceQuotientProj_le (F : DecreasingFiltration R) {a b : ℤ} (hab : a ≤ b) :
    LinearMap.range (F.stepLe (by omega : a ≤ b + 1)) ≤ LinearMap.range (F.stepLe hab) := by
  rintro _ ⟨y, rfl⟩; exact ⟨F.step b y,
    by rw [← F.stepLe_add_one b y, F.stepLe_trans hab (by omega : b ≤ b + 1)]⟩

private def pieceQuotientIncl (F : DecreasingFiltration R) {a b : ℤ} (hab : a ≤ b) :
    F.gradedPiece b →ₗ[R] F.pieceQuotient a (b + 1) (by omega : a ≤ b + 1) :=
  (LinearMap.range (F.step b)).liftQ
    ((F.pieceQuotientMk (by omega : a ≤ b + 1)).comp (F.stepLe hab)) (by
      rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker, LinearMap.comp_apply, ← F.stepLe_add_one b y,
        F.stepLe_trans hab (by omega : b ≤ b + 1)]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩)

private def pieceQuotientProj (F : DecreasingFiltration R) {a b : ℤ} (hab : a ≤ b) :
    F.pieceQuotient a (b + 1) (by omega : a ≤ b + 1) →ₗ[R] F.pieceQuotient a b hab :=
  Submodule.factor (pieceQuotientProj_le F hab)

private theorem pieceQuotientIncl_injective (F : DecreasingFiltration R) {a b : ℤ} (hab : a ≤ b)
    (hinj : Function.Injective (F.stepLe hab)) : Function.Injective (pieceQuotientIncl F hab) := by
  rw [injective_iff_map_eq_zero]; intro z hz; obtain ⟨x, rfl⟩ := F.gradedMk_surjective b z
  change F.pieceQuotientMk _ (F.stepLe hab x) = 0 at hz
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  have hy' : F.stepLe hab (F.step b y) = F.stepLe hab x := by
    rw [← F.stepLe_add_one b y, F.stepLe_trans hab (by omega : b ≤ b + 1)]; exact hy
  exact (F.gradedMk_eq_zero_iff b x).mpr ⟨y, hinj hy'⟩

private theorem exact_pieceQuotientIncl_proj (F : DecreasingFiltration R) {a b : ℤ}
    (hab : a ≤ b) :
    Function.Exact (pieceQuotientIncl F hab) (pieceQuotientProj F hab) := by
  intro q; obtain ⟨x, rfl⟩ := F.pieceQuotientMk_surjective (by omega : a ≤ b + 1) q
  refine ⟨fun hq ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · change F.pieceQuotientMk hab x = 0 at hq
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
    exact ⟨F.gradedMk b y, congrArg (F.pieceQuotientMk _) hy⟩
  · rw [← hz]; obtain ⟨y, rfl⟩ := F.gradedMk_surjective b z
    change F.pieceQuotientMk hab (F.stepLe hab y) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩

private theorem bijective_pieceQuotientMap_aux (f : FilteredLinearMap F₁ F₂) (a : ℤ)
    (n : ℕ) :
    ∀ {b : ℤ} (hab : a ≤ b), (b - a).toNat = n →
      (∀ j, a ≤ j → j < b → Function.Injective (F₁.step j)) →
      (∀ j, a ≤ j → j < b → Function.Injective (F₂.step j)) →
      (∀ j, a ≤ j → j < b → Function.Bijective (f.gradedMap j)) →
      Function.Bijective (f.pieceQuotientMap hab) := by
  induction n with
  | zero =>
      intro b hab _ _ _ _; have heq : a = b := by omega
      subst heq
      have hsub₁ : Subsingleton (F₁.pieceQuotient a a hab) :=
        Submodule.Quotient.subsingleton_iff.mpr
          (LinearMap.range_eq_top.mpr fun x ↦ ⟨x, by simp⟩)
      have hsub₂ : Subsingleton (F₂.pieceQuotient a a hab) :=
        Submodule.Quotient.subsingleton_iff.mpr
          (LinearMap.range_eq_top.mpr fun x ↦ ⟨x, by simp⟩)
      exact ⟨fun _ _ _ ↦ @Subsingleton.elim _ hsub₁ _ _,
        fun _ ↦ ⟨0, @Subsingleton.elim _ hsub₂ _ _⟩⟩
  | succ n ih =>
      intro b hab hn hstep₁ hstep₂ hgr
      obtain ⟨b₀, rfl⟩ : ∃ b₀, b = b₀ + 1 := ⟨b - 1, by omega⟩
      have hab₀ : a ≤ b₀ := by omega
      have hih := ih hab₀ (by omega) (fun j h1 h2 ↦ hstep₁ j h1 (by omega))
        (fun j h1 h2 ↦ hstep₂ j h1 (by omega)) (fun j h1 h2 ↦ hgr j h1 (by omega))
      refine LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
        (0 : PUnit.{1} →ₗ[R] F₁.gradedPiece b₀) (pieceQuotientIncl F₁ hab₀)
        (pieceQuotientProj F₁ hab₀) (0 : F₁.pieceQuotient a b₀ hab₀ →ₗ[R] PUnit.{1})
        (0 : PUnit.{1} →ₗ[R] F₂.gradedPiece b₀) (pieceQuotientIncl F₂ hab₀)
        (pieceQuotientProj F₂ hab₀) (0 : F₂.pieceQuotient a b₀ hab₀ →ₗ[R] PUnit.{1})
        (0 : PUnit.{1} →ₗ[R] PUnit.{1}) (f.gradedMap b₀) (f.pieceQuotientMap hab)
        (f.pieceQuotientMap hab₀) (0 : PUnit.{1} →ₗ[R] PUnit.{1})
        (LinearMap.ext fun ⟨⟩ ↦ (map_zero (f.gradedMap b₀)).symm)
        (LinearMap.ext fun z ↦ by
          obtain ⟨y, rfl⟩ := F₁.gradedMk_surjective b₀ z
          change F₂.pieceQuotientMk hab (F₂.stepLe hab₀ (f.map b₀ y)) =
            f.pieceQuotientMap hab (F₁.pieceQuotientMk hab (F₁.stepLe hab₀ y))
          rw [pieceQuotientMap_mk, f.map_stepLe])
        (LinearMap.ext fun q ↦ by
          obtain ⟨x, rfl⟩ := F₁.pieceQuotientMk_surjective hab q; rfl)
        (LinearMap.ext fun _ ↦ rfl)
        (exact_zero_of_injective _ (pieceQuotientIncl_injective F₁ hab₀
          (F₁.stepLe_injective hab₀ fun k h1 h2 ↦ hstep₁ k h1 (by omega))))
        (exact_pieceQuotientIncl_proj F₁ hab₀)
        (fun x ↦ ⟨fun _ ↦ Submodule.factor_surjective (pieceQuotientProj_le F₁ hab₀) x,
          fun _ ↦ rfl⟩)
        (exact_zero_of_injective _ (pieceQuotientIncl_injective F₂ hab₀
          (F₂.stepLe_injective hab₀ fun k h1 h2 ↦ hstep₂ k h1 (by omega))))
        (exact_pieceQuotientIncl_proj F₂ hab₀)
        (fun x ↦ ⟨fun _ ↦ Submodule.factor_surjective (pieceQuotientProj_le F₂ hab₀) x,
          fun _ ↦ rfl⟩)
        (fun ⟨⟩ ↦ ⟨(), rfl⟩) (hgr b₀ hab₀ (by omega)) hih
        (fun ⟨⟩ ⟨⟩ _ ↦ rfl)

/-- **Five-lemma filtration induction**: if `F₁.step j` and `F₂.step j` are injective and
`f.gradedMap j` is bijective for all `a ≤ j < b`, then `f.pieceQuotientMap h` is bijective. -/
theorem bijective_pieceQuotientMap_of_gradedMap_bijective (f : FilteredLinearMap F₁ F₂)
    {a b : ℤ} (h : a ≤ b)
    (hstep₁ : ∀ j, a ≤ j → j < b → Function.Injective (F₁.step j))
    (hstep₂ : ∀ j, a ≤ j → j < b → Function.Injective (F₂.step j))
    (hgr : ∀ j, a ≤ j → j < b → Function.Bijective (f.gradedMap j)) :
    Function.Bijective (f.pieceQuotientMap h) :=
  bijective_pieceQuotientMap_aux f a (b - a).toNat h rfl hstep₁ hstep₂ hgr

/-- **Stabilization deduction**: if `F₁.toUnderlying a` and `F₂.toUnderlying a` are bijective
(`a ≤ b`), `F₁.step j` and `F₂.step j` are injective for `a ≤ j < b`, and `f.gradedMap j` is
bijective for `a ≤ j < b`, then `f.quotientMap b` is bijective. -/
theorem bijective_quotientMap_of_gradedMap_bijective (f : FilteredLinearMap F₁ F₂)
    {a b : ℤ} (h : a ≤ b) (ha₁ : Function.Bijective (F₁.toUnderlying a))
    (ha₂ : Function.Bijective (F₂.toUnderlying a))
    (hstep₁ : ∀ j, a ≤ j → j < b → Function.Injective (F₁.step j))
    (hstep₂ : ∀ j, a ≤ j → j < b → Function.Injective (F₂.step j))
    (hgr : ∀ j, a ≤ j → j < b → Function.Bijective (f.gradedMap j)) :
    Function.Bijective (f.quotientMap b) := by
  have hpq := f.bijective_pieceQuotientMap_of_gradedMap_bijective h hstep₁ hstep₂ hgr
  let e₁ := F₁.pieceQuotientEquivQuotientAt h ha₁
  let e₂ := F₂.pieceQuotientEquivQuotientAt h ha₂
  have hcomm : (f.quotientMap b).comp e₁.toLinearMap =
      e₂.toLinearMap.comp (f.pieceQuotientMap h) := by
    ext x; change f.quotientMap b (F₁.quotientMk b (F₁.toUnderlying a x)) =
      F₂.quotientMk b (F₂.toUnderlying a (f.map a x)); simp
  have hcomp : Function.Bijective ((f.quotientMap b).comp e₁.toLinearMap) := by
    rw [hcomm]; exact e₂.bijective.comp hpq
  exact ⟨fun x₁ x₂ hx ↦ e₁.symm.injective (hcomp.1 (by simpa using hx)),
    fun y ↦ ⟨e₁ (hcomp.2 y).choose, (hcomp.2 y).choose_spec⟩⟩

end FilteredLinearMap

/-- A morphism of increasing filtrations `G₁ → G₂`: degree-wise linear maps `map i`
commuting with `step`. -/
@[ext] structure IncFilteredLinearMap (G₁ G₂ : IncreasingFiltration.{u, v} R) where
  /-- Degree-`i` linear map `G₁.piece i →ₗ[R] G₂.piece i`. -/
  map (i : ℤ) : G₁.piece i →ₗ[R] G₂.piece i
  /-- Commutation with transition maps `step`. -/
  map_step : ∀ (i : ℤ) (x : G₁.piece i),
    map (i + 1) (G₁.step i x) = G₂.step i (map i x)

attribute [simp, grind =] IncFilteredLinearMap.map_step

namespace IncFilteredLinearMap

/-- Identity morphism on an increasing filtration `G`. -/
def id (G : IncreasingFiltration.{u, v} R) : IncFilteredLinearMap G G where
  map _ := LinearMap.id
  map_step _ _ := rfl

/-- Composition of morphisms of increasing filtrations. -/
def comp {G₁ G₂ G₃ : IncreasingFiltration.{u, v} R} (g : IncFilteredLinearMap G₂ G₃)
    (f : IncFilteredLinearMap G₁ G₂) : IncFilteredLinearMap G₁ G₃ where
  map i := (g.map i).comp (f.map i)
  map_step _ _ := by simp

@[simp] theorem id_map (G : IncreasingFiltration.{u, v} R) (i : ℤ) (x : G.piece i) :
    (id G).map i x = x := rfl

@[simp] theorem comp_map {G₁ G₂ G₃ : IncreasingFiltration.{u, v} R}
    (g : IncFilteredLinearMap G₂ G₃) (f : IncFilteredLinearMap G₁ G₂) (i : ℤ)
    (x : G₁.piece i) :
    (g.comp f).map i x = g.map i (f.map i x) := rfl

variable {G₁ G₂ : IncreasingFiltration.{u, v} R}

@[simp, grind =] theorem map_castPiece (f : IncFilteredLinearMap G₁ G₂) {i j : ℤ} (h : i = j)
    (x : G₁.piece i) :
    f.map j (G₁.castPiece h x) = G₂.castPiece h (f.map i x) := by subst h; rfl

@[simp, grind =] theorem map_prevStep (f : IncFilteredLinearMap G₁ G₂) (i : ℤ)
    (x : G₁.piece (i - 1)) :
    f.map i (G₁.prevStep i x) = G₂.prevStep i (f.map (i - 1) x) := by
  change f.map i (G₁.castPiece (Int.sub_add_cancel i 1) (G₁.step (i - 1) x)) =
    G₂.castPiece (Int.sub_add_cancel i 1) (G₂.step (i - 1) (f.map (i - 1) x))
  rw [map_castPiece, map_step]

/-- Induced `R`-linear map on associated graded pieces
`G₁.gradedPiece i →ₗ[R] G₂.gradedPiece i`. -/
def gradedMap (f : IncFilteredLinearMap G₁ G₂) (i : ℤ) :
    G₁.gradedPiece i →ₗ[R] G₂.gradedPiece i :=
  Submodule.mapQ (LinearMap.range (G₁.prevStep i)) (LinearMap.range (G₂.prevStep i)) (f.map i)
    (by rintro _ ⟨x, rfl⟩; exact ⟨f.map (i - 1) x, (f.map_prevStep i x).symm⟩)

@[simp, grind =] theorem gradedMap_mk (f : IncFilteredLinearMap G₁ G₂) (i : ℤ)
    (x : G₁.piece i) :
    f.gradedMap i (G₁.gradedMk i x) = G₂.gradedMk i (f.map i x) := rfl

/-- Induced `R`-linear map on colimits `G₁.colimit →ₗ[R] G₂.colimit`. -/
def colimitMap (f : IncFilteredLinearMap G₁ G₂) : G₁.colimit →ₗ[R] G₂.colimit :=
  G₁.colimitSubmodule.liftQ
    (DirectSum.toModule R ℤ G₂.colimit fun i ↦ (G₂.toColimit i).comp (f.map i)) (by
      rw [IncreasingFiltration.colimitSubmodule, Submodule.span_le]
      rintro _ ⟨⟨i, x⟩, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, DirectSum.toModule_lof,
        LinearMap.comp_apply, f.map_step, G₂.toColimit_step, sub_self])

@[simp, grind =] theorem colimitMap_toColimit (f : IncFilteredLinearMap G₁ G₂) (i : ℤ)
    (x : G₁.piece i) :
    f.colimitMap (G₁.toColimit i x) = G₂.toColimit i (f.map i x) := by
  change (DirectSum.toModule R ℤ G₂.colimit fun j ↦ (G₂.toColimit j).comp (f.map j))
    (DirectSum.lof R ℤ G₁.piece i x) = G₂.toColimit i (f.map i x)
  simp

@[simp] theorem colimitMap_id (G : IncreasingFiltration.{u, v} R) :
    (id G).colimitMap = LinearMap.id :=
  G.colimit_ext fun i x ↦ by simp

@[simp] theorem colimitMap_comp {G₁ G₂ G₃ : IncreasingFiltration.{u, v} R}
    (g : IncFilteredLinearMap G₂ G₃) (f : IncFilteredLinearMap G₁ G₂) :
    (g.comp f).colimitMap = g.colimitMap.comp f.colimitMap :=
  G₁.colimit_ext fun i x ↦ by simp

/-- Degree-shift (twist) functor on morphisms of increasing filtrations. -/
def twist (f : IncFilteredLinearMap G₁ G₂) (k : ℤ) :
    IncFilteredLinearMap (G₁.twist k) (G₂.twist k) where
  map i := f.map (i + k)
  map_step i (x : G₁.piece (i + k)) := by
    change f.map ((i + 1) + k)
        (G₁.castPiece (Int.add_right_comm i k 1) (G₁.step (i + k) x)) =
      G₂.castPiece (Int.add_right_comm i k 1) (G₂.step (i + k) (f.map (i + k) x))
    rw [map_castPiece, map_step]

@[simp, grind =] theorem twist_map_apply (f : IncFilteredLinearMap G₁ G₂) (k i : ℤ)
    (x : G₁.piece (i + k)) : (f.twist k).map i x = f.map (i + k) x := rfl

private theorem exact_prevStep_gradedMk (G : IncreasingFiltration.{u, v} R) (i : ℤ) :
    Function.Exact (G.prevStep i) (G.gradedMk i) := fun x ↦ by
  simp only [G.gradedMk_eq_zero_iff, LinearMap.mem_range, Set.mem_range]

private theorem prevStep_injective_of_lowerBound {G : IncreasingFiltration.{u, v} R}
    {w i : ℤ} (hb : G.HasLowerBound w) (hwi : w ≤ i)
    (hstep : ∀ j, w ≤ j → j < i → Function.Injective (G.step j)) :
    Function.Injective (G.prevStep i) := by
  by_cases hiw : i = w
  · intro _ _ _
    exact @Subsingleton.elim _ (hb (i - 1) (by omega)) _ _
  · exact (G.castPiece _).injective.comp (hstep (i - 1) (by omega) (by omega))

private theorem bijective_map_aux (f : IncFilteredLinearMap G₁ G₂) {w : ℤ}
    (hb₁ : G₁.HasLowerBound w) (hb₂ : G₂.HasLowerBound w) (n : ℕ) :
    ∀ {i : ℤ}, i < w + n →
      (∀ j, w ≤ j → j < i → Function.Injective (G₁.step j)) →
      (∀ j, w ≤ j → j < i → Function.Injective (G₂.step j)) →
      (∀ j, w ≤ j → j ≤ i → Function.Bijective (f.gradedMap j)) →
      Function.Bijective (f.map i) := by
  induction n with
  | zero =>
      intro i hi _ _ _
      exact ⟨fun _ _ _ ↦ @Subsingleton.elim _ (hb₁ i (by omega)) _ _,
        fun _ ↦ ⟨0, @Subsingleton.elim _ (hb₂ i (by omega)) _ _⟩⟩
  | succ n ih =>
      intro i hi hstep₁ hstep₂ hgr
      by_cases hiw : i < w
      · exact ih (by omega) hstep₁ hstep₂ hgr
      · have hwi : w ≤ i := by omega
        have hih := ih (i := i - 1) (by omega)
          (fun j h1 h2 ↦ hstep₁ j h1 (by omega))
          (fun j h1 h2 ↦ hstep₂ j h1 (by omega))
          (fun j h1 h2 ↦ hgr j h1 (by omega))
        refine LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
          (0 : PUnit.{1} →ₗ[R] G₁.piece (i - 1)) (G₁.prevStep i) (G₁.gradedMk i)
          (0 : G₁.gradedPiece i →ₗ[R] PUnit.{1})
          (0 : PUnit.{1} →ₗ[R] G₂.piece (i - 1)) (G₂.prevStep i) (G₂.gradedMk i)
          (0 : G₂.gradedPiece i →ₗ[R] PUnit.{1})
          (0 : PUnit.{1} →ₗ[R] PUnit.{1}) (f.map (i - 1)) (f.map i) (f.gradedMap i)
          (0 : PUnit.{1} →ₗ[R] PUnit.{1})
          (LinearMap.ext fun ⟨⟩ ↦ (map_zero (f.map (i - 1))).symm)
          (LinearMap.ext fun x ↦ (f.map_prevStep i x).symm)
          (LinearMap.ext fun x ↦ (f.gradedMap_mk i x).symm)
          (LinearMap.ext fun _ ↦ rfl)
          (exact_zero_of_injective _ (prevStep_injective_of_lowerBound hb₁ hwi hstep₁))
          (exact_prevStep_gradedMk G₁ i)
          (fun z ↦ ⟨fun _ ↦ G₁.gradedMk_surjective i z, fun _ ↦ rfl⟩)
          (exact_zero_of_injective _ (prevStep_injective_of_lowerBound hb₂ hwi hstep₂))
          (exact_prevStep_gradedMk G₂ i)
          (fun z ↦ ⟨fun _ ↦ G₂.gradedMk_surjective i z, fun _ ↦ rfl⟩)
          (fun ⟨⟩ ↦ ⟨(), rfl⟩) hih (hgr i hwi le_rfl) (fun ⟨⟩ ⟨⟩ _ ↦ rfl)

/-- **Five-lemma induction for lower-bounded increasing filtrations**: if `G₁` and `G₂` are
bounded below by `w`, `G₁.step j` and `G₂.step j` are injective for `w ≤ j < i`, and
`f.gradedMap j` is bijective for `w ≤ j ≤ i`, then `f.map i` is bijective. -/
theorem bijective_map_of_gradedMap_bijective (f : IncFilteredLinearMap G₁ G₂) {w i : ℤ}
    (hb₁ : G₁.HasLowerBound w) (hb₂ : G₂.HasLowerBound w)
    (hstep₁ : ∀ j, w ≤ j → j < i → Function.Injective (G₁.step j))
    (hstep₂ : ∀ j, w ≤ j → j < i → Function.Injective (G₂.step j))
    (hgr : ∀ j, w ≤ j → j ≤ i → Function.Bijective (f.gradedMap j)) :
    Function.Bijective (f.map i) :=
  bijective_map_aux f hb₁ hb₂ (i + 1 - w).toNat (by omega) hstep₁ hstep₂ hgr

/-- If `f.map i` is bijective for every `i : ℤ`, then `f.colimitMap` is bijective. -/
theorem bijective_colimitMap_of_bijective_map (f : IncFilteredLinearMap G₁ G₂)
    (hmap : ∀ i : ℤ, Function.Bijective (f.map i)) :
    Function.Bijective f.colimitMap := by
  classical
  let e : ∀ i : ℤ, G₁.piece i ≃ₗ[R] G₂.piece i :=
    fun i ↦ LinearEquiv.ofBijective (f.map i) (hmap i)
  let g : IncFilteredLinearMap G₂ G₁ :=
    { map := fun i ↦ (e i).symm.toLinearMap
      map_step := fun i y ↦ (e (i + 1)).injective (by
        change f.map (i + 1) ((e (i + 1)).symm (G₂.step i y)) =
          f.map (i + 1) (G₁.step i ((e i).symm y))
        rw [f.map_step]
        exact ((e (i + 1)).apply_symm_apply _).trans
          (congrArg (G₂.step i) ((e i).apply_symm_apply y).symm)) }
  have hgf : g.comp f = id G₁ := by ext i x; exact (e i).symm_apply_apply x
  have hfg : f.comp g = id G₂ := by ext i y; exact (e i).apply_symm_apply y
  have hleft : Function.LeftInverse g.colimitMap f.colimitMap := fun x ↦ by
    have h : g.colimitMap.comp f.colimitMap = LinearMap.id := by
      rw [← colimitMap_comp, hgf, colimitMap_id]
    exact DFunLike.congr_fun h x
  have hright : Function.RightInverse g.colimitMap f.colimitMap := fun y ↦ by
    have h : f.colimitMap.comp g.colimitMap = LinearMap.id := by
      rw [← colimitMap_comp, hfg, colimitMap_id]
    exact DFunLike.congr_fun h y
  exact ⟨hleft.injective, hright.surjective⟩

/-- **Colimit bijectivity for lower-bounded increasing filtrations**: if `G₁` and `G₂` are
bounded below by `w`, `G₁.step j` and `G₂.step j` are injective for all `w ≤ j`, and
`f.gradedMap j` is bijective for all `w ≤ j`, then `f.colimitMap` is bijective. -/
theorem bijective_colimitMap_of_gradedMap_bijective (f : IncFilteredLinearMap G₁ G₂) {w : ℤ}
    (hb₁ : G₁.HasLowerBound w) (hb₂ : G₂.HasLowerBound w)
    (hstep₁ : ∀ j, w ≤ j → Function.Injective (G₁.step j))
    (hstep₂ : ∀ j, w ≤ j → Function.Injective (G₂.step j))
    (hgr : ∀ j, w ≤ j → Function.Bijective (f.gradedMap j)) :
    Function.Bijective f.colimitMap :=
  f.bijective_colimitMap_of_bijective_map fun _ ↦
    f.bijective_map_of_gradedMap_bijective hb₁ hb₂
      (fun j hj _ ↦ hstep₁ j hj) (fun j hj _ ↦ hstep₂ j hj) (fun j hj _ ↦ hgr j hj)

end IncFilteredLinearMap

end FilteredMaps

end AlgebraicGeometry

namespace LinearMap

section PullbackCriterion

variable {R M₀ M F₀ F : Type*} [Ring R] [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M] [Module R M] [AddCommGroup F₀] [Module R F₀] [AddCommGroup F] [Module R F]

/-- Fiber product `M ×_F F₀ = { (m, y) : M × F₀ // f m = ι₂ y }` as a submodule of
`M × F₀`. -/
abbrev squarePullback (f : M →ₗ[R] F) (ι₂ : F₀ →ₗ[R] F) : Type _ :=
  ↥((f.comp (LinearMap.fst R M F₀)).eqLocus (ι₂.comp (LinearMap.snd R M F₀)))

/-- Canonical comparison map `M₀ →ₗ[R] M ×_F F₀` associated to
`f ∘ ι₁ = ι₂ ∘ f₀`. -/
def squareToPullback (ι₁ : M₀ →ₗ[R] M) (ι₂ : F₀ →ₗ[R] F)
    (f₀ : M₀ →ₗ[R] F₀) (f : M →ₗ[R] F)
    (hcomm : f.comp ι₁ = ι₂.comp f₀) : M₀ →ₗ[R] squarePullback f ι₂ where
  toFun x := ⟨(ι₁ x, f₀ x), DFunLike.congr_fun hcomm x⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

@[simp, grind =] theorem squareToPullback_apply (ι₁ : M₀ →ₗ[R] M)
    (ι₂ : F₀ →ₗ[R] F) (f₀ : M₀ →ₗ[R] F₀) (f : M →ₗ[R] F)
    (hcomm : f.comp ι₁ = ι₂.comp f₀) (x : M₀) :
    ((squareToPullback ι₁ ι₂ f₀ f hcomm x : squarePullback f ι₂) : M × F₀) =
      (ι₁ x, f₀ x) := rfl

/-- Induced quotient map `(M ⧸ range ι₁) →ₗ[R] (F ⧸ range ι₂)` for
`f ∘ ι₁ = ι₂ ∘ f₀`. -/
def squareQuotientMap (ι₁ : M₀ →ₗ[R] M) (ι₂ : F₀ →ₗ[R] F)
    (f₀ : M₀ →ₗ[R] F₀) (f : M →ₗ[R] F) (hcomm : f.comp ι₁ = ι₂.comp f₀) :
    (M ⧸ LinearMap.range ι₁) →ₗ[R] (F ⧸ LinearMap.range ι₂) :=
  Submodule.mapQ (LinearMap.range ι₁) (LinearMap.range ι₂) f
    (by rintro _ ⟨x, rfl⟩; exact ⟨f₀ x, (DFunLike.congr_fun hcomm x).symm⟩)

@[simp, grind =] theorem squareQuotientMap_mk (ι₁ : M₀ →ₗ[R] M)
    (ι₂ : F₀ →ₗ[R] F) (f₀ : M₀ →ₗ[R] F₀) (f : M →ₗ[R] F)
    (hcomm : f.comp ι₁ = ι₂.comp f₀) (m : M) :
    squareQuotientMap ι₁ ι₂ f₀ f hcomm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (f m) := rfl

/-- **Exact pullback-square criterion**: when `ι₁` and `ι₂` are injective, `squareToPullback`
is bijective if and only if `squareQuotientMap` is injective. -/
theorem isPullback_iff_quotient_injective (ι₁ : M₀ →ₗ[R] M) (ι₂ : F₀ →ₗ[R] F)
    (f₀ : M₀ →ₗ[R] F₀) (f : M →ₗ[R] F) (hcomm : f.comp ι₁ = ι₂.comp f₀)
    (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂) :
    Function.Bijective (squareToPullback ι₁ ι₂ f₀ f hcomm) ↔
      Function.Injective (squareQuotientMap ι₁ ι₂ f₀ f hcomm) := by
  refine ⟨fun hbij ↦ ?_, fun hinj ↦ ⟨fun x₁ x₂ hx ↦ hι₁ ?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]; intro q hq
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range ι₁) q
    rw [Submodule.mkQ_apply, squareQuotientMap_mk, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨y, hy⟩ := hq; obtain ⟨x, hx⟩ := hbij.2 ⟨(m, y), hy.symm⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨x, congrArg (fun p : squarePullback f ι₂ ↦ p.1.1) hx⟩
  · exact congrArg (fun p : squarePullback f ι₂ ↦ p.1.1) hx
  · rintro ⟨⟨m, y⟩, hmy⟩
    have hq : squareQuotientMap ι₁ ι₂ f₀ f hcomm ((LinearMap.range ι₁).mkQ m) = 0 := by
      rw [Submodule.mkQ_apply, squareQuotientMap_mk, Submodule.Quotient.mk_eq_zero]
      exact ⟨y, hmy.symm⟩
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp (hinj (hq.trans (map_zero _).symm))
    exact ⟨x, Subtype.ext (Prod.ext hx (hι₂ (by
      calc ι₂ (f₀ x) = f (ι₁ x) := (DFunLike.congr_fun hcomm x).symm
        _ = f m := by rw [hx]
        _ = ι₂ y := hmy)))⟩

/-- Surjectivity of `squareQuotientMap` holds if and only if `f.coprod ι₂` is surjective. -/
theorem squareQuotientMap_surjective_iff (ι₁ : M₀ →ₗ[R] M) (ι₂ : F₀ →ₗ[R] F)
    (f₀ : M₀ →ₗ[R] F₀) (f : M →ₗ[R] F) (hcomm : f.comp ι₁ = ι₂.comp f₀) :
    Function.Surjective (squareQuotientMap ι₁ ι₂ f₀ f hcomm) ↔
      Function.Surjective (f.coprod ι₂) := by
  refine ⟨fun hsurj z ↦ ?_, fun hsurj q ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hsurj ((LinearMap.range ι₂).mkQ z)
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range ι₁) q
    change Submodule.Quotient.mk (f m) = Submodule.Quotient.mk z at hq
    obtain ⟨y, hy⟩ := (Submodule.Quotient.eq _).mp hq
    exact ⟨(m, -y), by rw [LinearMap.coprod_apply, map_neg, hy]; abel⟩
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range ι₂) q
    obtain ⟨⟨m, y⟩, hmy⟩ := hsurj z; refine ⟨(LinearMap.range ι₁).mkQ m, ?_⟩
    change Submodule.Quotient.mk (f m) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    exact ⟨-y, by rw [← hmy, LinearMap.coprod_apply, map_neg]; abel⟩

/-- **Pullback-square criterion (bijective form)**: when `ι₁` and `ι₂` are injective,
`squareQuotientMap` is bijective if and only if `squareToPullback` is bijective and
`f.coprod ι₂ : M × F₀ →ₗ[R] F` is surjective. -/
theorem isPullback_iff_quotient_bijective (ι₁ : M₀ →ₗ[R] M) (ι₂ : F₀ →ₗ[R] F)
    (f₀ : M₀ →ₗ[R] F₀) (f : M →ₗ[R] F) (hcomm : f.comp ι₁ = ι₂.comp f₀)
    (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂) :
    Function.Bijective (squareQuotientMap ι₁ ι₂ f₀ f hcomm) ↔
      Function.Bijective (squareToPullback ι₁ ι₂ f₀ f hcomm) ∧
        Function.Surjective (f.coprod ι₂) := by
  rw [Function.Bijective, isPullback_iff_quotient_injective ι₁ ι₂ f₀ f hcomm hι₁ hι₂,
    squareQuotientMap_surjective_iff ι₁ ι₂ f₀ f hcomm]

end PullbackCriterion

end LinearMap

namespace AlgebraicGeometry

namespace FilteredLinearMap

variable {R : Type u} [CommRing R] {F₁ F₂ : DecreasingFiltration R}

/-- Pullback equivalence `F₁.piece i ≃ₗ[R] F₁.underlying ×_{F₂.underlying} F₂.piece i`
from injectivity of `toUnderlying i` and bijectivity of `f.quotientMap i`. -/
noncomputable def pullbackEquivOfQuotientBijective (f : FilteredLinearMap F₁ F₂) (i : ℤ)
    (hi₁ : Function.Injective (F₁.toUnderlying i))
    (hi₂ : Function.Injective (F₂.toUnderlying i))
    (hq : Function.Bijective (f.quotientMap i)) :
    F₁.piece i ≃ₗ[R] LinearMap.squarePullback f.underlyingMap (F₂.toUnderlying i) :=
  LinearEquiv.ofBijective
    (LinearMap.squareToPullback (F₁.toUnderlying i) (F₂.toUnderlying i) (f.map i)
      f.underlyingMap (LinearMap.ext fun x ↦ f.underlyingMap_toUnderlying i x))
    ((LinearMap.isPullback_iff_quotient_injective (F₁.toUnderlying i) (F₂.toUnderlying i)
      (f.map i) f.underlyingMap (LinearMap.ext fun x ↦ f.underlyingMap_toUnderlying i x)
      hi₁ hi₂).mpr hq.1)

@[simp, grind =] theorem pullbackEquivOfQuotientBijective_apply (f : FilteredLinearMap F₁ F₂)
    (i : ℤ) (hi₁ : Function.Injective (F₁.toUnderlying i))
    (hi₂ : Function.Injective (F₂.toUnderlying i)) (hq : Function.Bijective (f.quotientMap i))
    (x : F₁.piece i) :
    ((f.pullbackEquivOfQuotientBijective i hi₁ hi₂ hq x :
      LinearMap.squarePullback f.underlyingMap (F₂.toUnderlying i)) :
      F₁.underlying × F₂.piece i) = (F₁.toUnderlying i x, f.map i x) := rfl

/-- **Combined stabilization, five-lemma, and pullback criterion**: if `F₁.toUnderlying a` and
`F₂.toUnderlying a` are bijective (`a ≤ b`), `F₁.step j` and `F₂.step j` are injective for
`a ≤ j < b`, and `f.gradedMap j` is bijective for `a ≤ j < b`, then `F₁.piece b` is
canonically `R`-linearly equivalent to `F₁.underlying ×_{F₂.underlying} F₂.piece b`. -/
noncomputable def pullbackEquivOfGradedBijective (f : FilteredLinearMap F₁ F₂) {a b : ℤ}
    (h : a ≤ b) (ha₁ : Function.Bijective (F₁.toUnderlying a))
    (ha₂ : Function.Bijective (F₂.toUnderlying a))
    (hstep₁ : ∀ j, a ≤ j → j < b → Function.Injective (F₁.step j))
    (hstep₂ : ∀ j, a ≤ j → j < b → Function.Injective (F₂.step j))
    (hgr : ∀ j, a ≤ j → j < b → Function.Bijective (f.gradedMap j)) :
    F₁.piece b ≃ₗ[R] LinearMap.squarePullback f.underlyingMap (F₂.toUnderlying b) :=
  f.pullbackEquivOfQuotientBijective b
    (by have hc : F₁.toUnderlying b = (F₁.toUnderlying a).comp (F₁.stepLe h) :=
          LinearMap.ext fun x ↦ (F₁.toUnderlying_stepLe h x).symm
        rw [hc]; exact ha₁.1.comp (F₁.stepLe_injective h hstep₁))
    (by have hc : F₂.toUnderlying b = (F₂.toUnderlying a).comp (F₂.stepLe h) :=
          LinearMap.ext fun x ↦ (F₂.toUnderlying_stepLe h x).symm
        rw [hc]; exact ha₂.1.comp (F₂.stepLe_injective h hstep₂))
    (f.bijective_quotientMap_of_gradedMap_bijective h ha₁ ha₂ hstep₁ hstep₂ hgr)

@[simp, grind =] theorem pullbackEquivOfGradedBijective_apply (f : FilteredLinearMap F₁ F₂)
    {a b : ℤ} (h : a ≤ b) (ha₁ : Function.Bijective (F₁.toUnderlying a))
    (ha₂ : Function.Bijective (F₂.toUnderlying a))
    (hstep₁ : ∀ j, a ≤ j → j < b → Function.Injective (F₁.step j))
    (hstep₂ : ∀ j, a ≤ j → j < b → Function.Injective (F₂.step j))
    (hgr : ∀ j, a ≤ j → j < b → Function.Bijective (f.gradedMap j)) (x : F₁.piece b) :
    ((f.pullbackEquivOfGradedBijective h ha₁ ha₂ hstep₁ hstep₂ hgr x :
      LinearMap.squarePullback f.underlyingMap (F₂.toUnderlying b)) :
      F₁.underlying × F₂.piece b) = (F₁.toUnderlying b x, f.map b x) := rfl

end FilteredLinearMap

section ArithmeticInvertibility

/-- Over any `ℚ`-algebra `R`, every negative step `-i` (`i ≤ -1`) is a unit in `R`. -/
theorem isUnit_neg_intCast_of_algebra_rat {R : Type*} [Ring R] [Algebra ℚ R] {i : ℤ}
    (hi : i ≤ -1) : IsUnit ((-i : ℤ) : R) := by
  have hne : ((-i : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  simpa only [map_intCast] using (IsUnit.mk0 _ hne).map (algebraMap ℚ R)

/-- Over a ring `R` in which every natural number prime to `p` is a unit, every `-i` in the
range `-(p - 1) ≤ i ≤ -1` is a unit in `R`. -/
theorem isUnit_neg_intCast_of_coprime_prime {R : Type*} [Ring R] {p : ℕ}
    (hloc : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : R)) {i : ℤ}
    (hlo : -((p : ℤ) - 1) ≤ i) (hhi : i ≤ -1) : IsUnit ((-i : ℤ) : R) := by
  set n : ℕ := (-i).toNat
  have hcast : ((n : ℕ) : R) = ((-i : ℤ) : R) := by
    rw [← Int.cast_natCast, show (n : ℤ) = -i by omega]
  rw [← hcast]; exact hloc n (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

end ArithmeticInvertibility

section Witnesses

/-- Domain-authentic `[Nontrivial]` witness over `ℚ`: all negative steps `-i` (`i ≤ -1`) are
units. -/
theorem exists_isUnit_neg_intCast_rat :
    Nontrivial ℚ ∧ ∀ i : ℤ, i ≤ -1 → IsUnit ((-i : ℤ) : ℚ) :=
  ⟨inferInstance, fun _ hi ↦ isUnit_neg_intCast_of_algebra_rat hi⟩

/-- Domain-authentic `[Nontrivial]` positive and negative witnesses over `ZMod p`: `-i` is a unit
for `-(p - 1) ≤ i ≤ -1`, whereas at `i = -p` we have `-i = 0`, which is not a unit. -/
theorem exists_isUnit_and_not_isUnit_neg_intCast_zmod (p : ℕ) [hp : Fact p.Prime] :
    Nontrivial (ZMod p) ∧
      (∀ i : ℤ, -((p : ℤ) - 1) ≤ i → i ≤ -1 → IsUnit ((-i : ℤ) : ZMod p)) ∧
      ¬ IsUnit ((-(-(p : ℤ)) : ℤ) : ZMod p) := by
  refine ⟨ZMod.nontrivial_iff.mpr hp.out.ne_one, fun i hlo hhi ↦
    isUnit_neg_intCast_of_coprime_prime (p := p) (fun n hndvd ↦
      (ZMod.isUnit_iff_coprime n p).mpr (hp.out.coprime_iff_not_dvd.mpr hndvd).symm) hlo hhi, ?_⟩
  simp only [neg_neg, Int.cast_natCast, ZMod.natCast_self, isUnit_zero_iff]; exact zero_ne_one

private def intTwoStepSubmodule (i : ℤ) : Submodule ℤ ℤ :=
  if i ≤ 0 then (⊤ : Submodule ℤ ℤ)
  else if i ≤ 1 then Submodule.span ℤ {(2 : ℤ)}
  else ⊥

private theorem antitone_intTwoStepSubmodule : Antitone intTwoStepSubmodule := by
  intro i j hij; by_cases hj0 : j ≤ 0
  · simp [intTwoStepSubmodule, hj0, show i ≤ 0 by omega]
  · by_cases hj1 : j ≤ 1
    · by_cases hi0 : i ≤ 0 <;> simp [intTwoStepSubmodule, hi0, hj0, hj1, show i ≤ 1 by omega]
    · simp [intTwoStepSubmodule, hj0, hj1]

/-- Domain-authentic `[Nontrivial]` witness over `ℤ` for `twistGradedPieceEquiv`,
`HasLowerBound`, `¬ HasLowerBound`, `HasLowerBound.twist`, `pullbackEquivOfGradedBijective`,
and failure of `squareToPullback` surjectivity. -/
theorem exists_rees_filtration_and_pullback_witness_int :
    Nontrivial ℤ ∧ ∃ F : DecreasingFiltration.{0, 0} ℤ,
      Nontrivial ((F.twist 1).gradedPiece (-1)) ∧
      F.toIncreasing.HasLowerBound (-1) ∧ ¬ F.toIncreasing.HasLowerBound 0 ∧
      (F.toIncreasing.twist 2).HasLowerBound (-3) ∧
      ∃ f g : FilteredLinearMap F F,
        Nonempty (F.piece 1 ≃ₗ[ℤ]
          LinearMap.squarePullback f.underlyingMap (F.toUnderlying 1)) ∧
        ¬ Function.Surjective (LinearMap.squareToPullback (F.toUnderlying 1) (F.toUnderlying 1)
          (g.map 1) g.underlyingMap
          (LinearMap.ext fun x ↦ g.underlyingMap_toUnderlying 1 x)) := by
  let F := DecreasingFiltration.ofSubmodules intTwoStepSubmodule antitone_intTwoStepSubmodule
  have hnt_gr : Nontrivial (F.gradedPiece 0) :=
    ⟨⟨F.gradedMk 0 ⟨1, by simp [intTwoStepSubmodule]⟩, 0, fun h0 ↦ by
      obtain ⟨y, hy⟩ := (F.gradedMk_eq_zero_iff 0 _).mp h0
      have hy' : y.1 = 1 := congrArg (fun p : F.piece 0 ↦ p.1) hy
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
        (by simpa [intTwoStepSubmodule] using y.2)
      rw [smul_eq_mul] at ha; omega⟩⟩
  have hnt_tw : Nontrivial ((F.twist 1).gradedPiece (-1)) := by
    obtain ⟨a, b, hab⟩ := hnt_gr.exists_pair_ne; let e := (F.twistGradedPieceEquiv 1 (-1)).symm
    exact ⟨⟨e a, e b, fun h ↦ hab (e.injective h)⟩⟩
  have hlb : F.toIncreasing.HasLowerBound (-1) := fun i hi ↦ ⟨fun a b ↦ Subtype.ext (by
    have ha : a.1 ∈ intTwoStepSubmodule (-i) := a.2
    have hb : b.1 ∈ intTwoStepSubmodule (-i) := b.2
    simp only [intTwoStepSubmodule, show ¬ (-i ≤ 0) by omega, show ¬ (-i ≤ 1) by omega,
      ↓reduceIte, Submodule.mem_bot] at ha hb; exact ha.trans hb.symm)⟩
  have hnlb : ¬ F.toIncreasing.HasLowerBound 0 := fun h ↦ by
    have h2 : (⟨2, by simp [intTwoStepSubmodule]⟩ : F.toIncreasing.piece (-1)) = 0 :=
      @Subsingleton.elim _ (h (-1) (by omega)) _ _
    exact absurd (congrArg (fun x : F.toIncreasing.piece (-1) ↦ x.1) h2) (by decide)
  let mkMul : ℤ → FilteredLinearMap F F := fun c ↦
    { map := fun _ ↦ c • LinearMap.id, underlyingMap := c • LinearMap.id
      map_step := fun _ _ ↦ rfl, underlyingMap_toUnderlying := fun _ _ ↦ rfl }
  have ha : Function.Bijective (F.toUnderlying 0) :=
    ⟨Subtype.val_injective, fun z ↦ ⟨⟨z, by
      simp only [intTwoStepSubmodule, le_refl, ↓reduceIte]; exact Submodule.mem_top⟩, rfl⟩⟩
  have hstep : ∀ j, 0 ≤ j → j < 1 → Function.Injective (F.step j) := fun j _ _ ↦
    DecreasingFiltration.ofSubmodules_step_injective _ _ j
  have hgr : ∀ j, 0 ≤ j → j < 1 → Function.Bijective ((mkMul 3).gradedMap j) := by
    intro j hj1 hj2; have hj0 : j = 0 := by omega
    subst hj0
    have hid : (mkMul 3).gradedMap 0 = LinearMap.id := by
      ext z; change F.gradedMk 0 ((mkMul 3).map 0 z) = F.gradedMk 0 z
      rw [← sub_eq_zero, ← map_sub, F.gradedMk_eq_zero_iff]
      refine ⟨⟨2 * z.1, ?_⟩, Subtype.ext (by change 2 * z.1 = 3 * z.1 - z.1; ring)⟩
      simp only [intTwoStepSubmodule, show ¬ (0 + 1 ≤ (0 : ℤ)) by omega, ↓reduceIte,
        show (0 + 1 : ℤ) ≤ 1 by omega]
      exact Submodule.mem_span_singleton.mpr ⟨z.1, by
        change z.1 • (2 : ℤ) = 2 * z.1; rw [smul_eq_mul]; ring⟩
    rw [hid]; exact Function.bijective_id
  refine ⟨inferInstance, F, hnt_tw, hlb, hnlb, hlb.twist 2, mkMul 3, mkMul 2,
    ⟨(mkMul 3).pullbackEquivOfGradedBijective (by omega) ha ha hstep hstep hgr⟩,
    fun hsurj ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj ⟨((1 : ℤ), ⟨2, by simp [intTwoStepSubmodule]⟩), rfl⟩
  have hx1 : x.1 = 1 := congrArg (fun p : LinearMap.squarePullback _ _ ↦ p.1.1) hx
  have hxmem : x.1 ∈ intTwoStepSubmodule 1 := x.2
  simp only [intTwoStepSubmodule, show ¬ (1 : ℤ) ≤ 0 by omega, ↓reduceIte, le_refl,
    Submodule.mem_span_singleton, smul_eq_mul] at hxmem; omega

/-- Negative witness over `ℤ` showing why `LinearMap.isPullback_iff_quotient_bijective`
requires surjectivity of `f.coprod ι₂`: `squareToPullback` is bijective for
`(id, 2•id, id, 2•id)` on `ℤ` while `squareQuotientMap : 0 → ℤ / 2ℤ` fails
surjectivity. -/
theorem exists_pullback_squareQuotientMap_not_surjective_int :
    Nontrivial ℤ ∧
      ∃ (hcomm : (2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).comp LinearMap.id =
          (2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).comp LinearMap.id),
        Function.Bijective (LinearMap.squareToPullback (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
          (2 • LinearMap.id) LinearMap.id (2 • LinearMap.id) hcomm) ∧
        ¬ Function.Bijective (LinearMap.squareQuotientMap (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
          (2 • LinearMap.id) LinearMap.id (2 • LinearMap.id) hcomm) := by
  refine ⟨inferInstance, rfl, ⟨fun _ _ h ↦
    congrArg (fun p : LinearMap.squarePullback _ _ ↦ p.1.1) h, fun ⟨⟨m, y⟩, hmy⟩ ↦
    ⟨m, Subtype.ext (Prod.ext rfl (by
      have hmy' : m + m = y + y := by simpa [two_smul] using hmy
      change m = y; omega))⟩⟩, fun hbij ↦ ?_⟩
  obtain ⟨q, hq⟩ :=
    hbij.2 ((LinearMap.range (2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))).mkQ 1)
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
  change Submodule.Quotient.mk ((2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) m) =
    Submodule.Quotient.mk 1 at hq
  obtain ⟨k, hk⟩ := (Submodule.Quotient.eq _).mp hq
  have hk' : k + k = m + m - 1 := by simpa [two_smul] using hk
  omega

/-- Domain-authentic `[Nontrivial]` witness over `ℤ` for `IncFilteredLinearMap`,
`bijective_map_of_gradedMap_bijective`, and `bijective_colimitMap_of_gradedMap_bijective`:
the sign-negation endomorphism on the lower-bounded increasing filtration associated to
`intTwoStepSubmodule` is bijective on all pieces and on the nontrivial colimit. -/
theorem exists_incFilteredLinearMap_colimit_witness_int :
    Nontrivial ℤ ∧ ∃ G : IncreasingFiltration.{0, 0} ℤ,
      G.HasLowerBound (-1) ∧ Nontrivial G.colimit ∧
      ∃ f : IncFilteredLinearMap G G,
        (∀ i : ℤ, Function.Bijective (f.map i)) ∧ Function.Bijective f.colimitMap := by
  let F := DecreasingFiltration.ofSubmodules intTwoStepSubmodule antitone_intTwoStepSubmodule
  let G := F.toIncreasing
  have hlb : G.HasLowerBound (-1) := fun i hi ↦ ⟨fun a b ↦ Subtype.ext (by
    have ha : a.1 ∈ intTwoStepSubmodule (-i) := a.2
    have hb : b.1 ∈ intTwoStepSubmodule (-i) := b.2
    simp only [intTwoStepSubmodule, show ¬ (-i ≤ 0) by omega, show ¬ (-i ≤ 1) by omega,
      ↓reduceIte, Submodule.mem_bot] at ha hb; exact ha.trans hb.symm)⟩
  have hnt : Nontrivial G.colimit := by
    let ψ : ∀ i : ℤ, G.piece i →ₗ[ℤ] ℤ := fun i ↦ F.toUnderlying (-i)
    let φ : G.colimit →ₗ[ℤ] ℤ :=
      G.colimitSubmodule.liftQ (DirectSum.toModule ℤ ℤ ℤ ψ) (by
        rw [IncreasingFiltration.colimitSubmodule, Submodule.span_le]
        rintro _ ⟨⟨i, x⟩, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, DirectSum.toModule_lof,
          DirectSum.toModule_lof]
        let y : F.piece (-i) := x
        change F.toUnderlying (-i) y -
          F.toUnderlying (-(i + 1)) (F.step (-(i + 1)) (F.castPiece _ y)) = 0
        rw [F.toUnderlying_step, F.toUnderlying_castPiece, sub_self])
    let x₀ : G.piece 0 := ⟨1, by simp [intTwoStepSubmodule]⟩
    refine ⟨⟨G.toColimit 0 x₀, 0, fun h0 ↦ ?_⟩⟩
    have h1 : φ (G.toColimit 0 x₀) = 0 := by rw [h0, map_zero]
    have h2 : φ (G.toColimit 0 x₀) = ψ 0 x₀ := by
      change DirectSum.toModule ℤ ℤ ℤ ψ (DirectSum.lof ℤ ℤ G.piece 0 x₀) = ψ 0 x₀
      exact DirectSum.toModule_lof ℤ 0 x₀
    have h3 : ψ 0 x₀ = 1 := rfl
    omega
  let f : IncFilteredLinearMap G G :=
    { map := fun _ ↦ (-1 : ℤ) • LinearMap.id
      map_step := fun _ _ ↦ by simp }
  have hstep : ∀ j, (-1 : ℤ) ≤ j → Function.Injective (G.step j) := fun j _ ↦
    (DecreasingFiltration.ofSubmodules_step_injective _ _ _).comp (F.castPiece _).injective
  have hgr : ∀ j, (-1 : ℤ) ≤ j → Function.Bijective (f.gradedMap j) := fun j _ ↦ by
    have hinv : Function.Involutive (f.gradedMap j) := fun z ↦ by
      obtain ⟨x, rfl⟩ := G.gradedMk_surjective j z
      change G.gradedMk j ((-1 : ℤ) • ((-1 : ℤ) • x)) = G.gradedMk j x
      simp
    exact hinv.bijective
  refine ⟨inferInstance, G, hlb, hnt, f, fun i ↦
    f.bijective_map_of_gradedMap_bijective hlb hlb
      (fun j hj _ ↦ hstep j hj) (fun j hj _ ↦ hstep j hj) (fun j hj _ ↦ hgr j hj),
    f.bijective_colimitMap_of_gradedMap_bijective hlb hlb hstep hstep hgr⟩

end Witnesses

end AlgebraicGeometry
