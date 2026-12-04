/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Constructions.PermutationDescent

import PaperLib.Topology.Maps.Proper
import TauCeti.Topology.Constructions.Pi

/-!
# Borsuk–Ulam Coordinate-Set Quotients, Factorization Thresholds, and Properness

This module develops the `n`-th Borsuk–Ulam symmetric quotient (coordinate-set quotient)
`PaperLib.SymmetricQuotient n X` ($F_n(X)$), which identifies `n`-tuples in `Fin n → X` sharing the
same underlying coordinate set `Set.range y = Set.range x` (forgetting both order and multiplicity),
building on `PaperLib.Topology.Constructions.PermutationDescent`,
`PaperLib.Topology.Constructions.Sym.Basic`, and `PaperLib.Topology.Maps.Proper`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Borsuk–Ulam coordinate-set quotients and sharp threshold `n ≤ 2`**:
   we define `PaperLib.SymmetricQuotient.setoid` and `PaperLib.SymmetricQuotient n X`, establish
   its universal descent and functoriality API (`PaperLib.SymmetricQuotient.mk`,
   `PaperLib.SymmetricQuotient.lift`, `PaperLib.SymmetricQuotient.map`,
   `PaperLib.SymmetricQuotient.mapEquiv`), construct the canonical factorization
   `PaperLib.Sym.toSymmetricQuotient : Sym X n → PaperLib.SymmetricQuotient n X`, and prove the
   sharp bijectivity equivalence `PaperLib.Sym.bijective_toSymmetricQuotient_iff`
   (`n ≤ 2 ∨ Subsingleton X`), upgrading to `PaperLib.Sym.equivSymmetricQuotientOfLeTwo` and
   `PaperLib.Sym.homeomorphSymmetricQuotientOfLeTwo` alongside
   `PaperLib.SymmetricQuotient.zeroHomeomorph` and `PaperLib.SymmetricQuotient.oneHomeomorph`.
2. **Endomorphism-monoid saturation, Bourbaki properness, and Hausdorff inheritance**:
   we prove unconditional fiber finiteness
   (`PaperLib.SymmetricQuotient.finite_preimage_mk_singleton`) and the
   `(Fin n → Fin n)`-double-union saturation formula
   `PaperLib.SymmetricQuotient.preimage_mk_image_mk`, deduce closedness and Bourbaki properness of
   `PaperLib.SymmetricQuotient.mk` and `PaperLib.Sym.toSymmetricQuotient` over Hausdorff spaces,
   prove `PaperLib.SymmetricQuotient.isCompact_iff_isCompact_preimage`, and transfer `T2Space`,
   `T3Space`, `WeaklyLocallyCompactSpace`, `LocallyCompactSpace`, `SecondCountableTopology`, and
   `MetrizableSpace` to `PaperLib.SymmetricQuotient n X`.
3. **Non-openness in degree `3` over `ℝ` and multiplicity separations**:
   we prove that neither `PaperLib.SymmetricQuotient.mk` nor `PaperLib.Sym.toSymmetricQuotient` is
   open in degree `3` on `ℝ` (`PaperLib.SymmetricQuotient.not_isOpenMap_mk_three_real`,
   `PaperLib.Sym.not_isOpenMap_toSymmetricQuotient_three_real`), and establish multiplicity-collapse
   and separation results on `ℚ`.

## Main definitions

- `PaperLib.SymmetricQuotient.setoid`, `PaperLib.SymmetricQuotient`,
  `PaperLib.SymmetricQuotient.mk`, `PaperLib.SymmetricQuotient.lift`,
  `PaperLib.SymmetricQuotient.map`, `PaperLib.SymmetricQuotient.mapEquiv`,
  `PaperLib.SymmetricQuotient.mapHomeomorph`, `PaperLib.SymmetricQuotient.zeroHomeomorph`,
  `PaperLib.SymmetricQuotient.oneHomeomorph`: the Borsuk–Ulam coordinate-set quotient $F_n(X)$,
  universal descent, functoriality, quotient topology, and low-degree homeomorphisms. Unlike
  `PaperLib.DoubleAlong.mapHomeomorph` (which acts on topological doubles `DoubleAlong A` glued
  along a distinguished subset `A ⊆ X` with `e '' A = B`),
  `PaperLib.SymmetricQuotient.mapHomeomorph` is the unconstrained degree-`n` coordinate-set quotient
  functoriality for any homeomorphism `e : X ≃ₜ Y`.
- `PaperLib.Sym.toSymmetricQuotient`, `PaperLib.Sym.equivSymmetricQuotientOfLeTwo`,
  `PaperLib.Sym.homeomorphSymmetricQuotientOfLeTwo`: canonical factorization through `Sym X n` and
  the `n ≤ 2` equivalence/homeomorphism identifications.

## Main results

- `PaperLib.SymmetricQuotient.setoid_r_iff`, `PaperLib.SymmetricQuotient.mk_def`,
  `PaperLib.SymmetricQuotient.mk_surjective`, `PaperLib.SymmetricQuotient.ind`,
  `PaperLib.SymmetricQuotient.mk_eq_mk_iff`, `PaperLib.SymmetricQuotient.mk_comp_perm`,
  `PaperLib.SymmetricQuotient.lift_def`, `PaperLib.SymmetricQuotient.lift_mk`,
  `PaperLib.SymmetricQuotient.lift_unique`, `PaperLib.SymmetricQuotient.map_def`,
  `PaperLib.SymmetricQuotient.map_mk`, `PaperLib.SymmetricQuotient.map_unique`,
  `PaperLib.SymmetricQuotient.map_id`, `PaperLib.SymmetricQuotient.map_comp`,
  `PaperLib.SymmetricQuotient.mapEquiv_apply`, `PaperLib.SymmetricQuotient.mapHomeomorph_apply`:
  quotient-setoid, universal descent, and functoriality laws.
- `PaperLib.Sym.permSetoid_le_symmetricQuotient_setoid`,
  `PaperLib.Sym.ofFn_eq_ofFn_of_range_eq_of_le_two`,
  `PaperLib.Sym.bijective_toSymmetricQuotient_of_le_two`,
  `PaperLib.Sym.bijective_toSymmetricQuotient_iff`,
  `PaperLib.SymmetricQuotient.map_toSymmetricQuotient`,
  `PaperLib.SymmetricQuotient.mapHomeomorph_homeomorphSymmetricQuotientOfLeTwo`,
  `PaperLib.SymmetricQuotient.oneHomeomorph_mapHomeomorph`: sharp `n ≤ 2` bijectivity threshold
  and naturality laws.
- `PaperLib.SymmetricQuotient.continuous_mk`, `PaperLib.SymmetricQuotient.isQuotientMap_mk`,
  `PaperLib.SymmetricQuotient.continuous_lift`, `PaperLib.SymmetricQuotient.continuous_map`,
  `PaperLib.Sym.continuous_toSymmetricQuotient`, `PaperLib.Sym.isQuotientMap_toSymmetricQuotient`:
  quotient topology and continuity properties.
- `PaperLib.SymmetricQuotient.finite_preimage_mk_singleton`,
  `PaperLib.SymmetricQuotient.preimage_mk_image_mk`, `PaperLib.SymmetricQuotient.isClosedMap_mk`,
  `PaperLib.SymmetricQuotient.isProperMap_mk`, `PaperLib.Sym.isProperMap_toSymmetricQuotient`,
  `PaperLib.Sym.isClosedMap_toSymmetricQuotient`,
  `PaperLib.SymmetricQuotient.isCompact_iff_isCompact_preimage`,
  `PaperLib.SymmetricQuotient.metrizableSpace`: endomorphism saturation, Bourbaki properness, and
  separation/compactness/metrizability inheritance.
- `PaperLib.SymmetricQuotient.not_isOpenMap_mk_three_real`,
  `PaperLib.Sym.not_isOpenMap_toSymmetricQuotient_three_real`,
  `PaperLib.SymmetricQuotient.mk_rat_three_multiplicity_collapse`,
  `PaperLib.SymmetricQuotient.mk_rat_two_ne`: non-openness in degree `3` over `ℝ` and rational
  multiplicity-collapse and separation results.

## References

* [N. Bourbaki, *Elements of mathematics. General topology. Part 1*][bourbaki1966] (1966), Hermann,
  Paris; Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont, vii+437, Ch. I, §2 &
  §10, MR205210.
* [R. Engelking, *General topology*][engelking1989] (1989), Sigma Series in Pure Mathematics 6,
  viii+529, §2.4, §3.7 & §4.4, ISBN 3-88538-006-4, MR1039321.
* [J. R. Munkres, *Topology*][Munkres2000] (2000), Prentice Hall, Inc., Upper Saddle River, NJ,
  xvi+537, §22, ISBN 0-13-181629-2.

## Tags

Borsuk-Ulam, coordinate-set quotient, symmetric product, symmetric power, proper map,
quotient topology
-/

public section

open Function Set Topology TopologicalSpace

namespace PaperLib

/-! ### Borsuk–Ulam coordinate-set quotients `PaperLib.SymmetricQuotient n X` -/

/-- The coordinate-set equivalence relation on `Fin n → X`, identifying tuples `x` and `y` when
their coordinate ranges coincide (`Set.range y = Set.range x`). -/
@[expose]
def SymmetricQuotient.setoid (n : ℕ) (X : Type*) : Setoid (Fin n → X) where
  r x y := Set.range y = Set.range x
  iseqv := {
    refl _ := rfl
    symm h := h.symm
    trans h₁ h₂ := h₂.trans h₁
  }

/-- Two tuples `x, y : Fin n → X` are related by `PaperLib.SymmetricQuotient.setoid n X` if and
only if `Set.range y = Set.range x`. -/
@[simp, grind =]
theorem SymmetricQuotient.setoid_r_iff {n : ℕ} {X : Type*} {x y : Fin n → X} :
    (SymmetricQuotient.setoid n X).r x y ↔ Set.range y = Set.range x :=
  Iff.rfl

/-- The `n`-th Borsuk–Ulam symmetric quotient (or coordinate-set quotient) $F_n(X)$ of `X`, formed
by taking the quotient of `Fin n → X` by equality of coordinate sets `Set.range y = Set.range x`. -/
@[expose]
def SymmetricQuotient (n : ℕ) (X : Type*) : Type _ :=
  Quotient (SymmetricQuotient.setoid n X)

namespace SymmetricQuotient

section QuotientAPI

variable {n : ℕ} {X Y Z : Type*}

/-- Canonical surjective projection `Fin n → X` onto `PaperLib.SymmetricQuotient n X`. -/
@[expose]
def mk (x : Fin n → X) : SymmetricQuotient n X :=
  Quotient.mk (setoid n X) x

/-- Definitional unfolding of `PaperLib.SymmetricQuotient.mk`. -/
theorem mk_def (x : Fin n → X) :
    mk x = Quotient.mk (setoid n X) x :=
  rfl

/-- The canonical projection `PaperLib.SymmetricQuotient.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk : (Fin n → X) → SymmetricQuotient n X) :=
  Quotient.mk_surjective

/-- Quotient induction principle for `PaperLib.SymmetricQuotient n X`. -/
@[elab_as_elim]
theorem ind {motive : SymmetricQuotient n X → Prop} (h : ∀ x : Fin n → X, motive (mk x))
    (w : SymmetricQuotient n X) : motive w :=
  Quotient.ind h w

/-- Two tuples map to the same point of `PaperLib.SymmetricQuotient n X` if and only if their
coordinate ranges coincide. -/
@[simp, grind =]
theorem mk_eq_mk_iff {x y : Fin n → X} :
    mk x = mk y ↔ Set.range y = Set.range x :=
  Quotient.eq

/-- Precomposing a tuple with a coordinate permutation leaves its image in
`PaperLib.SymmetricQuotient n X` unchanged. -/
@[simp, grind =]
theorem mk_comp_perm (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    mk (x ∘ σ) = mk x :=
  mk_eq_mk_iff.mpr (σ.surjective.range_comp x).symm

/-- Universal descent of a map `f : (Fin n → X) → Y` constant on coordinate-set equivalence classes
to `PaperLib.SymmetricQuotient n X → Y`. -/
@[expose]
def lift (f : (Fin n → X) → Y)
    (hf : ∀ x y : Fin n → X, Set.range y = Set.range x → f x = f y) :
    SymmetricQuotient n X → Y :=
  Quotient.lift f hf

/-- Definitional unfolding of `PaperLib.SymmetricQuotient.lift`. -/
theorem lift_def (f : (Fin n → X) → Y)
    (hf : ∀ x y : Fin n → X, Set.range y = Set.range x → f x = f y) :
    lift f hf = Quotient.lift f hf :=
  rfl

/-- Evaluating `PaperLib.SymmetricQuotient.lift f hf` on `mk x` recovers `f x`. -/
@[simp, grind =]
theorem lift_mk (f : (Fin n → X) → Y)
    (hf : ∀ x y : Fin n → X, Set.range y = Set.range x → f x = f y) (x : Fin n → X) :
    lift f hf (mk x) = f x :=
  rfl

/-- Uniqueness of universal descent out of `PaperLib.SymmetricQuotient n X`. -/
theorem lift_unique {f : (Fin n → X) → Y}
    (hf : ∀ x y : Fin n → X, Set.range y = Set.range x → f x = f y)
    {k : SymmetricQuotient n X → Y} (hk : ∀ x : Fin n → X, k (mk x) = f x) :
    k = lift f hf := by
  ext w
  induction w using ind with
  | _ x => exact hk x

/-- In degree `0`, `PaperLib.SymmetricQuotient 0 X` has a unique element (the class of the empty
tuple). -/
instance instUniqueZero : Unique (SymmetricQuotient 0 X) where
  default := mk Fin.elim0
  uniq w := by
    induction w using ind with
    | _ x => exact congrArg mk (Subsingleton.elim x Fin.elim0)

/-- When `X` is a subsingleton, `PaperLib.SymmetricQuotient n X` is a subsingleton for every
`n : ℕ`. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (SymmetricQuotient n X) where
  allEq w₁ w₂ := by
    induction w₁ using ind with
    | _ x =>
      induction w₂ using ind with
      | _ y => exact congrArg mk (Subsingleton.elim x y)

/-- Pointedness of `PaperLib.SymmetricQuotient n X` induced from `[Inhabited X]`. -/
instance instInhabited [Inhabited X] : Inhabited (SymmetricQuotient n X) :=
  ⟨mk fun _ ↦ default⟩

/-- Nonemptiness of `PaperLib.SymmetricQuotient n X` induced from `[Nonempty X]`. -/
instance instNonempty [Nonempty X] : Nonempty (SymmetricQuotient n X) :=
  let ⟨x₀⟩ := ‹Nonempty X›
  ⟨mk fun _ ↦ x₀⟩

/-- Functorial pushforward `PaperLib.SymmetricQuotient n X → PaperLib.SymmetricQuotient n Y`
induced by `f : X → Y`. -/
@[expose]
def map (f : X → Y) : SymmetricQuotient n X → SymmetricQuotient n Y :=
  lift (fun x ↦ mk (f ∘ x)) fun x y hxy ↦
    mk_eq_mk_iff.mpr <| by rw [Set.range_comp, Set.range_comp, hxy]

/-- Definitional unfolding of `PaperLib.SymmetricQuotient.map`. -/
theorem map_def (f : X → Y) :
    map (n := n) f =
      lift (fun x ↦ mk (f ∘ x)) (fun x y hxy ↦
        mk_eq_mk_iff.mpr <| by rw [Set.range_comp, Set.range_comp, hxy]) :=
  rfl

/-- Evaluating `PaperLib.SymmetricQuotient.map f` on `mk x` gives `mk (f ∘ x)`. -/
@[simp, grind =]
theorem map_mk (f : X → Y) (x : Fin n → X) :
    map f (mk x) = mk (f ∘ x) :=
  rfl

/-- Uniqueness of the functorial pushforward `PaperLib.SymmetricQuotient.map f`. -/
theorem map_unique {f : X → Y} {k : SymmetricQuotient n X → SymmetricQuotient n Y}
    (hk : ∀ x : Fin n → X, k (mk x) = mk (f ∘ x)) :
    k = map f :=
  lift_unique _ hk

/-- Pushing forward along `id` fixes every element of `PaperLib.SymmetricQuotient n X`. -/
@[simp, grind =]
theorem map_id (w : SymmetricQuotient n X) :
    map (id : X → X) w = w := by
  induction w using ind with
  | _ x => rfl

/-- Point-free identity law for `PaperLib.SymmetricQuotient.map`. -/
@[simp]
theorem map_id_fun :
    (map (id : X → X) : SymmetricQuotient n X → SymmetricQuotient n X) = id :=
  funext map_id

/-- Pointwise composition law for `PaperLib.SymmetricQuotient.map`. -/
@[simp, grind =]
theorem map_comp (g : Y → Z) (f : X → Y) (w : SymmetricQuotient n X) :
    map (g ∘ f) w = map g (map f w) := by
  induction w using ind with
  | _ x => rfl

/-- Composition law for `PaperLib.SymmetricQuotient.map` at the function level. -/
theorem map_comp_fun (g : Y → Z) (f : X → Y) :
    (map (g ∘ f) : SymmetricQuotient n X → SymmetricQuotient n Z) = map g ∘ map f :=
  funext (map_comp g f)

/-- An equivalence `e : X ≃ Y` induces an equivalence
`PaperLib.SymmetricQuotient n X ≃ PaperLib.SymmetricQuotient n Y` with inverse
`PaperLib.SymmetricQuotient.map e.symm`. -/
@[expose]
def mapEquiv (e : X ≃ Y) : SymmetricQuotient n X ≃ SymmetricQuotient n Y where
  toFun := map e
  invFun := map e.symm
  left_inv w := by rw [← map_comp, Equiv.symm_comp_self, map_id]
  right_inv w := by rw [← map_comp, Equiv.self_comp_symm, map_id]

/-- Definitional unfolding of `PaperLib.SymmetricQuotient.mapEquiv`. -/
theorem mapEquiv_def (e : X ≃ Y) :
    mapEquiv (n := n) e =
      { toFun := map e
        invFun := map e.symm
        left_inv := (mapEquiv e).left_inv
        right_inv := (mapEquiv e).right_inv } :=
  rfl

/-- Forward evaluation of `PaperLib.SymmetricQuotient.mapEquiv e` agrees with
`PaperLib.SymmetricQuotient.map e`. -/
@[simp, grind =]
theorem mapEquiv_apply (e : X ≃ Y) (w : SymmetricQuotient n X) :
    mapEquiv e w = map e w :=
  rfl

/-- Inverse evaluation of `PaperLib.SymmetricQuotient.mapEquiv e` agrees with
`PaperLib.SymmetricQuotient.map e.symm`. -/
@[simp, grind =]
theorem mapEquiv_symm_apply (e : X ≃ Y) (w : SymmetricQuotient n Y) :
    (mapEquiv e).symm w = map e.symm w :=
  rfl

/-- `PaperLib.SymmetricQuotient.mapEquiv` sends `Equiv.refl X` to
`Equiv.refl (PaperLib.SymmetricQuotient n X)`. -/
@[simp]
theorem mapEquiv_refl :
    mapEquiv (Equiv.refl X) = Equiv.refl (SymmetricQuotient n X) :=
  Equiv.ext map_id

/-- Symmetry of `PaperLib.SymmetricQuotient.mapEquiv` commutes with `Equiv.symm`. -/
@[simp, grind =]
theorem mapEquiv_symm (e : X ≃ Y) :
    (mapEquiv (n := n) e).symm = mapEquiv e.symm :=
  rfl

/-- Transitivity of `PaperLib.SymmetricQuotient.mapEquiv` commutes with `Equiv.trans`. -/
@[simp, grind =]
theorem mapEquiv_trans (e₁ : X ≃ Y) (e₂ : Y ≃ Z) :
    mapEquiv (e₁.trans e₂) = (mapEquiv (n := n) e₁).trans (mapEquiv e₂) :=
  Equiv.ext fun w ↦ map_comp e₂ e₁ w

end QuotientAPI

end SymmetricQuotient

/-! ### Canonical factorization through `Sym X n` and the sharp bijectivity threshold `n ≤ 2` -/

namespace Sym

section ToSymmetricQuotient

variable {n : ℕ} {X Y : Type*}

/-- Every coordinate-permutation equivalence is a coordinate-set equivalence:
`PaperLib.Sym.permSetoid n X ≤ PaperLib.SymmetricQuotient.setoid n X`. -/
theorem permSetoid_le_symmetricQuotient_setoid :
    permSetoid n X ≤ SymmetricQuotient.setoid n X := by
  rintro x y ⟨σ, rfl⟩
  exact σ.surjective.range_comp x

/-- Canonical factorization map `Sym X n → PaperLib.SymmetricQuotient n X` forgetting coordinate
multiplicities while preserving the underlying coordinate set. -/
@[expose]
def toSymmetricQuotient : _root_.Sym X n → SymmetricQuotient n X :=
  liftOfFn SymmetricQuotient.mk SymmetricQuotient.mk_comp_perm

/-- Definitional unfolding of `PaperLib.Sym.toSymmetricQuotient`. -/
theorem toSymmetricQuotient_def :
    (toSymmetricQuotient : _root_.Sym X n → SymmetricQuotient n X) =
      liftOfFn SymmetricQuotient.mk SymmetricQuotient.mk_comp_perm :=
  rfl

/-- Evaluating `PaperLib.Sym.toSymmetricQuotient` on `Sym.ofFn x` gives
`PaperLib.SymmetricQuotient.mk x`. -/
@[simp, grind =]
theorem toSymmetricQuotient_ofFn (x : Fin n → X) :
    toSymmetricQuotient (_root_.Sym.ofFn x) = SymmetricQuotient.mk x :=
  liftOfFn_ofFn _ _ x

/-- Uniqueness of the factorization `PaperLib.Sym.toSymmetricQuotient` along `Sym.ofFn`. -/
theorem toSymmetricQuotient_unique {k : _root_.Sym X n → SymmetricQuotient n X}
    (hk : ∀ x : Fin n → X, k (_root_.Sym.ofFn x) = SymmetricQuotient.mk x) :
    k = toSymmetricQuotient :=
  liftOfFn_unique _ hk

/-- The canonical factorization `PaperLib.Sym.toSymmetricQuotient` is surjective. -/
theorem surjective_toSymmetricQuotient :
    Function.Surjective (toSymmetricQuotient : _root_.Sym X n → SymmetricQuotient n X) := by
  intro w
  induction w using SymmetricQuotient.ind with
  | _ x => exact ⟨_root_.Sym.ofFn x, toSymmetricQuotient_ofFn x⟩

/-- In degrees `n ≤ 2`, two `n`-tuples with the same coordinate set define the same unordered
multiset in `Sym X n`. -/
theorem ofFn_eq_ofFn_of_range_eq_of_le_two (hn : n ≤ 2) (x y : Fin n → X)
    (hrange : Set.range y = Set.range x) :
    _root_.Sym.ofFn x = _root_.Sym.ofFn y := by
  have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · -- Step 1: degree `n = 0` holds by subsingleton uniqueness on `Fin 0 → X`.
    exact congrArg _root_.Sym.ofFn (Subsingleton.elim x y)
  · -- Step 2: degree `n = 1` matches the unique coordinate value.
    refine congrArg _root_.Sym.ofFn (funext fun i ↦ ?_)
    have hy0 : y 0 ∈ Set.range x := hrange ▸ Set.mem_range_self 0
    obtain ⟨j, hj⟩ := hy0
    rw [Subsingleton.elim i 0, ← hj, Subsingleton.elim j 0]
  · -- Step 3: degree `n = 2` compares equality or swap of the two coordinates.
    by_cases hx : x 0 = x 1
    · refine congrArg _root_.Sym.ofFn (funext fun i ↦ ?_)
      have hyi : y i ∈ Set.range x := hrange ▸ Set.mem_range_self i
      obtain ⟨j, hj⟩ := hyi
      fin_cases i <;> fin_cases j <;> simp_all
    · by_cases hy : y 0 = y 1
      · exfalso
        have hx0 : x 0 ∈ Set.range y := hrange.symm ▸ Set.mem_range_self 0
        have hx1 : x 1 ∈ Set.range y := hrange.symm ▸ Set.mem_range_self 1
        obtain ⟨i₀, hi₀⟩ := hx0
        obtain ⟨i₁, hi₁⟩ := hx1
        have h0 : x 0 = y 0 := by fin_cases i₀ <;> simp_all
        have h1 : x 1 = y 0 := by fin_cases i₁ <;> simp_all
        exact hx (h0.trans h1.symm)
      · have hy0 : y 0 ∈ Set.range x := hrange ▸ Set.mem_range_self 0
        have hy1 : y 1 ∈ Set.range x := hrange ▸ Set.mem_range_self 1
        obtain ⟨j₀, hj₀⟩ := hy0
        obtain ⟨j₁, hj₁⟩ := hy1
        fin_cases j₀ <;> fin_cases j₁
        · exact absurd (hj₀.symm.trans hj₁) hy
        · refine congrArg _root_.Sym.ofFn (funext fun i ↦ ?_)
          fin_cases i <;> simp_all
        · rw [_root_.Sym.ofFn_eq_ofFn_iff]
          refine ⟨Equiv.swap 0 1, funext fun i ↦ ?_⟩
          fin_cases i <;> simp_all
        · exact absurd (hj₀.symm.trans hj₁) hy

/-- For `n ≤ 2`, the canonical factorization `PaperLib.Sym.toSymmetricQuotient` is bijective. -/
theorem bijective_toSymmetricQuotient_of_le_two (hn : n ≤ 2) :
    Function.Bijective (toSymmetricQuotient : _root_.Sym X n → SymmetricQuotient n X) := by
  refine ⟨fun s₁ s₂ h ↦ ?_, surjective_toSymmetricQuotient⟩
  obtain ⟨x, rfl⟩ := _root_.Sym.ofFn_surjective s₁
  obtain ⟨y, rfl⟩ := _root_.Sym.ofFn_surjective s₂
  rw [toSymmetricQuotient_ofFn, toSymmetricQuotient_ofFn, SymmetricQuotient.mk_eq_mk_iff] at h
  exact ofFn_eq_ofFn_of_range_eq_of_le_two hn x y h

/-- Sharp bijectivity threshold: `PaperLib.Sym.toSymmetricQuotient` is bijective if and only if
`n ≤ 2` or `X` is a subsingleton. -/
theorem bijective_toSymmetricQuotient_iff :
    Function.Bijective (toSymmetricQuotient : _root_.Sym X n → SymmetricQuotient n X) ↔
      n ≤ 2 ∨ Subsingleton X := by
  refine ⟨fun hbij ↦ ?_, ?_⟩
  · by_contra! hnot
    rcases hnot with ⟨hn, hsub⟩
    obtain ⟨a, b, hab⟩ := @exists_pair_ne X hsub
    -- Step 1: construct tuples `x` (one `a`, `n - 1` `b`'s) and `y` (`n - 1` `a`'s, one `b`).
    let x : Fin n → X := fun i ↦ if i.val = 0 then a else b
    let y : Fin n → X := fun i ↦ if i.val = n - 1 then b else a
    have hy0 : y ⟨0, by omega⟩ = a := by
      simp only [y]
      split_ifs with h0 <;> [omega; rfl]
    -- Step 2: verify `x` and `y` share the same coordinate range `{a, b}`, so injectivity equates
    -- `Sym.ofFn x = Sym.ofFn y`.
    have hrange : Set.range y = Set.range x := by
      ext z
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.val = n - 1
        · exact ⟨⟨1, by omega⟩, by simp [x, y, hi]⟩
        · exact ⟨⟨0, by omega⟩, by simp [x, y, hi]⟩
      · rintro ⟨i, rfl⟩
        by_cases hi : i.val = 0
        · refine ⟨⟨0, by omega⟩, ?_⟩
          rw [hy0]
          simp [x, hi]
        · exact ⟨⟨n - 1, by omega⟩, by simp [x, y, hi]⟩
    have hmk :
        toSymmetricQuotient (_root_.Sym.ofFn x) = toSymmetricQuotient (_root_.Sym.ofFn y) := by
      rw [toSymmetricQuotient_ofFn, toSymmetricQuotient_ofFn, SymmetricQuotient.mk_eq_mk_iff]
      exact hrange
    have hsym : _root_.Sym.ofFn x = _root_.Sym.ofFn y := hbij.injective hmk
    -- Step 3: contradict multiplicity of `a` (`1` in `x` vs at least `2` in `y`).
    classical
    have hcnt := congrArg (fun s : _root_.Sym X n ↦ Multiset.count a (s : Multiset X)) hsym
    rw [_root_.Sym.count_coe_ofFn, _root_.Sym.count_coe_ofFn] at hcnt
    have hfx : (Finset.univ.filter fun i : Fin n ↦ x i = a) = {⟨0, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x]
      split_ifs with hi
      · exact ⟨fun _ ↦ Fin.ext hi, fun _ ↦ rfl⟩
      · exact ⟨fun hba ↦ absurd hba.symm hab, fun h0 ↦ absurd (congrArg Fin.val h0) hi⟩
    have hfy : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) ⊆
        Finset.univ.filter fun i : Fin n ↦ y i = a := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
      rcases hi with rfl | rfl
      · simp only
        split_ifs with h0 <;> [omega; rfl]
      · simp only
        split_ifs with h1 <;> [omega; rfl]
    have hcard_x : (Finset.univ.filter fun i : Fin n ↦ x i = a).card = 1 := by
      rw [hfx, Finset.card_singleton]
    have hcard_pair : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)).card = 2 :=
      Finset.card_pair (by simp [Fin.ext_iff])
    have hcard_y : 2 ≤ (Finset.univ.filter fun i : Fin n ↦ y i = a).card := by
      rw [← hcard_pair]
      exact Finset.card_le_card hfy
    omega
  · rintro (hn | hsub)
    · exact bijective_toSymmetricQuotient_of_le_two hn
    · refine ⟨fun s₁ s₂ _ ↦ Subsingleton.elim s₁ s₂, surjective_toSymmetricQuotient⟩

/-- Canonical equivalence `Sym X n ≃ PaperLib.SymmetricQuotient n X` when `n ≤ 2`, constructed
explicitly by descending tuple identity across `PaperLib.SymmetricQuotient.lift`. -/
@[expose]
def equivSymmetricQuotientOfLeTwo (hn : n ≤ 2) : _root_.Sym X n ≃ SymmetricQuotient n X where
  toFun := toSymmetricQuotient
  invFun := SymmetricQuotient.lift _root_.Sym.ofFn (ofFn_eq_ofFn_of_range_eq_of_le_two hn)
  left_inv s := by
    obtain ⟨x, rfl⟩ := _root_.Sym.ofFn_surjective s
    rw [toSymmetricQuotient_ofFn, SymmetricQuotient.lift_mk]
  right_inv w := by
    induction w using SymmetricQuotient.ind with
    | _ x => rw [SymmetricQuotient.lift_mk, toSymmetricQuotient_ofFn]

/-- Definitional unfolding of `PaperLib.Sym.equivSymmetricQuotientOfLeTwo`. -/
theorem equivSymmetricQuotientOfLeTwo_def (hn : n ≤ 2) :
    equivSymmetricQuotientOfLeTwo (X := X) hn =
      { toFun := toSymmetricQuotient
        invFun := SymmetricQuotient.lift _root_.Sym.ofFn (ofFn_eq_ofFn_of_range_eq_of_le_two hn)
        left_inv := (equivSymmetricQuotientOfLeTwo hn).left_inv
        right_inv := (equivSymmetricQuotientOfLeTwo hn).right_inv } :=
  rfl

/-- Forward evaluation of `PaperLib.Sym.equivSymmetricQuotientOfLeTwo hn` agrees with
`PaperLib.Sym.toSymmetricQuotient`. -/
@[simp, grind =]
theorem equivSymmetricQuotientOfLeTwo_apply (hn : n ≤ 2) (s : _root_.Sym X n) :
    equivSymmetricQuotientOfLeTwo hn s = toSymmetricQuotient s :=
  rfl

/-- Inverse evaluation of `PaperLib.Sym.equivSymmetricQuotientOfLeTwo hn` on
`PaperLib.SymmetricQuotient.mk x` recovers `Sym.ofFn x`. -/
@[simp, grind =]
theorem equivSymmetricQuotientOfLeTwo_symm_mk (hn : n ≤ 2) (x : Fin n → X) :
    (equivSymmetricQuotientOfLeTwo hn).symm (SymmetricQuotient.mk x) = _root_.Sym.ofFn x :=
  rfl

end ToSymmetricQuotient

end Sym

namespace SymmetricQuotient

section ToSymmetricQuotientNaturality

variable {n : ℕ} {X Y : Type*}

/-- Naturality of `PaperLib.Sym.toSymmetricQuotient` with respect to `Sym.map` and
`PaperLib.SymmetricQuotient.map`. -/
@[simp, grind =]
theorem map_toSymmetricQuotient (f : X → Y) (s : _root_.Sym X n) :
    map f (Sym.toSymmetricQuotient s) = Sym.toSymmetricQuotient (_root_.Sym.map f s) := by
  obtain ⟨x, rfl⟩ := _root_.Sym.ofFn_surjective s
  rw [Sym.toSymmetricQuotient_ofFn, map_mk, _root_.Sym.map_ofFn, Sym.toSymmetricQuotient_ofFn]

end ToSymmetricQuotientNaturality

end SymmetricQuotient

/-! ### Quotient topology, low-degree homeomorphisms, endomorphism saturation, and properness -/

namespace SymmetricQuotient

section QuotientTopology

variable {n : ℕ} {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Quotient topology on `PaperLib.SymmetricQuotient n X` coinduced along
`PaperLib.SymmetricQuotient.mk : (Fin n → X) → PaperLib.SymmetricQuotient n X`. -/
instance instTopologicalSpace : TopologicalSpace (SymmetricQuotient n X) :=
  instTopologicalSpaceQuotient

/-- The canonical projection `PaperLib.SymmetricQuotient.mk` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous (mk : (Fin n → X) → SymmetricQuotient n X) :=
  continuous_quot_mk

/-- `PaperLib.SymmetricQuotient.mk` is a topological quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk : (Fin n → X) → SymmetricQuotient n X) :=
  isQuotientMap_quot_mk

/-- Universal continuity of descent out of `PaperLib.SymmetricQuotient n X`: a descended map
`PaperLib.SymmetricQuotient.lift f hf` is continuous whenever `f : (Fin n → X) → Z` is
continuous. -/
@[continuity, fun_prop]
theorem continuous_lift {f : (Fin n → X) → Z}
    (hf : ∀ x y : Fin n → X, Set.range y = Set.range x → f x = f y)
    (hcont : Continuous f) : Continuous (lift f hf) :=
  continuous_quot_lift hf hcont

/-- Functorial continuity: any continuous map `f : X → Y` induces a continuous map
`PaperLib.SymmetricQuotient.map f` between coordinate-set quotients. -/
@[continuity, fun_prop]
theorem continuous_map {f : X → Y} (hf : Continuous f) :
    Continuous (map f : SymmetricQuotient n X → SymmetricQuotient n Y) :=
  continuous_lift _ (continuous_mk.comp (Continuous.piMap fun _ ↦ hf))

/-- A homeomorphism `e : X ≃ₜ Y` induces a homeomorphism
`PaperLib.SymmetricQuotient n X ≃ₜ PaperLib.SymmetricQuotient n Y` with inverse
`PaperLib.SymmetricQuotient.map e.symm`.

This is the unconstrained degree-`n` Borsuk–Ulam coordinate-set quotient functoriality on
`PaperLib.SymmetricQuotient n X`, mathematically distinct from `PaperLib.DoubleAlong.mapHomeomorph`
(which acts on topological doubles `DoubleAlong A` glued along a distinguished subset `A ⊆ X` and
requires a subset-preserving condition `e '' A = B`). -/
@[expose]
def mapHomeomorph (e : X ≃ₜ Y) : SymmetricQuotient n X ≃ₜ SymmetricQuotient n Y where
  toEquiv := mapEquiv e.toEquiv
  continuous_toFun := continuous_map e.continuous
  continuous_invFun := continuous_map e.continuous_symm

/-- Definitional unfolding of `PaperLib.SymmetricQuotient.mapHomeomorph`. -/
theorem mapHomeomorph_def (e : X ≃ₜ Y) :
    mapHomeomorph (n := n) e =
      { toEquiv := mapEquiv e.toEquiv
        continuous_toFun := continuous_map e.continuous
        continuous_invFun := continuous_map e.continuous_symm } :=
  rfl

/-- Underlying equivalence of `PaperLib.SymmetricQuotient.mapHomeomorph e` is
`PaperLib.SymmetricQuotient.mapEquiv e.toEquiv`. -/
@[simp, grind =]
theorem mapHomeomorph_toEquiv (e : X ≃ₜ Y) :
    (mapHomeomorph (n := n) e).toEquiv = mapEquiv e.toEquiv :=
  rfl

/-- Forward evaluation of `PaperLib.SymmetricQuotient.mapHomeomorph e` agrees with
`PaperLib.SymmetricQuotient.map e`. -/
@[simp, grind =]
theorem mapHomeomorph_apply (e : X ≃ₜ Y) (w : SymmetricQuotient n X) :
    mapHomeomorph e w = map e w :=
  rfl

/-- Inverse evaluation of `PaperLib.SymmetricQuotient.mapHomeomorph e` agrees with
`PaperLib.SymmetricQuotient.map e.symm`. -/
@[simp, grind =]
theorem mapHomeomorph_symm_apply (e : X ≃ₜ Y) (w : SymmetricQuotient n Y) :
    (mapHomeomorph e).symm w = map e.symm w :=
  rfl

/-- `PaperLib.SymmetricQuotient.mapHomeomorph` sends `Homeomorph.refl X` to
`Homeomorph.refl (PaperLib.SymmetricQuotient n X)`. -/
@[simp]
theorem mapHomeomorph_refl :
    mapHomeomorph (n := n) (Homeomorph.refl X) = Homeomorph.refl (SymmetricQuotient n X) :=
  Homeomorph.ext map_id

/-- Symmetry of `PaperLib.SymmetricQuotient.mapHomeomorph` commutes with `Homeomorph.symm`. -/
@[simp, grind =]
theorem mapHomeomorph_symm (e : X ≃ₜ Y) :
    (mapHomeomorph (n := n) e).symm = mapHomeomorph e.symm :=
  rfl

/-- Transitivity of `PaperLib.SymmetricQuotient.mapHomeomorph` commutes with `Homeomorph.trans`. -/
@[simp, grind =]
theorem mapHomeomorph_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    mapHomeomorph (e₁.trans e₂) = (mapHomeomorph (n := n) e₁).trans (mapHomeomorph e₂) :=
  Homeomorph.ext fun w ↦ map_comp e₂ e₁ w

/-- If `X` is compact, then `PaperLib.SymmetricQuotient n X` is compact. -/
instance instCompactSpace [CompactSpace X] : CompactSpace (SymmetricQuotient n X) :=
  Quotient.compactSpace

/-- Canonical homeomorphism `PaperLib.SymmetricQuotient 0 X ≃ₜ PUnit` identifying the zeroth
coordinate-set quotient with a point. -/
@[expose]
def zeroHomeomorph : SymmetricQuotient 0 X ≃ₜ PUnit where
  toFun _ := PUnit.unit
  invFun _ := mk Fin.elim0
  left_inv w := Subsingleton.elim _ w
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- Definitional unfolding of `PaperLib.SymmetricQuotient.zeroHomeomorph`. -/
theorem zeroHomeomorph_def :
    zeroHomeomorph (X := X) =
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ mk Fin.elim0
        left_inv := fun w ↦ Subsingleton.elim _ w
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const } :=
  rfl

/-- Forward evaluation of `PaperLib.SymmetricQuotient.zeroHomeomorph` on `mk x` is `PUnit.unit`.
-/
@[simp, grind =]
theorem zeroHomeomorph_mk (x : Fin 0 → X) :
    zeroHomeomorph (mk x) = PUnit.unit :=
  rfl

/-- Inverse evaluation of `PaperLib.SymmetricQuotient.zeroHomeomorph` sends `u : PUnit` to
`mk Fin.elim0`. -/
@[simp, grind =]
theorem zeroHomeomorph_symm_apply (u : PUnit) :
    (zeroHomeomorph (X := X)).symm u = mk Fin.elim0 :=
  rfl

/-- Canonical homeomorphism `PaperLib.SymmetricQuotient 1 X ≃ₜ X` induced by evaluation at the
unique coordinate `0 : Fin 1`. -/
@[expose]
def oneHomeomorph : SymmetricQuotient 1 X ≃ₜ X where
  toFun := lift (fun x ↦ x 0) fun x y hxy ↦ by
    have hy0 : y 0 ∈ Set.range x := hxy ▸ Set.mem_range_self 0
    obtain ⟨i, hi⟩ := hy0
    rwa [Subsingleton.elim i 0] at hi
  invFun a := mk fun _ ↦ a
  left_inv w := by
    induction w using ind with
    | _ x =>
      exact congrArg mk (funext fun i ↦ congrArg x (Subsingleton.elim 0 i))
  right_inv _ := rfl
  continuous_toFun := continuous_lift _ (continuous_apply 0)
  continuous_invFun := continuous_mk.comp (continuous_pi fun _ ↦ continuous_id)

/-- Definitional unfolding of `PaperLib.SymmetricQuotient.oneHomeomorph`. -/
theorem oneHomeomorph_def :
    oneHomeomorph (X := X) =
      { toFun := oneHomeomorph.toFun
        invFun := fun a ↦ mk fun _ ↦ a
        left_inv := oneHomeomorph.left_inv
        right_inv := fun _ ↦ rfl
        continuous_toFun := oneHomeomorph.continuous_toFun
        continuous_invFun := oneHomeomorph.continuous_invFun } :=
  rfl

/-- Forward evaluation of `PaperLib.SymmetricQuotient.oneHomeomorph` on `mk x` recovers `x 0`. -/
@[simp, grind =]
theorem oneHomeomorph_mk (x : Fin 1 → X) :
    oneHomeomorph (mk x) = x 0 :=
  rfl

/-- Inverse evaluation of `PaperLib.SymmetricQuotient.oneHomeomorph` sends `a : X` to the constant
`1`-tuple class `mk (fun _ ↦ a)`. -/
@[simp, grind =]
theorem oneHomeomorph_symm_apply (a : X) :
    oneHomeomorph.symm a = mk (fun _ : Fin 1 ↦ a) :=
  rfl

/-- Naturality of `PaperLib.SymmetricQuotient.oneHomeomorph` with respect to
`PaperLib.SymmetricQuotient.mapHomeomorph`: evaluation at coordinate `0` intertwines
`mapHomeomorph e` with `e`. -/
theorem oneHomeomorph_mapHomeomorph (e : X ≃ₜ Y) (w : SymmetricQuotient 1 X) :
    oneHomeomorph (mapHomeomorph e w) = e (oneHomeomorph w) := by
  induction w using ind with
  | _ x => rfl

end QuotientTopology

end SymmetricQuotient

namespace Sym

section FactorizationTopology

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- The canonical factorization `PaperLib.Sym.toSymmetricQuotient` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toSymmetricQuotient :
    Continuous (toSymmetricQuotient : _root_.Sym X n → SymmetricQuotient n X) :=
  continuous_liftOfFn _ SymmetricQuotient.continuous_mk

/-- The canonical factorization `PaperLib.Sym.toSymmetricQuotient` is a topological quotient map. -/
theorem isQuotientMap_toSymmetricQuotient :
    IsQuotientMap (toSymmetricQuotient : _root_.Sym X n → SymmetricQuotient n X) := by
  rw [← _root_.Sym.isQuotientMap_ofFn.of_comp_iff]
  have hcomp : (toSymmetricQuotient : _root_.Sym X n → SymmetricQuotient n X) ∘ _root_.Sym.ofFn =
      SymmetricQuotient.mk := funext toSymmetricQuotient_ofFn
  rw [hcomp]
  exact SymmetricQuotient.isQuotientMap_mk

/-- Canonical homeomorphism `Sym X n ≃ₜ PaperLib.SymmetricQuotient n X` when `n ≤ 2`. -/
@[expose]
def homeomorphSymmetricQuotientOfLeTwo (hn : n ≤ 2) :
    _root_.Sym X n ≃ₜ SymmetricQuotient n X where
  toEquiv := equivSymmetricQuotientOfLeTwo hn
  continuous_toFun := continuous_toSymmetricQuotient
  continuous_invFun := SymmetricQuotient.continuous_lift _ _root_.Sym.continuous_ofFn

/-- Definitional unfolding of `PaperLib.Sym.homeomorphSymmetricQuotientOfLeTwo`. -/
theorem homeomorphSymmetricQuotientOfLeTwo_def (hn : n ≤ 2) :
    homeomorphSymmetricQuotientOfLeTwo (X := X) hn =
      { toEquiv := equivSymmetricQuotientOfLeTwo hn
        continuous_toFun := continuous_toSymmetricQuotient
        continuous_invFun := SymmetricQuotient.continuous_lift _ _root_.Sym.continuous_ofFn } :=
  rfl

/-- Forward evaluation of `PaperLib.Sym.homeomorphSymmetricQuotientOfLeTwo hn` agrees with
`PaperLib.Sym.toSymmetricQuotient`. -/
@[simp, grind =]
theorem homeomorphSymmetricQuotientOfLeTwo_apply (hn : n ≤ 2) (s : _root_.Sym X n) :
    homeomorphSymmetricQuotientOfLeTwo hn s = toSymmetricQuotient s :=
  rfl

/-- Inverse evaluation of `PaperLib.Sym.homeomorphSymmetricQuotientOfLeTwo hn` on
`PaperLib.SymmetricQuotient.mk x` recovers `Sym.ofFn x`. -/
@[simp, grind =]
theorem homeomorphSymmetricQuotientOfLeTwo_symm_mk (hn : n ≤ 2) (x : Fin n → X) :
    (homeomorphSymmetricQuotientOfLeTwo hn).symm (SymmetricQuotient.mk x) = _root_.Sym.ofFn x :=
  rfl

end FactorizationTopology

end Sym

namespace SymmetricQuotient

section LowDegreeBridge

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For `n ≤ 2`, `PaperLib.SymmetricQuotient.mapHomeomorph e` intertwines the canonical
homeomorphism `PaperLib.Sym.homeomorphSymmetricQuotientOfLeTwo hn` with `Sym.map e`. -/
theorem mapHomeomorph_homeomorphSymmetricQuotientOfLeTwo (hn : n ≤ 2) (e : X ≃ₜ Y)
    (s : _root_.Sym X n) :
    mapHomeomorph e (Sym.homeomorphSymmetricQuotientOfLeTwo hn s) =
      Sym.homeomorphSymmetricQuotientOfLeTwo hn (_root_.Sym.map e s) := by
  simp

end LowDegreeBridge

section SaturationAndProperness

variable {n : ℕ} {X : Type*}

/-- Every point-fiber `PaperLib.SymmetricQuotient.mk ⁻¹' {w}` in `Fin n → X` is finite, without
any topological or separation assumption on `X`. -/
theorem finite_preimage_mk_singleton (w : SymmetricQuotient n X) :
    (mk ⁻¹' {w}).Finite := by
  induction w using ind with
  | _ x =>
    have hR : (Set.range x).Finite := Set.finite_range x
    let : Finite ↥(Set.range x) := hR.to_subtype
    let φ : ↥(mk ⁻¹' {mk x}) → (Fin n → ↥(Set.range x)) :=
      fun y i ↦ ⟨y.val i, by
        have hy : Set.range y.val = Set.range x := mk_eq_mk_iff.mp y.prop.symm
        exact hy ▸ Set.mem_range_self i⟩
    have hφ : Function.Injective φ := by
      intro y₁ y₂ h
      ext i
      exact congrArg Subtype.val (congrFun h i)
    exact Set.finite_coe_iff.mp (Finite.of_injective φ hφ)

/-- Endomorphism-monoid saturation formula: the saturation `mk ⁻¹' (mk '' S)` of any subset
`S : Set (Fin n → X)` under coordinate-set equivalence is the finite union over all self-maps
`g, f : Fin n → Fin n` of `((· ∘ g) ⁻¹' S) ∩ {y | y ∘ (g ∘ f) = y}`. -/
theorem preimage_mk_image_mk (S : Set (Fin n → X)) :
    mk ⁻¹' (mk '' S) =
      ⋃ (g : Fin n → Fin n) (f : Fin n → Fin n), ((· ∘ g) ⁻¹' S) ∩ {y | y ∘ (g ∘ f) = y} := by
  ext y
  simp only [Set.mem_preimage, Set.mem_image, mk_eq_mk_iff, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hxS, hxy⟩
    have hxy_sub : ∀ i : Fin n, ∃ j : Fin n, y j = x i := fun i ↦ by
      have hxi : x i ∈ Set.range y := hxy ▸ Set.mem_range_self i
      exact hxi
    have hyx_sub : ∀ j : Fin n, ∃ i : Fin n, x i = y j := fun j ↦ by
      have hyj : y j ∈ Set.range x := hxy.symm ▸ Set.mem_range_self j
      exact hyj
    choose g hg using hxy_sub
    choose f hf using hyx_sub
    refine ⟨g, f, ?_, ?_⟩
    · have hyg : y ∘ g = x := funext hg
      rwa [hyg]
    · ext j
      exact (hg (f j)).trans (hf j)
  · rintro ⟨g, f, hyg, hygf⟩
    refine ⟨y ∘ g, hyg, Set.Subset.antisymm ?_ ?_⟩
    · rintro z ⟨j, rfl⟩
      exact ⟨f j, congrFun hygf j⟩
    · rintro z ⟨i, rfl⟩
      exact ⟨g i, rfl⟩

section HausdorffProper

variable [TopologicalSpace X]

/-- Over a Hausdorff space `X`, the coordinate-set quotient projection
`PaperLib.SymmetricQuotient.mk : (Fin n → X) → PaperLib.SymmetricQuotient n X` is a closed map. -/
theorem isClosedMap_mk [T2Space X] :
    IsClosedMap (mk : (Fin n → X) → SymmetricQuotient n X) := by
  intro C hC
  rw [← isQuotientMap_mk.isCoinducing.isClosed_preimage, preimage_mk_image_mk]
  refine isClosed_iUnion_of_finite fun g ↦ isClosed_iUnion_of_finite fun f ↦ ?_
  exact (hC.preimage (Pi.continuous_precomp g)).inter
    (isClosed_eq (Pi.continuous_precomp (g ∘ f)) continuous_id)

/-- Over a Hausdorff space `X`,
`PaperLib.SymmetricQuotient.mk : (Fin n → X) → PaperLib.SymmetricQuotient n X` is a Bourbaki-proper
map. -/
theorem isProperMap_mk [T2Space X] :
    IsProperMap (mk : (Fin n → X) → SymmetricQuotient n X) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_mk, isClosedMap_mk, fun w ↦ (finite_preimage_mk_singleton w).isCompact⟩

/-- Over a Hausdorff space `X`, a subset `K : Set (PaperLib.SymmetricQuotient n X)` is compact if
and only if its preimage `PaperLib.SymmetricQuotient.mk ⁻¹' K` in `Fin n → X` is compact. -/
theorem isCompact_iff_isCompact_preimage [T2Space X] {K : Set (SymmetricQuotient n X)} :
    IsCompact K ↔ IsCompact (mk ⁻¹' K) := by
  refine ⟨fun hK ↦ isProperMap_mk.isCompact_preimage hK, fun hpre ↦ ?_⟩
  rw [← Set.image_preimage_eq K mk_surjective]
  exact hpre.image continuous_mk

/-- Over a Hausdorff space `X`, the Borsuk–Ulam coordinate-set quotient
`PaperLib.SymmetricQuotient n X` is Hausdorff. -/
instance instT2Space [T2Space X] : T2Space (SymmetricQuotient n X) :=
  isProperMap_mk.t2Space mk_surjective

/-- Over a `T₃` space `X`, `PaperLib.SymmetricQuotient n X` is a `T₃` space. -/
instance instT3Space [T3Space X] : T3Space (SymmetricQuotient n X) :=
  isProperMap_mk.t3Space mk_surjective

/-- Over a weakly locally compact Hausdorff space `X`, `PaperLib.SymmetricQuotient n X` is weakly
locally compact. -/
instance instWeaklyLocallyCompactSpace [T2Space X] [WeaklyLocallyCompactSpace X] :
    WeaklyLocallyCompactSpace (SymmetricQuotient n X) :=
  isProperMap_mk.weaklyLocallyCompactSpace mk_surjective

/-- Over a locally compact Hausdorff space `X`, `PaperLib.SymmetricQuotient n X` is locally
compact. -/
instance instLocallyCompactSpace [T2Space X] [LocallyCompactSpace X] :
    LocallyCompactSpace (SymmetricQuotient n X) :=
  isProperMap_mk.locallyCompactSpace mk_surjective

/-- Over a second-countable Hausdorff space `X`, `PaperLib.SymmetricQuotient n X` is
second-countable. -/
instance instSecondCountableTopology [T2Space X] [SecondCountableTopology X] :
    SecondCountableTopology (SymmetricQuotient n X) :=
  isProperMap_mk.secondCountableTopology mk_surjective

/-- Over a second-countable `T₃` space `X`, `PaperLib.SymmetricQuotient n X` is metrizable. -/
theorem metrizableSpace [SecondCountableTopology X] [T3Space X] :
    MetrizableSpace (SymmetricQuotient n X) :=
  isProperMap_mk.metrizableSpace mk_surjective

end HausdorffProper

end SaturationAndProperness

end SymmetricQuotient

namespace Sym

section ProperFactorization

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- Over a Hausdorff space `X`, the canonical factorization `PaperLib.Sym.toSymmetricQuotient` is a
proper map. -/
theorem isProperMap_toSymmetricQuotient [T2Space X] :
    IsProperMap (toSymmetricQuotient : _root_.Sym X n → SymmetricQuotient n X) := by
  refine isProperMap_of_comp_of_surj _root_.Sym.continuous_ofFn continuous_toSymmetricQuotient ?_
    _root_.Sym.ofFn_surjective
  have hcomp : (toSymmetricQuotient : _root_.Sym X n → SymmetricQuotient n X) ∘ _root_.Sym.ofFn =
      SymmetricQuotient.mk := funext toSymmetricQuotient_ofFn
  rw [hcomp]
  exact SymmetricQuotient.isProperMap_mk

/-- Over a Hausdorff space `X`, the canonical factorization `PaperLib.Sym.toSymmetricQuotient` is a
closed map. -/
theorem isClosedMap_toSymmetricQuotient [T2Space X] :
    IsClosedMap (toSymmetricQuotient : _root_.Sym X n → SymmetricQuotient n X) :=
  isProperMap_toSymmetricQuotient.isClosedMap

end ProperFactorization

end Sym

/-! ### Non-openness in degree `3` on `ℝ` and multiplicity separations -/

namespace SymmetricQuotient

private lemma range_vec3_aab_eq_abb {α : Type*} (a b : α) :
    Set.range ![a, a, b] = Set.range ![a, b, b] := by
  ext z
  simp only [Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> first | exact ⟨0, rfl⟩ | exact ⟨2, rfl⟩

/-- In degree `3` over `ℝ`, the coordinate-set quotient projection
`PaperLib.SymmetricQuotient.mk : (Fin 3 → ℝ) → PaperLib.SymmetricQuotient 3 ℝ` is not an open
map: the open box `(-1, 1) × (-1, 1) × (9, 11)` contains `![0, 0, 10]`, whose coordinate-set class
also contains `![0, 10, 10]`, yet arbitrarily small perturbations `![0, 10 - ε, 10 + ε]` have two
distinct values above `9` and cannot share their coordinate set with any triple in
`(-1, 1) × (-1, 1) × (9, 11)`. -/
theorem not_isOpenMap_mk_three_real :
    ¬ IsOpenMap (mk : (Fin 3 → ℝ) → SymmetricQuotient 3 ℝ) := by
  intro hopen
  -- Step 1: form the open box `U = (-1, 1) × (-1, 1) × (9, 11)` and its saturated preimage `V`.
  let U : Set (Fin 3 → ℝ) :=
    Set.pi Set.univ ![Set.Ioo (-1 : ℝ) 1, Set.Ioo (-1 : ℝ) 1, Set.Ioo (9 : ℝ) 11]
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ ↦ by
    fin_cases i <;> exact isOpen_Ioo
  have hV_open : IsOpen (mk ⁻¹' (mk '' U)) :=
    (hopen U hU_open).preimage continuous_mk
  -- Step 2: place `y₀ = ![0, 10, 10]` in `V` via `x₀ = ![0, 0, 10] ∈ U` and pull back along `γ`.
  let y₀ : Fin 3 → ℝ := ![0, 10, 10]
  let x₀ : Fin 3 → ℝ := ![0, 0, 10]
  have hx₀U : x₀ ∈ U := fun i _ ↦ by
    fin_cases i
    · simp [x₀]
    · simp [x₀]
    · change (10 : ℝ) ∈ Set.Ioo (9 : ℝ) 11; norm_num
  have hy₀V : y₀ ∈ mk ⁻¹' (mk '' U) :=
    ⟨x₀, hx₀U, mk_eq_mk_iff.mpr (range_vec3_aab_eq_abb (0 : ℝ) 10).symm⟩
  let γ : ℝ → Fin 3 → ℝ := fun ε ↦ ![0, 10 - ε, 10 + ε]
  have hγ_cont : Continuous γ := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_const
    · exact continuous_const.sub continuous_id
    · exact continuous_const.add continuous_id
  have hγ0 : γ 0 = y₀ := by ext i; fin_cases i <;> simp [γ, y₀]
  have hnhds : γ ⁻¹' (mk ⁻¹' (mk '' U)) ∈ 𝓝 (0 : ℝ) :=
    (hV_open.preimage hγ_cont).mem_nhds (by simpa only [Set.mem_preimage, hγ0] using hy₀V)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  -- Step 3: a small `ε > 0` forces two distinct values `10 - ε, 10 + ε > 9` into the single slot
  -- `u 2` of some `u ∈ U`, contradiction.
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  obtain ⟨u, huU, hmk_eq⟩ := hδ_sub hε_ball
  have hrange : Set.range (γ ε) = Set.range u := mk_eq_mk_iff.mp hmk_eq
  have hu0 : u 0 < 1 := (huU 0 trivial).2
  have hu1 : u 1 < 1 := (huU 1 trivial).2
  have hmem1 : 10 - ε ∈ Set.range u := hrange ▸ ⟨1, rfl⟩
  have hmem2 : 10 + ε ∈ Set.range u := hrange ▸ ⟨2, rfl⟩
  obtain ⟨i₁, hi₁⟩ := hmem1
  obtain ⟨i₂, hi₂⟩ := hmem2
  have hi₁_eq : i₁ = 2 := by
    fin_cases i₁
    · change u 0 = 10 - ε at hi₁; linarith
    · change u 1 = 10 - ε at hi₁; linarith
    · rfl
  have hi₂_eq : i₂ = 2 := by
    fin_cases i₂
    · change u 0 = 10 + ε at hi₂; linarith
    · change u 1 = 10 + ε at hi₂; linarith
    · rfl
  rw [hi₁_eq] at hi₁
  rw [hi₂_eq] at hi₂
  linarith [hi₁.symm.trans hi₂]

/-- Multiplicity-collapse separation on `ℚ` in degree `3`: `![0, 0, 1]` and `![0, 1, 1]` define
distinct unordered multisets in `Sym ℚ 3`, yet map to the same point in
`PaperLib.SymmetricQuotient 3 ℚ`. -/
theorem mk_rat_three_multiplicity_collapse :
    _root_.Sym.ofFn (![0, 0, 1] : Fin 3 → ℚ) ≠ _root_.Sym.ofFn ![0, 1, 1] ∧
      mk (![0, 0, 1] : Fin 3 → ℚ) = mk ![0, 1, 1] := by
  refine ⟨fun h ↦ ?_, mk_eq_mk_iff.mpr (range_vec3_aab_eq_abb (0 : ℚ) 1).symm⟩
  have hcnt := congrArg (fun s : _root_.Sym ℚ 3 ↦ Multiset.count (0 : ℚ) (s : Multiset ℚ)) h
  rw [_root_.Sym.count_coe_ofFn, _root_.Sym.count_coe_ofFn] at hcnt
  revert hcnt
  decide

/-- Distinctness separation on `ℚ` in degree `2`: `![0, 1]` and `![0, 0]` map to distinct points of
`PaperLib.SymmetricQuotient 2 ℚ`. -/
theorem mk_rat_two_ne :
    mk (![0, 1] : Fin 2 → ℚ) ≠ mk ![0, 0] := by
  rw [Ne, mk_eq_mk_iff]
  intro h
  have h1 : (1 : ℚ) ∈ Set.range (![0, 0] : Fin 2 → ℚ) := h.symm ▸ ⟨1, rfl⟩
  obtain ⟨i, hi⟩ := h1
  fin_cases i <;> norm_num at hi

-- Non-vacuity check on the non-discrete Hausdorff Baire space `ℕ → ℕ`: `SymmetricQuotient 3`
-- over `ℕ → ℕ` is Hausdorff, collapses multiplicity between `![0, 1, 1]` and `![0, 0, 1]`, and
-- separates `![0, 1, 1]` from `![0, 0, 0]`.
example :
    T2Space (ℕ → ℕ) ∧ ¬ DiscreteTopology (ℕ → ℕ) ∧ T2Space (SymmetricQuotient 3 (ℕ → ℕ)) ∧
      _root_.Sym.ofFn (![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1] : Fin 3 → (ℕ → ℕ)) ≠
        _root_.Sym.ofFn ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1] ∧
      mk (![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1] : Fin 3 → (ℕ → ℕ)) =
        mk ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1] ∧
      mk (![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1] : Fin 3 → (ℕ → ℕ)) ≠
        mk ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0] := by
  refine ⟨inferInstance, TauCeti.not_discreteTopology_pi, inferInstance, ?_,
    mk_eq_mk_iff.mpr (range_vec3_aab_eq_abb (fun _ : ℕ ↦ (0 : ℕ)) (fun _ ↦ 1)), ?_⟩
  · intro h
    classical
    have hcnt := congrArg
      (fun s : _root_.Sym (ℕ → ℕ) 3 ↦ Multiset.count (fun _ : ℕ ↦ (0 : ℕ)) (s : Multiset (ℕ → ℕ)))
      h
    rw [_root_.Sym.count_coe_ofFn, _root_.Sym.count_coe_ofFn] at hcnt
    have hf1 : (Finset.univ.filter fun i : Fin 3 ↦
        (![fun _ : ℕ ↦ 0, fun _ ↦ 1, fun _ ↦ 1] i) = fun _ ↦ 0) = {0} := by
      ext i
      fin_cases i <;> simp [funext_iff]
    have hf2 : (Finset.univ.filter fun i : Fin 3 ↦
        (![fun _ : ℕ ↦ 0, fun _ ↦ 0, fun _ ↦ 1] i) = fun _ ↦ 0) = {0, 1} := by
      ext i
      fin_cases i <;> simp [funext_iff]
    rw [hf1, hf2] at hcnt
    norm_num at hcnt
  · rw [Ne, mk_eq_mk_iff]
    intro h
    have h1 : (fun _ : ℕ ↦ (1 : ℕ)) ∈
        Set.range (![fun _ : ℕ ↦ 0, fun _ ↦ 0, fun _ ↦ 0] : Fin 3 → (ℕ → ℕ)) :=
      h.symm ▸ ⟨1, rfl⟩
    obtain ⟨i, hi⟩ := h1
    have hi0 := congrFun hi 0
    fin_cases i <;> simp at hi0

end SymmetricQuotient

namespace Sym

/-- In degree `3` over `ℝ`, the canonical factorization `PaperLib.Sym.toSymmetricQuotient` is not an
open map. -/
theorem not_isOpenMap_toSymmetricQuotient_three_real :
    ¬ IsOpenMap (toSymmetricQuotient : _root_.Sym ℝ 3 → SymmetricQuotient 3 ℝ) := by
  intro hopen
  have hcomp : (SymmetricQuotient.mk : (Fin 3 → ℝ) → SymmetricQuotient 3 ℝ) =
      toSymmetricQuotient ∘ _root_.Sym.ofFn := funext fun x ↦ (toSymmetricQuotient_ofFn x).symm
  apply SymmetricQuotient.not_isOpenMap_mk_three_real
  rw [hcomp]
  exact hopen.comp _root_.Sym.isOpenMap_ofFn

end Sym

end PaperLib

end
