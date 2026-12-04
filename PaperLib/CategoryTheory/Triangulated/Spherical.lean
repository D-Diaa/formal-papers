module

public import PaperLib.CategoryTheory.Linear.HomCongr
public import PaperLib.CategoryTheory.Triangulated.ExceptionalSequence
public import PaperLib.CategoryTheory.Triangulated.SerreFunctor

import PaperLib.CategoryTheory.Linear.ScalarEndomorphism

/-!
# Strongly Rigid and Spherical Objects, Euler Pairings, and Mukai's Lemma

Let `D` be a `k`-linear category equipped with an additive `ℤ`-shift over a field `k`, and let
`ω : D ⥤ D` be a canonical-twist endofunctor. Motivated by Seidel–Thomas spherical objects and
Mukai's exact-triangle rigidity inequality on two-dimensional categories, this module develops
(all results compile `sorry`-free under standard Lean axioms):

1. **Strongly rigid and $d$-spherical objects, shift/equivalence invariance, and Euler pairings**:
   - `PaperLib.CategoryTheory.IsStronglyRigid ω E`: self-`Ext¹` vanishing `∀ f : E ⟶ E⟦1⟧, f = 0`
     together with canonical twist invariance `Nonempty (E ≅ ω.obj E)`.
   - `PaperLib.CategoryTheory.IsSpherical k d ω E`: guarded unit endomorphism and top-`Ext^d`
     dimensions `(Module.Finite k (E ⟶ E) ∧ Module.finrank k (E ⟶ E) = 1)` and
     `(Module.Finite k (E ⟶ E⟦d⟧) ∧ Module.finrank k (E ⟶ E⟦d⟧) = 1)`, vanishing of `E ⟶ E⟦i⟧` for
     all `i ∉ {0, d}`, and `Nonempty (E ≅ ω.obj E)`.
   - `PaperLib.CategoryTheory.homEulerPairing k X Y`: the alternating shifted-`Hom` Euler pairing
     `∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (X ⟶ Y⟦i⟧) : ℤ)`, evaluating to
     `1 + (d.negOnePow : ℤ)` on any $d$-spherical object (`d ≠ 0`), and in particular `2` for
     `2`-spherical objects (`IsSpherical.homEulerPairing_self_two`).
   - Complete `_def`, `_iff`, isomorphism invariance, shift invariance (`isStronglyRigid_shift_iff`,
     `isSpherical_shift_iff`), `k`-linear shift-commuting equivalence invariance, non-zeroness
     (`IsSpherical.not_isZero`), and `IsSpherical.isStronglyRigid` (`d ≠ 1`).
2. **Mukai's Lemma with involutive canonical twist (`ω ⋙ ω ≅ 𝟭 D`)**:
   - **Part A ($\omega$-invariance of outer vertices)**: in any pretriangulated category `D` with a
     shift-commuting triangulated endofunctor `ω : D ⥤ D` satisfying `eω : ω ⋙ ω ≅ 𝟭 D`, for any
     distinguished triangle `T : Triangle D` (`A ⟶ E ⟶ B ⟶ A⟦1⟧`) with `Hom^{-1}(A, B) = 0`,
     `Hom^0(A, ω B) = 0`, and `Nonempty (E ≅ ω.obj E)`, both `Nonempty (A ≅ ω.obj A)` and
     `Nonempty (B ≅ ω.obj B)` hold (`mukai_omega_invariant_of_distTriang`).
   - **Part B (Mukai's $\mathrm{Ext}^1$ dimension inequality and strong-rigidity inheritance)**:
     when `D` carries a Bondal–Kapranov Serre functor `S : SerreFunctor k D` with
     `S.functor ≅ ω ⋙ shiftFunctor D 2` and `Hom^0(A, B) = 0`, `Hom^0(A, ω B) = 0`, one has
     `Module.finrank k (A ⟶ A⟦1⟧) + Module.finrank k (B ⟶ B⟦1⟧) ≤ Module.finrank k (E ⟶ E⟦1⟧)`
     (`mukai_finrank_ext_one_le_of_distTriang`); consequently, when `eω : ω ⋙ ω ≅ 𝟭 D`,
     `Hom^{0,-1}(A, B) = 0`, `Hom^0(A, ω B) = 0`, and `IsStronglyRigid ω E`, both `A` and `B`
     are strongly rigid (`mukai_isStronglyRigid_of_distTriang`).

## Main declarations

* `PaperLib.CategoryTheory.IsStronglyRigid`, `PaperLib.CategoryTheory.IsSpherical`,
  `PaperLib.CategoryTheory.homEulerPairing`, `PaperLib.CategoryTheory.IsSpherical.isStronglyRigid`,
  `PaperLib.CategoryTheory.IsSpherical.not_isZero`,
  `PaperLib.CategoryTheory.IsSpherical.homEulerPairing_self`,
  `PaperLib.CategoryTheory.IsSpherical.homEulerPairing_self_two`,
  `PaperLib.CategoryTheory.isStronglyRigid_shift_iff`,
  `PaperLib.CategoryTheory.isSpherical_shift_iff`,
  `PaperLib.CategoryTheory.isStronglyRigid_functor_obj_iff`,
  `PaperLib.CategoryTheory.isSpherical_functor_obj_iff`.
* `PaperLib.CategoryTheory.mukai_omega_invariant_of_distTriang`,
  `PaperLib.CategoryTheory.mukai_finrank_ext_one_le_of_distTriang`,
  `PaperLib.CategoryTheory.mukai_isStronglyRigid_of_distTriang`.

## References

* P. Seidel and R. P. Thomas, *Braid group actions on derived categories of coherent sheaves*,
  Duke Math. J. 108 (2001), 37–108, DOI `10.1215/s0012-7094-01-10812-0`.
* S. Mukai, *Symplectic structure of the moduli space of sheaves on an abelian or K3 surface*,
  Invent. Math. 77 (1984), 101–116, DOI `10.1007/bf01389137`.
* A. I. Bondal and M. M. Kapranov, *Representable functors, Serre functors, and mutations*,
  Math. USSR-Izvestiya 35 (1990), 519–541, DOI `10.1070/im1990v035n03abeh000716`.
* D. Huybrechts, *Fourier–Mukai Transforms in Algebraic Geometry*, Oxford Univ. Press, 2006,
  DOI `10.1093/acprof:oso/9780199296866.001.0001`.
* A. Neeman, *Triangulated Categories*, Princeton Univ. Press, 2001,
  DOI `10.1515/9781400837212`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Category Limits Preadditive ZeroObject Pretriangulated

universe w v v' u u'

/-! ### 1. Strongly rigid objects, $d$-spherical objects, and Euler pairings -/

section StronglyRigidAndSphericalDefs

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ]

/-- An object `E : D` in a preadditive category with `ℤ`-shift is **strongly rigid** with respect to
a canonical-twist endofunctor `ω : D ⥤ D` if `E ⟶ E⟦1⟧` vanishes (`∀ f : E ⟶ E⟦1⟧, f = 0`) and
`E` is isomorphic to `ω.obj E` (`Nonempty (E ≅ ω.obj E)`). -/
@[expose] def IsStronglyRigid (ω : D ⥤ D) (E : D) : Prop :=
  (∀ f : E ⟶ E⟦(1 : ℤ)⟧, f = 0) ∧ Nonempty (E ≅ ω.obj E)

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsStronglyRigid`. -/
theorem isStronglyRigid_def (ω : D ⥤ D) (E : D) :
    IsStronglyRigid ω E = ((∀ f : E ⟶ E⟦(1 : ℤ)⟧, f = 0) ∧ Nonempty (E ≅ ω.obj E)) := rfl

/-- Equivalence unfolding `PaperLib.CategoryTheory.IsStronglyRigid`. -/
@[grind =] theorem isStronglyRigid_iff (ω : D ⥤ D) (E : D) :
    IsStronglyRigid ω E ↔ (∀ f : E ⟶ E⟦(1 : ℤ)⟧, f = 0) ∧ Nonempty (E ≅ ω.obj E) := Iff.rfl

/-- `Subsingleton` characterization of `PaperLib.CategoryTheory.IsStronglyRigid`. -/
theorem isStronglyRigid_iff_subsingleton (ω : D ⥤ D) (E : D) :
    IsStronglyRigid ω E ↔ Subsingleton (E ⟶ E⟦(1 : ℤ)⟧) ∧ Nonempty (E ≅ ω.obj E) := by
  rw [isStronglyRigid_iff, ← subsingleton_iff_forall_eq 0]

/-- Self-`Ext¹` vanishing of a strongly rigid object. -/
theorem IsStronglyRigid.ext_one_eq_zero {ω : D ⥤ D} {E : D} (hE : IsStronglyRigid ω E)
    (f : E ⟶ E⟦(1 : ℤ)⟧) : f = 0 :=
  hE.1 f

/-- Canonical-twist invariance `Nonempty (E ≅ ω.obj E)` of a strongly rigid object. -/
theorem IsStronglyRigid.nonempty_iso {ω : D ⥤ D} {E : D} (hE : IsStronglyRigid ω E) :
    Nonempty (E ≅ ω.obj E) :=
  hE.2

variable (k : Type w) [Field k] [Linear k D]

/-- An object `E : D` in a `k`-linear category with `ℤ`-shift over a field `k` is **$d$-spherical**
with respect to a canonical-twist endofunctor `ω : D ⥤ D` (`d : ℤ`) if `E ⟶ E` and `E ⟶ E⟦d⟧` are
finite `1`-dimensional `k`-vector spaces, `E ⟶ E⟦i⟧ = 0` for all `i ∉ {0, d}`, and
`Nonempty (E ≅ ω.obj E)`. -/
@[expose] def IsSpherical (d : ℤ) (ω : D ⥤ D) (E : D) : Prop :=
  (Module.Finite k (E ⟶ E) ∧ Module.finrank k (E ⟶ E) = 1) ∧
    (Module.Finite k (E ⟶ E⟦d⟧) ∧ Module.finrank k (E ⟶ E⟦d⟧) = 1) ∧
    (∀ i : ℤ, i ≠ 0 → i ≠ d → ∀ f : E ⟶ E⟦i⟧, f = 0) ∧
    Nonempty (E ≅ ω.obj E)

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsSpherical`. -/
theorem isSpherical_def (d : ℤ) (ω : D ⥤ D) (E : D) :
    IsSpherical k d ω E =
      ((Module.Finite k (E ⟶ E) ∧ Module.finrank k (E ⟶ E) = 1) ∧
        (Module.Finite k (E ⟶ E⟦d⟧) ∧ Module.finrank k (E ⟶ E⟦d⟧) = 1) ∧
        (∀ i : ℤ, i ≠ 0 → i ≠ d → ∀ f : E ⟶ E⟦i⟧, f = 0) ∧
        Nonempty (E ≅ ω.obj E)) := rfl

/-- Equivalence unfolding `PaperLib.CategoryTheory.IsSpherical`. -/
@[grind =] theorem isSpherical_iff (d : ℤ) (ω : D ⥤ D) (E : D) :
    IsSpherical k d ω E ↔
      (Module.Finite k (E ⟶ E) ∧ Module.finrank k (E ⟶ E) = 1) ∧
        (Module.Finite k (E ⟶ E⟦d⟧) ∧ Module.finrank k (E ⟶ E⟦d⟧) = 1) ∧
        (∀ i : ℤ, i ≠ 0 → i ≠ d → ∀ f : E ⟶ E⟦i⟧, f = 0) ∧
        Nonempty (E ≅ ω.obj E) := Iff.rfl

/-- Unguarded `finrank = 1` characterization of `PaperLib.CategoryTheory.IsSpherical` over a
field `k` (since `finrank = 1` forces finite-dimensionality). -/
theorem isSpherical_iff_finrank_eq_one (d : ℤ) (ω : D ⥤ D) (E : D) :
    IsSpherical k d ω E ↔
      Module.finrank k (E ⟶ E) = 1 ∧
        Module.finrank k (E ⟶ E⟦d⟧) = 1 ∧
        (∀ i : ℤ, i ≠ 0 → i ≠ d → ∀ f : E ⟶ E⟦i⟧, f = 0) ∧
        Nonempty (E ≅ ω.obj E) := by
  rw [isSpherical_iff]
  exact and_congr ⟨And.right, fun h ↦ ⟨Module.finite_of_finrank_eq_succ h, h⟩⟩
    (and_congr_left fun _ ↦ ⟨And.right, fun h ↦ ⟨Module.finite_of_finrank_eq_succ h, h⟩⟩)

/-- The alternating shifted-`Hom` Euler pairing
`χ(X, Y) = ∑ᶠ i : ℤ, (-1)^i dim_k Hom_D(X, Y⟦i⟧)` on objects `X, Y : D`.

By Mathlib conventions, `Module.finrank k (X ⟶ Y⟦i⟧)` evaluates to `0` on infinite-dimensional
`Hom` spaces, and `finsum` (`∑ᶠ`) evaluates to `0` when infinitely many terms are nonzero; the
finite-support sum lemma `PaperLib.CategoryTheory.homEulerPairing_eq_sum_of_vanish_outside`
therefore requires `FiniteDimensional k (X ⟶ Y⟦i⟧)` for all `i ∈ s`. -/
@[expose] noncomputable def homEulerPairing (X Y : D) : ℤ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (X ⟶ Y⟦i⟧) : ℤ)

/-- Definitional unfolding of `PaperLib.CategoryTheory.homEulerPairing`. -/
theorem homEulerPairing_def (X Y : D) :
    homEulerPairing k X Y =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (X ⟶ Y⟦i⟧) : ℤ) := rfl

/-- Finite-support sum reduction for `PaperLib.CategoryTheory.homEulerPairing`: if `X ⟶ Y⟦i⟧`
is finite-dimensional for all `i ∈ s` and vanishes outside a finite index set `s : Finset ℤ`, then
`homEulerPairing k X Y` equals the finite sum over `s`. -/
theorem homEulerPairing_eq_sum_of_vanish_outside {X Y : D} (s : Finset ℤ)
    (_hfin : ∀ i ∈ s, FiniteDimensional k (X ⟶ Y⟦i⟧))
    (hs : ∀ i : ℤ, i ∉ s → ∀ f : X ⟶ Y⟦i⟧, f = 0) :
    homEulerPairing k X Y =
      ∑ i ∈ s, (i.negOnePow : ℤ) * (Module.finrank k (X ⟶ Y⟦i⟧) : ℤ) := by
  rw [homEulerPairing_def, finsum_eq_sum_of_support_subset _ (s := s)]
  intro i hi
  by_contra hni
  have hsub : Subsingleton (X ⟶ Y⟦i⟧) := subsingleton_of_forall_eq 0 (hs i hni)
  have h0 : Module.finrank k (X ⟶ Y⟦i⟧) = 0 := Module.finrank_zero_of_subsingleton
  exact hi (by simp [h0])

/-- Isomorphism invariance of `PaperLib.CategoryTheory.homEulerPairing` in both arguments. -/
theorem homEulerPairing_congr
    {X X' Y Y' : D} (eX : X ≅ X') (eY : Y ≅ Y') :
    homEulerPairing k X Y = homEulerPairing k X' Y' := by
  rw [homEulerPairing_def, homEulerPairing_def]
  refine finsum_congr fun i ↦ ?_
  rw [(_root_.CategoryTheory.Linear.homCongr k eX ((shiftFunctor D i).mapIso eY)).finrank_eq]

variable {k}

/-- Every $d$-spherical object with `d ≠ 1` is strongly rigid. -/
theorem IsSpherical.isStronglyRigid {d : ℤ} {ω : D ⥤ D} {E : D}
    (hE : IsSpherical k d ω E) (hd : d ≠ 1) : IsStronglyRigid ω E :=
  ⟨hE.2.2.1 1 one_ne_zero hd.symm, hE.2.2.2⟩

/-- Every $d$-spherical object `E : D` is non-zero (`¬ IsZero E`). -/
theorem IsSpherical.not_isZero {d : ℤ} {ω : D ⥤ D} {E : D} (hE : IsSpherical k d ω E) :
    ¬ IsZero E :=
  not_isZero_of_injective_toSpanSingleton_id
    ((bijective_toSpanSingleton_id_iff_finrank_eq_one k E).mpr hE.1.2).injective

/-- A `0`-spherical object with canonical twist `ω` is `k`-exceptional (`IsExceptional k E`). -/
theorem IsSpherical.isExceptional_zero {ω : D ⥤ D} {E : D} (hE : IsSpherical k 0 ω E) :
    IsExceptional k E :=
  ⟨hE.1, fun ℓ hℓ ↦ hE.2.2.1 ℓ hℓ hℓ⟩

/-- Conversely, any `k`-exceptional object `E : D` satisfying `Nonempty (E ≅ ω.obj E)` is
`0`-spherical. -/
theorem IsExceptional.isSpherical_zero {ω : D ⥤ D} {E : D}
    (hE : IsExceptional k E) (hω : Nonempty (E ≅ ω.obj E)) :
    IsSpherical k 0 ω E := by
  let heq : (E ⟶ E⟦(0 : ℤ)⟧) ≃ₗ[k] (E ⟶ E) :=
    _root_.CategoryTheory.Linear.homCongr k (Iso.refl E) ((shiftFunctorZero D ℤ).app E)
  have hfin : Module.Finite k (E ⟶ E⟦(0 : ℤ)⟧) := by
    have := hE.1.1
    exact Module.Finite.equiv heq.symm
  refine ⟨hE.1, ⟨hfin, heq.finrank_eq.trans hE.1.2⟩, fun i hi0 _ ↦ hE.2 i hi0, hω⟩

/-- **Euler characteristic of a $d$-spherical object**: for `d ≠ 0`, any $d$-spherical object `E`
satisfies `homEulerPairing k E E = 1 + (d.negOnePow : ℤ)`. -/
theorem IsSpherical.homEulerPairing_self {d : ℤ} {ω : D ⥤ D} {E : D}
    (hE : IsSpherical k d ω E) (hd : d ≠ 0) :
    homEulerPairing k E E = 1 + (d.negOnePow : ℤ) := by
  classical
  have hfin0 : FiniteDimensional k (E ⟶ E⟦(0 : ℤ)⟧) := by
    let heq : (E ⟶ E⟦(0 : ℤ)⟧) ≃ₗ[k] (E ⟶ E) :=
      _root_.CategoryTheory.Linear.homCongr k (Iso.refl E) ((shiftFunctorZero D ℤ).app E)
    have := hE.1.1
    exact Module.Finite.equiv heq.symm
  have hfin_s : ∀ i ∈ ({0, d} : Finset ℤ), FiniteDimensional k (E ⟶ E⟦i⟧) := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hfin0
    · exact hE.2.1.1
  rw [homEulerPairing_eq_sum_of_vanish_outside k ({0, d} : Finset ℤ) hfin_s (fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hE.2.2.1 i hi.1 hi.2)]
  rw [Finset.sum_pair hd.symm]
  have heq0 : Module.finrank k (E ⟶ E⟦(0 : ℤ)⟧) = 1 :=
    (_root_.CategoryTheory.Linear.homCongr k
      (Iso.refl E) ((shiftFunctorZero D ℤ).app E)).finrank_eq.trans hE.1.2
  rw [Int.negOnePow_zero, Units.val_one, one_mul, heq0, hE.2.1.2, Nat.cast_one, mul_one]

/-- **Euler characteristic of a $2$-spherical object**: any `2`-spherical object `E` satisfies
`homEulerPairing k E E = 2`. -/
theorem IsSpherical.homEulerPairing_self_two {ω : D ⥤ D} {E : D} (hE : IsSpherical k 2 ω E) :
    homEulerPairing k E E = 2 := by
  rw [hE.homEulerPairing_self (by decide)]
  decide

end StronglyRigidAndSphericalDefs

/-! ### 2. Isomorphism, shift, and triangulated equivalence invariance -/

section Invariance

private lemma hom_shift_congr_zero {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ]
    {X X' Y Y' : D} (eX : X ≅ X') (eY : Y ≅ Y') (n : ℤ) :
    (∀ f : X ⟶ Y⟦n⟧, f = 0) ↔ ∀ g : X' ⟶ Y'⟦n⟧, g = 0 := by
  refine ⟨fun h g ↦ ?_, fun h f ↦ ?_⟩
  · simpa [assoc, ← Functor.map_comp, eY.inv_hom_id] using
      congrArg (fun u ↦ eX.inv ≫ u ≫ eY.hom⟦n⟧') (h (eX.hom ≫ g ≫ eY.inv⟦n⟧'))
  · simpa [assoc, ← Functor.map_comp, eY.hom_inv_id] using
      congrArg (fun u ↦ eX.hom ≫ u ≫ eY.inv⟦n⟧') (h (eX.inv ≫ f ≫ eY.hom⟦n⟧'))

section IsoAndShiftInvariance

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ]

/-- Isomorphism invariance of `PaperLib.CategoryTheory.IsStronglyRigid` in both the twist
endofunctor and the object. -/
theorem isStronglyRigid_congr
    {ω ω' : D ⥤ D} (eω : ω ≅ ω') {E E' : D} (eE : E ≅ E') :
    IsStronglyRigid ω E ↔ IsStronglyRigid ω' E' := by
  rw [isStronglyRigid_iff, isStronglyRigid_iff, hom_shift_congr_zero eE eE 1]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨i⟩ ↦ ⟨eE.symm ≪≫ i ≪≫ ω.mapIso eE ≪≫ eω.app E'⟩,
      fun ⟨j⟩ ↦ ⟨eE ≪≫ j ≪≫ eω.symm.app E' ≪≫ ω.mapIso eE.symm⟩⟩

/-- **Shift invariance of `IsStronglyRigid`**: when `[∀ n : ℤ, (shiftFunctor D n).Additive]` and
`[ω.CommShift ℤ]`, shifting by `m : ℤ` preserves and reflects `IsStronglyRigid ω`. -/
@[simp, grind =] theorem isStronglyRigid_shift_iff [∀ n : ℤ, (shiftFunctor D n).Additive]
    (ω : D ⥤ D) [ω.CommShift ℤ] (E : D) (m : ℤ) :
    IsStronglyRigid ω (E⟦m⟧) ↔ IsStronglyRigid ω E := by
  rw [isStronglyRigid_iff, isStronglyRigid_iff]
  have hExt : (∀ g : E⟦m⟧ ⟶ (E⟦m⟧)⟦(1 : ℤ)⟧, g = 0) ↔ ∀ f : E ⟶ E⟦(1 : ℤ)⟧, f = 0 := by
    let α : (E⟦(1 : ℤ)⟧)⟦m⟧ ≅ (E⟦m⟧)⟦(1 : ℤ)⟧ :=
      ((shiftFunctorAdd' D (1 : ℤ) m (m + 1) (add_comm 1 m)).symm.app E).trans
        ((shiftFunctorAdd D m (1 : ℤ)).app E)
    refine ⟨fun h f ↦ (shiftFunctor D m).map_injective ?_, fun h g ↦ ?_⟩
    · rw [Functor.map_zero]
      have hα := h (f⟦m⟧' ≫ α.hom)
      simpa [assoc] using congrArg (fun u ↦ u ≫ α.inv) hα
    · obtain ⟨f, hf⟩ := (shiftFunctor D m).map_surjective (g ≫ α.inv)
      have hf0 : g ≫ α.inv = 0 := by rw [← hf, h f, Functor.map_zero]
      simpa [assoc] using congrArg (fun u ↦ u ≫ α.hom) hf0
  refine and_congr hExt ⟨fun ⟨i⟩ ↦ ?_, fun ⟨i⟩ ↦ ⟨(shiftFunctor D m).mapIso i ≪≫
      (ω.commShiftIso m).symm.app E⟩⟩
  let j : (shiftFunctor D m).obj E ≅ (shiftFunctor D m).obj (ω.obj E) :=
    i ≪≫ (ω.commShiftIso m).app E
  exact ⟨(shiftFunctor D m).preimageIso j⟩

variable (k : Type w) [Field k] [Linear k D]

/-- Isomorphism invariance of `PaperLib.CategoryTheory.IsSpherical` in both the twist endofunctor
and the object. -/
theorem isSpherical_congr
    {d : ℤ} {ω ω' : D ⥤ D} (eω : ω ≅ ω') {E E' : D} (eE : E ≅ E') :
    IsSpherical k d ω E ↔ IsSpherical k d ω' E' := by
  rw [isSpherical_iff_finrank_eq_one, isSpherical_iff_finrank_eq_one]
  have h0 : Module.finrank k (E ⟶ E) = Module.finrank k (E' ⟶ E') :=
    (Linear.homCongr k eE eE).finrank_eq
  have hd : Module.finrank k (E ⟶ E⟦d⟧) = Module.finrank k (E' ⟶ E'⟦d⟧) :=
    (Linear.homCongr k eE ((shiftFunctor D d).mapIso eE)).finrank_eq
  rw [h0, hd]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall_congr' fun i ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      hom_shift_congr_zero eE eE i)
    ⟨fun ⟨i⟩ ↦ ⟨eE.symm ≪≫ i ≪≫ ω.mapIso eE ≪≫ eω.app E'⟩,
      fun ⟨j⟩ ↦ ⟨eE ≪≫ j ≪≫ eω.symm.app E' ≪≫ ω.mapIso eE.symm⟩⟩

/-- **Shift invariance of `IsSpherical`**: when `[∀ n : ℤ, (shiftFunctor D n).Linear k]` and
`[ω.CommShift ℤ]`, shifting by `m : ℤ` preserves and reflects `IsSpherical k d ω`. -/
@[simp, grind =] theorem isSpherical_shift_iff [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Linear k]
    (d : ℤ) (ω : D ⥤ D) [ω.CommShift ℤ] (E : D) (m : ℤ) :
    IsSpherical k d ω (E⟦m⟧) ↔ IsSpherical k d ω E := by
  let shiftHomEquiv : ∀ i : ℤ, (E⟦m⟧ ⟶ (E⟦m⟧)⟦i⟧) ≃ₗ[k] (E ⟶ E⟦i⟧) := fun i ↦
    let α : (E⟦i⟧)⟦m⟧ ≅ (E⟦m⟧)⟦i⟧ :=
      ((shiftFunctorAdd' D i m (m + i) (add_comm i m)).symm.app E).trans
        ((shiftFunctorAdd D m i).app E)
    (Linear.homCongr k (Iso.refl (E⟦m⟧)) α.symm).trans
      ((shiftFunctor D m).homLinearEquiv k E (E⟦i⟧)).symm
  rw [isSpherical_iff_finrank_eq_one, isSpherical_iff_finrank_eq_one,
    ((shiftFunctor D m).homLinearEquiv k E E).symm.finrank_eq, (shiftHomEquiv d).finrank_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall_congr' fun i ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_) ?_
  · rw [← subsingleton_iff_forall_eq 0, ← subsingleton_iff_forall_eq 0]
    exact (shiftHomEquiv i).toEquiv.subsingleton_congr
  · refine ⟨fun ⟨i⟩ ↦ ⟨(shiftFunctor D m).preimageIso (i ≪≫ (ω.commShiftIso m).app E)⟩,
      fun ⟨i⟩ ↦ ⟨(shiftFunctor D m).mapIso i ≪≫ (ω.commShiftIso m).symm.app E⟩⟩

end IsoAndShiftInvariance

section EquivalenceInvariance

variable {D₁ : Type u} [Category.{v} D₁] [Preadditive D₁] [HasShift D₁ ℤ]
  {D₂ : Type u'} [Category.{v'} D₂] [Preadditive D₂] [HasShift D₂ ℤ]

/-- Transport of `IsStronglyRigid` across a shift-commuting equivalence `Φ : D₁ ≌ D₂` intertwining
twist endofunctors `ω₁` and `ω₂` via `eω : Φ.functor ⋙ ω₂ ≅ ω₁ ⋙ Φ.functor`. -/
theorem isStronglyRigid_functor_obj_iff
    (Φ : D₁ ≌ D₂) [Φ.functor.Additive] [Φ.functor.CommShift ℤ]
    {ω₁ : D₁ ⥤ D₁} {ω₂ : D₂ ⥤ D₂} (eω : Φ.functor ⋙ ω₂ ≅ ω₁ ⋙ Φ.functor) (E : D₁) :
    IsStronglyRigid ω₂ (Φ.functor.obj E) ↔ IsStronglyRigid ω₁ E := by
  rw [isStronglyRigid_iff, isStronglyRigid_iff]
  have hExt : (∀ g : Φ.functor.obj E ⟶ (Φ.functor.obj E)⟦(1 : ℤ)⟧, g = 0) ↔
      ∀ f : E ⟶ E⟦(1 : ℤ)⟧, f = 0 := by
    let α : Φ.functor.obj (E⟦(1 : ℤ)⟧) ≅ (Φ.functor.obj E)⟦(1 : ℤ)⟧ :=
      (Φ.functor.commShiftIso (1 : ℤ)).app E
    refine ⟨fun h f ↦ Φ.functor.map_injective ?_, fun h g ↦ ?_⟩
    · rw [Functor.map_zero]
      have hα := h (Φ.functor.map f ≫ α.hom)
      simpa [assoc] using congrArg (fun u ↦ u ≫ α.inv) hα
    · obtain ⟨f, hf⟩ := Φ.functor.map_surjective (g ≫ α.inv)
      have hf0 : g ≫ α.inv = 0 := by rw [← hf, h f, Functor.map_zero]
      simpa [assoc] using congrArg (fun u ↦ u ≫ α.hom) hf0
  refine and_congr hExt ⟨fun ⟨i⟩ ↦ ⟨Φ.functor.preimageIso (i ≪≫ eω.app E)⟩,
    fun ⟨i⟩ ↦ ⟨Φ.functor.mapIso i ≪≫ eω.symm.app E⟩⟩

/-- Transport of `IsSpherical` across a `k`-linear shift-commuting equivalence `Φ : D₁ ≌ D₂`
intertwining twist endofunctors `ω₁` and `ω₂` via `eω : Φ.functor ⋙ ω₂ ≅ ω₁ ⋙ Φ.functor`. -/
theorem isSpherical_functor_obj_iff (k : Type w) [Field k] [Linear k D₁] [Linear k D₂]
    (Φ : D₁ ≌ D₂) [Φ.functor.Additive] [Φ.functor.Linear k] [Φ.functor.CommShift ℤ]
    (d : ℤ) {ω₁ : D₁ ⥤ D₁} {ω₂ : D₂ ⥤ D₂} (eω : Φ.functor ⋙ ω₂ ≅ ω₁ ⋙ Φ.functor) (E : D₁) :
    IsSpherical k d ω₂ (Φ.functor.obj E) ↔ IsSpherical k d ω₁ E := by
  let mapShiftEquiv : ∀ i : ℤ,
      (Φ.functor.obj E ⟶ (Φ.functor.obj E)⟦i⟧) ≃ₗ[k] (E ⟶ E⟦i⟧) := fun i ↦
    (Linear.homCongr k (Iso.refl (Φ.functor.obj E))
      ((Φ.functor.commShiftIso i).symm.app E)).trans
      (Φ.functor.homLinearEquiv k E (E⟦i⟧)).symm
  rw [isSpherical_iff_finrank_eq_one, isSpherical_iff_finrank_eq_one,
    (Φ.functor.homLinearEquiv k E E).symm.finrank_eq, (mapShiftEquiv d).finrank_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall_congr' fun i ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_)
    ⟨fun ⟨i⟩ ↦ ⟨Φ.functor.preimageIso (i ≪≫ eω.app E)⟩,
      fun ⟨i⟩ ↦ ⟨Φ.functor.mapIso i ≪≫ eω.symm.app E⟩⟩
  rw [← subsingleton_iff_forall_eq 0, ← subsingleton_iff_forall_eq 0]
  exact (mapShiftEquiv i).toEquiv.subsingleton_congr

end EquivalenceInvariance

end Invariance

/-! ### 3. Mukai's Lemma with involutive canonical twist -/

section MukaiLemma

section MukaiPartA

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Morphism lifting across two distinguished triangles `T₁ = (A₁ ⟶ E₁ ⟶ B₁ ⟶ A₁⟦1⟧)` and
`T₂ = (A₂ ⟶ E₂ ⟶ B₂ ⟶ A₂⟦1⟧)` when `Hom(A₁, B₂) = 0`: any `u : E₁ ⟶ E₂` extends to a morphism
of triangles `T₁ ⟶ T₂` with middle component `u`. -/
private lemma exists_triangleMorphism_of_hom_eq_zero {T₁ T₂ : Triangle D}
    (hT₁ : T₁ ∈ distTriang D) (hT₂ : T₂ ∈ distTriang D)
    (hAB : ∀ φ : T₁.obj₁ ⟶ T₂.obj₃, φ = 0) (u : T₁.obj₂ ⟶ T₂.obj₂) :
    ∃ Φ : T₁ ⟶ T₂, Φ.hom₂ = u := by
  have hcomp : (T₁.mor₁ ≫ u) ≫ T₂.mor₂ = 0 := by rw [assoc, hAB (T₁.mor₁ ≫ u ≫ T₂.mor₂)]
  obtain ⟨f₁, hf₁⟩ := T₂.coyoneda_exact₂ hT₂ (T₁.mor₁ ≫ u) hcomp
  obtain ⟨f₂, hf₂, hf₃⟩ := complete_distinguished_triangle_morphism T₁ T₂ hT₁ hT₂ f₁ u hf₁
  exact ⟨{ hom₁ := f₁, hom₂ := u, hom₃ := f₂, comm₁ := hf₁, comm₂ := hf₂, comm₃ := hf₃ }, rfl⟩

/-- Endomorphism rigidity on outer vertices of a distinguished triangle `T`: if
`Hom(T.obj₁, T.obj₃⟦-1⟧) = 0`, any triangle endomorphism `Ψ : T ⟶ T` with `Ψ.hom₂ = 𝟙 T.obj₂`
has `Ψ.hom₁ = 𝟙 T.obj₁` and `Ψ.hom₃ = 𝟙 T.obj₃`. -/
private lemma triangleEnd_eq_id_of_hom_shift_neg_one_eq_zero {T : Triangle D}
    (hT : T ∈ distTriang D) (hAB_neg : ∀ φ : T.obj₁ ⟶ T.obj₃⟦(-1 : ℤ)⟧, φ = 0)
    (Ψ : T ⟶ T) (hΨ₂ : Ψ.hom₂ = 𝟙 T.obj₂) :
    Ψ.hom₁ = 𝟙 T.obj₁ ∧ Ψ.hom₃ = 𝟙 T.obj₃ := by
  have hd₁ : (Ψ.hom₁ - 𝟙 T.obj₁) ≫ T.mor₁ = 0 := by
    rw [sub_comp, id_comp, ← Ψ.comm₁, hΨ₂, comp_id, sub_self]
  obtain ⟨k, hk⟩ := T.invRotate.coyoneda_exact₂ (inv_rot_of_distTriang T hT)
    (Ψ.hom₁ - 𝟙 T.obj₁) hd₁
  have hk0 : k = (0 : T.obj₁ ⟶ T.invRotate.obj₁) := hAB_neg k
  have h₁ : Ψ.hom₁ = 𝟙 T.obj₁ := sub_eq_zero.mp (hk.trans (by rw [hk0]; exact zero_comp))
  have hd₃ : T.mor₂ ≫ (Ψ.hom₃ - 𝟙 T.obj₃) = 0 := by
    rw [comp_sub, comp_id, Ψ.comm₂, hΨ₂, id_comp, sub_self]
  obtain ⟨ℓ, hℓ⟩ := T.yoneda_exact₃ hT (Ψ.hom₃ - 𝟙 T.obj₃) hd₃
  have hℓ_shift : ℓ⟦(-1 : ℤ)⟧' = 0 := by
    let ε := (shiftFunctorCompIsoId D (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)).app T.obj₁
    have hZ := hAB_neg (ε.inv ≫ ℓ⟦(-1 : ℤ)⟧')
    have hZ' := congrArg (fun w ↦ ε.hom ≫ w) hZ
    rwa [← assoc, ε.hom_inv_id, id_comp, comp_zero] at hZ'
  have hℓ0 : ℓ = 0 :=
    (shiftFunctor D (-1 : ℤ)).map_injective (by rw [Functor.map_zero, hℓ_shift])
  have h₃ : Ψ.hom₃ = 𝟙 T.obj₃ := sub_eq_zero.mp (by rw [hℓ, hℓ0, comp_zero])
  exact ⟨h₁, h₃⟩

/-- **Mukai's Lemma, Part A ($\omega$-invariance of outer vertices)**: let `ω : D ⥤ D` be a
shift-commuting triangulated endofunctor with `eω : ω ⋙ ω ≅ 𝟭 D` (so `ω` is an involution up to
natural isomorphism). For any distinguished triangle `T : Triangle D` (`A ⟶ E ⟶ B ⟶ A⟦1⟧`) with
- `∀ f : T.obj₁ ⟶ T.obj₃⟦-1⟧, f = 0` (`Hom^{-1}(A, B) = 0`),
- `∀ f : T.obj₁ ⟶ ω.obj T.obj₃, f = 0` (`Hom^0(A, ω B) = 0`),
- `Nonempty (T.obj₂ ≅ ω.obj T.obj₂)`,
both outer vertices are `ω`-invariant: `Nonempty (T.obj₁ ≅ ω.obj T.obj₁)` and
`Nonempty (T.obj₃ ≅ ω.obj T.obj₃)`. -/
theorem mukai_omega_invariant_of_distTriang (ω : D ⥤ D) [ω.CommShift ℤ] [ω.IsTriangulated]
    (eω : ω ⋙ ω ≅ 𝟭 D) {T : Triangle D} (hT : T ∈ distTriang D)
    (hAB_neg : ∀ f : T.obj₁ ⟶ T.obj₃⟦(-1 : ℤ)⟧, f = 0)
    (hAωB₀ : ∀ f : T.obj₁ ⟶ ω.obj T.obj₃, f = 0)
    (hE : Nonempty (T.obj₂ ≅ ω.obj T.obj₂)) :
    Nonempty (T.obj₁ ≅ ω.obj T.obj₁) ∧ Nonempty (T.obj₃ ≅ ω.obj T.obj₃) := by
  obtain ⟨fE⟩ := hE
  have hCompFaith : (ω ⋙ ω).Faithful := Functor.Faithful.of_iso eω.symm
  have hCompFull : (ω ⋙ ω).Full := Functor.Full.of_iso eω.symm
  have hFaith : ω.Faithful := Functor.Faithful.of_comp ω ω
  have hFull : ω.Full := Functor.Full.of_comp_faithful ω ω
  let Tω : Triangle D := ω.mapTriangle.obj T
  have hTω : Tω ∈ distTriang D := ω.map_distinguished T hT
  have hωAB₀ : ∀ φ : ω.obj T.obj₁ ⟶ T.obj₃, φ = 0 := fun φ ↦ by
    obtain ⟨ψ, hψ⟩ := ω.map_surjective (φ ≫ (eω.inv.app T.obj₃ : T.obj₃ ⟶ ω.obj (ω.obj T.obj₃)))
    have hψ0 : φ ≫ (eω.inv.app T.obj₃ : T.obj₃ ⟶ ω.obj (ω.obj T.obj₃)) = 0 := by
      rw [← hψ, hAωB₀ ψ, Functor.map_zero]
    have hz := congrArg (fun u ↦ u ≫ (eω.hom.app T.obj₃ : ω.obj (ω.obj T.obj₃) ⟶ T.obj₃)) hψ0
    have hid : φ ≫ (eω.inv.app T.obj₃ : T.obj₃ ⟶ _) ≫ eω.hom.app T.obj₃ = φ := by
      rw [eω.inv_hom_id_app]; exact comp_id φ
    rw [assoc, hid, zero_comp] at hz
    exact hz
  have hωAωB_neg : ∀ φ : ω.obj T.obj₁ ⟶ (ω.obj T.obj₃)⟦(-1 : ℤ)⟧, φ = 0 := fun φ ↦ by
    let β : ω.obj (T.obj₃⟦(-1 : ℤ)⟧) ≅ (ω.obj T.obj₃)⟦(-1 : ℤ)⟧ :=
      (ω.commShiftIso (-1 : ℤ)).app T.obj₃
    obtain ⟨ψ, hψ⟩ := ω.map_surjective (φ ≫ β.inv)
    have hψ0 : φ ≫ β.inv = 0 := by rw [← hψ, hAB_neg ψ, Functor.map_zero]
    have hψ' := congrArg (fun u ↦ u ≫ β.hom) hψ0
    rwa [assoc, β.inv_hom_id, comp_id, zero_comp] at hψ'
  obtain ⟨Φ, hΦ₂⟩ := exists_triangleMorphism_of_hom_eq_zero hT hTω hAωB₀ fE.hom
  obtain ⟨Γ, hΓ₂⟩ := exists_triangleMorphism_of_hom_eq_zero hTω hT hωAB₀ fE.inv
  have hΦΓ : (Φ ≫ Γ).hom₁ = 𝟙 T.obj₁ ∧ (Φ ≫ Γ).hom₃ = 𝟙 T.obj₃ :=
    triangleEnd_eq_id_of_hom_shift_neg_one_eq_zero hT hAB_neg (Φ ≫ Γ)
      (by change Φ.hom₂ ≫ Γ.hom₂ = 𝟙 T.obj₂; rw [hΦ₂, hΓ₂, fE.hom_inv_id])
  have hΓΦ : (Γ ≫ Φ).hom₁ = 𝟙 Tω.obj₁ ∧ (Γ ≫ Φ).hom₃ = 𝟙 Tω.obj₃ :=
    triangleEnd_eq_id_of_hom_shift_neg_one_eq_zero hTω hωAωB_neg (Γ ≫ Φ)
      (by change Γ.hom₂ ≫ Φ.hom₂ = 𝟙 (ω.obj T.obj₂); rw [hΓ₂, hΦ₂, fE.inv_hom_id])
  exact ⟨⟨{ hom := Φ.hom₁, inv := Γ.hom₁, hom_inv_id := hΦΓ.1, inv_hom_id := hΓΦ.1 }⟩,
    ⟨{ hom := Φ.hom₃, inv := Γ.hom₃, hom_inv_id := hΦΓ.2, inv_hom_id := hΓΦ.2 }⟩⟩

/-- Unbundled `Triangle.mk` form of
`PaperLib.CategoryTheory.mukai_omega_invariant_of_distTriang`. -/
theorem mukai_omega_invariant_mk (ω : D ⥤ D) [ω.CommShift ℤ] [ω.IsTriangulated]
    (eω : ω ⋙ ω ≅ 𝟭 D) {A E B : D} {u : A ⟶ E} {v : E ⟶ B} {w : B ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u v w ∈ distTriang D)
    (hAB_neg : ∀ f : A ⟶ B⟦(-1 : ℤ)⟧, f = 0)
    (hAωB₀ : ∀ f : A ⟶ ω.obj B, f = 0)
    (hE : Nonempty (E ≅ ω.obj E)) :
    Nonempty (A ≅ ω.obj A) ∧ Nonempty (B ≅ ω.obj B) :=
  mukai_omega_invariant_of_distTriang ω eω hT hAB_neg hAωB₀ hE

end MukaiPartA

section MukaiPartB

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [Linear k D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Mukai's Lemma, Part B (exact-triangle $\mathrm{Ext}^1$ dimension inequality)**: let `D` be a
`k`-linear pretriangulated category over a field `k` equipped with a Serre functor
`S : SerreFunctor k D` and an isomorphism `eS : S.functor ≅ ω ⋙ shiftFunctor D 2` for an
endofunctor `ω : D ⥤ D` (`S` is `2`-dimensional with canonical twist `ω`). For any distinguished
triangle `T : Triangle D` (`A ⟶ E ⟶ B ⟶ A⟦1⟧`) satisfying:
- `∀ f : T.obj₁ ⟶ T.obj₃, f = 0`,
- `∀ f : T.obj₁ ⟶ ω.obj T.obj₃, f = 0`,
one has the unconditional `Ext¹` bound
`Module.finrank k (T.obj₁ ⟶ T.obj₁⟦1⟧) + Module.finrank k (T.obj₃ ⟶ T.obj₃⟦1⟧) ≤
  Module.finrank k (T.obj₂ ⟶ T.obj₂⟦1⟧)`. -/
theorem mukai_finrank_ext_one_le_of_distTriang (S : SerreFunctor k D) {ω : D ⥤ D}
    (eS : S.functor ≅ ω ⋙ shiftFunctor D (2 : ℤ)) {T : Triangle D} (hT : T ∈ distTriang D)
    (hAB₀ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0)
    (hAωB₀ : ∀ f : T.obj₁ ⟶ ω.obj T.obj₃, f = 0) :
    Module.finrank k (T.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) +
      Module.finrank k (T.obj₃ ⟶ T.obj₃⟦(1 : ℤ)⟧) ≤
        Module.finrank k (T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧) := by
  have _ : FiniteDimensional k (T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧) :=
    S.finiteDimensional_hom T.obj₂ (T.obj₂⟦(1 : ℤ)⟧)
  have _ : FiniteDimensional k (T.obj₃ ⟶ T.obj₂⟦(1 : ℤ)⟧) :=
    S.finiteDimensional_hom T.obj₃ (T.obj₂⟦(1 : ℤ)⟧)
  have _ : FiniteDimensional k (T.obj₃ ⟶ T.obj₃⟦(1 : ℤ)⟧) :=
    S.finiteDimensional_hom T.obj₃ (T.obj₃⟦(1 : ℤ)⟧)
  have _ : FiniteDimensional k (T.obj₁ ⟶ T.obj₂⟦(1 : ℤ)⟧) :=
    S.finiteDimensional_hom T.obj₁ (T.obj₂⟦(1 : ℤ)⟧)
  have _ : FiniteDimensional k (T.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) :=
    S.finiteDimensional_hom T.obj₁ (T.obj₁⟦(1 : ℤ)⟧)
  have hBA₂ : ∀ g : T.obj₃ ⟶ T.obj₁⟦(2 : ℤ)⟧, g = 0 := by
    have hA₂SB : ∀ f : T.obj₁⟦(2 : ℤ)⟧ ⟶ S.functor.obj T.obj₃, f = 0 := fun f ↦ by
      have hf' : f ≫ eS.hom.app T.obj₃ = 0 := by
        obtain ⟨f₀, hf₀⟩ := (shiftFunctor D (2 : ℤ)).map_surjective (f ≫ eS.hom.app T.obj₃)
        rw [← hf₀, hAωB₀ f₀, Functor.map_zero]
      have hz := congrArg (fun u ↦ u ≫ eS.inv.app T.obj₃) hf'
      rwa [assoc, eS.hom_inv_id_app, comp_id, zero_comp] at hz
    exact (S.hom_eq_zero_iff T.obj₃ (T.obj₁⟦(2 : ℤ)⟧)).mpr hA₂SB
  let jB : (T.obj₃ ⟶ T.obj₂⟦(1 : ℤ)⟧) →ₗ[k] (T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧) :=
    Linear.leftComp k (T.obj₂⟦(1 : ℤ)⟧) T.mor₂
  let rA : (T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧) →ₗ[k] (T.obj₁ ⟶ T.obj₂⟦(1 : ℤ)⟧) :=
    Linear.leftComp k (T.obj₂⟦(1 : ℤ)⟧) T.mor₁
  let pB : (T.obj₃ ⟶ T.obj₂⟦(1 : ℤ)⟧) →ₗ[k] (T.obj₃ ⟶ T.obj₃⟦(1 : ℤ)⟧) :=
    Linear.rightComp k T.obj₃ (T.mor₂⟦(1 : ℤ)⟧')
  let iA : (T.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) →ₗ[k] (T.obj₁ ⟶ T.obj₂⟦(1 : ℤ)⟧) :=
    Linear.rightComp k T.obj₁ (T.mor₁⟦(1 : ℤ)⟧')
  have h_exact : LinearMap.range jB = LinearMap.ker rA := by
    ext φ
    refine ⟨?_, fun hφ ↦ ?_⟩
    · rintro ⟨ψ, rfl⟩
      change T.mor₁ ≫ T.mor₂ ≫ ψ = 0
      rw [← assoc, comp_distTriang_mor_zero₁₂ T hT, zero_comp]
    · obtain ⟨ψ, hψ⟩ := T.yoneda_exact₂ hT φ hφ
      exact ⟨ψ, hψ.symm⟩
  -- 1. `pB` is surjective because `Hom(B, A⟦2⟧) = 0` in `T⟦1⟧`:
  have hpB_surj : Function.Surjective pB := fun β ↦ by
    have hT₁ : (Triangle.shiftFunctor D (1 : ℤ)).obj T ∈ distTriang D :=
      Triangle.shift_distinguished T hT 1
    have hzero : β ≫ ((Triangle.shiftFunctor D (1 : ℤ)).obj T).mor₃ = 0 := by
      let γ : (T.obj₁⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ T.obj₁⟦(2 : ℤ)⟧ :=
        (shiftFunctorAdd' D (1 : ℤ) (1 : ℤ) (2 : ℤ) (by decide)).symm.app T.obj₁
      have hz := hBA₂ (β ≫ T.mor₃⟦(1 : ℤ)⟧' ≫ γ.hom)
      have hz' := congrArg (fun u ↦ u ≫ γ.inv) hz
      rw [assoc, assoc, γ.hom_inv_id, comp_id, zero_comp] at hz'
      change (β : T.obj₃ ⟶ T.obj₃⟦(1 : ℤ)⟧) ≫ ((1 : ℤ).negOnePow •
        (T.mor₃⟦(1 : ℤ)⟧' ≫ (shiftFunctorComm D (1 : ℤ) (1 : ℤ)).hom.app T.obj₁)) =
          (0 : T.obj₃ ⟶ (T.obj₁⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧)
      rw [Linear.comp_units_smul, ← assoc, hz', zero_comp, smul_zero]
    obtain ⟨ψ, hψ⟩ := ((Triangle.shiftFunctor D (1 : ℤ)).obj T).coyoneda_exact₃ hT₁ β hzero
    dsimp [Triangle.shiftFunctor] at ψ hψ
    refine ⟨-ψ, ?_⟩
    have hψ' : ψ ≫ ((1 : ℤ).negOnePow • T.mor₂⟦(1 : ℤ)⟧') = β := hψ.symm
    rw [Int.negOnePow_one, Units.neg_smul, one_smul, comp_neg] at hψ'
    change (-ψ) ≫ T.mor₂⟦(1 : ℤ)⟧' = β
    rwa [neg_comp]
  -- 2. `ker jB ≤ ker pB` because `Hom(A⟦1⟧, B⟦1⟧) ≅ Hom(A, B) = 0`:
  have hker_le : LinearMap.ker jB ≤ LinearMap.ker pB := fun ψ hψ ↦ by
    change T.mor₂ ≫ ψ = 0 at hψ
    obtain ⟨ξ, hξ⟩ := T.yoneda_exact₃ hT ψ hψ
    change ψ ≫ T.mor₂⟦(1 : ℤ)⟧' = 0
    have hξ₂ : ξ ≫ T.mor₂⟦(1 : ℤ)⟧' = 0 := by
      obtain ⟨g₀, hg₀⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (ξ ≫ T.mor₂⟦(1 : ℤ)⟧')
      rw [← hg₀, hAB₀ g₀, Functor.map_zero]
    rw [hξ, assoc, hξ₂, comp_zero]
  have hB_le : Module.finrank k (T.obj₃ ⟶ T.obj₃⟦(1 : ℤ)⟧) ≤
      Module.finrank k (LinearMap.range jB) := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker jB
    have h₂ := LinearMap.finrank_range_add_finrank_ker pB
    rw [LinearMap.range_eq_top.mpr hpB_surj, finrank_top] at h₂
    have h₃ : Module.finrank k (LinearMap.ker jB) ≤ Module.finrank k (LinearMap.ker pB) :=
      Submodule.finrank_mono hker_le
    omega
  -- 3. `iA` is injective because `Hom(A, B) = 0`:
  have hiA_inj : Function.Injective iA := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα
    have hT₁ : (Triangle.shiftFunctor D (1 : ℤ)).obj T ∈ distTriang D :=
      Triangle.shift_distinguished T hT 1
    have hα' : α ≫ ((Triangle.shiftFunctor D (1 : ℤ)).obj T).mor₁ = 0 := by
      change (α : T.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) ≫ ((1 : ℤ).negOnePow • T.mor₁⟦(1 : ℤ)⟧') =
        (0 : T.obj₁ ⟶ T.obj₂⟦(1 : ℤ)⟧)
      change α ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 at hα
      rw [Linear.comp_units_smul, hα, smul_zero]
    obtain ⟨ξ, hξ⟩ :=
      ((Triangle.shiftFunctor D (1 : ℤ)).obj T).invRotate.coyoneda_exact₂
        (inv_rot_of_distTriang _ hT₁) α hα'
    dsimp [Triangle.shiftFunctor, Triangle.invRotate] at ξ hξ
    have hξ0 : ξ = 0 := by
      let δ : (T.obj₃⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ T.obj₃ :=
        (shiftFunctorCompIsoId D (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)).app T.obj₃
      rw [← cancel_mono δ.hom, zero_comp]
      exact hAB₀ (ξ ≫ δ.hom)
    rw [hξ, hξ0, zero_comp]
  -- 4. `range iA ≤ range rA` because `Hom(B⟦-1⟧, A⟦1⟧) ≅ Hom(B, A⟦2⟧) = 0`:
  have hrange_le : LinearMap.range iA ≤ LinearMap.range rA := by
    rintro _ ⟨α, rfl⟩
    change ∃ ψ : T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧, T.mor₁ ≫ ψ = α ≫ T.mor₁⟦(1 : ℤ)⟧'
    have hB_neg_A₁ : ∀ g : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁⟦(1 : ℤ)⟧, g = 0 := fun g ↦ by
      let εB : (T.obj₃⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ T.obj₃ :=
        (shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (neg_add_cancel 1)).app T.obj₃
      let εA : (T.obj₁⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ T.obj₁⟦(2 : ℤ)⟧ :=
        (shiftFunctorAdd' D (1 : ℤ) (1 : ℤ) (2 : ℤ) (by decide)).symm.app T.obj₁
      have hg1 : g⟦(1 : ℤ)⟧' = 0 := by
        rw [← cancel_epi εB.inv, ← cancel_mono εA.hom, comp_zero, zero_comp, assoc]
        exact hBA₂ (εB.inv ≫ g⟦(1 : ℤ)⟧' ≫ εA.hom)
      exact (shiftFunctor D (1 : ℤ)).map_injective (by rw [Functor.map_zero, hg1])
    have hobstr : T.invRotate.mor₁ ≫ (α ≫ T.mor₁⟦(1 : ℤ)⟧') = 0 := by
      let m₁ : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ :=
        -T.mor₃⟦(-1 : ℤ)⟧' ≫ (shiftEquiv D (1 : ℤ)).unitIso.inv.app T.obj₁
      change m₁ ≫ (α ≫ T.mor₁⟦(1 : ℤ)⟧') = (0 : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₂⟦(1 : ℤ)⟧)
      rw [← assoc, hB_neg_A₁ (m₁ ≫ α), zero_comp]
    obtain ⟨ψ, hψ⟩ := T.invRotate.yoneda_exact₂ (inv_rot_of_distTriang T hT)
      (α ≫ T.mor₁⟦(1 : ℤ)⟧') hobstr
    exact ⟨ψ, hψ.symm⟩
  have hA_le : Module.finrank k (T.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) ≤
      Module.finrank k (LinearMap.range rA) := by
    rw [← LinearMap.finrank_range_of_inj hiA_inj]
    exact Submodule.finrank_mono hrange_le
  have h_rk := LinearMap.finrank_range_add_finrank_ker rA
  rw [← h_exact] at h_rk
  omega

/-- Unbundled `Triangle.mk` form of
`PaperLib.CategoryTheory.mukai_finrank_ext_one_le_of_distTriang`. -/
theorem mukai_finrank_ext_one_le_mk (S : SerreFunctor k D) {ω : D ⥤ D}
    (eS : S.functor ≅ ω ⋙ shiftFunctor D (2 : ℤ))
    {A E B : D} {u : A ⟶ E} {v : E ⟶ B} {w : B ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u v w ∈ distTriang D)
    (hAB₀ : ∀ f : A ⟶ B, f = 0)
    (hAωB₀ : ∀ f : A ⟶ ω.obj B, f = 0) :
    Module.finrank k (A ⟶ A⟦(1 : ℤ)⟧) + Module.finrank k (B ⟶ B⟦(1 : ℤ)⟧) ≤
      Module.finrank k (E ⟶ E⟦(1 : ℤ)⟧) :=
  mukai_finrank_ext_one_le_of_distTriang S eS hT hAB₀ hAωB₀

/-- **Strong-rigidity inheritance corollary of Mukai's Lemma**: let `S : SerreFunctor k D` satisfy
`eS : S.functor ≅ ω ⋙ shiftFunctor D 2` for a shift-commuting triangulated endofunctor `ω : D ⥤ D`
with `eω : ω ⋙ ω ≅ 𝟭 D`. For any distinguished triangle `T : Triangle D` (`A ⟶ E ⟶ B ⟶ A⟦1⟧`) with
`Hom^{0,-1}(A, B) = 0`, `Hom^0(A, ω B) = 0`, and `IsStronglyRigid ω E`, both `A` and `B` are
strongly rigid (`IsStronglyRigid ω A ∧ IsStronglyRigid ω B`). -/
theorem mukai_isStronglyRigid_of_distTriang (S : SerreFunctor k D) (ω : D ⥤ D)
    [ω.CommShift ℤ] [ω.IsTriangulated] (eω : ω ⋙ ω ≅ 𝟭 D)
    (eS : S.functor ≅ ω ⋙ shiftFunctor D (2 : ℤ)) {T : Triangle D} (hT : T ∈ distTriang D)
    (hAB₀ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0)
    (hAB_neg : ∀ f : T.obj₁ ⟶ T.obj₃⟦(-1 : ℤ)⟧, f = 0)
    (hAωB₀ : ∀ f : T.obj₁ ⟶ ω.obj T.obj₃, f = 0)
    (hE : IsStronglyRigid ω T.obj₂) :
    IsStronglyRigid ω T.obj₁ ∧ IsStronglyRigid ω T.obj₃ := by
  obtain ⟨hωA, hωB⟩ := mukai_omega_invariant_of_distTriang ω eω hT hAB_neg hAωB₀ hE.2
  have hle := mukai_finrank_ext_one_le_of_distTriang S eS hT hAB₀ hAωB₀
  have hsubE : Subsingleton (T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧) := subsingleton_of_forall_eq 0 hE.1
  have hE0 : Module.finrank k (T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hE0] at hle
  have hA0 : Module.finrank k (T.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) = 0 := by omega
  have hB0 : Module.finrank k (T.obj₃ ⟶ T.obj₃⟦(1 : ℤ)⟧) = 0 := by omega
  have _ : FiniteDimensional k (T.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) :=
    S.finiteDimensional_hom T.obj₁ (T.obj₁⟦(1 : ℤ)⟧)
  have _ : FiniteDimensional k (T.obj₃ ⟶ T.obj₃⟦(1 : ℤ)⟧) :=
    S.finiteDimensional_hom T.obj₃ (T.obj₃⟦(1 : ℤ)⟧)
  have hsubA : Subsingleton (T.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) :=
    (Module.finrank_eq_zero_iff_of_free k _).mp hA0
  have hsubB : Subsingleton (T.obj₃ ⟶ T.obj₃⟦(1 : ℤ)⟧) :=
    (Module.finrank_eq_zero_iff_of_free k _).mp hB0
  exact ⟨⟨fun f ↦ hsubA.elim f 0, hωA⟩, ⟨fun f ↦ hsubB.elim f 0, hωB⟩⟩

/-- Unbundled `Triangle.mk` form of
`PaperLib.CategoryTheory.mukai_isStronglyRigid_of_distTriang`. -/
theorem mukai_isStronglyRigid_mk (S : SerreFunctor k D) (ω : D ⥤ D)
    [ω.CommShift ℤ] [ω.IsTriangulated] (eω : ω ⋙ ω ≅ 𝟭 D)
    (eS : S.functor ≅ ω ⋙ shiftFunctor D (2 : ℤ))
    {A E B : D} {u : A ⟶ E} {v : E ⟶ B} {w : B ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u v w ∈ distTriang D)
    (hAB₀ : ∀ f : A ⟶ B, f = 0) (hAB_neg : ∀ f : A ⟶ B⟦(-1 : ℤ)⟧, f = 0)
    (hAωB₀ : ∀ f : A ⟶ ω.obj B, f = 0)
    (hE : IsStronglyRigid ω E) :
    IsStronglyRigid ω A ∧ IsStronglyRigid ω B :=
  mukai_isStronglyRigid_of_distTriang S ω eω eS hT hAB₀ hAB_neg hAωB₀ hE

end MukaiPartB

end MukaiLemma

end PaperLib.CategoryTheory
