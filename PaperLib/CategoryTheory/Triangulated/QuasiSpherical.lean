/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.Linear.Adjunction
public import PaperLib.CategoryTheory.Triangulated.Spherical
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Adjoint Pushforward/Pullback Decompositions and Quasi-Spherical Objects

Let `πStar : DY ⥤ DX` and `πLower : DX ⥤ DY` be an adjoint pair `adj : πStar ⊣ πLower` between
`k`-linear categories equipped with `ℤ`-shifts, where `πStar` is additive and `k`-linear and
`πLower` commutes with `ℤ`-shifts. Motivated by covering and equivariant functors on derived and
triangulated categories, where `πStar ∘ πLower` or `πLower ∘ πStar` splits on an object as a binary
biproduct, this module develops (all results compile `sorry`-free under standard Lean axioms):

1. **Pushforward shifted-`Hom` decompositions and strong rigidity**:
   - `PaperLib.CategoryTheory.pushforwardShiftedHomLinearEquiv`: the `k`-linear isomorphism
     `(E ⟶ (πLower.obj F)⟦i⟧) ≃ₗ[k] (πStar.obj E ⟶ F⟦i⟧)`.
   - `PaperLib.CategoryTheory.pushforwardDeckShiftedHomLinearEquiv`: when
     `πStar.obj (πLower.obj F) ≅ F ⊞ G`, the `k`-linear decomposition
     `(πLower.obj F ⟶ (πLower.obj F)⟦i⟧) ≃ₗ[k] (F ⟶ F⟦i⟧) × (G ⟶ F⟦i⟧)`.
   - `PaperLib.CategoryTheory.isStronglyRigid_of_pushforward` and
     `PaperLib.CategoryTheory.isStronglyRigid_id_of_pushforward`: strong-rigidity criteria for
     pushforwards `E ≅ πLower.obj F`.
2. **Euler-pairing criteria and even-dimensional sphericality obstructions**:
   - `PaperLib.CategoryTheory.homEulerPairing_self_pushforward_eq_add` and
     `PaperLib.CategoryTheory.homEulerPairing_self_pushforward_eq_two_mul`: finite-support
     additivity `χ(E, E) = χ(F, F) + χ(G, F)` and doubling `χ(E, E) = 2 * χ(F, F)`.
   - `PaperLib.CategoryTheory.not_isSpherical_even_of_pushforward` and
     `PaperLib.CategoryTheory.not_isSpherical_two_of_pushforward`: for any nonzero even `d : ℤ`,
     strong rigidity forces `4 ≤ χ(E, E)` and obstructs `d`-sphericality (`¬ IsSpherical k d ωY E`).
3. **Generalized `(d, ωX, ωY)`-quasi-spherical objects and spherical pullbacks**:
   - `PaperLib.CategoryTheory.IsQuasiSpherical`: existence of `F : DY` with `E ≅ F ⊞ ωY.obj F`
     whose pullback `πStar.obj F` is `d`-spherical relative to `ωX`, together with
     `isQuasiSpherical_def`, `isQuasiSpherical_iff`, and `isQuasiSpherical_congr`.
   - `PaperLib.CategoryTheory.pullbackShiftedHomLinearEquiv`: when
     `πLower.obj (πStar.obj F) ≅ F ⊞ G`, the `k`-linear decomposition
     `(πStar.obj F ⟶ (πStar.obj F)⟦i⟧) ≃ₗ[k] (F ⟶ F⟦i⟧) × (F ⟶ G⟦i⟧)`.
   - `PaperLib.CategoryTheory.isSpherical_pullback_of_pushforward_iso`,
     `PaperLib.CategoryTheory.isSpherical_two_pullback_of_pushforward_iso`,
     `PaperLib.CategoryTheory.isQuasiSpherical_biprod_of_pushforward_iso`, and
     `PaperLib.CategoryTheory.isQuasiSpherical_two_biprod_of_pushforward_iso`: Serre-duality
     criteria showing that pulling back a `k`-exceptional object `F` with
     `πLower.obj (πStar.obj F) ≅ F ⊞ ωY.obj F` yields a `d`-spherical object `πStar.obj F` and a
     quasi-spherical biproduct `F ⊞ ωY.obj F`.

## Main definitions

* `PaperLib.CategoryTheory.pushforwardShiftedHomLinearEquiv`,
  `PaperLib.CategoryTheory.pushforwardDeckShiftedHomLinearEquiv`,
  `PaperLib.CategoryTheory.IsQuasiSpherical`,
  `PaperLib.CategoryTheory.pullbackShiftedHomLinearEquiv`.

## Main results

* `PaperLib.CategoryTheory.isStronglyRigid_of_pushforward`,
  `PaperLib.CategoryTheory.isStronglyRigid_id_of_pushforward`,
  `PaperLib.CategoryTheory.homEulerPairing_self_pushforward_eq_add`,
  `PaperLib.CategoryTheory.homEulerPairing_self_pushforward_eq_two_mul`,
  `PaperLib.CategoryTheory.not_isSpherical_even_of_pushforward`,
  `PaperLib.CategoryTheory.not_isSpherical_two_of_pushforward`,
  `PaperLib.CategoryTheory.isQuasiSpherical_congr`,
  `PaperLib.CategoryTheory.isSpherical_pullback_of_pushforward_iso`,
  `PaperLib.CategoryTheory.isSpherical_two_pullback_of_pushforward_iso`,
  `PaperLib.CategoryTheory.isQuasiSpherical_biprod_of_pushforward_iso`,
  `PaperLib.CategoryTheory.isQuasiSpherical_two_biprod_of_pushforward_iso`.

## References

* P. Seidel and R. P. Thomas, *Braid group actions on derived categories of coherent sheaves*,
  Duke Math. J. 108 (2001), 37–108, DOI `10.1215/s0012-7094-01-10812-0`.
* D. Huybrechts, *Fourier–Mukai Transforms in Algebraic Geometry*, Oxford Univ. Press, 2006,
  DOI `10.1093/acprof:oso/9780199296866.001.0001`.
* S. Mukai, *Symplectic structure of the moduli space of sheaves on an abelian or K3 surface*,
  Invent. Math. 77 (1984), 101–116, DOI `10.1007/bf01389137`.
* A. I. Bondal and M. M. Kapranov, *Representable functors, Serre functors, and mutations*,
  Math. USSR-Izvestiya 35 (1990), 519–541, DOI `10.1070/im1990v035n03abeh000716`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory Category Limits Preadditive Pretriangulated

universe w vX vY uX uY

/-! ### 1. Pushforward shifted-Hom decompositions and strong rigidity -/

section PushforwardShiftedHom

variable (k : Type w) [Semiring k]
  {DX : Type uX} [Category.{vX} DX] [Preadditive DX] [Linear k DX] [HasShift DX ℤ]
  {DY : Type uY} [Category.{vY} DY] [Preadditive DY] [Linear k DY] [HasShift DY ℤ]
  {πStar : DY ⥤ DX} {πLower : DX ⥤ DY}

/-- Shifted-`Hom` adjunction isomorphism
`(E ⟶ (πLower.obj F)⟦i⟧) ≃ₗ[k] (πStar.obj E ⟶ F⟦i⟧)` induced by `adj : πStar ⊣ πLower` when
`πStar` is additive and `k`-linear and `πLower` commutes with `ℤ`-shifts. -/
@[expose] noncomputable def pushforwardShiftedHomLinearEquiv
    (adj : πStar ⊣ πLower) [πStar.Additive] [πStar.Linear k] [πLower.CommShift ℤ]
    (E : DY) (F : DX) (i : ℤ) :
    (E ⟶ (πLower.obj F)⟦i⟧) ≃ₗ[k] (πStar.obj E ⟶ F⟦i⟧) :=
  (Linear.homCongr k (Iso.refl E) ((πLower.commShiftIso i).symm.app F)).trans
    (PaperLib.CategoryTheory.Adjunction.homLinearEquiv k adj E (F⟦i⟧)).symm

/-- Definitional unfolding of `PaperLib.CategoryTheory.pushforwardShiftedHomLinearEquiv`. -/
theorem pushforwardShiftedHomLinearEquiv_def
    (adj : πStar ⊣ πLower) [πStar.Additive] [πStar.Linear k] [πLower.CommShift ℤ]
    (E : DY) (F : DX) (i : ℤ) :
    pushforwardShiftedHomLinearEquiv k adj E F i =
      (Linear.homCongr k (Iso.refl E) ((πLower.commShiftIso i).symm.app F)).trans
        (PaperLib.CategoryTheory.Adjunction.homLinearEquiv k adj E (F⟦i⟧)).symm :=
  rfl

/-- Deck-splitting shifted-`Hom` decomposition for a pushforward `πLower.obj F`: given an
isomorphism `iso : πStar.obj (πLower.obj F) ≅ F ⊞ G`, shifted self-morphisms of `πLower.obj F`
decompose `k`-linearly as `(F ⟶ F⟦i⟧) × (G ⟶ F⟦i⟧)`. -/
@[expose] noncomputable def pushforwardDeckShiftedHomLinearEquiv
    (adj : πStar ⊣ πLower) [πStar.Additive] [πStar.Linear k] [πLower.CommShift ℤ]
    {F G : DX} [HasBinaryBiproduct F G]
    (iso : πStar.obj (πLower.obj F) ≅ F ⊞ G) (i : ℤ) :
    (πLower.obj F ⟶ (πLower.obj F)⟦i⟧) ≃ₗ[k] (F ⟶ F⟦i⟧) × (G ⟶ F⟦i⟧) :=
  (pushforwardShiftedHomLinearEquiv k adj (πLower.obj F) F i).trans
    ((Linear.homCongr k iso (Iso.refl (F⟦i⟧))).trans
      (Limits.homBiprodLinearEquiv k F G (F⟦i⟧)))

end PushforwardShiftedHom

section PushforwardStrongRigidity

variable {DX : Type uX} [Category.{vX} DX] [Preadditive DX] [HasShift DX ℤ]
  {DY : Type uY} [Category.{vY} DY] [Preadditive DY] [HasShift DY ℤ]
  {πStar : DY ⥤ DX} {πLower : DX ⥤ DY}

/-- **Strong-rigidity criterion for pushforwards**: if `E ≅ πLower.obj F` with
`πStar.obj (πLower.obj F) ≅ F ⊞ G`, both `F ⟶ F⟦1⟧` and `G ⟶ F⟦1⟧` vanish, and `E ≅ ωY.obj E`,
then `E` is strongly rigid relative to `ωY`. -/
theorem isStronglyRigid_of_pushforward
    (adj : πStar ⊣ πLower) [πStar.Additive] [πLower.CommShift ℤ]
    {ωY : DY ⥤ DY} {E : DY} {F G : DX} [HasBinaryBiproduct F G]
    (eE : E ≅ πLower.obj F) (iso : πStar.obj (πLower.obj F) ≅ F ⊞ G)
    (hFF₁ : ∀ f : F ⟶ F⟦(1 : ℤ)⟧, f = 0)
    (hGF₁ : ∀ f : G ⟶ F⟦(1 : ℤ)⟧, f = 0)
    (hωY : Nonempty (E ≅ ωY.obj E)) :
    IsStronglyRigid ωY E := by
  refine ⟨fun f ↦ ?_, hωY⟩
  let f₁ : πLower.obj F ⟶ (πLower.obj F)⟦(1 : ℤ)⟧ :=
    eE.inv ≫ f ≫ (shiftFunctor DY (1 : ℤ)).map eE.hom
  let f₂ : πLower.obj F ⟶ πLower.obj (F⟦(1 : ℤ)⟧) :=
    f₁ ≫ ((πLower.commShiftIso (1 : ℤ)).symm.app F).hom
  let f₃ : πStar.obj (πLower.obj F) ⟶ F⟦(1 : ℤ)⟧ :=
    (adj.homAddEquiv (πLower.obj F) (F⟦(1 : ℤ)⟧)).symm f₂
  have hf₄ : iso.inv ≫ f₃ = 0 := by
    apply biprod.hom_ext'
    · rw [comp_zero]
      exact hFF₁ (biprod.inl ≫ iso.inv ≫ f₃)
    · rw [comp_zero]
      exact hGF₁ (biprod.inr ≫ iso.inv ≫ f₃)
  have hf₃ : f₃ = 0 := by
    have := congrArg (fun u ↦ iso.hom ≫ u) hf₄
    simpa only [← Category.assoc, Iso.hom_inv_id, id_comp, comp_zero] using this
  have hf₂ : f₂ = 0 := by
    apply (adj.homAddEquiv (πLower.obj F) (F⟦(1 : ℤ)⟧)).symm.injective
    simpa only [map_zero] using hf₃
  have hf₁ : f₁ = 0 := by
    have := congrArg (fun u ↦ u ≫ ((πLower.commShiftIso (1 : ℤ)).symm.app F).inv) hf₂
    simpa only [f₂, Category.assoc, Iso.hom_inv_id, comp_id, zero_comp] using this
  have hcomp := congrArg (fun u ↦ eE.hom ≫ u ≫ (shiftFunctor DY (1 : ℤ)).map eE.inv) hf₁
  have hmap : (shiftFunctor DY (1 : ℤ)).map eE.hom ≫ (shiftFunctor DY (1 : ℤ)).map eE.inv =
      𝟙 (E⟦(1 : ℤ)⟧) := ((shiftFunctor DY (1 : ℤ)).mapIso eE).hom_inv_id
  simpa only [f₁, Category.assoc, Iso.hom_inv_id_assoc, hmap, comp_id, zero_comp,
    comp_zero] using hcomp

/-- **Strong-rigidity criterion for pushforwards with trivial canonical twist**: if
`E ≅ πLower.obj F` with `πStar.obj (πLower.obj F) ≅ F ⊞ G` and both `F ⟶ F⟦1⟧` and `G ⟶ F⟦1⟧`
vanish, then `E` is strongly rigid relative to `𝟭 DY`. -/
theorem isStronglyRigid_id_of_pushforward
    (adj : πStar ⊣ πLower) [πStar.Additive] [πLower.CommShift ℤ]
    {E : DY} {F G : DX} [HasBinaryBiproduct F G]
    (eE : E ≅ πLower.obj F) (iso : πStar.obj (πLower.obj F) ≅ F ⊞ G)
    (hFF₁ : ∀ f : F ⟶ F⟦(1 : ℤ)⟧, f = 0)
    (hGF₁ : ∀ f : G ⟶ F⟦(1 : ℤ)⟧, f = 0) :
    IsStronglyRigid (𝟭 DY) E :=
  isStronglyRigid_of_pushforward adj eE iso hFF₁ hGF₁ ⟨Iso.refl E⟩

end PushforwardStrongRigidity

/-! ### 2. Pushforward Euler pairings and even-dimensional sphericality obstructions -/

section PushforwardEulerObstruction

variable (k : Type w) [Field k]
  {DX : Type uX} [Category.{vX} DX] [Preadditive DX] [Linear k DX] [HasShift DX ℤ]
  {DY : Type uY} [Category.{vY} DY] [Preadditive DY] [Linear k DY] [HasShift DY ℤ]
  {πStar : DY ⥤ DX} {πLower : DX ⥤ DY}

/-- **Additivity of the self-Euler pairing of a pushforward**: given `E ≅ πLower.obj F` and
`πStar.obj (πLower.obj F) ≅ F ⊞ G`, if `F ⟶ F⟦i⟧` and `G ⟶ F⟦i⟧` are finite-dimensional over `k`
for all `i ∈ s` and vanish outside `s : Finset ℤ`, then
`homEulerPairing k E E = homEulerPairing k F F + homEulerPairing k G F`. -/
theorem homEulerPairing_self_pushforward_eq_add
    (adj : πStar ⊣ πLower) [πStar.Additive] [πStar.Linear k] [πLower.CommShift ℤ]
    {E : DY} {F G : DX} [HasBinaryBiproduct F G]
    (eE : E ≅ πLower.obj F) (iso : πStar.obj (πLower.obj F) ≅ F ⊞ G)
    (s : Finset ℤ)
    (hfinF : ∀ i ∈ s, Module.Finite k (F ⟶ F⟦i⟧))
    (hfinG : ∀ i ∈ s, Module.Finite k (G ⟶ F⟦i⟧))
    (hvanF : ∀ i : ℤ, i ∉ s → ∀ f : F ⟶ F⟦i⟧, f = 0)
    (hvanG : ∀ i : ℤ, i ∉ s → ∀ f : G ⟶ F⟦i⟧, f = 0) :
    homEulerPairing k E E = homEulerPairing k F F + homEulerPairing k G F := by
  let eHom : ∀ i : ℤ, (E ⟶ E⟦i⟧) ≃ₗ[k] (F ⟶ F⟦i⟧) × (G ⟶ F⟦i⟧) := fun i ↦
    (Linear.homCongr k eE ((shiftFunctor DY i).mapIso eE)).trans
      (pushforwardDeckShiftedHomLinearEquiv k adj iso i)
  have hfinE : ∀ i ∈ s, FiniteDimensional k (E ⟶ E⟦i⟧) := fun i hi ↦ by
    have _ : Module.Finite k (F ⟶ F⟦i⟧) := hfinF i hi
    have _ : Module.Finite k (G ⟶ F⟦i⟧) := hfinG i hi
    exact Module.Finite.equiv (eHom i).symm
  have hvanE : ∀ i : ℤ, i ∉ s → ∀ f : E ⟶ E⟦i⟧, f = 0 := fun i hi f ↦ by
    apply (eHom i).injective
    rw [map_zero]
    ext
    · exact hvanF i hi ((eHom i f).fst)
    · exact hvanG i hi ((eHom i f).snd)
  rw [homEulerPairing_eq_sum_of_vanish_outside k s hfinE hvanE,
    homEulerPairing_eq_sum_of_vanish_outside k s hfinF hvanF,
    homEulerPairing_eq_sum_of_vanish_outside k s hfinG hvanG,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have _ : Module.Finite k (F ⟶ F⟦i⟧) := hfinF i hi
  have _ : Module.Finite k (G ⟶ F⟦i⟧) := hfinG i hi
  rw [(eHom i).finrank_eq, Module.finrank_prod, Nat.cast_add, mul_add]

/-- **Doubling of the self-Euler pairing of a pushforward**: under the hypotheses of
`homEulerPairing_self_pushforward_eq_add` together with `homEulerPairing k G F =
homEulerPairing k F F`, one has `homEulerPairing k E E = 2 * homEulerPairing k F F`. -/
theorem homEulerPairing_self_pushforward_eq_two_mul
    (adj : πStar ⊣ πLower) [πStar.Additive] [πStar.Linear k] [πLower.CommShift ℤ]
    {E : DY} {F G : DX} [HasBinaryBiproduct F G]
    (eE : E ≅ πLower.obj F) (iso : πStar.obj (πLower.obj F) ≅ F ⊞ G)
    (s : Finset ℤ)
    (hfinF : ∀ i ∈ s, Module.Finite k (F ⟶ F⟦i⟧))
    (hfinG : ∀ i ∈ s, Module.Finite k (G ⟶ F⟦i⟧))
    (hvanF : ∀ i : ℤ, i ∉ s → ∀ f : F ⟶ F⟦i⟧, f = 0)
    (hvanG : ∀ i : ℤ, i ∉ s → ∀ f : G ⟶ F⟦i⟧, f = 0)
    (hχ : homEulerPairing k G F = homEulerPairing k F F) :
    homEulerPairing k E E = 2 * homEulerPairing k F F := by
  rw [homEulerPairing_self_pushforward_eq_add k adj eE iso s hfinF hfinG hvanF hvanG, hχ, two_mul]

/-- **Even-dimensional sphericality obstruction for pushforwards**: for any nonzero even integer
`d : ℤ`, if `E ≅ πLower.obj F` and `πStar.obj (πLower.obj F) ≅ F ⊞ G` where `F ⟶ F⟦i⟧` and
`G ⟶ F⟦i⟧` are finite-dimensional over `k` on `{0, 1, d}` and vanish outside `{0, 1, d}`,
`Module.finrank k (F ⟶ F⟦d⟧) = Module.finrank k (F ⟶ F)`, `1 ≤ Module.finrank k (F ⟶ F)`, and
`homEulerPairing k G F = homEulerPairing k F F`, then strong rigidity of `E` implies
`4 ≤ homEulerPairing k E E`, and `E` cannot be `d`-spherical relative to `ωY`. -/
theorem not_isSpherical_even_of_pushforward
    (adj : πStar ⊣ πLower) [πStar.Additive] [πStar.Linear k] [πLower.CommShift ℤ]
    {d : ℤ} (hd : d ≠ 0) (hEven : Even d)
    {ωY : DY ⥤ DY} {E : DY} {F G : DX} [HasBinaryBiproduct F G]
    (eE : E ≅ πLower.obj F) (iso : πStar.obj (πLower.obj F) ≅ F ⊞ G)
    (hfinF : ∀ i ∈ ({0, 1, d} : Finset ℤ), Module.Finite k (F ⟶ F⟦i⟧))
    (hfinG : ∀ i ∈ ({0, 1, d} : Finset ℤ), Module.Finite k (G ⟶ F⟦i⟧))
    (hvanF : ∀ i : ℤ, i ∉ ({0, 1, d} : Finset ℤ) → ∀ f : F ⟶ F⟦i⟧, f = 0)
    (hvanG : ∀ i : ℤ, i ∉ ({0, 1, d} : Finset ℤ) → ∀ f : G ⟶ F⟦i⟧, f = 0)
    (hdimd : Module.finrank k (F ⟶ F⟦d⟧) = Module.finrank k (F ⟶ F))
    (hdim0 : 1 ≤ Module.finrank k (F ⟶ F))
    (hχ : homEulerPairing k G F = homEulerPairing k F F) :
    (IsStronglyRigid ωY E → 4 ≤ homEulerPairing k E E) ∧ ¬ IsSpherical k d ωY E := by
  have hd1 : d ≠ 1 := by
    rcases hEven with ⟨m, rfl⟩
    omega
  have hnegd : (d.negOnePow : ℤ) = 1 := by
    rw [Int.negOnePow_even d hEven]
    rfl
  have hSR_bound : IsStronglyRigid ωY E → 4 ≤ homEulerPairing k E E := by
    intro hSR
    have hE1 : ∀ f : E ⟶ E⟦(1 : ℤ)⟧, f = 0 := hSR.ext_one_eq_zero
    let eHom1 : (E ⟶ E⟦(1 : ℤ)⟧) ≃ₗ[k] (F ⟶ F⟦(1 : ℤ)⟧) × (G ⟶ F⟦(1 : ℤ)⟧) :=
      (Linear.homCongr k eE ((shiftFunctor DY (1 : ℤ)).mapIso eE)).trans
        (pushforwardDeckShiftedHomLinearEquiv k adj iso (1 : ℤ))
    have hF1 : ∀ f : F ⟶ F⟦(1 : ℤ)⟧, f = 0 := fun f ↦ by
      have hz := hE1 (eHom1.symm (f, 0))
      have hpair : (f, (0 : G ⟶ F⟦(1 : ℤ)⟧)) = 0 := by
        simpa only [LinearEquiv.apply_symm_apply, map_zero] using congrArg eHom1 hz
      exact congrArg Prod.fst hpair
    have hfinrank1 : Module.finrank k (F ⟶ F⟦(1 : ℤ)⟧) = 0 := by
      have _ : Subsingleton (F ⟶ F⟦(1 : ℤ)⟧) := subsingleton_of_forall_eq 0 hF1
      exact Module.finrank_zero_of_subsingleton
    have hfinrank0 : Module.finrank k (F ⟶ F⟦(0 : ℤ)⟧) = Module.finrank k (F ⟶ F) :=
      (Linear.homCongr k (Iso.refl F) ((shiftFunctorZero DX ℤ).app F)).finrank_eq
    have hχF : homEulerPairing k F F = 2 * (Module.finrank k (F ⟶ F) : ℤ) := by
      rw [homEulerPairing_eq_sum_of_vanish_outside k ({0, 1, d} : Finset ℤ) hfinF hvanF]
      have h0not : (0 : ℤ) ∉ ({1, d} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by decide, hd.symm⟩
      have h1not : (1 : ℤ) ∉ ({d} : Finset ℤ) := by
        simp only [Finset.mem_singleton]
        exact hd1.symm
      rw [Finset.sum_insert h0not, Finset.sum_insert h1not, Finset.sum_singleton]
      rw [Int.negOnePow_zero, Units.val_one, one_mul, hfinrank0, hfinrank1, Nat.cast_zero,
        mul_zero, zero_add, hnegd, one_mul, hdimd, two_mul]
    have hχE : homEulerPairing k E E = 2 * homEulerPairing k F F :=
      homEulerPairing_self_pushforward_eq_two_mul k adj eE iso ({0, 1, d} : Finset ℤ)
        hfinF hfinG hvanF hvanG hχ
    omega
  refine ⟨hSR_bound, fun hSph ↦ ?_⟩
  have hge4 : 4 ≤ homEulerPairing k E E := hSR_bound (hSph.isStronglyRigid hd1)
  have heq2 : homEulerPairing k E E = 2 := by
    rw [hSph.homEulerPairing_self hd, hnegd]
    norm_num
  omega

/-- **`2`-sphericality obstruction for pushforwards**: specialization of
`PaperLib.CategoryTheory.not_isSpherical_even_of_pushforward` to `d = 2`. -/
theorem not_isSpherical_two_of_pushforward
    (adj : πStar ⊣ πLower) [πStar.Additive] [πStar.Linear k] [πLower.CommShift ℤ]
    {ωY : DY ⥤ DY} {E : DY} {F G : DX} [HasBinaryBiproduct F G]
    (eE : E ≅ πLower.obj F) (iso : πStar.obj (πLower.obj F) ≅ F ⊞ G)
    (hfinF : ∀ i ∈ ({0, 1, 2} : Finset ℤ), Module.Finite k (F ⟶ F⟦i⟧))
    (hfinG : ∀ i ∈ ({0, 1, 2} : Finset ℤ), Module.Finite k (G ⟶ F⟦i⟧))
    (hvanF : ∀ i : ℤ, i ∉ ({0, 1, 2} : Finset ℤ) → ∀ f : F ⟶ F⟦i⟧, f = 0)
    (hvanG : ∀ i : ℤ, i ∉ ({0, 1, 2} : Finset ℤ) → ∀ f : G ⟶ F⟦i⟧, f = 0)
    (hdim2 : Module.finrank k (F ⟶ F⟦(2 : ℤ)⟧) = Module.finrank k (F ⟶ F))
    (hdim0 : 1 ≤ Module.finrank k (F ⟶ F))
    (hχ : homEulerPairing k G F = homEulerPairing k F F) :
    (IsStronglyRigid ωY E → 4 ≤ homEulerPairing k E E) ∧ ¬ IsSpherical k 2 ωY E :=
  not_isSpherical_even_of_pushforward k adj (d := 2) (by decide) ⟨1, rfl⟩
    eE iso hfinF hfinG hvanF hvanG hdim2 hdim0 hχ

end PushforwardEulerObstruction

/-! ### 3. Generalized `(d, ωX, ωY)`-quasi-spherical objects -/

section QuasiSphericalDefs

variable (k : Type w) [Field k]
  {DX : Type uX} [Category.{vX} DX] [Preadditive DX] [Linear k DX] [HasShift DX ℤ]
  {DY : Type uY} [Category.{vY} DY] [Preadditive DY] [HasBinaryBiproducts DY]

/-- An object `E : DY` is **`(d, ωX, ωY)`-quasi-spherical** with respect to `πStar : DY ⥤ DX` over
a field `k` if there exists `F : DY` such that `E ≅ F ⊞ ωY.obj F` and `πStar.obj F` is
`d`-spherical over `k` relative to `ωX`. -/
@[expose] def IsQuasiSpherical (d : ℤ) (ωX : DX ⥤ DX) (ωY : DY ⥤ DY)
    (πStar : DY ⥤ DX) (E : DY) : Prop :=
  ∃ F : DY, Nonempty (E ≅ F ⊞ ωY.obj F) ∧ IsSpherical k d ωX (πStar.obj F)

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsQuasiSpherical`. -/
theorem isQuasiSpherical_def (d : ℤ) (ωX : DX ⥤ DX) (ωY : DY ⥤ DY)
    (πStar : DY ⥤ DX) (E : DY) :
    IsQuasiSpherical k d ωX ωY πStar E =
      (∃ F : DY, Nonempty (E ≅ F ⊞ ωY.obj F) ∧ IsSpherical k d ωX (πStar.obj F)) :=
  rfl

/-- Equivalence unfolding `PaperLib.CategoryTheory.IsQuasiSpherical`. -/
@[grind =] theorem isQuasiSpherical_iff (d : ℤ) (ωX : DX ⥤ DX) (ωY : DY ⥤ DY)
    (πStar : DY ⥤ DX) (E : DY) :
    IsQuasiSpherical k d ωX ωY πStar E ↔
      ∃ F : DY, Nonempty (E ≅ F ⊞ ωY.obj F) ∧ IsSpherical k d ωX (πStar.obj F) :=
  Iff.rfl

/-- Isomorphism invariance of `PaperLib.CategoryTheory.IsQuasiSpherical` in `ωX`, `ωY`, `πStar`,
and `E`. -/
theorem isQuasiSpherical_congr {d : ℤ}
    {ωX ωX' : DX ⥤ DX} (eωX : ωX ≅ ωX')
    {ωY ωY' : DY ⥤ DY} (eωY : ωY ≅ ωY')
    {πStar πStar' : DY ⥤ DX} (eπ : πStar ≅ πStar')
    {E E' : DY} (eE : E ≅ E') :
    IsQuasiSpherical k d ωX ωY πStar E ↔ IsQuasiSpherical k d ωX' ωY' πStar' E' := by
  refine ⟨?_, ?_⟩
  · rintro ⟨F, ⟨hE⟩, hSph⟩
    exact ⟨F, ⟨eE.symm ≪≫ hE ≪≫ biprod.mapIso (Iso.refl F) (eωY.app F)⟩,
      (isSpherical_congr k eωX (eπ.app F)).mp hSph⟩
  · rintro ⟨F, ⟨hE'⟩, hSph'⟩
    exact ⟨F, ⟨eE ≪≫ hE' ≪≫ biprod.mapIso (Iso.refl F) (eωY.symm.app F)⟩,
      (isSpherical_congr k eωX (eπ.app F)).mpr hSph'⟩

end QuasiSphericalDefs

/-! ### 4. Pullback shifted-Hom decomposition and spherical pullback criteria -/

section PullbackShiftedHom

variable (k : Type w) [Semiring k]
  {DX : Type uX} [Category.{vX} DX] [Preadditive DX] [Linear k DX] [HasShift DX ℤ]
  {DY : Type uY} [Category.{vY} DY] [Preadditive DY] [Linear k DY] [HasShift DY ℤ]
  {πStar : DY ⥤ DX} {πLower : DX ⥤ DY}

/-- Shifted-`Hom` decomposition for a pullback `πStar.obj F`: given `adj : πStar ⊣ πLower` with
`πLower` shift-commuting and `iso : πLower.obj (πStar.obj F) ≅ F ⊞ G`, shifted endomorphisms of
`πStar.obj F` decompose `k`-linearly as `(F ⟶ F⟦i⟧) × (F ⟶ G⟦i⟧)`. -/
@[expose] noncomputable def pullbackShiftedHomLinearEquiv
    (adj : πStar ⊣ πLower) [πStar.Additive] [πStar.Linear k] [πLower.CommShift ℤ]
    {F G : DY} [HasBinaryBiproduct F G]
    (iso : πLower.obj (πStar.obj F) ≅ F ⊞ G) (i : ℤ)
    [(shiftFunctor DY i).Additive] [HasBinaryBiproduct (F⟦i⟧) (G⟦i⟧)] :
    (πStar.obj F ⟶ (πStar.obj F)⟦i⟧) ≃ₗ[k] (F ⟶ F⟦i⟧) × (F ⟶ G⟦i⟧) :=
  have _ : PreservesBinaryBiproduct F G (shiftFunctor DY i) :=
    preservesBinaryBiproduct_of_preservesBiproduct (shiftFunctor DY i) F G
  (PaperLib.CategoryTheory.Adjunction.homLinearEquiv k adj F ((πStar.obj F)⟦i⟧)).trans
    ((Linear.homCongr k (Iso.refl F)
        (((πLower.commShiftIso i).app (πStar.obj F)) ≪≫
          ((shiftFunctor DY i).mapIso iso) ≪≫
          ((shiftFunctor DY i).mapBiprod F G))).trans
      (Limits.homToBiprodLinearEquiv k F (F⟦i⟧) (G⟦i⟧)))

end PullbackShiftedHom

section PullbackSphericalCriteria

variable (k : Type w) [Field k]
  {DX : Type uX} [Category.{vX} DX] [Preadditive DX] [Linear k DX] [HasShift DX ℤ]
  {DY : Type uY} [Category.{vY} DY] [Preadditive DY] [Linear k DY] [HasShift DY ℤ]
  [∀ n : ℤ, (shiftFunctor DY n).Additive] [HasBinaryBiproducts DY]
  {πStar : DY ⥤ DX} {πLower : DX ⥤ DY}

omit [HasBinaryBiproducts DY] in
/-- For a `k`-exceptional object `F : DY` in a category with Serre functor `S` satisfying
`S.functor ≅ ωY ⋙ shiftFunctor DY d`, every morphism `F ⟶ (ωY.obj F)⟦i⟧` vanishes for `i ≠ d`. -/
private lemma hom_twist_shift_eq_zero_of_isExceptional
    {d : ℤ} {ωY : DY ⥤ DY} (S : SerreFunctor k DY)
    (eS : S.functor ≅ ωY ⋙ shiftFunctor DY d) {F : DY} (hF : IsExceptional k F)
    {i : ℤ} (hid : i ≠ d) (f : F ⟶ (ωY.obj F)⟦i⟧) : f = 0 := by
  have hdi : d - i ≠ 0 := sub_ne_zero.mpr hid.symm
  have hvan : ∀ g : F ⟶ F⟦d - i⟧, g = 0 := hF.right (d - i) hdi
  have hSerre : ∀ g : F⟦d - i⟧ ⟶ S.functor.obj F, g = 0 :=
    (S.hom_eq_zero_iff F (F⟦d - i⟧)).mp hvan
  let eShift : ((ωY.obj F)⟦i⟧)⟦d - i⟧ ≅ S.functor.obj F :=
    ((shiftFunctorAdd' DY i (d - i) d (add_sub_cancel i d)).symm.app (ωY.obj F)).trans
      (eS.symm.app F)
  have hmap0 : (shiftFunctor DY (d - i)).map f = 0 := by
    have hz := hSerre ((shiftFunctor DY (d - i)).map f ≫ eShift.hom)
    have hz' := congrArg (fun u ↦ u ≫ eShift.inv) hz
    simpa only [Category.assoc, Iso.hom_inv_id, comp_id, zero_comp] using hz'
  exact (shiftFunctor DY (d - i)).map_injective (by rw [hmap0, Functor.map_zero])

/-- **Spherical pullback criterion**: let `d ≠ 0`, let `S : SerreFunctor k DY` satisfy
`S.functor ≅ ωY ⋙ shiftFunctor DY d`, and let `adj : πStar ⊣ πLower` have `πStar` additive and
`k`-linear and `πLower` shift-commuting. If `F : DY` is `k`-exceptional,
`πLower.obj (πStar.obj F) ≅ F ⊞ ωY.obj F`, and `πStar.obj F ≅ ωX.obj (πStar.obj F)`, then
`πStar.obj F` is `d`-spherical over `k` relative to `ωX`. -/
theorem isSpherical_pullback_of_pushforward_iso
    {d : ℤ} (hd : d ≠ 0) {ωX : DX ⥤ DX} {ωY : DY ⥤ DY}
    (S : SerreFunctor k DY) (eS : S.functor ≅ ωY ⋙ shiftFunctor DY d)
    (adj : πStar ⊣ πLower) [πStar.Additive] [πStar.Linear k] [πLower.CommShift ℤ]
    {F : DY} (iso : πLower.obj (πStar.obj F) ≅ F ⊞ ωY.obj F)
    (hF : IsExceptional k F) (hωX : Nonempty (πStar.obj F ≅ ωX.obj (πStar.obj F))) :
    IsSpherical k d ωX (πStar.obj F) := by
  rw [isSpherical_iff_finrank_eq_one]
  refine ⟨?_, ?_, ?_, hωX⟩
  · -- Degree `0`: `Hom(π^* F, π^* F) ≃ Hom(F, F) × Hom(F, ω_Y F)` has dimension `1 + 0 = 1`.
    let e0 : (πStar.obj F ⟶ πStar.obj F) ≃ₗ[k] (F ⟶ F) × (F ⟶ ωY.obj F) :=
      (PaperLib.CategoryTheory.Adjunction.homLinearEquiv k adj F (πStar.obj F)).trans
        ((Linear.homCongr k (Iso.refl F) iso).trans
          (Limits.homToBiprodLinearEquiv k F F (ωY.obj F)))
    have hω0 : ∀ f : F ⟶ ωY.obj F, f = 0 := fun f ↦ by
      let eZ : ωY.obj F ≅ (ωY.obj F)⟦(0 : ℤ)⟧ := (shiftFunctorZero DY ℤ).symm.app (ωY.obj F)
      have hz := hom_twist_shift_eq_zero_of_isExceptional k S eS hF hd.symm (f ≫ eZ.hom)
      have hz' := congrArg (fun u ↦ u ≫ eZ.inv) hz
      simpa only [Category.assoc, Iso.hom_inv_id, comp_id, zero_comp] using hz'
    have _ : Subsingleton (F ⟶ ωY.obj F) := subsingleton_of_forall_eq 0 hω0
    have _ : Module.Finite k (F ⟶ F) := hF.left.left
    have _ : Module.Finite k (F ⟶ ωY.obj F) := inferInstance
    rw [e0.finrank_eq, Module.finrank_prod, hF.left.right, Module.finrank_zero_of_subsingleton,
      add_zero]
  · -- Degree `d`: `Hom(π^* F, (π^* F)⟦d⟧) ≃ Hom(F, F⟦d⟧) × Hom(F, (ω_Y F)⟦d⟧)` has dim `0 + 1`.
    let ed : (πStar.obj F ⟶ (πStar.obj F)⟦d⟧) ≃ₗ[k] (F ⟶ F⟦d⟧) × (F ⟶ (ωY.obj F)⟦d⟧) :=
      pullbackShiftedHomLinearEquiv k adj iso d
    have _ : Subsingleton (F ⟶ F⟦d⟧) := subsingleton_of_forall_eq 0 (hF.right d hd)
    let eDual : (F ⟶ (ωY.obj F)⟦d⟧) ≃ₗ[k] Module.Dual k (F ⟶ F) :=
      (Linear.homCongr k (Iso.refl F) (eS.symm.app F)).trans (S.homEquiv F F).symm
    have _ : FiniteDimensional k (F ⟶ F) := hF.left.left
    have _ : Module.Finite k (F ⟶ F⟦d⟧) := inferInstance
    have _ : Module.Finite k (F ⟶ (ωY.obj F)⟦d⟧) := Module.Finite.equiv eDual.symm
    have hdimDual : Module.finrank k (F ⟶ (ωY.obj F)⟦d⟧) = 1 := by
      rw [eDual.finrank_eq, Subspace.dual_finrank_eq, hF.left.right]
    rw [ed.finrank_eq, Module.finrank_prod, Module.finrank_zero_of_subsingleton, hdimDual, zero_add]
  · -- Degrees `i ∉ {0, d}`: both summands `Hom(F, F⟦i⟧)` and `Hom(F, (ω_Y F)⟦i⟧)` vanish.
    intro i hi0 hid f
    let ei : (πStar.obj F ⟶ (πStar.obj F)⟦i⟧) ≃ₗ[k] (F ⟶ F⟦i⟧) × (F ⟶ (ωY.obj F)⟦i⟧) :=
      pullbackShiftedHomLinearEquiv k adj iso i
    apply ei.injective
    rw [map_zero]
    ext
    · exact hF.right i hi0 (ei f).fst
    · exact hom_twist_shift_eq_zero_of_isExceptional k S eS hF hid (ei f).snd

/-- **`2`-spherical pullback criterion with trivial canonical twist**: specialization of
`PaperLib.CategoryTheory.isSpherical_pullback_of_pushforward_iso` to `d = 2` and `ωX = 𝟭 DX`. -/
theorem isSpherical_two_pullback_of_pushforward_iso
    {ωY : DY ⥤ DY} (S : SerreFunctor k DY)
    (eS : S.functor ≅ ωY ⋙ shiftFunctor DY (2 : ℤ))
    (adj : πStar ⊣ πLower) [πStar.Additive] [πStar.Linear k] [πLower.CommShift ℤ]
    {F : DY} (iso : πLower.obj (πStar.obj F) ≅ F ⊞ ωY.obj F)
    (hF : IsExceptional k F) :
    IsSpherical k 2 (𝟭 DX) (πStar.obj F) :=
  isSpherical_pullback_of_pushforward_iso k (by decide) S eS adj iso hF ⟨Iso.refl _⟩

/-- **Quasi-spherical biproduct criterion**: under the hypotheses of
`PaperLib.CategoryTheory.isSpherical_pullback_of_pushforward_iso`, the binary biproduct
`F ⊞ ωY.obj F` is `(d, ωX, ωY)`-quasi-spherical with respect to `πStar`. -/
theorem isQuasiSpherical_biprod_of_pushforward_iso
    {d : ℤ} (hd : d ≠ 0) {ωX : DX ⥤ DX} {ωY : DY ⥤ DY}
    (S : SerreFunctor k DY) (eS : S.functor ≅ ωY ⋙ shiftFunctor DY d)
    (adj : πStar ⊣ πLower) [πStar.Additive] [πStar.Linear k] [πLower.CommShift ℤ]
    {F : DY} (iso : πLower.obj (πStar.obj F) ≅ F ⊞ ωY.obj F)
    (hF : IsExceptional k F) (hωX : Nonempty (πStar.obj F ≅ ωX.obj (πStar.obj F))) :
    IsQuasiSpherical k d ωX ωY πStar (F ⊞ ωY.obj F) :=
  ⟨F, ⟨Iso.refl _⟩, isSpherical_pullback_of_pushforward_iso k hd S eS adj iso hF hωX⟩

/-- **`2`-quasi-spherical biproduct criterion with trivial canonical twist**: specialization of
`PaperLib.CategoryTheory.isQuasiSpherical_biprod_of_pushforward_iso` to `d = 2` and
`ωX = 𝟭 DX`. -/
theorem isQuasiSpherical_two_biprod_of_pushforward_iso
    {ωY : DY ⥤ DY} (S : SerreFunctor k DY)
    (eS : S.functor ≅ ωY ⋙ shiftFunctor DY (2 : ℤ))
    (adj : πStar ⊣ πLower) [πStar.Additive] [πStar.Linear k] [πLower.CommShift ℤ]
    {F : DY} (iso : πLower.obj (πStar.obj F) ≅ F ⊞ ωY.obj F)
    (hF : IsExceptional k F) :
    IsQuasiSpherical k 2 (𝟭 DX) ωY πStar (F ⊞ ωY.obj F) :=
  ⟨F, ⟨Iso.refl _⟩, isSpherical_two_pullback_of_pushforward_iso k S eS adj iso hF⟩

end PullbackSphericalCriteria

end PaperLib.CategoryTheory
