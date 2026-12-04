module

public import PaperLib.RepresentationTheory.Quiver.ExceptionalSequence.EvalDichotomy
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import TauCeti.RepresentationTheory.Quiver.Representation.Indecomposable

/-!
# Crawley-Boevey / Ringel Left and Right Mutations of Exceptional Pairs

This module defines the Crawley-Boevey (1993) / Ringel (1994) left and right mutations
`leftMutation X Y` (`L_X Y`) and `rightMutation X Y` (`R_Y X`) of exceptional pairs `(X, Y)` in
`TauCeti.QuiverRep k Q` over a finite quiver `Q` and an algebraically closed field `k`, and proves:

1. **Mutation existence and exceptionality**:
   * `(leftMutation X Y, X)` is an exceptional pair (`isExceptionalPair_leftMutation`).
   * `(Y, rightMutation X Y)` is an exceptional pair (`isExceptionalPair_rightMutation`).
2. **Numerical Ringel–Euler reflections**:
   * `dim (L_X Y) = ± (dim Y - ⟨dim X, dim Y⟩ dim X)`
     (`dimVector_leftMutation_euler_reflection`).
   * `dim (R_Y X) = ± (dim X - ⟨dim X, dim Y⟩ dim Y)`
     (`dimVector_rightMutation_euler_reflection`).

## Main declarations

* `TauCeti.QuiverRep.canonicalEval`, `TauCeti.QuiverRep.canonicalCoeval`,
  `TauCeti.QuiverRep.canonicalUniversalCocycleLeft`,
  `TauCeti.QuiverRep.canonicalUniversalCocycleRight`.
* `TauCeti.QuiverRep.leftMutation`, `TauCeti.QuiverRep.rightMutation`.
* `TauCeti.QuiverRep.leftMutation_cases`, `TauCeti.QuiverRep.rightMutation_cases`.
* `TauCeti.QuiverRep.isExceptional_of_extZero_of_eulerForm_eq_one`.
* `TauCeti.QuiverRep.isExceptionalPair_leftMutation`,
  `TauCeti.QuiverRep.isExceptionalPair_rightMutation`.
* `TauCeti.QuiverRep.dimVector_leftMutation_euler_reflection`,
  `TauCeti.QuiverRep.dimVector_rightMutation_euler_reflection`.
-/

public section

namespace TauCeti.QuiverRep

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

section Mutations
universe u v w t
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- Given a finite quiver `Q` and pointwise finite-dimensional `X, Y`, choose a canonical evaluation
morphism `copyRep X (finrank k (X ⟶ Y)) ⟶ Y` induced by `Module.finBasis k (X ⟶ Y)`. -/
noncomputable def canonicalEval [Finite Q] {X Y : QuiverRep.{u, v, w, t} k Q}
    (hX : IsFinDim k Q X) (hY : IsFinDim k Q Y) :
    copyRep X (Module.finrank k (X ⟶ Y)) ⟶ Y :=
  let _ : FiniteDimensional k (X ⟶ Y) := finiteDimensional_hom hX hY
  biproduct.desc (Module.finBasis k (X ⟶ Y))

/-- Pre-composing `canonicalEval` with the `r`-th biproduct inclusion yields the `r`-th basis
morphism of `X ⟶ Y`. -/
@[simp] theorem ι_canonicalEval [Finite Q] {X Y : QuiverRep.{u, v, w, t} k Q}
    (hX : IsFinDim k Q X) (hY : IsFinDim k Q Y) (r : Fin (Module.finrank k (X ⟶ Y))) :
    let _ : FiniteDimensional k (X ⟶ Y) := finiteDimensional_hom hX hY
    biproduct.ι (fun _ : Fin (Module.finrank k (X ⟶ Y)) ↦ X) r ≫ canonicalEval hX hY =
      Module.finBasis k (X ⟶ Y) r :=
  biproduct.ι_desc _ r

/-- Dual canonical coevaluation morphism `X ⟶ copyRep Y (finrank k (X ⟶ Y))` induced by
`Module.finBasis k (X ⟶ Y)`. -/
noncomputable def canonicalCoeval [Finite Q] {X Y : QuiverRep.{u, v, w, t} k Q}
    (hX : IsFinDim k Q X) (hY : IsFinDim k Q Y) :
    X ⟶ copyRep Y (Module.finrank k (X ⟶ Y)) :=
  let _ : FiniteDimensional k (X ⟶ Y) := finiteDimensional_hom hX hY
  biproduct.lift (Module.finBasis k (X ⟶ Y))

/-- Post-composing `canonicalCoeval` with the `r`-th biproduct projection yields the `r`-th basis
morphism of `X ⟶ Y`. -/
@[simp] theorem canonicalCoeval_π [Finite Q] {X Y : QuiverRep.{u, v, w, t} k Q}
    (hX : IsFinDim k Q X) (hY : IsFinDim k Q Y) (r : Fin (Module.finrank k (X ⟶ Y))) :
    let _ : FiniteDimensional k (X ⟶ Y) := finiteDimensional_hom hX hY
    canonicalCoeval hX hY ≫ biproduct.π (fun _ : Fin (Module.finrank k (X ⟶ Y)) ↦ Y) r =
      Module.finBasis k (X ⟶ Y) r :=
  biproduct.lift_π _ r

/-- Chosen arrow cocycle lifting `Module.finBasis k (extSpace X Y)` for the left universal
extension `0 ⟶ Y ⟶ E ⟶ copyRep X (finrank k (extSpace X Y)) ⟶ 0`. -/
noncomputable def canonicalUniversalCocycleLeft [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {X Y : QuiverRep.{u, v, w, t} k Q} (hX : IsFinDim k Q X) (hY : IsFinDim k Q Y) :
    HomArrow (copyRep X (Module.finrank k (extSpace X Y))) Y :=
  let _ : FiniteDimensional k (extSpace X Y) := finiteDimensional_extSpace hX hY
  let b := Module.finBasis k (extSpace X Y)
  universalCocycleLeft (fun r ↦ Classical.choose (Submodule.Quotient.mk_surjective _ (b r)))

/-- Chosen arrow cocycle lifting `Module.finBasis k (extSpace X Y)` for the right universal
extension `0 ⟶ copyRep Y (finrank k (extSpace X Y)) ⟶ E ⟶ X ⟶ 0`. -/
noncomputable def canonicalUniversalCocycleRight [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {X Y : QuiverRep.{u, v, w, t} k Q} (hX : IsFinDim k Q X) (hY : IsFinDim k Q Y) :
    HomArrow X (copyRep Y (Module.finrank k (extSpace X Y))) :=
  let _ : FiniteDimensional k (extSpace X Y) := finiteDimensional_extSpace hX hY
  let b := Module.finBasis k (extSpace X Y)
  universalCocycleRight (fun r ↦ Classical.choose (Submodule.Quotient.mk_surjective _ (b r)))

/-- **Crawley-Boevey / Ringel Left Mutation `L_X Y`** of an ordered pair `(X, Y)` of quiver
representations over a finite quiver `Q`:
- When `X` or `Y` is not pointwise finite-dimensional, returns `Y` (totalized default).
- When `Hom(X, Y) = 0` and `Ext¹(X, Y) = 0`: returns `Y`.
- When `Hom(X, Y) = 0` and `Ext¹(X, Y) ≠ 0`: returns the universal extension
  `arrowExtension (copyRep X d) Y c` fitting in `0 ⟶ Y ⟶ L_X Y ⟶ X^d ⟶ 0`.
- When `Hom(X, Y) ≠ 0`: returns `cokernel ev` if `ev : X^d ⟶ Y` is a monomorphism, and
  `kernel ev` otherwise (when `ev` is an epimorphism). -/
noncomputable def leftMutation [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (X Y : QuiverRep.{u, v, w, t} k Q) : QuiverRep.{u, v, w, t} k Q := by
  classical
  exact if hfd : IsFinDim k Q X ∧ IsFinDim k Q Y then
    if ∀ f : X ⟶ Y, f = 0 then
      if ExtZero X Y then Y
      else arrowExtension (copyRep X (Module.finrank k (extSpace X Y))) Y
        (canonicalUniversalCocycleLeft hfd.1 hfd.2)
    else
      if Mono (canonicalEval hfd.1 hfd.2) then cokernel (canonicalEval hfd.1 hfd.2)
      else kernel (canonicalEval hfd.1 hfd.2)
  else Y

/-- **Crawley-Boevey / Ringel Right Mutation `R_Y X`** of an ordered pair `(X, Y)` of quiver
representations over a finite quiver `Q`:
- When `X` or `Y` is not pointwise finite-dimensional, returns `X` (totalized default).
- When `Hom(X, Y) = 0` and `Ext¹(X, Y) = 0`: returns `X`.
- When `Hom(X, Y) = 0` and `Ext¹(X, Y) ≠ 0`: returns the universal extension
  `arrowExtension X (copyRep Y d) c` fitting in `0 ⟶ Y^d ⟶ R_Y X ⟶ X ⟶ 0`.
- When `Hom(X, Y) ≠ 0`: returns `cokernel coev` if `coev : X ⟶ Y^d` is a monomorphism, and
  `kernel coev` otherwise (when `coev` is an epimorphism). -/
noncomputable def rightMutation [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (X Y : QuiverRep.{u, v, w, t} k Q) : QuiverRep.{u, v, w, t} k Q := by
  classical
  exact if hfd : IsFinDim k Q X ∧ IsFinDim k Q Y then
    if ∀ f : X ⟶ Y, f = 0 then
      if ExtZero X Y then X
      else arrowExtension X (copyRep Y (Module.finrank k (extSpace X Y)))
        (canonicalUniversalCocycleRight hfd.1 hfd.2)
    else
      if Mono (canonicalCoeval hfd.1 hfd.2) then cokernel (canonicalCoeval hfd.1 hfd.2)
      else kernel (canonicalCoeval hfd.1 hfd.2)
  else X

/-- **Short-exact characterization of `leftMutation X Y`** for an exceptional pair `(X, Y)` with
`finrank k (X ⟶ X) = 1`: one of the four Crawley-Boevey / Ringel mutation cases occurs, with
an explicit short exact sequence in the three nontrivial cases. -/
theorem leftMutation_cases [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {X Y : QuiverRep.{u, v, w, t} k Q}
    (hXY : IsExceptionalPair X Y) (h1 : Module.finrank k (X ⟶ X) = 1) :
    ((∀ f : X ⟶ Y, f = 0) ∧ ExtZero X Y ∧ leftMutation X Y = Y) ∨
    ((∀ f : X ⟶ Y, f = 0) ∧ ¬ ExtZero X Y ∧
      leftMutation X Y = arrowExtension (copyRep X (Module.finrank k (extSpace X Y))) Y
        (canonicalUniversalCocycleLeft hXY.left.isFinDim hXY.right.isFinDim)) ∨
    ((∃ f : X ⟶ Y, f ≠ 0) ∧ ExtZero X Y ∧
      Mono (canonicalEval hXY.left.isFinDim hXY.right.isFinDim) ∧
      leftMutation X Y = cokernel (canonicalEval hXY.left.isFinDim hXY.right.isFinDim)) ∨
    ((∃ f : X ⟶ Y, f ≠ 0) ∧ ExtZero X Y ∧
      ¬ Mono (canonicalEval hXY.left.isFinDim hXY.right.isFinDim) ∧
      Epi (canonicalEval hXY.left.isFinDim hXY.right.isFinDim) ∧
      leftMutation X Y = kernel (canonicalEval hXY.left.isFinDim hXY.right.isFinDim)) := by
  classical
  have hfd : IsFinDim k Q X ∧ IsFinDim k Q Y := ⟨hXY.left.isFinDim, hXY.right.isFinDim⟩
  by_cases hhom : ∀ f : X ⟶ Y, f = 0
  · by_cases hext : ExtZero X Y
    · left
      refine ⟨hhom, hext, ?_⟩
      unfold leftMutation
      split_ifs; rfl
    · right; left
      refine ⟨hhom, hext, ?_⟩
      unfold leftMutation
      split_ifs; rfl
  · have hext : ExtZero X Y := hXY.hom_zero_or_extZero.resolve_left hhom
    have hne : ∃ f : X ⟶ Y, f ≠ 0 := by push Not at hhom; exact hhom
    let _ : FiniteDimensional k (X ⟶ Y) := finiteDimensional_hom hfd.1 hfd.2
    have hme : Mono (canonicalEval hfd.1 hfd.2) ∨ Epi (canonicalEval hfd.1 hfd.2) :=
      mono_or_epi_eval hXY h1 (Module.finBasis k (X ⟶ Y))
    by_cases hmono : Mono (canonicalEval hfd.1 hfd.2)
    · right; right; left
      refine ⟨hne, hext, hmono, ?_⟩
      unfold leftMutation
      split_ifs; rfl
    · right; right; right
      refine ⟨hne, hext, hmono, hme.resolve_left hmono, ?_⟩
      unfold leftMutation
      split_ifs; rfl

/-- **Short-exact characterization of `rightMutation X Y`** for an exceptional pair `(X, Y)` with
`finrank k (Y ⟶ Y) = 1`. -/
theorem rightMutation_cases [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {X Y : QuiverRep.{u, v, w, t} k Q}
    (hXY : IsExceptionalPair X Y) (h1 : Module.finrank k (Y ⟶ Y) = 1) :
    ((∀ f : X ⟶ Y, f = 0) ∧ ExtZero X Y ∧ rightMutation X Y = X) ∨
    ((∀ f : X ⟶ Y, f = 0) ∧ ¬ ExtZero X Y ∧
      rightMutation X Y = arrowExtension X (copyRep Y (Module.finrank k (extSpace X Y)))
        (canonicalUniversalCocycleRight hXY.left.isFinDim hXY.right.isFinDim)) ∨
    ((∃ f : X ⟶ Y, f ≠ 0) ∧ ExtZero X Y ∧
      Mono (canonicalCoeval hXY.left.isFinDim hXY.right.isFinDim) ∧
      rightMutation X Y = cokernel (canonicalCoeval hXY.left.isFinDim hXY.right.isFinDim)) ∨
    ((∃ f : X ⟶ Y, f ≠ 0) ∧ ExtZero X Y ∧
      ¬ Mono (canonicalCoeval hXY.left.isFinDim hXY.right.isFinDim) ∧
      Epi (canonicalCoeval hXY.left.isFinDim hXY.right.isFinDim) ∧
      rightMutation X Y = kernel (canonicalCoeval hXY.left.isFinDim hXY.right.isFinDim)) := by
  classical
  have hfd : IsFinDim k Q X ∧ IsFinDim k Q Y := ⟨hXY.left.isFinDim, hXY.right.isFinDim⟩
  by_cases hhom : ∀ f : X ⟶ Y, f = 0
  · by_cases hext : ExtZero X Y
    · left
      refine ⟨hhom, hext, ?_⟩
      unfold rightMutation
      split_ifs; rfl
    · right; left
      refine ⟨hhom, hext, ?_⟩
      unfold rightMutation
      split_ifs; rfl
  · have hext : ExtZero X Y := hXY.hom_zero_or_extZero.resolve_left hhom
    have hne : ∃ f : X ⟶ Y, f ≠ 0 := by push Not at hhom; exact hhom
    let _ : FiniteDimensional k (X ⟶ Y) := finiteDimensional_hom hfd.1 hfd.2
    have hme : Mono (canonicalCoeval hfd.1 hfd.2) ∨ Epi (canonicalCoeval hfd.1 hfd.2) :=
      mono_or_epi_coeval hXY h1 (Module.finBasis k (X ⟶ Y))
    by_cases hmono : Mono (canonicalCoeval hfd.1 hfd.2)
    · right; right; left
      refine ⟨hne, hext, hmono, ?_⟩
      unfold rightMutation
      split_ifs; rfl
    · right; right; right
      refine ⟨hne, hext, hmono, hme.resolve_left hmono, ?_⟩
      unfold rightMutation
      split_ifs; rfl

private lemma eulerForm_reflection_self [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (x y : Q → ℤ) (hxx : eulerForm Q x x = 1) (hyy : eulerForm Q y y = 1)
    (hyx : eulerForm Q y x = 0) :
    eulerForm Q (y - eulerForm Q x y • x) (y - eulerForm Q x y • x) = 1 := by
  have h1 : eulerForm Q (y - eulerForm Q x y • x) (y - eulerForm Q x y • x) =
      eulerForm Q y y - eulerForm Q x y * eulerForm Q y x -
        eulerForm Q x y * eulerForm Q x y +
        eulerForm Q x y * eulerForm Q x y * eulerForm Q x x := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [h1, hxx, hyy, hyx]
  ring

private lemma eulerForm_reflection_self_right [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (x y : Q → ℤ) (hxx : eulerForm Q x x = 1) (hyy : eulerForm Q y y = 1)
    (hyx : eulerForm Q y x = 0) :
    eulerForm Q (x - eulerForm Q x y • y) (x - eulerForm Q x y • y) = 1 := by
  have h1 : eulerForm Q (x - eulerForm Q x y • y) (x - eulerForm Q x y • y) =
      eulerForm Q x x - eulerForm Q x y * eulerForm Q x y -
        eulerForm Q x y * eulerForm Q y x +
        eulerForm Q x y * eulerForm Q x y * eulerForm Q y y := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [h1, hxx, hyy, hyx]
  ring

/-- A pointwise finite-dimensional representation `M` of a finite quiver `Q` with `ExtZero M M`
and `eulerForm Q (dim M) (dim M) = 1` is automatically exceptional (`finrank (End M) = 1`, hence
indecomposable). -/
theorem isExceptional_of_extZero_of_eulerForm_eq_one [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {M : QuiverRep.{u, v, w, t} k Q} (hfd : IsFinDim k Q M) (hext : ExtZero M M)
    (heul : eulerForm Q (fun i ↦ (dimVector M i : ℤ)) (fun i ↦ (dimVector M i : ℤ)) = 1) :
    IsExceptional M := by
  have hform := eulerForm_eq_finrank_hom_sub_finrank_ext hfd hfd
  have hsub : Subsingleton (extSpace M M) := (extZero_iff_subsingleton M M).mp hext
  have hfe : Module.finrank k (extSpace M M) = 0 := Module.finrank_zero_of_subsingleton
  rw [heul, hfe, Nat.cast_zero, sub_zero] at hform
  have hhom1 : Module.finrank k (M ⟶ M) = 1 := Int.ofNat.inj hform.symm
  have hind : Indecomposable M := indecomposable_of_finrank_end_eq_one hhom1
  exact (isExceptional_iff M).mpr ⟨hfd, hind, hext⟩

/-- Exactness of `Hom(X, -)` on a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`. -/
theorem hom_covariant_exact {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) {X : QuiverRep.{u, v, w, t} k Q} (f : X ⟶ S.X₂) (hf : f ≫ S.g = 0) :
    ∃ h : X ⟶ S.X₁, h ≫ S.f = f :=
  have := hS.mono_f
  ⟨hS.exact.lift f hf, hS.exact.lift_f f hf⟩

/-- Exactness of `Hom(-, X)` on a short exact sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`. -/
theorem hom_contravariant_exact {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) {X : QuiverRep.{u, v, w, t} k Q} (f : S.X₂ ⟶ X) (hf : S.f ≫ f = 0) :
    ∃ h : S.X₃ ⟶ X, S.g ≫ h = f :=
  have := hS.epi_g
  ⟨hS.exact.desc f hf, hS.exact.g_desc f hf⟩

/-- **Crawley-Boevey (1993) / Ringel (1994) Left Mutation Theorem**: for any exceptional pair
`(X, Y)` over a finite quiver `Q` and an algebraically closed field `k`, `(leftMutation X Y, X)`
is an exceptional pair. -/
theorem isExceptionalPair_leftMutation [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k]
    {X Y : QuiverRep.{u, v, w, t} k Q} (hXY : IsExceptionalPair X Y) :
    IsExceptionalPair (leftMutation X Y) X := by
  let _ := Fintype.ofFinite Q
  let _ := fun i j : Q ↦ Fintype.ofFinite (i ⟶ j)
  have h1X : Module.finrank k (X ⟶ X) = 1 := hXY.left.finrank_hom_self_eq_one
  have hXfd : IsFinDim k Q X := hXY.left.isFinDim
  have hYfd : IsFinDim k Q Y := hXY.right.isFinDim
  have heulX : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector X i : ℤ)) = 1 :=
    hXY.left.eulerForm_self_eq_one
  have heulY : eulerForm Q (fun i ↦ (dimVector Y i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) = 1 :=
    hXY.right.eulerForm_self_eq_one
  have heulYX : eulerForm Q (fun i ↦ (dimVector Y i : ℤ)) (fun i ↦ (dimVector X i : ℤ)) = 0 := by
    rw [eulerForm_eq_finrank_hom_sub_finrank_ext hYfd hXfd]
    have hsubH : Subsingleton (Y ⟶ X) := subsingleton_of_forall_eq 0 hXY.hom_eq_zero
    have hsubE : Subsingleton (extSpace Y X) :=
      (extZero_iff_subsingleton Y X).mp hXY.extZero_right_left
    have h1 : Module.finrank k (Y ⟶ X) = 0 := Module.finrank_zero_of_subsingleton
    have h2 : Module.finrank k (extSpace Y X) = 0 := Module.finrank_zero_of_subsingleton
    rw [h1, h2]
    norm_num
  rcases leftMutation_cases hXY h1X with
    ⟨hhom, hext, hL⟩ | ⟨hhom, _, hL⟩ | ⟨_, hext, hmono, hL⟩ | ⟨_, hext, _, hepi, hL⟩
  · rw [hL]
    exact (isExceptionalPair_iff Y X).mpr ⟨hXY.right, hXY.left, hhom, hext⟩
  · rw [hL]
    let d := Module.finrank k (extSpace X Y)
    let c := canonicalUniversalCocycleLeft hXfd hYfd
    let L := arrowExtension (copyRep X d) Y c
    have hS : (arrowExtensionComplex (copyRep X d) Y c).ShortExact :=
      arrowExtensionComplex_shortExact (copyRep X d) Y c
    have hLfd : IsFinDim k Q L :=
      (IsFinDim.isExtensionClosed k Q).1
        ((ExactStructure.abelian_conflation _).mpr hS) hYfd (isFinDim_copyRep hXfd d)
    let _ : FiniteDimensional k (extSpace X Y) := finiteDimensional_extSpace hXfd hYfd
    let b := Module.finBasis k (extSpace X Y)
    let δ : (X ⟶ copyRep X d) →ₗ[k] extSpace X Y := extSpaceConnectingRight hS X
    have hδ_ι : ∀ r : Fin d, δ (biproduct.ι (fun _ : Fin d ↦ X) r) = b r := fun r ↦ by
      change extSpaceConnectingRight (arrowExtensionComplex_shortExact (copyRep X d) Y c) X
        (biproduct.ι (fun _ : Fin d ↦ X) r) = b r
      rw [extSpaceConnectingRight_arrowExtensionComplex]
      have hpull : homArrowMapLeft (biproduct.ι (fun _ : Fin d ↦ X) r) Y c =
          Classical.choose (Submodule.Quotient.mk_surjective _ (b r)) :=
        homArrowMapLeft_ι_universalCocycleLeft _ r
      rw [hpull]
      exact Classical.choose_spec (Submodule.Quotient.mk_surjective _ (b r))
    have hδ_surj : Function.Surjective δ := by
      intro e
      let coords := b.repr e
      refine ⟨∑ r : Fin d, coords r • biproduct.ι (fun _ : Fin d ↦ X) r, ?_⟩
      rw [map_sum]
      simp_rw [map_smul, hδ_ι]
      exact b.sum_repr e
    have hδ_inj : Function.Injective δ := by
      rw [injective_iff_map_eq_zero]
      intro φ hφ
      obtain ⟨a, rfl⟩ := hXY.left.hom_copyRep_right_eq_sum_ι h1X φ
      rw [map_sum] at hφ
      simp_rw [map_smul, hδ_ι] at hφ
      have ha : ∀ r, a r = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent a hφ
      simp [ha]
    have hHomXL : ∀ f : X ⟶ L, f = 0 := fun f ↦ by
      have hfg : f ≫ arrowExtensionSnd (copyRep X d) Y c = 0 := by
        apply hδ_inj
        rw [map_zero]
        exact (extSpace_covariant_exact_hom_to_ext hS X
          (f ≫ arrowExtensionSnd (copyRep X d) Y c)).mpr ⟨f, rfl⟩
      obtain ⟨h, hh⟩ := hom_covariant_exact hS f hfg
      let h' : X ⟶ Y := h
      have hh0 : h' = 0 := hhom h'
      calc f = h' ≫ arrowExtensionInl (copyRep X d) Y c := hh.symm
        _ = 0 := by rw [hh0, zero_comp]
    have hExtXL : ExtZero X L := by
      rw [extZero_iff_subsingleton]
      refine subsingleton_of_forall_eq 0 fun e ↦ ?_
      have hge : extSpaceMapRight X (arrowExtensionSnd (copyRep X d) Y c) e = 0 :=
        Subsingleton.elim (α := extSpace X (copyRep X d))
          (h := (extZero_iff_subsingleton _ _).mp (hXY.left.extZero.copyRep_right d)) _ _
      obtain ⟨e', rfl⟩ := (extSpace_covariant_exact_ext_to_ext hS X e).mp hge
      obtain ⟨φ, rfl⟩ := hδ_surj e'
      exact (extSpace_covariant_exact_ext_to_ext₁ hS X _).mpr ⟨φ, rfl⟩
    have hExtYL : ExtZero Y L :=
      ExtZero.of_shortExact_right hS hXY.right.extZero (hXY.extZero_right_left.copyRep_right d)
    have hExtLL : ExtZero L L :=
      ExtZero.of_shortExact_left hS hExtYL (hExtXL.copyRep_left d)
    have heulXY : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) =
        -(d : ℤ) := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have hsubH : Subsingleton (X ⟶ Y) := subsingleton_of_forall_eq 0 hhom
      have h1 : Module.finrank k (X ⟶ Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h1, Nat.cast_zero, zero_sub]
    have hdimL : (fun i ↦ (dimVector L i : ℤ)) =
        (fun i ↦ (dimVector Y i : ℤ)) -
          eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) •
            (fun i ↦ (dimVector X i : ℤ)) := by
      funext i
      have hadd := congrFun (dimVector_add_of_shortExact hS
        (fun a ↦ isFinDim_iff.mp hYfd a) (fun a ↦ isFinDim_iff.mp (isFinDim_copyRep hXfd d) a)) i
      change dimVector L i = dimVector Y i + dimVector (copyRep X d) i at hadd
      rw [dimVector_copyRep hXfd d] at hadd
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heulXY, neg_mul, sub_neg_eq_add]
      exact_mod_cast hadd
    have heulL : eulerForm Q (fun i ↦ (dimVector L i : ℤ)) (fun i ↦ (dimVector L i : ℤ)) = 1 := by
      rw [hdimL]
      exact eulerForm_reflection_self _ _ heulX heulY heulYX
    have hLexc : IsExceptional L := isExceptional_of_extZero_of_eulerForm_eq_one hLfd hExtLL heulL
    exact (isExceptionalPair_iff L X).mpr ⟨hLexc, hXY.left, hHomXL, hExtXL⟩
  · rw [hL]
    let d := Module.finrank k (X ⟶ Y)
    let ev := canonicalEval hXfd hYfd
    let L := cokernel ev
    have := hmono
    let S := ShortComplex.mk ev (cokernel.π ev) (cokernel.condition ev)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ev))
        inferInstance inferInstance
    have hLfd : IsFinDim k Q L := hYfd.of_epi (cokernel.π ev)
    let _ : FiniteDimensional k (X ⟶ Y) := finiteDimensional_hom hXfd hYfd
    let b := Module.finBasis k (X ⟶ Y)
    have hev_surj : ∀ ψ : X ⟶ Y, ∃ φ : X ⟶ copyRep X d, φ ≫ ev = ψ := fun ψ ↦ by
      refine ⟨∑ r : Fin d, b.repr ψ r • biproduct.ι (fun _ : Fin d ↦ X) r, ?_⟩
      simp only [ev, canonicalEval, Preadditive.sum_comp, Linear.smul_comp, biproduct.ι_desc]
      exact b.sum_repr ψ
    have hExtXL : ExtZero X L := hext.of_epi_right (cokernel.π ev)
    have hHomXL : ∀ f : X ⟶ L, f = 0 := fun f ↦ by
      have hδ0 : extSpaceConnectingRight hS X f = 0 := by
        have hsub : Subsingleton (extSpace X (copyRep X d)) :=
          (extZero_iff_subsingleton _ _).mp (hXY.left.extZero.copyRep_right d)
        exact Subsingleton.elim _ _
      obtain ⟨ψ, hψ⟩ := (extSpace_covariant_exact_hom_to_ext hS X f).mp hδ0
      obtain ⟨φ, rfl⟩ := hev_surj ψ
      rw [← hψ, Category.assoc]
      change φ ≫ S.f ≫ S.g = 0
      rw [S.zero, comp_zero]
    have hExtYL : ExtZero Y L := hXY.right.extZero.of_epi_right (cokernel.π ev)
    have hExtLL : ExtZero L L := by
      rw [extZero_iff_subsingleton]
      refine subsingleton_of_forall_eq 0 fun e ↦ ?_
      have hge : extSpaceMapLeft S.g L e = 0 := by
        have hsub : Subsingleton (extSpace Y L) := (extZero_iff_subsingleton Y L).mp hExtYL
        exact Subsingleton.elim _ _
      obtain ⟨φ, rfl⟩ := (extSpace_contravariant_exact_ext_to_ext₃ hS L e).mp hge
      rw [hom_copyRep_left_eq_zero hHomXL d φ, map_zero]
    have heulXY : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) =
        (d : ℤ) := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have hsubE : Subsingleton (extSpace X Y) := (extZero_iff_subsingleton X Y).mp hext
      have h2 : Module.finrank k (extSpace X Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h2, Nat.cast_zero, sub_zero]
    have hdimL : (fun i ↦ (dimVector L i : ℤ)) =
        (fun i ↦ (dimVector Y i : ℤ)) -
          eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) •
            (fun i ↦ (dimVector X i : ℤ)) := by
      funext i
      have hadd := congrFun (dimVector_add_of_shortExact hS
        (fun a ↦ isFinDim_iff.mp (isFinDim_copyRep hXfd d) a) (fun a ↦ isFinDim_iff.mp hLfd a)) i
      change dimVector Y i = dimVector (copyRep X d) i + dimVector L i at hadd
      rw [dimVector_copyRep hXfd d] at hadd
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heulXY]
      have haddZ : (dimVector Y i : ℤ) = (d : ℤ) * (dimVector X i : ℤ) + (dimVector L i : ℤ) := by
        exact_mod_cast hadd
      linarith
    have heulL : eulerForm Q (fun i ↦ (dimVector L i : ℤ)) (fun i ↦ (dimVector L i : ℤ)) = 1 := by
      rw [hdimL]
      exact eulerForm_reflection_self _ _ heulX heulY heulYX
    have hLexc : IsExceptional L := isExceptional_of_extZero_of_eulerForm_eq_one hLfd hExtLL heulL
    exact (isExceptionalPair_iff L X).mpr ⟨hLexc, hXY.left, hHomXL, hExtXL⟩
  · rw [hL]
    let d := Module.finrank k (X ⟶ Y)
    let ev := canonicalEval hXfd hYfd
    let L := kernel ev
    have := hepi
    let S := ShortComplex.mk (kernel.ι ev) ev (kernel.condition ev)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel ev))
        inferInstance inferInstance
    have hLfd : IsFinDim k Q L := (isFinDim_copyRep hXfd d).of_mono (kernel.ι ev)
    let _ : FiniteDimensional k (X ⟶ Y) := finiteDimensional_hom hXfd hYfd
    let b := Module.finBasis k (X ⟶ Y)
    have hev_inj : ∀ φ : X ⟶ copyRep X d, φ ≫ ev = 0 → φ = 0 := fun φ hφ ↦ by
      obtain ⟨a, rfl⟩ := hXY.left.hom_copyRep_right_eq_sum_ι h1X φ
      have hlin : ∑ r : Fin d, a r • b r = 0 := by
        simpa only [ev, canonicalEval, Preadditive.sum_comp, Linear.smul_comp, biproduct.ι_desc]
          using hφ
      have ha : ∀ r, a r = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent a hlin
      simp [ha]
    have hev_surj : ∀ ψ : X ⟶ Y, ∃ φ : X ⟶ copyRep X d, φ ≫ ev = ψ := fun ψ ↦ by
      refine ⟨∑ r : Fin d, b.repr ψ r • biproduct.ι (fun _ : Fin d ↦ X) r, ?_⟩
      simp only [ev, canonicalEval, Preadditive.sum_comp, Linear.smul_comp, biproduct.ι_desc]
      exact b.sum_repr ψ
    have hHomXL : ∀ f : X ⟶ L, f = 0 := fun f ↦ by
      have hf0 : f ≫ kernel.ι ev = 0 :=
        hev_inj (f ≫ kernel.ι ev) (by rw [Category.assoc, kernel.condition, comp_zero])
      exact (cancel_mono (kernel.ι ev)).mp (hf0.trans (zero_comp).symm)
    have hExtXL : ExtZero X L := by
      rw [extZero_iff_subsingleton]
      refine subsingleton_of_forall_eq 0 fun e ↦ ?_
      have hfe : extSpaceMapRight X S.f e = 0 := by
        have hsub : Subsingleton (extSpace X (copyRep X d)) :=
          (extZero_iff_subsingleton _ _).mp (hXY.left.extZero.copyRep_right d)
        exact Subsingleton.elim _ _
      obtain ⟨ψ, rfl⟩ := (extSpace_covariant_exact_ext_to_ext₁ hS X e).mp hfe
      obtain ⟨φ, rfl⟩ := hev_surj ψ
      exact (extSpace_covariant_exact_hom_to_ext hS X _).mpr ⟨φ, rfl⟩
    have hExtLL : ExtZero L L := (hExtXL.copyRep_left d).of_mono_left (kernel.ι ev)
    have heulXY : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) =
        (d : ℤ) := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have hsubE : Subsingleton (extSpace X Y) := (extZero_iff_subsingleton X Y).mp hext
      have h2 : Module.finrank k (extSpace X Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h2, Nat.cast_zero, sub_zero]
    have hdimL : (fun i ↦ (dimVector L i : ℤ)) =
        -((fun i ↦ (dimVector Y i : ℤ)) -
          eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) •
            (fun i ↦ (dimVector X i : ℤ))) := by
      funext i
      have hadd := congrFun (dimVector_add_of_shortExact hS
        (fun a ↦ isFinDim_iff.mp hLfd a) (fun a ↦ isFinDim_iff.mp hYfd a)) i
      change dimVector (copyRep X d) i = dimVector L i + dimVector Y i at hadd
      rw [dimVector_copyRep hXfd d] at hadd
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heulXY]
      have haddZ : (d : ℤ) * (dimVector X i : ℤ) = (dimVector L i : ℤ) + (dimVector Y i : ℤ) := by
        exact_mod_cast hadd
      linarith
    have heulL : eulerForm Q (fun i ↦ (dimVector L i : ℤ)) (fun i ↦ (dimVector L i : ℤ)) = 1 := by
      rw [hdimL, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
      exact eulerForm_reflection_self _ _ heulX heulY heulYX
    have hLexc : IsExceptional L := isExceptional_of_extZero_of_eulerForm_eq_one hLfd hExtLL heulL
    exact (isExceptionalPair_iff L X).mpr ⟨hLexc, hXY.left, hHomXL, hExtXL⟩

/-- **Crawley-Boevey (1993) / Ringel (1994) Right Mutation Theorem**: for any exceptional pair
`(X, Y)` over a finite quiver `Q` and an algebraically closed field `k`, `(Y, rightMutation X Y)`
is an exceptional pair. -/
theorem isExceptionalPair_rightMutation [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k]
    {X Y : QuiverRep.{u, v, w, t} k Q} (hXY : IsExceptionalPair X Y) :
    IsExceptionalPair Y (rightMutation X Y) := by
  let _ := Fintype.ofFinite Q
  let _ := fun i j : Q ↦ Fintype.ofFinite (i ⟶ j)
  have h1Y : Module.finrank k (Y ⟶ Y) = 1 := hXY.right.finrank_hom_self_eq_one
  have hXfd : IsFinDim k Q X := hXY.left.isFinDim
  have hYfd : IsFinDim k Q Y := hXY.right.isFinDim
  have heulX : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector X i : ℤ)) = 1 :=
    hXY.left.eulerForm_self_eq_one
  have heulY : eulerForm Q (fun i ↦ (dimVector Y i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) = 1 :=
    hXY.right.eulerForm_self_eq_one
  have heulYX : eulerForm Q (fun i ↦ (dimVector Y i : ℤ)) (fun i ↦ (dimVector X i : ℤ)) = 0 := by
    rw [eulerForm_eq_finrank_hom_sub_finrank_ext hYfd hXfd]
    have hsubH : Subsingleton (Y ⟶ X) := subsingleton_of_forall_eq 0 hXY.hom_eq_zero
    have hsubE : Subsingleton (extSpace Y X) :=
      (extZero_iff_subsingleton Y X).mp hXY.extZero_right_left
    have h1 : Module.finrank k (Y ⟶ X) = 0 := Module.finrank_zero_of_subsingleton
    have h2 : Module.finrank k (extSpace Y X) = 0 := Module.finrank_zero_of_subsingleton
    rw [h1, h2]
    norm_num
  rcases rightMutation_cases hXY h1Y with
    ⟨hhom, hext, hR⟩ | ⟨hhom, _, hR⟩ | ⟨_, hext, hmono, hR⟩ | ⟨_, hext, _, hepi, hR⟩
  · rw [hR]
    exact (isExceptionalPair_iff Y X).mpr ⟨hXY.right, hXY.left, hhom, hext⟩
  · rw [hR]
    let d := Module.finrank k (extSpace X Y)
    let c := canonicalUniversalCocycleRight hXfd hYfd
    let R := arrowExtension X (copyRep Y d) c
    have hS : (arrowExtensionComplex X (copyRep Y d) c).ShortExact :=
      arrowExtensionComplex_shortExact X (copyRep Y d) c
    have hRfd : IsFinDim k Q R :=
      (IsFinDim.isExtensionClosed k Q).1
        ((ExactStructure.abelian_conflation _).mpr hS) (isFinDim_copyRep hYfd d) hXfd
    let _ : FiniteDimensional k (extSpace X Y) := finiteDimensional_extSpace hXfd hYfd
    let b := Module.finBasis k (extSpace X Y)
    let δ : (copyRep Y d ⟶ Y) →ₗ[k] extSpace X Y := extSpaceConnectingLeft hS Y
    have hδ_π : ∀ r : Fin d, δ (biproduct.π (fun _ : Fin d ↦ Y) r) = -(b r) := fun r ↦ by
      change extSpaceConnectingLeft (arrowExtensionComplex_shortExact X (copyRep Y d) c) Y
        (biproduct.π (fun _ : Fin d ↦ Y) r) = -(b r)
      rw [extSpaceConnectingLeft_arrowExtensionComplex]
      have hpush : homArrowMapRight X (biproduct.π (fun _ : Fin d ↦ Y) r) c =
          Classical.choose (Submodule.Quotient.mk_surjective _ (b r)) :=
        homArrowMapRight_π_universalCocycleRight _ r
      rw [hpush]
      exact congrArg (-·) (Classical.choose_spec (Submodule.Quotient.mk_surjective _ (b r)))
    have hδ_surj : Function.Surjective δ := by
      intro e
      let coords := b.repr (-e)
      refine ⟨∑ r : Fin d, coords r • biproduct.π (fun _ : Fin d ↦ Y) r, ?_⟩
      rw [map_sum]
      simp_rw [map_smul, hδ_π, smul_neg]
      rw [Finset.sum_neg_distrib, b.sum_repr (-e), neg_neg]
    have hδ_inj : Function.Injective δ := by
      rw [injective_iff_map_eq_zero]
      intro φ hφ
      obtain ⟨a, rfl⟩ := hXY.right.hom_copyRep_left_eq_sum_π h1Y φ
      rw [map_sum] at hφ
      simp_rw [map_smul, hδ_π, smul_neg] at hφ
      have hneg : ∑ r : Fin d, a r • b r = 0 := by
        rw [Finset.sum_neg_distrib, neg_eq_zero] at hφ
        exact hφ
      have ha : ∀ r, a r = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent a hneg
      simp [ha]
    have hHomRY : ∀ f : R ⟶ Y, f = 0 := fun f ↦ by
      have hff : arrowExtensionInl X (copyRep Y d) c ≫ f = 0 := by
        apply hδ_inj
        rw [map_zero]
        exact (extSpace_contravariant_exact_hom_to_ext hS Y
          (arrowExtensionInl X (copyRep Y d) c ≫ f)).mpr ⟨f, rfl⟩
      obtain ⟨h, hh⟩ := hom_contravariant_exact hS f hff
      let h' : X ⟶ Y := h
      have hh0 : h' = 0 := hhom h'
      calc f = arrowExtensionSnd X (copyRep Y d) c ≫ h' := hh.symm
        _ = 0 := by rw [hh0, comp_zero]
    have hExtRY : ExtZero R Y := by
      rw [extZero_iff_subsingleton]
      refine subsingleton_of_forall_eq 0 fun e ↦ ?_
      have hfe : extSpaceMapLeft (arrowExtensionInl X (copyRep Y d) c) Y e = 0 :=
        Subsingleton.elim (α := extSpace (copyRep Y d) Y)
          (h := (extZero_iff_subsingleton _ _).mp (hXY.right.extZero.copyRep_left d)) _ _
      obtain ⟨e', rfl⟩ := (extSpace_contravariant_exact_ext_to_ext hS Y e).mp hfe
      obtain ⟨φ, rfl⟩ := hδ_surj e'
      exact (extSpace_contravariant_exact_ext_to_ext₃ hS Y _).mpr ⟨φ, rfl⟩
    have hExtRX : ExtZero R X :=
      ExtZero.of_shortExact_left hS (hXY.extZero_right_left.copyRep_left d) hXY.left.extZero
    have hExtRR : ExtZero R R :=
      ExtZero.of_shortExact_right hS (hExtRY.copyRep_right d) hExtRX
    have heulXY : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) =
        -(d : ℤ) := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have hsubH : Subsingleton (X ⟶ Y) := subsingleton_of_forall_eq 0 hhom
      have h1 : Module.finrank k (X ⟶ Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h1, Nat.cast_zero, zero_sub]
    have hdimR : (fun i ↦ (dimVector R i : ℤ)) =
        (fun i ↦ (dimVector X i : ℤ)) -
          eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) •
            (fun i ↦ (dimVector Y i : ℤ)) := by
      funext i
      have hadd := congrFun (dimVector_add_of_shortExact hS
        (fun a ↦ isFinDim_iff.mp (isFinDim_copyRep hYfd d) a) (fun a ↦ isFinDim_iff.mp hXfd a)) i
      change dimVector R i = dimVector (copyRep Y d) i + dimVector X i at hadd
      rw [dimVector_copyRep hYfd d] at hadd
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heulXY, neg_mul, sub_neg_eq_add]
      have haddZ : (dimVector R i : ℤ) = (d : ℤ) * (dimVector Y i : ℤ) + (dimVector X i : ℤ) := by
        exact_mod_cast hadd
      linarith
    have heulR : eulerForm Q (fun i ↦ (dimVector R i : ℤ)) (fun i ↦ (dimVector R i : ℤ)) = 1 := by
      rw [hdimR]
      exact eulerForm_reflection_self_right _ _ heulX heulY heulYX
    have hRexc : IsExceptional R := isExceptional_of_extZero_of_eulerForm_eq_one hRfd hExtRR heulR
    exact (isExceptionalPair_iff Y R).mpr ⟨hXY.right, hRexc, hHomRY, hExtRY⟩
  · rw [hR]
    let d := Module.finrank k (X ⟶ Y)
    let coev := canonicalCoeval hXfd hYfd
    let R := cokernel coev
    have := hmono
    let S := ShortComplex.mk coev (cokernel.π coev) (cokernel.condition coev)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel coev))
        inferInstance inferInstance
    have hRfd : IsFinDim k Q R := (isFinDim_copyRep hYfd d).of_epi (cokernel.π coev)
    let _ : FiniteDimensional k (X ⟶ Y) := finiteDimensional_hom hXfd hYfd
    let b := Module.finBasis k (X ⟶ Y)
    have hcoev_π : ∀ r : Fin d, coev ≫ biproduct.π (fun _ : Fin d ↦ Y) r = b r := fun r ↦
      biproduct.lift_π b r
    have hcoev_inj : ∀ φ : copyRep Y d ⟶ Y, coev ≫ φ = 0 → φ = 0 := fun φ hφ ↦ by
      obtain ⟨a, rfl⟩ := hXY.right.hom_copyRep_left_eq_sum_π h1Y φ
      have hlin : ∑ r : Fin d, a r • b r = 0 := by
        simpa only [Preadditive.comp_sum, Linear.comp_smul, hcoev_π] using hφ
      have ha : ∀ r, a r = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent a hlin
      simp [ha]
    have hcoev_surj : ∀ ψ : X ⟶ Y, ∃ φ : copyRep Y d ⟶ Y, coev ≫ φ = ψ := fun ψ ↦ by
      refine ⟨∑ r : Fin d, b.repr ψ r • biproduct.π (fun _ : Fin d ↦ Y) r, ?_⟩
      simp only [Preadditive.comp_sum, Linear.comp_smul, hcoev_π]
      exact b.sum_repr ψ
    have hHomRY : ∀ f : R ⟶ Y, f = 0 := fun f ↦ by
      have hf0 : cokernel.π coev ≫ f = 0 :=
        hcoev_inj (cokernel.π coev ≫ f) (by rw [← Category.assoc, cokernel.condition, zero_comp])
      exact (cancel_epi (cokernel.π coev)).mp (hf0.trans (comp_zero).symm)
    have hExtRY : ExtZero R Y := by
      rw [extZero_iff_subsingleton]
      refine subsingleton_of_forall_eq 0 fun e ↦ ?_
      have hge : extSpaceMapLeft S.g Y e = 0 := by
        have hsub : Subsingleton (extSpace (copyRep Y d) Y) :=
          (extZero_iff_subsingleton _ _).mp (hXY.right.extZero.copyRep_left d)
        exact Subsingleton.elim _ _
      obtain ⟨ψ, rfl⟩ := (extSpace_contravariant_exact_ext_to_ext₃ hS Y e).mp hge
      obtain ⟨φ, rfl⟩ := hcoev_surj ψ
      exact (extSpace_contravariant_exact_hom_to_ext hS Y _).mpr ⟨φ, rfl⟩
    have hExtRR : ExtZero R R := (hExtRY.copyRep_right d).of_epi_right (cokernel.π coev)
    have heulXY : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) =
        (d : ℤ) := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have hsubE : Subsingleton (extSpace X Y) := (extZero_iff_subsingleton X Y).mp hext
      have h2 : Module.finrank k (extSpace X Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h2, Nat.cast_zero, sub_zero]
    have hdimR : (fun i ↦ (dimVector R i : ℤ)) =
        -((fun i ↦ (dimVector X i : ℤ)) -
          eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) •
            (fun i ↦ (dimVector Y i : ℤ))) := by
      funext i
      have hadd := congrFun (dimVector_add_of_shortExact hS
        (fun a ↦ isFinDim_iff.mp hXfd a) (fun a ↦ isFinDim_iff.mp hRfd a)) i
      change dimVector (copyRep Y d) i = dimVector X i + dimVector R i at hadd
      rw [dimVector_copyRep hYfd d] at hadd
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heulXY]
      have haddZ : (d : ℤ) * (dimVector Y i : ℤ) = (dimVector X i : ℤ) + (dimVector R i : ℤ) := by
        exact_mod_cast hadd
      linarith
    have heulR : eulerForm Q (fun i ↦ (dimVector R i : ℤ)) (fun i ↦ (dimVector R i : ℤ)) = 1 := by
      rw [hdimR, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
      exact eulerForm_reflection_self_right _ _ heulX heulY heulYX
    have hRexc : IsExceptional R := isExceptional_of_extZero_of_eulerForm_eq_one hRfd hExtRR heulR
    exact (isExceptionalPair_iff Y R).mpr ⟨hXY.right, hRexc, hHomRY, hExtRY⟩
  · rw [hR]
    let d := Module.finrank k (X ⟶ Y)
    let coev := canonicalCoeval hXfd hYfd
    let R := kernel coev
    have := hepi
    let S := ShortComplex.mk (kernel.ι coev) coev (kernel.condition coev)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel coev))
        inferInstance inferInstance
    have hRfd : IsFinDim k Q R := hXfd.of_mono (kernel.ι coev)
    let _ : FiniteDimensional k (X ⟶ Y) := finiteDimensional_hom hXfd hYfd
    let b := Module.finBasis k (X ⟶ Y)
    have hcoev_π : ∀ r : Fin d, coev ≫ biproduct.π (fun _ : Fin d ↦ Y) r = b r := fun r ↦
      biproduct.lift_π b r
    have hcoev_surj : ∀ ψ : X ⟶ Y, ∃ φ : copyRep Y d ⟶ Y, coev ≫ φ = ψ := fun ψ ↦ by
      refine ⟨∑ r : Fin d, b.repr ψ r • biproduct.π (fun _ : Fin d ↦ Y) r, ?_⟩
      simp only [Preadditive.comp_sum, Linear.comp_smul, hcoev_π]
      exact b.sum_repr ψ
    have hExtRY : ExtZero R Y := hext.of_mono_left (kernel.ι coev)
    have hHomRY : ∀ f : R ⟶ Y, f = 0 := fun f ↦ by
      have hδ0 : extSpaceConnectingLeft hS Y f = 0 := by
        have hsub : Subsingleton (extSpace (copyRep Y d) Y) :=
          (extZero_iff_subsingleton _ _).mp (hXY.right.extZero.copyRep_left d)
        exact Subsingleton.elim _ _
      obtain ⟨ψ, hψ⟩ := (extSpace_contravariant_exact_hom_to_ext hS Y f).mp hδ0
      obtain ⟨φ, rfl⟩ := hcoev_surj ψ
      rw [← hψ, ← Category.assoc]
      change (S.f ≫ S.g) ≫ φ = 0
      rw [S.zero, zero_comp]
    have hExtRX : ExtZero R X := hXY.left.extZero.of_mono_left (kernel.ι coev)
    have hExtRR : ExtZero R R := by
      rw [extZero_iff_subsingleton]
      refine subsingleton_of_forall_eq 0 fun e ↦ ?_
      have hfe : extSpaceMapRight R S.f e = 0 := by
        have hsub : Subsingleton (extSpace R X) := (extZero_iff_subsingleton R X).mp hExtRX
        exact Subsingleton.elim _ _
      obtain ⟨φ, rfl⟩ := (extSpace_covariant_exact_ext_to_ext₁ hS R e).mp hfe
      rw [hom_copyRep_right_eq_zero hHomRY d φ, map_zero]
    have heulXY : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) =
        (d : ℤ) := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have hsubE : Subsingleton (extSpace X Y) := (extZero_iff_subsingleton X Y).mp hext
      have h2 : Module.finrank k (extSpace X Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h2, Nat.cast_zero, sub_zero]
    have hdimR : (fun i ↦ (dimVector R i : ℤ)) =
        (fun i ↦ (dimVector X i : ℤ)) -
          eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) •
            (fun i ↦ (dimVector Y i : ℤ)) := by
      funext i
      have hadd := congrFun (dimVector_add_of_shortExact hS
        (fun a ↦ isFinDim_iff.mp hRfd a) (fun a ↦ isFinDim_iff.mp (isFinDim_copyRep hYfd d) a)) i
      change dimVector X i = dimVector R i + dimVector (copyRep Y d) i at hadd
      rw [dimVector_copyRep hYfd d] at hadd
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heulXY]
      have haddZ : (dimVector X i : ℤ) = (dimVector R i : ℤ) + (d : ℤ) * (dimVector Y i : ℤ) := by
        exact_mod_cast hadd
      linarith
    have heulR : eulerForm Q (fun i ↦ (dimVector R i : ℤ)) (fun i ↦ (dimVector R i : ℤ)) = 1 := by
      rw [hdimR]
      exact eulerForm_reflection_self_right _ _ heulX heulY heulYX
    have hRexc : IsExceptional R := isExceptional_of_extZero_of_eulerForm_eq_one hRfd hExtRR heulR
    exact (isExceptionalPair_iff Y R).mpr ⟨hXY.right, hRexc, hHomRY, hExtRY⟩

/-- **Numerical Euler Reflection for Left Mutation**: for an exceptional pair `(X, Y)` over a
finite quiver `Q` and an algebraically closed field `k`, the dimension vector of `leftMutation X Y`
equals `± (dim Y - ⟨dim X, dim Y⟩ dim X)`. -/
theorem dimVector_leftMutation_euler_reflection [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    [IsAlgClosed k] {X Y : QuiverRep.{u, v, w, t} k Q} (hXY : IsExceptionalPair X Y) :
    (fun i ↦ (dimVector (leftMutation X Y) i : ℤ)) =
      (fun i ↦ (dimVector Y i : ℤ)) -
        eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) •
          (fun i ↦ (dimVector X i : ℤ)) ∨
    (fun i ↦ (dimVector (leftMutation X Y) i : ℤ)) =
      -((fun i ↦ (dimVector Y i : ℤ)) -
        eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) •
          (fun i ↦ (dimVector X i : ℤ))) := by
  have h1X := hXY.left.finrank_hom_self_eq_one
  have hXfd := hXY.left.isFinDim
  have hYfd := hXY.right.isFinDim
  rcases leftMutation_cases hXY h1X with
    ⟨hhom, hext, hL⟩ | ⟨hhom, _, hL⟩ | ⟨_, hext, hmono, hL⟩ | ⟨_, hext, _, hepi, hL⟩
  · left
    rw [hL]
    have heul0 : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) = 0 := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have _ : Subsingleton (X ⟶ Y) := subsingleton_of_forall_eq 0 hhom
      have _ : Subsingleton (extSpace X Y) := (extZero_iff_subsingleton X Y).mp hext
      have h1 : Module.finrank k (X ⟶ Y) = 0 := Module.finrank_zero_of_subsingleton
      have h2 : Module.finrank k (extSpace X Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h1, h2]; norm_num
    rw [heul0, zero_smul, sub_zero]
  · left
    rw [hL]
    let d := Module.finrank k (extSpace X Y)
    have hS := arrowExtensionComplex_shortExact (copyRep X d) Y
      (canonicalUniversalCocycleLeft hXfd hYfd)
    have heulXY : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) =
        -(d : ℤ) := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have _ : Subsingleton (X ⟶ Y) := subsingleton_of_forall_eq 0 hhom
      have h1 : Module.finrank k (X ⟶ Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h1, Nat.cast_zero, zero_sub]
    funext i
    have hadd := congrFun (dimVector_add_of_shortExact hS
      (fun a ↦ isFinDim_iff.mp hYfd a) (fun a ↦ isFinDim_iff.mp (isFinDim_copyRep hXfd d) a)) i
    change dimVector (arrowExtension (copyRep X d) Y _) i =
      dimVector Y i + dimVector (copyRep X d) i at hadd
    rw [dimVector_copyRep hXfd d] at hadd
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heulXY, neg_mul, sub_neg_eq_add]
    exact_mod_cast hadd
  · left
    rw [hL]
    let d := Module.finrank k (X ⟶ Y)
    let ev := canonicalEval hXfd hYfd
    have := hmono
    let S := ShortComplex.mk ev (cokernel.π ev) (cokernel.condition ev)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ev))
        inferInstance inferInstance
    have hLfd : IsFinDim k Q (cokernel ev) := hYfd.of_epi (cokernel.π ev)
    have heulXY : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) =
        (d : ℤ) := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have _ : Subsingleton (extSpace X Y) := (extZero_iff_subsingleton X Y).mp hext
      have h2 : Module.finrank k (extSpace X Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h2, Nat.cast_zero, sub_zero]
    funext i
    have hadd := congrFun (dimVector_add_of_shortExact hS
      (fun a ↦ isFinDim_iff.mp (isFinDim_copyRep hXfd d) a) (fun a ↦ isFinDim_iff.mp hLfd a)) i
    change dimVector Y i = dimVector (copyRep X d) i + dimVector (cokernel ev) i at hadd
    rw [dimVector_copyRep hXfd d] at hadd
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heulXY]
    have haddZ : (dimVector Y i : ℤ) = (d : ℤ) * (dimVector X i : ℤ) +
        (dimVector (cokernel ev) i : ℤ) := by exact_mod_cast hadd
    linarith
  · right
    rw [hL]
    let d := Module.finrank k (X ⟶ Y)
    let ev := canonicalEval hXfd hYfd
    have := hepi
    let S := ShortComplex.mk (kernel.ι ev) ev (kernel.condition ev)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel ev))
        inferInstance inferInstance
    have hLfd : IsFinDim k Q (kernel ev) := (isFinDim_copyRep hXfd d).of_mono (kernel.ι ev)
    have heulXY : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) =
        (d : ℤ) := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have _ : Subsingleton (extSpace X Y) := (extZero_iff_subsingleton X Y).mp hext
      have h2 : Module.finrank k (extSpace X Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h2, Nat.cast_zero, sub_zero]
    funext i
    have hadd := congrFun (dimVector_add_of_shortExact hS
      (fun a ↦ isFinDim_iff.mp hLfd a) (fun a ↦ isFinDim_iff.mp hYfd a)) i
    change dimVector (copyRep X d) i = dimVector (kernel ev) i + dimVector Y i at hadd
    rw [dimVector_copyRep hXfd d] at hadd
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heulXY]
    have haddZ : (d : ℤ) * (dimVector X i : ℤ) =
        (dimVector (kernel ev) i : ℤ) + (dimVector Y i : ℤ) := by exact_mod_cast hadd
    linarith

/-- **Numerical Euler Reflection for Right Mutation**: for an exceptional pair `(X, Y)` over a
finite quiver `Q` and an algebraically closed field `k`, the dimension vector of `rightMutation X Y`
equals `± (dim X - ⟨dim X, dim Y⟩ dim Y)`. -/
theorem dimVector_rightMutation_euler_reflection [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    [IsAlgClosed k] {X Y : QuiverRep.{u, v, w, t} k Q} (hXY : IsExceptionalPair X Y) :
    (fun i ↦ (dimVector (rightMutation X Y) i : ℤ)) =
      (fun i ↦ (dimVector X i : ℤ)) -
        eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) •
          (fun i ↦ (dimVector Y i : ℤ)) ∨
    (fun i ↦ (dimVector (rightMutation X Y) i : ℤ)) =
      -((fun i ↦ (dimVector X i : ℤ)) -
        eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) •
          (fun i ↦ (dimVector Y i : ℤ))) := by
  have h1Y := hXY.right.finrank_hom_self_eq_one
  have hXfd := hXY.left.isFinDim
  have hYfd := hXY.right.isFinDim
  rcases rightMutation_cases hXY h1Y with
    ⟨hhom, hext, hR⟩ | ⟨hhom, _, hR⟩ | ⟨_, hext, hmono, hR⟩ | ⟨_, hext, _, hepi, hR⟩
  · left
    rw [hR]
    have heul0 : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) = 0 := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have _ : Subsingleton (X ⟶ Y) := subsingleton_of_forall_eq 0 hhom
      have _ : Subsingleton (extSpace X Y) := (extZero_iff_subsingleton X Y).mp hext
      have h1 : Module.finrank k (X ⟶ Y) = 0 := Module.finrank_zero_of_subsingleton
      have h2 : Module.finrank k (extSpace X Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h1, h2]; norm_num
    rw [heul0, zero_smul, sub_zero]
  · left
    rw [hR]
    let d := Module.finrank k (extSpace X Y)
    have hS := arrowExtensionComplex_shortExact X (copyRep Y d)
      (canonicalUniversalCocycleRight hXfd hYfd)
    have heulXY : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) =
        -(d : ℤ) := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have _ : Subsingleton (X ⟶ Y) := subsingleton_of_forall_eq 0 hhom
      have h1 : Module.finrank k (X ⟶ Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h1, Nat.cast_zero, zero_sub]
    funext i
    have hadd := congrFun (dimVector_add_of_shortExact hS
      (fun a ↦ isFinDim_iff.mp (isFinDim_copyRep hYfd d) a) (fun a ↦ isFinDim_iff.mp hXfd a)) i
    change dimVector (arrowExtension X (copyRep Y d) _) i =
      dimVector (copyRep Y d) i + dimVector X i at hadd
    rw [dimVector_copyRep hYfd d] at hadd
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heulXY, neg_mul, sub_neg_eq_add]
    have haddZ : (dimVector (arrowExtension X (copyRep Y d)
          (canonicalUniversalCocycleRight hXfd hYfd)) i : ℤ) =
        (d : ℤ) * (dimVector Y i : ℤ) + (dimVector X i : ℤ) := by exact_mod_cast hadd
    linarith
  · right
    rw [hR]
    let d := Module.finrank k (X ⟶ Y)
    let coev := canonicalCoeval hXfd hYfd
    have := hmono
    let S := ShortComplex.mk coev (cokernel.π coev) (cokernel.condition coev)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel coev))
        inferInstance inferInstance
    have hRfd : IsFinDim k Q (cokernel coev) := (isFinDim_copyRep hYfd d).of_epi (cokernel.π coev)
    have heulXY : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) =
        (d : ℤ) := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have _ : Subsingleton (extSpace X Y) := (extZero_iff_subsingleton X Y).mp hext
      have h2 : Module.finrank k (extSpace X Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h2, Nat.cast_zero, sub_zero]
    funext i
    have hadd := congrFun (dimVector_add_of_shortExact hS
      (fun a ↦ isFinDim_iff.mp hXfd a) (fun a ↦ isFinDim_iff.mp hRfd a)) i
    change dimVector (copyRep Y d) i = dimVector X i + dimVector (cokernel coev) i at hadd
    rw [dimVector_copyRep hYfd d] at hadd
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heulXY]
    have haddZ : (d : ℤ) * (dimVector Y i : ℤ) =
        (dimVector X i : ℤ) + (dimVector (cokernel coev) i : ℤ) := by exact_mod_cast hadd
    linarith
  · left
    rw [hR]
    let d := Module.finrank k (X ⟶ Y)
    let coev := canonicalCoeval hXfd hYfd
    have := hepi
    let S := ShortComplex.mk (kernel.ι coev) coev (kernel.condition coev)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel coev))
        inferInstance inferInstance
    have hRfd : IsFinDim k Q (kernel coev) := hXfd.of_mono (kernel.ι coev)
    have heulXY : eulerForm Q (fun i ↦ (dimVector X i : ℤ)) (fun i ↦ (dimVector Y i : ℤ)) =
        (d : ℤ) := by
      rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXfd hYfd]
      have _ : Subsingleton (extSpace X Y) := (extZero_iff_subsingleton X Y).mp hext
      have h2 : Module.finrank k (extSpace X Y) = 0 := Module.finrank_zero_of_subsingleton
      rw [h2, Nat.cast_zero, sub_zero]
    funext i
    have hadd := congrFun (dimVector_add_of_shortExact hS
      (fun a ↦ isFinDim_iff.mp hRfd a) (fun a ↦ isFinDim_iff.mp (isFinDim_copyRep hYfd d) a)) i
    change dimVector X i = dimVector (kernel coev) i + dimVector (copyRep Y d) i at hadd
    rw [dimVector_copyRep hYfd d] at hadd
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heulXY]
    have haddZ : (dimVector X i : ℤ) =
        (dimVector (kernel coev) i : ℤ) + (d : ℤ) * (dimVector Y i : ℤ) := by exact_mod_cast hadd
    linarith

end Mutations

end TauCeti.QuiverRep
