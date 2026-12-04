/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MatrixFactorization.Koszul.Basic
public import TauCeti.Algebra.Homology.Curved.HomComplex
public import TauCeti.LinearAlgebra.Trace.Projective

/-!
# Projective Supertrace and Non-Zerodivisor Rank Equality for Matrix Factorizations

This module develops the projective supertrace on even cochains and closed endomorphisms of
finite-projective matrix factorizations over a commutative ring `S`, proves its vanishing on odd
boundaries and null-homotopic endomorphisms together with descent to the homotopy category
`HMF(S, w)`, establishes parity-shift negation and biproduct additivity, derives trace and
characteristic-free free-rank equality via localization away from a non-zerodivisor `w`, and
exhibits sharpness at `w = 0` via `koszulBase S`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MatrixFactorization.cochainSupertrace`: even-cochain supertrace
  `str_X(f₀, f₁) = tr_{X₀}(f₀) - tr_{X₁}(f₁)` on degree-zero cochains.
* `PaperLib.MatrixFactorization.supertrace`: projective supertrace `(X ⟶ X) →ₗ[S] S` on closed
  even endomorphisms.
* `PaperLib.MatrixFactorization.HomotopyCategory.supertrace`: descent of `supertrace` to
  `End_{HMF(S, w)}(X)`.
* `PaperLib.MatrixFactorization.localizationAwayX₀EquivX₁`: explicit `Localization.Away w`-linear
  isomorphism `S[w⁻¹] ⊗_S X₀ ≃ₗ[S[w⁻¹]] S[w⁻¹] ⊗_S X₁`.
* `PaperLib.MatrixFactorization.koszulBaseX₀EquivFinOne`,
  `PaperLib.MatrixFactorization.koszulBaseX₁EquivFinZero`: canonical free-module identifications
  `(koszulBase S).obj.X₀ ≃ₗ[S] (Fin 1 → S)` and `(koszulBase S).obj.X₁ ≃ₗ[S] (Fin 0 → S)`.

## Main results

* `PaperLib.MatrixFactorization.cochainSupertrace_oddDifferential_eq_zero`,
  `PaperLib.MatrixFactorization.supertrace_eq_zero_of_mem_nullHomotopic`: vanishing of the
  projective supertrace on odd boundaries and null-homotopic endomorphisms.
* `PaperLib.MatrixFactorization.HomotopyCategory.supertrace_quotientFunctor_map`: agreement of
  `HomotopyCategory.supertrace` with `supertrace` on quotient images.
* `PaperLib.MatrixFactorization.supertrace_parityShift`,
  `PaperLib.MatrixFactorization.supertrace_biprod_map`: parity-shift negation and direct-sum
  additivity.
* `PaperLib.MatrixFactorization.projectiveTrace_id_X₀_eq_X₁`,
  `PaperLib.MatrixFactorization.supertrace_id_eq_zero`,
  `PaperLib.MatrixFactorization.card_eq_of_free_components`: non-zerodivisor identity-trace
  equality, supertrace vanishing on `𝟙 X`, and characteristic-free equal free rank.
* `PaperLib.MatrixFactorization.supertrace_id_koszulBase`,
  `PaperLib.MatrixFactorization.supertrace_id_koszulBase_ne_zero`: sharpness at `w = 0` via
  `koszulBase S`.

## References

* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Springer, Ch. 2, Ch. 17, Ch. 21,
  doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* [C. A. Weibel, *The K-book: an introduction to algebraic K-theory*][Weibel2013] (2013), American
  Mathematical Society, Ch. I--II, ISBN 978-0-8218-9132-2.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct TauCeti.MatrixFactorization
open MatrixFactorization (koszulBase)

namespace PaperLib.MatrixFactorization

/-! ### Projective Supertrace and Non-Zerodivisor Free-Rank Equality -/

section Supertrace

variable {S : Type u} [CommRing S] {w : S}

/-- The **even-cochain supertrace** `str_X(f₀, f₁) = tr_{X₀}(f₀) - tr_{X₁}(f₁)` on degree-zero
cochains of `X : TauCeti.MatrixFactorization S w`, defined using the projective trace on finitely
generated projective `S`-modules. -/
noncomputable def cochainSupertrace (X : TauCeti.MatrixFactorization S w) :
    TauCeti.CurvedDuplex.EvenCochain X.obj X.obj →ₗ[S] S where
  toFun f :=
    LinearMap.projectiveTrace S X.obj.X₀ f.1.hom.hom -
      LinearMap.projectiveTrace S X.obj.X₁ f.2.hom.hom
  map_add' f g := by
    simp only [Prod.fst_add, Prod.snd_add, FGModuleCat.hom_hom_add, map_add]
    abel
  map_smul' r f := by
    simp only [Prod.smul_fst, Prod.smul_snd, FGModuleCat.hom_hom_smul, map_smul,
      RingHom.id_apply, smul_sub]

/-- Definitional unfolding of `cochainSupertrace X` as a function on even cochains. -/
theorem cochainSupertrace_def (X : TauCeti.MatrixFactorization S w) :
    ⇑(cochainSupertrace X) = fun f : TauCeti.CurvedDuplex.EvenCochain X.obj X.obj ↦
      LinearMap.projectiveTrace S X.obj.X₀ f.1.hom.hom -
        LinearMap.projectiveTrace S X.obj.X₁ f.2.hom.hom := by
  unfold cochainSupertrace; rfl

/-- Evaluation formula for `cochainSupertrace X` on an even cochain `f = (f₀, f₁)`. -/
@[grind =] theorem cochainSupertrace_apply (X : TauCeti.MatrixFactorization S w)
    (f : TauCeti.CurvedDuplex.EvenCochain X.obj X.obj) :
    cochainSupertrace X f =
      LinearMap.projectiveTrace S X.obj.X₀ f.1.hom.hom -
        LinearMap.projectiveTrace S X.obj.X₁ f.2.hom.hom :=
  congrFun (cochainSupertrace_def X) f

/-- The **projective supertrace** `str_X : (X ⟶ X) →ₗ[S] S` on closed even endomorphisms of a
finite-projective matrix factorization `X : TauCeti.MatrixFactorization S w`. -/
noncomputable def supertrace (X : TauCeti.MatrixFactorization S w) : (X ⟶ X) →ₗ[S] S where
  toFun f := cochainSupertrace X (f.hom.f₀, f.hom.f₁)
  map_add' f g := by
    rw [ObjectProperty.add_hom, TauCeti.CurvedDuplex.add_f₀, TauCeti.CurvedDuplex.add_f₁,
      ← Prod.mk_add_mk, map_add]
  map_smul' r f := by
    rw [RingHom.id_apply, ObjectProperty.smul_hom, TauCeti.CurvedDuplex.smul_f₀,
      TauCeti.CurvedDuplex.smul_f₁, ← Prod.smul_mk, map_smul]

/-- Definitional unfolding of `supertrace X f` in terms of `cochainSupertrace X`. -/
theorem supertrace_def (X : TauCeti.MatrixFactorization S w) (f : X ⟶ X) :
    supertrace X f = cochainSupertrace X (f.hom.f₀, f.hom.f₁) := by
  unfold supertrace; rfl

/-- Evaluation formula for `supertrace X f` as `tr_{X₀}(f₀) - tr_{X₁}(f₁)`. -/
@[grind =] theorem supertrace_apply (X : TauCeti.MatrixFactorization S w) (f : X ⟶ X) :
    supertrace X f =
      LinearMap.projectiveTrace S X.obj.X₀ f.hom.f₀.hom.hom -
        LinearMap.projectiveTrace S X.obj.X₁ f.hom.f₁.hom.hom := by
  rw [supertrace_def, cochainSupertrace_apply]

/-- **Vanishing of supertrace on odd boundaries**: for every odd cochain `(h₀, h₁)` on `X`, the
supertrace of its boundary `(d₀ ≫ h₁ + h₀ ≫ d₁, d₁ ≫ h₀ + h₁ ≫ d₀)` vanishes by cyclicity of the
projective trace. -/
@[simp↓] theorem cochainSupertrace_oddDifferential_eq_zero (X : TauCeti.MatrixFactorization S w)
    (h : TauCeti.CurvedDuplex.OddCochain X.obj X.obj) :
    cochainSupertrace X (TauCeti.CurvedDuplex.oddDifferential X.obj X.obj h) = 0 := by
  rw [TauCeti.CurvedDuplex.oddDifferential_apply, cochainSupertrace_apply,
    FGModuleCat.hom_hom_add, FGModuleCat.hom_hom_add, FGModuleCat.hom_hom_comp,
    FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp,
    map_add, map_add, LinearMap.projectiveTrace_cyclic X.obj.d₀.hom.hom h.2.hom.hom,
    LinearMap.projectiveTrace_cyclic h.1.hom.hom X.obj.d₁.hom.hom]
  abel

/-- Every null-homotopic endomorphism of `X : TauCeti.MatrixFactorization S w` has projective
supertrace `0`. -/
theorem supertrace_eq_zero_of_mem_nullHomotopic {X : TauCeti.MatrixFactorization S w} {f : X ⟶ X}
    (hf : f ∈ (nullHomotopic (S := S) (w := w)).hom X X) :
    supertrace X f = 0 := by
  rw [mem_nullHomotopic_iff, ← TauCeti.CurvedDuplex.mem_nullHomotopic_iff,
    TauCeti.CurvedDuplex.mem_nullHomotopic_iff_exists_oddDifferential] at hf
  obtain ⟨h, hh⟩ := hf
  rw [supertrace_def, ← hh, cochainSupertrace_oddDifferential_eq_zero]

/-- **Homotopy descent of supertrace**: the projective supertrace `supertrace X` descends to an
`S`-linear functional on `End_{HMF(S, w)}(X) = (quotientFunctor.obj X ⟶ quotientFunctor.obj X)`. -/
noncomputable def HomotopyCategory.supertrace (X : TauCeti.MatrixFactorization S w) :
    ((nullHomotopic (S := S) (w := w)).quotientFunctor.obj X ⟶
      (nullHomotopic (S := S) (w := w)).quotientFunctor.obj X) →ₗ[S] S :=
  have hker :
      (nullHomotopic (S := S) (w := w)).homSubmodule S X X ≤
        LinearMap.ker (PaperLib.MatrixFactorization.supertrace X) :=
    fun f hf ↦ LinearMap.mem_ker.mpr
      (supertrace_eq_zero_of_mem_nullHomotopic
        ((TauCeti.MorphismIdeal.mem_homSubmodule S (nullHomotopic (S := S) (w := w)) f).mp hf))
  Submodule.liftQ ((nullHomotopic (S := S) (w := w)).homSubmodule S X X)
    (PaperLib.MatrixFactorization.supertrace X) hker ∘ₗ
    ((nullHomotopic (S := S) (w := w)).homLinearEquiv S X X).symm.toLinearMap

/-- On the homotopy class of a closed endomorphism `f : X ⟶ X`, `HomotopyCategory.supertrace X`
agrees with `PaperLib.MatrixFactorization.supertrace X f`. -/
@[simp, grind =]
theorem HomotopyCategory.supertrace_quotientFunctor_map (X : TauCeti.MatrixFactorization S w)
    (f : X ⟶ X) :
    HomotopyCategory.supertrace X ((nullHomotopic (S := S) (w := w)).quotientFunctor.map f) =
      PaperLib.MatrixFactorization.supertrace X f := by
  dsimp only [HomotopyCategory.supertrace]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    TauCeti.MorphismIdeal.homLinearEquiv_symm_quotientFunctor_map, Submodule.liftQ_apply]

/-- Parity shift negates the projective supertrace: `str_{X[1]}(f[1]) = -str_X(f)`. -/
@[simp] theorem supertrace_parityShift (X : TauCeti.MatrixFactorization S w) (f : X ⟶ X) :
    supertrace (parityShift.obj X) (parityShift.map f) = -supertrace X f := by
  simp only [supertrace_apply]
  have h0 :
      LinearMap.projectiveTrace S (parityShift.obj X).obj.X₀
          (parityShift.map f).hom.f₀.hom.hom =
        LinearMap.projectiveTrace S X.obj.X₁ f.hom.f₁.hom.hom := rfl
  have h1 :
      LinearMap.projectiveTrace S (parityShift.obj X).obj.X₁
          (parityShift.map f).hom.f₁.hom.hom =
        LinearMap.projectiveTrace S X.obj.X₀ f.hom.f₀.hom.hom := rfl
  rw [h0, h1]
  abel

section BiprodSupertrace

attribute [local instance] HasBinaryBiproducts.of_hasBinaryCoproducts

private lemma projectiveTrace_fgModule_comp_cancel
    {P Q : FGModuleCat.{u} S} [Module.Projective S P] [Module.Projective S Q]
    (f : Q ⟶ P) (g : P ⟶ Q) (u : P ⟶ P) (h : g ≫ f = u) :
    LinearMap.projectiveTrace S Q (f ≫ g).hom.hom =
      LinearMap.projectiveTrace S P u.hom.hom := by
  rw [FGModuleCat.hom_hom_comp, LinearMap.projectiveTrace_cyclic f.hom.hom g.hom.hom,
    ← FGModuleCat.hom_hom_comp, h]

private lemma projectiveTrace_fgModule_biprod_desc
    (P Q : FGModuleCat.{u} S) [Module.Projective S P] [Module.Projective S Q]
    [Module.Projective S (P ⊞ Q : FGModuleCat.{u} S)] (u : P ⟶ P) (v : Q ⟶ Q) :
    LinearMap.projectiveTrace S (P ⊞ Q : FGModuleCat.{u} S)
        (Limits.biprod.desc (u ≫ Limits.biprod.inl) (v ≫ Limits.biprod.inr)).hom.hom =
      LinearMap.projectiveTrace S P u.hom.hom + LinearMap.projectiveTrace S Q v.hom.hom := by
  let fstPQ : P ⊞ Q ⟶ P := Limits.biprod.fst
  let sndPQ : P ⊞ Q ⟶ Q := Limits.biprod.snd
  let uInl : P ⟶ P ⊞ Q := u ≫ Limits.biprod.inl
  let vInr : Q ⟶ P ⊞ Q := v ≫ Limits.biprod.inr
  have hdecomp : Limits.biprod.desc uInl vInr = fstPQ ≫ uInl + sndPQ ≫ vInr := by
    apply Limits.biprod.hom_ext' <;> simp [fstPQ, sndPQ, uInl, vInr]
  have hc1 : LinearMap.projectiveTrace S (P ⊞ Q : FGModuleCat.{u} S) (fstPQ ≫ uInl).hom.hom =
      LinearMap.projectiveTrace S P u.hom.hom :=
    projectiveTrace_fgModule_comp_cancel fstPQ uInl u (by simp [uInl, fstPQ])
  have hc2 : LinearMap.projectiveTrace S (P ⊞ Q : FGModuleCat.{u} S) (sndPQ ≫ vInr).hom.hom =
      LinearMap.projectiveTrace S Q v.hom.hom :=
    projectiveTrace_fgModule_comp_cancel sndPQ vInr v (by simp [vInr, sndPQ])
  rw [show Limits.biprod.desc (u ≫ Limits.biprod.inl) (v ≫ Limits.biprod.inr) =
      fstPQ ≫ uInl + sndPQ ≫ vInr from hdecomp,
    FGModuleCat.hom_hom_add, map_add, hc1, hc2]

/-- Additivity of projective supertrace on direct-sum endomorphisms `f ⊕ g` of `biprod X Y`. -/
@[simp] theorem supertrace_biprod_map (X Y : TauCeti.MatrixFactorization S w)
    (f : X ⟶ X) (g : Y ⟶ Y) :
    supertrace (TauCeti.MatrixFactorization.biprod X Y)
        (biprodDesc (f ≫ biprodInl X Y) (g ≫ biprodInr X Y)) =
      supertrace X f + supertrace Y g := by
  let _ : Module.Projective S (X.obj.X₀ ⊞ Y.obj.X₀ : FGModuleCat.{u} S) :=
    FGModuleCat.projective_biprod S X.obj.X₀ Y.obj.X₀
  let _ : Module.Projective S (X.obj.X₁ ⊞ Y.obj.X₁ : FGModuleCat.{u} S) :=
    FGModuleCat.projective_biprod S X.obj.X₁ Y.obj.X₁
  let inl₀ : X.obj.X₀ ⟶ X.obj.X₀ ⊞ Y.obj.X₀ := (biprodInl X Y).hom.f₀
  let inr₀ : Y.obj.X₀ ⟶ X.obj.X₀ ⊞ Y.obj.X₀ := (biprodInr X Y).hom.f₀
  let inl₁ : X.obj.X₁ ⟶ X.obj.X₁ ⊞ Y.obj.X₁ := (biprodInl X Y).hom.f₁
  let inr₁ : Y.obj.X₁ ⟶ X.obj.X₁ ⊞ Y.obj.X₁ := (biprodInr X Y).hom.f₁
  have hf0 : (biprodDesc (f ≫ biprodInl X Y) (g ≫ biprodInr X Y)).hom.f₀ =
      Limits.biprod.desc (f.hom.f₀ ≫ Limits.biprod.inl) (g.hom.f₀ ≫ Limits.biprod.inr) := by
    refine (biprodDesc_hom_f₀ (f ≫ biprodInl X Y) (g ≫ biprodInr X Y)).trans ?_
    change Limits.biprod.desc (f.hom.f₀ ≫ inl₀) (g.hom.f₀ ≫ inr₀) = _
    rw [show inl₀ = Limits.biprod.inl from biprodInl_hom_f₀ X Y,
      show inr₀ = Limits.biprod.inr from biprodInr_hom_f₀ X Y]
  have hf1 : (biprodDesc (f ≫ biprodInl X Y) (g ≫ biprodInr X Y)).hom.f₁ =
      Limits.biprod.desc (f.hom.f₁ ≫ Limits.biprod.inl) (g.hom.f₁ ≫ Limits.biprod.inr) := by
    refine (biprodDesc_hom_f₁ (f ≫ biprodInl X Y) (g ≫ biprodInr X Y)).trans ?_
    change Limits.biprod.desc (f.hom.f₁ ≫ inl₁) (g.hom.f₁ ≫ inr₁) = _
    rw [show inl₁ = Limits.biprod.inl from biprodInl_hom_f₁ X Y,
      show inr₁ = Limits.biprod.inr from biprodInr_hom_f₁ X Y]
  have ht0 :=
    (congrArg (fun k : X.obj.X₀ ⊞ Y.obj.X₀ ⟶ X.obj.X₀ ⊞ Y.obj.X₀ ↦
      LinearMap.projectiveTrace S (X.obj.X₀ ⊞ Y.obj.X₀ : FGModuleCat.{u} S) k.hom.hom) hf0).trans
    (projectiveTrace_fgModule_biprod_desc X.obj.X₀ Y.obj.X₀ f.hom.f₀ g.hom.f₀)
  have ht1 :=
    (congrArg (fun k : X.obj.X₁ ⊞ Y.obj.X₁ ⟶ X.obj.X₁ ⊞ Y.obj.X₁ ↦
      LinearMap.projectiveTrace S (X.obj.X₁ ⊞ Y.obj.X₁ : FGModuleCat.{u} S) k.hom.hom) hf1).trans
    (projectiveTrace_fgModule_biprod_desc X.obj.X₁ Y.obj.X₁ f.hom.f₁ g.hom.f₁)
  simp only [supertrace_apply]
  exact (congrArg₂ (· - ·) ht0 ht1).trans (by abel)

end BiprodSupertrace

/-- When `w` is a non-zerodivisor in `S`, the projective trace of the identity on `X₀` equals the
projective trace of the identity on `X₁`. -/
theorem projectiveTrace_id_X₀_eq_X₁ (hw : w ∈ nonZeroDivisors S)
    (X : TauCeti.MatrixFactorization S w) :
    LinearMap.projectiveTrace S X.obj.X₀ LinearMap.id =
      LinearMap.projectiveTrace S X.obj.X₁ LinearMap.id := by
  have hstr := supertrace_eq_zero_of_mem_nullHomotopic
    (mem_homotopyAnnihilator_iff.mp (potential_mem_homotopyAnnihilator X))
  rw [map_smul, supertrace_apply, smul_eq_mul] at hstr
  change w * (LinearMap.projectiveTrace S X.obj.X₀ LinearMap.id -
      LinearMap.projectiveTrace S X.obj.X₁ LinearMap.id) = 0 at hstr
  exact sub_eq_zero.mp ((mul_left_mem_nonZeroDivisors_eq_zero_iff hw).mp hstr)

/-- When `w` is a non-zerodivisor in `S`, the projective supertrace of `𝟙 X` vanishes. -/
@[simp] theorem supertrace_id_eq_zero (hw : w ∈ nonZeroDivisors S)
    (X : TauCeti.MatrixFactorization S w) :
    supertrace X (𝟙 X) = 0 := by
  rw [supertrace_apply]
  change LinearMap.projectiveTrace S X.obj.X₀ LinearMap.id -
      LinearMap.projectiveTrace S X.obj.X₁ LinearMap.id = 0
  rw [projectiveTrace_id_X₀_eq_X₁ hw X, sub_self]

private lemma baseChange_invSelf_comp {M N : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (f : M →ₗ[S] N) (g : N →ₗ[S] M)
    (h : g ∘ₗ f = w • LinearMap.id) :
    (IsLocalization.Away.invSelf (S := Localization.Away w) w •
      g.baseChange (Localization.Away w)) ∘ₗ f.baseChange (Localization.Away w) =
      LinearMap.id := by
  have hunit :
      IsLocalization.Away.invSelf (S := Localization.Away w) w *
        algebraMap S (Localization.Away w) w = 1 :=
    (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf w)
  rw [LinearMap.smul_comp, ← LinearMap.baseChange_comp, h, LinearMap.baseChange_smul,
    LinearMap.baseChange_id]
  apply LinearMap.ext
  intro t
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  rw [← algebraMap_smul (Localization.Away w) w t, ← mul_smul, hunit, one_smul]

private lemma baseChange_comp_invSelf {M N : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (f : M →ₗ[S] N) (g : N →ₗ[S] M)
    (h : f ∘ₗ g = w • LinearMap.id) :
    f.baseChange (Localization.Away w) ∘ₗ
      (IsLocalization.Away.invSelf (S := Localization.Away w) w •
        g.baseChange (Localization.Away w)) = LinearMap.id := by
  rw [LinearMap.comp_smul, ← LinearMap.smul_comp]
  exact baseChange_invSelf_comp g f h

/-- Over the localization `Localization.Away w` away from `w`, scalar extension of `d₀` has explicit
two-sided `Localization.Away w`-linear inverse `w⁻¹ • (d₁)_{S[w⁻¹]}`, giving an explicit
`Localization.Away w`-linear isomorphism `S[w⁻¹] ⊗_S X₀ ≃ₗ[S[w⁻¹]] S[w⁻¹] ⊗_S X₁`. -/
noncomputable def localizationAwayX₀EquivX₁ (X : TauCeti.MatrixFactorization S w) :
    (Localization.Away w ⊗[S] X.obj.X₀) ≃ₗ[Localization.Away w]
      (Localization.Away w ⊗[S] X.obj.X₁) :=
  let d0 := X.obj.d₀.hom.hom.baseChange (Localization.Away w)
  let d1 := IsLocalization.Away.invSelf (S := Localization.Away w) w •
    X.obj.d₁.hom.hom.baseChange (Localization.Away w)
  LinearEquiv.ofLinearMap d0 d1
    (baseChange_comp_invSelf X.obj.d₀.hom.hom X.obj.d₁.hom.hom (LinearMap.ext (d₁_comp_d₀_apply X)))
    (baseChange_invSelf_comp X.obj.d₀.hom.hom X.obj.d₁.hom.hom (LinearMap.ext (d₀_comp_d₁_apply X)))

/-- Action of `localizationAwayX₀EquivX₁ X` on pure tensors `a ⊗ₜ[S] x`. -/
@[simp] theorem localizationAwayX₀EquivX₁_tmul (X : TauCeti.MatrixFactorization S w)
    (a : Localization.Away w) (x : X.obj.X₀) :
    localizationAwayX₀EquivX₁ X (a ⊗ₜ[S] x) = a ⊗ₜ[S] X.obj.d₀.hom.hom x := by
  unfold localizationAwayX₀EquivX₁; simp

/-- Action of `(localizationAwayX₀EquivX₁ X).symm` on pure tensors `a ⊗ₜ[S] y`. -/
@[simp] theorem localizationAwayX₀EquivX₁_symm_tmul (X : TauCeti.MatrixFactorization S w)
    (a : Localization.Away w) (y : X.obj.X₁) :
    (localizationAwayX₀EquivX₁ X).symm (a ⊗ₜ[S] y) =
      (a * IsLocalization.Away.invSelf (S := Localization.Away w) w) ⊗ₜ[S] X.obj.d₁.hom.hom y := by
  unfold localizationAwayX₀EquivX₁
  change (IsLocalization.Away.invSelf (S := Localization.Away w) w •
    X.obj.d₁.hom.hom.baseChange (Localization.Away w)) (a ⊗ₜ[S] y) = _
  rw [LinearMap.smul_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_comm]

/-- **Characteristic-free equal free rank for non-zerodivisors**: over a nontrivial commutative ring
`S`, if `w ∈ nonZeroDivisors S` and the components of `X : TauCeti.MatrixFactorization S w` are
finite free with `X₀ ≃ₗ[S] (α → S)` and `X₁ ≃ₗ[S] (β → S)`, then
`Fintype.card α = Fintype.card β`. -/
theorem card_eq_of_free_components [Nontrivial S] (hw : w ∈ nonZeroDivisors S)
    (X : TauCeti.MatrixFactorization S w) {α β : Type*} [Fintype α] [Fintype β]
    (e₀ : X.obj.X₀ ≃ₗ[S] (α → S)) (e₁ : X.obj.X₁ ≃ₗ[S] (β → S)) :
    Fintype.card α = Fintype.card β := by
  classical
  have hnt : Nontrivial (Localization.Away w) :=
    (IsLocalization.toLocalizationMap (.powers w) (Localization.Away w)).nontrivial
      fun h0 ↦ zero_notMem_nonZeroDivisors (Submonoid.powers_le.mpr hw h0)
  let eLoc₀ : (Localization.Away w ⊗[S] X.obj.X₀) ≃ₗ[Localization.Away w]
      (α → Localization.Away w) :=
    (e₀.baseChange S (Localization.Away w) X.obj.X₀ (α → S)).trans
      (TensorProduct.piScalarRight S (Localization.Away w) (Localization.Away w) α)
  let eLoc₁ : (Localization.Away w ⊗[S] X.obj.X₁) ≃ₗ[Localization.Away w]
      (β → Localization.Away w) :=
    (e₁.baseChange S (Localization.Away w) X.obj.X₁ (β → S)).trans
      (TensorProduct.piScalarRight S (Localization.Away w) (Localization.Away w) β)
  exact card_eq_of_linearEquiv (Localization.Away w)
    (eLoc₀.symm.trans ((localizationAwayX₀EquivX₁ X).trans eLoc₁))

end Supertrace

section KoszulBaseSharpness

variable (S : Type u) [CommRing S]

/-- **Sharpness at `w = 0`**: the Koszul base `koszulBase S` at potential `0` satisfies
`supertrace (koszulBase S) (𝟙 (koszulBase S)) = 1` (hence `≠ 0` whenever `S` is nontrivial). -/
@[simp] theorem supertrace_id_koszulBase :
    supertrace (koszulBase S) (𝟙 (koszulBase S)) = 1 := by
  rw [supertrace_apply]
  change LinearMap.projectiveTrace S S LinearMap.id -
      LinearMap.projectiveTrace S PUnit LinearMap.id = 1
  rw [LinearMap.projectiveTrace_self_apply, LinearMap.id_apply,
    LinearMap.projectiveTrace_eq_zero_of_subsingleton, sub_zero]

/-- Over a nontrivial commutative ring `S`, `supertrace (koszulBase S) (𝟙 (koszulBase S)) ≠ 0`,
demonstrating sharpness of the `w ∈ nonZeroDivisors S` hypothesis in `supertrace_id_eq_zero`. -/
theorem supertrace_id_koszulBase_ne_zero [Nontrivial S] :
    supertrace (koszulBase S) (𝟙 (koszulBase S)) ≠ 0 := by
  rw [supertrace_id_koszulBase]
  exact one_ne_zero

/-- Explicit `S`-linear isomorphism `(koszulBase S).obj.X₀ ≃ₗ[S] (Fin 1 → S)` exhibiting even free
rank `1` at `w = 0`. -/
def koszulBaseX₀EquivFinOne :
    (koszulBase S).obj.X₀ ≃ₗ[S] (Fin 1 → S) :=
  (LinearEquiv.funUnique (Fin 1) S S).symm

/-- Evaluation of `koszulBaseX₀EquivFinOne S` at an element `x : (koszulBase S).obj.X₀` and
index `i : Fin 1`. -/
@[simp↓] theorem koszulBaseX₀EquivFinOne_apply (x : (koszulBase S).obj.X₀) (i : Fin 1) :
    koszulBaseX₀EquivFinOne S x i = x := by
  unfold koszulBaseX₀EquivFinOne; rfl

/-- Evaluation of `(koszulBaseX₀EquivFinOne S).symm` on `f : Fin 1 → S`. -/
@[simp↓] theorem koszulBaseX₀EquivFinOne_symm_apply (f : Fin 1 → S) :
    (koszulBaseX₀EquivFinOne S).symm f = f 0 := by
  unfold koszulBaseX₀EquivFinOne; rfl

/-- Explicit `S`-linear isomorphism `(koszulBase S).obj.X₁ ≃ₗ[S] (Fin 0 → S)` exhibiting odd free
rank `0` at `w = 0`, contrasting with `card_eq_of_free_components` for non-zerodivisors. -/
def koszulBaseX₁EquivFinZero :
    (koszulBase S).obj.X₁ ≃ₗ[S] (Fin 0 → S) :=
  LinearEquiv.ofSubsingleton (R := S) PUnit (Fin 0 → S)

/-- Evaluation of `(koszulBaseX₁EquivFinZero S).symm` on `g : Fin 0 → S`. -/
@[simp↓] theorem koszulBaseX₁EquivFinZero_symm_apply (g : Fin 0 → S) :
    (koszulBaseX₁EquivFinZero S).symm g = (PUnit.unit : PUnit) := by
  unfold koszulBaseX₁EquivFinZero; rfl

end KoszulBaseSharpness

-- Sanity checks on `ℤ`: zero supertrace for `rankOne 2 2` at `w = 4` vs unit supertrace at `w = 0`.
example : supertrace (rankOne (2 : ℤ) 2 (by ring : (2 : ℤ) * 2 = 4))
    (𝟙 (rankOne (2 : ℤ) 2 (by ring : (2 : ℤ) * 2 = 4))) = 0 :=
  supertrace_id_eq_zero (mem_nonZeroDivisors_iff_ne_zero.mpr (by decide)) _

example : supertrace (koszulBase ℤ) (𝟙 (koszulBase ℤ)) ≠ 0 :=
  supertrace_id_koszulBase_ne_zero ℤ

end PaperLib.MatrixFactorization
