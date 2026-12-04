/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.AbsoluteSum.AbsoluteSum
public import PaperLib.Analysis.Normed.AbsoluteSum.Classification

/-!
# Absolute Summands of Normed Spaces and the Real $\ell_1$–$\ell_\infty$ Isometry

This module formalizes absolute summands of normed spaces—including general absolute summands,
type $1$, type $2$, and type $\infty$ absolute summands, and $L$- and $M$-summands—together with
their unfolding characterizations, transport under linear isometric equivalences, completeness
transfer from ambient Banach spaces, canonical constructors, implication bridges, nontrivial
positive and negative witnesses, and the canonical linear isometric equivalence
$\mathbb{R} \oplus_1 \mathbb{R} \simeq_{\mathrm{li}} \mathbb{R} \oplus_\infty \mathbb{R}$.

## Main declarations

* `PaperLib.BishopPhelpsBollobas.IsAbsoluteSummandWith`,
  `PaperLib.BishopPhelpsBollobas.IsAbsoluteSummand`,
  `PaperLib.BishopPhelpsBollobas.IsTypeOneAbsoluteSummand`,
  `PaperLib.BishopPhelpsBollobas.IsTypeTwoAbsoluteSummand`,
  `PaperLib.BishopPhelpsBollobas.IsTypeInftyAbsoluteSummand`,
  `PaperLib.BishopPhelpsBollobas.IsLSummand`, `PaperLib.BishopPhelpsBollobas.IsMSummand`:
  predicates expressing that a normed space $W$ is an absolute summand (of a specified norm,
  Payá type, or $L$/$M$-type) of a normed space $X$, together with unfolding lemmas,
  `.congr` / `_congr_iff` invariance under linear isometric equivalences, `.completeSpace_right`
  completeness transfer, and `.nonempty_linearIsometry` linear isometric embeddings.
* `PaperLib.BishopPhelpsBollobas.isAbsoluteSummandWith_absoluteSum`,
  `PaperLib.BishopPhelpsBollobas.isAbsoluteSummandWith_self`,
  `PaperLib.BishopPhelpsBollobas.isLSummand_self`, `PaperLib.BishopPhelpsBollobas.isMSummand_self`,
  `PaperLib.BishopPhelpsBollobas.isTypeOneAbsoluteSummand_self`,
  `PaperLib.BishopPhelpsBollobas.isTypeTwoAbsoluteSummand_self`,
  `PaperLib.BishopPhelpsBollobas.isTypeInftyAbsoluteSummand_self`,
  `PaperLib.BishopPhelpsBollobas.isAbsoluteSummand_self`,
  `PaperLib.BishopPhelpsBollobas.IsLSummand.isTypeOneAbsoluteSummand`,
  `PaperLib.BishopPhelpsBollobas.IsMSummand.isTypeInftyAbsoluteSummand`,
  `PaperLib.BishopPhelpsBollobas.IsTypeOneAbsoluteSummand.isAbsoluteSummand`,
  `PaperLib.BishopPhelpsBollobas.IsTypeTwoAbsoluteSummand.isAbsoluteSummand`,
  `PaperLib.BishopPhelpsBollobas.IsTypeInftyAbsoluteSummand.isAbsoluteSummand`:
  canonical constructors and implication bridges.
* `PaperLib.BishopPhelpsBollobas.isLSummand_l1_real`,
  `PaperLib.BishopPhelpsBollobas.isMSummand_linfty_real`,
  `PaperLib.BishopPhelpsBollobas.isTypeTwoAbsoluteSummand_l2_real`,
  `PaperLib.BishopPhelpsBollobas.not_isAbsoluteSummandWith_real_l1`,
  `PaperLib.BishopPhelpsBollobas.not_isAbsoluteSummand_real_l1`,
  `PaperLib.BishopPhelpsBollobas.not_isTypeOneAbsoluteSummand_real_l1`,
  `PaperLib.BishopPhelpsBollobas.not_isTypeTwoAbsoluteSummand_real_l1`,
  `PaperLib.BishopPhelpsBollobas.not_isTypeInftyAbsoluteSummand_real_l1`,
  `PaperLib.BishopPhelpsBollobas.not_isLSummand_real_l1`,
  `PaperLib.BishopPhelpsBollobas.not_isMSummand_real_l1`:
  nontrivial positive and negative witnesses on $\mathbb{R}$ and two-dimensional real absolute sums.
* `PaperLib.BishopPhelpsBollobas.AbsoluteSum.l1EquivLinftyReal`:
  the canonical linear isometric equivalence
  $\mathbb{R} \oplus_1 \mathbb{R} \simeq_{\mathrm{li}} \mathbb{R} \oplus_\infty \mathbb{R}$.
-/

public section

namespace PaperLib.BishopPhelpsBollobas

universe u

section AbsoluteSummands

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]

/-- A normed space `W` is an *`a`-absolute summand* of `X` if $X \cong W \oplus_a Z$ isometrically
over `𝕜` for some normed space `Z`. -/
@[expose] def IsAbsoluteSummandWith (a : AbsoluteNorm) (X W : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] : Prop :=
  ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z),
    Nonempty (X ≃ₗᵢ[𝕜] AbsoluteSum a W Z)

/-- A normed space `W` is an *absolute summand* of `X` if $X \cong W \oplus_a Z$ isometrically
over `𝕜` for some absolute norm `a` and some normed space `Z`. -/
@[expose] def IsAbsoluteSummand (X W : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] : Prop :=
  ∃ a : AbsoluteNorm, IsAbsoluteSummandWith 𝕜 a X W

/-- A normed space `W` is a *type $1$ absolute summand* of `X` if $X \cong W \oplus_a Z$
isometrically over `𝕜` for some type $1$ absolute norm `a` and some normed space `Z`. -/
@[expose] def IsTypeOneAbsoluteSummand (X W : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] : Prop :=
  ∃ a : AbsoluteNorm, a.IsTypeOne ∧ IsAbsoluteSummandWith 𝕜 a X W

/-- A normed space `W` is a *type $2$ absolute summand* of `X` if $X \cong W \oplus_a Z$
isometrically over `𝕜` for some type $2$ absolute norm `a` and some normed space `Z`. -/
@[expose] def IsTypeTwoAbsoluteSummand (X W : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] : Prop :=
  ∃ a : AbsoluteNorm, a.IsTypeTwo ∧ IsAbsoluteSummandWith 𝕜 a X W

/-- A normed space `W` is a *type $\infty$ absolute summand* of `X` if $X \cong W \oplus_a Z$
isometrically over `𝕜` for some type $\infty$ absolute norm `a` and some normed space `Z`. -/
@[expose] def IsTypeInftyAbsoluteSummand (X W : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] : Prop :=
  ∃ a : AbsoluteNorm, a.IsTypeInfty ∧ IsAbsoluteSummandWith 𝕜 a X W

/-- A normed space `W` is an *$L$-summand* of `X` if $X \cong W \oplus_1 Z$ isometrically over `𝕜`
for some normed space `Z`. -/
@[expose] def IsLSummand (X W : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] : Prop :=
  IsAbsoluteSummandWith 𝕜 AbsoluteNorm.l1 X W

/-- A normed space `W` is an *$M$-summand* of `X` if $X \cong W \oplus_\infty Z$ isometrically over
`𝕜` for some normed space `Z`. -/
@[expose] def IsMSummand (X W : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W] : Prop :=
  IsAbsoluteSummandWith 𝕜 AbsoluteNorm.linfty X W

variable {𝕜}

section Unfolding

variable {X W : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

lemma isAbsoluteSummandWith_iff {a : AbsoluteNorm} :
    IsAbsoluteSummandWith 𝕜 a X W ↔
      ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z),
        Nonempty (X ≃ₗᵢ[𝕜] AbsoluteSum a W Z) :=
  Iff.rfl

lemma isAbsoluteSummand_iff :
    IsAbsoluteSummand 𝕜 X W ↔ ∃ a : AbsoluteNorm, IsAbsoluteSummandWith 𝕜 a X W :=
  Iff.rfl

lemma isTypeOneAbsoluteSummand_iff :
    IsTypeOneAbsoluteSummand 𝕜 X W ↔
      ∃ a : AbsoluteNorm, a.IsTypeOne ∧ IsAbsoluteSummandWith 𝕜 a X W :=
  Iff.rfl

lemma isTypeTwoAbsoluteSummand_iff :
    IsTypeTwoAbsoluteSummand 𝕜 X W ↔
      ∃ a : AbsoluteNorm, a.IsTypeTwo ∧ IsAbsoluteSummandWith 𝕜 a X W :=
  Iff.rfl

lemma isTypeInftyAbsoluteSummand_iff :
    IsTypeInftyAbsoluteSummand 𝕜 X W ↔
      ∃ a : AbsoluteNorm, a.IsTypeInfty ∧ IsAbsoluteSummandWith 𝕜 a X W :=
  Iff.rfl

@[simp]
lemma isLSummand_iff :
    IsLSummand 𝕜 X W ↔ IsAbsoluteSummandWith 𝕜 AbsoluteNorm.l1 X W :=
  Iff.rfl

@[simp]
lemma isMSummand_iff :
    IsMSummand 𝕜 X W ↔ IsAbsoluteSummandWith 𝕜 AbsoluteNorm.linfty X W :=
  Iff.rfl

end Unfolding

section Congruence

variable {X X' W W' : Type u}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X']
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup W'] [NormedSpace 𝕜 W']

lemma IsAbsoluteSummandWith.congr {a : AbsoluteNorm}
    (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W') (h : IsAbsoluteSummandWith 𝕜 a X W) :
    IsAbsoluteSummandWith 𝕜 a X' W' := by
  rcases h with ⟨Z, hZ₁, hZ₂, ⟨e⟩⟩
  refine ⟨Z, hZ₁, hZ₂, ⟨eX.symm.trans (e.trans
    (AbsoluteSum.congrLinearIsometryEquiv a eW (LinearIsometryEquiv.refl 𝕜 Z)))⟩⟩

lemma isAbsoluteSummandWith_congr_iff {a : AbsoluteNorm}
    (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W') :
    IsAbsoluteSummandWith 𝕜 a X W ↔ IsAbsoluteSummandWith 𝕜 a X' W' :=
  ⟨fun h ↦ h.congr eX eW, fun h ↦ h.congr eX.symm eW.symm⟩

lemma IsAbsoluteSummand.congr (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W')
    (h : IsAbsoluteSummand 𝕜 X W) : IsAbsoluteSummand 𝕜 X' W' :=
  let ⟨a, ha⟩ := h; ⟨a, ha.congr eX eW⟩

lemma isAbsoluteSummand_congr_iff (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W') :
    IsAbsoluteSummand 𝕜 X W ↔ IsAbsoluteSummand 𝕜 X' W' :=
  ⟨fun h ↦ h.congr eX eW, fun h ↦ h.congr eX.symm eW.symm⟩

lemma IsTypeOneAbsoluteSummand.congr (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W')
    (h : IsTypeOneAbsoluteSummand 𝕜 X W) : IsTypeOneAbsoluteSummand 𝕜 X' W' :=
  let ⟨a, ha₁, ha₂⟩ := h; ⟨a, ha₁, ha₂.congr eX eW⟩

lemma isTypeOneAbsoluteSummand_congr_iff (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W') :
    IsTypeOneAbsoluteSummand 𝕜 X W ↔ IsTypeOneAbsoluteSummand 𝕜 X' W' :=
  ⟨fun h ↦ h.congr eX eW, fun h ↦ h.congr eX.symm eW.symm⟩

lemma IsTypeTwoAbsoluteSummand.congr (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W')
    (h : IsTypeTwoAbsoluteSummand 𝕜 X W) : IsTypeTwoAbsoluteSummand 𝕜 X' W' :=
  let ⟨a, ha₁, ha₂⟩ := h; ⟨a, ha₁, ha₂.congr eX eW⟩

lemma isTypeTwoAbsoluteSummand_congr_iff (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W') :
    IsTypeTwoAbsoluteSummand 𝕜 X W ↔ IsTypeTwoAbsoluteSummand 𝕜 X' W' :=
  ⟨fun h ↦ h.congr eX eW, fun h ↦ h.congr eX.symm eW.symm⟩

lemma IsTypeInftyAbsoluteSummand.congr (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W')
    (h : IsTypeInftyAbsoluteSummand 𝕜 X W) : IsTypeInftyAbsoluteSummand 𝕜 X' W' :=
  let ⟨a, ha₁, ha₂⟩ := h; ⟨a, ha₁, ha₂.congr eX eW⟩

lemma isTypeInftyAbsoluteSummand_congr_iff (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W') :
    IsTypeInftyAbsoluteSummand 𝕜 X W ↔ IsTypeInftyAbsoluteSummand 𝕜 X' W' :=
  ⟨fun h ↦ h.congr eX eW, fun h ↦ h.congr eX.symm eW.symm⟩

lemma IsLSummand.congr (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W') (h : IsLSummand 𝕜 X W) :
    IsLSummand 𝕜 X' W' :=
  IsAbsoluteSummandWith.congr eX eW h

lemma isLSummand_congr_iff (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W') :
    IsLSummand 𝕜 X W ↔ IsLSummand 𝕜 X' W' :=
  isAbsoluteSummandWith_congr_iff eX eW

lemma IsMSummand.congr (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W') (h : IsMSummand 𝕜 X W) :
    IsMSummand 𝕜 X' W' :=
  IsAbsoluteSummandWith.congr eX eW h

lemma isMSummand_congr_iff (eX : X ≃ₗᵢ[𝕜] X') (eW : W ≃ₗᵢ[𝕜] W') :
    IsMSummand 𝕜 X W ↔ IsMSummand 𝕜 X' W' :=
  isAbsoluteSummandWith_congr_iff eX eW

end Congruence

section Completeness

variable {X W : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Every `a`-absolute summand `W` of a Banach space `X` is complete. -/
lemma IsAbsoluteSummandWith.completeSpace_right {a : AbsoluteNorm} [CompleteSpace X]
    (h : IsAbsoluteSummandWith 𝕜 a X W) : CompleteSpace W := by
  rcases h with ⟨Z, _, _, ⟨e⟩⟩
  let u : X ≃ᵤ AbsoluteSum a W Z :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.isometry.uniformContinuous
      uniformContinuous_invFun := e.symm.isometry.uniformContinuous }
  have hcomp : CompleteSpace (AbsoluteSum a W Z) := u.completeSpace_iff.mp inferInstance
  exact @AbsoluteSum.completeSpace_left a W Z _ _ hcomp

/-- Every absolute summand `W` of a Banach space `X` is complete. -/
lemma IsAbsoluteSummand.completeSpace_right [CompleteSpace X]
    (h : IsAbsoluteSummand 𝕜 X W) : CompleteSpace W :=
  let ⟨_, ha⟩ := h; ha.completeSpace_right

/-- Every type-$1$ absolute summand `W` of a Banach space `X` is complete. -/
lemma IsTypeOneAbsoluteSummand.completeSpace_right [CompleteSpace X]
    (h : IsTypeOneAbsoluteSummand 𝕜 X W) : CompleteSpace W :=
  let ⟨_, _, ha⟩ := h; ha.completeSpace_right

/-- Every type-$2$ absolute summand `W` of a Banach space `X` is complete. -/
lemma IsTypeTwoAbsoluteSummand.completeSpace_right [CompleteSpace X]
    (h : IsTypeTwoAbsoluteSummand 𝕜 X W) : CompleteSpace W :=
  let ⟨_, _, ha⟩ := h; ha.completeSpace_right

/-- Every type-$\infty$ absolute summand `W` of a Banach space `X` is complete. -/
lemma IsTypeInftyAbsoluteSummand.completeSpace_right [CompleteSpace X]
    (h : IsTypeInftyAbsoluteSummand 𝕜 X W) : CompleteSpace W :=
  let ⟨_, _, ha⟩ := h; ha.completeSpace_right

/-- Every $L$-summand `W` of a Banach space `X` is complete. -/
lemma IsLSummand.completeSpace_right [CompleteSpace X]
    (h : IsLSummand 𝕜 X W) : CompleteSpace W :=
  IsAbsoluteSummandWith.completeSpace_right h

/-- Every $M$-summand `W` of a Banach space `X` is complete. -/
lemma IsMSummand.completeSpace_right [CompleteSpace X]
    (h : IsMSummand 𝕜 X W) : CompleteSpace W :=
  IsAbsoluteSummandWith.completeSpace_right h

end Completeness

section Embedding

variable {X W : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- If `W` is an `a`-absolute summand of `X`, then `W` embeds linearly and isometrically into
`X`. -/
lemma IsAbsoluteSummandWith.nonempty_linearIsometry {a : AbsoluteNorm}
    (h : IsAbsoluteSummandWith 𝕜 a X W) : Nonempty (W →ₗᵢ[𝕜] X) := by
  rcases h with ⟨Z, _, _, ⟨e⟩⟩
  let ι : W →ₗᵢ[𝕜] AbsoluteSum a W Z :=
    { toLinearMap :=
        { toFun := fun w ↦ AbsoluteSum.mk a w 0
          map_add' := fun _ _ ↦ by ext <;> simp
          map_smul' := fun _ _ ↦ by ext <;> simp }
      norm_map' := fun w ↦ AbsoluteSum.norm_mk_zero w }
  exact ⟨e.symm.toLinearIsometry.comp ι⟩

/-- If `W` is an absolute summand of `X`, then `W` embeds linearly and isometrically into `X`. -/
lemma IsAbsoluteSummand.nonempty_linearIsometry (h : IsAbsoluteSummand 𝕜 X W) :
    Nonempty (W →ₗᵢ[𝕜] X) :=
  let ⟨_, ha⟩ := h; ha.nonempty_linearIsometry

end Embedding

section ConstructorsAndImplications

/-- The first factor `W` is an `a`-absolute summand of `AbsoluteSum a W Z`. -/
lemma isAbsoluteSummandWith_absoluteSum (a : AbsoluteNorm) (W Z : Type u)
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    IsAbsoluteSummandWith 𝕜 a (AbsoluteSum a W Z) W :=
  ⟨Z, inferInstance, inferInstance, ⟨LinearIsometryEquiv.refl 𝕜 (AbsoluteSum a W Z)⟩⟩

/-- Every normed space `X` is an `a`-absolute summand of itself for every absolute norm `a`,
taking the zero submodule `⊥ : Submodule 𝕜 X` as complementary summand. -/
lemma isAbsoluteSummandWith_self (a : AbsoluteNorm) (X : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsAbsoluteSummandWith 𝕜 a X X := by
  refine ⟨↥(⊥ : Submodule 𝕜 X), inferInstance, inferInstance, ⟨?_⟩⟩
  refine
    { toLinearEquiv :=
        { toFun := fun x ↦ AbsoluteSum.mk a x 0
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp
          invFun := AbsoluteSum.fst
          left_inv := fun _ ↦ rfl
          right_inv := fun p ↦ AbsoluteSum.ext rfl (Subsingleton.elim _ _) }
      norm_map' := fun x ↦ AbsoluteSum.norm_mk_zero x }

/-- Every normed space `X` is an $L$-summand of itself. -/
lemma isLSummand_self (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsLSummand 𝕜 X X :=
  isAbsoluteSummandWith_self AbsoluteNorm.l1 X

/-- Every normed space `X` is an $M$-summand of itself. -/
lemma isMSummand_self (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsMSummand 𝕜 X X :=
  isAbsoluteSummandWith_self AbsoluteNorm.linfty X

section Implications

variable {X W : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Every $L$-summand is a type $1$ absolute summand. -/
lemma IsLSummand.isTypeOneAbsoluteSummand (h : IsLSummand 𝕜 X W) :
    IsTypeOneAbsoluteSummand 𝕜 X W :=
  ⟨AbsoluteNorm.l1, AbsoluteNorm.isTypeOne_l1, h⟩

/-- Every $M$-summand is a type $\infty$ absolute summand. -/
lemma IsMSummand.isTypeInftyAbsoluteSummand (h : IsMSummand 𝕜 X W) :
    IsTypeInftyAbsoluteSummand 𝕜 X W :=
  ⟨AbsoluteNorm.linfty, AbsoluteNorm.isTypeInfty_linfty, h⟩

/-- Every type $1$ absolute summand is an absolute summand. -/
lemma IsTypeOneAbsoluteSummand.isAbsoluteSummand (h : IsTypeOneAbsoluteSummand 𝕜 X W) :
    IsAbsoluteSummand 𝕜 X W :=
  let ⟨a, _, ha⟩ := h; ⟨a, ha⟩

/-- Every type $2$ absolute summand is an absolute summand. -/
lemma IsTypeTwoAbsoluteSummand.isAbsoluteSummand (h : IsTypeTwoAbsoluteSummand 𝕜 X W) :
    IsAbsoluteSummand 𝕜 X W :=
  let ⟨a, _, ha⟩ := h; ⟨a, ha⟩

/-- Every type $\infty$ absolute summand is an absolute summand. -/
lemma IsTypeInftyAbsoluteSummand.isAbsoluteSummand (h : IsTypeInftyAbsoluteSummand 𝕜 X W) :
    IsAbsoluteSummand 𝕜 X W :=
  let ⟨a, _, ha⟩ := h; ⟨a, ha⟩

end Implications

/-- Every normed space `X` is a type $1$ absolute summand of itself. -/
lemma isTypeOneAbsoluteSummand_self (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsTypeOneAbsoluteSummand 𝕜 X X :=
  (isLSummand_self X).isTypeOneAbsoluteSummand

/-- Every normed space `X` is a type $2$ absolute summand of itself. -/
lemma isTypeTwoAbsoluteSummand_self (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsTypeTwoAbsoluteSummand 𝕜 X X :=
  ⟨AbsoluteNorm.l2, AbsoluteNorm.isTypeTwo_l2, isAbsoluteSummandWith_self AbsoluteNorm.l2 X⟩

/-- Every normed space `X` is a type $\infty$ absolute summand of itself. -/
lemma isTypeInftyAbsoluteSummand_self (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsTypeInftyAbsoluteSummand 𝕜 X X :=
  (isMSummand_self X).isTypeInftyAbsoluteSummand

/-- Every normed space `X` is an absolute summand of itself. -/
lemma isAbsoluteSummand_self (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsAbsoluteSummand 𝕜 X X :=
  (isTypeOneAbsoluteSummand_self X).isAbsoluteSummand

end ConstructorsAndImplications

end AbsoluteSummands

section Witnesses

/-- $\mathbb{R}$ is a proper $L$-summand of $\mathbb{R} \oplus_1 \mathbb{R}$. -/
theorem isLSummand_l1_real : IsLSummand ℝ (AbsoluteSum AbsoluteNorm.l1 ℝ ℝ) ℝ :=
  isAbsoluteSummandWith_absoluteSum AbsoluteNorm.l1 ℝ ℝ

/-- $\mathbb{R}$ is a proper $M$-summand of $\mathbb{R} \oplus_\infty \mathbb{R}$. -/
theorem isMSummand_linfty_real : IsMSummand ℝ (AbsoluteSum AbsoluteNorm.linfty ℝ ℝ) ℝ :=
  isAbsoluteSummandWith_absoluteSum AbsoluteNorm.linfty ℝ ℝ

/-- $\mathbb{R}$ is a proper type $2$ absolute summand of $\mathbb{R} \oplus_2 \mathbb{R}$. -/
theorem isTypeTwoAbsoluteSummand_l2_real :
    IsTypeTwoAbsoluteSummand ℝ (AbsoluteSum AbsoluteNorm.l2 ℝ ℝ) ℝ :=
  ⟨AbsoluteNorm.l2, AbsoluteNorm.isTypeTwo_l2,
    isAbsoluteSummandWith_absoluteSum AbsoluteNorm.l2 ℝ ℝ⟩

/-- $\mathbb{R} \oplus_1 \mathbb{R}$ is not an `a`-absolute summand of $\mathbb{R}$ for any `a`. -/
theorem not_isAbsoluteSummandWith_real_l1 (a : AbsoluteNorm) :
    ¬ IsAbsoluteSummandWith ℝ a ℝ (AbsoluteSum AbsoluteNorm.l1 ℝ ℝ) := by
  rintro ⟨Z, _, _, ⟨e⟩⟩
  let e₁ : AbsoluteSum AbsoluteNorm.l1 ℝ ℝ := AbsoluteSum.mk AbsoluteNorm.l1 1 0
  let e₂ : AbsoluteSum AbsoluteNorm.l1 ℝ ℝ := AbsoluteSum.mk AbsoluteNorm.l1 0 1
  let r₁ : ℝ := e.symm (AbsoluteSum.mk a e₁ 0)
  let r₂ : ℝ := e.symm (AbsoluteSum.mk a e₂ 0)
  have hlin : AbsoluteSum.mk a (r₂ • e₁ - r₁ • e₂) (0 : Z) =
      r₂ • AbsoluteSum.mk a e₁ 0 - r₁ • AbsoluteSum.mk a e₂ 0 := by
    ext <;> simp
  have hzero : e.symm (AbsoluteSum.mk a (r₂ • e₁ - r₁ • e₂) (0 : Z)) = 0 := by
    rw [hlin, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hmk : AbsoluteSum.mk a (r₂ • e₁ - r₁ • e₂) (0 : Z) = 0 :=
    e.symm.injective (by simpa using hzero)
  have hr₁ : r₁ = 0 := by
    have h := congrArg (fun p ↦ p.fst.snd) hmk
    simpa [e₁, e₂] using h
  have he₁ : AbsoluteSum.mk a e₁ (0 : Z) = 0 :=
    e.symm.injective (by simpa [r₁] using hr₁)
  have h10 : (1 : ℝ) = 0 := by
    simpa [e₁] using congrArg (fun p ↦ p.fst.fst) he₁
  exact one_ne_zero h10

/-- $\mathbb{R} \oplus_1 \mathbb{R}$ is not an absolute summand of $\mathbb{R}$. -/
theorem not_isAbsoluteSummand_real_l1 :
    ¬ IsAbsoluteSummand ℝ ℝ (AbsoluteSum AbsoluteNorm.l1 ℝ ℝ) :=
  fun ⟨a, ha⟩ ↦ not_isAbsoluteSummandWith_real_l1 a ha

/-- $\mathbb{R} \oplus_1 \mathbb{R}$ is not a type $1$ absolute summand of $\mathbb{R}$. -/
theorem not_isTypeOneAbsoluteSummand_real_l1 :
    ¬ IsTypeOneAbsoluteSummand ℝ ℝ (AbsoluteSum AbsoluteNorm.l1 ℝ ℝ) :=
  fun h ↦ not_isAbsoluteSummand_real_l1 h.isAbsoluteSummand

/-- $\mathbb{R} \oplus_1 \mathbb{R}$ is not a type $2$ absolute summand of $\mathbb{R}$. -/
theorem not_isTypeTwoAbsoluteSummand_real_l1 :
    ¬ IsTypeTwoAbsoluteSummand ℝ ℝ (AbsoluteSum AbsoluteNorm.l1 ℝ ℝ) :=
  fun h ↦ not_isAbsoluteSummand_real_l1 h.isAbsoluteSummand

/-- $\mathbb{R} \oplus_1 \mathbb{R}$ is not a type $\infty$ absolute summand of $\mathbb{R}$. -/
theorem not_isTypeInftyAbsoluteSummand_real_l1 :
    ¬ IsTypeInftyAbsoluteSummand ℝ ℝ (AbsoluteSum AbsoluteNorm.l1 ℝ ℝ) :=
  fun h ↦ not_isAbsoluteSummand_real_l1 h.isAbsoluteSummand

/-- $\mathbb{R} \oplus_1 \mathbb{R}$ is not an $L$-summand of $\mathbb{R}$. -/
theorem not_isLSummand_real_l1 :
    ¬ IsLSummand ℝ ℝ (AbsoluteSum AbsoluteNorm.l1 ℝ ℝ) :=
  not_isAbsoluteSummandWith_real_l1 AbsoluteNorm.l1

/-- $\mathbb{R} \oplus_1 \mathbb{R}$ is not an $M$-summand of $\mathbb{R}$. -/
theorem not_isMSummand_real_l1 :
    ¬ IsMSummand ℝ ℝ (AbsoluteSum AbsoluteNorm.l1 ℝ ℝ) :=
  not_isAbsoluteSummandWith_real_l1 AbsoluteNorm.linfty

end Witnesses

namespace AbsoluteSum

private lemma max_abs_add_abs_sub_eq (x y : ℝ) : max |x + y| |x - y| = |x| + |y| := by
  refine le_antisymm (max_le (abs_add_le x y) (abs_sub x y)) ?_
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact le_max_of_le_left (by
      rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (by linarith)])
  · exact le_max_of_le_right (by
      rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (by linarith)]; linarith)
  · exact le_max_of_le_right (by
      rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by linarith)]; linarith)
  · exact le_max_of_le_left (by
      rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (by linarith)]; linarith)

/-- Canonical linear isometric equivalence
$\mathbb{R} \oplus_1 \mathbb{R} \simeq_{\mathrm{li}} \mathbb{R} \oplus_\infty \mathbb{R}$ given by
$(x, y) \mapsto (x + y, x - y)$ with inverse $(u, v) \mapsto ((u + v)/2, (u - v)/2)$. -/
@[expose] noncomputable def l1EquivLinftyReal :
    AbsoluteSum AbsoluteNorm.l1 ℝ ℝ ≃ₗᵢ[ℝ] AbsoluteSum AbsoluteNorm.linfty ℝ ℝ where
  toLinearEquiv :=
    { toFun := fun p ↦ mk AbsoluteNorm.linfty (p.fst + p.snd) (p.fst - p.snd)
      map_add' := fun _ _ ↦ by ext <;> simp only [mk_fst, mk_snd, add_fst, add_snd] <;> ring
      map_smul' := fun _ _ ↦ by
        ext <;> simp only [mk_fst, mk_snd, smul_fst, smul_snd, smul_eq_mul, RingHom.id_apply] <;>
          ring
      invFun := fun q ↦ mk AbsoluteNorm.l1 ((q.fst + q.snd) / 2) ((q.fst - q.snd) / 2)
      left_inv := fun _ ↦ by ext <;> simp only [mk_fst, mk_snd] <;> ring
      right_inv := fun _ ↦ by ext <;> simp only [mk_fst, mk_snd] <;> ring }
  norm_map' p := by
    change ‖mk AbsoluteNorm.linfty (p.fst + p.snd) (p.fst - p.snd)‖ = ‖p‖
    simp only [norm_def, AbsoluteNorm.linfty_apply, AbsoluteNorm.l1_apply,
      Real.norm_eq_abs, abs_abs]
    exact max_abs_add_abs_sub_eq p.fst p.snd

@[simp]
lemma l1EquivLinftyReal_apply (p : AbsoluteSum AbsoluteNorm.l1 ℝ ℝ) :
    l1EquivLinftyReal p = mk AbsoluteNorm.linfty (p.fst + p.snd) (p.fst - p.snd) := rfl

@[simp]
lemma l1EquivLinftyReal_symm_apply (q : AbsoluteSum AbsoluteNorm.linfty ℝ ℝ) :
    l1EquivLinftyReal.symm q = mk AbsoluteNorm.l1 ((q.fst + q.snd) / 2) ((q.fst - q.snd) / 2) := rfl

end AbsoluteSum

end PaperLib.BishopPhelpsBollobas
