module

public import PaperLib.RepresentationTheory.RepresentationType.Basic
public import PaperLib.RingTheory.MatlisDuality.Uniform
public import PaperLib.RingTheory.Artinian.Semiartinian.Basic

import Mathlib.Algebra.Module.ULift
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.DivisionRing
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Semi-Injective Modules, Coretractable Modules, and Superdecomposable Envelopes

Foundational theory of semi-injective and coretractable modules over associative unital rings,
characterizing when the injective envelope of a module or its opposite endomorphism ring is
superdecomposable:

1. **Injective envelopes and uniform submodules**: for a nontrivial module `M` over a ring `R`,
   an injective envelope `E` of `M` is superdecomposable if and only if `M` contains no nonzero
   uniform submodules
   (`PaperLib.IsInjectiveEnvelope.isSuperdecomposable_iff_forall_submodule_not_isUniform`).
   In particular, an injective envelope of the right regular module `R_R` is superdecomposable
   if and only if `R` has no nonzero uniform right ideals
   (`PaperLib.Module.no_uniform_rightIdeal_iff_isSuperdecomposable_envelope`).
2. **Semi-injective and coretractable modules**: `PaperLib.Module.IsSemiInjective R M` asks that
   every linear map `(M ⧸ K) →ₗ[R] M` extend along any monomorphism `(M ⧸ K) →ₗ[R] M` to an
   endomorphism of `M`, equivalently that right annihilators of kernels of endomorphisms are
   principal right ideals in `S := (Module.End R M)ᵐᵒᵖ`
   (`PaperLib.Module.isSemiInjective_iff_annihilator_eq_span`).
   `PaperLib.Module.IsCoretractable R M` asks that every proper quotient `M ⧸ N` admit a nonzero
   `R`-linear map into `M`, equivalently that `PaperLib.Module.endOpRightAnnihilator R M N ≠ ⊥`
   whenever `N ≠ ⊤` (`PaperLib.Module.isCoretractable_iff_endOpRightAnnihilator_ne_bot`).
3. **Hollow quotients and uniform right ideals in the endomorphism ring**: for a nontrivial
   semi-injective coretractable module `M`, if `M ⧸ N` is a nonzero hollow quotient, then
   `PaperLib.Module.endOpRightAnnihilator R M N` is a nonzero uniform right ideal of
   `S = (Module.End R M)ᵐᵒᵖ` (`PaperLib.Module.IsHollow.isUniform_endOpRightAnnihilator`).
   Consequently, `S` has no nonzero uniform right ideals—equivalently, the injective hull of `S_S`
   is superdecomposable—if and only if `M` has no nonzero hollow factor modules
   (`PaperLib.Module.no_uniform_rightIdeal_endOp_iff_not_isHollow_quotient`,
   `PaperLib.Module.isSuperdecomposable_envelope_endOp_iff`,
   `PaperLib.Module.isSuperdecomposable_envelope_endOp_iff_forall_surjective`), with transfer across
   ring isomorphisms (`PaperLib.RingEquiv.forall_not_isUniform_right_iff`,
   `PaperLib.RingEquiv.isSuperdecomposable_op_envelope_iff`).
4. **Domain-authentic witnesses**: `ℚ` over `ℚ` as a nontrivial semi-injective, coretractable,
   hollow module whose opposite endomorphism ring admits a nonzero uniform right ideal and whose
   right regular injective envelope is not superdecomposable; and `ℤ` over `ℤ` as a nontrivial
   module that is neither semi-injective nor coretractable.

## Main definitions

* `PaperLib.Module.IsSemiInjective`: semi-injective left `R`-modules.
* `PaperLib.Module.endOpRightAnnihilator`: right annihilator of a submodule in
  `(Module.End R M)ᵐᵒᵖ`.
* `PaperLib.Module.IsCoretractable`: coretractable left `R`-modules.

## Main results

* `PaperLib.IsInjectiveEnvelope.not_isUniform_of_isSuperdecomposable`,
  `PaperLib.IsInjectiveEnvelope.isSuperdecomposable_iff_forall_submodule_not_isUniform`,
  `PaperLib.Module.no_uniform_rightIdeal_iff_isSuperdecomposable_envelope`.
* `PaperLib.Module.isSemiInjective_iff`,
  `PaperLib.Module.IsSemiInjective.exists_comp_eq_of_surjective`,
  `PaperLib.Module.isSemiInjective_iff_surjective`,
  `PaperLib.Module.Injective.isSemiInjective`,
  `PaperLib.Module.isSemiInjective_iff_annihilator_eq_span`.
* `PaperLib.Module.isCoretractable_iff`,
  `PaperLib.Module.IsCoretractable.exists_ne_zero_hom_quotient`,
  `PaperLib.Module.isCoretractable_iff_endOpRightAnnihilator_ne_bot`.
* `PaperLib.Module.IsHollow.of_linearEquiv`, `PaperLib.LinearEquiv.isHollow_iff`,
  `PaperLib.Module.IsHollow.isUniform_endOpRightAnnihilator`,
  `PaperLib.Module.no_uniform_rightIdeal_endOp_iff_not_isHollow_quotient`,
  `PaperLib.Module.isSuperdecomposable_envelope_endOp_iff`,
  `PaperLib.Module.not_isHollow_of_surjective_of_isSuperdecomposable_endOp`,
  `PaperLib.Module.isSuperdecomposable_envelope_endOp_iff_forall_surjective`,
  `PaperLib.RingEquiv.forall_not_isUniform_right_iff`,
  `PaperLib.RingEquiv.isSuperdecomposable_op_envelope_iff`.

## References

* T.-Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  DOI `10.1007/978-1-4612-0525-8`.
* C. C. Faith, *Lectures on Injective Modules and Quotient Rings*, Lecture Notes in Mathematics 49,
  Springer, 1967, DOI `10.1007/bfb0074319`.
* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Graduate Texts in
  Mathematics 13, Springer, 1992, DOI `10.1007/978-1-4612-4418-9`.
* B. Stenström, *Rings of Quotients*, Grundlehren der mathematischen Wissenschaften 217, Springer,
  1975, DOI `10.1007/978-3-642-66066-5`.
-/

public section

universe u v w w'

namespace PaperLib

/-! ### Section 1: Injective Envelopes, Superdecomposability, and Uniform Submodules -/

namespace IsInjectiveEnvelope

open TauCeti

section EnvelopeSuperdecomposable

variable {R : Type u} {M : Type v} {E : Type w}
  [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]

/-- If an injective envelope `E` of `M` is superdecomposable, then `M` contains no nonzero uniform
submodule. -/
theorem not_isUniform_of_isSuperdecomposable {i : M →ₗ[R] E}
    (hi : IsInjectiveEnvelope i) (hE : _root_.Module.IsSuperdecomposable R E)
    (U : Submodule R M) : ¬ _root_.Module.IsUniform R U := by
  intro hUunif
  let U' : Submodule R E := U.map i
  let fU : U →ₗ[R] E := i ∘ₗ U.subtype
  have hfU : Function.Injective fU := hi.injective.comp U.subtype_injective
  have hrangeU : LinearMap.range fU = U' := Submodule.ext fun y ↦
    ⟨fun ⟨⟨a, ha⟩, hay⟩ ↦ ⟨a, ha, hay⟩, fun ⟨a, ha, hay⟩ ↦ ⟨⟨a, ha⟩, hay⟩⟩
  let eU : U ≃ₗ[R] U' := (LinearEquiv.ofInjective fU hfU).trans (LinearEquiv.ofEq _ _ hrangeU)
  have hU'unif : _root_.Module.IsUniform R U' := hUunif.of_linearEquiv eU
  have hEinj : _root_.Module.Injective R E := hi.moduleInjective
  obtain ⟨P, _, hPenv⟩ :=
    LinearMap.exists_isInjectiveEnvelope_submodule U'.subtype U'.injective_subtype
  have hPunif : _root_.Module.IsUniform R P := hPenv.isUniform_iff.mp hU'unif
  have hPind : IsIndecomposableModule R P := hPunif.isIndecomposableModule
  obtain ⟨ρ, hρ⟩ := hPenv.moduleInjective.out P.subtype P.injective_subtype LinearMap.id
  have hcompl : IsCompl P (LinearMap.ker ρ) := LinearMap.isCompl_of_proj (f := ρ) hρ
  exact hE.not_isIndecomposableModule_of_isCompl hcompl hPind

/-- **Superdecomposability of injective envelopes via uniform submodules**: for a nontrivial module
`M`, an injective envelope `i : M →ₗ[R] E` is superdecomposable if and only if `M` contains no
nonzero uniform submodules. -/
theorem isSuperdecomposable_iff_forall_submodule_not_isUniform [Nontrivial M]
    {i : M →ₗ[R] E} (hi : IsInjectiveEnvelope i) :
    _root_.Module.IsSuperdecomposable R E ↔
      ∀ U : Submodule R M, U ≠ ⊥ → ¬ _root_.Module.IsUniform R U := by
  refine ⟨fun hE U _ ↦ not_isUniform_of_isSuperdecomposable hi hE U, fun hU ↦ ?_⟩
  rw [_root_.Module.isSuperdecomposable_iff]
  refine ⟨hi.injective.nontrivial, fun D ⟨P, hDP⟩ hDind ↦ ?_⟩
  have hDinj : _root_.Module.Injective R D :=
    _root_.Module.Injective.of_leftInverse hi.moduleInjective D.subtype (D.projectionOnto P hDP)
      (Submodule.projectionOnto_apply_left hDP)
  have hDunif : _root_.Module.IsUniform R D :=
    _root_.Module.Injective.isUniform_of_isIndecomposableModule hDind
  have hDne : D ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hDind.nontrivial
  have hmeet : LinearMap.range i ⊓ D ≠ ⊥ :=
    fun hbot ↦ hDne (isEssential_iff.mp hi.isEssential_range D hbot)
  obtain ⟨y, ⟨⟨x, hix⟩, hyD⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmeet
  let V : Submodule R D := (LinearMap.range i).comap D.subtype
  have hVne : V ≠ ⊥ := (Submodule.ne_bot_iff V).mpr
    ⟨⟨y, hyD⟩, ⟨x, hix⟩, fun h0 ↦ hy0 (congrArg Subtype.val h0)⟩
  have hVunif : _root_.Module.IsUniform R V := hDunif.submodule hVne
  let U : Submodule R M := D.comap i
  have hx0 : x ≠ 0 := fun hx ↦ hy0 (by rw [← hix, hx, map_zero])
  have hUne : U ≠ ⊥ := (Submodule.ne_bot_iff U).mpr ⟨x, show i x ∈ D from hix.symm ▸ hyD, hx0⟩
  let φ : U →ₗ[R] V :=
    { toFun := fun u ↦ ⟨⟨i u.1, u.2⟩, ⟨u.1, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (Subtype.ext (map_add i a.1 b.1))
      map_smul' := fun r a ↦ Subtype.ext (Subtype.ext (map_smul i r a.1)) }
  have hφbij : Function.Bijective φ := by
    refine ⟨fun a b hab ↦ Subtype.ext (hi.injective ?_), fun v ↦ ?_⟩
    · exact congrArg Subtype.val (congrArg Subtype.val hab)
    · obtain ⟨⟨z, hzD⟩, ⟨a, ha⟩⟩ := v
      refine ⟨⟨a, show i a ∈ D from ha ▸ hzD⟩, Subtype.ext (Subtype.ext ha)⟩
  have hUunif : _root_.Module.IsUniform R U :=
    (LinearEquiv.isUniform_iff (LinearEquiv.ofBijective φ hφbij)).mpr hVunif
  exact hU U hUne hUunif

end EnvelopeSuperdecomposable

end IsInjectiveEnvelope

namespace Module

open _root_.Module

/-- A nontrivial ring `R` has no nonzero uniform right ideals if and only if every injective
envelope of the right regular module `R_R` is superdecomposable. -/
theorem no_uniform_rightIdeal_iff_isSuperdecomposable_envelope {R : Type u} {E : Type w}
    [Ring R] [Nontrivial R] [AddCommGroup E] [Module Rᵐᵒᵖ E]
    {i : R →ₗ[Rᵐᵒᵖ] E} (hi : TauCeti.IsInjectiveEnvelope i) :
    (∀ I : Submodule Rᵐᵒᵖ R, I ≠ ⊥ → ¬ IsUniform Rᵐᵒᵖ I) ↔
      IsSuperdecomposable Rᵐᵒᵖ E :=
  (IsInjectiveEnvelope.isSuperdecomposable_iff_forall_submodule_not_isUniform hi).symm

/-! ### Section 2: Semi-Injective and Coretractable Modules -/

section SemiInjective

/-- A left `R`-module `M` is **semi-injective** if for every quotient `M ⧸ K`, every monomorphism
`k : (M ⧸ K) →ₗ[R] M`, and every homomorphism `g : (M ⧸ K) →ₗ[R] M`, there exists an endomorphism
`h : M →ₗ[R] M` such that `h ∘ₗ k = g`. -/
class IsSemiInjective (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    Prop where
  /-- Every linear map `(M ⧸ K) →ₗ[R] M` extends along any injective map `(M ⧸ K) →ₗ[R] M` to
  an endomorphism of `M`. -/
  exists_comp_eq_of_injective :
    ∀ (K : Submodule R M) (k g : (M ⧸ K) →ₗ[R] M), Function.Injective k →
      ∃ h : M →ₗ[R] M, h ∘ₗ k = g

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Definitional characterization of `Module.IsSemiInjective`. -/
theorem isSemiInjective_iff :
    IsSemiInjective R M ↔
      ∀ (K : Submodule R M) (k g : (M ⧸ K) →ₗ[R] M), Function.Injective k →
        ∃ h : M →ₗ[R] M, h ∘ₗ k = g :=
  ⟨fun h ↦ h.exists_comp_eq_of_injective, fun h ↦ ⟨h⟩⟩

/-- In a semi-injective module `M`, every map `g : N →ₗ[R] M` from an arbitrary surjective image
`N` of `M` extends along any injective map `k : N →ₗ[R] M` to an endomorphism of `M`. -/
theorem IsSemiInjective.exists_comp_eq_of_surjective [IsSemiInjective R M]
    {N : Type w} [AddCommGroup N] [Module R N] (π : M →ₗ[R] N) (hπ : Function.Surjective π)
    {k g : N →ₗ[R] M} (hk : Function.Injective k) :
    ∃ h : M →ₗ[R] M, h ∘ₗ k = g := by
  let e := π.quotKerEquivOfSurjective hπ
  obtain ⟨h, hh⟩ := IsSemiInjective.exists_comp_eq_of_injective (LinearMap.ker π)
    (k ∘ₗ e.toLinearMap) (g ∘ₗ e.toLinearMap) (hk.comp e.injective)
  refine ⟨h, LinearMap.ext fun y ↦ ?_⟩
  have hy := LinearMap.congr_fun hh (e.symm y)
  simpa [e] using hy

/-- A left `R`-module `M` is semi-injective if and only if for every surjective linear map
`π : M →ₗ[R] N` (in `Type (max v w)`), every map `g : N →ₗ[R] M` extends along every injective
map `k : N →ₗ[R] M` to an endomorphism of `M`. -/
theorem isSemiInjective_iff_surjective :
    IsSemiInjective R M ↔
      ∀ {N : Type (max v w)} [AddCommGroup N] [Module R N] (π : M →ₗ[R] N),
        Function.Surjective π → ∀ k g : N →ₗ[R] M, Function.Injective k →
          ∃ h : M →ₗ[R] M, h ∘ₗ k = g := by
  refine ⟨fun _ _ _ _ π hπ k g hk ↦ IsSemiInjective.exists_comp_eq_of_surjective π hπ hk,
    fun H ↦ isSemiInjective_iff.mpr fun K k g hk ↦ ?_⟩
  let e : ULift.{w} (M ⧸ K) ≃ₗ[R] (M ⧸ K) := ULift.moduleEquiv
  let π : M →ₗ[R] ULift.{w} (M ⧸ K) := e.symm.toLinearMap ∘ₗ K.mkQ
  have hπ : Function.Surjective π := e.symm.surjective.comp K.mkQ_surjective
  obtain ⟨h, hh⟩ := H π hπ (k ∘ₗ e.toLinearMap) (g ∘ₗ e.toLinearMap) (hk.comp e.injective)
  refine ⟨h, LinearMap.ext fun y ↦ ?_⟩
  have hy := LinearMap.congr_fun hh (e.symm y)
  simpa [e] using hy

/-- Every injective module is semi-injective. -/
instance Injective.isSemiInjective [Injective R M] : IsSemiInjective R M where
  exists_comp_eq_of_injective _ k g hk := by
    obtain ⟨h, hh⟩ := ‹Injective R M›.out k hk g
    exact ⟨h, LinearMap.ext hh⟩

variable (R M) in
/-- For a submodule `N` of `M`, the right ideal of `S := (Module.End R M)ᵐᵒᵖ` consisting of all
`f : S` whose underlying endomorphism `f.unop` annihilates `N`. -/
def endOpRightAnnihilator (N : Submodule R M) :
    Submodule ((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ (Module.End R M)ᵐᵒᵖ where
  carrier := {f : (Module.End R M)ᵐᵒᵖ | N ≤ LinearMap.ker f.unop}
  zero_mem' x _ := by simp
  add_mem' {a b} ha hb x hx := by
    change a.unop x + b.unop x = 0
    rw [ha hx, hb hx, add_zero]
  smul_mem' c {f} hf x hx := by
    change c.unop.unop (f.unop x) = 0
    rw [hf hx, map_zero]

/-- Definitional carrier formula for `PaperLib.Module.endOpRightAnnihilator`. -/
theorem endOpRightAnnihilator_def (N : Submodule R M) :
    (endOpRightAnnihilator R M N : Set (Module.End R M)ᵐᵒᵖ) =
      {f : (Module.End R M)ᵐᵒᵖ | N ≤ LinearMap.ker f.unop} := by
  rfl

/-- Membership characterization for `PaperLib.Module.endOpRightAnnihilator`. -/
@[simp, grind =]
theorem mem_endOpRightAnnihilator {N : Submodule R M} {f : (Module.End R M)ᵐᵒᵖ} :
    f ∈ endOpRightAnnihilator R M N ↔ N ≤ LinearMap.ker f.unop := by
  rfl

/-- `PaperLib.Module.endOpRightAnnihilator` reverses inclusions of submodules of `M`. -/
theorem endOpRightAnnihilator_anti : Antitone (endOpRightAnnihilator R M) := by
  intro _ _ h _ hf
  exact h.trans hf

/-- The right annihilator of a join `N₁ ⊔ N₂` is the infimum of the right annihilators. -/
@[simp]
theorem endOpRightAnnihilator_sup (N₁ N₂ : Submodule R M) :
    endOpRightAnnihilator R M (N₁ ⊔ N₂) =
      endOpRightAnnihilator R M N₁ ⊓ endOpRightAnnihilator R M N₂ := by
  ext f
  simp [sup_le_iff]

/-- The right annihilator of `⊤` is `⊥`. -/
@[simp]
theorem endOpRightAnnihilator_top :
    endOpRightAnnihilator R M (⊤ : Submodule R M) = ⊥ := by
  ext f
  rw [mem_endOpRightAnnihilator, Submodule.mem_bot, top_le_iff, LinearMap.ker_eq_top]
  exact ⟨fun h ↦ MulOpposite.unop_injective (h.trans MulOpposite.unop_zero.symm),
    fun h ↦ by rw [h, MulOpposite.unop_zero]⟩

/-- The right annihilator of `⊥` is `⊤`. -/
@[simp]
theorem endOpRightAnnihilator_bot :
    endOpRightAnnihilator R M (⊥ : Submodule R M) = ⊤ := by
  ext f
  simp

/-- **Endomorphism-ring characterization of semi-injectivity**: `M` is semi-injective if and only
if for every `f : (Module.End R M)ᵐᵒᵖ`, the right annihilator of `LinearMap.ker f.unop` equals the
principal right ideal `Submodule.span ((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ {f}`. -/
theorem isSemiInjective_iff_annihilator_eq_span :
    IsSemiInjective R M ↔
      ∀ f : (Module.End R M)ᵐᵒᵖ,
        endOpRightAnnihilator R M (LinearMap.ker f.unop) =
          Submodule.span ((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ {f} := by
  constructor
  · intro _ f
    refine le_antisymm ?_
      ((Submodule.span_singleton_le_iff_mem f _).mpr (mem_endOpRightAnnihilator.mpr le_rfl))
    intro u hu
    rw [mem_endOpRightAnnihilator] at hu
    let K := LinearMap.ker f.unop
    let k : (M ⧸ K) →ₗ[R] M := K.liftQ f.unop le_rfl
    let g : (M ⧸ K) →ₗ[R] M := K.liftQ u.unop hu
    have hk : Function.Injective k := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot']
      rfl
    obtain ⟨h, hh⟩ := IsSemiInjective.exists_comp_eq_of_injective K k g hk
    rw [Submodule.mem_span_singleton]
    refine ⟨MulOpposite.op (MulOpposite.op h), MulOpposite.unop_injective ?_⟩
    ext x
    change h (f.unop x) = u.unop x
    exact LinearMap.congr_fun hh (K.mkQ x)
  · intro H
    refine isSemiInjective_iff.mpr fun K k g hk ↦ ?_
    let f : (Module.End R M)ᵐᵒᵖ := MulOpposite.op (k ∘ₗ K.mkQ)
    let u : (Module.End R M)ᵐᵒᵖ := MulOpposite.op (g ∘ₗ K.mkQ)
    have hkerf : LinearMap.ker f.unop = K := by
      change LinearMap.ker (k ∘ₗ K.mkQ) = K
      rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr hk, Submodule.comap_bot, Submodule.ker_mkQ]
    have hu : u ∈ endOpRightAnnihilator R M (LinearMap.ker f.unop) := by
      rw [mem_endOpRightAnnihilator, hkerf]
      intro x hx
      rw [LinearMap.mem_ker]
      change g (K.mkQ x) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx, map_zero]
    rw [H f, Submodule.mem_span_singleton] at hu
    obtain ⟨c, hc⟩ := hu
    refine ⟨c.unop.unop, (LinearMap.cancel_right K.mkQ_surjective).mp (LinearMap.ext fun x ↦ ?_)⟩
    have hx := LinearMap.congr_fun (congrArg MulOpposite.unop hc) x
    simpa [f, u] using hx

end SemiInjective

section Coretractable

/-- A left `R`-module `M` is **coretractable** if every nonzero quotient `M ⧸ N` (`N ≠ ⊤`) admits a
nonzero `R`-linear map `(M ⧸ N) →ₗ[R] M`. -/
class IsCoretractable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    Prop where
  /-- Every proper quotient `M ⧸ N` has nontrivial homomorphism module into `M`. -/
  nontrivial_hom_quotient : ∀ N : Submodule R M, N ≠ ⊤ → Nontrivial ((M ⧸ N) →ₗ[R] M)

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Definitional characterization of `Module.IsCoretractable`. -/
theorem isCoretractable_iff :
    IsCoretractable R M ↔ ∀ N : Submodule R M, N ≠ ⊤ → Nontrivial ((M ⧸ N) →ₗ[R] M) :=
  ⟨fun h ↦ h.nontrivial_hom_quotient, fun h ↦ ⟨h⟩⟩

/-- Every proper quotient `M ⧸ N` of a coretractable module `M` admits a nonzero homomorphism into
`M`. -/
theorem IsCoretractable.exists_ne_zero_hom_quotient [IsCoretractable R M] {N : Submodule R M}
    (hN : N ≠ ⊤) : ∃ f : (M ⧸ N) →ₗ[R] M, f ≠ 0 :=
  have := IsCoretractable.nontrivial_hom_quotient N hN
  exists_ne 0

/-- A module `M` is coretractable if and only if the right annihilator
`Module.endOpRightAnnihilator R M N` is nonzero for every proper submodule `N ≠ ⊤`. -/
theorem isCoretractable_iff_endOpRightAnnihilator_ne_bot :
    IsCoretractable R M ↔ ∀ N : Submodule R M, N ≠ ⊤ → endOpRightAnnihilator R M N ≠ ⊥ := by
  rw [isCoretractable_iff]
  refine ⟨fun h N hN ↦ ?_, fun h N hN ↦ ?_⟩
  · have := h N hN
    obtain ⟨g, hg⟩ := exists_ne (0 : (M ⧸ N) →ₗ[R] M)
    refine (Submodule.ne_bot_iff _).mpr ⟨MulOpposite.op (g ∘ₗ N.mkQ), ?_, ?_⟩
    · rw [mem_endOpRightAnnihilator]
      intro x hx
      rw [LinearMap.mem_ker]
      change g (N.mkQ x) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]
    · intro h0
      exact hg ((LinearMap.cancel_right N.mkQ_surjective).mp
        (by simpa using congrArg MulOpposite.unop h0))
  · obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp (h N hN)
    let g : (M ⧸ N) →ₗ[R] M := N.liftQ f.unop (mem_endOpRightAnnihilator.mp hf)
    refine nontrivial_of_ne g 0 fun hg ↦ hf0 (MulOpposite.unop_injective ?_)
    ext x
    have hx := LinearMap.congr_fun hg (N.mkQ x)
    simpa [g] using hx

end Coretractable

/-! ### Section 3: Lomp's Uniform-Right-Ideal Criterion and Hollow Quotients -/

section HollowLinearEquiv

/-- Hollowness transfers along `R`-linear equivalences. -/
theorem IsHollow.of_linearEquiv {R : Type u} {M : Type v} {N : Type w} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (h : IsHollow R M) (e : M ≃ₗ[R] N) : IsHollow R N := by
  rw [isHollow_iff] at h ⊢
  let iso := Submodule.orderIsoMapComap e
  intro A B hAB
  have hsup : iso.symm A ⊔ iso.symm B = ⊤ := by
    rw [← iso.symm.map_sup, hAB, map_top]
  rcases h (iso.symm A) (iso.symm B) hsup with hA | hB
  · exact Or.inl (iso.symm.injective (hA.trans iso.symm.map_top.symm))
  · exact Or.inr (iso.symm.injective (hB.trans iso.symm.map_top.symm))

end HollowLinearEquiv

end Module

namespace LinearEquiv

/-- Linearly equivalent modules over the same semiring simultaneously satisfy or fail
hollowness. -/
theorem isHollow_iff {R : Type u} {M : Type v} {N : Type w} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) : Module.IsHollow R M ↔ Module.IsHollow R N :=
  ⟨fun h ↦ Module.IsHollow.of_linearEquiv h e, fun h ↦ Module.IsHollow.of_linearEquiv h e.symm⟩

end LinearEquiv

namespace Module

open _root_.Module

section LompCriterion

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private lemma ker_sup_ker_ne_top_of_isHollow_quotient {N : Submodule R M}
    (hH : IsHollow R (M ⧸ N)) {f g : (Module.End R M)ᵐᵒᵖ}
    (hf : f ∈ endOpRightAnnihilator R M N) (hg : g ∈ endOpRightAnnihilator R M N)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    LinearMap.ker f.unop ⊔ LinearMap.ker g.unop ≠ ⊤ := by
  intro hsup
  let A : Submodule R (M ⧸ N) := (LinearMap.ker f.unop).map N.mkQ
  let B : Submodule R (M ⧸ N) := (LinearMap.ker g.unop).map N.mkQ
  have hAB : A ⊔ B = ⊤ := by
    rw [← Submodule.map_sup, hsup, Submodule.map_top, LinearMap.range_eq_top.mpr N.mkQ_surjective]
  have hker_eq_top : ∀ {φ : (Module.End R M)ᵐᵒᵖ}, φ ∈ endOpRightAnnihilator R M N →
      (LinearMap.ker φ.unop).map N.mkQ = ⊤ → φ = 0 := by
    intro φ hφ hmap
    refine MulOpposite.unop_injective (LinearMap.ker_eq_top.mp (top_unique fun x _ ↦ ?_))
    have hx : N.mkQ x ∈ (LinearMap.ker φ.unop).map N.mkQ := hmap.symm ▸ Submodule.mem_top
    obtain ⟨y, hy, hyx⟩ := hx
    have hxy : x - y ∈ N := (Submodule.Quotient.eq N).mp hyx.symm
    have hxymem : x - y ∈ LinearMap.ker φ.unop := (mem_endOpRightAnnihilator.mp hφ) hxy
    simpa using (LinearMap.ker φ.unop).add_mem hxymem hy
  rcases isHollow_iff.mp hH A B hAB with hA | hB
  · exact hf0 (hker_eq_top hf hA)
  · exact hg0 (hker_eq_top hg hB)

/-- **Lomp's uniform-right-ideal lemma**: for a semi-injective coretractable module `M`, if `N < M`
(`N ≠ ⊤`) and `M ⧸ N` is hollow, then `Module.endOpRightAnnihilator R M N` is a nonzero uniform
right ideal of `(Module.End R M)ᵐᵒᵖ`. -/
theorem IsHollow.isUniform_endOpRightAnnihilator [IsSemiInjective R M]
    [IsCoretractable R M] {N : Submodule R M} (hN : N ≠ ⊤) (hH : IsHollow R (M ⧸ N)) :
    endOpRightAnnihilator R M N ≠ ⊥ ∧
      IsUniform ((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ (endOpRightAnnihilator R M N) := by
  have hne : endOpRightAnnihilator R M N ≠ ⊥ :=
    isCoretractable_iff_endOpRightAnnihilator_ne_bot.mp inferInstance N hN
  refine ⟨hne, isUniform_coe_iff.mpr ⟨hne, fun A B hAI hBI hAne hBne ↦ ?_⟩⟩
  obtain ⟨f, hfA, hf0⟩ := (Submodule.ne_bot_iff A).mp hAne
  obtain ⟨g, hgB, hg0⟩ := (Submodule.ne_bot_iff B).mp hBne
  have hK : LinearMap.ker f.unop ⊔ LinearMap.ker g.unop ≠ ⊤ :=
    ker_sup_ker_ne_top_of_isHollow_quotient hH (hAI hfA) (hBI hgB) hf0 hg0
  have hAnnNe : endOpRightAnnihilator R M (LinearMap.ker f.unop ⊔ LinearMap.ker g.unop) ≠ ⊥ :=
    isCoretractable_iff_endOpRightAnnihilator_ne_bot.mp inferInstance _ hK
  have hspan : endOpRightAnnihilator R M (LinearMap.ker f.unop ⊔ LinearMap.ker g.unop) ≤
      A ⊓ B := by
    rw [endOpRightAnnihilator_sup,
      isSemiInjective_iff_annihilator_eq_span.mp inferInstance f,
      isSemiInjective_iff_annihilator_eq_span.mp inferInstance g]
    exact inf_le_inf ((Submodule.span_singleton_le_iff_mem f A).mpr hfA)
      ((Submodule.span_singleton_le_iff_mem g B).mpr hgB)
  exact fun hbot ↦ hAnnNe (le_bot_iff.mp (hbot ▸ hspan))

/-- For a semi-injective coretractable module `M` with `S := (Module.End R M)ᵐᵒᵖ`, `S` has no
nonzero uniform right ideals if and only if `M` has no nonzero hollow quotients `M ⧸ N`. -/
theorem no_uniform_rightIdeal_endOp_iff_not_isHollow_quotient
    [IsSemiInjective R M] [IsCoretractable R M] :
    (∀ I : Submodule ((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ (Module.End R M)ᵐᵒᵖ,
        I ≠ ⊥ → ¬ IsUniform ((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ I) ↔
      ∀ N : Submodule R M, N ≠ ⊤ → ¬ IsHollow R (M ⧸ N) := by
  constructor
  · intro hNoUnif N hN hH
    obtain ⟨hne, hunif⟩ := IsHollow.isUniform_endOpRightAnnihilator hN hH
    exact hNoUnif (endOpRightAnnihilator R M N) hne hunif
  · intro hNoHollow I hIne hIunif
    obtain ⟨f, hfI, hf0⟩ := (Submodule.ne_bot_iff I).mp hIne
    let S := (Module.End R M)ᵐᵒᵖ
    let J : Submodule Sᵐᵒᵖ S := Submodule.span Sᵐᵒᵖ {f}
    have hJI : J ≤ I := (Submodule.span_singleton_le_iff_mem f I).mpr hfI
    have hJne : J ≠ ⊥ := (Submodule.ne_bot_iff J).mpr ⟨f, Submodule.subset_span rfl, hf0⟩
    have hJunif : IsUniform Sᵐᵒᵖ J := isUniform_coe_iff.mpr ⟨hJne, fun A B hAJ hBJ hAne hBne ↦
      (isUniform_coe_iff.mp hIunif).2 A B (hAJ.trans hJI) (hBJ.trans hJI) hAne hBne⟩
    have hJeq : endOpRightAnnihilator R M (LinearMap.ker f.unop) = J :=
      isSemiInjective_iff_annihilator_eq_span.mp inferInstance f
    let N := LinearMap.ker f.unop
    have hN : N ≠ ⊤ := fun htop ↦
      hf0 (MulOpposite.unop_injective (LinearMap.ker_eq_top.mp htop))
    refine hNoHollow N hN (isHollow_iff.mpr fun A' B' hAB' ↦ ?_)
    by_contra hnot
    push Not at hnot
    let A : Submodule R M := A'.comap N.mkQ
    let B : Submodule R M := B'.comap N.mkQ
    have hAne : A ≠ ⊤ := fun htop ↦ hnot.1 <| by
      have htop' : A'.comap N.mkQ = ⊤ := htop
      rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective A', htop', Submodule.map_top,
        LinearMap.range_eq_top.mpr N.mkQ_surjective]
    have hBne : B ≠ ⊤ := fun htop ↦ hnot.2 <| by
      have htop' : B'.comap N.mkQ = ⊤ := htop
      rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective B', htop', Submodule.map_top,
        LinearMap.range_eq_top.mpr N.mkQ_surjective]
    have hNA : N ≤ A := fun x hx ↦ by
      change Submodule.Quotient.mk x ∈ A'
      rw [(Submodule.Quotient.mk_eq_zero N).mpr hx]
      exact A'.zero_mem
    have hNB : N ≤ B := fun x hx ↦ by
      change Submodule.Quotient.mk x ∈ B'
      rw [(Submodule.Quotient.mk_eq_zero N).mpr hx]
      exact B'.zero_mem
    have hAB : A ⊔ B = ⊤ := top_unique fun x _ ↦ by
      have hx : N.mkQ x ∈ A' ⊔ B' := hAB'.symm ▸ Submodule.mem_top
      obtain ⟨a', ha', b', hb', hab'⟩ := Submodule.mem_sup.mp hx
      obtain ⟨a, rfl⟩ := N.mkQ_surjective a'
      obtain ⟨b, rfl⟩ := N.mkQ_surjective b'
      have hker : x - (a + b) ∈ N := by
        rw [← Submodule.Quotient.mk_eq_zero N]
        change N.mkQ (x - (a + b)) = 0
        rw [map_sub, map_add]
        exact sub_eq_zero.mpr hab'.symm
      exact Submodule.mem_sup.mpr ⟨x - (a + b) + a, A.add_mem (hNA hker) ha', b, hb', by abel⟩
    have hAnnAne : endOpRightAnnihilator R M A ≠ ⊥ :=
      isCoretractable_iff_endOpRightAnnihilator_ne_bot.mp inferInstance A hAne
    have hAnnBne : endOpRightAnnihilator R M B ≠ ⊥ :=
      isCoretractable_iff_endOpRightAnnihilator_ne_bot.mp inferInstance B hBne
    have hinf : endOpRightAnnihilator R M A ⊓ endOpRightAnnihilator R M B = ⊥ := by
      rw [← endOpRightAnnihilator_sup, hAB, endOpRightAnnihilator_top]
    exact (isUniform_coe_iff.mp hJunif).2 _ _
      (hJeq ▸ endOpRightAnnihilator_anti hNA) (hJeq ▸ endOpRightAnnihilator_anti hNB)
      hAnnAne hAnnBne hinf

/-- **Lomp's superdecomposability theorem**: for a nontrivial semi-injective coretractable module
`M` and an injective envelope `i : S →ₗ[Sᵐᵒᵖ] E` of the right regular module of
`S := (Module.End R M)ᵐᵒᵖ`, `E` is superdecomposable if and only if `M` has no nonzero hollow
quotient modules `M ⧸ N`. -/
theorem isSuperdecomposable_envelope_endOp_iff [Nontrivial M] [IsSemiInjective R M]
    [IsCoretractable R M] {E : Type w} [AddCommGroup E]
    [Module ((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ E]
    {i : (Module.End R M)ᵐᵒᵖ →ₗ[((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ] E}
    (hi : TauCeti.IsInjectiveEnvelope i) :
    IsSuperdecomposable ((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ E ↔
      ∀ N : Submodule R M, N ≠ ⊤ → ¬ IsHollow R (M ⧸ N) :=
  (no_uniform_rightIdeal_iff_isSuperdecomposable_envelope hi).symm.trans
    no_uniform_rightIdeal_endOp_iff_not_isHollow_quotient

/-- If the injective envelope `E` of the right regular module of `(Module.End R M)ᵐᵒᵖ` is
superdecomposable for a nontrivial semi-injective coretractable module `M`, then `M` has no
nonzero hollow factor module `Q` in any universe. -/
theorem not_isHollow_of_surjective_of_isSuperdecomposable_endOp [Nontrivial M]
    [IsSemiInjective R M] [IsCoretractable R M] {E : Type w} [AddCommGroup E]
    [Module ((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ E]
    {i : (Module.End R M)ᵐᵒᵖ →ₗ[((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ] E}
    (hi : TauCeti.IsInjectiveEnvelope i)
    (hE : IsSuperdecomposable ((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ E)
    {Q : Type w'} [AddCommGroup Q] [Module R Q] [Nontrivial Q]
    (π : M →ₗ[R] Q) (hπ : Function.Surjective π) : ¬ IsHollow R Q := by
  let e : (M ⧸ LinearMap.ker π) ≃ₗ[R] Q := π.quotKerEquivOfSurjective hπ
  have : Nontrivial (M ⧸ LinearMap.ker π) := e.toEquiv.nontrivial
  have hker : LinearMap.ker π ≠ ⊤ :=
    Submodule.Quotient.nontrivial_iff.mp ‹Nontrivial (M ⧸ LinearMap.ker π)›
  rw [← LinearEquiv.isHollow_iff e]
  exact (isSuperdecomposable_envelope_endOp_iff hi).mp hE (LinearMap.ker π) hker

/-- **Surjective-quotient form of Lomp's superdecomposability theorem**: for a nontrivial
semi-injective coretractable module `M` and an injective envelope `i : S →ₗ[Sᵐᵒᵖ] E` of the
right regular module of `S := (Module.End R M)ᵐᵒᵖ`, `E` is superdecomposable if and only if `M`
admits no surjective linear map onto a nontrivial hollow `R`-module in `Type (max v w')`. -/
theorem isSuperdecomposable_envelope_endOp_iff_forall_surjective [Nontrivial M]
    [IsSemiInjective R M] [IsCoretractable R M] {E : Type w} [AddCommGroup E]
    [Module ((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ E]
    {i : (Module.End R M)ᵐᵒᵖ →ₗ[((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ] E}
    (hi : TauCeti.IsInjectiveEnvelope i) :
    IsSuperdecomposable ((Module.End R M)ᵐᵒᵖ)ᵐᵒᵖ E ↔
      ∀ {Q : Type (max v w')} [AddCommGroup Q] [Module R Q] [Nontrivial Q]
        (π : M →ₗ[R] Q), Function.Surjective π → ¬ IsHollow R Q := by
  refine ⟨fun hE _ _ _ _ π hπ ↦
      not_isHollow_of_surjective_of_isSuperdecomposable_endOp hi hE π hπ,
    fun hQ ↦ (isSuperdecomposable_envelope_endOp_iff hi).mpr fun N hN hH ↦ ?_⟩
  let e : ULift.{w'} (M ⧸ N) ≃ₗ[R] (M ⧸ N) := ULift.moduleEquiv
  have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
  have : Nontrivial (ULift.{w'} (M ⧸ N)) := e.toEquiv.nontrivial
  exact hQ (e.symm.toLinearMap ∘ₗ N.mkQ) (e.symm.surjective.comp N.mkQ_surjective)
    ((LinearEquiv.isHollow_iff e).mpr hH)

end LompCriterion

end Module

namespace RingEquiv

private def opSemilinearMap {R : Type u} {S : Type v} [Ring R] [Ring S] (e : R ≃+* S) :
    R →ₛₗ[e.op.toRingHom] S where
  toFun := e
  map_add' := e.map_add
  map_smul' r x := by
    change e (x * r.unop) = e x * e r.unop
    exact e.map_mul x r.unop

private theorem forall_not_isUniform_right_of_ringEquiv {R : Type u} {S : Type v}
    [Ring R] [Ring S] (e : R ≃+* S)
    (hR : ∀ I : Submodule Rᵐᵒᵖ R, I ≠ ⊥ → ¬ _root_.Module.IsUniform Rᵐᵒᵖ I) :
    ∀ J : Submodule Sᵐᵒᵖ S, J ≠ ⊥ → ¬ _root_.Module.IsUniform Sᵐᵒᵖ J := by
  let l := opSemilinearMap e
  intro J hJ hJunif
  let I : Submodule Rᵐᵒᵖ R := J.comap l
  have hIne : I ≠ ⊥ := by
    intro hI
    apply hJ
    refine (Submodule.eq_bot_iff J).mpr fun x hx ↦ ?_
    have hmem : e.symm x ∈ I := by
      change l (e.symm x) ∈ J
      change e (e.symm x) ∈ J
      simpa using hx
    rw [hI, Submodule.mem_bot] at hmem
    simpa using congrArg e hmem
  have : RingHomInvPair e.op.symm.toRingHom e.op.toRingHom :=
    ⟨RingHom.ext fun x ↦ e.op.apply_symm_apply x, RingHom.ext fun x ↦ e.op.symm_apply_apply x⟩
  have : RingHomInvPair e.op.toRingHom e.op.symm.toRingHom :=
    ⟨RingHom.ext fun x ↦ e.op.symm_apply_apply x, RingHom.ext fun x ↦ e.op.apply_symm_apply x⟩
  let φ : J ≃ₛₗ[e.op.symm.toRingHom] I :=
    { toFun := fun x ↦ ⟨e.symm x.1, show l (e.symm x.1) ∈ J by
        change e (e.symm x.1) ∈ J
        simp [x.2]⟩
      invFun := fun y ↦ ⟨e y.1, y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1)
      map_add' := fun a b ↦ Subtype.ext (e.symm.map_add a.1 b.1)
      map_smul' := fun s x ↦ Subtype.ext (e.symm.map_mul x.1 s.unop) }
  exact hR I hIne (hJunif.of_linearEquiv φ)

/-- Ring isomorphisms preserve and reflect the absence of nonzero uniform right ideals. -/
theorem forall_not_isUniform_right_iff {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) :
    (∀ I : Submodule Rᵐᵒᵖ R, I ≠ ⊥ → ¬ _root_.Module.IsUniform Rᵐᵒᵖ I) ↔
      (∀ J : Submodule Sᵐᵒᵖ S, J ≠ ⊥ → ¬ _root_.Module.IsUniform Sᵐᵒᵖ J) :=
  ⟨forall_not_isUniform_right_of_ringEquiv e, forall_not_isUniform_right_of_ringEquiv e.symm⟩

private theorem subsingleton_of_subsingleton_op_ring {R : Type u} {E : Type w} [Ring R]
    [Subsingleton R] [AddCommGroup E] [Module Rᵐᵒᵖ E] : Subsingleton E :=
  ⟨fun x y ↦ by
    have h10 : (1 : Rᵐᵒᵖ) = 0 := Subsingleton.elim _ _
    have hx : x = 0 := by simpa [h10] using (one_smul Rᵐᵒᵖ x).symm
    have hy : y = 0 := by simpa [h10] using (one_smul Rᵐᵒᵖ y).symm
    exact hx.trans hy.symm⟩

/-- **Ring-equivalence invariance of superdecomposable regular injective envelopes**: if
`e : R ≃+* S` is a ring isomorphism and `i : R →ₗ[Rᵐᵒᵖ] E` and `j : S →ₗ[Sᵐᵒᵖ] F` are injective
envelopes of the right regular modules, then `E` is superdecomposable if and only if `F` is. -/
theorem isSuperdecomposable_op_envelope_iff {R : Type u} {S : Type v} [Ring R] [Ring S]
    {E : Type w} [AddCommGroup E] [Module Rᵐᵒᵖ E] {i : R →ₗ[Rᵐᵒᵖ] E}
    {F : Type w'} [AddCommGroup F] [Module Sᵐᵒᵖ F] {j : S →ₗ[Sᵐᵒᵖ] F}
    (e : R ≃+* S) (hi : TauCeti.IsInjectiveEnvelope i)
    (hj : TauCeti.IsInjectiveEnvelope j) :
    _root_.Module.IsSuperdecomposable Rᵐᵒᵖ E ↔ _root_.Module.IsSuperdecomposable Sᵐᵒᵖ F := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have hsubS : Subsingleton S := e.symm.toEquiv.subsingleton
    have hsubE : Subsingleton E := subsingleton_of_subsingleton_op_ring (R := R)
    have hsubF : Subsingleton F := subsingleton_of_subsingleton_op_ring (R := S)
    exact ⟨fun h ↦ False.elim (not_nontrivial E h.nontrivial),
      fun h ↦ False.elim (not_nontrivial F h.nontrivial)⟩
  · have : Nontrivial S := e.symm.toEquiv.nontrivial
    rw [← Module.no_uniform_rightIdeal_iff_isSuperdecomposable_envelope hi,
      ← Module.no_uniform_rightIdeal_iff_isSuperdecomposable_envelope hj]
    exact forall_not_isUniform_right_iff e

end RingEquiv

/-! ### Section 4: Positive and Negative `[Nontrivial]` Witnesses -/

namespace Module

open _root_.Module

section Witnesses

/-- Positive witness: `ℚ` over `ℚ` is semi-injective. -/
theorem isSemiInjective_rat : IsSemiInjective ℚ ℚ :=
  inferInstance

/-- Positive witness: `ℚ` over `ℚ` is coretractable. -/
theorem isCoretractable_rat : IsCoretractable ℚ ℚ := by
  rw [isCoretractable_iff]
  intro N hN
  have hNbot : N = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_right hN
  subst hNbot
  let e : (ℚ ⧸ (⊥ : Submodule ℚ ℚ)) ≃ₗ[ℚ] ℚ := Submodule.quotEquivOfEqBot ⊥ rfl
  refine nontrivial_of_ne e.toLinearMap 0 fun h0 ↦ one_ne_zero (α := ℚ) ?_
  simpa [e] using LinearMap.congr_fun h0 (Submodule.Quotient.mk 1)

/-- Positive witness: applying Lomp's criterion to `⊥ ≤ ℚ` yields a nonzero uniform right ideal of
`(Module.End ℚ ℚ)ᵐᵒᵖ`. -/
theorem exists_uniform_rightIdeal_endOp_rat :
    ∃ I : Submodule ((Module.End ℚ ℚ)ᵐᵒᵖ)ᵐᵒᵖ (Module.End ℚ ℚ)ᵐᵒᵖ,
      I ≠ ⊥ ∧ IsUniform ((Module.End ℚ ℚ)ᵐᵒᵖ)ᵐᵒᵖ I := by
  have := isSemiInjective_rat
  have := isCoretractable_rat
  let e : (ℚ ⧸ (⊥ : Submodule ℚ ℚ)) ≃ₗ[ℚ] ℚ := Submodule.quotEquivOfEqBot ⊥ rfl
  have hH : IsHollow ℚ (ℚ ⧸ (⊥ : Submodule ℚ ℚ)) :=
    (LinearEquiv.isHollow_iff e).mpr isLocalModule_rat.2.1
  exact ⟨endOpRightAnnihilator ℚ ℚ ⊥, IsHollow.isUniform_endOpRightAnnihilator bot_ne_top hH⟩

/-- Negative superdecomposability witness on `ℚ`: any injective envelope of the right regular
module of `(Module.End ℚ ℚ)ᵐᵒᵖ` is not superdecomposable. -/
theorem not_isSuperdecomposable_endOp_rat {E : Type w} [AddCommGroup E]
    [Module ((Module.End ℚ ℚ)ᵐᵒᵖ)ᵐᵒᵖ E]
    {i : (Module.End ℚ ℚ)ᵐᵒᵖ →ₗ[((Module.End ℚ ℚ)ᵐᵒᵖ)ᵐᵒᵖ] E}
    (hi : TauCeti.IsInjectiveEnvelope i) :
    ¬ IsSuperdecomposable ((Module.End ℚ ℚ)ᵐᵒᵖ)ᵐᵒᵖ E := by
  intro hE
  obtain ⟨I, hIne, hIunif⟩ := exists_uniform_rightIdeal_endOp_rat
  exact ((no_uniform_rightIdeal_iff_isSuperdecomposable_envelope hi).mpr hE I hIne) hIunif

/-- Concrete witness that `(Module.End ℚ ℚ)ᵐᵒᵖ` as a right module over itself is not
superdecomposable (and is in fact uniform and indecomposable). -/
theorem not_isSuperdecomposable_self_endOp_rat :
    ¬ IsSuperdecomposable ((Module.End ℚ ℚ)ᵐᵒᵖ)ᵐᵒᵖ (Module.End ℚ ℚ)ᵐᵒᵖ := by
  have := isSemiInjective_rat
  have := isCoretractable_rat
  let e : (ℚ ⧸ (⊥ : Submodule ℚ ℚ)) ≃ₗ[ℚ] ℚ := Submodule.quotEquivOfEqBot ⊥ rfl
  have hH : IsHollow ℚ (ℚ ⧸ (⊥ : Submodule ℚ ℚ)) :=
    (LinearEquiv.isHollow_iff e).mpr isLocalModule_rat.2.1
  have hunifTop :
      IsUniform ((Module.End ℚ ℚ)ᵐᵒᵖ)ᵐᵒᵖ
        (⊤ : Submodule ((Module.End ℚ ℚ)ᵐᵒᵖ)ᵐᵒᵖ (Module.End ℚ ℚ)ᵐᵒᵖ) := by
    rw [← endOpRightAnnihilator_bot (R := ℚ) (M := ℚ)]
    exact (IsHollow.isUniform_endOpRightAnnihilator bot_ne_top hH).2
  have hunifSelf : IsUniform ((Module.End ℚ ℚ)ᵐᵒᵖ)ᵐᵒᵖ (Module.End ℚ ℚ)ᵐᵒᵖ :=
    (_root_.LinearEquiv.isUniform_iff Submodule.topEquiv).mp hunifTop
  exact fun h ↦ h.not_isIndecomposableModule hunifSelf.isIndecomposableModule

/-- Negative `[Nontrivial]` witness: `ℤ` over `ℤ` is not semi-injective (`2 • id` is injective on
`ℤ ⧸ ⊥`, yet `id` does not factor through it). -/
theorem not_isSemiInjective_int : ¬ IsSemiInjective ℤ ℤ := by
  intro hSI
  let e : (ℤ ⧸ (⊥ : Submodule ℤ ℤ)) ≃ₗ[ℤ] ℤ := Submodule.quotEquivOfEqBot ⊥ rfl
  let k : (ℤ ⧸ (⊥ : Submodule ℤ ℤ)) →ₗ[ℤ] ℤ := (2 : ℤ) • e.toLinearMap
  have hk : Function.Injective k := by
    intro a b hab
    apply e.injective
    have hab' : (2 : ℤ) * e a = (2 : ℤ) * e b := by simpa [k, zsmul_eq_mul] using hab
    omega
  obtain ⟨h, hh⟩ := hSI.exists_comp_eq_of_injective ⊥ k e.toLinearMap hk
  have h1 := LinearMap.congr_fun hh (Submodule.Quotient.mk 1)
  have h2 : (2 : ℤ) * h 1 = 1 := by
    have hk1 : k (Submodule.Quotient.mk 1) = (2 : ℤ) • (1 : ℤ) := rfl
    have he1 : e.toLinearMap (Submodule.Quotient.mk 1) = 1 := rfl
    rw [LinearMap.comp_apply, hk1, he1, map_smul, zsmul_eq_mul] at h1
    exact h1
  omega

/-- Negative `[Nontrivial]` witness: `ℤ` over `ℤ` is not coretractable, since `ℤ ⧸ 2ℤ` has no
nonzero `ℤ`-linear map into `ℤ`. -/
theorem not_isCoretractable_int : ¬ IsCoretractable ℤ ℤ := by
  intro hC
  let N : Submodule ℤ ℤ := Ideal.span {(2 : ℤ)}
  have hN : N ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℤ) ∈ N := htop.symm ▸ Submodule.mem_top
    change (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} at h1
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    omega
  obtain ⟨f, hf⟩ := hC.exists_ne_zero_hom_quotient hN
  have hf1 : f (N.mkQ 1) = 0 := by
    have h2 : (2 : ℤ) • f (N.mkQ 1) = 0 := by
      rw [← map_smul]
      have hmem : (2 : ℤ) • (1 : ℤ) ∈ N :=
        Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
      have hmk : N.mkQ ((2 : ℤ) • (1 : ℤ)) = 0 :=
        (Submodule.Quotient.mk_eq_zero N).mpr hmem
      change f (N.mkQ ((2 : ℤ) • (1 : ℤ))) = 0
      rw [hmk, map_zero]
    rw [zsmul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  refine hf (LinearMap.ext fun x ↦ ?_)
  obtain ⟨z, rfl⟩ := N.mkQ_surjective x
  have hzx : N.mkQ z = z • N.mkQ (1 : ℤ) := by
    rw [← N.mkQ.map_smul z (1 : ℤ), smul_eq_mul, mul_one]
  rw [hzx, map_smul, hf1, smul_zero, LinearMap.zero_apply]

end Witnesses

end Module

end PaperLib
