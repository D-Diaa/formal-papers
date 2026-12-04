/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.Pushout
import Mathlib.CategoryTheory.Abelian.Refinements
import TauCeti.CategoryTheory.Abelian.AcyclicResolution
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp
import TauCeti.CategoryTheory.Abelian.Injective.Basic

/-!
# Right-Acyclic Objects and Canonical Acyclic Resolutions

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` admits injective
resolutions. An object `X : C` is *right-acyclic* for `F`
(`PaperLib.CategoryTheory.Functor.isRightAcyclic F X`) if every positive right derived functor
vanishes on `X`, i.e., `IsZero ((F.rightDerived (n + 1)).obj X)` for all `n : ℕ`.

This module establishes the general homological theory of `isRightAcyclic` under standard Lean
axioms and connects it to `TauCeti.CategoryTheory.Abelian.AcyclicResolution`:

* Unconditional closure properties (for any additive `F : C ⥤ D` with
  `[HasInjectiveResolutions C]`): invariance under isomorphisms and natural isomorphisms of
  functors, containment of injective objects and zero objects, stability under retracts, binary
  biproducts, and finite products, and total acyclicity when `F` is exact (`F.PreservesHomology`).
* Short-exact preservation and mutual-induction closure (when `[EnoughInjectives C]` and
  `[Limits.PreservesFiniteLimits F]`): any short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with
  `R¹F(X₁) = 0` (in particular, with `X₁` right-acyclic) is sent by `F` to a short exact sequence,
  and `isRightAcyclic F` is closed under extensions (`X₁, X₃ ↦ X₂`) and cokernels of
  monomorphisms (`X₁, X₂ ↦ X₃`).
* Canonical acyclic-resolution computation: because `isRightAcyclic F` satisfies the adapted-class
  axioms of `TauCeti.CategoryTheory.Abelian.AcyclicResolution`, any right-acyclic resolution
  `ι : X[0] ⟶ K` computes `RⁿF(X) ≅ Hⁿ(F(K))` compatibly with comparison morphisms to injective
  resolutions and naturally in morphisms of augmented resolutions and functorial resolutions.
* Non-vacuity and sharpness witnesses in `ModuleCat.{0} ℤ`: for the projective covariant Hom
  functor `Hom_ℤ(ℤ, -)`, `ℤ` is right-acyclic, whereas for `F := Hom_ℤ(ℤ/2ℤ, -)` on the short exact
  sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/2ℤ ⟶ 0`, `F` fails to preserve short exactness and `ℤ` is not
  `F`-acyclic, demonstrating sharpness of the `R¹F(X₁) = 0` hypothesis.

All public declarations live in `namespace PaperLib.CategoryTheory.Functor`.

## Main definitions

* `PaperLib.CategoryTheory.Functor.isRightAcyclic`: object property of `F`-right-acyclic objects.
* `PaperLib.CategoryTheory.Functor.rightDerivedObjIsoOfIsRightAcyclic`,
  `PaperLib.CategoryTheory.Functor.rightDerivedIsoOfIsRightAcyclic`: canonical computation of
  right derived functors from `isRightAcyclic`-resolutions.
* `PaperLib.CategoryTheory.Functor.mulTwoZModShortComplex`: the multiplication-by-2 short exact
  sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ZMod 2 ⟶ 0` in `ModuleCat.{0} ℤ`.

## Main results

* `PaperLib.CategoryTheory.Functor.instIsClosedUnderIsomorphismsIsRightAcyclic`,
  `PaperLib.CategoryTheory.Functor.isRightAcyclic_of_injective`,
  `PaperLib.CategoryTheory.Functor.isRightAcyclic_of_isZero`,
  `PaperLib.CategoryTheory.Functor.isRightAcyclic_zero`,
  `PaperLib.CategoryTheory.Functor.isRightAcyclic_of_retract`,
  `PaperLib.CategoryTheory.Functor.isRightAcyclic_biprod`,
  `PaperLib.CategoryTheory.Functor.isRightAcyclic_pi`,
  `PaperLib.CategoryTheory.Functor.isRightAcyclic_of_preservesHomology`,
  `PaperLib.CategoryTheory.Functor.isRightAcyclic_iff_of_iso`: unconditional permanence and closure
  properties of `isRightAcyclic F`.
* `PaperLib.CategoryTheory.Functor.epi_map_g_of_shortExact_of_isZero_rightDerived_one`,
  `PaperLib.CategoryTheory.Functor.shortExact_map_of_shortExact_of_isZero_rightDerived_one`,
  `PaperLib.CategoryTheory.Functor.shortExact_map_of_isRightAcyclic`,
  `PaperLib.CategoryTheory.Functor.isRightAcyclic_X₂_of_shortExact`,
  `PaperLib.CategoryTheory.Functor.isRightAcyclic_X₃_of_shortExact`: short-exact preservation under
  `R¹F(X₁) = 0` and closure of `isRightAcyclic F` under extensions and cokernels of monomorphisms.
* `PaperLib.CategoryTheory.Functor.quasiIso_map_of_isRightAcyclic`,
  `PaperLib.CategoryTheory.Functor.rightDerivedObjIsoOfIsRightAcyclic_hom_comp_homologyMap`,
  `PaperLib.CategoryTheory.Functor.rightDerivedObjIsoOfIsRightAcyclic_hom_naturality`,
  `PaperLib.CategoryTheory.Functor.rightDerivedIsoOfIsRightAcyclic_app`: quasi-isomorphism and
  naturality properties for right-acyclic resolutions.
* `PaperLib.CategoryTheory.Functor.shortExact_mulTwoZModShortComplex`,
  `PaperLib.CategoryTheory.Functor.isRightAcyclic_linearCoyoneda_int_self`,
  `PaperLib.CategoryTheory.Functor.not_shortExact_map_linearCoyoneda_zmodTwo_mulTwo`,
  `PaperLib.CategoryTheory.Functor.not_isRightAcyclic_linearCoyoneda_zmodTwo_int`: concrete
  `ModuleCat ℤ` non-vacuity and sharpness theorems.

## References

* A. Grothendieck, *Sur quelques points d'algèbre homologique, I*, Tôhoku Math. J. **9** (1957),
  119–221, doi:10.2748/tmj/1178244839.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136,
  ISBN 0-521-43500-5.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Springer, 2006,
  doi:10.1007/3-540-27950-4.
* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956.
-/

public section

open CategoryTheory Limits ZeroObject

universe v₁ v₂ u₁ u₂

namespace PaperLib.CategoryTheory.Functor

/-! ### Definition and unconditional closure properties -/

section Basic

private lemma isZero_map_of_retract {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] {X Y : C} (G : C ⥤ D)
    (r : Retract X Y) (hY : Limits.IsZero (G.obj Y)) : Limits.IsZero (G.obj X) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  have hzero : G.map r.i = 0 := hY.eq_of_tgt _ _
  calc
    𝟙 (G.obj X) = G.map (r.i ≫ r.r) := by rw [r.retract, CategoryTheory.Functor.map_id]
    _ = G.map r.i ≫ G.map r.r := G.map_comp _ _
    _ = 0 := by rw [hzero, zero_comp]

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- An object `X : C` is *right-acyclic* for an additive functor `F : C ⥤ D` if every positive
right derived functor `R^{n+1} F` vanishes on `X`. -/
@[expose]
def isRightAcyclic : ObjectProperty C :=
  fun X ↦ ∀ n : ℕ, Limits.IsZero ((F.rightDerived (n + 1)).obj X)

/-- Definitional unfolding of `PaperLib.CategoryTheory.Functor.isRightAcyclic`. -/
lemma isRightAcyclic_def :
    isRightAcyclic F = fun X ↦ ∀ n : ℕ, Limits.IsZero ((F.rightDerived (n + 1)).obj X) := by
  rfl

/-- Characterization of `PaperLib.CategoryTheory.Functor.isRightAcyclic` by vanishing of all
positive right derived functors. -/
@[grind =]
lemma isRightAcyclic_iff (X : C) :
    isRightAcyclic F X ↔ ∀ n : ℕ, Limits.IsZero ((F.rightDerived (n + 1)).obj X) := by
  rfl

/-- Right-acyclicity for `F` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsRightAcyclic :
    (isRightAcyclic F).IsClosedUnderIsomorphisms where
  of_iso e hX n := (hX n).of_iso ((F.rightDerived (n + 1)).mapIso e).symm

/-- Every injective object is right-acyclic for any additive functor `F`. -/
theorem isRightAcyclic_of_injective (Y : C) [Injective Y] : isRightAcyclic F Y :=
  fun n ↦ F.isZero_rightDerived_obj_injective_succ n Y

/-- Every zero object is right-acyclic for any additive functor `F`. -/
theorem isRightAcyclic_of_isZero {Y : C} (hY : Limits.IsZero Y) : isRightAcyclic F Y :=
  fun n ↦ (F.rightDerived (n + 1)).map_isZero hY

/-- The chosen zero object is right-acyclic for any additive functor `F`. -/
theorem isRightAcyclic_zero : isRightAcyclic F (0 : C) :=
  isRightAcyclic_of_isZero F (Limits.isZero_zero C)

/-- Right-acyclicity is inherited by retracts. -/
theorem isRightAcyclic_of_retract {X Y : C} (r : Retract X Y) (hY : isRightAcyclic F Y) :
    isRightAcyclic F X :=
  fun n ↦ isZero_map_of_retract (F.rightDerived (n + 1)) r (hY n)

/-- Right-acyclicity is closed under binary biproducts. -/
theorem isRightAcyclic_biprod {X Y : C} (hX : isRightAcyclic F X) (hY : isRightAcyclic F Y) :
    isRightAcyclic F (X ⊞ Y) := fun n ↦ by
  have _ : Limits.PreservesBinaryBiproduct X Y (F.rightDerived (n + 1)) :=
    Limits.preservesBinaryBiproduct_of_preservesBiproduct (F.rightDerived (n + 1)) X Y
  refine Limits.IsZero.of_iso ?_ ((F.rightDerived (n + 1)).mapBiprod X Y)
  exact (Limits.biprod_isZero_iff _ _).mpr ⟨hX n, hY n⟩

/-- Right-acyclicity is closed under arbitrary finite products. -/
theorem isRightAcyclic_pi {ι : Type*} [Finite ι] (X : ι → C) [Limits.HasProduct X]
    (hX : ∀ i, isRightAcyclic F (X i)) : isRightAcyclic F (∏ᶜ X) := fun n ↦ by
  have _ : Limits.PreservesLimitsOfShape (Discrete ι) (F.rightDerived (n + 1)) := inferInstance
  have hlim : Limits.IsLimit ((F.rightDerived (n + 1)).mapCone (Limits.limit.cone
      (Discrete.functor X))) :=
    Limits.isLimitOfPreserves (F.rightDerived (n + 1)) (Limits.limit.isLimit _)
  rw [Limits.IsZero.iff_id_eq_zero]
  refine hlim.hom_ext fun ⟨i⟩ ↦ ?_
  exact (hX i n).eq_of_tgt _ _

/-- If an additive functor `F` is exact (`PreservesHomology`), then every object is `F`-acyclic. -/
theorem isRightAcyclic_of_preservesHomology [F.PreservesHomology] (X : C) :
    isRightAcyclic F X :=
  fun n ↦ F.isZero_rightDerived_succ X n

/-- Naturally isomorphic additive functors have the same right-acyclic objects. -/
theorem isRightAcyclic_iff_of_iso {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) (X : C) : isRightAcyclic F X ↔ isRightAcyclic G X :=
  forall_congr' fun n ↦ ((NatIso.rightDerived e (n + 1)).app X).isZero_iff

end Basic

/-! ### Short-exact preservation and mutual-induction closure -/

section LeftExact

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]

/-- Given a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` and an embedding `i : X₁ ⟶ I` into an
injective object, the pushout `P := pushout S.f i` fits into a short exact sequence
`0 ⟶ X₂ ⟶ P ⟶ cokernel i ⟶ 0` and admits `X₃` as a retract. -/
private lemma pushout_shortExact_and_retract {S : ShortComplex C} (hS : S.ShortExact)
    {I : C} [Injective I] (i : S.X₁ ⟶ I) [Mono i] :
    ∃ (P : C) (S' : ShortComplex C),
      S'.ShortExact ∧ S'.X₁ = S.X₂ ∧ S'.X₂ = P ∧ S'.X₃ = cokernel i ∧
        Nonempty (Retract S.X₃ P) := by
  have _ : Mono S.f := hS.mono_f
  let P := pushout S.f i
  let j : S.X₂ ⟶ P := pushout.inl S.f i
  have _ : Mono j := inferInstance
  let p : P ⟶ cokernel i := pushout.desc 0 (cokernel.π i) (by simp)
  have hjp : j ≫ p = 0 := by simp [j, p]
  let S' : ShortComplex C := ShortComplex.mk j p hjp
  have hS' : S'.ShortExact := by
    have h_colim : IsColimit (CokernelCofork.ofπ p hjp) := by
      refine Cofork.IsColimit.mk' _ fun s ↦ ?_
      have hcomm : i ≫ (pushout.inr S.f i ≫ s.π) = 0 := by
        rw [← Category.assoc, ← pushout.condition, Category.assoc, CokernelCofork.condition,
          comp_zero]
      refine ⟨cokernel.desc i (pushout.inr S.f i ≫ s.π) hcomm, ?_, fun {m} hm ↦ ?_⟩
      · refine pushout.hom_ext ?_ ?_
        · simp [p]
        · simp [p]
      · refine (cancel_epi (cokernel.π i)).mp ?_
        have h' : pushout.inr S.f i ≫ p = cokernel.π i := by simp [p]
        have hm' : p ≫ m = s.π := hm
        rw [cokernel.π_desc, ← h', Category.assoc, hm']
    refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ h_colim)
      inferInstance (Cofork.IsColimit.epi h_colim)
  have hpushSE : (S.push i).ShortExact := hS.push i
  have hsplit_mono : IsSplitMono (S.push i).f :=
    (TauCeti.injective_iff_forall_isSplitMono I).mp inferInstance (S.push i).f
  let sp : (S.push i).Splitting :=
    ShortComplex.Splitting.ofExactOfRetraction (S.push i) hpushSE.exact
      (retraction (S.push i).f) (IsSplitMono.id _) hpushSE.epi_g
  refine ⟨P, S', hS', rfl, rfl, rfl, ⟨⟨sp.s, (S.push i).g, sp.s_g⟩⟩⟩

/-- Given a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` and an embedding `ι : X₂ ⟶ J`, the
short complex `0 ⟶ X₃ ⟶ coker(f ≫ ι) ⟶ coker ι ⟶ 0` is short exact with `g ≫ u = ι ≫ π`
and `π ≫ v = cokernel.π ι`. -/
private lemma exists_shortExact_cokernel_embedding {S : ShortComplex C} (hS : S.ShortExact)
    {J : C} (ι : S.X₂ ⟶ J) [Mono ι] :
    ∃ (u : S.X₃ ⟶ cokernel (S.f ≫ ι)) (v : cokernel (S.f ≫ ι) ⟶ cokernel ι)
      (huv : u ≫ v = 0),
      (ShortComplex.mk u v huv).ShortExact ∧
        S.g ≫ u = ι ≫ cokernel.π (S.f ≫ ι) ∧
        cokernel.π (S.f ≫ ι) ≫ v = cokernel.π ι := by
  have _ : Mono S.f := hS.mono_f
  have _ : Mono (S.f ≫ ι) := mono_comp S.f ι
  let πfι := cokernel.π (S.f ≫ ι)
  let c₁ : CokernelCofork S.f := CokernelCofork.ofπ S.g S.zero
  let c₂ : CokernelCofork (S.f ≫ ι) := CokernelCofork.ofπ πfι (cokernel.condition _)
  let c₃ : CokernelCofork ι := CokernelCofork.ofπ (cokernel.π ι) (cokernel.condition ι)
  let u : S.X₃ ⟶ cokernel (S.f ≫ ι) :=
    hS.gIsCokernel.desc (CokernelCofork.ofπ (ι ≫ πfι) (by
      rw [← Category.assoc]
      exact cokernel.condition _))
  have hu : S.g ≫ u = ι ≫ πfι := hS.gIsCokernel.fac _ .one
  let v : cokernel (S.f ≫ ι) ⟶ cokernel ι :=
    cokernel.desc (S.f ≫ ι) (cokernel.π ι)
      (by rw [Category.assoc, cokernel.condition, comp_zero])
  have hv : πfι ≫ v = cokernel.π ι := cokernel.π_desc _ _ _
  have huv : u ≫ v = 0 := TauCeti.comp_eq_zero_of_epi hS.epi_g (cokernel.condition ι) hu hv
  have hU : (ShortComplex.mk u v huv).ShortExact :=
    TauCeti.shortExact_of_isColimit_cokernelCofork (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
      rfl inferInstance hS.gIsCokernel (cokernelIsCokernel _) (cokernelIsCokernel _) hu hv
  exact ⟨u, v, huv, hU, hu, hv⟩

private lemma cokernelShortComplex_shortExact {A B : C} (m : A ⟶ B) [Mono m] :
    (ShortComplex.mk m (cokernel.π m) (cokernel.condition m)).ShortExact :=
  { exact := ShortComplex.cokernelSequence_exact m
    mono_f := inferInstance
    epi_g := inferInstance }

variable [EnoughInjectives C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- The cokernel of a monomorphism from a right-acyclic object into an injective object is
right-acyclic. -/
private lemma isRightAcyclic_X₃_of_shortExact_of_injective {S : ShortComplex C}
    (hS : S.ShortExact) [Injective S.X₂] (h₁ : isRightAcyclic F S.X₁) :
    isRightAcyclic F S.X₃ :=
  fun n ↦ (F.isZero_rightDerived_obj_X₃_iff hS n).2 (h₁ (n + 1))

/-- At a fixed degree `k`, extension closure for `R^{k+1} F` implies quotient closure for
`R^{k+1} F` via pushout along an injective embedding `S.X₁ ⟶ I`. -/
private lemma isZero_rightDerived_X₃_of_extension_step {k : ℕ}
    (hext : ∀ (S : ShortComplex C), S.ShortExact → isRightAcyclic F S.X₁ →
      isRightAcyclic F S.X₃ → Limits.IsZero ((F.rightDerived (k + 1)).obj S.X₂))
    {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : isRightAcyclic F S.X₁) (h₂ : isRightAcyclic F S.X₂) :
    Limits.IsZero ((F.rightDerived (k + 1)).obj S.X₃) := by
  let i : S.X₁ ⟶ Injective.under S.X₁ := Injective.ι S.X₁
  have hQ : isRightAcyclic F (cokernel i) :=
    isRightAcyclic_X₃_of_shortExact_of_injective F (cokernelShortComplex_shortExact i) h₁
  obtain ⟨P, S', hS', hX₁, hX₂, hX₃, ⟨r⟩⟩ := pushout_shortExact_and_retract hS i
  have hP : Limits.IsZero ((F.rightDerived (k + 1)).obj P) := by
    rw [← hX₂]
    exact hext S' hS' (hX₁ ▸ h₂) (hX₃ ▸ hQ)
  exact isZero_map_of_retract (F.rightDerived (k + 1)) r hP

variable [Limits.PreservesFiniteLimits F]

/-- If `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is short exact and `R¹F(X₁) = 0`, then `F(X₂ ⟶ X₃)` is an
epimorphism for any left-exact additive functor `F`. -/
theorem epi_map_g_of_shortExact_of_isZero_rightDerived_one {S : ShortComplex C}
    (hS : S.ShortExact) (h₁ : Limits.IsZero ((F.rightDerived 1).obj S.X₁)) :
    Epi (F.map S.g) := by
  let ι : S.X₂ ⟶ Injective.under S.X₂ := Injective.ι S.X₂
  have _ : Mono S.f := hS.mono_f
  have _ : Mono (S.f ≫ ι) := mono_comp S.f ι
  let T : ShortComplex C :=
    ShortComplex.mk (S.f ≫ ι) (cokernel.π (S.f ≫ ι)) (cokernel.condition _)
  have hT : T.ShortExact := cokernelShortComplex_shortExact (S.f ≫ ι)
  have _ : Epi (F.map T.g) := (F.epi_map_g_iff_isZero_rightDerived_one hT).2 h₁
  obtain ⟨u, v, huv, hU, hu, hv⟩ := exists_shortExact_cokernel_embedding hS ι
  rw [epi_iff_surjective_up_to_refinements]
  intro A x
  have hxv : (x ≫ F.map u) ≫ F.map v = 0 := by
    rw [Category.assoc, ← F.map_comp, huv, F.map_zero, comp_zero]
  obtain ⟨A₁, π₁, _, y, hy⟩ := surjective_up_to_refinements_of_epi (F.map T.g) (x ≫ F.map u)
  have hy0 : y ≫ F.map (cokernel.π ι) = 0 := by
    rw [← hv, F.map_comp, ← Category.assoc, ← hy, Category.assoc, hxv, comp_zero]
  have hιF : (ShortComplex.mk (F.map ι) (F.map (cokernel.π ι))
      (by rw [← F.map_comp, cokernel.condition, F.map_zero])).Exact :=
    (ShortComplex.cokernelSequence_exact ι).map_of_mono_of_preservesKernel F inferInstance
      inferInstance
  obtain ⟨A₂, π₂, _, z, hz⟩ := hιF.exact_up_to_refinements y hy0
  refine ⟨A₂, π₂ ≫ π₁, epi_comp _ _, z, ?_⟩
  have _ : Mono (F.map u) := by
    have _ : Mono u := hU.mono_f
    infer_instance
  apply (cancel_mono (F.map u)).mp
  have hFu : F.map S.g ≫ F.map u = F.map ι ≫ F.map T.g := by
    rw [← F.map_comp, hu, F.map_comp]
  have hz' : π₂ ≫ y = z ≫ F.map ι := hz
  calc
    ((π₂ ≫ π₁) ≫ x) ≫ F.map u = π₂ ≫ (π₁ ≫ x ≫ F.map u) := by
      rw [Category.assoc, Category.assoc]
    _ = (π₂ ≫ y) ≫ F.map T.g := by rw [hy, Category.assoc]
    _ = z ≫ (F.map ι ≫ F.map T.g) := by rw [hz', Category.assoc]
    _ = (z ≫ F.map S.g) ≫ F.map u := by rw [← hFu, Category.assoc]

/-- If `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is short exact and `R¹F(X₁) = 0`, then `F` sends `S` to a short
exact sequence. -/
theorem shortExact_map_of_shortExact_of_isZero_rightDerived_one {S : ShortComplex C}
    (hS : S.ShortExact) (h₁ : Limits.IsZero ((F.rightDerived 1).obj S.X₁)) :
    (S.map F).ShortExact :=
  { exact := hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
    mono_f := have := hS.mono_f; inferInstanceAs (Mono (F.map S.f))
    epi_g := epi_map_g_of_shortExact_of_isZero_rightDerived_one F hS h₁ }

/-- If `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is short exact and `X₁` is `F`-acyclic, then `F` sends `S` to a
short exact sequence. -/
theorem shortExact_map_of_isRightAcyclic {S : ShortComplex C}
    (hS : S.ShortExact) (h₁ : isRightAcyclic F S.X₁) : (S.map F).ShortExact :=
  shortExact_map_of_shortExact_of_isZero_rightDerived_one F hS (h₁ 0)

/-- Mutual induction on degree `n : ℕ`: at each degree `n`, both extensions (`X₁, X₃ ↦ X₂`) and
cokernels of monomorphisms (`X₁, X₂ ↦ X₃`) among `F`-acyclic objects have vanishing
`R^{n+1} F`. -/
private lemma isZero_rightDerived_succ_extension_and_quotient :
    ∀ n : ℕ,
      (∀ (S : ShortComplex C), S.ShortExact → isRightAcyclic F S.X₁ → isRightAcyclic F S.X₃ →
        Limits.IsZero ((F.rightDerived (n + 1)).obj S.X₂)) ∧
      (∀ (S : ShortComplex C), S.ShortExact → isRightAcyclic F S.X₁ → isRightAcyclic F S.X₂ →
        Limits.IsZero ((F.rightDerived (n + 1)).obj S.X₃))
  | 0 => by
    have hext : ∀ (S : ShortComplex C), S.ShortExact → isRightAcyclic F S.X₁ →
        isRightAcyclic F S.X₃ → Limits.IsZero ((F.rightDerived 1).obj S.X₂) := by
      intro S hS h₁ h₃
      let ι : S.X₂ ⟶ Injective.under S.X₂ := Injective.ι S.X₂
      have _ : Mono S.f := hS.mono_f
      have _ : Mono (S.f ≫ ι) := mono_comp S.f ι
      let T : ShortComplex C :=
        ShortComplex.mk (S.f ≫ ι) (cokernel.π (S.f ≫ ι)) (cokernel.condition _)
      have hT : T.ShortExact := cokernelShortComplex_shortExact (S.f ≫ ι)
      have _ : Epi (F.map T.g) := (F.epi_map_g_iff_isZero_rightDerived_one hT).2 (h₁ 0)
      obtain ⟨u, v, huv, hU, _, hv⟩ := exists_shortExact_cokernel_embedding hS ι
      have _ : Epi (F.map v) :=
        epi_map_g_of_shortExact_of_isZero_rightDerived_one F hU (h₃ 0)
      let E : ShortComplex C := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
      have hE : E.ShortExact := cokernelShortComplex_shortExact ι
      have hEpi : Epi (F.map E.g) := by
        change Epi (F.map (cokernel.π ι))
        rw [← hv, F.map_comp]
        exact epi_comp _ _
      exact (F.epi_map_g_iff_isZero_rightDerived_one hE).1 hEpi
    exact ⟨hext, fun _ hS h₁ h₂ ↦ isZero_rightDerived_X₃_of_extension_step F hext hS h₁ h₂⟩
  | n + 1 => by
    obtain ⟨_, hquot_prev⟩ := isZero_rightDerived_succ_extension_and_quotient n
    have hext : ∀ (S : ShortComplex C), S.ShortExact → isRightAcyclic F S.X₁ →
        isRightAcyclic F S.X₃ → Limits.IsZero ((F.rightDerived (n + 2)).obj S.X₂) := by
      intro S hS h₁ h₃
      let ι : S.X₂ ⟶ Injective.under S.X₂ := Injective.ι S.X₂
      have _ : Mono S.f := hS.mono_f
      have _ : Mono (S.f ≫ ι) := mono_comp S.f ι
      let T : ShortComplex C :=
        ShortComplex.mk (S.f ≫ ι) (cokernel.π (S.f ≫ ι)) (cokernel.condition _)
      have hT : T.ShortExact := cokernelShortComplex_shortExact (S.f ≫ ι)
      have hW : isRightAcyclic F T.X₃ :=
        isRightAcyclic_X₃_of_shortExact_of_injective F hT h₁
      obtain ⟨u, v, huv, hU, _, _⟩ := exists_shortExact_cokernel_embedding hS ι
      have hQ : Limits.IsZero ((F.rightDerived (n + 1)).obj (cokernel ι)) :=
        hquot_prev (ShortComplex.mk u v huv) hU h₃ hW
      exact hQ.of_iso (F.rightDerivedObjX₁IsoOfShortExact (cokernelShortComplex_shortExact ι) n)
    exact ⟨hext, fun _ hS h₁ h₂ ↦ isZero_rightDerived_X₃_of_extension_step F hext hS h₁ h₂⟩

/-- Right-acyclicity is closed under extensions: in a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, if `X₁` and `X₃` are `F`-acyclic, then so is `X₂`. -/
theorem isRightAcyclic_X₂_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : isRightAcyclic F S.X₁) (h₃ : isRightAcyclic F S.X₃) : isRightAcyclic F S.X₂ :=
  fun n ↦ (isZero_rightDerived_succ_extension_and_quotient F n).1 S hS h₁ h₃

/-- Right-acyclicity is closed under cokernels of monomorphisms: in a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, if `X₁` and `X₂` are `F`-acyclic, then so is `X₃`. -/
theorem isRightAcyclic_X₃_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : isRightAcyclic F S.X₁) (h₂ : isRightAcyclic F S.X₂) : isRightAcyclic F S.X₃ :=
  fun n ↦ (isZero_rightDerived_succ_extension_and_quotient F n).2 S hS h₁ h₂

/-! ### Canonical acyclic-resolution computation of right derived functors -/

section AcyclicResolution

open CochainComplex

/-- If `ι : X[0] ⟶ K` is a resolution of `X` by `F`-right-acyclic objects and `φ : K ⟶ I` is a
comparison map to an injective resolution `I` of `X` compatible with `ι`, then `F(φ)` is a
quasi-isomorphism. -/
theorem quasiIso_map_of_isRightAcyclic {X : C} {K : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj X ⟶ K) [QuasiIso ι]
    (hK : ∀ n, isRightAcyclic F (K.X n)) (I : InjectiveResolution X)
    (φ : K ⟶ I.cocomplex) (hφ : ι ≫ φ = I.ι) :
    QuasiIso ((F.mapHomologicalComplex _).map φ) :=
  InjectiveResolution.quasiIso_map_of_comp_eq F (isRightAcyclic F)
    (fun Y _ ↦ isRightAcyclic_of_injective F Y)
    (fun _ hS h₁ h₂ ↦ isRightAcyclic_X₃_of_shortExact F hS h₁ h₂)
    (fun _ hS h₁ _ ↦ shortExact_map_of_isRightAcyclic F hS h₁)
    ι hK I φ hφ

/-- **Right derived functors from right-acyclic resolutions.** For any resolution `ι : X[0] ⟶ K`
of `X` by `F`-right-acyclic objects, there is a canonical isomorphism
`RⁿF(X) ≅ Hⁿ(F(K))` in every degree `n : ℕ`. -/
noncomputable def rightDerivedObjIsoOfIsRightAcyclic {X : C} {K : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj X ⟶ K) [QuasiIso ι]
    (hK : ∀ n, isRightAcyclic F (K.X n)) (n : ℕ) :
    (F.rightDerived n).obj X ≅
      (HomologicalComplex.homologyFunctor D _ n).obj ((F.mapHomologicalComplex _).obj K) :=
  F.rightDerivedObjIsoOfResolution (isRightAcyclic F)
    (fun Y _ ↦ isRightAcyclic_of_injective F Y)
    (fun _ hS h₁ h₂ ↦ isRightAcyclic_X₃_of_shortExact F hS h₁ h₂)
    (fun _ hS h₁ _ ↦ shortExact_map_of_isRightAcyclic F hS h₁)
    ι hK n

/-- The canonical isomorphism `rightDerivedObjIsoOfIsRightAcyclic` is compatible with the
identification of `RⁿF(X)` via any injective resolution `I` and comparison map `φ : K ⟶ I`. -/
@[reassoc]
lemma rightDerivedObjIsoOfIsRightAcyclic_hom_comp_homologyMap {X : C} {K : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj X ⟶ K) [QuasiIso ι]
    (hK : ∀ n, isRightAcyclic F (K.X n)) (n : ℕ) (I : InjectiveResolution X)
    (φ : K ⟶ I.cocomplex) (hφ : ι ≫ φ = I.ι) :
    (rightDerivedObjIsoOfIsRightAcyclic F ι hK n).hom ≫
      (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map φ =
        (I.isoRightDerivedObj F n).hom :=
  F.rightDerivedObjIsoOfResolution_hom_comp_homologyMap (isRightAcyclic F)
    (fun Y _ ↦ isRightAcyclic_of_injective F Y)
    (fun _ hS h₁ h₂ ↦ isRightAcyclic_X₃_of_shortExact F hS h₁ h₂)
    (fun _ hS h₁ _ ↦ shortExact_map_of_isRightAcyclic F hS h₁)
    ι hK n I φ hφ

/-- The computation of `RⁿF` by right-acyclic resolutions is natural in morphisms of augmented
resolutions. -/
@[reassoc]
lemma rightDerivedObjIsoOfIsRightAcyclic_hom_naturality {X Y : C} {K L : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj X ⟶ K) [QuasiIso ι]
    (hK : ∀ n, isRightAcyclic F (K.X n))
    (κ : (CochainComplex.single₀ C).obj Y ⟶ L) [QuasiIso κ]
    (hL : ∀ n, isRightAcyclic F (L.X n))
    (f : X ⟶ Y) (φ : K ⟶ L) (hφ : ι ≫ φ = (CochainComplex.single₀ C).map f ≫ κ) (n : ℕ) :
    (F.rightDerived n).map f ≫ (rightDerivedObjIsoOfIsRightAcyclic F κ hL n).hom =
      (rightDerivedObjIsoOfIsRightAcyclic F ι hK n).hom ≫
        (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map φ :=
  F.rightDerivedObjIsoOfResolution_hom_naturality (isRightAcyclic F)
    (fun Z _ ↦ isRightAcyclic_of_injective F Z)
    (fun _ hS h₁ h₂ ↦ isRightAcyclic_X₃_of_shortExact F hS h₁ h₂)
    (fun _ hS h₁ _ ↦ shortExact_map_of_isRightAcyclic F hS h₁)
    ι hK κ hL f φ hφ n

/-- A functorial resolution by `F`-right-acyclic objects computes `RⁿF` naturally. -/
noncomputable def rightDerivedIsoOfIsRightAcyclic (K : C ⥤ CochainComplex C ℕ)
    (ι : CochainComplex.single₀ C ⟶ K) [∀ X, QuasiIso (ι.app X)]
    (hK : ∀ X n, isRightAcyclic F ((K.obj X).X n)) (n : ℕ) :
    F.rightDerived n ≅
      K ⋙ F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n :=
  F.rightDerivedIsoOfResolution (isRightAcyclic F)
    (fun Z _ ↦ isRightAcyclic_of_injective F Z)
    (fun _ hS h₁ h₂ ↦ isRightAcyclic_X₃_of_shortExact F hS h₁ h₂)
    (fun _ hS h₁ _ ↦ shortExact_map_of_isRightAcyclic F hS h₁)
    K ι hK n

/-- Components of `rightDerivedIsoOfIsRightAcyclic` agree with
`rightDerivedObjIsoOfIsRightAcyclic`. -/
@[simp]
lemma rightDerivedIsoOfIsRightAcyclic_app (K : C ⥤ CochainComplex C ℕ)
    (ι : CochainComplex.single₀ C ⟶ K) [∀ X, QuasiIso (ι.app X)]
    (hK : ∀ X n, isRightAcyclic F ((K.obj X).X n)) (n : ℕ) (X : C) :
    (rightDerivedIsoOfIsRightAcyclic F K ι hK n).app X =
      rightDerivedObjIsoOfIsRightAcyclic F (ι.app X) (hK X) n :=
  F.rightDerivedIsoOfResolution_app (isRightAcyclic F)
    (fun Z _ ↦ isRightAcyclic_of_injective F Z)
    (fun _ hS h₁ h₂ ↦ isRightAcyclic_X₃_of_shortExact F hS h₁ h₂)
    (fun _ hS h₁ _ ↦ shortExact_map_of_isRightAcyclic F hS h₁)
    K ι hK n X

end AcyclicResolution

end LeftExact

/-! ### Concrete non-vacuity and sharpness witnesses in `ModuleCat.{0} ℤ` -/

section IntWitnesses

/-- The covariant Hom functor `(linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj (Opposite.op M)` preserves
all finite limits. -/
private lemma preservesFiniteLimits_linearCoyoneda_moduleCat (M : ModuleCat.{0} ℤ) :
    Limits.PreservesFiniteLimits
      ((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj (Opposite.op M)) := by
  have _ : Limits.PreservesLimitsOfSize.{0, 0}
      (((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj (Opposite.op M)) ⋙
        forget (ModuleCat.{0} ℤ)) :=
    inferInstanceAs (Limits.PreservesLimitsOfSize.{0, 0} (coyoneda.obj (Opposite.op M)))
  have _ : Limits.PreservesLimitsOfSize.{0, 0}
      ((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj (Opposite.op M)) :=
    Limits.preservesLimits_of_reflects_of_preserves
      ((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj (Opposite.op M))
      (forget (ModuleCat.{0} ℤ))
  exact Limits.preservesFiniteLimits_of_preservesFiniteLimitsOfSize _ fun _ _ _ ↦ inferInstance

/-- Because `ℤ` is projective in `ModuleCat.{0} ℤ`, the covariant Hom functor `Hom_ℤ(ℤ, -)`
preserves homology. -/
private lemma preservesHomology_linearCoyoneda_int :
    ((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj
      (Opposite.op (ModuleCat.of ℤ ℤ))).PreservesHomology := by
  let F := (linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj (Opposite.op (ModuleCat.of ℤ ℤ))
  have _ : Limits.PreservesFiniteLimits F :=
    preservesFiniteLimits_linearCoyoneda_moduleCat (ModuleCat.of ℤ ℤ)
  have _ : Projective (ModuleCat.of ℤ ℤ) :=
    (ModuleCat.of ℤ ℤ).projective_of_categoryTheory_projective
  have hshort : ∀ (S : ShortComplex (ModuleCat.{0} ℤ)), S.ShortExact → (S.map F).ShortExact := by
    intro S hS
    refine
      { exact := hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
        mono_f := have := hS.mono_f; inferInstanceAs (Mono (F.map S.f))
        epi_g := ?_ }
    rw [ModuleCat.epi_iff_surjective]
    intro φ
    have _ : Epi S.g := hS.epi_g
    exact ⟨Projective.factorThru φ S.g, Projective.factorThru_comp φ S.g⟩
  exact ((CategoryTheory.Functor.exact_tfae F).out 1 3).mp hshort

/-- Non-vacuity witness: `ℤ` is right-acyclic for the covariant Hom functor
`(linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj (Opposite.op (ModuleCat.of ℤ ℤ))`. -/
theorem isRightAcyclic_linearCoyoneda_int_self :
    isRightAcyclic
      ((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj (Opposite.op (ModuleCat.of ℤ ℤ)))
      (ModuleCat.of ℤ ℤ) := by
  have _ : ((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj
      (Opposite.op (ModuleCat.of ℤ ℤ))).PreservesHomology :=
    preservesHomology_linearCoyoneda_int
  exact isRightAcyclic_of_preservesHomology _ _

/-- The multiplication-by-2 short exact sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ZMod 2 ⟶ 0` in
`ModuleCat.{0} ℤ`. -/
@[expose]
def mulTwoZModShortComplex : ShortComplex (ModuleCat.{0} ℤ) where
  X₁ := ModuleCat.of ℤ ℤ
  X₂ := ModuleCat.of ℤ ℤ
  X₃ := ModuleCat.of ℤ (ZMod 2)
  f := ModuleCat.ofHom
    { toFun := fun n ↦ 2 * n
      map_add' := fun a b ↦ mul_add 2 a b
      map_smul' := fun r x ↦ by simp [mul_left_comm] }
  g := ModuleCat.ofHom
    { toFun := fun n ↦ (n : ZMod 2)
      map_add' := fun a b ↦ Int.cast_add a b
      map_smul' := fun r x ↦ by simp }
  zero := by
    ext
    change ((2 * (1 : ℤ) : ℤ) : ZMod 2) = 0
    decide

/-- The multiplication-by-2 sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ZMod 2 ⟶ 0` is short exact in
`ModuleCat.{0} ℤ`. -/
theorem shortExact_mulTwoZModShortComplex : mulTwoZModShortComplex.ShortExact := by
  have hmono : Mono mulTwoZModShortComplex.f := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    let a' : ℤ := a
    let b' : ℤ := b
    have hab' : (2 : ℤ) * a' = 2 * b' := hab
    exact show a' = b' from mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hab'
  have hepi : Epi mulTwoZModShortComplex.g := by
    rw [ModuleCat.epi_iff_surjective]
    intro (x : ZMod 2)
    exact ⟨(x.val : ℤ), by change ((x.val : ℤ) : ZMod 2) = x; simp⟩
  have hex : mulTwoZModShortComplex.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro (x : ℤ) hx
    have hcast : (x : ZMod 2) = 0 := hx
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hcast with ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  exact ShortComplex.ShortExact.mk' hex hmono hepi

/-- Sharpness witness: for `F := Hom_ℤ(ℤ/2ℤ, -)` on the short exact sequence
`0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/2ℤ ⟶ 0`, `F` fails to preserve short exactness because `Hom_ℤ(ℤ/2ℤ, ℤ) = 0` while
`Hom_ℤ(ℤ/2ℤ, ℤ/2ℤ)` is nonzero. -/
theorem not_shortExact_map_linearCoyoneda_zmodTwo_mulTwo :
    ¬ (mulTwoZModShortComplex.map
      ((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj
        (Opposite.op (ModuleCat.of ℤ (ZMod 2))))).ShortExact := by
  intro hSE
  have hepi : Epi (((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj
      (Opposite.op (ModuleCat.of ℤ (ZMod 2)))).map mulTwoZModShortComplex.g) := hSE.epi_g
  rw [ModuleCat.epi_iff_surjective] at hepi
  obtain ⟨(φ : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ ℤ), hφ⟩ :=
    hepi (𝟙 (ModuleCat.of ℤ (ZMod 2)))
  have h2 : (2 : ℤ) * φ.hom (1 : ZMod 2) = 0 := by
    have h1 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    have hmap := congrArg φ.hom h1
    rw [LinearMap.map_smul, LinearMap.map_zero] at hmap
    simpa [zsmul_eq_mul] using hmap
  have hφ1 : φ.hom (1 : ZMod 2) = 0 :=
    (mul_eq_zero.mp h2).resolve_left (by decide : (2 : ℤ) ≠ 0)
  have hcomp : φ ≫ mulTwoZModShortComplex.g = 𝟙 (ModuleCat.of ℤ (ZMod 2)) := hφ
  have heval := congrArg (fun ψ : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) ↦
    ψ.hom (1 : ZMod 2)) hcomp
  have hzero : (0 : ZMod 2) = (1 : ZMod 2) := by
    change ((φ.hom (1 : ZMod 2) : ℤ) : ZMod 2) = (1 : ZMod 2) at heval
    simp [hφ1] at heval
  exact (by decide : (0 : ZMod 2) ≠ 1) hzero

/-- Sharpness witness: `ℤ` is not right-acyclic for `F := Hom_ℤ(ℤ/2ℤ, -)` in `ModuleCat.{0} ℤ`,
showing that the vanishing hypothesis `R¹F(X₁) = 0` in
`shortExact_map_of_shortExact_of_isZero_rightDerived_one` cannot be omitted. -/
theorem not_isRightAcyclic_linearCoyoneda_zmodTwo_int :
    ¬ isRightAcyclic
      ((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj (Opposite.op (ModuleCat.of ℤ (ZMod 2))))
      (ModuleCat.of ℤ ℤ) := by
  intro hacyc
  have _ : Limits.PreservesFiniteLimits
      ((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj
        (Opposite.op (ModuleCat.of ℤ (ZMod 2)))) :=
    preservesFiniteLimits_linearCoyoneda_moduleCat (ModuleCat.of ℤ (ZMod 2))
  exact not_shortExact_map_linearCoyoneda_zmodTwo_mulTwo
    (shortExact_map_of_isRightAcyclic _ shortExact_mulTwoZModShortComplex hacyc)

end IntWitnesses

end PaperLib.CategoryTheory.Functor
