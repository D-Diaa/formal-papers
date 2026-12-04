module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import PaperLib.CategoryTheory.Abelian.BalancedPair
public import PaperLib.CategoryTheory.Exact.QuillenExact.RelativeExt
public import PaperLib.CategoryTheory.Exact.QuillenExact.CotorsionPair
public import PaperLib.CategoryTheory.Exact.QuillenExact.StructureLattice
public import TauCeti.CategoryTheory.Exact.Bicartesian
public import TauCeti.CategoryTheory.Exact.BaseChange

import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Sigma
import TauCeti.CategoryTheory.Exact.Biproduct

/-!
# Relative Eklof's Lemma and Special `Ext¹`-Preenvelopes in Module Categories

This module develops transfinite extensions (`OrdinalFiltration`, `IsTransfiniteExtension`),
the relative Eklof's Lemma with respect to an injective-pure exact structure
`injectivePure (ExactStructure.abelian (ModuleCat.{v} R)) Y` and the exact structure of an
admissible balanced pair `(X, Y)`, and the Eklof–Trlifaj small-object construction of special
`Ext¹`-preenvelopes (`exists_specialExtOnePreenvelope`) for any ring `R : Type u` and independent
module universe `v`.

## Main declarations

- `ModuleCat.OrdinalFiltration`, `ModuleCat.IsTransfiniteExtension`: transfinite filtrations
  whose steps are `E`-inflations with successive quotients in `𝒢`, and API lemmas
  `isTransfiniteExtension_def`, `isTransfiniteExtension_iff`, `le_isTransfiniteExtension`,
  `isTransfiniteExtension_of_iso`, `coproduct_mem_isTransfiniteExtension`,
  `isClosedUnderColimitsOfShape_discrete_isTransfiniteExtension`.
- `ModuleCat.eklof_isExtOneOrthogonal`, `ModuleCat.isBalancedPair_eklof_isExtOneOrthogonal`:
  relative Eklof's Lemma for injective-pure exact structures and admissible balanced pairs.
- `ModuleCat.exists_specialExtOnePreenvelope`: existence of special
  `(S^{⊥₁})`-preenvelopes for the exact structure of any admissible balanced pair on
  `ModuleCat.{v} R`.
- `ModuleCat.isTransfiniteExtension_zmodFour_of_zmodTwo`,
  `ModuleCat.not_isExtOneOrthogonal_zmodTwo_int`,
  `ModuleCat.exists_specialExtOnePreenvelope_intMod_zmodTwo`: concrete witnesses in
  `ModuleCat.{0} ℤ`.
-/

public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits ZeroObject TauCeti TauCeti.ExactStructure
  PaperLib.CategoryTheory.Exact.ExactStructure
open scoped Ordinal Cardinal DirectSum

universe v u

/-! ### Filtered colimits in `ModuleCat.{v} R` -/

section FilteredColimits

private noncomputable def isColimitForgetMapCocone {R : Type u} [Ring R]
    {J : Type v} [SmallCategory J] [IsFiltered J] {F : J ⥤ ModuleCat.{v} R}
    {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((forget (ModuleCat.{v} R)).mapCocone c) := by
  have : PreservesFilteredColimits (forget AddCommGrpCat.{v}) :=
    AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits.{v}
  exact isColimitOfPreserves (forget AddCommGrpCat.{v})
    (isColimitOfPreserves (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) hc)

private lemma filtered_jointly_surjective {R : Type u} [Ring R]
    {J : Type v} [SmallCategory J] [IsFiltered J] {F : J ⥤ ModuleCat.{v} R}
    {c : Cocone F} (hc : IsColimit c) (x : ↑c.pt) :
    ∃ (j : J) (xj : F.obj j), c.ι.app j xj = x :=
  Types.jointly_surjective_of_isColimit (isColimitForgetMapCocone hc) x

private lemma filtered_colimit_iota_injective {R : Type u} [Ring R]
    {J : Type v} [SmallCategory J] [IsFiltered J] {F : J ⥤ ModuleCat.{v} R}
    {c : Cocone F} (hc : IsColimit c)
    (hmono : ∀ {a b : J} (u : a ⟶ b), Mono (F.map u)) (j : J) :
    Function.Injective (c.ι.app j) := by
  intro x y hxy
  obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' (isColimitForgetMapCocone hc)
    x y).mp hxy
  exact ((ModuleCat.mono_iff_injective (F.map f)).mp (hmono f)) hf

end FilteredColimits

/-! ### Ordinal filtrations and transfinite extensions -/

section OrdinalFiltration

/-- A continuous ordinal filtration of a module `M` relative to an exact structure `E` and an
object property `𝒢`: a monotone family of submodules starting at `⊥`, reaching `⊤` at `bound`,
continuous at limit ordinals, whose successor inclusions are `E`-inflations and whose successive
quotients lie in `𝒢`. -/
structure OrdinalFiltration {R : Type u} [Ring R] (E : ExactStructure (ModuleCat.{v} R))
    (𝒢 : ObjectProperty (ModuleCat.{v} R)) (M : ModuleCat.{v} R) where
  /-- The ordinal length of the filtration. -/
  bound : Ordinal.{v}
  /-- The underlying monotone family of submodules. -/
  sub : Ordinal.{v} → Submodule R M
  /-- Monotonicity of the filtration. -/
  mono : Monotone sub
  /-- Initial condition `sub 0 = ⊥`. -/
  bot : sub 0 = ⊥
  /-- Terminal condition `sub bound = ⊤`. -/
  top : sub bound = ⊤
  /-- Continuity at limit ordinals. -/
  limit : ∀ μ : Ordinal.{v}, Order.IsSuccLimit μ →
    sub μ = ⨆ β : {β : Ordinal.{v} // β < μ}, sub β.1
  /-- Each successor inclusion is an `E`-inflation. -/
  step_isInflation : ∀ α < bound,
    E.IsInflation (ModuleCat.ofHom ((sub α).inclusion (mono (Order.le_succ α))))
  /-- Each successive quotient satisfies `𝒢`. -/
  step_mem : ∀ α < bound,
    𝒢 (ModuleCat.of R ((sub (Order.succ α)) ⧸ ((sub α).comap (sub (Order.succ α)).subtype)))

/-- A module `M` is a transfinite `𝒢`-extension relative to `E` if it admits an
`OrdinalFiltration E 𝒢 M`. -/
def IsTransfiniteExtension {R : Type u} [Ring R]
    (E : ExactStructure (ModuleCat.{v} R)) (𝒢 : ObjectProperty (ModuleCat.{v} R)) :
    ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ Nonempty (OrdinalFiltration E 𝒢 M)

/-- Definitional characterization of `IsTransfiniteExtension E 𝒢`. -/
theorem isTransfiniteExtension_def {R : Type u} [Ring R]
    (E : ExactStructure (ModuleCat.{v} R)) (𝒢 : ObjectProperty (ModuleCat.{v} R)) :
    IsTransfiniteExtension E 𝒢 = fun M ↦ Nonempty (OrdinalFiltration E 𝒢 M) := by rfl

/-- Equivalence unfolding `IsTransfiniteExtension E 𝒢 M`. -/
@[simp, grind =]
theorem isTransfiniteExtension_iff {R : Type u} [Ring R]
    (E : ExactStructure (ModuleCat.{v} R)) (𝒢 : ObjectProperty (ModuleCat.{v} R))
    (M : ModuleCat.{v} R) :
    IsTransfiniteExtension E 𝒢 M ↔ Nonempty (OrdinalFiltration E 𝒢 M) := by rfl

private lemma isInflation_of_isZero_src {R : Type u} [Ring R]
    (E : ExactStructure (ModuleCat.{v} R)) {A B : ModuleCat.{v} R} (hA : IsZero A) (i : A ⟶ B) :
    E.IsInflation i := by
  rw [hA.eq_of_src i (hA.isoZero.hom ≫ (0 : (0 : ModuleCat.{v} R) ⟶ B))]
  exact E.isInflation_comp _ _ (E.inflations.of_isIso hA.isoZero.hom)
    (E.isInflation_f (E.conflation_zero_id B))

/-- Every object satisfying `𝒢` is a transfinite `𝒢`-extension (via a one-step filtration) when
`𝒢` is closed under isomorphisms. -/
theorem le_isTransfiniteExtension {R : Type u} [Ring R]
    (E : ExactStructure (ModuleCat.{v} R)) (𝒢 : ObjectProperty (ModuleCat.{v} R))
    [𝒢.IsClosedUnderIsomorphisms] :
    𝒢 ≤ IsTransfiniteExtension E 𝒢 := by
  intro M hM; classical
  let sub : Ordinal.{v} → Submodule R M := fun α ↦ if α = 0 then ⊥ else ⊤
  have hmono : Monotone sub := fun α β hαβ ↦ by
    by_cases hα : α = 0
    · simp only [sub, hα, ↓reduceIte, bot_le]
    · by_cases hβ : β = 0
      · exact absurd (le_zero_iff.mp (hαβ.trans_eq hβ)) hα
      · simp only [sub, hα, hβ, ↓reduceIte, le_rfl]
  refine ⟨⟨1, sub, hmono, by simp [sub], by simp [sub], fun μ hμ ↦ ?_, ?_, ?_⟩⟩
  · refine le_antisymm ?_ (iSup_le fun β ↦ hmono β.2.le)
    exact le_top.trans ((show sub 1 = ⊤ by simp [sub]).symm.trans_le
      (le_iSup (fun β : {β : Ordinal.{v} // β < μ} ↦ sub β.1)
        ⟨1, Ordinal.one_lt_of_isSuccLimit hμ⟩))
  · intro α hα; obtain rfl : α = 0 := Order.lt_one_iff.mp hα
    have : Subsingleton (ModuleCat.of R (sub 0)) := by simp only [sub, ↓reduceIte]; infer_instance
    exact isInflation_of_isZero_src E (ModuleCat.isZero_of_subsingleton _) _
  · intro α hα; obtain rfl : α = 0 := Order.lt_one_iff.mp hα
    have htop : sub (Order.succ 0) = ⊤ := by simp [sub, Order.succ_eq_add_one]
    let e1 := Submodule.Quotient.equiv ((sub 0).comap (sub (Order.succ 0)).subtype) ⊥
      (LinearEquiv.ofEq _ _ htop ≪≫ₗ Submodule.topEquiv) (by ext x; simp [sub])
    exact 𝒢.prop_of_iso (e1 ≪≫ₗ Submodule.quotEquivOfEqBot ⊥ rfl).toModuleIso.symm hM

/-- `IsTransfiniteExtension E 𝒢` is closed under isomorphisms when `𝒢` is closed under
isomorphisms. -/
theorem isTransfiniteExtension_of_iso {R : Type u} [Ring R]
    {E : ExactStructure (ModuleCat.{v} R)} {𝒢 : ObjectProperty (ModuleCat.{v} R)}
    [𝒢.IsClosedUnderIsomorphisms] {M N : ModuleCat.{v} R} (e : M ≅ N)
    (hM : IsTransfiniteExtension E 𝒢 M) :
    IsTransfiniteExtension E 𝒢 N := by
  obtain ⟨φ⟩ := hM
  let eL : M ≃ₗ[R] N := e.toLinearEquiv
  let sub' : Ordinal.{v} → Submodule R N := fun α ↦ Submodule.map (eL : M →ₗ[R] N) (φ.sub α)
  have hmono : Monotone sub' := fun _ _ h ↦ Submodule.map_mono (φ.mono h)
  refine ⟨⟨φ.bound, sub', hmono, by simp [sub', φ.bot], by simp [sub', φ.top, Submodule.map_top],
    fun μ hμ ↦ by simp only [sub', φ.limit μ hμ, Submodule.map_iSup], ?_, ?_⟩⟩
  · intro α hα
    let q0 := (eL.submoduleMap (φ.sub α)).toModuleIso
    let q1 := (eL.submoduleMap (φ.sub (Order.succ α))).toModuleIso
    have hcomm : ModuleCat.ofHom ((sub' α).inclusion (hmono (Order.le_succ α))) =
        q0.inv ≫ ModuleCat.ofHom ((φ.sub α).inclusion (φ.mono (Order.le_succ α))) ≫ q1.hom := by
      rw [Iso.eq_inv_comp]; ext ⟨y, hy⟩; rfl
    exact hcomm ▸ E.isInflation_comp _ _ (E.inflations.of_isIso q0.inv)
      (E.isInflation_comp _ _ (φ.step_isInflation α hα) (E.inflations.of_isIso q1.hom))
  · intro α hα
    let q1 := eL.submoduleMap (φ.sub (Order.succ α))
    have hmap : ((φ.sub α).comap (φ.sub (Order.succ α)).subtype).map (q1 : _ →ₗ[R] _) =
        (sub' α).comap (sub' (Order.succ α)).subtype := by
      ext ⟨y, hy⟩
      refine ⟨fun ⟨⟨x, _⟩, hx0, hxy⟩ ↦ ?_, fun hx ↦ ?_⟩
      · have hyx : eL x = y := Subtype.ext_iff.mp hxy; subst hyx; exact ⟨x, hx0, rfl⟩
      · obtain ⟨x, hx', rfl⟩ := hy; obtain ⟨z, hz, hzx⟩ := hx
        exact ⟨⟨x, hx'⟩, (eL.injective hzx) ▸ hz, rfl⟩
    exact 𝒢.prop_of_iso (Submodule.Quotient.equiv _ _ q1 hmap).toModuleIso (φ.step_mem α hα)

/-- Any set-indexed coproduct (indexed by `I : Type v`) of transfinite `𝒢`-extensions in
`ModuleCat.{v} R` is again a transfinite `𝒢`-extension when `𝒢` is closed under isomorphisms. -/
theorem coproduct_mem_isTransfiniteExtension {R : Type u} [Ring R]
    (E : ExactStructure (ModuleCat.{v} R)) (𝒢 : ObjectProperty (ModuleCat.{v} R))
    [𝒢.IsClosedUnderIsomorphisms] {I : Type v} (f : I → ModuleCat.{v} R)
    (hf : ∀ i, IsTransfiniteExtension E 𝒢 (f i)) :
    IsTransfiniteExtension E 𝒢 (∐ f) := by
  classical
  refine isTransfiniteExtension_of_iso (ModuleCat.coprodIsoDirectSum f).symm ?_
  let φ : ∀ i, OrdinalFiltration E 𝒢 (f i) := fun i ↦ Classical.choice (hf i)
  have hsub_le_succ : ∀ {M : ModuleCat.{v} R} (ψ : OrdinalFiltration E 𝒢 M) (δ : Ordinal.{v}),
      ψ.sub δ ≤ ⨆ β : {β : Ordinal.{v} // β < δ}, ψ.sub (Order.succ β.1) := fun ψ δ ↦ by
    refine Ordinal.limitRecOn δ (by rw [ψ.bot]; exact bot_le) (fun o _ ↦ ?_) fun μ hμ _ ↦ ?_
    · rw [← Order.succ_eq_add_one o]
      exact le_iSup (fun β : {β // β < Order.succ o} ↦ ψ.sub (Order.succ β.1))
        ⟨o, Order.lt_succ o⟩
    · rw [ψ.limit μ hμ]
      exact iSup_le fun β ↦ (ψ.mono (Order.le_succ β.1)).trans
        (le_iSup (fun β' : {β' // β' < μ} ↦ ψ.sub (Order.succ β'.1)) β)
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have : WellFoundedLT I := WellOrderingRel.isWellOrder.wf
  let P : Type v := Σ i : I, (φ i).bound.ToType
  let r : P → P → Prop := Sigma.Lex (· < ·) (fun _ ↦ (· < ·))
  have hwf : WellFounded r := ⟨fun ⟨i, x⟩ ↦ by
    induction i using WellFoundedLT.induction with
    | ind i ihi => induction x using WellFoundedLT.induction with
      | ind x ihx =>
        refine Acc.intro (r := r) ⟨i, x⟩ fun q hji ↦ ?_
        rcases q with ⟨j, y⟩; dsimp only [r] at hji
        rcases hji with ⟨_, _, hij⟩ | ⟨_, _, hxy⟩
        · exact ihi j hij y
        · exact ihx y hxy⟩
  have : IsWellOrder P r := { wf := hwf }
  let γ : Ordinal.{v} := Ordinal.type r
  let rk : P → Ordinal.{v} := Ordinal.typein r
  let eOrd : ∀ i : I, Set.Iio (φ i).bound ≃o (φ i).bound.ToType := fun _ ↦ Ordinal.ToType.mk
  let pOrd : P → Ordinal.{v} := fun p ↦ ((eOrd p.1).symm p.2).1
  have hpOrd : ∀ p : P, pOrd p < (φ p.1).bound := fun p ↦ ((eOrd p.1).symm p.2).2
  let lof : ∀ i : I, f i →ₗ[R] (⨁ j, f j) := fun i ↦ DirectSum.lof R I (fun j ↦ f j) i
  let stepSub : P → Submodule R (⨁ j, f j) :=
    fun p ↦ Submodule.map (lof p.1) ((φ p.1).sub (Order.succ (pOrd p)))
  have hstep_eq : ∀ (i : I) {β : Ordinal.{v}} (hβ : β < (φ i).bound),
      Submodule.map (lof i) ((φ i).sub (Order.succ β)) = stepSub ⟨i, eOrd i ⟨β, hβ⟩⟩ := by
    intro i β hβ
    have hord : pOrd ⟨i, eOrd i ⟨β, hβ⟩⟩ = β :=
      congrArg Subtype.val ((eOrd i).symm_apply_apply ⟨β, hβ⟩)
    simp [stepSub, hord]
  let sub : Ordinal.{v} → Submodule R (⨁ j, f j) :=
    fun δ ↦ ⨆ p : {p : P // rk p < δ}, stepSub p.1
  have hmono : Monotone sub := fun _ _ h ↦
    iSup_le fun p ↦ le_iSup (fun q : {q : P // rk q < _} ↦ stepSub q.1) ⟨p.1, p.2.trans_le h⟩
  have hbot : sub 0 = ⊥ := le_antisymm
    (iSup_le fun p ↦ absurd p.2 (not_lt_of_ge (bot_le : (0 : Ordinal.{v}) ≤ _))) bot_le
  have htop : sub γ = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
    induction x using DirectSum.induction_on with
    | zero => exact (sub γ).zero_mem
    | of i b =>
      rw [← DirectSum.lof_eq_of R]
      have hb : b ∈ ⨆ β : {β : Ordinal.{v} // β < (φ i).bound}, (φ i).sub (Order.succ β.1) :=
        hsub_le_succ (φ i) (φ i).bound ((φ i).top.symm ▸ Submodule.mem_top)
      have hmem : lof i b ∈ ⨆ β : {β : Ordinal.{v} // β < (φ i).bound},
          Submodule.map (lof i) ((φ i).sub (Order.succ β.1)) := by
        rw [← Submodule.map_iSup]; exact Submodule.mem_map_of_mem hb
      have hle : (⨆ β : {β : Ordinal.{v} // β < (φ i).bound},
          Submodule.map (lof i) ((φ i).sub (Order.succ β.1))) ≤ sub γ := iSup_le fun β ↦ by
        rw [hstep_eq i β.2]
        exact le_iSup (fun q : {q : P // rk q < γ} ↦ stepSub q.1)
          ⟨⟨i, eOrd i β⟩, Ordinal.typein_lt_type r _⟩
      exact IsConcreteLE.le_iff.mp hle hmem
    | add _ _ hx hy => exact (sub γ).add_mem hx hy
  have hlim (μ : Ordinal.{v}) (hμ : Order.IsSuccLimit μ) :
      sub μ = ⨆ β : {β : Ordinal.{v} // β < μ}, sub β.1 :=
    le_antisymm (iSup_le fun p ↦
      (le_iSup (fun q : {q : P // rk q < Order.succ (rk p.1)} ↦ stepSub q.1)
        ⟨p.1, Order.lt_succ _⟩).trans
        (le_iSup (fun β : {β : Ordinal.{v} // β < μ} ↦ sub β.1) ⟨_, hμ.succ_lt p.2⟩))
      (iSup_le fun β ↦ hmono β.2.le)
  have hstep (α : Ordinal.{v}) (hα : α < γ) :
      E.IsInflation (ModuleCat.ofHom ((sub α).inclusion (hmono (Order.le_succ α)))) ∧
      𝒢 (ModuleCat.of R
        ((sub (Order.succ α)) ⧸ ((sub α).comap (sub (Order.succ α)).subtype))) := by
    let p₀ : P := Ordinal.enum r ⟨α, hα⟩
    let i₀ : I := p₀.1; let β₀ : Ordinal.{v} := pOrd p₀
    have hβ₀ : β₀ < (φ i₀).bound := hpOrd p₀
    have hrk₀ : rk p₀ = α := Ordinal.typein_enum r hα
    let A : Submodule R (⨁ j, f j) := ⨆ j : {j : I // j < i₀}, LinearMap.range (lof j.1)
    have hA_ker : A ≤ LinearMap.ker (DirectSum.component R I (fun j ↦ f j) i₀) := by
      refine iSup_le fun j ↦ LinearMap.range_le_ker_iff.mpr (LinearMap.ext fun x ↦ ?_)
      change DirectSum.component R I (fun k ↦ f k) i₀ (lof j.1 x) = 0
      dsimp only [lof]; rw [DirectSum.component.of, dite_eq_right j.2.ne]
    have hsub_α : sub α = A ⊔ Submodule.map (lof i₀) ((φ i₀).sub β₀) := by
      refine le_antisymm (iSup_le fun ⟨q, hp⟩ ↦ ?_) (sup_le (iSup_le fun j ↦ ?_) ?_)
      · rcases q with ⟨j, y⟩
        have hrp : Sigma.Lex (· < ·) (fun _ ↦ (· < ·)) ⟨j, y⟩ ⟨p₀.1, p₀.2⟩ :=
          (Ordinal.typein_lt_typein r).mp (show rk ⟨j, y⟩ < rk p₀ from hrk₀.symm ▸ hp)
        rcases hrp with ⟨_, _, hij⟩ | ⟨_, _, hy⟩
        · exact (Submodule.map_mono le_top |>.trans (Submodule.map_top (lof j)).le).trans
            ((le_iSup (fun k : {k : I // k < i₀} ↦ LinearMap.range (lof k.1))
              ⟨j, hij⟩).trans le_sup_left)
        · have hy_lt : pOrd ⟨i₀, y⟩ < β₀ := (eOrd i₀).symm.lt_iff_lt.mpr hy
          exact (Submodule.map_mono ((φ i₀).mono (Order.succ_le_of_lt hy_lt))).trans le_sup_right
      · rw [← Submodule.map_top, ← (φ j.1).top]
        refine (Submodule.map_mono (hsub_le_succ (φ j.1) (φ j.1).bound)).trans ?_
        rw [Submodule.map_iSup]; refine iSup_le fun β ↦ ?_; rw [hstep_eq j.1 β.2]
        exact le_iSup (fun q : {q : P // rk q < α} ↦ stepSub q.1)
          ⟨_, hrk₀ ▸ (Ordinal.typein_lt_typein r).mpr (Sigma.Lex.left _ _ j.2)⟩
      · refine (Submodule.map_mono (hsub_le_succ (φ i₀) β₀)).trans ?_
        rw [Submodule.map_iSup]; refine iSup_le fun β ↦ ?_; rw [hstep_eq i₀ (β.2.trans hβ₀)]
        have hy : eOrd i₀ ⟨β.1, β.2.trans hβ₀⟩ < p₀.2 := by
          rw [← (eOrd i₀).symm.lt_iff_lt, (eOrd i₀).symm_apply_apply]; exact β.2
        exact le_iSup (fun q : {q : P // rk q < α} ↦ stepSub q.1)
          ⟨_, hrk₀ ▸ (Ordinal.typein_lt_typein r).mpr (Sigma.Lex.right _ _ hy)⟩
    have hsub_succ : sub (Order.succ α) =
        A ⊔ Submodule.map (lof i₀) ((φ i₀).sub (Order.succ β₀)) := by
      refine le_antisymm (iSup_le fun p ↦ ?_) (sup_le ?_ ?_)
      · rcases eq_or_lt_of_le (Order.lt_succ_iff.mp p.2) with hpα | hpα
        · rw [(Ordinal.typein_inj r).mp (hpα.trans hrk₀.symm)]; exact le_sup_right
        · exact (le_iSup (fun q : {q : P // rk q < α} ↦ stepSub q.1) ⟨p.1, hpα⟩).trans
            (hsub_α.le.trans (sup_le_sup_left
              (Submodule.map_mono ((φ i₀).mono (Order.le_succ β₀))) A))
      · exact (le_sup_left.trans hsub_α.symm.le).trans (hmono (Order.le_succ α))
      · exact le_iSup (fun q : {q : P // rk q < Order.succ α} ↦ stepSub q.1)
          ⟨p₀, hrk₀ ▸ Order.lt_succ α⟩
    let mkEquiv (U : Submodule R (f i₀)) (V : Submodule R (⨁ j, f j))
        (hV : V = A ⊔ Submodule.map (lof i₀) U) : (A × U) ≃ₗ[R] V := by
      let m : A × U →ₗ[R] (⨁ j, f j) := A.subtype.comp (LinearMap.fst R A U) +
        ((lof i₀).comp U.subtype).comp (LinearMap.snd R A U)
      let hm_mem (z : A × U) : m z ∈ V := hV ▸ Submodule.add_mem _
        (Submodule.mem_sup_left z.1.2) (Submodule.mem_sup_right (Submodule.mem_map_of_mem z.2.2))
      refine LinearEquiv.ofBijective (m.codRestrict V hm_mem) ⟨?_, ?_⟩
      · rintro ⟨a₁, y₁⟩ ⟨a₂, y₂⟩ h
        have hm_eq : m (a₁ - a₂, y₁ - y₂) = 0 := by
          rw [← Prod.mk_sub_mk, map_sub, sub_eq_zero]; exact congrArg Subtype.val h
        have hc := congrArg (DirectSum.component R I (fun j ↦ f j) i₀) hm_eq
        have ha_ker : (a₁ - a₂).1 ∈ LinearMap.ker (DirectSum.component R I (fun j ↦ f j) i₀) :=
          hA_ker (a₁ - a₂).2
        rw [LinearMap.mem_ker] at ha_ker
        have hy : y₁ - y₂ = 0 := Subtype.ext <| by
          change DirectSum.component R I (fun j ↦ f j) i₀ ((a₁ - a₂).1 + lof i₀ (y₁ - y₂).1) = 0
            at hc
          rwa [map_add, ha_ker, zero_add, DirectSum.component.lof_self] at hc
        have ha : a₁ = a₂ := sub_eq_zero.mp <| Subtype.ext <| by
          change (a₁ - a₂).1 + lof i₀ (y₁ - y₂).1 = 0 at hm_eq; simpa [hy] using hm_eq
        exact Prod.ext ha (sub_eq_zero.mp hy)
      · rintro ⟨v, hv⟩; rw [hV] at hv; obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hv
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hb
        exact ⟨⟨⟨a, ha⟩, ⟨y, hy⟩⟩, Subtype.ext hab⟩
    let S₀ := (φ i₀).sub β₀; let S₁ := (φ i₀).sub (Order.succ β₀)
    let e₀ := mkEquiv S₀ (sub α) hsub_α; let e₁ := mkEquiv S₁ (sub (Order.succ α)) hsub_succ
    let incl : S₀ →ₗ[R] S₁ := S₀.inclusion ((φ i₀).mono (Order.le_succ β₀))
    let isoA := ModuleCat.biprodIsoProd (ModuleCat.of R A) (ModuleCat.of R S₀) ≪≫ e₀.toModuleIso
    let isoB := ModuleCat.biprodIsoProd (ModuleCat.of R A) (ModuleCat.of R S₁) ≪≫ e₁.toModuleIso
    have hsq_bp : (ModuleCat.biprodIsoProd (ModuleCat.of R A) (ModuleCat.of R S₀)).hom ≫
          ModuleCat.ofHom (LinearMap.prodMap (LinearMap.id : A →ₗ[R] A) incl) =
        biprod.map (𝟙 (ModuleCat.of R A)) (ModuleCat.ofHom incl) ≫
          (ModuleCat.biprodIsoProd (ModuleCat.of R A) (ModuleCat.of R S₁)).hom := by
      rw [← Iso.comp_inv_eq, Category.assoc, ← Iso.eq_inv_comp]
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.map_fst, Category.comp_id,
          ModuleCat.biprodIsoProd_inv_comp_fst]
        exact ModuleCat.hom_ext (LinearMap.ext fun ⟨a, y⟩ ↦ rfl)
      · simp only [Category.assoc, biprod.map_snd, ModuleCat.biprodIsoProd_inv_comp_snd]
        rw [← Category.assoc _ biprod.snd, ModuleCat.biprodIsoProd_inv_comp_snd]
        exact ModuleCat.hom_ext (LinearMap.ext fun ⟨a, y⟩ ↦ rfl)
    have hsq_e :
        e₀.toModuleIso.hom ≫ ModuleCat.ofHom ((sub α).inclusion (hmono (Order.le_succ α))) =
        ModuleCat.ofHom (LinearMap.prodMap (LinearMap.id : A →ₗ[R] A) incl) ≫
          e₁.toModuleIso.hom :=
      ModuleCat.hom_ext (LinearMap.ext fun ⟨a, y⟩ ↦ Subtype.ext rfl)
    have hcomm : ModuleCat.ofHom ((sub α).inclusion (hmono (Order.le_succ α))) =
        isoA.inv ≫ biprod.map (𝟙 (ModuleCat.of R A)) (ModuleCat.ofHom incl) ≫ isoB.hom := by
      rw [Iso.eq_inv_comp]; dsimp only [isoA, isoB, Iso.trans_hom]
      rw [Category.assoc, hsq_e, ← Category.assoc, hsq_bp, Category.assoc]
    refine ⟨hcomm ▸ E.isInflation_comp _ _ (E.inflations.of_isIso isoA.inv)
      (E.isInflation_comp _ _ (E.isInflation_id_biprod ((φ i₀).step_isInflation β₀ hβ₀) _)
        (E.inflations.of_isIso isoB.hom)), ?_⟩
    let K₀ : Submodule R S₁ := S₀.comap S₁.subtype
    let ψ : sub (Order.succ α) →ₗ[R] (S₁ ⧸ K₀) :=
      K₀.mkQ.comp ((LinearMap.snd R A S₁).comp e₁.symm.toLinearMap)
    have hψ_surj : Function.Surjective ψ :=
      ((Submodule.mkQ_surjective K₀).comp
        (fun y ↦ ⟨(0, y), rfl⟩ : Function.Surjective (LinearMap.snd R A S₁))).comp
        e₁.symm.surjective
    have hker_ψ : LinearMap.ker ψ = (sub α).comap (sub (Order.succ α)).subtype := by
      ext x; rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      obtain ⟨⟨a, y⟩, rfl⟩ := e₁.surjective x
      rw [LinearEquiv.coe_toLinearMap, e₁.symm_apply_apply]
      change y.1 ∈ S₀ ↔ (e₁ (a, y)).1 ∈ sub α
      refine ⟨fun hy ↦ hsub_α ▸ Submodule.add_mem _ (Submodule.mem_sup_left a.2)
        (Submodule.mem_sup_right (Submodule.mem_map_of_mem hy)), fun hx ↦ ?_⟩
      obtain ⟨⟨a', y'⟩, ha'⟩ := e₀.surjective ⟨(e₁ (a, y)).1, hx⟩
      have heq : e₁ (a, y) = e₁ (a', incl y') := Subtype.ext (congrArg Subtype.val ha').symm
      exact (congrArg Subtype.val (congrArg Prod.snd (e₁.injective heq))) ▸ y'.2
    let eker := Submodule.Quotient.equiv _ _ (LinearEquiv.refl R _) (by simpa using hker_ψ)
    exact 𝒢.prop_of_iso
      ((ψ.quotKerEquivOfSurjective hψ_surj).symm.toModuleIso ≪≫ eker.toModuleIso)
      ((φ i₀).step_mem β₀ hβ₀)
  exact ⟨⟨γ, sub, hmono, hbot, htop, hlim, fun α hα ↦ (hstep α hα).1, fun α hα ↦ (hstep α hα).2⟩⟩

/-- `IsTransfiniteExtension E 𝒢` is closed under set-indexed coproducts (colimits of shape
`Discrete I` for `I : Type v`) when `𝒢` is closed under isomorphisms. -/
theorem isClosedUnderColimitsOfShape_discrete_isTransfiniteExtension {R : Type u} [Ring R]
    (E : ExactStructure (ModuleCat.{v} R)) (𝒢 : ObjectProperty (ModuleCat.{v} R))
    [𝒢.IsClosedUnderIsomorphisms] (I : Type v) :
    (IsTransfiniteExtension E 𝒢).IsClosedUnderColimitsOfShape (Discrete I) :=
  ⟨by
    rintro M ⟨p⟩
    have := p.hasColimit
    let iso : (∐ fun i : I ↦ p.diag.obj (Discrete.mk i)) ≅ M :=
      (HasColimit.isoOfNatIso Discrete.natIsoFunctor).symm ≪≫
        (colimit.isColimit p.diag).coconePointUniqueUpToIso p.isColimit
    exact isTransfiniteExtension_of_iso iso
      (coproduct_mem_isTransfiniteExtension E 𝒢 (fun i ↦ p.diag.obj (Discrete.mk i))
        fun i ↦ p.prop_diag_obj (Discrete.mk i))⟩

end OrdinalFiltration

/-! ### Relative Eklof's Lemma -/

section EklofLemma

private noncomputable def eklofSuccExtension {R : Type u} [Ring R]
    {Y 𝒢 : ObjectProperty (ModuleCat.{v} R)} {M N : ModuleCat.{v} R}
    (φ : OrdinalFiltration (injectivePure (ExactStructure.abelian (ModuleCat.{v} R)) Y) 𝒢 M)
    (h𝒢 : ∀ ⦃Q : ModuleCat.{v} R⦄, 𝒢 Q →
      IsExtOneOrthogonal (injectivePure (ExactStructure.abelian (ModuleCat.{v} R)) Y) Q N)
    {S : ShortComplex (ModuleCat.{v} R)}
    (hS : (injectivePure (ExactStructure.abelian (ModuleCat.{v} R)) Y).Conflation S)
    (h1 : S.X₁ = N) (h3 : S.X₃ = M) (o : Ordinal.{v}) (ho : o < φ.bound)
    (s₀ : φ.sub o →ₗ[R] S.X₂) (hs₀ : ∀ x : φ.sub o, S.g (s₀ x) = h3 ▸ x.1) :
    { s₁ : φ.sub (Order.succ o) →ₗ[R] S.X₂ //
      (∀ x : φ.sub (Order.succ o), S.g (s₁ x) = h3 ▸ x.1) ∧
      ∀ x : φ.sub o, s₁ ⟨x.1, φ.mono (Order.le_succ o) x.2⟩ = s₀ x } := by
  subst h1 h3; dsimp only at hs₀ ⊢
  let E := injectivePure (ExactStructure.abelian (ModuleCat.{v} R)) Y
  have hSS : S.ShortExact :=
    (abelian_conflation S).mp (le_iff_conflation.mp (injectivePure_le _ Y) S hS)
  have hfg_exact : LinearMap.range S.f.hom = LinearMap.ker S.g.hom :=
    hSS.exact.moduleCat_range_eq_ker
  have hgf_zero (n : S.X₁) : S.g (S.f n) = 0 := by
    change (S.f ≫ S.g) n = 0; rw [S.zero]; rfl
  let Qsucc : Submodule R S.X₂ := (φ.sub (Order.succ o)).comap S.g.hom
  let s₀' : φ.sub o →ₗ[R] Qsucc := s₀.codRestrict Qsucc fun x ↦ by
    change S.g (s₀ x) ∈ φ.sub (Order.succ o); rw [hs₀ x]; exact φ.mono (Order.le_succ o) x.2
  let S₀ : Submodule R Qsucc := LinearMap.range s₀'
  let fSub : S.X₁ →ₗ[R] Qsucc := S.f.hom.codRestrict Qsucc fun n ↦ by
    change S.g (S.f n) ∈ φ.sub (Order.succ o); rw [hgf_zero n]; exact (φ.sub _).zero_mem
  let A₀ : Submodule R (φ.sub (Order.succ o)) := (φ.sub o).comap (φ.sub (Order.succ o)).subtype
  let gSub : Qsucc →ₗ[R] φ.sub (Order.succ o) :=
    (S.g.hom.comp Qsucc.subtype).codRestrict (φ.sub (Order.succ o)) fun q ↦ q.2
  have hgSub_surj : Function.Surjective gSub := fun y ↦ by
    obtain ⟨q, hq⟩ := hSS.moduleCat_surjective_g y.1
    exact ⟨⟨q, show S.g q ∈ φ.sub _ from hq.symm ▸ y.2⟩,
      Subtype.ext (by change S.g q = y.1; exact hq)⟩
  let πSub : Qsucc →ₗ[R] (φ.sub (Order.succ o) ⧸ A₀) := A₀.mkQ.comp gSub
  have hS₀_le : S₀ ≤ LinearMap.ker πSub := by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change S.g (s₀ x) ∈ φ.sub o; rw [hs₀ x]; exact x.2
  let K := ModuleCat.of R (Qsucc ⧸ S₀); let B := ModuleCat.of R (φ.sub (Order.succ o) ⧸ A₀)
  let iK : S.X₁ ⟶ K := ModuleCat.ofHom (S₀.mkQ.comp fSub)
  let pK : K ⟶ B := ModuleCat.ofHom (S₀.liftQ πSub hS₀_le)
  have hzero : iK ≫ pK = 0 := by
    ext n; change S₀.liftQ πSub hS₀_le (Submodule.Quotient.mk (fSub n)) = 0
    rw [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change S.g (S.f n) ∈ φ.sub o; rw [hgf_zero n]; exact (φ.sub o).zero_mem
  let T : ShortComplex (ModuleCat.{v} R) := ShortComplex.mk iK pK hzero
  have hT_short : T.ShortExact := by
    refine ModuleCat.shortComplex_shortExact T (fun x ↦ ?_) (fun n₁ n₂ hn ↦ ?_) (fun b ↦ ?_)
    · refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ by subst hn; change (T.f ≫ T.g) n = 0; rw [T.zero]; rfl⟩
      obtain ⟨⟨q, hq⟩, rfl⟩ := Submodule.mkQ_surjective S₀ x
      change S₀.liftQ πSub hS₀_le (Submodule.Quotient.mk ⟨q, hq⟩) = 0 at hx
      rw [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hx
      let z : φ.sub o := ⟨S.g q, hx⟩
      obtain ⟨n, hn⟩ : q - s₀ z ∈ LinearMap.range S.f.hom :=
        hfg_exact.symm ▸ (LinearMap.mem_ker.mpr (by rw [map_sub, hs₀ z, sub_self]))
      refine ⟨n, ?_⟩; change S₀.mkQ (fSub n) = S₀.mkQ ⟨q, hq⟩
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
        show fSub n - ⟨q, hq⟩ = -(s₀' z) from
          Subtype.ext (by change S.f n - q = -(s₀ z); rw [hn, sub_sub_cancel_left])]
      exact S₀.neg_mem ⟨z, rfl⟩
    · obtain ⟨x, hx⟩ : fSub (n₁ - n₂) ∈ S₀ := by
        rw [← Submodule.Quotient.mk_eq_zero S₀]; change S₀.mkQ (fSub (n₁ - n₂)) = 0
        rw [map_sub, map_sub, sub_eq_zero]; exact hn
      have hx0 : x = 0 := Subtype.ext <| by
        have h1 : S.g (s₀ x) = S.g (S.f (n₁ - n₂)) := congrArg (fun u : Qsucc ↦ S.g u.1) hx
        rwa [hs₀ x, hgf_zero] at h1
      have hfn : S.f (n₁ - n₂) = 0 :=
        (congrArg Subtype.val hx).symm.trans (by rw [hx0, map_zero]; rfl)
      exact sub_eq_zero.mp (hSS.moduleCat_injective_f (by rw [map_zero, hfn]))
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective A₀ b; obtain ⟨q, hq⟩ := hgSub_surj y
      refine ⟨S₀.mkQ q, ?_⟩; change S₀.liftQ πSub hS₀_le (Submodule.Quotient.mk q) = A₀.mkQ y
      rw [Submodule.liftQ_apply, LinearMap.comp_apply, hq]
  have hT_conf : E.Conflation T := by
    rw [injectivePure_conflation_iff]
    refine ⟨(abelian_conflation T).mpr hT_short, fun Y' hY' u ↦ ?_⟩
    obtain ⟨v, hv⟩ := ((injectivePure_conflation_iff _ _ _).mp hS).2 hY' u
    obtain ⟨w, hw⟩ := ((injectivePure_isInflation_iff _ _ _).mp
      (φ.step_isInflation o ho)).2 hY' (ModuleCat.ofHom (v.hom.comp s₀))
    let ψ : Qsucc →ₗ[R] Y' := v.hom.comp Qsucc.subtype - w.hom.comp gSub
    have hψ_ker : S₀ ≤ LinearMap.ker ψ := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      have hgx : gSub (s₀' x) = (φ.sub o).inclusion (φ.mono (Order.le_succ o)) x :=
        Subtype.ext (hs₀ x)
      have hwx : w ((φ.sub o).inclusion (φ.mono (Order.le_succ o)) x) = v (s₀ x) :=
        congrArg (fun f : ModuleCat.of R (φ.sub o) ⟶ Y' ↦ f x) hw
      change v (s₀ x) - w (gSub (s₀' x)) = 0; rw [hgx, hwx, sub_self]
    refine ⟨ModuleCat.ofHom (S₀.liftQ ψ hψ_ker), ?_⟩
    ext n; change S₀.liftQ ψ hψ_ker (Submodule.Quotient.mk (fSub n)) = u n
    rw [Submodule.liftQ_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      show gSub (fSub n) = 0 from Subtype.ext (hgf_zero n), map_zero, sub_zero]
    exact congrArg (fun f : S.X₁ ⟶ Y' ↦ f n) hv
  have hret := (h𝒢 (φ.step_mem o ho)).exists_retraction hT_conf
  let rK : K ⟶ S.X₁ := Classical.choose hret
  have hrK : iK ≫ rK = 𝟙 S.X₁ := Classical.choose_spec hret
  let t : Qsucc →ₗ[R] S.X₂ := Qsucc.subtype - S.f.hom.comp (rK.hom.comp S₀.mkQ)
  have hker_gt : LinearMap.ker gSub ≤ LinearMap.ker t := fun q hq ↦ by
    rw [LinearMap.mem_ker] at hq ⊢
    obtain ⟨n, hn⟩ := hfg_exact.symm ▸
      (LinearMap.mem_ker.mpr (congrArg Subtype.val hq) : q.1 ∈ LinearMap.ker S.g.hom)
    rw [show q = fSub n from Subtype.ext hn.symm]
    change S.f n - S.f ((iK ≫ rK) n) = 0; rw [hrK]; change S.f n - S.f n = 0; rw [sub_self]
  let eG := gSub.quotKerEquivOfSurjective hgSub_surj
  let s₁ : φ.sub (Order.succ o) →ₗ[R] S.X₂ :=
    ((LinearMap.ker gSub).liftQ t hker_gt).comp eG.symm.toLinearMap
  have hs₁_eq (q : Qsucc) : s₁ (gSub q) = t q := by
    change (LinearMap.ker gSub).liftQ t hker_gt (eG.symm (eG ((LinearMap.ker gSub).mkQ q))) = t q
    rw [eG.symm_apply_apply, Submodule.mkQ_apply, Submodule.liftQ_apply]
  refine ⟨s₁, fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := hgSub_surj y; rw [hs₁_eq q]
    change S.g (q.1 - S.f (rK (S₀.mkQ q))) = (gSub q).1; rw [map_sub, hgf_zero, sub_zero]; rfl
  · have hgx : (⟨x.1, φ.mono (Order.le_succ o) x.2⟩ : φ.sub _) = gSub (s₀' x) :=
      Subtype.ext (hs₀ x).symm
    rw [hgx, hs₁_eq (s₀' x)]; change s₀ x - S.f (rK (S₀.mkQ (s₀' x))) = s₀ x
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S₀).mpr ⟨x, rfl⟩,
      map_zero, map_zero, sub_zero]

private noncomputable def eklofLimitExtension {R : Type u} [Ring R]
    {Y 𝒢 : ObjectProperty (ModuleCat.{v} R)} {M : ModuleCat.{v} R}
    (φ : OrdinalFiltration (injectivePure (ExactStructure.abelian (ModuleCat.{v} R)) Y) 𝒢 M)
    {S : ShortComplex (ModuleCat.{v} R)} (h3 : S.X₃ = M)
    (μ : Ordinal.{v}) (hμ : Order.IsSuccLimit μ) (prev : ∀ o' < μ, φ.sub o' →ₗ[R] S.X₂)
    (hsec : ∀ (o' : Ordinal.{v}) (ho' : o' < μ) (x : φ.sub o'), S.g (prev o' ho' x) = h3 ▸ x.1)
    (hcompat : ∀ (o₁ o₂ : Ordinal.{v}) (ho₁ : o₁ < μ) (ho₂ : o₂ < μ) (hle : o₁ ≤ o₂)
      (x : φ.sub o₁), prev o₂ ho₂ ⟨x.1, φ.mono hle x.2⟩ = prev o₁ ho₁ x) :
    { sμ : φ.sub μ →ₗ[R] S.X₂ //
      (∀ x : φ.sub μ, S.g (sμ x) = h3 ▸ x.1) ∧
      ∀ (o' : Ordinal.{v}) (ho' : o' < μ) (x : φ.sub o'),
        sμ ⟨x.1, φ.mono ho'.le x.2⟩ = prev o' ho' x } := by
  classical
  have : Nonempty {β : Ordinal.{v} // β < μ} := ⟨⟨0, hμ.bot_lt⟩⟩
  have hdir : Directed (· ≤ ·) fun β : {β : Ordinal.{v} // β < μ} ↦ φ.sub β.1 :=
    fun a b ↦ ⟨⟨max a.1 b.1, max_lt a.2 b.2⟩, φ.mono (le_max_left _ _), φ.mono (le_max_right _ _)⟩
  have hmem (x : φ.sub μ) : ∃ o' < μ, x.1 ∈ φ.sub o' := by
    let y : M := x.1
    have hy : y ∈ φ.sub μ := x.2
    rw [φ.limit μ hμ, Submodule.mem_iSup_of_directed _ hdir] at hy
    exact ⟨hy.choose.1, hy.choose.2, hy.choose_spec⟩
  have huniq {o₁ o₂ : Ordinal.{v}} (ho₁ : o₁ < μ) (ho₂ : o₂ < μ)
      {x : M} (hx₁ : x ∈ φ.sub o₁) (hx₂ : x ∈ φ.sub o₂) :
      prev o₁ ho₁ ⟨x, hx₁⟩ = prev o₂ ho₂ ⟨x, hx₂⟩ := by
    rcases le_total o₁ o₂ with hle | hle
    · exact (hcompat _ _ ho₁ ho₂ hle ⟨_, hx₁⟩).symm
    · exact hcompat _ _ ho₂ ho₁ hle ⟨_, hx₂⟩
  let toFun (x : φ.sub μ) : S.X₂ :=
    prev (Classical.choose (hmem x)) (Classical.choose_spec (hmem x)).1
      ⟨x.1, (Classical.choose_spec (hmem x)).2⟩
  have htoFun (x : φ.sub μ) {o' : Ordinal.{v}} (ho' : o' < μ) (hx' : x.1 ∈ φ.sub o') :
      toFun x = prev o' ho' ⟨x.1, hx'⟩ :=
    huniq (Classical.choose_spec (hmem x)).1 ho' (Classical.choose_spec (hmem x)).2 hx'
  let sμ : φ.sub μ →ₗ[R] S.X₂ :=
    { toFun := toFun
      map_add' := fun x y ↦ by
        obtain ⟨ox, hox, hx⟩ := hmem x; obtain ⟨oy, hoy, hy⟩ := hmem y
        have ho : max ox oy < μ := max_lt hox hoy
        have hx' := φ.mono (le_max_left ox oy) hx; have hy' := φ.mono (le_max_right ox oy) hy
        rw [htoFun (x + y) ho ((φ.sub _).add_mem hx' hy'), htoFun x ho hx', htoFun y ho hy',
          ← map_add]; rfl
      map_smul' := fun r x ↦ by
        obtain ⟨ox, hox, hx⟩ := hmem x
        rw [htoFun (r • x) hox ((φ.sub ox).smul_mem r hx), htoFun x hox hx,
          RingHom.id_apply, ← map_smul]; rfl }
  refine ⟨sμ, fun x ↦ ?_, fun o' ho' x ↦ htoFun ⟨x.1, φ.mono ho'.le x.2⟩ ho' x.2⟩
  obtain ⟨o', ho', hx'⟩ := hmem x
  change S.g (toFun x) = h3 ▸ x.1; rw [htoFun x ho' hx', hsec o' ho' ⟨x.1, hx'⟩]

/-- **Relative Eklof's Lemma** for an injective-pure exact structure
`injectivePure (ExactStructure.abelian (ModuleCat.{v} R)) Y`: if `M` is a transfinite
`𝒢`-extension and every object in `𝒢` is left `Ext¹`-orthogonal to `N`, then `M` is left
`Ext¹`-orthogonal to `N`. -/
theorem eklof_isExtOneOrthogonal {R : Type u} [Ring R]
    (Y : ObjectProperty (ModuleCat.{v} R)) (𝒢 : ObjectProperty (ModuleCat.{v} R))
    {M N : ModuleCat.{v} R}
    (hM : IsTransfiniteExtension (injectivePure (ExactStructure.abelian (ModuleCat.{v} R)) Y) 𝒢 M)
    (h𝒢 : ∀ ⦃Q : ModuleCat.{v} R⦄, 𝒢 Q →
      IsExtOneOrthogonal (injectivePure (ExactStructure.abelian (ModuleCat.{v} R)) Y) Q N) :
    IsExtOneOrthogonal (injectivePure (ExactStructure.abelian (ModuleCat.{v} R)) Y) M N := by
  classical
  let E := injectivePure (ExactStructure.abelian (ModuleCat.{v} R)) Y
  rw [isExtOneOrthogonal_iff_forall_nonempty_splitting]
  intro S hS h1 h3
  obtain ⟨φ⟩ := (isTransfiniteExtension_iff E 𝒢 M).mp hM
  let succExt (o : Ordinal.{v}) (so : φ.sub o →ₗ[R] S.X₂) : φ.sub (o + 1) →ₗ[R] S.X₂ :=
    if h : o < φ.bound ∧ ∀ x : φ.sub o, S.g (so x) = h3 ▸ x.1 then
      (eklofSuccExtension φ h𝒢 hS h1 h3 o h.1 so h.2).1.comp
        (LinearEquiv.ofEq _ _ (congrArg φ.sub (Order.succ_eq_add_one o).symm)).toLinearMap
    else 0
  let s : ∀ α : Ordinal.{v}, φ.sub α →ₗ[R] S.X₂ := fun α ↦
    Ordinal.limitRecOn α (0 : φ.sub 0 →ₗ[R] S.X₂) succExt fun μ hμ prev ↦
      if h : (∀ o' (ho' : o' < μ) (x : φ.sub o'), S.g (prev o' ho' x) = h3 ▸ x.1) ∧
          (∀ o₁ o₂ (ho₁ : o₁ < μ) (ho₂ : o₂ < μ) (hle : o₁ ≤ o₂) (x : φ.sub o₁),
            prev o₂ ho₂ ⟨x.1, φ.mono hle x.2⟩ = prev o₁ ho₁ x) then
        (eklofLimitExtension φ h3 μ hμ prev h.1 h.2).1
      else 0
  have hs_props : ∀ α : Ordinal.{v},
      (α ≤ φ.bound → ∀ x : φ.sub α, S.g (s α x) = h3 ▸ x.1) ∧
      (∀ β (hβα : β ≤ α), α ≤ φ.bound → ∀ x : φ.sub β, s α ⟨x.1, φ.mono hβα x.2⟩ = s β x) := by
    intro α; refine Ordinal.limitRecOn α ?_ ?_ ?_
    · refine ⟨fun _ x ↦ ?_, fun β hβ _ x ↦ ?_⟩
      · have hx0 : x.1 = 0 := by simpa using (φ.bot ▸ x.2 : x.1 ∈ (⊥ : Submodule R M))
        have hs0 : s 0 x = 0 := by simp [s, Ordinal.limitRecOn_zero]
        subst h3; simp [hs0, hx0]
      · obtain rfl : β = 0 := le_zero_iff.mp hβ; rfl
    · intro o ho
      have hsucc : ∀ ho_lt : o < φ.bound, s (o + 1) =
          (eklofSuccExtension φ h𝒢 hS h1 h3 o ho_lt (s o) (ho.1 ho_lt.le)).1.comp
            (LinearEquiv.ofEq _ _
              (congrArg φ.sub (Order.succ_eq_add_one o).symm)).toLinearMap := fun ho_lt ↦ by
        have hs_eq : s (o + 1) = succExt o (s o) := by
          simpa only [s] using Ordinal.limitRecOn_add_one o _ _ _
        rw [hs_eq]; exact dite_eq_left ⟨ho_lt, ho.1 ho_lt.le⟩
      refine ⟨fun hle x ↦ ?_, fun β hβ hle x ↦ ?_⟩
      · have ho_lt : o < φ.bound := lt_of_lt_of_le (Order.lt_succ o) hle; rw [hsucc ho_lt]
        exact (eklofSuccExtension φ h𝒢 hS h1 h3 o ho_lt (s o) (ho.1 ho_lt.le)).2.1 _
      · have ho_lt : o < φ.bound := lt_of_lt_of_le (Order.lt_succ o) hle
        rcases eq_or_lt_of_le hβ with rfl | hlt
        · rfl
        · have hβo : β ≤ o := Order.lt_succ_iff.mp hlt; rw [hsucc ho_lt]
          exact ((eklofSuccExtension φ h𝒢 hS h1 h3 o ho_lt (s o)
            (ho.1 ho_lt.le)).2.2 ⟨x.1, φ.mono hβo x.2⟩).trans (ho.2 β hβo ho_lt.le x)
    · intro μ hμ hprev
      let hcond (hμb : μ ≤ φ.bound) :
          (∀ o' (ho' : o' < μ) (x : φ.sub o'), S.g (s o' x) = h3 ▸ x.1) ∧
          (∀ o₁ o₂ (ho₁ : o₁ < μ) (ho₂ : o₂ < μ) (hle : o₁ ≤ o₂) (x : φ.sub o₁),
            s o₂ ⟨x.1, φ.mono hle x.2⟩ = s o₁ x) :=
        ⟨fun o' ho' ↦ (hprev o' ho').1 (ho'.le.trans hμb),
          fun o₁ o₂ _ ho₂ hle x ↦ (hprev o₂ ho₂).2 o₁ hle (ho₂.le.trans hμb) x⟩
      have hseq (hμb : μ ≤ φ.bound) :
          s μ = (eklofLimitExtension φ h3 μ hμ (fun o' _ ↦ s o')
            (hcond hμb).1 (hcond hμb).2).1 := by
        dsimp only [s]; rw [Ordinal.limitRecOn_limit μ _ _ _ hμ]; exact dite_eq_left (hcond hμb)
      refine ⟨fun hμb x ↦ ?_, fun β hβ hμb x ↦ ?_⟩
      · rw [hseq hμb]
        exact (eklofLimitExtension φ h3 μ hμ (fun o' _ ↦ s o') (hcond hμb).1 (hcond hμb).2).2.1 x
      · rcases eq_or_lt_of_le hβ with rfl | hlt; · rfl
        · rw [hseq hμb]
          exact (eklofLimitExtension φ h3 μ hμ (fun o' _ ↦ s o')
            (hcond hμb).1 (hcond hμb).2).2.2 β hlt x
  let eTop : S.X₃ ≃ₗ[R] φ.sub φ.bound :=
    (eqToIso h3).toLinearEquiv ≪≫ₗ (Submodule.topEquiv.symm ≪≫ₗ LinearEquiv.ofEq _ _ φ.top.symm)
  let sec : S.X₃ ⟶ S.X₂ := ModuleCat.ofHom ((s φ.bound).comp eTop.toLinearMap)
  have hsec : sec ≫ S.g = 𝟙 S.X₃ := by
    ext x; change S.g (s φ.bound (eTop x)) = x
    rw [(hs_props φ.bound).1 le_rfl (eTop x)]; subst h3; rfl
  exact ⟨(E.isKernelCokernelPair S hS).splittingOfSection sec hsec⟩

/-- **Relative Eklof's Lemma** for the exact structure `h.exactStructure` of an admissible
balanced pair `(X, Y)` on `ModuleCat.{v} R`. -/
theorem isBalancedPair_eklof_isExtOneOrthogonal {R : Type u} [Ring R]
    {X Y : ObjectProperty (ModuleCat.{v} R)}
    (h : CategoryTheory.Abelian.IsBalancedPair X Y) (hadm : CategoryTheory.Abelian.IsAdmissible X)
    (𝒢 : ObjectProperty (ModuleCat.{v} R)) {M N : ModuleCat.{v} R}
    (hM : IsTransfiniteExtension h.exactStructure 𝒢 M)
    (h𝒢 : ∀ ⦃Q : ModuleCat.{v} R⦄, 𝒢 Q → IsExtOneOrthogonal h.exactStructure Q N) :
    IsExtOneOrthogonal h.exactStructure M N := by
  rw [h.exactStructure_eq_injectivePure hadm] at hM h𝒢 ⊢
  exact eklof_isExtOneOrthogonal Y 𝒢 hM h𝒢

end EklofLemma

/-! ### Special `Ext¹`-preenvelopes for balanced pairs -/

section SpecialPreenvelope

section StepHelpers

variable {R : Type u} [Ring R]

private noncomputable def stepSigmaSC {E : ExactStructure (ModuleCat.{v} R)} {S : ModuleCat.{v} R}
    (P_S : E.ProjectivePresentation S) (M : ModuleCat.{v} R) :
    ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk (Limits.Sigma.map fun _ : (P_S.K ⟶ M) ↦ P_S.i)
    (Limits.Sigma.map fun _ : (P_S.K ⟶ M) ↦ P_S.p) <| by
      apply Limits.Sigma.hom_ext; intro f
      rw [← Category.assoc, Limits.Sigma.ι_map, Category.assoc, Limits.Sigma.ι_map,
        ← Category.assoc, P_S.zero, zero_comp, comp_zero]

private lemma stepSigmaSC_conflation {X Y : ObjectProperty (ModuleCat.{v} R)}
    (h : CategoryTheory.Abelian.IsBalancedPair X Y)
    (hadm : CategoryTheory.Abelian.IsAdmissible X) {S : ModuleCat.{v} R}
    (P_S : h.exactStructure.ProjectivePresentation S) (M : ModuleCat.{v} R) :
    h.exactStructure.Conflation (stepSigmaSC P_S M) :=
  h.moduleCat_conflation_sigma hadm
    (fun _ : (P_S.K ⟶ M) ↦ ShortComplex.mk P_S.i P_S.p P_S.zero) (fun _ ↦ P_S.conflation)

private noncomputable def stepEval {E : ExactStructure (ModuleCat.{v} R)} {S : ModuleCat.{v} R}
    (P_S : E.ProjectivePresentation S) (M : ModuleCat.{v} R) :
    (stepSigmaSC P_S M).X₁ ⟶ M := Limits.Sigma.desc fun f ↦ f

private noncomputable def stepSuccStruct {E : ExactStructure (ModuleCat.{v} R)}
    {S : ModuleCat.{v} R} (P_S : E.ProjectivePresentation S) (Z : ModuleCat.{v} R) :
    CategoryTheory.SmallObject.SuccStruct (ModuleCat.{v} R) where
  X₀ := Z
  succ M := pushout (stepSigmaSC P_S M).f (stepEval P_S M)
  toSucc M := pushout.inr (stepSigmaSC P_S M).f (stepEval P_S M)

private lemma isInflation_extend {X Y : ObjectProperty (ModuleCat.{v} R)}
    (h : CategoryTheory.Abelian.IsBalancedPair X Y)
    (hadm : CategoryTheory.Abelian.IsAdmissible X)
    {A B Y' : ModuleCat.{v} R} {i : A ⟶ B} (hi : h.exactStructure.IsInflation i)
    (hY' : Y Y') (f : A ⟶ Y') : ∃ g : B ⟶ Y', i ≫ g = f := by
  rw [h.exactStructure_eq_injectivePure hadm, injectivePure_isInflation_iff] at hi
  exact hi.2 hY' f

private lemma extend_from_wellOrder {X Y : ObjectProperty (ModuleCat.{v} R)}
    (h : CategoryTheory.Abelian.IsBalancedPair X Y) (hadm : CategoryTheory.Abelian.IsAdmissible X)
    {K : Type v} [LinearOrder K] [OrderBot K] [SuccOrder K] [WellFoundedLT K]
    (F : K ⥤ ModuleCat.{v} R) [F.IsWellOrderContinuous]
    (hstep : ∀ k : K, ¬ IsMax k →
      h.exactStructure.IsInflation (F.map (homOfLE (Order.le_succ k))))
    (P : K → Prop) (hP_down : ∀ {x y : K}, x ≤ y → P y → P x)
    (a : K) (_ha : P a) {Y' : ModuleCat.{v} R} (hY' : Y Y') (f : F.obj a ⟶ Y') :
    ∃ g : ∀ x : K, F.obj x ⟶ Y',
      (∀ x, P x → ∀ hxa : x ≤ a, g x = F.map (homOfLE hxa) ≫ f) ∧
      (∀ x y, P x → ∀ hyx : y ≤ x, F.map (homOfLE hyx) ≫ g x = g y) := by
  classical
  let mkLimCoc (ν : K) (prev : ∀ y < ν, F.obj y ⟶ Y')
      (hcompat : ∀ y₁ y₂ (hy₁ : y₁ < ν) (hy₂ : y₂ < ν) (h₁₂ : y₁ ≤ y₂),
        F.map (homOfLE h₁₂) ≫ prev y₂ hy₂ = prev y₁ hy₁) :
      Cocone ((Set.principalSegIio ν).monotone.functor ⋙ F) :=
    { pt := Y'
      ι := { app := fun y ↦ prev y.1 y.2
             naturality := fun {y₁ y₂} u ↦ by
               dsimp; rw [Category.comp_id,
                 congr_arg F.map (Subsingleton.elim _ (homOfLE (leOfHom u)))]
               exact hcompat y₁.1 y₂.1 y₁.2 y₂.2 (leOfHom u) } }
  let extBot (b : K) (_ : IsMin b) : F.obj b ⟶ Y' :=
    if hba : b ≤ a then F.map (homOfLE hba) ≫ f else 0
  let extStep (c : K) (hc : ¬ IsMax c) (gc : F.obj c ⟶ Y') : F.obj (Order.succ c) ⟶ Y' :=
    if hsc : Order.succ c ≤ a then F.map (homOfLE hsc) ≫ f
    else (isInflation_extend h hadm (hstep c hc) hY' gc).choose
  let extLim (ν : K) (hν : Order.IsSuccLimit ν) (prev : ∀ y < ν, F.obj y ⟶ Y') :
      F.obj ν ⟶ Y' :=
    if hνa : ν ≤ a then F.map (homOfLE hνa) ≫ f
    else if hcompat : ∀ y₁ y₂ (hy₁ : y₁ < ν) (hy₂ : y₂ < ν) (h₁₂ : y₁ ≤ y₂),
        F.map (homOfLE h₁₂) ≫ prev y₂ hy₂ = prev y₁ hy₁ then
      (F.isColimitOfIsWellOrderContinuous ν hν).desc (mkLimCoc ν prev hcompat)
    else 0
  let g : ∀ x : K, F.obj x ⟶ Y' := fun x ↦
    SuccOrder.limitRecOn (motive := fun x ↦ F.obj x ⟶ Y') x extBot extStep extLim
  have hg : ∀ x : K, P x →
      (∀ hxa : x ≤ a, g x = F.map (homOfLE hxa) ≫ f) ∧
      (∀ y (hyx : y ≤ x), F.map (homOfLE hyx) ≫ g x = g y) := by
    intro x; refine SuccOrder.limitRecOn x ?_ ?_ ?_
    · intro b hb _; obtain rfl : b = ⊥ := hb.eq_bot
      have hbot : g ⊥ = F.map (homOfLE (bot_le : ⊥ ≤ a)) ≫ f := by
        dsimp only [g]; rw [SuccOrder.limitRecOn_isMin extBot extStep extLim isMin_bot]
        exact dite_eq_left bot_le
      exact ⟨fun _ ↦ hbot, fun y hy ↦ by obtain rfl : y = ⊥ := le_bot_iff.mp hy; simp [F.map_id]⟩
    · intro c hc ihc hPsc
      have hPc : P c := hP_down (Order.le_succ c) hPsc
      have heq : g (Order.succ c) = extStep c hc (g c) :=
        SuccOrder.limitRecOn_succ_of_not_isMax extBot extStep extLim hc
      by_cases hsc : Order.succ c ≤ a
      · have hval : g (Order.succ c) = F.map (homOfLE hsc) ≫ f := heq.trans (dite_eq_left hsc)
        refine ⟨fun _ ↦ hval, fun y hy ↦ ?_⟩
        rcases eq_or_lt_of_le hy with rfl | hlt_y; · simp [F.map_id]
        · have hyc : y ≤ c := (Order.lt_succ_iff_of_not_isMax hc).mp hlt_y
          rw [hval, ← (ihc hPc).2 y hyc, (ihc hPc).1 ((Order.le_succ c).trans hsc),
            ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp]; rfl
      · have hval : g (Order.succ c) =
            (isInflation_extend h hadm (hstep c hc) hY' (g c)).choose :=
          heq.trans (dite_eq_right hsc)
        have hstep_eq : F.map (homOfLE (Order.le_succ c)) ≫ g (Order.succ c) = g c := by
          rw [hval]; exact (isInflation_extend h hadm (hstep c hc) hY' (g c)).choose_spec
        refine ⟨fun hcontra ↦ absurd hcontra hsc, fun y hy ↦ ?_⟩
        rcases eq_or_lt_of_le hy with rfl | hlt_y; · simp [F.map_id]
        · have hyc : y ≤ c := (Order.lt_succ_iff_of_not_isMax hc).mp hlt_y
          rw [show F.map (homOfLE hy) = F.map (homOfLE hyc) ≫ F.map (homOfLE (Order.le_succ c))
            from by rw [← F.map_comp]; rfl, Category.assoc, hstep_eq, (ihc hPc).2 y hyc]
    · intro ν hν ihν hPν
      have heq : g ν = extLim ν hν (fun y _ ↦ g y) :=
        SuccOrder.limitRecOn_of_isSuccLimit extBot extStep extLim hν
      by_cases hνa : ν ≤ a
      · have hval : g ν = F.map (homOfLE hνa) ≫ f := heq.trans (dite_eq_left hνa)
        refine ⟨fun _ ↦ hval, fun y hy ↦ ?_⟩
        rcases eq_or_lt_of_le hy with rfl | hlt_y; · simp [F.map_id]
        · rw [hval, (ihν y hlt_y (hP_down hy hPν)).1 (hy.trans hνa),
            ← Category.assoc, ← F.map_comp]; rfl
      · have hcompat : ∀ y₁ y₂ (hy₁ : y₁ < ν) (hy₂ : y₂ < ν) (h₁₂ : y₁ ≤ y₂),
            F.map (homOfLE h₁₂) ≫ g y₂ = g y₁ :=
          fun y₁ y₂ _ hy₂ h₁₂ ↦ (ihν y₂ hy₂ (hP_down hy₂.le hPν)).2 y₁ h₁₂
        have hval : g ν = (F.isColimitOfIsWellOrderContinuous ν hν).desc
            (mkLimCoc ν (fun y _ ↦ g y) hcompat) := by
          rw [heq]; dsimp only [extLim]; rw [dite_eq_right hνa, dite_eq_left hcompat]
        refine ⟨fun hcontra ↦ absurd hcontra hνa, fun y hy ↦ ?_⟩
        rcases eq_or_lt_of_le hy with rfl | hlt_y; · simp [F.map_id]
        · rw [hval]; exact (F.isColimitOfIsWellOrderContinuous ν hν).fac _ ⟨y, hlt_y⟩
  exact ⟨g, fun x hx ↦ (hg x hx).1, fun x y hx ↦ (hg x hx).2 y⟩

private lemma isInflation_of_cocone_extend {X Y : ObjectProperty (ModuleCat.{v} R)}
    (h : CategoryTheory.Abelian.IsBalancedPair X Y) (hadm : CategoryTheory.Abelian.IsAdmissible X)
    {L : Type v} [SmallCategory L] [IsFiltered L] {G : L ⥤ ModuleCat.{v} R}
    (hmono : ∀ {x y : L} (u : x ⟶ y), Mono (G.map u)) {c : Cocone G} (hc : IsColimit c) (a : L)
    (hext : ∀ {Y' : ModuleCat.{v} R}, Y Y' → ∀ (f : G.obj a ⟶ Y'),
      ∃ g : ∀ y : L, G.obj y ⟶ Y',
        g a = f ∧ ∀ {y₁ y₂ : L} (u : y₁ ⟶ y₂), G.map u ≫ g y₂ = g y₁) :
    h.exactStructure.IsInflation (c.ι.app a) := by
  have hmono_a : Mono (c.ι.app a) :=
    (ModuleCat.mono_iff_injective _).mpr (filtered_colimit_iota_injective hc hmono a)
  rw [h.exactStructure_eq_injectivePure hadm, injectivePure_isInflation_iff]
  refine ⟨(abelian_isInflation_iff _).mpr hmono_a, fun Y' hY' f ↦ ?_⟩
  obtain ⟨g, hga, hgnat⟩ := hext hY' f
  let coc : Cocone G :=
    { pt := Y'
      ι := { app := g, naturality := fun {_ _} u ↦ by dsimp; rw [Category.comp_id, hgnat u] } }
  exact ⟨hc.desc coc, by rw [hc.fac coc a]; exact hga⟩

private lemma isFiltered_Iio_of_isSuccLimit {K : Type*} [LinearOrder K] [OrderBot K]
    {μ : K} (hμ : Order.IsSuccLimit μ) : IsFiltered (Set.Iio μ) :=
  let _ : Nonempty (Set.Iio μ) := ⟨⟨⊥, hμ.bot_lt⟩⟩
  let _ : IsDirected (Set.Iio μ) (· ≤ ·) :=
    ⟨fun x y ↦ ⟨max x y, le_max_left _ _, le_max_right _ _⟩⟩
  isFiltered_of_directed_le_nonempty _

private lemma wellOrderContinuous_map_isInflation {X Y : ObjectProperty (ModuleCat.{v} R)}
    (h : CategoryTheory.Abelian.IsBalancedPair X Y) (hadm : CategoryTheory.Abelian.IsAdmissible X)
    {K : Type v} [LinearOrder K] [OrderBot K] [SuccOrder K] [WellFoundedLT K]
    (F : K ⥤ ModuleCat.{v} R) [F.IsWellOrderContinuous]
    (hstep : ∀ k : K, ¬ IsMax k →
      h.exactStructure.IsInflation (F.map (homOfLE (Order.le_succ k)))) :
    ∀ b a : K, ∀ (hab : a ≤ b), h.exactStructure.IsInflation (F.map (homOfLE hab)) := by
  let E := h.exactStructure
  intro b; refine SuccOrder.limitRecOn b ?_ ?_ ?_
  · intro b₀ hb₀ a hab; obtain rfl : b₀ = ⊥ := hb₀.eq_bot; obtain rfl : a = ⊥ := le_bot_iff.mp hab
    simpa [F.map_id] using E.isInflation_id (F.obj ⊥)
  · intro c hc ih a hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simpa [F.map_id] using E.isInflation_id (F.obj (Order.succ c))
    · have hac : a ≤ c := (Order.lt_succ_iff_of_not_isMax hc).mp hlt
      rw [show F.map (homOfLE hab) = F.map (homOfLE hac) ≫ F.map (homOfLE (Order.le_succ c))
        from by rw [← F.map_comp]; rfl]
      exact E.isInflation_comp _ _ (ih a hac) (hstep c hc)
  · intro μ hμ ih a haμ
    rcases eq_or_lt_of_le haμ with rfl | hlt
    · simpa [F.map_id] using E.isInflation_id (F.obj a)
    · have hcoc := F.isColimitOfIsWellOrderContinuous μ hμ
      have : IsFiltered (Set.Iio μ) := isFiltered_Iio_of_isSuccLimit hμ
      exact isInflation_of_cocone_extend h hadm (fun {x y} u ↦ (ih y.1 y.2 x.1 (leOfHom u)).mono)
        hcoc ⟨a, hlt⟩ fun hY' f ↦ by
          obtain ⟨g, hg1, hg2⟩ := extend_from_wellOrder h hadm F hstep (fun x ↦ x < μ)
            (fun hxy hy ↦ hxy.trans_lt hy) a hlt hY' f
          exact ⟨fun y ↦ g y.1, by simpa [F.map_id] using hg1 a hlt le_rfl, fun {y₁ y₂} u ↦ by
            dsimp; rw [congr_arg F.map (Subsingleton.elim _ (homOfLE (leOfHom u)))]
            exact hg2 y₂.1 y₁.1 y₂.2 (leOfHom u)⟩

private lemma wellOrderContinuous_cocone_isInflation {X Y : ObjectProperty (ModuleCat.{v} R)}
    (h : CategoryTheory.Abelian.IsBalancedPair X Y) (hadm : CategoryTheory.Abelian.IsAdmissible X)
    {K : Type v} [LinearOrder K] [OrderBot K] [SuccOrder K] [WellFoundedLT K] [IsFiltered K]
    (F : K ⥤ ModuleCat.{v} R) [F.IsWellOrderContinuous]
    (hstep : ∀ k : K, ¬ IsMax k →
      h.exactStructure.IsInflation (F.map (homOfLE (Order.le_succ k))))
    {c : Cocone F} (hc : IsColimit c) (a : K) :
    h.exactStructure.IsInflation (c.ι.app a) := by
  have hmap := wellOrderContinuous_map_isInflation h hadm F hstep
  exact isInflation_of_cocone_extend h hadm (fun {x y} u ↦ (hmap y x (leOfHom u)).mono) hc a
    fun hY' f ↦ by
      obtain ⟨g, hg1, hg2⟩ := extend_from_wellOrder h hadm F hstep (fun _ ↦ True)
        (fun _ _ ↦ trivial) a trivial hY' f
      exact ⟨g, by simpa [F.map_id] using hg1 a trivial le_rfl, fun {y₁ y₂} u ↦ by
        rw [congr_arg F.map (Subsingleton.elim _ (homOfLE (leOfHom u)))]
        exact hg2 y₂ y₁ trivial (leOfHom u)⟩

private lemma isSuccLimit_toType {κ₀ μ : Ordinal.{v}} (hμ : Order.IsSuccLimit μ) (hμκ : μ < κ₀) :
    let _ : Nonempty κ₀.ToType := Ordinal.nonempty_toType_iff.mpr (hμ.bot_lt.trans hμκ).ne'
    let _ : OrderBot κ₀.ToType := WellFoundedLT.toOrderBot _
    Order.IsSuccLimit (Ordinal.ToType.mk ⟨μ, hμκ⟩) := by
  have : Nonempty κ₀.ToType := Ordinal.nonempty_toType_iff.mpr (hμ.bot_lt.trans hμκ).ne'
  let : OrderBot κ₀.ToType := WellFoundedLT.toOrderBot _
  let e : Set.Iio κ₀ ≃o κ₀.ToType := Ordinal.ToType.mk
  have h0 : (0 : Ordinal.{v}) < κ₀ := hμ.bot_lt.trans hμκ
  rw [Order.isSuccLimit_iff_of_orderBot]
  refine ⟨fun hbot ↦ not_lt_of_ge (bot_le : ⊥ ≤ e ⟨0, h0⟩)
    (hbot ▸ e.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hμ.bot_lt)), fun a ha ↦ ?_⟩
  have hlt : (e.symm a).1 < μ := by
    have ht := e.symm.lt_iff_lt.mpr ha.lt; rwa [e.symm_apply_apply] at ht
  have hslt : Order.succ (e.symm a).1 < μ := hμ.succ_lt hlt
  have h1 : a < e ⟨Order.succ (e.symm a).1, hslt.trans hμκ⟩ := by
    rw [← e.symm.lt_iff_lt, e.symm_apply_apply]
    exact Subtype.mk_lt_mk.mpr (Order.lt_succ (e.symm a).1)
  exact ha.2 h1 (e.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hslt))

private lemma stepSucc_isPushout {E : ExactStructure (ModuleCat.{v} R)} {S : ModuleCat.{v} R}
    (P_S : E.ProjectivePresentation S) (Z : ModuleCat.{v} R)
    {J : Type v} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    [HasIterationOfShape J (ModuleCat.{v} R)] (j : J) (hj : ¬ IsMax j) :
    let Φ := stepSuccStruct P_S Z
    ∃ inP : (stepSigmaSC P_S ((Φ.iterationFunctor J).obj j)).X₂ ⟶
        (Φ.iterationFunctor J).obj (Order.succ j),
      IsPushout (stepSigmaSC P_S ((Φ.iterationFunctor J).obj j)).f
        (stepEval P_S ((Φ.iterationFunctor J).obj j)) inP
        ((Φ.iterationFunctor J).map (homOfLE (Order.le_succ j))) := by
  let Φ := stepSuccStruct P_S Z; let F := Φ.iterationFunctor J
  let iso := (Φ.iterationFunctorObjSuccIso j hj).symm
  exact ⟨pushout.inl _ _ ≫ iso.hom, IsPushout.of_iso
    (IsPushout.of_hasPushout (stepSigmaSC P_S (F.obj j)).f (stepEval P_S (F.obj j)))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) iso
    (by dsimp only [F, Φ]; simp) (by dsimp only [F, Φ]; simp) (by dsimp only [F, Φ]; simp)
    (by simpa [iso, Φ, F, stepSuccStruct] using (Φ.iterationFunctor_map_succ j hj).symm)⟩

private lemma functor_map_homOfLE_comp_eqToIso {J C : Type*} [Preorder J] [Category C]
    (F : J ⥤ C) {x y y' : J} (hxy : x ≤ y) (hy : y' = y) (hxy' : x ≤ y') :
    F.map (homOfLE hxy) ≫ (eqToIso (congrArg F.obj hy.symm)).hom = F.map (homOfLE hxy') := by
  subst hy; simp

end StepHelpers

/-- **Existence of special `Ext¹`-preenvelopes** (Eklof–Trlifaj small-object construction): for
any admissible balanced pair `(X, Y)` on `ModuleCat.{v} R` and modules `S, Z : ModuleCat.{v} R`,
`Z` admits a special `(S^{⊥₁})`-preenvelope in `h.exactStructure`, i.e. a conflation
`0 → Z → M → L → 0` with `M ∈ S^{⊥₁}` and `L ∈ ⊥₁(S^{⊥₁})`. -/
theorem exists_specialExtOnePreenvelope {R : Type u} [Ring R]
    {X Y : ObjectProperty (ModuleCat.{v} R)}
    (h : CategoryTheory.Abelian.IsBalancedPair X Y)
    (hadm : CategoryTheory.Abelian.IsAdmissible X) (S Z : ModuleCat.{v} R) :
    HasSpecialPreenvelope h.exactStructure
      (leftExtOneOrthogonal h.exactStructure
        (rightExtOneOrthogonal h.exactStructure (ObjectProperty.singleton S)))
      (rightExtOneOrthogonal h.exactStructure (ObjectProperty.singleton S)) Z := by
  classical
  let E := h.exactStructure
  let P_S := (h.enoughProjectives_exactStructure hadm).projectivePresentation S
  let κ := Order.succ (Cardinal.aleph0.{v} ⊔ #(P_S.K : Type v))
  have hκ_reg : κ.IsRegular := Cardinal.isRegular_succ le_sup_left
  have hK_lt_κ : #(P_S.K : Type v) < κ := le_sup_right.trans_lt (Order.lt_succ _)
  have hκ_lim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ_reg.aleph0_le
  have hκ_cof : κ.ord.cof = κ := hκ_reg.cof_ord
  let J := κ.ord.ToType
  have : Nonempty J := Ordinal.nonempty_toType_iff.mpr hκ_lim.ne_bot
  let : OrderBot J := WellFoundedLT.toOrderBot J
  have : NoMaxOrder J := Cardinal.noMaxOrder hκ_reg.aleph0_le
  have : IsFiltered J := isFiltered_of_directed_le_nonempty J
  let e : Set.Iio κ.ord ≃o J := Ordinal.ToType.mk
  let Φ := stepSuccStruct P_S Z; let F := Φ.iterationFunctor J
  let c := Φ.iterationCocone J; let hc : IsColimit c := Φ.isColimitIterationCocone J
  let Mtop := Φ.iteration J; let ι : ∀ x : J, F.obj x ⟶ Mtop := fun x ↦ c.ι.app x
  have hι_w : ∀ {x y : J} (hxy : x ≤ y), F.map (homOfLE hxy) ≫ ι y = ι x := fun hxy ↦ c.w _
  have hstep_inf : ∀ j : J, ¬ IsMax j → E.IsInflation (F.map (homOfLE (Order.le_succ j))) := by
    intro j hj; obtain ⟨_, hsq⟩ := stepSucc_isPushout P_S Z j hj
    have hinf := E.isInflation_f
      (E.conflation_cobaseChange (stepSigmaSC_conflation h hadm P_S _) hsq)
    rwa [cobaseChange_def] at hinf
  have hchain_inf := wellOrderContinuous_map_isInflation h hadm F hstep_inf
  have hι_inf : ∀ a : J, E.IsInflation (ι a) :=
    wellOrderContinuous_cocone_isInflation h hadm F hstep_inf hc
  have hMtop_right : rightExtOneOrthogonal E (ObjectProperty.singleton S) Mtop := by
    rw [rightExtOneOrthogonal_iff]
    rintro Q hQ; rw [ObjectProperty.singleton_iff] at hQ; subst hQ
    rw [isExtOneOrthogonal_iff_forall_nonempty_splitting]
    intro T hT h1 h3
    let u : P_S.P ⟶ T.X₂ :=
      P_S.isProjective.factorThru (E.isDeflation_g hT) (P_S.p ≫ eqToHom h3.symm)
    have hu_zero : (P_S.i ≫ u) ≫ T.g = 0 := by
      rw [Category.assoc, P_S.isProjective.factorThru_comp, ← Category.assoc, P_S.zero, zero_comp]
    let k : P_S.K ⟶ T.X₁ := (E.isKernelCokernelPair T hT).lift (P_S.i ≫ u) hu_zero
    have hk : k ≫ T.f = P_S.i ≫ u := (E.isKernelCokernelPair T hT).lift_f _ _
    let f : P_S.K ⟶ Mtop := k ≫ eqToHom h1
    choose j w hw using fun z : P_S.K ↦ filtered_jointly_surjective hc (f z)
    have hα_sup : (⨆ z : P_S.K, (e.symm (j z)).1) < κ.ord :=
      Ordinal.iSup_lt_of_lt_cof (by rw [hκ_cof]; exact hK_lt_κ) (fun z ↦ (e.symm (j z)).2)
    let a : J := e ⟨⨆ z : P_S.K, (e.symm (j z)).1, hα_sup⟩
    have hj_le : ∀ z : P_S.K, j z ≤ a := fun z ↦ by
      rw [← e.symm.le_iff_le]; change (e.symm (j z)).1 ≤ (e.symm a).1
      dsimp only [a]; rw [e.symm_apply_apply]; exact le_ciSup Ordinal.bddAbove_of_small z
    let f₀_fun : P_S.K → F.obj a := fun z ↦ F.map (homOfLE (hj_le z)) (w z)
    have hmap_a : ∀ z : P_S.K, ι a (f₀_fun z) = f z := fun z ↦ by
      change (F.map (homOfLE (hj_le z)) ≫ ι a) (w z) = f z; rw [hι_w]; exact hw z
    have hinj_a : Function.Injective (ι a) := (ModuleCat.mono_iff_injective _).mp (hι_inf a).mono
    let f₀ : P_S.K ⟶ F.obj a := ModuleCat.ofHom
      { toFun := f₀_fun
        map_add' := fun z₁ z₂ ↦ hinj_a (by
          change ι a (f₀_fun (z₁ + z₂)) = ι a (f₀_fun z₁ + f₀_fun z₂)
          rw [hmap_a, map_add, map_add, hmap_a, hmap_a])
        map_smul' := fun r z ↦ hinj_a (by
          change ι a (f₀_fun (r • z)) = ι a (r • f₀_fun z)
          rw [hmap_a, map_smul, map_smul, hmap_a]) }
    have hf₀ : f₀ ≫ ι a = f := by ext z; exact hmap_a z
    obtain ⟨inP, hsq⟩ := stepSucc_isPushout P_S Z a (not_isMax a)
    let ιP : P_S.P ⟶ (stepSigmaSC P_S (F.obj a)).X₂ :=
      Limits.Sigma.ι (fun _ : (P_S.K ⟶ F.obj a) ↦ P_S.P) f₀
    let hP : P_S.P ⟶ Mtop := ιP ≫ inP ≫ ι (Order.succ a)
    have hPi : P_S.i ≫ hP = f := by
      let ιK : P_S.K ⟶ (stepSigmaSC P_S (F.obj a)).X₁ :=
        Limits.Sigma.ι (fun _ : (P_S.K ⟶ F.obj a) ↦ P_S.K) f₀
      have hi_map : P_S.i ≫ ιP = ιK ≫ (stepSigmaSC P_S (F.obj a)).f :=
        (Limits.Sigma.ι_map (fun _ ↦ P_S.i) f₀).symm
      have hsq_w : (stepSigmaSC P_S (F.obj a)).f ≫ inP =
          stepEval P_S (F.obj a) ≫ F.map (homOfLE (Order.le_succ a)) := hsq.w
      calc P_S.i ≫ hP
        _ = (P_S.i ≫ ιP) ≫ inP ≫ ι (Order.succ a) := by
              dsimp only [hP]; rw [← Category.assoc]
        _ = ιK ≫ ((stepSigmaSC P_S (F.obj a)).f ≫ inP) ≫ ι (Order.succ a) := by
              rw [hi_map, Category.assoc, Category.assoc]
        _ = ιK ≫ (stepEval P_S (F.obj a) ≫ F.map (homOfLE (Order.le_succ a))) ≫
              ι (Order.succ a) := by rw [hsq_w]
        _ = (ιK ≫ stepEval P_S (F.obj a)) ≫ ι a := by
              rw [Category.assoc, Category.assoc, hι_w (Order.le_succ a), ← Category.assoc]
        _ = f := (congrArg (· ≫ ι a) (Limits.Sigma.ι_comp_desc _ f₀)).trans hf₀
    let v : P_S.P ⟶ T.X₂ := u - hP ≫ eqToHom h1.symm ≫ T.f
    have hv : P_S.i ≫ v = 0 := by
      rw [Preadditive.comp_sub, ← hk, ← Category.assoc, ← Category.assoc, hPi]; simp [f]
    let s' : S ⟶ T.X₂ := (E.isKernelCokernelPair _ P_S.conflation).desc v hv
    have hpg : P_S.p ≫ (s' ≫ T.g) = P_S.p ≫ eqToHom h3.symm := by
      rw [← Category.assoc, (E.isKernelCokernelPair _ P_S.conflation).g_desc v hv,
        Preadditive.sub_comp]
      simp only [Category.assoc, T.zero, comp_zero, sub_zero]
      exact P_S.isProjective.factorThru_comp _ _
    have : Epi P_S.p := (E.isDeflation_g P_S.conflation).epi
    have hsg : (eqToHom h3 ≫ s') ≫ T.g = 𝟙 T.X₃ := by
      rw [Category.assoc, (cancel_epi P_S.p).mp hpg, eqToHom_trans, eqToHom_refl]
    exact ⟨(E.isKernelCokernelPair T hT).splittingOfSection (eqToHom h3 ≫ s') hsg⟩
  let i_bot : F.obj ⊥ ≅ Z := Φ.iterationFunctorObjBotIso J
  let i_env : Z ⟶ Mtop := Φ.ιIteration J
  have hi_env_eq : i_env = i_bot.inv ≫ ι ⊥ := rfl
  have hi_env : E.IsInflation i_env :=
    E.isInflation_comp _ _ (E.inflations.of_isIso i_bot.inv) (hι_inf ⊥)
  obtain ⟨L, π, hzero_env, hS_env⟩ := (E.isInflation_iff i_env).mp hi_env
  let S_env : ShortComplex (ModuleCat.{v} R) := ShortComplex.mk i_env π hzero_env
  let 𝒢₀ : ObjectProperty (ModuleCat.{v} R) :=
    fun Q ↦ ∃ I : Type v, Nonempty (Q ≅ ∐ fun _ : I ↦ S)
  have hle_ab : E ≤ ExactStructure.abelian (ModuleCat.{v} R) := by
    dsimp only [E]; rw [h.exactStructure_eq_injectivePure hadm]; exact injectivePure_le _ Y
  have hL_fil : IsTransfiniteExtension E 𝒢₀ L := by
    have he0 : e ⟨0, hκ_lim.bot_lt⟩ = ⊥ := le_antisymm (by
      rw [← e.symm.le_iff_le]; change (e.symm (e ⟨0, hκ_lim.bot_lt⟩)).1 ≤ (e.symm (⊥ : J)).1
      rw [e.symm_apply_apply]; exact bot_le) bot_le
    have he_succ : ∀ {α : Ordinal.{v}} (hα : α < κ.ord),
        e ⟨Order.succ α, hκ_lim.succ_lt hα⟩ = Order.succ (e ⟨α, hα⟩) := fun {α} hα ↦ by
      have hcov : e ⟨α, hα⟩ ⋖ e ⟨Order.succ α, hκ_lim.succ_lt hα⟩ := by
        refine ⟨e.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (Order.lt_succ α)), fun z hz₁ hz₂ ↦ ?_⟩
        exact (Order.covBy_succ α).2
          (Subtype.coe_lt_coe.mp (by simpa [e.symm_apply_apply] using e.symm.lt_iff_lt.mpr hz₁))
          (Subtype.coe_lt_coe.mp (by simpa [e.symm_apply_apply] using e.symm.lt_iff_lt.mpr hz₂))
      exact hcov.succ_eq.symm
    let idx : Ordinal.{v} → J := fun α ↦ if hα : α < κ.ord then e ⟨α, hα⟩ else ⊥
    have hidx_lt {α : Ordinal.{v}} (hα : α < κ.ord) : idx α = e ⟨α, hα⟩ := dite_eq_left hα
    have hidx_mono : ∀ {α β : Ordinal.{v}}, α ≤ β → β < κ.ord → idx α ≤ idx β :=
      fun hαβ hβ ↦ by rw [hidx_lt (hαβ.trans_lt hβ), hidx_lt hβ]; exact e.monotone hαβ
    let sub : Ordinal.{v} → Submodule R L := fun α ↦
      if α < κ.ord then LinearMap.range (ι (idx α) ≫ π).hom else ⊤
    have hsub_lt : ∀ (α : Ordinal.{v}), α < κ.ord →
        sub α = LinearMap.range (ι (idx α) ≫ π).hom := fun _ hα ↦ ite_eq_left hα
    have hsub_ge (α : Ordinal.{v}) (hα : ¬ α < κ.ord) : sub α = ⊤ := ite_eq_right hα
    have hmono : Monotone sub := fun α β hαβ ↦ by
      by_cases hβ : β < κ.ord
      · have hα : α < κ.ord := hαβ.trans_lt hβ
        rw [hsub_lt α hα, hsub_lt β hβ]; rintro _ ⟨x, rfl⟩
        refine ⟨F.map (homOfLE (hidx_mono hαβ hβ)) x, ?_⟩
        change π ((F.map (homOfLE (hidx_mono hαβ hβ)) ≫ ι (idx β)) x) = _; rw [hι_w]; rfl
      · rw [hsub_ge β hβ]; exact le_top
    have hSS_env : S_env.ShortExact :=
      (abelian_conflation S_env).mp (le_iff_conflation.mp hle_ab S_env hS_env)
    have hπ_surj : Function.Surjective π := hSS_env.moduleCat_surjective_g
    have hker_π : LinearMap.range i_env.hom = LinearMap.ker π.hom :=
      hSS_env.exact.moduleCat_range_eq_ker
    have stepData : ∀ (α : Ordinal.{v}) (hα : α < κ.ord),
        E.IsInflation (ModuleCat.ofHom ((sub α).inclusion (hmono (Order.le_succ α)))) ∧
        𝒢₀ (ModuleCat.of R
          (sub (Order.succ α) ⧸ (sub α).comap (sub (Order.succ α)).subtype)) := by
      intro α hα; have hsa : Order.succ α < κ.ord := hκ_lim.succ_lt hα
      let a := idx α; let a' := idx (Order.succ α)
      have ha' : a' = Order.succ a := by
        dsimp only [a, a']; rw [hidx_lt hα, hidx_lt hsa, he_succ hα]
      let i_a : F.obj a ⟶ F.obj a' := F.map (homOfLE (hidx_mono (Order.le_succ α) hsa))
      let j_a := ι a; let j_a' := ι a'
      let k_a : Z ⟶ F.obj a := i_bot.inv ≫ F.map (homOfLE bot_le : ⊥ ⟶ a)
      let k_a' : Z ⟶ F.obj a' := i_bot.inv ≫ F.map (homOfLE bot_le : ⊥ ⟶ a')
      have hja : i_a ≫ j_a' = j_a := hι_w _
      have hka : k_a ≫ i_a = k_a' := by simp [k_a, k_a', i_a, ← F.map_comp]
      have hkj_a : k_a ≫ j_a = i_env := by simp [k_a, j_a, hι_w _, ← hi_env_eq]
      have hkj_a' : k_a' ≫ j_a' = i_env := by simp [k_a', j_a', hι_w _, ← hi_env_eq]
      have hi_a_inf : E.IsInflation i_a := hchain_inf a' a (hidx_mono (Order.le_succ α) hsa)
      have hj_a'_inj : Function.Injective j_a' :=
        (ModuleCat.mono_iff_injective _).mp (hι_inf a').mono
      have hker_ja' : LinearMap.ker (j_a' ≫ π).hom = LinearMap.range k_a'.hom := by
        ext y; rw [LinearMap.mem_ker, LinearMap.mem_range]
        change π (j_a' y) = 0 ↔ ∃ z, k_a' z = y
        refine ⟨fun hy ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
        · obtain ⟨z, hz⟩ :=
            hker_π.symm ▸ (LinearMap.mem_ker.mpr hy : j_a' y ∈ LinearMap.ker π.hom)
          exact ⟨z, hj_a'_inj (by change (k_a' ≫ j_a') z = j_a' y; rw [hkj_a']; exact hz)⟩
        · rw [← hz]; change (k_a' ≫ j_a' ≫ π) z = 0; rw [← Category.assoc, hkj_a', hzero_env]; rfl
      let q_a : F.obj a →ₗ[R] sub α := (j_a ≫ π).hom.codRestrict (sub α) fun x ↦ by
        rw [hsub_lt α hα]; exact ⟨x, rfl⟩
      let q_a' : F.obj a' →ₗ[R] sub (Order.succ α) := (j_a' ≫ π).hom.codRestrict _ fun x ↦ by
        rw [hsub_lt _ hsa]; exact ⟨x, rfl⟩
      have hq_a_surj : Function.Surjective q_a := fun ⟨y, hy⟩ ↦ by
        rw [hsub_lt α hα] at hy; obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩
      have hq_a'_surj : Function.Surjective q_a' := fun ⟨y, hy⟩ ↦ by
        rw [hsub_lt _ hsa] at hy; obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩
      have hq_a'_comp : ∀ x : F.obj a,
          q_a' (i_a x) = (sub α).inclusion (hmono (Order.le_succ α)) (q_a x) := fun x ↦
        Subtype.ext (by change (i_a ≫ j_a' ≫ π) x = (j_a ≫ π) x; rw [← Category.assoc, hja])
      constructor
      · dsimp only [E]; rw [h.exactStructure_eq_injectivePure hadm, injectivePure_isInflation_iff]
        refine ⟨(abelian_isInflation_iff _).mpr ((ModuleCat.mono_iff_injective _).mpr
          (Submodule.inclusion_injective (hmono (Order.le_succ α)))), fun Y' hY' f ↦ ?_⟩
        obtain ⟨g_a', hg_a'⟩ := isInflation_extend h hadm hi_a_inf hY'
          (ModuleCat.ofHom (f.hom.comp q_a))
        have hg_ker : LinearMap.ker q_a' ≤ LinearMap.ker g_a'.hom := fun y hy ↦ by
          rw [LinearMap.mem_ker] at hy ⊢
          obtain ⟨z, rfl⟩ := hker_ja' ▸
            (LinearMap.mem_ker.mpr (congrArg Subtype.val hy) : y ∈ LinearMap.ker (j_a' ≫ π).hom)
          have hz : g_a' (i_a (k_a z)) = f (q_a (k_a z)) :=
            congrArg (fun u : ModuleCat.of R (F.obj a) ⟶ Y' ↦ u (k_a z)) hg_a'
          have hka_zero : q_a (k_a z) = 0 := Subtype.ext
            (by change (k_a ≫ j_a ≫ π) z = 0; rw [← Category.assoc, hkj_a, hzero_env]; rfl)
          change g_a' (k_a' z) = 0; rw [← hka]; change g_a' (i_a (k_a z)) = 0
          rw [hz, hka_zero, map_zero]
        let e_q := q_a'.quotKerEquivOfSurjective hq_a'_surj
        let g : sub (Order.succ α) →ₗ[R] Y' :=
          ((LinearMap.ker q_a').liftQ g_a'.hom hg_ker).comp e_q.symm.toLinearMap
        refine ⟨ModuleCat.ofHom g, ?_⟩
        ext ⟨y, hy⟩; obtain ⟨x, hx⟩ := hq_a_surj ⟨y, hy⟩; rw [← hx]
        change g ((sub α).inclusion (hmono (Order.le_succ α)) (q_a x)) = f (q_a x)
        rw [← hq_a'_comp x]
        change (LinearMap.ker q_a').liftQ g_a'.hom hg_ker
          (e_q.symm (e_q ((LinearMap.ker q_a').mkQ (i_a x)))) = f (q_a x)
        rw [e_q.symm_apply_apply, Submodule.mkQ_apply, Submodule.liftQ_apply]
        exact congrArg (fun u : ModuleCat.of R (F.obj a) ⟶ Y' ↦ u x) hg_a'
      · obtain ⟨inP, hsq⟩ := stepSucc_isPushout P_S Z a (not_isMax a)
        let eP : F.obj (Order.succ a) ≅ F.obj a' := eqToIso (congrArg F.obj ha'.symm)
        have hsq' : IsPushout (stepSigmaSC P_S (F.obj a)).f (stepEval P_S (F.obj a))
            (inP ≫ eP.hom) i_a :=
          IsPushout.of_iso hsq (Iso.refl _) (Iso.refl _) (Iso.refl _) eP
            (by dsimp only [F, Φ]; simp) (by dsimp only [F, Φ]; simp) (by dsimp only [F, Φ]; simp)
            (by dsimp only [F, Φ, eP, i_a]; rw [Iso.refl_hom, Category.id_comp]
                exact functor_map_homOfLE_comp_eqToIso F (Order.le_succ a) ha' _)
        let step_sc : ShortComplex (ModuleCat.{v} R) :=
          ShortComplex.mk i_a (cobaseChangeπ _ hsq') (inr_cobaseChangeπ _ hsq')
        have step_conf : E.Conflation step_sc := by
          dsimp only [step_sc]; rw [← cobaseChange_def (stepSigmaSC P_S (F.obj a)) hsq']
          exact E.conflation_cobaseChange (stepSigmaSC_conflation h hadm P_S _) hsq'
        have hSS_step : step_sc.ShortExact :=
          (abelian_conflation step_sc).mp (le_iff_conflation.mp hle_ab step_sc step_conf)
        let A₀ := (sub α).comap (sub (Order.succ α)).subtype
        let ψ : F.obj a' →ₗ[R] (sub (Order.succ α) ⧸ A₀) := A₀.mkQ.comp q_a'
        have hker_ψ : LinearMap.ker ψ = LinearMap.ker step_sc.g.hom := by
          rw [← hSS_step.exact.moduleCat_range_eq_ker]; ext y
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
          change (j_a' ≫ π) y ∈ sub α ↔ ∃ x, i_a x = y
          rw [hsub_lt α hα]; refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
          · have hdiff : j_a' (y - i_a x) ∈ LinearMap.ker π.hom := by
              rw [LinearMap.mem_ker]; change π (j_a' (y - i_a x)) = 0; rw [map_sub, map_sub]
              change (j_a' ≫ π) y - (i_a ≫ j_a' ≫ π) x = 0
              rw [← Category.assoc, hja, (hx : (j_a ≫ π) x = (j_a' ≫ π) y), sub_self]
            obtain ⟨z, hz⟩ := hker_π.symm ▸ hdiff
            have hyi : y - i_a x = k_a' z :=
              hj_a'_inj (by change j_a' (y - i_a x) = (k_a' ≫ j_a') z; rw [hkj_a']; exact hz.symm)
            refine ⟨x + k_a z, ?_⟩
            rw [map_add]; change i_a x + (k_a ≫ i_a) z = y; rw [hka, ← hyi]; abel
          · rw [← hx]; change (j_a ≫ π) x = (i_a ≫ j_a' ≫ π) x; rw [← Category.assoc, hja]
        let eψ := ψ.quotKerEquivOfSurjective ((Submodule.mkQ_surjective A₀).comp hq_a'_surj)
        let ep := step_sc.g.hom.quotKerEquivOfSurjective hSS_step.moduleCat_surjective_g
        let eker := Submodule.Quotient.equiv _ _ (LinearEquiv.refl R _) (by simpa using hker_ψ)
        refine ⟨(P_S.K ⟶ F.obj a), ⟨(eψ.symm ≪≫ₗ eker ≪≫ₗ ep).toModuleIso⟩⟩
    refine ⟨⟨κ.ord, sub, hmono, ?_, hsub_ge κ.ord (lt_irrefl κ.ord), ?_,
        fun α hα ↦ (stepData α hα).1, fun α hα ↦ (stepData α hα).2⟩⟩
    · rw [hsub_lt 0 hκ_lim.bot_lt, eq_bot_iff]; rintro _ ⟨x, rfl⟩
      have h0 : idx 0 ≤ ⊥ := ((hidx_lt hκ_lim.bot_lt).trans he0).le
      have hc0 : ι ⊥ = i_bot.hom ≫ i_env := by
        rw [hi_env_eq, ← Category.assoc, i_bot.hom_inv_id, Category.id_comp]
      have hbot_π : ι (idx 0) ≫ π = 0 := by
        rw [← hι_w h0, Category.assoc, hc0, Category.assoc, hzero_env, comp_zero, comp_zero]
      change (ι (idx 0) ≫ π) x = 0; rw [hbot_π]; rfl
    · intro μ hμ; refine le_antisymm ?_ (iSup_le fun β ↦ hmono β.2.le)
      by_cases hμ_lt : μ < κ.ord
      · rw [hsub_lt μ hμ_lt]; rintro _ ⟨x, rfl⟩
        let m : J := idx μ
        have hm_lim : Order.IsSuccLimit m := by
          dsimp only [m]; rw [hidx_lt hμ_lt]; exact isSuccLimit_toType hμ hμ_lt
        have hcoc_m := F.isColimitOfIsWellOrderContinuous m hm_lim
        have : IsFiltered (Set.Iio m) := isFiltered_Iio_of_isSuccLimit hm_lim
        obtain ⟨j, w, hw⟩ := filtered_jointly_surjective hcoc_m x
        let β : Ordinal.{v} := (e.symm j.1).1
        have hβμ : β < μ := by
          have hj_lt : j.1 < e ⟨μ, hμ_lt⟩ := (hidx_lt hμ_lt) ▸ j.2
          have hlt := e.symm.lt_iff_lt.mpr hj_lt
          dsimp only [β]; rwa [e.symm_apply_apply] at hlt
        have hβκ : β < κ.ord := hβμ.trans hμ_lt
        have hj_eq : j.1 = idx β := (hidx_lt hβκ).symm ▸ (e.apply_symm_apply j.1).symm
        refine Submodule.mem_iSup_of_mem ⟨β, hβμ⟩ ?_; rw [hsub_lt β hβκ]
        refine ⟨F.map (homOfLE hj_eq.le) w, ?_⟩
        rw [← hw]; change (F.map (homOfLE hj_eq.le) ≫ ι (idx β) ≫ π) w =
          (F.map (homOfLE j.2.le) ≫ ι m ≫ π) w
        rw [← Category.assoc, ← Category.assoc, hι_w hj_eq.le, hι_w j.2.le]
      · rw [hsub_ge μ hμ_lt]; intro y _; obtain ⟨x, rfl⟩ := hπ_surj y
        obtain ⟨j, w, hw⟩ := filtered_jointly_surjective hc x
        let β : Ordinal.{v} := (e.symm j).1
        have hβκ : β < κ.ord := (e.symm j).2
        have hj_eq : j = idx β := (hidx_lt hβκ).symm ▸ (e.apply_symm_apply j).symm
        refine Submodule.mem_iSup_of_mem ⟨β, hβκ.trans_le (le_of_not_gt hμ_lt)⟩ ?_
        rw [hsub_lt β hβκ]; refine ⟨F.map (homOfLE hj_eq.le) w, ?_⟩
        change π ((F.map (homOfLE hj_eq.le) ≫ ι (idx β)) w) = π x
        rw [hι_w hj_eq.le]; exact congrArg π hw
  have hL_left :
      leftExtOneOrthogonal E (rightExtOneOrthogonal E (ObjectProperty.singleton S)) L := by
    rw [leftExtOneOrthogonal_iff]; intro N hN
    refine isBalancedPair_eklof_isExtOneOrthogonal h hadm 𝒢₀ hL_fil ?_
    rintro Q ⟨I, ⟨iso⟩⟩
    have hinj := h.enoughInjectives_exactStructure hadm
    rw [isExtOneOrthogonal_of_iso_left E iso, isExtOneOrthogonal_iff_relExt_one_eq_zero E hinj]
    intro ξ; rw [RelExt.relExt_coproduct_eq_zero_iff hinj]; intro j
    exact (isExtOneOrthogonal_iff_relExt_one_eq_zero E hinj S N).mp
      (hN ((ObjectProperty.singleton_iff S S).mpr rfl)) _
  exact (hasSpecialPreenvelope_iff E _ _ Z).mpr ⟨S_env, hS_env, rfl, hMtop_right, hL_left⟩

end SpecialPreenvelope

/-! ### Concrete witnesses in `ModuleCat.{0} ℤ` -/

section IntModWitnesses

/-- The cyclic module `ℤ/4ℤ` is a two-step transfinite extension of `ℤ/2ℤ` with respect to
the canonical balanced exact structure on `ModuleCat.{0} ℤ`. -/
theorem isTransfiniteExtension_zmodFour_of_zmodTwo :
    IsTransfiniteExtension
      (CategoryTheory.Abelian.isBalancedPair_isProjective_isInjective_intMod).exactStructure
      (ObjectProperty.isoClosure (ObjectProperty.singleton (ModuleCat.of ℤ (ZMod 2))))
      (ModuleCat.of ℤ (ZMod 4)) := by
  have hE_ab :
      (CategoryTheory.Abelian.isBalancedPair_isProjective_isInjective_intMod).exactStructure =
        ExactStructure.abelian (ModuleCat.{0} ℤ) :=
    CategoryTheory.Abelian.exactStructure_isProjective_isInjective_eq_abelian
  let π₄₂ : ZMod 4 →ₗ[ℤ] ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toIntLinearMap
  have hπ_nat (n : ℕ) : π₄₂ (n : ZMod 4) = (n : ZMod 2) :=
    map_natCast (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) n
  let S₁ : Submodule ℤ (ZMod 4) := LinearMap.ker π₄₂
  have h2_mem : (2 : ZMod 4) ∈ S₁ := by change π₄₂ ((2 : ℕ) : ZMod 4) = 0; rw [hπ_nat]; decide
  let g₁ : ℤ →+ S₁ := (LinearMap.toSpanSingleton ℤ S₁ ⟨2, h2_mem⟩).toAddMonoidHom
  have hg₁_2 : g₁ (2 : ℕ) = 0 := Subtype.ext (by change (2 : ℤ) • (2 : ZMod 4) = 0; decide)
  let f₁ : ZMod 2 →+ S₁ := ZMod.lift 2 ⟨g₁, hg₁_2⟩
  have hf₁_0 : (f₁ 0 : ZMod 4) = 0 := by simp [f₁]
  have hf₁_1 : (f₁ 1 : ZMod 4) = 2 := by
    change ((ZMod.lift 2 ⟨g₁, hg₁_2⟩ ((1 : ℤ) : ZMod 2) : S₁) : ZMod 4) = 2
    rw [ZMod.lift_coe]; change (1 : ℤ) • (2 : ZMod 4) = 2; decide
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hz4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have hf₁_bij : Function.Bijective f₁.toIntLinearMap := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hval : (f₁ a : ZMod 4) = (f₁ b : ZMod 4) := congrArg Subtype.val hab
      rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;>
        first | rfl | exact absurd (by simpa [hf₁_0, hf₁_1] using hval) (by decide)
    · rcases hz4 x with rfl | rfl | rfl | rfl
      · exact ⟨0, Subtype.ext hf₁_0⟩
      · exfalso; change π₄₂ ((1 : ℕ) : ZMod 4) = 0 at hx; rw [hπ_nat] at hx; revert hx; decide
      · exact ⟨1, Subtype.ext hf₁_1⟩
      · exfalso; change π₄₂ ((3 : ℕ) : ZMod 4) = 0 at hx; rw [hπ_nat] at hx; revert hx; decide
  have hsurj : Function.Surjective π₄₂ := fun y ↦ by
    rcases hz2 y with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by change π₄₂ ((1 : ℕ) : ZMod 4) = 1; rw [hπ_nat]; decide⟩
  classical
  let sub : Ordinal.{0} → Submodule ℤ (ModuleCat.of ℤ (ZMod 4)) := fun α ↦
    if α = 0 then ⊥ else if α = 1 then S₁ else ⊤
  have hmono : Monotone sub := fun α β hαβ ↦ by
    by_cases hα0 : α = 0
    · simp only [sub, hα0, ↓reduceIte, bot_le]
    by_cases hβ0 : β = 0
    · exact absurd (le_zero_iff.mp (hαβ.trans_eq hβ0)) hα0
    by_cases hβ1 : β = 1
    · by_cases hα1 : α = 1
      · simp only [sub, hα1, hβ1, ↓reduceIte, le_rfl]
      · have h1α : (1 : Ordinal.{0}) < α :=
          lt_of_le_of_ne (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hα0)) (Ne.symm hα1)
        exact absurd (h1α.trans_le hαβ) (by rw [hβ1]; exact lt_irrefl _)
    · simp only [sub, hα0, hβ0, hβ1, ↓reduceIte]; split_ifs <;> exact le_top
  refine ⟨⟨2, sub, hmono, by simp [sub], by simp [sub], ?_, ?_, ?_⟩⟩
  · intro μ hμ
    have h2μ : (2 : Ordinal.{0}) < μ := by
      simpa [Order.succ_eq_add_one, one_add_one_eq_two] using
        hμ.succ_lt (Ordinal.one_lt_of_isSuccLimit hμ)
    refine le_antisymm (le_top.trans ?_) (iSup_le fun β ↦ hmono β.2.le)
    exact (show (⊤ : Submodule ℤ _) = sub 2 by simp [sub]).symm ▸
      le_iSup (fun β : {β : Ordinal.{0} // β < μ} ↦ sub β.1) ⟨2, h2μ⟩
  · intro α _; rw [hE_ab, abelian_isInflation_iff]
    exact (ModuleCat.mono_iff_injective _).mpr
      (Submodule.inclusion_injective (hmono (Order.le_succ α)))
  · intro α hα
    have hα_cases : α = 0 ∨ α = 1 := by
      rw [show (2 : Ordinal.{0}) = Order.succ 1 from by
        simp [Order.succ_eq_add_one, one_add_one_eq_two], Order.lt_succ_iff] at hα
      exact (eq_or_lt_of_le hα).symm.imp Order.lt_one_iff.mp id
    rcases hα_cases with rfl | rfl
    · have h1 : sub (Order.succ 0) = S₁ := by simp [sub, Order.succ_eq_add_one]
      let qbot := Submodule.Quotient.equiv ((sub 0).comap (sub (Order.succ 0)).subtype)
        (⊥ : Submodule ℤ S₁) (LinearEquiv.ofEq _ _ h1) (by ext ⟨x, hx⟩; simp [sub])
      let e2 : ZMod 2 ≃ₗ[ℤ] S₁ := LinearEquiv.ofBijective f₁.toIntLinearMap hf₁_bij
      exact ⟨ModuleCat.of ℤ (ZMod 2), (ObjectProperty.singleton_iff _ _).mpr rfl,
        ⟨(qbot ≪≫ₗ Submodule.quotEquivOfEqBot ⊥ rfl).toModuleIso ≪≫ e2.symm.toModuleIso⟩⟩
    · have h2 : sub (Order.succ 1) = ⊤ := by simp [sub, Order.succ_eq_add_one, one_add_one_eq_two]
      let e1 := Submodule.Quotient.equiv ((sub 1).comap (sub (Order.succ 1)).subtype) S₁
        (LinearEquiv.ofEq _ _ h2 ≪≫ₗ Submodule.topEquiv) (by ext x; simp [sub])
      exact ⟨ModuleCat.of ℤ (ZMod 2), (ObjectProperty.singleton_iff _ _).mpr rfl,
        ⟨e1.toModuleIso ≪≫ (π₄₂.quotKerEquivOfSurjective hsurj).toModuleIso⟩⟩

/-- `ℤ/2ℤ` is not left `Ext¹`-orthogonal to `ℤ` in `ModuleCat.{0} ℤ` (witnessing the
non-splitting short exact sequence `0 → ℤ → ℤ → ℤ/2ℤ → 0`). -/
theorem not_isExtOneOrthogonal_zmodTwo_int :
    let E :=
      (CategoryTheory.Abelian.isBalancedPair_isProjective_isInjective_intMod).exactStructure
    ¬ IsExtOneOrthogonal E (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) := by
  intro E
  have hE_ab : E = ExactStructure.abelian (ModuleCat.{0} ℤ) :=
    CategoryTheory.Abelian.exactStructure_isProjective_isInjective_eq_abelian
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  let g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
    ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toIntLinearMap
  let S : ShortComplex (ModuleCat.{0} ℤ) :=
    ShortComplex.mk f g (by ext; change (((2 : ℤ) • (1 : ℤ) : ℤ) : ZMod 2) = 0; decide)
  have hS_short : S.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S (fun x ↦ ?_) (fun a b hab ↦ ?_) (fun y ↦ ?_)
    · change (x : ZMod 2) = 0 ↔ ∃ k : ℤ, (2 : ℤ) • k = x
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [dvd_def, eq_comm]
    · change (2 : ℤ) • a = (2 : ℤ) • b at hab; rw [smul_eq_mul, smul_eq_mul] at hab
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hab
    · rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) y with rfl | rfl <;>
        [exact ⟨0, by simp⟩; exact ⟨1, by change ((1 : ℤ) : ZMod 2) = 1; simp⟩]
  intro hOrtho
  obtain ⟨s, hs⟩ := hOrtho.exists_section (hE_ab ▸ (abelian_conflation S).mpr hS_short)
  have hs0 : (2 : ℤ) * (s (1 : ZMod 2) : ℤ) = 0 := by
    change (2 : ℤ) • s (1 : ZMod 2) = 0
    rw [← map_zsmul, show (2 : ℤ) • (1 : ZMod 2) = 0 from by decide, map_zero]
  have hs_zero : (s (1 : ZMod 2) : ℤ) = 0 :=
    mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by simpa using hs0)
  have h1 : ((s (1 : ZMod 2) : ℤ) : ZMod 2) = (1 : ZMod 2) :=
    congrArg (fun u : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) ↦ u (1 : ZMod 2)) hs
  rw [hs_zero, Int.cast_zero] at h1; exact absurd h1 (by decide)

/-- Every `ℤ`-module `Z` (in particular `ℤ`) admits a special `((ℤ/2ℤ)^{⊥₁})`-preenvelope in
`ModuleCat.{0} ℤ`. -/
theorem exists_specialExtOnePreenvelope_intMod_zmodTwo :
    let E :=
      (CategoryTheory.Abelian.isBalancedPair_isProjective_isInjective_intMod).exactStructure
    HasSpecialPreenvelope E
      (leftExtOneOrthogonal E
        (rightExtOneOrthogonal E (ObjectProperty.singleton (ModuleCat.of ℤ (ZMod 2)))))
      (rightExtOneOrthogonal E (ObjectProperty.singleton (ModuleCat.of ℤ (ZMod 2))))
      (ModuleCat.of ℤ ℤ) :=
  exists_specialExtOnePreenvelope
    CategoryTheory.Abelian.isBalancedPair_isProjective_isInjective_intMod
    CategoryTheory.Abelian.isAdmissible_isProjective_intMod
    (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ)

end IntModWitnesses

end ModuleCat
