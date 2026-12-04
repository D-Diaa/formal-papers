module

public import PaperLib.RingTheory.KrullSchmidt.PowerCancellation
public import PaperLib.RingTheory.LocalRing.Semilocal.Basic

import Mathlib.Data.ZMod.QuotientRing
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Cyclically Presented Modules, Direct Sums, and Annihilator Characterizations

A left module `M` over an associative unital ring `R` is **cyclically presented**
(`PaperLib.Module.IsCyclicallyPresented R M`) if `M ≃ₗ[R] R ⧸ Ideal.span {a}` for some `a : R`,
where `Ideal.span {a}` denotes the cyclic left ideal `R ∙ a`. Building on this fundamental class
of finitely presented cyclic modules, this module
(`PaperLib.RingTheory.LocalRing.Semilocal.CyclicallyPresented`) develops:

1. **Cyclically presented modules, arbitrary direct sums, and direct summands**:
   - `PaperLib.Module.IsCyclicallyPresented`,
     `PaperLib.Module.IsDirectSumOfCyclicallyPresented`, and
     `PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented`, stated in fixed small universes
     alongside universe-polymorphic internal (`of_iSupIndep`), external (`of_directSum`), and
     linear equivalence (`of_linearEquiv`, `_congr`) transport principles.
   - Basic closure properties: cyclic quotients `R ⧸ Ideal.span {a}`, `R` itself (`a = 0`),
     subsingleton modules (`a = 1`), single-element generation and finite generation, free modules,
     binary products, disjoint suprema and internal complements, Nakayama-type vanishing descent
     from finite `R`-modules (`subsingleton_of_forall_finite_smul_eq_top`), Kaplansky's support
     reduction for complemented submodules of direct sums of cyclically presented modules
     (`isSummandOfDirectSumOfCyclicallyPresented_of_isCompl`), and projective modules.
2. **Annihilator quotients, Schanuel--Evans cancellation, and principal ideal rings**:
   - Over a commutative ring `R`, the canonical linear equivalence
     `PaperLib.Ideal.spanSingletonQuotientAnnihilatorEquiv x :
     Ideal.span {x} ≃ₗ[R] R ⧸ (Ideal.span {x}).annihilator`.
   - Bass stable range one for commutative semilocal rings
     (`PaperLib.CommRing.hasStableRangeOne_of_isSemilocalRing`), combining radical-quotient
     Artinianness with Jacobson unit reflection.
   - Via Schanuel's lemma in automorphism form and Evans's cancellation theorem, over any
     commutative ring of Bass stable range one (and hence over any commutative semilocal ring), a
     principal ideal `Ideal.span {x}` is cyclically presented as an `R`-module if and only if its
     annihilator `(Ideal.span {x}).annihilator` is a principal ideal (`PaperLib.CommRing` theorems
     `isCyclicallyPresented_span_singleton_iff_isPrincipal_annihilator_of_hasStableRangeOne` and
     `isCyclicallyPresented_span_singleton_iff_isPrincipal_annihilator`).
   - Over any commutative principal ideal ring (not necessarily a domain), every ideal is
     cyclically presented (`PaperLib.IsPrincipalIdealRing.isCyclicallyPresented_ideal`).
   - Concrete witnesses: `ZMod 6` is cyclically presented over `ℤ`
     (`PaperLib.Int.isCyclicallyPresented_zmod_six`), whereas the non-principal ideal `(2, X)` in
     `ℤ[X]` is not cyclically presented
     (`PaperLib.Polynomial.not_isCyclicallyPresented_span_two_X`).

## Main declarations

* `PaperLib.Module.IsCyclicallyPresented`, `PaperLib.Module.isCyclicallyPresented_def`,
  `PaperLib.Module.isCyclicallyPresented_iff`,
  `PaperLib.Module.IsCyclicallyPresented.of_linearEquiv`,
  `PaperLib.Module.isCyclicallyPresented_congr`,
  `PaperLib.Module.isCyclicallyPresented_quotient_span_singleton`,
  `PaperLib.Module.isCyclicallyPresented_self`,
  `PaperLib.Module.isCyclicallyPresented_of_subsingleton`,
  `PaperLib.Module.IsCyclicallyPresented.exists_span_singleton_eq_top`,
  `PaperLib.Module.IsCyclicallyPresented.fg`, `PaperLib.Module.IsCyclicallyPresented.finite`:
  cyclically presented left modules and basic properties.
* `PaperLib.Module.IsDirectSumOfCyclicallyPresented`,
  `PaperLib.Module.isDirectSumOfCyclicallyPresented_def`,
  `PaperLib.Module.isDirectSumOfCyclicallyPresented_iff`,
  `PaperLib.Module.IsDirectSumOfCyclicallyPresented.of_iSupIndep`,
  `PaperLib.Module.IsDirectSumOfCyclicallyPresented.of_linearEquiv`,
  `PaperLib.Module.isDirectSumOfCyclicallyPresented_congr`,
  `PaperLib.Module.IsDirectSumOfCyclicallyPresented.of_directSum`,
  `PaperLib.Module.isDirectSumOfCyclicallyPresented_iff_exists_directSum_quotient`,
  `PaperLib.Module.IsCyclicallyPresented.isDirectSumOfCyclicallyPresented`,
  `PaperLib.Module.isDirectSumOfCyclicallyPresented_of_subsingleton`,
  `PaperLib.Module.isDirectSumOfCyclicallyPresented_of_free`,
  `PaperLib.Module.IsDirectSumOfCyclicallyPresented.prod`,
  `PaperLib.Module.IsDirectSumOfCyclicallyPresented.sup_of_disjoint`,
  `PaperLib.Module.IsDirectSumOfCyclicallyPresented.of_isCompl`,
  `PaperLib.Module.IsDirectSumOfCyclicallyPresented.subsingleton_of_forall_finite_smul_eq_top`:
  direct sums of cyclically presented modules, closure, and Nakayama descent.
* `PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented`,
  `PaperLib.Module.isSummandOfDirectSumOfCyclicallyPresented_def`,
  `PaperLib.Module.isSummandOfDirectSumOfCyclicallyPresented_iff`,
  `PaperLib.Module.IsDirectSumOfCyclicallyPresented.isSummandOfDirectSumOfCyclicallyPresented`,
  `PaperLib.Module.IsDirectSumOfCyclicallyPresented.`
  `isSummandOfDirectSumOfCyclicallyPresented_of_isCompl`,
  `PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented.of_linearEquiv`,
  `PaperLib.Module.isSummandOfDirectSumOfCyclicallyPresented_congr`,
  `PaperLib.Module.IsCyclicallyPresented.isSummandOfDirectSumOfCyclicallyPresented`,
  `PaperLib.Module.isSummandOfDirectSumOfCyclicallyPresented_of_subsingleton`,
  `PaperLib.Module.isSummandOfDirectSumOfCyclicallyPresented_of_projective`,
  `PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented.prod`: direct summands of direct sums
  of cyclically presented modules and Kaplansky support reduction.
* `PaperLib.Ideal.spanSingletonQuotientAnnihilatorEquiv`,
  `PaperLib.CommRing.hasStableRangeOne_of_isSemilocalRing`,
  `PaperLib.CommRing.isCyclicallyPresented_span_singleton_of_isPrincipal_annihilator`,
  `PaperLib.CommRing.`
  `isCyclicallyPresented_span_singleton_iff_isPrincipal_annihilator_of_hasStableRangeOne`,
  `PaperLib.CommRing.isCyclicallyPresented_span_singleton_iff_isPrincipal_annihilator`,
  `PaperLib.IsPrincipalIdealRing.isCyclicallyPresented_ideal`,
  `PaperLib.IsPrincipalIdealRing.isDirectSumOfCyclicallyPresented_ideal`,
  `PaperLib.Int.isCyclicallyPresented_zmod_six`,
  `PaperLib.Polynomial.not_isCyclicallyPresented_span_two_X`: annihilator characterization of
  cyclically presented principal ideals, PIR consequences, and concrete witnesses.
-/

public section

namespace PaperLib

open scoped DirectSum

universe u v w x

namespace Module

/-! ### 1. Cyclically presented left modules -/

section CyclicallyPresented

private def linearEquivOfSubsingleton {R : Type u} [Semiring R] (M₁ : Type v) (M₂ : Type w)
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [Subsingleton M₁] [Subsingleton M₂] : M₁ ≃ₗ[R] M₂ where
  toFun := 0
  invFun := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := Subsingleton.elim _ _
  map_smul' _ _ := Subsingleton.elim _ _

/-- A left `R`-module `M` over an associative unital ring `R` is **cyclically presented** if it is
`R`-linearly isomorphic to `R ⧸ Ideal.span {a}` for some `a : R`, where `Ideal.span {a}` is the
principal left ideal `R ∙ a`. -/
def IsCyclicallyPresented (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    Prop :=
  ∃ a : R, Nonempty (M ≃ₗ[R] R ⧸ Ideal.span {a})

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Definitional characterization of `PaperLib.Module.IsCyclicallyPresented`. -/
theorem isCyclicallyPresented_def :
    IsCyclicallyPresented R M ↔ ∃ a : R, Nonempty (M ≃ₗ[R] R ⧸ Ideal.span {a}) := by
  rfl

/-- Unfolding equivalence for `PaperLib.Module.IsCyclicallyPresented`. -/
@[grind =]
theorem isCyclicallyPresented_iff :
    IsCyclicallyPresented R M ↔ ∃ a : R, Nonempty (M ≃ₗ[R] R ⧸ Ideal.span {a}) := by
  rfl

/-- Cyclic presentation transfers along any `R`-linear equivalence `M ≃ₗ[R] N`. -/
theorem IsCyclicallyPresented.of_linearEquiv {N : Type w} [AddCommGroup N] [Module R N]
    (h : IsCyclicallyPresented R M) (e : M ≃ₗ[R] N) : IsCyclicallyPresented R N := by
  obtain ⟨a, ⟨eM⟩⟩ := h
  exact ⟨a, ⟨e.symm.trans eM⟩⟩

/-- `R`-linearly isomorphic modules simultaneously satisfy or fail
`PaperLib.Module.IsCyclicallyPresented`. -/
theorem isCyclicallyPresented_congr {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : IsCyclicallyPresented R M ↔ IsCyclicallyPresented R N :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

/-- Every quotient `R ⧸ Ideal.span {a}` by a principal left ideal is cyclically presented. -/
theorem isCyclicallyPresented_quotient_span_singleton (a : R) :
    IsCyclicallyPresented R (R ⧸ Ideal.span {a}) :=
  ⟨a, ⟨LinearEquiv.refl R _⟩⟩

/-- A ring `R` is cyclically presented as a left module over itself
(`R ≃ₗ[R] R ⧸ Ideal.span {0}`). -/
theorem isCyclicallyPresented_self : IsCyclicallyPresented R R :=
  ⟨0, ⟨(Submodule.quotEquivOfEqBot (Ideal.span {(0 : R)}) Ideal.span_singleton_zero).symm⟩⟩

/-- Every subsingleton `R`-module is cyclically presented (`M ≃ₗ[R] R ⧸ Ideal.span {1}`). -/
theorem isCyclicallyPresented_of_subsingleton [Subsingleton M] : IsCyclicallyPresented R M :=
  have : Subsingleton (R ⧸ Ideal.span {(1 : R)}) :=
    Submodule.Quotient.subsingleton_iff.mpr Ideal.span_singleton_one
  ⟨1, ⟨linearEquivOfSubsingleton M (R ⧸ Ideal.span {(1 : R)})⟩⟩

/-- Every cyclically presented `R`-module is cyclic (`∃ m : M, R ∙ m = ⊤`), generated by the
preimage of `1 + Ideal.span {a}`. -/
theorem IsCyclicallyPresented.exists_span_singleton_eq_top (h : IsCyclicallyPresented R M) :
    ∃ m : M, Submodule.span R {m} = ⊤ := by
  obtain ⟨a, ⟨e⟩⟩ := h
  refine ⟨e.symm (Submodule.Quotient.mk (1 : R)), eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective (Ideal.span {a}) (e x)
  refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
  rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, hr, e.symm_apply_apply]

/-- Every cyclically presented `R`-module has finitely generated top submodule. -/
theorem IsCyclicallyPresented.fg (h : IsCyclicallyPresented R M) : (⊤ : Submodule R M).FG := by
  obtain ⟨m, hm⟩ := h.exists_span_singleton_eq_top
  exact ⟨{m}, by simpa using hm⟩

/-- Every cyclically presented `R`-module is a finitely generated `R`-module (`Module.Finite`). -/
theorem IsCyclicallyPresented.finite (h : IsCyclicallyPresented R M) : Module.Finite R M :=
  .of_fg_top h.fg

end CyclicallyPresented

/-! ### 2. Direct sums of cyclically presented modules -/

section DirectSumOfCyclicallyPresented

private noncomputable def directSumSumEquivProd {R : Type u} [Semiring R]
    {ι₁ : Type v} {ι₂ : Type w} [DecidableEq ι₁] [DecidableEq ι₂]
    (N : ι₁ ⊕ ι₂ → Type x) [∀ k, AddCommMonoid (N k)] [∀ k, Module R (N k)] :
    (⨁ k : ι₁ ⊕ ι₂, N k) ≃ₗ[R] (⨁ i : ι₁, N (.inl i)) × (⨁ j : ι₂, N (.inr j)) :=
  LinearEquiv.ofLinearMap
    (DirectSum.toModule R (ι₁ ⊕ ι₂) _ fun
      | .inl i => (LinearMap.inl R _ _).comp (DirectSum.lof R ι₁ (fun i ↦ N (.inl i)) i)
      | .inr j => (LinearMap.inr R _ _).comp (DirectSum.lof R ι₂ (fun j ↦ N (.inr j)) j))
    ((DirectSum.toModule R ι₁ _ fun i ↦ DirectSum.lof R (ι₁ ⊕ ι₂) N (.inl i)).coprod
      (DirectSum.toModule R ι₂ _ fun j ↦ DirectSum.lof R (ι₁ ⊕ ι₂) N (.inr j)))
    (by ext <;> simp)
    (by
      apply DirectSum.linearMap_ext
      rintro (i | j) <;> ext x <;> simp)

/-- A left `R`-module `M : Type v` is a **direct sum of cyclically presented modules** if `M`
admits an internal direct-sum decomposition `⨆ i, P i = ⊤` (`iSupIndep P`) indexed by `ι : Type v`
in which every summand `P i` is cyclically presented over `R`. -/
def IsDirectSumOfCyclicallyPresented (R : Type u) (M : Type v) [Ring R] [AddCommGroup M]
    [Module R M] : Prop :=
  ∃ (ι : Type v) (P : ι → Submodule R M),
    iSupIndep P ∧ ⨆ i, P i = ⊤ ∧ ∀ i, IsCyclicallyPresented R (P i)

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Definitional characterization of `PaperLib.Module.IsDirectSumOfCyclicallyPresented`. -/
theorem isDirectSumOfCyclicallyPresented_def :
    IsDirectSumOfCyclicallyPresented R M ↔
      ∃ (ι : Type v) (P : ι → Submodule R M),
        iSupIndep P ∧ ⨆ i, P i = ⊤ ∧ ∀ i, IsCyclicallyPresented R (P i) := by
  rfl

/-- Unfolding equivalence for `PaperLib.Module.IsDirectSumOfCyclicallyPresented`. -/
@[grind =]
theorem isDirectSumOfCyclicallyPresented_iff :
    IsDirectSumOfCyclicallyPresented R M ↔
      ∃ (ι : Type v) (P : ι → Submodule R M),
        iSupIndep P ∧ ⨆ i, P i = ⊤ ∧ ∀ i, IsCyclicallyPresented R (P i) := by
  rfl

/-- Universe-polymorphic internal direct-sum constructor: if `P : ι → Submodule R M` (indexed by
`ι : Type w` in any universe) is independent, spans `M`, and consists of cyclically presented
submodules, then `M` satisfies `PaperLib.Module.IsDirectSumOfCyclicallyPresented R M` (reindexed
over the range of `P` in `Type v`). -/
theorem IsDirectSumOfCyclicallyPresented.of_iSupIndep {ι : Type w} {P : ι → Submodule R M}
    (hind : iSupIndep P) (hsup : ⨆ i, P i = ⊤) (hcp : ∀ i, IsCyclicallyPresented R (P i)) :
    IsDirectSumOfCyclicallyPresented R M := by
  refine ⟨Set.range P, Subtype.val, fun q ↦ ?_, ?_, fun q ↦ ?_⟩
  · obtain ⟨i, hi⟩ := q.2
    rw [show (q : Submodule R M) = P i from hi.symm]
    refine (hind i).mono_right (iSup₂_le fun q' hq' ↦ ?_)
    obtain ⟨j, hj⟩ := q'.2
    have hji : j ≠ i := fun h ↦ hq' (Subtype.ext (hj.symm.trans (h ▸ hi)))
    exact hj ▸ le_iSup₂_of_le j hji le_rfl
  · exact eq_top_iff.mpr (hsup ▸ iSup_le fun i ↦
      le_iSup (fun q : Set.range P ↦ (q : Submodule R M)) ⟨P i, i, rfl⟩)
  · obtain ⟨i, hi⟩ := q.2
    exact hi ▸ hcp i

/-- `IsDirectSumOfCyclicallyPresented` transfers along any `R`-linear equivalence `M ≃ₗ[R] N`. -/
theorem IsDirectSumOfCyclicallyPresented.of_linearEquiv {N : Type w} [AddCommGroup N] [Module R N]
    (h : IsDirectSumOfCyclicallyPresented R M) (e : M ≃ₗ[R] N) :
    IsDirectSumOfCyclicallyPresented R N := by
  obtain ⟨ι, P, hind, hsup, hcp⟩ := h
  refine .of_iSupIndep (P := fun i ↦ (P i).map (e : M →ₗ[R] N))
    (LinearMap.iSupIndep_map (e : M →ₗ[R] N) e.injective hind) ?_ fun i ↦
      (hcp i).of_linearEquiv (Submodule.equivMapOfInjective (e : M →ₗ[R] N) e.injective (P i))
  rw [← Submodule.map_iSup, hsup, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

/-- `R`-linearly isomorphic modules simultaneously satisfy or fail
`PaperLib.Module.IsDirectSumOfCyclicallyPresented`. -/
theorem isDirectSumOfCyclicallyPresented_congr {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    IsDirectSumOfCyclicallyPresented R M ↔ IsDirectSumOfCyclicallyPresented R N :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

/-- Universe-polymorphic external direct-sum constructor: if `M ≃ₗ[R] ⨁ i : ι, N i` (with
`ι : Type w` and `N : ι → Type x` in arbitrary universes) and every `N i` is cyclically presented,
then `M` satisfies `PaperLib.Module.IsDirectSumOfCyclicallyPresented R M`. -/
theorem IsDirectSumOfCyclicallyPresented.of_directSum {ι : Type w} {N : ι → Type x}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (e : M ≃ₗ[R] ⨁ i, N i)
    (hcp : ∀ i, IsCyclicallyPresented R (N i)) :
    IsDirectSumOfCyclicallyPresented R M := by
  obtain ⟨P, hind, hsup, hPe⟩ := TauCeti.exists_iSupIndep_linearEquiv_of_directSum e
  exact .of_iSupIndep hind hsup fun i ↦ (hcp i).of_linearEquiv (hPe i).some

/-- External direct-sum characterization: `M : Type v` is a direct sum of cyclically presented
`R`-modules if and only if `M ≃ₗ[R] ⨁ i : ι, R ⧸ Ideal.span {a i}` for some `ι : Type v` and
`a : ι → R`. -/
theorem isDirectSumOfCyclicallyPresented_iff_exists_directSum_quotient :
    IsDirectSumOfCyclicallyPresented R M ↔
      ∃ (ι : Type v) (a : ι → R), Nonempty (M ≃ₗ[R] ⨁ i : ι, R ⧸ Ideal.span {a i}) := by
  refine ⟨fun ⟨ι, P, hind, hsup, hcp⟩ ↦ ?_, fun ⟨ι, a, ⟨e⟩⟩ ↦
    .of_directSum e fun i ↦ isCyclicallyPresented_quotient_span_singleton (a i)⟩
  classical
  have hint : DirectSum.IsInternal P :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top P).mpr ⟨hind, hsup⟩
  choose a ha using hcp
  exact ⟨ι, a, ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hint).symm.trans
    (DirectSum.congrLinearEquiv fun i ↦ (ha i).some)⟩⟩

/-- Every cyclically presented `R`-module is a direct sum of cyclically presented `R`-modules. -/
theorem IsCyclicallyPresented.isDirectSumOfCyclicallyPresented (h : IsCyclicallyPresented R M) :
    IsDirectSumOfCyclicallyPresented R M := by
  refine .of_iSupIndep (ι := PUnit.{1}) (P := fun _ ↦ ⊤) (fun i ↦ ?_) ciSup_const
    fun _ ↦ h.of_linearEquiv Submodule.topEquiv.symm
  convert disjoint_bot_right
  exact eq_bot_iff.mpr (iSup₂_le fun j hj ↦ (hj (Subsingleton.elim j i)).elim)

/-- Every subsingleton `R`-module is a direct sum of cyclically presented `R`-modules. -/
theorem isDirectSumOfCyclicallyPresented_of_subsingleton [Subsingleton M] :
    IsDirectSumOfCyclicallyPresented R M :=
  isCyclicallyPresented_of_subsingleton.isDirectSumOfCyclicallyPresented

/-- Every free left `R`-module is a direct sum of cyclically presented `R`-modules (copies of
`R`). -/
theorem isDirectSumOfCyclicallyPresented_of_free [_root_.Module.Free R M] :
    IsDirectSumOfCyclicallyPresented R M := by
  let b := _root_.Module.Free.chooseBasis R M
  exact .of_directSum (b.repr.trans (finsuppLEquivDirectSum R R _))
    fun _ ↦ isCyclicallyPresented_self

/-- Binary products of direct sums of cyclically presented modules are direct sums of cyclically
presented modules. -/
theorem IsDirectSumOfCyclicallyPresented.prod {N : Type w} [AddCommGroup N] [Module R N]
    (hM : IsDirectSumOfCyclicallyPresented R M) (hN : IsDirectSumOfCyclicallyPresented R N) :
    IsDirectSumOfCyclicallyPresented R (M × N) := by
  classical
  obtain ⟨ι₁, a₁, ⟨e₁⟩⟩ := isDirectSumOfCyclicallyPresented_iff_exists_directSum_quotient.mp hM
  obtain ⟨ι₂, a₂, ⟨e₂⟩⟩ := isDirectSumOfCyclicallyPresented_iff_exists_directSum_quotient.mp hN
  let Q : ι₁ ⊕ ι₂ → Type u := fun k ↦ R ⧸ Ideal.span {Sum.elim a₁ a₂ k}
  exact .of_directSum ((e₁.prodCongr e₂).trans (directSumSumEquivProd Q).symm)
    fun k ↦ isCyclicallyPresented_quotient_span_singleton (Sum.elim a₁ a₂ k)

/-- If `P` and `Q` are disjoint submodules of `M` that are each direct sums of cyclically presented
modules, then their supremum `P ⊔ Q` is a direct sum of cyclically presented modules. -/
theorem IsDirectSumOfCyclicallyPresented.sup_of_disjoint {P Q : Submodule R M}
    (hPQ : Disjoint P Q) (hP : IsDirectSumOfCyclicallyPresented R P)
    (hQ : IsDirectSumOfCyclicallyPresented R Q) :
    IsDirectSumOfCyclicallyPresented R ↥(P ⊔ Q) := by
  have hinj : Function.Injective (P.subtype.coprod Q.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range] <;> simp [hPQ]
  let e : (P × Q) ≃ₗ[R] ↥(P ⊔ Q) := (LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _
      (by rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]))
  exact (hP.prod hQ).of_linearEquiv e

/-- If `P` and `Q` are complementary submodules of `M` (`IsCompl P Q`) that are each direct sums of
cyclically presented modules, then `M` is a direct sum of cyclically presented modules. -/
theorem IsDirectSumOfCyclicallyPresented.of_isCompl {P Q : Submodule R M}
    (hPQ : IsCompl P Q) (hP : IsDirectSumOfCyclicallyPresented R P)
    (hQ : IsDirectSumOfCyclicallyPresented R Q) :
    IsDirectSumOfCyclicallyPresented R M :=
  (hP.prod hQ).of_linearEquiv (Submodule.prodEquivOfIsCompl P Q hPQ)

/-- **Nakayama vanishing descent for direct sums of cyclically presented modules**: if `M` is a
direct sum of cyclically presented `R`-modules, `I • (⊤ : Submodule R M) = ⊤` for a left ideal
`I : Ideal R`, and every finitely generated `R`-module `N : Type u` satisfying
`I • (⊤ : Submodule R N) = ⊤` is trivial, then `M` is trivial. -/
theorem IsDirectSumOfCyclicallyPresented.subsingleton_of_forall_finite_smul_eq_top
    {I : Ideal R} (hM : IsDirectSumOfCyclicallyPresented R M)
    (hI : I • (⊤ : Submodule R M) = ⊤)
    (hfin : ∀ (N : Type u) [AddCommGroup N] [Module R N] [_root_.Module.Finite R N],
      I • (⊤ : Submodule R N) = ⊤ → Subsingleton N) :
    Subsingleton M := by
  classical
  obtain ⟨ι, a, ⟨e⟩⟩ := isDirectSumOfCyclicallyPresented_iff_exists_directSum_quotient.mp hM
  let Q : ι → Type u := fun i ↦ R ⧸ Ideal.span {a i}
  have hsub : ∀ i : ι, Subsingleton (Q i) := fun i ↦ by
    have : _root_.Module.Finite R (Q i) :=
      (isCyclicallyPresented_quotient_span_singleton (a i)).finite
    let π : M →ₗ[R] Q i := (DirectSum.component R ι Q i).comp e.toLinearMap
    have hπ : Function.Surjective π := fun q ↦
      ⟨e.symm (DirectSum.lof R ι Q i q), by simp [π]⟩
    have hQi : I • (⊤ : Submodule R (Q i)) = ⊤ := by
      have hmap := congrArg (Submodule.map π) hI
      rwa [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hπ] at hmap
    exact hfin (Q i) hQi
  have : Subsingleton (⨁ i : ι, Q i) :=
    ⟨fun x y ↦ DFinsupp.ext fun i ↦ Subsingleton.elim (x i) (y i)⟩
  exact e.toEquiv.subsingleton

end DirectSumOfCyclicallyPresented

/-! ### 3. Direct summands of direct sums of cyclically presented modules -/

section SummandOfDirectSum

/-- A left `R`-module `M : Type v` over `R : Type u` is a **direct summand of a direct sum of
cyclically presented modules** if there exists an `R`-module `K : Type (max u v)` such that
`M × K` is a direct sum of cyclically presented `R`-modules. -/
def IsSummandOfDirectSumOfCyclicallyPresented (R : Type u) (M : Type v) [Ring R] [AddCommGroup M]
    [Module R M] : Prop :=
  ∃ (K : Type (max u v)) (_ : AddCommGroup K) (_ : Module R K),
    IsDirectSumOfCyclicallyPresented R (M × K)

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Definitional characterization of
`PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented`. -/
theorem isSummandOfDirectSumOfCyclicallyPresented_def :
    IsSummandOfDirectSumOfCyclicallyPresented R M ↔
      ∃ (K : Type (max u v)) (_ : AddCommGroup K) (_ : Module R K),
        IsDirectSumOfCyclicallyPresented R (M × K) := by
  rfl

/-- Unfolding equivalence for `PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented`. -/
@[grind =]
theorem isSummandOfDirectSumOfCyclicallyPresented_iff :
    IsSummandOfDirectSumOfCyclicallyPresented R M ↔
      ∃ (K : Type (max u v)) (_ : AddCommGroup K) (_ : Module R K),
        IsDirectSumOfCyclicallyPresented R (M × K) := by
  rfl

/-- Every direct sum of cyclically presented `R`-modules is a summand of a direct sum of cyclically
presented `R`-modules (with trivial complement `PUnit`). -/
theorem IsDirectSumOfCyclicallyPresented.isSummandOfDirectSumOfCyclicallyPresented
    (h : IsDirectSumOfCyclicallyPresented R M) :
    IsSummandOfDirectSumOfCyclicallyPresented R M :=
  ⟨PUnit.{max u v + 1}, inferInstance, inferInstance,
    h.of_linearEquiv (LinearEquiv.prodUnique (R := R) (M := M) (M₂ := PUnit.{max u v + 1})).symm⟩

private theorem exists_prod_linearEquiv_of_leftInverse {Y : Type (max u v)} [AddCommGroup Y]
    [Module R Y] (f : M →ₗ[R] Y) (g : Y →ₗ[R] M) (hgf : Function.LeftInverse g f) :
    ∃ (K : Type (max u v)) (_ : AddCommGroup K) (_ : Module R K), Nonempty ((M × K) ≃ₗ[R] Y) := by
  let proj : Y →ₗ[R] LinearMap.range f := f.rangeRestrict ∘ₗ g
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker proj) :=
    LinearMap.isCompl_of_proj fun ⟨_, m, rfl⟩ ↦
      Subtype.ext (by simpa [proj] using congrArg f (hgf m))
  exact ⟨↥(LinearMap.ker proj), inferInstance, inferInstance,
    ⟨((LinearEquiv.ofInjective f hgf.injective).prodCongr (LinearEquiv.refl R _)).trans
      (Submodule.prodEquivOfIsCompl _ _ hcompl)⟩⟩

/-- **Kaplansky support reduction for complemented submodules**: if `X : Type w` (in any universe
`w`) is a direct sum of cyclically presented `R`-modules, `P` and `Q` are complementary submodules
of `X` (`IsCompl P Q`), and `M ≃ₗ[R] P`, then `M` satisfies
`PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented R M` (with a complement in
`Type (max u v)` obtained by restricting `X` to the coordinates in the union of the supports of
elements of `M`). -/
theorem IsDirectSumOfCyclicallyPresented.isSummandOfDirectSumOfCyclicallyPresented_of_isCompl
    {X : Type w} [AddCommGroup X] [Module R X] (hX : IsDirectSumOfCyclicallyPresented R X)
    {P Q : Submodule R X} (hPQ : IsCompl P Q) (e : M ≃ₗ[R] P) :
    IsSummandOfDirectSumOfCyclicallyPresented R M := by
  classical
  obtain ⟨ι, a, ⟨eX⟩⟩ := isDirectSumOfCyclicallyPresented_iff_exists_directSum_quotient.mp hX
  let A : ι → Type u := fun i ↦ R ⧸ Ideal.span {a i}
  let f : M →ₗ[R] ⨁ i : ι, A i := eX.toLinearMap ∘ₗ P.subtype ∘ₗ e.toLinearMap
  let g : (⨁ i : ι, A i) →ₗ[R] M :=
    e.symm.toLinearMap ∘ₗ P.projectionOnto Q hPQ ∘ₗ eX.symm.toLinearMap
  have hgf : ∀ m : M, g (f m) = m := fun m ↦ by simp [f, g]
  let T : Type v := Σ m : M, Fin (Fintype.card ↥(f m).support)
  let ψ : T → ι := fun p ↦ ((Fintype.equivFin ↥(f p.1).support).symm p.2).1
  let κ : Type (max u v) := Quotient (Setoid.ker fun x : ULift.{u} T ↦ ψ x.down)
  let φ : κ → ι := Quotient.lift (fun x : ULift.{u} T ↦ ψ x.down) fun _ _ h ↦ h
  have hφ : Function.Injective φ := fun q₁ q₂ h ↦ by
    induction q₁ using Quotient.inductionOn with | _ x₁ =>
    induction q₂ using Quotient.inductionOn with | _ x₂ =>
    exact Quotient.sound h
  have hsupp : ∀ (m : M) (i : ι), i ∈ (f m).support → ∃ k : κ, φ k = i := fun m i hi ↦
    ⟨⟦ULift.up ⟨m, Fintype.equivFin ↥(f m).support ⟨i, hi⟩⟩⟧, by simp [φ, ψ]⟩
  let j : (⨁ k : κ, A (φ k)) →ₗ[R] ⨁ i : ι, A i :=
    DirectSum.toModule R κ _ fun k ↦ DirectSum.lof R ι A (φ k)
  have hj_comp : ∀ k : κ,
      (DirectSum.component R ι A (φ k)).comp j =
        DirectSum.component R κ (fun k ↦ A (φ k)) k := by
    intro k
    apply DirectSum.linearMap_ext
    intro k'
    refine LinearMap.ext fun x ↦ ?_
    rcases eq_or_ne k' k with rfl | hne
    · simp [j]
    · simp [j, DirectSum.component.of, hne, hφ.ne hne]
  have hj_inj : Function.Injective j := fun y₁ y₂ hy ↦ DFinsupp.ext fun k ↦ by
    have h1 : DirectSum.component R ι A (φ k) (j y₁) = y₁ k := DFunLike.congr_fun (hj_comp k) y₁
    have h2 : DirectSum.component R ι A (φ k) (j y₂) = y₂ k := DFunLike.congr_fun (hj_comp k) y₂
    exact h1.symm.trans ((congrArg (DirectSum.component R ι A (φ k)) hy).trans h2)
  have hf_mem : ∀ m : M, f m ∈ LinearMap.range j := fun m ↦ by
    rw [← DFinsupp.sum_single (f := f m), DFinsupp.sum]
    refine Submodule.sum_mem (LinearMap.range j) fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ := hsupp m i hi
    exact ⟨DirectSum.lof R κ (fun k ↦ A (φ k)) k (f m (φ k)),
      DirectSum.toModule_lof (M := fun k ↦ A (φ k)) R k (f m (φ k))⟩
  let eY : (⨁ k : κ, A (φ k)) ≃ₗ[R] LinearMap.range j := LinearEquiv.ofInjective j hj_inj
  let f' : M →ₗ[R] (⨁ k : κ, A (φ k)) :=
    eY.symm.toLinearMap ∘ₗ f.codRestrict (LinearMap.range j) hf_mem
  let g' : (⨁ k : κ, A (φ k)) →ₗ[R] M := g ∘ₗ j
  have hgf' : Function.LeftInverse g' f' := fun m ↦ by
    have hjf' : j (f' m) = f m := congrArg Subtype.val (eY.apply_symm_apply _)
    simpa [g', hjf'] using hgf m
  obtain ⟨K, _, _, ⟨eSplit⟩⟩ :=
    exists_prod_linearEquiv_of_leftInverse (Y := ⨁ k : κ, A (φ k)) f' g' hgf'
  exact ⟨K, inferInstance, inferInstance,
    .of_directSum eSplit fun k ↦ isCyclicallyPresented_quotient_span_singleton (a (φ k))⟩

/-- `IsSummandOfDirectSumOfCyclicallyPresented` transfers along any `R`-linear equivalence
`M ≃ₗ[R] N` across arbitrary universes. -/
theorem IsSummandOfDirectSumOfCyclicallyPresented.of_linearEquiv {N : Type w} [AddCommGroup N]
    [Module R N] (h : IsSummandOfDirectSumOfCyclicallyPresented R M) (e : M ≃ₗ[R] N) :
    IsSummandOfDirectSumOfCyclicallyPresented R N := by
  obtain ⟨K, _, _, hMK⟩ := h
  exact hMK.isSummandOfDirectSumOfCyclicallyPresented_of_isCompl LinearMap.isCompl_range_inl_inr
    (e.symm.trans (LinearEquiv.ofInjective (LinearMap.inl R M K) LinearMap.inl_injective))

/-- `R`-linearly isomorphic modules simultaneously satisfy or fail
`PaperLib.Module.IsSummandOfDirectSumOfCyclicallyPresented`. -/
theorem isSummandOfDirectSumOfCyclicallyPresented_congr {N : Type w} [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) :
    IsSummandOfDirectSumOfCyclicallyPresented R M ↔
      IsSummandOfDirectSumOfCyclicallyPresented R N :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

/-- Every cyclically presented `R`-module is a direct summand of a direct sum of cyclically
presented `R`-modules. -/
theorem IsCyclicallyPresented.isSummandOfDirectSumOfCyclicallyPresented
    (h : IsCyclicallyPresented R M) : IsSummandOfDirectSumOfCyclicallyPresented R M :=
  h.isDirectSumOfCyclicallyPresented.isSummandOfDirectSumOfCyclicallyPresented

/-- Every subsingleton `R`-module is a direct summand of a direct sum of cyclically presented
`R`-modules. -/
theorem isSummandOfDirectSumOfCyclicallyPresented_of_subsingleton [Subsingleton M] :
    IsSummandOfDirectSumOfCyclicallyPresented R M :=
  isDirectSumOfCyclicallyPresented_of_subsingleton.isSummandOfDirectSumOfCyclicallyPresented

/-- Every projective left `R`-module is a direct summand of a direct sum of cyclically presented
`R`-modules (as a direct summand of a free module). -/
theorem isSummandOfDirectSumOfCyclicallyPresented_of_projective [_root_.Module.Projective R M] :
    IsSummandOfDirectSumOfCyclicallyPresented R M := by
  obtain ⟨s, hs⟩ := _root_.Module.projective_lifting_property
    (Finsupp.linearCombination R (id : M → M)) LinearMap.id
    (Finsupp.linearCombination_surjective R Function.surjective_id)
  have hleft : Function.LeftInverse (Finsupp.linearCombination R (id : M → M)) s := fun m ↦ by
    simpa using DFunLike.congr_fun hs m
  let proj : (M →₀ R) →ₗ[R] LinearMap.range s :=
    s.rangeRestrict ∘ₗ Finsupp.linearCombination R (id : M → M)
  have hcompl : IsCompl (LinearMap.range s) (LinearMap.ker proj) :=
    LinearMap.isCompl_of_proj fun ⟨_, m, rfl⟩ ↦
      Subtype.ext (by simpa [proj] using congrArg s (hleft m))
  exact isDirectSumOfCyclicallyPresented_of_free
    |>.isSummandOfDirectSumOfCyclicallyPresented_of_isCompl hcompl
      (LinearEquiv.ofInjective s hleft.injective)

/-- Binary products of direct summands of direct sums of cyclically presented modules are again
direct summands of direct sums of cyclically presented modules. -/
theorem IsSummandOfDirectSumOfCyclicallyPresented.prod {N : Type w} [AddCommGroup N] [Module R N]
    (hM : IsSummandOfDirectSumOfCyclicallyPresented R M)
    (hN : IsSummandOfDirectSumOfCyclicallyPresented R N) :
    IsSummandOfDirectSumOfCyclicallyPresented R (M × N) := by
  obtain ⟨K₁, _, _, h₁⟩ := hM
  obtain ⟨K₂, _, _, h₂⟩ := hN
  have hprod : IsDirectSumOfCyclicallyPresented R ((M × N) × (K₁ × K₂)) :=
    (h₁.prod h₂).of_linearEquiv (LinearEquiv.prodProdProdComm R M K₁ N K₂)
  exact hprod.isSummandOfDirectSumOfCyclicallyPresented_of_isCompl LinearMap.isCompl_range_inl_inr
    (LinearEquiv.ofInjective (LinearMap.inl R (M × N) (K₁ × K₂)) LinearMap.inl_injective)

end SummandOfDirectSum

end Module

/-! ### 4. Principal ideals, annihilator quotients, and Schanuel--Evans cancellation -/

namespace Ideal

section AnnihilatorEquiv

variable {R : Type u} [CommRing R]

/-- Canonical `R`-linear isomorphism `Ideal.span {x} ≃ₗ[R] R ⧸ (Ideal.span {x}).annihilator` over a
commutative ring `R`, inverse to `r + Ann(R ∙ x) ↦ r * x`. -/
noncomputable def spanSingletonQuotientAnnihilatorEquiv (x : R) :
    _root_.Ideal.span ({x} : Set R) ≃ₗ[R] R ⧸ (_root_.Ideal.span ({x} : Set R)).annihilator :=
  (LinearEquiv.ofBijective
    (Submodule.liftQ (_root_.Ideal.span ({x} : Set R)).annihilator
      ((LinearMap.toSpanSingleton R R x).codRestrict (_root_.Ideal.span ({x} : Set R))
        fun r ↦ _root_.Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩)
      fun r hr ↦ LinearMap.mem_ker.mpr <| Subtype.ext <| by
        simpa using (Submodule.mem_annihilator_span_singleton x r).mp hr)
    ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun q hq ↦ by
      obtain ⟨r, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q
      have hrx : r * x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hq)
      exact _root_.Ideal.mem_bot.mpr <| _root_.Ideal.Quotient.eq_zero_iff_mem.mpr <|
        (Submodule.mem_annihilator_span_singleton x r).mpr (by simpa using hrx)),
      fun ⟨_, hy⟩ ↦ by
        obtain ⟨r, rfl⟩ := _root_.Ideal.mem_span_singleton'.mp hy
        exact ⟨_root_.Ideal.Quotient.mk _ r, rfl⟩⟩).symm

/-- Definitional characterization of the inverse underlying linear map of
`PaperLib.Ideal.spanSingletonQuotientAnnihilatorEquiv x` via `Submodule.liftQ`. -/
theorem spanSingletonQuotientAnnihilatorEquiv_def (x : R) :
    (spanSingletonQuotientAnnihilatorEquiv x).symm.toLinearMap =
      Submodule.liftQ (_root_.Ideal.span ({x} : Set R)).annihilator
        ((LinearMap.toSpanSingleton R R x).codRestrict (_root_.Ideal.span ({x} : Set R))
          fun r ↦ _root_.Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩)
        (fun r hr ↦ LinearMap.mem_ker.mpr <| Subtype.ext <| by
          simpa using (Submodule.mem_annihilator_span_singleton x r).mp hr) := by
  rfl

/-- `(PaperLib.Ideal.spanSingletonQuotientAnnihilatorEquiv x).symm` sends the residue class of `r`
modulo `(Ideal.span {x}).annihilator` to `⟨r * x, _⟩`. -/
@[simp, grind =]
theorem spanSingletonQuotientAnnihilatorEquiv_symm_mk (x r : R) :
    (spanSingletonQuotientAnnihilatorEquiv x).symm
        (_root_.Ideal.Quotient.mk (_root_.Ideal.span ({x} : Set R)).annihilator r) =
      ⟨r * x, _root_.Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩ := by
  rfl

/-- `PaperLib.Ideal.spanSingletonQuotientAnnihilatorEquiv x` sends `⟨r * x, hrx⟩` to the residue
class of `r` modulo `(Ideal.span {x}).annihilator`. -/
@[simp, grind =]
theorem spanSingletonQuotientAnnihilatorEquiv_apply_mk (x r : R)
    (hrx : r * x ∈ _root_.Ideal.span ({x} : Set R)) :
    spanSingletonQuotientAnnihilatorEquiv x ⟨r * x, hrx⟩ =
      _root_.Ideal.Quotient.mk (_root_.Ideal.span ({x} : Set R)).annihilator r :=
  (spanSingletonQuotientAnnihilatorEquiv x).symm.injective (by simp)

/-- `PaperLib.Ideal.spanSingletonQuotientAnnihilatorEquiv x` sends the generator `⟨x, _⟩` to
`1`. -/
@[simp, grind =]
theorem spanSingletonQuotientAnnihilatorEquiv_apply_self (x : R) :
    spanSingletonQuotientAnnihilatorEquiv x ⟨x, _root_.Ideal.mem_span_singleton_self x⟩ = 1 :=
  (spanSingletonQuotientAnnihilatorEquiv x).symm.injective <| by
    rw [LinearEquiv.symm_apply_apply, ← map_one (_root_.Ideal.Quotient.mk _),
      spanSingletonQuotientAnnihilatorEquiv_symm_mk]
    ext
    simp

end AnnihilatorEquiv

end Ideal

namespace CommRing

section AnnihilatorCharacterization

variable {R : Type u} [CommRing R]

/-- Every commutative semilocal ring has Bass stable range one: its radical quotient
`R ⧸ Ring.jacobson R` is a commutative Artinian ring (hence has Bass stable range one), and Bass
stable range one lifts across `Ring.jacobson R`. -/
instance (priority := 100) hasStableRangeOne_of_isSemilocalRing [IsSemilocalRing R] :
    Ring.HasStableRangeOne R := by
  have : IsArtinianRing (R ⧸ Ring.jacobson R) :=
    isSemilocalRing_iff_isArtinianRing_quotient_jacobson.mp ‹_›
  exact Ring.hasStableRangeOne_quotient_jacobson_iff.mp inferInstance

/-- Over any commutative ring `R`, if `(Ideal.span {x}).annihilator` is a principal ideal, then the
principal ideal `Ideal.span {x}` is cyclically presented as an `R`-module. -/
theorem isCyclicallyPresented_span_singleton_of_isPrincipal_annihilator {x : R}
    (h : (_root_.Ideal.span ({x} : Set R)).annihilator.IsPrincipal) :
    Module.IsCyclicallyPresented R (_root_.Ideal.span ({x} : Set R)) := by
  obtain ⟨a, ha⟩ := h.principal
  exact ⟨a, ⟨(Ideal.spanSingletonQuotientAnnihilatorEquiv x).trans
    (Submodule.quotEquivOfEq _ _ ha)⟩⟩

private lemma isPrincipal_of_linearEquiv_span_singleton {I : _root_.Ideal R} {a : R}
    (e : I ≃ₗ[R] _root_.Ideal.span ({a} : Set R)) : I.IsPrincipal := by
  let g : I := e.symm ⟨a, _root_.Ideal.mem_span_singleton_self a⟩
  refine ⟨⟨(g : R), le_antisymm ?_ ((_root_.Ideal.span_singleton_le_iff_mem I).mpr g.2)⟩⟩
  intro y hy
  obtain ⟨r, hr⟩ := _root_.Ideal.mem_span_singleton'.mp (e ⟨y, hy⟩).2
  have hz : e ⟨y, hy⟩ = r • ⟨a, _root_.Ideal.mem_span_singleton_self a⟩ := Subtype.ext hr.symm
  have hg : (⟨y, hy⟩ : I) = r • g := by rw [← e.symm_apply_apply ⟨y, hy⟩, hz, map_smul]
  exact _root_.Ideal.mem_span_singleton'.mpr ⟨r, (congrArg Subtype.val hg).symm⟩

/-- **Schanuel--Evans annihilator characterization under Bass stable range one**: over a
commutative ring `R` with Bass stable range one, a principal ideal `Ideal.span {x}` is cyclically
presented as an `R`-module if and only if its annihilator `(Ideal.span {x}).annihilator` is a
principal ideal. -/
theorem isCyclicallyPresented_span_singleton_iff_isPrincipal_annihilator_of_hasStableRangeOne
    [Ring.HasStableRangeOne R] {x : R} :
    Module.IsCyclicallyPresented R (_root_.Ideal.span ({x} : Set R)) ↔
      (_root_.Ideal.span ({x} : Set R)).annihilator.IsPrincipal := by
  refine ⟨fun ⟨a, ⟨e₀⟩⟩ ↦ ?_, isCyclicallyPresented_span_singleton_of_isPrincipal_annihilator⟩
  let I : _root_.Ideal R := (_root_.Ideal.span ({x} : Set R)).annihilator
  let J : _root_.Ideal R := _root_.Ideal.span {a}
  let e : (R ⧸ I) ≃ₗ[R] (R ⧸ J) := (Ideal.spanSingletonQuotientAnnihilatorEquiv x).symm.trans e₀
  let π₁ : R →ₗ[R] R ⧸ I := Submodule.mkQ I
  let π₂ : R →ₗ[R] R ⧸ I := e.symm.toLinearMap ∘ₗ Submodule.mkQ J
  have hπ₂ : Function.Surjective π₂ := fun z ↦ by
    obtain ⟨r, hr⟩ := Submodule.mkQ_surjective J (e z)
    exact ⟨r, by simp [π₂, hr]⟩
  have hrange : LinearMap.range π₁ = LinearMap.range π₂ := by
    rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective I),
      LinearMap.range_eq_top.mpr hπ₂]
  obtain ⟨θ, hθ⟩ := TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp hrange
  have hθ_apply : ∀ p : R × R, π₁ p.1 = π₂ (θ p).2 := fun p ↦ DFunLike.congr_fun hθ p
  have hmemJ : ∀ p : I × R, (θ (p.1.1, p.2)).2 ∈ J := fun p ↦ by
    have h0 : π₂ (θ (p.1.1, p.2)).2 = 0 := by
      rw [← hθ_apply (p.1.1, p.2)]
      exact (Submodule.Quotient.mk_eq_zero I).mpr p.1.2
    have h0' : Submodule.mkQ J (θ (p.1.1, p.2)).2 = 0 := e.symm.injective (by simpa [π₂] using h0)
    exact (Submodule.Quotient.mk_eq_zero J).mp h0'
  have hmemI : ∀ q : J × R, (θ.symm (q.2, q.1.1)).1 ∈ I := fun q ↦ by
    have h0 : π₁ (θ.symm (q.2, q.1.1)).1 = 0 := by
      rw [hθ_apply (θ.symm (q.2, q.1.1)), θ.apply_symm_apply]
      simp [π₂, _root_.Ideal.Quotient.eq_zero_iff_mem.mpr q.1.2]
    exact (Submodule.Quotient.mk_eq_zero I).mp h0
  let eProd : (I × R) ≃ₗ[R] (J × R) :=
    { toFun := fun p ↦ (⟨(θ (p.1.1, p.2)).2, hmemJ p⟩, (θ (p.1.1, p.2)).1)
      invFun := fun q ↦ (⟨(θ.symm (q.2, q.1.1)).1, hmemI q⟩, (θ.symm (q.2, q.1.1)).2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      map_add' := fun p₁ p₂ ↦ by
        ext <;> simp [← Prod.mk_add_mk]
      map_smul' := fun r p ↦ by
        have hsmul := map_smul θ r (p.1.1, p.2)
        exact Prod.ext (Subtype.ext (congrArg Prod.snd hsmul)) (congrArg Prod.fst hsmul) }
  obtain ⟨eIJ⟩ := _root_.Module.nonempty_linearEquiv_of_prod_linearEquiv_of_hasStableRangeOne_end
    ⟨eProd⟩
  exact isPrincipal_of_linearEquiv_span_singleton eIJ

/-- **Schanuel--Evans annihilator characterization over commutative semilocal rings**: over a
commutative semilocal ring `R`, a principal ideal `Ideal.span {x}` is cyclically presented as an
`R`-module if and only if its annihilator `(Ideal.span {x}).annihilator` is a principal ideal. -/
theorem isCyclicallyPresented_span_singleton_iff_isPrincipal_annihilator
    [IsSemilocalRing R] {x : R} :
    Module.IsCyclicallyPresented R (_root_.Ideal.span ({x} : Set R)) ↔
      (_root_.Ideal.span ({x} : Set R)).annihilator.IsPrincipal :=
  isCyclicallyPresented_span_singleton_iff_isPrincipal_annihilator_of_hasStableRangeOne

end AnnihilatorCharacterization

end CommRing

namespace IsPrincipalIdealRing

variable {R : Type u} [CommRing R] [_root_.IsPrincipalIdealRing R]

/-- Over a commutative principal ideal ring `R` (not necessarily an integral domain), every ideal
`I` of `R` is cyclically presented as an `R`-module. -/
theorem isCyclicallyPresented_ideal (I : _root_.Ideal R) : Module.IsCyclicallyPresented R I := by
  obtain ⟨x, hx⟩ := (_root_.IsPrincipalIdealRing.principal I).principal
  exact (CommRing.isCyclicallyPresented_span_singleton_of_isPrincipal_annihilator
    (_root_.IsPrincipalIdealRing.principal _)).of_linearEquiv (LinearEquiv.ofEq _ _ hx).symm

/-- Over a commutative principal ideal ring `R`, every ideal `I` of `R` is a direct sum of
cyclically presented `R`-modules. -/
theorem isDirectSumOfCyclicallyPresented_ideal (I : _root_.Ideal R) :
    Module.IsDirectSumOfCyclicallyPresented R I :=
  (isCyclicallyPresented_ideal I).isDirectSumOfCyclicallyPresented

end IsPrincipalIdealRing

/-! ### 5. Concrete witnesses -/

namespace Int

/-- `ZMod 6` is cyclically presented as a `ℤ`-module (`ZMod 6 ≃ₗ[ℤ] ℤ ⧸ Ideal.span {6}`). -/
theorem isCyclicallyPresented_zmod_six : Module.IsCyclicallyPresented ℤ (ZMod 6) :=
  ⟨6, ⟨(_root_.Int.quotientSpanNatEquivZMod 6).symm.toAddEquiv.toIntLinearEquiv⟩⟩

end Int

namespace Polynomial

/-- The ideal `(2, X)` in `ℤ[X]` is not cyclically presented as a `ℤ[X]`-module: cyclic
presentation would force `(2, X)` to be generated by a single polynomial dividing both `2` and `X`,
whose constant term would be a unit in `ℤ` yet even by membership in `(2, X)`. -/
theorem not_isCyclicallyPresented_span_two_X :
    ¬ Module.IsCyclicallyPresented (_root_.Polynomial ℤ)
        (_root_.Ideal.span {(2 : _root_.Polynomial ℤ), _root_.Polynomial.X}) := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_span_singleton_eq_top
  have h2_mem : (⟨2, _root_.Ideal.subset_span (by simp)⟩ :
      _root_.Ideal.span {(2 : _root_.Polynomial ℤ), _root_.Polynomial.X}) ∈
      Submodule.span (_root_.Polynomial ℤ) {g} :=
    hg ▸ Submodule.mem_top
  obtain ⟨q₁, hq₁⟩ := Submodule.mem_span_singleton.mp h2_mem
  have hq₁' : q₁ * g.1 = 2 := congrArg Subtype.val hq₁
  have hX_mem : (⟨_root_.Polynomial.X, _root_.Ideal.subset_span (by simp)⟩ :
      _root_.Ideal.span {(2 : _root_.Polynomial ℤ), _root_.Polynomial.X}) ∈
      Submodule.span (_root_.Polynomial ℤ) {g} :=
    hg ▸ Submodule.mem_top
  obtain ⟨q₂, hq₂⟩ := Submodule.mem_span_singleton.mp hX_mem
  have hq₂' : q₂ * g.1 = _root_.Polynomial.X := congrArg Subtype.val hq₂
  have h2_ne : (2 : _root_.Polynomial ℤ) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : _root_.Polynomial ℤ ↦ f.coeff 0) h0
    norm_num at hc
  have hq₁0 : q₁ ≠ 0 := left_ne_zero_of_mul (hq₁' ▸ h2_ne)
  have hg0 : g.1 ≠ 0 := right_ne_zero_of_mul (hq₁' ▸ h2_ne)
  have hdeg : q₁.natDegree + g.1.natDegree = 0 := by
    rw [← _root_.Polynomial.natDegree_mul hq₁0 hg0, hq₁']
    exact _root_.Polynomial.natDegree_C (2 : ℤ)
  have hgC : g.1 = _root_.Polynomial.C (g.1.coeff 0) :=
    _root_.Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_add_eq_zero_left hdeg)
  have hcoeff1 : q₂.coeff 1 * g.1.coeff 0 = 1 := by
    have hc := congrArg (fun f : _root_.Polynomial ℤ ↦ f.coeff 1) (hgC ▸ hq₂')
    simpa [_root_.Polynomial.coeff_mul_C] using hc
  obtain ⟨a, b, hab⟩ := _root_.Ideal.mem_span_pair.mp g.2
  have hcoeff0 : a.coeff 0 * 2 = (g : _root_.Polynomial ℤ).coeff 0 := by
    have hc := congrArg (fun f : _root_.Polynomial ℤ ↦ f.coeff 0) hab
    rw [_root_.Polynomial.coeff_add, _root_.Polynomial.mul_coeff_zero,
      _root_.Polynomial.coeff_mul_X_zero, add_zero] at hc
    have h20 : (2 : _root_.Polynomial ℤ).coeff 0 = 2 := by norm_num
    rwa [h20] at hc
  rcases _root_.Int.mul_eq_one_iff_eq_one_or_neg_one.mp hcoeff1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

end Polynomial

end PaperLib
