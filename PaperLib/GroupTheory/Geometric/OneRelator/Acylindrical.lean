module

/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/

public import Mathlib.GroupTheory.Finiteness
public import PaperLib.Geometry.Group.CayleyAction
public import PaperLib.GroupTheory.GraphOfGroups.GeneralizedBaumslagSolitar
public import PaperLib.GroupTheory.OneRelator.Defs
public import PaperLib.Meta.Megatheorem
public import TauCeti.GroupTheory.HNNExtension

import Mathlib.Data.ZMod.Basic
import PaperLib.Geometry.Group.AcylindricalTrichotomy
import PaperLib.GroupTheory.GraphOfGroups.BassSerreTree
import PaperLib.GroupTheory.OneRelator.MagnusHelpers
import PaperLib.GroupTheory.FreeGroup.OneRelator.RationalHomology
import PaperLib.GroupTheory.Presentation.Basic
import TauCeti.GroupTheory.PresentedGroup

/-!
# Acylindrical Hyperbolicity and Structural Classification of One-Relator Groups

This module records the unified Minasyan–Osin and Button–Kropholler structural classification
`megatheorem` for finitely generated one-relator groups, derives from it both Minasyan–Osin's
three-or-more-generator acylindrical hyperbolicity theorem (Corollary 2.6) and the two-generator
one-relator dichotomy (Proposition 4.21; Button–Kropholler Theorem 3.2) via rational group homology
obstructions (`PaperLib.GroupTheory.FreeGroup.OneRelator.RationalHomology`), and provides
standard-Lean-axioms base-case and hypothesis-sharpness witnesses:

1. **Predicates, base cases, and sharpness witnesses (under standard Lean axioms)**
   (unmarked, zero `.megatheoremAx` dependencies):
   - `PaperLib.Group.ThreeOrMoreGenOneRelatorAcylindricalProperty` and
     `PaperLib.Group.TwoGenOneRelatorDichotomyProperty`.
   - `PaperLib.Group.isAcylindricallyHyperbolic_presentedGroup_fin_singleton_one`:
     $\langle \mathrm{Fin}\,n \mid 1 \rangle \simeq F_n$ is acylindrically hyperbolic for all
     $n \ge 2$ (in particular $n = 3$).
   - `PaperLib.Group.not_isAcylindricallyHyperbolic_presentedGroup_fin_two_of_gen`:
     $\langle a, b \mid a \rangle \simeq \mathbb{Z}$ is not acylindrically hyperbolic, proving that
     the $3 \le n$ threshold in Minasyan–Osin Corollary 2.6 is sharp.
   - `PaperLib.Group.isGeneralizedBaumslagSolitar_presentedGroup_fin_two_commutator`: pure
     standard-Lean-axioms verification of the generalized Baumslag–Solitar branch ($r = [a, b]$)
     of the two-generator one-relator dichotomy.
   - `PaperLib.Group.finitelyGenerated_oneRelator_structural_classification_punit` and
     `PaperLib.Group.finitelyGenerated_oneRelator_structural_classification_int`: base-case
     verifications of the unified classification on `PUnit` ($0$ generators) and
     `Multiplicative ℤ` ($1$ generator).
   - `PaperLib.Group.not_finitelyGenerated_oneRelator_classification_prod_zmod_two`: sharpness
     counterexample showing that `Multiplicative (Fin 2 → ℤ) × Multiplicative (ZMod 2)` is finitely
     generated yet fails all four branches of the classification, confirming that the one-relator
     hypothesis `[Group.IsOneRelatorGroup H]` is indispensable.
2. **Canonical unified `megatheorem`**:
   - `PaperLib.Group.finitelyGenerated_oneRelator_structural_classification`: every finitely
     generated one-relator group is virtually cyclic, acylindrically hyperbolic, a generalized
     Baumslag–Solitar group, or isomorphic to an ascending HNN extension of a finitely generated
     free group along an injective endomorphism.
3. **`@[megatheorem_corollary]` consequences**:
   - `PaperLib.Group.minasyanOsin_threeOrMoreGen_oneRelator_acylindrical`
     (Minasyan–Osin 2015, Cor. 2.6): derived from
     `PaperLib.Group.finitelyGenerated_oneRelator_structural_classification` by eliminating the
     virtually cyclic, GBS, and ascending-HNN-of-free branches via the rational group homology
     obstructions in `PaperLib.GroupTheory.FreeGroup.OneRelator.RationalHomology`.
   - `PaperLib.Group.minasyanOsin_buttonKropholler_twoGen_oneRelator_dichotomy`
     (Minasyan–Osin 2015, Prop. 4.21; Button–Kropholler 2016, Thm. 3.2): direct specialization of
     `PaperLib.Group.finitelyGenerated_oneRelator_structural_classification` to
     `PresentedGroup ({r} : Set (FreeGroup (Fin 2)))`.
   - `PaperLib.Group.threeOrMoreGenOneRelatorAcylindricalProperty`,
     `PaperLib.Group.isAcylindricallyHyperbolic_presentedGroup_of_card_three_le`, and
     `PaperLib.Group.twoGenOneRelatorDichotomyProperty`.

## Main declarations

* `PaperLib.Group.finitelyGenerated_oneRelator_structural_classification`: canonical `megatheorem`
* `PaperLib.Group.finitelyGenerated_oneRelator_structural_classification_punit`,
  `PaperLib.Group.finitelyGenerated_oneRelator_structural_classification_int`,
  `PaperLib.Group.not_finitelyGenerated_oneRelator_classification_prod_zmod_two`: base-case and
  hypothesis-sharpness witnesses
* `PaperLib.Group.ThreeOrMoreGenOneRelatorAcylindricalProperty`,
  `PaperLib.Group.threeOrMoreGenOneRelatorAcylindricalProperty_iff`
* `PaperLib.Group.TwoGenOneRelatorDichotomyProperty`,
  `PaperLib.Group.twoGenOneRelatorDichotomyProperty_iff`
* `PaperLib.Group.presentedGroupSingletonOneEquiv`,
  `PaperLib.Group.presentedGroupSingletonOneEquiv_mk`,
  `PaperLib.Group.presentedGroupSingletonOneEquiv_of`,
  `PaperLib.Group.presentedGroupSingletonOneEquiv_symm_apply`,
  `PaperLib.Group.presentedGroupSingletonOneEquiv_symm_of`,
  `PaperLib.Group.isAcylindricallyHyperbolic_presentedGroup_fin_singleton_one`,
  `PaperLib.Group.isAcylindricallyHyperbolic_presentedGroup_fin_three_singleton_one`,
  `PaperLib.Group.not_isAcylindricallyHyperbolic_presentedGroup_fin_two_of_gen`,
  `PaperLib.Group.isGeneralizedBaumslagSolitar_presentedGroup_fin_two_commutator`
* `PaperLib.Group.minasyanOsin_threeOrMoreGen_oneRelator_acylindrical`,
  `PaperLib.Group.minasyanOsin_buttonKropholler_twoGen_oneRelator_dichotomy`,
  `PaperLib.Group.threeOrMoreGenOneRelatorAcylindricalProperty`,
  `PaperLib.Group.isAcylindricallyHyperbolic_presentedGroup_of_card_three_le`,
  `PaperLib.Group.twoGenOneRelatorDichotomyProperty`: `@[megatheorem_corollary]` consequences

## References

* A. Minasyan and D. Osin, *Acylindrical hyperbolicity of groups acting on trees*,
  Math. Ann. **362** (2015), no. 3–4, 1055–1105, Cor. 2.6 & Prop. 4.21,
  DOI: `10.1007/s00208-014-1138-z`, MR3368093, Zbl 1357.20037.
* J. O. Button and R. P. Kropholler, *Non hyperbolic free-by-cyclic and one-relator groups*,
  New York J. Math. **22** (2016), 755–774, Thm. 3.2,
  MR3548134, Zbl 1353.20030.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Classics in Mathematics,
  Springer-Verlag, Berlin, 2001, DOI: `10.1007/978-3-642-61896-3`.
* G. Baumslag and D. Solitar, *Some two-generator one-relator non-Hopfian groups*,
  Bull. Amer. Math. Soc. **68** (1962), 199–201, DOI: `10.1090/S0002-9904-1962-10745-9`.
-/

public section

open scoped commutatorElement

namespace PaperLib

namespace Group

/-! ### 1. Unified Finitely Generated One-Relator Structural Classification -/

/-- **Minasyan–Osin and Button–Kropholler Structural Classification of Finitely Generated
One-Relator Groups** (A. Minasyan and D. Osin, *Acylindrical hyperbolicity of groups acting on
trees*, Math. Ann. **362** (2015), no. 3–4, 1055–1105, Cor. 2.6 & Prop. 4.21,
DOI: `10.1007/s00208-014-1138-z`, MR3368093, Zbl 1357.20037; J. O. Button and R. P. Kropholler,
*Non hyperbolic free-by-cyclic and one-relator groups*, New York J. Math. **22** (2016), 755–774,
Thm. 3.2, MR3548134, Zbl 1353.20030): every finitely generated one-relator group `H` is virtually
cyclic, acylindrically hyperbolic, a generalized Baumslag–Solitar group, or isomorphic to an
ascending HNN extension of a finitely generated free group along an injective endomorphism.

This single published theorem unifies every finite generator count: `0` and `1` generators produce
(virtually) cyclic groups, `2` generators yield the Minasyan–Osin / Button–Kropholler
classification, and `≥ 3` generators are acylindrically hyperbolic (and can be recovered via the
rational homology obstructions in `PaperLib.GroupTheory.FreeGroup.OneRelator.RationalHomology`).

Justification for `megatheorem`: proving this structural classification requires deep geometric
group theory absent from Mathlib and TauCeti (well over 5,000 LOC of missing machinery, including
Magnus's Freiheitssatz/HNN hierarchy for one-relator groups, Bieri–Neumann–Strebel invariants,
JSJ splittings, and Minasyan–Osin's WPD/acylindrical action theory on Bass–Serre trees). -/
megatheorem finitelyGenerated_oneRelator_structural_classification.{u, v}
    (H : Type u) [Group H] [_root_.Group.FG H] [_root_.Group.IsOneRelatorGroup H] :
    _root_.Group.IsVirtuallyCyclic H ∨ _root_.Group.IsAcylindricallyHyperbolic H ∨
      _root_.Group.IsGeneralizedBaumslagSolitar H ∨
      ∃ (F : Type v) (_ : Group F) (_ : IsFreeGroup F)
        (_ : Finite (IsFreeGroup.Generators F))
        (φ : F →* F) (hφ : Function.Injective φ),
        Nonempty (H ≃* HNNExtension F ⊤ φ.range
          (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ)))

/-! ### 2. Base Cases and Hypothesis-Sharpness Witnesses for the Unified Classification -/

/-- Standard-Lean-axioms base case ($0$ generators): `PUnit` is a finitely generated one-relator
group satisfying the virtually cyclic branch of
`PaperLib.Group.finitelyGenerated_oneRelator_structural_classification`. -/
theorem finitelyGenerated_oneRelator_structural_classification_punit.{u} :
    _root_.Group.FG PUnit.{u + 1} ∧ _root_.Group.IsOneRelatorGroup PUnit.{u + 1} ∧
      _root_.Group.IsVirtuallyCyclic PUnit.{u + 1} := by
  refine ⟨inferInstance, ?_, inferInstance⟩
  have _ : _root_.Group.IsOneRelatorGroup (FreeGroup PEmpty.{u + 1}) :=
    _root_.Group.isOneRelatorGroup_freeGroup PEmpty.{u + 1}
  let e : FreeGroup PEmpty.{u + 1} ≃* PUnit.{u + 1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ 1
      left_inv := fun w ↦ by
        induction w using FreeGroup.induction_on with
        | one => rfl
        | of a => exact PEmpty.elim a
        | inv_of a => exact PEmpty.elim a
        | mul _ _ ha hb => simp [← ha, ← hb]
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact _root_.Group.IsOneRelatorGroup.of_mulEquiv e

/-- Standard-Lean-axioms base case ($1$ generator): `Multiplicative ℤ` is a finitely generated
one-relator group satisfying the virtually cyclic branch of
`PaperLib.Group.finitelyGenerated_oneRelator_structural_classification`. -/
theorem finitelyGenerated_oneRelator_structural_classification_int :
    _root_.Group.FG (Multiplicative ℤ) ∧ _root_.Group.IsOneRelatorGroup (Multiplicative ℤ) ∧
      _root_.Group.IsVirtuallyCyclic (Multiplicative ℤ) := by
  refine ⟨?_, ?_, inferInstance⟩
  · rw [_root_.Group.fg_iff]
    refine ⟨{Multiplicative.ofAdd (1 : ℤ)}, ?_, Set.finite_singleton _⟩
    rw [eq_top_iff]
    intro x _
    have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd x) := by
      rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, ofAdd_toAdd]
    rw [hx]
    exact zpow_mem (Subgroup.subset_closure rfl) _
  · have _ : _root_.Group.IsOneRelatorGroup (FreeGroup Unit) :=
      _root_.Group.isOneRelatorGroup_freeGroup Unit
    let toInt : FreeGroup Unit →* Multiplicative ℤ :=
      FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
    let ofInt : Multiplicative ℤ →* FreeGroup Unit :=
      zpowersHom (FreeGroup Unit) (FreeGroup.of ())
    let e : FreeGroup Unit ≃* Multiplicative ℤ :=
      MonoidHom.toMulEquiv toInt ofInt
        (by
          apply FreeGroup.ext_hom
          intro _
          simp [toInt, ofInt])
        (by
          ext
          simp [toInt, ofInt])
    exact _root_.Group.IsOneRelatorGroup.of_mulEquiv e

private lemma isMulTorsionFree_of_isFreeGroup {F : Type*} [Group F] [IsFreeGroup F] :
    IsMulTorsionFree F := by
  refine IsMulTorsionFree.of_not_isOfFinOrder fun x hx hfin ↦ hx ?_
  let e : F ≃* FreeGroup (IsFreeGroup.Generators F) := IsFreeGroup.toFreeGroup (G := F)
  have hfin' : IsOfFinOrder (e x) := e.toMonoidHom.isOfFinOrder hfin
  exact e.injective ((FreeGroup.eq_one_of_isOfFinOrder hfin').trans (map_one e).symm)

private lemma not_isVirtuallyCyclic_finTwoInt :
    ¬ _root_.Group.IsVirtuallyCyclic (Multiplicative (Fin 2 → ℤ)) := by
  intro hvc
  obtain ⟨C, hcyc, hfi⟩ :=
    _root_.Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex (Multiplicative (Fin 2 → ℤ))
  have _ : C.Normal := inferInstance
  have hm_pos : 0 < C.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := C))
  have _ : Fintype (Multiplicative (Fin 2 → ℤ) ⧸ C) := Fintype.ofFinite _
  have hpow_mem : ∀ x : Multiplicative (Fin 2 → ℤ), x ^ C.index ∈ C := fun x ↦ by
    have hq : (QuotientGroup.mk x : Multiplicative (Fin 2 → ℤ) ⧸ C) ^ C.index = 1 := by
      have hcard : Fintype.card (Multiplicative (Fin 2 → ℤ) ⧸ C) = C.index := by
        rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
      rw [← hcard]
      exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
    exact hq
  obtain ⟨c, hc⟩ := hcyc
  let e₀ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd (Pi.single (0 : Fin 2) (1 : ℤ))
  let e₁ : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd (Pi.single (1 : Fin 2) (1 : ℤ))
  obtain ⟨a, ha⟩ := hc ⟨e₀ ^ C.index, hpow_mem e₀⟩
  obtain ⟨b, hb⟩ := hc ⟨e₁ ^ C.index, hpow_mem e₁⟩
  have ha' : (c : Multiplicative (Fin 2 → ℤ)) ^ a = e₀ ^ C.index := congrArg Subtype.val ha
  have hb' : (c : Multiplicative (Fin 2 → ℤ)) ^ b = e₁ ^ C.index := congrArg Subtype.val hb
  have ha0 : a * Multiplicative.toAdd (c : Multiplicative (Fin 2 → ℤ)) 0 = (C.index : ℤ) := by
    have h := congrArg (fun x : Multiplicative (Fin 2 → ℤ) ↦ Multiplicative.toAdd x 0) ha'
    simpa [e₀, toAdd_zpow, toAdd_pow, Pi.single_apply] using h
  have ha1 : a * Multiplicative.toAdd (c : Multiplicative (Fin 2 → ℤ)) 1 = 0 := by
    have h := congrArg (fun x : Multiplicative (Fin 2 → ℤ) ↦ Multiplicative.toAdd x 1) ha'
    simpa [e₀, toAdd_zpow, toAdd_pow, Pi.single_apply] using h
  have hb1 : b * Multiplicative.toAdd (c : Multiplicative (Fin 2 → ℤ)) 1 = (C.index : ℤ) := by
    have h := congrArg (fun x : Multiplicative (Fin 2 → ℤ) ↦ Multiplicative.toAdd x 1) hb'
    simpa [e₁, toAdd_zpow, toAdd_pow, Pi.single_apply] using h
  have hm_ne : (C.index : ℤ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha0; exact hm_ne ha0.symm
  have hc1_zero : Multiplicative.toAdd (c : Multiplicative (Fin 2 → ℤ)) 1 = 0 :=
    (mul_eq_zero.mp ha1).resolve_left ha_ne
  rw [hc1_zero, mul_zero] at hb1
  exact hm_ne hb1.symm

/-- Standard-Lean-axioms hypothesis-sharpness counterexample showing that the one-relator
hypothesis `[_root_.Group.IsOneRelatorGroup H]` in
`PaperLib.Group.finitelyGenerated_oneRelator_structural_classification` cannot be omitted:
the finitely generated abelian group `H = Multiplicative (Fin 2 → ℤ) × Multiplicative (ZMod 2)`
is neither virtually cyclic, nor acylindrically hyperbolic, nor a generalized Baumslag–Solitar
group, nor an ascending HNN extension of a finitely generated free group. -/
theorem not_finitelyGenerated_oneRelator_classification_prod_zmod_two.{v} :
    let H := Multiplicative (Fin 2 → ℤ) × Multiplicative (ZMod 2)
    _root_.Group.FG H ∧
      ¬ (_root_.Group.IsVirtuallyCyclic H ∨ _root_.Group.IsAcylindricallyHyperbolic H ∨
        _root_.Group.IsGeneralizedBaumslagSolitar H ∨
        ∃ (F : Type v) (_ : Group F) (_ : IsFreeGroup F)
          (_ : Finite (IsFreeGroup.Generators F))
          (φ : F →* F) (hφ : Function.Injective φ),
          Nonempty (H ≃* HNNExtension F ⊤ φ.range
            (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ)))) := by
  dsimp only
  let H := Multiplicative (Fin 2 → ℤ) × Multiplicative (ZMod 2)
  have hfg : _root_.Group.FG H := by
    rw [_root_.Group.fg_iff]
    let g₀ : H := (Multiplicative.ofAdd (Pi.single (0 : Fin 2) (1 : ℤ)), 1)
    let g₁ : H := (Multiplicative.ofAdd (Pi.single (1 : Fin 2) (1 : ℤ)), 1)
    let g₂ : H := (1, Multiplicative.ofAdd (1 : ZMod 2))
    refine ⟨{g₀, g₁, g₂}, ?_, by simp⟩
    rw [eq_top_iff]
    rintro ⟨v, z⟩ _
    let S := Subgroup.closure ({g₀, g₁, g₂} : Set H)
    have hg₀ : g₀ ∈ S := Subgroup.subset_closure (by simp)
    have hg₁ : g₁ ∈ S := Subgroup.subset_closure (by simp)
    have hg₂ : g₂ ∈ S := Subgroup.subset_closure (by simp)
    have hv : (v, (1 : Multiplicative (ZMod 2))) =
        g₀ ^ (Multiplicative.toAdd v 0) * g₁ ^ (Multiplicative.toAdd v 1) := by
      refine Prod.ext ?_ ?_
      · change v = (Multiplicative.ofAdd (Pi.single (0 : Fin 2) (1 : ℤ))) ^
            (Multiplicative.toAdd v 0) *
          (Multiplicative.ofAdd (Pi.single (1 : Fin 2) (1 : ℤ))) ^
            (Multiplicative.toAdd v 1)
        apply Multiplicative.toAdd.injective
        funext i
        fin_cases i <;> simp [toAdd_zpow]
      · change (1 : Multiplicative (ZMod 2)) =
          1 ^ (Multiplicative.toAdd v 0) * 1 ^ (Multiplicative.toAdd v 1)
        simp
    have hz : ((1 : Multiplicative (Fin 2 → ℤ)), z) = g₂ ^ (Multiplicative.toAdd z).val := by
      refine Prod.ext ?_ ?_
      · change (1 : Multiplicative (Fin 2 → ℤ)) = 1 ^ (Multiplicative.toAdd z).val
        exact (one_pow _).symm
      · change z = (Multiplicative.ofAdd (1 : ZMod 2)) ^ (Multiplicative.toAdd z).val
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    have hmul : (v, z) = (v, (1 : Multiplicative (ZMod 2))) *
        ((1 : Multiplicative (Fin 2 → ℤ)), z) := by
      simp
    rw [hmul, hv, hz]
    exact mul_mem (mul_mem (zpow_mem hg₀ _) (zpow_mem hg₁ _)) (pow_mem hg₂ _)
  have hnot_tf : ¬ IsMulTorsionFree H := by
    intro htf
    let x : H := (1, Multiplicative.ofAdd (1 : ZMod 2))
    have hx_ne : x ≠ 1 := by
      intro h
      have h2 := congrArg (fun p : H ↦ Multiplicative.toAdd p.2) h
      simp [x] at h2
    have hx_fin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by
      refine Prod.ext (one_pow 2) ?_
      change (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = Multiplicative.ofAdd 0
      rw [← ofAdd_nsmul]
      decide⟩
    exact not_isOfFinOrder_of_isMulTorsionFree hx_ne hx_fin
  refine ⟨hfg, ?_⟩
  rintro (hvc | hah | hgbs | ⟨F, _, _, _, φ, hφ, ⟨e⟩⟩)
  · exact not_isVirtuallyCyclic_finTwoInt
      (_root_.Group.IsVirtuallyCyclic.of_surjective
        (MonoidHom.fst (Multiplicative (Fin 2 → ℤ)) (Multiplicative (ZMod 2)))
        Prod.fst_surjective)
  · exact _root_.Group.not_isAcylindricallyHyperbolic_of_isMulCommutative hah
  · exact hnot_tf hgbs.isMulTorsionFree
  · let 𝔸 := TauCeti.GraphOfGroups.loop (MonoidHom.id F) φ Function.injective_id hφ
    let T := TauCeti.SerreGraph.roseTree Unit
    have hT : T.darts = ∅ := TauCeti.SerreGraph.roseTree_darts Unit
    have _ : ∀ v : (TauCeti.SerreGraph.rose Unit).V, IsMulTorsionFree (𝔸.vertexGroup v) :=
      fun _ ↦ isMulTorsionFree_of_isFreeGroup (F := F)
    have _ : IsMulTorsionFree (TauCeti.GraphOfGroups.π₁Tree 𝔸 T.darts) :=
      TauCeti.GraphOfGroups.π₁Tree.isMulTorsionFree_of_vertexGroup T
    let toLoop : HNNExtension F ⊤ φ.range
        (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ)) →*
        TauCeti.GraphOfGroups.π₁Tree 𝔸 T.darts :=
      HNNExtension.lift (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts ())
        (TauCeti.GraphOfGroups.π₁Tree.edge T.darts ((), false)) fun x ↦ by
          have hrel := TauCeti.GraphOfGroups.π₁Tree.edge_mul_of_ω (𝔸 := 𝔸) (T := T.darts)
            ((), false) x.1
          dsimp only [𝔸] at hrel
          rw [TauCeti.GraphOfGroups.loop_ω_false, TauCeti.GraphOfGroups.loop_α_false] at hrel
          exact hrel
    let ofLoop : TauCeti.GraphOfGroups.π₁Tree 𝔸 T.darts →*
        HNNExtension F ⊤ φ.range (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ)) :=
      TauCeti.GraphOfGroups.π₁Tree.lift (fun _ ↦ HNNExtension.of)
        (fun d ↦ cond d.2 HNNExtension.t⁻¹ HNNExtension.t) (fun _ h ↦ (hT ▸ h).elim)
        (fun d ↦ by obtain ⟨⟨⟩, _ | _⟩ := d <;> simp)
        (fun d (c : F) ↦ by
          obtain ⟨⟨⟩, _ | _⟩ := d
          · have h := HNNExtension.equiv_eq_conj
              (φ := Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ))
              (⟨c, Subgroup.mem_top c⟩ : (⊤ : Subgroup F))
            dsimp only [𝔸, Bool.cond_false]
            rw [TauCeti.GraphOfGroups.loop_ω_false, TauCeti.GraphOfGroups.loop_α_false]
            exact h.symm
          · have h := HNNExtension.equiv_symm_eq_conj
              (φ := Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ))
              (MonoidHom.ofInjective hφ c)
            dsimp only [𝔸, Bool.cond_true]
            rw [TauCeti.GraphOfGroups.loop_ω_true, TauCeti.GraphOfGroups.loop_α_true, inv_inv]
            rw [MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply] at h
            exact h.symm)
    have hto_of : ∀ a : F, toLoop (HNNExtension.of a) =
        TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts () a := fun a ↦ HNNExtension.lift_of ..
    have hto_t : toLoop HNNExtension.t =
        TauCeti.GraphOfGroups.π₁Tree.edge (𝔸 := 𝔸) T.darts ((), false) := HNNExtension.lift_t ..
    have hcomp : ofLoop.comp toLoop = MonoidHom.id _ :=
      HNNExtension.hom_ext
        (MonoidHom.ext fun a ↦ by
          change ofLoop (toLoop (HNNExtension.of a)) = HNNExtension.of a
          rw [hto_of]
          exact TauCeti.GraphOfGroups.π₁Tree.lift_of ..)
        (by
          change ofLoop (toLoop HNNExtension.t) = HNNExtension.t
          rw [hto_t]
          exact TauCeti.GraphOfGroups.π₁Tree.lift_edge ..)
    have htoLoop_inj : Function.Injective toLoop :=
      Function.LeftInverse.injective (fun z ↦ DFunLike.congr_fun hcomp z)
    let f : H →* TauCeti.GraphOfGroups.π₁Tree 𝔸 T.darts := toLoop.comp e.toMonoidHom
    have hf_inj : Function.Injective f := htoLoop_inj.comp e.injective
    refine hnot_tf (IsMulTorsionFree.of_not_isOfFinOrder fun x hx hfin ↦ ?_)
    have hx' : f x ≠ 1 := fun h ↦ hx (hf_inj (h.trans (map_one f).symm))
    exact not_isOfFinOrder_of_isMulTorsionFree hx' (f.isOfFinOrder hfin)

/-! ### 3. Minasyan–Osin Acylindrical Hyperbolicity and Dichotomy Statements -/

/-- **Minasyan–Osin Three-or-More-Generator One-Relator Acylindrical Hyperbolicity Property**:
every one-relator group on `n ≥ 3` generators is acylindrically hyperbolic. -/
@[expose] def ThreeOrMoreGenOneRelatorAcylindricalProperty : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ r : FreeGroup (Fin n),
    _root_.Group.IsAcylindricallyHyperbolic (PresentedGroup ({r} : Set (FreeGroup (Fin n))))

/-- Logical characterization of `PaperLib.Group.ThreeOrMoreGenOneRelatorAcylindricalProperty`. -/
theorem threeOrMoreGenOneRelatorAcylindricalProperty_iff :
    ThreeOrMoreGenOneRelatorAcylindricalProperty ↔
      ∀ {n : ℕ}, 3 ≤ n → ∀ r : FreeGroup (Fin n),
        _root_.Group.IsAcylindricallyHyperbolic (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) :=
  Iff.rfl

/-- **Minasyan–Osin / Button–Kropholler Two-Generator One-Relator Dichotomy Property**:
every two-generator one-relator group `PresentedGroup {r}` (`r : FreeGroup (Fin 2)`) is virtually
cyclic, acylindrically hyperbolic, a generalized Baumslag–Solitar group, or an ascending HNN
extension of a finitely generated free group. -/
@[expose] def TwoGenOneRelatorDichotomyProperty.{v} : Prop :=
  ∀ r : FreeGroup (Fin 2),
    let H := PresentedGroup ({r} : Set (FreeGroup (Fin 2)))
    _root_.Group.IsVirtuallyCyclic H ∨ _root_.Group.IsAcylindricallyHyperbolic H ∨
      _root_.Group.IsGeneralizedBaumslagSolitar H ∨
      ∃ (F : Type v) (_ : Group F) (_ : IsFreeGroup F) (_ : Finite (IsFreeGroup.Generators F))
        (φ : F →* F) (hφ : Function.Injective φ),
        Nonempty (H ≃* HNNExtension F ⊤ φ.range
          (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ)))

/-- Logical characterization of `PaperLib.Group.TwoGenOneRelatorDichotomyProperty`. -/
theorem twoGenOneRelatorDichotomyProperty_iff.{v} :
    TwoGenOneRelatorDichotomyProperty.{v} ↔
      ∀ r : FreeGroup (Fin 2),
        let H := PresentedGroup ({r} : Set (FreeGroup (Fin 2)))
        _root_.Group.IsVirtuallyCyclic H ∨ _root_.Group.IsAcylindricallyHyperbolic H ∨
          _root_.Group.IsGeneralizedBaumslagSolitar H ∨
          ∃ (F : Type v) (_ : Group F) (_ : IsFreeGroup F)
            (_ : Finite (IsFreeGroup.Generators F)) (φ : F →* F)
            (hφ : Function.Injective φ),
            Nonempty (H ≃* HNNExtension F ⊤ φ.range
              (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ))) :=
  Iff.rfl

/-! ### 4. Standard-Lean-Axioms Positive Base Cases and Sharpness Counterexamples -/

/-- Canonical isomorphism identifying `PresentedGroup ({1} : Set (FreeGroup α))` with
`FreeGroup α`. -/
def presentedGroupSingletonOneEquiv (α : Type*) :
    PresentedGroup ({(1 : FreeGroup α)} : Set (FreeGroup α)) ≃* FreeGroup α :=
  have hnorm : Subgroup.normalClosure ({(1 : FreeGroup α)} : Set (FreeGroup α)) =
      Subgroup.normalClosure (∅ : Set (FreeGroup α)) := by
    apply le_antisymm
    · exact Subgroup.normalClosure_le_normal fun x hx ↦ by
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact one_mem _
    · exact Subgroup.normalClosure_mono (Set.empty_subset _)
  (PresentedGroup.equivOfNormalClosureEq hnorm).trans (PresentedGroup.emptyRelatorsEquiv α)

/-- Evaluation of `presentedGroupSingletonOneEquiv` on a quotient class `PresentedGroup.mk _ w`. -/
@[simp]
theorem presentedGroupSingletonOneEquiv_mk (α : Type*) (w : FreeGroup α) :
    presentedGroupSingletonOneEquiv α (PresentedGroup.mk _ w) = w := by
  rw [presentedGroupSingletonOneEquiv, MulEquiv.trans_apply,
    PresentedGroup.equivOfNormalClosureEq_mk]
  exact PresentedGroup.emptyRelatorsEquiv_mk α w

/-- Evaluation of `presentedGroupSingletonOneEquiv` on a generator `of i`. -/
@[simp]
theorem presentedGroupSingletonOneEquiv_of (α : Type*) (i : α) :
    presentedGroupSingletonOneEquiv α (PresentedGroup.of i) = FreeGroup.of i :=
  presentedGroupSingletonOneEquiv_mk α (FreeGroup.of i)

/-- Evaluation of `(presentedGroupSingletonOneEquiv α).symm` on `w : FreeGroup α`. -/
@[simp]
theorem presentedGroupSingletonOneEquiv_symm_apply (α : Type*) (w : FreeGroup α) :
    (presentedGroupSingletonOneEquiv α).symm w = PresentedGroup.mk _ w := by
  rw [MulEquiv.symm_apply_eq, presentedGroupSingletonOneEquiv_mk]

/-- Evaluation of `(presentedGroupSingletonOneEquiv α).symm` on `FreeGroup.of i`. -/
theorem presentedGroupSingletonOneEquiv_symm_of (α : Type*) (i : α) :
    (presentedGroupSingletonOneEquiv α).symm (FreeGroup.of i) =
      PresentedGroup.of i :=
  presentedGroupSingletonOneEquiv_symm_apply α (FreeGroup.of i)

/-- Under standard Lean axioms, positive base case: for every `n ≥ 2`, the one-relator group
`PresentedGroup ({1} : Set (FreeGroup (Fin n)))` is acylindrically hyperbolic. -/
theorem isAcylindricallyHyperbolic_presentedGroup_fin_singleton_one {n : ℕ} (hn : 2 ≤ n) :
    _root_.Group.IsAcylindricallyHyperbolic (PresentedGroup ({(1 : FreeGroup (Fin n))} : Set _)) :=
  (_root_.Group.isAcylindricallyHyperbolic_congr
    (presentedGroupSingletonOneEquiv (Fin n))).mpr
    (_root_.Group.isAcylindricallyHyperbolic_freeGroup_fin hn)

/-- Standard-Lean-axioms 3-generator witness of
`PaperLib.Group.ThreeOrMoreGenOneRelatorAcylindricalProperty` at the trivial relator `r = 1`. -/
theorem isAcylindricallyHyperbolic_presentedGroup_fin_three_singleton_one :
    _root_.Group.IsAcylindricallyHyperbolic (PresentedGroup ({(1 : FreeGroup (Fin 3))} : Set _)) :=
  isAcylindricallyHyperbolic_presentedGroup_fin_singleton_one (by decide)

/-- Hypothesis-sharpness counterexample for `3 ≤ n` in
`PaperLib.Group.ThreeOrMoreGenOneRelatorAcylindricalProperty`: when `n = 2` and
`r = FreeGroup.of 0`, `PresentedGroup {r}` is isomorphic to `Multiplicative ℤ` and hence is not
acylindrically hyperbolic. -/
theorem not_isAcylindricallyHyperbolic_presentedGroup_fin_two_of_gen :
    ¬ _root_.Group.IsAcylindricallyHyperbolic
      (PresentedGroup ({FreeGroup.of (0 : Fin 2)} : Set (FreeGroup (Fin 2)))) := by
  let R : Set (FreeGroup (Fin 2)) := {FreeGroup.of 0}
  let toInt : PresentedGroup R →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then 1 else Multiplicative.ofAdd 1)
      fun w hw ↦ by
        rcases Set.mem_singleton_iff.mp hw with rfl
        simp
  let ofInt : Multiplicative ℤ →* PresentedGroup R :=
    zpowersHom (PresentedGroup R) (PresentedGroup.of 1)
  have hof0 : (PresentedGroup.of (0 : Fin 2) : PresentedGroup R) = 1 :=
    PresentedGroup.one_of_mem rfl
  let eqv : PresentedGroup R ≃* Multiplicative ℤ :=
    MonoidHom.toMulEquiv toInt ofInt
      (by
        apply PresentedGroup.ext
        intro i
        fin_cases i
        · simp [toInt, ofInt, hof0]
        · simp [toInt, ofInt])
      (by
        ext
        simp [toInt, ofInt])
  intro h
  exact _root_.Group.not_isAcylindricallyHyperbolic_int
    ((_root_.Group.isAcylindricallyHyperbolic_congr eqv).mp h)

-- Non-vacuity check: the trivial-relator 2-generator group satisfies the acylindrically hyperbolic
-- branch of `PaperLib.Group.TwoGenOneRelatorDichotomyProperty`.
example :
    _root_.Group.IsAcylindricallyHyperbolic
      (PresentedGroup ({(1 : FreeGroup (Fin 2))} : Set _)) :=
  isAcylindricallyHyperbolic_presentedGroup_fin_singleton_one le_rfl

/-- Under standard Lean axioms, the two-generator one-relator group with commutator relator
`r = ⁅of 0, of 1⁆` is a generalized Baumslag–Solitar group (isomorphic to `BaumslagSolitar 1 1`),
realizing branch (c) of `PaperLib.Group.TwoGenOneRelatorDichotomyProperty`. -/
theorem isGeneralizedBaumslagSolitar_presentedGroup_fin_two_commutator :
    _root_.Group.IsGeneralizedBaumslagSolitar
      (PresentedGroup ({⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆} : Set _)) := by
  let r : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
  let sEquiv : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hr_eq : FreeGroup.freeGroupCongr sEquiv r = baumslagSolitarRelator 1 1 := by
    simp [r, commutatorElement_def, baumslagSolitarRelator_def, sEquiv, mul_assoc]
  have hnorm : Subgroup.normalClosure (FreeGroup.freeGroupCongr sEquiv '' ({r} : Set _)) =
      Subgroup.normalClosure ({baumslagSolitarRelator 1 1} : Set (FreeGroup (Fin 2))) := by
    rw [Set.image_singleton, hr_eq]
  let eqv : PresentedGroup ({r} : Set (FreeGroup (Fin 2))) ≃* BaumslagSolitar 1 1 :=
    (PresentedGroup.equivPresentedGroup ({r} : Set (FreeGroup (Fin 2))) sEquiv).trans
      (PresentedGroup.equivOfNormalClosureEq hnorm)
  exact (BaumslagSolitar.isGeneralizedBaumslagSolitar one_ne_zero one_ne_zero).congr eqv.symm

/-! ### 5. Megatheorem Corollaries -/

private lemma fg_presentedGroup_fin (n : ℕ) (r : FreeGroup (Fin n)) :
    _root_.Group.FG (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) := by
  rw [_root_.Group.fg_iff]
  refine ⟨Set.range (PresentedGroup.of (rels := ({r} : Set (FreeGroup (Fin n))))),
    ?_, Set.finite_range _⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
  have hmem : ∀ u : FreeGroup (Fin n),
      (QuotientGroup.mk u : PresentedGroup ({r} : Set (FreeGroup (Fin n)))) ∈
        Subgroup.closure
          (Set.range (PresentedGroup.of (rels := ({r} : Set (FreeGroup (Fin n)))))) :=
    fun u ↦ by
      induction u using FreeGroup.induction_on with
      | one => exact one_mem _
      | of a => exact Subgroup.subset_closure ⟨a, rfl⟩
      | inv_of a =>
        change (PresentedGroup.of a)⁻¹ ∈ _
        exact inv_mem (Subgroup.subset_closure ⟨a, rfl⟩)
      | mul a b ha hb =>
        change (QuotientGroup.mk a : PresentedGroup ({r} : Set (FreeGroup (Fin n)))) *
            QuotientGroup.mk b ∈ _
        exact mul_mem ha hb
  exact hmem w

section MegatheoremCorollaries

/-- **Minasyan–Osin Three-or-More-Generator One-Relator Acylindrical Hyperbolicity Theorem**
(Minasyan–Osin 2015, *Math. Ann.* 362, 1055–1105, Cor. 2.6): for every $n \ge 3$ and every relator
$r \in F(\mathrm{Fin}\,n)$, the one-relator group `PresentedGroup ({r} : Set (FreeGroup (Fin n)))`
is acylindrically hyperbolic.

Derived from `PaperLib.Group.finitelyGenerated_oneRelator_structural_classification` by ruling out
the virtually cyclic, generalized Baumslag–Solitar, and ascending-HNN-of-finitely-generated-free
branches via the rational group homology obstructions proved in
`PaperLib.GroupTheory.FreeGroup.OneRelator.RationalHomology`. -/
@[megatheorem_corollary]
theorem minasyanOsin_threeOrMoreGen_oneRelator_acylindrical {n : ℕ} (hn : 3 ≤ n)
    (r : FreeGroup (Fin n)) :
    _root_.Group.IsAcylindricallyHyperbolic (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) := by
  have _ : _root_.Group.FG (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) :=
    fg_presentedGroup_fin n r
  have _ : _root_.Group.IsOneRelatorGroup (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) :=
    _root_.Group.isOneRelatorGroup_presentedGroup_singleton r
  rcases PaperLib.Group.finitelyGenerated_oneRelator_structural_classification.{0, 0}
      (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) with
    hvc | hah | hgbs | hhnn
  · exact absurd hvc (PaperLib.Group.not_isVirtuallyCyclic_presentedGroup_fin_singleton hn r)
  · exact hah
  · exact absurd hgbs
      (PaperLib.Group.not_isGeneralizedBaumslagSolitar_presentedGroup_fin_singleton hn r)
  · exact absurd hhnn
      (PaperLib.Group.not_ascendingHNN_freeGroup_presentedGroup_fin_singleton hn r)

/-- **Minasyan–Osin and Button–Kropholler Two-Generator One-Relator Dichotomy Theorem**
(Minasyan–Osin 2015, *Math. Ann.* 362, 1055–1105, Prop. 4.21; Button–Kropholler 2016,
*New York J. Math.* 22, 755–774, Thm. 3.2): for every relator $r \in F(\mathrm{Fin}\,2)$, the
two-generator one-relator group `PresentedGroup ({r} : Set (FreeGroup (Fin 2)))` is virtually
cyclic, acylindrically hyperbolic, a generalized Baumslag–Solitar group, or an ascending HNN
extension of a finitely generated free group along an injective endomorphism.

Derived directly as a specialization of
`PaperLib.Group.finitelyGenerated_oneRelator_structural_classification`. -/
@[megatheorem_corollary]
theorem minasyanOsin_buttonKropholler_twoGen_oneRelator_dichotomy.{v} (r : FreeGroup (Fin 2)) :
    let H := PresentedGroup ({r} : Set (FreeGroup (Fin 2)))
    _root_.Group.IsVirtuallyCyclic H ∨ _root_.Group.IsAcylindricallyHyperbolic H ∨
      _root_.Group.IsGeneralizedBaumslagSolitar H ∨
      ∃ (F : Type v) (_ : Group F) (_ : IsFreeGroup F) (_ : Finite (IsFreeGroup.Generators F))
        (φ : F →* F) (hφ : Function.Injective φ),
        Nonempty (H ≃* HNNExtension F ⊤ φ.range
          (Subgroup.topEquiv.trans (MonoidHom.ofInjective hφ))) := by
  have _ : _root_.Group.FG (PresentedGroup ({r} : Set (FreeGroup (Fin 2)))) :=
    fg_presentedGroup_fin 2 r
  have _ : _root_.Group.IsOneRelatorGroup (PresentedGroup ({r} : Set (FreeGroup (Fin 2)))) :=
    _root_.Group.isOneRelatorGroup_presentedGroup_singleton r
  exact PaperLib.Group.finitelyGenerated_oneRelator_structural_classification.{0, v}
    (PresentedGroup ({r} : Set (FreeGroup (Fin 2))))

/-- Minasyan–Osin three-or-more-generator one-relator acylindrical hyperbolicity property
(`PaperLib.Group.ThreeOrMoreGenOneRelatorAcylindricalProperty`), derived from
`PaperLib.Group.minasyanOsin_threeOrMoreGen_oneRelator_acylindrical`. -/
@[megatheorem_corollary]
theorem threeOrMoreGenOneRelatorAcylindricalProperty :
    ThreeOrMoreGenOneRelatorAcylindricalProperty :=
  fun {_} hn r ↦ minasyanOsin_threeOrMoreGen_oneRelator_acylindrical hn r

/-- For any finite generator alphabet `α` with `3 ≤ Nat.card α` and any relator `r : FreeGroup α`,
the one-relator group `PresentedGroup ({r} : Set (FreeGroup α))` is acylindrically hyperbolic. -/
@[megatheorem_corollary]
theorem isAcylindricallyHyperbolic_presentedGroup_of_card_three_le {α : Type*} [Finite α]
    (hcard : 3 ≤ Nat.card α) (r : FreeGroup α) :
    _root_.Group.IsAcylindricallyHyperbolic (PresentedGroup ({r} : Set (FreeGroup α))) := by
  have _ : Fintype α := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hcard' : 3 ≤ Fintype.card α := by simpa only [Nat.card_eq_fintype_card] using hcard
  let r' : FreeGroup (Fin (Fintype.card α)) := FreeGroup.freeGroupCongr e r
  have hnorm : Subgroup.normalClosure (FreeGroup.freeGroupCongr e '' ({r} : Set (FreeGroup α))) =
      Subgroup.normalClosure ({r'} : Set (FreeGroup (Fin (Fintype.card α)))) := by
    rw [Set.image_singleton]
  let eqv : PresentedGroup ({r} : Set (FreeGroup α)) ≃*
      PresentedGroup ({r'} : Set (FreeGroup (Fin (Fintype.card α)))) :=
    (PresentedGroup.equivPresentedGroup ({r} : Set (FreeGroup α)) e).trans
      (PresentedGroup.equivOfNormalClosureEq hnorm)
  exact (_root_.Group.isAcylindricallyHyperbolic_congr eqv).mpr
    (minasyanOsin_threeOrMoreGen_oneRelator_acylindrical hcard' r')

/-- Minasyan–Osin and Button–Kropholler two-generator one-relator structural dichotomy property
(`PaperLib.Group.TwoGenOneRelatorDichotomyProperty`), derived from
`PaperLib.Group.minasyanOsin_buttonKropholler_twoGen_oneRelator_dichotomy`. -/
@[megatheorem_corollary]
theorem twoGenOneRelatorDichotomyProperty.{v} : TwoGenOneRelatorDichotomyProperty.{v} :=
  minasyanOsin_buttonKropholler_twoGen_oneRelator_dichotomy.{v}

end MegatheoremCorollaries

end Group

end PaperLib
