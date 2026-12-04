/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Cardinal.ErdosCardinal
public import PaperLib.SetTheory.IteratedProperForcing.ClassUltrapower
public import PaperLib.SetTheory.Combinatorics.SquarePrinciple.Mahlo

import PaperLib.SetTheory.Cardinal.WeaklyCompactMahlo
import PaperLib.SetTheory.Cardinal.WeaklyCompactPartition
import PaperLib.SetTheory.FineStructureDeterminacy.Delta0Formulas
import PaperLib.SetTheory.InnerModel.ConstructibleHierarchy

/-!
# Large Cardinal Hierarchy, Normal Measures, Scott Ultrapowers, and Scott's Theorem

Develops (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) the large
cardinal implication hierarchy, Scott ultrapowers of normal measures, normal-measure
concentration, and Dana Scott's theorem that `V = L` precludes measurable cardinals.

## Main definitions

- `Ultrafilter.idOrdFun`: the identity-ordinal representative `ξ ↦ (toOrd ξ).toZFSet` on
  `κ.ord.ToType` for the Scott ultrapower.

## Main results

- `Cardinal.IsMeasurable.partitionArrow_two`, `Cardinal.IsMeasurable.isWeaklyCompact`,
  `Cardinal.IsMeasurable.isMahlo`: measurable cardinals satisfy `κ → (κ)^2_2` and are weakly
  compact and Mahlo.
- `Ultrafilter.ultCollapse_idOrdFun`, `Ultrafilter.ord_toZFSet_mem_ultEmbed`,
  `Ultrafilter.hasCriticalPoint_ultEmbed_of_isNormal`,
  `Ultrafilter.mem_iff_ord_toZFSet_mem_ultEmbed_of_isNormal`,
  `Ultrafilter.kappa_seq_mem_ultModel_of_isNormal`,
  `Ultrafilter.isLambdaSupercompactEmbedding_ultModel_of_isNormal`,
  `Ultrafilter.subset_ord_mem_ultModel_of_isKappaComplete`,
  `Ultrafilter.subset_vonNeumann_mem_ultModel_of_isNormal`: Scott ultrapower embedding, critical
  point `κ.ord`, `${}^\kappa M \subseteq M$` closure, and subset containment.
- `Ultrafilter.isWeaklyCompact_mem_of_isNormal`, `Ultrafilter.isMahlo_mem_of_isNormal`,
  `Cardinal.IsMeasurable.isStationary_isWeaklyCompact`,
  `Cardinal.IsMeasurable.isStationary_isMahlo`: normal-measure concentration and stationarity
  of weakly compact and Mahlo cardinals below a measurable cardinal.
- `ZFSet.not_isMeasurable_of_constructibleClass_eq_univ`,
  `Cardinal.IsMeasurable.constructibleClass_ne_univ`: Scott's theorem (`V = L` precludes
  measurable cardinals).
- `Cardinal.IsWoodin.isStationary_isMeasurable`, `Cardinal.IsWoodin.isMahlo`,
  `Cardinal.isLambdaSupercompact_self_iff_isMeasurable`: stationary measurable cardinals below a
  Woodin cardinal, Mahloness of Woodin cardinals, and the equivalence of `κ`-supercompactness
  with measurability.
- `Ultrafilter.idOrdFun_mkOrd_zero_of_pos`, `Cardinal.IsSupercompact.isWeaklyCompact`,
  `Cardinal.IsSupercompact.isMahlo`, `Cardinal.not_isWoodin_aleph_one`,
  `Cardinal.not_isLambdaSupercompact_self_aleph0`,
  `Cardinal.not_isLambdaSupercompact_self_aleph_one`: concrete evaluation and sharpness witnesses.

## References

- Akihiro Kanamori, *The Higher Infinite*, Perspectives in Mathematical Logic, Springer-Verlag,
  Berlin, 1997, `doi:10.1007/978-3-662-13167-1`.
- Thomas Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  `doi:10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
- Dana Scott, *Measurable Cardinals and Constructible Sets*, in *Mathematical Logic in the 20th
  Century*, World Scientific, 2003, `doi:10.1142/9789812564894_0020` (original work 1961).
-/

public section

universe u

open scoped Cardinal Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal
open BoundedFormula (bdAll bdEx)
open ZFSet (isOrdF isMapIntoF isPairMemF isSubsetF isEmptyF isInterF)

/-! ### Private ordinal-indexing, partition, and model-theory helpers -/

private noncomputable def toOrd {o : Ordinal.{u}} (x : o.ToType) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := o)).symm x).1

private noncomputable abbrev mkOrd {o : Ordinal.{u}} (a : Ordinal.{u}) (ha : a < o) : o.ToType :=
  Ordinal.ToType.mk ⟨a, ha⟩

private lemma toOrd_lt {o : Ordinal.{u}} (x : o.ToType) : toOrd x < o :=
  ((Ordinal.ToType.mk (o := o)).symm x).2

@[simp]
private lemma toOrd_mk {o a : Ordinal.{u}} (ha : a < o) : toOrd (mkOrd a ha) = a := by
  simp [toOrd]

private lemma toOrd_inj {o : Ordinal.{u}} : Function.Injective (toOrd (o := o)) :=
  fun _ _ h ↦ (Ordinal.ToType.mk (o := o)).symm.injective (Subtype.ext h)

private lemma toOrd_lt_iff {o : Ordinal.{u}} {x y : o.ToType} : toOrd x < toOrd y ↔ x < y :=
  (Ordinal.ToType.mk (o := o)).symm.lt_iff_lt

private lemma toOrd_le_iff {o : Ordinal.{u}} {x y : o.ToType} : toOrd x ≤ toOrd y ↔ x ≤ y :=
  (Ordinal.ToType.mk (o := o)).symm.le_iff_le

private lemma mkOrd_lt_iff {o a : Ordinal.{u}} (ha : a < o) (ξ : o.ToType) :
    mkOrd a ha < ξ ↔ a < toOrd ξ := by
  rw [← toOrd_lt_iff, toOrd_mk]

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma finset_pair_lt_inj {α : Type*} [LinearOrder α] {a b a' b' : α}
    (hab : a < b) (hab' : a' < b') (h : ({a', b'} : Finset α) = {a, b}) : a' = a ∧ b' = b := by
  have ha' := h ▸ Finset.mem_insert_self a' {b'}
  have hb' := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b')
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  exacts [(lt_irrefl _ hab').elim, ⟨rfl, rfl⟩, (hab.trans hab').false.elim, (lt_irrefl _ hab').elim]

private lemma pair_of_card_two {α β : Type*} [LinearOrder α] [DecidableEq β] (e : α ≃ β)
    {H : Set α} {s : {s : Finset β // s.card = 2}} (hs : (s.1 : Set β) ⊆ e '' H) :
    ∃ a ∈ H, ∃ b ∈ H, ∃ hab : a < b,
      s = ⟨{e a, e b}, Finset.card_pair (e.injective.ne hab.ne)⟩ := by
  obtain ⟨x, y, hxy, hsEq⟩ := Finset.card_eq_two.mp s.2
  obtain ⟨a, haH, hae⟩ := hs (hsEq ▸ Finset.mem_insert_self x {y})
  obtain ⟨b, hbH, hbe⟩ := hs (hsEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  rw [← hae, ← hbe] at hsEq hxy
  rcases lt_or_gt_of_ne (fun h ↦ hxy (congrArg e h)) with h | h
  exacts [⟨a, haH, b, hbH, h, Subtype.ext hsEq⟩,
    ⟨b, hbH, a, haH, h, Subtype.ext (hsEq.trans (Finset.pair_comm _ _))⟩]

private lemma card_Iio_ord_toType_lt {κ : Cardinal.{u}} (a : κ.ord.ToType) : #(Set.Iio a) < κ := by
  have h1 := Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rwa [Cardinal.mk_ord_toType] at h1

private lemma isCofinal_of_card_eq {κ : Cardinal.{u}} (hω : ℵ₀ < κ) {H : Set κ.ord.ToType}
    (hH : #H = κ) (a : κ.ord.ToType) : ∃ b ∈ H, a < b := by
  by_contra! hle
  refine not_lt_of_ge (hH ▸ Cardinal.mk_le_mk_of_subset (t := Set.Iio (mkOrd
    (toOrd a + 1) ((Cardinal.isSuccLimit_ord hω.le).add_one_lt (toOrd_lt a)))) fun b hb ↦ ?_)
    (card_Iio_ord_toType_lt _)
  change b < mkOrd (toOrd a + 1) _
  rw [← toOrd_lt_iff, toOrd_mk]
  exact Order.lt_add_one_iff.mpr (toOrd_le_iff.mpr (hle b hb))

private abbrev bv {n : ℕ} (k : Fin n) : Language.set.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr k)

private abbrev bvm (k : ℕ) {n : ℕ} (hk : k < n := by omega) :
    Language.set.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr ⟨k, hk⟩)

private lemma realize_isDelta0_subtype {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {n : ℕ} {φ : Language.set.BoundedFormula Empty n} (hφ : φ.IsDelta0) (xs : Fin n → M) :
    φ.Realize Empty.elim (fun i ↦ (xs i).1) ↔ φ.Realize Empty.elim xs := by
  have h := ZFSet.realize_of_isDelta0 hφ hM Empty.elim xs
  rw [show Subtype.val ∘ (Empty.elim : Empty → M) = Empty.elim from funext (·.elim)] at h
  exact h.symm

private lemma elem_realize_iff {M : ZFClass.{u}} {j : ZFSet.{u} → ZFSet.{u}}
    (hj : ZFClass.IsElementaryEmbedding Set.univ M j) {n : ℕ}
    (φ : Language.set.BoundedFormula Empty n) (xs : Fin n → ZFSet.{u}) :
    φ.Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i ↦ (⟨j (xs i), hj.1 (xs i) trivial⟩ : M)) := by
  have h1 := ZFClass.realize_boundedFormula_univ_iff φ Empty.elim (fun i ↦ ⟨xs i, trivial⟩)
  rw [show Subtype.val ∘ (Empty.elim : Empty → (Set.univ : ZFClass.{u})) = Empty.elim from
    funext (·.elim)] at h1
  exact h1.trans (hj.2 φ _)

private lemma isFunc_iff_isMapInto {d c f : ZFSet.{u}} :
    ZFSet.IsFunc d c f ↔ ZFSet.IsMapInto f d c :=
  ⟨fun ⟨hs, hu⟩ ↦ ⟨⟨fun _ hp ↦ let ⟨a, ha, b, _, h⟩ := ZFSet.mem_prod.mp (hs hp); ⟨a, ha, b, h⟩,
      fun a ha ↦ (hu a ha).exists, fun _ h _ _ h1 h2 ↦ (hu _ h).unique h1 h2⟩,
    fun _ _ _ hp ↦ (ZFSet.pair_mem_prod.mp (hs hp)).2⟩,
   fun ⟨⟨hd, he, hu⟩, hr⟩ ↦ ⟨fun p hp ↦ let ⟨x, hx, y, h⟩ := hd p hp
      h ▸ ZFSet.pair_mem_prod.mpr ⟨hx, hr x hx y (h ▸ hp)⟩,
    fun a ha ↦ let ⟨y, hy⟩ := he a ha; ⟨y, hy, fun y' hy' ↦ hu a ha y' y hy' hy⟩⟩⟩

private lemma sep_mem_of_iff {α uSet Y : ZFSet.{u}} {P : ZFSet.{u} → Prop}
    (hsub : Y ⊆ α) (hYu : Y ∈ uSet) (hiff : ∀ z ∈ α, z ∈ Y ↔ P z) : α.sep P ∈ uSet := by
  rwa [show α.sep P = Y from ZFSet.ext fun z ↦ ⟨fun hz ↦ let ⟨ha, hp⟩ := ZFSet.mem_sep.mp hz
    (hiff z ha).mpr hp, fun hz ↦ ZFSet.mem_sep.mpr ⟨hsub hz, (hiff z (hsub hz)).mp hz⟩⟩]

/-- Press down a regressive choice witness on a `U`-large set to a fixed parameter `η`, yielding a
relation `Q η` that holds on a `U`-large subset of `S`. -/
private lemma exists_mem_of_regressive_pred {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hnorm : (U : Filter κ.ord.ToType).IsNormal) (hκpos : (0 : Ordinal.{u}) < κ.ord)
    {P : κ.ord.ToType → Prop} {Q : κ.ord.ToType → κ.ord.ToType → Prop} {S : Set κ.ord.ToType}
    (hS : S ∈ U) (hreg : ∀ ξ, P ξ → ∃ η < ξ, Q ξ η) (hPS : ∀ ξ ∈ S, P ξ) :
    ∃ η : κ.ord.ToType, {ξ ∈ S | Q ξ η} ∈ U := by
  classical
  let r : κ.ord.ToType → κ.ord.ToType := fun ξ ↦
    if h : P ξ then Classical.choose (hreg ξ h) else mkOrd 0 hκpos
  obtain ⟨η, hη⟩ := U.exists_mem_of_isNormal hnorm (g := r) hS fun ξ hξ ↦ by
    have hP : P ξ := hPS ξ hξ
    simpa only [r, dite_eq_left hP] using (Classical.choose_spec (hreg ξ hP)).1
  refine ⟨η, Filter.mem_of_superset hη fun ξ ⟨hξS, hξr⟩ ↦ ⟨hξS, ?_⟩⟩
  have hP : P ξ := hPS ξ hξS
  have hr_eq : Classical.choose (hreg ξ hP) = η := by
    simpa only [r, dite_eq_left hP] using hξr
  exact hr_eq ▸ (Classical.choose_spec (hreg ξ hP)).2

/-! ### 1. Measurable Cardinals are Weakly Compact and Mahlo -/

namespace Cardinal

/-- **Rowbottom-style 2-partition from a normal ultrafilter**: every measurable cardinal
satisfies the balanced binary partition arrow `κ → (κ)^2_2`. -/
theorem IsMeasurable.partitionArrow_two {κ : Cardinal.{u}} (h : κ.IsMeasurable) :
    PartitionArrow κ κ 2 2 := by
  classical
  -- Step 1: Extract a normal uniform κ-complete ultrafilter U on κ.ord.ToType.
  have hω := h.aleph0_lt
  obtain ⟨U, hnorm, hcomp, hnp⟩ := PaperLib.Cardinal.IsMeasurable.exists_isNormal_ultrafilter h
  have hunif := (PaperLib.Ultrafilter.isKappaComplete_iff_isUniform_of_isNormal hnorm hnp).mp hcomp
  rw [partitionArrow_iff]
  intro X hX c
  obtain ⟨e⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans hX.symm)
  let cOrd (a b : κ.ord.ToType) (_ : a < b) : Fin 2 :=
    c ⟨{e a, e b}, Finset.card_pair (e.injective.ne ‹a < b›.ne)⟩
  -- Step 2: Fix a U-large homogeneous color B(a) for each left endpoint a, then stabilize c₀.
  let S (i : Fin 2) (a : κ.ord.ToType) : Set κ.ord.ToType := {b | ∃ h : a < b, cOrd a b h = i}
  let col (a : κ.ord.ToType) : Fin 2 := if S 0 a ∈ U then 0 else 1
  let B (a : κ.ord.ToType) : Set κ.ord.ToType := if S 0 a ∈ U then S 0 a else S 1 a
  have hB (a) : B a ∈ U := by
    have hS : S 0 a ∪ S 1 a ∈ U := Filter.mem_of_superset (hunif.Ioi_mem_ord_toType hω.le a)
      fun b hb ↦ by
        rcases fin2_cases (cOrd a b hb) with hc | hc
        exacts [.inl ⟨hb, hc⟩, .inr ⟨hb, hc⟩]
    dsimp only [B]
    split_ifs with h0
    · exact h0
    · exact (U.union_mem_iff.mp hS).resolve_left h0
  have hA : {a | col a = 0} ∈ U ∨ {a | col a = 1} ∈ U := U.union_mem_iff.mp
    (Filter.mem_of_superset U.univ_sets fun a _ ↦ by simpa using fin2_cases (col a))
  let c0 : Fin 2 := if {a | col a = 0} ∈ U then 0 else 1
  let A : Set κ.ord.ToType := if {a | col a = 0} ∈ U then {a | col a = 0} else {a | col a = 1}
  have hAU : A ∈ U := by
    dsimp only [A]
    split_ifs with h0
    · exact h0
    · exact hA.resolve_left h0
  -- Step 3: Intersect A with the diagonal intersection of B to get a κ-sized monochromatic set.
  refine ⟨e '' (A ∩ Set.diagInter B),
    (Cardinal.mk_image_eq_of_injOn _ _ e.injective.injOn).trans
      ((hunif.card_eq_of_mem (Filter.inter_mem hAU (hnorm.diagInter_mem hB))).trans
        (Cardinal.mk_ord_toType κ)),
    Set.isMonochromatic_iff.mpr ⟨c0, fun s hs ↦ ?_⟩⟩
  obtain ⟨a, haH, b, hbH, hab, rfl⟩ := pair_of_card_two e hs
  have hqB : b ∈ B a := hbH.2 a hab
  have hcol : cOrd a b hab = col a := by
    dsimp only [B, col] at hqB ⊢
    split_ifs at hqB ⊢ <;> exact hqB.2
  have haA : col a = c0 := by
    have ha := haH.1
    dsimp only [A, c0] at ha ⊢
    split_ifs at ha ⊢ <;> exact ha
  exact hcol.trans haA

/-- **Every measurable cardinal is weakly compact** (`Cardinal.IsMeasurable.isWeaklyCompact`). -/
theorem IsMeasurable.isWeaklyCompact {κ : Cardinal.{u}} (h : κ.IsMeasurable) :
    κ.IsWeaklyCompact :=
  PaperLib.Cardinal.isWeaklyCompact_of_partitionArrow_two h.aleph0_lt h.partitionArrow_two

/-- **Every measurable cardinal is Mahlo** (`Cardinal.IsMeasurable.isMahlo`). -/
theorem IsMeasurable.isMahlo {κ : Cardinal.{u}} (h : κ.IsMeasurable) :
    PaperLib.Cardinal.IsMahlo κ :=
  h.isWeaklyCompact.isMahlo

end Cardinal

/-! ### 2. Normal Measures, Scott Ultrapowers, Concentration, and Scott's Theorem -/

namespace Ultrafilter

section ScottUltrapower

variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)

/-- The identity-ordinal representative `ξ ↦ (toOrd ξ).toZFSet` on `κ.ord.ToType`. -/
@[expose] noncomputable def idOrdFun (κ : Cardinal.{u}) (ξ : κ.ord.ToType) : ZFSet.{u} :=
  ((Ordinal.ToType.mk (o := κ.ord)).symm ξ).1.toZFSet

/-- Function-level unfolding equation for `Ultrafilter.idOrdFun`. -/
theorem idOrdFun_def (κ : Cardinal.{u}) :
    idOrdFun κ = fun ξ : κ.ord.ToType ↦ ((Ordinal.ToType.mk (o := κ.ord)).symm ξ).1.toZFSet :=
  rfl

/-- Pointwise evaluation of `Ultrafilter.idOrdFun`. -/
theorem idOrdFun_apply (κ : Cardinal.{u}) (ξ : κ.ord.ToType) :
    idOrdFun κ ξ = ((Ordinal.ToType.mk (o := κ.ord)).symm ξ).1.toZFSet := rfl

/-- Collapse of `[idOrdFun κ]_U` to `κ.ord.toZFSet` in the Scott ultrapower. -/
theorem ultCollapse_idOrdFun (hnorm : (U : Filter κ.ord.ToType).IsNormal)
    (hcomp : (U : Filter κ.ord.ToType).IsKappaComplete κ)
    (hnp : (U : Filter κ.ord.ToType).IsNonprincipal) (hwf : WellFounded (ultMem U)) :
    ultCollapse U hwf (Quotient.mk (ultSetoid U) (idOrdFun κ)) = κ.ord.toZFSet := by
  classical
  have hω := PaperLib.Ultrafilter.aleph0_lt_of_isNormal_of_isNonprincipal hnorm hnp
  have hunif := (PaperLib.Ultrafilter.isKappaComplete_iff_isUniform_of_isNormal hnorm hnp).mp hcomp
  have hκpos : (0 : Ordinal.{u}) < κ.ord := Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans hω)
  ext z
  constructor
  · -- Members [g]_U ∈_U [idOrdFun κ]_U press down by normality to a fixed η < κ.
    intro hz
    obtain ⟨g, hg, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hz
    have hex : ∀ ξ, g ξ ∈ idOrdFun κ ξ → ∃ η < ξ, g ξ = (toOrd η).toZFSet := fun ξ hξ ↦ by
      obtain ⟨α, hα, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hξ
      exact ⟨mkOrd α (hα.trans (toOrd_lt ξ)), (mkOrd_lt_iff _ ξ).mpr hα, hEq.symm.trans (by simp)⟩
    obtain ⟨η, hη⟩ := exists_mem_of_regressive_pred hnorm hκpos hg hex fun _ hξ ↦ hξ
    have hEq : ultCollapse U hwf (Quotient.mk (ultSetoid U) g) =
        ultEmbed U hwf (toOrd η).toZFSet := by
      rw [ultEmbed_def, ultCollapse_inj, ult_mk_eq]
      exact Filter.mem_of_superset hη fun ξ hξ ↦ hξ.2
    rw [hEq, ultEmbed_toZFSet_eq_self U hwf hcomp (toOrd_lt η)]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt η)
  · -- Conversely, every η < κ.ord lies in π_U([idOrdFun κ]_U) via uniformity.
    intro hz
    obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    rw [← ultEmbed_toZFSet_eq_self U hwf hcomp hη, ultEmbed_def, ultCollapse_mem_iff, ultMem_mk]
    exact Filter.mem_of_superset (hunif.Ioi_mem_ord_toType hω.le (mkOrd η hη)) fun ξ hξ ↦
      Ordinal.toZFSet_mem_toZFSet_iff.mpr ((mkOrd_lt_iff hη ξ).mp hξ)

/-- `κ.ord.toZFSet ∈ ultEmbed U hwf κ.ord.toZFSet` for normal `κ`-complete `U`. -/
theorem ord_toZFSet_mem_ultEmbed (hnorm : (U : Filter κ.ord.ToType).IsNormal)
    (hcomp : (U : Filter κ.ord.ToType).IsKappaComplete κ)
    (hnp : (U : Filter κ.ord.ToType).IsNonprincipal) (hwf : WellFounded (ultMem U)) :
    κ.ord.toZFSet ∈ ultEmbed U hwf κ.ord.toZFSet := by
  have hId := ultCollapse_idOrdFun U hnorm hcomp hnp hwf
  rw [congrArg (· ∈ ultEmbed U hwf κ.ord.toZFSet) hId.symm,
    ultEmbed_def, ultCollapse_mem_iff, ultMem_mk]
  exact Filter.mem_of_superset U.univ_sets fun ξ _ ↦
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt ξ)

/-- The Scott ultrapower embedding `ultEmbed U hwf` has critical point `κ.ord`. -/
theorem hasCriticalPoint_ultEmbed_of_isNormal (hnorm : (U : Filter κ.ord.ToType).IsNormal)
    (hcomp : (U : Filter κ.ord.ToType).IsKappaComplete κ)
    (hnp : (U : Filter κ.ord.ToType).IsNonprincipal) (hwf : WellFounded (ultMem U)) :
    ZFClass.HasCriticalPoint (ultModel U hwf) (ultEmbed U hwf) κ.ord :=
  ⟨isTransitiveClass_ultModel U hwf, isElementaryEmbedding_ultEmbed U hwf,
    fun _ hξ ↦ ultEmbed_toZFSet_eq_self U hwf hcomp hξ,
    ord_toZFSet_mem_ultEmbed U hnorm hcomp hnp hwf⟩

/-- Normal-ultrafilter recovery: `X ∈ U ↔ κ.ord.toZFSet ∈ ultEmbed U hwf (ofOrdinalSub κ.ord X)`. -/
theorem mem_iff_ord_toZFSet_mem_ultEmbed_of_isNormal (hnorm : (U : Filter κ.ord.ToType).IsNormal)
    (hcomp : (U : Filter κ.ord.ToType).IsKappaComplete κ)
    (hnp : (U : Filter κ.ord.ToType).IsNonprincipal) (hwf : WellFounded (ultMem U))
    (X : Set κ.ord.ToType) :
    X ∈ U ↔ κ.ord.toZFSet ∈ ultEmbed U hwf (ZFSet.ofOrdinalSub κ.ord X) := by
  have hId := ultCollapse_idOrdFun U hnorm hcomp hnp hwf
  rw [congrArg (· ∈ ultEmbed U hwf (ZFSet.ofOrdinalSub κ.ord X)) hId.symm,
    ultEmbed_def, ultCollapse_mem_iff, ultMem_mk]
  have hEq : {ξ : κ.ord.ToType | idOrdFun κ ξ ∈ ZFSet.ofOrdinalSub κ.ord X} = X := by
    ext ξ
    simp only [Set.mem_ofPred_eq, idOrdFun_apply, ZFSet.mem_ofOrdinalSub_iff]
    exact ⟨fun ⟨_, hη, h⟩ ↦ toOrd_inj (Ordinal.toZFSet_injective h) ▸ hη, fun hξ ↦ ⟨ξ, hξ, rfl⟩⟩
  rw [hEq]

/-- Closure `${}^\kappa M \subseteq M$` of `ultModel U hwf` under `κ`-sequences. -/
theorem kappa_seq_mem_ultModel_of_isNormal (hnorm : (U : Filter κ.ord.ToType).IsNormal)
    (hcomp : (U : Filter κ.ord.ToType).IsKappaComplete κ)
    (hnp : (U : Filter κ.ord.ToType).IsNonprincipal) (hwf : WellFounded (ultMem U))
    (f : κ.ord.ToType → ZFSet.{u}) (hf : ∀ i, f i ∈ ultModel U hwf) :
    (ZFSet.iUnion fun i : κ.ord.ToType ↦
      {ZFSet.pair ((Ordinal.ToType.mk (o := κ.ord)).symm i).1.toZFSet (f i)}) ∈
      ultModel U hwf := by
  classical
  have hω := PaperLib.Ultrafilter.aleph0_lt_of_isNormal_of_isNonprincipal hnorm hnp
  have hunif := (PaperLib.Ultrafilter.isKappaComplete_iff_isUniform_of_isNormal hnorm hnp).mp hcomp
  have hκpos : (0 : Ordinal.{u}) < κ.ord := Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans hω)
  -- Represent each f i as π_U([gf i]_U) and diagonalize via G(ξ) = {(i, gf i ξ) | i < ξ}.
  let gf (i : κ.ord.ToType) := Classical.choose ((mem_ultModel_iff U hwf).mp (hf i))
  have hgf (i) : ultCollapse U hwf (Quotient.mk (ultSetoid U) (gf i)) = f i :=
    Classical.choose_spec ((mem_ultModel_iff U hwf).mp (hf i))
  let G (ξ : κ.ord.ToType) :=
    ZFSet.iUnion fun i : Set.Iio ξ ↦ {ZFSet.pair (toOrd i.1).toZFSet (gf i.1 ξ)}
  suffices hEq : ultCollapse U hwf (Quotient.mk (ultSetoid U) G) =
      ZFSet.iUnion fun i : κ.ord.ToType ↦ {ZFSet.pair (toOrd i).toZFSet (f i)} from
    hEq ▸ ultCollapse_mem_ultModel U hwf _
  ext z
  simp only [ZFSet.mem_iUnion, ZFSet.mem_singleton]
  constructor
  · intro hz
    obtain ⟨h, hh, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hz
    have hex : ∀ ξ, h ξ ∈ G ξ → ∃ i < ξ, h ξ = ZFSet.pair (toOrd i).toZFSet (gf i ξ) :=
      fun _ hξ ↦ let ⟨i, hi⟩ := ZFSet.mem_iUnion.mp hξ; ⟨i.1, i.2, ZFSet.mem_singleton.mp hi⟩
    obtain ⟨i₀, hi₀⟩ := exists_mem_of_regressive_pred hnorm hκpos hh hex fun _ hξ ↦ hξ
    refine ⟨i₀, ?_⟩
    rw [← hgf i₀, ← ultEmbed_toZFSet_eq_self U hwf hcomp (toOrd_lt i₀),
      ultEmbed_def, ← ultCollapse_pair, ultCollapse_inj, ult_mk_eq]
    exact Filter.mem_of_superset hi₀ fun ξ hξ ↦ hξ.2
  · rintro ⟨i, rfl⟩
    rw [← hgf i, ← ultEmbed_toZFSet_eq_self U hwf hcomp (toOrd_lt i),
      ultEmbed_def, ← ultCollapse_pair, ultCollapse_mem_iff, ultMem_mk]
    exact Filter.mem_of_superset (hunif.Ioi_mem_ord_toType hω.le i) fun ξ hξ ↦
      ZFSet.mem_iUnion.mpr ⟨⟨i, hξ⟩, ZFSet.mem_singleton.mpr rfl⟩

/-- Normal, `κ`-complete, nonprincipal `U` induces a `κ`-supercompact embedding into `ultModel`. -/
theorem isLambdaSupercompactEmbedding_ultModel_of_isNormal
    (hnorm : (U : Filter κ.ord.ToType).IsNormal)
    (hcomp : (U : Filter κ.ord.ToType).IsKappaComplete κ)
    (hnp : (U : Filter κ.ord.ToType).IsNonprincipal) (hwf : WellFounded (ultMem U)) :
    ZFClass.IsLambdaSupercompactEmbedding κ κ (ultModel U hwf) (ultEmbed U hwf) :=
  ⟨isInnerModelZFC_ultModel U hwf, hasCriticalPoint_ultEmbed_of_isNormal U hnorm hcomp hnp hwf,
    ord_toZFSet_mem_ultEmbed U hnorm hcomp hnp hwf,
    kappa_seq_mem_ultModel_of_isNormal U hnorm hcomp hnp hwf⟩

/-- Every subset of `κ.ord.toZFSet` belongs to `ultModel U hwf`. -/
theorem subset_ord_mem_ultModel_of_isKappaComplete
    (hcomp : (U : Filter κ.ord.ToType).IsKappaComplete κ) (hwf : WellFounded (ultMem U))
    {X : ZFSet.{u}} (hX : X ⊆ κ.ord.toZFSet) : X ∈ ultModel U hwf := by
  have hj := isElementaryEmbedding_ultEmbed U hwf
  have hM := isInnerModelZFC_ultModel U hwf
  suffices hinter : ultEmbed U hwf X ∩ κ.ord.toZFSet = X from
    hinter ▸ hM.isInnerModel.isRudimentaryClosed.inter_mem
      (ultEmbed_mem_ultModel U hwf X) (hM.isInnerModel.toZFSet_mem κ.ord)
  ext z
  simp only [ZFSet.mem_inter]
  constructor
  · rintro ⟨hzj, hzκ⟩
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzκ
    rw [← ultEmbed_toZFSet_eq_self U hwf hcomp hξ] at hzj
    exact (hj.map_mem_iff trivial trivial).mp hzj
  · intro hzX
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hX hzX)
    refine ⟨?_, hX hzX⟩
    rw [← ultEmbed_toZFSet_eq_self U hwf hcomp hξ]
    exact (hj.map_mem_iff trivial trivial).mpr hzX

/-- Every subset of `ZFSet.vonNeumann κ.ord` belongs to `ultModel U hwf`. -/
theorem subset_vonNeumann_mem_ultModel_of_isNormal (hnorm : (U : Filter κ.ord.ToType).IsNormal)
    (hcomp : (U : Filter κ.ord.ToType).IsKappaComplete κ)
    (hnp : (U : Filter κ.ord.ToType).IsNonprincipal) (hκ : κ.IsInaccessible)
    (hwf : WellFounded (ultMem U)) {X : ZFSet.{u}} (hX : X ⊆ ZFSet.vonNeumann κ.ord) :
    X ∈ ultModel U hwf := by
  have hj := isElementaryEmbedding_ultEmbed U hwf
  have hω := hκ.aleph0_lt
  have hunif := (PaperLib.Ultrafilter.isKappaComplete_iff_isUniform_of_isNormal hnorm hnp).mp hcomp
  have hlim := Cardinal.isSuccLimit_ord hω.le
  have hκpos : (0 : Ordinal.{u}) < κ.ord := Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans hω)
  -- Show X = π_U([ξ ↦ X ∩ V_ξ]_U) using normality to bound ranks below κ.ord.
  suffices hEq : ultCollapse U hwf (Quotient.mk (ultSetoid U)
      fun ξ : κ.ord.ToType ↦ X ∩ ZFSet.vonNeumann (toOrd ξ)) = X from
    hEq ▸ ultCollapse_mem_ultModel U hwf _
  ext z
  constructor
  · intro hz
    obtain ⟨g, hg, rfl⟩ := (mem_ultCollapse_mk_iff U hwf).mp hz
    have hrank_ex : ∀ ξ, (g ξ).rank < toOrd ξ → ∃ α < ξ, (g ξ).rank ≤ toOrd α := fun ξ hξ ↦
      ⟨mkOrd (g ξ).rank (hξ.trans (toOrd_lt ξ)), (mkOrd_lt_iff _ ξ).mpr hξ,
        by rw [toOrd_mk]⟩
    obtain ⟨α, hα⟩ := exists_mem_of_regressive_pred hnorm hκpos hg hrank_ex
      fun ξ hξ ↦ ZFSet.mem_vonNeumann.mp (ZFSet.mem_inter.mp hξ).2
    have hV_mem : ultCollapse U hwf (Quotient.mk (ultSetoid U) g) ∈
        ZFSet.vonNeumann (toOrd α + 1) := by
      rw [← ultEmbed_eq_self_of_mem_vonNeumann U hwf hcomp hκ
          (ZFSet.vonNeumann_mem_of_lt (hlim.add_one_lt (toOrd_lt α))),
        ultEmbed_def, ultCollapse_mem_iff, ultMem_mk]
      exact Filter.mem_of_superset hα fun ξ hξ ↦
        ZFSet.mem_vonNeumann.mpr (Order.lt_add_one_iff.mpr hξ.2)
    have hmem_jX : ultCollapse U hwf (Quotient.mk (ultSetoid U) g) ∈ ultEmbed U hwf X := by
      rw [ultEmbed_def, ultCollapse_mem_iff, ultMem_mk]
      exact Filter.mem_of_superset hg fun ξ hξ ↦ (ZFSet.mem_inter.mp hξ).1
    rw [← ultEmbed_eq_self_of_mem_vonNeumann U hwf hcomp hκ
      (ZFSet.vonNeumann_subset_of_le (hlim.add_one_lt (toOrd_lt α)).le hV_mem)] at hmem_jX
    exact (hj.map_mem_iff trivial trivial).mp hmem_jX
  · intro hzX
    have hzV := hX hzX
    have hz1 := hlim.add_one_lt (ZFSet.mem_vonNeumann.mp hzV)
    rw [← ultEmbed_eq_self_of_mem_vonNeumann U hwf hcomp hκ hzV,
      ultEmbed_def, ultCollapse_mem_iff, ultMem_mk]
    exact Filter.mem_of_superset (hunif.Ioi_mem_ord_toType hω.le (mkOrd _ hz1))
      fun ξ hξ ↦ ZFSet.mem_inter.mpr ⟨hzX, ZFSet.mem_vonNeumann.mpr
        ((Order.lt_succ z.rank).trans ((mkOrd_lt_iff hz1 ξ).mp hξ))⟩

end ScottUltrapower

section ConcentrationAndScott

/-- Bounded first-order formula expressing that `xs 1` is an uncountable regular cardinal
relative to `xs 0 = ω` (every set-encoded map from `β ∈ xs 1` into `xs 1` is bounded). -/
private def regInitF : Language.set.BoundedFormula Empty 2 :=
  (bvm 0).bdMem (bvm 1) ⊓ isOrdF (bvm 1) ⊓
  (bdAll (bvm 1) ((isMapIntoF (bvm 2) (bvm 3) (bvm 1)).imp (bdEx (bvm 1) (bdAll (bvm 3)
    (bdAll (bvm 1) ((isPairMemF (bvm 5) (bvm 6) (bvm 2)).imp ((bvm 6).bdMem (bvm 4)))))))).all

private lemma isRegularInitial_of_bdd {ξ : Ordinal.{u}}
    (h : regInitF.Realize Empty.elim ![Ordinal.omega0.toZFSet, ξ.toZFSet]) :
    ξ = ξ.card.ord ∧ ξ.card.IsRegular := by
  classical
  simp only [regInitF, BoundedFormula.realize_inf, Term.realize_bdMem, ZFSet.realize_isOrdF_zfSet,
    BoundedFormula.realize_all, BoundedFormula.realize_bdAll, BoundedFormula.realize_imp,
    BoundedFormula.realize_bdEx, ZFSet.realize_isMapIntoF_zfSet, ZFSet.realize_isPairMemF_zfSet,
    ZFSet.relMap_memSymb, Term.realize_var, Sum.elim_inr, Matrix.Fin.snoc_vecCons,
    Matrix.Fin.snoc_vecEmpty, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero',
    Matrix.cons_val_succ'] at h
  rcases h with ⟨⟨hω, _⟩, hbdd⟩
  have hord : ξ.card.ord = ξ := le_antisymm (Cardinal.ord_card_le ξ) (le_of_not_gt fun hlt ↦ by
    obtain ⟨f, hf⟩ := ZFSet.exists_isZFBijection_of_card_eq
      (x := ξ.card.ord.toZFSet) (y := ξ.toZFSet) (by simp [Ordinal.card_toZFSet])
    obtain ⟨γ, hγ, hγb⟩ := hbdd f _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
      (isFunc_iff_isMapInto.mp hf.1)
    obtain ⟨a, ha, hap⟩ := hf.2.2 γ hγ
    exact ZFSet.mem_irrefl _ (hγb a ha γ hγ hap))
  have hωc : ℵ₀ < ξ.card := Cardinal.ord_lt_ord.mp
    (Cardinal.ord_aleph0 ▸ hord.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mp hω)
  refine ⟨hord.symm, hωc.le, le_of_not_gt fun hcof ↦ ?_⟩
  let cofOrd := (Order.cof ξ.ToType).ord
  have hlt : cofOrd < ξ := by
    rw [show cofOrd = (Order.cof ξ.ToType).ord from rfl, ← Ordinal.cof_type, Ordinal.type_toType,
      ← hord]
    exact Cardinal.ord_lt_ord.mpr hcof
  obtain ⟨s, hs_cof, hs_card⟩ := Order.exists_cof_eq ξ.ToType
  obtain ⟨eqv⟩ := Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType, hs_card] : #cofOrd.ToType = #s)
  let fn : Ordinal.{u} → Ordinal.{u} := fun ζ ↦
    if hζ : ζ < cofOrd then toOrd (eqv (mkOrd ζ hζ)).1 else 0
  have hfn : ∀ ζ < cofOrd, fn ζ < ξ := fun ζ hζ ↦ by
    simp only [fn, dite_eq_left hζ]
    exact toOrd_lt (eqv (mkOrd ζ hζ)).1
  obtain ⟨hfunc, hpair⟩ := ZFSet.isFunc_ordinalFuncGraph hfn
  obtain ⟨γ, hγ, hγb⟩ := hbdd (ZFSet.ordinalFuncGraph cofOrd fn) _
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) (isFunc_iff_isMapInto.mp hfunc)
  obtain ⟨γ₀, hγ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγ
  obtain ⟨b, hb, hle⟩ := hs_cof (mkOrd γ₀ hγ₀)
  let a := eqv.symm ⟨b, hb⟩
  have hmem_pair : ZFSet.pair (toOrd a).toZFSet (toOrd b).toZFSet ∈
      ZFSet.ordinalFuncGraph cofOrd fn :=
    (hpair (toOrd a) (toOrd_lt a) (toOrd b) (toOrd_lt b)).mpr (by
      have ha_eq : mkOrd (toOrd a) (toOrd_lt a) = a := toOrd_inj (toOrd_mk (toOrd_lt a))
      simp only [fn, dite_eq_left (toOrd_lt a), ha_eq, a, Equiv.apply_symm_apply])
  exact not_lt_of_ge (by have h1 := toOrd_le_iff.mpr hle; rwa [toOrd_mk] at h1)
    (Ordinal.toZFSet_mem_toZFSet_iff.mp
      (hγb _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt a))
        _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt b)) hmem_pair))

private lemma realize_regInitF_in_model {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hω : ℵ₀ < κ)
    (hωM : Ordinal.omega0.toZFSet ∈ M) (hκM : κ.ord.toZFSet ∈ M) :
    regInitF.Realize Empty.elim (![⟨Ordinal.omega0.toZFSet, hωM⟩, ⟨κ.ord.toZFSet, hκM⟩] :
      Fin 2 → M) := by
  classical
  simp only [regInitF, BoundedFormula.realize_inf, Term.realize_bdMem, BoundedFormula.realize_all,
    BoundedFormula.realize_bdAll, BoundedFormula.realize_imp, BoundedFormula.realize_bdEx,
    ZFClass.relMap_memSymb, Term.realize_var, Sum.elim_inr, Matrix.Fin.snoc_vecCons,
    Matrix.Fin.snoc_vecEmpty, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero',
    Matrix.cons_val_succ']
  refine ⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr hω),
      by rw [← realize_isDelta0_subtype hM (ZFSet.isDelta0_isOrdF _) _,
          ZFSet.realize_isOrdF_zfSet]; exact ZFSet.isOrdinal_toZFSet κ.ord⟩, fun f β hβ hf ↦ ?_⟩
  have hfV := (realize_isDelta0_subtype hM (ZFSet.isDelta0_isMapIntoF _ _ _) _).mpr hf
  rw [ZFSet.realize_isMapIntoF_zfSet] at hfV
  change f.1.IsMapInto β.1 κ.ord.toZFSet at hfV
  obtain ⟨β₀, hβ₀, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp hβ
  rw [← hβEq] at hfV
  have hval (x : β₀.ToType) := (hfV.1.2.1 (toOrd x).toZFSet
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt x))).choose_spec
  let g (x : β₀.ToType) := (Ordinal.mem_toZFSet_iff.mp
    (hfV.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt x)) _ (hval x))).choose
  have hg (x : β₀.ToType) : g x < κ.ord ∧ (g x).toZFSet = _ := (Ordinal.mem_toZFSet_iff.mp
    (hfV.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt x)) _ (hval x))).choose_spec
  let γ := (⨆ x, g x) + 1
  have hβcof : #β₀.ToType < κ.ord.cof := by
    rw [Cardinal.mk_toType, hκ.cof_ord]
    exact Cardinal.lt_ord.mp hβ₀
  have hγ_lt : γ < κ.ord :=
    (Cardinal.isSuccLimit_ord hω.le).add_one_lt (Ordinal.iSup_lt_of_lt_cof hβcof fun x ↦ (hg x).1)
  refine ⟨⟨γ.toZFSet, hM.mem_of_mem hκM (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ_lt)⟩,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ_lt, fun x hx y _ hp ↦ ?_⟩
  have hpV := (realize_isDelta0_subtype hM (ZFSet.isDelta0_isPairMemF _ _ _) _).mpr hp
  rw [ZFSet.realize_isPairMemF_zfSet] at hpV
  obtain ⟨ξ, hξ, hEqx⟩ := Ordinal.mem_toZFSet_iff.mp (hβEq ▸ hx)
  have hy_eq : y.1 = (g (mkOrd ξ hξ)).toZFSet :=
    (hfV.1.2.2 (toOrd (mkOrd ξ hξ)).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt _)) _ _
      (by simpa [hEqx] using hpV) (hval (mkOrd ξ hξ))).trans (hg _).2.symm
  change y.1 ∈ γ.toZFSet
  rw [hy_eq, Ordinal.toZFSet_mem_toZFSet_iff]
  exact (Ordinal.le_iSup g (mkOrd ξ hξ)).trans_lt (Order.lt_succ _)

private def bdMono {n : ℕ} (h c : Language.set.Term (Empty ⊕ Fin n)) :
    Language.set.BoundedFormula Empty n :=
  let cl (pos : Bool) : Language.set.BoundedFormula Empty n :=
    bdAll h (bdAll (ZFSet.liftT h) (((bv (Fin.last n).castSucc).bdMem (ZFSet.lastVar (n + 1))).imp
      (let pm := isPairMemF (bv (Fin.last n).castSucc) (ZFSet.lastVar (n + 1))
        (ZFSet.liftT (ZFSet.liftT c)); if pos then pm else pm.not)))
  cl true ⊔ cl false

private lemma isDelta0_bdMono {n : ℕ} (h c : Language.set.Term (Empty ⊕ Fin n)) :
    (bdMono h c).IsDelta0 :=
  (.sup (.bdAll _ (.bdAll _ (.imp (.mem _ _) (ZFSet.isDelta0_isPairMemF _ _ _))))
    (.bdAll _ (.bdAll _ (.imp (.mem _ _) (ZFSet.isDelta0_isPairMemF _ _ _).not))))

@[simp]
private lemma realize_bdMono {n : ℕ} (h c : Language.set.Term (Empty ⊕ Fin n))
    (xs : Fin n → ZFSet.{u}) : (bdMono h c).Realize Empty.elim xs ↔
      (∀ x ∈ h.realize (Sum.elim Empty.elim xs), ∀ y ∈ h.realize (Sum.elim Empty.elim xs),
        x ∈ y → ZFSet.pair x y ∈ c.realize (Sum.elim Empty.elim xs)) ∨
      (∀ x ∈ h.realize (Sum.elim Empty.elim xs), ∀ y ∈ h.realize (Sum.elim Empty.elim xs),
        x ∈ y → ZFSet.pair x y ∉ c.realize (Sum.elim Empty.elim xs)) := by
  simp [bdMono, ZFSet.realize_isPairMemF_zfSet]

/-- Bounded first-order formula expressing weak compactness (`xs 1` is an uncountable regular
initial ordinal satisfying the binary partition arrow `ξ → (ξ)^2_2`). -/
private def wcFormula : Language.set.BoundedFormula Empty 2 :=
  regInitF ⊓ (isSubsetF (bvm 3) (bvm 1) ⊓
    bdAll (bvm 1) (bdEx (bvm 3) ((bvm 4).bdMem (bvm 5))) ⊓ bdMono (bvm 3) (bvm 2)).ex.all

private lemma realize_wcFormula_liftAt {a b c d : ZFSet.{u}} :
    (wcFormula.liftAt 2 1).Realize Empty.elim ![a, b, c, d] ↔
      wcFormula.Realize Empty.elim ![a, d] := by
  rw [BoundedFormula.realize_liftAt (by omega)]
  exact iff_of_eq (congrArg (wcFormula.Realize Empty.elim)
    (funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)))

private lemma weaklyCompact_of_realize_wcFormula {ξ : Ordinal.{u}}
    (h : wcFormula.Realize Empty.elim ![Ordinal.omega0.toZFSet, ξ.toZFSet]) :
    ξ = ξ.card.ord ∧ ξ.card.IsWeaklyCompact := by
  classical
  have h1 := h
  simp only [wcFormula, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdAll, BoundedFormula.realize_bdEx,
    Term.realize_bdMem, ZFSet.realize_isSubsetF_zfSet, realize_bdMono, ZFSet.relMap_memSymb,
    Term.realize_var, Sum.elim_inr, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    Matrix.cons_val_zero', Matrix.cons_val_succ'] at h1
  obtain ⟨hreg, hpart⟩ := h1
  obtain ⟨hord, hregC⟩ := isRegularInitial_of_bdd hreg
  have hωc : ℵ₀ < ξ.card := by
    simp only [regInitF, BoundedFormula.realize_inf, Term.realize_bdMem, ZFSet.relMap_memSymb,
      Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hreg
    exact Cardinal.ord_lt_ord.mp
      (Cardinal.ord_aleph0 ▸ hord ▸ Ordinal.toZFSet_mem_toZFSet_iff.mp hreg.1.1)
  refine ⟨hord, PaperLib.Cardinal.isWeaklyCompact_of_partitionArrow_two hωc ?_⟩
  rw [Cardinal.partitionArrow_iff]
  intro X hX c
  obtain ⟨e⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType ξ.card).trans hX.symm)
  let C : ZFSet.{u} := (ξ.toZFSet.prod ξ.toZFSet).sep fun z ↦ ∃ a b : ξ.card.ord.ToType,
    ∃ hab : a < b, z = ZFSet.pair (toOrd a).toZFSet (toOrd b).toZFSet ∧
      c ⟨{e a, e b}, Finset.card_pair (e.injective.ne hab.ne)⟩ = 0
  obtain ⟨Hset, ⟨hHsub, hHcof⟩, hmono⟩ := hpart C
  let H : Set ξ.card.ord.ToType := {a | (toOrd a).toZFSet ∈ Hset}
  have hH_cof : IsCofinal H := fun a ↦ by
    obtain ⟨y, hyH, hay⟩ := hHcof _
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((toOrd_lt a).trans_eq hord.symm))
    obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hHsub hyH)
    refine ⟨mkOrd η (hη.trans_eq hord), by simpa [H] using hyH, ?_⟩
    exact (toOrd_lt_iff.mp (by simpa [toOrd] using Ordinal.toZFSet_mem_toZFSet_iff.mp hay)).le
  have hHcard : #H = ξ.card := le_antisymm
    ((Cardinal.mk_set_le H).trans (by rw [Cardinal.mk_ord_toType]))
    (by simpa [← Ordinal.cof_type, Ordinal.type_toType, hregC.cof_ord] using Order.cof_le hH_cof)
  refine ⟨e '' H, by rw [Cardinal.mk_image_eq_of_injOn _ _ e.injective.injOn, hHcard],
    Set.isMonochromatic_iff.mpr ?_⟩
  have step {a b : ξ.card.ord.ToType} (hab : a < b) :
      ZFSet.pair (toOrd a).toZFSet (toOrd b).toZFSet ∈ C ↔
        c ⟨{e a, e b}, Finset.card_pair (e.injective.ne hab.ne)⟩ = 0 := by
    simp only [C, ZFSet.mem_sep, ZFSet.pair_mem_prod, Ordinal.toZFSet_mem_toZFSet_iff]
    refine ⟨fun ⟨_, a', b', _, hEq, hc0⟩ ↦ ?_, fun hc0 ↦
      ⟨⟨(toOrd_lt a).trans_eq hord.symm, (toOrd_lt b).trans_eq hord.symm⟩, a, b, hab, rfl, hc0⟩⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp hEq
    obtain rfl : a = a' := toOrd_inj (Ordinal.toZFSet_injective h1)
    obtain rfl : b = b' := toOrd_inj (Ordinal.toZFSet_injective h2)
    exact hc0
  have mlt {a b : ξ.card.ord.ToType} (hab : a < b) : (toOrd a).toZFSet ∈ (toOrd b).toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt_iff.mpr hab)
  rcases hmono with hpos | hneg
  · exact ⟨0, fun s hs ↦ let ⟨a, haH, b, hbH, hab, hEq⟩ := pair_of_card_two e hs
      hEq ▸ (step hab).mp (hpos _ haH _ hbH (mlt hab))⟩
  · exact ⟨1, fun s hs ↦ let ⟨a, haH, b, hbH, hab, hEq⟩ := pair_of_card_two e hs
      hEq ▸ (fin2_cases _).resolve_left fun h0 ↦ hneg _ haH _ hbH (mlt hab) ((step hab).mpr h0)⟩

/-- **Concentration on weakly compact cardinals**: if `U` is a normal, $\kappa$-complete,
nonprincipal ultrafilter on `κ.ord.ToType`, then
`{x : κ.ord.ToType | let ξ := toOrd x; ξ = ξ.card.ord ∧ ξ.card.IsWeaklyCompact} ∈ U`. -/
theorem isWeaklyCompact_mem_of_isNormal {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
    (hnorm : (U : Filter κ.ord.ToType).IsNormal)
    (hcomp : (U : Filter κ.ord.ToType).IsKappaComplete κ)
    (hnp : (U : Filter κ.ord.ToType).IsNonprincipal) :
    {x : κ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
      ξ = ξ.card.ord ∧ ξ.card.IsWeaklyCompact} ∈ U := by
  classical
  have hω := PaperLib.Ultrafilter.aleph0_lt_of_isNormal_of_isNonprincipal hnorm hnp
  have hκ := PaperLib.Ultrafilter.isMeasurable_of_isNormal_of_isKappaComplete hnorm hcomp hnp
  have hwf := wellFounded_ultMem U hω hcomp
  let S : Set κ.ord.ToType := {x | let ξ := toOrd x; ξ = ξ.card.ord ∧ ξ.card.IsWeaklyCompact}
  rw [mem_iff_ord_toZFSet_mem_ultEmbed_of_isNormal U hnorm hcomp hnp hwf]
  -- Step 1: Express "all ordinals below κ satisfy wcFormula" as a sentence realized in V.
  let φ : Language.set.BoundedFormula Empty 3 :=
    bdAll (bv 1) ((wcFormula.liftAt 2 1).imp ((bv (Fin.last 3)).bdMem (bv (2 : Fin 4))))
  have hV : φ.Realize Empty.elim ![Ordinal.omega0.toZFSet, κ.ord.toZFSet,
    ZFSet.ofOrdinalSub κ.ord S] := by
    simp only [φ, BoundedFormula.realize_bdAll, BoundedFormula.realize_imp, Term.realize_bdMem,
      ZFSet.relMap_memSymb, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    intro z hz hwc
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    rw [show Fin.snoc ![Ordinal.omega0.toZFSet, κ.ord.toZFSet, ZFSet.ofOrdinalSub κ.ord S]
        ξ.toZFSet = ![Ordinal.omega0.toZFSet, κ.ord.toZFSet, ZFSet.ofOrdinalSub κ.ord S,
        ξ.toZFSet] from funext fun i ↦ by fin_cases i <;> rfl, realize_wcFormula_liftAt] at hwc
    refine ZFSet.mem_ofOrdinalSub_iff.mpr ⟨mkOrd ξ hξ, ?_, by simp⟩
    simpa only [Set.mem_ofPred_eq, S, toOrd_mk] using weaklyCompact_of_realize_wcFormula hwc
  -- Step 2: Transfer φ to the ultrapower model M_U and instantiate at κ.ord ∈ j_U(κ.ord).
  have hj := isElementaryEmbedding_ultEmbed U hwf
  have htr := isTransitiveClass_ultModel U hwf
  have hM := (elem_realize_iff hj φ _).mp hV
  simp only [φ, BoundedFormula.realize_bdAll, BoundedFormula.realize_imp, Term.realize_bdMem,
    ZFClass.relMap_memSymb, Matrix.cons_val_one, Matrix.cons_val_zero] at hM
  have hωM := (isInnerModelZFC_ultModel U hwf).isInnerModel.toZFSet_mem Ordinal.omega0
  have hκM := (isInnerModelZFC_ultModel U hwf).isInnerModel.toZFSet_mem κ.ord
  refine hM ⟨κ.ord.toZFSet, hκM⟩ (ord_toZFSet_mem_ultEmbed U hnorm hcomp hnp hwf) ?_
  rw [BoundedFormula.realize_liftAt (by omega)]
  -- Step 3: Verify M_U ⊨ wcFormula(ω, κ.ord) using P(κ) ⊆ M_U and IsMeasurable.partitionArrow_two.
  have hwcM : wcFormula.Realize Empty.elim
      (![⟨Ordinal.omega0.toZFSet, hωM⟩, ⟨κ.ord.toZFSet, hκM⟩] : Fin 2 → ultModel U hwf) := by
    simp only [wcFormula, BoundedFormula.realize_inf, BoundedFormula.realize_all]
    refine ⟨realize_regInitF_in_model htr hκ.isRegular hω hωM hκM, fun C ↦ ?_⟩
    let c : {s : Finset κ.ord.ToType // s.card = 2} → Fin 2 := fun s ↦
      if ∃ a b : κ.ord.ToType, a < b ∧ s.1 = {a, b} ∧
          ZFSet.pair (toOrd a).toZFSet (toOrd b).toZFSet ∈ C.1 then 0 else 1
    obtain ⟨H, hHcard, hHmono⟩ := (Cardinal.partitionArrow_iff.mp hκ.partitionArrow_two)
      κ.ord.ToType (Cardinal.mk_ord_toType κ) c
    obtain ⟨c₀, hc₀⟩ := Set.isMonochromatic_iff.mp hHmono
    let Hset := ZFSet.ofOrdinalSub κ.ord H
    have step {a b : κ.ord.ToType} (hab : a < b) :
        ZFSet.pair (toOrd a).toZFSet (toOrd b).toZFSet ∈ C.1 ↔
          c ⟨{a, b}, Finset.card_pair hab.ne⟩ = 0 := by
      refine ⟨fun hp ↦ ite_eq_left_iff.mpr fun hne ↦ (hne ⟨a, b, hab, rfl, hp⟩).elim, fun hc0 ↦ ?_⟩
      dsimp only [c] at hc0
      split_ifs at hc0 with hex
      · obtain ⟨_, _, hab', hset, hp'⟩ := hex
        obtain ⟨rfl, rfl⟩ := finset_pair_lt_inj hab hab' hset.symm
        exact hp'
      · exact absurd hc0 one_ne_zero
    have hmem_pair {a b : κ.ord.ToType} (haH : a ∈ H) (hbH : b ∈ H) (hab : a < b) :
        c ⟨{a, b}, Finset.card_pair hab.ne⟩ = c₀ := hc₀ _ fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      exact hz.elim (· ▸ haH) (· ▸ hbH)
    have hmonoV : (∀ x ∈ Hset, ∀ y ∈ Hset, x ∈ y → ZFSet.pair x y ∈ C.1) ∨
        (∀ x ∈ Hset, ∀ y ∈ Hset, x ∈ y → ZFSet.pair x y ∉ C.1) := by
      rcases fin2_cases c₀ with rfl | rfl
      · refine .inl fun x hx y hy hxy ↦ ?_
        obtain ⟨a, haH, rfl⟩ := ZFSet.mem_ofOrdinalSub_iff.mp hx
        obtain ⟨b, hbH, rfl⟩ := ZFSet.mem_ofOrdinalSub_iff.mp hy
        have hab := toOrd_lt_iff.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hxy)
        exact (step hab).mpr (hmem_pair haH hbH hab)
      · refine .inr fun x hx y hy hxy hm ↦ ?_
        obtain ⟨a, haH, rfl⟩ := ZFSet.mem_ofOrdinalSub_iff.mp hx
        obtain ⟨b, hbH, rfl⟩ := ZFSet.mem_ofOrdinalSub_iff.mp hy
        have hab := toOrd_lt_iff.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hxy)
        exact one_ne_zero ((hmem_pair haH hbH hab).symm.trans ((step hab).mp hm))
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdAll,
      BoundedFormula.realize_bdEx]
    refine ⟨⟨Hset, subset_ord_mem_ultModel_of_isKappaComplete U hcomp hwf
        (ZFSet.ofOrdinalSub_subset κ.ord H)⟩,
      ⟨(realize_isDelta0_subtype htr (ZFSet.isDelta0_isSubsetF _ _) _).mp
          ((ZFSet.realize_isSubsetF_zfSet _ _ _ _).mpr (ZFSet.ofOrdinalSub_subset κ.ord H)),
        fun a ha ↦ ?_⟩,
      by rwa [← realize_isDelta0_subtype htr (isDelta0_bdMono _ _) _, realize_bdMono]⟩
    change a.1 ∈ κ.ord.toZFSet at ha
    obtain ⟨ξ, hξ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨b, hbH, hab⟩ := isCofinal_of_card_eq hω hHcard (mkOrd ξ hξ)
    refine ⟨⟨(toOrd b).toZFSet,
      htr.mem_of_mem hκM (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt b))⟩,
      ZFSet.mem_ofOrdinalSub_iff.mpr ⟨b, hbH, rfl⟩, ?_⟩
    change a.1 ∈ (toOrd b).toZFSet
    rw [← hEq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((mkOrd_lt_iff hξ b).mp hab)
  have hvec : (Fin.snoc
      (fun i ↦ (⟨ultEmbed U hwf (![Ordinal.omega0.toZFSet, κ.ord.toZFSet,
          ZFSet.ofOrdinalSub κ.ord S] i), hj.1 _ trivial⟩ : ultModel U hwf))
      ⟨κ.ord.toZFSet, hκM⟩ ∘
      fun i : Fin 2 ↦ if (i : ℕ) < 1 then Fin.castAdd 2 i else i.addNat 2) =
      (![⟨Ordinal.omega0.toZFSet, hωM⟩, ⟨κ.ord.toZFSet, hκM⟩] : Fin 2 → ultModel U hwf) := by
    funext i
    fin_cases i
    · exact Subtype.ext (hj.map_omega0_toZFSet htr)
    · rfl
  rwa [hvec]

/-- **Concentration on Mahlo cardinals**: if `U` is a normal, $\kappa$-complete, nonprincipal
ultrafilter on `κ.ord.ToType`, then
`{x : κ.ord.ToType | let ξ := toOrd x; ξ = ξ.card.ord ∧ PaperLib.Cardinal.IsMahlo ξ.card} ∈ U`. -/
theorem isMahlo_mem_of_isNormal {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
    (hnorm : (U : Filter κ.ord.ToType).IsNormal)
    (hcomp : (U : Filter κ.ord.ToType).IsKappaComplete κ)
    (hnp : (U : Filter κ.ord.ToType).IsNonprincipal) :
    {x : κ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
      ξ = ξ.card.ord ∧ PaperLib.Cardinal.IsMahlo ξ.card} ∈ U :=
  Filter.mem_of_superset (isWeaklyCompact_mem_of_isNormal U hnorm hcomp hnp) fun _ hx ↦
    ⟨hx.1, hx.2.isMahlo⟩

/-- First-order formula expressing that `xs 1` is a nonprincipal ultrafilter on `xs 0`. -/
private def uFiltF : Language.set.BoundedFormula Empty 2 :=
  bdAll (bvm 1) (isSubsetF (bvm 2) (bvm 0)) ⊓ bdAll (bvm 1) ((isEmptyF (bvm 2)).not) ⊓
  (bvm 0).bdMem (bvm 1) ⊓
  bdAll (bvm 1) (bdAll (bvm 1) (bdEx (bvm 1) (isInterF (bvm 3) (bvm 2) (bvm 4)))) ⊓
  bdAll (bvm 1) ((isSubsetF (bvm 3) (bvm 0) ⊓ isSubsetF (bvm 2) (bvm 3)).imp
    ((bvm 3).bdMem (bvm 1))).all ⊓
  ((isSubsetF (bvm 2) (bvm 0)).imp ((bvm 2).bdMem (bvm 1) ⊔ bdEx (bvm 1) (bdAll (bvm 0)
    (((bvm 4).bdMem (bvm 3)).iff (((bvm 4).bdMem (bvm 2)).not))))).all ⊓
  bdAll (bvm 0) (bdEx (bvm 1) (bdAll (bvm 0) (((bvm 4).bdMem (bvm 3)).iff
    (((bvm 4).bdEqual (bvm 2)).not))))

private lemma realize_uFiltF {α uSet : ZFSet.{u}} :
    uFiltF.Realize Empty.elim ![α, uSet] ↔
      (∀ A ∈ uSet, A ⊆ α) ∧ (∅ ∉ uSet) ∧ (α ∈ uSet) ∧
      (∀ A ∈ uSet, ∀ B ∈ uSet, A ∩ B ∈ uSet) ∧
      (∀ A ∈ uSet, ∀ B, B ⊆ α → A ⊆ B → B ∈ uSet) ∧
      (∀ X, X ⊆ α → X ∈ uSet ∨ α.sep (· ∉ X) ∈ uSet) ∧
      (∀ ξ ∈ α, α.sep (· ≠ ξ) ∈ uSet) := by
  simp only [uFiltF, BoundedFormula.realize_inf, BoundedFormula.realize_bdAll,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEx, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, Term.realize_bdMem, ZFSet.realize_isSubsetF_zfSet,
    ZFSet.realize_isEmptyF_zfSet, ZFSet.realize_isInterF_zfSet, ZFSet.relMap_memSymb,
    Term.realize_var, Sum.elim_inr, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero', Matrix.cons_val_succ']
  refine ⟨fun ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ ↦ ⟨h1, fun hE ↦ h2 ∅ hE rfl, h3,
      fun A hA B hB ↦ ?_, fun A hA B hB hAB ↦ h5 A hA B ⟨hB, hAB⟩,
      fun X hX ↦ (h6 X hX).imp id fun ⟨Y, hYu, hi⟩ ↦ sep_mem_of_iff (h1 Y hYu) hYu hi,
      fun ξ hξ ↦ let ⟨Y, hYu, hi⟩ := h7 ξ hξ; sep_mem_of_iff (h1 Y hYu) hYu hi⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨⟨⟨⟨⟨⟨h1, fun A hA hE ↦ h2 (hE ▸ hA)⟩, h3⟩,
      fun A hA B hB ↦ ⟨B ∩ A, h4 B hB A hA, rfl⟩⟩, fun A hA B ⟨hB, hAB⟩ ↦ h5 A hA B hB hAB⟩,
      fun X hX ↦ (h6 X hX).imp id fun hS ↦ ⟨_, hS, fun _ hz ↦ by simp [hz]⟩⟩,
      fun ξ hξ ↦ ⟨_, h7 ξ hξ, fun _ hz ↦ by simp [ZFSet.mem_sep, hz]⟩⟩⟩
  obtain ⟨C, hCu, hCE⟩ := h4 A hA B hB
  rwa [show A ∩ B = C from (ZFSet.ext fun z ↦ by simp [ZFSet.mem_inter, and_comm]).trans hCE.symm]

/-- First-order formula expressing that `xs 1` is `xs 0`-complete via set-encoded functions. -/
private def uCompleteF : Language.set.BoundedFormula Empty 2 :=
  bdAll (bvm 0) ((isMapIntoF (bvm 3) (bvm 0) (bvm 2)).imp (bdEx (bvm 2) (bdEx (bvm 1)
    (bdAll (bvm 0) (((bvm 6).bdMem (bvm 5)).iff (isPairMemF (bvm 6) (bvm 4) (bvm 3))))))).all

private lemma realize_uCompleteF {α uSet : ZFSet.{u}} (hsub : ∀ A ∈ uSet, A ⊆ α) :
    uCompleteF.Realize Empty.elim ![α, uSet] ↔ ∀ γ ∈ α, ∀ f : ZFSet.{u}, f.IsMapInto α γ →
      ∃ η ∈ γ, α.sep (fun z ↦ ZFSet.pair z η ∈ f) ∈ uSet := by
  simp only [uCompleteF, BoundedFormula.realize_bdAll, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEx, BoundedFormula.realize_iff,
    Term.realize_bdMem, ZFSet.realize_isMapIntoF_zfSet, ZFSet.realize_isPairMemF_zfSet,
    ZFSet.relMap_memSymb, Term.realize_var, Sum.elim_inr, Matrix.Fin.snoc_vecCons,
    Matrix.Fin.snoc_vecEmpty, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero',
    Matrix.cons_val_succ']
  exact ⟨fun h γ hγ f hf ↦ let ⟨η, hη, Y, hYu, hi⟩ := h γ hγ f hf
      ⟨η, hη, sep_mem_of_iff (hsub Y hYu) hYu hi⟩,
    fun h γ hγ f hf ↦ let ⟨η, hη, hS⟩ := h γ hγ f hf
      ⟨η, hη, _, hS, fun _ hz ↦ by simp [ZFSet.mem_sep, hz]⟩⟩

/-- First-order formula in `Language.set` expressing that `xs 1` is a measurable initial ordinal
relative to `xs 0 = ω`. -/
private def measFormula : Language.set.BoundedFormula Empty 2 :=
  regInitF ⊓ (uFiltF.liftAt 1 0 ⊓ uCompleteF.liftAt 1 0).ex

private lemma realize_measFormula_liftAt {a b c : ZFSet.{u}} :
    (measFormula.liftAt 1 1).Realize Empty.elim ![a, b, c] ↔
      measFormula.Realize Empty.elim ![a, c] := by
  rw [BoundedFormula.realize_liftAt (by omega)]
  exact iff_of_eq (congrArg (measFormula.Realize Empty.elim)
    (funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)))

private lemma realize_measFormula_iff {w0 α : ZFSet.{u}} :
    measFormula.Realize Empty.elim ![w0, α] ↔ regInitF.Realize Empty.elim ![w0, α] ∧
      ∃ uSet : ZFSet.{u}, uFiltF.Realize Empty.elim ![α, uSet] ∧
        uCompleteF.Realize Empty.elim ![α, uSet] := by
  have hl (ψ : Language.set.BoundedFormula Empty 2) (uSet : ZFSet.{u}) :
      (ψ.liftAt 1 0).Realize Empty.elim (Fin.snoc ![w0, α] uSet) ↔
        ψ.Realize Empty.elim ![α, uSet] := by
    rw [BoundedFormula.realize_liftAt (by omega)]
    exact iff_of_eq (congrArg (ψ.Realize Empty.elim) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))
  simp only [measFormula, BoundedFormula.realize_inf, BoundedFormula.realize_ex]
  refine and_congr Iff.rfl (exists_congr fun uSet ↦ ?_)
  rw [hl, hl]

private lemma realize_measFormula_of_isMeasurable {κ : Cardinal.{u}} (hκ : κ.IsMeasurable) :
    measFormula.Realize Empty.elim ![Ordinal.omega0.toZFSet, κ.ord.toZFSet] := by
  obtain ⟨_, _, uSet, _, hsub_pow, hne, huniv, hinter, hsup, hult, hnp, hcomplete⟩ :=
    ZFClass.isModelMeasurable_univ_iff.mpr hκ
  have hr : regInitF.Realize Empty.elim ![Ordinal.omega0.toZFSet, κ.ord.toZFSet] := by
    have hr0 := realize_regInitF_in_model (M := Set.univ) (fun _ _ _ _ ↦ trivial)
      hκ.isRegular hκ.aleph0_lt trivial trivial
    rw [← ZFClass.realize_boundedFormula_univ_iff regInitF Empty.elim] at hr0
    rwa [show Subtype.val ∘ (![⟨Ordinal.omega0.toZFSet, trivial⟩,
        ⟨κ.ord.toZFSet, trivial⟩] : Fin 2 → (Set.univ : ZFClass.{u})) =
        ![Ordinal.omega0.toZFSet, κ.ord.toZFSet] from
        funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)] at hr0
  have hsub : ∀ A ∈ uSet, A ⊆ κ.ord.toZFSet :=
    fun _ hA ↦ ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp (hsub_pow hA)).1
  refine realize_measFormula_iff.mpr ⟨hr, uSet,
    realize_uFiltF.mpr ⟨hsub, hne, huniv, hinter,
      fun A hA B hB hAB ↦ hsup A hA B trivial hB hAB,
      fun X hX ↦ hult X trivial hX,
      fun ξ hξ ↦ by
        obtain ⟨ξ₀, hξ₀, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hξ
        exact hEq ▸ hnp ξ₀ hξ₀⟩,
    (realize_uCompleteF hsub).mpr fun γ hγ f hf ↦ by
      obtain ⟨γ₀, hγ₀, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hγ
      obtain ⟨η, hη, hηU⟩ :=
        hcomplete γ₀ hγ₀ f trivial (isFunc_iff_isMapInto.mpr (hEq ▸ hf))
      exact ⟨η.toZFSet, hEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hη, hηU⟩⟩

private lemma measurable_of_realize_measFormula {α : Ordinal.{u}}
    (h : measFormula.Realize Empty.elim ![Ordinal.omega0.toZFSet, α.toZFSet]) :
    α = α.card.ord ∧ α.card.IsMeasurable := by
  obtain ⟨hreg, uSet, h1, h4⟩ := realize_measFormula_iff.mp h
  obtain ⟨hsub, hne, huniv, hinter, hsup, hult, hnp⟩ := realize_uFiltF.mp h1
  obtain ⟨hcard, _⟩ := isRegularInitial_of_bdd hreg
  have hωα : Ordinal.omega0 < α := by
    simp only [regInitF, BoundedFormula.realize_inf, Term.realize_bdMem, ZFSet.relMap_memSymb,
      Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hreg
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp hreg.1.1
  refine ⟨hcard, ZFClass.isModelMeasurable_univ_iff.mp
    ⟨hcard ▸ hωα, ZFClass.isInnerModelCardinal_ord α.card trivial, uSet, trivial,
    fun A hA ↦ ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr (by rw [← hcard]; exact hsub A hA),
      trivial⟩,
    hne, by rw [← hcard]; exact huniv, hinter,
    fun A hA B _ hB hAB ↦ hsup A hA B (by rw [← hcard] at hB; exact hB) hAB,
    fun X _ hX ↦ by rw [← hcard] at hX ⊢; exact hult X hX,
    fun ξ hξ ↦ by
      rw [← hcard] at hξ ⊢
      exact hnp ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ),
    fun γ hγ f _ hf ↦ by
      rw [← hcard] at hγ hf
      obtain ⟨η, hη, hsep⟩ := (realize_uCompleteF hsub).mp h4 γ.toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ) f (isFunc_iff_isMapInto.mp hf)
      obtain ⟨η₀, hη₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hη
      exact ⟨η₀, hη₀, by rw [← hcard]; exact hsep⟩⟩⟩

end ConcentrationAndScott

end Ultrafilter

namespace Cardinal

/-- Below any measurable cardinal `κ`, the weakly compact cardinals form a stationary set in
`κ.ord.ToType`. -/
theorem IsMeasurable.isStationary_isWeaklyCompact {κ : Cardinal.{u}} (h : κ.IsMeasurable) :
    IsStationary {x : κ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
      ξ = ξ.card.ord ∧ ξ.card.IsWeaklyCompact} := by
  obtain ⟨U, hnorm, hcomp, hnp⟩ := PaperLib.Cardinal.IsMeasurable.exists_isNormal_ultrafilter h
  exact PaperLib.Ultrafilter.isStationary_of_mem_of_isNormal_of_isUniform hnorm
    ((PaperLib.Ultrafilter.isKappaComplete_iff_isUniform_of_isNormal hnorm hnp).mp hcomp) hnp
    (Ultrafilter.isWeaklyCompact_mem_of_isNormal U hnorm hcomp hnp)

/-- Below any measurable cardinal `κ`, the Mahlo cardinals form a stationary set in
`κ.ord.ToType`. -/
theorem IsMeasurable.isStationary_isMahlo {κ : Cardinal.{u}} (h : κ.IsMeasurable) :
    IsStationary {x : κ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
      ξ = ξ.card.ord ∧ PaperLib.Cardinal.IsMahlo ξ.card} := by
  obtain ⟨U, hnorm, hcomp, hnp⟩ := PaperLib.Cardinal.IsMeasurable.exists_isNormal_ultrafilter h
  exact PaperLib.Ultrafilter.isStationary_of_mem_of_isNormal_of_isUniform hnorm
    ((PaperLib.Ultrafilter.isKappaComplete_iff_isUniform_of_isNormal hnorm hnp).mp hcomp) hnp
    (Ultrafilter.isMahlo_mem_of_isNormal U hnorm hcomp hnp)

end Cardinal

namespace ZFSet

/-- **Scott's Theorem** (`V = L` precludes measurable cardinals): if
`ZFSet.constructibleClass.{u} = Set.univ`, then no cardinal `κ : Cardinal.{u}` is measurable. -/
theorem not_isMeasurable_of_constructibleClass_eq_univ
    (hVL : constructibleClass.{u} = Set.univ) (κ : Cardinal.{u}) : ¬ κ.IsMeasurable := by
  intro hκ
  -- Step 1: Pick the least measurable initial ordinal o₀ = κ₀.ord and form its Scott ultrapower.
  let S : Set Ordinal.{u} := {o | o = o.card.ord ∧ o.card.IsMeasurable}
  have hSne : S.Nonempty :=
    ⟨κ.ord, (Cardinal.card_ord κ).symm ▸ rfl, (Cardinal.card_ord κ).symm ▸ hκ⟩
  let o₀ := WellFounded.min wellFounded_lt S hSne
  have ho₀ := WellFounded.min_mem wellFounded_lt S hSne
  let κ₀ := o₀.card
  have hκ₀ord : κ₀.ord = o₀ := ho₀.1.symm
  have hκ₀ : κ₀.IsMeasurable := ho₀.2
  obtain ⟨U, hnorm, hcomp, hnp⟩ := PaperLib.Cardinal.IsMeasurable.exists_isNormal_ultrafilter hκ₀
  have hwf := Ultrafilter.wellFounded_ultMem U hκ₀.aleph0_lt hcomp
  -- Step 2: Since V = L is the smallest inner model, ultModel U hwf = Set.univ.
  have hM_univ : Ultrafilter.ultModel U hwf = Set.univ := Set.eq_univ_iff_forall.mpr fun _ ↦
    constructibleClass_isSmallestInnerModel.2 _
      (Ultrafilter.isInnerModelZFC_ultModel U hwf).isInnerModel (hVL ▸ trivial)
  let e : (Ultrafilter.ultModel U hwf : ZFClass.{u}) ≃[Language.set] ZFSet.{u} :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, hM_univ ▸ trivial⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl,
      map_fun' := by intro _ f; exact f.elim,
      map_rel' := by intro _ R _; cases R; rfl }
  have hj := Ultrafilter.isElementaryEmbedding_ultEmbed U hwf
  have htr := Ultrafilter.isTransitiveClass_ultModel U hwf
  -- Step 3: κ₀.ord < j_U(κ₀.ord) satisfies measFormula in M_U = V, reflecting a smaller witness.
  let xs : Fin 2 → Ultrafilter.ultModel U hwf :=
    ![⟨Ordinal.omega0.toZFSet, hM_univ ▸ trivial⟩,
      ⟨Ultrafilter.ultEmbed U hwf κ₀.ord.toZFSet, hj.1 κ₀.ord.toZFSet trivial⟩]
  let φ : Language.set.BoundedFormula Empty 2 :=
    bdEx (Term.var (Sum.inr 1)) (Ultrafilter.measFormula.liftAt 1 1)
  have hM_ex : φ.Realize Empty.elim xs := by
    simp only [φ, BoundedFormula.realize_bdEx, ZFClass.relMap_memSymb, Term.realize_var,
      Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero, xs]
    refine ⟨⟨κ₀.ord.toZFSet, hM_univ ▸ trivial⟩,
      Ultrafilter.ord_toZFSet_mem_ultEmbed U hnorm hcomp hnp hwf, ?_⟩
    have he := (StrongHomClass.realize_boundedFormula e (Ultrafilter.measFormula.liftAt 1 1)
      (v := Empty.elim) (xs := Fin.snoc xs ⟨κ₀.ord.toZFSet, hM_univ ▸ trivial⟩)).mp
    rw [show (e ∘ Empty.elim : Empty → ZFSet.{u}) = Empty.elim from funext (·.elim),
      show (e ∘ Fin.snoc xs ⟨κ₀.ord.toZFSet, hM_univ ▸ trivial⟩) = ![Ordinal.omega0.toZFSet,
        Ultrafilter.ultEmbed U hwf κ₀.ord.toZFSet, κ₀.ord.toZFSet] from
        funext fun i ↦ by fin_cases i <;> rfl, Ultrafilter.realize_measFormula_liftAt] at he
    exact he (Ultrafilter.realize_measFormula_of_isMeasurable hκ₀)
  have hM_sub : (fun i : Fin 2 ↦ (⟨Ultrafilter.ultEmbed U hwf
      (![Ordinal.omega0.toZFSet, κ₀.ord.toZFSet] i), hj.1 _ trivial⟩ :
      Ultrafilter.ultModel U hwf)) = xs :=
    funext (Fin.forall_fin_two.mpr ⟨Subtype.ext (hj.map_omega0_toZFSet htr), rfl⟩)
  have hV_ex := (elem_realize_iff hj φ ![Ordinal.omega0.toZFSet,
    κ₀.ord.toZFSet]).mpr (hM_sub ▸ hM_ex)
  simp only [φ, BoundedFormula.realize_bdEx, ZFSet.relMap_memSymb, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero] at hV_ex
  obtain ⟨z, hzκ, hzm⟩ := hV_ex
  obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzκ
  rw [show Fin.snoc ![Ordinal.omega0.toZFSet, κ₀.ord.toZFSet] α.toZFSet =
      ![Ordinal.omega0.toZFSet, κ₀.ord.toZFSet, α.toZFSet] from
      funext fun i ↦ by fin_cases i <;> rfl, Ultrafilter.realize_measFormula_liftAt] at hzm
  exact WellFounded.not_lt_min wellFounded_lt S (Ultrafilter.measurable_of_realize_measFormula hzm)
    (hα.trans_eq hκ₀ord)

end ZFSet

namespace Cardinal

/-- **Scott's Theorem** (cardinal form): if `κ.IsMeasurable`, then
`ZFSet.constructibleClass.{u} ≠ Set.univ`. -/
theorem IsMeasurable.constructibleClass_ne_univ {κ : Cardinal.{u}} (hκ : κ.IsMeasurable)
    (hVL : ZFSet.constructibleClass.{u} = Set.univ) : False :=
  ZFSet.not_isMeasurable_of_constructibleClass_eq_univ hVL κ hκ

/-! ### 3. Woodin and Supercompact Hierarchy -/

/-- Below any Woodin cardinal `δ`, the measurable cardinals form a stationary set in
`δ.ord.ToType`. -/
theorem IsWoodin.isStationary_isMeasurable {δ : Cardinal.{u}} (hδ : δ.IsWoodin) :
    IsStationary {x : δ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := δ.ord)).symm x).1
      ξ = ξ.card.ord ∧ ξ.card.IsMeasurable} := by
  classical
  -- Step 1: Assume a club C misses all measurable initial ordinals below δ.
  by_contra hnot
  obtain ⟨C, hC, hdisj⟩ := not_isStationary_iff.mp hnot
  have hex : ∀ ξ < δ.ord, ∃ b ∈ C, ξ < toOrd b := fun ξ hξ ↦ by
    obtain ⟨b, hbC, hle⟩ := hC.isCofinal (mkOrd (ξ + 1) (hδ.isSuccLimit.add_one_lt hξ))
    have h1 : ξ + 1 ≤ toOrd b := by
      have h' := toOrd_le_iff.mpr hle
      rwa [toOrd_mk] at h'
    exact ⟨b, hbC, (Order.lt_add_one_iff.mpr le_rfl).trans_le h1⟩
  -- Step 2: Apply Woodinness to f(ξ) := least element of C strictly above ξ to get a closed κ < δ.
  let f : Ordinal.{u} → Ordinal.{u} := fun ξ ↦
    if hξ : ξ < δ.ord then toOrd (Classical.choose (hex ξ hξ)) else 0
  obtain ⟨κ, hκ, hcl, _, _, _, hc, -⟩ := hδ f fun ξ hξ ↦ by
    simp only [f, dite_eq_left hξ]
    exact toOrd_lt _
  have hκS : mkOrd κ hκ ∈ {x : δ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := δ.ord)).symm x).1
      ξ = ξ.card.ord ∧ ξ.card.IsMeasurable} :=
    ⟨by simp [hc.ord_card_eq], by simpa using hc.isMeasurable_card⟩
  -- Step 3: Closure of κ under f forces C ∩ κ to be unbounded in κ, hence κ ∈ C.
  have hκC : mkOrd κ hκ ∈ C := by
    let D : Set δ.ord.ToType := {c ∈ C | c < mkOrd κ hκ}
    have h0 : (0 : Ordinal.{u}) < δ.ord := pos_of_gt hδ.omega0_lt
    have hDne : D.Nonempty := ⟨Classical.choose (hex 0 h0), (Classical.choose_spec (hex 0 h0)).1,
      toOrd_lt_iff.mp (by simpa [f, h0] using hcl 0 (pos_of_gt hc.omega0_lt))⟩
    refine hC.isLUB_mem (fun c hc ↦ (Set.mem_sep_iff.mp hc).1) hDne
      ⟨fun c hc ↦ (Set.mem_sep_iff.mp hc).2.le, fun y hy ↦ by_contra fun hlt ↦ ?_⟩
    have hyκ : toOrd y < κ := by
      have h' := toOrd_lt_iff.mpr (not_le.mp hlt)
      rwa [toOrd_mk] at h'
    let b := Classical.choose (hex (toOrd y) (hyκ.trans hκ))
    have hbD : b ∈ D := ⟨(Classical.choose_spec (hex (toOrd y) (hyκ.trans hκ))).1, toOrd_lt_iff.mp
      (by simpa [b, f, hyκ.trans hκ] using hcl (toOrd y) hyκ)⟩
    exact not_le_of_gt (toOrd_lt_iff.mp (Classical.choose_spec (hex (toOrd y) (hyκ.trans hκ))).2)
      (hy hbD)
  exact Set.disjoint_left.mp hdisj hκS hκC

/-- **Every Woodin cardinal is Mahlo** (`Cardinal.IsWoodin.isMahlo`). -/
theorem IsWoodin.isMahlo {δ : Cardinal.{u}} (hδ : δ.IsWoodin) : PaperLib.Cardinal.IsMahlo δ :=
  PaperLib.Cardinal.isMahlo_iff.mpr ⟨hδ.isStrongLimit,
    PaperLib.Cardinal.isWeaklyMahlo_iff.mpr ⟨hδ.aleph0_lt, hδ.isRegular,
      hδ.isStationary_isMeasurable.mono fun _ hx ↦
        PaperLib.Ordinal.isRegularInitial_iff.mpr ⟨hx.1, hx.2.isRegular⟩⟩⟩

/-- **Characterization of $\kappa$-supercompactness at $\lambda = \kappa$**: a cardinal $\kappa$
is $\kappa$-supercompact if and only if $\kappa$ is measurable. -/
theorem isLambdaSupercompact_self_iff_isMeasurable {κ : Cardinal.{u}} :
    κ.IsLambdaSupercompact κ ↔ κ.IsMeasurable := by
  refine ⟨fun h ↦ h.isMeasurable, fun h ↦ ?_⟩
  have hω : ℵ₀ < κ := h.aleph0_lt
  obtain ⟨U, hnorm, hcomp, hnp⟩ := PaperLib.Cardinal.IsMeasurable.exists_isNormal_ultrafilter h
  have hunif := (PaperLib.Ultrafilter.isKappaComplete_iff_isUniform_of_isNormal hnorm hnp).mp hcomp
  let ι : κ.ord.ToType → SmallSubsets κ κ := fun x ↦ ⟨Set.Iio x, card_Iio_ord_toType_lt x⟩
  refine ⟨hω, le_rfl, U.map ι, Ultrafilter.coe_map ι U ▸ Ultrafilter.isKappaComplete_map hcomp ι,
    fun a ↦ Ultrafilter.mem_map.mpr (by simpa [ι, Set.Ioi] using hunif.Ioi_mem_ord_toType hω.le a),
    fun A hA ↦ Ultrafilter.mem_map.mpr ((show ι ⁻¹' smallSubsetsDiagInter A =
      Set.diagInter fun a ↦ ι ⁻¹' A a from by
        ext x; simp [ι, mem_smallSubsetsDiagInter_iff, Set.mem_diagInter_iff]) ▸
      hnorm.diagInter_mem fun a ↦ hA a)⟩

/-- Every supercompact cardinal is weakly compact. -/
theorem IsSupercompact.isWeaklyCompact {κ : Cardinal.{u}} (hκ : κ.IsSupercompact) :
    κ.IsWeaklyCompact :=
  hκ.isMeasurable.isWeaklyCompact

/-- Every supercompact cardinal is Mahlo. -/
theorem IsSupercompact.isMahlo {κ : Cardinal.{u}} (hκ : κ.IsSupercompact) :
    PaperLib.Cardinal.IsMahlo κ :=
  hκ.isMeasurable.isMahlo

/-- Sharpness witness: `ℵ₁` is not a Woodin cardinal. -/
theorem not_isWoodin_aleph_one : ¬ IsWoodin (Cardinal.aleph.{u} 1) := by
  simpa only [Cardinal.succ_aleph0] using not_isWoodin_succ (ℵ₀ : Cardinal.{u})

/-- Sharpness witness: `ℵ₀` is not `ℵ₀`-supercompact. -/
theorem not_isLambdaSupercompact_self_aleph0 : ¬ IsLambdaSupercompact (ℵ₀ : Cardinal.{u}) ℵ₀ :=
  fun h ↦ not_isMeasurable_aleph0 (isLambdaSupercompact_self_iff_isMeasurable.mp h)

/-- Sharpness witness: `ℵ₁` is not `ℵ₁`-supercompact. -/
theorem not_isLambdaSupercompact_self_aleph_one :
    ¬ IsLambdaSupercompact (Cardinal.aleph.{u} 1) (Cardinal.aleph.{u} 1) :=
  fun h ↦ not_isMeasurable_aleph_one (isLambdaSupercompact_self_iff_isMeasurable.mp h)

end Cardinal

namespace Ultrafilter

/-- Concrete evaluation of `idOrdFun` at the minimal ordinal index `0` for `κ > 0`. -/
theorem idOrdFun_mkOrd_zero_of_pos {κ : Cardinal.{u}} (hκ : 0 < κ) :
    idOrdFun κ (Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr hκ⟩) = ∅ := by
  simp [idOrdFun_apply]

end Ultrafilter
