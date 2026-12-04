/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.IteratedProperForcing.ForcingProps

import PaperLib.SetTheory.IteratedProperForcing.ModelRelativize

/-!
# Hereditarily `< θ` Sets $H_\theta^V$ and $\mathrm{ZFC}^-$ Closure

For a transitive $\mathrm{ZFC}$-model class `V` and a $V$-regular cardinal $\theta > \omega$, this
module defines the class $H_\theta^V$ (`ZFClass.modelHereditarilyLT V θ`) of sets in `V` whose
transitive closure has internal $V$-cardinality strictly less than $\theta$, and establishes its
transitivity, regularity criterion, $\mathrm{ZFC}^-$ closure (rudimentary closure, closure under
transitive closure, and full first-order Comprehension), and internal definability of $H_\theta^V$
and $\Vdash_{H_\theta^V}$ inside `V`, together with the Tarski–Vaught test for inclusion embeddings.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ZFClass.modelHereditarilyLT`: the class
  $H_\theta^V = \{x \in V \mid |\mathrm{trcl}\{x\}|^V < \theta\}$.

## Main results

* `ZFClass.isElementaryEmbedding_id_of_tarskiVaught`: Tarski–Vaught test for inclusion embeddings.
* `ZFClass.IsZFCModel.isTransitiveClass_modelHereditarilyLT`: transitivity of $H_\theta^V$.
* `ZFClass.IsZFCModel.empty_mem_modelHereditarilyLT`: $\emptyset \in H_\theta^V$ for $\theta > 1$.
* `ZFClass.IsZFCModel.toZFSet_mem_modelHereditarilyLT_iff`: characterization
  $\alpha \in H_\theta^V \leftrightarrow \alpha < \theta$.
* `ZFClass.IsZFCModel.not_mem_modelHereditarilyLT_self`: negative witness
  $\theta \notin H_\theta^V$.
* `ZFClass.IsZFCModel.subset_modelHereditarilyLT_mem_of_modelCard_lt`: regularity criterion
  $x \in V \wedge x \subseteq H_\theta^V \wedge |x|^V < \theta \implies x \in H_\theta^V$.
* `ZFClass.IsZFCModel.subset_mem_modelHereditarilyLT`: downward closure under subsets in `V`.
* `ZFClass.IsZFCModel.isRudimentaryClosed_modelHereditarilyLT`,
  `ZFClass.IsZFCModel.trcl_mem_modelHereditarilyLT`, and
  `ZFClass.IsZFCModel.satisfiesComprehension_modelHereditarilyLT`: $\mathrm{ZFC}^-$ closure.
* `ZFClass.IsZFCModel.mDef_mem_modelHereditarilyLT` and
  `ZFClass.IsZFCModel.mDef_pfaForces_modelHereditarilyLT`: definability of $H_\theta^V$ and
  $\Vdash_{H_\theta^V}$ inside `V`.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, Amsterdam,
  1980, ISBN 978-0-444-85401-8, Zbl 0443.03021.
* Saharon Shelah, *Proper and Improper Forcing*, 2nd ed., Springer-Verlag, Berlin, 1998,
  doi:10.1007/978-3-662-12831-2, ISBN 978-3-540-51700-9.
-/

public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language Order Ordinal

namespace ZFClass

/-! ### 1. Tarski–Vaught Criterion for Inclusion Embeddings -/

section TarskiVaught

/-- **Tarski–Vaught test** for an inclusion elementary embedding `IsElementaryEmbedding M N id`. -/
theorem isElementaryEmbedding_id_of_tarskiVaught {M N : ZFClass.{u}} (hsub : M ⊆ N)
    (htv : ∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty (n + 1)) (xs : Fin n → M),
      (∃ y : N, φ.Realize Empty.elim (Fin.snoc (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : N)) y)) →
      ∃ y : M, φ.Realize Empty.elim
        (Fin.snoc (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : N)) (⟨y.1, hsub y.2⟩ : N))) :
    IsElementaryEmbedding M N id := by
  have hval : ∀ {k : ℕ} (xs : Fin k → M) (t : Language.set.Term (Empty ⊕ Fin k)),
      (t.realize (Sum.elim Empty.elim (fun i ↦ (⟨id (xs i).1, hsub (xs i).2⟩ : N)))).1 =
        (t.realize (Sum.elim Empty.elim xs)).1 := by
    intro k xs t
    cases t with
    | var i => cases i with | inl e => exact e.elim | inr j => rfl
    | func f _ => exact Empty.elim f
  refine ⟨fun x hx ↦ hsub hx, ?_⟩
  intro n φ
  induction φ with
  | falsum => intro _; rfl
  | equal t1 t2 =>
    intro xs
    simp only [BoundedFormula.Realize, Subtype.ext_iff, hval xs]
  | rel R ts =>
    intro xs
    cases R
    change ((ts 0).realize (Sum.elim Empty.elim xs)).1 ∈
        ((ts 1).realize (Sum.elim Empty.elim xs)).1 ↔
      ((ts 0).realize (Sum.elim Empty.elim (fun i ↦ (⟨id (xs i).1, hsub (xs i).2⟩ : N)))).1 ∈
        ((ts 1).realize (Sum.elim Empty.elim (fun i ↦ (⟨id (xs i).1, hsub (xs i).2⟩ : N)))).1
    simp only [hval xs]
  | imp φ1 φ2 ih1 ih2 =>
    intro xs
    simp only [BoundedFormula.realize_imp, ih1 xs, ih2 xs]
  | all ψ ih =>
    intro xs
    simp only [BoundedFormula.realize_all]
    have hsnoc : ∀ y : M,
        (fun i ↦ (⟨id (Fin.snoc (α := fun _ ↦ M) xs y i).1,
          hsub (Fin.snoc (α := fun _ ↦ M) xs y i).2⟩ : N)) =
          Fin.snoc (α := fun _ ↦ N)
            (fun i ↦ (⟨id (xs i).1, hsub (xs i).2⟩ : N)) (⟨y.1, hsub y.2⟩ : N) := by
      intro y; ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc]
    constructor
    · intro hM yN
      by_contra hnot
      have hex : ∃ y : N, ψ.not.Realize Empty.elim
          (Fin.snoc (fun i ↦ (⟨(xs i).1, hsub (xs i).2⟩ : N)) y) := ⟨yN, hnot⟩
      obtain ⟨yM, hyM⟩ := htv ψ.not xs hex
      have hψ := (ih (Fin.snoc xs yM)).mp (hM yM)
      rw [hsnoc yM] at hψ
      exact hyM hψ
    · intro hN yM
      refine (ih (Fin.snoc xs yM)).mpr ?_
      rw [hsnoc yM]
      exact hN ⟨yM.1, hsub yM.2⟩

end TarskiVaught

/-! ### 2. The Class $H_\theta^V$ and $\mathrm{ZFC}^-$ Closure -/

section HereditarilyLT

/-- The class $H_\theta^V = \{x \in V \mid |\mathrm{trcl}\{x\}|^V < \theta\}$ of sets hereditarily
of $V$-cardinality strictly less than $\theta$. -/
@[expose] def modelHereditarilyLT (V : ZFClass.{u}) (θ : Ordinal.{u}) : ZFClass.{u} :=
  {x : ZFSet.{u} | x ∈ V ∧ V.modelCard (ZFSet.trcl {x}) < θ}

/-- Definitional formula for `ZFClass.modelHereditarilyLT`. -/
theorem modelHereditarilyLT_def (V : ZFClass.{u}) (θ : Ordinal.{u}) :
    V.modelHereditarilyLT θ = {x : ZFSet.{u} | x ∈ V ∧ V.modelCard (ZFSet.trcl {x}) < θ} := rfl

/-- Membership characterization for `ZFClass.modelHereditarilyLT`. -/
@[simp, grind =]
theorem mem_modelHereditarilyLT_iff {V : ZFClass.{u}} {θ : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ V.modelHereditarilyLT θ ↔ x ∈ V ∧ V.modelCard (ZFSet.trcl {x}) < θ := Iff.rfl

/-- Every element of $H_\theta^V$ belongs to `V`. -/
theorem modelHereditarilyLT_subset (V : ZFClass.{u}) (θ : Ordinal.{u}) :
    V.modelHereditarilyLT θ ⊆ V := fun _ hx ↦ hx.1

/-- $H_\theta^V$ is transitive whenever `V` is a transitive $\mathrm{ZFC}$-model class. -/
theorem IsZFCModel.isTransitiveClass_modelHereditarilyLT {V : ZFClass.{u}} (hV : V.IsZFCModel)
    (θ : Ordinal.{u}) : (V.modelHereditarilyLT θ).IsTransitiveClass := by
  let hzf := hV.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  intro x hx y hyx
  have hxV : x ∈ V := hx.1
  have hyV : y ∈ V := htr.mem_of_mem hxV hyx
  have hsub : ZFSet.trcl {y} ⊆ ZFSet.trcl {x} :=
    ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_trcl {x}) fun z hz ↦ by
      rw [ZFSet.mem_singleton.mp hz]
      exact ZFSet.isTransitive_trcl {x} x
        (ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl)) hyx
  have hle : V.modelCard (ZFSet.trcl {y}) ≤ V.modelCard (ZFSet.trcl {x}) :=
    hV.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem hyV))
      (hzf.trcl_mem (hrud.singleton_mem hxV)) hsub
  exact ⟨hyV, hle.trans_lt hx.2⟩

private lemma subset_trcl_singleton (x : ZFSet.{u}) : x ⊆ ZFSet.trcl {x} := fun _ hz ↦
  ZFSet.isTransitive_trcl {x} x (ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl)) hz

private lemma toZFSet_one : (1 : Ordinal.{u}).toZFSet = {∅} := by
  rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, Ordinal.toZFSet_add_one,
    Ordinal.toZFSet_zero]
  ext z; simp

private lemma IsZFCModel.isInnerModelCardinal_natCast {V : ZFClass.{u}} (hV : V.IsZFCModel)
    (n : ℕ) : V.IsInnerModelCardinal (n : Ordinal.{u}) :=
  Cardinal.ord_natCast n ▸ isInnerModelCardinal_ord n
    (Cardinal.ord_natCast n ▸ hV.isZFModel.ord_mem_of_lt
      (Ordinal.natCast_lt_omega0 n) hV.isZFModel.pfa_omega0_mem)

private lemma IsZFCModel.isInnerModelCardinal_max_omega0 {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {κ : Ordinal.{u}} (hκCard : V.IsInnerModelCardinal κ) :
    V.IsInnerModelCardinal (max Ordinal.omega0 κ) := by
  rcases le_total Ordinal.omega0 κ with h | h
  · rwa [max_eq_right h]
  · rw [max_eq_left h]; exact hV.isInnerModelCardinal_omega0

private lemma IsZFCModel.modelCard_toZFSet_mono {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {α β : Ordinal.{u}} (hαβ : α ≤ β) (hαV : α.toZFSet ∈ V) (hβV : β.toZFSet ∈ V) :
    V.modelCard α.toZFSet ≤ V.modelCard β.toZFSet :=
  hV.modelCard_le_of_subset hαV hβV fun _ hz ↦ by
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγ.trans_le hαβ)

/-- `∅` belongs to $H_\theta^V$ for every ordinal $\theta > 1$. -/
theorem IsZFCModel.empty_mem_modelHereditarilyLT {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθ : 1 < θ) : (∅ : ZFSet.{u}) ∈ V.modelHereditarilyLT θ := by
  let hzf := hV.isZFModel; let hrud := hzf.isRudimentaryClosed
  have htr : ZFSet.trcl ({∅} : ZFSet.{u}) = {∅} := by
    rw [trcl_singleton_of_isTransitive fun _ hy _ _ ↦ (ZFSet.notMem_empty _ hy).elim]
    ext z; simp
  refine ⟨hrud.empty_mem, ?_⟩
  rw [htr]
  have hle : V.modelCard ({∅} : ZFSet.{u}) ≤ 1 := by
    have h1 : V.IsInnerModelCardinal 1 := by
      simpa using hV.isInnerModelCardinal_natCast 1
    have hbij : ZFSet.IsZFBijection (1 : Ordinal.{u}).toZFSet ({∅} : ZFSet.{u})
        {ZFSet.pair ∅ ∅} := by
      rw [toZFSet_one]
      refine ⟨⟨fun p hp ↦ by
          rw [ZFSet.mem_singleton.mp hp]; exact ZFSet.pair_mem_prod.mpr ⟨by simp, by simp⟩,
        fun a ha ↦ by
          rw [ZFSet.mem_singleton.mp ha]
          exact ⟨∅, ZFSet.mem_singleton.mpr rfl,
            fun b hb ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hb)).2⟩⟩,
        fun a₁ ha₁ a₂ ha₂ _ _ _ ↦ (ZFSet.mem_singleton.mp ha₁).trans
          (ZFSet.mem_singleton.mp ha₂).symm,
        fun b hb ↦ by
          rw [ZFSet.mem_singleton.mp hb]
          exact ⟨∅, ZFSet.mem_singleton.mpr rfl, ZFSet.mem_singleton.mpr rfl⟩⟩
    exact (hV.modelCard_eq_of_bijection (hrud.singleton_mem hrud.empty_mem) h1
      (hrud.singleton_mem (hrud.pair_mem hrud.empty_mem hrud.empty_mem)) hbij).le
  exact hle.trans_lt hθ

/-- Characterization $\alpha \in H_\theta^V \leftrightarrow \alpha < \theta$ for a $V$-cardinal
$\theta > \omega$. -/
theorem IsZFCModel.toZFSet_mem_modelHereditarilyLT_iff {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ) (hω : Ordinal.omega0 < θ)
    (α : Ordinal.{u}) : α.toZFSet ∈ V.modelHereditarilyLT θ ↔ α < θ := by
  let hzf := hV.isZFModel
  constructor
  · rintro ⟨hαV, hcard⟩
    by_contra! hθα
    have hsub : θ.toZFSet ⊆ ZFSet.trcl {α.toZFSet} := fun z hz ↦ by
      obtain ⟨β, hβθ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      exact subset_trcl_singleton α.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβθ.trans_le hθα))
    have hle : θ ≤ V.modelCard (ZFSet.trcl {α.toZFSet}) := by
      rw [← hV.modelCard_toZFSet_of_isInnerModelCardinal hθCard]
      exact hV.modelCard_le_of_subset hθCard.1
        (hzf.trcl_mem (hzf.isRudimentaryClosed.singleton_mem hαV)) hsub
    exact not_lt_of_ge hle hcard
  · intro hαθ
    have hαV : α.toZFSet ∈ V := hzf.ord_mem_of_lt hαθ hθCard.1
    have htr : ZFSet.trcl {α.toZFSet} = {α.toZFSet} ∪ α.toZFSet :=
      trcl_singleton_of_isTransitive fun x hx y hyx ↦ by
        obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        obtain ⟨γ, hγβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hyx
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγβ.trans hβα)
    have hle_α : V.modelCard α.toZFSet ≤ α := hV.modelCard_toZFSet_le hαV
    have hα_lt_θ : V.modelCard α.toZFSet < θ := hle_α.trans_lt hαθ
    obtain ⟨κ, _, hκCard, e, heM, he⟩ := hzf.pfa_exists_card_bij hαV
    have hcard_eq : V.modelCard α.toZFSet = κ :=
      hV.modelCard_eq_of_bijection hαV hκCard heM he
    have hmaxCard := hV.isInnerModelCardinal_max_omega0 hκCard
    have hmax_lt : max Ordinal.omega0 κ < θ := max_lt hω (hcard_eq ▸ hα_lt_θ)
    refine ⟨hαV, ?_⟩
    rw [htr]
    exact (hV.modelCard_union_le (hzf.isRudimentaryClosed.singleton_mem hαV) hαV
      (le_max_left _ _) hmaxCard
      (hV.modelCard_singleton_le hαV (le_max_left _ _) hmaxCard)
      (hcard_eq ▸ le_max_right _ _)).trans_lt hmax_lt

/-- Negative witness: $\theta \notin H_\theta^V$ for every $V$-cardinal $\theta > \omega$. -/
theorem IsZFCModel.not_mem_modelHereditarilyLT_self {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ) (hω : Ordinal.omega0 < θ) :
    θ.toZFSet ∉ V.modelHereditarilyLT θ := by
  rw [hV.toZFSet_mem_modelHereditarilyLT_iff hθCard hω]
  exact lt_irrefl θ

/-- Helper: `UniformDef` characterizing `t = ZFSet.trcl x` in any transitive class closed under
`ZFSet.trcl`. -/
private theorem uDef_isTrcl :
    UniformDef (fun C : ZFClass.{u} ↦ C.IsTransitiveClass ∧ ∀ x : C, ZFSet.trcl x.1 ∈ C) 2
      (fun _ xs ↦ (xs 1).1 = ZFSet.trcl (xs 0).1) := by
  refine UniformDef.congr (fun C hC xs ↦ ?_) <|
    ((uDef_isTransitive.mono fun _ h ↦ h.1).relabel ![1]).and <|
    ((uDef_sub.mono fun _ h ↦ h.1).relabel ![0, 1]).and <|
    UniformDef.all ((((uDef_isTransitive.mono fun _ h ↦ h.1).relabel ![0]).and
      ((uDef_sub.mono fun _ h ↦ h.1).relabel ![1, 0])).imp
      ((uDef_sub.mono fun _ h ↦ h.1).relabel ![2, 0]))
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_⟩
  · intro h; rw [h]
    exact ⟨ZFSet.isTransitive_trcl _, ZFSet.subset_trcl _,
      fun T hT ↦ ZFSet.trcl_subset_of_isTransitive hT.1 hT.2⟩
  · rintro ⟨htr, hsub, hmin⟩
    exact ZFSet.ext fun z ↦
      ⟨fun hz ↦ hmin ⟨ZFSet.trcl (xs 0).1, hC.2 (xs 0)⟩
        ⟨ZFSet.isTransitive_trcl _, ZFSet.subset_trcl _⟩ hz,
       fun hz ↦ ZFSet.trcl_subset_of_isTransitive htr hsub hz⟩

/-- Helper: `V.ModelDef 2` characterizing `t = ZFSet.trcl {x}`. -/
private theorem IsZFCModel.mDef_isTrclSingleton {V : ZFClass.{u}} (hV : V.IsZFCModel) :
    V.ModelDef 2 fun xs ↦ (xs 1).1 = ZFSet.trcl {(xs 0).1} := by
  let hzf := hV.isZFModel; let htr := hzf.isTransitiveClass
  let hrud := hzf.isRudimentaryClosed
  have hzfTrcl : V.IsTransitiveClass ∧ ∀ z : V, ZFSet.trcl z.1 ∈ V :=
    ⟨htr, fun z ↦ hzf.trcl_mem z.2⟩
  refine ModelDef.congr (fun xs ↦ ?_) <|
    ModelDef.ex (((uDef_isUpair.toModelDef htr).relabel ![1, 1, 0]).and <|
      ((uDef_isTrcl.toModelDef hzfTrcl).relabel ![0, 2]))
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun ht ↦ ?_, fun ⟨s, hs, ht⟩ ↦ ?_⟩
  · have hsing : ({(xs 0).1} : ZFSet.{u}) = {(xs 0).1, (xs 0).1} := by ext z; simp
    exact ⟨⟨{(xs 0).1}, hrud.singleton_mem (xs 0).2⟩, hsing, ht⟩
  · have hs' : s.1 = {(xs 0).1} := by rw [hs]; ext z; simp
    exact hs' ▸ ht

/-- Helper: `V.ModelDef 2` characterizing `c = (V.modelCard a).toZFSet`. -/
private theorem IsZFCModel.mDef_isModelCard {V : ZFClass.{u}} (hV : V.IsZFCModel) :
    V.ModelDef 2 fun xs ↦ (xs 1).1 = (V.modelCard (xs 0).1).toZFSet := by
  let hzf := hV.isZFModel; let htr := hzf.isTransitiveClass
  refine ModelDef.congr (fun xs ↦ ?_) <|
    ((uDef_isOrd.toModelDef htr).relabel ![1]).and <|
    (ModelDef.all ((ModelDef.of_mem 0 2).imp <|
      ModelDef.not (ModelDef.ex ((uDef_isBij.toModelDef htr).relabel ![1, 3, 0])))).and <|
    ModelDef.ex ((uDef_isBij.toModelDef htr).relabel ![2, 1, 0])
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · intro h; rw [h]
    obtain ⟨hC, f, hfV, hf⟩ := hV.modelCard_spec (xs 0).2
    refine ⟨ZFSet.isOrdinal_toZFSet _, fun b hb ↦ ?_, ⟨f, hfV⟩, hf⟩
    obtain ⟨β, hβ, hbEq⟩ := Ordinal.mem_toZFSet_iff.mp hb
    rintro ⟨g, hg⟩
    exact hC.2 β hβ ⟨g.1, g.2, hbEq ▸ hg⟩
  · rintro ⟨hOrd, hmin, f, hf⟩
    have hγEq : (xs 1).1.rank.toZFSet = (xs 1).1 := hOrd.toZFSet_rank_eq
    have hxs1V : (xs 1).1.rank.toZFSet ∈ V := by rw [hγEq]; exact (xs 1).2
    have hγCard : V.IsInnerModelCardinal (xs 1).1.rank := ⟨hxs1V, fun β hβ ⟨g, hgV, hg⟩ ↦
      hmin ⟨β.toZFSet, hzf.ord_mem_of_lt hβ hxs1V⟩
        (by convert Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ using 1; exact hγEq.symm)
        ⟨⟨g, hgV⟩, by convert hg using 1; exact hγEq.symm⟩⟩
    have hf' : (xs 1).1.rank.toZFSet.IsZFBijection (xs 0).1 f.1 := by
      convert hf using 1
    exact hγEq.symm.trans (congrArg Ordinal.toZFSet
      (hV.modelCard_eq_of_bijection (xs 0).2 hγCard f.2 hf').symm)

private lemma IsZFCModel.modelCard_replacement_le {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {x Img : ZFSet.{u}} (hxV : x ∈ V) (hImgV : Img ∈ V) (F : ZFSet.{u} → ZFSet.{u})
    (hFV : ∀ y ∈ x, F y ∈ V)
    (hRdef : V.ModelDef 2 fun xs ↦ (xs 0).1 ∈ x ∧ (xs 1).1 = F (xs 0).1)
    (hImg : ∀ z, z ∈ Img ↔ ∃ y ∈ x, z = F y) :
    V.modelCard Img ≤ V.modelCard x := by
  let hzf := hV.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let g := (x.prod Img).sep fun p ↦ ∃ y ∈ x, p = ZFSet.pair y (F y)
  have hgM : g ∈ V :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨y, hyx, hp⟩
        exact ⟨⟨y, htr.mem_of_mem hxV hyx⟩, ⟨F y, hFV y hyx⟩, hyx, ⟨hyx, rfl⟩, hp⟩
      · rintro ⟨y, _z, hyx, ⟨_, hz⟩, hp⟩
        exact ⟨y.1, hyx, hz ▸ hp⟩) <|
      ModelDef.ex <| ModelDef.ex <| (ModelDef.of_mem_const 1 ⟨x, hxV⟩).and <|
        (hRdef.relabel ![1, 0]).and ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hxV hImgV)
  have hgFunc : ZFSet.IsFunc x Img g := by
    refine ⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun y hyx ↦ ?_⟩
    have hyImg : F y ∈ Img := (hImg (F y)).mpr ⟨y, hyx, rfl⟩
    refine ⟨F y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hyx, hyImg⟩, y, hyx, rfl⟩,
      fun z' hz' ↦ ?_⟩
    obtain ⟨_, y', _, hEq⟩ := ZFSet.mem_sep.mp hz'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    rfl
  exact hV.modelCard_le_of_surjection hxV hImgV hgM hgFunc fun z hzImg ↦ by
    obtain ⟨y, hyx, rfl⟩ := (hImg z).mp hzImg
    exact ⟨y, hyx, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hyx, hzImg⟩, y, hyx, rfl⟩⟩

private lemma IsZFCModel.add_one_lt_of_isInnerModelRegularCardinal {V : ZFClass.{u}}
    (hV : V.IsZFCModel) {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    (hθReg : V.IsInnerModelRegularCardinal θ) (hω : Ordinal.omega0 < θ)
    {β : Ordinal.{u}} (hβθ : β < θ) : β + 1 < θ := by
  let hzf := hV.isZFModel; let hrud := hzf.isRudimentaryClosed
  by_contra! hθ_le
  have hβV : β.toZFSet ∈ V := hzf.ord_mem_of_lt hβθ hθCard.1
  refine hθReg.2.2 1 (Ordinal.one_lt_omega0.trans hω)
    ⟨{ZFSet.pair ∅ β.toZFSet}, hrud.singleton_mem (hrud.pair_mem hrud.empty_mem hβV),
     ⟨fun p hp ↦ by
        rw [ZFSet.mem_singleton.mp hp, toZFSet_one]
        exact ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.mem_singleton.mpr rfl, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβθ⟩,
      fun a ha ↦ by
        rw [toZFSet_one, ZFSet.mem_singleton] at ha
        subst ha
        exact ⟨β.toZFSet, ZFSet.mem_singleton.mpr rfl,
          fun y hy ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩⟩,
     fun b hb ↦ ?_⟩
  obtain ⟨γ, hγθ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  have hγβ : γ ≤ β := Order.lt_add_one_iff.mp (hγθ.trans_le hθ_le)
  refine ⟨∅, by rw [toZFSet_one]; exact ZFSet.mem_singleton.mpr rfl, β.toZFSet,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr hβθ, ZFSet.mem_singleton.mpr rfl, ?_⟩
  rcases eq_or_lt_of_le hγβ with rfl | hlt
  · exact .inl rfl
  · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

/-- **Regularity Membership Criterion**: if $\theta > \omega$ is $V$-regular, any set $x \in V$
with $x \subseteq H_\theta^V$ and $|x|^V < \theta$ belongs to $H_\theta^V$. -/
theorem IsZFCModel.subset_modelHereditarilyLT_mem_of_modelCard_lt {V : ZFClass.{u}}
    (hV : V.IsZFCModel) {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    (hθReg : V.IsInnerModelRegularCardinal θ) (hω : Ordinal.omega0 < θ)
    {x : ZFSet.{u}} (hxV : x ∈ V) (hxH : ∀ z ∈ x, z ∈ V.modelHereditarilyLT θ)
    (hxCard : V.modelCard x < θ) : x ∈ V.modelHereditarilyLT θ := by
  let hzf := hV.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  -- Step 1: Collect `C = {|trcl {y}|^V | y ∈ x} ⊆ θ` via Replacement in `V`.
  let FCard : ZFSet.{u} → ZFSet.{u} := fun y ↦ (V.modelCard (ZFSet.trcl {y})).toZFSet
  have hFCardV : ∀ y ∈ x, FCard y ∈ V := fun y hyx ↦
    (hV.isInnerModelCardinal_modelCard (hzf.trcl_mem (hrud.singleton_mem (hxH y hyx).1))).1
  have hRdef : V.ModelDef 2 fun xs ↦ (xs 0).1 ∈ x ∧ (xs 1).1 = FCard (xs 0).1 :=
    ModelDef.congr (fun xs ↦ by
      simp only [FCard, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      refine ⟨fun ⟨hyx, hc⟩ ↦ ?_, fun ⟨hyx, _t, ht, hc⟩ ↦ ⟨hyx, ht ▸ hc⟩⟩
      exact ⟨hyx, ⟨ZFSet.trcl {(xs 0).1}, hzf.trcl_mem (hrud.singleton_mem (xs 0).2)⟩,
        rfl, hc⟩) <|
      (ModelDef.of_mem_const 0 ⟨x, hxV⟩).and <|
      ModelDef.ex ((hV.mDef_isTrclSingleton.relabel ![1, 0]).and
        (hV.mDef_isModelCard.relabel ![0, 2]))
  let R' : V → V → Prop := fun y c ↦
    (y.1 ∈ x ∧ c.1 = FCard y.1) ∨ (y.1 ∉ x ∧ c.1 = ∅)
  have hR'def : V.ModelDef 2 fun xs ↦ R' (xs 0) (xs 1) :=
    hRdef.or ((ModelDef.of_mem_const 0 ⟨x, hxV⟩).not.and
      ((uDef_isEmpty.toModelDef htr).relabel ![1]))
  obtain ⟨C, hCM, hC⟩ := hR'def.replacement hzf.satisfiesReplacement hxV fun y hy ↦ by
    refine ⟨⟨FCard y.1, hFCardV y.1 hy⟩, .inl ⟨hy, rfl⟩, fun c hc ↦ ?_⟩
    rcases hc with ⟨_, hc1⟩ | ⟨hnot, _⟩
    · exact Subtype.ext hc1
    · exact (hnot hy).elim
  have hCmem : ∀ z, z ∈ C ↔ ∃ y ∈ x, z = FCard y := by
    intro z; constructor
    · intro hz
      obtain ⟨_, y, hyx, hR⟩ := (hC z).mp hz
      rcases hR with ⟨_, rfl⟩ | ⟨hnot, _⟩
      · exact ⟨y.1, hyx, rfl⟩
      · exact (hnot hyx).elim
    · rintro ⟨y, hyx, rfl⟩
      exact (hC _).mpr ⟨hFCardV y hyx, ⟨y, (hxH y hyx).1⟩, hyx, .inl ⟨hyx, rfl⟩⟩
  have hCsub : C ⊆ θ.toZFSet := fun z hz ↦ by
    obtain ⟨y, hyx, rfl⟩ := (hCmem z).mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hxH y hyx).2
  -- Step 2: Surject `x` onto `C` inside `V` to bound `|C|^V ≤ |x|^V < θ`.
  have hCcard : V.modelCard C ≤ V.modelCard x :=
    hV.modelCard_replacement_le hxV hCM FCard hFCardV hRdef hCmem
  -- Step 3: Regularity of `θ` in `V` yields a strict upper bound `δ = (⋃ C).rank + 1 < θ`.
  let δ := (ZFSet.sUnion C).rank + 1
  have hδlt : δ < θ := by
    by_contra! hθδ
    obtain ⟨_, f, hfV, hf⟩ := hV.modelCard_spec hCM
    have hγlt : V.modelCard C < θ := hCcard.trans_lt hxCard
    have hfunc : ZFSet.IsFunc (V.modelCard C).toZFSet θ.toZFSet f :=
      ⟨fun p hp ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hf.1.1 hp)
        exact ZFSet.pair_mem_prod.mpr ⟨ha, hCsub hb⟩, hf.1.2⟩
    refine hθReg.2.2 (V.modelCard C) hγlt ⟨f, hfV, hfunc, fun b hb ↦ ?_⟩
    obtain ⟨β, hβθ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    have hβ1_θ : β + 1 < θ :=
      hV.add_one_lt_of_isInnerModelRegularCardinal hθCard hθReg hω hβθ
    have hβ1_lt : β + 1 < (ZFSet.sUnion C).rank + 1 := hβ1_θ.trans_le hθδ
    have hβ_lt : β < (ZFSet.sUnion C).rank :=
      (Order.lt_add_one_iff.mpr le_rfl).trans_le (Order.lt_add_one_iff.mp hβ1_lt)
    have hex_c : ∃ c ∈ C, β < c.rank := by
      by_contra! hall
      have hle_rank : (ZFSet.sUnion C).rank ≤ β :=
        ZFSet.rank_le_iff.mpr fun z hz ↦ by
          obtain ⟨c, hcC, hzc⟩ := ZFSet.mem_sUnion.mp hz
          exact (ZFSet.rank_lt_of_mem hzc).trans_le (hall c hcC)
      exact not_lt_of_ge hle_rank hβ_lt
    obtain ⟨c, hcC, hβc⟩ := hex_c
    have hcOrd : c.IsOrdinal := by
      obtain ⟨y, _, rfl⟩ := (hCmem c).mp hcC
      exact ZFSet.isOrdinal_toZFSet _
    obtain ⟨a, haγ, hac⟩ := hf.2.2 c hcC
    refine ⟨a, haγ, c, hCsub hcC, hac, .inr ?_⟩
    have hcEq : c = c.rank.toZFSet := hcOrd.toZFSet_rank_eq.symm
    rw [hcEq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβc
  -- Step 4: Collect `Fam = {trcl {y} | y ∈ x} ∈ V` via Replacement and bound `|Fam|^V ≤ |x|^V`.
  let FTrcl : ZFSet.{u} → ZFSet.{u} := fun y ↦ ZFSet.trcl {y}
  have hFTrclV : ∀ y ∈ x, FTrcl y ∈ V := fun y hyx ↦
    hzf.trcl_mem (hrud.singleton_mem (htr.mem_of_mem hxV hyx))
  let RFam : V → V → Prop := fun y t ↦ y.1 ∈ x ∧ t.1 = FTrcl y.1
  have hFamDef : V.ModelDef 2 fun ys ↦ RFam (ys 0) (ys 1) :=
    (ModelDef.of_mem_const 0 ⟨x, hxV⟩).and hV.mDef_isTrclSingleton
  obtain ⟨Fam, hFamV, hFam⟩ := hFamDef.replacement
      hzf.satisfiesReplacement hxV fun y hy ↦
        ⟨⟨FTrcl y.1, hFTrclV y.1 hy⟩, ⟨hy, rfl⟩, fun _ ⟨_, ht⟩ ↦ Subtype.ext ht⟩
  have hFamMem : ∀ z, z ∈ Fam ↔ ∃ y ∈ x, z = FTrcl y := by
    intro z; constructor
    · intro hz
      obtain ⟨_, y, _, _, rfl⟩ := (hFam z).mp hz
      exact ⟨y.1, ‹_›, rfl⟩
    · rintro ⟨y, hyx, rfl⟩
      exact (hFam _).mpr ⟨hFTrclV y hyx, ⟨y, htr.mem_of_mem hxV hyx⟩, hyx, hyx, rfl⟩
  have hFamCard : V.modelCard Fam ≤ V.modelCard x :=
    hV.modelCard_replacement_le hxV hFamV FTrcl hFTrclV hFamDef hFamMem
  -- Step 5: Use Choice in `V` to inject `⋃ Fam` into `Fam × δ`.
  have hδV : δ.toZFSet ∈ V := hzf.ord_mem_of_lt hδlt hθCard.1
  let SFam := ZFSet.sUnion Fam
  have hSFamV : SFam ∈ V := hrud.sUnion_mem hFamV
  let InjSpace := ZFClass.powersetM V (SFam.prod δ.toZFSet)
  have hInjSpaceV : InjSpace ∈ V := hzf.powersetM_mem (hrud.prod_mem hSFamV hδV)
  let RInj : ZFSet.{u} → ZFSet.{u} → Prop := fun a b ↦ ZFSet.IsZFInjection a δ.toZFSet b
  have hInjDef : V.ModelDef 2 fun xs ↦ RInj (xs 0) (xs 1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [RInj, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val])
      (((uDef_isInj.toModelDef htr).relabel ![1, 0, 2]).fix ⟨δ.toZFSet, hδV⟩)
  obtain ⟨chInj, hchInjV, hchInjFunc, hchInjSpec⟩ :=
    hV.pfa_exists_choice hFamV hInjSpaceV hInjDef fun t htFam ↦ by
      obtain ⟨y, hyx, rfl⟩ := (hFamMem t).mp htFam
      have htV := hFTrclV y hyx
      have hcC : FCard y ∈ C := (hCmem _).mpr ⟨y, hyx, rfl⟩
      have hlt_δ : V.modelCard (ZFSet.trcl {y}) < δ := by
        have hrank : (FCard y).rank < (ZFSet.sUnion C).rank + 1 :=
          Order.lt_add_one_iff.mpr (ZFSet.rank_le_iff.mpr fun z hz ↦
            ZFSet.rank_lt_of_mem (ZFSet.mem_sUnion.mpr ⟨_, hcC, hz⟩))
        rwa [Ordinal.rank_toZFSet] at hrank
      have hle_δ : V.modelCard (ZFSet.trcl {y}) ≤ V.modelCard δ.toZFSet := by
        rw [← hV.modelCard_toZFSet_of_isInnerModelCardinal (hV.isInnerModelCardinal_modelCard htV)]
        exact hV.modelCard_toZFSet_mono hlt_δ.le (hV.isInnerModelCardinal_modelCard htV).1 hδV
      obtain ⟨f, hfV, hf⟩ := (hV.modelCard_le_iff_exists_injection htV hδV).mp hle_δ
      refine ⟨f, ⟨mem_powersetM_iff.mpr ⟨fun p hp ↦ ?_, hfV⟩, hf⟩⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hf.1.1 hp)
      exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_sUnion.mpr ⟨_, htFam, ha⟩, hb⟩
  let RFib : ZFSet.{u} → ZFSet.{u} → Prop := fun z t ↦ z ∈ t ∧ t ∈ Fam
  have hFibDef : V.ModelDef 2 fun xs ↦ RFib (xs 0) (xs 1) :=
    (ModelDef.of_mem 0 1).and (ModelDef.of_mem_const 1 ⟨Fam, hFamV⟩)
  obtain ⟨chFib, hchFibV, hchFibFunc, hchFibSpec⟩ :=
    hV.pfa_exists_choice hSFamV hFamV hFibDef
      fun z hz ↦ let ⟨t, htFam, hzt⟩ := ZFSet.mem_sUnion.mp hz; ⟨t, ⟨htFam, hzt, htFam⟩⟩
  let gUnion := (SFam.prod (Fam.prod δ.toZFSet)).sep fun p ↦
    ∃ z ∈ SFam, ∃ t ∈ Fam, ∃ f ∈ InjSpace, ∃ α ∈ δ.toZFSet,
      ZFSet.pair z t ∈ chFib ∧ ZFSet.pair t f ∈ chInj ∧ ZFSet.pair z α ∈ f ∧
      p = ZFSet.pair z (ZFSet.pair t α)
  have hgUnionV : gUnion ∈ V :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨z, hzS, t, htF, f, hfI, α, hαd, h1, h2, h3, hp⟩
        exact ⟨⟨z, htr.mem_of_mem hSFamV hzS⟩, ⟨t, htr.mem_of_mem hFamV htF⟩,
          ⟨f, htr.mem_of_mem hInjSpaceV hfI⟩, ⟨α, htr.mem_of_mem hδV hαd⟩,
          ⟨ZFSet.pair t α, hrud.pair_mem (htr.mem_of_mem hFamV htF) (htr.mem_of_mem hδV hαd)⟩,
          hzS, htF, hfI, hαd, h1, h2, h3, rfl, hp⟩
      · rintro ⟨z, t, f, α, ta, hzS, htF, hfI, hαd, h1, h2, h3, hta, hp⟩
        exact ⟨z.1, hzS, t.1, htF, f.1, hfI, α.1, hαd, h1, h2, h3, hta ▸ hp⟩) <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        (ModelDef.of_mem_const 4 ⟨SFam, hSFamV⟩).and <|
        (ModelDef.of_mem_const 3 ⟨Fam, hFamV⟩).and <|
        (ModelDef.of_mem_const 2 ⟨InjSpace, hInjSpaceV⟩).and <|
        (ModelDef.of_mem_const 1 ⟨δ.toZFSet, hδV⟩).and <|
        (mDef_pairMem_const htr ⟨chFib, hchFibV⟩ 4 3).and <|
        (mDef_pairMem_const htr ⟨chInj, hchInjV⟩ 3 2).and <|
        ((uDef_pairMem.toModelDef htr).relabel ![4, 1, 2]).and <|
        ((uDef_isPair.toModelDef htr).relabel ![3, 1, 0]).and <|
        ((uDef_isPair.toModelDef htr).relabel ![4, 0, 5])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hSFamV (hrud.prod_mem hFamV hδV))
  have hgUnionInj : ZFSet.IsZFInjection SFam (Fam.prod δ.toZFSet) gUnion := by
    refine ⟨⟨fun _ hp ↦ (ZFSet.mem_sep.mp hp).1, fun z hzS ↦ ?_⟩,
      fun z₁ _ z₂ _ w h1 h2 ↦ ?_⟩
    · obtain ⟨t, hzt, htuniq⟩ := hchFibFunc.2 z hzS
      have htFam : t ∈ Fam := (ZFSet.pair_mem_prod.mp (hchFibFunc.1 hzt)).2
      have ⟨hzt', _⟩ := hchFibSpec z hzS t hzt
      obtain ⟨f, htf, hfuniq⟩ := hchInjFunc.2 t htFam
      have hfInj := hchInjSpec t htFam f htf
      obtain ⟨α, hzα, hauniq⟩ := hfInj.1.2 z hzt'
      have hαd : α ∈ δ.toZFSet := (ZFSet.pair_mem_prod.mp (hfInj.1.1 hzα)).2
      refine ⟨ZFSet.pair t α, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
          ⟨hzS, ZFSet.pair_mem_prod.mpr ⟨htFam, hαd⟩⟩,
          z, hzS, t, htFam, f, (ZFSet.pair_mem_prod.mp (hchInjFunc.1 htf)).2, α, hαd,
          hzt, htf, hzα, rfl⟩, fun w' hw' ↦ ?_⟩
      obtain ⟨_, z', _, t', _, f', _, α', _, h1', h2', h3', hEq⟩ := ZFSet.mem_sep.mp hw'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have htEq : t' = t := (htuniq t' h1').trans (htuniq t hzt).symm
      subst htEq
      have hfEq : f' = f := (hfuniq f' h2').trans (hfuniq f htf).symm
      subst hfEq
      rw [hauniq α' h3']
    · obtain ⟨_, z₁', _, t₁, _, f₁, _, α₁, _, h1a, h1b, h1c, hEq1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, z₂', _, t₂, _, f₂, _, α₂, _, h2a, h2b, h2c, hEq2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨rfl, hw1⟩ := ZFSet.pair_injective hEq1
      obtain ⟨rfl, hw2⟩ := ZFSet.pair_injective hEq2
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (hw1.symm.trans hw2)
      have hfEq : f₁ = f₂ := hchInjFunc.2 t₁ ‹t₁ ∈ Fam› |>.choose_spec.2 f₁ h1b |>.trans
        (hchInjFunc.2 t₁ ‹t₁ ∈ Fam› |>.choose_spec.2 f₂ h2b).symm
      subst hfEq
      exact (hchInjSpec t₁ ‹t₁ ∈ Fam› f₁ h1b).2 z₁ (hchFibSpec z₁ ‹z₁ ∈ SFam› t₁ h1a).1
        z₂ (hchFibSpec z₂ ‹z₂ ∈ SFam› t₁ h2a).1 α₁ h1c h2c
  have hSFamCard : V.modelCard SFam ≤ V.modelCard (Fam.prod δ.toZFSet) :=
    (hV.modelCard_le_iff_exists_injection hSFamV (hrud.prod_mem hFamV hδV)).mpr
      ⟨gUnion, hgUnionV, hgUnionInj⟩
  -- Step 6: Bound `U = {x} ∪ x ∪ ⋃ Fam ⊇ trcl {x}` by an infinite `V`-cardinal `κ_tot < θ`.
  let μ := max (max Ordinal.omega0 (V.modelCard x)) δ
  have hμlt : μ < θ := max_lt (max_lt hω hxCard) hδlt
  have hμV : μ.toZFSet ∈ V := hzf.ord_mem_of_lt hμlt hθCard.1
  obtain ⟨κ_tot, _, hκtotCard, etot, hetotM, hetot⟩ := hzf.pfa_exists_card_bij hμV
  have hcard_μ : V.modelCard μ.toZFSet = κ_tot :=
    hV.modelCard_eq_of_bijection hμV hκtotCard hetotM hetot
  have hω_le_κtot : Ordinal.omega0 ≤ κ_tot := by
    rw [← hcard_μ, ← hV.modelCard_toZFSet_of_isInnerModelCardinal hV.isInnerModelCardinal_omega0]
    exact hV.modelCard_toZFSet_mono ((le_max_left _ _).trans (le_max_left _ _))
      hV.isInnerModelCardinal_omega0.1 hμV
  have hx_le_κtot : V.modelCard x ≤ κ_tot := by
    rw [← hcard_μ,
      ← hV.modelCard_toZFSet_of_isInnerModelCardinal (hV.isInnerModelCardinal_modelCard hxV)]
    exact hV.modelCard_toZFSet_mono ((le_max_right _ _).trans (le_max_left _ _))
      (hV.isInnerModelCardinal_modelCard hxV).1 hμV
  have hδ_le_κtot : V.modelCard δ.toZFSet ≤ κ_tot := by
    rw [← hcard_μ]
    exact hV.modelCard_toZFSet_mono (le_max_right _ _) hδV hμV
  have hκtot_lt_θ : κ_tot < θ := by
    rw [← hcard_μ]
    exact (hV.modelCard_toZFSet_le hμV).trans_lt hμlt
  have hSFam_le : V.modelCard SFam ≤ κ_tot :=
    hSFamCard.trans (hV.modelCard_prod_le hFamV hδV hω_le_κtot hκtotCard
      (hFamCard.trans hx_le_κtot) hδ_le_κtot)
  let U := ({x} ∪ x) ∪ SFam
  have hUM : U ∈ V :=
    hrud.union_mem (hrud.union_mem (hrud.singleton_mem hxV) hxV) hSFamV
  have hUtr : U.IsTransitive := fun a ha b hba ↦ by
    simp only [U, SFam, ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_sUnion] at ha ⊢
    rcases ha with (rfl | hax) | ⟨t, htFam, hat⟩
    · exact .inl (.inr hba)
    · exact .inr ⟨ZFSet.trcl {a}, (hFamMem _).mpr ⟨a, hax, rfl⟩, subset_trcl_singleton a hba⟩
    · exact .inr ⟨t, htFam, by
        obtain ⟨y, _, rfl⟩ := (hFamMem t).mp htFam
        exact ZFSet.isTransitive_trcl {y} a hat hba⟩
  have hsubU : ZFSet.trcl {x} ⊆ U :=
    ZFSet.trcl_subset_of_isTransitive hUtr fun z hz ↦ by
      rw [ZFSet.mem_singleton.mp hz]
      exact ZFSet.mem_union.mpr (.inl (ZFSet.mem_union.mpr (.inl (ZFSet.mem_singleton.mpr rfl))))
  have hUcard : V.modelCard U ≤ κ_tot :=
    hV.modelCard_union_le (hrud.union_mem (hrud.singleton_mem hxV) hxV) hSFamV
      hω_le_κtot hκtotCard
      (hV.modelCard_union_le (hrud.singleton_mem hxV) hxV hω_le_κtot hκtotCard
        (hV.modelCard_singleton_le hxV hω_le_κtot hκtotCard) hx_le_κtot)
      hSFam_le
  exact ⟨hxV, (hV.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem hxV)) hUM hsubU).trans_lt
    (hUcard.trans_lt hκtot_lt_θ)⟩

/-- Any subset of `a ∈ H_\theta^V` (for $a \in H_\theta^V$) that belongs to `V` belongs to
$H_\theta^V$. -/
theorem IsZFCModel.subset_mem_modelHereditarilyLT {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    (hθReg : V.IsInnerModelRegularCardinal θ) (hω : Ordinal.omega0 < θ)
    {a b : ZFSet.{u}} (haH : a ∈ V.modelHereditarilyLT θ) (hbV : b ∈ V) (hba : b ⊆ a) :
    b ∈ V.modelHereditarilyLT θ := by
  have hHtr := hV.isTransitiveClass_modelHereditarilyLT θ
  have hbCard : V.modelCard b < θ :=
    (hV.modelCard_le_of_subset hbV
      (hV.isZFModel.trcl_mem (hV.isZFModel.isRudimentaryClosed.singleton_mem haH.1))
      (hba.trans (subset_trcl_singleton a))).trans_lt haH.2
  exact hV.subset_modelHereditarilyLT_mem_of_modelCard_lt hθCard hθReg hω hbV
    (fun z hz ↦ hHtr.mem_of_mem haH (hba hz)) hbCard

private lemma IsZFCModel.upair_mem_modelHereditarilyLT {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    (hθReg : V.IsInnerModelRegularCardinal θ) (hω : Ordinal.omega0 < θ)
    {a b : ZFSet.{u}} (haH : a ∈ V.modelHereditarilyLT θ) (hbH : b ∈ V.modelHereditarilyLT θ) :
    ({a, b} : ZFSet.{u}) ∈ V.modelHereditarilyLT θ := by
  let hzf := hV.isZFModel; let hrud := hzf.isRudimentaryClosed
  have h2 : V.IsInnerModelCardinal 2 := by
    simpa using hV.isInnerModelCardinal_natCast 2
  have habV : ({a, b} : ZFSet.{u}) ∈ V := hrud.upair_mem haH.1 hbH.1
  have hsubH : ∀ z ∈ ({a, b} : ZFSet.{u}), z ∈ V.modelHereditarilyLT θ := fun z hz ↦ by
    rcases ZFSet.mem_pair.mp hz with rfl | rfl <;> assumption
  have hle : V.modelCard ({a, b} : ZFSet.{u}) ≤ 2 := by
    have h2set : (2 : Ordinal.{u}).toZFSet = {∅, {∅}} := by
      rw [show (2 : Ordinal.{u}) = (0 + 1) + 1 by norm_num,
        Ordinal.toZFSet_add_one, Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
      ext z; simp [or_comm]
    rw [← hV.modelCard_toZFSet_of_isInnerModelCardinal h2, h2set]
    by_cases hab : a = b
    · subst hab
      refine (hV.modelCard_le_iff_exists_injection habV
        (hrud.upair_mem hrud.empty_mem (hrud.singleton_mem hrud.empty_mem))).mpr
        ⟨{ZFSet.pair a ∅}, hrud.singleton_mem (hrud.pair_mem haH.1 hrud.empty_mem),
          ⟨fun p hp ↦ by
            rw [ZFSet.mem_singleton.mp hp]
            exact ZFSet.pair_mem_prod.mpr ⟨by simp, by simp⟩,
           fun x hx ↦ ⟨∅,
            by rcases ZFSet.mem_pair.mp hx with rfl | rfl <;> exact ZFSet.mem_singleton.mpr rfl,
            fun y hy ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩⟩,
          fun x₁ hx₁ x₂ hx₂ _ _ _ ↦ by
            rw [ZFSet.mem_pair] at hx₁ hx₂
            rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> rfl⟩
    · have hne01 : (∅ : ZFSet.{u}) ≠ {∅} := fun h01 ↦
        ZFSet.notMem_empty ∅ ((ZFSet.ext_iff.mp h01 ∅).mpr (ZFSet.mem_singleton.mpr rfl))
      refine (hV.modelCard_le_iff_exists_injection habV
        (hrud.upair_mem hrud.empty_mem (hrud.singleton_mem hrud.empty_mem))).mpr
        ⟨{ZFSet.pair a ∅, ZFSet.pair b {∅}},
          hrud.upair_mem (hrud.pair_mem haH.1 hrud.empty_mem)
            (hrud.pair_mem hbH.1 (hrud.singleton_mem hrud.empty_mem)),
          ⟨fun p hp ↦ by
            rcases ZFSet.mem_pair.mp hp with rfl | rfl
            · exact ZFSet.pair_mem_prod.mpr ⟨by simp, by simp⟩
            · exact ZFSet.pair_mem_prod.mpr ⟨by simp, by simp⟩,
           fun x hx ↦ ?_⟩, fun x₁ _ x₂ _ y h1' h2' ↦ ?_⟩
      · rcases ZFSet.mem_pair.mp hx with rfl | rfl
        · refine ⟨∅, by simp, fun y hy ↦ ?_⟩
          rcases ZFSet.mem_pair.mp hy with h | h
          · exact (ZFSet.pair_injective h).2
          · exact (hab (ZFSet.pair_injective h).1).elim
        · refine ⟨{∅}, by simp, fun y hy ↦ ?_⟩
          rcases ZFSet.mem_pair.mp hy with h | h
          · exact (hab (ZFSet.pair_injective h).1.symm).elim
          · exact (ZFSet.pair_injective h).2
      · rcases ZFSet.mem_pair.mp h1' with h1'' | h1'' <;>
          rcases ZFSet.mem_pair.mp h2' with h2'' | h2''
        · exact (ZFSet.pair_injective h1'').1.trans (ZFSet.pair_injective h2'').1.symm
        · exact (hne01
            ((ZFSet.pair_injective h1'').2.symm.trans (ZFSet.pair_injective h2'').2)).elim
        · exact (hne01
            ((ZFSet.pair_injective h2'').2.symm.trans (ZFSet.pair_injective h1'').2)).elim
        · exact (ZFSet.pair_injective h1'').1.trans (ZFSet.pair_injective h2'').1.symm
  exact hV.subset_modelHereditarilyLT_mem_of_modelCard_lt hθCard hθReg hω habV hsubH
    (hle.trans_lt ((Ordinal.natCast_lt_omega0 2).trans hω))

/-- $H_\theta^V$ is rudimentary closed for every $V$-regular cardinal $\theta > \omega$. -/
theorem IsZFCModel.isRudimentaryClosed_modelHereditarilyLT {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    (hθReg : V.IsInnerModelRegularCardinal θ) (hω : Ordinal.omega0 < θ) :
    (V.modelHereditarilyLT θ).IsRudimentaryClosed := by
  let hzf := hV.isZFModel; let hrud := hzf.isRudimentaryClosed
  have hHtr := hV.isTransitiveClass_modelHereditarilyLT θ
  have hupair := fun ⦃a b : ZFSet.{u}⦄ (haH : a ∈ V.modelHereditarilyLT θ)
      (hbH : b ∈ V.modelHereditarilyLT θ) ↦
    hV.upair_mem_modelHereditarilyLT hθCard hθReg hω haH hbH
  have homH : ZFSet.omega ∈ V.modelHereditarilyLT θ := by
    rw [ZFSet.omega_eq_toZFSet_omega0]
    exact (hV.toZFSet_mem_modelHereditarilyLT_iff hθCard hω Ordinal.omega0).mpr hω
  refine isRudimentaryClosed_iff.mpr
    ⟨hV.empty_mem_modelHereditarilyLT (Ordinal.one_lt_omega0.trans hω),
    homH, hupair, fun F hFH ↦ ?_, fun a b haH hbH ↦ ?_, fun a b haH hbH ↦ ?_⟩
  · -- `ZFSet.sUnion F ∈ H_\theta^V`
    have hUFV : ZFSet.sUnion F ∈ V := hrud.sUnion_mem hFH.1
    have hsubH : ∀ z ∈ ZFSet.sUnion F, z ∈ V.modelHereditarilyLT θ := fun z hz ↦ by
      obtain ⟨t, htF, hzt⟩ := ZFSet.mem_sUnion.mp hz
      exact hHtr.mem_of_mem (hHtr.mem_of_mem hFH htF) hzt
    have hsubTr : ZFSet.sUnion F ⊆ ZFSet.trcl {F} := fun z hz ↦ by
      obtain ⟨t, htF, hzt⟩ := ZFSet.mem_sUnion.mp hz
      exact ZFSet.isTransitive_trcl {F} t (subset_trcl_singleton F htF) hzt
    have hcard : V.modelCard (ZFSet.sUnion F) < θ :=
      (hV.modelCard_le_of_subset hUFV (hzf.trcl_mem (hrud.singleton_mem hFH.1)) hsubTr).trans_lt
        hFH.2
    exact hV.subset_modelHereditarilyLT_mem_of_modelCard_lt hθCard hθReg hω hUFV hsubH hcard
  · -- `a \ b ∈ H_\theta^V`
    exact hV.subset_mem_modelHereditarilyLT hθCard hθReg hω haH (hrud.sdiff_mem haH.1 hbH.1)
      fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1
  · -- `a.prod b ∈ H_\theta^V`
    have hprodV : a.prod b ∈ V := hrud.prod_mem haH.1 hbH.1
    have hsubH : ∀ z ∈ a.prod b, z ∈ V.modelHereditarilyLT θ := fun z hz ↦ by
      obtain ⟨u, hua, v, hvb, rfl⟩ := ZFSet.mem_prod.mp hz
      have huH := hHtr.mem_of_mem haH hua
      have hvH := hHtr.mem_of_mem hbH hvb
      have hsing : ({u} : ZFSet.{u}) = {u, u} := by ext w; simp
      rw [ZFSet.pair, hsing]
      exact hupair (hupair huH huH) (hupair huH hvH)
    have haCard : V.modelCard a < θ :=
      (hV.modelCard_le_of_subset haH.1 (hzf.trcl_mem (hrud.singleton_mem haH.1))
        (subset_trcl_singleton a)).trans_lt haH.2
    have hbCard : V.modelCard b < θ :=
      (hV.modelCard_le_of_subset hbH.1 (hzf.trcl_mem (hrud.singleton_mem hbH.1))
        (subset_trcl_singleton b)).trans_lt hbH.2
    let κ_ab := max (V.modelCard a) (V.modelCard b)
    have hκabCard : V.IsInnerModelCardinal κ_ab := by
      dsimp only [κ_ab]
      rcases le_total (V.modelCard a) (V.modelCard b) with h | h
      · rw [max_eq_right h]; exact hV.isInnerModelCardinal_modelCard hbH.1
      · rw [max_eq_left h]; exact hV.isInnerModelCardinal_modelCard haH.1
    have hκtotCard := hV.isInnerModelCardinal_max_omega0 hκabCard
    have hcard : V.modelCard (a.prod b) < θ :=
      (hV.modelCard_prod_le haH.1 hbH.1 (le_max_left _ _) hκtotCard
        ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
        (max_lt hω (max_lt haCard hbCard))
    exact hV.subset_modelHereditarilyLT_mem_of_modelCard_lt hθCard hθReg hω hprodV hsubH hcard

/-- If `x` belongs to $H_\theta^V$ for a $V$-regular cardinal $\theta > \omega$, then
`ZFSet.trcl x` belongs to $H_\theta^V$. -/
theorem IsZFCModel.trcl_mem_modelHereditarilyLT {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    (hθReg : V.IsInnerModelRegularCardinal θ) (hω : Ordinal.omega0 < θ)
    {x : ZFSet.{u}} (hxH : x ∈ V.modelHereditarilyLT θ) :
    ZFSet.trcl x ∈ V.modelHereditarilyLT θ := by
  let hzf := hV.isZFModel; let hrud := hzf.isRudimentaryClosed
  have htrSingV : ZFSet.trcl {x} ∈ V := hzf.trcl_mem (hrud.singleton_mem hxH.1)
  obtain ⟨hκ₀Card, _, _, _⟩ := hV.modelCard_spec htrSingV
  have hmaxCard := hV.isInnerModelCardinal_max_omega0 hκ₀Card
  have htrSingCard : V.modelCard (ZFSet.trcl {ZFSet.trcl {x}}) < θ := by
    rw [trcl_singleton_of_isTransitive (ZFSet.isTransitive_trcl {x})]
    exact (hV.modelCard_union_le (hrud.singleton_mem htrSingV) htrSingV
      (le_max_left _ _) hmaxCard
      (hV.modelCard_singleton_le htrSingV (le_max_left _ _) hmaxCard)
      (le_max_right _ _)).trans_lt (max_lt hω hxH.2)
  have hsubTr : ZFSet.trcl x ⊆ ZFSet.trcl {x} :=
    ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_trcl {x}) (subset_trcl_singleton x)
  exact hV.subset_mem_modelHereditarilyLT hθCard hθReg hω ⟨htrSingV, htrSingCard⟩
    (hzf.trcl_mem hxH.1) hsubTr

/-- Definability of membership in $H_\theta^V$ inside `V` with parameter $\theta$. -/
theorem IsZFCModel.mDef_mem_modelHereditarilyLT {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ) :
    V.ModelDef 1 fun xs ↦ (xs 0).1 ∈ V.modelHereditarilyLT θ := by
  let hzf := hV.isZFModel; let hrud := hzf.isRudimentaryClosed
  refine ModelDef.congr (fun xs ↦ ?_) <|
    ModelDef.ex ((hV.mDef_isTrclSingleton.relabel ![1, 0]).and <|
      ModelDef.ex ((hV.mDef_isModelCard.relabel ![1, 0]).and
        (ModelDef.of_mem_const 0 ⟨θ.toZFSet, hθCard.1⟩)))
  simp only [mem_modelHereditarilyLT_iff, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun ⟨t, ht, c, hc, hcθ⟩ ↦ ⟨(xs 0).2, ?_⟩⟩
  · have htV := hzf.trcl_mem (hrud.singleton_mem (xs 0).2)
    exact ⟨⟨ZFSet.trcl {(xs 0).1}, htV⟩, rfl,
      ⟨(V.modelCard (ZFSet.trcl {(xs 0).1})).toZFSet,
        (hV.isInnerModelCardinal_modelCard htV).1⟩, rfl,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt⟩
  · rw [ht] at hc
    rwa [hc, Ordinal.toZFSet_mem_toZFSet_iff] at hcθ

/-- $H_\theta^V$ satisfies full first-order Comprehension for every $V$-regular cardinal
$\theta > \omega$. -/
theorem IsZFCModel.satisfiesComprehension_modelHereditarilyLT {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    (hθReg : V.IsInnerModelRegularCardinal θ) (hω : Ordinal.omega0 < θ) :
    (V.modelHereditarilyLT θ).SatisfiesComprehension := by
  let H := V.modelHereditarilyLT θ
  let hzf := hV.isZFModel; let htr := hzf.isTransitiveClass
  have hMemH := hV.mDef_mem_modelHereditarilyLT hθCard
  let rec hAllH : (m : ℕ) → V.ModelDef m (fun (xs : Fin m → V) ↦ ∀ i : Fin m, (xs i).1 ∈ H)
    | 0 => ⟨.not .falsum,
        fun _ ↦ ⟨fun _ ↦ by simp [Formula.Realize, BoundedFormula.Realize], fun _ i ↦ Fin.elim0 i⟩⟩
    | m + 1 => by
      have hprev : V.ModelDef (m + 1) (fun (xs : Fin (m + 1) → V) ↦
          (xs 0).1 ∈ H ∧ ∀ i : Fin m, (xs i.succ).1 ∈ H) :=
        (hMemH.relabel ![0]).and ((hAllH m).relabel Fin.succ)
      exact ModelDef.congr (fun xs ↦
        ⟨fun hall ↦ ⟨hall 0, fun i ↦ hall i.succ⟩, fun ⟨h0, hrest⟩ i ↦ Fin.cases h0 hrest i⟩)
        hprev
  have hdefH : ∀ {α : Type (u + 1)} (v : α → H) {m : ℕ} (ψ : Language.set.BoundedFormula α m),
      V.ModelDef m (fun (xs : Fin m → V) ↦ ∃ hxs : ∀ i, (xs i).1 ∈ H,
        ψ.Realize (M := H) v (fun i ↦ ⟨(xs i).1, hxs i⟩)) := by
    intro α v m ψ
    let evalV {k : ℕ} (xs : Fin k → V) : Language.set.Term (α ⊕ Fin k) → ZFSet.{u}
      | .var (.inl a) => (v a).1
      | .var (.inr i) => (xs i).1
      | .func f _ => Empty.elim f
    have hevalEq : ∀ {k : ℕ} (xs : Fin k → V) (hxs : ∀ i, (xs i).1 ∈ H)
        (t : Language.set.Term (α ⊕ Fin k)),
        (t.realize (M := H) (Sum.elim v (fun i ↦ ⟨(xs i).1, hxs i⟩))).1 = evalV xs t := by
      intro k xs hxs t; cases t with
      | var x => cases x <;> rfl
      | func f _ => exact Empty.elim f
    induction ψ with
    | falsum => exact ⟨.falsum, fun _ ↦ ⟨fun ⟨_, h⟩ ↦ False.elim h, fun h ↦ False.elim h⟩⟩
    | @equal k t1 t2 =>
      have htermEq : V.ModelDef k fun xs ↦ evalV xs t1 = evalV xs t2 := by
        cases t1 with
        | func f _ => exact Empty.elim f
        | var i1 =>
          cases t2 with
          | func f _ => exact Empty.elim f
          | var i2 =>
            cases i1 with
            | inl a1 =>
              cases i2 with
              | inl a2 =>
                by_cases hEq : (v a1).1 = (v a2).1
                · exact ⟨.not .falsum,
                    fun _ ↦ by simp [evalV, BoundedFormula.Realize, Formula.Realize, hEq]⟩
                · exact ⟨.falsum,
                    fun _ ↦ by simp [evalV, BoundedFormula.Realize, Formula.Realize, hEq]⟩
              | inr j2 =>
                exact ⟨Term.equal (Term.var (Sum.inl ⟨(v a1).1, (v a1).2.1⟩))
                    (Term.var (Sum.inr j2)),
                  fun _ ↦ by simp [evalV, Subtype.ext_iff]⟩
            | inr j1 =>
              cases i2 with
              | inl a2 =>
                exact ⟨Term.equal (Term.var (Sum.inr j1))
                    (Term.var (Sum.inl ⟨(v a2).1, (v a2).2.1⟩)),
                  fun _ ↦ by simp [evalV, Subtype.ext_iff]⟩
              | inr j2 =>
                exact ModelDef.congr (fun _ ↦ Subtype.ext_iff.symm) (ModelDef.of_eq j1 j2)
      refine ModelDef.congr (fun xs ↦ ?_) ((hAllH _).and htermEq)
      simp only [BoundedFormula.Realize, Subtype.ext_iff]
      exact ⟨fun ⟨hxs, heq⟩ ↦ ⟨hxs, by rw [← hevalEq xs hxs t1, ← hevalEq xs hxs t2]; exact heq⟩,
        fun ⟨hxs, heq⟩ ↦ ⟨hxs, by rw [hevalEq xs hxs t1, hevalEq xs hxs t2]; exact heq⟩⟩
    | @rel k _ R ts =>
      cases R
      have htermMem : V.ModelDef k fun xs ↦ evalV xs (ts 0) ∈ evalV xs (ts 1) := by
        cases h0 : ts 0 with
        | func f _ => exact Empty.elim f
        | var i1 =>
          cases h1 : ts 1 with
          | func f _ => exact Empty.elim f
          | var i2 =>
            cases i1 with
            | inl a1 =>
              cases i2 with
              | inl a2 =>
                by_cases hMem : (v a1).1 ∈ (v a2).1
                · exact ⟨.not .falsum, fun _ ↦ by
                    simp [evalV, BoundedFormula.Realize, Formula.Realize, hMem]⟩
                · exact ⟨.falsum, fun _ ↦ by
                    simp [evalV, BoundedFormula.Realize, Formula.Realize, hMem]⟩
              | inr j2 =>
                exact ⟨BoundedFormula.rel (by constructor : Language.set.Relations 2)
                    ![Term.var (Sum.inl (Sum.inl ⟨(v a1).1, (v a1).2.1⟩)),
                      Term.var (Sum.inl (Sum.inr j2))],
                  fun _ ↦ by simp [evalV, BoundedFormula.Realize, Formula.Realize]⟩
            | inr j1 =>
              cases i2 with
              | inl a2 =>
                exact ⟨BoundedFormula.rel (by constructor : Language.set.Relations 2)
                    ![Term.var (Sum.inl (Sum.inr j1)),
                      Term.var (Sum.inl (Sum.inl ⟨(v a2).1, (v a2).2.1⟩))],
                  fun _ ↦ by simp [evalV, BoundedFormula.Realize, Formula.Realize]⟩
              | inr j2 =>
                exact (ModelDef.of_mem j1 j2 : V.ModelDef k fun xs ↦ (xs j1).1 ∈ (xs j2).1)
      refine ModelDef.congr (fun xs ↦ ?_) ((hAllH _).and htermMem)
      change (∃ hxs : ∀ i, (xs i).1 ∈ H,
          ((ts 0).realize (M := H) (Sum.elim v (fun i ↦ ⟨(xs i).1, hxs i⟩))).1 ∈
            ((ts 1).realize (M := H) (Sum.elim v (fun i ↦ ⟨(xs i).1, hxs i⟩))).1) ↔
        (∀ i, (xs i).1 ∈ H) ∧ evalV xs (ts 0) ∈ evalV xs (ts 1)
      exact ⟨fun ⟨hxs, hm⟩ ↦
          ⟨hxs, by rw [← hevalEq xs hxs (ts 0), ← hevalEq xs hxs (ts 1)]; exact hm⟩,
        fun ⟨hxs, hm⟩ ↦ ⟨hxs, by rw [hevalEq xs hxs (ts 0), hevalEq xs hxs (ts 1)]; exact hm⟩⟩
    | imp ψ1 ψ2 ih1 ih2 =>
      refine ModelDef.congr (fun xs ↦ ?_) ((hAllH _).and (ih1.imp ih2))
      simp only [BoundedFormula.realize_imp]
      exact ⟨fun ⟨hxs, himp⟩ ↦ ⟨hxs, fun ⟨_, h1⟩ ↦ ⟨hxs, himp h1⟩⟩,
        fun ⟨hxs, himp⟩ ↦ ⟨hxs, fun h1 ↦ (himp ⟨hxs, h1⟩).2⟩⟩
    | @all n ψ ih =>
      let rSnoc : Fin (n + 1) → Fin (n + 1) := Fin.lastCases 0 Fin.succ
      refine ModelDef.congr (fun xs ↦ ?_)
        ((hAllH _).and (ModelDef.all ((hMemH.relabel ![0]).imp (ih.relabel rSnoc))))
      simp only [BoundedFormula.realize_all, Function.comp_apply, Matrix.cons_val_zero]
      constructor
      · rintro ⟨hxs, hall⟩
        refine ⟨hxs, fun y hyH ↦ ?_⟩
        have hsnoc : ∀ i, (Fin.snoc (α := fun _ ↦ V) xs y i).1 ∈ H := fun i ↦
          Fin.lastCases (by simp only [Fin.snoc_last]; exact hyH)
            (fun j ↦ by simp only [Fin.snoc_castSucc]; exact hxs j) i
        have hvec : (fun i ↦ (⟨(Fin.snoc (α := fun _ ↦ V) xs y i).1, hsnoc i⟩ : H)) =
            Fin.snoc (α := fun _ ↦ H) (fun j ↦ ⟨(xs j).1, hxs j⟩) ⟨y.1, hyH⟩ :=
          funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
        have hcomp : Matrix.vecCons y xs ∘ rSnoc = Fin.snoc (α := fun _ ↦ V) xs y :=
          funext fun i ↦ Fin.lastCases (by simp [rSnoc]) (fun j ↦ by simp [rSnoc]) i
        have hall_y := hall ⟨y.1, hyH⟩
        rw [← hvec] at hall_y
        have hsnoc' : ∀ i, (Matrix.vecCons y xs (rSnoc i)).1 ∈ H := fun i ↦ by
          change ((Matrix.vecCons y xs ∘ rSnoc) i).1 ∈ H
          rw [hcomp]; exact hsnoc i
        have hfun : (fun i ↦ (⟨(Fin.snoc (α := fun _ ↦ V) xs y i).1, hsnoc i⟩ : H)) =
            fun i ↦ ⟨(Matrix.vecCons y xs (rSnoc i)).1, hsnoc' i⟩ :=
          funext fun i ↦ Subtype.ext (by
            change (Fin.snoc (α := fun _ ↦ V) xs y i).1 = ((Matrix.vecCons y xs ∘ rSnoc) i).1
            rw [hcomp])
        refine ⟨hsnoc', ?_⟩
        rw [hfun] at hall_y
        exact hall_y
      · rintro ⟨hxs, hall⟩
        refine ⟨hxs, fun y ↦ ?_⟩
        have hyH : y.1 ∈ V.modelHereditarilyLT θ := y.2
        have hsnoc : ∀ i, (Fin.snoc (α := fun _ ↦ V) xs ⟨y.1, hyH.1⟩ i).1 ∈ H := fun i ↦
          Fin.lastCases (by simp only [Fin.snoc_last]; exact hyH)
            (fun j ↦ by simp only [Fin.snoc_castSucc]; exact hxs j) i
        have hcomp : Matrix.vecCons ⟨y.1, hyH.1⟩ xs ∘ rSnoc =
            Fin.snoc (α := fun _ ↦ V) xs ⟨y.1, hyH.1⟩ :=
          funext fun i ↦ Fin.lastCases (by simp [rSnoc]) (fun j ↦ by simp [rSnoc]) i
        obtain ⟨hsnoc', hψ⟩ := hall ⟨y.1, hyH.1⟩ hyH
        have hvec : (fun i ↦ (⟨(Fin.snoc (α := fun _ ↦ V) xs ⟨y.1, hyH.1⟩ i).1, hsnoc i⟩ : H)) =
            Fin.snoc (α := fun _ ↦ H) (fun j ↦ ⟨(xs j).1, hxs j⟩) y :=
          funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
        have hfun : (fun i ↦ (⟨(Matrix.vecCons ⟨y.1, hyH.1⟩ xs (rSnoc i)).1, hsnoc' i⟩ : H)) =
            fun i ↦ ⟨(Fin.snoc (α := fun _ ↦ V) xs ⟨y.1, hyH.1⟩ i).1, hsnoc i⟩ :=
          funext fun i ↦ Subtype.ext (by
            change ((Matrix.vecCons ⟨y.1, hyH.1⟩ xs ∘ rSnoc) i).1 =
              (Fin.snoc (α := fun _ ↦ V) xs ⟨y.1, hyH.1⟩ i).1
            rw [hcomp])
        rw [← hvec, ← hfun]
        exact hψ
  refine satisfiesComprehension_iff_boundedFormula.mpr fun a haH φ ↦ ?_
  have hsepV : a.sep (fun z ↦ ∃ hz : z ∈ H,
      φ.Realize (M := H) id ![⟨z, hz⟩]) ∈ V :=
    (ModelDef.congr (fun xs ↦
      ⟨fun ⟨hzH, hφ⟩ ↦ ⟨fun i ↦ Fin.cases hzH (fun j ↦ j.elim0) i,
          by convert hφ using 1; ext i; fin_cases i; rfl⟩,
        fun ⟨hxs, hφ⟩ ↦ ⟨hxs 0, by convert hφ using 1; ext i; fin_cases i; rfl⟩⟩)
      (hdefH id φ)).sep_mem htr hzf.satisfiesComprehension haH.1
  exact hV.subset_mem_modelHereditarilyLT hθCard hθReg hω haH hsepV
    fun _ hz ↦ (ZFSet.mem_sep.mp hz).1

private lemma mDef_substTermH {V : ZFClass.{u}} {α : Type*} {n : ℕ} (v : α → V)
    (t : Language.set.Term (α ⊕ Fin n)) {R : (Fin (n + 2) → V) → Prop}
    (hR : V.ModelDef (n + 2) R) :
    V.ModelDef (n + 1) (fun (xs : Fin (n + 1) → V) ↦
      ∃ hval : evalSetTerm t (fun a ↦ (v a).1) (fun i ↦ (xs i.succ).1) ∈ V,
        R (Matrix.vecCons ⟨evalSetTerm t (fun a ↦ (v a).1) (fun i ↦ (xs i.succ).1), hval⟩ xs)) := by
  cases t with
  | var x =>
    cases x with
    | inl a =>
      refine ModelDef.congr (fun xs ↦ ?_) (hR.fix (v a))
      have ha : evalSetTerm (.var (.inl a)) (fun b ↦ (v b).1) (fun j ↦ (xs j.succ).1) ∈ V := by
        rw [evalSetTerm_var_inl]; exact (v a).2
      have heq (w : evalSetTerm (.var (.inl a)) (fun b ↦ (v b).1) (fun j ↦ (xs j.succ).1) ∈ V) :
          Matrix.vecCons (v a) xs =
            Matrix.vecCons ⟨evalSetTerm (.var (.inl a)) (fun b ↦ (v b).1)
              (fun j ↦ (xs j.succ).1), w⟩ xs :=
        funext fun j ↦ Fin.cases (Subtype.ext (by simp [evalSetTerm_var_inl])) (fun _ ↦ rfl) j
      refine ⟨fun ⟨w, h⟩ ↦ ?_, fun h ↦ ⟨ha, ?_⟩⟩
      · rwa [← heq w] at h
      · rwa [← heq ha]
    | inr i =>
      refine ModelDef.congr (fun xs ↦ ?_) (hR.relabel (Fin.cases i.succ id))
      have hi : evalSetTerm (.var (.inr i)) (fun a ↦ (v a).1) (fun j ↦ (xs j.succ).1) ∈ V := by
        rw [evalSetTerm_var_inr]; exact (xs i.succ).2
      have heq (w : evalSetTerm (.var (.inr i)) (fun a ↦ (v a).1) (fun j ↦ (xs j.succ).1) ∈ V) :
          (xs ∘ Fin.cases i.succ id) =
            Matrix.vecCons ⟨evalSetTerm (.var (.inr i)) (fun a ↦ (v a).1)
              (fun j ↦ (xs j.succ).1), w⟩ xs :=
        funext fun j ↦ Fin.cases (Subtype.ext (by simp [evalSetTerm_var_inr])) (fun _ ↦ rfl) j
      refine ⟨fun ⟨w, h⟩ ↦ ?_, fun h ↦ ⟨hi, ?_⟩⟩
      · rwa [← heq w] at h
      · rwa [← heq hi]
  | func f _ => exact Empty.elim f

private lemma mDef_substPairTermsH {V : ZFClass.{u}} {α : Type*} {n : ℕ} (v : α → V)
    (t₁ t₂ : Language.set.Term (α ⊕ Fin n))
    {P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hP : V.ModelDef 3 fun zs ↦ P (zs 0).1 (zs 1).1 (zs 2).1) :
    V.ModelDef (n + 1) (fun (args : Fin (n + 1) → V) ↦
      P (args 0).1
        (evalSetTerm t₁ (fun a ↦ (v a).1) (fun i ↦ (args i.succ).1))
        (evalSetTerm t₂ (fun a ↦ (v a).1) (fun i ↦ (args i.succ).1))) := by
  have hswap : V.ModelDef (n + 3) fun ys ↦ P (ys 2).1 (ys 0).1 (ys 1).1 :=
    hP.relabel ![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
  have h1 := mDef_substTermH (n := n + 1) v (t₁.relabel (Sum.map id Fin.succ)) hswap
  have h2 : V.ModelDef (n + 2) (fun (ys : Fin (n + 2) → V) ↦
      P (ys 1).1 (evalSetTerm t₁ (fun a ↦ (v a).1) (fun i ↦ (ys i.succ.succ).1)) (ys 0).1) := by
    refine ModelDef.congr (fun ys ↦ ?_) h1
    have ht : evalSetTerm (t₁.relabel (Sum.map id Fin.succ))
        (fun a ↦ (v a).1) (fun i ↦ (ys i.succ).1) =
        evalSetTerm t₁ (fun a ↦ (v a).1) (fun i ↦ (ys i.succ.succ).1) := by
      cases t₁ with
      | var x => cases x <;> rfl
      | func f _ => exact Empty.elim f
    simp only [ht, Matrix.cons_val_zero]
    refine ⟨fun h ↦ ⟨?_, h⟩, fun ⟨_, h⟩ ↦ h⟩
    cases t₁ with
    | var x =>
      cases x with
      | inl a => rw [evalSetTerm_var_inl]; exact (v a).2
      | inr i => rw [evalSetTerm_var_inr]; exact (ys i.succ.succ).2
    | func f _ => exact Empty.elim f
  refine ModelDef.congr (fun args ↦ ?_) (mDef_substTermH v t₂ h2)
  simp only [Matrix.cons_val_zero]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun ⟨_, h⟩ ↦ h⟩
  cases t₂ with
  | var x =>
    cases x with
    | inl a => rw [evalSetTerm_var_inl]; exact (v a).2
    | inr i => rw [evalSetTerm_var_inr]; exact (args i.succ).2
  | func f _ => exact Empty.elim f

/-- Definability of `PfaForces (V.modelHereditarilyLT θ)` inside `V`. -/
theorem IsZFCModel.mDef_pfaForces_modelHereditarilyLT {V : ZFClass.{u}} (hV : V.IsZFCModel)
    {θ : Ordinal.{u}} (hθCard : V.IsInnerModelCardinal θ)
    {pSet leSet : ZFSet.{u}} (hpSet : pSet ∈ V) (hleSet : leSet ∈ V)
    {α : Type*} (v : α → V) :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula α n),
      V.ModelDef (n + 1) (fun (args : Fin (n + 1) → V) ↦
        PfaForces (V.modelHereditarilyLT θ) pSet leSet (args 0).1 φ
          (fun a ↦ (v a).1) (fun i ↦ (args i.succ).1)) := by
  let hzf := hV.isZFModel; let htr := hzf.isTransitiveClass
  have hMemH := hV.mDef_mem_modelHereditarilyLT hθCard
  intro n φ
  induction φ with
  | falsum => exact ModelDef.of_false
  | equal t₁ t₂ =>
    exact mDef_substPairTermsH (P := ForcesEq pSet leSet) v t₁ t₂ (ModelDef.congr (fun zs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
      (((uDef_forcesEq.toModelDef hzf).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩))
  | rel R ts =>
    cases R
    exact mDef_substPairTermsH (P := ForcesMem pSet leSet) v (ts 0) (ts 1) (ModelDef.congr
      (fun zs ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
      (((uDef_forcesMem.toModelDef hzf).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩))
  | @imp m φ ψ ihφ ihψ =>
    let rQ : Fin (m + 1) → Fin (m + 2) := Fin.cases 0 (fun i ↦ i.succ.succ)
    have hbody : V.ModelDef (m + 2) fun ys ↦
        (ys 0).1 ∈ pSet → ZFSet.pair (ys 0).1 (ys 1).1 ∈ leSet →
          PfaForces (V.modelHereditarilyLT θ) pSet leSet (ys 0).1 φ
            (fun a ↦ (v a).1) (fun i ↦ (ys i.succ.succ).1) →
          PfaForces (V.modelHereditarilyLT θ) pSet leSet (ys 0).1 ψ
            (fun a ↦ (v a).1) (fun i ↦ (ys i.succ.succ).1) :=
      (ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).imp <|
      (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 0 1).imp <|
      (ihφ.relabel rQ).imp (ihψ.relabel rQ)
    refine ModelDef.congr (fun args ↦ ?_)
      ((ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and (ModelDef.all hbody))
    simp only [pfa_imp, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact and_congr_right fun _ ↦
      ⟨fun h q hq hqp hφ ↦ h q.1 hq hqp hφ,
       fun h q hq hqp hφ ↦ h ⟨q, htr.mem_of_mem hpSet hq⟩ hq hqp hφ⟩
  | @all m φ ih =>
    let rAll : Fin (m + 2) → Fin (m + 2) :=
      Fin.cases (1 : Fin (m + 2)) (Fin.lastCases (0 : Fin (m + 2)) (fun i : Fin m ↦ i.succ.succ))
    have hbody : V.ModelDef (m + 2) fun ys ↦
        (ys 0).1 ∈ V.modelHereditarilyLT θ →
        PfaForces (V.modelHereditarilyLT θ) pSet leSet (ys 1).1 φ (fun a ↦ (v a).1)
          (Fin.snoc (fun i : Fin m ↦ (ys i.succ.succ).1) (ys 0).1) := by
      refine (hMemH.relabel ![0]).imp (ModelDef.congr (fun ys ↦ ?_) (ih.relabel rAll))
      refine iff_of_eq (congrArg (PfaForces (V.modelHereditarilyLT θ) pSet leSet (ys 1).1 φ
        (fun a ↦ (v a).1)) (funext fun j ↦ ?_))
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_last]; dsimp only [rAll, Function.comp_apply]
        rw [Fin.cases_succ, Fin.lastCases_last]
      · simp [rAll, Function.comp_apply]
    refine ModelDef.congr (fun args ↦ ?_)
      ((ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and (ModelDef.all hbody))
    simp only [pfa_all, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact and_congr_right fun _ ↦
      ⟨fun h τ hτ ↦ h τ.1 hτ, fun h τ hτ ↦ h ⟨τ, modelHereditarilyLT_subset V θ hτ⟩ hτ⟩

end HereditarilyLT

end ZFClass
