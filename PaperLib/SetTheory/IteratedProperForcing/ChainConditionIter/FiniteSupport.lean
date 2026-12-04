module

public import PaperLib.SetTheory.IteratedProperForcing.CountableSupport.Basic
public import PaperLib.SetTheory.IteratedProperForcing.TwoStep.Basic

import PaperLib.SetTheory.Forcing.InfiniteSunflower
import PaperLib.SetTheory.IteratedProperForcing.TwoStep.ChainCondition

/-!
# Solovay–Tennenbaum Finite-Support `ccc` Iteration Theorem

This module defines finite-support iterated forcing posets `Forcing.FiniteSupportPoset I` as
subposets of `Forcing.CountableSupportPoset I` and proves the Solovay–Tennenbaum
preservation theorem (under standard Lean axioms) for the countable chain condition (`HasCCC`):

- Open and closed finite-support initial segments `I.FiniteInitialLt b` and `I.FiniteInitialLe b`,
  the finite-support stage fiber `I.finiteStageFiber a`, and the canonical order isomorphism
  `I.FiniteInitialLe a ≃o TwoStep (I.finiteStageFiber a)`.
- Well-founded transfinite induction using two-step `ccc` (`Forcing.TwoStep.hasCCC`) and Shanin's
  uncountable sunflower lemma (`Set.exists_uncountable_isSunflowerWithCore_of_finite`) showing that
  if every stage satisfies finite-support antichain mixing and forced `ccc`, then
  `Forcing.FiniteSupportPoset I` satisfies `HasCCC`
  (`Forcing.CountableSupportIter.hasCCC_finiteSupportPoset`).
- Constant-fiber specialization for countable forcing preorders and a concrete `[Nontrivial]`
  witness over `BinaryTreeCond`.

## Main declarations

- `Forcing.FiniteSupportPoset`, `Forcing.instOrderTopFiniteSupportPoset`,
  `Forcing.CountableSupportIter.FiniteInitialLt`, `Forcing.CountableSupportIter.FiniteInitialLe`,
  `Forcing.CountableSupportIter.FiniteStageFiberCarrier`,
  `Forcing.CountableSupportIter.finiteStageFiber`,
  `Forcing.CountableSupportIter.HasFiniteStageCCC`,
  `Forcing.CountableSupportIter.finiteInitialLeOrderIsoTwoStep`: finite-support iteration poset,
  initial segments, stage fibers, and two-step decomposition.
- `Forcing.CountableSupportIter.hasCCC_finiteSupportPoset_of_step`,
  `Forcing.CountableSupportIter.hasCCC_finiteSupportPoset`,
  `Forcing.CountableSupportIter.hasCCC_finiteSupportPoset_constIter_of_countable`,
  `Forcing.nontrivial_and_hasCCC_finiteSupportPoset_binaryTreeCond`: Solovay–Tennenbaum
  finite-support `ccc` preservation theorem and `[Nontrivial]` witnesses.
-/

@[expose] public section

open Function
open scoped Cardinal

universe u v

namespace Forcing

/-! ### Solovay–Tennenbaum Finite-Support `ccc` Iteration Theorem -/

section SolovayTennenbaumFSI

private lemma hasCCC_of_orderIso {P : Type u} {R : Type v} [Preorder P] [Preorder R]
    (e : P ≃o R) (h : HasCCC R) : HasCCC P := by
  refine ⟨fun A hA ↦ ?_⟩
  have himg : IsAntichain Compat (e '' A) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne ⟨w, hwp, hwq⟩
    refine isAntichain_compat_iff.mp hA hp hq (fun hEq ↦ hne (congrArg e hEq)) ?_
    exact compat_iff.mpr ⟨e.symm w,
      (e.map_rel_iff).mp (by simpa using hwp), (e.map_rel_iff).mp (by simpa using hwq)⟩
  exact Set.countable_of_injective_of_countable_image e.injective.injOn
    (h.countable_of_isAntichain himg)

/-- The **finite-support iteration poset** `FS(I)` associated to `I : CountableSupportIter α Q`,
defined as the subtype of conditions in `CountableSupportPoset I` with finite support. -/
abbrev FiniteSupportPoset {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
    (I : CountableSupportIter α Q) : Type (max u v) :=
  {p : CountableSupportPoset I // (p.supp : Set α).Finite}

/-- Greatest element `⊤` of `FiniteSupportPoset I`. -/
instance instOrderTopFiniteSupportPoset {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] (I : CountableSupportIter α Q) : OrderTop (FiniteSupportPoset I) where
  top := ⟨⊤, by simp⟩
  le_top _ := Subtype.mk_le_mk.mpr le_top

namespace CountableSupportIter

section FinitePrefix

variable {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]

/-- Open initial segment `FS_{< b}(I)` of the finite-support iteration `FiniteSupportPoset I`. -/
abbrev FiniteInitialLt (I : CountableSupportIter α Q) (b : α) : Type (max u v) :=
  {p : FiniteSupportPoset I // ∀ c, b ≤ c → p.1 c = ⊤}

/-- Closed initial segment `FS_{≤ b}(I)` of the finite-support iteration `FiniteSupportPoset I`. -/
abbrev FiniteInitialLe (I : CountableSupportIter α Q) (b : α) : Type (max u v) :=
  {p : FiniteSupportPoset I // ∀ c, b < c → p.1 c = ⊤}

/-- Greatest element `⊤` of `I.FiniteInitialLt b`. -/
instance instOrderTopFiniteInitialLt (I : CountableSupportIter α Q) (b : α) :
    OrderTop (I.FiniteInitialLt b) where
  top := ⟨⊤, fun _ _ ↦ rfl⟩
  le_top _ := Subtype.mk_le_mk.mpr le_top

/-- Greatest element `⊤` of `I.FiniteInitialLe b`. -/
instance instOrderTopFiniteInitialLe (I : CountableSupportIter α Q) (b : α) :
    OrderTop (I.FiniteInitialLe b) where
  top := ⟨⊤, fun _ _ ↦ rfl⟩
  le_top _ := Subtype.mk_le_mk.mpr le_top

/-- Stage carrier `Q a` indexed by a finite-support prefix `r : I.FiniteInitialLt a`, carrying
the stage preorder `I.stagePreorder a ⟨r.1.1.toCond, r.2⟩`. -/
def FiniteStageFiberCarrier (I : CountableSupportIter α Q) (a : α)
    (_ : I.FiniteInitialLt a) : Type v := Q a

/-- Preorder on `FiniteStageFiberCarrier I a r` given by `I.stagePreorder a ⟨r.1.1.toCond, r.2⟩`. -/
instance instPreorderFiniteStageFiberCarrier (I : CountableSupportIter α Q) (a : α)
    (r : I.FiniteInitialLt a) : Preorder (I.FiniteStageFiberCarrier a r) :=
  I.stagePreorder a ⟨r.1.1.toCond, r.2⟩

/-- Greatest element `⊤` on `FiniteStageFiberCarrier I a r`. -/
instance instOrderTopFiniteStageFiberCarrier (I : CountableSupportIter α Q) (a : α)
    (r : I.FiniteInitialLt a) : OrderTop (I.FiniteStageFiberCarrier a r) where
  top := (⊤ : Q a)
  le_top x := I.stage_le_top a ⟨r.1.1.toCond, r.2⟩ x

/-- The fibered forcing family at stage `a : α` over the finite-support prefix
`I.FiniteInitialLt a`. -/
def finiteStageFiber (I : CountableSupportIter α Q) (a : α) :
    FiberedForcing (I.FiniteInitialLt a) (I.FiniteStageFiberCarrier a) where
  res {_ _} hrr' :=
    { toFun := id
      monotone' := fun _ _ hyx ↦ I.stageLe_mono (fun b _ ↦
        Subtype.mk_le_mk.mp (Subtype.mk_le_mk.mp hrr') b) hyx }
  res_refl _ _ := rfl
  res_trans _ _ _ := rfl
  res_top _ := rfl

end FinitePrefix

end CountableSupportIter

namespace CountableSupportIter

/-- Stage `a` of `I` has **forced finite-support `ccc`** if the fiber `I.finiteStageFiber a`
satisfies antichain mixing and the forced countable chain condition `HasForcedChainCondition ℵ₁`. -/
def HasFiniteStageCCC {α : Type u} [LinearOrder α] {Q : α → Type u} [∀ a, Top (Q a)]
    (I : CountableSupportIter α Q) (a : α) : Prop :=
  (I.finiteStageFiber a).HasAntichainMixing ∧
    (I.finiteStageFiber a).HasForcedChainCondition (Cardinal.aleph 1)

theorem hasFiniteStageCCC_def {α : Type u} [LinearOrder α] {Q : α → Type u} [∀ a, Top (Q a)]
    (I : CountableSupportIter α Q) (a : α) :
    I.HasFiniteStageCCC a =
      ((I.finiteStageFiber a).HasAntichainMixing ∧
        (I.finiteStageFiber a).HasForcedChainCondition (Cardinal.aleph 1)) := rfl

@[simp, grind =]
theorem hasFiniteStageCCC_iff {α : Type u} [LinearOrder α] {Q : α → Type u} [∀ a, Top (Q a)]
    {I : CountableSupportIter α Q} {a : α} :
    I.HasFiniteStageCCC a ↔
      (I.finiteStageFiber a).HasAntichainMixing ∧
        (I.finiteStageFiber a).HasForcedChainCondition (Cardinal.aleph 1) := Iff.rfl

/-- Canonical order isomorphism `I.FiniteInitialLe a ≃o TwoStep (I.finiteStageFiber a)`. -/
noncomputable def finiteInitialLeOrderIsoTwoStep {α : Type u} [LinearOrder α]
    {Q : α → Type v} [∀ a, Top (Q a)] (I : CountableSupportIter α Q) (a : α) :
    I.FiniteInitialLe a ≃o TwoStep (I.finiteStageFiber a) where
  toFun p :=
    ⟨⟨⟨p.1.1.trunc a, p.1.2.subset fun c hc ↦ by
        by_cases hca : c < a
        · simpa [CountableSupportPoset.mem_supp_iff, hca] using hc
        · exact False.elim (hc (by simp [le_of_not_gt hca]))⟩,
      fun c hac ↦ p.1.1.trunc_apply_of_ge hac⟩, p.1.1 a⟩
  invFun q :=
    ⟨⟨⟨⟨fun c ↦ if h : c = a then h ▸ (q.snd : Q a) else q.fst.1.1 c,
        (q.fst.1.2.insert a).countable.mono fun c hc ↦ by
          by_cases hca : c = a
          · exact Or.inl hca
          · exact Or.inr (by simpa [mem_support_iff, hca] using hc)⟩⟩,
      (q.fst.1.2.insert a).subset fun c hc ↦ by
        by_cases hca : c = a
        · exact Or.inl hca
        · exact Or.inr (by simpa [CountableSupportPoset.mem_supp_iff, hca] using hc)⟩,
      fun c hac ↦ by
        change (if h : c = a then h ▸ (q.snd : Q a) else q.fst.1.1 c) = ⊤
        rw [dite_eq_right hac.ne']
        exact q.fst.2 c hac.le⟩
  left_inv p := by
    refine Subtype.ext (Subtype.ext (CountableSupportPoset.ext fun c ↦ ?_))
    change (if h : c = a then h ▸ p.1.1 a else p.1.1.trunc a c) = p.1.1 c
    rcases lt_trichotomy c a with hlt | rfl | hgt
    · rw [dite_eq_right hlt.ne, p.1.1.trunc_apply_of_lt hlt]
    · simp
    · rw [dite_eq_right hgt.ne', p.1.1.trunc_apply_of_ge hgt.le, p.2 c hgt]
  right_inv q := by
    rcases q with ⟨q₁, q₂⟩
    dsimp only
    change TwoStep.mk _ _ = TwoStep.mk q₁ q₂
    congr 1
    · refine Subtype.ext (Subtype.ext (CountableSupportPoset.ext fun c ↦ ?_))
      by_cases hca : c < a
      · rw [CountableSupportPoset.trunc_apply_of_lt hca]
        change (if h : c = a then h ▸ (q₂ : Q a) else q₁.1.1 c) = q₁.1.1 c
        exact dite_eq_right hca.ne
      · rw [CountableSupportPoset.trunc_apply_of_ge (le_of_not_gt hca),
          q₁.2 c (le_of_not_gt hca)]
    · change (if h : a = a then h ▸ (q₂ : Q a) else q₁.1.1 a) = q₂
      exact dite_eq_left rfl
  map_rel_iff' {p q} := by
    change TwoStep.mk _ _ ≤ TwoStep.mk _ _ ↔ p ≤ q
    rw [TwoStep.le_iff]
    constructor
    · intro h c
      rcases lt_trichotomy c a with hlt | rfl | hgt
      · have h1 : I.StageLe c ((p.1.1.trunc a).toCond.truncSeg c)
            (p.1.1.trunc a c) (q.1.1.trunc a c) :=
          Subtype.mk_le_mk.mp (Subtype.mk_le_mk.mp h.1) c
        have hseg : (p.1.1.trunc a).toCond.truncSeg c = p.1.1.toCond.truncSeg c :=
          Subtype.ext (p.1.1.toCond.trunc_trunc_of_le hlt.le)
        rw [hseg, p.1.1.trunc_apply_of_lt hlt, q.1.1.trunc_apply_of_lt hlt] at h1
        exact h1
      · exact h.2
      · rw [q.2 c hgt]; exact I.stageLe_top c _ _
    · intro h
      refine ⟨fun c ↦ ?_, ?_⟩
      · change I.StageLe c ((p.1.1.trunc a).toCond.truncSeg c)
          (p.1.1.trunc a c) (q.1.1.trunc a c)
        by_cases hca : c < a
        · have hseg : (p.1.1.trunc a).toCond.truncSeg c = p.1.1.toCond.truncSeg c :=
            Subtype.ext (p.1.1.toCond.trunc_trunc_of_le hca.le)
          rw [hseg, p.1.1.trunc_apply_of_lt hca, q.1.1.trunc_apply_of_lt hca]
          exact h c
        · rw [q.1.1.trunc_apply_of_ge (le_of_not_gt hca)]; exact I.stageLe_top c _ _
      · exact h a

private lemma hasCCC_finiteInitialLt_and_le {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {Q : α → Type v} [∀ a, Top (Q a)] (I : CountableSupportIter α Q)
    (hstep : ∀ a : α, HasCCC (I.FiniteInitialLt a) → HasCCC (I.FiniteInitialLe a)) :
    ∀ b : WithTop α,
      HasCCC {p : FiniteSupportPoset I // ∀ c : α, b ≤ (c : WithTop α) → p.1 c = ⊤} := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    let P_b := {p : FiniteSupportPoset I // ∀ c : α, b ≤ (c : WithTop α) → p.1 c = ⊤}
    have hle_ccc : ∀ a : α, (a : WithTop α) < b → HasCCC (I.FiniteInitialLe a) := fun a hab ↦ by
      let eLt : I.FiniteInitialLt a ≃o
          {p : FiniteSupportPoset I // ∀ c : α, (a : WithTop α) ≤ (c : WithTop α) → p.1 c = ⊤} :=
        { toFun := fun p ↦ ⟨p.1, fun c hc ↦ p.2 c (WithTop.coe_le_coe.mp hc)⟩
          invFun := fun p ↦ ⟨p.1, fun c hc ↦ p.2 c (WithTop.coe_le_coe.mpr hc)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact hstep a (hasCCC_of_orderIso eLt (ih (a : WithTop α) hab))
    refine ⟨fun A hA ↦ by_contra fun hA_unc ↦ ?_⟩
    let suppFn : P_b → Set α := fun p ↦ (p.1.1.supp : Set α)
    rcases Set.exists_uncountable_fiber_or_uncountable_image hA_unc suppFn with
      ⟨R, ⟨p₀, hp₀A, rfl⟩, hfib_unc⟩ | himg_unc
    · by_cases hR : (p₀.1.1.supp : Set α).Nonempty
      · let m : α := (p₀.1.2.toFinset).max' (p₀.1.2.toFinset_nonempty.mpr hR)
        have hm_mem : m ∈ (p₀.1.1.supp : Set α) :=
          (p₀.1.2.mem_toFinset).mp (Finset.max'_mem _ _)
        have hm_lt : (m : WithTop α) < b := lt_of_not_ge fun hge ↦ hm_mem (p₀.2 m hge)
        have hm_max : ∀ c ∈ (p₀.1.1.supp : Set α), c ≤ m := fun c hc ↦
          Finset.le_max' _ c (p₀.1.2.mem_toFinset.mpr hc)
        let toLe : (A ∩ suppFn ⁻¹' {(p₀.1.1.supp : Set α)} : Set P_b) → I.FiniteInitialLe m :=
          fun x ↦ ⟨x.1.1, fun c hcm ↦ by
            by_contra hne
            have hcR : c ∈ (p₀.1.1.supp : Set α) := x.2.2 ▸ hne
            exact not_lt_of_ge (hm_max c hcR) hcm⟩
        have htoLe_inj : Function.Injective toLe := fun x y hEq ↦
          Subtype.ext (Subtype.ext (congrArg (fun z : I.FiniteInitialLe m ↦ z.1) hEq))
        have hrange_unc : ¬ (Set.range toLe).Countable := fun hcnt ↦
          hfib_unc <| (Set.countable_coe_iff.mp <|
            (Set.countable_coe_iff.mpr hcnt).of_equiv _
              (Equiv.ofInjective toLe htoLe_inj).symm)
        have hrange_anti : IsAntichain Compat (Set.range toLe) := by
          rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy ⟨w, hwx, hwy⟩
          have hne_xy : x.1 ≠ y.1 := fun h ↦ hxy (congrArg toLe (Subtype.ext h))
          refine isAntichain_compat_iff.mp hA x.2.1 y.2.1 hne_xy ?_
          refine compat_iff.mpr ⟨⟨w.1, fun c hbc ↦ w.2 c (WithTop.coe_lt_coe.mp
            (hm_lt.trans_le hbc))⟩, hwx, hwy⟩
        exact hrange_unc ((hle_ccc m hm_lt).countable_of_isAntichain hrange_anti)
      · rw [Set.not_nonempty_iff_eq_empty] at hR
        have hsub : (A ∩ suppFn ⁻¹' {(p₀.1.1.supp : Set α)}).Subsingleton := by
          intro x hx y hy
          refine Subtype.ext (Subtype.ext (CountableSupportPoset.ext fun c ↦ ?_))
          have hx' : x.1.1 c = ⊤ := by
            by_contra hne
            have : c ∈ (∅ : Set α) := hR ▸ hx.2 ▸ hne
            exact this
          have hy' : y.1.1 c = ⊤ := by
            by_contra hne
            have : c ∈ (∅ : Set α) := hR ▸ hy.2 ▸ hne
            exact this
          exact hx'.trans hy'.symm
        exact hfib_unc hsub.countable
    · have hfin_img : ∀ s ∈ suppFn '' A, s.Finite := by
        rintro _ ⟨p, -, rfl⟩; exact p.1.2
      obtain ⟨R, 𝒯, hR_fin, h𝒯_sub, h𝒯_unc, h𝒯_sun⟩ :=
        Set.exists_uncountable_isSunflowerWithCore_of_finite himg_unc hfin_img
      have hsun_inter := PaperLib.Sunflower.isSunflowerWithCore_iff.mp h𝒯_sun
      have hpick : ∀ s : 𝒯, ∃ p ∈ A, suppFn p = s.1 := fun s ↦ h𝒯_sub s.2
      choose f hfA hfsupp using hpick
      have hf_inj : Function.Injective f := fun s₁ s₂ hEq ↦
        Subtype.ext ((hfsupp s₁).symm.trans ((congrArg suppFn hEq).trans (hfsupp s₂)))
      have h𝒯_ne : 𝒯.Nonempty := by
        by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
        exact h𝒯_unc (hne ▸ Set.countable_empty)
      by_cases hR : R.Nonempty
      · obtain ⟨s₀⟩ : Nonempty 𝒯 := Set.nonempty_coe_sort.mpr h𝒯_ne
        have hR_sub : R ⊆ (f s₀).1.1.supp := by
          obtain ⟨s₁, hs₁⟩ : ∃ s₁ : 𝒯, s₁ ≠ s₀ := by
            by_contra! hall
            have hsub : 𝒯.Subsingleton := fun x hx y hy ↦
              (congrArg Subtype.val (hall ⟨x, hx⟩)).trans (congrArg Subtype.val (hall ⟨y, hy⟩)).symm
            exact h𝒯_unc hsub.countable
          have hinter := hsun_inter s₀.2 s₁.2 (Subtype.coe_ne_coe.mpr hs₁.symm)
          rw [← hfsupp s₀, ← hfsupp s₁] at hinter
          exact hinter ▸ Set.inter_subset_left
        let m : α := hR_fin.toFinset.max' (hR_fin.toFinset_nonempty.mpr hR)
        have hm_R : m ∈ R := hR_fin.mem_toFinset.mp (Finset.max'_mem _ _)
        have hm_lt : (m : WithTop α) < b :=
          lt_of_not_ge fun hge ↦ hR_sub hm_R ((f s₀).2 m hge)
        have hm_max : ∀ c ∈ R, c ≤ m := fun c hc ↦
          Finset.le_max' _ c (hR_fin.mem_toFinset.mpr hc)
        let truncM : 𝒯 → I.FiniteInitialLe m := fun s ↦
          ⟨⟨(f s).1.1.truncLe m, (f s).1.2.subset fun c hc ↦ by
              by_cases hcm : c ≤ m
              · simpa [CountableSupportPoset.mem_supp_iff, hcm] using hc
              · exact False.elim (hc (by simp [lt_of_not_ge hcm]))⟩,
            fun c hcm ↦ (f s).1.1.truncLe_apply_of_gt hcm⟩
        have hcompat_pair : ∃ s₁ s₂ : 𝒯, s₁ ≠ s₂ ∧ Compat (truncM s₁) (truncM s₂) := by
          by_cases hinj : Function.Injective truncM
          · by_contra! hanti
            have hA_le : IsAntichain Compat (Set.range truncM) := by
              rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hne
              exact hanti s₁ s₂ fun h ↦ hne (congrArg truncM h)
            have hcnt : (Set.range truncM).Countable :=
              (hle_ccc m hm_lt).countable_of_isAntichain hA_le
            exact h𝒯_unc <| Set.countable_coe_iff.mp <|
              (Set.countable_coe_iff.mpr hcnt).of_equiv _ (Equiv.ofInjective truncM hinj).symm
          · rw [Function.Injective] at hinj; push Not at hinj
            obtain ⟨s₁, s₂, hEq, hne⟩ := hinj
            exact ⟨s₁, s₂, hne, hEq ▸ Compat.refl _⟩
        obtain ⟨s₁, s₂, hne, u, hu₁, hu₂⟩ := hcompat_pair
        have hdisj : ∀ c : α, m < c → (f s₁).1.1 c = ⊤ ∨ (f s₂).1.1 c = ⊤ := fun c hmc ↦ by
          by_contra! hboth
          have hcR : c ∈ R := by
            have := hsun_inter s₁.2 s₂.2 (Subtype.coe_ne_coe.mpr hne)
            rw [← hfsupp s₁, ← hfsupp s₂] at this
            exact this ▸ ⟨hboth.1, hboth.2⟩
          exact not_lt_of_ge (hm_max c hcR) hmc
        classical
        let wCond : CountableSupportCond Q :=
          ⟨fun c ↦ if c ≤ m then u.1.1 c
              else if (f s₁).1.1 c = ⊤ then (f s₂).1.1 c else (f s₁).1.1 c,
            (u.1.2.union ((f s₁).1.2.union (f s₂).1.2)).countable.mono fun c hc ↦ by
              by_cases hcm : c ≤ m
              · exact Or.inl (by simpa [mem_support_iff, hcm] using hc)
              · by_cases h1 : (f s₁).1.1 c = ⊤
                · exact Or.inr (Or.inr (by simpa [mem_support_iff, hcm, h1] using hc))
                · exact Or.inr (Or.inl h1)⟩
        let wPos : FiniteSupportPoset I :=
          ⟨⟨wCond⟩, (u.1.2.union ((f s₁).1.2.union (f s₂).1.2)).subset fun c hc ↦ by
            by_cases hcm : c ≤ m
            · exact Or.inl (by simpa [wCond, CountableSupportPoset.mem_supp_iff, hcm] using hc)
            · by_cases h1 : (f s₁).1.1 c = ⊤
              · exact Or.inr (Or.inr
                  (by simpa [wCond, CountableSupportPoset.mem_supp_iff, hcm, h1] using hc))
              · exact Or.inr (Or.inl h1)⟩
        let w : P_b := ⟨wPos, fun c hbc ↦ by
          have hcm : ¬ c ≤ m := not_le_of_gt (WithTop.coe_lt_coe.mp (hm_lt.trans_le hbc))
          have h1 : (f s₁).1.1 c = ⊤ := (f s₁).2 c hbc
          have h2 : (f s₂).1.1 c = ⊤ := (f s₂).2 c hbc
          change (if c ≤ m then u.1.1 c
            else if (f s₁).1.1 c = ⊤ then (f s₂).1.1 c else (f s₁).1.1 c) = ⊤
          simp [hcm, h1, h2]⟩
        have hw₁ : w ≤ f s₁ := fun c ↦ by
          by_cases hcm : c ≤ m
          · have hseg : w.1.1.toCond.truncSeg c = u.1.1.toCond.truncSeg c :=
              CountableSupportCond.truncSeg_eq_of_forall_lt fun x hxc ↦ by
                change (if x ≤ m then u.1.1 x else _) = u.1.1 x
                exact ite_eq_left (hxc.le.trans hcm)
            rw [hseg]
            have hwc : w.1.1 c = u.1.1 c := by
              change (if c ≤ m then u.1.1 c else _) = u.1.1 c; exact ite_eq_left hcm
            rw [hwc]
            have h := Subtype.mk_le_mk.mp (Subtype.mk_le_mk.mp hu₁) c
            simpa [truncM, CountableSupportPoset.truncLe_apply_of_le hcm] using h
          · by_cases h1 : (f s₁).1.1 c = ⊤
            · rw [h1]; exact I.stageLe_top c _ _
            · have hwc : w.1.1 c = (f s₁).1.1 c := by
                change (if c ≤ m then _ else if (f s₁).1.1 c = ⊤ then _ else _) = _
                simp [hcm, h1]
              rw [hwc]; exact I.stageLe_refl c _ _
        have hw₂ : w ≤ f s₂ := fun c ↦ by
          by_cases hcm : c ≤ m
          · have hseg : w.1.1.toCond.truncSeg c = u.1.1.toCond.truncSeg c :=
              CountableSupportCond.truncSeg_eq_of_forall_lt fun x hxc ↦ by
                change (if x ≤ m then u.1.1 x else _) = u.1.1 x
                exact ite_eq_left (hxc.le.trans hcm)
            rw [hseg]
            have hwc : w.1.1 c = u.1.1 c := by
              change (if c ≤ m then u.1.1 c else _) = u.1.1 c; exact ite_eq_left hcm
            rw [hwc]
            have h := Subtype.mk_le_mk.mp (Subtype.mk_le_mk.mp hu₂) c
            simpa [truncM, CountableSupportPoset.truncLe_apply_of_le hcm] using h
          · rcases hdisj c (lt_of_not_ge hcm) with h1 | h2
            · have hwc : w.1.1 c = (f s₂).1.1 c := by
                change (if c ≤ m then _ else if (f s₁).1.1 c = ⊤ then _ else _) = _
                simp [hcm, h1]
              rw [hwc]; exact I.stageLe_refl c _ _
            · rw [h2]; exact I.stageLe_top c _ _
        exact isAntichain_compat_iff.mp hA (hfA s₁) (hfA s₂) (hf_inj.ne hne)
          (compat_iff.mpr ⟨w, hw₁, hw₂⟩)
      · rw [Set.not_nonempty_iff_eq_empty] at hR
        obtain ⟨s₁⟩ : Nonempty 𝒯 := Set.nonempty_coe_sort.mpr h𝒯_ne
        obtain ⟨s₂, hne⟩ : ∃ s₂ : 𝒯, s₂ ≠ s₁ := by
          by_contra! hall
          have hsub : 𝒯.Subsingleton := fun x hx y hy ↦
            (congrArg Subtype.val (hall ⟨x, hx⟩)).trans (congrArg Subtype.val (hall ⟨y, hy⟩)).symm
          exact h𝒯_unc hsub.countable
        have hdisj : ∀ c : α, (f s₁).1.1 c = ⊤ ∨ (f s₂).1.1 c = ⊤ := fun c ↦ by
          by_contra! hboth
          have hinter := hsun_inter s₁.2 s₂.2 (Subtype.coe_ne_coe.mpr hne.symm)
          rw [← hfsupp s₁, ← hfsupp s₂, hR] at hinter
          have : c ∈ (∅ : Set α) := hinter ▸ ⟨hboth.1, hboth.2⟩
          exact this
        classical
        let wCond : CountableSupportCond Q :=
          ⟨fun c ↦ if (f s₁).1.1 c = ⊤ then (f s₂).1.1 c else (f s₁).1.1 c,
            ((f s₁).1.2.union (f s₂).1.2).countable.mono fun c hc ↦ by
              by_cases h1 : (f s₁).1.1 c = ⊤
              · exact Or.inr (by simpa [mem_support_iff, h1] using hc)
              · exact Or.inl h1⟩
        let wPos : FiniteSupportPoset I :=
          ⟨⟨wCond⟩, ((f s₁).1.2.union (f s₂).1.2).subset fun c hc ↦ by
            by_cases h1 : (f s₁).1.1 c = ⊤
            · exact Or.inr (by simpa [wCond, CountableSupportPoset.mem_supp_iff, h1] using hc)
            · exact Or.inl h1⟩
        let w : P_b := ⟨wPos, fun c hbc ↦ by
          change (if (f s₁).1.1 c = ⊤ then (f s₂).1.1 c else (f s₁).1.1 c) = ⊤
          simp [(f s₁).2 c hbc, (f s₂).2 c hbc]⟩
        have hw₁ : w ≤ f s₁ := fun c ↦ by
          by_cases h1 : (f s₁).1.1 c = ⊤
          · rw [h1]; exact I.stageLe_top c _ _
          · have hwc : w.1.1 c = (f s₁).1.1 c := by
              change (if (f s₁).1.1 c = ⊤ then _ else _) = _; simp [h1]
            rw [hwc]; exact I.stageLe_refl c _ _
        have hw₂ : w ≤ f s₂ := fun c ↦ by
          rcases hdisj c with h1 | h2
          · have hwc : w.1.1 c = (f s₂).1.1 c := by
              change (if (f s₁).1.1 c = ⊤ then _ else _) = _; simp [h1]
            rw [hwc]; exact I.stageLe_refl c _ _
          · rw [h2]; exact I.stageLe_top c _ _
        exact isAntichain_compat_iff.mp hA (hfA s₁) (hfA s₂) (hf_inj.ne hne.symm)
          (compat_iff.mpr ⟨w, hw₁, hw₂⟩)

/-- **Solovay–Tennenbaum Finite-Support `ccc` Induction Theorem**: if every successor step
`I.FiniteInitialLt a → I.FiniteInitialLe a` preserves `HasCCC`, then `FiniteSupportPoset I`
satisfies `HasCCC`. -/
theorem hasCCC_finiteSupportPoset_of_step {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {Q : α → Type v} [∀ a, Top (Q a)] (I : CountableSupportIter α Q)
    (hstep : ∀ a : α, HasCCC (I.FiniteInitialLt a) → HasCCC (I.FiniteInitialLe a)) :
    HasCCC (FiniteSupportPoset I) := by
  let eTop : FiniteSupportPoset I ≃o
      {p : FiniteSupportPoset I // ∀ c : α, (⊤ : WithTop α) ≤ (c : WithTop α) → p.1 c = ⊤} :=
    { toFun := fun p ↦ ⟨p, fun c hc ↦ (not_lt_of_ge hc (WithTop.coe_lt_top c)).elim⟩
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact hasCCC_of_orderIso eTop (hasCCC_finiteInitialLt_and_le I hstep ⊤)

/-- **Solovay–Tennenbaum Finite-Support `ccc` Iteration Theorem**: for any well-ordered index type
`(α, <)` and any iteration `I : CountableSupportIter α Q` whose stages satisfy finite-support
antichain mixing and forced `ccc` (`∀ a, I.HasFiniteStageCCC a`), the finite-support iteration
`FiniteSupportPoset I` satisfies `HasCCC`. -/
theorem hasCCC_finiteSupportPoset {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {Q : α → Type u} [∀ a, Top (Q a)] (I : CountableSupportIter α Q)
    (hccc : ∀ a : α, I.HasFiniteStageCCC a) :
    HasCCC (FiniteSupportPoset I) :=
  hasCCC_finiteSupportPoset_of_step I fun a hlt ↦ by
    have : HasCCC (I.FiniteInitialLt a) := hlt
    have htwo : HasCCC (TwoStep (I.finiteStageFiber a)) := TwoStep.hasCCC (hccc a).1 (hccc a).2
    exact hasCCC_of_orderIso (I.finiteInitialLeOrderIsoTwoStep a) htwo

/-- Constant-fiber `ccc` specialization: any finite-support product `FiniteSupportPoset
(constIter α R)` of copies of a countable forcing preorder `(R, ≤, ⊤)` satisfies `HasCCC`. -/
theorem hasCCC_finiteSupportPoset_constIter_of_countable {α : Type u} [LinearOrder α]
    [WellFoundedLT α] (R : Type v) [Preorder R] [OrderTop R] [Countable R] :
    HasCCC (FiniteSupportPoset (constIter α R)) := by
  refine hasCCC_finiteSupportPoset_of_step (constIter α R) fun a hlt ↦ ?_
  refine ⟨fun A hA ↦ by_contra fun hA_unc ↦ ?_⟩
  let sndFn : (constIter α R).FiniteInitialLe a → R := fun p ↦ p.1.1 a
  rcases Set.exists_uncountable_fiber_or_uncountable_image hA_unc sndFn with
    ⟨r₀, -, hfib_unc⟩ | himg_unc
  · let toLt : (A ∩ sndFn ⁻¹' {r₀} : Set ((constIter α R).FiniteInitialLe a)) →
        (constIter α R).FiniteInitialLt a := fun x ↦
      ⟨⟨x.1.1.1.trunc a, x.1.1.2.subset fun c hc ↦ by
          by_cases hca : c < a
          · simpa [CountableSupportPoset.mem_supp_iff, hca] using hc
          · exact False.elim (hc (by simp [le_of_not_gt hca]))⟩,
        fun c hac ↦ x.1.1.1.trunc_apply_of_ge hac⟩
    have hinj : Function.Injective toLt := fun x y hEq ↦ by
      refine Subtype.ext (Subtype.ext (Subtype.ext (CountableSupportPoset.ext fun c ↦ ?_)))
      rcases lt_trichotomy c a with hltc | rfl | hgtc
      · have h := congrArg (fun z : (constIter α R).FiniteInitialLt a ↦ z.1.1 c) hEq
        simpa [toLt, CountableSupportPoset.trunc_apply_of_lt hltc] using h
      · exact x.2.2.trans y.2.2.symm
      · exact (x.1.2 c hgtc).trans (y.1.2 c hgtc).symm
    have hrange_unc : ¬ (Set.range toLt).Countable := fun hcnt ↦
      hfib_unc <| Set.countable_coe_iff.mp <|
        (Set.countable_coe_iff.mpr hcnt).of_equiv _ (Equiv.ofInjective toLt hinj).symm
    have hrange_anti : IsAntichain Compat (Set.range toLt) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne ⟨u, hux, huy⟩
      refine isAntichain_compat_iff.mp hA x.2.1 y.2.1
        (fun h ↦ hne (congrArg toLt (Subtype.ext h))) ?_
      let wCond : CountableSupportCond (fun _ : α ↦ R) :=
        ⟨fun c ↦ if c = a then r₀ else u.1.1 c,
          (u.1.2.insert a).countable.mono fun c hc ↦ by
            by_cases hca : c = a
            · exact Or.inl hca
            · exact Or.inr (by simpa [mem_support_iff, hca] using hc)⟩
      let w : (constIter α R).FiniteInitialLe a :=
        ⟨⟨⟨wCond⟩, (u.1.2.insert a).subset fun c hc ↦ by
            by_cases hca : c = a
            · exact Or.inl hca
            · exact Or.inr (by simpa [wCond, CountableSupportPoset.mem_supp_iff, hca] using hc)⟩,
          fun c hca ↦ by
            change (if c = a then r₀ else u.1.1 c) = ⊤
            rw [ite_eq_right hca.ne']; exact u.2 c hca.le⟩
      have hwx : w ≤ x.1 := fun c ↦ by
        rcases lt_trichotomy c a with hltc | hca | hgtc
        · have h := Subtype.mk_le_mk.mp (Subtype.mk_le_mk.mp hux) c
          simpa [w, wCond, toLt, CountableSupportPoset.trunc_apply_of_lt hltc, hltc.ne] using h
        · subst hca
          change (if c = c then r₀ else u.1.1 c) ≤ x.1.1.1 c
          have hx : x.1.1.1 c = r₀ := x.2.2
          rw [ite_eq_left rfl, hx]
        · rw [x.1.2 c hgtc]; exact (constIter α R).stageLe_top c _ _
      have hwy : w ≤ y.1 := fun c ↦ by
        rcases lt_trichotomy c a with hltc | hca | hgtc
        · have h := Subtype.mk_le_mk.mp (Subtype.mk_le_mk.mp huy) c
          simpa [w, wCond, toLt, CountableSupportPoset.trunc_apply_of_lt hltc, hltc.ne] using h
        · subst hca
          change (if c = c then r₀ else u.1.1 c) ≤ y.1.1.1 c
          have hy : y.1.1.1 c = r₀ := y.2.2
          rw [ite_eq_left rfl, hy]
        · rw [y.1.2 c hgtc]; exact (constIter α R).stageLe_top c _ _
      exact compat_iff.mpr ⟨w, hwx, hwy⟩
    exact hrange_unc (hlt.countable_of_isAntichain hrange_anti)
  · exact himg_unc (Set.to_countable _)

end CountableSupportIter

/-- Concrete `[Nontrivial]` positive witness for Solovay–Tennenbaum finite-support `ccc`:
the finite-support iteration of `BinaryTreeCond` over `ℕ` is nontrivial and `ccc`. -/
theorem nontrivial_and_hasCCC_finiteSupportPoset_binaryTreeCond :
    Nontrivial (FiniteSupportPoset (CountableSupportIter.constIter ℕ BinaryTreeCond)) ∧
      HasCCC (FiniteSupportPoset (CountableSupportIter.constIter ℕ BinaryTreeCond)) := by
  have : Countable BinaryTreeCond :=
    Countable.of_equiv (List Bool)
      ⟨BinaryTreeCond.mk, BinaryTreeCond.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨?_, CountableSupportIter.hasCCC_finiteSupportPoset_constIter_of_countable _⟩
  let q : CountableSupportCond (fun _ : ℕ ↦ BinaryTreeCond) :=
    ⟨fun n ↦ if n = 0 then ⟨[true]⟩ else ⊤,
      (Set.finite_singleton (0 : ℕ)).countable.mono fun n hn ↦ by
        by_contra hne
        have h0 : n ≠ 0 := by simpa using hne
        exact hn (by simp [h0])⟩
  let qp : CountableSupportPoset (CountableSupportIter.constIter ℕ BinaryTreeCond) := ⟨q⟩
  have hfin : (qp.supp : Set ℕ).Finite :=
    (Set.finite_singleton (0 : ℕ)).subset fun n hn ↦ by
      by_contra hne
      have h0 : n ≠ 0 := by simpa using hne
      have : qp n = ⊤ := by simp [qp, q, h0]
      exact hn this
  refine ⟨⟨qp, hfin⟩, ⊤, fun hEq ↦ ?_⟩
  have h0 := congrArg (fun p : FiniteSupportPoset _ ↦ (p.1 0).val) hEq
  change ([true] : List Bool) = [] at h0
  exact List.cons_ne_nil true [] h0

end SolovayTennenbaumFSI

end Forcing
