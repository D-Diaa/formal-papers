/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimality
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation

import PaperLib.Analysis.AnalyticOMinimality.DenefDriesQE
import PaperLib.Analysis.AnalyticOMinimality.PuiseuxGermField
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial Boundedness and Rational Exponents of $\mathbb{R}_{\mathrm{an}}$

Equips the real-closed field `Real.PuiseuxGerm` of convergent Puiseux germs at $+\infty$ with its
canonical `anDivInvLang`-structure, proves that `Real.PuiseuxGerm` is an elementary extension of
$\mathbb{R}_{\mathrm{an}, D, {}^{-1}}$ via Denef–van den Dries completeness
(`FirstOrder.Language.models_realExpansionTheory_anDivInv_of_anDivInvTheory`), and deduces that
every eventually definable unary function in $\mathbb{R}_{\mathrm{an}}$ agrees eventually at
$+\infty$ with a convergent Puiseux germ.

As immediate consequences, the geometric o-minimal structure
`toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real` is polynomially bounded and
has exact definable-exponent subfield $\mathbb{Q}$.

## Main declarations

* `Real.isPolynomiallyBounded_restrictedAnalytic`: polynomial boundedness of
  $\mathbb{R}_{\mathrm{an}}$.
* `Real.definableExponents_restrictedAnalytic`: exact rational exponent subfield of
  $\mathbb{R}_{\mathrm{an}}$.
-/

@[expose] public section

open Filter Topology FirstOrder FirstOrder.Language

namespace Real

/-! ### 1. `anDivInvLang`-Structure on `Real.PuiseuxGerm` -/

private lemma rep_abs_puiseux (b : PuiseuxGerm) :
    ∀ᶠ x : ℝ in atTop, (|b|).rep x = |b.rep x| := by
  by_cases h0 : 0 ≤ b
  · have hpos : ∀ᶠ x : ℝ in atTop, 0 ≤ b.rep x := by
      filter_upwards [PuiseuxGerm.le_iff_eventually_le.mp h0,
        PuiseuxGerm.toGerm_eq_coe_iff.mp PuiseuxGerm.toGerm_zero] with x hle hz
      rwa [hz] at hle
    rw [abs_of_nonneg h0]
    exact hpos.mono fun x hx ↦ (abs_of_nonneg hx).symm
  · have hlt : b < 0 := lt_of_not_ge h0
    have hneg : ∀ᶠ x : ℝ in atTop, b.rep x < 0 := by
      filter_upwards [PuiseuxGerm.lt_iff_eventually_lt.mp hlt,
        PuiseuxGerm.toGerm_eq_coe_iff.mp PuiseuxGerm.toGerm_zero] with x hle hz
      rwa [hz] at hle
    have hneg_rep : ∀ᶠ x : ℝ in atTop, (-b).rep x = -(b.rep x) := by
      rw [← PuiseuxGerm.toGerm_eq_coe_iff, PuiseuxGerm.toGerm_neg, ← b.coe_rep]
      rfl
    rw [abs_of_neg hlt]
    filter_upwards [hneg, hneg_rep] with x hx hnr
    rw [hnr, abs_of_neg hx]

private lemma isPuiseuxGerm_familyFun {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : f ∈ Real.anDivInvFamily k) (a : Fin k → PuiseuxGerm) :
    IsPuiseuxGerm ((fun x : ℝ ↦ f (fun i ↦ (a i).rep x)) : Germ (atTop : Filter ℝ) ℝ) := by
  rcases hf with hfan | hfdiv
  · obtain ⟨G, hG_an, rfl⟩ := hfan
    by_cases hbd : ∀ i : Fin k, -1 ≤ a i ∧ a i ≤ 1
    · obtain ⟨q, g, hg_an, hg0, hrep⟩ := PuiseuxGerm.exists_bounded_rep_tuple hbd
      have h1 : ∀ᶠ x : ℝ in atTop, (1 : PuiseuxGerm).rep x = 1 :=
        PuiseuxGerm.toGerm_eq_coe_iff.mp PuiseuxGerm.toGerm_one
      have hm1 : ∀ᶠ x : ℝ in atTop, (-1 : PuiseuxGerm).rep x = -1 := by
        rw [← PuiseuxGerm.toGerm_eq_coe_iff, PuiseuxGerm.toGerm_neg, PuiseuxGerm.toGerm_one]
        exact Germ.coe_eq.mpr (.of_forall fun _ ↦ rfl)
      have hcube : ∀ᶠ x : ℝ in atTop, (fun i ↦ (a i).rep x) ∈ Real.unitCube k := by
        have hcoord : ∀ i : Fin k, ∀ᶠ x : ℝ in atTop, -1 ≤ (a i).rep x ∧ (a i).rep x ≤ 1 := by
          intro i
          filter_upwards [PuiseuxGerm.le_iff_eventually_le.mp (hbd i).1,
            PuiseuxGerm.le_iff_eventually_le.mp (hbd i).2, h1, hm1] with x hlo hhi h1x hm1x
          exact ⟨by linarith, by linarith⟩
        exact (Filter.eventually_all.mpr hcoord).mono fun x hx i _ ↦ hx i
      have hreps : ∀ᶠ x : ℝ in atTop,
          ∀ i : Fin k, (a i).rep x = g i (x ^ (-(1 : ℝ) / (q : ℝ))) :=
        Filter.eventually_all.mpr fun i ↦ PuiseuxGerm.toGerm_eq_coe_iff.mp (hrep i)
      have hcomp_an : AnalyticAt ℝ (fun t : ℝ ↦ G (fun i ↦ g i t)) 0 := by
        have hg0_mem : (fun i ↦ g i 0) ∈ Real.unitCube k := fun i _ ↦ hg0 i
        exact (hG_an (fun i ↦ g i 0) hg0_mem).comp (analyticAt_pi_iff.mpr hg_an)
      refine ⟨q, 0, fun t ↦ G (fun i ↦ g i t), hcomp_an, Germ.coe_eq.mpr ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ), hcube, hreps] with x _ hxc hxr
      rw [Set.indicator_of_mem hxc]
      have hfun : (fun i ↦ (a i).rep x) = fun i ↦ g i (x ^ (-(1 : ℝ) / (q : ℝ))) := funext hxr
      simp [hfun]
    · push Not at hbd
      obtain ⟨i, hi⟩ := hbd
      have hnotcube : ∀ᶠ x : ℝ in atTop, (fun j ↦ (a j).rep x) ∉ Real.unitCube k := by
        by_cases hlo : -1 ≤ a i
        · have hgt : 1 < a i := hi hlo
          have h1 : ∀ᶠ x : ℝ in atTop, (1 : PuiseuxGerm).rep x = 1 :=
            PuiseuxGerm.toGerm_eq_coe_iff.mp PuiseuxGerm.toGerm_one
          filter_upwards [PuiseuxGerm.lt_iff_eventually_lt.mp hgt, h1] with x hx h1x hmem
          have hi_mem := hmem i (Set.mem_univ i)
          linarith [hi_mem.2]
        · have hlt : a i < -1 := lt_of_not_ge hlo
          have hm1 : ∀ᶠ x : ℝ in atTop, (-1 : PuiseuxGerm).rep x = -1 := by
            rw [← PuiseuxGerm.toGerm_eq_coe_iff, PuiseuxGerm.toGerm_neg, PuiseuxGerm.toGerm_one]
            exact Germ.coe_eq.mpr (.of_forall fun _ ↦ rfl)
          filter_upwards [PuiseuxGerm.lt_iff_eventually_lt.mp hlt, hm1] with x hx hm1x hmem
          have hi_mem := hmem i (Set.mem_univ i)
          linarith [hi_mem.1]
      have hzero : ((fun x : ℝ ↦ (Real.unitCube k).indicator G (fun j ↦ (a j).rep x)) :
          Germ (atTop : Filter ℝ) ℝ) = ((fun _ : ℝ ↦ (0 : ℝ)) : Germ (atTop : Filter ℝ) ℝ) :=
        Germ.coe_eq.mpr (hnotcube.mono fun x hx ↦ Set.indicator_of_notMem hx G)
      rw [hzero]
      exact isPuiseuxGerm_const 0
  · match k with
    | 0 => exact False.elim hfdiv
    | 1 =>
      have hf_eq : f = Real.invUnaryFun := hfdiv
      subst hf_eq
      have heq : ((fun x : ℝ ↦ Real.invUnaryFun (fun i ↦ (a i).rep x)) :
          Germ (atTop : Filter ℝ) ℝ) = Germ.map Inv.inv (a 0).toGerm := by
        rw [← (a 0).coe_rep]
        rfl
      rw [heq]
      exact isPuiseuxGerm_inv (a 0).isPuiseux
    | 2 =>
      have hf_eq : f = Real.restrictedDivFun := hfdiv
      subst hf_eq
      by_cases hcond : |a 0| ≤ |a 1| ∧ a 1 ≠ 0
      · have hle_ev : ∀ᶠ x : ℝ in atTop, |(a 0).rep x| ≤ |(a 1).rep x| := by
          filter_upwards [PuiseuxGerm.le_iff_eventually_le.mp hcond.1,
            rep_abs_puiseux (a 0), rep_abs_puiseux (a 1)] with x hle h0 h1
          rwa [← h0, ← h1]
        have hne_ev : ∀ᶠ x : ℝ in atTop, (a 1).rep x ≠ 0 :=
          PuiseuxGerm.eventually_ne_zero_of_ne_zero hcond.2
        have hdiv_eq : ((fun x : ℝ ↦ Real.restrictedDivFun (fun i ↦ (a i).rep x)) :
            Germ (atTop : Filter ℝ) ℝ) = (a 0 / a 1).toGerm := by
          rw [PuiseuxGerm.toGerm_div, ← (a 0).coe_rep, ← (a 1).coe_rep]
          refine Germ.coe_eq.mpr ?_
          filter_upwards [hle_ev, hne_ev] with x hle hne
          simp [Real.restrictedDivFun_apply, hle, hne, div_eq_mul_inv]
        rw [hdiv_eq]
        exact (a 0 / a 1).isPuiseux
      · have hnot_ev : ∀ᶠ x : ℝ in atTop, ¬ (|(a 0).rep x| ≤ |(a 1).rep x| ∧ (a 1).rep x ≠ 0) := by
          by_cases h10 : a 1 = 0
          · have h0_ev : ∀ᶠ x : ℝ in atTop, (a 1).rep x = 0 := by
              rw [h10]; exact PuiseuxGerm.toGerm_eq_coe_iff.mp PuiseuxGerm.toGerm_zero
            exact h0_ev.mono fun x hx h ↦ h.2 hx
          · have hlt : |a 1| < |a 0| := lt_of_not_ge fun hle ↦ hcond ⟨hle, h10⟩
            filter_upwards [PuiseuxGerm.lt_iff_eventually_lt.mp hlt,
              rep_abs_puiseux (a 0), rep_abs_puiseux (a 1)] with x hx h0 h1 h
            rw [h0, h1] at hx
            exact not_lt_of_ge h.1 hx
        have hzero : ((fun x : ℝ ↦ Real.restrictedDivFun (fun i ↦ (a i).rep x)) :
            Germ (atTop : Filter ℝ) ℝ) = ((fun _ : ℝ ↦ (0 : ℝ)) : Germ (atTop : Filter ℝ) ℝ) :=
          Germ.coe_eq.mpr (hnot_ev.mono fun x hx ↦ by
            simp [Real.restrictedDivFun_apply, hx])
        rw [hzero]
        exact isPuiseuxGerm_const 0
    | _ + 3 => exact False.elim hfdiv

private noncomputable instance instAnDivInvStructurePuiseuxGerm :
    anDivInvLang.Structure PuiseuxGerm where
  funMap
    | .constSym r, _ => PuiseuxGerm.ofReal r
    | .addSym, a => a 0 + a 1
    | .mulSym, a => a 0 * a 1
    | .familySym f hf, a =>
        ⟨((fun x : ℝ ↦ f (fun i ↦ (a i).rep x)) : Germ (atTop : Filter ℝ) ℝ),
          isPuiseuxGerm_familyFun hf a⟩
  RelMap
    | .leSym, a => a 0 ≤ a 1

private lemma realize_term_puiseux {γ : Type*} (t : anDivInvLang.Term γ) (v : γ → PuiseuxGerm) :
    (t.realize v).toGerm =
      ((fun x : ℝ ↦ t.realize (fun a ↦ (v a).rep x)) : Germ (atTop : Filter ℝ) ℝ) := by
  induction t with
  | var a => exact (v a).coe_rep.symm
  | func f ts ih =>
    cases f with
    | constSym r => rfl
    | addSym =>
      change ((ts 0).realize v + (ts 1).realize v).toGerm = _
      rw [PuiseuxGerm.toGerm_add, ih 0, ih 1]
      rfl
    | mulSym =>
      change ((ts 0).realize v * (ts 1).realize v).toGerm = _
      rw [PuiseuxGerm.toGerm_mul, ih 0, ih 1]
      rfl
    | familySym g hg =>
      have hall : ∀ᶠ x : ℝ in atTop,
          ∀ i, ((ts i).realize v).rep x = (ts i).realize (fun a ↦ (v a).rep x) :=
        Filter.eventually_all.mpr fun i ↦ PuiseuxGerm.toGerm_eq_coe_iff.mp (ih i)
      refine Germ.coe_eq.mpr (hall.mono fun x hx ↦ ?_)
      change g (fun i ↦ ((ts i).realize v).rep x) =
        g (fun i ↦ (ts i).realize (fun a ↦ (v a).rep x))
      congr 1
      exact funext hx

private lemma realize_qf_puiseux {α : Type*} {n : ℕ} {φ : anDivInvLang.BoundedFormula α n}
    (hφ : φ.IsQF) (v : α → PuiseuxGerm) (xs : Fin n → PuiseuxGerm) :
    (φ.Realize v xs →
      ∀ᶠ x : ℝ in atTop, φ.Realize (fun a ↦ (v a).rep x) (fun i ↦ (xs i).rep x)) ∧
    (¬ φ.Realize v xs →
      ∀ᶠ x : ℝ in atTop, ¬ φ.Realize (fun a ↦ (v a).rep x) (fun i ↦ (xs i).rep x)) := by
  induction hφ with
  | falsum =>
    exact ⟨False.elim, fun _ ↦ .of_forall fun _ ↦ id⟩
  | of_isAtomic hat =>
    have hsum : ∀ x : ℝ,
        Sum.elim (fun a ↦ (v a).rep x) (fun i ↦ (xs i).rep x) =
          fun u ↦ (Sum.elim v xs u).rep x := fun _ ↦ by
      ext u; cases u <;> rfl
    cases hat with
    | equal t₁ t₂ =>
      have ht₁ : ∀ᶠ x : ℝ in atTop,
          (t₁.realize (Sum.elim v xs)).rep x =
            t₁.realize (Sum.elim (fun a ↦ (v a).rep x) (fun i ↦ (xs i).rep x)) := by
        simpa only [hsum] using PuiseuxGerm.toGerm_eq_coe_iff.mp (realize_term_puiseux t₁ _)
      have ht₂ : ∀ᶠ x : ℝ in atTop,
          (t₂.realize (Sum.elim v xs)).rep x =
            t₂.realize (Sum.elim (fun a ↦ (v a).rep x) (fun i ↦ (xs i).rep x)) := by
        simpa only [hsum] using PuiseuxGerm.toGerm_eq_coe_iff.mp (realize_term_puiseux t₂ _)
      refine ⟨fun heq ↦ ?_, fun hne ↦ ?_⟩
      · rw [BoundedFormula.realize_bdEqual] at heq
        filter_upwards [ht₁, ht₂, PuiseuxGerm.eq_iff_eventually_eq.mp heq] with x h1 h2 h12
        rw [BoundedFormula.realize_bdEqual, ← h1, ← h2, h12]
      · rw [BoundedFormula.realize_bdEqual] at hne
        have hsub_ne : t₁.realize (Sum.elim v xs) - t₂.realize (Sum.elim v xs) ≠ 0 :=
          sub_ne_zero.mpr hne
        have hsub_rep : ∀ᶠ x : ℝ in atTop,
            (t₁.realize (Sum.elim v xs) - t₂.realize (Sum.elim v xs)).rep x =
              (t₁.realize (Sum.elim v xs)).rep x - (t₂.realize (Sum.elim v xs)).rep x := by
          rw [← PuiseuxGerm.toGerm_eq_coe_iff, PuiseuxGerm.toGerm_sub,
            ← (t₁.realize (Sum.elim v xs)).coe_rep, ← (t₂.realize (Sum.elim v xs)).coe_rep]
          rfl
        filter_upwards [ht₁, ht₂, PuiseuxGerm.eventually_ne_zero_of_ne_zero hsub_ne,
          hsub_rep] with x h1 h2 hnez hsr
        rw [BoundedFormula.realize_bdEqual, ← h1, ← h2]
        intro heq
        exact hnez (by rw [hsr, heq, sub_self])
    | rel R ts =>
      cases R with
      | leSym =>
        have ht₀ : ∀ᶠ x : ℝ in atTop,
            ((ts 0).realize (Sum.elim v xs)).rep x =
              (ts 0).realize (Sum.elim (fun a ↦ (v a).rep x) (fun i ↦ (xs i).rep x)) := by
          simpa only [hsum] using PuiseuxGerm.toGerm_eq_coe_iff.mp (realize_term_puiseux (ts 0) _)
        have ht₁ : ∀ᶠ x : ℝ in atTop,
            ((ts 1).realize (Sum.elim v xs)).rep x =
              (ts 1).realize (Sum.elim (fun a ↦ (v a).rep x) (fun i ↦ (xs i).rep x)) := by
          simpa only [hsum] using PuiseuxGerm.toGerm_eq_coe_iff.mp (realize_term_puiseux (ts 1) _)
        refine ⟨fun hle ↦ ?_, fun hnle ↦ ?_⟩
        · change (ts 0).realize (Sum.elim v xs) ≤ (ts 1).realize (Sum.elim v xs) at hle
          filter_upwards [ht₀, ht₁, PuiseuxGerm.le_iff_eventually_le.mp hle] with x h0 h1 h01
          change (ts 0).realize _ ≤ (ts 1).realize _
          rwa [← h0, ← h1]
        · have hlt : (ts 1).realize (Sum.elim v xs) < (ts 0).realize (Sum.elim v xs) :=
            lt_of_not_ge hnle
          filter_upwards [ht₀, ht₁, PuiseuxGerm.lt_iff_eventually_lt.mp hlt] with x h0 h1 h10
          change ¬ ((ts 0).realize _ ≤ (ts 1).realize _)
          rw [← h0, ← h1]
          exact not_le_of_gt h10
  | @imp φ₁ _ _ _ ih₁ ih₂ =>
    refine ⟨fun himp ↦ ?_, fun hnimp ↦ ?_⟩
    · rw [BoundedFormula.realize_imp] at himp
      by_cases h1 : φ₁.Realize v xs
      · exact (ih₂.1 (himp h1)).mono fun x h2 _ ↦ h2
      · exact (ih₁.2 h1).mono fun x hn1 h1x ↦ (hn1 h1x).elim
    · rw [BoundedFormula.realize_imp, not_imp] at hnimp
      filter_upwards [ih₁.1 hnimp.1, ih₂.2 hnimp.2] with x h1 hn2 himp
      exact hn2 (himp h1)

private lemma realize_universal_puiseux {α : Type*} {n : ℕ}
    {φ : anDivInvLang.BoundedFormula α n} (hφ : φ.IsUniversal)
    (v : α → PuiseuxGerm) (xs : Fin n → PuiseuxGerm)
    (hR : ∀ᶠ x : ℝ in atTop, φ.Realize (fun a ↦ (v a).rep x) (fun i ↦ (xs i).rep x)) :
    φ.Realize v xs := by
  induction hφ with
  | of_isQF hqf =>
    by_contra hnot
    obtain ⟨_, h1, h2⟩ := (hR.and ((realize_qf_puiseux hqf v xs).2 hnot)).exists
    exact h2 h1
  | all _ ih =>
    rw [BoundedFormula.realize_all]
    intro a
    let xs' : Fin _ → PuiseuxGerm := Fin.snoc xs a
    apply ih xs'
    refine hR.mono fun x hx ↦ ?_
    rw [BoundedFormula.realize_all] at hx
    have hsnoc : Fin.snoc (fun i ↦ (xs i).rep x) (a.rep x) = fun i ↦ (xs' i).rep x := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [xs']
      · intro j; simp [xs']
    simpa only [hsnoc] using hx (a.rep x)

/-! ### 2. Elementary Model Property for `Real.PuiseuxGerm` -/

private lemma models_RCF_puiseux_orderRingStructureOfAnDivInv :
    @Theory.Model _ PuiseuxGerm (orderRingStructureOfAnDivInv PuiseuxGerm) Theory.RCF := by
  let stRing : Language.ring.Structure PuiseuxGerm :=
    @OrderedRing.ringStructureOfOrderedRingStructure PuiseuxGerm
      (orderRingStructureOfAnDivInv PuiseuxGerm)
  let stOrd : Language.order.Structure PuiseuxGerm :=
    @OrderedRing.orderStructureOfOrderedRingStructure PuiseuxGerm
      (orderRingStructureOfAnDivInv PuiseuxGerm)
  have hsum : orderRingStructureOfAnDivInv PuiseuxGerm =
      @Language.sumStructure Language.ring Language.order PuiseuxGerm stRing stOrd :=
    @OrderedRing.sum_eq_reduct_structures PuiseuxGerm (orderRingStructureOfAnDivInv PuiseuxGerm)
  let hcr : FirstOrder.Ring.CompatibleRing PuiseuxGerm :=
    { toStructure := stRing
      funMap_add := fun _ ↦ rfl
      funMap_mul := fun _ ↦ rfl
      funMap_neg := fun x ↦ by
        change PuiseuxGerm.ofReal (-1) * x 0 = -(x 0)
        rw [map_neg, map_one, neg_one_mul]
      funMap_zero := fun _ ↦ map_zero PuiseuxGerm.ofReal
      funMap_one := fun _ ↦ map_one PuiseuxGerm.ofReal }
  have hord : @Language.OrderedStructure (Language.ring.sum Language.order) PuiseuxGerm _ _
      (@Language.sumStructure Language.ring Language.order PuiseuxGerm hcr.toStructure stOrd) :=
    ⟨fun _ ↦ Iff.rfl⟩
  have hmod : @Theory.Model _ PuiseuxGerm
      (@Language.sumStructure Language.ring Language.order PuiseuxGerm hcr.toStructure stOrd)
      Theory.RCF :=
    (@OrderedRing.models_RCF_iff_isRealClosed PuiseuxGerm _ _ _ hcr stOrd hord).mpr inferInstance
  change @Theory.Model _ PuiseuxGerm (orderRingStructureOfAnDivInv PuiseuxGerm) Theory.RCF
  rw [hsum]
  exact hmod

private instance instModelAnDivInvTheoryPuiseuxGerm : PuiseuxGerm ⊨ anDivInvTheory := by
  refine Theory.model_union_iff.mpr ⟨⟨fun σ hσ ↦ ?_⟩, ⟨?_⟩⟩
  · have hR : BoundedFormula.Realize σ (Empty.elim : Empty → ℝ) (Fin.elim0 : Fin 0 → ℝ) := by
      have h := hσ.2
      rw [Sentence.Realize, Formula.Realize] at h
      convert h using 1
    have hP : BoundedFormula.Realize σ (Empty.elim : Empty → PuiseuxGerm)
        (Fin.elim0 : Fin 0 → PuiseuxGerm) :=
      realize_universal_puiseux hσ.1 Empty.elim Fin.elim0 (.of_forall fun _ ↦ by
        convert hR using 1)
    rw [Sentence.Realize, Formula.Realize]
    convert hP using 1
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (realize_translateOrderRingSentence τ).mpr
      (models_RCF_puiseux_orderRingStructureOfAnDivInv.realize_of_mem τ hτ)

private lemma models_realExpansionTheory_anDivInv_puiseux :
    PuiseuxGerm ⊨ realExpansionTheory Real.anDivInvFamily :=
  models_realExpansionTheory_anDivInv_of_anDivInvTheory PuiseuxGerm

/-! ### 3. Puiseux Germ Representation of Eventually Definable Functions -/

private lemma exists_puiseuxGerm_of_isEventuallyDefinableFun {f : ℝ → ℝ}
    (hf : (toOMinimalStructureOfRealExpansion
      isOMinimal_restrictedAnalytic_real).IsEventuallyDefinableFun f) :
    ∃ h : PuiseuxGerm, ∀ᶠ x : ℝ in atTop, f x = h.rep x := by
  obtain ⟨a, hdef⟩ := hf
  have hdef_an : (Set.univ : Set ℝ).Definable (realExpansion restrictedAnalyticFamily)
      {z : Fin 2 → ℝ | Fin.init z ∈ {x : Fin 1 → ℝ | a < x 0} ∧
        z (Fin.last 1) = f ((Fin.init z) 0)} :=
    (toOMinimalStructureOfRealExpansion_isDefinable_iff isOMinimal_restrictedAnalytic_real).mp hdef
  have hdef_ext : (Set.univ : Set ℝ).Definable anDivInvLang
      {z : Fin 2 → ℝ | Fin.init z ∈ {x : Fin 1 → ℝ | a < x 0} ∧
        z (Fin.last 1) = f ((Fin.init z) 0)} :=
    realExpansion_definable_mono restrictedAnalyticFamily_subset_anDivInvFamily hdef_an
  obtain ⟨φ, hφ_eq⟩ := Set.empty_definable_iff.mp
    ((realExpansion_definable_iff_empty (Set.univ : Set ℝ)).mp hdef_ext)
  have _ : ℝ ⊨ realExpansionTheory anDivInvFamily := by rw [realExpansionTheory_def]; infer_instance
  obtain ⟨ψ₀, hψ₀_qf, hψ₀_iff⟩ :=
    hasQuantifierElimination_realExpansionTheory_anDivInv.structure_of_model ℝ (Fin 2) 0 φ
  let ψ : anDivInvLang.BoundedFormula Empty 2 :=
    ψ₀.relabel (fun i : Fin 2 ↦ (Sum.inr i : Empty ⊕ Fin 2))
  have hψ_qf : ψ.IsQF := hψ₀_qf.relabel _
  have hψ_real : ∀ z : Fin 2 → ℝ, ψ.Realize Empty.elim z ↔ a < z 0 ∧ z 1 = f (z 0) := by
    intro z
    have h1 : ψ.Realize Empty.elim z ↔ φ.Realize z := by
      dsimp only [ψ]
      rw [BoundedFormula.realize_relabel, Formula.Realize]
      have harg1 : Sum.elim (Empty.elim : Empty → ℝ) (z ∘ Fin.castAdd 0) ∘
          (fun i : Fin 2 ↦ (Sum.inr i : Empty ⊕ Fin 2)) = z := by
        ext i; rfl
      rw [harg1]
      convert (hψ₀_iff z default).symm
    rw [h1]
    have hmem : z ∈ {v : Fin 2 → ℝ | φ.Realize v} ↔
        z ∈ {z : Fin 2 → ℝ | Fin.init z ∈ {x : Fin 1 → ℝ | a < x 0} ∧
          z (Fin.last 1) = f ((Fin.init z) 0)} := by
      rw [hφ_eq]
    simpa only [Set.mem_ofPred_eq, Fin.init, Fin.castSucc_zero,
      show (Fin.last 1 : Fin 2) = 1 from rfl] using hmem
  let σ : anDivInvLang.Sentence :=
    (anLt (anConst a) (Term.var (Sum.inr (0 : Fin 1))) ⟹ ψ.ex).all
  have hσ_real : ℝ ⊨ σ := by
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
    intro x
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_ex]
    intro hlt
    have hax : a < x := by
      change ¬ (x ≤ a) at hlt
      exact lt_of_not_ge hlt
    refine ⟨f x, ?_⟩
    convert (hψ_real (Fin.snoc (Fin.snoc default x) (f x))).mpr ⟨hax, rfl⟩
  have hσ_puiseux : PuiseuxGerm ⊨ σ :=
    models_realExpansionTheory_anDivInv_puiseux.realize_of_mem σ hσ_real
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] at hσ_puiseux
  have hx_lt : (anLt (anConst a) (Term.var (Sum.inr (0 : Fin 1)))).Realize
      (default : Empty → PuiseuxGerm) (Fin.snoc default PuiseuxGerm.xGerm) := by
    change ¬ (PuiseuxGerm.xGerm ≤ PuiseuxGerm.ofReal a)
    exact not_le_of_gt (PuiseuxGerm.ofReal_lt_xGerm a)
  have hex := (BoundedFormula.realize_imp.mp (hσ_puiseux PuiseuxGerm.xGerm)) hx_lt
  rw [BoundedFormula.realize_ex] at hex
  obtain ⟨h, hh⟩ := hex
  let vec : Fin 2 → PuiseuxGerm :=
    Fin.snoc (Fin.snoc (default : Fin 0 → PuiseuxGerm) PuiseuxGerm.xGerm) h
  have hh_ev : ∀ᶠ x : ℝ in atTop, ψ.Realize Empty.elim (fun i ↦ (vec i).rep x) := by
    have h1 := (realize_qf_puiseux hψ_qf Empty.elim vec).1 (by convert hh)
    refine h1.mono fun x hx ↦ ?_
    convert hx
  refine ⟨h, ?_⟩
  have hx_rep : ∀ᶠ x : ℝ in atTop, PuiseuxGerm.xGerm.rep x = x :=
    PuiseuxGerm.toGerm_eq_coe_iff.mp PuiseuxGerm.toGerm_xGerm
  filter_upwards [hh_ev, hx_rep] with x hψx hxx
  have hpair := (hψ_real _).mp hψx
  have h0 : vec 0 = PuiseuxGerm.xGerm := rfl
  have h1 : vec 1 = h := rfl
  rw [h0, h1, hxx] at hpair
  exact hpair.2.symm

/-! ### 4. Polynomial Boundedness and Rational Exponents of $\mathbb{R}_{\mathrm{an}}$ -/

/-- **Polynomial Boundedness of $\mathbb{R}_{\mathrm{an}}$**: every eventually definable unary
function in `toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real` is bounded
eventually at $+\infty$ by $x \mapsto x^N$ for some $N \in \mathbb{N}$. -/
theorem isPolynomiallyBounded_restrictedAnalytic :
    (toOMinimalStructureOfRealExpansion
      isOMinimal_restrictedAnalytic_real).IsPolynomiallyBounded := by
  rw [OMinimalStructure.isPolynomiallyBounded_iff]
  intro f hf
  obtain ⟨h, hrep_f⟩ := exists_puiseuxGerm_of_isEventuallyDefinableFun hf
  obtain ⟨q, k, g, hg_an, hrep_h⟩ := h.isPuiseux
  refine ⟨k.toNat + 1, ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hneg_inv : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / (q : ℝ))) atTop (𝓝 0) := by
    have hpos : (0 : ℝ) < (1 : ℝ) / (q : ℝ) := by positivity
    simpa [neg_div] using tendsto_rpow_neg_atTop hpos
  have hg_lim : Tendsto (fun x : ℝ ↦ |g (x ^ (-(1 : ℝ) / (q : ℝ)))|) atTop (𝓝 |g 0|) :=
    (continuous_abs.continuousAt.comp hg_an.continuousAt).tendsto.comp hneg_inv
  have hg_bd : ∀ᶠ x : ℝ in atTop, |g (x ^ (-(1 : ℝ) / (q : ℝ)))| ≤ |g 0| + 1 :=
    (hg_lim.eventually (Iio_mem_nhds (lt_add_one |g 0|))).mono fun _ hx ↦ hx.le
  have hexp_neg : (k : ℝ) / (q : ℝ) - ((k.toNat + 1 : ℕ) : ℝ) < 0 := by
    have hk_le : (k : ℝ) ≤ (k.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat k
    have hdiv_le : (k : ℝ) / (q : ℝ) ≤ (k.toNat : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.pos
      have hk0 : (0 : ℝ) ≤ (k.toNat : ℝ) := by positivity
      calc
        (k : ℝ) / (q : ℝ) ≤ (k.toNat : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_right hk_le hq_pos.le
        _ ≤ (k.toNat : ℝ) / 1 := div_le_div_of_nonneg_left hk0 zero_lt_one hq1
        _ = (k.toNat : ℝ) := div_one _
    push_cast
    linarith
  have hratio : Tendsto (fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ) - ((k.toNat + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have hpos : (0 : ℝ) < -((k : ℝ) / (q : ℝ) - ((k.toNat + 1 : ℕ) : ℝ)) := by linarith
    simpa [neg_neg] using tendsto_rpow_neg_atTop hpos
  have hsmall : ∀ᶠ x : ℝ in atTop,
      x ^ ((k : ℝ) / (q : ℝ) - ((k.toNat + 1 : ℕ) : ℝ)) * (|g 0| + 1) ≤ 1 := by
    have hlim0 : Tendsto (fun x : ℝ ↦
        x ^ ((k : ℝ) / (q : ℝ) - ((k.toNat + 1 : ℕ) : ℝ)) * (|g 0| + 1)) atTop (𝓝 0) := by
      simpa using hratio.mul_const (|g 0| + 1)
    exact (hlim0.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hx ↦ hx.le
  filter_upwards [eventually_gt_atTop (0 : ℝ), hrep_f,
    PuiseuxGerm.toGerm_eq_coe_iff.mp hrep_h, hg_bd, hsmall] with x hx hfx hhx hgb hsm
  rw [hfx, hhx, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  have h1 : x ^ ((k : ℝ) / (q : ℝ)) * |g (x ^ (-(1 : ℝ) / (q : ℝ)))| ≤
      x ^ ((k : ℝ) / (q : ℝ)) * (|g 0| + 1) :=
    mul_le_mul_of_nonneg_left hgb (Real.rpow_pos_of_pos hx _).le
  have h2 : x ^ ((k : ℝ) / (q : ℝ)) * (|g 0| + 1) ≤ x ^ (k.toNat + 1) := by
    have hsplit : x ^ ((k : ℝ) / (q : ℝ)) =
        x ^ ((k : ℝ) / (q : ℝ) - ((k.toNat + 1 : ℕ) : ℝ)) * x ^ (k.toNat + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]
      congr 1; ring
    rw [hsplit]
    have hpow_pos : 0 < x ^ (k.toNat + 1) := pow_pos hx _
    calc
      x ^ ((k : ℝ) / (q : ℝ) - ((k.toNat + 1 : ℕ) : ℝ)) * x ^ (k.toNat + 1) * (|g 0| + 1)
        = (x ^ ((k : ℝ) / (q : ℝ) - ((k.toNat + 1 : ℕ) : ℝ)) * (|g 0| + 1)) * x ^ (k.toNat + 1) :=
          by ring
      _ ≤ 1 * x ^ (k.toNat + 1) := mul_le_mul_of_nonneg_right hsm hpow_pos.le
      _ = x ^ (k.toNat + 1) := one_mul _
  exact h1.trans h2

/-- **Denef–van den Dries Rational Exponents of $\mathbb{R}_{\mathrm{an}}$**: the subfield of
definable exponents of `toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real` is
precisely $\mathbb{Q}$. -/
theorem definableExponents_restrictedAnalytic :
    (toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real).definableExponents =
      Set.range (Rat.cast : ℚ → ℝ) := by
  apply Set.Subset.antisymm
  · intro r hr
    rw [OMinimalStructure.mem_definableExponents_iff] at hr
    obtain ⟨h, hrep_r⟩ := exists_puiseuxGerm_of_isEventuallyDefinableFun hr
    have hne : h ≠ 0 := by
      intro h0
      have h0_ev : ∀ᶠ x : ℝ in atTop, h.rep x = 0 := by
        rw [h0]; exact PuiseuxGerm.toGerm_eq_coe_iff.mp PuiseuxGerm.toGerm_zero
      obtain ⟨x, hx, hrx, h0x⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hrep_r.and h0_ev)).exists
      rw [h0x] at hrx
      exact (Real.rpow_pos_of_pos hx r).ne' hrx
    rcases PuiseuxGerm.eq_zero_or_exists_ne_zero h with rfl | ⟨q, k, g, hg_an, hg0, hrep_h⟩
    · exact (hne rfl).elim
    · have hneg_inv : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / (q : ℝ))) atTop (𝓝 0) := by
        have hpos : (0 : ℝ) < (1 : ℝ) / (q : ℝ) := by positivity
        simpa [neg_div] using tendsto_rpow_neg_atTop hpos
      have hg_lim : Tendsto (fun x : ℝ ↦ g (x ^ (-(1 : ℝ) / (q : ℝ)))) atTop (𝓝 (g 0)) :=
        hg_an.continuousAt.tendsto.comp hneg_inv
      have hratio_eq : ∀ᶠ x : ℝ in atTop,
          x ^ (r - (k : ℝ) / (q : ℝ)) = g (x ^ (-(1 : ℝ) / (q : ℝ))) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ), hrep_r,
          PuiseuxGerm.toGerm_eq_coe_iff.mp hrep_h] with x hx hrx hhx
        have h1 : x ^ r = x ^ ((k : ℝ) / (q : ℝ)) * g (x ^ (-(1 : ℝ) / (q : ℝ))) := by
          rw [hrx, hhx]
        have h2 : x ^ (r - (k : ℝ) / (q : ℝ)) * x ^ ((k : ℝ) / (q : ℝ)) = x ^ r := by
          rw [← Real.rpow_add hx]; congr 1; ring
        have hpos_k : x ^ ((k : ℝ) / (q : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
        apply mul_right_cancel₀ hpos_k
        rw [h2, h1, mul_comm]
      have hlim_ratio : Tendsto (fun x : ℝ ↦ x ^ (r - (k : ℝ) / (q : ℝ))) atTop (𝓝 (g 0)) :=
        hg_lim.congr' (hratio_eq.mono fun _ h ↦ h.symm)
      have hr_eq : r = (k : ℝ) / (q : ℝ) := by
        rcases lt_trichotomy r ((k : ℝ) / (q : ℝ)) with hlt | heq | hgt
        · exfalso
          have hpos : (0 : ℝ) < -(r - (k : ℝ) / (q : ℝ)) := by linarith
          have hlim0 : Tendsto (fun x : ℝ ↦ x ^ (r - (k : ℝ) / (q : ℝ))) atTop (𝓝 0) := by
            simpa [neg_neg] using tendsto_rpow_neg_atTop hpos
          exact hg0 (tendsto_nhds_unique hlim_ratio hlim0)
        · exact heq
        · exfalso
          have hpos : (0 : ℝ) < r - (k : ℝ) / (q : ℝ) := by linarith
          have hlim_top : Tendsto (fun x : ℝ ↦ x ^ (r - (k : ℝ) / (q : ℝ))) atTop atTop :=
            tendsto_rpow_atTop hpos
          have hlt_bd : ∀ᶠ x : ℝ in atTop, x ^ (r - (k : ℝ) / (q : ℝ)) < g 0 + 1 :=
            hlim_ratio.eventually (Iio_mem_nhds (lt_add_one (g 0)))
          have hgt_bd : ∀ᶠ x : ℝ in atTop, g 0 + 1 < x ^ (r - (k : ℝ) / (q : ℝ)) :=
            hlim_top.eventually (eventually_gt_atTop (g 0 + 1))
          obtain ⟨_, h1, h2⟩ := (hlt_bd.and hgt_bd).exists
          linarith
      refine ⟨(k : ℚ) / (q : ℚ), ?_⟩
      push_cast
      exact hr_eq.symm
  · rintro _ ⟨q, rfl⟩
    exact OMinimalStructure.ratCast_mem_definableExponents _ q

end Real
