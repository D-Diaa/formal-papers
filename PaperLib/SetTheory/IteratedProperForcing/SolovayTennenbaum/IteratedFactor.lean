module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.IteratedForcing

/-!
# Intermediate Factoring, Stage-Factor Generics, and Absorption

Develops the generic-extension factoring and absorption infrastructure for the length-`κ`
finite-support ccc iteration constructed in `IteratedForcing.lean`:

1. **Minimality of generic extensions**: `ZFClass.IsZFModel.nameVal_mem_of_gSet_mem` and
   `ZFClass.genericExtension_subset_of_gSet_mem` show via internal transfinite recursion that any
   transitive `ZF`-model `N ⊇ M` containing the set `gSet` of elements of `G` contains the entire
   generic extension `M.genericExtension G`.
2. **Downward absoluteness of ccc**: `ZFClass.hasModelCCC_of_subset_of_modelOmegaOne_eq` shows
   that if `N₁ ⊆ N₂` are transitive `ZFC`-models with `N₁.modelOmegaOne = N₂.modelOmegaOne`, then
   any poset in `N₁` that is `N₂`-ccc is already `N₁`-ccc.
3. **Intermediate and stage-factor generic filters**: `ZFClass.isGenericFilter_iterRestrict`
   extracts intermediate `M`-generic filters `G_α = G ∩ P_α`, and
   `ZFClass.isGenericFilter_stageFactor` extracts the `M[G_α]`-generic stage-factor filter `H_α`
   for `(θ_α, nameVal G_α (leName α), ∅)` inside `M[G_{α+1}]`.
4. **Absorption lemma**: `ZFClass.exists_stage_absorb_subset` and
   `ZFClass.nameVal_restrictRelName_decodeRelName_eq` show that every subset `Y ∈ M[G]` of a
   ground set `X ∈ M` of `M`-size `< κ` is coded by a ground function `g` from `X` into countable
   subsets of `U` whose conditions all lie in `P_β` for some stage `β < κ`, so `Y ∈ M[G_β]` and
   `restrictRelName (P_α) ∅ θ₀ (decodeRelName U ∅ θ₀ g)` evaluates to `Y` in `M[G_α]` for every
   `β ≤ α ≤ κ`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFClass

section IteratedFactor

variable {M : ZFClass.{u}}

/-! ### 1. Generic Extension Minimality and Downward Absoluteness of CCC -/

/-- Any transitive `ZF`-model class `N` containing a set `gSet` coding `G` is closed under
`ZFSet.nameVal G` on all names `τ ∈ N`. -/
theorem IsZFModel.nameVal_mem_of_gSet_mem {N : ZFClass.{u}} (hN : N.IsZFModel)
    {G : Set ZFSet.{u}} {gSet τ : ZFSet.{u}} (hgN : gSet ∈ N)
    (hgSpec : ∀ p, p ∈ gSet ↔ p ∈ G) (hτN : τ ∈ N) :
    ZFSet.nameVal G τ ∈ N := by
  have htr := hN.isTransitiveClass
  have hrud := hN.isRudimentaryClosed
  have hcomp := hN.satisfiesComprehension
  let T : ZFSet.{u} := ({τ} : ZFSet.{u}).transitiveClosure
  have hTN : T ∈ N := hN.stTransitiveClsre_mem (hrud.singleton_mem hτN)
  have hTtr : T.IsTransitive := ZFSet.isTransitive_transitiveClosure {τ}
  have hτT : τ ∈ T := ZFSet.mem_transitiveClosure_of_mem (ZFSet.mem_singleton.mpr rfl)
  let θ : Ordinal.{u} := τ.rank + 1
  have hτrN : τ.rank.toZFSet ∈ N := hN.stRk_toZFSet_mem hτN
  have hθN : θ.toZFSet ∈ N := by
    have hEq : θ.toZFSet = insert τ.rank.toZFSet τ.rank.toZFSet := by
      simp [θ, Ordinal.toZFSet_add_one]
    exact hEq ▸ hrud.insert_mem hτrN hτrN
  let Step : N → N → N → Prop := fun _ g y ↦
    let prev := g.1.ran.sUnion
    ∀ z : N, z.1 ∈ y.1 ↔
      ∃ u v : N, z.1 = ZFSet.pair u.1 v.1 ∧ u.1 ∈ T ∧
        (∀ σ p : N, ZFSet.pair σ.1 p.1 ∈ u.1 → σ.1 ∈ prev.dom) ∧
        (∀ w : N, w.1 ∈ v.1 ↔
          ∃ σ p : N, ZFSet.pair σ.1 p.1 ∈ u.1 ∧ p.1 ∈ gSet ∧
            ZFSet.pair σ.1 w.1 ∈ prev)
  -- `Step` is first-order definable in `N`.
  have hStepDef : N.StDef 3 (fun xs ↦ Step (xs 0) (xs 1) (xs 2)) := by
    have hdomCond : N.StDef 2 (fun ys ↦
        ∀ σ p : N, ZFSet.pair σ.1 p.1 ∈ (ys 0).1 → σ.1 ∈ (ys 1).1) :=
      (StDef.all <| StDef.all <|
        ((isDef_pairMem htr).relabel ![1, 0, 2]).imp (StDef.of_mem 1 3)).congr fun ys ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
    have hvalCond : N.StDef 3 (fun ys ↦
        ∀ w : N, w.1 ∈ (ys 1).1 ↔
          ∃ σ p : N, ZFSet.pair σ.1 p.1 ∈ (ys 0).1 ∧ p.1 ∈ gSet ∧
            ZFSet.pair σ.1 w.1 ∈ (ys 2).1) :=
      (StDef.all <| (StDef.of_mem 0 2).iff <| StDef.ex <| StDef.ex <|
        ((isDef_pairMem htr).relabel ![1, 0, 3]).and <|
        (StDef.of_mem_const 0 ⟨gSet, hgN⟩).and <|
        ((isDef_pairMem htr).relabel ![1, 2, 5])).congr fun ys ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
    refine (StDef.ex <| StDef.ex <| StDef.ex <|
      ((isDef_isRan htr).relabel ![4, 2]).and <|
      ((isDef_isSUnion htr).relabel ![2, 1]).and <|
      ((isDef_isDom htr).relabel ![1, 0]).and <|
      StDef.all <| (StDef.of_mem 0 6).iff <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        (StDef.of_mem_const 1 ⟨T, hTN⟩).and <|
        (hdomCond.relabel ![1, 3]).and <|
        (hvalCond.relabel ![1, 0, 4])).congr fun xs ↦ ?_
    simp only [Step, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine ⟨fun hall ↦ ?_, fun ⟨r, prev, d, hr, hprev, hd, hall⟩ z ↦ ?_⟩
    · have hrN := hN.ran_mem (xs 1).2
      have hprevN := hrud.sUnion_mem hrN
      have hdN := hN.stDmMem hprevN
      exact ⟨⟨_, hrN⟩, ⟨_, hprevN⟩, ⟨_, hdN⟩, rfl, rfl, rfl, hall⟩
    · have hprevEq : prev.1 = (xs 1).1.ran.sUnion := by rw [hprev, hr]
      have hdEq : d.1 = ((xs 1).1.ran.sUnion).dom := by rw [hd, hprevEq]
      simpa only [hprevEq, hdEq] using hall z
  have hStepExUniq : ∀ (α : Ordinal.{u}) (hα : α < θ) (g : N),
      N.IsRecSeq Step ⟨α.toZFSet, hN.stToZFSet_mm_ofle hα.le hθN⟩ g →
      ∃! y : N, Step ⟨α.toZFSet, hN.stToZFSet_mm_ofle hα.le hθN⟩ g y := by
    intro α _ g _
    let prev : ZFSet.{u} := g.1.ran.sUnion
    have hprevN : prev ∈ N := hrud.sUnion_mem (hN.ran_mem g.2)
    let R : ZFSet.{u} := prev.ran
    have hRN : R ∈ N := hN.ran_mem hprevN
    let PR : ZFSet.{u} := N.powersetIn R
    have hPRN : PR ∈ N := hN.powersetIn_mem hRN
    let y : ZFSet.{u} := (T.prod PR).sep fun z ↦
      ∃ u v : N, z = ZFSet.pair u.1 v.1 ∧ u.1 ∈ T ∧
        (∀ σ p : N, ZFSet.pair σ.1 p.1 ∈ u.1 → σ.1 ∈ prev.dom) ∧
        (∀ w : N, w.1 ∈ v.1 ↔
          ∃ σ p : N, ZFSet.pair σ.1 p.1 ∈ u.1 ∧ p.1 ∈ gSet ∧
            ZFSet.pair σ.1 w.1 ∈ prev)
    have hyN : y ∈ N := by
      have hdN : prev.dom ∈ N := hN.stDmMem hprevN
      have hDef : N.StDef 1 (fun xs ↦
          ∃ u v : N, (xs 0).1 = ZFSet.pair u.1 v.1 ∧ u.1 ∈ T ∧
            (∀ σ p : N, ZFSet.pair σ.1 p.1 ∈ u.1 → σ.1 ∈ prev.dom) ∧
            (∀ w : N, w.1 ∈ v.1 ↔
              ∃ σ p : N, ZFSet.pair σ.1 p.1 ∈ u.1 ∧ p.1 ∈ gSet ∧
                ZFSet.pair σ.1 w.1 ∈ prev)) :=
        (StDef.ex <| StDef.ex <|
          ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
          (StDef.of_mem_const 1 ⟨T, hTN⟩).and <|
          (StDef.all <| StDef.all <|
            ((isDef_pairMem htr).relabel ![1, 0, 3]).imp
              (StDef.of_mem_const 1 ⟨prev.dom, hdN⟩)).and <|
          (StDef.all <| (StDef.of_mem 0 1).iff <| StDef.ex <| StDef.ex <|
            ((isDef_pairMem htr).relabel ![1, 0, 4]).and <|
            (StDef.of_mem_const 0 ⟨gSet, hgN⟩).and <|
            (stDef_pairMem_const htr ⟨prev, hprevN⟩ 1 2))).congr fun xs ↦ by
              simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val]
      exact hDef.sep_mem htr hcomp (hrud.prod_mem hTN hPRN)
    refine ⟨⟨y, hyN⟩, fun z ↦ ?_, fun y' hy' ↦ Subtype.ext (ZFSet.ext fun z ↦ ?_)⟩
    · rw [ZFSet.mem_sep]
      refine ⟨fun h ↦ h.2, fun ⟨u, v, hz, huT, hdom, hv⟩ ↦ ?_⟩
      refine ⟨?_, u, v, hz, huT, hdom, hv⟩
      rw [hz, ZFSet.pair_mem_prod]
      refine ⟨huT, mem_powersetIn_iff.mpr ⟨fun w hw ↦ ?_, v.2⟩⟩
      obtain ⟨σ, _, _, _, hσw⟩ := (hv ⟨w, htr.mem_of_mem v.2 hw⟩).mp hw
      exact ZFSet.mem_ran_iff.mpr ⟨σ.1, hσw⟩
    · refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨u, v, hzEq, huT, hdom, hv⟩ := (hy' ⟨z, htr.mem_of_mem y'.2 hz⟩).mp hz
        dsimp only at hzEq
        dsimp only [y]
        refine ZFSet.mem_sep.mpr ⟨?_, u, v, hzEq, huT, hdom, hv⟩
        rw [hzEq, ZFSet.pair_mem_prod]
        refine ⟨huT, mem_powersetIn_iff.mpr ⟨fun w hw ↦ ?_, v.2⟩⟩
        obtain ⟨σ, _, _, _, hσw⟩ := (hv ⟨w, htr.mem_of_mem v.2 hw⟩).mp hw
        exact ZFSet.mem_ran_iff.mpr ⟨σ.1, hσw⟩
      · dsimp only [y] at hz
        exact (hy' ⟨z, htr.mem_of_mem hyN hz⟩).mpr (ZFSet.mem_sep.mp hz).2
  obtain ⟨⟨F, hFM⟩, hFrec, _⟩ := hN.transfiniteRecursion hθN hStepDef hStepExUniq
  have hFdom : F.dom = θ.toZFSet := hFrec.2.2.1
  -- Soundness: every pair `pair u v` in `F(γ)` satisfies `u ∈ T` and `v = nameVal G u`.
  have hSound : ∀ γ < θ, ∀ y, ZFSet.pair γ.toZFSet y ∈ F →
      ∀ u v, ZFSet.pair u v ∈ y → u ∈ T ∧ v = ZFSet.nameVal G u := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro hγθ y hγy u v huv
      have hγmem : γ.toZFSet ∈ θ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγθ
      have hγN := htr.mem_of_mem hθN hγmem
      have hyN := pair_right_mem htr (htr.mem_of_mem hFM hγy)
      have hStepγ := hFrec.2.2.2 ⟨γ.toZFSet, hγN⟩ hγmem
        ⟨ZFSet.funcRestrict F γ.toZFSet, hN.funcRestrict_mem hFM hγN⟩ ⟨y, hyN⟩ rfl hγy
      obtain ⟨u', v', hEq, hu'T, hdom, hv'⟩ :=
        (hStepγ ⟨ZFSet.pair u v, htr.mem_of_mem hyN huv⟩).mp huv
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hprevSound : ∀ σ w,
          ZFSet.pair σ w ∈ (ZFSet.funcRestrict F γ.toZFSet).ran.sUnion →
          w = ZFSet.nameVal G σ := by
        intro σ w hσw
        obtain ⟨yβ, hyβ, hσwy⟩ := ZFSet.mem_sUnion.mp hσw
        obtain ⟨βz, hβy⟩ := ZFSet.mem_ran_iff.mp hyβ
        obtain ⟨hβF, hβγ⟩ := ZFSet.pair_mem_funcRestrict_iff.mp hβy
        obtain ⟨β, hβlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβγ
        exact (ih β hβlt (hβlt.trans hγθ) yβ hβF σ w hσwy).2
      refine ⟨hu'T, ZFSet.ext fun w ↦ ?_⟩
      rw [ZFSet.mem_nameVal_iff]
      refine ⟨fun hw ↦ ?_, fun ⟨σ, p, hpG, hσp, hwEq⟩ ↦ ?_⟩
      · obtain ⟨σ, p, hσp, hpg, hσw⟩ := (hv' ⟨w, htr.mem_of_mem v'.2 hw⟩).mp hw
        exact ⟨σ.1, p.1, (hgSpec p.1).mp hpg, hσp, (hprevSound σ.1 w hσw).symm⟩
      · have hσN : σ ∈ N := pair_left_mem htr (htr.mem_of_mem u'.2 hσp)
        have hpN : p ∈ N := pair_right_mem htr (htr.mem_of_mem u'.2 hσp)
        have hσdom := hdom ⟨σ, hσN⟩ ⟨p, hpN⟩ hσp
        obtain ⟨w', hσw'⟩ := ZFSet.mem_dom_iff.mp hσdom
        have hw'Eq : w' = w := (hprevSound σ w' hσw').trans hwEq
        have hwN : w ∈ N := hw'Eq ▸ pair_right_mem htr (htr.mem_of_mem
          (hrud.sUnion_mem (hN.ran_mem (hN.funcRestrict_mem hFM hγN))) hσw')
        exact (hv' ⟨w, hwN⟩).mpr
          ⟨⟨σ, hσN⟩, ⟨p, hpN⟩, hσp, (hgSpec p).mpr hpG, hw'Eq ▸ hσw'⟩
  -- Completeness: for every `u ∈ T` with `u.rank < θ`, `pair u (nameVal G u) ∈ F(u.rank)`.
  have hComplete : ∀ u, u ∈ T → u.rank < θ →
      ∃ y, ZFSet.pair u.rank.toZFSet y ∈ F ∧ ZFSet.pair u (ZFSet.nameVal G u) ∈ y := by
    intro u
    induction u using
        (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
    | h u ih =>
      intro huT hurθ
      have huN : u ∈ N := htr.mem_of_mem hTN huT
      have hrmem : u.rank.toZFSet ∈ θ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hurθ
      have hrN : u.rank.toZFSet ∈ N := htr.mem_of_mem hθN hrmem
      obtain ⟨y, hry⟩ := ZFSet.mem_dom_iff.mp (by rw [hFdom]; exact hrmem)
      have hyN : y ∈ N := pair_right_mem htr (htr.mem_of_mem hFM hry)
      have hStepR := hFrec.2.2.2 ⟨u.rank.toZFSet, hrN⟩ hrmem
        ⟨ZFSet.funcRestrict F u.rank.toZFSet, hN.funcRestrict_mem hFM hrN⟩ ⟨y, hyN⟩ rfl hry
      let prev := (ZFSet.funcRestrict F u.rank.toZFSet).ran.sUnion
      have hprevN : prev ∈ N := hrud.sUnion_mem (hN.ran_mem (hN.funcRestrict_mem hFM hrN))
      have hpairMem : ∀ σ p, ZFSet.pair σ p ∈ u →
          ZFSet.pair σ (ZFSet.nameVal G σ) ∈ prev := by
        intro σ p hσp
        have hσs : ({σ} : ZFSet.{u}) ∈ ZFSet.pair σ p := by
          rw [ZFSet.pair]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
        have hσT : σ ∈ T := hTtr.mem_trans (ZFSet.mem_singleton.mpr rfl)
          (hTtr.mem_trans hσs (hTtr.mem_trans hσp huT))
        have hσrk : σ.rank < u.rank :=
          (ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl)).trans
            ((ZFSet.rank_lt_of_mem hσs).trans (ZFSet.rank_lt_of_mem hσp))
        obtain ⟨yσ, hyσF, hσy⟩ := ih σ hσrk hσT (hσrk.trans hurθ)
        refine ZFSet.mem_sUnion.mpr ⟨yσ, ZFSet.mem_ran_iff.mpr ⟨σ.rank.toZFSet,
          ZFSet.pair_mem_funcRestrict_iff.mpr
            ⟨hyσF, Ordinal.toZFSet_mem_toZFSet_iff.mpr hσrk⟩⟩, hσy⟩
      have hprevSound : ∀ σ w, ZFSet.pair σ w ∈ prev → w = ZFSet.nameVal G σ := by
        intro σ w hσw
        obtain ⟨yβ, hyβ, hσwy⟩ := ZFSet.mem_sUnion.mp hσw
        obtain ⟨βz, hβy⟩ := ZFSet.mem_ran_iff.mp hyβ
        obtain ⟨hβF, hβr⟩ := ZFSet.pair_mem_funcRestrict_iff.mp hβy
        obtain ⟨β, hβlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβr
        exact (hSound β (hβlt.trans hurθ) yβ hβF σ w hσwy).2
      have hvalN : ZFSet.nameVal G u ∈ N := by
        have hDef : N.StDef 1 (fun xs ↦
            ∃ σ p : N, ZFSet.pair σ.1 p.1 ∈ u ∧ p.1 ∈ gSet ∧
              ZFSet.pair σ.1 (xs 0).1 ∈ prev) :=
          (StDef.ex <| StDef.ex <|
            (stDef_pairMem_const htr ⟨u, huN⟩ 1 0).and <|
            (StDef.of_mem_const 0 ⟨gSet, hgN⟩).and <|
            (stDef_pairMem_const htr ⟨prev, hprevN⟩ 1 2)).congr fun xs ↦ by
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hEq : ZFSet.nameVal G u = prev.ran.sep fun w ↦
            ∃ σ p : N, ZFSet.pair σ.1 p.1 ∈ u ∧ p.1 ∈ gSet ∧
              ZFSet.pair σ.1 w ∈ prev :=
          ZFSet.ext fun w ↦ by
            rw [ZFSet.mem_nameVal_iff, ZFSet.mem_sep]
            refine ⟨fun ⟨σ, p, hpG, hσp, hwEq⟩ ↦ ?_, fun ⟨_, σ, p, hσp, hpg, hσw⟩ ↦
              ⟨σ.1, p.1, (hgSpec p.1).mp hpg, hσp, (hprevSound σ.1 w hσw).symm⟩⟩
            have hmem := hwEq ▸ hpairMem σ p hσp
            exact ⟨ZFSet.mem_ran_iff.mpr ⟨σ, hmem⟩,
              ⟨σ, pair_left_mem htr (htr.mem_of_mem huN hσp)⟩,
              ⟨p, pair_right_mem htr (htr.mem_of_mem huN hσp)⟩,
              hσp, (hgSpec p).mpr hpG, hmem⟩
        exact hEq ▸ hDef.sep_mem htr hcomp (hN.ran_mem hprevN)
      refine ⟨y, hry, (hStepR ⟨ZFSet.pair u (ZFSet.nameVal G u),
          hrud.pair_mem huN hvalN⟩).mpr ⟨⟨u, huN⟩, ⟨ZFSet.nameVal G u, hvalN⟩, rfl, huT,
        fun σ p hσp ↦ ZFSet.mem_dom_iff.mpr ⟨_, hpairMem σ.1 p.1 hσp⟩, fun w ↦ ?_⟩⟩
      rw [ZFSet.mem_nameVal_iff]
      refine ⟨fun ⟨σ, p, hpG, hσp, hwEq⟩ ↦
          ⟨⟨σ, pair_left_mem htr (htr.mem_of_mem huN hσp)⟩,
            ⟨p, pair_right_mem htr (htr.mem_of_mem huN hσp)⟩,
            hσp, (hgSpec p).mpr hpG, hwEq ▸ hpairMem σ p hσp⟩,
        fun ⟨σ, p, hσp, hpg, hσw⟩ ↦ ⟨σ.1, p.1, (hgSpec p.1).mp hpg, hσp,
          (hprevSound σ.1 w.1 hσw).symm⟩⟩
  obtain ⟨y, hyF, hτy⟩ := hComplete τ hτT (Order.lt_succ τ.rank)
  exact pair_right_mem htr (htr.mem_of_mem (pair_right_mem htr (htr.mem_of_mem hFM hyF)) hτy)

/-- **Minimality of Generic Extensions**: if `N` is a transitive `ZF`-model class containing `M`
and a set `gSet` coding `G`, then `M.genericExtension G ⊆ N`. -/
theorem genericExtension_subset_of_gSet_mem {N : ZFClass.{u}} (hN : N.IsZFModel)
    (hMN : M ⊆ N) {G : Set ZFSet.{u}} {gSet : ZFSet.{u}} (hgN : gSet ∈ N)
    (hgSpec : ∀ p, p ∈ gSet ↔ p ∈ G) :
    M.genericExtension G ⊆ N := by
  rintro x ⟨τ, hτM, rfl⟩
  exact hN.nameVal_mem_of_gSet_mem hgN hgSpec (hMN hτM)

/-- **Downward Absoluteness of CCC**: if `N₁ ⊆ N₂` are transitive `ZFC`-model classes with
`N₁.modelOmegaOne = N₂.modelOmegaOne`, then any poset in `N₁` that is `N₂`-ccc is `N₁`-ccc. -/
theorem hasModelCCC_of_subset_of_modelOmegaOne_eq {N₁ N₂ : ZFClass.{u}}
    (hN₁ : N₁.IsZFCModel) (hN₂ : N₂.IsZFCModel)
    (hsub : N₁ ⊆ N₂) (hω1 : N₁.modelOmegaOne = N₂.modelOmegaOne)
    {pSet leSet one : ZFSet.{u}}
    (hp1 : pSet ∈ N₁) (hle1 : leSet ∈ N₁) (hone1 : one ∈ N₁)
    (hCCC₂ : N₂.HasModelCCC pSet leSet one) :
    N₁.HasModelCCC pSet leSet one := by
  rw [hN₁.hasModelCCC_iff_countable]
  refine ⟨hCCC₂.1, hp1, hle1, hone1, fun A hA1 hAsub hAanti ↦ ?_⟩
  obtain ⟨ν, hνC1, b, hb1, hbBij⟩ := hN₁.exists_isInnerModelCardinal_bij hA1
  have hA2cnt : N₂.IsModelCountable A :=
    (hN₂.hasModelCCC_iff_countable.mp hCCC₂).2.2.2.2 A (hsub hA1) hAsub hAanti
  obtain ⟨_, ι, hι2, hιInj⟩ := hA2cnt
  have hZF₂ := hN₂.isZFModel
  have hωM2 := hZF₂.stOmg0_toZFSet_mem
  have hω1Spec2 := hZF₂.modelOmegaOne_spec
  have hνlt : ν < N₁.modelOmegaOne := by
    rw [hω1]
    by_contra hge
    have hle : N₂.modelOmegaOne ≤ ν := le_of_not_gt hge
    have hcomp2 : ZFSet.funcComp ν.toZFSet Ordinal.omega0.toZFSet b ι ∈ N₂ :=
      hZF₂.funcComp_mem (hsub hνC1.1) (hsub hA1) hωM2 (hsub hb1) hι2 hbBij.1.1
    have hcompInj : ZFSet.IsZFInjection ν.toZFSet Ordinal.omega0.toZFSet
        (ZFSet.funcComp ν.toZFSet Ordinal.omega0.toZFSet b ι) :=
      ZFSet.isZFInjection_funcComp hbBij.isZFInjection hιInj
    let f := ZFSet.funcRestrict (ZFSet.funcComp ν.toZFSet Ordinal.omega0.toZFSet b ι)
      N₂.modelOmegaOne.toZFSet
    have hf2 : f ∈ N₂ := hZF₂.funcRestrict_mem hcomp2 hω1Spec2.2.1.1
    have hsubν : N₂.modelOmegaOne.toZFSet ⊆ ν.toZFSet := fun x hx ↦ by
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le hle)
    have hfInj : ZFSet.IsZFInjection N₂.modelOmegaOne.toZFSet Ordinal.omega0.toZFSet f := by
      refine ⟨⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ y h1 h2 ↦ ?_⟩
      · obtain ⟨hz', x, hx, y, rfl⟩ := ZFSet.mem_funcRestrict_iff.mp hz
        exact ZFSet.pair_mem_prod.mpr ⟨hx, (ZFSet.pair_mem_prod.mp (hcompInj.1.1 hz')).2⟩
      · obtain ⟨y, hay, huniq⟩ := hcompInj.1.2 a (hsubν ha)
        refine ⟨y, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hay, ha⟩, fun c hc ↦
          huniq c (ZFSet.pair_mem_funcRestrict_iff.mp hc).1⟩
      · exact hcompInj.2 a₁ (hsubν ha₁) a₂ (hsubν ha₂) y
          (ZFSet.pair_mem_funcRestrict_iff.mp h1).1 (ZFSet.pair_mem_funcRestrict_iff.mp h2).1
    exact hZF₂.stNot_exists_isZFInjection_of_isInnerModelCrdnal
      hω1Spec2.2.1 hω1Spec2.1 ⟨f, hf2, hfInj⟩
  exact hN₁.isModelCountable_iff_lt_modelOmegaOne.mpr
    ⟨hA1, ν, hνlt, ZFSet.funcInv A ν.toZFSet b,
      hN₁.isZFModel.funcInv_mem hνC1.1 hA1 hb1,
      (ZFSet.isZFBijection_funcInv hbBij).isZFInjection⟩

/-! ### 2. Intermediate Filters and Stage-Factor Generics -/

/-- Parameter-free first-order formula asserting `IsModelDenseSubset (xs 0) (xs 1) (xs 2)`. -/
def denseFormula : Language.set.BoundedFormula Empty 3 :=
  (BoundedFormula.all <|
    (setVar (Fin.last 3)).bdMem (setVar (2 : Fin 3).castSucc) ⟹
    (setVar (Fin.last 3)).bdMem (setVar (0 : Fin 3).castSucc)) ⊓
  (BoundedFormula.all <|
    (setVar (Fin.last 3)).bdMem (setVar (0 : Fin 3).castSucc) ⟹
    (BoundedFormula.ex <|
      (setVar (Fin.last 4)).bdMem (setVar (2 : Fin 3).castSucc.castSucc) ⊓
      pairMemFormula (Fin.last 4) (Fin.last 3).castSucc (1 : Fin 3).castSucc.castSucc))

theorem denseFormula_def :
    denseFormula =
      ((BoundedFormula.all <|
          (setVar (Fin.last 3)).bdMem (setVar (2 : Fin 3).castSucc) ⟹
          (setVar (Fin.last 3)).bdMem (setVar (0 : Fin 3).castSucc)) ⊓
        (BoundedFormula.all <|
          (setVar (Fin.last 3)).bdMem (setVar (0 : Fin 3).castSucc) ⟹
          (BoundedFormula.ex <|
            (setVar (Fin.last 4)).bdMem (setVar (2 : Fin 3).castSucc.castSucc) ⊓
            pairMemFormula (Fin.last 4) (Fin.last 3).castSucc
              (1 : Fin 3).castSucc.castSucc))) :=
  rfl

@[simp]
theorem realize_denseFormula (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed)
    (xs : Fin 3 → M) :
    denseFormula.Realize Empty.elim xs ↔
      IsModelDenseSubset (xs 0).1 (xs 1).1 (xs 2).1 := by
  simp only [denseFormula_def, isModelDenseSubset_iff, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    realize_pairMemFormula hM hrud, Term.realize_bdMem, relMap_memSymb, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  refine and_congr
    ⟨fun h x hx ↦ h ⟨x, hM.mem_of_mem (xs 2).2 hx⟩ hx, fun h x hx ↦ h hx⟩
    ⟨fun h p hp ↦ by
        obtain ⟨d, hd, hdp⟩ := h ⟨p, hM.mem_of_mem (xs 0).2 hp⟩ hp
        exact ⟨d.1, hd, hdp⟩,
     fun h p hp ↦ by
        obtain ⟨d, hd, hdp⟩ := h p.1 hp
        exact ⟨⟨d, hM.mem_of_mem (xs 2).2 hd⟩, hd, hdp⟩⟩

/-- Restricting an `M`-generic filter `G` on `P_κ` to an intermediate stage `P_α` yields an
`M`-generic filter `G_α = G ∩ P_α` on `(P_α, leP_α, ∅)`. -/
theorem isGenericFilter_iterRestrict (hZF : M.IsZFModel) {α : Ordinal.{u}}
    {Pα lePα Pκ lePκ : ZFSet.{u}} {G : Set ZFSet.{u}}
    (hαM : α.toZFSet ∈ M) (hPκM : Pκ ∈ M)
    (hPα : ZFSet.IsZFForcingPoset Pα lePα ∅)
    (hPsub : Pα ⊆ Pκ)
    (hleSub : ∀ p' ∈ Pα, ∀ p ∈ Pα, ZFSet.pair p' p ∈ lePα ↔ ZFSet.pair p' p ∈ lePκ)
    (hProjLe : ∀ r ∈ Pκ, ZFSet.funcRestrict r α.toZFSet ∈ Pα ∧
      ZFSet.pair r (ZFSet.funcRestrict r α.toZFSet) ∈ lePκ)
    (hleRest : ∀ p' p, ZFSet.pair p' p ∈ lePκ →
      ZFSet.pair (ZFSet.funcRestrict p' α.toZFSet) (ZFSet.funcRestrict p α.toZFSet) ∈ lePα)
    (hfuncId : ∀ p ∈ Pα, ZFSet.funcRestrict p α.toZFSet = p)
    (hAmalg : ∀ r ∈ Pκ, ∀ q ∈ Pα,
      ZFSet.pair q (ZFSet.funcRestrict r α.toZFSet) ∈ lePα →
      ∃ r' ∈ Pκ, ZFSet.pair r' r ∈ lePκ ∧ ZFSet.pair r' q ∈ lePκ ∧
        ZFSet.funcRestrict r' α.toZFSet = q)
    (hG : M.IsGenericFilter Pκ lePκ ∅ G) :
    M.IsGenericFilter Pα lePα ∅ {p | p ∈ G ∧ p ∈ Pα} := by
  have htr := hZF.isTransitiveClass
  refine ⟨fun p hp ↦ hp.2, ⟨hG.2.1, hPα.1⟩, fun p hp q hq hpq ↦
      ⟨hG.2.2.1 p hp.1 q (hPsub hq) ((hleSub p hp.2 q hq).mp hpq), hq⟩,
    fun p₁ hp₁ p₂ hp₂ ↦ ?_, fun D hDM hDsub hDdense ↦ ?_⟩
  · obtain ⟨r, hrG, hrp₁, hrp₂⟩ := hG.2.2.2.1 p₁ hp₁.1 p₂ hp₂.1
    have hrκ : r ∈ Pκ := hG.1 r hrG
    obtain ⟨hrα, hrrα⟩ := hProjLe r hrκ
    refine ⟨ZFSet.funcRestrict r α.toZFSet,
      ⟨hG.2.2.1 r hrG _ (hPsub hrα) hrrα, hrα⟩,
      hfuncId p₁ hp₁.2 ▸ hleRest r p₁ hrp₁,
      hfuncId p₂ hp₂.2 ▸ hleRest r p₂ hrp₂⟩
  · let D' : ZFSet.{u} := Pκ.sep fun r ↦ ZFSet.funcRestrict r α.toZFSet ∈ D
    have hD'M : D' ∈ M := by
      have hDef : M.StDef 1 (fun xs ↦ ZFSet.funcRestrict (xs 0).1 α.toZFSet ∈ D) :=
        (StDef.ex <| StDef.ex <|
          (StDef.of_const_eq 1 ⟨α.toZFSet, hαM⟩).and <|
          ((isDef_isFuncRestrict htr).relabel ![2, 1, 0]).and <|
          (StDef.of_mem_const 0 ⟨D, hDM⟩)).congr fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Subtype.ext_iff]
            exact ⟨fun h ↦ ⟨⟨α.toZFSet, hαM⟩,
                ⟨_, hZF.funcRestrict_mem (xs 0).2 hαM⟩, rfl, rfl, h⟩,
              fun ⟨a, r, ha, hr, hD⟩ ↦ by rwa [hr, ha] at hD⟩
      exact hDef.sep_mem htr hZF.satisfiesComprehension hPκM
    have hD'dense : ∀ r ∈ Pκ, ∃ r' ∈ D', ZFSet.pair r' r ∈ lePκ := by
      intro r hr
      obtain ⟨q, hqD, hqr⟩ := hDdense (ZFSet.funcRestrict r α.toZFSet) (hProjLe r hr).1
      obtain ⟨r', hr'κ, hr'r, _, hr'rest⟩ := hAmalg r hr q (hDsub hqD) hqr
      exact ⟨r', ZFSet.mem_sep.mpr ⟨hr'κ, hr'rest.symm ▸ hqD⟩, hr'r⟩
    obtain ⟨r, hrG, hrD'⟩ := hG.2.2.2.2 D' hD'M ZFSet.sep_subset hD'dense
    obtain ⟨hrκ, hrrestD⟩ := ZFSet.mem_sep.mp hrD'
    obtain ⟨hrα, hrrα⟩ := hProjLe r hrκ
    exact ⟨ZFSet.funcRestrict r α.toZFSet,
      ⟨hG.2.2.1 r hrG _ (hPsub hrα) hrrα, hrα⟩, hrrestD⟩

/-- Extraction of the stage-`α` factor generic filter `H_α` from `G_{α+1}` over `M[G_α]`:
`H_α = {q ∈ θ α | ∃ p ∈ G_{α+1}, p.coordVal α.toZFSet = q}` belongs to `M[G_{α+1}]` and is
`M[G_α]`-generic for `(θ α, nameVal G_α (leName α), ∅)`. -/
theorem isGenericFilter_stageFactor (hM : M.IsZFCModel) {α : Ordinal.{u}}
    {Pα lePα θα leNα Pα1 lePα1 : ZFSet.{u}} {Gα Gα1 : Set ZFSet.{u}}
    (hαM : α.toZFSet ∈ M)
    (hPαM : Pα ∈ M) (hlePαM : lePα ∈ M) (hθαM : θα ∈ M) (hleNαM : leNα ∈ M)
    (hPα1M : Pα1 ∈ M) (hlePα1M : lePα1 ∈ M)
    (hPα : ZFSet.IsZFForcingPoset Pα lePα ∅) (hPα1 : ZFSet.IsZFForcingPoset Pα1 lePα1 ∅)
    (hFCCC : M.ForcesCCCOn Pα lePα ∅ ∅ θα leNα)
    (h0θ : (∅ : ZFSet.{u}) ∈ θα)
    (hPsub : Pα ⊆ Pα1)
    (hProjLe : ∀ r ∈ Pα1, ZFSet.funcRestrict r α.toZFSet ∈ Pα ∧
      ZFSet.pair r (ZFSet.funcRestrict r α.toZFSet) ∈ lePα1)
    (hSucc1 : ∀ p ∈ Pα1, p.coordVal α.toZFSet ∈ θα)
    (hSucc2 : ∀ p' ∈ Pα1, ∀ p ∈ Pα1,
      ZFSet.pair p' p ∈ lePα1 ↔
        ZFSet.pair (ZFSet.funcRestrict p' α.toZFSet) (ZFSet.funcRestrict p α.toZFSet) ∈ lePα ∧
        ZFSet.StFrcsMem Pα lePα (ZFSet.funcRestrict p' α.toZFSet)
          (ZFSet.checkName ∅ (ZFSet.pair (p'.coordVal α.toZFSet) (p.coordVal α.toZFSet))) leNα)
    (hSucc3 : ∀ p₀ ∈ Pα, ∀ q ∈ θα, ∃ p ∈ Pα1,
      ZFSet.funcRestrict p α.toZFSet = p₀ ∧ p.coordVal α.toZFSet = q)
    (hpf1 : ∀ p ∈ Pα1, p.IsPartialFunc)
    (hfuncId : ∀ p ∈ Pα, ZFSet.funcRestrict p α.toZFSet = p)
    (hGα : M.IsGenericFilter Pα lePα ∅ Gα)
    (hGα1 : M.IsGenericFilter Pα1 lePα1 ∅ Gα1)
    (hGsub : ∀ p, p ∈ Gα ↔ p ∈ Gα1 ∧ p ∈ Pα) :
    let Hα : Set ZFSet.{u} := {q | q ∈ θα ∧ ∃ p ∈ Gα1, p.coordVal α.toZFSet = q}
    (∃ Hset ∈ M.genericExtension Gα1, ∀ q, q ∈ Hset ↔ q ∈ Hα) ∧
    (M.genericExtension Gα).IsGenericFilter θα (ZFSet.nameVal Gα leNα) ∅ Hα := by
  intro Hα
  have hZF := hM.isZFModel
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hcomp := hZF.satisfiesComprehension
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have hZFGα1 := stZFModel_genericExtension hZF hPα1 hPα1M hlePα1M h0M hGα1
  have hsub1 : M ⊆ M.genericExtension Gα1 := stSubs_genericExtension hZF h0M hGα1.2.1
  have hZFGα := stZFModel_genericExtension hZF hPα hPαM hlePαM h0M hGα
  -- Part 1: `Hset ∈ M[G_{α+1}]`.
  obtain ⟨gSet1, hgSet1M, hgSet1Spec⟩ := gSet_mem_genericExtension hZF hPα1M h0M hGα1
  let Hset : ZFSet.{u} := θα.sep fun q ↦
    ∃ p ∈ gSet1, ZFSet.pair α.toZFSet q ∈ p ∨ (α.toZFSet ∉ p.dom ∧ q = ∅)
  have hHsetM : Hset ∈ M.genericExtension Gα1 := by
    have htr1 := hZFGα1.isTransitiveClass
    have hDef : (M.genericExtension Gα1).StDef 1 (fun xs ↦
        ∃ p : M.genericExtension Gα1, p.1 ∈ gSet1 ∧
          (ZFSet.pair α.toZFSet (xs 0).1 ∈ p.1 ∨
            (α.toZFSet ∉ p.1.dom ∧ (xs 0).1 = ∅))) :=
      (StDef.ex <| StDef.ex <|
        (StDef.of_const_eq 0 ⟨α.toZFSet, hsub1 hαM⟩).and <|
        (StDef.of_mem_const 1 ⟨gSet1, hgSet1M⟩).and <|
        ((isDef_isCoordVal htr1 (hsub1 h0M)).relabel ![1, 0, 2])).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Subtype.ext_iff]
          exact ⟨fun ⟨p, hpg, hc⟩ ↦ ⟨p, ⟨α.toZFSet, hsub1 hαM⟩, rfl, hpg, hc⟩,
            fun ⟨p, a, ha, hpg, hc⟩ ↦ ⟨p, hpg, by rwa [ha] at hc⟩⟩
    have hEq : Hset = θα.sep fun q ↦
        ∃ p : M.genericExtension Gα1, p.1 ∈ gSet1 ∧
          (ZFSet.pair α.toZFSet q ∈ p.1 ∨ (α.toZFSet ∉ p.1.dom ∧ q = ∅)) :=
      ZFSet.ext fun q ↦ by
        simp only [Hset, ZFSet.mem_sep]
        exact and_congr_right fun _ ↦
          ⟨fun ⟨p, hp, hc⟩ ↦ ⟨⟨p, htr1.mem_of_mem hgSet1M hp⟩, hp, hc⟩,
           fun ⟨p, hp, hc⟩ ↦ ⟨p.1, hp, hc⟩⟩
    exact hEq ▸ hDef.sep_mem htr1 hZFGα1.satisfiesComprehension (hsub1 hθαM)
  have hHsetSpec : ∀ q, q ∈ Hset ↔ q ∈ Hα := fun q ↦ by
    simp only [Hset, Hα, ZFSet.mem_sep, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun ⟨p, hpg, hc⟩ ↦ ?_, fun ⟨p, hpG, hval⟩ ↦ ?_⟩
    · have hpG : p ∈ Gα1 := (hgSet1Spec p).mp hpg
      exact ⟨p, hpG, (ZFSet.coordVal_eq_iff (hpf1 p (hGα1.1 p hpG))).mpr hc⟩
    · exact ⟨p, (hgSet1Spec p).mpr hpG,
        (ZFSet.coordVal_eq_iff (hpf1 p (hGα1.1 p hpG))).mp hval⟩
  refine ⟨⟨Hset, hHsetM, hHsetSpec⟩, fun q hq ↦ hq.1,
    ⟨h0θ, ∅, hGα1.2.1, ZFSet.coordVal_empty _⟩, ?_, ?_, ?_⟩
  · -- Upward closure of `Hα`.
    intro q' hq' q hq hle
    obtain ⟨hq'θ, p, hpG1, hpval⟩ := hq'
    have hq'M : q' ∈ M := htr.mem_of_mem hθαM hq'θ
    have hqM : q ∈ M := htr.mem_of_mem hθαM hq
    have hmemName : ZFSet.nameVal Gα (ZFSet.checkName ∅ (ZFSet.pair q' q)) ∈
        ZFSet.nameVal Gα leNα := by
      rwa [ZFSet.nameVal_checkName hGα.2.1]
    obtain ⟨r₀, hr₀Gα, hr₀Fm⟩ := (forcesMem_truth_iff hZF hPα hPαM hlePαM hGα
      (hZF.stChckNam_mem h0M (hrud.pair_mem hq'M hqM)) hleNαM).mp hmemName
    have hr₀G1 : r₀ ∈ Gα1 := ((hGsub r₀).mp hr₀Gα).1
    obtain ⟨s, hsG1, hsp, hsr₀⟩ := hGα1.2.2.2.1 p hpG1 r₀ hr₀G1
    have hs1 : s ∈ Pα1 := hGα1.1 s hsG1
    have hs₀ : ZFSet.funcRestrict s α.toZFSet ∈ Pα := (hProjLe s hs1).1
    obtain ⟨t, ht1, htrest, htval⟩ := hSucc3 _ hs₀ q hq
    have hst : ZFSet.pair s t ∈ lePα1 := by
      refine (hSucc2 s hs1 t ht1).mpr ⟨htrest.symm ▸ hPα.2.2.1 _ hs₀, ?_⟩
      have hspFm := ((hSucc2 s hs1 p (hGα1.1 p hpG1)).mp hsp).2
      rw [hpval] at hspFm
      have hs₀r₀ : ZFSet.pair (ZFSet.funcRestrict s α.toZFSet) r₀ ∈ lePα := by
        have h1 := ((hSucc2 s hs1 r₀ (hPsub (hGα.1 r₀ hr₀Gα))).mp hsr₀).1
        rwa [hfuncId r₀ (hGα.1 r₀ hr₀Gα)] at h1
      have hr₀Fm' := hr₀Fm.mono hPα hs₀ hs₀r₀
      rw [htval]
      exact forcesCCCOn_trans hZF hPα hθαM hleNαM hs₀ hFCCC
        (hSucc1 s hs1) hq'θ hq hspFm hr₀Fm'
    exact ⟨hq, t, hGα1.2.2.1 s hsG1 t ht1 hst, htval⟩
  · -- Pairwise compatibility of `Hα`.
    intro q₁ hq₁ q₂ hq₂
    obtain ⟨hq₁θ, p₁, hp₁G1, hp₁val⟩ := hq₁
    obtain ⟨hq₂θ, p₂, hp₂G1, hp₂val⟩ := hq₂
    obtain ⟨r, hrG1, hrp₁, hrp₂⟩ := hGα1.2.2.2.1 p₁ hp₁G1 p₂ hp₂G1
    have hr1 : r ∈ Pα1 := hGα1.1 r hrG1
    have hq : r.coordVal α.toZFSet ∈ θα := hSucc1 r hr1
    have hr₀Gα : ZFSet.funcRestrict r α.toZFSet ∈ Gα :=
      (hGsub _).mpr ⟨hGα1.2.2.1 r hrG1 _ (hPsub (hProjLe r hr1).1) (hProjLe r hr1).2,
        (hProjLe r hr1).1⟩
    have hqM := htr.mem_of_mem hθαM hq
    have hq₁M := htr.mem_of_mem hθαM hq₁θ
    have hq₂M := htr.mem_of_mem hθαM hq₂θ
    have hFm1 := ((hSucc2 r hr1 p₁ (hGα1.1 p₁ hp₁G1)).mp hrp₁).2
    have hFm2 := ((hSucc2 r hr1 p₂ (hGα1.1 p₂ hp₂G1)).mp hrp₂).2
    rw [hp₁val] at hFm1; rw [hp₂val] at hFm2
    have h1 := (forcesMem_truth_iff hZF hPα hPαM hlePαM hGα
      (hZF.stChckNam_mem h0M (hrud.pair_mem hqM hq₁M)) hleNαM).mpr ⟨_, hr₀Gα, hFm1⟩
    have h2 := (forcesMem_truth_iff hZF hPα hPαM hlePαM hGα
      (hZF.stChckNam_mem h0M (hrud.pair_mem hqM hq₂M)) hleNαM).mpr ⟨_, hr₀Gα, hFm2⟩
    rw [ZFSet.nameVal_checkName hGα.2.1] at h1 h2
    exact ⟨r.coordVal α.toZFSet, ⟨hq, r, hrG1, rfl⟩, h1, h2⟩
  · -- Density: meets every dense `D ∈ M[Gα]` of `(θα, nameVal Gα leNα)`.
    intro D hDGα hDsub hDdense
    obtain ⟨dName, hdNameM, rfl⟩ := hDGα
    let xs : Fin 3 → M :=
      ![⟨ZFSet.checkName ∅ θα, hZF.stChckNam_mem h0M hθαM⟩,
        ⟨leNα, hleNαM⟩,
        ⟨dName, hdNameM⟩]
    have hReal : denseFormula.Realize Empty.elim
        (fun i : Fin 3 ↦ (⟨ZFSet.nameVal Gα (xs i).1, ⟨(xs i).1, (xs i).2, rfl⟩⟩ :
          M.genericExtension Gα)) := by
      rw [realize_denseFormula hZFGα.isTransitiveClass hZFGα.isRudimentaryClosed,
        isModelDenseSubset_iff]
      simpa only [xs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ZFSet.nameVal_checkName hGα.2.1] using And.intro hDsub hDdense
    obtain ⟨p₀, hp₀Gα, hp₀F⟩ :=
      (forces_truth_iff hZF hPα hPαM hlePαM hGα Empty.elim denseFormula xs).mp hReal
    have hp₀Pα : p₀ ∈ Pα := hGα.1 p₀ hp₀Gα
    let E : ZFSet.{u} := Pα1.sep fun r ↦
      ZFSet.StFrcsMem Pα lePα (ZFSet.funcRestrict r α.toZFSet)
        (ZFSet.checkName ∅ (r.coordVal α.toZFSet)) dName
    have hEM : E ∈ M := by
      have hDef : M.StDef 1 (fun ys ↦ ∃ q r₀ c : M,
          (ZFSet.pair α.toZFSet q.1 ∈ (ys 0).1 ∨
            (α.toZFSet ∉ (ys 0).1.dom ∧ q.1 = ∅)) ∧
          r₀.1 = ZFSet.funcRestrict (ys 0).1 α.toZFSet ∧
          c.1 = ZFSet.checkName ∅ q.1 ∧
          ZFSet.StFrcsMem Pα lePα r₀.1 c.1 dName) :=
        -- Under ∃ a e0 q r₀ c: 0:c, 1:r₀, 2:q, 3:e0, 4:a, 5:r
        (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
          (StDef.of_const_eq 4 ⟨α.toZFSet, hαM⟩).and <|
          (StDef.of_const_eq 3 ⟨∅, h0M⟩).and <|
          ((isDef_isCoordVal htr h0M).relabel ![5, 4, 2]).and <|
          ((isDef_isFuncRestrict htr).relabel ![5, 4, 1]).and <|
          ((isDef_isCheckName hZF).relabel ![3, 2, 0]).and <|
          ((((((isDef_forcesMem hZF).relabel (![0, 1, 3, 4, 2] : Fin 5 → Fin 5)).fix
            ⟨Pα, hPαM⟩).fix ⟨lePα, hlePαM⟩).fix ⟨dName, hdNameM⟩).relabel ![1, 0])).congr
          fun ys ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Subtype.ext_iff]
            exact ⟨fun ⟨q, r₀, c, hc, hr₀, hck, hFm⟩ ↦
                ⟨⟨α.toZFSet, hαM⟩, ⟨∅, h0M⟩, q, r₀, c, rfl, rfl, hc, hr₀, hck, hFm⟩,
              fun ⟨a, e0, q, r₀, c, ha, he0, hc, hr₀, hck, hFm⟩ ↦
                ⟨q, r₀, c, by rwa [ha] at hc, by rwa [ha] at hr₀,
                  by rwa [he0] at hck, hFm⟩⟩
      have hEq : E = Pα1.sep fun r ↦ ∃ q r₀ c : M,
          (ZFSet.pair α.toZFSet q.1 ∈ r ∨ (α.toZFSet ∉ r.dom ∧ q.1 = ∅)) ∧
          r₀.1 = ZFSet.funcRestrict r α.toZFSet ∧
          c.1 = ZFSet.checkName ∅ q.1 ∧
          ZFSet.StFrcsMem Pα lePα r₀.1 c.1 dName :=
        ZFSet.ext fun r ↦ by
          simp only [E, ZFSet.mem_sep]
          refine and_congr_right fun hr1 ↦
            ⟨fun hFm ↦ ?_, fun ⟨q, r₀, c, hc, hr₀, hck, hFm⟩ ↦ ?_⟩
          · have hqM := htr.mem_of_mem hθαM (hSucc1 r hr1)
            exact ⟨⟨r.coordVal α.toZFSet, hqM⟩,
              ⟨ZFSet.funcRestrict r α.toZFSet,
                hZF.funcRestrict_mem (htr.mem_of_mem hPα1M hr1) hαM⟩,
              ⟨ZFSet.checkName ∅ (r.coordVal α.toZFSet), hZF.stChckNam_mem h0M hqM⟩,
              (ZFSet.coordVal_eq_iff (hpf1 r hr1)).mp rfl, rfl, rfl, hFm⟩
          · rw [← (ZFSet.coordVal_eq_iff (hpf1 r hr1)).mpr hc] at hck
            rwa [hr₀, hck] at hFm
      exact hEq ▸ hDef.sep_mem htr hcomp hPα1M
    -- Show `E` is dense below `p₀` in `(Pα1, lePα1)`.
    have hEdense : ∀ s ∈ Pα1, ZFSet.pair s p₀ ∈ lePα1 →
        ∃ t ∈ E, ZFSet.pair t s ∈ lePα1 := by
      intro s hs1 hsp₀
      have hs₀ : ZFSet.funcRestrict s α.toZFSet ∈ Pα := (hProjLe s hs1).1
      have hs₀p₀ : ZFSet.pair (ZFSet.funcRestrict s α.toZFSet) p₀ ∈ lePα := by
        have h1 := ((hSucc2 s hs1 p₀ (hPsub hp₀Pα)).mp hsp₀).1
        rwa [hfuncId p₀ hp₀Pα] at h1
      have hs₀F := hp₀F.mono hPα hs₀ hs₀p₀
      rw [denseFormula_def, stFrcs_inf_iff hPα] at hs₀F
      obtain ⟨hFsub, hFden⟩ := hs₀F
      have hsq : s.coordVal α.toZFSet ∈ θα := hSucc1 s hs1
      have hsqM : s.coordVal α.toZFSet ∈ M := htr.mem_of_mem hθαM hsq
      let csq : M := ⟨ZFSet.checkName ∅ (s.coordVal α.toZFSet), hZF.stChckNam_mem h0M hsqM⟩
      have hInst := (stFrcs_all.mp hFden).2 csq
      have hcsqMem : ZFSet.StFrcsMem Pα lePα (ZFSet.funcRestrict s α.toZFSet) csq.1
          (ZFSet.checkName ∅ θα) :=
        ZFSet.StFrcsMem.of_pair_mem hPα hs₀
          (stM_checkName_iff.mpr ⟨s.coordVal α.toZFSet, hsq, rfl⟩)
          hPα.1 (hPα.2.2.2.2 _ hs₀) (ZFSet.StFrcsEq.refl hPα hs₀ _)
      have hEx := (stFrcs_imp.mp hInst).2 (ZFSet.funcRestrict s α.toZFSet) hs₀
        (hPα.2.2.1 _ hs₀) (by
          rw [forces_bdMem]; simp only [evalNameM_var_inr, Fin.snoc_last,
            Fin.snoc_castSucc, xs, Matrix.cons_val_zero]; exact hcsqMem)
      obtain ⟨r₀, hr₀, hr₀s₀, σ, hσ⟩ := (stFrcs_ex_iff.mp hEx).2 _ hs₀ (hPα.2.2.1 _ hs₀)
      rw [stFrcs_inf_iff hPα, forces_bdMem,
        forces_pairMemFormula_iff htr hrud hPα h0M] at hσ
      simp only [evalNameM_var_inr, Fin.snoc_last, Fin.snoc_castSucc, xs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hσ
      obtain ⟨hσD, hσLe⟩ := hσ
      have hσθ : ZFSet.StFrcsMem Pα lePα r₀ σ.1 (ZFSet.checkName ∅ θα) := by
        have hsubInst := (stFrcs_all.mp (hFsub.mono hPα hr₀ hr₀s₀)).2 σ
        have h1 := (stFrcs_imp.mp hsubInst).2 r₀ hr₀ (hPα.2.2.1 r₀ hr₀) (by
          rw [forces_bdMem]; simp only [evalNameM_var_inr, Fin.snoc_last,
            Fin.snoc_castSucc, xs, Matrix.cons_val]; exact hσD)
        rw [forces_bdMem] at h1
        simpa only [evalNameM_var_inr, Fin.snoc_last, Fin.snoc_castSucc, xs,
          Matrix.cons_val_zero] using h1
      obtain ⟨r₁, hr₁, hr₁r₀, σ', s', hσ's', _, _, hσEq⟩ :=
        (ZFSet.stFrcsMem_iff.mp hσθ).2 r₀ hr₀ (hPα.2.2.1 r₀ hr₀)
      obtain ⟨q, hqθ, hEqPair⟩ := stM_checkName_iff.mp hσ's'
      obtain ⟨rfl, _⟩ := ZFSet.pair_injective hEqPair
      have hckD : ZFSet.StFrcsMem Pα lePα r₁ (ZFSet.checkName ∅ q) dName :=
        (hσD.mono hPα hr₁ hr₁r₀).congr_left hPα hσEq
      have hckLe : ZFSet.StFrcsMem Pα lePα r₁
          (ZFSet.checkName ∅ (ZFSet.pair q (s.coordVal α.toZFSet))) leNα := by
        have h1 := (hσLe.mono hPα hr₁ hr₁r₀).congr_left hPα
          (ZFSet.StFrcsEq.pairName_congr hPα hσEq (ZFSet.StFrcsEq.refl hPα hr₁ _))
        exact h1.congr_left hPα (ZFSet.forcesEq_pairName_checkName hPα hr₁)
      obtain ⟨t, ht1, htrest, htval⟩ := hSucc3 r₁ hr₁ q hqθ
      refine ⟨t, ZFSet.mem_sep.mpr ⟨ht1, by rw [htrest, htval]; exact hckD⟩,
        (hSucc2 t ht1 s hs1).mpr ⟨by
            rw [htrest]; exact hPα.2.2.2.1 r₁ hr₁ r₀ hr₀ _ hs₀ hr₁r₀ hr₀s₀,
          by rw [htrest, htval]; exact hckLe⟩⟩
    obtain ⟨r, hrG1, hrE, _⟩ := hGα1.exists_dense_below hZF hPα1 hPα1M hlePα1M hEM
      ZFSet.sep_subset ((hGsub p₀).mp hp₀Gα).1 hEdense
    obtain ⟨hr1, hrFm⟩ := ZFSet.mem_sep.mp hrE
    have hr₀Gα : ZFSet.funcRestrict r α.toZFSet ∈ Gα :=
      (hGsub _).mpr ⟨hGα1.2.2.1 r hrG1 _ (hPsub (hProjLe r hr1).1) (hProjLe r hr1).2,
        (hProjLe r hr1).1⟩
    have hq : r.coordVal α.toZFSet ∈ θα := hSucc1 r hr1
    have hqD : r.coordVal α.toZFSet ∈ ZFSet.nameVal Gα dName := by
      have h := (forcesMem_truth_iff hZF hPα hPαM hlePαM hGα
        (hZF.stChckNam_mem h0M (htr.mem_of_mem hθαM hq)) hdNameM).mpr ⟨_, hr₀Gα, hrFm⟩
      rwa [ZFSet.nameVal_checkName hGα.2.1] at h
    exact ⟨r.coordVal α.toZFSet, ⟨hq, r, hrG1, rfl⟩, hqD⟩

/-! ### 3. Absorption Lemma for Small Subsets in `M[G]` -/

/-- **Small-Subset Absorption Lemma**: for any `X ∈ M` of `M`-size `< κ` and any subset
`Y ∈ M[G]` of `X`, there exist a stage `β < κ` and a ground coding function
`g ∈ M.funcSpaceIn X ((M.powersetIn U).sep M.IsModelCountable)` (where
`U = M.finPartialFuncsIn κ κ`) whose antichain fibers all lie inside `P β`, such that
`Y = {x ∈ X | ∃ A, pair x A ∈ g ∧ ∃ p ∈ A, p ∈ G}` and `Y ∈ M[G_β]`. -/
theorem exists_stage_absorb_subset (hM : M.IsZFCModel) {κ : Ordinal.{u}}
    (hω1 : M.modelOmegaOne < κ) (hreg : M.IsInnerModelRegularCardinal κ)
    {P leP : Ordinal.{u} → ZFSet.{u}} {G : Set ZFSet.{u}}
    (hPsubU : P κ ⊆ M.finPartialFuncsIn κ.toZFSet κ.toZFSet)
    (hPdom : ∀ p ∈ P κ, p.dom ⊆ κ.toZFSet)
    (hCCC : M.HasModelCCC (P κ) (leP κ) ∅)
    (hPdomRec : ∀ β ≤ κ, ∀ p ∈ P κ, p.dom ⊆ β.toZFSet → p ∈ P β)
    (hPβM : ∀ β ≤ κ, P β ∈ M) (hlePβM : ∀ β ≤ κ, leP β ∈ M)
    (hPβPos : ∀ β ≤ κ, ZFSet.IsZFForcingPoset (P β) (leP β) ∅)
    (hG : M.IsGenericFilter (P κ) (leP κ) ∅ G)
    (hGβ : ∀ β ≤ κ, M.IsGenericFilter (P β) (leP β) ∅ {p | p ∈ G ∧ p ∈ P β})
    {X Y j : ZFSet.{u}} {μ : Ordinal.{u}}
    (hXM : X ∈ M) (hμκ : μ < κ) (hjM : j ∈ M) (hjInj : ZFSet.IsZFInjection X μ.toZFSet j)
    (hYG : Y ∈ M.genericExtension G) (hYsub : Y ⊆ X) :
    ∃ β < κ, ∃ g ∈ M.funcSpaceIn X
        ((M.powersetIn (M.finPartialFuncsIn κ.toZFSet κ.toZFSet)).sep M.IsModelCountable),
      (∀ x ∈ X, ∀ A, ZFSet.pair x A ∈ g → ∀ p ∈ A, p ∈ P β) ∧
      (∀ x, x ∈ Y ↔ x ∈ X ∧ ∃ A, ZFSet.pair x A ∈ g ∧ ∃ p ∈ A, p ∈ G) ∧
      Y ∈ M.genericExtension {p | p ∈ G ∧ p ∈ P β} := by
  have hZF := hM.isZFModel
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hcomp := hZF.satisfiesComprehension
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have hωM := hZF.stOmg0_toZFSet_mem
  have hωκ : Ordinal.omega0 < κ := hZF.modelOmegaOne_spec.1.trans hω1
  have hκM : κ.toZFSet ∈ M := hreg.2.1.1
  have hκLim : Order.IsSuccLimit κ := hZF.stSuccLimit_of_isInnerModelCardinal hωκ.le hreg.2.1
  have hμM : μ.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hμκ.le hκM
  have h0κ : (∅ : ZFSet.{u}) ∈ κ.toZFSet := by
    rw [← Ordinal.toZFSet_zero]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hκLim.bot_lt
  let U : ZFSet.{u} := M.finPartialFuncsIn κ.toZFSet κ.toZFSet
  have hUM : U ∈ M := hZF.finPartialFuncsIn_mem hκM hκM
  let CntU : ZFSet.{u} := (M.powersetIn U).sep M.IsModelCountable
  have hCntUM : CntU ∈ M :=
    (isDef_isModelCountable htr hωM).sep_mem htr hcomp (hZF.powersetIn_mem hUM)
  -- Step 1: Obtain a nice name `σ ∈ M` on `X` evaluating to `Y`.
  obtain ⟨ρ, hρM, rfl⟩ := hYG
  obtain ⟨σ, hσM, hσElem, hσAnti, hσVal⟩ := exists_niceName_subset hM hCCC.1 hCCC.2.1
    hCCC.2.2.1 hCCC.2.2.2.1 hXM hρM
  have hYeq : ZFSet.nameVal G σ = ZFSet.nameVal G ρ := hσVal G hG hYsub
  -- Step 2: Code `σ`'s fibers as `g ∈ M.funcSpaceIn X CntU`.
  let g : ZFSet.{u} := (X.prod CntU).sep fun z ↦
    ∃ x A : M, z = ZFSet.pair x.1 A.1 ∧
      ∀ p : M, p.1 ∈ A.1 ↔ p.1 ∈ P κ ∧ ZFSet.pair (ZFSet.checkName ∅ x.1) p.1 ∈ σ
  have hgM : g ∈ M := by
    have hDef : M.StDef 1 (fun xs ↦ ∃ x A : M, (xs 0).1 = ZFSet.pair x.1 A.1 ∧
        ∀ p : M, p.1 ∈ A.1 ↔
          p.1 ∈ P κ ∧ ZFSet.pair (ZFSet.checkName ∅ x.1) p.1 ∈ σ) :=
      -- Under ∃ x A e0 c: 0:c, 1:e0, 2:A, 3:x, 4:z
      (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_const_eq 1 ⟨∅, h0M⟩).and <|
        ((isDef_isPair htr).relabel ![3, 2, 4]).and <|
        ((isDef_isCheckName hZF).relabel ![1, 3, 0]).and <|
        (StDef.all <| (StDef.of_mem 0 3).iff <|
          (StDef.of_mem_const 0 ⟨P κ, hCCC.2.1⟩).and <|
          (stDef_pairMem_const htr ⟨σ, hσM⟩ 1 0))).congr fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Subtype.ext_iff]
            exact ⟨fun ⟨x, A, hz, hall⟩ ↦
                ⟨x, A, ⟨∅, h0M⟩, ⟨_, hZF.stChckNam_mem h0M x.2⟩, rfl, hz, rfl, hall⟩,
              fun ⟨x, A, e0, c, he0, hz, hck, hall⟩ ↦
                ⟨x, A, hz, fun p ↦ by rw [hck, he0] at hall; exact hall p⟩⟩
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hXM hCntUM)
  have hgFunc : ZFSet.IsFunc X CntU g := by
    refine ⟨ZFSet.sep_subset, fun x hx ↦ ?_⟩
    have hxM := htr.mem_of_mem hXM hx
    let Ax : ZFSet.{u} := (P κ).sep fun p ↦ ZFSet.pair (ZFSet.checkName ∅ x) p ∈ σ
    have hAxM : Ax ∈ M := by
      have hckM := hZF.stChckNam_mem h0M hxM
      have hDef : M.StDef 1 (fun ys ↦ ZFSet.pair (ZFSet.checkName ∅ x) (ys 0).1 ∈ σ) :=
        (StDef.ex <| (StDef.of_const_eq 0 ⟨ZFSet.checkName ∅ x, hckM⟩).and <|
          (stDef_pairMem_const htr ⟨σ, hσM⟩ 0 1)).congr fun ys ↦ by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.ext_iff]
            exact ⟨fun h ↦ ⟨⟨_, hckM⟩, rfl, h⟩, fun ⟨c, hc, h⟩ ↦ hc ▸ h⟩
      exact hDef.sep_mem htr hcomp hCCC.2.1
    have hAxCnt : Ax ∈ CntU := ZFSet.mem_sep.mpr
      ⟨mem_powersetIn_iff.mpr ⟨fun p hp ↦ hPsubU (ZFSet.sep_subset hp), hAxM⟩,
       (hM.hasModelCCC_iff_countable.mp hCCC).2.2.2.2 Ax hAxM ZFSet.sep_subset
         fun p hp q hq hne ↦
           hσAnti x hx p q (ZFSet.mem_sep.mp hp).2 (ZFSet.mem_sep.mp hq).2 hne⟩
    refine ⟨Ax, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hAxCnt⟩,
        ⟨x, hxM⟩, ⟨Ax, hAxM⟩, rfl, fun p ↦ by dsimp only [Ax]; rw [ZFSet.mem_sep]⟩,
      fun A' hA' ↦ ?_⟩
    obtain ⟨hprod, x', A'', hEq, hall⟩ := ZFSet.mem_sep.mp hA'
    obtain ⟨hxEq, hAEq⟩ := ZFSet.pair_injective hEq
    exact ZFSet.ext fun p ↦ by
      rw [ZFSet.mem_sep]
      have hA'M := htr.mem_of_mem hCntUM (ZFSet.pair_mem_prod.mp hprod).2
      refine ⟨fun hp ↦ ?_, fun ⟨hpP, hpσ⟩ ↦ ?_⟩
      · have h := (hall ⟨p, htr.mem_of_mem hA'M hp⟩).mp (hAEq ▸ hp)
        exact ⟨h.1, hxEq ▸ h.2⟩
      · exact hAEq.symm ▸
          (hall ⟨p, htr.mem_of_mem hCCC.2.1 hpP⟩).mpr ⟨hpP, hxEq.symm ▸ hpσ⟩
  have hgSpec : ∀ x ∈ X, ∀ A, ZFSet.pair x A ∈ g →
      ∀ p, p ∈ A ↔ p ∈ P κ ∧ ZFSet.pair (ZFSet.checkName ∅ x) p ∈ σ := by
    intro x hx A hxA p
    obtain ⟨_, x', A', hEq, hall⟩ := ZFSet.mem_sep.mp hxA
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    refine ⟨fun hp ↦ (hall ⟨p, htr.mem_of_mem A'.2 hp⟩).mp hp,
      fun ⟨hpP, hpσ⟩ ↦ (hall ⟨p, htr.mem_of_mem hCCC.2.1 hpP⟩).mpr ⟨hpP, hpσ⟩⟩
  have hYchar : ∀ x, x ∈ ZFSet.nameVal G ρ ↔
      x ∈ X ∧ ∃ A, ZFSet.pair x A ∈ g ∧ ∃ p ∈ A, p ∈ G := by
    intro x
    rw [← hYeq, ZFSet.mem_nameVal_iff]
    refine ⟨fun ⟨τ, p, hpG, hτp, hxEq⟩ ↦ ?_, fun ⟨hxX, A, hxA, p, hpA, hpG⟩ ↦ ?_⟩
    · obtain ⟨x', hx'X, p', hp'P, hEqPair⟩ := hσElem _ hτp
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEqPair
      have hx'Eq : x' = x := (ZFSet.nameVal_checkName hG.2.1 x').symm.trans hxEq
      subst hx'Eq
      obtain ⟨A, hxA, _⟩ := hgFunc.2 x' hx'X
      exact ⟨hx'X, A, hxA, p, (hgSpec x' hx'X A hxA p).mpr ⟨hp'P, hτp⟩, hpG⟩
    · exact ⟨ZFSet.checkName ∅ x, p, hpG, ((hgSpec x hxX A hxA p).mp hpA).2,
        ZFSet.nameVal_checkName hG.2.1 x⟩
  -- Step 3: For each `x ∈ X`, its countable fiber `A_x` has domains bounded below some `δ < κ`.
  have hFibBdd : ∀ x ∈ X, ∃ δ < κ,
      ∀ A, ZFSet.pair x A ∈ g → ∀ p ∈ A, p.dom ⊆ δ.toZFSet := by
    intro x hxX
    obtain ⟨A, hxA, hAuniq⟩ := hgFunc.2 x hxX
    have hACnt := (ZFSet.mem_sep.mp (ZFSet.pair_mem_prod.mp (hgFunc.1 hxA)).2).2
    obtain ⟨hAM, ι, hιM, hιInj⟩ := hACnt
    -- Map `n ∈ ω ↦` least `γ < κ` with `(ι⁻¹ n).dom ⊆ γ` (or `∅`).
    let domBdd : M → M → Prop := fun p γ ↦
      γ.1 ∈ κ.toZFSet ∧ p.1.dom ⊆ γ.1 ∧
        ∀ γ' : M, γ'.1 ∈ γ.1 → ¬ (p.1.dom ⊆ γ'.1)
    have hdomBddDef : M.StDef 2 (fun ys ↦ domBdd (ys 0) (ys 1)) :=
      (StDef.ex <| ((isDef_isDom htr).relabel ![1, 0]).and <|
        (StDef.of_mem_const 2 ⟨κ.toZFSet, hκM⟩).and <|
        ((isDef_sub htr).relabel ![0, 2]).and <|
        (StDef.all <| (StDef.of_mem 0 3).imp ((isDef_sub htr).relabel ![1, 0]).not)).congr
        fun ys ↦ by
          simp only [domBdd, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨fun h ↦ ⟨⟨_, hZF.stDmMem (ys 0).2⟩, rfl, h⟩,
            fun ⟨d, hd, h⟩ ↦ by rwa [hd] at h⟩
    let hfMap : ZFSet.{u} := (Ordinal.omega0.toZFSet.prod κ.toZFSet).sep fun z ↦
      ∃ n γ : M, z = ZFSet.pair n.1 γ.1 ∧
        ((∃ p : M, ZFSet.pair p.1 n.1 ∈ ι ∧ domBdd p γ) ∨
          ((¬ ∃ p : M, ZFSet.pair p.1 n.1 ∈ ι) ∧ γ.1 = ∅))
    have hhfM : hfMap ∈ M := by
      have hDef : M.StDef 1 (fun ys ↦ ∃ n γ : M, (ys 0).1 = ZFSet.pair n.1 γ.1 ∧
          ((∃ p : M, ZFSet.pair p.1 n.1 ∈ ι ∧ domBdd p γ) ∨
            ((¬ ∃ p : M, ZFSet.pair p.1 n.1 ∈ ι) ∧ γ.1 = ∅))) :=
        (StDef.ex <| StDef.ex <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
          ((StDef.ex <| (stDef_pairMem_const htr ⟨ι, hιM⟩ 0 2).and
              (hdomBddDef.relabel ![0, 1])).or <|
            ((StDef.ex <| stDef_pairMem_const htr ⟨ι, hιM⟩ 0 2).not).and
              (StDef.of_const_eq 0 ⟨∅, h0M⟩))).congr fun ys ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Subtype.ext_iff]
      exact hDef.sep_mem htr hcomp (hrud.prod_mem hωM hκM)
    have hhfFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet κ.toZFSet hfMap := by
      refine ⟨ZFSet.sep_subset, fun n hn ↦ ?_⟩
      by_cases hex : ∃ p : M, ZFSet.pair p.1 n ∈ ι
      · obtain ⟨p, hpn⟩ := hex
        have hpA : p.1 ∈ A := (ZFSet.pair_mem_prod.mp (hιInj.1.1 hpn)).1
        have hpP : p.1 ∈ P κ := ((hgSpec x hxX A hxA p.1).mp hpA).1
        have hpFin : M.IsModelFinite p.1.dom :=
          (mem_finPartialFuncsIn_iff.mp (hPsubU hpP)).2.2.2
        have hSnon : {γ : Ordinal.{u} | γ < κ ∧ p.1.dom ⊆ γ.toZFSet}.Nonempty := by
          obtain ⟨γ, hγκ, hsub⟩ := exists_lt_of_isModelFinite_subset_limit hκLim rfl hpFin
            (hPdom p.1 hpP)
          exact ⟨γ, hγκ, hsub⟩
        let γ₀ : Ordinal.{u} := sInf {γ : Ordinal.{u} | γ < κ ∧ p.1.dom ⊆ γ.toZFSet}
        have hγ₀Spec : γ₀ < κ ∧ p.1.dom ⊆ γ₀.toZFSet := csInf_mem hSnon
        have hγ₀Mem : γ₀.toZFSet ∈ κ.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ₀Spec.1
        have hγ₀M : γ₀.toZFSet ∈ M := htr.mem_of_mem hκM hγ₀Mem
        have hdomγ₀ : domBdd p ⟨γ₀.toZFSet, hγ₀M⟩ :=
          ⟨hγ₀Mem, hγ₀Spec.2, fun γ' hγ' hsub' ↦ by
            obtain ⟨γo, hγo, hγoEq⟩ := Ordinal.mem_toZFSet_iff.mp hγ'
            exact not_le_of_gt hγo (csInf_le' ⟨hγo.trans hγ₀Spec.1, hγoEq ▸ hsub'⟩)⟩
        refine ⟨γ₀.toZFSet, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hγ₀Mem⟩,
            ⟨n, htr.mem_of_mem hωM hn⟩, ⟨γ₀.toZFSet, hγ₀M⟩, rfl,
            .inl ⟨p, hpn, hdomγ₀⟩⟩,
          fun γ hγ ↦ ?_⟩
        obtain ⟨_, n', γ', hEq, hbr⟩ := ZFSet.mem_sep.mp hγ
        obtain ⟨hnEq, hγEq⟩ := ZFSet.pair_injective hEq
        rcases hbr with ⟨p', hp'n, hdom'⟩ | ⟨hno, _⟩
        · have hp'Eq : p' = p := Subtype.ext (hιInj.2 p'.1
            (ZFSet.pair_mem_prod.mp (hιInj.1.1 hp'n)).1 p.1 hpA n (hnEq ▸ hp'n) hpn)
          subst hp'Eq
          obtain ⟨γ₁, _, hγ₁Eq⟩ := Ordinal.mem_toZFSet_iff.mp hdom'.1
          rcases lt_trichotomy γ₁ γ₀ with hlt | rfl | hgt
          · exact (hdomγ₀.2.2 γ'
              (hγ₁Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hdom'.2.1).elim
          · exact hγEq.trans hγ₁Eq.symm
          · exact (hdom'.2.2 ⟨γ₀.toZFSet, hγ₀M⟩
              (hγ₁Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) hγ₀Spec.2).elim
        · exact (hno ⟨p, hnEq.symm ▸ hpn⟩).elim
      · refine ⟨∅, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, h0κ⟩,
            ⟨n, htr.mem_of_mem hωM hn⟩, ⟨∅, h0M⟩, rfl, .inr ⟨hex, rfl⟩⟩,
          fun γ hγ ↦ ?_⟩
        obtain ⟨_, n', γ', hEq, hbr⟩ := ZFSet.mem_sep.mp hγ
        obtain ⟨hnEq, hγEq⟩ := ZFSet.pair_injective hEq
        rcases hbr with ⟨p', hp'n, _⟩ | ⟨_, h0⟩
        · exact (hex ⟨p', hnEq ▸ hp'n⟩).elim
        · exact hγEq.trans h0
    obtain ⟨δ, hδκ, hbdd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hreg hωκ hhfM hhfFunc
    refine ⟨δ, hδκ, fun A' hxA' p hpA' ↦ ?_⟩
    have hA'Eq : A' = A := hAuniq A' hxA'
    subst hA'Eq
    obtain ⟨n, hpn, _⟩ := hιInj.1.2 p hpA'
    have hnω := (ZFSet.pair_mem_prod.mp (hιInj.1.1 hpn)).2
    obtain ⟨γz, hnγ, _⟩ := hhfFunc.2 n hnω
    have hγδ := hbdd n hnω γz hnγ
    obtain ⟨_, n', γ', hEq, hbr⟩ := ZFSet.mem_sep.mp hnγ
    obtain ⟨hnEq, hγEq⟩ := ZFSet.pair_injective hEq
    rcases hbr with ⟨p', hp'n, hdom'⟩ | ⟨hno, _⟩
    · have hp'Eq : p'.1 = p := hιInj.2 p'.1 (ZFSet.pair_mem_prod.mp (hιInj.1.1 hp'n)).1
        p hpA' n (hnEq ▸ hp'n) hpn
      exact fun a ha ↦ (ZFSet.isOrdinal_toZFSet δ).isTransitive.mem_trans
        (hdom'.2.1 (hp'Eq ▸ ha)) (hγEq ▸ hγδ)
    · exact (hno ⟨⟨p, htr.mem_of_mem hAM hpA'⟩, hnEq.symm ▸ hpn⟩).elim
  -- Step 4: Bound `fibBdd(x)` over all `x ∈ X` using `j : X ↪ μ` and regularity of `κ`.
  let fibBdd : M → M → Prop := fun x δ ↦
    δ.1 ∈ κ.toZFSet ∧
    (∀ A p : M, ZFSet.pair x.1 A.1 ∈ g → p.1 ∈ A.1 → p.1.dom ⊆ δ.1) ∧
    ∀ δ' : M, δ'.1 ∈ δ.1 →
      ¬ ∀ A p : M, ZFSet.pair x.1 A.1 ∈ g → p.1 ∈ A.1 → p.1.dom ⊆ δ'.1
  have hfibBddDef : M.StDef 2 (fun ys ↦ fibBdd (ys 0) (ys 1)) := by
    have hallSub : M.StDef 2 (fun ys ↦
        ∀ A p : M, ZFSet.pair (ys 0).1 A.1 ∈ g → p.1 ∈ A.1 → p.1.dom ⊆ (ys 1).1) :=
      (StDef.all <| StDef.all <| (stDef_pairMem_const htr ⟨g, hgM⟩ 2 1).imp <|
        (StDef.of_mem 0 1).imp <| StDef.ex <|
          ((isDef_isDom htr).relabel ![1, 0]).and ((isDef_sub htr).relabel ![0, 4])).congr
        fun ys ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          refine forall_congr' fun A ↦ forall_congr' fun p ↦ imp_congr_right fun _ ↦
            imp_congr_right fun _ ↦ ⟨fun h ↦ ⟨⟨_, hZF.stDmMem p.2⟩, rfl, h⟩,
              fun ⟨d, hd, h⟩ ↦ hd ▸ h⟩
    exact ((StDef.of_mem_const 1 ⟨κ.toZFSet, hκM⟩).and <|
      hallSub.and <|
      (StDef.all <| (StDef.of_mem 0 2).imp (hallSub.relabel ![1, 0]).not)).congr fun ys ↦ by
        simp only [fibBdd, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
  let h : ZFSet.{u} := (μ.toZFSet.prod κ.toZFSet).sep fun z ↦
    ∃ ξ δ : M, z = ZFSet.pair ξ.1 δ.1 ∧
      ((∃ x : M, ZFSet.pair x.1 ξ.1 ∈ j ∧ fibBdd x δ) ∨
        ((¬ ∃ x : M, ZFSet.pair x.1 ξ.1 ∈ j) ∧ δ.1 = ∅))
  have hhM : h ∈ M := by
    have hDef : M.StDef 1 (fun ys ↦ ∃ ξ δ : M, (ys 0).1 = ZFSet.pair ξ.1 δ.1 ∧
        ((∃ x : M, ZFSet.pair x.1 ξ.1 ∈ j ∧ fibBdd x δ) ∨
          ((¬ ∃ x : M, ZFSet.pair x.1 ξ.1 ∈ j) ∧ δ.1 = ∅))) :=
      (StDef.ex <| StDef.ex <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        ((StDef.ex <| (stDef_pairMem_const htr ⟨j, hjM⟩ 0 2).and
            (hfibBddDef.relabel ![0, 1])).or <|
          ((StDef.ex <| stDef_pairMem_const htr ⟨j, hjM⟩ 0 2).not).and
            (StDef.of_const_eq 0 ⟨∅, h0M⟩))).congr fun ys ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Subtype.ext_iff]
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hμM hκM)
  have hhFunc : ZFSet.IsFunc μ.toZFSet κ.toZFSet h := by
    refine ⟨ZFSet.sep_subset, fun ξ hξ ↦ ?_⟩
    by_cases hex : ∃ x : M, ZFSet.pair x.1 ξ ∈ j
    · obtain ⟨x, hxξ⟩ := hex
      have hxX : x.1 ∈ X := (ZFSet.pair_mem_prod.mp (hjInj.1.1 hxξ)).1
      have hSnon : {δ : Ordinal.{u} | δ < κ ∧
          ∀ A, ZFSet.pair x.1 A ∈ g → ∀ p ∈ A, p.dom ⊆ δ.toZFSet}.Nonempty := by
        obtain ⟨δ, hδκ, hsub⟩ := hFibBdd x.1 hxX
        exact ⟨δ, hδκ, hsub⟩
      let δ₀ : Ordinal.{u} := sInf {δ : Ordinal.{u} | δ < κ ∧
        ∀ A, ZFSet.pair x.1 A ∈ g → ∀ p ∈ A, p.dom ⊆ δ.toZFSet}
      have hδ₀Spec : δ₀ < κ ∧
          ∀ A, ZFSet.pair x.1 A ∈ g → ∀ p ∈ A, p.dom ⊆ δ₀.toZFSet := csInf_mem hSnon
      have hδ₀Mem : δ₀.toZFSet ∈ κ.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hδ₀Spec.1
      have hδ₀M : δ₀.toZFSet ∈ M := htr.mem_of_mem hκM hδ₀Mem
      have hfibδ₀ : fibBdd x ⟨δ₀.toZFSet, hδ₀M⟩ :=
        ⟨hδ₀Mem, fun A p hxA hpA ↦ hδ₀Spec.2 A.1 hxA p.1 hpA, fun δ' hδ' hsub' ↦ by
          obtain ⟨δo, hδo, hδoEq⟩ := Ordinal.mem_toZFSet_iff.mp hδ'
          exact not_le_of_gt hδo (csInf_le' ⟨hδo.trans hδ₀Spec.1, fun A hxA p hpA ↦
            hδoEq ▸ hsub' ⟨A, pair_right_mem htr (htr.mem_of_mem hgM hxA)⟩
              ⟨p, htr.mem_of_mem (pair_right_mem htr (htr.mem_of_mem hgM hxA)) hpA⟩
              hxA hpA⟩)⟩
      refine ⟨δ₀.toZFSet, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hξ, hδ₀Mem⟩,
          ⟨ξ, htr.mem_of_mem hμM hξ⟩, ⟨δ₀.toZFSet, hδ₀M⟩, rfl,
          .inl ⟨x, hxξ, hfibδ₀⟩⟩,
        fun δ hδ ↦ ?_⟩
      obtain ⟨_, ξ', δ', hEq, hbr⟩ := ZFSet.mem_sep.mp hδ
      obtain ⟨hξEq, hδEq⟩ := ZFSet.pair_injective hEq
      rcases hbr with ⟨x', hx'ξ, hfib'⟩ | ⟨hno, _⟩
      · have hx'Eq : x' = x := Subtype.ext (hjInj.2 x'.1
          (ZFSet.pair_mem_prod.mp (hjInj.1.1 hx'ξ)).1 x.1 hxX ξ (hξEq ▸ hx'ξ) hxξ)
        subst hx'Eq
        obtain ⟨δ₁, _, hδ₁Eq⟩ := Ordinal.mem_toZFSet_iff.mp hfib'.1
        rcases lt_trichotomy δ₁ δ₀ with hlt | rfl | hgt
        · exact (hfibδ₀.2.2 δ'
            (hδ₁Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hfib'.2.1).elim
        · exact hδEq.trans hδ₁Eq.symm
        · exact (hfib'.2.2 ⟨δ₀.toZFSet, hδ₀M⟩
            (hδ₁Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) hfibδ₀.2.1).elim
      · exact (hno ⟨x, hξEq.symm ▸ hxξ⟩).elim
    · refine ⟨∅, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hξ, h0κ⟩,
          ⟨ξ, htr.mem_of_mem hμM hξ⟩, ⟨∅, h0M⟩, rfl, .inr ⟨hex, rfl⟩⟩,
        fun δ hδ ↦ ?_⟩
      obtain ⟨_, ξ', δ', hEq, hbr⟩ := ZFSet.mem_sep.mp hδ
      obtain ⟨hξEq, hδEq⟩ := ZFSet.pair_injective hEq
      rcases hbr with ⟨x', hx'ξ, _⟩ | ⟨_, h0⟩
      · exact (hex ⟨x', hξEq ▸ hx'ξ⟩).elim
      · exact hδEq.trans h0
  obtain ⟨β, hβκ, hβbdd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hreg hμκ hhM hhFunc
  have hgInβ : ∀ x ∈ X, ∀ A, ZFSet.pair x A ∈ g → ∀ p ∈ A, p ∈ P β := by
    intro x hxX A hxA p hpA
    obtain ⟨ξ, hxξ, _⟩ := hjInj.1.2 x hxX
    have hξμ := (ZFSet.pair_mem_prod.mp (hjInj.1.1 hxξ)).2
    obtain ⟨δz, hξδ, _⟩ := hhFunc.2 ξ hξμ
    have hδβ := hβbdd ξ hξμ δz hξδ
    obtain ⟨_, ξ', δ', hEq, hbr⟩ := ZFSet.mem_sep.mp hξδ
    obtain ⟨hξEq, hδEq⟩ := ZFSet.pair_injective hEq
    rcases hbr with ⟨x', hx'ξ, hfib'⟩ | ⟨hno, _⟩
    · have hx'Eq : x'.1 = x := hjInj.2 x'.1 (ZFSet.pair_mem_prod.mp (hjInj.1.1 hx'ξ)).1
        x hxX ξ (hξEq ▸ hx'ξ) hxξ
      have hAM := pair_right_mem htr (htr.mem_of_mem hgM hxA)
      have hdomδ : p.dom ⊆ δ'.1 :=
        hfib'.2.1 ⟨A, hAM⟩ ⟨p, htr.mem_of_mem hAM hpA⟩ (hx'Eq.symm ▸ hxA) hpA
      have hpPκ : p ∈ P κ := ((hgSpec x hxX A hxA p).mp hpA).1
      exact hPdomRec β hβκ.le p hpPκ fun a ha ↦
        (ZFSet.isOrdinal_toZFSet β).isTransitive.mem_trans (hdomδ ha) (hδEq ▸ hδβ)
    · exact (hno ⟨⟨x, htr.mem_of_mem hXM hxX⟩, hξEq.symm ▸ hxξ⟩).elim
  -- Step 5: Show `Y ∈ M[G_β]` via comprehension from `g, gSet_β ∈ M[G_β]`.
  let Gβ : Set ZFSet.{u} := {p | p ∈ G ∧ p ∈ P β}
  have hGβ' := hGβ β hβκ.le
  have hZFGβ := stZFModel_genericExtension hZF (hPβPos β hβκ.le) (hPβM β hβκ.le)
    (hlePβM β hβκ.le) h0M hGβ'
  have hsubβ : M ⊆ M.genericExtension Gβ := stSubs_genericExtension hZF h0M hGβ'.2.1
  obtain ⟨gSetβ, hgSetβM, hgSetβSpec⟩ :=
    gSet_mem_genericExtension hZF (hPβM β hβκ.le) h0M hGβ'
  have hYMβ : ZFSet.nameVal G ρ ∈ M.genericExtension Gβ := by
    have htrβ := hZFGβ.isTransitiveClass
    have hDef : (M.genericExtension Gβ).StDef 1 (fun xs ↦
        ∃ A p : M.genericExtension Gβ,
          ZFSet.pair (xs 0).1 A.1 ∈ g ∧ p.1 ∈ A.1 ∧ p.1 ∈ gSetβ) :=
      (StDef.ex <| StDef.ex <|
        (stDef_pairMem_const htrβ ⟨g, hsubβ hgM⟩ 2 1).and <|
        (StDef.of_mem 0 1).and <|
        (StDef.of_mem_const 0 ⟨gSetβ, hgSetβM⟩)).congr fun _ ↦ Iff.rfl
    have hEq : ZFSet.nameVal G ρ = X.sep fun x ↦
        ∃ A p : M.genericExtension Gβ,
          ZFSet.pair x A.1 ∈ g ∧ p.1 ∈ A.1 ∧ p.1 ∈ gSetβ :=
      ZFSet.ext fun x ↦ by
        rw [hYchar x, ZFSet.mem_sep]
        refine and_congr_right fun hxX ↦ ⟨fun ⟨A, hxA, p, hpA, hpG⟩ ↦ ?_,
          fun ⟨A, p, hxA, hpA, hpg⟩ ↦ ⟨A.1, hxA, p.1, hpA, ((hgSetβSpec p.1).mp hpg).1⟩⟩
        have hAM := pair_right_mem htr (htr.mem_of_mem hgM hxA)
        exact ⟨⟨A, hsubβ hAM⟩, ⟨p, hsubβ (htr.mem_of_mem hAM hpA)⟩, hxA, hpA,
          (hgSetβSpec p).mpr ⟨hpG, hgInβ x hxX A hxA p hpA⟩⟩
    exact hEq ▸ hDef.sep_mem htrβ hZFGβ.satisfiesComprehension (hsubβ hXM)
  exact ⟨β, hβκ, g, mem_funcSpaceIn_iff.mpr ⟨hgM, hgFunc⟩, hgInβ, hYchar, hYMβ⟩

/-- Evaluating `restrictRelName (P α) ∅ θ₀ (decodeRelName U ∅ θ₀ g)` under `G_α` reproduces
any relation `le₀ ⊆ θ₀ × θ₀` coded by `g` with conditions inside `P β` whenever `β ≤ α ≤ κ`. -/
theorem nameVal_restrictRelName_decodeRelName_eq {U Pα Pβ θ₀ g le₀ : ZFSet.{u}}
    {G Gα : Set ZFSet.{u}}
    (hPβsubα : Pβ ⊆ Pα) (hPαsubU : Pα ⊆ U) (h0Gα : (∅ : ZFSet.{u}) ∈ Gα)
    (hGαSpec : ∀ p, p ∈ Gα ↔ p ∈ G ∧ p ∈ Pα)
    (hgInβ : ∀ x ∈ θ₀.prod θ₀, ∀ A, ZFSet.pair x A ∈ g → ∀ p ∈ A, p ∈ Pβ)
    (hleChar : ∀ x, x ∈ le₀ ↔
      x ∈ θ₀.prod θ₀ ∧ ∃ A, ZFSet.pair x A ∈ g ∧ ∃ p ∈ A, p ∈ G) :
    ZFSet.nameVal Gα (restrictRelName Pα ∅ θ₀ (decodeRelName U ∅ θ₀ g)) = le₀ := by
  refine ZFSet.ext fun z ↦ ?_
  rw [ZFSet.mem_nameVal_iff, hleChar z]
  refine ⟨fun ⟨σ, p, hpGα, hσp, hzEq⟩ ↦ ?_, fun ⟨hzProd, A, hzA, p, hpA, hpG⟩ ↦ ?_⟩
  · obtain ⟨hdec, a, ha, b, hb, p', _, hEq1⟩ := mem_restrictRelName_iff.mp hσp
    obtain ⟨a', ha', b', hb', p'', _, hEq2, A, hxA, hpA⟩ := mem_decodeRelName_iff.mp hdec
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq1
    obtain ⟨hckEq, rfl⟩ := ZFSet.pair_injective hEq2
    have hEqab : ZFSet.pair a b = ZFSet.pair a' b' := by
      have h1 := congrArg (ZFSet.nameVal Gα) hckEq
      rwa [ZFSet.nameVal_checkName h0Gα, ZFSet.nameVal_checkName h0Gα] at h1
    have hzEq' : ZFSet.pair a' b' = z := by
      rw [← hEqab, ← ZFSet.nameVal_checkName h0Gα (ZFSet.pair a b), hzEq]
    exact hzEq' ▸
      ⟨ZFSet.pair_mem_prod.mpr ⟨ha', hb'⟩, A, hxA, p, hpA, ((hGαSpec p).mp hpGα).1⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hzProd
    have hpα : p ∈ Pα := hPβsubα (hgInβ _ hzProd A hzA p hpA)
    refine ⟨ZFSet.checkName ∅ (ZFSet.pair a b), p, (hGαSpec p).mpr ⟨hpG, hpα⟩,
      mem_restrictRelName_iff.mpr ⟨mem_decodeRelName_iff.mpr
          ⟨a, ha, b, hb, p, hPαsubU hpα, rfl, A, hzA, hpA⟩,
        a, ha, b, hb, p, hpα, rfl⟩,
      ZFSet.nameVal_checkName h0Gα _⟩

end IteratedFactor

end ZFClass
