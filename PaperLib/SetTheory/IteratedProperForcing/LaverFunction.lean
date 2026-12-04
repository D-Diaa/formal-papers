module

public import PaperLib.SetTheory.IteratedProperForcing.LaverWitness

/-!
# Laver's Universal Guessing Function

This file completes the proof of **Laver's Universal Guessing Theorem** (Laver 1978,
*Israel J. Math.* 29, 385–388): every supercompact cardinal $\kappa$ carries a Laver universal
guessing function $\ell : \mathrm{Ord} \to V$ (`Cardinal.IsLaverFunction κ ℓ`).

## Main declarations

- `Cardinal.laverGraphPrefix`: the initial segment $\{\langle \beta, \ell(\beta) \rangle \mid
  \beta < \alpha\}$ of a function's graph.
- `Cardinal.laverFun`: Laver's transfinite recursion on ordinals selecting, at each ordinal
  $\alpha$ for which a counterexample below $\kappa$ exists, a witness $x$ for the least
  counterexample cardinal $\lambda_0 < \kappa$ (and $\emptyset$ otherwise).
- `Cardinal.laverFun_mem_vonNeumann`: for supercompact $\kappa$, every value `laverFun κ α` lies
  in $V_\kappa$.
- `Cardinal.laverSpecIn_laverGraph`: the graph `laverGraph κ (laverFun κ)` satisfies the
  first-order specification `LaverDef.LaverSpecIn Set.univ κ.ord.toZFSet`.
- `Cardinal.guessedByFineNormalIn_laverGraph`: Laver's reflection contradiction showing that no
  counterexample $(\lambda_0, x_0)$ with $\kappa \le \lambda_0$ and $|\mathrm{tc}(x_0)| \le
  \lambda_0$ can exist.
- `Cardinal.exists_isLaverFunction`: existence (under standard Lean axioms) of a Laver universal
  guessing
  function for every supercompact cardinal $\kappa$.
-/

@[expose] public section

universe u

open Ordinal Cardinal

namespace Cardinal

/-! ### 1. Initial Segments of the Laver Graph and Transfinite Recursion -/

/-- The initial segment $\{\langle \beta, \ell(\beta) \rangle \mid \beta < \alpha\}$ of the graph
of `ℓ : Ordinal.{u} → ZFSet.{u}`. -/
noncomputable def laverGraphPrefix (ℓ : Ordinal.{u} → ZFSet.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun b : α.ToType ↦
    {ZFSet.pair ((Ordinal.ToType.mk (o := α)).symm b).1.toZFSet
      (ℓ ((Ordinal.ToType.mk (o := α)).symm b).1)}

@[simp]
theorem mem_laverGraphPrefix_iff {ℓ : Ordinal.{u} → ZFSet.{u}} {α : Ordinal.{u}}
    {z : ZFSet.{u}} :
    z ∈ laverGraphPrefix ℓ α ↔ ∃ β < α, z = ZFSet.pair β.toZFSet (ℓ β) := by
  simp only [laverGraphPrefix, ZFSet.mem_iUnion, ZFSet.mem_singleton]
  exact ⟨fun ⟨b, hEq⟩ ↦ ⟨_, ((Ordinal.ToType.mk (o := α)).symm b).2, hEq⟩,
    fun ⟨β, hβ, hEq⟩ ↦ ⟨Ordinal.ToType.mk ⟨β, hβ⟩, by simpa using hEq⟩⟩

/-- For `α ≤ κ.ord`, `laverGraphPrefix ℓ α` is the restriction of `laverGraph κ ℓ` to `α`. -/
theorem isRestr_laverGraph_laverGraphPrefix {κ : Cardinal.{u}} {ℓ : Ordinal.{u} → ZFSet.{u}}
    {α : Ordinal.{u}} (hα : α ≤ κ.ord) :
    LaverDef.IsRestr (laverGraph κ ℓ) α.toZFSet (laverGraphPrefix ℓ α) := by
  rw [LaverDef.isRestr_iff]
  intro p
  rw [mem_laverGraphPrefix_iff, mem_laverGraph_iff]
  constructor
  · rintro ⟨β, hβα, rfl⟩
    exact ⟨⟨β, hβα.trans_le hα, rfl⟩,
      β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα, ℓ β, rfl⟩
  · rintro ⟨⟨β, _, rfl⟩, γ, hγ, y, hp⟩
    obtain ⟨hβγ, _⟩ := ZFSet.pair_injective hp
    have hβα : β < α := Ordinal.toZFSet_mem_toZFSet_iff.mp (hβγ ▸ hγ)
    exact ⟨β, hβα, rfl⟩

/-- Laver's universal guessing function for `κ`, constructed by transfinite recursion picking a
counterexample witness at the least counterexample cardinal below `κ` whenever one exists. -/
noncomputable def laverFun (κ : Cardinal.{u}) : Ordinal.{u} → ZFSet.{u} :=
  WellFoundedLT.fix fun α rec ↦ by
    classical
    let G : ZFSet.{u} := ZFSet.iUnion fun b : α.ToType ↦
      {ZFSet.pair ((Ordinal.ToType.mk (o := α)).symm b).1.toZFSet
        (rec ((Ordinal.ToType.mk (o := α)).symm b).1 ((Ordinal.ToType.mk (o := α)).symm b).2)}
    let S : Set Ordinal.{u} := {o : Ordinal.{u} |
      ∃ x : ZFSet.{u}, LaverDef.IsCounterexIn Set.univ κ.ord.toZFSet α.toZFSet G o.toZFSet x}
    exact if h : S.Nonempty then
      Classical.choose (WellFounded.min_mem wellFounded_lt S h)
    else ∅

/-- If a counterexample below `κ` exists at `α`, then `laverFun κ α` is a counterexample witness
for the least counterexample ordinal `o₀`. -/
theorem laverFun_spec_of_nonempty {κ : Cardinal.{u}} {α : Ordinal.{u}}
    (h : ({o : Ordinal.{u} | ∃ x : ZFSet.{u},
      LaverDef.IsCounterexIn Set.univ κ.ord.toZFSet α.toZFSet
        (laverGraphPrefix (laverFun κ) α) o.toZFSet x}).Nonempty) :
    let S : Set Ordinal.{u} := {o : Ordinal.{u} | ∃ x : ZFSet.{u},
      LaverDef.IsCounterexIn Set.univ κ.ord.toZFSet α.toZFSet
        (laverGraphPrefix (laverFun κ) α) o.toZFSet x}
    let o₀ : Ordinal.{u} := WellFounded.min wellFounded_lt S h
    LaverDef.IsCounterexIn Set.univ κ.ord.toZFSet α.toZFSet
      (laverGraphPrefix (laverFun κ) α) o₀.toZFSet (laverFun κ α) ∧
    ∀ o' < o₀, ¬ ∃ x' : ZFSet.{u},
      LaverDef.IsCounterexIn Set.univ κ.ord.toZFSet α.toZFSet
        (laverGraphPrefix (laverFun κ) α) o'.toZFSet x' := by
  classical
  dsimp only
  let S : Set Ordinal.{u} := {o : Ordinal.{u} | ∃ x : ZFSet.{u},
    LaverDef.IsCounterexIn Set.univ κ.ord.toZFSet α.toZFSet
      (laverGraphPrefix (laverFun κ) α) o.toZFSet x}
  have hval : laverFun κ α = Classical.choose (WellFounded.min_mem wellFounded_lt S h) := by
    conv_lhs => rw [laverFun, WellFoundedLT.fix_eq]
    exact dite_eq_left h
  refine ⟨hval ▸ Classical.choose_spec (WellFounded.min_mem wellFounded_lt S h),
    fun o' ho' hmem ↦ WellFounded.not_lt_min wellFounded_lt S hmem ho'⟩

/-- If no counterexample below `κ` exists at `α`, then `laverFun κ α = ∅`. -/
theorem laverFun_eq_empty_of_not_nonempty {κ : Cardinal.{u}} {α : Ordinal.{u}}
    (h : ¬ ({o : Ordinal.{u} | ∃ x : ZFSet.{u},
      LaverDef.IsCounterexIn Set.univ κ.ord.toZFSet α.toZFSet
        (laverGraphPrefix (laverFun κ) α) o.toZFSet x}).Nonempty) :
    laverFun κ α = ∅ := by
  classical
  conv_lhs => rw [laverFun, WellFoundedLT.fix_eq]
  exact dite_eq_right h

/-- For supercompact `κ`, every value `laverFun κ α` lies in `ZFSet.vonNeumann κ.ord`. -/
theorem laverFun_mem_vonNeumann {κ : Cardinal.{u}} (hκ : κ.IsSupercompact) (α : Ordinal.{u}) :
    laverFun κ α ∈ ZFSet.vonNeumann κ.ord := by
  classical
  let S : Set Ordinal.{u} := {o : Ordinal.{u} | ∃ x : ZFSet.{u},
    LaverDef.IsCounterexIn Set.univ κ.ord.toZFSet α.toZFSet
      (laverGraphPrefix (laverFun κ) α) o.toZFSet x}
  by_cases hS : S.Nonempty
  · obtain ⟨hce, _⟩ := laverFun_spec_of_nonempty hS
    obtain ⟨hα_unc, ho₀_lt, ho₀_card, hα_sub, htc, _⟩ := hce
    obtain ⟨α_card, hωα, hα_eq⟩ := LaverDef.isUncountableCardIn_univ_iff.mp hα_unc
    obtain ⟨lam, hlam_eq⟩ := LaverDef.isCardIn_univ_iff.mp ho₀_card
    have hlam_lt_κ : lam < κ := by
      rw [← Cardinal.ord_lt_ord]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mp (hlam_eq ▸ ho₀_lt)
    have hα_le_lam : α_card ≤ lam := by
      rw [← Cardinal.ord_le_ord]
      by_contra hlt
      push Not at hlt
      have hmem : lam.ord.toZFSet ∈ α_card.ord.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      have hself : lam.ord.toZFSet ∈ lam.ord.toZFSet :=
        (hlam_eq ▸ hα_sub) (hα_eq ▸ hmem)
      exact (lt_irrefl lam.ord) (Ordinal.toZFSet_mem_toZFSet_iff.mp hself)
    have hω_le_lam : ℵ₀ ≤ lam := hωα.le.trans hα_le_lam
    have hcard_tc : (laverFun κ α).transitiveClosure.card ≤ lam :=
      (LaverDef.hasSmallTCIn_univ_iff hω_le_lam).mp (hlam_eq ▸ htc)
    rw [ZFSet.mem_vonNeumann]
    exact (LaverDef.rank_lt_ord_succ_of_card_tc_le hω_le_lam hcard_tc).trans_le
      (Cardinal.ord_le_ord.mpr (Order.succ_le_of_lt hlam_lt_κ))
  · rw [laverFun_eq_empty_of_not_nonempty hS, ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans hκ.1)

/-- The graph `laverGraph κ (laverFun κ)` satisfies Laver's first-order specification
`LaverDef.LaverSpecIn Set.univ κ.ord.toZFSet`. -/
theorem laverSpecIn_laverGraph {κ : Cardinal.{u}} :
    LaverDef.LaverSpecIn Set.univ κ.ord.toZFSet (laverGraph κ (laverFun κ)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Every element of `laverGraph κ (laverFun κ)` is an ordered pair with first coordinate `< κ`.
    intro p hp
    obtain ⟨α, hα, rfl⟩ := mem_laverGraph_iff.mp hp
    refine ⟨α.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hα,
      {α.toZFSet, laverFun κ α}, ZFSet.mem_pair.mpr (.inr rfl),
      laverFun κ α, ZFSet.mem_pair.mpr (.inr rfl), rfl⟩
  · -- Total single-valued function on `κ.ord.toZFSet`.
    intro α hα
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
    refine ⟨laverFun κ a, trivial, mem_laverGraph_iff.mpr ⟨a, ha, rfl⟩, fun y' _ hy' ↦ ?_⟩
    obtain ⟨b, _, hEq⟩ := mem_laverGraph_iff.mp hy'
    obtain ⟨hab, hyEq⟩ := ZFSet.pair_injective hEq
    have hba : a = b := Ordinal.toZFSet_injective hab
    exact hyEq.trans (congrArg (laverFun κ) hba.symm)
  · -- Counterexample minimality clause.
    intro α hα G _ hrestr ⟨lam, _, x, _, hce⟩
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
    have hG_eq : G = laverGraphPrefix (laverFun κ) a := by
      ext p
      rw [(LaverDef.isRestr_iff.mp hrestr) p,
        ← (LaverDef.isRestr_iff.mp (isRestr_laverGraph_laverGraphPrefix ha.le)) p]
    subst hG_eq
    obtain ⟨o, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hce.2.1
    let S : Set Ordinal.{u} := {o' : Ordinal.{u} | ∃ x' : ZFSet.{u},
      LaverDef.IsCounterexIn Set.univ κ.ord.toZFSet a.toZFSet
        (laverGraphPrefix (laverFun κ) a) o'.toZFSet x'}
    have hS : S.Nonempty := ⟨o, x, hce⟩
    obtain ⟨hspec, hmin⟩ := laverFun_spec_of_nonempty hS
    refine ⟨(WellFounded.min wellFounded_lt S hS).toZFSet, trivial,
      fun lam' hlam' ⟨x', _, hx'⟩ ↦ ?_, fun y _ hy ↦ ?_⟩
    · obtain ⟨o', ho', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hlam'
      exact hmin o' ho' ⟨x', hx'⟩
    · obtain ⟨b, _, hEq⟩ := mem_laverGraph_iff.mp hy
      obtain ⟨hab, hyEq⟩ := ZFSet.pair_injective hEq
      have hba : a = b := Ordinal.toZFSet_injective hab
      have hy_val : y = laverFun κ a := hyEq.trans (congrArg (laverFun κ) hba.symm)
      exact hy_val ▸ hspec

/-! ### 2. Laver's Reflection Contradiction and Existence of a Laver Function -/

/-- **Laver's Reflection Theorem**: for supercompact `κ`, every pair `(lam₀, x₀)` with `κ ≤ lam₀`
and `x₀.transitiveClosure.card ≤ lam₀` is guessed by some fine normal ultrafilter on
`SmallSubsets κ lam₀`. -/
theorem guessedByFineNormalIn_laverGraph {κ lam₀ : Cardinal.{u}} (hκ : κ.IsSupercompact)
    (hκlam₀ : κ ≤ lam₀) {x₀ : ZFSet.{u}} (hx₀ : x₀.transitiveClosure.card ≤ lam₀) :
    LaverDef.GuessedByFineNormalIn Set.univ κ.ord.toZFSet lam₀.ord.toZFSet
      (laverGraph κ (laverFun κ)) x₀ := by
  by_contra hnot
  let F : ZFSet.{u} := laverGraph κ (laverFun κ)
  let δ : Ordinal.{u} := (Order.succ lam₀).ord
  have hω_lt_lam₀ : ℵ₀ < lam₀ := hκ.1.trans_le hκlam₀
  have hδ : Order.IsSuccLimit δ :=
    Cardinal.isSuccLimit_ord (hω_lt_lam₀.le.trans (Order.le_succ lam₀))
  have hκ_lim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.1.le
  have hκ_rank : κ.ord.toZFSet.rank < δ := by
    rw [Ordinal.rank_toZFSet]
    exact Cardinal.ord_lt_ord.mpr (hκlam₀.trans_lt (Order.lt_succ lam₀))
  have hlam₀_rank : lam₀.ord.toZFSet.rank < δ := by
    rw [Ordinal.rank_toZFSet]
    exact Cardinal.ord_lt_ord.mpr (Order.lt_succ lam₀)
  have hx₀_rank : x₀.rank < δ := LaverDef.rank_lt_ord_succ_of_card_tc_le hω_lt_lam₀.le hx₀
  have hF_sub_Vκ : ∀ p ∈ F, p ∈ ZFSet.vonNeumann κ.ord := fun p hp ↦ by
    obtain ⟨α, hα, rfl⟩ := mem_laverGraph_iff.mp hp
    rw [ZFSet.mem_vonNeumann]
    refine LaverDef.rank_orderedPair_lt hκ_lim ?_
      (ZFSet.mem_vonNeumann.mp (laverFun_mem_vonNeumann hκ α))
    rw [Ordinal.rank_toZFSet]
    exact hα
  have hF_rank : F.rank < δ := by
    have hle : F.rank ≤ κ.ord := ZFSet.rank_le_iff.mpr fun p hp ↦
      ZFSet.mem_vonNeumann.mp (hF_sub_Vκ p hp)
    exact hle.trans_lt (Cardinal.ord_lt_ord.mpr (hκlam₀.trans_lt (Order.lt_succ lam₀)))
  -- Choose `μ ≥ max(lam₀, |V_δ|)` and a fine normal ultrafilter `W` on `SmallSubsets κ μ`.
  let μ : Cardinal.{u} := max lam₀ (ZFSet.vonNeumann δ).card
  have hlam₀μ : lam₀ ≤ μ := le_max_left _ _
  have hκμ : κ ≤ μ := hκlam₀.trans hlam₀μ
  obtain ⟨_, _, W, hW⟩ := hκ.2 μ hκμ
  let hwfW := Ultrafilter.wellFounded_ultMem W hκ.1 hW.1
  let M : ZFClass.{u} := Ultrafilter.ultModel W hwfW
  let j : ZFSet.{u} → ZFSet.{u} := Ultrafilter.ultEmbed W hwfW
  have hM_tr : M.IsTransitiveClass :=
    (Ultrafilter.isInnerModelZFC_ultModel W hwfW).isInnerModel.isTransitiveClass
  have helem : ZFClass.IsElementaryEmbedding Set.univ M j :=
    Ultrafilter.isElementaryEmbedding_ultEmbed W hwfW
  have hjM : ∀ z ∈ (Set.univ : ZFClass.{u}), j z ∈ M := fun z _ ↦
    Ultrafilter.ultEmbed_mem_ultModel W hwfW z
  have hscW : ZFClass.IsLambdaSupercompactEmbedding κ μ M j :=
    hW.isLambdaSupercompactEmbedding hκ.1 hκμ
  have hVδ : ∀ z ∈ ZFSet.vonNeumann δ, z ∈ M := fun z hz ↦
    hW.mem_ultModel_of_mem_vonNeumann hκ.1 hκμ hwfW (le_max_right _ _) hz
  have hjκ_ord : (j κ.ord.toZFSet).IsOrdinal :=
    (LaverDef.isTransDef_isOrdinal.transfer hM_tr helem ![κ.ord.toZFSet]).mp
      (ZFSet.isOrdinal_toZFSet κ.ord)
  have hmem_jκ_of_le : ∀ {c : Cardinal.{u}}, c ≤ μ → c.ord.toZFSet ∈ j κ.ord.toZFSet :=
    fun {c} hcμ ↦ by
      rcases hcμ.eq_or_lt with rfl | hlt
      · exact hscW.2.2.1
      · exact hjκ_ord.isTransitive.mem_trans
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Cardinal.ord_lt_ord.mpr hlt)) hscW.2.2.1
  have hκ_mem_jκ : κ.ord.toZFSet ∈ j κ.ord.toZFSet := hmem_jκ_of_le hκμ
  have hlam₀_mem_jκ : lam₀.ord.toZFSet ∈ j κ.ord.toZFSet := hmem_jκ_of_le hlam₀μ
  -- Transfer `LaverSpecIn Set.univ κ.ord.toZFSet F` to `M`.
  have hspecM : LaverDef.LaverSpecIn M (j κ.ord.toZFSet) (j F) :=
    (LaverDef.isTransDef_laverSpecIn.transfer hM_tr helem ![κ.ord.toZFSet, F]).mp
      laverSpecIn_laverGraph
  -- Show `j(F) ↾ κ = F`.
  have hrestr : LaverDef.IsRestr (j F) κ.ord.toZFSet F := by
    rw [LaverDef.isRestr_iff]
    intro p
    constructor
    · intro hpF
      have hjp : j p = p :=
        Ultrafilter.ultEmbed_eq_self_of_mem_vonNeumann W hwfW hW.1 hκ.isInaccessible
          (hF_sub_Vκ p hpF)
      have hp_jF : p ∈ j F := hjp ▸ ((helem.map_mem_iff trivial trivial).mpr hpF)
      obtain ⟨α, hα, rfl⟩ := mem_laverGraph_iff.mp hpF
      exact ⟨hp_jF, α.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hα, laverFun κ α, rfl⟩
    · rintro ⟨hp_jF, β, hβ, y, rfl⟩
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
      have hpairF : ZFSet.pair α.toZFSet (laverFun κ α) ∈ F :=
        mem_laverGraph_iff.mpr ⟨α, hα, rfl⟩
      have hjp_laver : j (ZFSet.pair α.toZFSet (laverFun κ α)) =
          ZFSet.pair α.toZFSet (laverFun κ α) :=
        Ultrafilter.ultEmbed_eq_self_of_mem_vonNeumann W hwfW hW.1 hκ.isInaccessible
          (hF_sub_Vκ _ hpairF)
      have hpair_jF : ZFSet.pair α.toZFSet (laverFun κ α) ∈ j F :=
        hjp_laver ▸ ((helem.map_mem_iff trivial trivial).mpr hpairF)
      have hjFM : j F ∈ M := hjM F trivial
      have hyM : y ∈ M := hM_tr.mem_of_mem
        (hM_tr.mem_of_mem (hM_tr.mem_of_mem hjFM hp_jF) (ZFSet.mem_pair.mpr (.inr rfl)))
        (ZFSet.mem_pair.mpr (.inr rfl))
      have hℓM : laverFun κ α ∈ M := hM_tr.mem_of_mem
        (hM_tr.mem_of_mem (hM_tr.mem_of_mem hjFM hpair_jF) (ZFSet.mem_pair.mpr (.inr rfl)))
        (ZFSet.mem_pair.mpr (.inr rfl))
      have hα_jκ : α.toZFSet ∈ j κ.ord.toZFSet :=
        hjκ_ord.isTransitive.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα) hκ_mem_jκ
      obtain ⟨y₀, _, _, huniq⟩ := hspecM.2.1 α.toZFSet hα_jκ
      have hyEq : y = laverFun κ α :=
        (huniq y hyM hp_jF).trans (huniq (laverFun κ α) hℓM hpair_jF).symm
      exact hyEq ▸ hpairF
  -- `(lam₀, x₀)` is still a counterexample inside `M` by `V_δ`-absoluteness.
  have hce₀ : LaverDef.IsCounterexIn M (j κ.ord.toZFSet) κ.ord.toZFSet F lam₀.ord.toZFSet x₀ := by
    refine ⟨?_, hlam₀_mem_jκ, ?_, ?_, ?_, ?_⟩
    · exact (LaverDef.isUncountableCardIn_iff_univ hδ hVδ hκ_rank).mpr
        (LaverDef.isUncountableCardIn_univ_iff.mpr ⟨κ, hκ.1, rfl⟩)
    · exact (LaverDef.isCardIn_iff_univ hδ hVδ hlam₀_rank).mpr
        (LaverDef.isCardIn_univ_iff.mpr ⟨lam₀, rfl⟩)
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ha.trans_le (Cardinal.ord_le_ord.mpr hκlam₀))
    · exact (LaverDef.hasSmallTCIn_iff_univ hδ hVδ hlam₀_rank hx₀_rank).mpr
        ((LaverDef.hasSmallTCIn_univ_iff hω_lt_lam₀.le).mpr hx₀)
    · intro hguessM
      exact hnot ((LaverDef.guessedByFineNormalIn_iff_univ hM_tr hδ hVδ
        hκ_rank hlam₀_rank hF_rank hx₀_rank).mp hguessM)
  -- Instantiate `hspecM` at `κ.ord.toZFSet ∈ j κ.ord.toZFSet`.
  have hFM : F ∈ M := hVδ F (ZFSet.mem_vonNeumann.mpr hF_rank)
  have hlam₀M : lam₀.ord.toZFSet ∈ M := hVδ _ (ZFSet.mem_vonNeumann.mpr hlam₀_rank)
  have hx₀M : x₀ ∈ M := hVδ x₀ (ZFSet.mem_vonNeumann.mpr hx₀_rank)
  obtain ⟨y_star, hy_starM, hpair_star, _⟩ := hspecM.2.1 κ.ord.toZFSet hκ_mem_jκ
  obtain ⟨lam_star, _, hmin_star, hval_star⟩ :=
    hspecM.2.2 κ.ord.toZFSet hκ_mem_jκ F hFM hrestr ⟨lam₀.ord.toZFSet, hlam₀M, x₀, hx₀M, hce₀⟩
  have hce_star : LaverDef.IsCounterexIn M (j κ.ord.toZFSet) κ.ord.toZFSet F lam_star y_star :=
    hval_star y_star hy_starM hpair_star
  -- Minimality forces `lam_star ≤ lam₀.ord`, so `lam_star = lam₁.ord` with `κ ≤ lam₁ ≤ lam₀`.
  have hlam_star_ord : lam_star.IsOrdinal := hce_star.2.2.1.1
  have hlam_star_le : lam_star.rank ≤ lam₀.ord := by
    by_contra hlt
    push Not at hlt
    have hmem : lam₀.ord.toZFSet ∈ lam_star := by
      rw [← hlam_star_ord.toZFSet_rank_eq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
    exact hmin_star lam₀.ord.toZFSet hmem ⟨x₀, hx₀M, hce₀⟩
  have hlam_star_rank : lam_star.rank < δ :=
    hlam_star_le.trans_lt (Cardinal.ord_lt_ord.mpr (Order.lt_succ lam₀))
  obtain ⟨lam₁, hlam₁_eq⟩ := LaverDef.isCardIn_univ_iff.mp
    ((LaverDef.isCardIn_iff_univ hδ hVδ hlam_star_rank).mp hce_star.2.2.1)
  have hlam₁_le_lam₀ : lam₁ ≤ lam₀ := by
    rw [← Cardinal.ord_le_ord, ← Ordinal.rank_toZFSet lam₁.ord, ← hlam₁_eq]
    exact hlam_star_le
  have hκ_le_lam₁ : κ ≤ lam₁ := by
    rw [← Cardinal.ord_le_ord]
    by_contra hlt
    push Not at hlt
    have hmem : lam₁.ord.toZFSet ∈ κ.ord.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
    have hself : lam₁.ord.toZFSet ∈ lam₁.ord.toZFSet :=
      (hlam₁_eq ▸ hce_star.2.2.2.1) hmem
    exact (lt_irrefl lam₁.ord) (Ordinal.toZFSet_mem_toZFSet_iff.mp hself)
  -- `HasSmallTCIn` is upward absolute (`M → V`), giving `|tc(y_star)| ≤ lam₁` and `rank < δ`.
  have hy_star_tc : y_star.transitiveClosure.card ≤ lam₁ :=
    (LaverDef.hasSmallTCIn_univ_iff (hκ.1.le.trans hκ_le_lam₁)).mp
      (LaverDef.hasSmallTCIn_univ_of_mem (hlam₁_eq ▸ hce_star.2.2.2.2.1))
  have hy_star_rank : y_star.rank < δ :=
    (LaverDef.rank_lt_ord_succ_of_card_tc_le (hκ.1.le.trans hκ_le_lam₁) hy_star_tc).trans_le
      (Cardinal.ord_le_ord.mpr (Order.succ_le_succ hlam₁_le_lam₀))
  -- Project `W` from `μ` down to `lam₁`: `U` guesses `y_star` at `κ`!
  have hproj_mem := hW.proj_pair_mem_ultEmbed hκ.1 hκ_le_lam₁ (hlam₁_le_lam₀.trans hlam₀μ)
    hy_star_tc hpair_star
  have hguess_univ : LaverDef.GuessedByFineNormalIn Set.univ κ.ord.toZFSet lam₁.ord.toZFSet
      F y_star :=
    (LaverDef.guessedByFineNormalIn_univ_iff hκ.1 hκ_le_lam₁).mpr
      ⟨W.map (projSmallSubsets (hlam₁_le_lam₀.trans hlam₀μ)),
        hW.map_proj (hlam₁_le_lam₀.trans hlam₀μ), hproj_mem⟩
  have hguess_M : LaverDef.GuessedByFineNormalIn M κ.ord.toZFSet lam₁.ord.toZFSet F y_star :=
    (LaverDef.guessedByFineNormalIn_iff_univ hM_tr hδ hVδ
      hκ_rank (hlam₁_eq ▸ hlam_star_rank) hF_rank hy_star_rank).mpr hguess_univ
  exact (hlam₁_eq ▸ hce_star.2.2.2.2.2) hguess_M

/-- **Laver's Universal Guessing Theorem** (Laver 1978, *Israel J. Math.* 29, 385–388):
every supercompact cardinal `κ` carries a Laver universal guessing function `ℓ`. -/
theorem exists_isLaverFunction {κ : Cardinal.{u}} (hκ : κ.IsSupercompact) :
    ∃ ℓ : Ordinal.{u} → ZFSet.{u}, IsLaverFunction κ ℓ := by
  refine ⟨laverFun κ, ?_⟩
  rw [isLaverFunction_iff]
  refine ⟨hκ, fun α _ ↦ laverFun_mem_vonNeumann hκ α, fun x lam hκlam hx ↦ ?_⟩
  let lam₀ : Cardinal.{u} := max lam (ZFSet.vonNeumann lam.ord).card
  have hlam_le : lam ≤ lam₀ := le_max_left _ _
  have hκlam₀ : κ ≤ lam₀ := hκlam.trans hlam_le
  have hx_sub : x.transitiveClosure ⊆ ZFSet.vonNeumann lam.ord :=
    ZFSet.transitiveClosure_subset (ZFSet.isTransitive_vonNeumann lam.ord)
      (fun z hz ↦ (ZFSet.isTransitive_vonNeumann lam.ord).mem_trans hz hx)
  have hx_tc : x.transitiveClosure.card ≤ lam₀ :=
    (ZFSet.card_mono hx_sub).trans (le_max_right _ _)
  obtain ⟨U, hU, hmem⟩ := (LaverDef.guessedByFineNormalIn_univ_iff hκ.1 hκlam₀).mp
    (guessedByFineNormalIn_laverGraph hκ hκlam₀ hx_tc)
  let hwfU := Ultrafilter.wellFounded_ultMem U hκ.1 hU.1
  have hsc₀ : ZFClass.IsLambdaSupercompactEmbedding κ lam₀
      (Ultrafilter.ultModel U hwfU) (Ultrafilter.ultEmbed U hwfU) :=
    hU.isLambdaSupercompactEmbedding hκ.1 hκlam₀
  exact ⟨Ultrafilter.ultModel U hwfU, Ultrafilter.ultEmbed U hwfU,
    hsc₀.of_le hlam_le, hmem⟩

end Cardinal
