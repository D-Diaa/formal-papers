module

public import PaperLib.LinearAlgebra.BlockFilter.Game

import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.MetricSpace.Polish

/-!
# Local Rosendal Dichotomy for `(p)`- and `(p^+)`-Block Filters

This module proves Rosendal's local dichotomy for analytic subsets of `BlockSeq e` over any
countable field `F` and `F`-vector space `E` equipped with an `ℕ`-indexed basis
`e : Module.Basis ℕ F E`, using only the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Closedness and analyticity of subordinate downsets (`LinearAlgebra.isClosed_le_blockSeq`,
   `LinearAlgebra.measurableSet_le_blockSeq`, `LinearAlgebra.analyticSet_le_blockSeq`)**: for
   every `X₀ : BlockSeq e`, the downset `{Y : BlockSeq e | Y ≤ X₀}` is closed, Borel measurable,
   and under `[Countable F]` analytic in `BlockSeq e`.
2. **Local Rosendal dichotomy for `(p^+)`-block filters
   (`Filter.IsPPlusBlockFilter.local_rosendal_below`,
   `Filter.IsPPlusBlockFilter.local_rosendal`)**: for any `(p^+)`-block filter `ℱ`, any
   `X₀ : BlockSeq e` with `X₀.span ∈ ℱ`, and any analytic set `𝔸 : Set (BlockSeq e)`, there
   exists `X ≤ X₀` with `X.span ∈ ℱ` such that either Player I has a strategy in `F[X]` to play
   out of `𝔸` or Player II has a strategy in `G[X]` to play into `𝔸`.
3. **Restricted local Rosendal dichotomy for `(p)`-block filters
   (`Filter.IsPBlockFilter.restr_local_rosendal_below`,
   `Filter.IsPBlockFilter.restr_local_rosendal`)**: for any `(p)`-block filter `ℱ`, any
   `X₀ : BlockSeq e` with `X₀.span ∈ ℱ`, and any analytic set `𝔸 : Set (BlockSeq e)`, there
   exists `X ≤ X₀` with `X.span ∈ ℱ` such that either Player I has a strategy in `F[X]` to play
   out of `𝔸` or Player II has a strategy in `G_ℱ[X]` to play into `𝔸`.
4. **Base-case and concrete witnesses on `ℕ →₀ ℚ`**
   (`Filter.local_rosendal_empty_witness`, `LinearAlgebra.rosendal_even_tree_rat_witness`,
   `Filter.not_isPBlockFilter_tailBlockFilter`).

## Main declarations

- `LinearAlgebra.isClosed_le_blockSeq`, `LinearAlgebra.measurableSet_le_blockSeq`,
  `LinearAlgebra.analyticSet_le_blockSeq`
- `Filter.IsPPlusBlockFilter.local_rosendal_below`, `Filter.IsPPlusBlockFilter.local_rosendal`
- `Filter.IsPBlockFilter.restr_local_rosendal_below`, `Filter.IsPBlockFilter.restr_local_rosendal`
- `Filter.local_rosendal_empty_witness`, `LinearAlgebra.rosendal_even_tree_rat_witness`,
  `Filter.not_isPBlockFilter_tailBlockFilter`
-/

public section

namespace LinearAlgebra

section DownsetTopology

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- The subordinate downset `{Y : BlockSeq e | Y ≤ X₀}` is closed in `BlockSeq e`. -/
theorem isClosed_le_blockSeq {e : Module.Basis ℕ F E} (X₀ : BlockSeq e) :
    IsClosed {Y : BlockSeq e | Y ≤ X₀} := by
  let _ : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  have heq : {Y : BlockSeq e | Y ≤ X₀} =
      ⋂ n : ℕ, (fun Y : BlockSeq e ↦ Y n) ⁻¹' X₀.span := by
    ext Y
    simp only [Set.mem_ofPred_eq, BlockSeq.le_iff_forall_mem_span, Set.mem_iInter,
      Set.mem_preimage]
  rw [heq]
  exact isClosed_iInter fun n ↦
    (isClosed_discrete X₀.span).preimage (BlockSeq.continuous_apply_of_discrete n)

/-- The subordinate downset `{Y : BlockSeq e | Y ≤ X₀}` is Borel measurable in `BlockSeq e`. -/
theorem measurableSet_le_blockSeq {e : Module.Basis ℕ F E} (X₀ : BlockSeq e) :
    MeasurableSet {Y : BlockSeq e | Y ≤ X₀} :=
  (isClosed_le_blockSeq X₀).measurableSet

/-- Under `[Countable F]`, the subordinate downset `{Y : BlockSeq e | Y ≤ X₀}` is analytic in
`BlockSeq e`. -/
theorem analyticSet_le_blockSeq [Countable F] {e : Module.Basis ℕ F E} (X₀ : BlockSeq e) :
    MeasureTheory.AnalyticSet {Y : BlockSeq e | Y ≤ X₀} :=
  (isClosed_le_blockSeq X₀).analyticSet

end DownsetTopology

end LinearAlgebra

namespace Filter

open LinearAlgebra

section RosendalInternal

universe u v

/-! ### 1. Bounded-delay histories and continuity key lemma -/

private structure ValidHist {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    (e : Module.Basis ℕ F E) where
  pref : BlockPrefix e
  hist : List (Option ℕ)
  len_eq : hist.length = pref.length
  delay_le : ∀ i (_ : i < hist.length), ∀ m : ℕ, hist[i] = some m → m ≤ i

private lemma ValidHist.ext {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} {p q : ValidHist e}
    (hp : p.pref = q.pref) (hh : p.hist = q.hist) : p = q := by
  cases p; cases q; cases hp; cases hh; rfl

private def ValidHist.empty {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    (e : Module.Basis ℕ F E) : ValidHist e where
  pref := BlockPrefix.empty e
  hist := []
  len_eq := rfl
  delay_le _ hi := by simp at hi

private def ValidHist.snoc {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (p : ValidHist e) (v : E) (hlt : p.pref.ltVec v)
    (o : Option ℕ) (ho : ∀ m : ℕ, o = some m → m ≤ p.pref.length) : ValidHist e where
  pref := p.pref.snoc v hlt
  hist := p.hist ++ [o]
  len_eq := by simp [p.len_eq]
  delay_le i hi m hm := by
    have hlen := p.len_eq
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
    · have hi' : i < p.hist.length := by omega
      rw [List.getElem_append_left hi'] at hm
      exact p.delay_le i hi' m hm
    · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hm
      exact hlen ▸ ho m hm

private def ValidHist.snocSome {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (p : ValidHist e) (v : E) (hlt : p.pref.ltVec v)
    (m : ℕ) (hm : m ≤ p.pref.length) : ValidHist e :=
  p.snoc v hlt (some m) fun _ h ↦ (Option.some.inj h) ▸ hm

private def ValidHist.snocNone {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (p : ValidHist e) (v : E) (hlt : p.pref.ltVec v) : ValidHist e :=
  p.snoc v hlt none fun _ h ↦ by cases h

private lemma countable_validHist {F : Type u} {E : Type v} [Field F] [Countable F]
    [AddCommGroup E] [Module F E] (e : Module.Basis ℕ F E) : Countable (ValidHist e) := by
  have hinj : Function.Injective (fun p : ValidHist e ↦ (p.pref, p.hist)) := by
    intro p q h
    exact ValidHist.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact hinj.countable

private lemma finite_validHist_pref {F : Type u} {E : Type v} [Field F] [AddCommGroup E]
    [Module F E] (e : Module.Basis ℕ F E) (x : BlockPrefix e) :
    Set.Finite {p : ValidHist e | p.pref = x} := by
  classical
  let φ : {p : ValidHist e | p.pref = x} → (Fin x.length → Option (Fin x.length)) :=
    fun p i ↦
      have hi : i.1 < p.1.hist.length := by rw [p.1.len_eq, p.2]; exact i.isLt
      match h : p.1.hist[i.1]'hi with
      | none => none
      | some m => some ⟨m, Nat.lt_of_le_of_lt (p.1.delay_le i.1 hi m h) i.isLt⟩
  have hinj : Function.Injective φ := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
    refine Subtype.ext (ValidHist.ext (hp.trans hq.symm) ?_)
    refine List.ext_getElem (by rw [p.len_eq, q.len_eq, hp, hq]) fun i hip hiq ↦ ?_
    have hix : i < x.length := by rw [← hp, ← p.len_eq]; exact hip
    have hφ := congrFun heq ⟨i, hix⟩
    have h1 : ∀ (a : ValidHist e) (ha : a.pref = x) (hi : i < a.hist.length),
        (φ ⟨a, ha⟩ ⟨i, hix⟩).map Fin.val = a.hist[i]'hi := fun a ha hi ↦ by
      dsimp only [φ]
      generalize_proofs hi'
      split <;> rename_i hmatch
      · exact hmatch.symm
      · exact hmatch.symm
    have hEq1 := h1 p hp hip
    have hEq2 := h1 q hq hiq
    rw [← hEq1, ← hEq2, hφ]
  have : Finite {p : ValidHist e | p.pref = x} := Finite.of_injective φ hinj
  exact Set.toFinite _

private def decoded (h : List (Option ℕ)) : List ℕ := h.filterMap id

private lemma decoded_append_none (h : List (Option ℕ)) :
    decoded (h ++ [none]) = decoded h := by
  rw [decoded, List.filterMap_append]
  exact List.append_nil _

private lemma decoded_append_some (h : List (Option ℕ)) (m : ℕ) :
    decoded (h ++ [some m]) = decoded h ++ [m] := by
  rw [decoded, List.filterMap_append]
  rfl

private lemma length_decoded_le (h : List (Option ℕ)) : (decoded h).length ≤ h.length := by
  induction h with
  | nil => simp [decoded]
  | cons o t ih =>
    cases o with
    | none =>
      change (List.filterMap id t).length ≤ t.length + 1
      exact Nat.le_succ_of_le ih
    | some m =>
      change (m :: List.filterMap id t).length ≤ t.length + 1
      exact Nat.succ_le_succ ih

private def Compat {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (p : ValidHist e) : Prop :=
  ∃ α : ℕ → ℕ, (∀ i : Fin (decoded p.hist).length, α i.1 = (decoded p.hist)[i.1]) ∧
    p.pref.IsPrefixOf (f α)

private lemma eq_of_compat_seq {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} {f : (ℕ → ℕ) → BlockSeq e} (hf : Continuous f)
    {Y : BlockSeq e} {α : ℕ → ℕ} (p : ℕ → ValidHist e)
    (hpref : ∀ k : ℕ, (p k).pref = Y.take k)
    (hcompat : ∀ k : ℕ, Compat f (p k))
    (hagree : ∀ k : ℕ, ∀ i : Fin (decoded (p k).hist).length,
      α i.1 = (decoded (p k).hist)[i.1])
    (hunb : ∀ N : ℕ, ∃ k : ℕ, N ≤ (decoded (p k).hist).length) :
    Y = f α := by
  refine DFunLike.ext _ _ fun m ↦ ?_
  let U : Set (BlockSeq e) := {Z : BlockSeq e | Z m = f α m}
  have hUopen : IsOpen U := (BlockSeq.isClopen_setOf_apply_eq m (f α m)).isOpen
  have hpre : f ⁻¹' U ∈ nhds α := (hUopen.preimage hf).mem_nhds rfl
  obtain ⟨V, hVU, hVopen, hαV⟩ := mem_nhds_iff.mp hpre
  obtain ⟨I, u, hu_mem, hIsub⟩ := isOpen_pi_iff.mp hVopen α hαV
  let k₀ : ℕ := I.sup id + 1
  obtain ⟨k, hk⟩ := hunb (max k₀ (m + 1))
  have hk₀ : k₀ ≤ (decoded (p k).hist).length := (le_max_left _ _).trans hk
  have hm_dec : m + 1 ≤ (decoded (p k).hist).length := (le_max_right _ _).trans hk
  have hm_len : m < k := by
    have hle := length_decoded_le (p k).hist
    rw [(p k).len_eq, hpref k, BlockSeq.length_take] at hle
    omega
  obtain ⟨β, hβ_dec, hβ_pref⟩ := hcompat k
  have hβ_in : β ∈ (I : Set ℕ).pi u := fun i hi ↦ by
    have hi_lt : i < k₀ := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hi_dec : i < (decoded (p k).hist).length := hi_lt.trans_le hk₀
    have hβi : β i = α i := by
      rw [hβ_dec ⟨i, hi_dec⟩, hagree k ⟨i, hi_dec⟩]
    rw [hβi]
    exact (hu_mem i hi).2
  have hfβ_eq : f β m = f α m := hVU (hIsub hβ_in)
  have hY_eq : f β m = Y m := by
    have hm_pref : m < (p k).pref.length := by
      rw [hpref k, BlockSeq.length_take]; exact hm_len
    have hget := hβ_pref.eq_get ⟨m, hm_pref⟩
    have hp_get : (p k).pref.toList[m]'(by
        rw [← BlockPrefix.length_def]; exact hm_pref) = Y m := by
      simp only [hpref k, BlockSeq.toList_take, List.getElem_ofFn]
    exact hget.trans hp_get
  exact hY_eq.symm.trans hfβ_eq

/-! ### 2. Ordinal stage recursion and two-level fixed point -/

private def ordStage {α : Type v} (G : Set α → Set α) (a : Ordinal.{v}) : Set α :=
  ⋃ b : Set.Iio a, G (ordStage G b.1)
termination_by a
decreasing_by exact b.2

private lemma ordStage_mono {α : Type v} (G : Set α → Set α) {a b : Ordinal.{v}} (hab : a ≤ b) :
    ordStage G a ⊆ ordStage G b := by
  rw [ordStage, ordStage]
  intro x hx
  rw [Set.mem_iUnion] at hx ⊢
  obtain ⟨⟨c, hc⟩, hxc⟩ := hx
  exact ⟨⟨c, hc.trans_le hab⟩, hxc⟩

private lemma ordStage_zero {α : Type v} (G : Set α → Set α) : ordStage G 0 = ∅ := by
  rw [ordStage]
  ext x
  simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
  intro b
  exact False.elim (not_lt_of_ge (zero_le (α := Ordinal.{v})) b.2)

private lemma ordStage_add_one {α : Type v} {G : Set α → Set α} (hG : Monotone G)
    (a : Ordinal.{v}) : ordStage G (a + 1) = G (ordStage G a) := by
  apply Set.Subset.antisymm
  · rw [ordStage]
    refine Set.iUnion_subset fun b ↦ hG (ordStage_mono G ?_)
    have hb : b.1 < Order.succ a := by rw [Order.succ_eq_add_one]; exact b.2
    exact Order.lt_succ_iff.mp hb
  · nth_rw 2 [ordStage]
    exact Set.subset_iUnion (fun b : Set.Iio (a + 1) ↦ G (ordStage G b.1))
      ⟨a, Order.succ_eq_add_one a ▸ Order.lt_succ a⟩

private lemma ordStage_limit {α : Type v} {G : Set α → Set α} (hG : Monotone G)
    {a : Ordinal.{v}} (ha : Order.IsSuccLimit a) :
    ordStage G a = ⋃ b : Set.Iio a, ordStage G b.1 := by
  apply Set.Subset.antisymm
  · nth_rw 1 [ordStage]
    refine Set.iUnion_subset fun b ↦ ?_
    have hb1 : b.1 + 1 < a := Order.succ_eq_add_one b.1 ▸ ha.succ_lt b.2
    rw [← ordStage_add_one hG b.1]
    exact Set.subset_iUnion (fun c : Set.Iio a ↦ ordStage G c.1) ⟨b.1 + 1, hb1⟩
  · exact Set.iUnion_subset fun b ↦ ordStage_mono G b.2.le

private noncomputable def omega1 : Ordinal.{v} := (Cardinal.aleph 1 : Cardinal.{v}).ord

private lemma exists_ordStage_eq_succ {α : Type v} [Countable α] (G : Set α → Set α) :
    ∃ a < omega1.{v}, ordStage G a = ordStage G (a + 1) := by
  classical
  by_contra hne
  push Not at hne
  have hdiff : ∀ a : Set.Iio omega1.{v},
      ∃ x : α, x ∈ ordStage G (a.1 + 1) ∧ x ∉ ordStage G a.1 := fun a ↦ by
    have hsub : ordStage G a.1 ⊆ ordStage G (a.1 + 1) :=
      ordStage_mono G (Order.succ_eq_add_one a.1 ▸ Order.le_succ a.1)
    by_contra hno
    push Not at hno
    exact hne a.1 a.2 (Set.Subset.antisymm hsub hno)
  let y : Set.Iio omega1.{v} → α := fun a ↦ (hdiff a).choose
  have hy_inj : Function.Injective y := by
    intro a b hab
    by_contra hnab
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hnab) with hlt | hlt
    · have hle : a.1 + 1 ≤ b.1 := Order.succ_eq_add_one a.1 ▸ Order.succ_le_iff.mpr hlt
      have hin : y a ∈ ordStage G b.1 :=
        ordStage_mono G hle (hdiff a).choose_spec.1
      rw [hab] at hin
      exact (hdiff b).choose_spec.2 hin
    · have hle : b.1 + 1 ≤ a.1 := Order.succ_eq_add_one b.1 ▸ Order.succ_le_iff.mpr hlt
      have hin : y b ∈ ordStage G a.1 :=
        ordStage_mono G hle (hdiff b).choose_spec.1
      rw [← hab] at hin
      exact (hdiff a).choose_spec.2 hin
  have hcard :
      Cardinal.lift.{v, v + 1} (Cardinal.mk (Set.Iio omega1.{v})) ≤
        Cardinal.lift.{v + 1, v} (Cardinal.mk α) :=
    Cardinal.lift_mk_le_lift_mk_of_injective hy_inj
  have hmk :
      Cardinal.mk (Set.Iio omega1.{v}) =
        Cardinal.lift.{v + 1} (Cardinal.aleph 1 : Cardinal.{v}) := by
    rw [Ordinal.cardinalMk_Iio, omega1, Cardinal.card_ord]
  rw [hmk, Cardinal.lift_lift, Cardinal.lift_le] at hcard
  have hlt : (Cardinal.mk α : Cardinal.{v}) < Cardinal.aleph 1 :=
    Cardinal.lt_aleph_one_iff.mpr Cardinal.mk_le_aleph0
  exact hlt.not_ge hcard

private lemma ordStage_eq_of_eq_add_one {α : Type v} {G : Set α → Set α} (hG : Monotone G)
    {a : Ordinal.{v}} (ha : ordStage G a = ordStage G (a + 1)) :
    ∀ b : Ordinal.{v}, a ≤ b → ordStage G b = ordStage G a := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro hab
    apply Set.Subset.antisymm _ (ordStage_mono G hab)
    nth_rw 1 [ordStage]
    refine Set.iUnion_subset fun c ↦ ?_
    by_cases hca : c.1 < a
    · calc
        G (ordStage G c.1) ⊆ G (ordStage G a) := hG (ordStage_mono G hca.le)
        _ = ordStage G (a + 1) := (ordStage_add_one hG a).symm
        _ = ordStage G a := ha.symm
    · have hac : a ≤ c.1 := not_lt.mp hca
      rw [ih c.1 c.2 hac, ← ordStage_add_one hG a, ← ha]

private lemma ordStage_omega1_fixed {α : Type v} {G : Set α → Set α} (hG : Monotone G)
    [Countable α] : G (ordStage G omega1.{v}) = ordStage G omega1.{v} := by
  obtain ⟨a, ha, heq⟩ := exists_ordStage_eq_succ G
  rw [ordStage_eq_of_eq_add_one hG heq omega1.{v} ha.le, ← ordStage_add_one hG a, ← heq]

private def Ψ {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E)
    (S T : Set (ValidHist e)) : Set (ValidHist e) :=
  {p : ValidHist e | Compat f p ∧
    ∀ Z : BlockSeq e, Z.span ∈ ℱ →
      ∃ v ∈ Z.span, ∃ hlt : p.pref.ltVec v,
        (∃ (m : ℕ) (hm : m ≤ p.pref.length), p.snocSome v hlt m hm ∉ S) ∨
          p.snocNone v hlt ∈ T}

private lemma Ψ_mono_right {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E)
    (S : Set (ValidHist e)) : Monotone (Ψ f ℱ S) := by
  intro T₁ T₂ hT p ⟨hcompat, hp⟩
  refine ⟨hcompat, fun Z hZ ↦ ?_⟩
  obtain ⟨v, hv, hlt, hsome | hnone⟩ := hp Z hZ
  · exact ⟨v, hv, hlt, Or.inl hsome⟩
  · exact ⟨v, hv, hlt, Or.inr (hT hnone)⟩

private lemma Ψ_anti_left {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E)
    {S₁ S₂ T : Set (ValidHist e)} (hS : S₁ ⊆ S₂) : Ψ f ℱ S₂ T ⊆ Ψ f ℱ S₁ T := by
  intro p ⟨hcompat, hp⟩
  refine ⟨hcompat, fun Z hZ ↦ ?_⟩
  obtain ⟨v, hv, hlt, ⟨m, hm, hnot⟩ | hnone⟩ := hp Z hZ
  · exact ⟨v, hv, hlt, Or.inl ⟨m, hm, fun hm1 ↦ hnot (hS hm1)⟩⟩
  · exact ⟨v, hv, hlt, Or.inr hnone⟩

private def R_stage {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E)
    (S : Set (ValidHist e)) (ξ : Ordinal.{v}) : Set (ValidHist e) :=
  ordStage (Ψ f ℱ S) ξ

private noncomputable def R {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E)
    (S : Set (ValidHist e)) : Set (ValidHist e) :=
  R_stage f ℱ S omega1.{v}

private lemma R_fixed {F : Type u} {E : Type v} [Field F] [Countable F] [AddCommGroup E]
    [Module F E] {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E)
    (S : Set (ValidHist e)) : Ψ f ℱ S (R f ℱ S) = R f ℱ S := by
  have : Countable (ValidHist e) := countable_validHist e
  exact ordStage_omega1_fixed (Ψ_mono_right f ℱ S)

private lemma R_stage_anti {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E)
    {S₁ S₂ : Set (ValidHist e)} (hS : S₁ ⊆ S₂) (ξ : Ordinal.{v}) :
    R_stage f ℱ S₂ ξ ⊆ R_stage f ℱ S₁ ξ := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro p hp
    rw [R_stage, ordStage] at hp ⊢
    rw [Set.mem_iUnion] at hp ⊢
    obtain ⟨⟨ζ, hζ⟩, hpζ⟩ := hp
    refine ⟨⟨ζ, hζ⟩, ?_⟩
    exact Ψ_anti_left f ℱ hS (Ψ_mono_right f ℱ S₂ (ih ζ hζ) hpζ)

private lemma R_anti {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E)
    {S₁ S₂ : Set (ValidHist e)} (hS : S₁ ⊆ S₂) : R f ℱ S₂ ⊆ R f ℱ S₁ :=
  R_stage_anti f ℱ hS omega1.{v}

private noncomputable def Φ {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E)
    (S : Set (ValidHist e)) : Set (ValidHist e) :=
  S ∪ (R f ℱ S)ᶜ

private lemma Φ_mono {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E) :
    Monotone (Φ f ℱ) := by
  intro S₁ S₂ hS
  exact Set.union_subset_union hS (Set.compl_subset_compl.mpr (R_anti f ℱ hS))

private noncomputable def S_stage {F : Type u} {E : Type v} [Field F] [AddCommGroup E]
    [Module F E] {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E)
    (α : Ordinal.{v}) : Set (ValidHist e) :=
  ordStage (Φ f ℱ) α

private noncomputable def S_star {F : Type u} {E : Type v} [Field F] [AddCommGroup E]
    [Module F E] {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E) :
    Set (ValidHist e) :=
  S_stage f ℱ omega1.{v}

private lemma S_star_fixed {F : Type u} {E : Type v} [Field F] [Countable F] [AddCommGroup E]
    [Module F E] {e : Module.Basis ℕ F E} (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E) :
    Φ f ℱ (S_star f ℱ) = S_star f ℱ := by
  have : Countable (ValidHist e) := countable_validHist e
  exact ordStage_omega1_fixed (Φ_mono f ℱ)

private lemma S_star_compl_subset_R {F : Type u} {E : Type v} [Field F] [Countable F]
    [AddCommGroup E] [Module F E] {e : Module.Basis ℕ F E}
    (f : (ℕ → ℕ) → BlockSeq e) (ℱ : Filter E) :
    (S_star f ℱ)ᶜ ⊆ R f ℱ (S_star f ℱ) := by
  intro p hp
  by_contra hpR
  have hmem : p ∈ Φ f ℱ (S_star f ℱ) := Or.inr hpR
  rw [S_star_fixed f ℱ] at hmem
  exact hp hmem

/-! ### 3. Case 1: Player I strategy out of `𝔸` in `F[X]` -/

private lemma basisSeq_span_mem {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} {ℱ : Filter E} (hℱ : IsBlockFilter e ℱ) :
    (BlockSeq.basisSeq e).span ∈ ℱ :=
  Filter.mem_of_superset (hℱ.isCoordBlockFilter.tailAfter_basisSeq_span_mem 0)
    ((BlockSeq.basisSeq e).tailAfter_le 0)

private noncomputable def rankS {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} {f : (ℕ → ℕ) → BlockSeq e} {ℱ : Filter E}
    (p : {q : ValidHist e // q ∈ S_star f ℱ}) : Ordinal.{v} :=
  WellFoundedLT.min {ξ : Ordinal.{v} | p.1 ∈ S_stage f ℱ ξ} ⟨omega1.{v}, p.2⟩

private noncomputable def rankR {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} {f : (ℕ → ℕ) → BlockSeq e} {ℱ : Filter E}
    (p : {q : ValidHist e // q ∈ R f ℱ (S_star f ℱ)}) : Ordinal.{v} :=
  WellFoundedLT.min {ξ : Ordinal.{v} | p.1 ∈ R_stage f ℱ (S_star f ℱ) ξ} ⟨omega1.{v}, p.2⟩

private lemma case1_asymp_out_of {F : Type u} {E : Type v} [Field F] [Countable F]
    [AddCommGroup E] [Module F E] {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsPBlockFilter e ℱ) {X₀ : BlockSeq e} (hX₀ : X₀.span ∈ ℱ)
    {𝔸 : Set (BlockSeq e)} {f : (ℕ → ℕ) → BlockSeq e} (hrange : Set.range f = 𝔸)
    (hempty : ValidHist.empty e ∈ S_star f ℱ) :
    ∃ X : BlockSeq e, X ≤ X₀ ∧ X.span ∈ ℱ ∧ HasAsympStratOutOf X 𝔸 := by
  classical
  have : Countable (ValidHist e) := countable_validHist e
  have : Inhabited (ValidHist e) := ⟨ValidHist.empty e⟩
  have hstep : ∀ p : {p : ValidHist e // p ∈ S_star f ℱ}, Compat f p.1 →
      ∃ Z : BlockSeq e, Z.span ∈ ℱ ∧
        ∀ v ∈ Z.span, ∀ hlt : p.1.pref.ltVec v,
          (∀ (m : ℕ) (hm : m ≤ p.1.pref.length),
            ∃ q : {q : ValidHist e // q ∈ S_star f ℱ},
              q.1 = p.1.snocSome v hlt m hm ∧ rankS q < rankS p) ∧
          (∃ q : {q : ValidHist e // q ∈ S_star f ℱ},
            q.1 = p.1.snocNone v hlt ∧ rankS q ≤ rankS p) := by
    intro p hcompat
    have hξ₀_mem : p.1 ∈ S_stage f ℱ (rankS p) :=
      wellFounded_lt.min_mem {ξ | p.1 ∈ S_stage f ℱ ξ} ⟨omega1.{v}, p.2⟩
    have hξ₀_le : rankS p ≤ omega1.{v} :=
      WellFoundedLT.min_le
        (show omega1.{v} ∈ {ξ : Ordinal.{v} | p.1 ∈ S_stage f ℱ ξ} from p.2)
    have hξ₀_ne : rankS p ≠ 0 := fun h0 ↦ by
      change p.1 ∈ ordStage (Φ f ℱ) (rankS p) at hξ₀_mem
      rw [h0, ordStage_zero] at hξ₀_mem
      exact hξ₀_mem
    have hξ₀_not_lim : ¬ Order.IsSuccLimit (rankS p) := fun hlim ↦ by
      change p.1 ∈ ordStage (Φ f ℱ) (rankS p) at hξ₀_mem
      rw [ordStage_limit (Φ_mono f ℱ) hlim, Set.mem_iUnion] at hξ₀_mem
      obtain ⟨⟨b, hb⟩, hpb⟩ := hξ₀_mem
      exact wellFounded_lt.not_lt_min {ξ | p.1 ∈ S_stage f ℱ ξ} hpb hb
    obtain ⟨β, hβ⟩ : ∃ β : Ordinal.{v}, β + 1 = rankS p := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit (rankS p) with h0 | hsucc | hlim
      · exact absurd h0 hξ₀_ne
      · obtain ⟨β, hβ⟩ := hsucc
        exact ⟨β, Order.succ_eq_add_one β ▸ hβ⟩
      · exact absurd hlim hξ₀_not_lim
    have hβ_lt : β < rankS p := hβ ▸ Order.succ_eq_add_one β ▸ Order.lt_succ β
    have hnot_β : p.1 ∉ S_stage f ℱ β := fun hmem ↦
      wellFounded_lt.not_lt_min {ξ | p.1 ∈ S_stage f ℱ ξ} hmem hβ_lt
    have hin_Φ : p.1 ∈ Φ f ℱ (S_stage f ℱ β) := by
      change p.1 ∈ ordStage (Φ f ℱ) (rankS p) at hξ₀_mem
      rwa [← hβ, ordStage_add_one (Φ_mono f ℱ) β] at hξ₀_mem
    have hnot_R : p.1 ∉ R f ℱ (S_stage f ℱ β) := by
      rcases hin_Φ with hS | hR
      · exact absurd hS hnot_β
      · exact hR
    rw [← R_fixed f ℱ (S_stage f ℱ β)] at hnot_R
    have hno : ¬ ∀ Z : BlockSeq e, Z.span ∈ ℱ →
        ∃ v ∈ Z.span, ∃ hlt : p.1.pref.ltVec v,
          (∃ (m : ℕ) (hm : m ≤ p.1.pref.length),
            p.1.snocSome v hlt m hm ∉ S_stage f ℱ β) ∨
            p.1.snocNone v hlt ∈ R f ℱ (S_stage f ℱ β) :=
      fun h ↦ hnot_R ⟨hcompat, h⟩
    push Not at hno
    obtain ⟨Z, hZF, hZ⟩ := hno
    refine ⟨Z, hZF, fun v hv hlt ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
    · have hmβ : p.1.snocSome v hlt m hm ∈ S_stage f ℱ β := (hZ v hv hlt).1 m hm
      have hsub : S_stage f ℱ β ⊆ S_star f ℱ :=
        ordStage_mono (Φ f ℱ) (hβ_lt.le.trans hξ₀_le)
      refine ⟨⟨p.1.snocSome v hlt m hm, hsub hmβ⟩, rfl, ?_⟩
      exact (WellFoundedLT.min_le
        (show β ∈ {ξ : Ordinal.{v} | p.1.snocSome v hlt m hm ∈ S_stage f ℱ ξ}
          from hmβ)).trans_lt hβ_lt
    · have hnone_not : p.1.snocNone v hlt ∉ R f ℱ (S_stage f ℱ β) := (hZ v hv hlt).2
      have hnone_succ : p.1.snocNone v hlt ∈ S_stage f ℱ (β + 1) := by
        change p.1.snocNone v hlt ∈ ordStage (Φ f ℱ) (β + 1)
        rw [ordStage_add_one (Φ_mono f ℱ) β]
        exact Or.inr hnone_not
      have hsub : S_stage f ℱ (β + 1) ⊆ S_star f ℱ :=
        ordStage_mono (Φ f ℱ) (hβ ▸ hξ₀_le)
      refine ⟨⟨p.1.snocNone v hlt, hsub hnone_succ⟩, rfl, ?_⟩
      rw [← hβ]
      exact WellFoundedLT.min_le
        (show β + 1 ∈ {ξ : Ordinal.{v} | p.1.snocNone v hlt ∈ S_stage f ℱ ξ}
          from hnone_succ)
  let Zfam : ValidHist e → BlockSeq e := fun p ↦
    if hp : p ∈ S_star f ℱ ∧ Compat f p then (hstep ⟨p, hp.1⟩ hp.2).choose
    else BlockSeq.basisSeq e
  have hZfam_mem : ∀ p : ValidHist e, (Zfam p).span ∈ ℱ := fun p ↦ by
    dsimp only [Zfam]
    split_ifs with hp
    · exact (hstep ⟨p, hp.1⟩ hp.2).choose_spec.1
    · exact basisSeq_span_mem hℱ.1
  let : Encodable (ValidHist e) := Encodable.ofCountable (ValidHist e)
  let enum : ℕ → ValidHist e := fun n ↦ (Encodable.decode n).getD (ValidHist.empty e)
  have henum_surj : Function.Surjective enum :=
    Encodable.surjective_decode_getD (ValidHist e) (ValidHist.empty e)
  obtain ⟨X₁, hX₁F, hX₁star⟩ := hℱ.2 (Zfam ∘ enum) fun n ↦ hZfam_mem (enum n)
  obtain ⟨X, hXX₀, hXX₁, hXF⟩ := hℱ.1.exists_le_inter hX₀ hX₁F
  have hXstar : ∀ p : ValidHist e, X.leStar (Zfam p) := fun p ↦ by
    obtain ⟨n, rfl⟩ := henum_surj p
    exact (BlockSeq.leStar_of_le hXX₁).trans (hX₁star n)
  let N : ValidHist e → ℕ := fun p ↦ (hXstar p).choose
  have hN_spec : ∀ p : ValidHist e, X.tailAfter (N p) ≤ Zfam p := fun p ↦
    (hXstar p).choose_spec
  let σ : BlockPrefix e → ℕ := fun x ↦
    ((finite_validHist_pref e x).toFinset.filter (fun p ↦ p ∈ S_star f ℱ ∧ Compat f p)).sup N
  refine ⟨X, hXX₀, hXF, σ, fun Y hYout hYmem ↦ ?_⟩
  rw [← hrange] at hYmem
  obtain ⟨α, hαY⟩ := hYmem
  have h_next : ∀ (k : ℕ) (p : {q : ValidHist e // q ∈ S_star f ℱ}),
      p.1.pref = Y.take k →
      (∀ i : Fin (decoded p.1.hist).length, α i.1 = (decoded p.1.hist)[i.1]) →
      ∃ q : {q : ValidHist e // q ∈ S_star f ℱ},
        q.1.pref = Y.take (k + 1) ∧
        (∀ i : Fin (decoded q.1.hist).length, α i.1 = (decoded q.1.hist)[i.1]) ∧
        (α (decoded p.1.hist).length ≤ k →
          rankS q < rankS p ∧ (decoded q.1.hist).length = (decoded p.1.hist).length + 1) ∧
        (k < α (decoded p.1.hist).length →
          rankS q ≤ rankS p ∧ decoded q.1.hist = decoded p.1.hist) := by
    intro k p hpref hagree
    have hcompat : Compat f p.1 := ⟨α, hagree, by
      rw [hαY, hpref]
      exact Y.take_isPrefixOf k⟩
    have hp_finset :
        p.1 ∈ (finite_validHist_pref e (Y.take k)).toFinset.filter
          (fun q ↦ q ∈ S_star f ℱ ∧ Compat f q) := by
      simp [hpref, p.2, hcompat]
    have hNle : N p.1 ≤ σ (Y.take k) := Finset.le_sup (f := N) hp_finset
    have hYk_mem : Y k ∈ (Zfam p.1).span := by
      refine hN_spec p.1 ((X.mem_span_tailAfter_iff (N p.1)).mpr ⟨?_, fun a ha ↦ ?_⟩)
      · exact BlockSeq.le_iff_forall_mem_span.mp hYout.1 k
      · exact hNle.trans_lt (hYout.2 k a ha)
    have hZeq : Zfam p.1 = (hstep p hcompat).choose := by
      simp [Zfam, p.2, hcompat]
    rw [hZeq] at hYk_mem
    have hlt : p.1.pref.ltVec (Y k) := by
      rw [hpref]
      exact BlockPrefix.ltVec_of_take_succ Y k
    have hlen_p : p.1.pref.length = k := by rw [hpref, BlockSeq.length_take]
    by_cases hdelay : α (decoded p.1.hist).length ≤ k
    · have hm_le : α (decoded p.1.hist).length ≤ p.1.pref.length := hlen_p ▸ hdelay
      obtain ⟨q, hq_eq, hq_rk⟩ :=
        ((hstep p hcompat).choose_spec.2 (Y k) hYk_mem hlt).1 (α (decoded p.1.hist).length) hm_le
      have hq_pref : q.1.pref = Y.take (k + 1) := by
        rw [hq_eq]
        change p.1.pref.snoc (Y k) hlt = Y.take (k + 1)
        apply BlockPrefix.ext
        rw [BlockPrefix.toList_snoc, hpref, BlockPrefix.take_succ_eq_snoc,
          BlockPrefix.toList_snoc]
      have hq_hist : decoded q.1.hist = decoded p.1.hist ++ [α (decoded p.1.hist).length] := by
        rw [hq_eq]
        change decoded (p.1.hist ++ [some (α (decoded p.1.hist).length)]) = _
        exact decoded_append_some p.1.hist _
      have hq_agree : ∀ i : Fin (decoded q.1.hist).length, α i.1 = (decoded q.1.hist)[i.1] := by
        intro ⟨i, hi_q⟩
        rw [hq_hist, List.length_append, List.length_singleton] at hi_q
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_q) with hi | rfl
        · have helem : (decoded q.1.hist)[i] = (decoded p.1.hist)[i] := by
            simp only [hq_hist, List.getElem_append_left hi]
          rw [helem]
          exact hagree ⟨i, hi⟩
        · have helem : (decoded q.1.hist)[(decoded p.1.hist).length] =
              α (decoded p.1.hist).length := by
            simp only [hq_hist, List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_singleton]
          rw [helem]
      refine ⟨q, hq_pref, hq_agree, fun _ ↦ ⟨hq_rk, ?_⟩, fun hk_lt ↦ absurd hdelay hk_lt.not_ge⟩
      rw [hq_hist, List.length_append, List.length_singleton]
    · have hk_lt : k < α (decoded p.1.hist).length := lt_of_not_ge hdelay
      obtain ⟨q, hq_eq, hq_rk⟩ :=
        ((hstep p hcompat).choose_spec.2 (Y k) hYk_mem hlt).2
      have hq_pref : q.1.pref = Y.take (k + 1) := by
        rw [hq_eq]
        change p.1.pref.snoc (Y k) hlt = Y.take (k + 1)
        apply BlockPrefix.ext
        rw [BlockPrefix.toList_snoc, hpref, BlockPrefix.take_succ_eq_snoc,
          BlockPrefix.toList_snoc]
      have hq_hist : decoded q.1.hist = decoded p.1.hist := by
        rw [hq_eq]
        change decoded (p.1.hist ++ [none]) = decoded p.1.hist
        exact decoded_append_none p.1.hist
      have hq_agree : ∀ i : Fin (decoded q.1.hist).length, α i.1 = (decoded q.1.hist)[i.1] := by
        intro i
        have hi : i.1 < (decoded p.1.hist).length := hq_hist ▸ i.isLt
        have helem : (decoded q.1.hist)[i.1] = (decoded p.1.hist)[i.1] := by
          simp only [hq_hist]
        rw [helem]
        exact hagree ⟨i.1, hi⟩
      refine ⟨q, hq_pref, hq_agree, fun hle ↦ absurd hle hk_lt.not_ge, fun _ ↦ ⟨hq_rk, hq_hist⟩⟩
  let State := {q : ValidHist e // q ∈ S_star f ℱ}
  let Good (k : ℕ) (p : State) : Prop :=
    p.1.pref = Y.take k ∧
      ∀ i : Fin (decoded p.1.hist).length, α i.1 = (decoded p.1.hist)[i.1]
  let seq : ∀ k : ℕ, {p : State // Good k p} :=
    Nat.rec
      ⟨⟨ValidHist.empty e, hempty⟩, (Y.take_zero).symm, fun i ↦ Fin.elim0 i⟩
      (fun k prev ↦
        let hex := h_next k prev.1 prev.2.1 prev.2.2
        ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1⟩)
  have hrank_le : ∀ k : ℕ, rankS (seq (k + 1)).1 ≤ rankS (seq k).1 := fun k ↦ by
    let prev := seq k
    let hex := h_next k prev.1 prev.2.1 prev.2.2
    change rankS hex.choose ≤ rankS prev.1
    by_cases hdelay : α (decoded prev.1.1.hist).length ≤ k
    · exact (hex.choose_spec.2.2.1 hdelay).1.le
    · exact (hex.choose_spec.2.2.2 (lt_of_not_ge hdelay)).1
  let ranks : Set Ordinal.{v} := Set.range (fun k : ℕ ↦ rankS (seq k).1)
  have hne_ranks : ranks.Nonempty := ⟨rankS (seq 0).1, 0, rfl⟩
  let rmin : Ordinal.{v} := WellFoundedLT.min ranks hne_ranks
  have hrmin_mem : rmin ∈ ranks := wellFounded_lt.min_mem ranks hne_ranks
  obtain ⟨K, hK⟩ := hrmin_mem
  have hrank_const : ∀ k : ℕ, K ≤ k → rankS (seq k).1 = rmin := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simpa using hK
    | succ d ih =>
      have hle : rankS (seq (K + (d + 1))).1 ≤ rankS (seq (K + d)).1 := hrank_le (K + d)
      have hge : rmin ≤ rankS (seq (K + (d + 1))).1 :=
        WellFoundedLT.min_le (Set.mem_range_self (K + (d + 1)))
      rw [ih (Nat.le_add_right K d)] at hle
      exact le_antisymm hle hge
  have hdec_const : ∀ k : ℕ, K ≤ k →
      decoded (seq k).1.1.hist = decoded (seq K).1.1.hist := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rfl
    | succ d ih =>
      let n := K + d
      let prev := seq n
      let hex := h_next n prev.1 prev.2.1 prev.2.2
      have hnot_delay : ¬ α (decoded prev.1.1.hist).length ≤ n := by
        intro hdelay
        have hlt := (hex.choose_spec.2.2.1 hdelay).1
        have h1 : rankS (seq (n + 1)).1 = rmin := hrank_const (n + 1) (by omega)
        have h2 : rankS (seq n).1 = rmin := hrank_const n (by omega)
        change rankS hex.choose < rankS prev.1 at hlt
        change rankS hex.choose = rmin at h1
        rw [h1, h2] at hlt
        exact lt_irrefl rmin hlt
      have hstep_dec : decoded (seq (n + 1)).1.1.hist = decoded (seq n).1.1.hist :=
        (hex.choose_spec.2.2.2 (lt_of_not_ge hnot_delay)).2
      exact hstep_dec.trans (ih (Nat.le_add_right K d))
  let k_hit := max K (α (decoded (seq K).1.1.hist).length)
  have hk_ge : K ≤ k_hit := le_max_left _ _
  have hk_dec := hdec_const k_hit hk_ge
  let prev := seq k_hit
  let hex := h_next k_hit prev.1 prev.2.1 prev.2.2
  have hdelay : α (decoded prev.1.1.hist).length ≤ k_hit := by
    change α (decoded (seq k_hit).1.1.hist).length ≤ k_hit
    rw [hk_dec]
    exact le_max_right _ _
  have hlt := (hex.choose_spec.2.2.1 hdelay).1
  have h1 : rankS (seq (k_hit + 1)).1 = rmin := hrank_const (k_hit + 1) (by omega)
  have h2 : rankS (seq k_hit).1 = rmin := hrank_const k_hit hk_ge
  change rankS hex.choose < rankS prev.1 at hlt
  change rankS hex.choose = rmin at h1
  rw [h1, h2] at hlt
  exact lt_irrefl rmin hlt

/-! ### 4. Case 2: Unified Player II strategy construction in `G_P` -/

private lemma gowersStratII_from_step {F : Type u} {E : Type v} [Field F] [Countable F]
    [AddCommGroup E] [Module F E] {e : Module.Basis ℕ F E} {ℱ : Filter E}
    {𝔸 : Set (BlockSeq e)} {f : (ℕ → ℕ) → BlockSeq e} (hf : Continuous f)
    (hrange : Set.range f = 𝔸) (hempty_R : ValidHist.empty e ∈ R f ℱ (S_star f ℱ))
    {P : BlockSeq e → Prop}
    (hstep : ∀ (p : {q : ValidHist e // q ∈ R f ℱ (S_star f ℱ)}) (Z : BlockSeq e), P Z →
      ∃ (v : E) (q : {q : ValidHist e // q ∈ R f ℱ (S_star f ℱ)})
        (hlt : p.1.pref.ltVec v),
        v ∈ Z.span ∧
        q.1.pref = p.1.pref.snoc v hlt ∧
        ((∃ m : ℕ, q.1.hist = p.1.hist ++ [some m]) ∨
          (q.1.hist = p.1.hist ++ [none] ∧ rankR q < rankR p))) :
    ∃ α : List (BlockSeq e) → E,
      IsGowersStratII P α ∧ ∀ Y : BlockSeq e, IsGowersOutcomeII P α Y → Y ∈ 𝔸 := by
  classical
  let RState := {q : ValidHist e // q ∈ R f ℱ (S_star f ℱ)}
  let init : RState := ⟨ValidHist.empty e, hempty_R⟩
  let stepFun : RState → BlockSeq e → RState × E := fun p Z ↦
    if hZ : P Z then
      let h := hstep p Z hZ
      ⟨h.choose_spec.choose, h.choose⟩
    else ⟨p, 0⟩
  let runPair : List (BlockSeq e) → RState × E :=
    List.foldl (fun st Z ↦ stepFun st.1 Z) (init, 0)
  let strat : List (BlockSeq e) → E := fun L ↦ (runPair L).2
  have hrunPair_concat : ∀ (L : List (BlockSeq e)) (Z : BlockSeq e),
      runPair (L ++ [Z]) = stepFun (runPair L).1 Z := fun L Z ↦ by
    dsimp only [runPair]
    rw [List.foldl_concat]
  have h_inv : ∀ L : List (BlockSeq e), (∀ Z ∈ L, P Z) →
      (runPair L).1.1.pref.toList = List.ofFn (fun i : Fin L.length ↦ strat (L.take (i.1 + 1))) ∧
        ∀ i : Fin L.length, strat (L.take (i.1 + 1)) ∈ L[i.1].span := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _
      exact ⟨by simp [runPair, init, ValidHist.empty], fun i ↦ Fin.elim0 i⟩
    | append_singleton L Z ih =>
      intro hLZ
      have hL : ∀ W ∈ L, P W := fun W hW ↦ hLZ W (List.mem_append_left [Z] hW)
      have hPZ : P Z := hLZ Z (List.mem_append_right L (List.mem_singleton.mpr rfl))
      obtain ⟨ih_list, ih_mem⟩ := ih hL
      have hstepZ := hstep (runPair L).1 Z hPZ
      let v := hstepZ.choose
      let q := hstepZ.choose_spec.choose
      have hrun_eq : runPair (L ++ [Z]) = (q, v) := by
        rw [hrunPair_concat]
        simp only [stepFun, hPZ, ↓reduceDIte]
        rfl
      have hq_pref := hstepZ.choose_spec.choose_spec.choose_spec.2.1
      have hv_mem := hstepZ.choose_spec.choose_spec.choose_spec.1
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [hrun_eq, hq_pref, BlockPrefix.toList_snoc, ih_list]
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
        have hj_lt : j < L.length + 1 := by simpa using hj₁
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj_lt) with hj | rfl
        · have hj_of : j < (List.ofFn fun i : Fin L.length ↦ strat (L.take (i.1 + 1))).length := by
            simp [hj]
          rw [List.getElem_append_left hj_of, List.getElem_ofFn, List.getElem_ofFn]
          congr 1
          rw [List.take_append_of_le_length (Nat.succ_le_of_lt hj)]
        · have htake : (L ++ [Z]).take (L.length + 1) = L ++ [Z] :=
            List.take_of_length_le (by simp)
          rw [List.getElem_append_right (by simp), List.getElem_singleton, List.getElem_ofFn]
          rw [htake]
          change v = (runPair (L ++ [Z])).2
          rw [hrun_eq]
      · have hi_lt : i.1 < L.length + 1 := by simpa using i.isLt
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_lt) with hi | hi_eq
        · have htake : (L ++ [Z]).take (i.1 + 1) = L.take (i.1 + 1) :=
            List.take_append_of_le_length (Nat.succ_le_of_lt hi)
          have hget : (L ++ [Z])[i.1] = L[i.1] := List.getElem_append_left hi
          rw [htake, hget]
          exact ih_mem ⟨i.1, hi⟩
        · have htake : (L ++ [Z]).take (i.1 + 1) = L ++ [Z] :=
            List.take_of_length_le (by simp [hi_eq])
          have hget : (L ++ [Z])[i.1] = Z := by simp [hi_eq]
          rw [htake, hget]
          change (runPair (L ++ [Z])).2 ∈ Z.span
          rw [hrun_eq]
          exact hv_mem
  refine ⟨strat, fun L hL ↦ ?_, fun Y ⟨Zseq, hZ, hYeq⟩ ↦ ?_⟩
  · obtain ⟨hlist, hmem⟩ := h_inv L hL
    rw [← hlist]
    exact ⟨(runPair L).1.1.pref.isBlockList, hmem⟩
  · let L : ℕ → List (BlockSeq e) := fun k ↦ List.ofFn fun i : Fin k ↦ Zseq i.1
    let p : ℕ → RState := fun k ↦ (runPair (L k)).1
    have hL_good : ∀ k : ℕ, ∀ Z ∈ L k, P Z := fun k Z hZL ↦ by
      rw [List.mem_ofFn] at hZL
      obtain ⟨i, rfl⟩ := hZL
      exact hZ i.1
    have hL_succ : ∀ k : ℕ, L (k + 1) = L k ++ [Zseq k] := fun k ↦ by
      refine List.ext_getElem (by simp [L]) fun i hi₁ _ ↦ ?_
      have hik : i < k + 1 := by simpa [L] using hi₁
      rw [List.getElem_ofFn]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hik) with hi | rfl
      · rw [List.getElem_append_left (by simp [L, hi]), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp [L]), List.getElem_singleton]
    have hpref : ∀ k : ℕ, (p k).1.pref = Y.take k := fun k ↦ by
      apply BlockPrefix.ext
      rw [(h_inv (L k) (hL_good k)).1, BlockSeq.toList_take]
      refine List.ext_getElem (by simp [L]) fun i hi₁ _ ↦ ?_
      have hik : i < k := by simpa [L] using hi₁
      rw [List.getElem_ofFn, List.getElem_ofFn, hYeq i]
      congr 1
      refine List.ext_getElem (by simp [L, hik]) fun j hj₁ _ ↦ ?_
      have hji : j < i + 1 := by simpa [L, hik] using hj₁
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    have hcompat : ∀ k : ℕ, Compat f (p k).1 := fun k ↦ by
      have hpR : (p k).1 ∈ Ψ f ℱ (S_star f ℱ) (R f ℱ (S_star f ℱ)) := by
        rw [R_fixed f ℱ (S_star f ℱ)]
        exact (p k).2
      exact hpR.1
    have hhist_step : ∀ k : ℕ,
        (∃ m : ℕ, (p (k + 1)).1.hist = (p k).1.hist ++ [some m]) ∨
          ((p (k + 1)).1.hist = (p k).1.hist ++ [none] ∧ rankR (p (k + 1)) < rankR (p k)) :=
      fun k ↦ by
      have hp_eq : p (k + 1) = (stepFun (p k) (Zseq k)).1 := by
        dsimp only [p]
        rw [hL_succ k, hrunPair_concat]
      have hspec := hstep (p k) (Zseq k) (hZ k)
      have hchoose : (stepFun (p k) (Zseq k)).1 = hspec.choose_spec.choose := by
        simp only [stepFun, hZ k, ↓reduceDIte]
      rw [hp_eq, hchoose]
      exact hspec.choose_spec.choose_spec.choose_spec.2.2
    have hdec_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
        ∃ t : List ℕ, decoded (p k₂).1.hist = decoded (p k₁).1.hist ++ t := fun k₁ k₂ hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => exact ⟨[], by simp⟩
      | succ d ih =>
        obtain ⟨t, ht⟩ := ih (Nat.le_add_right k₁ d)
        rcases hhist_step (k₁ + d) with ⟨m, hm⟩ | ⟨hm, _⟩
        · refine ⟨t ++ [m], ?_⟩
          rw [← Nat.add_assoc, hm, decoded_append_some, ht, List.append_assoc]
        · refine ⟨t, ?_⟩
          rw [← Nat.add_assoc, hm, decoded_append_none, ht]
    have hunb : ∀ N : ℕ, ∃ k : ℕ, N ≤ (decoded (p k).1.hist).length := fun N ↦ by
      induction N with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ N ih =>
        obtain ⟨k₀, hk₀⟩ := ih
        by_contra hno
        push Not at hno
        have hlen_const : ∀ d : ℕ, (decoded (p (k₀ + d)).1.hist).length =
            (decoded (p k₀).1.hist).length := fun d ↦ by
          obtain ⟨t, ht⟩ := hdec_mono k₀ (k₀ + d) (Nat.le_add_right k₀ d)
          have h1 : (decoded (p (k₀ + d)).1.hist).length ≤ N := by
            have := hno (k₀ + d)
            omega
          have h2 : (decoded (p k₀).1.hist).length ≤ (decoded (p (k₀ + d)).1.hist).length := by
            rw [ht, List.length_append]
            exact Nat.le_add_right _ _
          omega
        have hdrop : ∀ d : ℕ, rankR (p (k₀ + (d + 1))) < rankR (p (k₀ + d)) := fun d ↦ by
          rcases hhist_step (k₀ + d) with ⟨m, hm⟩ | ⟨_, hlt⟩
          · exfalso
            have heq1 := hlen_const (d + 1)
            have heq0 := hlen_const d
            rw [← Nat.add_assoc, hm, decoded_append_some, List.length_append,
              List.length_singleton, heq0] at heq1
            omega
          · exact Nat.add_assoc k₀ d 1 ▸ hlt
        obtain ⟨d₀, hd₀⟩ := wellFounded_lt.not_rel_apply_succ (fun d : ℕ ↦ rankR (p (k₀ + d)))
        exact hd₀ (hdrop d₀)
    let β : ℕ → ℕ := fun i ↦
      let k := (hunb (i + 1)).choose
      (decoded (p k).1.hist)[i]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
        (hunb (i + 1)).choose_spec)
    have hagree : ∀ k : ℕ, ∀ i : Fin (decoded (p k).1.hist).length,
        β i.1 = (decoded (p k).1.hist)[i.1] := fun k i ↦ by
      let k₁ := (hunb (i.1 + 1)).choose
      have hk₁ : i.1 < (decoded (p k₁).1.hist).length :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self i.1) (hunb (i.1 + 1)).choose_spec
      change (decoded (p k₁).1.hist)[i.1]'hk₁ = (decoded (p k).1.hist)[i.1]
      rcases le_total k₁ k with hle | hle
      · obtain ⟨t, ht⟩ := hdec_mono k₁ k hle
        simp only [ht, List.getElem_append_left hk₁]
      · obtain ⟨t, ht⟩ := hdec_mono k k₁ hle
        simp only [ht, List.getElem_append_left i.isLt]
    have hY_eq : Y = f β := eq_of_compat_seq hf (fun k ↦ (p k).1) hpref hcompat hagree hunb
    rw [hY_eq, ← hrange]
    exact Set.mem_range_self β

private lemma rankR_succ_spec {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} {f : (ℕ → ℕ) → BlockSeq e} {ℱ : Filter E}
    (p : {q : ValidHist e // q ∈ R f ℱ (S_star f ℱ)}) :
    ∃ ζ < omega1.{v},
      rankR p = ζ + 1 ∧
      p.1 ∈ Ψ f ℱ (S_star f ℱ) (R_stage f ℱ (S_star f ℱ) ζ) := by
  have hξ₀_mem : p.1 ∈ R_stage f ℱ (S_star f ℱ) (rankR p) :=
    wellFounded_lt.min_mem {ξ | p.1 ∈ R_stage f ℱ (S_star f ℱ) ξ} ⟨omega1.{v}, p.2⟩
  have hξ₀_le : rankR p ≤ omega1.{v} :=
    WellFoundedLT.min_le
      (show omega1.{v} ∈ {ξ : Ordinal.{v} | p.1 ∈ R_stage f ℱ (S_star f ℱ) ξ} from p.2)
  have hξ₀_ne : rankR p ≠ 0 := fun h0 ↦ by
    change p.1 ∈ ordStage (Ψ f ℱ (S_star f ℱ)) (rankR p) at hξ₀_mem
    rw [h0, ordStage_zero] at hξ₀_mem
    exact hξ₀_mem
  have hξ₀_not_lim : ¬ Order.IsSuccLimit (rankR p) := fun hlim ↦ by
    change p.1 ∈ ordStage (Ψ f ℱ (S_star f ℱ)) (rankR p) at hξ₀_mem
    rw [ordStage_limit (Ψ_mono_right f ℱ (S_star f ℱ)) hlim, Set.mem_iUnion] at hξ₀_mem
    obtain ⟨⟨b, hb⟩, hpb⟩ := hξ₀_mem
    exact wellFounded_lt.not_lt_min {ξ | p.1 ∈ R_stage f ℱ (S_star f ℱ) ξ} hpb hb
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Ordinal.{v}, ζ + 1 = rankR p := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit (rankR p) with h0 | hsucc | hlim
    · exact absurd h0 hξ₀_ne
    · obtain ⟨ζ, hζ⟩ := hsucc
      exact ⟨ζ, Order.succ_eq_add_one ζ ▸ hζ⟩
    · exact absurd hlim hξ₀_not_lim
  have hζ_lt : ζ < rankR p := hζ ▸ Order.succ_eq_add_one ζ ▸ Order.lt_succ ζ
  have hin : p.1 ∈ Ψ f ℱ (S_star f ℱ) (R_stage f ℱ (S_star f ℱ) ζ) := by
    change p.1 ∈ ordStage (Ψ f ℱ (S_star f ℱ)) (rankR p) at hξ₀_mem
    rwa [← hζ, ordStage_add_one (Ψ_mono_right f ℱ (S_star f ℱ)) ζ] at hξ₀_mem
  exact ⟨ζ, hζ_lt.trans_le hξ₀_le, hζ.symm, hin⟩

private lemma case2_plus_gowers {F : Type u} {E : Type v} [Field F] [Countable F]
    [AddCommGroup E] [Module F E] {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsPPlusBlockFilter e ℱ) {X₀ : BlockSeq e} (hX₀ : X₀.span ∈ ℱ)
    {𝔸 : Set (BlockSeq e)} {f : (ℕ → ℕ) → BlockSeq e} (hf : Continuous f)
    (hrange : Set.range f = 𝔸) (hempty : ValidHist.empty e ∉ S_star f ℱ) :
    ∃ X : BlockSeq e, X ≤ X₀ ∧ X.span ∈ ℱ ∧
      ∃ α : List (BlockSeq e) → E,
        IsGowersStratII (fun Z ↦ Z ≤ X) α ∧
        ∀ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ X) α Y → Y ∈ 𝔸 := by
  classical
  have : Countable (ValidHist e) := countable_validHist e
  have : Inhabited (ValidHist e) := ⟨ValidHist.empty e⟩
  have hempty_R : ValidHist.empty e ∈ R f ℱ (S_star f ℱ) :=
    S_star_compl_subset_R f ℱ hempty
  let ζOf : {q : ValidHist e // q ∈ R f ℱ (S_star f ℱ)} → Ordinal.{v} := fun p ↦
    (rankR_succ_spec p).choose
  have hζOf_lt : ∀ p, ζOf p < omega1.{v} := fun p ↦ (rankR_succ_spec p).choose_spec.1
  have hζOf_eq : ∀ p, rankR p = ζOf p + 1 := fun p ↦ (rankR_succ_spec p).choose_spec.2.1
  have hζOf_mem : ∀ p, p.1 ∈ Ψ f ℱ (S_star f ℱ) (R_stage f ℱ (S_star f ℱ) (ζOf p)) := fun p ↦
    (rankR_succ_spec p).choose_spec.2.2
  let D : ValidHist e → Set E := fun p ↦
    if hp : p ∈ R f ℱ (S_star f ℱ) then
      {v : E | v ≠ 0 ∧ ∃ hlt : p.pref.ltVec v,
        (∃ (m : ℕ) (hm : m ≤ p.pref.length), p.snocSome v hlt m hm ∉ S_star f ℱ) ∨
          p.snocNone v hlt ∈ R_stage f ℱ (S_star f ℱ) (ζOf ⟨p, hp⟩)}
    else ({0}ᶜ : Set E)
  have hD_sub : ∀ p : ValidHist e, D p ⊆ ({0}ᶜ : Set E) := fun p v hv ↦ by
    dsimp only [D] at hv
    split_ifs at hv with hp
    · exact hv.1
    · exact hv
  have hasymp_D : ∀ p : ValidHist e,
      ∃ X_p : BlockSeq e, X_p.span ∈ ℱ ∧ IsAsymptoticBelow X_p (D p) := fun p ↦ by
    obtain ⟨X_p, hX_pF, hdisj | hbelow⟩ :=
      (isFullBlockFilter_iff_asymptotic.mp hℱ.isFullBlockFilter).2 (D p) (hD_sub p)
    · exfalso
      dsimp only [D] at hdisj
      split_ifs at hdisj with hp
      · obtain ⟨v, hv_span, hlt, hv_cond⟩ := (hζOf_mem ⟨p, hp⟩).2 X_p hX_pF
        exact Set.disjoint_left.mp hdisj hv_span
          ⟨(X_p.mem_span_iff.mp hv_span).2, hlt, hv_cond⟩
      · exact Set.disjoint_left.mp hdisj (X_p.apply_mem_span 0) (X_p.ne_zero 0)
    · exact ⟨X_p, hX_pF, hbelow⟩
  let Xfam : ValidHist e → BlockSeq e := fun p ↦ (hasymp_D p).choose
  have hXfam_mem : ∀ p : ValidHist e, (Xfam p).span ∈ ℱ := fun p ↦
    (hasymp_D p).choose_spec.1
  have hXfam_below : ∀ p : ValidHist e, IsAsymptoticBelow (Xfam p) (D p) := fun p ↦
    (hasymp_D p).choose_spec.2
  let : Encodable (ValidHist e) := Encodable.ofCountable (ValidHist e)
  let enum : ℕ → ValidHist e := fun n ↦ (Encodable.decode n).getD (ValidHist.empty e)
  have henum_surj : Function.Surjective enum :=
    Encodable.surjective_decode_getD (ValidHist e) (ValidHist.empty e)
  obtain ⟨X₁, hX₁F, hX₁star⟩ := hℱ.isPBlockFilter.2 (Xfam ∘ enum) fun n ↦ hXfam_mem (enum n)
  obtain ⟨X, hXX₀, hXX₁, hXF⟩ := hℱ.isBlockFilter.exists_le_inter hX₀ hX₁F
  have hXstar : ∀ p : ValidHist e, X.leStar (Xfam p) := fun p ↦ by
    obtain ⟨n, rfl⟩ := henum_surj p
    exact (BlockSeq.leStar_of_le hXX₁).trans (hX₁star n)
  let N : ValidHist e → ℕ := fun p ↦ (hXstar p).choose
  have hN_spec : ∀ p : ValidHist e, X.tailAfter (N p) ≤ Xfam p := fun p ↦
    (hXstar p).choose_spec
  refine ⟨X, hXX₀, hXF, gowersStratII_from_step hf hrange hempty_R (fun p Z hZX ↦ ?_)⟩
  have hle : Z.tailAfter (N p.1) ≤ Xfam p.1 :=
    (BlockSeq.tailAfter_mono hZX (N p.1)).trans (hN_spec p.1)
  obtain ⟨v, hv_tail, hv_D⟩ :=
    (isAsymptoticBelow_iff_forall_le.mp (hXfam_below p.1)) (Z.tailAfter (N p.1)) hle
  have hv_Z : v ∈ Z.span := Z.tailAfter_le (N p.1) hv_tail
  dsimp only [D] at hv_D
  rw [dite_eq_left p.2] at hv_D
  obtain ⟨_, hlt, ⟨m, hm, hnotS⟩ | hnone⟩ := hv_D
  · refine ⟨v, ⟨p.1.snocSome v hlt m hm, S_star_compl_subset_R f ℱ hnotS⟩, hlt, hv_Z, rfl, ?_⟩
    exact Or.inl ⟨m, rfl⟩
  · have hmemR : p.1.snocNone v hlt ∈ R f ℱ (S_star f ℱ) :=
      ordStage_mono (Ψ f ℱ (S_star f ℱ)) (hζOf_lt p).le hnone
    have hlt_rk : rankR ⟨p.1.snocNone v hlt, hmemR⟩ < rankR p := by
      have hle_ζ : rankR ⟨p.1.snocNone v hlt, hmemR⟩ ≤ ζOf p :=
        WellFoundedLT.min_le
          (show ζOf p ∈ {ξ : Ordinal.{v} | p.1.snocNone v hlt ∈ R_stage f ℱ (S_star f ℱ) ξ}
            from hnone)
      rw [hζOf_eq p]
      exact hle_ζ.trans_lt (Order.succ_eq_add_one (ζOf p) ▸ Order.lt_succ (ζOf p))
    exact ⟨v, ⟨p.1.snocNone v hlt, hmemR⟩, hlt, hv_Z, rfl, Or.inr ⟨rfl, hlt_rk⟩⟩

private lemma case2_restr_gowers {F : Type u} {E : Type v} [Field F] [Countable F]
    [AddCommGroup E] [Module F E] {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (X₀ : BlockSeq e) {𝔸 : Set (BlockSeq e)} {f : (ℕ → ℕ) → BlockSeq e}
    (hf : Continuous f) (hrange : Set.range f = 𝔸)
    (hempty : ValidHist.empty e ∉ S_star f ℱ) :
    ∃ α : List (BlockSeq e) → E,
      IsGowersStratII (fun Z ↦ Z ≤ X₀ ∧ Z.span ∈ ℱ) α ∧
      ∀ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ X₀ ∧ Z.span ∈ ℱ) α Y → Y ∈ 𝔸 := by
  classical
  have hempty_R : ValidHist.empty e ∈ R f ℱ (S_star f ℱ) :=
    S_star_compl_subset_R f ℱ hempty
  refine gowersStratII_from_step hf hrange hempty_R fun p Z hZ ↦ ?_
  obtain ⟨ζ, hζ_lt, hrank_eq, hmem_Ψ⟩ := rankR_succ_spec p
  obtain ⟨v, hv_Z, hlt, ⟨m, hm, hnotS⟩ | hnone⟩ := hmem_Ψ.2 Z hZ.2
  · refine ⟨v, ⟨p.1.snocSome v hlt m hm, S_star_compl_subset_R f ℱ hnotS⟩, hlt, hv_Z, rfl, ?_⟩
    exact Or.inl ⟨m, rfl⟩
  · have hmemR : p.1.snocNone v hlt ∈ R f ℱ (S_star f ℱ) :=
      ordStage_mono (Ψ f ℱ (S_star f ℱ)) hζ_lt.le hnone
    have hlt_rk : rankR ⟨p.1.snocNone v hlt, hmemR⟩ < rankR p := by
      have hle_ζ : rankR ⟨p.1.snocNone v hlt, hmemR⟩ ≤ ζ :=
        WellFoundedLT.min_le
          (show ζ ∈ {ξ : Ordinal.{v} | p.1.snocNone v hlt ∈ R_stage f ℱ (S_star f ℱ) ξ}
            from hnone)
      rw [hrank_eq]
      exact hle_ζ.trans_lt (Order.succ_eq_add_one ζ ▸ Order.lt_succ ζ)
    exact ⟨v, ⟨p.1.snocNone v hlt, hmemR⟩, hlt, hv_Z, rfl, Or.inr ⟨rfl, hlt_rk⟩⟩

private lemma analytic_exists_continuous_nat_surj {F : Type u} {E : Type v} [Field F]
    [AddCommGroup E] [Module F E] {e : Module.Basis ℕ F E} {𝔸 : Set (BlockSeq e)}
    (h𝔸 : MeasureTheory.AnalyticSet 𝔸) (hAne : 𝔸.Nonempty) :
    ∃ f : (ℕ → ℕ) → BlockSeq e, Continuous f ∧ Set.range f = 𝔸 := by
  obtain ⟨β, htop, hpol, g, hg_cont, hg_range⟩ :=
    MeasureTheory.analyticSet_iff_exists_polishSpace_range.mp h𝔸
  have hβ_ne : Nonempty β := by
    obtain ⟨Y₀, hY₀⟩ := hAne
    rw [← hg_range] at hY₀
    obtain ⟨b₀, _⟩ := hY₀
    exact ⟨b₀⟩
  let _ := htop
  let _ := hpol
  obtain ⟨h, hh_cont, hh_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  refine ⟨g ∘ h, hg_cont.comp hh_cont, ?_⟩
  rw [hh_surj.range_comp, hg_range]

end RosendalInternal

/-! ### 5. Local Rosendal dichotomies -/

section MainTheorems

variable {F E : Type*} [Field F] [Countable F] [AddCommGroup E] [Module F E]

/-- **Local Rosendal dichotomy below `X₀` for `(p^+)`-block filters**: for any `(p^+)`-block
filter `ℱ`, any `X₀` with `X₀.span ∈ ℱ`, and any analytic set `𝔸 : Set (BlockSeq e)`, there
exists `X ≤ X₀` with `X.span ∈ ℱ` such that either Player I has a strategy in `F[X]` to play
out of `𝔸` or Player II has a strategy in `G[X]` to play into `𝔸`. -/
theorem IsPPlusBlockFilter.local_rosendal_below {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsPPlusBlockFilter e ℱ) {X₀ : BlockSeq e} (hX₀ : X₀.span ∈ ℱ)
    {𝔸 : Set (BlockSeq e)} (h𝔸 : MeasureTheory.AnalyticSet 𝔸) :
    ∃ X : BlockSeq e, X ≤ X₀ ∧ X.span ∈ ℱ ∧
      (HasAsympStratOutOf X 𝔸 ∨
        ∃ α : List (BlockSeq e) → E,
          IsGowersStratII (fun Z ↦ Z ≤ X) α ∧
          ∀ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ X) α Y → Y ∈ 𝔸) := by
  rcases Set.eq_empty_or_nonempty 𝔸 with rfl | hAne
  · exact ⟨X₀, le_rfl, hX₀, Or.inl ⟨fun _ ↦ 0, fun _ _ h ↦ h⟩⟩
  · obtain ⟨f, hf_cont, hf_range⟩ := analytic_exists_continuous_nat_surj h𝔸 hAne
    by_cases hempty : ValidHist.empty e ∈ S_star f ℱ
    · obtain ⟨X, hXX₀, hXF, hI⟩ :=
        case1_asymp_out_of hℱ.isPBlockFilter hX₀ hf_range hempty
      exact ⟨X, hXX₀, hXF, Or.inl hI⟩
    · obtain ⟨X, hXX₀, hXF, α, hα, hwin⟩ :=
        case2_plus_gowers hℱ hX₀ hf_cont hf_range hempty
      exact ⟨X, hXX₀, hXF, Or.inr ⟨α, hα, hwin⟩⟩

/-- **Local Rosendal dichotomy for `(p^+)`-block filters**: for any `(p^+)`-block filter `ℱ` and
any analytic set `𝔸 : Set (BlockSeq e)`, there exists `X` with `X.span ∈ ℱ` such that either
Player I has a strategy in `F[X]` to play out of `𝔸` or Player II has a strategy in `G[X]` to
play into `𝔸`. -/
theorem IsPPlusBlockFilter.local_rosendal {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsPPlusBlockFilter e ℱ) {𝔸 : Set (BlockSeq e)}
    (h𝔸 : MeasureTheory.AnalyticSet 𝔸) :
    ∃ X : BlockSeq e, X.span ∈ ℱ ∧
      (HasAsympStratOutOf X 𝔸 ∨
        ∃ α : List (BlockSeq e) → E,
          IsGowersStratII (fun Z ↦ Z ≤ X) α ∧
          ∀ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ X) α Y → Y ∈ 𝔸) := by
  obtain ⟨X, _, hXF, hdic⟩ :=
    hℱ.local_rosendal_below (basisSeq_span_mem hℱ.isBlockFilter) h𝔸
  exact ⟨X, hXF, hdic⟩

/-- **Restricted local Rosendal dichotomy below `X₀` for `(p)`-block filters**: for any
`(p)`-block filter `ℱ`, any `X₀` with `X₀.span ∈ ℱ`, and any analytic set `𝔸 : Set (BlockSeq e)`,
there exists `X ≤ X₀` with `X.span ∈ ℱ` such that either Player I has a strategy in `F[X]` to
play out of `𝔸` or Player II has a strategy in `G_ℱ[X]` to play into `𝔸`. -/
theorem IsPBlockFilter.restr_local_rosendal_below {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsPBlockFilter e ℱ) {X₀ : BlockSeq e} (hX₀ : X₀.span ∈ ℱ)
    {𝔸 : Set (BlockSeq e)} (h𝔸 : MeasureTheory.AnalyticSet 𝔸) :
    ∃ X : BlockSeq e, X ≤ X₀ ∧ X.span ∈ ℱ ∧
      (HasAsympStratOutOf X 𝔸 ∨
        ∃ α : List (BlockSeq e) → E,
          IsGowersStratII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α ∧
          ∀ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α Y → Y ∈ 𝔸) := by
  rcases Set.eq_empty_or_nonempty 𝔸 with rfl | hAne
  · exact ⟨X₀, le_rfl, hX₀, Or.inl ⟨fun _ ↦ 0, fun _ _ h ↦ h⟩⟩
  · obtain ⟨f, hf_cont, hf_range⟩ := analytic_exists_continuous_nat_surj h𝔸 hAne
    by_cases hempty : ValidHist.empty e ∈ S_star f ℱ
    · obtain ⟨X, hXX₀, hXF, hI⟩ := case1_asymp_out_of hℱ hX₀ hf_range hempty
      exact ⟨X, hXX₀, hXF, Or.inl hI⟩
    · obtain ⟨α, hα, hwin⟩ := case2_restr_gowers X₀ hf_cont hf_range hempty
      exact ⟨X₀, le_rfl, hX₀, Or.inr ⟨α, hα, hwin⟩⟩

/-- **Restricted local Rosendal dichotomy for `(p)`-block filters**: for any `(p)`-block filter
`ℱ` and any analytic set `𝔸 : Set (BlockSeq e)`, there exists `X` with `X.span ∈ ℱ` such that
either Player I has a strategy in `F[X]` to play out of `𝔸` or Player II has a strategy in
`G_ℱ[X]` to play into `𝔸`. -/
theorem IsPBlockFilter.restr_local_rosendal {e : Module.Basis ℕ F E} {ℱ : Filter E}
    (hℱ : IsPBlockFilter e ℱ) {𝔸 : Set (BlockSeq e)}
    (h𝔸 : MeasureTheory.AnalyticSet 𝔸) :
    ∃ X : BlockSeq e, X.span ∈ ℱ ∧
      (HasAsympStratOutOf X 𝔸 ∨
        ∃ α : List (BlockSeq e) → E,
          IsGowersStratII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α ∧
          ∀ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ X ∧ Z.span ∈ ℱ) α Y → Y ∈ 𝔸) := by
  obtain ⟨X, _, hXF, hdic⟩ := hℱ.restr_local_rosendal_below (basisSeq_span_mem hℱ.isBlockFilter) h𝔸
  exact ⟨X, hXF, hdic⟩

end MainTheorems

/-! ### 6. Base-case and concrete witnesses -/

section Witnesses

/-- Empty-set base case of the Rosendal dichotomy: for any `X` and tail-invariant predicate `P`,
Player I plays out of `∅` in `F[X]` via `fun _ ↦ 0`, and Player II has no winning strategy into
`∅` in `G_P`. -/
theorem local_rosendal_empty_witness {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {e : Module.Basis ℕ F E} {P : BlockSeq e → Prop} {X : BlockSeq e}
    (hP : ∀ n : ℕ, P (X.tailAfter n)) :
    HasAsympStratOutOf X (∅ : Set (BlockSeq e)) ∧
      ¬ ∃ α : List (BlockSeq e) → E,
        IsGowersStratII P α ∧
        ∀ Y : BlockSeq e, IsGowersOutcomeII P α Y → Y ∈ (∅ : Set (BlockSeq e)) :=
  have hI : HasAsympStratOutOf X (∅ : Set (BlockSeq e)) := ⟨fun _ ↦ 0, fun _ _ h ↦ h⟩
  ⟨hI, not_gowersStratII_into_of_hasAsympStratOutOf hP hI⟩

/-- `Filter.tailBlockFilter e` is not a `(p)`-block filter (since it is not a block filter). -/
theorem not_isPBlockFilter_tailBlockFilter {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (e : Module.Basis ℕ F E) : ¬ IsPBlockFilter e (tailBlockFilter e) := fun h ↦
  not_isBlockFilter_tailBlockFilter e h.1

end Witnesses

end Filter

namespace LinearAlgebra

/-- Concrete Rosendal-dichotomy witness on `ℕ →₀ ℚ` for the closed, analytic even-coordinate
branch set `treeBranches T`: Player II wins `G[Xeven]` into `treeBranches T` on the even basis
sequence `Xeven`, whereas Player I plays out of `treeBranches T` in `F[Xodd]` on the odd basis
sequence `Xodd`. -/
theorem rosendal_even_tree_rat_witness :
    let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
    let T : Set (BlockPrefix e) := {x : BlockPrefix e | ∀ v ∈ x.toList, ∀ i ∈ supp e v, Even i}
    let Xeven : BlockSeq e :=
      (BlockSeq.basisSeq e).compStrictMono (φ := fun n ↦ 2 * n) (fun _ _ h ↦ by dsimp only; omega)
    let Xodd : BlockSeq e :=
      (BlockSeq.basisSeq e).compStrictMono (φ := fun n ↦ 2 * n + 1)
        (fun _ _ h ↦ by dsimp only; omega)
    MeasureTheory.AnalyticSet (treeBranches T) ∧
      HasAsympStratOutOf Xodd (treeBranches T) ∧
      ∃ α : List (BlockSeq e) → (ℕ →₀ ℚ),
        IsGowersStratII (fun Z ↦ Z ≤ Xeven) α ∧
        ∀ Y : BlockSeq e, IsGowersOutcomeII (fun Z ↦ Z ≤ Xeven) α Y → Y ∈ treeBranches T := by
  let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  let T : Set (BlockPrefix e) := {x : BlockPrefix e | ∀ v ∈ x.toList, ∀ i ∈ supp e v, Even i}
  let Xeven : BlockSeq e :=
    (BlockSeq.basisSeq e).compStrictMono (φ := fun n ↦ 2 * n) (fun _ _ h ↦ by dsimp only; omega)
  let Xodd : BlockSeq e :=
    (BlockSeq.basisSeq e).compStrictMono (φ := fun n ↦ 2 * n + 1)
      (fun _ _ h ↦ by dsimp only; omega)
  have hI : HasAsympStratOutOf Xodd (treeBranches T) := by
    refine ⟨fun _ ↦ 0, fun Y hY hmem ↦ ?_⟩
    have hY0 : Y 0 ∈ Xodd.span := BlockSeq.le_iff_forall_mem_span.mp hY.1 0
    obtain ⟨I, c, hI_ne, hc, hsum⟩ := Xodd.mem_span_iff_exists.mp hY0
    obtain ⟨j, hj⟩ := hI_ne
    have hsupp : 2 * j + 1 ∈ supp e (Y 0) := by
      rw [← hsum, Xodd.supp_sum_eq_biUnion hc, Finset.mem_biUnion]
      refine ⟨j, hj, ?_⟩
      have hXodd_j : Xodd j = e (2 * j + 1) :=
        (BlockSeq.compStrictMono_apply _ _ j).trans (BlockSeq.basisSeq_apply e (2 * j + 1))
      rw [hXodd_j, supp_basis, Finset.mem_singleton]
    have heven := hmem 1 (Y 0) (by rw [BlockSeq.toList_take, List.mem_ofFn]; exact ⟨0, rfl⟩)
      (2 * j + 1) hsupp
    obtain ⟨k, hk⟩ := heven
    omega
  let stepBound : ℕ → BlockSeq e → ℕ := fun M Z ↦
    suppMax e ((Z.tailAfter M) 0) ((Z.tailAfter M).ne_zero 0)
  let prefixBound : List (BlockSeq e) → ℕ := fun L ↦ L.foldl stepBound 0
  let α : List (BlockSeq e) → (ℕ →₀ ℚ) := fun L ↦
    match L.reverse with | [] => 0 | Z :: rest => (Z.tailAfter (prefixBound rest.reverse)) 0
  have hα_eq : ∀ (L₀ : List (BlockSeq e)) (Z : BlockSeq e),
      α (L₀ ++ [Z]) = (Z.tailAfter (prefixBound L₀)) 0 := fun L₀ Z ↦ by simp [α]
  have hα : IsGowersStratII (fun Z ↦ Z ≤ Xeven) α := fun L _ ↦ by
    have hterm : ∀ i : Fin L.length, α (L.take (i.1 + 1)) ∈ L[i.1].span ∧
        (∀ a ∈ supp e (α (L.take (i.1 + 1))), prefixBound (L.take i.1) < a) ∧
        (∀ a ∈ supp e (α (L.take (i.1 + 1))), a ≤ prefixBound (L.take (i.1 + 1))) := fun i ↦ by
      have htake : L.take (i.1 + 1) = L.take i.1 ++ [L[i.1]] :=
        List.take_succ_eq_append_getElem i.isLt
      rw [htake, hα_eq]
      refine ⟨L[i.1].tailAfter_le _ ((L[i.1].tailAfter _).apply_mem_span 0),
        fun a ha ↦ L[i.1].lt_supp_tailAfter (prefixBound (L.take i.1)) 0 a ha, fun a ha ↦ ?_⟩
      simp only [prefixBound, List.foldl_concat]
      exact le_suppMax e _ ha
    refine ⟨⟨fun v hv ↦ ?_, fun i hi a ha b hb ↦ ?_⟩, fun i ↦ (hterm i).1⟩
    · rw [List.mem_ofFn] at hv; obtain ⟨i, rfl⟩ := hv
      exact (L[i.1].mem_span_iff.mp (hterm i).1).2
    · rw [List.length_ofFn] at hi; rw [List.getElem_ofFn] at ha hb
      exact ((hterm ⟨i, Nat.lt_of_succ_lt hi⟩).2.2 a ha).trans_lt ((hterm ⟨i + 1, hi⟩).2.1 b hb)
  refine ⟨analyticSet_treeBranches T, hI, α, hα, fun Y ⟨Zseq, hZ, hYeq⟩ k v hv i hi ↦ ?_⟩
  rw [BlockSeq.toList_take, List.mem_ofFn] at hv
  obtain ⟨m, rfl⟩ := hv
  have hYm : Y m ∈ (Zseq m).span := by
    have hL : (List.ofFn fun j : Fin (m + 1) ↦ Zseq j.1).take (m + 1) =
        List.ofFn fun j : Fin (m + 1) ↦ Zseq j.1 := List.take_of_length_le (by simp)
    have hmem := (hα (List.ofFn fun j : Fin (m + 1) ↦ Zseq j.1) fun Z hZL ↦ by
      rw [List.mem_ofFn] at hZL; obtain ⟨j, rfl⟩ := hZL; exact hZ j).2 ⟨m, by simp⟩
    simp only [List.getElem_ofFn, hL] at hmem
    rwa [hYeq m]
  obtain ⟨I, c, _, hc, hsum⟩ := Xeven.mem_span_iff_exists.mp (hZ m hYm)
  rw [← hsum, Xeven.supp_sum_eq_biUnion hc, Finset.mem_biUnion] at hi
  obtain ⟨j, _, hij⟩ := hi
  have hXeven_j : Xeven j = e (2 * j) :=
    (BlockSeq.compStrictMono_apply _ _ j).trans (BlockSeq.basisSeq_apply e (2 * j))
  rw [hXeven_j, supp_basis, Finset.mem_singleton] at hij
  exact ⟨j, by omega⟩

end LinearAlgebra
