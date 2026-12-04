module

public import PaperLib.Topology.Cardinal.LocalPiBase.Defs
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Kania's Chain-Refinement Theorem, Pointwise Regularity, and Countable Obstruction

This module proves Kania's chain-refinement theorem: every
inclusion-chain local $\pi$-base at a point $p \in X$ has a coinitial subfamily enumerated as a
strictly decreasing transfinite sequence of length at most $\max(\aleph_0, \#X)$ and at most the
cardinality of the original family. As consequences, whenever `HasDecreasingLocalPiBaseAt p` holds,
`decreasingPiCharacterAt p` is regular (equal to $\aleph_0$ or a regular uncountable cardinal)
and satisfies $\pi\chi_d(p, X) \le \max(\aleph_0, \#X)$, and no countable space with
$\pi\chi_c(p, X) > \aleph_0$ admits a decreasing local $\pi$-base at $p$.

## Main results

- `PaperLib.TopologicalSpace.exists_strictAnti_isLocalPiBaseAt_of_isChain`: Kania's
  chain-refinement theorem extracting a strictly decreasing coinitial transfinite sequence of
  length at most $\max(\aleph_0, \#X)$ and at most $\#\mathcal{B}$.
- `PaperLib.TopologicalSpace.decreasingPiCharacterAt_le_max_aleph0_mk`: pointwise cardinality bound
  $\pi\chi_d(p, X) \le \max(\aleph_0, \#X)$ when `HasDecreasingLocalPiBaseAt p` holds.
- `PaperLib.TopologicalSpace.isRegular_decreasingPiCharacterAt`,
  `PaperLib.TopologicalSpace.decreasingPiCharacterAt_eq_aleph0_or_gt_and_isRegular`: pointwise
  regularity of $\pi\chi_d(p, X)$ (either $\aleph_0$ or a regular uncountable cardinal).
- `PaperLib.TopologicalSpace.not_hasDecreasingLocalPiBaseAt_of_countable`: obstruction showing that
  a countable space with $\pi\chi_c(p, X) > \aleph_0$ admits no decreasing local $\pi$-base at $p$.

## References

- N. Bourbaki, *General Topology*, Springer, 1989, doi:10.1007/978-3-642-61703-4.
- R. Hodel, *Cardinal Functions I*, Handbook of Set-Theoretic Topology, North-Holland, 1984,
  doi:10.1016/b978-0-444-86580-9.50004-5.
- A. V. Arhangel'skii, W. Just, E. A. Rezniczenko, and P. J. Szeptycki, *Sharp bases and weakly
  uniform bases versus point-countable bases*, Topology Appl. **100** (2000), 39–46,
  doi:10.1016/s0166-8641(98)00136-9.
-/

public section

open Cardinal Ordinal Set Topology

universe u

namespace PaperLib.TopologicalSpace

section ChainRefinement

private lemma isChain_range_of_strictAnti {X : Type*} {o : Ordinal.{u}}
    {f : o.ToType → Set X} (hf : StrictAnti f) : IsChain (· ⊆ ·) (Set.range f) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
  rcases le_total a b with hab | hba
  · exact Or.inr (hf.antitone hab)
  · exact Or.inl (hf.antitone hba)

private lemma mk_toType_le_of_strictAnti_ssubset {X : Type u} {θ : Ordinal.{u}}
    {f : θ.ToType → Set X} (hf : StrictAnti f) :
    #θ.ToType ≤ max Cardinal.aleph0 #X := by
  have inj_of_succ : ∀ {α : Ordinal.{u}}, (∀ a : α.ToType, a.toOrd.1 + 1 < θ) →
      #α.ToType ≤ #X := by
    intro α hα
    have hss : ∀ a : α.ToType,
        (f (Ordinal.ToType.mk ⟨a.toOrd.1 + 1, hα a⟩) ⊂
          f (Ordinal.ToType.mk ⟨a.toOrd.1, (lt_add_one _).trans (hα a)⟩)) := by
      intro a
      refine hf (Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (lt_add_one _)))
    have hex : ∀ a : α.ToType, ∃ x : X,
        x ∈ f (Ordinal.ToType.mk ⟨a.toOrd.1, (lt_add_one _).trans (hα a)⟩) ∧
        x ∉ f (Ordinal.ToType.mk ⟨a.toOrd.1 + 1, hα a⟩) := fun a ↦
      Set.exists_of_ssubset (hss a)
    choose x hx_in hx_out using hex
    have hx_inj : Function.Injective x := by
      intro a b hab
      by_contra hne
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hle : a.toOrd.1 + 1 ≤ b.toOrd.1 :=
          Order.add_one_le_iff.mpr (Ordinal.ToType.mk.symm.lt_iff_lt.mpr hlt)
        have hsub : f (Ordinal.ToType.mk ⟨b.toOrd.1, (lt_add_one _).trans (hα b)⟩) ⊆
            f (Ordinal.ToType.mk ⟨a.toOrd.1 + 1, hα a⟩) := by
          refine hf.antitone ?_
          exact Ordinal.ToType.mk.le_iff_le.mpr (Subtype.mk_le_mk.mpr hle)
        exact hx_out a (hab ▸ hsub (hx_in b))
      · exact hne rfl
      · have hle : b.toOrd.1 + 1 ≤ a.toOrd.1 :=
          Order.add_one_le_iff.mpr (Ordinal.ToType.mk.symm.lt_iff_lt.mpr hgt)
        have hsub : f (Ordinal.ToType.mk ⟨a.toOrd.1, (lt_add_one _).trans (hα a)⟩) ⊆
            f (Ordinal.ToType.mk ⟨b.toOrd.1 + 1, hα b⟩) := by
          refine hf.antitone ?_
          exact Ordinal.ToType.mk.le_iff_le.mpr (Subtype.mk_le_mk.mpr hle)
        exact hx_out b (hab ▸ (hsub (hx_in a)))
    exact Cardinal.mk_le_of_injective hx_inj
  rcases Ordinal.zero_or_succ_or_isSuccLimit θ with rfl | ⟨α, rfl⟩ | hlim
  · simp
  · have hα : ∀ a : α.ToType, a.toOrd.1 + 1 < Order.succ α := fun a ↦ by
      simpa only [Order.succ_eq_add_one] using Order.succ_lt_succ (Set.mem_Iio.mp a.toOrd.2)
    have hα_le : #α.ToType ≤ #X := inj_of_succ hα
    rw [Cardinal.mk_toType] at hα_le
    rw [Cardinal.mk_toType, Order.succ_eq_add_one, Ordinal.card_add, Ordinal.card_one]
    rcases lt_or_ge #X Cardinal.aleph0 with hfin | hinf
    · exact (add_le_add hα_le le_rfl).trans
        ((Cardinal.add_lt_of_lt le_rfl hfin Cardinal.one_lt_aleph0).le.trans (le_max_left _ _))
    · exact (add_le_add hα_le le_rfl).trans
        ((add_le_add le_rfl (Cardinal.one_lt_aleph0.le.trans hinf)).trans
          ((Cardinal.add_eq_self hinf).le.trans (le_max_right _ _)))
  · have hθ : ∀ a : θ.ToType, a.toOrd.1 + 1 < θ := fun a ↦
      hlim.add_one_lt a.toOrd.2
    exact (inj_of_succ hθ).trans (le_max_right _ _)

/-- **Kania's Chain-Refinement Theorem**: every inclusion-chain local $\pi$-base $\mathcal{B}$ at
$p \in X$ admits a coinitial subfamily ($\forall B \in \mathcal{B},\ \exists a,\ f(a) \subseteq B$)
enumerated as a strictly decreasing transfinite sequence
$f : \theta.\mathrm{ToType} \to \mathcal{P}(X)$ with $\mathrm{range}(f) \subseteq \mathcal{B}$,
$\mathrm{IsLocalPiBaseAt}\ p\ (\mathrm{range}(f))$, $\#\theta.\mathrm{ToType} \le \#\mathcal{B}$,
and $\#\theta.\mathrm{ToType} \le \max(\aleph_0, \#X)$. -/
theorem exists_strictAnti_isLocalPiBaseAt_of_isChain {X : Type u} [TopologicalSpace X] {p : X}
    {ℬ : Set (Set X)} (hℬ : IsLocalPiBaseAt p ℬ) (hchain : IsChain (· ⊆ ·) ℬ) :
    ∃ (θ : Ordinal.{u}) (f : θ.ToType → Set X),
      StrictAnti f ∧ Set.range f ⊆ ℬ ∧ (∀ B ∈ ℬ, ∃ a : θ.ToType, f a ⊆ B) ∧
        IsLocalPiBaseAt p (Set.range f) ∧ #θ.ToType ≤ #ℬ ∧
        #θ.ToType ≤ max Cardinal.aleph0 #X := by
  classical
  let κ : Cardinal.{u} := max Cardinal.aleph0 #X
  let Ω : Ordinal.{u} := (Order.succ κ).ord
  let step : ∀ (i : Ω.ToType), (∀ j, j < i → Option ↥ℬ) → Option ↥ℬ := fun i prev ↦
    let chosen : Set (Set X) :=
      {B : Set X | ∃ (j : Ω.ToType) (hj : j < i) (b : ↥ℬ), prev j hj = some b ∧ b.1 = B}
    if h : ∀ B ∈ ℬ, ∃ C ∈ chosen, C ⊆ B then none
    else
      let B : Set X := Classical.choose (not_forall.mp h)
      have hB : B ∈ ℬ ∧ ¬ ∃ C ∈ chosen, C ⊆ B :=
        not_imp.mp (Classical.choose_spec (not_forall.mp h))
      some ⟨B, hB.1⟩
  let recFun : Ω.ToType → Option ↥ℬ := (wellFounded_lt).fix step
  have hrec_eq : ∀ i, recFun i = step i (fun j _ ↦ recFun j) := fun i ↦
    WellFounded.fix_eq (wellFounded_lt) step i
  have hstep_ssub : ∀ {j k : Ω.ToType} {bj bk : ↥ℬ}, j < k →
      recFun j = some bj → recFun k = some bk → bk.1 ⊂ bj.1 := by
    intro j k bj bk hjk hj hk
    rw [hrec_eq k] at hk
    dsimp only [step] at hk
    split_ifs at hk with hstop
    have hk' := Option.some.inj hk
    let chosen_k : Set (Set X) :=
      {B : Set X | ∃ (m : Ω.ToType) (_ : m < k) (b : ↥ℬ), recFun m = some b ∧ b.1 = B}
    have hB := not_imp.mp (Classical.choose_spec (not_forall.mp hstop))
    have hbk_eq : bk.1 = Classical.choose (not_forall.mp hstop) :=
      congrArg Subtype.val hk'.symm
    have hbj_chosen : bj.1 ∈ chosen_k := ⟨j, hjk, bj, hj, rfl⟩
    have hnot_sub : ¬ bj.1 ⊆ bk.1 := fun hsub ↦
      hB.2 ⟨bj.1, hbj_chosen, hbk_eq ▸ hsub⟩
    by_cases heq : bk.1 = bj.1
    · exact (hnot_sub heq.symm.subset).elim
    · rcases hchain bk.2 bj.2 heq with hsub | hsub
      · exact ⟨hsub, hnot_sub⟩
      · exact (hnot_sub hsub).elim
  let S_none : Set Ω.ToType := {i : Ω.ToType | recFun i = none}
  have hS_ne : S_none.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hsome : ∀ i : Ω.ToType, ∃ b : ↥ℬ, recFun i = some b := fun i ↦ by
      cases hri : recFun i with
      | none =>
        have hi : i ∈ S_none := hri
        rw [hEmpty] at hi
        exact hi.elim
      | some b => exact ⟨b, rfl⟩
    choose b hb using hsome
    let fΩ : Ω.ToType → Set X := fun i ↦ (b i).1
    have hfΩ : StrictAnti fΩ := fun i j hij ↦ hstep_ssub hij (hb i) (hb j)
    have hΩ_le : #Ω.ToType ≤ max Cardinal.aleph0 #X := mk_toType_le_of_strictAnti_ssubset hfΩ
    have hΩ_card : #Ω.ToType = Order.succ κ := by
      rw [Cardinal.mk_toType]
      exact Cardinal.card_ord _
    rw [hΩ_card] at hΩ_le
    exact (Order.lt_succ κ).not_ge hΩ_le
  let i₀ : Ω.ToType := wellFounded_lt.min S_none hS_ne
  have hi₀_mem : recFun i₀ = none := wellFounded_lt.min_mem S_none hS_ne
  have hlt_some : ∀ {j : Ω.ToType}, j < i₀ → ∃ b : ↥ℬ, recFun j = some b := fun {j} hj ↦ by
    cases hrj : recFun j with
    | none => exact absurd hj (wellFounded_lt.not_lt_min S_none hrj)
    | some b => exact ⟨b, rfl⟩
  let θ : Ordinal.{u} := i₀.toOrd.1
  let ι : θ.ToType → Ω.ToType := fun a ↦
    Ordinal.ToType.mk ⟨a.toOrd.1, (Set.mem_Iio.mp a.toOrd.2).trans (Set.mem_Iio.mp i₀.toOrd.2)⟩
  have hι_lt : ∀ a : θ.ToType, ι a < i₀ := fun a ↦ by
    rw [← Ordinal.ToType.mk.apply_symm_apply i₀]
    exact Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr a.toOrd.2)
  have hι_strict : StrictMono ι := fun a b hab ↦
    Ordinal.ToType.mk.lt_iff_lt.mpr
      (Subtype.mk_lt_mk.mpr (Ordinal.ToType.mk.symm.lt_iff_lt.mpr hab))
  let seq : θ.ToType → ↥ℬ := fun a ↦ Classical.choose (hlt_some (hι_lt a))
  have hseq : ∀ a : θ.ToType, recFun (ι a) = some (seq a) := fun a ↦
    Classical.choose_spec (hlt_some (hι_lt a))
  let f : θ.ToType → Set X := fun a ↦ (seq a).1
  have hf_strict : StrictAnti f := fun a b hab ↦ hstep_ssub (hι_strict hab) (hseq a) (hseq b)
  have hf_sub : Set.range f ⊆ ℬ := by
    rintro _ ⟨a, rfl⟩
    exact (seq a).2
  have hf_coinitial : ∀ B ∈ ℬ, ∃ a : θ.ToType, f a ⊆ B := by
    have hstop : recFun i₀ = none := hi₀_mem
    rw [hrec_eq i₀] at hstop
    dsimp only [step] at hstop
    split_ifs at hstop with hchosen
    intro B hBℬ
    obtain ⟨C, ⟨j, hj, b, hrj, rfl⟩, hCB⟩ := hchosen B hBℬ
    have hj_lt : j.toOrd.1 < θ := Ordinal.ToType.mk.symm.lt_iff_lt.mpr hj
    let a : θ.ToType := Ordinal.ToType.mk ⟨j.toOrd.1, hj_lt⟩
    have hιa : ι a = j := by
      apply Ordinal.ToType.mk.symm.injective
      ext
      simp [ι, a]
    have hsome := hseq a
    rw [hιa, hrj] at hsome
    refine ⟨a, ?_⟩
    simpa [f, congrArg Subtype.val (Option.some.inj hsome.symm)] using hCB
  have hf_base : IsLocalPiBaseAt p (Set.range f) := by
    refine isLocalPiBaseAt_iff.mpr
      ⟨fun B hB ↦ ⟨hℬ.isOpen (hf_sub hB), hℬ.nonempty (hf_sub hB)⟩, fun U hU ↦ ?_⟩
    obtain ⟨B, hBℬ, hBU⟩ := hℬ.exists_subset hU
    obtain ⟨a, haB⟩ := hf_coinitial B hBℬ
    exact ⟨f a, Set.mem_range_self a, haB.trans hBU⟩
  have hf_le_B : #θ.ToType ≤ #ℬ := by
    have hinj : Function.Injective
        (fun a : θ.ToType ↦ (⟨f a, hf_sub (Set.mem_range_self a)⟩ : ↥ℬ)) :=
      fun a b h ↦ hf_strict.injective (congrArg Subtype.val h)
    exact Cardinal.mk_le_of_injective hinj
  exact ⟨θ, f, hf_strict, hf_sub, hf_coinitial, hf_base, hf_le_B,
    mk_toType_le_of_strictAnti_ssubset hf_strict⟩

/-- Pointwise cardinality bound for decreasing local $\pi$-character: whenever $p \in X$ admits a
decreasing local $\pi$-base, $\pi\chi_d(p, X) \le \max(\aleph_0, \#X)$. -/
theorem decreasingPiCharacterAt_le_max_aleph0_mk {X : Type u} [TopologicalSpace X] {p : X}
    (hp : HasDecreasingLocalPiBaseAt p) :
    decreasingPiCharacterAt p ≤ max Cardinal.aleph0 #X := by
  obtain ⟨ℬ, hℬ, hchain⟩ := hasDecreasingLocalPiBaseAt_iff.mp hp
  obtain ⟨θ, f, hf_strict, -, -, hf_base, -, hθ_le⟩ :=
    exists_strictAnti_isLocalPiBaseAt_of_isChain hℬ hchain
  exact decreasingPiCharacterAt_le_card hf_base (isChain_range_of_strictAnti hf_strict)
    (le_max_left _ _) (Cardinal.mk_range_le.trans hθ_le)

/-- **Pointwise Regularity of Decreasing Local $\pi$-Character**: whenever $p \in X$ admits a
decreasing local $\pi$-base, $\pi\chi_d(p, X)$ is a regular cardinal. -/
theorem isRegular_decreasingPiCharacterAt {X : Type u} [TopologicalSpace X] {p : X}
    (hp : HasDecreasingLocalPiBaseAt p) :
    (decreasingPiCharacterAt p).IsRegular := by
  rcases eq_or_lt_of_le (aleph0_le_decreasingPiCharacterAt hp) with hEq | hlt
  · rw [← hEq]
    exact Cardinal.isRegular_aleph0
  · obtain ⟨ℬ, hℬ, hchain, hℬ_card⟩ := exists_isLocalPiBaseAt_decreasingPiCharacterAt hp
    obtain ⟨θ, f, hf_strict, hf_sub, -, hf_base, hθ_le_ℬ, -⟩ :=
      exists_strictAnti_isLocalPiBaseAt_of_isChain hℬ hchain
    have hℬ_eq : #ℬ = decreasingPiCharacterAt p := by
      rcases max_choice Cardinal.aleph0 #ℬ with h | h
      · exact False.elim (hlt.ne' (hℬ_card.symm.trans h))
      · exact h ▸ hℬ_card
    have hμ_le_range : decreasingPiCharacterAt p ≤ #(Set.range f) := by
      have hle := decreasingPiCharacterAt_le_of_isLocalPiBaseAt hf_base
        (isChain_range_of_strictAnti hf_strict)
      rcases max_choice Cardinal.aleph0 #(Set.range f) with h | h
      · exact False.elim ((hle.trans_eq h).not_gt hlt)
      · exact h ▸ hle
    have hθ_eq : θ.card = decreasingPiCharacterAt p := by
      rw [← Cardinal.mk_toType]
      refine le_antisymm (hθ_le_ℬ.trans_eq hℬ_eq) ?_
      exact hμ_le_range.trans Cardinal.mk_range_le
    have hθ_lim : Order.IsSuccLimit θ := by
      rw [Order.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_ne]
      refine ⟨?_, ?_⟩
      · intro h0
        rw [h0.eq_bot, Ordinal.bot_eq_zero, Ordinal.card_zero] at hθ_eq
        exact (Cardinal.aleph0_pos.trans hlt).ne hθ_eq
      · intro α hsucc
        have hEq : α + 1 = θ := (Order.succ_eq_add_one α).symm.trans hsucc
        subst hEq
        let last : (α + 1).ToType := Ordinal.ToType.mk ⟨α, lt_add_one α⟩
        have hlast_base : IsLocalPiBaseAt p ({f last} : Set (Set X)) := by
          refine isLocalPiBaseAt_iff.mpr ⟨?_, fun U hU ↦ ?_⟩
          · rintro _ rfl
            exact ⟨hf_base.isOpen (Set.mem_range_self last),
              hf_base.nonempty (Set.mem_range_self last)⟩
          · obtain ⟨_, ⟨a, rfl⟩, haU⟩ := hf_base.exists_subset hU
            have hal : a ≤ last := by
              rw [← Ordinal.ToType.mk.symm.le_iff_le]
              simp only [last, OrderIso.symm_apply_apply]
              exact Subtype.mk_le_mk.mpr (Order.lt_add_one_iff.mp (Set.mem_Iio.mp a.toOrd.2))
            exact ⟨f last, Set.mem_singleton _, (hf_strict.antitone hal).trans haU⟩
        have hle := decreasingPiCharacterAt_le_card hlast_base IsChain.singleton le_rfl (by simp)
        exact hlt.not_ge hle
    obtain ⟨t, ht_cof, ht_type⟩ := Ordinal.exists_ord_cof_eq θ.ToType
    have ht_base : IsLocalPiBaseAt p (f '' t) := by
      refine isLocalPiBaseAt_iff.mpr
        ⟨fun _ ⟨a, _, ha⟩ ↦ ha ▸ ⟨hf_base.isOpen (Set.mem_range_self a),
          hf_base.nonempty (Set.mem_range_self a)⟩, fun U hU ↦ ?_⟩
      obtain ⟨_, ⟨a, rfl⟩, haU⟩ := hf_base.exists_subset hU
      obtain ⟨b, hbt, hab⟩ := ht_cof a
      exact ⟨f b, Set.mem_image_of_mem f hbt, (hf_strict.antitone hab).trans haU⟩
    have ht_chain : IsChain (· ⊆ ·) (f '' t) :=
      (isChain_range_of_strictAnti hf_strict).mono (Set.image_subset_range f t)
    have ht_card : #t = θ.cof := by
      have hc := congrArg Ordinal.card ht_type
      rw [Ordinal.card_type, Cardinal.card_ord, Ordinal.cof_toType] at hc
      exact hc
    have hμ_le_cof : decreasingPiCharacterAt p ≤ θ.cof := by
      have hle := decreasingPiCharacterAt_le_of_isLocalPiBaseAt ht_base ht_chain
      have hmax_le : max Cardinal.aleph0 #(f '' t) ≤ max Cardinal.aleph0 θ.cof :=
        max_le_max_left _ (Cardinal.mk_image_le.trans_eq ht_card)
      have hcof_ge : Cardinal.aleph0 ≤ θ.cof :=
        Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr hθ_lim)
      exact (hle.trans hmax_le).trans_eq (max_eq_right hcof_ge)
    have hcof_eq : θ.cof = decreasingPiCharacterAt p :=
      (Ordinal.cof_le_card θ |>.trans_eq hθ_eq).antisymm hμ_le_cof
    rw [← hcof_eq]
    exact Cardinal.isRegular_cof hθ_lim

/-- Equivalently, when $p \in X$ admits a decreasing local $\pi$-base, $\pi\chi_d(p, X)$ is either
$\aleph_0$ or a regular uncountable cardinal. -/
theorem decreasingPiCharacterAt_eq_aleph0_or_gt_and_isRegular {X : Type u} [TopologicalSpace X]
    {p : X} (hp : HasDecreasingLocalPiBaseAt p) :
    decreasingPiCharacterAt p = Cardinal.aleph0 ∨
      (Cardinal.aleph0 < decreasingPiCharacterAt p ∧ (decreasingPiCharacterAt p).IsRegular) := by
  rcases eq_or_lt_of_le (aleph0_le_decreasingPiCharacterAt hp) with hEq | hlt
  · exact Or.inl hEq.symm
  · exact Or.inr ⟨hlt, isRegular_decreasingPiCharacterAt hp⟩

/-- **Countable Space Obstruction**: a countable space with $\pi\chi_c(p, X) > \aleph_0$ admits no
decreasing local $\pi$-base at $p$. -/
theorem not_hasDecreasingLocalPiBaseAt_of_countable {X : Type u} [TopologicalSpace X]
    [Countable X] {p : X} (hlt : Cardinal.aleph0 < centeredPiCharacterAt p) :
    ¬ HasDecreasingLocalPiBaseAt p := by
  intro hp
  have hle : centeredPiCharacterAt p ≤ Cardinal.aleph0 :=
    (centeredPiCharacterAt_le_decreasingPiCharacterAt hp).trans <|
      (decreasingPiCharacterAt_le_max_aleph0_mk hp).trans (max_le le_rfl Cardinal.mk_le_aleph0)
  exact hlt.not_ge hle

end ChainRefinement

end PaperLib.TopologicalSpace
