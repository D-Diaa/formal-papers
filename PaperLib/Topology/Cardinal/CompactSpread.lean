module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal
public import PaperLib.Topology.Cardinal.CompactSneider
public import PaperLib.Topology.Cardinal.SeparatedSeq
public import PaperLib.Topology.Cardinal.SplitInterval

/-!
# Scattered Compacta, Exponential Spread Bounds, Šapirovskiĭ, and Strong $S$-Spaces

This module develops cardinal-invariant inequalities on scattered spaces, $T_2$/$T_3$ spaces,
and compact Hausdorff spaces $K$:

1. **Monk's scattered compact Hausdorff equalities**: every scattered $T_1$ space $X$ satisfies
   $\#X \le hl(X)$, and every scattered compact Hausdorff space $K$ satisfies
   $hl(K) = w(K) = \#K$.
2. **Hajnal–Juhász–Hodel exponential spread and cardinality bounds**: for every $T_3$ space $X$,
   $hd(X) \le 2^{s(X)}$ and $hl(X) \le 2^{s(X)}$ (via `Cardinal.erdos_rado_pair_two`); for every
   $T_2$ space $X$, $\#X \le 2^{hl(X)}$; and for every compact Hausdorff space $K$,
   $t(K) \le s(K)$ and $w(K) \le 2^{s(K)}$ (Hodel's theorem).
3. **Šapirovskiĭ's compact density and hereditary-density theorems**: every open family in a space
   with $s(X) \le \kappa$ reduces to a $\le \kappa$ subfamily plus the closure of a $\le \kappa$
   subset, yielding $d(K) \le s(K)^+$ and $hd(K) \le s(K)^+$ for every compact Hausdorff space $K$.
4. **Juhász–Szentmiklóssy square-spread bounds**: for every compact Hausdorff space $K$,
   $d(K) \le s(K \times K)$, $hd(K) \le s(K \times K)$,
   $hd(\mathrm{Fin}\,n \to K) \le s(\mathrm{Fin}\,(2 n) \to K)$, and
   $hd(\mathbb{N} \to K) \le \sup_{n \in \mathbb{N}} s(\mathrm{Fin}\,n \to K)$.
5. **Strong $S$-space characterizations**: $X$ is a strong $S$-space if and only if $X$ is $T_3$,
   $hd(\mathbb{N} \to X) \le \aleph_0$, and $\aleph_0 < hl(X)$; and if $K$ is a nonmetrizable
   compact Hausdorff space with $s(\mathrm{Fin}\,n \to K) \le \aleph_0$ for all $n \in \mathbb{N}$,
   then $K \times K$ is a strong $S$-space.

## Main declarations

- `TopologicalSpace.card_le_hereditaryLindelofDegree_of_isScatteredSpace`,
  `TopologicalSpace.hereditaryLindelofDegree_eq_mk_of_isScatteredSpace`,
  `TopologicalSpace.topologicalWeight_eq_mk_of_isScatteredSpace`,
  `TopologicalSpace.hereditaryLindelofDegree_eq_topologicalWeight_of_isScatteredSpace`: Monk's
  cardinal equalities on scattered $T_1$ spaces and scattered compact Hausdorff spaces.
- `TopologicalSpace.hereditaryDensity_le_two_pow_topologicalSpread`,
  `TopologicalSpace.hereditaryLindelofDegree_le_two_pow_topologicalSpread`,
  `TopologicalSpace.card_le_two_pow_hereditaryLindelofDegree`,
  `TopologicalSpace.topologicalTightness_le_topologicalSpread`,
  `TopologicalSpace.topologicalTightness_le_max_aleph0_topologicalSpread`,
  `TopologicalSpace.topologicalWeight_le_two_pow_topologicalSpread`: Hajnal–Juhász–Hodel
  exponential spread, cardinality, tightness, and weight bounds.
- `TopologicalSpace.exists_sUnion_subset_closure_of_topologicalSpread_le`,
  `TopologicalSpace.topologicalDensity_le_succ_topologicalSpread`,
  `TopologicalSpace.hereditaryDensity_le_succ_topologicalSpread`: Šapirovskiĭ's open-family
  reduction and compact density and hereditary-density bounds $d(K) \le hd(K) \le s(K)^+$.
- `TopologicalSpace.topologicalDensity_le_topologicalSpread_prod`,
  `TopologicalSpace.hereditaryDensity_le_topologicalSpread_prod`,
  `TopologicalSpace.hereditaryDensity_fin_pi_le_topologicalSpread_double`,
  `TopologicalSpace.hereditaryDensity_fun_nat_le_iSup_topologicalSpread_fin`,
  `TopologicalSpace.hereditaryDensity_fun_nat_le_max_aleph0_iSup_topologicalSpread_fin`:
  Juhász–Szentmiklóssy square-spread and finite/countable-power hereditary density bounds.
- `TopologicalSpace.isStrongSSpace_iff_hereditaryDensity_fun_nat`,
  `TopologicalSpace.isStrongSSpace_prod_self_of_not_metrizable`: countable-power characterization
  of strong $S$-spaces and the compact-square strong $S$-space criterion.
-/

@[expose] public section

namespace TopologicalSpace

open PaperLib.TopologicalSpace

open Cardinal Ordinal Set Topology

universe u

section Helpers

private lemma mk_Iio_ord_toType_le {κ : Cardinal.{u}} (α : (Order.succ κ).ord.ToType) :
    #(Set.Iio α) ≤ κ := by
  let e := (Ordinal.ToType.mk (o := (Order.succ κ).ord)).symm
  have hinj : Function.Injective (fun p : ULift.{u + 1} (Set.Iio α) ↦
      (⟨(e p.down.1).1, e.strictMono p.down.2⟩ : Set.Iio (e α).1)) := fun _ _ h ↦
    ULift.ext (Subtype.ext (e.injective (Subtype.ext
      (congrArg (fun q : Set.Iio (e α).1 ↦ q.1) h))))
  exact Cardinal.lift_le.mp <| (Cardinal.mk_le_of_injective hinj).trans <|
    (Ordinal.cardinalMk_Iio (e α).1).trans_le <|
      Cardinal.lift_le.mpr (Order.lt_succ_iff.mp (Cardinal.lt_ord.mp (e α).2))

private lemma exists_gt_of_lt_cof_ord_toType {μ : Cardinal.{u}} (hμ : μ.IsRegular)
    {S : Set μ.ord.ToType} (hS : #S < μ) : ∃ γ : μ.ord.ToType, ∀ α ∈ S, α < γ := by
  let e := (Ordinal.ToType.mk (o := μ.ord)).symm
  have hSlt : #S < μ.ord.cof := by rw [hμ.cof_ord]; exact hS
  let g : ↥S → Ordinal.{u} := fun a ↦ (e a.1).1
  refine ⟨e.symm ⟨⨆ a : ↥S, g a + 1,
    Ordinal.iSup_add_one_lt_of_lt_cof hSlt fun a ↦ (e a.1).2⟩, fun α hα ↦ ?_⟩
  rw [← e.lt_iff_lt, e.apply_symm_apply]
  exact Ordinal.lt_iSup_add_one g ⟨α, hα⟩

private noncomputable def ordToTypeSucc {μ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ)
    (α : μ.ord.ToType) : μ.ord.ToType :=
  let e := (Ordinal.ToType.mk (o := μ.ord)).symm
  e.symm ⟨Order.succ (e α).1, by
    rw [Set.mem_Iio, Cardinal.lt_ord, show Order.succ (e α).1 = (e α).1 + 1 from rfl,
      Ordinal.card_add, Ordinal.card_one]
    exact Cardinal.add_lt_of_lt hμ (Cardinal.lt_ord.mp (e α).2)
      (Cardinal.one_lt_aleph0.trans_le hμ)⟩

private lemma lt_ordToTypeSucc {μ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ)
    (α : μ.ord.ToType) : α < ordToTypeSucc hμ α := by
  let e := (Ordinal.ToType.mk (o := μ.ord)).symm
  rw [← e.lt_iff_lt]; change (e α).1 < (e (ordToTypeSucc hμ α)).1
  simp only [ordToTypeSucc, e, OrderIso.apply_symm_apply, Order.lt_succ]

private lemma ordToTypeSucc_le_iff {μ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ)
    {α β : μ.ord.ToType} : ordToTypeSucc hμ α ≤ β ↔ α < β := by
  let e := (Ordinal.ToType.mk (o := μ.ord)).symm
  rw [← e.le_iff_le, ← e.lt_iff_lt]
  change (e (ordToTypeSucc hμ α)).1 ≤ (e β).1 ↔ (e α).1 < (e β).1
  simp only [ordToTypeSucc, e, OrderIso.apply_symm_apply, Order.succ_le_iff]

private lemma mk_iUnion_le_of_card_le {ι α : Type u} {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hι : #ι ≤ κ) {f : ι → Set α} (hf : ∀ i, #(f i) ≤ κ) :
    #(⋃ i, f i) ≤ κ :=
  Cardinal.mk_iUnion_le_sum_mk.trans <|
    ((Cardinal.sum_le_sum _ _ hf).trans_eq (Cardinal.sum_const' _ _)).trans <|
      (mul_le_mul' hι le_rfl).trans_eq (Cardinal.mul_eq_self hκ)

private lemma mk_finset_le_of_aleph0_le {α : Type u} {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hα : #α ≤ κ) : #(Finset α) ≤ κ := by
  rcases finite_or_infinite α with _ | _
  · exact (Cardinal.lt_aleph0_of_finite (Finset α)).le.trans hκ
  · rwa [Cardinal.mk_finset_of_infinite]

private lemma mk_preimage_subtype_le {α : Type u} (A B : Set α) :
    #((Subtype.val : ↥A → α) ⁻¹' B) ≤ #B :=
  Cardinal.mk_le_of_injective (f := fun s : ↥((Subtype.val : ↥A → α) ⁻¹' B) ↦ (⟨s.1.1, s.2⟩ : ↥B))
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun p : ↥B ↦ p.1) h))

private lemma mk_set_card_le_two_pow {α : Type u} {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hα : #α ≤ 2 ^ κ) : #{S : Set α | #S ≤ κ} ≤ 2 ^ κ := by
  classical
  let φ : Option (κ.ord.ToType → α) → Set α
    | none => ∅
    | some f => Set.range f
  have hsub : {S : Set α | #S ≤ κ} ⊆ Set.range φ := fun S hS ↦ by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨none, rfl⟩
    · obtain ⟨i⟩ := (Cardinal.le_def ↥S κ.ord.ToType).mp
        (by simpa [Cardinal.mk_ord_toType] using hS)
      let f : κ.ord.ToType → α := fun t ↦ if h : ∃ s : ↥S, i s = t then h.choose.1 else x₀
      refine ⟨some f, Set.ext fun x ↦ ⟨?_, fun hxS ↦ ?_⟩⟩
      · rintro ⟨t, rfl⟩; dsimp only [f]; split_ifs with h
        · exact h.choose.2
        · exact hx₀
      · refine ⟨i ⟨x, hxS⟩, ?_⟩
        have hex : ∃ s : ↥S, i s = i ⟨x, hxS⟩ := ⟨⟨x, hxS⟩, rfl⟩
        simp only [f, hex, ↓reduceDIte]
        exact congrArg Subtype.val (i.injective hex.choose_spec)
  have h2κ : Cardinal.aleph0 ≤ (2 : Cardinal.{u}) ^ κ := hκ.trans (Cardinal.cantor κ).le
  calc #{S : Set α | #S ≤ κ}
      ≤ #(Option (κ.ord.ToType → α)) :=
        (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_range_le
    _ = (#α) ^ κ + 1 := by simp [Cardinal.mk_option]
    _ ≤ (2 ^ κ) ^ κ + 1 := add_le_add (Cardinal.power_le_power_right hα) le_rfl
    _ = 2 ^ κ := by
        rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]
        exact Cardinal.add_eq_left h2κ (Cardinal.one_le_aleph0.trans h2κ)

private lemma exists_regular_subnbhd {X : Type u} [TopologicalSpace X] [RegularSpace X]
    {x : X} {U : Set X} (hUo : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U :=
  let ⟨V, ⟨hxV, hVo⟩, hcl⟩ := (hasBasis_opens_closure x).mem_iff.mp (hUo.mem_nhds hxU)
  ⟨V, hVo, hxV, hcl⟩

private lemma exists_subcover_subtype_le_hl {X : Type u} [TopologicalSpace X] (S : Set X)
    {U : ↥S → Set X} (hUo : ∀ y, IsOpen (U y)) (hyU : ∀ y, y.1 ∈ U y) :
    ∃ T : Set ↥S, #T ≤ hereditaryLindelofDegree X ∧ ∀ y : ↥S, ∃ z ∈ T, y.1 ∈ U z := by
  let 𝒰 : Set (Set ↥S) := Set.range fun z : ↥S ↦ Subtype.val ⁻¹' U z
  have h𝒰 : 𝒰.IsOpenCover := ⟨by rintro _ ⟨z, rfl⟩; exact (hUo z).preimage continuous_subtype_val,
    by ext z; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
       exact ⟨Subtype.val ⁻¹' U z, ⟨z, rfl⟩, hyU z⟩⟩
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱univ⟩ := lindelofDegree_spec h𝒰
  choose pick hpick using fun W : ↥𝒱 ↦ h𝒱sub W.2
  refine ⟨Set.range pick, Cardinal.mk_range_le.trans
    (h𝒱card.trans (lindelofDegree_subtype_le_hereditaryLindelofDegree S)), fun y ↦ ?_⟩
  obtain ⟨W, hW, hyW⟩ := Set.mem_sUnion.mp (h𝒱univ.symm ▸ Set.mem_univ y)
  have hW' : (Subtype.val ⁻¹' U (pick ⟨W, hW⟩) : Set ↥S) = W := hpick ⟨W, hW⟩
  exact ⟨pick ⟨W, hW⟩, ⟨⟨W, hW⟩, rfl⟩,
    show y ∈ Subtype.val ⁻¹' U (pick ⟨W, hW⟩) by rw [hW']; exact hyW⟩

private lemma ord_le_topologicalSpread_of_isolated {X : Type u} [TopologicalSpace X]
    {μ : Cardinal.{u}} {x : μ.ord.ToType → X}
    (hsep : ∀ α, ∃ W : Set X, IsOpen W ∧ x α ∈ W ∧ ∀ γ, x γ ∈ W → γ = α) :
    μ ≤ topologicalSpread X := by
  have hinj : Function.Injective x := fun α γ heq ↦
    let ⟨_, _, hαW, huniq⟩ := hsep α; (huniq γ (heq.symm ▸ hαW)).symm
  have hdisc : DiscreteTopology ↥(Set.range x) := by
    rw [discreteTopology_subtype_iff_exists_isOpen]
    rintro ⟨_, α, rfl⟩; obtain ⟨W, hWo, hαW, huniq⟩ := hsep α
    exact ⟨W, hWo, hαW, by rintro _ ⟨hγW, γ, rfl⟩; rw [huniq γ hγW]; rfl⟩
  calc μ = #μ.ord.ToType := (Cardinal.mk_ord_toType μ).symm
    _ = #(Set.range x) := (Cardinal.mk_range_eq x hinj).symm
    _ ≤ topologicalSpread X := card_le_topologicalSpread_of_discreteTopology hdisc

private lemma isEmbedding_prod_mk_const {X : Type u} [TopologicalSpace X] (x₀ : X) :
    IsEmbedding (fun x : X ↦ (x, x₀)) :=
  (show Function.LeftInverse (Prod.fst : X × X → X) (fun x : X ↦ (x, x₀)) from
    fun _ ↦ rfl).isEmbedding continuous_fst (continuous_id.prodMk continuous_const)

private lemma isEmbedding_fin_to_nat {X : Type u} [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    IsEmbedding (fun (f : Fin n → X) (k : ℕ) ↦ if h : k < n then f ⟨k, h⟩ else x₀) := by
  let emb : (Fin n → X) → (ℕ → X) := fun f k ↦ if h : k < n then f ⟨k, h⟩ else x₀
  have hli : Function.LeftInverse (fun (g : ℕ → X) (i : Fin n) ↦ g i.1) emb := fun f ↦ by
    ext i; simp [emb, i.2]
  exact hli.isEmbedding (continuous_pi fun i : Fin n ↦ continuous_apply i.1) <|
    continuous_pi fun k ↦
      if h : k < n then by simpa [emb, h] using continuous_apply (⟨k, h⟩ : Fin n)
      else by simpa [emb, h] using continuous_const

private lemma hereditaryDensity_le_of_closure_density_and_tightness {X : Type u}
    [TopologicalSpace X] {κ lam : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) (hκlam : κ ≤ lam)
    (ht : topologicalTightness X ≤ κ)
    (hd : ∀ S : Set X, topologicalDensity ↥(closure S) ≤ lam) :
    hereditaryDensity X ≤ lam := by
  by_contra hlt; push Not at hlt
  have hlam : Cardinal.aleph0 ≤ lam := hκ.trans hκlam
  obtain ⟨x₀, hx₀⟩ := exists_isLeftSeparatedSeq_succ_of_lt_hereditaryDensity hlt
  let e := (Ordinal.ToType.mk (o := (Order.succ lam).ord)).symm
  let x : (Order.succ lam).ord.ToType → X := x₀ ∘ e
  have hx : IsLeftSeparatedSeq x := hx₀.comp_strictMono e.strictMono
  let F : Set X := closure (Set.range x)
  obtain ⟨D, hDd, hDc⟩ := exists_dense_card_eq_topologicalDensity ↥F
  choose B hBsub hBcard hBd using fun d : ↥D ↦ (topologicalTightness_le_iff.mp ht) d.1.2
  let Btot : Set X := ⋃ d : ↥D, B d
  have hBtot_card : #Btot ≤ lam := mk_iUnion_le_of_card_le hlam
    (hDc.trans_le (hd (Set.range x))) fun d ↦ (hBcard d).trans hκlam
  choose idx hidx using fun b : ↥Btot ↦ Set.iUnion_subset hBsub b.2
  obtain ⟨γ, hγ⟩ := exists_gt_of_lt_cof_ord_toType (Cardinal.isRegular_succ hlam)
    ((Cardinal.mk_range_le.trans hBtot_card).trans_lt (Order.lt_succ lam))
  have hBtot_Iio : Btot ⊆ x '' Set.Iio γ := fun b hb ↦
    ⟨idx ⟨b, hb⟩, hγ _ ⟨⟨b, hb⟩, rfl⟩, hidx ⟨b, hb⟩⟩
  have hD_cl : Subtype.val '' D ⊆ closure (x '' Set.Iio γ) := by
    rintro _ ⟨d, hdD, rfl⟩
    exact closure_mono ((Set.subset_iUnion B ⟨d, hdD⟩).trans hBtot_Iio) (hBd ⟨d, hdD⟩)
  have hF_cl : F ⊆ closure (x '' Set.Iio γ) := fun y hyF ↦
    closure_minimal hD_cl isClosed_closure (mem_closure_iff.mpr fun W hWo hyW ↦
      let ⟨z, hzW, hzD⟩ := hDd.inter_open_nonempty (Subtype.val ⁻¹' W)
        (hWo.preimage continuous_subtype_val) ⟨⟨y, hyF⟩, hyW⟩
      ⟨z.1, hzW, z, hzD, rfl⟩)
  exact (isLeftSeparatedSeq_iff_notMem_closure_Iio.mp hx γ) (hF_cl (subset_closure ⟨γ, rfl⟩))

end Helpers

section ScatteredCompacta

/-- Every scattered $T_1$ topological space $X$ satisfies $\#X \le hl(X)$. -/
theorem card_le_hereditaryLindelofDegree_of_isScatteredSpace {X : Type u} [TopologicalSpace X]
    [T1Space X] (hX : IsScatteredSpace X) : #X ≤ hereditaryLindelofDegree X := by
  classical
  let μ : Cardinal.{u} := Order.succ #X
  let I : Type u := μ.ord.ToType
  let step : ∀ α : I, (∀ β : I, β < α → Option (X × Set X)) → Option (X × Set X) := fun α rec ↦
    let P : Set X := {x : X | ∃ β : Set.Iio α, ∃ U : Set X, rec β.1 β.2 = some (x, U)}
    if hne : (Pᶜ : Set X).Nonempty then
      let h := hX Pᶜ hne; some (h.choose, h.choose_spec.2.choose)
    else none
  let seq : I → Option (X × Set X) := wellFounded_lt.fix step
  let prev : I → Set X := fun α ↦ {x : X | ∃ β : Set.Iio α, ∃ U : Set X, seq β.1 = some (x, U)}
  have hseq_eq : ∀ α : I, seq α = step α (fun β _ ↦ seq β) :=
    fun α ↦ WellFounded.fix_eq wellFounded_lt step α
  have hprop : ∀ (α : I) (x : X) (U : Set X), seq α = some (x, U) →
      x ∈ (prev α)ᶜ ∧ IsOpen U ∧ U ∩ (prev α)ᶜ = {x} := fun α x U hα ↦ by
    rw [hseq_eq α] at hα
    change (if hne : ((prev α)ᶜ : Set X).Nonempty then
      some ((hX (prev α)ᶜ hne).choose, (hX (prev α)ᶜ hne).choose_spec.2.choose)
      else none) = some (x, U) at hα
    split_ifs at hα with hne
    rcases Prod.mk.inj (Option.some_injective _ hα) with ⟨rfl, rfl⟩
    exact ⟨(hX (prev α)ᶜ hne).choose_spec.1,
      (hX (prev α)ᶜ hne).choose_spec.2.choose_spec.1,
      (hX (prev α)ᶜ hne).choose_spec.2.choose_spec.2⟩
  let J : Set I := {α : I | (seq α).isSome}
  let pt : ↥J → X := fun α ↦ ((seq α.1).get α.2).1
  let opn : ↥J → Set X := fun α ↦ ((seq α.1).get α.2).2
  have hJseq : ∀ α : ↥J, seq α.1 = some (pt α, opn α) := fun α ↦ (Option.some_get α.2).symm
  have hright : IsRightSeparatedSeq pt := ⟨opn, fun α ↦
    let hp := hprop α.1 (pt α) (opn α) (hJseq α)
    ⟨hp.2.1, (hp.2.2.symm ▸ Set.mem_singleton (pt α)).1⟩, fun α β hlt hmem ↦ by
      have hpα := hprop α.1 (pt α) (opn α) (hJseq α)
      have hpβ := hprop β.1 (pt β) (opn β) (hJseq β)
      have hsub : (prev β.1)ᶜ ⊆ (prev α.1)ᶜ := fun _ hz ⟨γ, U, hγ⟩ ↦
        hz ⟨⟨γ.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp γ.2).trans hlt)⟩, U, hγ⟩
      have hptβ_in : pt β ∈ opn α ∩ (prev α.1)ᶜ := ⟨hmem, hsub hpβ.1⟩
      rw [hpα.2.2, Set.mem_singleton_iff] at hptβ_in
      exact hpβ.1 ⟨⟨α.1, hlt⟩, opn α, hptβ_in ▸ hJseq α⟩⟩
  have hsurj : Function.Surjective pt := fun x ↦ by
    by_contra hxnot
    have hall : ∀ α : I, (seq α).isSome := fun α ↦ by
      have hne : ((prev α)ᶜ : Set X).Nonempty := ⟨x, fun ⟨β, _, hβ⟩ ↦ by
        have hsome : (seq β.1).isSome := by rw [hβ]; rfl
        exact hxnot ⟨⟨β.1, hsome⟩,
          congrArg Prod.fst (Option.some_injective _ ((Option.some_get hsome).trans hβ))⟩⟩
      rw [hseq_eq α]
      change (if h : ((prev α)ᶜ : Set X).Nonempty then
        some ((hX (prev α)ᶜ h).choose, (hX (prev α)ᶜ h).choose_spec.2.choose)
        else none).isSome = true
      simp only [hne, ↓reduceDIte, Option.isSome_some]
    have hinj : Function.Injective (fun α : I ↦ pt ⟨α, hall α⟩) := fun _ _ h ↦
      congrArg Subtype.val (hright.injective h)
    exact not_le_of_gt (Order.lt_succ #X) <|
      (Cardinal.mk_ord_toType μ).symm.trans_le (Cardinal.mk_le_of_injective hinj)
  exact (Cardinal.mk_le_of_surjective hsurj).trans
    (card_le_hereditaryLindelofDegree_of_isRightSeparatedSeq hright)

/-- Monk's equality: every scattered $T_1$ space $K$ satisfies $hl(K) = \#K$. -/
theorem hereditaryLindelofDegree_eq_mk_of_isScatteredSpace {K : Type u} [TopologicalSpace K]
    [T1Space K] (hK : IsScatteredSpace K) :
    hereditaryLindelofDegree K = #K :=
  le_antisymm
    ((hereditaryLindelofDegree_le_networkWeight K).trans (networkWeight_le_mk K))
    (card_le_hereditaryLindelofDegree_of_isScatteredSpace hK)

/-- Monk's equality: every scattered compact Hausdorff space $K$ satisfies $w(K) = \#K$. -/
theorem topologicalWeight_eq_mk_of_isScatteredSpace {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (hK : IsScatteredSpace K) :
    topologicalWeight K = #K :=
  le_antisymm (topologicalWeight_le_mk K) <|
    (card_le_hereditaryLindelofDegree_of_isScatteredSpace hK).trans
      (hereditaryLindelofDegree_le_topologicalWeight K)

/-- Monk's equality: every scattered compact Hausdorff space $K$ satisfies $hl(K) = w(K)$. -/
theorem hereditaryLindelofDegree_eq_topologicalWeight_of_isScatteredSpace {K : Type u}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] (hK : IsScatteredSpace K) :
    hereditaryLindelofDegree K = topologicalWeight K :=
  (hereditaryLindelofDegree_eq_mk_of_isScatteredSpace hK).trans
    (topologicalWeight_eq_mk_of_isScatteredSpace hK).symm

end ScatteredCompacta

section HajnalJuhaszHodel

/-- Hajnal–Juhász bound: for every regular Hausdorff ($T_3$) space $X$,
$hd(X) \le 2^{s(X)}$. -/
theorem hereditaryDensity_le_two_pow_topologicalSpread (X : Type u) [TopologicalSpace X]
    [T3Space X] : hereditaryDensity X ≤ 2 ^ topologicalSpread X := by
  rcases finite_or_infinite X with _ | _
  · have : DiscreteTopology X := inferInstance
    rw [topologicalSpread_eq_card_of_discreteTopology X]
    exact ((hereditaryDensity_le_networkWeight X).trans (networkWeight_le_mk X)).trans
      (Cardinal.cantor #X).le
  · classical
    let κ : Cardinal.{u} := topologicalSpread X
    have hκ : Cardinal.aleph0 ≤ κ := aleph0_le_topologicalSpread X
    by_contra hlt; push Not at hlt
    obtain ⟨z₀, hz₀⟩ := exists_isLeftSeparatedSeq_succ_of_lt_hereditaryDensity hlt
    let T := (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord.ToType
    let e := (Ordinal.ToType.mk (o := (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord)).symm
    let z : T → X := z₀ ∘ e
    obtain ⟨U, hU, hsep⟩ := hz₀.comp_strictMono e.strictMono
    choose V hVo hzV hVcl using fun α ↦ exists_regular_subnbhd (hU α).1 (hU α).2
    let c : T → T → Bool := fun α β ↦ decide (z β ∈ V α)
    obtain ⟨b, f₀, hf₀mono, hf₀col⟩ := Cardinal.erdos_rado_pair_two hκ (by simp [T]) c
    let e₁ := (Ordinal.ToType.mk (o := (Order.succ κ).ord)).symm
    let f : (Order.succ κ).ord.ToType → T := f₀ ∘ e₁
    have hfmono : StrictMono f := hf₀mono.comp e₁.strictMono
    have hfcol : ∀ ⦃ξ η⦄, ξ < η → c (f ξ) (f η) = b := fun _ _ h ↦ hf₀col _ _ (e₁.strictMono h)
    refine not_le_of_gt (Order.lt_succ κ) <|
      ord_le_topologicalSpread_of_isolated (x := z ∘ f) fun ξ ↦ ?_
    cases b
    · refine ⟨V (f ξ), hVo (f ξ), hzV (f ξ), fun η hmem ↦ ?_⟩
      rcases lt_trichotomy η ξ with hlt' | rfl | hgt'
      · exact False.elim (hsep (hfmono hlt') (hVcl (f ξ) (subset_closure hmem)))
      · rfl
      · exact False.elim ((decide_eq_false_iff_not.mp (hfcol hgt')) hmem)
    · have hμ : Cardinal.aleph0 ≤ Order.succ κ := hκ.trans (Order.le_succ κ)
      let ξ' := ordToTypeSucc hμ ξ
      refine ⟨U (f ξ) ∩ (closure (V (f ξ')))ᶜ, (hU (f ξ)).1.inter isClosed_closure.isOpen_compl,
        ⟨(hU (f ξ)).2, fun hcl ↦ hsep (hfmono (lt_ordToTypeSucc hμ ξ)) (hVcl (f ξ') hcl)⟩,
        fun η ⟨hUmem, hVnot⟩ ↦ ?_⟩
      rcases lt_trichotomy η ξ with hlt' | rfl | hgt'
      · exact False.elim (hsep (hfmono hlt') hUmem)
      · rfl
      · rcases eq_or_lt_of_le ((ordToTypeSucc_le_iff hμ).mpr hgt') with rfl | hgt''
        · exact False.elim (hVnot (subset_closure (hzV (f ξ'))))
        · exact False.elim (hVnot (subset_closure (of_decide_eq_true (hfcol hgt''))))

/-- Hajnal–Juhász bound: for every regular Hausdorff ($T_3$) space $X$,
$hl(X) \le 2^{s(X)}$. -/
theorem hereditaryLindelofDegree_le_two_pow_topologicalSpread (X : Type u) [TopologicalSpace X]
    [T3Space X] : hereditaryLindelofDegree X ≤ 2 ^ topologicalSpread X := by
  rcases finite_or_infinite X with _ | _
  · have : DiscreteTopology X := inferInstance
    rw [topologicalSpread_eq_card_of_discreteTopology X]
    exact ((hereditaryLindelofDegree_le_networkWeight X).trans (networkWeight_le_mk X)).trans
      (Cardinal.cantor #X).le
  · classical
    let κ : Cardinal.{u} := topologicalSpread X
    have hκ : Cardinal.aleph0 ≤ κ := aleph0_le_topologicalSpread X
    by_contra hlt; push Not at hlt
    obtain ⟨z₀, hz₀⟩ := exists_isRightSeparatedSeq_succ_of_lt_hereditaryLindelofDegree hlt
    let T := (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord.ToType
    let e := (Ordinal.ToType.mk (o := (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord)).symm
    let z : T → X := z₀ ∘ e
    obtain ⟨U, hU, hsep⟩ := hz₀.comp_strictMono e.strictMono
    choose V hVo hzV hVcl using fun α ↦ exists_regular_subnbhd (hU α).1 (hU α).2
    let c : T → T → Bool := fun α β ↦ decide (z α ∈ V β)
    obtain ⟨b, f₀, hf₀mono, hf₀col⟩ := Cardinal.erdos_rado_pair_two hκ (by simp [T]) c
    let e₁ := (Ordinal.ToType.mk (o := (Order.succ κ).ord)).symm
    let f : (Order.succ κ).ord.ToType → T := f₀ ∘ e₁
    have hfmono : StrictMono f := hf₀mono.comp e₁.strictMono
    have hfcol : ∀ ⦃ξ η⦄, ξ < η → c (f ξ) (f η) = b := fun _ _ h ↦ hf₀col _ _ (e₁.strictMono h)
    have hμ : Cardinal.aleph0 ≤ Order.succ κ := hκ.trans (Order.le_succ κ)
    cases b
    · refine not_le_of_gt (Order.lt_succ κ) <|
        ord_le_topologicalSpread_of_isolated (x := z ∘ f) fun η ↦
          ⟨V (f η), hVo (f η), hzV (f η), fun ξ hmem ↦ ?_⟩
      rcases lt_trichotomy ξ η with hlt' | rfl | hgt'
      · exact False.elim ((decide_eq_false_iff_not.mp (hfcol hlt')) hmem)
      · rfl
      · exact False.elim (hsep (hfmono hgt') (hVcl (f η) (subset_closure hmem)))
    · have hsucc_mono : StrictMono (ordToTypeSucc hμ) := fun _ _ h ↦
        ((ordToTypeSucc_le_iff hμ).mpr h).trans_lt (lt_ordToTypeSucc hμ _)
      refine not_le_of_gt (Order.lt_succ κ) <|
        ord_le_topologicalSpread_of_isolated (x := fun ξ ↦ z (f (ordToTypeSucc hμ ξ))) fun ξ ↦ ?_
      let ξ' := ordToTypeSucc hμ ξ
      refine ⟨U (f ξ') ∩ (closure (V (f ξ)))ᶜ, (hU (f ξ')).1.inter isClosed_closure.isOpen_compl,
        ⟨(hU (f ξ')).2, fun hcl ↦ hsep (hfmono (lt_ordToTypeSucc hμ ξ)) (hVcl (f ξ) hcl)⟩,
        fun ζ ⟨hUmem, hVnot⟩ ↦ ?_⟩
      rcases lt_trichotomy ζ ξ with hlt' | rfl | hgt'
      · rcases eq_or_lt_of_le ((ordToTypeSucc_le_iff hμ).mpr hlt') with heq | hlt''
        · exact False.elim (hVnot (subset_closure (heq ▸ hzV (f ξ))))
        · exact False.elim (hVnot (subset_closure (of_decide_eq_true (hfcol hlt''))))
      · rfl
      · exact False.elim (hsep (hfmono (hsucc_mono hgt')) hUmem)

/-- Hajnal–Juhász–de Groot cardinality bound: for every Hausdorff space $X$,
$\#X \le 2^{hl(X)}$. -/
theorem card_le_two_pow_hereditaryLindelofDegree (X : Type u) [TopologicalSpace X] [T2Space X] :
    #X ≤ 2 ^ hereditaryLindelofDegree X := by
  rcases finite_or_infinite X with _ | _
  · have : DiscreteTopology X := inferInstance
    exact (Cardinal.cantor #X).le.trans <| Cardinal.power_le_power_left two_ne_zero <|
      (topologicalSpread_eq_card_of_discreteTopology X).symm.trans_le
        (topologicalSpread_le_hereditaryLindelofDegree X)
  · classical
    let lam : Cardinal.{u} := hereditaryLindelofDegree X
    have hlam : Cardinal.aleph0 ≤ lam :=
      (aleph0_le_topologicalSpread X).trans (topologicalSpread_le_hereditaryLindelofDegree X)
    have h2lam : Cardinal.aleph0 ≤ (2 : Cardinal.{u}) ^ lam := hlam.trans (Cardinal.cantor lam).le
    have hpseudo : ∀ y : X, ∃ ℱ : Set (Set X), ℱ ⊆ openNhds y ∧ #ℱ ≤ lam ∧ ⋂₀ ℱ = {y} := fun y ↦ by
      choose U V hUo hVo hzU hyV hUV using fun z : ↥({y}ᶜ : Set X) ↦
        t2_separation (show z.1 ≠ y from z.2)
      obtain ⟨T, hTcard, hTcov⟩ := exists_subcover_subtype_le_hl ({y}ᶜ : Set X) hUo hzU
      refine ⟨V '' T, by rintro _ ⟨z, -, rfl⟩; exact ⟨hVo z, hyV z⟩,
        Cardinal.mk_image_le.trans hTcard, Set.Subset.antisymm (fun x hx ↦ ?_) (by
          rintro _ rfl; simp only [Set.mem_sInter]; rintro _ ⟨z, -, rfl⟩; exact hyV z)⟩
      by_contra hxy
      obtain ⟨z, hzT, hxz⟩ := hTcov ⟨x, hxy⟩
      exact Set.disjoint_left.mp (hUV z) hxz (Set.mem_sInter.mp hx (V z) ⟨z, hzT, rfl⟩)
    choose ℱ hℱnhds hℱcard hℱinter using hpseudo
    let I : Type u := (Order.succ lam).ord.ToType
    let pickOut : Set (Set X) → Set X := fun 𝒢 ↦ if h : (⋃₀ 𝒢)ᶜ.Nonempty then {h.choose} else ∅
    let step : ∀ α : I, (∀ β : I, β < α → {S : Set X // #S ≤ 2 ^ lam}) →
        {S : Set X // #S ≤ 2 ^ lam} := fun α rec ↦ by
      let B : Set X := ⋃ β : Set.Iio α, (rec β.1 β.2).1
      have hB : #B ≤ 2 ^ lam := mk_iUnion_le_of_card_le h2lam
        ((mk_Iio_ord_toType_le α).trans (Cardinal.cantor lam).le) fun β ↦ (rec β.1 β.2).2
      let ℋ : Set (Set X) := ⋃ y : ↥B, ℱ y.1
      have hℋ : #ℋ ≤ 2 ^ lam :=
        mk_iUnion_le_of_card_le h2lam hB fun y ↦ (hℱcard y.1).trans (Cardinal.cantor lam).le
      let idx := {𝒢 : Set (Set X) // 𝒢 ⊆ ℋ ∧ #𝒢 ≤ lam}
      have hidx : #idx ≤ 2 ^ lam := by
        have hinj : Function.Injective (fun g : idx ↦ (⟨Subtype.val ⁻¹' g.1,
            (mk_preimage_subtype_le ℋ g.1).trans g.2.2⟩ : {S : Set ↥ℋ // #S ≤ lam})) :=
          fun g₁ g₂ heq ↦ Subtype.ext (Set.ext fun U ↦ by
            have hpre : (Subtype.val ⁻¹' g₁.1 : Set ↥ℋ) = Subtype.val ⁻¹' g₂.1 :=
              congrArg Subtype.val heq
            exact ⟨fun hU ↦ show (⟨U, g₁.2.1 hU⟩ : ↥ℋ) ∈ (Subtype.val ⁻¹' g₂.1 : Set ↥ℋ) from
                hpre ▸ hU,
              fun hU ↦ show (⟨U, g₂.2.1 hU⟩ : ↥ℋ) ∈ (Subtype.val ⁻¹' g₁.1 : Set ↥ℋ) from
                hpre.symm ▸ hU⟩)
        exact (Cardinal.mk_le_of_injective hinj).trans (mk_set_card_le_two_pow hlam hℋ)
      have hC : #(⋃ 𝒢 : idx, pickOut 𝒢.1) ≤ 2 ^ lam :=
        mk_iUnion_le_of_card_le h2lam hidx fun 𝒢 ↦ by
          dsimp only [pickOut]; split_ifs
          · exact Set.subsingleton_singleton.cardinalMk_le_one.trans
              (Cardinal.one_le_aleph0.trans h2lam)
          · simp
      exact ⟨B ∪ ⋃ 𝒢 : idx, pickOut 𝒢.1, (Cardinal.mk_union_le _ _).trans <|
        (add_le_add hB hC).trans_eq (Cardinal.add_eq_self h2lam)⟩
    let A : I → {S : Set X // #S ≤ 2 ^ lam} := wellFounded_lt.fix step
    let Atot : Set X := ⋃ α : I, (A α).1
    have hAtot_card : #Atot ≤ 2 ^ lam := mk_iUnion_le_of_card_le h2lam
      (by rw [Cardinal.mk_ord_toType]; exact Order.succ_le_of_lt (Cardinal.cantor lam))
      fun α ↦ (A α).2
    have hAtot_univ : Atot = Set.univ := Set.eq_univ_iff_forall.mpr fun p ↦ by
      by_contra hp
      have hexU : ∀ y : ↥Atot, ∃ U ∈ ℱ y.1, p ∉ U := fun y ↦ by
        by_contra hall; push Not at hall
        have hp_in : p ∈ ⋂₀ ℱ y.1 := Set.mem_sInter.mpr hall
        rw [hℱinter y.1, Set.mem_singleton_iff] at hp_in; exact hp (hp_in ▸ y.2)
      choose U hUℱ hpU using hexU
      obtain ⟨T, hTcard, hTcov⟩ := exists_subcover_subtype_le_hl Atot
        (fun y ↦ (hℱnhds y.1 (hUℱ y)).1) (fun y ↦ (hℱnhds y.1 (hUℱ y)).2)
      choose idxY hidxY using fun y : ↥T ↦ Set.mem_iUnion.mp y.1.2
      obtain ⟨γ, hγ⟩ := exists_gt_of_lt_cof_ord_toType (Cardinal.isRegular_succ hlam)
        ((Cardinal.mk_range_le.trans hTcard).trans_lt (Order.lt_succ lam))
      let 𝒢 : Set (Set X) := U '' T
      have h𝒢sub : 𝒢 ⊆ ⋃ y : ↥(⋃ β : Set.Iio γ, (A β.1).1), ℱ y.1 := by
        rintro _ ⟨y, hyT, rfl⟩
        exact Set.mem_iUnion.mpr ⟨⟨y.1, Set.mem_iUnion.mpr
          ⟨⟨idxY ⟨y, hyT⟩, hγ _ ⟨⟨y, hyT⟩, rfl⟩⟩, hidxY ⟨y, hyT⟩⟩⟩, hUℱ y⟩
      have hne : (⋃₀ 𝒢)ᶜ.Nonempty := ⟨p, fun ⟨_, ⟨y, _, rfl⟩, hpV⟩ ↦ hpU y hpV⟩
      have hqAtot : hne.choose ∈ Atot := Set.mem_iUnion.mpr ⟨γ, by
        have hAγ : A γ = step γ (fun β _ ↦ A β) := WellFounded.fix_eq wellFounded_lt step γ
        rw [hAγ]
        refine Or.inr (Set.mem_iUnion.mpr
          ⟨⟨𝒢, h𝒢sub, Cardinal.mk_image_le.trans hTcard⟩, ?_⟩)
        simp only [pickOut, hne, ↓reduceDIte, Set.mem_singleton_iff]⟩
      obtain ⟨z, hzT, hqz⟩ := hTcov ⟨hne.choose, hqAtot⟩
      exact hne.choose_spec (Set.mem_sUnion.mpr ⟨U z, ⟨z, hzT, rfl⟩, hqz⟩)
    simpa [hAtot_univ] using hAtot_card

/-- For every compact Hausdorff space $K$, the tightness is at most the spread:
$t(K) \le s(K)$. -/
theorem topologicalTightness_le_topologicalSpread (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] : topologicalTightness K ≤ topologicalSpread K := by
  rcases isEmpty_or_nonempty K with _ | _
  · simp
  · rcases finite_or_infinite K with _ | _
    · have : DiscreteTopology K := inferInstance
      rw [topologicalSpread_eq_card_of_discreteTopology K, topologicalTightness_le_iff]
      intro A x hx; rw [closure_discrete] at hx
      exact ⟨{x}, Set.singleton_subset_iff.mpr hx,
        Set.subsingleton_singleton.cardinalMk_le_one.trans
          (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero K)), subset_closure rfl⟩
    · classical
      let κ : Cardinal.{u} := topologicalSpread K
      have hκ : Cardinal.aleph0 ≤ κ := aleph0_le_topologicalSpread K
      rw [topologicalTightness_le_iff]
      intro A p hpA
      let F : Set K := ⋃ B : {B : Set K // B ⊆ A ∧ #B ≤ κ}, closure B.1
      by_contra hnot
      have hpF : p ∉ F := fun hmem ↦
        let ⟨B, hBp⟩ := Set.mem_iUnion.mp hmem; hnot ⟨B.1, B.2.1, B.2.2, hBp⟩
      have hAF : A ⊆ F := fun a ha ↦ Set.mem_iUnion.mpr
        ⟨⟨{a}, Set.singleton_subset_iff.mpr ha,
          Set.subsingleton_singleton.cardinalMk_le_one.trans (Cardinal.one_le_aleph0.trans hκ)⟩,
          subset_closure rfl⟩
      have hpclF : p ∈ closure F := closure_mono hAF hpA
      have hFclosed : ∀ C : Set K, C ⊆ F → #C ≤ κ → closure C ⊆ F := fun C hCF hCcard ↦ by
        choose B hBC using fun c : ↥C ↦ Set.mem_iUnion.mp (hCF c.2)
        have hCsub : C ⊆ closure (⋃ c' : ↥C, (B c').1) := fun c hc ↦
          closure_mono (Set.subset_iUnion (fun c' : ↥C ↦ (B c').1) ⟨c, hc⟩) (hBC ⟨c, hc⟩)
        exact (closure_minimal hCsub isClosed_closure).trans
          (Set.subset_iUnion (fun S : {B : Set K // B ⊆ A ∧ #B ≤ κ} ↦ closure S.1)
            ⟨⋃ c : ↥C, (B c).1, Set.iUnion_subset fun c ↦ (B c).2.1,
              mk_iUnion_le_of_card_le hκ hCcard fun c ↦ (B c).2.2⟩)
      let μ : Cardinal.{u} := Order.succ κ
      let I : Type u := μ.ord.ToType
      have hstep : ∀ (α : I) (rec : ∀ β : I, β < α → ↥F × ↥(openNhds p)),
          ∃ q : ↥F × ↥(openNhds p),
            Disjoint (closure q.2.1) (closure (Set.range fun β : Set.Iio α ↦ (rec β.1 β.2).1.1)) ∧
            q.1.1 ∈ closure q.2.1 ∧
            ∀ β : Set.Iio α, q.1.1 ∈ closure (rec β.1 β.2).2.1 := fun α rec ↦ by
        let E : Set K := Set.range fun β : Set.Iio α ↦ (rec β.1 β.2).1.1
        have hpE : p ∉ closure E := fun hmem ↦ hpF (hFclosed E
          (by rintro _ ⟨β, rfl⟩; exact (rec β.1 β.2).1.2)
          (Cardinal.mk_range_le.trans (mk_Iio_ord_toType_le α)) hmem)
        obtain ⟨U, hUo, hpU, hclU⟩ := exists_regular_subnbhd isClosed_closure.isOpen_compl hpE
        let J : Option (Set.Iio α) → ↥(openNhds p)
          | none => ⟨U, hUo, hpU⟩
          | some β => (rec β.1 β.2).2
        have hJcard : #(Option (Set.Iio α)) ≤ κ := by
          rw [Cardinal.mk_option]
          exact (add_le_add (mk_Iio_ord_toType_le α) le_rfl).trans_eq
            (Cardinal.add_eq_left hκ (Cardinal.one_le_aleph0.trans hκ))
        have hfin : ∀ S : Finset (Option (Set.Iio α)), ∃ y ∈ F, ∀ o ∈ S, y ∈ (J o).1 := fun S ↦
          let ⟨y, hyS, hyF⟩ := mem_closure_iff.mp hpclF _
            (isOpen_biInter_finset fun o _ ↦ (J o).2.1) (Set.mem_iInter₂.mpr fun o _ ↦ (J o).2.2)
          ⟨y, hyF, fun o hoS ↦ Set.mem_iInter₂.mp hyS o hoS⟩
        choose y hyF hyS using hfin
        let C : Set K := Set.range y
        have hCclF : closure C ⊆ F := hFclosed C (by rintro _ ⟨S, rfl⟩; exact hyF S)
          (Cardinal.mk_range_le.trans (mk_finset_le_of_aleph0_le hκ hJcard))
        obtain ⟨x, hxC, hxInter⟩ := isClosed_closure.isCompact.inter_iInter_nonempty
          (fun o : Option (Set.Iio α) ↦ closure (J o).1) (fun _ ↦ isClosed_closure) fun S ↦
            ⟨y S, subset_closure (show y S ∈ C from ⟨S, rfl⟩),
              Set.mem_iInter₂.mpr fun o hoS ↦ subset_closure (hyS S o hoS)⟩
        exact ⟨(⟨x, hCclF hxC⟩, ⟨U, hUo, hpU⟩),
          Set.disjoint_left.mpr fun _ hzU hzE ↦ hclU hzU hzE,
          Set.mem_iInter.mp hxInter none, fun β ↦ Set.mem_iInter.mp hxInter (some β)⟩
      let seq : I → ↥F × ↥(openNhds p) := wellFounded_lt.fix fun α rec ↦ (hstep α rec).choose
      have hspec : ∀ α : I,
          Disjoint (closure (seq α).2.1)
            (closure (Set.range fun β : Set.Iio α ↦ (seq β.1).1.1)) ∧
          (seq α).1.1 ∈ closure (seq α).2.1 ∧
          ∀ β : Set.Iio α, (seq α).1.1 ∈ closure (seq β.1).2.1 := fun α ↦ by
        have heq : seq α = (hstep α fun β _ ↦ seq β).choose := WellFounded.fix_eq _ _ α
        simpa only [heq] using (hstep α fun β _ ↦ seq β).choose_spec
      have hμ : Cardinal.aleph0 ≤ μ := hκ.trans (Order.le_succ κ)
      refine not_le_of_gt (Order.lt_succ κ) <|
        ord_le_topologicalSpread_of_isolated (x := fun α : I ↦ (seq α).1.1) fun α ↦ ?_
      let α' : I := ordToTypeSucc hμ α
      refine ⟨(closure (Set.range fun β : Set.Iio α ↦ (seq β.1).1.1))ᶜ ∩
          (closure (seq α').2.1)ᶜ,
        isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl,
        ⟨fun hm ↦ Set.disjoint_left.mp (hspec α).1 (hspec α).2.1 hm,
          fun hm ↦ Set.disjoint_left.mp (hspec α').1 hm
            (subset_closure ⟨⟨α, lt_ordToTypeSucc hμ α⟩, rfl⟩)⟩, fun γ ⟨hγE, hγU⟩ ↦ ?_⟩
      rcases lt_trichotomy γ α with hlt | rfl | hgt
      · exact False.elim (hγE (subset_closure ⟨⟨γ, hlt⟩, rfl⟩))
      · rfl
      · rcases eq_or_lt_of_le ((ordToTypeSucc_le_iff hμ).mpr hgt) with rfl | hgt'
        · exact False.elim (hγU (hspec α').2.1)
        · exact False.elim (hγU ((hspec γ).2.2 ⟨α', hgt'⟩))

/-- For every compact Hausdorff space $K$, $t(K) \le \max(\aleph_0, s(K))$. -/
theorem topologicalTightness_le_max_aleph0_topologicalSpread (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] :
    topologicalTightness K ≤ max Cardinal.aleph0 (topologicalSpread K) :=
  (topologicalTightness_le_topologicalSpread K).trans (le_max_right _ _)

/-- Hodel's weight bound: for every compact Hausdorff space $K$, $w(K) \le 2^{s(K)}$. -/
theorem topologicalWeight_le_two_pow_topologicalSpread (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] : topologicalWeight K ≤ 2 ^ topologicalSpread K := by
  rcases finite_or_infinite K with _ | _
  · have : DiscreteTopology K := inferInstance
    rw [topologicalSpread_eq_card_of_discreteTopology K]
    exact (topologicalWeight_le_mk K).trans (Cardinal.cantor #K).le
  · let κ : Cardinal.{u} := topologicalSpread K
    have hκ : Cardinal.aleph0 ≤ κ := aleph0_le_topologicalSpread K
    have hd : topologicalDensity K ≤ 2 ^ κ :=
      (topologicalDensity_le_hereditaryDensity K).trans
        (hereditaryDensity_le_two_pow_topologicalSpread K)
    obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity K
    have ht : topologicalTightness K ≤ κ := topologicalTightness_le_topologicalSpread K
    let 𝒩 : Set (Set K) := Set.range fun S : {S : Set ↥D // #S ≤ κ} ↦ closure (Subtype.val '' S.1)
    have h𝒩net : IsTopologicalNetwork 𝒩 := isTopologicalNetwork_iff.mpr fun U hUo x hxU ↦ by
      obtain ⟨V, hVo, hxV, hVcl⟩ := exists_regular_subnbhd hUo hxU
      have hxVD : x ∈ closure (V ∩ D) := mem_closure_iff.mpr fun W hWo hxW ↦
        let ⟨y, ⟨hyW, hyV⟩, hyD⟩ :=
          hDdense.inter_open_nonempty (W ∩ V) (hWo.inter hVo) ⟨x, hxW, hxV⟩
        ⟨y, hyW, hyV, hyD⟩
      obtain ⟨B, hBsub, hBcard, hxB⟩ := (topologicalTightness_le_iff.mp ht) hxVD
      let S : Set ↥D := Subtype.val ⁻¹' B
      have hSeq : Subtype.val '' S = B := Set.ext fun y ↦ by
        simp only [S, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, hyB⟩ ↦ hyB, fun hyB ↦ ⟨(hBsub hyB).2, hyB⟩⟩
      exact ⟨closure (Subtype.val '' S),
        ⟨⟨S, (mk_preimage_subtype_le D B).trans hBcard⟩, rfl⟩, hSeq.symm ▸ hxB,
        hSeq.symm ▸ (closure_mono (hBsub.trans Set.inter_subset_left)).trans hVcl⟩
    rw [topologicalWeight_eq_networkWeight K]
    exact (networkWeight_le_of_isTopologicalNetwork h𝒩net).trans <|
      Cardinal.mk_range_le.trans (mk_set_card_le_two_pow hκ (hDcard.trans_le hd))

end HajnalJuhaszHodel

section Sapirovskii

/-- Šapirovskiĭ's open-family reduction lemma: in any topological space $X$ with $s(X) \le \kappa$,
every open family $\mathcal{U}$ admits $\mathcal{V} \subseteq \mathcal{U}$ and
$B \subseteq \bigcup \mathcal{U}$ with $\#\mathcal{V} \le \kappa$, $\#B \le \kappa$, and
$\bigcup \mathcal{U} \subseteq (\bigcup \mathcal{V}) \cup \overline{B}$. -/
theorem exists_sUnion_subset_closure_of_topologicalSpread_le {X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} (hs : topologicalSpread X ≤ κ) {𝒰 : Set (Set X)}
    (hUo : ∀ U ∈ 𝒰, IsOpen U) :
    ∃ (𝒱 : Set (Set X)) (B : Set X),
      𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ κ ∧ B ⊆ ⋃₀ 𝒰 ∧ #B ≤ κ ∧ ⋃₀ 𝒰 ⊆ (⋃₀ 𝒱) ∪ closure B := by
  classical
  by_contra hnot; push Not at hnot
  let I : Type u := (Order.succ κ).ord.ToType
  have hstep : ∀ (α : I) (rec : ∀ β : I, β < α → ↥(⋃₀ 𝒰) × ↥𝒰),
      ∃ p : ↥(⋃₀ 𝒰) × ↥𝒰, p.1.1 ∈ p.2.1 ∧
        (∀ β : Set.Iio α, p.1.1 ∉ (rec β.1 β.2).2.1) ∧
        p.1.1 ∉ closure (Set.range fun β : Set.Iio α ↦ (rec β.1 β.2).1.1) := fun α rec ↦ by
    obtain ⟨x, hxU, hxnot⟩ := Set.not_subset.mp <| hnot
      (Set.range fun β : Set.Iio α ↦ (rec β.1 β.2).2.1)
      (Set.range fun β : Set.Iio α ↦ (rec β.1 β.2).1.1)
      (by rintro _ ⟨β, rfl⟩; exact (rec β.1 β.2).2.2)
      (Cardinal.mk_range_le.trans (mk_Iio_ord_toType_le α))
      (by rintro _ ⟨β, rfl⟩; exact (rec β.1 β.2).1.2)
      (Cardinal.mk_range_le.trans (mk_Iio_ord_toType_le α))
    rw [Set.mem_union, not_or] at hxnot
    obtain ⟨U, hU𝒰, hx_in_U⟩ := Set.mem_sUnion.mp hxU
    exact ⟨(⟨x, hxU⟩, ⟨U, hU𝒰⟩), hx_in_U,
      fun β hmem ↦ hxnot.1 (Set.mem_sUnion.mpr ⟨_, ⟨β, rfl⟩, hmem⟩), hxnot.2⟩
  let seq : I → ↥(⋃₀ 𝒰) × ↥𝒰 := wellFounded_lt.fix fun α rec ↦ (hstep α rec).choose
  let x : I → X := fun α ↦ (seq α).1.1
  let U : I → Set X := fun α ↦ (seq α).2.1
  have hspec : ∀ α : I, IsOpen (U α) ∧ x α ∈ U α ∧
      (∀ β : Set.Iio α, x α ∉ U β.1) ∧
      x α ∉ closure (Set.range fun β : Set.Iio α ↦ x β.1) := fun α ↦ by
    have heq : seq α = (hstep α fun β _ ↦ seq β).choose := WellFounded.fix_eq _ _ α
    have hsp := (hstep α fun β _ ↦ seq β).choose_spec
    exact ⟨hUo (U α) (seq α).2.2, by simpa only [x, U, heq] using hsp.1,
      fun β ↦ by simpa only [x, U, heq] using hsp.2.1 β, by simpa only [x, heq] using hsp.2.2⟩
  refine not_le_of_gt (Order.lt_succ κ) <|
    (ord_le_topologicalSpread_of_isolated (x := x) fun α ↦
      ⟨U α ∩ (closure (Set.range fun β : Set.Iio α ↦ x β.1))ᶜ,
        (hspec α).1.inter isClosed_closure.isOpen_compl, ⟨(hspec α).2.1, (hspec α).2.2.2⟩,
        fun γ ⟨hxUα, hxnot⟩ ↦ ?_⟩).trans hs
  rcases lt_trichotomy γ α with hlt | rfl | hgt
  · exact False.elim (hxnot (subset_closure ⟨⟨γ, hlt⟩, rfl⟩))
  · rfl
  · exact False.elim ((hspec γ).2.2.1 ⟨α, hgt⟩ hxUα)

private lemma exists_sapirovskii_density_step {F : Type u} [TopologicalSpace F] [RegularSpace F]
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) (hs : topologicalSpread F ≤ κ)
    (A : Set F) (𝒲 : Set (Set F)) (h𝒲 : #𝒲 ≤ κ) :
    ∃ (D : Set F) (𝒱 : Set (Set F)),
      #D ≤ κ ∧ #𝒱 ≤ κ ∧
      (∀ V ∈ 𝒱, IsOpen V ∧ Disjoint (closure V) (closure A)) ∧
      (closure A)ᶜ ⊆ (⋃₀ 𝒱) ∪ closure D ∧
      ∀ S : Finset ↥𝒲, (⋂ V ∈ S, V.1).Nonempty → ∃ z ∈ D, ∀ V ∈ S, z ∈ V.1 := by
  classical
  let 𝒰 : Set (Set F) := {U : Set F | IsOpen U ∧ Disjoint (closure U) (closure A)}
  have h𝒰_eq : ⋃₀ 𝒰 = (closure A)ᶜ := Set.Subset.antisymm
    (fun _ ⟨_, hU, hxU⟩ hxA ↦ Set.disjoint_left.mp hU.2 (subset_closure hxU) hxA) fun _ hxnot ↦
      let ⟨U, hUo, hxU, hclU⟩ := exists_regular_subnbhd isClosed_closure.isOpen_compl hxnot
      ⟨U, ⟨hUo, Set.disjoint_left.mpr fun _ hzU hzA ↦ hclU hzU hzA⟩, hxU⟩
  obtain ⟨𝒱, B, h𝒱sub, h𝒱card, -, hBcard, hcov⟩ :=
    exists_sUnion_subset_closure_of_topologicalSpread_le hs (𝒰 := 𝒰) fun _ hU ↦ hU.1
  let pick : Finset ↥𝒲 → Set F := fun S ↦
    if hne : (⋂ V ∈ S, V.1).Nonempty then {hne.choose} else ∅
  have hZcard : #(⋃ S : Finset ↥𝒲, pick S) ≤ κ :=
    mk_iUnion_le_of_card_le hκ (mk_finset_le_of_aleph0_le hκ h𝒲) fun S ↦ by
      dsimp only [pick]; split_ifs
      · exact Set.subsingleton_singleton.cardinalMk_le_one.trans (Cardinal.one_le_aleph0.trans hκ)
      · simp
  refine ⟨B ∪ ⋃ S : Finset ↥𝒲, pick S, 𝒱,
    ((Cardinal.mk_union_le _ _).trans (add_le_add hBcard hZcard)).trans_eq
      (Cardinal.add_eq_self hκ), h𝒱card, fun V hV ↦ h𝒱sub hV,
    h𝒰_eq ▸ hcov.trans (Set.union_subset_union_right _ (closure_mono Set.subset_union_left)),
    fun S hne ↦ ⟨hne.choose, Or.inr (Set.mem_iUnion.mpr ⟨S, by
      simp only [pick, hne, ↓reduceDIte, Set.mem_singleton_iff]⟩),
      fun V hVS ↦ Set.mem_iInter₂.mp hne.choose_spec V hVS⟩⟩

private lemma compact_topologicalDensity_le_succ_of_spread_le {F : Type u} [TopologicalSpace F]
    [CompactSpace F] [T2Space F] {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hs : topologicalSpread F ≤ κ) : topologicalDensity F ≤ Order.succ κ := by
  classical
  have ht : topologicalTightness F ≤ κ := (topologicalTightness_le_topologicalSpread F).trans hs
  let μ : Cardinal.{u} := Order.succ κ
  let I : Type u := μ.ord.ToType
  have hμ_reg : μ.IsRegular := Cardinal.isRegular_succ hκ
  let Pair := {p : Set F × Set (Set F) // #p.1 ≤ κ ∧ #p.2 ≤ κ}
  let nxt : ∀ α : I, (∀ β : I, β < α → Pair) → Pair := fun α rec ↦
    let Aα : Set F := ⋃ β : Set.Iio α, (rec β.1 β.2).1.1
    let Wα : Set (Set F) := ⋃ β : Set.Iio α, (rec β.1 β.2).1.2
    have hW : #Wα ≤ κ :=
      mk_iUnion_le_of_card_le hκ (mk_Iio_ord_toType_le α) fun β ↦ (rec β.1 β.2).2.2
    let hex := exists_sapirovskii_density_step hκ hs Aα Wα hW
    ⟨(hex.choose, hex.choose_spec.choose),
      hex.choose_spec.choose_spec.1, hex.choose_spec.choose_spec.2.1⟩
  let seq : I → Pair := wellFounded_lt.fix nxt
  let AOf : I → Set F := fun α ↦ ⋃ β : Set.Iio α, (seq β.1).1.1
  let WOf : I → Set (Set F) := fun α ↦ ⋃ β : Set.Iio α, (seq β.1).1.2
  have hspec : ∀ α : I,
      (∀ V ∈ (seq α).1.2, IsOpen V ∧ Disjoint (closure V) (closure (AOf α))) ∧
      (closure (AOf α))ᶜ ⊆ (⋃₀ (seq α).1.2) ∪ closure (seq α).1.1 ∧
      ∀ S : Finset ↥(WOf α), (⋂ V ∈ S, V.1).Nonempty →
        ∃ z ∈ (seq α).1.1, ∀ V ∈ S, z ∈ V.1 := fun α ↦ by
    have hW : #(WOf α) ≤ κ :=
      mk_iUnion_le_of_card_le hκ (mk_Iio_ord_toType_le α) fun β ↦ (seq β.1).2.2
    have heq : seq α = nxt α (fun β _ ↦ seq β) := WellFounded.fix_eq _ _ α
    let hex := exists_sapirovskii_density_step hκ hs (AOf α) (WOf α) hW
    have hsp := hex.choose_spec.choose_spec
    have h1 : (seq α).1.1 = hex.choose := congrArg (fun p : Pair ↦ p.1.1) heq
    have h2 : (seq α).1.2 = hex.choose_spec.choose := congrArg (fun p : Pair ↦ p.1.2) heq
    exact ⟨h2 ▸ hsp.2.2.1, h1 ▸ h2 ▸ hsp.2.2.2.1, fun S hne ↦ h1 ▸ hsp.2.2.2.2 S hne⟩
  let D : Set F := ⋃ α : I, (seq α).1.1
  have hD_card : #D ≤ μ :=
    mk_iUnion_le_of_card_le (hκ.trans (Order.le_succ κ)) (by rw [Cardinal.mk_ord_toType])
      fun α ↦ (seq α).2.1.trans (Order.le_succ κ)
  have hD_dense : Dense D := dense_iff_closure_eq.mpr <| by
    by_contra hne_univ
    obtain ⟨p, hp⟩ : ((closure D)ᶜ : Set F).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ hne_univ (Set.compl_empty_iff.mp h)
    have hexV : ∀ α : I, ∃ V ∈ (seq α).1.2, p ∈ V := fun α ↦ by
      have hpA : p ∈ (closure (AOf α))ᶜ := fun hm ↦
        hp (closure_mono (Set.iUnion_subset fun β : Set.Iio α ↦
          Set.subset_iUnion (fun γ ↦ (seq γ).1.1) β.1) hm)
      rcases (hspec α).2.1 hpA with hpV | hpDα
      · exact Set.mem_sUnion.mp hpV
      · exact False.elim (hp (closure_mono (Set.subset_iUnion (fun γ ↦ (seq γ).1.1) α) hpDα))
    choose VOf hVOf hpV using hexV
    have hclD_union : closure D ⊆ ⋃ α : I, closure (AOf α) := fun y hycl ↦ by
      obtain ⟨E, hED, hEcard, hyE⟩ := (topologicalTightness_le_iff.mp ht) hycl
      choose βOf hβOf using fun e : ↥E ↦ Set.mem_iUnion.mp (hED e.2)
      obtain ⟨α₁, hα₁⟩ := exists_gt_of_lt_cof_ord_toType hμ_reg
        ((Cardinal.mk_range_le.trans hEcard).trans_lt (Order.lt_succ κ))
      exact Set.mem_iUnion.mpr ⟨α₁, closure_mono (fun e heE ↦
        Set.mem_iUnion.mpr ⟨⟨βOf ⟨e, heE⟩, hα₁ _ ⟨⟨e, heE⟩, rfl⟩⟩, hβOf ⟨e, heE⟩⟩) hyE⟩
    have hfip : ∀ F₀ : Finset I, (closure D ∩ ⋂ α ∈ F₀, closure (VOf α)).Nonempty := fun F₀ ↦ by
      obtain ⟨γ₁, hγ₁⟩ := exists_gt_of_lt_cof_ord_toType hμ_reg
        ((Cardinal.lt_aleph0_of_finite (F₀ : Set I)).trans_le (hκ.trans (Order.le_succ κ)))
      have hmemW : ∀ a : {α // α ∈ F₀}, VOf a.1 ∈ WOf γ₁ := fun a ↦
        Set.mem_iUnion.mpr ⟨⟨a.1, hγ₁ a.1 a.2⟩, hVOf a.1⟩
      let S : Finset ↥(WOf γ₁) := F₀.attach.image fun a ↦ ⟨VOf a.1, hmemW a⟩
      obtain ⟨z, hzDγ, hzS⟩ := (hspec γ₁).2.2 S ⟨p, Set.mem_iInter₂.mpr fun _ hVS ↦ by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hVS; exact hpV a.1⟩
      exact ⟨z, subset_closure (Set.mem_iUnion.mpr ⟨γ₁, hzDγ⟩),
        Set.mem_iInter₂.mpr fun α hαF₀ ↦ subset_closure <|
          hzS ⟨VOf α, hmemW ⟨α, hαF₀⟩⟩
            (Finset.mem_image_of_mem _ (Finset.mem_attach F₀ ⟨α, hαF₀⟩))⟩
    obtain ⟨yStar, hyD, hyInter⟩ := isClosed_closure.isCompact.inter_iInter_nonempty
      (fun α : I ↦ closure (VOf α)) (fun _ ↦ isClosed_closure) hfip
    obtain ⟨αStar, hyAStar⟩ := Set.mem_iUnion.mp (hclD_union hyD)
    exact Set.disjoint_left.mp ((hspec αStar).1 (VOf αStar) (hVOf αStar)).2
      (Set.mem_iInter.mp hyInter αStar) hyAStar
  exact (topologicalDensity_le_card_of_dense hD_dense).trans hD_card

/-- Šapirovskiĭ's compact density theorem: for every compact Hausdorff space $K$,
$d(K) \le s(K)^+$. -/
theorem topologicalDensity_le_succ_topologicalSpread (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] : topologicalDensity K ≤ Order.succ (topologicalSpread K) := by
  rcases finite_or_infinite K with _ | _
  · have : DiscreteTopology K := inferInstance
    rw [topologicalSpread_eq_card_of_discreteTopology K]
    exact ((topologicalDensity_le_networkWeight K).trans (networkWeight_le_mk K)).trans
      (Order.le_succ #K)
  · exact compact_topologicalDensity_le_succ_of_spread_le (aleph0_le_topologicalSpread K) le_rfl

/-- Šapirovskiĭ's compact hereditary-density theorem: for every compact Hausdorff space $K$,
$hd(K) \le s(K)^+$. -/
theorem hereditaryDensity_le_succ_topologicalSpread (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] : hereditaryDensity K ≤ Order.succ (topologicalSpread K) := by
  rcases finite_or_infinite K with _ | _
  · have : DiscreteTopology K := inferInstance
    rw [topologicalSpread_eq_card_of_discreteTopology K]
    exact ((hereditaryDensity_le_networkWeight K).trans (networkWeight_le_mk K)).trans
      (Order.le_succ #K)
  · have hκ : Cardinal.aleph0 ≤ topologicalSpread K := aleph0_le_topologicalSpread K
    refine hereditaryDensity_le_of_closure_density_and_tightness hκ (Order.le_succ _)
      (topologicalTightness_le_topologicalSpread K) fun S ↦ ?_
    have : CompactSpace ↥(closure S) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    exact compact_topologicalDensity_le_succ_of_spread_le hκ
      (topologicalSpread_subtype_le K (closure S))

end Sapirovskii

section JuhaszSzentmiklossy

private lemma exists_closed_large_weight_subspace_of_lt_density {F : Type u} [TopologicalSpace F]
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) (hsF : topologicalSpread F ≤ κ)
    (hlt : κ < topologicalDensity F) :
    ∃ C : Set F, IsClosed C ∧ κ < topologicalDensity ↥C ∧
      ∀ W : Set F, IsOpen W → (W ∩ C).Nonempty → κ < topologicalWeight ↥(closure (W ∩ C)) := by
  classical
  let Fam : Set (Set (Set F)) :=
    {ℳ | (∀ V ∈ ℳ, IsOpen V ∧ V.Nonempty ∧ topologicalWeight ↥V ≤ κ) ∧ ℳ.PairwiseDisjoint id}
  obtain ⟨ℳ, hℳmem, hℳmax⟩ := zorn_subset Fam fun c hc hch ↦ by
    refine ⟨⋃₀ c, ⟨fun V hV ↦ ?_, fun U hU V hV hne ↦ ?_⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hsc, hVs⟩ := Set.mem_sUnion.mp hV; exact (hc hsc).1 V hVs
    · obtain ⟨s₁, hs₁c, hUs₁⟩ := Set.mem_sUnion.mp hU
      obtain ⟨s₂, hs₂c, hVs₂⟩ := Set.mem_sUnion.mp hV
      rcases hch.total hs₁c hs₂c with h12 | h21
      · exact (hc hs₂c).2 (h12 hUs₁) hVs₂ hne
      · exact (hc hs₁c).2 hUs₁ (h21 hVs₂) hne
  have hℳcard : #ℳ ≤ κ :=
    (card_le_cellularity_of_isCellularFamily
      ⟨fun _ hV ↦ ⟨(hℳmem.1 _ hV).1, (hℳmem.1 _ hV).2.1⟩, hℳmem.2⟩).trans
      ((cellularity_le_topologicalSpread F).trans hsF)
  let U₀ : Set F := ⋃₀ ℳ
  choose DV hDVd hDVc using fun V : ↥ℳ ↦ exists_dense_card_eq_topologicalDensity ↥V.1
  let D₀ : Set F := ⋃ V : ↥ℳ, Subtype.val '' DV V
  have hD₀card : #D₀ ≤ κ := mk_iUnion_le_of_card_le hκ hℳcard fun V ↦
    Cardinal.mk_image_le.trans <| (hDVc V).trans_le <|
      ((topologicalDensity_le_networkWeight ↥V.1).trans
        (networkWeight_le_topologicalWeight ↥V.1)).trans (hℳmem.1 V.1 V.2).2.2
  have hU₀sub : U₀ ⊆ closure D₀ := fun x ⟨V, hVℳ, hxV⟩ ↦ mem_closure_iff.mpr fun W hWo hxW ↦
    let ⟨y, hyW, hyD⟩ := (hDVd ⟨V, hVℳ⟩).inter_open_nonempty (Subtype.val ⁻¹' W)
      (hWo.preimage continuous_subtype_val) ⟨⟨x, hxV⟩, hxW⟩
    ⟨y.1, hyW, Set.mem_iUnion.mpr ⟨⟨V, hVℳ⟩, y, hyD, rfl⟩⟩
  let C : Set F := closure ((closure U₀)ᶜ)
  refine ⟨C, isClosed_closure, ?_, fun W hWo ⟨z, hzW, hzC⟩ ↦ ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨D₁, hD₁d, hD₁c⟩ := exists_dense_card_eq_topologicalDensity ↥C
    let Dtot : Set F := D₀ ∪ Subtype.val '' D₁
    have hD_card : #Dtot ≤ κ := ((Cardinal.mk_union_le _ _).trans
      (add_le_add hD₀card (Cardinal.mk_image_le.trans (hD₁c.trans_le hle)))).trans_eq
      (Cardinal.add_eq_self hκ)
    have hD_dense : Dense Dtot := dense_iff_closure_eq.mpr <| Set.eq_univ_iff_forall.mpr fun x ↦ by
      rw [closure_union]
      by_cases hx : x ∈ closure U₀
      · exact Or.inl (closure_minimal hU₀sub isClosed_closure hx)
      · exact Or.inr <| mem_closure_iff.mpr fun W hWo hxW ↦
          let ⟨y, hyW, hyD⟩ := hD₁d.inter_open_nonempty (Subtype.val ⁻¹' W)
            (hWo.preimage continuous_subtype_val) ⟨⟨x, subset_closure hx⟩, hxW⟩
          ⟨y.1, hyW, y, hyD, rfl⟩
    exact not_le_of_gt hlt ((topologicalDensity_le_card_of_dense hD_dense).trans hD_card)
  · obtain ⟨w, hwW, hwU₀⟩ := mem_closure_iff.mp hzC W hWo hzW
    let V : Set F := W ∩ (closure U₀)ᶜ
    have hVdisj : ∀ M ∈ ℳ, Disjoint V M := fun M hM ↦
      Set.disjoint_left.mpr fun _ hyV hyM ↦ hyV.2 (subset_closure (Set.subset_sUnion_of_mem hM hyM))
    have hVnot : V ∉ ℳ := fun hVℳ ↦ Set.disjoint_left.mp (hVdisj V hVℳ) ⟨hwW, hwU₀⟩ ⟨hwW, hwU₀⟩
    have hVwt : κ < topologicalWeight ↥V := by
      by_contra hVle; push Not at hVle
      have hins : insert V ℳ ∈ Fam :=
        ⟨fun U hU ↦ (Set.mem_insert_iff.mp hU).elim
            (fun h ↦ h ▸ ⟨hWo.inter isClosed_closure.isOpen_compl, ⟨w, hwW, hwU₀⟩, hVle⟩)
            (hℳmem.1 U),
          (Set.pairwiseDisjoint_insert_of_notMem hVnot).mpr ⟨hℳmem.2, fun M hM ↦ hVdisj M hM⟩⟩
      exact hVnot (hℳmax hins (Set.subset_insert V ℳ) (Set.mem_insert V ℳ))
    have hVsub : V ⊆ closure (W ∩ C) := fun _ ⟨hyW, hyU₀⟩ ↦
      subset_closure ⟨hyW, subset_closure hyU₀⟩
    exact hVwt.trans_le (topologicalWeight_le_of_isEmbedding (IsEmbedding.inclusion hVsub))

private lemma compact_topologicalDensity_le_of_spread_prod_le {F : Type u} [TopologicalSpace F]
    [CompactSpace F] [T2Space F] {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hs : topologicalSpread (F × F) ≤ κ) : topologicalDensity F ≤ κ := by
  classical
  by_contra hlt; push Not at hlt
  have hneF : Nonempty F := by
    by_contra hE; have : IsEmpty F := not_nonempty_iff.mp hE
    exact not_le_of_gt hlt (by simp [topologicalDensity_of_isEmpty])
  obtain ⟨x₀⟩ := hneF
  obtain ⟨C, hCclosed, hC_dens, hC_wt⟩ := exists_closed_large_weight_subspace_of_lt_density hκ
    ((PaperLib.Topology.IsEmbedding.topologicalSpread_le
      (isEmbedding_prod_mk_const x₀)).trans hs) hlt
  let State := {q : (F × F) × (Set F × Set F) //
    q.1.1 ∈ C ∧ q.1.2 ∈ C ∧ IsOpen q.2.1 ∧ IsOpen q.2.2 ∧
    q.1.1 ∈ q.2.1 ∧ q.1.2 ∈ q.2.2 ∧ Disjoint (closure q.2.1) (closure q.2.2)}
  let I : Type u := (Order.succ κ).ord.ToType
  have hstep : ∀ (α : I) (rec : ∀ β : I, β < α → State),
      ∃ q : State,
        q.1.1.1 ∉ closure ((Set.range fun β : Set.Iio α ↦ (rec β.1 β.2).1.1.1) ∪
          (Set.range fun β : Set.Iio α ↦ (rec β.1 β.2).1.1.2)) ∧
        ∀ β : Set.Iio α, ¬ (q.1.1.1 ∈ (rec β.1 β.2).1.2.1 ∧ q.1.1.2 ∈ (rec β.1 β.2).1.2.2) := by
    intro α rec
    let Sα : Set F := (Set.range fun β : Set.Iio α ↦ (rec β.1 β.2).1.1.1) ∪
      (Set.range fun β : Set.Iio α ↦ (rec β.1 β.2).1.1.2)
    have hSα_card : #Sα ≤ κ :=
      ((Cardinal.mk_union_le _ _).trans (add_le_add
        (Cardinal.mk_range_le.trans (mk_Iio_ord_toType_le α))
        (Cardinal.mk_range_le.trans (mk_Iio_ord_toType_le α)))).trans_eq (Cardinal.add_eq_self hκ)
    have hnot_sub : ¬ C ⊆ closure Sα := fun hsub ↦ by
      have hSsub_dense : Dense ((Subtype.val : ↥C → F) ⁻¹' Sα) :=
        dense_iff_inter_open.mpr fun W hWo ⟨y, hyW⟩ ↦ by
          rcases isOpen_induced_iff.mp hWo with ⟨U, hUo, rfl⟩
          obtain ⟨z, hzU, hzS⟩ := mem_closure_iff.mp (hsub y.2) U hUo hyW
          exact ⟨⟨z, hzS.elim (fun ⟨β, h⟩ ↦ h ▸ (rec β.1 β.2).2.1)
            fun ⟨β, h⟩ ↦ h ▸ (rec β.1 β.2).2.2.1⟩, hzU, hzS⟩
      exact not_le_of_gt hC_dens <| (topologicalDensity_le_card_of_dense hSsub_dense).trans
        ((mk_preimage_subtype_le C Sα).trans hSα_card)
    obtain ⟨x, hxC, hxS⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨W₀, hW₀o, hxW₀, hW₀cl⟩ := exists_regular_subnbhd isClosed_closure.isOpen_compl hxS
    let Kα : Set F := closure (W₀ ∩ C)
    have hKα_C : Kα ⊆ C := closure_minimal Set.inter_subset_right hCclosed
    have hKα_S : Kα ⊆ (closure Sα)ᶜ := (closure_mono Set.inter_subset_left).trans hW₀cl
    have : CompactSpace ↥Kα := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    have hKα_wt : κ < topologicalWeight ↥Kα := hC_wt W₀ hW₀o ⟨x, hxW₀, hxC⟩
    have : Infinite ↥Kα := Cardinal.infinite_iff.mpr
      ((hκ.trans hKα_wt.le).trans (topologicalWeight_le_mk ↥Kα))
    have hKα_diag : κ < diagonalDegree ↥Kα :=
      (diagonalDegree_eq_topologicalWeight ↥Kα).symm ▸ hKα_wt
    let G : Set.Iio α → Set (↥Kα × ↥Kα) := fun β ↦
      (Prod.map Subtype.val Subtype.val ⁻¹'
        (closure (rec β.1 β.2).1.2.1 ×ˢ closure (rec β.1 β.2).1.2.2))ᶜ
    have hGo : ∀ S ∈ Set.range G, IsOpen S := by
      rintro _ ⟨β, rfl⟩
      exact ((isClosed_closure.prod isClosed_closure).preimage
        (continuous_subtype_val.prodMap continuous_subtype_val)).isOpen_compl
    have hGdiag : Set.diagonal ↥Kα ⊆ ⋂₀ Set.range G := by
      rintro ⟨p, q⟩ hpq; have heq : p = q := hpq; subst heq
      simp only [Set.mem_sInter, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
      intro β ⟨h1, h2⟩; exact Set.disjoint_left.mp (rec β.1 β.2).2.2.2.2.2.2.2 h1 h2
    have hGne : ⋂₀ Set.range G ≠ Set.diagonal ↥Kα := fun heq ↦
      not_le_of_gt hKα_diag ((diagonalDegree_le_of_sInter_eq_diagonal hGo heq).trans
        (Cardinal.mk_range_le.trans (mk_Iio_ord_toType_le α)))
    have hexpair : ∃ pq : ↥Kα × ↥Kα, pq ∈ ⋂₀ Set.range G ∧ pq.1 ≠ pq.2 := by
      by_contra hall; push Not at hall
      exact hGne (Set.Subset.antisymm (fun pq hpq ↦ hall pq hpq) hGdiag)
    obtain ⟨⟨a, b⟩, habG, habne⟩ := hexpair
    obtain ⟨U₁, V₁, hU₁o, hV₁o, haU₁, hbV₁, hUV₁⟩ := t2_separation (Subtype.coe_ne_coe.mpr habne)
    obtain ⟨U, hUo, haU, hUcl⟩ := exists_regular_subnbhd hU₁o haU₁
    obtain ⟨V, hVo, hbV, hVcl⟩ := exists_regular_subnbhd hV₁o hbV₁
    exact ⟨⟨((a.1, b.1), (U, V)), hKα_C a.2, hKα_C b.2, hUo, hVo, haU, hbV,
      hUV₁.mono hUcl hVcl⟩, hKα_S a.2, fun β ⟨haβ, hbβ⟩ ↦
        (Set.mem_sInter.mp habG (G β) ⟨β, rfl⟩) ⟨subset_closure haβ, subset_closure hbβ⟩⟩
  let seq : I → State := wellFounded_lt.fix fun α rec ↦ (hstep α rec).choose
  let pt : I → F × F := fun α ↦ (seq α).1.1
  have hspec : ∀ α : I,
      (pt α).1 ∉ closure ((Set.range fun β : Set.Iio α ↦ (pt β.1).1) ∪
        (Set.range fun β : Set.Iio α ↦ (pt β.1).2)) ∧
      ∀ β : Set.Iio α, ¬ ((pt α).1 ∈ (seq β.1).1.2.1 ∧ (pt α).2 ∈ (seq β.1).1.2.2) := fun α ↦ by
    have heq : seq α = (hstep α fun β _ ↦ seq β).choose := WellFounded.fix_eq _ _ α
    simpa only [pt, heq] using (hstep α fun β _ ↦ seq β).choose_spec
  refine not_le_of_gt (Order.lt_succ κ) <|
    (ord_le_topologicalSpread_of_isolated (x := pt) fun α ↦ ?_).trans hs
  let Sα : Set F := (Set.range fun β : Set.Iio α ↦ (pt β.1).1) ∪
    (Set.range fun β : Set.Iio α ↦ (pt β.1).2)
  refine ⟨((seq α).1.2.1 ∩ (closure Sα)ᶜ) ×ˢ (seq α).1.2.2,
    ((seq α).2.2.2.1.inter isClosed_closure.isOpen_compl).prod (seq α).2.2.2.2.1,
    ⟨⟨(seq α).2.2.2.2.2.1, (hspec α).1⟩, (seq α).2.2.2.2.2.2.1⟩, fun γ ⟨⟨hγU, hγS⟩, hγV⟩ ↦ ?_⟩
  rcases lt_trichotomy γ α with hlt' | rfl | hgt'
  · exact False.elim (hγS (subset_closure (Or.inl ⟨⟨γ, hlt'⟩, rfl⟩)))
  · rfl
  · exact False.elim ((hspec γ).2 ⟨α, hgt'⟩ ⟨hγU, hγV⟩)

private lemma mk_le_topologicalSpread_prod_of_finite {K : Type u} [TopologicalSpace K]
    [T2Space K] [Finite K] : #K ≤ topologicalSpread (K × K) := by
  have : DiscreteTopology (K × K) := inferInstance
  rw [topologicalSpread_eq_card_of_discreteTopology (K × K), Cardinal.mk_prod, Cardinal.lift_id]
  rcases isEmpty_or_nonempty K with _ | _
  · simp
  · simpa using mul_le_mul' le_rfl (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero K))

/-- Juhász–Szentmiklóssy density bound: for every compact Hausdorff space $K$,
$d(K) \le s(K \times K)$. -/
theorem topologicalDensity_le_topologicalSpread_prod (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] : topologicalDensity K ≤ topologicalSpread (K × K) := by
  rcases finite_or_infinite K with _ | _
  · exact ((topologicalDensity_le_networkWeight K).trans (networkWeight_le_mk K)).trans
      mk_le_topologicalSpread_prod_of_finite
  · exact compact_topologicalDensity_le_of_spread_prod_le
      (aleph0_le_topologicalSpread (K × K)) le_rfl

/-- Juhász–Szentmiklóssy hereditary-density bound: for every compact Hausdorff space $K$,
$hd(K) \le s(K \times K)$. -/
theorem hereditaryDensity_le_topologicalSpread_prod (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] : hereditaryDensity K ≤ topologicalSpread (K × K) := by
  rcases finite_or_infinite K with _ | _
  · exact ((hereditaryDensity_le_networkWeight K).trans (networkWeight_le_mk K)).trans
      mk_le_topologicalSpread_prod_of_finite
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty K)
    refine hereditaryDensity_le_of_closure_density_and_tightness
      (aleph0_le_topologicalSpread (K × K)) le_rfl
      ((topologicalTightness_le_topologicalSpread K).trans
        (PaperLib.Topology.IsEmbedding.topologicalSpread_le
          (isEmbedding_prod_mk_const x₀))) fun S ↦ ?_
    have : CompactSpace ↥(closure S) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    exact (topologicalDensity_le_topologicalSpread_prod ↥(closure S)).trans
      (PaperLib.Topology.IsEmbedding.topologicalSpread_le
        (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal))

private noncomputable def finDoubleHomeomorphProd (K : Type u) [TopologicalSpace K] (n : ℕ) :
    (Fin (2 * n) → K) ≃ₜ (Fin n → K) × (Fin n → K) :=
  (Homeomorph.piCongrLeft (Y := fun _ ↦ K)
    (finSumFinEquiv.trans (finCongr (two_mul n).symm))).symm.trans
    Homeomorph.sumArrowHomeomorphProdArrow

/-- For every compact Hausdorff space $K$ and every $n \in \mathbb{N}$,
$hd(\mathrm{Fin}\,n \to K) \le s(\mathrm{Fin}\,(2 n) \to K)$. -/
theorem hereditaryDensity_fin_pi_le_topologicalSpread_double (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (n : ℕ) :
    hereditaryDensity (Fin n → K) ≤ topologicalSpread (Fin (2 * n) → K) := by
  rw [PaperLib.Homeomorph.topologicalSpread_eq (finDoubleHomeomorphProd K n)]
  exact hereditaryDensity_le_topologicalSpread_prod (Fin n → K)

/-- For every compact Hausdorff space $K$,
$hd(\mathbb{N} \to K) \le \sup_{n \in \mathbb{N}} s(\mathrm{Fin}\,n \to K)$. -/
theorem hereditaryDensity_fun_nat_le_iSup_topologicalSpread_fin (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] :
    hereditaryDensity (ℕ → K) ≤ ⨆ n : ℕ, topologicalSpread (Fin n → K) := by
  rcases isEmpty_or_nonempty K with _ | hne
  · have : IsEmpty (ℕ → K) := ⟨fun f ↦ isEmptyElim (f 0)⟩
    simp
  · have : Nonempty K := hne
    obtain ⟨x₀⟩ := hne
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ topologicalSpread (Fin n → K)) :=
      ⟨topologicalSpread (ℕ → K), by
        rintro _ ⟨n, rfl⟩
        exact PaperLib.Topology.IsEmbedding.topologicalSpread_le
          (isEmbedding_fin_to_nat x₀ n)⟩
    rw [hereditaryDensity_fun_nat_eq_iSup_fin K]
    exact ciSup_le' fun n ↦
      (hereditaryDensity_fin_pi_le_topologicalSpread_double K n).trans (le_ciSup hbdd (2 * n))

/-- For every compact Hausdorff space $K$,
$hd(\mathbb{N} \to K) \le \max(\aleph_0, \sup_{n \in \mathbb{N}} s(\mathrm{Fin}\,n \to K))$. -/
theorem hereditaryDensity_fun_nat_le_max_aleph0_iSup_topologicalSpread_fin (K : Type u)
    [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    hereditaryDensity (ℕ → K) ≤ max Cardinal.aleph0 (⨆ n : ℕ, topologicalSpread (Fin n → K)) :=
  (hereditaryDensity_fun_nat_le_iSup_topologicalSpread_fin K).trans (le_max_right _ _)

end JuhaszSzentmiklossy

section StrongSSpace

/-- Countable-power characterization of strong $S$-spaces: a topological space $X$ is a strong
$S$-space if and only if $X$ is $T_3$, $hd(\mathbb{N} \to X) \le \aleph_0$, and
$\aleph_0 < hl(X)$. -/
theorem isStrongSSpace_iff_hereditaryDensity_fun_nat (X : Type u) [TopologicalSpace X] :
    IsStrongSSpace X ↔
      T3Space X ∧ hereditaryDensity (ℕ → X) ≤ Cardinal.aleph0 ∧
        Cardinal.aleph0 < hereditaryLindelofDegree X := by
  rcases isEmpty_or_nonempty X with _ | hne
  · simp [isStrongSSpace_iff, hereditaryLindelofDegree_of_isEmpty]
  · have : Nonempty X := hne
    obtain ⟨x₀⟩ := hne
    rw [isStrongSSpace_iff]
    refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ hereditaryDensity (Fin n → X)) :=
      ⟨hereditaryDensity (ℕ → X), by
        rintro _ ⟨n, rfl⟩; exact (isEmbedding_fin_to_nat x₀ n).hereditaryDensity_le⟩
    rw [hereditaryDensity_fun_nat_eq_iSup_fin X, ciSup_le_iff hbdd]

/-- Compact-square strong $S$-space criterion: if $K$ is a nonmetrizable compact Hausdorff space
such that every finite power $K^n$ has countable spread ($s(\mathrm{Fin}\,n \to K) \le \aleph_0$),
then $K \times K$ is a strong $S$-space. -/
theorem isStrongSSpace_prod_self_of_not_metrizable {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (hnm : ¬ MetrizableSpace K)
    (hs : ∀ n : ℕ, topologicalSpread (Fin n → K) ≤ Cardinal.aleph0) :
    IsStrongSSpace (K × K) := by
  refine isStrongSSpace_iff.mpr ⟨inferInstance, fun n ↦ ?_,
    aleph0_lt_hereditaryLindelofDegree_prod_self_of_not_metrizable hnm⟩
  let e₁ : (Fin n → K × K) ≃ₜ (Fin n → K) × (Fin n → K) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2),
      invFun := fun p i ↦ (p.1 i, p.2 i),
      left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl,
      continuous_toFun :=
        (continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)).prodMk
          (continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)),
      continuous_invFun := continuous_pi fun i ↦
        ((continuous_apply i).comp continuous_fst).prodMk
          ((continuous_apply i).comp continuous_snd) }
  rw [(e₁.trans (finDoubleHomeomorphProd K n).symm).hereditaryDensity_eq]
  exact (hereditaryDensity_fin_pi_le_topologicalSpread_double K (2 * n)).trans (hs (2 * (2 * n)))

end StrongSSpace

end TopologicalSpace
