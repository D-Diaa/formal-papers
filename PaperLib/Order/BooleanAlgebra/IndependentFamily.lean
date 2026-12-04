module

public import PaperLib.Order.BooleanAlgebra.FreeAtomless
public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import PaperLib.SetTheory.Cardinal.IndependentFamily
public import Mathlib.Basic.Real.Basic

/-!
# Independent Families in Boolean Algebras and Stone Cantor-Cube Quotients

This module develops infinite meet-join distributivity over existing least upper bounds, power-set
embeddings induced by pairwise disjoint families, finite–cofinite Boolean subalgebras, Stone-space
Cantor-cube quotients induced by Boolean-independent families, and unconditional existence and
sharpness theorems for independent families in complete and $\sigma$-complete Boolean algebras under
standard Lean axioms.

## Main declarations

- `BooleanAlgebra.isLUB_inf_left`, `BooleanAlgebra.isLUB_inf_right`: binary meet distributes over
  any existing least upper bound in an arbitrary Boolean algebra.
- `BooleanAlgebra.isIndepFamily_of_boundedLatticeHom_injective`,
  `BooleanAlgebra.isIndepFamily_of_isIndependentFamily`: preservation of Boolean independence along
  injective bounded lattice homomorphisms and bridge from Hausdorff set-theoretic independent
  families `Set.IsIndependentFamily`.
- `BooleanAlgebra.exists_pairwise_disjoint_ne_bot_nat`,
  `BooleanAlgebra.exists_boundedLatticeHom_injective_set_of_isLUB`: countable cellular splitting in
  infinite Boolean algebras and injective `BoundedLatticeHom (Set ι) B` embeddings from pairwise
  disjoint nonzero families admitting subset least upper bounds.
- `BooleanAlgebra.exists_isIndepFamily_two_pow_of_disjoint`,
  `BooleanAlgebra.exists_isIndepFamily_continuum_of_sigma_lub`,
  `BooleanAlgebra.exists_isIndepFamily_full_card_set`: unconditional existence theorems under
  standard Lean axioms yielding independent families of size `2 ^ #α`, `2 ^ ℵ₀`, and `#(Set α)`.
- `BooleanAlgebra.not_exists_isIndepFamily_full_card_fin_two_bool`,
  `BooleanAlgebra.finCofinSubalgebra`,
  `BooleanAlgebra.not_exists_isIndepFamily_nat_finCofinSubalgebra`,
  `BooleanAlgebra.not_exists_isIndepFamily_full_card_finCofinSubalgebra_real`: sharpness
  counterexamples for finite complete Boolean algebras and incomplete infinite Boolean algebras.
- `BooleanAlgebra.IsIndepFamily.injective_lift`,
  `BooleanAlgebra.IsIndepFamily.exists_surjective_stoneSpectrum_cantorCube`: Stone-duality bridge
  producing a continuous surjection `C(StoneSpectrum B, ι → Bool)` from any Boolean-independent
  family `x : ι → B`.
-/

@[expose] public section

open scoped Cardinal

universe u v

namespace BooleanAlgebra

section LUBAndDisjointEmbeddings

variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]

/-- In any Boolean algebra, binary meet on the right distributes over any existing least upper
bound: if `s` is a least upper bound of `S`, then `s ⊓ b` is a least upper bound of
`(· ⊓ b) '' S`. -/
theorem isLUB_inf_right {S : Set B} {s : B} (b : B) (hs : IsLUB S s) :
    IsLUB ((· ⊓ b) '' S) (s ⊓ b) := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact inf_le_inf_right b (hs.1 hc)
  · rw [← le_himp_iff]
    exact hs.2 fun c hc ↦ le_himp_iff.mpr (hu ⟨c, hc, rfl⟩)

/-- In any Boolean algebra, binary meet on the left distributes over any existing least upper
bound: if `s` is a least upper bound of `S`, then `b ⊓ s` is a least upper bound of
`(b ⊓ ·) '' S`. -/
theorem isLUB_inf_left {S : Set B} {s : B} (b : B) (hs : IsLUB S s) :
    IsLUB ((b ⊓ ·) '' S) (b ⊓ s) := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact inf_le_inf_left b (hs.1 hc)
  · rw [inf_comm, ← le_himp_iff]
    refine hs.2 fun c hc ↦ le_himp_iff.mpr ?_
    rw [inf_comm]
    exact hu ⟨c, hc, rfl⟩

/-- Every injective bounded lattice homomorphism preserves Boolean-independent families. -/
theorem isIndepFamily_of_boundedLatticeHom_injective {ι : Type*} {f : BoundedLatticeHom A B}
    (hf : Function.Injective f) {x : ι → A} (hx : IsIndepFamily x) :
    IsIndepFamily (f ∘ x) :=
  hx.map_of_injective f hf

/-- On a nonempty type `α`, every Hausdorff set-theoretic independent family
`ℱ : Set (Set α)` (`Set.IsIndependentFamily ℱ`) is Boolean-independent in `Set α`. -/
theorem isIndepFamily_of_isIndependentFamily {α : Type*} [Nonempty α] {ℱ : Set (Set α)}
    (hℱ : Set.IsIndependentFamily ℱ) :
    IsIndepFamily (Subtype.val : ℱ → Set α) := by
  classical
  rw [isIndepFamily_iff]
  intro F σ
  let emb : {i : ℱ // i ∈ F} ↪ Set α :=
    ⟨fun i ↦ i.1.1, fun i j h ↦ Subtype.ext (Subtype.ext h)⟩
  let Apos : Finset (Set α) := (F.attach.filter fun i ↦ σ i = true).map emb
  let Bneg : Finset (Set α) := (F.attach.filter fun i ↦ σ i = false).map emb
  have hA : (Apos : Set (Set α)) ⊆ ℱ := by
    intro X hX
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hX) with ⟨i, -, rfl⟩
    exact i.1.2
  have hB : (Bneg : Set (Set α)) ⊆ ℱ := by
    intro Y hY
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hY) with ⟨j, -, rfl⟩
    exact j.1.2
  have hdisj : Disjoint Apos Bneg := by
    rw [Finset.disjoint_left]
    intro X hXA hXB
    rcases Finset.mem_map.mp hXA with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hXB with ⟨j, hj, hij⟩
    have heq : i = j := emb.injective hij.symm
    subst heq
    have ht : σ i = true := (Finset.mem_filter.mp hi).2
    have hf : σ i = false := (Finset.mem_filter.mp hj).2
    exact Bool.false_ne_true (hf.symm.trans ht)
  obtain ⟨a, haA, haB⟩ := hℱ.nonempty_inter_compl hA hB hdisj
  have hle : ({a} : Set α) ≤ F.attach.inf fun i ↦ polarize i.1.1 (σ i) := by
    refine Finset.le_inf fun i _ ↦ Set.singleton_subset_iff.mpr ?_
    cases hσ : σ i
    · rw [polarize_false]
      have hiB : i.1.1 ∈ Bneg :=
        Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_attach F i, hσ⟩, rfl⟩
      exact Set.mem_iInter₂.mp haB i.1.1 hiB
    · rw [polarize_true]
      have hiA : i.1.1 ∈ Apos :=
        Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_attach F i, hσ⟩, rfl⟩
      exact Set.mem_iInter₂.mp haA i.1.1 hiA
  intro hbot
  rw [hbot] at hle
  exact Set.singleton_ne_empty a (Set.subset_empty_iff.mp hle)

private lemma exists_disjoint_infinite_step {r : B} (hr : Infinite {x : B // x ≤ r}) :
    ∃ (p rem : B), p ≠ ⊥ ∧ p ≤ r ∧ rem ≤ r ∧ Disjoint p rem ∧
      Infinite {x : B // x ≤ rem} := by
  classical
  have hinf_set : {x : B | x ≤ r}.Infinite := Set.infinite_coe_iff.mp hr
  have hfin_ends : ({⊥, r} : Set B).Finite := (Set.finite_singleton r).insert ⊥
  obtain ⟨c, hcr, hc_not⟩ := (hinf_set.sdiff hfin_ends).nonempty
  have hc_bot : c ≠ ⊥ := fun h ↦ hc_not (Or.inl h)
  have hc_lt : c < r := lt_of_le_of_ne hcr fun h ↦ hc_not (Or.inr (Set.mem_singleton_iff.mpr h))
  let d : B := r \ c
  have hd_bot : d ≠ ⊥ := fun h ↦ hc_lt.not_ge (sdiff_eq_bot_iff.mp h)
  have hdisj : Disjoint c d := disjoint_sdiff_self_right
  let e : {x : B // x ≤ r} ≃ {u : B // u ≤ c} × {v : B // v ≤ d} :=
    { toFun := fun x ↦ (⟨x.1 ⊓ c, inf_le_right⟩, ⟨x.1 ⊓ d, inf_le_right⟩)
      invFun := fun p ↦ ⟨p.1.1 ⊔ p.2.1, sup_le (p.1.2.trans hc_lt.le) (p.2.2.trans sdiff_le)⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        rw [← inf_sup_left, sup_sdiff_cancel_right hc_lt.le, inf_eq_left.mpr x.2]
      right_inv := fun ⟨u, v⟩ ↦ Prod.ext
        (Subtype.ext <| by
          dsimp only
          rw [inf_sup_right, inf_eq_left.mpr u.2,
            (hdisj.symm.mono_left v.2).eq_bot, sup_bot_eq])
        (Subtype.ext <| by
          dsimp only
          rw [inf_sup_right, (hdisj.mono_left u.2).eq_bot,
            inf_eq_left.mpr v.2, bot_sup_eq]) }
  have hor : Infinite {u : B // u ≤ c} ∨ Infinite {v : B // v ≤ d} := by
    by_contra! hboth
    obtain ⟨hfc, hfd⟩ := hboth
    have : Finite {x : B // x ≤ r} := Finite.of_equiv _ e.symm
    exact not_finite {x : B // x ≤ r}
  rcases hor with hinf_c | hinf_d
  · exact ⟨d, c, hd_bot, sdiff_le, hc_lt.le, hdisj.symm, hinf_c⟩
  · exact ⟨c, d, hc_bot, hc_lt.le, sdiff_le, hdisj, hinf_d⟩

variable (B) in
/-- Every infinite Boolean algebra contains a countably infinite sequence of pairwise disjoint
nonzero elements. -/
theorem exists_pairwise_disjoint_ne_bot_nat [Infinite B] :
    ∃ a : ℕ → B, (∀ n, a n ≠ ⊥) ∧ Pairwise (Function.onFun Disjoint a) := by
  classical
  let Large := {r : B // Infinite {x : B // x ≤ r}}
  let s₀ : Large := ⟨⊤, Infinite.of_injective
    (fun x : B ↦ (⟨x, _root_.le_top⟩ : {x : B // x ≤ ⊤}))
    fun _ _ h ↦ congrArg Subtype.val h⟩
  choose piece rem hp_ne hp_le hrem_le hp_disj hrem_inf using
    fun s : Large ↦ exists_disjoint_infinite_step s.2
  let step : Large → Large := fun s ↦ ⟨rem s, hrem_inf s⟩
  let state : ℕ → Large := fun n ↦ step^[n] s₀
  have hstate_succ : ∀ n, state (n + 1) = step (state n) := fun n ↦
    Function.iterate_succ_apply' step n s₀
  have hstate_anti : Antitone (fun n ↦ (state n).1) :=
    antitone_nat_of_succ_le fun n ↦ by rw [hstate_succ]; exact hrem_le (state n)
  let a : ℕ → B := fun n ↦ piece (state n)
  have hlt_disj : ∀ {m n : ℕ}, m < n → Disjoint (a m) (a n) := by
    intro m n hmn
    have hle_rem : (state n).1 ≤ rem (state m) := by
      have h1 : (state n).1 ≤ (state (m + 1)).1 := hstate_anti (Nat.succ_le_of_lt hmn)
      rwa [hstate_succ m] at h1
    exact (hp_disj (state m)).mono_right ((hp_le (state n)).trans hle_rem)
  exact ⟨a, fun n ↦ hp_ne (state n), fun m n hmn ↦
    (lt_or_gt_of_ne hmn).elim hlt_disj fun hnm ↦ (hlt_disj hnm).symm⟩

/-- In any Boolean algebra `B`, if a nonempty pairwise disjoint family `a : ι → B` of nonzero
elements admits a least upper bound in `B` for every subset `a '' I`, then there exists an
injective bounded lattice homomorphism `BoundedLatticeHom (Set ι) B`. -/
theorem exists_boundedLatticeHom_injective_set_of_isLUB {ι : Type*} [Nonempty ι]
    {a : ι → B} (hne : ∀ i, a i ≠ ⊥) (hdisj : Pairwise (Function.onFun Disjoint a))
    (hlub : ∀ I : Set ι, ∃ s : B, IsLUB (a '' I) s) :
    ∃ f : BoundedLatticeHom (Set ι) B, Function.Injective f := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨sUniv, hsUniv⟩ := hlub Set.univ
  have ha_disj_compl : ∀ j : ι, Disjoint (a j) sUnivᶜ := fun j ↦
    disjoint_compl_right.mono_left (hsUniv.1 ⟨j, trivial, rfl⟩)
  let a' : ι → B := fun i ↦ if i = i₀ then a i₀ ⊔ sUnivᶜ else a i
  have ha'_ne : ∀ i : ι, a' i ≠ ⊥ := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      simp only [a', ↓reduceIte]
      intro hbot
      exact hne i (le_bot_iff.mp (le_sup_left.trans hbot.le))
    · simp only [a', hi, ↓reduceIte]
      exact hne i
  have ha'_disj : Pairwise (Function.onFun Disjoint a') := by
    intro i j hij
    change Disjoint (a' i) (a' j)
    by_cases hi : i = i₀
    · subst hi
      simp only [a', ↓reduceIte, hij.symm]
      exact (hdisj hij).sup_left (ha_disj_compl j).symm
    · by_cases hj : j = i₀
      · subst hj
        simp only [a', ↓reduceIte, hi]
        exact (hdisj hij).sup_right (ha_disj_compl i)
      · simp only [a', hi, hj, ↓reduceIte]
        exact hdisj hij
  have ha'_lub_of : ∀ (I : Set ι) {s : B}, IsLUB (a '' I) s →
      IsLUB (a' '' I) (if i₀ ∈ I then s ⊔ sUnivᶜ else s) := by
    intro I s hs
    by_cases hi₀ : i₀ ∈ I
    · simp only [hi₀, ↓reduceIte]
      refine ⟨?_, fun u hu ↦ ?_⟩
      · rintro _ ⟨i, hi, rfl⟩
        by_cases hii₀ : i = i₀
        · subst hii₀
          simp only [a', ↓reduceIte]
          exact sup_le_sup_right (hs.1 ⟨i, hi, rfl⟩) _
        · simp only [a', hii₀, ↓reduceIte]
          exact (hs.1 ⟨i, hi, rfl⟩).trans le_sup_left
      · have hi₀_le : a i₀ ⊔ sUnivᶜ ≤ u := by
          simpa [a'] using hu ⟨i₀, hi₀, rfl⟩
        refine sup_le (hs.2 ?_) (le_sup_right.trans hi₀_le)
        rintro _ ⟨i, hi, rfl⟩
        by_cases hii₀ : i = i₀
        · subst hii₀
          exact le_sup_left.trans hi₀_le
        · simpa [a', hii₀] using hu ⟨i, hi, rfl⟩
    · simp only [hi₀, ↓reduceIte]
      have himg : a' '' I = a '' I := by
        refine Set.image_congr fun i hi ↦ ?_
        have hii₀ : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
        simp [a', hii₀]
      rwa [himg]
  have ha'_lub : ∀ I : Set ι, ∃ s' : B, IsLUB (a' '' I) s' := fun I ↦ by
    obtain ⟨s, hs⟩ := hlub I
    exact ⟨_, ha'_lub_of I hs⟩
  choose f₀ hf₀ using ha'_lub
  have ha'_inf : ∀ (i : ι) (J : Set ι), a' i ⊓ f₀ J = if i ∈ J then a' i else ⊥ := by
    intro i J
    have hJ : IsLUB ((a' i ⊓ ·) '' (a' '' J)) (a' i ⊓ f₀ J) := isLUB_inf_left (a' i) (hf₀ J)
    by_cases hiJ : i ∈ J
    · simp only [hiJ, ↓reduceIte]
      refine le_antisymm inf_le_left ?_
      have hmem : a' i ∈ (a' i ⊓ ·) '' (a' '' J) := ⟨a' i, ⟨i, hiJ, rfl⟩, inf_idem _⟩
      exact hJ.1 hmem
    · simp only [hiJ, ↓reduceIte]
      refine le_bot_iff.mp (hJ.2 ?_)
      rintro _ ⟨_, ⟨j, hjJ, rfl⟩, rfl⟩
      have hij : i ≠ j := fun h ↦ hiJ (h ▸ hjJ)
      exact (ha'_disj hij).eq_bot.le
  let f : BoundedLatticeHom (Set ι) B :=
    { toFun := f₀
      map_sup' := fun I J ↦
        (hf₀ (I ∪ J)).unique (Set.image_union a' I J ▸ (hf₀ I).union (hf₀ J))
      map_inf' := fun I J ↦ by
        refine (hf₀ (I ∩ J)).unique ⟨?_, fun u hu ↦ ?_⟩
        · rintro _ ⟨i, ⟨hiI, hiJ⟩, rfl⟩
          exact le_inf ((hf₀ I).1 ⟨i, hiI, rfl⟩) ((hf₀ J).1 ⟨i, hiJ, rfl⟩)
        · refine (isLUB_inf_right (f₀ J) (hf₀ I)).2 ?_
          rintro _ ⟨_, ⟨i, hiI, rfl⟩, rfl⟩
          dsimp only
          rw [ha'_inf i J]
          split_ifs with hiJ
          · exact hu ⟨i, ⟨hiI, hiJ⟩, rfl⟩
          · exact _root_.bot_le
      map_top' := by
        have htop : IsLUB (a' '' Set.univ) ⊤ := by
          have h := ha'_lub_of Set.univ hsUniv
          simpa only [Set.mem_univ, ↓reduceIte, sup_compl_eq_top] using h
        exact (hf₀ Set.univ).unique htop
      map_bot' := (hf₀ ∅).unique (by simpa only [Set.image_empty] using isLUB_empty) }
  refine ⟨f, fun I J hIJ ↦ Set.ext fun i ↦ ?_⟩
  have hmem_iff : ∀ K : Set ι, i ∈ K ↔ a' i ⊓ f₀ K ≠ ⊥ := fun K ↦ by
    rw [ha'_inf i K]
    split_ifs with hiK
    · exact ⟨fun _ ↦ ha'_ne i, fun _ ↦ hiK⟩
    · exact ⟨fun h ↦ False.elim (hiK h), fun h ↦ False.elim (h rfl)⟩
  change f₀ I = f₀ J at hIJ
  rw [hmem_iff I, hmem_iff J, hIJ]

end LUBAndDisjointEmbeddings

/-! ### Unconditional Base Cases under standard Lean axioms -/

section BaseCases

/-- **Base case 1 (pairwise disjoint family in a complete Boolean algebra)**: every infinite
pairwise disjoint family `a : α → B` of nonzero elements in a complete Boolean algebra `B` induces
a Boolean-independent family in `B` of cardinality `2 ^ #α`. -/
theorem exists_isIndepFamily_two_pow_of_disjoint {α : Type u} {B : Type v}
    [CompleteBooleanAlgebra B] [Infinite α] {a : α → B} (hne : ∀ i, a i ≠ ⊥)
    (hdisj : Pairwise (Function.onFun Disjoint a)) :
    ∃ x : ((2 : Cardinal) ^ #α).ord.ToType → B, IsIndepFamily x := by
  obtain ⟨ℱ, hℱ, hcard⟩ := Set.exists_isIndependentFamily_card_two_pow α
  have hcard_eq : #(((2 : Cardinal) ^ #α).ord.ToType) = #ℱ :=
    (Cardinal.mk_ord_toType ((2 : Cardinal) ^ #α)).trans hcard.symm
  let e : ((2 : Cardinal) ^ #α).ord.ToType ≃ ℱ := Classical.choice (Cardinal.eq.mp hcard_eq)
  have hy : IsIndepFamily ((Subtype.val : ℱ → Set α) ∘ e) :=
    (isIndepFamily_of_isIndependentFamily hℱ).comp_injective e.injective
  obtain ⟨f, hf⟩ := exists_boundedLatticeHom_injective_set_of_isLUB hne hdisj
    fun I ↦ ⟨sSup (a '' I), isLUB_sSup (a '' I)⟩
  exact ⟨f ∘ (Subtype.val ∘ e), isIndepFamily_of_boundedLatticeHom_injective hf hy⟩

/-- **Countable-supremum base case**: every infinite Boolean algebra `B : Type u` in which every
countable sequence `g : ℕ → B` admits a least upper bound contains a Boolean-independent family of
continuum cardinality `2 ^ ℵ₀`. -/
theorem exists_isIndepFamily_continuum_of_sigma_lub (B : Type u) [BooleanAlgebra B] [Infinite B]
    (hsigma : ∀ g : ℕ → B, ∃ s : B, IsLUB (Set.range g) s) :
    ∃ x : ((2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u})).ord.ToType → B, IsIndepFamily x := by
  classical
  obtain ⟨a, hne, hdisj⟩ := exists_pairwise_disjoint_ne_bot_nat B
  have hlub : ∀ I : Set ℕ, ∃ s : B, IsLUB (a '' I) s := by
    intro I
    by_cases hI : I.Nonempty
    · obtain ⟨n₀, hn₀⟩ := hI
      let g : ℕ → B := fun n ↦ if n ∈ I then a n else a n₀
      have hrange : Set.range g = a '' I := by
        ext b
        simp only [Set.mem_range, Set.mem_image, g]
        refine ⟨?_, fun ⟨n, hnI, hEq⟩ ↦ ⟨n, by simp [hnI, hEq]⟩⟩
        rintro ⟨n, rfl⟩
        split_ifs with hnI
        · exact ⟨n, hnI, rfl⟩
        · exact ⟨n₀, hn₀, rfl⟩
      rw [← hrange]
      exact hsigma g
    · rw [Set.not_nonempty_iff_eq_empty.mp hI, Set.image_empty]
      exact ⟨⊥, isLUB_empty⟩
  obtain ⟨f, hf⟩ := exists_boundedLatticeHom_injective_set_of_isLUB hne hdisj hlub
  obtain ⟨ℱ, hℱ, hcard⟩ := Set.exists_isIndependentFamily_card_two_pow ℕ
  have hcard_ulift : #(((2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u})).ord.ToType) = #(ULift.{u} ℱ) := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_uLift, hcard, Cardinal.mk_nat,
      Cardinal.lift_two_power, Cardinal.lift_aleph0]
  let e : ((2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u})).ord.ToType ≃ ℱ :=
    (Classical.choice (Cardinal.eq.mp hcard_ulift)).trans Equiv.ulift
  have hy : IsIndepFamily ((Subtype.val : ℱ → Set ℕ) ∘ e) :=
    (isIndepFamily_of_isIndependentFamily hℱ).comp_injective e.injective
  exact ⟨f ∘ ((Subtype.val : ℱ → Set ℕ) ∘ e),
    isIndepFamily_of_boundedLatticeHom_injective hf hy⟩

/-- **Base case 2 (power-set complete Boolean algebra)**: for every infinite type `α`, the complete
Boolean algebra `Set α` contains a Boolean-independent family of full cardinality `#(Set α)`. -/
theorem exists_isIndepFamily_full_card_set (α : Type u) [Infinite α] :
    ∃ x : (#(Set α)).ord.ToType → Set α, IsIndepFamily x := by
  obtain ⟨ℱ, hℱ, hcard⟩ := Set.exists_isIndependentFamily_card_two_pow α
  have hcard_eq : #((#(Set α)).ord.ToType) = #ℱ := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_set, hcard]
  let e : (#(Set α)).ord.ToType ≃ ℱ := Classical.choice (Cardinal.eq.mp hcard_eq)
  exact ⟨(Subtype.val : ℱ → Set α) ∘ e,
    (isIndepFamily_of_isIndependentFamily hℱ).comp_injective e.injective⟩

end BaseCases

/-! ### Hypothesis-Sharpness Counterexamples under standard Lean axioms -/

section SharpnessCounterexamples

/-- **Sharpness counterexample 1 (finite complete Boolean algebra)**: the four-element complete
Boolean algebra `Fin 2 → Bool` admits no Boolean-independent family of full cardinality
`#(Fin 2 → Bool) = 4`. -/
theorem not_exists_isIndepFamily_full_card_fin_two_bool :
    ¬ ∃ x : (#(Fin 2 → Bool)).ord.ToType → (Fin 2 → Bool), IsIndepFamily x := by
  rintro ⟨x, hx⟩
  let e₁ : (Fin 2 → Bool) ≃ (#(Fin 2 → Bool)).ord.ToType :=
    Classical.choice (Cardinal.eq.mp (Cardinal.mk_ord_toType #(Fin 2 → Bool)).symm)
  let e₂ : Fin 4 ≃ (Fin 2 → Bool) := Fintype.equivOfCardEq <| by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rfl
  have hy : IsIndepFamily (x ∘ (e₂.trans e₁)) := hx.comp_injective (e₂.trans e₁).injective
  have hinj : Function.Injective (mintermDNF (x ∘ (e₂.trans e₁))) := mintermDNF_injective_iff.mpr hy
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_finset, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  omega

/-- The **finite–cofinite Boolean subalgebra** `{s : Set α | s.Finite ∨ sᶜ.Finite}` of `Set α`. -/
def finCofinSubalgebra (α : Type*) : BooleanSubalgebra (Set α) where
  carrier := {s : Set α | s.Finite ∨ sᶜ.Finite}
  supClosed' _ ha _ hb := by
    rcases ha with ha | hac
    · rcases hb with hb | hbc
      · exact Or.inl (ha.union hb)
      · exact Or.inr ((Set.compl_union _ _).symm ▸ hbc.subset Set.inter_subset_right)
    · exact Or.inr ((Set.compl_union _ _).symm ▸ hac.subset Set.inter_subset_left)
  infClosed' _ ha _ hb := by
    rcases ha with ha | hac
    · exact Or.inl (ha.subset Set.inter_subset_left)
    · rcases hb with hb | hbc
      · exact Or.inl (hb.subset Set.inter_subset_right)
      · exact Or.inr ((Set.compl_inter _ _).symm ▸ hac.union hbc)
  compl_mem' {a} ha := by
    rcases ha with ha | hac
    · exact Or.inr (by simpa using ha)
    · exact Or.inl hac
  bot_mem' := Or.inl Set.finite_empty

/-- Definitional characterization of the carrier of `BooleanAlgebra.finCofinSubalgebra`. -/
theorem finCofinSubalgebra_def (α : Type*) :
    (finCofinSubalgebra α : Set (Set α)) = {s : Set α | s.Finite ∨ sᶜ.Finite} := rfl

@[simp, grind =] theorem mem_finCofinSubalgebra_iff {α : Type*} {s : Set α} :
    s ∈ finCofinSubalgebra α ↔ s.Finite ∨ sᶜ.Finite := Iff.rfl

/-- Over any infinite type `α`, the finite–cofinite Boolean subalgebra `finCofinSubalgebra α` is
infinite. -/
instance instInfiniteFinCofinSubalgebra (α : Type*) [Infinite α] :
    Infinite (finCofinSubalgebra α) :=
  Infinite.of_injective
    (fun a : α ↦ (⟨{a}, Or.inl (Set.finite_singleton a)⟩ : finCofinSubalgebra α))
    fun _ _ h ↦ Set.singleton_injective (congrArg Subtype.val h)

/-- Over any infinite type `α`, the finite–cofinite Boolean subalgebra has cardinality `#α`. -/
theorem card_finCofinSubalgebra (α : Type u) [Infinite α] :
    #(finCofinSubalgebra α) = #α := by
  classical
  refine le_antisymm ?_ ?_
  · let enc : finCofinSubalgebra α → Finset α ⊕ Finset α := fun s ↦
      if hs : s.1.Finite then Sum.inl hs.toFinset else Sum.inr (s.2.resolve_left hs).toFinset
    have henc : Function.Injective enc := by
      intro s t hst
      by_cases hs : s.1.Finite <;> by_cases ht : t.1.Finite <;>
        simp only [enc, hs, ht, ↓reduceDIte] at hst
      · apply Subtype.ext
        rw [← hs.coe_toFinset, ← ht.coe_toFinset, Sum.inl.inj hst]
      · exact False.elim (Sum.inl_ne_inr hst)
      · exact False.elim (Sum.inr_ne_inl hst)
      · apply Subtype.ext
        apply compl_inj_iff.mp
        rw [← (s.2.resolve_left hs).coe_toFinset, ← (t.2.resolve_left ht).coe_toFinset,
          Sum.inr.inj hst]
    have hsum : #(Finset α ⊕ Finset α) = #α := by
      simp only [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_finset_of_infinite α,
        Cardinal.add_eq_self (Cardinal.infinite_iff.mp ‹Infinite α›)]
    exact (Cardinal.mk_le_of_injective henc).trans_eq hsum
  · exact Cardinal.mk_le_of_injective
      (f := fun a : α ↦ (⟨{a}, Or.inl (Set.finite_singleton a)⟩ : finCofinSubalgebra α))
      fun _ _ h ↦ Set.singleton_injective (congrArg Subtype.val h)

/-- **Sharpness counterexample 2 (countably infinite independence fails in `finCofinSubalgebra`)**:
for any type `α`, `finCofinSubalgebra α` admits no countably infinite Boolean-independent family
`x : ℕ → finCofinSubalgebra α`. -/
theorem not_exists_isIndepFamily_nat_finCofinSubalgebra (α : Type*) :
    ¬ ∃ x : ℕ → finCofinSubalgebra α, IsIndepFamily x := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Bool, (polarize (x 0).1 b₀).Finite := by
    rcases mem_finCofinSubalgebra_iff.mp (x 0).2 with hfin | hcfin
    · exact ⟨true, by simpa using hfin⟩
    · exact ⟨false, by simpa using hcfin⟩
  let F₀ : Finset α := hb₀.toFinset
  let k : ℕ := F₀.card
  let v : Fin (k + 2) → Set α :=
    ((finCofinSubalgebra α).subtype ∘ x) ∘ (Fin.val : Fin (k + 2) → ℕ)
  have hv : IsIndepFamily v :=
    (hx.map_of_injective (finCofinSubalgebra α).subtype
      (finCofinSubalgebra α).subtype_injective).comp_injective Fin.val_injective
  have hv_ne : ∀ σ : Fin (k + 2) → Bool, (minterm v σ).Nonempty := fun σ ↦
    Set.nonempty_iff_ne_empty.mpr (isIndepFamily_fin_iff.mp hv σ)
  choose pt hpt using fun τ : Fin (k + 1) → Bool ↦ hv_ne (Fin.cons b₀ τ)
  have hpt_mem : ∀ τ : Fin (k + 1) → Bool, pt τ ∈ F₀ := fun τ ↦ by
    have hle : minterm v (Fin.cons b₀ τ) ⊆ polarize (x 0).1 b₀ := by
      simpa [v] using minterm_le_polarize v (Fin.cons b₀ τ) 0
    exact hb₀.mem_toFinset.mpr (hle (hpt τ))
  let q : (Fin (k + 1) → Bool) → F₀ := fun τ ↦ ⟨pt τ, hpt_mem τ⟩
  have hq_inj : Function.Injective q := by
    intro τ₁ τ₂ hq
    by_contra hne
    have hcons_ne : (Fin.cons b₀ τ₁ : Fin (k + 2) → Bool) ≠ Fin.cons b₀ τ₂ := fun h ↦
      hne (funext fun i ↦ by simpa using congrFun h i.succ)
    have hdisj := disjoint_minterm_of_ne v hcons_ne
    have hpt_eq : pt τ₁ = pt τ₂ := congrArg Subtype.val hq
    exact Set.disjoint_left.mp hdisj (hpt τ₁) (hpt_eq ▸ hpt τ₂)
  have hcard := Fintype.card_le_of_injective q hq_inj
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe] at hcard
  have hlt : k < 2 ^ (k + 1) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
  omega

/-- Over any infinite type `α`, the incomplete infinite Boolean algebra `finCofinSubalgebra α`
admits no Boolean-independent family of full cardinality `#(finCofinSubalgebra α)`. -/
theorem not_exists_isIndepFamily_full_card_finCofinSubalgebra (α : Type u) [Infinite α] :
    ¬ ∃ x : (#(finCofinSubalgebra α)).ord.ToType → finCofinSubalgebra α, IsIndepFamily x := by
  rintro ⟨x, hx⟩
  have hinf : Infinite (#(finCofinSubalgebra α)).ord.ToType := by
    rw [Cardinal.infinite_iff, Cardinal.mk_ord_toType]
    exact Cardinal.infinite_iff.mp (instInfiniteFinCofinSubalgebra α)
  exact not_exists_isIndepFamily_nat_finCofinSubalgebra α
    ⟨x ∘ Infinite.natEmbedding (#(finCofinSubalgebra α)).ord.ToType,
      hx.comp_injective (Infinite.natEmbedding _).injective⟩

/-- **Sharpness counterexample 2 (`ℝ` specialization)**: the uncountable incomplete Boolean algebra
`finCofinSubalgebra ℝ` admits no Boolean-independent family of full cardinality
`#(finCofinSubalgebra ℝ)`. -/
theorem not_exists_isIndepFamily_full_card_finCofinSubalgebra_real :
    ¬ ∃ x : (#(finCofinSubalgebra ℝ)).ord.ToType → finCofinSubalgebra ℝ, IsIndepFamily x := by
  have : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  exact not_exists_isIndepFamily_full_card_finCofinSubalgebra ℝ

end SharpnessCounterexamples

/-! ### Stone-Duality Cantor-Cube Bridge -/

section StoneCantorCubeBridge

variable {B : Type*} [BooleanAlgebra B]

private lemma inf_polarize_le_evalBA {ι : Type*} (x : ι → B) (σ : ι → Bool) (F : Finset ι)
    (t : FreeBooleanAlgebra.Term ι) (hsub : t.vars ⊆ F) :
    (F.attach.inf fun i ↦ polarize (x i.1) (σ i.1)) ≤ polarize (t.evalBA x) (t.eval σ) := by
  induction t with
  | var j =>
    have hj : j ∈ F := hsub (by simp)
    simpa using Finset.inf_le (f := fun i : F ↦ polarize (x i.1) (σ i.1))
      (Finset.mem_attach F ⟨j, hj⟩)
  | bot => simp
  | top => simp
  | compl s ih =>
    simpa [FreeBooleanAlgebra.Term.evalBA_compl, FreeBooleanAlgebra.Term.eval_compl] using
      ih (by simpa using hsub)
  | inf t₁ t₂ ih₁ ih₂ =>
    have h₁ := ih₁ fun i hi ↦ hsub (FreeBooleanAlgebra.Term.mem_vars_inf.mpr (Or.inl hi))
    have h₂ := ih₂ fun i hi ↦ hsub (FreeBooleanAlgebra.Term.mem_vars_inf.mpr (Or.inr hi))
    rw [FreeBooleanAlgebra.Term.evalBA_inf, FreeBooleanAlgebra.Term.eval_inf]
    cases hb₁ : t₁.eval σ <;> cases hb₂ : t₂.eval σ
    · simp only [hb₁] at h₁
      simpa [compl_inf] using h₁.trans le_sup_left
    · simp only [hb₁] at h₁
      simpa [compl_inf] using h₁.trans le_sup_left
    · simp only [hb₂] at h₂
      simpa [compl_inf] using h₂.trans le_sup_right
    · simp only [hb₁, hb₂, polarize_true] at h₁ h₂ ⊢
      exact le_inf h₁ h₂
  | sup t₁ t₂ ih₁ ih₂ =>
    have h₁ := ih₁ fun i hi ↦ hsub (FreeBooleanAlgebra.Term.mem_vars_sup.mpr (Or.inl hi))
    have h₂ := ih₂ fun i hi ↦ hsub (FreeBooleanAlgebra.Term.mem_vars_sup.mpr (Or.inr hi))
    rw [FreeBooleanAlgebra.Term.evalBA_sup, FreeBooleanAlgebra.Term.eval_sup]
    cases hb₁ : t₁.eval σ <;> cases hb₂ : t₂.eval σ
    · simp only [hb₁, hb₂, polarize_false] at h₁ h₂ ⊢
      simpa [compl_sup] using le_inf h₁ h₂
    · simp only [hb₂, polarize_true] at h₂
      simpa using h₂.trans le_sup_right
    · simp only [hb₁, polarize_true] at h₁
      simpa using h₁.trans le_sup_left
    · simp only [hb₁, polarize_true] at h₁
      simpa using h₁.trans le_sup_left

/-- For any Boolean-independent family `x : ι → B`, the universal homomorphism
`FreeBooleanAlgebra.lift x : BoundedLatticeHom (FreeBooleanAlgebra ι) B` is injective. -/
theorem IsIndepFamily.injective_lift {ι : Type*} {x : ι → B} (hx : IsIndepFamily x) :
    Function.Injective (FreeBooleanAlgebra.lift x) := by
  classical
  intro a b hab
  obtain ⟨t₁, rfl⟩ := FreeBooleanAlgebra.mk_surjective a
  obtain ⟨t₂, rfl⟩ := FreeBooleanAlgebra.mk_surjective b
  refine FreeBooleanAlgebra.ext fun σ ↦ ?_
  simp only [FreeBooleanAlgebra.eval_mk]
  by_contra hne
  let F : Finset ι := t₁.vars ∪ t₂.vars
  have hm₁ := inf_polarize_le_evalBA x σ F t₁ Finset.subset_union_left
  have hm₂ := inf_polarize_le_evalBA x σ F t₂ Finset.subset_union_right
  have heval_eq : t₁.evalBA x = t₂.evalBA x := by
    simpa [FreeBooleanAlgebra.lift_mk] using hab
  rw [← heval_eq] at hm₂
  have hdisj := disjoint_polarize_of_ne (t₁.evalBA x) hne
  exact isIndepFamily_iff.mp hx F (fun i ↦ σ i.1)
    (le_bot_iff.mp ((le_inf hm₁ hm₂).trans hdisj.le_bot))

/-- **Stone Cantor-cube bridge**: every Boolean-independent family `x : ι → B` induces a continuous
surjection `C(StoneSpectrum B, ι → Bool)` from the Stone spectrum of `B` onto the Cantor cube
`ι → Bool`. -/
theorem IsIndepFamily.exists_surjective_stoneSpectrum_cantorCube {ι : Type*} {x : ι → B}
    (hx : IsIndepFamily x) :
    ∃ q : C(StoneSpectrum B, ι → Bool), Function.Surjective q := by
  let eIso : TopologicalSpace.Clopens (ι → Bool) ≃o FreeBooleanAlgebra ι :=
    (FreeBooleanAlgebra.clopensOrderIso ι).symm
  let eHom : BoundedLatticeHom (TopologicalSpace.Clopens (ι → Bool)) (FreeBooleanAlgebra ι) :=
    { toFun := eIso
      map_sup' := map_sup eIso
      map_inf' := map_inf eIso
      map_top' := map_top eIso
      map_bot' := map_bot eIso }
  let g : BoundedLatticeHom (TopologicalSpace.Clopens (ι → Bool)) B :=
    (FreeBooleanAlgebra.lift x).comp eHom
  have hg_inj : Function.Injective g := hx.injective_lift.comp eIso.injective
  have hcomap_surj : Function.Surjective (StoneSpectrum.comap g) :=
    (StoneSpectrum.surjective_comap_iff_injective g).mpr hg_inj
  let hHomeo := (StoneSpectrum.evalHomeomorph (ι → Bool)).symm
  let hMap : C(StoneSpectrum (TopologicalSpace.Clopens (ι → Bool)), ι → Bool) :=
    ⟨hHomeo, hHomeo.continuous⟩
  exact ⟨hMap.comp (StoneSpectrum.comap g), hHomeo.surjective.comp hcomap_surj⟩

end StoneCantorCubeBridge

end BooleanAlgebra
