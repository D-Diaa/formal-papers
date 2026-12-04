/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Domain.ChainComplete
public import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Algebraicity of Countable Continuous Domains and Complete Lattices

Under standard Lean axioms, this module proves the theorem of Jia, Li, and Luan (2025,
*"Separating continuous domains from algebraic domains"*): in any countable continuous
directed-complete poset `P`, whenever `x ≪ y`, there exists a compact element `k : P`
interpolating `x ≤ k ≤ y` (`Order.exists_isCompactElement_between_of_countable`). Consequently,
every countable continuous complete lattice is compactly generated
(`Order.isCompactlyGenerated_of_countable_isContinuousPreorder`).

## Main results

- `Order.exists_isCompactElement_between_of_countable`: in a countable continuous directed-complete
  poset `P`, if `Order.WayBelow x y`, then there exists a compact element `k : P` with `x ≤ k` and
  `k ≤ y`.
- `Order.isCompactlyGenerated_of_countable_isContinuousPreorder`: every countable continuous
  complete lattice is compactly generated (`IsCompactlyGenerated L`).
- `Order.isCompactlyGenerated_bool`, `Order.isCompactlyGenerated_fin_three`: non-vacuity witnesses
  on `Bool` and `Fin 3`.

## References

- [G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*][GierzEtAl1980], Springer-Verlag, Berlin–New York (1980),
  DOI `10.1007/978-3-642-67678-9`, ISBN `3-540-10111-X`, `MR614752`.
- [S. Abramsky and A. Jung, *Domain Theory*][abramsky_gabbay_maibaum_1994], in *Handbook of Logic
  in Computer Science, Vol. 3: Semantic Structures* (S. Abramsky, D. M. Gabbay, and
  T. S. E. Maibaum, eds.), Clarendon Press, Oxford (1994), pp. 1–168, ISBN `0-19-853762-X`,
  `MR1365749`.
- X. Jia, Q. Li, and X. Luan, *"Separating continuous domains from algebraic domains"* (2025).

## Tags

continuous domain, algebraic domain, compactly generated lattice, way-below relation, countable
-/

public section

namespace Order

section CountableContinuousAlgebraic

/-- A subinterval `[left, right] ⊆ [x, y]` with `left ≪ right`. -/
private structure WayBelowInterval {P : Type*} [Preorder P] (x y : P) where
  left : P
  right : P
  le_left : x ≤ left
  wayBelow : WayBelow left right
  right_le : right ≤ y

/-- Two subintervals `[loLeft, loRight]` and `[hiLeft, hiRight]` inside `[a, b]` with
`loLeft ≪ loRight`, `hiLeft ≪ hiRight`, and `¬ (hiLeft ≤ loRight)`. -/
private structure SplitIntervals {P : Type*} [Preorder P] (a b : P) where
  loLeft : P
  loRight : P
  hiLeft : P
  hiRight : P
  le_loLeft : a ≤ loLeft
  lo_wayBelow : WayBelow loLeft loRight
  loRight_le : loRight ≤ b
  le_hiLeft : a ≤ hiLeft
  hi_wayBelow : WayBelow hiLeft hiRight
  hiRight_le : hiRight ≤ b
  not_hiLeft_le_loRight : ¬ (hiLeft ≤ loRight)

section BinarySplitting

variable {P : Type*} [PartialOrder P] [IsContinuousPreorder P]

private lemma exists_split_of_not_isCompactElement_between {x y a b : P}
    (hxa : x ≤ a) (hby : b ≤ y) (hab : WayBelow a b)
    (hno : ∀ k : P, IsCompactElement k → x ≤ k → k ≤ y → False) :
    Nonempty (SplitIntervals a b) := by
  obtain ⟨c, hac, hcb⟩ := hab.exists_between
  have hc_not_comp : ¬ IsCompactElement c :=
    fun hkc ↦ hno c hkc (hxa.trans hac.le_of_preorder) (hcb.le_of_preorder.trans hby)
  obtain ⟨a₀, haa₀, ha₀c⟩ := hac.exists_between
  obtain ⟨b₀, ha₀b₀, hb₀c⟩ := ha₀c.exists_between
  have hcb₀ : ¬ (c ≤ b₀) := fun hcb₀ ↦
    hc_not_comp (wayBelow_self_iff_isCompactElement.mp (hb₀c.mono hcb₀ le_rfl))
  have hex_z : ∃ z : P, WayBelow z c ∧ ¬ (z ≤ b₀) := by
    by_contra! hall
    exact hcb₀ ((IsContinuousPreorder.isLUB_wayBelow c).2 hall)
  obtain ⟨z, hzc, hzb₀⟩ := hex_z
  obtain ⟨w, hwc, haw, hzw⟩ := IsContinuousPreorder.directedOn_wayBelow c a hac z hzc
  have hwb₀ : ¬ (w ≤ b₀) := fun hwb₀ ↦ hzb₀ (hzw.trans hwb₀)
  obtain ⟨a₁, hwa₁, ha₁c⟩ := hwc.exists_between
  obtain ⟨b₁, ha₁b₁, hb₁b⟩ := (ha₁c.mono le_rfl hcb.le_of_preorder).exists_between
  exact ⟨{
    loLeft := a₀
    loRight := b₀
    hiLeft := a₁
    hiRight := b₁
    le_loLeft := haa₀.le_of_preorder
    lo_wayBelow := ha₀b₀
    loRight_le := hb₀c.le_of_preorder.trans hcb.le_of_preorder
    le_hiLeft := haw.trans hwa₁.le_of_preorder
    hi_wayBelow := ha₁b₁
    hiRight_le := hb₁b.le_of_preorder
    not_hiLeft_le_loRight := fun ha₁b₀ ↦ hwb₀ (hwa₁.le_of_preorder.trans ha₁b₀)
  }⟩

private noncomputable def splitStep {x y : P}
    (hno : ∀ k : P, IsCompactElement k → x ≤ k → k ≤ y → False)
    (I : WayBelowInterval x y) : SplitIntervals I.left I.right :=
  Classical.choice
    (exists_split_of_not_isCompactElement_between I.le_left I.right_le I.wayBelow hno)

private noncomputable def binarySplitTree {x y : P} (hxy : WayBelow x y)
    (hno : ∀ k : P, IsCompactElement k → x ≤ k → k ≤ y → False) :
    ∀ n : ℕ, (Fin n → Bool) → WayBelowInterval x y
  | 0, _ => ⟨x, y, le_rfl, hxy, le_rfl⟩
  | n + 1, s =>
    let parent := binarySplitTree hxy hno n (Fin.init s)
    let st := splitStep hno parent
    if s (Fin.last n) then
      ⟨st.hiLeft, st.hiRight, parent.le_left.trans st.le_hiLeft, st.hi_wayBelow,
        st.hiRight_le.trans parent.right_le⟩
    else
      ⟨st.loLeft, st.loRight, parent.le_left.trans st.le_loLeft, st.lo_wayBelow,
        st.loRight_le.trans parent.right_le⟩

private lemma binarySplitTree_step_left {x y : P} (hxy : WayBelow x y)
    (hno : ∀ k : P, IsCompactElement k → x ≤ k → k ≤ y → False)
    (n : ℕ) (s : Fin (n + 1) → Bool) :
    (binarySplitTree hxy hno n (Fin.init s)).left ≤ (binarySplitTree hxy hno (n + 1) s).left := by
  dsimp only [binarySplitTree]
  split_ifs
  · exact (splitStep hno _).le_hiLeft
  · exact (splitStep hno _).le_loLeft

private lemma binarySplitTree_step_right {x y : P} (hxy : WayBelow x y)
    (hno : ∀ k : P, IsCompactElement k → x ≤ k → k ≤ y → False)
    (n : ℕ) (s : Fin (n + 1) → Bool) :
    (binarySplitTree hxy hno (n + 1) s).right ≤ (binarySplitTree hxy hno n (Fin.init s)).right := by
  dsimp only [binarySplitTree]
  split_ifs
  · exact (splitStep hno _).hiRight_le
  · exact (splitStep hno _).loRight_le

private lemma binarySplitTree_not_le {x y : P} (hxy : WayBelow x y)
    (hno : ∀ k : P, IsCompactElement k → x ≤ k → k ≤ y → False)
    (n : ℕ) (s₁ s₂ : Fin (n + 1) → Bool) (hinit : Fin.init s₁ = Fin.init s₂)
    (hs₁ : s₁ (Fin.last n) = true) (hs₂ : s₂ (Fin.last n) = false) :
    ¬ ((binarySplitTree hxy hno (n + 1) s₁).left ≤ (binarySplitTree hxy hno (n + 1) s₂).right) := by
  dsimp only [binarySplitTree]
  rw [hs₁, hs₂]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hparent :
      binarySplitTree hxy hno n (Fin.init s₁) = binarySplitTree hxy hno n (Fin.init s₂) :=
    congrArg _ hinit
  rw [hparent]
  exact (splitStep hno _).not_hiLeft_le_loRight

end BinarySplitting

private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro ⟨⟨e, he⟩⟩
  let g : ℕ → (ℕ → Bool) := Function.invFun e
  let d : ℕ → Bool := fun n ↦ !(g n n)
  have hval := congrFun (Function.leftInverse_invFun he d) (e d)
  simp [g, d] at hval

/-- **Jia--Li--Luan Interpolation Theorem**: in a countable continuous directed-complete poset
`P`, whenever `Order.WayBelow x y`, there exists a compact element `k : P` with `x ≤ k` and
`k ≤ y`. -/
theorem exists_isCompactElement_between_of_countable {P : Type*} [PartialOrder P] [Countable P]
    [IsDirectedComplete P] [IsContinuousPreorder P] {x y : P} (hxy : WayBelow x y) :
    ∃ k : P, IsCompactElement k ∧ x ≤ k ∧ k ≤ y := by
  by_contra! hno
  -- Step 1: Track nested intervals along infinite binary branches.
  let pref : (ℕ → Bool) → ∀ n : ℕ, Fin n → Bool := fun f n i ↦ f i.1
  have hpref_init : ∀ (f : ℕ → Bool) (n : ℕ), Fin.init (pref f (n + 1)) = pref f n :=
    fun _ _ ↦ rfl
  have ha_mono : ∀ (f : ℕ → Bool) {m n : ℕ}, m ≤ n →
      (binarySplitTree hxy hno m (pref f m)).left ≤
        (binarySplitTree hxy hno n (pref f n)).left := by
    intro f m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih =>
      exact ih.trans (hpref_init f k ▸ binarySplitTree_step_left hxy hno k (pref f (k + 1)))
  have hb_anti : ∀ (f : ℕ → Bool) {m n : ℕ}, m ≤ n →
      (binarySplitTree hxy hno n (pref f n)).right ≤
        (binarySplitTree hxy hno m (pref f m)).right := by
    intro f m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih =>
      exact (hpref_init f k ▸ binarySplitTree_step_right hxy hno k (pref f (k + 1))).trans ih
  have hab_cross : ∀ (f : ℕ → Bool) (m n : ℕ),
      (binarySplitTree hxy hno m (pref f m)).left ≤
        (binarySplitTree hxy hno n (pref f n)).right := by
    intro f m n
    let k := max m n
    exact (ha_mono f (le_max_left m n)).trans
      ((binarySplitTree hxy hno k (pref f k)).wayBelow.le_of_preorder.trans
        (hb_anti f (le_max_right m n)))
  -- Step 2: Form the directed supremum `Φ f` of the ascending left endpoints along each branch.
  let chain : (ℕ → Bool) → Set P :=
    fun f ↦ Set.range fun n : ℕ ↦ (binarySplitTree hxy hno n (pref f n)).left
  have hchain_ne : ∀ f : ℕ → Bool, (chain f).Nonempty := fun f ↦ ⟨_, 0, rfl⟩
  have hchain_dir : ∀ f : ℕ → Bool, DirectedOn (· ≤ ·) (chain f) := by
    rintro f _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨_, ⟨max m n, rfl⟩, ha_mono f (le_max_left m n), ha_mono f (le_max_right m n)⟩
  let Φ : (ℕ → Bool) → P := fun f ↦ directedSup (chain f) (hchain_ne f) (hchain_dir f)
  -- Step 3: Show `Φ : (ℕ → Bool) → P` is injective, contradicting `[Countable P]`.
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    by_contra hne
    have hex : ∃ n : ℕ, f n ≠ g n := Function.ne_iff.mp hne
    classical
    let n := Nat.find hex
    have hn_ne : f n ≠ g n := Nat.find_spec hex
    have hpref_eq : pref f n = pref g n := by
      ext ⟨i, hi⟩
      by_contra hneq
      exact Nat.find_min hex hi hneq
    have hbound : ∀ (u v : ℕ → Bool),
        pref u n = pref v n → u n = true → v n = false → Φ u ≠ Φ v := by
      intro u v hpref_uv hun hvn huv
      have hle_u : (binarySplitTree hxy hno (n + 1) (pref u (n + 1))).left ≤ Φ u :=
        (isLUB_directedSup (hchain_ne u) (hchain_dir u)).1 ⟨n + 1, rfl⟩
      have hle_v : Φ v ≤ (binarySplitTree hxy hno (n + 1) (pref v (n + 1))).right := by
        refine (isLUB_directedSup (hchain_ne v) (hchain_dir v)).2 ?_
        rintro _ ⟨m, rfl⟩
        exact hab_cross v m (n + 1)
      have hsplit := binarySplitTree_not_le hxy hno n (pref u (n + 1)) (pref v (n + 1))
        (by simpa [hpref_init] using hpref_uv) hun hvn
      exact hsplit (hle_u.trans (huv ▸ hle_v))
    cases hfn : f n <;> cases hgn : g n
    · exact hn_ne (hfn.trans hgn.symm)
    · exact hbound g f hpref_eq.symm hgn hfn hfg.symm
    · exact hbound f g hpref_eq hfn hgn hfg
    · exact hn_ne (hfn.trans hgn.symm)
  exact not_countable_nat_to_bool hΦ_inj.countable

/-- **Jia--Li--Luan Algebraicity Theorem**: every countable continuous complete lattice is
compactly generated (algebraic). -/
theorem isCompactlyGenerated_of_countable_isContinuousPreorder {L : Type*} [CompleteLattice L]
    [Countable L] [IsContinuousPreorder L] : IsCompactlyGenerated L where
  exists_isLUB a := by
    refine ⟨{k : L | IsCompactElement k ∧ k ≤ a}, fun _ hk ↦ hk.1,
      ⟨fun _ hk ↦ hk.2, fun b hb ↦ ?_⟩⟩
    refine (IsContinuousPreorder.isLUB_wayBelow a).2 fun x hxa ↦ ?_
    obtain ⟨k, hkc, hxk, hka⟩ := exists_isCompactElement_between_of_countable hxa
    exact hxk.trans (hb ⟨hkc, hka⟩)

/-- Non-vacuity witness: `Bool` is a compactly generated complete lattice. -/
theorem isCompactlyGenerated_bool : IsCompactlyGenerated Bool :=
  isCompactlyGenerated_of_countable_isContinuousPreorder

/-- Non-vacuity witness: the three-element chain `Fin 3` is a compactly generated complete
lattice. -/
theorem isCompactlyGenerated_fin_three : IsCompactlyGenerated (Fin 3) :=
  isCompactlyGenerated_of_countable_isContinuousPreorder

end CountableContinuousAlgebraic

end Order
