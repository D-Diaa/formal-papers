module

public import PaperLib.SetTheory.Descriptive.SacksTree

/-!
# Blass Skew Sacks Trees, Prescribed Splitting Growth, and Translate Intersections

This module develops Blass skew Sacks trees (`Descriptive.Tree.IsSkewTree`) on `Descriptive.tree A`,
establishing downward openness, translation invariance, Blass's density theorem with prescribed
minimum splitting-level growth, and sharp cardinality bounds on intersections of skew tree bodies
with nonzero translates, organized into four sections:

1. **`SkewBasics`**: `IsSkewTree` (Sacks trees with at most one splitting node per level), downward
   openness `IsSkewTree.le_sacks`, and additive group translation invariance
   `isSkewTree_translate_iff`.
2. **`BlassDensity`**: zero-level identity `minSplitLevel_zero`, Blass's density theorem with
   prescribed splitting growth `exists_isSkewTree_le_and_le_minSplitLevel` (constructing a skew
   Sacks subtree `q ≤ p` with `g n ≤ minSplitLevel q n` for all `1 ≤ n` and
   `g ≤ᶠ[Filter.atTop] minSplitLevel q`), zero-anchored specialization
   `exists_isSkewTree_le_and_forall_le_minSplitLevel`, and plain Blass density
   `exists_isSkewTree_le`.
3. **`TranslateIntersections`**: evaluation injectivity `IsSkewTree.injOn_eval_inter_body_translate`
   at the first nonzero coordinate over `[AddGroup A]`, the finite-alphabet bound
   `IsSkewTree.finite_and_ncard_inter_body_translate_le` (`≤ Nat.card A`) and Sacks incompatibility
   `IsSkewTree.not_compatible_translate`, and on `tree (ZMod 2)` the two-point bound
   `IsSkewTree.card_inter_body_translate_le_two`, the exact `{0, 2}` cardinality dichotomy
   `IsSkewTree.ncard_inter_body_image_add_eq_zero_or_two`, and attainment
   `IsSkewTree.exists_ncard_inter_body_translate_eq_two`.
4. **`Witnesses`**: existence of a skew Sacks tree attaining the two-point translate-intersection
   bound alongside non-skewness of the full binary tree
   (`exists_isSkewTree_and_not_isSkewTree_zmod2`).

## Main declarations

- `Descriptive.Tree.IsSkewTree`, `Descriptive.Tree.not_isSkewTree_bot`,
  `Descriptive.Tree.IsSkewTree.le_sacks`, `Descriptive.Tree.isSkewTree_translate_iff`.
- `Descriptive.Tree.minSplitLevel_zero`,
  `Descriptive.Tree.exists_isSkewTree_le_and_le_minSplitLevel`,
  `Descriptive.Tree.exists_isSkewTree_le_and_forall_le_minSplitLevel`,
  `Descriptive.Tree.exists_isSkewTree_le`.
- `Descriptive.Tree.IsSkewTree.injOn_eval_inter_body_translate`,
  `Descriptive.Tree.IsSkewTree.finite_and_ncard_inter_body_translate_le`,
  `Descriptive.Tree.IsSkewTree.not_compatible_translate`,
  `Descriptive.Tree.IsSkewTree.card_inter_body_translate_le_two`,
  `Descriptive.Tree.IsSkewTree.ncard_inter_body_image_add_eq_zero_or_two`,
  `Descriptive.Tree.IsSkewTree.exists_ncard_inter_body_translate_eq_two`.
- `Descriptive.Tree.exists_isSkewTree_and_not_isSkewTree_zmod2`.
-/

public section

open Filter Function PiNat Set

namespace Descriptive.Tree

private lemma prefix_of_prefix_of_length_le {α : Type*} {a b c : List α}
    (ha : a <+: c) (hb : b <+: c) (hle : a.length ≤ b.length) : a <+: b := by
  obtain ⟨r, rfl⟩ := hb
  have ha' := congrArg (List.take a.length) (List.prefix_iff_eq_take.mp ha)
  rw [List.take_length, List.take_take, min_self, List.take_append_of_le_length hle] at ha'
  exact List.prefix_iff_eq_take.mpr ha'

private lemma eq_of_prefix_of_prefix_of_length_eq {α : Type*} {a b c : List α}
    (ha : a <+: c) (hb : b <+: c) (heq : a.length = b.length) : a = b :=
  (prefix_of_prefix_of_length_le ha hb heq.le).eq_of_length heq

section SkewBasics

variable {A : Type*} {R T : tree A}

/-- A descriptive tree `T` is a **Blass skew Sacks tree** (`IsSkewTree T`) if it is a Sacks tree
and has at most one splitting node at each level `n : ℕ`. -/
@[expose]
def IsSkewTree (T : tree A) : Prop :=
  IsSacksTree T ∧ ∀ n : ℕ, {u : List A | u.length = n ∧ IsSplittingNode T u}.Subsingleton

lemma isSkewTree_def (T : tree A) :
    IsSkewTree T = (IsSacksTree T ∧
      ∀ n : ℕ, {u : List A | u.length = n ∧ IsSplittingNode T u}.Subsingleton) := rfl

lemma isSkewTree_iff :
    IsSkewTree T ↔ IsSacksTree T ∧
      ∀ n : ℕ, {u : List A | u.length = n ∧ IsSplittingNode T u}.Subsingleton := Iff.rfl

/-- Every skew tree is a Sacks tree. -/
lemma IsSkewTree.isSacksTree (hT : IsSkewTree T) : IsSacksTree T := hT.1

/-- A skew tree has at most one splitting node of any given length `n`. -/
lemma IsSkewTree.subsingleton_splitting (hT : IsSkewTree T) (n : ℕ) :
    {u : List A | u.length = n ∧ IsSplittingNode T u}.Subsingleton := hT.2 n

/-- The empty tree `⊥` is not skew. -/
@[simp]
theorem not_isSkewTree_bot : ¬ IsSkewTree (⊥ : tree A) :=
  fun h ↦ not_isSacksTree_bot h.isSacksTree

/-- Downward openness of skewness: any Sacks subtree `R ≤ T` of a skew tree `T` is skew. -/
theorem IsSkewTree.le_sacks (hT : IsSkewTree T) (hR : IsSacksTree R) (hRT : R ≤ T) :
    IsSkewTree R :=
  ⟨hR, fun n ↦ (hT.2 n).anti fun _ ⟨hlen, hu⟩ ↦ ⟨hlen, hu.mono hRT⟩⟩

/-- Additive group translation preserves `IsSkewTree`. -/
@[simp]
theorem isSkewTree_translate_iff [AddGroup A] {t : ℕ → A} {T : tree A} :
    IsSkewTree (translate t T) ↔ IsSkewTree T := by
  have hfwd : ∀ (x : ℕ → A) (S : tree A), IsSkewTree S → IsSkewTree (translate x S) := by
    intro x S hS
    refine ⟨isSacksTree_translate_iff.mpr hS.isSacksTree, fun n u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have heq := hS.2 n
      ⟨by rw [List.length_ofFn, hu₁.1], isSplittingNode_translate_iff.mp hu₁.2⟩
      ⟨by rw [List.length_ofFn, hu₂.1], isSplittingNode_translate_iff.mp hu₂.2⟩
    refine List.ext_getElem (hu₁.1.trans hu₂.1.symm) fun i hi₁ hi₂ ↦ ?_
    have hget := congrArg (fun l : List A ↦ l[i]?) heq
    simp only [List.getElem?_ofFn, hi₁, hi₂, ↓reduceDIte, Option.some.injEq] at hget
    exact sub_left_inj.mp hget
  exact ⟨fun h ↦ by simpa using hfwd (-t) (translate t T) h, hfwd t T⟩

end SkewBasics

section BlassDensity

variable {A : Type*}

/-- At index `0`, `minSplitLevel T 0 = 0` for every Sacks tree `T`. -/
@[simp]
theorem minSplitLevel_zero {T : tree A} (hT : IsSacksTree T) : minSplitLevel T 0 = 0 :=
  Nat.eq_zero_of_le_zero (minSplitLevel_le_length_of_le hT.nil_mem (Nat.zero_le _))

private noncomputable def extendSteps {p : tree A} (hp : IsPruned p) (w : List A) (hw : w ∈ p) :
    ℕ → {z : List A // z ∈ p}
  | 0 => ⟨w, hw⟩
  | k + 1 =>
    let z := extendSteps hp w hw k
    let hex := isPruned_iff.mp hp z.2
    ⟨z.1 ++ [hex.choose], hex.choose_spec⟩

private noncomputable def extendTo {p : tree A} (hp : IsPruned p) (w : List A) (hw : w ∈ p)
    (L : ℕ) : {z : List A // z ∈ p} :=
  extendSteps hp w hw (L - w.length)

private lemma extendTo_length {p : tree A} (hp : IsPruned p) {w : List A} (hw : w ∈ p) {L : ℕ}
    (hL : w.length ≤ L) : (extendTo hp w hw L).1.length = L := by
  have hlen (k : ℕ) : (extendSteps hp w hw k).1.length = w.length + k := by
    induction k with
    | zero => simp [extendSteps]
    | succ k ih => simp [extendSteps, ih, Nat.add_assoc]
  rw [extendTo, hlen, Nat.add_sub_cancel' hL]

private lemma prefix_extendTo {p : tree A} (hp : IsPruned p) {w : List A} (hw : w ∈ p) (L : ℕ) :
    w <+: (extendTo hp w hw L).1 := by
  have hmono (k : ℕ) : w <+: (extendSteps hp w hw k).1 := by
    induction k with
    | zero => exact List.prefix_refl _
    | succ _ ih => exact ih.trans (List.prefix_append _ _)
  exact hmono _

private lemma extendTo_congr {p : tree A} (hp : IsPruned p) {w₁ w₂ : List A}
    (hw₁ : w₁ ∈ p) (hw₂ : w₂ ∈ p) (heq : w₁ = w₂) (L : ℕ) :
    (extendTo hp w₁ hw₁ L).1 = (extendTo hp w₂ hw₂ L).1 := by
  subst heq; rfl

private noncomputable def splitChild {p : tree A} {v : List A} (hv : IsSplittingNode p v)
    (b : Bool) : {z : List A // z ∈ p} :=
  let h := (isSplittingNode_iff.mp hv).2
  if b then ⟨v ++ [h.choose_spec.choose], h.choose_spec.choose_spec.2.2⟩
  else ⟨v ++ [h.choose], h.choose_spec.choose_spec.2.1⟩

private lemma splitChild_length {p : tree A} {v : List A} (hv : IsSplittingNode p v) (b : Bool) :
    (splitChild hv b).1.length = v.length + 1 := by
  cases b <;> simp [splitChild]

private lemma prefix_splitChild {p : tree A} {v : List A} (hv : IsSplittingNode p v) (b : Bool) :
    v <+: (splitChild hv b).1 := by
  cases b <;> exact List.prefix_append v _

private lemma exists_splitChild_eq {p : tree A} {v : List A} (hv : IsSplittingNode p v) :
    ∃ c₀ c₁ : A, c₀ ≠ c₁ ∧
      (splitChild hv false).1 = v ++ [c₀] ∧ (splitChild hv true).1 = v ++ [c₁] := by
  let h := (isSplittingNode_iff.mp hv).2
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, rfl, rfl⟩

private noncomputable def skewInnerLoop {p : tree A} (hp : IsSacksTree p) {n : ℕ}
    (e : (Fin n → Bool) ≃ Fin (2 ^ n)) (H₀ : ℕ)
    (ψ₀ : (Fin n → Bool) → {z : List A // z ∈ p}) :
    ℕ → ℕ × ((Fin n → Bool) → Bool → {z : List A // z ∈ p})
  | 0 => (H₀, fun u _ ↦ ψ₀ u)
  | k + 1 =>
    let prev := skewInnerLoop hp e H₀ ψ₀ k
    if hk : k < 2 ^ n then
      let uk := e.symm ⟨k, hk⟩
      let hs := hp.exists_isSplittingNode (prev.2 uk false).2
      let v := hs.choose
      (v.length + 1, fun u b ↦
        if u = uk then splitChild hs.choose_spec.2 b
        else extendTo hp.isPruned (prev.2 u b).1 (prev.2 u b).2 (v.length + 1))
    else prev

private noncomputable def skewSplitNode {p : tree A} (hp : IsSacksTree p) {n : ℕ}
    (e : (Fin n → Bool) ≃ Fin (2 ^ n)) (H₀ : ℕ) (ψ₀ : (Fin n → Bool) → {z : List A // z ∈ p})
    (k : ℕ) (hk : k < 2 ^ n) : List A :=
  (hp.exists_isSplittingNode
    ((skewInnerLoop hp e H₀ ψ₀ k).2 (e.symm ⟨k, hk⟩) false).2).choose

private lemma skewSplitNode_congr {p : tree A} (hp : IsSacksTree p) {n : ℕ}
    (e : (Fin n → Bool) ≃ Fin (2 ^ n)) (H₀ : ℕ) (ψ₀ : (Fin n → Bool) → {z : List A // z ∈ p})
    {j₁ j₂ : ℕ} (h : j₁ = j₂) (hj₁ : j₁ < 2 ^ n) (hj₂ : j₂ < 2 ^ n) :
    skewSplitNode hp e H₀ ψ₀ j₁ hj₁ = skewSplitNode hp e H₀ ψ₀ j₂ hj₂ := by
  subst h; rfl

private lemma skewInnerLoop_eq_of_le {p : tree A} (hp : IsSacksTree p) {n : ℕ}
    (e : (Fin n → Bool) ≃ Fin (2 ^ n)) (H₀ : ℕ) (ψ₀ : (Fin n → Bool) → {z : List A // z ∈ p})
    (m : ℕ) (u : Fin n → Bool) (hmu : m ≤ (e u).1) :
    ((skewInnerLoop hp e H₀ ψ₀ m).2 u false).1 =
      ((skewInnerLoop hp e H₀ ψ₀ m).2 u true).1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (Nat.le_of_succ_le hmu)
    by_cases hm : m < 2 ^ n
    · have huk : u ≠ e.symm ⟨m, hm⟩ := fun h ↦ by
        have : (e u).1 = m := by rw [h, e.apply_symm_apply]
        omega
      simp only [skewInnerLoop, hm, ↓reduceDIte, huk, ↓reduceIte]
      exact extendTo_congr hp.isPruned _ _ ih' _
    · simp only [skewInnerLoop, hm, ↓reduceDIte]
      exact ih'

private lemma skewInnerLoop_props {p : tree A} (hp : IsSacksTree p) {n : ℕ}
    (e : (Fin n → Bool) ≃ Fin (2 ^ n)) (H₀ : ℕ) (ψ₀ : (Fin n → Bool) → {z : List A // z ∈ p})
    (hψ : ∀ u, (ψ₀ u).1.length = H₀) :
    let F := skewInnerLoop hp e H₀ ψ₀
    (∀ m u b, ((F m).2 u b).1.length = (F m).1) ∧
    (∀ {j k}, j ≤ k → (F j).1 ≤ (F k).1) ∧
    (∀ {j k}, j ≤ k → ∀ u b, ((F j).2 u b).1 <+: ((F k).2 u b).1) := by
  have hlen : ∀ m u b,
      ((skewInnerLoop hp e H₀ ψ₀ m).2 u b).1.length = (skewInnerLoop hp e H₀ ψ₀ m).1 := by
    intro m; induction m with
    | zero => exact fun u _ ↦ hψ u
    | succ m ihm =>
      intro u b
      by_cases hm : m < 2 ^ n
      · simp only [skewInnerLoop, hm, ↓reduceDIte]
        split_ifs with huk
        · exact splitChild_length _ b
        · refine extendTo_length hp.isPruned _ ?_
          have h1 := (hp.exists_isSplittingNode
            ((skewInnerLoop hp e H₀ ψ₀ m).2 (e.symm ⟨m, hm⟩) false).2).choose_spec.1.length_le
          rw [ihm] at h1; rw [ihm]; omega
      · simp only [skewInnerLoop, hm, ↓reduceDIte]
        exact ihm u b
  have hstep_fst (m : ℕ) : (skewInnerLoop hp e H₀ ψ₀ m).1 ≤
      (skewInnerLoop hp e H₀ ψ₀ (m + 1)).1 := by
    by_cases hm : m < 2 ^ n
    · simp only [skewInnerLoop, hm, ↓reduceDIte]
      have h1 := (hp.exists_isSplittingNode
        ((skewInnerLoop hp e H₀ ψ₀ m).2 (e.symm ⟨m, hm⟩) false).2).choose_spec.1.length_le
      rw [hlen] at h1; omega
    · simp only [skewInnerLoop, hm, ↓reduceDIte, le_rfl]
  have hstep_pref (m : ℕ) (u : Fin n → Bool) (b : Bool) :
      ((skewInnerLoop hp e H₀ ψ₀ m).2 u b).1 <+:
        ((skewInnerLoop hp e H₀ ψ₀ (m + 1)).2 u b).1 := by
    by_cases hm : m < 2 ^ n
    · let hs := hp.exists_isSplittingNode
        ((skewInnerLoop hp e H₀ ψ₀ m).2 (e.symm ⟨m, hm⟩) false).2
      simp only [skewInnerLoop, hm, ↓reduceDIte]
      split_ifs with huk
      · subst huk
        have heq_b : ((skewInnerLoop hp e H₀ ψ₀ m).2 (e.symm ⟨m, hm⟩) b).1 =
            ((skewInnerLoop hp e H₀ ψ₀ m).2 (e.symm ⟨m, hm⟩) false).1 := by
          cases b
          · rfl
          · exact (skewInnerLoop_eq_of_le hp e H₀ ψ₀ m _ (by rw [e.apply_symm_apply])).symm
        rw [heq_b]
        exact hs.choose_spec.1.trans (prefix_splitChild hs.choose_spec.2 b)
      · exact prefix_extendTo hp.isPruned _ _
    · simp only [skewInnerLoop, hm, ↓reduceDIte]
      exact List.prefix_refl _
  refine ⟨hlen, fun {j k} hjk ↦ ?_, fun {j k} hjk u b ↦ ?_⟩
  · induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (hstep_fst k)
  · induction k, hjk using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ k _ ih => exact ih.trans (hstep_pref k u b)

private lemma skewInnerLoop_split_inv {p : tree A} (hp : IsSacksTree p) {n : ℕ}
    (e : (Fin n → Bool) ≃ Fin (2 ^ n)) (H₀ : ℕ) (ψ₀ : (Fin n → Bool) → {z : List A // z ∈ p})
    (hψ : ∀ u, (ψ₀ u).1.length = H₀) :
    ∀ m : ℕ,
      let F := skewInnerLoop hp e H₀ ψ₀
      (∀ u, (e u).1 < m →
        let j := (e u).1; let hj : j < 2 ^ n := (e u).isLt
        ∃ c₀ c₁ : A, c₀ ≠ c₁ ∧
          skewSplitNode hp e H₀ ψ₀ j hj ++ [c₀] <+: ((F m).2 u false).1 ∧
          skewSplitNode hp e H₀ ψ₀ j hj ++ [c₁] <+: ((F m).2 u true).1) ∧
      (∀ w c₀ c₁ u b₀ b₁, c₀ ≠ c₁ →
        w ++ [c₀] <+: ((F m).2 u b₀).1 → w ++ [c₁] <+: ((F m).2 u b₁).1 →
        ∃ j < m, ∃ hj : j < 2 ^ n, w = skewSplitNode hp e H₀ ψ₀ j hj) ∧
      (∀ j < m, ∀ hj : j < 2 ^ n,
        H₀ ≤ (skewSplitNode hp e H₀ ψ₀ j hj).length ∧
        (F j).1 ≤ (skewSplitNode hp e H₀ ψ₀ j hj).length ∧
        (skewSplitNode hp e H₀ ψ₀ j hj).length < (F (j + 1)).1 ∧
        (ψ₀ (e.symm ⟨j, hj⟩)).1 <+: skewSplitNode hp e H₀ ψ₀ j hj) := by
  obtain ⟨hlen, hmono, hpref⟩ := skewInnerLoop_props hp e H₀ ψ₀ hψ
  intro m; induction m with
  | zero =>
    refine ⟨fun _ hu ↦ absurd hu (Nat.not_lt_zero _), fun _ _ _ _ _ _ hc hp₀ hp₁ ↦
      absurd (eq_of_prefix_of_prefix_of_length_eq hp₀ hp₁ (by simp)) (by simpa using hc),
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    rcases ih with ⟨ih_ne, ih_split, ih_bnd⟩
    by_cases hm : m < 2 ^ n
    · let F := skewInnerLoop hp e H₀ ψ₀
      let uk := e.symm ⟨m, hm⟩
      let hs := hp.exists_isSplittingNode ((F m).2 uk false).2
      let v := skewSplitNode hp e H₀ ψ₀ m hm
      have hv_def : v = hs.choose := rfl
      have hm_bnd : H₀ ≤ v.length ∧ (F m).1 ≤ v.length ∧ v.length < (F (m + 1)).1 ∧
          (ψ₀ uk).1 <+: v := by
        have h_ψv : (ψ₀ uk).1 <+: v := (hpref (Nat.zero_le m) uk false).trans hs.choose_spec.1
        have hlen_m : (F m).1 ≤ v.length := by
          rw [← hlen m uk false]; exact hs.choose_spec.1.length_le
        have hsucc : (F (m + 1)).1 = v.length + 1 := by
          simp only [F, skewInnerLoop, hm, ↓reduceDIte, ← hv_def]
        exact ⟨(hψ uk).symm.trans_le h_ψv.length_le, hlen_m, by omega, h_ψv⟩
      have hbnd' : ∀ j < m + 1, ∀ hj : j < 2 ^ n,
          H₀ ≤ (skewSplitNode hp e H₀ ψ₀ j hj).length ∧
          (F j).1 ≤ (skewSplitNode hp e H₀ ψ₀ j hj).length ∧
          (skewSplitNode hp e H₀ ψ₀ j hj).length < (F (j + 1)).1 ∧
          (ψ₀ (e.symm ⟨j, hj⟩)).1 <+: skewSplitNode hp e H₀ ψ₀ j hj := fun j hj hj2 ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact ih_bnd j hlt hj2
        · exact hm_bnd
      obtain ⟨a₀, a₁, ha₀₁, hch₀, hch₁⟩ := exists_splitChild_eq hs.choose_spec.2
      have hstep_uk (b : Bool) : ((F (m + 1)).2 uk b).1 =
          v ++ [if b then a₁ else a₀] := by
        simp only [F, skewInnerLoop, hm, ↓reduceDIte, uk, ↓reduceIte]
        cases b
        · rw [hch₀, ← hv_def]; rfl
        · rw [hch₁, ← hv_def]; rfl
      refine ⟨fun u hu ↦ ?_, fun w c₀ c₁ u b₀ b₁ hc hp₀ hp₁ ↦ ?_, hbnd'⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heqm
        · obtain ⟨c₀, c₁, hc, h₀, h₁⟩ := ih_ne u hlt
          exact ⟨c₀, c₁, hc, h₀.trans (hpref (Nat.le_succ m) u false),
            h₁.trans (hpref (Nat.le_succ m) u true)⟩
        · have hu_eq : u = uk := by rw [← e.symm_apply_apply u]; congr 1; exact Fin.ext heqm
          have hnode : skewSplitNode hp e H₀ ψ₀ (e u).1 (e u).isLt = v :=
            skewSplitNode_congr hp e H₀ ψ₀ heqm (e u).isLt hm
          refine ⟨a₀, a₁, ha₀₁, ?_, ?_⟩
          · rw [hnode, hu_eq, hstep_uk false]; exact List.prefix_refl _
          · rw [hnode, hu_eq, hstep_uk true]; exact List.prefix_refl _
      · rcases lt_or_ge w.length (F m).1 with hw_lt | hw_ge
        · dsimp only [F] at hw_lt
          have h0 : (w ++ [c₀]).length ≤ ((F m).2 u b₀).1.length := by
            dsimp only [F]; rw [hlen, List.length_append, List.length_singleton]; omega
          have h1 : (w ++ [c₁]).length ≤ ((F m).2 u b₁).1.length := by
            dsimp only [F]; rw [hlen, List.length_append, List.length_singleton]; omega
          obtain ⟨j, hj, hj2, hwj⟩ := ih_split w c₀ c₁ u b₀ b₁ hc
            (prefix_of_prefix_of_length_le hp₀ (hpref (Nat.le_succ m) u b₀) h0)
            (prefix_of_prefix_of_length_le hp₁ (hpref (Nat.le_succ m) u b₁) h1)
          exact ⟨j, Nat.lt_succ_of_lt hj, hj2, hwj⟩
        · by_cases hu_eq : u = uk
          · rw [hu_eq, hstep_uk b₀] at hp₀; rw [hu_eq, hstep_uk b₁] at hp₁
            have hw_len : w.length = v.length := by
              by_contra hne
              have hlw : (w ++ [c₀]).length ≤ v.length := by
                have hle := hp₀.length_le
                simp only [List.length_append, List.length_singleton] at hle ⊢
                omega
              have hv0 := prefix_of_prefix_of_length_le hp₀ (List.prefix_append v _) hlw
              have hv1 := prefix_of_prefix_of_length_le hp₁ (List.prefix_append v _)
                (by simpa only [List.length_append, List.length_singleton] using hlw)
              exact absurd (eq_of_prefix_of_prefix_of_length_eq hv0 hv1 (by simp))
                (by simpa using hc)
            exact ⟨m, Nat.lt_succ_self m, hm, eq_of_prefix_of_prefix_of_length_eq
              ((List.prefix_append w [c₀]).trans hp₀) (List.prefix_append v _) hw_len⟩
          · exfalso
            have hmu : (e u).1 ≠ m := fun heq ↦ hu_eq (by
              rw [← e.symm_apply_apply u]; congr 1; exact Fin.ext heq)
            rcases lt_or_gt_of_ne hmu with hlt | hgt
            · have hb : b₀ ≠ b₁ := fun hbe ↦ by
                subst hbe
                exact absurd (eq_of_prefix_of_prefix_of_length_eq hp₀ hp₁ (by simp))
                  (by simpa using hc)
              obtain ⟨d₀, d₁, hd, h_d0, h_d1⟩ := ih_ne u hlt
              have hd0' := h_d0.trans (hpref (Nat.le_succ m) u false)
              have hd1' := h_d1.trans (hpref (Nat.le_succ m) u true)
              let vj := skewSplitNode hp e H₀ ψ₀ (e u).1 (e u).isLt
              have hvj_lt : (vj ++ [d₀]).length ≤ w.length := by
                have h1 : vj.length < (skewInnerLoop hp e H₀ ψ₀ ((e u).1 + 1)).1 :=
                  (ih_bnd (e u).1 hlt (e u).isLt).2.2.1
                have h2 : (skewInnerLoop hp e H₀ ψ₀ ((e u).1 + 1)).1 ≤
                    (skewInnerLoop hp e H₀ ψ₀ m).1 := hmono (show (e u).1 + 1 ≤ m from hlt)
                have h3 : (skewInnerLoop hp e H₀ ψ₀ m).1 ≤ w.length := hw_ge
                simp only [List.length_append, List.length_singleton]; omega
              have hvj_lt' : (vj ++ [d₁]).length ≤ w.length := by
                simpa only [List.length_append, List.length_singleton] using hvj_lt
              have hp0w := (List.prefix_append w [c₀]).trans hp₀
              have hp1w := (List.prefix_append w [c₁]).trans hp₁
              cases b₀ <;> cases b₁
              · exact hb rfl
              · exact absurd (eq_of_prefix_of_prefix_of_length_eq
                  (prefix_of_prefix_of_length_le hd0' hp0w hvj_lt)
                  (prefix_of_prefix_of_length_le hd1' hp1w hvj_lt') (by simp)) (by simpa using hd)
              · exact absurd (eq_of_prefix_of_prefix_of_length_eq
                  (prefix_of_prefix_of_length_le hd0' hp1w hvj_lt)
                  (prefix_of_prefix_of_length_le hd1' hp0w hvj_lt') (by simp)) (by simpa using hd)
              · exact hb rfl
            · have heq_m1 : ((F (m + 1)).2 u false).1 = ((F (m + 1)).2 u true).1 := by
                simp only [F, skewInnerLoop, hm, ↓reduceDIte, hu_eq, uk, ↓reduceIte]
                exact extendTo_congr hp.isPruned _ _
                  (skewInnerLoop_eq_of_le hp e H₀ ψ₀ m u hgt.le) _
              have h_same : ((F (m + 1)).2 u b₀).1 = ((F (m + 1)).2 u b₁).1 := by
                cases b₀ <;> cases b₁ <;> simp [heq_m1]
              exact absurd (eq_of_prefix_of_prefix_of_length_eq hp₀ (h_same ▸ hp₁) (by simp))
                (by simpa using hc)
    · have heq_step : skewInnerLoop hp e H₀ ψ₀ (m + 1) = skewInnerLoop hp e H₀ ψ₀ m := by
        simp [skewInnerLoop, hm]
      refine ⟨fun u _ ↦ ?_, fun w c₀ c₁ u b₀ b₁ hc hp₀ hp₁ ↦ ?_,
        fun j _ hj2 ↦ ih_bnd j (lt_of_lt_of_le hj2 (not_lt.mp hm)) hj2⟩
      · rw [heq_step]; exact ih_ne u (lt_of_lt_of_le (e u).isLt (not_lt.mp hm))
      · rw [heq_step] at hp₀ hp₁
        obtain ⟨j, hj, hj2, hwj⟩ := ih_split w c₀ c₁ u b₀ b₁ hc hp₀ hp₁
        exact ⟨j, Nat.lt_succ_of_lt hj, hj2, hwj⟩

private noncomputable def finBoolEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

private noncomputable def skewStage {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ) :
    (n : ℕ) → ℕ × ((Fin n → Bool) → {z : List A // z ∈ p})
  | 0 => ⟨0, fun _ ↦ ⟨[], hp.nil_mem⟩⟩
  | n + 1 =>
    let prev := skewStage hp g n
    let H₀ := max prev.1 (g (n + 1))
    let ψ₀ : (Fin n → Bool) → {z : List A // z ∈ p} :=
      fun u ↦ extendTo hp.isPruned (prev.2 u).1 (prev.2 u).2 H₀
    let res := skewInnerLoop hp (finBoolEquiv n) H₀ ψ₀ (2 ^ n)
    ⟨res.1, fun u ↦ res.2 (Fin.init u) (u (Fin.last n))⟩

private noncomputable def skewStageH₀ {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ) (n : ℕ) :
    ℕ := max (skewStage hp g n).1 (g (n + 1))

private noncomputable def skewStageΨ₀ {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ) (n : ℕ) :
    (Fin n → Bool) → {z : List A // z ∈ p} :=
  fun u ↦ extendTo hp.isPruned ((skewStage hp g n).2 u).1 ((skewStage hp g n).2 u).2
    (skewStageH₀ hp g n)

private lemma skewStage_length {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ) (n : ℕ)
    (u : Fin n → Bool) : ((skewStage hp g n).2 u).1.length = (skewStage hp g n).1 := by
  induction n with
  | zero => simp [skewStage]
  | succ n ih =>
    exact (skewInnerLoop_props hp _ _ _
      (fun v ↦ extendTo_length hp.isPruned _ ((ih v).symm ▸ le_max_left _ _))).1 _ _ _

private lemma skewStageΨ₀_length {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ) (n : ℕ)
    (u : Fin n → Bool) : (skewStageΨ₀ hp g n u).1.length = skewStageH₀ hp g n :=
  extendTo_length hp.isPruned _ ((skewStage_length hp g n u).symm ▸ le_max_left _ _)

private lemma skewStage_prefix_init {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ) (n : ℕ)
    (v : Fin (n + 1) → Bool) :
    ((skewStage hp g n).2 (Fin.init v)).1 <+: ((skewStage hp g (n + 1)).2 v).1 :=
  (prefix_extendTo hp.isPruned _ _).trans
    ((skewInnerLoop_props hp (finBoolEquiv n) _ _ (skewStageΨ₀_length hp g n)).2.2
      (Nat.zero_le _) _ _)

private lemma skewStage_max_lt_succ {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ) (n : ℕ) :
    skewStageH₀ hp g n < (skewStage hp g (n + 1)).1 := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have h1 : skewStageH₀ hp g n <
      (skewInnerLoop hp (finBoolEquiv n) (skewStageH₀ hp g n) (skewStageΨ₀ hp g n) 1).1 := by
    simp only [skewInnerLoop, hpos, ↓reduceDIte]
    have hv := (hp.exists_isSplittingNode
      (skewStageΨ₀ hp g n ((finBoolEquiv n).symm ⟨0, hpos⟩)).2).choose_spec.1.length_le
    rw [skewStageΨ₀_length] at hv; omega
  exact lt_of_lt_of_le h1
    ((skewInnerLoop_props hp (finBoolEquiv n) _ _ (skewStageΨ₀_length hp g n)).2.1 hpos)

private lemma skewStage_lt_succ {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ) (n : ℕ) :
    (skewStage hp g n).1 < (skewStage hp g (n + 1)).1 :=
  lt_of_le_of_lt (le_max_left _ _) (skewStage_max_lt_succ hp g n)

private lemma skewStage_take_eq {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ) (n : ℕ)
    {w : List A} {v : Fin (n + 1) → Bool} (hlo : (skewStage hp g n).1 ≤ w.length)
    (hw : w <+: ((skewStage hp g (n + 1)).2 v).1) :
    ((skewStage hp g n).2 (Fin.init v)).1 = w.take (skewStage hp g n).1 :=
  eq_of_prefix_of_prefix_of_length_eq (skewStage_prefix_init hp g n v)
    ((List.take_prefix (skewStage hp g n).1 w).trans hw)
    (by rw [skewStage_length, List.length_take_of_le hlo])

private lemma skewStage_inj {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ) (n : ℕ)
    {u₁ u₂ : Fin n → Bool} (hne : u₁ ≠ u₂) :
    ((skewStage hp g n).2 u₁).1 ≠ ((skewStage hp g n).2 u₂).1 := by
  induction n with
  | zero => exact False.elim (hne (Subsingleton.elim u₁ u₂))
  | succ n ih =>
    intro heq
    by_cases hinit : Fin.init u₁ = Fin.init u₂
    · have hlast : u₁ (Fin.last n) ≠ u₂ (Fin.last n) := fun hl ↦ hne
        (by rw [← Fin.snoc_init_self u₁, ← Fin.snoc_init_self u₂, hinit, hl])
      obtain ⟨c₀, c₁, hc, h₀, h₁⟩ :=
        (skewInnerLoop_split_inv hp (finBoolEquiv n) (skewStageH₀ hp g n) (skewStageΨ₀ hp g n)
          (skewStageΨ₀_length hp g n) (2 ^ n)).1 (Fin.init u₁) ((finBoolEquiv n _).isLt)
      change ((skewInnerLoop hp (finBoolEquiv n) (skewStageH₀ hp g n) (skewStageΨ₀ hp g n)
          (2 ^ n)).2 (Fin.init u₁) (u₁ (Fin.last n))).1 =
        ((skewInnerLoop hp (finBoolEquiv n) (skewStageH₀ hp g n) (skewStageΨ₀ hp g n)
          (2 ^ n)).2 (Fin.init u₂) (u₂ (Fin.last n))).1 at heq
      rw [← hinit] at heq
      cases hb₁ : u₁ (Fin.last n) <;> cases hb₂ : u₂ (Fin.last n)
      · exact hlast (hb₁.trans hb₂.symm)
      · rw [hb₁, hb₂] at heq
        have h_eq := eq_of_prefix_of_prefix_of_length_eq h₀ (heq ▸ h₁) (by simp)
        exact hc (by simpa [List.append_left_inj] using h_eq)
      · rw [hb₁, hb₂] at heq
        have h_eq := eq_of_prefix_of_prefix_of_length_eq (heq ▸ h₀) h₁ (by simp)
        exact hc (by simpa [List.append_left_inj] using h_eq)
      · exact hlast (hb₁.trans hb₂.symm)
    · have ht₁ := skewStage_take_eq hp g n
        ((skewStage_lt_succ hp g n).le.trans_eq (skewStage_length hp g (n + 1) u₁).symm)
        (List.prefix_refl _) (v := u₁)
      have ht₂ := skewStage_take_eq hp g n
        ((skewStage_lt_succ hp g n).le.trans_eq (skewStage_length hp g (n + 1) u₂).symm)
        (List.prefix_refl _) (v := u₂)
      exact ih hinit (ht₁.trans (by rw [heq]; exact ht₂.symm))

private noncomputable def skewSubtree {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ) :
    tree A where
  val := {w : List A | ∃ (n : ℕ) (u : Fin n → Bool), w <+: ((skewStage hp g n).2 u).1}
  property := fun w a ⟨n, u, hw⟩ ↦ ⟨n, u, (List.prefix_append w [a]).trans hw⟩

private lemma skewSubtree_mem_prefix_stage {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ)
    {w : List A} (hw : w ∈ skewSubtree hp g) (N : ℕ) (hwN : w.length ≤ (skewStage hp g N).1) :
    ∃ v : Fin N → Bool, w <+: ((skewStage hp g N).2 v).1 := by
  obtain ⟨m, u, hwu⟩ := hw
  rcases le_or_gt m N with hmN | hNm
  · clear hwN
    induction N, hmN using Nat.le_induction with
    | base => exact ⟨u, hwu⟩
    | succ N _ ih =>
      obtain ⟨v, hv⟩ := ih
      exact ⟨Fin.snoc v false, hv.trans (by
        simpa [Fin.init_snoc] using skewStage_prefix_init hp g N (Fin.snoc v false))⟩
  · have hanc : ∀ {k : ℕ}, N ≤ k → ∀ z : Fin k → Bool,
        ∃ v : Fin N → Bool, ((skewStage hp g N).2 v).1 <+: ((skewStage hp g k).2 z).1 := by
      intro k hNk; induction k, hNk using Nat.le_induction with
      | base => exact fun z ↦ ⟨z, List.prefix_refl _⟩
      | succ k _ ih =>
        intro z; obtain ⟨v, hv⟩ := ih (Fin.init z)
        exact ⟨v, hv.trans (skewStage_prefix_init hp g k z)⟩
    obtain ⟨v, hv⟩ := hanc hNm.le u
    exact ⟨v, prefix_of_prefix_of_length_le hwu hv (by rw [skewStage_length]; exact hwN)⟩

private lemma skewSubtree_splitting_classification {p : tree A} (hp : IsSacksTree p)
    (g : ℕ → ℕ) {n : ℕ} {w : List A} (hw : IsSplittingNode (skewSubtree hp g) w)
    (hlo : (skewStage hp g n).1 ≤ w.length) (hhi : w.length < (skewStage hp g (n + 1)).1) :
    skewStageH₀ hp g n ≤ w.length ∧ ∃ k : ℕ, ∃ hk : k < 2 ^ n,
      w = skewSplitNode hp (finBoolEquiv n) (skewStageH₀ hp g n) (skewStageΨ₀ hp g n) k hk ∧
      (skewInnerLoop hp (finBoolEquiv n) (skewStageH₀ hp g n) (skewStageΨ₀ hp g n) k).1 ≤
        w.length ∧
      w.length < (skewInnerLoop hp (finBoolEquiv n) (skewStageH₀ hp g n)
        (skewStageΨ₀ hp g n) (k + 1)).1 ∧
      ((skewStage hp g n).2 ((finBoolEquiv n).symm ⟨k, hk⟩)).1 <+: w := by
  obtain ⟨-, a, b, hab, ha, hb⟩ := isSplittingNode_iff.mp hw
  obtain ⟨v₁, hv₁⟩ := skewSubtree_mem_prefix_stage hp g ha (n + 1)
    (by rw [List.length_append, List.length_singleton]; omega)
  obtain ⟨v₂, hv₂⟩ := skewSubtree_mem_prefix_stage hp g hb (n + 1)
    (by rw [List.length_append, List.length_singleton]; omega)
  have hu₁₂ : Fin.init v₁ = Fin.init v₂ := by
    by_contra! hne
    have ht₁ := skewStage_take_eq hp g n hlo ((List.prefix_append w [a]).trans hv₁)
    have ht₂ := skewStage_take_eq hp g n hlo ((List.prefix_append w [b]).trans hv₂)
    exact skewStage_inj hp g n hne (ht₁.trans ht₂.symm)
  let L := skewInnerLoop hp (finBoolEquiv n) (skewStageH₀ hp g n) (skewStageΨ₀ hp g n) (2 ^ n)
  have hv₁' : w ++ [a] <+: (L.2 (Fin.init v₁) (v₁ (Fin.last n))).1 := hv₁
  have hv₂' : w ++ [b] <+: (L.2 (Fin.init v₁) (v₂ (Fin.last n))).1 := by
    change w ++ [b] <+: (L.2 (Fin.init v₂) (v₂ (Fin.last n))).1 at hv₂
    rwa [← hu₁₂] at hv₂
  have hinv := skewInnerLoop_split_inv hp (finBoolEquiv n) (skewStageH₀ hp g n)
    (skewStageΨ₀ hp g n) (skewStageΨ₀_length hp g n) (2 ^ n)
  obtain ⟨k, hk, hk2, hwk⟩ := hinv.2.1 w a b (Fin.init v₁) _ _ hab hv₁' hv₂'
  obtain ⟨hH₀, hlo_k, hhi_k, hψ_k⟩ := hinv.2.2 k hk hk2
  refine ⟨by rw [hwk]; exact hH₀, k, hk2, hwk, by rw [hwk]; exact hlo_k,
    by rw [hwk]; exact hhi_k, ?_⟩
  rw [hwk]
  exact (prefix_extendTo hp.isPruned _ _).trans hψ_k

private lemma isSkewTree_skewSubtree {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ) :
    IsSkewTree (skewSubtree hp g) := by
  have hSacks : IsSacksTree (skewSubtree hp g) := by
    rw [isSacksTree_iff_nil_mem_and_forall_exists_isSplittingNode]
    refine ⟨⟨0, default, List.nil_prefix⟩, fun w ⟨n, u, hw⟩ ↦ ?_⟩
    let k := (finBoolEquiv n u).1
    have hk : k < 2 ^ n := (finBoolEquiv n u).isLt
    have huk : u = (finBoolEquiv n).symm ⟨k, hk⟩ := ((finBoolEquiv n).symm_apply_apply u).symm
    let hs := hp.exists_isSplittingNode ((skewInnerLoop hp (finBoolEquiv n) (skewStageH₀ hp g n)
      (skewStageΨ₀ hp g n) k).2 ((finBoolEquiv n).symm ⟨k, hk⟩) false).2
    let v := hs.choose
    obtain ⟨a₀, a₁, ha₀₁, hch₀, hch₁⟩ := exists_splitChild_eq hs.choose_spec.2
    obtain ⟨-, -, hpref⟩ := skewInnerLoop_props hp (finBoolEquiv n) _ _ (skewStageΨ₀_length hp g n)
    have hwv : w <+: v := hw.trans ((prefix_extendTo hp.isPruned _ _).trans
      ((hpref (Nat.zero_le k) u false).trans (by rw [huk]; exact hs.choose_spec.1)))
    have hstep (b : Bool) :
        v ++ [if b then a₁ else a₀] <+: ((skewStage hp g (n + 1)).2 (Fin.snoc u b)).1 := by
      have hs_eq : ((skewInnerLoop hp (finBoolEquiv n) (skewStageH₀ hp g n)
          (skewStageΨ₀ hp g n) (k + 1)).2 u b).1 = v ++ [if b then a₁ else a₀] := by
        simp only [skewInnerLoop, hk, ↓reduceDIte]
        have hu_iff : (u = (finBoolEquiv n).symm ⟨k, hk⟩) := huk
        simp only [hu_iff, ↓reduceIte]
        cases b
        · exact hch₀
        · exact hch₁
      dsimp only [skewStage]
      rw [Fin.init_snoc, Fin.snoc_last]; exact hs_eq ▸ hpref (Nat.succ_le_of_lt hk) u b
    exact ⟨v, hwv, isSplittingNode_iff.mpr
      ⟨⟨n + 1, Fin.snoc u false, (List.prefix_append v _).trans (hstep false)⟩,
        a₀, a₁, ha₀₁,
        ⟨n + 1, Fin.snoc u false, hstep false⟩, ⟨n + 1, Fin.snoc u true, hstep true⟩⟩⟩
  refine ⟨hSacks, fun ℓ w₁ ⟨hlen₁, hw₁⟩ w₂ ⟨hlen₂, hw₂⟩ ↦ ?_⟩
  have hex_n : ∃ n : ℕ, ℓ < (skewStage hp g (n + 1)).1 := by
    have hgrow (n : ℕ) : n ≤ (skewStage hp g n).1 := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (skewStage_lt_succ hp g n))
    exact ⟨ℓ, Nat.lt_of_le_of_lt (hgrow ℓ) (skewStage_lt_succ hp g ℓ)⟩
  classical
  let n := Nat.find hex_n
  have hhi : ℓ < (skewStage hp g (n + 1)).1 := Nat.find_spec hex_n
  have hlo : (skewStage hp g n).1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos n with hn0 | hpos
    · rw [hn0]; simp [skewStage]
    · by_contra! hlt
      exact Nat.find_min hex_n (Nat.sub_lt hpos Nat.one_pos) (by rwa [Nat.sub_add_cancel hpos])
  obtain ⟨-, k₁, hk₁, heq₁, hlo₁, hhi₁, -⟩ :=
    skewSubtree_splitting_classification (n := n) hp g hw₁ (by omega) (by omega)
  obtain ⟨-, k₂, hk₂, heq₂, hlo₂, hhi₂, -⟩ :=
    skewSubtree_splitting_classification (n := n) hp g hw₂ (by omega) (by omega)
  obtain ⟨-, hmono, -⟩ := skewInnerLoop_props hp (finBoolEquiv n) _ _ (skewStageΨ₀_length hp g n)
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hlt
  · have := hmono (show k₁ + 1 ≤ k₂ from hlt); omega
  · exact heq₁.trans heq₂.symm
  · have := hmono (show k₂ + 1 ≤ k₁ from hlt); omega

private lemma skewSubtree_splittingPredCount_le {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ)
    (n : ℕ) {s : List A} (hs : s ∈ skewSubtree hp g) (hs_len : s.length ≤ (skewStage hp g n).1) :
    splittingPredCount (skewSubtree hp g) s ≤ n := by
  induction n generalizing s with
  | zero =>
    have h0 : s.length = 0 := by simpa [skewStage] using hs_len
    rw [List.length_eq_zero_iff.mp h0, splittingPredCount_nil]
  | succ n ih =>
    rcases le_or_gt s.length (skewStage hp g n).1 with hle | hlt
    · exact (ih hs hle).trans (Nat.le_succ n)
    · let q := skewSubtree hp g
      let s₀ := s.take (skewStage hp g n).1
      have hs₀_len : s₀.length = (skewStage hp g n).1 := List.length_take_of_le hlt.le
      have hs₀_cnt : splittingPredCount q s₀ ≤ n :=
        ih (mem_of_prefix (s.take_prefix _) hs) hs₀_len.le
      classical
      let Ftail := (Finset.Ico s₀.length s.length).filter (fun j ↦ IsSplittingNode q (s.take j))
      have htail_le : Ftail.card ≤ 1 := by
        rw [Finset.card_le_one]; intro j₁ hj₁ j₂ hj₂
        simp only [Ftail, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
        have hlen₁ : (s.take j₁).length = j₁ := List.length_take_of_le hj₁.1.2.le
        have hlen₂ : (s.take j₂).length = j₂ := List.length_take_of_le hj₂.1.2.le
        obtain ⟨-, k₁, hk₁, heq₁, -, -, hpref₁⟩ :=
          skewSubtree_splitting_classification (n := n) hp g hj₁.2
            (by rw [hlen₁, ← hs₀_len]; exact hj₁.1.1) (by rw [hlen₁]; omega)
        obtain ⟨-, k₂, hk₂, heq₂, -, -, hpref₂⟩ :=
          skewSubtree_splitting_classification (n := n) hp g hj₂.2
            (by rw [hlen₂, ← hs₀_len]; exact hj₂.1.1) (by rw [hlen₂]; omega)
        have htake₁ := eq_of_prefix_of_prefix_of_length_eq (s.take_prefix (skewStage hp g n).1)
          (hpref₁.trans (s.take_prefix j₁)) (by rw [skewStage_length, hs₀_len])
        have htake₂ := eq_of_prefix_of_prefix_of_length_eq (s.take_prefix (skewStage hp g n).1)
          (hpref₂.trans (s.take_prefix j₂)) (by rw [skewStage_length, hs₀_len])
        have hk_eq : k₁ = k₂ := congrArg Fin.val ((finBoolEquiv n).symm.injective (by
          by_contra hne; exact skewStage_inj hp g n hne (htake₁.symm.trans htake₂)))
        subst hk_eq
        have hlen_eq : (s.take j₁).length = (s.take j₂).length := by rw [heq₁, heq₂]
        rwa [hlen₁, hlen₂] at hlen_eq
      have hcard_eq : splittingPredCount q s = splittingPredCount q s₀ + Ftail.card :=
        splittingPredCount_eq_add_card_Ico (R := q) (s.take_prefix (skewStage hp g n).1)
      change splittingPredCount q s ≤ n + 1; omega

private lemma skewSubtree_minSplitLevel_ge {p : tree A} (hp : IsSacksTree p) (g : ℕ → ℕ)
    (n : ℕ) : g (n + 1) ≤ minSplitLevel (skewSubtree hp g) (n + 1) := by
  rw [le_minSplitLevel_iff (isSkewTree_skewSubtree hp g).isSacksTree]
  intro s hs hcnt
  by_contra! hlt
  let L := (skewStage hp g n).1
  have hno_split : ∀ j, L ≤ j → j < s.length →
      ¬ IsSplittingNode (skewSubtree hp g) (s.take j) := by
    intro j hjL hjs hjsplit
    have hj_len : (s.take j).length = j := List.length_take_of_le hjs.le
    have hhi : j < (skewStage hp g (n + 1)).1 := lt_of_lt_of_le (lt_trans hjs hlt)
      ((le_max_right _ _).trans (skewStage_max_lt_succ hp g n).le)
    have hres := skewSubtree_splitting_classification (n := n) hp g hjsplit
      (by rw [hj_len]; exact hjL) (by rw [hj_len]; exact hhi)
    rw [hj_len] at hres
    have : max L (g (n + 1)) ≤ j := hres.1
    omega
  have hle_n : splittingPredCount (skewSubtree hp g) s ≤ n := by
    rw [splittingPredCount_eq_take_of_forall hno_split]
    exact skewSubtree_splittingPredCount_le hp g n (mem_of_prefix (s.take_prefix L) hs)
      (List.length_take_le L s)
  omega

/-- **Blass's density theorem with prescribed splitting growth**: every Sacks tree `p` admits a
skew Sacks subtree `q ≤ p` satisfying `g n ≤ minSplitLevel q n` for all `1 ≤ n` (and hence
`g ≤ᶠ[Filter.atTop] minSplitLevel q`). -/
theorem exists_isSkewTree_le_and_le_minSplitLevel {p : tree A} (hp : IsSacksTree p)
    (g : ℕ → ℕ) :
    ∃ q : tree A, IsSkewTree q ∧ q ≤ p ∧
      (∀ n : ℕ, 1 ≤ n → g n ≤ minSplitLevel q n) ∧
      g ≤ᶠ[Filter.atTop] minSplitLevel q := by
  refine ⟨skewSubtree hp g, isSkewTree_skewSubtree hp g,
    fun _ ⟨n, u, hw⟩ ↦ mem_of_prefix hw ((skewStage hp g n).2 u).2, fun n hn ↦ ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact skewSubtree_minSplitLevel_ge hp g m
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact skewSubtree_minSplitLevel_ge hp g m

/-- For any growth bound `g : ℕ → ℕ` anchored by `g 0 = 0`, every Sacks tree `p` admits a skew
Sacks subtree `q ≤ p` with `g n ≤ minSplitLevel q n` for all `n : ℕ`. -/
theorem exists_isSkewTree_le_and_forall_le_minSplitLevel {p : tree A} (hp : IsSacksTree p)
    {g : ℕ → ℕ} (hg0 : g 0 = 0) :
    ∃ q : tree A, IsSkewTree q ∧ q ≤ p ∧ ∀ n : ℕ, g n ≤ minSplitLevel q n := by
  obtain ⟨q, hq, hqp, hge, -⟩ := exists_isSkewTree_le_and_le_minSplitLevel hp g
  refine ⟨q, hq, hqp, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [hg0]; exact Nat.zero_le _
  · exact hge n hpos

/-- **Blass's lemma (density of skew Sacks trees)**: every Sacks tree `p` admits a skew Sacks
subtree `q ≤ p`. -/
theorem exists_isSkewTree_le {p : tree A} (hp : IsSacksTree p) :
    ∃ q : tree A, IsSkewTree q ∧ q ≤ p := by
  obtain ⟨q, hq, hqp, -⟩ := exists_isSkewTree_le_and_le_minSplitLevel hp (fun _ ↦ 0)
  exact ⟨q, hq, hqp⟩

end BlassDensity

section TranslateIntersections

variable {A : Type*}

/-- Over `[AddGroup A]`, for any skew tree `p` and shift `t` whose least nonzero index is `k`
(`t k ≠ 0` and `∀ i < k, t i = 0`), evaluation `y ↦ y k` is injective on
`body p ∩ body (translate t p)`. -/
theorem IsSkewTree.injOn_eval_inter_body_translate [AddGroup A] {p : tree A} (hp : IsSkewTree p)
    {t : ℕ → A} {k : ℕ} (hk : t k ≠ 0) (hmin : ∀ i < k, t i = 0) :
    Set.InjOn (fun y : ℕ → A ↦ y k) (body p ∩ body (translate t p)) := by
  have hsplit_at_k : ∀ y ∈ body p ∩ body (translate t p),
      IsSplittingNode p (seqPrefix y k) := by
    rintro y ⟨hyp, hyt⟩
    rw [mem_body_translate_iff] at hyt
    have hpref : seqPrefix (y - t) k = seqPrefix y k := List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [length_seqPrefix] at hi
      simp only [getElem_seqPrefix, Pi.sub_apply, hmin i hi, sub_zero]
    exact isSplittingNode_iff.mpr ⟨mem_body_iff.mp hyp k, y k, y k - t k,
      fun heq ↦ hk (by simpa [sub_eq_iff_eq_add] using heq.symm),
      by rw [← seqPrefix_succ]; exact mem_body_iff.mp hyp (k + 1),
      by rw [← hpref, ← Pi.sub_apply y t k, ← seqPrefix_succ]; exact mem_body_iff.mp hyt (k + 1)⟩
  intro u hu v hv huv; by_contra hne_uv
  have hpref_uv : seqPrefix u k = seqPrefix v k :=
    hp.subsingleton_splitting k ⟨length_seqPrefix u k, hsplit_at_k u hu⟩
      ⟨length_seqPrefix v k, hsplit_at_k v hv⟩
  classical
  have hdiff : ∃ m : ℕ, u m ≠ v m := Function.ne_iff.mp hne_uv
  let m := Nat.find hdiff
  have hm_ne : u m ≠ v m := Nat.find_spec hdiff
  have hm_min : ∀ i < m, u i = v i := fun i hi ↦ not_not.mp (Nat.find_min hdiff hi)
  have hkm : k < m := by
    by_contra! hmk
    rcases lt_or_eq_of_le hmk with hlt | heq_mk
    · have hget := congrArg (fun l : List A ↦ l[m]?) hpref_uv
      simp only [List.getElem?_eq_getElem (by simp [hlt] : m < (seqPrefix u k).length),
        List.getElem?_eq_getElem (by simp [hlt] : m < (seqPrefix v k).length),
        getElem_seqPrefix, Option.some.injEq] at hget
      exact hm_ne hget
    · rw [heq_mk] at hm_ne; exact hm_ne huv
  have hpref_m : seqPrefix u m = seqPrefix v m := List.ext_getElem (by simp) fun i hi _ ↦ by
    simp only [length_seqPrefix] at hi; simp only [getElem_seqPrefix, hm_min i hi]
  have hut : u - t ∈ body p := mem_body_translate_iff.mp hu.2
  have hvt : v - t ∈ body p := mem_body_translate_iff.mp hv.2
  have hpref_mt : seqPrefix (u - t) m = seqPrefix (v - t) m :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [length_seqPrefix] at hi; simp only [getElem_seqPrefix, Pi.sub_apply, hm_min i hi]
  have heq_m : seqPrefix u m = seqPrefix (u - t) m := hp.subsingleton_splitting m
    ⟨length_seqPrefix u m, isSplittingNode_iff.mpr ⟨mem_body_iff.mp hu.1 m, u m, v m, hm_ne,
      by rw [← seqPrefix_succ]; exact mem_body_iff.mp hu.1 (m + 1),
      by rw [hpref_m, ← seqPrefix_succ]; exact mem_body_iff.mp hv.1 (m + 1)⟩⟩
    ⟨length_seqPrefix (u - t) m, isSplittingNode_iff.mpr ⟨mem_body_iff.mp hut m, u m - t m,
      v m - t m, fun heq ↦ hm_ne (sub_left_inj.mp heq),
      by rw [← Pi.sub_apply u t m, ← seqPrefix_succ]; exact mem_body_iff.mp hut (m + 1),
      by rw [hpref_mt, ← Pi.sub_apply v t m, ← seqPrefix_succ]
         exact mem_body_iff.mp hvt (m + 1)⟩⟩
  have heq_at_k := congrArg (fun l : List A ↦ l[k]?) heq_m
  simp only [List.getElem?_eq_getElem (by simp [hkm] : k < (seqPrefix u m).length),
    List.getElem?_eq_getElem (by simp [hkm] : k < (seqPrefix (u - t) m).length),
    getElem_seqPrefix, Pi.sub_apply, Option.some.injEq] at heq_at_k
  exact hk (by simpa [sub_eq_iff_eq_add] using heq_at_k.symm)

/-- Over a finite additive group alphabet `A`, for any skew tree `p` and `t ≠ 0`,
`body p ∩ body (translate t p)` is finite of cardinality at most `Nat.card A`. -/
theorem IsSkewTree.finite_and_ncard_inter_body_translate_le [AddGroup A] [Finite A]
    {p : tree A} (hp : IsSkewTree p) {t : ℕ → A} (ht : t ≠ 0) :
    (body p ∩ body (translate t p)).Finite ∧
      (body p ∩ body (translate t p)).ncard ≤ Nat.card A := by
  classical
  have hne : ∃ i : ℕ, t i ≠ 0 := Function.ne_iff.mp ht
  let k := Nat.find hne
  have hinj : Set.InjOn (fun y : ℕ → A ↦ y k) (body p ∩ body (translate t p)) :=
    hp.injOn_eval_inter_body_translate (Nat.find_spec hne)
      (fun i hi ↦ not_not.mp (Nat.find_min hne hi))
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) hinj, ?_⟩
  calc
    (body p ∩ body (translate t p)).ncard = ((fun y : ℕ → A ↦ y k) ''
        (body p ∩ body (translate t p))).ncard := hinj.ncard_image.symm
    _ ≤ (Set.univ : Set A).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Nat.card A := Set.ncard_univ A

/-- Over any finite additive group alphabet `A`, a skew Sacks tree `p` and any nonzero translate
`translate t p` (`t ≠ 0`) are Sacks-incompatible. -/
theorem IsSkewTree.not_compatible_translate [AddGroup A] [Finite A] {p : tree A}
    (hp : IsSkewTree p) {t : ℕ → A} (ht : t ≠ 0) :
    ¬ ∃ R : tree A, IsSacksTree R ∧ R ≤ p ∧ R ≤ translate t p := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  rw [not_exists_isSacksTree_le_and_le_iff_countable_inter]
  exact (hp.finite_and_ncard_inter_body_translate_le ht).1.countable

/-- **Blass–Brendle–Wohofsky skew intersection bound**: on `tree (ZMod 2)`, if `IsSkewTree p`
and `t ≠ 0`, then `body p ∩ body (translate t p)` is finite with at most `2` elements. -/
theorem IsSkewTree.card_inter_body_translate_le_two {p : tree (ZMod 2)} (hp : IsSkewTree p)
    {t : ℕ → ZMod 2} (ht : t ≠ 0) :
    (body p ∩ body (translate t p)).Finite ∧ (body p ∩ body (translate t p)).ncard ≤ 2 := by
  simpa [Nat.card_zmod] using hp.finite_and_ncard_inter_body_translate_le ht

private lemma pi_zmod2_sub_eq_add (x t : ℕ → ZMod 2) : x - t = x + t := by
  have h2 : ∀ a b : ZMod 2, a - b = a + b := by decide
  funext i; exact h2 (x i) (t i)

private lemma pi_zmod2_add_cancel_right (x t : ℕ → ZMod 2) : x + t + t = x := by
  have h2 : ∀ a b : ZMod 2, a + b + b = a := by decide
  funext i; exact h2 (x i) (t i)

/-- **Exact `{0, 2}` skew translate-intersection dichotomy on `tree (ZMod 2)`**: for any skew tree
`p` and nonzero shift `t ≠ 0`, `body p ∩ ((· + t) '' body p)` is finite and has cardinality either
`0` or `2`. -/
theorem IsSkewTree.ncard_inter_body_image_add_eq_zero_or_two {p : tree (ZMod 2)}
    (hp : IsSkewTree p) {t : ℕ → ZMod 2} (ht : t ≠ 0) :
    (body p ∩ ((· + t) '' body p)).Finite ∧
      ((body p ∩ ((· + t) '' body p)).ncard = 0 ∨
        (body p ∩ ((· + t) '' body p)).ncard = 2) := by
  rw [← body_translate_eq_image_add]
  obtain ⟨hfin, hle⟩ := hp.card_inter_body_translate_le_two ht
  refine ⟨hfin, ?_⟩
  rcases (body p ∩ body (translate t p)).eq_empty_or_nonempty with hemp | ⟨y, hyp, hyt⟩
  · left; rw [hemp, Set.ncard_empty]
  · right
    have hyt' : y + t ∈ body p := by
      rw [← pi_zmod2_sub_eq_add]; exact mem_body_translate_iff.mp hyt
    have hyt_tr : y + t ∈ body (translate t p) := by
      rw [mem_body_translate_iff, pi_zmod2_sub_eq_add, pi_zmod2_add_cancel_right]; exact hyp
    have hne : y ≠ y + t := fun h ↦ ht (add_eq_left.mp h.symm)
    have hpair : ({y, y + t} : Set (ℕ → ZMod 2)) ⊆ body p ∩ body (translate t p) := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact ⟨hyp, hyt⟩
      · rw [Set.mem_singleton_iff.mp hz']; exact ⟨hyt', hyt_tr⟩
    have hge : 2 ≤ (body p ∩ body (translate t p)).ncard :=
      (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hpair hfin)
    omega

/-- For every skew tree `p : tree (ZMod 2)`, the upper bound `2` on
`(body p ∩ body (translate t p)).ncard` is attained by some nonzero shift `t ≠ 0`. -/
theorem IsSkewTree.exists_ncard_inter_body_translate_eq_two {p : tree (ZMod 2)}
    (hp : IsSkewTree p) :
    ∃ t : ℕ → ZMod 2, t ≠ 0 ∧ (body p ∩ body (translate t p)).ncard = 2 := by
  have hSacks := hp.isSacksTree
  obtain ⟨v, -, hv⟩ := hSacks.exists_isSplittingNode hSacks.nil_mem
  obtain ⟨-, a, b, hab, hva, hvb⟩ := isSplittingNode_iff.mp hv
  obtain ⟨x, hx⟩ := (hSacks.coneSubtree hva).nonempty_body
  obtain ⟨y, hy⟩ := (hSacks.coneSubtree hvb).nonempty_body
  rw [body_coneSubtree] at hx hy
  have hxy : x ≠ y := fun h ↦ by
    have hxa := mem_wordCylinder_iff_seqPrefix_eq.mp hx.2
    have hyb := mem_wordCylinder_iff_seqPrefix_eq.mp hy.2
    rw [h, List.length_append, List.length_singleton] at hxa
    rw [List.length_append, List.length_singleton] at hyb
    exact hab (by simpa [List.append_left_inj] using hxa.symm.trans hyb)
  refine ⟨x - y, sub_ne_zero.mpr hxy, ?_⟩
  have hmem : x ∈ body p ∩ body (translate (x - y) p) :=
    ⟨hx.1, mem_body_translate_iff.mpr (by rw [sub_sub_cancel]; exact hy.1)⟩
  have hdich := (hp.ncard_inter_body_image_add_eq_zero_or_two (sub_ne_zero.mpr hxy)).2
  rw [← body_translate_eq_image_add] at hdich
  rcases hdich with h0 | h2
  · have hemp := (Set.ncard_eq_zero (hp.card_inter_body_translate_le_two
      (sub_ne_zero.mpr hxy)).1).mp h0
    exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hemp) x hmem)
  · exact h2

end TranslateIntersections

section Witnesses

/-- On `tree (ZMod 2)`, there exists a skew Sacks tree `p` attaining the two-point
translate-intersection bound, while the full binary tree `⊤ : tree (ZMod 2)` is a Sacks tree that
is not skew. -/
theorem exists_isSkewTree_and_not_isSkewTree_zmod2 :
    (∃ p : tree (ZMod 2), IsSkewTree p ∧
      ∃ t : ℕ → ZMod 2, t ≠ 0 ∧ (body p ∩ body (translate t p)).ncard = 2) ∧
    IsSacksTree (⊤ : tree (ZMod 2)) ∧ ¬ IsSkewTree (⊤ : tree (ZMod 2)) := by
  obtain ⟨p, hp, -⟩ := exists_isSkewTree_le (isSacksTree_top (A := ZMod 2))
  refine ⟨⟨p, hp, hp.exists_ncard_inter_body_translate_eq_two⟩, isSacksTree_top, fun hskew ↦ ?_⟩
  have h01 : ([0] : List (ZMod 2)) = [1] :=
    hskew.subsingleton_splitting 1
      (x := [0]) ⟨rfl, isSplittingNode_iff.mpr ⟨trivial, 0, 1, by decide, trivial, trivial⟩⟩
      (y := [1]) ⟨rfl, isSplittingNode_iff.mpr ⟨trivial, 0, 1, by decide, trivial, trivial⟩⟩
  simp at h01

end Witnesses

end Descriptive.Tree
