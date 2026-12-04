module

public import PaperLib.Analysis.TotalPositivity.Basic
public import Mathlib.Data.List.SignVariations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Data.List.SignVariations

/-!
# Sign Changes, Rolle Zero Bounds, and Karlin's Oscillation Theorem

Sign-change counting (`Function.signChanges`, `Function.signChangesOn`) on linearly ordered
domains, tail constant-sign bounds on `ℕ`, Borel measurability of lower sets in ordered spaces,
alternating measurable interval partitions, distinct zero counting (`Real.zeroCountOn`) and Rolle
bounds on intervals, Karlin's oscillation (zero-counting) theorem for integral transforms against
totally positive kernels, and total positivity of the Poisson kernel on `(0, ∞)` with its boundary
breakdown at `0`.

## Main declarations

* `IsLowerSet.measurableSet`, `Function.signChanges`, `Function.signChangesOn`,
  `Function.signChanges_le_iff`, `Function.natCast_le_signChanges_iff_exists_strictMono`,
  `Function.signChangesOn_univ`, `Function.signChangesOn_mono`,
  `Function.signChanges_comp_strictMono`, `Function.signChanges_eq_zero_of_nonneg`,
  `Function.signChanges_eq_zero_of_nonpos`, `Function.signChanges_neg`,
  `Function.signChanges_mul_pos`, `Function.signChanges_nat_le_of_const_sign_ge`,
  `Function.exists_alternating_partition_of_signChanges_le`,
  `Function.exists_measurable_alternating_partition_of_signChanges_le`.
* `Real.zeroCountOn`, `Real.zeroCountOn_mul_of_ne_zero`, `Real.zeroCountOn_div_of_ne_zero`,
  `Real.zeroCountOn_insert_of_eq_zero`, `Real.zeroCountOn_le_of_hasDerivAt_interior_add_one`,
  `Real.zeroCountOn_le_deriv_interior_add_one`, `Real.zeroCountOn_le_deriv_add_one`,
  `Real.zeroCountOn_Icc_le_deriv_add_one`, `Real.zeroCountOn_Ioc_le_deriv_add_one`.
* `Matrix.IsTotallyPositive.encard_integral_eq_zero_le_signChanges`,
  `Matrix.IsTotallyPositive.encard_integral_eq_zero_le_signChanges_of_exists_ne_zero`,
  `Real.zeroCountOn_integral_le_signChanges`,
  `Real.zeroCountOn_integral_le_signChanges_of_exists_ne_zero`,
  `Matrix.isTotallyPositive_poissonPMF`, `Matrix.not_isTotallyPositive_poissonPMF_Ici_zero`,
  `Real.zeroCountOn_poissonPMF_twoPoint_witness`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix Topology

/-! ### 1. Borel measurability of lower sets in ordered topological spaces -/

namespace IsLowerSet

/-- Every lower set in a linearly ordered topological space with `OpensMeasurableSpace` is
measurable: it splits into the open union `⋃ y ∈ J, Iio y` and an at-most-singleton remainder. -/
theorem measurableSet {β : Type*} [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β] {J : Set β} (hJ : IsLowerSet J) :
    MeasurableSet J := by
  let U : Set β := ⋃ y ∈ J, Set.Iio y
  have hU_sub : U ⊆ J := Set.iUnion₂_subset fun y hy _ hx ↦ hJ (le_of_lt hx) hy
  have hsub : (J \ U).Subsingleton := fun x₁ hx₁ x₂ hx₂ ↦ by
    by_contra hne; exact (lt_or_gt_of_ne hne).elim
      (fun h ↦ hx₁.2 (Set.mem_biUnion hx₂.1 h)) (fun h ↦ hx₂.2 (Set.mem_biUnion hx₁.1 h))
  have hdiff_meas : MeasurableSet (J \ U) := by
    rcases hsub.eq_empty_or_singleton with h0 | ⟨a, ha⟩
    · exact h0 ▸ MeasurableSet.empty
    · rw [ha, show ({a} : Set β) = (Set.Iio a ∪ Set.Ioi a)ᶜ by
        ext z; simp only [mem_singleton_iff, mem_compl_iff, mem_union, mem_Iio, mem_Ioi, not_or]
        exact ⟨fun h ↦ ⟨not_lt_of_ge h.ge, not_lt_of_ge h.symm.ge⟩,
          fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) (not_lt.mp h1)⟩]
      exact (isOpen_Iio.union isOpen_Ioi).isClosed_compl.measurableSet
  exact Set.union_sdiff_cancel hU_sub ▸
    (isOpen_biUnion fun _ _ ↦ isOpen_Iio).measurableSet.union hdiff_meas

end IsLowerSet

/-! ### 2. Sign changes on linearly ordered domains and alternating interval partitions -/

private lemma altSign_sq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : ℕ) :
    (ε * (-1 : ℝ) ^ k) * (ε * (-1 : ℝ) ^ k) = 1 := by
  have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  calc (ε * (-1 : ℝ) ^ k) * (ε * (-1 : ℝ) ^ k) = (ε * ε) * ((-1 : ℝ) ^ k) ^ 2 := by ring
    _ = 1 := by rw [hε_sq, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq]; norm_num

namespace Function

private lemma signVariations_of_isChain_mul_neg_gen {α : Type*} {f : α → ℝ} :
    ∀ {s : List α}, (∀ x ∈ s, f x ≠ 0) → s.IsChain (fun a b ↦ f a * f b < 0) →
      List.signVariations (s.map f) = s.length - 1
  | [], _, _ | [_], _, _ => by simp
  | a :: b :: s, hnz, hch => by
    have hfa := hnz a List.mem_cons_self
    have hfb := hnz b (List.mem_cons_of_mem a List.mem_cons_self)
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hch
    have hne : SignType.sign (f a) ≠ SignType.sign (f b) := fun heq ↦ by
      have hmul := sign_mul (f a) (f b) ▸ sign_neg hab
      rw [heq] at hmul; revert hmul; cases SignType.sign (f b) <;> decide
    rw [List.map_cons, List.map_cons, List.signVariations_cons_cons_of_ne_zero _ hfa hfb,
      ite_eq_right hne, ← List.map_cons,
      signVariations_of_isChain_mul_neg_gen (fun x hx ↦ hnz x (List.mem_cons_of_mem a hx)) htail]
    simp

private lemma firstSign_nonneg_of_forall_nonneg :
    ∀ {u : List ℝ}, (∀ y ∈ u, 0 ≤ y) → 0 ≤ List.firstSign u
  | [], _ => by simp
  | a :: t, hu => by
    if ha : a = 0 then
      subst ha
      simpa using firstSign_nonneg_of_forall_nonneg fun y hy ↦ hu y (List.mem_cons_of_mem 0 hy)
    else
      rw [List.firstSign_cons_of_ne_zero _ ha]
      exact sign_nonneg_iff.mpr (hu a List.mem_cons_self)

private lemma signVariations_eq_zero_of_forall_nonneg :
    ∀ {u : List ℝ}, (∀ y ∈ u, 0 ≤ y) → List.signVariations u = 0
  | [], _ => rfl
  | a :: t, hu => by
    have ht : ∀ y ∈ t, 0 ≤ y := fun y hy ↦ hu y (List.mem_cons_of_mem a hy)
    have ha0 : 0 ≤ SignType.sign a := sign_nonneg_iff.mpr (hu a List.mem_cons_self)
    have ht0 : 0 ≤ List.firstSign t := firstSign_nonneg_of_forall_nonneg ht
    have hnot : SignType.sign a * List.firstSign t ≠ -1 := by
      revert ha0 ht0; cases SignType.sign a <;> cases List.firstSign t <;> decide
    rw [List.signVariations_cons, ite_eq_right hnot, zero_add,
      signVariations_eq_zero_of_forall_nonneg ht]

private lemma signVariations_eq_zero_of_const_sign {u : List ℝ}
    (hu : (∀ y ∈ u, y ≤ 0) ∨ (∀ y ∈ u, 0 ≤ y)) : List.signVariations u = 0 :=
  hu.elim (fun hnp ↦ by
    rw [← List.signVariations_map_of_sign_eq_neg Left.sign_neg u]
    exact signVariations_eq_zero_of_forall_nonneg fun y hy ↦
      let ⟨x, hx, heq⟩ := List.mem_map.mp hy; heq ▸ neg_nonneg.mpr (hnp x hx))
    signVariations_eq_zero_of_forall_nonneg

private lemma filter_append_filter_not_of_pairwise {α : Type*} [LinearOrder α] {p : α → Prop}
    [DecidablePred p] :
    ∀ {l : List α}, l.Pairwise (· < ·) → (∀ a ∈ l, ∀ b ∈ l, a < b → p b → p a) →
      l = l.filter (fun x ↦ decide (p x)) ++ l.filter (fun x ↦ !decide (p x))
  | [], _, _ => rfl
  | a :: t, hl, hlow => by
    obtain ⟨ha_lt, ht⟩ := List.pairwise_cons.mp hl
    if hpa : p a then
      simp only [List.filter_cons, hpa, decide_true, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
      exact congrArg (a :: ·) (filter_append_filter_not_of_pairwise ht fun x hx y hy ↦
        hlow x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    else
      have hnone : ∀ b ∈ t, ¬ p b := fun b hb hp ↦
        hpa (hlow a List.mem_cons_self b (List.mem_cons_of_mem a hb) (ha_lt b hb) hp)
      rw [List.filter_cons_of_neg (by simp [hpa]), List.filter_cons_of_pos (by simp [hpa]),
        List.filter_eq_nil_iff.mpr fun b hb hp ↦ hnone b hb (of_decide_eq_true hp),
        List.filter_eq_self.mpr fun b hb ↦ by simp [hnone b hb], List.nil_append]

private lemma signVariations_le_of_ordered_const_sign_cover {α : Type*} [LinearOrder α]
    (f : α → ℝ) :
    ∀ (k : ℕ) (B : Fin (k + 1) → Set α) {l : List α}, l.Pairwise (· < ·) →
      (∀ x ∈ l, ∃ j, x ∈ B j) →
      (∀ ⦃j₁ j₂⦄, j₁ < j₂ → ∀ ⦃x₁⦄, x₁ ∈ B j₁ → ∀ ⦃x₂⦄, x₂ ∈ B j₂ → x₁ < x₂) →
      (∀ j, (∀ x ∈ B j, f x ≤ 0) ∨ (∀ x ∈ B j, 0 ≤ f x)) → List.signVariations (l.map f) ≤ k
  | 0, B, l, _, hcov, _, hsign => by
    have h0 : ∀ x ∈ l, x ∈ B 0 := fun x hx ↦ by
      obtain ⟨j, hj⟩ := hcov x hx; rwa [Fin.eq_zero j] at hj
    rw [signVariations_eq_zero_of_const_sign ((hsign 0).imp
      (fun h y hy ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact h x (h0 x hx))
      (fun h y hy ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact h x (h0 x hx)))]
  | m + 1, B, l, hl, hcov, hord, hsign => by
    classical
    have hlow : ∀ a ∈ l, ∀ b ∈ l, a < b → b ∈ B 0 → a ∈ B 0 := fun a ha _ _ hab hb ↦ by
      obtain ⟨j, hj⟩ := hcov a ha
      exact (Fin.eq_zero_or_eq_succ j).elim (· ▸ hj) fun ⟨r, hr⟩ ↦
        (not_lt_of_gt hab (hord (Fin.succ_pos r) hb (hr ▸ hj))).elim
    let l₁ := l.filter (fun x ↦ decide (x ∈ B 0))
    let l₂ := l.filter (fun x ↦ !decide (x ∈ B 0))
    have hsplit : l = l₁ ++ l₂ := filter_append_filter_not_of_pairwise hl hlow
    have hl₁_zero : List.signVariations (l₁.map f) = 0 := by
      refine signVariations_eq_zero_of_const_sign ((hsign 0).imp ?_ ?_) <;>
      · intro h y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact h x (of_decide_eq_true (List.mem_filter.mp hx).2)
    have hl₂_le : List.signVariations (l₂.map f) ≤ m :=
      signVariations_le_of_ordered_const_sign_cover f m (fun r ↦ B r.succ) (hl.filter _)
        (fun x hx ↦ by
          obtain ⟨hx_l, hx_nb⟩ := List.mem_filter.mp hx; obtain ⟨j, hj⟩ := hcov x hx_l
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r, rfl⟩
          · simp [hj] at hx_nb
          · exact ⟨r, hj⟩)
        (fun _ _ hr ↦ hord (Fin.succ_lt_succ_iff.mpr hr)) (fun r ↦ hsign r.succ)
    rw [hsplit, List.map_append, List.signVariations_append, hl₁_zero]; split_ifs <;> omega

section SignChangesBasic

variable {α : Type*} [LinearOrder α]

/-- The number of sign changes of `f : α → ℝ` on a linearly ordered type `α`, defined in `ℕ∞` as
the supremum of `List.signVariations (l.map f)` over all strictly increasing lists `l : List α`. -/
@[expose] noncomputable def signChanges (f : α → ℝ) : ℕ∞ :=
  ⨆ (l : List α) (_ : l.Pairwise (· < ·)), (List.signVariations (l.map f) : ℕ∞)

theorem signChanges_def (f : α → ℝ) :
    signChanges f =
      ⨆ (l : List α) (_ : l.Pairwise (· < ·)), (List.signVariations (l.map f) : ℕ∞) := rfl

/-- The number of sign changes of `f : α → ℝ` restricted to a subset `s : Set α`. -/
@[expose] noncomputable def signChangesOn (s : Set α) (f : α → ℝ) : ℕ∞ :=
  signChanges (fun x : s ↦ f x.1)

theorem signChangesOn_def (s : Set α) (f : α → ℝ) :
    signChangesOn s f = signChanges (fun x : s ↦ f x.1) := rfl

/-- Upper bound criterion for `Function.signChanges` over strictly increasing finite lists. -/
theorem signChanges_le_iff {f : α → ℝ} {n : ℕ∞} : signChanges f ≤ n ↔
    ∀ l : List α, l.Pairwise (· < ·) → (List.signVariations (l.map f) : ℕ∞) ≤ n := by
  simp only [signChanges_def, iSup_le_iff]

/-- Any strictly increasing list with at least `n` sign variations bounds `signChanges f` below. -/
theorem natCast_le_signChanges_of_pairwise {f : α → ℝ} {l : List α} (hl : l.Pairwise (· < ·))
    {n : ℕ} (hn : n ≤ List.signVariations (l.map f)) : (n : ℕ∞) ≤ signChanges f :=
  signChanges_def f ▸ le_iSup₂_of_le l hl (Nat.cast_le.mpr hn)

/-- `(n : ℕ∞) ≤ signChanges f` iff some strictly increasing list realizes `≥ n` sign variations. -/
theorem natCast_le_signChanges_iff {f : α → ℝ} {n : ℕ} : (n : ℕ∞) ≤ signChanges f ↔
    ∃ l : List α, l.Pairwise (· < ·) ∧ n ≤ List.signVariations (l.map f) := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, hn⟩ ↦ natCast_le_signChanges_of_pairwise hl hn⟩
  by_contra! h'; cases n with
  | zero => exact (h' [] .nil).not_ge (Nat.zero_le _)
  | succ m => exact (Nat.cast_lt.mpr (Nat.lt_succ_self m)).not_ge <| h.trans <|
      signChanges_le_iff.mpr fun l hl ↦ Nat.cast_le.mpr (Nat.lt_succ_iff.mp (h' l hl))

/-- Any strictly increasing `(n + 1)`-tuple in `α` on which adjacent values of `f` have opposite
signs witnesses `(n : ℕ∞) ≤ signChanges f`. -/
theorem natCast_le_signChanges_of_strictMono {f : α → ℝ} {n : ℕ} {x : Fin (n + 1) → α}
    (hx : StrictMono x) (halt : ∀ i : Fin n, f (x i.castSucc) * f (x i.succ) < 0) :
    (n : ℕ∞) ≤ signChanges f := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    let s : List α := List.ofFn x
    have hs_pw : s.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [s, List.length_ofFn, List.getElem_ofFn] at hi hj ⊢; exact hx (Fin.mk_lt_mk.mpr hij)
    have hs_ch : s.IsChain (fun a b ↦ f a * f b < 0) := List.isChain_iff_getElem.mpr fun i hi ↦ by
      simp only [s, List.length_ofFn, List.getElem_ofFn] at hi ⊢; exact halt ⟨i, by omega⟩
    have hs_nz : ∀ y ∈ s, f y ≠ 0 := fun y hy h0 ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      if hj : j.1 < m + 1 then exact lt_irrefl 0 (by simpa [h0] using halt ⟨j.1, hj⟩)
      else
        have h := halt ⟨m, by omega⟩
        rw [show (⟨m, by omega⟩ : Fin (m + 1)).succ = j from Fin.ext (by simp; omega), h0,
          mul_zero] at h; exact lt_irrefl 0 h
    exact natCast_le_signChanges_of_pairwise hs_pw
      (by rw [signVariations_of_isChain_mul_neg_gen hs_nz hs_ch]; simp [s])

/-- Pointwise equal functions have the same number of sign changes. -/
theorem signChanges_congr {f g : α → ℝ} (h : ∀ x, f x = g x) : signChanges f = signChanges g :=
  congrArg signChanges (funext h)

/-- Precomposing with a strictly increasing map cannot increase the number of sign changes. -/
theorem signChanges_comp_strictMono {β : Type*} [LinearOrder β] {f : α → ℝ} {φ : β → α}
    (hφ : StrictMono φ) : signChanges (f ∘ φ) ≤ signChanges f :=
  signChanges_le_iff.mpr fun l hl ↦ by
    rw [← List.map_map]; exact natCast_le_signChanges_of_pairwise (hl.map φ fun _ _ h ↦ hφ h) le_rfl

@[simp, grind =]
theorem signChangesOn_univ (f : α → ℝ) : signChangesOn Set.univ f = signChanges f := by
  refine le_antisymm (signChanges_comp_strictMono (φ := Subtype.val) fun _ _ h ↦ h)
    (signChanges_le_iff.mpr fun l hl ↦ ?_)
  let φ : α → (Set.univ : Set α) := fun x ↦ ⟨x, trivial⟩
  rw [← show (l.map φ).map (fun x : (Set.univ : Set α) ↦ f x.1) = l.map f by simp [φ, List.map_map],
    signChangesOn_def]
  exact natCast_le_signChanges_of_pairwise (hl.map φ fun _ _ h ↦ h) le_rfl

@[simp, grind =]
theorem signChangesOn_empty (f : α → ℝ) : signChangesOn (∅ : Set α) f = 0 := by
  rw [← nonpos_iff_eq_zero, signChangesOn_def, signChanges_le_iff]
  rintro (_ | ⟨x, _⟩) _; · simp
  · exact x.2.elim

/-- Monotonicity of `Function.signChangesOn` in the domain subset. -/
theorem signChangesOn_mono {s t : Set α} (hst : s ⊆ t) (f : α → ℝ) :
    signChangesOn s f ≤ signChangesOn t f :=
  signChanges_comp_strictMono (f := fun y : t ↦ f y.1) (φ := Set.inclusion hst) fun _ _ h ↦ h

/-- An everywhere nonnegative function has zero sign changes. -/
theorem signChanges_eq_zero_of_nonneg {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : signChanges f = 0 := by
  rw [← nonpos_iff_eq_zero, signChanges_le_iff]; intro l hl
  exact Nat.cast_le.mpr <| signVariations_le_of_ordered_const_sign_cover f 0 (fun _ ↦ Set.univ) hl
    (fun _ _ ↦ ⟨0, trivial⟩) (fun _ _ h ↦ absurd h (by omega)) fun _ ↦ Or.inr fun x _ ↦ hf x

/-- Negating a function preserves its number of sign changes. -/
theorem signChanges_neg (f : α → ℝ) : signChanges (fun x ↦ -f x) = signChanges f :=
  iSup_congr fun l ↦ iSup_congr fun _ ↦ by
    rw [show l.map (fun x ↦ -f x) = (l.map f).map (-·) by rw [List.map_map]; rfl,
      List.signVariations_map_of_sign_eq_neg Left.sign_neg]

/-- An everywhere nonpositive function has zero sign changes. -/
theorem signChanges_eq_zero_of_nonpos {f : α → ℝ} (hf : ∀ x, f x ≤ 0) : signChanges f = 0 := by
  rw [← signChanges_neg]; exact signChanges_eq_zero_of_nonneg fun x ↦ neg_nonneg.mpr (hf x)

/-- Multiplying by a strictly positive weight preserves the number of sign changes. -/
theorem signChanges_mul_pos {w f : α → ℝ} (hw : ∀ x, 0 < w x) :
    signChanges (fun x ↦ w x * f x) = signChanges f :=
  iSup_congr fun l ↦ iSup_congr fun _ ↦ congrArg _ (List.signVariations_congr <| by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x _ ↦ by simp [sign_mul, sign_pos (hw x)])

end SignChangesBasic

/-- If `f : ℕ → ℝ` has constant weak sign (`≤ 0` everywhere or `≥ 0` everywhere) on `{k | k₀ ≤ k}`,
then `f` has at most `k₀` sign changes. -/
theorem signChanges_nat_le_of_const_sign_ge {f : ℕ → ℝ} {k₀ : ℕ}
    (h : (∀ k ≥ k₀, f k ≤ 0) ∨ (∀ k ≥ k₀, 0 ≤ f k)) : signChanges f ≤ k₀ := by
  refine signChanges_le_iff.mpr fun l hl ↦ Nat.cast_le.mpr ?_
  let B : Fin (k₀ + 1) → Set ℕ := fun j ↦ if j.1 < k₀ then ({j.1} : Set ℕ) else {n : ℕ | k₀ ≤ n}
  refine signVariations_le_of_ordered_const_sign_cover f k₀ B hl (fun x _ ↦ ?_)
    (fun j₁ j₂ hj x₁ hx₁ x₂ hx₂ ↦ ?_) (fun j ↦ ?_)
  · by_cases hlt : x < k₀
    · exact ⟨⟨x, by omega⟩, by simp [B, hlt]⟩
    · exact ⟨Fin.last k₀, by simp [B, not_lt.mp hlt]⟩
  · have hj₁ : j₁.1 < k₀ := by omega
    have hx₁_eq : x₁ = j₁.1 := by simpa [B, hj₁] using hx₁
    by_cases hj₂ : j₂.1 < k₀
    · have hx₂_eq : x₂ = j₂.1 := by simpa [B, hj₂] using hx₂
      change j₁.1 < j₂.1 at hj; omega
    · have hx₂_ge : k₀ ≤ x₂ := by simpa [B, hj₂] using hx₂
      omega
  · by_cases hj : j.1 < k₀
    · exact (le_total (f j.1) 0).imp
        (fun hle x hx ↦ by rw [show x = j.1 by simpa [B, hj] using hx]; exact hle)
        (fun hge x hx ↦ by rw [show x = j.1 by simpa [B, hj] using hx]; exact hge)
    · exact h.imp (fun hnp x hx ↦ hnp x (by simpa [B, hj] using hx))
        (fun hnn x hx ↦ hnn x (by simpa [B, hj] using hx))

section AlternatingPartition

variable {β : Type*} [LinearOrder β]

private def altLowerSet (ξ : β → ℝ) (ε : ℝ) : ℕ → Set β
  | 0 => ∅
  | k + 1 => altLowerSet ξ ε k ∪
      {y : β | ∀ z, z ∉ altLowerSet ξ ε k → z ≤ y → 0 ≤ (ε * (-1 : ℝ) ^ k) * ξ z}

private lemma isLowerSet_altLowerSet (ξ : β → ℝ) (ε : ℝ) : ∀ k, IsLowerSet (altLowerSet ξ ε k)
  | 0 => isLowerSet_empty
  | k + 1 => (isLowerSet_altLowerSet ξ ε k).union fun _ _ hle hy z hz hzy ↦ hy z hz (hzy.trans hle)

private lemma monotone_altLowerSet (ξ : β → ℝ) (ε : ℝ) : Monotone (altLowerSet ξ ε) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

private lemma strictMono_fin_cons_gen {n : ℕ} {c : β} {x : Fin n → β}
    (hx : StrictMono x) (hc : ∀ i, c < x i) : StrictMono (Fin.cons (α := fun _ ↦ β) c x) :=
  fun i j ↦ Fin.cases (Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun j' _ ↦ by simpa using hc j'))
    (fun _ ↦ Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _))
      (fun _ h ↦ by simpa using hx (Fin.succ_lt_succ_iff.mp h))) i j

private lemma strictMono_fin_snoc_gen {n : ℕ} {x : Fin n → β} {c : β}
    (hx : StrictMono x) (hc : ∀ i, x i < c) : StrictMono (Fin.snoc (α := fun _ ↦ β) x c) :=
  fun i j ↦ Fin.lastCases
    (Fin.lastCases (fun h ↦ absurd h (lt_irrefl _))
      (fun _ h ↦ absurd h (not_lt.mpr (Fin.le_last _))))
    (fun i' ↦ Fin.lastCases (fun _ ↦ by simpa using hc i')
      (fun _ h ↦ by simpa [Fin.snoc_castSucc] using hx (Fin.castSucc_lt_castSucc_iff.mp h))) i j

private lemma notMem_altLowerSet_witness {ξ : β → ℝ} {ε : ℝ} :
    ∀ {k : ℕ} {y : β}, y ∉ altLowerSet ξ ε (k + 1) →
      ∃ z : Fin (k + 1) → β, StrictMono z ∧ z (Fin.last k) ≤ y ∧
        ∀ r : Fin (k + 1), (ε * (-1 : ℝ) ^ (r : ℕ)) * ξ (z r) < 0
  | 0, y, hy => by
    rw [altLowerSet, altLowerSet, Set.empty_union, Set.mem_ofPred_eq] at hy
    push Not at hy; obtain ⟨z₀, -, hz₀_le, hz₀_neg⟩ := hy
    exact ⟨fun _ ↦ z₀, fun _ _ hab ↦ absurd hab (by omega), hz₀_le, fun r ↦ by
      fin_cases r; simpa using hz₀_neg⟩
  | m + 1, y, hy => by
    rw [altLowerSet, Set.mem_union, not_or] at hy; obtain ⟨_, hnot⟩ := hy
    simp only [Set.mem_ofPred_eq] at hnot; push Not at hnot
    obtain ⟨w, hw_not, hw_le, hw_neg⟩ := hnot
    obtain ⟨z', hz'_mono, hz'_le, hz'_neg⟩ := notMem_altLowerSet_witness hw_not
    have hlt_w : z' (Fin.last m) < w := lt_of_le_of_ne hz'_le fun heq ↦ by
      have h1 : (ε * (-1 : ℝ) ^ m) * ξ w < 0 := by simpa [heq] using hz'_neg (Fin.last m)
      have h2 : (ε * (-1 : ℝ) ^ (m + 1)) * ξ w = -((ε * (-1 : ℝ) ^ m) * ξ w) := by
        rw [pow_succ]; ring
      linarith
    refine ⟨Fin.snoc (α := fun _ ↦ β) z' w,
      strictMono_fin_snoc_gen hz'_mono fun r ↦ (hz'_mono.monotone (Fin.le_last r)).trans_lt hlt_w,
      by simpa using hw_le, Fin.lastCases (by simpa using hw_neg) fun r ↦ ?_⟩
    simpa [Fin.snoc_castSucc] using hz'_neg r

private lemma altLowerSet_univ_or_neg_univ_of_not_exists {ξ : β → ℝ} {n : ℕ}
    (hno : ¬ ∃ x : Fin (n + 2) → β, StrictMono x ∧
      ∀ i : Fin (n + 1), ξ (x i.castSucc) * ξ (x i.succ) < 0) :
    altLowerSet ξ 1 (n + 1) = Set.univ ∨ altLowerSet ξ (-1) (n + 1) = Set.univ := by
  by_contra h; push Not at h; obtain ⟨hne1, hne2⟩ := h
  obtain ⟨y₁, hy₁⟩ := Set.nonempty_compl.mpr hne1
  obtain ⟨y₂, hy₂⟩ := Set.nonempty_compl.mpr hne2
  obtain ⟨z₁, hz₁_mono, _, hz₁_neg⟩ := notMem_altLowerSet_witness (ξ := ξ) (ε := 1) hy₁
  obtain ⟨z₂, hz₂_mono, _, hz₂_neg⟩ := notMem_altLowerSet_witness (ξ := ξ) (ε := -1) hy₂
  have hz₁_0 : ξ (z₁ 0) < 0 := by simpa using hz₁_neg 0
  have hz₂_0 : 0 < ξ (z₂ 0) := by
    have h0 := hz₂_neg 0; simp only [Fin.val_zero, pow_zero, mul_one, neg_one_mul] at h0; linarith
  have hne0 : z₁ 0 ≠ z₂ 0 := fun heq ↦ by rw [heq] at hz₁_0; linarith
  have halt_z : ∀ {ε : ℝ}, (ε = 1 ∨ ε = -1) → ∀ {z : Fin (n + 1) → β},
      (∀ r : Fin (n + 1), (ε * (-1 : ℝ) ^ (r : ℕ)) * ξ (z r) < 0) →
      ∀ j : Fin n, ξ (z j.castSucc) * ξ (z j.succ) < 0 := fun {ε} hε {z} hz j ↦ by
    have hprod := mul_pos_of_neg_of_neg (hz j.castSucc) (hz j.succ)
    simp only [Fin.val_castSucc, Fin.val_succ] at hprod
    have hpow : (ε * (-1 : ℝ) ^ (j : ℕ)) * (ε * (-1 : ℝ) ^ ((j : ℕ) + 1)) = -1 := by
      rw [pow_succ, show (ε * (-1 : ℝ) ^ (j : ℕ)) * (ε * ((-1 : ℝ) ^ (j : ℕ) * -1)) =
        -((ε * (-1 : ℝ) ^ (j : ℕ)) * (ε * (-1 : ℝ) ^ (j : ℕ))) by ring, altSign_sq hε j]
    have hrew : ((ε * (-1 : ℝ) ^ (j : ℕ)) * ξ (z j.castSucc)) *
        ((ε * (-1 : ℝ) ^ ((j : ℕ) + 1)) * ξ (z j.succ)) = -(ξ (z j.castSucc) * ξ (z j.succ)) := by
      rw [show ((ε * (-1 : ℝ) ^ (j : ℕ)) * ξ (z j.castSucc)) *
        ((ε * (-1 : ℝ) ^ ((j : ℕ) + 1)) * ξ (z j.succ)) =
        ((ε * (-1 : ℝ) ^ (j : ℕ)) * (ε * (-1 : ℝ) ^ ((j : ℕ) + 1))) *
          (ξ (z j.castSucc) * ξ (z j.succ)) by ring, hpow, neg_one_mul]
    linarith
  refine hno ?_; rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · refine ⟨Fin.cons (z₁ 0) z₂,
      strictMono_fin_cons_gen hz₂_mono fun r ↦ hlt.trans_le (hz₂_mono.monotone (Fin.zero_le r)),
      Fin.cases (by simpa using mul_neg_of_neg_of_pos hz₁_0 hz₂_0) fun j ↦ ?_⟩
    rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl]
    simpa using halt_z (Or.inr rfl) hz₂_neg j
  · refine ⟨Fin.cons (z₂ 0) z₁,
      strictMono_fin_cons_gen hz₁_mono fun r ↦ hgt.trans_le (hz₁_mono.monotone (Fin.zero_le r)),
      Fin.cases (by simpa using mul_neg_of_pos_of_neg hz₂_0 hz₁_0) fun j ↦ ?_⟩
    rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl]
    simpa using halt_z (Or.inl rfl) hz₁_neg j

private lemma partition_of_altLowerSet_univ {ξ : β → ℝ} {n : ℕ} {ε : ℝ}
    (huniv : altLowerSet ξ ε (n + 1) = Set.univ) :
    ∃ J : Fin (n + 1) → Set β,
      (∀ j, ∃ A B : Set β, IsLowerSet A ∧ IsLowerSet B ∧ J j = A \ B) ∧
      Pairwise (Disjoint on J) ∧ (⋃ j, J j) = Set.univ ∧
      (∀ ⦃j₁ j₂⦄, j₁ < j₂ → ∀ ⦃y₁⦄, y₁ ∈ J j₁ → ∀ ⦃y₂⦄, y₂ ∈ J j₂ → y₁ < y₂) ∧
      (∀ j, ∀ y ∈ J j, 0 ≤ (ε * (-1 : ℝ) ^ (j : ℕ)) * ξ y) := by
  let J : Fin (n + 1) → Set β := fun j ↦ altLowerSet ξ ε (j.1 + 1) \ altLowerSet ξ ε j.1
  have hcov : ∀ k ≤ n + 1, altLowerSet ξ ε k ⊆ ⋃ j, J j := fun k hk ↦ by
    induction k with
    | zero => simp [altLowerSet]
    | succ m ih =>
      intro y hy; by_cases hprev : y ∈ altLowerSet ξ ε m
      · exact ih (Nat.le_of_succ_le hk) hprev
      · exact Set.mem_iUnion.mpr ⟨⟨m, Nat.lt_of_succ_le hk⟩, hy, hprev⟩
  refine ⟨J,
    fun j ↦ ⟨_, _, isLowerSet_altLowerSet ξ ε (j.1 + 1), isLowerSet_altLowerSet ξ ε j.1, rfl⟩,
    fun j₁ j₂ hne ↦ (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦
        hy₂.2 (monotone_altLowerSet ξ ε (Nat.succ_le_of_lt hlt) hy₁.1))
      (fun hgt ↦ Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦
        hy₁.2 (monotone_altLowerSet ξ ε (Nat.succ_le_of_lt hgt) hy₂.1)),
    Set.eq_univ_of_univ_subset (huniv ▸ hcov (n + 1) le_rfl),
    fun j₁ j₂ hj y₁ hy₁ y₂ hy₂ ↦ by
      by_contra hnot
      exact hy₂.2 (isLowerSet_altLowerSet ξ ε j₂.1 (not_lt.mp hnot)
        (monotone_altLowerSet ξ ε (Nat.succ_le_of_lt hj) hy₁.1)),
    fun _ y ⟨hy_in, hy_not⟩ ↦
      hy_in.elim (fun hbad ↦ (hy_not hbad).elim) fun hok ↦ hok y hy_not le_rfl⟩

/-- **Alternating interval partition**: if `Function.signChanges ξ ≤ n` on a linearly ordered
type `β`, then `β` partitions into `n + 1` pairwise disjoint order-convex blocks `J 0 < ··· < J n`
(each a difference of two lower sets) with `0 ≤ (ε * (-1)^j) * ξ y` for some `ε ∈ {1, -1}`. -/
theorem exists_alternating_partition_of_signChanges_le {ξ : β → ℝ} {n : ℕ}
    (hS : signChanges ξ ≤ n) :
    ∃ (J : Fin (n + 1) → Set β) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ j, ∃ A B : Set β, IsLowerSet A ∧ IsLowerSet B ∧ J j = A \ B) ∧
      Pairwise (Disjoint on J) ∧ (⋃ j, J j) = Set.univ ∧
      (∀ ⦃j₁ j₂⦄, j₁ < j₂ → ∀ ⦃y₁⦄, y₁ ∈ J j₁ → ∀ ⦃y₂⦄, y₂ ∈ J j₂ → y₁ < y₂) ∧
      (∀ j, ∀ y ∈ J j, 0 ≤ (ε * (-1 : ℝ) ^ (j : ℕ)) * ξ y) := by
  have hno : ¬ ∃ x : Fin (n + 2) → β, StrictMono x ∧
      ∀ i : Fin (n + 1), ξ (x i.castSucc) * ξ (x i.succ) < 0 := fun ⟨x, hx, halt⟩ ↦
    (Nat.cast_lt.mpr (Nat.lt_succ_self n)).not_ge
      ((natCast_le_signChanges_of_strictMono hx halt).trans hS)
  rcases altLowerSet_univ_or_neg_univ_of_not_exists hno with h1 | h2
  · obtain ⟨J, hJ⟩ := partition_of_altLowerSet_univ h1; exact ⟨J, 1, Or.inl rfl, hJ⟩
  · obtain ⟨J, hJ⟩ := partition_of_altLowerSet_univ h2; exact ⟨J, -1, Or.inr rfl, hJ⟩

/-- For `1 ≤ n`, `(n : ℕ∞) ≤ signChanges f` if and only if there exist `n + 1` strictly increasing
points in `β` at which `f` has strictly alternating nonzero signs. -/
theorem natCast_le_signChanges_iff_exists_strictMono {f : β → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (n : ℕ∞) ≤ signChanges f ↔ ∃ x : Fin (n + 1) → β, StrictMono x ∧
      ∀ i : Fin n, f (x i.castSucc) * f (x i.succ) < 0 := by
  refine ⟨fun hge ↦ ?_, fun ⟨x, hx, halt⟩ ↦ natCast_le_signChanges_of_strictMono hx halt⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  by_contra hno
  obtain ⟨ε, hε, huniv⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ altLowerSet f ε (m + 1) = Set.univ :=
    (altLowerSet_univ_or_neg_univ_of_not_exists hno).elim (fun h ↦ ⟨1, Or.inl rfl, h⟩)
      (fun h ↦ ⟨-1, Or.inr rfl, h⟩)
  obtain ⟨J, -, -, hJ_univ, hJ_ord, hJ_sign⟩ := partition_of_altLowerSet_univ huniv
  have hle : signChanges f ≤ m := signChanges_le_iff.mpr fun l hl ↦ Nat.cast_le.mpr <|
    signVariations_le_of_ordered_const_sign_cover f m J hl
      (fun x _ ↦ Set.mem_iUnion.mp (hJ_univ ▸ Set.mem_univ x)) hJ_ord fun j ↦ by
        have hnz : ε * (-1 : ℝ) ^ (j : ℕ) ≠ 0 := fun h0 ↦ by
          have := altSign_sq hε j; rw [h0, zero_mul] at this; norm_num at this
        exact (lt_or_gt_of_ne hnz).imp
          (fun hn y hy ↦ nonpos_of_mul_nonneg_right (hJ_sign j y hy) hn)
          (fun hp y hy ↦ nonneg_of_mul_nonneg_right (hJ_sign j y hy) hp)
  exact (Nat.cast_lt.mpr (Nat.lt_succ_self m)).not_ge (hge.trans hle)

/-- **Alternating measurable interval partition**: in any linearly ordered topological space
equipped with `OpensMeasurableSpace`, if `Function.signChanges ξ ≤ n`, then `β` partitions into
`n + 1` pairwise disjoint measurable intervals `J 0 < ··· < J n` on which `ξ` has alternating weak
sign `0 ≤ (ε * (-1)^j) * ξ y` for some `ε ∈ {1, -1}`. -/
theorem exists_measurable_alternating_partition_of_signChanges_le
    [TopologicalSpace β] [OrderTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {ξ : β → ℝ} {n : ℕ} (hS : signChanges ξ ≤ n) :
    ∃ (J : Fin (n + 1) → Set β) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ j, MeasurableSet (J j)) ∧ Pairwise (Disjoint on J) ∧ (⋃ j, J j) = Set.univ ∧
      (∀ ⦃j₁ j₂⦄, j₁ < j₂ → ∀ ⦃y₁⦄, y₁ ∈ J j₁ → ∀ ⦃y₂⦄, y₂ ∈ J j₂ → y₁ < y₂) ∧
      (∀ j, ∀ y ∈ J j, 0 ≤ (ε * (-1 : ℝ) ^ (j : ℕ)) * ξ y) := by
  obtain ⟨J, ε, hε, hlow, hdisj, huniv, hord, hsign⟩ :=
    exists_alternating_partition_of_signChanges_le hS
  refine ⟨J, ε, hε, fun j ↦ ?_, hdisj, huniv, hord, hsign⟩
  obtain ⟨A, B, hA, hB, hJ⟩ := hlow j; rw [hJ]; exact hA.measurableSet.diff hB.measurableSet

end AlternatingPartition

end Function

/-! ### 3. Distinct zero counting on `ℝ` and Rolle zero bounds -/

private lemma le_encard_iff_exists_strictMono {α : Type*} [LinearOrder α] (s : Set α) (k : ℕ) :
    (k : ℕ∞) ≤ s.encard ↔ ∃ x : Fin k → α, StrictMono x ∧ ∀ i, x i ∈ s := by
  rw [Set.le_encard_iff_exists_fin_injective]; constructor
  · rintro ⟨g, hg, hinj⟩
    let F : Finset α := Finset.univ.map ⟨g, hinj⟩
    have hcard : F.card = k := by simp [F]
    let e := F.orderEmbOfFin hcard
    refine ⟨e, e.strictMono, fun i ↦ ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp (F.orderEmbOfFin_mem hcard i)
    exact (show g j = e i from hj) ▸ hg j
  · rintro ⟨x, hx, hxs⟩; exact ⟨x, hxs, hx.injective⟩

namespace Real

/-- The extended cardinality `ℕ∞` of distinct zeros of `f : ℝ → ℝ` inside `s : Set ℝ`. -/
@[expose] noncomputable def zeroCountOn (s : Set ℝ) (f : ℝ → ℝ) : ℕ∞ := {x ∈ s | f x = 0}.encard

theorem zeroCountOn_def (s : Set ℝ) (f : ℝ → ℝ) : zeroCountOn s f = {x ∈ s | f x = 0}.encard := rfl

@[simp, grind =]
theorem zeroCountOn_empty (f : ℝ → ℝ) : zeroCountOn ∅ f = 0 := by simp [zeroCountOn_def]

/-- Monotonicity of `Real.zeroCountOn` in the domain set `s`. -/
theorem zeroCountOn_mono {s t : Set ℝ} (hst : s ⊆ t) (f : ℝ → ℝ) :
    zeroCountOn s f ≤ zeroCountOn t f := Set.encard_le_encard fun _ hx ↦ ⟨hst hx.1, hx.2⟩

/-- Congruence of `Real.zeroCountOn` for functions agreeing on `s`. -/
theorem zeroCountOn_congr {s : Set ℝ} {f g : ℝ → ℝ} (h : ∀ x ∈ s, f x = g x) :
    zeroCountOn s f = zeroCountOn s g := by
  simp only [zeroCountOn_def]; congr 1; ext x; exact and_congr_right fun hx ↦ by rw [h x hx]

/-- Multiplying by a factor `w` with no zeros on `s` preserves `Real.zeroCountOn s`. -/
theorem zeroCountOn_mul_of_ne_zero {s : Set ℝ} {w f : ℝ → ℝ} (hw : ∀ x ∈ s, w x ≠ 0) :
    zeroCountOn s (fun x ↦ w x * f x) = zeroCountOn s f := by
  simp only [zeroCountOn_def]; congr 1; ext x
  exact and_congr_right fun hx ↦ mul_eq_zero_iff_left (hw x hx)

/-- Dividing by a denominator `w` that is nowhere zero on `s` preserves `Real.zeroCountOn s`. -/
theorem zeroCountOn_div_of_ne_zero {s : Set ℝ} {f w : ℝ → ℝ} (hw : ∀ x ∈ s, w x ≠ 0) :
    zeroCountOn s (fun x ↦ f x / w x) = zeroCountOn s f := by
  simp only [zeroCountOn_def]; congr 1; ext x
  exact and_congr_right fun hx ↦ div_eq_zero_iff.trans (or_iff_left (hw x hx))

/-- Adjoining a new zero `x₀ ∉ s` increases `Real.zeroCountOn` by `1`. -/
theorem zeroCountOn_insert_of_eq_zero {s : Set ℝ} {x₀ : ℝ} {f : ℝ → ℝ}
    (hx₀ : x₀ ∉ s) (hf₀ : f x₀ = 0) : zeroCountOn (insert x₀ s) f = zeroCountOn s f + 1 := by
  simp only [zeroCountOn_def]
  have hins : {x ∈ insert x₀ s | f x = 0} = insert x₀ {x ∈ s | f x = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact ⟨by rintro ⟨rfl | hxs, hfx⟩; exacts [Or.inl rfl, Or.inr ⟨hxs, hfx⟩],
      by rintro (rfl | ⟨hxs, hfx⟩); exacts [⟨Or.inl rfl, hf₀⟩, ⟨Or.inr hxs, hfx⟩]⟩
  have hnot : x₀ ∉ {x ∈ s | f x = 0} := fun h ↦ hx₀ h.1
  rw [hins, Set.encard_insert_of_notMem hnot]

/-- **Rolle distinct-zero bound (`HasDerivAt` form)**: on any order-connected subset `s ⊆ ℝ`, if
`f` is continuous on `s` and has derivative `f'` at every point of `interior s`, then
`zeroCountOn s f ≤ zeroCountOn (interior s) f' + 1`. -/
theorem zeroCountOn_le_of_hasDerivAt_interior_add_one {s : Set ℝ} (hs : s.OrdConnected)
    {f f' : ℝ → ℝ} (hcont : ContinuousOn f s) (hderiv : ∀ x ∈ interior s, HasDerivAt f (f' x) x) :
    zeroCountOn s f ≤ zeroCountOn (interior s) f' + 1 := by
  cases hcount : zeroCountOn (interior s) f' with
  | top => simp
  | coe m =>
    by_contra hgt; push Not at hgt
    obtain ⟨x, hx_mono, hx_zero⟩ := (le_encard_iff_exists_strictMono _ (m + 2)).mp
      (Order.add_one_le_of_lt (by simpa [zeroCountOn_def] using hgt))
    choose c hc_Ioo hc_int hc_zero using fun i : Fin (m + 1) ↦ show
        ∃ c ∈ Set.Ioo (x i.castSucc) (x i.succ), c ∈ interior s ∧ f' c = 0 from by
      have hIcc := hs.out (hx_zero i.castSucc).1 (hx_zero i.succ).1
      have hIoo := interior_maximal (Set.Ioo_subset_Icc_self.trans hIcc) isOpen_Ioo
      obtain ⟨c, hc_mem, hc_zero⟩ := exists_hasDerivAt_eq_zero (hx_mono i.castSucc_lt_succ)
        (hcont.mono hIcc) ((hx_zero i.castSucc).2.trans (hx_zero i.succ).2.symm)
        fun z hz ↦ hderiv z (hIoo hz)
      exact ⟨c, hc_mem, hIoo hc_mem, hc_zero⟩
    have hc_mono : StrictMono c := fun i j hij ↦ (hc_Ioo i).2.trans
      ((hx_mono.monotone (by rw [Fin.le_iff_val_le_val]; simp; omega)).trans_lt (hc_Ioo j).1)
    have hge' : ((m + 1 : ℕ) : ℕ∞) ≤ zeroCountOn (interior s) f' :=
      (le_encard_iff_exists_strictMono _ (m + 1)).mpr ⟨c, hc_mono, fun i ↦ ⟨hc_int i, hc_zero i⟩⟩
    rw [hcount] at hge'; exact (Nat.cast_lt.mpr (Nat.lt_succ_self m)).not_ge hge'

/-- **Rolle distinct-zero bound (interior form)**: on any order-connected subset `s ⊆ ℝ`, if `f` is
continuous on `s` and differentiable on `interior s`, then
`zeroCountOn s f ≤ zeroCountOn (interior s) (deriv f) + 1`. -/
theorem zeroCountOn_le_deriv_interior_add_one {s : Set ℝ} (hs : s.OrdConnected) {f : ℝ → ℝ}
    (hcont : ContinuousOn f s) (hdiff : DifferentiableOn ℝ f (interior s)) :
    zeroCountOn s f ≤ zeroCountOn (interior s) (deriv f) + 1 :=
  zeroCountOn_le_of_hasDerivAt_interior_add_one hs hcont fun _ hx ↦
    (hdiff.differentiableAt (isOpen_interior.mem_nhds hx)).hasDerivAt

/-- **Rolle distinct-zero bound**: on any order-connected subset `s ⊆ ℝ`, if `f` is continuous on
`s` and differentiable on `interior s`, then `zeroCountOn s f ≤ zeroCountOn s (deriv f) + 1`. -/
theorem zeroCountOn_le_deriv_add_one {s : Set ℝ} (hs : s.OrdConnected) {f : ℝ → ℝ}
    (hcont : ContinuousOn f s) (hdiff : DifferentiableOn ℝ f (interior s)) :
    zeroCountOn s f ≤ zeroCountOn s (deriv f) + 1 :=
  (zeroCountOn_le_deriv_interior_add_one hs hcont hdiff).trans
    (add_le_add (zeroCountOn_mono interior_subset (deriv f)) le_rfl)

/-- **Rolle distinct-zero bound on `[a, b]`**: if `f` is continuous on `[a, b]` and differentiable
on `(a, b)`, then `zeroCountOn [a, b] f ≤ zeroCountOn [a, b] (deriv f) + 1`. -/
theorem zeroCountOn_Icc_le_deriv_add_one {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hdiff : DifferentiableOn ℝ f (Set.Ioo a b)) :
    zeroCountOn (Set.Icc a b) f ≤ zeroCountOn (Set.Icc a b) (deriv f) + 1 :=
  zeroCountOn_le_deriv_add_one Set.ordConnected_Icc hcont (by rwa [interior_Icc])

/-- **Rolle distinct-zero bound on `(a, b]`**: if `f` is continuous on `(a, b]` and differentiable
on `(a, b)`, then `zeroCountOn (a, b] f ≤ zeroCountOn (a, b] (deriv f) + 1`. -/
theorem zeroCountOn_Ioc_le_deriv_add_one {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioc a b)) (hdiff : DifferentiableOn ℝ f (Set.Ioo a b)) :
    zeroCountOn (Set.Ioc a b) f ≤ zeroCountOn (Set.Ioc a b) (deriv f) + 1 :=
  zeroCountOn_le_deriv_add_one Set.ordConnected_Ioc hcont (by rwa [interior_Ioc])

end Real

/-! ### 4. Karlin's oscillation (zero-counting) theorem -/

namespace Matrix

section KarlinOscillation

private lemma signChanges_indicator_compl_le {β : Type*} [LinearOrder β] {ξ : β → ℝ} {m : ℕ}
    {J : Fin (m + 2) → Set β} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hJ_univ : (⋃ j, J j) = Set.univ)
    (hJ_ord : ∀ ⦃j₁ j₂⦄, j₁ < j₂ → ∀ ⦃y₁⦄, y₁ ∈ J j₁ → ∀ ⦃y₂⦄, y₂ ∈ J j₂ → y₁ < y₂)
    (hJ_sign : ∀ j, ∀ y ∈ J j, 0 ≤ (ε * (-1 : ℝ) ^ (j : ℕ)) * ξ y) (j₀ : Fin (m + 2)) {ξ' : β → ℝ}
    (hξ'_zero : ∀ y ∈ J j₀, ξ' y = 0) (hξ'_eq : ∀ y ∉ J j₀, ξ' y = ξ y) :
    Function.signChanges ξ' ≤ m := by
  classical
  by_contra hgt; push Not at hgt
  obtain ⟨u, hu_mono, halt⟩ := (Function.natCast_le_signChanges_iff_exists_strictMono
    (Nat.succ_pos m)).mp (Order.add_one_le_of_lt hgt)
  have hu_not_j₀ : ∀ i : Fin (m + 2), u i ∉ J j₀ := fun i hmem ↦ by
    have h0 := hξ'_zero (u i) hmem
    if hi : i.1 < m + 1 then
      have h := halt ⟨i.1, hi⟩
      rw [show (⟨i.1, hi⟩ : Fin (m + 1)).castSucc = i from Fin.ext rfl, h0, zero_mul] at h
      exact lt_irrefl 0 h
    else
      have h := halt ⟨m, by omega⟩
      rw [show (⟨m, by omega⟩ : Fin (m + 1)).succ = i from Fin.ext (by simp; omega), h0,
        mul_zero] at h; exact lt_irrefl 0 h
  choose φ hφ using fun i : Fin (m + 2) ↦ Set.mem_iUnion.mp (hJ_univ ▸ Set.mem_univ (u i))
  have hnot_inj : ¬ Function.Injective φ := fun hinj ↦ by
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp hinj j₀; exact hu_not_j₀ i (hi ▸ hφ i)
  have hφ_mono : Monotone φ := fun i k hik ↦ (eq_or_lt_of_le hik).elim (· ▸ le_rfl) fun hlt ↦ by
    by_contra hgt_φ; exact not_lt_of_gt (hu_mono hlt) (hJ_ord (not_le.mp hgt_φ) (hφ k) (hφ i))
  simp only [Function.Injective, not_forall] at hnot_inj; obtain ⟨a, b, heq, hne⟩ := hnot_inj
  obtain ⟨a', b', hab, hab_eq⟩ : ∃ a' b' : Fin (m + 2), a' < b' ∧ φ a' = φ b' :=
    (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨a, b, h, heq⟩) (fun h ↦ ⟨b, a, h, heq.symm⟩)
  let i : Fin (m + 1) := ⟨a'.1, by omega⟩
  have hi_eq : φ i.castSucc = φ i.succ := le_antisymm (hφ_mono i.castSucc_lt_succ.le) <| by
    rw [show i.castSucc = a' from Fin.ext rfl, hab_eq]
    exact hφ_mono (by rw [Fin.le_iff_val_le_val]; change a'.1 + 1 ≤ b'.1; omega)
  let j := φ i.castSucc
  have hmul := mul_nonneg (hJ_sign j _ (hφ i.castSucc)) (hJ_sign j _ (hi_eq ▸ hφ i.succ))
  refine (halt i).not_ge ?_
  rw [hξ'_eq _ (hu_not_j₀ i.castSucc), hξ'_eq _ (hu_not_j₀ i.succ)]
  calc 0 ≤ ((ε * (-1 : ℝ) ^ (j : ℕ)) * ξ (u i.castSucc)) *
          ((ε * (-1 : ℝ) ^ (j : ℕ)) * ξ (u i.succ)) := hmul
    _ = ((ε * (-1 : ℝ) ^ (j : ℕ)) * (ε * (-1 : ℝ) ^ (j : ℕ))) *
          (ξ (u i.castSucc) * ξ (u i.succ)) := by ring
    _ = ξ (u i.castSucc) * ξ (u i.succ) := by rw [altSign_sq hε j, one_mul]

private lemma det_integral_matrix_eq_integral_det {β : Type*} [MeasurableSpace β] {m : ℕ}
    (ν : Fin m → Measure β) [∀ j, IsFiniteMeasure (ν j)]
    (F : Fin m → β → ℝ) (hF_int : ∀ r j, Integrable (F r) (ν j)) :
    (Matrix.of fun r j : Fin m ↦ ∫ y, F r y ∂(ν j)).det =
      ∫ y : Fin m → β, (Matrix.of fun r j : Fin m ↦ F r (y j)).det ∂(Measure.pi ν) := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  have hint_prod : ∀ π : Equiv.Perm (Fin m),
      Integrable (fun y : Fin m → β ↦ (Equiv.Perm.sign π : ℝ) * ∏ j : Fin m, F (π j) (y j))
        (Measure.pi ν) := fun π ↦
    (MeasureTheory.Integrable.fintype_prod fun j ↦ hF_int (π j) j).const_mul _
  have hterm : ∀ π : Equiv.Perm (Fin m),
      Equiv.Perm.sign π • (∏ j : Fin m, ∫ y, F (π j) y ∂(ν j)) =
        ∫ y : Fin m → β, (Equiv.Perm.sign π : ℝ) * (∏ j : Fin m, F (π j) (y j))
          ∂(Measure.pi ν) := fun π ↦ by
    rw [Units.smul_def, zsmul_eq_mul,
      ← MeasureTheory.integral_fintype_prod_eq_prod (fun j y ↦ F (π j) y), integral_const_mul]
  have hcast : ∀ (π : Equiv.Perm (Fin m)) (x : ℝ),
      Equiv.Perm.sign π • x = (Equiv.Perm.sign π : ℝ) * x := fun _ _ ↦ by
    rw [Units.smul_def, zsmul_eq_mul]
  simp_rw [hterm, hcast]
  exact (integral_finsetSum Finset.univ fun π _ ↦ hint_prod π).symm

private lemma karlin_contradiction_of_pos_blocks
    {α β : Type*} [LinearOrder α] [LinearOrder β] [MeasurableSpace β] (μ : Measure β)
    {K : Matrix α β ℝ} (hK : K.IsTotallyPositive) (hK_meas : ∀ x, Measurable (K x))
    {ξ : β → ℝ} {n : ℕ} {x₀ : α} (hx₀ : ∫ y, ξ y * K x₀ y ∂μ ≠ 0)
    {w : Fin (n + 1) → α} (hw_mono : StrictMono w) (hw_zero : ∀ r, ∫ y, ξ y * K (w r) y ∂μ = 0)
    {J : Fin (n + 1) → Set β} (hJ_meas : ∀ j, MeasurableSet (J j))
    (hJ_ord : ∀ ⦃j₁ j₂⦄, j₁ < j₂ → ∀ ⦃y₁⦄, y₁ ∈ J j₁ → ∀ ⦃y₂⦄, y₂ ∈ J j₂ → y₁ < y₂)
    {σ : Fin (n + 1) → ℝ} (habs_int : ∀ x, Integrable (fun y ↦ |ξ y| * K x y) μ)
    (hsum_int : ∀ x, (∫ y, ξ y * K x y ∂μ) = ∑ j, σ j * ∫ y in J j, |ξ y| * K x y ∂μ)
    (hpos_block : ∀ j, 0 < ∫ y in J j, |ξ y| * K x₀ y ∂μ) : False := by
  classical
  have hx₀_not_img : x₀ ∉ Finset.univ.image w := fun hmem ↦ by
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hmem; exact hx₀ (hw_zero r)
  let S : Finset α := insert x₀ (Finset.univ.image w)
  have hS_card : S.card = n + 2 := by
    rw [Finset.card_insert_of_notMem hx₀_not_img,
      Finset.card_image_of_injective _ hw_mono.injective, Finset.card_fin]
  let z := S.orderEmbOfFin hS_card
  obtain ⟨i₀, hi₀⟩ : x₀ ∈ Set.range z := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self _ _
  have hz_zero : ∀ i : Fin (n + 2), i ≠ i₀ → ∫ y, ξ y * K (z i) y ∂μ = 0 := fun i hne ↦ by
    have hne_x₀ : z i ≠ x₀ := fun heq ↦ hne (z.strictMono.injective (heq.trans hi₀.symm))
    obtain ⟨r, -, hr⟩ := Finset.mem_image.mp
      ((Finset.mem_insert.mp (S.orderEmbOfFin_mem hS_card i)).resolve_left hne_x₀)
    exact hr ▸ hw_zero r
  let w₀ : β → ℝ := fun y ↦ |ξ y| * K x₀ y
  have hw₀_nn : ∀ y, 0 ≤ w₀ y := fun y ↦ mul_nonneg (abs_nonneg _) (hK.entry_pos x₀ y).le
  let ν : Fin (n + 1) → Measure β := fun j ↦
    (μ.restrict (J j)).withDensity (fun y ↦ ENNReal.ofReal (w₀ y))
  have hν_fin : ∀ j, IsFiniteMeasure (ν j) := fun _ ↦
    isFiniteMeasure_withDensity_ofReal (habs_int x₀).integrableOn.hasFiniteIntegral
  let R : α → β → ℝ := fun x y ↦ K x y / K x₀ y
  have hR_meas : ∀ x, Measurable (R x) := fun x ↦ (hK_meas x).div (hK_meas x₀)
  have hf_ae : ∀ j, AEMeasurable (fun y ↦ ENNReal.ofReal (w₀ y)) (μ.restrict (J j)) :=
    fun _ ↦ (habs_int x₀).integrableOn.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hR_int : ∀ x j, Integrable (R x) (ν j) := fun x j ↦ by
    refine ⟨(hR_meas x).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_withDensity_eq_lintegral_mul₀ (hf_ae j) (hR_meas x).eNorm.aemeasurable,
      show ∫⁻ y in J j, ((fun z ↦ ENNReal.ofReal (w₀ z)) * fun z ↦ ‖R x z‖ₑ) y ∂μ =
          ∫⁻ y in J j, ‖|ξ y| * K x y‖ₑ ∂μ from lintegral_congr fun y ↦ by
        change ENNReal.ofReal (w₀ y) * ‖R x y‖ₑ = ‖|ξ y| * K x y‖ₑ
        rw [Real.eNorm_eq_ofReal (div_nonneg (hK.entry_pos x y).le (hK.entry_pos x₀ y).le),
          Real.eNorm_eq_ofReal (mul_nonneg (abs_nonneg _) (hK.entry_pos x y).le),
          ← ENNReal.ofReal_mul (hw₀_nn y)]
        exact congrArg ENNReal.ofReal (by dsimp [w₀, R]; rw [mul_assoc,
          mul_div_cancel₀ _ (hK.entry_pos x₀ y).ne'])]
    exact hasFiniteIntegral_iff_eNorm.mp (habs_int x).integrableOn.hasFiniteIntegral
  have hR_val : ∀ x j, (∫ y, R x y ∂(ν j)) = ∫ y in J j, |ξ y| * K x y ∂μ := fun x j ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hf_ae j) (ae_of_all _ fun _ ↦ by simp)]
    refine setIntegral_congr_fun (hJ_meas j) fun y _ ↦ ?_
    change (ENNReal.ofReal (w₀ y)).toReal • R x y = |ξ y| * K x y
    rw [ENNReal.toReal_ofReal (hw₀_nn y), smul_eq_mul]
    dsimp [w₀, R]; rw [mul_assoc, mul_div_cancel₀ _ (hK.entry_pos x₀ y).ne']
  let C : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := Matrix.of fun i ↦
    Fin.snoc (fun j : Fin (n + 1) ↦ ∫ y, R (z i) y ∂(ν j)) (∫ y, ξ y * K (z i) y ∂μ)
  have hC_det_zero : C.det = 0 := by
    let v : Fin (n + 2) → ℝ := Fin.snoc σ (-1)
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, fun h0 ↦ by
      have := congrFun h0 (Fin.last (n + 1)); simp [v] at this, ?_⟩
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [Pi.zero_apply, C, v, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, hR_val,
      mul_neg, mul_one]
    rw [hsum_int (z i), show (∑ j : Fin (n + 1), (∫ y in J j, |ξ y| * K (z i) y ∂μ) * σ j) =
      ∑ j : Fin (n + 1), σ j * ∫ y in J j, |ξ y| * K (z i) y ∂μ from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, add_neg_cancel]
  have hC_cofactor : C.det = (-1 : ℝ) ^ (i₀.1 + (n + 1)) * (∫ y, ξ y * K x₀ y ∂μ) *
      (Matrix.of fun r j : Fin (n + 1) ↦ ∫ y, R (z (i₀.succAbove r)) y ∂(ν j)).det := by
    rw [Matrix.det_succ_column C (Fin.last (n + 1)), Finset.sum_eq_single i₀]
    · have hsub : C.submatrix i₀.succAbove (Fin.last (n + 1)).succAbove =
          Matrix.of fun r j : Fin (n + 1) ↦ ∫ y, R (z (i₀.succAbove r)) y ∂(ν j) := by
        ext r j; simp [C, Fin.succAbove_last, Fin.snoc_castSucc]
      rw [hsub]; simp [C, Fin.snoc_last, hi₀]
    · intro i _ hne; simp [C, Fin.snoc_last, hz_zero i hne]
    · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
  have hΔ_eq := @det_integral_matrix_eq_integral_det β _ (n + 1) ν hν_fin
    (fun r ↦ R (z (i₀.succAbove r))) (fun r j ↦ hR_int (z (i₀.succAbove r)) j)
  have hν_compl : ∀ j : Fin (n + 1), ν j (J j)ᶜ = 0 := fun j ↦ by
    rw [withDensity_apply _ (hJ_meas j).compl, Measure.restrict_restrict (hJ_meas j).compl,
      Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have hν_J_ne : ∀ j : Fin (n + 1), ν j (J j) ≠ 0 := fun j h0 ↦ by
    have huniv0 : ν j Set.univ = 0 :=
      Set.union_compl_self (J j) ▸ measure_union_null h0 (hν_compl j)
    have h1 : (∫ y, R x₀ y ∂(ν j)) = 0 := by simp [Measure.measure_univ_eq_zero.mp huniv0]
    exact (hpos_block j).ne' (hR_val x₀ j ▸ h1)
  have hae_in_J : ∀ᵐ y : Fin (n + 1) → β ∂(Measure.pi ν), ∀ j, y j ∈ J j :=
    eventually_all.mpr fun j ↦ ae_iff.mpr (Measure.pi_eval_preimage_null ν (hν_compl j))
  let g : (Fin (n + 1) → β) → ℝ :=
    fun y ↦ (Matrix.of fun r j : Fin (n + 1) ↦ R (z (i₀.succAbove r)) (y j)).det
  have hg_int : Integrable g (Measure.pi ν) := by
    have hg_sum : g = fun y ↦ ∑ π : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign π : ℝ) * ∏ j : Fin (n + 1), R (z (i₀.succAbove (π j))) (y j) := by
      ext y; simp only [g, Matrix.det_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [hg_sum]
    exact integrable_finsetSum Finset.univ fun π _ ↦
      (MeasureTheory.Integrable.fintype_prod
        fun j ↦ hR_int (z (i₀.succAbove (π j))) j).const_mul _
  have hg_pos_on : ∀ y : Fin (n + 1) → β, (∀ j, y j ∈ J j) → 0 < g y := fun y hy ↦ by
    have hmat : (Matrix.of fun r j : Fin (n + 1) ↦ R (z (i₀.succAbove r)) (y j)) =
        (K.submatrix (z ∘ i₀.succAbove) y) * Matrix.diagonal (fun j ↦ (K x₀ (y j))⁻¹) := by
      ext r j; simp [R, Matrix.mul_diagonal, div_eq_mul_inv]
    dsimp only [g]; rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_pos (hK (z.strictMono.comp i₀.strictMono_succAbove)
      (fun j₁ j₂ hj ↦ hJ_ord hj (hy j₁) (hy j₂)))
      (Finset.prod_pos fun j _ ↦ inv_pos.mpr (hK.entry_pos x₀ (y j)))
  have hΔ_pos : 0 < ∫ y, g y ∂(Measure.pi ν) := by
    rw [integral_pos_iff_support_of_nonneg_ae (hae_in_J.mono fun y hy ↦ (hg_pos_on y hy).le) hg_int]
    refine lt_of_lt_of_le ?_
      (measure_mono (s := Set.univ.pi J) fun y hy ↦ (hg_pos_on y fun j ↦ hy j trivial).ne')
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hν_J_ne j)
  rw [hC_det_zero, hΔ_eq] at hC_cofactor
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hx₀) hΔ_pos.ne' hC_cofactor.symm

/-- **Karlin's oscillation (zero-counting) theorem**: let `K : Matrix α β ℝ` be a totally positive
kernel from a linearly ordered set `α` to a linearly ordered space `β` equipped with
`OpensMeasurableSpace`, with `y ↦ K x y` measurable for every `x : α`. If `ξ : β → ℝ` has at most
`n` sign changes (`Function.signChanges ξ ≤ n`) and `y ↦ ξ y * K x y` is `μ`-integrable for every
`x : α`, then either the integral transform `x ↦ ∫ y, ξ y * K x y ∂μ` vanishes at at most `n`
points of `α`, or it vanishes identically on `α`. -/
theorem IsTotallyPositive.encard_integral_eq_zero_le_signChanges
    {α β : Type*} [LinearOrder α] [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β] (μ : Measure β)
    {K : Matrix α β ℝ} (hK : K.IsTotallyPositive) (hK_meas : ∀ x, Measurable (K x))
    {ξ : β → ℝ} {n : ℕ} (hS : Function.signChanges ξ ≤ n)
    (hInt : ∀ x, Integrable (fun y ↦ ξ y * K x y) μ) :
    {x : α | ∫ y, ξ y * K x y ∂μ = 0}.encard ≤ n ∨ ∀ x, ∫ y, ξ y * K x y ∂μ = 0 := by
  induction n using Nat.strong_induction_on generalizing ξ with
  | ind n ih =>
    classical
    by_contra hnot; push Not at hnot; obtain ⟨hgt, x₀, hx₀⟩ := hnot
    obtain ⟨w, hw_mono, hw_zero⟩ := (le_encard_iff_exists_strictMono _ (n + 1)).mp
      (Order.add_one_le_of_lt hgt)
    obtain ⟨J, ε, hε, hJ_meas, hJ_disj, hJ_univ, hJ_ord, hJ_sign⟩ :=
      Function.exists_measurable_alternating_partition_of_signChanges_le hS
    let σ : Fin (n + 1) → ℝ := fun j ↦ ε * (-1 : ℝ) ^ (j : ℕ)
    have hσ_sq : ∀ j, σ j * σ j = 1 := fun j ↦ altSign_sq hε j
    have hξ_eq_on : ∀ j, ∀ y ∈ J j, ξ y = σ j * |ξ y| := fun j y hy ↦ by
      have habs_σ : |σ j| = 1 := by
        have hsq : |σ j| * |σ j| = 1 := by rw [← abs_mul, hσ_sq j, abs_one]
        nlinarith [abs_nonneg (σ j)]
      rw [show |ξ y| = σ j * ξ y by
        rw [← one_mul |ξ y|, ← habs_σ, ← abs_mul, abs_of_nonneg (hJ_sign j y hy)],
        ← mul_assoc, hσ_sq j, one_mul]
    have habs_int : ∀ x, Integrable (fun y ↦ |ξ y| * K x y) μ := fun x ↦
      (hInt x).norm.congr (ae_of_all _ fun y ↦ show ‖ξ y * K x y‖ = |ξ y| * K x y by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hK.entry_pos x y)])
    have hsum_int : ∀ x,
        (∫ y, ξ y * K x y ∂μ) = ∑ j : Fin (n + 1), σ j * ∫ y in J j, |ξ y| * K x y ∂μ := fun x ↦ by
      rw [← setIntegral_univ, ← (by simpa using hJ_univ :
          (⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))), J j) = Set.univ),
        integral_biUnion_finset Finset.univ (fun j _ ↦ hJ_meas j)
          (fun j₁ _ j₂ _ hne ↦ hJ_disj hne) (fun j _ ↦ (hInt x).integrableOn)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← integral_const_mul]
      exact setIntegral_congr_fun (hJ_meas j) fun y hy ↦
        (congrArg (· * K x y) (hξ_eq_on j y hy)).trans (mul_assoc _ _ _)
    by_cases hzero_block : ∃ j₀ : Fin (n + 1), ∫ y in J j₀, |ξ y| * K x₀ y ∂μ = 0
    · obtain ⟨j₀, hj₀⟩ := hzero_block
      cases n with
      | zero =>
        have hj0_eq : j₀ = 0 := Fin.ext (by omega)
        subst hj0_eq
        have hx₀_eq := hsum_int x₀; rw [Fin.sum_univ_one, hj₀, mul_zero] at hx₀_eq
        exact hx₀ hx₀_eq
      | succ m =>
        have hae_zero : ∀ᵐ y ∂(μ.restrict (J j₀)), |ξ y| * K x₀ y = 0 :=
          (setIntegral_eq_zero_iff_of_nonneg_ae
            (ae_of_all _ fun y ↦ mul_nonneg (abs_nonneg _) (hK.entry_pos x₀ y).le)
            (habs_int x₀).integrableOn).mp hj₀
        let ξ' : β → ℝ := fun y ↦ if y ∈ J j₀ then 0 else ξ y
        have hξ'_ae : ξ' =ᵐ[μ] ξ := by
          rw [Filter.EventuallyEq, ae_iff, show {y : β | ¬ ξ' y = ξ y} =
              {y : β | ¬ (|ξ y| * K x₀ y = 0)} ∩ J j₀ by
            ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ξ']
            by_cases hy : y ∈ J j₀
            · simp [hy, (hK.entry_pos x₀ y).ne', eq_comm]
            · simp [hy], ← Measure.restrict_apply' (hJ_meas j₀)]
          exact ae_iff.mp hae_zero
        have hint_eq : ∀ x, (fun y ↦ ξ' y * K x y) =ᵐ[μ] (fun y ↦ ξ y * K x y) :=
          fun x ↦ hξ'_ae.mono fun y hy ↦ congrArg (· * K x y) hy
        have hval_eq : ∀ x, (∫ y, ξ' y * K x y ∂μ) = ∫ y, ξ y * K x y ∂μ :=
          fun x ↦ integral_congr_ae (hint_eq x)
        rcases ih m (Nat.lt_succ_self m) (ξ := ξ')
          (signChanges_indicator_compl_le hε hJ_univ hJ_ord hJ_sign j₀
            (fun _ hy ↦ ite_eq_left hy) (fun _ hy ↦ ite_eq_right hy))
          (fun x ↦ (hInt x).congr (hint_eq x).symm) with hle_m | hall_zero
        · simp_rw [hval_eq] at hle_m
          exact hgt.not_ge (hle_m.trans (Nat.cast_le.mpr (Nat.le_succ m)))
        · exact hx₀ (hval_eq x₀ ▸ hall_zero x₀)
    · push Not at hzero_block
      exact karlin_contradiction_of_pos_blocks μ hK hK_meas hx₀ hw_mono hw_zero hJ_meas hJ_ord
        habs_int hsum_int fun j ↦ lt_of_le_of_ne
          (integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (hK.entry_pos x₀ y).le)
          (hzero_block j).symm

/-- Non-identically-zero `ℕ∞` form of Karlin's oscillation theorem: if `K` is totally positive and
`x ↦ ∫ y, ξ y * K x y ∂μ` does not vanish identically, then the extended cardinality of its zeros
is bounded by `Function.signChanges ξ`. -/
theorem IsTotallyPositive.encard_integral_eq_zero_le_signChanges_of_exists_ne_zero
    {α β : Type*} [LinearOrder α] [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β] (μ : Measure β)
    {K : Matrix α β ℝ} (hK : K.IsTotallyPositive) (hK_meas : ∀ x, Measurable (K x))
    {ξ : β → ℝ} (hInt : ∀ x, Integrable (fun y ↦ ξ y * K x y) μ)
    (hne : ∃ x, ∫ y, ξ y * K x y ∂μ ≠ 0) :
    {x : α | ∫ y, ξ y * K x y ∂μ = 0}.encard ≤ Function.signChanges ξ := by
  cases hS : Function.signChanges ξ with
  | top => exact le_top
  | coe n =>
    exact (hK.encard_integral_eq_zero_le_signChanges μ hK_meas (le_of_eq hS) hInt).resolve_right
      fun hall ↦ let ⟨x₀, hx₀⟩ := hne; hx₀ (hall x₀)

end KarlinOscillation

/-! ### 5. Total positivity of the Poisson kernel and boundary sharpness at `0` -/

section PoissonKernel

/-- **Total positivity of the Poisson kernel on `(0, ∞)`**: the transition probability kernel
`K(x, k) = x^k e^{-x} / k!` from `Set.Ioi (0 : ℝ)` to `ℕ` is totally positive. -/
theorem isTotallyPositive_poissonPMF :
    (Matrix.of fun (x : Set.Ioi (0 : ℝ)) (k : ℕ) ↦
      (x : ℝ) ^ k * Real.exp (-(x : ℝ)) / (k.factorial : ℝ)).IsTotallyPositive := by
  intro m rows cols hrows hcols
  let M : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ Real.exp (Real.log (rows i : ℝ) * (cols j : ℝ))
  have hsub :
      ((Matrix.of fun (x : Set.Ioi (0 : ℝ)) (k : ℕ) ↦
        (x : ℝ) ^ k * Real.exp (-(x : ℝ)) / (k.factorial : ℝ)).submatrix rows cols) =
      Matrix.diagonal (fun i ↦ Real.exp (-(rows i : ℝ))) * M *
        Matrix.diagonal (fun j ↦ ((cols j).factorial : ℝ)⁻¹) := by
    ext i j
    simp only [submatrix_apply, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, M]
    rw [show Real.exp (Real.log (rows i : ℝ) * (cols j : ℝ)) = (rows i : ℝ) ^ (cols j) by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (rows i).2], div_eq_mul_inv]; ring
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_pos (mul_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
    (PaperLib.Real.det_exp_mul_pos
      (fun _ _ hi ↦ Real.log_lt_log (rows _).2 (hrows hi))
      (fun _ _ hj ↦ Nat.cast_lt.mpr (hcols hj))))
    (Finset.prod_pos fun _ _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))

/-- **Boundary sharpness on `[0, ∞)`**: extending the Poisson kernel `x^k e^{-x} / k!` to
`Set.Ici (0 : ℝ)` breaks strict total positivity, since the `2 × 2` minor on rows `(0, 1)` and
columns `(1, 2)` has determinant `0`. -/
theorem not_isTotallyPositive_poissonPMF_Ici_zero :
    ¬ (Matrix.of fun (x : Set.Ici (0 : ℝ)) (k : ℕ) ↦
      (x : ℝ) ^ k * Real.exp (-(x : ℝ)) / (k.factorial : ℝ)).IsTotallyPositive := by
  let K₀ : Matrix (Set.Ici (0 : ℝ)) ℕ ℝ :=
    Matrix.of fun x k ↦ (x : ℝ) ^ k * Real.exp (-(x : ℝ)) / (k.factorial : ℝ)
  let rows : Fin 2 → Set.Ici (0 : ℝ) := ![(⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)), ⟨1, zero_le_one⟩]
  let cols : Fin 2 → ℕ := ![1, 2]
  have hrows : StrictMono rows := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, rows] at hab ⊢
    · exact absurd hab (lt_irrefl _)
    · exact show (0 : ℝ) < 1 by norm_num
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)
  have hcols : StrictMono cols := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [cols]
  have hdet : (K₀.submatrix rows cols).det = 0 := by
    rw [Matrix.det_fin_two]; norm_num [K₀, rows, cols]
  exact fun hTP ↦ lt_irrefl 0 (hdet ▸ hTP hrows hcols)

end PoissonKernel

end Matrix

namespace Real

/-- **Karlin's oscillation theorem on subsets of `ℝ`**: for a subset `I₁ : Set ℝ`, a measure `μ`
on an ordered Borel space `I₂` (such as `I₂ = ℕ` with `Measure.count` or `I₂ : Set ℝ`), and a
kernel `K : ℝ → I₂ → ℝ` that is totally positive on `I₁ × I₂`, if `Function.signChanges ξ ≤ n`,
then `x ↦ ∫ y, ξ y * K x y ∂μ` either has `zeroCountOn I₁ ≤ n` or vanishes identically on `I₁`. -/
theorem zeroCountOn_integral_le_signChanges {I₂ : Type*} [LinearOrder I₂]
    [TopologicalSpace I₂] [OrderTopology I₂] [MeasurableSpace I₂] [OpensMeasurableSpace I₂]
    (I₁ : Set ℝ) (μ : Measure I₂) {K : ℝ → I₂ → ℝ}
    (hK : (Matrix.of fun (x : I₁) (y : I₂) ↦ K x.1 y).IsTotallyPositive)
    (hK_meas : ∀ x ∈ I₁, Measurable (K x)) {ξ : I₂ → ℝ} {n : ℕ}
    (hS : Function.signChanges ξ ≤ n) (hInt : ∀ x ∈ I₁, Integrable (fun y ↦ ξ y * K x y) μ) :
    zeroCountOn I₁ (fun x ↦ ∫ y, ξ y * K x y ∂μ) ≤ n ∨ ∀ x ∈ I₁, ∫ y, ξ y * K x y ∂μ = 0 := by
  have heq : zeroCountOn I₁ (fun x ↦ ∫ y, ξ y * K x y ∂μ) =
      {x : I₁ | ∫ y, ξ y * K x.1 y ∂μ = 0}.encard := by
    rw [zeroCountOn_def, show {x ∈ I₁ | ∫ y, ξ y * K x y ∂μ = 0} =
        Subtype.val '' {x : I₁ | ∫ y, ξ y * K x.1 y ∂μ = 0} by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
      exact ⟨fun ⟨hx, h0⟩ ↦ ⟨x, hx, h0, rfl⟩, by rintro ⟨_, hx, h0, rfl⟩; exact ⟨hx, h0⟩⟩,
      Subtype.val_injective.encard_image]
  rw [heq]
  exact (hK.encard_integral_eq_zero_le_signChanges μ (fun x ↦ hK_meas x.1 x.2) hS
    (fun x ↦ hInt x.1 x.2)).imp id (fun hall x hx ↦ hall ⟨x, hx⟩)

/-- Non-identically-zero `ℕ∞` form of `Real.zeroCountOn_integral_le_signChanges`. -/
theorem zeroCountOn_integral_le_signChanges_of_exists_ne_zero {I₂ : Type*} [LinearOrder I₂]
    [TopologicalSpace I₂] [OrderTopology I₂] [MeasurableSpace I₂] [OpensMeasurableSpace I₂]
    (I₁ : Set ℝ) (μ : Measure I₂) {K : ℝ → I₂ → ℝ}
    (hK : (Matrix.of fun (x : I₁) (y : I₂) ↦ K x.1 y).IsTotallyPositive)
    (hK_meas : ∀ x ∈ I₁, Measurable (K x)) {ξ : I₂ → ℝ}
    (hInt : ∀ x ∈ I₁, Integrable (fun y ↦ ξ y * K x y) μ)
    (hne : ∃ x ∈ I₁, ∫ y, ξ y * K x y ∂μ ≠ 0) :
    zeroCountOn I₁ (fun x ↦ ∫ y, ξ y * K x y ∂μ) ≤ Function.signChanges ξ := by
  cases hS : Function.signChanges ξ with
  | top => exact le_top
  | coe n =>
    exact (zeroCountOn_integral_le_signChanges I₁ μ hK hK_meas (le_of_eq hS) hInt).resolve_right
      fun hall ↦ let ⟨x₀, hx₀, hne₀⟩ := hne; hne₀ (hall x₀ hx₀)

/-- Sharp witness for Karlin's oscillation theorem with the Poisson kernel and `Measure.count` on
`ℕ`: the sequence `ξ = (-1, 1, 0, 0, ...)` has `Function.signChanges ξ = 1`, and its Poisson
integral transform on `(0, ∞)` equals `(x - 1) e^{-x}`, which has `zeroCountOn (Ioi 0) = 1`. -/
theorem zeroCountOn_poissonPMF_twoPoint_witness :
    let K : ℝ → ℕ → ℝ := fun x k ↦ x ^ k * Real.exp (-x) / (k.factorial : ℝ)
    let ξ : ℕ → ℝ := fun k ↦ if k = 0 then -1 else if k = 1 then 1 else 0
    Function.signChanges ξ = 1 ∧
      (∀ x > 0, Integrable (fun k ↦ ξ k * K x k) Measure.count) ∧
      zeroCountOn (Set.Ioi 0) (fun x ↦ ∫ k, ξ k * K x k ∂Measure.count) = 1 := by
  intro K ξ
  have hsc : Function.signChanges ξ = 1 := le_antisymm
    (Function.signChanges_nat_le_of_const_sign_ge (k₀ := 1) (Or.inr fun k hk ↦ by
      dsimp [ξ]; split_ifs with h0 h1
      · omega
      · exact zero_le_one
      · exact le_rfl))
    (Function.natCast_le_signChanges_of_strictMono (x := ![0, 1])
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
      (fun i ↦ by fin_cases i; norm_num [ξ]))
  have hdecomp : ∀ (x : ℝ) (k : ℕ), ξ k * K x k =
      Set.indicator {0} (fun _ ↦ -K x 0) k + Set.indicator {1} (fun _ ↦ K x 1) k := fun x k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [ξ]
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp [ξ]
      · simp [ξ, hk0, hk1]
  have hint_ind : ∀ (a : ℕ) (c : ℝ),
      Integrable (Set.indicator ({a} : Set ℕ) fun _ ↦ c) Measure.count := fun a _ ↦
    (integrableOn_const (hs := by simp)).integrable_indicator (measurableSet_singleton a)
  have hint : ∀ x > 0, Integrable (fun k ↦ ξ k * K x k) Measure.count := fun x _ ↦ by
    simp_rw [hdecomp x]; exact (hint_ind 0 (-K x 0)).add (hint_ind 1 (K x 1))
  have hval : ∀ x : ℝ, (∫ k, ξ k * K x k ∂Measure.count) = (x - 1) * Real.exp (-x) := fun x ↦ by
    simp_rw [hdecomp x]
    rw [integral_add (hint_ind 0 (-K x 0)) (hint_ind 1 (K x 1)),
      integral_indicator_const _ (measurableSet_singleton 0),
      integral_indicator_const _ (measurableSet_singleton 1)]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, K,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one]; ring
  refine ⟨hsc, hint, ?_⟩
  rw [zeroCountOn_congr (fun x _ ↦ hval x), zeroCountOn_def,
    show {x ∈ Set.Ioi (0 : ℝ) | (x - 1) * Real.exp (-x) = 0} = {1} by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_singleton_iff, mul_eq_zero,
        (Real.exp_pos (-x)).ne', or_false, sub_eq_zero]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by linarith, h⟩⟩,
    Set.encard_singleton]

end Real
