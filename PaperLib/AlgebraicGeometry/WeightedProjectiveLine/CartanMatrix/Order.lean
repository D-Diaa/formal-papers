module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.StringGroup.NormalForm

/-!
# Canonical Interval Poset and Order Isomorphism

Given a finite weight sequence `p : Fin t → ℕ`, the canonical interval vertex set
`StringGroup.CanonicalIndex p` (of cardinality $2 + \sum_{i=0}^{t-1} (p_i - 1)$) carries a bounded
partial order modeling $[0, \vec{c}] \subseteq \mathbb{L}(\mathbf{p})$. This module establishes:

1. **Decidable bounded partial order**: syntactic boolean order `CanonicalIndex.leRel`, partial
   order `CanonicalIndex.instPartialOrder`, computable `CanonicalIndex.instDecidableLE`, bounded
   order `CanonicalIndex.instBoundedOrder` with `⊥ = .zero` and `⊤ = .top`, and explicit upper/lower
   bound characterizations `CanonicalIndex.arm_le_iff` and `CanonicalIndex.le_arm_iff`.
2. **Arm-successor steps and sum decomposition**: `CanonicalIndex.armSucc` stepping along each arm
   towards `.top`, principal-filter splitting `CanonicalIndex.arm_le_iff_eq_or_armSucc_le`, and the
   finite sum decomposition `CanonicalIndex.sum_univ`.
3. **Order isomorphism with $[0, \vec{c}]$**: for positive weights `0 < p i`, the order-reflecting
   and order-preserving embedding `CanonicalIndex.toStringGroup_le_iff` and the bundled order
   isomorphism `StringGroup.canonicalIndexOrderIso`.

## Main declarations

* `AlgebraicGeometry.StringGroup.CanonicalIndex.leRel`,
  `AlgebraicGeometry.StringGroup.CanonicalIndex.instPartialOrder`,
  `AlgebraicGeometry.StringGroup.CanonicalIndex.instDecidableLE`,
  `AlgebraicGeometry.StringGroup.CanonicalIndex.instBoundedOrder`
* `AlgebraicGeometry.StringGroup.CanonicalIndex.arm_le_iff`,
  `AlgebraicGeometry.StringGroup.CanonicalIndex.le_arm_iff`,
  `AlgebraicGeometry.StringGroup.CanonicalIndex.armSucc`,
  `AlgebraicGeometry.StringGroup.CanonicalIndex.arm_le_iff_eq_or_armSucc_le`,
  `AlgebraicGeometry.StringGroup.CanonicalIndex.sum_univ`
* `AlgebraicGeometry.StringGroup.CanonicalIndex.toStringGroup_le_iff`,
  `AlgebraicGeometry.StringGroup.canonicalIndexOrderIso`
-/

public section

namespace AlgebraicGeometry

open StringGroup

namespace StringGroup

namespace CanonicalIndex

section OrderAndSum

/-- Syntactic boolean comparison on `CanonicalIndex p` placing `zero` at the bottom, `top` at the
top, and ordering `arm i s ≤ arm j s'` within each arm `i = j` by `s.1 ≤ s'.1`. -/
def leRel {t : ℕ} {p : Fin t → ℕ} : CanonicalIndex p → CanonicalIndex p → Bool
  | .zero, _ => true | .arm _ _, .zero => false
  | .arm i s, .arm j s' => decide (i = j ∧ s.1 ≤ s'.1)
  | .arm _ _, .top => true | .top, .zero => false | .top, .arm _ _ => false | .top, .top => true

/-- Definitional unfolding of `leRel`. -/
theorem leRel_def {t : ℕ} {p : Fin t → ℕ} (u v : CanonicalIndex p) :
    u.leRel v = match u, v with
      | .zero, _ => true | .arm _ _, .zero => false
      | .arm i s, .arm j s' => decide (i = j ∧ s.1 ≤ s'.1)
      | .arm _ _, .top => true | .top, .zero => false | .top, .arm _ _ => false
      | .top, .top => true := by rfl

/-- `zero` is below every vertex under `leRel`. -/
@[simp, grind =] theorem leRel_zero_left {t : ℕ} {p : Fin t → ℕ} (v : CanonicalIndex p) :
    (zero : CanonicalIndex p).leRel v = true := by rfl

/-- Every vertex is below `top` under `leRel`. -/
@[simp, grind =] theorem leRel_top_right {t : ℕ} {p : Fin t → ℕ} (u : CanonicalIndex p) :
    u.leRel top = true := by cases u <;> rfl

/-- No interior arm vertex is below `zero` under `leRel`. -/
@[simp, grind =] theorem leRel_arm_zero {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (p i - 1)) :
    (arm i s).leRel zero = false := by rfl

/-- `top` is not below `zero` under `leRel`. -/
@[simp, grind =] theorem leRel_top_zero {t : ℕ} {p : Fin t → ℕ} :
    (top : CanonicalIndex p).leRel zero = false := by rfl

/-- `top` is not below any interior arm vertex under `leRel`. -/
@[simp, grind =] theorem leRel_top_arm {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (p i - 1)) :
    top.leRel (arm i s) = false := by rfl

/-- Evaluation of `leRel` on two interior arm vertices. -/
@[simp, grind =] theorem leRel_arm_arm {t : ℕ} {p : Fin t → ℕ} (i j : Fin t)
    (s : Fin (p i - 1)) (s' : Fin (p j - 1)) :
    (arm i s).leRel (arm j s') = decide (i = j ∧ s.1 ≤ s'.1) := by rfl

/-- Reflexivity of the boolean order relation `leRel`. -/
@[simp, grind =] theorem leRel_refl {t : ℕ} {p : Fin t → ℕ} (u : CanonicalIndex p) :
    u.leRel u = true := by cases u <;> simp

/-- Canonical poset structure on `CanonicalIndex p` with minimum `zero`, maximum `top`, and
disjoint linear chains along the arms. -/
instance instPartialOrder {t : ℕ} (p : Fin t → ℕ) : PartialOrder (CanonicalIndex p) where
  le u v := u.leRel v = true
  le_refl u := u.leRel_refl
  le_trans u v w huv hvw := by
    cases u with
    | zero => rfl
    | top => cases v <;> simp at huv; exact hvw
    | arm i s =>
      cases v with
      | zero => simp at huv
      | top => cases w <;> simp at hvw; rfl
      | arm j s' =>
        rw [leRel_arm_arm, decide_eq_true_eq] at huv; obtain ⟨rfl, h1⟩ := huv
        cases w with
        | zero => simp at hvw
        | top => rfl
        | arm k s'' =>
          rw [leRel_arm_arm, decide_eq_true_eq] at hvw ⊢; exact ⟨hvw.1, Nat.le_trans h1 hvw.2⟩
  le_antisymm u v huv hvu := by
    cases u with
    | zero => cases v <;> simp at hvu; rfl
    | top => cases v <;> simp at huv; rfl
    | arm i s =>
      cases v with
      | zero => simp at huv
      | top => simp at hvu
      | arm j s' =>
        rw [leRel_arm_arm, decide_eq_true_eq] at huv hvu; obtain ⟨rfl, h1⟩ := huv
        exact congrArg _ (Fin.ext (Nat.le_antisymm h1 hvu.2))

/-- Characterization of `≤` on `CanonicalIndex p` in terms of `leRel`. -/
theorem le_iff_leRel {t : ℕ} {p : Fin t → ℕ} {u v : CanonicalIndex p} :
    u ≤ v ↔ u.leRel v = true := by rfl

/-- Computable decidability of `≤` on `CanonicalIndex p`. -/
instance instDecidableLE {t : ℕ} (p : Fin t → ℕ) :
    DecidableLE (CanonicalIndex p) :=
  fun u v ↦ decidable_of_iff (u.leRel v = true) le_iff_leRel.symm

/-- Bounded partial order structure on `CanonicalIndex p` with `⊥ = zero` and `⊤ = top`. -/
instance instBoundedOrder {t : ℕ} (p : Fin t → ℕ) : BoundedOrder (CanonicalIndex p) where
  bot := .zero
  bot_le v := le_iff_leRel.mpr (leRel_zero_left v)
  top := .top
  le_top u := le_iff_leRel.mpr u.leRel_top_right

/-- The bottom element `⊥` of `CanonicalIndex p` is `zero`. -/
@[simp, grind =] theorem bot_eq_zero {t : ℕ} {p : Fin t → ℕ} :
    (⊥ : CanonicalIndex p) = .zero := by rfl

/-- The top element `⊤` of `CanonicalIndex p` is `top`. -/
@[simp, grind =] theorem top_eq_top {t : ℕ} {p : Fin t → ℕ} :
    (⊤ : CanonicalIndex p) = .top := by rfl

/-- `zero` is less than or equal to every vertex in `CanonicalIndex p`. -/
@[simp] theorem zero_le {t : ℕ} {p : Fin t → ℕ} (v : CanonicalIndex p) :
    (.zero : CanonicalIndex p) ≤ v := bot_le

/-- Every vertex in `CanonicalIndex p` is less than or equal to `top`. -/
@[simp] theorem le_top' {t : ℕ} {p : Fin t → ℕ} (u : CanonicalIndex p) :
    u ≤ (.top : CanonicalIndex p) := le_top

/-- A vertex in `CanonicalIndex p` satisfies `u ≤ zero` iff `u = zero`. -/
@[simp, grind =] theorem le_zero_iff {t : ℕ} {p : Fin t → ℕ} {u : CanonicalIndex p} :
    u ≤ .zero ↔ u = .zero := by cases u <;> simp [le_iff_leRel]

/-- A vertex in `CanonicalIndex p` satisfies `top ≤ v` iff `v = top`. -/
@[simp, grind =] theorem top_le_iff {t : ℕ} {p : Fin t → ℕ} {v : CanonicalIndex p} :
    .top ≤ v ↔ v = .top := by cases v <;> simp [le_iff_leRel]

/-- Comparison of two interior arm vertices in `CanonicalIndex p`. -/
@[simp, grind =] theorem arm_le_arm_iff {t : ℕ} {p : Fin t → ℕ} {i j : Fin t}
    {s : Fin (p i - 1)} {s' : Fin (p j - 1)} :
    arm i s ≤ arm j s' ↔ i = j ∧ s.1 ≤ s'.1 := by simp [le_iff_leRel]

/-- Comparison of two interior vertices on the same arm `i` reduces to `s ≤ s'`. -/
@[grind =] theorem arm_le_arm_same_iff {t : ℕ} {p : Fin t → ℕ} {i : Fin t}
    {s s' : Fin (p i - 1)} : arm i s ≤ arm i s' ↔ s ≤ s' :=
  arm_le_arm_iff.trans ⟨fun ⟨_, h⟩ ↦ Fin.le_def.mpr h, fun h ↦ ⟨rfl, Fin.le_def.mp h⟩⟩

/-- Characterization of upper bounds of an interior arm vertex `arm i s`. -/
theorem arm_le_iff {t : ℕ} {p : Fin t → ℕ} {i : Fin t} {s : Fin (p i - 1)}
    {v : CanonicalIndex p} :
    arm i s ≤ v ↔ v = .top ∨ ∃ s' : Fin (p i - 1), s ≤ s' ∧ v = .arm i s' := by
  cases v with
  | zero => simp [le_iff_leRel]
  | top => simp
  | arm j s' =>
    rw [arm_le_arm_iff]
    refine ⟨fun ⟨hij, hle⟩ ↦ by subst hij; exact Or.inr ⟨s', Fin.le_def.mpr hle, rfl⟩, ?_⟩
    rintro (h | ⟨s'', hs'', h⟩); · cases h
    injection h with hij hs_eq; subst hij; obtain rfl : s' = s'' := eq_of_heq hs_eq
    exact ⟨rfl, Fin.le_def.mp hs''⟩

/-- Characterization of lower bounds of an interior arm vertex `arm i s'`. -/
theorem le_arm_iff {t : ℕ} {p : Fin t → ℕ} {i : Fin t} {s' : Fin (p i - 1)}
    {u : CanonicalIndex p} :
    u ≤ arm i s' ↔ u = .zero ∨ ∃ s : Fin (p i - 1), s ≤ s' ∧ u = .arm i s := by
  cases u with
  | zero => simp
  | top => simp [le_iff_leRel]
  | arm j s =>
    rw [arm_le_arm_iff]
    refine ⟨fun ⟨hji, hle⟩ ↦ by subst hji; exact Or.inr ⟨s, Fin.le_def.mpr hle, rfl⟩, ?_⟩
    rintro (h | ⟨s₀, hs₀, h⟩); · cases h
    injection h with hji hs_eq; subst hji; obtain rfl : s = s₀ := eq_of_heq hs_eq
    exact ⟨rfl, Fin.le_def.mp hs₀⟩

/-- For positive weights `0 < p i`, `toStringGroup` reflects and preserves the partial order:
`u.toStringGroup ≤ v.toStringGroup ↔ u ≤ v`. -/
@[simp, grind =] theorem toStringGroup_le_iff {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    {u v : CanonicalIndex p} : u.toStringGroup ≤ v.toStringGroup ↔ u ≤ v := by
  cases u with
  | zero =>
    rw [toStringGroup_zero]; exact ⟨fun _ ↦ zero_le v, fun _ ↦ (v.zero_le_and_le_canonical).1⟩
  | top =>
    rw [toStringGroup_top, top_le_iff]
    refine ⟨fun hle ↦ toStringGroup_injective hp ?_, fun hv ↦ by rw [hv, toStringGroup_top]⟩
    rw [toStringGroup_top]; exact le_antisymm_of_pos hp (v.zero_le_and_le_canonical).2 hle
  | arm i s =>
    cases v with
    | zero =>
      simp only [toStringGroup_zero, le_zero_iff, reduceCtorEq, iff_false]; intro hle
      have heq : (arm i s).toStringGroup = (zero : CanonicalIndex p).toStringGroup := by
        rw [toStringGroup_zero]
        exact le_antisymm_of_pos hp hle ((arm i s).zero_le_and_le_canonical).1
      cases toStringGroup_injective hp heq
    | top =>
      simp only [toStringGroup_top, le_top', iff_true]
      exact ((arm i s).zero_le_and_le_canonical).2
    | arm j s' =>
      rw [toStringGroup_arm, toStringGroup_arm, arm_le_arm_iff]
      have hsame_le : ∀ {k : Fin t} {a b : ℕ}, a ≤ b → a • gen p k ≤ b • gen p k :=
        fun {k a b} hab ↦ by
          rw [le_iff_sub_mem_effectiveSubmonoid]
          have hsub : b • gen p k - a • gen p k = (b - a) • gen p k :=
            (eq_sub_of_add_eq (by rw [← add_nsmul, Nat.sub_add_cancel hab])).symm
          exact hsub ▸ nsmul_mem (gen_mem_effectiveSubmonoid p k) (b - a)
      refine ⟨fun hle ↦ ?_, fun ⟨hij, hs⟩ ↦ by subst hij; exact hsame_le (by omega)⟩
      by_cases hij : i = j
      · subst hij; refine ⟨rfl, ?_⟩; by_contra hnot
        have hrev : (s'.1 + 1) • gen p i ≤ (s.1 + 1) • gen p i := hsame_le (by omega)
        have heq : (arm i s).toStringGroup = (arm i s').toStringGroup := by
          rw [toStringGroup_arm, toStringGroup_arm]; exact le_antisymm_of_pos hp hle hrev
        have hfin : s = s' := by injection toStringGroup_injective hp heq with _ hs_eq
        have hval := congrArg Fin.val hfin; omega
      · exfalso
        have hs_lt : s.1 + 1 < p i := by have hs := s.isLt; omega
        have hs'_lt : s'.1 + 1 < p j := by have hs' := s'.isLt; omega
        let r : Fin t → ℕ := fun k ↦
          if k = j then s'.1 + 1 else if k = i then p i - (s.1 + 1) else 0
        have hr_lt : ∀ k : Fin t, r k < p k := fun k ↦ by
          dsimp [r]; split_ifs with hkj hki; exacts [hkj ▸ hs'_lt, by subst hki; omega, hp k]
        have hneg_gen : -((s.1 + 1) • gen p i) =
            (p i - (s.1 + 1)) • gen p i + (-1 : ℤ) • canonical p := by
          symm; apply eq_neg_of_add_eq_zero_left
          have hadd : (p i - (s.1 + 1)) • gen p i + (s.1 + 1) • gen p i = canonical p := by
            rw [← add_nsmul, Nat.sub_add_cancel hs_lt.le, nsmul_gen]
          rw [add_right_comm, hadd, neg_one_zsmul, add_neg_cancel]
        have hsum_r : ∑ k : Fin t, r k • gen p k =
            (s'.1 + 1) • gen p j + (p i - (s.1 + 1)) • gen p i := by
          have hcompl := Finset.sum_sdiff (Finset.subset_univ ({j, i} : Finset (Fin t)))
            (f := fun k : Fin t ↦ r k • gen p k)
          have hzero : ∑ k ∈ Finset.univ \ {j, i}, r k • gen p k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, true_and, not_or] at hk
              simp [r, hk.1, hk.2]
          rw [hzero, zero_add] at hcompl
          rw [← hcompl, Finset.sum_pair (Ne.symm hij)]; simp [r, hij]
        have hcoeff : coeffCanonical hp ((s'.1 + 1) • gen p j - (s.1 + 1) • gen p i) = -1 :=
          coeffCanonical_eq_of_sum_eq hp hr_lt
            (by rw [sub_eq_add_neg, hneg_gen, hsum_r, add_assoc])
        have hnonneg := (le_iff_coeffCanonical_sub_nonneg hp).mp hle; omega

/-- For positive weights `0 < p i`, `u.leRel v = true ↔ u.toStringGroup ≤ v.toStringGroup`. -/
theorem leRel_eq_true_iff_toStringGroup_le {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (u v : CanonicalIndex p) : u.leRel v = true ↔ u.toStringGroup ≤ v.toStringGroup := by
  rw [← le_iff_leRel, toStringGroup_le_iff hp]

/-- Explicit case characterization of `(arm i s).toStringGroup ≤ v.toStringGroup` for `0 < p i`. -/
theorem toStringGroup_arm_le_iff {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (i : Fin t) (s : Fin (p i - 1)) (v : CanonicalIndex p) :
    (arm i s).toStringGroup ≤ v.toStringGroup ↔
      v = .top ∨ ∃ s' : Fin (p i - 1), s ≤ s' ∧ v = .arm i s' := by
  rw [toStringGroup_le_iff hp, arm_le_iff]

/-- Successor vertex of `arm i s` along arm `i` in `CanonicalIndex p`, equal to
`arm i ⟨s.1 + 1, _⟩` when `s.1 + 1 < p i - 1` and `top` at the outer arm tip `s.1 + 1 = p i - 1`. -/
def armSucc {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (p i - 1)) : CanonicalIndex p :=
  if h : s.1 + 1 < p i - 1 then .arm i ⟨s.1 + 1, h⟩ else .top

/-- Definitional unfolding of `armSucc`. -/
theorem armSucc_def {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (p i - 1)) :
    armSucc i s = if h : s.1 + 1 < p i - 1 then .arm i ⟨s.1 + 1, h⟩ else .top := by rfl

/-- When `s.1 + 1 < p i - 1`, `armSucc i s` advances to `arm i ⟨s.1 + 1, h⟩`. -/
@[simp, grind =] theorem armSucc_of_lt {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (p i - 1))
    (h : s.1 + 1 < p i - 1) : armSucc i s = .arm i ⟨s.1 + 1, h⟩ := by
  rw [armSucc_def, dite_eq_left_of_eq_true (eq_true h)]

/-- At the outer arm tip (`¬ s.1 + 1 < p i - 1`), `armSucc i s` equals `top`. -/
@[simp, grind =] theorem armSucc_of_not_lt {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (p i - 1))
    (h : ¬ s.1 + 1 < p i - 1) : armSucc i s = .top := by
  rw [armSucc_def, dite_eq_right_of_eq_false (eq_false h)]

/-- `armSucc i s` is never equal to `zero`. -/
@[simp] theorem armSucc_ne_zero {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (p i - 1)) :
    armSucc i s ≠ .zero := by rw [armSucc_def]; split_ifs <;> simp

/-- Every interior arm vertex `arm i s` is strictly less than its successor `armSucc i s`. -/
theorem arm_lt_armSucc {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (p i - 1)) :
    arm i s < armSucc i s := by
  rw [lt_iff_le_and_ne, armSucc_def]; split_ifs with h
  · refine ⟨by simp, fun heq ↦ ?_⟩; injection heq with _ hs_eq
    have hval := congrArg Fin.val hs_eq; dsimp at hval; omega
  · simp

/-- `armSucc i s` is never less than or equal to `arm i s`. -/
theorem not_armSucc_le_self {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (p i - 1)) :
    ¬ armSucc i s ≤ arm i s := (arm_lt_armSucc i s).not_ge

/-- The principal filter above `arm i s` splits disjointly into `{arm i s}` and the principal
filter above `armSucc i s`. -/
theorem arm_le_iff_eq_or_armSucc_le {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (p i - 1))
    (z : CanonicalIndex p) : arm i s ≤ z ↔ z = arm i s ∨ armSucc i s ≤ z := by
  rw [armSucc_def]; split_ifs with h
  · cases z with
    | zero => simp [le_iff_leRel]
    | top => simp
    | arm j s' =>
      simp only [arm_le_arm_iff, arm.injEq]; refine ⟨fun ⟨hij, hle⟩ ↦ ?_, ?_⟩
      · subst hij
        exact (eq_or_lt_of_le hle).elim
          (fun heq ↦ Or.inl ⟨rfl, heq_of_eq (Fin.ext heq.symm)⟩) (fun hlt ↦ Or.inr ⟨rfl, hlt⟩)
      · rintro (⟨rfl, hs_eq⟩ | ⟨rfl, hle⟩)
        · obtain rfl : s' = s := eq_of_heq hs_eq; exact ⟨rfl, le_rfl⟩
        · exact ⟨rfl, by omega⟩
  · have hmax : s.1 + 1 = p i - 1 := by have hs := s.isLt; omega
    cases z with
    | zero => simp [le_iff_leRel]
    | top => simp
    | arm j s' =>
      simp only [arm_le_arm_iff, top_le_iff, reduceCtorEq, or_false, arm.injEq]
      refine ⟨fun ⟨hij, hle⟩ ↦ ?_, fun ⟨hij, hs_eq⟩ ↦ ?_⟩
      · subst hij; have hs' := s'.isLt; exact ⟨rfl, heq_of_eq (Fin.ext (by omega))⟩
      · subst hij; obtain rfl : s' = s := eq_of_heq hs_eq; exact ⟨rfl, le_rfl⟩

/-- Decomposes any finite sum over `CanonicalIndex p` into `zero`, the double sum over arms and
interior vertices, and `top`. -/
theorem sum_univ {t : ℕ} {p : Fin t → ℕ} {M : Type*} [AddCommMonoid M] (f : CanonicalIndex p → M) :
    ∑ u : CanonicalIndex p, f u =
      f .zero + (∑ i : Fin t, ∑ s : Fin (p i - 1), f (.arm i s)) + f .top := by
  let e : CanonicalIndex p ≃ Option (Option (Σ i : Fin t, Fin (p i - 1))) :=
    { toFun := fun | .zero => none | .top => some none | .arm i s => some (some ⟨i, s⟩)
      invFun := fun | none => .zero | some none => .top | some (some ⟨i, s⟩) => .arm i s
      left_inv := fun u ↦ by cases u <;> rfl
      right_inv := fun x ↦ by rcases x with _ | (_ | ⟨i, s⟩) <;> rfl }
  rw [Fintype.sum_equiv e f (fun x ↦ f (e.symm x)) (fun u ↦ by cases u <;> rfl),
    Fintype.sum_option, Fintype.sum_option, Fintype.sum_sigma]
  dsimp [e]; rw [add_comm (f .top), add_assoc]

end OrderAndSum

end CanonicalIndex

/-- Bundled order isomorphism identifying `CanonicalIndex p` with the canonical interval
`{ y : StringGroup p // 0 ≤ y ∧ y ≤ canonical p }` for positive weights `0 < p i`. -/
noncomputable def canonicalIndexOrderIso {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    CanonicalIndex p ≃o { y : StringGroup p // 0 ≤ y ∧ y ≤ canonical p } where
  toEquiv := canonicalIndexEquiv hp
  map_rel_iff' {u v} := by
    change (canonicalIndexEquiv hp u : StringGroup p) ≤
      (canonicalIndexEquiv hp v : StringGroup p) ↔ u ≤ v
    rw [canonicalIndexEquiv_apply_coe, canonicalIndexEquiv_apply_coe,
      CanonicalIndex.toStringGroup_le_iff hp]

/-- Coercing `canonicalIndexOrderIso hp u` to `StringGroup p` yields `u.toStringGroup`. -/
@[simp, grind =] theorem canonicalIndexOrderIso_apply_coe {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (u : CanonicalIndex p) :
    ((canonicalIndexOrderIso hp u : { y : StringGroup p // 0 ≤ y ∧ y ≤ canonical p }) :
      StringGroup p) = u.toStringGroup :=
  canonicalIndexEquiv_apply_coe hp u

end StringGroup

end AlgebraicGeometry
