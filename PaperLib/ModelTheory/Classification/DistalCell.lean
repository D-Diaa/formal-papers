module

public import Mathlib.Basic.Real.Basic
public import Mathlib.ModelTheory.Semantics

import Mathlib.Data.Nat.Choose.Sum

/-!
# Weak Distal Cell Decompositions and the Strong Erdős–Hajnal Property

This module formalizes weak distal cell decompositions of partitioned first-order formulas
`φ : L.Formula (α ⊕ β)` in an `L`-structure `M`, invariance under semantic equivalence, Boolean
closure (`⊤`, `⊥`, `∼`, `⊓`, `⊔`, `imp`), the Chernikov–Starchenko polynomial-density strong
Erdős–Hajnal theorem, failure of weak distal cell decomposability for equality over infinite pure
sets in `Language.empty`, and `[Nontrivial]` positive and negative separation witnesses on `ℤ`.

## Main declarations

- `FirstOrder.Language.Formula.IsWeakDistalDecompIn`,
  `FirstOrder.Language.Formula.AdmitsWeakDistalDecompIn`,
  `FirstOrder.Language.Formula.AdmitsWeakDistalDecompIn.congr`: weak distal cell decompositions in
  `M` and transfer across semantic equivalence.
- `FirstOrder.Language.Formula.admitsWeakDistalDecompIn_top`,
  `FirstOrder.Language.Formula.admitsWeakDistalDecompIn_bot`,
  `FirstOrder.Language.Formula.IsWeakDistalDecompIn.not`,
  `FirstOrder.Language.Formula.AdmitsWeakDistalDecompIn.not`,
  `FirstOrder.Language.Formula.AdmitsWeakDistalDecompIn.inf`,
  `FirstOrder.Language.Formula.AdmitsWeakDistalDecompIn.sup`,
  `FirstOrder.Language.Formula.AdmitsWeakDistalDecompIn.imp`: Boolean closure.
- `FirstOrder.Language.distalSampleSize`, `FirstOrder.Language.distalErdosHajnalDelta`,
  `FirstOrder.Language.Formula.IsWeakDistalDecompIn.strong_erdos_hajnal`,
  `FirstOrder.Language.Formula.AdmitsWeakDistalDecompIn.exists_strong_erdos_hajnal`: the
  Chernikov–Starchenko strong Erdős–Hajnal theorem.
- `FirstOrder.Language.Formula.not_admitsWeakDistalDecompIn_empty_eq_of_infinite`,
  `FirstOrder.Language.exists_nontrivial_admitsWeakDistalDecompIn`,
  `FirstOrder.Language.exists_nontrivial_not_admitsWeakDistalDecompIn`: pure-set equality
  obstruction and `[Nontrivial]` separation witnesses on `ℤ`.
-/

@[expose] public section

universe u v w u₁ u₂

open FirstOrder

namespace FirstOrder.Language

/-! ### 1. Weak Distal Cell Decompositions and Boolean Closure -/

namespace Formula

section CellDecomposition

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- A finite list `Ψ` of cells `(r, θ)` (with positive parameter arity `c.1 + 1 ≥ 1` and cell
formula `c.2 : L.Formula (α ⊕ (Fin (c.1 + 1) × β))`) is a weak distal cell decomposition of
`φ : L.Formula (α ⊕ β)` in `M` if `Ψ ≠ []` and for every finite non-empty `B₀ ⊆ M^β` and every
`a : α → M`, some cell `c ∈ Ψ` and parameter tuple `bBar` in `B₀` cover `a` and keep `φ(-; d)`
constant across `d ∈ B₀`. -/
def IsWeakDistalDecompIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)))) : Prop :=
  Ψ ≠ [] ∧ ∀ (B₀ : Finset (β → M)), B₀.Nonempty → ∀ (a : α → M),
    ∃ c ∈ Ψ, ∃ bBar : Fin (c.1 + 1) → β → M,
      (∀ j, bBar j ∈ B₀) ∧ c.2.Realize (Sum.elim a (fun p ↦ bBar p.1 p.2)) ∧
      ∀ (a' : α → M), ∀ d ∈ B₀, c.2.Realize (Sum.elim a' (fun p ↦ bBar p.1 p.2)) →
        (φ.Realize (Sum.elim a' d) ↔ φ.Realize (Sum.elim a d))

/-- Definitional equality for `Formula.IsWeakDistalDecompIn`. -/
theorem isWeakDistalDecompIn_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)))) :
    φ.IsWeakDistalDecompIn M Ψ = (Ψ ≠ [] ∧ ∀ (B₀ : Finset (β → M)), B₀.Nonempty → ∀ (a : α → M),
      ∃ c ∈ Ψ, ∃ bBar : Fin (c.1 + 1) → β → M,
        (∀ j, bBar j ∈ B₀) ∧ c.2.Realize (Sum.elim a (fun p ↦ bBar p.1 p.2)) ∧
        ∀ (a' : α → M), ∀ d ∈ B₀, c.2.Realize (Sum.elim a' (fun p ↦ bBar p.1 p.2)) →
          (φ.Realize (Sum.elim a' d) ↔ φ.Realize (Sum.elim a d))) := rfl

/-- Unfolding equivalence for `Formula.IsWeakDistalDecompIn`. -/
@[simp, grind =]
theorem isWeakDistalDecompIn_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)))} :
    φ.IsWeakDistalDecompIn M Ψ ↔ Ψ ≠ [] ∧ ∀ (B₀ : Finset (β → M)), B₀.Nonempty → ∀ (a : α → M),
      ∃ c ∈ Ψ, ∃ bBar : Fin (c.1 + 1) → β → M,
        (∀ j, bBar j ∈ B₀) ∧ c.2.Realize (Sum.elim a (fun p ↦ bBar p.1 p.2)) ∧
        ∀ (a' : α → M), ∀ d ∈ B₀, c.2.Realize (Sum.elim a' (fun p ↦ bBar p.1 p.2)) →
          (φ.Realize (Sum.elim a' d) ↔ φ.Realize (Sum.elim a d)) := Iff.rfl

/-- A partitioned formula `φ : L.Formula (α ⊕ β)` admits a weak distal cell decomposition in `M`
if there exists a cell list `Ψ` satisfying `φ.IsWeakDistalDecompIn M Ψ`. -/
def AdmitsWeakDistalDecompIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ Ψ, φ.IsWeakDistalDecompIn M Ψ

/-- Definitional equality for `Formula.AdmitsWeakDistalDecompIn`. -/
theorem admitsWeakDistalDecompIn_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] :
    φ.AdmitsWeakDistalDecompIn M = ∃ Ψ, φ.IsWeakDistalDecompIn M Ψ := rfl

/-- Unfolding equivalence for `Formula.AdmitsWeakDistalDecompIn`. -/
@[simp, grind =]
theorem admitsWeakDistalDecompIn_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] :
    φ.AdmitsWeakDistalDecompIn M ↔ ∃ Ψ, φ.IsWeakDistalDecompIn M Ψ := Iff.rfl

/-- Any concrete weak distal cell decomposition witnesses `AdmitsWeakDistalDecompIn`. -/
theorem IsWeakDistalDecompIn.admitsWeakDistalDecompIn {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)))}
    (hΨ : φ.IsWeakDistalDecompIn M Ψ) : φ.AdmitsWeakDistalDecompIn M := ⟨Ψ, hΨ⟩

/-- Pointwise semantic equivalence in `M` preserves a concrete weak distal cell decomposition. -/
theorem IsWeakDistalDecompIn.congr {φ₁ φ₂ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)))}
    (h : ∀ (a : α → M) (b : β → M), φ₁.Realize (Sum.elim a b) ↔ φ₂.Realize (Sum.elim a b))
    (hΨ : φ₁.IsWeakDistalDecompIn M Ψ) : φ₂.IsWeakDistalDecompIn M Ψ := by
  refine ⟨hΨ.1, fun B₀ hB₀ a ↦ ?_⟩
  obtain ⟨c, hc, bBar, hbBar, ha, hconst⟩ := hΨ.2 B₀ hB₀ a
  exact ⟨c, hc, bBar, hbBar, ha, fun a' d hd ha' ↦
    (h a' d).symm.trans ((hconst a' d hd ha').trans (h a d))⟩

/-- Pointwise semantic equivalence in `M` transfers weak distal cell decomposability. -/
theorem AdmitsWeakDistalDecompIn.congr {φ₁ φ₂ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h : ∀ (a : α → M) (b : β → M), φ₁.Realize (Sum.elim a b) ↔ φ₂.Realize (Sum.elim a b))
    (hφ₁ : φ₁.AdmitsWeakDistalDecompIn M) : φ₂.AdmitsWeakDistalDecompIn M := by
  rcases hφ₁ with ⟨Ψ, hΨ⟩
  exact ⟨Ψ, hΨ.congr h⟩

/-- Pointwise semantic equivalence in `M` yields an equivalence of weak distal cell
decomposability. -/
theorem admitsWeakDistalDecompIn_congr {φ₁ φ₂ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h : ∀ (a : α → M) (b : β → M), φ₁.Realize (Sum.elim a b) ↔ φ₂.Realize (Sum.elim a b)) :
    φ₁.AdmitsWeakDistalDecompIn M ↔ φ₂.AdmitsWeakDistalDecompIn M :=
  ⟨AdmitsWeakDistalDecompIn.congr h, AdmitsWeakDistalDecompIn.congr fun a b ↦ (h a b).symm⟩

/-- The constant formula `⊤ : L.Formula (α ⊕ β)` admits a `1`-cell weak distal cell decomposition
in `M`. -/
theorem admitsWeakDistalDecompIn_top (M : Type w) [L.Structure M] :
    (⊤ : L.Formula (α ⊕ β)).AdmitsWeakDistalDecompIn M :=
  ⟨[⟨0, ⊤⟩], List.cons_ne_nil _ _, fun _ ⟨b₀, hb₀⟩ _ ↦
    ⟨⟨0, ⊤⟩, List.mem_singleton.mpr rfl, fun _ ↦ b₀, fun _ ↦ hb₀, by simp, by simp⟩⟩

/-- The constant formula `⊥ : L.Formula (α ⊕ β)` admits a `1`-cell weak distal cell decomposition
in `M`. -/
theorem admitsWeakDistalDecompIn_bot (M : Type w) [L.Structure M] :
    (⊥ : L.Formula (α ⊕ β)).AdmitsWeakDistalDecompIn M :=
  ⟨[⟨0, ⊤⟩], List.cons_ne_nil _ _, fun _ ⟨b₀, hb₀⟩ _ ↦
    ⟨⟨0, ⊤⟩, List.mem_singleton.mpr rfl, fun _ ↦ b₀, fun _ ↦ hb₀, by simp, by simp⟩⟩

/-- A weak distal cell decomposition `Ψ` of `φ` in `M` is directly a weak distal cell decomposition
of `∼φ` in `M`. -/
theorem IsWeakDistalDecompIn.not {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)))}
    (hΨ : φ.IsWeakDistalDecompIn M Ψ) : IsWeakDistalDecompIn (∼φ : L.Formula (α ⊕ β)) M Ψ := by
  refine ⟨hΨ.1, fun B₀ hB₀ a ↦ ?_⟩
  obtain ⟨c, hc, bBar, hbBar, ha, hconst⟩ := hΨ.2 B₀ hB₀ a
  exact ⟨c, hc, bBar, hbBar, ha, fun a' d hd ha' ↦ by simp [hconst a' d hd ha']⟩

/-- Weak distal cell decomposability in `M` is closed under negation. -/
theorem AdmitsWeakDistalDecompIn.not {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (hφ : φ.AdmitsWeakDistalDecompIn M) :
    AdmitsWeakDistalDecompIn (∼φ : L.Formula (α ⊕ β)) M := by
  rcases hφ with ⟨Ψ, hΨ⟩; exact ⟨Ψ, hΨ.not⟩

private def combineDistalCell (c₁ c₂ : Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β))) :
    Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)) :=
  ⟨c₁.1 + c₂.1 + 1,
    c₁.2.relabel (Sum.map id fun p ↦ (⟨p.1.1, by omega⟩, p.2)) ⊓
    c₂.2.relabel (Sum.map id fun p ↦ (⟨c₁.1 + 1 + p.1.1, by omega⟩, p.2))⟩

/-- Weak distal cell decomposability in `M` is closed under conjunction. -/
theorem AdmitsWeakDistalDecompIn.inf {φ₁ φ₂ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h₁ : φ₁.AdmitsWeakDistalDecompIn M) (h₂ : φ₂.AdmitsWeakDistalDecompIn M) :
    (φ₁ ⊓ φ₂).AdmitsWeakDistalDecompIn M := by
  rcases h₁ with ⟨Ψ₁, hne₁, hΨ₁⟩; rcases h₂ with ⟨Ψ₂, hne₂, hΨ₂⟩
  refine ⟨Ψ₁.flatMap fun c₁ ↦ Ψ₂.map (combineDistalCell c₁), ?_, fun B₀ hB₀ a ↦ ?_⟩
  · cases h₁' : Ψ₁ with
    | nil => exact absurd h₁' hne₁
    | cons _ _ => cases h₂' : Ψ₂ with | nil => exact absurd h₂' hne₂ | cons _ _ => simp
  · obtain ⟨c₁, hc₁, b₁, hb₁, ha₁, hconst₁⟩ := hΨ₁ B₀ hB₀ a
    obtain ⟨c₂, hc₂, b₂, hb₂, ha₂, hconst₂⟩ := hΨ₂ B₀ hB₀ a
    let bBar : Fin ((c₁.1 + c₂.1 + 1) + 1) → β → M := fun k ↦
      if hk : k.1 < c₁.1 + 1 then b₁ ⟨k.1, hk⟩ else b₂ ⟨k.1 - (c₁.1 + 1), by omega⟩
    have hreal : ∀ x : α → M,
        (combineDistalCell c₁ c₂).2.Realize (Sum.elim x (fun p ↦ bBar p.1 p.2)) ↔
          c₁.2.Realize (Sum.elim x (fun p ↦ b₁ p.1 p.2)) ∧
          c₂.2.Realize (Sum.elim x (fun p ↦ b₂ p.1 p.2)) := by
      intro x; simp only [combineDistalCell, realize_inf, realize_relabel]
      refine and_congr (Eq.to_iff (congrArg c₁.2.Realize ?_)) (Eq.to_iff (congrArg c₂.2.Realize ?_))
      · ext (_ | ⟨i, v⟩)
        · rfl
        · dsimp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, bBar]
          split_ifs with hk <;> [rfl; exact absurd i.2 hk]
      · ext (_ | ⟨j, v⟩)
        · rfl
        · dsimp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, bBar]
          split_ifs with hk <;> [omega; exact congrFun (congrArg b₂ (Fin.ext (by dsimp; omega))) v]
    refine ⟨combineDistalCell c₁ c₂,
      List.mem_flatMap.mpr ⟨c₁, hc₁, List.mem_map.mpr ⟨c₂, hc₂, rfl⟩⟩, bBar,
      fun k ↦ by dsimp only [bBar]; split_ifs <;> [exact hb₁ _; exact hb₂ _],
      (hreal a).mpr ⟨ha₁, ha₂⟩, fun a' d hd ha' ↦ ?_⟩
    obtain ⟨ha'₁, ha'₂⟩ := (hreal a').mp ha'
    simp [hconst₁ a' d hd ha'₁, hconst₂ a' d hd ha'₂]

/-- Weak distal cell decomposability in `M` is closed under disjunction. -/
theorem AdmitsWeakDistalDecompIn.sup {φ₁ φ₂ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h₁ : φ₁.AdmitsWeakDistalDecompIn M) (h₂ : φ₂.AdmitsWeakDistalDecompIn M) :
    (φ₁ ⊔ φ₂).AdmitsWeakDistalDecompIn M :=
  (h₁.not.inf h₂.not).not.congr fun a b ↦ by
    simp only [realize_not, realize_inf, realize_sup, not_and_or, not_not]

/-- Weak distal cell decomposability in `M` is closed under material implication. -/
theorem AdmitsWeakDistalDecompIn.imp {φ₁ φ₂ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h₁ : φ₁.AdmitsWeakDistalDecompIn M) (h₂ : φ₂.AdmitsWeakDistalDecompIn M) :
    (φ₁.imp φ₂).AdmitsWeakDistalDecompIn M :=
  (h₁.not.sup h₂).congr fun a b ↦ by
    simp only [realize_sup, realize_not, realize_imp, imp_iff_not_or]

end CellDecomposition

end Formula

/-! ### 2. Chernikov–Starchenko Strong Erdős–Hajnal Theorem -/

section ErdosHajnal

/-- Sample size `t₀ = s · r^(r + 1) · 2^r · (r + 1)^(r + 1) + r + 1` in the Chernikov–Starchenko
strong Erdős–Hajnal theorem for a weak distal cell decomposition of length `s` and maximum cell
parameter arity `r`. -/
def distalSampleSize (s r : ℕ) : ℕ := s * r ^ (r + 1) * 2 ^ r * (r + 1) ^ (r + 1) + r + 1

/-- Definitional equality for `distalSampleSize`. -/
theorem distalSampleSize_def (s r : ℕ) :
    distalSampleSize s r = s * r ^ (r + 1) * 2 ^ r * (r + 1) ^ (r + 1) + r + 1 := rfl

/-- Polynomial density exponent `δ = min ((s · t₀^r)⁻¹, 1 / 4)` in the Chernikov–Starchenko strong
Erdős–Hajnal theorem. -/
noncomputable def distalErdosHajnalDelta (s r : ℕ) : ℝ :=
  min (((s : ℝ) * (distalSampleSize s r : ℝ) ^ r)⁻¹) (1 / 4)

/-- Definitional equality for `distalErdosHajnalDelta`. -/
theorem distalErdosHajnalDelta_def (s r : ℕ) :
    distalErdosHajnalDelta s r = min (((s : ℝ) * (distalSampleSize s r : ℝ) ^ r)⁻¹) (1 / 4) := rfl

/-- Positivity of `distalSampleSize s r`. -/
theorem distalSampleSize_pos (s r : ℕ) : 0 < distalSampleSize s r := by
  rw [distalSampleSize_def]; omega

/-- For `1 ≤ s`, the strong Erdős–Hajnal density constant `distalErdosHajnalDelta s r` is strictly
positive. -/
theorem distalErdosHajnalDelta_pos {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    0 < distalErdosHajnalDelta s r := by
  rw [distalErdosHajnalDelta_def, lt_min_iff]
  have : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have : (0 : ℝ) < distalSampleSize s r := Nat.cast_pos.mpr (distalSampleSize_pos s r)
  exact ⟨by positivity, by norm_num⟩

/-- The strong Erdős–Hajnal density constant satisfies `distalErdosHajnalDelta s r ≤ 1 / 4`. -/
theorem distalErdosHajnalDelta_le_quarter (s r : ℕ) : distalErdosHajnalDelta s r ≤ 1 / 4 :=
  min_le_right _ _

private theorem choose_le_pow (n q : ℕ) : n.choose q ≤ n ^ q := by
  induction q generalizing n with
  | zero => simp
  | succ q ih =>
    cases n with
    | zero => simp
    | succ n =>
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos q)
      have h1 : (n + 1).choose (q + 1) * (q + 1) = (n + 1) * n.choose q := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq n q).symm
      rw [h1, pow_succ']
      exact ((Nat.mul_le_mul_left _ (ih n)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) q))).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))

private theorem pow_le_choose_mul_pow_self (t k : ℕ) (hkt : k ≤ t) :
    t ^ k ≤ t.choose k * k ^ k := by
  have haux : ∀ m : ℕ, m ≤ k → t ^ m * (k.choose m * m.factorial) ≤
      (t.choose m * m.factorial) * k ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmk : m ≤ k := Nat.le_of_succ_le hm
      have hk_s : k.choose (m + 1) * (m + 1).factorial = k.choose m * m.factorial * (k - m) := by
        rw [Nat.factorial_succ, ← mul_assoc, Nat.choose_succ_right_eq]; ring
      have ht_s : t.choose (m + 1) * (m + 1).factorial = t.choose m * m.factorial * (t - m) := by
        rw [Nat.factorial_succ, ← mul_assoc, Nat.choose_succ_right_eq]; ring
      have hineq : t * (k - m) ≤ (t - m) * k := by zify [hmk, hkt, hmk.trans hkt]; nlinarith
      rw [pow_succ t, hk_s, ht_s, pow_succ k]
      calc t ^ m * t * (k.choose m * m.factorial * (k - m))
          = (t ^ m * (k.choose m * m.factorial)) * (t * (k - m)) := by ring
        _ ≤ ((t.choose m * m.factorial) * k ^ m) * ((t - m) * k) := Nat.mul_le_mul (ih hmk) hineq
        _ = t.choose m * m.factorial * (t - m) * (k ^ m * k) := by ring
  have h := haux k le_rfl; simp only [Nat.choose_self, one_mul] at h
  exact Nat.le_of_mul_le_mul_right (h.trans_eq (by ring)) (Nat.factorial_pos k)

private theorem distalSampleSize_exp_lt (s r : ℕ) :
    s * r ^ (r + 1) * (2 * distalSampleSize s r) ^ r < 2 ^ distalSampleSize s r := by
  let t₀ := distalSampleSize s r
  have ht_ge : r + 1 ≤ t₀ := by dsimp only [t₀, distalSampleSize]; omega
  have ht_gt : s * r ^ (r + 1) * 2 ^ r * (r + 1) ^ (r + 1) < t₀ := by
    dsimp only [t₀, distalSampleSize]; omega
  have hchoose : t₀.choose (r + 1) ≤ 2 ^ t₀ := by
    rw [← Nat.sum_range_choose t₀]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht_ge))
  have hpow := (pow_le_choose_mul_pow_self t₀ (r + 1) ht_ge).trans
    (Nat.mul_le_mul_right ((r + 1) ^ (r + 1)) hchoose)
  refine Nat.lt_of_mul_lt_mul_right (a := t₀ * (r + 1) ^ (r + 1)) ?_
  calc s * r ^ (r + 1) * (2 * t₀) ^ r * (t₀ * (r + 1) ^ (r + 1))
      = (s * r ^ (r + 1) * 2 ^ r * (r + 1) ^ (r + 1)) * t₀ ^ (r + 1) := by
          rw [mul_pow, pow_succ]; ring
    _ < t₀ * t₀ ^ (r + 1) := Nat.mul_lt_mul_of_pos_right ht_gt (Nat.pow_pos (by omega))
    _ ≤ 2 ^ t₀ * (t₀ * (r + 1) ^ (r + 1)) := (Nat.mul_le_mul_left t₀ hpow).trans_eq (by ring)

private theorem card_bad_completions_bound {γ : Type*} [DecidableEq γ]
    {B : Finset γ} {t₀ : ℕ} {U G : Finset γ} :
    (Finset.univ.filter fun d : Fin t₀ → B ↦
      U ⊆ Finset.univ.image (fun i ↦ (d i).1) ∧ ∀ i, (d i).1 ∈ G).card ≤
      t₀ ^ U.card * G.card ^ (t₀ - U.card) := by
  let S : Finset (Fin t₀ → B) :=
    Finset.univ.filter fun d ↦ U ⊆ Finset.univ.image (fun i ↦ (d i).1) ∧ ∀ i, (d i).1 ∈ G
  let idxOf : ∀ (d : S) (u : U), Fin t₀ := fun d u ↦
    Classical.choose (Finset.mem_image.mp ((Finset.mem_filter.mp d.2).2.1 u.2))
  have hspec : ∀ (d : S) (u : U), (d.1 (idxOf d u)).1 = u.1 := fun d u ↦
    (Classical.choose_spec (Finset.mem_image.mp ((Finset.mem_filter.mp d.2).2.1 u.2))).2
  have hinj : ∀ d : S, Function.Injective (idxOf d) := fun d _ _ h ↦
    Subtype.ext (by rw [← hspec d _, ← hspec d _, h])
  have hfiber : ∀ f : U → Fin t₀,
      (S.attach.filter fun d ↦ idxOf d = f).card ≤ G.card ^ (t₀ - U.card) := fun f ↦ by
    by_cases hf : Function.Injective f
    · let J : Finset (Fin t₀) := Finset.univ \ Finset.univ.image f
      have hJ : J.card = t₀ - U.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
          Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
      let F := S.attach.filter fun d ↦ idxOf d = f
      let res : F → (J → G) := fun d j ↦ ⟨(d.1.1 j.1).1, (Finset.mem_filter.mp d.1.2).2.2 j.1⟩
      have hle := Fintype.card_le_of_injective res fun d₁ d₂ hres ↦ by
        have hf₁ : idxOf d₁.1 = f := (Finset.mem_filter.mp d₁.2).2
        have hf₂ : idxOf d₂.1 = f := (Finset.mem_filter.mp d₂.2).2
        refine Subtype.ext (Subtype.ext (funext fun j ↦ Subtype.ext ?_))
        by_cases hj : j ∈ Finset.univ.image f
        · rcases Finset.mem_image.mp hj with ⟨u, -, rfl⟩
          have h1 := hspec d₁.1 u; have h2 := hspec d₂.1 u
          rw [hf₁] at h1; rw [hf₂] at h2; rw [h1, h2]
        · exact congrArg (fun g : J → G ↦ (g ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1)
            hres
      have hF : Fintype.card F = F.card := Fintype.card_coe F
      have hJG : Fintype.card (J → G) = G.card ^ (t₀ - U.card) := by simp [hJ]
      rwa [hF, hJG] at hle
    · have hemp : (S.attach.filter fun d ↦ idxOf d = f) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun d _ hdf ↦ hf (hdf ▸ hinj d)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hsum : S.card = ∑ f : U → Fin t₀, (S.attach.filter fun d ↦ idxOf d = f).card := by
    rw [← Finset.card_attach, Finset.card_eq_sum_card_fiberwise
      (f := idxOf) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hsum]; exact (Finset.sum_le_sum fun f _ ↦ hfiber f).trans_eq (by simp [Finset.sum_const])

private theorem card_tuples_with_support_card_le {γ : Type*} [DecidableEq γ]
    (B : Finset γ) (m q r : ℕ) (hmr : m ≤ r) (hq : 1 ≤ q) (hqr : q ≤ r) :
    (Finset.univ.filter fun b : Fin m → B ↦
      (Finset.univ.image (fun j ↦ (b j).1)).card = q).card ≤ B.card ^ q * r ^ r := by
  let supp : (Fin m → B) → Finset γ := fun b ↦ Finset.univ.image (fun j ↦ (b j).1)
  let W : Finset (Fin m → B) := Finset.univ.filter fun b ↦ (supp b).card = q
  have hmem : ∀ b ∈ W, supp b ∈ B.powersetCard q := fun b hb ↦ Finset.mem_powersetCard.mpr
    ⟨fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩; exact (b j).2,
      (Finset.mem_filter.mp hb).2⟩
  have hfiber : ∀ U ∈ B.powersetCard q, (W.filter fun b ↦ supp b = U).card ≤ r ^ r := fun U hU ↦ by
    have hUcard : U.card = q := (Finset.mem_powersetCard.mp hU).2
    let F := W.filter fun b ↦ supp b = U
    let toU : F → (Fin m → U) := fun b j ↦ ⟨(b.1 j).1,
      (Finset.mem_filter.mp b.2).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hle := Fintype.card_le_of_injective toU fun _ _ h ↦
      Subtype.ext (funext fun j ↦ Subtype.ext (congrArg (fun g : Fin m → U ↦ (g j).1) h))
    have hF : Fintype.card F = F.card := Fintype.card_coe F
    have hUfun : Fintype.card (Fin m → U) = q ^ m := by simp [hUcard]
    rw [hF, hUfun] at hle
    exact hle.trans ((Nat.pow_le_pow_left hqr m).trans (Nat.pow_le_pow_right (by omega) hmr))
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  refine (Finset.sum_le_sum hfiber).trans ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  exact Nat.mul_le_mul_right _ (choose_le_pow B.card q)

private theorem le_foldr_max_of_mem_cells {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} :
    ∀ {Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)))} {c},
      c ∈ Ψ → c.1 + 1 ≤ (Ψ.map fun c ↦ c.1 + 1).foldr max 1
  | [], _, hc => by cases hc
  | _ :: _, _, hc => by
    rcases List.mem_cons.mp hc with rfl | htl
    · exact le_max_left _ _
    · exact (le_foldr_max_of_mem_cells htl).trans (le_max_right _ _)

private def cellNonCrossPred {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    (φ : L.Formula (α ⊕ β)) {M : Type w} [L.Structure M]
    (c : Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β))) (bBar : Fin (c.1 + 1) → β → M)
    (d : β → M) : Prop :=
  ¬ ((∃ a : α → M, c.2.Realize (Sum.elim a (fun p ↦ bBar p.1 p.2)) ∧ φ.Realize (Sum.elim a d)) ∧
    (∃ a : α → M, c.2.Realize (Sum.elim a (fun p ↦ bBar p.1 p.2)) ∧ ¬ φ.Realize (Sum.elim a d)))

private theorem exists_good_sample_finset {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β))))
    (B : Finset (β → M)) (hB : B.Nonempty) :
    let s := Ψ.length
    let r := (Ψ.map fun c ↦ c.1 + 1).foldr max 1
    ∃ B₀ : Finset (β → M), B₀ ⊆ B ∧ B₀.Nonempty ∧ B₀.card ≤ distalSampleSize s r ∧
      ∀ c ∈ Ψ, ∀ bBar : Fin (c.1 + 1) → B₀,
        (∀ d ∈ B₀, cellNonCrossPred φ c (fun j ↦ (bBar j).1) d) →
        ∃ G : Finset (β → M), G ⊆ B ∧ B.card ≤ 2 * G.card ∧
          ∀ d ∈ G, cellNonCrossPred φ c (fun j ↦ (bBar j).1) d := by
  classical
  intro s r
  let t₀ := distalSampleSize s r
  have ht_ge : r + 1 ≤ t₀ := by dsimp only [t₀, distalSampleSize]; omega
  let cellAt (i : Fin s) : Σ k : ℕ, L.Formula (α ⊕ (Fin (k + 1) × β)) := Ψ.get (Fin.cast rfl i)
  have hcell_le : ∀ i : Fin s, (cellAt i).1 + 1 ≤ r :=
    fun i ↦ le_foldr_max_of_mem_cells (List.get_mem _ _)
  let nonCross (i : Fin s) (b : Fin ((cellAt i).1 + 1) → B) : Finset (β → M) :=
    B.filter (cellNonCrossPred φ (cellAt i) fun j ↦ (b j).1)
  let isBad (i : Fin s) (b : Fin ((cellAt i).1 + 1) → B) : Prop := 2 * (nonCross i b).card < B.card
  let suppB {m : ℕ} (b : Fin m → B) : Finset (β → M) := Finset.univ.image (fun j ↦ (b j).1)
  let badSamples (i : Fin s) (b : Fin ((cellAt i).1 + 1) → B) : Finset (Fin t₀ → B) :=
    Finset.univ.filter fun d ↦ suppB b ⊆ suppB d ∧ ∀ k, (d k).1 ∈ nonCross i b
  have hbad_bound : ∀ (i : Fin s) (q : Fin r),
      ∀ b ∈ Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦
        (suppB b).card = q.1 + 1 ∧ isBad i b),
        2 ^ t₀ * (badSamples i b).card ≤
          2 ^ (q.1 + 1) * t₀ ^ (q.1 + 1) * B.card ^ (t₀ - (q.1 + 1)) := by
    intro i q b hb
    have hbq : (suppB b).card = q.1 + 1 := (Finset.mem_filter.mp hb).2.1
    have hbbad : 2 * (nonCross i b).card < B.card := (Finset.mem_filter.mp hb).2.2
    have hqt : q.1 + 1 ≤ t₀ := by have := q.2; omega
    have hcard_le : (badSamples i b).card ≤
        t₀ ^ (q.1 + 1) * (nonCross i b).card ^ (t₀ - (q.1 + 1)) := by
      simpa [badSamples, suppB, hbq] using
        card_bad_completions_bound (B := B) (t₀ := t₀) (U := suppB b) (G := nonCross i b)
    have h2pow : 2 ^ t₀ = 2 ^ (q.1 + 1) * 2 ^ (t₀ - (q.1 + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hqt]
    rw [h2pow]; refine (Nat.mul_le_mul_left _ hcard_le).trans ?_
    have hmul : 2 ^ (q.1 + 1) * 2 ^ (t₀ - (q.1 + 1)) *
          (t₀ ^ (q.1 + 1) * (nonCross i b).card ^ (t₀ - (q.1 + 1))) =
        2 ^ (q.1 + 1) * t₀ ^ (q.1 + 1) * (2 * (nonCross i b).card) ^ (t₀ - (q.1 + 1)) := by
      rw [mul_pow]; ring
    rw [hmul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbbad.le _)
  let allBad : Finset (Fin t₀ → B) :=
    Finset.univ.biUnion fun i : Fin s ↦
      (Finset.univ.filter fun b : Fin ((cellAt i).1 + 1) → B ↦ isBad i b).biUnion (badSamples i)
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin t₀ → B)).card := by
    have hBt_pos : 0 < B.card ^ t₀ := Nat.pow_pos (Finset.card_pos.mpr hB)
    have huniv : (Finset.univ : Finset (Fin t₀ → B)).card = B.card ^ t₀ := by simp
    rw [huniv]
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ t₀) ?_
    have hstep1 : allBad.card ≤ ∑ i : Fin s,
        ∑ b ∈ Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦ isBad i b),
          (badSamples i b).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
    have hpart : ∀ i : Fin s,
        ∑ b ∈ Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦ isBad i b),
          (badSamples i b).card =
        ∑ q : Fin r, ∑ b ∈ Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦
            (suppB b).card = q.1 + 1 ∧ isBad i b), (badSamples i b).card := fun i ↦ by
      let Fi := Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦ isBad i b)
      let qOf : (Fin ((cellAt i).1 + 1) → B) → Fin r := fun b ↦
        ⟨(suppB b).card - 1, by
          have : 1 ≤ (suppB b).card :=
            Finset.card_pos.mpr ⟨(b 0).1, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
          have : (suppB b).card ≤ r := (Finset.card_image_le.trans (by simp)).trans (hcell_le i)
          omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to (s := Fi) (t := Finset.univ) (g := qOf)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext b; simp only [Fi, qOf, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      have : 1 ≤ (suppB b).card :=
        Finset.card_pos.mpr ⟨(b 0).1, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      exact ⟨fun ⟨hb1, _⟩ ↦ ⟨by omega, hb1⟩, fun ⟨_, hb1⟩ ↦ ⟨hb1, by omega⟩⟩
    have hmul_le : 2 ^ t₀ * allBad.card ≤ B.card ^ t₀ * (s * r ^ (r + 1) * (2 * t₀) ^ r) := by
      calc 2 ^ t₀ * allBad.card
          ≤ ∑ i : Fin s, ∑ q : Fin r,
              ∑ b ∈ Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦
                (suppB b).card = q.1 + 1 ∧ isBad i b), 2 ^ t₀ * (badSamples i b).card := by
            simpa only [Finset.mul_sum] using Nat.mul_le_mul_left (2 ^ t₀)
              (hstep1.trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ hpart i)))
        _ ≤ ∑ i : Fin s, ∑ q : Fin r,
              ∑ _ ∈ Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦
                (suppB b).card = q.1 + 1 ∧ isBad i b),
                2 ^ (q.1 + 1) * t₀ ^ (q.1 + 1) * B.card ^ (t₀ - (q.1 + 1)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun q _ ↦
              Finset.sum_le_sum fun b hb ↦ hbad_bound i q b hb
        _ ≤ ∑ _ : Fin s, ∑ _ : Fin r, B.card ^ t₀ * (r ^ r * (2 * t₀) ^ r) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
            simp only [Finset.sum_const, smul_eq_mul]
            have hsub : (Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦
                (suppB b).card = q.1 + 1 ∧ isBad i b)).card ≤ B.card ^ (q.1 + 1) * r ^ r :=
              (Finset.card_le_card fun b hb ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩).trans
                (card_tuples_with_support_card_le B ((cellAt i).1 + 1) (q.1 + 1) r
                  (hcell_le i) (Nat.succ_pos _) q.2)
            have hqt : q.1 + 1 ≤ t₀ := by have := q.2; omega
            have hBpow : B.card ^ (q.1 + 1) * B.card ^ (t₀ - (q.1 + 1)) = B.card ^ t₀ := by
              rw [← pow_add, Nat.add_sub_of_le hqt]
            have h2t : (2 * t₀) ^ (q.1 + 1) ≤ (2 * t₀) ^ r := by
              refine Nat.pow_le_pow_right ?_ q.2
              have := distalSampleSize_pos s r; dsimp only [t₀]; omega
            calc (Finset.univ.filter (fun b : Fin ((cellAt i).1 + 1) → B ↦
                  (suppB b).card = q.1 + 1 ∧ isBad i b)).card *
                  (2 ^ (q.1 + 1) * t₀ ^ (q.1 + 1) * B.card ^ (t₀ - (q.1 + 1)))
                ≤ (B.card ^ (q.1 + 1) * r ^ r) *
                    (2 ^ (q.1 + 1) * t₀ ^ (q.1 + 1) * B.card ^ (t₀ - (q.1 + 1))) :=
                  Nat.mul_le_mul_right _ hsub
              _ = B.card ^ t₀ * (r ^ r * (2 * t₀) ^ (q.1 + 1)) := by rw [← hBpow, mul_pow]; ring
              _ ≤ B.card ^ t₀ * (r ^ r * (2 * t₀) ^ r) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2t)
        _ = B.card ^ t₀ * (s * r ^ (r + 1) * (2 * t₀) ^ r) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ]
            ring
    exact (hmul_le.trans_lt
      (Nat.mul_lt_mul_of_pos_left (distalSampleSize_exp_lt s r) hBt_pos)).trans_eq (mul_comm _ _)
  obtain ⟨dStar, hdStar⟩ : (Finset.univ \ allBad).Nonempty := Finset.nonempty_iff_ne_empty.mpr
    fun hemp ↦ (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)).not_gt hallBad_lt
  let B₀ : Finset (β → M) := suppB dStar
  have hB₀_sub : B₀ ⊆ B := fun _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩; exact (dStar j).2
  refine ⟨B₀, hB₀_sub, ⟨(dStar ⟨0, distalSampleSize_pos s r⟩).1,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    Finset.card_image_le.trans (by simp [t₀]), fun c hc bBar hno_cross ↦ ?_⟩
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hc
  let i : Fin s := ⟨idx.1, idx.2⟩
  have hci : cellAt i = c := hidx; cases hci
  let bB : Fin ((cellAt i).1 + 1) → B := fun j ↦ ⟨(bBar j).1, hB₀_sub (bBar j).2⟩
  refine ⟨nonCross i bB, Finset.filter_subset _ B, ?_, fun _ hd ↦ (Finset.mem_filter.mp hd).2⟩
  by_contra! hbad
  refine (Finset.mem_sdiff.mp hdStar).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨bB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩; exact (bBar j).2,
        fun k ↦ Finset.mem_filter.mpr ⟨(dStar k).2,
          hno_cross (dStar k).1 (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩⟩⟩⟩)

/-- **Chernikov–Starchenko Strong Erdős–Hajnal Theorem**: if `φ : L.Formula (α ⊕ β)` admits a weak
distal cell decomposition `Ψ` in `M` of length `s = Ψ.length` and maximum cell parameter arity
`r = max_{c ∈ Ψ} (c.1 + 1)`, then every pair of finite non-empty sets `A ⊆ M^α` and `B ⊆ M^β`
contains non-empty subsets `A' ⊆ A` and `B' ⊆ B` of cardinality at least
`distalErdosHajnalDelta s r` times `|A|` and `|B|` on which `φ` has constant truth value. -/
theorem Formula.IsWeakDistalDecompIn.strong_erdos_hajnal {L : Language.{u, v}}
    {α : Type u₁} {β : Type u₂} {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {Ψ : List (Σ r : ℕ, L.Formula (α ⊕ (Fin (r + 1) × β)))}
    (hΨ : φ.IsWeakDistalDecompIn M Ψ)
    (A : Finset (α → M)) (hA : A.Nonempty) (B : Finset (β → M)) (hB : B.Nonempty) :
    ∃ (A' : Finset (α → M)) (B' : Finset (β → M)),
      A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      distalErdosHajnalDelta Ψ.length ((Ψ.map fun c ↦ c.1 + 1).foldr max 1) *
        (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      distalErdosHajnalDelta Ψ.length ((Ψ.map fun c ↦ c.1 + 1).foldr max 1) *
        (B.card : ℝ) ≤ (B'.card : ℝ) ∧
      ((∀ a ∈ A', ∀ b ∈ B', φ.Realize (Sum.elim a b)) ∨
        (∀ a ∈ A', ∀ b ∈ B', ¬ φ.Realize (Sum.elim a b))) := by
  classical
  set s := Ψ.length
  set r := (Ψ.map fun c ↦ c.1 + 1).foldr max 1
  have hs : 1 ≤ s := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hΨ.1 |>.ne')
  let t₀ := distalSampleSize s r
  obtain ⟨B₀, _, ⟨bDefault, hbDefault⟩, hB₀_card_le, hB₀_good⟩ :=
    exists_good_sample_finset (φ := φ) Ψ B hB
  let ParamIdx := Fin s × (Fin r → B₀)
  have hParam_le : Fintype.card ParamIdx ≤ s * t₀ ^ r := by
    have hcard : Fintype.card ParamIdx = s * B₀.card ^ r := by simp [ParamIdx]
    rw [hcard]; exact Nat.mul_le_mul_left s (Nat.pow_le_pow_left hB₀_card_le r)
  let matchCell (p : ParamIdx) (a : α → M) : Prop :=
    ∃ (c : Σ k : ℕ, L.Formula (α ⊕ (Fin (k + 1) × β))),
      Ψ[p.1.1]? = some c ∧ ∃ hcr : c.1 + 1 ≤ r,
      c.2.Realize (Sum.elim a (fun q ↦ (p.2 ⟨q.1.1, lt_of_lt_of_le q.1.2 hcr⟩).1 q.2)) ∧
      ∀ (a' : α → M), ∀ d ∈ B₀,
        c.2.Realize (Sum.elim a' (fun q ↦ (p.2 ⟨q.1.1, lt_of_lt_of_le q.1.2 hcr⟩).1 q.2)) →
          (φ.Realize (Sum.elim a' d) ↔ φ.Realize (Sum.elim a d))
  have hcover : ∀ a ∈ A, ∃ p : ParamIdx, matchCell p a := fun a _ ↦ by
    obtain ⟨c, hc, bBar, hbBar, ha, hconst⟩ := hΨ.2 B₀ ⟨bDefault, hbDefault⟩ a
    obtain ⟨idx, hlt_idx, hidx⟩ := List.mem_iff_getElem.mp hc
    have hcr : c.1 + 1 ≤ r := le_foldr_max_of_mem_cells hc
    let pad : Fin r → B₀ := fun k ↦
      if hk : k.1 < c.1 + 1 then ⟨bBar ⟨k.1, hk⟩, hbBar ⟨k.1, hk⟩⟩ else ⟨bDefault, hbDefault⟩
    have hpad : ∀ j : Fin (c.1 + 1), (pad ⟨j.1, lt_of_lt_of_le j.2 hcr⟩).1 = bBar j := fun j ↦ by
      dsimp only [pad]; split_ifs with hk
      · rfl
      · exact absurd j.2 hk
    refine ⟨(⟨idx, hlt_idx⟩, pad), c, ?_, hcr, ?_, fun a' d hd ha' ↦ hconst a' d hd ?_⟩
    · rw [List.getElem?_eq_getElem hlt_idx, hidx]
    · refine (Eq.to_iff (congrArg c.2.Realize ?_)).mpr ha
      ext (_ | ⟨j, v⟩) <;> [rfl; exact congrFun (hpad j) v]
    · refine (Eq.to_iff (congrArg c.2.Realize ?_)).mp ha'
      ext (_ | ⟨j, v⟩) <;> [rfl; exact congrFun (hpad j) v]
  let pOf : A → ParamIdx := fun a ↦ Classical.choose (hcover a.1 a.2)
  have hpOf_spec : ∀ a : A, matchCell (pOf a) a.1 := fun a ↦ Classical.choose_spec (hcover a.1 a.2)
  have hpigeon : ∃ p ∈ (Finset.univ : Finset ParamIdx),
      A.card ≤ (Finset.univ : Finset ParamIdx).card *
        (A.attach.filter fun a ↦ pOf a = p).card := by
    by_contra! hlt
    obtain ⟨a₀, ha₀⟩ := hA
    have hsum : A.card = ∑ p : ParamIdx, (A.attach.filter fun a ↦ pOf a = p).card := by
      rw [← Finset.card_attach, Finset.card_eq_sum_card_fiberwise
        (f := pOf) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hlt_sum := Finset.sum_lt_sum_of_nonempty ⟨pOf ⟨a₀, ha₀⟩, Finset.mem_univ _⟩ hlt
    simp only [← Finset.mul_sum, ← hsum, Finset.sum_const, smul_eq_mul] at hlt_sum
    exact lt_irrefl _ hlt_sum
  obtain ⟨pStar, -, hpStar_card⟩ := hpigeon
  let Fp := A.attach.filter fun a ↦ pOf a = pStar
  obtain ⟨aStar, haStar_mem⟩ : Fp.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have h0 : Fp.card = 0 := Finset.card_eq_zero.mpr hemp
    have hA0 : A.card ≤ 0 := by simpa [Fp, h0] using hpStar_card
    exact (Finset.card_pos.mpr hA).ne' (Nat.eq_zero_of_le_zero hA0)
  obtain ⟨cStar, hcStar_get, hcStar_le, _, hcStar_const⟩ : matchCell pStar aStar.1 := by
    have hpEq : pOf aStar = pStar := (Finset.mem_filter.mp haStar_mem).2
    simpa only [hpEq] using hpOf_spec aStar
  let bStar : Fin (cStar.1 + 1) → B₀ := fun j ↦ pStar.2 ⟨j.1, lt_of_lt_of_le j.2 hcStar_le⟩
  let A' : Finset (α → M) := A.filter fun a ↦
    cStar.2.Realize (Sum.elim a (fun q ↦ (bStar q.1).1 q.2))
  have hfiber_le_A' : Fp.card ≤ A'.card := by
    let emb : Fp → A' := fun a ↦ ⟨a.1.1, Finset.mem_filter.mpr ⟨a.1.2, by
      have hpEq : pOf a.1 = pStar := (Finset.mem_filter.mp a.2).2
      obtain ⟨c', hc'_get, _, ha_real, _⟩ : matchCell pStar a.1.1 := by
        simpa only [hpEq] using hpOf_spec a.1
      cases Option.some.inj (hc'_get.symm.trans hcStar_get); exact ha_real⟩⟩
    have h := Fintype.card_le_of_injective emb fun _ _ hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : A' ↦ z.1) hxy))
    rwa [Fintype.card_coe Fp, Fintype.card_coe A'] at h
  have hA'_mul : A.card ≤ (s * t₀ ^ r) * A'.card :=
    (by simpa using hpStar_card : A.card ≤ Fintype.card ParamIdx * Fp.card).trans
      (Nat.mul_le_mul hParam_le hfiber_le_A')
  have hA'_nonempty : A'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    (Finset.card_pos.mpr hA).ne' (by simpa [hemp] using hA'_mul)
  obtain ⟨G, hG_sub, hG_card, hG_nc⟩ :=
    hB₀_good cStar (List.mem_of_getElem? hcStar_get) bStar fun d hd ↦ by
      rintro ⟨⟨a₁, ha₁_cell, ha₁_phi⟩, ⟨a₂, ha₂_cell, ha₂_nphi⟩⟩
      exact ha₂_nphi ((hcStar_const a₂ d hd ha₂_cell).mpr
        ((hcStar_const a₁ d hd ha₁_cell).mp ha₁_phi))
  let Bpos : Finset (β → M) := B.filter fun b ↦ ∀ a ∈ A', φ.Realize (Sum.elim a b)
  let Bneg : Finset (β → M) := B.filter fun b ↦ ∀ a ∈ A', ¬ φ.Realize (Sum.elim a b)
  have hB_sum : B.card ≤ 2 * (Bpos.card + Bneg.card) := by
    refine hG_card.trans ((Nat.mul_le_mul_left 2 (Finset.card_le_card fun d hd ↦ ?_)).trans
      (Nat.mul_le_mul_left 2 (Finset.card_union_le _ _)))
    rw [Finset.mem_union]
    by_cases hex : ∃ a ∈ A', φ.Realize (Sum.elim a d)
    · left; refine Finset.mem_filter.mpr ⟨hG_sub hd, fun a₂ ha₂ ↦ ?_⟩
      by_contra hna₂; rcases hex with ⟨a₁, ha₁, hphi₁⟩
      exact hG_nc d hd ⟨⟨a₁, (Finset.mem_filter.mp ha₁).2, hphi₁⟩,
        ⟨a₂, (Finset.mem_filter.mp ha₂).2, hna₂⟩⟩
    · right; push Not at hex; exact Finset.mem_filter.mpr ⟨hG_sub hd, hex⟩
  have hA'_density : distalErdosHajnalDelta s r * (A.card : ℝ) ≤ (A'.card : ℝ) := by
    have hdenom_pos : (0 : ℝ) < (s : ℝ) * (t₀ : ℝ) ^ r := by
      have : 0 < s := by omega
      have := distalSampleSize_pos s r; positivity
    have hcast : (A.card : ℝ) ≤ ((s : ℝ) * (t₀ : ℝ) ^ r) * (A'.card : ℝ) := by
      exact_mod_cast hA'_mul
    calc distalErdosHajnalDelta s r * (A.card : ℝ)
        ≤ ((s : ℝ) * (t₀ : ℝ) ^ r)⁻¹ * (((s : ℝ) * (t₀ : ℝ) ^ r) * (A'.card : ℝ)) :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hcast (inv_nonneg.mpr hdenom_pos.le))
      _ = (A'.card : ℝ) := inv_mul_cancel_left₀ hdenom_pos.ne' _
  have hB_half : ∀ (C : Finset (β → M)), B.card ≤ 4 * C.card →
      C.Nonempty ∧ distalErdosHajnalDelta s r * (B.card : ℝ) ≤ (C.card : ℝ) := fun C hC ↦ by
    refine ⟨Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ (Finset.card_pos.mpr hB).ne' ?_, ?_⟩
    · have : C.card = 0 := Finset.card_eq_zero.mpr hemp; omega
    · have hcast : (B.card : ℝ) ≤ 4 * (C.card : ℝ) := by exact_mod_cast hC
      have hq := mul_le_mul_of_nonneg_right (distalErdosHajnalDelta_le_quarter s r)
        (Nat.cast_nonneg B.card)
      linarith
  by_cases hcmp : Bneg.card ≤ Bpos.card
  · obtain ⟨hBne, hBdens⟩ := hB_half Bpos (by omega)
    exact ⟨A', Bpos, Finset.filter_subset _ A, Finset.filter_subset _ B, hA'_nonempty, hBne,
      hA'_density, hBdens, Or.inl fun a ha b hb ↦ (Finset.mem_filter.mp hb).2 a ha⟩
  · obtain ⟨hBne, hBdens⟩ := hB_half Bneg (by omega)
    exact ⟨A', Bneg, Finset.filter_subset _ A, Finset.filter_subset _ B, hA'_nonempty, hBne,
      hA'_density, hBdens, Or.inr fun a ha b hb ↦ (Finset.mem_filter.mp hb).2 a ha⟩

/-- Existential corollary of the Chernikov–Starchenko strong Erdős–Hajnal theorem: any formula `φ`
admitting a weak distal cell decomposition in `M` has a uniform polynomial density constant
`δ ∈ (0, 1 / 4]` witnessing homogeneous subsets `A' × B'` inside every pair of finite non-empty sets
`A` and `B`. -/
theorem Formula.AdmitsWeakDistalDecompIn.exists_strong_erdos_hajnal {L : Language.{u, v}}
    {α : Type u₁} {β : Type u₂} {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (hφ : φ.AdmitsWeakDistalDecompIn M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ (A : Finset (α → M)), A.Nonempty → ∀ (B : Finset (β → M)), B.Nonempty →
        ∃ (A' : Finset (α → M)) (B' : Finset (β → M)),
          A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
          δ * (A.card : ℝ) ≤ (A'.card : ℝ) ∧ δ * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
          ((∀ a ∈ A', ∀ b ∈ B', φ.Realize (Sum.elim a b)) ∨
            (∀ a ∈ A', ∀ b ∈ B', ¬ φ.Realize (Sum.elim a b))) := by
  rcases hφ with ⟨Ψ, hΨ⟩
  have hs : 1 ≤ Ψ.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hΨ.1 |>.ne')
  let δ := distalErdosHajnalDelta Ψ.length ((Ψ.map fun c ↦ c.1 + 1).foldr max 1)
  exact Exists.intro δ ⟨distalErdosHajnalDelta_pos hs _, distalErdosHajnalDelta_le_quarter _ _,
    fun A hA B hB ↦ hΨ.strong_erdos_hajnal A hA B hB⟩

end ErdosHajnal

/-! ### 3. Pure-Set Equality Obstruction and Nontrivial Separation Witnesses -/

section Witnesses

/-- Over `Language.empty`, on any infinite structure `M`, the partitioned equality formula
`x = y` in `Language.empty.Formula (Unit ⊕ Unit)` does not admit a weak distal cell decomposition
in `M`. -/
theorem Formula.not_admitsWeakDistalDecompIn_empty_eq_of_infinite (M : Type w)
    [Language.empty.Structure M] [Infinite M] :
    ¬ Formula.AdmitsWeakDistalDecompIn
      ((Term.var (Sum.inl ())).equal (Term.var (Sum.inr ())) :
        Language.empty.Formula (Unit ⊕ Unit)) M := by
  classical
  rintro ⟨Ψ, _, hΨ⟩
  let e := Infinite.natEmbedding M
  let r : ℕ := (Ψ.map fun c ↦ c.1 + 1).foldr max 1
  let S : Finset M := (Finset.range (r + 1)).image fun k ↦ e (k + 1)
  have hS_card : S.card = r + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.succ.inj (e.injective h)),
      Finset.card_range]
  have he0_not_mem : e 0 ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, -, hk⟩
    exact Nat.succ_ne_zero k (e.injective hk)
  let B₀ : Finset (Unit → M) := S.image fun m _ ↦ m
  have hB₀_ne : B₀.Nonempty :=
    ⟨fun _ ↦ e 1, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (by simp))⟩
  obtain ⟨c, hc, bBar, hbBar, ha₀, hconst⟩ := hΨ B₀ hB₀_ne (fun _ ↦ e 0)
  have hc_le : c.1 + 1 ≤ r := le_foldr_max_of_mem_cells hc
  let U : Finset M := Finset.univ.image fun j : Fin (c.1 + 1) ↦ bBar j ()
  have hU_sub : U ⊆ S := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
    rcases Finset.mem_image.mp (hbBar j) with ⟨m, hm, hm_eq⟩
    exact congrFun hm_eq () ▸ hm
  have hU_lt : U.card < S.card := by
    have hle : U.card ≤ c.1 + 1 := Finset.card_image_le.trans (by simp)
    omega
  obtain ⟨d₀, hd₀_S, hd₀_not_U⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_lt
  have hd₀_ne_e0 : d₀ ≠ e 0 := fun h ↦ he0_not_mem (h ▸ hd₀_S)
  have hbBar_ne_e0 : ∀ j : Fin (c.1 + 1), bBar j () ≠ e 0 := fun j hj ↦
    he0_not_mem (hj ▸ hU_sub (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hbBar_ne_d0 : ∀ j : Fin (c.1 + 1), bBar j () ≠ d₀ := fun j hj ↦
    hd₀_not_U (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let σ : M ≃[Language.empty] M :=
    { toEquiv := _root_.Equiv.swap (e 0) d₀
      map_fun' := fun fn ↦ fn.elim
      map_rel' := fun rl ↦ rl.elim }
  have hσ_vec : (σ : M → M) ∘ Sum.elim (fun _ : Unit ↦ e 0)
        (fun p : Fin (c.1 + 1) × Unit ↦ bBar p.1 p.2) =
      Sum.elim (fun _ : Unit ↦ d₀) (fun p : Fin (c.1 + 1) × Unit ↦ bBar p.1 p.2) := by
    ext (⟨⟩ | ⟨j, ⟨⟩⟩)
    · exact _root_.Equiv.swap_apply_left (e 0) d₀
    · exact _root_.Equiv.swap_apply_of_ne_of_ne (hbBar_ne_e0 j) (hbBar_ne_d0 j)
  have hd₀_cell : c.2.Realize (Sum.elim (fun _ : Unit ↦ d₀) (fun p ↦ bBar p.1 p.2)) := by
    rw [← hσ_vec, StrongHomClass.realize_formula]
    exact ha₀
  have hiff := hconst (fun _ ↦ d₀) (fun _ ↦ d₀) (Finset.mem_image_of_mem _ hd₀_S) hd₀_cell
  simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr, true_iff] at hiff
  exact hd₀_ne_e0 hiff.symm

/-- Positive `[Nontrivial]` witness: on `ℤ` equipped with `Language.empty`, the non-constant
formula `x₀ = x₁` in `Language.empty.Formula (Fin 2 ⊕ Unit)` admits a `2`-cell weak distal cell
decomposition. -/
theorem admitsWeakDistalDecompIn_empty_pairEq_int :
    let _ : Language.empty.Structure ℤ := Language.emptyStructure
    Formula.AdmitsWeakDistalDecompIn
      ((Term.var (Sum.inl 0)).equal (Term.var (Sum.inl 1)) :
        Language.empty.Formula (Fin 2 ⊕ Unit)) ℤ := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  let θ : Language.empty.Formula (Fin 2 ⊕ (Fin 1 × Unit)) :=
    (Term.var (Sum.inl 0)).equal (Term.var (Sum.inl 1))
  refine ⟨[⟨0, θ⟩, ⟨0, ∼θ⟩], List.cons_ne_nil _ _, fun _ ⟨b₀, hb₀⟩ a ↦ ?_⟩
  by_cases ha : a 0 = a 1
  · exact ⟨⟨0, θ⟩, by simp, fun _ ↦ b₀, fun _ ↦ hb₀, by simpa [θ] using ha,
      fun a' _ _ ha' ↦ by simp [ha, show a' 0 = a' 1 by simpa [θ] using ha']⟩
  · exact ⟨⟨0, ∼θ⟩, by simp, fun _ ↦ b₀, fun _ ↦ hb₀, by simpa [θ] using ha,
      fun a' _ _ ha' ↦ by simp [ha, show a' 0 ≠ a' 1 by simpa [θ] using ha']⟩

/-- Negative `[Nontrivial]` witness: on `ℤ` equipped with `Language.empty`, the partitioned
equality formula `x = y` does not admit a weak distal cell decomposition. -/
theorem not_admitsWeakDistalDecompIn_empty_eq_int :
    let _ : Language.empty.Structure ℤ := Language.emptyStructure
    ¬ Formula.AdmitsWeakDistalDecompIn
      ((Term.var (Sum.inl ())).equal (Term.var (Sum.inr ())) :
        Language.empty.Formula (Unit ⊕ Unit)) ℤ := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  exact Formula.not_admitsWeakDistalDecompIn_empty_eq_of_infinite ℤ

/-- Existential non-vacuity witness for `Formula.AdmitsWeakDistalDecompIn` on a nontrivial carrier
(`ℤ`) with a non-constant formula (`x₀ = x₁`). -/
theorem exists_nontrivial_admitsWeakDistalDecompIn :
    ∃ (L : Language.{0, 0}) (_ : L.Structure ℤ) (φ : L.Formula (Fin 2 ⊕ Unit)),
      Nontrivial ℤ ∧ (∃ (a : Fin 2 → ℤ) (b : Unit → ℤ), φ.Realize (Sum.elim a b)) ∧
      (∃ (a : Fin 2 → ℤ) (b : Unit → ℤ), ¬ φ.Realize (Sum.elim a b)) ∧
      φ.AdmitsWeakDistalDecompIn ℤ := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  let φ : Language.empty.Formula (Fin 2 ⊕ Unit) :=
    (Term.var (Sum.inl 0)).equal (Term.var (Sum.inl 1))
  exact ⟨Language.empty, Language.emptyStructure, φ, inferInstance,
    ⟨![0, 0], fun _ ↦ 0, by simp [φ]⟩,
    ⟨![0, 1], fun _ ↦ 0, by simp [φ]⟩,
    admitsWeakDistalDecompIn_empty_pairEq_int⟩

/-- Existential non-tautology witness for `Formula.AdmitsWeakDistalDecompIn` on a nontrivial
carrier (`ℤ`) with the partitioned equality formula `x = y` over `Language.empty`. -/
theorem exists_nontrivial_not_admitsWeakDistalDecompIn :
    ∃ (L : Language.{0, 0}) (_ : L.Structure ℤ) (φ : L.Formula (Unit ⊕ Unit)),
      Nontrivial ℤ ∧ ¬ φ.AdmitsWeakDistalDecompIn ℤ :=
  ⟨Language.empty, Language.emptyStructure,
    (Term.var (Sum.inl ())).equal (Term.var (Sum.inr ())),
    inferInstance, not_admitsWeakDistalDecompIn_empty_eq_int⟩

end Witnesses

end FirstOrder.Language
