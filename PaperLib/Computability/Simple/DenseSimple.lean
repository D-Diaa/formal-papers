module

public import PaperLib.Computability.Simple.Hypersimple
public import PaperLib.Computability.TuringDegree.SingleOracle.Enumeration
public import Mathlib.Order.Filter.AtTopBot.Basic

import PaperLib.Computability.TuringDegree.Basic

/-!
# Principal-Function Oracle Computability and Dense Simple Sets

This module characterizes the oracle computability of principal functions of infinite sets of
natural numbers and develops the theory of dense simple and $A$-dense simple sets, proved under
standard Lean axioms:

1. **Oracle computability of principal functions**:
   For any infinite set `X : Set ℕ`, its strictly increasing principal function `Nat.nth (· ∈ X)`
   is computable in `{O}` if and only if `X.oracle ≤ᵀ O` (`Set.Infinite.computableIn_nth`,
   `Set.Infinite.turingReducible_nth`, `Set.Infinite.turingEquivalent_nth`,
   `Set.Infinite.computableIn_nth_iff_turingReducible`).
2. **Dense simple sets and relativized $A$-dense simple sets**:
   Defines `Set.IsDenseSimpleIn` and `Set.IsDenseSimple`, establishes empty-oracle and eventual
   strict-domination characterizations (`Set.isDenseSimpleIn_empty_iff`,
   `Set.isDenseSimpleIn_iff_eventually_lt`, `Set.isDenseSimple_iff_eventually_lt`), proves
   invariance under Turing equivalence of the oracle (`Set.isDenseSimpleIn_congr_oracle`,
   `Set.isDenseSimpleIn_iff_isDenseSimple_of_computablePred`), shows that neither `∅` nor
   `Set.univ` is $A$-dense simple, proves that every dense simple set is hypersimple (hence simple
   and noncomputable), and refutes dense simplicity of Post's simple set
   (`Set.IsDenseSimple.hypersimple`, `Set.not_isDenseSimple_postSimpleSet`).

## Main declarations

- `Set.Infinite.computableIn_nth`, `Set.Infinite.turingReducible_nth`,
  `Set.Infinite.turingEquivalent_nth`, `Set.Infinite.computableIn_nth_iff_turingReducible`.
- `Set.IsDenseSimpleIn`, `Set.isDenseSimpleIn_def`, `Set.isDenseSimpleIn_iff`,
  `Set.IsDenseSimpleIn.rePredIn`, `Set.IsDenseSimpleIn.infinite_compl`,
  `Set.IsDenseSimpleIn.eventually_le_nth_compl`.
- `Set.IsDenseSimple`, `Set.isDenseSimple_def`, `Set.isDenseSimple_iff`,
  `Set.IsDenseSimple.rePred`, `Set.IsDenseSimple.infinite_compl`,
  `Set.IsDenseSimple.eventually_le_nth_compl`.
- `Set.isDenseSimpleIn_empty_iff`, `Set.isDenseSimpleIn_iff_eventually_lt`,
  `Set.isDenseSimple_iff_eventually_lt`, `Set.IsDenseSimpleIn.congr_oracle`,
  `Set.isDenseSimpleIn_congr_oracle`, `Set.isDenseSimpleIn_iff_isDenseSimple_of_computablePred`.
- `Set.IsDenseSimple.hypersimple`, `Set.IsDenseSimple.simple`,
  `Set.IsDenseSimple.not_computablePred`, `Set.not_isDenseSimpleIn_empty`,
  `Set.not_isDenseSimpleIn_univ`, `Set.not_isDenseSimple_empty`, `Set.not_isDenseSimple_univ`,
  `Set.not_isDenseSimple_postSimpleSet`.
-/

public section

open scoped Computability
open Encodable Denumerable Filter Function PaperLib.Computability

/-! ### Internal Oracle-Computability Combinators -/

section OracleHelpers

private lemma computableIn_find_bool {G : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {b : α × ℕ → Bool} (hb : ComputableIn G b) (hex : ∀ a, ∃ n, b (a, n) = true) :
    ComputableIn G (fun a ↦ Nat.find (hex a)) := by
  classical
  have hnot : ComputableIn G (fun p : α × ℕ ↦ !b p) := Primrec.not.computableIn.comp hb
  refine (Nat.RecursiveIn.rfind hnot).of_eq fun m ↦ ?_
  cases e : decode (α := α) m with
  | none => simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
  | some a =>
    simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
      Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some, encode_nat]
    have hrfind : (Nat.rfind fun n ↦ Part.some (decide (encode (!b (a, n)) = 0))) =
        Nat.rfind fun n ↦ Part.some (b (a, n)) := by
      congr 1; funext n; cases b (a, n) <;> rfl
    rw [hrfind, Part.eq_some_iff]
    exact Nat.mem_rfind.2 ⟨by simp [Nat.find_spec (hex a)],
      fun hn ↦ by simp [Bool.eq_false_iff.2 (Nat.find_min (hex a) hn)]⟩

private lemma computableIn_find {G : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {p : α × ℕ → Prop} [∀ q, Decidable (p q)] (hp : ComputablePredIn G p)
    (hex : ∀ a, ∃ n, p (a, n)) : ComputableIn G (fun a ↦ Nat.find (hex a)) := by
  obtain ⟨b, hb, hbp⟩ := computablePredIn_iff.mp hp
  have hex' : ∀ a, ∃ n, b (a, n) = true := fun a ↦
    let ⟨n, hn⟩ := hex a; ⟨n, (hbp (a, n)).mp hn⟩
  refine (computableIn_find_bool hb hex').of_eq fun a ↦ congrArg Part.some ?_
  exact Nat.find_congr' (fun {n} ↦ (hbp (a, n)).symm)

private lemma rePredIn_mono_oracle {α : Type*} [Primcodable α] {O₁ O₂ : ℕ →. ℕ} {p : α → Prop}
    (hO : O₁ ≤ᵀ O₂) (hp : REPredIn {O₁} p) : REPredIn {O₂} p :=
  rePredIn_iff.mpr <| (rePredIn_iff.mp hp).subst fun g hg ↦ by
    rw [Set.mem_singleton_iff.mp hg]; exact hO

private lemma rePredIn_empty_oracle_iff {α : Type*} [Primcodable α] {p : α → Prop} :
    REPredIn {(∅ : Set ℕ).oracle} p ↔ REPred p := by
  refine ⟨fun hp ↦ ?_, PaperLib.Computability.REPred.rePredIn⟩
  have h := rePredIn_iff.mp hp; rw [Set.oracle_empty] at h; exact h.partrec_of_const

private lemma computableIn_empty_oracle_iff {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} : ComputableIn {(∅ : Set ℕ).oracle} f ↔ Computable f := by
  refine ⟨fun hf ↦ ?_, Computable.computableIn⟩
  rw [ComputableIn, Set.oracle_empty] at hf; exact hf.partrec_of_const

private lemma computablePredIn_mem_range_of_strictMono {G : Set (ℕ →. ℕ)} {f : ℕ → ℕ}
    (hf : StrictMono f) (hf_comp : ComputableIn G f) :
    ComputablePredIn G (· ∈ Set.range f) := by
  have hex : ∀ x : ℕ, ∃ k : ℕ, decide (x ≤ f k) = true :=
    fun x ↦ ⟨x, decide_eq_true (hf.id_le x)⟩
  have htest : ComputableIn G (fun p : ℕ × ℕ ↦ decide (p.1 ≤ f p.2)) :=
    Primrec.nat_le.decide.computableIn.comp
      (ComputableIn.fst.pair (hf_comp.comp ComputableIn.snd))
  let k₀ : ℕ → ℕ := fun x ↦ Nat.find (hex x)
  have hk₀ : ComputableIn G k₀ := computableIn_find_bool htest hex
  have hcheck : ComputableIn G (fun x : ℕ ↦ decide (f (k₀ x) = x)) :=
    Primrec.eq.decide.computableIn.comp ((hf_comp.comp hk₀).pair ComputableIn.id)
  refine computablePredIn_iff.mpr ⟨fun x ↦ decide (f (k₀ x) = x), hcheck, fun x ↦ ?_⟩
  simp only [decide_eq_true_eq, Set.mem_range]
  refine ⟨?_, fun hx ↦ ⟨k₀ x, hx⟩⟩
  rintro ⟨m, rfl⟩
  have hmk : m ≤ k₀ (f m) := hf.le_iff_le.mp (of_decide_eq_true (Nat.find_spec (hex (f m))))
  have hkm : k₀ (f m) ≤ m := Nat.find_min' (hex (f m)) (decide_eq_true le_rfl)
  exact congrArg f (le_antisymm hkm hmk)

end OracleHelpers

/-! ### Oracle Computability of Principal Functions -/

namespace Set

/-- If an infinite set `X : Set ℕ` is Turing reducible to an oracle `O`, then its principal
function `Nat.nth (· ∈ X)` is computable in `{O}`. -/
theorem Infinite.computableIn_nth {X : Set ℕ} {O : ℕ →. ℕ} (hX : X.Infinite)
    (hXO : X.oracle ≤ᵀ O) : ComputableIn {O} (Nat.nth (· ∈ X)) := by
  classical
  have hX' : (Set.ofPred (· ∈ X)).Infinite := hX
  have hc : ComputablePredIn {O} (· ∈ X) :=
    computablePredIn_singleton_iff_turingReducible_oracle.mpr hXO
  have hEx0 : ∃ m, m ∈ X := hX.nonempty
  have hExStep : ∀ b : ℕ, ∃ m, b < m ∧ m ∈ X := fun b ↦
    let ⟨m, hmX, hbm⟩ := hX.exists_gt b; ⟨m, hbm, hmX⟩
  have hStepPred : ComputablePredIn {O} (fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ p.2 ∈ X) :=
    (PaperLib.Computability.ComputablePred.computablePredIn Primrec.nat_lt.computablePred).and
      (hc.preimage ComputableIn.snd)
  let step : ℕ → ℕ := fun b ↦ Nat.find (hExStep b)
  have hStepComp : ComputableIn {O} step := computableIn_find hStepPred hExStep
  let g : ℕ → ℕ :=
    fun n ↦ Nat.rec (motive := fun _ ↦ ℕ) (Nat.find hEx0) (fun _ ih ↦ step ih) n
  have hgComp : ComputableIn {O} g :=
    ComputableIn.nat_rec (h := fun _ p ↦ step p.2) ComputableIn.id
      (ComputableIn.const (Nat.find hEx0))
      (hStepComp.comp (ComputableIn.snd.comp ComputableIn.snd))
  refine RecursiveIn.of_eq hgComp fun n ↦ congrArg Part.some ?_
  induction n with
  | zero => simpa [g] using (Nat.nth_zero_of_exists (p := (· ∈ X)) hEx0).symm
  | succ n ih =>
    have hspec := Nat.find_spec (hExStep (g n))
    change step (g n) = Nat.nth (· ∈ X) (n + 1)
    apply le_antisymm
    · refine not_lt.1 fun hlt ↦ Nat.find_min (hExStep (g n)) hlt ?_
      exact ⟨ih ▸ (Nat.nth_lt_nth hX').2 (Nat.lt_succ_self n),
        Nat.nth_mem_of_infinite hX' (n + 1)⟩
    · rw [Nat.nth_add_one_le_iff hX' hspec.2, ← ih]; exact hspec.1

/-- Every infinite set `X : Set ℕ` is Turing reducible to its principal function
`Nat.nth (· ∈ X)`. -/
theorem Infinite.turingReducible_nth {X : Set ℕ} (hX : X.Infinite) :
    X.oracle ≤ᵀ (Nat.nth (· ∈ X) : ℕ →. ℕ) := by
  have hX' : (Set.ofPred (· ∈ X)).Infinite := hX
  have hpComp : ComputableIn {(Nat.nth (· ∈ X) : ℕ →. ℕ)} (Nat.nth (· ∈ X)) :=
    RecursiveIn.oracle (Nat.nth (· ∈ X) : ℕ →. ℕ) rfl
  have hcRange := computablePredIn_mem_range_of_strictMono (Nat.nth_strictMono hX') hpComp
  refine computablePredIn_singleton_iff_turingReducible_oracle.mp (hcRange.of_eq fun x ↦ ?_)
  rw [Nat.range_nth_of_infinite hX', Set.mem_ofPred_eq]

/-- For an infinite set `X : Set ℕ`, its principal function `Nat.nth (· ∈ X)` is Turing
equivalent to `X.oracle`. -/
theorem Infinite.turingEquivalent_nth {X : Set ℕ} (hX : X.Infinite) :
    (Nat.nth (· ∈ X) : ℕ →. ℕ) ≡ᵀ X.oracle :=
  ⟨hX.computableIn_nth .rfl, hX.turingReducible_nth⟩

/-- For an infinite set `X : Set ℕ`, the principal function `Nat.nth (· ∈ X)` is computable in an
oracle `O` if and only if `X.oracle ≤ᵀ O`. -/
theorem Infinite.computableIn_nth_iff_turingReducible {X : Set ℕ} {O : ℕ →. ℕ}
    (hX : X.Infinite) :
    ComputableIn {O} (Nat.nth (· ∈ X)) ↔ X.oracle ≤ᵀ O :=
  ⟨fun h ↦ hX.turingReducible_nth.trans h, hX.computableIn_nth⟩

/-! ### Dense Simple Sets and Relativized $A$-Dense Simplicity -/

/-- A set `M : Set ℕ` is **$A$-dense simple** (`M.IsDenseSimpleIn A`) if `M` is $A$-c.e., `Mᶜ` is
infinite, and `Nat.nth (· ∈ Mᶜ)` eventually dominates every total $A$-computable function. -/
def IsDenseSimpleIn (M A : Set ℕ) : Prop :=
  REPredIn {A.oracle} (· ∈ M) ∧ Mᶜ.Infinite ∧
    ∀ f : ℕ → ℕ, ComputableIn {A.oracle} f → f ≤ᶠ[Filter.atTop] Nat.nth (· ∈ Mᶜ)

/-- Definitional unfolding of `Set.IsDenseSimpleIn`. -/
theorem isDenseSimpleIn_def (M A : Set ℕ) :
    M.IsDenseSimpleIn A = (REPredIn {A.oracle} (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ f : ℕ → ℕ, ComputableIn {A.oracle} f → f ≤ᶠ[Filter.atTop] Nat.nth (· ∈ Mᶜ)) := by rfl

/-- Equivalence characterization of `Set.IsDenseSimpleIn`. -/
@[grind =] theorem isDenseSimpleIn_iff {M A : Set ℕ} :
    M.IsDenseSimpleIn A ↔ REPredIn {A.oracle} (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ f : ℕ → ℕ, ComputableIn {A.oracle} f → f ≤ᶠ[Filter.atTop] Nat.nth (· ∈ Mᶜ) := Iff.rfl

/-- An $A$-dense simple set is $A$-c.e. -/
theorem IsDenseSimpleIn.rePredIn {M A : Set ℕ} (h : M.IsDenseSimpleIn A) :
    REPredIn {A.oracle} (· ∈ M) := h.1

/-- An $A$-dense simple set has infinite complement. -/
theorem IsDenseSimpleIn.infinite_compl {M A : Set ℕ} (h : M.IsDenseSimpleIn A) : Mᶜ.Infinite :=
  h.2.1

/-- For an $A$-dense simple set `M`, `Nat.nth (· ∈ Mᶜ)` eventually dominates every total
$A$-computable function `f : ℕ → ℕ`. -/
theorem IsDenseSimpleIn.eventually_le_nth_compl {M A : Set ℕ} (h : M.IsDenseSimpleIn A)
    {f : ℕ → ℕ} (hf : ComputableIn {A.oracle} f) :
    f ≤ᶠ[Filter.atTop] Nat.nth (· ∈ Mᶜ) := h.2.2 f hf

/-- A set `M : Set ℕ` is **dense simple** (`M.IsDenseSimple`) if `M` is c.e., `Mᶜ` is infinite,
and `Nat.nth (· ∈ Mᶜ)` eventually dominates every total computable function `f : ℕ → ℕ`. -/
def IsDenseSimple (M : Set ℕ) : Prop :=
  REPred (· ∈ M) ∧ Mᶜ.Infinite ∧
    ∀ f : ℕ → ℕ, Computable f → f ≤ᶠ[Filter.atTop] Nat.nth (· ∈ Mᶜ)

/-- Definitional unfolding of `Set.IsDenseSimple`. -/
theorem isDenseSimple_def (M : Set ℕ) :
    M.IsDenseSimple = (REPred (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ f : ℕ → ℕ, Computable f → f ≤ᶠ[Filter.atTop] Nat.nth (· ∈ Mᶜ)) := by rfl

/-- Equivalence characterization of `Set.IsDenseSimple`. -/
@[simp, grind =] theorem isDenseSimple_iff {M : Set ℕ} :
    M.IsDenseSimple ↔ REPred (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ f : ℕ → ℕ, Computable f → f ≤ᶠ[Filter.atTop] Nat.nth (· ∈ Mᶜ) := Iff.rfl

/-- Every dense simple set is computably enumerable. -/
theorem IsDenseSimple.rePred {M : Set ℕ} (h : M.IsDenseSimple) : REPred (· ∈ M) := h.1

/-- Every dense simple set has infinite complement. -/
theorem IsDenseSimple.infinite_compl {M : Set ℕ} (h : M.IsDenseSimple) : Mᶜ.Infinite := h.2.1

/-- For a dense simple set `M`, `Nat.nth (· ∈ Mᶜ)` eventually dominates every total computable
function `f : ℕ → ℕ`. -/
theorem IsDenseSimple.eventually_le_nth_compl {M : Set ℕ} (h : M.IsDenseSimple)
    {f : ℕ → ℕ} (hf : Computable f) : f ≤ᶠ[Filter.atTop] Nat.nth (· ∈ Mᶜ) := h.2.2 f hf

/-- Dense simplicity relative to `∅` coincides with unrelativized dense simplicity. -/
@[simp, grind =] theorem isDenseSimpleIn_empty_iff {M : Set ℕ} :
    M.IsDenseSimpleIn ∅ ↔ M.IsDenseSimple := by
  rw [isDenseSimpleIn_iff, isDenseSimple_iff]
  refine and_congr rePredIn_empty_oracle_iff (and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_)
  rw [computableIn_empty_oracle_iff]

/-- Strict-inequality characterization of `Set.IsDenseSimpleIn`. -/
theorem isDenseSimpleIn_iff_eventually_lt {M A : Set ℕ} :
    M.IsDenseSimpleIn A ↔ REPredIn {A.oracle} (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ f : ℕ → ℕ, ComputableIn {A.oracle} f →
        ∀ᶠ n in Filter.atTop, f n < Nat.nth (· ∈ Mᶜ) n := by
  rw [isDenseSimpleIn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hle f hf ↦ ?_, fun hlt f hf ↦ ?_⟩
  · exact (hle _ (Primrec.succ.computableIn.comp hf)).mono fun _ hn ↦ Nat.lt_of_succ_le hn
  · exact (hlt f hf).mono fun _ hn ↦ hn.le

/-- Strict-inequality characterization of `Set.IsDenseSimple`. -/
theorem isDenseSimple_iff_eventually_lt {M : Set ℕ} :
    M.IsDenseSimple ↔ REPred (· ∈ M) ∧ Mᶜ.Infinite ∧
      ∀ f : ℕ → ℕ, Computable f → ∀ᶠ n in Filter.atTop, f n < Nat.nth (· ∈ Mᶜ) n := by
  rw [← isDenseSimpleIn_empty_iff, isDenseSimpleIn_iff_eventually_lt]
  refine and_congr rePredIn_empty_oracle_iff (and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_)
  rw [computableIn_empty_oracle_iff]

/-- Turing-equivalent oracles define the same $A$-dense simple sets (forward direction). -/
theorem IsDenseSimpleIn.congr_oracle {M A₁ A₂ : Set ℕ} (hM : M.IsDenseSimpleIn A₁)
    (hA : A₁.oracle ≡ᵀ A₂.oracle) : M.IsDenseSimpleIn A₂ :=
  ⟨rePredIn_mono_oracle hA.1 hM.rePredIn, hM.infinite_compl,
    fun _ hf ↦ hM.eventually_le_nth_compl (hf.mono_oracle hA.2)⟩

/-- Equivalence of `Set.IsDenseSimpleIn` under Turing equivalence of the oracle. -/
theorem isDenseSimpleIn_congr_oracle {M A₁ A₂ : Set ℕ} (hA : A₁.oracle ≡ᵀ A₂.oracle) :
    M.IsDenseSimpleIn A₁ ↔ M.IsDenseSimpleIn A₂ :=
  ⟨fun h ↦ h.congr_oracle hA, fun h ↦ h.congr_oracle hA.symm⟩

/-- Relative to any computable set `A`, $A$-dense simplicity coincides with dense simplicity. -/
theorem isDenseSimpleIn_iff_isDenseSimple_of_computablePred {M A : Set ℕ}
    (hA : ComputablePred (· ∈ A)) : M.IsDenseSimpleIn A ↔ M.IsDenseSimple :=
  (isDenseSimpleIn_congr_oracle ⟨(A.turingReducible_empty_iff).mpr hA,
    Set.empty_turingReducible A.oracle⟩).trans isDenseSimpleIn_empty_iff

/-- Every dense simple set of natural numbers is hypersimple. -/
theorem IsDenseSimple.hypersimple {M : Set ℕ} (hM : M.IsDenseSimple) : M.Hypersimple := by
  refine hypersimple_iff.mpr ⟨hM.rePred, hyperimmune_iff.mpr ⟨hM.infinite_compl, fun f hf ↦ ?_⟩⟩
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    ((isDenseSimple_iff_eventually_lt.mp hM).2.2 f hf)
  exact ⟨n₀, hn₀ n₀ le_rfl⟩

/-- Every dense simple set of natural numbers is simple. -/
theorem IsDenseSimple.simple {M : Set ℕ} (hM : M.IsDenseSimple) : M.Simple :=
  hM.hypersimple.simple

/-- No dense simple set of natural numbers is computable. -/
theorem IsDenseSimple.not_computablePred {M : Set ℕ} (hM : M.IsDenseSimple) :
    ¬ ComputablePred (· ∈ M) := hM.simple.not_computablePred

/-- The empty set `∅` is not $A$-dense simple for any oracle `A`. -/
theorem not_isDenseSimpleIn_empty (A : Set ℕ) : ¬ (∅ : Set ℕ).IsDenseSimpleIn A := by
  intro h
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    ((isDenseSimpleIn_iff_eventually_lt.mp h).2.2 id ComputableIn.id)
  have hlt : n₀ < Nat.nth (· ∈ (∅ : Set ℕ)ᶜ) n₀ := hn₀ n₀ le_rfl
  have hle : Nat.nth (· ∈ (∅ : Set ℕ)ᶜ) n₀ ≤ n₀ := by
    rw [h.infinite_compl.nth_le_iff_lt_ncard_inter_Iic]
    have heq : (∅ : Set ℕ)ᶜ ∩ Set.Iic n₀ = (Finset.range (n₀ + 1) : Set ℕ) := by
      ext x; simp
    rw [heq, Set.ncard_coe_finset, Finset.card_range]
    exact Nat.lt_succ_self n₀
  exact lt_irrefl n₀ (hlt.trans_le hle)

/-- The universal set `Set.univ` is not $A$-dense simple for any oracle `A`. -/
theorem not_isDenseSimpleIn_univ (A : Set ℕ) : ¬ (Set.univ : Set ℕ).IsDenseSimpleIn A :=
  fun h ↦ h.infinite_compl (by simp)

/-- The empty set `∅` is not dense simple. -/
theorem not_isDenseSimple_empty : ¬ (∅ : Set ℕ).IsDenseSimple :=
  isDenseSimpleIn_empty_iff.not.mp (not_isDenseSimpleIn_empty ∅)

/-- The universal set `Set.univ` is not dense simple. -/
theorem not_isDenseSimple_univ : ¬ (Set.univ : Set ℕ).IsDenseSimple :=
  isDenseSimpleIn_empty_iff.not.mp (not_isDenseSimpleIn_univ ∅)

/-- Post's simple set `TauCeti.postSimpleSet` is not dense simple. -/
theorem not_isDenseSimple_postSimpleSet : ¬ TauCeti.postSimpleSet.IsDenseSimple :=
  fun h ↦ TauCeti.not_hypersimple_postSimpleSet h.hypersimple

end Set
