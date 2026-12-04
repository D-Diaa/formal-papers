module

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Prefix.Basic
public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Fin
public import PaperLib.Computability.Circuit.UnionDAG
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Offline Semigroup Range-Query Circuit Lower Bound

This module proves elementary cardinality lower bounds and prefix/boundary sharpness theorems for
`Cslib.Circuits.Prefix.prefixSignature` circuits under `finsetUnionInterp`, together with a
complete unconditional proof under standard Lean axioms of the Chazelle–Rosenberg
$\Omega(n \alpha(n))$ lower bound for offline range-query circuits over `(Finset (Fin n), ∪)`.

## Main results

* `PaperLib.Computability.Circuit.card_nonSingleton_outputs_le_binaryComplexity`: every circuit
  produces at most `binaryComplexity c` distinct output subsets of cardinality at least `2`.
* `PaperLib.Computability.Circuit.exists_linear_range_circuit_lower_bound`: unconditional
  `n - 1 ≤ binaryComplexity c` lower bound for `n ≥ 2`.
* `PaperLib.Computability.Circuit.exists_linear_prefix_union_circuit`: sharpness theorem showing
  that all `n` prefix intervals `[0, i]` are computed with `binaryComplexity c = n - 1`.
* `PaperLib.Computability.Circuit.exists_zero_complexity_range_circuit_one`: boundary sharpness
  showing that for `n = 1` every range query is computed with `binaryComplexity c = 0`.
* `PaperLib.Computability.Circuit.chazelle_rosenberg_range_circuit_lower_bound`: unconditional
  Chazelle–Rosenberg (1991) $\Omega(n \alpha(n))$ lower bound (`C = 64`, `N₀ = 2`) for `n` offline
  range queries over `(Finset (Fin n), ∪)`.
* `PaperLib.Computability.Circuit.chazelle_rosenberg_range_circuit_size_lower_bound`:
  circuit-size corollary (`binaryComplexity c ≤ c.size`).

## References

* Bernard Chazelle and Burton Rosenberg, *The complexity of computing partial sums off-line*,
  Internat. J. Comput. Geom. Appl. **1** (1991), no. 1, 33–45,
  `doi:10.1142/S0218195991000049`.
-/

public section

namespace PaperLib.Computability.Circuit

open Cslib.Circuits
open Cslib.Circuits.Prefix

section StandardAxiomsFoundations

private theorem binaryComplexity_le_size {n m : ℕ} (c : Circuit prefixSignature n m) :
    binaryComplexity c ≤ c.size := by
  have h : ∀ {g : ℕ} (p : Program prefixSignature n g),
      p.cost (fun | .mul => 1 | .id => 0) ≤ g := by
    intro g p
    induction p with
    | empty => simp [Program.cost]
    | gate q line ih =>
      rw [Program.cost_gate]
      cases line.op
      · exact Nat.add_le_add_right ih 1
      · exact ih.trans (Nat.le_succ _)
  exact h c.program

/-- Every circuit over `(Finset (Fin n), ∪)` produces at most `binaryComplexity c` distinct output
subsets of cardinality at least `2`. -/
theorem card_nonSingleton_outputs_le_binaryComplexity {n m : ℕ}
    (c : Circuit prefixSignature n m) :
    ((Finset.univ.image fun i : Fin m ↦
      c.eval (finsetUnionInterp n) (fun j ↦ {j}) i).filter fun S ↦ 2 ≤ S.card).card ≤
      binaryComplexity c := by
  obtain ⟨D, hD_sz, hD_tr⟩ := exists_unionDAG_of_program c.program
  let gImg : Finset (Finset (Fin n)) :=
    Finset.univ.image fun k : Fin D.size ↦ D.eval (n + k.val) (by omega)
  have hsub : ((Finset.univ.image fun i : Fin m ↦
      c.eval (finsetUnionInterp n) (fun j ↦ {j}) i).filter fun S ↦ 2 ≤ S.card) ⊆ gImg := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_image] at hS
    obtain ⟨⟨i, _, rfl⟩, hcard⟩ := hS
    obtain ⟨idx, hidx, hev⟩ := hD_tr (c.outputs i)
    by_cases hin : idx < n
    · exfalso
      have hev_in : D.eval idx hidx = {⟨idx, hin⟩} :=
        (D.eval_congr rfl _ _).trans (D.eval_input ⟨idx, hin⟩)
      have hcard' : 2 ≤ (D.eval idx hidx).card := by rwa [hev]
      rw [hev_in, Finset.card_singleton] at hcard'
      omega
    · refine Finset.mem_image.mpr ⟨⟨idx - n, by omega⟩, Finset.mem_univ _, ?_⟩
      exact (D.eval_congr (by dsimp; omega) _ _).trans hev
  calc
    ((Finset.univ.image fun i : Fin m ↦
        c.eval (finsetUnionInterp n) (fun j ↦ {j}) i).filter fun S ↦ 2 ≤ S.card).card
        ≤ gImg.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin D.size)).card := Finset.card_image_le
    _ = binaryComplexity c := by rw [Finset.card_univ, Fintype.card_fin]; exact hD_sz

/-- Unconditional linear lower bound under standard Lean axioms: for every `n ≥ 2`, there exist
`n` ranges `[l i, r i]` in `Fin n` such that every circuit computing their unions requires at least
`n - 1` binary gates. -/
theorem exists_linear_range_circuit_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ l r : Fin n → Fin n, (∀ i, l i ≤ r i) ∧
      ∀ c : Circuit prefixSignature n n,
        c.eval (finsetUnionInterp n) (fun j ↦ {j}) = (fun i ↦ Finset.Icc (l i) (r i)) →
        n - 1 ≤ binaryComplexity c := by
  let l : Fin n → Fin n := fun _ ↦ ⟨0, by omega⟩
  let r : Fin n → Fin n := fun i ↦ if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨n - 1, by omega⟩
  refine ⟨l, r, fun i ↦ ?_, fun c hc ↦ ?_⟩
  · change (l i).val ≤ (r i).val
    dsimp only [l, r]; split_ifs <;> omega
  · have hbound := card_nonSingleton_outputs_le_binaryComplexity c
    rw [hc] at hbound
    let f : Fin (n - 1) → Finset (Fin n) := fun k ↦
      Finset.Icc ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hmax_a : (⟨a.val + 1, by omega⟩ : Fin n) ∈ f b := by
        rw [← hab]; exact Finset.mem_Icc.mpr ⟨by change 0 ≤ a.val + 1; omega, le_refl _⟩
      have hmax_b : (⟨b.val + 1, by omega⟩ : Fin n) ∈ f a := by
        rw [hab]; exact Finset.mem_Icc.mpr ⟨by change 0 ≤ b.val + 1; omega, le_refl _⟩
      have ha : a.val + 1 ≤ b.val + 1 := (Finset.mem_Icc.mp hmax_a).2
      have hb : b.val + 1 ≤ a.val + 1 := (Finset.mem_Icc.mp hmax_b).2
      exact Fin.ext (by omega)
    have hf_sub : Finset.univ.image f ⊆
        (Finset.univ.image fun i : Fin n ↦ Finset.Icc (l i) (r i)).filter fun S ↦ 2 ≤ S.card := by
      intro S hS
      rw [Finset.mem_image] at hS
      obtain ⟨k, _, rfl⟩ := hS
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨⟨k.val, by omega⟩, Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only [f, l, r]
        have hk : k.val + 1 < n := by omega
        simp only [hk, ↓reduceDIte]
      · have h0 : (⟨0, by omega⟩ : Fin n) ∈ f k :=
          Finset.mem_Icc.mpr ⟨le_refl _, by change 0 ≤ k.val + 1; omega⟩
        have h1 : (⟨k.val + 1, by omega⟩ : Fin n) ∈ f k :=
          Finset.mem_Icc.mpr ⟨by change 0 ≤ k.val + 1; omega, le_refl _⟩
        have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨k.val + 1, by omega⟩ := by
          intro heq
          have := congrArg Fin.val heq
          dsimp at this; omega
        have hpair : ({⟨0, by omega⟩, ⟨k.val + 1, by omega⟩} : Finset (Fin n)) ⊆ f k := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h0
          · rwa [Finset.mem_singleton.mp hx]
        have hcp := Finset.card_le_card hpair
        rwa [Finset.card_pair hne] at hcp
    calc
      n - 1 = (Finset.univ : Finset (Fin (n - 1))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ ((Finset.univ.image fun i : Fin n ↦ Finset.Icc (l i) (r i)).filter
            fun S ↦ 2 ≤ S.card).card := Finset.card_le_card hf_sub
      _ ≤ binaryComplexity c := hbound

private def prefixProg (n : ℕ) : (k : ℕ) → k < n → Program prefixSignature n k
  | 0, _ => .empty
  | k + 1, hk =>
    let prev : Wire n k :=
      match k with
      | 0 => .input ⟨0, by omega⟩
      | k' + 1 => .gate ⟨k', Nat.lt_succ_self k'⟩
    (prefixProg n k (by omega)).gate
      ⟨.mul, fun a ↦ if a.val = 0 then prev else .input ⟨k + 1, hk⟩⟩

private theorem prefixProg_cost (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n), (prefixProg n k hk).cost (fun | .mul => 1 | .id => 0) = k
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only [prefixProg]
    rw [Program.cost_gate, prefixProg_cost n k (by omega)]

private theorem prefixProg_trace (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n) (g : Fin k),
      (prefixProg n k hk).trace (finsetUnionInterp n) (fun j ↦ {j}) (.gate g) =
        Finset.Icc ⟨0, by omega⟩ ⟨g.val + 1, by omega⟩
  | 0, _, g => g.elim0
  | k + 1, hk, g => by
    refine Fin.lastCases ?_ ?_ g
    · dsimp only [prefixProg]
      rw [Program.trace_gate_last]
      simp only [finsetUnionInterp, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero,
        Program.trace_input, Fin.val_last]
      cases k with
      | zero =>
        rw [Program.trace_input]
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨le_refl _, by change 0 ≤ 1; omega⟩
          · exact ⟨by change 0 ≤ 1; omega, le_refl _⟩
        · intro ⟨_, hr⟩
          change x.val ≤ 1 at hr
          rcases Nat.lt_or_eq_of_le hr with hlt | heq
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext heq
      | succ k' =>
        rw [prefixProg_trace n (k' + 1) (by omega) ⟨k', Nat.lt_succ_self k'⟩]
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨h1, by change x.val ≤ k' + 1 + 1; change x.val ≤ k' + 1 at h2; omega⟩
          · exact ⟨by change 0 ≤ k' + 1 + 1; omega, le_refl _⟩
        · intro ⟨h1, h2⟩
          change x.val ≤ k' + 1 + 1 at h2
          rcases Nat.lt_or_eq_of_le h2 with hlt | heq
          · left; exact ⟨h1, by change x.val ≤ k' + 1; omega⟩
          · right; exact Fin.ext heq
    · intro g'
      dsimp only [prefixProg]
      change ((prefixProg n k (by omega)).gate _).trace (finsetUnionInterp n) (fun j ↦ {j})
        (Wire.gate g').castSucc = _
      rw [Program.trace_gate_castSucc]
      exact prefixProg_trace n k (by omega) g'

/-- Sharpness theorem under standard Lean axioms: when the `n` ranges are restricted to the `n`
prefix intervals `[0, i]`, a chain circuit computes all of them with `n - 1` binary gates (ruling
out any superlinear lower bound on prefix queries). -/
theorem exists_linear_prefix_union_circuit (n : ℕ) :
    ∃ c : Circuit prefixSignature n n,
      c.eval (finsetUnionInterp n) (fun j ↦ {j}) =
        (fun i : Fin n ↦ Finset.Icc ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ i) ∧
      binaryComplexity c = n - 1 := by
  cases n with
  | zero =>
    refine ⟨{ size := 0, program := .empty, outputs := Fin.elim0 }, ?_, rfl⟩
    funext i; exact i.elim0
  | succ m =>
    refine ⟨{
      size := m
      program := prefixProg (m + 1) m (Nat.lt_succ_self m)
      outputs := fun i ↦
        if h : i.val = 0 then .input ⟨0, Nat.zero_lt_succ m⟩
        else .gate ⟨i.val - 1, by omega⟩ }, ?_, ?_⟩
    · funext i
      change (prefixProg (m + 1) m (Nat.lt_succ_self m)).trace (finsetUnionInterp (m + 1))
        (fun j ↦ {j}) (if h : i.val = 0 then .input ⟨0, Nat.zero_lt_succ m⟩
          else .gate ⟨i.val - 1, by omega⟩) = _
      split_ifs with h
      · rw [Program.trace_input]
        ext x
        simp only [Finset.mem_singleton, Finset.mem_Icc]
        constructor
        · rintro rfl; exact ⟨le_refl _, by change 0 ≤ i.val; omega⟩
        · intro ⟨_, hr⟩
          change x.val ≤ i.val at hr
          exact Fin.ext (by omega)
      · rw [prefixProg_trace (m + 1) m (Nat.lt_succ_self m) ⟨i.val - 1, by omega⟩]
        congr 1
        exact Fin.ext (by change i.val - 1 + 1 = i.val; omega)
    · exact prefixProg_cost (m + 1) m (Nat.lt_succ_self m)

/-- Boundary sharpness under standard Lean axioms: for `n = 1`, every single range query on `Fin 1`
is computed with `binaryComplexity c = 0`, showing that an asymptotic threshold `N₀` is necessary
in `chazelle_rosenberg_range_circuit_lower_bound`. -/
theorem exists_zero_complexity_range_circuit_one (l r : Fin 1 → Fin 1) (_ : ∀ i, l i ≤ r i) :
    ∃ c : Circuit prefixSignature 1 1,
      c.eval (finsetUnionInterp 1) (fun j ↦ {j}) = (fun i ↦ Finset.Icc (l i) (r i)) ∧
      binaryComplexity c = 0 := by
  refine ⟨{ size := 0, program := .empty, outputs := fun _ ↦ .input 0 }, ?_, rfl⟩
  funext i
  have hl : l i = 0 := Subsingleton.elim (l i) 0
  have hr : r i = 0 := Subsingleton.elim (r i) 0
  rw [hl, hr]
  change (Program.empty).trace (finsetUnionInterp 1) (fun j ↦ {j}) (.input 0) = Finset.Icc 0 0
  rw [Program.trace_input]
  ext x
  have hx : x = 0 := Subsingleton.elim x 0
  subst hx
  simp

end StandardAxiomsFoundations

section ChazelleRosenbergProof

/-! ### Ackermann-Indexed Hard Range Family `crN` and Double Induction -/

private def crN : ℕ → ℕ → ℕ
  | 0, d => 4 * max 1 d
  | k + 1, 0 => 4 * (k + 2)
  | k + 1, d + 1 =>
    let B := crN (k + 1) d
    (crN k B - 1) * (B + 1) + 1

private theorem crN_lower_bounds :
    ∀ k d : ℕ, 4 * max 1 d ≤ crN k d ∧
      ∀ k', k = k' + 1 → 4 * (k' + 2) * (d + 1) ≤ crN k d := by
  intro k
  induction k with
  | zero =>
    intro d
    exact ⟨by simp [crN], fun _ h ↦ by omega⟩
  | succ k ihk =>
    intro d
    induction d with
    | zero =>
      refine ⟨?_, fun k' hk' ↦ ?_⟩
      · simp only [crN]; omega
      · have : k' = k := by omega
        subst this
        simp only [crN]; omega
    | succ d ihd =>
      let B := crN (k + 1) d
      have hB : 4 * (k + 2) * (d + 1) ≤ B := ihd.2 k rfl
      have hB4 : 8 ≤ B := by
        have : 4 * 2 * 1 ≤ 4 * (k + 2) * (d + 1) := by nlinarith
        omega
      have hb' : 4 * B ≤ crN k B := by
        have h1 := (ihk B).1
        have hmax : max 1 B = B := max_eq_right (by omega)
        rwa [hmax] at h1
      have hcr : crN (k + 1) (d + 1) = (crN k B - 1) * (B + 1) + 1 := by rw [crN]
      have hmul : 2 * B ≤ (crN k B - 1) * (B + 1) + 1 := by
        have h1 : 2 ≤ crN k B - 1 := by omega
        nlinarith
      have hstep : 4 * (k + 2) * (d + 2) ≤ 2 * B := by nlinarith
      refine ⟨?_, fun k' hk' ↦ ?_⟩
      · rw [hcr]
        have : 4 * max 1 (d + 1) ≤ 4 * (k + 2) * (d + 2) := by
          have hmax : max 1 (d + 1) = d + 1 := max_eq_right (by omega)
          rw [hmax]; nlinarith
        omega
      · have : k' = k := by omega
        subst this
        rw [hcr]; nlinarith

private theorem four_mul_le_crN (k d : ℕ) : 4 * max 1 d ≤ crN k d :=
  (crN_lower_bounds k d).1

private theorem four_mul_succ_le_crN_succ (k d : ℕ) : 4 * (k + 2) * (d + 1) ≤ crN (k + 1) d :=
  (crN_lower_bounds (k + 1) d).2 k rfl

private theorem Icc_min'_eq {n : ℕ} {a c : Fin n} (h : a ≤ c) :
    (Finset.Icc a c).min' (Finset.nonempty_Icc.mpr h) = a := by
  apply le_antisymm
  · exact Finset.min'_le _ a (Finset.mem_Icc.mpr ⟨le_refl _, h⟩)
  · exact (Finset.mem_Icc.mp (Finset.min'_mem _ _)).1

private theorem Icc_max'_eq {n : ℕ} {a c : Fin n} (h : a ≤ c) :
    (Finset.Icc a c).max' (Finset.nonempty_Icc.mpr h) = c := by
  apply le_antisymm
  · exact (Finset.mem_Icc.mp (Finset.max'_mem _ _)).2
  · exact Finset.le_max' _ c (Finset.mem_Icc.mpr ⟨h, le_refl _⟩)

private theorem card_ge_of_inj_image {α : Type*} [DecidableEq α] {m : ℕ}
    (S : Finset α) (g : Fin m → α) (hg_inj : Function.Injective g)
    (hg_sub : Finset.univ.image g ⊆ S) : m ≤ S.card := by
  have hle := (Finset.card_image_of_injective Finset.univ hg_inj).symm.trans_le
    (Finset.card_le_card hg_sub)
  simpa using hle

private theorem exists_hard_range_family_zero (d : ℕ) :
    ∃ Q : Finset (Fin (crN 0 d) × Fin (crN 0 d)),
      (∀ q ∈ Q, q.1 < q.2) ∧
      Q.card ≤ 4 * d * crN 0 d ∧
      (∀ r : Fin (crN 0 d), (hr : r.val + 1 < crN 0 d) →
        d ≤ (Q.filter fun q ↦ q.2 = r).card +
            (Q.filter fun q ↦ q.1 = ⟨r.val + 1, hr⟩).card) ∧
      (∀ D : UnionDAG (crN 0 d), D.ComputesRangeSet Q →
        1 * d * crN 0 d ≤ 4 * D.size) := by
  cases d with
  | zero => exact ⟨∅, by simp, by simp, by simp, fun _ _ ↦ by simp⟩
  | succ d' =>
    let d := d' + 1
    have hN : crN 0 d = 4 * d := by
      simp only [crN]; rw [max_eq_right (by omega)]
    let B1 : Finset (Fin (crN 0 d) × Fin (crN 0 d)) :=
      (Finset.univ : Finset (Fin (2 * d) × Fin d)).image fun p ↦
        (⟨p.1.val, by omega⟩, ⟨p.1.val + p.2.val + 1, by omega⟩)
    let B2 : Finset (Fin (crN 0 d) × Fin (crN 0 d)) :=
      (Finset.univ : Finset (Fin (2 * d) × Fin d)).image fun p ↦
        (⟨2 * d + p.1.val - (p.2.val + 1), by omega⟩, ⟨2 * d + p.1.val, by omega⟩)
    let Q := B1 ∪ B2
    have hB1_inj : Function.Injective (fun p : Fin (2 * d) × Fin d ↦
        ((⟨p.1.val, by omega⟩ : Fin (crN 0 d)),
         (⟨p.1.val + p.2.val + 1, by omega⟩ : Fin (crN 0 d)))) := by
      intro p₁ p₂ h
      have h1 := congrArg (fun x ↦ x.1.val) h
      have h2 := congrArg (fun x ↦ x.2.val) h
      dsimp at h1 h2
      exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
    have hB1_card : B1.card = 2 * d * d := by
      rw [Finset.card_image_of_injective _ hB1_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hB2_card : B2.card ≤ 2 * d * d :=
      Finset.card_image_le.trans (by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    have hlt : ∀ q ∈ Q, q.1 < q.2 := by
      intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1
        change p.1.val < p.1.val + p.2.val + 1; omega
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h2
        change 2 * d + p.1.val - (p.2.val + 1) < 2 * d + p.1.val
        have := p.2.isLt; omega
    refine ⟨Q, hlt, ?_, ?_, ?_⟩
    · have hcu := Finset.card_union_le B1 B2
      have hcr : 4 * d * crN 0 d = 16 * d * d := by rw [hN]; ring
      change Q.card ≤ 4 * d * crN 0 d
      nlinarith
    · intro r hr
      by_cases hr1 : r.val + 1 < 2 * d
      · have hle := card_ge_of_inj_image (Q.filter fun q ↦ q.1 = ⟨r.val + 1, hr⟩)
          (fun t : Fin d ↦
            ((⟨r.val + 1, hr⟩ : Fin (crN 0 d)),
              (⟨r.val + 1 + t.val + 1, by omega⟩ : Fin (crN 0 d))))
          (fun t₁ t₂ h ↦ Fin.ext (by have := congrArg (fun x ↦ x.2.val) h; dsimp at this; omega))
          (fun q hq ↦ by
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
            exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨((⟨r.val + 1, hr1⟩ : Fin (2 * d)), t), Finset.mem_univ _,
                rfl⟩), rfl⟩)
        exact hle.trans (Nat.le_add_left _ _)
      · by_cases hr2 : r.val = 2 * d - 1
        · have hle := card_ge_of_inj_image (Q.filter fun q ↦ q.2 = r)
            (fun t : Fin d ↦ ((⟨2 * d - 1 - (t.val + 1), by omega⟩ : Fin (crN 0 d)), r))
            (fun t₁ t₂ h ↦ Fin.ext (by
              have := congrArg (fun x ↦ x.1.val) h; dsimp at this
              have := t₁.isLt; have := t₂.isLt; omega))
            (fun q hq ↦ by
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
              have := t.isLt
              refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨((⟨2 * d - 1 - (t.val + 1), by omega⟩ : Fin (2 * d)), t),
                  Finset.mem_univ _, Prod.ext rfl (Fin.ext (by dsimp; omega))⟩), rfl⟩)
          exact hle.trans (Nat.le_add_right _ _)
        · have hr3 : 2 * d ≤ r.val := by omega
          have hrlt : r.val < crN 0 d := r.isLt
          have hle := card_ge_of_inj_image (Q.filter fun q ↦ q.2 = r)
            (fun t : Fin d ↦ ((⟨r.val - (t.val + 1), by omega⟩ : Fin (crN 0 d)), r))
            (fun t₁ t₂ h ↦ Fin.ext (by
              have := congrArg (fun x ↦ x.1.val) h; dsimp at this
              have := t₁.isLt; have := t₂.isLt; omega))
            (fun q hq ↦ by
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
              have := t.isLt
              refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨((⟨r.val - 2 * d, by omega⟩ : Fin (2 * d)), t),
                  Finset.mem_univ _,
                  Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩), rfl⟩)
          exact hle.trans (Nat.le_add_right _ _)
    · intro D hcomp
      have hqle : Q.card ≤ D.size := unionDAG_card_nonSingleton_le_size D Q hlt hcomp
      have hB1_le : B1.card ≤ Q.card := Finset.card_le_card Finset.subset_union_left
      have hcr : 1 * d * crN 0 d = 4 * d * d := by rw [hN]; ring
      change 1 * d * crN 0 d ≤ 4 * D.size
      nlinarith

private theorem exists_hard_range_family :
    ∀ k d : ℕ, ∃ Q : Finset (Fin (crN k d) × Fin (crN k d)),
      (∀ q ∈ Q, q.1 < q.2) ∧
      Q.card ≤ 4 * d * crN k d ∧
      (∀ r : Fin (crN k d), (hr : r.val + 1 < crN k d) →
        d ≤ (Q.filter fun q ↦ q.2 = r).card +
            (Q.filter fun q ↦ q.1 = ⟨r.val + 1, hr⟩).card) ∧
      (∀ D : UnionDAG (crN k d), D.ComputesRangeSet Q →
        (k + 1) * d * crN k d ≤ 4 * D.size) := by
  intro k
  induction k with
  | zero => exact exists_hard_range_family_zero
  | succ k ihk =>
    intro d
    induction d with
    | zero => exact ⟨∅, by simp, by simp, by simp, fun _ _ ↦ by simp⟩
    | succ d ihd =>
      let B := crN (k + 1) d
      let b' := crN k B
      have hB_lb : 4 * (k + 2) * (d + 1) ≤ B := four_mul_succ_le_crN_succ k d
      have hB4 : 8 ≤ B := by
        have : 4 * 2 * 1 ≤ 4 * (k + 2) * (d + 1) := by nlinarith
        omega
      have hb'_lb : 4 * B ≤ b' := by
        have h1 := four_mul_le_crN k B
        rwa [max_eq_right (by omega)] at h1
      let b := b' - 1
      have hb_succ : b + 1 = b' := by omega
      have hb_ge : 31 ≤ b := by omega
      have hdB : d + 1 < B := by nlinarith
      have hbB : 2 * (B + 1) ≤ b * (B + 1) := Nat.mul_le_mul_right (B + 1) (by omega)
      let N := b * (B + 1) + 1
      have hN_eq : crN (k + 1) (d + 1) = N := by rw [crN]
      rw [hN_eq]
      obtain ⟨Q_in, hlt_in, hcard_in, hdeg_in, hlb_in⟩ := ihd
      obtain ⟨Q_top, hlt_top, hcard_top, hdeg_top, hlb_top⟩ := ihk B
      let sepEmb : Fin b' ↪ Fin N :=
        ⟨fun r ↦ ⟨r.val * (B + 1), by
          have hr : r.val ≤ b := by omega
          have := Nat.mul_le_mul_right (B + 1) hr; omega⟩,
         fun r₁ r₂ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < B + 1)
           (congrArg Fin.val h))⟩
      let blkEmb (r : Fin b) : Fin B ↪ Fin N :=
        ⟨fun j ↦ ⟨r.val * (B + 1) + 1 + j.val, by
          have hmul : (r.val + 1) * (B + 1) ≤ b * (B + 1) :=
            Nat.mul_le_mul_right (B + 1) r.isLt
          have hring : (r.val + 1) * (B + 1) = r.val * (B + 1) + 1 + B := by ring
          have := j.isLt; omega⟩,
         fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hsep_val : ∀ t : Fin b', (sepEmb t).val = t.val * (B + 1) := fun _ ↦ rfl
      have hblk_val : ∀ (r : Fin b) (j : Fin B),
          (blkEmb r j).val = r.val * (B + 1) + 1 + j.val := fun _ _ ↦ rfl
      -- 1. Intra-block queries `QIn`
      let QInBlock (r : Fin b) : Finset (Fin N × Fin N) :=
        Q_in.image fun q ↦ (blkEmb r q.1, blkEmb r q.2)
      let QIn : Finset (Fin N × Fin N) := Finset.univ.biUnion QInBlock
      have hQIn_card : QIn.card ≤ b * (4 * d * B) := by
        calc
          QIn.card ≤ ∑ r : Fin b, (QInBlock r).card := Finset.card_biUnion_le
          _ ≤ ∑ _r : Fin b, Q_in.card := Finset.sum_le_sum fun r _ ↦ Finset.card_image_le
          _ = b * Q_in.card := by simp
          _ ≤ b * (4 * d * B) := Nat.mul_le_mul_left b hcard_in
      -- 2. Crossing queries `QCross` lifted from `Q_top`
      let Rset (r : Fin b) : Finset (Fin b' × Fin b') :=
        Q_top.filter fun K ↦ K.2 = ⟨r.val, by omega⟩
      let Lset (r : Fin b) : Finset (Fin b' × Fin b') :=
        Q_top.filter fun K ↦ K.1 = ⟨r.val + 1, by omega⟩
      let sCnt (r : Fin b) : ℕ := min (Rset r).card B
      have hRL_ge : ∀ r : Fin b, B ≤ (Rset r).card + (Lset r).card := fun r ↦
        hdeg_top ⟨r.val, by omega⟩ (by dsimp; omega)
      let eR (r : Fin b) : Rset r ≃ Fin (Rset r).card := (Rset r).equivFin
      let eL (r : Fin b) : Lset r ≃ Fin (Lset r).card := (Lset r).equivFin
      let leftEnd (K : Fin b' × Fin b') : Fin N :=
        if h0 : 0 < K.1.val then
          let r : Fin b := ⟨K.1.val - 1, by omega⟩
          if hK : K ∈ Lset r then
            let idx := (eL r ⟨K, hK⟩).val
            if hidx : idx < B - sCnt r then blkEmb r ⟨sCnt r + idx, by omega⟩ else sepEmb K.1
          else sepEmb K.1
        else sepEmb K.1
      let rightEnd (K : Fin b' × Fin b') : Fin N :=
        if hb : K.2.val < b then
          let r : Fin b := ⟨K.2.val, hb⟩
          if hK : K ∈ Rset r then
            let idx := (eR r ⟨K, hK⟩).val
            if hidx : idx < sCnt r then
              blkEmb r ⟨idx, lt_of_lt_of_le hidx (min_le_right _ _)⟩
            else sepEmb K.2
          else sepEmb K.2
        else sepEmb K.2
      have hleft_le : ∀ K : Fin b' × Fin b', (leftEnd K).val ≤ (sepEmb K.1).val := by
        intro K; dsimp only [leftEnd]; split_ifs with h0 hK hidx
        · rw [hblk_val, hsep_val]
          have : (K.1.val - 1) * (B + 1) + (B + 1) = K.1.val * (B + 1) := by
            rw [← Nat.succ_mul]; congr 1; omega
          dsimp; omega
        all_goals exact le_refl _
      have hleft_gt : ∀ (K : Fin b' × Fin b') (t : Fin b'), t < K.1 →
          (sepEmb t).val < (leftEnd K).val := by
        intro K t ht
        change t.val < K.1.val at ht
        dsimp only [leftEnd]; split_ifs with h0 hK hidx
        · rw [hblk_val, hsep_val]
          have : t.val * (B + 1) ≤ (K.1.val - 1) * (B + 1) :=
            Nat.mul_le_mul_right (B + 1) (by omega)
          dsimp; omega
        all_goals rw [hsep_val, hsep_val]; exact Nat.mul_lt_mul_of_pos_right ht (by omega)
      have hright_ge : ∀ K : Fin b' × Fin b', (sepEmb K.2).val ≤ (rightEnd K).val := by
        intro K; dsimp only [rightEnd]; split_ifs with hb hK hidx
        · rw [hblk_val, hsep_val]; dsimp; omega
        all_goals exact le_refl _
      have hright_lt : ∀ (K : Fin b' × Fin b') (t : Fin b'), K.2 < t →
          (rightEnd K).val < (sepEmb t).val := by
        intro K t ht
        change K.2.val < t.val at ht
        dsimp only [rightEnd]; split_ifs with hb hK hidx
        · rw [hblk_val, hsep_val]
          have h1 : (K.2.val + 1) * (B + 1) ≤ t.val * (B + 1) :=
            Nat.mul_le_mul_right (B + 1) (by omega)
          have h2 : (K.2.val + 1) * (B + 1) = K.2.val * (B + 1) + 1 + B := by ring
          have hidx' : (eR ⟨K.2.val, hb⟩ ⟨K, hK⟩).val < B :=
            lt_of_lt_of_le hidx (min_le_right _ _)
          dsimp; omega
        all_goals rw [hsep_val, hsep_val]; exact Nat.mul_lt_mul_of_pos_right ht (by omega)
      have hpre_cross : ∀ K ∈ Q_top,
          preimageFinset sepEmb (Finset.Icc (leftEnd K) (rightEnd K)) = Finset.Icc K.1 K.2 := by
        intro K hK; ext t
        rw [mem_preimageFinset, Finset.mem_Icc, Finset.mem_Icc]
        constructor
        · intro ⟨h1, h2⟩
          constructor
          · by_contra hnot
            have := hleft_gt K t (lt_of_not_ge hnot)
            change (leftEnd K).val ≤ (sepEmb t).val at h1; omega
          · by_contra hnot
            have := hright_lt K t (lt_of_not_ge hnot)
            change (sepEmb t).val ≤ (rightEnd K).val at h2; omega
        · intro ⟨h1, h2⟩
          exact ⟨le_trans (hleft_le K) (Nat.mul_le_mul_right (B + 1) h1),
            le_trans (Nat.mul_le_mul_right (B + 1) h2) (hright_ge K)⟩
      let QCross : Finset (Fin N × Fin N) := Q_top.image fun K ↦ (leftEnd K, rightEnd K)
      have hQCross_card : QCross.card ≤ 4 * B * b' := Finset.card_image_le.trans hcard_top
      -- 3. Boundary queries `QBdry` covering separator-adjacent edges
      let QBdryL (r : Fin b) : Finset (Fin N × Fin N) :=
        if hr : r.val = 0 then
          (Finset.univ : Finset (Fin (d + 1))).image fun t ↦
            (⟨1, by omega⟩, ⟨B + 1 + t.val, by
              have ht := t.isLt
              have : 2 * (B + 1) ≤ b * (B + 1) := Nat.mul_le_mul_right (B + 1) (by omega)
              omega⟩)
        else
          (Finset.univ : Finset (Fin (d + 1))).image fun t ↦
            (⟨r.val * (B + 1) - (t.val + 1), by
              have := Nat.mul_le_mul_right (B + 1) (by omega : r.val ≤ b); omega⟩,
             ⟨r.val * (B + 1), by
              have := Nat.mul_le_mul_right (B + 1) (by omega : r.val ≤ b); omega⟩)
      let QBdryR (r : Fin b) : Finset (Fin N × Fin N) :=
        if hr : r.val + 1 < b then
          (Finset.univ : Finset (Fin (d + 1))).image fun t ↦
            (⟨(r.val + 1) * (B + 1), by
              have := Nat.mul_le_mul_right (B + 1) (by omega : r.val + 1 ≤ b); omega⟩,
             ⟨(r.val + 1) * (B + 1) + (t.val + 1), by
              have ht := t.isLt
              have hmul : (r.val + 2) * (B + 1) ≤ b * (B + 1) :=
                Nat.mul_le_mul_right (B + 1) (by omega)
              have hring : (r.val + 2) * (B + 1) = (r.val + 1) * (B + 1) + (B + 1) := by ring
              omega⟩)
        else
          (Finset.univ : Finset (Fin (d + 1))).image fun t ↦
            (⟨(b - 1) * (B + 1) - t.val, by
              have := Nat.mul_le_mul_right (B + 1) (by omega : b - 1 ≤ b); omega⟩,
             ⟨N - 2, by omega⟩)
      let QBdry : Finset (Fin N × Fin N) :=
        Finset.univ.biUnion QBdryL ∪ Finset.univ.biUnion QBdryR
      have hQBdryL_card : (Finset.univ.biUnion QBdryL).card ≤ b * (d + 1) := by
        calc
          (Finset.univ.biUnion QBdryL).card ≤ ∑ r : Fin b, (QBdryL r).card := Finset.card_biUnion_le
          _ ≤ ∑ _r : Fin b, (d + 1) := Finset.sum_le_sum fun r _ ↦ by
            dsimp only [QBdryL]; split_ifs <;>
              exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
          _ = b * (d + 1) := by simp
      have hQBdryR_card : (Finset.univ.biUnion QBdryR).card ≤ b * (d + 1) := by
        calc
          (Finset.univ.biUnion QBdryR).card ≤ ∑ r : Fin b, (QBdryR r).card := Finset.card_biUnion_le
          _ ≤ ∑ _r : Fin b, (d + 1) := Finset.sum_le_sum fun r _ ↦ by
            dsimp only [QBdryR]; split_ifs <;>
              exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
          _ = b * (d + 1) := by simp
      let Q : Finset (Fin N × Fin N) := QIn ∪ QCross ∪ QBdry
      have hQ_lt : ∀ q ∈ Q, q.1 < q.2 := by
        intro q hq
        rcases Finset.mem_union.mp hq with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨r, _, hqr⟩ := Finset.mem_biUnion.mp h1
            obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hqr
            have hlt : q₀.1.val < q₀.2.val := hlt_in q₀ hq₀
            change r.val * (B + 1) + 1 + q₀.1.val < r.val * (B + 1) + 1 + q₀.2.val; omega
          · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h2
            have h1 := hleft_le K; have h2 := hright_ge K
            have hsep : (sepEmb K.1).val < (sepEmb K.2).val :=
              Nat.mul_lt_mul_of_pos_right (hlt_top K hK) (by omega)
            change (leftEnd K).val < (rightEnd K).val; omega
        · rcases Finset.mem_union.mp h3 with hL | hR
          · obtain ⟨r, _, hqr⟩ := Finset.mem_biUnion.mp hL
            dsimp only [QBdryL] at hqr; split_ifs at hqr with hr
            · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hqr
              change 1 < B + 1 + t.val; omega
            · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hqr
              change r.val * (B + 1) - (t.val + 1) < r.val * (B + 1)
              have : 1 * (B + 1) ≤ r.val * (B + 1) := Nat.mul_le_mul_right (B + 1) (by omega)
              have := t.isLt; omega
          · obtain ⟨r, _, hqr⟩ := Finset.mem_biUnion.mp hR
            dsimp only [QBdryR] at hqr; split_ifs at hqr with hr
            · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hqr
              change (r.val + 1) * (B + 1) < (r.val + 1) * (B + 1) + (t.val + 1); omega
            · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hqr
              change (b - 1) * (B + 1) - t.val < N - 2
              have hring : b * (B + 1) = (b - 1) * (B + 1) + (B + 1) := by
                rw [← Nat.succ_mul]; congr 1; omega
              dsimp only [N]; omega
      have hQ_card : Q.card ≤ 4 * (d + 1) * N := by
        have hc1 : Q.card ≤ QIn.card + QCross.card + QBdry.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hcB : QBdry.card ≤ 2 * b * (d + 1) := by
          have h1 := (Finset.card_union_le _ _).trans (Nat.add_le_add hQBdryL_card hQBdryR_card)
          have h2 : b * (d + 1) + b * (d + 1) = 2 * b * (d + 1) := by ring
          exact h1.trans_eq h2
        have hN_exp : 4 * (d + 1) * N =
            b * (4 * d * B) + 4 * b * B + 4 * b * (d + 1) + 4 * (d + 1) := by
          dsimp only [N]; ring
        have h4B : 4 * B ≤ 2 * b * (d + 1) := by
          have h1 : 4 * B ≤ 2 * b := by omega
          have h2 : 2 * b ≤ 2 * b * (d + 1) := Nat.le_mul_of_pos_right _ (by omega)
          exact h1.trans h2
        have h24 : 2 * b * (d + 1) + 2 * b * (d + 1) = 4 * b * (d + 1) := by ring
        have hcross_exp : 4 * B * b' = 4 * b * B + 4 * B := by rw [← hb_succ]; ring
        omega
      -- Every element `blkEmb r j` in open block `J_r` is covered by `QCross`
      have hblk_cover_lt : ∀ (r : Fin b) (j : Fin B), j.val < sCnt r →
          ∃ K ∈ Q_top, rightEnd K = blkEmb r j := by
        intro r j hj
        let Ksub : Rset r := (eR r).symm ⟨j.val, lt_of_lt_of_le hj (min_le_left _ _)⟩
        have hK_mem : Ksub.1 ∈ Rset r := Ksub.2
        have hK_r : Ksub.1.2 = ⟨r.val, by omega⟩ := (Finset.mem_filter.mp hK_mem).2
        refine ⟨Ksub.1, (Finset.mem_filter.mp hK_mem).1, ?_⟩
        have hltb : Ksub.1.2.val < b := by rw [hK_r]; exact r.isLt
        have hreq : (⟨Ksub.1.2.val, hltb⟩ : Fin b) = r :=
          Fin.ext (by change Ksub.1.2.val = r.val; rw [hK_r])
        dsimp only [rightEnd]
        simp only [hltb, ↓reduceDIte]
        have hstep : ∀ (r' : Fin b), r' = r →
            (if hK : Ksub.1 ∈ Rset r' then
              let idx := (eR r' ⟨Ksub.1, hK⟩).val
              if hidx : idx < sCnt r' then
                blkEmb r' ⟨idx, lt_of_lt_of_le hidx (min_le_right _ _)⟩
              else sepEmb Ksub.1.2
            else sepEmb Ksub.1.2) = blkEmb r j := by
          intro r' hr'; subst hr'
          simp only [hK_mem, ↓reduceDIte]
          have heval : (eR r' ⟨Ksub.1, hK_mem⟩).val = j.val := by
            change (eR r' Ksub).val = j.val; rw [Equiv.apply_symm_apply]
          have hcond : (eR r' ⟨Ksub.1, hK_mem⟩).val < sCnt r' := by omega
          simp only [hcond, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        exact hstep ⟨Ksub.1.2.val, hltb⟩ hreq
      have hblk_cover_ge : ∀ (r : Fin b) (j : Fin B), sCnt r ≤ j.val →
          ∃ K ∈ Q_top, leftEnd K = blkEmb r j := by
        intro r j hj
        have hrl := hRL_ge r
        have hidx_lt_sub : j.val - sCnt r < B - sCnt r := by have := j.isLt; omega
        have hidx_lt : j.val - sCnt r < (Lset r).card := by
          have hs_def : sCnt r = min (Rset r).card B := rfl
          rcases min_choice (Rset r).card B with hs | hs <;> omega
        let Ksub : Lset r := (eL r).symm ⟨j.val - sCnt r, hidx_lt⟩
        have hK_mem : Ksub.1 ∈ Lset r := Ksub.2
        have hK_l : Ksub.1.1 = ⟨r.val + 1, by omega⟩ := (Finset.mem_filter.mp hK_mem).2
        refine ⟨Ksub.1, (Finset.mem_filter.mp hK_mem).1, ?_⟩
        have hpos : 0 < Ksub.1.1.val := by rw [hK_l]; dsimp; omega
        have hreq : (⟨Ksub.1.1.val - 1, by omega⟩ : Fin b) = r :=
          Fin.ext (by change Ksub.1.1.val - 1 = r.val; rw [hK_l]; simp)
        dsimp only [leftEnd]
        simp only [hpos, ↓reduceDIte]
        have hstep : ∀ (r' : Fin b), r' = r →
            (if hK : Ksub.1 ∈ Lset r' then
              let idx := (eL r' ⟨Ksub.1, hK⟩).val
              if hidx : idx < B - sCnt r' then
                blkEmb r' ⟨sCnt r' + idx, by omega⟩
              else sepEmb Ksub.1.1
            else sepEmb Ksub.1.1) = blkEmb r j := by
          intro r' hr'; subst hr'
          simp only [hK_mem, ↓reduceDIte]
          have heval : (eL r' ⟨Ksub.1, hK_mem⟩).val = j.val - sCnt r' := by
            change (eL r' Ksub).val = j.val - sCnt r'; rw [Equiv.apply_symm_apply]
          have hcond : (eL r' ⟨Ksub.1, hK_mem⟩).val < B - sCnt r' := by omega
          simp only [hcond, ↓reduceDIte]
          congr 1; exact Fin.ext (by change sCnt r' + (eL r' ⟨Ksub.1, hK_mem⟩).val = j.val; omega)
        exact hstep ⟨Ksub.1.1.val - 1, by omega⟩ hreq
      -- Degree bound for every `u : Fin N` with `u.val + 1 < N`
      have hQ_deg : ∀ u : Fin N, (hu : u.val + 1 < N) →
          d + 1 ≤ (Q.filter fun q ↦ q.2 = u).card +
                  (Q.filter fun q ↦ q.1 = ⟨u.val + 1, hu⟩).card := by
        intro u hu
        let rVal := u.val / (B + 1)
        let off := u.val % (B + 1)
        have hdiv : rVal * (B + 1) + off = u.val := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod u.val (B + 1)
        have hoff_lt : off < B + 1 := Nat.mod_lt u.val (by omega)
        have hr_lt : rVal < b := by
          by_contra hge
          have : b * (B + 1) ≤ rVal * (B + 1) := Nat.mul_le_mul_right (B + 1) (by omega)
          dsimp only [N] at hu; omega
        let r : Fin b := ⟨rVal, hr_lt⟩
        by_cases hoff0 : off = 0
        · by_cases hr0 : r.val = 0
          · have hr0' : rVal = 0 := hr0
            rw [hr0', zero_mul, zero_add] at hdiv
            have hu1 : (⟨u.val + 1, hu⟩ : Fin N) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hle := card_ge_of_inj_image (Q.filter fun q ↦ q.1 = ⟨u.val + 1, hu⟩)
              (fun t : Fin (d + 1) ↦ ((⟨1, by omega⟩ : Fin N), (⟨B + 1 + t.val, by
                have ht := t.isLt; omega⟩ : Fin N)))
              (fun t₁ t₂ h ↦ Fin.ext (by
                have := congrArg (fun x ↦ x.2.val) h; dsimp at this; omega))
              (fun q hq ↦ by
                obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
                refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _
                  (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩)),
                  hu1.symm⟩
                dsimp only [QBdryL]; simp only [hr0, ↓reduceDIte]
                exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
            omega
          · have hur : u = ⟨r.val * (B + 1), by
                have := Nat.mul_le_mul_right (B + 1) (by omega : r.val ≤ b); omega⟩ :=
              Fin.ext (by dsimp [r]; omega)
            have hle := card_ge_of_inj_image (Q.filter fun q ↦ q.2 = u)
              (fun t : Fin (d + 1) ↦ ((⟨r.val * (B + 1) - (t.val + 1), by
                have := Nat.mul_le_mul_right (B + 1) (by omega : r.val ≤ b); omega⟩ : Fin N), u))
              (fun t₁ t₂ h ↦ Fin.ext (by
                have := congrArg (fun x ↦ x.1.val) h; dsimp at this
                have : 1 * (B + 1) ≤ r.val * (B + 1) := Nat.mul_le_mul_right (B + 1) (by omega)
                have := t₁.isLt; have := t₂.isLt; omega))
              (fun q hq ↦ by
                obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
                refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _
                  (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩)),
                  rfl⟩
                dsimp only [QBdryL]; simp only [hr0, ↓reduceDIte]
                exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, Prod.ext rfl hur.symm⟩)
            omega
        · by_cases hoffB : off = B
          · by_cases hrb : r.val + 1 < b
            · have hu1 : (⟨u.val + 1, hu⟩ : Fin N) = ⟨(r.val + 1) * (B + 1), by
                  have := Nat.mul_le_mul_right (B + 1) (by omega : r.val + 1 ≤ b); omega⟩ := by
                apply Fin.ext; dsimp [r]
                have : (rVal + 1) * (B + 1) = rVal * (B + 1) + (B + 1) := by ring
                omega
              have hle := card_ge_of_inj_image (Q.filter fun q ↦ q.1 = ⟨u.val + 1, hu⟩)
                (fun t : Fin (d + 1) ↦ ((⟨u.val + 1, hu⟩ : Fin N),
                  (⟨(r.val + 1) * (B + 1) + (t.val + 1), by
                    have ht := t.isLt
                    have hmul : (r.val + 2) * (B + 1) ≤ b * (B + 1) :=
                      Nat.mul_le_mul_right (B + 1) (by omega)
                    have hring : (r.val + 2) * (B + 1) = (r.val + 1) * (B + 1) + (B + 1) := by ring
                    omega⟩ : Fin N)))
                (fun t₁ t₂ h ↦ Fin.ext (by
                  have := congrArg (fun x ↦ x.2.val) h; dsimp at this; omega))
                (fun q hq ↦ by
                  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
                  refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _
                    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩)),
                    rfl⟩
                  dsimp only [QBdryR]; simp only [hrb, ↓reduceDIte]
                  exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, Prod.ext hu1.symm rfl⟩)
              omega
            · have hrb' : ¬ (rVal + 1 < b) := hrb
              have hr_eq : rVal = b - 1 := by omega
              have huN : u = ⟨N - 2, by omega⟩ := by
                apply Fin.ext
                rw [hr_eq] at hdiv
                have hring : b * (B + 1) = (b - 1) * (B + 1) + (B + 1) := by
                  rw [← Nat.succ_mul]; congr 1; omega
                dsimp only [N]; omega
              have hle := card_ge_of_inj_image (Q.filter fun q ↦ q.2 = u)
                (fun t : Fin (d + 1) ↦ ((⟨(b - 1) * (B + 1) - t.val, by
                  have := Nat.mul_le_mul_right (B + 1) (by omega : b - 1 ≤ b); omega⟩ : Fin N), u))
                (fun t₁ t₂ h ↦ Fin.ext (by
                  have := congrArg (fun x ↦ x.1.val) h; dsimp at this
                  have : 1 * (B + 1) ≤ (b - 1) * (B + 1) := Nat.mul_le_mul_right (B + 1) (by omega)
                  have := t₁.isLt; have := t₂.isLt; omega))
                (fun q hq ↦ by
                  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
                  refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _
                    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩)),
                    rfl⟩
                  dsimp only [QBdryR]; simp only [hrb, ↓reduceDIte]
                  exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, Prod.ext rfl huN.symm⟩)
              omega
          · let j : Fin B := ⟨off - 1, by omega⟩
            have hj1 : j.val + 1 < B := by dsimp only [j]; omega
            have hu_eq : blkEmb r j = u := Fin.ext (by rw [hblk_val]; dsimp [r, j]; omega)
            have hu1_eq : blkEmb r ⟨j.val + 1, hj1⟩ = ⟨u.val + 1, hu⟩ :=
              Fin.ext (by rw [hblk_val]; dsimp [r, j]; omega)
            have hdisj_in_cross : Disjoint (QInBlock r) QCross := by
              rw [Finset.disjoint_left]
              intro q hq1 hq2
              obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq1
              obtain ⟨K, hK, hKeq⟩ := Finset.mem_image.mp hq2
              have hpre := hpre_cross K hK
              rw [(Prod.mk.inj hKeq).1, (Prod.mk.inj hKeq).2] at hpre
              have hK1_mem : K.1 ∈ Finset.Icc K.1 K.2 :=
                Finset.mem_Icc.mpr ⟨le_refl _, le_of_lt (hlt_top K hK)⟩
              rw [← hpre, mem_preimageFinset, Finset.mem_Icc] at hK1_mem
              have hlo : r.val * (B + 1) + 1 + q₀.1.val ≤ K.1.val * (B + 1) := hK1_mem.1
              have hhi : K.1.val * (B + 1) ≤ r.val * (B + 1) + 1 + q₀.2.val := hK1_mem.2
              have hq2lt := q₀.2.isLt
              by_cases hkr : K.1.val ≤ r.val
              · have := Nat.mul_le_mul_right (B + 1) hkr; omega
              · have hmul : (r.val + 1) * (B + 1) ≤ K.1.val * (B + 1) :=
                  Nat.mul_le_mul_right (B + 1) (by omega)
                have hring : (r.val + 1) * (B + 1) = r.val * (B + 1) + 1 + B := by ring
                omega
            have hdeg_in_u : d ≤ ((QInBlock r).filter fun q ↦ q.2 = u).card +
                ((QInBlock r).filter fun q ↦ q.1 = ⟨u.val + 1, hu⟩).card := by
              have h1 := hdeg_in j hj1
              have hinj : Function.Injective (fun q : Fin B × Fin B ↦
                  (blkEmb r q.1, blkEmb r q.2)) := fun q₁ q₂ h ↦
                Prod.ext ((blkEmb r).injective (Prod.mk.inj h).1)
                  ((blkEmb r).injective (Prod.mk.inj h).2)
              have hcR : (Q_in.filter fun q ↦ q.2 = j).card ≤
                  ((QInBlock r).filter fun q ↦ q.2 = u).card := by
                rw [← Finset.card_image_of_injective _ hinj]
                refine Finset.card_le_card fun q hq ↦ ?_
                obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
                rw [Finset.mem_filter] at hq₀ ⊢
                exact ⟨Finset.mem_image.mpr ⟨q₀, hq₀.1, rfl⟩, by rw [hq₀.2, hu_eq]⟩
              have hcL : (Q_in.filter fun q ↦ q.1 = ⟨j.val + 1, hj1⟩).card ≤
                  ((QInBlock r).filter fun q ↦ q.1 = ⟨u.val + 1, hu⟩).card := by
                rw [← Finset.card_image_of_injective _ hinj]
                refine Finset.card_le_card fun q hq ↦ ?_
                obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
                rw [Finset.mem_filter] at hq₀ ⊢
                exact ⟨Finset.mem_image.mpr ⟨q₀, hq₀.1, rfl⟩, by rw [hq₀.2, hu1_eq]⟩
              omega
            have hdeg_cross_u : 1 ≤ (QCross.filter fun q ↦ q.2 = u).card +
                (QCross.filter fun q ↦ q.1 = ⟨u.val + 1, hu⟩).card := by
              by_cases hjs : j.val < sCnt r
              · obtain ⟨K, hK, hKr⟩ := hblk_cover_lt r j hjs
                have hmem : (leftEnd K, rightEnd K) ∈ QCross.filter fun q ↦ q.2 = u :=
                  Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨K, hK, rfl⟩, hKr.trans hu_eq⟩
                have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
                omega
              · obtain ⟨K, hK, hKl⟩ := hblk_cover_ge r ⟨j.val + 1, hj1⟩ (by dsimp; omega)
                have hmem : (leftEnd K, rightEnd K) ∈
                    QCross.filter fun q ↦ q.1 = ⟨u.val + 1, hu⟩ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨K, hK, rfl⟩, hKl.trans hu1_eq⟩
                have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
                omega
            have hsubR : (QInBlock r).filter (fun q ↦ q.2 = u) ∪
                QCross.filter (fun q ↦ q.2 = u) ⊆ Q.filter (fun q ↦ q.2 = u) := by
              intro q hq
              rcases Finset.mem_union.mp hq with h1 | h2
              · rw [Finset.mem_filter] at h1 ⊢
                exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, h1.1⟩)), h1.2⟩
              · rw [Finset.mem_filter] at h2 ⊢
                exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h2.1), h2.2⟩
            have hsubL : (QInBlock r).filter (fun q ↦ q.1 = ⟨u.val + 1, hu⟩) ∪
                QCross.filter (fun q ↦ q.1 = ⟨u.val + 1, hu⟩) ⊆
                Q.filter (fun q ↦ q.1 = ⟨u.val + 1, hu⟩) := by
              intro q hq
              rcases Finset.mem_union.mp hq with h1 | h2
              · rw [Finset.mem_filter] at h1 ⊢
                exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, h1.1⟩)), h1.2⟩
              · rw [Finset.mem_filter] at h2 ⊢
                exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h2.1), h2.2⟩
            have hdisjR := hdisj_in_cross.mono (Finset.filter_subset (fun q ↦ q.2 = u) _)
              (Finset.filter_subset (fun q ↦ q.2 = u) _)
            have hdisjL := hdisj_in_cross.mono
              (Finset.filter_subset (fun q ↦ q.1 = ⟨u.val + 1, hu⟩) _)
              (Finset.filter_subset (fun q ↦ q.1 = ⟨u.val + 1, hu⟩) _)
            have hcR := (Finset.card_union_of_disjoint hdisjR).symm.trans_le
              (Finset.card_le_card hsubR)
            have hcL := (Finset.card_union_of_disjoint hdisjL).symm.trans_le
              (Finset.card_le_card hsubL)
            omega
      -- Lower bound via 3-way disjoint gate partition
      refine ⟨Q, hQ_lt, hQ_card, hQ_deg, fun D hcomp ↦ ?_⟩
      let SAct : Finset (Fin D.size) := D.activeGates sepEmb
      let SInact : Finset (Fin D.size) := D.inactiveHitGates sepEmb
      let SIntra (r : Fin b) : Finset (Fin D.size) :=
        Finset.univ.filter fun g : Fin D.size ↦
          D.eval (N + g.val) (by omega) ⊆ Finset.univ.image (blkEmb r)
      have hdisj_act_inact : Disjoint SAct SInact := by
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        exact ((D.mem_inactiveHitGates sepEmb g).mp hg2).2 ((D.mem_activeGates sepEmb g).mp hg1)
      have hblk_disj_sep : ∀ (r : Fin b) (x : Fin N),
          x ∈ Finset.univ.image (blkEmb r) → x ∉ Finset.univ.image sepEmb := by
        intro r x hx hsep
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hsep
        have hv : t.val * (B + 1) = r.val * (B + 1) + 1 + j.val := congrArg Fin.val ht
        have hj := j.isLt
        by_cases htr : t.val ≤ r.val
        · have := Nat.mul_le_mul_right (B + 1) htr; omega
        · have hmul : (r.val + 1) * (B + 1) ≤ t.val * (B + 1) :=
            Nat.mul_le_mul_right (B + 1) (by omega)
          have hring : (r.val + 1) * (B + 1) = r.val * (B + 1) + 1 + B := by ring
          omega
      have hblk_disj_blk : ∀ {r₁ r₂ : Fin b}, r₁ ≠ r₂ →
          Disjoint (Finset.univ.image (blkEmb r₁)) (Finset.univ.image (blkEmb r₂)) := by
        intro r₁ r₂ hne
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨j₂, _, hj2⟩ := Finset.mem_image.mp hx2
        have hv : r₂.val * (B + 1) + 1 + j₂.val = r₁.val * (B + 1) + 1 + j₁.val :=
          congrArg Fin.val hj2
        have hj1lt := j₁.isLt; have hj2lt := j₂.isLt
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hmul : (r₁.val + 1) * (B + 1) ≤ r₂.val * (B + 1) :=
            Nat.mul_le_mul_right (B + 1) (by omega)
          have hring : (r₁.val + 1) * (B + 1) = r₁.val * (B + 1) + 1 + B := by ring
          omega
        · have hmul : (r₂.val + 1) * (B + 1) ≤ r₁.val * (B + 1) :=
            Nat.mul_le_mul_right (B + 1) (by omega)
          have hring : (r₂.val + 1) * (B + 1) = r₂.val * (B + 1) + 1 + B := by ring
          omega
      have hdisj_intra :
          ((Finset.univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint SIntra := by
        intro r₁ _ r₂ _ hne
        change Disjoint (SIntra r₁) (SIntra r₂)
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        obtain ⟨x, hx⟩ := D.eval_nonempty (N + g.val) (by omega)
        exact Finset.disjoint_left.mp (hblk_disj_blk hne)
          ((Finset.mem_filter.mp hg1).2 hx) ((Finset.mem_filter.mp hg2).2 hx)
      have hdisj_cross_intra : Disjoint (SAct ∪ SInact) (Finset.univ.biUnion SIntra) := by
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        obtain ⟨r, _, hgr⟩ := Finset.mem_biUnion.mp hg2
        have hsub := (Finset.mem_filter.mp hgr).2
        have hhit : (preimageFinset sepEmb (D.eval (N + g.val) (by omega))).Nonempty := by
          rcases Finset.mem_union.mp hg1 with ha | hi
          · refine ((D.mem_activeGates sepEmb g).mp ha).1.mono
              (preimageFinset_subset_mono sepEmb ?_)
            rw [D.eval_gate g]; exact Finset.subset_union_left
          · exact ((D.mem_inactiveHitGates sepEmb g).mp hi).1
        obtain ⟨t, ht⟩ := hhit
        rw [mem_preimageFinset] at ht
        exact hblk_disj_sep r (sepEmb t) (hsub ht) (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      have hsum_gates : SAct.card + SInact.card + ∑ r : Fin b, (SIntra r).card ≤ D.size := by
        have h3 : ((SAct ∪ SInact) ∪ Finset.univ.biUnion SIntra).card =
            SAct.card + SInact.card + ∑ r : Fin b, (SIntra r).card := by
          rw [Finset.card_union_of_disjoint hdisj_cross_intra,
            Finset.card_union_of_disjoint hdisj_act_inact, Finset.card_biUnion hdisj_intra]
        rw [← h3]
        exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      have hlb_act : (k + 1) * B * b' ≤ 4 * SAct.card := by
        obtain ⟨D_X, hsz_X, hmap_X⟩ := exists_pullback_unionDAG D sepEmb
        have hcomp_X : D_X.ComputesRangeSet Q_top := by
          intro K hK
          have hq_mem : (leftEnd K, rightEnd K) ∈ Q :=
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨K, hK, rfl⟩))
          obtain ⟨idx, hidx, hev⟩ := hcomp _ hq_mem
          have hpre : preimageFinset sepEmb (D.eval idx hidx) = Finset.Icc K.1 K.2 := by
            rw [hev]; exact hpre_cross K hK
          have hne : (preimageFinset sepEmb (D.eval idx hidx)).Nonempty := by
            rw [hpre]; exact Finset.nonempty_Icc.mpr (le_of_lt (hlt_top K hK))
          obtain ⟨idx', hidx', hev'⟩ := hmap_X idx hidx hne
          exact ⟨idx', hidx', hev'.trans hpre⟩
        rw [← hsz_X]; exact hlb_top D_X hcomp_X
      have hlb_inact : b * B ≤ 2 * SInact.card := by
        let allBlk : Finset (Fin N) :=
          (Finset.univ : Finset (Fin b × Fin B)).image fun p ↦ blkEmb p.1 p.2
        have hall_inj : Function.Injective (fun p : Fin b × Fin B ↦ blkEmb p.1 p.2) := by
          intro p₁ p₂ h
          dsimp only at h
          by_cases hr : p₁.1 = p₂.1
          · rw [hr] at h; exact Prod.ext hr ((blkEmb p₂.1).injective h)
          · exact absurd (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p₂.2))
              (Finset.disjoint_left.mp (hblk_disj_blk hr)
                (Finset.mem_image_of_mem _ (Finset.mem_univ p₁.2)))
        have hall_card : allBlk.card = b * B := by
          rw [Finset.card_image_of_injective _ hall_inj, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
        let imgMin : Finset (Fin N) :=
          SInact.image fun g ↦ (D.eval (N + g.val) (by omega)).min' (D.eval_nonempty _ _)
        let imgMax : Finset (Fin N) :=
          SInact.image fun g ↦ (D.eval (N + g.val) (by omega)).max' (D.eval_nonempty _ _)
        have hall_sub : allBlk ⊆ imgMin ∪ imgMax := by
          intro x hx
          obtain ⟨⟨r, j⟩, _, rfl⟩ := Finset.mem_image.mp hx
          have hx_not_sep : blkEmb r j ∉ Finset.univ.image sepEmb :=
            hblk_disj_sep r (blkEmb r j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          by_cases hjs : j.val < sCnt r
          · obtain ⟨K, hK, hKr⟩ := hblk_cover_lt r j hjs
            have hq_mem : (leftEnd K, rightEnd K) ∈ Q :=
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨K, hK, rfl⟩))
            obtain ⟨idx, hidx, hev⟩ := hcomp _ hq_mem
            have hmax : (D.eval idx hidx).max' (D.eval_nonempty idx hidx) = blkEmb r j := by
              have h1 := Icc_max'_eq (le_of_lt (hQ_lt _ hq_mem))
              rw [← hKr]; simpa only [hev] using h1
            have hhit : (preimageFinset sepEmb (D.eval idx hidx)).Nonempty := by
              rw [hev, hpre_cross K hK]; exact Finset.nonempty_Icc.mpr (le_of_lt (hlt_top K hK))
            obtain ⟨g, hg_inact, hg_max⟩ :=
              exists_inactiveHit_max' D sepEmb hx_not_sep hidx hmax hhit
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨g, (D.mem_inactiveHitGates sepEmb g).mpr hg_inact, hg_max⟩)
          · obtain ⟨K, hK, hKl⟩ := hblk_cover_ge r j (by omega)
            have hq_mem : (leftEnd K, rightEnd K) ∈ Q :=
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨K, hK, rfl⟩))
            obtain ⟨idx, hidx, hev⟩ := hcomp _ hq_mem
            have hmin : (D.eval idx hidx).min' (D.eval_nonempty idx hidx) = blkEmb r j := by
              have h1 := Icc_min'_eq (le_of_lt (hQ_lt _ hq_mem))
              rw [← hKl]; simpa only [hev] using h1
            have hhit : (preimageFinset sepEmb (D.eval idx hidx)).Nonempty := by
              rw [hev, hpre_cross K hK]; exact Finset.nonempty_Icc.mpr (le_of_lt (hlt_top K hK))
            obtain ⟨g, hg_inact, hg_min⟩ :=
              exists_inactiveHit_min' D sepEmb hx_not_sep hidx hmin hhit
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨g, (D.mem_inactiveHitGates sepEmb g).mpr hg_inact, hg_min⟩)
        calc
          b * B = allBlk.card := hall_card.symm
          _ ≤ (imgMin ∪ imgMax).card := Finset.card_le_card hall_sub
          _ ≤ imgMin.card + imgMax.card := Finset.card_union_le _ _
          _ ≤ SInact.card + SInact.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * SInact.card := by omega
      have hlb_intra : b * ((k + 2) * d * B) ≤ 4 * ∑ r : Fin b, (SIntra r).card := by
        have hper : ∀ r : Fin b, (k + 2) * d * B ≤ 4 * (SIntra r).card := by
          intro r
          obtain ⟨D_r, hsz_r, hmap_r⟩ := exists_restrict_unionDAG D (blkEmb r)
          have hcomp_r : D_r.ComputesRangeSet Q_in := by
            intro q₀ hq₀
            have hq_mem : (blkEmb r q₀.1, blkEmb r q₀.2) ∈ Q :=
              Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
                  Finset.mem_image.mpr ⟨q₀, hq₀, rfl⟩⟩))
            obtain ⟨idx, hidx, hev⟩ := hcomp _ hq_mem
            have hsub_img : D.eval idx hidx ⊆ Finset.univ.image (blkEmb r) := by
              intro x hx
              rw [hev, Finset.mem_Icc] at hx
              have hx1 : r.val * (B + 1) + 1 + q₀.1.val ≤ x.val := hx.1
              have hx2 : x.val ≤ r.val * (B + 1) + 1 + q₀.2.val := hx.2
              have hq2lt := q₀.2.isLt
              exact Finset.mem_image.mpr ⟨⟨x.val - (r.val * (B + 1) + 1), by omega⟩,
                Finset.mem_univ _, Fin.ext (by rw [hblk_val]; dsimp; omega)⟩
            obtain ⟨idx', hidx', hev'⟩ := hmap_r idx hidx hsub_img
            refine ⟨idx', hidx', hev'.trans ?_⟩
            rw [hev]; ext t
            rw [mem_preimageFinset, Finset.mem_Icc, Finset.mem_Icc]
            change r.val * (B + 1) + 1 + q₀.1.val ≤ r.val * (B + 1) + 1 + t.val ∧
              r.val * (B + 1) + 1 + t.val ≤ r.val * (B + 1) + 1 + q₀.2.val ↔
              q₀.1.val ≤ t.val ∧ t.val ≤ q₀.2.val
            omega
          rw [← hsz_r]; exact hlb_in D_r hcomp_r
        calc
          b * ((k + 2) * d * B) = ∑ _r : Fin b, (k + 2) * d * B := by simp
          _ ≤ ∑ r : Fin b, 4 * (SIntra r).card := Finset.sum_le_sum fun r _ ↦ hper r
          _ = 4 * ∑ r : Fin b, (SIntra r).card := (Finset.mul_sum _ _ _).symm
      have hcomb : (k + 2) * (d + 1) * (b * B) + b * B + (k + 1) * B ≤ 4 * D.size := by
        have h1 : (k + 1) * B * b' = (k + 1) * b * B + (k + 1) * B := by rw [← hb_succ]; ring
        have h2 : (k + 2) * (d + 1) * (b * B) + b * B + (k + 1) * B =
            ((k + 1) * b * B + (k + 1) * B) + 2 * (b * B) + b * ((k + 2) * d * B) := by ring
        omega
      have hrem : (k + 2) * (d + 1) * (b + 1) ≤ b * B := by
        have h2b : b + 1 ≤ 2 * b := by omega
        have h2k : 2 * (k + 2) * (d + 1) ≤ B :=
          (Nat.mul_le_mul_right (d + 1)
            (Nat.mul_le_mul_right (k + 2) (by decide : 2 ≤ 4))).trans hB_lb
        calc
          (k + 2) * (d + 1) * (b + 1) ≤ (k + 2) * (d + 1) * (2 * b) := Nat.mul_le_mul_left _ h2b
          _ = (2 * (k + 2) * (d + 1)) * b := by ring
          _ ≤ B * b := Nat.mul_le_mul_right b h2k
          _ = b * B := Nat.mul_comm B b
      have hN_split : (k + 2) * (d + 1) * N =
          (k + 2) * (d + 1) * (b * B) + (k + 2) * (d + 1) * (b + 1) := by
        dsimp only [N]; ring
      change (k + 2) * (d + 1) * N ≤ 4 * D.size
      rw [hN_split]
      exact (Nat.add_le_add_left hrem _).trans ((Nat.le_add_right _ _).trans hcomb)

/-! ### Ackermann Upper Bound for `crN` and Asymptotic Packing -/

private theorem four_mul_le_ackermann_two {x : ℕ} (hx : 2 ≤ x) :
    4 * x ≤ Nat.ackermann 2 x := by
  rw [Nat.ackermann_two]
  have hpow : 4 ≤ 2 ^ (x + 1) := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (x + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 4 * (x + 1) ≤ 2 ^ (x + 1) * (x + 1) := Nat.mul_le_mul_right (x + 1) hpow
  omega

private theorem sq_le_ackermann_two {y : ℕ} (hy : 2 ≤ y) :
    y * y ≤ Nat.ackermann 2 y := by
  rw [Nat.ackermann_two]
  have hlt : y < 2 ^ y := Nat.lt_two_pow_self
  have hpow : y ≤ 2 ^ (y + 1) :=
    le_of_lt (lt_trans hlt (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hpos : 1 ≤ 2 ^ (y + 1) := Nat.one_le_pow _ _ (by omega)
  have hmul : y * y ≤ 2 ^ (y + 1) * y := Nat.mul_le_mul_right y hpow
  have hring : 2 ^ (y + 1) * (y + 1) = 2 ^ (y + 1) * y + 2 ^ (y + 1) := by ring
  omega

private theorem iterate_ackermann_mono {m t₁ t₂ a₁ a₂ : ℕ} (ht : t₁ ≤ t₂) (ha : a₁ ≤ a₂) :
    (Nat.ackermann m)^[t₁] a₁ ≤ (Nat.ackermann m)^[t₂] a₂ := by
  have h1 : (Nat.ackermann m)^[t₁] a₁ ≤ (Nat.ackermann m)^[t₁] a₂ :=
    (Nat.ackermann_monotone_right m).iterate t₁ ha
  have h2 : (Nat.ackermann m)^[t₁] a₂ ≤ (Nat.ackermann m)^[t₂] a₂ := by
    obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_comm, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le (fun x ↦ le_of_lt (Nat.lt_ackermann m x)) δ _
  exact h1.trans h2

private theorem crN_le_ackermann :
    ∀ k d : ℕ, crN k d ≤ Nat.ackermann (k + 3) (3 * d + k + 2) := by
  intro k
  induction k with
  | zero =>
    intro d
    simp only [crN]
    have h1 : 4 * max 1 d ≤ 4 * (3 * d + 2) := by
      rcases le_total 1 d with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    exact h1.trans ((four_mul_le_ackermann_two (by omega : 2 ≤ 3 * d + 2)).trans
      (Nat.ackermann_monotone_left _ (by omega)))
  | succ k ihk =>
    have hiter : ∀ d : ℕ, crN (k + 1) d ≤ (Nat.ackermann (k + 3))^[3 * d] (4 * (k + 2)) := by
      intro d
      induction d with
      | zero => simp [crN]
      | succ d ihd =>
        let x := crN (k + 1) d
        have hx_lb : 4 * (k + 2) * (d + 1) ≤ x := four_mul_succ_le_crN_succ k d
        have hx2 : 2 ≤ x := by
          have : 8 ≤ 4 * (k + 2) * (d + 1) := by nlinarith
          omega
        have h3x : 3 * x + k + 2 ≤ Nat.ackermann (k + 3) x := by
          have hkx : k + 2 ≤ x := by nlinarith
          have h4x : 3 * x + k + 2 ≤ 4 * x := by omega
          exact h4x.trans ((four_mul_le_ackermann_two hx2).trans
            (Nat.ackermann_monotone_left x (by omega)))
        have hcr_x : crN k x ≤ (Nat.ackermann (k + 3))^[2] x := by
          calc
            crN k x ≤ Nat.ackermann (k + 3) (3 * x + k + 2) := ihk x
            _ ≤ Nat.ackermann (k + 3) (Nat.ackermann (k + 3) x) :=
                Nat.ackermann_monotone_right (k + 3) h3x
            _ = (Nat.ackermann (k + 3))^[2] x := rfl
        have hcr_ge : 4 * x ≤ crN k x := by
          have := four_mul_le_crN k x
          rwa [max_eq_right (by omega)] at this
        have hstep : crN (k + 1) (d + 1) ≤ (Nat.ackermann (k + 3))^[3] x := by
          have hsq : crN (k + 1) (d + 1) ≤ crN k x * crN k x := by
            rw [crN]
            change (crN k x - 1) * (x + 1) + 1 ≤ crN k x * crN k x
            have h1 : x + 1 ≤ crN k x := by omega
            have h2 : 1 ≤ crN k x := by omega
            calc
              (crN k x - 1) * (x + 1) + 1 ≤ (crN k x - 1) * crN k x + 1 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) 1
              _ ≤ (crN k x - 1) * crN k x + crN k x := Nat.add_le_add_left h2 _
              _ = (crN k x - 1 + 1) * crN k x := by ring
              _ = crN k x * crN k x := by rw [Nat.sub_add_cancel h2]
          have h2y : 2 ≤ crN k x := by omega
          calc
            crN (k + 1) (d + 1) ≤ crN k x * crN k x := hsq
            _ ≤ Nat.ackermann 2 (crN k x) := sq_le_ackermann_two h2y
            _ ≤ Nat.ackermann (k + 3) (crN k x) := Nat.ackermann_monotone_left _ (by omega)
            _ ≤ Nat.ackermann (k + 3) ((Nat.ackermann (k + 3))^[2] x) :=
                Nat.ackermann_monotone_right (k + 3) hcr_x
            _ = (Nat.ackermann (k + 3))^[3] x := rfl
        calc
          crN (k + 1) (d + 1) ≤ (Nat.ackermann (k + 3))^[3] x := hstep
          _ ≤ (Nat.ackermann (k + 3))^[3] ((Nat.ackermann (k + 3))^[3 * d] (4 * (k + 2))) :=
              (Nat.ackermann_monotone_right (k + 3)).iterate 3 ihd
          _ = (Nat.ackermann (k + 3))^[3 * (d + 1)] (4 * (k + 2)) := by
              rw [← Function.iterate_add_apply]; congr 1; omega
    intro d
    have hbase : 4 * (k + 2) ≤ Nat.ackermann (k + 3) (k + 3) := by
      have h1 : 4 * (k + 2) ≤ 4 * (k + 3) := by omega
      exact h1.trans ((four_mul_le_ackermann_two (by omega : 2 ≤ k + 3)).trans
        (Nat.ackermann_monotone_left (k + 3) (by omega)))
    calc
      crN (k + 1) d ≤ (Nat.ackermann (k + 3))^[3 * d] (4 * (k + 2)) := hiter d
      _ ≤ (Nat.ackermann (k + 3))^[3 * d] (Nat.ackermann (k + 3) (k + 3)) :=
          (Nat.ackermann_monotone_right (k + 3)).iterate (3 * d) hbase
      _ = (Nat.ackermann (k + 3))^[3 * d + 1] (k + 3) := by
          rw [← Function.iterate_succ_apply (Nat.ackermann (k + 3)) (3 * d) (k + 3)]
      _ ≤ (Nat.ackermann (k + 3))^[3 * d + (k + 1) + 2 + 1] (3 * d + (k + 1) + 2) :=
          iterate_ackermann_mono (by omega) (by omega)
      _ = Nat.ackermann (k + 4) (3 * d + (k + 1) + 2) := rfl

private theorem crN_one_le_ackermann (k : ℕ) :
    crN k 1 ≤ Nat.ackermann (k + 5) 1 := by
  have h1 : crN k 1 ≤ Nat.ackermann (k + 3) (k + 5) := by
    convert crN_le_ackermann k 1 using 2; omega
  have h2 : k + 5 ≤ Nat.ackermann (k + 4) 1 := by
    have := Nat.add_lt_ackermann (k + 4) (le_refl 1)
    omega
  calc
    crN k 1 ≤ Nat.ackermann (k + 3) (k + 5) := h1
    _ ≤ Nat.ackermann (k + 4) (k + 5) := Nat.ackermann_monotone_left _ (by omega)
    _ ≤ Nat.ackermann (k + 4) (Nat.ackermann (k + 4) 1) := Nat.ackermann_monotone_right (k + 4) h2
    _ = Nat.ackermann (k + 5) 1 := rfl

private theorem eight_mul_succ_le_two_pow : ∀ m : ℕ, 10 ≤ m → 8 * (m + 1) ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.pow_succ]
    omega

/-- **Chazelle–Rosenberg Offline Partial-Sums Lower Bound** (Bernard Chazelle and Burton
Rosenberg, *The complexity of computing partial sums off-line*, Internat. J. Comput. Geom. Appl.
**1** (1991), no. 1, 33–45, `doi:10.1142/S0218195991000049`, Theorem 1): proved unconditionally
under standard Lean axioms with explicit constants `C = 64` and `N₀ = 2`. For every `n ≥ 2`, there
exist `n` contiguous ranges `[l i, r i]` in `Fin n` such that every binary circuit over the free
idempotent commutative semigroup `(Finset (Fin n), ∪)` computing all `n` range unions satisfies
`n * Nat.inverseAckermann n ≤ 64 * binaryComplexity c`. -/
theorem chazelle_rosenberg_range_circuit_lower_bound :
    ∃ C N₀ : ℕ, 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ l r : Fin n → Fin n, (∀ i, l i ≤ r i) ∧
        ∀ c : Circuit prefixSignature n n,
          c.eval (finsetUnionInterp n) (fun j ↦ {j}) = (fun i ↦ Finset.Icc (l i) (r i)) →
          n * Nat.inverseAckermann n ≤ C * binaryComplexity c := by
  refine ⟨64, 2, by omega, fun n hn ↦ ?_⟩
  set a := Nat.inverseAckermann n
  by_cases ha : a < 12
  · obtain ⟨l, r, hlr, hlin⟩ := exists_linear_range_circuit_lower_bound hn
    refine ⟨l, r, hlr, fun c hc ↦ ?_⟩
    have h1 := hlin c hc
    have h2 : n ≤ 2 * (n - 1) := by omega
    have h3 : n * a ≤ 11 * n := by nlinarith
    omega
  · let k := a - 6
    have hk_eq : k + 5 = a - 1 := by omega
    have ha1 : 1 ≤ a - 1 := by omega
    have hnot_le : ¬ (a ≤ a - 1) := by omega
    have hlog_ge : Nat.ackermann (a - 1) 1 ≤ Nat.log 2 n + 1 := by
      have hiff := Nat.inverseAckermann_le_iff (n := n) (k := a - 1) ha1
      by_contra hlt
      exact hnot_le (hiff.mpr (lt_of_not_ge hlt))
    let M := crN k 1
    have hM_pos : 4 ≤ M := by
      have := four_mul_le_crN k 1
      rwa [max_eq_right (le_refl 1)] at this
    have hM_le_log : M ≤ Nat.log 2 n + 1 := by
      calc
        M = crN k 1 := rfl
        _ ≤ Nat.ackermann (k + 5) 1 := crN_one_le_ackermann k
        _ = Nat.ackermann (a - 1) 1 := by rw [hk_eq]
        _ ≤ Nat.log 2 n + 1 := hlog_ge
    have hlog_ge10 : 10 ≤ Nat.log 2 n := by
      have h31 : Nat.ackermann 3 1 ≤ Nat.ackermann (a - 1) 1 :=
        Nat.ackermann_monotone_left 1 (by omega)
      rw [Nat.ackermann_three_one] at h31
      omega
    have h8M_le_n : 8 * M ≤ n := by
      calc
        8 * M ≤ 8 * (Nat.log 2 n + 1) := Nat.mul_le_mul_left 8 hM_le_log
        _ ≤ 2 ^ (Nat.log 2 n) := eight_mul_succ_le_two_pow _ hlog_ge10
        _ ≤ n := Nat.pow_log_le_self 2 (by omega)
    let q := n / (4 * M)
    have hq_mul : q * (4 * M) ≤ n := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le n (4 * M)
    have hq_ge : n ≤ 8 * (q * M) := by
      have hdm : 4 * M * q + n % (4 * M) = n := Nat.div_add_mod n (4 * M)
      have hmod : n % (4 * M) < 4 * M := Nat.mod_lt n (by omega)
      have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
      nlinarith
    obtain ⟨Qk, hQk_lt, hQk_card, _, hQk_lb⟩ := exists_hard_range_family k 1
    let packEmb (j : Fin q) : Fin M ↪ Fin n :=
      ⟨fun x ↦ ⟨j.val * M + x.val, by
        have h1 : (j.val + 1) * M ≤ q * M := Nat.mul_le_mul_right M j.isLt
        have h2 : q * M ≤ n := by nlinarith
        have h3 : (j.val + 1) * M = j.val * M + M := by ring
        have := x.isLt; omega⟩,
       fun x₁ x₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hpack_val : ∀ (j : Fin q) (x : Fin M), (packEmb j x).val = j.val * M + x.val :=
      fun _ _ ↦ rfl
    let QBlock (j : Fin q) : Finset (Fin n × Fin n) :=
      Qk.image fun p ↦ (packEmb j p.1, packEmb j p.2)
    let QAll : Finset (Fin n × Fin n) := Finset.univ.biUnion QBlock
    have hQAll_card : QAll.card ≤ n := by
      calc
        QAll.card ≤ ∑ j : Fin q, (QBlock j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin q, Qk.card := Finset.sum_le_sum fun j _ ↦ Finset.card_image_le
        _ = q * Qk.card := by simp
        _ ≤ q * (4 * 1 * M) := Nat.mul_le_mul_left q hQk_card
        _ = q * (4 * M) := by ring
        _ ≤ n := hq_mul
    let eAll : QAll ≃ Fin QAll.card := QAll.equivFin
    let l : Fin n → Fin n := fun i ↦
      if hi : i.val < QAll.card then ((eAll.symm ⟨i.val, hi⟩).1).1 else ⟨0, by omega⟩
    let r : Fin n → Fin n := fun i ↦
      if hi : i.val < QAll.card then ((eAll.symm ⟨i.val, hi⟩).1).2 else ⟨0, by omega⟩
    have hQAll_lt : ∀ p ∈ QAll, p.1 < p.2 := by
      intro p hp
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hpj
      have hlt : p₀.1.val < p₀.2.val := hQk_lt p₀ hp₀
      change j.val * M + p₀.1.val < j.val * M + p₀.2.val; omega
    refine ⟨l, r, fun i ↦ ?_, fun c hc ↦ ?_⟩
    · dsimp only [l, r]; split_ifs with hi
      · exact le_of_lt (hQAll_lt _ (eAll.symm ⟨i.val, hi⟩).2)
      · exact le_refl _
    · obtain ⟨D, hD_sz, hD_tr⟩ := exists_unionDAG_of_program c.program
      have hD_comp : D.ComputesRangeSet QAll := by
        intro p hp
        let idxQ := eAll ⟨p, hp⟩
        let i : Fin n := ⟨idxQ.val, lt_of_lt_of_le idxQ.isLt hQAll_card⟩
        obtain ⟨w, hw, hev⟩ := hD_tr (c.outputs i)
        have hci : c.program.trace (finsetUnionInterp n) (fun x ↦ {x}) (c.outputs i) =
            Finset.Icc (l i) (r i) := congrFun hc i
        have hli : l i = p.1 := by
          dsimp only [l, i]; simp only [idxQ.isLt, ↓reduceDIte]
          have : (⟨idxQ.val, idxQ.isLt⟩ : Fin QAll.card) = idxQ := rfl
          rw [this, Equiv.symm_apply_apply]
        have hri : r i = p.2 := by
          dsimp only [r, i]; simp only [idxQ.isLt, ↓reduceDIte]
          have : (⟨idxQ.val, idxQ.isLt⟩ : Fin QAll.card) = idxQ := rfl
          rw [this, Equiv.symm_apply_apply]
        rw [hli, hri] at hci
        exact ⟨w, hw, hev.trans hci⟩
      let SBlk (j : Fin q) : Finset (Fin D.size) :=
        Finset.univ.filter fun g : Fin D.size ↦
          D.eval (n + g.val) (by omega) ⊆ Finset.univ.image (packEmb j)
      have hdisj_pack : ∀ {j₁ j₂ : Fin q}, j₁ ≠ j₂ →
          Disjoint (Finset.univ.image (packEmb j₁)) (Finset.univ.image (packEmb j₂)) := by
        intro j₁ j₂ hne
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨x₂, _, hx2⟩ := Finset.mem_image.mp hx2
        have hv : j₂.val * M + x₂.val = j₁.val * M + x₁.val := congrArg Fin.val hx2
        have hx1lt := x₁.isLt; have hx2lt := x₂.isLt
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have h1 : (j₁.val + 1) * M ≤ j₂.val * M := Nat.mul_le_mul_right M (by omega)
          have h2 : (j₁.val + 1) * M = j₁.val * M + M := by ring
          omega
        · have h1 : (j₂.val + 1) * M ≤ j₁.val * M := Nat.mul_le_mul_right M (by omega)
          have h2 : (j₂.val + 1) * M = j₂.val * M + M := by ring
          omega
      have hdisj_SBlk : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint SBlk := by
        intro j₁ _ j₂ _ hne
        change Disjoint (SBlk j₁) (SBlk j₂)
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        obtain ⟨x, hx⟩ := D.eval_nonempty (n + g.val) (by omega)
        exact Finset.disjoint_left.mp (hdisj_pack hne)
          ((Finset.mem_filter.mp hg1).2 hx) ((Finset.mem_filter.mp hg2).2 hx)
      have hsum_le : ∑ j : Fin q, (SBlk j).card ≤ D.size := by
        rw [← Finset.card_biUnion hdisj_SBlk]
        exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      have hper : ∀ j : Fin q, (k + 1) * 1 * M ≤ 4 * (SBlk j).card := by
        intro j
        obtain ⟨D_j, hsz_j, hmap_j⟩ := exists_restrict_unionDAG D (packEmb j)
        have hcomp_j : D_j.ComputesRangeSet Qk := by
          intro p₀ hp₀
          have hp_mem : (packEmb j p₀.1, packEmb j p₀.2) ∈ QAll :=
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨p₀, hp₀, rfl⟩⟩
          obtain ⟨idx, hidx, hev⟩ := hD_comp _ hp_mem
          have hsub_img : D.eval idx hidx ⊆ Finset.univ.image (packEmb j) := by
            intro x hx
            rw [hev, Finset.mem_Icc] at hx
            have hx1 : j.val * M + p₀.1.val ≤ x.val := hx.1
            have hx2 : x.val ≤ j.val * M + p₀.2.val := hx.2
            have hp2lt := p₀.2.isLt
            exact Finset.mem_image.mpr ⟨⟨x.val - j.val * M, by omega⟩, Finset.mem_univ _,
              Fin.ext (by rw [hpack_val]; dsimp; omega)⟩
          obtain ⟨idx', hidx', hev'⟩ := hmap_j idx hidx hsub_img
          refine ⟨idx', hidx', hev'.trans ?_⟩
          rw [hev]; ext t
          rw [mem_preimageFinset, Finset.mem_Icc, Finset.mem_Icc]
          change j.val * M + p₀.1.val ≤ j.val * M + t.val ∧
            j.val * M + t.val ≤ j.val * M + p₀.2.val ↔ p₀.1.val ≤ t.val ∧ t.val ≤ p₀.2.val
          omega
        rw [← hsz_j]; exact hQk_lb D_j hcomp_j
      have htot : q * ((k + 1) * M) ≤ 4 * D.size := by
        calc
          q * ((k + 1) * M) = ∑ _j : Fin q, (k + 1) * 1 * M := by simp
          _ ≤ ∑ j : Fin q, 4 * (SBlk j).card := Finset.sum_le_sum fun j _ ↦ hper j
          _ = 4 * ∑ j : Fin q, (SBlk j).card := (Finset.mul_sum _ _ _).symm
          _ ≤ 4 * D.size := Nat.mul_le_mul_left 4 hsum_le
      have ha_le : a ≤ 2 * (k + 1) := by omega
      have hbc : D.size = binaryComplexity c := hD_sz
      calc
        n * a ≤ (8 * (q * M)) * (2 * (k + 1)) := Nat.mul_le_mul hq_ge ha_le
        _ = 16 * (q * ((k + 1) * M)) := by ring
        _ ≤ 16 * (4 * D.size) := Nat.mul_le_mul_left 16 htot
        _ = 64 * binaryComplexity c := by rw [hbc]; ring

/-- Circuit-size form of the Chazelle–Rosenberg lower bound: since `binaryComplexity c ≤ c.size`,
the same `Ω(n * Nat.inverseAckermann n)` lower bound holds for total gate count `c.size`. -/
theorem chazelle_rosenberg_range_circuit_size_lower_bound :
    ∃ C N₀ : ℕ, 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ l r : Fin n → Fin n, (∀ i, l i ≤ r i) ∧
        ∀ c : Circuit prefixSignature n n,
          c.eval (finsetUnionInterp n) (fun j ↦ {j}) = (fun i ↦ Finset.Icc (l i) (r i)) →
          n * Nat.inverseAckermann n ≤ C * c.size := by
  obtain ⟨C, N₀, hC, h⟩ := chazelle_rosenberg_range_circuit_lower_bound
  refine ⟨C, N₀, hC, fun n hn ↦ ?_⟩
  obtain ⟨l, r, hlr, hlb⟩ := h n hn
  refine ⟨l, r, hlr, fun c hc ↦
    (hlb c hc).trans (Nat.mul_le_mul_left C (binaryComplexity_le_size c))⟩

end ChazelleRosenbergProof

end PaperLib.Computability.Circuit
