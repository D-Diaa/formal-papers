module

public import PaperLib.Computability.Circuit.ThresholdCircuit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Carry-Save Depth Reduction and `TC0 ⊆ NC1`

This module formalizes balanced $O(\log m)$-depth binary reduction trees (`balancedTree`,
`conjFormula`, `disjFormula`), a 3-to-2 carry-save adder tree with ripple-carry addition and
bitwise threshold comparison (`Formula.atLeastFormula`), $O(\mathrm{depth} \cdot \log
\mathrm{totalSize})$ threshold-circuit unfolding (`ThresholdGate.toFormula`,
`ThresholdCircuit.toFormula`), the inclusion $\mathrm{TC}^0 \subseteq \mathrm{NC}^1$
(`Computability.inNC1_of_inTC0`), and explicit `AND` (`PaperLib.BooleanFunction.andBool`) and
`PARITY` (`BooleanFunction.parity`) membership witnesses under standard Lean axioms.

## Main declarations

- `BooleanCircuit.Formula.balancedTree`, `BooleanCircuit.Formula.conjFormula`,
  `BooleanCircuit.Formula.disjFormula`, `BooleanCircuit.Formula.xor2Formula`: balanced binary
  formula trees and $O(\log |fs|)$-depth conjunction and disjunction evaluation.
- `BooleanCircuit.Formula.atLeastFormula`, `BooleanCircuit.Formula.eval_atLeastFormula`,
  `BooleanCircuit.Formula.depth_atLeastFormula_le`: $O(\log |fs|)$-depth carry-save threshold
  formula and exact correctness/depth bounds.
- `BooleanCircuit.ThresholdGate.toFormula`, `BooleanCircuit.ThresholdCircuit.unfoldGate`,
  `BooleanCircuit.ThresholdCircuit.unfoldWire`, `BooleanCircuit.ThresholdCircuit.toFormula`,
  `BooleanCircuit.ThresholdCircuit.eval_toFormula`,
  `BooleanCircuit.ThresholdCircuit.depth_toFormula_le`: unfolding threshold circuits to
  formulas of depth $O(C.\mathrm{depth} \cdot \log C.\mathrm{totalSize})$.
- `Computability.inNC1_of_inTC0`, `Computability.tc0EqNC1_iff_inTC0_of_inNC1`,
  `Computability.inNC1_andBool`, `Computability.inTC0_parity`, `Computability.inNC1_parity`:
  $\mathrm{TC}^0 \subseteq \mathrm{NC}^1$, `TC0 = NC1` reduction, and explicit `AND` and
  `PARITY` membership witnesses.
-/

public section

namespace BooleanCircuit

private lemma foldr_max_le_iff {ns : List ℕ} {d : ℕ} :
    ns.foldr max 0 ≤ d ↔ ∀ n ∈ ns, n ≤ d := by
  induction ns with | nil => simp | cons _ _ ih => simp [ih, max_le_iff]

private lemma le_foldr_max_of_mem {ns : List ℕ} {n : ℕ} (hn : n ∈ ns) : n ≤ ns.foldr max 0 :=
  foldr_max_le_iff.mp le_rfl n hn

private lemma foldr_max_replicate_zero (n : ℕ) : (List.replicate n 0).foldr max 0 = 0 := by
  induction n with | zero => rfl | succ _ ih => rw [List.replicate_succ, List.foldr_cons, ih]; rfl

namespace Formula

/-! ### Balanced Formula Trees and $O(\log m)$-Depth Carry-Save Threshold Evaluation -/

section BalancedAndCarrySave

variable {α : Type*}

private def pairStep (op : Formula α → Formula α → Formula α) :
    List (Formula α) → List (Formula α)
  | [] => [] | [x] => [x] | x :: y :: rest => op x y :: pairStep op rest

private lemma pairStep_len (op : Formula α → Formula α → Formula α) :
    ∀ gs : List (Formula α), (pairStep op gs).length ≤ (gs.length + 1) / 2
  | [] => by simp [pairStep] | [x] => by simp [pairStep]
  | x :: y :: rest => by
    have := pairStep_len op rest; simp only [pairStep, List.length_cons]; omega

private lemma length_iterate_pairStep_le (op : Formula α → Formula α → Formula α) :
    ∀ (k : ℕ) (fs : List (Formula α)), fs.length ≤ 2 ^ k → ((pairStep op)^[k] fs).length ≤ 1
  | 0, fs, h => by simpa using h
  | k + 1, fs, h => by
    rw [Function.iterate_succ_apply]; have := pairStep_len op fs
    exact length_iterate_pairStep_le op k _ (by rw [pow_succ] at h; omega)

private lemma pairStep_dep (op : Formula α → Formula α → Formula α) (d : ℕ)
    (hop : ∀ x y, (op x y).depth ≤ max x.depth y.depth + d) : ∀ gs : List (Formula α),
      ((pairStep op gs).map depth).foldr max 0 ≤ (gs.map depth).foldr max 0 + d
  | [] => by simp [pairStep] | [x] => by simp [pairStep]
  | x :: y :: rest => by
    have ih := pairStep_dep op d hop rest; have := hop x y
    simp only [pairStep, List.map_cons, List.foldr_cons] at ih ⊢; omega

private lemma depth_iterate_pairStep_le (op : Formula α → Formula α → Formula α) (d : ℕ)
    (hop : ∀ x y, (op x y).depth ≤ max x.depth y.depth + d) : ∀ (k : ℕ) (fs : List (Formula α)),
      (((pairStep op)^[k] fs).map depth).foldr max 0 ≤ (fs.map depth).foldr max 0 + k * d
  | 0, _ => by simp
  | k + 1, fs => by
    rw [Function.iterate_succ_apply]
    have := pairStep_dep op d hop fs
    have := depth_iterate_pairStep_le op d hop k (pairStep op fs)
    rw [Nat.add_mul, one_mul]; omega

private lemma pairStep_eval (op : Formula α → Formula α → Formula α) (bop : Bool → Bool → Bool)
    (e : Bool) (hass : ∀ a b c, bop (bop a b) c = bop a (bop b c)) (v : α → Bool)
    (hop : ∀ φ₁ φ₂, (op φ₁ φ₂).eval v = bop (φ₁.eval v) (φ₂.eval v)) :
    ∀ gs : List (Formula α), ((pairStep op gs).map (fun φ ↦ φ.eval v)).foldr bop e =
      (gs.map (fun φ ↦ φ.eval v)).foldr bop e
  | [] | [x] => rfl
  | x :: y :: rest => by
    simp only [pairStep, List.map_cons, List.foldr_cons, hop,
      pairStep_eval op bop e hass v hop rest, hass]

private lemma foldr_eval_iterate_pairStep (op : Formula α → Formula α → Formula α)
    (bop : Bool → Bool → Bool) (e : Bool) (hass : ∀ a b c, bop (bop a b) c = bop a (bop b c))
    (v : α → Bool) (hop : ∀ φ₁ φ₂, (op φ₁ φ₂).eval v = bop (φ₁.eval v) (φ₂.eval v)) :
    ∀ (k : ℕ) (fs : List (Formula α)),
      (((pairStep op)^[k] fs).map (fun φ ↦ φ.eval v)).foldr bop e =
        (fs.map (fun φ ↦ φ.eval v)).foldr bop e
  | 0, _ => rfl
  | k + 1, fs => by
    rw [Function.iterate_succ_apply']
    exact (pairStep_eval op bop e hass v hop _).trans
      (foldr_eval_iterate_pairStep op bop e hass v hop k fs)

/-- Balanced binary reduction tree of depth $O(\log |fs|)$ folding `fs` with associative `op`. -/
def balancedTree (op : Formula α → Formula α → Formula α) (idF : Formula α)
    (fs : List (Formula α)) : Formula α :=
  match (pairStep op)^[Nat.clog 2 fs.length] fs with | [] => idF | x :: _ => x

/-- Balanced reduction tree preserves `foldr` evaluation of any associative Boolean operator. -/
lemma eval_balancedTree (op : Formula α → Formula α → Formula α) (idF : Formula α)
    (bop : Bool → Bool → Bool) (e : Bool) (hass : ∀ a b c, bop (bop a b) c = bop a (bop b c))
    (hrid : ∀ b, bop b e = b) (v : α → Bool) (hid : idF.eval v = e)
    (hop : ∀ φ₁ φ₂, (op φ₁ φ₂).eval v = bop (φ₁.eval v) (φ₂.eval v)) (fs : List (Formula α)) :
    (balancedTree op idF fs).eval v = (fs.map (fun φ ↦ φ.eval v)).foldr bop e := by
  have hlen :=
    length_iterate_pairStep_le op (Nat.clog 2 fs.length) fs (Nat.le_pow_clog (by decide) _)
  rw [← foldr_eval_iterate_pairStep op bop e hass v hop (Nat.clog 2 fs.length) fs]
  simp only [balancedTree]
  match hr : (pairStep op)^[Nat.clog 2 fs.length] fs with
  | [] => simpa using hid | [x] => simp [hrid] | x :: y :: zs => rw [hr] at hlen; simp at hlen

/-- Depth of `balancedTree op idF fs` is at most
`max idF.depth ((fs.map depth).foldr max 0) + d * Nat.clog 2 fs.length`. -/
lemma depth_balancedTree_le (op : Formula α → Formula α → Formula α) (idF : Formula α) (d : ℕ)
    (hop : ∀ x y, (op x y).depth ≤ max x.depth y.depth + d) (fs : List (Formula α)) :
    (balancedTree op idF fs).depth ≤
      max idF.depth ((fs.map depth).foldr max 0) + d * Nat.clog 2 fs.length := by
  have hd := depth_iterate_pairStep_le op d hop (Nat.clog 2 fs.length) fs
  simp only [balancedTree]
  cases hr : (pairStep op)^[Nat.clog 2 fs.length] fs with
  | nil => exact le_add_of_le_left (le_max_left _ _)
  | cons x xs =>
    dsimp only; rw [hr] at hd; simp only [List.map_cons, List.foldr_cons] at hd
    rw [Nat.mul_comm d]; omega

/-- Balanced conjunction formula $\bigwedge_{\varphi \in fs} \varphi$. -/
def conjFormula (fs : List (Formula α)) : Formula α := balancedTree .inf .top fs

/-- Evaluating `conjFormula fs` gives `fs.all (fun φ ↦ φ.eval v)`. -/
@[simp, grind =] lemma eval_conjFormula (fs : List (Formula α)) (v : α → Bool) :
    (conjFormula fs).eval v = fs.all (fun φ ↦ φ.eval v) := by
  have hf : ∀ bs : List Bool, bs.foldr (· && ·) true = bs.all id := fun bs ↦ by
    induction bs <;> simp [*]
  rw [conjFormula, eval_balancedTree .inf .top (· && ·) true Bool.and_assoc Bool.and_true v
    (by simp) (fun _ _ ↦ by simp), hf, List.all_map]; rfl

/-- Depth of `conjFormula fs` is bounded by
`(fs.map depth).foldr max 0 + Nat.clog 2 fs.length`. -/
lemma depth_conjFormula_le (fs : List (Formula α)) :
    (conjFormula fs).depth ≤ (fs.map depth).foldr max 0 + Nat.clog 2 fs.length := by
  simpa [conjFormula, depth_top] using depth_balancedTree_le .inf .top 1 (fun x y ↦ by simp) fs

/-- Balanced disjunction formula $\bigvee_{\varphi \in fs} \varphi$. -/
def disjFormula (fs : List (Formula α)) : Formula α := balancedTree .sup .bot fs

/-- Evaluating `disjFormula fs` gives `fs.any (fun φ ↦ φ.eval v)`. -/
@[simp, grind =] lemma eval_disjFormula (fs : List (Formula α)) (v : α → Bool) :
    (disjFormula fs).eval v = fs.any (fun φ ↦ φ.eval v) := by
  have hf : ∀ bs : List Bool, bs.foldr (· || ·) false = bs.any id := fun bs ↦ by
    induction bs <;> simp [*]
  rw [disjFormula, eval_balancedTree .sup .bot (· || ·) false Bool.or_assoc Bool.or_false v
    (by simp) (fun _ _ ↦ by simp), hf, List.any_map]; rfl

/-- Depth of `disjFormula fs` is bounded by
`(fs.map depth).foldr max 0 + Nat.clog 2 fs.length`. -/
lemma depth_disjFormula_le (fs : List (Formula α)) :
    (disjFormula fs).depth ≤ (fs.map depth).foldr max 0 + Nat.clog 2 fs.length := by
  simpa [disjFormula, depth_bot] using depth_balancedTree_le .sup .bot 1 (fun x y ↦ by simp) fs

/-- Two-input De Morgan exclusive-OR formula. -/
def xor2Formula (φ ψ : Formula α) : Formula α := (φ.inf ψ.compl).sup (φ.compl.inf ψ)

/-- Evaluating `xor2Formula φ ψ` computes `xor (φ.eval v) (ψ.eval v)`. -/
@[simp, grind =] lemma eval_xor2Formula (φ ψ : Formula α) (v : α → Bool) :
    (xor2Formula φ ψ).eval v = xor (φ.eval v) (ψ.eval v) := by
  simp only [xor2Formula, eval_sup, eval_inf, eval_compl]
  cases φ.eval v <;> cases ψ.eval v <;> rfl

/-- Depth of `xor2Formula φ ψ` is at most `max φ.depth ψ.depth + 3`. -/
lemma depth_xor2Formula_le (φ ψ : Formula α) :
    (xor2Formula φ ψ).depth ≤ max φ.depth ψ.depth + 3 := by
  simp only [xor2Formula, depth_sup, depth_inf, depth_compl]; omega

private def xor3Formula (a b c : Formula α) : Formula α := xor2Formula (xor2Formula a b) c

private def maj3Formula (a b c : Formula α) : Formula α := ((a.inf b).sup (a.inf c)).sup (b.inf c)

private lemma eval_xor3Formula (a b c : Formula α) (v : α → Bool) :
    (xor3Formula a b c).eval v = xor (xor (a.eval v) (b.eval v)) (c.eval v) := by
  simp [xor3Formula]

private lemma eval_maj3Formula (a b c : Formula α) (v : α → Bool) :
    (maj3Formula a b c).eval v =
      decide (2 ≤ (a.eval v).toNat + (b.eval v).toNat + (c.eval v).toNat) := by
  simp only [maj3Formula, eval_sup, eval_inf]
  cases a.eval v <;> cases b.eval v <;> cases c.eval v <;> rfl

private lemma depth_xor3Formula_le (a b c : Formula α) :
    (xor3Formula a b c).depth ≤ max (max a.depth b.depth) c.depth + 6 := by
  have := depth_xor2Formula_le a b; have := depth_xor2Formula_le (xor2Formula a b) c
  dsimp only [xor3Formula] at *; omega

private lemma depth_maj3Formula_le (a b c : Formula α) :
    (maj3Formula a b c).depth ≤ max (max a.depth b.depth) c.depth + 3 := by
  simp only [maj3Formula, depth_sup, depth_inf]; omega

private lemma xor3_add_two_mul_maj3 (a b c : Bool) :
    (xor (xor a b) c).toNat + 2 * (decide (2 ≤ a.toNat + b.toNat + c.toNat)).toNat =
      a.toNat + b.toNat + c.toNat := by cases a <;> cases b <;> cases c <;> decide

private def bitListVal (v : α → Bool) : List (Formula α) → ℕ
  | [] => 0 | b :: bs => (b.eval v).toNat + 2 * bitListVal v bs

private lemma bitListVal_eq_headD_tail (v : α → Bool) (bs : List (Formula α)) :
    bitListVal v bs = ((bs.headD .bot).eval v).toNat + 2 * bitListVal v bs.tail := by
  cases bs <;> simp [bitListVal]

private def vecDepth (bs : List (Formula α)) : ℕ := (bs.map depth).foldr max 0

private lemma vecDepth_nil : vecDepth ([] : List (Formula α)) = 0 := rfl

private lemma vecDepth_cons (x : Formula α) (xs : List (Formula α)) :
    vecDepth (x :: xs) = max x.depth (vecDepth xs) := rfl

private lemma depth_headD_le_vecDepth (bs : List (Formula α)) :
    (bs.headD .bot).depth ≤ vecDepth bs := by cases bs <;> simp [vecDepth_nil, vecDepth_cons]

private lemma vecDepth_tail_le (bs : List (Formula α)) : vecDepth bs.tail ≤ vecDepth bs := by
  cases bs <;> simp [vecDepth_cons]

private def faAux : ℕ → List (Formula α) → List (Formula α) → List (Formula α) →
    List (Formula α) × List (Formula α)
  | 0, _, _, _ => ([], [])
  | n + 1, a, b, c => let p := faAux n a.tail b.tail c.tail
    (xor3Formula (a.headD .bot) (b.headD .bot) (c.headD .bot) :: p.1,
      maj3Formula (a.headD .bot) (b.headD .bot) (c.headD .bot) :: p.2)

private lemma faAux_spec :
    ∀ (n : ℕ) (a b c : List (Formula α)), a.length ≤ n → b.length ≤ n → c.length ≤ n →
      (∀ v, bitListVal v (faAux n a b c).1 + 2 * bitListVal v (faAux n a b c).2 =
        bitListVal v a + bitListVal v b + bitListVal v c) ∧
      (faAux n a b c).1.length = n ∧ (faAux n a b c).2.length = n ∧
      vecDepth (faAux n a b c).1 ≤ max (vecDepth a) (max (vecDepth b) (vecDepth c)) + 6 ∧
      vecDepth (faAux n a b c).2 ≤ max (vecDepth a) (max (vecDepth b) (vecDepth c)) + 3
  | 0, a, b, c, ha, hb, hc => by
    cases a <;> cases b <;> cases c <;> simp_all [faAux, bitListVal, vecDepth_nil]
  | n + 1, a, b, c, ha, hb, hc => by
    have hat : a.tail.length ≤ n := by cases a <;> simp at ha ⊢; omega
    have hbt : b.tail.length ≤ n := by cases b <;> simp at hb ⊢; omega
    have hct : c.tail.length ≤ n := by cases c <;> simp at hc ⊢; omega
    obtain ⟨ihv, ihl₁, ihl₂, ihd₁, ihd₂⟩ := faAux_spec n a.tail b.tail c.tail hat hbt hct
    have ha₀ := depth_headD_le_vecDepth a; have hb₀ := depth_headD_le_vecDepth b
    have hc₀ := depth_headD_le_vecDepth c; have htx := vecDepth_tail_le a
    have hty := vecDepth_tail_le b; have htz := vecDepth_tail_le c
    have hx := depth_xor3Formula_le (a.headD .bot) (b.headD .bot) (c.headD .bot)
    have hm := depth_maj3Formula_le (a.headD .bot) (b.headD .bot) (c.headD .bot)
    refine ⟨fun v ↦ ?_, by simp [faAux, ihl₁], by simp [faAux, ihl₂], ?_, ?_⟩
    · have := ihv v; have := xor3_add_two_mul_maj3 ((a.headD .bot).eval v)
        ((b.headD .bot).eval v) ((c.headD .bot).eval v)
      simp only [faAux, bitListVal, eval_xor3Formula, eval_maj3Formula]
      rw [bitListVal_eq_headD_tail v a, bitListVal_eq_headD_tail v b,
        bitListVal_eq_headD_tail v c]
      omega
    · simp only [faAux]; rw [vecDepth_cons]; omega
    · simp only [faAux]; rw [vecDepth_cons]; omega

private def faPair (a b c : List (Formula α)) : List (Formula α) × List (Formula α) :=
  let p := faAux (max a.length (max b.length c.length)) a b c; (p.1, .bot :: p.2)

private lemma faPair_spec (a b c : List (Formula α)) :
    (∀ v, bitListVal v (faPair a b c).1 + bitListVal v (faPair a b c).2 =
      bitListVal v a + bitListVal v b + bitListVal v c) ∧
    (faPair a b c).1.length ≤ max a.length (max b.length c.length) + 1 ∧
    (faPair a b c).2.length ≤ max a.length (max b.length c.length) + 1 ∧
    vecDepth (faPair a b c).1 ≤ max (vecDepth a) (max (vecDepth b) (vecDepth c)) + 6 ∧
    vecDepth (faPair a b c).2 ≤ max (vecDepth a) (max (vecDepth b) (vecDepth c)) + 6 := by
  obtain ⟨hv, hl₁, hl₂, hd₁, _⟩ := faAux_spec (max a.length (max b.length c.length)) a b c
    (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨fun v ↦ by simpa [faPair, bitListVal] using hv v,
    by simp [faPair, hl₁], by simp [faPair, hl₂], hd₁, ?_⟩
  simp only [faPair]; rw [vecDepth_cons, depth_bot]; omega

private def vecsDepth (vs : List (List (Formula α))) : ℕ := (vs.map vecDepth).foldr max 0

private def vecsMaxLen (vs : List (List (Formula α))) : ℕ := (vs.map List.length).foldr max 0

private def vecsVal (v : α → Bool) (vs : List (List (Formula α))) : ℕ :=
  (vs.map (bitListVal v)).sum

private def csaRound : List (List (Formula α)) → List (List (Formula α))
  | a :: b :: c :: rest => let p := faPair a b c; p.1 :: p.2 :: csaRound rest | xs => xs

private lemma csaRound_spec (xs : List (List (Formula α))) :
    (∀ v, vecsVal v (csaRound xs) = vecsVal v xs) ∧
    vecsDepth (csaRound xs) ≤ vecsDepth xs + 6 ∧ vecsMaxLen (csaRound xs) ≤ vecsMaxLen xs + 1 ∧
    (xs.length ≤ 2 → (csaRound xs).length = xs.length) ∧
    3 * ((csaRound xs).length - 2) ≤ 2 * (xs.length - 2) := by
  match xs with
  | [] | [a] | [a, b] => simp [csaRound, vecsVal]
  | a :: b :: c :: rest =>
    obtain ⟨ihv, ihd, ihl, ihle, ihb⟩ := csaRound_spec rest
    obtain ⟨hv, hl₁, hl₂, hd₁, hd₂⟩ := faPair_spec a b c
    refine ⟨fun v ↦ ?_, ?_, ?_, fun h ↦ by simp at h, ?_⟩
    · have := ihv v; have := hv v; simp [csaRound, vecsVal] at *; omega
    · simp only [csaRound, vecsDepth, List.map_cons, List.foldr_cons] at ihd ⊢; omega
    · simp only [csaRound, vecsMaxLen, List.map_cons, List.foldr_cons] at ihl ⊢; omega
    · simp only [csaRound, List.length_cons] at ihb ⊢
      by_cases hr : rest.length ≤ 2 <;> [have := ihle hr; skip] <;> omega

private lemma length_iterate_csaRound_le :
    ∀ (k : ℕ) (xs : List (List (Formula α))),
      xs.length ≤ 2 ^ k + 1 → (csaRound^[2 * k] xs).length ≤ 2
  | 0, xs, h => by simpa using h
  | k + 1, xs, h => by
    rw [Nat.mul_add, mul_one, Function.iterate_add_apply]
    have h₁ := (csaRound_spec xs).2.2.2.2; have h₂ := (csaRound_spec (csaRound xs)).2.2.2.2
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    change (csaRound^[2 * k] (csaRound (csaRound xs))).length ≤ 2
    rw [pow_succ'] at h; exact length_iterate_csaRound_le k _ (by omega)

private def rippleAux : ℕ → List (Formula α) → List (Formula α) → Formula α → List (Formula α)
  | 0, _, _, c => [c]
  | n + 1, a, b, c => xor3Formula (a.headD .bot) (b.headD .bot) c ::
      rippleAux n a.tail b.tail (maj3Formula (a.headD .bot) (b.headD .bot) c)

private lemma rippleAux_spec :
    ∀ (n : ℕ) (a b : List (Formula α)) (c : Formula α) (D r : ℕ),
      (a.length ≤ n → b.length ≤ n → ∀ v,
        bitListVal v (rippleAux n a b c) = bitListVal v a + bitListVal v b + (c.eval v).toNat) ∧
      (rippleAux n a b c).length = n + 1 ∧
      (vecDepth a ≤ D → vecDepth b ≤ D → c.depth ≤ D + r →
        vecDepth (rippleAux n a b c) ≤ D + r + 3 * n + 6)
  | 0, a, b, c, D, r =>
    ⟨fun ha hb v ↦ by cases a <;> cases b <;> simp_all [rippleAux, bitListVal],
      rfl, fun _ _ hc ↦ by simp only [rippleAux]; rw [vecDepth_cons, vecDepth_nil]; omega⟩
  | n + 1, a, b, c, D, r => by
    have hat : a.length ≤ n + 1 → a.tail.length ≤ n := fun h ↦ by cases a <;> simp at h ⊢; omega
    have hbt : b.length ≤ n + 1 → b.tail.length ≤ n := fun h ↦ by cases b <;> simp at h ⊢; omega
    obtain ⟨ihv, ihl, ihd⟩ :=
      rippleAux_spec n a.tail b.tail (maj3Formula (a.headD .bot) (b.headD .bot) c) D (r + 3)
    refine ⟨fun ha hb v ↦ ?_, by simp only [rippleAux, List.length_cons, ihl], fun ha hb hc ↦ ?_⟩
    · have hv := ihv (hat ha) (hbt hb) v; rw [eval_maj3Formula] at hv
      have := xor3_add_two_mul_maj3 ((a.headD .bot).eval v) ((b.headD .bot).eval v) (c.eval v)
      simp only [rippleAux, bitListVal, eval_xor3Formula]
      rw [bitListVal_eq_headD_tail v a, bitListVal_eq_headD_tail v b]; omega
    · have ha₀ := le_trans (depth_headD_le_vecDepth a) ha
      have hb₀ := le_trans (depth_headD_le_vecDepth b) hb
      have hm := depth_maj3Formula_le (a.headD .bot) (b.headD .bot) c
      have hx := depth_xor3Formula_le (a.headD .bot) (b.headD .bot) c
      have := ihd (le_trans (vecDepth_tail_le a) ha) (le_trans (vecDepth_tail_le b) hb) (by omega)
      simp only [rippleAux]; rw [vecDepth_cons]; omega

private def geConstFormula : List (Formula α) → ℕ → Formula α
  | [], θ => if θ = 0 then .top else .bot
  | b :: bs, θ => if θ % 2 = 0 then geConstFormula bs (θ / 2)
    else (b.inf (geConstFormula bs (θ / 2))).sup (geConstFormula bs (θ / 2 + 1))

private lemma geConstFormula_spec (bs : List (Formula α)) (θ D : ℕ) :
    (∀ v, (geConstFormula bs θ).eval v = decide (θ ≤ bitListVal v bs)) ∧
      (vecDepth bs ≤ D → (geConstFormula bs θ).depth ≤ D + 2 * bs.length) := by
  induction bs generalizing θ with
  | nil => exact ⟨fun v ↦ by by_cases hθ : θ = 0 <;> simp [geConstFormula, hθ, bitListVal],
      fun _ ↦ by simp only [geConstFormula]; split_ifs <;> simp⟩
  | cons b bs ih =>
    have ih₁ := ih (θ / 2); have ih₂ := ih (θ / 2 + 1)
    refine ⟨fun v ↦ ?_, fun hD ↦ ?_⟩
    · simp only [geConstFormula, bitListVal]; by_cases hpar : θ % 2 = 0
      · simp only [hpar, ↓reduceIte, ih₁.1]; apply Bool.eq_iff_iff.mpr
        by_cases hb : b.eval v = true <;> [simp [hb]; simp [Bool.eq_false_iff.mpr hb]] <;> omega
      · simp only [hpar, ↓reduceIte, eval_sup, eval_inf, ih₁.1, ih₂.1]; apply Bool.eq_iff_iff.mpr
        by_cases hb : b.eval v = true <;> [simp [hb]; simp [Bool.eq_false_iff.mpr hb]] <;> omega
    · rw [vecDepth_cons] at hD; have hd₁ := ih₁.2 (by omega); have hd₂ := ih₂.2 (by omega)
      simp only [geConstFormula, List.length_cons]; split_ifs
      · omega
      · simp only [depth_sup, depth_inf]; omega

/-- Balanced $O(\log |fs|)$-depth De Morgan formula deciding $\theta \le \sum_{\varphi \in fs}
\varphi$ via a 3-to-2 carry-save reduction tree, ripple-carry addition, and bitwise comparison. -/
def atLeastFormula (θ : ℕ) (fs : List (Formula α)) : Formula α :=
  let reduced := csaRound^[2 * Nat.clog 2 fs.length] (fs.map (fun φ ↦ [φ]))
  let sumBits := match reduced with
    | [] => [] | [a] => a | a :: b :: _ => rippleAux (max a.length b.length) a b .bot
  geConstFormula sumBits θ

private lemma vecsVal_map_singleton (v : α → Bool) (fs : List (Formula α)) :
    vecsVal v (fs.map (fun φ ↦ [φ])) = fs.countP (fun φ ↦ φ.eval v) := by
  induction fs with | nil => rfl | cons φ fs ih =>
    rw [List.map_cons, vecsVal, List.map_cons, List.sum_cons, List.countP_cons]
    change bitListVal v [φ] + vecsVal v (fs.map fun φ ↦ [φ]) = _
    rw [ih]; cases h : φ.eval v <;> simp [bitListVal, h]; omega

/-- Evaluating `atLeastFormula θ fs` yields `decide (θ ≤ fs.countP (fun φ ↦ φ.eval v))`. -/
@[simp, grind =] lemma eval_atLeastFormula (θ : ℕ) (fs : List (Formula α)) (v : α → Bool) :
    (atLeastFormula θ fs).eval v = decide (θ ≤ fs.countP (fun φ ↦ φ.eval v)) := by
  let init := fs.map (fun φ ↦ [φ]); let t := 2 * Nat.clog 2 fs.length
  have hred : vecsVal v (csaRound^[t] init) = vecsVal v init := by
    induction t with
    | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', (csaRound_spec _).1, ih]
  have hlen : (csaRound^[t] init).length ≤ 2 := length_iterate_csaRound_le (Nat.clog 2 fs.length)
    init (by simpa [init] using Nat.le_add_right_of_le (Nat.le_pow_clog (by decide) fs.length))
  have hsum : bitListVal v (match csaRound^[t] init with
      | [] => [] | [a] => a | a :: b :: _ => rippleAux (max a.length b.length) a b .bot) =
      vecsVal v (csaRound^[t] init) := by
    match hr : csaRound^[t] init with
    | [] => rfl
    | [a] => simp [vecsVal]
    | [a, b] =>
      simpa [vecsVal] using
        (rippleAux_spec (max a.length b.length) a b .bot 0 0).1 (le_max_left _ _)
          (le_max_right _ _) v
    | a :: b :: c :: rest => rw [hr] at hlen; simp at hlen
  rw [atLeastFormula, (geConstFormula_spec _ θ 0).1, hsum, hred, vecsVal_map_singleton]

/-- Depth of `atLeastFormula θ fs` is bounded by
`(fs.map depth).foldr max 0 + 22 * Nat.clog 2 (fs.length + 2) + 13`. -/
lemma depth_atLeastFormula_le (θ : ℕ) (fs : List (Formula α)) :
    (atLeastFormula θ fs).depth ≤
      (fs.map depth).foldr max 0 + 22 * Nat.clog 2 (fs.length + 2) + 13 := by
  let init := fs.map (fun φ ↦ [φ]); let k := Nat.clog 2 fs.length; let t := 2 * k
  have hinit_dep : vecsDepth init ≤ (fs.map depth).foldr max 0 :=
    foldr_max_le_iff.mpr fun d hd ↦ by
      rcases List.mem_map.mp hd with ⟨_, hbs, rfl⟩
      rcases List.mem_map.mp hbs with ⟨φ, hφ, rfl⟩
      have := le_foldr_max_of_mem (ns := fs.map depth) (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
      rw [vecDepth_cons, vecDepth_nil]; omega
  have hinit_len : vecsMaxLen init ≤ 1 := foldr_max_le_iff.mpr fun l hl ↦ by
    rcases List.mem_map.mp hl with ⟨_, hbs, rfl⟩
    rcases List.mem_map.mp hbs with ⟨_, _, rfl⟩; simp
  have hred : ∀ r, vecsDepth (csaRound^[r] init) ≤ vecsDepth init + 6 * r ∧
      vecsMaxLen (csaRound^[r] init) ≤ vecsMaxLen init + r := fun r ↦ by
    induction r with | zero => simp | succ r ih =>
      rw [Function.iterate_succ_apply']
      have := csaRound_spec (csaRound^[r] init); constructor <;> omega
  have hD : vecsDepth (csaRound^[t] init) ≤ (fs.map depth).foldr max 0 + 12 * k := by
    have := (hred t).1; omega
  have hL : vecsMaxLen (csaRound^[t] init) ≤ 1 + 2 * k := by have := (hred t).2; omega
  have hclog : k ≤ Nat.clog 2 (fs.length + 2) := Nat.clog_mono_right 2 (Nat.le_add_right _ _)
  have hmem : ∀ x ∈ csaRound^[t] init,
      vecDepth x ≤ (fs.map depth).foldr max 0 + 12 * k ∧ x.length ≤ 1 + 2 * k := fun x hx ↦
    ⟨le_trans (le_foldr_max_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)) hD,
     le_trans (le_foldr_max_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)) hL⟩
  let sumBits := match csaRound^[t] init with
    | [] => [] | [a] => a | a :: b :: _ => rippleAux (max a.length b.length) a b .bot
  have hsb : vecDepth sumBits ≤ (fs.map depth).foldr max 0 + 18 * k + 9 ∧
      sumBits.length ≤ 2 + 2 * k := by
    cases hr : csaRound^[t] init with
    | nil => simp [sumBits, hr, vecDepth_nil]
    | cons a tl =>
      obtain ⟨ha_d, ha_l⟩ := hmem a (hr ▸ List.mem_cons_self)
      cases tl with
      | nil => simp [sumBits, hr]; omega
      | cons b rest =>
        obtain ⟨hb_d, hb_l⟩ := hmem b (hr ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hs := rippleAux_spec (max a.length b.length) a b .bot
          ((fs.map depth).foldr max 0 + 12 * k) 0
        have := hs.2.2 ha_d hb_d (by simp); have := hs.2.1
        simp only [sumBits, hr]; constructor <;> omega
  have hge := (geConstFormula_spec sumBits θ ((fs.map depth).foldr max 0 + 18 * k + 9)).2 hsb.1
  change (geConstFormula sumBits θ).depth ≤ _; omega

end BalancedAndCarrySave

end Formula

/-! ### Unfolding Threshold Circuits into $O(\mathrm{depth} \cdot \log \mathrm{totalSize})$
Formulas -/

namespace ThresholdGate

/-- Unfolds a stage-$k$ threshold gate into a De Morgan formula given unfolded prior formulas. -/
def toFormula {α : Type*} {k : ℕ} (g : ThresholdGate α k) (prev : Fin k → Formula α) :
    Formula α := match g with
  | .compl w => (w.unfoldVal prev).compl
  | .atLeast θ ws => Formula.atLeastFormula θ (ws.map (Wire.unfoldVal prev))

/-- Evaluating `g.toFormula prev` agrees with `g.evalVal` on evaluated prior formulas. -/
@[simp, grind =] lemma eval_toFormula {α : Type*} {k : ℕ} (g : ThresholdGate α k)
    (prev : Fin k → Formula α) (v : α → Bool) :
    (g.toFormula prev).eval v = g.evalVal v (fun j ↦ (prev j).eval v) := by
  cases g <;> simp [toFormula, List.countP_map, Function.comp_def]

/-- Depth bound for `g.toFormula prev` in terms of `g.wires` and `g.arity`. -/
lemma depth_toFormula_le {α : Type*} {k : ℕ} (g : ThresholdGate α k) (prev : Fin k → Formula α)
    {B : ℕ} (hB : 22 * Nat.clog 2 (g.arity + 2) + 13 ≤ B) :
    (g.toFormula prev).depth ≤
      (g.wires.map (Wire.depthVal (fun j ↦ (prev j).depth))).foldr max 0 + B := by
  cases g with
  | compl w => simp [toFormula, wires_def]; omega
  | atLeast θ ws =>
    have h₁ := Formula.depth_atLeastFormula_le θ (ws.map (Wire.unfoldVal prev))
    have hmap : (ws.map (Wire.unfoldVal prev)).map Formula.depth =
        ws.map (Wire.depthVal (fun j ↦ (prev j).depth)) := by simp [Function.comp_def]
    rw [hmap, List.length_map] at h₁; simp only [arity_atLeast] at hB
    simp only [toFormula, wires_def]; omega

end ThresholdGate

namespace ThresholdCircuit

section ToFormula

variable {α : Type*}

/-- Recursively unfolds internal gate $k \in \mathrm{Fin}\, C.\mathrm{size}$ into a formula. -/
def unfoldGate (C : ThresholdCircuit α) (k : Fin C.size) : Formula α :=
  (C.gates k).toFormula (fun j : Fin k.val ↦ C.unfoldGate ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Explicit unfolding equation for `ThresholdCircuit.unfoldGate`. -/
lemma unfoldGate_eq (C : ThresholdCircuit α) (k : Fin C.size) : C.unfoldGate k =
    (C.gates k).toFormula
      (fun j : Fin k.val ↦ C.unfoldGate ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by rw [unfoldGate]

/-- Unfolds a stage-$k$ wire $w$ in $C$ into a De Morgan formula. -/
def unfoldWire (C : ThresholdCircuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) : Formula α :=
  w.unfoldVal (fun j : Fin k ↦ C.unfoldGate ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

/-- Compiles $C$ into an equivalent formula of depth
$O(C.\mathrm{depth} \cdot \log C.\mathrm{totalSize})$. -/
def toFormula (C : ThresholdCircuit α) : Formula α := C.unfoldWire le_rfl C.output

/-- Each unfolded gate formula `C.unfoldGate k` evaluates identically to `C.gateVal v k`. -/
@[simp, grind =] lemma eval_unfoldGate (C : ThresholdCircuit α) (k : Fin C.size) (v : α → Bool) :
    (C.unfoldGate k).eval v = C.gateVal v k := by
  induction hn : k.val using Nat.strongRecOn generalizing k with | ind n ih =>
    subst hn; rw [unfoldGate_eq, gateVal_eq, ThresholdGate.eval_toFormula]
    congr 1; ext j; exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

/-- `C.toFormula` evaluates identically to `C.eval`. -/
@[simp, grind =] lemma eval_toFormula (C : ThresholdCircuit α) (v : α → Bool) :
    C.toFormula.eval v = C.eval v := by
  rw [toFormula, unfoldWire, Wire.eval_unfoldVal, eval_def, wireVal_def]
  congr 1; ext j; exact C.eval_unfoldGate j v

private lemma wire_depthVal_mul_le {k : ℕ} (f g : Fin k → ℕ) (B : ℕ)
    (h : ∀ j, f j ≤ g j * B) (w : Wire α k) : w.depthVal f ≤ w.depthVal g * B := by
  cases w with | const b => cases b <;> simp | input _ => simp | gate j => simp [h j]

/-- Depth of `C.unfoldGate k` is bounded by
`C.gateDepth k * (22 * Nat.clog 2 (C.totalSize + 2) + 13)`. -/
lemma depth_unfoldGate_le (C : ThresholdCircuit α) (k : Fin C.size) :
    (C.unfoldGate k).depth ≤ C.gateDepth k * (22 * Nat.clog 2 (C.totalSize + 2) + 13) := by
  let B := 22 * Nat.clog 2 (C.totalSize + 2) + 13
  induction hn : k.val using Nat.strongRecOn generalizing k with | ind n ih =>
    subst hn
    have hprev : ∀ j : Fin k.val,
        (C.unfoldGate ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).depth ≤
          C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ * B := fun j ↦
      ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl
    have hB : 22 * Nat.clog 2 ((C.gates k).arity + 2) + 13 ≤ B := by
      have := Nat.clog_mono_right 2 (Nat.add_le_add_right (C.arity_le_totalSize k) 2); omega
    have hgate := (C.gates k).depth_toFormula_le
      (fun j : Fin k.val ↦ C.unfoldGate ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) hB
    have hfold : ((C.gates k).wires.map (Wire.depthVal
        (fun j ↦ (C.unfoldGate ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).depth))).foldr max 0 ≤
        ((C.gates k).wires.map (Wire.depthVal
          (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩))).foldr max 0 *
          B := foldr_max_le_iff.mpr fun d hd ↦ by
      rcases List.mem_map.mp hd with ⟨w, hw, rfl⟩
      exact le_trans (wire_depthVal_mul_le _ _ B hprev w)
        (Nat.mul_le_mul_right B (le_foldr_max_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩)))
    have hgd : C.gateDepth k = ((C.gates k).wires.map (Wire.depthVal
        (fun j : Fin k.val ↦ C.gateDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩))).foldr max 0 +
        1 := by rw [gateDepth_eq, ThresholdGate.depthVal_eq_foldr]
    rw [unfoldGate_eq, hgd, Nat.add_mul, one_mul]
    exact le_trans hgate (Nat.add_le_add_right hfold B)

/-- `C.toFormula` has depth at most `C.depth * (22 * Nat.clog 2 (C.totalSize + 2) + 13)`. -/
lemma depth_toFormula_le (C : ThresholdCircuit α) :
    C.toFormula.depth ≤ C.depth * (22 * Nat.clog 2 (C.totalSize + 2) + 13) := by
  rw [toFormula, unfoldWire, Wire.depth_unfoldVal, depth_def, wireDepth_def]
  exact wire_depthVal_mul_le _ _ _ (fun j ↦ C.depth_unfoldGate_le j) C.output

end ToFormula

end ThresholdCircuit

end BooleanCircuit

/-! ### $\mathrm{TC}^0 \subseteq \mathrm{NC}^1$ and `PARITY` Witnesses -/

namespace Computability

open BooleanCircuit

private lemma add_two_le_pow_add_two (s n c : ℕ) (hs : s ≤ (n + 2) ^ c) :
    s + 2 ≤ (n + 2) ^ (c + 2) := by
  have h1 : 1 ≤ (n + 2) ^ c := Nat.one_le_pow _ _ (by omega)
  have hsq : 3 ≤ (n + 2) ^ 2 := by
    rw [sq]; exact le_trans (by decide : 3 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega))
  calc s + 2 ≤ (n + 2) ^ c + 2 := Nat.add_le_add_right hs 2
    _ ≤ 3 * (n + 2) ^ c := by omega
    _ ≤ (n + 2) ^ 2 * (n + 2) ^ c := Nat.mul_le_mul_right _ hsq
    _ = (n + 2) ^ (c + 2) := by rw [← pow_add, add_comm 2 c]

/-- Fundamental complexity-class inclusion $\mathrm{TC}^0 \subseteq \mathrm{NC}^1$. -/
theorem inNC1_of_inTC0 (L : (n : ℕ) → (Fin n → Bool) → Bool) (hL : InTC0 L) :
    BooleanCircuit.InNC1 L := by
  rcases inTC0_iff.mp hL with ⟨d, c, C, hdep, hsz, heval⟩
  refine inNC1_of_depth_le_clog (22 * d * (c + 2)) (13 * d) (fun n ↦ (C n).toFormula)
    (fun n ↦ ?_) (fun n x ↦ by simp [heval n x])
  have hclog : Nat.clog 2 ((C n).totalSize + 2) ≤ (c + 2) * Nat.clog 2 (n + 2) := by
    refine le_trans (Nat.clog_mono_right 2 (add_two_le_pow_add_two _ n c (hsz n)))
      (Nat.clog_le_of_le_pow ?_)
    rw [Nat.mul_comm (c + 2), pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) (n + 2)) (c + 2)
  calc (C n).toFormula.depth
    _ ≤ (C n).depth * (22 * Nat.clog 2 ((C n).totalSize + 2) + 13) := (C n).depth_toFormula_le
    _ ≤ d * (22 * ((c + 2) * Nat.clog 2 (n + 2)) + 13) :=
      Nat.mul_le_mul (hdep n) (Nat.add_le_add_right (Nat.mul_le_mul_left 22 hclog) 13)
    _ = 22 * d * (c + 2) * Nat.clog 2 (n + 2) + 13 * d := by ring

/-- `TC0EqNC1` holds iff every `BooleanCircuit.InNC1` language lies in `TC0`. -/
lemma tc0EqNC1_iff_inTC0_of_inNC1 : TC0EqNC1 ↔ ∀ L, BooleanCircuit.InNC1 L → InTC0 L := by
  rw [tc0EqNC1_iff]; exact ⟨fun h L hL ↦ (h L).mpr hL, fun h L ↦ ⟨inNC1_of_inTC0 L, h L⟩⟩

/-- Canonical conjunction family `PaperLib.BooleanFunction.andBool` lies in
`BooleanCircuit.InNC1`. -/
lemma inNC1_andBool :
    BooleanCircuit.InNC1 (fun n ↦ PaperLib.BooleanFunction.andBool (ι := Fin n)) :=
  inNC1_of_inTC0 _ inTC0_andBool

private lemma parity_eq_decide_countP (n : ℕ) (x : Fin n → Bool) :
    BooleanFunction.parity x = decide ((List.finRange n).countP x % 2 = 1) := by
  rw [BooleanFunction.parity_def, BooleanFunction.boolSupport_def]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card =
      (List.finRange n).countP x := by
    rw [List.countP_eq_length_filter, ← Finset.length_toList]
    have hperm : (Finset.univ.filter (fun i : Fin n ↦ x i = true)).toList.Perm
        ((List.finRange n).filter (fun i : Fin n ↦ x i = true)) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        ((List.nodup_finRange n).filter _)).mpr fun i ↦ ?_
      simp
    exact hperm.length_eq
  rw [hcard]

private def exactCountCircuit (n r : ℕ) : ThresholdCircuit (Fin n) where
  size := 4
  gates k :=
    if hk0 : k.val = 0 then .atLeast r ((List.finRange n).map .input)
    else if hk1 : k.val = 1 then .atLeast (r + 1) ((List.finRange n).map .input)
    else if hk2 : k.val = 2 then .compl (.gate ⟨1, by have := k.isLt; omega⟩)
    else .conj [.gate ⟨0, by have := k.isLt; omega⟩, .gate ⟨2, by have := k.isLt; omega⟩]
  output := .gate ⟨3, by decide⟩

private lemma exactCountCircuit_size (n r : ℕ) : (exactCountCircuit n r).size = 4 := rfl

private lemma exactCountCircuit_spec (n r : ℕ) :
    (exactCountCircuit n r).depth ≤ 3 ∧ (exactCountCircuit n r).totalSize ≤ 2 * n + 7 ∧
      ∀ x, (exactCountCircuit n r).eval x = decide ((List.finRange n).countP x = r) := by
  have g0 : (exactCountCircuit n r).gates ⟨0, by rw [exactCountCircuit_size]; decide⟩ =
      .atLeast r ((List.finRange n).map .input) := by simp [exactCountCircuit]
  have g1 : (exactCountCircuit n r).gates ⟨1, by rw [exactCountCircuit_size]; decide⟩ =
      .atLeast (r + 1) ((List.finRange n).map .input) := by simp [exactCountCircuit]
  have g2 : (exactCountCircuit n r).gates ⟨2, by rw [exactCountCircuit_size]; decide⟩ =
      .compl (.gate ⟨1, by simp⟩) := by simp [exactCountCircuit]
  have g3 : (exactCountCircuit n r).gates ⟨3, by rw [exactCountCircuit_size]; decide⟩ =
      .conj [.gate ⟨0, by simp⟩, .gate ⟨2, by simp⟩] := by simp [exactCountCircuit]
  have h0d :
      (exactCountCircuit n r).gateDepth ⟨0, by rw [exactCountCircuit_size]; decide⟩ = 1 := by
    rw [ThresholdCircuit.gateDepth_eq, g0]; simp [Function.comp_def, foldr_max_replicate_zero]
  have h1d :
      (exactCountCircuit n r).gateDepth ⟨1, by rw [exactCountCircuit_size]; decide⟩ = 1 := by
    rw [ThresholdCircuit.gateDepth_eq, g1]; simp [Function.comp_def, foldr_max_replicate_zero]
  have h2d :
      (exactCountCircuit n r).gateDepth ⟨2, by rw [exactCountCircuit_size]; decide⟩ = 2 := by
    rw [ThresholdCircuit.gateDepth_eq, g2]; simp [h1d]
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [ThresholdCircuit.depth_def,
      show (exactCountCircuit n r).output =
        .gate ⟨3, by rw [exactCountCircuit_size]; decide⟩ from rfl,
      ThresholdCircuit.wireDepth_gate, ThresholdCircuit.gateDepth_eq, g3]
    simp [ThresholdGate.depthVal_conj, h0d, h2d]
  · rw [ThresholdCircuit.totalSize_def, ThresholdCircuit.wireCount_def]
    change 4 + ∑ k : Fin 4, ((exactCountCircuit n r).gates k).arity ≤ 2 * n + 7
    rw [Fin.sum_univ_four]
    have har : ∀ k : Fin 4, ((exactCountCircuit n r).gates k).arity ≤
        if k.val < 2 then n else if k.val = 2 then 1 else 2 := fun k ↦ by
      fin_cases k <;> simp [exactCountCircuit]
    have := har 0; have := har 1; have := har 2; have := har 3; simp at *; omega
  · have h0v : (exactCountCircuit n r).gateVal x ⟨0, by rw [exactCountCircuit_size]; decide⟩ =
        decide (r ≤ (List.finRange n).countP x) := by
      rw [ThresholdCircuit.gateVal_eq, g0]; simp [List.countP_map, Function.comp_def]
    have h1v : (exactCountCircuit n r).gateVal x ⟨1, by rw [exactCountCircuit_size]; decide⟩ =
        decide (r + 1 ≤ (List.finRange n).countP x) := by
      rw [ThresholdCircuit.gateVal_eq, g1]; simp [List.countP_map, Function.comp_def]
    have h2v : (exactCountCircuit n r).gateVal x ⟨2, by rw [exactCountCircuit_size]; decide⟩ =
        !decide (r + 1 ≤ (List.finRange n).countP x) := by
      rw [ThresholdCircuit.gateVal_eq, g2]; simp [h1v]
    rw [ThresholdCircuit.eval_def,
      show (exactCountCircuit n r).output =
        .gate ⟨3, by rw [exactCountCircuit_size]; decide⟩ from rfl,
      ThresholdCircuit.wireVal_gate, ThresholdCircuit.gateVal_eq, g3]
    simp only [ThresholdGate.evalVal_conj, List.all_cons, List.all_nil, Bool.and_true,
      Wire.evalVal_gate]
    change ((exactCountCircuit n r).gateVal x ⟨0, by rw [exactCountCircuit_size]; decide⟩ &&
      (exactCountCircuit n r).gateVal x ⟨2, by rw [exactCountCircuit_size]; decide⟩) = _
    rw [h0v, h2v]; apply Bool.eq_iff_iff.mpr; simp; omega

private def disjAllCircuit (m : ℕ) : ThresholdCircuit (Fin m) :=
  ⟨1, fun _ ↦ .disj ((List.finRange m).map .input), .gate ⟨0, Nat.zero_lt_one⟩⟩

private lemma disjAllCircuit_size (m : ℕ) : (disjAllCircuit m).size = 1 := rfl

/-- Canonical parity family `BooleanFunction.parity` lies in `InTC0` via constant-depth
composition of exact-count gates. -/
lemma inTC0_parity : InTC0 (fun n ↦ BooleanFunction.parity (ι := Fin n)) := by
  have hdisj : ∀ (m : ℕ), (disjAllCircuit m).depth ≤ 1 ∧ (disjAllCircuit m).totalSize ≤ m + 1 ∧
      ∀ (y : Fin m → Bool), (disjAllCircuit m).eval y = (List.finRange m).any y := fun m ↦ by
    refine ⟨?_, ?_, fun y ↦ ?_⟩
    · rw [ThresholdCircuit.depth_def,
        show (disjAllCircuit m).output = .gate ⟨0, by rw [disjAllCircuit_size]; decide⟩ from rfl,
        ThresholdCircuit.wireDepth_gate, ThresholdCircuit.gateDepth_eq]
      simp [disjAllCircuit, Function.comp_def, foldr_max_replicate_zero]
    · rw [ThresholdCircuit.totalSize_def, ThresholdCircuit.wireCount_def]
      change 1 + ∑ _ : Fin 1, _ ≤ m + 1; rw [Fin.sum_univ_one]; simp [disjAllCircuit]; omega
    · rw [ThresholdCircuit.eval_def,
        show (disjAllCircuit m).output = .gate ⟨0, by rw [disjAllCircuit_size]; decide⟩ from rfl,
        ThresholdCircuit.wireVal_gate, ThresholdCircuit.gateVal_eq]
      simp [disjAllCircuit, List.any_map, Function.comp_def]
  have hcomp := InTC0.compose_fin (fun n ↦ n + 1) 1 (fun n ↦ by simp)
    (fun n ↦ disjAllCircuit (n + 1)) 1 1 (fun n ↦ (hdisj (n + 1)).1)
    (fun n ↦ by simpa [pow_one] using (hdisj (n + 1)).2.1)
    (fun n r ↦ if r.val % 2 = 1 then exactCountCircuit n r.val else ThresholdCircuit.const false)
    3 3 (fun n r ↦ by split_ifs <;> [exact (exactCountCircuit_spec n r.val).1; simp])
    (fun n r ↦ by
      split_ifs
      · have hs := (exactCountCircuit_spec n r.val).2.1
        have h4 : 4 ≤ (n + 2) ^ 2 := by
          rw [sq]; exact le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega))
        calc (exactCountCircuit n r.val).totalSize ≤ 2 * n + 7 := hs
          _ ≤ 4 * (n + 2) := by omega
          _ ≤ (n + 2) ^ 2 * (n + 2) := Nat.mul_le_mul_right _ h4
          _ = (n + 2) ^ 3 := by rw [← pow_succ]
      · simp)
  have heq : (fun n x ↦ (disjAllCircuit (n + 1)).eval (fun r ↦
      (if r.val % 2 = 1 then exactCountCircuit n r.val
        else ThresholdCircuit.const false).eval x)) =
      (fun n ↦ BooleanFunction.parity (ι := Fin n)) := by
    ext n x; rw [(hdisj (n + 1)).2.2, parity_eq_decide_countP]
    apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_finRange, true_and,
      decide_eq_true_eq]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hodd ↦ ?_⟩
    · by_cases hodd : r.val % 2 = 1
      · simp only [hodd, ↓reduceIte, (exactCountCircuit_spec n r.val).2.2,
          decide_eq_true_eq] at hr
        omega
      · simp [hodd] at hr
    · have hcnt : (List.finRange n).countP x < n + 1 := by
        have := List.countP_le_length (p := x) (l := List.finRange n); simp at this; omega
      refine ⟨⟨(List.finRange n).countP x, hcnt⟩, ?_⟩
      simp [hodd, (exactCountCircuit_spec n _).2.2]
  rwa [heq] at hcomp

/-- Canonical parity family `BooleanFunction.parity` lies in `BooleanCircuit.InNC1` via
`inNC1_of_inTC0` (matching `BooleanCircuit.parity_in_nc1`). -/
lemma inNC1_parity : BooleanCircuit.InNC1 (fun n ↦ BooleanFunction.parity (ι := Fin n)) :=
  inNC1_of_inTC0 _ inTC0_parity

end Computability
