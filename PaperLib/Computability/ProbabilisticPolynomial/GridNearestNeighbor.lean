module

public import PaperLib.Computability.ProbabilisticPolynomial.BatchNearestNeighbor

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isometric Unary Thermometer Embedding and Subquadratic Batch $\ell_1$ Nearest Neighbors

This module establishes the exact isometry of the unary thermometer map from the discrete grid
$(\{0, 1, \dots, m\}^d, \|\cdot\|_1)$ into the Hamming cube $(\{0, 1\}^{d m}, H)$ and lifts the
subquadratic randomized multi-output circuit upper bound for Batch Hamming Nearest Neighbors to
exact Batch $\ell_1$ Nearest Neighbors on binary-encoded grid batches.

## Main declarations

- `Computability.l1GridDist` and `Computability.unaryThermometer`: exact $\ell_1$ grid distance on
  $\{0, 1, \dots, m\}^d$ and the unary thermometer map into $\{0, 1\}^{d m}$.
- `Computability.hammingCubeDist_unaryThermometer`: exact isometry
  $H(\mathrm{unaryThermometer}(x), \mathrm{unaryThermometer}(y)) = \|x - y\|_1$.
- `Computability.l1CoordBits`, `Computability.hornerBitsEquiv`, `Computability.decodeL1Coord`,
  `Computability.encodeL1Coord`, `Computability.decodeL1Batch`, `Computability.encodeL1Batch`, and
  `Computability.decodeL1Batch_encodeL1Batch`: binary wire representation of grid batches and exact
  right-inverse surjectivity onto $(\{0, \dots, m\}^d)^n \times (\{0, \dots, m\}^d)^n$.
- `Computability.l1MinDist`, `Computability.batchL1MinDistOneHot`,
  `Computability.shannonTruthCircuit`, `Computability.l1ToUnaryBatchCircuit`, and
  `Computability.exists_pure_subquadratic_batchL1NearestNeighbor`: deterministic binary-to-unary
  preprocessing circuit and subquadratic
  $\lfloor n^{2 - 1 / (U_{\ell_1} m c \log^2(m c))} \rfloor_+$ randomized multi-output circuit
  complexity for Batch $\ell_1$ Nearest Neighbors.
-/

@[expose] public section

namespace Computability

/-- Exact $\ell_1$ grid distance $\sum_{r \in \mathrm{Fin}\ d} |x_r - y_r|$ on
$\{0, 1, \dots, m\}^d$. -/
def l1GridDist {d m : ℕ} (x y : Fin d → Fin (m + 1)) : ℕ :=
  ∑ r : Fin d, Int.natAbs ((x r : ℤ) - (y r : ℤ))

/-- Definitional unfolding of `Computability.l1GridDist`. -/
lemma l1GridDist_def {d m : ℕ} (x y : Fin d → Fin (m + 1)) :
    l1GridDist x y = ∑ r : Fin d, Int.natAbs ((x r : ℤ) - (y r : ℤ)) := rfl

/-- Unary thermometer embedding $\{0, 1, \dots, m\}^d \to \{0, 1\}^{d m}$ sending coordinate `r`
and threshold `t : Fin m` to `decide (t.val < (x r).val)`. -/
def unaryThermometer {d m : ℕ} (x : Fin d → Fin (m + 1)) : Fin (d * m) → Bool :=
  fun idx ↦
    let rt := (finProdFinEquiv (m := d) (n := m)).symm idx
    decide (rt.2.val < (x rt.1).val)

private lemma card_thermometer_diff {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    ((Finset.univ : Finset (Fin m)).filter fun t : Fin m ↦
      decide (t.val < a) ≠ decide (t.val < b)).card = b - a := by
  have heq : ((Finset.univ : Finset (Fin m)).filter fun t : Fin m ↦
        decide (t.val < a) ≠ decide (t.val < b)).map ⟨Fin.val, Fin.val_injective⟩ =
      Finset.Ico a b := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_Ico]
    constructor
    · rintro ⟨t, hne, rfl⟩
      by_cases hta : t.val < a
      · have htb : t.val < b := lt_of_lt_of_le hta hab
        simp [hta, htb] at hne
      · by_cases htb : t.val < b
        · exact ⟨by omega, htb⟩
        · simp [hta, htb] at hne
    · rintro ⟨hak, hkb⟩
      refine ⟨⟨k, lt_of_lt_of_le hkb hb⟩, ?_, rfl⟩
      have hna : ¬ k < a := by omega
      simp [hna, hkb]
  have hcard := congrArg Finset.card heq
  rw [Finset.card_map, Nat.card_Ico] at hcard
  exact hcard

/-- Exact isometry of `unaryThermometer`: for all $x, y \in \{0, \dots, m\}^d$, the Hamming
distance between `unaryThermometer x` and `unaryThermometer y` in $\{0, 1\}^{d m}$ equals
`l1GridDist x y`. -/
theorem hammingCubeDist_unaryThermometer {d m : ℕ} (x y : Fin d → Fin (m + 1)) :
    hammingCubeDist (unaryThermometer x) (unaryThermometer y) = l1GridDist x y := by
  rw [hammingCubeDist_eq_card_filter, Finset.card_filter]
  let eqDM : Fin d × Fin m ≃ Fin (d * m) := finProdFinEquiv
  rw [← Equiv.sum_comp eqDM]
  simp only [unaryThermometer, eqDM, Equiv.symm_apply_apply, Fintype.sum_prod_type, l1GridDist]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.card_filter]
  rcases le_total (x r).val (y r).val with hle | hge
  · rw [card_thermometer_diff hle (Nat.le_of_lt_succ (y r).isLt)]
    omega
  · have hsymm : ((Finset.univ : Finset (Fin m)).filter fun t : Fin m ↦
        decide (t.val < (x r).val) ≠ decide (t.val < (y r).val)) =
        ((Finset.univ : Finset (Fin m)).filter fun t : Fin m ↦
          decide (t.val < (y r).val) ≠ decide (t.val < (x r).val)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
    rw [hsymm, card_thermometer_diff hge (Nat.le_of_lt_succ (x r).isLt)]
    omega

/-- Bit-width `Nat.log 2 (m + 1) + 1` used for binary encoding of entries in `{0, 1, ..., m}`. -/
def l1CoordBits (m : ℕ) : ℕ :=
  Nat.log 2 (m + 1) + 1

/-- Definitional unfolding of `Computability.l1CoordBits`. -/
lemma l1CoordBits_def (m : ℕ) :
    l1CoordBits m = Nat.log 2 (m + 1) + 1 := rfl

/-- Canonical bijection `(Fin B → Bool) ≃ Fin (2 ^ B)` induced by `hornerCoinVal B`. -/
noncomputable def hornerBitsEquiv (B : ℕ) : (Fin B → Bool) ≃ Fin (2 ^ B) :=
  Equiv.ofBijective (fun c ↦ ⟨hornerCoinVal B c, hornerCoinVal_lt B c⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hornerCoinVal_injective B (congrArg Fin.val h), by simp⟩)

/-- The underlying natural-number value of `hornerBitsEquiv B c` is `hornerCoinVal B c`. -/
@[simp]
lemma val_hornerBitsEquiv_apply (B : ℕ) (c : Fin B → Bool) :
    (hornerBitsEquiv B c).val = hornerCoinVal B c := rfl

/-- Clamped binary decoder `(Fin (l1CoordBits m) → Bool) → Fin (m + 1)`. -/
def decodeL1Coord (m : ℕ) (bits : Fin (l1CoordBits m) → Bool) : Fin (m + 1) :=
  ⟨min (hornerCoinVal (l1CoordBits m) bits) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Canonical binary encoder `Fin (m + 1) → (Fin (l1CoordBits m) → Bool)` right-inverse to
`decodeL1Coord m`. -/
noncomputable def encodeL1Coord (m : ℕ) (x : Fin (m + 1)) : Fin (l1CoordBits m) → Bool :=
  (hornerBitsEquiv (l1CoordBits m)).symm
    ⟨x.val, lt_trans x.isLt (by
      rw [l1CoordBits_def]
      exact Nat.lt_pow_succ_log_self (by norm_num) (m + 1))⟩

/-- Right-inverse law: `decodeL1Coord m (encodeL1Coord m x) = x` for every `x : Fin (m + 1)`. -/
@[simp]
theorem decodeL1Coord_encodeL1Coord (m : ℕ) (x : Fin (m + 1)) :
    decodeL1Coord m (encodeL1Coord m x) = x := by
  apply Fin.ext
  dsimp only [decodeL1Coord, encodeL1Coord]
  have hlt : x.val < 2 ^ l1CoordBits m :=
    lt_trans x.isLt (by rw [l1CoordBits_def]; exact Nat.lt_pow_succ_log_self (by norm_num) (m + 1))
  have hval := congrArg Fin.val ((hornerBitsEquiv (l1CoordBits m)).apply_symm_apply ⟨x.val, hlt⟩)
  rw [val_hornerBitsEquiv_apply] at hval
  rw [hval, Nat.min_eq_left (Nat.le_of_lt_succ x.isLt)]

/-- Decodes a Boolean wire assignment on `BlockVar n n (d * l1CoordBits m)` into `(D, Q)` in
`({0, ..., m}^d)^n × ({0, ..., m}^d)^n`. -/
def decodeL1Batch (n d m : ℕ) (z : BlockVar n n (d * l1CoordBits m) → Bool) :
    (Fin n → Fin d → Fin (m + 1)) × (Fin n → Fin d → Fin (m + 1)) :=
  (fun i r ↦ decodeL1Coord m (fun b ↦ z (Sum.inl (i, finProdFinEquiv (r, b)))),
   fun j r ↦ decodeL1Coord m (fun b ↦ z (Sum.inr (j, finProdFinEquiv (r, b)))))

/-- Encodes any grid database `D` and query batch `Q` in `({0, ..., m}^d)^n` into binary input wires
`BlockVar n n (d * l1CoordBits m) → Bool`. -/
noncomputable def encodeL1Batch (n d m : ℕ) (D Q : Fin n → Fin d → Fin (m + 1)) :
    BlockVar n n (d * l1CoordBits m) → Bool
  | Sum.inl (i, idx) =>
    let rb := (finProdFinEquiv (m := d) (n := l1CoordBits m)).symm idx
    encodeL1Coord m (D i rb.1) rb.2
  | Sum.inr (j, idx) =>
    let rb := (finProdFinEquiv (m := d) (n := l1CoordBits m)).symm idx
    encodeL1Coord m (Q j rb.1) rb.2

/-- Exact right-inverse surjectivity of `decodeL1Batch`: every pair of grid batches `(D, Q)` in
`({0, ..., m}^d)^n` is realized by `encodeL1Batch n d m D Q`. -/
@[simp]
theorem decodeL1Batch_encodeL1Batch (n d m : ℕ) (D Q : Fin n → Fin d → Fin (m + 1)) :
    decodeL1Batch n d m (encodeL1Batch n d m D Q) = (D, Q) := by
  ext i r <;> simp [decodeL1Batch, encodeL1Batch]

/-- Exact minimum $\ell_1$ distance $\min_{i \in \mathrm{Fin}\ n} \|D_i - Q_j\|_1 \in
\mathrm{Fin}(d m + 1)$ for query $j \in \mathrm{Fin}\ n$ on decoded binary input `z`. -/
def l1MinDist {n : ℕ} (hn : 1 ≤ n) (d m : ℕ)
    (z : BlockVar n n (d * l1CoordBits m) → Bool) (j : Fin n) : Fin (d * m + 1) :=
  let DQ := decodeL1Batch n d m z
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let v := Finset.univ.inf' hne fun i : Fin n ↦ l1GridDist (DQ.1 i) (DQ.2 j)
  ⟨min v (d * m), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Exact one-hot multi-output Boolean map for Batch $\ell_1$ Nearest Neighbors on
`{0, 1, ..., m}^d`. -/
def batchL1MinDistOneHot {n : ℕ} (hn : 1 ≤ n) (d m : ℕ)
    (z : BlockVar n n (d * l1CoordBits m) → Bool) (jw : Fin n × Fin (d * m + 1)) : Bool :=
  decide (l1MinDist hn d m z jw.1 = jw.2)

/-- Definitional unfolding of `Computability.batchL1MinDistOneHot`. -/
lemma batchL1MinDistOneHot_def {n : ℕ} (hn : 1 ≤ n) (d m : ℕ)
    (z : BlockVar n n (d * l1CoordBits m) → Bool) (jw : Fin n × Fin (d * m + 1)) :
    batchL1MinDistOneHot hn d m z jw = decide (l1MinDist hn d m z jw.1 = jw.2) := rfl

/-- General Shannon-expansion De Morgan circuit computing any Boolean function
`f : (Fin B → Bool) → Bool` in at most $4 \cdot 2^B$ gates. -/
def shannonTruthCircuit : (B : ℕ) → ((Fin B → Bool) → Bool) → BooleanCircuit.Circuit (Fin B)
  | 0, f => BooleanCircuit.Circuit.const (f Fin.elim0)
  | B + 1, f =>
    let hi := (shannonTruthCircuit B (fun r ↦ f (Fin.cons true r))).mapInput Fin.succ
    let lo := (shannonTruthCircuit B (fun r ↦ f (Fin.cons false r))).mapInput Fin.succ
    ((BooleanCircuit.Circuit.var 0).inf hi).sup (((BooleanCircuit.Circuit.var 0).compl).inf lo)

private lemma size_shannonTruthCircuit_add_four_le :
    (B : ℕ) → (f : (Fin B → Bool) → Bool) → (shannonTruthCircuit B f).size + 4 ≤ 4 * 2 ^ B
  | 0, f => by simp [shannonTruthCircuit]
  | B + 1, f => by
    simp only [shannonTruthCircuit, BooleanCircuit.Circuit.size_sup,
      BooleanCircuit.Circuit.size_inf, BooleanCircuit.Circuit.size_compl,
      BooleanCircuit.Circuit.size_var, BooleanCircuit.Circuit.size_mapInput, zero_add]
    have h1 := size_shannonTruthCircuit_add_four_le B (fun r ↦ f (Fin.cons true r))
    have h2 := size_shannonTruthCircuit_add_four_le B (fun r ↦ f (Fin.cons false r))
    have hp : 2 ^ (B + 1) = 2 * 2 ^ B := pow_succ' 2 B
    rw [hp]
    omega

/-- Gate-count upper bound `(shannonTruthCircuit B f).size ≤ 4 * 2 ^ B`. -/
lemma size_shannonTruthCircuit_le (B : ℕ) (f : (Fin B → Bool) → Bool) :
    (shannonTruthCircuit B f).size ≤ 4 * 2 ^ B :=
  (Nat.le_add_right _ 4).trans (size_shannonTruthCircuit_add_four_le B f)

/-- Exact evaluation semantics `(shannonTruthCircuit B f).eval v = f v`. -/
lemma eval_shannonTruthCircuit :
    (B : ℕ) → (f : (Fin B → Bool) → Bool) → (v : Fin B → Bool) →
    (shannonTruthCircuit B f).eval v = f v
  | 0, f, v => by
    simp only [shannonTruthCircuit, BooleanCircuit.Circuit.eval_const_bool]
    congr 1; funext i; exact Fin.elim0 i
  | B + 1, f, v => by
    simp only [shannonTruthCircuit, BooleanCircuit.Circuit.eval_sup, Bool.sup_eq_bor,
      BooleanCircuit.Circuit.eval_inf, Bool.inf_eq_band, BooleanCircuit.Circuit.eval_compl,
      bool_compl_eq_not, BooleanCircuit.Circuit.eval_var, BooleanCircuit.Circuit.eval_mapInput,
      eval_shannonTruthCircuit]
    cases h0 : v 0
    · have hcons : Fin.cons false (v ∘ Fin.succ) = v := h0 ▸ Fin.cons_self_tail v
      simp [hcons]
    · have hcons : Fin.cons true (v ∘ Fin.succ) = v := h0 ▸ Fin.cons_self_tail v
      simp [hcons]

/-- Deterministic preprocessing `MultiCircuit` expanding binary-encoded `{0, ..., m}^d` database
and query batches into their `d * m`-dimensional unary thermometer vectors in at most
$16 n d (m + 2)^2$ gates. -/
def l1ToUnaryBatchCircuit (n d m : ℕ) :
    BooleanCircuit.MultiCircuit (BlockVar n n (d * l1CoordBits m)) (BlockVar n n (d * m)) :=
  let eqOut : Fin n × Fin (d * m) ≃ Fin (n * (d * m)) := finProdFinEquiv
  let mkSide (isRed : Bool) : BooleanCircuit.MultiCircuit
      (BlockVar n n (d * l1CoordBits m)) (Fin n × Fin (d * m)) :=
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (n * (d * m)) ↦
      let ik := eqOut.symm idx
      let rt := (finProdFinEquiv (m := d) (n := m)).symm ik.2
      (shannonTruthCircuit (l1CoordBits m)
        (fun bits ↦ decide (rt.2.val < (decodeL1Coord m bits).val))).mapInput fun b ↦
          if isRed then Sum.inl (ik.1, finProdFinEquiv (rt.1, b))
          else Sum.inr (ik.1, finProdFinEquiv (rt.1, b))).mapOutput eqOut
  (mkSide true).pair (mkSide false)

/-- Gate-count upper bound `(l1ToUnaryBatchCircuit n d m).size ≤ 16 * n * d * (m + 2) ^ 2`. -/
lemma size_l1ToUnaryBatchCircuit_le (n d m : ℕ) :
    (l1ToUnaryBatchCircuit n d m).size ≤ 16 * n * d * (m + 2) ^ 2 := by
  simp only [l1ToUnaryBatchCircuit, BooleanCircuit.MultiCircuit.size_pair,
    BooleanCircuit.MultiCircuit.size_mapOutput, BooleanCircuit.MultiCircuit.size_ofCircuitFamily,
    BooleanCircuit.Circuit.size_mapInput]
  have h2B : 2 ^ l1CoordBits m ≤ 2 * (m + 2) := by
    rw [l1CoordBits_def, pow_succ']
    by_cases hm0 : m + 1 = 0
    · omega
    · exact Nat.mul_le_mul_left 2 ((Nat.pow_log_le_self 2 hm0).trans (by omega))
  have heach : ∀ f : (Fin (l1CoordBits m) → Bool) → Bool,
      (shannonTruthCircuit (l1CoordBits m) f).size ≤ 8 * (m + 2) := fun f ↦
    (size_shannonTruthCircuit_le _ f).trans (by linarith)
  let eqOut : Fin n × Fin (d * m) ≃ Fin (n * (d * m)) := finProdFinEquiv
  let F_idx (idx : Fin (n * (d * m))) : (Fin (l1CoordBits m) → Bool) → Bool :=
    fun bits ↦ decide (((finProdFinEquiv (m := d) (n := m)).symm (eqOut.symm idx).2).2.val <
      (decodeL1Coord m bits).val)
  have hsum_le :
      (∑ idx : Fin (n * (d * m)), (shannonTruthCircuit (l1CoordBits m) (F_idx idx)).size) ≤
        (n * (d * m)) * (8 * (m + 2)) :=
    (Finset.sum_le_sum (s := Finset.univ) fun idx _ ↦ heach (F_idx idx)).trans_eq (by simp)
  have hm_sq : m * (m + 2) ≤ (m + 2) ^ 2 := by nlinarith only []
  have htot :
      (∑ idx : Fin (n * (d * m)), (shannonTruthCircuit (l1CoordBits m) (F_idx idx)).size) +
      (∑ idx : Fin (n * (d * m)), (shannonTruthCircuit (l1CoordBits m) (F_idx idx)).size) ≤
      16 * n * d * (m + 2) ^ 2 := by
    calc _ ≤ 2 * ((n * (d * m)) * (8 * (m + 2))) := by linarith only [hsum_le]
      _ = 16 * n * d * (m * (m + 2)) := by ring
      _ ≤ 16 * n * d * (m + 2) ^ 2 := Nat.mul_le_mul_left (16 * n * d) hm_sq
  exact htot

private lemma min_inf'_fin_le_iff {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℕ) (M k : ℕ)
    (hg0 : g ⟨0, hn⟩ ≤ M) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    min (Finset.univ.inf' hne g) M ≤ k ↔ ∃ i : Fin n, g i ≤ k := by
  intro hne
  have hle : Finset.univ.inf' hne g ≤ M :=
    (Finset.inf'_le _ (Finset.mem_univ ⟨0, hn⟩)).trans hg0
  rw [Nat.min_eq_left hle]
  exact (Finset.inf'_le_iff hne).trans (by simp)

/-- `(l1MinDist hn d m z j).val ≤ k` holds iff some database point `i : Fin n` lies within $\ell_1$
distance `k` of query `j`. -/
lemma val_l1MinDist_le_iff {n : ℕ} (hn : 1 ≤ n) (d m : ℕ)
    (z : BlockVar n n (d * l1CoordBits m) → Bool) (j : Fin n) (k : ℕ) :
    (l1MinDist hn d m z j).val ≤ k ↔
      ∃ i : Fin n, l1GridDist ((decodeL1Batch n d m z).1 i) ((decodeL1Batch n d m z).2 j) ≤ k := by
  refine min_inf'_fin_le_iff hn _ (d * m) k ?_
  rw [← hammingCubeDist_unaryThermometer]
  exact (hammingCubeDist_le_card _ _).trans_eq (Fintype.card_fin (d * m))

/-- Exact reduction identity from `batchL1MinDistOneHot` to `batchHammingMinDistOneHot` composed
with `l1ToUnaryBatchCircuit`. -/
lemma eval_l1ToUnaryBatchCircuit {n : ℕ} (hn : 1 ≤ n) (d m : ℕ)
    (z : BlockVar n n (d * l1CoordBits m) → Bool) :
    batchHammingMinDistOneHot hn (d * m) ((l1ToUnaryBatchCircuit n d m).eval z) =
      batchL1MinDistOneHot hn d m z := by
  ext ⟨j, w⟩
  change decide (hammingMinDist hn (d * m) ((l1ToUnaryBatchCircuit n d m).eval z) j = w) =
    decide (l1MinDist hn d m z j = w)
  congr 1
  suffices hmin_eq : hammingMinDist hn (d * m) ((l1ToUnaryBatchCircuit n d m).eval z) j =
      l1MinDist hn d m z j by rw [hmin_eq]
  apply Fin.ext
  have hiff : ∀ k : ℕ,
      (hammingMinDist hn (d * m) ((l1ToUnaryBatchCircuit n d m).eval z) j).val ≤ k ↔
        (l1MinDist hn d m z j).val ≤ k := by
    intro k
    rw [val_hammingMinDist_le_iff, val_l1MinDist_le_iff]
    refine exists_congr fun i ↦ ?_
    have hu : (fun idx : Fin (d * m) ↦
        (l1ToUnaryBatchCircuit n d m).eval z (Sum.inl (i, idx))) =
        unaryThermometer ((decodeL1Batch n d m z).1 i) := by
      ext idx
      simp only [l1ToUnaryBatchCircuit, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
        BooleanCircuit.MultiCircuit.eval_mapOutput,
        BooleanCircuit.MultiCircuit.eval_ofCircuitFamily,
        Equiv.symm_apply_apply, BooleanCircuit.Circuit.eval_mapInput, eval_shannonTruthCircuit,
        unaryThermometer, decodeL1Batch]
      rfl
    have hv : (fun idx : Fin (d * m) ↦
        (l1ToUnaryBatchCircuit n d m).eval z (Sum.inr (j, idx))) =
        unaryThermometer ((decodeL1Batch n d m z).2 j) := by
      ext idx
      simp only [l1ToUnaryBatchCircuit, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inr,
        BooleanCircuit.MultiCircuit.eval_mapOutput,
        BooleanCircuit.MultiCircuit.eval_ofCircuitFamily,
        Equiv.symm_apply_apply, BooleanCircuit.Circuit.eval_mapInput, eval_shannonTruthCircuit,
        unaryThermometer, decodeL1Batch]
      rfl
    rw [hu, hv, hammingCubeDist_unaryThermometer]
  exact Nat.le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- Pure-exponent subquadratic randomized multi-output circuit upper bound for Batch $\ell_1$
Nearest Neighbors on $\{0, 1, \dots, m\}^d$: there exists $U_{\ell_1} \ge 1$ such that for all
$m \ge 1$ and $c \ge 2$, for all sufficiently large $n \ge N_0(m, c)$ and $d \le c \log n$,
`batchL1MinDistOneHot hn d m` has a randomized `MultiCircuit` of gate size at most
$\lfloor n^{2 - 1 / (U_{\ell_1} (m c) \log^2(m c))} \rfloor_+$ with joint error probability at most
$1 / n$. -/
theorem exists_pure_subquadratic_batchL1NearestNeighbor :
    ∃ U_l1 : ℝ, 1 ≤ U_l1 ∧
      ∀ (m : ℕ) (c : ℝ), 1 ≤ m → 2 ≤ c → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ (n : ℕ) (hn : 1 ≤ n) (d : ℕ), N₀ ≤ n → (d : ℝ) ≤ c * Real.log (n : ℝ) →
          HasRandMultiCircuitSize (batchL1MinDistOneHot hn d m)
            ⌊(n : ℝ) ^ (2 - 1 / (U_l1 * ((m : ℝ) * c) * (Real.log ((m : ℝ) * c)) ^ 2))⌋₊
            (1 / (n : ℝ)) := by
  obtain ⟨U_nn, hU_nn, hbatch⟩ := exists_pure_subquadratic_batchHammingNearestNeighbor
  refine ⟨4 * U_nn, by linarith, fun m c hm1 hc ↦ ?_⟩
  let mc := (m : ℝ) * c
  have hmc2 : 2 ≤ mc := by
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    dsimp only [mc]; nlinarith
  obtain ⟨N_base, _, hbase⟩ := hbatch mc hmc2
  let η := 1 / ((4 * U_nn) * mc * (Real.log mc) ^ 2)
  have hlc : 1 < 2 * Real.log mc :=
    lt_of_lt_of_le two_log_two_gt_one
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hmc2) (by norm_num))
  have h4 : 2 ≤ (4 * U_nn) * mc * (Real.log mc) ^ 2 := by
    have hquarter : (1 / 4 : ℝ) ≤ (Real.log mc) ^ 2 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.log mc := by linarith only [hlc]
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.log mc) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
    have h8 : 8 ≤ (4 * U_nn) * mc := by nlinarith only [hU_nn, hmc2]
    calc (2 : ℝ) = 8 * (1 / 4 : ℝ) := by norm_num
      _ ≤ ((4 * U_nn) * mc) * (Real.log mc) ^ 2 :=
        mul_le_mul h8 hquarter (by norm_num) (by linarith only [h8])
  have hden : 1 ≤ (4 * U_nn) * mc * (Real.log mc) ^ 2 := by linarith only [h4]
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := (div_le_one (by linarith only [hden])).mpr hden
  let K_l1 : ℝ := 1 + 16 * c * ((m + 2 : ℝ)) ^ 2
  have hK1 : 1 ≤ K_l1 := by
    dsimp only [K_l1]
    linarith [show 0 ≤ 16 * c * ((m + 2 : ℝ)) ^ 2 by positivity]
  obtain ⟨N_abs, hN16, habs⟩ := exists_nat_threshold_absorb_polylog 1 hK1 hη0 hη1
  refine ⟨max N_base N_abs, by omega, fun n hn1 d hn hd ↦ ?_⟩
  have hn_base : N_base ≤ n := (le_max_left _ _).trans hn
  have hn_abs : N_abs ≤ n := (le_max_right _ _).trans hn
  have hdm : ((d * m : ℕ) : ℝ) ≤ mc * Real.log (n : ℝ) := by
    push_cast; dsimp only [mc]
    calc (d : ℝ) * (m : ℝ) ≤ (c * Real.log (n : ℝ)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ = (m : ℝ) * c * Real.log (n : ℝ) := by ring
  have hh := hbase n hn1 (d * m) hn_base hdm
  have hcomp := hh.comp_det_left (l1ToUnaryBatchCircuit n d m)
  rw [funext (fun z ↦ eval_l1ToUnaryBatchCircuit hn1 d m z)] at hcomp
  refine hcomp.mono ?_ le_rfl
  refine le_trans ?_ (habs hn_abs)
  apply Nat.cast_le (α := ℝ).mp
  refine le_trans ?_ (Nat.le_ceil _)
  have hprep := size_l1ToUnaryBatchCircuit_le n d m
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  let L_n : ℝ := (Nat.log 2 (n + 2) + 3 : ℝ)
  have hLn1 : 1 ≤ L_n := by
    dsimp only [L_n]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
  have hlogn_le := log_nat_le_log2_add_three hn1
  have hd_r : (d : ℝ) ≤ c * L_n :=
    hd.trans (mul_le_mul_of_nonneg_left hlogn_le (by positivity))
  have h2η_le1 : 2 * η ≤ 1 := by
    dsimp only [η]; rw [mul_one_div, div_le_one (by linarith only [h4])]; linarith only [h4]
  have hn_rpow : (n : ℝ) ≤ (n : ℝ) ^ (2 - 2 * η) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith only [h2η_le1])
  have hprep_r : ((l1ToUnaryBatchCircuit n d m).size : ℝ) ≤
      16 * c * ((m + 2 : ℝ)) ^ 2 * L_n ^ 1 * (n : ℝ) ^ (2 - 2 * η) := by
    have hp1 : ((l1ToUnaryBatchCircuit n d m).size : ℝ) ≤
        16 * (n : ℝ) * (d : ℝ) * ((m + 2 : ℝ)) ^ 2 := by exact_mod_cast hprep
    calc ((l1ToUnaryBatchCircuit n d m).size : ℝ)
        ≤ 16 * (n : ℝ) * (d : ℝ) * ((m + 2 : ℝ)) ^ 2 := hp1
      _ ≤ 16 * (n : ℝ) ^ (2 - 2 * η) * (c * L_n) * ((m + 2 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hn_rpow (by norm_num)) hd_r
              (by positivity) (by positivity)) (by positivity)
      _ = 16 * c * ((m + 2 : ℝ)) ^ 2 * L_n ^ 1 * (n : ℝ) ^ (2 - 2 * η) := by ring
  have hfl_r : ((⌊(n : ℝ) ^ (2 - 1 / (U_nn * mc * (Real.log mc) ^ 2))⌋₊ : ℕ) : ℝ) ≤
      1 * L_n ^ 1 * (n : ℝ) ^ (2 - 2 * η) := by
    have hexp : 2 - 1 / (U_nn * mc * (Real.log mc) ^ 2) ≤ 2 - 2 * η := by
      have hden_pos : 0 < U_nn * mc * (Real.log mc) ^ 2 := by
        have h1 : 0 < (4 * U_nn) * mc * (Real.log mc) ^ 2 := by linarith only [h4]
        linarith only [h1]
      have hdiv : 2 * η ≤ 1 / (U_nn * mc * (Real.log mc) ^ 2) := by
        rw [show 2 * η = 1 / (2 * (U_nn * mc * (Real.log mc) ^ 2)) by dsimp only [η]; ring]
        exact one_div_le_one_div_of_le hden_pos (by linarith only [hden_pos])
      linarith only [hdiv]
    calc ((⌊(n : ℝ) ^ (2 - 1 / (U_nn * mc * (Real.log mc) ^ 2))⌋₊ : ℕ) : ℝ)
        ≤ (n : ℝ) ^ (2 - 1 / (U_nn * mc * (Real.log mc) ^ 2)) := Nat.floor_le (by positivity)
      _ ≤ (n : ℝ) ^ (2 - 2 * η) := Real.rpow_le_rpow_of_exponent_le hn1_r hexp
      _ ≤ L_n * (n : ℝ) ^ (2 - 2 * η) := le_mul_of_one_le_left (by positivity) hLn1
      _ = 1 * L_n ^ 1 * (n : ℝ) ^ (2 - 2 * η) := by ring
  push_cast
  dsimp only [K_l1]
  linarith only [hprep_r, hfl_r,
    show K_l1 * L_n ^ 1 * (n : ℝ) ^ (2 - 2 * η) =
      1 * L_n ^ 1 * (n : ℝ) ^ (2 - 2 * η) +
      16 * c * ((m + 2 : ℝ)) ^ 2 * L_n ^ 1 * (n : ℝ) ^ (2 - 2 * η) by dsimp only [K_l1]; ring]
end Computability
