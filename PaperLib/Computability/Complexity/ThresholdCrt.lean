module

public import PaperLib.Computability.Circuit.ThresholdCircuit
public import PaperLib.Computability.Complexity.ThresholdAddition
public import PaperLib.RingTheory.Ideal.ChineseRemainder.PrimorialCrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Threshold Circuits for CRT Iterated Multiplication

We formalize the Chiu--Davida--Litow / Hesse--Allender--Barrington constant-depth threshold
circuit (`TC0`) construction for iterated integer multiplication via Chinese Remainder Theorem
(CRT) reconstruction over small primes:

1. **Small-modulus reduction** (`BooleanCircuit.modSmallCircuit`,
   `Computability.exists_tc0_modSmall`):
   for $1 \le q \le 2^b$, evaluating $x \bmod q$ on a $w$-bit integer $x$ via `blockSumCircuit`
   over the bit-weighted residues $2^j \bmod q$ followed by a depth-$3$ lookup table, achieving
   combinational depth at most $7$.
2. **Iterated product modulo a small prime** (`BooleanCircuit.iteratedMulModPrimeCircuit`):
   reducing each factor modulo $p$, detecting zero factors via a disjunction gate, summing
   discrete logarithms in $(\mathbb{Z}/p\mathbb{Z})^\times$ via `blockSumCircuit`, and
   exponentiating back via a depth-$3$ lookup table, achieving combinational depth at most $20$.
3. **Chiu--Davida--Litow exact CRT reconstruction**
   (`Computability.exists_tc0_iteratedMul_width_succ`, `Computability.exists_tc0_iteratedMul`,
   `Computability.exists_tc0_intIteratedMul_width_succ`,
   `Computability.exists_tc0_intIteratedMul`):
   combining small-prime products over all primes up to a polynomial primorial bound $P(n)$,
   recovering the exact CRT quotient $K = T / M$ via `PaperLib.Ring.crtQuotient_nat_exact`, and
   summing $u_k C_k \bmod 2^{W(n)}$ with the correction $(2^{W(n)} - K M) \bmod 2^{W(n)}$ via
   `Computability.exists_tc0_iteratedAdd` and `PaperLib.Ring.crtReconstruct_mod_two_pow`.

All proofs use standard Lean axioms only.
-/

public section

namespace BooleanCircuit

/-! ### 1. Private combinators and arithmetic bounds -/

section PrivateHelpers

private lemma foldr_max_zero {α : Type*} (l : List α) : (l.map (fun _ ↦ 0)).foldr max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp only [List.map_cons, List.foldr_cons]; rw [ih]; rfl

private def inputCircuit {α : Type*} (x : α) : ThresholdCircuit α :=
  ⟨0, fun k ↦ Fin.elim0 k, .input x⟩

@[simp] private lemma eval_inputCircuit {α : Type*} (x : α) (v : α → Bool) :
    (inputCircuit x).eval v = v x := by
  rw [ThresholdCircuit.eval_def, inputCircuit, ThresholdCircuit.wireVal_input]

@[simp] private lemma depth_inputCircuit {α : Type*} (x : α) : (inputCircuit x).depth = 0 := by
  rw [ThresholdCircuit.depth_def, inputCircuit, ThresholdCircuit.wireDepth_input]

@[simp] private lemma totalSize_inputCircuit {α : Type*} (x : α) :
    (inputCircuit x).totalSize = 0 := by
  simp [inputCircuit, ThresholdCircuit.totalSize_def, ThresholdCircuit.wireCount_def]

private def gate1 {α : Type*} (g : ThresholdGate α 0) : ThresholdCircuit α :=
  ⟨1, fun k ↦ Fin.val_eq_zero k ▸ g, .gate ⟨0, Nat.zero_lt_one⟩⟩

private lemma eval_gate1 {α : Type*} (g : ThresholdGate α 0) (v : α → Bool) :
    (gate1 g).eval v = g.evalVal v Fin.elim0 := by
  rw [ThresholdCircuit.eval_def, gate1, ThresholdCircuit.wireVal_gate,
    ThresholdCircuit.gateVal_eq]
  congr 1; ext j; exact j.elim0

private lemma depth_gate1 {α : Type*} (g : ThresholdGate α 0) :
    (gate1 g).depth = g.depthVal Fin.elim0 := by
  rw [ThresholdCircuit.depth_def, gate1, ThresholdCircuit.wireDepth_gate,
    ThresholdCircuit.gateDepth_eq]
  congr 1; ext j; exact j.elim0

private lemma totalSize_gate1 {α : Type*} (g : ThresholdGate α 0) :
    (gate1 g).totalSize = 1 + g.arity := by
  simp [gate1, ThresholdCircuit.totalSize_def, ThresholdCircuit.wireCount_def]

private def disjList {α : Type*} (cs : List (ThresholdCircuit α)) : ThresholdCircuit α :=
  ThresholdCircuit.composeFin
    (gate1 (.atLeast 1 ((List.finRange cs.length).map .input))) (fun j ↦ cs[j])

private lemma eval_disjList {α : Type*} (cs : List (ThresholdCircuit α)) (v : α → Bool) :
    (disjList cs).eval v = cs.any (fun C ↦ C.eval v) := by
  rw [disjList, ThresholdCircuit.eval_composeFin, eval_gate1,
    ThresholdGate.evalVal_atLeast, List.countP_map]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
    List.countP_pos_iff, Function.comp_def, Wire.evalVal_input, List.any_eq_true,
    List.mem_finRange, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨cs[j], List.getElem_mem j.isLt, hj⟩,
    fun ⟨C, hC, hv⟩ ↦ by rcases List.mem_iff_getElem.mp hC with ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, hv⟩⟩

private lemma depth_disjList_le {α : Type*} (cs : List (ThresholdCircuit α)) {D : ℕ}
    (hD : ∀ C ∈ cs, C.depth ≤ D) : (disjList cs).depth ≤ D + 1 := by
  refine le_trans (ThresholdCircuit.depth_composeFin_le _ _) ?_
  have hd : (gate1 (.atLeast 1 ((List.finRange cs.length).map .input))).depth ≤ 1 := by
    rw [depth_gate1, ThresholdGate.depthVal_atLeast, List.map_map]
    exact le_of_eq (by rw [show (Wire.depthVal (α := Fin cs.length) Fin.elim0 ∘ Wire.input) =
      (fun _ ↦ 0) from rfl, foldr_max_zero])
  have hs : Finset.univ.sup (fun j : Fin cs.length ↦ cs[j].depth) ≤ D :=
    Finset.sup_le fun j _ ↦ hD cs[j] (List.getElem_mem j.isLt)
  omega

private lemma totalSize_disjList_le {α : Type*} (cs : List (ThresholdCircuit α)) {S : ℕ}
    (hS : ∀ C ∈ cs, C.totalSize ≤ S) :
    (disjList cs).totalSize ≤ cs.length * S + cs.length + 1 := by
  rw [disjList, ThresholdCircuit.totalSize_composeFin, totalSize_gate1]
  simp only [ThresholdGate.arity_atLeast, List.length_map, List.length_finRange]
  have hsum : (∑ j : Fin cs.length, cs[j].totalSize) ≤ cs.length * S :=
    le_trans (Finset.sum_le_sum fun j _ ↦ hS cs[j] (List.getElem_mem j.isLt)) (by simp)
  omega

private def comp2 {α : Type*} (f : (Fin 2 → Bool) → Bool)
    (c0 c1 : ThresholdCircuit α) : ThresholdCircuit α :=
  ThresholdCircuit.composeFin (lookupTableCircuit 2 f)
    (fun i : Fin 2 ↦ match i with | 0 => c0 | 1 => c1)

private lemma eval_comp2 {α : Type*} (f : (Fin 2 → Bool) → Bool)
    (c0 c1 : ThresholdCircuit α) (v : α → Bool) :
    (comp2 f c0 c1).eval v =
      f (fun i : Fin 2 ↦ match i with | 0 => c0.eval v | 1 => c1.eval v) := by
  rw [comp2, ThresholdCircuit.eval_composeFin, eval_lookupTableCircuit]
  congr 1; ext i; rcases i with ⟨_ | _ | _, hi⟩ <;> first | rfl | omega

private lemma depth_comp2_le {α : Type*} (f : (Fin 2 → Bool) → Bool)
    (c0 c1 : ThresholdCircuit α) {D : ℕ} (h0 : c0.depth ≤ D) (h1 : c1.depth ≤ D) :
    (comp2 f c0 c1).depth ≤ D + 3 := by
  refine le_trans (ThresholdCircuit.depth_composeFin_le _ _) ?_
  have hd := depth_lookupTableCircuit_le 2 f
  have hs : Finset.univ.sup (fun i : Fin 2 ↦
      (match i with | 0 => c0 | 1 => c1).depth) ≤ D := Finset.sup_le fun i _ ↦ by
    rcases i with ⟨_ | _ | _, hi⟩ <;> first | exact h0 | exact h1 | omega
  omega

private lemma totalSize_comp2_le {α : Type*} (f : (Fin 2 → Bool) → Bool)
    (c0 c1 : ThresholdCircuit α) :
    (comp2 f c0 c1).totalSize ≤ c0.totalSize + c1.totalSize + 49 := by
  rw [comp2, ThresholdCircuit.totalSize_composeFin, Fin.sum_univ_two]
  have ht := totalSize_lookupTableCircuit_le 2 f
  have h49 : (2 + 2 ^ 2 + 1) ^ 2 = 49 := by decide
  change c0.totalSize + c1.totalSize + _ ≤ _; omega

private lemma depth_composeFin_le_of {α : Type*} {m : ℕ} (C : ThresholdCircuit (Fin m))
    (D : Fin m → ThresholdCircuit α) {d : ℕ} (hD : ∀ i, (D i).depth ≤ d) :
    (ThresholdCircuit.composeFin C D).depth ≤ C.depth + d :=
  le_trans (ThresholdCircuit.depth_composeFin_le C D)
    (Nat.add_le_add_left (Finset.sup_le fun i _ ↦ hD i) C.depth)

private lemma totalSize_composeFin_le {α : Type*} {m : ℕ} (C : ThresholdCircuit (Fin m))
    (D : Fin m → ThresholdCircuit α) {S : ℕ} (hS : ∀ i, (D i).totalSize ≤ S) :
    (ThresholdCircuit.composeFin C D).totalSize ≤ m * S + C.totalSize := by
  rw [ThresholdCircuit.totalSize_composeFin]
  have hsum : (∑ i : Fin m, (D i).totalSize) ≤ m * S :=
    le_trans (Finset.sum_le_sum fun i _ ↦ hS i) (by simp)
  omega

private def composeProd {α : Type*} {m₁ m₂ : ℕ} (C : ThresholdCircuit (Fin m₁ × Fin m₂))
    (D : Fin m₁ → Fin m₂ → ThresholdCircuit α) : ThresholdCircuit α :=
  ThresholdCircuit.composeFin (C.mapInput finProdFinEquiv)
    (fun idx ↦ D (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)

private lemma eval_composeProd {α : Type*} {m₁ m₂ : ℕ} (C : ThresholdCircuit (Fin m₁ × Fin m₂))
    (D : Fin m₁ → Fin m₂ → ThresholdCircuit α) (v : α → Bool) :
    (composeProd C D).eval v = C.eval (fun p ↦ (D p.1 p.2).eval v) := by
  rw [composeProd, ThresholdCircuit.eval_composeFin, ThresholdCircuit.eval_mapInput]
  congr 1; ext p; dsimp only [Function.comp_apply]; rw [Equiv.symm_apply_apply]

private lemma depth_composeProd_le {α : Type*} {m₁ m₂ : ℕ}
    (C : ThresholdCircuit (Fin m₁ × Fin m₂))
    (D : Fin m₁ → Fin m₂ → ThresholdCircuit α) {d : ℕ} (hD : ∀ i j, (D i j).depth ≤ d) :
    (composeProd C D).depth ≤ C.depth + d := by
  refine le_trans (depth_composeFin_le_of _ _ fun idx ↦ hD _ _) ?_
  rw [ThresholdCircuit.depth_mapInput]

private lemma totalSize_composeProd_le {α : Type*} {m₁ m₂ : ℕ}
    (C : ThresholdCircuit (Fin m₁ × Fin m₂))
    (D : Fin m₁ → Fin m₂ → ThresholdCircuit α) {S : ℕ} (hS : ∀ i j, (D i j).totalSize ≤ S) :
    (composeProd C D).totalSize ≤ m₁ * m₂ * S + C.totalSize := by
  refine le_trans (totalSize_composeFin_le _ _ fun idx ↦ hS _ _) ?_
  rw [ThresholdCircuit.totalSize_mapInput]

private lemma two_pow_clog_le_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · simp
  · have hpos : 0 < Nat.clog 2 m := by
      by_contra h0
      have h0' : Nat.clog 2 m = 0 := Nat.eq_zero_of_not_pos h0
      have hle := Nat.le_pow_clog (by decide : 1 < 2) m
      rw [h0', pow_zero] at hle; omega
    have hpred := Nat.pow_pred_clog_lt_self 2 hlt
    rw [Nat.pred_eq_sub_one] at hpred
    have hmul : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, pow_succ']
    omega

private lemma poly_const_le_pow (k n : ℕ) : k ≤ (n + 2) ^ k := by
  have h1 : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
  exact le_trans h1 (Nat.pow_le_pow_left (by omega) k)

private lemma poly_sum_le_pow {a b c₁ c₂ n : ℕ}
    (ha : a ≤ (n + 2) ^ c₁) (hb : b ≤ (n + 2) ^ c₂) :
    a + b ≤ (n + 2) ^ (max c₁ c₂ + 1) := by
  have h1 := le_trans ha (Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (le_max_left c₁ c₂))
  have h2 := le_trans hb (Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (le_max_right c₁ c₂))
  calc a + b ≤ 2 * (n + 2) ^ max c₁ c₂ := by omega
    _ ≤ (n + 2) * (n + 2) ^ max c₁ c₂ := Nat.mul_le_mul_right _ (by omega)
    _ = (n + 2) ^ (max c₁ c₂ + 1) := by rw [← pow_succ']

private lemma poly_mul_le_pow {a b c₁ c₂ n : ℕ}
    (ha : a ≤ (n + 2) ^ c₁) (hb : b ≤ (n + 2) ^ c₂) :
    a * b ≤ (n + 2) ^ (c₁ + c₂) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

private lemma sum_mul_mod_eq {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (q : ℕ) :
    (∑ i ∈ s, a i * (b i % q)) % q = (∑ i ∈ s, a i * b i) % q := by
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun i ↦ a i * b i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma sum_mod_eq {ι : Type*} (s : Finset ι) (a : ι → ℕ) (q : ℕ) :
    (∑ i ∈ s, a i % q) % q = (∑ i ∈ s, a i) % q := by
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := a)]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Nat.mod_mod _ _

private lemma prod_bitVecToNat_le (r w : ℕ) (X : Fin r × Fin w → Bool) :
    (∏ i : Fin r, bitVecToNat (fun k ↦ X (i, k))) ≤ 2 ^ (r * w) := by
  have hle : ∀ i : Fin r, bitVecToNat (fun k ↦ X (i, k)) ≤ 2 ^ w :=
    fun i ↦ le_of_lt (bitVecToNat_lt_two_pow _)
  calc ∏ i : Fin r, bitVecToNat (fun k ↦ X (i, k))
    _ ≤ ∏ _i : Fin r, 2 ^ w := Finset.prod_le_prod fun i _ ↦ hle i
    _ = (2 ^ w) ^ r := by simp
    _ = 2 ^ (r * w) := by rw [← pow_mul, mul_comm]

private lemma prod_bitVecToNat_lt_succ (r w : ℕ) (X : Fin r × Fin w → Bool) :
    (∏ i : Fin r, bitVecToNat (fun k ↦ X (i, k))) < 2 ^ (r * w + 1) := by
  have hle := prod_bitVecToNat_le r w X
  have hpos : 0 < 2 ^ (r * w) := Nat.two_pow_pos _
  rw [pow_succ]; omega

private lemma prod_bitVecToNat_lt_of_pos {r w : ℕ} (hr : 1 ≤ r) (X : Fin r × Fin w → Bool) :
    (∏ i : Fin r, bitVecToNat (fun k ↦ X (i, k))) < 2 ^ (r * w) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
  rw [Fin.prod_univ_succ]
  have h0 : bitVecToNat (fun k ↦ X (0, k)) < 2 ^ w := bitVecToNat_lt_two_pow _
  have hrest : (∏ i : Fin r', bitVecToNat (fun k ↦ X (i.succ, k))) ≤ 2 ^ (r' * w) :=
    prod_bitVecToNat_le r' w (fun p ↦ X (p.1.succ, p.2))
  have hpow : 2 ^ w * 2 ^ (r' * w) = 2 ^ ((r' + 1) * w) := by
    rw [← pow_add]; congr 1; ring
  rw [← hpow]
  rcases Nat.eq_zero_or_pos (∏ i : Fin r', bitVecToNat (fun k ↦ X (i.succ, k))) with hz | hpos
  · rw [hz, mul_zero]; positivity
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h0 hpos)
      (Nat.mul_le_mul_left (2 ^ w) hrest)

end PrivateHelpers

/-! ### 2. Small-modulus reduction circuit -/

section ModSmall

private def modSmallTermWire (w q b : ℕ) (j : Fin w) (k : Fin b) : ThresholdCircuit (Fin w) :=
  if (2 ^ j.val % q).testBit k.val then inputCircuit j else ThresholdCircuit.const false

private def modSmallSumBit (w q b : ℕ) (u : Fin (b + Nat.clog 2 (w + 1))) :
    ThresholdCircuit (Fin w) :=
  composeProd (blockSumCircuit w b u) (modSmallTermWire w q b)

/-- Constant-depth threshold circuit computing the `m`-th binary bit of `bitVecToNat x % q`
for a `w`-bit unsigned input `x` and small modulus `q ≤ 2 ^ b`. -/
def modSmallCircuit (w q b : ℕ) (m : Fin b) : ThresholdCircuit (Fin w) :=
  ThresholdCircuit.composeFin
    (lookupTableCircuit (b + Nat.clog 2 (w + 1)) (fun v ↦ (bitVecToNat v % q).testBit m.val))
    (modSmallSumBit w q b)

/-- `modSmallCircuit w q b m` has combinational depth at most $7$. -/
theorem depth_modSmallCircuit_le (w q b : ℕ) (m : Fin b) :
    (modSmallCircuit w q b m).depth ≤ 7 := by
  have hsumD : ∀ u, (modSmallSumBit w q b u).depth ≤ 4 := fun u ↦ by
    refine le_trans (depth_composeProd_le _ _ (d := 0) fun j k ↦ by
      dsimp only [modSmallTermWire]; split_ifs <;> simp) ?_
    simpa using depth_blockSumCircuit_le w b u
  exact le_trans (depth_composeFin_le_of _ _ hsumD)
    (Nat.add_le_add_right (depth_lookupTableCircuit_le _ _) 4)

/-- Explicit total-size upper bound for `modSmallCircuit w q b m`. -/
theorem totalSize_modSmallCircuit_le (w q b : ℕ) (m : Fin b) :
    (modSmallCircuit w q b m).totalSize ≤
      (b + Nat.clog 2 (w + 1)) * (4 * (w * 2 ^ b + 2) ^ 2) +
        (b + Nat.clog 2 (w + 1) + 2 ^ (b + Nat.clog 2 (w + 1)) + 1) ^ 2 := by
  have hsumS : ∀ u, (modSmallSumBit w q b u).totalSize ≤ 4 * (w * 2 ^ b + 2) ^ 2 := fun u ↦ by
    refine le_trans (totalSize_composeProd_le _ _ (S := 0) fun j k ↦ by
      dsimp only [modSmallTermWire]; split_ifs <;> simp) ?_
    simpa using totalSize_blockSumCircuit_le w b u
  exact le_trans (totalSize_composeFin_le _ _ hsumS)
    (Nat.add_le_add_left (totalSize_lookupTableCircuit_le _ _) _)

/-- `modSmallCircuit w q b` computes `bitVecToNat x % q` whenever `1 ≤ q ≤ 2 ^ b`. -/
theorem bitVecToNat_eval_modSmallCircuit {w q b : ℕ} (hq : 1 ≤ q) (hb : q ≤ 2 ^ b)
    (x : Fin w → Bool) :
    bitVecToNat (fun m ↦ (modSmallCircuit w q b m).eval x) = bitVecToNat x % q := by
  have hsum : bitVecToNat (fun u ↦ (modSmallSumBit w q b u).eval x) =
      ∑ j : Fin w, (x j).toNat * (2 ^ j.val % q) := by
    have hev : (fun u ↦ (modSmallSumBit w q b u).eval x) = fun u ↦
        (blockSumCircuit w b u).eval (fun p ↦ (modSmallTermWire w q b p.1 p.2).eval x) := by
      ext u; exact eval_composeProd _ _ x
    rw [hev, bitVecToNat_eval_blockSumCircuit]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases hxj : x j
    · have hz : (fun k : Fin b ↦ (modSmallTermWire w q b j k).eval x) = fun _ ↦ false := by
        ext k; dsimp only [modSmallTermWire]; split_ifs <;> simp [hxj]
      rw [hz, bitVecToNat_const_false]; simp
    · have hbits : (fun k : Fin b ↦ (modSmallTermWire w q b j k).eval x) =
          natToBitVec b (2 ^ j.val % q) := by
        ext k; dsimp only [modSmallTermWire]; rw [natToBitVec_apply]
        split_ifs with hbit <;> simp [hxj, hbit]
      have hlt : 2 ^ j.val % q < 2 ^ b := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hb
      rw [hbits, bitVecToNat_natToBitVec_of_lt hlt]; simp
  have hmod : bitVecToNat (fun u ↦ (modSmallSumBit w q b u).eval x) % q = bitVecToNat x % q := by
    rw [hsum, sum_mul_mod_eq, bitVecToNat_def]
  have hbits : (fun m : Fin b ↦ (modSmallCircuit w q b m).eval x) =
      natToBitVec b (bitVecToNat x % q) := by
    ext m
    rw [modSmallCircuit, ThresholdCircuit.eval_composeFin, eval_lookupTableCircuit, hmod,
      natToBitVec_apply]
  rw [hbits, bitVecToNat_natToBitVec_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hb)]

end ModSmall

/-! ### 3. Iterated product modulo a small prime -/

section IteratedMulModPrime

private def remBitCircuit (r w p b : ℕ) (i : Fin r) (k : Fin b) :
    ThresholdCircuit (Fin r × Fin w) :=
  (modSmallCircuit w p b k).mapInput (fun j : Fin w ↦ (i, j))

private def isZeroModCircuit (r w p b : ℕ) (i : Fin r) : ThresholdCircuit (Fin r × Fin w) :=
  ThresholdCircuit.composeFin
    (lookupTableCircuit b (fun v ↦ decide (bitVecToNat v = 0))) (remBitCircuit r w p b i)

private def anyZeroModCircuit (r w p b : ℕ) : ThresholdCircuit (Fin r × Fin w) :=
  disjList ((List.finRange r).map (isZeroModCircuit r w p b))

private def dlogBitCircuit (r w p b : ℕ) (dlog : ZMod p → Fin (p - 1))
    (i : Fin r) (k : Fin b) : ThresholdCircuit (Fin r × Fin w) :=
  ThresholdCircuit.composeFin
    (lookupTableCircuit b (fun v ↦ (dlog (bitVecToNat v : ZMod p)).val.testBit k.val))
    (remBitCircuit r w p b i)

private def expSumBitCircuit (r w p b : ℕ) (dlog : ZMod p → Fin (p - 1))
    (u : Fin (b + Nat.clog 2 (r + 1))) : ThresholdCircuit (Fin r × Fin w) :=
  composeProd (blockSumCircuit r b u) (dlogBitCircuit r w p b dlog)

private def powModBitCircuit (r w p b : ℕ) (g : (ZMod p)ˣ)
    (dlog : ZMod p → Fin (p - 1)) (m : Fin b) : ThresholdCircuit (Fin r × Fin w) :=
  ThresholdCircuit.composeFin
    (lookupTableCircuit (b + Nat.clog 2 (r + 1))
      (fun v ↦ (((g : ZMod p) ^ (bitVecToNat v % (p - 1))).val).testBit m.val))
    (expSumBitCircuit r w p b dlog)

/-- Constant-depth threshold circuit computing the `m`-th binary bit of
`(∏ i, bitVecToNat (X i)) % p` for `r` unsigned `w`-bit inputs and a prime modulus `p ≤ 2 ^ b`,
given a primitive root `g` and discrete-logarithm map `dlog` for `ZMod p`. -/
def iteratedMulModPrimeCircuit (r w p b : ℕ) (g : (ZMod p)ˣ)
    (dlog : ZMod p → Fin (p - 1)) (m : Fin b) : ThresholdCircuit (Fin r × Fin w) :=
  comp2 (fun t ↦ !(t 0) && t 1) (anyZeroModCircuit r w p b)
    (powModBitCircuit r w p b g dlog m)

/-- `iteratedMulModPrimeCircuit` has combinational depth at most $20$. -/
theorem depth_iteratedMulModPrimeCircuit_le (r w p b : ℕ) (g : (ZMod p)ˣ)
    (dlog : ZMod p → Fin (p - 1)) (m : Fin b) :
    (iteratedMulModPrimeCircuit r w p b g dlog m).depth ≤ 20 := by
  have hremD : ∀ i k, (remBitCircuit r w p b i k).depth ≤ 7 := fun i k ↦ by
    rw [remBitCircuit, ThresholdCircuit.depth_mapInput]; exact depth_modSmallCircuit_le w p b k
  have hzeroD : ∀ i, (isZeroModCircuit r w p b i).depth ≤ 10 := fun i ↦
    le_trans (depth_composeFin_le_of _ _ (hremD i))
      (Nat.add_le_add_right (depth_lookupTableCircuit_le _ _) 7)
  have hanyD : (anyZeroModCircuit r w p b).depth ≤ 11 :=
    depth_disjList_le _ fun C hC ↦ by
      rcases List.mem_map.mp hC with ⟨i, _, rfl⟩; exact hzeroD i
  have hdlogD : ∀ i k, (dlogBitCircuit r w p b dlog i k).depth ≤ 10 := fun i k ↦
    le_trans (depth_composeFin_le_of _ _ (hremD i))
      (Nat.add_le_add_right (depth_lookupTableCircuit_le _ _) 7)
  have hexpD : ∀ u, (expSumBitCircuit r w p b dlog u).depth ≤ 14 := fun u ↦
    le_trans (depth_composeProd_le _ _ hdlogD)
      (Nat.add_le_add_right (depth_blockSumCircuit_le r b u) 10)
  have hpowD : (powModBitCircuit r w p b g dlog m).depth ≤ 17 :=
    le_trans (depth_composeFin_le_of _ _ hexpD)
      (Nat.add_le_add_right (depth_lookupTableCircuit_le _ _) 14)
  exact depth_comp2_le _ _ _ (le_trans hanyD (by decide)) hpowD

/-- Explicit total-size upper bound for `iteratedMulModPrimeCircuit`. -/
theorem totalSize_iteratedMulModPrimeCircuit_le (r w p b : ℕ) (g : (ZMod p)ˣ)
    (dlog : ZMod p → Fin (p - 1)) (m : Fin b) :
    let Smod := (b + Nat.clog 2 (w + 1)) * (4 * (w * 2 ^ b + 2) ^ 2) +
      (b + Nat.clog 2 (w + 1) + 2 ^ (b + Nat.clog 2 (w + 1)) + 1) ^ 2
    let Sd := b * Smod + (b + 2 ^ b + 1) ^ 2
    let Sexp := r * b * Sd + 4 * (r * 2 ^ b + 2) ^ 2
    let Lr := b + Nat.clog 2 (r + 1)
    (iteratedMulModPrimeCircuit r w p b g dlog m).totalSize ≤
      (r * Sd + r + 1) + (Lr * Sexp + (Lr + 2 ^ Lr + 1) ^ 2) + 49 := by
  intro Smod Sd Sexp Lr
  have hremS : ∀ i k, (remBitCircuit r w p b i k).totalSize ≤ Smod := fun i k ↦ by
    rw [remBitCircuit, ThresholdCircuit.totalSize_mapInput]
    exact totalSize_modSmallCircuit_le w p b k
  have hzeroS : ∀ i, (isZeroModCircuit r w p b i).totalSize ≤ Sd := fun i ↦
    le_trans (totalSize_composeFin_le _ _ (hremS i))
      (Nat.add_le_add_left (totalSize_lookupTableCircuit_le b _) _)
  have hanyS : (anyZeroModCircuit r w p b).totalSize ≤ r * Sd + r + 1 := by
    have h := totalSize_disjList_le ((List.finRange r).map (isZeroModCircuit r w p b))
      (S := Sd) fun C hC ↦ by rcases List.mem_map.mp hC with ⟨i, _, rfl⟩; exact hzeroS i
    simpa [anyZeroModCircuit] using h
  have hdlogS : ∀ i k, (dlogBitCircuit r w p b dlog i k).totalSize ≤ Sd := fun i k ↦
    le_trans (totalSize_composeFin_le _ _ (hremS i))
      (Nat.add_le_add_left (totalSize_lookupTableCircuit_le b _) _)
  have hexpS : ∀ u, (expSumBitCircuit r w p b dlog u).totalSize ≤ Sexp := fun u ↦
    le_trans (totalSize_composeProd_le _ _ hdlogS)
      (Nat.add_le_add_left (totalSize_blockSumCircuit_le r b u) _)
  have hpowS : (powModBitCircuit r w p b g dlog m).totalSize ≤
      Lr * Sexp + (Lr + 2 ^ Lr + 1) ^ 2 :=
    le_trans (totalSize_composeFin_le _ _ hexpS)
      (Nat.add_le_add_left (totalSize_lookupTableCircuit_le Lr _) _)
  exact le_trans (totalSize_comp2_le _ _ _) (by omega)

/-- Correctness of `iteratedMulModPrimeCircuit`: given prime `p ≤ 2 ^ b` and `(g, dlog)`
satisfying the prime discrete-logarithm product identity, the circuit evaluates to
`(∏ i, bitVecToNat (X i)) % p`. -/
theorem bitVecToNat_eval_iteratedMulModPrimeCircuit {r w p b : ℕ} (hp : p.Prime)
    (hb : p ≤ 2 ^ b) (g : (ZMod p)ˣ) (dlog : ZMod p → Fin (p - 1))
    (hprod : ∀ (m : ℕ) (f : Fin m → ℕ),
      (∏ i : Fin m, (f i : ZMod p)) =
        if ∃ i : Fin m, (f i : ZMod p) = 0 then 0
        else (g : ZMod p) ^ ((∑ i : Fin m, (dlog (f i : ZMod p)).val) % (p - 1)))
    (X : Fin r × Fin w → Bool) :
    bitVecToNat (fun m ↦ (iteratedMulModPrimeCircuit r w p b g dlog m).eval X) =
      (∏ i : Fin r, bitVecToNat (fun j ↦ X (i, j))) % p := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let x : Fin r → ℕ := fun i ↦ bitVecToNat (fun j ↦ X (i, j))
  have hrem : ∀ i : Fin r, bitVecToNat (fun k ↦ (remBitCircuit r w p b i k).eval X) = x i % p :=
    fun i ↦ by
      have hev : (fun k ↦ (remBitCircuit r w p b i k).eval X) =
          fun k ↦ (modSmallCircuit w p b k).eval (fun j ↦ X (i, j)) := by
        ext k; rw [remBitCircuit, ThresholdCircuit.eval_mapInput]; rfl
      rw [hev]
      exact bitVecToNat_eval_modSmallCircuit (by have := hp.two_le; omega) hb _
  have hisZero : ∀ i : Fin r, (isZeroModCircuit r w p b i).eval X = decide (x i % p = 0) :=
    fun i ↦ by
      rw [isZeroModCircuit, ThresholdCircuit.eval_composeFin, eval_lookupTableCircuit, hrem i]
  have hanyZero : (anyZeroModCircuit r w p b).eval X =
      decide (∃ i : Fin r, (x i : ZMod p) = 0) := by
    rw [anyZeroModCircuit, eval_disjList, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Function.comp_def, List.mem_finRange, true_and, hisZero,
      decide_eq_true_eq]
    constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
    · exact (ZMod.natCast_eq_zero_iff (x i) p).mpr (Nat.dvd_of_mod_eq_zero hi)
    · exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (x i) p).mp hi)
  have hdlog : ∀ i : Fin r,
      bitVecToNat (fun k ↦ (dlogBitCircuit r w p b dlog i k).eval X) =
        (dlog (x i : ZMod p)).val := fun i ↦ by
    have hbits : (fun k ↦ (dlogBitCircuit r w p b dlog i k).eval X) =
        natToBitVec b (dlog (x i : ZMod p)).val := by
      ext k
      rw [dlogBitCircuit, ThresholdCircuit.eval_composeFin, eval_lookupTableCircuit, hrem i,
        ZMod.natCast_mod, natToBitVec_apply]
    have hlt : (dlog (x i : ZMod p)).val < 2 ^ b := by
      have h1 := (dlog (x i : ZMod p)).isLt
      have h2 := hp.two_le; omega
    rw [hbits, bitVecToNat_natToBitVec_of_lt hlt]
  have hexp : bitVecToNat (fun u ↦ (expSumBitCircuit r w p b dlog u).eval X) =
      ∑ i : Fin r, (dlog (x i : ZMod p)).val := by
    have hev : (fun u ↦ (expSumBitCircuit r w p b dlog u).eval X) = fun u ↦
        (blockSumCircuit r b u).eval
          (fun p' ↦ (dlogBitCircuit r w p b dlog p'.1 p'.2).eval X) := by
      ext u; exact eval_composeProd _ _ X
    rw [hev, bitVecToNat_eval_blockSumCircuit]
    exact Finset.sum_congr rfl fun i _ ↦ hdlog i
  have hpow : ∀ m : Fin b, (powModBitCircuit r w p b g dlog m).eval X =
      (((g : ZMod p) ^ ((∑ i : Fin r, (dlog (x i : ZMod p)).val) % (p - 1))).val).testBit m.val :=
    fun m ↦ by
      rw [powModBitCircuit, ThresholdCircuit.eval_composeFin, eval_lookupTableCircuit, hexp]
  have hcast : ((∏ i : Fin r, x i : ℕ) : ZMod p) = ∏ i : Fin r, (x i : ZMod p) := by
    push_cast; rfl
  have hbits : (fun m : Fin b ↦ (iteratedMulModPrimeCircuit r w p b g dlog m).eval X) =
      natToBitVec b ((∏ i : Fin r, x i) % p) := by
    ext m
    rw [iteratedMulModPrimeCircuit, eval_comp2, hanyZero, hpow m, natToBitVec_apply]
    by_cases hz : ∃ i : Fin r, (x i : ZMod p) = 0
    · have hpz : ((∏ i : Fin r, x i : ℕ) : ZMod p) = 0 := by
        simp [hcast, hprod r x, hz]
      have hmod0 : (∏ i : Fin r, x i) % p = 0 :=
        Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp hpz)
      simp [hz, hmod0]
    · have hpv : ((∏ i : Fin r, x i : ℕ) : ZMod p) =
          (g : ZMod p) ^ ((∑ i : Fin r, (dlog (x i : ZMod p)).val) % (p - 1)) := by
        simp [hcast, hprod r x, hz]
      have hval : ((g : ZMod p) ^ ((∑ i : Fin r, (dlog (x i : ZMod p)).val) % (p - 1))).val =
          (∏ i : Fin r, x i) % p := by
        rw [← hpv, ZMod.val_natCast]
      simp [hz, hval]
  rw [hbits, bitVecToNat_natToBitVec_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hp.pos) hb)]

end IteratedMulModPrime

/-! ### 4. Constant-depth parity circuit -/

section Parity

/-- Depth-$4$ threshold circuit computing the parity (XOR) of `r` Boolean inputs by taking
the least significant bit of `blockSumCircuit r 1`. -/
def thresholdParityCircuit (r : ℕ) : ThresholdCircuit (Fin r) :=
  (blockSumCircuit r 1 ⟨0, by omega⟩).mapInput (fun p : Fin r × Fin 1 ↦ p.1)

/-- `thresholdParityCircuit r` has combinational depth at most $4$. -/
theorem depth_thresholdParityCircuit_le (r : ℕ) : (thresholdParityCircuit r).depth ≤ 4 := by
  rw [thresholdParityCircuit, ThresholdCircuit.depth_mapInput]
  exact depth_blockSumCircuit_le r 1 _

/-- `thresholdParityCircuit r` has total size at most `4 * (2 * r + 2) ^ 2`. -/
theorem totalSize_thresholdParityCircuit_le (r : ℕ) :
    (thresholdParityCircuit r).totalSize ≤ 4 * (2 * r + 2) ^ 2 := by
  rw [thresholdParityCircuit, ThresholdCircuit.totalSize_mapInput]
  simpa [mul_comm] using totalSize_blockSumCircuit_le r 1 ⟨0, by omega⟩

/-- `thresholdParityCircuit r` evaluates to the parity of `∑ i : Fin r, (v i).toNat`. -/
theorem eval_thresholdParityCircuit (r : ℕ) (v : Fin r → Bool) :
    (thresholdParityCircuit r).eval v = (∑ i : Fin r, (v i).toNat).testBit 0 := by
  let S : Fin (1 + Nat.clog 2 (r + 1)) → Bool := fun m ↦
    (blockSumCircuit r 1 m).eval (fun p : Fin r × Fin 1 ↦ v p.1)
  have hS : bitVecToNat S = ∑ i : Fin r, (v i).toNat := by
    rw [bitVecToNat_eval_blockSumCircuit]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bitVecToNat_def, Fin.sum_univ_one]; simp
  have h0 := congrFun (natToBitVec_bitVecToNat S) ⟨0, by omega⟩
  rw [natToBitVec_apply, hS] at h0
  rw [thresholdParityCircuit, ThresholdCircuit.eval_mapInput]
  exact h0.symm

end Parity

end BooleanCircuit

/-! ### 5. Uniform `TC0` complexity theorems -/

namespace Computability

open BooleanCircuit

private lemma two_pow_clog_poly {x c n : ℕ} (hx : x ≤ (n + 2) ^ c) :
    2 ^ Nat.clog 2 (x + 1) ≤ (n + 2) ^ (c + 2) := by
  have h1 : 2 ^ Nat.clog 2 (x + 1) ≤ 2 * (x + 1) := two_pow_clog_le_two_mul (by omega)
  have h2 : x + 1 ≤ (n + 2) ^ (c + 1) := by
    have hpow1 : 1 ≤ (n + 2) ^ c := Nat.one_le_pow c (n + 2) (by omega)
    calc x + 1 ≤ 2 * (n + 2) ^ c := by omega
      _ ≤ (n + 2) * (n + 2) ^ c := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ (c + 1) := by rw [← pow_succ']
  calc 2 ^ Nat.clog 2 (x + 1) ≤ 2 * (n + 2) ^ (c + 1) := by omega
    _ ≤ (n + 2) * (n + 2) ^ (c + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = (n + 2) ^ (c + 2) := by rw [← pow_succ']

private lemma lookup_poly_bound {L c n : ℕ} (h2L : 2 ^ L ≤ (n + 2) ^ c) :
    (L + 2 ^ L + 1) ^ 2 ≤ (n + 2) ^ (2 * (c + 2)) := by
  have hL : L ≤ 2 ^ L := le_of_lt Nat.lt_two_pow_self
  have h1 : 1 ≤ (n + 2) ^ c := Nat.one_le_pow c (n + 2) (by omega)
  have hsq : 4 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
  have hsum : L + 2 ^ L + 1 ≤ (n + 2) ^ (c + 2) := by
    calc L + 2 ^ L + 1 ≤ 4 * (n + 2) ^ c := by omega
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ c := Nat.mul_le_mul_right _ hsq
      _ = (n + 2) ^ (c + 2) := by rw [← pow_add, add_comm 2 c]
  calc (L + 2 ^ L + 1) ^ 2 ≤ ((n + 2) ^ (c + 2)) ^ 2 := Nat.pow_le_pow_left hsum 2
    _ = (n + 2) ^ (2 * (c + 2)) := by rw [← pow_mul, mul_comm]

private lemma blockSum_poly_bound {r b cr cb n : ℕ}
    (hr : r ≤ (n + 2) ^ cr) (h2b : 2 ^ b ≤ (n + 2) ^ cb) :
    4 * (r * 2 ^ b + 2) ^ 2 ≤ (n + 2) ^ (2 * (cr + cb + 2) + 2) := by
  have hrb : r * 2 ^ b ≤ (n + 2) ^ (cr + cb) := by rw [pow_add]; exact Nat.mul_le_mul hr h2b
  have h1 : 1 ≤ (n + 2) ^ (cr + cb) := Nat.one_le_pow _ _ (by omega)
  have hsq : 4 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
  have hsum : r * 2 ^ b + 2 ≤ (n + 2) ^ (cr + cb + 2) := by
    calc r * 2 ^ b + 2 ≤ 3 * (n + 2) ^ (cr + cb) := by omega
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ (cr + cb) := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ (cr + cb + 2) := by rw [← pow_add, add_comm 2 (cr + cb)]
  calc 4 * (r * 2 ^ b + 2) ^ 2
    _ ≤ (n + 2) ^ 2 * ((n + 2) ^ (cr + cb + 2)) ^ 2 :=
      Nat.mul_le_mul hsq (Nat.pow_le_pow_left hsum 2)
    _ = (n + 2) ^ (2 * (cr + cb + 2) + 2) := by rw [← pow_mul, ← pow_add]; ring_nf

/-- Uniform constant-depth polynomial-size (`TC0`) modular reduction `x % q(n)` for `w(n)`-bit
unsigned integers and small moduli `1 ≤ q(n) ≤ (n + 2)^cq`. -/
theorem exists_tc0_modSmall (w q : ℕ → ℕ) (cw cq : ℕ)
    (hw : ∀ n, w n ≤ (n + 2) ^ cw) (hq1 : ∀ n, 1 ≤ q n) (hq : ∀ n, q n ≤ (n + 2) ^ cq) :
    ∃ (d C : ℕ) (ModC : ∀ n, Fin (Nat.clog 2 (q n)) → ThresholdCircuit (Fin (w n))),
      (∀ n m, (ModC n m).depth ≤ d) ∧
      (∀ n m, (ModC n m).totalSize ≤ (n + 2) ^ C) ∧
      (∀ n (x : Fin (w n) → Bool),
        bitVecToNat (fun m ↦ (ModC n m).eval x) = bitVecToNat x % q n) := by
  let b : ℕ → ℕ := fun n ↦ Nat.clog 2 (q n)
  let c2b := cq + 1
  let cL := c2b + (cw + 2)
  let cB := 2 * (cw + c2b + 2) + 2
  let C := max (cL + cB) (2 * (cL + 2)) + 1
  refine ⟨7, C, fun n m ↦ modSmallCircuit (w n) (q n) (b n) m,
    fun n m ↦ depth_modSmallCircuit_le (w n) (q n) (b n) m, fun n m ↦ ?_,
    fun n x ↦ bitVecToNat_eval_modSmallCircuit (hq1 n) (Nat.le_pow_clog (by decide) (q n)) x⟩
  have h2b : 2 ^ b n ≤ (n + 2) ^ c2b := by
    have h1 := two_pow_clog_le_two_mul (hq1 n)
    have h2 := hq n
    calc 2 ^ b n ≤ 2 * (n + 2) ^ cq := by dsimp only [b]; omega
      _ ≤ (n + 2) * (n + 2) ^ cq := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ c2b := by rw [← pow_succ']
  have h2L : 2 ^ (b n + Nat.clog 2 (w n + 1)) ≤ (n + 2) ^ cL := by
    rw [pow_add, pow_add]; exact Nat.mul_le_mul h2b (two_pow_clog_poly (hw n))
  have hL : b n + Nat.clog 2 (w n + 1) ≤ (n + 2) ^ cL :=
    le_trans (le_of_lt Nat.lt_two_pow_self) h2L
  have hblk : 4 * (w n * 2 ^ b n + 2) ^ 2 ≤ (n + 2) ^ cB := blockSum_poly_bound (hw n) h2b
  have ht1 : (b n + Nat.clog 2 (w n + 1)) * (4 * (w n * 2 ^ b n + 2) ^ 2) ≤
      (n + 2) ^ (cL + cB) := by rw [pow_add]; exact Nat.mul_le_mul hL hblk
  have ht2 : (b n + Nat.clog 2 (w n + 1) + 2 ^ (b n + Nat.clog 2 (w n + 1)) + 1) ^ 2 ≤
      (n + 2) ^ (2 * (cL + 2)) := lookup_poly_bound h2L
  exact le_trans (totalSize_modSmallCircuit_le (w n) (q n) (b n) m)
    (le_trans (Nat.add_le_add ht1 ht2) (poly_sum_le_pow le_rfl le_rfl))

/-- Uniform constant-depth polynomial-size (`TC0`) iterated multiplication of `r(n) ≤ (n + 2)^cr`
unsigned `w(n)`-bit integers with `w(n) ≤ (n + 2)^cw`, outputting `r(n) * w(n) + 1` bits
(handling all `r(n) ≥ 0`, including the empty product `1` at `r(n) = 0`). -/
theorem exists_tc0_iteratedMul_width_succ (r w : ℕ → ℕ) (cr cw : ℕ)
    (hr : ∀ n, r n ≤ (n + 2) ^ cr) (hw : ∀ n, w n ≤ (n + 2) ^ cw) :
    ∃ (d C : ℕ) (ProdC : ∀ n, Fin (r n * w n + 1) → ThresholdCircuit (Fin (r n) × Fin (w n))),
      (∀ n k, (ProdC n k).depth ≤ d) ∧
      (∀ n k, (ProdC n k).totalSize ≤ (n + 2) ^ C) ∧
      (∀ n (X : Fin (r n) × Fin (w n) → Bool),
        bitVecToNat (fun k ↦ (ProdC n k).eval X) =
          ∏ i : Fin (r n), bitVecToNat (fun k ↦ X (i, k))) := by
  classical
  let K₀ : ℕ → ℕ := fun n ↦ r n * w n + 3
  let P : ℕ → ℕ := fun n ↦ max 25000 (4 * K₀ n + 4)
  let m : ℕ → ℕ := fun n ↦ (PaperLib.Nat.primesUpTo (P n)).length
  let q : ∀ n, Fin (m n) → ℕ := fun n k ↦ (PaperLib.Nat.primesUpTo (P n))[k]
  let b : ℕ → ℕ := fun n ↦ Nat.clog 2 (P n)
  let t : ℕ → ℕ := fun n ↦ Nat.clog 2 (4 * m n + 1) + 2
  let LA : ℕ → ℕ := fun n ↦ Nat.clog 2 (m n + 1 + 1)
  let W : ℕ → ℕ := fun n ↦ m n * b n + Nat.clog 2 (m n + 1) + 1
  have hP_ge : ∀ n, 25000 ≤ P n := fun n ↦ le_max_left _ _
  have hq_prime : ∀ n k, (q n k).Prime := fun n k ↦ PaperLib.Nat.primesUpTo_getElem_prime k
  have hq_two : ∀ n k, 2 ≤ q n k := fun n k ↦ (hq_prime n k).two_le
  have hq_le : ∀ n k, q n k ≤ P n := fun n k ↦ PaperLib.Nat.primesUpTo_getElem_le k
  have hcop : ∀ n, Pairwise (Function.onFun Nat.Coprime (q n)) := fun n ↦
    PaperLib.Nat.pairwise_coprime_primesUpTo_getElem (P n)
  have hm_le : ∀ n, m n ≤ P n := fun n ↦ PaperLib.Nat.length_primesUpTo_le (P n)
  have hqb : ∀ n k, q n k ≤ 2 ^ b n := fun n k ↦
    le_trans (hq_le n k) (Nat.le_pow_clog (by decide) (P n))
  let y : ∀ n, Fin (m n) → ℕ := fun n k ↦
    (PaperLib.Ring.exists_crtInverse (hcop n) (hq_two n) k).choose
  have hy_spec : ∀ n k,
      (PaperLib.Ring.crtCofactor Finset.univ (q n) k * y n k) % q n k = 1 :=
    fun n k ↦ (PaperLib.Ring.exists_crtInverse (hcop n) (hq_two n) k).choose_spec.2
  let gdlog : ∀ n (k : Fin (m n)),
      { p : (ZMod (q n k))ˣ × (ZMod (q n k) → Fin (q n k - 1)) //
        ∀ (len : ℕ) (f : Fin len → ℕ),
          (∏ i : Fin len, (f i : ZMod (q n k))) =
            if ∃ i : Fin len, (f i : ZMod (q n k)) = 0 then 0
            else (p.1 : ZMod (q n k)) ^
              ((∑ i : Fin len, (p.2 (f i : ZMod (q n k))).val) % (q n k - 1)) } := fun n k ↦ by
    have : Fact (q n k).Prime := ⟨hq_prime n k⟩
    have hex := PaperLib.ZMod.exists_primitiveRoot_zmod (q n k)
    exact ⟨(hex.choose, hex.choose_spec.choose), hex.choose_spec.choose_spec.2⟩
  -- Polynomial bounds on P, m, b, 2^b, 2^t, 2^LA, W
  let cP := max 15 (max (cr + cw + 2) 4 + 1)
  have hP_poly : ∀ n, P n ≤ (n + 2) ^ cP := fun n ↦ by
    refine max_le ?_ ?_
    · have h25 : 25000 ≤ 2 ^ 15 := by decide
      exact le_trans h25 (le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 15)
        (Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (le_max_left _ _)))
    · have hrw : r n * w n ≤ (n + 2) ^ (cr + cw) := by
        rw [pow_add]; exact Nat.mul_le_mul (hr n) (hw n)
      have hsq : 4 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
      have h4rw : 4 * (r n * w n) ≤ (n + 2) ^ (cr + cw + 2) := by
        calc 4 * (r n * w n) ≤ (n + 2) ^ 2 * (n + 2) ^ (cr + cw) := Nat.mul_le_mul hsq hrw
          _ = (n + 2) ^ (cr + cw + 2) := by rw [← pow_add, add_comm 2 (cr + cw)]
      have h16 : 16 ≤ (n + 2) ^ 4 :=
        le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left (by omega) 4)
      have hsum := poly_sum_le_pow h4rw h16
      have hK : 4 * K₀ n + 4 = 4 * (r n * w n) + 16 := by dsimp only [K₀]; ring
      rw [hK]
      exact le_trans hsum (Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (le_max_right _ _))
  have hm_poly : ∀ n, m n ≤ (n + 2) ^ cP := fun n ↦ le_trans (hm_le n) (hP_poly n)
  let cM1 := cP + 1
  have hm1_poly : ∀ n, m n + 1 ≤ (n + 2) ^ cM1 := fun n ↦ by
    have h1 := hm_poly n; have hp1 : 1 ≤ (n + 2) ^ cP := Nat.one_le_pow _ _ (by omega)
    calc m n + 1 ≤ 2 * (n + 2) ^ cP := by omega
      _ ≤ (n + 2) * (n + 2) ^ cP := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ cM1 := by rw [← pow_succ']
  let c2b := cP + 1
  have h2b_poly : ∀ n, 2 ^ b n ≤ (n + 2) ^ c2b := fun n ↦ by
    have h1 := two_pow_clog_le_two_mul (by have := hP_ge n; omega : 1 ≤ P n)
    have h2 := hP_poly n
    calc 2 ^ b n ≤ 2 * (n + 2) ^ cP := by dsimp only [b]; omega
      _ ≤ (n + 2) * (n + 2) ^ cP := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ c2b := by rw [← pow_succ']
  have hb_poly : ∀ n, b n ≤ (n + 2) ^ c2b := fun n ↦
    le_trans (le_of_lt Nat.lt_two_pow_self) (h2b_poly n)
  let cW := max (cP + c2b) (cP + 3) + 1
  have hW_poly : ∀ n, W n ≤ (n + 2) ^ cW := fun n ↦ by
    have h1 : m n * b n ≤ (n + 2) ^ (cP + c2b) := poly_mul_le_pow (hm_poly n) (hb_poly n)
    have h2 : Nat.clog 2 (m n + 1) + 1 ≤ (n + 2) ^ (cP + 3) := by
      have hc := le_trans (le_of_lt Nat.lt_two_pow_self) (two_pow_clog_poly (hm_poly n))
      have hp1 : 1 ≤ (n + 2) ^ (cP + 2) := Nat.one_le_pow _ _ (by omega)
      calc Nat.clog 2 (m n + 1) + 1 ≤ 2 * (n + 2) ^ (cP + 2) := by omega
        _ ≤ (n + 2) * (n + 2) ^ (cP + 2) := Nat.mul_le_mul_right _ (by omega)
        _ = (n + 2) ^ (cP + 3) := by rw [← pow_succ']
    have hsum := poly_sum_le_pow h1 h2
    dsimp only [W]; omega
  -- Instantiate TC0 iterated addition for the final (m n + 1)-summand W(n)-bit sum
  obtain ⟨dAdd, CAdd, AddC, hAddD, hAddS, hAddE⟩ :=
    exists_tc0_iteratedAdd (fun n ↦ m n + 1) W cM1 cW hm1_poly hW_poly
  -- Construct the CRT circuit stages
  let remC : ∀ n (k : Fin (m n)), Fin (b n) → ThresholdCircuit (Fin (r n) × Fin (w n)) :=
    fun n k j ↦ iteratedMulModPrimeCircuit (r n) (w n) (q n k) (b n)
      (gdlog n k).1.1 (gdlog n k).1.2 j
  let aC : ∀ n (k : Fin (m n)), Fin (t n) → ThresholdCircuit (Fin (r n) × Fin (w n)) :=
    fun n k j ↦ ThresholdCircuit.composeFin
      (lookupTableCircuit (b n)
        (fun v ↦ (2 ^ t n * ((bitVecToNat v * y n k) % q n k) / q n k).testBit j.val))
      (remC n k)
  let aSummand : ∀ n, Fin (m n + 1) → Fin (t n) → ThresholdCircuit (Fin (r n) × Fin (w n)) :=
    fun n idx j ↦
      if h : idx.val < m n then aC n ⟨idx.val, h⟩ j
      else ThresholdCircuit.const (decide (j.val = t n - 1))
  let AC : ∀ n, Fin (t n + LA n) → ThresholdCircuit (Fin (r n) × Fin (w n)) := fun n u ↦
    composeProd (blockSumCircuit (m n + 1) (t n) u) (aSummand n)
  let KC : ∀ n, Fin (LA n) → ThresholdCircuit (Fin (r n) × Fin (w n)) := fun n j ↦
    AC n ⟨t n + j.val, by omega⟩
  let termC : ∀ n (k : Fin (m n)), Fin (W n) → ThresholdCircuit (Fin (r n) × Fin (w n)) :=
    fun n k j ↦ ThresholdCircuit.composeFin
      (lookupTableCircuit (b n)
        (fun v ↦ (((bitVecToNat v * y n k) % q n k) *
          PaperLib.Ring.crtCofactor Finset.univ (q n) k % 2 ^ W n).testBit j.val))
      (remC n k)
  let corrC : ∀ n, Fin (W n) → ThresholdCircuit (Fin (r n) × Fin (w n)) := fun n j ↦
    ThresholdCircuit.composeFin
      (lookupTableCircuit (LA n)
        (fun v ↦ ((2 ^ W n - bitVecToNat v * (∏ k : Fin (m n), q n k)) % 2 ^ W n).testBit j.val))
      (KC n)
  let finalSummand : ∀ n, Fin (m n + 1) → Fin (W n) → ThresholdCircuit (Fin (r n) × Fin (w n)) :=
    fun n idx j ↦ if h : idx.val < m n then termC n ⟨idx.val, h⟩ j else corrC n j
  -- Prove key width inequality r n * w n + 1 ≤ W n
  have hM_ge : ∀ n, 2 ^ K₀ n ≤ ∏ k : Fin (m n), q n k := fun n ↦
    PaperLib.Nat.two_pow_le_prod_primesUpTo (K₀ n)
  have hM_le : ∀ n, (∏ k : Fin (m n), q n k) ≤ 2 ^ (m n * b n) := fun n ↦
    calc ∏ k : Fin (m n), q n k ≤ ∏ _k : Fin (m n), 2 ^ b n :=
          Finset.prod_le_prod fun k _ ↦ hqb n k
      _ = (2 ^ b n) ^ m n := by simp
      _ = 2 ^ (m n * b n) := by rw [← pow_mul, mul_comm]
  have hrw_le_W : ∀ n, r n * w n + 1 ≤ W n := fun n ↦ by
    have hpow : 2 ^ K₀ n ≤ 2 ^ (m n * b n) := le_trans (hM_ge n) (hM_le n)
    have hle : K₀ n ≤ m n * b n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    dsimp only [K₀, W] at hle ⊢; omega
  let ProdC : ∀ n, Fin (r n * w n + 1) → ThresholdCircuit (Fin (r n) × Fin (w n)) := fun n j ↦
    composeProd (AddC n ⟨j.val, by have := hrw_le_W n; omega⟩) (finalSummand n)
  -- Uniform depth bound: dAdd + 30
  -- Uniform size exponent:
  let cLw := c2b + (cw + 2)
  let cBw := 2 * (cw + c2b + 2) + 2
  let cMod := max (cLw + cBw) (2 * (cLw + 2)) + 1
  let cD := max (c2b + cMod) (2 * (c2b + 2)) + 1
  let cBr := 2 * (cr + c2b + 2) + 2
  let cExp := max (cr + c2b + cD) cBr + 1
  let cLr := c2b + (cr + 2)
  let cPow := max (cLr + cExp) (2 * (cLr + 2)) + 1
  let cRem := max (max (max (cr + cD) (cr + 1) + 1) cPow + 1) 6 + 1
  let cTerm := max (c2b + cRem) (2 * (c2b + 2)) + 1
  let c2t := cP + 6
  let cBt := 2 * (cM1 + c2t + 2) + 2
  let cA := max (cM1 + c2t + cTerm) cBt + 1
  let cLA := cM1 + 2
  let cCorr := max (cLA + cA) (2 * (cLA + 2)) + 1
  let cFS := max cTerm cCorr
  let C := max (cM1 + cW + cFS) CAdd + 1
  refine ⟨dAdd + 30, C, ProdC, fun n j ↦ ?_, fun n j ↦ ?_, fun n X ↦ ?_⟩
  · -- Depth bound
    have hremD : ∀ k u, (remC n k u).depth ≤ 20 := fun k u ↦
      depth_iteratedMulModPrimeCircuit_le _ _ _ _ _ _ u
    have haD : ∀ k u, (aC n k u).depth ≤ 23 := fun k u ↦
      le_trans (depth_composeFin_le_of _ _ (hremD k))
        (Nat.add_le_add_right (depth_lookupTableCircuit_le _ _) 20)
    have haSD : ∀ idx u, (aSummand n idx u).depth ≤ 23 := fun idx u ↦ by
      dsimp only [aSummand]; split_ifs <;> simp [haD]
    have hAD : ∀ u, (AC n u).depth ≤ 27 := fun u ↦
      le_trans (depth_composeProd_le _ _ haSD)
        (Nat.add_le_add_right (depth_blockSumCircuit_le _ _ u) 23)
    have hKD : ∀ u, (KC n u).depth ≤ 27 := fun u ↦ hAD _
    have htermD : ∀ k u, (termC n k u).depth ≤ 23 := fun k u ↦
      le_trans (depth_composeFin_le_of _ _ (hremD k))
        (Nat.add_le_add_right (depth_lookupTableCircuit_le _ _) 20)
    have hcorrD : ∀ u, (corrC n u).depth ≤ 30 := fun u ↦
      le_trans (depth_composeFin_le_of _ _ hKD)
        (Nat.add_le_add_right (depth_lookupTableCircuit_le _ _) 27)
    have hfsD : ∀ idx u, (finalSummand n idx u).depth ≤ 30 := fun idx u ↦ by
      dsimp only [finalSummand]; split_ifs with h
      · exact le_trans (htermD ⟨idx.val, h⟩ u) (by decide)
      · exact hcorrD u
    exact le_trans (depth_composeProd_le _ _ hfsD) (Nat.add_le_add_right (hAddD n _) 30)
  · -- Polynomial total-size bound
    have h2Lw : 2 ^ (b n + Nat.clog 2 (w n + 1)) ≤ (n + 2) ^ cLw := by
      rw [pow_add, pow_add]; exact Nat.mul_le_mul (h2b_poly n) (two_pow_clog_poly (hw n))
    have hLw : b n + Nat.clog 2 (w n + 1) ≤ (n + 2) ^ cLw :=
      le_trans (le_of_lt Nat.lt_two_pow_self) h2Lw
    have hSmod : (b n + Nat.clog 2 (w n + 1)) * (4 * (w n * 2 ^ b n + 2) ^ 2) +
        (b n + Nat.clog 2 (w n + 1) + 2 ^ (b n + Nat.clog 2 (w n + 1)) + 1) ^ 2 ≤
        (n + 2) ^ cMod :=
      poly_sum_le_pow (poly_mul_le_pow hLw (blockSum_poly_bound (hw n) (h2b_poly n)))
        (lookup_poly_bound h2Lw)
    have hSd : b n * ((b n + Nat.clog 2 (w n + 1)) * (4 * (w n * 2 ^ b n + 2) ^ 2) +
        (b n + Nat.clog 2 (w n + 1) + 2 ^ (b n + Nat.clog 2 (w n + 1)) + 1) ^ 2) +
        (b n + 2 ^ b n + 1) ^ 2 ≤ (n + 2) ^ cD :=
      poly_sum_le_pow (poly_mul_le_pow (hb_poly n) hSmod) (lookup_poly_bound (h2b_poly n))
    have hSexp : r n * b n *
        (b n * ((b n + Nat.clog 2 (w n + 1)) * (4 * (w n * 2 ^ b n + 2) ^ 2) +
          (b n + Nat.clog 2 (w n + 1) + 2 ^ (b n + Nat.clog 2 (w n + 1)) + 1) ^ 2) +
          (b n + 2 ^ b n + 1) ^ 2) + 4 * (r n * 2 ^ b n + 2) ^ 2 ≤ (n + 2) ^ cExp :=
      poly_sum_le_pow (poly_mul_le_pow (poly_mul_le_pow (hr n) (hb_poly n)) hSd)
        (blockSum_poly_bound (hr n) (h2b_poly n))
    have h2Lr : 2 ^ (b n + Nat.clog 2 (r n + 1)) ≤ (n + 2) ^ cLr := by
      rw [pow_add, pow_add]; exact Nat.mul_le_mul (h2b_poly n) (two_pow_clog_poly (hr n))
    have hLr : b n + Nat.clog 2 (r n + 1) ≤ (n + 2) ^ cLr :=
      le_trans (le_of_lt Nat.lt_two_pow_self) h2Lr
    have hremS : ∀ k u, (remC n k u).totalSize ≤ (n + 2) ^ cRem := fun k u ↦ by
      refine le_trans (totalSize_iteratedMulModPrimeCircuit_le _ _ _ _ _ _ u) ?_
      have hr1 : r n + 1 ≤ (n + 2) ^ (cr + 1) := by
        have h1 := hr n; have hp1 : 1 ≤ (n + 2) ^ cr := Nat.one_le_pow _ _ (by omega)
        calc r n + 1 ≤ 2 * (n + 2) ^ cr := by omega
          _ ≤ (n + 2) * (n + 2) ^ cr := Nat.mul_le_mul_right _ (by omega)
          _ = (n + 2) ^ (cr + 1) := by rw [← pow_succ']
      have hz1 : r n * (b n * ((b n + Nat.clog 2 (w n + 1)) * (4 * (w n * 2 ^ b n + 2) ^ 2) +
          (b n + Nat.clog 2 (w n + 1) + 2 ^ (b n + Nat.clog 2 (w n + 1)) + 1) ^ 2) +
          (b n + 2 ^ b n + 1) ^ 2) + r n + 1 ≤ (n + 2) ^ (max (cr + cD) (cr + 1) + 1) := by
        rw [Nat.add_assoc]
        exact poly_sum_le_pow (poly_mul_le_pow (hr n) hSd) hr1
      have hp1 : (b n + Nat.clog 2 (r n + 1)) *
          (r n * b n * (b n * ((b n + Nat.clog 2 (w n + 1)) * (4 * (w n * 2 ^ b n + 2) ^ 2) +
            (b n + Nat.clog 2 (w n + 1) + 2 ^ (b n + Nat.clog 2 (w n + 1)) + 1) ^ 2) +
            (b n + 2 ^ b n + 1) ^ 2) + 4 * (r n * 2 ^ b n + 2) ^ 2) +
          (b n + Nat.clog 2 (r n + 1) + 2 ^ (b n + Nat.clog 2 (r n + 1)) + 1) ^ 2 ≤
          (n + 2) ^ cPow :=
        poly_sum_le_pow (poly_mul_le_pow hLr hSexp) (lookup_poly_bound h2Lr)
      have h49 : 49 ≤ (n + 2) ^ 6 :=
        le_trans (by decide : 49 ≤ 2 ^ 6) (Nat.pow_le_pow_left (by omega) 6)
      exact poly_sum_le_pow (poly_sum_le_pow hz1 hp1) h49
    have haS : ∀ k u, (aC n k u).totalSize ≤ (n + 2) ^ cTerm := fun k u ↦
      le_trans (totalSize_composeFin_le _ _ (hremS k))
        (poly_sum_le_pow (poly_mul_le_pow (hb_poly n) le_rfl)
          (le_trans (totalSize_lookupTableCircuit_le _ _) (lookup_poly_bound (h2b_poly n))))
    have haSS : ∀ idx u, (aSummand n idx u).totalSize ≤ (n + 2) ^ cTerm := fun idx u ↦ by
      dsimp only [aSummand]; split_ifs <;> simp [haS]
    have h2t : 2 ^ t n ≤ (n + 2) ^ c2t := by
      have hsq : 4 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
      have h4m : 4 * m n ≤ (n + 2) ^ (cP + 2) := by
        calc 4 * m n ≤ (n + 2) ^ 2 * (n + 2) ^ cP := Nat.mul_le_mul hsq (hm_poly n)
          _ = (n + 2) ^ (cP + 2) := by rw [← pow_add, add_comm 2 cP]
      have hclog := two_pow_clog_poly h4m
      calc 2 ^ t n = 4 * 2 ^ Nat.clog 2 (4 * m n + 1) := by
            dsimp only [t]; rw [pow_add]; ring
        _ ≤ (n + 2) ^ 2 * (n + 2) ^ (cP + 4) := Nat.mul_le_mul hsq hclog
        _ = (n + 2) ^ c2t := by rw [← pow_add]; congr 1; omega
    have ht_poly : t n ≤ (n + 2) ^ c2t := le_trans (le_of_lt Nat.lt_two_pow_self) h2t
    have hAS : ∀ u, (AC n u).totalSize ≤ (n + 2) ^ cA := fun u ↦
      le_trans (totalSize_composeProd_le _ _ haSS)
        (poly_sum_le_pow
          (poly_mul_le_pow (poly_mul_le_pow (hm1_poly n) ht_poly) le_rfl)
          (le_trans (totalSize_blockSumCircuit_le _ _ u)
            (blockSum_poly_bound (hm1_poly n) h2t)))
    have hKS : ∀ u, (KC n u).totalSize ≤ (n + 2) ^ cA := fun u ↦ hAS _
    have h2LA : 2 ^ LA n ≤ (n + 2) ^ cLA := two_pow_clog_poly (hm1_poly n)
    have hLA : LA n ≤ (n + 2) ^ cLA := le_trans (le_of_lt Nat.lt_two_pow_self) h2LA
    have htermS : ∀ k u, (termC n k u).totalSize ≤ (n + 2) ^ cTerm := fun k u ↦
      le_trans (totalSize_composeFin_le _ _ (hremS k))
        (poly_sum_le_pow (poly_mul_le_pow (hb_poly n) le_rfl)
          (le_trans (totalSize_lookupTableCircuit_le _ _) (lookup_poly_bound (h2b_poly n))))
    have hcorrS : ∀ u, (corrC n u).totalSize ≤ (n + 2) ^ cCorr := fun u ↦
      le_trans (totalSize_composeFin_le _ _ hKS)
        (poly_sum_le_pow (poly_mul_le_pow hLA le_rfl)
          (le_trans (totalSize_lookupTableCircuit_le _ _) (lookup_poly_bound h2LA)))
    have hfsS : ∀ idx u, (finalSummand n idx u).totalSize ≤ (n + 2) ^ cFS := fun idx u ↦ by
      dsimp only [finalSummand]; split_ifs with h
      · exact le_trans (htermS ⟨idx.val, h⟩ u)
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      · exact le_trans (hcorrS u)
          (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    exact le_trans (totalSize_composeProd_le _ _ hfsS)
      (poly_sum_le_pow
        (poly_mul_le_pow (poly_mul_le_pow (hm1_poly n) (hW_poly n)) le_rfl)
        (hAddS n _))
  · -- Exact evaluation correctness
    let S := ∏ i : Fin (r n), bitVecToNat (fun k ↦ X (i, k))
    let M := ∏ k : Fin (m n), q n k
    let u : Fin (m n) → ℕ := fun k ↦ (S % q n k * y n k) % q n k
    let T := ∑ k : Fin (m n), u k * PaperLib.Ring.crtCofactor Finset.univ (q n) k
    let K := T / M
    have hS_lt_pow : S < 2 ^ (r n * w n + 1) := prod_bitVecToNat_lt_succ (r n) (w n) X
    have h4S : 4 * S < M := by
      have h1 : 4 * S < 2 ^ K₀ n := by
        dsimp only [K₀]; rw [show r n * w n + 3 = (r n * w n + 1) + 2 by omega, pow_add]
        omega
      exact lt_of_lt_of_le h1 (hM_ge n)
    have hS_lt_M : S < M := by omega
    have ht2 : 2 ≤ t n := by dsimp only [t]; omega
    have htm : 4 * m n < 2 ^ t n := by
      have h1 : 4 * m n + 1 ≤ 2 ^ Nat.clog 2 (4 * m n + 1) := Nat.le_pow_clog (by decide) _
      have h2 : 2 ^ Nat.clog 2 (4 * m n + 1) ≤ 2 ^ t n :=
        Nat.pow_le_pow_right (by decide) (by dsimp only [t]; omega)
      omega
    have hmM_lt : m n * M < 2 ^ W n := by
      have h1 : m n < 2 ^ Nat.clog 2 (m n + 1) :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _)
      have h2 : m n * M < 2 ^ Nat.clog 2 (m n + 1) * 2 ^ (m n * b n) := by
        have hMpos : 0 < M := Finset.prod_pos fun k _ ↦ (hq_prime n k).pos
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hMpos)
          (Nat.mul_le_mul_left _ (hM_le n))
      have h3 : 2 ^ Nat.clog 2 (m n + 1) * 2 ^ (m n * b n) < 2 ^ W n := by
        rw [← pow_add, add_comm (Nat.clog 2 (m n + 1))]
        exact Nat.pow_lt_pow_right (by decide) (by dsimp only [W]; omega)
      exact lt_trans h2 h3
    have hremE : ∀ k : Fin (m n), bitVecToNat (fun j ↦ (remC n k j).eval X) = S % q n k :=
      fun k ↦ bitVecToNat_eval_iteratedMulModPrimeCircuit (hq_prime n k) (hqb n k)
        (gdlog n k).1.1 (gdlog n k).1.2 (gdlog n k).2 X
    have haE : ∀ k : Fin (m n),
        bitVecToNat (fun j ↦ (aC n k j).eval X) = (2 ^ t n * u k) / q n k := fun k ↦ by
      have hbits : (fun j : Fin (t n) ↦ (aC n k j).eval X) =
          natToBitVec (t n) ((2 ^ t n * u k) / q n k) := by
        ext j; rw [natToBitVec_apply]
        dsimp only [aC]; rw [ThresholdCircuit.eval_composeFin, eval_lookupTableCircuit, hremE k]
      have hlt : (2 ^ t n * u k) / q n k < 2 ^ t n := by
        refine Nat.div_lt_of_lt_mul ?_
        have huk : u k < q n k := Nat.mod_lt _ (hq_prime n k).pos
        rw [mul_comm (q n k) (2 ^ t n)]
        exact Nat.mul_lt_mul_of_pos_left huk (Nat.two_pow_pos _)
      rw [hbits, bitVecToNat_natToBitVec_of_lt hlt]
    have hAE : bitVecToNat (fun j ↦ (AC n j).eval X) =
        (∑ k : Fin (m n), (2 ^ t n * u k) / q n k) + 2 ^ (t n - 1) := by
      have hev : (fun j ↦ (AC n j).eval X) = fun j ↦
          (blockSumCircuit (m n + 1) (t n) j).eval (fun p ↦ (aSummand n p.1 p.2).eval X) := by
        ext j; exact eval_composeProd _ _ X
      rw [hev, bitVecToNat_eval_blockSumCircuit, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have heq : (fun j ↦ (aSummand n k.castSucc j).eval X) = fun j ↦ (aC n k j).eval X := by
          ext j; dsimp only [aSummand]; simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]
        rw [heq, haE k]
      · have heq : (fun j : Fin (t n) ↦ (aSummand n (Fin.last (m n)) j).eval X) =
            natToBitVec (t n) (2 ^ (t n - 1)) := by
          ext j; dsimp only [aSummand]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, ThresholdCircuit.eval_const,
            natToBitVec_apply, Nat.testBit_two_pow, eq_comm]
        have hlt : 2 ^ (t n - 1) < 2 ^ t n :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        rw [heq, bitVecToNat_natToBitVec_of_lt hlt]
    have hKE : bitVecToNat (fun j ↦ (KC n j).eval X) = K := by
      let Aval := (∑ k : Fin (m n), (2 ^ t n * u k) / q n k) + 2 ^ (t n - 1)
      have hA_lt : Aval < 2 ^ (t n + LA n) := by
        dsimp only [Aval]; rw [← hAE]; exact bitVecToNat_lt_two_pow _
      have hK_eq : Aval / 2 ^ t n = K :=
        PaperLib.Ring.crtQuotient_nat_exact (hcop n) (hq_two n) (hy_spec n) h4S ht2 htm
      have hK_lt : K < 2 ^ LA n := by
        rw [← hK_eq]; refine Nat.div_lt_of_lt_mul ?_
        rwa [← pow_add]
      have hbits : (fun j : Fin (LA n) ↦ (KC n j).eval X) = natToBitVec (LA n) K := by
        ext j
        have hbitA := congrFun (natToBitVec_bitVecToNat (fun v ↦ (AC n v).eval X))
          ⟨t n + j.val, by omega⟩
        rw [natToBitVec_apply, hAE] at hbitA
        rw [natToBitVec_apply, ← hK_eq, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
        exact hbitA.symm
      rw [hbits, bitVecToNat_natToBitVec_of_lt hK_lt]
    have htermE : ∀ k : Fin (m n),
        bitVecToNat (fun j ↦ (termC n k j).eval X) =
          (u k * PaperLib.Ring.crtCofactor Finset.univ (q n) k) % 2 ^ W n := fun k ↦ by
      have hbits : (fun j : Fin (W n) ↦ (termC n k j).eval X) =
          natToBitVec (W n) ((u k * PaperLib.Ring.crtCofactor Finset.univ (q n) k) % 2 ^ W n) := by
        ext j; rw [natToBitVec_apply]
        dsimp only [termC]
        rw [ThresholdCircuit.eval_composeFin, eval_lookupTableCircuit, hremE k]
      rw [hbits, bitVecToNat_natToBitVec_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))]
    have hcorrE : bitVecToNat (fun j ↦ (corrC n j).eval X) =
        (2 ^ W n - K * M) % 2 ^ W n := by
      have hbits : (fun j : Fin (W n) ↦ (corrC n j).eval X) =
          natToBitVec (W n) ((2 ^ W n - K * M) % 2 ^ W n) := by
        ext j; rw [natToBitVec_apply]
        dsimp only [corrC]; rw [ThresholdCircuit.eval_composeFin, eval_lookupTableCircuit, hKE]
      rw [hbits, bitVecToNat_natToBitVec_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))]
    let rawOut : Fin (W n + LA n) → Bool := fun j ↦
      (composeProd (AddC n j) (finalSummand n)).eval X
    have hrawE : bitVecToNat rawOut =
        (∑ k : Fin (m n), (u k * PaperLib.Ring.crtCofactor Finset.univ (q n) k) % 2 ^ W n) +
          (2 ^ W n - K * M) % 2 ^ W n := by
      have hev : rawOut = fun j ↦
          (AddC n j).eval (fun p ↦ (finalSummand n p.1 p.2).eval X) := by
        ext j; exact eval_composeProd _ _ X
      rw [hev, hAddE n, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have heq : (fun j ↦ (finalSummand n k.castSucc j).eval X) =
            fun j ↦ (termC n k j).eval X := by
          ext j; dsimp only [finalSummand]; simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]
        rw [heq, htermE k]
      · have heq : (fun j ↦ (finalSummand n (Fin.last (m n)) j).eval X) =
            fun j ↦ (corrC n j).eval X := by
          ext j; dsimp only [finalSummand]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
        rw [heq, hcorrE]
    have hraw_mod : bitVecToNat rawOut % 2 ^ W n = S := by
      rw [hrawE, Nat.add_mod, sum_mod_eq, Nat.mod_mod, ← Nat.add_mod]
      exact PaperLib.Ring.crtReconstruct_mod_two_pow
        (hcop n) (hq_two n) (hy_spec n) hS_lt_M hmM_lt
    have hProdBits : (fun j : Fin (r n * w n + 1) ↦ (ProdC n j).eval X) =
        natToBitVec (r n * w n + 1) S := by
      ext j
      have hjW : j.val < W n := lt_of_lt_of_le j.isLt (hrw_le_W n)
      have hbit := congrFun (natToBitVec_bitVecToNat rawOut) ⟨j.val, by omega⟩
      rw [natToBitVec_apply] at hbit
      have hmodbit : (bitVecToNat rawOut % 2 ^ W n).testBit j.val =
          (bitVecToNat rawOut).testBit j.val := by
        rw [Nat.testBit_mod_two_pow]; simp [hjW]
      rw [natToBitVec_apply, ← hraw_mod, hmodbit]
      exact hbit.symm
    rw [hProdBits, bitVecToNat_natToBitVec_of_lt hS_lt_pow]

/-- Uniform constant-depth polynomial-size (`TC0`) iterated multiplication of
`1 ≤ r(n) ≤ (n + 2)^cr` unsigned `w(n)`-bit integers with `w(n) ≤ (n + 2)^cw`,
outputting the exact `r(n) * w(n)` bits. -/
theorem exists_tc0_iteratedMul (r w : ℕ → ℕ) (cr cw : ℕ)
    (hr_pos : ∀ n, 1 ≤ r n) (hr : ∀ n, r n ≤ (n + 2) ^ cr) (hw : ∀ n, w n ≤ (n + 2) ^ cw) :
    ∃ (d C : ℕ) (ProdC : ∀ n, Fin (r n * w n) → ThresholdCircuit (Fin (r n) × Fin (w n))),
      (∀ n k, (ProdC n k).depth ≤ d) ∧
      (∀ n k, (ProdC n k).totalSize ≤ (n + 2) ^ C) ∧
      (∀ n (X : Fin (r n) × Fin (w n) → Bool),
        bitVecToNat (fun k ↦ (ProdC n k).eval X) =
          ∏ i : Fin (r n), bitVecToNat (fun k ↦ X (i, k))) := by
  obtain ⟨d, C, P, hD, hS, hE⟩ := exists_tc0_iteratedMul_width_succ r w cr cw hr hw
  refine ⟨d, C, fun n k ↦ P n k.castSucc, fun n k ↦ hD n k.castSucc,
    fun n k ↦ hS n k.castSucc, fun n X ↦ ?_⟩
  let S := ∏ i : Fin (r n), bitVecToNat (fun k ↦ X (i, k))
  have hbits : (fun k : Fin (r n * w n) ↦ (P n k.castSucc).eval X) =
      natToBitVec (r n * w n) S := by
    ext k
    have hbit := congrFun (natToBitVec_bitVecToNat (fun j ↦ (P n j).eval X)) k.castSucc
    rw [natToBitVec_apply, hE n X] at hbit
    rw [natToBitVec_apply]; exact hbit.symm
  rw [hbits, bitVecToNat_natToBitVec_of_lt (prod_bitVecToNat_lt_of_pos (hr_pos n) X)]

private lemma prod_bitVecToInt_eq {r w : ℕ} (s : Fin r → Bool) (mag : Fin r → Fin w → Bool) :
    (∏ i : Fin r, bitVecToInt (s i) (mag i)) =
      if (∑ i : Fin r, (s i).toNat).testBit 0 then
        -((∏ i : Fin r, bitVecToNat (mag i) : ℕ) : ℤ)
      else ((∏ i : Fin r, bitVecToNat (mag i) : ℕ) : ℤ) := by
  have hfactor : ∀ i : Fin r,
      bitVecToInt (s i) (mag i) = ((-1 : ℤ) ^ (s i).toNat) * (bitVecToNat (mag i) : ℤ) :=
    fun i ↦ by cases s i <;> simp [bitVecToInt_false, bitVecToInt_true]
  have hprod : (∏ i : Fin r, bitVecToInt (s i) (mag i)) =
      ((-1 : ℤ) ^ (∑ i : Fin r, (s i).toNat)) * ((∏ i : Fin r, bitVecToNat (mag i) : ℕ) : ℤ) := by
    calc ∏ i : Fin r, bitVecToInt (s i) (mag i)
      _ = ∏ i : Fin r, ((-1 : ℤ) ^ (s i).toNat * (bitVecToNat (mag i) : ℤ)) :=
        Finset.prod_congr rfl fun i _ ↦ hfactor i
      _ = (∏ i : Fin r, (-1 : ℤ) ^ (s i).toNat) * (∏ i : Fin r, (bitVecToNat (mag i) : ℤ)) :=
        Finset.prod_mul_distrib
      _ = ((-1 : ℤ) ^ (∑ i : Fin r, (s i).toNat)) *
          ((∏ i : Fin r, bitVecToNat (mag i) : ℕ) : ℤ) := by
        rw [Finset.prod_pow_eq_pow_sum]; push_cast; rfl
  rw [hprod]
  set N := ∑ i : Fin r, (s i).toNat
  rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
  · have htb : N.testBit 0 = false := by
      rw [Nat.testBit_zero, hk, ← two_mul]; simp
    have hpow : (-1 : ℤ) ^ N = 1 := by
      rw [hk, ← two_mul, pow_mul]; norm_num
    rw [htb, hpow]; simp
  · have htb : N.testBit 0 = true := by
      rw [Nat.testBit_zero, hk]; simp
    have hpow : (-1 : ℤ) ^ N = -1 := by
      rw [hk, pow_add, pow_mul]; norm_num
    rw [htb, hpow]; simp

/-- Uniform constant-depth polynomial-size (`TC0`) iterated multiplication of `r(n) ≤ (n + 2)^cr`
signed-magnitude `w(n)`-bit integers with `w(n) ≤ (n + 2)^cw`, outputting `r(n) * w(n) + 1`
magnitude bits (handling all `r(n) ≥ 0`). -/
theorem exists_tc0_intIteratedMul_width_succ (r w : ℕ → ℕ) (cr cw : ℕ)
    (hr : ∀ n, r n ≤ (n + 2) ^ cr) (hw : ∀ n, w n ≤ (n + 2) ^ cw) :
    ∃ (d C : ℕ)
      (SignC : ∀ n, ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n))))
      (MagC : ∀ n, Fin (r n * w n + 1) →
        ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n)))),
      (∀ n, (SignC n).depth ≤ d) ∧
      (∀ n k, (MagC n k).depth ≤ d) ∧
      (∀ n, (SignC n).totalSize ≤ (n + 2) ^ C) ∧
      (∀ n k, (MagC n k).totalSize ≤ (n + 2) ^ C) ∧
      (∀ n (s : Fin (r n) → Bool) (mag : Fin (r n) → Fin (w n) → Bool),
        let X : Fin (r n) × (Unit ⊕ Fin (w n)) → Bool :=
          fun p ↦ signedInput (s p.1) (mag p.1) p.2
        bitVecToInt ((SignC n).eval X) (fun k ↦ (MagC n k).eval X) =
          ∏ i : Fin (r n), bitVecToInt (s i) (mag i)) := by
  obtain ⟨d₀, C₀, ProdC, hD₀, hS₀, hE₀⟩ := exists_tc0_iteratedMul_width_succ r w cr cw hr hw
  let SignC : ∀ n, ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n))) := fun n ↦
    (thresholdParityCircuit (r n)).mapInput (fun i : Fin (r n) ↦ (i, .inl ()))
  let MagC : ∀ n, Fin (r n * w n + 1) →
      ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n))) := fun n k ↦
    (ProdC n k).mapInput (fun p : Fin (r n) × Fin (w n) ↦ (p.1, .inr p.2))
  let Cpar := 2 * (cr + 3) + 2
  refine ⟨max d₀ 4, max C₀ Cpar, SignC, MagC, fun n ↦ ?_, fun n k ↦ ?_,
    fun n ↦ ?_, fun n k ↦ ?_, fun n s mag ↦ ?_⟩
  · dsimp only [SignC]; rw [ThresholdCircuit.depth_mapInput]
    exact le_trans (depth_thresholdParityCircuit_le (r n)) (le_max_right _ _)
  · dsimp only [MagC]; rw [ThresholdCircuit.depth_mapInput]
    exact le_trans (hD₀ n k) (le_max_left _ _)
  · dsimp only [SignC]; rw [ThresholdCircuit.totalSize_mapInput]
    have h1 : 4 * (2 * r n + 2) ^ 2 ≤ (n + 2) ^ Cpar := by
      have h21 : (2 ^ 1 : ℕ) ≤ (n + 2) ^ 1 := Nat.pow_le_pow_left (by omega) 1
      simpa [mul_comm] using blockSum_poly_bound (hr n) h21
    exact le_trans (totalSize_thresholdParityCircuit_le (r n))
      (le_trans h1 (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  · dsimp only [MagC]; rw [ThresholdCircuit.totalSize_mapInput]
    exact le_trans (hS₀ n k) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · intro X
    have hsign : (SignC n).eval X = (∑ i : Fin (r n), (s i).toNat).testBit 0 := by
      dsimp only [SignC]; rw [ThresholdCircuit.eval_mapInput]
      simpa [X, Function.comp_def, signedInput_inl] using
        eval_thresholdParityCircuit (r n) s
    have hmag : bitVecToNat (fun k ↦ (MagC n k).eval X) =
        ∏ i : Fin (r n), bitVecToNat (mag i) := by
      have hev : (fun k ↦ (MagC n k).eval X) =
          fun k ↦ (ProdC n k).eval (fun p ↦ mag p.1 p.2) := by
        ext k; dsimp only [MagC]; rw [ThresholdCircuit.eval_mapInput]
        congr 1; ext p; simp [X, signedInput_inr]
      rw [hev, hE₀ n]
    rw [bitVecToInt_def, hsign, hmag, prod_bitVecToInt_eq]

/-- Uniform constant-depth polynomial-size (`TC0`) iterated multiplication of
`1 ≤ r(n) ≤ (n + 2)^cr` signed-magnitude `w(n)`-bit integers with `w(n) ≤ (n + 2)^cw`,
outputting the exact `r(n) * w(n)` magnitude bits. -/
theorem exists_tc0_intIteratedMul (r w : ℕ → ℕ) (cr cw : ℕ)
    (hr_pos : ∀ n, 1 ≤ r n) (hr : ∀ n, r n ≤ (n + 2) ^ cr) (hw : ∀ n, w n ≤ (n + 2) ^ cw) :
    ∃ (d C : ℕ)
      (SignC : ∀ n, ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n))))
      (MagC : ∀ n, Fin (r n * w n) →
        ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n)))),
      (∀ n, (SignC n).depth ≤ d) ∧
      (∀ n k, (MagC n k).depth ≤ d) ∧
      (∀ n, (SignC n).totalSize ≤ (n + 2) ^ C) ∧
      (∀ n k, (MagC n k).totalSize ≤ (n + 2) ^ C) ∧
      (∀ n (s : Fin (r n) → Bool) (mag : Fin (r n) → Fin (w n) → Bool),
        let X : Fin (r n) × (Unit ⊕ Fin (w n)) → Bool :=
          fun p ↦ signedInput (s p.1) (mag p.1) p.2
        bitVecToInt ((SignC n).eval X) (fun k ↦ (MagC n k).eval X) =
          ∏ i : Fin (r n), bitVecToInt (s i) (mag i)) := by
  obtain ⟨d, C, SignC, MagC, hDS, hDM, hSS, hSM, hE⟩ :=
    exists_tc0_intIteratedMul_width_succ r w cr cw hr hw
  obtain ⟨d₁, C₁, ProdC, hD₁, hS₁, hE₁⟩ := exists_tc0_iteratedMul r w cr cw hr_pos hr hw
  let MagC' : ∀ n, Fin (r n * w n) → ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n))) :=
    fun n k ↦ (ProdC n k).mapInput (fun p : Fin (r n) × Fin (w n) ↦ (p.1, .inr p.2))
  refine ⟨max d d₁, max C C₁, SignC, MagC', fun n ↦ le_trans (hDS n) (le_max_left _ _),
    fun n k ↦ ?_, fun n ↦ le_trans (hSS n) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)),
    fun n k ↦ ?_, fun n s mag ↦ ?_⟩
  · dsimp only [MagC']; rw [ThresholdCircuit.depth_mapInput]
    exact le_trans (hD₁ n k) (le_max_right _ _)
  · dsimp only [MagC']; rw [ThresholdCircuit.totalSize_mapInput]
    exact le_trans (hS₁ n k) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  · intro X
    have hE' := hE n s mag
    have hmag_eq : bitVecToNat (fun k ↦ (MagC' n k).eval X) =
        bitVecToNat (fun k ↦ (MagC n k).eval X) := by
      have h1 : bitVecToNat (fun k ↦ (MagC' n k).eval X) =
          ∏ i : Fin (r n), bitVecToNat (mag i) := by
        have hev : (fun k ↦ (MagC' n k).eval X) =
            fun k ↦ (ProdC n k).eval (fun p ↦ mag p.1 p.2) := by
          ext k; dsimp only [MagC']; rw [ThresholdCircuit.eval_mapInput]
          congr 1; ext p; simp [X, signedInput_inr]
        rw [hev, hE₁ n]
      have h2 : bitVecToNat (fun k ↦ (MagC n k).eval X) =
          ∏ i : Fin (r n), bitVecToNat (mag i) := by
        have hpos : (bitVecToInt ((SignC n).eval X) (fun k ↦ (MagC n k).eval X)).natAbs =
            (∏ i : Fin (r n), bitVecToInt (s i) (mag i)).natAbs := congrArg Int.natAbs hE'
        rw [bitVecToInt_def, prod_bitVecToInt_eq] at hpos
        split_ifs at hpos <;>
          simp only [Int.natAbs_neg, Int.natAbs_natCast] at hpos <;> exact hpos
      rw [h1, h2]
    rw [bitVecToInt_def, hmag_eq, ← bitVecToInt_def]; exact hE'

/-! ### 6. Non-vacuity witnesses -/

/-- Concrete witness: `modSmallCircuit 4 5 3` computes `13 % 5 = 3` in depth at most $7$. -/
theorem modSmall_fourBit_witness :
    let x : Fin 4 → Bool := natToBitVec 4 13
    (∀ m : Fin 3, (modSmallCircuit 4 5 3 m).depth ≤ 7) ∧
      bitVecToNat (fun m ↦ (modSmallCircuit 4 5 3 m).eval x) = 3 := by
  refine ⟨fun m ↦ depth_modSmallCircuit_le 4 5 3 m, ?_⟩
  rw [bitVecToNat_eval_modSmallCircuit (by decide) (by decide),
    bitVecToNat_natToBitVec_of_lt (by decide : 13 < 2 ^ 4)]

/-- Concrete witness: `exists_tc0_iteratedMul` instantiates non-vacuously on three $3$-bit
unsigned integers `3 * 5 * 6 = 90`. -/
theorem iteratedMul_three_unsigned_witness :
    ∃ (d C : ℕ) (ProdC : Fin 9 → ThresholdCircuit (Fin 3 × Fin 3)),
      (∀ k, (ProdC k).depth ≤ d) ∧
      (∀ k, (ProdC k).totalSize ≤ 2 ^ C) ∧
      bitVecToNat (fun k ↦ (ProdC k).eval
        (fun p ↦ natToBitVec 3 (![3, 5, 6] p.1) p.2)) = 90 := by
  obtain ⟨d, C, ProdC, hD, hS, hE⟩ :=
    exists_tc0_iteratedMul (fun _ ↦ 3) (fun _ ↦ 3) 2 2
      (fun _ ↦ by decide) (fun n ↦ by rw [sq]; nlinarith) (fun n ↦ by rw [sq]; nlinarith)
  refine ⟨d, C, ProdC 0, fun k ↦ hD 0 k, fun k ↦ hS 0 k, ?_⟩
  rw [hE 0, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [bitVecToNat_natToBitVec_of_lt (by decide : 3 < 2 ^ 3),
    bitVecToNat_natToBitVec_of_lt (by decide : 5 < 2 ^ 3),
    bitVecToNat_natToBitVec_of_lt (by decide : 6 < 2 ^ 3)]
  norm_num

/-- Concrete witness: `exists_tc0_intIteratedMul` instantiates non-vacuously on three $3$-bit
signed-magnitude integers `(-3) * 5 * 6 = -90`. -/
theorem intIteratedMul_three_signed_witness :
    ∃ (d C : ℕ)
      (SignC : ThresholdCircuit (Fin 3 × (Unit ⊕ Fin 3)))
      (MagC : Fin 9 → ThresholdCircuit (Fin 3 × (Unit ⊕ Fin 3))),
      SignC.depth ≤ d ∧
      (∀ k, (MagC k).depth ≤ d) ∧
      SignC.totalSize ≤ 2 ^ C ∧
      (∀ k, (MagC k).totalSize ≤ 2 ^ C) ∧
      let s : Fin 3 → Bool := ![true, false, false]
      let mag : Fin 3 → Fin 3 → Bool := fun i ↦ natToBitVec 3 (![3, 5, 6] i)
      let X : Fin 3 × (Unit ⊕ Fin 3) → Bool := fun p ↦ signedInput (s p.1) (mag p.1) p.2
      bitVecToInt (SignC.eval X) (fun k ↦ (MagC k).eval X) = -90 := by
  obtain ⟨d, C, SignC, MagC, hDS, hDM, hSS, hSM, hE⟩ :=
    exists_tc0_intIteratedMul (fun _ ↦ 3) (fun _ ↦ 3) 2 2
      (fun _ ↦ by decide) (fun n ↦ by rw [sq]; nlinarith) (fun n ↦ by rw [sq]; nlinarith)
  refine ⟨d, C, SignC 0, MagC 0, hDS 0, fun k ↦ hDM 0 k, hSS 0, fun k ↦ hSM 0 k, ?_⟩
  dsimp only
  have h0 := hE 0 ![true, false, false] (fun i ↦ natToBitVec 3 (![3, 5, 6] i))
  dsimp only at h0
  rw [h0, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    bitVecToInt_true, bitVecToInt_false]
  rw [bitVecToNat_natToBitVec_of_lt (by decide : 3 < 2 ^ 3),
    bitVecToNat_natToBitVec_of_lt (by decide : 5 < 2 ^ 3),
    bitVecToNat_natToBitVec_of_lt (by decide : 6 < 2 ^ 3)]
  norm_num

end Computability

end
