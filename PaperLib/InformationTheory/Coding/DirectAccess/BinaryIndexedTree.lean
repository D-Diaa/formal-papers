module

public import PaperLib.InformationTheory.Coding.DirectAccess.BinaryWord

/-!
# Dyadic Odd-Block Binary Indexed Trees

Ryabko's simplified binary indexed tree $\hat{Q}$ over power-of-two arrays
$y : \mathrm{Fin}\,(2^\nu) \to \mathbb{N}$, exact $(2^\nu(\sigma + 1) - 1)$-bit serialization,
streaming entry decoding, and $O(\nu)$-step prefix-sum query algorithm.

## Main definitions

* `PaperLib.InformationTheory.bitLevelCount`, `PaperLib.InformationTheory.hatQ`:
  odd-indexed dyadic block counts and block sums $\hat{Q}(d, q)$.
* `PaperLib.InformationTheory.encodeBitLevel`,
  `PaperLib.InformationTheory.encodeBinaryIndexedTree`,
  `PaperLib.InformationTheory.bitLevelOffset`,
  `PaperLib.InformationTheory.decodeBinaryIndexedTreeEntry`: packed bit-level serialization,
  cumulative offsets, and constant-offset streaming entry decoder.
* `PaperLib.InformationTheory.bitPrefixSum`: big-endian $O(\nu)$-step prefix-sum query algorithm.

## Main results

* `PaperLib.InformationTheory.hatQ_lt_two_pow`: strict $2^{\sigma + d}$ block-sum bound.
* `PaperLib.InformationTheory.length_encodeBitLevel`,
  `PaperLib.InformationTheory.length_encodeBinaryIndexedTree`,
  `PaperLib.InformationTheory.length_encodeBinaryIndexedTree_lt`: exact serialized bit-length
  $2^\nu(\sigma + 1) - 1 < 2^\nu(\sigma + 1)$.
* `PaperLib.InformationTheory.decodeBinaryIndexedTreeEntry_append`: lossless streaming entry
  recovery regardless of trailing bits.
* `PaperLib.InformationTheory.bitPrefixSum_eq_sum`,
  `PaperLib.InformationTheory.bitPrefixSum_decodeBinaryIndexedTree`: exact prefix-sum query
  correctness and end-to-end packed decoding recovery.

## References

* B. Ya. Ryabko, *A fast on-line adaptive code*, IEEE Transactions on Information Theory **38**(4)
  (1992), 1400–1404, `doi:10.1109/18.144725`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, `ISBN 978-0-471-24195-9`, `doi:10.1002/047174882x`.
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### Dyadic odd-block sums -/

/-- Number of stored odd-indexed blocks at level `d` ($0 \le d \le \nu$) in a binary indexed tree
of order `ν`: equals `2 ^ (ν - d - 1)` for `d < ν` and `1` for the top level `d = ν`. -/
def bitLevelCount (ν d : ℕ) : ℕ :=
  (2 ^ (ν - d) + 1) / 2

/-- Definitional unfolding of `bitLevelCount`. -/
lemma bitLevelCount_def (ν d : ℕ) : bitLevelCount ν d = (2 ^ (ν - d) + 1) / 2 := by rfl

/-- At the top level `d = ν`, there is `1` stored block sum. -/
@[simp, grind =] lemma bitLevelCount_self (ν : ℕ) : bitLevelCount ν ν = 1 := by
  simp [bitLevelCount]

/-- At levels `d < ν`, there are `2 ^ (ν - d - 1)` stored odd-indexed block sums. -/
@[simp] lemma bitLevelCount_of_lt {ν d : ℕ} (hd : d < ν) :
    bitLevelCount ν d = 2 ^ (ν - d - 1) := by
  have hpow : 2 ^ (ν - d) = 2 * 2 ^ (ν - d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [bitLevelCount, hpow]
  omega

/-- Every level `d` has strictly positive block count `bitLevelCount ν d`. -/
lemma bitLevelCount_pos (ν d : ℕ) : 0 < bitLevelCount ν d := by
  by_cases hd : d < ν
  · rw [bitLevelCount_of_lt hd]
    positivity
  · have h0 : ν - d = 0 := by omega
    simp [bitLevelCount, h0]

/-- Upper endpoint bound `(2 * q + 1) * 2 ^ d ≤ 2 ^ ν` for every valid entry `(d, q)`. -/
lemma two_mul_add_one_mul_two_pow_le {ν d q : ℕ} (hd : d ≤ ν) (hq : q < bitLevelCount ν d) :
    (2 * q + 1) * 2 ^ d ≤ 2 ^ ν := by
  by_cases hdv : d = ν
  · subst hdv
    rw [bitLevelCount_self, Nat.lt_one_iff] at hq
    subst hq
    simp
  · have hd_lt : d < ν := lt_of_le_of_ne hd hdv
    rw [bitLevelCount_of_lt hd_lt] at hq
    have hpow : 2 ^ (ν - d) = 2 * 2 ^ (ν - d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hle1 : 2 * q + 1 ≤ 2 ^ (ν - d) := by omega
    calc
      (2 * q + 1) * 2 ^ d ≤ 2 ^ (ν - d) * 2 ^ d := Nat.mul_le_mul_right _ hle1
      _ = 2 ^ ν := by rw [← pow_add, Nat.sub_add_cancel hd]

/-- Odd-indexed dyadic block sum $\hat{Q}^{d+1}_{2q+1}$ of `y : Fin (2 ^ ν) → ℕ`: sums `y t`
over `2 * q * 2 ^ d ≤ t.val < (2 * q + 1) * 2 ^ d`. -/
def hatQ (ν : ℕ) (y : Fin (2 ^ ν) → ℕ) (d q : ℕ) : ℕ :=
  ∑ t : Fin (2 ^ ν), if 2 * q * 2 ^ d ≤ t.val ∧ t.val < (2 * q + 1) * 2 ^ d then y t else 0

/-- Definitional unfolding of `hatQ`. -/
lemma hatQ_def (ν : ℕ) (y : Fin (2 ^ ν) → ℕ) (d q : ℕ) :
    hatQ ν y d q =
      ∑ t : Fin (2 ^ ν),
        if 2 * q * 2 ^ d ≤ t.val ∧ t.val < (2 * q + 1) * 2 ^ d then y t else 0 :=
  by rfl

/-- Strict bit-width bound: if `∀ t, y t < 2 ^ σ`, then `hatQ ν y d q < 2 ^ (σ + d)` for every
`d ≤ ν` and `q < bitLevelCount ν d`. -/
theorem hatQ_lt_two_pow {ν σ : ℕ} {y : Fin (2 ^ ν) → ℕ} (hy : ∀ t, y t < 2 ^ σ)
    {d q : ℕ} (hd : d ≤ ν) (hq : q < bitLevelCount ν d) :
    hatQ ν y d q < 2 ^ (σ + d) := by
  classical
  have hend : (2 * q + 1) * 2 ^ d ≤ 2 ^ ν := two_mul_add_one_mul_two_pow_le hd hq
  let S : Finset (Fin (2 ^ ν)) :=
    Finset.univ.filter fun t : Fin (2 ^ ν) ↦ 2 * q * 2 ^ d ≤ t.val ∧ t.val < (2 * q + 1) * 2 ^ d
  have hsum_S : hatQ ν y d q = ∑ t ∈ S, y t := by
    rw [hatQ_def, ← Finset.sum_filter]
  let f : Fin (2 ^ d) → Fin (2 ^ ν) := fun k ↦
    ⟨2 * q * 2 ^ d + k.val, by
      have hk := k.isLt
      have hmul : (2 * q + 1) * 2 ^ d = 2 * q * 2 ^ d + 2 ^ d := by ring
      omega⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp [f] at hv
    omega)
  have hS_eq : S = Finset.univ.image f := by
    ext t
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      have hmul : (2 * q + 1) * 2 ^ d = 2 * q * 2 ^ d + 2 ^ d := by ring
      have hk_lt : t.val - 2 * q * 2 ^ d < 2 ^ d := by omega
      exact ⟨⟨t.val - 2 * q * 2 ^ d, hk_lt⟩, Fin.ext (by
        dsimp [f]
        omega)⟩
    · rintro ⟨k, rfl⟩
      have hk := k.isLt
      have hmul : (2 * q + 1) * 2 ^ d = 2 * q * 2 ^ d + 2 ^ d := by ring
      dsimp [f]
      omega
  have hS_card : S.card = 2 ^ d := by
    rw [hS_eq, Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_fin]
  have hsum_le : ∑ t ∈ S, (y t + 1) ≤ S.card * 2 ^ σ := by
    calc
      ∑ t ∈ S, (y t + 1) ≤ ∑ _t ∈ S, 2 ^ σ :=
        Finset.sum_le_sum fun t _ ↦ Nat.succ_le_of_lt (hy t)
      _ = S.card * 2 ^ σ := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_split : ∑ t ∈ S, (y t + 1) = (∑ t ∈ S, y t) + S.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hpow_mul : 2 ^ d * 2 ^ σ = 2 ^ (σ + d) := by rw [← pow_add, add_comm]
  rw [hS_card, hpow_mul] at hsum_le
  rw [hS_card] at hsum_split
  omega

/-! ### Packed bit-level serialization and lossless entry decoding -/

/-- Concatenated `(σ + d)`-bit big-endian words of all stored entries at level `d`. -/
def encodeBitLevel (ν σ : ℕ) (y : Fin (2 ^ ν) → ℕ) (d : ℕ) : List Bool :=
  (List.finRange (bitLevelCount ν d)).flatMap fun q ↦
    PaperLib.Nat.binWord (σ + d) (hatQ ν y d q.val)

/-- Definitional unfolding of `encodeBitLevel`. -/
lemma encodeBitLevel_def (ν σ : ℕ) (y : Fin (2 ^ ν) → ℕ) (d : ℕ) :
    encodeBitLevel ν σ y d =
      (List.finRange (bitLevelCount ν d)).flatMap fun q ↦
        PaperLib.Nat.binWord (σ + d) (hatQ ν y d q.val) := by rfl

/-- Exact bit-length of level `d` in the packed binary indexed tree. -/
@[simp, grind =] theorem length_encodeBitLevel (ν σ : ℕ) (y : Fin (2 ^ ν) → ℕ) (d : ℕ) :
    (encodeBitLevel ν σ y d).length = bitLevelCount ν d * (σ + d) := by
  rw [encodeBitLevel_def, List.length_flatMap]
  have hmap : ((List.finRange (bitLevelCount ν d)).map fun q ↦
      (PaperLib.Nat.binWord (σ + d) (hatQ ν y d q.val)).length) =
      List.replicate (bitLevelCount ν d) (σ + d) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    simp [PaperLib.Nat.length_binWord]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Packed binary representation of the complete odd-block binary indexed tree $\hat{Q}$
across levels `d = 0, ..., ν`. -/
def encodeBinaryIndexedTree (ν σ : ℕ) (y : Fin (2 ^ ν) → ℕ) : List Bool :=
  (List.finRange (ν + 1)).flatMap fun d ↦ encodeBitLevel ν σ y d.val

/-- Definitional unfolding of `encodeBinaryIndexedTree`. -/
lemma encodeBinaryIndexedTree_def (ν σ : ℕ) (y : Fin (2 ^ ν) → ℕ) :
    encodeBinaryIndexedTree ν σ y =
      (List.finRange (ν + 1)).flatMap fun d ↦ encodeBitLevel ν σ y d.val := by rfl

private lemma sum_bitLevelCount_mul (ν : ℕ) :
    ∀ σ : ℕ, (∑ d : Fin (ν + 1), bitLevelCount ν d.val * (σ + d.val)) = 2 ^ ν * (σ + 1) - 1 := by
  induction ν with
  | zero =>
    intro σ
    simp
  | succ ν ih =>
    intro σ
    rw [Fin.sum_univ_succ]
    have h0 : bitLevelCount (ν + 1) (0 : Fin (ν + 2)).val * (σ + (0 : Fin (ν + 2)).val) =
        2 ^ ν * σ := by
      simp
    have hrest : (∑ d : Fin (ν + 1),
        bitLevelCount (ν + 1) d.succ.val * (σ + d.succ.val)) =
        2 ^ ν * (σ + 2) - 1 := by
      have hcongr : (∑ d : Fin (ν + 1),
          bitLevelCount (ν + 1) d.succ.val * (σ + d.succ.val)) =
          ∑ d : Fin (ν + 1), bitLevelCount ν d.val * ((σ + 1) + d.val) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hcnt : bitLevelCount (ν + 1) d.succ.val = bitLevelCount ν d.val := by
          simp [bitLevelCount]
        rw [hcnt, Fin.val_succ]
        ring
      rw [hcongr, ih (σ + 1)]
    have h2v_pos : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
    have hpow_succ : 2 ^ (ν + 1) = 2 ^ ν * 2 := pow_succ 2 ν
    have halg1 : 2 ^ ν * (σ + 2) = 2 ^ ν * σ + 2 * 2 ^ ν := by ring
    have halg2 : 2 ^ (ν + 1) * (σ + 1) = 2 ^ ν * σ + 2 ^ ν * σ + 2 * 2 ^ ν := by
      rw [hpow_succ]; ring
    rw [h0, hrest]
    omega

/-- Exact bit-length of `encodeBinaryIndexedTree ν σ y`: equals `2 ^ ν * (σ + 1) - 1`. -/
@[simp, grind =] theorem length_encodeBinaryIndexedTree (ν σ : ℕ) (y : Fin (2 ^ ν) → ℕ) :
    (encodeBinaryIndexedTree ν σ y).length = 2 ^ ν * (σ + 1) - 1 := by
  rw [encodeBinaryIndexedTree_def, List.length_flatMap]
  have hmap : ((List.finRange (ν + 1)).map fun d : Fin (ν + 1) ↦
      (encodeBitLevel ν σ y d.val).length) =
      List.ofFn fun d : Fin (ν + 1) ↦ bitLevelCount ν d.val * (σ + d.val) := by
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun d _ ↦ length_encodeBitLevel ν σ y d.val
  rw [hmap, List.sum_ofFn, sum_bitLevelCount_mul]

/-- Strict bit-length bound: `(encodeBinaryIndexedTree ν σ y).length < 2 ^ ν * (σ + 1)`
(strictly less than $N(\sigma + 1)$ bits for all $N = 2^\nu$ and $\sigma \ge 0$). -/
theorem length_encodeBinaryIndexedTree_lt (ν σ : ℕ) (y : Fin (2 ^ ν) → ℕ) :
    (encodeBinaryIndexedTree ν σ y).length < 2 ^ ν * (σ + 1) := by
  rw [length_encodeBinaryIndexedTree]
  have h1 : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ ν * (σ + 1) := Nat.mul_pos h1 (by omega)
  omega

/-- Starting bit offset of level `d` inside `encodeBinaryIndexedTree ν σ y`. -/
def bitLevelOffset (ν σ d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range d, bitLevelCount ν i * (σ + i)

/-- Definitional unfolding of `bitLevelOffset`. -/
lemma bitLevelOffset_def (ν σ d : ℕ) :
    bitLevelOffset ν σ d = ∑ i ∈ Finset.range d, bitLevelCount ν i * (σ + i) := by rfl

/-- Constant-offset streaming decoder reading entry `(d, q)` from a packed binary indexed tree
bitstream `bits`. -/
def decodeBinaryIndexedTreeEntry (ν σ : ℕ) (bits : List Bool) (d q : ℕ) : ℕ :=
  PaperLib.Nat.ofBinWord ((bits.drop (bitLevelOffset ν σ d + q * (σ + d))).take (σ + d))

/-- Definitional unfolding of `decodeBinaryIndexedTreeEntry`. -/
lemma decodeBinaryIndexedTreeEntry_def (ν σ : ℕ) (bits : List Bool) (d q : ℕ) :
    decodeBinaryIndexedTreeEntry ν σ bits d q =
      PaperLib.Nat.ofBinWord ((bits.drop (bitLevelOffset ν σ d + q * (σ + d))).take (σ + d)) := by
  rfl

private lemma drop_flatMap_finRange :
    ∀ (n : ℕ) (f : ℕ → List Bool) (w : ℕ → ℕ)
      (_hw : ∀ i, (f i).length = w i)
      (d : ℕ) (_hd : d < n) (off : ℕ) (rest : List Bool),
      ((List.finRange n).flatMap (fun i : Fin n ↦ f i.val) ++ rest).drop
        ((∑ i ∈ Finset.range d, w i) + off) =
      (f d ++ ((List.finRange (n - d - 1)).flatMap
        (fun k : Fin (n - d - 1) ↦ f (d + 1 + k.val)) ++ rest)).drop off
  | 0, _, _, _, d, hd, _, _ => absurd hd (Nat.not_lt_zero d)
  | n + 1, f, w, hw, 0, _, off, rest => by
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
    rw [List.finRange_succ, List.flatMap_cons, Fin.val_zero, List.append_assoc, List.flatMap_map]
    have hfn : (fun a : Fin n ↦ f a.succ.val) = fun k : Fin n ↦ f (1 + k.val) :=
      funext fun k ↦ by rw [Fin.val_succ, Nat.add_comm]
    rw [show n + 1 - 1 = n by omega, hfn]
  | n + 1, f, w, hw, d + 1, hd, off, rest => by
    rw [Finset.sum_range_succ', add_comm _ (w 0), add_assoc,
      List.finRange_succ, List.flatMap_cons, Fin.val_zero, List.append_assoc, ← List.drop_drop,
      List.drop_left' (hw 0), List.flatMap_map]
    have hd' : d < n := Nat.succ_lt_succ_iff.mp hd
    have ih := drop_flatMap_finRange n (fun i ↦ f (i + 1)) (fun i ↦ w (i + 1))
      (fun i ↦ hw (i + 1)) d hd' off rest
    have hsub : n + 1 - (d + 1) - 1 = n - d - 1 := by omega
    rw [hsub]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- Streaming recovery of `hatQ ν y d q` from `encodeBinaryIndexedTree ν σ y ++ rest` for any
trailing bit word `rest`. -/
theorem decodeBinaryIndexedTreeEntry_append {ν σ : ℕ} {y : Fin (2 ^ ν) → ℕ}
    (hy : ∀ t, y t < 2 ^ σ) {d q : ℕ} (hd : d ≤ ν) (hq : q < bitLevelCount ν d)
    (rest : List Bool) :
    decodeBinaryIndexedTreeEntry ν σ (encodeBinaryIndexedTree ν σ y ++ rest) d q =
      hatQ ν y d q := by
  rw [decodeBinaryIndexedTreeEntry_def, encodeBinaryIndexedTree_def, bitLevelOffset_def]
  have hd_lt : d < ν + 1 := Nat.lt_succ_of_le hd
  have hdrop1 := drop_flatMap_finRange (ν + 1) (encodeBitLevel ν σ y)
    (fun i ↦ bitLevelCount ν i * (σ + i)) (length_encodeBitLevel ν σ y) d hd_lt
    (q * (σ + d)) rest
  rw [hdrop1, encodeBitLevel_def]
  have hq_sum : q * (σ + d) = (∑ _i ∈ Finset.range q, (σ + d)) + 0 := by
    simp [Finset.sum_const]
  rw [hq_sum]
  let tail : List Bool :=
    (List.finRange (ν + 1 - d - 1)).flatMap
      (fun k : Fin (ν + 1 - d - 1) ↦ encodeBitLevel ν σ y (d + 1 + k.val)) ++ rest
  have hdrop2 := drop_flatMap_finRange (bitLevelCount ν d)
    (fun idx ↦ PaperLib.Nat.binWord (σ + d) (hatQ ν y d idx)) (fun _ ↦ σ + d)
    (fun idx ↦ PaperLib.Nat.length_binWord (σ + d) (hatQ ν y d idx)) q hq 0 tail
  change PaperLib.Nat.ofBinWord ((((List.finRange (bitLevelCount ν d)).flatMap
    (fun idx : Fin (bitLevelCount ν d) ↦ PaperLib.Nat.binWord (σ + d) (hatQ ν y d idx)) ++
      tail).drop
    ((∑ _i ∈ Finset.range q, (σ + d)) + 0)).take (σ + d)) = hatQ ν y d q
  rw [hdrop2, List.drop_zero,
    List.take_left' (PaperLib.Nat.length_binWord (σ + d) (hatQ ν y d q))]
  exact PaperLib.Nat.ofBinWord_binWord (hatQ_lt_two_pow hy hd hq)

/-! ### $O(\nu)$-step prefix-sum query algorithm -/

/-- Ryabko's $O(\nu)$-step prefix-sum query algorithm over $\hat{Q}$: scans the $(\nu + 1)$-bit
big-endian representation `PaperLib.Nat.binWord (ν + 1) j` from most significant bit to least
significant bit, accumulating `S` using only odd-indexed entries `getQ d T` when the current bit is
`true`. -/
def bitPrefixSum (ν : ℕ) (getQ : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  ((PaperLib.Nat.binWord (ν + 1) j).foldl
    (fun (st : ℕ × ℕ × ℕ) (b : Bool) ↦
      let (d, S, T) := st
      let α := if b then 1 else 0
      (d - 1, if b then S + getQ d T else S, 2 * T + α))
    (ν, 0, 0)).2.1

/-- Definitional unfolding of `bitPrefixSum`. -/
lemma bitPrefixSum_def (ν : ℕ) (getQ : ℕ → ℕ → ℕ) (j : ℕ) :
    bitPrefixSum ν getQ j =
      ((PaperLib.Nat.binWord (ν + 1) j).foldl
        (fun (st : ℕ × ℕ × ℕ) (b : Bool) ↦
          let (d, S, T) := st
          let α := if b then 1 else 0
          (d - 1, if b then S + getQ d T else S, 2 * T + α))
        (ν, 0, 0)).2.1 := by rfl

private lemma bitPrefixSum_foldl_invariant {ν : ℕ} (y : Fin (2 ^ ν) → ℕ)
    {getQ : ℕ → ℕ → ℕ} (hQ : ∀ d ≤ ν, ∀ q < bitLevelCount ν d, getQ d q = hatQ ν y d q) :
    ∀ (m j d S T : ℕ), d ≤ ν → m ≤ d + 1 →
      T * 2 ^ (d + 1) + (j % 2 ^ m) * 2 ^ (d + 1 - m) ≤ 2 ^ ν →
      S = (∑ t : Fin (2 ^ ν), if t.val < T * 2 ^ (d + 1) then y t else 0) →
      ((PaperLib.Nat.binWord m j).foldl
        (fun (st : ℕ × ℕ × ℕ) (b : Bool) ↦
          let (d', S', T') := st
          let α := if b then 1 else 0
          (d' - 1, if b then S' + getQ d' T' else S', 2 * T' + α))
        (d, S, T)) =
      (d - m,
        ∑ t : Fin (2 ^ ν),
          if t.val < T * 2 ^ (d + 1) + (j % 2 ^ m) * 2 ^ (d + 1 - m) then y t else 0,
        T * 2 ^ m + j % 2 ^ m)
  | 0, j, d, S, T, _, _, _, hS => by
    simp [Nat.mod_one, hS]
  | k + 1, j, d, S, T, hd_le, hk_le, hbound, hS => by
    rw [PaperLib.Nat.binWord_succ, List.foldl_append]
    have hk_le' : k ≤ d + 1 := by omega
    have hsub_eq : d + 1 - (k + 1) = d - k := by omega
    have hpow_split : 2 ^ (d + 1 - k) = 2 * 2 ^ (d - k) := by
      rw [← pow_succ', show (d - k) + 1 = d + 1 - k by omega]
    have hmod_split : j % 2 ^ (k + 1) = 2 * ((j / 2) % 2 ^ k) + j % 2 := by
      have hpow_k1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      set p := 2 ^ k
      have hp : 0 < p := pow_pos (by omega) k
      have hm1 := Nat.mod_lt (j / 2) hp
      have hm2 := Nat.mod_lt j (by omega : 0 < 2)
      have hlt : 2 * (j / 2 % p) + j % 2 < 2 ^ (k + 1) := by rw [hpow_k1]; omega
      have heq : j = (j / 2 / p) * 2 ^ (k + 1) + (2 * (j / 2 % p) + j % 2) := by
        calc
          j = 2 * (j / 2) + j % 2 := (Nat.div_add_mod j 2).symm
          _ = 2 * (p * (j / 2 / p) + j / 2 % p) + j % 2 := by rw [Nat.div_add_mod (j / 2) p]
          _ = (j / 2 / p) * 2 ^ (k + 1) + (2 * (j / 2 % p) + j % 2) := by rw [hpow_k1]; ring
      conv_lhs => rw [heq]
      exact (Nat.mul_add_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt hlt)
    have hbound' : T * 2 ^ (d + 1) + ((j / 2) % 2 ^ k) * 2 ^ (d + 1 - k) ≤ 2 ^ ν := by
      calc
        T * 2 ^ (d + 1) + ((j / 2) % 2 ^ k) * 2 ^ (d + 1 - k)
          = T * 2 ^ (d + 1) + (2 * ((j / 2) % 2 ^ k)) * 2 ^ (d - k) := by
            rw [hpow_split]; ring
        _ ≤ T * 2 ^ (d + 1) + (2 * ((j / 2) % 2 ^ k) + j % 2) * 2 ^ (d - k) := by
            gcongr; omega
        _ = T * 2 ^ (d + 1) + (j % 2 ^ (k + 1)) * 2 ^ (d + 1 - (k + 1)) := by
            rw [← hmod_split, ← hsub_eq]
        _ ≤ 2 ^ ν := hbound
    have ih := bitPrefixSum_foldl_invariant y hQ k (j / 2) d S T hd_le hk_le' hbound' hS
    rw [ih]
    dsimp only [List.foldl_cons, List.foldl_nil]
    set d' := d - k
    set T' := T * 2 ^ k + (j / 2) % 2 ^ k
    have hd'_le : d' ≤ ν := by omega
    have hT'_eq : 2 * T' * 2 ^ d' = T * 2 ^ (d + 1) + ((j / 2) % 2 ^ k) * 2 ^ (d + 1 - k) := by
      have h2pow : 2 * 2 ^ k * 2 ^ (d - k) = 2 ^ (d + 1) := by
        rw [mul_assoc, ← pow_add, show k + (d - k) = d by omega, pow_succ']
      have h2pow2 : 2 * 2 ^ (d - k) = 2 ^ (d + 1 - k) := by
        rw [← pow_succ', show (d - k) + 1 = d + 1 - k by omega]
      calc
        2 * T' * 2 ^ d'
          = T * (2 * 2 ^ k * 2 ^ (d - k)) + ((j / 2) % 2 ^ k) * (2 * 2 ^ (d - k)) := by
            dsimp [T', d']; ring
        _ = T * 2 ^ (d + 1) + ((j / 2) % 2 ^ k) * 2 ^ (d + 1 - k) := by
            rw [h2pow, h2pow2]
    have hd_sub : d' - 1 = d - (k + 1) := by omega
    have hT_next : ∀ α : ℕ, 2 * T' + α = T * 2 ^ (k + 1) + (2 * ((j / 2) % 2 ^ k) + α) := by
      intro α
      rw [pow_succ']
      dsimp [T']
      ring
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · have hb : (j % 2 == 1) = false := by simp [hj0]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero, hd_sub, Prod.mk.injEq]
      have hlim : T * 2 ^ (d + 1) + (j % 2 ^ (k + 1)) * 2 ^ (d + 1 - (k + 1)) =
          T * 2 ^ (d + 1) + ((j / 2) % 2 ^ k) * 2 ^ (d + 1 - k) := by
        rw [hsub_eq, hmod_split, hj0, add_zero, hpow_split]
        ring
      have hT0 : 2 * T' = T * 2 ^ (k + 1) + j % 2 ^ (k + 1) := by
        rw [hmod_split, hj0, add_zero]
        exact hT_next 0
      exact ⟨trivial, by rw [hlim], hT0⟩
    · have hb : (j % 2 == 1) = true := by simp [hj1]
      simp only [hb, ↓reduceIte, hd_sub]
      have hlim1 : (2 * T' + 1) * 2 ^ d' =
          T * 2 ^ (d + 1) + (j % 2 ^ (k + 1)) * 2 ^ (d + 1 - (k + 1)) := by
        rw [hmod_split, hj1, hsub_eq]
        calc
          (2 * T' + 1) * 2 ^ d' = 2 * T' * 2 ^ d' + 2 ^ d' := by ring
          _ = T * 2 ^ (d + 1) + ((j / 2) % 2 ^ k) * (2 * 2 ^ (d - k)) + 2 ^ (d - k) := by
            rw [hT'_eq, hpow_split]
          _ = T * 2 ^ (d + 1) + (2 * (j / 2 % 2 ^ k) + 1) * 2 ^ (d - k) := by ring
      have hT'_lt : T' < bitLevelCount ν d' := by
        have hle_2v : (2 * T' + 1) * 2 ^ d' ≤ 2 ^ ν := hlim1 ▸ hbound
        by_cases hdv : d' = ν
        · subst hdv
          have h2v_pos : 0 < 2 ^ d' := pow_pos (by omega) d'
          have h2T : 2 * T' + 1 ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using hle_2v) h2v_pos
          simp; omega
        · have hd'_lt : d' < ν := lt_of_le_of_ne hd'_le hdv
          rw [bitLevelCount_of_lt hd'_lt]
          have hpow_split2 : 2 ^ ν = 2 ^ (ν - d') * 2 ^ d' := by
            rw [← pow_add, Nat.sub_add_cancel hd'_le]
          have h2d'_pos : 0 < 2 ^ d' := pow_pos (by omega) d'
          have hle_sub : 2 * T' + 1 ≤ 2 ^ (ν - d') :=
            Nat.le_of_mul_le_mul_right (hpow_split2 ▸ hle_2v) h2d'_pos
          have hpow_sub : 2 ^ (ν - d') = 2 * 2 ^ (ν - d' - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          omega
      rw [hQ d' hd'_le T' hT'_lt, hatQ_def, ← Finset.sum_add_distrib, Prod.mk.injEq,
        Prod.mk.injEq]
      refine ⟨rfl, Finset.sum_congr rfl fun t _ ↦ ?_, ?_⟩
      · rw [hT'_eq, ← hlim1]
        set A := T * 2 ^ (d + 1) + ((j / 2) % 2 ^ k) * 2 ^ (d + 1 - k)
        have hB : (2 * T' + 1) * 2 ^ d' = A + 2 ^ d' := by
          rw [← hT'_eq]; ring
        rw [hB]
        by_cases htA : t.val < A
        · by_cases htB : t.val < A + 2 ^ d'
          · simp [htA, htB]
          · simp [htA, htB]; omega
        · by_cases htB : t.val < A + 2 ^ d'
          · simp [htA, htB]
          · simp [htA, htB]
      · have h2 : 2 * ((j / 2) % 2 ^ k) + 1 = j % 2 ^ (k + 1) := by linarith [hmod_split, hj1]
        rw [hT_next 1, h2]

/-- Exact correctness of `bitPrefixSum`: for any `j ≤ 2 ^ ν` and any table lookup `getQ` agreeing
with `hatQ ν y` on `d ≤ ν`, `q < bitLevelCount ν d`, `bitPrefixSum ν getQ j` equals the prefix
sum $\sum_{t < j} y_t$. -/
theorem bitPrefixSum_eq_sum {ν : ℕ} (y : Fin (2 ^ ν) → ℕ)
    {getQ : ℕ → ℕ → ℕ} (hQ : ∀ d ≤ ν, ∀ q < bitLevelCount ν d, getQ d q = hatQ ν y d q)
    {j : ℕ} (hj : j ≤ 2 ^ ν) :
    bitPrefixSum ν getQ j = ∑ t : Fin (2 ^ ν), if t.val < j then y t else 0 := by
  rw [bitPrefixSum_def]
  have hj_lt : j < 2 ^ (ν + 1) := lt_of_le_of_lt hj (Nat.pow_lt_pow_right (by omega) (by omega))
  have hmod : j % 2 ^ (ν + 1) = j := Nat.mod_eq_of_lt hj_lt
  have hinv := bitPrefixSum_foldl_invariant y hQ (ν + 1) j ν 0 0 (le_refl ν) (le_refl (ν + 1))
    (by simp [hmod, hj]) (by simp)
  rw [hinv]
  simp [hmod]

/-- End-to-end packed prefix-sum query theorem: decoding entries directly from
`encodeBinaryIndexedTree ν σ y ++ rest` via `decodeBinaryIndexedTreeEntry` computes the exact
prefix sum $\sum_{t < j} y_t$ for every `j ≤ 2 ^ ν`. -/
theorem bitPrefixSum_decodeBinaryIndexedTree {ν σ : ℕ} {y : Fin (2 ^ ν) → ℕ}
    (hy : ∀ t, y t < 2 ^ σ) (rest : List Bool) {j : ℕ} (hj : j ≤ 2 ^ ν) :
    bitPrefixSum ν (decodeBinaryIndexedTreeEntry ν σ (encodeBinaryIndexedTree ν σ y ++ rest)) j =
      ∑ t : Fin (2 ^ ν), if t.val < j then y t else 0 :=
  bitPrefixSum_eq_sum y (fun _ hd _ hq ↦ decodeBinaryIndexedTreeEntry_append hy hd hq rest) hj

end PaperLib.InformationTheory
