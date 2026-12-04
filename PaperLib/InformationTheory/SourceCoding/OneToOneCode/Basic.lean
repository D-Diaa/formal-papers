module

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# One-to-One Source Codes, Radix Unranking, and Optimal Expected Length

Injective (one-to-one) and nonempty one-to-one source codes $d : X \to A^*$ without prefix-freeness
or unique decodability constraints, radix-order unranking constructions attaining the minimum
possible codeword lengths $\lfloor \log_k((k-1)(i+1)) \rfloor$ and
$\lfloor \log_k((k-1)(i+1)+1) \rfloor$, rearrangement optimality under antitone probability mass
functions, and the exact threshold relation between nonempty and general one-to-one optimal
expected codeword lengths.

## Main declarations

- `PaperLib.InformationTheory.IsOneToOneCode`, `PaperLib.InformationTheory.IsNonemptyOneToOneCode`:
  injective and nonempty-codeword one-to-one source code predicates and relation to uniquely
  decodable / prefix-free codes.
- `PaperLib.InformationTheory.oneToOneEmptyLength`,
  `PaperLib.InformationTheory.oneToOneNonemptyLength`: optimal $k$-ary codeword length profiles for
  general and nonempty one-to-one codes.
- `PaperLib.InformationTheory.radixOneToOneCode`,
  `PaperLib.InformationTheory.nonemptyRadixOneToOneCode`: explicit radix-order unranking codes
  attaining `oneToOneEmptyLength` and `oneToOneNonemptyLength`.
- `PaperLib.InformationTheory.expectedCodeLength_oneToOneEmptyLength_le`,
  `PaperLib.InformationTheory.expectedCodeLength_oneToOneNonemptyLength_le`: optimality of
  radix-order one-to-one codes for antitone probability mass functions.
- `PaperLib.InformationTheory.optimalOneToOneEmptyLength`,
  `PaperLib.InformationTheory.optimalOneToOneNonemptyLength`,
  `PaperLib.InformationTheory.optimalOneToOneNonemptyLength_eq_add_sum`: optimal expected lengths
  and exact threshold-sum identity.
-/

public section

open InformationTheory
open scoped BigOperators ENNReal

namespace PaperLib.InformationTheory

/-! ### One-to-one and nonempty one-to-one source code predicates -/

section CodePredicates

variable {X Y A : Type*}

/-- An injective (one-to-one) source code `d : X → List A`, requiring distinct source symbols
to be assigned distinct codewords (with the empty codeword `[]` permitted). -/
@[expose] def IsOneToOneCode (d : X → List A) : Prop :=
  Function.Injective d

/-- Definitional unfolding of `IsOneToOneCode`. -/
lemma isOneToOneCode_def (d : X → List A) :
    IsOneToOneCode d = Function.Injective d := rfl

/-- Equivalence characterization of `IsOneToOneCode`. -/
@[simp, grind =] lemma isOneToOneCode_iff {d : X → List A} :
    IsOneToOneCode d ↔ Function.Injective d := Iff.rfl

/-- Every one-to-one source code is injective. -/
lemma IsOneToOneCode.injective {d : X → List A} (hd : IsOneToOneCode d) :
    Function.Injective d := hd

/-- Precomposing a one-to-one source code with an equivalence preserves `IsOneToOneCode`. -/
lemma IsOneToOneCode.comp_equiv {d : X → List A} (hd : IsOneToOneCode d) (e : Y ≃ X) :
    IsOneToOneCode (d ∘ e) :=
  hd.comp e.injective

/-- Every injective uniquely decodable source code is a one-to-one source code. -/
lemma IsUniquelyDecodableCode.isOneToOneCode {c : X → List A} (hc : IsUniquelyDecodableCode c) :
    IsOneToOneCode c := hc.injective

/-- Every injective prefix-free source code is a one-to-one source code. -/
lemma IsPrefixFreeCode.isOneToOneCode {c : X → List A} (hc : IsPrefixFreeCode c) :
    IsOneToOneCode c := hc.injective

/-- A nonempty one-to-one source code `d : X → List A`: `d` is injective and assigns a nonempty
codeword `d x ≠ []` to every source symbol `x : X`. -/
@[expose] def IsNonemptyOneToOneCode (d : X → List A) : Prop :=
  Function.Injective d ∧ ∀ x : X, d x ≠ []

/-- Definitional unfolding of `IsNonemptyOneToOneCode`. -/
lemma isNonemptyOneToOneCode_def (d : X → List A) :
    IsNonemptyOneToOneCode d = (Function.Injective d ∧ ∀ x : X, d x ≠ []) := rfl

/-- Equivalence characterization of `IsNonemptyOneToOneCode`. -/
@[grind =] lemma isNonemptyOneToOneCode_iff {d : X → List A} :
    IsNonemptyOneToOneCode d ↔ Function.Injective d ∧ ∀ x : X, d x ≠ [] := Iff.rfl

/-- Every nonempty one-to-one source code is injective. -/
lemma IsNonemptyOneToOneCode.injective {d : X → List A} (hd : IsNonemptyOneToOneCode d) :
    Function.Injective d := hd.1

/-- Every codeword of a nonempty one-to-one source code is nonempty. -/
lemma IsNonemptyOneToOneCode.ne_nil {d : X → List A} (hd : IsNonemptyOneToOneCode d) (x : X) :
    d x ≠ [] := hd.2 x

/-- Every nonempty one-to-one source code is a one-to-one source code. -/
lemma IsNonemptyOneToOneCode.isOneToOneCode {d : X → List A} (hd : IsNonemptyOneToOneCode d) :
    IsOneToOneCode d := hd.1

/-- Precomposing a nonempty one-to-one source code with an equivalence preserves
`IsNonemptyOneToOneCode`. -/
lemma IsNonemptyOneToOneCode.comp_equiv {d : X → List A} (hd : IsNonemptyOneToOneCode d)
    (e : Y ≃ X) : IsNonemptyOneToOneCode (d ∘ e) :=
  ⟨hd.1.comp e.injective, fun y ↦ hd.2 (e y)⟩

/-- Every injective uniquely decodable source code is a nonempty one-to-one source code. -/
lemma IsUniquelyDecodableCode.isNonemptyOneToOneCode {c : X → List A}
    (hc : IsUniquelyDecodableCode c) : IsNonemptyOneToOneCode c :=
  ⟨hc.injective, hc.ne_nil⟩

end CodePredicates

/-! ### Optimal one-to-one codeword length profiles -/

section LengthProfiles

/-- Optimal $k$-ary codeword length $\lfloor \log_k((k - 1)(i + 1)) \rfloor$ at $0$-based rank `i`
for general one-to-one codes (allowing the empty codeword). -/
@[expose] def oneToOneEmptyLength (k i : ℕ) : ℕ :=
  Nat.log k ((k - 1) * (i + 1))

/-- Definitional unfolding of `oneToOneEmptyLength`. -/
lemma oneToOneEmptyLength_def (k i : ℕ) :
    oneToOneEmptyLength k i = Nat.log k ((k - 1) * (i + 1)) := rfl

/-- At rank `0` and alphabet size `2 ≤ k`, the optimal one-to-one codeword length is `0`. -/
@[simp] lemma oneToOneEmptyLength_zero {k : ℕ} (hk : 2 ≤ k) :
    oneToOneEmptyLength k 0 = 0 := by
  simp only [oneToOneEmptyLength_def, zero_add, mul_one]
  exact Nat.log_of_lt (by omega)

/-- Lower power bound $k^{\ell_{\mathrm{empty}}(k, i)} \le (k - 1)(i + 1)$ for `2 ≤ k`. -/
lemma pow_oneToOneEmptyLength_le {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    k ^ oneToOneEmptyLength k i ≤ (k - 1) * (i + 1) :=
  Nat.pow_log_le_self k (Nat.mul_ne_zero (by omega) (by omega))

/-- Upper power bound $(k - 1)(i + 1) < k^{\ell_{\mathrm{empty}}(k, i) + 1}$ for `2 ≤ k`. -/
lemma lt_pow_oneToOneEmptyLength_succ {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    (k - 1) * (i + 1) < k ^ (oneToOneEmptyLength k i + 1) :=
  Nat.lt_pow_succ_log_self (by omega) _

/-- `oneToOneEmptyLength k` is nondecreasing in the $0$-based rank `i` for `2 ≤ k`. -/
lemma oneToOneEmptyLength_mono {k : ℕ} (hk : 2 ≤ k) : Monotone (oneToOneEmptyLength k) := by
  intro i j hij
  refine Nat.le_log_of_pow_le (by omega) ?_
  exact (pow_oneToOneEmptyLength_le hk i).trans (Nat.mul_le_mul_left (k - 1) (by omega))

/-- Optimal $k$-ary codeword length $\lfloor \log_k((k - 1)(i + 1) + 1) \rfloor$ at $0$-based rank
`i` for nonempty one-to-one codes (forbidding the empty codeword). -/
@[expose] def oneToOneNonemptyLength (k i : ℕ) : ℕ :=
  Nat.log k ((k - 1) * (i + 1) + 1)

/-- Definitional unfolding of `oneToOneNonemptyLength`. -/
lemma oneToOneNonemptyLength_def (k i : ℕ) :
    oneToOneNonemptyLength k i = Nat.log k ((k - 1) * (i + 1) + 1) := rfl

/-- For `2 ≤ k`, `oneToOneNonemptyLength k i` is at least `1` for every rank `i`. -/
lemma one_le_oneToOneNonemptyLength {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    1 ≤ oneToOneNonemptyLength k i := by
  rw [oneToOneNonemptyLength_def]
  refine Nat.le_log_of_pow_le (by omega) ?_
  rw [pow_one]
  have hmul : k - 1 ≤ (k - 1) * (i + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Lower power bound $k^{\ell_{\mathrm{nonempty}}(k, i)} \le (k - 1)(i + 1) + 1$ for `2 ≤ k`. -/
lemma pow_oneToOneNonemptyLength_le {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    k ^ oneToOneNonemptyLength k i ≤ (k - 1) * (i + 1) + 1 :=
  (Nat.le_log_iff_pow_le (by omega) (Nat.succ_ne_zero _)).mp le_rfl

/-- Upper power bound $(k - 1)(i + 1) + 1 < k^{\ell_{\mathrm{nonempty}}(k, i) + 1}$ for `2 ≤ k`. -/
lemma lt_pow_oneToOneNonemptyLength_succ {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    (k - 1) * (i + 1) + 1 < k ^ (oneToOneNonemptyLength k i + 1) :=
  Nat.lt_pow_succ_log_self (by omega) _

/-- `oneToOneNonemptyLength k` is nondecreasing in the $0$-based rank `i` for `2 ≤ k`. -/
lemma oneToOneNonemptyLength_mono {k : ℕ} (hk : 2 ≤ k) : Monotone (oneToOneNonemptyLength k) := by
  intro i j hij
  refine Nat.le_log_of_pow_le (by omega) ?_
  have hmul : (k - 1) * (i + 1) ≤ (k - 1) * (j + 1) := Nat.mul_le_mul_left (k - 1) (by omega)
  exact (pow_oneToOneNonemptyLength_le hk i).trans (by omega)

end LengthProfiles

/-! ### Explicit radix-order unranking codes -/

section RadixUnranking

private def radixWord (k : ℕ) (hk : 0 < k) : ℕ → ℕ → List (Fin k)
  | 0, _ => []
  | L + 1, r => radixWord k hk L (r / k) ++ [⟨r % k, Nat.mod_lt r hk⟩]

private lemma radixWord_length (k : ℕ) (hk : 0 < k) (L r : ℕ) :
    (radixWord k hk L r).length = L := by
  induction L generalizing r with
  | zero => rfl
  | succ L ih => simp [radixWord, ih]

private lemma radixWord_injective (k : ℕ) (hk : 0 < k) :
    ∀ {L r₁ r₂ : ℕ}, r₁ < k ^ L → r₂ < k ^ L →
      radixWord k hk L r₁ = radixWord k hk L r₂ → r₁ = r₂
  | 0, r₁, r₂, hr₁, hr₂, _ => by
    simp only [pow_zero, Nat.lt_one_iff] at hr₁ hr₂
    omega
  | L + 1, r₁, r₂, hr₁, hr₂, heq => by
    have hd₁ : r₁ / k < k ^ L := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hr₁)
    have hd₂ : r₂ / k < k ^ L := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hr₂)
    obtain ⟨hpref, hlast⟩ := List.append_inj heq (by simp [radixWord_length])
    have hq : r₁ / k = r₂ / k := radixWord_injective k hk hd₁ hd₂ hpref
    have hr : r₁ % k = r₂ % k := by simpa using hlast
    have h1 := Nat.div_add_mod r₁ k
    have h2 := Nat.div_add_mod r₂ k
    have hq' : k * (r₁ / k) = k * (r₂ / k) := congrArg (k * ·) hq
    omega

private def geomSum (k L : ℕ) : ℕ :=
  ∑ l ∈ Finset.range L, k ^ l

private lemma mul_geomSum (k L : ℕ) (hk : 1 ≤ k) :
    (k - 1) * geomSum k L = k ^ L - 1 := by
  induction L with
  | zero => simp [geomSum]
  | succ L ih =>
    rw [geomSum, Finset.sum_range_succ, ← geomSum, mul_add, ih]
    have hpow1 : 1 ≤ k ^ L := Nat.one_le_pow L k hk
    have hpow2 : k ^ L ≤ k * k ^ L := Nat.le_mul_of_pos_left _ hk
    have hmul : (k - 1) * k ^ L = k * k ^ L - k ^ L := by
      rw [Nat.sub_mul, one_mul]
    rw [hmul, pow_succ']
    omega

private lemma geomSum_le_empty {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    geomSum k (oneToOneEmptyLength k i) ≤ i := by
  set L := oneToOneEmptyLength k i
  have hsum : (k - 1) * geomSum k L = k ^ L - 1 := mul_geomSum k L (by omega)
  have hpow1 : 1 ≤ k ^ L := Nat.one_le_pow L k (by omega)
  have hle : k ^ L ≤ (k - 1) * (i + 1) := pow_oneToOneEmptyLength_le hk i
  have hmul : (k - 1) * geomSum k L < (k - 1) * (i + 1) := by omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hmul)

private lemma sub_geomSum_lt_empty {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    i - geomSum k (oneToOneEmptyLength k i) < k ^ oneToOneEmptyLength k i := by
  set L := oneToOneEmptyLength k i
  have hsum : (k - 1) * (geomSum k L + k ^ L) = k ^ (L + 1) - 1 := by
    have h1 := mul_geomSum k (L + 1) (by omega)
    simpa [geomSum, Finset.sum_range_succ] using h1
  have hlt : (k - 1) * (i + 1) < k ^ (L + 1) := lt_pow_oneToOneEmptyLength_succ hk i
  have hmul : (k - 1) * (i + 1) ≤ (k - 1) * (geomSum k L + k ^ L) := by omega
  have hle_succ : i + 1 ≤ geomSum k L + k ^ L := Nat.le_of_mul_le_mul_left hmul (by omega)
  have hge : geomSum k L ≤ i := geomSum_le_empty hk i
  omega

private def geomSumPos (k L : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc 1 L, k ^ l

private lemma one_add_geomSumPos (k L : ℕ) :
    1 + geomSumPos k L = geomSum k (L + 1) := by
  have hins : insert 0 (Finset.Icc 1 L) = Finset.range (L + 1) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
    omega
  rw [geomSum, ← hins, Finset.sum_insert (by simp), pow_zero, geomSumPos]

private lemma mul_geomSumPos (k L : ℕ) (hk : 1 ≤ k) :
    (k - 1) * geomSumPos k L = k ^ (L + 1) - k := by
  have h1 : (k - 1) * (1 + geomSumPos k L) = k ^ (L + 1) - 1 := by
    rw [one_add_geomSumPos, mul_geomSum k (L + 1) hk]
  have hpow : k ≤ k ^ (L + 1) := by
    simpa using Nat.pow_le_pow_right hk (show 1 ≤ L + 1 by omega)
  rw [mul_add, mul_one] at h1
  omega

private lemma geomSumPos_le_nonempty {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    geomSumPos k (oneToOneNonemptyLength k i - 1) ≤ i := by
  set L := oneToOneNonemptyLength k i
  have hL : 1 ≤ L := one_le_oneToOneNonemptyLength hk i
  have hsum : (k - 1) * geomSumPos k (L - 1) = k ^ L - k := by
    have h1 := mul_geomSumPos k (L - 1) (by omega)
    rwa [Nat.sub_add_cancel hL] at h1
  have hpow_ge : k ≤ k ^ L := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ k) hL
  have hle : k ^ L ≤ (k - 1) * (i + 1) + 1 := pow_oneToOneNonemptyLength_le hk i
  have hmul_add : (k - 1) * (i + 1) + 1 = (k - 1) * i + k := by
    rw [Nat.mul_add_one]
    omega
  have hmul : (k - 1) * geomSumPos k (L - 1) ≤ (k - 1) * i := by omega
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma sub_geomSumPos_lt_nonempty {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    i - geomSumPos k (oneToOneNonemptyLength k i - 1) < k ^ oneToOneNonemptyLength k i := by
  set L := oneToOneNonemptyLength k i
  have hL : 1 ≤ L := one_le_oneToOneNonemptyLength hk i
  have hstep : geomSumPos k (L - 1) + k ^ L = geomSumPos k L := by
    have hins : insert L (Finset.Icc 1 (L - 1)) = Finset.Icc 1 L := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : L ∉ Finset.Icc 1 (L - 1) := by
      simp only [Finset.mem_Icc]
      omega
    simp only [geomSumPos, ← hins, Finset.sum_insert hnot, add_comm]
  have hsum : (k - 1) * geomSumPos k L = k ^ (L + 1) - k := mul_geomSumPos k L (by omega)
  have hpow_ge : k ≤ k ^ (L + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ k) (show 1 ≤ L + 1 by omega)
  have hlt : (k - 1) * (i + 1) + 1 < k ^ (L + 1) := lt_pow_oneToOneNonemptyLength_succ hk i
  have hmul_add : (k - 1) * (i + 1) + 1 = (k - 1) * i + k := by
    rw [Nat.mul_add_one]
    omega
  have hmul : (k - 1) * i < (k - 1) * geomSumPos k L := by omega
  have hlt_sum : i < geomSumPos k L := Nat.lt_of_mul_lt_mul_left hmul
  have hge : geomSumPos k (L - 1) ≤ i := geomSumPos_le_nonempty hk i
  omega

/-- Explicit radix-order unranking one-to-one source code `Fin n → List A` over a finite alphabet
`A` with `2 ≤ Fintype.card A` (falling back to the empty word when `Fintype.card A < 2`). -/
noncomputable def radixOneToOneCode (A : Type*) [Fintype A] (n : ℕ) : Fin n → List A :=
  if hA : 2 ≤ Fintype.card A then
    let k := Fintype.card A
    let eA : Fin k ≃ A := (Fintype.equivFin A).symm
    fun i ↦
      let L := oneToOneEmptyLength k i.1
      (radixWord k (by omega) L (i.1 - geomSum k L)).map eA
  else
    fun _ ↦ []

/-- Explicit radix-order unranking nonempty one-to-one source code `Fin n → List A` over a finite
alphabet `A` with `2 ≤ Fintype.card A` (falling back to the empty word when
`Fintype.card A < 2`). -/
noncomputable def nonemptyRadixOneToOneCode (A : Type*) [Fintype A] (n : ℕ) : Fin n → List A :=
  if hA : 2 ≤ Fintype.card A then
    let k := Fintype.card A
    let eA : Fin k ≃ A := (Fintype.equivFin A).symm
    fun i ↦
      let L := oneToOneNonemptyLength k i.1
      (radixWord k (by omega) L (i.1 - geomSumPos k (L - 1))).map eA
  else
    fun _ ↦ []

/-- For `2 ≤ Fintype.card A`, `radixOneToOneCode A n` assigns codewords of exact length
`oneToOneEmptyLength (Fintype.card A) i.1`. -/
theorem length_radixOneToOneCode {A : Type*} [Fintype A] (hA : 2 ≤ Fintype.card A) (n : ℕ)
    (i : Fin n) :
    (radixOneToOneCode A n i).length = oneToOneEmptyLength (Fintype.card A) i.1 := by
  simp only [radixOneToOneCode]
  split_ifs
  simp [radixWord_length]

/-- For `2 ≤ Fintype.card A`, `radixOneToOneCode A n` is a one-to-one source code. -/
theorem isOneToOneCode_radixOneToOneCode {A : Type*} [Fintype A] (hA : 2 ≤ Fintype.card A)
    (n : ℕ) : IsOneToOneCode (radixOneToOneCode A n) := by
  rw [isOneToOneCode_iff]
  intro i₁ i₂ heq
  simp only [radixOneToOneCode] at heq
  split_ifs at heq
  set k := Fintype.card A
  set eA : Fin k ≃ A := (Fintype.equivFin A).symm
  have hword :
      radixWord k (by omega) (oneToOneEmptyLength k i₁.1)
          (i₁.1 - geomSum k (oneToOneEmptyLength k i₁.1)) =
        radixWord k (by omega) (oneToOneEmptyLength k i₂.1)
          (i₂.1 - geomSum k (oneToOneEmptyLength k i₂.1)) :=
    (List.map_injective_iff.mpr eA.injective) heq
  have hL : oneToOneEmptyLength k i₁.1 = oneToOneEmptyLength k i₂.1 := by
    have hlen := congrArg List.length hword
    simpa [radixWord_length] using hlen
  rw [hL] at hword
  have hr₁ : i₁.1 - geomSum k (oneToOneEmptyLength k i₂.1) <
      k ^ oneToOneEmptyLength k i₂.1 :=
    hL ▸ sub_geomSum_lt_empty hA i₁.1
  have hr₂ : i₂.1 - geomSum k (oneToOneEmptyLength k i₂.1) <
      k ^ oneToOneEmptyLength k i₂.1 :=
    sub_geomSum_lt_empty hA i₂.1
  have hr : i₁.1 - geomSum k (oneToOneEmptyLength k i₂.1) =
      i₂.1 - geomSum k (oneToOneEmptyLength k i₂.1) :=
    radixWord_injective k (by omega) hr₁ hr₂ hword
  have hle₁ : geomSum k (oneToOneEmptyLength k i₂.1) ≤ i₁.1 :=
    hL ▸ geomSum_le_empty hA i₁.1
  have hle₂ : geomSum k (oneToOneEmptyLength k i₂.1) ≤ i₂.1 :=
    geomSum_le_empty hA i₂.1
  exact Fin.ext (by omega)

/-- For `2 ≤ Fintype.card A`, `nonemptyRadixOneToOneCode A n` assigns codewords of exact length
`oneToOneNonemptyLength (Fintype.card A) i.1`. -/
theorem length_nonemptyRadixOneToOneCode {A : Type*} [Fintype A] (hA : 2 ≤ Fintype.card A)
    (n : ℕ) (i : Fin n) :
    (nonemptyRadixOneToOneCode A n i).length = oneToOneNonemptyLength (Fintype.card A) i.1 := by
  simp only [nonemptyRadixOneToOneCode]
  split_ifs
  simp [radixWord_length]

/-- For `2 ≤ Fintype.card A`, `nonemptyRadixOneToOneCode A n` is a nonempty one-to-one source
code. -/
theorem isNonemptyOneToOneCode_nonemptyRadixOneToOneCode {A : Type*} [Fintype A]
    (hA : 2 ≤ Fintype.card A) (n : ℕ) : IsNonemptyOneToOneCode (nonemptyRadixOneToOneCode A n) := by
  rw [isNonemptyOneToOneCode_iff]
  refine ⟨fun i₁ i₂ heq ↦ ?_, fun i hnil ↦ ?_⟩
  · simp only [nonemptyRadixOneToOneCode] at heq
    split_ifs at heq
    set k := Fintype.card A
    set eA : Fin k ≃ A := (Fintype.equivFin A).symm
    have hword :
        radixWord k (by omega) (oneToOneNonemptyLength k i₁.1)
            (i₁.1 - geomSumPos k (oneToOneNonemptyLength k i₁.1 - 1)) =
          radixWord k (by omega) (oneToOneNonemptyLength k i₂.1)
            (i₂.1 - geomSumPos k (oneToOneNonemptyLength k i₂.1 - 1)) :=
      (List.map_injective_iff.mpr eA.injective) heq
    have hL : oneToOneNonemptyLength k i₁.1 = oneToOneNonemptyLength k i₂.1 := by
      have hlen := congrArg List.length hword
      simpa [radixWord_length] using hlen
    rw [hL] at hword
    have hr₁ : i₁.1 - geomSumPos k (oneToOneNonemptyLength k i₂.1 - 1) <
        k ^ oneToOneNonemptyLength k i₂.1 :=
      hL ▸ sub_geomSumPos_lt_nonempty hA i₁.1
    have hr₂ : i₂.1 - geomSumPos k (oneToOneNonemptyLength k i₂.1 - 1) <
        k ^ oneToOneNonemptyLength k i₂.1 :=
      sub_geomSumPos_lt_nonempty hA i₂.1
    have hr : i₁.1 - geomSumPos k (oneToOneNonemptyLength k i₂.1 - 1) =
        i₂.1 - geomSumPos k (oneToOneNonemptyLength k i₂.1 - 1) :=
      radixWord_injective k (by omega) hr₁ hr₂ hword
    have hle₁ : geomSumPos k (oneToOneNonemptyLength k i₂.1 - 1) ≤ i₁.1 :=
      hL ▸ geomSumPos_le_nonempty hA i₁.1
    have hle₂ : geomSumPos k (oneToOneNonemptyLength k i₂.1 - 1) ≤ i₂.1 :=
      geomSumPos_le_nonempty hA i₂.1
    exact Fin.ext (by omega)
  · have hlen := length_nonemptyRadixOneToOneCode hA n i
    rw [hnil, List.length_nil] at hlen
    have hpos := one_le_oneToOneNonemptyLength hA i.1
    omega

end RadixUnranking

/-! ### Pigeonhole length bounds and rearrangement optimality -/

section Optimality

private lemma sigma_fin_fun_ext {I : Type*} {f : I → ℕ} {A : Type*}
    {i₁ i₂ : I} {g₁ : Fin (f i₁) → A} {g₂ : Fin (f i₂) → A}
    (h : (⟨i₁, g₁⟩ : Σ i : I, (Fin (f i) → A)) = ⟨i₂, g₂⟩) :
    f i₁ = f i₂ ∧ ∀ (n : ℕ) (hn₁ : n < f i₁) (hn₂ : n < f i₂),
      g₁ ⟨n, hn₁⟩ = g₂ ⟨n, hn₂⟩ := by
  rcases h with ⟨rfl, rfl⟩
  exact ⟨rfl, fun _ _ _ ↦ rfl⟩

private lemma card_finset_of_length_le {A : Type*} [Fintype A] (S : Finset (List A)) (L : ℕ)
    (hL : ∀ w ∈ S, w.length ≤ L) :
    S.card ≤ geomSum (Fintype.card A) (L + 1) := by
  let f : S → Σ l : Finset.Iic L, (Fin l.1 → A) :=
    fun ⟨w, hw⟩ ↦ ⟨⟨w.length, Finset.mem_Iic.mpr (hL w hw)⟩, fun idx ↦ w[idx.1]⟩
  have hinj : Function.Injective f := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hf
    obtain ⟨hlen, hget⟩ := sigma_fin_fun_ext hf
    exact Subtype.ext (List.ext_getElem hlen hget)
  calc S.card
    _ = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Σ l : Finset.Iic L, (Fin l.1 → A)) := Fintype.card_le_of_injective f hinj
    _ = ∑ l : Finset.Iic L, Fintype.card A ^ l.1 := by simp [Fintype.card_sigma]
    _ = ∑ l ∈ Finset.Iic L, Fintype.card A ^ l := Finset.sum_coe_sort (Finset.Iic L) _
    _ = geomSum (Fintype.card A) (L + 1) := by
        rw [geomSum]
        congr 1
        ext x
        simp

private lemma card_finset_of_one_le_length_le {A : Type*} [Fintype A] (S : Finset (List A))
    (L : ℕ) (hpos : ∀ w ∈ S, 1 ≤ w.length) (hL : ∀ w ∈ S, w.length ≤ L) :
    S.card ≤ geomSumPos (Fintype.card A) L := by
  let f : S → Σ l : Finset.Icc 1 L, (Fin l.1 → A) :=
    fun ⟨w, hw⟩ ↦ ⟨⟨w.length, Finset.mem_Icc.mpr ⟨hpos w hw, hL w hw⟩⟩, fun idx ↦ w[idx.1]⟩
  have hinj : Function.Injective f := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hf
    obtain ⟨hlen, hget⟩ := sigma_fin_fun_ext hf
    exact Subtype.ext (List.ext_getElem hlen hget)
  calc S.card
    _ = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Σ l : Finset.Icc 1 L, (Fin l.1 → A)) := Fintype.card_le_of_injective f hinj
    _ = ∑ l : Finset.Icc 1 L, Fintype.card A ^ l.1 := by simp [Fintype.card_sigma]
    _ = ∑ l ∈ Finset.Icc 1 L, Fintype.card A ^ l := Finset.sum_coe_sort (Finset.Icc 1 L) _
    _ = geomSumPos (Fintype.card A) L := rfl

private lemma card_fin_Iic {n : ℕ} (i : Fin n) : (Finset.Iic i).card = i.1 + 1 := by
  have hmap : (Finset.Iic i).map Fin.valEmbedding = Finset.Iic i.1 := by
    ext x
    simp only [Finset.mem_map, Finset.mem_Iic, Fin.valEmbedding_apply]
    refine ⟨?_, fun hx ↦ ⟨⟨x, lt_of_le_of_lt hx i.2⟩, hx, rfl⟩⟩
    rintro ⟨j, hji, rfl⟩
    exact hji
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Iic]

private lemma oneToOneEmptyLength_le_of_injective_monotone {A : Type*} [Fintype A]
    (hA : 2 ≤ Fintype.card A) {n : ℕ} {d : Fin n → List A} (hd : Function.Injective d)
    (hmono : Monotone (fun i ↦ (d i).length)) (i : Fin n) :
    oneToOneEmptyLength (Fintype.card A) i.1 ≤ (d i).length := by
  classical
  by_contra! hlt
  set k := Fintype.card A
  set L := (d i).length
  have hpow_le : k ^ (L + 1) ≤ (k - 1) * (i.1 + 1) :=
    (Nat.pow_le_pow_right (by omega) hlt).trans (pow_oneToOneEmptyLength_le hA i.1)
  have hsum : (k - 1) * geomSum k (L + 1) = k ^ (L + 1) - 1 := mul_geomSum k (L + 1) (by omega)
  have hpow1 : 1 ≤ k ^ (L + 1) := Nat.one_le_pow (L + 1) k (by omega)
  let S : Finset (List A) := (Finset.Iic i).image d
  have hScard : S.card = i.1 + 1 := by
    rw [Finset.card_image_of_injective _ hd, card_fin_Iic]
  have hSL : ∀ w ∈ S, w.length ≤ L := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
    exact hmono (Finset.mem_Iic.mp hj)
  have hle_sum : i.1 + 1 ≤ geomSum k (L + 1) :=
    hScard ▸ card_finset_of_length_le S L hSL
  have hmul : (k - 1) * (i.1 + 1) ≤ (k - 1) * geomSum k (L + 1) :=
    Nat.mul_le_mul_left (k - 1) hle_sum
  omega

private lemma oneToOneNonemptyLength_le_of_injective_ne_nil_monotone {A : Type*} [Fintype A]
    (hA : 2 ≤ Fintype.card A) {n : ℕ} {d : Fin n → List A} (hd : Function.Injective d)
    (hne : ∀ j : Fin n, d j ≠ []) (hmono : Monotone (fun i ↦ (d i).length)) (i : Fin n) :
    oneToOneNonemptyLength (Fintype.card A) i.1 ≤ (d i).length := by
  classical
  by_contra! hlt
  set k := Fintype.card A
  set L := (d i).length
  have hpow_le : k ^ (L + 1) ≤ (k - 1) * (i.1 + 1) + 1 :=
    (Nat.pow_le_pow_right (by omega) hlt).trans (pow_oneToOneNonemptyLength_le hA i.1)
  have hsum : (k - 1) * geomSumPos k L = k ^ (L + 1) - k := mul_geomSumPos k L (by omega)
  have hpow_ge : k ≤ k ^ (L + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ k) (show 1 ≤ L + 1 by omega)
  let S : Finset (List A) := (Finset.Iic i).image d
  have hScard : S.card = i.1 + 1 := by
    rw [Finset.card_image_of_injective _ hd, card_fin_Iic]
  have hSpos : ∀ w ∈ S, 1 ≤ w.length := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    exact List.length_pos_of_ne_nil (hne j)
  have hSL : ∀ w ∈ S, w.length ≤ L := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
    exact hmono (Finset.mem_Iic.mp hj)
  have hle_sum : i.1 + 1 ≤ geomSumPos k L :=
    hScard ▸ card_finset_of_one_le_length_le S L hSpos hSL
  have hmul : (k - 1) * (i.1 + 1) ≤ (k - 1) * geomSumPos k L :=
    Nat.mul_le_mul_left (k - 1) hle_sum
  have hmul_add : (k - 1) * (i.1 + 1) + 1 = (k - 1) * i.1 + k := by
    rw [Nat.mul_add_one]
    omega
  omega

private lemma expectedCodeLength_sort_le {A : Type*} {n : ℕ} (p : PMF (Fin n))
    (hp : Antitone (fun i ↦ (p i).toReal)) (d : Fin n → List A) :
    expectedCodeLength p (fun i ↦ (d (Tuple.sort (fun j ↦ (d j).length) i)).length) ≤
      expectedCodeLength p (fun i ↦ (d i).length) := by
  let ℓ : Fin n → ℕ := fun i ↦ (d i).length
  let σ : Equiv.Perm (Fin n) := Tuple.sort ℓ
  have hmono : Monotone (ℓ ∘ σ) := Tuple.monotone_sort ℓ
  have hant : Antivary (fun i ↦ (p i).toReal) (fun i ↦ ((d (σ i)).length : ℝ)) := by
    intro i j hij
    have hij_lt : i < j := lt_of_not_ge fun hji ↦ not_lt_of_ge (Nat.cast_le.mpr (hmono hji)) hij
    exact hp hij_lt.le
  rw [expectedCodeLength_def, expectedCodeLength_def]
  simpa [σ] using hant.sum_mul_le_sum_mul_comp_perm (σ := σ⁻¹)

/-- **Optimality of radix-order one-to-one codes**: for `2 ≤ Fintype.card A` and any probability
mass function `p : PMF (Fin n)` with antitone masses, the optimal length profile
`oneToOneEmptyLength (Fintype.card A)` achieves expected codeword length at most that of every
one-to-one code `d : Fin n → List A`. -/
theorem expectedCodeLength_oneToOneEmptyLength_le {A : Type*} [Fintype A]
    (hA : 2 ≤ Fintype.card A) {n : ℕ} (p : PMF (Fin n))
    (hp : Antitone (fun i ↦ (p i).toReal)) {d : Fin n → List A} (hd : IsOneToOneCode d) :
    expectedCodeLength p (fun i ↦ oneToOneEmptyLength (Fintype.card A) i.1) ≤
      expectedCodeLength p (fun i ↦ (d i).length) := by
  let ℓ : Fin n → ℕ := fun i ↦ (d i).length
  let σ : Equiv.Perm (Fin n) := Tuple.sort ℓ
  have hmono : Monotone (fun i ↦ (d (σ i)).length) := Tuple.monotone_sort ℓ
  have hinj : Function.Injective (d ∘ σ) := hd.injective.comp σ.injective
  have hpt : ∀ i : Fin n, oneToOneEmptyLength (Fintype.card A) i.1 ≤ (d (σ i)).length :=
    oneToOneEmptyLength_le_of_injective_monotone hA hinj hmono
  have hle_sort :
      expectedCodeLength p (fun i ↦ oneToOneEmptyLength (Fintype.card A) i.1) ≤
        expectedCodeLength p (fun i ↦ (d (σ i)).length) := by
    rw [expectedCodeLength_def, expectedCodeLength_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hpt i)) ENNReal.toReal_nonneg
  exact hle_sort.trans (expectedCodeLength_sort_le p hp d)

/-- **Optimality of radix-order nonempty one-to-one codes**: for `2 ≤ Fintype.card A` and any
probability mass function `p : PMF (Fin n)` with antitone masses, the optimal length profile
`oneToOneNonemptyLength (Fintype.card A)` achieves expected codeword length at most that of every
nonempty one-to-one code `d : Fin n → List A`. -/
theorem expectedCodeLength_oneToOneNonemptyLength_le {A : Type*} [Fintype A]
    (hA : 2 ≤ Fintype.card A) {n : ℕ} (p : PMF (Fin n))
    (hp : Antitone (fun i ↦ (p i).toReal)) {d : Fin n → List A}
    (hd : IsNonemptyOneToOneCode d) :
    expectedCodeLength p (fun i ↦ oneToOneNonemptyLength (Fintype.card A) i.1) ≤
      expectedCodeLength p (fun i ↦ (d i).length) := by
  let ℓ : Fin n → ℕ := fun i ↦ (d i).length
  let σ : Equiv.Perm (Fin n) := Tuple.sort ℓ
  have hmono : Monotone (fun i ↦ (d (σ i)).length) := Tuple.monotone_sort ℓ
  have hinj : Function.Injective (d ∘ σ) := hd.injective.comp σ.injective
  have hne : ∀ j : Fin n, (d ∘ σ) j ≠ [] := fun j ↦ hd.ne_nil (σ j)
  have hpt : ∀ i : Fin n, oneToOneNonemptyLength (Fintype.card A) i.1 ≤ (d (σ i)).length :=
    oneToOneNonemptyLength_le_of_injective_ne_nil_monotone hA hinj hne hmono
  have hle_sort :
      expectedCodeLength p (fun i ↦ oneToOneNonemptyLength (Fintype.card A) i.1) ≤
        expectedCodeLength p (fun i ↦ (d (σ i)).length) := by
    rw [expectedCodeLength_def, expectedCodeLength_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hpt i)) ENNReal.toReal_nonneg
  exact hle_sort.trans (expectedCodeLength_sort_le p hp d)

end Optimality

/-! ### Optimal expected lengths and threshold relation -/

section OptimalExpectedLength

/-- Minimum expected codeword length $\sum_{i < n} p_i \lfloor \log_k((k-1)(i+1)) \rfloor$
achievable by a $k$-ary one-to-one source code (allowing the empty codeword). -/
@[expose] noncomputable def optimalOneToOneEmptyLength (k : ℕ) {n : ℕ} (p : PMF (Fin n)) : ℝ :=
  expectedCodeLength p (fun i ↦ oneToOneEmptyLength k i.1)

/-- Definitional unfolding of `optimalOneToOneEmptyLength`. -/
lemma optimalOneToOneEmptyLength_def (k : ℕ) {n : ℕ} (p : PMF (Fin n)) :
    optimalOneToOneEmptyLength k p =
      expectedCodeLength p (fun i ↦ oneToOneEmptyLength k i.1) := rfl

/-- `optimalOneToOneEmptyLength k p` is nonnegative for every `k` and `p`. -/
theorem optimalOneToOneEmptyLength_nonneg (k : ℕ) {n : ℕ} (p : PMF (Fin n)) :
    0 ≤ optimalOneToOneEmptyLength k p :=
  expectedCodeLength_nonneg p _

/-- Minimum expected codeword length $\sum_{i < n} p_i \lfloor \log_k((k-1)(i+1)+1) \rfloor$
achievable by a $k$-ary nonempty one-to-one source code (forbidding the empty codeword). -/
@[expose] noncomputable def optimalOneToOneNonemptyLength (k : ℕ) {n : ℕ} (p : PMF (Fin n)) : ℝ :=
  expectedCodeLength p (fun i ↦ oneToOneNonemptyLength k i.1)

/-- Definitional unfolding of `optimalOneToOneNonemptyLength`. -/
lemma optimalOneToOneNonemptyLength_def (k : ℕ) {n : ℕ} (p : PMF (Fin n)) :
    optimalOneToOneNonemptyLength k p =
      expectedCodeLength p (fun i ↦ oneToOneNonemptyLength k i.1) := rfl

/-- `optimalOneToOneNonemptyLength k p` is nonnegative for every `k` and `p`. -/
theorem optimalOneToOneNonemptyLength_nonneg (k : ℕ) {n : ℕ} (p : PMF (Fin n)) :
    0 ≤ optimalOneToOneNonemptyLength k p :=
  expectedCodeLength_nonneg p _

/-- For `2 ≤ Fintype.card A`, `radixOneToOneCode A n` attains `optimalOneToOneEmptyLength`. -/
theorem expectedCodeLength_radixOneToOneCode_eq {A : Type*} [Fintype A]
    (hA : 2 ≤ Fintype.card A) {n : ℕ} (p : PMF (Fin n)) :
    expectedCodeLength p (fun i ↦ (radixOneToOneCode A n i).length) =
      optimalOneToOneEmptyLength (Fintype.card A) p := by
  rw [optimalOneToOneEmptyLength_def]
  congr 1
  ext i
  exact length_radixOneToOneCode hA n i

/-- For `2 ≤ Fintype.card A`, `nonemptyRadixOneToOneCode A n` attains
`optimalOneToOneNonemptyLength`. -/
theorem expectedCodeLength_nonemptyRadixOneToOneCode_eq {A : Type*} [Fintype A]
    (hA : 2 ≤ Fintype.card A) {n : ℕ} (p : PMF (Fin n)) :
    expectedCodeLength p (fun i ↦ (nonemptyRadixOneToOneCode A n i).length) =
      optimalOneToOneNonemptyLength (Fintype.card A) p := by
  rw [optimalOneToOneNonemptyLength_def]
  congr 1
  ext i
  exact length_nonemptyRadixOneToOneCode hA n i

private lemma mul_threshold_add_k {k i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i) :
    (k - 1) * ((k ^ i - 1) / (k - 1) - 1) + k = k ^ i := by
  have hdiv : (k ^ i - 1) / (k - 1) = geomSum k i := by
    rw [← mul_geomSum k i (by omega), Nat.mul_div_cancel_left _ (by omega)]
  have hge1 : 1 ≤ geomSum k i := by
    have h0 : 0 ∈ Finset.range i := Finset.mem_range.mpr (by omega)
    simpa [geomSum] using Finset.single_le_sum (f := fun l ↦ k ^ l) (fun _ _ ↦ Nat.zero_le _) h0
  have hpow : k ≤ k ^ i := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ k) hi
  have hsub : (k - 1) * (geomSum k i - 1) = (k - 1) * geomSum k i - (k - 1) := by
    simpa only [mul_one] using Nat.mul_sub_left_distrib (k - 1) (geomSum k i) 1
  rw [hdiv, hsub, mul_geomSum k i (by omega)]
  omega

/-- Each geometric shell threshold $(k^i - 1)/(k - 1) - 1$ for
$1 \le i \le \lfloor \log_k((k - 1)n + 1) \rfloor$ lies strictly below $n$. -/
lemma geomThreshold_lt {k n i : ℕ} (hk : 2 ≤ k)
    (hi : i ∈ Finset.Icc 1 (Nat.log k ((k - 1) * n + 1))) :
    (k ^ i - 1) / (k - 1) - 1 < n := by
  rw [Finset.mem_Icc] at hi
  have hpow : k ^ i ≤ (k - 1) * n + 1 := Nat.pow_le_of_le_log (by omega) hi.2
  have hid : (k - 1) * ((k ^ i - 1) / (k - 1) - 1) + k = k ^ i := mul_threshold_add_k hk hi.1
  have hmul : (k - 1) * ((k ^ i - 1) / (k - 1) - 1) < (k - 1) * n := by omega
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma threshold_inj {k i₁ i₂ : ℕ} (hk : 2 ≤ k) (hi₁ : 1 ≤ i₁) (hi₂ : 1 ≤ i₂)
    (heq : (k ^ i₁ - 1) / (k - 1) - 1 = (k ^ i₂ - 1) / (k - 1) - 1) : i₁ = i₂ := by
  have hpow : k ^ i₁ = k ^ i₂ := by
    rw [← mul_threshold_add_k hk hi₁, ← mul_threshold_add_k hk hi₂, heq]
  exact Nat.pow_right_injective (by omega) hpow

private lemma oneToOneNonemptyLength_eq_empty_add_one {k n i : ℕ} (hk : 2 ≤ k)
    (hi : i ∈ Finset.Icc 1 (Nat.log k ((k - 1) * n + 1))) :
    oneToOneNonemptyLength k ((k ^ i - 1) / (k - 1) - 1) =
      oneToOneEmptyLength k ((k ^ i - 1) / (k - 1) - 1) + 1 := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  set j := (k ^ i - 1) / (k - 1) - 1
  have hid : (k - 1) * j + k = k ^ i := mul_threshold_add_k hk hi1
  have hmul_add : (k - 1) * (j + 1) = (k - 1) * j + (k - 1) := Nat.mul_add_one (k - 1) j
  have hpow1 : 1 ≤ k ^ i := Nat.one_le_pow i k (by omega)
  have hne_val : oneToOneNonemptyLength k j = i := by
    rw [oneToOneNonemptyLength_def, show (k - 1) * (j + 1) + 1 = k ^ i by omega,
      Nat.log_pow (by omega)]
  have hem_val : oneToOneEmptyLength k j = i - 1 := by
    rw [oneToOneEmptyLength_def, show (k - 1) * (j + 1) = k ^ i - 1 by omega]
    have hi_eq : (i - 1) + 1 = i := Nat.sub_add_cancel hi1
    refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
    · have hstep : k ^ i = k ^ (i - 1) * k := by rw [← pow_succ, hi_eq]
      have hpow_pos : 1 ≤ k ^ (i - 1) := Nat.one_le_pow (i - 1) k (by omega)
      have hmul2 : k ^ (i - 1) * 2 ≤ k ^ (i - 1) * k := Nat.mul_le_mul_left _ hk
      omega
    · rw [hi_eq]
      omega
  omega

private lemma oneToOneNonemptyLength_eq_empty_of_not_threshold {k n : ℕ} (hk : 2 ≤ k) (j : Fin n)
    (hno : ¬ ∃ i ∈ Finset.Icc 1 (Nat.log k ((k - 1) * n + 1)),
      (k ^ i - 1) / (k - 1) - 1 = j.1) :
    oneToOneNonemptyLength k j.1 = oneToOneEmptyLength k j.1 := by
  set L := oneToOneNonemptyLength k j.1
  have hL1 : 1 ≤ L := one_le_oneToOneNonemptyLength hk j.1
  have hle : k ^ L ≤ (k - 1) * (j.1 + 1) + 1 := pow_oneToOneNonemptyLength_le hk j.1
  have hlt : (k - 1) * (j.1 + 1) + 1 < k ^ (L + 1) := lt_pow_oneToOneNonemptyLength_succ hk j.1
  have hne : k ^ L ≠ (k - 1) * (j.1 + 1) + 1 := by
    intro heq
    have hL_le : L ≤ Nat.log k ((k - 1) * n + 1) := by
      refine Nat.le_log_of_pow_le (by omega) ?_
      have hmul_le : (k - 1) * (j.1 + 1) ≤ (k - 1) * n := Nat.mul_le_mul_left (k - 1) j.2
      omega
    have htL : (k ^ L - 1) / (k - 1) - 1 = j.1 := by
      have hsub : k ^ L - 1 = (k - 1) * (j.1 + 1) := by omega
      rw [hsub, Nat.mul_div_cancel_left (j.1 + 1) (by omega), Nat.add_sub_cancel]
    exact hno ⟨L, Finset.mem_Icc.mpr ⟨hL1, hL_le⟩, htL⟩
  rw [oneToOneEmptyLength_def]
  exact (Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)).symm

/-- **Exact relation between nonempty and general one-to-one optimal expected lengths**: for
`2 ≤ k` and any `p : PMF (Fin n)`, `optimalOneToOneNonemptyLength k p` exceeds
`optimalOneToOneEmptyLength k p` by the sum of probability masses at the geometric shell
thresholds $(k^i - 1)/(k - 1) - 1$ for $1 \le i \le \lfloor \log_k((k - 1)n + 1) \rfloor$. -/
theorem optimalOneToOneNonemptyLength_eq_add_sum {k n : ℕ} (hk : 2 ≤ k) (p : PMF (Fin n)) :
    optimalOneToOneNonemptyLength k p =
      optimalOneToOneEmptyLength k p +
        ∑ i ∈ Finset.Icc 1 (Nat.log k ((k - 1) * n + 1)),
          if h : (k ^ i - 1) / (k - 1) - 1 < n then
            (p ⟨(k ^ i - 1) / (k - 1) - 1, h⟩).toReal
          else 0 := by
  classical
  set M := Nat.log k ((k - 1) * n + 1)
  rw [optimalOneToOneNonemptyLength_def, optimalOneToOneEmptyLength_def,
    expectedCodeLength_def, expectedCodeLength_def]
  have hpt : ∀ j : Fin n,
      (p j).toReal * (oneToOneNonemptyLength k j.1 : ℝ) =
        (p j).toReal * (oneToOneEmptyLength k j.1 : ℝ) +
          if ∃ i ∈ Finset.Icc 1 M, (k ^ i - 1) / (k - 1) - 1 = j.1 then
            (p j).toReal
          else 0 := fun j ↦ by
    split_ifs with hex
    · obtain ⟨i, hi, hti⟩ := hex
      have hlen : oneToOneNonemptyLength k j.1 = oneToOneEmptyLength k j.1 + 1 := by
        simpa [hti] using oneToOneNonemptyLength_eq_empty_add_one hk hi
      rw [hlen, Nat.cast_add, Nat.cast_one]
      ring
    · rw [oneToOneNonemptyLength_eq_empty_of_not_threshold hk j hex, add_zero]
  simp_rw [hpt, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i hi ↦ ⟨(k ^ i - 1) / (k - 1) - 1, geomThreshold_lt hk hi⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, rfl⟩)
    (fun i₁ hi₁ i₂ hi₂ heq ↦
      threshold_inj hk (Finset.mem_Icc.mp hi₁).1 (Finset.mem_Icc.mp hi₂).1
        (congrArg Fin.val heq))
    (fun j hj ↦ ?_) (fun i hi ↦ ?_)
  · obtain ⟨i, hi, hti⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨i, hi, Fin.ext hti⟩
  · split_ifs with hlt
    · rfl
    · exact False.elim (hlt (geomThreshold_lt hk hi))

end OptimalExpectedLength

/-! ### Non-vacuity and strict-gap witnesses on `Fin 3` -/

section Witnesses

private noncomputable def finThreeTestPMF : PMF (Fin 3) :=
  PMF.ofFintype ![(4 : ℝ≥0∞) / 7, 2 / 7, 1 / 7] <| by
    rw [Fin.sum_univ_three]
    dsimp
    rw [← ENNReal.add_div, ← ENNReal.add_div, show (4 : ℝ≥0∞) + 2 + 1 = 7 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]

private lemma finThreeTestPMF_apply_zero : (finThreeTestPMF 0).toReal = 4 / 7 := by
  simp [finThreeTestPMF]

private lemma finThreeTestPMF_apply_one : (finThreeTestPMF 1).toReal = 2 / 7 := by
  simp [finThreeTestPMF]

private lemma finThreeTestPMF_apply_two : (finThreeTestPMF 2).toReal = 1 / 7 := by
  simp [finThreeTestPMF]

private lemma finThreeTestPMF_antitone : Antitone (fun i ↦ (finThreeTestPMF i).toReal) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [finThreeTestPMF_apply_zero, finThreeTestPMF_apply_one,
      finThreeTestPMF_apply_two] at hij ⊢ <;>
    norm_num

/-- Concrete optimality and strict-gap witness for general one-to-one binary codes on `Fin 3`:
for $p = (4/7, 2/7, 1/7)$, `optimalOneToOneEmptyLength 2 p = 3 / 7` (attained by
`radixOneToOneCode Bool 3`), while the reversed-length injective code
`([false, false], [false], [])` has strictly larger expected length `10 / 7`. -/
private theorem exists_fin_three_bool_oneToOneEmpty_witness :
    ∃ (p : PMF (Fin 3)) (d : Fin 3 → List Bool),
      Antitone (fun i ↦ (p i).toReal) ∧
      IsOneToOneCode d ∧
      optimalOneToOneEmptyLength 2 p = 3 / 7 ∧
      expectedCodeLength p (fun i ↦ (radixOneToOneCode Bool 3 i).length) = 3 / 7 ∧
      optimalOneToOneEmptyLength 2 p < expectedCodeLength p (fun i ↦ (d i).length) := by
  let d : Fin 3 → List Bool := ![[false, false], [false], []]
  have hd : IsOneToOneCode d := by
    rw [isOneToOneCode_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
  have hlen0 : oneToOneEmptyLength 2 0 = 0 := oneToOneEmptyLength_zero (by norm_num)
  have hlen1 : oneToOneEmptyLength 2 1 = 1 := by
    rw [oneToOneEmptyLength_def]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hlen2 : oneToOneEmptyLength 2 2 = 1 := by
    rw [oneToOneEmptyLength_def]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hopt : optimalOneToOneEmptyLength 2 finThreeTestPMF = 3 / 7 := by
    rw [optimalOneToOneEmptyLength_def, expectedCodeLength_def, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hlen0, hlen1, hlen2,
      finThreeTestPMF_apply_zero, finThreeTestPMF_apply_one, finThreeTestPMF_apply_two]
    norm_num
  have hradix :
      expectedCodeLength finThreeTestPMF (fun i ↦ (radixOneToOneCode Bool 3 i).length) = 3 / 7 := by
    have hcongr : (fun i : Fin 3 ↦ (radixOneToOneCode Bool 3 i).length) =
        fun i : Fin 3 ↦ oneToOneEmptyLength 2 i.1 := by
      ext i
      rw [length_radixOneToOneCode (by simp [Fintype.card_bool]) 3 i]
      simp [Fintype.card_bool]
    rw [hcongr, ← optimalOneToOneEmptyLength_def, hopt]
  have hd_len : expectedCodeLength finThreeTestPMF (fun i ↦ (d i).length) = 10 / 7 := by
    rw [expectedCodeLength_def, Fin.sum_univ_three]
    simp only [finThreeTestPMF_apply_zero, finThreeTestPMF_apply_one, finThreeTestPMF_apply_two,
      d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, List.length_cons,
      List.length_nil]
    norm_num
  refine ⟨finThreeTestPMF, d, finThreeTestPMF_antitone, hd, hopt, hradix, ?_⟩
  rw [hopt, hd_len]
  norm_num

/-- Concrete optimality and strict-gap witness for nonempty one-to-one binary codes on `Fin 3`:
for $p = (4/7, 2/7, 1/7)$, `optimalOneToOneNonemptyLength 2 p = 8 / 7` (attained by
`nonemptyRadixOneToOneCode Bool 3`), while the prefix-free code
`([false], [true, false], [true, true])` has strictly larger expected length `10 / 7`. -/
private theorem exists_fin_three_bool_oneToOneNonempty_witness :
    ∃ (p : PMF (Fin 3)) (d : Fin 3 → List Bool),
      Antitone (fun i ↦ (p i).toReal) ∧
      IsNonemptyOneToOneCode d ∧
      optimalOneToOneNonemptyLength 2 p = 8 / 7 ∧
      expectedCodeLength p (fun i ↦ (nonemptyRadixOneToOneCode Bool 3 i).length) = 8 / 7 ∧
      optimalOneToOneNonemptyLength 2 p < expectedCodeLength p (fun i ↦ (d i).length) := by
  let d : Fin 3 → List Bool := ![[false], [true, false], [true, true]]
  have hd : IsNonemptyOneToOneCode d := by
    rw [isNonemptyOneToOneCode_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
    · fin_cases i <;> simp [d]
  have hlen0 : oneToOneNonemptyLength 2 0 = 1 := by
    rw [oneToOneNonemptyLength_def]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hlen1 : oneToOneNonemptyLength 2 1 = 1 := by
    rw [oneToOneNonemptyLength_def]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hlen2 : oneToOneNonemptyLength 2 2 = 2 := by
    rw [oneToOneNonemptyLength_def]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have hopt : optimalOneToOneNonemptyLength 2 finThreeTestPMF = 8 / 7 := by
    rw [optimalOneToOneNonemptyLength_def, expectedCodeLength_def, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hlen0, hlen1, hlen2,
      finThreeTestPMF_apply_zero, finThreeTestPMF_apply_one, finThreeTestPMF_apply_two]
    norm_num
  have hradix :
      expectedCodeLength finThreeTestPMF
        (fun i ↦ (nonemptyRadixOneToOneCode Bool 3 i).length) = 8 / 7 := by
    have hcongr : (fun i : Fin 3 ↦ (nonemptyRadixOneToOneCode Bool 3 i).length) =
        fun i : Fin 3 ↦ oneToOneNonemptyLength 2 i.1 := by
      ext i
      rw [length_nonemptyRadixOneToOneCode (by simp [Fintype.card_bool]) 3 i]
      simp [Fintype.card_bool]
    rw [hcongr, ← optimalOneToOneNonemptyLength_def, hopt]
  have hd_len : expectedCodeLength finThreeTestPMF (fun i ↦ (d i).length) = 10 / 7 := by
    rw [expectedCodeLength_def, Fin.sum_univ_three]
    simp only [finThreeTestPMF_apply_zero, finThreeTestPMF_apply_one, finThreeTestPMF_apply_two,
      d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, List.length_cons,
      List.length_nil]
    norm_num
  refine ⟨finThreeTestPMF, d, finThreeTestPMF_antitone, hd, hopt, hradix, ?_⟩
  rw [hopt, hd_len]
  norm_num

end Witnesses

end PaperLib.InformationTheory

end
