module

public import PaperLib.Computability.ProbabilisticPolynomial.HammingClosestPair

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weight-Shell Reductions and Subquadratic Inner-Product and Jaccard Similarity Circuits

This module establishes the Boolean hypercube weight-shell identity
$H(u, v) + 2 \langle u, v \rangle = |u| + |v|$, proves exact $(d + 1)^2$ weight-bucket reductions
from Bichromatic Minimum Inner Product, Orthogonal Vectors, and Maximum Inner Product to
Bichromatic Hamming Furthest and Closest Pair over $0 \le I, J \le d$, constructs local
$(3 d + 2)$-dimensional weight-tag gadgets yielding subquadratic $n^{2 - 1 / O(c \log^2 c)}$
randomized De Morgan circuits, and derives the corresponding subquadratic circuit bound for
Bichromatic Maximum Jaccard Similarity on nonempty sets.

## Main declarations

* `Computability.boolInnerProd` and `Computability.hammingCubeDist_add_two_mul_boolInnerProd`:
  Boolean inner product $|\{r \mid u_r = 1 \wedge v_r = 1\}|$ and exact weight-shell identity.
* `Computability.exists_boolInnerProd_le_iff_weight_buckets`,
  `Computability.exists_orthogonal_iff_weight_buckets`, and
  `Computability.exists_boolInnerProd_ge_iff_weight_buckets`: $(d + 1)^2$ weight-shell reductions
  in unchanged dimension $d$ covering weight-$0$ vectors ($0 \le I, J \le d$).
* `Computability.bichromaticMinInnerProdBool`, `Computability.bichromaticMaxInnerProdBool`, and
  `Computability.bichromaticOrthogonalVectorsBool`: Boolean decision problems with subquadratic
  randomized circuit upper bounds `Computability.exists_pure_subquadratic_bichromaticMinInnerProd`
  and `Computability.exists_pure_subquadratic_bichromaticMaxInnerProd`.
* `Computability.jaccardSim`, `Computability.jaccardSim_eq_of_card`,
  `Computability.jaccardSim_le_jaccardSim_iff`, and
  `Computability.exists_pure_subquadratic_bichromaticMaxJaccard`: Jaccard similarity identity,
  monotonicity in $|R \cap B|$ on fixed-cardinality buckets, and subquadratic circuit upper bound.
-/

@[expose] public section

namespace Computability

/-! ### Boolean Inner Product and $(d + 1)^2$ Weight-Shell Reductions -/

/-- Integer inner product $\langle u, v \rangle = |\{r \mid u_r = \mathrm{true} \wedge
v_r = \mathrm{true}\}|$ of two Boolean vectors $u, v \in \{0, 1\}^\iota$. -/
def boolInnerProd {ι : Type*} [Fintype ι] (u v : ι → Bool) : ℕ :=
  (Finset.univ.filter fun r : ι ↦ u r = true ∧ v r = true).card

/-- Definitional unfolding of `Computability.boolInnerProd`. -/
lemma boolInnerProd_def {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    boolInnerProd u v = (Finset.univ.filter fun r : ι ↦ u r = true ∧ v r = true).card := rfl

/-- `boolInnerProd` with the all-`false` vector on the left vanishes. -/
@[simp] lemma boolInnerProd_const_false_left {ι : Type*} [Fintype ι] (v : ι → Bool) :
    boolInnerProd (fun _ : ι ↦ false) v = 0 := by
  simp [boolInnerProd]

/-- Fundamental Boolean hypercube weight-shell identity:
$H(u, v) + 2 \langle u, v \rangle = |u| + |v|$. -/
theorem hammingCubeDist_add_two_mul_boolInnerProd {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    hammingCubeDist u v + 2 * boolInnerProd u v =
      BooleanCircuit.hammingWeight u + BooleanCircuit.hammingWeight v := by
  rw [hammingCubeDist_eq_card_filter, boolInnerProd]
  have hwu : BooleanCircuit.hammingWeight u = (Finset.univ.filter fun r : ι ↦ u r = true).card :=
    rfl
  have hwv : BooleanCircuit.hammingWeight v = (Finset.univ.filter fun r : ι ↦ v r = true).card :=
    rfl
  rw [hwu, hwv, Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases u r <;> cases v r <;> simp

/-- Exact $(d + 1)^2$ weight-shell reduction for Bichromatic Minimum Inner Product in unchanged
dimension $d$: a red-blue pair with $\langle u, v \rangle \le k$ exists in $S_r \times S_b$ iff
for some $0 \le I, J \le d$, the weight shells $S_{r, I}$ and $S_{b, J}$ contain a pair at Hamming
distance at least $I + J - 2 k$. -/
theorem exists_boolInnerProd_le_iff_weight_buckets {d : ℕ}
    (S_r S_b : Finset (Fin d → Bool)) (k : ℕ) :
    (∃ u ∈ S_r, ∃ v ∈ S_b, boolInnerProd u v ≤ k) ↔
      ∃ I ∈ Finset.range (d + 1), ∃ J ∈ Finset.range (d + 1),
        ∃ u ∈ S_r.filter (fun x ↦ BooleanCircuit.hammingWeight x = I),
          ∃ v ∈ S_b.filter (fun y ↦ BooleanCircuit.hammingWeight y = J),
            I + J - 2 * k ≤ hammingCubeDist u v := by
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    let I := BooleanCircuit.hammingWeight u
    let J := BooleanCircuit.hammingWeight v
    have hI : I < d + 1 := Nat.lt_succ_of_le
      ((BooleanCircuit.hammingWeight_le_card u).trans_eq (Fintype.card_fin d))
    have hJ : J < d + 1 := Nat.lt_succ_of_le
      ((BooleanCircuit.hammingWeight_le_card v).trans_eq (Fintype.card_fin d))
    refine ⟨I, Finset.mem_range.mpr hI, J, Finset.mem_range.mpr hJ,
      u, Finset.mem_filter.mpr ⟨hu, rfl⟩, v, Finset.mem_filter.mpr ⟨hv, rfl⟩, ?_⟩
    have hid := hammingCubeDist_add_two_mul_boolInnerProd u v
    dsimp only [I, J]; omega
  · rintro ⟨I, _, J, _, u, hu, v, hv, hdist⟩
    rcases Finset.mem_filter.mp hu with ⟨huS, hwu⟩
    rcases Finset.mem_filter.mp hv with ⟨hvS, hwv⟩
    refine ⟨u, huS, v, hvS, ?_⟩
    have hid := hammingCubeDist_add_two_mul_boolInnerProd u v
    omega

/-- Specialization of `exists_boolInnerProd_le_iff_weight_buckets` at $k = 0$: Bichromatic
Orthogonal Vectors reduces to $(d + 1)^2$ weight-bucket instances of Bichromatic Hamming Furthest
Pair at threshold $I + J$ over $0 \le I, J \le d$. -/
theorem exists_orthogonal_iff_weight_buckets {d : ℕ} (S_r S_b : Finset (Fin d → Bool)) :
    (∃ u ∈ S_r, ∃ v ∈ S_b, boolInnerProd u v = 0) ↔
      ∃ I ∈ Finset.range (d + 1), ∃ J ∈ Finset.range (d + 1),
        ∃ u ∈ S_r.filter (fun x ↦ BooleanCircuit.hammingWeight x = I),
          ∃ v ∈ S_b.filter (fun y ↦ BooleanCircuit.hammingWeight y = J),
            I + J ≤ hammingCubeDist u v := by
  simpa using exists_boolInnerProd_le_iff_weight_buckets S_r S_b 0

/-- Exact $(d + 1)^2$ weight-shell reduction for Bichromatic Maximum Inner Product in unchanged
dimension $d$: a red-blue pair with $k \le \langle u, v \rangle$ exists in $S_r \times S_b$ iff
for some $0 \le I, J \le d$ with $2 k \le I + J$, the weight shells $S_{r, I}$ and $S_{b, J}$
contain a pair at Hamming distance at most $I + J - 2 k$. -/
theorem exists_boolInnerProd_ge_iff_weight_buckets {d : ℕ}
    (S_r S_b : Finset (Fin d → Bool)) (k : ℕ) :
    (∃ u ∈ S_r, ∃ v ∈ S_b, k ≤ boolInnerProd u v) ↔
      ∃ I ∈ Finset.range (d + 1), ∃ J ∈ Finset.range (d + 1),
        2 * k ≤ I + J ∧
        ∃ u ∈ S_r.filter (fun x ↦ BooleanCircuit.hammingWeight x = I),
          ∃ v ∈ S_b.filter (fun y ↦ BooleanCircuit.hammingWeight y = J),
            hammingCubeDist u v ≤ I + J - 2 * k := by
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    let I := BooleanCircuit.hammingWeight u
    let J := BooleanCircuit.hammingWeight v
    have hI : I < d + 1 := Nat.lt_succ_of_le
      ((BooleanCircuit.hammingWeight_le_card u).trans_eq (Fintype.card_fin d))
    have hJ : J < d + 1 := Nat.lt_succ_of_le
      ((BooleanCircuit.hammingWeight_le_card v).trans_eq (Fintype.card_fin d))
    have hid := hammingCubeDist_add_two_mul_boolInnerProd u v
    refine ⟨I, Finset.mem_range.mpr hI, J, Finset.mem_range.mpr hJ, ?_,
      u, Finset.mem_filter.mpr ⟨hu, rfl⟩, v, Finset.mem_filter.mpr ⟨hv, rfl⟩, ?_⟩ <;>
      (dsimp only [I, J]; omega)
  · rintro ⟨I, _, J, _, h2k, u, hu, v, hv, hdist⟩
    rcases Finset.mem_filter.mp hu with ⟨huS, hwu⟩
    rcases Finset.mem_filter.mp hv with ⟨hvS, hwv⟩
    refine ⟨u, huS, v, hvS, ?_⟩
    have hid := hammingCubeDist_add_two_mul_boolInnerProd u v
    omega

/-! ### General Polylogarithmic Absorption and Disjunction Amplification Combinators -/

/-- General polylogarithmic-factor absorption lemma: for any exponent $p \in \mathbb{N}$,
$K \ge 1$, and $0 < \eta \le 1$, there exists $N_0 \ge 16$ such that for all $n \ge N_0$,
$\lceil K (\lfloor \log_2(n + 2) \rfloor + 3)^p n^{2 - 2 \eta} \rceil_+$ is at most
$\lfloor n^{2 - \eta} \rfloor_+$. -/
lemma exists_nat_threshold_absorb_polylog (p : ℕ) {K η : ℝ} (hK : 1 ≤ K) (hη0 : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n →
      ⌈K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ p * (n : ℝ) ^ (2 - 2 * η)⌉₊ ≤
        ⌊(n : ℝ) ^ (2 - η)⌋₊ := by
  let q : ℕ := p + 1
  let θ := η / (2 * (q : ℝ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by dsimp only [q]; positivity
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  let C_log := 8 * (q : ℝ) / η
  let B := 4 * K * C_log ^ p
  let N₀ := max 16 (⌈B ^ (2 / η)⌉₊ + 1)
  refine ⟨N₀, le_max_left _ _, fun {n} hn ↦ ?_⟩
  have hn16 : 16 ≤ n := (le_max_left 16 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hB_le : B ≤ (n : ℝ) ^ (η / 2) := by
    have hn_gt_B : B ^ (2 / η) ≤ (n : ℝ) := by
      have : ⌈B ^ (2 / η)⌉₊ ≤ n := (Nat.le_succ _).trans ((le_max_right 16 _).trans hn)
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    calc B = (B ^ (2 / η)) ^ (η / 2) := by
          rw [← Real.rpow_mul (by dsimp only [B, C_log]; positivity),
            show (2 / η) * (η / 2) = 1 by field_simp [hη0.ne'], Real.rpow_one]
      _ ≤ (n : ℝ) ^ (η / 2) := Real.rpow_le_rpow (by dsimp only [B, C_log]; positivity)
          hn_gt_B (by positivity)
  have hL_le : (Nat.log 2 (n + 2) + 3 : ℝ) ≤ C_log * (n : ℝ) ^ θ := by
    have hpow2 : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    have hnp2 : (n + 2 : ℝ) ≤ 2 * (n : ℝ) := by
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith only [h16]
    have hl2 : (Nat.log 2 (n + 2) : ℝ) * Real.log 2 ≤ Real.log (2 * (n : ℝ)) := by
      have hpow_r : ((2 ^ Nat.log 2 (n + 2) : ℕ) : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast hpow2
      simpa [Real.log_pow] using Real.log_le_log (by positivity) (hpow_r.trans hnp2)
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by have := two_log_two_gt_one; linarith
    have hlogn_ge : 4 * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by norm_num) (by exact_mod_cast hn16 : (16 : ℝ) ≤ (n : ℝ))
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow] at h1
      norm_num at h1
      linarith
    have hL4 : (Nat.log 2 (n + 2) + 3 : ℝ) ≤ 4 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) hn_pos.ne'] at hl2; nlinarith
    have hlog_rpow : Real.log (n : ℝ) ≤ (2 * (q : ℝ) / η) * (n : ℝ) ^ θ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos θ)
      rw [Real.log_rpow hn_pos] at h1
      have h3 : (2 * (q : ℝ) / η) * (n : ℝ) ^ θ = (n : ℝ) ^ θ / θ := by
        dsimp only [θ]; field_simp [hη0.ne', hq_pos.ne']
      rw [h3, le_div_iff₀ hθ_pos]; linarith
    calc (Nat.log 2 (n + 2) + 3 : ℝ)
        ≤ 4 * ((2 * (q : ℝ) / η) * (n : ℝ) ^ θ) :=
          hL4.trans (mul_le_mul_of_nonneg_left hlog_rpow (by norm_num : (0 : ℝ) ≤ 4))
      _ = C_log * (n : ℝ) ^ θ := by dsimp only [C_log]; ring
  have hprod_le : K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ p ≤ (1 / 4 : ℝ) * (n : ℝ) ^ η := by
    have hp_θ : ((n : ℝ) ^ θ) ^ p ≤ (n : ℝ) ^ (η / 2) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ θ) p, ← Real.rpow_mul hn_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      dsimp only [θ, q]
      push_cast
      calc η / (2 * ((p : ℝ) + 1)) * (p : ℝ)
          ≤ η / (2 * ((p : ℝ) + 1)) * ((p : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = η / 2 := by field_simp [(by positivity : (0 : ℝ) < (p : ℝ) + 1).ne']
    calc K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ p
        ≤ K * (C_log * (n : ℝ) ^ θ) ^ p :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL_le p) (by positivity)
      _ = (1 / 4 : ℝ) * B * ((n : ℝ) ^ θ) ^ p := by dsimp only [B]; rw [mul_pow]; ring
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (η / 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hB_le (by norm_num)) hp_θ
            (by positivity) (by positivity)
      _ = (1 / 4 : ℝ) * (n : ℝ) ^ η := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
  have hn_2η_ge4 : 4 ≤ (n : ℝ) ^ (2 - η) := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    calc (4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      _ ≤ (n : ℝ) ^ (2 - η) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hmain_r : K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ p * (n : ℝ) ^ (2 - 2 * η) + 2 ≤
      (n : ℝ) ^ (2 - η) := by
    have hmul : K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ p * (n : ℝ) ^ (2 - 2 * η) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ (2 - η) := by
      calc K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ p * (n : ℝ) ^ (2 - 2 * η)
          ≤ ((1 / 4 : ℝ) * (n : ℝ) ^ η) * (n : ℝ) ^ (2 - 2 * η) :=
            mul_le_mul_of_nonneg_right hprod_le (by positivity)
        _ = (1 / 4 : ℝ) * (n : ℝ) ^ (2 - η) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
    linarith
  have hceil_le : (⌈K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ p * (n : ℝ) ^ (2 - 2 * η)⌉₊ : ℝ) ≤
      (⌊(n : ℝ) ^ (2 - η)⌋₊ : ℝ) + 0.9 := by
    have hc1 := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ p * (n : ℝ) ^ (2 - 2 * η))).le
    have hf1 := Nat.lt_floor_add_one ((n : ℝ) ^ (2 - η))
    linarith
  by_contra hgt
  push Not at hgt
  have hge1 : (⌊(n : ℝ) ^ (2 - η)⌋₊ : ℝ) + 1 ≤
      (⌈K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ p * (n : ℝ) ^ (2 - 2 * η)⌉₊ : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hgt
  linarith

private lemma nine_tenths_bucket_amp {B n : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n) :
    (B : ℝ) * (9 / 10 : ℝ) ^ (21 * (Nat.log 2 (B * n + 1) + 1) + 1) ≤ 1 / (n : ℝ) := by
  let L := Nat.log 2 (B * n + 1) + 1
  have h2L : B * n + 2 ≤ 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) (B * n + 1)
  have hBn_le : ((B * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
    have : B * n ≤ 2 ^ L := by omega
    exact_mod_cast this
  have hexp : (9 / 10 : ℝ) ^ (21 * L + 1) ≤ 1 / (2 : ℝ) ^ L := by
    calc (9 / 10 : ℝ) ^ (21 * L + 1)
        ≤ (9 / 10 : ℝ) ^ (7 * L) := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      _ = ((9 / 10 : ℝ) ^ 7) ^ L := pow_mul _ 7 L
      _ ≤ (1 / 2 : ℝ) ^ L := pow_le_pow_left₀ (by positivity) (by norm_num) L
      _ = 1 / (2 : ℝ) ^ L := one_div_pow 2 L
  have hBn_pos : (0 : ℝ) < ((B * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hB hn)
  calc (B : ℝ) * (9 / 10 : ℝ) ^ (21 * L + 1)
      ≤ (B : ℝ) * (1 / ((B * n : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hexp.trans (one_div_le_one_div_of_le hBn_pos hBn_le))
          (by positivity)
    _ = 1 / (n : ℝ) := by
        push_cast
        field_simp [(Nat.cast_ne_zero.mpr (by omega) : (B : ℝ) ≠ 0),
          (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]

/-- Disjunction amplification combinator: given `B ≥ 1`, `n ≥ 3`, and `B` Boolean predicates each
computable by a randomized circuit of size `G` with error at most `1 / n`, their disjunction has a
randomized circuit of error at most `1 / n` via majority amplification of each branch. -/
lemma hasRandCircuitSize_or_of_family {α : Type*} {B n G : ℕ} (hB : 1 ≤ B) (hn3 : 3 ≤ n)
    (F : Fin B → (α → Bool) → Bool)
    (hF : ∀ b : Fin B, HasRandCircuitSize (F b) G (1 / (n : ℝ))) :
    let t_b := 21 * (Nat.log 2 (B * n + 1) + 1)
    HasRandCircuitSize (fun z ↦ decide (∃ b : Fin B, F b z = true))
      (B * ((2 * t_b + 1) * G + 2 * (2 * t_b + 2) ^ 2) + B) (1 / (n : ℝ)) := by
  intro t_b
  have hn1 : 1 ≤ n := by omega
  have heach : ∀ b : Fin B,
      HasRandMultiCircuitSize (fun z (_ : Unit) ↦ F b z)
        ((2 * t_b + 1) * G + 2 * (2 * t_b + 2) ^ 2) ((1 / (n : ℝ)) / (B : ℝ)) := by
    intro b
    have hpw := (hF b).to_pointwise
    have h13 : (1 / (n : ℝ)) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn3)
    have hamp := hpw.amplify_majority h13 t_b
    simp only [Fintype.card_unit, Nat.cast_one, one_mul] at hamp
    refine hamp.mono le_rfl ?_
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    rw [le_div_iff₀ hB_pos, mul_comm]
    exact nine_tenths_bucket_amp hB hn1
  have hall := HasRandMultiCircuitSize.finTuple_union heach
  let orAll : BooleanCircuit.MultiCircuit (Fin B × Unit) Unit :=
    (BooleanCircuit.MultiCircuit.relabel fun b ↦ (b, ())).comp
      (BooleanCircuit.MultiCircuit.ofCircuit (BooleanCircuit.bigOrCircuit Finset.univ))
  have htot := hall.comp_det_right orAll
  have hfn : (fun z ↦ orAll.eval (fun bu : Fin B × Unit ↦ F bu.1 z)) =
      (fun z (_ : Unit) ↦ decide (∃ b : Fin B, F b z = true)) := by
    ext z ⟨⟩
    simp only [orAll, BooleanCircuit.MultiCircuit.eval_comp,
      BooleanCircuit.MultiCircuit.eval_ofCircuit, BooleanCircuit.MultiCircuit.eval_relabel]
    rw [Bool.eq_iff_iff, BooleanCircuit.eval_bigOrCircuit_eq_true_iff, decide_eq_true_eq]
    simp
  rw [hfn] at htot
  refine htot.mono (by simp [orAll]) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity)]

/-! ### Local $(3 d + 2)$-Dimensional Weight-Shell Tag Gadgets -/

/-- Canonical equivalence `Fin d ⊕ (Fin (d + 1) ⊕ Fin (d + 1)) ≃ Fin (3 * d + 2)` used by the
local weight-shell tag gadgets. -/
def tagDimEquiv (d : ℕ) : Fin d ⊕ (Fin (d + 1) ⊕ Fin (d + 1)) ≃ Fin (3 * d + 2) :=
  ((Equiv.sumCongr (Equiv.refl (Fin d)) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by ring))

private lemma single_vec_weight_tag {d : ℕ} (I : ℕ) (isRed invTag : Bool) :
    ∃ C : BooleanCircuit.MultiCircuit (Fin d) (Fin (3 * d + 2)),
      C.size ≤ 10 * (d + 1) ^ 2 ∧
      ∀ x : Fin d → Bool, ∀ idx : Fin (3 * d + 2),
        C.eval x idx =
          let act := decide (BooleanCircuit.hammingWeight x = I)
          let tagBit := if invTag then !act else act
          match (tagDimEquiv d).symm idx with
          | Sum.inl r => act && x r
          | Sum.inr (Sum.inl _) => if isRed then tagBit else false
          | Sum.inr (Sum.inr _) => if isRed then false else tagBit := by
  let wtEq : BooleanCircuit.Circuit (Fin d) :=
    weightFuncCircuit d (fun w ↦ decide (w.val = I))
  let tagWire : BooleanCircuit.Circuit (Unit ⊕ Fin d) :=
    if invTag then (BooleanCircuit.Circuit.var (Sum.inl ())).compl
    else BooleanCircuit.Circuit.var (Sum.inl ())
  let step : BooleanCircuit.MultiCircuit (Unit ⊕ Fin d) (Fin (3 * d + 2)) :=
    BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (3 * d + 2) ↦
      match (tagDimEquiv d).symm idx with
      | Sum.inl r =>
        (BooleanCircuit.Circuit.var (Sum.inl ())).inf (BooleanCircuit.Circuit.var (Sum.inr r))
      | Sum.inr (Sum.inl _) => if isRed then tagWire else BooleanCircuit.Circuit.const false
      | Sum.inr (Sum.inr _) => if isRed then BooleanCircuit.Circuit.const false else tagWire
  let C := ((BooleanCircuit.MultiCircuit.ofCircuit wtEq).pair
    (BooleanCircuit.MultiCircuit.relabel id)).comp step
  refine ⟨C, ?_, fun x idx ↦ ?_⟩
  · simp only [C, step, BooleanCircuit.MultiCircuit.size_comp,
      BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_ofCircuit,
      BooleanCircuit.MultiCircuit.size_relabel, BooleanCircuit.MultiCircuit.size_ofCircuitFamily,
      add_zero]
    have hw : wtEq.size ≤ 8 * (d + 1) ^ 2 :=
      size_weightFuncCircuit_le d (fun w ↦ decide (w.val = I))
    have hstep : (∑ idx : Fin (3 * d + 2),
        (match (tagDimEquiv d).symm idx with
          | Sum.inl r =>
            (BooleanCircuit.Circuit.var (Sum.inl ())).inf (BooleanCircuit.Circuit.var (Sum.inr r))
          | Sum.inr (Sum.inl _) => if isRed then tagWire else BooleanCircuit.Circuit.const false
          | Sum.inr (Sum.inr _) =>
            if isRed then BooleanCircuit.Circuit.const false else tagWire).size) ≤ 3 * d + 2 := by
      calc (∑ idx : Fin (3 * d + 2), _) ≤ ∑ _idx : Fin (3 * d + 2), 1 := by
            refine Finset.sum_le_sum fun idx _ ↦ ?_
            rcases (tagDimEquiv d).symm idx with (r | (a | b))
            · simp
            · dsimp only [tagWire]; split_ifs <;> simp
            · dsimp only [tagWire]; split_ifs <;> simp
        _ = 3 * d + 2 := by simp
    have hquad : 8 * (d + 1) ^ 2 + (3 * d + 2) ≤ 10 * (d + 1) ^ 2 := by nlinarith only []
    exact (Nat.add_le_add hw hstep).trans hquad
  · simp only [C, step, BooleanCircuit.MultiCircuit.eval_comp,
      BooleanCircuit.MultiCircuit.eval_ofCircuitFamily]
    have hact : wtEq.eval x = decide (BooleanCircuit.hammingWeight x = I) := by
      simp only [wtEq, eval_weightFuncCircuit]
    rcases (tagDimEquiv d).symm idx with (r | (a | b))
    · simp [BooleanCircuit.Circuit.eval_inf, hact]
    · dsimp only [tagWire]
      split_ifs <;> simp [bool_compl_eq_not, hact]
    · dsimp only [tagWire]
      split_ifs <;> simp [bool_compl_eq_not, hact]

private lemma weight_tag_hamming_eq {d I J : ℕ} (invTag : Bool) (x y : Fin d → Bool) :
    let u : Fin (3 * d + 2) → Bool := fun idx ↦
      let act := decide (BooleanCircuit.hammingWeight x = I)
      let tagBit := if invTag then !act else act
      match (tagDimEquiv d).symm idx with
      | Sum.inl r => act && x r
      | Sum.inr (Sum.inl _) => tagBit
      | Sum.inr (Sum.inr _) => false
    let v : Fin (3 * d + 2) → Bool := fun idx ↦
      let act := decide (BooleanCircuit.hammingWeight y = J)
      let tagBit := if invTag then !act else act
      match (tagDimEquiv d).symm idx with
      | Sum.inl r => act && y r
      | Sum.inr (Sum.inl _) => false
      | Sum.inr (Sum.inr _) => tagBit
    hammingCubeDist u v =
      hammingCubeDist (fun r : Fin d ↦ decide (BooleanCircuit.hammingWeight x = I) && x r)
        (fun r : Fin d ↦ decide (BooleanCircuit.hammingWeight y = J) && y r) +
      (if (if invTag then !decide (BooleanCircuit.hammingWeight x = I)
           else decide (BooleanCircuit.hammingWeight x = I)) = true then d + 1 else 0) +
      (if (if invTag then !decide (BooleanCircuit.hammingWeight y = J)
           else decide (BooleanCircuit.hammingWeight y = J)) = true then d + 1 else 0) := by
  intro u v
  have hpull : hammingCubeDist u v =
      hammingCubeDist (u ∘ tagDimEquiv d) (v ∘ tagDimEquiv d) := by
    rw [hammingCubeDist_eq_card_filter, hammingCubeDist_eq_card_filter]
    refine Finset.card_bij (fun idx _ ↦ (tagDimEquiv d).symm idx) ?_ ?_ ?_
    · intro idx hidx; simpa [Function.comp_apply] using (Finset.mem_filter.mp hidx).2
    · intro a _ b _ h; exact (tagDimEquiv d).symm.injective h
    · intro w hw
      refine ⟨tagDimEquiv d w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (tagDimEquiv d).symm_apply_apply w⟩
      simpa [Function.comp_apply] using (Finset.mem_filter.mp hw).2
  rw [hpull, hammingCubeDist_eq_card_filter, Finset.card_filter, Fintype.sum_sum_type,
    Fintype.sum_sum_type, add_assoc]
  congr 1
  · rw [hammingCubeDist_eq_card_filter, Finset.card_filter]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [u, v, Function.comp_apply]
  · congr 1
    · cases invTag <;> by_cases hx : BooleanCircuit.hammingWeight x = I <;>
        simp [u, v, Function.comp_apply, hx]
    · cases invTag <;> by_cases hy : BooleanCircuit.hammingWeight y = J <;>
        simp [u, v, Function.comp_apply, hy]

/-- Local $O(n d^2)$-gate circuit reducing a single weight-shell Furthest-Pair bucket `(I, J)` to
`bichromaticHammingFurthestPairBool (3 * d + 2) (K + 2 * d + 2) n`. -/
lemma exists_weightShellFurthestMap (d I J K n : ℕ) :
    ∃ C : BooleanCircuit.MultiCircuit (BlockVar n n d) (BlockVar n n (3 * d + 2)),
      C.size ≤ 20 * n * (d + 1) ^ 2 ∧
      ∀ z : BlockVar n n d → Bool,
        bichromaticHammingFurthestPairBool (3 * d + 2) (K + 2 * d + 2) n (C.eval z) =
          decide (∃ i : Fin n, ∃ j : Fin n,
            BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) = I ∧
            BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) = J ∧
            K ≤ hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))) := by
  obtain ⟨Cr, hCr_sz, hCr_ev⟩ := single_vec_weight_tag (d := d) I true false
  obtain ⟨Cb, hCb_sz, hCb_ev⟩ := single_vec_weight_tag (d := d) J false false
  let redAll := BooleanCircuit.MultiCircuit.finTuple fun i : Fin n ↦
    Cr.mapInput fun r : Fin d ↦ (Sum.inl (i, r) : BlockVar n n d)
  let blueAll := BooleanCircuit.MultiCircuit.finTuple fun j : Fin n ↦
    Cb.mapInput fun r : Fin d ↦ (Sum.inr (j, r) : BlockVar n n d)
  refine ⟨redAll.pair blueAll, ?_, fun z ↦ ?_⟩
  · simp only [redAll, blueAll, BooleanCircuit.MultiCircuit.size_pair,
      BooleanCircuit.MultiCircuit.size_finTuple, BooleanCircuit.MultiCircuit.size_mapInput]
    have h1 : (∑ _i : Fin n, Cr.size) ≤ n * (10 * (d + 1) ^ 2) :=
      (Finset.sum_le_sum (s := Finset.univ) fun _ _ ↦ hCr_sz).trans_eq (by simp)
    have h2 : (∑ _j : Fin n, Cb.size) ≤ n * (10 * (d + 1) ^ 2) :=
      (Finset.sum_le_sum (s := Finset.univ) fun _ _ ↦ hCb_sz).trans_eq (by simp)
    linarith only [h1, h2]
  · rw [Bool.eq_iff_iff, bichromaticHammingFurthestPairBool_def,
      bichromaticFurthestPairBool_eq_true_iff, decide_eq_true_eq]
    have hij_iff : ∀ (i j : Fin n),
        (K + 2 * d + 2 ≤ hammingCubeDist
          (fun idx ↦ (redAll.pair blueAll).eval z (Sum.inl (i, idx)))
          (fun idx ↦ (redAll.pair blueAll).eval z (Sum.inr (j, idx)))) ↔
        (BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) = I ∧
          BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) = J ∧
          K ≤ hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))) := by
      intro i j
      let x : Fin d → Bool := fun r ↦ z (Sum.inl (i, r))
      let y : Fin d → Bool := fun r ↦ z (Sum.inr (j, r))
      have hu : (fun idx ↦ (redAll.pair blueAll).eval z (Sum.inl (i, idx))) =
          (fun idx ↦
            let act := decide (BooleanCircuit.hammingWeight x = I)
            let tagBit := if false then !act else act
            match (tagDimEquiv d).symm idx with
            | Sum.inl r => act && x r
            | Sum.inr (Sum.inl _) => tagBit
            | Sum.inr (Sum.inr _) => false) :=
        funext fun idx ↦ by
          simp only [redAll, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
            BooleanCircuit.MultiCircuit.eval_finTuple, BooleanCircuit.MultiCircuit.eval_mapInput]
          exact hCr_ev x idx
      have hv : (fun idx ↦ (redAll.pair blueAll).eval z (Sum.inr (j, idx))) =
          (fun idx ↦
            let act := decide (BooleanCircuit.hammingWeight y = J)
            let tagBit := if false then !act else act
            match (tagDimEquiv d).symm idx with
            | Sum.inl r => act && y r
            | Sum.inr (Sum.inl _) => false
            | Sum.inr (Sum.inr _) => tagBit) :=
        funext fun idx ↦ by
          simp only [blueAll, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inr,
            BooleanCircuit.MultiCircuit.eval_finTuple, BooleanCircuit.MultiCircuit.eval_mapInput]
          exact hCb_ev y idx
      rw [hu, hv, weight_tag_hamming_eq false x y]
      change _ ↔ BooleanCircuit.hammingWeight x = I ∧ BooleanCircuit.hammingWeight y = J ∧
        K ≤ hammingCubeDist x y
      by_cases hx : BooleanCircuit.hammingWeight x = I <;>
        by_cases hy : BooleanCircuit.hammingWeight y = J
      · simp only [hx, hy, decide_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, true_and]
        have heq : hammingCubeDist (fun r ↦ x r) (fun r ↦ y r) = hammingCubeDist x y := rfl
        rw [heq]; omega
      · simp only [hx, hy, decide_true, decide_false, ↓reduceIte, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, true_and, false_and, iff_false]
        have hle := (hammingCubeDist_le_card (fun r : Fin d ↦ x r) (fun _ ↦ false)).trans_eq
          (Fintype.card_fin d)
        omega
      · simp only [hx, hy, decide_true, decide_false, ↓reduceIte, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, false_and, iff_false]
        have hle := (hammingCubeDist_le_card (fun _ : Fin d ↦ false) (fun r ↦ y r)).trans_eq
          (Fintype.card_fin d)
        omega
      · simp only [hx, hy, decide_false, ↓reduceIte, Bool.false_and, Bool.false_eq_true,
          false_and, iff_false]
        have hle := (hammingCubeDist_le_card (fun _ : Fin d ↦ false) (fun _ ↦ false)).trans_eq
          (Fintype.card_fin d)
        omega
    simp_rw [hij_iff]

/-- Local $O(n d^2)$-gate circuit reducing a single weight-shell Closest-Pair bucket `(I, J)` at
threshold $K$ to `bichromaticHammingClosestPairBool (3 * d + 2) (min K d) n`. -/
lemma exists_weightShellClosestMap (d I J K n : ℕ) :
    ∃ C : BooleanCircuit.MultiCircuit (BlockVar n n d) (BlockVar n n (3 * d + 2)),
      C.size ≤ 20 * n * (d + 1) ^ 2 ∧
      ∀ z : BlockVar n n d → Bool,
        bichromaticHammingClosestPairBool (3 * d + 2) (min K d) n (C.eval z) =
          decide (∃ i : Fin n, ∃ j : Fin n,
            BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) = I ∧
            BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) = J ∧
            hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) ≤ K) := by
  obtain ⟨Cr, hCr_sz, hCr_ev⟩ := single_vec_weight_tag (d := d) I true true
  obtain ⟨Cb, hCb_sz, hCb_ev⟩ := single_vec_weight_tag (d := d) J false true
  let redAll := BooleanCircuit.MultiCircuit.finTuple fun i : Fin n ↦
    Cr.mapInput fun r : Fin d ↦ (Sum.inl (i, r) : BlockVar n n d)
  let blueAll := BooleanCircuit.MultiCircuit.finTuple fun j : Fin n ↦
    Cb.mapInput fun r : Fin d ↦ (Sum.inr (j, r) : BlockVar n n d)
  refine ⟨redAll.pair blueAll, ?_, fun z ↦ ?_⟩
  · simp only [redAll, blueAll, BooleanCircuit.MultiCircuit.size_pair,
      BooleanCircuit.MultiCircuit.size_finTuple, BooleanCircuit.MultiCircuit.size_mapInput]
    have h1 : (∑ _i : Fin n, Cr.size) ≤ n * (10 * (d + 1) ^ 2) :=
      (Finset.sum_le_sum (s := Finset.univ) fun _ _ ↦ hCr_sz).trans_eq (by simp)
    have h2 : (∑ _j : Fin n, Cb.size) ≤ n * (10 * (d + 1) ^ 2) :=
      (Finset.sum_le_sum (s := Finset.univ) fun _ _ ↦ hCb_sz).trans_eq (by simp)
    linarith only [h1, h2]
  · rw [Bool.eq_iff_iff, bichromaticHammingClosestPairBool_def,
      bichromaticClosestPairBool_eq_true_iff, decide_eq_true_eq]
    have hij_iff : ∀ (i j : Fin n),
        (hammingCubeDist
          (fun idx ↦ (redAll.pair blueAll).eval z (Sum.inl (i, idx)))
          (fun idx ↦ (redAll.pair blueAll).eval z (Sum.inr (j, idx))) ≤ min K d) ↔
        (BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) = I ∧
          BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) = J ∧
          hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) ≤ K) := by
      intro i j
      let x : Fin d → Bool := fun r ↦ z (Sum.inl (i, r))
      let y : Fin d → Bool := fun r ↦ z (Sum.inr (j, r))
      have hu : (fun idx ↦ (redAll.pair blueAll).eval z (Sum.inl (i, idx))) =
          (fun idx ↦
            let act := decide (BooleanCircuit.hammingWeight x = I)
            let tagBit := if true then !act else act
            match (tagDimEquiv d).symm idx with
            | Sum.inl r => act && x r
            | Sum.inr (Sum.inl _) => tagBit
            | Sum.inr (Sum.inr _) => false) :=
        funext fun idx ↦ by
          simp only [redAll, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
            BooleanCircuit.MultiCircuit.eval_finTuple, BooleanCircuit.MultiCircuit.eval_mapInput]
          exact hCr_ev x idx
      have hv : (fun idx ↦ (redAll.pair blueAll).eval z (Sum.inr (j, idx))) =
          (fun idx ↦
            let act := decide (BooleanCircuit.hammingWeight y = J)
            let tagBit := if true then !act else act
            match (tagDimEquiv d).symm idx with
            | Sum.inl r => act && y r
            | Sum.inr (Sum.inl _) => false
            | Sum.inr (Sum.inr _) => tagBit) :=
        funext fun idx ↦ by
          simp only [blueAll, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inr,
            BooleanCircuit.MultiCircuit.eval_finTuple, BooleanCircuit.MultiCircuit.eval_mapInput]
          exact hCb_ev y idx
      rw [hu, hv, weight_tag_hamming_eq true x y]
      have hxy_d : hammingCubeDist x y ≤ d :=
        (hammingCubeDist_le_card x y).trans_eq (Fintype.card_fin d)
      change _ ↔ BooleanCircuit.hammingWeight x = I ∧ BooleanCircuit.hammingWeight y = J ∧
        hammingCubeDist x y ≤ K
      by_cases hx : BooleanCircuit.hammingWeight x = I <;>
        by_cases hy : BooleanCircuit.hammingWeight y = J
      · simp only [hx, hy, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.true_and, true_and]
        have heq : hammingCubeDist (fun r ↦ x r) (fun r ↦ y r) = hammingCubeDist x y := rfl
        rw [heq]; omega
      · simp only [hx, hy, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, Bool.true_and, true_and, false_and, iff_false]
        omega
      · simp only [hx, hy, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
        omega
      · simp only [hx, hy, decide_false, Bool.not_false, ↓reduceIte, false_and, iff_false]
        omega
    simp_rw [hij_iff]

/-! ### Subquadratic Gate-Bound Helper and Similarity Theorems -/

private lemma five_mul_log_sq_le {U₁ c : ℝ} (hU₁ : 1 ≤ U₁) (hc : 2 ≤ c) :
    U₁ * (5 * c) * (Real.log (5 * c)) ^ 2 ≤ 80 * U₁ * c * (Real.log c) ^ 2 := by
  have hc_pos : 0 < c := by linarith
  have h5_le_c3 : (5 : ℝ) * c ≤ c ^ 4 := by
    have h8 : (5 : ℝ) ≤ c ^ 3 := by
      calc (5 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
        _ ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
    calc (5 : ℝ) * c ≤ c ^ 3 * c := mul_le_mul_of_nonneg_right h8 hc_pos.le
      _ = c ^ 4 := by ring
  have hlog5c : Real.log (5 * c) ≤ 4 * Real.log c := by
    calc Real.log (5 * c) ≤ Real.log (c ^ 4) := Real.log_le_log (by positivity) h5_le_c3
      _ = 4 * Real.log c := by rw [Real.log_pow]; norm_num
  have hsq : (Real.log (5 * c)) ^ 2 ≤ 16 * (Real.log c) ^ 2 := by
    have h0 : 0 ≤ Real.log (5 * c) := Real.log_nonneg (by linarith)
    calc (Real.log (5 * c)) ^ 2 ≤ (4 * Real.log c) ^ 2 := pow_le_pow_left₀ h0 hlog5c 2
      _ = 16 * (Real.log c) ^ 2 := by ring
  calc U₁ * (5 * c) * (Real.log (5 * c)) ^ 2
      ≤ U₁ * (5 * c) * (16 * (Real.log c) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 80 * U₁ * c * (Real.log c) ^ 2 := by ring

private lemma weight_tag_tb_nat_le {n d Mc : ℕ} (hMc1 : 1 ≤ Mc) (hd1_nat : d + 1 ≤ Mc * n) :
    2 * (21 * (Nat.log 2 ((d + 1) * (d + 1) * n + 1) + 1)) + 2 ≤
      44 * (2 * Mc + 3) * (Nat.log 2 (n + 2) + 3) := by
  let B := (d + 1) * (d + 1)
  let t_b := 21 * (Nat.log 2 (B * n + 1) + 1)
  let ℓ := Nat.log 2 (n + 2) + 1
  have hBn_lt : B * n + 1 < 2 ^ (2 * Mc + 3 * ℓ) := by
    have hB_nat : B ≤ (Mc * n) ^ 2 := by
      dsimp only [B]; exact (Nat.mul_le_mul hd1_nat hd1_nat).trans_eq (sq _).symm
    have h1 : B * n + 1 ≤ Mc ^ 2 * (n + 2) ^ 3 := by
      calc B * n + 1
          ≤ (Mc * n) ^ 2 * n + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right n hB_nat) 1
        _ = Mc ^ 2 * n ^ 3 + 1 := by ring
        _ ≤ Mc ^ 2 * (n + 2) ^ 3 := by
            have hMc_sq : 1 ≤ Mc ^ 2 := one_le_pow₀ hMc1
            have hn3 : n ^ 3 + 1 ≤ (n + 2) ^ 3 := by
              have hexp : (n + 2) ^ 3 = n ^ 3 + 6 * n ^ 2 + 12 * n + 8 := by ring
              omega
            calc Mc ^ 2 * n ^ 3 + 1 ≤ Mc ^ 2 * n ^ 3 + Mc ^ 2 := Nat.add_le_add_left hMc_sq _
              _ = Mc ^ 2 * (n ^ 3 + 1) := by ring
              _ ≤ Mc ^ 2 * (n + 2) ^ 3 := Nat.mul_le_mul_left _ hn3
    have hMc2 : Mc < 2 ^ Mc := Nat.lt_two_pow_self
    have hn2_ℓ : n + 2 < 2 ^ ℓ := Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
    calc B * n + 1 ≤ Mc ^ 2 * (n + 2) ^ 3 := h1
      _ < (2 ^ Mc) ^ 2 * (2 ^ ℓ) ^ 3 := by
          refine Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hMc2.le 2)
            (Nat.pow_lt_pow_left hn2_ℓ (by norm_num)) (by positivity)
      _ = 2 ^ (2 * Mc + 3 * ℓ) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have hlog_lt : Nat.log 2 (B * n + 1) < 2 * Mc + 3 * ℓ :=
    Nat.log_lt_of_lt_pow (by omega) hBn_lt
  have hl : Nat.log 2 (B * n + 1) + 1 ≤ 2 * Mc + 3 * (Nat.log 2 (n + 2) + 1) := by
    dsimp only [ℓ] at hlog_lt; omega
  have hprod : 2 * Mc + 3 * (Nat.log 2 (n + 2) + 1) ≤
      (2 * Mc + 3) * (Nat.log 2 (n + 2) + 3) := by
    have hexp : (2 * Mc + 3) * (Nat.log 2 (n + 2) + 3) =
        2 * Mc * Nat.log 2 (n + 2) + 6 * Mc + 3 * Nat.log 2 (n + 2) + 9 := by ring
    omega
  have ht_eq : 2 * t_b + 2 = 42 * (Nat.log 2 (B * n + 1) + 1) + 2 := by
    dsimp only [t_b]; ring
  have h1_pos : 1 ≤ (2 * Mc + 3) * (Nat.log 2 (n + 2) + 3) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  calc 2 * t_b + 2 = 42 * (Nat.log 2 (B * n + 1) + 1) + 2 := ht_eq
    _ ≤ 42 * ((2 * Mc + 3) * (Nat.log 2 (n + 2) + 3)) +
        2 * ((2 * Mc + 3) * (Nat.log 2 (n + 2) + 3)) :=
      Nat.add_le_add (Nat.mul_le_mul_left 42 (hl.trans hprod)) (Nat.mul_le_mul_left 2 h1_pos)
    _ = 44 * (2 * Mc + 3) * (Nat.log 2 (n + 2) + 3) := by ring

private lemma bucket_pure_gate_bound (N_base : ℕ) {U₁ c : ℝ} (hU₁ : 1 ≤ U₁) (hc : 2 ≤ c) :
    let η := 1 / (160 * U₁ * c * (Real.log c) ^ 2)
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ ⦃n d : ℕ⦄, N₀ ≤ n → (d : ℝ) ≤ c * Real.log (n : ℝ) →
      N_base ≤ n ∧
      ((3 * d + 2 : ℕ) : ℝ) ≤ (5 * c) * Real.log (n : ℝ) ∧
      let B := (d + 1) * (d + 1)
      let t_b := 21 * (Nat.log 2 (B * n + 1) + 1)
      let G₀ := ⌊(n : ℝ) ^ (2 - 1 / (U₁ * (5 * c) * (Real.log (5 * c)) ^ 2))⌋₊
      let G_b := 20 * n * (d + 1) ^ 2 + G₀
      B * ((2 * t_b + 1) * G_b + 2 * (2 * t_b + 2) ^ 2) + B ≤
        ⌊(n : ℝ) ^ (2 - η)⌋₊ := by
  intro η
  let c_tag := 5 * c
  let Mc : ℕ := ⌈c⌉₊ + 1
  let T_c : ℝ := 44 * (2 * (Mc : ℝ) + 3)
  let K_c : ℝ := c_tag ^ 2 * (T_c * (20 * c_tag ^ 2 + 1) + 2 * T_c ^ 2 + 1)
  have hlc : 1 < 2 * Real.log c :=
    lt_of_lt_of_le two_log_two_gt_one
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hc) (by norm_num))
  have hden_ge : 40 ≤ 160 * U₁ * c * (Real.log c) ^ 2 := by
    have : 1 < 4 * (Real.log c) ^ 2 := by nlinarith
    have hUc : 2 ≤ U₁ * c := by nlinarith
    nlinarith
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hKc1 : 1 ≤ K_c := by
    have hct : 10 ≤ c_tag := by dsimp only [c_tag]; linarith
    have hct2 : 1 ≤ c_tag ^ 2 := one_le_pow₀ (by linarith only [hct])
    have hinner : 1 ≤ T_c * (20 * c_tag ^ 2 + 1) + 2 * T_c ^ 2 + 1 := by
      have hp1 : 0 ≤ T_c * (20 * c_tag ^ 2 + 1) := by positivity
      have hp2 : 0 ≤ 2 * T_c ^ 2 := by positivity
      linarith only [hp1, hp2]
    dsimp only [K_c]
    exact one_le_mul_of_one_le_of_one_le hct2 hinner
  obtain ⟨N_abs, hN16, habs⟩ := exists_nat_threshold_absorb_polylog 5 hKc1 hη0 hη1
  refine ⟨max N_base N_abs, hN16.trans (le_max_right _ _), fun {n d} hn₀ hd ↦ ?_⟩
  have hn_base : N_base ≤ n := (le_max_left _ _).trans hn₀
  have hn : N_abs ≤ n := (le_max_right _ _).trans hn₀
  have hn16 : 16 ≤ n := hN16.trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlogn_gt2 : 2 < Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by norm_num) (by exact_mod_cast hn16 : (16 : ℝ) ≤ (n : ℝ))
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow] at h1
    norm_num at h1
    nlinarith [two_log_two_gt_one]
  have hd_tag : ((3 * d + 2 : ℕ) : ℝ) ≤ c_tag * Real.log (n : ℝ) := by
    push_cast
    dsimp only [c_tag]
    have hc_log : 4 < c * Real.log (n : ℝ) := by nlinarith only [hc, hlogn_gt2]
    linarith only [hd, hc_log]
  refine ⟨hn_base, hd_tag, ?_⟩
  intro B t_b G₀ G_b
  refine le_trans ?_ (habs hn)
  apply Nat.cast_le (α := ℝ).mp
  refine le_trans ?_ (Nat.le_ceil _)
  let L_n : ℝ := (Nat.log 2 (n + 2) + 3 : ℝ)
  have hLn1 : 1 ≤ L_n := by
    dsimp only [L_n]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
  have hlogn_le := log_nat_le_log2_add_three hn1
  have hd1_r : (d + 1 : ℝ) ≤ c_tag * L_n := by
    have h0 : (d : ℝ) + 1 ≤ c_tag * Real.log (n : ℝ) := by dsimp only [c_tag]; nlinarith
    exact h0.trans (mul_le_mul_of_nonneg_left hlogn_le (by positivity))
  have hB_r : (B : ℝ) ≤ c_tag ^ 2 * L_n ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hd1_r 2
    dsimp only [B]; push_cast; linarith
  have hd1_nat : d + 1 ≤ Mc * n := by
    have hln_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos hn_pos; linarith
    have hdr : (d : ℝ) ≤ (⌈c⌉₊ : ℝ) * (n : ℝ) :=
      hd.trans ((mul_le_mul_of_nonneg_left hln_n (by positivity)).trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)))
    have hdn : d ≤ ⌈c⌉₊ * n := Nat.cast_le (α := ℝ).mp (by push_cast; exact hdr)
    dsimp only [Mc]; nlinarith
  have htb_r : (2 * t_b + 2 : ℝ) ≤ T_c * L_n := by
    have htb_nat := weight_tag_tb_nat_le (by dsimp only [Mc]; omega) hd1_nat
    have htb_cast : ((2 * t_b + 2 : ℕ) : ℝ) ≤
        ((44 * (2 * Mc + 3) * (Nat.log 2 (n + 2) + 3) : ℕ) : ℝ) := by exact_mod_cast htb_nat
    dsimp only [T_c, L_n]
    push_cast at htb_cast
    linarith only [htb_cast]
  have hG0_r : (G₀ : ℝ) ≤ (n : ℝ) ^ (2 - 2 * η) := by
    have h5 := five_mul_log_sq_le hU₁ hc
    have hexp_le : 2 - 1 / (U₁ * c_tag * (Real.log c_tag) ^ 2) ≤ 2 - 2 * η := by
      have hlog_ct_pos : 0 < Real.log c_tag :=
        Real.log_pos (by dsimp only [c_tag]; linarith only [hc])
      have hden_ct_pos : 0 < U₁ * c_tag * (Real.log c_tag) ^ 2 := by
        have : 0 < c_tag := by dsimp only [c_tag]; positivity
        positivity
      have hdiv : 2 * η ≤ 1 / (U₁ * c_tag * (Real.log c_tag) ^ 2) := by
        rw [show 2 * η = 1 / (80 * U₁ * c * (Real.log c) ^ 2) by dsimp only [η]; ring]
        exact one_div_le_one_div_of_le hden_ct_pos h5
      linarith only [hdiv]
    exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hn1_r hexp_le)
  have hn_rpow : (n : ℝ) ≤ (n : ℝ) ^ (2 - 2 * η) := by
    have h2η : 2 * η ≤ 1 := by dsimp only [η]; rw [mul_one_div, div_le_one (by linarith)]; linarith
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith)
  have hGb_r : (G_b : ℝ) ≤ (20 * c_tag ^ 2 + 1) * L_n ^ 2 * (n : ℝ) ^ (2 - 2 * η) := by
    have hd_sq : (d + 1 : ℝ) ^ 2 ≤ c_tag ^ 2 * L_n ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hd1_r 2; linarith
    have hterm1 : 20 * (n : ℝ) * (d + 1 : ℝ) ^ 2 ≤
        20 * c_tag ^ 2 * L_n ^ 2 * (n : ℝ) ^ (2 - 2 * η) := by
      calc 20 * (n : ℝ) * (d + 1 : ℝ) ^ 2
          ≤ 20 * (n : ℝ) ^ (2 - 2 * η) * (c_tag ^ 2 * L_n ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hn_rpow (by norm_num)) hd_sq
              (by positivity) (by positivity)
        _ = 20 * c_tag ^ 2 * L_n ^ 2 * (n : ℝ) ^ (2 - 2 * η) := by ring
    have hLn2_ge1 : 1 ≤ L_n ^ 2 := one_le_pow₀ hLn1
    have hterm2 : (G₀ : ℝ) ≤ L_n ^ 2 * (n : ℝ) ^ (2 - 2 * η) :=
      hG0_r.trans (le_mul_of_one_le_left (by positivity) hLn2_ge1)
    dsimp only [G_b]; push_cast; linarith
  have hLn_pows : L_n ^ 2 ≤ L_n ^ 5 ∧ L_n ^ 4 ≤ L_n ^ 5 :=
    ⟨pow_le_pow_right₀ hLn1 (by norm_num), pow_le_pow_right₀ hLn1 (by norm_num)⟩
  have hnr_ge1 : 1 ≤ (n : ℝ) ^ (2 - 2 * η) := hn1_r.trans hn_rpow
  have hpart1 : (B : ℝ) * (2 * (t_b : ℝ) + 1) * (G_b : ℝ) ≤
      c_tag ^ 2 * T_c * (20 * c_tag ^ 2 + 1) * L_n ^ 5 * (n : ℝ) ^ (2 - 2 * η) := by
    have htb1 : 2 * (t_b : ℝ) + 1 ≤ T_c * L_n := by linarith
    calc (B : ℝ) * (2 * (t_b : ℝ) + 1) * (G_b : ℝ)
        ≤ (c_tag ^ 2 * L_n ^ 2) * (T_c * L_n) *
            ((20 * c_tag ^ 2 + 1) * L_n ^ 2 * (n : ℝ) ^ (2 - 2 * η)) :=
          mul_le_mul (mul_le_mul hB_r htb1 (by positivity) (by positivity)) hGb_r
            (by positivity) (by positivity)
      _ = c_tag ^ 2 * T_c * (20 * c_tag ^ 2 + 1) * L_n ^ 5 * (n : ℝ) ^ (2 - 2 * η) := by ring
  have hpart2 : (B : ℝ) * (2 * (2 * (t_b : ℝ) + 2) ^ 2) ≤
      2 * c_tag ^ 2 * T_c ^ 2 * L_n ^ 5 * (n : ℝ) ^ (2 - 2 * η) := by
    have hsq := pow_le_pow_left₀ (by positivity) htb_r 2
    calc (B : ℝ) * (2 * (2 * (t_b : ℝ) + 2) ^ 2)
        ≤ (c_tag ^ 2 * L_n ^ 2) * (2 * (T_c * L_n) ^ 2) :=
          mul_le_mul hB_r (mul_le_mul_of_nonneg_left hsq (by norm_num))
            (by positivity) (by positivity)
      _ = 2 * c_tag ^ 2 * T_c ^ 2 * L_n ^ 4 := by ring
      _ ≤ 2 * c_tag ^ 2 * T_c ^ 2 * L_n ^ 5 :=
          mul_le_mul_of_nonneg_left hLn_pows.2 (by positivity)
      _ ≤ 2 * c_tag ^ 2 * T_c ^ 2 * L_n ^ 5 * (n : ℝ) ^ (2 - 2 * η) :=
          le_mul_of_one_le_right (by positivity) hnr_ge1
  have hpart3 : (B : ℝ) ≤ c_tag ^ 2 * L_n ^ 5 * (n : ℝ) ^ (2 - 2 * η) := by
    calc (B : ℝ) ≤ c_tag ^ 2 * L_n ^ 2 := hB_r
      _ ≤ c_tag ^ 2 * L_n ^ 5 := mul_le_mul_of_nonneg_left hLn_pows.1 (by positivity)
      _ ≤ c_tag ^ 2 * L_n ^ 5 * (n : ℝ) ^ (2 - 2 * η) :=
          le_mul_of_one_le_right (by positivity) hnr_ge1
  push_cast
  dsimp only [K_c]
  linarith

/-- Boolean decision function for Bichromatic Minimum Inner Product: returns `true` iff there exist
$i, j \in \mathrm{Fin}\ n$ with $\langle u_i, v_j \rangle \le k$. -/
def bichromaticMinInnerProdBool (d k n : ℕ) (z : BlockVar n n d → Bool) : Bool :=
  decide (∃ i : Fin n, ∃ j : Fin n,
    boolInnerProd (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) ≤ k)

/-- Boolean decision function for Bichromatic Orthogonal Vectors ($k = 0$ specialization of
`bichromaticMinInnerProdBool`). -/
def bichromaticOrthogonalVectorsBool (d n : ℕ) (z : BlockVar n n d → Bool) : Bool :=
  bichromaticMinInnerProdBool d 0 n z

/-- `bichromaticOrthogonalVectorsBool` equals `bichromaticMinInnerProdBool` at threshold $k = 0$. -/
lemma bichromaticOrthogonalVectorsBool_eq (d n : ℕ) (z : BlockVar n n d → Bool) :
    bichromaticOrthogonalVectorsBool d n z = bichromaticMinInnerProdBool d 0 n z := rfl

/-- Boolean decision function for Bichromatic Maximum Inner Product: returns `true` iff there exist
$i, j \in \mathrm{Fin}\ n$ with $k \le \langle u_i, v_j \rangle$. -/
def bichromaticMaxInnerProdBool (d k n : ℕ) (z : BlockVar n n d → Bool) : Bool :=
  decide (∃ i : Fin n, ∃ j : Fin n,
    k ≤ boolInnerProd (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))))

/-- Pure-exponent subquadratic randomized De Morgan circuit upper bound for Bichromatic Minimum
Inner Product (and Orthogonal Vectors at $k = 0$) in logarithmic dimension $d \le c \log n$. -/
theorem exists_pure_subquadratic_bichromaticMinInnerProd :
    ∃ U₂ : ℝ, 1 ≤ U₂ ∧
      ∀ c : ℝ, 2 ≤ c → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ (n d k : ℕ), N₀ ≤ n → (d : ℝ) ≤ c * Real.log (n : ℝ) →
          HasRandCircuitSize (bichromaticMinInnerProdBool d k n)
            ⌊(n : ℝ) ^ (2 - 1 / (U₂ * c * (Real.log c) ^ 2))⌋₊
            (1 / (n : ℝ)) := by
  obtain ⟨U₁, hU₁, hfur⟩ := exists_pure_subquadratic_bichromaticHammingFurthestPair
  refine ⟨160 * U₁, by linarith, fun c hc ↦ ?_⟩
  obtain ⟨N_base, _, hbase⟩ := hfur (5 * c) (by linarith)
  obtain ⟨N₀, hN16, habs⟩ := bucket_pure_gate_bound N_base hU₁ hc
  refine ⟨N₀, by omega, fun n d k hn hd ↦ ?_⟩
  rcases habs hn hd with ⟨hn_base, hd_tag, hgate_le⟩
  let eqIJ : Fin (d + 1) × Fin (d + 1) ≃ Fin ((d + 1) * (d + 1)) := finProdFinEquiv
  let G_fur := ⌊(n : ℝ) ^ (2 - 1 / (U₁ * (5 * c) * (Real.log (5 * c)) ^ 2))⌋₊
  let F_b : Fin ((d + 1) * (d + 1)) → (BlockVar n n d → Bool) → Bool := fun b z ↦
    let I := (eqIJ.symm b).1.val
    let J := (eqIJ.symm b).2.val
    decide (∃ i : Fin n, ∃ j : Fin n,
      BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) = I ∧
      BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) = J ∧
      I + J - 2 * k ≤ hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))))
  have heach : ∀ b : Fin ((d + 1) * (d + 1)),
      HasRandCircuitSize (F_b b) (20 * n * (d + 1) ^ 2 + G_fur) (1 / (n : ℝ)) := by
    intro b
    let I := (eqIJ.symm b).1.val
    let J := (eqIJ.symm b).2.val
    obtain ⟨C_tag, hC_sz, hC_ev⟩ := exists_weightShellFurthestMap d I J (I + J - 2 * k) n
    have hsub := hbase n (3 * d + 2) ((I + J - 2 * k) + 2 * d + 2) hn_base hd_tag
    have hcomp := hsub.comp_det_left C_tag
    have hfn : (fun z (_ : Unit) ↦ bichromaticHammingFurthestPairBool (3 * d + 2)
        ((I + J - 2 * k) + 2 * d + 2) n (C_tag.eval z)) =
        (fun z (_ : Unit) ↦ F_b b z) := by
      ext z _; exact hC_ev z
    rw [hfn] at hcomp
    exact hcomp.mono (Nat.add_le_add_right hC_sz G_fur) le_rfl
  have hor := hasRandCircuitSize_or_of_family
    (Nat.succ_le_of_lt (by positivity : 0 < (d + 1) * (d + 1))) (by omega : 3 ≤ n) F_b heach
  have heq_fn : (fun z ↦ decide (∃ b : Fin ((d + 1) * (d + 1)), F_b b z = true)) =
      bichromaticMinInnerProdBool d k n := by
    ext z
    rw [Bool.eq_iff_iff, bichromaticMinInnerProdBool, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨b, hb⟩
      simp only [F_b, decide_eq_true_eq] at hb
      rcases hb with ⟨i, j, hwi, hwj, hdist⟩
      have hid := hammingCubeDist_add_two_mul_boolInnerProd
        (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))
      exact ⟨i, j, by omega⟩
    · rintro ⟨i, j, hij⟩
      have hu : BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) < d + 1 :=
        Nat.lt_succ_of_le ((BooleanCircuit.hammingWeight_le_card _).trans_eq (Fintype.card_fin d))
      have hv : BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) < d + 1 :=
        Nat.lt_succ_of_le ((BooleanCircuit.hammingWeight_le_card _).trans_eq (Fintype.card_fin d))
      refine ⟨eqIJ (⟨BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))), hu⟩,
        ⟨BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))), hv⟩), ?_⟩
      simp only [F_b, eqIJ.symm_apply_apply, decide_eq_true_eq]
      have hid := hammingCubeDist_add_two_mul_boolInnerProd
        (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))
      exact ⟨i, j, rfl, rfl, by omega⟩
  rw [heq_fn] at hor
  have hrew : 1 / (160 * U₁ * c * (Real.log c) ^ 2) =
      1 / ((160 * U₁) * c * (Real.log c) ^ 2) := by ring
  rw [← hrew]
  exact hor.mono hgate_le le_rfl

/-- Pure-exponent subquadratic randomized De Morgan circuit upper bound for Bichromatic Maximum
Inner Product in logarithmic dimension $d \le c \log n$. -/
theorem exists_pure_subquadratic_bichromaticMaxInnerProd :
    ∃ U₂ : ℝ, 1 ≤ U₂ ∧
      ∀ c : ℝ, 2 ≤ c → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ (n d k : ℕ), N₀ ≤ n → (d : ℝ) ≤ c * Real.log (n : ℝ) →
          HasRandCircuitSize (bichromaticMaxInnerProdBool d k n)
            ⌊(n : ℝ) ^ (2 - 1 / (U₂ * c * (Real.log c) ^ 2))⌋₊
            (1 / (n : ℝ)) := by
  obtain ⟨U₁, hU₁, hcl⟩ := exists_pure_subquadratic_bichromaticHammingClosestPair
  refine ⟨160 * U₁, by linarith, fun c hc ↦ ?_⟩
  obtain ⟨N_base, _, hbase⟩ := hcl (5 * c) (by linarith)
  obtain ⟨N₀, hN16, habs⟩ := bucket_pure_gate_bound N_base hU₁ hc
  refine ⟨N₀, by omega, fun n d k hn hd ↦ ?_⟩
  rcases habs hn hd with ⟨hn_base, hd_tag, hgate_le⟩
  let B := (d + 1) * (d + 1)
  let eqIJ : Fin (d + 1) × Fin (d + 1) ≃ Fin B := finProdFinEquiv
  let G₀ := ⌊(n : ℝ) ^ (2 - 1 / (U₁ * (5 * c) * (Real.log (5 * c)) ^ 2))⌋₊
  let F_b (b : Fin B) (z : BlockVar n n d → Bool) : Bool :=
    let I := (eqIJ.symm b).1.val
    let J := (eqIJ.symm b).2.val
    if 2 * k ≤ I + J then
      decide (∃ i : Fin n, ∃ j : Fin n,
        BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) = I ∧
        BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) = J ∧
        hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) ≤
          I + J - 2 * k)
    else false
  have heach : ∀ b : Fin B, HasRandCircuitSize (F_b b) (20 * n * (d + 1) ^ 2 + G₀)
      (1 / (n : ℝ)) := by
    intro b
    let I := (eqIJ.symm b).1.val
    let J := (eqIJ.symm b).2.val
    dsimp only [F_b]
    split_ifs with h2k
    · obtain ⟨C_tag, hC_sz, hC_ev⟩ := exists_weightShellClosestMap d I J (I + J - 2 * k) n
      have hsub := hbase n (3 * d + 2) (min (I + J - 2 * k) d) hn_base hd_tag
      have hcomp := hsub.comp_det_left C_tag
      have hfn : (fun z (_ : Unit) ↦ bichromaticHammingClosestPairBool (3 * d + 2)
          (min (I + J - 2 * k) d) n (C_tag.eval z)) =
          (fun z (_ : Unit) ↦ decide (∃ i : Fin n, ∃ j : Fin n,
            BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) = I ∧
            BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) = J ∧
            hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) ≤
              I + J - 2 * k)) := by
        ext z _; exact hC_ev z
      rw [hfn] at hcomp
      exact hcomp.mono (Nat.add_le_add_right hC_sz G₀) le_rfl
    · refine (HasRandMultiCircuitSize.of_det ⟨BooleanCircuit.MultiCircuit.constBool fun _ ↦ false,
        by simp, fun _ ↦ by ext ⟨⟩; simp⟩).mono (Nat.zero_le _) (by positivity)
  have hor := hasRandCircuitSize_or_of_family (Nat.succ_le_of_lt (by dsimp only [B]; positivity))
    (by omega : 3 ≤ n) F_b heach
  have heq_fn : (fun z ↦ decide (∃ b : Fin B, F_b b z = true)) =
      bichromaticMaxInnerProdBool d k n := by
    ext z
    rw [Bool.eq_iff_iff, bichromaticMaxInnerProdBool, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨b, hb⟩
      dsimp only [F_b] at hb
      split_ifs at hb with h2k
      · rw [decide_eq_true_eq] at hb
        rcases hb with ⟨i, j, hwi, hwj, hdist⟩
        have hid := hammingCubeDist_add_two_mul_boolInnerProd
          (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))
        exact ⟨i, j, by omega⟩
    · rintro ⟨i, j, hij⟩
      have hu : BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) < d + 1 :=
        Nat.lt_succ_of_le ((BooleanCircuit.hammingWeight_le_card _).trans_eq (Fintype.card_fin d))
      have hv : BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) < d + 1 :=
        Nat.lt_succ_of_le ((BooleanCircuit.hammingWeight_le_card _).trans_eq (Fintype.card_fin d))
      have hid := hammingCubeDist_add_two_mul_boolInnerProd
        (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))
      refine ⟨eqIJ (⟨BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))), hu⟩,
        ⟨BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))), hv⟩), ?_⟩
      have h2k_ok : 2 * k ≤
          BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) +
          BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) := by omega
      simp only [F_b, eqIJ.symm_apply_apply, h2k_ok, ↓reduceIte, decide_eq_true_eq]
      exact ⟨i, j, rfl, rfl, by omega⟩
  rw [heq_fn] at hor
  have hrew : 1 / (160 * U₁ * c * (Real.log c) ^ 2) =
      1 / ((160 * U₁) * c * (Real.log c) ^ 2) := by ring
  rw [← hrew]
  exact hor.mono hgate_le le_rfl

/-! ### Jaccard Similarity Identity and Subquadratic Bichromatic Maximum Jaccard Circuit -/

/-- Support `Finset` $\{r \in \iota \mid u_r = \mathrm{true}\}$ of a Boolean vector $u$. -/
def supportFinset {ι : Type*} [Fintype ι] (u : ι → Bool) : Finset ι :=
  Finset.univ.filter fun r ↦ u r = true

/-- The cardinality of `supportFinset u` equals `BooleanCircuit.hammingWeight u`. -/
@[simp] lemma card_supportFinset {ι : Type*} [Fintype ι] (u : ι → Bool) :
    (supportFinset u).card = BooleanCircuit.hammingWeight u := rfl

/-- The cardinality of `supportFinset u ∩ supportFinset v` equals `boolInnerProd u v`. -/
lemma card_inter_supportFinset {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → Bool) :
    (supportFinset u ∩ supportFinset v).card = boolInnerProd u v := by
  rw [supportFinset, supportFinset, boolInnerProd]
  congr 1
  ext r
  simp [Finset.mem_inter, Finset.mem_filter]

/-- Jaccard similarity $|R \cap B| / |R \cup B|$ of two finite sets $R, B \subseteq \iota$. -/
noncomputable def jaccardSim {ι : Type*} [DecidableEq ι] (R B : Finset ι) : ℝ :=
  ((R ∩ B).card : ℝ) / ((R ∪ B).card : ℝ)

/-- Inclusion-exclusion formula for Jaccard similarity on pairs with nonempty union:
$|R \cup B| > 0$ and $\mathrm{jaccardSim}(R, B) = |R \cap B| / (|R| + |B| - |R \cap B|)$. -/
theorem jaccardSim_eq_of_card {ι : Type*} [DecidableEq ι] {R B : Finset ι}
    (hne : (R ∪ B).Nonempty) :
    (0 : ℝ) < (R.card : ℝ) + (B.card : ℝ) - ((R ∩ B).card : ℝ) ∧
      jaccardSim R B = ((R ∩ B).card : ℝ) / ((R.card : ℝ) + (B.card : ℝ) - ((R ∩ B).card : ℝ)) := by
  have hsum : ((R ∪ B).card : ℝ) + ((R ∩ B).card : ℝ) = (R.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter R B
  have hpos : (0 : ℝ) < ((R ∪ B).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hden : ((R ∪ B).card : ℝ) = (R.card : ℝ) + (B.card : ℝ) - ((R ∩ B).card : ℝ) := by linarith
  exact ⟨by linarith, by rw [jaccardSim, hden]⟩

/-- On fixed-cardinality shells $|R| = I$, $|B| = J$ with $I + J \ge 1$ and threshold $\tau \ge 0$,
$\tau \le \mathrm{jaccardSim}(R, B)$ holds iff $\lceil \tau (I + J) / (1 + \tau) \rceil_+ \le
|R \cap B|$. -/
theorem jaccardSim_le_jaccardSim_iff {ι : Type*} [DecidableEq ι] {R B : Finset ι} {I J : ℕ}
    {τ : ℝ} (hIJ : 1 ≤ I + J) (hR : R.card = I) (hB : B.card = J) (hτ : 0 ≤ τ) :
    τ ≤ jaccardSim R B ↔ ⌈τ * ((I : ℝ) + (J : ℝ)) / (1 + τ)⌉₊ ≤ (R ∩ B).card := by
  have hne : (R ∪ B).Nonempty := by
    by_cases hI1 : 1 ≤ I
    · exact (Finset.card_pos.mp (by omega : 0 < R.card)).mono Finset.subset_union_left
    · exact (Finset.card_pos.mp (by omega : 0 < B.card)).mono Finset.subset_union_right
  rcases jaccardSim_eq_of_card hne with ⟨hden_pos, hjac⟩
  rw [hR, hB] at hden_pos
  rw [hjac, hR, hB]
  rw [le_div_iff₀ hden_pos, Nat.ceil_le, div_le_iff₀ (by linarith : 0 < 1 + τ)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Boolean decision function for Bichromatic Maximum Jaccard Similarity over pairs with nonempty
union ($R_i \cup B_j \ne \emptyset$): returns `true` iff there exist $i, j \in \mathrm{Fin}\ n$ with
$R_i \cup B_j \ne \emptyset$ and $\tau \le \mathrm{jaccardSim}(R_i, B_j)$. -/
noncomputable def bichromaticMaxJaccardBool (d : ℕ) (τ : ℝ) (n : ℕ)
    (z : BlockVar n n d → Bool) : Bool :=
  decide (∃ i : Fin n, ∃ j : Fin n,
    (supportFinset (fun r ↦ z (Sum.inl (i, r))) ∪
      supportFinset (fun r ↦ z (Sum.inr (j, r)))).Nonempty ∧
    τ ≤ jaccardSim (supportFinset (fun r ↦ z (Sum.inl (i, r))))
      (supportFinset (fun r ↦ z (Sum.inr (j, r)))))

/-- Pure-exponent subquadratic randomized De Morgan circuit upper bound for Bichromatic Maximum
Jaccard Similarity in logarithmic universe size $d \le c \log n$. -/
theorem exists_pure_subquadratic_bichromaticMaxJaccard :
    ∃ U₂ : ℝ, 1 ≤ U₂ ∧
      ∀ c : ℝ, 2 ≤ c → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ (n d : ℕ) (τ : ℝ), N₀ ≤ n → (d : ℝ) ≤ c * Real.log (n : ℝ) → 0 ≤ τ →
          HasRandCircuitSize (bichromaticMaxJaccardBool d τ n)
            ⌊(n : ℝ) ^ (2 - 1 / (U₂ * c * (Real.log c) ^ 2))⌋₊
            (1 / (n : ℝ)) := by
  obtain ⟨U₁, hU₁, hcl⟩ := exists_pure_subquadratic_bichromaticHammingClosestPair
  refine ⟨160 * U₁, by linarith, fun c hc ↦ ?_⟩
  obtain ⟨N_base, _, hbase⟩ := hcl (5 * c) (by linarith)
  obtain ⟨N₀, hN16, habs⟩ := bucket_pure_gate_bound N_base hU₁ hc
  refine ⟨N₀, by omega, fun n d τ hn hd hτ ↦ ?_⟩
  rcases habs hn hd with ⟨hn_base, hd_tag, hgate_le⟩
  let eqIJ : Fin (d + 1) × Fin (d + 1) ≃ Fin ((d + 1) * (d + 1)) := finProdFinEquiv
  let kOf (I J : ℕ) : ℕ := ⌈τ * ((I : ℝ) + (J : ℝ)) / (1 + τ)⌉₊
  let F_jac (b : Fin ((d + 1) * (d + 1))) (z : BlockVar n n d → Bool) : Bool :=
    let I := (eqIJ.symm b).1.val
    let J := (eqIJ.symm b).2.val
    if 1 ≤ I + J ∧ 2 * kOf I J ≤ I + J then
      decide (∃ i : Fin n, ∃ j : Fin n,
        BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) = I ∧
        BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) = J ∧
        hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) ≤
          I + J - 2 * kOf I J)
    else false
  have heach : ∀ b : Fin ((d + 1) * (d + 1)), HasRandCircuitSize (F_jac b)
      (20 * n * (d + 1) ^ 2 + ⌊(n : ℝ) ^ (2 - 1 / (U₁ * (5 * c) * (Real.log (5 * c)) ^ 2))⌋₊)
      (1 / (n : ℝ)) := by
    intro b
    let I := (eqIJ.symm b).1.val
    let J := (eqIJ.symm b).2.val
    dsimp only [F_jac]
    split_ifs with hcond
    · obtain ⟨C_tag, hC_sz, hC_ev⟩ := exists_weightShellClosestMap d I J (I + J - 2 * kOf I J) n
      have hsub := hbase n (3 * d + 2) (min (I + J - 2 * kOf I J) d) hn_base hd_tag
      have hcomp := hsub.comp_det_left C_tag
      have hfn : (fun z (_ : Unit) ↦ bichromaticHammingClosestPairBool (3 * d + 2)
          (min (I + J - 2 * kOf I J) d) n (C_tag.eval z)) =
          (fun z (_ : Unit) ↦ decide (∃ i : Fin n, ∃ j : Fin n,
            BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) = I ∧
            BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) = J ∧
            hammingCubeDist (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) ≤
              I + J - 2 * kOf I J)) := by
        ext z _; exact hC_ev z
      rw [hfn] at hcomp
      exact hcomp.mono (Nat.add_le_add_right hC_sz _) le_rfl
    · refine (HasRandMultiCircuitSize.of_det ⟨BooleanCircuit.MultiCircuit.constBool fun _ ↦ false,
        by simp, fun _ ↦ by ext ⟨⟩; simp⟩).mono (Nat.zero_le _) (by positivity)
  have hor := hasRandCircuitSize_or_of_family
    (Nat.succ_le_of_lt (by positivity : 0 < (d + 1) * (d + 1))) (by omega : 3 ≤ n) F_jac heach
  have heq_fn : (fun z ↦ decide (∃ b : Fin ((d + 1) * (d + 1)), F_jac b z = true)) =
      bichromaticMaxJaccardBool d τ n := by
    classical
    ext z
    rw [Bool.eq_iff_iff, bichromaticMaxJaccardBool, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨b, hb⟩
      dsimp only [F_jac] at hb
      split_ifs at hb with hcond
      · rw [decide_eq_true_eq] at hb
        rcases hb with ⟨i, j, hwi, hwj, hdist⟩
        have hid := hammingCubeDist_add_two_mul_boolInnerProd
          (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))
        have hne_uv : (supportFinset (fun r ↦ z (Sum.inl (i, r))) ∪
            supportFinset (fun r ↦ z (Sum.inr (j, r)))).Nonempty := by
          by_cases hI1 : 1 ≤ (eqIJ.symm b).1.val
          · exact (Finset.card_pos.mp (by rw [card_supportFinset]; omega)).mono
              Finset.subset_union_left
          · exact (Finset.card_pos.mp (by
              rw [card_supportFinset, hwj]
              exact Nat.pos_of_ne_zero fun h0 ↦ absurd hcond.1 (by omega))).mono
              Finset.subset_union_right
        refine ⟨i, j, hne_uv, ?_⟩
        rw [jaccardSim_le_jaccardSim_iff hcond.1 (by rw [card_supportFinset]; exact hwi)
          (by rw [card_supportFinset]; exact hwj) hτ, card_inter_supportFinset]
        change kOf (eqIJ.symm b).1.val (eqIJ.symm b).2.val ≤
          boolInnerProd (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))
        refine Nat.le_of_mul_le_mul_left ?_ two_pos
        linarith [hid, hwi, hwj, hdist, Nat.sub_add_cancel hcond.2]
    · rintro ⟨i, j, hne_uv, hjac⟩
      have hu : BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) < d + 1 :=
        Nat.lt_succ_of_le ((BooleanCircuit.hammingWeight_le_card _).trans_eq (Fintype.card_fin d))
      have hv : BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) < d + 1 :=
        Nat.lt_succ_of_le ((BooleanCircuit.hammingWeight_le_card _).trans_eq (Fintype.card_fin d))
      have hIJ_pos : 1 ≤
          BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) +
          BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) := by
        have hcup := Finset.card_union_le
          (supportFinset (fun r ↦ z (Sum.inl (i, r))))
          (supportFinset (fun r ↦ z (Sum.inr (j, r))))
        have hpos := Finset.card_pos.mpr hne_uv
        rw [card_supportFinset, card_supportFinset] at hcup
        omega
      have hk_le :
          kOf (BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))))
              (BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r)))) ≤
          boolInnerProd (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) := by
        have hiff := jaccardSim_le_jaccardSim_iff hIJ_pos
          (card_supportFinset (fun r ↦ z (Sum.inl (i, r))))
          (card_supportFinset (fun r ↦ z (Sum.inr (j, r)))) hτ
        rw [card_inter_supportFinset] at hiff
        exact hiff.mp hjac
      have hid := hammingCubeDist_add_two_mul_boolInnerProd
        (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r)))
      refine ⟨eqIJ (⟨BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))), hu⟩,
        ⟨BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))), hv⟩), ?_⟩
      dsimp only [F_jac]
      rw [eqIJ.symm_apply_apply]
      have hcond_ok :
          1 ≤ BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) +
              BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) ∧
          2 * kOf (BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))))
                  (BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r)))) ≤
              BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inl (i, r))) +
              BooleanCircuit.hammingWeight (fun r ↦ z (Sum.inr (j, r))) :=
        ⟨hIJ_pos, by omega⟩
      split_ifs with hif
      · rw [decide_eq_true_eq]
        dsimp only
        exact ⟨i, j, rfl, rfl, by omega⟩
      · dsimp only at hif
        exact absurd hcond_ok hif
  rw [heq_fn] at hor
  have hrew : 1 / (160 * U₁ * c * (Real.log c) ^ 2) =
      1 / ((160 * U₁) * c * (Real.log c) ^ 2) := by ring
  rw [← hrew]
  exact hor.mono hgate_le le_rfl

end Computability
