module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Data.Fintype.BigOperators

/-!
# Interval Bound Propagation for Feedforward Artificial Neural Networks

This module formalizes Interval Bound Propagation (IBP) for feedforward artificial neural networks
(`NeuralNetwork.AffineLayer`, `NeuralNetwork.ANNChain`, and `NeuralNetwork.ANN`) over real
coordinate spaces `Fin d → ℝ`, following Gowal et al. (2018) and standard abstract-interpretation
verification of neural networks:

1. **Affine-layer IBP operators** (`NeuralNetwork.ibpAffineLower`,
   `NeuralNetwork.ibpAffineUpper`, `NeuralNetwork.naiveAffineLower`,
   `NeuralNetwork.naiveAffineUpper`): splits each weight entry `W_{j, i}` into its positive part
   `max W_{j, i} 0` and negative part `min W_{j, i} 0` to propagate coordinatewise box bounds
   `[l, u]` across an affine transformation `x ↦ W *ᵥ x + b`.
2. **Affine-layer interval soundness and non-negative exactness**: order preservation
   (`NeuralNetwork.ibpAffineLower_le_ibpAffineUpper`), point-evaluation containment
   (`NeuralNetwork.ibpAffineLower_le_eval`, `NeuralNetwork.eval_le_ibpAffineUpper`), point-interval
   exactness (`NeuralNetwork.ibpAffineLower_self`, `NeuralNetwork.ibpAffineUpper_self`), and
   equivalence with naive endpoint evaluation when all weights are non-negative
   (`NeuralNetwork.ibpAffineLower_eq_naiveAffineLower_of_nonneg`,
   `NeuralNetwork.ibpAffineUpper_eq_naiveAffineUpper_of_nonneg`).
3. **Multi-layer propagation and ReLU network verification**: recursive interval propagation across
   `ANNChain` and `ANN` (`NeuralNetwork.ibpChainBounds`, `NeuralNetwork.ibpANNBounds`,
   `NeuralNetwork.ibpANNLower`, `NeuralNetwork.ibpANNUpper`) alongside naive endpoint propagation
   (`NeuralNetwork.naiveChainBounds`, `NeuralNetwork.naiveANNBounds`,
   `NeuralNetwork.naiveANNLower`, `NeuralNetwork.naiveANNUpper`), monotonicity of
   `NeuralNetwork.relu` (`NeuralNetwork.monotone_relu`), full network soundness
   (`NeuralNetwork.ibpANNLower_le_realize`, `NeuralNetwork.realize_le_ibpANNUpper` and ReLU
   specializations), layerwise non-negative weight predicates
   (`NeuralNetwork.ANNChain.HasNonnegWeights`, `NeuralNetwork.ANN.HasNonnegWeights`) giving
   exactness of IBP (`NeuralNetwork.ibpANNLower_eq_naiveANNLower_of_nonneg`,
   `NeuralNetwork.ibpANNUpper_eq_naiveANNUpper_of_nonneg`), margin-based unique-maximum
   certification (`NeuralNetwork.unique_max_of_interval_separation`), and concrete `Fin 2`
   witnesses for both non-negative and signed-weight networks.

## Main declarations

- Affine-layer IBP and naive endpoint operators:
  `NeuralNetwork.ibpAffineLower`, `NeuralNetwork.ibpAffineUpper`,
  `NeuralNetwork.naiveAffineLower`, `NeuralNetwork.naiveAffineUpper`,
  `NeuralNetwork.ibpAffineLower_le_ibpAffineUpper`, `NeuralNetwork.ibpAffineLower_le_eval`,
  `NeuralNetwork.eval_le_ibpAffineUpper`, `NeuralNetwork.ibpAffineLower_self`,
  `NeuralNetwork.ibpAffineUpper_self`,
  `NeuralNetwork.ibpAffineLower_eq_naiveAffineLower_of_nonneg`,
  `NeuralNetwork.ibpAffineUpper_eq_naiveAffineUpper_of_nonneg`.
- Multi-layer IBP and naive propagation:
  `NeuralNetwork.ibpChainBounds`, `NeuralNetwork.ibpANNBounds`,
  `NeuralNetwork.ibpANNLower`, `NeuralNetwork.ibpANNUpper`,
  `NeuralNetwork.naiveChainBounds`, `NeuralNetwork.naiveANNBounds`,
  `NeuralNetwork.naiveANNLower`, `NeuralNetwork.naiveANNUpper`.
- Network-level soundness, ReLU specialization, non-negative exactness, and certification:
  `NeuralNetwork.monotone_multidimAct`, `NeuralNetwork.ibpChainBounds_fst_le_snd`,
  `NeuralNetwork.ibpANNLower_le_ibpANNUpper`, `NeuralNetwork.ibpChainBounds_sound`,
  `NeuralNetwork.ibpANNLower_le_realize`, `NeuralNetwork.realize_le_ibpANNUpper`,
  `NeuralNetwork.monotone_relu`, `NeuralNetwork.ibpANNLower_relu_le_ibpANNUpper`,
  `NeuralNetwork.ibpANNLower_relu_le_realize`, `NeuralNetwork.realize_le_ibpANNUpper_relu`,
  `NeuralNetwork.ANNChain.HasNonnegWeights`, `NeuralNetwork.ANN.HasNonnegWeights`,
  `NeuralNetwork.ibpChainBounds_eq_naiveChainBounds_of_nonneg`,
  `NeuralNetwork.ibpANNLower_eq_naiveANNLower_of_nonneg`,
  `NeuralNetwork.ibpANNUpper_eq_naiveANNUpper_of_nonneg`,
  `NeuralNetwork.unique_max_of_interval_separation`,
  `NeuralNetwork.ann_unique_max_of_ibp_separation`,
  `NeuralNetwork.exists_nonneg_ann_ibp_eq_naive`,
  `NeuralNetwork.exists_signed_ann_ibp_sound_naive_fails`.
-/

public section

open scoped BigOperators

namespace NeuralNetwork

/-! ### Affine-Layer Interval Bound Propagation -/

section AffineIBP

/-- Lower interval bound propagated through an affine layer `L : AffineLayer m n` on `[l, u]`
by pairing positive weight parts `max w 0` with `l` and negative weight parts `min w 0` with `u`. -/
@[expose]
def ibpAffineLower {m n : ℕ} (L : AffineLayer m n) (l u : Fin m → ℝ) : Fin n → ℝ :=
  fun j ↦ (∑ i : Fin m, (max (L.weight j i) 0 * l i + min (L.weight j i) 0 * u i)) + L.bias j

lemma ibpAffineLower_def {m n : ℕ} (L : AffineLayer m n) (l u : Fin m → ℝ) :
    ibpAffineLower L l u =
      fun j ↦ (∑ i : Fin m, (max (L.weight j i) 0 * l i + min (L.weight j i) 0 * u i)) + L.bias j :=
  rfl

@[simp, grind =]
lemma ibpAffineLower_apply {m n : ℕ} (L : AffineLayer m n) (l u : Fin m → ℝ) (j : Fin n) :
    ibpAffineLower L l u j =
      (∑ i : Fin m, (max (L.weight j i) 0 * l i + min (L.weight j i) 0 * u i)) + L.bias j :=
  rfl

/-- Upper interval bound propagated through an affine layer `L : AffineLayer m n` on `[l, u]`
by pairing positive weight parts `max w 0` with `u` and negative weight parts `min w 0` with `l`. -/
@[expose]
def ibpAffineUpper {m n : ℕ} (L : AffineLayer m n) (l u : Fin m → ℝ) : Fin n → ℝ :=
  fun j ↦ (∑ i : Fin m, (max (L.weight j i) 0 * u i + min (L.weight j i) 0 * l i)) + L.bias j

lemma ibpAffineUpper_def {m n : ℕ} (L : AffineLayer m n) (l u : Fin m → ℝ) :
    ibpAffineUpper L l u =
      fun j ↦ (∑ i : Fin m, (max (L.weight j i) 0 * u i + min (L.weight j i) 0 * l i)) + L.bias j :=
  rfl

@[simp, grind =]
lemma ibpAffineUpper_apply {m n : ℕ} (L : AffineLayer m n) (l u : Fin m → ℝ) (j : Fin n) :
    ibpAffineUpper L l u j =
      (∑ i : Fin m, (max (L.weight j i) 0 * u i + min (L.weight j i) 0 * l i)) + L.bias j :=
  rfl

/-- Naive lower endpoint propagation through an affine layer `L` without weight sign splitting. -/
@[expose]
def naiveAffineLower {m n : ℕ} (L : AffineLayer m n) (l : Fin m → ℝ) : Fin n → ℝ :=
  L.eval l

lemma naiveAffineLower_def {m n : ℕ} (L : AffineLayer m n) (l : Fin m → ℝ) :
    naiveAffineLower L l = L.eval l := rfl

/-- Naive upper endpoint propagation through an affine layer `L` without weight sign splitting. -/
@[expose]
def naiveAffineUpper {m n : ℕ} (L : AffineLayer m n) (u : Fin m → ℝ) : Fin n → ℝ :=
  L.eval u

lemma naiveAffineUpper_def {m n : ℕ} (L : AffineLayer m n) (u : Fin m → ℝ) :
    naiveAffineUpper L u = L.eval u := rfl

private lemma scalar_ibp_lower_le_upper (w a b : ℝ) (hab : a ≤ b) :
    max w 0 * a + min w 0 * b ≤ max w 0 * b + min w 0 * a := by
  have hpos : max w 0 * a ≤ max w 0 * b := mul_le_mul_of_nonneg_left hab (le_max_right w 0)
  have hneg : min w 0 * b ≤ min w 0 * a := mul_le_mul_of_nonpos_left hab (min_le_right w 0)
  exact add_le_add hpos hneg

private lemma scalar_ibp_lower_le_mul (w a x b : ℝ) (hax : a ≤ x) (hxb : x ≤ b) :
    max w 0 * a + min w 0 * b ≤ w * x := by
  have hpos : max w 0 * a ≤ max w 0 * x := mul_le_mul_of_nonneg_left hax (le_max_right w 0)
  have hneg : min w 0 * b ≤ min w 0 * x := mul_le_mul_of_nonpos_left hxb (min_le_right w 0)
  calc
    max w 0 * a + min w 0 * b ≤ max w 0 * x + min w 0 * x := add_le_add hpos hneg
    _ = (max w 0 + min w 0) * x := (add_mul _ _ _).symm
    _ = w * x := by rw [max_add_min, add_zero]

private lemma scalar_mul_le_ibp_upper (w a x b : ℝ) (hax : a ≤ x) (hxb : x ≤ b) :
    w * x ≤ max w 0 * b + min w 0 * a := by
  have hpos : max w 0 * x ≤ max w 0 * b := mul_le_mul_of_nonneg_left hxb (le_max_right w 0)
  have hneg : min w 0 * x ≤ min w 0 * a := mul_le_mul_of_nonpos_left hax (min_le_right w 0)
  calc
    w * x = (max w 0 + min w 0) * x := by rw [max_add_min, add_zero]
    _ = max w 0 * x + min w 0 * x := add_mul _ _ _
    _ ≤ max w 0 * b + min w 0 * a := add_le_add hpos hneg

/-- For any affine layer `L` (with arbitrary signed weights) and coordinatewise ordered bounds
`l ≤ u`, the propagated lower bound lies below the propagated upper bound. -/
theorem ibpAffineLower_le_ibpAffineUpper {m n : ℕ} (L : AffineLayer m n)
    {l u : Fin m → ℝ} (hlu : l ≤ u) :
    ibpAffineLower L l u ≤ ibpAffineUpper L l u := by
  intro j
  simp only [ibpAffineLower_apply, ibpAffineUpper_apply]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
  exact scalar_ibp_lower_le_upper (L.weight j i) (l i) (u i) (hlu i)

/-- Soundness of affine lower IBP: for every `x` in the coordinatewise box `[l, u]`,
`ibpAffineLower L l u ≤ L.eval x`. -/
theorem ibpAffineLower_le_eval {m n : ℕ} (L : AffineLayer m n)
    {l x u : Fin m → ℝ} (hlx : l ≤ x) (hxu : x ≤ u) :
    ibpAffineLower L l u ≤ L.eval x := by
  intro j
  simp only [ibpAffineLower_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
  exact scalar_ibp_lower_le_mul (L.weight j i) (l i) (x i) (u i) (hlx i) (hxu i)

/-- Soundness of affine upper IBP: for every `x` in the coordinatewise box `[l, u]`,
`L.eval x ≤ ibpAffineUpper L l u`. -/
theorem eval_le_ibpAffineUpper {m n : ℕ} (L : AffineLayer m n)
    {l x u : Fin m → ℝ} (hlx : l ≤ x) (hxu : x ≤ u) :
    L.eval x ≤ ibpAffineUpper L l u := by
  intro j
  simp only [ibpAffineUpper_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
  exact scalar_mul_le_ibp_upper (L.weight j i) (l i) (x i) (u i) (hlx i) (hxu i)

/-- On a zero-width point interval `[x, x]`, `ibpAffineLower` recovers `L.eval x` exactly. -/
@[simp, grind =]
theorem ibpAffineLower_self {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) :
    ibpAffineLower L x x = L.eval x := by
  ext j
  simp only [ibpAffineLower_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_mul, max_add_min, add_zero]

/-- On a zero-width point interval `[x, x]`, `ibpAffineUpper` recovers `L.eval x` exactly. -/
@[simp, grind =]
theorem ibpAffineUpper_self {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) :
    ibpAffineUpper L x x = L.eval x := by
  ext j
  simp only [ibpAffineUpper_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_mul, max_add_min, add_zero]

/-- When every weight entry of `L` is non-negative, `ibpAffineLower L l u` agrees identically
with naive lower endpoint evaluation `naiveAffineLower L l`. -/
theorem ibpAffineLower_eq_naiveAffineLower_of_nonneg {m n : ℕ} (L : AffineLayer m n)
    (hw : ∀ j i, 0 ≤ L.weight j i) (l u : Fin m → ℝ) :
    ibpAffineLower L l u = naiveAffineLower L l := by
  ext j
  simp only [ibpAffineLower_apply, naiveAffineLower_def, AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [max_eq_left (hw j k), min_eq_right (hw j k), zero_mul, add_zero]

/-- When every weight entry of `L` is non-negative, `ibpAffineUpper L l u` agrees identically
with naive upper endpoint evaluation `naiveAffineUpper L u`. -/
theorem ibpAffineUpper_eq_naiveAffineUpper_of_nonneg {m n : ℕ} (L : AffineLayer m n)
    (hw : ∀ j i, 0 ≤ L.weight j i) (l u : Fin m → ℝ) :
    ibpAffineUpper L l u = naiveAffineUpper L u := by
  ext j
  simp only [ibpAffineUpper_apply, naiveAffineUpper_def, AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [max_eq_left (hw j k), min_eq_right (hw j k), zero_mul, add_zero]

end AffineIBP

/-! ### Multi-Layer Interval Bound Propagation on Chains and Networks -/

section NetworkIBP

/-- Recursive interval bound propagation through an `ANNChain m n` with activation `a : ℝ → ℝ`,
propagating `(l, u)` through `ibpAffineLower`/`ibpAffineUpper` at each affine layer and applying
`multidimAct a` coordinatewise after every hidden layer. -/
@[expose]
def ibpChainBounds :
    {m n : ℕ} → ANNChain m n → (ℝ → ℝ) → (Fin m → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)
  | _, _, ANNChain.single L, _, lu =>
      (ibpAffineLower L lu.1 lu.2, ibpAffineUpper L lu.1 lu.2)
  | _, _, ANNChain.cons head tail, a, lu =>
      ibpChainBounds tail a
        (multidimAct a (ibpAffineLower head lu.1 lu.2),
          multidimAct a (ibpAffineUpper head lu.1 lu.2))

@[simp, grind =]
lemma ibpChainBounds_single {m n : ℕ} (L : AffineLayer m n) (a : ℝ → ℝ)
    (lu : (Fin m → ℝ) × (Fin m → ℝ)) :
    ibpChainBounds (ANNChain.single L) a lu =
      (ibpAffineLower L lu.1 lu.2, ibpAffineUpper L lu.1 lu.2) := rfl

@[simp, grind =]
lemma ibpChainBounds_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (a : ℝ → ℝ) (lu : (Fin m → ℝ) × (Fin m → ℝ)) :
    ibpChainBounds (ANNChain.cons head tail) a lu =
      ibpChainBounds tail a
        (multidimAct a (ibpAffineLower head lu.1 lu.2),
          multidimAct a (ibpAffineUpper head lu.1 lu.2)) := rfl

/-- Output interval bound pair `(l_out, u_out)` produced by Interval Bound Propagation on an
artificial neural network `Φ : ANN` with activation `a : ℝ → ℝ` and input box `[l, u]`. -/
@[expose]
def ibpANNBounds (Φ : ANN) (a : ℝ → ℝ) (l u : Fin Φ.inDim → ℝ) :
    (Fin Φ.outDim → ℝ) × (Fin Φ.outDim → ℝ) :=
  ibpChainBounds Φ.chain a (l, u)

lemma ibpANNBounds_def (Φ : ANN) (a : ℝ → ℝ) (l u : Fin Φ.inDim → ℝ) :
    ibpANNBounds Φ a l u = ibpChainBounds Φ.chain a (l, u) := rfl

@[simp, grind =]
lemma ibpANNBounds_mk (m n : ℕ) (c : ANNChain m n) (a : ℝ → ℝ) (l u : Fin m → ℝ) :
    ibpANNBounds (ANN.mk m n c) a l u = ibpChainBounds c a (l, u) := rfl

@[simp, grind =]
lemma ibpANNBounds_single {m n : ℕ} (L : AffineLayer m n) (a : ℝ → ℝ) (l u : Fin m → ℝ) :
    ibpANNBounds (ANN.single L) a l u = (ibpAffineLower L l u, ibpAffineUpper L l u) := rfl

/-- Lower output bound vector produced by Interval Bound Propagation on `Φ` over `[l, u]`. -/
@[expose]
def ibpANNLower (Φ : ANN) (a : ℝ → ℝ) (l u : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  (ibpANNBounds Φ a l u).1

lemma ibpANNLower_def (Φ : ANN) (a : ℝ → ℝ) (l u : Fin Φ.inDim → ℝ) :
    ibpANNLower Φ a l u = (ibpANNBounds Φ a l u).1 := rfl

@[simp, grind =]
lemma ibpANNLower_single {m n : ℕ} (L : AffineLayer m n) (a : ℝ → ℝ) (l u : Fin m → ℝ) :
    ibpANNLower (ANN.single L) a l u = ibpAffineLower L l u := rfl

/-- Upper output bound vector produced by Interval Bound Propagation on `Φ` over `[l, u]`. -/
@[expose]
def ibpANNUpper (Φ : ANN) (a : ℝ → ℝ) (l u : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  (ibpANNBounds Φ a l u).2

lemma ibpANNUpper_def (Φ : ANN) (a : ℝ → ℝ) (l u : Fin Φ.inDim → ℝ) :
    ibpANNUpper Φ a l u = (ibpANNBounds Φ a l u).2 := rfl

@[simp, grind =]
lemma ibpANNUpper_single {m n : ℕ} (L : AffineLayer m n) (a : ℝ → ℝ) (l u : Fin m → ℝ) :
    ibpANNUpper (ANN.single L) a l u = ibpAffineUpper L l u := rfl

/-- Naive endpoint propagation through an `ANNChain m n` without weight sign splitting. -/
@[expose]
def naiveChainBounds :
    {m n : ℕ} → ANNChain m n → (ℝ → ℝ) → (Fin m → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)
  | _, _, ANNChain.single L, _, lu =>
      (naiveAffineLower L lu.1, naiveAffineUpper L lu.2)
  | _, _, ANNChain.cons head tail, a, lu =>
      naiveChainBounds tail a
        (multidimAct a (naiveAffineLower head lu.1),
          multidimAct a (naiveAffineUpper head lu.2))

@[simp, grind =]
lemma naiveChainBounds_single {m n : ℕ} (L : AffineLayer m n) (a : ℝ → ℝ)
    (lu : (Fin m → ℝ) × (Fin m → ℝ)) :
    naiveChainBounds (ANNChain.single L) a lu =
      (naiveAffineLower L lu.1, naiveAffineUpper L lu.2) := rfl

@[simp, grind =]
lemma naiveChainBounds_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (a : ℝ → ℝ) (lu : (Fin m → ℝ) × (Fin m → ℝ)) :
    naiveChainBounds (ANNChain.cons head tail) a lu =
      naiveChainBounds tail a
        (multidimAct a (naiveAffineLower head lu.1),
          multidimAct a (naiveAffineUpper head lu.2)) := rfl

/-- Naive endpoint pair propagated through `Φ : ANN` without positive/negative weight splitting. -/
@[expose]
def naiveANNBounds (Φ : ANN) (a : ℝ → ℝ) (l u : Fin Φ.inDim → ℝ) :
    (Fin Φ.outDim → ℝ) × (Fin Φ.outDim → ℝ) :=
  naiveChainBounds Φ.chain a (l, u)

lemma naiveANNBounds_def (Φ : ANN) (a : ℝ → ℝ) (l u : Fin Φ.inDim → ℝ) :
    naiveANNBounds Φ a l u = naiveChainBounds Φ.chain a (l, u) := rfl

/-- Naive lower endpoint output obtained by evaluating `Φ` directly at `l`. -/
@[expose]
def naiveANNLower (Φ : ANN) (a : ℝ → ℝ) (l : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  (naiveANNBounds Φ a l l).1

lemma naiveANNLower_def (Φ : ANN) (a : ℝ → ℝ) (l : Fin Φ.inDim → ℝ) :
    naiveANNLower Φ a l = (naiveANNBounds Φ a l l).1 := rfl

/-- Naive upper endpoint output obtained by evaluating `Φ` directly at `u`. -/
@[expose]
def naiveANNUpper (Φ : ANN) (a : ℝ → ℝ) (u : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  (naiveANNBounds Φ a u u).2

lemma naiveANNUpper_def (Φ : ANN) (a : ℝ → ℝ) (u : Fin Φ.inDim → ℝ) :
    naiveANNUpper Φ a u = (naiveANNBounds Φ a u u).2 := rfl

private lemma naiveChainBounds_eq_realize_pair {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    (lu : (Fin m → ℝ) × (Fin m → ℝ)) :
    naiveChainBounds c a lu = (c.realize a lu.1, c.realize a lu.2) := by
  induction c with
  | single L => rfl
  | cons head tail ih =>
      simp only [naiveChainBounds_cons, ANNChain.realize_cons]
      exact ih _

@[simp, grind =]
lemma naiveANNLower_eq_realize (Φ : ANN) (a : ℝ → ℝ) (l : Fin Φ.inDim → ℝ) :
    naiveANNLower Φ a l = Φ.realize a l := by
  rw [naiveANNLower_def, naiveANNBounds_def, naiveChainBounds_eq_realize_pair]
  rfl

@[simp, grind =]
lemma naiveANNUpper_eq_realize (Φ : ANN) (a : ℝ → ℝ) (u : Fin Φ.inDim → ℝ) :
    naiveANNUpper Φ a u = Φ.realize a u := by
  rw [naiveANNUpper_def, naiveANNBounds_def, naiveChainBounds_eq_realize_pair]
  rfl

/-- Coordinatewise activation `multidimAct a` is monotone whenever `a : ℝ → ℝ` is monotone. -/
theorem monotone_multidimAct {a : ℝ → ℝ} (ha : Monotone a) {d : ℕ} :
    Monotone (multidimAct a (d := d)) :=
  fun _ _ hxy i ↦ ha (hxy i)

/-- For any monotone activation `a`, propagating ordered bounds `l ≤ u` through an `ANNChain`
preserves the ordering `(ibpChainBounds c a (l, u)).1 ≤ (ibpChainBounds c a (l, u)).2`. -/
theorem ibpChainBounds_fst_le_snd {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ} (ha : Monotone a)
    {l u : Fin m → ℝ} (hlu : l ≤ u) :
    (ibpChainBounds c a (l, u)).1 ≤ (ibpChainBounds c a (l, u)).2 := by
  induction c with
  | single L =>
      exact ibpAffineLower_le_ibpAffineUpper L hlu
  | cons head tail ih =>
      exact ih (monotone_multidimAct ha (ibpAffineLower_le_ibpAffineUpper head hlu))

/-- For any monotone activation `a` and input box `l ≤ u`,
`ibpANNLower Φ a l u ≤ ibpANNUpper Φ a l u`. -/
theorem ibpANNLower_le_ibpANNUpper (Φ : ANN) {a : ℝ → ℝ} (ha : Monotone a)
    {l u : Fin Φ.inDim → ℝ} (hlu : l ≤ u) :
    ibpANNLower Φ a l u ≤ ibpANNUpper Φ a l u :=
  ibpChainBounds_fst_le_snd Φ.chain ha hlu

/-- Fundamental soundness theorem for IBP on `ANNChain`: for every monotone activation `a` and
every input `x` satisfying `l ≤ x ≤ u`, the realization `c.realize a x` lies inside the
propagated interval `[(ibpChainBounds c a (l, u)).1, (ibpChainBounds c a (l, u)).2]`. -/
theorem ibpChainBounds_sound {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ} (ha : Monotone a)
    {l x u : Fin m → ℝ} (hlx : l ≤ x) (hxu : x ≤ u) :
    (ibpChainBounds c a (l, u)).1 ≤ c.realize a x ∧
      c.realize a x ≤ (ibpChainBounds c a (l, u)).2 := by
  induction c with
  | single L =>
      exact ⟨ibpAffineLower_le_eval L hlx hxu, eval_le_ibpAffineUpper L hlx hxu⟩
  | cons head tail ih =>
      exact ih
        (monotone_multidimAct ha (ibpAffineLower_le_eval head hlx hxu))
        (monotone_multidimAct ha (eval_le_ibpAffineUpper head hlx hxu))

/-- Lower bound soundness for `ANN`: for monotone `a` and `l ≤ x ≤ u`,
`ibpANNLower Φ a l u ≤ Φ.realize a x`. -/
theorem ibpANNLower_le_realize (Φ : ANN) {a : ℝ → ℝ} (ha : Monotone a)
    {l x u : Fin Φ.inDim → ℝ} (hlx : l ≤ x) (hxu : x ≤ u) :
    ibpANNLower Φ a l u ≤ Φ.realize a x :=
  (ibpChainBounds_sound Φ.chain ha hlx hxu).1

/-- Upper bound soundness for `ANN`: for monotone `a` and `l ≤ x ≤ u`,
`Φ.realize a x ≤ ibpANNUpper Φ a l u`. -/
theorem realize_le_ibpANNUpper (Φ : ANN) {a : ℝ → ℝ} (ha : Monotone a)
    {l x u : Fin Φ.inDim → ℝ} (hlx : l ≤ x) (hxu : x ≤ u) :
    Φ.realize a x ≤ ibpANNUpper Φ a l u :=
  (ibpChainBounds_sound Φ.chain ha hlx hxu).2

/-- The scalar rectifier activation `NeuralNetwork.relu` is monotone on `ℝ`. -/
private theorem monotone_relu : Monotone relu :=
  fun _ _ hxy ↦ max_le_max_right 0 hxy

/-- ReLU specialization: `ibpANNLower Φ relu l u ≤ ibpANNUpper Φ relu l u` whenever `l ≤ u`. -/
theorem ibpANNLower_relu_le_ibpANNUpper (Φ : ANN) {l u : Fin Φ.inDim → ℝ} (hlu : l ≤ u) :
    ibpANNLower Φ relu l u ≤ ibpANNUpper Φ relu l u :=
  ibpANNLower_le_ibpANNUpper Φ monotone_relu hlu

/-- ReLU specialization: `ibpANNLower Φ relu l u ≤ Φ.realize relu x` whenever `l ≤ x ≤ u`. -/
theorem ibpANNLower_relu_le_realize (Φ : ANN) {l x u : Fin Φ.inDim → ℝ}
    (hlx : l ≤ x) (hxu : x ≤ u) :
    ibpANNLower Φ relu l u ≤ Φ.realize relu x :=
  ibpANNLower_le_realize Φ monotone_relu hlx hxu

/-- ReLU specialization: `Φ.realize relu x ≤ ibpANNUpper Φ relu l u` whenever `l ≤ x ≤ u`. -/
theorem realize_le_ibpANNUpper_relu (Φ : ANN) {l x u : Fin Φ.inDim → ℝ}
    (hlx : l ≤ x) (hxu : x ≤ u) :
    Φ.realize relu x ≤ ibpANNUpper Φ relu l u :=
  realize_le_ibpANNUpper Φ monotone_relu hlx hxu

private lemma ibpChainBounds_self {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (x : Fin m → ℝ) :
    ibpChainBounds c a (x, x) = (c.realize a x, c.realize a x) := by
  induction c with
  | single L =>
      simp [ibpAffineLower_self, ibpAffineUpper_self]
  | cons head tail ih =>
      simp only [ibpChainBounds_cons, ibpAffineLower_self, ibpAffineUpper_self,
        ANNChain.realize_cons]
      exact ih _

/-- On a zero-width point interval `[x, x]`, `ibpANNLower` recovers `Φ.realize a x` exactly. -/
@[simp, grind =]
theorem ibpANNLower_self (Φ : ANN) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    ibpANNLower Φ a x x = Φ.realize a x := by
  rw [ibpANNLower_def, ibpANNBounds_def, ibpChainBounds_self]
  rfl

/-- On a zero-width point interval `[x, x]`, `ibpANNUpper` recovers `Φ.realize a x` exactly. -/
@[simp, grind =]
theorem ibpANNUpper_self (Φ : ANN) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    ibpANNUpper Φ a x x = Φ.realize a x := by
  rw [ibpANNUpper_def, ibpANNBounds_def, ibpChainBounds_self]
  rfl

/-- Layerwise non-negative weight predicate on an `ANNChain m n`. -/
@[expose]
def ANNChain.HasNonnegWeights : {m n : ℕ} → ANNChain m n → Prop
  | _, _, ANNChain.single L => ∀ j i, 0 ≤ L.weight j i
  | _, _, ANNChain.cons head tail => (∀ j i, 0 ≤ head.weight j i) ∧ tail.HasNonnegWeights

@[simp, grind =]
lemma ANNChain.hasNonnegWeights_single {m n : ℕ} (L : AffineLayer m n) :
    (ANNChain.single L).HasNonnegWeights ↔ ∀ j i, 0 ≤ L.weight j i := Iff.rfl

@[simp, grind =]
lemma ANNChain.hasNonnegWeights_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (ANNChain.cons head tail).HasNonnegWeights ↔
      (∀ j i, 0 ≤ head.weight j i) ∧ tail.HasNonnegWeights := Iff.rfl

/-- Layerwise non-negative weight predicate on a bundled `ANN`. -/
@[expose]
def ANN.HasNonnegWeights (Φ : ANN) : Prop :=
  Φ.chain.HasNonnegWeights

lemma ANN.hasNonnegWeights_def (Φ : ANN) :
    Φ.HasNonnegWeights ↔ Φ.chain.HasNonnegWeights := Iff.rfl

@[simp, grind =]
lemma ANN.hasNonnegWeights_mk (m n : ℕ) (c : ANNChain m n) :
    (ANN.mk m n c).HasNonnegWeights ↔ c.HasNonnegWeights := Iff.rfl

@[simp, grind =]
lemma ANN.hasNonnegWeights_single {m n : ℕ} (L : AffineLayer m n) :
    (ANN.single L).HasNonnegWeights ↔ ∀ j i, 0 ≤ L.weight j i := Iff.rfl

/-- On an `ANNChain` with layerwise non-negative weights, `ibpChainBounds` coincides identically
with `naiveChainBounds` for every activation `a` and input pair `(l, u)`. -/
theorem ibpChainBounds_eq_naiveChainBounds_of_nonneg {m n : ℕ} (c : ANNChain m n)
    (hw : c.HasNonnegWeights) (a : ℝ → ℝ) (lu : (Fin m → ℝ) × (Fin m → ℝ)) :
    ibpChainBounds c a lu = naiveChainBounds c a lu := by
  induction c with
  | single L =>
      exact Prod.ext
        (ibpAffineLower_eq_naiveAffineLower_of_nonneg L hw lu.1 lu.2)
        (ibpAffineUpper_eq_naiveAffineUpper_of_nonneg L hw lu.1 lu.2)
  | cons head tail ih =>
      simp only [ibpChainBounds_cons, naiveChainBounds_cons]
      rw [ibpAffineLower_eq_naiveAffineLower_of_nonneg head hw.1 lu.1 lu.2,
        ibpAffineUpper_eq_naiveAffineUpper_of_nonneg head hw.1 lu.1 lu.2]
      exact ih hw.2 _

/-- When every layer of `Φ` has non-negative weights, `ibpANNLower Φ a l u` equals
`naiveANNLower Φ a l` (i.e. `Φ.realize a l`). -/
theorem ibpANNLower_eq_naiveANNLower_of_nonneg (Φ : ANN) (hw : Φ.HasNonnegWeights)
    (a : ℝ → ℝ) (l u : Fin Φ.inDim → ℝ) :
    ibpANNLower Φ a l u = naiveANNLower Φ a l := by
  rw [ibpANNLower_def, ibpANNBounds_def, ibpChainBounds_eq_naiveChainBounds_of_nonneg Φ.chain hw,
    naiveChainBounds_eq_realize_pair, naiveANNLower_eq_realize]
  rfl

/-- When every layer of `Φ` has non-negative weights, `ibpANNUpper Φ a l u` equals
`naiveANNUpper Φ a u` (i.e. `Φ.realize a u`). -/
theorem ibpANNUpper_eq_naiveANNUpper_of_nonneg (Φ : ANN) (hw : Φ.HasNonnegWeights)
    (a : ℝ → ℝ) (l u : Fin Φ.inDim → ℝ) :
    ibpANNUpper Φ a l u = naiveANNUpper Φ a u := by
  rw [ibpANNUpper_def, ibpANNBounds_def, ibpChainBounds_eq_naiveChainBounds_of_nonneg Φ.chain hw,
    naiveChainBounds_eq_realize_pair, naiveANNUpper_eq_realize]
  rfl

end NetworkIBP

/-! ### Interval Separation Certification and Concrete `Fin 2` Witnesses -/

section CertificationAndWitnesses

/-- Interval separation certificate: if `l ≤ q ≤ u` coordinatewise and `u a' < l aStar` for every
index `a' ≠ aStar`, then `aStar` is the unique strict maximizer of `q` (`q a' < q aStar`). -/
theorem unique_max_of_interval_separation {n : ℕ} {l q u : Fin n → ℝ}
    (hlq : l ≤ q) (hqu : q ≤ u) {aStar : Fin n} (hsep : ∀ a', a' ≠ aStar → u a' < l aStar) :
    ∀ a', a' ≠ aStar → q a' < q aStar :=
  fun a' ha' ↦ lt_of_le_of_lt (hqu a') (lt_of_lt_of_le (hsep a' ha') (hlq aStar))

/-- Network-level classification robustness certificate: if `a` is monotone and the IBP lower
bound at target class `aStar` strictly dominates the IBP upper bound at every rival class `a'`,
then `aStar` is the unique strict maximizer of `Φ.realize a x` on the entire box `[l, u]`. -/
theorem ann_unique_max_of_ibp_separation (Φ : ANN) {a : ℝ → ℝ} (ha : Monotone a)
    {l x u : Fin Φ.inDim → ℝ} (hlx : l ≤ x) (hxu : x ≤ u) {aStar : Fin Φ.outDim}
    (hsep : ∀ a', a' ≠ aStar → ibpANNUpper Φ a l u a' < ibpANNLower Φ a l u aStar) :
    ∀ a', a' ≠ aStar → Φ.realize a x a' < Φ.realize a x aStar :=
  unique_max_of_interval_separation
    (ibpANNLower_le_realize Φ ha hlx hxu)
    (realize_le_ibpANNUpper Φ ha hlx hxu)
    hsep

private def nonnegWitnessLayer₁ : AffineLayer 2 2 where
  weight := Matrix.of fun j i ↦
    if j = (0 : Fin 2) then (if i = (0 : Fin 2) then (1 : ℝ) else 2)
    else (if i = (0 : Fin 2) then 0 else 1)
  bias := 0

private def nonnegWitnessLayer₂ : AffineLayer 2 2 where
  weight := Matrix.of fun j i ↦
    if j = (0 : Fin 2) then (if i = (0 : Fin 2) then (2 : ℝ) else 1)
    else (if i = (0 : Fin 2) then 1 else 0)
  bias := fun j ↦ if j = (0 : Fin 2) then 1 else 0

private def nonnegWitnessANN : ANN :=
  ANN.mk 2 2 (ANNChain.cons nonnegWitnessLayer₁ (ANNChain.single nonnegWitnessLayer₂))

private def nonnegWitnessLower : Fin 2 → ℝ := fun _ ↦ 1

private def nonnegWitnessUpper : Fin 2 → ℝ := fun _ ↦ 2

/-- Concrete `Fin 2` non-negative weight witness: there exists a depth-2 ReLU network `Φ` with
`Φ.HasNonnegWeights` and a non-degenerate box `[l, u]` on which IBP coincides with naive endpoint
propagation and certifies strict dominance of output coordinate `0` over `1` on `[l, u]`. -/
theorem exists_nonneg_ann_ibp_eq_naive :
    ∃ (Φ : ANN) (l u : Fin Φ.inDim → ℝ) (hout : Φ.outDim = 2),
      Φ.inDim = 2 ∧ Φ.HasNonnegWeights ∧ l ≤ u ∧
        ibpANNLower Φ relu l u = naiveANNLower Φ relu l ∧
        ibpANNUpper Φ relu l u = naiveANNUpper Φ relu u ∧
        ∀ x : Fin Φ.inDim → ℝ, l ≤ x → x ≤ u →
          Φ.realize relu x ⟨1, by omega⟩ < Φ.realize relu x ⟨0, by omega⟩ := by
  have hnonneg : nonnegWitnessANN.HasNonnegWeights := by
    simp only [nonnegWitnessANN, ANN.hasNonnegWeights_mk, ANNChain.hasNonnegWeights_cons,
      ANNChain.hasNonnegWeights_single, nonnegWitnessLayer₁, nonnegWitnessLayer₂, Matrix.of_apply]
    refine ⟨fun j i ↦ ?_, fun j i ↦ ?_⟩ <;> fin_cases j <;> fin_cases i <;> norm_num
  refine ⟨nonnegWitnessANN, nonnegWitnessLower, nonnegWitnessUpper, rfl, rfl, hnonneg, ?_,
    ibpANNLower_eq_naiveANNLower_of_nonneg nonnegWitnessANN hnonneg _ _ _,
    ibpANNUpper_eq_naiveANNUpper_of_nonneg nonnegWitnessANN hnonneg _ _ _, ?_⟩
  · intro i
    fin_cases i <;> norm_num [nonnegWitnessLower, nonnegWitnessUpper]
  · intro x hlx hxu
    have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
    change (ANNChain.cons nonnegWitnessLayer₁ (ANNChain.single nonnegWitnessLayer₂)).realize
        relu x (1 : Fin 2) <
      (ANNChain.cons nonnegWitnessLayer₁ (ANNChain.single nonnegWitnessLayer₂)).realize
        relu x (0 : Fin 2)
    refine ann_unique_max_of_ibp_separation nonnegWitnessANN monotone_relu hlx hxu
      (aStar := (0 : Fin 2)) (fun a' ha' ↦ ?_) (1 : Fin 2) h10
    fin_cases a'
    · exact absurd rfl ha'
    · simp only [nonnegWitnessANN, ibpANNUpper_def, ibpANNLower_def, ibpANNBounds_mk,
        ibpChainBounds_cons, ibpChainBounds_single, ibpAffineLower_apply, ibpAffineUpper_apply,
        nonnegWitnessLayer₁, nonnegWitnessLayer₂, nonnegWitnessLower, nonnegWitnessUpper,
        multidimAct_apply, relu_def, Fin.sum_univ_two, Matrix.of_apply, Pi.zero_apply,
        Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      norm_num [max_def, min_def]

private def signedWitnessLayer₁ : AffineLayer 2 2 where
  weight := Matrix.of fun j i ↦ if j = i then (1 : ℝ) else (-1 : ℝ)
  bias := 0

private def signedWitnessLayer₂ : AffineLayer 2 2 where
  weight := Matrix.of fun j i ↦
    if j = (0 : Fin 2) then (if i = (0 : Fin 2) then (1 : ℝ) else (-2 : ℝ))
    else (if i = (0 : Fin 2) then (-1 : ℝ) else (2 : ℝ))
  bias := 0

private def signedWitnessANN : ANN :=
  ANN.mk 2 2 (ANNChain.cons signedWitnessLayer₁ (ANNChain.single signedWitnessLayer₂))

private def signedWitnessLower : Fin 2 → ℝ := fun _ ↦ 0

private def signedWitnessUpper : Fin 2 → ℝ := fun _ ↦ 1

private def signedWitnessPoint : Fin 2 → ℝ := fun i ↦ if i = (0 : Fin 2) then 0 else 1

/-- Concrete `Fin 2` signed-weight witness: there exists a depth-2 ReLU network `Φ` with mixed-sign
weights (`¬ Φ.HasNonnegWeights`), a box `[l, u] = [0, 1]²`, and a point `x = (0, 1) ∈ [l, u]`
such that IBP validly encloses `Φ.realize relu x`, whereas naive endpoint propagation fails both
from below on coordinate `0` (`Φ.realize relu x 0 < naiveANNLower Φ relu l 0`) and from above on
coordinate `1` (`naiveANNUpper Φ relu u 1 < Φ.realize relu x 1`). -/
theorem exists_signed_ann_ibp_sound_naive_fails :
    ∃ (Φ : ANN) (l x u : Fin Φ.inDim → ℝ) (hout : Φ.outDim = 2),
      Φ.inDim = 2 ∧ ¬ Φ.HasNonnegWeights ∧
        l ≤ x ∧ x ≤ u ∧
        ibpANNLower Φ relu l u ≤ Φ.realize relu x ∧
        Φ.realize relu x ≤ ibpANNUpper Φ relu l u ∧
        Φ.realize relu x ⟨0, by omega⟩ < naiveANNLower Φ relu l ⟨0, by omega⟩ ∧
        naiveANNUpper Φ relu u ⟨1, by omega⟩ < Φ.realize relu x ⟨1, by omega⟩ := by
  have hlx : signedWitnessLower ≤ signedWitnessPoint := by
    intro i; fin_cases i <;> simp [signedWitnessLower, signedWitnessPoint]
  have hxu : signedWitnessPoint ≤ signedWitnessUpper := by
    intro i; fin_cases i <;> simp [signedWitnessPoint, signedWitnessUpper]
  refine ⟨signedWitnessANN, signedWitnessLower, signedWitnessPoint, signedWitnessUpper,
    rfl, rfl, ?_, hlx, hxu,
    ibpANNLower_relu_le_realize signedWitnessANN hlx hxu,
    realize_le_ibpANNUpper_relu signedWitnessANN hlx hxu, ?_, ?_⟩
  · intro hw
    have hneg : (0 : ℝ) ≤ signedWitnessLayer₁.weight (0 : Fin 2) (1 : Fin 2) :=
      hw.1 (0 : Fin 2) (1 : Fin 2)
    simp [signedWitnessLayer₁] at hneg
    norm_num at hneg
  · simp only [signedWitnessANN, ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
      naiveANNLower_eq_realize, signedWitnessLayer₁, signedWitnessLayer₂, signedWitnessPoint,
      signedWitnessLower, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, multidimAct_apply,
      relu_def, Fin.sum_univ_two, Matrix.of_apply, Pi.zero_apply, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    norm_num [max_def, min_def]
  · simp only [signedWitnessANN, ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
      naiveANNUpper_eq_realize, signedWitnessLayer₁, signedWitnessLayer₂, signedWitnessPoint,
      signedWitnessUpper, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, multidimAct_apply,
      relu_def, Fin.sum_univ_two, Matrix.of_apply, Pi.zero_apply, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    norm_num [max_def, min_def]

end CertificationAndWitnesses

end NeuralNetwork
