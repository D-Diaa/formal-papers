module

public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.IntermediateValue
/-!
# Piecewise-Affine Regions and Linear-Region Bounds for Feedforward Neural Networks
This module formalizes prefix and suffix subnetworks of feedforward artificial neural networks
(`NeuralNetwork.ANN`), affine cover counts (`IsAffineOn`, `IsAffineCover`, `IsPiecewiseAffineOn`,
`affinePieceCount`), interval partition refinements and Telgarsky's `(p * N)^(L - 1)` upper
bound on linear pieces (Telgarsky 2015), and 1D breakpoint counting via the local non-affinity
locus `nonAffineSet`.

## Main declarations
- Prefix/suffix subnetworks: `NeuralNetwork.ANNChain.prefix`, `NeuralNetwork.ANNChain.suffix`,
  `NeuralNetwork.ANN.prefix`, `NeuralNetwork.ANN.suffix`, `NeuralNetwork.ANN.outDim_prefix`,
  `NeuralNetwork.ANN.inDim_suffix`, `NeuralNetwork.ANN.realize_eq_suffix_comp_prefix`,
  `NeuralNetwork.ANN.dimAt_le_sum_dims`, `NeuralNetwork.ANN.length_add_one_le_sum_dims`,
  `NeuralNetwork.ANN.three_le_sum_dims`, `NeuralNetwork.ANN.maxHiddenWidth_prefix_le`,
  `NeuralNetwork.ANN.maxHiddenWidth_suffix_le`.
- Affine regions and cover counts: `NeuralNetwork.IsAffineOn`, `NeuralNetwork.IsAffineCover`,
  `NeuralNetwork.IsPiecewiseAffineOn`, `NeuralNetwork.affinePieceCount`,
  `NeuralNetwork.affinePieceCount_image_eq`, `NeuralNetwork.affinePieceCount_relu_Icc`.
- Interval partitions and Telgarsky bounds: `NeuralNetwork.IsIntervalAffinePartition`,
  `NeuralNetwork.IsOrderedIntervalPartition`, `NeuralNetwork.isOrderedIntervalPartition_relu`,
  `NeuralNetwork.ANN.affinePieceCount_realize_le_prod`,
  `NeuralNetwork.ANN.affinePieceCount_realize_le_telgarsky`,
  `NeuralNetwork.ANN.affinePieceCount_realize_line_le_suffix`.
- 1D non-affinity locus and breakpoint bounds: `NeuralNetwork.NotLocallyAffineOn`,
  `NeuralNetwork.nonAffineSet`, `NeuralNetwork.isAffineOn_Ioo_of_disjoint_nonAffineSet`,
  `NeuralNetwork.affinePieceCount_le_one_add_card_nonAffineSet`,
  `NeuralNetwork.nonAffineSet_relu_comp_subset`,
  `NeuralNetwork.ANN.finite_nonAffineSet_prefix_realize`,
  `NeuralNetwork.ANN.ncard_nonAffineSet_relu_prefix_le`,
  `NeuralNetwork.ANN.ncard_nonAffineSet_relu_prefix_le_sum_dims_pow`.
-/

public section
namespace NeuralNetwork
/-! ### Prefix and Suffix Subnetworks -/
section
private def prefixAux : ℕ → {m n : ℕ} → ANNChain m n → Σ r, ANNChain m r
  | 0, _, _, ANNChain.single L | 1, _, _, ANNChain.single L
  | _ + 2, _, _, ANNChain.single L => ⟨_, ANNChain.single L⟩
  | 0, _, _, ANNChain.cons head _ | 1, _, _, ANNChain.cons head _ => ⟨_, ANNChain.single head⟩
  | j + 2, _, _, ANNChain.cons head tail =>
    let ⟨r, p⟩ := prefixAux (j + 1) tail; ⟨r, ANNChain.cons head p⟩
private def suffixAux : ℕ → {m n : ℕ} → ANNChain m n → Σ r, ANNChain r n
  | 0, m, _, c => ⟨m, c⟩
  | _ + 1, m, _, ANNChain.single L => ⟨m, ANNChain.single L⟩
  | j + 1, _, _, ANNChain.cons _ tail => suffixAux j tail
/-- Initial `j`-layer prefix subchain of `c` (for `1 ≤ j ≤ c.length`). -/
def ANNChain.prefix {m n : ℕ} (c : ANNChain m n) (j : ℕ) : Σ r, ANNChain m r := prefixAux j c
/-- Trailing suffix subchain of `c` dropping the first `j` layers (`j < c.length`). -/
def ANNChain.suffix {m n : ℕ} (c : ANNChain m n) (j : ℕ) : Σ r, ANNChain r n := suffixAux j c
private lemma prefixAux_spec {m n : ℕ} (c : ANNChain m n) {j : ℕ} (hj₁ : 1 ≤ j)
    (hj₂ : j ≤ c.length) : (prefixAux j c).1 = c.dimAt j ∧ (prefixAux j c).2.length = j ∧
      ∀ k ≤ j, (prefixAux j c).2.dimAt k = c.dimAt k := by
  induction c generalizing j with
  | single _ =>
    simp only [ANNChain.length_single] at hj₂; obtain rfl : j = 1 := by omega
    exact ⟨rfl, rfl, fun k hk ↦ by match k with | 0 | 1 => rfl | _ + 2 => omega⟩
  | cons _ tail ih =>
    rcases j with _ | _ | j''
    · omega
    · exact ⟨by simp [prefixAux], by simp [prefixAux],
        fun k hk ↦ by match k with | 0 | 1 => simp [prefixAux] | _ + 2 => omega⟩
    · simp only [ANNChain.length_cons] at hj₂
      obtain ⟨h1, h2, h3⟩ := ih (j := j'' + 1) (by omega) (by omega)
      refine ⟨h1, by simpa [prefixAux] using h2, fun k hk ↦ ?_⟩
      cases k with | zero => simp [prefixAux] | succ k' => simpa [prefixAux] using h3 k' (by omega)
private lemma prefixAux_length {m n : ℕ} (c : ANNChain m n) : prefixAux c.length c = ⟨n, c⟩ := by
  induction c with
  | single _ => rfl
  | cons _ tail ih =>
    have := tail.one_le_length
    cases h : tail.length with
    | zero => omega
    | succ m' =>
      simp only [ANNChain.length_cons, h, prefixAux]
      rw [show prefixAux (m' + 1) tail = ⟨_, tail⟩ from h ▸ ih]
private lemma prefixAux_one {m n : ℕ} (c : ANNChain m n) :
    prefixAux 1 c = ⟨c.dimAt 1, ANNChain.single (c.layerAt 0)⟩ := by cases c <;> rfl
private lemma prefixAux_succ_realize {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j < c.length) (x : Fin m → ℝ) :
    castVec (prefixAux_spec c (by omega) hj₂).1.symm ((prefixAux (j + 1) c).2.realize a x) =
      (c.layerAt j).eval (castVec (prefixAux_spec c hj₁ hj₂.le).1.symm
        (multidimAct a ((prefixAux j c).2.realize a x))) := by
  induction c generalizing j with
  | single _ => simp only [ANNChain.length_single] at hj₂; omega
  | cons head tail ih =>
    rcases j with _ | _ | j''
    · omega
    · have h1 := prefixAux_one tail
      simp only [prefixAux, ANNChain.realize_cons, ANNChain.realize_single,
        ANNChain.layerAt_cons_succ]
      generalize_proofs hp; revert hp; rw [h1]; intro hp; rfl
    · simp only [ANNChain.length_cons] at hj₂; exact ih (by omega) (by omega) _
private lemma suffixAux_spec {m n : ℕ} (c : ANNChain m n) {j : ℕ} (hj : j < c.length) :
    (suffixAux j c).1 = c.dimAt j ∧ (suffixAux j c).2.length = c.length - j ∧
      ∀ k ≤ c.length - j, (suffixAux j c).2.dimAt k = c.dimAt (j + k) := by
  induction c generalizing j with
  | single _ =>
    simp only [ANNChain.length_single] at hj; obtain rfl : j = 0 := by omega
    exact ⟨rfl, rfl, fun k _ ↦ by simp [suffixAux]⟩
  | cons _ tail ih =>
    cases j with
    | zero => exact ⟨rfl, rfl, fun k _ ↦ by simp [suffixAux]⟩
    | succ j' =>
      simp only [ANNChain.length_cons, Nat.succ_sub_succ_eq_sub] at hj ⊢
      obtain ⟨h1, h2, h3⟩ := ih (j := j') (by omega)
      exact ⟨h1, h2, fun k hk ↦ by simpa [suffixAux, Nat.succ_add] using h3 k hk⟩
private lemma realize_eq_suffixAux_comp_prefixAux {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < c.length) (x : Fin m → ℝ) :
    c.realize a x = (suffixAux j c).2.realize a
      (castVec ((suffixAux_spec c hj₂).1.trans (prefixAux_spec c hj₁ hj₂.le).1.symm)
        (multidimAct a ((prefixAux j c).2.realize a x))) := by
  induction c generalizing j with
  | single _ => simp only [ANNChain.length_single] at hj₂; omega
  | cons head tail ih =>
    rcases j with _ | _ | j''
    · omega
    · simp [prefixAux, suffixAux]
    · simp only [ANNChain.length_cons] at hj₂; exact ih (by omega) (by omega) _
private lemma dimAt_chain_le_sum_dims :
    ∀ {m n : ℕ} (c : ANNChain m n) (k : ℕ), c.dimAt k ≤ c.dims.sum
  | _, _, ANNChain.single _, 0 | _, _, ANNChain.single _, 1
  | _, _, ANNChain.cons _ _, 0 => by simp
  | _, _, ANNChain.single _, _ + 2 => by simp [ANNChain.dimAt, ANNChain.dimAt.go]
  | _, _, ANNChain.cons _ tail, k + 1 => by
    simp only [ANNChain.dimAt_cons_succ, ANNChain.dims_cons, List.sum_cons]
    exact le_add_of_nonneg_of_le (Nat.zero_le _) (dimAt_chain_le_sum_dims tail k)
private lemma dimAt_zero_add_dimAt_le_sum_dims : ∀ {m n : ℕ} (c : ANNChain m n) {l : ℕ},
    1 ≤ l → c.dimAt 0 + c.dimAt l ≤ c.dims.sum
  | _, _, ANNChain.single _, 1, _ => by simp
  | _, _, ANNChain.single _, _ + 2, _ => by simp [ANNChain.dimAt, ANNChain.dimAt.go]
  | _, _, ANNChain.cons _ tail, l' + 1, _ => by
    simp only [ANNChain.dimAt_cons_succ, ANNChain.dims_cons, List.sum_cons]
    exact Nat.add_le_add_left (dimAt_chain_le_sum_dims tail l') _
private lemma length_le_sum_of_pos : ∀ (l : List ℕ), (∀ d ∈ l, 0 < d) → l.length ≤ l.sum
  | [], _ => le_rfl
  | a :: l, hall => by
    have := hall a List.mem_cons_self
    have := length_le_sum_of_pos l fun d hd ↦ hall d (List.mem_cons_of_mem a hd)
    simp only [List.length_cons, List.sum_cons]; omega
private lemma prefixAux_eq_of_length_le :
    ∀ {m n : ℕ} (c : ANNChain m n) (i : ℕ), c.length ≤ i → prefixAux i c = ⟨n, c⟩
  | _, _, ANNChain.single _, 0, _ | _, _, ANNChain.single _, 1, _
  | _, _, ANNChain.single _, _ + 2, _ => rfl
  | _, _, ANNChain.cons _ tail, 0, hi | _, _, ANNChain.cons _ tail, 1, hi => by
    have := tail.one_le_length; simp only [ANNChain.length_cons] at hi; omega
  | _, _, ANNChain.cons _ tail, i' + 2, hi => by
    simp only [ANNChain.length_cons] at hi
    dsimp only [prefixAux]; rw [prefixAux_eq_of_length_le tail (i' + 1) (by omega)]
private lemma suffixAux_length_of_length_le :
    ∀ {m n : ℕ} (c : ANNChain m n) (i : ℕ), c.length ≤ i → (suffixAux i c).2.length = 1
  | _, _, ANNChain.single _, 0, _ | _, _, ANNChain.single _, _ + 1, _ => rfl
  | _, _, ANNChain.cons _ _, 0, hi => by simp only [ANNChain.length_cons] at hi; omega
  | _, _, ANNChain.cons _ tail, i' + 1, hi => by
    simp only [ANNChain.length_cons] at hi; exact suffixAux_length_of_length_le tail i' (by omega)
/-- Initial `j`-layer prefix subnetwork of `Φ` (for `1 ≤ j ≤ Φ.length`). -/
def ANN.prefix (Φ : ANN) (j : ℕ) : ANN := ⟨Φ.inDim, (Φ.chain.prefix j).1, (Φ.chain.prefix j).2⟩
/-- Trailing suffix subnetwork of `Φ` dropping the first `j` layers (`j < Φ.length`). -/
def ANN.suffix (Φ : ANN) (j : ℕ) : ANN := ⟨(Φ.chain.suffix j).1, Φ.outDim, (Φ.chain.suffix j).2⟩
namespace ANN
@[simp, grind =] lemma inDim_prefix (Φ : ANN) (j : ℕ) : (Φ.prefix j).inDim = Φ.inDim := by rfl
/-- Output dimension of the `j`-layer prefix equals `Φ.dimAt j` for `1 ≤ j ≤ Φ.length`. -/
theorem outDim_prefix (Φ : ANN) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ Φ.length) :
    (Φ.prefix j).outDim = Φ.dimAt j := (prefixAux_spec Φ.chain hj₁ hj₂).1
/-- Depth of the `j`-layer prefix equals `j` for `1 ≤ j ≤ Φ.length`. -/
theorem length_prefix (Φ : ANN) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ Φ.length) :
    (Φ.prefix j).length = j := (prefixAux_spec Φ.chain hj₁ hj₂).2.1
/-- Level-`k` width of `Φ.prefix j` agrees with `Φ.dimAt k` for `k ≤ j ≤ Φ.length`. -/
theorem dimAt_prefix (Φ : ANN) {j k : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ Φ.length) (hk : k ≤ j) :
    (Φ.prefix j).dimAt k = Φ.dimAt k := (prefixAux_spec Φ.chain hj₁ hj₂).2.2 k hk
/-- Taking the prefix of full length `Φ.length` recovers `Φ`. -/
@[simp, grind =] theorem prefix_length (Φ : ANN) : Φ.prefix Φ.length = Φ := by
  rcases Φ with ⟨m, n, c⟩; simp only [ANN.prefix, length_mk, ANNChain.prefix]; rw [prefixAux_length]
/-- The 1-layer prefix of `Φ` is `ANN.single (Φ.layerAt 0)`. -/
lemma prefix_one (Φ : ANN) : Φ.prefix 1 = ANN.single (Φ.layerAt 0) := by
  rcases Φ with ⟨_, _, c⟩; cases c <;> rfl
/-- Realization of `Φ.prefix 1` equals evaluation of the first affine layer `Φ.layerAt 0`. -/
theorem prefix_one_realize (Φ : ANN) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    (Φ.prefix 1).realizeAt a (inDim_prefix Φ 1) (outDim_prefix Φ le_rfl Φ.one_le_length) x =
      (Φ.layerAt 0).eval x := by rcases Φ with ⟨_, _, c⟩; cases c <;> rfl
/-- Inductive step relating the `(j + 1)`-layer prefix realization to the `j`-layer prefix. -/
theorem prefix_succ_realize (Φ : ANN) (a : ℝ → ℝ) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < Φ.length)
    (x : Fin Φ.inDim → ℝ) :
    (Φ.prefix (j + 1)).realizeAt a (inDim_prefix Φ (j + 1)) (outDim_prefix Φ (by omega) hj₂) x =
      (Φ.layerAt j).eval (multidimAct a
        ((Φ.prefix j).realizeAt a (inDim_prefix Φ j) (outDim_prefix Φ hj₁ hj₂.le) x)) := by
  ext i; exact congrFun (prefixAux_succ_realize Φ.chain a hj₁ hj₂ x) i
/-- For depth `2 ≤ Φ.length`, `Φ.realize a x` factors through the `(Φ.length - 1)`-layer
prefix followed by activation and the final affine layer `Φ.layerAt (Φ.length - 1)`. -/
theorem realize_eq_last_layer (Φ : ANN) (a : ℝ → ℝ) (hL : 2 ≤ Φ.length) (x : Fin Φ.inDim → ℝ) :
    Φ.realize a x = castVec
      ((congrArg Φ.dimAt (by omega : Φ.length - 1 + 1 = Φ.length)).trans Φ.dimAt_length).symm
      ((Φ.layerAt (Φ.length - 1)).eval (multidimAct a
        ((Φ.prefix (Φ.length - 1)).realizeAt a (inDim_prefix Φ (Φ.length - 1))
          (outDim_prefix Φ (by omega) (by omega)) x))) := by
  have hstep := prefix_succ_realize Φ a (j := Φ.length - 1) (by omega) (by omega) x
  have hlen : Φ.length - 1 + 1 = Φ.length := by omega
  have hdim_eq : Φ.dimAt (Φ.length - 1 + 1) = Φ.outDim :=
    (congrArg Φ.dimAt hlen).trans Φ.dimAt_length
  have hcast : (Φ.prefix (Φ.length - 1 + 1)).realizeAt a (inDim_prefix Φ (Φ.length - 1 + 1))
      (outDim_prefix Φ (by omega) (by omega)) x = castVec hdim_eq (Φ.realize a x) := by
    rw [realizeAt_def]; generalize_proofs hp1 hp2; revert hdim_eq hp1 hp2
    rw [hlen, prefix_length]; intro _ _ _; rfl
  rw [hcast] at hstep; simpa [castVec_castVec] using congrArg (castVec hdim_eq.symm) hstep
@[simp, grind =] lemma outDim_suffix (Φ : ANN) (j : ℕ) : (Φ.suffix j).outDim = Φ.outDim := by rfl
/-- Input dimension of `Φ.suffix j` equals `Φ.dimAt j` for `j < Φ.length`. -/
theorem inDim_suffix (Φ : ANN) {j : ℕ} (hj : j < Φ.length) :
    (Φ.suffix j).inDim = Φ.dimAt j := (suffixAux_spec Φ.chain hj).1
/-- Depth of `Φ.suffix j` equals `Φ.length - j` for `j < Φ.length`. -/
theorem length_suffix (Φ : ANN) {j : ℕ} (hj : j < Φ.length) :
    (Φ.suffix j).length = Φ.length - j := (suffixAux_spec Φ.chain hj).2.1
/-- Level-`k` width of `Φ.suffix j` equals `Φ.dimAt (j + k)` for `j < Φ.length`,
`k ≤ Φ.length - j`. -/
theorem dimAt_suffix (Φ : ANN) {j k : ℕ} (hj : j < Φ.length) (hk : k ≤ Φ.length - j) :
    (Φ.suffix j).dimAt k = Φ.dimAt (j + k) := (suffixAux_spec Φ.chain hj).2.2 k hk
/-- Dropping `0` layers recovers `Φ`. -/
@[simp, grind =] theorem suffix_zero (Φ : ANN) : Φ.suffix 0 = Φ := by rcases Φ with ⟨_, _, c⟩; rfl
/-- Splitting `Φ` at layer `j` (`1 ≤ j < Φ.length`): `Φ.realize a x` equals the realization of
`Φ.suffix j` applied to `multidimAct a` of the realization of `Φ.prefix j`. -/
theorem realize_eq_suffix_comp_prefix (Φ : ANN) (a : ℝ → ℝ) {j : ℕ} (hj₁ : 1 ≤ j)
    (hj₂ : j < Φ.length) (x : Fin Φ.inDim → ℝ) :
    Φ.realize a x = (Φ.suffix j).realizeAt a (inDim_suffix Φ hj₂) (outDim_suffix Φ j)
      (multidimAct a
        ((Φ.prefix j).realizeAt a (inDim_prefix Φ j) (outDim_prefix Φ hj₁ hj₂.le) x)) := by
  rcases Φ with ⟨m, n, c⟩; simp only [ANN.realizeAt_def, castVec_multidimAct, castVec_castVec]
  exact realize_eq_suffixAux_comp_prefixAux c a hj₁ hj₂ x
/-- Every level width `Φ.dimAt k` is bounded above by the sum of all layer dimensions
`Φ.dims.sum`. -/
theorem dimAt_le_sum_dims (Φ : ANN) (k : ℕ) : Φ.dimAt k ≤ Φ.dims.sum :=
  dimAt_chain_le_sum_dims Φ.chain k
/-- An ANN with strictly positive dimensions satisfies `Φ.length + 1 ≤ Φ.dims.sum`. -/
theorem length_add_one_le_sum_dims (Φ : ANN) (hpos : Φ.HasPosDims) :
    Φ.length + 1 ≤ Φ.dims.sum := by
  have := Φ.length_dims; have := length_le_sum_of_pos Φ.dims hpos; omega
/-- An ANN of depth `≥ 2` with strictly positive dimensions has `3 ≤ Φ.dims.sum`. -/
theorem three_le_sum_dims (Φ : ANN) (hL : 2 ≤ Φ.length) (hpos : Φ.HasPosDims) :
    3 ≤ Φ.dims.sum := by
  have := length_add_one_le_sum_dims Φ hpos; omega
/-- Taking a prefix never increases the maximum hidden width. -/
theorem maxHiddenWidth_prefix_le (Φ : ANN) (j : ℕ) :
    (Φ.prefix j).maxHiddenWidth ≤ Φ.maxHiddenWidth := by
  rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂
  rcases j with _ | j'
  · have : (Φ.prefix 0).length = 1 := by rcases Φ with ⟨_, _, c⟩; cases c <;> rfl
    omega
  · by_cases hj : j' + 1 ≤ Φ.length
    · rw [length_prefix Φ (by omega) hj] at hk₂; rw [dimAt_prefix Φ (by omega) hj (by omega)]
      exact Φ.dimAt_le_maxHiddenWidth hk₁ (by omega)
    · have heq : Φ.prefix (j' + 1) = Φ := by
        rcases Φ with ⟨m, n, c⟩; simp only [ANN.prefix, ANNChain.prefix]
        rw [prefixAux_eq_of_length_le c (j' + 1) (by change ¬ j' + 1 ≤ c.length at hj; omega)]
      rw [heq] at hk₂ ⊢; exact Φ.dimAt_le_maxHiddenWidth hk₁ hk₂
/-- Taking a suffix never increases the maximum hidden width. -/
theorem maxHiddenWidth_suffix_le (Φ : ANN) (j : ℕ) :
    (Φ.suffix j).maxHiddenWidth ≤ Φ.maxHiddenWidth := by
  rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂; by_cases hj : j < Φ.length
  · rw [length_suffix Φ hj] at hk₂; rw [dimAt_suffix Φ hj (by omega)]
    exact Φ.dimAt_le_maxHiddenWidth (by omega) (by omega)
  · have hlen : (Φ.suffix j).length = 1 :=
      suffixAux_length_of_length_le Φ.chain j (by change ¬ j < Φ.chain.length at hj; omega)
    omega
end ANN
end
/-! ### Affine Regions and Piecewise-Affine Cover Counts -/
section
private lemma affineMap_real_apply {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : ℝ →ᵃ[ℝ] F) (t : ℝ) : A t = t • A.linear 1 + A 0 := by
  refine eq_add_of_sub_eq ?_
  rw [← vsub_eq_sub, ← AffineMap.linear_apply_vsub, vsub_eq_sub, sub_zero]
  simpa using map_smul A.linear t (1 : ℝ)
private def affineLayerMap {m n : ℕ} (L : AffineLayer m n) : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ) where
  toFun := L.eval
  linear := { toFun := L.weight.mulVec, map_add' := Matrix.mulVec_add _,
              map_smul' := Matrix.mulVec_smul _ }
  map_vadd' v x := by ext i; simp [AffineLayer.eval_def, Matrix.mulVec_add, add_assoc]
private def castVecMap {m n : ℕ} (h : m = n) : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ) where
  toFun := castVec h.symm
  linear := { toFun := castVec h.symm, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_vadd' _ _ := rfl
section
variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
/-- `f : E → F` is affine on `S : Set E` if it agrees on `S` with some global `ℝ`-affine map. -/
def IsAffineOn (f : E → F) (S : Set E) : Prop := ∃ A : E →ᵃ[ℝ] F, Set.EqOn f A S
lemma isAffineOn_iff {f : E → F} {S : Set E} :
    IsAffineOn f S ↔ ∃ A : E →ᵃ[ℝ] F, Set.EqOn f A S := by rfl
lemma isAffineOn_empty (f : E → F) : IsAffineOn f ∅ := ⟨AffineMap.const ℝ E 0, fun _ h ↦ h.elim⟩
lemma isAffineOn_affineMap (A : E →ᵃ[ℝ] F) (S : Set E) : IsAffineOn A S := ⟨A, fun _ _ ↦ rfl⟩
lemma isAffineOn_const (c : F) (S : Set E) : IsAffineOn (fun _ : E ↦ c) S :=
  ⟨AffineMap.const ℝ E c, fun _ _ ↦ rfl⟩
lemma isAffineOn_subsingleton {f : E → F} {S : Set E} (hS : S.Subsingleton) : IsAffineOn f S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact isAffineOn_empty f
  · exact ⟨AffineMap.const ℝ E (f x₀), fun x hx ↦ by rw [hS hx hx₀]; rfl⟩
lemma IsAffineOn.mono {f : E → F} {S T : Set E} (hTS : T ⊆ S) (hf : IsAffineOn f S) :
    IsAffineOn f T := let ⟨A, hA⟩ := hf; ⟨A, hA.mono hTS⟩
lemma IsAffineOn.congr {f g : E → F} {S : Set E} (hfg : Set.EqOn f g S) (hf : IsAffineOn f S) :
    IsAffineOn g S := let ⟨A, hA⟩ := hf; ⟨A, fun _ hx ↦ (hfg hx).symm.trans (hA hx)⟩
lemma IsAffineOn.add {f g : E → F} {S : Set E} (hf : IsAffineOn f S) (hg : IsAffineOn g S) :
    IsAffineOn (fun x ↦ f x + g x) S :=
  let ⟨A, hA⟩ := hf; let ⟨B, hB⟩ := hg; ⟨A + B, fun x hx ↦ by simp [hA hx, hB hx]⟩
lemma IsAffineOn.sub {f g : E → F} {S : Set E} (hf : IsAffineOn f S) (hg : IsAffineOn g S) :
    IsAffineOn (fun x ↦ f x - g x) S :=
  let ⟨A, hA⟩ := hf; let ⟨B, hB⟩ := hg; ⟨A - B, fun x hx ↦ by simp [hA hx, hB hx]⟩
lemma IsAffineOn.smul (c : ℝ) {f : E → F} {S : Set E} (hf : IsAffineOn f S) :
    IsAffineOn (fun x ↦ c • f x) S := let ⟨A, hA⟩ := hf; ⟨c • A, fun x hx ↦ by simp [hA hx]⟩
lemma IsAffineOn.comp {f : E → F} {g : F → G} {S : Set E} {T : Set F}
    (hg : IsAffineOn g T) (hf : IsAffineOn f S) (hmap : Set.MapsTo f S T) :
    IsAffineOn (g ∘ f) S := let ⟨A, hA⟩ := hf; let ⟨B, hB⟩ := hg
  ⟨B.comp A, fun x hx ↦ by
    simp only [Function.comp_apply, AffineMap.comp_apply]; rw [hB (hmap hx), hA hx]⟩
lemma IsAffineOn.comp_affineMap_left (B : F →ᵃ[ℝ] G) {f : E → F} {S : Set E}
    (hf : IsAffineOn f S) : IsAffineOn (B ∘ f) S :=
  (isAffineOn_affineMap B Set.univ).comp hf (Set.mapsTo_univ f S)
lemma IsAffineOn.comp_affineMap_right (A : E →ᵃ[ℝ] F) {g : F → G} {S : Set E}
    (hg : IsAffineOn g (A '' S)) : IsAffineOn (g ∘ A) S :=
  hg.comp (isAffineOn_affineMap A S) (Set.mapsTo_image A S)
end
section
variable {E F G : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
/-- `f : E → F` admits a `P`-piece subspace-open affine cover on `S : Set E`: `P` open sets
`V i` in `E` with `S ⊆ ⋃ i, closure (S ∩ V i)` and `f` affine on each `S ∩ V i`. Because the
cover condition uses closures, this ignores values on nowhere-dense subsets of `S` unless `f` is
continuous on `S`. -/
def IsAffineCover (f : E → F) (S : Set E) (P : ℕ) : Prop :=
  ∃ V : Fin P → Set E, (∀ i, IsOpen (V i)) ∧ S ⊆ ⋃ i, closure (S ∩ V i) ∧
    ∀ i, IsAffineOn f (S ∩ V i)
lemma isAffineCover_iff {f : E → F} {S : Set E} {P : ℕ} :
    IsAffineCover f S P ↔ ∃ V : Fin P → Set E,
      (∀ i, IsOpen (V i)) ∧ S ⊆ ⋃ i, closure (S ∩ V i) ∧ ∀ i, IsAffineOn f (S ∩ V i) := by rfl
/-- `f : E → F` is piecewise affine on `S : Set E` if it admits a finite affine cover. -/
def IsPiecewiseAffineOn (f : E → F) (S : Set E) : Prop := ∃ P, IsAffineCover f S P
lemma isPiecewiseAffineOn_iff {f : E → F} {S : Set E} :
    IsPiecewiseAffineOn f S ↔ ∃ P, IsAffineCover f S P := by rfl
/-- Minimum number of open affine pieces needed to cover `S` for `f`. -/
noncomputable def affinePieceCount (f : E → F) (S : Set E) : ℕ := sInf {P : ℕ | IsAffineCover f S P}
lemma IsAffineCover.mono_count {f : E → F} {S : Set E} {P Q : ℕ} (hPQ : P ≤ Q)
    (hP : IsAffineCover f S P) : IsAffineCover f S Q := by
  classical
  rcases hP with ⟨V, hopen, hcov, haff⟩
  refine ⟨fun j : Fin Q ↦ if h : j.1 < P then V ⟨j.1, h⟩ else ∅,
    fun j ↦ by dsimp only; split_ifs; exacts [hopen _, isOpen_empty], fun x hx ↦ ?_,
    fun j ↦ by dsimp only; split_ifs; · exact haff _
               · rw [Set.inter_empty]; exact isAffineOn_empty f⟩
  rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hPQ⟩, by simpa [i.2] using hi⟩
lemma isAffineCover_empty (f : E → F) : IsAffineCover f ∅ 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun _ h ↦ h.elim, fun i ↦ i.elim0⟩
lemma isAffineCover_zero_iff {f : E → F} {S : Set E} : IsAffineCover f S 0 ↔ S = ∅ := by
  refine ⟨fun ⟨_, _, hcov, _⟩ ↦ Set.subset_empty_iff.mp fun x hx ↦ ?_,
    fun h ↦ h ▸ isAffineCover_empty f⟩
  rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, _⟩; exact i.elim0
lemma isAffineCover_of_isAffineOn {f : E → F} {S : Set E} (hf : IsAffineOn f S) :
    IsAffineCover f S 1 := ⟨fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, fun x hx ↦
    Set.mem_iUnion.mpr ⟨0, subset_closure (by simpa using hx)⟩, fun _ ↦ by simpa using hf⟩
lemma IsAffineCover.congr {f g : E → F} {S : Set E} {P : ℕ} (hfg : Set.EqOn f g S)
    (hf : IsAffineCover f S P) : IsAffineCover g S P := let ⟨V, hopen, hcov, haff⟩ := hf
  ⟨V, hopen, hcov, fun i ↦ (haff i).congr (hfg.mono Set.inter_subset_left)⟩
/-- Postcomposing `f` with an affine map `B` preserves `P`-piece affine covers. -/
theorem IsAffineCover.comp_affine (B : F →ᵃ[ℝ] G) {f : E → F} {S : Set E} {P : ℕ}
    (hf : IsAffineCover f S P) : IsAffineCover (B ∘ f) S P :=
  let ⟨V, hopen, hcov, haff⟩ := hf; ⟨V, hopen, hcov, fun i ↦ (haff i).comp_affineMap_left B⟩
lemma IsPiecewiseAffineOn.of_isAffineCover {f : E → F} {S : Set E} {P : ℕ}
    (h : IsAffineCover f S P) : IsPiecewiseAffineOn f S := ⟨P, h⟩
lemma affinePieceCount_le {f : E → F} {S : Set E} {P : ℕ} (h : IsAffineCover f S P) :
    affinePieceCount f S ≤ P := Nat.sInf_le h
theorem isAffineCover_affinePieceCount {f : E → F} {S : Set E}
    (h : IsPiecewiseAffineOn f S) : IsAffineCover f S (affinePieceCount f S) :=
  Nat.sInf_mem (show {P : ℕ | IsAffineCover f S P}.Nonempty from h)
lemma le_affinePieceCount_iff {f : E → F} {S : Set E} (h : IsPiecewiseAffineOn f S) {n : ℕ} :
    n ≤ affinePieceCount f S ↔ ∀ P, IsAffineCover f S P → n ≤ P :=
  le_csInf_iff ⟨0, fun _ _ ↦ Nat.zero_le _⟩ (show {P : ℕ | IsAffineCover f S P}.Nonempty from h)
@[simp, grind =] lemma affinePieceCount_eq_zero_of_empty (f : E → F) : affinePieceCount f ∅ = 0 :=
  Nat.eq_zero_of_le_zero (affinePieceCount_le (isAffineCover_empty f))
theorem affinePieceCount_eq_one_of_isAffineOn {f : E → F} {S : Set E} (hS : S.Nonempty)
    (hf : IsAffineOn f S) : affinePieceCount f S = 1 := by
  apply le_antisymm (affinePieceCount_le (isAffineCover_of_isAffineOn hf))
  rw [le_affinePieceCount_iff ⟨1, isAffineCover_of_isAffineOn hf⟩]
  intro P hP; by_contra hlt; obtain rfl : P = 0 := by omega
  exact hS.ne_empty (isAffineCover_zero_iff.mp hP)
lemma affinePieceCount_const (c : F) {S : Set E} (hS : S.Nonempty) :
    affinePieceCount (fun _ : E ↦ c) S = 1 :=
  affinePieceCount_eq_one_of_isAffineOn hS (isAffineOn_const c S)
theorem affinePieceCount_comp_affine_le (B : F →ᵃ[ℝ] G) {f : E → F} {S : Set E}
    (h : IsPiecewiseAffineOn f S) : affinePieceCount (B ∘ f) S ≤ affinePieceCount f S :=
  affinePieceCount_le ((isAffineCover_affinePieceCount h).comp_affine B)
end
private lemma continuous_affineMap_of_real {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] (ι : ℝ →ᵃ[ℝ] F) :
    Continuous ι := by
  have h : (ι : ℝ → F) = fun t ↦ t • ι.linear 1 + ι 0 := funext (affineMap_real_apply ι)
  rw [h]; fun_prop
section
variable {D E F : Type*} [TopologicalSpace D] [AddCommGroup D] [Module ℝ D]
  [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
theorem IsAffineCover.comp_affineMap_right {ι : D →ᵃ[ℝ] E} {π : E →ᵃ[ℝ] D}
    (hι : Continuous ι) (hπ : Continuous π) {S : Set D} (hret : ∀ t ∈ S, π (ι t) = t)
    {f : E → F} {P : ℕ} (hf : IsAffineCover f (ι '' S) P) : IsAffineCover (f ∘ ι) S P := by
  rcases hf with ⟨V, hopen, hcov, haff⟩
  refine ⟨fun i ↦ ι ⁻¹' V i, fun i ↦ (hopen i).preimage hι, fun t ht ↦ ?_, fun i ↦ ?_⟩
  · rcases Set.mem_iUnion.mp (hcov (Set.mem_image_of_mem ι ht)) with ⟨i, hi⟩
    have hmem : π (ι t) ∈ π '' closure ((ι '' S) ∩ V i) := Set.mem_image_of_mem π hi
    rw [hret t ht] at hmem
    refine Set.mem_iUnion.mpr ⟨i, closure_mono ?_ (image_closure_subset_closure_image hπ hmem)⟩
    rintro _ ⟨y, ⟨⟨s, hs, rfl⟩, hyV⟩, rfl⟩
    exact ⟨by rwa [hret s hs], by simpa [Set.mem_preimage, hret s hs] using hyV⟩
  · have himg : ι '' (S ∩ ι ⁻¹' V i) = (ι '' S) ∩ V i := by
      ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨s, h, hsy⟩ ↦ ⟨⟨s, h.1, hsy⟩, hsy ▸ h.2⟩,
        fun ⟨⟨s, hs, hsy⟩, hy⟩ ↦ ⟨s, ⟨hs, hsy.symm ▸ hy⟩, hsy⟩⟩
    exact (himg ▸ haff i).comp_affineMap_right ι
theorem IsAffineCover.of_comp_affineMap_right {ι : D →ᵃ[ℝ] E} {π : E →ᵃ[ℝ] D}
    (hι : Continuous ι) (hπ : Continuous π) {S : Set D} (hret : ∀ t ∈ S, π (ι t) = t)
    {f : E → F} {P : ℕ} (hf : IsAffineCover (f ∘ ι) S P) : IsAffineCover f (ι '' S) P := by
  rcases hf with ⟨W, hopen, hcov, haff⟩
  refine ⟨fun i ↦ π ⁻¹' W i, fun i ↦ (hopen i).preimage hπ, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    rcases Set.mem_iUnion.mp (hcov hs) with ⟨i, hi⟩; refine Set.mem_iUnion.mpr ⟨i, closure_mono ?_
      (image_closure_subset_closure_image hι (Set.mem_image_of_mem ι hi))⟩
    rintro _ ⟨t, ⟨ht, htW⟩, rfl⟩
    exact ⟨Set.mem_image_of_mem ι ht, by simp [Set.mem_preimage, hret t ht, htW]⟩
  · intro i; rcases haff i with ⟨A, hA⟩
    refine ⟨A.comp π, ?_⟩; rintro _ ⟨⟨s, hs, rfl⟩, hsV⟩
    simp only [Set.mem_preimage, hret s hs] at hsV
    simp only [AffineMap.comp_apply, hret s hs]; exact hA ⟨hs, hsV⟩
/-- Affine-embedding invariance of `affinePieceCount`: if `ι : D →ᵃ[ℝ] E` and `π : E →ᵃ[ℝ] D`
are continuous affine maps with `π (ι t) = t` on `S`, then `f` on `ι '' S` has the exact same
affine piece count as `f ∘ ι` on `S`. -/
theorem affinePieceCount_image_eq {ι : D →ᵃ[ℝ] E} {π : E →ᵃ[ℝ] D}
    (hι : Continuous ι) (hπ : Continuous π) {S : Set D} (hret : ∀ t ∈ S, π (ι t) = t)
    (f : E → F) : affinePieceCount f (ι '' S) = affinePieceCount (f ∘ ι) S := by
  have heq : {P : ℕ | IsAffineCover f (ι '' S) P} = {P : ℕ | IsAffineCover (f ∘ ι) S P} := by
    ext P
    exact ⟨fun h ↦ h.comp_affineMap_right hι hπ hret, fun h ↦ h.of_comp_affineMap_right hι hπ hret⟩
  simp only [affinePieceCount, heq]
/-- Finite-dimensional specialization of `affinePieceCount_image_eq` for 1D affine curves
`ι : ℝ →ᵃ[ℝ] E`, where continuity of `ι` and `π` is automatic. -/
theorem affinePieceCount_image_eq_of_finiteDimensional [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] (ι : ℝ →ᵃ[ℝ] E) (π : E →ᵃ[ℝ] ℝ)
    {S : Set ℝ} (hret : ∀ t ∈ S, π (ι t) = t) (f : E → F) :
    affinePieceCount f (ι '' S) = affinePieceCount (f ∘ ι) S := by
  have hπ : Continuous π := by
    have heq : (π : E → ℝ) = fun x ↦ π.linear x + π 0 := funext fun x ↦ by
      simpa [vadd_eq_add, add_comm] using AffineMap.map_vadd π 0 x
    rw [heq]; exact (LinearMap.continuous_of_finiteDimensional π.linear).add continuous_const
  exact affinePieceCount_image_eq (continuous_affineMap_of_real ι) hπ hret f
end
private lemma affineMap_real_eq_of_two_ne {F : Type*} [AddCommGroup F] [Module ℝ F]
    {A B : ℝ →ᵃ[ℝ] F} {x y : ℝ} (hxy : x ≠ y) (hx : A x = B x) (hy : A y = B y) : A = B := by
  have hsub : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hA := affineMap_real_apply A y; have hAx := affineMap_real_apply A x
  have hB := affineMap_real_apply B y; have hBx := affineMap_real_apply B x
  have hlin : (y - x) • A.linear 1 = (y - x) • B.linear 1 := by
    rw [sub_smul, sub_smul]
    calc y • A.linear 1 - x • A.linear 1 = A y - A x := by rw [hA, hAx]; abel
      _ = B y - B x := by rw [hx, hy]
      _ = y • B.linear 1 - x • B.linear 1 := by rw [hB, hBx]; abel
  have hlin1 : A.linear 1 = B.linear 1 := by
    simpa [smul_smul, hsub] using congrArg ((y - x)⁻¹ • ·) hlin
  have h0 : A 0 = B 0 := add_left_cancel (a := x • A.linear 1) (by rw [← hAx, hx, hBx, hlin1])
  ext t; rw [affineMap_real_apply A t, affineMap_real_apply B t, hlin1, h0]
/-- `relu` on `[-1, 1]` has exact affine piece count `2`. -/
theorem affinePieceCount_relu_Icc : affinePieceCount relu (Set.Icc (-1 : ℝ) 1) = 2 := by
  have hcov2 : IsAffineCover relu (Set.Icc (-1 : ℝ) 1) 2 := by
    refine ⟨![Set.Iio 0, Set.Ioi 0],
      fun i ↦ by fin_cases i <;> simp [isOpen_Iio, isOpen_Ioi], fun x hx ↦ ?_, fun i ↦ ?_⟩
    · rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact Set.mem_iUnion.mpr ⟨0, subset_closure ⟨hx, hlt⟩⟩
      · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
        dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
        rw [Metric.mem_closure_iff]; intro ε hε; set δ := min (ε / 2) (1 / 2)
        have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
        have hδ1 : δ ≤ ε / 2 := min_le_left _ _; have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
        refine ⟨δ, ⟨⟨by linarith, by linarith⟩, hδpos⟩, ?_⟩
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      · exact Set.mem_iUnion.mpr ⟨1, subset_closure ⟨hx, hgt⟩⟩
    · fin_cases i
      · exact ⟨0, fun _ hx ↦ relu_eq_zero_of_nonpos (le_of_lt hx.2)⟩
      · exact ⟨AffineMap.id ℝ ℝ, fun _ hx ↦ relu_eq_self_of_nonneg (le_of_lt hx.2)⟩
  apply le_antisymm (affinePieceCount_le hcov2); rw [le_affinePieceCount_iff ⟨2, hcov2⟩]
  intro P hP; by_contra hlt; rcases Nat.eq_zero_or_pos P with rfl | hPpos
  · exact (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)).ne_empty
      (isAffineCover_zero_iff.mp hP)
  · obtain rfl : P = 1 := by omega
    rcases hP with ⟨V, _, hcov, haff⟩; rcases haff 0 with ⟨A, hA⟩
    have hcl : Set.Icc (-1 : ℝ) 1 ⊆ closure (Set.Icc (-1 : ℝ) 1 ∩ V 0) := fun x hx ↦ by
      rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hi⟩; fin_cases i; exact hi
    have heqOn := hA.closure continuous_relu A.continuous_of_finiteDimensional
    have hAeq : A = 0 := affineMap_real_eq_of_two_ne (by norm_num : (-1 : ℝ) ≠ 0)
      (by simpa [relu_eq_zero_of_nonpos] using
        (heqOn (hcl (show (-1 : ℝ) ∈ Set.Icc (-1) 1 by norm_num))).symm)
      (by simpa using (heqOn (hcl (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num))).symm)
    have h1 := heqOn (hcl (show (1 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)); rw [hAeq] at h1
    simp only [FunLike.coe_zero, Pi.zero_apply, relu_eq_self_of_nonneg zero_le_one] at h1
    norm_num at h1
end
/-! ### Interval Partitions and Telgarsky Linear-Region Bounds -/
section
private lemma closure_subset_iUnion_closure {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {A : Set X} {B : ι → Set X} (h : A ⊆ ⋃ i, closure (B i)) :
    closure A ⊆ ⋃ i, closure (B i) :=
  (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure).closure_subset_iff.mpr h
section
variable {F : Type*} [AddCommGroup F] [Module ℝ F]
/-- `f : ℝ → F` admits an `M`-piece interval affine partition on `S : Set ℝ`. -/
def IsIntervalAffinePartition (f : ℝ → F) (S : Set ℝ) (M : ℕ) : Prop :=
  ∃ I : Fin M → Set ℝ, (∀ i, (I i).OrdConnected) ∧ S ⊆ ⋃ i, I i ∧ ∀ i, IsAffineOn f (S ∩ I i)
lemma isIntervalAffinePartition_iff {f : ℝ → F} {S : Set ℝ} {M : ℕ} :
    IsIntervalAffinePartition f S M ↔ ∃ I : Fin M → Set ℝ,
      (∀ i, (I i).OrdConnected) ∧ S ⊆ ⋃ i, I i ∧ ∀ i, IsAffineOn f (S ∩ I i) := by rfl
end
/-- `a : ℝ → ℝ` admits an ordered `p`-interval affine partition of `ℝ`. -/
def IsOrderedIntervalPartition (a : ℝ → ℝ) (p : ℕ) : Prop :=
  ∃ P : Fin p → Set ℝ, (∀ r, (P r).OrdConnected) ∧ (Set.univ ⊆ ⋃ r, P r) ∧
    (∀ r₁ r₂, r₁ < r₂ → ∀ x ∈ P r₁, ∀ y ∈ P r₂, x < y) ∧ (∀ r, IsAffineOn a (P r))
lemma isOrderedIntervalPartition_iff {a : ℝ → ℝ} {p : ℕ} :
    IsOrderedIntervalPartition a p ↔ ∃ P : Fin p → Set ℝ, (∀ r, (P r).OrdConnected) ∧
      (Set.univ ⊆ ⋃ r, P r) ∧ (∀ r₁ r₂, r₁ < r₂ → ∀ x ∈ P r₁, ∀ y ∈ P r₂, x < y) ∧
      (∀ r, IsAffineOn a (P r)) := by rfl
/-- `relu` admits an ordered `2`-interval affine partition of `ℝ` via `(-∞, 0]` and `(0, ∞)`. -/
theorem isOrderedIntervalPartition_relu : IsOrderedIntervalPartition relu 2 := by
  refine ⟨![Set.Iic 0, Set.Ioi 0],
    fun r ↦ by fin_cases r <;> simp [Set.ordConnected_Iic, Set.ordConnected_Ioi],
    fun x _ ↦ by rcases le_or_gt x 0 with hx | hx
                 exacts [Set.mem_iUnion.mpr ⟨0, hx⟩, Set.mem_iUnion.mpr ⟨1, hx⟩],
    fun r₁ r₂ hr x hx y hy ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> simp at hr; exact lt_of_le_of_lt hx hy,
    fun r ↦ by fin_cases r
               · exact ⟨0, fun _ hx ↦ relu_eq_zero_of_nonpos hx⟩
               · exact ⟨AffineMap.id ℝ ℝ, fun _ hx ↦ relu_eq_self_of_nonneg (le_of_lt hx)⟩⟩
section
variable {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
lemma IsIntervalAffinePartition.mono_count {f : ℝ → F} {S : Set ℝ} {M N : ℕ} (hMN : M ≤ N)
    (hM : IsIntervalAffinePartition f S M) : IsIntervalAffinePartition f S N := by
  classical
  rcases hM with ⟨I, hord, hcov, haff⟩
  refine ⟨fun j : Fin N ↦ if h : j.1 < M then I ⟨j.1, h⟩ else ∅,
    fun j ↦ by dsimp only; split_ifs; exacts [hord _, Set.ordConnected_empty], fun x hx ↦ ?_,
    fun j ↦ by dsimp only; split_ifs; · exact haff _
               · rw [Set.inter_empty]; exact isAffineOn_empty f⟩
  rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩, by simpa [i.2] using hi⟩
theorem IsIntervalAffinePartition.comp_affine (B : F →ᵃ[ℝ] G) {f : ℝ → F} {S : Set ℝ} {M : ℕ}
    (hf : IsIntervalAffinePartition f S M) : IsIntervalAffinePartition (B ∘ f) S M :=
  let ⟨I, hord, hcov, haff⟩ := hf; ⟨I, hord, hcov, fun i ↦ (haff i).comp_affineMap_left B⟩
private lemma ordConnected_closure_interior {T : Set ℝ} (hT : T.OrdConnected) (hnt : T.Nontrivial) :
    T ⊆ closure (interior T) := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := hnt
  have hseg : ∀ {x y : ℝ}, x ∈ T → y ∈ T → x ≠ y → x ∈ closure (interior T) := fun hx hy hne ↦ by
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact closure_mono (interior_maximal (Set.Ioo_subset_Icc_self.trans (hT.out hx hy))
        isOpen_Ioo) (by rw [closure_Ioo hxy.ne]; exact ⟨le_rfl, hxy.le⟩)
    · exact closure_mono (interior_maximal (Set.Ioo_subset_Icc_self.trans (hT.out hy hx))
        isOpen_Ioo) (by rw [closure_Ioo hyx.ne]; exact ⟨hyx.le, le_rfl⟩)
  intro z hz; by_cases hzp : z = p₁
  · subst hzp; exact hseg hz hp₂ hpne
  · exact hseg hz hp₁ hzp
/-- On any order-connected domain `S : Set ℝ`, an `M`-piece interval affine partition induces
an `M`-piece subspace-open affine cover. -/
theorem IsIntervalAffinePartition.toIsAffineCover {f : ℝ → F} {S : Set ℝ} (hS : S.OrdConnected)
    {M : ℕ} (hpart : IsIntervalAffinePartition f S M) : IsAffineCover f S M := by
  classical
  rcases hpart with ⟨I, hord, hcov, haff⟩; by_cases hsub : S.Subsingleton
  · rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact (isAffineCover_empty f).mono_count (Nat.zero_le M)
    · rcases Set.mem_iUnion.mp (hcov hx₀) with ⟨i₀, _⟩
      exact (isAffineCover_of_isAffineOn (f := f) (isAffineOn_subsingleton hsub)).mono_count
        (by have := i₀.2; omega)
  · set U : Set ℝ := interior S
    have hU_ord : U.OrdConnected := ⟨fun y₁ hy₁ y₂ hy₂ z hz ↦ by
      rcases eq_or_lt_of_le hz.1 with rfl | h1z; · exact hy₁
      rcases eq_or_lt_of_le hz.2 with rfl | hz2; · exact hy₂
      exact interior_maximal (Set.Ioo_subset_Icc_self.trans
        (hS.out (interior_subset hy₁) (interior_subset hy₂))) isOpen_Ioo ⟨h1z, hz2⟩⟩
    refine ⟨fun i ↦ interior (U ∩ I i), fun _ ↦ isOpen_interior, ?_, fun i ↦
      (haff i).mono (Set.inter_subset_inter_right S (interior_subset.trans Set.inter_subset_right))⟩
    have hU_cov : U ⊆ ⋃ i, closure (S ∩ interior (U ∩ I i)) := by
      intro u hu; by_contra hnot
      have hopenW : IsOpen (U ∩ (⋃ i : Fin M, closure (S ∩ interior (U ∩ I i)))ᶜ) :=
        isOpen_interior.inter (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure).isOpen_compl
      rcases Metric.isOpen_iff.mp hopenW u ⟨hu, hnot⟩ with ⟨ε, hε, hball⟩
      have hsub_fin : Set.Ioo (u - ε) (u + ε) ⊆
          ⋃ i : Fin M, if (U ∩ I i).Nontrivial then ∅ else U ∩ I i := fun y hy ↦ by
        have hy1 : u - ε < y := hy.1; have hy2 : y < u + ε := hy.2
        have hyW := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                              exact ⟨by linarith, by linarith⟩)
        rcases Set.mem_iUnion.mp (hcov (interior_subset hyW.1)) with ⟨i, hi⟩
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩; split_ifs with hnt
        · exfalso; apply hyW.2; refine Set.mem_iUnion.mpr ⟨i, ?_⟩
          rw [Set.inter_eq_right.mpr
            (interior_subset.trans (Set.inter_subset_left.trans interior_subset))]
          exact ordConnected_closure_interior (hU_ord.inter (hord i)) hnt ⟨hyW.1, hi⟩
        · exact ⟨hyW.1, hi⟩
      refine (Set.Ioo_infinite (show u - ε < u + ε by linarith))
        ((Set.finite_iUnion fun i ↦ ?_).subset hsub_fin)
      split_ifs with hnt
      · exact Set.finite_empty
      · rw [Set.not_nontrivial_iff] at hnt; exact hnt.finite
    exact (ordConnected_closure_interior hS (Set.not_subsingleton_iff.mp hsub)).trans
      (closure_subset_iUnion_closure hU_cov)
end
private lemma ordConnected_preimage_affineMap_real (A : ℝ →ᵃ[ℝ] ℝ) {T : Set ℝ}
    (hT : T.OrdConnected) : (A ⁻¹' T).OrdConnected := by
  refine ⟨fun x₁ hx₁ x₂ hx₂ z hz ↦ ?_⟩
  have hf := affineMap_real_apply A; simp only [smul_eq_mul] at hf
  rcases le_total 0 (A.linear 1) with hc | hc
  · exact hT.out hx₁ hx₂
      ⟨by rw [hf x₁, hf z]; nlinarith [hz.1], by rw [hf z, hf x₂]; nlinarith [hz.2]⟩
  · exact hT.out hx₂ hx₁
      ⟨by rw [hf x₂, hf z]; nlinarith [hz.2], by rw [hf z, hf x₁]; nlinarith [hz.1]⟩
private lemma sum_natAbs_diff_le_of_monotone {k p : ℕ} (hk : 0 < k) (v : ℕ → ℕ)
    (hv_lt : ∀ s < k, v s < p) (hmon : MonotoneOn v {s | s < k} ∨ AntitoneOn v {s | s < k}) :
    (∑ s ∈ Finset.range (k - 1), Int.natAbs ((v (s + 1) : ℤ) - (v s : ℤ))) ≤ p - 1 := by
  rcases hmon with hinc | hdec
  · have hcast : ((∑ s ∈ Finset.range (k - 1), Int.natAbs ((v (s + 1) : ℤ) - (v s : ℤ)) : ℕ) : ℤ) =
        ∑ s ∈ Finset.range (k - 1), ((v (s + 1) : ℤ) - (v s : ℤ)) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_range] at hs
      have := hinc (show s < k by omega) (show s + 1 < k by omega) (by omega)
      exact Int.ofNat_natAbs_of_nonneg (by omega)
    rw [Finset.sum_range_sub (fun s ↦ (v s : ℤ))] at hcast
    have := hv_lt (k - 1) (by omega); exact Int.ofNat_le.mp (by rw [hcast]; omega)
  · have hcast : ((∑ s ∈ Finset.range (k - 1), Int.natAbs ((v (s + 1) : ℤ) - (v s : ℤ)) : ℕ) : ℤ) =
        ∑ s ∈ Finset.range (k - 1), ((v s : ℤ) - (v (s + 1) : ℤ)) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_range] at hs
      have := hdec (show s < k by omega) (show s + 1 < k by omega) (by omega)
      rw [← Int.natAbs_neg, neg_sub]; exact Int.ofNat_natAbs_of_nonneg (by omega)
    rw [Finset.sum_range_sub' (fun s ↦ (v s : ℤ))] at hcast
    have := hv_lt 0 hk; exact Int.ofNat_le.mp (by rw [hcast]; omega)
private lemma ncard_image_monotone_fin_tuple {d p : ℕ} (T : Set ℝ) (φ : ℝ → (Fin d → Fin p))
    (hmon : ∀ j : Fin d, MonotoneOn (fun t ↦ φ t j) T ∨ AntitoneOn (fun t ↦ φ t j) T) :
    (φ '' T).ncard ≤ 1 + d * (p - 1) := by
  classical
  have hfin : (φ '' T).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card']; set F := (φ '' T).toFinset; set k := F.card
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · omega
  · choose g hgT hgφ using fun v : F ↦ Set.mem_toFinset.mp v.2
    set X : Finset ℝ := F.attach.image g; have hXcard : X.card = k := by
      rw [Finset.card_image_of_injOn fun v₁ _ v₂ _ heq ↦
        Subtype.ext (by rw [← hgφ v₁, ← hgφ v₂, heq]), Finset.card_attach]
    let e : Fin k ↪o ℝ := X.orderEmbOfFin hXcard
    have he_mem : ∀ s : Fin k, ∃ v : F, g v = e s ∧ φ (e s) = v.1 := fun s ↦ by
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem X hXcard s) with ⟨v, _, hv⟩
      exact ⟨v, hv, hv ▸ hgφ v⟩
    let v : Fin d → ℕ → ℕ := fun j s ↦ if h : s < k then (φ (e ⟨s, h⟩) j).1 else 0
    have hstep_sum : k - 1 ≤ ∑ s ∈ Finset.range (k - 1), ∑ j : Fin d,
        Int.natAbs ((v j (s + 1) : ℤ) - (v j s : ℤ)) := by
      calc k - 1 = ∑ _ ∈ Finset.range (k - 1), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun s hs ↦ by
          rw [Finset.mem_range] at hs; have hs0 : s < k := by omega
          have hs1 : s + 1 < k := by omega
          have hne : φ (e ⟨s, hs0⟩) ≠ φ (e ⟨s + 1, hs1⟩) := fun heq ↦ by
            obtain ⟨v₁, hv₁, hφ₁⟩ := he_mem ⟨s, hs0⟩; obtain ⟨v₂, hv₂, hφ₂⟩ := he_mem ⟨s + 1, hs1⟩
            have he_eq : e ⟨s, hs0⟩ = e ⟨s + 1, hs1⟩ :=
              hv₁.symm.trans ((congrArg g (Subtype.ext (hφ₁.symm.trans (heq.trans hφ₂)))).trans hv₂)
            have h0 := congrArg Fin.val (e.injective he_eq); dsimp only at h0; omega
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
          have hjval : (v j (s + 1) : ℤ) - (v j s : ℤ) ≠ 0 := by
            simp only [v, hs1, hs0, ↓reduceDIte]; intro h0; exact hj (Fin.ext (by omega))
          exact le_trans (Int.natAbs_pos.mpr hjval) (Finset.single_le_sum
            (f := fun j : Fin d ↦ Int.natAbs ((v j (s + 1) : ℤ) - (v j s : ℤ)))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    rw [Finset.sum_comm] at hstep_sum; have hcoord : ∀ j : Fin d,
        (∑ s ∈ Finset.range (k - 1), Int.natAbs ((v j (s + 1) : ℤ) - (v j s : ℤ))) ≤ p - 1 := by
      intro j; refine sum_natAbs_diff_le_of_monotone hkpos (v j)
        (fun s hs ↦ by simp only [v, hs, ↓reduceDIte]; exact (φ (e ⟨s, hs⟩) j).2) ?_
      have harg : ∀ {s₁ s₂ : ℕ} (hs₁ : s₁ < k) (hs₂ : s₂ < k), s₁ ≤ s₂ →
          e ⟨s₁, hs₁⟩ ≤ e ⟨s₂, hs₂⟩ := fun hs₁ hs₂ h12 ↦ e.monotone (Fin.mk_le_mk.mpr h12)
      rcases hmon j with h | h
      · exact Or.inl fun s₁ hs₁ s₂ hs₂ h12 ↦ by
          simp only [v, show s₁ < k from hs₁, show s₂ < k from hs₂, ↓reduceDIte]
          exact h ((he_mem ⟨s₁, hs₁⟩).choose_spec.1 ▸ hgT _)
            ((he_mem ⟨s₂, hs₂⟩).choose_spec.1 ▸ hgT _) (harg hs₁ hs₂ h12)
      · exact Or.inr fun s₁ hs₁ s₂ hs₂ h12 ↦ by
          simp only [v, show s₁ < k from hs₁, show s₂ < k from hs₂, ↓reduceDIte]
          exact h ((he_mem ⟨s₁, hs₁⟩).choose_spec.1 ▸ hgT _)
            ((he_mem ⟨s₂, hs₂⟩).choose_spec.1 ▸ hgT _) (harg hs₁ hs₂ h12)
    have htot : k - 1 ≤ d * (p - 1) :=
      (le_trans hstep_sum (Finset.sum_le_sum fun j _ ↦ hcoord j)).trans (by simp)
    omega
/-- Common-refinement bound (Telgarsky 2015): refining an `M`-piece interval affine partition
of `g : ℝ → (Fin d → ℝ)` (`1 ≤ d`) through an activation `a : ℝ → ℝ` with an ordered
`p`-interval partition (`1 ≤ p`) yields an `M * (p * d)`-piece interval affine partition. -/
theorem IsIntervalAffinePartition.refine_multidimAct {d p M : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    {g : ℝ → (Fin d → ℝ)} {S : Set ℝ} (hg : IsIntervalAffinePartition g S M)
    {a : ℝ → ℝ} (ha : IsOrderedIntervalPartition a p) :
    IsIntervalAffinePartition (fun t ↦ multidimAct a (g t)) S (M * (p * d)) := by
  classical
  rcases hg with ⟨I, hIord, hIcov, hIaff⟩; rcases ha with ⟨P, hPord, hPcov, hPlt, hPaff⟩
  choose B hB using hPaff; let Q := 1 + d * (p - 1); have hQle : Q ≤ p * d := by
    have : d + d * (p - 1) = d * p := by rw [← mul_one_add, Nat.add_sub_cancel' hp]
    rw [Nat.mul_comm p d]; omega
  have href_single : ∀ i : Fin M, ∃ J : Fin Q → Set ℝ, (∀ q, (J q).OrdConnected) ∧
      I i ⊆ ⋃ q, J q ∧ ∀ q, IsAffineOn (fun t ↦ multidimAct a (g t)) (S ∩ J q) := by
    intro i; rcases hIaff i with ⟨Avec, hAvec⟩
    let A : Fin d → (ℝ →ᵃ[ℝ] ℝ) := fun j ↦ (AffineMap.proj j).comp Avec
    let cell : (Fin d → Fin p) → Set ℝ := fun σ ↦ I i ∩ ⋂ j : Fin d, A j ⁻¹' P (σ j)
    have hcell_ord : ∀ σ, (cell σ).OrdConnected := fun σ ↦ (hIord i).inter
      (Set.ordConnected_iInter fun j ↦ ordConnected_preimage_affineMap_real (A j) (hPord (σ j)))
    have hcell_aff : ∀ σ, IsAffineOn (fun t ↦ multidimAct a (g t)) (S ∩ cell σ) := fun σ ↦
      ⟨AffineMap.pi fun j ↦ (B (σ j)).comp (A j), fun t ht ↦ by
        ext j; have hmemP : Avec t j ∈ P (σ j) := Set.mem_iInter.mp ht.2.2 j
        simp only [multidimAct_apply, AffineMap.pi_apply, AffineMap.comp_apply,
          AffineMap.proj_apply, A]
        rw [congrFun (hAvec ⟨ht.1, ht.2.1⟩) j, hB (σ j) hmemP]⟩
    have hex_r : ∀ (t : ℝ) (j : Fin d), ∃ r : Fin p, A j t ∈ P r := fun t j ↦
      Set.mem_iUnion.mp (hPcov (Set.mem_univ (A j t)))
    let φ : ℝ → (Fin d → Fin p) := fun t j ↦ Classical.choose (hex_r t j)
    have hφ_mem : ∀ t (j : Fin d), A j t ∈ P (φ t j) := fun t j ↦ Classical.choose_spec (hex_r t j)
    have hφ_mon : ∀ j : Fin d,
        MonotoneOn (fun t ↦ φ t j) (I i) ∨ AntitoneOn (fun t ↦ φ t j) (I i) := fun j ↦ by
      have hf := affineMap_real_apply (A j); simp only [smul_eq_mul] at hf
      rcases le_total 0 ((A j).linear 1) with hc | hc
      · left; intro t₁ _ t₂ _ ht12; by_contra hlt; rw [not_le] at hlt
        have hAlt := hPlt _ _ hlt _ (hφ_mem t₂ j) _ (hφ_mem t₁ j)
        rw [hf t₁, hf t₂] at hAlt; nlinarith [ht12]
      · right; intro t₁ _ t₂ _ ht12; by_contra hlt; rw [not_le] at hlt
        have hAlt := hPlt _ _ hlt _ (hφ_mem t₁ j) _ (hφ_mem t₂ j)
        rw [hf t₁, hf t₂] at hAlt; nlinarith [ht12]
    have hfin_im : (φ '' I i).Finite := Set.toFinite _; set F := hfin_im.toFinset
    have hFcard : F.card ≤ Q := by
      rw [← Set.ncard_coe_finset F, Set.Finite.coe_toFinset]
      exact ncard_image_monotone_fin_tuple (I i) φ hφ_mon
    let emb : Fin F.card → (Fin d → Fin p) := fun r ↦ (F.equivFin.symm r).1
    refine ⟨fun q : Fin Q ↦ if h : q.1 < F.card then cell (emb ⟨q.1, h⟩) else ∅,
      fun q ↦ by dsimp only; split_ifs; exacts [hcell_ord _, Set.ordConnected_empty],
      fun t ht ↦ ?_, fun q ↦ by
        dsimp only; split_ifs; · exact hcell_aff _
        · rw [Set.inter_empty]; exact isAffineOn_empty _⟩
    let idxF : Fin F.card := F.equivFin ⟨φ t, hfin_im.mem_toFinset.mpr ⟨t, ht, rfl⟩⟩
    refine Set.mem_iUnion.mpr ⟨⟨idxF.1, Nat.lt_of_lt_of_le idxF.2 hFcard⟩, ?_⟩
    dsimp only; simp only [idxF.2, ↓reduceDIte, emb, Fin.eta]; dsimp only [idxF]
    rw [Equiv.symm_apply_apply]; exact ⟨ht, Set.mem_iInter.mpr fun j ↦ hφ_mem t j⟩
  choose J hJord hJcov hJaff using href_single
  refine (IsIntervalAffinePartition.mono_count (Nat.mul_le_mul_left M hQle)
    ⟨fun idx : Fin (M * Q) ↦ J (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2,
      fun idx ↦ hJord _ _, fun t ht ↦ ?_, fun idx ↦ hJaff _ _⟩)
  rcases Set.mem_iUnion.mp (hIcov ht) with ⟨i, hi⟩
  rcases Set.mem_iUnion.mp (hJcov i hi) with ⟨q, hq⟩
  exact Set.mem_iUnion.mpr ⟨finProdFinEquiv (i, q), by simpa using hq⟩
private noncomputable def prefixConstRealize (Φ : ANN) (hin : Φ.inDim = 1) (a : ℝ → ℝ)
    (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ Φ.length) (t : ℝ) : Fin (Φ.dimAt j) → ℝ :=
  (Φ.prefix j).realizeAt a ((ANN.inDim_prefix Φ j).trans hin)
    (ANN.outDim_prefix Φ hj₁ hj₂) (fun _ ↦ t)
private lemma isIntervalAffinePartition_prefix_realize (Φ : ANN) (hin : Φ.inDim = 1)
    {a : ℝ → ℝ} {p : ℕ} (hp : 1 ≤ p) (ha : IsOrderedIntervalPartition a p)
    (hpos : ∀ k, 1 ≤ k → k < Φ.length → 1 ≤ Φ.dimAt k) (S : Set ℝ) :
    ∀ j (hj₁ : 1 ≤ j) (hj₂ : j ≤ Φ.length),
      IsIntervalAffinePartition (prefixConstRealize Φ hin a j hj₁ hj₂) S
        (∏ k ∈ Finset.Ico 1 j, (p * Φ.dimAt k))
  | 0, hj₁, _ => by omega
  | 1, _, hj₂ => by
    simp only [Finset.Ico_self, Finset.prod_empty]
    refine ⟨fun _ ↦ Set.univ, fun _ ↦ Set.ordConnected_univ,
      fun t _ ↦ Set.mem_iUnion.mpr ⟨0, Set.mem_univ t⟩, fun _ ↦ ?_⟩
    have heq : prefixConstRealize Φ hin a 1 le_rfl Φ.one_le_length =
        (affineLayerMap (Φ.layerAt 0)).comp (castVecMap hin.symm) ∘
          (fun t : ℝ ↦ fun _ : Fin 1 ↦ t) := by
      funext t; have h1 := ANN.prefix_one_realize Φ a (castVec hin (fun _ ↦ t))
      dsimp only [prefixConstRealize] at h1 ⊢; simp only [ANN.realizeAt_def] at h1 ⊢
      rw [castVec_castVec] at h1; rw [h1]; rfl
    rw [heq]; exact (isAffineOn_affineMap _ _).comp
      (isAffineOn_affineMap (AffineMap.pi fun _ : Fin 1 ↦ AffineMap.id ℝ ℝ) (S ∩ Set.univ))
      (Set.mapsTo_univ _ _)
  | j + 2, _, hj₂ => by
    have href := (isIntervalAffinePartition_prefix_realize Φ hin hp ha hpos S (j + 1) (by omega)
      (Nat.le_of_succ_le hj₂)).refine_multidimAct (hpos (j + 1) (by omega) hj₂) hp ha
    have hIco : Finset.Ico 1 (j + 2) = insert (j + 1) (Finset.Ico 1 (j + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.prod_insert (by simp), mul_comm]
    have hstep : prefixConstRealize Φ hin a (j + 2) (by omega) hj₂ =
        affineLayerMap (Φ.layerAt (j + 1)) ∘ (fun t ↦ multidimAct a
          (prefixConstRealize Φ hin a (j + 1) (by omega) (Nat.le_of_succ_le hj₂) t)) := by
      funext t; have h2 := ANN.prefix_succ_realize Φ a (by omega) hj₂ (castVec hin (fun _ ↦ t))
      dsimp only [prefixConstRealize] at h2 ⊢; simp only [ANN.realizeAt_def] at h2 ⊢
      rw [castVec_castVec, castVec_castVec] at h2; rw [h2]; rfl
    rw [hstep]; exact href.comp_affine (affineLayerMap (Φ.layerAt (j + 1)))
private lemma isIntervalAffinePartition_realize_of_ordered (Φ : ANN) (hin : Φ.inDim = 1)
    {a : ℝ → ℝ} {p : ℕ} (hp : 1 ≤ p) (ha : IsOrderedIntervalPartition a p)
    (hpos : ∀ k, 1 ≤ k → k < Φ.length → 1 ≤ Φ.dimAt k) (S : Set ℝ) :
    IsIntervalAffinePartition (fun t ↦ Φ.realizeAt a hin rfl (fun _ ↦ t)) S
      (∏ k ∈ Finset.Ico 1 Φ.length, (p * Φ.dimAt k)) := by
  have hfull := isIntervalAffinePartition_prefix_realize Φ hin hp ha hpos S Φ.length
    Φ.one_le_length le_rfl
  have hfull_eq : prefixConstRealize Φ hin a Φ.length Φ.one_le_length le_rfl =
      castVec Φ.dimAt_length ∘ (fun t : ℝ ↦ Φ.realizeAt a hin rfl (fun _ ↦ t)) := by
    funext t; dsimp only [prefixConstRealize, Function.comp_apply]
    simp only [ANN.realizeAt_def, castVec_rfl]
    generalize_proofs hp1 hp2; revert hp1 hp2; rw [ANN.prefix_length]; intro hp1 hp2; rfl
  rw [hfull_eq] at hfull
  have hinv : (fun t : ℝ ↦ Φ.realizeAt a hin rfl (fun _ ↦ t)) = castVecMap Φ.dimAt_length ∘
      (castVec Φ.dimAt_length ∘ (fun t : ℝ ↦ Φ.realizeAt a hin rfl (fun _ ↦ t))) := rfl
  rw [hinv]; exact hfull.comp_affine (castVecMap Φ.dimAt_length)
private lemma Icc_inter_open_subset_closure_Ioo {a b : ℝ} (hab : a < b) {V : Set ℝ}
    (hV : IsOpen V) : Set.Icc a b ∩ V ⊆ closure (Set.Ioo a b ∩ V) := by
  rw [Set.inter_comm, ← closure_Ioo hab.ne, Set.inter_comm (Set.Ioo a b)]; exact hV.inter_closure
namespace ANN
/-- Telgarsky product upper bound on affine pieces of a 1D-input ANN realization along any
order-connected domain `S : Set ℝ`. -/
theorem affinePieceCount_realize_le_prod (Φ : ANN) (hin : Φ.inDim = 1) {a : ℝ → ℝ} {p : ℕ}
    (hp : 1 ≤ p) (ha : IsOrderedIntervalPartition a p)
    (hpos : ∀ k, 1 ≤ k → k < Φ.length → 1 ≤ Φ.dimAt k) {S : Set ℝ} (hS : S.OrdConnected) :
    affinePieceCount (fun t ↦ Φ.realizeAt a hin rfl (fun _ ↦ t)) S ≤
      ∏ k ∈ Finset.Ico 1 Φ.length, (p * Φ.dimAt k) := affinePieceCount_le
    ((isIntervalAffinePartition_realize_of_ordered Φ hin hp ha hpos S).toIsAffineCover hS)
/-- Telgarsky `(p * N)^(L - 1)` upper bound on affine pieces for a 1D-input ANN with hidden
widths bounded by `N`. -/
theorem affinePieceCount_realize_le_telgarsky (Φ : ANN) (hin : Φ.inDim = 1) {a : ℝ → ℝ} {p N : ℕ}
    (hp : 1 ≤ p) (ha : IsOrderedIntervalPartition a p)
    (hpos : ∀ k, 1 ≤ k → k < Φ.length → 1 ≤ Φ.dimAt k)
    (hwidth : Φ.maxHiddenWidth ≤ N) {S : Set ℝ} (hS : S.OrdConnected) :
    affinePieceCount (fun t ↦ Φ.realizeAt a hin rfl (fun _ ↦ t)) S ≤
      (p * N) ^ (Φ.length - 1) := by
  refine (affinePieceCount_realize_le_prod Φ hin hp ha hpos hS).trans ?_
  calc ∏ k ∈ Finset.Ico 1 Φ.length, (p * Φ.dimAt k)
        ≤ ∏ _ ∈ Finset.Ico 1 Φ.length, (p * N) := Finset.prod_le_prod fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            exact Nat.mul_le_mul_left p ((Φ.dimAt_le_maxHiddenWidth hk.1 hk.2).trans hwidth)
    _ = (p * N) ^ (Φ.length - 1) := by simp [Nat.card_Ico]
/-- Every ANN realization under `relu` composed with an affine curve `Γ` is piecewise affine on
any order-connected domain `S : Set ℝ`. -/
theorem isPiecewiseAffineOn_realize_relu_comp_affine (Φ : ANN)
    (Γ : ℝ →ᵃ[ℝ] (Fin Φ.inDim → ℝ)) (hpos : ∀ k, 1 ≤ k → k < Φ.length → 1 ≤ Φ.dimAt k)
    {S : Set ℝ} (hS : S.OrdConnected) : IsPiecewiseAffineOn (Φ.realize relu ∘ Γ) S := by
  let L₀ : AffineLayer 1 Φ.inDim := { weight := Matrix.of fun i _ ↦ Γ.linear 1 i, bias := Γ 0 }
  have h0 : Φ.inDim = (affineANN L₀.weight L₀.bias).outDim :=
    (outDim_affineANN L₀.weight L₀.bias).symm
  let Ψ : ANN := Φ.comp (affineANN L₀.weight L₀.bias) h0
  have hΨ_eq : (fun t : ℝ ↦ Ψ.realizeAt relu rfl rfl (fun _ ↦ t)) = Φ.realize relu ∘ Γ := by
    funext t; dsimp only [Function.comp_apply]; simp only [ANN.realizeAt_def, castVec_rfl]
    refine (ANN.realize_comp Φ (affineANN L₀.weight L₀.bias) h0 relu (fun _ ↦ t)).trans ?_
    congr 1; refine (congrArg (castVec h0) (realize_affineANN L₀.weight L₀.bias relu _)).trans ?_
    ext j; have hΓt := affineMap_real_apply Γ t
    simp [L₀, Matrix.mulVec, dotProduct, hΓt, mul_comm, add_comm]
  rw [← hΨ_eq]; refine ⟨_, (isIntervalAffinePartition_realize_of_ordered Ψ rfl (by decide : 1 ≤ 2)
    isOrderedIntervalPartition_relu (fun k hk₁ hk₂ ↦ ?_) S).toIsAffineCover hS⟩
  have hlenΨ : Ψ.length = Φ.length := by
    rw [ANN.length_comp Φ (affineANN L₀.weight L₀.bias) h0, length_affineANN]; omega
  rw [hlenΨ] at hk₂; have hdimΨ : Ψ.dimAt k = Φ.dimAt k := by
    rw [ANN.dimAt_comp Φ (affineANN L₀.weight L₀.bias) h0 k]
    simp only [length_affineANN, Nat.not_lt_of_ge hk₁, ↓reduceIte, Nat.add_sub_cancel]
  exact hdimΨ ▸ hpos k hk₁ hk₂
/-- Suffix-splitting linear-region bound along an affine line `Γ : ℝ →ᵃ[ℝ] ℝ^{inDim}`:
for any split layer `1 ≤ j' < Φ.length`, the ReLU affine piece count on `[a, b]` is at most
the prefix piece count times `(2 * N)^(Φ.length - j')`. -/
theorem affinePieceCount_realize_line_le_suffix (Φ : ANN) (Γ : ℝ →ᵃ[ℝ] (Fin Φ.inDim → ℝ))
    (a b : ℝ) {j' N : ℕ} (hj₁ : 1 ≤ j') (hj₂ : j' < Φ.length)
    (hpos : ∀ k, 1 ≤ k → k < Φ.length → 1 ≤ Φ.dimAt k) (hwidth : Φ.maxHiddenWidth ≤ N) :
    affinePieceCount (Φ.realize relu ∘ Γ) (Set.Icc a b) ≤
      affinePieceCount ((Φ.prefix j').realize relu ∘ castVec (inDim_prefix Φ j') ∘ Γ)
        (Set.Icc a b) * (2 * N) ^ (Φ.length - j') := by
  by_cases hab : a ≤ b
  · let Γ' : ℝ →ᵃ[ℝ] (Fin (Φ.prefix j').inDim → ℝ) := (castVecMap (inDim_prefix Φ j').symm).comp Γ
    have hpref_pwa : IsPiecewiseAffineOn ((Φ.prefix j').realize relu ∘ Γ') (Set.Icc a b) := by
      refine isPiecewiseAffineOn_realize_relu_comp_affine (Φ.prefix j') Γ' (fun k hk₁ hk₂ ↦ ?_)
        Set.ordConnected_Icc
      rw [length_prefix Φ hj₁ hj₂.le] at hk₂; rw [dimAt_prefix Φ hj₁ hj₂.le (by omega)]
      exact hpos k hk₁ (by omega)
    set P₀ := affinePieceCount ((Φ.prefix j').realize relu ∘ Γ') (Set.Icc a b) with hP₀_def
    rcases (hP₀_def ▸ isAffineCover_affinePieceCount hpref_pwa) with ⟨V, hVopen, hVcov, hVaff⟩
    have hN_pos : 1 ≤ N :=
      le_trans (hpos j' hj₁ hj₂) ((Φ.dimAt_le_maxHiddenWidth hj₁ hj₂).trans hwidth)
    set M := (2 * N) ^ (Φ.length - j'); have hMpos : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · have hle1 : affinePieceCount (Φ.realize relu ∘ Γ) (Set.Icc a a) ≤ 1 := affinePieceCount_le
        (isAffineCover_of_isAffineOn (isAffineOn_subsingleton (Set.subsingleton_Icc_of_ge le_rfl)))
      have hP₀pos : 1 ≤ P₀ := by
        by_contra h0; have hemp := isAffineCover_zero_iff.mp
          ((show P₀ = 0 by omega) ▸ hP₀_def ▸ isAffineCover_affinePieceCount hpref_pwa)
        exact Set.nonempty_Icc.mpr le_rfl |>.ne_empty hemp
      exact hle1.trans ((by decide : 1 ≤ 1 * 1).trans (Nat.mul_le_mul hP₀pos hMpos))
    · choose A hA using hVaff
      have hsuf_cover : ∀ i : Fin P₀,
          ∃ W : Fin M → Set ℝ, (∀ r, IsOpen (W r)) ∧ (Set.univ ⊆ ⋃ r, closure (W r)) ∧
            ∀ r, IsAffineOn (Φ.realize relu ∘ Γ) (Set.Icc a b ∩ (V i ∩ W r)) := by
        intro i; have hdim : (Φ.prefix j').outDim = (Φ.suffix j').inDim :=
          (outDim_prefix Φ hj₁ hj₂.le).trans (inDim_suffix Φ hj₂).symm
        let Ai' : ℝ →ᵃ[ℝ] (Fin (Φ.suffix j').inDim → ℝ) := (castVecMap hdim).comp (A i)
        let Li : AffineLayer 1 (Φ.suffix j').inDim :=
          { weight := Matrix.of fun k _ ↦ Ai'.linear 1 k, bias := Ai' 0 }
        let Ψi : ANN := ⟨1, Φ.outDim, ANNChain.cons Li (Φ.suffix j').chain⟩
        have hΨi_len : Ψi.length = Φ.length - j' + 1 := by
          change (Φ.suffix j').length + 1 = Φ.length - j' + 1; rw [length_suffix Φ hj₂]
        have hΨi_pos : ∀ k, 1 ≤ k → k < Ψi.length → 1 ≤ Ψi.dimAt k := fun k hk₁ hk₂ ↦ by
          rw [hΨi_len] at hk₂; rcases k with _ | k'; · omega
          · change 1 ≤ (Φ.suffix j').dimAt k'; rw [dimAt_suffix Φ hj₂ (by omega)]
            exact hpos (j' + k') (by omega) (by omega)
        have hΨi_width : Ψi.maxHiddenWidth ≤ N := by
          rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂; rw [hΨi_len] at hk₂
          rcases k with _ | k'; · omega
          · change (Φ.suffix j').dimAt k' ≤ N; rw [dimAt_suffix Φ hj₂ (by omega)]
            exact (Φ.dimAt_le_maxHiddenWidth (by omega) (by omega)).trans hwidth
        have hΨi_count := affinePieceCount_realize_le_telgarsky Ψi rfl (by decide : 1 ≤ 2)
          isOrderedIntervalPartition_relu hΨi_pos hΨi_width Set.ordConnected_univ
        rw [hΨi_len, Nat.add_sub_cancel] at hΨi_count; have hΨi_pwa : IsPiecewiseAffineOn
            (fun t : ℝ ↦ Ψi.realizeAt relu rfl rfl (fun _ ↦ t)) Set.univ :=
          ⟨_, (isIntervalAffinePartition_realize_of_ordered Ψi rfl (by decide : 1 ≤ 2)
            isOrderedIntervalPartition_relu hΨi_pos Set.univ).toIsAffineCover Set.ordConnected_univ⟩
        rcases (isAffineCover_affinePieceCount hΨi_pwa).mono_count hΨi_count with
          ⟨W, hWopen, hWcov, hWaff⟩
        refine ⟨W, hWopen, fun t ht ↦ ?_, fun r ↦ ?_⟩
        · rcases Set.mem_iUnion.mp (hWcov ht) with ⟨r, hr⟩
          exact Set.mem_iUnion.mpr ⟨r, by simpa using hr⟩
        · refine IsAffineOn.congr (fun t ht ↦ ?_) ((hWaff r).mono fun t ht ↦
            show t ∈ Set.univ ∩ W r from
              ⟨Set.mem_univ t, Set.inter_subset_right (Set.inter_subset_right ht)⟩)
          have hAi : Li.eval (fun _ ↦ t) = castVec hdim.symm (A i t) := by
            ext k; have hAt := affineMap_real_apply Ai' t
            have hAi'_eval : Ai' t = castVec hdim.symm (A i t) := rfl
            rw [← hAi'_eval]; simp [Li, Matrix.mulVec, dotProduct, hAt, add_comm, mul_comm]
          simp only [ANN.realizeAt_def, castVec_rfl] at *
          change (Φ.suffix j').realize relu (multidimAct relu (Li.eval (fun _ ↦ t))) =
            Φ.realize relu (Γ t)
          rw [hAi, realize_eq_suffix_comp_prefix Φ relu hj₁ hj₂ (Γ t)]
          simp only [ANN.realizeAt_def, castVec_multidimAct, castVec_castVec]
          have hΓ'eq : Γ' t = castVec (inDim_prefix Φ j') (Γ t) := funext fun _ ↦ rfl
          have hAi_eq : (A i) t = ((Φ.prefix j').realize relu ∘ Γ') t := (hA i ⟨ht.1, ht.2.1⟩).symm
          rw [hAi_eq, Function.comp_apply, hΓ'eq]; rfl
      choose W hWopen hWcov hWaff using hsuf_cover
      have hcov_prod : IsAffineCover (Φ.realize relu ∘ Γ) (Set.Icc a b) (P₀ * M) :=
        ⟨fun idx ↦ V (finProdFinEquiv.symm idx).1 ∩
            W (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2,
          fun idx ↦ (hVopen _).inter (hWopen _ _), fun t ht ↦ ?_, fun idx ↦ hWaff _ _⟩
      · exact affinePieceCount_le hcov_prod
      · rcases Set.mem_iUnion.mp (hVcov ht) with ⟨i, hi⟩
        have hIoo_sub : Set.Ioo a b ∩ V i ⊆ ⋃ r : Fin M, closure (Set.Icc a b ∩ (V i ∩ W i r)) := by
          intro s hs; rcases Set.mem_iUnion.mp (hWcov i (Set.mem_univ s)) with ⟨r, hr⟩
          exact Set.mem_iUnion.mpr ⟨r,
            closure_mono (s := (Set.Ioo a b ∩ V i) ∩ W i r) (t := Set.Icc a b ∩ (V i ∩ W i r))
            (fun _ h ↦ ⟨⟨h.1.1.1.le, h.1.1.2.le⟩, h.1.2, h.2⟩)
              ((isOpen_Ioo.inter (hVopen i)).inter_closure ⟨hs, hr⟩)⟩
        have hcl_sub : closure (Set.Icc a b ∩ V i) ⊆
            ⋃ r : Fin M, closure (Set.Icc a b ∩ (V i ∩ W i r)) :=
          closure_subset_iUnion_closure (ι := Fin M)
            ((Icc_inter_open_subset_closure_Ioo hab_lt (hVopen i)).trans
              (closure_subset_iUnion_closure hIoo_sub))
        rcases Set.mem_iUnion.mp (hcl_sub hi) with ⟨r, hr⟩
        let idx0 : Fin (P₀ * M) := finProdFinEquiv (i, r)
        have hpair : finProdFinEquiv.symm idx0 = (i, r) := Equiv.symm_apply_apply _ _
        exact Set.mem_iUnion.mpr ⟨idx0, by dsimp only; rw [hpair]; exact hr⟩
  · rw [Set.Icc_eq_empty hab, affinePieceCount_eq_zero_of_empty,
      affinePieceCount_eq_zero_of_empty, zero_mul]
end ANN
end
/-! ### 1D Non-Affine Point Set and Breakpoint Bounds -/
section
private lemma eqOn_Icc_of_Ioo {F : Type*} [TopologicalSpace F] [T2Space F]
    {f g : ℝ → F} {u v : ℝ} (huv : u < v) (hf : ContinuousOn f (Set.Icc u v))
    (hg : ContinuousOn g (Set.Icc u v)) (heq : Set.EqOn f g (Set.Ioo u v)) :
    Set.EqOn f g (Set.Icc u v) := by
  intro x hx; have hnhds : (nhdsWithin x (Set.Ioo u v)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo huv.ne]; exact hx)
  have hle := nhdsWithin_mono x (Set.Ioo_subset_Icc_self (a := u) (b := v))
  exact tendsto_nhds_unique
    ((hf x hx).mono_left hle |>.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq))
    ((hg x hx).mono_left hle)
private lemma ncard_iUnion_fin_le :
    ∀ {n : ℕ} (C : Fin n → Set ℝ), (⋃ i, C i).ncard ≤ ∑ i, (C i).ncard
  | 0, _ => by simp
  | n + 1, C => by
    have hunion : (⋃ i : Fin (n + 1), C i) = C 0 ∪ ⋃ i : Fin n, C i.succ := by
      ext x; simp [Fin.exists_fin_succ]
    rw [hunion, Fin.sum_univ_succ]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_iUnion_fin_le _) _)
private noncomputable def gridPt (a b : ℝ) (T : Finset ℝ) (i : ℕ) : ℝ :=
  if i = 0 then a else if h : i - 1 < T.card then (T.orderEmbOfFin rfl) ⟨i - 1, h⟩ else b
private lemma gridPt_zero (a b : ℝ) (T : Finset ℝ) : gridPt a b T 0 = a := rfl
private lemma gridPt_end (a b : ℝ) (T : Finset ℝ) :
    gridPt a b T (T.card + 1) = b := by simp [gridPt]
private lemma gridPt_lt {a b : ℝ} (hab : a < b) {T : Finset ℝ}
    (hT : ∀ x ∈ T, a < x ∧ x < b) {i : ℕ} (hi : i ≤ T.card) :
    gridPt a b T i < gridPt a b T (i + 1) := by
  cases i with
  | zero =>
    rcases Nat.eq_zero_or_pos T.card with hk0 | hkpos
    · simp [gridPt, hk0, hab]
    · simp only [gridPt, ↓reduceIte, Nat.sub_self, hkpos, ↓reduceDIte]
      exact (hT _ (Finset.orderEmbOfFin_mem T rfl ⟨0, hkpos⟩)).1
  | succ m =>
    by_cases hm : m + 1 < T.card
    · simp only [gridPt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, show m < T.card by omega, hm, ↓reduceDIte]
      exact (T.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
    · have hmk : m < T.card := by omega
      simp only [gridPt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hmk, hm, ↓reduceDIte]
      exact (hT _ (Finset.orderEmbOfFin_mem T rfl ⟨m, hmk⟩)).2
private lemma gridPt_mono {a b : ℝ} (hab : a < b) {T : Finset ℝ}
    (hT : ∀ x ∈ T, a < x ∧ x < b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T.card + 1) :
    gridPt a b T i ≤ gridPt a b T j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (ih (by omega)).trans (le_of_lt (gridPt_lt hab hT (by omega)))
private lemma gridPt_cover {a b : ℝ} {T : Finset ℝ} {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ r : Fin (T.card + 1), x ∈ Set.Icc (gridPt a b T r.1) (gridPt a b T (r.1 + 1)) := by
  have hex : ∀ m ≤ T.card, x ≤ gridPt a b T (m + 1) →
      ∃ r : Fin (T.card + 1), x ∈ Set.Icc (gridPt a b T r.1) (gridPt a b T (r.1 + 1)) := by
    intro m; induction m with
    | zero => intro _ h1; exact ⟨0, ⟨hx.1, h1⟩⟩
    | succ m ih =>
      intro hm h2; rcases le_or_gt x (gridPt a b T (m + 1)) with hle | hgt
      · exact ih (by omega) hle
      · exact ⟨⟨m + 1, by omega⟩, ⟨hgt.le, h2⟩⟩
  exact hex T.card le_rfl (by rw [gridPt_end]; exact hx.2)
private lemma gridPt_not_mem_Ioo {a b : ℝ} (hab : a < b) {T : Finset ℝ}
    (hT : ∀ x ∈ T, a < x ∧ x < b) (r : Fin (T.card + 1)) {x : ℝ} (hxT : x ∈ T) :
    x ∉ Set.Ioo (gridPt a b T r.1) (gridPt a b T (r.1 + 1)) := by
  intro hxIoo; obtain ⟨idx, hidx⟩ := (T.orderIsoOfFin rfl).surjective ⟨x, hxT⟩
  have hx_eq : gridPt a b T (idx.1 + 1) = x := by
    simp only [gridPt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, idx.2, ↓reduceDIte]
    exact congrArg Subtype.val hidx
  rcases le_or_gt (idx.1 + 1) r.1 with hle | hgt
  · linarith [gridPt_mono hab hT hle (by omega), hxIoo.1]
  · linarith [gridPt_mono hab hT (show r.1 + 1 ≤ idx.1 + 1 by omega) (by omega), hxIoo.2]
section
variable {F : Type*} [AddCommGroup F] [Module ℝ F]
/-- `f : ℝ → F` fails to be locally affine on `S : Set ℝ` at `t : ℝ`. -/
def NotLocallyAffineOn (f : ℝ → F) (S : Set ℝ) (t : ℝ) : Prop :=
  ¬ ∃ δ > 0, IsAffineOn f (S ∩ Set.Ioo (t - δ) (t + δ))
@[simp, grind =] lemma notLocallyAffineOn_iff {f : ℝ → F} {S : Set ℝ} {t : ℝ} :
    NotLocallyAffineOn f S t ↔ ¬ ∃ δ > 0, IsAffineOn f (S ∩ Set.Ioo (t - δ) (t + δ)) := by rfl
/-- The set of points in `S : Set ℝ` where `f : ℝ → F` is not locally affine on `S`. -/
def nonAffineSet (f : ℝ → F) (S : Set ℝ) : Set ℝ := {t ∈ S | NotLocallyAffineOn f S t}
@[simp, grind =] lemma mem_nonAffineSet_iff {f : ℝ → F} {S : Set ℝ} {t : ℝ} :
    t ∈ nonAffineSet f S ↔ t ∈ S ∧ NotLocallyAffineOn f S t := by rfl
lemma nonAffineSet_subset (f : ℝ → F) (S : Set ℝ) : nonAffineSet f S ⊆ S := fun _ ht ↦ ht.1
/-- Local-to-global affinity on an open subinterval `(u, v) ⊆ [a, b]` disjoint from
`nonAffineSet f [a, b]`. -/
theorem isAffineOn_Ioo_of_disjoint_nonAffineSet {f : ℝ → F} {a b u v : ℝ} (hau : a ≤ u)
    (hvb : v ≤ b) (hdisj : Disjoint (nonAffineSet f (Set.Icc a b)) (Set.Ioo u v)) :
    IsAffineOn f (Set.Ioo u v) := by
  rcases le_or_gt v u with hvu | huv
  · rw [Set.Ioo_eq_empty_of_le hvu]; exact isAffineOn_empty f
  · set t₀ := (u + v) / 2
    have ht₀ : t₀ ∈ Set.Ioo u v := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have ht₀_loc : ¬ NotLocallyAffineOn f (Set.Icc a b) t₀ := fun h ↦
      Set.disjoint_right.mp hdisj ht₀ ⟨⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩, h⟩
    simp only [notLocallyAffineOn_iff, not_not] at ht₀_loc; obtain ⟨δ₀, hδ₀, A₀, hA₀⟩ := ht₀_loc
    let U₁ : Set ℝ := {t | ∃ δ > 0, Set.EqOn f A₀ (Set.Ioo u v ∩ Set.Ioo (t - δ) (t + δ))}
    let U₂ : Set ℝ :=
      {t ∈ Set.Ioo u v | ¬ ∃ δ > 0, Set.EqOn f A₀ (Set.Ioo u v ∩ Set.Ioo (t - δ) (t + δ))}
    have hU₁ : IsOpen U₁ := by
      rw [Metric.isOpen_iff]; rintro t ⟨δ, hδ, hEq⟩
      refine ⟨δ / 2, half_pos hδ, fun y hy ↦ ⟨δ / 2, half_pos hδ, fun s hs ↦ hEq ⟨hs.1, ?_⟩⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      exact ⟨by linarith [hy.1, hs.2.1], by linarith [hy.2, hs.2.2]⟩
    have hU₂ : IsOpen U₂ := by
      rw [Metric.isOpen_iff]; rintro t ⟨ht, ht_not⟩
      have ht_loc : ¬ NotLocallyAffineOn f (Set.Icc a b) t := fun h ↦
        Set.disjoint_right.mp hdisj ht ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, h⟩
      simp only [notLocallyAffineOn_iff, not_not] at ht_loc; obtain ⟨δ₁, hδ₁, A₁, hA₁⟩ := ht_loc
      set η := min (δ₁ / 2) (min (t - u) (v - t)); have hη1 : η ≤ δ₁ / 2 := min_le_left _ _
      have hη2 : η ≤ t - u := (min_le_right _ _).trans (min_le_left _ _)
      have hη3 : η ≤ v - t := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨η, lt_min (half_pos hδ₁) (lt_min (by linarith [ht.1]) (by linarith [ht.2])),
        fun y hy ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hyIoo : y ∈ Set.Ioo u v := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      refine ⟨hyIoo, fun ⟨δ₂, hδ₂, hEq₂⟩ ↦ ht_not ?_⟩
      set r := min (δ₁ / 2) (min δ₂ (min (y - u) (v - y))); have hr : 0 < r :=
        lt_min (half_pos hδ₁) (lt_min hδ₂ (lt_min (by linarith [hyIoo.1]) (by linarith [hyIoo.2])))
      have hr1 : r ≤ δ₁ / 2 := min_le_left _ _
      have hr2 : r ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
      have hr3 : r ≤ y - u := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hr4 : r ≤ v - y := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hsub_both : ∀ z ∈ Set.Ioo (y - r) (y + r), A₁ z = A₀ z := fun z hz ↦ by
        have hzIoo : z ∈ Set.Ioo u v := ⟨by linarith [hz.1], by linarith [hz.2]⟩
        rw [← hA₁ ⟨⟨by linarith [hzIoo.1], by linarith [hzIoo.2]⟩,
              ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩⟩,
            hEq₂ ⟨hzIoo, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩]
      have hA_eq : A₁ = A₀ := affineMap_real_eq_of_two_ne (x := y - r / 2) (y := y + r / 2)
        (by linarith) (hsub_both _ ⟨by linarith, by linarith⟩)
        (hsub_both _ ⟨by linarith, by linarith⟩)
      refine ⟨δ₁ / 2, half_pos hδ₁, fun s hs ↦ ?_⟩
      rw [hA₁ ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
        ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩, hA_eq]
    have hU₂_empty : Set.Ioo u v ∩ U₂ = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]; intro hne
      obtain ⟨z, _, hz₁, hz₂⟩ := (isConnected_Ioo huv).isPreconnected U₁ U₂ hU₁ hU₂
        (fun x hx ↦ by_cases (fun hx₁ : x ∈ U₁ ↦ Or.inl hx₁) (fun hx₁ ↦ Or.inr ⟨hx, hx₁⟩))
        ⟨t₀, ht₀, ⟨δ₀, hδ₀, fun s hs ↦
          hA₀ ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, hs.2⟩⟩⟩ hne
      exact hz₂.2 hz₁
    refine ⟨A₀, fun t ht ↦ ?_⟩; by_cases htU₁ : t ∈ U₁
    · obtain ⟨δ, hδ, hEq⟩ := htU₁; exact hEq ⟨ht, ⟨by linarith, by linarith⟩⟩
    · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hU₂_empty t ⟨ht, ht, htU₁⟩)
/-- If `nonAffineSet f [a, b]` is contained in a finite set `S : Finset ℝ` (`a ≤ b`), then `f`
has at most `1 + S.card` affine pieces on `[a, b]`. -/
theorem affinePieceCount_le_one_add_card_nonAffineSet (f : ℝ → F) {a b : ℝ} (hab : a ≤ b)
    {S : Finset ℝ} (hsub : nonAffineSet f (Set.Icc a b) ⊆ (S : Set ℝ)) :
    affinePieceCount f (Set.Icc a b) ≤ 1 + S.card := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact (affinePieceCount_le (isAffineCover_of_isAffineOn
      (isAffineOn_subsingleton (Set.subsingleton_Icc_of_ge le_rfl)))).trans
      (Nat.le_add_right 1 S.card)
  · classical
    set T : Finset ℝ := S.filter (fun x ↦ a < x ∧ x < b)
    have hT : ∀ x ∈ T, a < x ∧ x < b := fun _ hx ↦ (Finset.mem_filter.mp hx).2
    have hbounds : ∀ r : Fin (T.card + 1), a ≤ gridPt a b T r.1 ∧ gridPt a b T (r.1 + 1) ≤ b ∧
        Set.Icc a b ∩ Set.Ioo (gridPt a b T r.1) (gridPt a b T (r.1 + 1)) =
          Set.Ioo (gridPt a b T r.1) (gridPt a b T (r.1 + 1)) := fun r ↦ by
      have ha_le : a ≤ gridPt a b T r.1 :=
        gridPt_zero a b T ▸ gridPt_mono hab_lt hT (Nat.zero_le _) (by omega)
      have hb_ge : gridPt a b T (r.1 + 1) ≤ b :=
        (gridPt_mono hab_lt hT (by omega) le_rfl).trans (gridPt_end a b T).le
      exact ⟨ha_le, hb_ge, Set.inter_eq_right.mpr
        fun _ hz ↦ ⟨ha_le.trans hz.1.le, hz.2.le.trans hb_ge⟩⟩
    refine (affinePieceCount_le ⟨fun r : Fin (T.card + 1) ↦
        Set.Ioo (gridPt a b T r.1) (gridPt a b T (r.1 + 1)),
      fun _ ↦ isOpen_Ioo, ?_, ?_⟩).trans ?_
    · intro x hx; obtain ⟨r, hr⟩ := gridPt_cover hx
      refine Set.mem_iUnion.mpr ⟨r, ?_⟩
      rw [(hbounds r).2.2, closure_Ioo (gridPt_lt hab_lt hT (by omega)).ne]; exact hr
    · intro r; obtain ⟨ha_le, hb_ge, hinter⟩ := hbounds r; rw [hinter]
      refine isAffineOn_Ioo_of_disjoint_nonAffineSet ha_le hb_ge ?_
      rw [Set.disjoint_left]; intro x hx hxIoo
      exact gridPt_not_mem_Ioo hab_lt hT r (Finset.mem_filter.mpr
        ⟨Finset.mem_coe.mp (hsub hx),
          ⟨lt_of_le_of_lt ha_le hxIoo.1, lt_of_lt_of_le hxIoo.2 hb_ge⟩⟩) hxIoo
    · have hle := Finset.card_filter_le S (fun x ↦ a < x ∧ x < b)
      change T.card ≤ S.card at hle; omega
/-- Finite-`ncard` corollary of `affinePieceCount_le_one_add_card_nonAffineSet`. -/
theorem affinePieceCount_le_one_add_ncard_nonAffineSet (f : ℝ → F) {a b : ℝ} (hab : a ≤ b)
    (hfin : (nonAffineSet f (Set.Icc a b)).Finite) :
    affinePieceCount f (Set.Icc a b) ≤ 1 + (nonAffineSet f (Set.Icc a b)).ncard := by
  have hnc : (nonAffineSet f (Set.Icc a b)).ncard = hfin.toFinset.card := by
    rw [← Set.ncard_coe_finset hfin.toFinset, Set.Finite.coe_toFinset]
  rw [hnc]
  exact affinePieceCount_le_one_add_card_nonAffineSet f hab fun _ hx ↦ hfin.mem_toFinset.mpr hx
private lemma nonAffineSet_Icc_left_not_mem [TopologicalSpace F] [T2Space F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {f : ℝ → F} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hfin : (nonAffineSet f (Set.Icc a b)).Finite) :
    a ∉ nonAffineSet f (Set.Icc a b) := by
  intro ht
  classical
  let N' : Finset ℝ := hfin.toFinset.filter (fun x ↦ a < x ∧ x < b)
  set c := if h : N'.Nonempty then N'.min' h else b; have hac : a < c := by
    by_cases h : N'.Nonempty
    · simp only [c, h, ↓reduceDIte]; exact (Finset.mem_filter.mp (Finset.min'_mem N' h)).2.1
    · simp only [c, h, ↓reduceDIte]; exact hab
  have hcb : c ≤ b := by
    by_cases h : N'.Nonempty
    · simp only [c, h, ↓reduceDIte]; exact (Finset.mem_filter.mp (Finset.min'_mem N' h)).2.2.le
    · simp only [c, h, ↓reduceDIte]; exact le_rfl
  have hdisj : Disjoint (nonAffineSet f (Set.Icc a b)) (Set.Ioo a c) := by
    rw [Set.disjoint_left]; intro x hx hxIoo; have hxN' : x ∈ N' := Finset.mem_filter.mpr
      ⟨hfin.mem_toFinset.mpr hx, ⟨hxIoo.1, hxIoo.2.trans_le hcb⟩⟩
    have hne : N'.Nonempty := ⟨x, hxN'⟩; have hle := Finset.min'_le N' x hxN'
    simp only [c, hne, ↓reduceDIte] at hxIoo; linarith [hxIoo.2]
  rcases isAffineOn_Ioo_of_disjoint_nonAffineSet le_rfl hcb hdisj with ⟨A, hA⟩
  have hcl := eqOn_Icc_of_Ioo hac (hf.mono (Set.Icc_subset_Icc_right hcb))
    (continuous_affineMap_of_real A).continuousOn hA
  exact ht.2 ⟨c - a, sub_pos.mpr hac, ⟨A, fun s hs ↦ hcl ⟨hs.1.1, by linarith [hs.2.2]⟩⟩⟩
/-- If `f` is continuous on `[a, b]` and `nonAffineSet f [a, b]` is finite, then every non-affine
point lies strictly in `(a, b)`. -/
theorem nonAffineSet_continuous_Icc_subset_Ioo [TopologicalSpace F] [T2Space F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {f : ℝ → F} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hfin : (nonAffineSet f (Set.Icc a b)).Finite) :
    nonAffineSet f (Set.Icc a b) ⊆ Set.Ioo a b := by
  intro t ht; rcases eq_or_lt_of_le (ht.1.1.trans ht.1.2) with hab_eq | hab
  · exact False.elim (ht.2 ⟨1, zero_lt_one, isAffineOn_subsingleton
      ((Set.subsingleton_Icc_of_ge hab_eq.ge).anti Set.inter_subset_left)⟩)
  · refine ⟨lt_of_le_of_ne ht.1.1 (fun hta ↦ nonAffineSet_Icc_left_not_mem hab hf hfin (hta ▸ ht)),
      lt_of_le_of_ne ht.1.2 fun htb ↦ ?_⟩
    let g : ℝ → F := fun s ↦ f (-s)
    have hsub : nonAffineSet g (Set.Icc (-b) (-a)) ⊆ Neg.neg '' nonAffineSet f (Set.Icc a b) := by
      intro s hs; refine ⟨-s, ⟨⟨by linarith [hs.1.2], by linarith [hs.1.1]⟩, fun ⟨δ, hδ, A, hA⟩ ↦
        hs.2 ⟨δ, hδ, ⟨A.comp (-AffineMap.id ℝ ℝ), fun u hu ↦ hA
          ⟨⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩,
           ⟨by linarith [hu.2.2], by linarith [hu.2.1]⟩⟩⟩⟩⟩, neg_neg s⟩
    exact nonAffineSet_Icc_left_not_mem (neg_lt_neg hab)
      (hf.comp continuous_neg.continuousOn fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      ((hfin.image Neg.neg).subset hsub)
      ⟨⟨le_rfl, (neg_lt_neg hab).le⟩, fun ⟨δ, hδ, A, hA⟩ ↦ ht.2 ⟨δ, hδ,
        ⟨A.comp (-AffineMap.id ℝ ℝ), fun u hu ↦ by
          simpa [g] using hA (x := -u) ⟨⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩,
            ⟨by linarith [hu.2.2], by linarith [hu.2.1]⟩⟩⟩⟩⟩
lemma nonAffineSet_affine_eq_empty (A : ℝ →ᵃ[ℝ] F) (S : Set ℝ) : nonAffineSet A S = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ht ↦ ht.2 ⟨1, zero_lt_one, isAffineOn_affineMap A _⟩
lemma nonAffineSet_sum_subset (f g : ℝ → F) (S : Set ℝ) :
    nonAffineSet (fun t ↦ f t + g t) S ⊆ nonAffineSet f S ∪ nonAffineSet g S := by
  intro t ht; by_contra hnot; rw [Set.mem_union, not_or] at hnot
  have hf : ¬ NotLocallyAffineOn f S t := fun h ↦ hnot.1 ⟨ht.1, h⟩
  have hg : ¬ NotLocallyAffineOn g S t := fun h ↦ hnot.2 ⟨ht.1, h⟩
  simp only [notLocallyAffineOn_iff, not_not] at hf hg
  obtain ⟨δ₁, hδ₁, hf₁⟩ := hf; obtain ⟨δ₂, hδ₂, hg₂⟩ := hg; exact ht.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    (hf₁.mono (Set.inter_subset_inter_right S
      (Set.Ioo_subset_Ioo (by linarith [min_le_left δ₁ δ₂]) (by linarith [min_le_left δ₁ δ₂])))).add
    (hg₂.mono (Set.inter_subset_inter_right S
      (Set.Ioo_subset_Ioo (by linarith [min_le_right δ₁ δ₂]) (by linarith [min_le_right δ₁ δ₂]))))⟩
lemma nonAffineSet_smul_subset (c : ℝ) (f : ℝ → F) (S : Set ℝ) :
    nonAffineSet (fun t ↦ c • f t) S ⊆ nonAffineSet f S :=
  fun _ ht ↦ ⟨ht.1, fun ⟨δ, hδ, hf⟩ ↦ ht.2 ⟨δ, hδ, hf.smul c⟩⟩
lemma nonAffineSet_finset_sum_subset {ι : Type*} (I : Finset ι) (f : ι → ℝ → F) (S : Set ℝ) :
    nonAffineSet (fun t ↦ ∑ i ∈ I, f i t) S ⊆ ⋃ i ∈ I, nonAffineSet (f i) S := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact (nonAffineSet_affine_eq_empty (AffineMap.const ℝ ℝ (0 : F)) S).subset
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha, Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    exact (nonAffineSet_sum_subset _ _ S).trans (Set.union_subset_union_right _ ih)
end
lemma nonAffineSet_pi_eq_biUnion {ι : Type*} [Finite ι] (f : ι → ℝ → ℝ) (S : Set ℝ) :
    nonAffineSet (fun t (i : ι) ↦ f i t) S = ⋃ i : ι, nonAffineSet (f i) S := by
  cases nonempty_fintype ι
  classical
  ext t; simp only [mem_nonAffineSet_iff, Set.mem_iUnion]
  refine ⟨fun ⟨htS, hnot⟩ ↦ ?_, fun ⟨i, htS, hnot⟩ ↦ ⟨htS, fun ⟨δ, hδ, hA⟩ ↦ hnot ⟨δ, hδ,
    hA.comp_affineMap_left (AffineMap.proj i : (ι → ℝ) →ᵃ[ℝ] ℝ)⟩⟩⟩
  by_contra hall; push Not at hall
  have hloc : ∀ i : ι, ∃ δ > 0, IsAffineOn (f i) (S ∩ Set.Ioo (t - δ) (t + δ)) := fun i ↦ by
    have h1 := hall i htS; simp only [notLocallyAffineOn_iff, not_not] at h1; exact h1
  choose δ hδ A hA using hloc
  rcases isEmpty_or_nonempty ι with hemp | hne
  · exact hnot ⟨1, zero_lt_one, ⟨0, fun s _ ↦ funext fun i ↦ IsEmpty.elim hemp i⟩⟩
  · set δ₀ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ i
    refine hnot ⟨δ₀, hδ₀, ⟨AffineMap.pi A, fun s hs ↦ funext fun i ↦ ?_⟩⟩
    have hle : δ₀ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
    exact hA i ⟨hs.1, ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
/-- Breakpoint characterization for `relu (h s + θ)` outside `nonAffineSet h [a, b]`: any new
non-affine point `t` is an isolated zero of `h s + θ` where the local affine piece of `h` has
nonzero slope. -/
theorem nonAffineSet_relu_comp_subset {h : ℝ → ℝ} {a b θ : ℝ} {ω : Set ℝ}
    (hcont : ContinuousOn h (Set.Icc a b)) (hω : nonAffineSet h (Set.Icc a b) ⊆ ω)
    {t : ℝ} (ht : t ∈ nonAffineSet (fun s ↦ relu (h s + θ)) (Set.Icc a b) \ ω) :
    h t + θ = 0 ∧ ∃ δ > 0, ∃ A : ℝ →ᵃ[ℝ] ℝ,
      Set.EqOn h A (Set.Icc a b ∩ Set.Ioo (t - δ) (t + δ)) ∧ A.linear 1 ≠ 0 := by
  have ht_loc : ¬ NotLocallyAffineOn h (Set.Icc a b) t := fun hnot ↦ ht.2 (hω ⟨ht.1.1, hnot⟩)
  simp only [notLocallyAffineOn_iff, not_not] at ht_loc; obtain ⟨δ₀, hδ₀, A, hA⟩ := ht_loc
  have hzero : h t + θ = 0 := by
    have hcont_t : ContinuousWithinAt (fun s ↦ h s + θ) (Set.Icc a b) t :=
      (hcont t ht.1.1).add continuousWithinAt_const
    rcases lt_trichotomy (h t + θ) 0 with hneg | heq | hpos
    · exfalso
      obtain ⟨δ₁, hδ₁, hball⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp hcont_t (- (h t + θ)) (by linarith)
      apply ht.1.2; refine ⟨δ₁, hδ₁, ⟨0, fun s hs ↦ ?_⟩⟩; have hdist := hball hs.1 (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩)
      rw [Real.dist_eq, abs_lt] at hdist; dsimp only at hdist
      exact relu_eq_zero_of_nonpos (by linarith [hdist.2])
    · exact heq
    · exfalso
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont_t (h t + θ) hpos
      apply ht.1.2; refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ⟨A + AffineMap.const ℝ ℝ θ, fun s hs ↦ ?_⟩⟩
      have hdist := hball hs.1 (by
        rw [Real.dist_eq, abs_lt]; have := min_le_right δ₀ δ₁
        exact ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩)
      rw [Real.dist_eq, abs_lt] at hdist; dsimp only at hdist
      have hs0 : s ∈ Set.Icc a b ∩ Set.Ioo (t - δ₀) (t + δ₀) :=
        ⟨hs.1, ⟨by linarith [hs.2.1, min_le_left δ₀ δ₁], by linarith [hs.2.2, min_le_left δ₀ δ₁]⟩⟩
      simp only [FunLike.coe_add, Pi.add_apply, AffineMap.const_apply]
      rw [← hA hs0, relu_eq_self_of_nonneg (by linarith [hdist.1])]
  refine ⟨hzero, δ₀, hδ₀, A, hA, fun hslope0 ↦ ht.1.2 ⟨δ₀, hδ₀, ⟨0, fun s hs ↦ ?_⟩⟩⟩
  have hAt : A t = h t := (hA ⟨ht.1.1, ⟨by linarith, by linarith⟩⟩).symm
  rw [affineMap_real_apply A t, hslope0] at hAt
  have hAs : A s = h t := by rw [affineMap_real_apply A s, hslope0]; simpa using hAt
  simp [hA hs, hAs, hzero]
/-- ReLU composition adds at most `ω.ncard + 1` breakpoints on `[a, b]` outside a finite set `ω`
containing `nonAffineSet h [a, b]`. -/
theorem ncard_nonAffineSet_relu_comp_diff_le {h : ℝ → ℝ} {a b θ : ℝ} {ω : Set ℝ}
    (hcont : ContinuousOn h (Set.Icc a b)) (hωfin : ω.Finite)
    (hω : nonAffineSet h (Set.Icc a b) ⊆ ω) :
    (nonAffineSet (fun s ↦ relu (h s + θ)) (Set.Icc a b) \ ω).Finite ∧
      (nonAffineSet (fun s ↦ relu (h s + θ)) (Set.Icc a b) \ ω).ncard ≤ ω.ncard + 1 := by
  set Z := nonAffineSet (fun s ↦ relu (h s + θ)) (Set.Icc a b) \ ω
  rcases le_or_gt b a with hba | hab
  · have hZsub : Z.Subsingleton := Set.subsingleton_Icc_of_ge hba |>.anti (fun _ hx ↦ hx.1.1)
    exact ⟨hZsub.finite, (Set.ncard_le_one hZsub.finite |>.mpr hZsub).trans (Nat.le_add_left 1 _)⟩
  · classical
    set T : Finset ℝ := hωfin.toFinset.filter (fun x ↦ a < x ∧ x < b)
    have hT : ∀ x ∈ T, a < x ∧ x < b := fun _ hx ↦ (Finset.mem_filter.mp hx).2
    let C : Fin (T.card + 1) → Set ℝ :=
      fun r ↦ Z ∩ Set.Icc (gridPt a b T r.1) (gridPt a b T (r.1 + 1))
    have hZcov : Z ⊆ ⋃ r : Fin (T.card + 1), C r := fun x hx ↦ by
      obtain ⟨r, hr⟩ := gridPt_cover hx.1.1; exact Set.mem_iUnion.mpr ⟨r, ⟨hx, hr⟩⟩
    have hCsub : ∀ r : Fin (T.card + 1), (C r).Subsingleton := by
      intro r; have ha_le : a ≤ gridPt a b T r.1 :=
        gridPt_zero a b T ▸ gridPt_mono hab hT (Nat.zero_le _) (by omega)
      have hb_ge : gridPt a b T (r.1 + 1) ≤ b :=
        (gridPt_mono hab hT (by omega) le_rfl).trans (gridPt_end a b T).le
      have hdisj : Disjoint (nonAffineSet h (Set.Icc a b))
          (Set.Ioo (gridPt a b T r.1) (gridPt a b T (r.1 + 1))) := by
        rw [Set.disjoint_left]; intro x hx hxIoo
        exact gridPt_not_mem_Ioo hab hT r (Finset.mem_filter.mpr
          ⟨hωfin.mem_toFinset.mpr (hω hx), ⟨ha_le.trans_lt hxIoo.1, hxIoo.2.trans_le hb_ge⟩⟩) hxIoo
      rcases isAffineOn_Ioo_of_disjoint_nonAffineSet ha_le hb_ge hdisj with ⟨Ar, hAr⟩
      have hAr_cl := eqOn_Icc_of_Ioo (gridPt_lt hab hT (by omega))
        (hcont.mono (Set.Icc_subset_Icc ha_le hb_ge))
        Ar.continuous_of_finiteDimensional.continuousOn hAr
      intro t₁ ht₁ t₂ ht₂; by_contra hne
      obtain ⟨hz₁, _⟩ := nonAffineSet_relu_comp_subset hcont hω ht₁.1
      obtain ⟨hz₂, _⟩ := nonAffineSet_relu_comp_subset hcont hω ht₂.1
      have hAr_eq : Ar + AffineMap.const ℝ ℝ θ = 0 := affineMap_real_eq_of_two_ne hne
        (by simp [← hAr_cl ht₁.2, hz₁]) (by simp [← hAr_cl ht₂.2, hz₂])
      have hzero_all : ∀ s ∈ Set.Icc (gridPt a b T r.1) (gridPt a b T (r.1 + 1)), h s + θ = 0 :=
        fun s hs ↦ by
          have := congrFun (congrArg DFunLike.coe hAr_eq) s; simpa [hAr_cl hs] using this
      have hnot_pt : ∀ m : ℕ, 1 ≤ m → m ≤ T.card → gridPt a b T m ∈ ω := fun m hm1 hmk ↦ by
        have hmem := Finset.mem_filter.mp (Finset.orderEmbOfFin_mem T rfl ⟨m - 1, by omega⟩)
        have hptm : gridPt a b T m = (T.orderEmbOfFin rfl) ⟨m - 1, by omega⟩ := by
          simp [gridPt, show m ≠ 0 by omega, show m - 1 < T.card by omega]
        rw [hptm]; exact hωfin.mem_toFinset.mp hmem.1
      obtain ⟨δ₁, hδ₁, hsub_l⟩ :
          ∃ δ₁ > 0, ∀ s ∈ Set.Icc a b, t₁ - δ₁ < s → gridPt a b T r.1 ≤ s := by
        rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
        · exact ⟨1, zero_lt_one, fun s hs _ ↦ by rw [hr0, gridPt_zero]; exact hs.1⟩
        · have hlt : gridPt a b T r.1 < t₁ :=
            lt_of_le_of_ne ht₁.2.1 fun h ↦ ht₁.1.2 (h ▸ hnot_pt r.1 hrpos (by omega))
          exact ⟨t₁ - gridPt a b T r.1, sub_pos.mpr hlt, fun _ _ hs ↦ by linarith⟩
      obtain ⟨δ₂, hδ₂, hsub_r⟩ :
          ∃ δ₂ > 0, ∀ s ∈ Set.Icc a b, s < t₁ + δ₂ → s ≤ gridPt a b T (r.1 + 1) := by
        rcases eq_or_lt_of_le (show r.1 + 1 ≤ T.card + 1 by omega) with hrk | hrlt
        · exact ⟨1, zero_lt_one, fun s hs _ ↦ by rw [hrk, gridPt_end]; exact hs.2⟩
        · have hlt : t₁ < gridPt a b T (r.1 + 1) :=
            lt_of_le_of_ne ht₁.2.2 fun h ↦ ht₁.1.2 (h ▸ hnot_pt (r.1 + 1) (by omega) (by omega))
          exact ⟨gridPt a b T (r.1 + 1) - t₁, sub_pos.mpr hlt, fun _ _ hs ↦ by linarith⟩
      apply ht₁.1.1.2; refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ⟨0, fun s hs ↦ ?_⟩⟩
      simp [hzero_all s ⟨hsub_l s hs.1 (by linarith [hs.2.1, min_le_left δ₁ δ₂]),
        hsub_r s hs.1 (by linarith [hs.2.2, min_le_right δ₁ δ₂])⟩]
    have hZfin : Z.Finite := (Set.finite_iUnion fun r ↦ (hCsub r).finite).subset hZcov
    refine ⟨hZfin, (Set.ncard_le_ncard hZcov (Set.finite_iUnion fun r ↦ (hCsub r).finite)).trans ?_⟩
    calc (⋃ r : Fin (T.card + 1), C r).ncard
          ≤ ∑ r : Fin (T.card + 1), (C r).ncard := ncard_iUnion_fin_le C
      _ ≤ ∑ _ : Fin (T.card + 1), 1 :=
          Finset.sum_le_sum fun r _ ↦ (Set.ncard_le_one (hCsub r).finite).mpr (hCsub r)
      _ = T.card + 1 := by simp
      _ ≤ ω.ncard + 1 := by
          have hnc : ω.ncard = hωfin.toFinset.card := by
            rw [← Set.ncard_coe_finset hωfin.toFinset, Set.Finite.coe_toFinset]
          rw [hnc]; exact Nat.add_le_add_right (Finset.card_filter_le _ _) 1
private lemma ncard_nonAffineSet_multidim_relu_le {d : ℕ} {g : ℝ → (Fin d → ℝ)} {a b : ℝ}
    (hcont : ContinuousOn g (Set.Icc a b)) (hfin : (nonAffineSet g (Set.Icc a b)).Finite) :
    (nonAffineSet (fun t ↦ multidimAct relu (g t)) (Set.Icc a b)).Finite ∧
      (nonAffineSet (fun t ↦ multidimAct relu (g t)) (Set.Icc a b)).ncard ≤
        (nonAffineSet g (Set.Icc a b)).ncard + d * ((nonAffineSet g (Set.Icc a b)).ncard + 1) := by
  set ω := nonAffineSet g (Set.Icc a b)
  set Ω := nonAffineSet (fun t ↦ multidimAct relu (g t)) (Set.Icc a b); have hΩ_sub : Ω ⊆ ω ∪
      ⋃ k : Fin d, (nonAffineSet (fun t ↦ relu (g t k)) (Set.Icc a b) \ ω) := by
    rw [show Ω = ⋃ k : Fin d, nonAffineSet (fun t ↦ relu (g t k)) (Set.Icc a b) from
      nonAffineSet_pi_eq_biUnion (fun k t ↦ relu (g t k)) (Set.Icc a b)]
    intro t ht; rcases Set.mem_iUnion.mp ht with ⟨k, hk⟩
    exact by_cases (fun htw : t ∈ ω ↦ Or.inl htw)
      (fun htw ↦ Or.inr (Set.mem_iUnion.mpr ⟨k, hk, htw⟩))
  have hcoord : ∀ k : Fin d, (nonAffineSet (fun t ↦ relu (g t k)) (Set.Icc a b) \ ω).Finite ∧
      (nonAffineSet (fun t ↦ relu (g t k)) (Set.Icc a b) \ ω).ncard ≤ ω.ncard + 1 := fun k ↦ by
    have hk_sub : nonAffineSet (fun t ↦ g t k) (Set.Icc a b) ⊆ ω := fun t ht ↦ by
      have hpi : t ∈ ⋃ k' : Fin d, nonAffineSet (fun s ↦ g s k') (Set.Icc a b) :=
        Set.mem_iUnion.mpr ⟨k, ht⟩
      rwa [← nonAffineSet_pi_eq_biUnion] at hpi
    simpa [sub_zero] using ncard_nonAffineSet_relu_comp_diff_le (θ := 0)
      ((continuous_apply k).continuousOn.comp hcont (Set.mapsTo_univ _ _)) hfin hk_sub
  refine ⟨(hfin.union (Set.finite_iUnion fun k ↦ (hcoord k).1)).subset hΩ_sub,
    (Set.ncard_le_ncard hΩ_sub (hfin.union (Set.finite_iUnion fun k ↦ (hcoord k).1))).trans ?_⟩
  calc (ω ∪ ⋃ k : Fin d, (nonAffineSet (fun t ↦ relu (g t k)) (Set.Icc a b) \ ω)).ncard
        ≤ ω.ncard + (⋃ k : Fin d, (nonAffineSet (fun t ↦ relu (g t k)) (Set.Icc a b) \ ω)).ncard :=
          Set.ncard_union_le _ _
    _ ≤ ω.ncard + ∑ k : Fin d, (nonAffineSet (fun t ↦ relu (g t k)) (Set.Icc a b) \ ω).ncard :=
          Nat.add_le_add_left (ncard_iUnion_fin_le _) _
    _ ≤ ω.ncard + ∑ _ : Fin d, (ω.ncard + 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun k _ ↦ (hcoord k).2) _
    _ = ω.ncard + d * (ω.ncard + 1) := by simp [Finset.sum_const, smul_eq_mul]
private noncomputable def prefixLineRealize (Φ : ANN) (Γ : ℝ →ᵃ[ℝ] (Fin Φ.inDim → ℝ))
    (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ Φ.length) (t : ℝ) : Fin (Φ.dimAt j) → ℝ :=
  (Φ.prefix j).realizeAt relu (ANN.inDim_prefix Φ j) (ANN.outDim_prefix Φ hj₁ hj₂) (Γ t)
private lemma prefix_nonAffine_bound (Φ : ANN) (Γ : ℝ →ᵃ[ℝ] (Fin Φ.inDim → ℝ)) (a b : ℝ) :
    ∀ j (hj₁ : 1 ≤ j) (hj₂ : j ≤ Φ.length),
      ContinuousOn (prefixLineRealize Φ Γ j hj₁ hj₂) (Set.Icc a b) ∧
      (nonAffineSet (prefixLineRealize Φ Γ j hj₁ hj₂) (Set.Icc a b)).Finite ∧
      (nonAffineSet (prefixLineRealize Φ Γ j hj₁ hj₂) (Set.Icc a b)).ncard ≤
        (∏ l ∈ Finset.Ico 1 j, (Φ.dimAt l + 1)) - 1
  | 0, hj₁, _ => by omega
  | 1, _, hj₂ => by
    have heq : prefixLineRealize Φ Γ 1 le_rfl Φ.one_le_length =
        ((affineLayerMap (Φ.layerAt 0)).comp Γ : ℝ → Fin (Φ.dimAt 1) → ℝ) :=
      funext fun t ↦ ANN.prefix_one_realize Φ relu (Γ t)
    rw [heq]; refine ⟨(continuous_affineMap_of_real _).continuousOn, ?_, ?_⟩
    · rw [nonAffineSet_affine_eq_empty]; exact Set.finite_empty
    · rw [nonAffineSet_affine_eq_empty, Set.ncard_empty]; exact Nat.zero_le _
  | j + 2, _, hj₂ => by
    obtain ⟨hcont_j, hfin_j, hcard_j⟩ :=
      prefix_nonAffine_bound Φ Γ a b (j + 1) (by omega) (Nat.le_of_succ_le hj₂)
    obtain ⟨hΩ_fin, hΩ_le⟩ := ncard_nonAffineSet_multidim_relu_le hcont_j hfin_j
    set Pj := ∏ l ∈ Finset.Ico 1 (j + 1), (Φ.dimAt l + 1)
    have hPj_pos : 1 ≤ Pj := Finset.one_le_prod fun _ _ ↦ by omega
    have hΩ_card : (nonAffineSet (fun t ↦ multidimAct relu
        (prefixLineRealize Φ Γ (j + 1) (by omega) (Nat.le_of_succ_le hj₂) t)) (Set.Icc a b)).ncard ≤
        Pj * (Φ.dimAt (j + 1) + 1) - 1 := by
      calc _ ≤ (Pj - 1) + Φ.dimAt (j + 1) * ((Pj - 1) + 1) := hΩ_le.trans
              (Nat.add_le_add hcard_j (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcard_j 1)))
        _ = Pj * (Φ.dimAt (j + 1) + 1) - 1 := by
            have h1 : (Pj - 1) + 1 = Pj := Nat.sub_add_cancel hPj_pos
            have h2 : 1 ≤ Pj * (Φ.dimAt (j + 1) + 1) := Nat.mul_pos hPj_pos (by omega)
            rw [h1]; zify [hPj_pos, h2]; ring
    have hstep : prefixLineRealize Φ Γ (j + 2) (by omega) hj₂ =
        affineLayerMap (Φ.layerAt (j + 1)) ∘ (fun t ↦ multidimAct relu
          (prefixLineRealize Φ Γ (j + 1) (by omega) (Nat.le_of_succ_le hj₂) t)) :=
      funext fun t ↦ ANN.prefix_succ_realize Φ relu (by omega) hj₂ (Γ t)
    have hsub_next : nonAffineSet (affineLayerMap (Φ.layerAt (j + 1)) ∘ (fun t ↦ multidimAct relu
          (prefixLineRealize Φ Γ (j + 1) (by omega) (Nat.le_of_succ_le hj₂) t))) (Set.Icc a b) ⊆
        nonAffineSet (fun t ↦ multidimAct relu
          (prefixLineRealize Φ Γ (j + 1) (by omega) (Nat.le_of_succ_le hj₂) t)) (Set.Icc a b) :=
      fun _ ht ↦ ⟨ht.1, fun ⟨δ, hδ, hA⟩ ↦ ht.2 ⟨δ, hδ, hA.comp_affineMap_left _⟩⟩
    have hIco : Finset.Ico 1 (j + 2) = insert (j + 1) (Finset.Ico 1 (j + 1)) := by
      ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hstep, hIco, Finset.prod_insert (by simp), mul_comm]
    refine ⟨(affineLayerMap (Φ.layerAt (j + 1))).continuous_of_finiteDimensional.continuousOn.comp
        ((continuous_pi fun k ↦ continuous_relu.comp (continuous_apply k)).continuousOn.comp
          hcont_j (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _),
      hΩ_fin.subset hsub_next, (Set.ncard_le_ncard hsub_next hΩ_fin).trans hΩ_card⟩
namespace ANN
/-- Along any affine curve `Γ`, the `j`-layer ReLU prefix realization (`1 ≤ j ≤ Φ.length`) has
only finitely many non-affine breakpoints on `[a, b]`. -/
theorem finite_nonAffineSet_prefix_realize (Φ : ANN) (Γ : ℝ →ᵃ[ℝ] (Fin Φ.inDim → ℝ))
    (a b : ℝ) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ Φ.length) :
    (nonAffineSet
      (fun t ↦ (Φ.prefix j).realizeAt relu (inDim_prefix Φ j) (outDim_prefix Φ hj₁ hj₂) (Γ t))
      (Set.Icc a b)).Finite := (prefix_nonAffine_bound Φ Γ a b j hj₁ hj₂).2.1
/-- Product upper bound on the number of non-affine breakpoints of the post-activation `j`-layer
prefix realization along an affine line `Γ` on `[a, b]`. -/
theorem ncard_nonAffineSet_relu_prefix_le (Φ : ANN) (Γ : ℝ →ᵃ[ℝ] (Fin Φ.inDim → ℝ))
    (a b : ℝ) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ Φ.length) :
    (nonAffineSet
      (fun t ↦ multidimAct relu
        ((Φ.prefix j).realizeAt relu (inDim_prefix Φ j) (outDim_prefix Φ hj₁ hj₂) (Γ t)))
      (Set.Icc a b)).ncard ≤ ∏ l ∈ Finset.Ico 1 (j + 1), (Φ.dimAt l + 1) := by
  obtain ⟨hcont_j, hfin_j, hcard_j⟩ := prefix_nonAffine_bound Φ Γ a b j hj₁ hj₂
  obtain ⟨_, hΩ_le⟩ := ncard_nonAffineSet_multidim_relu_le hcont_j hfin_j
  set Pj := ∏ l ∈ Finset.Ico 1 j, (Φ.dimAt l + 1)
  have hPj_pos : 1 ≤ Pj := Finset.one_le_prod fun _ _ ↦ by omega
  have hIco : Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) := by
    ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.prod_insert (by simp), mul_comm]
  calc _ ≤ (Pj - 1) + Φ.dimAt j * ((Pj - 1) + 1) := hΩ_le.trans
          (Nat.add_le_add hcard_j (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcard_j 1)))
    _ ≤ Pj * (Φ.dimAt j + 1) := by
        have h1 : (Pj - 1) + 1 = Pj := Nat.sub_add_cancel hPj_pos
        have h2 : Pj + Φ.dimAt j * Pj = Pj * (Φ.dimAt j + 1) := by ring
        rw [h1, ← h2]; omega
/-- Under `Φ.HasPosDims`, the post-activation `j`-layer prefix breakpoint count along an affine
line `Γ` on `[a, b]` is at most `Φ.dims.sum ^ j`. -/
theorem ncard_nonAffineSet_relu_prefix_le_sum_dims_pow (Φ : ANN)
    (hpos : Φ.HasPosDims) (Γ : ℝ →ᵃ[ℝ] (Fin Φ.inDim → ℝ)) (a b : ℝ) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ Φ.length) :
    (nonAffineSet
      (fun t ↦ multidimAct relu
        ((Φ.prefix j).realizeAt relu (inDim_prefix Φ j) (outDim_prefix Φ hj₁ hj₂) (Γ t)))
      (Set.Icc a b)).ncard ≤ Φ.dims.sum ^ j := by
  refine (ncard_nonAffineSet_relu_prefix_le Φ Γ a b hj₁ hj₂).trans ?_
  calc ∏ l ∈ Finset.Ico 1 (j + 1), (Φ.dimAt l + 1)
        ≤ ∏ _ ∈ Finset.Ico 1 (j + 1), Φ.dims.sum := Finset.prod_le_prod fun l hl ↦ by
          rw [Finset.mem_Ico] at hl; have h0 : 0 < Φ.chain.dimAt 0 := by
            rcases Φ with ⟨m, n, c⟩; cases c <;> exact hpos _ (by simp)
          have hsum := dimAt_zero_add_dimAt_le_sum_dims Φ.chain hl.1
          change Φ.chain.dimAt l + 1 ≤ Φ.chain.dims.sum; omega
    _ = Φ.dims.sum ^ j := by simp [Nat.card_Ico]
end ANN
end
end NeuralNetwork
