/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PaperLib.Computability.Complexity.ThresholdAddition

/-!
# Constant-Depth Threshold Simulation of Log-Precision Transformers

We formalize (under standard Lean axioms) uniform constant-depth polynomial-size (`TC0`)
simulations of fixed-depth log-precision sequence models and softmax self-attention transformers
over Boolean threshold circuits.

## Main definitions

- `Computability.IsLogPrecision`: bit-width schedules bounded by $O(\log(n + 2))$, together with
  closure lemmas (`isLogPrecision_const`, `isLogPrecision_clog`, `IsLogPrecision.mono`,
  `isLogPrecision_clog_add_one`, `IsLogPrecision.add`, `IsLogPrecision.max`,
  `IsLogPrecision.mul_left`).
- `Computability.TokenState`, `Computability.SeqState`, `Computability.evalLayers`:
  fixed-dimension bit-encoded token and sequence activations and $D$-fold layer evaluation.
- `Computability.SeqLayerInTC0`: uniform constant-depth polynomial-size (`TC0`) computability
  of sequence-to-sequence layer families.
- `Computability.LogPrecisionAttnLayer`, `Computability.LogPrecisionTransformer`:
  quantized multi-head self-attention layers (`denom`, `numer`, `headOut`, `eval`) and
  fixed-depth sequence recognizers.
- `Computability.quantizeExpWeight`, `Computability.quantizeRatio`: clamped exponential weight
  quantization and guarded signed-magnitude ratio quantization.

## Main results

- `Computability.seqLayerInTC0_id`, `Computability.SeqLayerInTC0.comp`,
  `Computability.evalLayers_seqLayerInTC0`: identity and composition closure of `SeqLayerInTC0`
  under log-precision schedules.
- `Computability.inTC0_of_seqLayers`: any position-wise embedding, finite stack of
  `SeqLayerInTC0` layers, and position-wise readout computes a language in `Computability.InTC0`.
- `Computability.logPrecisionAttnLayer_seqLayerInTC0`: every log-precision attention layer is
  uniformly realizable in `SeqLayerInTC0`.
- `Computability.logPrecisionTransformer_inTC0`: every fixed-depth log-precision softmax
  transformer recognizes a language in `Computability.InTC0`.
- `Computability.or_logPrecisionTransformer_witness`: concrete `1`-layer transformer witness
  using `quantizeExpWeight` (`Real.exp`) and `quantizeRatio` computing $n$-ary disjunction.

## References

- W. Merrill and A. Sabharwal, *The Parallelism Tradeoff: Limitations of Log-Precision
  Transformers*, Trans. Assoc. Comput. Linguist. **11** (2023), 531–545,
  doi:10.1162/tacl_a_00562, arXiv:2207.00729.
- H. Vollmer, *Introduction to Circuit Complexity: A Uniform Approach*, Springer, 1999,
  ISBN 978-3-540-64310-4, Zbl 0931.68055.

## Tags

threshold circuits, TC0, log-precision transformers, self-attention, circuit complexity
-/

public section

namespace Computability

open BooleanCircuit

/-! ### 1. Private circuit combinators and polynomial bounds -/

section PrivateHelpers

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

private def composeEquiv {α β : Type*} {m : ℕ} (e : β ≃ Fin m)
    (C : ThresholdCircuit β) (D : β → ThresholdCircuit α) : ThresholdCircuit α :=
  ThresholdCircuit.composeFin (C.mapInput e) (fun idx ↦ D (e.symm idx))

private lemma eval_composeEquiv {α β : Type*} {m : ℕ} (e : β ≃ Fin m)
    (C : ThresholdCircuit β) (D : β → ThresholdCircuit α) (v : α → Bool) :
    (composeEquiv e C D).eval v = C.eval (fun b ↦ (D b).eval v) := by
  rw [composeEquiv, ThresholdCircuit.eval_composeFin, ThresholdCircuit.eval_mapInput]
  congr 1; ext b; dsimp only [Function.comp_apply]; rw [Equiv.symm_apply_apply]

private lemma depth_composeEquiv_le {α β : Type*} {m : ℕ} (e : β ≃ Fin m)
    (C : ThresholdCircuit β) (D : β → ThresholdCircuit α) {d : ℕ} (hD : ∀ b, (D b).depth ≤ d) :
    (composeEquiv e C D).depth ≤ C.depth + d := by
  refine le_trans (depth_composeFin_le_of _ _ fun idx ↦ hD _) ?_
  rw [ThresholdCircuit.depth_mapInput]

private lemma totalSize_composeEquiv_le {α β : Type*} {m : ℕ} (e : β ≃ Fin m)
    (C : ThresholdCircuit β) (D : β → ThresholdCircuit α) {S : ℕ}
    (hS : ∀ b, (D b).totalSize ≤ S) :
    (composeEquiv e C D).totalSize ≤ m * S + C.totalSize := by
  refine le_trans (totalSize_composeFin_le _ _ fun idx ↦ hS _) ?_
  rw [ThresholdCircuit.totalSize_mapInput]

private def lookupCompose {α β : Type*} {k : ℕ} (e : β ≃ Fin k)
    (f : (β → Bool) → Bool) (D : β → ThresholdCircuit α) : ThresholdCircuit α :=
  ThresholdCircuit.composeFin
    (lookupTableCircuit k (fun w ↦ f (fun b ↦ w (e b))))
    (fun idx ↦ D (e.symm idx))

private lemma eval_lookupCompose {α β : Type*} {k : ℕ} (e : β ≃ Fin k)
    (f : (β → Bool) → Bool) (D : β → ThresholdCircuit α) (v : α → Bool) :
    (lookupCompose e f D).eval v = f (fun b ↦ (D b).eval v) := by
  rw [lookupCompose, ThresholdCircuit.eval_composeFin, eval_lookupTableCircuit]
  congr 1; ext b; dsimp only; rw [Equiv.symm_apply_apply]

private lemma depth_lookupCompose_le {α β : Type*} {k : ℕ} (e : β ≃ Fin k)
    (f : (β → Bool) → Bool) (D : β → ThresholdCircuit α) {d : ℕ}
    (hD : ∀ b, (D b).depth ≤ d) :
    (lookupCompose e f D).depth ≤ d + 3 := by
  refine le_trans (depth_composeFin_le_of _ _ fun idx ↦ hD _) ?_
  have := depth_lookupTableCircuit_le k (fun w ↦ f (fun b ↦ w (e b)))
  omega

private lemma totalSize_lookupCompose_le {α β : Type*} {k : ℕ} (e : β ≃ Fin k)
    (f : (β → Bool) → Bool) (D : β → ThresholdCircuit α) {S : ℕ}
    (hS : ∀ b, (D b).totalSize ≤ S) :
    (lookupCompose e f D).totalSize ≤ k * S + (k + 2 ^ k + 1) ^ 2 := by
  refine le_trans (totalSize_composeFin_le _ _ fun idx ↦ hS _) ?_
  exact Nat.add_le_add_left (totalSize_lookupTableCircuit_le _ _) _

private def unitEquivFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := Fin.ext (Fin.val_eq_zero i).symm

private def signedPairEquiv (w : ℕ) : Unit ⊕ Fin w ≃ Fin (1 + w) :=
  (Equiv.sumCongr unitEquivFinOne (Equiv.refl _)).trans finSumFinEquiv

private def stateTripleEquiv (n d p : ℕ) : Fin n × Fin d × Fin p ≃ Fin (n * (d * p)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

private lemma poly_const_le_pow (k n : ℕ) : k ≤ (n + 2) ^ k :=
  le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) k)

private lemma poly_sum_le_pow {a b ca cb n : ℕ}
    (ha : a ≤ (n + 2) ^ ca) (hb : b ≤ (n + 2) ^ cb) :
    a + b ≤ (n + 2) ^ (max ca cb + 1) := by
  have h1 := le_trans ha (Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (le_max_left ca cb))
  have h2 := le_trans hb (Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (le_max_right ca cb))
  calc a + b ≤ 2 * (n + 2) ^ max ca cb := by omega
    _ ≤ (n + 2) * (n + 2) ^ max ca cb := Nat.mul_le_mul_right _ (by omega)
    _ = (n + 2) ^ (max ca cb + 1) := by rw [← pow_succ']

private lemma poly_mul_le_pow {a b ca cb n : ℕ}
    (ha : a ≤ (n + 2) ^ ca) (hb : b ≤ (n + 2) ^ cb) :
    a * b ≤ (n + 2) ^ (ca + cb) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

private lemma poly_state_mul_le_pow {p : ℕ → ℕ} {d cp C n : ℕ}
    (hp : p n ≤ (n + 2) ^ cp) :
    n * (d * p n) * (n + 2) ^ C ≤ (n + 2) ^ (1 + d + cp + C) := by
  have hn1 : n ≤ (n + 2) ^ 1 := by rw [pow_one]; omega
  have hndp : n * (d * p n) ≤ (n + 2) ^ (1 + (d + cp)) :=
    poly_mul_le_pow hn1 (poly_mul_le_pow (poly_const_le_pow d n) hp)
  rw [add_assoc 1 d cp]
  exact poly_mul_le_pow hndp le_rfl

end PrivateHelpers

/-! ### 2. Log-precision states and `TC0` layer composition -/

section LogPrecisionLayers

/-- A bit-width schedule `p : ℕ → ℕ` is log-precision if `p n = O(log (n + 2))`. -/
@[expose] def IsLogPrecision (p : ℕ → ℕ) : Prop :=
  ∃ cp c0, ∀ n, p n ≤ cp * Nat.clog 2 (n + 2) + c0

/-- Definitional unfolding of `Computability.IsLogPrecision`. -/
theorem isLogPrecision_def (p : ℕ → ℕ) :
    IsLogPrecision p = ∃ cp c0, ∀ n, p n ≤ cp * Nat.clog 2 (n + 2) + c0 := by rfl

/-- Equivalence unfolding `Computability.IsLogPrecision`. -/
@[simp, grind =] theorem isLogPrecision_iff {p : ℕ → ℕ} :
    IsLogPrecision p ↔ ∃ cp c0, ∀ n, p n ≤ cp * Nat.clog 2 (n + 2) + c0 := Iff.rfl

/-- Constant bit-width schedules are log-precision. -/
theorem isLogPrecision_const (c : ℕ) : IsLogPrecision (fun _ ↦ c) :=
  ⟨0, c, fun _ ↦ by simp⟩

/-- Linear logarithmic schedules `a * Nat.clog 2 (n + 2) + b` are log-precision. -/
theorem isLogPrecision_clog (a b : ℕ) :
    IsLogPrecision (fun n ↦ a * Nat.clog 2 (n + 2) + b) :=
  ⟨a, b, fun _ ↦ le_rfl⟩

/-- Monotonicity of `IsLogPrecision` under pointwise domination. -/
theorem IsLogPrecision.mono {p q : ℕ → ℕ} (hp : IsLogPrecision p) (h : ∀ n, q n ≤ p n) :
    IsLogPrecision q := by
  rcases hp with ⟨cp, c0, hp⟩
  exact ⟨cp, c0, fun n ↦ le_trans (h n) (hp n)⟩

/-- `Nat.clog 2 (n + 1)` is a log-precision schedule. -/
theorem isLogPrecision_clog_add_one : IsLogPrecision (fun n ↦ Nat.clog 2 (n + 1)) :=
  (isLogPrecision_clog 1 0).mono fun n ↦ by
    simpa only [one_mul, add_zero] using Nat.clog_mono_right 2 (by omega : n + 1 ≤ n + 2)

/-- Pointwise sum of two log-precision schedules is log-precision. -/
theorem IsLogPrecision.add {p q : ℕ → ℕ} (hp : IsLogPrecision p) (hq : IsLogPrecision q) :
    IsLogPrecision (fun n ↦ p n + q n) := by
  rcases hp with ⟨cp, c0p, hp⟩; rcases hq with ⟨cq, c0q, hq⟩
  refine ⟨cp + cq, c0p + c0q, fun n ↦ ?_⟩
  dsimp only; rw [add_mul]
  have h1 := hp n; have h2 := hq n; omega

/-- Pointwise maximum of two log-precision schedules is log-precision. -/
theorem IsLogPrecision.max {p q : ℕ → ℕ} (hp : IsLogPrecision p) (hq : IsLogPrecision q) :
    IsLogPrecision (fun n ↦ max (p n) (q n)) := by
  rcases hp with ⟨cp, c0p, hp⟩; rcases hq with ⟨cq, c0q, hq⟩
  refine ⟨cp + cq, c0p + c0q, fun n ↦ max_le ?_ ?_⟩
  · have : cp ≤ cp + cq := by omega
    exact le_trans (hp n) (Nat.add_le_add (Nat.mul_le_mul_right _ this) (by omega))
  · have : cq ≤ cp + cq := by omega
    exact le_trans (hq n) (Nat.add_le_add (Nat.mul_le_mul_right _ this) (by omega))

/-- Constant multiple of a log-precision schedule is log-precision. -/
theorem IsLogPrecision.mul_left {p : ℕ → ℕ} (c : ℕ) (hp : IsLogPrecision p) :
    IsLogPrecision (fun n ↦ c * p n) := by
  rcases hp with ⟨cp, c0, hp⟩
  refine ⟨c * cp, c * c0, fun n ↦ ?_⟩
  calc c * p n ≤ c * (cp * Nat.clog 2 (n + 2) + c0) := Nat.mul_le_mul_left c (hp n)
    _ = (c * cp) * Nat.clog 2 (n + 2) + c * c0 := by ring

private lemma isLogPrecision_two_pow_bound {k : ℕ → ℕ} (hk : IsLogPrecision k) :
    ∃ ck, ∀ n, 2 ^ k n ≤ (n + 2) ^ ck := by
  rcases hk with ⟨c, c0, hk⟩
  exact ⟨2 * c + c0, fun n ↦
    le_trans (Nat.pow_le_pow_right (by decide) (hk n)) (two_pow_clog_sq_bound c c0 n)⟩

private lemma isLogPrecision_poly_bound {k : ℕ → ℕ} (hk : IsLogPrecision k) :
    ∃ ck, ∀ n, k n ≤ (n + 2) ^ ck := by
  obtain ⟨ck, hck⟩ := isLogPrecision_two_pow_bound hk
  exact ⟨ck, fun n ↦ le_trans (le_of_lt Nat.lt_two_pow_self) (hck n)⟩

private lemma lookupTable_sq_poly_bound_of_log {k : ℕ → ℕ} (hk : IsLogPrecision k) :
    ∃ C, ∀ n, (k n + 2 ^ k n + 1) ^ 2 ≤ (n + 2) ^ C := by
  obtain ⟨c2, hc2⟩ := isLogPrecision_two_pow_bound hk
  refine ⟨2 * (c2 + 2), fun n ↦ ?_⟩
  have hk_le : k n ≤ 2 ^ k n := le_of_lt Nat.lt_two_pow_self
  have h1 : 1 ≤ (n + 2) ^ c2 := Nat.one_le_pow _ _ (by omega)
  have hsq : 4 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
  have hsum : k n + 2 ^ k n + 1 ≤ (n + 2) ^ (c2 + 2) := by
    calc k n + 2 ^ k n + 1 ≤ 4 * (n + 2) ^ c2 := by have := hc2 n; omega
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ c2 := Nat.mul_le_mul_right _ hsq
      _ = (n + 2) ^ (c2 + 2) := by rw [← pow_add, add_comm 2 c2]
  calc (k n + 2 ^ k n + 1) ^ 2 ≤ ((n + 2) ^ (c2 + 2)) ^ 2 := Nat.pow_le_pow_left hsum 2
    _ = (n + 2) ^ (2 * (c2 + 2)) := by rw [← pow_mul, mul_comm]

/-- A single token's `d`-dimensional `p`-bit state vector. -/
abbrev TokenState (d p : ℕ) : Type := Fin d → Fin p → Bool

/-- A length-`n` sequence state storing `d` coordinates of `p`-bit vectors per token. -/
abbrev SeqState (n d p : ℕ) : Type := Fin n → TokenState d p

/-- Sequential composition of `D` sequence-to-sequence layer families `layers 0, ..., D - 1`
applied to initial sequence state `H0`. -/
@[expose] def evalLayers {d : ℕ} {p : ℕ → ℕ} :
    {D : ℕ} → (Fin D → ∀ n, SeqState n d (p n) → SeqState n d (p n)) →
    ∀ n, SeqState n d (p n) → SeqState n d (p n)
  | 0, _, _, H0 => H0
  | _ + 1, layers, n, H0 =>
    layers (Fin.last _) n (evalLayers (fun ℓ ↦ layers ℓ.castSucc) n H0)

/-- Evaluating `0` layers returns the initial sequence state unchanged. -/
@[simp, grind =] theorem evalLayers_zero {d : ℕ} {p : ℕ → ℕ}
    (layers : Fin 0 → ∀ n, SeqState n d (p n) → SeqState n d (p n))
    (n : ℕ) (H0 : SeqState n d (p n)) : evalLayers layers n H0 = H0 := by rfl

/-- Evaluating `D + 1` layers applies layer `Fin.last D` on top of the first `D` layers. -/
@[simp, grind =] theorem evalLayers_succ {D d : ℕ} {p : ℕ → ℕ}
    (layers : Fin (D + 1) → ∀ n, SeqState n d (p n) → SeqState n d (p n))
    (n : ℕ) (H0 : SeqState n d (p n)) :
    evalLayers layers n H0 =
      layers (Fin.last D) n (evalLayers (fun ℓ ↦ layers ℓ.castSucc) n H0) := by rfl

/-- A sequence-to-sequence layer family `F` is computable in non-uniform `TC0` if there exist
constant-depth polynomial-size threshold circuits over `Fin n × Fin d × Fin (p n)` computing
every output bit `(F n H) i c k`. -/
@[expose] def SeqLayerInTC0 {d : ℕ} {p : ℕ → ℕ}
    (F : ∀ n, SeqState n d (p n) → SeqState n d (p n)) : Prop :=
  ∃ (depthBound sizeExp : ℕ)
    (C : ∀ n, Fin n → Fin d → Fin (p n) → ThresholdCircuit (Fin n × Fin d × Fin (p n))),
    (∀ n i c k, (C n i c k).depth ≤ depthBound) ∧
    (∀ n i c k, (C n i c k).totalSize ≤ (n + 2) ^ sizeExp) ∧
    (∀ n H i c k, (C n i c k).eval (fun t ↦ H t.1 t.2.1 t.2.2) = F n H i c k)

/-- Definitional unfolding of `Computability.SeqLayerInTC0`. -/
theorem seqLayerInTC0_def {d : ℕ} {p : ℕ → ℕ}
    (F : ∀ n, SeqState n d (p n) → SeqState n d (p n)) :
    SeqLayerInTC0 F =
      ∃ (depthBound sizeExp : ℕ)
        (C : ∀ n, Fin n → Fin d → Fin (p n) →
          ThresholdCircuit (Fin n × Fin d × Fin (p n))),
        (∀ n i c k, (C n i c k).depth ≤ depthBound) ∧
        (∀ n i c k, (C n i c k).totalSize ≤ (n + 2) ^ sizeExp) ∧
        (∀ n H i c k, (C n i c k).eval (fun t ↦ H t.1 t.2.1 t.2.2) = F n H i c k) := by rfl

/-- Equivalence unfolding `Computability.SeqLayerInTC0`. -/
@[simp, grind =] theorem seqLayerInTC0_iff {d : ℕ} {p : ℕ → ℕ}
    {F : ∀ n, SeqState n d (p n) → SeqState n d (p n)} :
    SeqLayerInTC0 F ↔
      ∃ (depthBound sizeExp : ℕ)
        (C : ∀ n, Fin n → Fin d → Fin (p n) →
          ThresholdCircuit (Fin n × Fin d × Fin (p n))),
        (∀ n i c k, (C n i c k).depth ≤ depthBound) ∧
        (∀ n i c k, (C n i c k).totalSize ≤ (n + 2) ^ sizeExp) ∧
        (∀ n H i c k, (C n i c k).eval (fun t ↦ H t.1 t.2.1 t.2.2) = F n H i c k) :=
  Iff.rfl

/-- The identity sequence layer is in `SeqLayerInTC0`. -/
theorem seqLayerInTC0_id {d : ℕ} {p : ℕ → ℕ} :
    SeqLayerInTC0 (fun (n : ℕ) (H : SeqState n d (p n)) ↦ H) := by
  refine ⟨0, 0, fun _ i c k ↦ inputCircuit (i, c, k),
    fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩

/-- Composition of two `SeqLayerInTC0` layer families remains in `SeqLayerInTC0` under
log-precision bit-width schedule `p`. -/
theorem SeqLayerInTC0.comp {d : ℕ} {p : ℕ → ℕ} (hp : IsLogPrecision p)
    {F G : ∀ n, SeqState n d (p n) → SeqState n d (p n)}
    (hF : SeqLayerInTC0 F) (hG : SeqLayerInTC0 G) :
    SeqLayerInTC0 (fun n H ↦ G n (F n H)) := by
  rcases hF with ⟨dF, CF, C_F, hDF, hSF, hEF⟩
  rcases hG with ⟨dG, CG, C_G, hDG, hSG, hEG⟩
  obtain ⟨cp, hcp⟩ := isLogPrecision_poly_bound hp
  let Ccomp : ∀ n, Fin n → Fin d → Fin (p n) →
      ThresholdCircuit (Fin n × Fin d × Fin (p n)) := fun n i c k ↦
    composeEquiv (stateTripleEquiv n d (p n)) (C_G n i c k) (fun t ↦ C_F n t.1 t.2.1 t.2.2)
  let C_tot := max (1 + d + cp + CF) CG + 1
  refine ⟨dG + dF, C_tot, Ccomp, fun n i c k ↦ ?_, fun n i c k ↦ ?_, fun n H i c k ↦ ?_⟩
  · exact le_trans (depth_composeEquiv_le _ _ _ fun t ↦ hDF n t.1 t.2.1 t.2.2)
      (Nat.add_le_add (hDG n i c k) le_rfl)
  · have hmS : n * (d * p n) * (n + 2) ^ CF ≤ (n + 2) ^ (1 + d + cp + CF) :=
      poly_state_mul_le_pow (hcp n)
    exact le_trans (totalSize_composeEquiv_le _ _ _ fun t ↦ hSF n t.1 t.2.1 t.2.2)
      (le_trans (Nat.add_le_add hmS (hSG n i c k)) (poly_sum_le_pow le_rfl le_rfl))
  · dsimp only [Ccomp]; rw [eval_composeEquiv]
    have hfun : (fun t : Fin n × Fin d × Fin (p n) ↦
        (C_F n t.1 t.2.1 t.2.2).eval (fun s ↦ H s.1 s.2.1 s.2.2)) =
        fun t ↦ F n H t.1 t.2.1 t.2.2 := by
      ext t; exact hEF n H t.1 t.2.1 t.2.2
    rw [hfun, hEG]

/-- Non-uniform `TC0` closure for `D`-fold composition of `SeqLayerInTC0` layer families. -/
theorem evalLayers_seqLayerInTC0 {D d : ℕ} {p : ℕ → ℕ} (hp : IsLogPrecision p)
    (layers : Fin D → ∀ n, SeqState n d (p n) → SeqState n d (p n))
    (hLayers : ∀ ℓ, SeqLayerInTC0 (layers ℓ)) :
    SeqLayerInTC0 (fun n H ↦ evalLayers layers n H) := by
  induction D with
  | zero => exact seqLayerInTC0_id
  | succ D ih =>
    have hprev := ih (fun ℓ ↦ layers ℓ.castSucc) (fun ℓ ↦ hLayers ℓ.castSucc)
    simpa only [evalLayers_succ] using hprev.comp hp (hLayers (Fin.last D))

/-- Any sequence model consisting of a position-wise input embedding, `D` `SeqLayerInTC0` layers,
and a position-wise readout at a designated position computes a language in non-uniform `TC0`
(`Computability.InTC0`) whenever `p` is a log-precision schedule. -/
theorem inTC0_of_seqLayers {D d : ℕ} {p : ℕ → ℕ} (hp : IsLogPrecision p)
    (embed : ∀ n, Fin n → Bool → TokenState d (p n))
    (layers : Fin D → ∀ n, SeqState n d (p n) → SeqState n d (p n))
    (hLayers : ∀ ℓ, SeqLayerInTC0 (layers ℓ))
    (outPos : ∀ n, 0 < n → Fin n)
    (readout : ∀ n, TokenState d (p n) → Bool) (emptyOut : Bool) :
    InTC0 (fun n x ↦
      if hn : 0 < n then
        readout n (evalLayers layers n (fun i ↦ embed n i (x i)) (outPos n hn))
      else emptyOut) := by
  obtain ⟨dL, CL, C_L, hDL, hSL, hEL⟩ := evalLayers_seqLayerInTC0 hp layers hLayers
  obtain ⟨cdp, hcdp⟩ := isLogPrecision_poly_bound (hp.mul_left d)
  obtain ⟨Cread, hCread⟩ := lookupTable_sq_poly_bound_of_log (hp.mul_left d)
  let embC : ∀ n, Fin n → Fin d → Fin (p n) → ThresholdCircuit (Fin n) := fun n i c k ↦
    lookupCompose (Equiv.refl (Fin 1)) (fun b ↦ embed n i (b 0) c k) (fun _ ↦ inputCircuit i)
  let finalC : ∀ n, Fin n → Fin d → Fin (p n) → ThresholdCircuit (Fin n) := fun n i c k ↦
    composeEquiv (stateTripleEquiv n d (p n)) (C_L n i c k) (fun t ↦ embC n t.1 t.2.1 t.2.2)
  let outC : ∀ n, ThresholdCircuit (Fin n) := fun n ↦
    if hn : 0 < n then
      lookupCompose (finProdFinEquiv (m := d) (n := p n))
        (fun s ↦ readout n (fun c k ↦ s (c, k)))
        (fun ck ↦ finalC n (outPos n hn) ck.1 ck.2)
    else ThresholdCircuit.const emptyOut
  obtain ⟨cp, hcp⟩ := isLogPrecision_poly_bound hp
  let C_emb := 4
  let C_fin := max (1 + d + cp + C_emb) CL + 1
  let C_out := max (cdp + C_fin) Cread + 1
  rw [inTC0_iff]
  refine ⟨dL + 6, C_out, outC, fun n ↦ ?_, fun n ↦ ?_, fun n x ↦ ?_⟩
  -- Step 1: Constant depth bound across embedding, layer stack, and readout.
  · dsimp only [outC]; split_ifs with hn
    · have hembD : ∀ i c k, (embC n i c k).depth ≤ 3 := fun i c k ↦
        depth_lookupCompose_le _ _ _ (d := 0) fun _ ↦ by simp
      have hfinD : ∀ i c k, (finalC n i c k).depth ≤ dL + 3 := fun i c k ↦
        le_trans (depth_composeEquiv_le _ _ _ fun t ↦ hembD t.1 t.2.1 t.2.2)
          (Nat.add_le_add (hDL n i c k) le_rfl)
      exact le_trans (depth_lookupCompose_le _ _ _ fun ck ↦ hfinD _ ck.1 ck.2) (by omega)
    · simp
  -- Step 2: Polynomial total-size bound for composed circuits.
  · dsimp only [outC]; split_ifs with hn
    · have h16 : (1 + 2 ^ 1 + 1) ^ 2 = 16 := by decide
      have hembS : ∀ i c k, (embC n i c k).totalSize ≤ (n + 2) ^ C_emb := fun i c k ↦ by
        refine le_trans (totalSize_lookupCompose_le _ _ _ (S := 0) fun _ ↦ by simp) ?_
        rw [mul_zero, zero_add, h16]
        exact le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left (by omega) 4)
      have hfinS : ∀ i c k, (finalC n i c k).totalSize ≤ (n + 2) ^ C_fin := fun i c k ↦ by
        have hmS : n * (d * p n) * (n + 2) ^ C_emb ≤ (n + 2) ^ (1 + d + cp + C_emb) :=
          poly_state_mul_le_pow (hcp n)
        exact le_trans (totalSize_composeEquiv_le _ _ _ fun t ↦ hembS t.1 t.2.1 t.2.2)
          (le_trans (Nat.add_le_add hmS (hSL n i c k)) (poly_sum_le_pow le_rfl le_rfl))
      have hdps : d * p n * (n + 2) ^ C_fin ≤ (n + 2) ^ (cdp + C_fin) :=
        poly_mul_le_pow (hcdp n) le_rfl
      exact le_trans (totalSize_lookupCompose_le _ _ _ fun ck ↦ hfinS _ ck.1 ck.2)
        (le_trans (Nat.add_le_add hdps (hCread n)) (poly_sum_le_pow le_rfl le_rfl))
    · simp
  -- Step 3: Exact evaluation correctness at designated output token.
  · dsimp only [outC]; split_ifs with hn
    · have hembE : ∀ i c k, (embC n i c k).eval x = embed n i (x i) c k := fun i c k ↦ by
        dsimp only [embC]; rw [eval_lookupCompose]; simp
      have hfinE : ∀ i c k,
          (finalC n i c k).eval x = evalLayers layers n (fun j ↦ embed n j (x j)) i c k :=
        fun i c k ↦ by
          dsimp only [finalC]; rw [eval_composeEquiv]
          have harg : (fun t : Fin n × Fin d × Fin (p n) ↦
              (embC n t.1 t.2.1 t.2.2).eval x) =
              fun t ↦ (fun j ↦ embed n j (x j)) t.1 t.2.1 t.2.2 := by
            ext t; exact hembE t.1 t.2.1 t.2.2
          rw [harg]; exact hEL n (fun j ↦ embed n j (x j)) i c k
      rw [eval_lookupCompose]
      congr 1; ext c k; exact hfinE (outPos n hn) c k
    · simp

end LogPrecisionLayers

/-! ### 3. Fixed-depth log-precision softmax self-attention -/

section LogPrecisionTransformers

/-- A single log-precision attention layer with `h` heads, token state dimension `d`,
state bit-precision `p`, attention weight width `pw`, and value magnitude width `pv`. -/
structure LogPrecisionAttnLayer (d h : ℕ) (p pw pv : ℕ → ℕ) where
  /-- Sequence-length-indexed attention mask (`true` if position `i` attends to `j`). -/
  mask : ∀ n, Fin n → Fin n → Bool
  /-- Quantized nonnegative attention weight between query state `H i` and key state `H j`. -/
  weight : ∀ n, Fin h → Fin n → Fin n → TokenState d (p n) → TokenState d (p n) →
    Fin (pw n) → Bool
  /-- Value sign bit (`true` denotes negative) at head `ℓ`, position `j`, coordinate `c`. -/
  valSign : ∀ n, Fin h → Fin n → TokenState d (p n) → Fin d → Bool
  /-- Value magnitude bits at head `ℓ`, position `j`, coordinate `c`. -/
  valMag : ∀ n, Fin h → Fin n → TokenState d (p n) → Fin d → Fin (pv n) → Bool
  /-- Fixed-precision ratio rounding `(numerator, denominator) ↦ Fin (p n) → Bool`. -/
  normRound : ∀ n, Fin h → Fin d → ℤ → ℕ → Fin (p n) → Bool
  /-- Position-wise residual / MLP / normalization combining `H i` and all `h` head outputs. -/
  mlp : ∀ n, Fin n → TokenState d (p n) → (Fin h → TokenState d (p n)) → TokenState d (p n)

namespace LogPrecisionAttnLayer

variable {d h : ℕ} {p pw pv : ℕ → ℕ}

/-- Unnormalized attention denominator `Z_{n, ℓ, i}` summed over unmasked keys `j`. -/
@[expose] def denom (L : LogPrecisionAttnLayer d h p pw pv)
    (n : ℕ) (ℓ : Fin h) (i : Fin n) (H : SeqState n d (p n)) : ℕ :=
  ∑ j : Fin n, if L.mask n i j then bitVecToNat (L.weight n ℓ i j (H i) (H j)) else 0

/-- Definitional unfolding of `LogPrecisionAttnLayer.denom`. -/
theorem denom_def (L : LogPrecisionAttnLayer d h p pw pv)
    (n : ℕ) (ℓ : Fin h) (i : Fin n) (H : SeqState n d (p n)) :
    L.denom n ℓ i H =
      ∑ j : Fin n, if L.mask n i j then bitVecToNat (L.weight n ℓ i j (H i) (H j)) else 0 := by
  rfl

/-- Unnormalized attention numerator `N_{n, ℓ, i, c}` summed over unmasked keys `j`. -/
@[expose] def numer (L : LogPrecisionAttnLayer d h p pw pv)
    (n : ℕ) (ℓ : Fin h) (i : Fin n) (c : Fin d) (H : SeqState n d (p n)) : ℤ :=
  ∑ j : Fin n,
    if L.mask n i j then
      (bitVecToNat (L.weight n ℓ i j (H i) (H j)) : ℤ) *
        bitVecToInt (L.valSign n ℓ j (H j) c) (L.valMag n ℓ j (H j) c)
    else 0

/-- Definitional unfolding of `LogPrecisionAttnLayer.numer`. -/
theorem numer_def (L : LogPrecisionAttnLayer d h p pw pv)
    (n : ℕ) (ℓ : Fin h) (i : Fin n) (c : Fin d) (H : SeqState n d (p n)) :
    L.numer n ℓ i c H =
      ∑ j : Fin n,
        if L.mask n i j then
          (bitVecToNat (L.weight n ℓ i j (H i) (H j)) : ℤ) *
            bitVecToInt (L.valSign n ℓ j (H j) c) (L.valMag n ℓ j (H j) c)
        else 0 := by rfl

/-- Head output vector at head `ℓ` and position `i` obtained by `L.normRound` on `(N, Z)`. -/
@[expose] def headOut (L : LogPrecisionAttnLayer d h p pw pv)
    (n : ℕ) (ℓ : Fin h) (i : Fin n) (H : SeqState n d (p n)) : TokenState d (p n) :=
  fun c ↦ L.normRound n ℓ c (L.numer n ℓ i c H) (L.denom n ℓ i H)

/-- Definitional unfolding of `LogPrecisionAttnLayer.headOut`. -/
theorem headOut_def (L : LogPrecisionAttnLayer d h p pw pv)
    (n : ℕ) (ℓ : Fin h) (i : Fin n) (H : SeqState n d (p n)) :
    L.headOut n ℓ i H =
      fun c ↦ L.normRound n ℓ c (L.numer n ℓ i c H) (L.denom n ℓ i H) := by rfl

/-- Coordinate projection of `LogPrecisionAttnLayer.headOut`. -/
@[simp, grind =] theorem headOut_apply (L : LogPrecisionAttnLayer d h p pw pv)
    (n : ℕ) (ℓ : Fin h) (i : Fin n) (H : SeqState n d (p n)) (c : Fin d) :
    L.headOut n ℓ i H c = L.normRound n ℓ c (L.numer n ℓ i c H) (L.denom n ℓ i H) := by rfl

/-- Layer evaluation mapping sequence state `H` to the post-MLP sequence state. -/
@[expose] def eval (L : LogPrecisionAttnLayer d h p pw pv)
    (n : ℕ) (H : SeqState n d (p n)) : SeqState n d (p n) :=
  fun i ↦ L.mlp n i (H i) (fun ℓ ↦ L.headOut n ℓ i H)

/-- Definitional unfolding of `LogPrecisionAttnLayer.eval`. -/
theorem eval_def (L : LogPrecisionAttnLayer d h p pw pv)
    (n : ℕ) (H : SeqState n d (p n)) :
    L.eval n H = fun i ↦ L.mlp n i (H i) (fun ℓ ↦ L.headOut n ℓ i H) := by rfl

/-- Position projection of `LogPrecisionAttnLayer.eval`. -/
@[simp, grind =] theorem eval_apply (L : LogPrecisionAttnLayer d h p pw pv)
    (n : ℕ) (H : SeqState n d (p n)) (i : Fin n) :
    L.eval n H i = L.mlp n i (H i) (fun ℓ ↦ L.headOut n ℓ i H) := by rfl

end LogPrecisionAttnLayer

/-- A fixed-depth `D`-layer log-precision transformer language recognizer. -/
structure LogPrecisionTransformer (D d h : ℕ) (p pw pv : ℕ → ℕ) where
  /-- Position-wise input token embedding. -/
  embed : ∀ n, Fin n → Bool → TokenState d (p n)
  /-- Stack of `D` attention layers. -/
  layers : Fin D → LogPrecisionAttnLayer d h p pw pv
  /-- Designated output token position for nonempty inputs (`0 < n`). -/
  outPos : ∀ n, 0 < n → Fin n
  /-- Boolean classification readout at the designated output position. -/
  readout : ∀ n, TokenState d (p n) → Bool
  /-- Output bit on the empty string (`n = 0`). -/
  emptyOut : Bool

namespace LogPrecisionTransformer

/-- `LogPrecisionTransformer` is nontrivial because `emptyOut : Bool` can vary. -/
instance instNontrivial {D d h : ℕ} {p pw pv : ℕ → ℕ} :
    Nontrivial (LogPrecisionTransformer D d h p pw pv) := by
  refine ⟨⟨fun _ _ _ _ _ ↦ false, fun _ ↦ ?_, fun _ hn ↦ ⟨0, hn⟩, fun _ _ ↦ false, false⟩,
    ⟨fun _ _ _ _ _ ↦ false, fun _ ↦ ?_, fun _ hn ↦ ⟨0, hn⟩, fun _ _ ↦ false, true⟩, ?_⟩
  · exact ⟨fun _ _ _ ↦ false, fun _ _ _ _ _ _ _ ↦ false, fun _ _ _ _ _ ↦ false,
      fun _ _ _ _ _ _ ↦ false, fun _ _ _ _ _ _ ↦ false, fun _ _ _ _ _ _ ↦ false⟩
  · exact ⟨fun _ _ _ ↦ false, fun _ _ _ _ _ _ _ ↦ false, fun _ _ _ _ _ ↦ false,
      fun _ _ _ _ _ _ ↦ false, fun _ _ _ _ _ _ ↦ false, fun _ _ _ _ _ _ ↦ false⟩
  · intro heq; have h0 := congrArg emptyOut heq; exact Bool.false_ne_true h0

/-- Language evaluation of a `LogPrecisionTransformer` on input `x : Fin n → Bool`. -/
@[expose] def eval {D d h : ℕ} {p pw pv : ℕ → ℕ}
    (T : LogPrecisionTransformer D d h p pw pv) (n : ℕ) (x : Fin n → Bool) : Bool :=
  if hn : 0 < n then
    T.readout n (evalLayers (fun ℓ m H ↦ (T.layers ℓ).eval m H) n
      (fun i ↦ T.embed n i (x i)) (T.outPos n hn))
  else T.emptyOut

/-- Definitional unfolding of `LogPrecisionTransformer.eval`. -/
theorem eval_def {D d h : ℕ} {p pw pv : ℕ → ℕ}
    (T : LogPrecisionTransformer D d h p pw pv) (n : ℕ) (x : Fin n → Bool) :
    T.eval n x = if hn : 0 < n then
      T.readout n (evalLayers (fun ℓ m H ↦ (T.layers ℓ).eval m H) n
        (fun i ↦ T.embed n i (x i)) (T.outPos n hn))
    else T.emptyOut := by rfl

/-- Evaluation of `LogPrecisionTransformer` at positive length `0 < n`. -/
@[simp, grind =] theorem eval_pos {D d h : ℕ} {p pw pv : ℕ → ℕ}
    (T : LogPrecisionTransformer D d h p pw pv) {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    T.eval n x = T.readout n (evalLayers (fun ℓ m H ↦ (T.layers ℓ).eval m H) n
      (fun i ↦ T.embed n i (x i)) (T.outPos n hn)) := by
  rw [eval_def]; simp only [hn, ↓reduceDIte]

/-- Evaluation of `LogPrecisionTransformer` on the empty string (`n = 0`). -/
@[simp, grind =] theorem eval_zero {D d h : ℕ} {p pw pv : ℕ → ℕ}
    (T : LogPrecisionTransformer D d h p pw pv) (x : Fin 0 → Bool) :
    T.eval 0 x = T.emptyOut := by rfl

end LogPrecisionTransformer

/-- Quantized `pw`-bit nonnegative attention weight encoding `Real.exp s` scaled by
`2 ^ (pw / 2)` and clamped to `2 ^ pw - 1`. -/
@[expose] noncomputable def quantizeExpWeight (pw : ℕ) (s : ℝ) : Fin pw → Bool :=
  natToBitVec pw (min (2 ^ pw - 1) ⌊Real.exp s * (2 ^ (pw / 2) : ℝ)⌋₊)

/-- Definitional unfolding of `Computability.quantizeExpWeight`. -/
theorem quantizeExpWeight_def (pw : ℕ) (s : ℝ) :
    quantizeExpWeight pw s =
      natToBitVec pw (min (2 ^ pw - 1) ⌊Real.exp s * (2 ^ (pw / 2) : ℝ)⌋₊) := by rfl

/-- Decoding `quantizeExpWeight pw s` recovers the clamped quantized exponential value. -/
theorem bitVecToNat_quantizeExpWeight (pw : ℕ) (s : ℝ) :
    bitVecToNat (quantizeExpWeight pw s) =
      min (2 ^ pw - 1) ⌊Real.exp s * (2 ^ (pw / 2) : ℝ)⌋₊ := by
  rw [quantizeExpWeight_def, bitVecToNat_natToBitVec_of_lt]
  have hpow : 1 ≤ 2 ^ pw := Nat.one_le_two_pow
  exact lt_of_le_of_lt (min_le_left _ _) (by omega)

/-- Every quantized exponential weight satisfies the `pw`-bit bound `≤ 2 ^ pw - 1`. -/
theorem bitVecToNat_quantizeExpWeight_le (pw : ℕ) (s : ℝ) :
    bitVecToNat (quantizeExpWeight pw s) ≤ 2 ^ pw - 1 := by
  rw [bitVecToNat_quantizeExpWeight]; exact min_le_left _ _

/-- Fixed-precision signed-magnitude ratio quantization `num / den` into `p` bits:
when `p = m + 1` and `den > 0`, bit `0` stores `decide (num < 0)` and the upper `m` bits encode
`min (2 ^ m - 1) (num.natAbs * 2 ^ (m / 2) / den)` (guarded to `false` when `den = 0`). -/
@[expose] def quantizeRatio : (p : ℕ) → ℤ → ℕ → Fin p → Bool
  | 0, _, _, k => Fin.elim0 k
  | m + 1, num, den, k =>
    if den = 0 then false
    else
      let mag := min (2 ^ m - 1) (num.natAbs * 2 ^ (m / 2) / den)
      Fin.cases (decide (num < 0)) (fun j ↦ natToBitVec m mag j) k

/-- Definitional unfolding of `Computability.quantizeRatio` at width `0`. -/
@[simp, grind =] theorem quantizeRatio_zero (num : ℤ) (den : ℕ) (k : Fin 0) :
    quantizeRatio 0 num den k = Fin.elim0 k := by rfl

/-- Bit `0` of `quantizeRatio (m + 1)` encodes the sign `decide (num < 0)` when `den ≠ 0`. -/
@[simp, grind =] theorem quantizeRatio_succ_zero (m : ℕ) (num : ℤ) (den : ℕ) :
    quantizeRatio (m + 1) num den 0 = if den = 0 then false else decide (num < 0) := by rfl

/-- Bit `j.succ` of `quantizeRatio (m + 1)` encodes bit `j` of the clamped scaled ratio. -/
@[simp, grind =] theorem quantizeRatio_succ_succ (m : ℕ) (num : ℤ) (den : ℕ) (j : Fin m) :
    quantizeRatio (m + 1) num den j.succ =
      if den = 0 then false
      else natToBitVec m (min (2 ^ m - 1) (num.natAbs * 2 ^ (m / 2) / den)) j := by
  dsimp only [quantizeRatio]; split_ifs <;> simp

/-- Guarded totalization: `quantizeRatio p num 0` is identically `false`. -/
@[simp, grind =] theorem quantizeRatio_den_zero (p : ℕ) (num : ℤ) (k : Fin p) :
    quantizeRatio p num 0 k = false := by
  cases p with
  | zero => exact k.elim0
  | succ m => dsimp only [quantizeRatio]; simp

/-- Zero numerator produces an all-`false` output in `quantizeRatio`. -/
@[simp, grind =] theorem quantizeRatio_zero_num (p : ℕ) (den : ℕ) (k : Fin p) :
    quantizeRatio p 0 den k = false := by
  cases p with
  | zero => exact k.elim0
  | succ m =>
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp
    · simp [natToBitVec_apply]

/-- When a nonnegative ratio scales to at least `1` inside `[1, 2 ^ m - 1]`, at least one bit of
`quantizeRatio (m + 1) num den` is `true`. -/
theorem quantizeRatio_exists_true_of_pos {m : ℕ} {num : ℤ} {den : ℕ}
    (hden : 0 < den) (hlow : 1 ≤ num.natAbs * 2 ^ (m / 2) / den)
    (hup : num.natAbs * 2 ^ (m / 2) / den < 2 ^ m) :
    ∃ k : Fin (m + 1), quantizeRatio (m + 1) num den k = true := by
  let q := min (2 ^ m - 1) (num.natAbs * 2 ^ (m / 2) / den)
  have hq : q = num.natAbs * 2 ^ (m / 2) / den := min_eq_right (by omega)
  have hbv : bitVecToNat (natToBitVec m q) = q :=
    bitVecToNat_natToBitVec_of_lt (lt_of_le_of_lt (min_le_left _ _) (by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega))
  by_contra hnone
  push Not at hnone
  have hzero : natToBitVec m q = fun _ ↦ false := by
    ext j
    have hj := hnone j.succ
    rw [quantizeRatio_succ_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hj
    exact Bool.eq_false_iff.mpr hj
  rw [hzero, bitVecToNat_const_false] at hbv
  omega

private lemma bitVecToInt_mul_nat {w : ℕ} (s : Bool) (a : ℕ) (v : Fin w → Bool) :
    (a : ℤ) * bitVecToInt s v =
      if s then -((a * bitVecToNat v : ℕ) : ℤ) else ((a * bitVecToNat v : ℕ) : ℤ) := by
  cases s <;> simp [bitVecToInt_def, Nat.cast_mul, mul_neg]

/-- Every log-precision attention layer is realizable in non-uniform `TC0` (`SeqLayerInTC0`). -/
theorem logPrecisionAttnLayer_seqLayerInTC0 {d h : ℕ} {p pw pv : ℕ → ℕ}
    (hp : IsLogPrecision p) (hpw : IsLogPrecision pw) (hpv : IsLogPrecision pv)
    (L : LogPrecisionAttnLayer d h p pw pv) : SeqLayerInTC0 L.eval := by
  have hp2 : IsLogPrecision (fun n ↦ d * p n + d * p n) :=
    (hp.mul_left d).add (hp.mul_left d)
  have hp_wv : IsLogPrecision (fun n ↦ pw n + pv n) := hpw.add hpv
  have hclog1 : IsLogPrecision (fun n ↦ Nat.clog 2 (n + 1)) := isLogPrecision_clog_add_one
  have hwtot : IsLogPrecision (fun n ↦
      1 + ((pw n + pv n + Nat.clog 2 (n + 1)) + (pw n + Nat.clog 2 (n + 1)))) :=
    (isLogPrecision_const 1).add ((hp_wv.add hclog1).add (hpw.add hclog1))
  have hmlp_w : IsLogPrecision (fun n ↦ d * p n + h * (d * p n)) :=
    (hp.mul_left d).add ((hp.mul_left d).mul_left h)
  obtain ⟨cpw, hcpw⟩ := isLogPrecision_poly_bound hpw
  obtain ⟨cpwv, hcpwv⟩ := isLogPrecision_poly_bound hp_wv
  obtain ⟨cwtot, hcwtot⟩ := isLogPrecision_poly_bound hwtot
  obtain ⟨cmlp, hcmlp⟩ := isLogPrecision_poly_bound hmlp_w
  obtain ⟨Cw2, hCw2⟩ := lookupTable_sq_poly_bound_of_log hp2
  obtain ⟨Cwtot, hCwtot⟩ := lookupTable_sq_poly_bound_of_log hwtot
  obtain ⟨Cmlp, hCmlp⟩ := lookupTable_sq_poly_bound_of_log hmlp_w
  obtain ⟨dZ, CZ, SumZC, hDZ, hSZ, hEZ⟩ :=
    exists_tc0_iteratedAdd (fun n ↦ n) pw 1 cpw
      (fun n ↦ by rw [pow_one]; omega) hcpw
  obtain ⟨dN, CN, SignNC, MagNC, hDSN, hDMN, hSSN, hSMN, hEN⟩ :=
    exists_tc0_intIteratedAdd (fun n ↦ n) (fun n ↦ pw n + pv n) 1 cpwv
      (fun n ↦ by rw [pow_one]; omega) hcpwv
  let W_Z : ℕ → ℕ := fun n ↦ pw n + Nat.clog 2 (n + 1)
  let W_N : ℕ → ℕ := fun n ↦ pw n + pv n + Nat.clog 2 (n + 1)
  let ePair : ∀ n, (Fin d × Fin (p n)) ⊕ (Fin d × Fin (p n)) ≃ Fin (d * p n + d * p n) :=
    fun n ↦ (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let eHeads : ∀ n, (Fin d × Fin (p n)) ⊕ (Fin h × Fin d × Fin (p n)) ≃
      Fin (d * p n + h * (d * p n)) := fun n ↦
    (Equiv.sumCongr finProdFinEquiv
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
      finSumFinEquiv
  let eHeadIn : ∀ n, (Unit ⊕ (Fin (W_N n) ⊕ Fin (W_Z n))) ≃ Fin (1 + (W_N n + W_Z n)) :=
    fun n ↦ (Equiv.sumCongr unitEquivFinOne finSumFinEquiv).trans finSumFinEquiv
  let pairInputs : ∀ n, Fin n → Fin n →
      (Fin d × Fin (p n)) ⊕ (Fin d × Fin (p n)) →
      ThresholdCircuit (Fin n × Fin d × Fin (p n)) := fun n i j s ↦
    match s with
    | .inl (c, k) => inputCircuit (i, c, k)
    | .inr (c, k) => inputCircuit (j, c, k)
  let wCirc : ∀ n, Fin h → Fin n → Fin n → Fin (pw n) →
      ThresholdCircuit (Fin n × Fin d × Fin (p n)) := fun n ℓ i j u ↦
    lookupCompose (ePair n)
      (fun t ↦ L.mask n i j &&
        L.weight n ℓ i j (fun c k ↦ t (.inl (c, k))) (fun c k ↦ t (.inr (c, k))) u)
      (pairInputs n i j)
  let prodCirc : ∀ n, Fin h → Fin n → Fin n → Fin d → Unit ⊕ Fin (pw n + pv n) →
      ThresholdCircuit (Fin n × Fin d × Fin (p n)) := fun n ℓ i j c u ↦
    match u with
    | .inl () =>
      lookupCompose (ePair n)
        (fun t ↦ L.mask n i j && L.valSign n ℓ j (fun c' k' ↦ t (.inr (c', k'))) c)
        (pairInputs n i j)
    | .inr r =>
      lookupCompose (ePair n)
        (fun t ↦
          if L.mask n i j then
            let wi := bitVecToNat
              (L.weight n ℓ i j (fun c' k' ↦ t (.inl (c', k'))) (fun c' k' ↦ t (.inr (c', k'))))
            let vi := bitVecToNat (L.valMag n ℓ j (fun c' k' ↦ t (.inr (c', k'))) c)
            (wi * vi).testBit r.val
          else false)
        (pairInputs n i j)
  let zCirc : ∀ n, Fin h → Fin n → Fin (W_Z n) →
      ThresholdCircuit (Fin n × Fin d × Fin (p n)) := fun n ℓ i u ↦
    composeEquiv finProdFinEquiv (SumZC n u) (fun p' ↦ wCirc n ℓ i p'.1 p'.2)
  let nSignC : ∀ n, Fin h → Fin n → Fin d →
      ThresholdCircuit (Fin n × Fin d × Fin (p n)) := fun n ℓ i c ↦
    composeEquiv ((Equiv.prodCongr (Equiv.refl _) (signedPairEquiv _)).trans finProdFinEquiv)
      (SignNC n) (fun p' ↦ prodCirc n ℓ i p'.1 c p'.2)
  let nMagC : ∀ n, Fin h → Fin n → Fin d → Fin (W_N n) →
      ThresholdCircuit (Fin n × Fin d × Fin (p n)) := fun n ℓ i c u ↦
    composeEquiv ((Equiv.prodCongr (Equiv.refl _) (signedPairEquiv _)).trans finProdFinEquiv)
      (MagNC n u) (fun p' ↦ prodCirc n ℓ i p'.1 c p'.2)
  let headBitC : ∀ n, Fin h → Fin n → Fin d → Fin (p n) →
      ThresholdCircuit (Fin n × Fin d × Fin (p n)) := fun n ℓ i c k ↦
    lookupCompose (eHeadIn n)
      (fun v ↦
        let sN := v (.inl ())
        let mN : Fin (W_N n) → Bool := fun u ↦ v (.inr (.inl u))
        let zV : Fin (W_Z n) → Bool := fun u ↦ v (.inr (.inr u))
        L.normRound n ℓ c (bitVecToInt sN mN) (bitVecToNat zV) k)
      (Sum.elim (fun _ ↦ nSignC n ℓ i c)
        (Sum.elim (nMagC n ℓ i c) (zCirc n ℓ i)))
  let outBitC : ∀ n, Fin n → Fin d → Fin (p n) →
      ThresholdCircuit (Fin n × Fin d × Fin (p n)) := fun n i c k ↦
    lookupCompose (eHeads n)
      (fun v ↦ L.mlp n i (fun c' k' ↦ v (.inl (c', k')))
        (fun ℓ c' k' ↦ v (.inr (ℓ, c', k'))) c k)
      (Sum.elim (fun ck ↦ inputCircuit (i, ck.1, ck.2))
        (fun ℓck ↦ headBitC n ℓck.1 i ℓck.2.1 ℓck.2.2))
  let CZ_full := max (1 + cpw + Cw2) CZ + 1
  let CN_full := max (1 + (1 + cpwv) + Cw2) CN + 1
  let C_head := max (cwtot + max CN_full CZ_full) Cwtot + 1
  let C_out := max (cmlp + C_head) Cmlp + 1
  refine ⟨max dN dZ + 9, C_out, outBitC, fun n i c k ↦ ?_, fun n i c k ↦ ?_,
    fun n H i c k ↦ ?_⟩
  -- Step 1: Constant depth bounds across pairwise lookup, iterated sums, ratio, and MLP.
  · have hpairD : ∀ j s, (pairInputs n i j s).depth ≤ 0 := fun j s ↦ by
      cases s <;> simp [pairInputs]
    have hwD : ∀ ℓ j u, (wCirc n ℓ i j u).depth ≤ 3 := fun ℓ j u ↦
      depth_lookupCompose_le _ _ _ (hpairD j)
    have hprodD : ∀ ℓ j c' u, (prodCirc n ℓ i j c' u).depth ≤ 3 := fun ℓ j c' u ↦ by
      cases u <;> exact depth_lookupCompose_le _ _ _ (hpairD j)
    have hzD : ∀ ℓ u, (zCirc n ℓ i u).depth ≤ dZ + 3 := fun ℓ u ↦
      le_trans (depth_composeEquiv_le _ _ _ fun p' ↦ hwD ℓ p'.1 p'.2)
        (Nat.add_le_add (hDZ n u) le_rfl)
    have hnsD : ∀ ℓ c', (nSignC n ℓ i c').depth ≤ dN + 3 := fun ℓ c' ↦
      le_trans (depth_composeEquiv_le _ _ _ fun p' ↦ hprodD ℓ p'.1 c' p'.2)
        (Nat.add_le_add (hDSN n) le_rfl)
    have hnmD : ∀ ℓ c' u, (nMagC n ℓ i c' u).depth ≤ dN + 3 := fun ℓ c' u ↦
      le_trans (depth_composeEquiv_le _ _ _ fun p' ↦ hprodD ℓ p'.1 c' p'.2)
        (Nat.add_le_add (hDMN n u) le_rfl)
    have hheadD : ∀ ℓ c' k', (headBitC n ℓ i c' k').depth ≤ max dN dZ + 6 := fun ℓ c' k' ↦ by
      refine le_trans (depth_lookupCompose_le _ _ _ (d := max dN dZ + 3) fun s ↦ ?_) (by omega)
      rcases s with _ | (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · exact le_trans (hnsD ℓ c') (by omega)
      · exact le_trans (hnmD ℓ c' _) (by omega)
      · exact le_trans (hzD ℓ _) (by omega)
    refine le_trans (depth_lookupCompose_le _ _ _ (d := max dN dZ + 6) fun s ↦ ?_) (by omega)
    cases s with
    | inl ck => simp
    | inr ℓck => exact hheadD ℓck.1 ℓck.2.1 ℓck.2.2
  -- Step 2: Polynomial total-size bounds at every stage.
  · have hpairS : ∀ j s, (pairInputs n i j s).totalSize ≤ 0 := fun j s ↦ by
      cases s <;> simp [pairInputs]
    have hpairLookupS : ∀ j f,
        (lookupCompose (ePair n) f (pairInputs n i j)).totalSize ≤ (n + 2) ^ Cw2 := fun j f ↦ by
      refine le_trans (totalSize_lookupCompose_le _ _ _ (S := 0) (hpairS j)) ?_
      rw [mul_zero, zero_add]; exact hCw2 n
    have hwS : ∀ ℓ j u, (wCirc n ℓ i j u).totalSize ≤ (n + 2) ^ Cw2 := fun ℓ j u ↦
      hpairLookupS j _
    have hprodS : ∀ ℓ j c' u, (prodCirc n ℓ i j c' u).totalSize ≤ (n + 2) ^ Cw2 :=
        fun ℓ j c' u ↦ by
      cases u <;> exact hpairLookupS j _
    have hn1 : n ≤ (n + 2) ^ 1 := by rw [pow_one]; omega
    have hzS : ∀ ℓ u, (zCirc n ℓ i u).totalSize ≤ (n + 2) ^ CZ_full := fun ℓ u ↦ by
      have hnp : n * pw n * (n + 2) ^ Cw2 ≤ (n + 2) ^ (1 + cpw + Cw2) :=
        poly_mul_le_pow (poly_mul_le_pow hn1 (hcpw n)) le_rfl
      exact le_trans (totalSize_composeEquiv_le _ _ _ fun p' ↦ hwS ℓ p'.1 p'.2)
        (le_trans (Nat.add_le_add hnp (hSZ n u)) (poly_sum_le_pow le_rfl le_rfl))
    have hn1w : n * (1 + (pw n + pv n)) ≤ (n + 2) ^ (1 + (1 + cpwv)) := by
      have h1 : 1 + (pw n + pv n) ≤ (n + 2) ^ (1 + cpwv) := by
        have := hcpwv n
        have hp1 : 1 ≤ (n + 2) ^ cpwv := Nat.one_le_pow _ _ (by omega)
        calc 1 + (pw n + pv n) ≤ 2 * (n + 2) ^ cpwv := by omega
          _ ≤ (n + 2) * (n + 2) ^ cpwv := Nat.mul_le_mul_right _ (by omega)
          _ = (n + 2) ^ (1 + cpwv) := by rw [add_comm 1 cpwv, pow_succ']
      exact poly_mul_le_pow hn1 h1
    have hnsS : ∀ ℓ c', (nSignC n ℓ i c').totalSize ≤ (n + 2) ^ CN_full := fun ℓ c' ↦
      le_trans (totalSize_composeEquiv_le _ _ _ fun p' ↦ hprodS ℓ p'.1 c' p'.2)
        (le_trans (Nat.add_le_add (poly_mul_le_pow hn1w le_rfl) (hSSN n))
          (poly_sum_le_pow le_rfl le_rfl))
    have hnmS : ∀ ℓ c' u, (nMagC n ℓ i c' u).totalSize ≤ (n + 2) ^ CN_full := fun ℓ c' u ↦
      le_trans (totalSize_composeEquiv_le _ _ _ fun p' ↦ hprodS ℓ p'.1 c' p'.2)
        (le_trans (Nat.add_le_add (poly_mul_le_pow hn1w le_rfl) (hSMN n u))
          (poly_sum_le_pow le_rfl le_rfl))
    have hheadS : ∀ ℓ c' k', (headBitC n ℓ i c' k').totalSize ≤ (n + 2) ^ C_head :=
        fun ℓ c' k' ↦ by
      have harg : ∀ s, (Sum.elim (fun _ : Unit ↦ nSignC n ℓ i c')
          (Sum.elim (nMagC n ℓ i c') (zCirc n ℓ i)) s).totalSize ≤
          (n + 2) ^ max CN_full CZ_full := fun s ↦ by
        rcases s with _ | (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr]
        · exact le_trans (hnsS ℓ c') (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
        · exact le_trans (hnmS ℓ c' _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
        · exact le_trans (hzS ℓ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      exact le_trans (totalSize_lookupCompose_le _ _ _ harg)
        (le_trans (Nat.add_le_add (poly_mul_le_pow (hcwtot n) le_rfl) (hCwtot n))
          (poly_sum_le_pow le_rfl le_rfl))
    have hout_arg : ∀ s, (Sum.elim (fun ck : Fin d × Fin (p n) ↦ inputCircuit (i, ck.1, ck.2))
        (fun ℓck : Fin h × Fin d × Fin (p n) ↦ headBitC n ℓck.1 i ℓck.2.1 ℓck.2.2) s).totalSize ≤
        (n + 2) ^ C_head := fun s ↦ by
      cases s with
      | inl ck => simp
      | inr ℓck => exact hheadS ℓck.1 ℓck.2.1 ℓck.2.2
    exact le_trans (totalSize_lookupCompose_le _ _ _ hout_arg)
      (le_trans (Nat.add_le_add (poly_mul_le_pow (hcmlp n) le_rfl) (hCmlp n))
        (poly_sum_le_pow le_rfl le_rfl))
  -- Step 3: Exact evaluation correctness for denominator, numerator, head output, and MLP.
  · let encH : Fin n × Fin d × Fin (p n) → Bool := fun t ↦ H t.1 t.2.1 t.2.2
    have hpairE : ∀ j s, (pairInputs n i j s).eval encH =
        match s with | .inl (c', k') => H i c' k' | .inr (c', k') => H j c' k' := fun j s ↦ by
      cases s <;> simp [pairInputs, encH]
    have hwE : ∀ ℓ j, bitVecToNat (fun u ↦ (wCirc n ℓ i j u).eval encH) =
        if L.mask n i j then bitVecToNat (L.weight n ℓ i j (H i) (H j)) else 0 := fun ℓ j ↦ by
      by_cases hm : L.mask n i j
      · simp only [hm, ↓reduceIte]; congr 1; ext u
        dsimp only [wCirc]; rw [eval_lookupCompose]; simp [hpairE, hm]
      · have hz : (fun u ↦ (wCirc n ℓ i j u).eval encH) = fun _ ↦ false := by
          ext u; dsimp only [wCirc]; rw [eval_lookupCompose]; simp [hm]
        rw [hz, bitVecToNat_const_false, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    have hzE : ∀ ℓ, bitVecToNat (fun u ↦ (zCirc n ℓ i u).eval encH) = L.denom n ℓ i H :=
      fun ℓ ↦ by
        have hev : (fun u ↦ (zCirc n ℓ i u).eval encH) = fun u ↦
            (SumZC n u).eval (fun p' ↦ (wCirc n ℓ i p'.1 p'.2).eval encH) := by
          ext u; exact eval_composeEquiv _ _ _ encH
        rw [hev, hEZ n, L.denom_def]
        exact Finset.sum_congr rfl fun j _ ↦ hwE ℓ j
    have hprodE : ∀ ℓ j c',
        bitVecToInt ((prodCirc n ℓ i j c' (.inl ())).eval encH)
          (fun r ↦ (prodCirc n ℓ i j c' (.inr r)).eval encH) =
        if L.mask n i j then
          (bitVecToNat (L.weight n ℓ i j (H i) (H j)) : ℤ) *
            bitVecToInt (L.valSign n ℓ j (H j) c') (L.valMag n ℓ j (H j) c')
        else 0 := fun ℓ j c' ↦ by
      by_cases hm : L.mask n i j
      · have hsgn : (prodCirc n ℓ i j c' (.inl ())).eval encH =
            L.valSign n ℓ j (H j) c' := by
          dsimp only [prodCirc]; rw [eval_lookupCompose]; simp [hpairE, hm]
        have hlt : bitVecToNat (L.weight n ℓ i j (H i) (H j)) *
            bitVecToNat (L.valMag n ℓ j (H j) c') < 2 ^ (pw n + pv n) := by
          rw [pow_add]
          exact Nat.mul_lt_mul'' (bitVecToNat_lt_two_pow _) (bitVecToNat_lt_two_pow _)
        have hmag : (fun r : Fin (pw n + pv n) ↦
            (prodCirc n ℓ i j c' (.inr r)).eval encH) =
            natToBitVec (pw n + pv n)
              (bitVecToNat (L.weight n ℓ i j (H i) (H j)) *
                bitVecToNat (L.valMag n ℓ j (H j) c')) := by
          ext r; dsimp only [prodCirc]; rw [eval_lookupCompose, natToBitVec_apply]
          simp [hpairE, hm]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), hsgn, hmag, bitVecToInt_def,
          bitVecToNat_natToBitVec_of_lt hlt, bitVecToInt_mul_nat]
      · have hmag : (fun r : Fin (pw n + pv n) ↦
            (prodCirc n ℓ i j c' (.inr r)).eval encH) = fun _ ↦ false := by
          ext r; dsimp only [prodCirc]; rw [eval_lookupCompose]; simp [hm]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), hmag, bitVecToInt_def,
          bitVecToNat_const_false]; simp
    have hnE : ∀ ℓ c',
        bitVecToInt ((nSignC n ℓ i c').eval encH)
          (fun u ↦ (nMagC n ℓ i c' u).eval encH) = L.numer n ℓ i c' H := fun ℓ c' ↦ by
      have hsE : (nSignC n ℓ i c').eval encH =
          (SignNC n).eval (fun p' ↦
            signedInput ((prodCirc n ℓ i p'.1 c' (.inl ())).eval encH)
              (fun r ↦ (prodCirc n ℓ i p'.1 c' (.inr r)).eval encH) p'.2) := by
        dsimp only [nSignC]; rw [eval_composeEquiv]; congr 1; ext ⟨j, u⟩
        cases u with
        | inl u0 => cases u0; rw [signedInput_inl]
        | inr r => rw [signedInput_inr]
      have hmE : (fun u ↦ (nMagC n ℓ i c' u).eval encH) = fun u ↦
          (MagNC n u).eval (fun p' ↦
            signedInput ((prodCirc n ℓ i p'.1 c' (.inl ())).eval encH)
              (fun r ↦ (prodCirc n ℓ i p'.1 c' (.inr r)).eval encH) p'.2) := by
        ext u; dsimp only [nMagC]; rw [eval_composeEquiv]; congr 1; ext ⟨j, u'⟩
        cases u' with
        | inl u0 => cases u0; rw [signedInput_inl]
        | inr r => rw [signedInput_inr]
      have hsum := hEN n (fun j ↦ (prodCirc n ℓ i j c' (.inl ())).eval encH)
        (fun j r ↦ (prodCirc n ℓ i j c' (.inr r)).eval encH)
      dsimp only at hsum
      rw [hsE, hmE, hsum, L.numer_def]
      exact Finset.sum_congr rfl fun j _ ↦ hprodE ℓ j c'
    have hheadE : ∀ ℓ c' k', (headBitC n ℓ i c' k').eval encH = L.headOut n ℓ i H c' k' :=
      fun ℓ c' k' ↦ by
        dsimp only [headBitC]; rw [eval_lookupCompose]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hnE ℓ c', hzE ℓ, L.headOut_apply]
    dsimp only [outBitC]; rw [eval_lookupCompose, L.eval_apply]
    simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1
    · ext c' k'; rw [eval_inputCircuit]
    · ext ℓ c' k'; exact hheadE ℓ c' k'

/-- Fixed-depth log-precision softmax transformers are computable in non-uniform `TC0`. -/
theorem logPrecisionTransformer_inTC0 {D d h : ℕ} {p pw pv : ℕ → ℕ}
    (hp : IsLogPrecision p) (hpw : IsLogPrecision pw) (hpv : IsLogPrecision pv)
    (T : LogPrecisionTransformer D d h p pw pv) : InTC0 T.eval := by
  have hEq : T.eval = fun n x ↦
      if hn : 0 < n then
        T.readout n (evalLayers (fun ℓ m H ↦ (T.layers ℓ).eval m H) n
          (fun i ↦ T.embed n i (x i)) (T.outPos n hn))
      else T.emptyOut :=
    funext fun n ↦ funext fun x ↦ T.eval_def n x
  rw [hEq]
  exact inTC0_of_seqLayers hp T.embed (fun ℓ n H ↦ (T.layers ℓ).eval n H)
    (fun ℓ ↦ logPrecisionAttnLayer_seqLayerInTC0 hp hpw hpv (T.layers ℓ))
    T.outPos T.readout T.emptyOut

private lemma bitVecToNat_quantizeExpWeight_two (b : Bool) :
    bitVecToNat (quantizeExpWeight 2 (if b then (0 : ℝ) else -10)) = if b then 2 else 0 := by
  rw [bitVecToNat_quantizeExpWeight]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hexp_lt : Real.exp (-10 : ℝ) * (2 ^ (2 / 2) : ℝ) < 1 := by
      have h2_lt : (2 : ℝ) < Real.exp 1 := by
        simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      have h2_lt10 : (2 : ℝ) < Real.exp 10 :=
        lt_of_lt_of_le h2_lt (Real.exp_le_exp.mpr (by norm_num))
      have h10 : (2 ^ (2 / 2) : ℝ) = 2 := by norm_num
      rw [h10, Real.exp_neg]
      calc (Real.exp 10)⁻¹ * 2 < (Real.exp 10)⁻¹ * Real.exp 10 :=
            mul_lt_mul_of_pos_left h2_lt10 (inv_pos.mpr (Real.exp_pos 10))
        _ = 1 := inv_mul_cancel₀ (Real.exp_ne_zero 10)
    rw [Nat.floor_eq_zero.mpr hexp_lt]; simp
  · simp [show (2 ^ (2 / 2) : ℝ) = 2 by norm_num]

/-- Concrete `1`-layer `LogPrecisionTransformer` witness with genuine `Real.exp` quantized
attention weights (`quantizeExpWeight`) and `quantizeRatio` normalization computing the `n`-ary
Boolean disjunction `decide (∃ i, x i = true)` in `InTC0`. -/
theorem or_logPrecisionTransformer_witness :
    ∃ T : LogPrecisionTransformer 1 1 1 (fun _ ↦ 3) (fun _ ↦ 2) (fun _ ↦ 2),
      InTC0 T.eval ∧
        ∀ (n : ℕ) (x : Fin n → Bool), T.eval n x = decide (∃ i : Fin n, x i = true) := by
  let layer0 : LogPrecisionAttnLayer 1 1 (fun _ ↦ 3) (fun _ ↦ 2) (fun _ ↦ 2) :=
    { mask := fun _ _ _ ↦ true
      weight := fun _ _ _ _ _ hj ↦ quantizeExpWeight 2 (if hj 0 0 then 0 else -10)
      valSign := fun _ _ _ _ _ ↦ false
      valMag := fun _ _ _ _ _ ↦ natToBitVec 2 1
      normRound := fun _ _ _ num den k ↦ quantizeRatio 3 num den k
      mlp := fun _ _ _ heads ↦ heads 0 }
  let T : LogPrecisionTransformer 1 1 1 (fun _ ↦ 3) (fun _ ↦ 2) (fun _ ↦ 2) :=
    { embed := fun _ _ b _ k ↦ b && decide (k = 0)
      layers := fun _ ↦ layer0
      outPos := fun _ hn ↦ ⟨0, hn⟩
      readout := fun _ tok ↦ tok 0 2
      emptyOut := false }
  refine ⟨T, logPrecisionTransformer_inTC0 (isLogPrecision_const 3) (isLogPrecision_const 2)
      (isLogPrecision_const 2) T, fun n x ↦ ?_⟩
  cases n with
  | zero => simp [T]
  | succ m =>
    let H0 : SeqState (m + 1) 1 3 := fun i _ k ↦ x i && decide (k = 0)
    have hH0 : ∀ j : Fin (m + 1), H0 j 0 0 = x j := fun j ↦ by simp [H0]
    have hden : layer0.denom (m + 1) 0 ⟨0, Nat.succ_pos m⟩ H0 =
        ∑ j : Fin (m + 1), if x j then 2 else 0 := by
      rw [LogPrecisionAttnLayer.denom_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [layer0, ↓reduceIte, hH0 j, bitVecToNat_quantizeExpWeight_two]
    have hnum : layer0.numer (m + 1) 0 ⟨0, Nat.succ_pos m⟩ 0 H0 =
        (layer0.denom (m + 1) 0 ⟨0, Nat.succ_pos m⟩ H0 : ℤ) := by
      rw [LogPrecisionAttnLayer.numer_def, hden, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : bitVecToInt false (natToBitVec 2 1) = 1 := by
        rw [bitVecToInt_false, bitVecToNat_natToBitVec_of_lt (by decide : 1 < 2 ^ 2)]; rfl
      simp only [layer0, ↓reduceIte, hH0 j, bitVecToNat_quantizeExpWeight_two, h1, mul_one]
    have hev : T.eval (m + 1) x =
        quantizeRatio 3 (layer0.denom (m + 1) 0 ⟨0, Nat.succ_pos m⟩ H0 : ℤ)
          (layer0.denom (m + 1) 0 ⟨0, Nat.succ_pos m⟩ H0) 2 := by
      rw [T.eval_pos (Nat.succ_pos m)]
      change (layer0.eval (m + 1) H0) ⟨0, Nat.succ_pos m⟩ 0 2 = _
      rw [LogPrecisionAttnLayer.eval_apply]
      change layer0.headOut (m + 1) 0 ⟨0, Nat.succ_pos m⟩ H0 0 2 = _
      rw [LogPrecisionAttnLayer.headOut_apply]
      change quantizeRatio 3 (layer0.numer (m + 1) 0 ⟨0, Nat.succ_pos m⟩ 0 H0)
        (layer0.denom (m + 1) 0 ⟨0, Nat.succ_pos m⟩ H0) 2 = _
      rw [hnum]
    rw [hev]
    by_cases hex : ∃ i : Fin (m + 1), x i = true
    · rcases hex with ⟨i, hi⟩
      have hpos : 0 < layer0.denom (m + 1) 0 ⟨0, Nat.succ_pos m⟩ H0 := by
        rw [hden]
        have hle := Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ if x j then 2 else 0)
          (fun _ _ ↦ by split_ifs <;> omega) (Finset.mem_univ i)
        simp only [hi, ↓reduceIte] at hle; omega
      have hratio : ((layer0.denom (m + 1) 0 ⟨0, Nat.succ_pos m⟩ H0 : ℤ).natAbs *
          2 ^ (2 / 2) / layer0.denom (m + 1) 0 ⟨0, Nat.succ_pos m⟩ H0) = 2 := by
        rw [Int.natAbs_natCast, show 2 ^ (2 / 2) = 2 by decide,
          Nat.mul_div_cancel_left _ hpos]
      have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
      rw [h2, quantizeRatio_succ_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne'), hratio,
        min_eq_right (by decide : 2 ≤ 2 ^ 2 - 1), decide_eq_true ⟨i, hi⟩, natToBitVec_apply]
      decide
    · have hzero : layer0.denom (m + 1) 0 ⟨0, Nat.succ_pos m⟩ H0 = 0 := by
        rw [hden]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hj : x j ≠ true := fun hj' ↦ hex ⟨j, hj'⟩
          simp [hj]
      rw [hzero, quantizeRatio_den_zero]
      exact (decide_eq_false hex).symm

end LogPrecisionTransformers

end Computability

end
