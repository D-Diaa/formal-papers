module

public import PaperLib.Computability.ProbabilisticPolynomial.BlockDisjunctionSampler
public import PaperLib.Computability.ProbabilisticPolynomial.MetricClosestPair

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subquadratic Randomized Circuits for Bichromatic Hamming Closest and Furthest Pair

This module constructs explicit pairwise Hamming-threshold and zero-padding circuits, bridges
`hammingBlockDisjSamplerCircuit` to the multilinear rectangular evaluator for arbitrary `(s₁, s₂)`
block sizes, and proves subquadratic $n^{2 - 1 / O(c \log^2 c)}$ randomized De Morgan circuit upper
bounds for Bichromatic Hamming Closest Pair and Bichromatic Hamming Furthest Pair on $n$ vectors of
logarithmic dimension $d \le c \log n$.

## Main declarations

* `Computability.hammingDistLeCircuit` and `Computability.bruteForceHammingClosestCircuit`:
  deterministic pairwise and $n \times n$ brute-force Hamming-threshold circuits.
* `Computability.padZeroDimCircuit`: zero-gate isometric hypercube coordinate-padding circuit.
* `Computability.blockDisjSupportFamily` and `Computability.hammingBlockDisj_sampler_acc`:
  factored left/right monomial support family and fair-coin accuracy bridge for `(s₁, s₂)`.
* `Computability.exists_subquadratic_bichromaticHammingClosestPair` and
  `Computability.exists_pure_subquadratic_bichromaticHammingClosestPair`: subquadratic randomized
  circuit bounds for Bichromatic Hamming Closest Pair (uniform polylogarithmic-factor form for all
  $n \ge 2$ and pure-exponent $\lfloor n^{2 - 1 / (U_1 c \log^2 c)} \rfloor_+$ form).
* `Computability.exists_subquadratic_bichromaticHammingFurthestPair` and
  `Computability.exists_pure_subquadratic_bichromaticHammingFurthestPair`: corresponding
  subquadratic randomized circuit bounds for Bichromatic Hamming Furthest Pair.
-/

@[expose] public section

namespace Computability

/-! ### Pairwise Hamming Threshold, Brute-Force Fallback, and Zero-Coordinate Padding -/

/-- De Morgan circuit deciding `hammingCubeDist u v ≤ k` on `Fin d ⊕ Fin d` in at most
$6 (d + 1)^2$ gates. -/
def hammingDistLeCircuit (d k : ℕ) : BooleanCircuit.Circuit (Fin d ⊕ Fin d) :=
  let xorCoords : BooleanCircuit.MultiCircuit (Fin d ⊕ Fin d) (Fin d) :=
    BooleanCircuit.MultiCircuit.ofCircuitFamily fun r : Fin d ↦
      BooleanCircuit.xorCircuit.mapInput fun b : Fin 2 ↦
        if b = 0 then Sum.inl r else Sum.inr r
  ((xorCoords.comp
    (BooleanCircuit.MultiCircuit.ofCircuit
      (BooleanCircuit.atLeastCircuit d (k + 1)))).toCircuit ()).compl

/-- `hammingDistLeCircuit d k` has gate size at most $6 (d + 1)^2$. -/
lemma size_hammingDistLeCircuit_le (d k : ℕ) :
    (hammingDistLeCircuit d k).size ≤ 6 * (d + 1) ^ 2 := by
  simp only [hammingDistLeCircuit, BooleanCircuit.Circuit.size_compl,
    BooleanCircuit.MultiCircuit.size_toCircuit, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_ofCircuit, BooleanCircuit.MultiCircuit.size_ofCircuitFamily,
    BooleanCircuit.Circuit.size_mapInput, BooleanCircuit.size_xorCircuit, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hat := BooleanCircuit.size_atLeastCircuit_le d (k + 1)
  nlinarith

/-- `hammingDistLeCircuit d k` evaluates on `(u, v)` to `decide (hammingCubeDist u v ≤ k)`. -/
lemma eval_hammingDistLeCircuit (d k : ℕ) (u v : Fin d → Bool) :
    (hammingDistLeCircuit d k).eval (Sum.elim u v) = decide (hammingCubeDist u v ≤ k) := by
  simp only [hammingDistLeCircuit, BooleanCircuit.Circuit.eval_compl, bool_compl_eq_not,
    BooleanCircuit.MultiCircuit.eval_toCircuit, BooleanCircuit.MultiCircuit.eval_comp,
    BooleanCircuit.MultiCircuit.eval_ofCircuit]
  rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
  have hnot_at : (BooleanCircuit.atLeastCircuit d (k + 1)).eval
      ((BooleanCircuit.MultiCircuit.ofCircuitFamily fun r : Fin d ↦
        BooleanCircuit.xorCircuit.mapInput fun b : Fin 2 ↦
          if b = 0 then (Sum.inl r : Fin d ⊕ Fin d) else Sum.inr r).eval (Sum.elim u v)) = true ↔
      k + 1 ≤ hammingCubeDist u v := by
    rw [BooleanCircuit.eval_atLeastCircuit_eq_true_iff]
    have hhw : BooleanCircuit.hammingWeight
        ((BooleanCircuit.MultiCircuit.ofCircuitFamily fun r : Fin d ↦
          BooleanCircuit.xorCircuit.mapInput fun b : Fin 2 ↦
            if b = 0 then (Sum.inl r : Fin d ⊕ Fin d) else Sum.inr r).eval (Sum.elim u v)) =
        hammingCubeDist u v := by
      rw [hammingCubeDist_eq_card_filter]
      change (Finset.univ.filter _).card = (Finset.univ.filter _).card
      congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, BooleanCircuit.Circuit.eval_mapInput]
      rw [BooleanCircuit.computes_xorCircuit _]
      cases h1 : u r <;> cases h2 : v r <;> simp [h1, h2]
    rw [hhw]
  rw [hnot_at]
  omega

/-- Deterministic brute-force De Morgan circuit deciding `bichromaticHammingClosestPairBool d k n`
in at most $n^2 (6 (d + 1)^2 + 1)$ gates. -/
noncomputable def bruteForceHammingClosestCircuit (d k n : ℕ) :
    BooleanCircuit.Circuit (BlockVar n n d) :=
  let eqNN : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let pairs : BooleanCircuit.MultiCircuit (BlockVar n n d) (Fin (n * n)) :=
    BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (n * n) ↦
      let ij := eqNN.symm idx
      (hammingDistLeCircuit d k).mapInput fun w ↦
        match w with
        | Sum.inl r => Sum.inl (ij.1, r)
        | Sum.inr r => Sum.inr (ij.2, r)
  (pairs.comp
    (BooleanCircuit.MultiCircuit.ofCircuit
      (BooleanCircuit.bigOrCircuit Finset.univ))).toCircuit ()

/-- `bruteForceHammingClosestCircuit d k n` has gate size at most $n^2 (6 (d + 1)^2 + 1)$. -/
lemma size_bruteForceHammingClosestCircuit_le (d k n : ℕ) :
    (bruteForceHammingClosestCircuit d k n).size ≤ n ^ 2 * (6 * (d + 1) ^ 2 + 1) := by
  simp only [bruteForceHammingClosestCircuit, BooleanCircuit.MultiCircuit.size_toCircuit,
    BooleanCircuit.MultiCircuit.size_comp, BooleanCircuit.MultiCircuit.size_ofCircuit,
    BooleanCircuit.MultiCircuit.size_ofCircuitFamily, BooleanCircuit.Circuit.size_mapInput,
    BooleanCircuit.size_bigOrCircuit, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
    smul_eq_mul]
  have hd := size_hammingDistLeCircuit_le d k
  nlinarith

/-- `bruteForceHammingClosestCircuit d k n` computes `bichromaticHammingClosestPairBool d k n`. -/
lemma eval_bruteForceHammingClosestCircuit (d k n : ℕ) (z : BlockVar n n d → Bool) :
    (bruteForceHammingClosestCircuit d k n).eval z =
      bichromaticHammingClosestPairBool d k n z := by
  simp only [bruteForceHammingClosestCircuit, BooleanCircuit.MultiCircuit.eval_toCircuit,
    BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_ofCircuit]
  rw [Bool.eq_iff_iff, BooleanCircuit.eval_bigOrCircuit_eq_true_iff,
    bichromaticHammingClosestPairBool_def, bichromaticClosestPairBool_eq_true_iff]
  constructor
  · rintro ⟨idx, _, hidx⟩
    let ij := (finProdFinEquiv (m := n) (n := n)).symm idx
    refine ⟨ij.1, ij.2, ?_⟩
    simp only [BooleanCircuit.MultiCircuit.eval_ofCircuitFamily,
      BooleanCircuit.Circuit.eval_mapInput] at hidx
    have hw : (z ∘ fun w : Fin d ⊕ Fin d ↦
          match w with
          | Sum.inl r => Sum.inl (ij.1, r)
          | Sum.inr r => Sum.inr (ij.2, r)) =
        Sum.elim (fun r ↦ z (Sum.inl (ij.1, r))) (fun r ↦ z (Sum.inr (ij.2, r))) := by
      ext (r | r) <;> rfl
    rw [hw, eval_hammingDistLeCircuit, decide_eq_true_eq] at hidx
    exact hidx
  · rintro ⟨i, j, hij⟩
    refine ⟨finProdFinEquiv (i, j), Finset.mem_univ _, ?_⟩
    simp only [BooleanCircuit.MultiCircuit.eval_ofCircuitFamily,
      BooleanCircuit.Circuit.eval_mapInput, finProdFinEquiv.symm_apply_apply]
    have hw : (z ∘ fun w : Fin d ⊕ Fin d ↦
          match w with
          | Sum.inl r => Sum.inl (i, r)
          | Sum.inr r => Sum.inr (j, r)) =
        Sum.elim (fun r ↦ z (Sum.inl (i, r))) (fun r ↦ z (Sum.inr (j, r))) := by
      ext (r | r) <;> rfl
    rw [hw, eval_hammingDistLeCircuit, decide_eq_true_eq]
    exact hij

/-- Zero-gate circuit embedding `BlockVar s₁ s₂ d` into `BlockVar s₁ s₂ d'` by padding coordinates
$r \ge d$ with `false`. -/
def padZeroDimCircuit (s₁ s₂ d d' : ℕ) :
    BooleanCircuit.MultiCircuit (BlockVar s₁ s₂ d) (BlockVar s₁ s₂ d') :=
  let eqL : Fin s₁ × Fin d' ≃ Fin (s₁ * d') := finProdFinEquiv
  let eqR : Fin s₂ × Fin d' ≃ Fin (s₂ * d') := finProdFinEquiv
  let padL : BooleanCircuit.MultiCircuit (BlockVar s₁ s₂ d) (Fin s₁ × Fin d') :=
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (s₁ * d') ↦
      let ir := eqL.symm idx
      if hr : ir.2.val < d then
        BooleanCircuit.Circuit.var (Sum.inl (ir.1, ⟨ir.2.val, hr⟩))
      else
        BooleanCircuit.Circuit.const false).mapOutput eqL
  let padR : BooleanCircuit.MultiCircuit (BlockVar s₁ s₂ d) (Fin s₂ × Fin d') :=
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (s₂ * d') ↦
      let jr := eqR.symm idx
      if hr : jr.2.val < d then
        BooleanCircuit.Circuit.var (Sum.inr (jr.1, ⟨jr.2.val, hr⟩))
      else
        BooleanCircuit.Circuit.const false).mapOutput eqR
  padL.pair padR

@[simp] lemma size_padZeroDimCircuit (s₁ s₂ d d' : ℕ) :
    (padZeroDimCircuit s₁ s₂ d d').size = 0 := by
  simp only [padZeroDimCircuit, BooleanCircuit.MultiCircuit.size_pair,
    BooleanCircuit.MultiCircuit.size_mapOutput, BooleanCircuit.MultiCircuit.size_ofCircuitFamily]
  have hL : (∑ idx : Fin (s₁ * d'),
      (if hr : ((finProdFinEquiv (m := s₁) (n := d')).symm idx).2.val < d then
        BooleanCircuit.Circuit.var
          (Sum.inl (((finProdFinEquiv (m := s₁) (n := d')).symm idx).1,
            ⟨((finProdFinEquiv (m := s₁) (n := d')).symm idx).2.val, hr⟩) : BlockVar s₁ s₂ d)
      else BooleanCircuit.Circuit.const false).size) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl
  have hR : (∑ idx : Fin (s₂ * d'),
      (if hr : ((finProdFinEquiv (m := s₂) (n := d')).symm idx).2.val < d then
        BooleanCircuit.Circuit.var
          (Sum.inr (((finProdFinEquiv (m := s₂) (n := d')).symm idx).1,
            ⟨((finProdFinEquiv (m := s₂) (n := d')).symm idx).2.val, hr⟩) : BlockVar s₁ s₂ d)
      else BooleanCircuit.Circuit.const false).size) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl
  rw [hL, hR]

/-- Zero-padding from dimension $d$ to $d' \ge d$ via `padZeroDimCircuit` preserves pairwise
Hamming distances across all red-blue block pairs. -/
lemma hammingCubeDist_padZeroDim {s₁ s₂ d d' : ℕ} (hdd : d ≤ d')
    (z : BlockVar s₁ s₂ d → Bool) (i : Fin s₁) (j : Fin s₂) :
    hammingCubeDist
      (fun r : Fin d' ↦ (padZeroDimCircuit s₁ s₂ d d').eval z (Sum.inl (i, r)))
      (fun r : Fin d' ↦ (padZeroDimCircuit s₁ s₂ d d').eval z (Sum.inr (j, r))) =
    hammingCubeDist
      (fun r : Fin d ↦ z (Sum.inl (i, r)))
      (fun r : Fin d ↦ z (Sum.inr (j, r))) := by
  rw [hammingCubeDist_eq_card_filter, hammingCubeDist_eq_card_filter]
  refine Finset.card_bij (fun r hr ↦ ⟨r.val, ?_⟩) ?_ ?_ ?_
  · have hne := (Finset.mem_filter.mp hr).2
    by_contra hge
    simp only [padZeroDimCircuit, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
      Sum.elim_inr, BooleanCircuit.MultiCircuit.eval_mapOutput,
      BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, Equiv.symm_apply_apply,
      hge, ↓reduceDIte, BooleanCircuit.Circuit.eval_const] at hne
    exact hne rfl
  · intro r hr
    have hne := (Finset.mem_filter.mp hr).2
    have hlt : r.val < d := by
      by_contra hge
      simp only [padZeroDimCircuit, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
        Sum.elim_inr, BooleanCircuit.MultiCircuit.eval_mapOutput,
        BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, Equiv.symm_apply_apply,
        hge, ↓reduceDIte, BooleanCircuit.Circuit.eval_const] at hne
      exact hne rfl
    simp only [padZeroDimCircuit, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
      Sum.elim_inr, BooleanCircuit.MultiCircuit.eval_mapOutput,
      BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, Equiv.symm_apply_apply,
      hlt, ↓reduceDIte, BooleanCircuit.Circuit.eval_var] at hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  · intro r₁ _ r₂ _ h
    have hv : r₁.val = r₂.val := @congrArg (Fin d) ℕ _ _ Fin.val h
    exact Fin.ext hv
  · intro r hr
    refine ⟨⟨r.val, lt_of_lt_of_le r.isLt hdd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Fin.ext rfl⟩
    simp only [padZeroDimCircuit, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
      Sum.elim_inr, BooleanCircuit.MultiCircuit.eval_mapOutput,
      BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, Equiv.symm_apply_apply,
      r.isLt, ↓reduceDIte, BooleanCircuit.Circuit.eval_var, Fin.eta]
    exact (Finset.mem_filter.mp hr).2

/-- Zero-padding from dimension $d$ to $d' \ge d$ preserves `bichromaticHammingClosestPairBool`. -/
lemma bichromaticHammingClosestPairBool_padZeroDim {n d d' k : ℕ} (hdd : d ≤ d')
    (z : BlockVar n n d → Bool) :
    bichromaticHammingClosestPairBool d' k n ((padZeroDimCircuit n n d d').eval z) =
      bichromaticHammingClosestPairBool d k n z := by
  rw [Bool.eq_iff_iff, bichromaticHammingClosestPairBool_def,
    bichromaticClosestPairBool_eq_true_iff, bichromaticHammingClosestPairBool_def,
    bichromaticClosestPairBool_eq_true_iff]
  simp_rw [hammingCubeDist_padZeroDim hdd z]

/-! ### General `(s₁, s₂)` Support Factorization and Fair-Coin Sampler Accuracy Bridge -/

/-- Splits each monomial support in `blockDisjMonomialUniv s₁ s₂ d (blockDisjBaseDeg s₁ s₂ d)` into
its left (`Fin s₁ × Fin d`) and right (`Fin s₂ × Fin d`) variable subsets. -/
def blockDisjSupportFamily (s₁ s₂ d : ℕ) {M : ℕ}
    (eU : Fin M ≃ blockDisjMonomialUniv s₁ s₂ d (blockDisjBaseDeg s₁ s₂ d)) :
    Fin M → Finset (Fin s₁ × Fin d) × Finset (Fin s₂ × Fin d) := fun u ↦
  ((eU u).1.filterMap (fun w ↦ match w with | Sum.inl a => some a | Sum.inr _ => none)
    (fun a₁ a₂ _ h₁ h₂ ↦ by cases a₁ <;> cases a₂ <;> simp_all),
   (eU u).1.filterMap (fun w ↦ match w with | Sum.inl _ => none | Sum.inr b => some b)
    (fun a₁ a₂ _ h₁ h₂ ↦ by cases a₁ <;> cases a₂ <;> simp_all))

/-- Fair-coin multilinear evaluation accuracy of `hammingBlockDisjSamplerCircuit` over
`blockDisjSupportFamily` for arbitrary `(s₁, s₂)`. -/
theorem hammingBlockDisj_sampler_acc (s₁ s₂ d k : ℕ) {M : ℕ}
    (eU : Fin M ≃ blockDisjMonomialUniv s₁ s₂ d (blockDisjBaseDeg s₁ s₂ d))
    (z₀ : BlockVar s₁ s₂ d → Bool) :
    let 𝒰 := blockDisjSupportFamily s₁ s₂ d eU
    let samp := hammingBlockDisjSamplerCircuit s₁ s₂ d k eU
    3 * (Finset.univ.filter
      fun c₀ : Fin (blockDisjCoinBits s₁ s₂ d) → Bool ↦
        zmod2ToBool (∑ u : Fin M,
          boolBit (ZMod 2) (samp.eval c₀ u) *
            (∏ a ∈ (𝒰 u).1, boolBit (ZMod 2) (z₀ (Sum.inl a))) *
            (∏ b ∈ (𝒰 u).2, boolBit (ZMod 2) (z₀ (Sum.inr b)))) ≠
          metricBlockDisjBool hammingCubeDist k s₁ s₂
            (fun i r ↦ z₀ (Sum.inl (i, r))) (fun j r ↦ z₀ (Sum.inr (j, r)))).card ≤
      Fintype.card (Fin (blockDisjCoinBits s₁ s₂ d) → Bool) := by
  intro 𝒰 samp
  let U_mon := blockDisjMonomialUniv s₁ s₂ d (blockDisjBaseDeg s₁ s₂ d)
  have hpoly_eq : ∀ c₀ : Fin (blockDisjCoinBits s₁ s₂ d) → Bool,
      zmod2ToBool (∑ u : Fin M,
        boolBit (ZMod 2) (samp.eval c₀ u) *
          (∏ a ∈ (𝒰 u).1, boolBit (ZMod 2) (z₀ (Sum.inl a))) *
          (∏ b ∈ (𝒰 u).2, boolBit (ZMod 2) (z₀ (Sum.inr b)))) =
      zmod2ToBool (evalCube (hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c₀))
        z₀) := by
    intro c₀
    congr 1
    let q := hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c₀)
    have hml : HasMultilinearSupport q := hasMultilinearSupport_multilinPoly _
    have hsupp : ∀ m ∈ q.support, m.support ∈ U_mon :=
      fun m hm ↦ mem_blockDisjMonomialUniv_of_mem_support s₁ s₂ d k _ hm
    rw [evalCube_def, MvPolynomial.eval_eq]
    have hsum_U : (∑ m ∈ q.support, q.coeff m * ∏ v ∈ m.support, boolPoint (ZMod 2) z₀ v ^ m v) =
        ∑ S ∈ U_mon, q.coeff (setMonomial S) * ∏ v ∈ S, boolBit (ZMod 2) (z₀ v) := by
      let emb : U_mon ↪ BlockVar s₁ s₂ d →₀ ℕ :=
        ⟨fun S ↦ setMonomial S.1, fun S₁ S₂ h ↦ Subtype.ext (by
          have h' : setMonomial S₁.1 = setMonomial S₂.1 := h
          rw [← support_setMonomial S₁.1, ← support_setMonomial S₂.1, h'])⟩
      have hsub_supp : q.support ⊆ Finset.univ.map emb := by
        intro m hm
        refine Finset.mem_map.mpr ⟨⟨m.support, hsupp m hm⟩, Finset.mem_univ _, ?_⟩
        ext v
        change setMonomial m.support v = m v
        rw [setMonomial_apply]
        by_cases hv : v ∈ m.support
        · rw [hasMultilinearSupport_def] at hml
          have hle1 := hml m hm v
          have hne := Finsupp.mem_support_iff.mp hv
          simp [hv]; omega
        · simp [hv, Finsupp.notMem_support_iff.mp hv]
      rw [Finset.sum_subset hsub_supp (fun m _ hm ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
        Finset.sum_map, ← Finset.sum_attach U_mon]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      congr 1
      change (∏ v ∈ (setMonomial S.1).support,
        boolPoint (ZMod 2) z₀ v ^ (setMonomial S.1) v) = _
      rw [support_setMonomial]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      simp only [setMonomial_apply, hv, ↓reduceIte, pow_one, boolPoint_apply]
    have heqv := Fintype.sum_equiv eU
      (fun u ↦ q.coeff (setMonomial (eU u).1) * ∏ v ∈ (eU u).1, boolBit (ZMod 2) (z₀ v))
      (fun S ↦ q.coeff (setMonomial S.1) * ∏ v ∈ S.1, boolBit (ZMod 2) (z₀ v))
      (fun _ ↦ rfl)
    rw [hsum_U, ← Finset.sum_attach U_mon, ← Finset.univ_eq_attach, ← heqv]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show samp.eval c₀ u = zmod2ToBool (q.coeff (setMonomial (eU u).1)) from
      eval_hammingBlockDisjSamplerCircuit s₁ s₂ d k eU c₀ u, boolBit_zmod2ToBool, mul_assoc]
    congr 1
    have hpart : (eU u).1 =
        ((𝒰 u).1.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
          ((𝒰 u).2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext (a | b) <;> simp [𝒰, blockDisjSupportFamily]
    have hdisj : Disjoint ((𝒰 u).1.map ⟨Sum.inl, Sum.inl_injective⟩)
        ((𝒰 u).2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
      cases h
    conv_rhs => rw [hpart, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    rfl
  have hbase := card_bad_decodeBlockDisjCoins_le s₁ s₂ d k z₀
  refine (Nat.mul_le_mul_left 3 (le_of_eq (congrArg Finset.card ?_))).trans hbase
  ext c₀
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpoly_eq c₀]
  have hiff : ∀ x : ZMod 2, ∀ b : Bool, (zmod2ToBool x ≠ b) ↔ (x ≠ boolBit (ZMod 2) b) :=
    fun x b ↦ not_congr ⟨fun h ↦ by rw [← h, boolBit_zmod2ToBool],
      fun h ↦ by rw [h, zmod2ToBool_boolBit]⟩
  rw [hiff]
  rfl

/-! ### Subquadratic Binomial, Small-`s`, and Large-`s` Gate-Size Lemmas -/

private lemma div_rpow_mono_on {M r x : ℝ} (hr : 1 ≤ r) (hrx : r ≤ x)
    (hxM : Real.exp 1 * x ≤ M) :
    (M / r) ^ r ≤ (M / x) ^ x := by
  have hr_pos : 0 < r := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le hr_pos hrx
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos he_pos hx_pos) hxM
  have hlog_Mx_ge : 1 ≤ Real.log (M / x) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log he_pos ((le_div_iff₀ hx_pos).mpr hxM)
  have hlog_xr : r * Real.log (x / r) ≤ x - r := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hr_pos)
    have h2 : r * (x / r - 1) = x - r := by field_simp [hr_pos.ne']
    nlinarith
  have hlog_cmp : Real.log (M / r) * r ≤ Real.log (M / x) * x := by
    have hsplit : M / r = (M / x) * (x / r) := by field_simp [hx_pos.ne', hr_pos.ne']
    rw [hsplit, Real.log_mul (div_pos hM_pos hx_pos).ne' (div_pos hx_pos hr_pos).ne']
    nlinarith
  rw [Real.rpow_def_of_pos (div_pos hM_pos hr_pos), Real.rpow_def_of_pos (div_pos hM_pos hx_pos)]
  exact Real.exp_le_exp.mpr hlog_cmp

/-- Numerical lower bound $1 < 2 \log 2$ (equivalently $\log 2 > 1 / 2$). -/
lemma two_log_two_gt_one : 1 < 2 * Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

/-- Natural logarithm upper bound $\log n \le \lfloor \log_2(n + 2) \rfloor + 3$ for $n \ge 1$. -/
lemma log_nat_le_log2_add_three {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (Nat.log 2 (n + 2) + 3 : ℝ) := by
  have hlt2 : n < 2 ^ (Nat.log 2 (n + 2) + 1) :=
    lt_trans (by omega : n < n + 2) (Nat.lt_pow_succ_log_self (by norm_num) (n + 2))
  have hr : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1) := by exact_mod_cast hlt2.le
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hl
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  push_cast at hl ⊢
  nlinarith

/-- Subquadratic binomial bound
$\binom{2 d'}{\lfloor 80000 \sqrt{d' \log s} \rfloor_+} \le n^{1/40}$ for $d' \le 2 c \log n$ and
$1 \le s \le n^{1 / (8 u c \log^2 c)}$. -/
lemma binom_subquad_bound {u₀ u c : ℝ} {n d' : ℕ}
    (hu₀ : ∀ ⦃u' c' : ℝ⦄, u₀ ≤ u' → 2 ≤ c' →
      let δ := (120000 : ℝ) / (Real.sqrt u' * Real.log c')
      δ * Real.log (6 * c' / δ) ≤ (1 / 40 : ℝ) ∧
        (120000 : ℝ) ^ 2 / (u' * c' * (Real.log c') ^ 2) < c')
    (hu_ge : u₀ ≤ u) (hu_big : (120000 : ℝ) ^ 2 ≤ u) (hc : 2 ≤ c) (hn : 2 ≤ n)
    (hd'_lt : (d' : ℝ) ≤ 2 * c * Real.log (n : ℝ))
    {s : ℕ} (hs_pos : 1 ≤ s)
    (hs_le : (s : ℝ) ≤ (n : ℝ) ^ (1 / (8 * u * c * (Real.log c) ^ 2))) :
    ((2 * d').choose ⌊80000 * Real.sqrt ((d' : ℝ) * Real.log (s : ℝ))⌋₊ : ℝ) ≤
      (n : ℝ) ^ (1 / 40 : ℝ) := by
  let r := ⌊80000 * Real.sqrt ((d' : ℝ) * Real.log (s : ℝ))⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  by_cases hr0 : r = 0
  · dsimp only [r] at hr0
    rw [hr0, Nat.choose_zero_right, Nat.cast_one]
    exact Real.one_le_rpow hn1 (by positivity)
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    let c' := 2 * c
    have hc'2 : 2 ≤ c' := by dsimp only [c']; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogc_ge : Real.log 2 ≤ Real.log c := Real.log_le_log (by norm_num) hc
    have hlogc_pos : 0 < Real.log c := lt_of_lt_of_le hlog2_pos hlogc_ge
    have hlogc'_le : Real.log c' ≤ 2 * Real.log c := by
      dsimp only [c']
      rw [Real.log_mul (by norm_num) (by linarith)]
      linarith
    have hlogc'_pos : 0 < Real.log c' :=
      lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) hc'2)
    let α := 8 * u * c * (Real.log c) ^ 2
    let u_eff := α / (c' * (Real.log c') ^ 2)
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_big
    have hueff_ge : u ≤ u_eff := by
      dsimp only [u_eff]
      rw [le_div_iff₀ (by positivity)]
      have hsq : (Real.log c') ^ 2 ≤ 4 * (Real.log c) ^ 2 := by
        calc (Real.log c') ^ 2 ≤ (2 * Real.log c) ^ 2 :=
              pow_le_pow_left₀ hlogc'_pos.le hlogc'_le 2
          _ = 4 * (Real.log c) ^ 2 := by ring
      calc u * (c' * (Real.log c') ^ 2)
          = 2 * u * c * (Real.log c') ^ 2 := by dsimp only [c']; ring
        _ ≤ 2 * u * c * (4 * (Real.log c) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = α := by dsimp only [α]; ring
    have hparam := (hu₀ (hu_ge.trans hueff_ge) hc'2).1
    let δ := (120000 : ℝ) / (Real.sqrt u_eff * Real.log c')
    have hlogs_le : Real.log (s : ℝ) ≤ Real.log (n : ℝ) / α := by
      have h1 := Real.log_le_log (by positivity) hs_le
      rw [Real.log_rpow hn_pos] at h1
      exact h1.trans_eq (by dsimp only [α]; ring)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      lt_of_lt_of_le hlog2_pos
        (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn))
    have hα_eq : α = u_eff * c' * (Real.log c') ^ 2 := by
      dsimp only [u_eff]
      field_simp [hlogc'_pos.ne', (by positivity : (0 : ℝ) < c').ne']
    have hr_le_x : (r : ℝ) ≤ δ * Real.log (n : ℝ) := by
      refine (Nat.floor_le (by positivity)).trans ?_
      have hprod : (d' : ℝ) * Real.log (s : ℝ) ≤
          2 * (Real.log (n : ℝ)) ^ 2 / (u_eff * (Real.log c') ^ 2) := by
        have hls_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs_pos)
        calc (d' : ℝ) * Real.log (s : ℝ)
            ≤ (2 * c * Real.log (n : ℝ)) * (Real.log (n : ℝ) / α) :=
              mul_le_mul hd'_lt hlogs_le hls_nn (by positivity)
          _ = (c' * (Real.log (n : ℝ)) ^ 2) / (u_eff * c' * (Real.log c') ^ 2) := by
              rw [hα_eq]; dsimp only [c']; ring
          _ = (Real.log (n : ℝ)) ^ 2 / (u_eff * (Real.log c') ^ 2) := by
              field_simp [(by positivity : (0 : ℝ) < c').ne',
                (by positivity : (0 : ℝ) < u_eff).ne', hlogc'_pos.ne']
          _ ≤ 2 * ((Real.log (n : ℝ)) ^ 2 / (u_eff * (Real.log c') ^ 2)) := by
              have h0 : 0 ≤ (Real.log (n : ℝ)) ^ 2 / (u_eff * (Real.log c') ^ 2) := by positivity
              linarith only [h0]
          _ = 2 * (Real.log (n : ℝ)) ^ 2 / (u_eff * (Real.log c') ^ 2) := by ring
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 80000),
        ← Real.sqrt_sq (by positivity : 0 ≤ δ * Real.log (n : ℝ)), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      calc (80000 : ℝ) ^ 2 * ((d' : ℝ) * Real.log (s : ℝ))
          ≤ (80000 : ℝ) ^ 2 * (2 * (Real.log (n : ℝ)) ^ 2 / (u_eff * (Real.log c') ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = ((80000 : ℝ) ^ 2 * 2) * ((Real.log (n : ℝ)) ^ 2 / (u_eff * (Real.log c') ^ 2)) := by
            ring
        _ ≤ (120000 : ℝ) ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (u_eff * (Real.log c') ^ 2)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (δ * Real.log (n : ℝ)) ^ 2 := by
            dsimp only [δ]
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (lt_of_lt_of_le hu_pos hueff_ge).le]
            ring
    let M_val := 6 * c' * Real.log (n : ℝ)
    have hchoose_r : ((2 * d').choose r : ℝ) ≤ (M_val / (r : ℝ)) ^ (r : ℝ) := by
      have h1 := choose_mul_pow_le_three_mul_pow (2 * d') r
      have hreal1 : ((2 * d').choose r : ℝ) * ((r : ℝ) ^ r) ≤ ((6 * d' : ℕ) : ℝ) ^ r := by
        have h6 : 3 * (2 * d') = 6 * d' := by ring
        rw [h6] at h1; exact_mod_cast h1
      have h6d_le : ((6 * d' : ℕ) : ℝ) ≤ M_val := by push_cast; dsimp only [M_val, c']; linarith
      rw [Real.rpow_natCast, div_pow, le_div_iff₀ (pow_pos (by positivity) r)]
      exact hreal1.trans (pow_le_pow_left₀ (by positivity) h6d_le r)
    have hexp_cond : Real.exp 1 * (δ * Real.log (n : ℝ)) ≤ M_val := by
      have hδ_le : δ ≤ 2 := by
        dsimp only [δ]
        have hsu_ge : (120000 : ℝ) ≤ Real.sqrt u_eff := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 120000)]
          exact Real.sqrt_le_sqrt (hu_big.trans hueff_ge)
        have h2l : 1 < 2 * Real.log c' :=
          lt_of_lt_of_le two_log_two_gt_one
            (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hc'2) (by norm_num))
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have he4 : Real.exp 1 ≤ 4 := by
        have h14 : (1 : ℝ) ≤ Real.log 4 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
          norm_num
          exact two_log_two_gt_one.le
        calc Real.exp 1 ≤ Real.exp (Real.log 4) := Real.exp_le_exp.mpr h14
          _ = 4 := Real.exp_log (by norm_num)
      dsimp only [M_val, c']; nlinarith
    calc ((2 * d').choose r : ℝ)
        ≤ (M_val / (r : ℝ)) ^ (r : ℝ) := hchoose_r
      _ ≤ (M_val / (δ * Real.log (n : ℝ))) ^ (δ * Real.log (n : ℝ)) :=
          div_rpow_mono_on (by exact_mod_cast hr1) hr_le_x hexp_cond
      _ = (6 * c' / δ) ^ (δ * Real.log (n : ℝ)) := by
          dsimp only [M_val]; rw [show 6 * c' * Real.log (n : ℝ) / (δ * Real.log (n : ℝ)) =
            6 * c' / δ by field_simp [hlogn_pos.ne']]
      _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
          have h6pos : 0 < 6 * c' / δ := by
            have : 0 < δ := by dsimp only [δ]; positivity
            positivity
          rw [Real.rpow_def_of_pos h6pos, Real.rpow_def_of_pos hn_pos]
          refine Real.exp_le_exp.mpr ?_
          rw [show Real.log (6 * c' / δ) * (δ * Real.log (n : ℝ)) =
            (δ * Real.log (6 * c' / δ)) * Real.log (n : ℝ) by ring, mul_comm (Real.log (n : ℝ))]
          exact mul_le_mul_of_nonneg_right hparam hlogn_pos.le

private lemma subquad_small_s_gate_bound {n d : ℕ} {c α C₀ : ℝ}
    (hn : 2 ≤ n) (hc : 2 ≤ c) (hd : (d : ℝ) ≤ c * Real.log (n : ℝ))
    (hC₀ : (256 * 28 : ℝ) ≤ C₀)
    (hs_small : (n : ℝ) ^ (1 / α) < 16) :
    n ^ 2 * (6 * (d + 1) ^ 2 + 1) ≤
      ⌈C₀ * c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 * (n : ℝ) ^ (2 - 2 / α)⌉₊ := by
  apply Nat.cast_le (α := ℝ).mp
  refine le_trans ?_ (Nat.le_ceil _)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let s_real := (n : ℝ) ^ (1 / α)
  have hn2_le : ((n ^ 2 : ℕ) : ℝ) ≤ 256 * (n : ℝ) ^ (2 - 2 / α) := by
    have hsplit : ((n ^ 2 : ℕ) : ℝ) = s_real ^ 2 * (n : ℝ) ^ (2 - 2 / α) := by
      dsimp only [s_real]
      rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; ring
    rw [hsplit]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hs_nn : 0 ≤ s_real := by dsimp only [s_real]; positivity
    nlinarith
  have hlogn_le := log_nat_le_log2_add_three hn1
  have hclogn_gt1 : 1 < c * Real.log (n : ℝ) := by
    have h1 := two_log_two_gt_one
    have hln : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    nlinarith
  have hd1_le : ((6 * (d + 1) ^ 2 + 1 : ℕ) : ℝ) ≤
      28 * c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 := by
    have hd1 : (d + 1 : ℝ) ≤ 2 * c * (Nat.log 2 (n + 2) + 3 : ℝ) := by
      have : (d : ℝ) + 1 ≤ 2 * c * Real.log (n : ℝ) := by linarith
      have : 2 * c * Real.log (n : ℝ) ≤ 2 * c * (Nat.log 2 (n + 2) + 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hlogn_le (by positivity)
      linarith
    have hc2_5 : c ^ 2 ≤ c ^ 5 := pow_le_pow_right₀ (by linarith) (by omega)
    have hLn1 : (1 : ℝ) ≤ (Nat.log 2 (n + 2) + 3 : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
    have hL2_7 : (Nat.log 2 (n + 2) + 3 : ℝ) ^ 2 ≤ (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 :=
      pow_le_pow_right₀ hLn1 (by omega)
    have hsq : ((d + 1 : ℝ)) ^ 2 ≤ 4 * c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 := by
      calc (d + 1 : ℝ) ^ 2
          ≤ (2 * c * (Nat.log 2 (n + 2) + 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hd1 2
        _ = 4 * c ^ 2 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 2 := by ring
        _ ≤ 4 * c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc2_5 (by positivity)) hL2_7
              (by positivity) (by positivity)
    have h1_le : (1 : ℝ) ≤ c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hLn1)
    push_cast; linarith
  push_cast
  calc ((n : ℝ) ^ 2) * (6 * ((d : ℝ) + 1) ^ 2 + 1)
      ≤ (256 * (n : ℝ) ^ (2 - 2 / α)) * (28 * c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7) :=
        mul_le_mul (by exact_mod_cast hn2_le) (by exact_mod_cast hd1_le)
          (by positivity) (by positivity)
    _ ≤ C₀ * c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 * (n : ℝ) ^ (2 - 2 / α) := by
        have hpos_r : 0 ≤ c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 * (n : ℝ) ^ (2 - 2 / α) := by
          positivity
        nlinarith

private lemma subquad_large_s_post_bound {g t s d' S_dist : ℕ} {c L_n : ℝ}
    (hs1 : 1 ≤ s) (hc : 2 ≤ c) (hL_ge3 : 3 ≤ L_n)
    (ht_le : (2 * t + 2 : ℝ) ≤ 44 * L_n) (hd'1_le : (d' + 1 : ℝ) ≤ 3 * c * L_n)
    (hs2_le_g : (s : ℝ) ^ 2 ≤ (g : ℝ)) (hSdist : S_dist ≤ 6 * (d' + 1) ^ 2) :
    ((2 * (g * g) * (2 * t + 2) ^ 2 + 16 * g ^ 2 + 10 * g * s * d' +
      s ^ 2 * (S_dist + 1) : ℕ) : ℝ) ≤ 10000 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by
  have hc_ge1 : (1 : ℝ) ≤ c ^ 5 := one_le_pow₀ (by linarith)
  have h1_cL7 : (1 : ℝ) ≤ c ^ 5 * L_n ^ 7 :=
    one_le_mul_of_one_le_of_one_le hc_ge1 (one_le_pow₀ (by linarith))
  have hL2_7 : L_n ^ 2 ≤ c ^ 5 * L_n ^ 7 :=
    (pow_le_pow_right₀ (by linarith) (by omega)).trans
      (le_mul_of_one_le_left (by positivity) hc_ge1)
  have hamp_t : ((2 * (g * g) * (2 * t + 2) ^ 2 : ℕ) : ℝ) ≤
      4000 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by
    have hp : ((2 * t + 2 : ℕ) : ℝ) ^ 2 ≤ (44 * L_n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht_le) 2
    push_cast
    calc 2 * ((g : ℝ) * (g : ℝ)) * ((2 * (t : ℝ) + 2) ^ 2)
        ≤ 2 * ((g : ℝ) * (g : ℝ)) * (44 * L_n) ^ 2 :=
          mul_le_mul_of_nonneg_left (by simpa using hp) (by positivity)
      _ = 3872 * ((g : ℝ) * (g : ℝ)) * L_n ^ 2 := by ring
      _ ≤ 4000 * ((g + 1 : ℝ)) ^ 2 * (c ^ 5 * L_n ^ 7) :=
          mul_le_mul (by nlinarith) hL2_7 (by positivity) (by positivity)
      _ = 4000 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by ring
  have hgs_t : (10 * (g : ℝ) * (s : ℝ) * (d' : ℝ)) ≤
      100 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by
    have hs_le_g : (s : ℝ) ≤ (g : ℝ) :=
      (show (s : ℝ) ≤ (s : ℝ) ^ 2 by
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        nlinarith).trans hs2_le_g
    have hc1_5 : c ≤ c ^ 5 := le_self_pow₀ (by linarith) (by omega)
    have hL1_7 : L_n ≤ L_n ^ 7 := le_self_pow₀ (by linarith) (by omega)
    have hd'_cL7 : (d' : ℝ) ≤ 3 * c ^ 5 * L_n ^ 7 := by
      have : (d' : ℝ) ≤ 3 * c * L_n := by linarith
      calc (d' : ℝ) ≤ 3 * (c * L_n) := by linarith
        _ ≤ 3 * (c ^ 5 * L_n ^ 7) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hc1_5 hL1_7 (by positivity) (by positivity))
              (by norm_num)
        _ = 3 * c ^ 5 * L_n ^ 7 := by ring
    have hgs : (g : ℝ) * (s : ℝ) ≤ ((g + 1 : ℝ)) ^ 2 := by nlinarith
    calc 10 * (g : ℝ) * (s : ℝ) * (d' : ℝ)
        = 10 * ((g : ℝ) * (s : ℝ)) * (d' : ℝ) := by ring
      _ ≤ 10 * ((g + 1 : ℝ)) ^ 2 * (3 * c ^ 5 * L_n ^ 7) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgs (by norm_num)) hd'_cL7
            (by positivity) (by positivity)
      _ ≤ 100 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by
          have : 0 ≤ c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by positivity
          linarith
  have hdist_t : ((s ^ 2 * (S_dist + 1) : ℕ) : ℝ) ≤
      1000 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by
    have hs2_g2 : (s : ℝ) ^ 2 ≤ ((g + 1 : ℝ)) ^ 2 := hs2_le_g.trans (by nlinarith)
    have hd_r : (S_dist : ℝ) ≤ 6 * (d' + 1 : ℝ) ^ 2 := by exact_mod_cast hSdist
    have hd2 : (S_dist : ℝ) + 1 ≤ 60 * c ^ 5 * L_n ^ 7 := by
      have hsq : (d' + 1 : ℝ) ^ 2 ≤ 9 * c ^ 2 * L_n ^ 2 := by
        calc (d' + 1 : ℝ) ^ 2 ≤ (3 * c * L_n) ^ 2 := pow_le_pow_left₀ (by positivity) hd'1_le 2
          _ = 9 * c ^ 2 * L_n ^ 2 := by ring
      have hc2_5 : c ^ 2 ≤ c ^ 5 := pow_le_pow_right₀ (by linarith) (by omega)
      have hL2 : L_n ^ 2 ≤ L_n ^ 7 := pow_le_pow_right₀ (by linarith) (by omega)
      have hcl27 : c ^ 2 * L_n ^ 2 ≤ c ^ 5 * L_n ^ 7 :=
        mul_le_mul hc2_5 hL2 (by positivity) (by positivity)
      linarith
    push_cast
    calc (s : ℝ) ^ 2 * ((S_dist : ℝ) + 1)
        ≤ ((g + 1 : ℝ)) ^ 2 * (60 * c ^ 5 * L_n ^ 7) :=
          mul_le_mul hs2_g2 hd2 (by positivity) (by positivity)
      _ ≤ 1000 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by
          have : 0 ≤ c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by positivity
          linarith
  have h16 : 16 * (g : ℝ) ^ 2 ≤ 16 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by
    have hg2 : (g : ℝ) ^ 2 ≤ ((g + 1 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only []) 2
    calc 16 * (g : ℝ) ^ 2 ≤ 16 * ((g + 1 : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hg2 (by norm_num)
      _ ≤ 16 * ((c ^ 5 * L_n ^ 7) * ((g + 1 : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1_cL7) (by norm_num)
      _ = 16 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by ring
  have hpos_r : 0 ≤ c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by positivity
  have hsum4 : ((2 * (g * g) * (2 * t + 2) ^ 2 : ℕ) : ℝ) + (16 * (g : ℝ) ^ 2) +
      (10 * (g : ℝ) * (s : ℝ) * (d' : ℝ)) + ((s ^ 2 * (S_dist + 1) : ℕ) : ℝ) ≤
      10000 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by
    linarith only [hamp_t, h16, hgs_t, hdist_t, hpos_r]
  push_cast at hsum4 ⊢
  exact hsum4

private lemma closestPair_single_gate_real_le {s g d' M S_samp : ℕ} {c L_n : ℝ}
    (hs1 : 1 ≤ s) (hc : 2 ≤ c) (hL_ge3 : 3 ≤ L_n)
    (hd'1_le : (d' + 1 : ℝ) ≤ 3 * c * L_n)
    (hlogg_le : (Nat.log 2 (g + 2) + 3 : ℝ) ≤ L_n)
    (hsM_le_g : (s : ℝ) * (M : ℝ) ≤ (g : ℝ))
    (hs2_le_g : (s : ℝ) ^ 2 ≤ (g : ℝ))
    (hM_le_g : (M : ℝ) ≤ (g : ℝ))
    (hSsamp : S_samp ≤ 4 * M ^ 2 + 46 * M * (s * s + 1) * (d' + 1) ^ 5 + 156 * (d' + 1) ^ 5) :
    ((S_samp + 200000000 * (g + 1) ^ 2 * (Nat.log 2 (g + 2) + 3) ^ 6 +
        (2 * (s * d') + 1) * g * M : ℕ) : ℝ) ≤
      210000000 * (c ^ 5 * L_n ^ 6 * ((g + 1 : ℝ)) ^ 2) := by
  let S_single := S_samp +
    200000000 * (g + 1) ^ 2 * (Nat.log 2 (g + 2) + 3) ^ 6 + (2 * (s * d') + 1) * g * M
  have hc_ge1 : (1 : ℝ) ≤ c ^ 5 := one_le_pow₀ (by linarith)
  have hd'5_le : ((d' + 1 : ℝ)) ^ 5 ≤ 243 * c ^ 5 * L_n ^ 5 := by
    calc ((d' + 1 : ℝ)) ^ 5 ≤ (3 * c * L_n) ^ 5 := pow_le_pow_left₀ (by positivity) hd'1_le 5
      _ = 243 * c ^ 5 * L_n ^ 5 := by ring
  let W6 := c ^ 5 * L_n ^ 6 * ((g + 1 : ℝ)) ^ 2
  have hW6_nn : 0 ≤ W6 := by dsimp only [W6]; positivity
  have hMs : (S_samp : ℝ) ≤ 250000 * W6 := by
    have h1 : (S_samp : ℝ) ≤ 4 * (M : ℝ) ^ 2 +
        46 * (M : ℝ) * ((s : ℝ) ^ 2 + 1) * ((d' + 1 : ℝ)) ^ 5 + 156 * ((d' + 1 : ℝ)) ^ 5 := by
      exact_mod_cast (by simpa [sq] using hSsamp)
    have hM2_g2 : (M : ℝ) ^ 2 ≤ ((g + 1 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hM_le_g]) 2
    have hMs2 : (M : ℝ) * ((s : ℝ) ^ 2 + 1) ≤ 2 * ((g + 1 : ℝ)) ^ 2 := by
      have hs1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hs_le_g : (s : ℝ) ≤ (g : ℝ) := (le_self_pow₀ hs1_r (by omega)).trans hs2_le_g
      have hprod : (M : ℝ) * (s : ℝ) ^ 2 ≤ (g : ℝ) * (g : ℝ) := by
        rw [show (M : ℝ) * (s : ℝ) ^ 2 = ((s : ℝ) * (M : ℝ)) * (s : ℝ) by ring]
        exact mul_le_mul hsM_le_g hs_le_g (by positivity) (by positivity)
      have hgg : (g : ℝ) * (g : ℝ) ≤ ((g + 1 : ℝ)) ^ 2 := by
        have h0 : 0 ≤ (g : ℝ) := by positivity
        linarith only [h0, show ((g + 1 : ℝ)) ^ 2 = (g : ℝ) * (g : ℝ) + 2 * (g : ℝ) + 1 by ring]
      have hm1 : (M : ℝ) ≤ ((g + 1 : ℝ)) ^ 2 := by
        have hg_g1 : (g : ℝ) ≤ ((g + 1 : ℝ)) ^ 2 := by
          have h0 : 0 ≤ (g : ℝ) := by positivity
          have hgg0 : 0 ≤ (g : ℝ) * (g : ℝ) := by positivity
          linarith only [h0, hgg0,
            show ((g + 1 : ℝ)) ^ 2 = (g : ℝ) * (g : ℝ) + 2 * (g : ℝ) + 1 by ring]
        exact hM_le_g.trans hg_g1
      linarith only [hprod, hgg, hm1,
        show (M : ℝ) * ((s : ℝ) ^ 2 + 1) = (M : ℝ) * (s : ℝ) ^ 2 + (M : ℝ) by ring]
    have hL5_6 : L_n ^ 5 ≤ L_n ^ 6 := pow_le_pow_right₀ (by linarith only [hL_ge3]) (by omega)
    have h1_cL5 : (1 : ℝ) ≤ c ^ 5 * L_n ^ 5 :=
      one_le_mul_of_one_le_of_one_le hc_ge1 (one_le_pow₀ (by linarith only [hL_ge3]))
    have ht1 : 4 * (M : ℝ) ^ 2 ≤ 4 * (c ^ 5 * L_n ^ 5 * ((g + 1 : ℝ)) ^ 2) := by
      calc 4 * (M : ℝ) ^ 2
          ≤ 4 * ((g + 1 : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hM2_g2 (by norm_num)
        _ ≤ 4 * (c ^ 5 * L_n ^ 5 * ((g + 1 : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1_cL5) (by norm_num)
    have ht2 : 46 * (M : ℝ) * ((s : ℝ) ^ 2 + 1) * ((d' + 1 : ℝ)) ^ 5 ≤
        22356 * (c ^ 5 * L_n ^ 5 * ((g + 1 : ℝ)) ^ 2) := by
      calc 46 * (M : ℝ) * ((s : ℝ) ^ 2 + 1) * ((d' + 1 : ℝ)) ^ 5
          = 46 * ((M : ℝ) * ((s : ℝ) ^ 2 + 1)) * ((d' + 1 : ℝ)) ^ 5 := by ring
        _ ≤ 46 * (2 * ((g + 1 : ℝ)) ^ 2) * (243 * c ^ 5 * L_n ^ 5) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMs2 (by norm_num)) hd'5_le
              (by positivity) (by positivity)
        _ = 22356 * (c ^ 5 * L_n ^ 5 * ((g + 1 : ℝ)) ^ 2) := by ring
    have ht3 : 156 * ((d' + 1 : ℝ)) ^ 5 ≤ 37908 * (c ^ 5 * L_n ^ 5 * ((g + 1 : ℝ)) ^ 2) := by
      have hg1_1 : (1 : ℝ) ≤ ((g + 1 : ℝ)) ^ 2 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) g])
      calc 156 * ((d' + 1 : ℝ)) ^ 5
          ≤ 156 * (243 * c ^ 5 * L_n ^ 5) := mul_le_mul_of_nonneg_left hd'5_le (by norm_num)
        _ = 37908 * (c ^ 5 * L_n ^ 5) := by ring
        _ ≤ 37908 * (c ^ 5 * L_n ^ 5) * ((g + 1 : ℝ)) ^ 2 :=
            le_mul_of_one_le_right (by positivity) hg1_1
        _ = 37908 * (c ^ 5 * L_n ^ 5 * ((g + 1 : ℝ)) ^ 2) := by ring
    have hMs5 : (S_samp : ℝ) ≤ 250000 * (c ^ 5 * L_n ^ 5 * ((g + 1 : ℝ)) ^ 2) := by
      have hp0 : 0 ≤ c ^ 5 * L_n ^ 5 * ((g + 1 : ℝ)) ^ 2 := by positivity
      linarith only [h1, ht1, ht2, ht3, hp0]
    refine hMs5.trans ?_
    dsimp only [W6]
    calc 250000 * (c ^ 5 * L_n ^ 5 * ((g + 1 : ℝ)) ^ 2)
        = (250000 * c ^ 5 * ((g + 1 : ℝ)) ^ 2) * L_n ^ 5 := by ring
      _ ≤ (250000 * c ^ 5 * ((g + 1 : ℝ)) ^ 2) * L_n ^ 6 :=
          mul_le_mul_of_nonneg_left hL5_6 (by positivity)
      _ = 250000 * (c ^ 5 * L_n ^ 6 * ((g + 1 : ℝ)) ^ 2) := by ring
  have hrect1 : (200000000 : ℝ) * ((g + 1 : ℝ)) ^ 2 * (Nat.log 2 (g + 2) + 3 : ℝ) ^ 6 ≤
      200000000 * W6 := by
    have hcl6 : (Nat.log 2 (g + 2) + 3 : ℝ) ^ 6 ≤ c ^ 5 * L_n ^ 6 :=
      (pow_le_pow_left₀ (by positivity) hlogg_le 6).trans
        (le_mul_of_one_le_left (by positivity) hc_ge1)
    dsimp only [W6]
    calc (200000000 : ℝ) * ((g + 1 : ℝ)) ^ 2 * (Nat.log 2 (g + 2) + 3 : ℝ) ^ 6
        ≤ (200000000 : ℝ) * ((g + 1 : ℝ)) ^ 2 * (c ^ 5 * L_n ^ 6) :=
          mul_le_mul_of_nonneg_left hcl6 (by positivity)
      _ = 200000000 * (c ^ 5 * L_n ^ 6 * ((g + 1 : ℝ)) ^ 2) := by ring
  have hrect2 : ((2 * ((s : ℝ) * (d' : ℝ)) + 1) * (g : ℝ) * (M : ℝ)) ≤ 10 * W6 := by
    have hd'_cL : (d' : ℝ) ≤ 3 * c ^ 5 * L_n ^ 6 := by
      have hc1_5 : c ≤ c ^ 5 := le_self_pow₀ (by linarith only [hc]) (by omega)
      have hL1_6 : L_n ≤ L_n ^ 6 := le_self_pow₀ (by linarith only [hL_ge3]) (by omega)
      have hcl : c * L_n ≤ c ^ 5 * L_n ^ 6 :=
        mul_le_mul hc1_5 hL1_6 (by positivity) (by positivity)
      linarith only [hd'1_le, hcl]
    have hprod1 : (s : ℝ) * (d' : ℝ) * (g : ℝ) * (M : ℝ) ≤ 3 * W6 := by
      dsimp only [W6]
      have hgg : (g : ℝ) * (g : ℝ) ≤ ((g + 1 : ℝ)) ^ 2 := by
        have h0 : 0 ≤ (g : ℝ) := by positivity
        linarith only [h0, show ((g + 1 : ℝ)) ^ 2 = (g : ℝ) * (g : ℝ) + 2 * (g : ℝ) + 1 by ring]
      calc (s : ℝ) * (d' : ℝ) * (g : ℝ) * (M : ℝ)
          = ((s : ℝ) * (M : ℝ)) * (g : ℝ) * (d' : ℝ) := by ring
        _ ≤ (g : ℝ) * (g : ℝ) * (3 * c ^ 5 * L_n ^ 6) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsM_le_g (by positivity))
              hd'_cL (by positivity) (by positivity)
        _ ≤ ((g + 1 : ℝ)) ^ 2 * (3 * c ^ 5 * L_n ^ 6) :=
            mul_le_mul_of_nonneg_right hgg (by positivity)
        _ = 3 * (c ^ 5 * L_n ^ 6 * ((g + 1 : ℝ)) ^ 2) := by ring
    have hgM : (g : ℝ) * (M : ℝ) ≤ W6 := by
      dsimp only [W6]
      have h1 : (g : ℝ) * (M : ℝ) ≤ ((g + 1 : ℝ)) ^ 2 := by
        have hgg : (g : ℝ) * (M : ℝ) ≤ (g : ℝ) * (g : ℝ) :=
          mul_le_mul_of_nonneg_left hM_le_g (by positivity)
        have h0 : 0 ≤ (g : ℝ) := by positivity
        linarith only [hgg, h0,
          show ((g + 1 : ℝ)) ^ 2 = (g : ℝ) * (g : ℝ) + 2 * (g : ℝ) + 1 by ring]
      have h2 : (1 : ℝ) ≤ c ^ 5 * L_n ^ 6 :=
        one_le_mul_of_one_le_of_one_le hc_ge1 (one_le_pow₀ (by linarith only [hL_ge3]))
      calc (g : ℝ) * (M : ℝ) ≤ ((g + 1 : ℝ)) ^ 2 := h1
        _ ≤ (c ^ 5 * L_n ^ 6) * ((g + 1 : ℝ)) ^ 2 :=
            le_mul_of_one_le_left (by positivity) h2
        _ = c ^ 5 * L_n ^ 6 * ((g + 1 : ℝ)) ^ 2 := by ring
    have hexp_eq : (2 * ((s : ℝ) * (d' : ℝ)) + 1) * (g : ℝ) * (M : ℝ) =
        2 * ((s : ℝ) * (d' : ℝ) * (g : ℝ) * (M : ℝ)) + (g : ℝ) * (M : ℝ) := by ring
    linarith only [hprod1, hgM, hW6_nn, hexp_eq]
  have hsum_s : (S_single : ℝ) = (S_samp : ℝ) +
      (200000000 : ℝ) * ((g + 1 : ℝ)) ^ 2 * (Nat.log 2 (g + 2) + 3 : ℝ) ^ 6 +
      ((2 * ((s : ℝ) * (d' : ℝ)) + 1) * (g : ℝ) * (M : ℝ)) := by
    dsimp only [S_single]; push_cast; ring
  change (S_single : ℝ) ≤ 210000000 * W6
  linarith only [hsum_s, hMs, hrect1, hrect2, hW6_nn]

private lemma subquad_large_s_gate_bound {n s d' M S_samp S_dist : ℕ} {c α C₀ : ℝ}
    (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hc : 2 ≤ c) (hα : 160 ≤ α)
    (hC₀ : (16 * 10 ^ 10 : ℝ) ≤ C₀)
    (hs_le_real : (s : ℝ) ≤ (n : ℝ) ^ (1 / α))
    (hreal_lt_2s : (n : ℝ) ^ (1 / α) ≤ 2 * (s : ℝ))
    (hd'_lt : (d' : ℝ) ≤ 2 * c * Real.log (n : ℝ))
    (hM_le_n20 : (M : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ))
    (hm10 : M ^ 10 ≤ (n + s - 1) / s)
    (hSsamp : S_samp ≤ 4 * M ^ 2 + 46 * M * (s * s + 1) * (d' + 1) ^ 5 + 156 * (d' + 1) ^ 5)
    (hSdist : S_dist ≤ 6 * (d' + 1) ^ 2) :
    let g := (n + s - 1) / s
    let t := 21 * (Nat.log 2 (n + 1) + 1)
    let S_single := S_samp +
      200000000 * (g + 1) ^ 2 * (Nat.log 2 (g + 2) + 3) ^ 6 + (2 * (s * d') + 1) * g * M
    (2 * t + 1) * S_single + 2 * (g * g) * (2 * t + 2) ^ 2 +
      16 * g ^ 2 + 10 * g * s * d' + s ^ 2 * (S_dist + 1) ≤
      ⌈C₀ * c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 * (n : ℝ) ^ (2 - 2 / α)⌉₊ := by
  intro g t S_single
  apply Nat.cast_le (α := ℝ).mp
  refine le_trans ?_ (Nat.le_ceil _)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let s_real := (n : ℝ) ^ (1 / α)
  let L_n : ℝ := (Nat.log 2 (n + 2) + 3 : ℝ)
  have hL_ge3 : 3 ≤ L_n := by
    dsimp only [L_n]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
  have hlogn_le := log_nat_le_log2_add_three hn1
  have hclogn_gt1 : 1 < c * Real.log (n : ℝ) := by
    have h1 := two_log_two_gt_one
    have hln : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn)
    nlinarith
  have hd'1_le : (d' + 1 : ℝ) ≤ 3 * c * L_n := by
    have : (d' : ℝ) + 1 ≤ 3 * c * Real.log (n : ℝ) := by linarith
    have : 3 * c * Real.log (n : ℝ) ≤ 3 * c * L_n :=
      mul_le_mul_of_nonneg_left hlogn_le (by positivity)
    linarith
  have hg_cover : n ≤ g * s := by
    change n ≤ ((n + s - 1) / s) * s
    rw [mul_comm]
    have hdiv := Nat.div_add_mod (n + s - 1) s
    have hrem : (n + s - 1) % s < s := Nat.mod_lt _ hs1
    omega
  have hg_ge_ns : (n : ℝ) / s_real ≤ (g : ℝ) := by
    rw [div_le_iff₀ (by dsimp only [s_real]; positivity)]
    calc (n : ℝ) ≤ ((g * s : ℕ) : ℝ) := by exact_mod_cast hg_cover
      _ = (g : ℝ) * (s : ℝ) := by push_cast; rfl
      _ ≤ (g : ℝ) * s_real := mul_le_mul_of_nonneg_left hs_le_real (by positivity)
  have hns_ge_nhalf : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / s_real := by
    have h1a : 1 / α ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc (n : ℝ) ^ (1 / 2 : ℝ)
        ≤ (n : ℝ) ^ (1 - 1 / α) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 / α) := Real.rpow_sub hn_pos 1 (1 / α)
      _ = (n : ℝ) / s_real := by rw [Real.rpow_one]
  have hg1_sq : ((g + 1 : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ (2 - 2 / α) := by
    have hgn : g * s ≤ n + s := (Nat.div_mul_le_self (n + s - 1) s).trans (by omega)
    have hgs_r : (g : ℝ) * (s : ℝ) ≤ (n : ℝ) + (s : ℝ) := by exact_mod_cast hgn
    have hs_pos_r : (0 : ℝ) < (s : ℝ) := by positivity
    have hg_div : (g : ℝ) ≤ (n : ℝ) / (s : ℝ) + 1 := by
      have := (le_div_iff₀ hs_pos_r).mpr hgs_r
      simpa [add_div, div_self hs_pos_r.ne'] using this
    have hns : (n : ℝ) / (s : ℝ) ≤ 2 * ((n : ℝ) / s_real) := by
      rw [div_le_iff₀ hs_pos_r]
      calc (n : ℝ) = ((n : ℝ) / s_real) * s_real := by
            rw [div_mul_cancel₀ _ (by dsimp only [s_real]; positivity)]
        _ ≤ ((n : ℝ) / s_real) * (2 * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hreal_lt_2s (by dsimp only [s_real]; positivity)
        _ = 2 * ((n : ℝ) / s_real) * (s : ℝ) := by ring
    have hns1 : 1 ≤ (n : ℝ) / s_real :=
      (Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)).trans hns_ge_nhalf
    have hsq : ((n : ℝ) / s_real) ^ 2 = (n : ℝ) ^ (2 - 2 / α) := by
      dsimp only [s_real]
      rw [div_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
        ← Real.rpow_add hn_pos]
      congr 1; ring
    calc ((g + 1 : ℝ)) ^ 2
        ≤ (4 * ((n : ℝ) / s_real)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 16 * ((n : ℝ) / s_real) ^ 2 := by ring
      _ = 16 * (n : ℝ) ^ (2 - 2 / α) := by rw [hsq]
  have hs_n160 : (s : ℝ) ≤ (n : ℝ) ^ (1 / 160 : ℝ) :=
    hs_le_real.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
      (one_div_le_one_div_of_le (by norm_num) hα))
  have hsM_le_g : (s : ℝ) * (M : ℝ) ≤ (g : ℝ) := by
    calc (s : ℝ) * (M : ℝ)
        ≤ (n : ℝ) ^ (1 / 160 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) :=
          mul_le_mul hs_n160 hM_le_n20 (by positivity) (by positivity)
      _ = (n : ℝ) ^ (9 / 160 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
      _ ≤ (g : ℝ) := hns_ge_nhalf.trans hg_ge_ns
  have hs2_le_g : (s : ℝ) ^ 2 ≤ (g : ℝ) := by
    calc (s : ℝ) ^ 2
        ≤ ((n : ℝ) ^ (1 / 160 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hs_n160 2
      _ = (n : ℝ) ^ (1 / 80 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
      _ ≤ (g : ℝ) := hns_ge_nhalf.trans hg_ge_ns
  have hM_le_g : (M : ℝ) ≤ (g : ℝ) := by
    exact_mod_cast (Nat.le_self_pow (by norm_num : 10 ≠ 0) M).trans hm10
  have hg_le_n : g ≤ n := by
    dsimp only [g]
    refine Nat.div_le_of_le_mul ?_
    have h1 : n + s ≤ s * n + 1 := by nlinarith
    omega
  have hlogg_le : (Nat.log 2 (g + 2) + 3 : ℝ) ≤ L_n := by
    have : Nat.log 2 (g + 2) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
    dsimp only [L_n]; exact_mod_cast Nat.add_le_add_right this 3
  have ht_le : (2 * t + 2 : ℝ) ≤ 44 * L_n := by
    have h12 : (Nat.log 2 (n + 1) : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by
      exact_mod_cast Nat.log_mono_right (by omega)
    dsimp only [t, L_n]; push_cast; linarith
  let W6 := c ^ 5 * L_n ^ 6 * ((g + 1 : ℝ)) ^ 2
  have hS_single_r : (S_single : ℝ) ≤ 210000000 * W6 :=
    closestPair_single_gate_real_le hs1 hc hL_ge3 hd'1_le hlogg_le hsM_le_g hs2_le_g hM_le_g hSsamp
  have hpost_r := subquad_large_s_post_bound hs1 hc hL_ge3 ht_le hd'1_le hs2_le_g hSdist
  have ht1_le : ((2 * t + 1 : ℕ) : ℝ) ≤ 44 * L_n := by
    have : ((2 * t + 1 : ℕ) : ℝ) ≤ (2 * t + 2 : ℝ) := by push_cast; linarith only []
    exact this.trans ht_le
  have hmul1 : ((2 * t + 1 : ℕ) : ℝ) * (S_single : ℝ) ≤
      9240000000 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by
    calc ((2 * t + 1 : ℕ) : ℝ) * (S_single : ℝ)
        ≤ (44 * L_n) * (210000000 * W6) :=
          mul_le_mul ht1_le hS_single_r (by positivity) (by positivity)
      _ = 9240000000 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by dsimp only [W6]; ring
  have htot_g : (((2 * t + 1) * S_single + 2 * (g * g) * (2 * t + 2) ^ 2 +
      16 * g ^ 2 + 10 * g * s * d' + s ^ 2 * (S_dist + 1) : ℕ) : ℝ) ≤
      10000000000 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by
    have hp7 : 0 ≤ c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := by positivity
    have hsplit : (((2 * t + 1) * S_single + 2 * (g * g) * (2 * t + 2) ^ 2 +
        16 * g ^ 2 + 10 * g * s * d' + s ^ 2 * (S_dist + 1) : ℕ) : ℝ) =
        ((2 * t + 1 : ℕ) : ℝ) * (S_single : ℝ) +
          ((2 * (g * g) * (2 * t + 2) ^ 2 + 16 * g ^ 2 + 10 * g * s * d' +
            s ^ 2 * (S_dist + 1) : ℕ) : ℝ) := by push_cast; ring
    linarith only [hsplit, hmul1, hpost_r, hp7]
  calc _ ≤ 10000000000 * c ^ 5 * L_n ^ 7 * ((g + 1 : ℝ)) ^ 2 := htot_g
    _ ≤ 10000000000 * c ^ 5 * L_n ^ 7 * (16 * (n : ℝ) ^ (2 - 2 / α)) :=
        mul_le_mul_of_nonneg_left hg1_sq (by positivity)
    _ = 160000000000 * (c ^ 5 * L_n ^ 7 * (n : ℝ) ^ (2 - 2 / α)) := by ring
    _ ≤ C₀ * (c ^ 5 * L_n ^ 7 * (n : ℝ) ^ (2 - 2 / α)) :=
        mul_le_mul_of_nonneg_right (by norm_num at hC₀; linarith) (by positivity)
    _ = C₀ * c ^ 5 * L_n ^ 7 * (n : ℝ) ^ (2 - 2 / α) := by ring

/-! ### Main Subquadratic Theorems for Bichromatic Hamming Closest and Furthest Pair -/

/-- Subquadratic randomized De Morgan circuit complexity for Bichromatic Hamming Closest Pair in
logarithmic dimension: there exist universal constants $U \ge 8$ and $C_0 \ge 1$ such that for all
$n \ge 2$, $c \ge 2$, $d \le c \log n$, and $k \in \mathbb{N}$, `bichromaticHammingClosestPairBool
d k n` has a randomized circuit of gate size at most
$\lceil C_0 c^5 (\lfloor \log_2(n + 2) \rfloor + 3)^7 n^{2 - 2 / (U c \log^2 c)} \rceil_+$ with
error probability at most $1 / n$. -/
theorem exists_subquadratic_bichromaticHammingClosestPair :
    ∃ U C₀ : ℝ, 8 ≤ U ∧ 1 ≤ C₀ ∧
      ∀ (n d k : ℕ) (c : ℝ), 2 ≤ n → 2 ≤ c → (d : ℝ) ≤ c * Real.log (n : ℝ) →
        HasRandCircuitSize (bichromaticHammingClosestPairBool d k n)
          ⌈C₀ * c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 *
            (n : ℝ) ^ (2 - 2 / (U * c * (Real.log c) ^ 2))⌉₊
          (1 / (n : ℝ)) := by
  obtain ⟨u₀, _, hu₀_spec⟩ :=
    exists_subquadratic_binom_param 120000 (1 / 40) (by norm_num) (by norm_num)
  let u₁ : ℝ := max u₀ ((120000 : ℝ) ^ 2 + 1)
  let U : ℝ := 8 * u₁
  let C₀ : ℝ := 10 ^ 13
  have hu₁_ge_u₀ : u₀ ≤ u₁ := le_max_left _ _
  have hu₁_big : (120000 : ℝ) ^ 2 ≤ u₁ :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  refine ⟨U, C₀, by dsimp only [U]; linarith, by norm_num [C₀], ?_⟩
  intro n d k c hn hc hd
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let α := U * c * (Real.log c) ^ 2
  have hα_ge : 4 * (120000 : ℝ) ^ 2 < α := by
    have hlc : 1 < 2 * Real.log c :=
      lt_of_lt_of_le two_log_two_gt_one
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hc) (by norm_num))
    have h2l : 1 < 4 * (Real.log c) ^ 2 := by nlinarith
    have hu1_gt : (120000 : ℝ) ^ 2 < u₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hu1c : 2 * (120000 : ℝ) ^ 2 < u₁ * c := by nlinarith
    dsimp only [α, U]; nlinarith
  let s_real := (n : ℝ) ^ (1 / α)
  by_cases hs_small : s_real < 16
  · have hrand0 : HasRandCircuitSize (bichromaticHammingClosestPairBool d k n)
        (n ^ 2 * (6 * (d + 1) ^ 2 + 1)) 0 := by
      rw [hasRandCircuitSize_def, hasRandMultiCircuitSize_zero_iff_hasMultiCircuitSize,
        BooleanCircuit.hasMultiCircuitSize_unit_iff_hasCircuitSize]
      exact ⟨bruteForceHammingClosestCircuit d k n, size_bruteForceHammingClosestCircuit_le d k n,
        eval_bruteForceHammingClosestCircuit d k n⟩
    exact hrand0.mono
      (subquad_small_s_gate_bound hn hc hd (by norm_num [C₀]) hs_small) (by positivity)
  · push Not at hs_small
    let s := ⌊s_real⌋₊
    have hs16 : 16 ≤ s := Nat.le_floor hs_small
    have hs1 : 1 ≤ s := by omega
    have hs2 : 2 ≤ s := by omega
    have hs_le_real : (s : ℝ) ≤ s_real := Nat.floor_le (by dsimp only [s_real]; positivity)
    have hreal_lt_2s : s_real ≤ 2 * (s : ℝ) := by
      have := Nat.lt_floor_add_one s_real
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      linarith
    let d' := ⌈c * Real.log (n : ℝ)⌉₊
    have hdd' : d ≤ d' := Nat.cast_le.mp (hd.trans (Nat.le_ceil _))
    have hd'_ge : c * Real.log (n : ℝ) ≤ (d' : ℝ) := Nat.le_ceil _
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2))
        (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn))
    have hclogn_gt1 : 1 < c * Real.log (n : ℝ) := by
      have h1 := two_log_two_gt_one
      have hln : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn)
      nlinarith
    have hd'_lt : (d' : ℝ) ≤ 2 * c * Real.log (n : ℝ) := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ c * Real.log (n : ℝ))
      linarith
    have hd'_req : (80000 : ℝ) ^ 2 * Real.log (s : ℝ) < (d' : ℝ) := by
      have hlogs : Real.log (s : ℝ) ≤ Real.log (n : ℝ) / α := by
        have h1 := Real.log_le_log (by positivity) hs_le_real
        rw [Real.log_rpow hn_pos] at h1
        exact h1.trans_eq (by ring)
      calc (80000 : ℝ) ^ 2 * Real.log (s : ℝ)
          ≤ (80000 : ℝ) ^ 2 * (Real.log (n : ℝ) / α) :=
            mul_le_mul_of_nonneg_left hlogs (by positivity)
        _ < α * (Real.log (n : ℝ) / α) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hlogn_pos (by linarith))
        _ = Real.log (n : ℝ) := mul_div_cancel₀ _ (by linarith)
        _ ≤ (d' : ℝ) := (le_mul_of_one_le_left hlogn_pos.le (by linarith)).trans hd'_ge
    let U_mon := blockDisjMonomialUniv s s d' (blockDisjBaseDeg s s d')
    let M := U_mon.card
    let eU : Fin M ≃ U_mon :=
      ((Fintype.equivFin U_mon).trans (finCongr (Fintype.card_coe U_mon))).symm
    have hM_le_n20 : (M : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
      have hMr : (M : ℝ) ≤ ((s ^ 4 : ℕ) : ℝ) *
          ((2 * d').choose ⌊80000 * Real.sqrt ((d' : ℝ) * Real.log (s : ℝ))⌋₊ : ℝ) := by
        exact_mod_cast card_blockDisjMonomialUniv_symm_le s d' hs2 hd'_req
      have hbinom := binom_subquad_bound hu₀_spec hu₁_ge_u₀ hu₁_big hc hn hd'_lt hs1 hs_le_real
      have hs4_le : ((s ^ 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
        calc ((s ^ 4 : ℕ) : ℝ)
            ≤ s_real ^ (4 : ℝ) := by
              rw [Nat.cast_pow, Real.rpow_ofNat]
              exact pow_le_pow_left₀ (by positivity) hs_le_real 4
          _ = (n : ℝ) ^ (4 / α) := by
              dsimp only [s_real]; rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
          _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
                ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
      calc (M : ℝ)
          ≤ (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) :=
            hMr.trans (mul_le_mul hs4_le hbinom (by positivity) (by positivity))
        _ = (n : ℝ) ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    let g := (n + s - 1) / s
    have hm10 : M ^ 10 ≤ g := by
      apply Nat.cast_le (α := ℝ).mp
      have hg_cover : n ≤ g * s := by
        change n ≤ ((n + s - 1) / s) * s
        rw [mul_comm]
        have hdiv := Nat.div_add_mod (n + s - 1) s
        have hrem : (n + s - 1) % s < s := Nat.mod_lt _ hs1
        omega
      have hg_ge : (n : ℝ) / s_real ≤ (g : ℝ) := by
        rw [div_le_iff₀ (by dsimp only [s_real]; positivity)]
        calc (n : ℝ) ≤ ((g * s : ℕ) : ℝ) := by exact_mod_cast hg_cover
          _ = (g : ℝ) * (s : ℝ) := by push_cast; rfl
          _ ≤ (g : ℝ) * s_real := mul_le_mul_of_nonneg_left hs_le_real (by positivity)
      have h1 : ((M ^ 10 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) 10]
        calc (M : ℝ) ^ (10 : ℝ)
            ≤ ((n : ℝ) ^ (1 / 20 : ℝ)) ^ (10 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hM_le_n20 (by norm_num)
          _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
      have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / s_real := by
        have h1a : 1 / α ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        calc (n : ℝ) ^ (1 / 2 : ℝ)
            ≤ (n : ℝ) ^ (1 - 1 / α) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
          _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 / α) := Real.rpow_sub hn_pos 1 (1 / α)
          _ = (n : ℝ) / s_real := by rw [Real.rpow_one]
      exact h1.trans (h2.trans hg_ge)
    have hred_d' := hasRandCircuitSize_bichromaticClosestPair_of_sampler hn1 hs1
      hammingCubeDist (hammingDistLeCircuit d' k) (eval_hammingDistLeCircuit d' k)
      hm10 (blockDisjSupportFamily s s d' eU) (hammingBlockDisjSamplerCircuit s s d' k eU)
      (hammingBlockDisj_sampler_acc s s d' k eU)
    have hred_d := hred_d'.comp_det_left (padZeroDimCircuit n n d d')
    rw [size_padZeroDimCircuit, zero_add, show (fun x (_ : Unit) ↦
        bichromaticClosestPairBool hammingCubeDist k n ((padZeroDimCircuit n n d d').eval x)) =
        (fun x (_ : Unit) ↦ bichromaticHammingClosestPairBool d k n x) by
      ext z ⟨⟩; exact bichromaticHammingClosestPairBool_padZeroDim hdd' z] at hred_d
    refine hred_d.mono ?_ (one_div_le_one_div_of_le hn_pos (by linarith))
    exact subquad_large_s_gate_bound hn hs1 hc (by linarith) (by norm_num [C₀])
      hs_le_real hreal_lt_2s hd'_lt hM_le_n20 hm10
      (size_hammingBlockDisjSamplerCircuit_le s s d' k eU) (size_hammingDistLeCircuit_le d' k)

/-- Subquadratic randomized De Morgan circuit complexity for Bichromatic Hamming Furthest Pair in
logarithmic dimension $d \le c \log n$. -/
theorem exists_subquadratic_bichromaticHammingFurthestPair :
    ∃ U C₁ : ℝ, 8 ≤ U ∧ 1 ≤ C₁ ∧
      ∀ (n d k : ℕ) (c : ℝ), 2 ≤ n → 2 ≤ c → (d : ℝ) ≤ c * Real.log (n : ℝ) →
        HasRandCircuitSize (bichromaticHammingFurthestPairBool d k n)
          ⌈C₁ * c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 *
            (n : ℝ) ^ (2 - 2 / (U * c * (Real.log c) ^ 2))⌉₊
          (1 / (n : ℝ)) := by
  obtain ⟨U, C₀, hU, hC₀, hclosest⟩ := exists_subquadratic_bichromaticHammingClosestPair
  refine ⟨U, C₀ + 4, hU, by linarith, ?_⟩
  intro n d k c hn hc hd
  by_cases hkd : k ≤ d
  · have hfur := hasRandCircuitSize_furthest_of_closest hkd (hclosest n d (d - k) c hn hc hd)
    refine hfur.mono ?_ le_rfl
    apply Nat.cast_le (α := ℝ).mp
    refine le_trans ?_ (Nat.le_ceil _)
    have hceil_lt := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ C₀ * c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 *
        (n : ℝ) ^ (2 - 2 / (U * c * (Real.log c) ^ 2)))).le
    have hlogn_le := log_nat_le_log2_add_three (by omega : 1 ≤ n)
    have hα_ge2 : 2 ≤ U * c * (Real.log c) ^ 2 := by
      have hlc : 1 < 2 * Real.log c :=
        lt_of_lt_of_le two_log_two_gt_one
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hc) (by norm_num))
      have : 1 < 4 * (Real.log c) ^ 2 := by nlinarith
      have hUc : 16 ≤ U * c := by nlinarith
      nlinarith
    have h2div : 2 / (U * c * (Real.log c) ^ 2) ≤ 1 := (div_le_one (by linarith)).mpr hα_ge2
    have hn1_le : (n : ℝ) ≤ (n : ℝ) ^ (2 - 2 / (U * c * (Real.log c) ^ 2)) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    have hLn1 : (1 : ℝ) ≤ (Nat.log 2 (n + 2) + 3 : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
    have hd_le : (d : ℝ) ≤ c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 := by
      have hc1_5 : c ≤ c ^ 5 := le_self_pow₀ (by linarith) (by omega)
      have hL1_7 : (Nat.log 2 (n + 2) + 3 : ℝ) ≤ (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 :=
        le_self_pow₀ hLn1 (by omega)
      exact hd.trans ((mul_le_mul_of_nonneg_left hlogn_le (by positivity)).trans
        (mul_le_mul hc1_5 hL1_7 (by positivity) (by positivity)))
    have h1_le : (1 : ℝ) ≤ c ^ 5 * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 *
        (n : ℝ) ^ (2 - 2 / (U * c * (Real.log c) ^ 2)) := by
      have hc5 : (1 : ℝ) ≤ c ^ 5 := one_le_pow₀ (by linarith)
      have hL7 : (1 : ℝ) ≤ (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 := one_le_pow₀ hLn1
      have hnr : (1 : ℝ) ≤ (n : ℝ) ^ (2 - 2 / (U * c * (Real.log c) ^ 2)) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc5 hL7) hnr
    have hnd := mul_le_mul hn1_le hd_le (by positivity) (by positivity)
    push_cast; linarith
  · have hconst_false : bichromaticHammingFurthestPairBool d k n = fun _ ↦ false := by
      ext z
      rw [Bool.eq_false_iff]
      intro ht
      rcases (bichromaticFurthestPairBool_eq_true_iff hammingCubeDist k n z).mp ht with ⟨i, j, hij⟩
      have hle := (hammingCubeDist_le_card
        (fun r : Fin d ↦ z (Sum.inl (i, r))) (fun r : Fin d ↦ z (Sum.inr (j, r)))).trans_eq
        (Fintype.card_fin d)
      omega
    rw [hconst_false]
    have h0 : HasRandCircuitSize (fun _ : BlockVar n n d → Bool ↦ false) 0 0 := by
      rw [hasRandCircuitSize_def, hasRandMultiCircuitSize_zero_iff_hasMultiCircuitSize,
        BooleanCircuit.hasMultiCircuitSize_unit_iff_hasCircuitSize]
      exact ⟨BooleanCircuit.Circuit.const false, le_rfl, fun _ ↦ rfl⟩
    exact h0.mono (Nat.zero_le _) (by positivity)

private lemma exists_nat_threshold_absorb_polylog7 {K η : ℝ} (hK : 1 ≤ K) (hη0 : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n →
      ⌈K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 * (n : ℝ) ^ (2 - 2 * η)⌉₊ ≤
        ⌊(n : ℝ) ^ (2 - η)⌋₊ := by
  let θ := η / 14
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  let B := 4 * K * (56 / η) ^ 7
  let N₀ := max 16 (⌈B ^ (2 / η)⌉₊ + 1)
  refine ⟨N₀, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro n hn
  have hn16 : 16 ≤ n := (le_max_left 16 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hB_le : B ≤ (n : ℝ) ^ (η / 2) := by
    have hn_gt_B : B ^ (2 / η) ≤ (n : ℝ) := by
      have : ⌈B ^ (2 / η)⌉₊ ≤ n := (Nat.le_succ _).trans ((le_max_right 16 _).trans hn)
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    calc B = (B ^ (2 / η)) ^ (η / 2) := by
          rw [← Real.rpow_mul (by dsimp only [B]; positivity),
            show (2 / η) * (η / 2) = 1 by field_simp [hη0.ne'], Real.rpow_one]
      _ ≤ (n : ℝ) ^ (η / 2) := Real.rpow_le_rpow (by positivity) hn_gt_B (by positivity)
  have hL_le : (Nat.log 2 (n + 2) + 3 : ℝ) ≤ (56 / η) * (n : ℝ) ^ θ := by
    have hpow2 : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    have hnp2 : (n + 2 : ℝ) ≤ 2 * (n : ℝ) := by
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith only [h16]
    have hl2 : (Nat.log 2 (n + 2) : ℝ) * Real.log 2 ≤ Real.log (2 * (n : ℝ)) := by
      have hpow_r : ((2 ^ Nat.log 2 (n + 2) : ℕ) : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast hpow2
      have h1 := Real.log_le_log (by positivity) (hpow_r.trans hnp2)
      simpa [Real.log_pow] using h1
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      have := two_log_two_gt_one; linarith
    have hlogn_ge : 4 * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have h1 := Real.log_le_log (by norm_num) h16
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow] at h1
      norm_num at h1
      linarith
    have hL4 : (Nat.log 2 (n + 2) + 3 : ℝ) ≤ 4 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) hn_pos.ne'] at hl2
      nlinarith
    have hlog_rpow : Real.log (n : ℝ) ≤ (14 / η) * (n : ℝ) ^ θ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos θ)
      rw [Real.log_rpow hn_pos] at h1
      have h3 : (14 / η) * (n : ℝ) ^ θ = (n : ℝ) ^ θ / θ := by
        dsimp only [θ]; field_simp [hη0.ne']
      rw [h3, le_div_iff₀ hθ_pos]
      linarith
    calc (Nat.log 2 (n + 2) + 3 : ℝ)
        ≤ 4 * ((14 / η) * (n : ℝ) ^ θ) :=
          hL4.trans (mul_le_mul_of_nonneg_left hlog_rpow (by norm_num : (0 : ℝ) ≤ 4))
      _ = (56 / η) * (n : ℝ) ^ θ := by ring
  have hprod_le : K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 ≤ (1 / 4 : ℝ) * (n : ℝ) ^ η := by
    calc K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7
        ≤ K * ((56 / η) * (n : ℝ) ^ θ) ^ 7 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL_le 7) (by positivity)
      _ = (1 / 4 : ℝ) * B * ((n : ℝ) ^ θ) ^ (7 : ℕ) := by dsimp only [B]; ring
      _ = (1 / 4 : ℝ) * B * (n : ℝ) ^ (η / 2) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ θ) 7, ← Real.rpow_mul hn_pos.le]
          dsimp only [θ]; congr 2; ring
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (η / 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le (by norm_num))
            (by positivity)
      _ = (1 / 4 : ℝ) * (n : ℝ) ^ η := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
  have hn_2η_ge4 : 4 ≤ (n : ℝ) ^ (2 - η) := by
    have hexp1 : 1 ≤ 2 - η := by linarith
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    calc (4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      _ ≤ (n : ℝ) ^ (2 - η) := Real.rpow_le_rpow_of_exponent_le hn1 hexp1
  have hmain_r : K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 * (n : ℝ) ^ (2 - 2 * η) + 2 ≤
      (n : ℝ) ^ (2 - η) := by
    have hmul : K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 * (n : ℝ) ^ (2 - 2 * η) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ (2 - η) := by
      calc K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 * (n : ℝ) ^ (2 - 2 * η)
          ≤ ((1 / 4 : ℝ) * (n : ℝ) ^ η) * (n : ℝ) ^ (2 - 2 * η) :=
            mul_le_mul_of_nonneg_right hprod_le (by positivity)
        _ = (1 / 4 : ℝ) * (n : ℝ) ^ (2 - η) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
    linarith
  have hceil_le : (⌈K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 * (n : ℝ) ^ (2 - 2 * η)⌉₊ : ℝ) ≤
      (⌊(n : ℝ) ^ (2 - η)⌋₊ : ℝ) + 0.9 := by
    have hc1 := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 * (n : ℝ) ^ (2 - 2 * η))).le
    have hf1 := Nat.lt_floor_add_one ((n : ℝ) ^ (2 - η))
    linarith
  by_contra hgt
  push Not at hgt
  have hge1 : (⌊(n : ℝ) ^ (2 - η)⌋₊ : ℝ) + 1 ≤
      (⌈K * (Nat.log 2 (n + 2) + 3 : ℝ) ^ 7 * (n : ℝ) ^ (2 - 2 * η)⌉₊ : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hgt
  linarith

/-- Pure-exponent subquadratic randomized circuit upper bound for Bichromatic Hamming Closest Pair:
there exists $U_1 \ge 1$ such that for every $c \ge 2$, for all sufficiently large $n \ge N_0(c)$
and all $d \le c \log n$, $k \in \mathbb{N}$, `bichromaticHammingClosestPairBool d k n` has a
randomized De Morgan circuit of gate size at most $\lfloor n^{2 - 1 / (U_1 c \log^2 c)} \rfloor_+$
with error at most $1 / n$. -/
theorem exists_pure_subquadratic_bichromaticHammingClosestPair :
    ∃ U₁ : ℝ, 1 ≤ U₁ ∧
      ∀ c : ℝ, 2 ≤ c → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ (n d k : ℕ), N₀ ≤ n → (d : ℝ) ≤ c * Real.log (n : ℝ) →
          HasRandCircuitSize (bichromaticHammingClosestPairBool d k n)
            ⌊(n : ℝ) ^ (2 - 1 / (U₁ * c * (Real.log c) ^ 2))⌋₊
            (1 / (n : ℝ)) := by
  obtain ⟨U, C₀, hU, hC₀, hclosest⟩ := exists_subquadratic_bichromaticHammingClosestPair
  refine ⟨U, by linarith, fun c hc ↦ ?_⟩
  let η := 1 / (U * c * (Real.log c) ^ 2)
  have hlc : 1 < 2 * Real.log c :=
    lt_of_lt_of_le two_log_two_gt_one
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hc) (by norm_num))
  have hden : 1 ≤ U * c * (Real.log c) ^ 2 := by
    have : 1 < 4 * (Real.log c) ^ 2 := by nlinarith
    have hUc : 16 ≤ U * c := by nlinarith
    nlinarith
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := (div_le_one (by linarith)).mpr hden
  have hK1 : 1 ≤ C₀ * c ^ 5 :=
    one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ (by linarith))
  obtain ⟨N₀, hN₀2, habsorb⟩ := exists_nat_threshold_absorb_polylog7 hK1 hη0 hη1
  refine ⟨N₀, hN₀2, fun n d k hn hd ↦ ?_⟩
  have hbase := hclosest n d k c (hN₀2.trans hn) hc hd
  refine hbase.mono ?_ le_rfl
  have hrew : 2 - 2 / (U * c * (Real.log c) ^ 2) = 2 - 2 * η := by dsimp only [η]; ring
  rw [hrew]
  exact habsorb hn

/-- Pure-exponent subquadratic randomized circuit upper bound for Bichromatic Hamming Furthest Pair
in logarithmic dimension $d \le c \log n$. -/
theorem exists_pure_subquadratic_bichromaticHammingFurthestPair :
    ∃ U₁ : ℝ, 1 ≤ U₁ ∧
      ∀ c : ℝ, 2 ≤ c → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ (n d k : ℕ), N₀ ≤ n → (d : ℝ) ≤ c * Real.log (n : ℝ) →
          HasRandCircuitSize (bichromaticHammingFurthestPairBool d k n)
            ⌊(n : ℝ) ^ (2 - 1 / (U₁ * c * (Real.log c) ^ 2))⌋₊
            (1 / (n : ℝ)) := by
  obtain ⟨U, C₁, hU, hC₁, hfurthest⟩ := exists_subquadratic_bichromaticHammingFurthestPair
  refine ⟨U, by linarith, fun c hc ↦ ?_⟩
  let η := 1 / (U * c * (Real.log c) ^ 2)
  have hlc : 1 < 2 * Real.log c :=
    lt_of_lt_of_le two_log_two_gt_one
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hc) (by norm_num))
  have hden : 1 ≤ U * c * (Real.log c) ^ 2 := by
    have : 1 < 4 * (Real.log c) ^ 2 := by nlinarith
    have hUc : 16 ≤ U * c := by nlinarith
    nlinarith
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := (div_le_one (by linarith)).mpr hden
  have hK1 : 1 ≤ C₁ * c ^ 5 :=
    one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ (by linarith))
  obtain ⟨N₀, hN₀2, habsorb⟩ := exists_nat_threshold_absorb_polylog7 hK1 hη0 hη1
  refine ⟨N₀, hN₀2, fun n d k hn hd ↦ ?_⟩
  have hbase := hfurthest n d k c (hN₀2.trans hn) hc hd
  refine hbase.mono ?_ le_rfl
  have hrew : 2 - 2 / (U * c * (Real.log c) ^ 2) = 2 - 2 * η := by dsimp only [η]; ring
  rw [hrew]
  exact habsorb hn

end Computability
