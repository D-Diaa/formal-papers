/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.TensorSwitchIOP
public import PaperLib.InformationTheory.Coding.SpielmanCode

import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# TensorSwitch Linear-Time Interactive Local Decoder

Under standard Lean axioms, this module constructs and verifies the linear-time interactive local
decoder for tensor-square linear codes:

1. **Unconditional zero-error systematic base case and query-bound sharpness**:
   `PaperLib.Complexity.exists_systematic_id_zero_error` proves that the `0`-round systematic
   decoder for `LinearEncodableCode.id` achieves zero decoding error at `δ = 0`, while
   `PaperLib.Complexity.not_exists_sublinear_query_decoder` proves that no perfectly complete
   interactive local decoder over a finite nontrivial field can bound total proof-symbol queries by
   `cQuery * (Nat.log 2 (s * s) + 1)` without the additive `|I|` term.
2. **Unconditional TensorSwitch interactive local decoder
   (`PaperLib.Complexity.tensorswitch_interactive_local_decoder`)**: combines a `2 * μ`-round
   degree-`2` multilinear sumcheck on deduplicated target positions `I.dedup` with the batched
   TensorSwitch IOP compiler (`PaperLib.Complexity.tsBatchIOPTree`), achieving perfect completeness,
   decoding error at most `1 / 12` for `δ ∈ (0, δ₀ ^ 2 / 4)`, `O(log (s^2))` rounds and parallel
   query batches, `|I| + O(log (s^2))` proof queries and verifier message cost, `O(s^2)` auxiliary
   proof length, `O(s^2 + |I|)` prover steps, `0` preprocessing steps, and `O((|I| + 1) log (s^2))`
   online verifier steps.
3. **Arbitrary-length padded square-tensor decoder
   (`PaperLib.Complexity.exists_padded_tensorswitch_decoder`)**: instantiates
   `spielman_linear_encodable_code`, `tensorswitch_interactive_local_decoder`, and
   `AlgInteractiveLocalDecoder.pullbackPad` for arbitrary message length `k ≥ 1`.

## Main results

* `PaperLib.Complexity.exists_systematic_id_zero_error`: `0`-axiom zero-error systematic interactive
  local decoder at `δ = 0`.
* `PaperLib.Complexity.not_exists_sublinear_query_decoder`: `0`-axiom sharpness of the additive
  `|I|` query term in interactive local decoding.
* `PaperLib.Complexity.tensorswitch_interactive_local_decoder`: unconditional TensorSwitch
  interactive local decoder on `E₀.tensor E₀`.
* `PaperLib.Complexity.exists_padded_tensorswitch_decoder`: linear-size, constant-distance encoding
  and interactive local decoder for arbitrary `k ≥ 1`.

## References

* B. Bünz, G. Fenzi, R. D. Rothblum, and W. Wang, *TensorSwitch: Nearly Optimal Polynomial
  Commitments from Tensor Codes*, Advances in Cryptology – CRYPTO 2026, Lecture Notes in Computer
  Science, Springer, 297–329, `doi:10.1007/978-3-032-35424-2_11`.
* L. Lund, L. Fortnow, H. Karloff, and N. Nisan, *Algebraic methods for interactive proof systems*,
  Journal of the ACM **39**(4) (1992), 859–868, `doi:10.1145/146585.146605`.
* D. A. Spielman, *Linear-time encodable and decodable error-correcting codes*, IEEE Transactions on
  Information Theory **42**(6) (1996), 1723–1731, `doi:10.1109/18.556668`.

## Tags

interactive local decoding, TensorSwitch, sumcheck, tensor codes, polynomial commitments
-/

public section

open scoped BigOperators ENNReal
open Cslib.Probability PaperLib.Coding

namespace PaperLib.Complexity

universe u

/-! ### 1. Base Case and Query-Term Sharpness -/

/-- **Unconditional base case**: for `k ≥ 1`, the `0`-round systematic decoder on
`LinearEncodableCode.id F k` satisfies both `PerfectCompleteness` and zero decoding error at
proximity `δ = 0`. -/
theorem exists_systematic_id_zero_error (F : Type u) [CommRing F] [Inv F] [DecidableEq F]
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : AlgInteractiveLocalDecoder F (LinearEncodableCode.id F k).encode,
      D.PerfectCompleteness ∧
      D.HasDecodingErrorAt 0 (fun _ ↦ 0) ∧
      (∀ n, D.onlineBound n = 2 * n + 3) := by
  obtain ⟨D, hcomp, haux, _, honl⟩ := AlgInteractiveLocalDecoder.exists_systematic_id F k
  refine ⟨D, hcomp, ?_, honl⟩
  intro I w π P_aux hdist
  have h0 : finRelHammingDist π ((LinearEncodableCode.id F k).encode w) = 0 :=
    le_antisymm hdist (finRelHammingDist_nonneg _ _)
  have hπ : π = w := (finRelHammingDist_eq_zero_iff hk).mp h0
  subst π
  have hP : P_aux = D.honestProver w I := by
    funext j; exact absurd j.isLt (by omega)
  rw [hP]
  have hsupp : (D.runDist I w (D.honestProver w I)).support = {some (restrictPositions w I)} :=
    (PMF.apply_eq_one_iff _ _).mp (hcomp w I)
  have hzero : (D.runDist I w (D.honestProver w I)).toOuterMeasure
      {out | out ≠ some (restrictPositions w I) ∧ out ≠ none} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, hsupp, Set.disjoint_singleton_left]; simp
  rw [hzero]; simp

private lemma quad_lt_pow_four : ∀ n : ℕ, n * (2 * n + 7) < 2 ^ (2 * n + 6)
  | 0 => by decide
  | n + 1 => by
    have ih := quad_lt_pow_four n
    have hpow : 2 ^ (2 * (n + 1) + 6) = 4 * 2 ^ (2 * n + 6) := by
      rw [show 2 * (n + 1) + 6 = (2 * n + 6) + 2 by omega, pow_add]; ring
    rw [hpow]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · nlinarith

/-- **Sharpness of the additive `|I|` query term**: over any finite nontrivial field `F` and for
every constant `cQuery : ℕ`, there exists `s ≥ 1` (`s = 2 ^ (cQuery + 3)`) such that for every
encoding `Enc : (Fin (s * s) → F) → (Fin ℓ₀ → F)`, no perfectly complete
`AlgInteractiveLocalDecoder F Enc` can bound total proof-symbol queries on `List.finRange (s * s)`
by `cQuery * (Nat.log 2 (s * s) + 1)` without the `|I|` term. -/
theorem not_exists_sublinear_query_decoder {F : Type u} [Field F] [DecidableEq F] [Finite F]
    (cQuery : ℕ) :
    ∃ s : ℕ, 1 ≤ s ∧ ∀ {ℓ₀ : ℕ} (Enc : (Fin (s * s) → F) → (Fin ℓ₀ → F))
      (D : AlgInteractiveLocalDecoder F Enc),
      D.PerfectCompleteness →
      ¬ (∀ t ∈ (D.decoder (List.finRange (s * s))).support, ∀ w : Fin (s * s) → F,
          t.proofQueriesMade (fun _ ↦ PUnit.unit)
            (withOracleString (Enc w) (D.honestProver w (List.finRange (s * s)))) Fin.elim0 ≤
            cQuery * (Nat.log 2 (s * s) + 1)) := by
  let s : ℕ := 2 ^ (cQuery + 3)
  have hs1 : 1 ≤ s := Nat.one_le_pow _ _ (by omega)
  refine ⟨s, hs1, fun {ℓ₀} Enc D hcomp hq ↦ ?_⟩
  have hle : s * s ≤ cQuery * (Nat.log 2 (s * s) + 1) :=
    message_len_le_queries_of_perfectCompleteness Enc (D.decoder (List.finRange (s * s)))
      (fun w ↦ D.honestProver w (List.finRange (s * s)))
      (fun w ↦ hcomp w (List.finRange (s * s))) hq
  have hss : s * s = 2 ^ (2 * cQuery + 6) := by
    dsimp only [s]; rw [← pow_add]; congr 1; omega
  rw [hss, Nat.log_pow (by omega : 1 < 2)] at hle
  exact Nat.not_lt.mpr hle (quad_lt_pow_four cQuery)

/-! ### 2. Unconditional TensorSwitch Interactive Local Decoder -/

private def decGate {F : Type u} [CommRing F] (x : Fin 2 → F) : F := x 0 * x 1

private noncomputable def decGatePoly {F : Type u} [CommRing F]
    (P : Fin 2 → Polynomial F) : Polynomial F := P 0 * P 1

private lemma decGatePoly_deg {F : Type u} [CommRing F]
    (P : Fin 2 → Polynomial F) (hdeg : ∀ a, (P a).natDegree ≤ 1) :
    (decGatePoly P).natDegree ≤ 2 :=
  (Polynomial.natDegree_mul_le).trans (by have := hdeg 0; have := hdeg 1; omega)

private lemma decGatePoly_eval {F : Type u} [CommRing F] (P : Fin 2 → Polynomial F) (x : F) :
    (decGatePoly P).eval x = decGate fun a ↦ (P a).eval x := by
  simp [decGatePoly, decGate]

private def decWeightVec {F : Type u} [CommRing F] {s : ℕ}
    (Id : List (Fin (s * s))) (α : F) : Fin (s * s) → F :=
  fun idx ↦ ∑ p : Fin Id.length, if Id[p.val] = idx then α ^ p.val else 0

private lemma sum_pad2D_decWeight {F : Type u} [CommRing F] {s μ : ℕ}
    (hs : s ≤ 2 ^ μ) (Id : List (Fin (s * s))) (α : F) (W : Fin (s * s) → F) :
    (∑ idx : Fin (2 ^ (2 * μ)), pad2D hs (decWeightVec Id α) idx * pad2D hs W idx) =
      ∑ p : Fin Id.length, α ^ p.val * W (Id[p.val]) := by
  have hpow : 2 ^ (2 * μ) = 2 ^ μ * 2 ^ μ := by rw [two_mul, pow_add]
  have hpos : 0 < 2 ^ μ := by positivity
  have h1 : (∑ idx : Fin (2 ^ (2 * μ)), pad2D hs (decWeightVec Id α) idx * pad2D hs W idx) =
      ∑ x : Fin (s * s), decWeightVec Id α x * W x := by
    let e : Fin (2 ^ (2 * μ)) ≃ Fin (2 ^ μ) × Fin (2 ^ μ) :=
      (Fin.castOrderIso hpow).toEquiv.trans finProdFinEquiv.symm
    rw [Fintype.sum_equiv e _
      (fun p ↦ pad2D hs (decWeightVec Id α) (e.symm p) * pad2D hs W (e.symm p)) (fun _ ↦ by simp),
      Fintype.sum_prod_type]
    have hsum_s : ∀ (g : Fin s → F),
        (∑ x : Fin (2 ^ μ), if hx : x.val < s then g ⟨x.val, hx⟩ else 0) =
          ∑ xs : Fin s, g xs := fun g ↦ by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun x : Fin (2 ^ μ) ↦ x.val < s)
        (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun x hx ↦ ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val (n := s)) h))
          (fun xs _ ↦ ⟨⟨xs.val, lt_of_lt_of_le xs.isLt hs⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, xs.isLt⟩, rfl⟩)
          (fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2])
      · intro x _ hx
        have hnot : ¬ x.val < s := by simpa using hx
        simp [hnot]
    have hrow : ∀ r : Fin (2 ^ μ),
        (∑ c : Fin (2 ^ μ),
          pad2D hs (decWeightVec Id α) (e.symm (r, c)) * pad2D hs W (e.symm (r, c))) =
        if hr : r.val < s then
          ∑ c : Fin s, decWeightVec Id α (finProdFinEquiv (⟨r.val, hr⟩, c)) *
            W (finProdFinEquiv (⟨r.val, hr⟩, c))
        else 0 := by
      intro r
      have hdiv : ∀ c : Fin (2 ^ μ), (r.val * 2 ^ μ + c.val) / 2 ^ μ = r.val := fun c ↦ by
        rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt c.isLt, add_zero]
      have hmod : ∀ c : Fin (2 ^ μ), (r.val * 2 ^ μ + c.val) % 2 ^ μ = c.val := fun c ↦ by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
      by_cases hr : r.val < s
      · simp only [hr, ↓reduceDIte]
        rw [← hsum_s (fun c ↦ decWeightVec Id α (finProdFinEquiv (⟨r.val, hr⟩, c)) *
          W (finProdFinEquiv (⟨r.val, hr⟩, c)))]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have heq_val : (e.symm (r, c)).val = r.val * 2 ^ μ + c.val := by
          simp [e, finProdFinEquiv]; ring
        by_cases hc : c.val < s <;> simp [pad2D_apply, heq_val, hdiv c, hmod c, hr, hc]
      · simp only [hr, ↓reduceDIte]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have heq_val : (e.symm (r, c)).val = r.val * 2 ^ μ + c.val := by
          simp [e, finProdFinEquiv]; ring
        simp [pad2D_apply, heq_val, hdiv c, hr]
    simp_rw [hrow]
    rw [hsum_s (fun r ↦ ∑ c : Fin s, decWeightVec Id α (finProdFinEquiv (r, c)) *
        W (finProdFinEquiv (r, c))),
      ← Fintype.sum_prod_type (f := fun p : Fin s × Fin s ↦
        decWeightVec Id α (finProdFinEquiv p) * W (finProdFinEquiv p))]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl
  rw [h1]; unfold decWeightVec
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma rlc_zero_prob_le {F : Type u} [Field F] [Fintype F]
    {k : ℕ} (v : Fin k → F) (hv : ∃ p₀ : Fin k, v p₀ ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {α : F | (∑ p : Fin k, α ^ p.val * v p) = 0} ≤
      (k : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hv
  let poly : Polynomial F := ∑ p : Fin k, Polynomial.C (v p) * Polynomial.X ^ p.val
  have hne : poly ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial F ↦ (Polynomial.lcoeff F p₀.val) q) h0
    simp only [poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hc
    rw [Finset.sum_eq_single p₀] at hc
    · exact hp₀ (by simpa using hc)
    · intro b _ hbp; simp [show p₀.val ≠ b.val from fun h ↦ hbp (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ p₀) h
  have hdeg : poly.natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun p _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le p.val).trans (Nat.le_of_lt p.isLt))
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div
    (Fintype.card_pos (α := F)) ?_
  have hsub : (Finset.univ.filter fun α : F ↦ (∑ p : Fin k, α ^ p.val * v p) = 0).val ⊆
      poly.roots := by
    intro α hα
    rw [Finset.mem_val, Finset.mem_filter] at hα
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot]
    have hev : poly.eval α = ∑ p : Fin k, α ^ p.val * v p := by
      change (Polynomial.evalRingHom α) poly = _
      simp only [poly, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hev]; exact hα.2
  have hcard : (Finset.univ.filter fun α : F ↦ (∑ p : Fin k, α ^ p.val * v p) = 0).card ≤ k :=
    (Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)).trans
      ((Polynomial.card_roots' _).trans hdeg)
  simpa [mul_comm] using Nat.mul_le_mul_left (Fintype.card F) hcard

private abbrev tsDecAuxR (μ : ℕ) : ℕ := 2 + 2 * μ + tsExtraRounds μ

private abbrev tsDecTotR (μ : ℕ) : ℕ := tsDecAuxR μ + 1

private def tsDecAuxLen (s c μ q : ℕ) (j : Fin (tsDecAuxR μ)) : ℕ :=
  if _h0 : j.val = 0 then s * s
  else if _h1 : j.val < 1 + 2 * μ then 3
  else if _h2 : j.val = 1 + 2 * μ then 1
  else tsRoundLen c μ 1 1 q
    ⟨j.val - (2 + 2 * μ), by have := j.isLt; dsimp [tsDecAuxR] at this; omega⟩

private lemma tsDecAuxLen_zero (s c μ q : ℕ) :
    tsDecAuxLen s c μ q ⟨0, by dsimp [tsDecAuxR]; omega⟩ = s * s := by
  simp [tsDecAuxLen]

private lemma tsDecAuxLen_sc (s c μ q : ℕ) (k : Fin (2 * μ)) :
    tsDecAuxLen s c μ q ⟨1 + k.val, by dsimp [tsDecAuxR]; omega⟩ = 3 := by
  simp [tsDecAuxLen, show 1 + k.val < 1 + 2 * μ by omega]

private lemma tsDecAuxLen_eval (s c μ q : ℕ) :
    tsDecAuxLen s c μ q ⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩ = 1 := by
  simp [tsDecAuxLen]

private abbrev tsDecProofLen (s ℓ c μ q : ℕ) : Fin (tsDecTotR μ) → ℕ :=
  Fin.cons (ℓ * ℓ) (tsDecAuxLen s c μ q)

private lemma tsDecProofLen_rW (s ℓ c μ q : ℕ) :
    tsDecProofLen s ℓ c μ q ⟨1, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩ = s * s := by
  have : (⟨1, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩ : Fin (tsDecTotR μ)) =
      (⟨0, by dsimp [tsDecAuxR]; omega⟩ : Fin (tsDecAuxR μ)).succ := rfl
  rw [this]; simp only [tsDecProofLen, Fin.cons_succ, tsDecAuxLen, ↓reduceDIte]

private lemma tsDecProofLen_rH (s ℓ c μ q : ℕ) (k : Fin (2 * μ)) :
    tsDecProofLen s ℓ c μ q ⟨2 + k.val, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩ = 3 := by
  have : (⟨2 + k.val, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩ : Fin (tsDecTotR μ)) =
      (⟨1 + k.val, by dsimp [tsDecAuxR]; omega⟩ : Fin (tsDecAuxR μ)).succ :=
    Fin.ext (by dsimp; omega)
  rw [this]; simp only [tsDecProofLen, Fin.cons_succ, tsDecAuxLen,
    show 1 + k.val ≠ 0 by omega, show 1 + k.val < 1 + 2 * μ by omega, ↓reduceDIte]

private lemma tsDecProofLen_rV (s ℓ c μ q : ℕ) :
    tsDecProofLen s ℓ c μ q ⟨2 + 2 * μ, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩ = 1 := by
  have : (⟨2 + 2 * μ, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩ : Fin (tsDecTotR μ)) =
      (⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩ : Fin (tsDecAuxR μ)).succ :=
    Fin.ext (by dsimp; omega)
  rw [this]; simp only [tsDecProofLen, Fin.cons_succ, tsDecAuxLen,
    show 1 + 2 * μ ≠ 0 by omega, show ¬ 1 + 2 * μ < 1 + 2 * μ by omega, eq_self, ↓reduceDIte]

private lemma tsDecProofLen_ts_fit (s ℓ c μ q : ℕ) (i : Fin (tsExtraRounds μ)) :
    tsRoundLen c μ 1 1 q i ≤
      tsDecProofLen s ℓ c μ q
        ⟨(2 + 2 * μ) + 1 + i.val, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩ := by
  have hidx : (⟨(2 + 2 * μ) + 1 + i.val, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩ :
        Fin (tsDecTotR μ)) =
      (⟨(2 + 2 * μ) + i.val, by dsimp [tsDecAuxR]; omega⟩ : Fin (tsDecAuxR μ)).succ :=
    Fin.ext (by dsimp; omega)
  rw [hidx]; simp only [tsDecProofLen, Fin.cons_succ, tsDecAuxLen,
    show (2 + 2 * μ) + i.val ≠ 0 by omega,
    show ¬ (2 + 2 * μ) + i.val < 1 + 2 * μ by omega,
    show (2 + 2 * μ) + i.val ≠ 1 + 2 * μ by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  exact le_rfl

private def tsDecMatRound (μ : ℕ) : Fin 1 → Fin (tsDecTotR μ) :=
  fun _ ↦ ⟨0, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩

private lemma tsDecMatCausal (μ : ℕ) (m : Fin 1) : (tsDecMatRound μ m).val ≤ 2 + 2 * μ :=
  Nat.zero_le _

private lemma tsDecMatFit (s ℓ c μ q : ℕ) (m : Fin 1) :
    (0 : ℕ) + ℓ * ℓ ≤ tsDecProofLen s ℓ c μ q (tsDecMatRound μ m) := by
  simp [tsDecMatRound, tsDecProofLen]

private lemma withOracleString_eq_aux {r ℓ₀ : ℕ} {auxLen : Fin r → ℕ} {Msg Alph : Type u}
    (π : Fin ℓ₀ → Alph) (P_aux : (j : Fin r) → (Fin (j.val + 1) → Msg) → Fin (auxLen j) → Alph)
    (a : Fin (r + 1)) (j : Fin r) (ha : a = j.succ)
    (ms1 : Fin a.val → Msg) (ms2 : Fin (j.val + 1) → Msg)
    (hms : ∀ t : Fin a.val, ms1 t = ms2 (t.cast (by rw [ha]; rfl)))
    (p1 : Fin (Fin.cons (α := fun _ ↦ ℕ) ℓ₀ auxLen a)) (p2 : Fin (auxLen j))
    (hp : p1.val = p2.val) :
    withOracleString π P_aux a ms1 p1 = P_aux j ms2 p2 := by
  subst ha
  simp only [withOracleString_succ]
  congr 1
  · funext t; exact hms t
  · exact Fin.ext hp

private def tsDecAddrs (s ℓ c μ q : ℕ) (Id : List (Fin (s * s))) :
    List (Σ j : Fin (tsDecTotR μ), Fin (tsDecProofLen s ℓ c μ q j)) :=
  (Id.map fun idx ↦ ⟨⟨1, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
    idx.cast (tsDecProofLen_rW s ℓ c μ q).symm⟩) ++
  ((List.finRange (2 * μ)).flatMap fun k ↦
    (List.finRange 3).map fun j ↦
      ⟨⟨2 + k.val, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
        j.cast (tsDecProofLen_rH s ℓ c μ q k).symm⟩) ++
  [⟨⟨2 + 2 * μ, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
    ⟨0, by rw [tsDecProofLen_rV]; omega⟩⟩]

private lemma tsDecAddrs_causal (s ℓ c μ q : ℕ) (Id : List (Fin (s * s))) :
    ∀ a ∈ tsDecAddrs s ℓ c μ q Id, a.1.val ≤ 2 + 2 * μ := by
  intro a ha
  simp only [tsDecAddrs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_singleton] at ha
  rcases ha with ((⟨idx, _, rfl⟩ | ⟨k, j, rfl⟩) | rfl) <;> (dsimp; omega)

private abbrev TsDecCoins (F : Type u) (ℓ c μ q : ℕ) : Type u :=
  F × (Fin (2 * μ) → F) × TsCoins F ℓ c μ 1 1 q q

private noncomputable def tsDecTree {F : Type u} [Field F] [DecidableEq F] [Fintype F]
    {s ℓ c μ q : ℕ}
    (hc1 : 1 ≤ c) (hs : s ≤ 2 ^ μ) (hℓ_card : ℓ ≤ Fintype.card F)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (I : List (Fin (s * s))) (dc : TsDecCoins F ℓ c μ q) :
    IOPTree (tsDecTotR μ) (tsDecProofLen s ℓ c μ q) (List F) F Unit Unit (Option (List F)) 0 :=
  let α := dc.1; let pt := dc.2.1; let tsC := dc.2.2; let Id := I.dedup
  let aVec : Fin 1 → Fin s → F :=
    fun _ r ↦ eqVec (fun i : Fin μ ↦ pt ⟨i.val, by omega⟩) ⟨r.val, lt_of_lt_of_le r.isLt hs⟩
  let bVec : Fin 1 → Fin s → F :=
    fun _ c' ↦ eqVec (fun i : Fin μ ↦ pt ⟨μ + i.val, by omega⟩) ⟨c'.val, lt_of_lt_of_le c'.isLt hs⟩
  let addrs := tsDecAddrs s ℓ c μ q Id
  let afterSC : IOPTree (tsDecTotR μ) (tsDecProofLen s ℓ c μ q) (List F) F Unit Unit
      (Option (List F)) (2 + 2 * μ) :=
    IOPTree.queryProofBatch addrs (tsDecAddrs_causal s ℓ c μ q Id) fun ans ↦
      let rd := lookupBatch addrs ans
      let wClaim : Fin (s * s) → F := fun idx ↦
        rd ⟨⟨1, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
          idx.cast (tsDecProofLen_rW s ℓ c μ q).symm⟩
      let H_dec : (k : Fin (2 * μ)) → (Fin k.val → F) → Fin 3 → F := fun k _ j ↦
        rd ⟨⟨2 + k.val, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
          j.cast (tsDecProofLen_rH s ℓ c μ q k).symm⟩
      let vEval : F :=
        rd ⟨⟨2 + 2 * μ, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
          ⟨0, by rw [tsDecProofLen_rV]; omega⟩⟩
      let claim : F := ∑ p : Fin Id.length, α ^ p.val * wClaim (Id[p.val])
      let scOk : Bool := sumcheckVerify 2 (2 * μ) claim H_dec pt
        (mleEval (pad2D hs (decWeightVec Id α)) pt * vEval)
      tsBatchIOPTree (cur0 := 2 + 2 * μ) hc1 hs hℓ_card
        (by dsimp [tsDecTotR, tsDecAuxR]; omega)
        E₀ fc (tsDecMatRound μ) (fun _ ↦ 0) (tsDecMatCausal μ) (tsDecMatFit s ℓ c μ q)
        (tsDecProofLen_ts_fit s ℓ c μ q) (fun _ ↦ 0) aVec bVec (fun _ ↦ vEval) tsC
        (fun tsOk ↦ if scOk && tsOk then some (I.map wClaim) else none)
  IOPTree.sendMsg (by dsimp [tsDecTotR, tsDecAuxR]; omega) []
    (IOPTree.sendMsg (by dsimp [tsDecTotR, tsDecAuxR]; omega) [α]
      (sendScalars (2 * μ) (by dsimp [tsDecTotR, tsDecAuxR]; omega) pt afterSC))

private noncomputable def tsDecHonestP {F : Type u} [Field F] [Fintype F]
    {s ℓ c μ : ℕ} (q : ℕ)
    (hℓ1 : 1 ≤ ℓ) (hs : s ≤ 2 ^ μ)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (w : Fin (s * s) → F) (I : List (Fin (s * s)))
    (j : Fin (tsDecAuxR μ)) (msgs : Fin (j.val + 1) → List F)
    (pos : Fin (tsDecAuxLen s c μ q j)) : F :=
  let Id := I.dedup
  if hj0 : j.val = 0 then w (pos.cast (by simp only [tsDecAuxLen, hj0, ↓reduceDIte]))
  else
    let α : F := ((msgs ⟨1, by omega⟩)[0]?).getD 0
    let tables : Fin 2 → Fin (2 ^ (2 * μ)) → F := ![pad2D hs (decWeightVec Id α), pad2D hs w]
    if hj1 : j.val < 1 + 2 * μ then
      let k : Fin (2 * μ) := ⟨j.val - 1, by omega⟩
      let ptPref : Fin k.val → F := fun t ↦
        ((msgs ⟨2 + t.val, by have ht : t.val < j.val - 1 := t.isLt; omega⟩)[0]?).getD 0
      polySumcheckHonestH (d := 2) decGatePoly tables k ptPref
        (pos.cast (by simp only [tsDecAuxLen, hj0, hj1, ↓reduceDIte]))
    else
      let pt : Fin (2 * μ) → F := fun t ↦ ((msgs ⟨2 + t.val, by omega⟩)[0]?).getD 0
      if hj2 : j.val = 1 + 2 * μ then mleEval (pad2D hs w) pt
      else
        let idx : Fin (tsExtraRounds μ) := ⟨j.val - (2 + 2 * μ), by
          have := j.isLt; dsimp [tsDecAuxR] at this ⊢; omega⟩
        let aVec : Fin 1 → Fin s → F := fun _ r ↦
          eqVec (fun i : Fin μ ↦ pt ⟨i.val, by omega⟩) ⟨r.val, lt_of_lt_of_le r.isLt hs⟩
        let bVec : Fin 1 → Fin s → F := fun _ c' ↦
          eqVec (fun i : Fin μ ↦ pt ⟨μ + i.val, by omega⟩) ⟨c'.val, lt_of_lt_of_le c'.isLt hs⟩
        tsBatchHonestRound (cur0 := 2 + 2 * μ) (M_cnt := 1) (E_cnt := 1) (qCol := q) (qRow := q)
          hℓ1 hs E₀ fc (fun _ ↦ w) (fun _ ↦ 0) aVec bVec idx
          (fun t ↦ msgs (t.cast (by dsimp [idx]; omega)))
          (pos.cast (by simp only [tsDecAuxLen, hj0, hj1, hj2, ↓reduceDIte, idx]))

private lemma tsDecAuxLen_sum_le {s c μ q : ℕ} (hs1 : 1 ≤ s) (hμ1_le : μ + 1 ≤ 2 * s)
    (hc2μ_le : c * 2 ^ μ ≤ 32 * (s * s)) :
    (∑ j : Fin (tsDecAuxR μ), tsDecAuxLen s c μ q j) ≤
      (1 + 32 * (tsNumVecs 1 1 q + 1) + 12 + tsNumVecs 1 1 q + 1) * (s * s) := by
  have hsplit : ∀ (f : Fin (tsDecAuxR μ) → ℕ),
      (∑ j : Fin (tsDecAuxR μ), f j) =
        f ⟨0, by dsimp [tsDecAuxR]; omega⟩ +
        (∑ k : Fin (2 * μ), f ⟨1 + k.val, by dsimp [tsDecAuxR]; omega⟩) +
        f ⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩ +
        (∑ i : Fin (tsExtraRounds μ),
          f ⟨(2 + 2 * μ) + i.val, by dsimp [tsDecAuxR]; omega⟩) := by
    intro f
    have hcard' : tsDecAuxR μ = 1 + (2 * μ + (1 + tsExtraRounds μ)) := by dsimp [tsDecAuxR]; omega
    let g : Fin (1 + (2 * μ + (1 + tsExtraRounds μ))) → ℕ := fun i ↦ f (i.cast hcard'.symm)
    have htot' : (∑ j : Fin (tsDecAuxR μ), f j) =
        ∑ i : Fin (1 + (2 * μ + (1 + tsExtraRounds μ))), g i :=
      Fintype.sum_equiv (Fin.castOrderIso hcard').toEquiv _ _ fun _ ↦ rfl
    have hadd : ∀ a b (h : Fin (a + b) → ℕ), (∑ i : Fin (a + b), h i) =
        (∑ i : Fin a, h ⟨i.val, by omega⟩) + (∑ j : Fin b, h ⟨a + j.val, by omega⟩) := by
      intro a b h; rw [Fin.sum_univ_add]; rfl
    rw [htot', hadd 1 _, Fin.sum_univ_one, hadd (2 * μ) _, hadd 1 _, Fin.sum_univ_one]
    simp only [Fin.val_zero]; dsimp only [g]
    have hcongr : ∀ {a b : Fin (tsDecAuxR μ)}, a.val = b.val → f a = f b :=
      fun h ↦ congrArg f (Fin.ext h)
    have hA : f (Fin.cast hcard'.symm ⟨0, by omega⟩) =
        f ⟨0, by dsimp [tsDecAuxR]; omega⟩ := hcongr rfl
    have hB : (∑ k : Fin (2 * μ), f (Fin.cast hcard'.symm ⟨1 + k.val, by omega⟩)) =
        ∑ k : Fin (2 * μ), f ⟨1 + k.val, by dsimp [tsDecAuxR]; omega⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ hcongr rfl
    have hC : f (Fin.cast hcard'.symm ⟨1 + (2 * μ + 0), by omega⟩) =
        f ⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩ := hcongr (by simp)
    have hD : (∑ i : Fin (tsExtraRounds μ),
        f (Fin.cast hcard'.symm ⟨1 + (2 * μ + (1 + i.val)), by omega⟩)) =
        ∑ i : Fin (tsExtraRounds μ),
          f ⟨(2 + 2 * μ) + i.val, by dsimp [tsDecAuxR]; omega⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ hcongr (by simp; omega)
    rw [hA, hB, hC, hD]; ring
  rw [hsplit]
  have h0 : tsDecAuxLen s c μ q ⟨0, by dsimp [tsDecAuxR]; omega⟩ = s * s := tsDecAuxLen_zero ..
  have h1 : (∑ k : Fin (2 * μ),
      tsDecAuxLen s c μ q ⟨1 + k.val, by dsimp [tsDecAuxR]; omega⟩) = 6 * μ := by
    simp [tsDecAuxLen_sc]; ring
  have h2' : tsDecAuxLen s c μ q ⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩ = 1 := tsDecAuxLen_eval ..
  have h3 : (∑ i : Fin (tsExtraRounds μ),
        tsDecAuxLen s c μ q ⟨(2 + 2 * μ) + i.val, by dsimp [tsDecAuxR]; omega⟩) ≤
      (tsNumVecs 1 1 q + 1) * (c * 2 ^ μ) + 6 * μ + tsNumVecs 1 1 q := by
    have heq : (∑ i : Fin (tsExtraRounds μ),
          tsDecAuxLen s c μ q ⟨(2 + 2 * μ) + i.val, by dsimp [tsDecAuxR]; omega⟩) =
        ∑ i : Fin (tsExtraRounds μ), tsRoundLen c μ 1 1 q i :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp [tsDecAuxLen, show ¬ (2 + 2 * μ) + i.val < 1 + 2 * μ by omega,
          show (2 + 2 * μ) + i.val ≠ 1 + 2 * μ by omega]
    rw [heq]; exact sum_tsRoundLen_le c μ 1 1 q
  have hss_ge : 1 ≤ s * s := Nat.mul_pos hs1 hs1
  have hμ_le_ss : μ ≤ s * s := by nlinarith
  have hmul1 : (tsNumVecs 1 1 q + 1) * (c * 2 ^ μ) ≤ (tsNumVecs 1 1 q + 1) * (32 * (s * s)) :=
    Nat.mul_le_mul_left _ hc2μ_le
  rw [h0, h1, h2']; nlinarith

private lemma tsDecTree_eval {F : Type u} [Field F] [DecidableEq F] [Fintype F]
    {s ℓ c μ q : ℕ}
    (hc1 : 1 ≤ c) (hs : s ≤ 2 ^ μ) (hℓ_card : ℓ ≤ Fintype.card F)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (I : List (Fin (s * s))) (π : Fin (ℓ * ℓ) → F)
    (P_aux : (j : Fin (tsDecAuxR μ)) → (Fin (j.val + 1) → List F) →
      Fin (tsDecAuxLen s c μ q j) → F)
    (dc : TsDecCoins F ℓ c μ q) :
    let P := withOracleString π P_aux
    let Id := I.dedup
    let α := dc.1; let pt := dc.2.1; let tsC := dc.2.2
    let msgs₀ : Fin (2 + 2 * μ) → List F :=
      appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α]) (fun i ↦ [pt i])
    let wClaim : Fin (s * s) → F := fun idx ↦
      P_aux ⟨0, by dsimp [tsDecAuxR]; omega⟩ (fun _ ↦ [])
        (idx.cast (tsDecAuxLen_zero s c μ q).symm)
    let H_dec : (k : Fin (2 * μ)) → (Fin k.val → F) → Fin 3 → F := fun k ptPref j ↦
      P_aux ⟨1 + k.val, by dsimp [tsDecAuxR]; omega⟩
        (fun t ↦ appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α])
          (fun i : Fin k.val ↦ [ptPref i]) (t.cast (by dsimp; omega)))
        (j.cast (tsDecAuxLen_sc s c μ q k).symm)
    let vEval : F :=
      P_aux ⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩ (fun t ↦ msgs₀ (t.cast (by dsimp; omega)))
        ⟨0, by rw [tsDecAuxLen_eval]; omega⟩
    let aVec : Fin 1 → Fin s → F :=
      fun _ r ↦ eqVec (fun i : Fin μ ↦ pt ⟨i.val, by omega⟩) ⟨r.val, lt_of_lt_of_le r.isLt hs⟩
    let bVec : Fin 1 → Fin s → F :=
      fun _ c' ↦ eqVec (fun i : Fin μ ↦ pt ⟨μ + i.val, by omega⟩)
        ⟨c'.val, lt_of_lt_of_le c'.isLt hs⟩
    let scOk : Bool :=
      sumcheckVerify 2 (2 * μ) (∑ p : Fin Id.length, α ^ p.val * wClaim (Id[p.val]))
        H_dec pt (mleEval (pad2D hs (decWeightVec Id α)) pt * vEval)
    let tsOk : Bool :=
      (tsBatchIOPTree (cur0 := 2 + 2 * μ) hc1 hs hℓ_card (by dsimp [tsDecTotR, tsDecAuxR]; omega)
        E₀ fc (tsDecMatRound μ) (fun _ ↦ 0) (tsDecMatCausal μ) (tsDecMatFit s ℓ c μ q)
        (tsDecProofLen_ts_fit s ℓ c μ q) (fun _ ↦ 0) aVec bVec (fun _ ↦ vEval) tsC id).eval
        (fun _ ↦ PUnit.unit) P msgs₀
    (tsDecTree hc1 hs hℓ_card E₀ fc I dc).eval (fun _ ↦ PUnit.unit) P Fin.elim0 =
      if scOk && tsOk then some (I.map wClaim) else none := by
  rcases dc with ⟨α, pt, tsC⟩
  dsimp only [tsDecTree]
  simp only [IOPTree.eval_sendMsg, eval_sendScalars, IOPTree.eval_queryProofBatch]
  let P := withOracleString π P_aux; let Id := I.dedup
  let msgs₀ : Fin (2 + 2 * μ) → List F :=
    appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α]) (fun i ↦ [pt i])
  have hms0 : msgs₀ ⟨0, by omega⟩ = [] := by
    dsimp only [msgs₀]; rw [appendMsgs_of_lt _ _ _ (by dsimp; omega)]
    have h0 : (⟨0, by omega⟩ : Fin 2) = (⟨0, by omega⟩ : Fin 1).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    exact Fin.snoc_last (α := fun _ ↦ List F) [] Fin.elim0
  let addrs := tsDecAddrs s ℓ c μ q Id
  let rd := lookupBatch addrs (IOPTree.readBatch P msgs₀ addrs (tsDecAddrs_causal s ℓ c μ q Id))
  have hW_rd : ∀ idx ∈ Id,
      rd ⟨⟨1, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
        idx.cast (tsDecProofLen_rW s ℓ c μ q).symm⟩ =
      P_aux ⟨0, by dsimp [tsDecAuxR]; omega⟩ (fun _ ↦ [])
        (idx.cast (tsDecAuxLen_zero s c μ q).symm) := by
    intro idx hidx
    have hmem : (⟨⟨1, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
        idx.cast (tsDecProofLen_rW s ℓ c μ q).symm⟩ :
        Σ j : Fin (tsDecTotR μ), Fin (tsDecProofLen s ℓ c μ q j)) ∈ addrs := by
      simp only [addrs, tsDecAddrs, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨idx, hidx, rfl⟩)
    dsimp only [rd]
    rw [lookupBatch_readBatch P msgs₀ addrs (tsDecAddrs_causal s ℓ c μ q Id) _ hmem]
    refine withOracleString_eq_aux π P_aux _ ⟨0, by dsimp [tsDecAuxR]; omega⟩ rfl _ _ (fun t ↦ by
      have ht : t.val = 0 := by have := t.isLt; dsimp at this; omega
      convert hms0 using 2; exact Fin.ext ht) _ _ rfl
  have hH_rd : ∀ k : Fin (2 * μ),
      (fun j : Fin 3 ↦
        rd ⟨⟨2 + k.val, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
          j.cast (tsDecProofLen_rH s ℓ c μ q k).symm⟩) =
      P_aux ⟨1 + k.val, by dsimp [tsDecAuxR]; omega⟩
        (fun t ↦ appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α])
          (fun i : Fin k.val ↦ [prefixVec (Nat.le_of_lt k.isLt) pt i])
          (t.cast (by dsimp; omega))) ∘
        fun j : Fin 3 ↦ j.cast (tsDecAuxLen_sc s c μ q k).symm := by
    intro k; funext j
    have hmem : (⟨⟨2 + k.val, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
        j.cast (tsDecProofLen_rH s ℓ c μ q k).symm⟩ :
        Σ j : Fin (tsDecTotR μ), Fin (tsDecProofLen s ℓ c μ q j)) ∈ addrs := by
      simp only [addrs, tsDecAddrs, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and]; exact Or.inl (Or.inr ⟨k, j, rfl⟩)
    dsimp only [rd]
    rw [lookupBatch_readBatch P msgs₀ addrs (tsDecAddrs_causal s ℓ c μ q Id) _ hmem]
    refine withOracleString_eq_aux π P_aux _ ⟨1 + k.val, by dsimp [tsDecAuxR]; omega⟩
      (Fin.ext (by dsimp; omega)) _ _ (fun t ↦ by
        simp only [msgs₀, appendMsgs_apply, Fin.val_cast]; rfl) _ _ rfl
  have hV_rd : rd ⟨⟨2 + 2 * μ, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
        ⟨0, by rw [tsDecProofLen_rV]; omega⟩⟩ =
      P_aux ⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩ (fun t ↦ msgs₀ (t.cast (by dsimp; omega)))
        ⟨0, by rw [tsDecAuxLen_eval]; omega⟩ := by
    have hmem : (⟨⟨2 + 2 * μ, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
        ⟨0, by rw [tsDecProofLen_rV]; omega⟩⟩ :
        Σ j : Fin (tsDecTotR μ), Fin (tsDecProofLen s ℓ c μ q j)) ∈ addrs := by
      simp [addrs, tsDecAddrs]
    dsimp only [rd]
    rw [lookupBatch_readBatch P msgs₀ addrs (tsDecAddrs_causal s ℓ c μ q Id) _ hmem]
    refine withOracleString_eq_aux π P_aux
      ⟨2 + 2 * μ, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩
      ⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩
      (Fin.ext (by dsimp; omega)) _ _ (fun _ ↦ congrArg msgs₀ (Fin.ext rfl)) _ _ rfl
  have hmap : I.map (fun idx ↦ rd ⟨⟨1, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
        idx.cast (tsDecProofLen_rW s ℓ c μ q).symm⟩) =
      I.map (fun idx ↦ P_aux ⟨0, by dsimp [tsDecAuxR]; omega⟩ (fun _ ↦ [])
        (idx.cast (tsDecAuxLen_zero s c μ q).symm)) :=
    List.map_congr_left fun idx hidx ↦ hW_rd idx (List.mem_dedup.mpr hidx)
  have hclaim : (∑ p : Fin Id.length, α ^ p.val *
        rd ⟨⟨1, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
          (Id[p.val]).cast (tsDecProofLen_rW s ℓ c μ q).symm⟩) =
      ∑ p : Fin Id.length, α ^ p.val *
        P_aux ⟨0, by dsimp [tsDecAuxR]; omega⟩ (fun _ ↦ [])
          ((Id[p.val]).cast (tsDecAuxLen_zero s c μ q).symm) :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hW_rd (Id[p.val]) (List.getElem_mem _)]
  have hsc : sumcheckVerify 2 (2 * μ)
      (∑ p : Fin Id.length, α ^ p.val *
        rd ⟨⟨1, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
          (Id[p.val]).cast (tsDecProofLen_rW s ℓ c μ q).symm⟩)
      (fun k _ j ↦ rd ⟨⟨2 + k.val, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
        j.cast (tsDecProofLen_rH s ℓ c μ q k).symm⟩)
      pt (mleEval (pad2D hs (decWeightVec Id α)) pt *
        rd ⟨⟨2 + 2 * μ, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
          ⟨0, by rw [tsDecProofLen_rV]; omega⟩⟩) =
      sumcheckVerify 2 (2 * μ)
        (∑ p : Fin Id.length, α ^ p.val *
          P_aux ⟨0, by dsimp [tsDecAuxR]; omega⟩ (fun _ ↦ [])
            ((Id[p.val]).cast (tsDecAuxLen_zero s c μ q).symm))
        (fun k ptPref j ↦
          P_aux ⟨1 + k.val, by dsimp [tsDecAuxR]; omega⟩
            (fun t ↦ appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α])
              (fun i : Fin k.val ↦ [ptPref i]) (t.cast (by dsimp; omega)))
            (j.cast (tsDecAuxLen_sc s c μ q k).symm))
        pt (mleEval (pad2D hs (decWeightVec Id α)) pt *
          P_aux ⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩ (fun t ↦ msgs₀ (t.cast (by dsimp; omega)))
            ⟨0, by rw [tsDecAuxLen_eval]; omega⟩) := by
    rw [hclaim, hV_rd]; exact sumcheckVerify_congr hH_rd
  rw [tsBatchIOPTree_eval, tsBatchIOPTree_eval]; dsimp only [id_eq]
  dsimp only [rd, addrs, P, Id, msgs₀] at hV_rd hsc hmap
  rw [hsc, hV_rd, hmap]

private lemma tsDecTree_complete {F : Type u} [Field F] [DecidableEq F] [Fintype F]
    {s ℓ c μ q : ℕ}
    (h2 : (2 : F) ≠ 0) (hc1 : 1 ≤ c) (hs : s ≤ 2 ^ μ) (hℓ1 : 1 ≤ ℓ)
    (hℓ_card : ℓ ≤ Fintype.card F)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (w : Fin (s * s) → F) (I : List (Fin (s * s))) (dc : TsDecCoins F ℓ c μ q) :
    (tsDecTree hc1 hs hℓ_card E₀ fc I dc).eval (fun _ ↦ PUnit.unit)
        (withOracleString ((E₀.tensor E₀).encode w) (tsDecHonestP q hℓ1 hs E₀ fc w I)) Fin.elim0 =
      some (restrictPositions w I) := by
  rcases dc with ⟨α, pt, tsC⟩
  rw [tsDecTree_eval]
  let Id := I.dedup
  let msgs₀ : Fin (2 + 2 * μ) → List F :=
    appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α]) (fun i ↦ [pt i])
  have hw_cl : ∀ idx : Fin (s * s),
      tsDecHonestP q hℓ1 hs E₀ fc w I ⟨0, by dsimp [tsDecAuxR]; omega⟩ (fun _ ↦ [])
        (idx.cast (tsDecAuxLen_zero s c μ q).symm) = w idx := fun idx ↦ by
    simp only [tsDecHonestP, ↓reduceDIte]; congr 1
  have hH_cl : ∀ k : Fin (2 * μ),
      (fun j : Fin 3 ↦
        tsDecHonestP q hℓ1 hs E₀ fc w I ⟨1 + k.val, by dsimp [tsDecAuxR]; omega⟩
          (fun t ↦ appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α])
            (fun i : Fin k.val ↦ [prefixVec (Nat.le_of_lt k.isLt) pt i])
            (t.cast (by dsimp; omega)))
          (j.cast (tsDecAuxLen_sc s c μ q k).symm)) =
      polySumcheckHonestH (d := 2) decGatePoly ![pad2D hs (decWeightVec Id α), pad2D hs w] k
        (prefixVec (Nat.le_of_lt k.isLt) pt) := by
    intro k; funext j
    have h1 : (appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α])
        (fun i : Fin k.val ↦ [prefixVec (Nat.le_of_lt k.isLt) pt i])
        (Fin.cast (by omega) (⟨1, by omega⟩ : Fin (1 + k.val + 1)))) = [α] := by
      rw [appendMsgs_of_lt _ _ _ (by dsimp; omega)]
      exact Fin.snoc_last (α := fun _ ↦ List F) [α] _
    have hα : ((appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α])
        (fun i : Fin k.val ↦ [prefixVec (Nat.le_of_lt k.isLt) pt i])
        (Fin.cast (by omega) (⟨1, by omega⟩ : Fin (1 + k.val + 1))))[0]?).getD 0 = α := by
      rw [h1]; rfl
    have hk_eq : (⟨(1 + k.val) - 1, by omega⟩ : Fin (2 * μ)) = k := Fin.ext (by dsimp; omega)
    simp only [tsDecHonestP, show 1 + k.val ≠ 0 by omega, show 1 + k.val < 1 + 2 * μ by omega,
      ↓reduceDIte]
    rw [hα]
    have hpref : ∀ t : Fin ((1 + k.val) - 1),
        ((appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α])
          (fun i : Fin k.val ↦ [prefixVec (Nat.le_of_lt k.isLt) pt i])
          (Fin.cast (by omega) (⟨2 + t.val, by have := t.isLt; omega⟩ :
            Fin (1 + k.val + 1))))[0]?).getD 0 =
        prefixVec (Nat.le_of_lt k.isLt) pt (t.cast (by omega)) := fun t ↦ by
      rw [appendMsgs_of_ge _ _ _ (by dsimp; omega)]
      change prefixVec (Nat.le_of_lt k.isLt) pt ⟨2 + t.val - 2, _⟩ = _
      congr 1; exact Fin.ext (by dsimp; omega)
    have hcast : ∀ (k₁ k₂ : Fin (2 * μ)) (hk : k₁ = k₂) (r₁ : Fin k₁.val → F) (r₂ : Fin k₂.val → F),
        (∀ t : Fin k₁.val, r₁ t = r₂ (t.cast (congrArg Fin.val hk))) →
        ∀ j₁ j₂ : Fin 3, j₁.val = j₂.val →
          polySumcheckHonestH (d := 2) decGatePoly ![pad2D hs (decWeightVec Id α), pad2D hs w]
            k₁ r₁ j₁ =
          polySumcheckHonestH (d := 2) decGatePoly ![pad2D hs (decWeightVec Id α), pad2D hs w]
            k₂ r₂ j₂ := by
      rintro k₁ _ rfl r₁ r₂ hr j₁ j₂ hj
      have hr' : r₁ = r₂ := funext fun t ↦ hr t
      subst hr'; rw [Fin.ext hj]
    exact hcast _ k hk_eq _ _ hpref _ j rfl
  have hv_cl : tsDecHonestP q hℓ1 hs E₀ fc w I ⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩
      (fun t ↦ msgs₀ (t.cast (by dsimp; omega))) ⟨0, by rw [tsDecAuxLen_eval]; omega⟩ =
        mleEval (pad2D hs w) pt := by
    have hp : (fun t : Fin (2 * μ) ↦
        ((msgs₀ (Fin.cast (by omega) (⟨2 + t.val, by omega⟩ :
          Fin (1 + 2 * μ + 1))))[0]?).getD 0) = pt := by
      funext t
      dsimp only [msgs₀]; rw [appendMsgs_of_ge _ _ _ (by dsimp; omega)]
      change pt ⟨2 + t.val - 2, _⟩ = pt t
      congr 1; exact Fin.ext (by dsimp; omega)
    simp only [tsDecHonestP, show 1 + 2 * μ ≠ 0 by omega, lt_irrefl, ↓reduceDIte]
    exact congrArg (mleEval (pad2D hs w)) hp
  have hsc_ok : sumcheckVerify 2 (2 * μ)
      (∑ p : Fin Id.length, α ^ p.val *
        tsDecHonestP q hℓ1 hs E₀ fc w I ⟨0, by dsimp [tsDecAuxR]; omega⟩ (fun _ ↦ [])
          ((Id[p.val]).cast (tsDecAuxLen_zero s c μ q).symm))
      (fun k ptPref j ↦
        tsDecHonestP q hℓ1 hs E₀ fc w I ⟨1 + k.val, by dsimp [tsDecAuxR]; omega⟩
          (fun t ↦ appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α])
            (fun i : Fin k.val ↦ [ptPref i]) (t.cast (by dsimp; omega)))
          (j.cast (tsDecAuxLen_sc s c μ q k).symm))
      pt (mleEval (pad2D hs (decWeightVec Id α)) pt *
        tsDecHonestP q hℓ1 hs E₀ fc w I ⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩
          (fun t ↦ msgs₀ (t.cast (by dsimp; omega))) ⟨0, by rw [tsDecAuxLen_eval]; omega⟩) =
      true := by
    simp_rw [hw_cl]; rw [hv_cl, sumcheckVerify_congr hH_cl]
    have hsum' : (∑ p : Fin Id.length, α ^ p.val * w (Id[p.val])) =
        ∑ i : Fin (2 ^ (2 * μ)),
          decGate (fun a ↦ ![pad2D hs (decWeightVec Id α), pad2D hs w] a i) := by
      rw [← sum_pad2D_decWeight hs Id α w]; rfl
    rw [hsum']
    simpa [decGate] using sumcheck_honest_complete decGate decGatePoly decGatePoly_deg
      decGatePoly_eval ![pad2D hs (decWeightVec Id α), pad2D hs w] pt
  have hts_ok : (tsBatchIOPTree (cur0 := 2 + 2 * μ) hc1 hs hℓ_card
      (by dsimp [tsDecTotR, tsDecAuxR]; omega)
      E₀ fc (tsDecMatRound μ) (fun _ ↦ 0) (tsDecMatCausal μ) (tsDecMatFit s ℓ c μ q)
      (tsDecProofLen_ts_fit s ℓ c μ q) (fun _ ↦ 0)
      (fun _ r ↦ eqVec (fun i : Fin μ ↦ pt ⟨i.val, by omega⟩) ⟨r.val, lt_of_lt_of_le r.isLt hs⟩)
      (fun _ c' ↦ eqVec (fun i : Fin μ ↦ pt ⟨μ + i.val, by omega⟩)
        ⟨c'.val, lt_of_lt_of_le c'.isLt hs⟩)
      (fun _ ↦ tsDecHonestP q hℓ1 hs E₀ fc w I ⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩
        (fun t ↦ msgs₀ (t.cast (by dsimp; omega))) ⟨0, by rw [tsDecAuxLen_eval]; omega⟩)
      tsC id).eval (fun _ ↦ PUnit.unit)
      (withOracleString ((E₀.tensor E₀).encode w) (tsDecHonestP q hℓ1 hs E₀ fc w I)) msgs₀ =
      true := by
    rw [hv_cl]
    refine tsBatchIOPTree_complete h2 hc1 hs hℓ1 hℓ_card
      (by dsimp [tsDecTotR, tsDecAuxR]; omega) E₀ fc (tsDecMatRound μ) (fun _ ↦ 0)
      (tsDecMatCausal μ) (tsDecMatFit s ℓ c μ q) (tsDecProofLen_ts_fit s ℓ c μ q)
      (fun _ ↦ w) (fun _ ↦ 0) _ _ (fun _ ↦ mleEval (pad2D hs w) pt)
      (fun _ ↦ mleEval_pad2D_eq_tsBilinearEval hs w pt)
      (withOracleString ((E₀.tensor E₀).encode w) (tsDecHonestP q hℓ1 hs E₀ fc w I)) msgs₀
      (fun _ ↦ by
        funext idx
        simp only [tsExtractMs_apply, tsDecMatRound]
        change withOracleString ((E₀.tensor E₀).encode w) (tsDecHonestP q hℓ1 hs E₀ fc w I)
          0 _ _ = _
        rw [withOracleString_zero]
        exact congrArg ((E₀.tensor E₀).encode w) (Fin.ext (zero_add idx.val)))
      (fun idx ms pos hpre ↦ ?_) tsC id
    have hpt_ms : (fun t : Fin (2 * μ) ↦ ((ms ⟨2 + t.val, by omega⟩)[0]?).getD 0) = pt := by
      funext t
      have h1 := hpre ⟨2 + t.val, by omega⟩
      rw [h1]; dsimp only [msgs₀]; rw [appendMsgs_of_ge _ _ _ (by dsimp; omega)]
      change pt ⟨2 + t.val - 2, _⟩ = pt t; congr 1; exact Fin.ext (by dsimp; omega)
    refine (withOracleString_eq_aux ((E₀.tensor E₀).encode w) (tsDecHonestP q hℓ1 hs E₀ fc w I)
      ⟨(2 + 2 * μ) + 1 + idx.val, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩
      ⟨(2 + 2 * μ) + idx.val, by dsimp [tsDecAuxR]; omega⟩ (Fin.ext (by dsimp; omega))
      ms (fun t ↦ ms (t.cast (by dsimp; omega))) (fun _ ↦ rfl) _
      ⟨pos.val, by
        have hlen : tsDecAuxLen s c μ q ⟨(2 + 2 * μ) + idx.val, by dsimp [tsDecAuxR]; omega⟩ =
            tsRoundLen c μ 1 1 q idx := by
          simp [tsDecAuxLen, show ¬ (2 + 2 * μ) + idx.val < 1 + 2 * μ by omega,
            show (2 + 2 * μ) + idx.val ≠ 1 + 2 * μ by omega]
        rw [hlen]; exact pos.isLt⟩ rfl).trans ?_
    simp only [tsDecHonestP, show (2 + 2 * μ) + idx.val ≠ 0 by omega,
      show ¬ (2 + 2 * μ) + idx.val < 1 + 2 * μ by omega,
      show (2 + 2 * μ) + idx.val ≠ 1 + 2 * μ by omega, ↓reduceDIte]
    have hts_congr : ∀ (a₁ a₂ b₁ b₂ : Fin 1 → Fin s → F) (i₁ i₂ : Fin (tsExtraRounds μ))
        (hi : i₁ = i₂) (m₁ : Fin (2 + 2 * μ + 1 + i₁.val) → List F)
        (m₂ : Fin (2 + 2 * μ + 1 + i₂.val) → List F)
        (p₁ : Fin (tsRoundLen c μ 1 1 q i₁)) (p₂ : Fin (tsRoundLen c μ 1 1 q i₂)),
        a₁ = a₂ → b₁ = b₂ → (∀ t, m₁ t = m₂ (t.cast (by rw [hi]))) → p₁.val = p₂.val →
        tsBatchHonestRound (cur0 := 2 + 2 * μ) (M_cnt := 1) (E_cnt := 1) (qCol := q) (qRow := q)
          hℓ1 hs E₀ fc (fun _ ↦ w) (fun _ ↦ 0) a₁ b₁ i₁ m₁ p₁ =
        tsBatchHonestRound (cur0 := 2 + 2 * μ) (M_cnt := 1) (E_cnt := 1) (qCol := q) (qRow := q)
          hℓ1 hs E₀ fc (fun _ ↦ w) (fun _ ↦ 0) a₂ b₂ i₂ m₂ p₂ := by
      rintro a₁ _ b₁ _ i₁ _ rfl m₁ m₂ p₁ p₂ rfl rfl hm hp
      have hm' : m₁ = m₂ := funext hm
      subst hm'; rw [Fin.ext hp]
    refine hts_congr _ _ _ _ _ idx (Fin.ext (by dsimp; omega)) _ ms _ pos ?_ ?_
      (fun _ ↦ congrArg ms (Fin.ext rfl)) rfl
    · funext _ r; congr 1; funext i; exact congrFun hpt_ms ⟨i.val, by omega⟩
    · funext _ c'; congr 1; funext i; exact congrFun hpt_ms ⟨μ + i.val, by omega⟩
  dsimp only; rw [hsc_ok, hts_ok]
  have hmap_w : I.map (fun idx ↦ tsDecHonestP q hℓ1 hs E₀ fc w I ⟨0, by dsimp [tsDecAuxR]; omega⟩
      (fun _ ↦ []) (idx.cast (tsDecAuxLen_zero s c μ q).symm)) = restrictPositions w I :=
    List.map_congr_left fun idx _ ↦ hw_cl idx
  simp only [Bool.and_self, ↓reduceIte, hmap_w]

private lemma tsDecTree_sound {F : Type u} [Field F] [DecidableEq F] [Fintype F]
    {s ℓ c μ q : ℕ} [NeZero ℓ] [NeZero c] {δ₀ δ : ℝ}
    (h2 : (2 : F) ≠ 0) (hs1 : 1 ≤ s) (hℓ1 : 1 ≤ ℓ) (hc8 : 8 ≤ c) (hc1 : 1 ≤ c) (hs : s ≤ 2 ^ μ)
    (hℓ_card : ℓ ≤ Fintype.card F)
    (E₀ : LinearEncodableCode F s ℓ)
    (hδ₀ : 0 < δ₀) (hδ₀_dist : δ₀ ≤ encodingRelDist E₀.encode)
    (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀ ^ 2 / 4)
    (hq_miss : ∀ (S : Finset (Fin ℓ)), δ / 4 * (ℓ : ℝ) ≤ (S.card : ℝ) →
      (PMF.uniformOfFintype (Fin q → Fin ℓ)).toOuterMeasure {J | ∀ r : Fin q, J r ∉ S} ≤
        ENNReal.ofReal ((1 : ℝ) / 200))
    (fc : FoldableCode F c μ)
    (hfc_good : ∀ (i : ℕ) (hi : i ≤ μ) (m : Fin (2 ^ i) → F),
      m ≠ 0 → 3 * (c * 2 ^ i) ≤ 4 * hammingNorm (fc.encode i hi m))
    (I : List (Fin (s * s))) (w : Fin (s * s) → F) (π : Fin (ℓ * ℓ) → F)
    (P_aux : (j : Fin (tsDecAuxR μ)) → (Fin (j.val + 1) → List F) →
      Fin (tsDecAuxLen s c μ q j) → F)
    (hdist : finRelHammingDist π ((E₀.tensor E₀).encode w) ≤ δ) :
    (PMF.uniformOfFintype (TsDecCoins F ℓ c μ q)).toOuterMeasure
      ((fun dc ↦ (tsDecTree hc1 hs hℓ_card E₀ fc I dc).eval (fun _ ↦ PUnit.unit)
          (withOracleString π P_aux) Fin.elim0) ⁻¹'
        {out | out ≠ some (restrictPositions w I) ∧ out ≠ none}) ≤
      (((s * s + 4 * μ +
          (μ * (ℓ + 1) + tsNumEqs 1 1 q q + 4 * μ + 2 * (c * 2 ^ μ) + 2) : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞)) +
      (ENNReal.ofReal (2 * ((1 : ℝ) / 200)) + ENNReal.ofReal ((1 : ℝ) / 1000)) := by
  let Id := I.dedup
  let P := withOracleString π P_aux
  let wClaim : Fin (s * s) → F := fun idx ↦
    P_aux ⟨0, by dsimp [tsDecAuxR]; omega⟩ (fun _ ↦ [])
      (idx.cast (tsDecAuxLen_zero s c μ q).symm)
  by_cases hagree : ∀ idx ∈ I, wClaim idx = w idx
  · have hemp : ((fun dc ↦ (tsDecTree hc1 hs hℓ_card E₀ fc I dc).eval (fun _ ↦ PUnit.unit)
          (withOracleString π P_aux) Fin.elim0) ⁻¹'
        {out | out ≠ some (restrictPositions w I) ∧ out ≠ none}) = ∅ := by
      ext dc; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [tsDecTree_eval]
      have hmap_eq : I.map wClaim = restrictPositions w I := List.map_congr_left hagree
      rw [hmap_eq]; split_ifs <;> simp
    rw [hemp]; simp
  · push Not at hagree
    obtain ⟨idx₀, hidx₀_mem, hidx₀_ne⟩ := hagree
    have hidx₀_Id : idx₀ ∈ Id := List.mem_dedup.mpr hidx₀_mem
    obtain ⟨p₀, hp₀_lt, hp₀_eq⟩ := List.getElem_of_mem hidx₀_Id
    let diffV : Fin Id.length → F := fun p ↦ wClaim (Id[p.val]) - w (Id[p.val])
    have hdiff_ne : ∃ p : Fin Id.length, diffV p ≠ 0 :=
      ⟨⟨p₀, hp₀_lt⟩, sub_ne_zero.mpr (by simpa [hp₀_eq] using hidx₀_ne)⟩
    have hId_le : Id.length ≤ s * s := by
      have hnd : Id.Nodup := List.nodup_dedup I
      simpa [Fintype.card_fin] using hnd.length_le_card
    have hα_prob : (PMF.uniformOfFintype F).toOuterMeasure
        {α : F | (∑ p : Fin Id.length, α ^ p.val * diffV p) = 0} ≤
        ((s * s : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
      (rlc_zero_prob_le diffV hdiff_ne).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr hId_le) _)
    let ε_ts : ℝ≥0∞ :=
      (((μ * (ℓ + 1) + tsNumEqs 1 1 q q + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞)) + ENNReal.ofReal (2 * ((1 : ℝ) / 200)) +
        ENNReal.ofReal ((1 : ℝ) / 1000)
    have hstep1 : (PMF.uniformOfFintype (TsDecCoins F ℓ c μ q)).toOuterMeasure
        ((fun dc ↦ (tsDecTree hc1 hs hℓ_card E₀ fc I dc).eval (fun _ ↦ PUnit.unit) P
            Fin.elim0) ⁻¹' {out | out ≠ some (restrictPositions w I) ∧ out ≠ none}) ≤
        (((s * s : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
          ((((4 * μ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) + ε_ts) := by
      refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
        (fun α : F ↦ (∑ p : Fin Id.length, α ^ p.val * diffV p) ≠ 0) _
        (p_top := ((s * s : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
        (p_bot := (((4 * μ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) + ε_ts) ?_ ?_
      · simpa only [not_not] using hα_prob
      · intro α hα_ne
        let claim : F := ∑ p : Fin Id.length, α ^ p.val * wClaim (Id[p.val])
        let H_dec : (k : Fin (2 * μ)) → (Fin k.val → F) → Fin 3 → F := fun k ptPref j ↦
          P_aux ⟨1 + k.val, by dsimp [tsDecAuxR]; omega⟩
            (fun t ↦ appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α])
              (fun i : Fin k.val ↦ [ptPref i]) (t.cast (by dsimp; omega)))
            (j.cast (tsDecAuxLen_sc s c μ q k).symm)
        let msgs₀Of (pt : Fin (2 * μ) → F) : Fin (2 + 2 * μ) → List F :=
          appendMsgs (Fin.snoc (Fin.snoc Fin.elim0 []) [α]) (fun i ↦ [pt i])
        let vEvalOf (pt : Fin (2 * μ) → F) : F :=
          P_aux ⟨1 + 2 * μ, by dsimp [tsDecAuxR]; omega⟩
            (fun t ↦ msgs₀Of pt (t.cast (by dsimp; omega)))
            ⟨0, by rw [tsDecAuxLen_eval]; omega⟩
        let aVecOf (pt : Fin (2 * μ) → F) : Fin 1 → Fin s → F :=
          fun _ r ↦ eqVec (fun i : Fin μ ↦ pt ⟨i.val, by omega⟩) ⟨r.val, lt_of_lt_of_le r.isLt hs⟩
        let bVecOf (pt : Fin (2 * μ) → F) : Fin 1 → Fin s → F :=
          fun _ c' ↦ eqVec (fun i : Fin μ ↦ pt ⟨μ + i.val, by omega⟩)
            ⟨c'.val, lt_of_lt_of_le c'.isLt hs⟩
        let S1 : Set ((Fin (2 * μ) → F) × TsCoins F ℓ c μ 1 1 q q) :=
          {z | vEvalOf z.1 = mleEval (pad2D hs w) z.1 ∧
            sumcheckVerify 2 (2 * μ) claim H_dec z.1
              (mleEval (pad2D hs (decWeightVec Id α)) z.1 * mleEval (pad2D hs w) z.1) = true}
        let S2 : Set ((Fin (2 * μ) → F) × TsCoins F ℓ c μ 1 1 q q) :=
          {z | vEvalOf z.1 ≠ mleEval (pad2D hs w) z.1 ∧
            (tsBatchIOPTree (cur0 := 2 + 2 * μ) hc1 hs hℓ_card
              (by dsimp [tsDecTotR, tsDecAuxR]; omega)
              E₀ fc (tsDecMatRound μ) (fun _ ↦ 0) (tsDecMatCausal μ) (tsDecMatFit s ℓ c μ q)
              (tsDecProofLen_ts_fit s ℓ c μ q) (fun _ ↦ 0) (aVecOf z.1) (bVecOf z.1)
              (fun _ ↦ vEvalOf z.1) z.2 id).eval (fun _ ↦ PUnit.unit) P (msgs₀Of z.1) = true}
        have hsub : {z : (Fin (2 * μ) → F) × TsCoins F ℓ c μ 1 1 q q |
            (tsDecTree hc1 hs hℓ_card E₀ fc I (α, z.1, z.2)).eval (fun _ ↦ PUnit.unit) P
              Fin.elim0 ≠ some (restrictPositions w I) ∧
            (tsDecTree hc1 hs hℓ_card E₀ fc I (α, z.1, z.2)).eval (fun _ ↦ PUnit.unit) P
              Fin.elim0 ≠ none} ⊆ S1 ∪ S2 := by
          rintro ⟨pt, tsC⟩ hmem
          simp only [Set.mem_ofPred_eq] at hmem
          dsimp only [P] at hmem
          rw [tsDecTree_eval] at hmem
          have hboth : sumcheckVerify 2 (2 * μ) claim H_dec pt
                (mleEval (pad2D hs (decWeightVec Id α)) pt * vEvalOf pt) = true ∧
              (tsBatchIOPTree (cur0 := 2 + 2 * μ) hc1 hs hℓ_card
                (by dsimp [tsDecTotR, tsDecAuxR]; omega)
                E₀ fc (tsDecMatRound μ) (fun _ ↦ 0) (tsDecMatCausal μ) (tsDecMatFit s ℓ c μ q)
                (tsDecProofLen_ts_fit s ℓ c μ q) (fun _ ↦ 0) (aVecOf pt) (bVecOf pt)
                (fun _ ↦ vEvalOf pt) tsC id).eval (fun _ ↦ PUnit.unit) P (msgs₀Of pt) = true := by
            by_contra hnot
            have hf : (sumcheckVerify 2 (2 * μ) claim H_dec pt
                (mleEval (pad2D hs (decWeightVec Id α)) pt * vEvalOf pt) &&
              (tsBatchIOPTree (cur0 := 2 + 2 * μ) hc1 hs hℓ_card
                (by dsimp [tsDecTotR, tsDecAuxR]; omega)
                E₀ fc (tsDecMatRound μ) (fun _ ↦ 0) (tsDecMatCausal μ) (tsDecMatFit s ℓ c μ q)
                (tsDecProofLen_ts_fit s ℓ c μ q) (fun _ ↦ 0) (aVecOf pt) (bVecOf pt)
                (fun _ ↦ vEvalOf pt) tsC id).eval (fun _ ↦ PUnit.unit) P (msgs₀Of pt)) = false := by
              cases h1 : sumcheckVerify 2 (2 * μ) claim H_dec pt
                (mleEval (pad2D hs (decWeightVec Id α)) pt * vEvalOf pt) <;>
              cases h2' : (tsBatchIOPTree (cur0 := 2 + 2 * μ) hc1 hs hℓ_card
                (by dsimp [tsDecTotR, tsDecAuxR]; omega) E₀ fc (tsDecMatRound μ)
                (fun _ ↦ 0) (tsDecMatCausal μ) (tsDecMatFit s ℓ c μ q)
                (tsDecProofLen_ts_fit s ℓ c μ q) (fun _ ↦ 0) (aVecOf pt) (bVecOf pt)
                (fun _ ↦ vEvalOf pt) tsC id).eval (fun _ ↦ PUnit.unit) P (msgs₀Of pt) <;>
                simp_all
            dsimp only [P] at hf
            exact hmem.2 (by dsimp only; rw [hf]; simp)
          by_cases hv : vEvalOf pt = mleEval (pad2D hs w) pt
          · exact Or.inl ⟨hv, by dsimp only; rw [← hv]; exact hboth.1⟩
          · exact Or.inr ⟨hv, hboth.2⟩
        have hS1 : (PMF.uniformOfFintype _).toOuterMeasure S1 ≤
            (((4 * μ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
          have hclaim_ne : claim ≠ ∑ i : Fin (2 ^ (2 * μ)),
              decGate (fun a ↦ ![pad2D hs (decWeightVec Id α), pad2D hs w] a i) := by
            intro hEq; apply hα_ne
            have hsum' : (∑ i : Fin (2 ^ (2 * μ)),
                decGate (fun a ↦ ![pad2D hs (decWeightVec Id α), pad2D hs w] a i)) =
                ∑ p : Fin Id.length, α ^ p.val * w (Id[p.val]) := sum_pad2D_decWeight hs Id α w
            rw [hsum'] at hEq
            have hsub0 : (∑ p : Fin Id.length, α ^ p.val * diffV p) =
                claim - ∑ p : Fin Id.length, α ^ p.val * w (Id[p.val]) := by
              dsimp only [diffV, claim]; simp_rw [mul_sub, Finset.sum_sub_distrib]
            rw [hsub0, hEq, sub_self]
          have hsc := sumcheck_soundness decGate decGatePoly decGatePoly_deg decGatePoly_eval
            ![pad2D hs (decWeightVec Id α), pad2D hs w] claim hclaim_ne H_dec
          refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le
            (Equiv.refl ((Fin (2 * μ) → F) × TsCoins F ℓ c μ 1 1 q q))
            (fun pt : Fin (2 * μ) → F ↦ sumcheckVerify 2 (2 * μ) claim H_dec pt
              (mleEval (pad2D hs (decWeightVec Id α)) pt * mleEval (pad2D hs w) pt) ≠ true)
            (fun z ↦ z ∈ S1) (p_top := ((4 * μ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
            (p_bot := 0) ?_ ?_).trans (by rw [add_zero])
          · simp only [not_not]
            refine (MeasureTheory.measure_mono ?_).trans (hsc.trans_eq (by
              congr 1; exact_mod_cast (by ring : 2 * (2 * μ) = 4 * μ)))
            intro pt hpt; simpa [decGate] using hpt
          · intro pt hpt
            have hemp : {tsC | (pt, tsC) ∈ S1} = ∅ := by ext tsC; simp [S1, hpt]
            simp [hemp]
        have hS2 : (PMF.uniformOfFintype _).toOuterMeasure S2 ≤ ε_ts := by
          refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le
            (Equiv.refl ((Fin (2 * μ) → F) × TsCoins F ℓ c μ 1 1 q q))
            (fun _ : Fin (2 * μ) → F ↦ True) (fun z ↦ z ∈ S2) (p_top := 0) (p_bot := ε_ts)
            (by simp) fun pt _ ↦ ?_).trans (by rw [zero_add])
          by_cases hv : vEvalOf pt = mleEval (pad2D hs w) pt
          · have hemp : {tsC | (pt, tsC) ∈ S2} = ∅ := by ext tsC; simp [S2, hv]
            simp [hemp]
          · refine (MeasureTheory.measure_mono
              (s := {tsC | (pt, tsC) ∈ S2})
              (t := {tsC | (tsBatchIOPTree (cur0 := 2 + 2 * μ) hc1 hs hℓ_card
                (by dsimp [tsDecTotR, tsDecAuxR]; omega) E₀ fc (tsDecMatRound μ) (fun _ ↦ 0)
                (tsDecMatCausal μ) (tsDecMatFit s ℓ c μ q) (tsDecProofLen_ts_fit s ℓ c μ q)
                (fun _ ↦ 0) (aVecOf pt) (bVecOf pt) (fun _ ↦ vEvalOf pt) tsC id).eval
                (fun _ ↦ PUnit.unit) P (msgs₀Of pt) = true})
              (fun _ hts ↦ hts.2)).trans ?_
            refine tsBatchIOPTree_soundness h2 hs1 hℓ1 hc8 hs hℓ_card
              (by dsimp [tsDecTotR, tsDecAuxR]; omega) E₀ hδ₀ hδ₀_dist hδ_pos hδ_lt
              (by norm_num : (0 : ℝ) ≤ 1 / 200) hq_miss hq_miss fc hfc_good (tsDecMatRound μ)
              (fun _ ↦ 0) (tsDecMatCausal μ) (tsDecMatFit s ℓ c μ q)
              (tsDecProofLen_ts_fit s ℓ c μ q) (fun _ ↦ 0) (aVecOf pt) (bVecOf pt)
              (fun _ ↦ vEvalOf pt) P (msgs₀Of pt) ?_
            right
            refine ⟨fun _ ↦ w, fun m ↦ ?_, ⟨0, by omega⟩, ?_⟩
            · have heq : tsExtractMs P (msgs₀Of pt) (tsDecMatRound μ) (fun _ ↦ 0)
                  (tsDecMatCausal μ) (tsDecMatFit s ℓ c μ q) m = π := by
                funext idx; simp only [tsExtractMs_apply, tsDecMatRound, P]
                change withOracleString π P_aux 0 _ _ = _
                rw [withOracleString_zero]
                exact congrArg π (Fin.ext (zero_add idx.val))
              rw [heq]; exact hdist
            · rw [← mleEval_pad2D_eq_tsBilinearEval hs w pt]; exact Ne.symm hv
        exact (MeasureTheory.measure_mono hsub).trans
          ((MeasureTheory.measure_union_le S1 S2).trans (add_le_add hS1 hS2))
    refine hstep1.trans_eq ?_
    dsimp only [ε_ts]
    rw [← add_assoc, ← add_assoc, ← add_assoc, ← ENNReal.add_div, ← ENNReal.add_div,
      ← Nat.cast_add, ← Nat.cast_add, add_assoc]

private lemma tsDecTree_queries {F : Type u} [Field F] [DecidableEq F] [Fintype F]
    {s ℓ c μ q cParam : ℕ}
    (hc1 : 1 ≤ c) (hc_eq : c = 8 * (μ + 1)) (hs : s ≤ 2 ^ μ) (hℓ_card : ℓ ≤ Fintype.card F)
    (hμ_log : μ ≤ Nat.log 2 (s * s) + 1)
    (hcP : q * q + 130 * tsNumVecs 1 1 q + 400 + 2 * q ≤ cParam)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (I : List (Fin (s * s))) (dc : TsDecCoins F ℓ c μ q)
    (π : Fin (ℓ * ℓ) → F)
    (P_aux : (j : Fin (tsDecAuxR μ)) → (Fin (j.val + 1) → List F) →
      Fin (tsDecAuxLen s c μ q j) → F) :
    (tsDecTree hc1 hs hℓ_card E₀ fc I dc).batchesMade (fun _ ↦ PUnit.unit)
        (withOracleString π P_aux) Fin.elim0 ≤ cParam * (Nat.log 2 (s * s) + 1) ∧
    (tsDecTree hc1 hs hℓ_card E₀ fc I dc).proofQueriesMade (fun _ ↦ PUnit.unit)
        (withOracleString π P_aux) Fin.elim0 ≤ I.length + cParam * (Nat.log 2 (s * s) + 1) ∧
    (tsDecTree hc1 hs hℓ_card E₀ fc I dc).verMsgCostMade List.length (fun _ ↦ PUnit.unit)
        (withOracleString π P_aux) Fin.elim0 ≤ I.length + cParam * (Nat.log 2 (s * s) + 1) := by
  rcases dc with ⟨α, pt, tsC⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [tsDecTree, IOPTree.batchesMade_sendMsg, batchesMade_sendScalars,
      IOPTree.batchesMade_queryProofBatch, tsBatchIOPTree_batchesMade]
    nlinarith
  · simp only [tsDecTree, IOPTree.proofQueriesMade_sendMsg, proofQueriesMade_sendScalars,
      IOPTree.proofQueriesMade_queryProofBatch]
    refine (Nat.add_le_add_left (tsBatchIOPTree_proofQueriesMade (cur0 := 2 + 2 * μ) hc1 hs hℓ_card
      (by dsimp [tsDecTotR, tsDecAuxR]; omega) E₀ fc (tsDecMatRound μ) (fun _ ↦ 0)
      (tsDecMatCausal μ) (tsDecMatFit s ℓ c μ q) (tsDecProofLen_ts_fit s ℓ c μ q) (fun _ ↦ 0)
      _ _ _ tsC _ (withOracleString π P_aux) _) _).trans ?_
    have h1 : I.dedup.length ≤ I.length := I.dedup_sublist.length_le
    have h2' : ((List.finRange (2 * μ)).flatMap fun k ↦ (List.finRange 3).map fun j ↦
        (⟨⟨2 + k.val, by dsimp [tsDecTotR, tsDecAuxR]; omega⟩,
          j.cast (tsDecProofLen_rH s ℓ c μ q k).symm⟩ :
          Σ j : Fin (tsDecTotR μ), Fin (tsDecProofLen s ℓ c μ q j))).length ≤ 6 * μ :=
      (length_flatMap_le _ _ 3 fun _ _ ↦ by simp).trans (by simp; ring_nf; omega)
    have hif_c : (if 0 < μ then 128 else c) ≤ 128 := by
      split_ifs with hμ
      · exact le_rfl
      · omega
    have hmul_c := Nat.mul_le_mul_right (tsNumVecs 1 1 q) hif_c
    simp only [tsDecAddrs, List.length_append, List.length_map, List.length_singleton]
    nlinarith
  · simp only [tsDecTree, IOPTree.verMsgCostMade_sendMsg, verMsgCostMade_sendScalars,
      IOPTree.verMsgCostMade_queryProofBatch, tsBatchIOPTree_verMsgCostMade,
      List.length_nil, List.length_singleton, zero_add]
    nlinarith

/-- **Unconditional TensorSwitch linear-time interactive local decoder for tensor-square codes**
(Bünz–Chen–Corrigan-Gibbs–Boneh, CRYPTO 2026; Lund–Fortnow–Karloff–Nisan, J. ACM 1992): proved
completely under standard Lean axioms (`0` literature axioms) from `tsBatchIOPTree_soundness`,
`sumcheck_soundness`, `exists_good_foldableCode`, and `exists_sample_count_miss_prob_le`. -/
theorem tensorswitch_interactive_local_decoder
    {cLen cBaseSize : ℕ} {δ₀ : ℝ}
    (hcLen : 2 ≤ cLen) (hδ₀ : 0 < δ₀) (_hδ₀_lt : δ₀ < 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀ ^ 2 / 4) :
    ∃ (cField dField cParam dPre : ℕ),
      1 ≤ cField ∧ 1 ≤ dField ∧ 2 ≤ cParam ∧
      ∀ (s : ℕ), 1 ≤ s →
        ∀ (F : Type u) [Field F] [DecidableEq F] [Fintype F],
          (2 : F) ≠ 0 →
          cField * (s * s + 2) ^ dField ≤ Fintype.card F →
          ∀ (E₀ : LinearEncodableCode F s (cLen * s)),
            E₀.circuit.size ≤ cBaseSize * s →
            δ₀ ≤ encodingRelDist E₀.encode →
            ∃ D : AlgInteractiveLocalDecoder F (E₀.tensor E₀).encode,
              D.PerfectCompleteness ∧
              D.HasDecodingErrorAt δ (fun _ ↦ (1 : ℝ) / 12) ∧
              D.auxRounds ≤ cParam * (Nat.log 2 (s * s) + 1) ∧
              (∑ j : Fin D.auxRounds, D.auxLen j) ≤ cParam * (s * s) ∧
              (D.preProg.run #[] #[] #[]).2 ≤
                cParam * s * (Nat.log 2 (s * s) + 1) ^ dPre ∧
              ∀ I : List (Fin (s * s)),
                D.proverBound I.length ≤ cParam * (s * s + I.length) ∧
                D.onlineBound I.length ≤
                  cParam * (I.length + 1) * (Nat.log 2 (s * s) + 1) ∧
                ∀ t ∈ (D.decoder I).support,
                  ∀ (π : Fin ((cLen * s) * (cLen * s)) → F)
                    (P_aux : (j : Fin D.auxRounds) →
                      (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F),
                    t.batchesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                      Fin.elim0 ≤ cParam * (Nat.log 2 (s * s) + 1) ∧
                    t.proofQueriesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                      Fin.elim0 ≤ I.length + cParam * (Nat.log 2 (s * s) + 1) ∧
                    t.verMsgCostMade List.length (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                      Fin.elim0 ≤ I.length + cParam * (Nat.log 2 (s * s) + 1) := by
  obtain ⟨q, hq1, hq_miss⟩ := exists_sample_count_miss_prob_le (p := δ / 4) (B := (1 : ℝ) / 200)
    (by linarith) (by norm_num)
  let L_eq := tsNumEqs 1 1 q q
  let R_vec := tsNumVecs 1 1 q
  let cField : ℕ := max 600 (max cLen (20 * (100 + 2 * cLen + L_eq)))
  let cLenBound : ℕ := 1 + 32 * (R_vec + 1) + 12 + R_vec + 1
  let cParam : ℕ := max (2 * cLenBound + 1) (max 12 (q * q + 130 * R_vec + 400 + 2 * q))
  refine ⟨cField, 2, cParam, 0, by dsimp [cField]; omega, by omega, by dsimp [cParam]; omega, ?_⟩
  intro s hs1 F _ _ _ h2 hcard E₀ _ hδ₀_dist
  classical
  let ℓ : ℕ := cLen * s
  have hℓ1 : 1 ≤ ℓ := Nat.mul_pos (by omega) hs1
  have : NeZero ℓ := ⟨by omega⟩
  let μ : ℕ := Nat.clog 2 s
  have hs : s ≤ 2 ^ μ := Nat.le_pow_clog (by omega : 1 < 2) s
  let c : ℕ := 8 * (μ + 1)
  have hc8 : 8 ≤ c := by dsimp [c]; omega
  have hc1 : 1 ≤ c := by omega
  have : NeZero c := ⟨by omega⟩
  have hμ_log : μ ≤ Nat.log 2 (s * s) + 1 := clog_le_log_sq_add_one hs1
  have hpow_le : 2 ^ μ ≤ 2 * s := pow_clog_le_two_mul hs1
  have hμ1_le : μ + 1 ≤ 2 * s := clog_add_one_le_two_mul hs1
  have hc2μ_le : c * 2 ^ μ ≤ 32 * (s * s) := by
    calc c * 2 ^ μ = 8 * (μ + 1) * 2 ^ μ := rfl
      _ ≤ 8 * (2 * s) * (2 * s) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hμ1_le) hpow_le
      _ = 32 * (s * s) := by ring
  have hcard_fc : 600 * (μ + 1) ^ 2 ≤ Fintype.card F := by
    have hμ_sq : (μ + 1) ^ 2 ≤ (s * s + 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
    exact (Nat.mul_le_mul (le_max_left _ _) hμ_sq).trans hcard
  have hℓ_card : ℓ ≤ Fintype.card F := by
    have hc_le : cLen ≤ cField := le_trans (le_max_left _ _) (le_max_right _ _)
    exact (Nat.mul_le_mul hc_le (by nlinarith : s ≤ (s * s + 2) ^ 2)).trans hcard
  obtain ⟨fc, hfc_good⟩ := exists_good_foldableCode h2 μ hcard_fc
  have hsum_auxLen : (∑ j : Fin (tsDecAuxR μ), tsDecAuxLen s c μ q j) ≤ cLenBound * (s * s) :=
    tsDecAuxLen_sum_le hs1 hμ1_le hc2μ_le
  let L_tot : ℕ := ∑ j : Fin (tsDecAuxR μ), tsDecAuxLen s c μ q j
  let D : AlgInteractiveLocalDecoder F (E₀.tensor E₀).encode :=
    { auxRounds := tsDecAuxR μ
      auxLen := tsDecAuxLen s c μ q
      decoder := fun I ↦ (PMF.uniformOfFintype (TsDecCoins F ℓ c μ q)).map
        (tsDecTree hc1 hs hℓ_card E₀ fc I)
      honestProver := tsDecHonestP q hℓ1 hs E₀ fc
      preProg := .skip
      onlineProg := fun I ↦ emitDecodedOptionProg I.length
      proverProg := fun _ ↦ emitRo1Prog L_tot
      onlineBound := fun n ↦ 2 * n + 6
      online_coupled := fun I π P_aux t ht ↦ by
        obtain ⟨dc, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
        have hlen : ∀ vals,
            (tsDecTree hc1 hs hℓ_card E₀ fc I dc).eval (fun _ ↦ PUnit.unit)
              (withOracleString π P_aux) Fin.elim0 = some vals → vals.length = I.length := by
          intro vals hval
          rw [tsDecTree_eval] at hval
          generalize (_ && _) = b at hval
          cases b
          · simp at hval
          · simp only [↓reduceIte, Option.some.injEq] at hval
            rw [← hval, List.length_map]
        obtain ⟨ro1, hout, hsteps⟩ := exists_ro1_emitDecodedOptionProg I.length
          (AlgProg.skip.run #[] #[] #[]).1.outVals
          ((tsDecTree hc1 hs hℓ_card E₀ fc I dc).eval (fun _ ↦ PUnit.unit)
            (withOracleString π P_aux) Fin.elim0) hlen
        exact ⟨ro1, #[], hout, hsteps⟩
      proverBound := fun _ ↦ 2 * L_tot + 1
      prover_coupled := fun w I msgs ↦ by
        let vecs : (j : Fin (tsDecAuxR μ)) → Fin (tsDecAuxLen s c μ q j) → F := fun j pos ↦
          tsDecHonestP q hℓ1 hs E₀ fc w I j
            (fun t ↦ if ht : t.val < tsDecAuxR μ then msgs ⟨t.val, ht⟩ else []) pos
        let arr : Array F := flattenVectors (tsDecAuxLen s c μ q) vecs
        have hsz : arr.size = L_tot := size_flattenVectors (tsDecAuxLen s c μ q) vecs
        obtain ⟨hout, hsteps⟩ := run_emitRo1Prog L_tot (Array.ofFn w) arr #[]
        have hout_eq : Array.ofFn (fun i : Fin L_tot ↦ (arr[i.val]?).getD 0) = arr := by
          rw [← Array.toList_inj]
          refine List.ext_getElem (by simp [hsz]) fun idx h1 h2 ↦ ?_
          have hi : idx < arr.size := by simpa using h2
          simp [hi]
        refine ⟨arr, #[], ?_, ?_, ?_⟩
        · rw [hout, hout_eq, hsz]
        · intro j pos; rw [hout, hout_eq]
          exact mem_flattenVectors (tsDecAuxLen s c μ q) vecs j pos
        · rw [hsteps] }
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Perfect completeness
    intro w I
    rw [AlgInteractiveLocalDecoder.runDist_eq]; dsimp only [D]
    simp only [PMF.map_comp, Function.comp_def]
    have hmap : ((PMF.uniformOfFintype (TsDecCoins F ℓ c μ q)).map fun dc ↦
        (tsDecTree hc1 hs hℓ_card E₀ fc I dc).eval (fun _ ↦ PUnit.unit)
          (withOracleString ((E₀.tensor E₀).encode w) (tsDecHonestP q hℓ1 hs E₀ fc w I))
          Fin.elim0) = PMF.pure (some (restrictPositions w I)) := by
      simp_rw [tsDecTree_complete h2 hc1 hs hℓ1 hℓ_card E₀ fc w I]; exact PMF.map_const _ _
    rw [hmap, PMF.pure_apply_self]
  · -- 2. Decoding error ≤ 1 / 12
    intro I w π P_aux hdist
    rw [AlgInteractiveLocalDecoder.runDist_eq]; dsimp only [D]
    rw [PMF.map_comp, PMF.toOuterMeasure_map_apply]
    refine (tsDecTree_sound h2 hs1 hℓ1 hc8 hc1 hs hℓ_card E₀ hδ₀ hδ₀_dist hδ_pos hδ_lt
      (fun S hS ↦ hq_miss S hS) fc hfc_good I w π P_aux hdist).trans ?_
    have hnum : s * s + 4 * μ + (μ * (ℓ + 1) + L_eq + 4 * μ + 2 * (c * 2 ^ μ) + 2) ≤
        (100 + 2 * cLen + L_eq) * (s * s + 2) := by
      have hss1 : 1 ≤ s * s := Nat.mul_pos hs1 hs1
      have hμs : μ ≤ 2 * s := by omega
      have hμl : μ * (ℓ + 1) ≤ (2 * cLen + 2) * (s * s + 2) := by
        dsimp only [ℓ]
        have h1 : μ * (cLen * s + 1) ≤ (2 * s) * (cLen * s + 1) := Nat.mul_le_mul_right _ hμs
        nlinarith
      have h2c : 2 * (c * 2 ^ μ) ≤ 64 * (s * s) := by omega
      nlinarith
    have hcard_big : 20 * (s * s + 4 * μ + (μ * (ℓ + 1) + L_eq + 4 * μ + 2 * (c * 2 ^ μ) + 2)) ≤
        Fintype.card F := by
      have hc20 : 20 * (100 + 2 * cLen + L_eq) ≤ cField :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hsq : s * s + 2 ≤ (s * s + 2) ^ 2 := Nat.le_self_pow (by omega) _
      calc 20 * (s * s + 4 * μ + (μ * (ℓ + 1) + L_eq + 4 * μ + 2 * (c * 2 ^ μ) + 2))
          ≤ 20 * ((100 + 2 * cLen + L_eq) * (s * s + 2)) := Nat.mul_le_mul_left 20 hnum
        _ = (20 * (100 + 2 * cLen + L_eq)) * (s * s + 2) := by ring
        _ ≤ cField * (s * s + 2) ^ 2 := Nat.mul_le_mul hc20 hsq
        _ ≤ Fintype.card F := hcard
    have hdiv_le : (((s * s + 4 * μ + (μ * (ℓ + 1) + L_eq + 4 * μ + 2 * (c * 2 ^ μ) + 2) : ℕ) :
        ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ≤ ENNReal.ofReal ((1 : ℝ) / 20) := by
      have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hFpos]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_div_iff₀ hFpos (by norm_num : (0 : ℝ) < 20), one_mul]
      have hreal : (20 : ℝ) * ((s * s + 4 * μ +
          (μ * (ℓ + 1) + L_eq + 4 * μ + 2 * (c * 2 ^ μ) + 2) : ℕ) : ℝ) ≤
          (Fintype.card F : ℝ) := by exact_mod_cast hcard_big
      linarith
    refine (add_le_add hdiv_le le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · -- 3. auxRounds ≤ cParam * (Nat.log 2 (s * s) + 1)
    dsimp only [D, tsDecAuxR]; rw [tsExtraRounds_eq]
    have hcP : 12 ≤ cParam := le_trans (le_max_left _ _) (le_max_right _ _)
    nlinarith
  · -- 4. ∑ auxLen ≤ cParam * (s * s)
    have hcP : cLenBound ≤ cParam :=
      le_trans (by omega : cLenBound ≤ 2 * cLenBound + 1) (le_max_left _ _)
    exact hsum_auxLen.trans (Nat.mul_le_mul_right _ hcP)
  · -- 5. preProg steps = 0
    simp [D]
  · -- 6. Per-I bounds
    intro I
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [D, L_tot]
      have hss1 : 1 ≤ s * s := Nat.mul_pos hs1 hs1
      have hcP : 2 * cLenBound + 1 ≤ cParam := le_max_left _ _
      nlinarith
    · dsimp only [D]
      have hcP : 6 ≤ cParam :=
        le_trans (by omega : 6 ≤ 12) (le_trans (le_max_left _ _) (le_max_right _ _))
      have hlog1 : 1 ≤ Nat.log 2 (s * s) + 1 := by omega
      have h1 : 6 * (I.length + 1) ≤ cParam * (I.length + 1) := Nat.mul_le_mul_right _ hcP
      have h2 : cParam * (I.length + 1) ≤ cParam * (I.length + 1) * (Nat.log 2 (s * s) + 1) :=
        Nat.le_mul_of_pos_right _ hlog1
      omega
    · intro t ht π P_aux
      obtain ⟨dc, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      exact tsDecTree_queries hc1 rfl hs hℓ_card hμ_log
        (le_trans (le_max_right _ _) (le_max_right _ _)) E₀ fc I dc π P_aux

/-- **Padded square-tensor interactive local decoder for arbitrary `k ≥ 1`**: combines Spielman
base codes (`spielman_linear_encodable_code`) with TensorSwitch
(`tensorswitch_interactive_local_decoder`) and zero-padded pullback (`pullbackPad`). -/
theorem exists_padded_tensorswitch_decoder :
    ∃ (cLen cBaseSize cTensorSize : ℕ) (δ₀ δTensor : ℝ),
      2 ≤ cLen ∧ 0 < δ₀ ∧ δ₀ < 1 ∧ δTensor = δ₀ ^ 2 ∧ 0 < δTensor ∧ δTensor < 1 ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δTensor / 4 →
        ∃ (cField dField cBound dPre : ℕ),
          1 ≤ cField ∧ 1 ≤ dField ∧ 2 ≤ cBound ∧
          ∀ (k : ℕ), 1 ≤ k →
            let s := squareSide k
            ∀ (F : Type u) [Field F] [DecidableEq F] [Fintype F],
              (2 : F) ≠ 0 →
              cField * (4 * k + 2) ^ dField ≤ Fintype.card F →
              ∃ (E₀ : LinearEncodableCode F s (cLen * s)),
                let E := (E₀.tensor E₀).padRestrict (le_squareSide_mul_self k)
                E₀.circuit.size ≤ cBaseSize * s ∧
                δ₀ ≤ encodingRelDist E₀.encode ∧
                (cLen * s) * (cLen * s) ≤ 4 * cLen ^ 2 * k ∧
                E.circuit.size ≤ cTensorSize * k ∧
                δTensor ≤ encodingRelDist E.encode ∧
                ∃ D : AlgInteractiveLocalDecoder F E.encode,
                  D.PerfectCompleteness ∧
                  D.HasDecodingErrorAt δ (fun _ ↦ (1 : ℝ) / 12) ∧
                  D.auxRounds ≤ cBound * (Nat.log 2 k + 1) ∧
                  (∑ j : Fin D.auxRounds, D.auxLen j) ≤ cBound * k ∧
                  (D.preProg.run #[] #[] #[]).2 ≤
                    cBound * s * (Nat.log 2 k + 1) ^ dPre ∧
                  ∀ I : List (Fin k),
                    D.proverBound I.length ≤ cBound * (k + I.length) ∧
                    D.onlineBound I.length ≤
                      cBound * (I.length + 1) * (Nat.log 2 k + 1) ∧
                    ∀ t ∈ (D.decoder I).support,
                      ∀ (π : Fin ((cLen * s) * (cLen * s)) → F)
                        (P_aux : (j : Fin D.auxRounds) →
                          (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F),
                        t.batchesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                          Fin.elim0 ≤ cBound * (Nat.log 2 k + 1) ∧
                        t.proofQueriesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                          Fin.elim0 ≤ I.length + cBound * (Nat.log 2 k + 1) ∧
                        t.verMsgCostMade List.length (fun _ ↦ PUnit.unit)
                          (withOracleString π P_aux) Fin.elim0 ≤
                          I.length + cBound * (Nat.log 2 k + 1) := by
  obtain ⟨cLen, cSize, δ₀, hcLen, hδ₀_pos, hδ₀_lt, hcode⟩ := spielman_linear_encodable_code.{u}
  refine ⟨cLen, cSize, 4 * cSize * (1 + cLen) + 1, δ₀, δ₀ ^ 2,
    hcLen, hδ₀_pos, hδ₀_lt, rfl, pow_pos hδ₀_pos 2,
    pow_lt_one₀ hδ₀_pos.le hδ₀_lt (by omega), ?_⟩
  intro δ hδ_pos hδ_lt
  obtain ⟨cField, dField, cParam, dPre, hcF, hdF, hcP, hTS⟩ :=
    tensorswitch_interactive_local_decoder.{u} (cBaseSize := cSize) hcLen hδ₀_pos hδ₀_lt
      hδ_pos hδ_lt
  let cBound : ℕ := 4 * cParam * 3 ^ dPre
  have h3pos : 1 ≤ 3 ^ dPre := Nat.one_le_pow _ _ (by omega)
  have hcB2 : 2 ≤ cBound :=
    le_trans (by omega : 2 ≤ 4 * cParam) (Nat.le_mul_of_pos_right _ h3pos)
  refine ⟨cField, dField, cBound, dPre, hcF, hdF, hcB2, ?_⟩
  intro k hk s F _ _ _ hchar hcard
  have hs1 : 1 ≤ s := one_le_squareSide k
  have hss4 : s * s ≤ 4 * k := squareSide_mul_self_le_four_mul hk
  have hlog : Nat.log 2 (s * s) + 1 ≤ 3 * (Nat.log 2 k + 1) := by
    have h1 : Nat.log 2 (s * s) ≤ Nat.log 2 (4 * k) := Nat.log_mono_right hss4
    have h2 : Nat.log 2 (4 * k) = Nat.log 2 k + 2 := by
      have hk_ne : k ≠ 0 := by omega
      have hmul : ∀ m ≠ 0, Nat.log 2 (m * 2) = Nat.log 2 m + 1 := fun m hm ↦
        Nat.log_mul_base (by omega) hm
      calc Nat.log 2 (4 * k) = Nat.log 2 ((k * 2) * 2) := by ring_nf
        _ = Nat.log 2 (k * 2) + 1 := hmul (k * 2) (by omega)
        _ = Nat.log 2 k + 2 := by rw [hmul k hk_ne]
    omega
  have hcard' : cField * (s * s + 2) ^ dField ≤ Fintype.card F := le_trans (by gcongr) hcard
  obtain ⟨E₀, hE₀_size, hE₀_dist⟩ := hcode F s hs1
  obtain ⟨D₀, hD₀_comp, hD₀_err, hD₀_R, hD₀_L, hD₀_pre, hD₀_I⟩ :=
    hTS s hs1 F hchar hcard' E₀ hE₀_size hE₀_dist
  refine ⟨E₀, hE₀_size, hE₀_dist, ?_, ?_, ?_, ?_⟩
  · calc (cLen * s) * (cLen * s) = cLen ^ 2 * (s * s) := by ring
      _ ≤ cLen ^ 2 * (4 * k) := Nat.mul_le_mul_left _ hss4
      _ = 4 * cLen ^ 2 * k := by ring
  · have hpad := LinearEncodableCode.size_padRestrict_le (le_squareSide_mul_self k) (E₀.tensor E₀)
    have hten := LinearEncodableCode.size_tensor_le E₀ E₀
    have hten2 : (E₀.tensor E₀).circuit.size ≤ cSize * (1 + cLen) * (s * s) := by
      calc (E₀.tensor E₀).circuit.size
          ≤ s * E₀.circuit.size + (cLen * s) * E₀.circuit.size := hten
        _ ≤ s * (cSize * s) + (cLen * s) * (cSize * s) := by gcongr
        _ = cSize * (1 + cLen) * (s * s) := by ring
    calc ((E₀.tensor E₀).padRestrict (le_squareSide_mul_self k)).circuit.size
        ≤ (E₀.tensor E₀).circuit.size + 1 := hpad
      _ ≤ cSize * (1 + cLen) * (s * s) + 1 := Nat.add_le_add_right hten2 1
      _ ≤ cSize * (1 + cLen) * (4 * k) + 1 := by gcongr
      _ = 4 * cSize * (1 + cLen) * k + 1 := by ring
      _ ≤ 4 * cSize * (1 + cLen) * k + k := Nat.add_le_add_left hk _
      _ = (4 * cSize * (1 + cLen) + 1) * k := by ring
  · have hℓ_pos : 0 < cLen * s := Nat.mul_pos (by omega) (by omega)
    have hmul := LinearEncodableCode.mul_le_encodingRelDist_tensor hℓ_pos hℓ_pos E₀ E₀
    have hpad_dist :=
      LinearEncodableCode.encodingRelDist_le_padRestrict (le_squareSide_mul_self k) (E₀.tensor E₀)
    have hsq : δ₀ ^ 2 ≤ encodingRelDist E₀.encode * encodingRelDist E₀.encode := by
      rw [sq]; exact mul_le_mul hE₀_dist hE₀_dist hδ₀_pos.le (codeMinRelDist_nonneg _)
    exact (hsq.trans hmul).trans hpad_dist
  · have henc_eq : ⇑((E₀.tensor E₀).padRestrict (le_squareSide_mul_self k)).encode =
        ⇑(E₀.tensor E₀).encode ∘
          LinearEncodableCode.zeroPadLinear F (le_squareSide_mul_self k) := by
      rw [LinearEncodableCode.padRestrict_encode, LinearMap.coe_comp]
    let D0' : AlgInteractiveLocalDecoder F
        (⇑(E₀.tensor E₀).encode ∘
          LinearEncodableCode.zeroPadLinear F (le_squareSide_mul_self k)) :=
      D₀.pullbackPad (le_squareSide_mul_self k)
    have hcB_ge4 : 4 * cParam ≤ cBound := Nat.le_mul_of_pos_right _ h3pos
    have hcB_ge3 : 3 * cParam ≤ cBound := le_trans (by omega) hcB_ge4
    have hR' : D0'.auxRounds ≤ cBound * (Nat.log 2 k + 1) := by
      calc D₀.auxRounds ≤ cParam * (Nat.log 2 (s * s) + 1) := hD₀_R
        _ ≤ cParam * (3 * (Nat.log 2 k + 1)) := Nat.mul_le_mul_left _ hlog
        _ = 3 * cParam * (Nat.log 2 k + 1) := by ring
        _ ≤ cBound * (Nat.log 2 k + 1) := Nat.mul_le_mul_right _ hcB_ge3
    have hL' : (∑ j : Fin D0'.auxRounds, D0'.auxLen j) ≤ cBound * k := by
      calc (∑ j : Fin D₀.auxRounds, D₀.auxLen j) ≤ cParam * (s * s) := hD₀_L
        _ ≤ cParam * (4 * k) := Nat.mul_le_mul_left _ hss4
        _ = 4 * cParam * k := by ring
        _ ≤ cBound * k := Nat.mul_le_mul_right _ hcB_ge4
    have hpre' : (D0'.preProg.run #[] #[] #[]).2 ≤ cBound * s * (Nat.log 2 k + 1) ^ dPre := by
      calc (D₀.preProg.run #[] #[] #[]).2
          ≤ cParam * s * (Nat.log 2 (s * s) + 1) ^ dPre := hD₀_pre
        _ ≤ cParam * s * (3 * (Nat.log 2 k + 1)) ^ dPre := by gcongr
        _ = cParam * 3 ^ dPre * s * (Nat.log 2 k + 1) ^ dPre := by rw [mul_pow]; ring
        _ ≤ cBound * s * (Nat.log 2 k + 1) ^ dPre := by
          dsimp [cBound]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (by omega : cParam ≤ 4 * cParam)))
    have hI' : ∀ I : List (Fin k),
        D0'.proverBound I.length ≤ cBound * (k + I.length) ∧
        D0'.onlineBound I.length ≤ cBound * (I.length + 1) * (Nat.log 2 k + 1) ∧
        ∀ t ∈ (D0'.decoder I).support,
          ∀ (π : Fin ((cLen * s) * (cLen * s)) → F)
            (P_aux : (j : Fin D0'.auxRounds) →
              (Fin (j.val + 1) → List F) → Fin (D0'.auxLen j) → F),
            t.batchesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
              Fin.elim0 ≤ cBound * (Nat.log 2 k + 1) ∧
            t.proofQueriesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
              Fin.elim0 ≤ I.length + cBound * (Nat.log 2 k + 1) ∧
            t.verMsgCostMade List.length (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
              Fin.elim0 ≤ I.length + cBound * (Nat.log 2 k + 1) := by
      intro I
      obtain ⟨hP, hO, hQ⟩ := hD₀_I (I.map (Fin.castLE (le_squareSide_mul_self k)))
      simp only [List.length_map] at hP hO
      refine ⟨?_, ?_, ?_⟩
      · calc D₀.proverBound I.length ≤ cParam * (s * s + I.length) := hP
          _ ≤ cParam * (4 * k + I.length) := by gcongr
          _ ≤ cParam * (4 * k + 4 * I.length) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * cParam * (k + I.length) := by ring
          _ ≤ cBound * (k + I.length) := Nat.mul_le_mul_right _ hcB_ge4
      · calc D₀.onlineBound I.length
            ≤ cParam * (I.length + 1) * (Nat.log 2 (s * s) + 1) := hO
          _ ≤ cParam * (I.length + 1) * (3 * (Nat.log 2 k + 1)) := by gcongr
          _ = 3 * cParam * (I.length + 1) * (Nat.log 2 k + 1) := by ring
          _ ≤ cBound * (I.length + 1) * (Nat.log 2 k + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcB_ge3)
      · intro t ht π P_aux
        obtain ⟨hb, hq, hm⟩ := hQ t ht π P_aux
        simp only [List.length_map] at hq hm
        refine ⟨?_, ?_, ?_⟩
        · calc t.batchesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux) Fin.elim0
              ≤ cParam * (Nat.log 2 (s * s) + 1) := hb
            _ ≤ cParam * (3 * (Nat.log 2 k + 1)) := Nat.mul_le_mul_left _ hlog
            _ = 3 * cParam * (Nat.log 2 k + 1) := by ring
            _ ≤ cBound * (Nat.log 2 k + 1) := Nat.mul_le_mul_right _ hcB_ge3
        · calc t.proofQueriesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux) Fin.elim0
              ≤ I.length + cParam * (Nat.log 2 (s * s) + 1) := hq
            _ ≤ I.length + cParam * (3 * (Nat.log 2 k + 1)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hlog) _
            _ = I.length + 3 * cParam * (Nat.log 2 k + 1) := by ring
            _ ≤ I.length + cBound * (Nat.log 2 k + 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hcB_ge3) _
        · calc t.verMsgCostMade List.length (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                Fin.elim0
              ≤ I.length + cParam * (Nat.log 2 (s * s) + 1) := hm
            _ ≤ I.length + cParam * (3 * (Nat.log 2 k + 1)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hlog) _
            _ = I.length + 3 * cParam * (Nat.log 2 k + 1) := by ring
            _ ≤ I.length + cBound * (Nat.log 2 k + 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hcB_ge3) _
    have hD_pkg : ∀ (Enc_target : (Fin k → F) → (Fin ((cLen * s) * (cLen * s)) → F)),
        Enc_target = ⇑(E₀.tensor E₀).encode ∘
          LinearEncodableCode.zeroPadLinear F (le_squareSide_mul_self k) →
        ∃ D : AlgInteractiveLocalDecoder F Enc_target,
          D.PerfectCompleteness ∧
          D.HasDecodingErrorAt δ (fun _ ↦ (1 : ℝ) / 12) ∧
          D.auxRounds ≤ cBound * (Nat.log 2 k + 1) ∧
          (∑ j : Fin D.auxRounds, D.auxLen j) ≤ cBound * k ∧
          (D.preProg.run #[] #[] #[]).2 ≤ cBound * s * (Nat.log 2 k + 1) ^ dPre ∧
          ∀ I : List (Fin k),
            D.proverBound I.length ≤ cBound * (k + I.length) ∧
            D.onlineBound I.length ≤ cBound * (I.length + 1) * (Nat.log 2 k + 1) ∧
            ∀ t ∈ (D.decoder I).support,
              ∀ (π : Fin ((cLen * s) * (cLen * s)) → F)
                (P_aux : (j : Fin D.auxRounds) →
                  (Fin (j.val + 1) → List F) → Fin (D.auxLen j) → F),
                t.batchesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                  Fin.elim0 ≤ cBound * (Nat.log 2 k + 1) ∧
                t.proofQueriesMade (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                  Fin.elim0 ≤ I.length + cBound * (Nat.log 2 k + 1) ∧
                t.verMsgCostMade List.length (fun _ ↦ PUnit.unit) (withOracleString π P_aux)
                  Fin.elim0 ≤ I.length + cBound * (Nat.log 2 k + 1) := by
      rintro _ rfl
      exact ⟨D0', AlgInteractiveLocalDecoder.perfectCompleteness_pullbackPad _ hD₀_comp,
        AlgInteractiveLocalDecoder.hasDecodingErrorAt_pullbackPad _ hD₀_err,
        hR', hL', hpre', hI'⟩
    exact hD_pkg (⇑((E₀.tensor E₀).padRestrict (le_squareSide_mul_self k)).encode) henc_eq

end PaperLib.Complexity
