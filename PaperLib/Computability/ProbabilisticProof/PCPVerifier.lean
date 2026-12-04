module

public import PaperLib.Computability.ProbabilisticProof.KhotRegev
public import Mathlib.Analysis.SpecialFunctions.Log.Base

public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Non-Adaptive PCP Verifiers, Logarithmic-Randomness PCPs, and Max-$k$-CSP Reductions

This module formalizes non-adaptive Boolean probabilistically checkable proof (PCP) verifiers,
logarithmic-randomness PCP classes, unconditional $\mathrm{PCP} \subseteq \mathrm{NP}$ and
$s < 2^{-q}$ derandomization theorems, amortized query complexity, and the exact gap-preserving
reduction from $q$-query logarithmic-randomness PCPs to `MaxKCSP q`:

1. **Binary coin conversion and $O(\log n)$-coin enumeration in polynomial time**:
   - `two_pow_le_of_le_mul_log`, `computableInPolyTime_two_pow_of_log_bound`,
     `computableInPolyTime_div_two_pow`, `natToCoinBits`, `computableInPolyTime_natToCoinBits`, and
     `coinVecEquivFinPow`.
2. **Non-adaptive $q$-query Boolean PCP verifiers (`Computability.PCPVerifier`)**:
   - `evalOnCoins`, `acceptProb`, `maxAcceptProb`, `InPCP`, `InLogPCP`, and
     `amortizedQueryComplexity`.
   - `InLogPCP.of_manyOneReducible`, `inNP_of_inLogPCP`, `inNP_iff_inLogPCP_of_threeSAT`, and
     `inP_of_inLogPCP_complete_soundness_lt_two_zpow`.
3. **Boolean `MaxKCSP k` and exact PCP-to-CSP compilation**:
   - `MaxKCSPConstraint`, `MaxKCSP`, `assignValue`, `optValue`, `encodeMaxKCSP`, `pcpToMaxKCSP`,
     `pcpToMaxKCSP_optValue`, and `isPromiseNPHard_maxKCSP_of_inLogPCP_threeSAT`.

## Main declarations

* `Computability.PCPVerifier`, `Computability.PCPVerifier.acceptProb`,
  `Computability.PCPVerifier.maxAcceptProb`, `Computability.InPCP`, `Computability.InLogPCP`,
  `Computability.amortizedQueryComplexity`.
* `Computability.InLogPCP.of_manyOneReducible`, `Computability.inNP_of_inLogPCP`,
  `Computability.inNP_iff_inLogPCP_of_threeSAT`,
  `Computability.inP_of_inLogPCP_complete_soundness_lt_two_zpow`.
* `Computability.MaxKCSPConstraint`, `Computability.MaxKCSP`, `Computability.encodeMaxKCSP`,
  `Computability.pcpToMaxKCSP`, `Computability.isPromiseNPHard_maxKCSP_of_inLogPCP_threeSAT`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Computability

/-! ### 1. Polynomial-Time Binary Coin Helpers -/

section CoinHelpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pcp_pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma pcp_psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pcp_pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma pcp_pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pcp_pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma pcp_ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pcp_peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pcp_papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pcp_of_encode_eq {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, g x = eb (f x)) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [← heq a] using M.outputsFun a }⟩

/-- Polynomial bound $2^r \le 2^C (n + 1)^C$ whenever $r \le C \log_2 n + C$. -/
theorem two_pow_le_of_le_mul_log (C n r : ℕ) (hr : r ≤ C * Nat.log 2 n + C) :
    2 ^ r ≤ 2 ^ C * (n + 1) ^ C := by
  have h1 : 2 ^ r ≤ 2 ^ (C * Nat.log 2 n + C) := Nat.pow_le_pow_right (by decide) hr
  have hlog : 2 ^ Nat.log 2 n ≤ n + 1 := by
    by_cases hn : n = 0
    · subst hn; simp
    · exact (Nat.pow_log_le_self 2 hn).trans (Nat.le_succ n)
  calc 2 ^ r
    _ ≤ 2 ^ (C * Nat.log 2 n + C) := h1
    _ = 2 ^ C * (2 ^ Nat.log 2 n) ^ C := by rw [Nat.pow_add, Nat.mul_comm C, Nat.pow_mul, mul_comm]
    _ ≤ 2 ^ C * (n + 1) ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog C)

/-- `2 ^ r x` is computable in polynomial time in unary when `r x ≤ C * Nat.log 2 |ea x| + C`. -/
theorem computableInPolyTime_two_pow_of_log_bound [Finite αΓ] {r : α → ℕ}
    (hr : ComputableInPolyTime ea unaryUnit r) (C : ℕ)
    (hbound : ∀ x, r x ≤ C * Nat.log 2 (ea x).length + C) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ 2 ^ r x) := by
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦
    encodeUnaryNat (2 * nthUnaryToken p.2 0)
  have hinv : ∀ x j, iterUnary step (fun _ ↦ encodeUnaryNat 1) x j = encodeUnaryNat (2 ^ j) := by
    intro x j
    induction j with
    | zero => simp [iterUnary_def]
    | succ j ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      have htok : nthUnaryToken (encodeUnaryNat (2 ^ j)) 0 = 2 ^ j := by
        simpa using nthUnaryToken_flatMap_encodeUnaryNat [2 ^ j] 0
      rw [htok, Nat.pow_succ']
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    have htok := ((pcp_psnd (ea := encodeProdList ea unaryUnit)).prodMk
      (pcp_pconst 0)).comp computableInPolyTime_nthUnaryToken
    exact (pcp_pmul (pcp_pconst 2) htok).comp computableInPolyTime_encodeUnaryNat
  let S : Polynomial ℕ := Polynomial.C (2 ^ C) * (Polynomial.X + 1) ^ C + 1
  have hiter := hr.iterate_unary (pcp_pconst (encodeUnaryNat 1)) hstep S fun x j hj ↦ by
    rw [hinv x j, length_encodeUnaryNat]
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    have hle : 2 ^ j ≤ 2 ^ r x := Nat.pow_le_pow_right (by decide) hj
    exact Nat.add_le_add_right (hle.trans (two_pow_le_of_le_mul_log C (ea x).length (r x)
      (hbound x))) 1
  exact ((hiter.prodMk (pcp_pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun x ↦ by
    dsimp only [Function.comp_def]
    rw [hinv x (r x)]
    simpa using nthUnaryToken_flatMap_encodeUnaryNat [2 ^ r x] 0

/-- Repeated halving `z / 2 ^ i` is computable in polynomial time on `(unaryUnit, unaryUnit)`. -/
theorem computableInPolyTime_div_two_pow :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ p.1 / 2 ^ p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let init : (ℕ × ℕ) → List Bool := fun p ↦ encodeUnaryNat p.1
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    encodeUnaryNat (nthUnaryToken q.2 0 / 2)
  have hinv : ∀ p j, iterUnary step init p j = encodeUnaryNat (p.1 / 2 ^ j) := by
    intro p j
    induction j with
    | zero => simp [iterUnary_def, init]
    | succ j ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      have htok : nthUnaryToken (encodeUnaryNat (p.1 / 2 ^ j)) 0 = p.1 / 2 ^ j := by
        simpa using nthUnaryToken_flatMap_encodeUnaryNat [p.1 / 2 ^ j] 0
      rw [htok, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool) init :=
    pcp_pfst.comp computableInPolyTime_encodeUnaryNat
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    have htok := ((pcp_psnd (ea := encodeProdList enc unaryUnit)).prodMk
      (pcp_pconst 0)).comp computableInPolyTime_nthUnaryToken
    exact ((htok.prodMk (pcp_pconst 2)).comp computableInPolyTime_div_unary).comp
      computableInPolyTime_encodeUnaryNat
  have hiter := pcp_psnd.iterate_unary hinit hstep (Polynomial.X + 1) fun p j _ ↦ by
    rw [hinv p j, length_encodeUnaryNat, length_encodeProdList, length_unaryUnit, length_unaryUnit]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hle : p.1 / 2 ^ j ≤ p.1 := Nat.div_le_self _ _
    omega
  exact ((hiter.prodMk (pcp_pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun p ↦ by
    dsimp only [Function.comp_def]
    rw [hinv p p.2]
    simpa using nthUnaryToken_flatMap_encodeUnaryNat [p.1 / 2 ^ p.2] 0

/-- Binary expansion of `z` into `r` coin bits `i ↦ decide (baseMDigit 2 z i = 1)`. -/
def natToCoinBits (r z : ℕ) : List Bool :=
  (List.range r).map fun i ↦ decide (baseMDigit 2 z i = 1)

/-- Length of `natToCoinBits r z` equals `r`. -/
@[simp, grind =]
theorem length_natToCoinBits (r z : ℕ) : (natToCoinBits r z).length = r := by
  simp [natToCoinBits]

/-- `natToCoinBits` is computable in polynomial time on `(unaryUnit, unaryUnit)`. -/
theorem computableInPolyTime_natToCoinBits :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ natToCoinBits p.1 p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  have hdiv : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q ↦ q.1.2 / 2 ^ q.2) :=
    ((pcp_pfst.comp pcp_psnd).prodMk pcp_psnd).comp computableInPolyTime_div_two_pow
  have hbit : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q ↦ decide (baseMDigit 2 q.1.2 q.2 = 1)) :=
    (pcp_peq (pcp_pmod hdiv (pcp_pconst 2)) (pcp_pconst 1)).of_eq fun _ ↦ rfl
  exact pcp_pfst.build_bool_list hbit

/-- Bijection `(Fin r → Bool) ≃ Fin (2 ^ r)` compatible with `natToCoinBits`. -/
def coinVecEquivFinPow (r : ℕ) : (Fin r → Bool) ≃ Fin (2 ^ r) :=
  (Equiv.piCongrRight fun _ ↦
    { toFun := fun b ↦ if b then (1 : Fin 2) else 0
      invFun := fun x ↦ decide (x.1 = 1)
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }).trans (finTupleEquivPow (by decide) r)

/-- Little-endian step recurrence for `coinVecEquivFinPow`. -/
theorem coinVecEquivFinPow_succ_val (r : ℕ) (f : Fin (r + 1) → Bool) :
    (coinVecEquivFinPow (r + 1) f).1 =
      (if f 0 then 1 else 0) + 2 * (coinVecEquivFinPow r (fun i ↦ f i.succ)).1 := by
  simp only [coinVecEquivFinPow, Equiv.trans_apply]
  change ((if f 0 then (1 : Fin 2) else 0).1) + 2 * _ = _
  congr 1
  cases f 0 <;> rfl

private lemma finTupleEquivPow_two_symm_val (r : ℕ) (z : Fin (2 ^ r)) (p : Fin r) :
    ((finTupleEquivPow (by decide : 1 ≤ 2) r).symm z p).1 = baseMDigit 2 z.1 p.1 :=
  finTupleEquivPow_symm_val (by decide) r z p

/-- Under `coinVecEquivFinPow`, `List.ofFn` on `(coinVecEquivFinPow r).symm z` equals
`natToCoinBits r z.1`. -/
theorem ofFn_coinVecEquivFinPow_symm (r : ℕ) (z : Fin (2 ^ r)) :
    List.ofFn ((coinVecEquivFinPow r).symm z) = natToCoinBits r z.1 := by
  refine List.ext_getElem (by simp [natToCoinBits]) fun i h1 h2 ↦ ?_
  simp only [List.getElem_ofFn, natToCoinBits, List.getElem_map, List.getElem_range,
    coinVecEquivFinPow, Equiv.symm_trans_apply]
  have hi : i < r := by simpa using h1
  have hval := finTupleEquivPow_two_symm_val r z ⟨i, hi⟩
  simp only [Equiv.piCongrRight_symm_apply, Equiv.coe_fn_symm_mk, Pi.map_apply]
  rw [← hval]

end CoinHelpers

/-! ### 2. Non-Adaptive $q$-Query Boolean PCP Verifiers and `InLogPCP` -/

/-- A non-adaptive $q$-query polynomial-time Boolean PCP verifier for input encoding `ea`. -/
structure PCPVerifier {α αΓ : Type} (ea : α → List αΓ) (q : ℕ) where
  /-- Number of random coins flipped on input `x`. -/
  numCoins : α → ℕ
  /-- Length of the Boolean proof string $\pi \in \{0, 1\}^{\mathrm{proofLen}(x)}$. -/
  proofLen : α → ℕ
  /-- Non-adaptive query index `j ∈ Fin q` on input `x` and coin tape `w : List Bool`. -/
  query : α → List Bool → Fin q → ℕ
  /-- Decision predicate on input `x`, coin tape `w : List Bool`, and `q`-bit answer list. -/
  accept : α → List Bool → List Bool → Bool
  /-- Every query index lies strictly inside `[0, proofLen x)`. -/
  query_lt : ∀ x w j, query x w j < proofLen x
  /-- `numCoins` is computable in polynomial time. -/
  poly_numCoins : ComputableInPolyTime ea unaryUnit numCoins
  /-- `proofLen` is computable in polynomial time. -/
  poly_proofLen : ComputableInPolyTime ea unaryUnit proofLen
  /-- Each query-position generator is computable in polynomial time. -/
  poly_query : ∀ j : Fin q,
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) unaryUnit
      (fun p ↦ query p.1 p.2 j)
  /-- The acceptance predicate is computable in polynomial time. -/
  poly_accept :
    ComputableInPolyTime
      (encodeProdList (encodeProdList ea (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      encodeBool (fun p ↦ accept p.1.1 p.1.2 p.2)

/-- Non-triviality witness for `PCPVerifier ea q` distinguishing always-accepting and
always-rejecting zero-coin verifiers. -/
instance instNontrivialPCPVerifier {α αΓ : Type} [Nonempty α] [Finite αΓ] (ea : α → List αΓ)
    (q : ℕ) : Nontrivial (PCPVerifier ea q) := by
  refine ⟨{ numCoins := fun _ ↦ 0
            proofLen := fun _ ↦ 1
            query := fun _ _ _ ↦ 0
            accept := fun _ _ _ ↦ true
            query_lt := fun _ _ _ ↦ Nat.zero_lt_one
            poly_numCoins := computableInPolyTime_const _ _ 0
            poly_proofLen := computableInPolyTime_const _ _ 1
            poly_query := fun _ ↦ computableInPolyTime_const _ _ 0
            poly_accept := computableInPolyTime_const _ _ true },
          { numCoins := fun _ ↦ 0
            proofLen := fun _ ↦ 1
            query := fun _ _ _ ↦ 0
            accept := fun _ _ _ ↦ false
            query_lt := fun _ _ _ ↦ Nat.zero_lt_one
            poly_numCoins := computableInPolyTime_const _ _ 0
            poly_proofLen := computableInPolyTime_const _ _ 1
            poly_query := fun _ ↦ computableInPolyTime_const _ _ 0
            poly_accept := computableInPolyTime_const _ _ false }, ?_⟩
  intro h
  have hacc := congr_arg PCPVerifier.accept h
  have htf : true = false :=
    congr_fun (congr_fun (congr_fun hacc (Classical.choice ‹Nonempty α›)) []) []
  exact Bool.noConfusion htf

namespace PCPVerifier

variable {α αΓ : Type} {ea : α → List αΓ} {q : ℕ}

/-- Single-run verdict of `V` on input `x`, proof `π : Fin (V.proofLen x) → Bool`, and fair coin
vector `w : Fin (V.numCoins x) → Bool`. -/
def evalOnCoins (V : PCPVerifier ea q) (x : α) (π : Fin (V.proofLen x) → Bool)
    (w : Fin (V.numCoins x) → Bool) : Bool :=
  V.accept x (List.ofFn w)
    (List.ofFn fun j : Fin q ↦ π ⟨V.query x (List.ofFn w) j, V.query_lt x (List.ofFn w) j⟩)

theorem evalOnCoins_def (V : PCPVerifier ea q) (x : α) (π : Fin (V.proofLen x) → Bool)
    (w : Fin (V.numCoins x) → Bool) :
    V.evalOnCoins x π w = V.accept x (List.ofFn w)
      (List.ofFn fun j : Fin q ↦ π ⟨V.query x (List.ofFn w) j, V.query_lt x (List.ofFn w) j⟩) :=
  rfl

/-- Acceptance probability of `V` on input `x` and proof `π` under uniform random coins. -/
noncomputable def acceptProb (V : PCPVerifier ea q) (x : α)
    (π : Fin (V.proofLen x) → Bool) : ℝ :=
  𝔼 w : (Fin (V.numCoins x) → Bool), if V.evalOnCoins x π w then (1 : ℝ) else 0

/-- Definitional unfolding of `PCPVerifier.acceptProb`. -/
lemma acceptProb_def (V : PCPVerifier ea q) (x : α) (π : Fin (V.proofLen x) → Bool) :
    V.acceptProb x π =
      𝔼 w : (Fin (V.numCoins x) → Bool), if V.evalOnCoins x π w then (1 : ℝ) else 0 := rfl

/-- Maximum acceptance probability of `V` on `x` over all Boolean proofs `π`. -/
noncomputable def maxAcceptProb (V : PCPVerifier ea q) (x : α) : ℝ :=
  univ.sup' univ_nonempty (fun π : Fin (V.proofLen x) → Bool ↦ V.acceptProb x π)

/-- Definitional unfolding of `PCPVerifier.maxAcceptProb`. -/
lemma maxAcceptProb_def (V : PCPVerifier ea q) (x : α) :
    V.maxAcceptProb x =
      univ.sup' univ_nonempty (fun π : Fin (V.proofLen x) → Bool ↦ V.acceptProb x π) := rfl

/-- `V.acceptProb x π` lies in `[0, 1]`. -/
theorem acceptProb_mem_Icc (V : PCPVerifier ea q) (x : α) (π : Fin (V.proofLen x) → Bool) :
    0 ≤ V.acceptProb x π ∧ V.acceptProb x π ≤ 1 := by
  rw [acceptProb_def]
  refine ⟨expect_nonneg fun w _ ↦ by split_ifs <;> norm_num, ?_⟩
  exact (expect_le_expect (g := fun _ ↦ (1 : ℝ)) fun w _ ↦ by split_ifs <;> norm_num).trans
    (by simp)

/-- Every proof `π` has acceptance probability at most `V.maxAcceptProb x`. -/
theorem acceptProb_le_maxAcceptProb (V : PCPVerifier ea q) (x : α)
    (π : Fin (V.proofLen x) → Bool) : V.acceptProb x π ≤ V.maxAcceptProb x :=
  le_sup' _ (mem_univ π)

/-- `V.maxAcceptProb x ≤ b` iff every proof `π` has `V.acceptProb x π ≤ b`. -/
theorem maxAcceptProb_le_iff (V : PCPVerifier ea q) (x : α) {b : ℝ} :
    V.maxAcceptProb x ≤ b ↔ ∀ π : Fin (V.proofLen x) → Bool, V.acceptProb x π ≤ b := by
  rw [maxAcceptProb_def, sup'_le_iff]
  exact ⟨fun h π ↦ h π (mem_univ π), fun h π _ ↦ h π⟩

/-- Attainment of `V.maxAcceptProb x` by an optimal finite proof `π`. -/
theorem exists_acceptProb_eq_maxAcceptProb (V : PCPVerifier ea q) (x : α) :
    ∃ π : Fin (V.proofLen x) → Bool, V.acceptProb x π = V.maxAcceptProb x := by
  obtain ⟨π, -, hπ⟩ := exists_mem_eq_sup' univ_nonempty (fun π ↦ V.acceptProb x π)
  exact ⟨π, hπ.symm⟩

/-- `V.maxAcceptProb x` lies in `[0, 1]`. -/
theorem maxAcceptProb_mem_Icc (V : PCPVerifier ea q) (x : α) :
    0 ≤ V.maxAcceptProb x ∧ V.maxAcceptProb x ≤ 1 := by
  obtain ⟨π, hπ⟩ := V.exists_acceptProb_eq_maxAcceptProb x
  rw [← hπ]
  exact V.acceptProb_mem_Icc x π

/-- Integer coin-count representation of `V.acceptProb x π`:
`V.acceptProb x π = (#accepted coins) / 2 ^ (V.numCoins x)`. -/
theorem acceptProb_eq_countP_div (V : PCPVerifier ea q) (x : α)
    (π : Fin (V.proofLen x) → Bool) :
    V.acceptProb x π =
      (((List.range (2 ^ V.numCoins x)).countP fun z ↦
        let w := natToCoinBits (V.numCoins x) z
        V.accept x w
          (List.ofFn fun j : Fin q ↦ π ⟨V.query x w j, V.query_lt x w j⟩)) : ℝ) /
        (2 : ℝ) ^ V.numCoins x := by
  rw [acceptProb_def, expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [← Equiv.sum_comp (coinVecEquivFinPow (V.numCoins x)).symm]
  have hcnt : ∀ (n : ℕ) (P : ℕ → Bool),
      (List.range n).countP P = ∑ z : Fin n, if P z.1 then 1 else 0 := by
    intro n P
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.countP_append, List.countP_singleton, Fin.sum_univ_castSucc, ih]
      rfl
  rw [hcnt, Nat.cast_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  dsimp only [evalOnCoins]
  have hw := ofFn_coinVecEquivFinPow_symm (V.numCoins x) z
  simp only [hw]
  split_ifs <;> simp

/-- Pullback of a `PCPVerifier eb q` along a polynomial-time computable map `f : α → β`. -/
def pullback {β βΓ : Type} [Finite αΓ] [Finite βΓ] {eb : β → List βΓ}
    (V : PCPVerifier eb q) {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    PCPVerifier ea q where
  numCoins x := V.numCoins (f x)
  proofLen x := V.proofLen (f x)
  query x w j := V.query (f x) w j
  accept x w ans := V.accept (f x) w ans
  query_lt x w j := V.query_lt (f x) w j
  poly_numCoins := hf.comp V.poly_numCoins
  poly_proofLen := hf.comp V.poly_proofLen
  poly_query j :=
    (((computableInPolyTime_fst _ _).comp hf).prodMk (computableInPolyTime_snd _ _)).comp
      (V.poly_query j)
  poly_accept :=
    (((((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp hf).prodMk
      ((computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _))).prodMk
        (computableInPolyTime_snd _ _)).comp V.poly_accept

/-- Number of random coins used by a pulled-back `PCPVerifier`. -/
@[simp]
theorem pullback_numCoins {β βΓ : Type} [Finite αΓ] [Finite βΓ] {eb : β → List βΓ}
    (V : PCPVerifier eb q) {f : α → β} (hf : ComputableInPolyTime ea eb f) (x : α) :
    (V.pullback hf).numCoins x = V.numCoins (f x) := rfl

/-- `maxAcceptProb` of `V.pullback hf` at `x` equals `V.maxAcceptProb (f x)`. -/
@[simp, grind =]
theorem pullback_maxAcceptProb {β βΓ : Type} [Finite αΓ] [Finite βΓ] {eb : β → List βΓ}
    (V : PCPVerifier eb q) {f : α → β} (hf : ComputableInPolyTime ea eb f) (x : α) :
    (V.pullback hf).maxAcceptProb x = V.maxAcceptProb (f x) := rfl

end PCPVerifier

/-- Membership in $\mathrm{PCP}_{c, s}[r(n), q]$: `L` admits a non-adaptive $q$-query
polynomial-time PCP verifier using at most `r |x|` random coins with completeness `c` and soundness
`s`. -/
def InPCP {α αΓ : Type} (ea : α → List αΓ) (r : ℕ → ℕ) (q : ℕ) (c s : ℝ) (L : Set α) : Prop :=
  ∃ V : PCPVerifier ea q,
    (∀ x, V.numCoins x ≤ r (ea x).length) ∧
    (∀ x, x ∈ L → c ≤ V.maxAcceptProb x) ∧
    (∀ x, x ∉ L → V.maxAcceptProb x ≤ s)

/-- Definitional unfolding of `Computability.InPCP`. -/
lemma inPCP_def {α αΓ : Type} (ea : α → List αΓ) (r : ℕ → ℕ) (q : ℕ) (c s : ℝ) (L : Set α) :
    InPCP ea r q c s L =
      (∃ V : PCPVerifier ea q,
        (∀ x, V.numCoins x ≤ r (ea x).length) ∧
        (∀ x, x ∈ L → c ≤ V.maxAcceptProb x) ∧
        (∀ x, x ∉ L → V.maxAcceptProb x ≤ s)) := rfl

/-- Logarithmic-randomness PCP class $\mathrm{PCP}_{c, s}[O(\log n), q]$. -/
def InLogPCP {α αΓ : Type} (ea : α → List αΓ) (q : ℕ) (c s : ℝ) (L : Set α) : Prop :=
  ∃ C : ℕ, InPCP ea (fun n ↦ C * Nat.log 2 n + C) q c s L

/-- Definitional unfolding of `Computability.InLogPCP`. -/
lemma inLogPCP_def {α αΓ : Type} (ea : α → List αΓ) (q : ℕ) (c s : ℝ) (L : Set α) :
    InLogPCP ea q c s L = (∃ C : ℕ, InPCP ea (fun n ↦ C * Nat.log 2 n + C) q c s L) := rfl

/-- Amortized query complexity $\bar{q} = q / \log_2(1 / s)$. -/
noncomputable def amortizedQueryComplexity (q : ℕ) (s : ℝ) : ℝ :=
  (q : ℝ) / Real.logb 2 s⁻¹

/-- Definitional unfolding of `Computability.amortizedQueryComplexity`. -/
lemma amortizedQueryComplexity_def (q : ℕ) (s : ℝ) :
    amortizedQueryComplexity q s = (q : ℝ) / Real.logb 2 s⁻¹ := rfl

/-- Parameter monotonicity of `InLogPCP` in completeness and soundness. -/
theorem InLogPCP.mono {α αΓ : Type} {ea : α → List αΓ} {q : ℕ} {c₁ c₂ s₁ s₂ : ℝ} {L : Set α}
    (hc : c₂ ≤ c₁) (hs : s₁ ≤ s₂) (h : InLogPCP ea q c₁ s₁ L) : InLogPCP ea q c₂ s₂ L := by
  rcases h with ⟨C, V, hr, hyes, hno⟩
  exact ⟨C, V, hr, fun x hx ↦ hc.trans (hyes x hx), fun x hx ↦ (hno x hx).trans hs⟩

/-- Linear bound on `Nat.log 2 (P.eval n)` for any univariate polynomial `P : Polynomial ℕ`. -/
theorem log_poly_le_linear_log (P : Polynomial ℕ) :
    ∃ D : ℕ, ∀ n : ℕ, Nat.log 2 (P.eval n) ≤ D * Nat.log 2 n + D := by
  let d := P.natDegree
  let K := (∑ i ∈ range (d + 1), P.coeff i) + 1
  let D := max d (K + d + Nat.log 2 (P.eval 0))
  refine ⟨D, fun n ↦ ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hD : Nat.log 2 (P.eval 0) ≤ D :=
      (Nat.le_add_left _ _).trans (le_max_right d _)
    omega
  · by_cases hp0 : P.eval n = 0
    · simp [hp0]
    · have hn1 : 1 ≤ n := by omega
      have heval_le : P.eval n ≤ K * n ^ d := by
        rw [Polynomial.eval_eq_sum_range]
        calc (∑ i ∈ range (d + 1), P.coeff i * n ^ i)
          _ ≤ ∑ i ∈ range (d + 1), P.coeff i * n ^ d :=
              sum_le_sum fun i hi ↦
                Nat.mul_le_mul_left _
                  (Nat.pow_le_pow_right hn1 (Nat.lt_succ_iff.mp (mem_range.mp hi)))
          _ = (∑ i ∈ range (d + 1), P.coeff i) * n ^ d := (sum_mul _ _ _).symm
          _ ≤ K * n ^ d := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hK_lt : K < 2 ^ K := Nat.lt_two_pow_self
      have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have hprod_lt : P.eval n < 2 ^ (d * Nat.log 2 n + (K + d)) := by
        calc P.eval n
          _ ≤ K * n ^ d := heval_le
          _ < 2 ^ K * (2 ^ (Nat.log 2 n + 1)) ^ d := by
              have hpow_le : n ^ d ≤ (2 ^ (Nat.log 2 n + 1)) ^ d :=
                Nat.pow_le_pow_left hn_lt.le d
              have hpow_pos : 0 < (2 ^ (Nat.log 2 n + 1)) ^ d := by positivity
              exact lt_of_le_of_lt (Nat.mul_le_mul_left K hpow_le)
                (Nat.mul_lt_mul_of_pos_right hK_lt hpow_pos)
          _ = 2 ^ (d * Nat.log 2 n + (K + d)) := by
              rw [← Nat.pow_mul, ← Nat.pow_add]
              congr 1
              ring
      have hlog_lt := Nat.log_lt_of_lt_pow hp0 hprod_lt
      have hd_le : d ≤ D := le_max_left _ _
      have hKd_le : K + d ≤ D :=
        (Nat.le_add_right (K + d) _).trans (le_max_right d _)
      calc Nat.log 2 (P.eval n)
        _ ≤ d * Nat.log 2 n + (K + d) := hlog_lt.le
        _ ≤ D * Nat.log 2 n + D := Nat.add_le_add (Nat.mul_le_mul_right _ hd_le) hKd_le

/-- Closure of `InLogPCP` under polynomial-time many-one reductions. -/
theorem InLogPCP.of_manyOneReducible {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {q : ℕ} {c s : ℝ} {L₁ : Set α} {L₂ : Set β}
    (hL₂ : InLogPCP eb q c s L₂) {f : α → β} (hf : ComputableInPolyTime ea eb f)
    (hiff : ∀ x, x ∈ L₁ ↔ f x ∈ L₂) : InLogPCP ea q c s L₁ := by
  rcases hL₂ with ⟨C, V, hcoins, hyes, hno⟩
  rcases hf.exists_output_length_poly with ⟨P, hP⟩
  rcases log_poly_le_linear_log P with ⟨D, hD⟩
  refine ⟨C * D + C, V.pullback hf, fun x ↦ ?_, fun x hx ↦ hyes (f x) ((hiff x).mp hx),
    fun x hx ↦ hno (f x) (mt (hiff x).mpr hx)⟩
  dsimp only [PCPVerifier.pullback]
  have hlog_mono : Nat.log 2 (eb (f x)).length ≤ Nat.log 2 (P.eval (ea x).length) :=
    Nat.log_mono_right (hP x)
  calc V.numCoins (f x)
    _ ≤ C * Nat.log 2 (eb (f x)).length + C := hcoins (f x)
    _ ≤ C * (D * Nat.log 2 (ea x).length + D) + C :=
        Nat.add_le_add_right (Nat.mul_le_mul_left C (hlog_mono.trans (hD (ea x).length))) C
    _ ≤ (C * D + C) * Nat.log 2 (ea x).length + (C * D + C) := by nlinarith

/-- **Cook–Levin transfer for `InLogPCP`**: if `threeSATLanguage` belongs to
$\mathrm{PCP}_{c, s}[O(\log n), q]$, then every `InNP` language belongs to
$\mathrm{PCP}_{c, s}[O(\log n), q]$. -/
theorem inLogPCP_of_inNP_of_threeSAT {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {q : ℕ} {c s : ℝ} (hSAT : InLogPCP encodeThreeSAT q c s threeSATLanguage)
    {L : Set α} (hNP : InNP ea L) : InLogPCP ea q c s L := by
  have hred := polyTimeManyOneReducible_of_inNP_threeSAT hNP
  rcases polyTimeManyOneReducible_iff.mp hred with ⟨f, hf, hiff⟩
  exact hSAT.of_manyOneReducible hf hiff

/-! ### 3. $\mathrm{PCP}_{c, s}[O(\log n), q] \subseteq \mathrm{NP}$ and $s < 2^{-q}$ Collapse -/

private lemma poly_list_ofFn_fin {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    ∀ {m : ℕ} (g : Fin m → α → Bool),
      (∀ j : Fin m, ComputableInPolyTime ea encodeBool (g j)) →
      ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.ofFn fun j ↦ g j x)
  | 0, _, _ => pcp_pconst []
  | m + 1, g, hg => by
    have hhead := (hg 0).comp computableInPolyTime_list_encodeBool_to_list
    have htail := poly_list_ofFn_fin (fun j : Fin m ↦ g j.succ) (fun j ↦ hg j.succ)
    exact (pcp_papp hhead htail).of_eq fun x ↦ by simp [List.ofFn_succ]

/-- **Unconditional $\mathrm{PCP} \subseteq \mathrm{NP}$ inclusion**: for any $s < c$, every
language in $\mathrm{PCP}_{c, s}[O(\log n), q]$ belongs to $\mathrm{NP}$. -/
theorem inNP_of_inLogPCP {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {q : ℕ} {c s : ℝ}
    (hsc : s < c) {L : Set α} (hL : InLogPCP ea q c s L) : InNP ea L := by
  by_cases hc_pos : 0 < c
  · rcases hL with ⟨C, V, hcoins, hyes, hno⟩
    have hlow_lt : max s 0 < c := max_lt hsc hc_pos
    obtain ⟨rat, hrat_gt, hrat_lt⟩ := exists_rat_btwn hlow_lt
    have hrat_pos : (0 : ℝ) < rat := lt_of_le_of_lt (le_max_right s 0) hrat_gt
    have hnum_pos : 0 < rat.num := by
      have hq : (0 : ℚ) < rat := by exact_mod_cast hrat_pos
      exact Rat.num_pos.mpr hq
    let a : ℕ := rat.num.toNat
    let b : ℕ := rat.den
    have hb_pos : 0 < b := rat.pos
    have hab_eq : (a : ℝ) / (b : ℝ) = (rat : ℝ) := by
      rw [Rat.cast_def]
      congr 1
      have hto : (rat.num.toNat : ℤ) = rat.num := Int.toNat_of_nonneg hnum_pos.le
      exact_mod_cast hto
    have hs_lt_ab : s < (a : ℝ) / (b : ℝ) :=
      (le_max_left s 0).trans_lt (hab_eq ▸ hrat_gt)
    have hab_lt_c : (a : ℝ) / (b : ℝ) < c := hab_eq ▸ hrat_lt
    rcases V.poly_proofLen.exists_output_length_poly with ⟨Q, hQ⟩
    let encXW := encodeProdList ea (id : List Bool → List Bool)
    let encXWZ := encodeProdList encXW unaryUnit
    have hR : ComputableInPolyTime encXW unaryUnit (fun p ↦ 2 ^ V.numCoins p.1) :=
      pcp_pfst.comp (computableInPolyTime_two_pow_of_log_bound V.poly_numCoins C hcoins)
    have hw_bits : ComputableInPolyTime encXWZ (id : List Bool → List Bool)
        (fun u ↦ natToCoinBits (V.numCoins u.1.1) u.2) :=
      (((pcp_pfst.comp pcp_pfst).comp V.poly_numCoins).prodMk pcp_psnd).comp
        computableInPolyTime_natToCoinBits
    have hans_bits : ComputableInPolyTime encXWZ (id : List Bool → List Bool)
        (fun u ↦ List.ofFn fun j : Fin q ↦
          u.1.2.getD (V.query u.1.1 (natToCoinBits (V.numCoins u.1.1) u.2) j) false) := by
      refine poly_list_ofFn_fin _ fun j ↦ ?_
      have hqj := ((pcp_pfst.comp pcp_pfst).prodMk hw_bits).comp (V.poly_query j)
      exact ((pcp_pfst.comp pcp_psnd).prodMk hqj).comp computableInPolyTime_list_getD
    have hcoin_acc : ComputableInPolyTime encXWZ encodeBool
        (fun u ↦ V.accept u.1.1 (natToCoinBits (V.numCoins u.1.1) u.2)
          (List.ofFn fun j : Fin q ↦
            u.1.2.getD (V.query u.1.1 (natToCoinBits (V.numCoins u.1.1) u.2) j) false)) :=
      (((pcp_pfst.comp pcp_pfst).prodMk hw_bits).prodMk hans_bits).comp V.poly_accept
    have hcnt : ComputableInPolyTime encXW unaryUnit
        (fun p ↦ ((List.range (2 ^ V.numCoins p.1)).filter fun z ↦
          V.accept p.1 (natToCoinBits (V.numCoins p.1) z)
            (List.ofFn fun j : Fin q ↦
              p.2.getD (V.query p.1 (natToCoinBits (V.numCoins p.1) z) j) false)).length) :=
      hR.count_lt hcoin_acc
    let npVer : α × List Bool → Bool := fun p ↦
      decide (a * 2 ^ V.numCoins p.1 ≤
        b * (List.range (2 ^ V.numCoins p.1)).countP fun z ↦
          V.accept p.1 (natToCoinBits (V.numCoins p.1) z)
            (List.ofFn fun j : Fin q ↦
              p.2.getD (V.query p.1 (natToCoinBits (V.numCoins p.1) z) j) false))
    have hpoly_ver : ComputableInPolyTime encXW encodeBool npVer :=
      (pcp_ple (pcp_pmul (pcp_pconst a) hR) (pcp_pmul (pcp_pconst b) hcnt)).of_eq fun p ↦ by
        simp [npVer, List.countP_eq_length_filter]
    rw [inNP_def]
    refine ⟨Q, npVer, hpoly_ver, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨cert, _, hcert⟩ ↦ ?_⟩⟩
    · obtain ⟨π, hπ⟩ := V.exists_acceptProb_eq_maxAcceptProb x
      have hge_c : c ≤ V.acceptProb x π := hπ ▸ hyes x hx
      refine ⟨List.ofFn π, ?_, ?_⟩
      · simpa [length_unaryUnit] using hQ x
      · simp only [npVer, decide_eq_true_eq]
        have hget : ∀ (w : List Bool) (j : Fin q),
            (List.ofFn π).getD (V.query x w j) false = π ⟨V.query x w j, V.query_lt x w j⟩ :=
          fun w j ↦ by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [V.query_lt x w j])]
            simp
        simp_rw [hget]
        have hprob := V.acceptProb_eq_countP_div x π
        have hlt_real : (a : ℝ) / (b : ℝ) < V.acceptProb x π := hab_lt_c.trans_le hge_c
        rw [hprob] at hlt_real
        have hR_pos : (0 : ℝ) < (2 : ℝ) ^ V.numCoins x := by positivity
        have hb_real : (0 : ℝ) < b := by exact_mod_cast hb_pos
        have hmul_lt : (a : ℝ) * (2 : ℝ) ^ V.numCoins x <
            (b : ℝ) * (((List.range (2 ^ V.numCoins x)).countP fun z ↦
              let w := natToCoinBits (V.numCoins x) z
              V.accept x w
                (List.ofFn fun j : Fin q ↦ π ⟨V.query x w j, V.query_lt x w j⟩)) : ℝ) := by
          rw [div_lt_div_iff₀ hb_real hR_pos] at hlt_real
          linarith
        exact_mod_cast hmul_lt.le
    · by_contra hx_not
      let π : Fin (V.proofLen x) → Bool := fun idx ↦ cert.getD idx.1 false
      have hle_s : V.acceptProb x π ≤ s :=
        (V.acceptProb_le_maxAcceptProb x π).trans (hno x hx_not)
      have hprob := V.acceptProb_eq_countP_div x π
      simp only [npVer, decide_eq_true_eq] at hcert
      have hcert_real : (a : ℝ) * (2 : ℝ) ^ V.numCoins x ≤
          (b : ℝ) * (((List.range (2 ^ V.numCoins x)).countP fun z ↦
            let w := natToCoinBits (V.numCoins x) z
            V.accept x w
              (List.ofFn fun j : Fin q ↦ π ⟨V.query x w j, V.query_lt x w j⟩)) : ℝ) := by
        exact_mod_cast hcert
      have hR_pos : (0 : ℝ) < (2 : ℝ) ^ V.numCoins x := by positivity
      have hb_real : (0 : ℝ) < b := by exact_mod_cast hb_pos
      have hab_le : (a : ℝ) / (b : ℝ) ≤ V.acceptProb x π := by
        rw [hprob, div_le_div_iff₀ hb_real hR_pos]
        linarith
      linarith
  · rcases hL with ⟨_, V, _, _, hno⟩
    have huniv : ∀ x, x ∈ L := by
      intro x
      by_contra hx
      have hle := hno x hx
      have hnn := (V.maxAcceptProb_mem_Icc x).1
      linarith
    rw [inNP_def]
    exact ⟨0, fun _ ↦ true, pcp_pconst true,
      fun x ↦ ⟨fun _ ↦ ⟨[], by simp, rfl⟩, fun _ ↦ huniv x⟩⟩

/-- **Exact PCP characterization of $\mathrm{NP}$**: whenever $s < c$ and `threeSATLanguage` lies in
$\mathrm{PCP}_{c, s}[O(\log n), q]$, a language $L$ belongs to $\mathrm{NP}$ if and only if $L$
belongs to $\mathrm{PCP}_{c, s}[O(\log n), q]$. -/
theorem inNP_iff_inLogPCP_of_threeSAT {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {q : ℕ} {c s : ℝ} (hsc : s < c)
    (hSAT : InLogPCP encodeThreeSAT q c s threeSATLanguage) (L : Set α) :
    InNP ea L ↔ InLogPCP ea q c s L :=
  ⟨inLogPCP_of_inNP_of_threeSAT hSAT, inNP_of_inLogPCP hsc⟩

private lemma card_agree_on_finset {M : ℕ} (S : Finset (Fin M)) (π₀ : Fin M → Bool) :
    (univ.filter fun π : Fin M → Bool ↦ ∀ v ∈ S, π v = π₀ v).card * 2 ^ S.card = 2 ^ M := by
  let e : (Fin M → Bool) ≃ (({v // v ∈ S} → Bool) × ({v // v ∉ S} → Bool)) :=
    (Equiv.piCongrLeft' (fun _ ↦ Bool) (Equiv.sumCompl (· ∈ S))).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let T : Finset (({v // v ∈ S} → Bool) × ({v // v ∉ S} → Bool)) :=
    ({fun v : {v // v ∈ S} ↦ π₀ v.1} : Finset _) ×ˢ (univ : Finset ({v // v ∉ S} → Bool))
  have hcard_eq : (univ.filter fun π : Fin M → Bool ↦ ∀ v ∈ S, π v = π₀ v).card = T.card := by
    refine Finset.card_bij (fun π _ ↦ e π) (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun y hy ↦ ?_)
    · rw [mem_filter] at hπ
      rw [mem_product]
      refine ⟨mem_singleton.mpr ?_, mem_univ _⟩
      ext v
      simpa [e] using hπ.2 v.1 v.2
    · rw [mem_product] at hy
      refine ⟨e.symm y, mem_filter.mpr ⟨mem_univ _, fun v hv ↦ ?_⟩, e.apply_symm_apply y⟩
      have hy1 : y.1 = fun u : {u // u ∈ S} ↦ π₀ u.1 := mem_singleton.mp hy.1
      have happ : (e (e.symm y)).1 ⟨v, hv⟩ = y.1 ⟨v, hv⟩ := by rw [e.apply_symm_apply]
      rw [hy1] at happ
      simpa [e] using happ
  rw [hcard_eq, card_product, card_singleton, one_mul, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
    ← Nat.pow_add, Nat.sub_add_cancel (card_le_univ S |>.trans_eq (Fintype.card_fin M))]

private lemma pcp_derand_coin_lb {α αΓ : Type} {ea : α → List αΓ} {q : ℕ}
    (V : PCPVerifier ea q) (x : α) (w : Fin (V.numCoins x) → Bool)
    {a : ℕ} (ha : a < 2 ^ q)
    (hacc_a : V.accept x (List.ofFn w) (natToCoinBits q a) = true)
    (hcons : ∀ j₁ ∈ List.finRange q, ∀ j₂ ∈ List.finRange q,
      V.query x (List.ofFn w) j₁ ≠ V.query x (List.ofFn w) j₂ ∨
        (natToCoinBits q a).getD j₁.1 false = (natToCoinBits q a).getD j₂.1 false) :
    (1 : ℝ) / (2 : ℝ) ^ q ≤
      𝔼 π : (Fin (V.proofLen x) → Bool), if V.evalOnCoins x π w then (1 : ℝ) else 0 := by
  let ansFn : Fin q → Bool := (coinVecEquivFinPow q).symm ⟨a, ha⟩
  have hans_eq : natToCoinBits q a = List.ofFn ansFn :=
    (ofFn_coinVecEquivFinPow_symm q ⟨a, ha⟩).symm
  rw [hans_eq] at hacc_a hcons
  let qIdx : Fin q → Fin (V.proofLen x) := fun j ↦
    ⟨V.query x (List.ofFn w) j, V.query_lt x (List.ofFn w) j⟩
  let S : Finset (Fin (V.proofLen x)) := univ.image qIdx
  have hS_le : S.card ≤ q := card_image_le.trans_eq (by simp)
  have hex_π0 : ∃ π₀ : Fin (V.proofLen x) → Bool, ∀ j : Fin q, π₀ (qIdx j) = ansFn j := by
    refine ⟨fun v ↦ if hv : ∃ j : Fin q, qIdx j = v then ansFn hv.choose else false, fun j ↦ ?_⟩
    have hex : ∃ j' : Fin q, qIdx j' = qIdx j := ⟨j, rfl⟩
    simp only [eq_true hex, ↓reduceDIte]
    let j' := hex.choose
    have hj'_eq : V.query x (List.ofFn w) j' = V.query x (List.ofFn w) j :=
      congr_arg Fin.val hex.choose_spec
    rcases hcons j' (List.mem_finRange j') j (List.mem_finRange j) with hne | hget
    · exact absurd hj'_eq hne
    · simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [j'.2] : j'.1 < (List.ofFn ansFn).length),
        List.getElem?_eq_getElem (by simp [j.2] : j.1 < (List.ofFn ansFn).length)] using hget
  obtain ⟨π₀, hπ0_on_q⟩ := hex_π0
  have hgood_imp : ∀ π : Fin (V.proofLen x) → Bool,
      (∀ v ∈ S, π v = π₀ v) → V.evalOnCoins x π w = true := by
    intro π hπ; rw [PCPVerifier.evalOnCoins]
    have hlist : (List.ofFn fun j : Fin q ↦ π (qIdx j)) = List.ofFn ansFn := by
      congr 1; ext j; rw [hπ (qIdx j) (mem_image_of_mem qIdx (mem_univ j)), hπ0_on_q j]
    exact hlist ▸ hacc_a
  obtain ⟨cNat, hcNat⟩ : ∃ cNat : ℕ,
      cNat = (univ.filter fun π : Fin (V.proofLen x) → Bool ↦ ∀ v ∈ S, π v = π₀ v).card :=
    ⟨_, rfl⟩
  obtain ⟨totSum, htotSum⟩ : ∃ totSum : ℝ,
      totSum = ∑ π : Fin (V.proofLen x) → Bool,
        if V.evalOnCoins x π w then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have hsum_ge : (cNat : ℝ) ≤ totSum := by
    rw [hcNat, htotSum, ← sum_boole]
    refine sum_le_sum fun π _ ↦ ?_
    by_cases hπ : ∀ v ∈ S, π v = π₀ v
    · simp [eq_true hπ, hgood_imp π hπ]
    · simp only [hπ, ↓reduceIte]; split_ifs <;> norm_num
  have hcard_real : (cNat : ℝ) * (2 : ℝ) ^ S.card = (2 : ℝ) ^ V.proofLen x := by
    exact_mod_cast (hcNat ▸ card_agree_on_finset S π₀ : cNat * 2 ^ S.card = 2 ^ V.proofLen x)
  have hpow_le : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hS_le
  have hM_pos : (0 : ℝ) < (2 : ℝ) ^ V.proofLen x := by positivity
  have hq_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  rw [expect_eq_sum_div_card, ← htotSum, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff₀ hq_pos hM_pos, one_mul,
    ← hcard_real]
  calc (cNat : ℝ) * (2 : ℝ) ^ S.card
    _ ≤ (cNat : ℝ) * (2 : ℝ) ^ q := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
    _ ≤ totSum * (2 : ℝ) ^ q := mul_le_mul_of_nonneg_right hsum_ge hq_pos.le

/-- **Unconditional $s < 2^{-q}$ derandomization theorem**: any language in
$\mathrm{PCP}_{1, s}[O(\log n), q]$ with perfect completeness $c = 1$ and soundness
$s < 2^{-q}$ belongs to $\mathrm{P}$. -/
theorem inP_of_inLogPCP_complete_soundness_lt_two_zpow {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {q : ℕ} {s : ℝ} (hs : s < (2 : ℝ) ^ (-(q : ℤ)))
    {L : Set α} (hL : InLogPCP ea q 1 s L) : InP ea L := by
  rcases hL with ⟨C, V, hcoins, hyes, hno⟩
  let coinOK : α × ℕ → Bool := fun ⟨x, z⟩ ↦
    let w := natToCoinBits (V.numCoins x) z
    (List.range (2 ^ q)).any fun a ↦
      let ans := natToCoinBits q a
      V.accept x w ans &&
        (List.finRange q).all fun j₁ ↦
          (List.finRange q).all fun j₂ ↦
            !(decide (V.query x w j₁ = V.query x w j₂)) ||
              decide (ans.getD j₁.1 false = ans.getD j₂.1 false)
  have hpoly_coinOK : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool coinOK := by
    let enc := encodeProdList ea unaryUnit
    have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun p ↦ natToCoinBits (V.numCoins p.1) p.2) :=
      ((pcp_pfst.comp V.poly_numCoins).prodMk pcp_psnd).comp computableInPolyTime_natToCoinBits
    have hfor_a : ∀ L_a : List ℕ, ComputableInPolyTime enc encodeBool
        (fun p ↦ L_a.any fun a ↦
          let w := natToCoinBits (V.numCoins p.1) p.2
          let ans := natToCoinBits q a
          V.accept p.1 w ans &&
            (List.finRange q).all fun j₁ ↦
              (List.finRange q).all fun j₂ ↦
                !(decide (V.query p.1 w j₁ = V.query p.1 w j₂)) ||
                  decide (ans.getD j₁.1 false = ans.getD j₂.1 false)) := by
      intro L_a
      induction L_a with
      | nil => exact pcp_pconst false
      | cons a as ih =>
        let ans := natToCoinBits q a
        have hacc_a : ComputableInPolyTime enc encodeBool
            (fun p ↦ V.accept p.1 (natToCoinBits (V.numCoins p.1) p.2) ans) :=
          (((pcp_pfst.prodMk hw).prodMk (pcp_pconst ans)).comp V.poly_accept)
        have hcons_j1 : ∀ L1 : List (Fin q), ComputableInPolyTime enc encodeBool
            (fun p ↦ L1.all fun j₁ ↦
              (List.finRange q).all fun j₂ ↦
                !(decide (V.query p.1 (natToCoinBits (V.numCoins p.1) p.2) j₁ =
                  V.query p.1 (natToCoinBits (V.numCoins p.1) p.2) j₂)) ||
                  decide (ans.getD j₁.1 false = ans.getD j₂.1 false)) := by
          intro L1
          induction L1 with
          | nil => exact pcp_pconst true
          | cons j₁ j1s ih1 =>
            have hcons_j2 : ∀ L2 : List (Fin q), ComputableInPolyTime enc encodeBool
                (fun p ↦ L2.all fun j₂ ↦
                  !(decide (V.query p.1 (natToCoinBits (V.numCoins p.1) p.2) j₁ =
                    V.query p.1 (natToCoinBits (V.numCoins p.1) p.2) j₂)) ||
                    decide (ans.getD j₁.1 false = ans.getD j₂.1 false)) := by
              intro L2
              induction L2 with
              | nil => exact pcp_pconst true
              | cons j₂ j2s ih2 =>
                have hq1 := (pcp_pfst.prodMk hw).comp (V.poly_query j₁)
                have hq2 := (pcp_pfst.prodMk hw).comp (V.poly_query j₂)
                have hterm := ((pcp_peq hq1 hq2).not.or
                  (pcp_pconst (decide (ans.getD j₁.1 false = ans.getD j₂.1 false))))
                exact (hterm.and ih2).of_eq fun _ ↦ rfl
            exact ((hcons_j2 (List.finRange q)).and ih1).of_eq fun _ ↦ rfl
        exact ((hacc_a.and (hcons_j1 (List.finRange q))).or ih).of_eq fun _ ↦ rfl
    exact hfor_a (List.range (2 ^ q))
  have hR : ComputableInPolyTime ea unaryUnit (fun x ↦ 2 ^ V.numCoins x) :=
    computableInPolyTime_two_pow_of_log_bound V.poly_numCoins C hcoins
  let decider : α → Bool := fun x ↦ (List.range (2 ^ V.numCoins x)).all fun z ↦ coinOK (x, z)
  rw [inP_def]
  refine ⟨decider, fun x ↦ ⟨fun hx ↦ ?_, fun hdec ↦ ?_⟩, hR.forall_lt hpoly_coinOK⟩
  · obtain ⟨π, hπ⟩ := V.exists_acceptProb_eq_maxAcceptProb x
    have h1_le : 1 ≤ V.acceptProb x π := hπ ▸ hyes x hx
    have hall_w : ∀ w : Fin (V.numCoins x) → Bool, V.evalOnCoins x π w = true := by
      by_contra! hnot
      rcases hnot with ⟨w₀, hw₀⟩
      have hlt1 : V.acceptProb x π < 1 := by
        rw [PCPVerifier.acceptProb_def]
        have hle_fn : ∀ w : Fin (V.numCoins x) → Bool,
            (if V.evalOnCoins x π w then (1 : ℝ) else 0) ≤ 1 :=
          fun w ↦ by split_ifs <;> norm_num
        have hlt_w0 : (if V.evalOnCoins x π w₀ then (1 : ℝ) else 0) < 1 := by simp [hw₀]
        have hcard_pos : (0 : ℝ) < ((univ : Finset (Fin (V.numCoins x) → Bool)).card : ℝ) := by
          rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
            Nat.cast_ofNat]
          positivity
        rw [expect_eq_sum_div_card, div_lt_one hcard_pos]
        exact (sum_lt_sum (fun w _ ↦ hle_fn w) ⟨w₀, mem_univ w₀, hlt_w0⟩).trans_eq (by simp)
      linarith
    simp only [decider, List.all_eq_true, List.mem_range]
    intro z hz
    let wv := (coinVecEquivFinPow (V.numCoins x)).symm ⟨z, hz⟩
    have hw_eq : natToCoinBits (V.numCoins x) z = List.ofFn wv :=
      (ofFn_coinVecEquivFinPow_symm (V.numCoins x) ⟨z, hz⟩).symm
    let ansFn : Fin q → Bool := fun j ↦
      π ⟨V.query x (List.ofFn wv) j, V.query_lt x (List.ofFn wv) j⟩
    let aCode : Fin (2 ^ q) := coinVecEquivFinPow q ansFn
    have hans_eq : natToCoinBits q aCode.1 = List.ofFn ansFn := by
      rw [← ofFn_coinVecEquivFinPow_symm q aCode, Equiv.symm_apply_apply]
    simp only [coinOK, List.any_eq_true, List.mem_range]
    refine ⟨aCode.1, aCode.2, ?_⟩
    rw [hw_eq, hans_eq]
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    refine ⟨hall_w wv, fun j₁ _ j₂ _ ↦ ?_⟩
    by_cases hq_eq : V.query x (List.ofFn wv) j₁ = V.query x (List.ofFn wv) j₂
    · right
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [j₁.2] : j₁.1 < (List.ofFn ansFn).length),
        List.getElem?_eq_getElem (by simp [j₂.2] : j₂.1 < (List.ofFn ansFn).length),
        Option.getD_some, List.getElem_ofFn, ansFn]
      congr 1
      exact Fin.ext hq_eq
    · exact Or.inl hq_eq
  · by_contra hx_not
    simp only [decider, List.all_eq_true, List.mem_range] at hdec
    have hcoin_lb : ∀ w : Fin (V.numCoins x) → Bool,
        (1 : ℝ) / (2 : ℝ) ^ q ≤
          𝔼 π : (Fin (V.proofLen x) → Bool), if V.evalOnCoins x π w then (1 : ℝ) else 0 := by
      intro w
      let z := coinVecEquivFinPow (V.numCoins x) w
      have hw_eq : natToCoinBits (V.numCoins x) z.1 = List.ofFn w := by
        rw [← ofFn_coinVecEquivFinPow_symm (V.numCoins x) z, Equiv.symm_apply_apply]
      have hok := hdec z.1 z.2
      simp only [coinOK, hw_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at hok
      rcases hok with ⟨a, ha, hacc_a, hcons⟩
      exact pcp_derand_coin_lb V x w ha hacc_a hcons
    have hexp_ge : (1 : ℝ) / (2 : ℝ) ^ q ≤
        𝔼 π : (Fin (V.proofLen x) → Bool), V.acceptProb x π := by
      simp_rw [PCPVerifier.acceptProb_def]
      rw [expect_comm]
      exact (by simp : (1 : ℝ) / (2 : ℝ) ^ q =
        𝔼 _w : (Fin (V.numCoins x) → Bool), (1 : ℝ) / (2 : ℝ) ^ q).trans_le
        (expect_le_expect fun w _ ↦ hcoin_lb w)
    have hmax_ge : (1 : ℝ) / (2 : ℝ) ^ q ≤ V.maxAcceptProb x := by
      refine hexp_ge.trans ?_
      exact (expect_le_expect fun π _ ↦ V.acceptProb_le_maxAcceptProb x π).trans (by simp)
    have hmax_le : V.maxAcceptProb x ≤ s := hno x hx_not
    have hzpow : (2 : ℝ) ^ (-(q : ℤ)) = (1 : ℝ) / (2 : ℝ) ^ q := by
      rw [zpow_neg, zpow_natCast, one_div]
    linarith

/-! ### 4. Boolean `MaxKCSP k` and Exact Gap Reduction from `InLogPCP` -/

/-- A single arity-`k` Boolean constraint over `n` variables. -/
structure MaxKCSPConstraint (n k : ℕ) where
  /-- Tuple of `k` queried variable indices. -/
  vars : Fin k → Fin n
  /-- Truth-table acceptance predicate on `k`-bit lists. -/
  acceptBits : List Bool → Bool

/-- Satisfaction of `c : MaxKCSPConstraint n k` under assignment `A : Fin n → Bool`. -/
def MaxKCSPConstraint.Satisfies {n k : ℕ} (c : MaxKCSPConstraint n k) (A : Fin n → Bool) : Prop :=
  c.acceptBits (List.ofFn fun j : Fin k ↦ A (c.vars j)) = true

/-- Decidability of `MaxKCSPConstraint.Satisfies` by Boolean equality. -/
instance {n k : ℕ} (c : MaxKCSPConstraint n k) (A : Fin n → Bool) : Decidable (c.Satisfies A) :=
  inferInstanceAs (Decidable (_ = true))

/-- An arity-`k` Boolean constraint satisfaction instance (`Max k-CSP`). -/
structure MaxKCSP (k : ℕ) where
  /-- Number of Boolean variables. -/
  numVars : ℕ
  /-- Finite list of `k`-ary Boolean constraints. -/
  constraints : List (MaxKCSPConstraint numVars k)

/-- Non-triviality witness for `MaxKCSP k` via `0`-variable and `1`-variable empty instances. -/
instance (k : ℕ) : Nontrivial (MaxKCSP k) :=
  ⟨⟨0, []⟩, ⟨1, []⟩, fun h ↦ by cases h⟩

namespace MaxKCSP

/-- Fraction of constraints in `I` satisfied by `A : Fin I.numVars → Bool` (`1` if empty). -/
noncomputable def assignValue {k : ℕ} (I : MaxKCSP k) (A : Fin I.numVars → Bool) : ℝ :=
  if I.constraints.isEmpty then 1
  else ((I.constraints.countP fun c ↦ decide (c.Satisfies A)) : ℝ) / (I.constraints.length : ℝ)

/-- Maximum fraction of simultaneously satisfiable constraints in `I`. -/
noncomputable def optValue {k : ℕ} (I : MaxKCSP k) : ℝ :=
  univ.sup' univ_nonempty I.assignValue

/-- Every assignment value is bounded above by `I.optValue`. -/
theorem assignValue_le_optValue {k : ℕ} (I : MaxKCSP k) (A : Fin I.numVars → Bool) :
    I.assignValue A ≤ I.optValue :=
  le_sup' I.assignValue (mem_univ A)

/-- `I.optValue ≤ b` iff every assignment has value at most `b`. -/
theorem optValue_le_iff {k : ℕ} (I : MaxKCSP k) {b : ℝ} :
    I.optValue ≤ b ↔ ∀ A : Fin I.numVars → Bool, I.assignValue A ≤ b := by
  rw [optValue, sup'_le_iff]
  exact ⟨fun h A ↦ h A (mem_univ A), fun h A _ ↦ h A⟩

end MaxKCSP

/-- Canonical prefix-free unary bit-string encoding of `I : MaxKCSP k`: `numVars`, followed for each
constraint by its `k` variable indices and its `2 ^ k` truth-table values. -/
def encodeMaxKCSP (k : ℕ) (I : MaxKCSP k) : List Bool :=
  encodeUnaryNat I.numVars ++ I.constraints.flatMap fun c ↦
    ((List.finRange k).flatMap fun j ↦ encodeUnaryNat (c.vars j).1) ++
      (List.range (2 ^ k)).flatMap fun a ↦
        encodeUnaryNat (if c.acceptBits (natToCoinBits k a) then 1 else 0)

/-- Compilation of a `PCPVerifier ea k` run on `x` into an equivalent `MaxKCSP k` instance with one
constraint per random coin configuration. -/
def pcpToMaxKCSP {α αΓ : Type} {ea : α → List αΓ} {k : ℕ} (V : PCPVerifier ea k) (x : α) :
    MaxKCSP k where
  numVars := V.proofLen x
  constraints := (List.range (2 ^ V.numCoins x)).map fun z ↦
    let w := natToCoinBits (V.numCoins x) z
    { vars := fun j ↦ ⟨V.query x w j, V.query_lt x w j⟩
      acceptBits := fun ans ↦ V.accept x w (List.ofFn fun j : Fin k ↦ ans.getD j.1 false) }

/-- Exact value preservation: `(pcpToMaxKCSP V x).optValue = V.maxAcceptProb x`. -/
@[simp, grind =]
theorem pcpToMaxKCSP_optValue {α αΓ : Type} {ea : α → List αΓ} {k : ℕ}
    (V : PCPVerifier ea k) (x : α) :
    (pcpToMaxKCSP V x).optValue = V.maxAcceptProb x := by
  dsimp only [MaxKCSP.optValue, PCPVerifier.maxAcceptProb_def, pcpToMaxKCSP]
  congr 1
  ext π
  dsimp only [MaxKCSP.assignValue] at π ⊢
  have hemp : ((List.range (2 ^ V.numCoins x)).map fun z ↦
      ({ vars := fun j ↦ ⟨V.query x (natToCoinBits (V.numCoins x) z) j,
            V.query_lt x (natToCoinBits (V.numCoins x) z) j⟩
         acceptBits := fun ans ↦ V.accept x (natToCoinBits (V.numCoins x) z)
            (List.ofFn fun j : Fin k ↦ ans.getD j.1 false) } :
        MaxKCSPConstraint (V.proofLen x) k)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]
    simp
  rw [hemp, V.acceptProb_eq_countP_div x π]
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_range,
    Nat.cast_pow, Nat.cast_ofNat, List.countP_map]
  congr 2
  refine List.countP_congr fun z _ ↦ ?_
  rw [Function.comp_apply, Bool.decide_iff, MaxKCSPConstraint.Satisfies]
  dsimp only
  suffices hfn : (List.ofFn fun j : Fin k ↦
      (List.ofFn fun i : Fin k ↦
        π ⟨V.query x (natToCoinBits (V.numCoins x) z) i,
          V.query_lt x (natToCoinBits (V.numCoins x) z) i⟩).getD j.1 false) =
      (List.ofFn fun i : Fin k ↦
        π ⟨V.query x (natToCoinBits (V.numCoins x) z) i,
          V.query_lt x (natToCoinBits (V.numCoins x) z) i⟩) by rw [hfn]
  refine congr_arg List.ofFn (funext fun j ↦ ?_)
  let fnL := List.ofFn fun i : Fin k ↦
    π ⟨V.query x (natToCoinBits (V.numCoins x) z) i,
      V.query_lt x (natToCoinBits (V.numCoins x) z) i⟩
  have hlen_fn : fnL.length = k := List.length_ofFn
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (j.2.trans_eq hlen_fn.symm), Option.getD_some, fnL,
    List.getElem_ofFn]

/-- `pcpToMaxKCSP V` is computable in polynomial time whenever `V.numCoins x` is logarithmically
bounded. -/
theorem computableInPolyTime_pcpToMaxKCSP {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {k : ℕ}
    (V : PCPVerifier ea k) (C : ℕ)
    (hcoins : ∀ x, V.numCoins x ≤ C * Nat.log 2 (ea x).length + C) :
    ComputableInPolyTime ea (encodeMaxKCSP k) (pcpToMaxKCSP V) := by
  have hR : ComputableInPolyTime ea unaryUnit (fun x ↦ 2 ^ V.numCoins x) :=
    computableInPolyTime_two_pow_of_log_bound V.poly_numCoins C hcoins
  let enc := encodeProdList ea unaryUnit
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ natToCoinBits (V.numCoins p.1) p.2) :=
    ((pcp_pfst.comp V.poly_numCoins).prodMk pcp_psnd).comp computableInPolyTime_natToCoinBits
  have hvars : ∀ L : List (Fin k), ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ L.flatMap fun j ↦
        encodeUnaryNat (V.query p.1 (natToCoinBits (V.numCoins p.1) p.2) j)) := by
    intro L
    induction L with
    | nil => exact pcp_pconst []
    | cons j js ih =>
      have hqj := ((pcp_pfst.prodMk hw).comp (V.poly_query j)).comp
        computableInPolyTime_encodeUnaryNat
      exact (pcp_papp hqj ih).of_eq fun _ ↦ rfl
  have htt : ∀ La : List ℕ, ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ La.flatMap fun a ↦
        let ans := List.ofFn fun j : Fin k ↦ (natToCoinBits k a).getD j.1 false
        encodeUnaryNat
          (if V.accept p.1 (natToCoinBits (V.numCoins p.1) p.2) ans then 1 else 0)) := by
    intro La
    induction La with
    | nil => exact pcp_pconst []
    | cons a as ih =>
      let ans := List.ofFn fun j : Fin k ↦ (natToCoinBits k a).getD j.1 false
      have hacc := ((pcp_pfst.prodMk hw).prodMk (pcp_pconst ans)).comp V.poly_accept
      have htok : ComputableInPolyTime enc (id : List Bool → List Bool)
          (fun p ↦ encodeUnaryNat
            (if V.accept p.1 (natToCoinBits (V.numCoins p.1) p.2) ans then 1 else 0)) :=
        (ComputableInPolyTime.ite hacc (pcp_pconst (encodeUnaryNat 1))
          (pcp_pconst (encodeUnaryNat 0))).of_eq fun p ↦ by
          by_cases h : V.accept p.1 (natToCoinBits (V.numCoins p.1) p.2) ans = true <;> simp [h]
      exact (pcp_papp htok ih).of_eq fun _ ↦ rfl
  have hbody := pcp_papp (hvars (List.finRange k)) (htt (List.range (2 ^ k)))
  have hall := pcp_papp (V.poly_proofLen.comp computableInPolyTime_encodeUnaryNat)
    (hR.build_flatMap_bool hbody)
  refine pcp_of_encode_eq hall fun x ↦ ?_
  simp only [encodeMaxKCSP, pcpToMaxKCSP, List.flatMap_map]
  rfl

/-- **Exact PCP-to-Max-$k$-CSP hardness compiler**: if
`threeSATLanguage` lies in $\mathrm{PCP}_{c, s}[O(\log n), k]$, then distinguishing `MaxKCSP k`
instances with `c ≤ optValue` from those with `optValue ≤ s` is `IsPromiseNPHard`. -/
theorem isPromiseNPHard_maxKCSP_of_inLogPCP_threeSAT {k : ℕ} {c s : ℝ}
    (hSAT : InLogPCP encodeThreeSAT k c s threeSATLanguage) :
    IsPromiseNPHard (encodeMaxKCSP k)
      {I : MaxKCSP k | c ≤ I.optValue}
      {I : MaxKCSP k | I.optValue ≤ s} := by
  rcases hSAT with ⟨C, V, hcoins, hyes, hno⟩
  rw [isPromiseNPHard_iff_threeSAT_reducible]
  refine ⟨pcpToMaxKCSP V, computableInPolyTime_pcpToMaxKCSP V C hcoins, fun Φ hΦ ↦ ?_,
    fun Φ hΦ ↦ ?_⟩
  · simpa using hyes Φ hΦ
  · simpa using hno Φ hΦ

end Computability
