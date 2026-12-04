module

public import PaperLib.Computability.ProbabilisticPolynomial.BlockDisjunction
public import PaperLib.Computability.ProbabilisticPolynomial.ChainSampler

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fair-Coin-Flip De Morgan Coefficient Samplers for Thresholds and Block Disjunction

This module constructs the recursive $\mathbb{Z}/2\mathbb{Z}$ chain evaluator
`chainEvalZModTwoCircuit` and sign-free Möbius coefficient samplers for both bounded-degree
recursive threshold polynomials (`chainThresholdSamplerCircuit`) and Hamming block disjunction
(`hammingBlockDisjSamplerCircuit`), establishing polynomial gate bounds in the monomial-universe
cardinality $M$, exact multilinear coefficient recovery, and uniform fair-coin accuracy bounds.

## Main declarations

- `Computability.chainCombineStepCircuit`, `Computability.chainEvalZModTwoCircuit`,
  `Computability.size_chainEvalZModTwoCircuit_subsampleDepth_le`,
  `Computability.eval_chainEvalZModTwoCircuit`: $O((d + 1)^5)$-gate recursive De Morgan evaluator
  for `chainIntPoly` modulo $2$.
- `Computability.rsTwoDisjCombineCircuit`, `Computability.blockDisjPointEvalCircuit`,
  `Computability.decodeBlockDisjCoins`, `Computability.hammingBlockDisjSamplerCircuit`,
  `Computability.size_hammingBlockDisjSamplerCircuit_le`,
  `Computability.eval_hammingBlockDisjSamplerCircuit`,
  `Computability.card_bad_decodeBlockDisjCoins_le`: fair-coin De Morgan coefficient sampler and
  $1/3$ error bound for Hamming block disjunction.
- `Computability.degreeMonomialUniv`, `Computability.card_degreeMonomialUniv`,
  `Computability.chainThresholdSamplerCircuit`,
  `Computability.size_chainThresholdSamplerCircuit_le`,
  `Computability.eval_chainThresholdSamplerCircuit`: fair-coin De Morgan coefficient sampler for
  bounded-degree recursive threshold polynomials in $O(M^2 + M (n + 1)^5 + B (n + 1)^4)$ gates.
-/

@[expose] public section

namespace Computability

/-- Evaluates `A * ((1 - M_hi) * M_lo) + M_mid * (1 - (1 - M_hi) * M_lo)` over `ZMod 2` on `4`
Boolean wires `(A, M_mid, M_hi, M_lo)` in at most $12$ De Morgan gates. -/
def chainCombineStepCircuit : BooleanCircuit.Circuit (Fin 4) :=
  let sWire : BooleanCircuit.Circuit (Fin 4) :=
    (BooleanCircuit.Circuit.var 2).compl.inf (BooleanCircuit.Circuit.var 3)
  xorCombineCircuit
    ((BooleanCircuit.Circuit.var 0).inf sWire)
    ((BooleanCircuit.Circuit.var 1).inf sWire.compl)

/-- `chainCombineStepCircuit` has gate size at most $12$. -/
lemma size_chainCombineStepCircuit_le : chainCombineStepCircuit.size ≤ 12 := by
  simp [chainCombineStepCircuit, size_xorCombineCircuit]

private lemma bool_compl_eq_not (b : Bool) : bᶜ = !b := by
  cases b <;> rfl

private lemma zmod2ToBool_one_sub (x : ZMod 2) : zmod2ToBool (1 - x) = !zmod2ToBool x := by
  fin_cases x <;> rfl

/-- `chainCombineStepCircuit` evaluates `(a, m_mid, m_hi, m_lo)` to the exact `ZMod 2`
combination. -/
lemma eval_chainCombineStepCircuit (a m_mid m_hi m_lo : ZMod 2) :
    chainCombineStepCircuit.eval ![zmod2ToBool a, zmod2ToBool m_mid, zmod2ToBool m_hi,
        zmod2ToBool m_lo] =
      zmod2ToBool (a * ((1 - m_hi) * m_lo) + m_mid * (1 - (1 - m_hi) * m_lo)) := by
  rw [zmod2ToBool_add, zmod2ToBool_mul, zmod2ToBool_mul, zmod2ToBool_one_sub, zmod2ToBool_mul,
    zmod2ToBool_one_sub, zmod2ToBool_mul, zmod2ToBool_one_sub]
  simp [chainCombineStepCircuit, eval_xorCombineCircuit]

/-- Auxiliary input-routing and subsampling gadget feeding recursive subcalls of
`chainEvalZModTwoCircuit`. -/
def chainStepSubIn (L n : ℕ) :
    BooleanCircuit.MultiCircuit
      (Fin (subsampleNextLen n * n + chainOneHotCount L (subsampleNextLen n)) ⊕ Fin n)
      (Fin (chainOneHotCount L (subsampleNextLen n)) ⊕ Fin (subsampleNextLen n)) :=
  (BooleanCircuit.MultiCircuit.relabel fun u : Fin (chainOneHotCount L (subsampleNextLen n)) ↦
      Sum.inl (finSumFinEquiv (Sum.inr u))).pair
    ((BooleanCircuit.MultiCircuit.relabel fun q : (Fin (subsampleNextLen n) × Fin n) ⊕ Fin n ↦
        match q with
        | Sum.inl ji => Sum.inl (finSumFinEquiv (Sum.inl (finProdFinEquiv ji)))
        | Sum.inr i => Sum.inr i).comp
      (muxSubsampleCircuit n (subsampleNextLen n)))

/-- Syntactic index-cast wrapper adapting `chainStepSubIn L n` to `chainOneHotCount (L + 1) n`. -/
def subInCircuit (L n : ℕ) :
    BooleanCircuit.MultiCircuit
      (Fin (chainOneHotCount (L + 1) n) ⊕ Fin n)
      (Fin (chainOneHotCount L (subsampleNextLen n)) ⊕ Fin (subsampleNextLen n)) :=
  let hcast : subsampleNextLen n * n + chainOneHotCount L (subsampleNextLen n) =
      chainOneHotCount (L + 1) n := rfl
  (chainStepSubIn L n).mapInput (Sum.map (Fin.cast hcast) id)

@[simp] lemma size_subInCircuit (L n : ℕ) :
    (subInCircuit L n).size = (muxSubsampleCircuit n (subsampleNextLen n)).size := by
  simp only [subInCircuit, chainStepSubIn, BooleanCircuit.MultiCircuit.size_mapInput,
    BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_relabel, zero_add]

/-- `subInCircuit L n` forwards the remaining level-`L` one-hot chain bits and projects `z` along
the one-hot step coordinate map `π`. -/
lemma eval_subInCircuit (L n : ℕ) (π : Fin (subsampleNextLen n) → Fin n)
    (oneHot : Fin (chainOneHotCount (L + 1) n) → Bool)
    (he : ∀ (j : Fin (subsampleNextLen n)) (i : Fin n),
      oneHot (finSumFinEquiv (Sum.inl (finProdFinEquiv (j, i)))) = decide (π j = i))
    (z : Fin n → Bool) :
    (subInCircuit L n).eval (Sum.elim oneHot z) =
      Sum.elim (fun u ↦ oneHot (finSumFinEquiv (Sum.inr u))) (z ∘ π) := by
  have hcast : subsampleNextLen n * n + chainOneHotCount L (subsampleNextLen n) =
      chainOneHotCount (L + 1) n := rfl
  let e' : Fin (subsampleNextLen n * n + chainOneHotCount L (subsampleNextLen n)) → Bool :=
    fun idx ↦ oneHot (Fin.cast hcast idx)
  have hinp : (Sum.elim oneHot z ∘ Sum.map (Fin.cast hcast) id) = Sum.elim e' z := by
    ext x; cases x <;> rfl
  have he' : ∀ (j : Fin (subsampleNextLen n)) (i : Fin n),
      e' (finSumFinEquiv (Sum.inl (finProdFinEquiv (j, i)))) = decide (π j = i) := he
  ext q
  rw [subInCircuit, BooleanCircuit.MultiCircuit.eval_mapInput, hinp]
  cases q with
  | inl u =>
    simp only [chainStepSubIn, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
      BooleanCircuit.MultiCircuit.eval_relabel, Function.comp_apply]
    rfl
  | inr j =>
    rw [chainStepSubIn, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inr,
      BooleanCircuit.MultiCircuit.eval_comp, Sum.elim_inr]
    have hproj : ((BooleanCircuit.MultiCircuit.relabel
        (α := Fin (subsampleNextLen n * n + chainOneHotCount L (subsampleNextLen n)) ⊕ Fin n)
        fun q : (Fin (subsampleNextLen n) × Fin n) ⊕ Fin n ↦
          match q with
          | Sum.inl ji => Sum.inl (finSumFinEquiv (Sum.inl (finProdFinEquiv ji)))
          | Sum.inr i => Sum.inr i).eval (Sum.elim e' z)) =
        Sum.elim (fun ji ↦ e' (finSumFinEquiv (Sum.inl (finProdFinEquiv ji)))) z := by
      ext r; cases r <;> simp [BooleanCircuit.MultiCircuit.eval_relabel]
    rw [hproj]
    exact eval_muxSubsampleCircuit π _ he' z j

/-- Recursive De Morgan circuit evaluating `chainIntPoly L n θ δ ω` modulo $2$ at any vector
`z : Fin n → Bool`, given the one-hot encoding of `ω`. -/
noncomputable def chainEvalZModTwoCircuit :
    (L n : ℕ) → ℝ → ℝ →
    BooleanCircuit.Circuit (Fin (chainOneHotCount L n) ⊕ Fin n)
  | 0, n, θ, δ =>
    let P₀ := MvPolynomial.map (Int.castRingHom (ZMod 2)) (chainIntPoly 0 n θ δ ())
    (weightFuncCircuit n (fun w ↦ zmod2ToBool (evalCube P₀ (prefixBoolVec n w)))).mapInput
      fun i : Fin n ↦ Sum.inr i
  | L + 1, n, θ, δ =>
    let A_poly := MvPolynomial.map (Int.castRingHom (ZMod 2))
      (localThresholdPoly n θ (chainLocalWindow δ n))
    let circA : BooleanCircuit.Circuit (Fin (chainOneHotCount (L + 1) n) ⊕ Fin n) :=
      (weightFuncCircuit n (fun w ↦ zmod2ToBool (evalCube A_poly (prefixBoolVec n w)))).mapInput
        fun i : Fin n ↦ Sum.inr i
    let cMid := ((subInCircuit L n).comp
      (BooleanCircuit.MultiCircuit.ofCircuit
        (chainEvalZModTwoCircuit L (subsampleNextLen n) θ (δ / 4)))).toCircuit ()
    let cHi := ((subInCircuit L n).comp
      (BooleanCircuit.MultiCircuit.ofCircuit
        (chainEvalZModTwoCircuit L (subsampleNextLen n)
          (θ + chainStepRadius δ n) (δ / 4)))).toCircuit ()
    let cLo := ((subInCircuit L n).comp
      (BooleanCircuit.MultiCircuit.ofCircuit
        (chainEvalZModTwoCircuit L (subsampleNextLen n)
          (θ - chainStepRadius δ n) (δ / 4)))).toCircuit ()
    ((BooleanCircuit.MultiCircuit.ofCircuitFamily ![circA, cMid, cHi, cLo]).comp
      (BooleanCircuit.MultiCircuit.ofCircuit chainCombineStepCircuit)).toCircuit ()

/-- `chainEvalZModTwoCircuit L n θ δ` has gate size at most $35 (L + 1) 3^L (n + 1)^2$. -/
lemma size_chainEvalZModTwoCircuit_le :
    (L n : ℕ) → (θ δ : ℝ) →
    (chainEvalZModTwoCircuit L n θ δ).size ≤ 35 * (L + 1) * 3 ^ L * (n + 1) ^ 2
  | 0, n, θ, δ => by
    simp only [chainEvalZModTwoCircuit, BooleanCircuit.Circuit.size_mapInput, pow_zero, mul_one,
      Nat.zero_add]
    have hw := size_weightFuncCircuit_le n
      (fun w ↦ zmod2ToBool (evalCube
        (MvPolynomial.map (Int.castRingHom (ZMod 2)) (chainIntPoly 0 n θ δ ()))
        (prefixBoolVec n w)))
    nlinarith
  | L + 1, n, θ, δ => by
    let m := subsampleNextLen n
    let s := chainStepRadius δ n
    simp only [chainEvalZModTwoCircuit, BooleanCircuit.MultiCircuit.size_toCircuit,
      BooleanCircuit.MultiCircuit.size_comp, BooleanCircuit.MultiCircuit.size_ofCircuit,
      BooleanCircuit.MultiCircuit.size_ofCircuitFamily, Fin.sum_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      BooleanCircuit.MultiCircuit.size_toCircuit, BooleanCircuit.MultiCircuit.size_comp,
      BooleanCircuit.MultiCircuit.size_ofCircuit, size_subInCircuit,
      BooleanCircuit.Circuit.size_mapInput]
    have hcomb := size_chainCombineStepCircuit_le
    have hA := size_weightFuncCircuit_le n
      (fun w ↦ zmod2ToBool (evalCube
        (MvPolynomial.map (Int.castRingHom (ZMod 2))
          (localThresholdPoly n θ (chainLocalWindow δ n))) (prefixBoolVec n w)))
    have hmux := size_muxSubsampleCircuit_le n m
    have hmid := size_chainEvalZModTwoCircuit_le L m θ (δ / 4)
    have hhi := size_chainEvalZModTwoCircuit_le L m (θ + s) (δ / 4)
    have hlo := size_chainEvalZModTwoCircuit_le L m (θ - s) (δ / 4)
    have hm_le : m ≤ n := subsampleNextLen_le_self n
    have hm_sq : (m + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_succ hm_le) 2
    have hmn_le : m * n ≤ (n + 1) ^ 2 := by nlinarith
    have hn1_pos : 1 ≤ (n + 1) ^ 2 := by nlinarith
    have hpow_pos : 1 ≤ 3 ^ (L + 1) := Nat.one_le_pow (L + 1) 3 (by norm_num)
    have hpow_succ : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
    rw [hpow_succ] at hpow_pos ⊢
    have hrec_le : 35 * (L + 1) * 3 ^ L * (m + 1) ^ 2 ≤ 35 * (L + 1) * 3 ^ L * (n + 1) ^ 2 :=
      Nat.mul_le_mul_left _ hm_sq
    nlinarith

/-- Polynomial growth bounds on `subsampleDepth d` and $3^{\mathrm{subsampleDepth}(d)}$. -/
lemma subsampleDepth_le_self_and_three_pow_le (d : ℕ) :
    subsampleDepth d ≤ d ∧ 3 ^ (subsampleDepth d) ≤ (d + 1) ^ 2 := by
  have hlog := subsampleDepth_le_log_two d
  have hle_d : subsampleDepth d ≤ d := hlog.trans (Nat.log_le_self 2 d)
  refine ⟨hle_d, ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    have h0 : subsampleDepth 0 = 0 := Nat.eq_zero_of_le_zero hle_d
    rw [h0]; norm_num
  · have hpow2 : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 hd0
    calc 3 ^ subsampleDepth d
        ≤ 4 ^ subsampleDepth d := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 4 ^ Nat.log 2 d := Nat.pow_le_pow_right (by norm_num) hlog
      _ = (2 ^ Nat.log 2 d) ^ 2 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2]
      _ ≤ d ^ 2 := Nat.pow_le_pow_left hpow2 2
      _ ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ d) 2

/-- At depth `subsampleDepth d`, `chainEvalZModTwoCircuit` uses at most $35 (d + 1)^5$ gates. -/
lemma size_chainEvalZModTwoCircuit_subsampleDepth_le (d : ℕ) (θ δ : ℝ) :
    (chainEvalZModTwoCircuit (subsampleDepth d) d θ δ).size ≤ 35 * (d + 1) ^ 5 := by
  rcases subsampleDepth_le_self_and_three_pow_le d with ⟨hL_le, hpow_le⟩
  have hbase := size_chainEvalZModTwoCircuit_le (subsampleDepth d) d θ δ
  have hprod : (subsampleDepth d + 1) * 3 ^ (subsampleDepth d) ≤ (d + 1) ^ 3 := by
    calc (subsampleDepth d + 1) * 3 ^ (subsampleDepth d)
        ≤ (d + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (Nat.succ_le_succ hL_le) hpow_le
      _ = (d + 1) ^ 3 := by ring
  calc (chainEvalZModTwoCircuit (subsampleDepth d) d θ δ).size
      ≤ 35 * (subsampleDepth d + 1) * 3 ^ (subsampleDepth d) * (d + 1) ^ 2 := hbase
    _ = 35 * ((subsampleDepth d + 1) * 3 ^ (subsampleDepth d)) * (d + 1) ^ 2 := by ring
    _ ≤ 35 * (d + 1) ^ 3 * (d + 1) ^ 2 :=
        Nat.mul_le_mul_right ((d + 1) ^ 2) (Nat.mul_le_mul_left 35 hprod)
    _ = 35 * (d + 1) ^ 5 := by ring

/-- When `oneHot` is the valid one-hot encoding of `ω : ChainSpace L n`, `chainEvalZModTwoCircuit`
evaluates at `Sum.elim oneHot z` to `chainIntPoly L n θ δ ω` modulo $2$ at `z`. -/
lemma eval_chainEvalZModTwoCircuit :
    (L n : ℕ) → (θ δ : ℝ) → (ω : ChainSpace L n) →
    (oneHot : Fin (chainOneHotCount L n) → Bool) →
    IsChainOneHot L n ω oneHot → (z : Fin n → Bool) →
    (chainEvalZModTwoCircuit L n θ δ).eval (Sum.elim oneHot z) =
      zmod2ToBool (evalCube
        (MvPolynomial.map (Int.castRingHom (ZMod 2)) (chainIntPoly L n θ δ ω)) z)
  | 0, n, θ, δ, ω, oneHot, _, z => by
    cases ω
    simp only [chainEvalZModTwoCircuit, BooleanCircuit.Circuit.eval_mapInput,
      eval_weightFuncCircuit]
    congr 1
    rw [evalCube_map, evalCube_map, chainIntPoly_zero]
    congr 1
    exact evalCube_weightIntervalPoly_congr_weight ℤ (-1) (n + 1) _
      (hammingWeight_prefixBoolVec n _)
  | L + 1, n, θ, δ, (π, ω_rest), oneHot, ⟨hone_step, hone_rest⟩, z => by
    let oneHot_rest : Fin (chainOneHotCount L (subsampleNextLen n)) → Bool :=
      fun u ↦ oneHot (finSumFinEquiv (Sum.inr u))
    have hsubIn_eval :
        (subInCircuit L n).eval (Sum.elim oneHot z) = Sum.elim oneHot_rest (z ∘ π) :=
      eval_subInCircuit L n π oneHot hone_step z
    have hih_mid := eval_chainEvalZModTwoCircuit L (subsampleNextLen n) θ (δ / 4)
      ω_rest oneHot_rest hone_rest (z ∘ π)
    have hih_hi := eval_chainEvalZModTwoCircuit L (subsampleNextLen n)
      (θ + chainStepRadius δ n) (δ / 4) ω_rest oneHot_rest hone_rest (z ∘ π)
    have hih_lo := eval_chainEvalZModTwoCircuit L (subsampleNextLen n)
      (θ - chainStepRadius δ n) (δ / 4) ω_rest oneHot_rest hone_rest (z ∘ π)
    have hA_eval :
        ((weightFuncCircuit n (fun w ↦ zmod2ToBool (evalCube
          (MvPolynomial.map (Int.castRingHom (ZMod 2))
            (localThresholdPoly n θ (chainLocalWindow δ n))) (prefixBoolVec n w)))).mapInput
            fun i : Fin n ↦ (Sum.inr i : Fin (chainOneHotCount (L + 1) n) ⊕ Fin n)).eval
          (Sum.elim oneHot z) =
        zmod2ToBool (evalCube (MvPolynomial.map (Int.castRingHom (ZMod 2))
          (localThresholdPoly n θ (chainLocalWindow δ n))) z) := by
      simp only [BooleanCircuit.Circuit.eval_mapInput, eval_weightFuncCircuit]
      congr 1
      rw [evalCube_map, evalCube_map]
      congr 1
      exact evalCube_localThresholdPoly_congr_weight θ (chainLocalWindow δ n)
        (hammingWeight_prefixBoolVec n _)
    simp only [chainEvalZModTwoCircuit, BooleanCircuit.MultiCircuit.eval_toCircuit,
      BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_ofCircuit]
    have hvec : (BooleanCircuit.MultiCircuit.ofCircuitFamily
        ![(weightFuncCircuit n (fun w ↦ zmod2ToBool (evalCube
            (MvPolynomial.map (Int.castRingHom (ZMod 2))
              (localThresholdPoly n θ (chainLocalWindow δ n))) (prefixBoolVec n w)))).mapInput
              fun i : Fin n ↦ Sum.inr i,
          ((subInCircuit L n).comp
            (BooleanCircuit.MultiCircuit.ofCircuit
              (chainEvalZModTwoCircuit L (subsampleNextLen n) θ (δ / 4)))).toCircuit (),
          ((subInCircuit L n).comp
            (BooleanCircuit.MultiCircuit.ofCircuit
              (chainEvalZModTwoCircuit L (subsampleNextLen n)
                (θ + chainStepRadius δ n) (δ / 4)))).toCircuit (),
          ((subInCircuit L n).comp
            (BooleanCircuit.MultiCircuit.ofCircuit
              (chainEvalZModTwoCircuit L (subsampleNextLen n)
                (θ - chainStepRadius δ n) (δ / 4)))).toCircuit ()]).eval
        (Sum.elim oneHot z) =
      ![zmod2ToBool (evalCube (MvPolynomial.map (Int.castRingHom (ZMod 2))
          (localThresholdPoly n θ (chainLocalWindow δ n))) z),
        zmod2ToBool (evalCube (MvPolynomial.map (Int.castRingHom (ZMod 2))
          (chainIntPoly L (subsampleNextLen n) θ (δ / 4) ω_rest)) (z ∘ π)),
        zmod2ToBool (evalCube (MvPolynomial.map (Int.castRingHom (ZMod 2))
          (chainIntPoly L (subsampleNextLen n) (θ + chainStepRadius δ n) (δ / 4) ω_rest)) (z ∘ π)),
        zmod2ToBool (evalCube (MvPolynomial.map (Int.castRingHom (ZMod 2))
          (chainIntPoly L (subsampleNextLen n)
            (θ - chainStepRadius δ n) (δ / 4) ω_rest)) (z ∘ π))] := by
      ext idx
      fin_cases idx
      · simpa using hA_eval
      · simp [BooleanCircuit.MultiCircuit.eval_toCircuit, BooleanCircuit.MultiCircuit.eval_comp,
          hsubIn_eval, hih_mid]
      · simp [BooleanCircuit.MultiCircuit.eval_toCircuit, BooleanCircuit.MultiCircuit.eval_comp,
          hsubIn_eval, hih_hi]
      · simp [BooleanCircuit.MultiCircuit.eval_toCircuit, BooleanCircuit.MultiCircuit.eval_comp,
          hsubIn_eval, hih_lo]
    rw [hvec, eval_chainCombineStepCircuit]
    congr 1
    rw [chainIntPoly_succ]
    simp [evalCube_map, evalCube_add, evalCube_mul, evalCube_sub, evalCube_one, evalCube_rename]

/-! ### Point Evaluation and Möbius Coefficient Sampler for `hammingBlockDisjSample` -/

/-- Two-round random-subset parity disjunction combiner circuit on $s_1 s_2$ pair bits. -/
def rsTwoDisjCombineCircuit (s₁ s₂ : ℕ) :
    BooleanCircuit.Circuit (Fin (2 * (s₁ * s₂)) ⊕ Fin (s₁ * s₂)) :=
  let P := s₁ * s₂
  let dotBranch (r : Fin 2) : BooleanCircuit.Circuit (Fin (2 * P) ⊕ Fin P) :=
    ((BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin P ↦
        (BooleanCircuit.Circuit.var (Sum.inl (finProdFinEquiv (r, idx)))).inf
          (BooleanCircuit.Circuit.var (Sum.inr idx))).comp
      (BooleanCircuit.MultiCircuit.ofCircuit
        (zmodTwoDotCircuit (fun _ : Fin P ↦ (1 : ZMod 2))))).toCircuit ()
  (dotBranch 0).sup (dotBranch 1)

private lemma size_rsTwoDisjCombineCircuit_le (s₁ s₂ : ℕ) :
    (rsTwoDisjCombineCircuit s₁ s₂).size ≤ 10 * s₁ * s₂ + 1 := by
  simp only [rsTwoDisjCombineCircuit, BooleanCircuit.Circuit.size_sup,
    BooleanCircuit.MultiCircuit.size_toCircuit, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_ofCircuit, BooleanCircuit.MultiCircuit.size_ofCircuitFamily,
    BooleanCircuit.Circuit.size_inf, BooleanCircuit.Circuit.size_var, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hd := size_zmodTwoDotCircuit_le (fun _ : Fin (s₁ * s₂) ↦ (1 : ZMod 2))
  nlinarith

private lemma eval_rsTwoDisjCombineCircuit (s₁ s₂ : ℕ)
    (c₂ : Fin (2 * (s₁ * s₂)) → Bool) (v : Fin s₁ × Fin s₂ → ZMod 2) :
    (rsTwoDisjCombineCircuit s₁ s₂).eval
        (Sum.elim c₂ (fun idx ↦ zmod2ToBool (v (finProdFinEquiv.symm idx)))) =
      zmod2ToBool (1 - ∏ r : Fin 2,
        (1 - ∑ ij : Fin s₁ × Fin s₂,
          if c₂ (finProdFinEquiv (r, finProdFinEquiv ij)) then v ij else 0)) := by
  have hbranch : ∀ r : Fin 2,
      (((BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (s₁ * s₂) ↦
          (BooleanCircuit.Circuit.var (Sum.inl (finProdFinEquiv (r, idx)))).inf
            (BooleanCircuit.Circuit.var (Sum.inr idx))).comp
        (BooleanCircuit.MultiCircuit.ofCircuit
          (zmodTwoDotCircuit (fun _ : Fin (s₁ * s₂) ↦ (1 : ZMod 2))))).toCircuit ()).eval
        (Sum.elim c₂ (fun idx ↦ zmod2ToBool (v (finProdFinEquiv.symm idx)))) =
      zmod2ToBool (∑ ij : Fin s₁ × Fin s₂,
        if c₂ (finProdFinEquiv (r, finProdFinEquiv ij)) then v ij else 0) := by
    intro r
    rw [BooleanCircuit.MultiCircuit.eval_toCircuit, BooleanCircuit.MultiCircuit.eval_comp,
      BooleanCircuit.MultiCircuit.eval_ofCircuit, eval_zmodTwoDotCircuit]
    congr 1
    rw [← Fintype.sum_equiv (finProdFinEquiv (m := s₁) (n := s₂)).symm _
      (fun ij ↦ if c₂ (finProdFinEquiv (r, finProdFinEquiv ij)) then v ij else 0)
      (fun idx ↦ ?_)]
    simp only [BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, BooleanCircuit.Circuit.eval_inf,
      BooleanCircuit.Circuit.eval_var, Sum.elim_inl, Sum.elim_inr, one_mul,
      finProdFinEquiv.apply_symm_apply]
    cases hc : c₂ (finProdFinEquiv (r, idx))
    · simp
    · simp [boolBit_zmod2ToBool]
  simp only [rsTwoDisjCombineCircuit, BooleanCircuit.Circuit.eval_sup, hbranch 0, hbranch 1]
  rw [Fin.prod_univ_two]
  have hor : ∀ s₀ s₁ : ZMod 2,
      (zmod2ToBool s₀ || zmod2ToBool s₁) = zmod2ToBool (1 - (1 - s₀) * (1 - s₁)) := by
    intro s₀ s₁; fin_cases s₀ <;> fin_cases s₁ <;> rfl
  exact hor _ _

/-- Evaluates `hammingBlockDisjSample s₁ s₂ d k (ω₁, ω₂)` modulo $2$ at a fixed constant point
`z₀ : BlockVar s₁ s₂ d → Bool`, given the one-hot chain wires and subset-mask coin bits. -/
noncomputable def blockDisjPointEvalCircuit (s₁ s₂ d k : ℕ) (z₀ : BlockVar s₁ s₂ d → Bool) :
    BooleanCircuit.Circuit
      (Fin (chainOneHotCount (subsampleDepth d) d) ⊕ Fin (2 * (s₁ * s₂))) :=
  let H := chainOneHotCount (subsampleDepth d) d
  let P := s₁ * s₂
  let pairBit (idx : Fin P) : BooleanCircuit.Circuit (Fin H ⊕ Fin (2 * P)) :=
    let ij := finProdFinEquiv.symm idx
    let w_ij : Fin d → Bool := fun u ↦ xor (z₀ (Sum.inl (ij.1, u))) (z₀ (Sum.inr (ij.2, u)))
    if d ≤ k then
      BooleanCircuit.Circuit.const true
    else
      ((((BooleanCircuit.MultiCircuit.relabel fun u : Fin H ↦
              (Sum.inl u : Fin H ⊕ Fin (2 * P))).pair
            (BooleanCircuit.MultiCircuit.constBool w_ij)).comp
          (BooleanCircuit.MultiCircuit.ofCircuit
            (chainEvalZModTwoCircuit (subsampleDepth d) d ((k + 1 : ℝ) / (d : ℝ))
              (blockDisjDelta s₁ s₂)))).toCircuit ()).compl
  (((BooleanCircuit.MultiCircuit.relabel fun u : Fin (2 * P) ↦
        (Sum.inr u : Fin H ⊕ Fin (2 * P))).pair
      (BooleanCircuit.MultiCircuit.ofCircuitFamily pairBit)).comp
    (BooleanCircuit.MultiCircuit.ofCircuit (rsTwoDisjCombineCircuit s₁ s₂))).toCircuit ()

/-- `blockDisjPointEvalCircuit s₁ s₂ d k z₀` uses at most $46 (s_1 s_2 + 1) (d + 1)^5$ gates. -/
lemma size_blockDisjPointEvalCircuit_le (s₁ s₂ d k : ℕ) (z₀ : BlockVar s₁ s₂ d → Bool) :
    (blockDisjPointEvalCircuit s₁ s₂ d k z₀).size ≤ 46 * (s₁ * s₂ + 1) * (d + 1) ^ 5 := by
  simp only [blockDisjPointEvalCircuit, BooleanCircuit.MultiCircuit.size_toCircuit,
    BooleanCircuit.MultiCircuit.size_comp, BooleanCircuit.MultiCircuit.size_ofCircuit,
    BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_relabel,
    BooleanCircuit.MultiCircuit.size_ofCircuitFamily, zero_add]
  have hrs := size_rsTwoDisjCombineCircuit_le s₁ s₂
  have hd5 : 1 ≤ (d + 1) ^ 5 := Nat.one_le_pow 5 (d + 1) (Nat.succ_pos d)
  have hpair_each : ∀ idx : Fin (s₁ * s₂),
      (if d ≤ k then (BooleanCircuit.Circuit.const true :
          BooleanCircuit.Circuit
            (Fin (chainOneHotCount (subsampleDepth d) d) ⊕ Fin (2 * (s₁ * s₂))))
       else
        ((((BooleanCircuit.MultiCircuit.relabel fun u ↦ Sum.inl u).pair
            (BooleanCircuit.MultiCircuit.constBool fun u ↦
              xor (z₀ (Sum.inl ((finProdFinEquiv.symm idx).1, u)))
                (z₀ (Sum.inr ((finProdFinEquiv.symm idx).2, u))))).comp
          (BooleanCircuit.MultiCircuit.ofCircuit
            (chainEvalZModTwoCircuit (subsampleDepth d) d ((k + 1 : ℝ) / (d : ℝ))
              (blockDisjDelta s₁ s₂)))).toCircuit ()).compl).size ≤
        35 * (d + 1) ^ 5 + 1 := by
    intro idx
    split_ifs with hdk
    · simp
    · simp only [BooleanCircuit.Circuit.size_compl, BooleanCircuit.MultiCircuit.size_toCircuit,
        BooleanCircuit.MultiCircuit.size_comp, BooleanCircuit.MultiCircuit.size_ofCircuit,
        BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_relabel,
        BooleanCircuit.MultiCircuit.size_constBool, zero_add, add_zero]
      exact Nat.succ_le_succ (size_chainEvalZModTwoCircuit_subsampleDepth_le d _ _)
  have hsum : (∑ idx : Fin (s₁ * s₂), _) ≤ (s₁ * s₂) * (35 * (d + 1) ^ 5 + 1) :=
    (Finset.sum_le_sum fun idx _ ↦ hpair_each idx).trans_eq (by simp)
  nlinarith

/-- Correctness of `blockDisjPointEvalCircuit` at any fixed hypercube point `z₀`. -/
lemma eval_blockDisjPointEvalCircuit (s₁ s₂ d k : ℕ) (z₀ : BlockVar s₁ s₂ d → Bool)
    (ω₁ : ChainSpace (subsampleDepth d) d)
    (oneHot : Fin (chainOneHotCount (subsampleDepth d) d) → Bool)
    (hone : IsChainOneHot (subsampleDepth d) d ω₁ oneHot)
    (c₂ : Fin (2 * (s₁ * s₂)) → Bool) :
    (blockDisjPointEvalCircuit s₁ s₂ d k z₀).eval (Sum.elim oneHot c₂) =
      zmod2ToBool (evalCube (hammingBlockDisjSample s₁ s₂ d k
        (ω₁, fun r ij ↦ c₂ (finProdFinEquiv (r, finProdFinEquiv ij)))) z₀) := by
  let P_ij : Fin s₁ × Fin s₂ → MvPolynomial (BlockVar s₁ s₂ d) (ZMod 2) := fun ij ↦
    MvPolynomial.aeval (xorPairSubst s₁ s₂ d ij.1 ij.2) (hammingPairBasePoly s₁ s₂ d k ω₁)
  let v : Fin s₁ × Fin s₂ → ZMod 2 := fun ij ↦ evalCube (P_ij ij) z₀
  rw [blockDisjPointEvalCircuit, BooleanCircuit.MultiCircuit.eval_toCircuit,
    BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_ofCircuit]
  have hinput :
      ((BooleanCircuit.MultiCircuit.relabel fun u : Fin (2 * (s₁ * s₂)) ↦
          (Sum.inr u : Fin (chainOneHotCount (subsampleDepth d) d) ⊕ Fin (2 * (s₁ * s₂)))).pair
        (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (s₁ * s₂) ↦
          let ij := finProdFinEquiv.symm idx
          let w_ij : Fin d → Bool := fun u ↦ xor (z₀ (Sum.inl (ij.1, u))) (z₀ (Sum.inr (ij.2, u)))
          if d ≤ k then BooleanCircuit.Circuit.const true
          else
            ((((BooleanCircuit.MultiCircuit.relabel fun u ↦ Sum.inl u).pair
                (BooleanCircuit.MultiCircuit.constBool w_ij)).comp
              (BooleanCircuit.MultiCircuit.ofCircuit
                (chainEvalZModTwoCircuit (subsampleDepth d) d ((k + 1 : ℝ) / (d : ℝ))
                  (blockDisjDelta s₁ s₂)))).toCircuit ()).compl)).eval
        (Sum.elim oneHot c₂) =
      Sum.elim c₂ (fun idx ↦ zmod2ToBool (v (finProdFinEquiv.symm idx))) := by
    ext q
    cases q with
    | inl u =>
      simp [BooleanCircuit.MultiCircuit.eval_pair, BooleanCircuit.MultiCircuit.eval_relabel]
    | inr idx =>
      simp only [BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inr,
        BooleanCircuit.MultiCircuit.eval_ofCircuitFamily]
      let ij := finProdFinEquiv.symm idx
      let w_ij : Fin d → Bool := fun u ↦ xor (z₀ (Sum.inl (ij.1, u))) (z₀ (Sum.inr (ij.2, u)))
      have hv_eq : v ij = evalCube (hammingPairBasePoly s₁ s₂ d k ω₁) w_ij :=
        evalCube_aeval_xorPairSubst ij.1 ij.2 _ z₀
      dsimp only [ij] at hv_eq ⊢
      rw [hv_eq, hammingPairBasePoly_def]
      split_ifs with hdk
      · simp
      · simp only [BooleanCircuit.Circuit.eval_compl, BooleanCircuit.MultiCircuit.eval_toCircuit,
          BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_ofCircuit]
        have hproj :
            ((BooleanCircuit.MultiCircuit.relabel
                fun u : Fin (chainOneHotCount (subsampleDepth d) d) ↦
                (Sum.inl u :
                  Fin (chainOneHotCount (subsampleDepth d) d) ⊕ Fin (2 * (s₁ * s₂)))).pair
              (BooleanCircuit.MultiCircuit.constBool w_ij)).eval (Sum.elim oneHot c₂) =
            Sum.elim oneHot w_ij := by
          ext r; cases r <;>
            simp [BooleanCircuit.MultiCircuit.eval_pair,
              BooleanCircuit.MultiCircuit.eval_relabel,
              BooleanCircuit.MultiCircuit.eval_constBool]
        rw [hproj, eval_chainEvalZModTwoCircuit (subsampleDepth d) d _ _ ω₁ oneHot hone w_ij,
          bool_compl_eq_not, evalCube_sub, evalCube_one, zmod2ToBool_one_sub]
  rw [hinput, eval_rsTwoDisjCombineCircuit s₁ s₂ c₂ v]
  congr 1
  rw [hammingBlockDisjSample_def, evalCube_multilinPoly, zmodTwoDisjPoly_def]
  rw [evalCube_sub, evalCube_one, evalCube_finset_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [evalCube_sub, evalCube_one, evalCube_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  by_cases h : c₂ (finProdFinEquiv (r, finProdFinEquiv ij)) <;> simp [h, v, P_ij]

/-- Total fair coin bits consumed by `hammingBlockDisjSamplerCircuit s₁ s₂ d k`. -/
abbrev blockDisjCoinBits (s₁ s₂ d : ℕ) : ℕ :=
  chainCoinCount (subsampleDepth d) d (3 * d + 10) + 2 * (s₁ * s₂)

/-- `blockDisjCoinBits s₁ s₂ d` uses at most $13 (d + 1)^3 + 2 s_1 s_2$ fair coin bits. -/
lemma blockDisjCoinBits_le (s₁ s₂ d : ℕ) :
    blockDisjCoinBits s₁ s₂ d ≤ 13 * (d + 1) ^ 3 + 2 * s₁ * s₂ := by
  dsimp only [blockDisjCoinBits]
  have hc := chainCoinCount_le (subsampleDepth d) d (3 * d + 10)
  have hL := (subsampleDepth_le_self_and_three_pow_le d).1
  have hprod : subsampleDepth d * d * (3 * d + 10) ≤ 13 * (d + 1) ^ 3 := by
    have h1 : subsampleDepth d * d ≤ d * d := Nat.mul_le_mul_right d hL
    have h2 : 3 * d + 10 ≤ 13 * (d + 1) := by omega
    calc subsampleDepth d * d * (3 * d + 10)
        ≤ (d * d) * (13 * (d + 1)) := Nat.mul_le_mul h1 h2
      _ ≤ (d + 1) ^ 2 * (13 * (d + 1)) :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = 13 * (d + 1) ^ 3 := by ring
  nlinarith

/-- Decodes `blockDisjCoinBits s₁ s₂ d` fair coin bits into a sample point
`(ω₁, ω₂) : ChainSpace (subsampleDepth d) d × (Fin 2 → Fin s₁ × Fin s₂ → Bool)`. -/
def decodeBlockDisjCoins (s₁ s₂ d : ℕ)
    (c : Fin (blockDisjCoinBits s₁ s₂ d) → Bool) :
    ChainSpace (subsampleDepth d) d × (Fin 2 → Fin s₁ × Fin s₂ → Bool) :=
  (decodeChainCoins (subsampleDepth d) d (3 * d + 10)
    (fun u ↦ c (finSumFinEquiv (Sum.inl u))),
   fun r ij ↦ c (finSumFinEquiv (Sum.inr (finProdFinEquiv (r, finProdFinEquiv ij)))))

/-- Fair-coin-flip De Morgan circuit outputting the multilinear $\mathbb{Z}/2\mathbb{Z}$ coefficient
vector of `hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c)` indexed by an
enumeration `eU : Fin M ≃ blockDisjMonomialUniv s₁ s₂ d (blockDisjBaseDeg s₁ s₂ d)`. -/
noncomputable def hammingBlockDisjSamplerCircuit (s₁ s₂ d k : ℕ) {M : ℕ}
    (eU : Fin M ≃ blockDisjMonomialUniv s₁ s₂ d (blockDisjBaseDeg s₁ s₂ d)) :
    BooleanCircuit.MultiCircuit (Fin (blockDisjCoinBits s₁ s₂ d)) (Fin M) :=
  let coinPrep : BooleanCircuit.MultiCircuit (Fin (blockDisjCoinBits s₁ s₂ d))
      (Fin (chainOneHotCount (subsampleDepth d) d) ⊕ Fin (2 * (s₁ * s₂))) :=
    ((chainCoinOneHotCircuit (subsampleDepth d) d (3 * d + 10)).mapInput
        fun u ↦ finSumFinEquiv (Sum.inl u)).pair
      (BooleanCircuit.MultiCircuit.relabel fun u ↦ finSumFinEquiv (Sum.inr u))
  let pointBatch : BooleanCircuit.MultiCircuit
      (Fin (chainOneHotCount (subsampleDepth d) d) ⊕ Fin (2 * (s₁ * s₂))) (Fin M) :=
    BooleanCircuit.MultiCircuit.ofCircuitFamily fun u : Fin M ↦
      blockDisjPointEvalCircuit s₁ s₂ d k (fun v ↦ decide (v ∈ (eU u).1))
  let mobiusMat : Matrix (Fin M) (Fin M) (ZMod 2) :=
    Matrix.of fun u v ↦ if (eU v).1 ⊆ (eU u).1 then 1 else 0
  (coinPrep.comp pointBatch).comp (zmodTwoLinearCircuit mobiusMat)

/-- `hammingBlockDisjSamplerCircuit s₁ s₂ d k eU` has gate size at most
$4 M^2 + 46 M (s_1 s_2 + 1) (d + 1)^5 + 156 (d + 1)^5$. -/
theorem size_hammingBlockDisjSamplerCircuit_le (s₁ s₂ d k : ℕ) {M : ℕ}
    (eU : Fin M ≃ blockDisjMonomialUniv s₁ s₂ d (blockDisjBaseDeg s₁ s₂ d)) :
    (hammingBlockDisjSamplerCircuit s₁ s₂ d k eU).size ≤
      4 * M ^ 2 + 46 * M * (s₁ * s₂ + 1) * (d + 1) ^ 5 + 156 * (d + 1) ^ 5 := by
  dsimp only [hammingBlockDisjSamplerCircuit, blockDisjCoinBits]
  simp only [BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_ofCircuitFamily, BooleanCircuit.MultiCircuit.size_pair,
    BooleanCircuit.MultiCircuit.size_mapInput, BooleanCircuit.MultiCircuit.size_relabel, add_zero]
  have hlin := size_zmodTwoLinearCircuit_le (Matrix.of fun (u v : Fin M) ↦
    if (eU v).1 ⊆ (eU u).1 then (1 : ZMod 2) else 0)
  have hpts : (∑ u : Fin M,
      (blockDisjPointEvalCircuit s₁ s₂ d k (fun v ↦ decide (v ∈ (eU u).1))).size) ≤
      M * (46 * (s₁ * s₂ + 1) * (d + 1) ^ 5) :=
    (Finset.sum_le_sum fun u _ ↦ size_blockDisjPointEvalCircuit_le s₁ s₂ d k _).trans_eq (by simp)
  have hcoin := size_chainCoinOneHotCircuit_le (subsampleDepth d) d (3 * d + 10)
  have hL := (subsampleDepth_le_self_and_three_pow_le d).1
  have hcoin_d5 : 12 * subsampleDepth d * (3 * d + 10) * d ^ 3 ≤ 156 * (d + 1) ^ 5 := by
    have h1 : subsampleDepth d * d ^ 3 ≤ (d + 1) ^ 4 := by
      calc subsampleDepth d * d ^ 3
          ≤ d * d ^ 3 := Nat.mul_le_mul_right (d ^ 3) hL
        _ = d ^ 4 := by ring
        _ ≤ (d + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ d) 4
    have h2 : 3 * d + 10 ≤ 13 * (d + 1) := by omega
    calc 12 * subsampleDepth d * (3 * d + 10) * d ^ 3
        = 12 * (subsampleDepth d * d ^ 3) * (3 * d + 10) := by ring
      _ ≤ 12 * (d + 1) ^ 4 * (13 * (d + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 12 h1) h2
      _ = 156 * (d + 1) ^ 5 := by ring
  nlinarith

/-- Exact Möbius coefficient recovery: for every fair-coin assignment `c` and every index
`u : Fin M`, `hammingBlockDisjSamplerCircuit` outputs the exact coefficient of
`setMonomial (eU u).1` in `hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c)`. -/
theorem eval_hammingBlockDisjSamplerCircuit (s₁ s₂ d k : ℕ) {M : ℕ}
    (eU : Fin M ≃ blockDisjMonomialUniv s₁ s₂ d (blockDisjBaseDeg s₁ s₂ d))
    (c : Fin (blockDisjCoinBits s₁ s₂ d) → Bool) (u : Fin M) :
    (hammingBlockDisjSamplerCircuit s₁ s₂ d k eU).eval c u =
      zmod2ToBool ((hammingBlockDisjSample s₁ s₂ d k
        (decodeBlockDisjCoins s₁ s₂ d c)).coeff (setMonomial (eU u).1)) := by
  let U := blockDisjMonomialUniv s₁ s₂ d (blockDisjBaseDeg s₁ s₂ d)
  let q := hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c)
  have hml : HasMultilinearSupport q := hasMultilinearSupport_multilinPoly _
  have hsupp : ∀ m ∈ q.support, m.support ∈ U :=
    fun m hm ↦ mem_blockDisjMonomialUniv_of_mem_support s₁ s₂ d k _ hm
  have hmob := zmodTwo_mobius_coeff (isDownwardClosed_blockDisjMonomialUniv s₁ s₂ d _)
    q hml hsupp (eU u).2
  simp only [hammingBlockDisjSamplerCircuit, BooleanCircuit.MultiCircuit.eval_comp,
    eval_zmodTwoLinearCircuit, Matrix.of_apply]
  congr 1
  simp only [BooleanCircuit.MultiCircuit.eval_ofCircuitFamily]
  change (∑ v : Fin M, (if (eU v).1 ⊆ (eU u).1 then (1 : ZMod 2) else 0) * _) =
    q.coeff (setMonomial (eU u).1)
  rw [hmob, Finset.sum_filter]
  let c₁ : Fin (chainCoinCount (subsampleDepth d) d (3 * d + 10)) → Bool :=
    fun x ↦ c (finSumFinEquiv (Sum.inl x))
  let c₂ : Fin (2 * (s₁ * s₂)) → Bool := fun x ↦ c (finSumFinEquiv (Sum.inr x))
  have hone := isChainOneHot_chainCoinOneHotCircuit (subsampleDepth d) d (3 * d + 10) c₁
  have hprep :
      (((chainCoinOneHotCircuit (subsampleDepth d) d (3 * d + 10)).mapInput
          fun x ↦ finSumFinEquiv (Sum.inl x)).pair
        (BooleanCircuit.MultiCircuit.relabel fun x ↦ finSumFinEquiv (Sum.inr x))).eval c =
      Sum.elim ((chainCoinOneHotCircuit (subsampleDepth d) d (3 * d + 10)).eval c₁) c₂ := by
    ext r; cases r with
    | inl u =>
      simp only [BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
        BooleanCircuit.MultiCircuit.eval_mapInput]
      rfl
    | inr u =>
      simp only [BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inr,
        BooleanCircuit.MultiCircuit.eval_relabel]
      rfl
  have hpt : ∀ v : Fin M,
      boolBit (ZMod 2) ((blockDisjPointEvalCircuit s₁ s₂ d k (fun w ↦ decide (w ∈ (eU v).1))).eval
        (Sum.elim ((chainCoinOneHotCircuit (subsampleDepth d) d (3 * d + 10)).eval c₁) c₂)) =
      evalCube q (fun w ↦ decide (w ∈ (eU v).1)) := by
    intro v
    rw [eval_blockDisjPointEvalCircuit s₁ s₂ d k _ _ _ hone c₂, boolBit_zmod2ToBool]
    rfl
  calc (∑ v : Fin M, (if (eU v).1 ⊆ (eU u).1 then (1 : ZMod 2) else 0) *
          boolBit (ZMod 2) ((blockDisjPointEvalCircuit s₁ s₂ d k
            (fun w ↦ decide (w ∈ (eU v).1))).eval (_)))
      = ∑ v : Fin M, if (eU v).1 ⊆ (eU u).1 then evalCube q (fun w ↦ decide (w ∈ (eU v).1))
          else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hprep, hpt v]
        split_ifs <;> simp
    _ = ∑ T ∈ U.attach, if T.1 ⊆ (eU u).1 then evalCube q (fun w ↦ decide (w ∈ T.1)) else 0 :=
        Fintype.sum_equiv eU _ _ (fun v ↦ rfl)
    _ = ∑ T ∈ U, if T ⊆ (eU u).1 then evalCube q (fun w ↦ decide (w ∈ T)) else 0 :=
        Finset.sum_attach U
          (fun T ↦ if T ⊆ (eU u).1 then evalCube q (fun w ↦ decide (w ∈ T)) else 0)

private def blockDisjCoinsSplitEquiv (s₁ s₂ d : ℕ) :
    (Fin (blockDisjCoinBits s₁ s₂ d) → Bool) ≃
      (Fin (chainCoinCount (subsampleDepth d) d (3 * d + 10)) → Bool) ×
        (Fin (2 * (s₁ * s₂)) → Bool) where
  toFun c :=
    (fun u ↦ c (finSumFinEquiv (Sum.inl u)),
     fun u ↦ c (finSumFinEquiv (Sum.inr u)))
  invFun p idx :=
    match finSumFinEquiv.symm idx with
    | Sum.inl u => p.1 u
    | Sum.inr u => p.2 u
  left_inv c := by
    dsimp only [blockDisjCoinBits] at c ⊢
    ext idx
    cases h : finSumFinEquiv.symm idx with
    | inl u =>
      have hidx : finSumFinEquiv (Sum.inl u) = idx := by
        rw [← h, finSumFinEquiv.apply_symm_apply]
      simp only [hidx]
    | inr u =>
      have hidx : finSumFinEquiv (Sum.inr u) = idx := by
        rw [← h, finSumFinEquiv.apply_symm_apply]
      simp only [hidx]
  right_inv := fun ⟨p1, p2⟩ ↦ by
    apply Prod.ext
    · ext u; simp
    · ext u; simp

private lemma chainModulusSum_div_two_pow_le_24 (d : ℕ) :
    (chainModulusSum (subsampleDepth d) d : ℝ) / (2 : ℝ) ^ (3 * d + 10) ≤ 1 / 24 := by
  have hms := (chainModulusSum_le (subsampleDepth d) d).2
  have hL := (subsampleDepth_le_self_and_three_pow_le d).1
  have hd2 : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have hnat : 24 * chainModulusSum (subsampleDepth d) d ≤ 2 ^ (3 * d + 10) := by
    calc 24 * chainModulusSum (subsampleDepth d) d
        ≤ 24 * (subsampleDepth d * d ^ 2) := Nat.mul_le_mul_left 24 hms
      _ ≤ 24 * (d * d ^ 2) := Nat.mul_le_mul_left 24 (Nat.mul_le_mul_right (d ^ 2) hL)
      _ = 24 * d ^ 3 := by ring
      _ ≤ 24 * (2 ^ d) ^ 3 := Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left hd2 3)
      _ = 24 * 2 ^ (3 * d) := by rw [← pow_mul, mul_comm d 3]
      _ ≤ 1024 * 2 ^ (3 * d) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (3 * d + 10) := by rw [pow_add, mul_comm]; norm_num
  rw [div_le_iff₀ (by positivity)]
  have hreal : 24 * (chainModulusSum (subsampleDepth d) d : ℝ) ≤ (2 : ℝ) ^ (3 * d + 10) := by
    exact_mod_cast hnat
  linarith

/-- Pointwise fair-coin accuracy of `decodeBlockDisjCoins`: for every hypercube input `z`, at most
$1/3$ of all uniform fair-coin vectors `c : Fin (blockDisjCoinBits s₁ s₂ d) → Bool` fail to evaluate
`hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c)` to
`hammingBlockDisjBool d k s₁ s₂ z`. -/
theorem card_bad_decodeBlockDisjCoins_le (s₁ s₂ d k : ℕ) (z : BlockVar s₁ s₂ d → Bool) :
    3 * (Finset.univ.filter
      fun c : Fin (blockDisjCoinBits s₁ s₂ d) → Bool ↦
      evalCube (hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c)) z ≠
        boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)).card ≤
      Fintype.card (Fin (blockDisjCoinBits s₁ s₂ d) → Bool) := by
  classical
  let C₁ := chainCoinCount (subsampleDepth d) d (3 * d + 10)
  let C₂ := 2 * (s₁ * s₂)
  let Ω₁ := ChainSpace (subsampleDepth d) d
  let Ω₂ := Fin 2 → Fin s₁ × Fin s₂ → Bool
  let dec₁ : (Fin C₁ → Bool) → Ω₁ := decodeChainCoins (subsampleDepth d) d (3 * d + 10)
  let eq₂ : (Fin C₂ → Bool) ≃ Ω₂ :=
    { toFun := fun c₂ r ij ↦ c₂ (finProdFinEquiv (r, finProdFinEquiv ij))
      invFun := fun ω₂ idx ↦
        ω₂ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2)
      left_inv := fun c₂ ↦ by ext idx; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun ω₂ ↦ by ext r ij; simp only [Equiv.symm_apply_apply] }
  let eqAll := blockDisjCoinsSplitEquiv s₁ s₂ d
  let BadChain : Finset Ω₁ := Finset.univ.filter fun ω₁ ↦ ¬ AllBlockPairsGood s₁ s₂ d k z ω₁
  let BadCoins₁ : Finset (Fin C₁ → Bool) := Finset.univ.filter fun c₁ ↦ dec₁ c₁ ∈ BadChain
  let BadCoins₂ (c₁ : Fin C₁ → Bool) : Finset (Fin C₂ → Bool) :=
    if AllBlockPairsGood s₁ s₂ d k z (dec₁ c₁) then
      Finset.univ.filter fun c₂ ↦
        evalCube (hammingBlockDisjSample s₁ s₂ d k (dec₁ c₁, eq₂ c₂)) z ≠
          boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)
    else ∅
  have hbad_le_split :
      (Finset.univ.filter fun c : Fin (blockDisjCoinBits s₁ s₂ d) → Bool ↦
        evalCube (hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c)) z ≠
          boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)).card ≤
      BadCoins₁.card * Fintype.card (Fin C₂ → Bool) +
        ∑ c₁ : Fin C₁ → Bool, (BadCoins₂ c₁).card := by
    let TargetSet : Finset ((Fin C₁ → Bool) × (Fin C₂ → Bool)) :=
      (BadCoins₁ ×ˢ (Finset.univ : Finset (Fin C₂ → Bool))) ∪
        ((Finset.univ : Finset (Fin C₁ → Bool)).sigma BadCoins₂).map
          ⟨fun p ↦ (p.1, p.2), fun p₁ p₂ h ↦ by
            rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl⟩
    have hmaps : ∀ c ∈ Finset.univ.filter (fun c : Fin (blockDisjCoinBits s₁ s₂ d) → Bool ↦
          evalCube (hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c)) z ≠
            boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)),
        eqAll c ∈ TargetSet := by
      intro c hc
      have hbad := (Finset.mem_filter.mp hc).2
      by_cases hg : AllBlockPairsGood s₁ s₂ d k z (dec₁ (eqAll c).1)
      · refine Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨⟨(eqAll c).1, (eqAll c).2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
        simp only [BadCoins₂, hg, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hbad
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩,
           Finset.mem_univ _⟩)
    refine (Finset.card_le_card_of_injOn eqAll hmaps (fun _ _ _ _ h ↦ eqAll.injective h)).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_univ, Finset.card_map, Finset.card_sigma]
  have hc2_each : ∀ c₁ : Fin C₁ → Bool, 4 * (BadCoins₂ c₁).card ≤ Fintype.card (Fin C₂ → Bool) := by
    intro c₁
    dsimp only [BadCoins₂]
    split_ifs with hg
    · have hgood := card_bad_hammingBlockDisjSample_of_good hg
      have hcard_eq2 : Fintype.card (Fin C₂ → Bool) = Fintype.card Ω₂ := Fintype.card_congr eq₂
      have hfilt_eq : (Finset.univ.filter fun c₂ : Fin C₂ → Bool ↦
          evalCube (hammingBlockDisjSample s₁ s₂ d k (dec₁ c₁, eq₂ c₂)) z ≠
            boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)).card =
          (Finset.univ.filter fun ω₂ : Ω₂ ↦
            evalCube (hammingBlockDisjSample s₁ s₂ d k (dec₁ c₁, ω₂)) z ≠
              boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)).card := by
        refine Finset.card_bij (fun c₂ _ ↦ eq₂ c₂) ?_ ?_ ?_
        · intro c₂ hc₂
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc₂).2⟩
        · intro a _ b _ h; exact eq₂.injective h
        · intro ω₂ hω₂
          refine ⟨eq₂.symm ω₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            eq₂.apply_symm_apply ω₂⟩
          simpa using (Finset.mem_filter.mp hω₂).2
      rw [hfilt_eq, hcard_eq2]
      exact hgood
    · simp
  have hsum_c2 : 4 * (∑ c₁ : Fin C₁ → Bool, (BadCoins₂ c₁).card) ≤
      Fintype.card (Fin C₁ → Bool) * Fintype.card (Fin C₂ → Bool) := by
    calc 4 * ∑ c₁ : Fin C₁ → Bool, (BadCoins₂ c₁).card
        = ∑ c₁ : Fin C₁ → Bool, 4 * (BadCoins₂ c₁).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _c₁ : Fin C₁ → Bool, Fintype.card (Fin C₂ → Bool) :=
          Finset.sum_le_sum fun c₁ _ ↦ hc2_each c₁
      _ = Fintype.card (Fin C₁ → Bool) * Fintype.card (Fin C₂ → Bool) := by simp
  have hdist1 := card_bad_decodeChainCoins_le (subsampleDepth d) d (3 * d + 10) BadChain
  have hbad_unif : (BadChain.card : ℝ) / (Fintype.card Ω₁ : ℝ) ≤ 1 / 24 := by
    have hΩ₁_ne : Nonempty Ω₁ := ⟨dec₁ (fun _ ↦ false)⟩
    have h1 := card_not_allBlockPairsGood_le s₁ s₂ d k z
    have hbc : (BadChain.card : ℝ) = ((Finset.univ.filter
        fun ω₁ : Ω₁ ↦ ¬ AllBlockPairsGood s₁ s₂ d k z ω₁).card : ℝ) :=
      congrArg (fun S : Finset Ω₁ ↦ (S.card : ℝ)) (Finset.filter_congr fun _ _ ↦ Iff.rfl)
    rw [hbc]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (@Fintype.card_pos Ω₁ _ hΩ₁_ne))).mpr h1
  have hmod_le := chainModulusSum_div_two_pow_le_24 d
  have hc1_bound : (BadCoins₁.card : ℝ) ≤ (1 / 12) * (Fintype.card (Fin C₁ → Bool) : ℝ) := by
    have hC1_pos : (0 : ℝ) < (Fintype.card (Fin C₁ → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hc1_eq : (BadCoins₁.card : ℝ) = ((Finset.univ.filter
        fun c₁ : Fin C₁ → Bool ↦ dec₁ c₁ ∈ BadChain).card : ℝ) :=
      congrArg (fun S : Finset (Fin C₁ → Bool) ↦ (S.card : ℝ))
        (Finset.filter_congr fun _ _ ↦ Iff.rfl)
    have htot : (BadCoins₁.card : ℝ) / (Fintype.card (Fin C₁ → Bool) : ℝ) ≤ 1 / 12 := by
      rw [hc1_eq]
      exact (hdist1.trans (add_le_add hbad_unif hmod_le)).trans_eq (by norm_num)
    exact (div_le_iff₀ hC1_pos).mp htot
  have hcard_all : Fintype.card (Fin (blockDisjCoinBits s₁ s₂ d) → Bool) =
      Fintype.card (Fin C₁ → Bool) * Fintype.card (Fin C₂ → Bool) :=
    (Fintype.card_congr eqAll).trans (Fintype.card_prod _ _)
  have hreal_final :
      3 * ((Finset.univ.filter
        fun c : Fin (blockDisjCoinBits s₁ s₂ d) → Bool ↦
          evalCube (hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c)) z ≠
            boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)).card : ℝ) ≤
      (Fintype.card (Fin (blockDisjCoinBits s₁ s₂ d) → Bool) : ℝ) := by
    rw [hcard_all, Nat.cast_mul]
    have hs0 : ((Finset.univ.filter
        fun c : Fin (blockDisjCoinBits s₁ s₂ d) → Bool ↦
          evalCube (hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c)) z ≠
            boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)).card : ℝ) =
        ((Finset.univ.filter fun c : Fin (blockDisjCoinBits s₁ s₂ d) → Bool ↦
          evalCube (hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c)) z ≠
            boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)).card : ℝ) :=
      congrArg (fun S : Finset (Fin (blockDisjCoinBits s₁ s₂ d) → Bool) ↦ (S.card : ℝ))
        (Finset.filter_congr fun _ _ ↦ Iff.rfl)
    rw [hs0]
    have hs1 : ((Finset.univ.filter fun c : Fin (blockDisjCoinBits s₁ s₂ d) → Bool ↦
        evalCube (hammingBlockDisjSample s₁ s₂ d k (decodeBlockDisjCoins s₁ s₂ d c)) z ≠
          boolBit (ZMod 2) (hammingBlockDisjBool d k s₁ s₂ z)).card : ℝ) ≤
        (BadCoins₁.card : ℝ) * (Fintype.card (Fin C₂ → Bool) : ℝ) +
          ∑ c₁ : Fin C₁ → Bool, ((BadCoins₂ c₁).card : ℝ) := by exact_mod_cast hbad_le_split
    have hs2 : 4 * (∑ c₁ : Fin C₁ → Bool, ((BadCoins₂ c₁).card : ℝ)) ≤
        (Fintype.card (Fin C₁ → Bool) : ℝ) * (Fintype.card (Fin C₂ → Bool) : ℝ) := by
      exact_mod_cast hsum_c2
    have hs3 : (BadCoins₁.card : ℝ) * (Fintype.card (Fin C₂ → Bool) : ℝ) ≤
        (1 / 12) * (Fintype.card (Fin C₁ → Bool) : ℝ) * (Fintype.card (Fin C₂ → Bool) : ℝ) :=
      mul_le_mul_of_nonneg_right hc1_bound (Nat.cast_nonneg _)
    linarith
  exact_mod_cast hreal_final

/-! ### Bounded-Degree Monomial Universe and Möbius Sampler for Recursive Threshold Polynomials -/

/-- Downward-closed universe of all subset supports on `Fin n` of cardinality at most `D`. -/
def degreeMonomialUniv (n D : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter fun S ↦ S.card ≤ D

/-- Definitional unfolding of `Computability.degreeMonomialUniv`. -/
lemma degreeMonomialUniv_def (n D : ℕ) :
    degreeMonomialUniv n D =
      (Finset.univ : Finset (Finset (Fin n))).filter fun S ↦ S.card ≤ D := rfl

/-- `degreeMonomialUniv n D` is downward closed under subset inclusion. -/
lemma isDownwardClosed_degreeMonomialUniv (n D : ℕ) :
    IsDownwardClosed (degreeMonomialUniv n D) := by
  intro S T hTS hS
  rw [degreeMonomialUniv_def, Finset.mem_filter] at hS ⊢
  exact ⟨Finset.mem_univ T, (Finset.card_le_card hTS).trans hS.2⟩

/-- Exact binomial-sum cardinality `(degreeMonomialUniv n D).card = ∑ k ≤ D, n.choose k`. -/
theorem card_degreeMonomialUniv (n D : ℕ) :
    (degreeMonomialUniv n D).card = ∑ k ∈ Finset.range (D + 1), n.choose k := by
  rw [degreeMonomialUniv_def]
  have hpart : ((Finset.univ : Finset (Finset (Fin n))).filter fun S ↦ S.card ≤ D) =
      (Finset.range (D + 1)).biUnion fun k ↦
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨k, hk, heq⟩ ↦ heq ▸ Nat.le_of_lt_succ hk⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Finset.card_powersetCard]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun S hSi hSj ↦ hij ?_
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hSi.2.symm.trans hSj.2

/-- Fair-coin-flip De Morgan circuit sampling the multilinear $\mathbb{Z}/2\mathbb{Z}$ coefficient
vector of `multilinPoly (MvPolynomial.map (Int.castRingHom (ZMod 2))
(chainIntPoly (subsampleDepth n) n θ δ (decodeChainCoins (subsampleDepth n) n B c)))` indexed by
`eU : Fin M ≃ degreeMonomialUniv n D`. -/
noncomputable def chainThresholdSamplerCircuit (n B D : ℕ) (θ δ : ℝ) {M : ℕ}
    (eU : Fin M ≃ degreeMonomialUniv n D) :
    BooleanCircuit.MultiCircuit (Fin (chainCoinCount (subsampleDepth n) n B)) (Fin M) :=
  let pointBatch :
      BooleanCircuit.MultiCircuit (Fin (chainOneHotCount (subsampleDepth n) n)) (Fin M) :=
    BooleanCircuit.MultiCircuit.ofCircuitFamily fun u : Fin M ↦
      (((BooleanCircuit.MultiCircuit.relabel id).pair
          (BooleanCircuit.MultiCircuit.constBool
            (fun v : Fin n ↦ decide (v ∈ (eU u).1)))).comp
        (BooleanCircuit.MultiCircuit.ofCircuit
          (chainEvalZModTwoCircuit (subsampleDepth n) n θ δ))).toCircuit ()
  let mobiusMat : Matrix (Fin M) (Fin M) (ZMod 2) :=
    Matrix.of fun u v ↦ if (eU v).1 ⊆ (eU u).1 then 1 else 0
  ((chainCoinOneHotCircuit (subsampleDepth n) n B).comp pointBatch).comp
    (zmodTwoLinearCircuit mobiusMat)

/-- `chainThresholdSamplerCircuit n B D θ δ eU` has gate size at most
$4 M^2 + 35 M (n + 1)^5 + 12 B (n + 1)^4$. -/
theorem size_chainThresholdSamplerCircuit_le (n B D : ℕ) (θ δ : ℝ) {M : ℕ}
    (eU : Fin M ≃ degreeMonomialUniv n D) :
    (chainThresholdSamplerCircuit n B D θ δ eU).size ≤
      4 * M ^ 2 + 35 * M * (n + 1) ^ 5 + 12 * B * (n + 1) ^ 4 := by
  dsimp only [chainThresholdSamplerCircuit]
  simp only [BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_ofCircuitFamily,
    BooleanCircuit.MultiCircuit.size_toCircuit, BooleanCircuit.MultiCircuit.size_ofCircuit,
    BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_relabel,
    BooleanCircuit.MultiCircuit.size_constBool, add_zero, zero_add]
  have hlin := size_zmodTwoLinearCircuit_le (Matrix.of fun (u v : Fin M) ↦
    if (eU v).1 ⊆ (eU u).1 then (1 : ZMod 2) else 0)
  have hpts : (∑ _u : Fin M, (chainEvalZModTwoCircuit (subsampleDepth n) n θ δ).size) ≤
      M * (35 * (n + 1) ^ 5) :=
    (Finset.sum_le_sum fun _ _ ↦ size_chainEvalZModTwoCircuit_subsampleDepth_le n θ δ).trans_eq
      (by simp)
  have hcoin := size_chainCoinOneHotCircuit_le (subsampleDepth n) n B
  have hL := (subsampleDepth_le_self_and_three_pow_le n).1
  have hcoin_n4 : 12 * subsampleDepth n * B * n ^ 3 ≤ 12 * B * (n + 1) ^ 4 := by
    have h1 : subsampleDepth n * n ^ 3 ≤ (n + 1) ^ 4 := by
      calc subsampleDepth n * n ^ 3
          ≤ n * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) hL
        _ = n ^ 4 := by ring
        _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ n) 4
    calc 12 * subsampleDepth n * B * n ^ 3
        = 12 * B * (subsampleDepth n * n ^ 3) := by ring
      _ ≤ 12 * B * (n + 1) ^ 4 := Nat.mul_le_mul_left (12 * B) h1
  nlinarith

/-- Whenever `chainIntPoly (subsampleDepth n) n θ δ (decodeChainCoins (subsampleDepth n) n B c)` has
total degree at most `D`, `chainThresholdSamplerCircuit` outputs the exact multilinear
$\mathbb{Z}/2\mathbb{Z}$ coefficient vector on `degreeMonomialUniv n D`. -/
theorem eval_chainThresholdSamplerCircuit (n B D : ℕ) (θ δ : ℝ) {M : ℕ}
    (eU : Fin M ≃ degreeMonomialUniv n D)
    (c : Fin (chainCoinCount (subsampleDepth n) n B) → Bool)
    (hdeg : (chainIntPoly (subsampleDepth n) n θ δ
      (decodeChainCoins (subsampleDepth n) n B c)).totalDegree ≤ D)
    (u : Fin M) :
    (chainThresholdSamplerCircuit n B D θ δ eU).eval c u =
      zmod2ToBool ((multilinPoly (MvPolynomial.map (Int.castRingHom (ZMod 2))
        (chainIntPoly (subsampleDepth n) n θ δ
          (decodeChainCoins (subsampleDepth n) n B c)))).coeff (setMonomial (eU u).1)) := by
  let U := degreeMonomialUniv n D
  let P := MvPolynomial.map (Int.castRingHom (ZMod 2))
    (chainIntPoly (subsampleDepth n) n θ δ (decodeChainCoins (subsampleDepth n) n B c))
  let q := multilinPoly P
  have hml : HasMultilinearSupport q := hasMultilinearSupport_multilinPoly P
  have hsupp : ∀ m ∈ q.support, m.support ∈ U := by
    intro m hm
    dsimp only [U]
    rw [degreeMonomialUniv_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcard_le_deg : m.support.card ≤ m.degree := by
      calc m.support.card
          = ∑ _i ∈ m.support, 1 := by simp
        _ ≤ ∑ i ∈ m.support, m i :=
            Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        _ = m.degree := rfl
    have hdegP : P.totalDegree ≤ D :=
      Finset.sup_le fun s hs ↦
        (MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset _ _ hs)).trans hdeg
    exact hcard_le_deg.trans ((MvPolynomial.le_totalDegree hm).trans
      ((totalDegree_multilinPoly_le P).trans hdegP))
  have hmob := zmodTwo_mobius_coeff (isDownwardClosed_degreeMonomialUniv n D) q hml hsupp (eU u).2
  simp only [chainThresholdSamplerCircuit, BooleanCircuit.MultiCircuit.eval_comp,
    eval_zmodTwoLinearCircuit, Matrix.of_apply]
  congr 1
  simp only [BooleanCircuit.MultiCircuit.eval_ofCircuitFamily]
  change (∑ v : Fin M, (if (eU v).1 ⊆ (eU u).1 then (1 : ZMod 2) else 0) * _) =
    q.coeff (setMonomial (eU u).1)
  rw [hmob, Finset.sum_filter]
  have hone := isChainOneHot_chainCoinOneHotCircuit (subsampleDepth n) n B c
  have hpt : ∀ v : Fin M,
      boolBit (ZMod 2) (((((BooleanCircuit.MultiCircuit.relabel id).pair
          (BooleanCircuit.MultiCircuit.constBool
            (fun w : Fin n ↦ decide (w ∈ (eU v).1)))).comp
        (BooleanCircuit.MultiCircuit.ofCircuit
          (chainEvalZModTwoCircuit (subsampleDepth n) n θ δ))).toCircuit ()).eval
        ((chainCoinOneHotCircuit (subsampleDepth n) n B).eval c)) =
      evalCube q (fun w ↦ decide (w ∈ (eU v).1)) := by
    intro v
    rw [BooleanCircuit.MultiCircuit.eval_toCircuit, BooleanCircuit.MultiCircuit.eval_comp,
      BooleanCircuit.MultiCircuit.eval_ofCircuit]
    have hprod_in : (((BooleanCircuit.MultiCircuit.relabel id).pair
        (BooleanCircuit.MultiCircuit.constBool (fun w : Fin n ↦ decide (w ∈ (eU v).1)))).eval
          ((chainCoinOneHotCircuit (subsampleDepth n) n B).eval c)) =
        Sum.elim ((chainCoinOneHotCircuit (subsampleDepth n) n B).eval c)
          (fun w ↦ decide (w ∈ (eU v).1)) := by
      ext r; cases r <;> simp [BooleanCircuit.MultiCircuit.eval_pair,
        BooleanCircuit.MultiCircuit.eval_relabel, BooleanCircuit.MultiCircuit.eval_constBool]
    rw [hprod_in, eval_chainEvalZModTwoCircuit (subsampleDepth n) n θ δ _ _ hone,
      boolBit_zmod2ToBool, ← evalCube_multilinPoly P]
  calc (∑ v : Fin M, (if (eU v).1 ⊆ (eU u).1 then (1 : ZMod 2) else 0) * _)
      = ∑ v : Fin M, if (eU v).1 ⊆ (eU u).1 then evalCube q (fun w ↦ decide (w ∈ (eU v).1))
          else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hpt v]
        split_ifs <;> simp
    _ = ∑ T ∈ U.attach, if T.1 ⊆ (eU u).1 then evalCube q (fun w ↦ decide (w ∈ T.1)) else 0 :=
        Fintype.sum_equiv eU _ _ (fun _ ↦ rfl)
    _ = ∑ T ∈ U, if T ⊆ (eU u).1 then evalCube q (fun w ↦ decide (w ∈ T)) else 0 :=
        Finset.sum_attach U
          (fun T ↦ if T ⊆ (eU u).1 then evalCube q (fun w ↦ decide (w ∈ T)) else 0)

end Computability
