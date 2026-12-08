module

public import PaperLib.InformationTheory.Cryptography.FunctionSecretSharing.DPF
public import CslibFrontier.Crypto.Protocols.PIR.LinearSummation
import CslibFrontier.Probability.PMF.Support

/-!
# Two-server computational PIR from distributed point functions

A two-party DPF for the point function `f_{i,1}` gives a two-server computational private
information retrieval scheme with logarithmic query length (Boyle–Gilboa–Ishai). The user sends
the DPF key `k_b` to server `b`; server `b` answers the single bit `⊕_y x_y ∧ Eval(k_b, y)`; the
user XORs the two answers, which equals `⊕_y x_y ∧ f_{i,1}(y) = x_i`.

On databases of `N = 2 ^ d` bits, each query has exactly `(d + 1) (λ + 2)` bits, i.e.
`O(λ log N)`, and each answer is one bit. This is exponentially smaller than the
`N - 1 = 2 ^ d - 1` bits that every correct, perfectly private two-server *linear-summation*
scheme needs (Chor–Goldreich–Kushilevitz–Sudan): computational privacy breaks that barrier.

## Main definitions

* `TwoServerCPIR`: one-round two-server PIR with a security parameter, one-bit answers.
* `TwoServerCPIR.IsCorrect`, `TwoServerCPIR.IsPrivate`: perfect correctness and computational
  single-server privacy against uniform strict PPT distinguishers.
* `dpfTwoServerCPIR`: the scheme built from the BGI16 tree DPF.

## Main results

* `isCorrect_dpfTwoServerCPIR`: zero-error correctness for every generator and parameter.
* `isPrivate_dpfTwoServerCPIR`: privacy from a length-doubling pseudorandom generator.
* `commBound_dpfTwoServerCPIR`: per-server query length `(d + 1) (λ + 2)`.
* `dpfTwoServerCPIR_query_lt_linearSummation`: for every `λ`, from some depth on, the DPF query is
  strictly shorter than the query of every correct, private linear-summation scheme.

## References

* E. Boyle, N. Gilboa, Y. Ishai, *Function Secret Sharing*, EUROCRYPT 2015.
* E. Boyle, N. Gilboa, Y. Ishai, *Function Secret Sharing: Improvements and Extensions*,
  CCS 2016.
* B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information Retrieval*, J. ACM 45(6),
  1998, Section 5.2.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.FunctionSecretSharing

open Cslib Cslib.Crypto Cslib.Probability

/-- A one-round two-server computational PIR scheme for databases `x : ι → Bool`, with a security
parameter: the user's query generator outputs one word per server, server `b` answers one bit, and
the user reconstructs from the two answer bits. -/
structure TwoServerCPIR (ι : Type) where
  /-- The query words for the servers `false` and `true`, for the index `i`. -/
  query : ℕ → ι → ProbComp (List Bool × List Bool)
  /-- The answer bit of server `b`, holding the database `x`, to a query word. -/
  answer : ℕ → Bool → (ι → Bool) → List Bool → Bool
  /-- The user's reconstruction from the answers of the servers `false` and `true`. -/
  reconstruct : ℕ → Bool → Bool → Bool

namespace TwoServerCPIR

variable {ι : Type} (P : TwoServerCPIR ι)

/-- The user's output on the database `x` and the index `i`. -/
noncomputable def run (lam : ℕ) (x : ι → Bool) (i : ι) : ProbComp Bool := do
  let q ← P.query lam i
  pure (P.reconstruct lam (P.answer lam false x q.1) (P.answer lam true x q.2))

/-- The query word of server `b` for the index `i`, as a law at each security parameter. -/
noncomputable def serverQuery (b : Bool) (i : ι) (lam : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (P.query lam i)).map fun q => if b then q.2 else q.1

/-- Perfect correctness: at every parameter, the user outputs `x i` with probability one. -/
def IsCorrect : Prop :=
  ∀ lam x i, ProbComp.eval (P.run lam x i) = PMF.pure (x i)

/-- Computational privacy: for each server, the query ensembles of any two indices are
computationally indistinguishable against uniform strict PPT distinguishers. -/
def IsPrivate : Prop :=
  ∀ b i i', ComputationallyIndistinguishable (P.serverQuery b i) (P.serverQuery b i')

end TwoServerCPIR

/-- **The DPF-based two-server PIR scheme** on `d`-bit indices: the query is the pair of encoded
DPF keys for `f_{i,1}`; server `b` answers `∑_y x_y · Eval(k_b, y)` in `𝔽₂` (an XOR of ANDs);
the user XORs the two answers. -/
noncomputable def dpfTwoServerCPIR (G : List Bool → List Bool) (d : ℕ) :
    TwoServerCPIR (Fin d → Bool) where
  query lam i := do
    let k ← dpfGen G lam d i true
    pure (encDPFKey d k.1, encDPFKey d k.2)
  answer lam _ x kWord := ∑ y, x y * dpfEval G lam (decodeDPFKey d lam kWord) y
  reconstruct _ a₀ a₁ := a₀ ^^ a₁

private theorem eval_query_dpfTwoServerCPIR (G : List Bool → List Bool) (d lam : ℕ)
    (i : Fin d → Bool) :
    ProbComp.eval ((dpfTwoServerCPIR G d).query lam i) =
      (ProbComp.eval (dpfGen G lam d i true)).map
        fun k => (encDPFKey d k.1, encDPFKey d k.2) := by
  simp only [dpfTwoServerCPIR, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
    Function.comp_def]

/-- **Correctness** of the DPF-based scheme, with zero error, for every generator `G`. -/
theorem isCorrect_dpfTwoServerCPIR (G : List Bool → List Bool) (d : ℕ) :
    (dpfTwoServerCPIR G d).IsCorrect := by
  intro lam x i
  have hrun : ProbComp.eval ((dpfTwoServerCPIR G d).run lam x i) =
      (ProbComp.eval ((dpfTwoServerCPIR G d).query lam i)).map fun q =>
        (dpfTwoServerCPIR G d).reconstruct lam ((dpfTwoServerCPIR G d).answer lam false x q.1)
          ((dpfTwoServerCPIR G d).answer lam true x q.2) := by
    simp only [TwoServerCPIR.run, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_def]
  rw [hrun, eval_query_dpfTwoServerCPIR, PMF.map_comp, Cslib.Probability.PMF.map_eq_pure_iff]
  rintro ⟨k₀, k₁⟩ hk
  obtain ⟨h₀, h₁⟩ := seed_length_of_mem_support_dpfGen hk
  simp only [Function.comp_apply, dpfTwoServerCPIR, encDPFKey_apply,
    decodeDPFKey_encodeKey h₀, decodeDPFKey_encodeKey h₁]
  rw [← Bool.add_eq_xor, ← Finset.sum_add_distrib]
  simp only [← mul_add, Bool.add_eq_xor, dpfEval_xor_eq_pointFn G lam d i true hk, pointFn_apply,
    mul_ite, mul_zero]
  simp [Bool.mul_eq_and]

/-- **Privacy** of the DPF-based scheme: under a length-doubling pseudorandom generator, each
server's query ensembles for any two indices are computationally indistinguishable. -/
theorem isPrivate_dpfTwoServerCPIR {G : List Bool → List Bool}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2)) (d : ℕ) :
    (dpfTwoServerCPIR G d).IsPrivate := by
  intro b i i'
  have h : ∀ j : Fin d → Bool, (dpfTwoServerCPIR G d).serverQuery b j =
      fun lam => (ProbComp.eval (dpfGen G lam d j true)).map
        (fun p => encDPFKey d (if b then p.2 else p.1)) := fun j => by
    funext lam
    simp only [TwoServerCPIR.serverQuery, eval_query_dpfTwoServerCPIR, PMF.map_comp]
    cases b <;> rfl
  rw [h, h]
  exact dpf_keys_indistinguishable hG d b i i' true true

/-- **Communication.** Each query word has exactly `(d + 1) (λ + 2)` bits, i.e. `O(λ log N)` for
databases of `N = 2 ^ d` bits; each answer is a single bit. -/
theorem commBound_dpfTwoServerCPIR (G : List Bool → List Bool) (d lam : ℕ) (i : Fin d → Bool)
    {q : List Bool × List Bool}
    (hq : q ∈ (ProbComp.eval ((dpfTwoServerCPIR G d).query lam i)).support) (b : Bool) :
    (if b then q.2 else q.1).length = (d + 1) * (lam + 2) := by
  rw [eval_query_dpfTwoServerCPIR, PMF.support_map] at hq
  obtain ⟨k, hk, rfl⟩ := hq
  have := dpfKey_bitLength_eq hk b
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> rw [this] <;> ring

private theorem two_pow_base (L : ℕ) : (4 * L + 5) * L + 1 < 2 ^ (4 * L + 4) := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [show 4 * (L + 1) + 4 = (4 * L + 4) + 4 by ring, pow_add]
    nlinarith

/-- For `d ≥ 4 L + 4`, `(d + 1) L + 1 < 2 ^ d`. -/
theorem mul_add_one_lt_two_pow (L : ℕ) {d : ℕ} (hd : 4 * L + 4 ≤ d) :
    (d + 1) * L + 1 < 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => exact two_pow_base L
  | succ d hd ih =>
    have hL : L < 2 ^ d := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self).le
    rw [pow_succ]
    nlinarith

/-- **Exponential separation from linear-summation PIR.** For every security parameter `λ`,
from depth `d₀ = 4 λ + 12` on, the query of the DPF-based scheme on `N = 2 ^ d` bits is strictly
shorter than the query of every correct, perfectly private two-server linear-summation scheme
on `N` bits, whose queries need at least `N - 1` bits [CGKS, Section 5.2]. -/
theorem dpfTwoServerCPIR_query_lt_linearSummation (G : List Bool → List Bool) (lam : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ {R : Type} (P : Protocols.PIR.Scheme (Fin d → Bool) Bool R
        ((Fin d → Bool) → Bool) Bool),
      P.IsLinearSummation → P.IsCorrect → P.IsPrivate → ∀ (s : Bool) (j : Fin d → Bool)
        {ℓ : ℕ} {enc : ((Fin d → Bool) → Bool) → BitString ℓ},
        Set.InjOn enc (ProbComp.eval (P.serverQuery s j)).support →
        ∀ (i : Fin d → Bool) {q : List Bool × List Bool},
          q ∈ (ProbComp.eval ((dpfTwoServerCPIR G d).query lam i)).support →
          ∀ b : Bool, (if b then q.2 else q.1).length < ℓ := by
  refine ⟨4 * (lam + 2) + 4, fun d hd R P hP hcorrect hprivate s j ℓ enc henc i q hq b => ?_⟩
  have hlower := hP.card_sub_one_le hcorrect hprivate s j henc
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hlower
  rw [commBound_dpfTwoServerCPIR G d lam i hq b]
  have := mul_add_one_lt_two_pow (lam + 2) hd
  omega

/-- Concrete non-vacuity of correctness: the toy doubling map at `λ = 4` and `d = 3` (`N = 8`). -/
example : (dpfTwoServerCPIR toyDoubling 3).IsCorrect := isCorrect_dpfTwoServerCPIR _ _

/-- Concrete separation at `λ = 4`, `d = 8` (`N = 256`): queries of `54 < 255` bits. -/
example (i : Fin 8 → Bool) {q : List Bool × List Bool}
    (hq : q ∈ (ProbComp.eval ((dpfTwoServerCPIR toyDoubling 8).query 4 i)).support) (b : Bool) :
    (if b then q.2 else q.1).length < 2 ^ 8 - 1 := by
  rw [commBound_dpfTwoServerCPIR toyDoubling 8 4 i hq b]
  norm_num

end PaperLib.InformationTheory.Cryptography.FunctionSecretSharing
