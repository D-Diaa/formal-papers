module

public import CslibFrontier.Crypto.Protocols.PIR.Cube
public import CslibFrontier.Crypto.Protocols.PIR.Shamir
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Uniform

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear

/-!
# Multi-server symmetric PIR: impossibility without shared randomness and zero-sum masking

Symmetric private information retrieval (SPIR) [Gertner, Ishai, Kushilevitz and Malkin][GIKM2000]
strengthens multi-server private information retrieval [Chor, Goldreich, Kushilevitz and
Sudan][CGKS1998] by also protecting the database: the user learns the requested bit `x i` and
nothing else. This module formalizes one-round information-theoretic multi-server SPIR on top of
`Cslib.Crypto.Protocols.PIR`.

1. **SPIR schemes** (`SPIRScheme`). A scheme has a `ProbComp` query generator, a law `srLaw` of the
   randomness shared by the servers (hidden from the user), answer functions reading the database,
   the shared randomness and the query, and a reconstruction function. The predicates are
   `IsCorrect` (the user outputs `x i` with probability one), `IsTPrivate t` (every coalition of at
   most `t` servers sees a query law independent of `i`; `IsUserPrivate` is `t = 1`),
   `IsHonestDataPrivate` (the honest user's whole view `userView x i` depends only on `x i`) and
   `IsMaliciousDataPrivate` (for every, possibly malicious, query tuple `q` the joint answer law
   `answerDist x q` depends on at most one entry `x i*`). For correct schemes malicious data
   privacy implies honest data privacy (`IsMaliciousDataPrivate.isHonestDataPrivate`).
2. **Impossibility without shared randomness** (GIKM Proposition 3.1). If the servers answer
   independently (`HasIndepAnswers`: the joint answer law is the product of the single-server
   answer laws), no scheme for a database with at least two entries is correct, user private and
   honest-data private (`not_exists_spir_of_hasIndepAnswers`). This covers servers with
   independent local coins (`not_exists_spir_of_indep_serverRand`, via `Cslib.Probability.PMF.pi`)
   and deterministic servers (`not_exists_spir_of_deterministic`); in particular every correct,
   private PIR scheme leaks data to the honest user (`not_isHonestDataPrivate_ofPIR`).
3. **Zero-sum masking** (GIKM, semi-honest users). For a PIR scheme whose user reconstructs from a
   weighted sum of answers in a finite abelian group (`LinearRecon`), the servers share a uniformly
   random mask `m` with `∑ m = 0` (`zeroSumMaskDist`) and server `s` adds `(weight s)⁻¹ (m s)` to
   its answer (`linearPIRToSPIR`). The compiled scheme stays correct and `t`-private, and on honest
   queries its answers are exactly uniform on the fiber of tuples with the right weighted sum
   (`fixSumDist_apply`, `answerDist_linearPIRToSPIR`), hence honest-data private.
4. **Instances.** The CGKS two-server scheme (`twoServerSPIR`), the CGKS `2 ^ d`-server subcube
   scheme (`cubeSPIR`) and linear Shamir `t`-private PIR with Lagrange weights (`shamirSPIR`). Naive
   masking is **not** secure against malicious users: on `(0, e_{i₀} + e_{i₁})` the two-server
   answers reveal `x i₀ + x i₁` (`not_isMaliciousDataPrivate_twoServerZeroSum`). The CDS-based
   compiler for malicious users is in `SymmetricPIR.GIKMMalicious`.

## Main definitions

* `SPIRScheme`, `SPIRScheme.answerDist`, `SPIRScheme.userView`, `SPIRScheme.run`,
  `SPIRScheme.IsCorrect`, `SPIRScheme.IsTPrivate`, `SPIRScheme.IsUserPrivate`,
  `SPIRScheme.IsHonestDataPrivate`, `SPIRScheme.IsMaliciousDataPrivate`,
  `SPIRScheme.HasIndepAnswers`, `SPIRScheme.ofPIR`.
* `fixSum`, `fixSumDist`, `zeroSumMaskDist`, `LinearRecon`, `linearPIRToSPIR`.
* `twoServerLinearRecon`, `twoServerSPIR`, `cubeLinearRecon`, `cubeSPIR`, `shamirLinearRecon`,
  `shamirSPIR`.

## Main results

* `SPIRScheme.IsMaliciousDataPrivate.isHonestDataPrivate`.
* `SPIRScheme.not_exists_spir_of_hasIndepAnswers`, `SPIRScheme.not_exists_spir_of_indep_serverRand`,
  `SPIRScheme.not_exists_spir_of_deterministic`, `SPIRScheme.not_isHonestDataPrivate_ofPIR`.
* `fixSumDist_apply`, `map_add_zeroSumMaskDist`.
* `isCorrect_linearPIRToSPIR`, `isTPrivate_linearPIRToSPIR`,
  `isHonestDataPrivate_linearPIRToSPIR`.
* `isCorrect_twoServerSPIR`, `isUserPrivate_twoServerSPIR`, `isHonestDataPrivate_twoServerSPIR`,
  `not_isMaliciousDataPrivate_twoServerZeroSum`, and the analogous `cubeSPIR` and `shamirSPIR`
  results.

## Implementation notes

* Malicious users are modelled query-wise: `IsMaliciousDataPrivate` quantifies over every
  deterministic query tuple `q : S → Q` (a randomized malicious user is a mixture of these). The
  user's own state plays no role in the answers.
* GIKM state Proposition 3.1 for servers without common randomness; here the hypothesis is the
  product form `HasIndepAnswers` of the joint answer law, implied by independent local coins and by
  deterministic servers.
* Running times and communication of the schemes are not modelled.

## References

* [Y. Gertner, Y. Ishai, E. Kushilevitz, T. Malkin, *Protecting Data Privacy in Private Information
  Retrieval Schemes*][GIKM2000], J. Comput. Syst. Sci. 60(3), 2000 (STOC 1998)
* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private Information Retrieval*][CGKS1998],
  J. ACM 45(6), 1998
-/

public section

open Cslib Cslib.Crypto.Protocols
open scoped ENNReal

namespace PaperLib.InformationTheory.Cryptography.SymmetricPIR.GIKM

/-! ### 1. Multi-server SPIR schemes -/

/-- A one-round multi-server symmetric private information retrieval (SPIR) scheme. -/
structure SPIRScheme (ι S R Q A SRand : Type) where
  /-- The user's query generator. -/
  query : ι → ProbComp (R × (S → Q))
  /-- The law of the randomness shared by the servers (hidden from the user). -/
  srLaw : PMF SRand
  /-- The answer of server `s` holding `x`, given the shared randomness and its query. -/
  answer : S → (ι → Bool) → SRand → Q → A
  /-- The user's reconstruction. -/
  reconstruct : ι → R → (S → A) → Bool

namespace SPIRScheme

variable {ι S R Q A SRand : Type} (P : SPIRScheme ι S R Q A SRand)

/-- The law of the user's state and queries for the index `i`. -/
noncomputable def queryDist (i : ι) : PMF (R × (S → Q)) :=
  ProbComp.eval (P.query i)

/-- The joint law of the answers of all servers to the query tuple `q` on the database `x`. -/
noncomputable def answerDist (x : ι → Bool) (q : S → Q) : PMF (S → A) :=
  P.srLaw.map fun sr s => P.answer s x sr (q s)

/-- The law of the answer of the single server `s` to the query `qs`. -/
noncomputable def serverAnswerDist (s : S) (x : ι → Bool) (qs : Q) : PMF A :=
  P.srLaw.map fun sr => P.answer s x sr qs

/-- The honest user's view: its state and queries together with all answers. -/
noncomputable def userView (x : ι → Bool) (i : ι) : PMF ((R × (S → Q)) × (S → A)) :=
  (P.queryDist i).bind fun rq => (P.answerDist x rq.2).map (rq, ·)

/-- The user's output. -/
noncomputable def run (x : ι → Bool) (i : ι) : PMF Bool :=
  (P.userView x i).map fun v => P.reconstruct i v.1.1 v.2

/-- The joint query seen by a coalition `T` of servers. -/
def coalitionQuery (T : Finset S) (i : ι) : ProbComp (T → Q) :=
  (fun (_, q) (s : T) => q s) <$> P.query i

/-- Perfect correctness. -/
def IsCorrect : Prop :=
  ∀ x i, P.run x i = PMF.pure (x i)

/-- Perfect `t`-privacy of the user against coalitions of at most `t` servers. -/
def IsTPrivate (t : ℕ) : Prop :=
  ∀ T : Finset S, T.card ≤ t → ∀ i₀ i₁,
    ProbComp.eval (P.coalitionQuery T i₀) = ProbComp.eval (P.coalitionQuery T i₁)

/-- Perfect user privacy against every single server. -/
def IsUserPrivate : Prop :=
  P.IsTPrivate 1

/-- Perfect data privacy against an honest user. -/
def IsHonestDataPrivate : Prop :=
  ∀ i x₀ x₁, x₀ i = x₁ i → P.userView x₀ i = P.userView x₁ i

/-- Perfect data privacy against a malicious user. -/
def IsMaliciousDataPrivate : Prop :=
  ∀ q : S → Q, (∃ i, ∀ x₀ x₁, x₀ i = x₁ i → P.answerDist x₀ q = P.answerDist x₁ q) ∨
    ∀ x₀ x₁, P.answerDist x₀ q = P.answerDist x₁ q

/-- Unfolding of `SPIRScheme.queryDist`. -/
theorem queryDist_eq (i : ι) : P.queryDist i = ProbComp.eval (P.query i) := by
  rw [queryDist]

/-- Unfolding of `SPIRScheme.answerDist`: the shared randomness pushed through all answers. -/
theorem answerDist_eq (x : ι → Bool) (q : S → Q) :
    P.answerDist x q = P.srLaw.map fun sr s => P.answer s x sr (q s) := by
  rw [answerDist]

/-- Unfolding of `SPIRScheme.IsTPrivate`. -/
theorem isTPrivate_iff (t : ℕ) : P.IsTPrivate t ↔ ∀ T : Finset S, T.card ≤ t → ∀ i₀ i₁,
    ProbComp.eval (P.coalitionQuery T i₀) = ProbComp.eval (P.coalitionQuery T i₁) := by
  rw [IsTPrivate]

/-- Unfolding of `SPIRScheme.IsUserPrivate`. -/
theorem isUserPrivate_iff : P.IsUserPrivate ↔ P.IsTPrivate 1 := by
  rw [IsUserPrivate]

/-- Unfolding of `SPIRScheme.IsMaliciousDataPrivate`. -/
theorem isMaliciousDataPrivate_iff : P.IsMaliciousDataPrivate ↔ ∀ q : S → Q,
    (∃ i, ∀ x₀ x₁, x₀ i = x₁ i → P.answerDist x₀ q = P.answerDist x₁ q) ∨
      ∀ x₀ x₁, P.answerDist x₀ q = P.answerDist x₁ q := by
  rw [IsMaliciousDataPrivate]

/-- The user's output law: draw the queries, then reconstruct from the answer law. -/
theorem run_eq (x : ι → Bool) (i : ι) :
    P.run x i =
      (P.queryDist i).bind fun rq => (P.answerDist x rq.2).map (P.reconstruct i rq.1) := by
  simp only [run, userView, PMF.map_bind, PMF.map_comp]
  rfl

/-- The mass of an honest view is the mass of its queries times the mass of its answers. -/
theorem userView_apply (x : ι → Bool) (i : ι) (rq : R × (S → Q)) (a : S → A) :
    P.userView x i (rq, a) = P.queryDist i rq * P.answerDist x rq.2 a :=
  Probability.PMF.bind_map_prodMk_apply _ _ (rq, a)

/-- The marginal of the joint answer law at server `s` is the single-server answer law. -/
theorem map_answerDist_eval (x : ι → Bool) (q : S → Q) (s : S) :
    (P.answerDist x q).map (fun a => a s) = P.serverAnswerDist s x (q s) := by
  simp only [answerDist, serverAnswerDist, PMF.map_comp]
  rfl

/-- A pushforward is a point mass exactly when every possible outcome maps to it. -/
private theorem eq_pure_iff {α : Type} {p : PMF α} {b : α} :
    p = PMF.pure b ↔ ∀ a ∈ p.support, a = b := by
  have h := Probability.PMF.map_eq_pure_iff (p := p) (f := id) (b := b)
  rwa [PMF.map_id] at h

/-- Distinct point masses are distinct. -/
private theorem pure_ne_pure {α : Type} {a b : α} (h : a ≠ b) : PMF.pure a ≠ PMF.pure b :=
  fun he => h (by
    have hs := congrArg PMF.support he
    rwa [PMF.support_pure, PMF.support_pure, Set.singleton_eq_singleton_iff] at hs)

/-- Correctness holds exactly when every possible query draw and every possible value of the
shared randomness reconstruct the requested entry. -/
theorem isCorrect_iff : P.IsCorrect ↔ ∀ x i, ∀ rq ∈ (P.queryDist i).support,
    ∀ sr ∈ P.srLaw.support, P.reconstruct i rq.1 (fun s => P.answer s x sr (rq.2 s)) = x i := by
  simp only [IsCorrect, run_eq, eq_pure_iff, PMF.mem_support_bind_iff, answerDist,
    PMF.support_map, Set.mem_image, PMF.map_comp]
  constructor
  · intro h x i rq hrq sr hsr
    exact h x i _ ⟨rq, hrq, sr, hsr, rfl⟩
  · rintro h x i _ ⟨rq, hrq, sr, hsr, rfl⟩
    exact h x i rq hrq sr hsr

/-- Correctness pinned on every possible query draw. -/
theorem IsCorrect.map_answerDist {P : SPIRScheme ι S R Q A SRand} (h : P.IsCorrect)
    (x : ι → Bool) (i : ι) {rq : R × (S → Q)} (hrq : rq ∈ (P.queryDist i).support) :
    (P.answerDist x rq.2).map (P.reconstruct i rq.1) = PMF.pure (x i) := by
  rw [eq_pure_iff]
  intro b hb
  simp only [answerDist, PMF.map_comp, PMF.support_map, Set.mem_image] at hb
  obtain ⟨sr, hsr, rfl⟩ := hb
  exact (P.isCorrect_iff.mp h) x i rq hrq sr hsr

/-- Equal honest views have equal answer laws on every possible query draw. -/
theorem answerDist_eq_of_userView_eq {x₀ x₁ : ι → Bool} {i : ι}
    (h : P.userView x₀ i = P.userView x₁ i) {rq : R × (S → Q)}
    (hrq : rq ∈ (P.queryDist i).support) : P.answerDist x₀ rq.2 = P.answerDist x₁ rq.2 := by
  ext a
  have h' := congrArg (fun μ => μ (rq, a)) h
  simp only [userView_apply] at h'
  exact (ENNReal.mul_right_inj ((PMF.mem_support_iff _ _).mp hrq)
    ((P.queryDist i).apply_ne_top rq)).mp h'

/-- Answer laws that agree on every possible query draw give equal honest views. -/
theorem userView_eq_of_answerDist_eq {x₀ x₁ : ι → Bool} {i : ι}
    (h : ∀ rq ∈ (P.queryDist i).support, P.answerDist x₀ rq.2 = P.answerDist x₁ rq.2) :
    P.userView x₀ i = P.userView x₁ i := by
  unfold userView
  exact Probability.PMF.bind_congr_on_support _ _ _ fun rq hrq => by rw [h rq hrq]

/-- Honest data privacy holds exactly when, on every possible honest query draw, the answer law
depends only on the requested entry. -/
theorem isHonestDataPrivate_iff : P.IsHonestDataPrivate ↔ ∀ i x₀ x₁, x₀ i = x₁ i →
    ∀ rq ∈ (P.queryDist i).support, P.answerDist x₀ rq.2 = P.answerDist x₁ rq.2 :=
  ⟨fun h i x₀ x₁ hx _ hrq => P.answerDist_eq_of_userView_eq (h i x₀ x₁ hx) hrq,
    fun h i x₀ x₁ hx => P.userView_eq_of_answerDist_eq (h i x₀ x₁ hx)⟩

/-- **Malicious data privacy implies honest data privacy for correct schemes.** On an honest
query for `i`, the only entry that a correct scheme can leak is `x i`. -/
theorem IsMaliciousDataPrivate.isHonestDataPrivate {P : SPIRScheme ι S R Q A SRand}
    (hm : P.IsMaliciousDataPrivate) (hc : P.IsCorrect) : P.IsHonestDataPrivate := by
  classical
  rw [isHonestDataPrivate_iff]
  intro i x₀ x₁ hx rq hrq
  rcases hm rq.2 with ⟨j, hj⟩ | hconst
  · by_cases hji : j = i
    · subst hji
      exact hj x₀ x₁ hx
    · exfalso
      have heq := hj x₀ (Function.update x₀ i (!x₀ i)) (by simp [Function.update_of_ne hji])
      have h₀ := hc.map_answerDist x₀ i hrq
      have h₁ := hc.map_answerDist (Function.update x₀ i (!x₀ i)) i hrq
      rw [heq, h₁, Function.update_self] at h₀
      exact pure_ne_pure (by cases x₀ i <;> decide) h₀
  · exact hconst x₀ x₁

end SPIRScheme

/-! ### 2. Impossibility without shared randomness (GIKM Proposition 3.1) -/

namespace SPIRScheme

variable {ι S R Q A SRand : Type} (P : SPIRScheme ι S R Q A SRand)

/-- The servers answer independently: on every database and query tuple, the joint law of the
answers is the product of the single-server answer laws. -/
def HasIndepAnswers [Fintype S] : Prop :=
  ∀ x q a, P.answerDist x q a = ∏ s, P.serverAnswerDist s x (q s) (a s)

/-- The law of the joint query of the coalition `T`. -/
theorem eval_coalitionQuery (T : Finset S) (i : ι) :
    ProbComp.eval (P.coalitionQuery T i) = (P.queryDist i).map fun rq (s : T) => rq.2 s := by
  rw [coalitionQuery, ProbComp.eval_map]
  rfl

/-- A user-private scheme sends every single server a query whose law does not depend on the
index. -/
theorem IsUserPrivate.map_queryDist_eq {P : SPIRScheme ι S R Q A SRand} (h : P.IsUserPrivate)
    (s : S) (i₀ i₁ : ι) :
    (P.queryDist i₀).map (fun rq => rq.2 s) = (P.queryDist i₁).map (fun rq => rq.2 s) := by
  classical
  have h1 := h {s} (by simp) i₀ i₁
  rw [eval_coalitionQuery, eval_coalitionQuery] at h1
  have h2 := congrArg
    (PMF.map fun f : ({s} : Finset S) → Q => f ⟨s, Finset.mem_singleton_self s⟩) h1
  simpa only [PMF.map_comp, Function.comp_def] using h2

/-- **GIKM Proposition 3.1, general form.** If the servers answer independently (for instance,
deterministically, or from independent local coins), then no scheme with a nontrivial database
index type is simultaneously correct, user private and honest-data private. -/
theorem not_exists_spir_of_hasIndepAnswers [Fintype S] [Nontrivial ι] (hind : P.HasIndepAnswers) :
    ¬ (P.IsCorrect ∧ P.IsUserPrivate ∧ P.IsHonestDataPrivate) := by
  classical
  rintro ⟨hc, hp, hd⟩
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  rw [isHonestDataPrivate_iff] at hd
  have hsrv : ∀ i x₀ x₁, x₀ i = x₁ i → ∀ rq ∈ (P.queryDist i).support, ∀ s,
      P.serverAnswerDist s x₀ (rq.2 s) = P.serverAnswerDist s x₁ (rq.2 s) := by
    intro i x₀ x₁ hx rq hrq s
    rw [← map_answerDist_eval, ← map_answerDist_eval, hd i x₀ x₁ hx rq hrq]
  have hconst : ∀ rq ∈ (P.queryDist i₀).support, ∀ s x₀ x₁,
      P.serverAnswerDist s x₀ (rq.2 s) = P.serverAnswerDist s x₁ (rq.2 s) := by
    intro rq hrq s x₀ x₁
    have hmem : rq.2 s ∈ ((P.queryDist i₁).map fun rq => rq.2 s).support := by
      rw [← hp.map_queryDist_eq s i₀ i₁]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨rq, hrq, rfl⟩
    obtain ⟨rq', hrq', hq'⟩ := (PMF.mem_support_map_iff _ _ _).1 hmem
    calc P.serverAnswerDist s x₀ (rq.2 s)
        = P.serverAnswerDist s (Function.update x₀ i₁ (x₁ i₁)) (rq.2 s) :=
          hsrv i₀ _ _ (by rw [Function.update_of_ne hne]) rq hrq s
      _ = P.serverAnswerDist s x₁ (rq.2 s) := by
          rw [← hq']
          exact hsrv i₁ _ _ (by rw [Function.update_self]) rq' hrq' s
  obtain ⟨rq, hrq⟩ := (P.queryDist i₀).support_nonempty
  have heq : P.answerDist (fun _ => true) rq.2 = P.answerDist (fun _ => false) rq.2 := by
    ext a
    rw [hind, hind]
    exact Finset.prod_congr rfl fun s _ => by rw [hconst rq hrq s]
  have h₀ := hc.map_answerDist (fun _ => true) i₀ hrq
  rw [heq, hc.map_answerDist (fun _ => false) i₀ hrq] at h₀
  exact pure_ne_pure (by decide) h₀

/-- Independent local coins give independent answers: if the shared randomness is a tuple of
independent local coins `sr s ∼ μ s` and server `s` reads only its own coin `sr s`, then the
joint answer law is the product of the single-server answer laws. -/
theorem hasIndepAnswers_of_pi [Fintype S] {L : Type} [Finite L]
    (P : SPIRScheme ι S R Q A (S → L)) (μ : S → PMF L)
    (hsr : P.srLaw = Probability.PMF.pi μ) (f : S → (ι → Bool) → L → Q → A)
    (hloc : ∀ s x sr q, P.answer s x sr q = f s x (sr s) q) : P.HasIndepAnswers := by
  classical
  have := Fintype.ofFinite L
  intro x q a
  have hmarg : ∀ s, P.serverAnswerDist s x (q s) = (μ s).map fun l => f s x l (q s) := by
    intro s
    rw [serverAnswerDist, hsr, ← Probability.PMF.pi_map_eval μ s, PMF.map_comp]
    simp only [Function.comp_def, hloc]
  simp only [hmarg, answerDist, hsr, hloc, PMF.map_apply, tsum_fintype]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun sr _ => ?_
  rw [Fintype.prod_ite_zero, Probability.PMF.pi_apply]
  simp only [funext_iff]

/-- Deterministic servers (a point-mass law of the shared randomness) answer independently. -/
theorem hasIndepAnswers_of_eq_pure [Fintype S] (sr₀ : SRand) (hsr : P.srLaw = PMF.pure sr₀) :
    P.HasIndepAnswers := by
  classical
  intro x q a
  simp only [answerDist, serverAnswerDist, hsr, PMF.pure_map, PMF.pure_apply]
  rw [Fintype.prod_boole]
  simp only [funext_iff]

/-- **GIKM Proposition 3.1** (servers with independent local randomness): if the servers hold
only independent local coins `sr s ∼ μ s` (and server `s` reads only `sr s`), then no SPIR scheme
for a nontrivial database index type is correct, user private and honest-data private. -/
theorem not_exists_spir_of_indep_serverRand [Fintype S] [Nontrivial ι] {L : Type} [Finite L]
    (P : SPIRScheme ι S R Q A (S → L)) (μ : S → PMF L)
    (hsr : P.srLaw = Probability.PMF.pi μ) (f : S → (ι → Bool) → L → Q → A)
    (hloc : ∀ s x sr q, P.answer s x sr q = f s x (sr s) q) :
    ¬ (P.IsCorrect ∧ P.IsUserPrivate ∧ P.IsHonestDataPrivate) :=
  P.not_exists_spir_of_hasIndepAnswers (hasIndepAnswers_of_pi P μ hsr f hloc)

/-- **GIKM Proposition 3.1** (deterministic servers): without randomness shared by the servers,
no SPIR scheme for a nontrivial database index type is correct, user private and honest-data
private. -/
theorem not_exists_spir_of_deterministic [Finite S] [Nontrivial ι] (sr₀ : SRand)
    (hsr : P.srLaw = PMF.pure sr₀) :
    ¬ (P.IsCorrect ∧ P.IsUserPrivate ∧ P.IsHonestDataPrivate) :=
  have := Fintype.ofFinite S
  P.not_exists_spir_of_hasIndepAnswers (P.hasIndepAnswers_of_eq_pure sr₀ hsr)

/-- A PIR scheme viewed as a SPIR scheme whose servers use no randomness. -/
noncomputable def ofPIR (P : PIR.Scheme ι S R Q A) : SPIRScheme ι S R Q A Unit where
  query := P.query
  srLaw := PMF.pure ()
  answer s x _ q := P.answer s x q
  reconstruct := P.reconstruct

/-- A correct PIR scheme gives a correct SPIR scheme with deterministic servers. -/
theorem isCorrect_ofPIR {P : PIR.Scheme ι S R Q A} (h : P.IsCorrect) : (ofPIR P).IsCorrect := by
  rw [isCorrect_iff]
  rintro x i ⟨r, q⟩ hrq _ _
  exact h.reconstruct_eq x i hrq

/-- A `t`-private PIR scheme gives a `t`-private SPIR scheme with deterministic servers. -/
theorem isTPrivate_ofPIR {P : PIR.Scheme ι S R Q A} {t : ℕ} (h : P.IsTPrivate t) :
    (ofPIR P).IsTPrivate t := fun T hT i₀ i₁ => by
  have h' := h.eval_coalitionQuery_eq T hT i₀ i₁
  rw [PIR.Scheme.eval_coalitionQuery, PIR.Scheme.eval_coalitionQuery] at h'
  rw [eval_coalitionQuery, eval_coalitionQuery]
  exact h'

/-- **Every correct and private PIR scheme leaks data to the honest user** (GIKM Proposition 3.1
for deterministic servers): with at least two entries, the answers of a correct, private
deterministic PIR scheme depend on entries other than the requested one. -/
theorem not_isHonestDataPrivate_ofPIR [Finite S] [Nontrivial ι] {P : PIR.Scheme ι S R Q A}
    (hc : P.IsCorrect) (hp : P.IsPrivate) : ¬ (ofPIR P).IsHonestDataPrivate := fun hd =>
  (ofPIR P).not_exists_spir_of_deterministic () rfl
    ⟨isCorrect_ofPIR hc, isTPrivate_ofPIR (PIR.Scheme.isTPrivate_one_iff.mpr hp), hd⟩

end SPIRScheme

/-! ### 3. Zero-sum shared masks: from linear PIR to semi-honest SPIR -/

section ZeroSum

variable {S G : Type} [Fintype S] [DecidableEq S] [AddCommGroup G]

/-- Correct the coordinate `s₀` of `m` so that all coordinates sum to `c`. -/
def fixSum (s₀ : S) (c : G) (m : S → G) : S → G :=
  m + Pi.single s₀ (c - ∑ s, m s)

/-- Unfolding of `fixSum`. -/
theorem fixSum_def (s₀ : S) (c : G) (m : S → G) :
    fixSum s₀ c m = m + Pi.single s₀ (c - ∑ s, m s) := by
  rw [fixSum]

/-- The coordinates of `fixSum s₀ c m` sum to `c`. -/
theorem sum_fixSum (s₀ : S) (c : G) (m : S → G) : ∑ s, fixSum s₀ c m s = c := by
  simp only [fixSum, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, ite_true]
  abel

/-- Shifting a corrected tuple by `v` is correcting the shifted tuple to the shifted sum. -/
theorem add_fixSum (s₀ : S) (c : G) (v m : S → G) :
    v + fixSum s₀ c m = fixSum s₀ (∑ s, v s + c) (v + m) := by
  simp only [fixSum, Pi.add_apply, Finset.sum_add_distrib]
  rw [show ∑ s, v s + c - (∑ s, v s + ∑ s, m s) = c - ∑ s, m s by abel, add_assoc]

variable [Fintype G]

/-- The law of a uniformly random tuple conditioned to sum to `c`: draw a uniform tuple and correct
its coordinate `s₀`. -/
noncomputable def fixSumDist (s₀ : S) (c : G) : PMF (S → G) :=
  (Probability.PMF.uniformOfFintype (S → G)).map (fixSum s₀ c)

/-- The shared zero-sum mask: uniform on the tuples summing to `0`. -/
noncomputable def zeroSumMaskDist (s₀ : S) : PMF (S → G) :=
  fixSumDist s₀ 0

/-- Every possible tuple of `fixSumDist s₀ c` sums to `c`. -/
theorem sum_eq_of_mem_support_fixSumDist {s₀ : S} {c : G} {m : S → G}
    (hm : m ∈ (fixSumDist s₀ c).support) : ∑ s, m s = c := by
  obtain ⟨m', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
  exact sum_fixSum _ _ _

/-- **Exact uniformity on the fiber.** `fixSumDist s₀ c` gives every tuple with sum `c` the same
mass `|G| / |G| ^ |S|` (that is, `1 / |G| ^ (|S| - 1)`), and every other tuple mass `0`. -/
theorem fixSumDist_apply [DecidableEq G] (s₀ : S) (c : G) (m : S → G) :
    fixSumDist s₀ c m =
      if ∑ s, m s = c then (Fintype.card G : ℝ≥0∞) / Fintype.card (S → G) else 0 := by
  rw [fixSumDist, Probability.PMF.uniformOfFintype_map_apply]
  split_ifs with hm
  · congr 1
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (α := G) ?_]
    exact
      { toFun := fun g => ⟨Function.update m s₀ g, by
          funext s
          by_cases hs : s = s₀
          · subst hs
            simp only [fixSum, Pi.add_apply, Function.update_self, Pi.single_eq_same]
            rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
              ← hm, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
            abel
          · simp [fixSum, Function.update_of_ne hs, Pi.single_eq_of_ne hs]⟩
        invFun := fun m' => m'.1 s₀
        left_inv := fun g => by simp
        right_inv := fun ⟨m', hm'⟩ => by
          subst hm'
          ext s
          by_cases hs : s = s₀
          · subst hs
            simp
          · simp [fixSum, Function.update_of_ne hs, Pi.single_eq_of_ne hs] }
  · have h0 : Nat.card {a // fixSum s₀ c a = m} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨m', hm'⟩ => hm (hm' ▸ sum_fixSum _ _ _)⟩)
    rw [h0]
    simp

/-- Shifting a zero-sum mask by `v` gives the uniform law on the tuples summing to `∑ v`. -/
theorem map_add_zeroSumMaskDist (s₀ : S) (v : S → G) :
    (zeroSumMaskDist s₀).map (v + ·) = fixSumDist s₀ (∑ s, v s) := by
  rw [zeroSumMaskDist, fixSumDist, fixSumDist, PMF.map_comp]
  have h : ((v + ·) ∘ fixSum s₀ (0 : G)) = fixSum s₀ (∑ s, v s) ∘ (Equiv.addLeft v) := by
    funext m
    simp [add_fixSum]
  rw [h, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv]

end ZeroSum

section LinearCompiler

variable {ι S R Q G : Type} [Fintype S] [DecidableEq S] [AddCommGroup G] [Fintype G]

/-- Linear reconstruction data for a PIR scheme with answers in an abelian group `G`: the user
reconstructs from a weighted sum `∑ s, weight s (a s)` of the answers (weights are additive
automorphisms of `G`), and on honest queries for `i` this weighted sum is `value (x i)`. -/
structure LinearRecon (P : PIR.Scheme ι S R Q G) where
  /-- The reconstruction weight of each server. -/
  weight : S → G ≃+ G
  /-- The decoder of the weighted sum. -/
  decode : ι → R → G → Bool
  /-- The weighted sum of the honest answers as a function of the requested entry. -/
  value : Bool → G
  /-- Reconstruction factors through the weighted sum of the answers. -/
  reconstruct_eq : ∀ i r a, P.reconstruct i r a = decode i r (∑ s, weight s (a s))
  /-- On honest queries the weighted sum of the answers is determined by the requested entry. -/
  sum_answer_eq : ∀ x i r q, (r, q) ∈ (ProbComp.eval (P.query i)).support →
    ∑ s, weight s (P.answer s x (q s)) = value (x i)

variable (P : PIR.Scheme ι S R Q G) (L : LinearRecon P)

/-- **The zero-sum masking compiler** (GIKM, semi-honest user): the servers share a uniformly random
mask `m` with `∑ m = 0`, and server `s` adds `(weight s)⁻¹ (m s)` to its answer. -/
noncomputable def linearPIRToSPIR (s₀ : S) : SPIRScheme ι S R Q G (S → G) where
  query := P.query
  srLaw := zeroSumMaskDist s₀
  answer s x m q := P.answer s x q + (L.weight s).symm (m s)
  reconstruct := P.reconstruct

variable {P} (s₀ : S)

/-- **The zero-sum masking compiler preserves correctness**: the masks cancel in the weighted
sum of the answers. -/
theorem isCorrect_linearPIRToSPIR (hP : P.IsCorrect) : (linearPIRToSPIR P L s₀).IsCorrect := by
  rw [SPIRScheme.isCorrect_iff]
  rintro x i ⟨r, q⟩ hrq m hm
  have hsum := sum_eq_of_mem_support_fixSumDist (s₀ := s₀) (c := 0) hm
  change P.reconstruct i r (fun s => P.answer s x (q s) + (L.weight s).symm (m s)) = x i
  rw [L.reconstruct_eq]
  simp only [map_add, AddEquiv.apply_symm_apply, Finset.sum_add_distrib, hsum, add_zero]
  rw [← L.reconstruct_eq]
  exact hP.reconstruct_eq x i hrq

/-- **The zero-sum masking compiler preserves `t`-privacy**: the queries are unchanged. -/
theorem isTPrivate_linearPIRToSPIR {t : ℕ} (hP : P.IsTPrivate t) :
    (linearPIRToSPIR P L s₀).IsTPrivate t :=
  fun T hT i₀ i₁ => by
    have h := hP.eval_coalitionQuery_eq T hT i₀ i₁
    rw [PIR.Scheme.eval_coalitionQuery, PIR.Scheme.eval_coalitionQuery] at h
    rw [SPIRScheme.eval_coalitionQuery, SPIRScheme.eval_coalitionQuery]
    exact h

/-- The answer law of the compiled scheme is the image of the uniform law on the tuples whose sum
is the weighted sum of the honest answers. -/
theorem answerDist_linearPIRToSPIR (x : ι → Bool) (q : S → Q) :
    (linearPIRToSPIR P L s₀).answerDist x q =
      (fixSumDist s₀ (∑ s, L.weight s (P.answer s x (q s)))).map
        fun u s => (L.weight s).symm (u s) := by
  rw [← map_add_zeroSumMaskDist, PMF.map_comp]
  simp only [SPIRScheme.answerDist, linearPIRToSPIR]
  congr 1
  funext m s
  simp

/-- Every possible answer tuple of the compiled scheme has the weighted sum of the honest
answers. -/
theorem sum_weight_eq_of_mem_support_answerDist {x : ι → Bool} {q : S → Q} {a : S → G}
    (ha : a ∈ ((linearPIRToSPIR P L s₀).answerDist x q).support) :
    ∑ s, L.weight s (a s) = ∑ s, L.weight s (P.answer s x (q s)) := by
  rw [answerDist_linearPIRToSPIR, PMF.support_map] at ha
  obtain ⟨u, hu, rfl⟩ := ha
  simpa using sum_eq_of_mem_support_fixSumDist hu

/-- Answer laws with different weighted sums are different. -/
theorem answerDist_linearPIRToSPIR_ne {x₀ x₁ : ι → Bool} {q : S → Q}
    (h : ∑ s, L.weight s (P.answer s x₀ (q s)) ≠ ∑ s, L.weight s (P.answer s x₁ (q s))) :
    (linearPIRToSPIR P L s₀).answerDist x₀ q ≠ (linearPIRToSPIR P L s₀).answerDist x₁ q := by
  intro he
  obtain ⟨a, ha⟩ := ((linearPIRToSPIR P L s₀).answerDist x₀ q).support_nonempty
  have ha' := ha
  rw [he] at ha'
  exact h ((sum_weight_eq_of_mem_support_answerDist L s₀ ha).symm.trans
    (sum_weight_eq_of_mem_support_answerDist L s₀ ha'))

/-- **The zero-sum masking compiler gives honest-data privacy**: on an honest query for `i`, the
answers are uniform on the tuples whose weighted sum is `value (x i)`. -/
theorem isHonestDataPrivate_linearPIRToSPIR : (linearPIRToSPIR P L s₀).IsHonestDataPrivate := by
  rw [SPIRScheme.isHonestDataPrivate_iff]
  rintro i x₀ x₁ hx ⟨r, q⟩ hrq
  rw [answerDist_linearPIRToSPIR, answerDist_linearPIRToSPIR, L.sum_answer_eq x₀ i r q hrq,
    L.sum_answer_eq x₁ i r q hrq, hx]

end LinearCompiler

/-! ### 4. Instances: the CGKS two-server, subcube and Shamir schemes -/

section Instances

/-- Multiplication on the right by a nonzero field element, as an additive automorphism. -/
def mulRightAddEquiv {F : Type} [Field F] (c : F) (hc : c ≠ 0) : F ≃+ F where
  toFun g := g * c
  invFun g := g * c⁻¹
  left_inv g := by simp [hc]
  right_inv g := by simp [hc]
  map_add' a b := add_mul a b c

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- Linear reconstruction data for the CGKS two-server scheme: the user adds the two answers. -/
noncomputable def twoServerLinearRecon : LinearRecon (PIR.twoServer ι) where
  weight _ := AddEquiv.refl Bool
  decode _ _ g := g
  value b := b
  reconstruct_eq i r a := by
    simp [PIR.reconstruct_twoServer, add_comm]
  sum_answer_eq x i r q hrq := by
    have h := PIR.isCorrect_twoServer.reconstruct_eq x i hrq
    rw [PIR.reconstruct_twoServer] at h
    simpa [Fintype.sum_bool, add_comm] using h

/-- The semi-honest two-server SPIR scheme: CGKS two-server PIR with a shared zero-sum mask. -/
noncomputable def twoServerSPIR : SPIRScheme ι Bool Unit (ι → Bool) Bool (Bool → Bool) :=
  linearPIRToSPIR (PIR.twoServer ι) (twoServerLinearRecon ι) false

variable {ι}

/-- The masked two-server scheme is correct. -/
theorem isCorrect_twoServerSPIR : (twoServerSPIR ι).IsCorrect :=
  isCorrect_linearPIRToSPIR _ _ PIR.isCorrect_twoServer

/-- The masked two-server scheme is user private. -/
theorem isUserPrivate_twoServerSPIR : (twoServerSPIR ι).IsUserPrivate :=
  isTPrivate_linearPIRToSPIR _ _ (PIR.Scheme.isTPrivate_one_iff.mpr PIR.isPrivate_twoServer)

/-- The masked two-server scheme is data private against honest users. -/
theorem isHonestDataPrivate_twoServerSPIR : (twoServerSPIR ι).IsHonestDataPrivate :=
  isHonestDataPrivate_linearPIRToSPIR _ _

/-- The query tuple `(0, e_{i₀} + e_{i₁})` of a malicious user of `twoServerSPIR`. -/
def twoServerParityQuery (i₀ i₁ : ι) : Bool → ι → Bool :=
  fun b => if b then Pi.single i₀ true + Pi.single i₁ true else 0

private theorem sum_twoServer_parityQuery (i₀ i₁ : ι) (x : ι → Bool) :
    ∑ s, (twoServerLinearRecon ι).weight s
      ((PIR.twoServer ι).answer s x (twoServerParityQuery i₀ i₁ s)) = x i₀ + x i₁ := by
  have h1 : ∀ b : Bool, b * true = b := by decide
  simp [twoServerLinearRecon, twoServerParityQuery, PIR.answer_twoServer,
    BitString.hadamardCode_apply, dotProduct_add, h1]

/-- **Naive zero-sum masking is not secure against a malicious user**: on the query tuple
`(0, e_{i₀} + e_{i₁})` the answers of `twoServerSPIR` reveal the parity `x i₀ + x i₁`, which is
not a function of any single entry. -/
theorem not_isMaliciousDataPrivate_twoServerZeroSum [Nontrivial ι] :
    ¬ (twoServerSPIR ι).IsMaliciousDataPrivate := by
  intro hm
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  have hval : ∀ x : ι → Bool, ∑ s, (twoServerLinearRecon ι).weight s
      ((PIR.twoServer ι).answer s x (twoServerParityQuery i₀ i₁ s)) = x i₀ + x i₁ :=
    sum_twoServer_parityQuery i₀ i₁
  have hne' : ∀ k, (k = i₀ ∨ k = i₁) →
      (twoServerSPIR ι).answerDist (fun _ => false) (twoServerParityQuery i₀ i₁) ≠
        (twoServerSPIR ι).answerDist (Pi.single k true) (twoServerParityQuery i₀ i₁) := by
    rintro k hk
    refine answerDist_linearPIRToSPIR_ne _ _ ?_
    rw [hval, hval]
    have h0 : (0 : Bool) = false := rfl
    rcases hk with rfl | rfl
    · simp [Pi.single_eq_of_ne hne.symm, h0]
    · simp [Pi.single_eq_of_ne hne, h0]
  rcases hm (twoServerParityQuery i₀ i₁) with ⟨j, hj⟩ | hc
  · by_cases hj₀ : j = i₀
    · subst hj₀
      exact hne' i₁ (Or.inr rfl) (hj _ _ (by simp [Pi.single_eq_of_ne hne]; rfl))
    · exact hne' i₀ (Or.inl rfl) (hj _ _ (by simp [Pi.single_eq_of_ne hj₀]; rfl))
  · exact hne' i₀ (Or.inl rfl) (hc _ _)

end Instances

section CubeShamir

variable (D ι : Type) [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

/-- Linear reconstruction data for the CGKS subcube scheme: the user adds all `2 ^ |D|`
answers. -/
noncomputable def cubeLinearRecon : LinearRecon (PIR.cube D ι) where
  weight _ := AddEquiv.refl Bool
  decode _ _ g := g
  value b := b
  reconstruct_eq i r a := by simp [PIR.reconstruct_cube]
  sum_answer_eq x i r q hrq := by
    have h := PIR.isCorrect_cube.reconstruct_eq x i hrq
    rw [PIR.reconstruct_cube] at h
    simpa using h

/-- The semi-honest `2 ^ |D|`-server SPIR scheme: CGKS subcube PIR with a shared zero-sum mask. -/
noncomputable def cubeSPIR :
    SPIRScheme (D → ι) (D → Bool) Unit (D → ι → Bool) Bool ((D → Bool) → Bool) :=
  linearPIRToSPIR (PIR.cube D ι) (cubeLinearRecon D ι) fun _ => false

variable {D ι}

/-- The masked subcube scheme is correct. -/
theorem isCorrect_cubeSPIR : (cubeSPIR D ι).IsCorrect :=
  isCorrect_linearPIRToSPIR _ _ PIR.isCorrect_cube

/-- The masked subcube scheme is user private. -/
theorem isUserPrivate_cubeSPIR : (cubeSPIR D ι).IsUserPrivate :=
  isTPrivate_linearPIRToSPIR _ _ (PIR.Scheme.isTPrivate_one_iff.mpr PIR.isPrivate_cube)

/-- The masked subcube scheme is data private against honest users. -/
theorem isHonestDataPrivate_cubeSPIR : (cubeSPIR D ι).IsHonestDataPrivate :=
  isHonestDataPrivate_linearPIRToSPIR _ _

open Cslib.Crypto.Protocols.SecretSharing

variable {F S : Type} [Field F] [Fintype F] [Fintype S] [DecidableEq S] (ι)

/-- Linear reconstruction data for linear Shamir PIR: the user interpolates at `0`, a linear
combination of the answers with nonzero Lagrange weights. -/
noncomputable def shamirLinearRecon (params : Shamir.Params F S) :
    LinearRecon (PIR.shamir ι params) where
  weight s := mulRightAddEquiv (Shamir.Polynomial.lagrangeWeightAtZero params.point s)
    (Shamir.Polynomial.lagrangeWeightAtZero_ne_zero params.point_injective params.point_nonzero s)
  decode _ _ g := open scoped Classical in decide (g = 1)
  value b := if b then 1 else 0
  reconstruct_eq i r a := by
    rw [PIR.reconstruct_shamir, Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero]
    rfl
  sum_answer_eq x i r q hrq := by
    have h := PIR.reconstruct_answer_shamir params x i hrq
    rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at h
    exact h

/-- The semi-honest `t`-private SPIR scheme: linear Shamir PIR with a shared zero-sum mask (scaled
by the inverse Lagrange weights). -/
noncomputable def shamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    SPIRScheme ι S Unit (ι → F) F (S → F) :=
  linearPIRToSPIR (PIR.shamir ι params) (shamirLinearRecon ι params) s₀

variable {ι}

/-- The masked Shamir scheme is correct. -/
theorem isCorrect_shamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    (shamirSPIR ι params s₀).IsCorrect :=
  isCorrect_linearPIRToSPIR _ _ (PIR.isCorrect_shamir params)

/-- The masked Shamir scheme is `t`-private for `t = params.threshold`. -/
theorem isTPrivate_shamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    (shamirSPIR ι params s₀).IsTPrivate params.threshold :=
  isTPrivate_linearPIRToSPIR _ _ (PIR.isTPrivate_shamir params)

/-- The masked Shamir scheme is data private against honest users. -/
theorem isHonestDataPrivate_shamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    (shamirSPIR ι params s₀).IsHonestDataPrivate :=
  isHonestDataPrivate_linearPIRToSPIR _ _

end CubeShamir

/-! ### 5. Non-vacuity witnesses -/

section Witnesses

/-- Proposition 3.1 bites on a genuine scheme: CGKS two-server PIR on `Fin 2` is correct and
private, so with deterministic servers it leaks data to the honest user. -/
example : (SPIRScheme.ofPIR (PIR.twoServer (Fin 2))).IsCorrect ∧
    (SPIRScheme.ofPIR (PIR.twoServer (Fin 2))).IsUserPrivate ∧
    ¬ (SPIRScheme.ofPIR (PIR.twoServer (Fin 2))).IsHonestDataPrivate :=
  ⟨SPIRScheme.isCorrect_ofPIR PIR.isCorrect_twoServer,
    SPIRScheme.isTPrivate_ofPIR (PIR.Scheme.isTPrivate_one_iff.mpr PIR.isPrivate_twoServer),
    SPIRScheme.not_isHonestDataPrivate_ofPIR PIR.isCorrect_twoServer PIR.isPrivate_twoServer⟩

/-- Shared randomness suffices against honest users but not against malicious ones: the masked
two-server scheme on `Fin 2`. -/
example : (twoServerSPIR (Fin 2)).IsCorrect ∧ (twoServerSPIR (Fin 2)).IsUserPrivate ∧
    (twoServerSPIR (Fin 2)).IsHonestDataPrivate ∧
    ¬ (twoServerSPIR (Fin 2)).IsMaliciousDataPrivate :=
  ⟨isCorrect_twoServerSPIR, isUserPrivate_twoServerSPIR, isHonestDataPrivate_twoServerSPIR,
    not_isMaliciousDataPrivate_twoServerZeroSum⟩

/-- The masked four-server subcube scheme on the cube `Fin 2 → Fin 2`. -/
example : (cubeSPIR (Fin 2) (Fin 2)).IsCorrect ∧ (cubeSPIR (Fin 2) (Fin 2)).IsUserPrivate ∧
    (cubeSPIR (Fin 2) (Fin 2)).IsHonestDataPrivate :=
  ⟨isCorrect_cubeSPIR, isUserPrivate_cubeSPIR, isHonestDataPrivate_cubeSPIR⟩

/-- The masked `1`-private two-server Shamir scheme over `ZMod 3`. -/
example : (shamirSPIR (Fin 2) (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3) (by norm_num)
      (by norm_num)) 0).IsCorrect ∧
    (shamirSPIR (Fin 2) (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3) (by norm_num)
      (by norm_num)) 0).IsTPrivate 1 ∧
    (shamirSPIR (Fin 2) (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3) (by norm_num)
      (by norm_num)) 0).IsHonestDataPrivate :=
  ⟨isCorrect_shamirSPIR _ _, by
    have h := isTPrivate_shamirSPIR (ι := Fin 2)
      (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3) (by norm_num) (by norm_num)) 0
    rwa [PIR.threshold_zmodShamirParams] at h,
    isHonestDataPrivate_shamirSPIR _ _⟩

end Witnesses

end PaperLib.InformationTheory.Cryptography.SymmetricPIR.GIKM
