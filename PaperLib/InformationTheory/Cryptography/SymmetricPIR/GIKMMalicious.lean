module

public import PaperLib.InformationTheory.Cryptography.SymmetricPIR.GIKM
public import PaperLib.InformationTheory.Cryptography.ConditionalDisclosure.Basic

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support

/-!
# Malicious-user multi-server SPIR from conditional disclosure of secrets

Zero-sum masking (`SymmetricPIR.GIKM`) protects the database only against honest users: a malicious
user can send query tuples that no honest user sends and learn a function of several entries
(`not_isMaliciousDataPrivate_twoServerZeroSum`). Gertner, Ishai, Kushilevitz and Malkin
[GIKM2000] repair this with *conditional disclosure of secrets* (CDS): the masks are disclosed to
the user only on query tuples that an honest user could have sent. This module formalizes that
compiler on top of `SymmetricPIR.GIKM`.

1. **Multi-party CDS** (`CDSScheme`). Parties `s : S` hold inputs `x s`, a common secret and shared
   randomness; each sends one message to a referee who knows `x`. On inputs satisfying the
   predicate the referee decodes the secret (`correct`); otherwise the joint law of the messages
   does not depend on the secret (`secure`).
2. **The truth-table CDS** (`truthTableCDS`). For an arbitrary predicate on finite inputs: for every
   input tuple `a` the parties additively share the secret, and party `s` reveals its share for `a`
   only if `a` satisfies the predicate and agrees with its input at `s`, sending fresh randomness
   otherwise. Security is a measure-preserving shift of the share masks.
3. **The PIR + CDS compiler** (`pirCDSCompiler`). For a PIR scheme with linear reconstruction
   (`LinearRecon`) and a CDS for the predicate `HonestQuery P` (the query tuple is in the support of
   an honest query), the servers share a uniform mask tuple `m`; server `s` returns its masked
   answer and its CDS message for the secret `∑ m`. The compiled scheme is correct, keeps the
   `t`-privacy of the PIR scheme, and is data private against malicious users
   (`isMaliciousDataPrivate_pirCDSCompiler`): on an honest query tuple for `i` the answers depend
   only on `x i`, and on any other tuple not on the database at all.
4. **Instances.** Malicious-user two-server SPIR from CGKS two-server PIR
   (`maliciousTwoServerSPIR`; honest two-server query tuples are exactly the pairs adding up to a
   unit vector, `honestQuery_twoServer_iff`) and malicious-user `t`-private SPIR from linear Shamir
   PIR (`maliciousShamirSPIR`).
5. **Bridge to entropic CDS** (`CDSScheme.toEntropicCDSScheme`,
   `CDSScheme.toEntropicCDSScheme_isCDSScheme`). A two-party CDS over field vectors with uniform
   shared randomness is a valid `EntropicCDSScheme` for the characteristic graph of its predicate.

## Main definitions

* `CDSScheme`, `TruthTableRand`, `truthTableMsg`, `truthTableCDS`.
* `HonestQuery`, `pirCDSCompiler`, `maskedAnswerDist`.
* `maliciousTwoServerSPIR`, `maliciousShamirSPIR`.
* `CDSScheme.toEntropicCDSScheme`, `bitEqPred`, `bitEqCDS`.

## Main results

* `isCorrect_pirCDSCompiler`, `isTPrivate_pirCDSCompiler`,
  `isMaliciousDataPrivate_pirCDSCompiler`, `isHonestDataPrivate_pirCDSCompiler`.
* `honestQuery_twoServer_iff`.
* `isCorrect_maliciousTwoServerSPIR`, `isUserPrivate_maliciousTwoServerSPIR`,
  `isMaliciousDataPrivate_maliciousTwoServerSPIR`, `isCorrect_maliciousShamirSPIR`,
  `isTPrivate_maliciousShamirSPIR`, `isMaliciousDataPrivate_maliciousShamirSPIR`.
* `CDSScheme.toEntropicCDSScheme_isCDSScheme`.

## Implementation notes

* The CDS used in the instances is the generic truth-table CDS, whose randomness and messages are
  indexed by all input tuples. GIKM use communication-efficient linear CDS schemes for the specific
  predicates (validity of the PIR queries); correctness and security are formalized here, but not
  GIKM's communication bounds.
* The CDS predicate is the support of the honest query generator itself (`HonestQuery`), so the
  compiler needs no separate description of valid queries; for the two-server scheme it is
  characterized explicitly by `honestQuery_twoServer_iff`.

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

/-! ### 1. Multi-party conditional disclosure of secrets -/

/-- A perfect conditional disclosure of secrets (CDS) scheme for the predicate `pred` on input
tuples `x : S → X`: party `s` holds `x s`, the secret and the shared randomness, and sends one
message to a referee who knows `x`. -/
structure CDSScheme (S X Secret CRand Msg : Type) (pred : (S → X) → Prop) where
  /-- The law of the randomness shared by the parties (hidden from the referee). -/
  srLaw : PMF CRand
  /-- The message of party `s` with input `xs`, secret `σ` and shared randomness `c`. -/
  msg : S → X → Secret → CRand → Msg
  /-- The referee's decoder. -/
  decode : (S → X) → (S → Msg) → Secret
  /-- Correctness: on inputs satisfying `pred`, the referee recovers the secret. -/
  correct : ∀ x, pred x → ∀ σ, ∀ c ∈ srLaw.support, decode x (fun j => msg j (x j) σ c) = σ
  /-- Security: on inputs violating `pred`, the messages carry no information on the secret. -/
  secure : ∀ x, ¬ pred x → ∀ σ₀ σ₁,
    srLaw.map (fun c j => msg j (x j) σ₀ c) = srLaw.map (fun c j => msg j (x j) σ₁ c)

/-! ### 2. The truth-table CDS for an arbitrary predicate -/

section TruthTable

variable {S X G : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [AddCommGroup G] [Fintype G]

omit [Fintype G] in
private theorem fixSum_shift_apply (s₀ t j : S) (hj : j ≠ t) (σ₀ σ₁ : G) (z : S → G) :
    fixSum s₀ σ₁ (z + (Pi.single s₀ (σ₀ - σ₁) - Pi.single t (σ₀ - σ₁))) j =
      fixSum s₀ σ₀ z j := by
  simp only [fixSum_def, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true, sub_self, add_zero,
    Pi.single_eq_of_ne hj, sub_zero]
  by_cases hjs : j = s₀
  · subst hjs
    simp only [Pi.single_eq_same]
    abel
  · simp [Pi.single_eq_of_ne hjs]

/-- The shared randomness of the truth-table CDS: share masks and fresh padding values, one per
input tuple and party. -/
abbrev TruthTableRand (S X G : Type) : Type :=
  ((S → X) → S → G) × ((S → X) → S → G)

/-- The message of party `s` with input `xs` in the truth-table CDS: for every input tuple `a`, its
additive share `fixSum s₀ σ (c.1 a) s` of the secret if `pred a` holds and `a s = xs`, and the fresh
value `c.2 a s` otherwise. -/
def truthTableMsg (pred : (S → X) → Prop) [DecidablePred pred] (s₀ s : S) (xs : X) (σ : G)
    (c : TruthTableRand S X G) (a : S → X) : G :=
  if pred a ∧ a s = xs then fixSum s₀ σ (c.1 a) s else c.2 a s

omit [Fintype X] [Fintype G] in
private theorem truthTableMsg_shift (pred : (S → X) → Prop) [DecidablePred pred] (s₀ : S)
    {x : S → X} (hx : ¬ pred x) (σ₀ σ₁ : G) (c : TruthTableRand S X G) :
    (fun j => truthTableMsg pred s₀ j (x j) σ₁
      (c.1 + fun a => if h : ∃ s, a s ≠ x s then
        Pi.single s₀ (σ₀ - σ₁) - Pi.single h.choose (σ₀ - σ₁) else 0, c.2)) =
      fun j => truthTableMsg pred s₀ j (x j) σ₀ c := by
  funext j a
  by_cases ha : pred a ∧ a j = x j
  · have hex : ∃ s, a s ≠ x s := by
      by_contra hno
      exact hx (funext (fun s => not_not.mp (fun h => hno ⟨s, h⟩)) ▸ ha.1)
    have hj : j ≠ hex.choose := fun hjc => hex.choose_spec (hjc ▸ ha.2)
    simp only [truthTableMsg, ha, and_self, ite_true, Pi.add_apply, hex, ↓reduceDIte]
    exact fixSum_shift_apply s₀ _ j hj σ₀ σ₁ (c.1 a)
  · simp only [truthTableMsg, ha, ite_false]

/-- **The truth-table CDS** for an arbitrary predicate `pred` on `S → X`: for every input tuple
`a`, the parties additively share the secret with fresh shares `fixSum s₀ σ (z a)`; party `s` sends
its share for `a` when `pred a` holds and `a s = x s`, and a fresh random value `r a s` otherwise.
The referee adds the shares for `a = x`. -/
noncomputable def truthTableCDS (pred : (S → X) → Prop) [DecidablePred pred] (s₀ : S) :
    CDSScheme S X G (TruthTableRand S X G) ((S → X) → G) pred where
  srLaw := Probability.PMF.uniformOfFintype _
  msg := truthTableMsg pred s₀
  decode x m := ∑ s, m s x
  correct x hx σ c _ := by simp [truthTableMsg, hx, sum_fixSum]
  secure x hx σ₀ σ₁ := by
    classical
    let Ψ : TruthTableRand S X G ≃ TruthTableRand S X G :=
      (Equiv.addRight fun a => if h : ∃ s, a s ≠ x s then
        Pi.single s₀ (σ₀ - σ₁) - Pi.single h.choose (σ₀ - σ₁) else 0).prodCongr (Equiv.refl _)
    calc (Probability.PMF.uniformOfFintype _).map
          (fun c j => truthTableMsg pred s₀ j (x j) σ₀ c)
        = (Probability.PMF.uniformOfFintype _).map
          ((fun c j => truthTableMsg pred s₀ j (x j) σ₁ c) ∘ Ψ) := by
          congr 1
          funext c
          exact (truthTableMsg_shift pred s₀ hx σ₀ σ₁ c).symm
      _ = _ := by rw [← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv]

end TruthTable

/-! ### 3. From linear PIR and CDS to malicious-user SPIR (GIKM Theorems 3.3 and 4.1) -/

section Compiler

variable {ι S R Q G CRand Msg : Type} [Fintype S] [DecidableEq S] [AddCommGroup G] [Fintype G]

/-- A query tuple is *honest* for the PIR scheme `P` when an honest user can send it, for some
index and some retained state. -/
def HonestQuery (P : PIR.Scheme ι S R Q G) (q : S → Q) : Prop :=
  ∃ i r, (r, q) ∈ (ProbComp.eval (P.query i)).support

variable (P : PIR.Scheme ι S R Q G) (L : LinearRecon P)
  (cds : CDSScheme S Q G CRand Msg (HonestQuery P))

/-- **The PIR + CDS compiler** (GIKM Theorems 3.3 and 4.1): the servers share a uniform mask tuple
`m` and CDS randomness `c`; server `s` returns its masked PIR answer
`answer s x (q s) + (weight s)⁻¹ (m s)` together with its CDS message disclosing the total mask
`∑ m` under the condition that the query tuple is honest. The user recovers `∑ m` and unmasks the
weighted sum of the answers. -/
noncomputable def pirCDSCompiler :
    SPIRScheme ι S (R × (S → Q)) Q (G × Msg) ((S → G) × CRand) where
  query i := (fun rq => (rq, rq.2)) <$> P.query i
  srLaw := (Probability.PMF.uniformOfFintype (S → G)).bind fun m => cds.srLaw.map (m, ·)
  answer s x sr q := (P.answer s x q + (L.weight s).symm (sr.1 s), cds.msg s q (∑ j, sr.1 j) sr.2)
  reconstruct i st a :=
    L.decode i st.1 (∑ s, L.weight s (a s).1 - cds.decode st.2 fun s => (a s).2)

/-- The compiled user keeps its queries in its state. -/
theorem queryDist_pirCDSCompiler (i : ι) :
    (pirCDSCompiler P L cds).queryDist i =
      (ProbComp.eval (P.query i)).map fun rq => (rq, rq.2) := by
  rw [SPIRScheme.queryDist_eq]
  simp only [pirCDSCompiler, ProbComp.eval_map]

/-- The CDS part of every possible shared randomness is possible for the CDS. -/
theorem mem_support_srLaw_pirCDSCompiler {sr : (S → G) × CRand}
    (hsr : sr ∈ (pirCDSCompiler P L cds).srLaw.support) : sr.2 ∈ cds.srLaw.support := by
  simp only [pirCDSCompiler, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hsr
  obtain ⟨m, -, c, hc, rfl⟩ := hsr
  exact hc

/-- The answer law of the compiled scheme on the query tuple `q` when the weighted sum of the
honest answers is `σ`: uniform masked answers, with the CDS disclosing `∑ u - σ`. -/
noncomputable def maskedAnswerDist (q : S → Q) (σ : G) : PMF (S → G × Msg) :=
  (Probability.PMF.uniformOfFintype (S → G)).bind fun u =>
    cds.srLaw.map fun c s => ((L.weight s).symm (u s), cds.msg s (q s) (∑ j, u j - σ) c)

variable {P}

/-- **The PIR + CDS compiler preserves correctness**: on honest queries the CDS discloses the
total mask, which the user subtracts from the weighted sum of the answers. -/
theorem isCorrect_pirCDSCompiler (hP : P.IsCorrect) : (pirCDSCompiler P L cds).IsCorrect := by
  rw [SPIRScheme.isCorrect_iff]
  intro x i st hst sr hsr
  rw [queryDist_pirCDSCompiler, PMF.mem_support_map_iff] at hst
  obtain ⟨⟨r, q⟩, hrq, rfl⟩ := hst
  have hdec := cds.correct q ⟨i, r, hrq⟩ (∑ j, sr.1 j) sr.2
    (mem_support_srLaw_pirCDSCompiler P L cds hsr)
  simp only [pirCDSCompiler, hdec, map_add, AddEquiv.apply_symm_apply, Finset.sum_add_distrib,
    add_sub_cancel_right]
  rw [← L.reconstruct_eq]
  exact hP.reconstruct_eq x i hrq

/-- **The PIR + CDS compiler preserves `t`-privacy**: the queries are unchanged. -/
theorem isTPrivate_pirCDSCompiler {t : ℕ} (hP : P.IsTPrivate t) :
    (pirCDSCompiler P L cds).IsTPrivate t := (SPIRScheme.isTPrivate_iff _ _).mpr
  fun T hT i₀ i₁ => by
    have h := hP.eval_coalitionQuery_eq T hT i₀ i₁
    rw [PIR.Scheme.eval_coalitionQuery, PIR.Scheme.eval_coalitionQuery] at h
    rw [SPIRScheme.eval_coalitionQuery, SPIRScheme.eval_coalitionQuery, queryDist_pirCDSCompiler,
      queryDist_pirCDSCompiler, PMF.map_comp, PMF.map_comp]
    exact h

/-- The answer law of the compiled scheme depends on the database only through the weighted sum
of the honest PIR answers. -/
theorem answerDist_pirCDSCompiler (x : ι → Bool) (q : S → Q) :
    (pirCDSCompiler P L cds).answerDist x q =
      maskedAnswerDist P L cds q (∑ s, L.weight s (P.answer s x (q s))) := by
  rw [SPIRScheme.answerDist_eq]
  simp only [pirCDSCompiler, maskedAnswerDist, PMF.map_bind, PMF.map_comp]
  refine (Probability.PMF.uniformOfFintype_bind_equiv
    (Equiv.subRight fun s => L.weight s (P.answer s x (q s))) _).symm.trans ?_
  congr 1
  funext u
  congr 1
  funext c s
  simp [Finset.sum_sub_distrib]

/-- On a dishonest query tuple, the CDS hides the total mask, so the answer law does not depend on
the weighted sum of the answers. -/
theorem maskedAnswerDist_eq_of_not_honestQuery {q : S → Q} (hq : ¬ HonestQuery P q) (σ₀ σ₁ : G) :
    maskedAnswerDist P L cds q σ₀ = maskedAnswerDist P L cds q σ₁ := by
  unfold maskedAnswerDist
  congr 1
  funext u
  have key : ∀ σ, cds.srLaw.map (fun c s => ((L.weight s).symm (u s),
      cds.msg s (q s) (∑ j, u j - σ) c)) =
      (cds.srLaw.map fun c j => cds.msg j (q j) (∑ j, u j - σ) c).map
        (fun ms s => ((L.weight s).symm (u s), ms s)) := fun σ => by
    rw [PMF.map_comp]
    rfl
  rw [key, key, cds.secure q hq]

/-- **GIKM Theorems 3.3 and 4.1: the PIR + CDS compiler is data private against malicious
users.** On an honest query tuple for `i` the answers depend only on `x i`; on any other query
tuple they do not depend on the database at all. -/
theorem isMaliciousDataPrivate_pirCDSCompiler :
    (pirCDSCompiler P L cds).IsMaliciousDataPrivate := by
  rw [SPIRScheme.isMaliciousDataPrivate_iff]
  intro q
  by_cases hq : HonestQuery P q
  · obtain ⟨i, r, hrq⟩ := hq
    refine Or.inl ⟨i, fun x₀ x₁ hx => ?_⟩
    rw [answerDist_pirCDSCompiler, answerDist_pirCDSCompiler, L.sum_answer_eq x₀ i r q hrq,
      L.sum_answer_eq x₁ i r q hrq, hx]
  · refine Or.inr fun x₀ x₁ => ?_
    rw [answerDist_pirCDSCompiler, answerDist_pirCDSCompiler]
    exact maskedAnswerDist_eq_of_not_honestQuery L cds hq _ _

/-- The PIR + CDS compiler is data private against honest users. -/
theorem isHonestDataPrivate_pirCDSCompiler (hP : P.IsCorrect) :
    (pirCDSCompiler P L cds).IsHonestDataPrivate :=
  (isMaliciousDataPrivate_pirCDSCompiler L cds).isHonestDataPrivate
    (isCorrect_pirCDSCompiler L cds hP)

end Compiler

/-! ### 4. Malicious-user two-server and `t`-private Shamir SPIR -/

section Instances

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- An honest two-server query tuple is exactly a pair of sets adding up to a unit vector. -/
theorem honestQuery_twoServer_iff (q : Bool → ι → Bool) :
    HonestQuery (PIR.twoServer ι) q ↔ ∃ i, q false + q true = Pi.single i true := by
  constructor
  · rintro ⟨i, r, hrq⟩
    exact ⟨i, PIR.query_add_query_twoServer hrq⟩
  · rintro ⟨i, hi⟩
    have hmem : q false ∈ (ProbComp.eval ((PIR.twoServer ι).serverQuery false i)).support := by
      rw [PIR.eval_serverQuery_twoServer]
      exact Probability.PMF.mem_support_uniformOfFintype _
    rw [PIR.Scheme.eval_serverQuery, PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨r, q'⟩, hrq', hq'⟩ := hmem
    have hsum := PIR.query_add_query_twoServer hrq'
    refine ⟨i, r, ?_⟩
    have hq : q' = q := by
      funext b
      cases b
      · exact hq'
      · have h2 : q' false + q' true = q false + q true := hsum.trans hi.symm
        have hq'' : q' false = q false := hq'
        rw [hq''] at h2
        exact add_left_cancel h2
    rwa [hq] at hrq'

open Classical in
/-- **Malicious-user two-server SPIR** (GIKM Theorem 3.3): CGKS two-server PIR, compiled with the
truth-table CDS for honest query tuples. -/
noncomputable def maliciousTwoServerSPIR :
    SPIRScheme ι Bool (Unit × (Bool → ι → Bool)) (ι → Bool) (Bool × ((Bool → ι → Bool) → Bool))
      ((Bool → Bool) × TruthTableRand Bool (ι → Bool) Bool) :=
  pirCDSCompiler (PIR.twoServer ι) (twoServerLinearRecon ι)
    (truthTableCDS (HonestQuery (PIR.twoServer ι)) false)

variable {ι}

/-- The malicious-user two-server scheme is correct. -/
theorem isCorrect_maliciousTwoServerSPIR : (maliciousTwoServerSPIR ι).IsCorrect :=
  isCorrect_pirCDSCompiler _ _ PIR.isCorrect_twoServer

/-- The malicious-user two-server scheme is user private. -/
theorem isUserPrivate_maliciousTwoServerSPIR : (maliciousTwoServerSPIR ι).IsUserPrivate :=
  (SPIRScheme.isUserPrivate_iff _).mpr
    (isTPrivate_pirCDSCompiler _ _ (PIR.Scheme.isTPrivate_one_iff.mpr PIR.isPrivate_twoServer))

/-- The malicious-user two-server scheme is data private against malicious users. -/
theorem isMaliciousDataPrivate_maliciousTwoServerSPIR :
    (maliciousTwoServerSPIR ι).IsMaliciousDataPrivate :=
  isMaliciousDataPrivate_pirCDSCompiler _ _

/-- The malicious-user two-server scheme is data private against honest users. -/
theorem isHonestDataPrivate_maliciousTwoServerSPIR :
    (maliciousTwoServerSPIR ι).IsHonestDataPrivate :=
  isHonestDataPrivate_pirCDSCompiler _ _ PIR.isCorrect_twoServer

open Cslib.Crypto.Protocols.SecretSharing

variable {F S : Type} [Field F] [Fintype F] [Fintype S] [DecidableEq S] (ι)

open Classical in
/-- **Malicious-user `t`-private SPIR** (GIKM Theorem 4.1): linear Shamir PIR, compiled with the
truth-table CDS for honest query tuples (valid degree-`t` sharings of unit vectors). -/
noncomputable def maliciousShamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    SPIRScheme ι S (Unit × (S → ι → F)) (ι → F) (F × ((S → ι → F) → F))
      ((S → F) × TruthTableRand S (ι → F) F) :=
  pirCDSCompiler (PIR.shamir ι params) (shamirLinearRecon ι params)
    (truthTableCDS (HonestQuery (PIR.shamir ι params)) s₀)

variable {ι}

/-- The malicious-user Shamir scheme is correct. -/
theorem isCorrect_maliciousShamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    (maliciousShamirSPIR ι params s₀).IsCorrect :=
  isCorrect_pirCDSCompiler _ _ (PIR.isCorrect_shamir params)

/-- The malicious-user Shamir scheme is `t`-private for `t = params.threshold`. -/
theorem isTPrivate_maliciousShamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    (maliciousShamirSPIR ι params s₀).IsTPrivate params.threshold :=
  isTPrivate_pirCDSCompiler _ _ (PIR.isTPrivate_shamir params)

/-- The malicious-user Shamir scheme is data private against malicious users. -/
theorem isMaliciousDataPrivate_maliciousShamirSPIR (params : Shamir.Params F S) (s₀ : S) :
    (maliciousShamirSPIR ι params s₀).IsMaliciousDataPrivate :=
  isMaliciousDataPrivate_pirCDSCompiler _ _

end Instances

/-! ### 5. Bridge to entropic two-party CDS -/

section EntropicBridge

open MeasureTheory ProbabilityTheory _root_.InformationTheory

variable {X F : Type} {pred : (Fin 2 → X) → Prop} {l lz n : ℕ}

/-- A two-party CDS scheme on vectors over `F`, whose shared randomness is a vector of `lz` field
elements, viewed as an entropic CDS scheme: Alice is party `0` and Bob is party `1`. -/
def CDSScheme.toEntropicCDSScheme
    (cds : CDSScheme (Fin 2) X (Fin l → F) (Fin lz → F) (Fin n → F) pred) (hn : 0 < n) :
    EntropicCDSScheme X X F where
  L := l
  LZ := lz
  N := n
  N_pos := hn
  encodeA a σ z := cds.msg 0 a σ z
  encodeB b σ z := cds.msg 1 b σ z

private theorem uniformFintype_eq_uniformOfFintype (α : Type) [Fintype α] [Nonempty α] :
    PMF.uniformFintype α = Probability.PMF.uniformOfFintype α :=
  PMF.ext fun a => by simp

/-- If the law of `sig σ z` under a uniform `z` does not depend on `σ`, then under the uniform law
of `(σ, z)` the first coordinate is independent of `sig σ z`. -/
private theorem indepFun_fst_of_map_eq {A B M : Type} [Fintype A] [Nonempty A] [Fintype B]
    [Nonempty B] [Finite M] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    [MeasurableSingletonClass B] [MeasurableSpace M] [MeasurableSingletonClass M]
    (sig : A → B → M) (hD : ∀ σ σ', (Probability.PMF.uniformOfFintype B).map (sig σ) =
      (Probability.PMF.uniformOfFintype B).map (sig σ')) :
    (Prod.fst : A × B → A) ⟂ᵢ[(PMF.uniformFintype (A × B)).toMeasure]
      (fun ω => sig ω.1 ω.2) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      (measurable_of_finite _).aemeasurable,
    PMF.toMeasure_map (hf := measurable_of_finite _),
    PMF.toMeasure_map (hf := measurable_fst), PMF.toMeasure_map (hf := measurable_of_finite _),
    ← Probability.PMF.toMeasure_bind_pair, uniformFintype_eq_uniformOfFintype,
    ← Probability.PMF.uniformOfFintype_prod, Probability.PMF.map_fst_bind_pair]
  congr 1
  simp only [PMF.map_bind, PMF.map_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun σ _ => ?_
  have h3 : ∀ σ', (Probability.PMF.uniformOfFintype B).map
      ((fun m => (σ, m)) ∘ (fun ω : A × B => sig ω.1 ω.2) ∘ fun b => (σ', b)) =
        ((Probability.PMF.uniformOfFintype B).map (sig σ)).map (σ, ·) := fun σ' => by
    rw [← PMF.map_comp]
    change ((Probability.PMF.uniformOfFintype B).map (sig σ')).map _ = _
    rw [hD σ' σ]
  simp only [h3, PMF.bind_const]
  rw [PMF.map_comp]
  rfl

/-- **A two-party CDS scheme with uniform shared randomness is an entropic CDS scheme** for the
characteristic graph of its predicate: correctness gives `H(secret | messages) = 0` on qualified
pairs, and perfect security gives `H(secret | messages) = H(secret)` on unqualified pairs. -/
theorem CDSScheme.toEntropicCDSScheme_isCDSScheme [DecidablePred pred] [Fintype F] [Nonempty F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cds : CDSScheme (Fin 2) X (Fin l → F) (Fin lz → F) (Fin n → F) pred) (hn : 0 < n)
    (hsr : cds.srLaw = Probability.PMF.uniformOfFintype (Fin lz → F)) :
    (cds.toEntropicCDSScheme hn).IsCDSScheme
      (CDSInstance.ofFunction Set.univ fun a b => decide (pred ![a, b])) := by
  classical
  rw [EntropicCDSScheme.isCDSScheme_def]
  refine ⟨fun a b hadj => ?_, fun a b hadj => ?_⟩
  · rw [CDSInstance.ofFunction_qualifiedGraph_adj_inl_inr] at hadj
    have hp : pred ![a, b] := of_decide_eq_true hadj.2
    let g : (Fin n → F) × (Fin n → F) → (Fin l → F) := fun p => cds.decode ![a, b] ![p.1, p.2]
    have hsec : (cds.toEntropicCDSScheme hn).secretRV =
        g ∘ (cds.toEntropicCDSScheme hn).jointSignalRV a b := by
      funext ω
      rw [EntropicCDSScheme.secretRV_def, EntropicCDSScheme.jointSignalRV_def]
      have hc := cds.correct ![a, b] hp ω.1 ω.2
        (by rw [hsr]; exact Probability.PMF.mem_support_uniformOfFintype _)
      simp only [g, toEntropicCDSScheme]
      conv_lhs => rw [← hc]
      congr 1
      funext j
      fin_cases j <;> rfl
    rw [hsec]
    exact condEntropyRVReal_comp_self (measurable_of_finite g) (measurable_of_finite _).aemeasurable
  · rw [CDSInstance.ofFunction_unqualifiedGraph_adj_inl_inr] at hadj
    have hp : ¬ pred ![a, b] := fun h => by simp [h] at hadj
    let sig : (Fin l → F) → (Fin lz → F) → (Fin n → F) × (Fin n → F) :=
      fun σ z => (cds.msg 0 a σ z, cds.msg 1 b σ z)
    have hD : ∀ σ σ', (Probability.PMF.uniformOfFintype (Fin lz → F)).map (sig σ) =
        (Probability.PMF.uniformOfFintype (Fin lz → F)).map (sig σ') := by
      intro σ σ'
      have h := congrArg (PMF.map fun f : Fin 2 → Fin n → F => (f 0, f 1))
        (cds.secure ![a, b] hp σ σ')
      simp only [PMF.map_comp, hsr] at h
      exact h
    rw [EntropicCDSScheme.secretRV_def,
      condEntropyRVReal_eq_shannonEntropyRVReal_iff measurable_fst.aemeasurable
        (measurable_of_finite _).aemeasurable, EntropicCDSScheme.probMeasure_def,
      EntropicCDSScheme.jointSignalRV_def]
    exact indepFun_fst_of_map_eq sig hD

end EntropicBridge

/-! ### 6. Non-vacuity witnesses -/

section Witnesses

/-- Equality of the two parties' bits. -/
def bitEqPred (x : Fin 2 → Bool) : Prop :=
  x 0 = x 1

/-- Equality of two bits is decidable. -/
instance : DecidablePred bitEqPred := fun x => inferInstanceAs (Decidable (x 0 = x 1))

/-- The one-time-pad CDS for equality of two bits, with one-symbol secrets, randomness and messages
over `ZMod 2`: Alice sends `σ + z` or `z`, Bob sends `z` or `σ + z`, according to their bits. -/
noncomputable def bitEqCDS :
    CDSScheme (Fin 2) Bool (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) bitEqPred where
  srLaw := Probability.PMF.uniformOfFintype _
  msg j b σ z := if (j = 0) = b then σ + z else z
  decode x m := if x 0 then m 0 - m 1 else m 1 - m 0
  correct x hx σ c _ := by
    simp only [bitEqPred] at hx
    cases h : x 0 <;> simp [← hx, h]
  secure x hx σ₀ σ₁ := by
    simp only [bitEqPred] at hx
    have key : ∀ σ, (fun c j => if (j = 0) = x j then σ + c else c) =
        (fun (c : Fin 1 → ZMod 2) (_ : Fin 2) => c) ∘
          Equiv.addLeft (if x 0 then σ else 0) := by
      intro σ
      funext c j
      fin_cases j <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all
    rw [key, key, ← PMF.map_comp, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv,
      Probability.PMF.uniformOfFintype_map_equiv]

/-- The bridge to entropic CDS is non-vacuous: the one-time-pad equality CDS induces a valid
entropic CDS scheme for the two-bit equality characteristic graph. -/
example : (bitEqCDS.toEntropicCDSScheme Nat.one_pos).IsCDSScheme
    (CDSInstance.ofFunction Set.univ fun a b => decide (bitEqPred ![a, b])) :=
  bitEqCDS.toEntropicCDSScheme_isCDSScheme Nat.one_pos rfl

/-- Malicious-user two-server SPIR on `Fin 2`: correct, user private and data private against
malicious users. -/
example : (maliciousTwoServerSPIR (Fin 2)).IsCorrect ∧
    (maliciousTwoServerSPIR (Fin 2)).IsUserPrivate ∧
    (maliciousTwoServerSPIR (Fin 2)).IsMaliciousDataPrivate :=
  ⟨isCorrect_maliciousTwoServerSPIR, isUserPrivate_maliciousTwoServerSPIR,
    isMaliciousDataPrivate_maliciousTwoServerSPIR⟩

/-- Malicious-user `1`-private two-server Shamir SPIR over `ZMod 3`. -/
example : (maliciousShamirSPIR (Fin 2) (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3)
      (by norm_num) (by norm_num)) 0).IsCorrect ∧
    (maliciousShamirSPIR (Fin 2) (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3)
      (by norm_num) (by norm_num)) 0).IsTPrivate 1 ∧
    (maliciousShamirSPIR (Fin 2) (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3)
      (by norm_num) (by norm_num)) 0).IsMaliciousDataPrivate :=
  ⟨isCorrect_maliciousShamirSPIR _ _, by
    have h := isTPrivate_maliciousShamirSPIR (ι := Fin 2)
      (PIR.zmodShamirParams (t := 1) (k := 2) (p := 3) (by norm_num) (by norm_num)) 0
    rwa [PIR.threshold_zmodShamirParams] at h,
    isMaliciousDataPrivate_maliciousShamirSPIR _ _⟩

end Witnesses

end PaperLib.InformationTheory.Cryptography.SymmetricPIR.GIKM
