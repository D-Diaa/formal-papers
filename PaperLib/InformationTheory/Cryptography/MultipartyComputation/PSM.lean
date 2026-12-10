/-
Copyright (c) 2026 Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Authors
-/

module

public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import CslibFrontier.Foundations.GroupTheory.Perm.FiveCycle
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Private Simultaneous Messages (FKN '94), Branching-Program NC¹ (IK '97), and CDS Bridge (GIKM '98)

Formalizes the Private Simultaneous Messages (PSM) model of Feige, Kilian, and Naor (STOC '94),
Ishai and Kushilevitz's group/branching-program randomization for `NC¹` (ISTCS '97) via
Barrington's `S₅` theorem (JCSS '89), and the Conditional Disclosure of Secrets (CDS) and
secret-sharing `AccessScheme` bridges of Gertner, Ishai, Kushilevitz, and Malkin (STOC '98 /
JCSS '00).

## Main definitions

* `PSMScheme`, `PSMScheme.msg`, `PSMScheme.msgDist`, `PSMScheme.outDist`,
  `PSMScheme.IsCorrect`, `PSMScheme.IsPerfectlyPrivate`: non-interactive multiparty PSM model.
* `psmOfEncScheme`: embedding of deterministic private-key encryption schemes into 1-party PSM.
* `fknAddPSM`, `fknEqPSM`, `fknTruthTablePSM`: FKN '94 additive PSM over any finite abelian group,
  equality PSM over `ZMod p` with nonzero unit multiplier `c ∈ (ZMod p)ˣ`, and universal 2-party
  truth-table PSM for arbitrary `f : X × Y → Bool`.
* `kilianMonoidPSM`, `kilianFiberEquiv`, `kilianSim`, `psmBranchingProgramOfMonoid`: Kilian /
  IK '97 monoid-program PSM with exact fiber bijection onto `{g | prod g = P.eval x}` and layered
  `BranchingProgram` translation.
* `CDSScheme`, `CDSScheme.IsCorrect`, `CDSScheme.IsPrivate`, `cdsOfPSM`, `cdsOfPSMBool`,
  `cdsOfAccessScheme`, `accessSchemeOfCDS`, `accessSchemeOfCDSThreshold`: GIKM '98 CDS model and
  bidirectional bridges with `PSMScheme` and `Cslib.Crypto.Protocols.SecretSharing.AccessScheme`.

## Main results

* `PSMScheme.isPerfectlyPrivate_iff_eq_of_eval_eq`,
  `PSMScheme.isPerfectlyPrivate_iff_forall_toOuterMeasure`,
  `psmOfEncScheme_isPerfectlyPrivate_iff_perfectlySecret`: simulation privacy equivalences and
  connection to Boneh–Shoup / Katz–Lindell perfect secrecy.
* `fknAddPSM_correct`, `fknAddPSM_private`, `fknAddPSM_alice_perfectlySecret`: exact correctness,
  perfect privacy, and Shannon perfect secrecy of Alice's additive share.
* `fknEqPSM_correct`, `fknEqPSM_private`: exact correctness and perfect privacy for equality over
  `ZMod p` (guarded by `c ∈ (ZMod p)ˣ`).
* `fknTruthTablePSM_correct`, `fknTruthTablePSM_private`, `fknTruthTablePSM_comm_card`,
  `fknTruthTablePSM_comm_bits`: exact correctness, perfect privacy, and `|Y| + ⌈log₂ |Y|⌉ + 1`-bit
  communication bound for universal 2-party PSM.
* `kilianMonoidPSM_correct`, `kilianMonoidPSM_private`, `barrington_and_not_psm`,
  `barrington_nc1_psm`: exact correctness and fiber-uniform privacy for monoid programs, and
  polynomial-length PSM for every language in `NC 1` via Barrington's theorem over `S₅`.
* `cds_of_psm`, `cds_of_psm_bool`, `cds_of_accessScheme`, `accessScheme_of_cds_threshold`:
  GIKM '98 CDS ↔ PSM and CDS ↔ `AccessScheme` bridges with posterior and mutual-information
  privacy from `AccessStructure.Privacy`.
* `witness_fknEq_mod5`, `witness_kilian_S5_and`: concrete non-vacuity witnesses over `ZMod 5` and
  `Equiv.Perm (Fin 5)`.

## References

* U. Feige, J. Kilian, and M. Naor, *A minimal model for secure computation (extended abstract)*,
  STOC 1994, pp. 554–563, doi:10.1145/195058.195408, OpenAlex:W2021276494.
* Y. Ishai and E. Kushilevitz, *Private simultaneous messages protocols with applications*,
  ISTCS 1997, pp. 174–183, doi:10.1109/ISTCS.1997.595170, OpenAlex:W2106476824.
* D. A. Mix Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*, JCSS 38(1), 1989, pp. 150–164, doi:10.1016/0022-0000(89)90037-8,
  OpenAlex:W4240781210.
* Y. Gertner, Y. Ishai, E. Kushilevitz, and T. Malkin, *Protecting data privacy in private
  information retrieval schemes*, STOC 1998, pp. 151–160, doi:10.1145/276698.276723,
  OpenAlex:W2065265824; journal version JCSS 60(3), 2000, pp. 592–629,
  doi:10.1006/jcss.1999.1689, OpenAlex:W2951483008.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.MultipartyComputation

open Cslib.BranchingPrograms Cslib.Circuits.Boolean
open Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### 0. Two-Party Indexing and Uniformity Helpers -/

/-- Uniform two-element tuple indexed by `Fin 2`. -/
@[expose] def psmVec2 {α : Type*} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

@[simp] theorem psmVec2_zero {α : Type*} (a b : α) : psmVec2 a b 0 = a := rfl

@[simp] theorem psmVec2_one {α : Type*} (a b : α) : psmVec2 a b 1 = b := rfl

theorem psmVec2_eta {α : Type*} (v : Fin 2 → α) : psmVec2 (v 0) (v 1) = v := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

/-- Dependent two-party family assigning `A` to party `0` and `B` to party `1`. -/
@[expose] def psmPairType.{u} (A B : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B

/-- Dependent two-party tuple indexed by `Fin 2`. -/
@[expose] def psmPair.{u} {A B : Type u} (a : A) (b : B) : ∀ i : Fin 2, psmPairType A B i
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

@[simp] theorem psmPair_zero.{u} {A B : Type u} (a : A) (b : B) : psmPair a b 0 = a := rfl

@[simp] theorem psmPair_one.{u} {A B : Type u} (a : A) (b : B) : psmPair a b 1 = b := rfl

theorem psmPair_eta.{u} {A B : Type u} (v : ∀ i : Fin 2, psmPairType A B i) :
    psmPair (v 0) (v 1) = v := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem psmUniformOfFintype_of_const {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF α) (hconst : ∀ a b : α, p a = p b) : p = PMF.uniformOfFintype α := by
  ext a
  have hsum : ∑ b : α, p b = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have hcard : (Fintype.card α : ℝ≥0∞) * p a = 1 := by
    calc (Fintype.card α : ℝ≥0∞) * p a
        = ∑ _ : α, p a := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ b : α, p b := Finset.sum_congr rfl fun b _ => hconst a b
      _ = 1 := hsum
  have hc0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have hct : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmul : (Fintype.card α : ℝ≥0∞) * p a =
      (Fintype.card α : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [hcard, ENNReal.mul_inv_cancel hc0 hct]
  rw [PMF.uniformOfFintype_apply]
  exact (ENNReal.mul_right_inj hc0 hct).mp hmul

private theorem psmUniformPerm_apply_eq_uniform {Y : Type*} [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (y : Y) :
    (PMF.uniformOfFintype (Equiv.Perm Y)).map (fun π : Equiv.Perm Y => π y) =
      PMF.uniformOfFintype Y := by
  refine psmUniformOfFintype_of_const _ fun z₁ z₂ => ?_
  let e : Equiv.Perm Y ≃ Equiv.Perm Y := Equiv.mulLeft (Equiv.swap z₁ z₂)
  have hstep :
      (PMF.uniformOfFintype (Equiv.Perm Y)).map (fun π : Equiv.Perm Y => π y) =
        ((PMF.uniformOfFintype (Equiv.Perm Y)).map e).map (fun π : Equiv.Perm Y => π y) := by
    rw [PMF.uniformOfFintype_map_equiv]
  conv_lhs => rw [hstep, PMF.map_comp]
  simp only [PMF.map_apply, Function.comp_def, e, Equiv.coe_mulLeft, Equiv.Perm.coe_mul]
  refine tsum_congr fun π => ?_
  have hiff : z₁ = Equiv.swap z₁ z₂ (π y) ↔ z₂ = π y := by
    constructor <;> intro h
    · have := congrArg (Equiv.swap z₁ z₂) h
      simpa using this
    · simp [← h]
  by_cases h : z₂ = π y <;> simp [hiff, h]

/-- Restrict a `PMF` to its support subtype. -/
@[expose] noncomputable def psmSupportPMF {R : Type*} (p : PMF R) :
    PMF {r : R // r ∈ p.support} :=
  ⟨fun r => p r.1, by
    change HasSum (p ∘ Subtype.val) 1
    rw [hasSum_subtype_iff_indicator]
    convert PMF.hasSum_coe_one p using 1
    funext r
    by_cases hr : r ∈ p.support
    · simp [Set.indicator_of_mem hr]
    · simp [hr, (PMF.apply_eq_zero_iff p r).mpr hr]⟩

theorem psmSupportPMF_map_val {R : Type*} (p : PMF R) :
    (psmSupportPMF p).map Subtype.val = p := by
  classical
  ext r
  rw [PMF.map_apply]
  by_cases hr : r ∈ p.support
  · rw [tsum_eq_single (⟨r, hr⟩ : {r : R // r ∈ p.support})]
    · simp only [↓reduceIte]
      rfl
    · intro x hx
      have hne : r ≠ x.1 := fun h => hx (Subtype.ext h.symm)
      simp [hne]
  · have hzero : ∀ x : {r : R // r ∈ p.support},
        (if r = x.1 then psmSupportPMF p x else 0) = 0 := fun x => by
      have hne : r ≠ x.1 := fun h => hr (h ▸ x.2)
      simp [hne]
    rw [tsum_congr hzero, tsum_zero]
    exact ((PMF.apply_eq_zero_iff p r).mpr hr).symm

/-! ### 1. Private Simultaneous Messages (PSM) Model and Privacy Equivalences -/

/-- A Private Simultaneous Messages (PSM) protocol with party index set `ι`, input types `X`,
message types `M`, shared randomness `R` drawn from `randDist`, local encoders `enc`, and
referee decoder `dec` (Feige–Kilian–Naor, STOC '94). -/
structure PSMScheme (ι : Type*) (X M : ι → Type*) (R Y : Type*) where
  /-- Joint distribution of the common randomness shared among all parties. -/
  randDist : PMF R
  /-- Party `i`'s deterministic message encoder taking its private input and shared randomness. -/
  enc : ∀ i, X i → R → M i
  /-- Referee's deterministic decoder mapping the tuple of received messages to an output. -/
  dec : (∀ i, M i) → Y

namespace PSMScheme

variable {ι : Type*} {X M : ι → Type*} {R Y : Type*}

/-- Deterministic message tuple produced on input tuple `x` and randomness `r`. -/
@[expose] def msg (S : PSMScheme ι X M R Y) (x : ∀ i, X i) (r : R) : ∀ i, M i :=
  fun i => S.enc i (x i) r

/-- Distribution of the message tuple observed by the referee on input `x`. -/
@[expose] noncomputable def msgDist (S : PSMScheme ι X M R Y) (x : ∀ i, X i) :
    PMF (∀ i, M i) :=
  S.randDist.map (S.msg x)

/-- Distribution of the referee's decoded output on input `x`. -/
@[expose] noncomputable def outDist (S : PSMScheme ι X M R Y) (x : ∀ i, X i) : PMF Y :=
  (S.msgDist x).map S.dec

/-- Exact correctness of a PSM scheme for `f`: every message tuple in the support of `msgDist x`
decodes to `f x`. -/
@[expose] def IsCorrect (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) : Prop :=
  ∀ x m, m ∈ (S.msgDist x).support → S.dec m = f x

/-- Perfect simulation privacy of a PSM scheme for `f`: there exists a simulator `Sim` depending
only on the output `f x` whose output distribution equals `msgDist x` for every input `x`. -/
@[expose] def IsPerfectlyPrivate (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) : Prop :=
  ∃ Sim : Y → PMF (∀ i, M i), ∀ x, S.msgDist x = Sim (f x)

/-- Correctness holds iff every randomness outcome in `randDist.support` decodes to `f x`. -/
theorem isCorrect_iff_forall_support (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsCorrect f ↔ ∀ x r, r ∈ S.randDist.support → S.dec (S.msg x r) = f x := by
  constructor
  · intro h x r hr
    exact h x (S.msg x r) ((PMF.mem_support_map_iff _ _ _).mpr ⟨r, hr, rfl⟩)
  · intro h x m hm
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    exact h x r hr

/-- Universal deterministic decoding implies exact PSM correctness. -/
theorem isCorrect_of_forall (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y)
    (h : ∀ x r, S.dec (S.msg x r) = f x) : S.IsCorrect f :=
  (S.isCorrect_iff_forall_support f).mpr fun x r _ => h x r

/-- Correctness is equivalent to the output distribution being the point mass at `f x`. -/
theorem isCorrect_iff_outDist_eq_pure (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsCorrect f ↔ ∀ x, S.outDist x = PMF.pure (f x) := by
  constructor
  · intro h x
    calc S.outDist x
        = (S.msgDist x).map (fun _ => f x) := map_congr_on_support _ _ _ (h x)
      _ = PMF.pure (f x) := PMF.map_const _ _
  · intro h x m hm
    have hmem : S.dec m ∈ (S.outDist x).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨m, hm, rfl⟩
    rw [h x, PMF.mem_support_pure_iff] at hmem
    exact hmem

/-- Perfect privacy implies equal message distributions on inputs with equal outputs. -/
theorem msgDist_eq_of_isPerfectlyPrivate {S : PSMScheme ι X M R Y} {f : (∀ i, X i) → Y}
    (hpriv : S.IsPerfectlyPrivate f) {x x' : ∀ i, X i} (hfx : f x = f x') :
    S.msgDist x = S.msgDist x' := by
  obtain ⟨Sim, hSim⟩ := hpriv
  rw [hSim x, hSim x', hfx]

/-- **PSM Privacy Characterization**: when the message tuple space is nonempty, perfect
simulation privacy is equivalent to identical message distributions on every pair of inputs
having the same function value. -/
theorem isPerfectlyPrivate_iff_eq_of_eval_eq [Nonempty (∀ i, M i)]
    (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsPerfectlyPrivate f ↔ ∀ x x', f x = f x' → S.msgDist x = S.msgDist x' := by
  classical
  constructor
  · intro h x x' hfx
    exact S.msgDist_eq_of_isPerfectlyPrivate h hfx
  · intro h
    obtain ⟨m₀⟩ := ‹Nonempty (∀ i, M i)›
    refine ⟨fun y => if hy : ∃ x, f x = y then S.msgDist hy.choose else PMF.pure m₀, fun x => ?_⟩
    have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact h x hex.choose hex.choose_spec.symm

/-- Corollary of `isPerfectlyPrivate_iff_eq_of_eval_eq` assuming nonempty input space. -/
theorem isPerfectlyPrivate_iff_eq_of_eval_eq_of_nonempty_input [Nonempty (∀ i, X i)]
    (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsPerfectlyPrivate f ↔ ∀ x x', f x = f x' → S.msgDist x = S.msgDist x' := by
  obtain ⟨x₀⟩ := ‹Nonempty (∀ i, X i)›
  obtain ⟨r₀, _⟩ := S.randDist.support_nonempty
  have : Nonempty (∀ i, M i) := ⟨S.msg x₀ r₀⟩
  exact S.isPerfectlyPrivate_iff_eq_of_eval_eq f

/-- Event-probability characterization of PSM perfect privacy (Boneh–Shoup Theorem 2.3 analog). -/
theorem isPerfectlyPrivate_iff_forall_toOuterMeasure [Nonempty (∀ i, M i)]
    (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsPerfectlyPrivate f ↔
      ∀ (E : Set (∀ i, M i)) (x x' : ∀ i, X i), f x = f x' →
        (S.msgDist x).toOuterMeasure E = (S.msgDist x').toOuterMeasure E := by
  rw [S.isPerfectlyPrivate_iff_eq_of_eval_eq f]
  constructor
  · intro h E x x' hfx
    rw [h x x' hfx]
  · intro h x x' hfx
    exact PMF.toOuterMeasure_injective (MeasureTheory.OuterMeasure.ext fun E => h E x x' hfx)

end PSMScheme

/-- Embed a deterministic private-key encryption scheme into a 1-party PSM protocol computing the
constant function `fun _ => ()`. -/
@[expose] def psmOfEncScheme {M K C : Type*} (gen : PMF K) (enc : K → M → C) :
    PSMScheme Unit (fun _ => M) (fun _ => C) K Unit where
  randDist := gen
  enc _ m r := enc r m
  dec _ := ()

/-- A deterministic Shannon cipher `EncScheme.ofPure gen enc dec h` is perfectly secret iff its
corresponding 1-party constant-output PSM is perfectly private. -/
theorem psmOfEncScheme_isPerfectlyPrivate_iff_perfectlySecret.{u} {M K C : Type u} [Nonempty C]
    (gen : PMF K) (enc : K → M → C) (dec : K → C → M)
    (h : ∀ k, Function.LeftInverse (dec k) (enc k)) :
    (psmOfEncScheme gen enc).IsPerfectlyPrivate (fun _ => ()) ↔
      (EncScheme.ofPure gen enc dec h).PerfectlySecret := by
  rw [(psmOfEncScheme gen enc).isPerfectlyPrivate_iff_eq_of_eval_eq (fun _ => ()),
    EncScheme.perfectlySecret_iff_ciphertextIndist]
  let eC : (Unit → C) ≃ C := Equiv.funUnique Unit C
  have hmap (m : M) :
      ((psmOfEncScheme gen enc).msgDist (fun _ => m)).map eC =
        (EncScheme.ofPure gen enc dec h).ciphertextDist m := by
    rw [EncScheme.ciphertextDist_ofPure, PSMScheme.msgDist, PMF.map_comp]
    rfl
  constructor
  · intro hpriv m₀ m₁
    rw [← hmap m₀, ← hmap m₁, hpriv (fun _ => m₀) (fun _ => m₁) rfl]
  · intro hci x x' _
    have hx : x = fun _ => x () := funext fun () => rfl
    have hx' : x' = fun _ => x' () := funext fun () => rfl
    rw [hx, hx']
    exact map_injective eC.injective ((hmap (x ())).trans ((hci (x ()) (x' ())).trans
      (hmap (x' ())).symm))

/-! ### 2. FKN '94 Primitives and Universal 2-Party PSM -/

section FKN94

/-- **FKN '94 Additive PSM**: over any finite abelian group `G`, Alice sends `x + r` and Bob
sends `y - r` for uniform shared `r : G`; the referee outputs their sum `x + y`. -/
@[expose] noncomputable def fknAddPSM (G : Type*) [AddCommGroup G] [Fintype G] [Nonempty G] :
    PSMScheme (Fin 2) (fun _ => G) (fun _ => G) G G where
  randDist := PMF.uniformOfFintype G
  enc
    | ⟨0, _⟩, x, r => x + r
    | ⟨1, _⟩, y, r => y - r
  dec m := m 0 + m 1

/-- `fknAddPSM` is exactly correct for group addition `x 0 + x 1`. -/
theorem fknAddPSM_correct (G : Type*) [AddCommGroup G] [Fintype G] [Nonempty G] :
    (fknAddPSM G).IsCorrect (fun x : Fin 2 → G => x 0 + x 1) := by
  refine (fknAddPSM G).isCorrect_of_forall _ fun x r => ?_
  change (x 0 + r) + (x 1 - r) = x 0 + x 1
  abel

/-- `fknAddPSM` is perfectly private for group addition `x 0 + x 1`. -/
theorem fknAddPSM_private (G : Type*) [AddCommGroup G] [Fintype G] [Nonempty G] :
    (fknAddPSM G).IsPerfectlyPrivate (fun x : Fin 2 → G => x 0 + x 1) := by
  refine ⟨fun s => (PMF.uniformOfFintype G).map (fun u => psmVec2 u (s - u)), fun x => ?_⟩
  let e : G ≃ G := Equiv.addLeft (x 0)
  have h1 : (PMF.uniformOfFintype G).map (fun u => psmVec2 u (x 0 + x 1 - u)) =
      ((PMF.uniformOfFintype G).map e).map (fun u => psmVec2 u (x 0 + x 1 - u)) := by
    rw [PMF.uniformOfFintype_map_equiv]
  dsimp only
  rw [h1, PMF.map_comp, PSMScheme.msgDist]
  congr 1
  funext r
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ =>
    change x 1 - r = x 0 + x 1 - (x 0 + r)
    abel

/-- Alice's single message `x + r` in `fknAddPSM` is a perfectly secret additive one-time pad
(via Boneh–Shoup `ciphertextIndist_ofPure_uniformOfFintype_of_existsUnique`). -/
theorem fknAddPSM_alice_perfectlySecret.{u} (G : Type u) [AddCommGroup G] [Fintype G]
    [Nonempty G] :
    (EncScheme.ofPure (PMF.uniformOfFintype G) (fun r x : G => x + r) (fun r c : G => c - r)
      (fun r x => add_sub_cancel_right x r)).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  refine EncScheme.ciphertextIndist_ofPure_uniformOfFintype_of_existsUnique _ _ _ fun x c => ?_
  refine ⟨c - x, by abel, fun r hr => ?_⟩
  have := congrArg (· - x) hr
  simpa [add_sub_cancel_left] using this

/-- **FKN '94 Equality PSM over `ZMod p`**: with `p` prime, parties draw uniform shared
`(c, r) ∈ (ZMod p)ˣ × ZMod p` (`c` is a **nonzero unit** to preserve correctness on `x ≠ y`),
Alice sends `c * x + r`, Bob sends `-c * y - r`, and the referee tests whether their sum is `0`. -/
@[expose] noncomputable def fknEqPSM (p : ℕ) [Fact p.Prime] :
    PSMScheme (Fin 2) (fun _ => ZMod p) (fun _ => ZMod p) ((ZMod p)ˣ × ZMod p) Bool where
  randDist := PMF.uniformOfFintype ((ZMod p)ˣ × ZMod p)
  enc
    | ⟨0, _⟩, x, cr => (cr.1 : ZMod p) * x + cr.2
    | ⟨1, _⟩, y, cr => -((cr.1 : ZMod p) * y) - cr.2
  dec m := decide (m 0 + m 1 = 0)

/-- `fknEqPSM` is exactly correct for equality `decide (x 0 = x 1)`. -/
theorem fknEqPSM_correct (p : ℕ) [Fact p.Prime] :
    (fknEqPSM p).IsCorrect (fun x : Fin 2 → ZMod p => decide (x 0 = x 1)) := by
  refine (fknEqPSM p).isCorrect_of_forall _ fun x cr => ?_
  change decide (((cr.1 : ZMod p) * x 0 + cr.2) + (-((cr.1 : ZMod p) * x 1) - cr.2) = 0) =
    decide (x 0 = x 1)
  have hsum : ((cr.1 : ZMod p) * x 0 + cr.2) + (-((cr.1 : ZMod p) * x 1) - cr.2) =
      (cr.1 : ZMod p) * (x 0 - x 1) := by ring
  rw [hsum, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
    mul_eq_zero, sub_eq_zero]
  exact ⟨fun h => h.resolve_left cr.1.ne_zero, Or.inr⟩

/-- Explicit simulator for `fknEqPSM`: on `true` outputs uniform `(a, -a)`; on `false` outputs
`(a, c' - a)` for uniform `(c', a) ∈ (ZMod p)ˣ × ZMod p`. -/
@[expose] noncomputable def fknEqSim (p : ℕ) [Fact p.Prime] (b : Bool) :
    PMF (Fin 2 → ZMod p) :=
  if b then
    (PMF.uniformOfFintype (ZMod p)).map (fun a => psmVec2 a (-a))
  else
    (PMF.uniformOfFintype ((ZMod p)ˣ × ZMod p)).map
      (fun p' => psmVec2 p'.2 ((p'.1 : ZMod p) - p'.2))

private theorem fknEqPSM_msgDist_eq (p : ℕ) [Fact p.Prime] (x : Fin 2 → ZMod p)
    (hx : x 0 = x 1) : (fknEqPSM p).msgDist x = fknEqSim p true := by
  let e : (ZMod p)ˣ × ZMod p ≃ (ZMod p)ˣ × ZMod p :=
    { toFun := fun cr => (cr.1, (cr.1 : ZMod p) * x 0 + cr.2)
      invFun := fun ca => (ca.1, ca.2 - (ca.1 : ZMod p) * x 0)
      left_inv := fun ⟨c, r⟩ => Prod.ext rfl (by ring)
      right_inv := fun ⟨c, a⟩ => Prod.ext rfl (by ring) }
  have hcomp : (fknEqPSM p).msg x = (fun a => psmVec2 a (-a)) ∘ Prod.snd ∘ e := by
    funext ⟨c, r⟩
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ =>
      change -((c : ZMod p) * x 1) - r = -((c : ZMod p) * x 0 + r)
      rw [hx]; ring
  rw [PSMScheme.msgDist, hcomp, ← PMF.map_comp, ← PMF.map_comp]
  change PMF.map (fun a => psmVec2 a (-a))
    (PMF.map Prod.snd ((PMF.uniformOfFintype ((ZMod p)ˣ × ZMod p)).map e)) = fknEqSim p true
  rw [PMF.uniformOfFintype_map_equiv, uniformOfFintype_prod_map_snd]
  rfl

private theorem fknEqPSM_msgDist_ne (p : ℕ) [Fact p.Prime] (x : Fin 2 → ZMod p)
    (hx : x 0 ≠ x 1) : (fknEqPSM p).msgDist x = fknEqSim p false := by
  let ud : (ZMod p)ˣ := Units.mk0 (x 0 - x 1) (sub_ne_zero.mpr hx)
  let e : (ZMod p)ˣ × ZMod p ≃ (ZMod p)ˣ × ZMod p :=
    { toFun := fun cr => (cr.1 * ud, (cr.1 : ZMod p) * x 0 + cr.2)
      invFun := fun ca => (ca.1 * ud⁻¹, ca.2 - ((ca.1 * ud⁻¹ : (ZMod p)ˣ) : ZMod p) * x 0)
      left_inv := fun ⟨c, r⟩ => Prod.ext (mul_inv_cancel_right c ud) (by
        simp only [mul_inv_cancel_right]; ring)
      right_inv := fun ⟨c, a⟩ => Prod.ext (inv_mul_cancel_right c ud) (by ring) }
  have hcomp : (fknEqPSM p).msg x =
      (fun p' : (ZMod p)ˣ × ZMod p => psmVec2 p'.2 ((p'.1 : ZMod p) - p'.2)) ∘ e := by
    funext ⟨c, r⟩
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ =>
      change -((c : ZMod p) * x 1) - r =
        (((c * ud : (ZMod p)ˣ) : ZMod p)) - ((c : ZMod p) * x 0 + r)
      simp only [Units.val_mul, ud, Units.val_mk0]
      ring
  rw [PSMScheme.msgDist, hcomp, ← PMF.map_comp]
  change ((PMF.uniformOfFintype ((ZMod p)ˣ × ZMod p)).map e).map _ = _
  rw [PMF.uniformOfFintype_map_equiv]
  rfl

/-- `fknEqPSM` is perfectly private for equality `decide (x 0 = x 1)`. -/
theorem fknEqPSM_private (p : ℕ) [Fact p.Prime] :
    (fknEqPSM p).IsPerfectlyPrivate (fun x : Fin 2 → ZMod p => decide (x 0 = x 1)) := by
  refine ⟨fknEqSim p, fun x => ?_⟩
  by_cases hx : x 0 = x 1
  · simp only [hx, decide_true]
    exact fknEqPSM_msgDist_eq p x hx
  · simp only [hx, decide_false]
    exact fknEqPSM_msgDist_ne p x hx

/-- **FKN '94 Universal 2-Party Truth-Table PSM**: for any Boolean function `f : X × Y → Bool`
with finite `Y`, shared randomness is `(π, mask) ∈ Perm Y × (Y → Bool)`. Alice sends the masked
permuted row `z ↦ mask z ⊕ f (x, π⁻¹ z)` (`|Y|` bits), Bob sends `(π y, mask (π y))`
(`⌈log₂ |Y|⌉ + 1` bits), and the referee XORs `T (π y)` with `mask (π y)`. -/
@[expose] noncomputable def fknTruthTablePSM.{u} {X Y : Type u} [Fintype Y] [DecidableEq Y]
    (f : X × Y → Bool) :
    PSMScheme (Fin 2) (psmPairType X Y) (psmPairType (Y → Bool) (Y × Bool))
      (Equiv.Perm Y × (Y → Bool)) Bool where
  randDist := PMF.uniformOfFintype (Equiv.Perm Y × (Y → Bool))
  enc
    | ⟨0, _⟩, x, rm => fun z => xor (rm.2 z) (f (x, rm.1.symm z))
    | ⟨1, _⟩, y, rm => (rm.1 y, rm.2 (rm.1 y))
  dec m := xor (m 0 (m 1).1) (m 1).2

/-- `fknTruthTablePSM` is exactly correct for any `f : X × Y → Bool`. -/
theorem fknTruthTablePSM_correct.{u} {X Y : Type u} [Fintype Y] [DecidableEq Y]
    (f : X × Y → Bool) :
    (fknTruthTablePSM f).IsCorrect (fun xy => f (xy 0, xy 1)) := by
  refine (fknTruthTablePSM f).isCorrect_of_forall _ fun xy rm => ?_
  let y : Y := xy 1
  change xor (xor (rm.2 (rm.1 y)) (f (xy 0, rm.1.symm (rm.1 y)))) (rm.2 (rm.1 y)) = f (xy 0, y)
  rw [Equiv.symm_apply_apply]
  cases rm.2 (rm.1 y) <;> cases f (xy 0, y) <;> rfl

/-- Explicit simulator for `fknTruthTablePSM`: draws uniform `(z, T) ∈ Y × (Y → Bool)` and
outputs `(T, (z, T z ⊕ out))`. -/
@[expose] noncomputable def fknTruthTableSim.{u} (Y : Type u) [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (out : Bool) :
    PMF (∀ i : Fin 2, psmPairType (Y → Bool) (Y × Bool) i) :=
  (PMF.uniformOfFintype (Y × (Y → Bool))).map
    (fun zT => psmPair zT.2 (zT.1, xor (zT.2 zT.1) out))

private theorem fknTruthTable_evalPerm_uniform {Y : Type*} [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (y : Y) :
    (PMF.uniformOfFintype (Equiv.Perm Y × (Y → Bool))).map (fun p => (p.1 y, p.2)) =
      PMF.uniformOfFintype (Y × (Y → Bool)) := by
  rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod, PMF.map_bind,
    ← psmUniformPerm_apply_eq_uniform y, PMF.bind_map]
  congr 1
  funext π
  simp only [PMF.map_comp, Function.comp_def]

/-- `fknTruthTablePSM` is perfectly private for any `f : X × Y → Bool`. -/
theorem fknTruthTablePSM_private.{u} {X Y : Type u} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (f : X × Y → Bool) :
    (fknTruthTablePSM f).IsPerfectlyPrivate (fun xy => f (xy 0, xy 1)) := by
  refine ⟨fknTruthTableSim Y, fun xy => ?_⟩
  let x : X := xy 0
  let y : Y := xy 1
  let e : Equiv.Perm Y × (Y → Bool) ≃ Equiv.Perm Y × (Y → Bool) :=
    { toFun := fun rm => (rm.1, fun z => xor (rm.2 z) (f (x, rm.1.symm z)))
      invFun := fun rm => (rm.1, fun z => xor (rm.2 z) (f (x, rm.1.symm z)))
      left_inv := fun ⟨π, mask⟩ => Prod.ext rfl (funext fun z => by
        dsimp only
        cases mask z <;> cases f (x, π.symm z) <;> rfl)
      right_inv := fun ⟨π, mask⟩ => Prod.ext rfl (funext fun z => by
        dsimp only
        cases mask z <;> cases f (x, π.symm z) <;> rfl) }
  have hcomp : (fknTruthTablePSM f).msg xy =
      (fun zT : Y × (Y → Bool) => psmPair zT.2 (zT.1, xor (zT.2 zT.1) (f (x, y)))) ∘
        (fun rm : Equiv.Perm Y × (Y → Bool) => (rm.1 y, rm.2)) ∘ e := by
    funext ⟨π, mask⟩
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ =>
      change (π y, mask (π y)) =
        (π y, xor (xor (mask (π y)) (f (x, π.symm (π y)))) (f (x, y)))
      rw [Equiv.symm_apply_apply]
      congr 1
      cases mask (π y) <;> cases f (x, y) <;> rfl
  rw [PSMScheme.msgDist, hcomp, ← PMF.map_comp, ← PMF.map_comp]
  change PMF.map (fun zT : Y × (Y → Bool) => psmPair zT.2 (zT.1, xor (zT.2 zT.1) (f (x, y))))
    (PMF.map (fun rm : Equiv.Perm Y × (Y → Bool) => (rm.1 y, rm.2))
      ((PMF.uniformOfFintype (Equiv.Perm Y × (Y → Bool))).map e)) = fknTruthTableSim Y (f (x, y))
  rw [PMF.uniformOfFintype_map_equiv, fknTruthTable_evalPerm_uniform y]
  rfl

/-- Exact message-space cardinalities of `fknTruthTablePSM`: Alice sends one of `2 ^ |Y|` bit
vectors and Bob sends one of `2 * |Y|` pairs `(index, mask bit)`. -/
theorem fknTruthTablePSM_comm_card (Y : Type*) [Fintype Y] [DecidableEq Y] :
    Fintype.card (Y → Bool) = 2 ^ Fintype.card Y ∧
      Fintype.card (Y × Bool) = 2 * Fintype.card Y := by
  simp [Fintype.card_prod, mul_comm]

private theorem clog_two_mul_two {n : ℕ} (hn : 1 ≤ n) :
    Nat.clog 2 (2 * n) = Nat.clog 2 n + 1 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1 < 2) n)
  · have hpos : 0 < Nat.clog 2 (2 * n) := by
      by_contra h0
      have hle := Nat.le_pow_clog (by decide : 1 < 2) (2 * n)
      have hz : Nat.clog 2 (2 * n) = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, pow_zero] at hle
      omega
    have hle : 2 * n ≤ 2 ^ Nat.clog 2 (2 * n) := Nat.le_pow_clog (by decide : 1 < 2) (2 * n)
    have hpow : 2 ^ Nat.clog 2 (2 * n) = 2 * 2 ^ (Nat.clog 2 (2 * n) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    have hnle : n ≤ 2 ^ (Nat.clog 2 (2 * n) - 1) := by omega
    have hclog : Nat.clog 2 n ≤ Nat.clog 2 (2 * n) - 1 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hnle
    omega

/-- Exact bit-complexity bound of `fknTruthTablePSM`: Alice transmits `|Y|` bits and Bob transmits
`⌈log₂ |Y|⌉ + 1` bits (index plus single mask bit). -/
theorem fknTruthTablePSM_comm_bits (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    Nat.clog 2 (Fintype.card (Y → Bool)) = Fintype.card Y ∧
      Nat.clog 2 (Fintype.card (Y × Bool)) = Nat.clog 2 (Fintype.card Y) + 1 := by
  rw [(fknTruthTablePSM_comm_card Y).1, (fknTruthTablePSM_comm_card Y).2]
  refine ⟨?_, clog_two_mul_two Fintype.card_pos⟩
  exact Nat.clog_pow 2 (Fintype.card Y) (by decide)

end FKN94

/-! ### 3. Kilian / IK '97 Monoid-Program PSM and Barrington `NC¹` Corollary -/

section KilianIK97

/-- Boundary blinding element `r_{m-1}` for `0 < m < L`, and `1` at endpoints `m = 0` and
`m = L`. -/
@[expose] def kilianBoundary {G : Type*} [One G] {L : ℕ} (r : Fin (L - 1) → G) (m : ℕ) : G :=
  if h : 0 < m ∧ m < L then r ⟨m - 1, by omega⟩ else 1

/-- Kilian-randomized instruction tuple: entry `j` is `r_{j-1}⁻¹ * a j * r_j`. -/
@[expose] def kilianStep {G : Type*} [Group G] {L : ℕ} (a : Fin L → G)
    (r : Fin (L - 1) → G) (j : Fin L) : G :=
  (kilianBoundary r j.val)⁻¹ * a j * kilianBoundary r (j.val + 1)

/-- Ordered product of the first `m` entries of `v : Fin L → G`. -/
@[expose] def kilianPrefixProd {G : Type*} [Monoid G] {L : ℕ} (v : Fin L → G) (m : ℕ)
    (hm : m ≤ L) : G :=
  (List.ofFn (fun i : Fin m => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)).prod

theorem kilianPrefixProd_zero {G : Type*} [Monoid G] {L : ℕ} (v : Fin L → G) :
    kilianPrefixProd v 0 (Nat.zero_le L) = 1 := rfl

theorem kilianPrefixProd_succ {G : Type*} [Monoid G] {L : ℕ} (v : Fin L → G) {m : ℕ}
    (hm : m + 1 ≤ L) :
    kilianPrefixProd v (m + 1) hm =
      kilianPrefixProd v m (Nat.le_of_succ_le hm) * v ⟨m, hm⟩ := by
  simp only [kilianPrefixProd, List.ofFn_succ', List.prod_concat]
  rfl

theorem kilianPrefixProd_full {G : Type*} [Monoid G] {L : ℕ} (v : Fin L → G) :
    kilianPrefixProd v L le_rfl = (List.ofFn v).prod := rfl

/-- Telescoping prefix identity: the prefix product of `kilianStep a r` equals the prefix product
of `a` right-multiplied by the boundary mask `kilianBoundary r m`. -/
theorem kilianPrefixProd_step {G : Type*} [Group G] {L : ℕ} (a : Fin L → G)
    (r : Fin (L - 1) → G) : ∀ (m : ℕ) (hm : m ≤ L),
      kilianPrefixProd (kilianStep a r) m hm = kilianPrefixProd a m hm * kilianBoundary r m
  | 0, _ => by simp [kilianPrefixProd_zero, kilianBoundary]
  | m + 1, hm => by
    rw [kilianPrefixProd_succ, kilianPrefixProd_step a r m (Nat.le_of_succ_le hm),
      kilianPrefixProd_succ]
    simp only [kilianStep]
    group

/-- Full telescoping product: `∏ (kilianStep a r) = ∏ a`. -/
theorem kilianStep_prod {G : Type*} [Group G] {L : ℕ} (a : Fin L → G) (r : Fin (L - 1) → G) :
    (List.ofFn (kilianStep a r)).prod = (List.ofFn a).prod := by
  have h := kilianPrefixProd_step a r L le_rfl
  rw [kilianPrefixProd_full, kilianPrefixProd_full] at h
  simpa [kilianBoundary] using h

/-- Fiber of length-`L` group tuples whose ordered product equals `target`. -/
abbrev KilianFiber (G : Type*) [Monoid G] (L : ℕ) (target : G) : Type _ :=
  {g : Fin L → G // (List.ofFn g).prod = target}

/-- For `L ≥ 1`, every target element `target : G` has a witness in `KilianFiber G L target`. -/
theorem kilianFiber_nonempty {G : Type*} [Monoid G] {L : ℕ} (hL : 1 ≤ L) (target : G) :
    Nonempty (KilianFiber G L target) := by
  let g : Fin L → G := fun j => if j.val = 0 then target else 1
  have hprod : ∀ (m : ℕ) (hm : m ≤ L), 1 ≤ m → kilianPrefixProd g m hm = target := by
    intro m hm h1
    induction m with
    | zero => omega
    | succ k ih =>
      rw [kilianPrefixProd_succ]
      rcases eq_or_ne k 0 with rfl | hk
      · simp [kilianPrefixProd_zero, g]
      · rw [ih (Nat.le_of_succ_le hm) (Nat.pos_of_ne_zero hk)]
        simp [g, hk]
  exact ⟨⟨g, by rw [← kilianPrefixProd_full]; exact hprod L le_rfl hL⟩⟩

private theorem kilianPrefixProd_congr {G : Type*} [Monoid G] {L : ℕ} (v : Fin L → G)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (hm₁ : m₁ ≤ L) :
    kilianPrefixProd v m₁ hm₁ = kilianPrefixProd v m₂ (h ▸ hm₁) := by
  subst h
  rfl

/-- **Exact Kilian fiber bijection**: for any sequence `a : Fin L → G`, Kilian randomization
maps `Fin (L - 1) → G` bijectively onto the product fiber `{g | prod g = prod a}`. -/
@[expose] def kilianFiberEquiv {G : Type*} [Group G] {L : ℕ} (a : Fin L → G) :
    (Fin (L - 1) → G) ≃ KilianFiber G L (List.ofFn a).prod where
  toFun r := ⟨kilianStep a r, kilianStep_prod a r⟩
  invFun g t :=
    (kilianPrefixProd a (t.val + 1) (by omega))⁻¹ *
      kilianPrefixProd g.1 (t.val + 1) (by omega)
  left_inv r := by
    funext t
    dsimp only
    rw [kilianPrefixProd_step a r (t.val + 1) (by omega)]
    have hb : kilianBoundary r (t.val + 1) = r t := by
      have hcond : 0 < t.val + 1 ∧ t.val + 1 < L := ⟨Nat.succ_pos _, by omega⟩
      simp only [kilianBoundary, dite_eq_left_of_eq_true (eq_true hcond)]
      rfl
    rw [hb]
    group
  right_inv g := by
    apply Subtype.ext
    funext j
    let r : Fin (L - 1) → G := fun t =>
      (kilianPrefixProd a (t.val + 1) (by omega))⁻¹ *
        kilianPrefixProd g.1 (t.val + 1) (by omega)
    have hbd (m : ℕ) (hm : m ≤ L) :
        kilianBoundary r m = (kilianPrefixProd a m hm)⁻¹ * kilianPrefixProd g.1 m hm := by
      by_cases h0 : m = 0
      · subst h0; simp [kilianBoundary, kilianPrefixProd_zero]
      · by_cases hlt : m < L
        · have hpos : 0 < m := Nat.pos_of_ne_zero h0
          have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hpos
          simp only [kilianBoundary, hpos, hlt, and_self, ↓reduceDIte, r]
          rw [kilianPrefixProd_congr a hsub (by omega), kilianPrefixProd_congr g.1 hsub (by omega)]
        · have heq : m = L := le_antisymm hm (Nat.not_lt.mp hlt)
          subst heq
          simp only [kilianBoundary, lt_irrefl, and_false, ↓reduceDIte,
            kilianPrefixProd_full, g.2, inv_mul_cancel]
    change (kilianBoundary r j.val)⁻¹ * a j * kilianBoundary r (j.val + 1) = g.1 j
    rw [hbd j.val (Nat.le_of_lt j.isLt), hbd (j.val + 1) j.isLt,
      kilianPrefixProd_succ a j.isLt, kilianPrefixProd_succ g.1 j.isLt]
    group

/-- Party `i`'s message type in `kilianMonoidPSM`: one group element for each instruction of `P`
reading party `i`'s coordinate. -/
abbrev KilianMsg (k : ℕ) {α G : Type*} (P : MonoidProgram (Fin k) α G) (i : Fin k) : Type _ :=
  {j : Fin P.toList.length // (P.toList[j]).var = i} → G

/-- Equivalence assembling all parties' messages in `kilianMonoidPSM` into the full length-`L`
group tuple. -/
@[expose] def kilianAssemble {k : ℕ} {α G : Type*} (P : MonoidProgram (Fin k) α G) :
    (∀ i : Fin k, KilianMsg k P i) ≃ (Fin P.toList.length → G) where
  toFun m j := m (P.toList[j]).var ⟨j, rfl⟩
  invFun g _ j := g j.1
  left_inv m := by
    funext i ⟨j, hj⟩
    subst hj
    rfl
  right_inv _ := rfl

/-- **Kilian / IK '97 Monoid-Program PSM**: given a `MonoidProgram` `P` over a finite group `G`
and target `σ : G`, parties share uniform `r : Fin (L - 1) → G`, party `I_j.var` sends
`r_{j-1}⁻¹ * I_j.eval x * r_j`, and the referee outputs `decide (∏ g_j = σ)`. -/
@[expose] noncomputable def kilianMonoidPSM {k : ℕ} {α G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (P : MonoidProgram (Fin k) α G) (σ : G) :
    PSMScheme (Fin k) (fun _ => α) (KilianMsg k P) (Fin (P.toList.length - 1) → G) Bool where
  randDist := PMF.uniformOfFintype (Fin (P.toList.length - 1) → G)
  enc i xi r j :=
    (kilianBoundary r j.1.val)⁻¹ * (P.toList[j.1]).select xi * kilianBoundary r (j.1.val + 1)
  dec m := decide ((List.ofFn (kilianAssemble P m)).prod = σ)

private theorem kilianAssemble_msg {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (P : MonoidProgram (Fin k) α G) (σ : G) (x : Fin k → α)
    (r : Fin (P.toList.length - 1) → G) :
    kilianAssemble P ((kilianMonoidPSM P σ).msg x r) =
      kilianStep (fun j : Fin P.toList.length => (P.toList[j]).eval x) r := by
  funext j
  rfl

private theorem kilian_ofFn_eval_prod {k : ℕ} {α G : Type*} [Monoid G]
    (P : MonoidProgram (Fin k) α G) (x : Fin k → α) :
    (List.ofFn (fun j : Fin P.toList.length => (P.toList[j]).eval x)).prod = P.eval x := by
  rw [MonoidProgram.eval_eq_prod]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

/-- Exact correctness of `kilianMonoidPSM` for any program `σ`-computing `f` with `σ ≠ 1`. -/
theorem kilianMonoidPSM_correct {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {P : MonoidProgram (Fin k) α G} {σ : G} {f : (Fin k → α) → Bool}
    (hσ : σ ≠ 1) (hcomp : P.Computes σ f) :
    (kilianMonoidPSM P σ).IsCorrect f := by
  refine (kilianMonoidPSM P σ).isCorrect_of_forall f fun x r => ?_
  change decide ((List.ofFn (kilianAssemble P ((kilianMonoidPSM P σ).msg x r))).prod = σ) = f x
  rw [kilianAssemble_msg, kilianStep_prod, kilian_ofFn_eval_prod, hcomp x]
  cases f x <;> simp [hσ.symm]

/-- Explicit fiber-uniform simulator for `kilianMonoidPSM`: draws a uniformly random tuple in
`{g : Fin L → G | prod g = if b then σ else 1}` and dispatches entries to parties. -/
@[expose] noncomputable def kilianSim {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (P : MonoidProgram (Fin k) α G) (σ : G) (hL : 1 ≤ P.toList.length) (b : Bool) :
    PMF (∀ i : Fin k, KilianMsg k P i) :=
  haveI : Nonempty (KilianFiber G P.toList.length (if b then σ else 1)) :=
    kilianFiber_nonempty hL (if b then σ else 1)
  (PMF.uniformOfFintype (KilianFiber G P.toList.length (if b then σ else 1))).map
    (fun g => (kilianAssemble P).symm g.1)

/-- The message distribution of `kilianMonoidPSM` on input `x` equals the fiber-uniform simulator
evaluated at `f x`. -/
theorem kilianMonoidPSM_msgDist_eq_sim {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {P : MonoidProgram (Fin k) α G} {σ : G} {f : (Fin k → α) → Bool}
    (hL : 1 ≤ P.toList.length) (hcomp : P.Computes σ f) (x : Fin k → α) :
    (kilianMonoidPSM P σ).msgDist x = kilianSim P σ hL (f x) := by
  let a : Fin P.toList.length → G := fun j => (P.toList[j]).eval x
  have hprod : (List.ofFn a).prod = if f x then σ else 1 :=
    (kilian_ofFn_eval_prod P x).trans (hcomp x)
  have : Nonempty (KilianFiber G P.toList.length (if f x then σ else 1)) :=
    kilianFiber_nonempty hL _
  let eCast : KilianFiber G P.toList.length (List.ofFn a).prod ≃
      KilianFiber G P.toList.length (if f x then σ else 1) :=
    Equiv.subtypeEquivRight fun g => by rw [hprod]
  let e : (Fin (P.toList.length - 1) → G) ≃
      KilianFiber G P.toList.length (if f x then σ else 1) :=
    (kilianFiberEquiv a).trans eCast
  have hmsg : (kilianMonoidPSM P σ).msg x =
      (fun g : KilianFiber G P.toList.length (if f x then σ else 1) =>
        (kilianAssemble P).symm g.1) ∘ e := by
    funext r
    change (kilianMonoidPSM P σ).msg x r = (kilianAssemble P).symm (kilianStep a r)
    rw [← kilianAssemble_msg P σ x r, Equiv.symm_apply_apply]
  rw [PSMScheme.msgDist, hmsg, ← PMF.map_comp]
  change ((PMF.uniformOfFintype (Fin (P.toList.length - 1) → G)).map e).map _ = _
  rw [PMF.uniformOfFintype_map_equiv]
  rfl

/-- Exact perfect privacy of `kilianMonoidPSM` for any program of length `≥ 1` computing `f`. -/
theorem kilianMonoidPSM_private {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {P : MonoidProgram (Fin k) α G} {σ : G} {f : (Fin k → α) → Bool}
    (hL : 1 ≤ P.toList.length) (hcomp : P.Computes σ f) :
    (kilianMonoidPSM P σ).IsPerfectlyPrivate f :=
  ⟨kilianSim P σ hL, kilianMonoidPSM_msgDist_eq_sim hL hcomp⟩

/-- Ranked DAG representation of a `MonoidProgram` over a finite monoid `G` with accepting state
`σ`, bridging `MonoidProgram` to `Cslib.BranchingPrograms.BranchingProgram`. -/
@[expose] def psmBranchingGraphOfMonoid {k : ℕ} {α G : Type*} [Monoid G] [DecidableEq G]
    (P : MonoidProgram (Fin k) α G) (σ : G) :
    BranchingProgram.Graph (Fin k) α (Fin (P.toList.length + 1) × G) where
  start := (⟨0, Nat.zero_lt_succ _⟩, 1)
  node v :=
    if h : v.1.val < P.toList.length then
      .branch (P.toList[v.1.val]).var fun a =>
        (⟨v.1.val + 1, Nat.succ_lt_succ h⟩, v.2 * (P.toList[v.1.val]).select a)
    else
      .sink (decide (v.2 = σ))
  rank v := P.toList.length - v.1.val
  rank_lt v i next a hstep := by
    by_cases h : v.1.val < P.toList.length
    · simp only [h, ↓reduceDIte] at hstep
      cases hstep
      dsimp only
      omega
    · simp only [h, ↓reduceDIte] at hstep
      cases hstep

/-- Deterministic layered branching program of size `(L + 1) * |G|` equivalent to `P`. -/
@[expose] noncomputable def psmBranchingProgramOfMonoid {k : ℕ} {α G : Type*} [Monoid G]
    [Fintype G] [DecidableEq G] (P : MonoidProgram (Fin k) α G) (σ : G) :
    BranchingProgram (Fin k) α :=
  (psmBranchingGraphOfMonoid P σ).toBranchingProgram

private theorem psmBranchingGraph_evalNode {k : ℕ} {α G : Type*} [Monoid G] [Fintype G]
    [DecidableEq G] (P : MonoidProgram (Fin k) α G) (σ : G) (x : Fin k → α) :
    ∀ (d : ℕ) (i : Fin (P.toList.length + 1)) (g : G),
      P.toList.length - i.val = d →
      (psmBranchingGraphOfMonoid P σ).evalNode x (i, g) =
        decide (g * ((P.toList.drop i.val).map (·.eval x)).prod = σ)
  | 0, i, g, hd => by
    have hge : ¬ i.val < P.toList.length := by omega
    have hdrop : P.toList.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [(psmBranchingGraphOfMonoid P σ).evalNode_sink x (b := decide (g = σ))
      (by simp [psmBranchingGraphOfMonoid, hge]), hdrop]
    simp
  | d + 1, i, g, hd => by
    have hlt : i.val < P.toList.length := by omega
    have hbr := (psmBranchingGraphOfMonoid P σ).evalNode_branch x
      (v := (i, g)) (i := (P.toList[i.val]).var)
      (next := fun a => (⟨i.val + 1, Nat.succ_lt_succ hlt⟩, g * (P.toList[i.val]).select a))
      (by simp [psmBranchingGraphOfMonoid, hlt])
    have hd' : P.toList.length - (⟨i.val + 1, Nat.succ_lt_succ hlt⟩ : Fin _).val = d := by
      dsimp only
      omega
    rw [hbr, psmBranchingGraph_evalNode P σ x d ⟨i.val + 1, Nat.succ_lt_succ hlt⟩
      (g * (P.toList[i.val]).select (x (P.toList[i.val]).var)) hd']
    rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.prod_cons, ← mul_assoc]
    rfl

/-- `psmBranchingProgramOfMonoid` computes `f` with size `(P.toList.length + 1) * Fintype.card G`
whenever `P` `σ`-computes `f` (`σ ≠ 1`). -/
theorem psmBranchingProgramOfMonoid_spec {k : ℕ} {α G : Type*} [Monoid G] [Fintype G]
    [DecidableEq G] {P : MonoidProgram (Fin k) α G} {σ : G} {f : (Fin k → α) → Bool}
    (hσ : σ ≠ 1) (hcomp : P.Computes σ f) :
    (∀ x, (psmBranchingProgramOfMonoid P σ).eval x = f x) ∧
      (psmBranchingProgramOfMonoid P σ).size = (P.toList.length + 1) * Fintype.card G := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [psmBranchingProgramOfMonoid, BranchingProgram.Graph.eval_toBranchingProgram]
    change (psmBranchingGraphOfMonoid P σ).evalNode x (⟨0, Nat.zero_lt_succ _⟩, 1) = f x
    rw [psmBranchingGraph_evalNode P σ x P.toList.length ⟨0, Nat.zero_lt_succ _⟩ 1 (by simp)]
    simp only [List.drop_zero, one_mul, ← MonoidProgram.eval_eq_prod, hcomp x]
    cases f x <;> simp [hσ.symm]
  · simp [psmBranchingProgramOfMonoid, Fintype.card_prod]

/-- **Barrington `S₅` NOT & AND composition for Kilian PSM**: composing `MonoidProgram.Computes.not`
and `MonoidProgram.Computes.and` over `Equiv.Perm (Fin 5)` yields correct and perfectly private
Kilian PSM schemes for negation and conjunction with 5-cycle outputs. -/
theorem barrington_and_not_psm {k : ℕ} [NeZero k] {α : Type*}
    {P Q : MonoidProgram (Fin k) α (Equiv.Perm (Fin 5))}
    {σ τ : Equiv.Perm (Fin 5)} {f g : (Fin k → α) → Bool}
    (hσ : Equiv.Perm.IsFiveCycle σ) (hcomm : Equiv.Perm.IsFiveCycle (σ * τ * σ⁻¹ * τ⁻¹))
    (hP : P.Computes σ f) (hQ : Q.Computes τ g)
    (hL : 1 ≤ P.toList.length) :
    let Pnot := MonoidProgram.mulLeft σ P.inv
    let Pand := P * Q * P.inv * Q.inv
    ((kilianMonoidPSM Pnot σ).IsCorrect (fun x => !f x) ∧
      (kilianMonoidPSM Pnot σ).IsPerfectlyPrivate (fun x => !f x)) ∧
    ((kilianMonoidPSM Pand (σ * τ * σ⁻¹ * τ⁻¹)).IsCorrect (fun x => f x && g x) ∧
      (kilianMonoidPSM Pand (σ * τ * σ⁻¹ * τ⁻¹)).IsPerfectlyPrivate (fun x => f x && g x)) := by
  have hPinv : P.inv.Computes σ⁻¹ f := fun x => by
    rw [MonoidProgram.eval_inv, hP x]
    cases f x <;> simp
  have hnotComp : (MonoidProgram.mulLeft σ P.inv).Computes σ (fun x => !f x) :=
    MonoidProgram.Computes.not hPinv
  have hnotLen : 1 ≤ (MonoidProgram.mulLeft σ P.inv).toList.length := by
    rw [MonoidProgram.length_mulLeft]
    exact le_max_left 1 _
  have handComp : (P * Q * P.inv * Q.inv).Computes (σ * τ * σ⁻¹ * τ⁻¹) (fun x => f x && g x) :=
    MonoidProgram.Computes.and hP hQ
  have handLen : 1 ≤ (P * Q * P.inv * Q.inv).toList.length := by
    simp only [FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv]
    omega
  exact ⟨⟨kilianMonoidPSM_correct hσ.ne_one hnotComp,
      kilianMonoidPSM_private hnotLen hnotComp⟩,
    ⟨kilianMonoidPSM_correct hcomm.ne_one handComp,
      kilianMonoidPSM_private handLen handComp⟩⟩

/-- **Barrington–IK '97 `NC¹` PSM Theorem**: every language `L ∈ NC 1` admits a polynomially
bounded function `s : ℕ → ℕ` such that for every input length `n ≥ 1`, there is a permutation
branching program `P` over `Equiv.Perm (Fin 5)` of length `1 ≤ L_P ≤ s n` whose `kilianMonoidPSM`
is exactly correct and perfectly private for `L.slice n`. -/
theorem barrington_nc1_psm {L : Language Bool} (hL : L ∈ NC 1) :
    ∃ s : ℕ → ℕ, Cslib.PolynomiallyBounded s ∧
      ∀ (n : ℕ) [NeZero n],
        ∃ (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin 5))) (σ : Equiv.Perm (Fin 5)),
          1 ≤ P.toList.length ∧ P.toList.length ≤ s n ∧
          (kilianMonoidPSM P σ).IsCorrect (L.slice n) ∧
          (kilianMonoidPSM P σ).IsPerfectlyPrivate (L.slice n) := by
  obtain ⟨s, hs, hbar⟩ := exists_monoidProgram_computes_of_mem_NC_one hL
  let σ : Equiv.Perm (Fin 5) := List.formPerm ([0, 1, 2, 3, 4] : List (Fin 5))
  have hσ : Equiv.Perm.IsFiveCycle σ := Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
  refine ⟨fun n => s n + 1, hs.add (Cslib.PolynomiallyBounded.const 1), fun n _ => ?_⟩
  obtain ⟨P, hPlen, hPcomp⟩ := hbar n σ hσ
  let P' := MonoidProgram.mulLeft 1 P
  have hP'len1 : 1 ≤ P'.toList.length := by
    rw [MonoidProgram.length_mulLeft]
    exact le_max_left 1 _
  have hP'len2 : P'.toList.length ≤ s n + 1 := by
    rw [MonoidProgram.length_mulLeft]
    exact max_le (Nat.le_add_left 1 _) (hPlen.trans (Nat.le_succ _))
  have hP'comp : P'.Computes σ (L.slice n) := fun x => by
    simpa [P', MonoidProgram.eval_mulLeft] using hPcomp x
  exact ⟨P', σ, hP'len1, hP'len2, kilianMonoidPSM_correct hσ.ne_one hP'comp,
    kilianMonoidPSM_private hP'len1 hP'comp⟩

end KilianIK97

/-! ### 4. GIKM '98 Conditional Disclosure of Secrets (CDS) and `AccessScheme` Bridges -/

section CDSBridge

/-- A Conditional Disclosure of Secrets (CDS) protocol with parties `ι`, input types `X`, message
types `M`, secret space `S`, and unified shared randomness distribution `randDist` over `R`
(Gertner–Ishai–Kushilevitz–Malkin, STOC '98 / JCSS '00). -/
structure CDSScheme (ι : Type*) (X M : ι → Type*) (S R : Type*) where
  /-- Unified distribution of the common randomness shared by the parties. -/
  randDist : PMF R
  /-- Party `i`'s encoder given its input `x i`, the secret `s`, and shared randomness `r`. -/
  enc : ∀ i, X i → S → R → M i
  /-- Referee's decoder given public inputs `x` and received message tuple `m`. -/
  dec : (∀ i, X i) → (∀ i, M i) → S

namespace CDSScheme

variable {ι : Type*} {X M : ι → Type*} {S R : Type*}

/-- Deterministic message tuple produced on inputs `x`, secret `s`, and randomness `r`. -/
@[expose] def msg (C : CDSScheme ι X M S R) (x : ∀ i, X i) (s : S) (r : R) : ∀ i, M i :=
  fun i => C.enc i (x i) s r

/-- Message distribution induced by `C.randDist` on inputs `x` and secret `s`. -/
@[expose] noncomputable def msgDist (C : CDSScheme ι X M S R) (x : ∀ i, X i) (s : S) :
    PMF (∀ i, M i) :=
  C.randDist.map (C.msg x s)

/-- CDS correctness for predicate `P`: whenever `P x = true`, every supported message tuple
decodes to the secret `s`. -/
@[expose] def IsCorrect (C : CDSScheme ι X M S R) (P : (∀ i, X i) → Bool) : Prop :=
  ∀ x s m, P x = true → m ∈ (C.msgDist x s).support → C.dec x m = s

/-- CDS perfect secret-hiding privacy for predicate `P`: whenever `P x = false`, any two secrets
induce the exact same message distribution. -/
@[expose] def IsPrivate (C : CDSScheme ι X M S R) (P : (∀ i, X i) → Bool) : Prop :=
  ∀ x s s', P x = false → C.msgDist x s = C.msgDist x s'

end CDSScheme

/-- Construct a `CDSScheme` for `P` from a `PSMScheme` computing
`fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none`. -/
@[expose] def cdsOfPSM {ι : Type*} {X M : ι → Type*} {S R : Type*}
    (psm : PSMScheme ι (fun i => X i × S) M R (Option S)) (s₀ : S) :
    CDSScheme ι X M S R where
  randDist := psm.randDist
  enc i xi s r := psm.enc i (xi, s) r
  dec _ m := (psm.dec m).getD s₀

/-- **GIKM '98 PSM → CDS Reduction**: any correct and perfectly private PSM for the conditional
release function `if P x then some s else none` yields a correct and perfectly private CDS scheme
for `P`. -/
theorem cds_of_psm {ι : Type*} {X M : ι → Type*} {S R : Type*}
    (psm : PSMScheme ι (fun i => X i × S) M R (Option S))
    (P : (∀ i, X i) → Bool) (i₀ : ι) (s₀ : S)
    (hcorr : psm.IsCorrect fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none)
    (hpriv : psm.IsPerfectlyPrivate
      fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none) :
    (cdsOfPSM psm s₀).IsCorrect P ∧ (cdsOfPSM psm s₀).IsPrivate P := by
  refine ⟨fun x s m hPx hm => ?_, fun x s s' hPx => ?_⟩
  · have hdec := hcorr (fun i => (x i, s)) m hm
    simp only [cdsOfPSM, hdec, hPx, ↓reduceIte, Option.getD_some]
  · exact psm.msgDist_eq_of_isPerfectlyPrivate hpriv (by simp [hPx])

/-- Construct a 1-bit `CDSScheme` for `P` from a `PSMScheme` computing `P x && s`. -/
@[expose] def cdsOfPSMBool {ι : Type*} {X M : ι → Type*} {R : Type*}
    (psm : PSMScheme ι (fun i => X i × Bool) M R Bool) :
    CDSScheme ι X M Bool R where
  randDist := psm.randDist
  enc i xi s r := psm.enc i (xi, s) r
  dec _ m := psm.dec m

/-- **GIKM '98 1-Bit PSM → CDS Reduction**: any correct and perfectly private PSM for
`fun xs => P x && s` yields a correct and perfectly private 1-bit CDS scheme for `P`. -/
theorem cds_of_psm_bool {ι : Type*} {X M : ι → Type*} {R : Type*}
    (psm : PSMScheme ι (fun i => X i × Bool) M R Bool)
    (P : (∀ i, X i) → Bool) (i₀ : ι)
    (hcorr : psm.IsCorrect fun xs => P (fun i => (xs i).1) && (xs i₀).2)
    (hpriv : psm.IsPerfectlyPrivate fun xs => P (fun i => (xs i).1) && (xs i₀).2) :
    (cdsOfPSMBool psm).IsCorrect P ∧ (cdsOfPSMBool psm).IsPrivate P := by
  refine ⟨fun x s m hPx hm => ?_, fun x s s' hPx => ?_⟩
  · have hdec := hcorr (fun i => (x i, s)) m hm
    simpa [cdsOfPSMBool, hPx] using hdec
  · exact psm.msgDist_eq_of_isPerfectlyPrivate hpriv (by simp [hPx])

/-- Coalition of parties whose indicator bit in `x : Party → Bool` is `true`. -/
@[expose] def cdsActiveCoalition {Party : Type*} [Fintype Party] (x : Party → Bool) :
    Finset Party :=
  Finset.univ.filter fun i => x i = true

/-- Indicator-set predicate of a monotone access structure `A`. -/
@[expose] def accessPred {Party : Type*} [Fintype Party] (A : AccessStructure Party)
    [DecidablePred A.authorized] (x : Party → Bool) : Bool :=
  decide (A.authorized (cdsActiveCoalition x))

/-- Construct a `CDSScheme` for the authorized-set predicate of an `AccessScheme` under any
allowed key source `μ`. Active parties reveal their share; inactive parties send `none`. -/
@[expose] def cdsOfAccessScheme {Secret Key Party : Type*} [Fintype Party]
    {Share : Party → Type*} (scheme : AccessScheme Secret Key Party Share) (μ : PMF Key) :
    CDSScheme Party (fun _ => Bool) (fun i => Option (Share i)) Secret Key where
  randDist := μ
  enc i b s k := if b then some (scheme.share k s i) else none
  dec x m :=
    let S := cdsActiveCoalition x
    if h : ∀ i : S, (m i.1).isSome then
      scheme.reconstruct S fun i => (m i.1).get (h i)
    else
      scheme.reconstruct ∅ fun i => False.elim (Finset.notMem_empty i.1 i.2)

/-- **`AccessScheme` → CDS Bridge**: every `AccessScheme` with an allowed source `μ ∈ sources`
induces a correct and perfectly private `CDSScheme` for `accessPred scheme.access`, and inactive
parties deterministically send `none`. -/
theorem cds_of_accessScheme {Secret Key Party : Type*} [Fintype Party]
    {Share : Party → Type*} (scheme : AccessScheme Secret Key Party Share)
    [DecidablePred scheme.access.authorized] {μ : PMF Key} (hμ : μ ∈ scheme.sources) :
    (cdsOfAccessScheme scheme μ).IsCorrect (accessPred scheme.access) ∧
      (cdsOfAccessScheme scheme μ).IsPrivate (accessPred scheme.access) ∧
      ∀ i s k, (cdsOfAccessScheme scheme μ).enc i false s k = none := by
  refine ⟨fun x s m hPx hm => ?_, fun x s₀ s₁ hPx => ?_, fun _ _ _ => rfl⟩
  · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    have hauth : scheme.access.authorized (cdsActiveCoalition x) :=
      of_decide_eq_true hPx
    have hsome : ∀ i : cdsActiveCoalition x,
        ((cdsOfAccessScheme scheme μ).msg x s k i.1).isSome := fun i => by
      have hi : x i.1 = true := (Finset.mem_filter.mp i.2).2
      simp [CDSScheme.msg, cdsOfAccessScheme, hi]
    change (if h : ∀ i : cdsActiveCoalition x,
        ((cdsOfAccessScheme scheme μ).msg x s k i.1).isSome then
      scheme.reconstruct (cdsActiveCoalition x) fun i =>
        ((cdsOfAccessScheme scheme μ).msg x s k i.1).get (h i)
      else _) = s
    have hview : (fun i : cdsActiveCoalition x =>
        ((cdsOfAccessScheme scheme μ).msg x s k i.1).get (hsome i)) =
        fun i : cdsActiveCoalition x => scheme.share k s i.1 := by
      funext i
      have hi : x i.1 = true := (Finset.mem_filter.mp i.2).2
      simp [CDSScheme.msg, cdsOfAccessScheme, hi]
    rw [dite_eq_left_of_eq_true (eq_true hsome), hview]
    exact scheme.correct k s (cdsActiveCoalition x) hauth
  · have hunauth : ¬ scheme.access.authorized (cdsActiveCoalition x) :=
      of_decide_eq_false hPx
    let lift : ((i : cdsActiveCoalition x) → Share i.1) → ∀ i : Party, Option (Share i) :=
      fun v i => if hi : x i = true then
        some (v ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) else none
    have hmsg (s : Secret) :
        (cdsOfAccessScheme scheme μ).msgDist x s =
          (scheme.viewDist μ (cdsActiveCoalition x) s).map lift := by
      rw [CDSScheme.msgDist, AccessScheme.viewDist, AccessStructure.viewDistOf, PMF.map_comp]
      refine congrArg (fun g => μ.map g) (funext fun k => funext fun i => ?_)
      by_cases hi : x i = true <;> simp [CDSScheme.msg, cdsOfAccessScheme, lift, hi]
    rw [hmsg s₀, hmsg s₁, scheme.viewDist_eq_of_not_authorized hμ hunauth s₀ s₁]

/-- Construct an `AccessScheme` over an arbitrary monotone `AccessStructure` from a silent-on-false
correct and private `CDSScheme` for `accessPred A`. -/
@[expose] noncomputable def accessSchemeOfCDS {Secret Party R : Type*} [Fintype Party]
    [DecidableEq Party] {M : Party → Type*}
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (cds : CDSScheme Party (fun _ => Bool) M Secret R)
    (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred A))
    (hpriv : cds.IsPrivate (accessPred A)) :
    AccessScheme Secret {r : R // r ∈ cds.randDist.support} Party M where
  access := A
  sources := SourceClass.singleton (psmSupportPMF cds.randDist)
  share k s i := cds.enc i true s k.1
  reconstruct S v :=
    cds.dec (fun i => decide (i ∈ S)) fun i => if hi : i ∈ S then v ⟨i, hi⟩ else bot i
  correct k s S hauth := by
    let x : Party → Bool := fun i => decide (i ∈ S)
    have hcoal : cdsActiveCoalition x = S := by
      ext i
      simp [cdsActiveCoalition, x]
    have hPx : accessPred A x = true := by
      simp [accessPred, hcoal, hauth]
    have hmsg : (fun i => if hi : i ∈ S then cds.enc i true s k.1 else bot i) =
        cds.msg x s k.1 := by
      funext i
      by_cases hi : i ∈ S <;> simp [CDSScheme.msg, x, hi, hsilent]
    rw [hmsg]
    exact hcorr x s (cds.msg x s k.1) hPx
      ((PMF.mem_support_map_iff _ _ _).mpr ⟨k.1, k.2, rfl⟩)
  view_indist P hP S hunauth s₀ s₁ := by
    rw [Set.mem_singleton_iff.mp hP]
    let x : Party → Bool := fun i => decide (i ∈ S)
    have hcoal : cdsActiveCoalition x = S := by
      ext i
      simp [cdsActiveCoalition, x]
    have hPx : accessPred A x = false := by
      simp [accessPred, hcoal, hunauth]
    let proj : (∀ i : Party, M i) → ((i : S) → M i.1) := fun m i => m i.1
    have hview (s : Secret) :
        AccessStructure.viewDistOf (psmSupportPMF cds.randDist)
          (fun k s' i => cds.enc i true s' k.1) S s =
          (cds.msgDist x s).map proj := by
      rw [AccessStructure.viewDistOf, CDSScheme.msgDist, PMF.map_comp]
      conv_rhs => rw [← psmSupportPMF_map_val cds.randDist, PMF.map_comp]
      congr 1
      funext k i
      simp [CDSScheme.msg, proj, x, i.2]
    rw [hview s₀, hview s₁, hpriv x s₀ s₁ hPx]

/-- Threshold specialization of `accessSchemeOfCDS` for `AccessStructure.threshold Party t`. -/
@[expose] noncomputable def accessSchemeOfCDSThreshold {Secret Party R : Type*} [Fintype Party]
    [DecidableEq Party] {M : Party → Type*} (t : ℕ)
    (cds : CDSScheme Party (fun _ => Bool) M Secret R)
    (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred (AccessStructure.threshold Party t)))
    (hpriv : cds.IsPrivate (accessPred (AccessStructure.threshold Party t))) :
    AccessScheme Secret {r : R // r ∈ cds.randDist.support} Party M :=
  accessSchemeOfCDS (AccessStructure.threshold Party t) cds bot hsilent hcorr hpriv

/-- **CDS → Threshold `AccessScheme` Bridge** (with `AccessStructure.Privacy` guarantees):
a silent-on-false threshold-`t` `CDSScheme` induces an `AccessScheme` for
`AccessStructure.threshold Party t` that satisfies posterior privacy (`PerfectlyPrivate`),
zero mutual information for every coalition of size `< t`, and zero conditional secret entropy
for every coalition of size `≥ t`. -/
theorem accessScheme_of_cds_threshold {Secret Party R : Type*} [Fintype Party]
    [DecidableEq Party] [Finite Secret] {M : Party → Type*} [∀ i, Finite (M i)] (t : ℕ)
    (cds : CDSScheme Party (fun _ => Bool) M Secret R)
    (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred (AccessStructure.threshold Party t)))
    (hpriv : cds.IsPrivate (accessPred (AccessStructure.threshold Party t))) :
    let scheme := accessSchemeOfCDSThreshold t cds bot hsilent hcorr hpriv
    scheme.access = AccessStructure.threshold Party t ∧
      scheme.PerfectlyPrivate ∧
      (∀ (S : Finset Party), S.card < t → ∀ secretDist : PMF Secret,
        mutualInfo (jointSecretView (psmSupportPMF cds.randDist) scheme.share S secretDist) = 0) ∧
      (∀ (S : Finset Party), t ≤ S.card → ∀ secretDist : PMF Secret,
        conditionalEntropy
          ((jointSecretView (psmSupportPMF cds.randDist) scheme.share S secretDist).map
            Prod.swap) = 0) := by
  let scheme := accessSchemeOfCDSThreshold t cds bot hsilent hcorr hpriv
  refine ⟨rfl, scheme.perfectlyPrivate, fun S hS secretDist => ?_, fun S hS secretDist => ?_⟩
  · exact scheme.mutualInfo_view_eq_zero (Set.mem_singleton _)
      (by simp [scheme, accessSchemeOfCDSThreshold, accessSchemeOfCDS]; omega) secretDist
  · exact scheme.conditionalEntropy_secret_given_view_eq_zero (psmSupportPMF cds.randDist)
      (by simp [scheme, accessSchemeOfCDSThreshold, accessSchemeOfCDS, hS]) secretDist

end CDSBridge

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete witness for `fknEqPSM 5` over `ZMod 5`: verifies exact correctness and privacy,
decodes `true` on `(2, 2)` and `false` on `(1, 3)`, and confirms identical message distributions
between distinct equal pairs `(2, 2), (4, 4)` and between distinct unequal pairs `(1, 3), (0, 4)`.
-/
theorem witness_fknEq_mod5 :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    (fknEqPSM 5).IsCorrect (fun x : Fin 2 → ZMod 5 => decide (x 0 = x 1)) ∧
      (fknEqPSM 5).IsPerfectlyPrivate (fun x : Fin 2 → ZMod 5 => decide (x 0 = x 1)) ∧
      (∀ m ∈ ((fknEqPSM 5).msgDist (psmVec2 (2 : ZMod 5) 2)).support,
        (fknEqPSM 5).dec m = true) ∧
      (∀ m ∈ ((fknEqPSM 5).msgDist (psmVec2 (1 : ZMod 5) 3)).support,
        (fknEqPSM 5).dec m = false) ∧
      (fknEqPSM 5).msgDist (psmVec2 (2 : ZMod 5) 2) =
        (fknEqPSM 5).msgDist (psmVec2 (4 : ZMod 5) 4) ∧
      (fknEqPSM 5).msgDist (psmVec2 (1 : ZMod 5) 3) =
        (fknEqPSM 5).msgDist (psmVec2 (0 : ZMod 5) 4) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcorr := fknEqPSM_correct 5
  have hpriv := fknEqPSM_private 5
  refine ⟨hcorr, hpriv, ?_, ?_, ?_, ?_⟩
  · intro m hm
    exact (hcorr _ m hm).trans (by decide)
  · intro m hm
    exact (hcorr _ m hm).trans (by decide)
  · exact (fknEqPSM 5).msgDist_eq_of_isPerfectlyPrivate hpriv (by decide)
  · exact (fknEqPSM 5).msgDist_eq_of_isPerfectlyPrivate hpriv (by decide)

/-- First 5-cycle `(0 1 2 3 4)` in `Equiv.Perm (Fin 5)`. -/
@[expose] def kilianS5CycleA : Equiv.Perm (Fin 5) :=
  List.formPerm ([0, 1, 2, 3, 4] : List (Fin 5))

/-- Second 5-cycle `(0 2 4 3 1)` in `Equiv.Perm (Fin 5)`. -/
@[expose] def kilianS5CycleB : Equiv.Perm (Fin 5) :=
  List.formPerm ([0, 2, 4, 3, 1] : List (Fin 5))

/-- Commutator 5-cycle `kilianS5CycleA * kilianS5CycleB * kilianS5CycleA⁻¹ * kilianS5CycleB⁻¹`. -/
@[expose] def kilianS5Comm : Equiv.Perm (Fin 5) :=
  kilianS5CycleA * kilianS5CycleB * kilianS5CycleA⁻¹ * kilianS5CycleB⁻¹

/-- Length-4 `S₅` permutation branching program computing 2-party AND via Barrington's commutator
construction (`MonoidProgram.Computes.and`). -/
@[expose] def kilianS5AndProg : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
  let P₀ : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 0 kilianS5CycleA 1)
  let P₁ : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 1 kilianS5CycleB 1)
  P₀ * P₁ * P₀.inv * P₁.inv

/-- Concrete witness for 2-party AND via `kilianMonoidPSM` over `Equiv.Perm (Fin 5)`:
verifies program length `4`, exact correctness and perfect privacy on all 4 Boolean input pairs,
identical message distributions across the three `false`-output pairs, and exact `BranchingProgram`
equivalence of size `5 * 120 = 600`. -/
theorem witness_kilian_S5_and :
    kilianS5AndProg.toList.length = 4 ∧
      (kilianMonoidPSM kilianS5AndProg kilianS5Comm).IsCorrect
        (fun x : Fin 2 → Bool => x 0 && x 1) ∧
      (kilianMonoidPSM kilianS5AndProg kilianS5Comm).IsPerfectlyPrivate
        (fun x : Fin 2 → Bool => x 0 && x 1) ∧
      (∀ m ∈ ((kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist
        (psmVec2 false false)).support,
        (kilianMonoidPSM kilianS5AndProg kilianS5Comm).dec m = false) ∧
      (∀ m ∈ ((kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist
        (psmVec2 false true)).support,
        (kilianMonoidPSM kilianS5AndProg kilianS5Comm).dec m = false) ∧
      (∀ m ∈ ((kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist
        (psmVec2 true false)).support,
        (kilianMonoidPSM kilianS5AndProg kilianS5Comm).dec m = false) ∧
      (∀ m ∈ ((kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist
        (psmVec2 true true)).support,
        (kilianMonoidPSM kilianS5AndProg kilianS5Comm).dec m = true) ∧
      (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist (psmVec2 false false) =
        (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist (psmVec2 false true) ∧
      (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist (psmVec2 false true) =
        (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist (psmVec2 true false) ∧
      (psmBranchingProgramOfMonoid kilianS5AndProg kilianS5Comm).size = 600 := by
  have hlen : kilianS5AndProg.toList.length = 4 := by
    simp [kilianS5AndProg, FreeMonoid.toList_mul, MonoidProgram.length_inv]
  have hP0 : MonoidProgram.Computes
      (FreeMonoid.of (Instruction.cond (0 : Fin 2) kilianS5CycleA 1))
      kilianS5CycleA (fun x : Fin 2 → Bool => x 0) := fun x => by
    cases hx : x 0 <;> simp [hx]
  have hP1 : MonoidProgram.Computes
      (FreeMonoid.of (Instruction.cond (1 : Fin 2) kilianS5CycleB 1))
      kilianS5CycleB (fun x : Fin 2 → Bool => x 1) := fun x => by
    cases hx : x 1 <;> simp [hx]
  have hcomp : kilianS5AndProg.Computes kilianS5Comm (fun x : Fin 2 → Bool => x 0 && x 1) :=
    MonoidProgram.Computes.and hP0 hP1
  have hne : kilianS5Comm ≠ 1 := by decide
  have hcorr := kilianMonoidPSM_correct hne hcomp
  have hpriv := kilianMonoidPSM_private (by omega : 1 ≤ kilianS5AndProg.toList.length) hcomp
  have hbp := (psmBranchingProgramOfMonoid_spec hne hcomp).2
  refine ⟨hlen, hcorr, hpriv,
    fun m hm => (hcorr _ m hm).trans rfl,
    fun m hm => (hcorr _ m hm).trans rfl,
    fun m hm => (hcorr _ m hm).trans rfl,
    fun m hm => (hcorr _ m hm).trans rfl,
    (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist_eq_of_isPerfectlyPrivate hpriv rfl,
    (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist_eq_of_isPerfectlyPrivate hpriv rfl, ?_⟩
  rw [hbp, hlen]
  decide

/-- Non-vacuity witness directly instantiating `barrington_and_not_psm` on concrete 1-instruction
5-cycle programs over `Equiv.Perm (Fin 5)` for `!x 0` and `x 0 && x 1`. -/
theorem witness_barrington_S5_not_and :
    let P₀ : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
      FreeMonoid.of (Instruction.cond 0 kilianS5CycleA 1)
    let P₁ : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
      FreeMonoid.of (Instruction.cond 1 kilianS5CycleB 1)
    let Pnot := MonoidProgram.mulLeft kilianS5CycleA P₀.inv
    let Pand := P₀ * P₁ * P₀.inv * P₁.inv
    ((kilianMonoidPSM Pnot kilianS5CycleA).IsCorrect (fun x : Fin 2 → Bool => !x 0) ∧
      (kilianMonoidPSM Pnot kilianS5CycleA).IsPerfectlyPrivate (fun x : Fin 2 → Bool => !x 0)) ∧
    ((kilianMonoidPSM Pand kilianS5Comm).IsCorrect (fun x : Fin 2 → Bool => x 0 && x 1) ∧
      (kilianMonoidPSM Pand kilianS5Comm).IsPerfectlyPrivate
        (fun x : Fin 2 → Bool => x 0 && x 1)) := by
  have hσ : Equiv.Perm.IsFiveCycle kilianS5CycleA :=
    Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
  have hcommEq : kilianS5Comm = List.formPerm ([0, 3, 2, 4, 1] : List (Fin 5)) := by decide
  have hcomm : Equiv.Perm.IsFiveCycle kilianS5Comm := by
    rw [hcommEq]
    exact Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
  have hP0 : MonoidProgram.Computes
      (FreeMonoid.of (Instruction.cond (0 : Fin 2) kilianS5CycleA 1))
      kilianS5CycleA (fun x : Fin 2 → Bool => x 0) := fun x => by
    cases hx : x 0 <;> simp [hx]
  have hP1 : MonoidProgram.Computes
      (FreeMonoid.of (Instruction.cond (1 : Fin 2) kilianS5CycleB 1))
      kilianS5CycleB (fun x : Fin 2 → Bool => x 1) := fun x => by
    cases hx : x 1 <;> simp [hx]
  exact barrington_and_not_psm hσ hcomm hP0 hP1 (by simp)

end Witnesses

end PaperLib.InformationTheory.Cryptography.MultipartyComputation
