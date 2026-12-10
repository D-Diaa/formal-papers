/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Crypto.Computational.LWE.DualRegev
public import PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.GPV.Signature
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# GPV '08 IBE Adaptive ROM Game Hops (Hops 0 → 4)

This module defines the adaptive random-oracle IND-ID-CPA game `gpvIBEGame` for the GPV '08
Dual-Regev IBE scheme ([GentryPeikertVaikuntanathan2008], Section 7.2), together with the
first game hops reducing `gpvIBEGame` to the target-slot guessing game `gpvIBEGame4`:

1. `gpvIBE_hop03_advantage_le`: replaces `T.samplePre` by `gpvCondPre D A`, `T.trapGen.fst` by
   uniform `A`, and uniform digests by `gpvSyndromeDist D A`.
2. `gpvIBE_game3_eq_mul_game4`: exact `(q_1 + 1)` target-slot guessing identity.

## Main Definitions

* `gpvProbQueryBounded`: external query budget for `ProbOracleComp`.
* `GPVIBEOracleSpec`, `GPVIBEAdversary`, `GPVIBEAdversary.QueryBounded`, `GPVIBEState`:
  adaptive ROM IND-ID-CPA adversary interface.
* `gpvIBEHandler`, `gpvIBEGameCore`, `gpvIBEGame`, `gpvTargetSlot`, `gpvIsTargetKey`:
  memoized ROM IBE game and canonical target-slot indexing.
* `gpvIBEGame3`, `gpvIBEGame4`: syndrome-distribution and target-slot guessing games.

## Main Results

* `gpvCloseTo_runWith_of_queryBounded`, `gpvMeasure_le_of_probQueryBounded`: `ProbOracleComp`
  `CloseTo` and state-size bounds.
* `gpvIBE_hop03_advantage_le`, `gpvIBE_game3_eq_mul_game4`: modular game-hopping steps for
  `gpvIBE_ind_id_cpa_advantage_le`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New Cryptographic
  Constructions*, STOC 2008, Section 7.2][GentryPeikertVaikuntanathan2008].
-/

public section

namespace PaperLib.InformationTheory.Cryptography.LatticeTrapdoor

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev
open scoped BigOperators ENNReal NNReal Matrix

/-! ### `ProbOracleComp` Query-Bounded `CloseTo` and Abort-Masking Helpers -/

section ProbOracleHelpers

variable {Query State α : Type} {spec : Query → Type}

/-- External query budget for a `ProbOracleComp`: counts external oracle calls while charging `0`
for private uniform sampling calls. -/
@[expose] def gpvProbQueryBounded (prog : ProbOracleComp spec α) (B : ℕ) : Prop :=
  OracleComp.IsCostBounded (Sum.elim (fun _ : ℕ => 0) (fun _ : Query => 1)) prog B

/-- Replacing the external stateful handler of `ProbOracleComp.runWith` by a `δ`-close handler
shifts the joint output-and-state distribution by at most `B * δ` on a `B`-query program. -/
theorem gpvCloseTo_runWith_of_queryBounded
    (h₁ h₂ : (q : Query) → StateT State PMF (spec q)) {δ : ℝ≥0∞}
    (hstep : ∀ q s, CloseTo (h₁ q s) (h₂ q s) δ)
    {prog : ProbOracleComp spec α} {B : ℕ} (hB : gpvProbQueryBounded prog B) (s : State) :
    CloseTo (ProbOracleComp.runWith h₁ prog s) (ProbOracleComp.runWith h₂ prog s)
      ((B : ℝ≥0∞) * δ) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  refine gpvCloseTo_run_interpret_of_costBounded
    (Sum.elim (fun _ : ℕ => 0) (fun _ : Query => 1)) _ _ (fun q st => ?_) hB s
  cases q with
  | inl n =>
    simp only [Sum.elim_inl, Nat.cast_zero, zero_mul, OracleComp.sumHandler]
    exact CloseTo.refl _
  | inr q =>
    simp only [Sum.elim_inr, Nat.cast_one, one_mul, OracleComp.sumHandler]
    exact hstep q st

/-- If every external call grows `size` by at most `1`, then a `B`-query `ProbOracleComp` grows
`size` by at most `B`. -/
theorem gpvMeasure_le_of_probQueryBounded
    (h : (q : Query) → StateT State PMF (spec q)) (size : State → ℕ)
    (hstep : ∀ q s res s', (res, s') ∈ (h q s).support → size s' ≤ size s + 1)
    {prog : ProbOracleComp spec α} {B : ℕ} (hB : gpvProbQueryBounded prog B)
    {s s' : State} {res : α} (hmem : (res, s') ∈ (ProbOracleComp.runWith h prog s).support) :
    size s' ≤ size s + B := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
  refine OracleComp.IsCostBounded.measure_le hB _ size (fun q st a st' ha => ?_) hmem
  cases q with
  | inl n =>
    simp only [Sum.elim_inl, OracleComp.sumHandler] at ha ⊢
    change (a, st') ∈ ((ProbComp.unifOracle n).map (·, st)).support at ha
    obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    rw [(Prod.mk.inj heq).2]; omega
  | inr q =>
    simp only [Sum.elim_inr, OracleComp.sumHandler] at ha ⊢
    exact hstep q st a st' ha

end ProbOracleHelpers

/-! ### Adaptive ROM IND-ID-CPA Game Definitions -/

/-- Oracle interface of an adaptive ROM IBE adversary: `.inl id` queries key extraction
`Extract(id)` returning `Fin m → ℤ`; `.inr id` queries the random oracle `H(id)`. -/
abbrev GPVIBEOracleSpec (n m w : ℕ) (ID : Type) : OracleSpec (ID ⊕ ID) :=
  (fun _ : ID => Fin m → ℤ) ⊕ₒ (fun _ : ID => Fin n → ZMod (2 ^ w))

/-- A two-stage adaptive ROM IND-ID-CPA adversary against `gpvIBE`. -/
structure GPVIBEAdversary (n m w : ℕ) (ID : Type) where
  /-- Phase 1: given master public key `A`, query `Extract` and `H` and choose
  `((id*, m₀, m₁), state)`. -/
  choose : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →
    ProbOracleComp (GPVIBEOracleSpec n m w ID) ((ID × Bool × Bool) × List Bool)
  /-- Phase 2: given saved state and challenge ciphertext, query `Extract` and `H` and output a
  distinguishing bit. -/
  guess : List Bool → Ciphertext m w → ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool

/-- Query budgets `(q_1, q_2)` on phases 1 and 2 of a `GPVIBEAdversary`. -/
@[expose] def GPVIBEAdversary.QueryBounded {n m w : ℕ} {ID : Type}
    (adv : GPVIBEAdversary n m w ID) (q_1 q_2 : ℕ) : Prop :=
  (∀ A, gpvProbQueryBounded (adv.choose A) q_1) ∧
  (∀ st ct, gpvProbQueryBounded (adv.guess st ct) q_2)

/-- Combined `(H, Extract)` state `(hCache, kCache)` for the memoized ROM IBE game. -/
abbrev GPVIBEState (n m w : ℕ) (ID : Type) :=
  List (ID × (Fin n → ZMod (2 ^ w))) × List (ID × (Fin m → ℤ))

/-- Parameterized memoized `(Extract, H)` oracle handler: `H` draws fresh digests from `hDist`,
and `Extract` draws fresh secret keys from `kSampler u` and memoizes per identity. -/
@[expose] noncomputable def gpvIBEHandler {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID) PMF (GPVIBEOracleSpec n m w ID q)
  | .inl id => fun (hCache, kCache) =>
    (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
      match kCache.lookup id with
      | some e => PMF.pure (e, (hCache', kCache))
      | none => (kSampler u).map fun e => (e, (hCache', (id, e) :: kCache))
  | .inr id => fun (hCache, kCache) =>
    (memoize (fun _ => hDist) id hCache).map fun (u, hCache') => (u, (hCache', kCache))

/-- Generic two-stage ROM IND-ID-CPA game core for a fixed public matrix `A`, digest distribution
`hDist`, and key-extraction kernel `kSampler`. -/
@[expose] noncomputable def gpvIBEGameCore {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (η : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) (adv.choose A) ([], [])).bind
    fun (((idStar, m₀, m₁), st), (hCache₁, kCache₁)) =>
      (memoize (fun _ => hDist) idStar hCache₁).bind fun (uStar, hCache₁') =>
        (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) (adv.guess st ct)
            (hCache₁', kCache₁)).map fun (b, (_, kCache₂)) =>
              if (kCache₂.lookup idStar).isSome then false else b

/-- The adaptive ROM IND-ID-CPA security game for `gpvIBE T η`
([GentryPeikertVaikuntanathan2008], Section 7.2), sharing the exact same `T.trapGen`, `T.samplePre`,
and `DualRegev.encrypt η` as `gpvIBE_correct`. -/
@[expose] noncomputable def gpvIBEGame {n m w : ℕ} {Trapdoor ID : Type} [DecidableEq ID]
    (T : GPVTrapdoor n m w Trapdoor) (η : ℕ) (adv : GPVIBEAdversary n m w ID) (bit : Bool) :
    Game :=
  (ProbComp.eval T.trapGen).bind fun (A, tr) =>
    gpvIBEGameCore η A (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
      (fun u => ProbComp.eval (T.samplePre tr u)) adv bit

/-- Canonical target slot in `Fin (q_1 + 1)`: if `idStar` appears in `keys`, returns its
chronological insertion index in `keys.reverse`; otherwise returns `q_1`. -/
@[expose] def gpvTargetSlot {ID : Type} [DecidableEq ID] (q_1 : ℕ) (keys : List ID)
    (idStar : ID) : Fin (q_1 + 1) :=
  let rev := keys.reverse
  if h : rev.idxOf idStar < q_1 ∧ idStar ∈ keys then
    ⟨rev.idxOf idStar, by omega⟩
  else
    ⟨q_1, Nat.lt_succ_self q_1⟩

/-- Check whether `id` is the entry at chronological slot `iStar` of `hCache`. -/
@[expose] def gpvIsTargetKey {n w q_1 : ℕ} {ID : Type} [DecidableEq ID]
    (hCache : List (ID × (Fin n → ZMod (2 ^ w)))) (iStar : Fin (q_1 + 1)) (id : ID) : Bool :=
  if h : iStar.val < hCache.length then
    decide ((hCache.reverse[iStar.val]'(by simpa using h)).1 = id)
  else false

/-! ### List, Memoization, and Target-Slot Lemmas -/

section SlotLemmas

variable {n w q_1 : ℕ} {ID : Type} [DecidableEq ID]

theorem gpvLookup_eq_some_of_mem_nodup {α β : Type} [DecidableEq α]
    {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup) {k : α} {v : β} (hmem : (k, v) ∈ l) :
    l.lookup k = some v := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup_cons]
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp
    · have hbeq : (k == a) = false := beq_false_of_ne fun h => hnd.1 (h ▸ List.mem_map_of_mem htl)
      rw [hbeq]; exact ih hnd.2 htl

theorem gpvLookup_eq_none_iff_not_mem {α β : Type} [DecidableEq α]
    {l : List (α × β)} (k : α) : l.lookup k = none ↔ k ∉ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup_cons, List.map_cons, List.mem_cons, not_or]
    cases hbeq : (k == a)
    · have hne : k ≠ a := by simpa using hbeq
      simp [hne, ih]
    · have heq : k = a := eq_of_beq hbeq
      simp [heq]

theorem gpvMemoize_step (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (id : ID) {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hCache.map Prod.fst).Nodup) {u h'}
    (hm : (u, h') ∈ (memoize (fun _ => hDist) id hCache).support) :
    ((h' = hCache ∧ hCache.lookup id = some u) ∨
      (h' = (id, u) :: hCache ∧ hCache.lookup id = none)) ∧
    (h'.map Prod.fst).Nodup ∧ h'.length ≤ hCache.length + 1 := by
  cases hlk : hCache.lookup id with
  | some u₀ =>
    rw [memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
    exact ⟨Or.inl ⟨rfl, rfl⟩, hnd, Nat.le_succ _⟩
  | none =>
    rw [memoize_of_none _ _ _ hlk, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨u₀, -, hp⟩ := hm
    rw [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨Or.inr ⟨rfl, rfl⟩, List.nodup_cons.mpr ⟨(gpvLookup_eq_none_iff_not_mem id).mp hlk, hnd⟩,
      le_rfl⟩

theorem gpvMemoize_length_le (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (id : ID) (hCache : List (ID × (Fin n → ZMod (2 ^ w)))) {u h'}
    (hm : (u, h') ∈ (memoize (fun _ => hDist) id hCache).support) :
    h'.length ≤ hCache.length + 1 := by
  cases hlk : hCache.lookup id with
  | some _ =>
    rw [memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hm
    rw [(Prod.mk.inj hm).2]; exact Nat.le_succ _
  | none =>
    rw [memoize_of_none _ _ _ hlk, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨_, -, hp⟩ := hm
    rw [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hp
    rw [(Prod.mk.inj hp).2]; exact le_rfl

theorem gpvIsTargetKey_mono_cons {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    {iStar : Fin (q_1 + 1)} {id : ID} (x : ID × (Fin n → ZMod (2 ^ w)))
    (h : gpvIsTargetKey hCache iStar id = true) :
    gpvIsTargetKey (x :: hCache) iStar id = true := by
  unfold gpvIsTargetKey at h ⊢
  split_ifs at h with hlt
  have hlt' : iStar.val < (x :: hCache).length := Nat.lt_succ_of_lt hlt
  rw [dite_eq_left hlt']
  have hget : ((x :: hCache).reverse[iStar.val]'(by simpa using hlt')) =
      hCache.reverse[iStar.val]'(by simpa using hlt) := by
    simp only [List.reverse_cons]; exact List.getElem_append_left (by simpa using hlt)
  rwa [hget]

theorem gpvIsTargetKey_cons_self {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    {id : ID} (hnone : hCache.lookup id = none)
    (u : Fin n → ZMod (2 ^ w)) (iStar : Fin (q_1 + 1)) :
    gpvIsTargetKey ((id, u) :: hCache) iStar id = decide (hCache.length = iStar.val) := by
  unfold gpvIsTargetKey
  by_cases hlt : iStar.val < hCache.length
  · have hlt' : iStar.val < ((id, u) :: hCache).length := Nat.lt_succ_of_lt hlt
    rw [dite_eq_left hlt']
    have hget : (((id, u) :: hCache).reverse[iStar.val]'(by simpa using hlt')) =
        hCache.reverse[iStar.val]'(by simpa using hlt) := by
      simp only [List.reverse_cons]; exact List.getElem_append_left (by simpa using hlt)
    rw [hget]
    have hmem := List.mem_map_of_mem (f := Prod.fst)
      (List.mem_reverse.mp (List.getElem_mem (by simpa using hlt)))
    have hne : (hCache.reverse[iStar.val]'(by simpa using hlt)).1 ≠ id := fun heq =>
      (gpvLookup_eq_none_iff_not_mem id).mp hnone (heq ▸ hmem)
    simp only [decide_eq_false hne, decide_eq_false (Nat.ne_of_gt hlt)]
  · by_cases heq : hCache.length = iStar.val
    · have hlt' : iStar.val < ((id, u) :: hCache).length := by simp [← heq]
      rw [dite_eq_left hlt']
      have hget : (((id, u) :: hCache).reverse[iStar.val]'(by simpa using hlt')).1 = id := by
        simp [List.reverse_cons, ← heq]
      simp only [hget, decide_true, heq]
    · have hnot : ¬(iStar.val < ((id, u) :: hCache).length) := by simp; omega
      rw [dite_eq_right hnot]; simp [heq]

theorem gpvIsTargetKey_cons_ne {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    {id id' : ID} (hne : id' ≠ id) (u : Fin n → ZMod (2 ^ w)) (iStar : Fin (q_1 + 1)) :
    gpvIsTargetKey ((id, u) :: hCache) iStar id' = gpvIsTargetKey hCache iStar id' := by
  unfold gpvIsTargetKey
  by_cases hlt : iStar.val < hCache.length
  · have hlt' : iStar.val < ((id, u) :: hCache).length := Nat.lt_succ_of_lt hlt
    rw [dite_eq_left hlt', dite_eq_left hlt]
    have hget : (((id, u) :: hCache).reverse[iStar.val]'(by simpa using hlt')) =
        hCache.reverse[iStar.val]'(by simpa using hlt) := by
      simp only [List.reverse_cons]; exact List.getElem_append_left (by simpa using hlt)
    rw [hget]
  · rw [dite_eq_right hlt]
    by_cases hlt' : iStar.val < ((id, u) :: hCache).length
    · have heq : iStar.val = hCache.length := by simp at hlt'; omega
      rw [dite_eq_left hlt']
      have hget : (((id, u) :: hCache).reverse[iStar.val]'(by simpa using hlt')).1 = id := by
        simp [List.reverse_cons, heq]
      simp only [hget, decide_eq_false (Ne.symm hne)]
    · rw [dite_eq_right hlt']

theorem gpvTargetSlot_eq_iff_isTargetKey
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hCache.map Prod.fst).Nodup) (hlen : hCache.length ≤ q_1)
    (iStar : Fin (q_1 + 1)) (idStar : ID) :
    gpvTargetSlot q_1 (hCache.map Prod.fst) idStar = iStar ↔
      (iStar.val < hCache.length ∧ gpvIsTargetKey hCache iStar idStar = true) ∨
      (iStar.val = q_1 ∧ hCache.lookup idStar = none) := by
  unfold gpvTargetSlot gpvIsTargetKey
  have hrev_len : (hCache.map Prod.fst).reverse.length = hCache.length := by simp
  have hrev_nd : (hCache.map Prod.fst).reverse.Nodup := List.nodup_reverse.mpr hnd
  by_cases hmem : idStar ∈ hCache.map Prod.fst
  · have hidx_lt : (hCache.map Prod.fst).reverse.idxOf idStar < hCache.length := by
      rw [← hrev_len]; exact List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hmem)
    rw [dite_eq_left ⟨lt_of_lt_of_le hidx_lt hlen, hmem⟩]
    have hlook_ne : hCache.lookup idStar ≠ none :=
      fun h => (gpvLookup_eq_none_iff_not_mem idStar).mp h hmem
    constructor
    · intro heq
      have hval : (hCache.map Prod.fst).reverse.idxOf idStar = iStar.val := congrArg Fin.val heq
      left; refine ⟨hval ▸ hidx_lt, ?_⟩
      rw [dite_eq_left (hval ▸ hidx_lt)]
      have hget0 : ((hCache.map Prod.fst).reverse[iStar.val]'(by simpa using hval ▸ hidx_lt)) =
          idStar := by
        have h1 := List.getElem_idxOf (xs := (hCache.map Prod.fst).reverse)
          (h := by rw [hrev_len]; exact hidx_lt)
        have h2 : (hCache.map Prod.fst).reverse[iStar.val]'(by simpa using hval ▸ hidx_lt) =
            (hCache.map Prod.fst).reverse[(hCache.map Prod.fst).reverse.idxOf idStar]'(by
              rw [hrev_len]; exact hidx_lt) := by congr 1; exact hval.symm
        exact h2.trans h1
      have hget1 : (hCache.reverse.map Prod.fst)[iStar.val]'(by simpa using hval ▸ hidx_lt) =
          idStar := by simpa only [List.map_reverse] using hget0
      rw [List.getElem_map] at hget1
      exact decide_eq_true hget1
    · rintro (⟨hlt, htar⟩ | ⟨_, hnone⟩)
      · rw [dite_eq_left hlt] at htar
        have heq_id : (hCache.reverse[iStar.val]'(by simpa using hlt)).1 = idStar :=
          of_decide_eq_true htar
        apply Fin.ext; dsimp only
        have hget1 : (hCache.reverse.map Prod.fst)[iStar.val]'(by simp [hlt]) = idStar := by
          rw [List.getElem_map]; exact heq_id
        have hget : ((hCache.map Prod.fst).reverse)[iStar.val]'(by simp [hlt]) = idStar := by
          simpa only [List.map_reverse] using hget1
        have hidx_eq := hrev_nd.idxOf_getElem iStar.val (by simp [hlt])
        rwa [hget] at hidx_eq
      · exact absurd hnone hlook_ne
  · rw [dite_eq_right (fun h => hmem h.2)]
    have hlook : hCache.lookup idStar = none := (gpvLookup_eq_none_iff_not_mem idStar).mpr hmem
    constructor
    · intro heq; right; exact ⟨(congrArg Fin.val heq).symm, hlook⟩
    · rintro (⟨hlt, htar⟩ | ⟨hq, _⟩)
      · rw [dite_eq_left hlt] at htar
        have heq_id : (hCache.reverse[iStar.val]'(by simpa using hlt)).1 = idStar :=
          of_decide_eq_true htar
        exact absurd (heq_id ▸ List.mem_map_of_mem (f := Prod.fst)
          (List.mem_reverse.mp (List.getElem_mem (by simpa using hlt)))) hmem
      · exact Fin.ext hq.symm

end SlotLemmas

/-! ### Hops 0 → 3: Replacing `T.samplePre`, `T.trapGen`, and `H` -/

section Hops03

variable {n m w η q_1 q_2 : ℕ} {Trapdoor ID : Type} [DecidableEq ID]

private theorem gpvIBEHandler_closeTo_kSampler
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (k₁ k₂ : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) {ε : ℝ≥0∞}
    (hk : ∀ u, CloseTo (k₁ u) (k₂ u) ε) (q : ID ⊕ ID) (st : GPVIBEState n m w ID) :
    CloseTo (gpvIBEHandler hDist k₁ q st) (gpvIBEHandler hDist k₂ q st) ε := by
  rcases q, st with ⟨id | id, hCache, kCache⟩
  · simp only [gpvIBEHandler]
    refine CloseTo.bind_right _ fun ⟨u, h'⟩ _ => ?_
    cases kCache.lookup id with
    | some e => exact (CloseTo.refl _).mono bot_le
    | none => exact (hk u).map _
  · exact (CloseTo.refl _).mono bot_le

private theorem gpvIBEHandler_closeTo_hDist
    (h₁ h₂ : PMF (Fin n → ZMod (2 ^ w)))
    (k : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) {ε : ℝ≥0∞}
    (hh : CloseTo h₁ h₂ ε) (q : ID ⊕ ID) (st : GPVIBEState n m w ID) :
    CloseTo (gpvIBEHandler h₁ k q st) (gpvIBEHandler h₂ k q st) ε := by
  have hmem (id : ID) (hCache : List (ID × (Fin n → ZMod (2 ^ w)))) :
      CloseTo (memoize (fun _ => h₁) id hCache) (memoize (fun _ => h₂) id hCache) ε := by
    cases hlook : hCache.lookup id with
    | some u => simp only [memoize_of_some _ _ _ _ hlook]; exact (CloseTo.refl _).mono bot_le
    | none => simp only [memoize_of_none _ _ _ hlook]; exact hh.bind_left _
  rcases q, st with ⟨id | id, hCache, kCache⟩
  · exact (hmem id hCache).bind_left _
  · exact (hmem id hCache).map _

private theorem gpvIBEGameCore_closeTo_kSampler
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (k₁ k₂ : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2) (bit : Bool)
    {ε : ℝ≥0∞} (hk : ∀ u, CloseTo (k₁ u) (k₂ u) ε) :
    CloseTo (gpvIBEGameCore η A hDist k₁ adv bit) (gpvIBEGameCore η A hDist k₂ adv bit)
      (((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε) := by
  have h1 := gpvCloseTo_runWith_of_queryBounded (gpvIBEHandler hDist k₁) (gpvIBEHandler hDist k₂)
    (gpvIBEHandler_closeTo_kSampler hDist k₁ k₂ hk) (hq.1 A) ([], [])
  have hcomb : CloseTo (gpvIBEGameCore η A hDist k₁ adv bit) (gpvIBEGameCore η A hDist k₂ adv bit)
      ((q_1 : ℝ≥0∞) * ε + (q_2 : ℝ≥0∞) * ε) := by
    refine h1.bind fun ⟨⟨⟨idStar, m₀, m₁⟩, st⟩, hCache₁, kCache₁⟩ _ => ?_
    refine CloseTo.bind_right _ fun ⟨uStar, hCache₁'⟩ _ => ?_
    refine CloseTo.bind_right _ fun ct _ => ?_
    exact (gpvCloseTo_runWith_of_queryBounded (gpvIBEHandler hDist k₁) (gpvIBEHandler hDist k₂)
      (gpvIBEHandler_closeTo_kSampler hDist k₁ k₂ hk) (hq.2 st ct) (hCache₁', kCache₁)).map _
  exact hcomb.mono (le_of_eq (by rw [Nat.cast_add, add_mul]))

private theorem gpvIBEGameCore_closeTo_hDist
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (h₁ h₂ : PMF (Fin n → ZMod (2 ^ w)))
    (k : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2) (bit : Bool)
    {ε : ℝ≥0∞} (hh : CloseTo h₁ h₂ ε) :
    CloseTo (gpvIBEGameCore η A h₁ k adv bit) (gpvIBEGameCore η A h₂ k adv bit)
      (((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * ε) := by
  have h1 := gpvCloseTo_runWith_of_queryBounded (gpvIBEHandler h₁ k) (gpvIBEHandler h₂ k)
    (gpvIBEHandler_closeTo_hDist h₁ h₂ k hh) (hq.1 A) ([], [])
  have hcomb : CloseTo (gpvIBEGameCore η A h₁ k adv bit) (gpvIBEGameCore η A h₂ k adv bit)
      ((q_1 : ℝ≥0∞) * ε + (ε + (q_2 : ℝ≥0∞) * ε)) := by
    refine h1.bind fun ⟨⟨⟨idStar, m₀, m₁⟩, st⟩, hCache₁, kCache₁⟩ _ => ?_
    have hch : CloseTo (memoize (fun _ => h₁) idStar hCache₁)
        (memoize (fun _ => h₂) idStar hCache₁) ε := by
      cases hlook : hCache₁.lookup idStar with
      | some u => simp only [memoize_of_some _ _ _ _ hlook]; exact (CloseTo.refl _).mono bot_le
      | none => simp only [memoize_of_none _ _ _ hlook]; exact hh.bind_left _
    refine hch.bind fun ⟨uStar, hCache₁'⟩ _ => ?_
    refine CloseTo.bind_right _ fun ct _ => ?_
    exact (gpvCloseTo_runWith_of_queryBounded (gpvIBEHandler h₁ k) (gpvIBEHandler h₂ k)
      (gpvIBEHandler_closeTo_hDist h₁ h₂ k hh) (hq.2 st ct) (hCache₁', kCache₁)).map _
  refine hcomb.mono (le_of_eq ?_)
  push_cast; ring

/-- Game 3: uniform `A`, all digests from `gpvSyndromeDist D A`, all keys from `gpvCondPre D A`. -/
@[expose] noncomputable def gpvIBEGame3 (D : PMF (Fin m → ℤ)) (η : ℕ)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    gpvIBEGameCore η A (gpvSyndromeDist D A) (gpvCondPre D A) adv bit

/-- Combined Hop 0 → 3 advantage bound replacing `T.samplePre`, `T.trapGen`, and uniform `H`. -/
theorem gpvIBE_hop03_advantage_le
    (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2)
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u,
      CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : ∀ A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)),
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (gpvSyndromeDist D A) ε_syn) :
    Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame T η adv true) ≤
      Game.advantage (gpvIBEGame3 D η adv false) (gpvIBEGame3 D η adv true) +
        2 * ε_keyGen + 2 * ((q_1 + q_2 : ℕ) : ℝ≥0) * ε_pre +
        2 * ((q_1 + q_2 + 1 : ℕ) : ℝ≥0) * ε_syn := by
  have hclose (bit : Bool) : CloseTo (gpvIBEGame T η adv bit) (gpvIBEGame3 D η adv bit)
      ((((q_1 + q_2 : ℕ) : ℝ≥0) * ε_pre + ε_keyGen +
        ((q_1 + q_2 + 1 : ℕ) : ℝ≥0) * ε_syn : ℝ≥0) : ℝ≥0∞) := by
    let g1 := (ProbComp.eval T.trapGen).bind fun keys =>
      gpvIBEGameCore η keys.1 (PMF.uniformOfFintype _) (gpvCondPre D keys.1) adv bit
    let g2 := (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
      gpvIBEGameCore η A (PMF.uniformOfFintype _) (gpvCondPre D A) adv bit
    have h01 : CloseTo (gpvIBEGame T η adv bit) g1 (((q_1 + q_2 : ℕ) : ℝ≥0∞) * ε_pre) :=
      CloseTo.bind_right _ fun keys hkeys =>
        gpvIBEGameCore_closeTo_kSampler keys.1 _ _ _ adv hq bit (hpre keys hkeys)
    have h12 : CloseTo g1 g2 ε_keyGen := by
      have hg1 : g1 = ((ProbComp.eval T.trapGen).map Prod.fst).bind fun A =>
          gpvIBEGameCore η A (PMF.uniformOfFintype _) (gpvCondPre D A) adv bit := by
        simp only [g1, PMF.bind_map]; rfl
      rw [hg1]; exact hkey.bind_left _
    have h23 : CloseTo g2 (gpvIBEGame3 D η adv bit) (((q_1 + q_2 + 1 : ℕ) : ℝ≥0∞) * ε_syn) :=
      CloseTo.bind_right _ fun A _ =>
        gpvIBEGameCore_closeTo_hDist A _ _ _ adv hq bit (hsyn A)
    simpa [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using (h01.trans h12).trans h23
  have hf := Game.closeTo_iff_advantage_le.mp (hclose false)
  have ht := Game.closeTo_iff_advantage_le.mp (hclose true)
  calc Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame T η adv true)
      ≤ Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame3 D η adv false) +
        (Game.advantage (gpvIBEGame3 D η adv false) (gpvIBEGame3 D η adv true) +
          Game.advantage (gpvIBEGame3 D η adv true) (gpvIBEGame T η adv true)) :=
        (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl (Game.advantage_triangle _ _ _))
    _ ≤ _ := by
        rw [Game.advantage_comm (gpvIBEGame3 D η adv true)]
        refine (add_le_add hf (add_le_add le_rfl ht)).trans (le_of_eq ?_); ring

end Hops03

/-! ### Game 4: Exact `(q_1 + 1)` Target-Slot Guessing -/

section Hop34

variable {n m w η q_1 : ℕ} {ID : Type} [DecidableEq ID]

/-- Game 4: Game 3 conditioned on independent uniform guess `iStar = gpvTargetSlot`. -/
@[expose] noncomputable def gpvIBEGame4 (D : PMF (Fin m → ℤ)) (η q_1 : ℕ)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
      (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
        (adv.choose A) ([], [])).bind fun (((idStar, m₀, m₁), st), (hCache₁, kCache₁)) =>
          (memoize (fun _ => gpvSyndromeDist D A) idStar hCache₁).bind fun (uStar, hCache₁') =>
            (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m₁ else m₀))).bind fun ct =>
              (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
                (adv.guess st ct) (hCache₁', kCache₁)).map fun (b, (_, kCache₂)) =>
                  decide (gpvTargetSlot q_1 (hCache₁.map Prod.fst) idStar = iStar) &&
                    if (kCache₂.lookup idStar).isSome then false else b

/-- Exact `(q_1 + 1)`-scaling between Game 3 and Game 4. -/
theorem gpvIBE_game3_eq_mul_game4 (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID) :
    Game.advantage (gpvIBEGame3 D η adv false) (gpvIBEGame3 D η adv true) =
      ((q_1 + 1 : ℕ) : ℝ≥0) *
        Game.advantage (gpvIBEGame4 D η q_1 adv false) (gpvIBEGame4 D η q_1 adv true) := by
  have hprob (bit : Bool) :
      Game.succProbability (gpvIBEGame4 D η q_1 adv bit) =
        (((q_1 + 1 : ℕ) : ℝ≥0)⁻¹) * Game.succProbability (gpvIBEGame3 D η adv bit) := by
    rw [← ENNReal.coe_inj, ENNReal.coe_mul, Game.coe_succProbability_ennreal,
      Game.coe_succProbability_ennreal, ENNReal.coe_inv (by positivity), ENNReal.coe_natCast]
    unfold gpvIBEGame4 gpvIBEGame3 gpvIBEGameCore
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun A => ?_
    rw [← mul_assoc, mul_comm ((q_1 + 1 : ℕ) : ℝ≥0∞)⁻¹, mul_assoc]; congr 1
    rw [PMF.bind_comm, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ⟨⟨⟨idStar, m₀, m₁⟩, st⟩, hCache₁, kCache₁⟩ => ?_
    rw [← mul_assoc, mul_comm ((q_1 + 1 : ℕ) : ℝ≥0∞)⁻¹, mul_assoc]; congr 1
    let slot := gpvTargetSlot q_1 (hCache₁.map Prod.fst) idStar
    let inner := (memoize (fun _ => gpvSyndromeDist D A) idStar hCache₁).bind
      fun (uStar, hCache₁') =>
        (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
            (adv.guess st ct) (hCache₁', kCache₁)).map fun (b, (_, kCache₂)) =>
              if (kCache₂.lookup idStar).isSome then false else b
    have hcomm :
        ((PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
          (memoize (fun _ => gpvSyndromeDist D A) idStar hCache₁).bind fun (uStar, hCache₁') =>
            (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m₁ else m₀))).bind fun ct =>
              (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
                (adv.guess st ct) (hCache₁', kCache₁)).map fun (b, (_, kCache₂)) =>
                  decide (slot = iStar) &&
                    if (kCache₂.lookup idStar).isSome then false else b) true =
        ((PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
          inner.map fun r => decide (slot = iStar) && r) true := by
      congr 1; refine PMF.bind_congr_on_support _ _ _ fun iStar _ => ?_
      simp [inner, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hcomm, PMF.bind_apply, tsum_eq_single slot]
    · simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, decide_true, Bool.true_and]
      rw [show (fun r : Bool => r) = id from rfl, PMF.map_id]
    · intro iStar hi
      simp [decide_eq_false (Ne.symm hi)]
  apply NNReal.eq
  have hpos : (0 : ℝ) < ((q_1 + 1 : ℕ) : ℝ) := by positivity
  rw [Game.coe_advantage, NNReal.coe_mul, Game.coe_advantage, hprob false, hprob true,
    NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hpos.le), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

end Hop34

end PaperLib.InformationTheory.Cryptography.LatticeTrapdoor
