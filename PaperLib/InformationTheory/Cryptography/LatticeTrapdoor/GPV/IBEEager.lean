/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
public import PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.GPV.IBESlot
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# GPV '08 Dual-Regev IBE: Trapdoor-Free Simulator and Eager Non-Target Equivalence

This module defines the explicit trapdoor-free `Cslib.Crypto.Encryption.Adversary` reduction
`gpvIBEToDualRegevAdversary` for the Gentry–Peikert–Vaikuntanathan Dual-Regev IBE scheme
([GentryPeikertVaikuntanathan2008], Section 7.2) and proves that the pre-sampled target-slot game
with uniform challenge digest `uStar` coincides identically with `Encryption.publicKeyGame`
(`gpvIBE_preSlot_unif_eq_publicKeyGame`).

## Main Definitions

* `GPVIBESimCache`, `gpvIBESimHandler1ProbComp`, `gpvIBESimHandler2ProbComp`,
  `GPVIBESimSavedState`: trapdoor-free ROM/key-extraction simulator handlers and saved state.
* `gpvEncDigest`, `gpvEncOptVec`, `gpvEncSimState`, `gpvDecSimState`: injective bit-string
  serialization of simulator state.
* `gpvIBEToDualRegevAdversary`: explicit `Cslib.Crypto.Encryption.Adversary` reduction.

## Main Results

* `gpvIBE_preSlot_unif_eq_publicKeyGame`: exact distribution equality between the uniform-slot
  game `gpvIBEGamePreSlot` and `Encryption.publicKeyGame` for `gpvIBEToDualRegevAdversary`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New Cryptographic
  Constructions*, STOC 2008, Section 7.2][GentryPeikertVaikuntanathan2008].
-/

public section

namespace PaperLib.InformationTheory.Cryptography.LatticeTrapdoor

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev
open Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Matrix

/-! ### Explicit Trapdoor-Free Dual-Regev Reduction Adversary -/

/-- Simulator cache mapping each queried identity to `(H(id), Option (sk_id))`, with `none` for
the guessed target slot. -/
abbrev GPVIBESimCache (n m w : ℕ) (ID : Type) :=
  List (ID × ((Fin n → ZMod (2 ^ w)) × Option (Fin m → ℤ)))

/-- Stage-1 trapdoor-free `ProbComp` simulator handler embedding `uStar` at slot `iStar`. -/
@[expose] noncomputable def gpvIBESimHandler1ProbComp {n m w q_1 : ℕ} {ID : Type} [DecidableEq ID]
    (preProg : ProbComp (Fin m → ℤ)) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (uStar : Fin n → ZMod (2 ^ w)) (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBESimCache n m w ID × Bool) ProbComp (GPVIBEOracleSpec n m w ID q)
  | .inr id => fun (cache, aborted) =>
    match cache.lookup id with
    | some (u, _) => pure (u, (cache, aborted))
    | none =>
      if cache.length = iStar.val then
        pure (uStar, ((id, (uStar, none)) :: cache, aborted))
      else do
        let e ← preProg
        return (gpvSyndromeOf A e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))
  | .inl id => fun (cache, aborted) =>
    match cache.lookup id with
    | some (_, some e) => pure (e, (cache, aborted))
    | some (_, none) => pure (0, (cache, true))
    | none =>
      if cache.length = iStar.val then
        pure (0, ((id, (uStar, none)) :: cache, true))
      else do
        let e ← preProg
        return (e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))

/-- Stage-2 trapdoor-free `ProbComp` simulator handler aborting on `Extract(idStar)`. -/
@[expose] noncomputable def gpvIBESimHandler2ProbComp {n m w : ℕ} {ID : Type} [DecidableEq ID]
    (preProg : ProbComp (Fin m → ℤ)) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID) :
    (q : ID ⊕ ID) → StateT (GPVIBESimCache n m w ID × Bool) ProbComp (GPVIBEOracleSpec n m w ID q)
  | .inr id => fun (cache, aborted) =>
    match cache.lookup id with
    | some (u, _) => pure (u, (cache, aborted))
    | none => do
      let e ← preProg
      return (gpvSyndromeOf A e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))
  | .inl id => fun (cache, aborted) =>
    if id = idStar then
      pure (0, (cache, true))
    else
      match cache.lookup id with
      | some (_, some e) => pure (e, (cache, aborted))
      | some (_, none) => pure (0, (cache, true))
      | none => do
        let e ← preProg
        return (e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))

/-- Saved state passed between `choose` and `guess` of `gpvIBEToDualRegevAdversary`. -/
@[ext]
structure GPVIBESimSavedState (n m w : ℕ) (ID : Type) where
  /-- Public matrix `A` from the Dual-Regev public key. -/
  matrix : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))
  /-- Challenge identity chosen by the IBE adversary. -/
  idStar : ID
  /-- Simulator ROM/key cache after phase 1 (with `idStar ↦ (uStar, none)`). -/
  cache : GPVIBESimCache n m w ID
  /-- Whether simulation already aborted (wrong slot guess or target extraction). -/
  aborted : Bool
  /-- The IBE adversary's saved bit-word state. -/
  advState : List Bool

/-- Injective bit-string encoding of a digest in `(ZMod (2 ^ w))^n`. -/
@[expose] def gpvEncDigest {n w : ℕ} : (Fin n → ZMod (2 ^ w)) ↪ List Bool where
  toFun u := encList encNat (List.ofFn fun j => (u j).val)
  inj' u₁ u₂ h := by
    have hfn := List.ofFn_injective ((encList encNat).injective h)
    funext j
    exact ZMod.val_injective (2 ^ w) (congrFun hfn j)

/-- Injective bit-string encoding of an optional secret key `Option (Fin m → ℤ)`. -/
@[expose] def gpvEncOptVec {m : ℕ} : Option (Fin m → ℤ) ↪ List Bool where
  toFun
    | none => encPair encBool encBits (false, [])
    | some e => encPair encBool encBits (true, SIS.encodeVec e)
  inj' a b h := by
    cases a <;> cases b
    · rfl
    · have hp := (encPair encBool encBits).injective h; simp at hp
    · have hp := (encPair encBool encBits).injective h; simp at hp
    · have hp := (encPair encBool encBits).injective h
      exact congrArg some (SIS.encodeVec_injective (Prod.mk.inj hp).2)

/-- Injective bit-string encoding of `GPVIBESimSavedState`. -/
@[expose] def gpvEncSimState {n m w : ℕ} {ID : Type} (encID : ID ↪ List Bool) :
    GPVIBESimSavedState n m w ID ↪ List Bool where
  toFun s :=
    encPair encBits
      (encPair encID
        (encPair (encList (encPair encID (encPair gpvEncDigest gpvEncOptVec)))
          (encPair encBool encBits)))
      (SIS.encodeMatrix s.matrix, (s.idStar, (s.cache, (s.aborted, s.advState))))
  inj' s₁ s₂ h := by
    have hp := (encPair encBits
      (encPair encID
        (encPair (encList (encPair encID (encPair gpvEncDigest gpvEncOptVec)))
          (encPair encBool encBits)))).injective h
    obtain ⟨hA, h2⟩ := Prod.mk.inj hp
    obtain ⟨hid, h3⟩ := Prod.mk.inj h2
    obtain ⟨hcache, h4⟩ := Prod.mk.inj h3
    obtain ⟨hab, hst⟩ := Prod.mk.inj h4
    exact GPVIBESimSavedState.ext (SIS.encodeMatrix_injective hA) hid hcache hab hst

/-- Left-inverse decoder for `gpvEncSimState`. -/
@[expose] noncomputable def gpvDecSimState {n m w : ℕ} {ID : Type} (encID : ID ↪ List Bool)
    (word : List Bool) : Option (GPVIBESimSavedState n m w ID) :=
  open scoped Classical in
  if h : ∃ s : GPVIBESimSavedState n m w ID, gpvEncSimState encID s = word then
    some (Classical.choose h)
  else none

private theorem gpvDecSimState_enc {n m w : ℕ} {ID : Type} (encID : ID ↪ List Bool)
    (s : GPVIBESimSavedState n m w ID) :
    gpvDecSimState encID (gpvEncSimState encID s) = some s := by
  unfold gpvDecSimState
  have hex : ∃ s', gpvEncSimState encID s' = gpvEncSimState encID s := ⟨s, rfl⟩
  rw [dite_eq_left hex]
  exact congrArg some ((gpvEncSimState encID).injective (Classical.choose_spec hex))

/-- Explicit `Cslib.Crypto.Encryption.Adversary` reducing adaptive ROM IND-ID-CPA of `gpvIBE` to
Dual-Regev IND-CPA (`DualRegev.advantage_game_le`). -/
@[expose] noncomputable def gpvIBEToDualRegevAdversary {n m w q_1 : ℕ} {ID : Type} [DecidableEq ID]
    (encID : ID ↪ List Bool) (preProg : ProbComp (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) : Encryption.Adversary where
  choose _ pkWord := do
    let (A, uStar) := DualRegev.decodePublicKey n m w pkWord
    let iStar ← ProbComp.unifFin q_1
    let (((idStar, m₀, m₁), advSt), (cache₁, aborted₁)) ←
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (gpvIBESimHandler1ProbComp preProg A uStar iStar))
        (adv.choose A)).run ([], false)
    let goodSlot := decide (gpvTargetSlot q_1 (cache₁.map Prod.fst) idStar = iStar)
    let cache₁' :=
      match cache₁.lookup idStar with
      | some _ => cache₁
      | none => (idStar, (uStar, none)) :: cache₁
    let saved : GPVIBESimSavedState n m w ID :=
      { matrix := A, idStar := idStar, cache := cache₁',
        aborted := aborted₁ || !goodSlot, advState := advSt }
    return ((m₀, m₁), gpvEncSimState encID saved)
  guess _ stateWord ctWord :=
    match gpvDecSimState encID stateWord with
    | none => pure false
    | some saved =>
      if saved.aborted then pure false
      else do
        let ct := DualRegev.decodeCiphertext m w ctWord
        let (b, (_, aborted₂)) ←
          (OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
              (gpvIBESimHandler2ProbComp preProg saved.matrix saved.idStar))
            (adv.guess saved.advState ct)).run (saved.cache, false)
        return (if aborted₂ then false else b)

/-! ### Eager Non-Target Simulation (`GamePreSlot Unif = DualRegev PublicKeyGame`) -/

section EagerSim

variable {n m w η q_1 q_2 : ℕ} {ID : Type} [DecidableEq ID]

private noncomputable def gpvExpandSimCache (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool) :
    List (ID × (Fin n → ZMod (2 ^ w))) → PMF (GPVIBESimCache n m w ID)
  | [] => PMF.pure []
  | (id, u) :: tl =>
    if isTarget id tl.length then
      (gpvExpandSimCache D A kCache isTarget tl).map fun c' => (id, (u, none)) :: c'
    else
      match kCache.lookup id with
      | some e => (gpvExpandSimCache D A kCache isTarget tl).map fun c' => (id, (u, some e)) :: c'
      | none => (gpvCondPre D A u).bind fun e =>
          (gpvExpandSimCache D A kCache isTarget tl).map fun c' => (id, (u, some e)) :: c'

private theorem gpvExpandSimCache_props (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    (hCache : List (ID × (Fin n → ZMod (2 ^ w))))
    {c' : GPVIBESimCache n m w ID}
    (hc' : c' ∈ (gpvExpandSimCache D A kCache isTarget hCache).support) :
    c'.map Prod.fst = hCache.map Prod.fst ∧
    c'.length = hCache.length ∧
    ∀ id, (c'.lookup id).map Prod.fst = hCache.lookup id := by
  induction hCache generalizing c' with
  | nil =>
    have hnil : c' = [] := by simpa [gpvExpandSimCache] using hc'
    subst hnil; simp
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    have hcons : ∃ opt tl', tl' ∈ (gpvExpandSimCache D A kCache isTarget tl).support ∧
        c' = (k, (u, opt)) :: tl' := by
      dsimp only [gpvExpandSimCache] at hc'; split_ifs at hc'
      · obtain ⟨tl', htl', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc'
        exact ⟨none, tl', htl', rfl⟩
      · cases hkl : kCache.lookup k <;> rw [hkl] at hc'
        · obtain ⟨e, -, hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp hc'
          obtain ⟨tl', htl', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
          exact ⟨some e, tl', htl', rfl⟩
        · obtain ⟨tl', htl', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc'
          exact ⟨some _, tl', htl', rfl⟩
    obtain ⟨opt, tl', htl', rfl⟩ := hcons
    obtain ⟨hmap, hlen, hlook⟩ := ih htl'
    refine ⟨by simp [hmap], by simp [hlen], fun id => ?_⟩
    simp only [List.lookup_cons]; cases (id == k) <;> [exact hlook id; rfl]

private theorem gpvExpandSimCache_cons_kCache_not_mem (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))} {id : ID} (hnot : id ∉ hCache.map Prod.fst)
    (e : Fin m → ℤ) :
    gpvExpandSimCache D A ((id, e) :: kCache) isTarget hCache =
      gpvExpandSimCache D A kCache isTarget hCache := by
  induction hCache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [gpvExpandSimCache, List.lookup_cons, beq_false_of_ne (Ne.symm hnot.1), ih hnot.2]

private theorem gpvExpandSimCache_extract_pullout (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hCache.map Prod.fst).Nodup) {id : ID} {u : Fin n → ZMod (2 ^ w)}
    (hlook : hCache.lookup id = some u) (hkl : kCache.lookup id = none)
    (hnotT : ∀ pref suff, hCache = pref ++ (id, u) :: suff → isTarget id suff.length = false) :
    (gpvCondPre D A u).bind (fun e =>
        (gpvExpandSimCache D A ((id, e) :: kCache) isTarget hCache).map (e, ·)) =
      (gpvExpandSimCache D A kCache isTarget hCache).map fun c' =>
        (match c'.lookup id with | some (_, some e) => e | _ => 0, c') := by
  induction hCache with
  | nil => cases hlook
  | cons hd tl ih =>
    rcases hd with ⟨k, u₀⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup_cons] at hlook
    cases hbeq : (id == k)
    · rw [hbeq] at hlook
      have hne : id ≠ k := by simpa using hbeq
      have hih := ih hnd.2 hlook (fun pref suff heq => hnotT ((k, u₀) :: pref) suff (by simp [heq]))
      have hstep (f : GPVIBESimCache n m w ID → GPVIBESimCache n m w ID)
          (hf : ∀ c', (f c').lookup id = c'.lookup id) :
          (gpvCondPre D A u).bind (fun e =>
            ((gpvExpandSimCache D A ((id, e) :: kCache) isTarget tl).map f).map (e, ·)) =
          ((gpvExpandSimCache D A kCache isTarget tl).map f).map fun c' =>
            (match c'.lookup id with | some (_, some e) => e | _ => 0, c') := by
        have h1 : (gpvCondPre D A u).bind (fun e =>
            ((gpvExpandSimCache D A ((id, e) :: kCache) isTarget tl).map f).map (e, ·)) =
            ((gpvCondPre D A u).bind fun e =>
              (gpvExpandSimCache D A ((id, e) :: kCache) isTarget tl).map (e, ·)).map
              (Prod.map _root_.id f) := by simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
        rw [h1, hih, PMF.map_comp, PMF.map_comp]; congr 1; funext c'; simp [hf c']
      simp only [gpvExpandSimCache, List.lookup_cons, beq_false_of_ne (Ne.symm hne)]
      split_ifs with ht
      · exact hstep _ (fun c' => by simp [List.lookup_cons, hbeq])
      · cases kCache.lookup k with
        | some e₀ => exact hstep _ (fun c' => by simp [List.lookup_cons, hbeq])
        | none =>
          have hcomm : (gpvCondPre D A u).bind (fun e =>
              ((gpvCondPre D A u₀).bind fun e₀ =>
                (gpvExpandSimCache D A ((id, e) :: kCache) isTarget tl).map
                  fun c' => (k, (u₀, some e₀)) :: c').map (e, ·)) =
              (gpvCondPre D A u₀).bind fun e₀ => (gpvCondPre D A u).bind fun e =>
                ((gpvExpandSimCache D A ((id, e) :: kCache) isTarget tl).map
                  fun c' => (k, (u₀, some e₀)) :: c').map (e, ·) := by
            simp only [PMF.map_bind]; rw [PMF.bind_comm]
          rw [hcomm, PMF.map_bind]
          refine PMF.bind_congr_on_support _ _ _ fun e₀ _ =>
            hstep _ (fun c' => by simp [List.lookup_cons, hbeq])
    · rw [hbeq] at hlook
      have rfl_k : id = k := eq_of_beq hbeq
      have rfl_u : u₀ = u := Option.some.inj hlook
      subst rfl_k; subst rfl_u
      simp only [gpvExpandSimCache, hnotT [] tl rfl, Bool.false_eq_true, ↓reduceIte, hkl,
        List.lookup_cons, beq_self_eq_true, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun e _ => ?_
      rw [gpvExpandSimCache_cons_kCache_not_mem D A kCache isTarget hnd.1 e]

private theorem gpvExpandSimCache_lookup_spec (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))} {id : ID} {u : Fin n → ZMod (2 ^ w)}
    (hlook : hCache.lookup id = some u) {c' : GPVIBESimCache n m w ID}
    (hc' : c' ∈ (gpvExpandSimCache D A kCache isTarget hCache).support) :
    ∃ pref suff, hCache = pref ++ (id, u) :: suff ∧
      (isTarget id suff.length = true → c'.lookup id = some (u, none)) ∧
      (isTarget id suff.length = false →
        (∀ e, kCache.lookup id = some e → c'.lookup id = some (u, some e)) ∧
        (∃ e, c'.lookup id = some (u, some e))) := by
  induction hCache generalizing c' with
  | nil => cases hlook
  | cons hd tl ih =>
    rcases hd with ⟨k, u₀⟩
    simp only [List.lookup_cons] at hlook
    cases hbeq : (id == k)
    · rw [hbeq] at hlook
      have hstep : ∃ opt tl', tl' ∈ (gpvExpandSimCache D A kCache isTarget tl).support ∧
          c' = (k, (u₀, opt)) :: tl' := by
        dsimp only [gpvExpandSimCache] at hc'; split_ifs at hc'
        · obtain ⟨tl', htl', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc'
          exact ⟨none, tl', htl', rfl⟩
        · cases hkl : kCache.lookup k <;> rw [hkl] at hc'
          · obtain ⟨e, -, hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp hc'
            obtain ⟨tl', htl', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
            exact ⟨some e, tl', htl', rfl⟩
          · obtain ⟨tl', htl', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc'
            exact ⟨some _, tl', htl', rfl⟩
      obtain ⟨opt, tl', htl', rfl⟩ := hstep
      obtain ⟨pref, suff, htl_eq, ht, hf⟩ := ih hlook htl'
      exact ⟨(k, u₀) :: pref, suff, by simp [htl_eq],
        fun h => by simp [List.lookup_cons, hbeq, ht h],
        fun h => ⟨fun e he => by simp [List.lookup_cons, hbeq, (hf h).1 e he],
          by obtain ⟨e, he⟩ := (hf h).2; exact ⟨e, by simp [List.lookup_cons, hbeq, he]⟩⟩⟩
    · rw [hbeq] at hlook
      have rfl_k : id = k := eq_of_beq hbeq
      have rfl_u : u₀ = u := Option.some.inj hlook
      subst rfl_k; subst rfl_u
      refine ⟨[], tl, rfl, fun ht => ?_, fun hf => ?_⟩
      · simp only [gpvExpandSimCache, ht, ↓reduceIte] at hc'
        obtain ⟨tl', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc'; simp
      · simp only [gpvExpandSimCache, hf, Bool.false_eq_true, ↓reduceIte] at hc'
        cases hkl : kCache.lookup id with
        | some e₀ =>
          rw [hkl] at hc'; obtain ⟨tl', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc'
          exact ⟨fun e he => by rw [Option.some.inj he]; simp, ⟨e₀, by simp⟩⟩
        | none =>
          rw [hkl] at hc'
          obtain ⟨e₀, -, hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp hc'
          obtain ⟨tl', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
          exact ⟨fun _ he => (by cases he), ⟨e₀, by simp⟩⟩

private theorem gpvExpandSimCache_congr (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (kCache : List (ID × (Fin m → ℤ)))
    {t₁ t₂ : ID → ℕ → Bool} {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    (heq : ∀ pref id u suff, hCache = pref ++ (id, u) :: suff →
      t₁ id suff.length = t₂ id suff.length) :
    gpvExpandSimCache D A kCache t₁ hCache = gpvExpandSimCache D A kCache t₂ hCache := by
  induction hCache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    have hhd := heq [] k u tl rfl
    have htl := ih fun pref id u' suff h => heq ((k, u) :: pref) id u' suff (by simp [h])
    simp only [gpvExpandSimCache, hhd, htl]

private noncomputable def gpvIBESimHandler1PMF (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uStar : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBESimCache n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inr id => fun (cache, aborted) =>
    match cache.lookup id with
    | some (u, _) => PMF.pure (u, (cache, aborted))
    | none =>
      if cache.length = iStar.val then PMF.pure (uStar, ((id, (uStar, none)) :: cache, aborted))
      else D.map fun e => (gpvSyndromeOf A e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))
  | .inl id => fun (cache, aborted) =>
    match cache.lookup id with
    | some (_, some e) => PMF.pure (e, (cache, aborted))
    | some (_, none) => PMF.pure (0, (cache, true))
    | none =>
      if cache.length = iStar.val then PMF.pure (0, ((id, (uStar, none)) :: cache, true))
      else D.map fun e => (e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))

private noncomputable def gpvIBESimHandler2PMF (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID) :
    (q : ID ⊕ ID) → StateT (GPVIBESimCache n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inr id => fun (cache, aborted) =>
    match cache.lookup id with
    | some (u, _) => PMF.pure (u, (cache, aborted))
    | none => D.map fun e =>
      (gpvSyndromeOf A e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))
  | .inl id => fun (cache, aborted) =>
    if id = idStar then PMF.pure (0, (cache, true))
    else match cache.lookup id with
      | some (_, some e) => PMF.pure (e, (cache, aborted))
      | some (_, none) => PMF.pure (0, (cache, true))
      | none => D.map fun e => (e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))

private theorem gpvIsTargetKey_eq_suff {hC : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hC.map Prod.fst).Nodup) (iStar : Fin (q_1 + 1)) {id u pref suff}
    (heq : hC = pref ++ (id, u) :: suff) :
    gpvIsTargetKey hC iStar id = decide (suff.length = iStar.val) := by
  unfold gpvIsTargetKey
  have hrev : hC.reverse = suff.reverse ++ (id, u) :: pref.reverse := by
    simp [heq, List.reverse_append]
  have hlen_c : hC.length = pref.length + 1 + suff.length := by simp [heq]; omega
  by_cases hlt : iStar.val < hC.length
  · rw [dite_eq_left hlt]
    by_cases hsf : suff.length = iStar.val
    · have hget : (hC.reverse[iStar.val]'(by simpa using hlt)).1 = id := by simp [hrev, ← hsf]
      simp only [decide_eq_true hget, decide_eq_true hsf]
    · have hne : (hC.reverse[iStar.val]'(by simpa using hlt)).1 ≠ id := by
        intro hid_eq
        have hrev_nd : (hC.map Prod.fst).reverse.Nodup := List.nodup_reverse.mpr hnd
        have h1 : (hC.reverse.map Prod.fst)[iStar.val]'(by simp [hlt]) = id := by
          rw [List.getElem_map]; exact hid_eq
        have hidx1 : (hC.map Prod.fst).reverse[iStar.val]'(by simp [hlt]) = id := by
          simpa only [List.map_reverse] using h1
        have h2 : (hC.reverse.map Prod.fst)[suff.length]'(by simp [hlen_c]) = id := by
          simp [hrev]
        have hidx2 : (hC.map Prod.fst).reverse[suff.length]'(by simp [hlen_c]) = id := by
          simpa only [List.map_reverse] using h2
        exact hsf ((List.Nodup.getElem_inj_iff hrev_nd).mp (hidx1.trans hidx2.symm)).symm
      simp only [decide_eq_false hne, decide_eq_false hsf]
  · rw [dite_eq_right hlt]; simp [show suff.length ≠ iStar.val by omega]

private def GPVSimInv1 (st : GPVIBEState n m w ID × Bool) : Prop :=
  (st.1.1.map Prod.fst).Nodup ∧
  ∀ id, (st.1.2.lookup id).isSome = true → (st.1.1.lookup id).isSome = true

private theorem gpvGame4b_inv_preserve_inr (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (id : ID) {hC kC ab a h' k' ab'}
    (hst : GPVSimInv1 ((hC, kC), ab))
    (hm : (a, ((h', k'), ab')) ∈ (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A)
      uSlot iStar (.inr id) ((hC, kC), ab)).support) :
    GPVSimInv1 ((h', k'), ab') ∧ h'.length ≤ hC.length + 1 := by
  obtain ⟨hnd, hsub⟩ := hst
  dsimp only [gpvGame4bHandler1] at hm
  cases hlk : hC.lookup id <;> rw [hlk] at hm <;> dsimp only at hm
  · split_ifs at hm
    · obtain ⟨-, ⟨rfl, rfl⟩, -⟩ :
          a = uSlot ∧ (h' = (id, uSlot) :: hC ∧ k' = kC) ∧ ab' = ab := by
        simpa [PMF.mem_support_pure_iff] using hm
      exact ⟨⟨List.nodup_cons.mpr ⟨(gpvLookup_eq_none_iff_not_mem id).mp hlk, hnd⟩,
        fun x hx => by rw [List.lookup_cons]; cases (x == id) <;> [exact hsub x hx; rfl]⟩, le_rfl⟩
    · obtain ⟨u, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      obtain ⟨-, ⟨rfl, rfl⟩, -⟩ :
          a = u ∧ (h' = (id, u) :: hC ∧ k' = kC) ∧ ab' = ab := by simpa using hp.symm
      exact ⟨⟨List.nodup_cons.mpr ⟨(gpvLookup_eq_none_iff_not_mem id).mp hlk, hnd⟩,
        fun x hx => by rw [List.lookup_cons]; cases (x == id) <;> [exact hsub x hx; rfl]⟩, le_rfl⟩
  · obtain ⟨-, ⟨rfl, rfl⟩, -⟩ : a = _ ∧ (h' = hC ∧ k' = kC) ∧ ab' = ab := by
      simpa [PMF.mem_support_pure_iff] using hm
    exact ⟨⟨hnd, hsub⟩, Nat.le_succ _⟩

private theorem gpvGame4b_inv_preserve_inl (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (id : ID) {hC kC ab a h' k' ab'}
    (hst : GPVSimInv1 ((hC, kC), ab))
    (hm : (a, ((h', k'), ab')) ∈ (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A)
      uSlot iStar (.inl id) ((hC, kC), ab)).support) :
    GPVSimInv1 ((h', k'), ab') ∧ h'.length ≤ hC.length + 1 := by
  obtain ⟨hnd, hsub⟩ := hst
  dsimp only [gpvGame4bHandler1] at hm
  cases hlk : hC.lookup id <;> rw [hlk] at hm <;> dsimp only at hm
  · have hk_none : kC.lookup id = none := by
      cases hkl : kC.lookup id with
      | none => rfl | some e => exact absurd (hsub id (by simp [hkl])) (by simp [hlk])
    split_ifs at hm
    · obtain ⟨-, ⟨rfl, rfl⟩, -⟩ :
          a = 0 ∧ (h' = (id, uSlot) :: hC ∧ k' = kC) ∧ ab' = true := by
        simpa [PMF.mem_support_pure_iff] using hm
      exact ⟨⟨List.nodup_cons.mpr ⟨(gpvLookup_eq_none_iff_not_mem id).mp hlk, hnd⟩,
        fun x hx => by rw [List.lookup_cons]; cases (x == id) <;> [exact hsub x hx; rfl]⟩, le_rfl⟩
    · obtain ⟨u, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm; rw [hk_none] at hk
      obtain ⟨e, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
      obtain ⟨-, ⟨rfl, rfl⟩, -⟩ :
          a = e ∧ (h' = (id, u) :: hC ∧ k' = (id, e) :: kC) ∧ ab' = ab := by simpa using hp.symm
      refine ⟨⟨List.nodup_cons.mpr ⟨(gpvLookup_eq_none_iff_not_mem id).mp hlk, hnd⟩,
        fun x hx => ?_⟩, le_rfl⟩
      rw [List.lookup_cons] at hx ⊢
      cases hbeq : (x == id) <;> simp only [hbeq] at hx ⊢ <;> [exact hsub x hx; rfl]
  · split_ifs at hm
    · obtain ⟨-, ⟨rfl, rfl⟩, -⟩ : a = 0 ∧ (h' = hC ∧ k' = kC) ∧ ab' = true := by
        simpa [PMF.mem_support_pure_iff] using hm
      exact ⟨⟨hnd, hsub⟩, Nat.le_succ _⟩
    · cases hkl : kC.lookup id <;> rw [hkl] at hm <;> dsimp only at hm
      · obtain ⟨e, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
        obtain ⟨-, ⟨rfl, rfl⟩, -⟩ : a = e ∧ (h' = hC ∧ k' = (id, e) :: kC) ∧ ab' = ab := by
          simpa using hp.symm
        refine ⟨⟨hnd, fun x hx => ?_⟩, Nat.le_succ _⟩
        by_cases hxeq : x = id
        · subst hxeq; simp [hlk]
        · rw [List.lookup_cons, beq_false_of_ne hxeq] at hx; exact hsub x hx
      · obtain ⟨-, ⟨rfl, rfl⟩, -⟩ : a = _ ∧ (h' = hC ∧ k' = kC) ∧ ab' = ab := by
          simpa [PMF.mem_support_pure_iff] using hm
        exact ⟨⟨hnd, hsub⟩, Nat.le_succ _⟩

private theorem gpvGame4b_inv_preserve (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (q : ID ⊕ ID) (st : GPVIBEState n m w ID × Bool) (hst : GPVSimInv1 st)
    (a : GPVIBEOracleSpec n m w ID q) (st' : GPVIBEState n m w ID × Bool)
    (hm : (a, st') ∈ (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A)
      uSlot iStar q st).support) :
    GPVSimInv1 st' ∧ st'.1.1.length ≤ st.1.1.length + 1 := by
  rcases st with ⟨⟨hC, kC⟩, ab⟩; rcases st' with ⟨⟨h', k'⟩, ab'⟩
  cases q with
  | inr id => exact gpvGame4b_inv_preserve_inr D A uSlot iStar id hst hm
  | inl id => exact gpvGame4b_inv_preserve_inl D A uSlot iStar id hst hm

private theorem gpvGame4b_step_sim1_inr (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w))))
    (kC : List (ID × (Fin m → ℤ))) (ab : Bool) (hst : GPVSimInv1 ((hC, kC), ab)) :
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar (.inr id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun _ l => decide (l = iStar.val)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab)).bind
        (gpvIBESimHandler1PMF D A uSlot iStar (.inr id)) := by
  let t1 : ID → ℕ → Bool := fun _ l => decide (l = iStar.val)
  cases hlk : hC.lookup id with
  | some u =>
    simp only [gpvGame4bHandler1, hlk, PMF.pure_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
    rw [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    have hlc := (gpvExpandSimCache_props D A kC t1 hC hc').2.2 id; rw [hlk] at hlc
    cases hc_lk : c'.lookup id with
    | none => simp [hc_lk] at hlc
    | some w' =>
      simp only [hc_lk, Option.map_some, Option.some.injEq] at hlc
      simp [gpvIBESimHandler1PMF, hc_lk, hlc]
  | none =>
    have hk_none : kC.lookup id = none := by
      cases hkl : kC.lookup id with
      | none => rfl | some e => exact absurd (hst.2 id (by simp [hkl])) (by simp [hlk])
    simp only [gpvGame4bHandler1, hlk, PMF.bind_map, Function.comp_def]
    by_cases hlen : hC.length = iStar.val
    · simp only [hlen, ↓reduceIte, PMF.pure_bind, gpvExpandSimCache, decide_true,
        PMF.map_comp, Function.comp_def]
      rw [PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
      obtain ⟨_, hlen_c, hlc⟩ := gpvExpandSimCache_props D A kC t1 hC hc'
      have hcn : c'.lookup id = none := Option.map_eq_none_iff.mp (by rw [hlc id, hlk])
      simp [gpvIBESimHandler1PMF, hcn, hlen_c, hlen]
    · rw [ite_eq_right hlen]
      simp only [PMF.bind_map, gpvExpandSimCache, decide_eq_false hlen, Bool.false_eq_true,
        ↓reduceIte, hk_none, PMF.map_bind, PMF.map_comp, Function.comp_def]
      have h1 (u) : (gpvCondPre D A u).bind (fun e =>
          (gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map
            fun c' => (u, ((id, (u, some e)) :: c', ab))) =
          (gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).bind fun c' =>
            (gpvCondPre D A u).map fun e => (u, ((id, (u, some e)) :: c', ab)) := by
        simp only [PMF.map, Function.comp_def]; rw [PMF.bind_comm]
      simp_rw [h1]; rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
      obtain ⟨_, hlen_c, hlc⟩ := gpvExpandSimCache_props D A kC t1 hC hc'
      have hcn : c'.lookup id = none := Option.map_eq_none_iff.mp (by rw [hlc id, hlk])
      simp only [gpvIBESimHandler1PMF, hcn, hlen_c, hlen, ↓reduceIte]
      have hj := congrArg (fun p : PMF ((Fin n → ZMod (2 ^ w)) × (Fin m → ℤ)) =>
        p.map fun pe => (pe.1, ((id, (pe.1, some pe.2)) :: c', ab))) (gpvBind_condPre_eq_joint D A)
      simpa [gpvJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def] using hj

private theorem gpvGame4b_step_sim1_inl_some (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w))))
    (kC : List (ID × (Fin m → ℤ))) (ab : Bool) (hst : GPVSimInv1 ((hC, kC), ab)) {u}
    (hlk : hC.lookup id = some u) :
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar (.inl id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun _ l => decide (l = iStar.val)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab)).bind
        (gpvIBESimHandler1PMF D A uSlot iStar (.inl id)) := by
  let t1 : ID → ℕ → Bool := fun _ l => decide (l = iStar.val)
  simp only [gpvGame4bHandler1, hlk, PMF.bind_map, Function.comp_def]
  by_cases htar : gpvIsTargetKey hC iStar id = true
  · simp only [htar, ↓reduceIte, PMF.pure_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    obtain ⟨pref, suff, hEq, ht_c, _⟩ := gpvExpandSimCache_lookup_spec D A kC t1 hlk hc'
    have hsf : t1 id suff.length = true := by
      dsimp only [t1]; rw [← gpvIsTargetKey_eq_suff hst.1 iStar hEq]; exact htar
    simp [gpvIBESimHandler1PMF, ht_c hsf]
  · cases hkl : kC.lookup id with
    | some e =>
      simp only [htar, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.map_comp,
        Function.comp_def]
      rw [PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
      obtain ⟨pref, suff, hEq, _, hf_c⟩ := gpvExpandSimCache_lookup_spec D A kC t1 hlk hc'
      have hsf : t1 id suff.length = false := by
        dsimp only [t1]; rw [← gpvIsTargetKey_eq_suff hst.1 iStar hEq]
        exact Bool.eq_false_iff.mpr htar
      simp [gpvIBESimHandler1PMF, (hf_c hsf).1 e hkl]
    | none =>
      simp only [htar, Bool.false_eq_true, ↓reduceIte, PMF.bind_map, PMF.map_comp,
        Function.comp_def]
      have hnotT : ∀ pref suff, hC = pref ++ (id, u) :: suff → t1 id suff.length = false :=
        fun pref suff hEq => by
          dsimp only [t1]; rw [← gpvIsTargetKey_eq_suff hst.1 iStar hEq]
          exact Bool.eq_false_iff.mpr htar
      have hpull := congrArg (fun p : PMF ((Fin m → ℤ) × GPVIBESimCache n m w ID) =>
        p.map fun (e, c') => (e, (c', ab)))
        (gpvExpandSimCache_extract_pullout D A kC t1 hst.1 hlk hkl hnotT)
      have hL1 : (gpvCondPre D A u).bind (fun e =>
          (gpvExpandSimCache D A ((id, e) :: kC) (fun _ l => decide (l = iStar.val)) hC).map
            fun c' => (e, (c', ab))) =
        (gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map fun c' =>
          (match c'.lookup id with | some (_, some e) => e | _ => 0, (c', ab)) := by
        simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using hpull
      rw [hL1, PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
      obtain ⟨pref, suff, hEq, _, hf_c⟩ := gpvExpandSimCache_lookup_spec D A kC t1 hlk hc'
      have hsf : t1 id suff.length = false := hnotT pref suff hEq
      obtain ⟨e, he_lk⟩ := (hf_c hsf).2
      simp [gpvIBESimHandler1PMF, he_lk]

private theorem gpvGame4b_step_sim1_inl_none (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w))))
    (kC : List (ID × (Fin m → ℤ))) (ab : Bool) (hst : GPVSimInv1 ((hC, kC), ab))
    (hlk : hC.lookup id = none) :
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar (.inl id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun _ l => decide (l = iStar.val)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab)).bind
        (gpvIBESimHandler1PMF D A uSlot iStar (.inl id)) := by
  let t1 : ID → ℕ → Bool := fun _ l => decide (l = iStar.val)
  have hnot_h : id ∉ hC.map Prod.fst := (gpvLookup_eq_none_iff_not_mem id).mp hlk
  have hk_none : kC.lookup id = none := by
    cases hkl : kC.lookup id with
    | none => rfl | some e => exact absurd (hst.2 id (by simp [hkl])) (by simp [hlk])
  simp only [gpvGame4bHandler1, hlk, PMF.bind_map, Function.comp_def]
  by_cases hlen : hC.length = iStar.val
  · simp only [hlen, ↓reduceIte, PMF.pure_bind, gpvExpandSimCache, decide_true,
      PMF.map_comp, Function.comp_def]
    rw [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    obtain ⟨_, hlen_c, hlc⟩ := gpvExpandSimCache_props D A kC t1 hC hc'
    have hcn : c'.lookup id = none := Option.map_eq_none_iff.mp (by rw [hlc id, hlk])
    simp [gpvIBESimHandler1PMF, hcn, hlen_c, hlen]
  · rw [ite_eq_right hlen]
    simp only [hk_none, PMF.bind_bind, PMF.bind_map, gpvExpandSimCache,
      decide_eq_false hlen, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, beq_self_eq_true,
      PMF.map_comp, Function.comp_def]
    have hstep_u (u) : (gpvCondPre D A u).bind (fun e =>
        (gpvExpandSimCache D A ((id, e) :: kC) (fun _ l => decide (l = iStar.val)) hC).map
          fun c' => (e, ((id, (u, some e)) :: c', ab))) =
        (gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).bind fun c' =>
          (gpvCondPre D A u).map fun e => (e, ((id, (u, some e)) :: c', ab)) := by
      simp_rw [gpvExpandSimCache_cons_kCache_not_mem D A kC _ hnot_h]
      simp only [PMF.map, Function.comp_def]; rw [PMF.bind_comm]
    simp_rw [hstep_u]; rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    obtain ⟨_, hlen_c, hlc⟩ := gpvExpandSimCache_props D A kC t1 hC hc'
    have hcn : c'.lookup id = none := Option.map_eq_none_iff.mp (by rw [hlc id, hlk])
    simp only [gpvIBESimHandler1PMF, hcn, hlen_c, hlen, ↓reduceIte]
    have hj := congrArg (fun p : PMF ((Fin n → ZMod (2 ^ w)) × (Fin m → ℤ)) =>
      p.map fun pe => (pe.2, ((id, (pe.1, some pe.2)) :: c', ab))) (gpvBind_condPre_eq_joint D A)
    simpa [gpvJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def] using hj

private theorem gpvGame4b_step_sim1_inl (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w))))
    (kC : List (ID × (Fin m → ℤ))) (ab : Bool) (hst : GPVSimInv1 ((hC, kC), ab)) :
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar (.inl id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun _ l => decide (l = iStar.val)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab)).bind
        (gpvIBESimHandler1PMF D A uSlot iStar (.inl id)) := by
  cases hlk : hC.lookup id with
  | some u => exact gpvGame4b_step_sim1_inl_some D A uSlot iStar id hC kC ab hst hlk
  | none => exact gpvGame4b_step_sim1_inl_none D A uSlot iStar id hC kC ab hst hlk

private theorem gpvGame4b_simulates_sim1 (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1))
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) ((ID × Bool × Bool) × List Bool)) :
    (ProbOracleComp.runWith
        (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar) prog
        (([], []), false)).bind
      (fun (a, ((hC, kC), ab)) =>
        ((gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab)).map
          (a, ·)) =
    ProbOracleComp.runWith (gpvIBESimHandler1PMF D A uSlot iStar) prog ([], false) := by
  have hsim := ProbOracleComp.runWith_simulation_of_invariant
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar)
    (gpvIBESimHandler1PMF D A uSlot iStar)
    (fun ((hC, kC), ab) =>
      (gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab))
    GPVSimInv1
    (fun q st hst a st' hm => (gpvGame4b_inv_preserve D A uSlot iStar q st hst a st' hm).1)
    (fun q ⟨⟨hC, kC⟩, ab⟩ hst => by
      cases q with
      | inr id => exact gpvGame4b_step_sim1_inr D A uSlot iStar id hC kC ab hst
      | inl id => exact gpvGame4b_step_sim1_inl D A uSlot iStar id hC kC ab hst)
    prog (([], []), false) ⟨List.nodup_nil, fun _ h => by simp at h⟩
  simpa [gpvExpandSimCache] using hsim

private def GPVSimInv2 (idStar : ID) (st : GPVIBEState n m w ID × Bool) : Prop :=
  GPVSimInv1 st ∧ (st.1.1.lookup idStar).isSome = true

private theorem gpvGame4a2_inv_preserve (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID)
    (q : ID ⊕ ID) (st : GPVIBEState n m w ID × Bool) (hst : GPVSimInv2 idStar st)
    (a : GPVIBEOracleSpec n m w ID q) (st' : GPVIBEState n m w ID × Bool)
    (hm : (a, st') ∈
      (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar q st).support) :
    GPVSimInv2 idStar st' := by
  rcases st with ⟨⟨hC, kC⟩, ab⟩; rcases st' with ⟨⟨h', k'⟩, ab'⟩
  obtain ⟨⟨hnd, hsub⟩, hstar⟩ := hst
  cases q with
  | inr id =>
    obtain ⟨⟨u, h0⟩, hms, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    obtain ⟨-, ⟨rfl, rfl⟩, -⟩ : a = u ∧ (h' = h0 ∧ k' = kC) ∧ ab' = ab := by simpa using hp.symm
    obtain ⟨hg, hnd', -⟩ := gpvMemoize_step (gpvSyndromeDist D A) id hnd hms
    rcases hg with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨⟨hnd', hsub⟩, hstar⟩
    · exact ⟨⟨hnd', fun x hx => by
          rw [List.lookup_cons]; cases (x == id) <;> [exact hsub x hx; rfl]⟩,
        by rw [List.lookup_cons]; cases (idStar == id) <;> [exact hstar; rfl]⟩
  | inl id =>
    dsimp only [gpvGame4aHandler2] at hm; split_ifs at hm
    · obtain ⟨-, ⟨rfl, rfl⟩, -⟩ : a = 0 ∧ (h' = hC ∧ k' = kC) ∧ ab' = true := by
        simpa [PMF.mem_support_pure_iff] using hm
      exact ⟨⟨hnd, hsub⟩, hstar⟩
    · obtain ⟨⟨u, h0⟩, hms, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
      obtain ⟨hg, hnd', -⟩ := gpvMemoize_step (gpvSyndromeDist D A) id hnd hms
      have hsub0 : ∀ x, (kC.lookup x).isSome = true → (h0.lookup x).isSome = true := fun x hx => by
        rcases hg with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hsub x hx
        · rw [List.lookup_cons]; cases (x == id) <;> [exact hsub x hx; rfl]
      have hstar0 : (h0.lookup idStar).isSome = true := by
        rcases hg with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hstar
        · rw [List.lookup_cons]; cases (idStar == id) <;> [exact hstar; rfl]
      cases hkl : kC.lookup id <;> rw [hkl] at hk
      · obtain ⟨e, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
        obtain ⟨-, ⟨rfl, rfl⟩, -⟩ : a = e ∧ (h' = h0 ∧ k' = (id, e) :: kC) ∧ ab' = ab := by
          simpa using hp.symm
        refine ⟨⟨hnd', fun x hx => ?_⟩, hstar0⟩
        by_cases hxeq : x = id
        · subst hxeq; rcases hg with ⟨rfl, hlk⟩ | ⟨rfl, _⟩
          · simp [hlk]
          · simp
        · rw [List.lookup_cons, beq_false_of_ne hxeq] at hx; exact hsub0 x hx
      · obtain ⟨-, ⟨rfl, rfl⟩, -⟩ : a = _ ∧ (h' = h0 ∧ k' = kC) ∧ ab' = ab := by
          simpa [PMF.mem_support_pure_iff] using hk
        exact ⟨⟨hnd', hsub0⟩, hstar0⟩

private theorem gpvGame4a2_step_sim2_inr (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar id : ID)
    (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ))) (ab : Bool)
    (hst : GPVSimInv2 idStar ((hC, kC), ab)) :
    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar (.inr id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun id _ => decide (id = idStar)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map (·, ab)).bind
        (gpvIBESimHandler2PMF D A idStar (.inr id)) := by
  let t2 : ID → ℕ → Bool := fun id _ => decide (id = idStar)
  obtain ⟨⟨_, hsub⟩, hstar⟩ := hst
  cases hlk : hC.lookup id with
  | some u =>
    simp only [gpvGame4aHandler2, memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure,
      PMF.pure_map, PMF.pure_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    have hlc := (gpvExpandSimCache_props D A kC t2 hC hc').2.2 id; rw [hlk] at hlc
    cases hc_lk : c'.lookup id with
    | none => simp [hc_lk] at hlc
    | some w' =>
      simp only [hc_lk, Option.map_some, Option.some.injEq] at hlc
      simp [gpvIBESimHandler2PMF, hc_lk, hlc]
  | none =>
    have hne_star : id ≠ idStar := fun heq => by subst heq; simp [hlk] at hstar
    have hk_none : kC.lookup id = none := by
      cases hkl : kC.lookup id with
      | none => rfl | some e => exact absurd (hsub id (by simp [hkl])) (by simp [hlk])
    simp only [gpvGame4aHandler2, memoize_of_none _ _ _ hlk, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_map, PMF.pure_bind,
      PMF.bind_map, gpvExpandSimCache, decide_eq_false hne_star, Bool.false_eq_true,
      ↓reduceIte, hk_none, PMF.map_comp, Function.comp_def]
    have h1 (u) : (gpvCondPre D A u).bind (fun e =>
        (gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map
          fun c' => (u, ((id, (u, some e)) :: c', ab))) =
        (gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).bind fun c' =>
          (gpvCondPre D A u).map fun e => (u, ((id, (u, some e)) :: c', ab)) := by
      simp only [PMF.map, Function.comp_def]; rw [PMF.bind_comm]
    simp_rw [h1]; rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    have hcn : c'.lookup id = none :=
      Option.map_eq_none_iff.mp (by rw [(gpvExpandSimCache_props D A kC t2 hC hc').2.2 id, hlk])
    simp only [gpvIBESimHandler2PMF, hcn]
    have hj := congrArg (fun p : PMF ((Fin n → ZMod (2 ^ w)) × (Fin m → ℤ)) =>
      p.map fun pe => (pe.1, ((id, (pe.1, some pe.2)) :: c', ab))) (gpvBind_condPre_eq_joint D A)
    simpa [gpvJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def] using hj

private theorem gpvGame4a2_step_sim2_inl_some (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar id : ID)
    (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ))) (ab : Bool)
    (hnd : (hC.map Prod.fst).Nodup) (hid : id ≠ idStar) {u} (hlk : hC.lookup id = some u) :
    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar (.inl id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun id _ => decide (id = idStar)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map (·, ab)).bind
        (gpvIBESimHandler2PMF D A idStar (.inl id)) := by
  let t2 : ID → ℕ → Bool := fun id _ => decide (id = idStar)
  simp only [gpvGame4aHandler2, gpvIBESimHandler2PMF, hid, ↓reduceIte, PMF.bind_map,
    memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure, PMF.pure_bind, Function.comp_def]
  cases hkl : kC.lookup id with
  | some e =>
    simp only [PMF.pure_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    obtain ⟨_, _, _, _, hf_c⟩ := gpvExpandSimCache_lookup_spec D A kC t2 hlk hc'
    simp [(hf_c (decide_eq_false hid)).1 e hkl]
  | none =>
    have hpull := congrArg (fun p : PMF ((Fin m → ℤ) × GPVIBESimCache n m w ID) =>
      p.map fun (e, c') => (e, (c', ab)))
      (gpvExpandSimCache_extract_pullout D A kC t2 hnd hlk hkl (fun _ _ _ => decide_eq_false hid))
    have hL1 : (gpvCondPre D A u).bind (fun e =>
        (gpvExpandSimCache D A ((id, e) :: kC) (fun id _ => decide (id = idStar)) hC).map
          fun c' => (e, (c', ab))) =
      (gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map fun c' =>
        (match c'.lookup id with | some (_, some e) => e | _ => 0, (c', ab)) := by
      simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using hpull
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [hL1, PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    obtain ⟨_, _, _, _, hf_c⟩ := gpvExpandSimCache_lookup_spec D A kC t2 hlk hc'
    obtain ⟨e, he_lk⟩ := (hf_c (decide_eq_false hid)).2
    simp [he_lk]

private theorem gpvGame4a2_step_sim2_inl_none (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar id : ID)
    (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ))) (ab : Bool)
    (hsub : ∀ x, (kC.lookup x).isSome = true → (hC.lookup x).isSome = true)
    (hid : id ≠ idStar) (hlk : hC.lookup id = none) :
    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar (.inl id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun id _ => decide (id = idStar)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map (·, ab)).bind
        (gpvIBESimHandler2PMF D A idStar (.inl id)) := by
  let t2 : ID → ℕ → Bool := fun id _ => decide (id = idStar)
  have hnot_h : id ∉ hC.map Prod.fst := (gpvLookup_eq_none_iff_not_mem id).mp hlk
  have hk_none : kC.lookup id = none := by
    cases hkl : kC.lookup id with
    | none => rfl | some e => exact absurd (hsub id (by simp [hkl])) (by simp [hlk])
  simp only [gpvGame4aHandler2, gpvIBESimHandler2PMF, hid, ↓reduceIte, PMF.bind_map,
    Function.comp_def]
  simp only [memoize_of_none _ _ _ hlk, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hk_none,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_map, gpvExpandSimCache, decide_eq_false hid,
    Bool.false_eq_true, ↓reduceIte, List.lookup_cons, beq_self_eq_true, PMF.map_comp,
    Function.comp_def]
  have hstep_u (u) : (gpvCondPre D A u).bind (fun e =>
      (gpvExpandSimCache D A ((id, e) :: kC) (fun id _ => decide (id = idStar)) hC).map
        fun c' => (e, ((id, (u, some e)) :: c', ab))) =
      (gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).bind fun c' =>
        (gpvCondPre D A u).map fun e => (e, ((id, (u, some e)) :: c', ab)) := by
    simp_rw [gpvExpandSimCache_cons_kCache_not_mem D A kC _ hnot_h]
    simp only [PMF.map, Function.comp_def]; rw [PMF.bind_comm]
  simp_rw [hstep_u]; rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
  have hcn : c'.lookup id = none :=
    Option.map_eq_none_iff.mp (by rw [(gpvExpandSimCache_props D A kC t2 hC hc').2.2 id, hlk])
  simp only [hcn]
  have hj := congrArg (fun p : PMF ((Fin n → ZMod (2 ^ w)) × (Fin m → ℤ)) =>
    p.map fun pe => (pe.2, ((id, (pe.1, some pe.2)) :: c', ab))) (gpvBind_condPre_eq_joint D A)
  simpa [gpvJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def] using hj

private theorem gpvGame4a2_step_sim2_inl (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar id : ID)
    (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ))) (ab : Bool)
    (hst : GPVSimInv2 idStar ((hC, kC), ab)) :
    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar (.inl id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun id _ => decide (id = idStar)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map (·, ab)).bind
        (gpvIBESimHandler2PMF D A idStar (.inl id)) := by
  by_cases hid : id = idStar
  · subst hid
    simp [gpvGame4aHandler2, gpvIBESimHandler2PMF, Function.comp_def, PMF.map]
  · cases hlk : hC.lookup id with
    | some u => exact gpvGame4a2_step_sim2_inl_some D A idStar id hC kC ab hst.1.1 hid hlk
    | none => exact gpvGame4a2_step_sim2_inl_none D A idStar id hC kC ab hst.1.2 hid hlk

private theorem gpvGame4a2_step_sim2 (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID)
    (q : ID ⊕ ID) (st : GPVIBEState n m w ID × Bool) (hst : GPVSimInv2 idStar st) :
    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar q st).bind
        (fun (a, ((h', k'), ab')) =>
          ((gpvExpandSimCache D A k' (fun id _ => decide (id = idStar)) h').map (·, ab')).map
            (a, ·)) =
      ((gpvExpandSimCache D A st.1.2 (fun id _ => decide (id = idStar)) st.1.1).map (·, st.2)).bind
        (gpvIBESimHandler2PMF D A idStar q) := by
  rcases st with ⟨⟨hC, kC⟩, ab⟩
  cases q with
  | inr id => exact gpvGame4a2_step_sim2_inr D A idStar id hC kC ab hst
  | inl id => exact gpvGame4a2_step_sim2_inl D A idStar id hC kC ab hst

private theorem gpvGame4a2_simulates_sim2 (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID)
    (st₀ : GPVIBEState n m w ID) (hst₀ : GPVSimInv2 idStar (st₀, false))
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool) :
    (ProbOracleComp.runWith (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar) prog
        (st₀, false)).map (fun (b, (_, ab₂)) => if ab₂ then false else b) =
      (gpvExpandSimCache D A st₀.2 (fun id _ => decide (id = idStar)) st₀.1).bind fun c₀ =>
        (ProbOracleComp.runWith (gpvIBESimHandler2PMF D A idStar) prog (c₀, false)).map
          fun (b, (_, ab₂)) => if ab₂ then false else b := by
  have hsim := ProbOracleComp.runWith_simulation_of_invariant
    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
    (gpvIBESimHandler2PMF D A idStar)
    (fun ((hC, kC), ab) =>
      (gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map (·, ab))
    (GPVSimInv2 idStar) (gpvGame4a2_inv_preserve D A idStar)
    (gpvGame4a2_step_sim2 D A idStar) prog (st₀, false) hst₀
  have hmap := congrArg (PMF.map fun (b, (_, ab₂)) => if ab₂ then false else b) hsim
  have hconst (a : Bool × (GPVIBEState n m w ID × Bool)) :
      (gpvExpandSimCache D A a.2.1.2 (fun id _ => decide (id = idStar)) a.2.1.1).map
        (fun _ => if a.2.2 then false else a.1) = PMF.pure (if a.2.2 then false else a.1) :=
    PMF.map_const _ _
  simpa [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, hconst, PMF.map] using hmap

private theorem eval_simHandler1 (preProg : ProbComp (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uStar : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (q : ID ⊕ ID) (st : GPVIBESimCache n m w ID × Bool) :
    ProbComp.eval (gpvIBESimHandler1ProbComp preProg A uStar iStar q st) =
      gpvIBESimHandler1PMF (ProbComp.eval preProg) A uStar iStar q st := by
  rcases st with ⟨cache, ab⟩
  cases q with
  | inr id =>
    simp only [gpvIBESimHandler1ProbComp, gpvIBESimHandler1PMF]
    cases cache.lookup id with
    | some v => simp [ProbComp.eval_pure]
    | none => split_ifs <;> simp [ProbComp.eval_pure, ProbComp.eval_map]
  | inl id =>
    simp only [gpvIBESimHandler1ProbComp, gpvIBESimHandler1PMF]
    cases cache.lookup id with
    | some v => rcases v with ⟨_, opt⟩; cases opt <;> simp [ProbComp.eval_pure]
    | none => split_ifs <;> simp [ProbComp.eval_pure, ProbComp.eval_map]

private theorem eval_simHandler2 (preProg : ProbComp (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID) (q : ID ⊕ ID)
    (st : GPVIBESimCache n m w ID × Bool) :
    ProbComp.eval (gpvIBESimHandler2ProbComp preProg A idStar q st) =
      gpvIBESimHandler2PMF (ProbComp.eval preProg) A idStar q st := by
  rcases st with ⟨cache, ab⟩
  cases q with
  | inr id =>
    simp only [gpvIBESimHandler2ProbComp, gpvIBESimHandler2PMF]
    cases cache.lookup id with
    | some v => simp [ProbComp.eval_pure]
    | none => simp [ProbComp.eval_map]
  | inl id =>
    simp only [gpvIBESimHandler2ProbComp, gpvIBESimHandler2PMF]
    split_ifs
    · simp [ProbComp.eval_pure]
    · cases cache.lookup id with
      | some v => rcases v with ⟨_, opt⟩; cases opt <;> simp [ProbComp.eval_pure]
      | none => simp [ProbComp.eval_map]

private theorem gpvGame4b_hCache_len_le (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) {α : Type} {prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α}
    (hq : gpvProbQueryBounded prog q_1) {a hC₁ kC₁ ab₁}
    (hm : (a, ((hC₁, kC₁), ab₁)) ∈
      (ProbOracleComp.runWith
        (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar)
        prog (([], []), false)).support) :
    hC₁.length ≤ q_1 := by
  simpa using gpvMeasure_le_of_probQueryBounded
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar)
    (fun s => s.1.1.length) (fun q ⟨⟨hC, kC⟩, ab⟩ a ⟨⟨h', k'⟩, ab'⟩ hs => by
      cases q with
      | inr id =>
        dsimp only [gpvGame4bHandler1] at hs
        cases hlk : hC.lookup id <;> rw [hlk] at hs <;> dsimp only at hs
        · split_ifs at hs
          · rw [PMF.mem_support_pure_iff] at hs
            rw [(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hs).2).1).1]; exact le_rfl
          · obtain ⟨_, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
            rw [← (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).1).1]; exact le_rfl
        · rw [PMF.mem_support_pure_iff] at hs
          rw [(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hs).2).1).1]; exact Nat.le_succ _
      | inl id =>
        dsimp only [gpvGame4bHandler1] at hs
        cases hlk : hC.lookup id <;> rw [hlk] at hs <;> dsimp only at hs
        · split_ifs at hs
          · rw [PMF.mem_support_pure_iff] at hs
            rw [(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hs).2).1).1]; exact le_rfl
          · obtain ⟨_, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
            cases hkl : kC.lookup id <;> rw [hkl] at hk <;> dsimp only at hk
            · obtain ⟨_, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
              rw [← (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).1).1]; exact le_rfl
            · rw [PMF.mem_support_pure_iff] at hk
              rw [(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hk).2).1).1]; exact le_rfl
        · split_ifs at hs
          · rw [PMF.mem_support_pure_iff] at hs
            rw [(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hs).2).1).1]; exact Nat.le_succ _
          · cases hkl : kC.lookup id <;> rw [hkl] at hs <;> dsimp only at hs
            · obtain ⟨_, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
              rw [← (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).1).1]; exact Nat.le_succ _
            · rw [PMF.mem_support_pure_iff] at hs
              rw [(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hs).2).1).1]; exact Nat.le_succ _) hq hm

private theorem gpvExpandSimCache_stage_bridge_lt (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (idStar : ID) {hC₁ : List (ID × (Fin n → ZMod (2 ^ w)))}
    (kC₁ : List (ID × (Fin m → ℤ))) (hnd : (hC₁.map Prod.fst).Nodup)
    (hlt : iStar.val < hC₁.length) (htar : gpvIsTargetKey hC₁ iStar idStar = true) :
    (gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁).map
        (fun c₁ => match c₁.lookup idStar with
          | some _ => c₁ | none => (idStar, (uSlot, none)) :: c₁) =
      gpvExpandSimCache D A kC₁ (fun id _ => decide (id = idStar))
        (match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁) := by
  have hid : (hC₁.reverse[iStar.val]'(by simpa using hlt)).1 = idStar := by
    unfold gpvIsTargetKey at htar; rw [dite_eq_left hlt] at htar; exact of_decide_eq_true htar
  have hpair : (idStar, (hC₁.reverse[iStar.val]'(by simpa using hlt)).2) ∈ hC₁ := by
    have hm' := List.mem_reverse.mp (List.getElem_mem (by simpa using hlt)); rwa [← hid]
  have hlk := gpvLookup_eq_some_of_mem_nodup hnd hpair
  rw [hlk]
  have hmap_id : (gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁).map
      (fun c₁ => match c₁.lookup idStar with
        | some _ => c₁ | none => (idStar, (uSlot, none)) :: c₁) =
      gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁ := by
    conv_rhs => rw [← PMF.map_id (gpvExpandSimCache D A kC₁ _ hC₁)]
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun c₁ hc₁ => ?_
    have hlc := (gpvExpandSimCache_props D A kC₁ _ hC₁ hc₁).2.2 idStar; rw [hlk] at hlc
    cases hc : c₁.lookup idStar <;> simp [hc] at hlc ⊢
  rw [hmap_id]
  refine gpvExpandSimCache_congr D A kC₁ fun pref id u suff hEq => ?_
  have hrev : hC₁.reverse = suff.reverse ++ (id, u) :: pref.reverse := by
    simp [hEq, List.reverse_append]
  have hlen_c : hC₁.length = pref.length + 1 + suff.length := by simp [hEq]; omega
  by_cases hsf : suff.length = iStar.val
  · have hget : (hC₁.reverse[iStar.val]'(by simpa using hlt)).1 = id := by simp [hrev, ← hsf]
    simp only [decide_eq_true hsf, decide_eq_true (hget.symm.trans hid)]
  · have hne : id ≠ idStar := by
      intro heq; subst heq
      have hrev_nd : (hC₁.map Prod.fst).reverse.Nodup := List.nodup_reverse.mpr hnd
      have h1' : (hC₁.reverse.map Prod.fst)[iStar.val]'(by simp [hlt]) = id := by
        rw [List.getElem_map]; exact hid
      have h1 : (hC₁.map Prod.fst).reverse[iStar.val]'(by simp [hlt]) = id := by
        simpa only [List.map_reverse] using h1'
      have h2' : (hC₁.reverse.map Prod.fst)[suff.length]'(by simp [hlen_c]) = id := by simp [hrev]
      have h2 : (hC₁.map Prod.fst).reverse[suff.length]'(by simp [hlen_c]) = id := by
        simpa only [List.map_reverse] using h2'
      exact hsf ((List.Nodup.getElem_inj_iff hrev_nd).mp (h1.trans h2.symm)).symm
    simp only [decide_eq_false hsf, decide_eq_false hne]

private theorem gpvExpandSimCache_stage_bridge_none (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (idStar : ID) {hC₁ : List (ID × (Fin n → ZMod (2 ^ w)))}
    (kC₁ : List (ID × (Fin m → ℤ))) (hlen1 : hC₁.length ≤ q_1) (hq1 : iStar.val = q_1)
    (hnone : hC₁.lookup idStar = none) :
    (gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁).map
        (fun c₁ => match c₁.lookup idStar with
          | some _ => c₁ | none => (idStar, (uSlot, none)) :: c₁) =
      gpvExpandSimCache D A kC₁ (fun id _ => decide (id = idStar))
        (match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁) := by
  rw [hnone]; simp only [gpvExpandSimCache, decide_true, ↓reduceIte]
  have hcongr : gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁ =
      gpvExpandSimCache D A kC₁ (fun id _ => decide (id = idStar)) hC₁ := by
    refine gpvExpandSimCache_congr D A kC₁ fun pref id u suff hEq => ?_
    have hlt_s : suff.length < hC₁.length := by simp [hEq]; omega
    have hne_s : suff.length ≠ iStar.val := by omega
    have hne_id : id ≠ idStar := fun heq => by
      subst heq
      exact (gpvLookup_eq_none_iff_not_mem id).mp hnone
        (List.mem_map_of_mem (f := Prod.fst) (show (id, u) ∈ hC₁ by rw [hEq]; simp))
    simp only [decide_eq_false hne_s, decide_eq_false hne_id]
  rw [← hcongr]; simp only [PMF.map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun c₁ hc₁ => ?_
  have hcn : c₁.lookup idStar = none := Option.map_eq_none_iff.mp
    (by rw [(gpvExpandSimCache_props D A kC₁ _ hC₁ hc₁).2.2 idStar, hnone])
  simp [hcn]

private theorem gpvExpandSimCache_stage_bridge (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (idStar : ID) {hC₁ : List (ID × (Fin n → ZMod (2 ^ w)))}
    (kC₁ : List (ID × (Fin m → ℤ))) (hnd : (hC₁.map Prod.fst).Nodup) (hlen1 : hC₁.length ≤ q_1)
    (hslot : gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) :
    (gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁).map
        (fun c₁ => match c₁.lookup idStar with
          | some _ => c₁ | none => (idStar, (uSlot, none)) :: c₁) =
      gpvExpandSimCache D A kC₁ (fun id _ => decide (id = idStar))
        (match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁) := by
  rcases (gpvTargetSlot_eq_iff_isTargetKey hnd hlen1 iStar idStar).mp hslot with
    ⟨hlt, htar⟩ | ⟨hq1, hnone⟩
  · exact gpvExpandSimCache_stage_bridge_lt D A uSlot iStar idStar kC₁ hnd hlt htar
  · exact gpvExpandSimCache_stage_bridge_none D A uSlot iStar idStar kC₁ hlen1 hq1 hnone

private theorem gpvSimInv2_insert_idStar {hC₁ : List (ID × (Fin n → ZMod (2 ^ w)))}
    {kC₁ : List (ID × (Fin m → ℤ))} {ab₁ : Bool} (idStar : ID) (uSlot : Fin n → ZMod (2 ^ w))
    (hinv1 : GPVSimInv1 ((hC₁, kC₁), ab₁)) :
    GPVSimInv2 idStar
      ((match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁, kC₁),
        false) := by
  cases hlk : hC₁.lookup idStar with
  | some u => exact ⟨⟨hinv1.1, hinv1.2⟩, by simp [hlk]⟩
  | none =>
    exact ⟨⟨List.nodup_cons.mpr ⟨(gpvLookup_eq_none_iff_not_mem idStar).mp hlk, hinv1.1⟩,
      fun x hx => by
        rw [List.lookup_cons]; cases (x == idStar) <;> [exact hinv1.2 x hx; rfl]⟩, by simp⟩

private theorem gpvEval_simHandler2_run (preProg : ProbComp (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID) {α : Type}
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α) (st : GPVIBESimCache n m w ID × Bool) :
    ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (gpvIBESimHandler2ProbComp preProg A idStar)) prog).run st) =
      ProbOracleComp.runWith (gpvIBESimHandler2PMF (ProbComp.eval preProg) A idStar) prog st := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  congr 1; congr 1; funext q s
  cases q with
  | inl k => rfl
  | inr q => exact eval_simHandler2 preProg A idStar q s

private theorem gpvIBE_preSlot_unif_step_live
    (preProg : ProbComp (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID) (bit : Bool)
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) {idStar m₀ m₁ st hC₁ kC₁ ab₁}
    (hinv1 : GPVSimInv1 ((hC₁, kC₁), ab₁)) (hlen1 : hC₁.length ≤ q_1)
    (hab : ¬(ab₁ || !decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)) = true) :
    let hC₁' := match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁
    (ProbComp.eval (DualRegev.encrypt η (A, uSlot) (if bit then m₁ else m₀))).bind (fun ct =>
        (ProbOracleComp.runWith
            (gpvGame4aHandler2 (gpvSyndromeDist (ProbComp.eval preProg) A)
              (gpvCondPre (ProbComp.eval preProg) A) idStar) (adv.guess st ct)
            ((hC₁', kC₁), false)).map fun (b, (_, ab₂)) => if ab₂ then false else b) =
      (gpvExpandSimCache (ProbComp.eval preProg) A kC₁
          (fun _ l => decide (l = iStar.val)) hC₁).bind fun c₁ =>
        (ProbComp.eval (DualRegev.encrypt η (A, uSlot) (if bit then m₁ else m₀))).bind fun ct =>
          let c₁' := match c₁.lookup idStar with
            | some _ => c₁ | none => (idStar, (uSlot, none)) :: c₁
          ProbComp.eval do
            let (b, (_, aborted₂)) ←
              (OracleComp.interpret
                (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
                  (gpvIBESimHandler2ProbComp preProg A idStar))
                (adv.guess st ct)).run (c₁', false)
            return (if aborted₂ then false else b) := by
  let D := ProbComp.eval preProg
  have hslot : gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar := by
    cases h : decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)
    · simp [h] at hab
    · exact of_decide_eq_true h
  let hC₁' := match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁
  have hst₂ : GPVSimInv2 idStar ((hC₁', kC₁), false) :=
    gpvSimInv2_insert_idStar idStar uSlot hinv1
  have hexpand_eq := gpvExpandSimCache_stage_bridge D A uSlot iStar idStar kC₁ hinv1.1 hlen1 hslot
  have hL2 :
      (ProbComp.eval (DualRegev.encrypt η (A, uSlot) (if bit then m₁ else m₀))).bind (fun ct =>
        (ProbOracleComp.runWith
            (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar) (adv.guess st ct)
            ((hC₁', kC₁), false)).map fun (b, (_, ab₂)) => if ab₂ then false else b) =
      (gpvExpandSimCache D A kC₁ (fun id _ => decide (id = idStar)) hC₁').bind fun c₀ =>
        (ProbComp.eval (DualRegev.encrypt η (A, uSlot) (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBESimHandler2PMF D A idStar) (adv.guess st ct)
            (c₀, false)).map fun (b, (_, ab₂)) => if ab₂ then false else b := by
    rw [PMF.bind_comm]
    exact PMF.bind_congr_on_support _ _ _ fun ct _ =>
      gpvGame4a2_simulates_sim2 D A idStar (hC₁', kC₁) hst₂ (adv.guess st ct)
  change (ProbComp.eval (DualRegev.encrypt η (A, uSlot) (if bit then m₁ else m₀))).bind (fun ct =>
    (ProbOracleComp.runWith (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
      (adv.guess st ct) ((hC₁', kC₁), false)).map fun (b, (_, ab₂)) => if ab₂ then false else b) = _
  rw [hL2, ← hexpand_eq, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun c₁ _ =>
    PMF.bind_congr_on_support _ _ _ fun ct _ => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [gpvEval_simHandler2_run]; rfl

/-- Exact equivalence between the pre-sampled target-slot game with uniform challenge digest and
`Encryption.publicKeyGame` for `gpvIBEToDualRegevAdversary`. -/
theorem gpvIBE_preSlot_unif_eq_publicKeyGame
    (encID : ID ↪ List Bool) (preProg : ProbComp (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2) (bit : Bool) :
    gpvIBEGamePreSlot (ProbComp.eval preProg) η q_1
        (fun _ => PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) adv bit =
      Encryption.publicKeyGame
        ((PMF.uniformOfFintype (PublicKey n m w)).map DualRegev.serializePublicKey)
        (fun _ => DualRegev.encryptSerialized n m w η)
        (gpvIBEToDualRegevAdversary (q_1 := q_1) encID preProg adv) bit 0 := by
  let D := ProbComp.eval preProg
  have hunif : (PMF.uniformOfFintype (PublicKey n m w)).map DualRegev.serializePublicKey =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map fun u =>
          DualRegev.serializePublicKey (A, u) := by
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]; simp [PMF.map_comp, Function.comp_def]
  unfold gpvIBEGamePreSlot Encryption.publicKeyGame Encryption.publicKeyGameOn
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [hunif, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun A _ => ?_
  rw [PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun uSlot _ => ?_
  simp only [Function.comp_def, gpvIBEToDualRegevAdversary,
    DualRegev.decodePublicKey_serializePublicKey, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun iStar _ => ?_
  have heval1 : ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (gpvIBESimHandler1ProbComp preProg A uSlot iStar))
      (adv.choose A)).run ([], false)) =
      ProbOracleComp.runWith (gpvIBESimHandler1PMF D A uSlot iStar) (adv.choose A) ([], false) := by
    rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
    congr 1; congr 1; funext q st
    cases q with
    | inl k => rfl
    | inr q => exact eval_simHandler1 preProg A uSlot iStar q st
  rw [heval1, ← gpvGame4b_simulates_sim1 D A uSlot iStar (adv.choose A), PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨idStar, m₀, m₁⟩, st⟩, ⟨hC₁, kC₁⟩, ab₁⟩ hm => ?_
  rw [PMF.bind_map, PMF.bind_map]
  have hinv1 := ProbOracleComp.runWith_invariant
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar) GPVSimInv1
    (fun q s hs a s' h => (gpvGame4b_inv_preserve D A uSlot iStar q s hs a s' h).1)
    (adv.choose A) (([], []), false) ⟨List.nodup_nil, fun _ h => by simp at h⟩ _ _ hm
  have hlen1 := gpvGame4b_hCache_len_le D A uSlot iStar (hq.1 A) hm
  by_cases hab : (ab₁ || !decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)) = true
  · rw [ite_eq_left hab]; symm
    rw [← PMF.bind_const (gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁)
      (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun c₁ hc₁ => ?_
    have h1 := (gpvExpandSimCache_props D A kC₁ _ hC₁ hc₁).1
    simp only [Function.comp_def, Encryption.ChoiceOut.state, gpvDecSimState_enc, h1, hab,
      ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]
  · dsimp only; rw [ite_eq_right hab]
    refine (gpvIBE_preSlot_unif_step_live (η := η) preProg adv bit A uSlot iStar hinv1 hlen1
      hab).trans (PMF.bind_congr_on_support _ _ _ fun c₁ hc₁ => ?_)
    have hmap_fst := (gpvExpandSimCache_props D A kC₁ _ hC₁ hc₁).1
    simp only [DualRegev.eval_encryptSerialized_serializePublicKey, Function.comp_def,
      Encryption.ChoiceOut.msg₀, Encryption.ChoiceOut.msg₁, Encryption.ChoiceOut.state,
      PMF.bind_map, gpvDecSimState_enc, hmap_fst, hab, Bool.false_eq_true, ↓reduceIte,
      DualRegev.decodeCiphertext_serializeCiphertext]

end EagerSim

end PaperLib.InformationTheory.Cryptography.LatticeTrapdoor
