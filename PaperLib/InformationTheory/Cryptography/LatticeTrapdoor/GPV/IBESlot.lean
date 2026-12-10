/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.GPV.IBESim
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# GPV '08 IBE Active-Abort and Target-Slot Pre-Sampling Hops (Games 4 → 4a → PreSlot)

This module proves the exact game equivalences transforming the target-slot guessing game
`gpvIBEGame4` into the pre-sampled target-slot game `gpvIBEGamePreSlot` for the GPV '08
Dual-Regev IBE reduction ([GentryPeikertVaikuntanathan2008], Section 7.2):

1. `gpvIBE_game4_eq_game4a`: replaces passive tracking of target-identity extraction with active
   abort (`gpvGame4aHandler1`, `gpvGame4aHandler2`).
2. `gpvIBE_game4a_eq_preSlot`: pre-samples the target-slot digest `uSlot` up front and plugs it
   into slot `iStar` via `gpvGame4bHandler1`.

## Main Definitions

* `gpvGame4aHandler1`, `gpvGame4aHandler2`, `gpvGame4bHandler1`: active-abort and target-slot
  pre-sampling oracle handlers.
* `gpvIBEGame4a`, `gpvIBEGamePreSlot`: active-abort and pre-sampled target-slot games.

## Main Results

* `gpvIBE_game4_eq_game4a`: exact equality between `gpvIBEGame4` and `gpvIBEGame4a`.
* `gpvIBE_game4a_eq_preSlot`: exact equality between `gpvIBEGame4a` and `gpvIBEGamePreSlot`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New Cryptographic
  Constructions*, STOC 2008, Section 7.2][GentryPeikertVaikuntanathan2008].
-/

public section

namespace PaperLib.InformationTheory.Cryptography.LatticeTrapdoor

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev
open scoped BigOperators ENNReal NNReal Matrix

/-! ### Abort-Masking Simulation Helper -/

section AbortMask

variable {Query State α : Type} {spec : Query → Type}

private def gpvAbortMask {α S : Type} : α × (S × Bool) → Option (α × S)
  | (_, (_, true)) => none
  | (a, (s, false)) => some (a, s)

private theorem gpvRunWith_mask_true
    (h : (q : Query) → StateT (State × Bool) PMF (spec q))
    (hmono : ∀ q s a s' b', (a, (s', b')) ∈ (h q (s, true)).support → b' = true)
    (prog : ProbOracleComp spec α) (s : State) :
    (ProbOracleComp.runWith h prog (s, true)).map gpvAbortMask = PMF.pure none := by
  have hinv : ∀ (res : α) (st' : State × Bool),
      (res, st') ∈ (ProbOracleComp.runWith h prog (s, true)).support → st'.2 = true := by
    intro res st' hmem
    exact ProbOracleComp.runWith_invariant h (fun st => st.2 = true)
      (fun q ⟨s₀, b₀⟩ hst a ⟨s₁, b₁⟩ hstep => by
        dsimp only at hst ⊢; subst hst; exact hmono q s₀ a s₁ b₁ hstep)
      prog (s, true) rfl res st' hmem
  have hmap : (ProbOracleComp.runWith h prog (s, true)).map gpvAbortMask =
      (ProbOracleComp.runWith h prog (s, true)).map (Function.const _ none) := by
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨res, s', b'⟩ hmem => ?_
    have hb : b' = true := hinv res (s', b') hmem
    subst hb; rfl
  rw [hmap, PMF.map_const]

private theorem gpvRunWith_mask_eq_of_abort
    (h₁ h₂ : (q : Query) → StateT (State × Bool) PMF (spec q))
    (inv : State → Prop)
    (hmono₁ : ∀ q s a s' b', (a, (s', b')) ∈ (h₁ q (s, true)).support → b' = true)
    (hmono₂ : ∀ q s a s' b', (a, (s', b')) ∈ (h₂ q (s, true)).support → b' = true)
    (hpres₁ : ∀ q s a s', inv s → (a, (s', false)) ∈ (h₁ q (s, false)).support → inv s')
    (hstep : ∀ q s, inv s →
      (h₁ q (s, false)).map gpvAbortMask = (h₂ q (s, false)).map gpvAbortMask)
    (prog : ProbOracleComp spec α) (s : State) (hs : inv s) :
    (ProbOracleComp.runWith h₁ prog (s, false)).map gpvAbortMask =
      (ProbOracleComp.runWith h₂ prog (s, false)).map gpvAbortMask := by
  induction prog using OracleComp.induction generalizing s with
  | pure a => simp [ProbOracleComp.runWith_eq_run_interpret]
  | query_bind q cont ih =>
    cases q with
    | inl n =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, PFunctor.FreeM.bind_eq_bind,
        OracleComp.run_interpret_bind, OracleComp.run_interpret_query, OracleComp.sumHandler,
        StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
      simpa [ProbOracleComp.runWith_eq_run_interpret] using ih a s hs
    | inr q =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, PFunctor.FreeM.bind_eq_bind,
        OracleComp.run_interpret_bind, OracleComp.run_interpret_query, OracleComp.sumHandler,
        PMF.monad_bind_eq_bind, PMF.map_bind]
      let contRun (h : (q : Query) → StateT (State × Bool) PMF (spec q)) :
          Option (spec q × State) → PMF (Option (α × State))
        | none => PMF.pure none
        | some (a, s') => (ProbOracleComp.runWith h (cont a) (s', false)).map gpvAbortMask
      have hrewrite (h : (q : Query) → StateT (State × Bool) PMF (spec q))
          (hmono : ∀ q s a s' b', (a, (s', b')) ∈ (h q (s, true)).support → b' = true) :
          (h q (s, false)).bind (fun x =>
            ((OracleComp.interpret
              (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) h)
              (cont x.1)).run x.2).map gpvAbortMask) =
          ((h q (s, false)).map gpvAbortMask).bind (contRun h) := by
        rw [PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨a, s', b'⟩ _ => ?_
        cases b' with
        | false => simp [contRun, gpvAbortMask, ProbOracleComp.runWith_eq_run_interpret]
        | true =>
          simpa [contRun, gpvAbortMask, ProbOracleComp.runWith_eq_run_interpret] using
            gpvRunWith_mask_true h hmono (cont a) s'
      rw [hrewrite h₁ hmono₁, hrewrite h₂ hmono₂, ← hstep q s hs]
      refine PMF.bind_congr_on_support _ _ _ fun opt hopt => ?_
      cases opt with
      | none => rfl
      | some p =>
        obtain ⟨⟨a', s', b'⟩, hmem, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hopt
        cases b' with
        | true => simp [gpvAbortMask] at heq
        | false =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
          exact ih p.1 p.2 (hpres₁ q s p.1 p.2 hs hmem)

end AbortMask

/-! ### Active-Abort and Target-Slot Pre-Sampling Games -/

section Hops4PreSlot

variable {n m w η q_1 q_2 : ℕ} {ID : Type} [DecidableEq ID]

private noncomputable def gpvGame4PassiveHandler1
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inl id => fun ((hCache, kCache), aborted) =>
    (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
      let ab' := aborted || gpvIsTargetKey hCache' iStar id
      match kCache.lookup id with
      | some e => PMF.pure (e, ((hCache', kCache), ab'))
      | none => (kSampler u).map fun e => (e, ((hCache', (id, e) :: kCache), ab'))
  | .inr id => fun ((hCache, kCache), aborted) =>
    (memoize (fun _ => hDist) id hCache).map fun (u, hCache') => (u, ((hCache', kCache), aborted))

/-- Active-abort stage-1 handler for Game 4a. -/
@[expose] noncomputable def gpvGame4aHandler1
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inl id => fun ((hCache, kCache), aborted) =>
    (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
      if gpvIsTargetKey hCache' iStar id then
        PMF.pure (0, ((hCache', kCache), true))
      else
        match kCache.lookup id with
        | some e => PMF.pure (e, ((hCache', kCache), aborted))
        | none => (kSampler u).map fun e => (e, ((hCache', (id, e) :: kCache), aborted))
  | .inr id => fun ((hCache, kCache), aborted) =>
    (memoize (fun _ => hDist) id hCache).map fun (u, hCache') => (u, ((hCache', kCache), aborted))

private noncomputable def gpvGame4PassiveHandler2
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inl id => fun ((hCache, kCache), aborted) =>
    (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
      let ab' := aborted || decide (id = idStar)
      match kCache.lookup id with
      | some e => PMF.pure (e, ((hCache', kCache), ab'))
      | none => (kSampler u).map fun e => (e, ((hCache', (id, e) :: kCache), ab'))
  | .inr id => fun ((hCache, kCache), aborted) =>
    (memoize (fun _ => hDist) id hCache).map fun (u, hCache') => (u, ((hCache', kCache), aborted))

/-- Active-abort stage-2 handler for Game 4a / PreSlot. -/
@[expose] noncomputable def gpvGame4aHandler2
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inl id => fun ((hCache, kCache), aborted) =>
    if id = idStar then
      PMF.pure (0, ((hCache, kCache), true))
    else
      (memoize (fun _ => hDist) id hCache).bind fun (u, hCache') =>
        match kCache.lookup id with
        | some e => PMF.pure (e, ((hCache', kCache), aborted))
        | none => (kSampler u).map fun e => (e, ((hCache', (id, e) :: kCache), aborted))
  | .inr id => fun ((hCache, kCache), aborted) =>
    (memoize (fun _ => hDist) id hCache).map fun (u, hCache') => (u, ((hCache', kCache), aborted))

/-- Pre-sampled target-slot stage-1 handler plugging `uSlot` at slot `iStar`. -/
@[expose] noncomputable def gpvGame4bHandler1
    (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ))
    (uSlot : Fin n → ZMod (2 ^ w)) (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBEState n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inl id => fun ((hCache, kCache), aborted) =>
    match hCache.lookup id with
    | some u =>
      if gpvIsTargetKey hCache iStar id then
        PMF.pure (0, ((hCache, kCache), true))
      else
        match kCache.lookup id with
        | some e => PMF.pure (e, ((hCache, kCache), aborted))
        | none => (kSampler u).map fun e => (e, ((hCache, (id, e) :: kCache), aborted))
    | none =>
      if hCache.length = iStar.val then
        PMF.pure (0, (((id, uSlot) :: hCache, kCache), true))
      else
        hDist.bind fun u =>
          match kCache.lookup id with
          | some e => PMF.pure (e, (((id, u) :: hCache, kCache), aborted))
          | none => (kSampler u).map fun e => (e, (((id, u) :: hCache, (id, e) :: kCache), aborted))
  | .inr id => fun ((hCache, kCache), aborted) =>
    match hCache.lookup id with
    | some u => PMF.pure (u, ((hCache, kCache), aborted))
    | none =>
      if hCache.length = iStar.val then
        PMF.pure (uSlot, (((id, uSlot) :: hCache, kCache), aborted))
      else
        hDist.map fun u => (u, (((id, u) :: hCache, kCache), aborted))

/-- Game 4a: active-abort version of Game 4. -/
@[expose] noncomputable def gpvIBEGame4a (D : PMF (Fin m → ℤ)) (η q_1 : ℕ)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
      (ProbOracleComp.runWith (gpvGame4aHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) iStar)
        (adv.choose A) (([], []), false)).bind
        fun (((idStar, m₀, m₁), st), ((hCache₁, kCache₁), ab₁)) =>
          if ab₁ || !decide (gpvTargetSlot q_1 (hCache₁.map Prod.fst) idStar = iStar) then
            PMF.pure false
          else
            (memoize (fun _ => gpvSyndromeDist D A) idStar hCache₁).bind fun (uStar, hCache₁') =>
              (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m₁ else m₀))).bind
                fun ct =>
                  (ProbOracleComp.runWith
                    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
                    (adv.guess st ct) ((hCache₁', kCache₁), false)).map
                    fun (b, (_, ab₂)) => if ab₂ then false else b

/-- Pre-sampled target-slot game parameterized by the slot digest distribution `uDist`. -/
@[expose] noncomputable def gpvIBEGamePreSlot (D : PMF (Fin m → ℤ)) (η q_1 : ℕ)
    (uDist : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → PMF (Fin n → ZMod (2 ^ w)))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (uDist A).bind fun uSlot =>
      (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
        (ProbOracleComp.runWith
          (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar)
          (adv.choose A) (([], []), false)).bind
          fun (((idStar, m₀, m₁), st), ((hCache₁, kCache₁), ab₁)) =>
            if ab₁ || !decide (gpvTargetSlot q_1 (hCache₁.map Prod.fst) idStar = iStar) then
              PMF.pure false
            else
              let hCache₁' :=
                match hCache₁.lookup idStar with
                | some _ => hCache₁
                | none => (idStar, uSlot) :: hCache₁
              (ProbComp.eval (DualRegev.encrypt η (A, uSlot) (if bit then m₁ else m₀))).bind
                fun ct =>
                  (ProbOracleComp.runWith
                    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
                    (adv.guess st ct) ((hCache₁', kCache₁), false)).map
                    fun (b, (_, ab₂)) => if ab₂ then false else b

private def GPVPassiveInv1 (iStar : Fin (q_1 + 1)) (p : GPVIBEState n m w ID × Bool) : Prop :=
  (p.1.1.map Prod.fst).Nodup ∧
  (∀ id, (p.1.2.lookup id).isSome = true → (p.1.1.lookup id).isSome = true) ∧
  (p.2 = true ↔ ∃ id, gpvIsTargetKey p.1.1 iStar id = true ∧ (p.1.2.lookup id).isSome = true)

private theorem gpvPassiveInv1_preserve_inr (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (id : ID) (p : GPVIBEState n m w ID × Bool) (hp : GPVPassiveInv1 iStar p)
    (a : Fin n → ZMod (2 ^ w)) (p' : GPVIBEState n m w ID × Bool)
    (hm : (a, p') ∈ (gpvGame4PassiveHandler1 hDist kSampler iStar (.inr id) p).support) :
    GPVPassiveInv1 iStar p' := by
  rcases p with ⟨⟨hCache, kCache⟩, ab⟩; rcases p' with ⟨⟨h', k'⟩, ab'⟩
  obtain ⟨hnd, hsub, hiff⟩ := hp
  obtain ⟨⟨u, h0⟩, hstep, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  rcases Prod.mk.inj heq with ⟨rfl, hst⟩
  rcases Prod.mk.inj hst with ⟨h1, rfl⟩
  rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
  obtain ⟨hg, hnd', -⟩ := gpvMemoize_step hDist id hnd hstep
  rcases hg with ⟨rfl, _⟩ | ⟨rfl, hnone⟩
  · exact ⟨hnd', hsub, hiff⟩
  · refine ⟨hnd', fun x hx => by rw [List.lookup_cons]; cases (x == id) <;> [exact hsub x hx; rfl],
      ⟨fun hab => ?_, fun ⟨x, ht, hk⟩ => ?_⟩⟩
    · obtain ⟨x, ht, hk⟩ := hiff.mp hab; exact ⟨x, gpvIsTargetKey_mono_cons _ ht, hk⟩
    · by_cases hx : x = id
      · subst hx; exact absurd (hsub x hk) (by simp [hnone])
      · exact hiff.mpr ⟨x, (gpvIsTargetKey_cons_ne hx u iStar) ▸ ht, hk⟩

private theorem gpvPassiveInv1_preserve_inl (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (id : ID) (p : GPVIBEState n m w ID × Bool) (hp : GPVPassiveInv1 iStar p)
    (a : Fin m → ℤ) (p' : GPVIBEState n m w ID × Bool)
    (hm : (a, p') ∈ (gpvGame4PassiveHandler1 hDist kSampler iStar (.inl id) p).support) :
    GPVPassiveInv1 iStar p' := by
  rcases p with ⟨⟨hCache, kCache⟩, ab⟩; rcases p' with ⟨⟨h', k'⟩, ab'⟩
  obtain ⟨hnd, hsub, hiff⟩ := hp
  obtain ⟨⟨u, h0⟩, hstep, hkstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
  obtain ⟨hg, hnd', -⟩ := gpvMemoize_step hDist id hnd hstep
  have hres : (k' = kCache ∧ (kCache.lookup id).isSome = true ∨ k' = (id, a) :: kCache) ∧
      h' = h0 ∧ ab' = (ab || gpvIsTargetKey h0 iStar id) := by
    cases hkl : kCache.lookup id <;> rw [hkl] at hkstep
    · obtain ⟨e, -, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hkstep
      rcases Prod.mk.inj heq with ⟨rfl, hst⟩; rcases Prod.mk.inj hst with ⟨h1, rfl⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact ⟨Or.inr rfl, rfl, rfl⟩
    · rw [PMF.mem_support_pure_iff] at hkstep
      rcases Prod.mk.inj hkstep with ⟨rfl, hst⟩; rcases Prod.mk.inj hst with ⟨h1, rfl⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact ⟨Or.inl ⟨rfl, by simp⟩, rfl, rfl⟩
  obtain ⟨hk_case, rfl, rfl⟩ := hres
  have hsub_h : ∀ x, (hCache.lookup x).isSome = true → (h'.lookup x).isSome = true := fun x hx => by
    rcases hg with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hx
    · rw [List.lookup_cons]; cases (x == id) <;> [exact hx; rfl]
  have htar_m : ∀ x, gpvIsTargetKey hCache iStar x = true → gpvIsTargetKey h' iStar x = true :=
    fun x hx => by
      rcases hg with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hx; exact gpvIsTargetKey_mono_cons _ hx]
  have htar_ne : ∀ x, x ≠ id → gpvIsTargetKey h' iStar x = gpvIsTargetKey hCache iStar x :=
    fun x hne => by
      rcases hg with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rfl; exact gpvIsTargetKey_cons_ne hne u iStar]
  refine ⟨hnd', fun x hx => ?_, ⟨fun hab => ?_, fun ⟨x, ht, hk⟩ => ?_⟩⟩
  · rcases hk_case with ⟨rfl, _⟩ | rfl
    · exact hsub_h x (hsub x hx)
    · by_cases hxeq : x = id
      · subst hxeq; rcases hg with ⟨rfl, hlk⟩ | ⟨rfl, _⟩
        · simp [hlk]
        · simp
      · rw [List.lookup_cons, beq_false_of_ne hxeq] at hx; exact hsub_h x (hsub x hx)
  · rcases Bool.or_eq_true_iff.mp hab with hab | htar
    · obtain ⟨x, ht, hk⟩ := hiff.mp hab
      refine ⟨x, htar_m x ht, ?_⟩
      rcases hk_case with ⟨rfl, _⟩ | rfl
      · exact hk
      · rw [List.lookup_cons]; cases (x == id) <;> [exact hk; rfl]
    · refine ⟨id, htar, ?_⟩
      rcases hk_case with ⟨rfl, hs⟩ | rfl
      · exact hs
      · simp
  · by_cases hxeq : x = id
    · subst hxeq; exact Bool.or_eq_true_iff.mpr (Or.inr ht)
    · have hk0 : (kCache.lookup x).isSome = true := by
        rcases hk_case with ⟨rfl, _⟩ | rfl
        · exact hk
        · simpa [List.lookup_cons, beq_false_of_ne hxeq] using hk
      exact Bool.or_eq_true_iff.mpr (Or.inl (hiff.mpr ⟨x, (htar_ne x hxeq) ▸ ht, hk0⟩))

private theorem gpvStage1_mask_eq (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) ((ID × Bool × Bool) × List Bool)) :
    (ProbOracleComp.runWith (gpvGame4PassiveHandler1 hDist kSampler iStar) prog
        (([], []), false)).map gpvAbortMask =
      (ProbOracleComp.runWith (gpvGame4aHandler1 hDist kSampler iStar) prog
        (([], []), false)).map gpvAbortMask := by
  refine gpvRunWith_mask_eq_of_abort _ _ (fun _ => True)
    (fun q ⟨hC, kC⟩ a ⟨h', k'⟩ b' hm => by
      cases q with
      | inl id =>
        obtain ⟨⟨u, h0⟩, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
        cases hkl : kC.lookup id <;> rw [hkl] at hk
        · obtain ⟨e, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
          simpa using (Prod.mk.inj (Prod.mk.inj hp).2).2.symm
        · rw [PMF.mem_support_pure_iff] at hk
          simpa using (Prod.mk.inj (Prod.mk.inj hk).2).2
      | inr id =>
        obtain ⟨⟨u, h0⟩, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
        exact (Prod.mk.inj (Prod.mk.inj hp).2).2.symm)
    (fun q ⟨hC, kC⟩ a ⟨h', k'⟩ b' hm => by
      cases q with
      | inl id =>
        obtain ⟨⟨u, h0⟩, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
        by_cases htar : gpvIsTargetKey h0 iStar id = true
        · simp only [htar, ↓reduceIte, PMF.mem_support_pure_iff] at hk
          exact (Prod.mk.inj (Prod.mk.inj hk).2).2
        · simp only [htar, Bool.false_eq_true, ↓reduceIte] at hk
          cases hkl : kC.lookup id <;> rw [hkl] at hk
          · obtain ⟨e, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
            exact (Prod.mk.inj (Prod.mk.inj hp).2).2.symm
          · rw [PMF.mem_support_pure_iff] at hk
            exact (Prod.mk.inj (Prod.mk.inj hk).2).2
      | inr id =>
        obtain ⟨⟨u, h0⟩, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
        exact (Prod.mk.inj (Prod.mk.inj hp).2).2.symm)
    (fun _ _ _ _ _ _ => trivial)
    (fun q ⟨hC, kC⟩ _ => by
      cases q with
      | inl id =>
        simp only [gpvGame4PassiveHandler1, gpvGame4aHandler1, Bool.false_or, PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨u, h'⟩ _ => ?_
        cases htar : gpvIsTargetKey h' iStar id with
        | true =>
          simp only [↓reduceIte, PMF.pure_map, gpvAbortMask]
          cases kC.lookup id with
          | none => rw [PMF.map_comp]; exact PMF.map_const (kSampler u) none
          | some e => simp [gpvAbortMask]
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      | inr id => simp [gpvGame4PassiveHandler1, gpvGame4aHandler1])
    prog ([], []) trivial

private theorem gpvStage2_mask_eq (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID)
    (st₀ : GPVIBEState n m w ID) (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool) :
    (ProbOracleComp.runWith (gpvGame4PassiveHandler2 hDist kSampler idStar) prog
        (st₀, false)).map gpvAbortMask =
      (ProbOracleComp.runWith (gpvGame4aHandler2 hDist kSampler idStar) prog
        (st₀, false)).map gpvAbortMask := by
  refine gpvRunWith_mask_eq_of_abort _ _ (fun _ => True)
    (fun q ⟨hC, kC⟩ a ⟨h', k'⟩ b' hm => by
      cases q with
      | inl id =>
        obtain ⟨⟨u, h0⟩, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
        cases hkl : kC.lookup id <;> rw [hkl] at hk
        · obtain ⟨e, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
          simpa using (Prod.mk.inj (Prod.mk.inj hp).2).2.symm
        · rw [PMF.mem_support_pure_iff] at hk
          simpa using (Prod.mk.inj (Prod.mk.inj hk).2).2
      | inr id =>
        obtain ⟨⟨u, h0⟩, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
        exact (Prod.mk.inj (Prod.mk.inj hp).2).2.symm)
    (fun q ⟨hC, kC⟩ a ⟨h', k'⟩ b' hm => by
      cases q with
      | inl id =>
        dsimp only [gpvGame4aHandler2] at hm; split_ifs at hm
        · rw [PMF.mem_support_pure_iff] at hm
          exact (Prod.mk.inj (Prod.mk.inj hm).2).2
        · obtain ⟨⟨u, h0⟩, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
          cases hkl : kC.lookup id <;> rw [hkl] at hk
          · obtain ⟨e, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
            exact (Prod.mk.inj (Prod.mk.inj hp).2).2.symm
          · rw [PMF.mem_support_pure_iff] at hk
            exact (Prod.mk.inj (Prod.mk.inj hk).2).2
      | inr id =>
        obtain ⟨⟨u, h0⟩, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
        exact (Prod.mk.inj (Prod.mk.inj hp).2).2.symm)
    (fun _ _ _ _ _ _ => trivial)
    (fun q ⟨hC, kC⟩ _ => by
      cases q with
      | inl id =>
        by_cases hid : id = idStar
        · subst hid
          simp only [gpvGame4PassiveHandler2, gpvGame4aHandler2, ↓reduceIte,
            decide_true, Bool.or_true, PMF.map_bind, PMF.pure_map, gpvAbortMask]
          have hconst : (memoize (fun _ => hDist) id hC).bind (fun p =>
              (match kC.lookup id with
                | some e => PMF.pure (e, ((p.2, kC), true))
                | none => (kSampler p.1).map fun e => (e, ((p.2, (id, e) :: kC), true))).map
                gpvAbortMask) =
              (memoize (fun _ => hDist) id hC).bind fun _ => PMF.pure none := by
            refine PMF.bind_congr_on_support _ _ _ fun ⟨u, h'⟩ _ => ?_
            cases kC.lookup id with
            | none => rw [PMF.map_comp]; exact PMF.map_const (kSampler u) none
            | some e => simp [gpvAbortMask]
          rw [hconst, PMF.bind_const]
        · simp only [gpvGame4PassiveHandler2, gpvGame4aHandler2, hid, ↓reduceIte,
            decide_false, Bool.or_false, PMF.map_bind]; rfl
      | inr id => simp [gpvGame4PassiveHandler2, gpvGame4aHandler2])
    prog st₀ trivial

private theorem gpvStage2_passive_inv (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID)
    (st₀ : GPVIBEState n m w ID) (hnot : (st₀.2.lookup idStar).isSome = false)
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool) {b st' ab'}
    (hm : (b, (st', ab')) ∈ (ProbOracleComp.runWith
      (gpvGame4PassiveHandler2 hDist kSampler idStar) prog (st₀, false)).support) :
    ab' = (st'.2.lookup idStar).isSome :=
  ProbOracleComp.runWith_invariant (gpvGame4PassiveHandler2 hDist kSampler idStar)
    (fun p : GPVIBEState n m w ID × Bool => p.2 = (p.1.2.lookup idStar).isSome)
    (fun q ⟨⟨hC, kC⟩, ab⟩ heq a ⟨⟨h', k'⟩, ab''⟩ hstep => by
      dsimp only at heq
      cases q with
      | inr id =>
        obtain ⟨⟨u, h0⟩, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
        rcases Prod.mk.inj hp with ⟨rfl, hst⟩; rcases Prod.mk.inj hst with ⟨h1, rfl⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact heq
      | inl id =>
        obtain ⟨⟨u, h0⟩, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hstep
        cases hkl : kC.lookup id <;> rw [hkl] at hk
        · obtain ⟨e, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
          rcases Prod.mk.inj hp with ⟨rfl, hst⟩; rcases Prod.mk.inj hst with ⟨h1, rfl⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          by_cases hid : id = idStar
          · subst hid; simp
          · simp [hid, heq, List.lookup_cons, beq_false_of_ne (Ne.symm hid)]
        · rw [PMF.mem_support_pure_iff] at hk
          rcases Prod.mk.inj hk with ⟨rfl, hst⟩; rcases Prod.mk.inj hst with ⟨h1, rfl⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          by_cases hid : id = idStar
          · subst hid; simp [hkl]
          · simp [hid, heq])
    prog (st₀, false) hnot.symm b (st', ab') hm

private theorem gpvStage2_eq_abort (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID)
    (st₀ : GPVIBEState n m w ID) (hnot : (st₀.2.lookup idStar).isSome = false)
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool) :
    (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀).map
        (fun (b, (_, k₂)) => if (k₂.lookup idStar).isSome then false else b) =
      (ProbOracleComp.runWith (gpvGame4aHandler2 hDist kSampler idStar) prog (st₀, false)).map
        (fun (b, (_, ab₂)) => if ab₂ then false else b) := by
  have hproj :
      (ProbOracleComp.runWith (gpvGame4PassiveHandler2 hDist kSampler idStar) prog
        (st₀, false)).map (fun (a, p) => (a, p.1)) =
      ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀ := by
    refine ProbOracleComp.runWith_map_state _ _ Prod.fst
      (fun q (p : GPVIBEState n m w ID × Bool) => ?_) _ _
    rcases p with ⟨⟨hC, kC⟩, b⟩
    cases q with
    | inl id =>
      simp only [gpvGame4PassiveHandler2, gpvIBEHandler, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨u, h'⟩ _ => ?_
      cases kC.lookup id <;> simp [PMF.map_comp, Function.comp_def]
    | inr id => simp [gpvGame4PassiveHandler2, gpvIBEHandler, PMF.map_comp, Function.comp_def]
  have h1 : (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀).map
      (fun (b, (_, k₂)) => if (k₂.lookup idStar).isSome then false else b) =
      ((ProbOracleComp.runWith (gpvGame4PassiveHandler2 hDist kSampler idStar) prog
        (st₀, false)).map gpvAbortMask).map (fun | none => false | some (b, _) => b) := by
    rw [← hproj, PMF.map_comp, PMF.map_comp]
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨b, st', ab'⟩ hm => ?_
    have hab := gpvStage2_passive_inv hDist kSampler idStar st₀ hnot prog hm
    cases ab' <;> simp [gpvAbortMask, ← hab]
  rw [h1, gpvStage2_mask_eq, PMF.map_comp]
  congr 1; funext ⟨b, _, ab₂⟩; cases ab₂ <;> rfl

private theorem gpvStage2_eq_false_of_extracted (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (idStar : ID)
    (st₀ : GPVIBEState n m w ID) (hk₀ : (st₀.2.lookup idStar).isSome = true)
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool) :
    (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀).map
        (fun (b, (_, k₂)) => if (k₂.lookup idStar).isSome then false else b) =
      PMF.pure false := by
  have hmap : (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀).map
      (fun (b, (_, k₂)) => if (k₂.lookup idStar).isSome then false else b) =
      (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog st₀).map
        (Function.const _ false) := by
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨b, h₂, k₂⟩ hm => ?_
    have hk2 : (k₂.lookup idStar).isSome = true :=
      ProbOracleComp.runWith_invariant (gpvIBEHandler hDist kSampler)
        (fun s : GPVIBEState n m w ID => (s.2.lookup idStar).isSome = true)
        (fun q ⟨h0, k0⟩ hs a s' hst => by
          cases q with
          | inl id =>
            obtain ⟨⟨u, h1⟩, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hst
            cases hkl : k0.lookup id <;> rw [hkl] at hk
            · obtain ⟨e, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
              rw [← (Prod.mk.inj (Prod.mk.inj hp).2).2, List.lookup_cons]
              cases (idStar == id) <;> [exact hs; rfl]
            · rw [PMF.mem_support_pure_iff] at hk
              rw [(Prod.mk.inj (Prod.mk.inj hk).2).2]; exact hs
          | inr id =>
            obtain ⟨⟨u, h1⟩, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hst
            rw [← (Prod.mk.inj (Prod.mk.inj hp).2).2]; exact hs)
        prog st₀ hk₀ b (h₂, k₂) hm
    simp [hk2]
  rw [hmap, PMF.map_const]

private theorem gpvGame4Passive_hCache_len_le (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    {α : Type} {prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α}
    (hq : gpvProbQueryBounded prog q_1) {a hC₁ kC₁ ab₁}
    (hm : (a, ((hC₁, kC₁), ab₁)) ∈
      (ProbOracleComp.runWith (gpvGame4PassiveHandler1 hDist kSampler iStar)
        prog (([], []), false)).support) :
    hC₁.length ≤ q_1 := by
  simpa using gpvMeasure_le_of_probQueryBounded (gpvGame4PassiveHandler1 hDist kSampler iStar)
    (fun p => p.1.1.length) (fun q ⟨⟨hC, kC⟩, ab⟩ a ⟨⟨h', k'⟩, ab'⟩ hs => by
      cases q with
      | inl id =>
        obtain ⟨⟨u, h0⟩, hms, hks⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
        have hle := gpvMemoize_length_le hDist id hC hms
        cases hkl : kC.lookup id <;> rw [hkl] at hks
        · obtain ⟨_, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hks
          rw [← (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).1).1]; exact hle
        · rw [PMF.mem_support_pure_iff] at hks
          rw [(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hks).2).1).1]; exact hle
      | inr id =>
        obtain ⟨⟨u, h0⟩, hms, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
        rw [← (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).1).1]
        exact gpvMemoize_length_le hDist id hC hms) hq hm

private theorem gpvGame4_stage1_post_eq_true (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) {idStar m₀ m₁ st hC₁ kC₁}
    (hinv : GPVPassiveInv1 iStar ((hC₁, kC₁), true)) (hlen : hC₁.length ≤ q_1)
    (hslot : gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) :
    ((memoize (fun _ => gpvSyndromeDist D A) idStar hC₁).bind fun (uStar, hC₁') =>
        (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
            (adv.guess st ct) (hC₁', kC₁)).map fun (b, (_, kC₂)) =>
              if (kC₂.lookup idStar).isSome then false else b) = PMF.pure false := by
  let hD := gpvSyndromeDist D A; let kS := gpvCondPre D A
  obtain ⟨id₀, htar₀, hk₀⟩ := hinv.2.2.mp rfl
  have hid_eq : idStar = id₀ := by
    rcases (gpvTargetSlot_eq_iff_isTargetKey hinv.1 hlen iStar idStar).mp hslot with
      ⟨hlt, htar⟩ | ⟨hq1, _⟩
    · unfold gpvIsTargetKey at htar htar₀; rw [dite_eq_left hlt] at htar htar₀
      exact (of_decide_eq_true htar).symm.trans (of_decide_eq_true htar₀)
    · unfold gpvIsTargetKey at htar₀
      by_cases hlt : iStar.val < hC₁.length
      · omega
      · rw [dite_eq_right hlt] at htar₀; cases htar₀
  subst hid_eq
  exact (PMF.bind_congr_on_support _ _ _ fun ⟨_, h'⟩ _ =>
    (PMF.bind_congr_on_support _ _ _ fun ct _ =>
      gpvStage2_eq_false_of_extracted hD kS idStar (h', kC₁) hk₀ (adv.guess st ct)).trans
    (PMF.bind_const _ _)).trans (PMF.bind_const _ _)

private theorem gpvGame4_stage1_post_eq_false (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) {idStar m₀ m₁ st hC₁ kC₁}
    (hinv : GPVPassiveInv1 iStar ((hC₁, kC₁), false)) (hlen : hC₁.length ≤ q_1)
    (hslot : gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) :
    ((memoize (fun _ => gpvSyndromeDist D A) idStar hC₁).bind fun (uStar, hC₁') =>
        (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
            (adv.guess st ct) (hC₁', kC₁)).map fun (b, (_, kC₂)) =>
              if (kC₂.lookup idStar).isSome then false else b) =
      (memoize (fun _ => gpvSyndromeDist D A) idStar hC₁).bind fun (uStar, h1') =>
        (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith
            (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
            (adv.guess st ct) ((h1', kC₁), false)).map fun (b, (_, ab₂)) =>
              if ab₂ then false else b := by
  let hD := gpvSyndromeDist D A; let kS := gpvCondPre D A
  have hk_none : (kC₁.lookup idStar).isSome = false := by
    rcases (gpvTargetSlot_eq_iff_isTargetKey hinv.1 hlen iStar idStar).mp hslot with
      ⟨_, htar⟩ | ⟨_, hnone⟩
    · cases hk1 : (kC₁.lookup idStar).isSome with
      | false => rfl
      | true => exact absurd (hinv.2.2.mpr ⟨idStar, htar, hk1⟩) Bool.noConfusion
    · cases hk1 : (kC₁.lookup idStar).isSome with
      | false => rfl
      | true => exact absurd (hinv.2.1 idStar hk1) (by simp [hnone])
  exact PMF.bind_congr_on_support _ _ _ fun ⟨_, h'⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun ct _ =>
      gpvStage2_eq_abort hD kS idStar (h', kC₁) hk_none (adv.guess st ct)

private theorem gpvGame4_stage1_post_eq (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) {idStar m₀ m₁ st hC₁ kC₁ ab₁}
    (hinv : GPVPassiveInv1 iStar ((hC₁, kC₁), ab₁)) (hlen : hC₁.length ≤ q_1) :
    ((memoize (fun _ => gpvSyndromeDist D A) idStar hC₁).bind fun (uStar, hC₁') =>
        (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
            (adv.guess st ct) (hC₁', kC₁)).map fun (b, (_, kC₂)) =>
              decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) &&
                if (kC₂.lookup idStar).isSome then false else b) =
      match gpvAbortMask (((idStar, m₀, m₁), st), ((hC₁, kC₁), ab₁)) with
      | none => PMF.pure false
      | some (((idS, m0, m1), st'), (h1, k1)) =>
        if !decide (gpvTargetSlot q_1 (h1.map Prod.fst) idS = iStar) then PMF.pure false
        else (memoize (fun _ => gpvSyndromeDist D A) idS h1).bind fun (uStar, h1') =>
          (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m1 else m0))).bind fun ct =>
            (ProbOracleComp.runWith
              (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idS)
              (adv.guess st' ct) ((h1', k1), false)).map fun (b, (_, ab₂)) =>
                if ab₂ then false else b := by
  by_cases hslot : gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar
  · cases ab₁ with
    | true =>
      simp only [gpvAbortMask, hslot, decide_true, Bool.true_and]
      exact gpvGame4_stage1_post_eq_true D adv bit A iStar hinv hlen hslot
    | false =>
      simp only [gpvAbortMask, hslot, decide_true, Bool.true_and, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      exact gpvGame4_stage1_post_eq_false D adv bit A iStar hinv hlen hslot
  · have hf : decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) = false :=
      decide_eq_false hslot
    have hfalse : ∀ (p : (Fin n → ZMod (2 ^ w)) × List (ID × (Fin n → ZMod (2 ^ w)))) ct,
        (ProbOracleComp.runWith (gpvIBEHandler (gpvSyndromeDist D A) (gpvCondPre D A))
          (adv.guess st ct) (p.2, kC₁)).map
            (fun (b, (_, kC₂)) => false && if (kC₂.lookup idStar).isSome then false else b) =
        PMF.pure false := fun _ _ => by
      simp only [Bool.false_and]; exact PMF.map_const _ false
    cases ab₁ <;>
      (simp only [gpvAbortMask, hf, Bool.not_false, ↓reduceIte]
       exact (PMF.bind_congr_on_support _ _ _ fun p _ =>
         (PMF.bind_congr_on_support _ _ _ fun ct _ => hfalse p ct).trans
         (PMF.bind_const _ _)).trans (PMF.bind_const _ _))

/-- Exact equivalence between Game 4 and active-abort Game 4a. -/
theorem gpvIBE_game4_eq_game4a (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2) (bit : Bool) :
    gpvIBEGame4 D η q_1 adv bit = gpvIBEGame4a D η q_1 adv bit := by
  unfold gpvIBEGame4 gpvIBEGame4a
  refine PMF.bind_congr_on_support _ _ _ fun A _ =>
    PMF.bind_congr_on_support _ _ _ fun iStar _ => ?_
  let hD := gpvSyndromeDist D A; let kS := gpvCondPre D A
  have hproj1 :
      (ProbOracleComp.runWith (gpvGame4PassiveHandler1 hD kS iStar) (adv.choose A)
        (([], []), false)).map (fun (a, p) => (a, p.1)) =
      ProbOracleComp.runWith (gpvIBEHandler hD kS) (adv.choose A) ([], []) := by
    refine ProbOracleComp.runWith_map_state _ _ Prod.fst
      (fun q (p : GPVIBEState n m w ID × Bool) => ?_) _ _
    rcases p with ⟨⟨hC, kC⟩, b⟩
    cases q with
    | inl id =>
      simp only [gpvGame4PassiveHandler1, gpvIBEHandler, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨u, h'⟩ _ => ?_
      cases kC.lookup id <;> simp [PMF.map_comp, Function.comp_def]
    | inr id => simp [gpvGame4PassiveHandler1, gpvIBEHandler, PMF.map_comp, Function.comp_def]
  let post : Option (((ID × Bool × Bool) × List Bool) × GPVIBEState n m w ID) → PMF Bool
    | none => PMF.pure false
    | some (((idS, m0, m1), st), (h1, k1)) =>
      if !decide (gpvTargetSlot q_1 (h1.map Prod.fst) idS = iStar) then PMF.pure false
      else (memoize (fun _ => hD) idS h1).bind fun (uStar, h1') =>
        (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m1 else m0))).bind fun ct =>
          (ProbOracleComp.runWith (gpvGame4aHandler2 hD kS idS)
            (adv.guess st ct) ((h1', k1), false)).map fun (b, (_, ab₂)) =>
              if ab₂ then false else b
  have hL :
      (ProbOracleComp.runWith (gpvIBEHandler hD kS) (adv.choose A) ([], [])).bind
        (fun (((idStar, m₀, m₁), st), (hC₁, kC₁)) =>
          (memoize (fun _ => hD) idStar hC₁).bind fun (uStar, hC₁') =>
            (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m₁ else m₀))).bind fun ct =>
              (ProbOracleComp.runWith (gpvIBEHandler hD kS) (adv.guess st ct) (hC₁', kC₁)).map
                fun (b, (_, kC₂)) => decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar) &&
                  if (kC₂.lookup idStar).isSome then false else b) =
      ((ProbOracleComp.runWith (gpvGame4PassiveHandler1 hD kS iStar) (adv.choose A)
        (([], []), false)).map gpvAbortMask).bind post := by
    rw [← hproj1, PMF.bind_map, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨idStar, m₀, m₁⟩, st⟩, ⟨hC₁, kC₁⟩, ab₁⟩ hm => ?_
    have hinv := ProbOracleComp.runWith_invariant (gpvGame4PassiveHandler1 hD kS iStar)
      (GPVPassiveInv1 iStar) (fun q p hp a p' hs => by
        cases q with
        | inl id => exact gpvPassiveInv1_preserve_inl hD kS iStar id p hp a p' hs
        | inr id => exact gpvPassiveInv1_preserve_inr hD kS iStar id p hp a p' hs)
      (adv.choose A) (([], []), false)
      ⟨List.nodup_nil, fun _ h => by simp at h, ⟨fun h => Bool.noConfusion h, fun ⟨_, ht, _⟩ => by
        simp [gpvIsTargetKey] at ht⟩⟩ _ _ hm
    have hlen := gpvGame4Passive_hCache_len_le hD kS iStar (hq.1 A) hm
    exact gpvGame4_stage1_post_eq D adv bit A iStar hinv hlen
  rw [hL, gpvStage1_mask_eq, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨idStar, m₀, m₁⟩, st⟩, ⟨hC₁, kC₁⟩, ab₁⟩ _ => ?_
  cases ab₁ <;> simp only [Function.comp_def, gpvAbortMask, post, Bool.true_or, Bool.false_or,
    ↓reduceIte, hD, kS]

private noncomputable def gpvRelatePreSlot (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) :
    GPVIBEState n m w ID × Bool → PMF ((Fin n → ZMod (2 ^ w)) × (GPVIBEState n m w ID × Bool))
  | ((hCache, kCache), ab) =>
    if h : iStar.val < hCache.length then
      PMF.pure ((hCache.reverse[iStar.val]'(by simpa using h)).2, ((hCache, kCache), ab))
    else
      hDist.map fun uSlot => (uSlot, ((hCache, kCache), ab))

omit [DecidableEq ID] in
private theorem gpvRelatePreSlot_cons_ne (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) (hC : List (ID × (Fin n → ZMod (2 ^ w))))
    (kC k' : List (ID × (Fin m → ℤ))) (ab ab' : Bool) (id : ID) (u : Fin n → ZMod (2 ^ w))
    (hne : hC.length ≠ iStar.val) :
    gpvRelatePreSlot hDist iStar (((id, u) :: hC, k'), ab') =
      (gpvRelatePreSlot hDist iStar ((hC, kC), ab)).map
        fun (uSlot, _) => (uSlot, (((id, u) :: hC, k'), ab')) := by
  unfold gpvRelatePreSlot; dsimp only
  by_cases hlt : iStar.val < hC.length
  · have hlt' : iStar.val < ((id, u) :: hC).length := Nat.lt_succ_of_lt hlt
    rw [dite_eq_left hlt', dite_eq_left hlt, PMF.pure_map]
    have hget : (((id, u) :: hC).reverse[iStar.val]'(by simpa using hlt')) =
        hC.reverse[iStar.val]'(by simpa using hlt) := by
      simp only [List.reverse_cons]; exact List.getElem_append_left (by simpa using hlt)
    rw [hget]
  · have hnot' : ¬(iStar.val < ((id, u) :: hC).length) := by simp; omega
    rw [dite_eq_right hnot', dite_eq_right hlt, PMF.map_comp]; rfl

private theorem gpvGame4a_nodup_step (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (q : ID ⊕ ID) (st : GPVIBEState n m w ID × Bool) (hnd : (st.1.1.map Prod.fst).Nodup)
    (a : GPVIBEOracleSpec n m w ID q) (st' : GPVIBEState n m w ID × Bool)
    (hm : (a, st') ∈ (gpvGame4aHandler1 hDist kSampler iStar q st).support) :
    (st'.1.1.map Prod.fst).Nodup ∧ st'.1.1.length ≤ st.1.1.length + 1 := by
  rcases st with ⟨⟨hC, kC⟩, ab⟩; rcases st' with ⟨⟨h', k'⟩, ab'⟩
  cases q with
  | inl id =>
    obtain ⟨⟨u, h0⟩, hms, hks⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
    obtain ⟨-, hnd', hle⟩ := gpvMemoize_step hDist id hnd hms
    by_cases htar : gpvIsTargetKey h0 iStar id = true
    · simp only [htar, ↓reduceIte, PMF.mem_support_pure_iff] at hks
      rw [(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hks).2).1).1]; exact ⟨hnd', hle⟩
    · simp only [htar, Bool.false_eq_true, ↓reduceIte] at hks
      cases hkl : kC.lookup id <;> rw [hkl] at hks
      · obtain ⟨_, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hks
        rw [← (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).1).1]; exact ⟨hnd', hle⟩
      · rw [PMF.mem_support_pure_iff] at hks
        rw [(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hks).2).1).1]; exact ⟨hnd', hle⟩
  | inr id =>
    obtain ⟨⟨u, h0⟩, hms, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    rw [← (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).1).1]
    exact (gpvMemoize_step hDist id hnd hms).2

private theorem gpvGame4a_step_preSlot_inr (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ)))
    (ab : Bool) :
    (gpvGame4aHandler1 hDist kSampler iStar (.inr id) ((hC, kC), ab)).bind
        (fun (a, st') => (gpvRelatePreSlot hDist iStar st').map (a, ·)) =
      (gpvRelatePreSlot hDist iStar ((hC, kC), ab)).bind fun (uSlot, st) =>
        (gpvGame4bHandler1 hDist kSampler uSlot iStar (.inr id) st).map
          fun (a, st') => (a, (uSlot, st')) := by
  cases hlk : hC.lookup id with
  | some u =>
    simp only [gpvGame4aHandler1, gpvGame4bHandler1, memoize_of_some _ _ _ _ hlk,
      PMF.monad_pure_eq_pure, PMF.pure_map, PMF.pure_bind]
    unfold gpvRelatePreSlot; dsimp only
    by_cases hlt : iStar.val < hC.length
    · rw [dite_eq_left hlt]; simp [hlk]
    · rw [dite_eq_right hlt]; simp [hlk, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  | none =>
    simp only [gpvGame4aHandler1, gpvGame4bHandler1, memoize_of_none _ _ _ hlk,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind]
    by_cases heq : hC.length = iStar.val
    · have hnot : ¬(iStar.val < hC.length) := by omega
      unfold gpvRelatePreSlot; dsimp only
      rw [dite_eq_right hnot, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun u _ => ?_
      simp only [hlk, heq, ↓reduceIte, PMF.pure_map, Function.comp_def]
      rw [dite_eq_left (by simp [← heq]), PMF.pure_map]
      have hget : (((id, u) :: hC).reverse[iStar.val]'(by simp [← heq])).2 = u := by
        simp [List.reverse_cons, ← heq]
      rw [hget]
    · simp_rw [gpvRelatePreSlot_cons_ne hDist iStar hC kC kC ab ab id _ heq]
      unfold gpvRelatePreSlot; dsimp only
      by_cases hlt : iStar.val < hC.length
      · rw [dite_eq_left hlt]; simp [hlk, heq, PMF.map, Function.comp_def]
      · rw [dite_eq_right hlt]
        simp only [hlk, heq, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        exact PMF.bind_comm _ _ _

private theorem gpvGame4a_step_preSlot_inl_some (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ)))
    (ab : Bool) {u} (hlk : hC.lookup id = some u) :
    (gpvGame4aHandler1 hDist kSampler iStar (.inl id) ((hC, kC), ab)).bind
        (fun (a, st') => (gpvRelatePreSlot hDist iStar st').map (a, ·)) =
      (gpvRelatePreSlot hDist iStar ((hC, kC), ab)).bind fun (uSlot, st) =>
        (gpvGame4bHandler1 hDist kSampler uSlot iStar (.inl id) st).map
          fun (a, st') => (a, (uSlot, st')) := by
  simp only [gpvGame4aHandler1, gpvGame4bHandler1, memoize_of_some _ _ _ _ hlk,
    PMF.monad_pure_eq_pure, PMF.pure_bind]
  by_cases htar : gpvIsTargetKey hC iStar id = true
  · unfold gpvRelatePreSlot; dsimp only
    by_cases hlt : iStar.val < hC.length
    · simp [dite_eq_left hlt, hlk, htar]
    · simp [dite_eq_right hlt, hlk, htar, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  · cases hkl : kC.lookup id with
    | some e =>
      unfold gpvRelatePreSlot; dsimp only
      by_cases hlt : iStar.val < hC.length
      · simp [dite_eq_left hlt, hlk, htar, hkl]
      · simp [dite_eq_right hlt, hlk, htar, hkl, PMF.map, PMF.bind_bind, PMF.pure_bind,
          Function.comp_def]
    | none =>
      simp only [htar, Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def]
      unfold gpvRelatePreSlot; dsimp only
      by_cases hlt : iStar.val < hC.length
      · simp [dite_eq_left hlt, hlk, htar, hkl, PMF.map, Function.comp_def]
      · simp only [dite_eq_right hlt, hlk, htar, hkl, Bool.false_eq_true, ↓reduceIte, PMF.map,
          PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        exact PMF.bind_comm _ _ _

private theorem gpvGame4a_step_preSlot_inl_none (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ)))
    (ab : Bool) (hlk : hC.lookup id = none) :
    (gpvGame4aHandler1 hDist kSampler iStar (.inl id) ((hC, kC), ab)).bind
        (fun (a, st') => (gpvRelatePreSlot hDist iStar st').map (a, ·)) =
      (gpvRelatePreSlot hDist iStar ((hC, kC), ab)).bind fun (uSlot, st) =>
        (gpvGame4bHandler1 hDist kSampler uSlot iStar (.inl id) st).map
          fun (a, st') => (a, (uSlot, st')) := by
  simp only [gpvGame4aHandler1, gpvGame4bHandler1, memoize_of_none _ _ _ hlk,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  by_cases heq : hC.length = iStar.val
  · have hnot : ¬(iStar.val < hC.length) := by omega
    unfold gpvRelatePreSlot; dsimp only
    rw [dite_eq_right hnot, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun u _ => ?_
    simp only [hlk, heq, gpvIsTargetKey_cons_self hlk u iStar, decide_true, ↓reduceIte,
      PMF.pure_bind, PMF.pure_map, Function.comp_def]
    rw [dite_eq_left (by simp [← heq]), PMF.pure_map]
    have hget : (((id, u) :: hC).reverse[iStar.val]'(by simp [← heq])).2 = u := by
      simp [List.reverse_cons, ← heq]
    rw [hget]
  · have htar_f (u) : gpvIsTargetKey ((id, u) :: hC) iStar id = false := by
      rw [gpvIsTargetKey_cons_self hlk u iStar]; exact decide_eq_false heq
    simp_rw [htar_f]
    cases hkl : kC.lookup id with
    | some e =>
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      simp_rw [gpvRelatePreSlot_cons_ne hDist iStar hC kC kC ab ab id _ heq]
      unfold gpvRelatePreSlot; dsimp only
      by_cases hlt : iStar.val < hC.length
      · rw [dite_eq_left hlt]; simp [hlk, heq, hkl, PMF.map, Function.comp_def]
      · rw [dite_eq_right hlt]
        simp only [hlk, heq, hkl, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
          Function.comp_def]
        exact PMF.bind_comm _ _ _
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def]
      have hstep_u (u) :
          (kSampler u).bind (fun e =>
            (gpvRelatePreSlot hDist iStar (((id, u) :: hC, (id, e) :: kC), ab)).map (e, ·)) =
          (gpvRelatePreSlot hDist iStar ((hC, kC), ab)).bind fun (uSlot, _) =>
            (kSampler u).map fun e => (e, (uSlot, (((id, u) :: hC, (id, e) :: kC), ab))) := by
        simp_rw [gpvRelatePreSlot_cons_ne hDist iStar hC kC ((id, _) :: kC) ab ab id u heq]
        simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
        exact PMF.bind_comm _ _ _
      simp_rw [hstep_u]; rw [PMF.bind_comm]
      unfold gpvRelatePreSlot; dsimp only
      by_cases hlt : iStar.val < hC.length
      · rw [dite_eq_left hlt]
        simp [hlk, heq, hkl, PMF.pure_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]
      · rw [dite_eq_right hlt]
        simp [hlk, heq, hkl, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]

private theorem gpvGame4a_step_preSlot_inl (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ)))
    (ab : Bool) :
    (gpvGame4aHandler1 hDist kSampler iStar (.inl id) ((hC, kC), ab)).bind
        (fun (a, st') => (gpvRelatePreSlot hDist iStar st').map (a, ·)) =
      (gpvRelatePreSlot hDist iStar ((hC, kC), ab)).bind fun (uSlot, st) =>
        (gpvGame4bHandler1 hDist kSampler uSlot iStar (.inl id) st).map
          fun (a, st') => (a, (uSlot, st')) := by
  cases hlk : hC.lookup id with
  | some u => exact gpvGame4a_step_preSlot_inl_some hDist kSampler iStar id hC kC ab hlk
  | none => exact gpvGame4a_step_preSlot_inl_none hDist kSampler iStar id hC kC ab hlk

private theorem gpvGame4a_simulates_preSlot (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) ((ID × Bool × Bool) × List Bool)) :
    (ProbOracleComp.runWith (gpvGame4aHandler1 hDist kSampler iStar) prog (([], []), false)).bind
        (fun (a, st') => (gpvRelatePreSlot hDist iStar st').map (a, ·)) =
      hDist.bind fun uSlot =>
        (ProbOracleComp.runWith (gpvGame4bHandler1 hDist kSampler uSlot iStar) prog
          (([], []), false)).map (fun (a, st') => (a, (uSlot, st'))) := by
  let h4b : (q : ID ⊕ ID) →
      StateT ((Fin n → ZMod (2 ^ w)) × (GPVIBEState n m w ID × Bool)) PMF
        (GPVIBEOracleSpec n m w ID q) :=
    fun q (uSlot, st) => (gpvGame4bHandler1 hDist kSampler uSlot iStar q st).map
      fun (a, st') => (a, (uSlot, st'))
  have hsim := ProbOracleComp.runWith_simulation_of_invariant
    (gpvGame4aHandler1 hDist kSampler iStar) h4b (gpvRelatePreSlot hDist iStar)
    (fun st => (st.1.1.map Prod.fst).Nodup)
    (fun q st hnd a st' hm => (gpvGame4a_nodup_step hDist kSampler iStar q st hnd a st' hm).1)
    (fun q ⟨⟨hC, kC⟩, ab⟩ _ => by
      cases q with
      | inr id => exact gpvGame4a_step_preSlot_inr hDist kSampler iStar id hC kC ab
      | inl id => exact gpvGame4a_step_preSlot_inl hDist kSampler iStar id hC kC ab)
    prog (([], []), false) List.nodup_nil
  have hinit : gpvRelatePreSlot hDist iStar ((([], []) : GPVIBEState n m w ID), false) =
      hDist.map fun uSlot => (uSlot, ((([], []) : GPVIBEState n m w ID), false)) := by
    simp [gpvRelatePreSlot]
  have hrhs (uSlot : Fin n → ZMod (2 ^ w)) :
      ProbOracleComp.runWith h4b prog (uSlot, (([], []), false)) =
      (ProbOracleComp.runWith (gpvGame4bHandler1 hDist kSampler uSlot iStar) prog
        (([], []), false)).map (fun (a, st') => (a, (uSlot, st'))) :=
    (ProbOracleComp.runWith_map_state _ h4b (fun st => (uSlot, st)) (fun _ _ => rfl) prog _).symm
  rw [hsim, hinit, PMF.bind_map]
  exact PMF.bind_congr_on_support _ _ _ fun uSlot _ => hrhs uSlot

private theorem gpvGame4a_hCache_len_le (hDist : PMF (Fin n → ZMod (2 ^ w)))
    (kSampler : (Fin n → ZMod (2 ^ w)) → PMF (Fin m → ℤ)) (iStar : Fin (q_1 + 1))
    {α : Type} {prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α}
    (hq : gpvProbQueryBounded prog q_1) {a hC₁ kC₁ ab₁}
    (hm : (a, ((hC₁, kC₁), ab₁)) ∈
      (ProbOracleComp.runWith (gpvGame4aHandler1 hDist kSampler iStar)
        prog (([], []), false)).support) :
    hC₁.length ≤ q_1 := by
  simpa using gpvMeasure_le_of_probQueryBounded (gpvGame4aHandler1 hDist kSampler iStar)
    (fun p => p.1.1.length) (fun q ⟨⟨hC, kC⟩, ab⟩ a ⟨⟨h', k'⟩, ab'⟩ hs => by
      cases q with
      | inl id =>
        obtain ⟨⟨u, h0⟩, hms, hks⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
        have hle := gpvMemoize_length_le hDist id hC hms
        by_cases htar : gpvIsTargetKey h0 iStar id = true
        · simp only [htar, ↓reduceIte, PMF.mem_support_pure_iff] at hks
          rw [(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hks).2).1).1]; exact hle
        · simp only [htar, Bool.false_eq_true, ↓reduceIte] at hks
          cases hkl : kC.lookup id <;> rw [hkl] at hks
          · obtain ⟨_, -, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hks
            rw [← (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).1).1]; exact hle
          · rw [PMF.mem_support_pure_iff] at hks
            rw [(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hks).2).1).1]; exact hle
      | inr id =>
        obtain ⟨⟨u, h0⟩, hms, hp⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
        rw [← (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hp).2).1).1]
        exact gpvMemoize_length_le hDist id hC hms) hq hm

private theorem gpvIBE_game4a_eq_preSlot_live (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (iStar : Fin (q_1 + 1)) {idStar m₀ m₁ st hC₁ kC₁ ab₁}
    (hnd : (hC₁.map Prod.fst).Nodup) (hlen : hC₁.length ≤ q_1)
    (hab : ¬(ab₁ || !decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)) = true) :
    ((memoize (fun _ => gpvSyndromeDist D A) idStar hC₁).bind fun (uStar, hC₁') =>
        (ProbComp.eval (DualRegev.encrypt η (A, uStar) (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith
            (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
            (adv.guess st ct) ((hC₁', kC₁), false)).map fun (b, (_, ab₂)) =>
              if ab₂ then false else b) =
      (gpvRelatePreSlot (gpvSyndromeDist D A) iStar ((hC₁, kC₁), ab₁)).bind fun p =>
        let h1' := match p.2.1.1.lookup idStar with
          | some _ => p.2.1.1 | none => (idStar, p.1) :: p.2.1.1
        (ProbComp.eval (DualRegev.encrypt η (A, p.1) (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith
            (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
            (adv.guess st ct) ((h1', p.2.1.2), false)).map fun (b, (_, ab₂)) =>
              if ab₂ then false else b := by
  have hslot : gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar := by
    cases h : decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)
    · simp [h] at hab
    · exact of_decide_eq_true h
  rcases (gpvTargetSlot_eq_iff_isTargetKey hnd hlen iStar idStar).mp hslot with
    ⟨hlt, htar⟩ | ⟨hq1, hnone⟩
  · have hid : (hC₁.reverse[iStar.val]'(by simpa using hlt)).1 = idStar := by
      unfold gpvIsTargetKey at htar; rw [dite_eq_left hlt] at htar; exact of_decide_eq_true htar
    have hpair_mem : (idStar, (hC₁.reverse[iStar.val]'(by simpa using hlt)).2) ∈ hC₁ := by
      have hm' := List.mem_reverse.mp (List.getElem_mem (by simpa using hlt)); rwa [← hid]
    have hlook := gpvLookup_eq_some_of_mem_nodup hnd hpair_mem
    unfold gpvRelatePreSlot; dsimp only
    rw [dite_eq_left hlt, PMF.pure_bind]
    simp only [memoize_of_some _ _ _ _ hlook, PMF.monad_pure_eq_pure, PMF.pure_bind, hlook]
  · have hnot : ¬(iStar.val < hC₁.length) := by omega
    unfold gpvRelatePreSlot; dsimp only
    rw [dite_eq_right hnot, PMF.bind_map]
    simp only [Function.comp_def, memoize_of_none _ _ _ hnone, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, hnone]

/-- Exact equivalence between active-abort Game 4a and pre-sampled `gpvIBEGamePreSlot`. -/
theorem gpvIBE_game4a_eq_preSlot (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2) (bit : Bool) :
    gpvIBEGame4a D η q_1 adv bit = gpvIBEGamePreSlot D η q_1 (gpvSyndromeDist D) adv bit := by
  unfold gpvIBEGame4a gpvIBEGamePreSlot
  refine PMF.bind_congr_on_support _ _ _ fun A _ => ?_
  rw [PMF.bind_comm (gpvSyndromeDist D A) (PMF.uniformOfFintype (Fin (q_1 + 1)))]
  refine PMF.bind_congr_on_support _ _ _ fun iStar _ => ?_
  let hD := gpvSyndromeDist D A; let kS := gpvCondPre D A
  let cont : (((ID × Bool × Bool) × List Bool) × ((Fin n → ZMod (2 ^ w)) ×
      (GPVIBEState n m w ID × Bool))) → PMF Bool
    | (((idS, m0, m1), st), (uSlot, ((h1, k1), ab₁))) =>
      if ab₁ || !decide (gpvTargetSlot q_1 (h1.map Prod.fst) idS = iStar) then PMF.pure false
      else
        let h1' := match h1.lookup idS with | some _ => h1 | none => (idS, uSlot) :: h1
        (ProbComp.eval (DualRegev.encrypt η (A, uSlot) (if bit then m1 else m0))).bind fun ct =>
          (ProbOracleComp.runWith (gpvGame4aHandler2 hD kS idS) (adv.guess st ct)
            ((h1', k1), false)).map fun (b, (_, ab₂)) => if ab₂ then false else b
  have hR :
      hD.bind (fun uSlot =>
        (ProbOracleComp.runWith (gpvGame4bHandler1 hD kS uSlot iStar) (adv.choose A)
          (([], []), false)).bind fun x => cont (x.1, (uSlot, x.2))) =
      (hD.bind fun uSlot =>
        (ProbOracleComp.runWith (gpvGame4bHandler1 hD kS uSlot iStar) (adv.choose A)
          (([], []), false)).map fun (a, st') => (a, (uSlot, st'))).bind cont := by
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  change _ = hD.bind fun uSlot =>
    (ProbOracleComp.runWith (gpvGame4bHandler1 hD kS uSlot iStar) (adv.choose A)
      (([], []), false)).bind fun x => cont (x.1, (uSlot, x.2))
  rw [hR, ← gpvGame4a_simulates_preSlot hD kS iStar (adv.choose A), PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨idStar, m₀, m₁⟩, st⟩, ⟨hC₁, kC₁⟩, ab₁⟩ hm => ?_
  rw [PMF.bind_map]
  by_cases hab : (ab₁ || !decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)) = true
  · unfold gpvRelatePreSlot; dsimp only
    by_cases hlt : iStar.val < hC₁.length
    · rw [dite_eq_left hlt]; simp only [cont, hab, ↓reduceIte, Function.comp_def, PMF.pure_bind]
    · rw [dite_eq_right hlt]
      simp only [cont, hab, ↓reduceIte, Function.comp_def, PMF.bind_map, PMF.bind_const]
  · have hnd : (hC₁.map Prod.fst).Nodup :=
      ProbOracleComp.runWith_invariant (gpvGame4aHandler1 hD kS iStar)
        (fun st => (st.1.1.map Prod.fst).Nodup)
        (fun q st hnd0 a st' hs => (gpvGame4a_nodup_step hD kS iStar q st hnd0 a st' hs).1)
        (adv.choose A) (([], []), false) List.nodup_nil _ _ hm
    have hlen := gpvGame4a_hCache_len_le hD kS iStar (hq.1 A) hm
    dsimp only; rw [ite_eq_right hab]
    have hR2 : (gpvRelatePreSlot hD iStar ((hC₁, kC₁), ab₁)).bind
        (fun p => cont (((idStar, m₀, m₁), st), p)) =
        (gpvRelatePreSlot hD iStar ((hC₁, kC₁), ab₁)).bind fun p =>
          let h1' := match p.2.1.1.lookup idStar with
            | some _ => p.2.1.1 | none => (idStar, p.1) :: p.2.1.1
          (ProbComp.eval (DualRegev.encrypt η (A, p.1) (if bit then m₁ else m₀))).bind fun ct =>
            (ProbOracleComp.runWith (gpvGame4aHandler2 hD kS idStar) (adv.guess st ct)
              ((h1', p.2.1.2), false)).map fun (b, (_, ab₂)) => if ab₂ then false else b :=
      PMF.bind_congr_on_support _ _ _ fun ⟨u, st'⟩ hp => by
        have hst_eq : st' = ((hC₁, kC₁), ab₁) := by
          unfold gpvRelatePreSlot at hp; dsimp only at hp; split_ifs at hp
          · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hp)).2
          · obtain ⟨_, -, h⟩ := (PMF.mem_support_map_iff _ _ _).mp hp; exact (Prod.mk.inj h.symm).2
        subst hst_eq; simp only [cont, hab, Bool.false_eq_true, ↓reduceIte]
    simpa only [Function.comp_def, hR2] using
      gpvIBE_game4a_eq_preSlot_live D adv bit A iStar hnd hlen hab

end Hops4PreSlot

end PaperLib.InformationTheory.Cryptography.LatticeTrapdoor
