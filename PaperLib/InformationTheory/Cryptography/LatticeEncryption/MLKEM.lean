/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module

public import PaperLib.InformationTheory.Cryptography.LatticeEncryption.MLKEM.Failure
public import PaperLib.InformationTheory.Cryptography.LatticeEncryption.MLKEM.FOTransform
public import PaperLib.InformationTheory.Cryptography.LatticeEncryption.MLKEM.WordOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ML-KEM (FIPS 203): K-PKE Failure Bounds and ROM IND-CCA2 Security

This hub module completes and re-exports the full security pipeline for ML-KEM ([NISTFIPS203],
[AvanziEtAl2021], [HofheinzHoevelmannsKiltz2017]):

1. **K-PKE IND-CPA & `δ`-correctness** (`MLKEM.Failure`): `mlkem_kpke_indcpa_of_moduleLWE`,
   `mlkem_kpke_deltaCorrect_le`, `mlkem_word_kpke_deltaCorrect_le`,
   `mlkem_family_deltaCorrect_negligible`.
2. **Concrete `MLKEMTransform` ROM IND-CCA2** (`MLKEM.FOTransform`):
   `mlkemTransform_indCcaRomAdvantage_le`, `mlkem_concrete_indcca2_le`.
3. **Word-level simulation & asymptotic `MLKEMTransform` ROM IND-CCA2** (`MLKEM.WordOracle` +
   this hub): `mlkem_rom_indcca2_of_indCPA`, `mlkem_rom_indcca2_of_moduleLWE`.
4. **Non-vacuity witnesses**: `mlkem_standard_indcca2_le` (`mlkem512`, `mlkem768`, `mlkem1024`)
   and `toyZeroFailParams` (`δ = 0`).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.LatticeEncryption

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM
open scoped ENNReal NNReal Matrix

section AsymptoticMLKEMCCA

private noncomputable def mlkemToFoLazyHandlerGen {PK SK M R Hk Z CT K : Type}
    [DecidableEq Hk] [DecidableEq M] [DecidableEq Z] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK) (dk : ImplicitSK PK SK M) (cStar : CT)
    (q : MLKEMROQuery M Hk Z CT) :
    StateT (MLKEMROCache M R Hk Z CT K × ROCache M R CT K) ProbComp (MLKEMROResp R K q)
  | st => match q with
    | .G (m, h) =>
      if h = H pk then do
        let (r, ro1) ← S.romHandler (S.notBotDecaps dk) cStar (.G m) st.2
        let (k, ro2) ← S.romHandler (S.notBotDecaps dk) cStar
          (.H (false, m, S.pke.encDet pk m r)) ro1
        return ((k, r), (st.1, ro2))
      else do
        let (kr, g') ← (Cslib.memoize (fun _ => Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins)
          (m, h)).run st.1.gCache
        return (kr, ({ st.1 with gCache := g' }, st.2))
    | .J x => do
      let (k, j') ← (Cslib.memoize (fun _ => S.sampleKey) x).run st.1.jCache
      return (k, ({ st.1 with jCache := j' }, st.2))
    | .decaps c => do
      let (k, ro') ← S.romHandler (S.notBotDecaps dk) cStar (.decaps c) st.2
      return (k, (st.1, ro'))

private noncomputable def mlkemToFoLazyHandler (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ)
    (n : ℕ) (H_typed : List Bool → BitString (hkLen n)) (pk : List Bool)
    (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (cStar : P.Ciphertext n) :
    (q : MLKEMROQuery (BitString (P.msgLen n)) (BitString (hkLen n))
      (BitString (seedLen n)) (P.Ciphertext n)) →
    StateT (MLKEMROCache (BitString (P.msgLen n)) (BitString (P.coinLen n))
      (BitString (hkLen n)) (BitString (seedLen n)) (P.Ciphertext n) (BitString (keyLen n)) ×
      ROCache (BitString (P.msgLen n)) (BitString (P.coinLen n)) (P.Ciphertext n)
        (BitString (keyLen n))) ProbComp
      (MLKEMROResp (BitString (P.coinLen n)) (BitString (keyLen n)) q) :=
  mlkemToFoLazyHandlerGen (P.finiteScheme keyLen n) H_typed pk dk cStar

private theorem roWordOracle_G (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ) (w : List Bool) :
    P.roWordOracle keyLen n (.G, w) =
      if w.length = P.msgLen n then
        roHashG (CT := List Bool) (K := List Bool) (BitString.sampleList (P.coinLen n)) w
      else pure [] := by
  funext st
  by_cases h : w.length = P.msgLen n
  · simp only [WordPKE.roWordOracle, h, ↓reduceIte]
  · simp only [WordPKE.roWordOracle, h, ↓reduceIte]; rfl

private theorem roWordOracle_H (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ) (w : List Bool) :
    P.roWordOracle keyLen n (.H, w) =
      if P.isHQuery n w then
        roHashH (M := List Bool) (R := List Bool) (BitString.sampleList (keyLen n))
          (hQueryDecoder.decode w)
      else pure [] := by
  funext st
  by_cases h : P.isHQuery n w = true
  · simp only [WordPKE.roWordOracle, h, ↓reduceIte]
  · simp only [WordPKE.roWordOracle, h, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem represents_mlkemToFoWordComposed (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (hdk : dk.pk = pk)
    (hHpk : (H n pk).length = hkLen n) (cStar : P.Ciphertext n) (kStar : BitString (keyLen n))
    (op : MLKEMWordOp) (w : List Bool) :
    let ch := Encryption.encKEMChallenge (pk, List.ofFn kStar, cStar.val)
    let dkWord : ImplicitSK (List Bool) (List Bool) (List Bool) :=
      ⟨dk.sk, dk.pk, List.ofFn dk.fallback⟩
    MLKEMRepresents (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (foCacheRep P keyLen n)) id
      (OracleComp.interpret (mlkemToFoLazyHandler P hkLen seedLen keyLen n
          (fun p => BitString.ofList _ (H n p)) pk dk cStar)
        (mlkemTypedQuery P hkLen seedLen keyLen n op w))
      (fun st => do
        let res ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val))
          (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch) (op, w) st.1)).run st.2
        return (res.1.1, (res.1.2, res.2))) := by
  intro ch dkWord
  have hpkDec : (mlkemChallengeDecoder.decode ch).1 = pk := by
    simp only [ch, mlkemChallengeDecoder, Encryption.encKEMChallenge]
    exact congrArg Prod.fst (mlkemChallengeDecoder.decode_enc (pk, List.ofFn kStar, cStar.val))
  have hH_eq : List.ofFn (BitString.ofList (hkLen n) (H n pk)) = H n pk :=
    BitString.ofFn_ofList hHpk
  have liftRO {α : Type}
      (x' : StateT (ROCache (BitString (P.msgLen n)) (BitString (P.coinLen n)) (P.Ciphertext n)
        (BitString (keyLen n))) ProbComp α)
      (x : StateT (ROCache (List Bool) (List Bool) (List Bool) (List Bool)) ProbComp (List Bool))
      {f : α → List Bool}
      (hx : MLKEMRepresents (foCacheRep P keyLen n) f x' x) :
      MLKEMRepresents (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (foCacheRep P keyLen n)) f
        (fun st => do let (a, ro') ← x' st.2; return (a, (st.1, ro')))
        (fun st => do let (a, ro') ← x st.2; return (a, (st.1, ro'))) := by
    intro ⟨s1, s2⟩
    dsimp only [StateT.run, Prod.map]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    have hx' := hx s2
    dsimp only [StateT.run] at hx'
    rw [← hx', _root_.PMF.bind_map, _root_.PMF.map_bind]
    simp only [_root_.PMF.map, _root_.PMF.pure_bind, Function.comp_def]
  have hroG (m : BitString (P.msgLen n)) :
      MLKEMRepresents (foCacheRep P keyLen n) List.ofFn
        ((P.finiteScheme keyLen n).romHandler ((P.finiteScheme keyLen n).notBotDecaps dk)
          cStar (.G m))
        (List.take (P.coinLen n) <$>
          P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val
            (.G, List.ofFn m)) := by
    dsimp only [Scheme.romHandler]
    rw [← (Scheme.dispatch_eq_interpret_romProgram _ _ cStar (.G m))]
    simp only [ROQuery.dispatch, roHashG,
      WordPKE.ccaWordOracle, roWordOracle_G, List.length_ofFn, ↓reduceIte,
      WordPKE.finiteScheme, WordPKE.finitePKE]
    refine (mlkemRepresents_zoomMemoize_dec (foCacheRep P keyLen n) ROCache.gCache
      (fun st c => { st with gCache := c }) ROCache.gCache (fun st c => { st with gCache := c })
      (mlkemOfFnEmb _) List.ofFn (fun _ => rfl) (fun _ _ => rfl)
      (ProbComp.uniform (BitString (P.coinLen n))) (BitString.sampleList (P.coinLen n))
      (by rw [BitString.eval_sampleList, uniformList_eq_map_ofFn]) m).map_right
      (g := List.take (P.coinLen n)) |>.congr_fun fun r => List.take_of_length_le (by simp)
  have hroH (m : BitString (P.msgLen n)) (r : BitString (P.coinLen n)) :
      MLKEMRepresents (foCacheRep P keyLen n) List.ofFn
        ((P.finiteScheme keyLen n).romHandler ((P.finiteScheme keyLen n).notBotDecaps dk)
          cStar (.H (false, m, (P.finitePKE n).encDet pk m r)))
        (List.take (keyLen n) <$>
          P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val
            (.H, encHQuery (false, List.ofFn m, P.encDet n pk (List.ofFn m) (List.ofFn r)))) := by
    have hc : (P.encDet n pk (List.ofFn m) (List.ofFn r)).length ≤ P.ctLen n :=
      hfit _ _ (by simp) (by simp)
    have hx : P.isHQuery n
        (encHQuery (false, List.ofFn m, P.encDet n pk (List.ofFn m) (List.ofFn r))) = true := by
      unfold WordPKE.isHQuery
      rw [hQueryDecoder.decode_enc]
      simp [hc]
    dsimp only [Scheme.romHandler]
    rw [← (Scheme.dispatch_eq_interpret_romProgram _ _ cStar
      (.H (false, m, (P.finitePKE n).encDet pk m r)))]
    simp only [ROQuery.dispatch, roHashH, WordPKE.ccaWordOracle, roWordOracle_H, hx,
      ↓reduceIte, hQueryDecoder.decode_enc, WordPKE.finiteScheme, WordPKE.finitePKE]
    have hcval : ((P.finitePKE n).encDet pk m r).val = P.encDet n pk (List.ofFn m) (List.ofFn r) :=
      WordPKE.toCiphertext_val hc
    have hkey : mlkemFoHKeyEmb P n (false, m, (P.finitePKE n).encDet pk m r) =
        (false, List.ofFn m, P.encDet n pk (List.ofFn m) (List.ofFn r)) :=
      Prod.ext rfl (Prod.ext rfl hcval)
    have hm := (mlkemRepresents_zoomMemoize_dec (foCacheRep P keyLen n) ROCache.hCache
      (fun st c => { st with hCache := c }) ROCache.hCache (fun st c => { st with hCache := c })
      (mlkemFoHKeyEmb P n) List.ofFn (fun _ => rfl) (fun _ _ => rfl)
      (ProbComp.uniform (BitString (keyLen n))) (BitString.sampleList (keyLen n))
      (by rw [BitString.eval_sampleList, uniformList_eq_map_ofFn])
      (false, m, (P.finitePKE n).encDet pk m r)).map_right
      (g := List.take (keyLen n)) |>.congr_fun fun k => List.take_of_length_le (by simp)
    rw [hkey] at hm
    exact hm
  cases op with
  | G =>
    simp only [mlkemTypedQuery]
    split_ifs with hq
    · have hy := hq
      unfold isMLKEMGQuery at hy
      rcases hd : mlkemPairDecoder.decode w with ⟨m, h⟩
      rw [hd] at hy
      simp only [Bool.and_eq_true, beq_iff_eq] at hy
      obtain ⟨⟨hweq, hm⟩, hh⟩ := hy
      dsimp only [mlkemToFoLazyHandler, mlkemToFoWordHandler]
      simp only [hq, ↓reduceIte, hd, hpkDec, OracleComp.interpret_map, OracleComp.interpret_query]
      unfold mlkemToFoLazyHandlerGen
      let mt := BitString.ofList (P.msgLen n) m
      let ht := BitString.ofList (hkLen n) h
      have hm_eq : List.ofFn mt = m := BitString.ofFn_ofList hm
      have hh_eq : List.ofFn ht = h := BitString.ofFn_ofList hh
      have heq : decide (ht = BitString.ofList (hkLen n) (H n pk)) = (h == H n pk) := by
        rw [← hh_eq, ← hH_eq]
        exact Bool.eq_iff_iff.mpr (by simp [List.ofFn_injective.eq_iff])
      by_cases hpk1 : (h == H n pk) = true
      · have hpk2 : BitString.ofList (hkLen n) h = BitString.ofList (hkLen n) (H n pk) := by
          have : decide (ht = BitString.ofList (hkLen n) (H n pk)) = true := by
            simpa [hpk1] using heq
          exact of_decide_eq_true this
        intro ⟨s1, s2⟩
        dsimp only [MLKEMRepresents]
        simp only [hpk1, hpk2, ↓reduceIte, StateT.run_bind, StateT.run_map, StateT.run_pure,
          OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
          OracleComp.interpret_pure, Prod.map]
        dsimp only [StateT.run]
        simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, id_eq,
          _root_.PMF.map, _root_.PMF.bind_bind, _root_.PMF.pure_bind,
          Function.comp_def]
        have hg := hroG mt s2
        simp only [StateT.run_map, ProbComp.eval_map, hm_eq] at hg
        dsimp only [StateT.run] at hg
        let F (p : List Bool × ROCache (List Bool) (List Bool) (List Bool) (List Bool)) :
            PMF (List Bool × MLKEMWordCache ×
              ROCache (List Bool) (List Bool) (List Bool) (List Bool)) :=
          ((P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val
              (.H, encHQuery (false, m, P.encDet n pk m (List.take (P.coinLen n) p.1)))).run
              p.2).eval.bind fun ⟨k, ro2⟩ =>
            _root_.PMF.pure (encMLKEMPair (List.take (keyLen n) k,
              List.take (P.coinLen n) p.1), mlkemCacheRep P hkLen seedLen keyLen n s1, ro2)
        have hL :
            ((ProbComp.eval (((P.finiteScheme keyLen n).romHandler
                ((P.finiteScheme keyLen n).notBotDecaps dk) cStar (.G mt)) s2)).bind
              fun x => (ProbComp.eval (((P.finiteScheme keyLen n).romHandler
                ((P.finiteScheme keyLen n).notBotDecaps dk) cStar
                (.H (false, mt, (P.finiteScheme keyLen n).pke.encDet pk mt x.1))) x.2)).bind
              fun x_1 => _root_.PMF.pure (encMLKEMPair (List.ofFn x_1.1, List.ofFn x.1),
                mlkemCacheRep P hkLen seedLen keyLen n s1, foCacheRep P keyLen n x_1.2)) =
            ((ProbComp.eval (((P.finiteScheme keyLen n).romHandler
                ((P.finiteScheme keyLen n).notBotDecaps dk) cStar (.G mt)) s2)).map
              (fun p => (List.ofFn p.1, foCacheRep P keyLen n p.2))).bind F := by
          rw [_root_.PMF.bind_map]
          refine congrArg _ (funext fun ⟨r, ro1⟩ => ?_)
          have hh := hroH mt r ro1
          simp only [StateT.run_map, ProbComp.eval_map, hm_eq] at hh
          dsimp only [F, Function.comp_def]
          simp only [List.take_of_length_le (show (List.ofFn r).length ≤ P.coinLen n by simp)]
          dsimp only [WordPKE.finiteScheme, StateT.run] at hh ⊢
          rw [show (fun x_1 : BitString (keyLen n) ×
              ROCache (BitString (P.msgLen n)) (BitString (P.coinLen n)) (P.Ciphertext n)
                (BitString (keyLen n)) =>
              _root_.PMF.pure (encMLKEMPair (List.ofFn x_1.1, List.ofFn r),
                mlkemCacheRep P hkLen seedLen keyLen n s1, foCacheRep P keyLen n x_1.2)) =
            (fun p => _root_.PMF.pure (encMLKEMPair (p.1, List.ofFn r),
              mlkemCacheRep P hkLen seedLen keyLen n s1, p.2)) ∘
              (fun p => (List.ofFn p.1, foCacheRep P keyLen n p.2)) from rfl,
            ← _root_.PMF.bind_map, hh, _root_.PMF.bind_map]
          rfl
        rw [hL, hg, _root_.PMF.bind_map]
        refine congrArg _ (funext fun ⟨r_w, ro1⟩ => ?_)
        dsimp only [F, Function.comp_def, StateT.run]
        simp only [List.take_take, min_self]
      · have hpk1' : (h == H n pk) = false := Bool.eq_false_iff.mpr hpk1
        have hpk2 : BitString.ofList (hkLen n) h ≠ BitString.ofList (hkLen n) (H n pk) := by
          intro hcon
          have : decide (ht = BitString.ofList (hkLen n) (H n pk)) = true := decide_eq_true hcon
          rw [heq, hpk1'] at this; exact Bool.false_ne_true this
        refine MLKEMRepresents.map_left ?_
        intro ⟨s1, s2⟩
        dsimp only [MLKEMRepresents]
        simp only [hpk1', hpk2, ↓reduceIte, Bool.false_eq_true,
          ProbOracleComp.interpret_sample, OracleComp.run_interpret_lift,
          ProbComp.interpret_unifFin]
        dsimp only [StateT.run, WordPKE.finiteScheme, WordPKE.finitePKE, Prod.map, mlkemCacheRep]
        simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, id_eq,
          _root_.PMF.map, _root_.PMF.bind_bind, _root_.PMF.pure_bind,
          Function.comp_def]
        have hg := congrArg
          (_root_.PMF.map (fun q => (encMLKEMPair q.1, q.2, foCacheRep P keyLen n s2)))
          (represents_mlkemWordRO_G P hkLen seedLen keyLen n mt ht s1)
        dsimp only [MLKEMRepresents, StateT.run, mlkemCacheRep] at hg
        simp only [mlkemGKeyEmb, mlkemOfFnEmb, Function.Embedding.prodMap, Prod.map,
          Function.Embedding.coeFn_mk, hm_eq, hh_eq, PMF.map_comp, Function.comp_def] at hg ⊢
        simpa [StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
          _root_.PMF.map, _root_.PMF.bind_bind, _root_.PMF.pure_bind] using hg
    · simp only [OracleComp.interpret_pure, mlkemToFoWordHandler, hq, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.interpret_sample, StateT.run_pure]
      exact MLKEMRepresents.pure (f := id) []
  | J =>
    simp only [mlkemTypedQuery]
    split_ifs with hq
    · have hy := hq
      unfold isMLKEMJQuery at hy
      rcases hd : mlkemPairDecoder.decode w with ⟨z', c⟩
      rw [hd] at hy
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hy
      obtain ⟨⟨hweq, hz⟩, hc⟩ := hy
      refine MLKEMRepresents.map_left ?_
      intro ⟨s1, s2⟩
      simp only [mlkemToFoLazyHandler, mlkemToFoWordHandler, hq, ↓reduceIte, hd]
      unfold mlkemToFoLazyHandlerGen
      dsimp only [MLKEMRepresents]
      simp only [ProbOracleComp.interpret_sample, OracleComp.run_interpret_lift,
        ProbComp.interpret_unifFin]
      dsimp only [StateT.run, WordPKE.finiteScheme, Prod.map, mlkemCacheRep]
      simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, id_eq,
        _root_.PMF.map, _root_.PMF.bind_bind, _root_.PMF.pure_bind, Function.comp_def]
      have hj := congrArg
        (_root_.PMF.map (fun q => (q.1, (q.2.1, q.2.2), foCacheRep P keyLen n s2)))
        (represents_mlkemWordRO_J P hkLen seedLen keyLen n
          (BitString.ofList _ z') (P.toCiphertext n c) s1)
      dsimp only [MLKEMRepresents, StateT.run, mlkemCacheRep] at hj
      simp only [mlkemJKeyEmb, mlkemOfFnEmb, Function.Embedding.prodMap, Prod.map,
        Function.Embedding.coeFn_mk, Function.Embedding.subtype_apply,
        BitString.ofFn_ofList hz, WordPKE.toCiphertext_val hc, PMF.map_comp,
        Function.comp_def] at hj ⊢
      have hbeq : (@Subtype.instBEq (List Bool) (fun x => x.length ≤ P.ctLen n) inferInstance) =
          instBEqOfDecidableEq := by
        exact congrArg BEq.mk (funext₂ fun a b => Bool.eq_iff_iff.mpr (by simp [Subtype.ext_iff]))
      rw [hbeq] at hj
      simpa [StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        _root_.PMF.map, _root_.PMF.bind_bind, _root_.PMF.pure_bind] using hj
    · simp only [OracleComp.interpret_pure, mlkemToFoWordHandler, hq, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.interpret_sample, StateT.run_pure]
      exact MLKEMRepresents.pure (f := id) []
  | decaps =>
    simp only [mlkemTypedQuery, mlkemToFoWordHandler, OracleComp.interpret_bind,
      OracleComp.interpret_map]
    by_cases hw : w.length ≤ P.ctLen n
    · simp only [hw, ↓reduceIte, OracleComp.interpret_map, OracleComp.interpret_query,
        mlkemToFoLazyHandler]
      refine MLKEMRepresents.map_left ?_
      have htake : ∀ o : Option (BitString (keyLen n)),
          List.take (keyLen n + 1) (encOption encBits (Option.map List.ofFn o)) =
            encOption encBits (Option.map List.ofFn o) := by
        rintro (_ | k)
        · simp [encOption_none]
        · simp [encOption_some,
            List.take_of_length_le (show (List.ofFn k).length ≤ keyLen n by simp)]
      have hroDec : MLKEMRepresents (foCacheRep P keyLen n)
          (fun k => encOption encBits (Option.map List.ofFn k))
          ((P.finiteScheme keyLen n).romHandler ((P.finiteScheme keyLen n).notBotDecaps dk)
            cStar (.decaps (P.toCiphertext n w)))
          (List.take (keyLen n + 1) <$>
            P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val (.decaps, w)) := by
        dsimp only [Scheme.romHandler]
        by_cases hc : w = cStar.val
        · have hc' : P.toCiphertext n w = cStar := Subtype.ext (by
            rw [WordPKE.toCiphertext_val hw, hc])
          rw [← (Scheme.dispatch_eq_interpret_romProgram _ _ cStar
            (.decaps (P.toCiphertext n w)))]
          intro ro
          simp only [ROQuery.dispatch, hc', ↓reduceIte]
          simp only [hc, ↓reduceIte, WordPKE.ccaWordOracle, StateT.run_map, StateT.run_pure,
            ProbComp.eval_map, ProbComp.eval_pure, _root_.PMF.map, _root_.PMF.pure_bind,
            Function.comp_def, Option.map_none, encOption_none]
          rfl
        · have hc' : P.toCiphertext n w ≠ cStar := fun h => hc (by
            rw [← h, WordPKE.toCiphertext_val hw])
          rw [← (Scheme.dispatch_eq_interpret_romProgram _ _ cStar
            (.decaps (P.toCiphertext n w)))]
          simp only [ROQuery.dispatch, hc', ↓reduceIte]
          simp only [hc, ↓reduceIte, WordPKE.ccaWordOracle, Scheme.notBotDecaps,
            WordPKE.decapsNotBot, WordPKE.withRO, hw]
          have hdec : (P.finitePKE n).dec dk.sk (P.toCiphertext n w) =
              (P.dec n dk.sk w).bind fun m =>
                if m.length = P.msgLen n then some (BitString.ofList _ m) else none := by
            simp only [WordPKE.finitePKE, WordPKE.toCiphertext_val hw]
          have hdec' : (P.toExplicitCoin n).dec dkWord.sk w =
              (P.dec n dk.sk w).filter fun m => m.length == P.msgLen n := rfl
          have hHw (m : BitString (P.msgLen n)) :
              MLKEMRepresents (foCacheRep P keyLen n) List.ofFn
                (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
                  (ProbComp.uniform (BitString (keyLen n))) (false, m, P.toCiphertext n w))
                (List.take (keyLen n) <$> P.roWordOracle keyLen n
                  (.H, encHQuery (false, List.ofFn m, w))) := by
            have hx : P.isHQuery n (encHQuery (false, List.ofFn m, w)) = true := by
              unfold WordPKE.isHQuery; rw [hQueryDecoder.decode_enc]; simp [hw]
            simp only [roWordOracle_H, roHashH, hx, ↓reduceIte, hQueryDecoder.decode_enc]
            have hkey : mlkemFoHKeyEmb P n (false, m, P.toCiphertext n w) =
                (false, List.ofFn m, w) :=
              Prod.ext rfl (Prod.ext rfl (WordPKE.toCiphertext_val hw))
            have hm := (mlkemRepresents_zoomMemoize_dec (foCacheRep P keyLen n) ROCache.hCache
              (fun st c => { st with hCache := c }) ROCache.hCache
              (fun st c => { st with hCache := c }) (mlkemFoHKeyEmb P n) List.ofFn
              (fun _ => rfl) (fun _ _ => rfl) (ProbComp.uniform (BitString (keyLen n)))
              (BitString.sampleList (keyLen n))
              (by rw [BitString.eval_sampleList, uniformList_eq_map_ofFn])
              (false, m, P.toCiphertext n w)).map_right
              (g := List.take (keyLen n)) |>.congr_fun fun k => List.take_of_length_le (by simp)
            rw [hkey] at hm
            exact hm
          have hGw (m : BitString (P.msgLen n)) :
              MLKEMRepresents (foCacheRep P keyLen n) List.ofFn
                (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
                  (ProbComp.uniform (BitString (P.coinLen n))) m)
                (List.take (P.coinLen n) <$> P.roWordOracle keyLen n (.G, List.ofFn m)) := by
            simp only [roWordOracle_G, roHashG, List.length_ofFn, ↓reduceIte]
            exact (mlkemRepresents_zoomMemoize_dec (foCacheRep P keyLen n) ROCache.gCache
              (fun st c => { st with gCache := c }) ROCache.gCache
              (fun st c => { st with gCache := c }) (mlkemOfFnEmb _) List.ofFn
              (fun _ => rfl) (fun _ _ => rfl) (ProbComp.uniform (BitString (P.coinLen n)))
              (BitString.sampleList (P.coinLen n))
              (by rw [BitString.eval_sampleList, uniformList_eq_map_ofFn]) m).map_right
              (g := List.take (P.coinLen n)) |>.congr_fun fun r => List.take_of_length_le (by simp)
          have hdecM : MLKEMRepresents (foCacheRep P keyLen n) List.ofFn
              (OracleComp.interpret (OracleComp.sumHandler
                (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
                  (ProbComp.uniform (BitString (P.coinLen n))))
                (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
                  (ProbComp.uniform (BitString (keyLen n)))))
                ((P.finiteScheme keyLen n).decapsNotBotM
                  (fun m => OracleComp.query (Sum.inl m))
                  (fun x => OracleComp.query (Sum.inr (false, x))) dk (P.toCiphertext n w)))
              (OracleComp.interpret (OracleComp.sumHandler
                (fun k => StateT.lift (ProbComp.unifFin k)) (P.roWordOracle keyLen n))
                ((P.scheme keyLen n).decapsNotBotM
                  (fun m => P.queryG n m) (fun mc => queryH keyLen n mc) dkWord w)) := by
            simp only [Scheme.decapsNotBotM_eq, WordPKE.finiteScheme, WordPKE.scheme,
              WordPKE.toExplicitCoin, hdec]
            cases hD : P.dec n dk.sk w with
            | none =>
              simp only [Option.bind_none, Option.filter_none, OracleComp.interpret_query]
              convert hHw dk.fallback using 1
              simp only [queryH, OracleComp.interpret_map, ProbOracleComp.interpret_query, dkWord]
            | some m =>
              by_cases hm : m.length = P.msgLen n
              · obtain ⟨m, rfl⟩ : ∃ m', m = List.ofFn m' := ⟨_, (BitString.ofFn_ofList hm).symm⟩
                simp only [Option.bind_some, Option.filter_some, List.length_ofFn, ↓reduceIte,
                  BitString.ofList_ofFn, beq_self_eq_true, OracleComp.interpret_bind,
                  OracleComp.interpret_query, WordPKE.queryG,
                  OracleComp.interpret_map]
                have hGw' : MLKEMRepresents (foCacheRep P keyLen n) List.ofFn
                    ((OracleComp.sumHandler
                      (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
                        (ProbComp.uniform (BitString (P.coinLen n))))
                      (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
                        (ProbComp.uniform (BitString (keyLen n))))) (Sum.inl m))
                    (List.take (P.coinLen n) <$> OracleComp.interpret (OracleComp.sumHandler
                      (fun k => StateT.lift (ProbComp.unifFin k)) (P.roWordOracle keyLen n))
                      (ProbOracleComp.query (.G, List.ofFn m))) := by
                  dsimp only [OracleComp.sumHandler]
                  simp only [ProbOracleComp.interpret_query]
                  exact hGw m
                refine MLKEMRepresents.bind (hx := hGw') (k := fun r_w =>
                  OracleComp.interpret (OracleComp.sumHandler
                    (fun k => StateT.lift (ProbComp.unifFin k)) (P.roWordOracle keyLen n))
                    (if P.encDet n dkWord.pk (List.ofFn m) r_w = w then
                      queryH keyLen n (List.ofFn m, w)
                    else queryH keyLen n (dkWord.fallback, w))) fun r => ?_
                have hiff := WordPKE.toCiphertext_inj (P := P) (hdk ▸ hfit _ _
                  (List.length_ofFn (f := m)) (List.length_ofFn (f := r))) hw
                have hfe : (P.finitePKE n).encDet dk.pk m r = P.toCiphertext n w ↔
                    P.encDet n dkWord.pk (List.ofFn m) (List.ofFn r) = w := by
                  change P.toCiphertext n (P.encDet n dk.pk (List.ofFn m) (List.ofFn r)) =
                    P.toCiphertext n w ↔ _; exact hiff
                split_ifs with h1 h2 h2
                · simp only [OracleComp.interpret_query]
                  convert hHw m using 1
                  simp only [queryH, OracleComp.interpret_map, ProbOracleComp.interpret_query]
                · exact absurd (hfe.mp h1) h2
                · exact absurd (hfe.mpr h2) h1
                · simp only [OracleComp.interpret_query]
                  convert hHw dk.fallback using 1
                  simp only [queryH, OracleComp.interpret_map, ProbOracleComp.interpret_query,
                    dkWord]
              · have hm' : (m.length == P.msgLen n) = false := by simpa using hm
                simp only [Option.bind_some, Option.filter_some, hm, hm', ↓reduceIte,
                  Bool.false_eq_true, OracleComp.interpret_query]
                convert hHw dk.fallback using 1
                simp only [queryH, OracleComp.interpret_map, ProbOracleComp.interpret_query, dkWord]
          intro ro
          have hdM := hdecM ro
          simp only [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map,
            WordPKE.finiteScheme, WordPKE.finitePKE, _root_.PMF.map_comp]
          rw [← hdM, _root_.PMF.map_comp]
          congr 1; funext ⟨k, ro'⟩
          exact Prod.ext (htake (some k)).symm rfl
      intro ⟨s1, s2⟩
      have hro := (liftRO _ _ hroDec).congr_fun (fun _ => rfl) ⟨s1, s2⟩
      dsimp only [MLKEMRepresents, Prod.map] at hro ⊢
      unfold mlkemToFoLazyHandlerGen
      simp only [ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind,
        StateT.run_map, StateT.run_pure] at hro ⊢
      dsimp only [StateT.run] at hro ⊢
      dsimp only [Functor.map, StateT.map] at hro
      simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, id_eq,
        _root_.PMF.map, _root_.PMF.bind_bind, _root_.PMF.pure_bind,
        Function.comp_def] at hro ⊢
      exact hro
    · have hc : w ≠ cStar.val := fun h => hw (h ▸ cStar.2)
      intro ⟨s1, s2⟩
      dsimp only [MLKEMRepresents, Prod.map]
      simp only [hw, ↓reduceIte, ProbOracleComp.interpret_query, WordPKE.ccaWordOracle, hc,
        WordPKE.withRO, WordPKE.decapsNotBot, OracleComp.interpret_pure,
        StateT.run_bind, StateT.run_map, StateT.run_pure]
      dsimp only [StateT.run]
      simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, _root_.PMF.map,
        _root_.PMF.pure_bind, Function.comp_def, encOption_none,
        List.take_nil, id_eq]

private noncomputable def mlkemTotalTables {M R Hk Z CT K : Type} [DecidableEq M] [DecidableEq Hk]
    [DecidableEq Z] [DecidableEq CT] (st : MLKEMROCache M R Hk Z CT K × ROCache M R CT K) :
    RandomOracle.Cache
      ((((fun _ : M × Hk => K × R) ⊕ₒ (fun _ : Z × CT => K)) ⊕ₒ
        (fun _ : M => R)) ⊕ₒ (fun _ : Bool × M × CT => K)) :=
  RandomOracle.Cache.sum
    (RandomOracle.Cache.sum
      (RandomOracle.Cache.sum (RandomOracle.ofList st.1.gCache) (RandomOracle.ofList st.1.jCache))
      (RandomOracle.ofList st.2.gCache))
    (RandomOracle.ofList st.2.hCache)

private theorem eval_mlkemToFoLazy_eq_eager {PK SK M R Hk Z CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK) (dk : ImplicitSK PK SK M) (cStar : CT)
    (mStar : M) (rStar : R) (kReal : K)
    (prog : OracleComp (MLKEMROResp R K) Bool) :
    let dG_m : M × Hk → PMF (K × R) :=
      fun _ => ProbComp.eval (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins)
    let dJ_m : Z × CT → PMF K := fun _ => ProbComp.eval S.sampleKey
    let dG_fo : M → PMF R := fun _ => ProbComp.eval S.pke.sampleCoins
    let dH_fo : Bool × M × CT → PMF K := fun _ => ProbComp.eval S.sampleKey
    (ProbComp.eval ((OracleComp.interpret (mlkemToFoLazyHandlerGen S H pk dk cStar) prog).run
        ({ gCache := [], jCache := [] },
          { gCache := [(mStar, rStar)],
            hCache := [((false, mStar, cStar), kReal)] }))).map Prod.fst =
      (pi dG_m).bind fun gAux => (pi dJ_m).bind fun jTbl =>
      (pi (Function.update dG_fo mStar (_root_.PMF.pure rStar))).bind fun G_fo =>
      (pi (Function.update dH_fo (false, mStar, cStar) (_root_.PMF.pure kReal))).bind fun H_fo =>
        OracleComp.interpret (S.eagerHandler G_fo H_fo dk cStar)
          (OracleComp.interpret (mlkemToFoHandler S.pke.encDet H gAux jTbl pk) prog) := by
  intro dG_m dJ_m dG_fo dH_fo
  let Spec := (((fun _ : M × Hk => K × R) ⊕ₒ (fun _ : Z × CT => K)) ⊕ₒ
    (fun _ : M => R)) ⊕ₒ (fun _ : Bool × M × CT => K)
  let gO : M × Hk → StateT (MLKEMROCache M R Hk Z CT K × ROCache M R CT K) ProbComp (K × R) :=
    fun x => RandomOracle.zoomStateT (fun st => st.1.gCache)
      (fun st c => ({ st.1 with gCache := c }, st.2))
      (Cslib.memoize (fun _ => Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins) x)
  let jO : Z × CT → StateT (MLKEMROCache M R Hk Z CT K × ROCache M R CT K) ProbComp K :=
    fun x => RandomOracle.zoomStateT (fun st => st.1.jCache)
      (fun st c => ({ st.1 with jCache := c }, st.2))
      (Cslib.memoize (fun _ => S.sampleKey) x)
  let roG : M → StateT (MLKEMROCache M R Hk Z CT K × ROCache M R CT K) ProbComp R :=
    fun m => RandomOracle.zoomStateT (fun st => st.2.gCache)
      (fun st c => (st.1, { st.2 with gCache := c }))
      (Cslib.memoize (fun _ => S.pke.sampleCoins) m)
  let roH : Bool × M × CT → StateT (MLKEMROCache M R Hk Z CT K × ROCache M R CT K) ProbComp K :=
    fun x => RandomOracle.zoomStateT (fun st => st.2.hCache)
      (fun st c => (st.1, { st.2 with hCache := c }))
      (Cslib.memoize (fun _ => S.sampleKey) x)
  let totalHandler :=
    OracleComp.sumHandler (OracleComp.sumHandler (OracleComp.sumHandler gO jO) roG) roH
  let totalProg : (q : MLKEMROQuery M Hk Z CT) → OracleComp Spec (MLKEMROResp R K q)
    | .G (m, h) =>
      if h = H pk then do
        let r ← OracleComp.query (spec := Spec) (.inl (.inr m))
        let k ← OracleComp.query (spec := Spec) (.inr (false, m, S.pke.encDet pk m r))
        return (k, r)
      else OracleComp.query (spec := Spec) (.inl (.inl (.inl (m, h))))
    | .J x => OracleComp.query (spec := Spec) (.inl (.inl (.inr x)))
    | .decaps c =>
      if c = cStar then pure none
      else some <$> S.decapsNotBotM
        (fun m => OracleComp.query (spec := Spec) (.inl (.inr m)))
        (fun mc => OracleComp.query (spec := Spec) (.inr (false, mc))) dk c
  have hans : ∀ q st,
      (ProbComp.eval (totalHandler q st)).map (fun z => (z.1, mlkemTotalTables z.2)) =
        RandomOracle.answer (OracleComp.sumHandler
          (OracleComp.sumHandler (OracleComp.sumHandler dG_m dJ_m) dG_fo) dH_fo)
          q (mlkemTotalTables st) := by
    rintro (((x | x) | x) | x) st
    · simp only [mlkemTotalTables, RandomOracle.answer_sum_inl, _root_.PMF.map_comp,
        Function.comp_def]
      exact RandomOracle.eval_zoom_memoize_map
        (fun st : MLKEMROCache M R Hk Z CT K × ROCache M R CT K => st.1.gCache)
        (fun st c => ({ st.1 with gCache := c }, st.2)) _ x st (fun v => v) mlkemTotalTables
        (fun c => RandomOracle.Cache.sum (RandomOracle.Cache.sum
          (RandomOracle.Cache.sum c (RandomOracle.ofList st.1.jCache))
          (RandomOracle.ofList st.2.gCache)) (RandomOracle.ofList st.2.hCache))
        (fun _ => rfl)
    · simp only [mlkemTotalTables, RandomOracle.answer_sum_inl, RandomOracle.answer_sum_inr,
        _root_.PMF.map_comp, Function.comp_def]
      exact RandomOracle.eval_zoom_memoize_map
        (fun st : MLKEMROCache M R Hk Z CT K × ROCache M R CT K => st.1.jCache)
        (fun st c => ({ st.1 with jCache := c }, st.2)) _ x st (fun v => v) mlkemTotalTables
        (fun c => RandomOracle.Cache.sum (RandomOracle.Cache.sum
          (RandomOracle.Cache.sum (RandomOracle.ofList st.1.gCache) c)
          (RandomOracle.ofList st.2.gCache)) (RandomOracle.ofList st.2.hCache))
        (fun _ => rfl)
    · simp only [mlkemTotalTables, RandomOracle.answer_sum_inl, RandomOracle.answer_sum_inr,
        _root_.PMF.map_comp, Function.comp_def]
      exact RandomOracle.eval_zoom_memoize_map
        (fun st : MLKEMROCache M R Hk Z CT K × ROCache M R CT K => st.2.gCache)
        (fun st c => (st.1, { st.2 with gCache := c })) _ x st (fun v => v) mlkemTotalTables
        (fun c => RandomOracle.Cache.sum (RandomOracle.Cache.sum
          (RandomOracle.Cache.sum (RandomOracle.ofList st.1.gCache)
            (RandomOracle.ofList st.1.jCache)) c)
          (RandomOracle.ofList st.2.hCache))
        (fun _ => rfl)
    · simp only [mlkemTotalTables, RandomOracle.answer_sum_inr]
      exact RandomOracle.eval_zoom_memoize_map
        (fun st : MLKEMROCache M R Hk Z CT K × ROCache M R CT K => st.2.hCache)
        (fun st c => (st.1, { st.2 with hCache := c })) _ x st (fun v => v) mlkemTotalTables
        (fun c => RandomOracle.Cache.sum (RandomOracle.Cache.sum
          (RandomOracle.Cache.sum (RandomOracle.ofList st.1.gCache)
            (RandomOracle.ofList st.1.jCache))
          (RandomOracle.ofList st.2.gCache)) c)
        (fun _ => rfl)
  have hcomp : OracleComp.interpret (mlkemToFoLazyHandlerGen S H pk dk cStar) prog =
      OracleComp.interpret totalHandler (OracleComp.interpret totalProg prog) := by
    have hstBind : ∀ {α β σ : Type} (x : StateT σ ProbComp α) (f : α → StateT σ ProbComp β)
        (s : σ), (x >>= f) s = x s >>= fun p => f p.1 p.2 := fun _ _ _ => rfl
    have hstPure : ∀ {α σ : Type} (a : α) (s : σ),
        (pure a : StateT σ ProbComp α) s = pure (a, s) := fun _ _ => rfl
    have hstMap : ∀ {α β σ : Type} (f : α → β) (x : StateT σ ProbComp α) (s : σ),
        (f <$> x) s = x s >>= fun p => pure (f p.1, p.2) := fun _ _ _ => rfl
    conv_rhs => rw [OracleComp.interpret_interpret]
    congr 1; funext q; cases q with
    | G x =>
      rcases x with ⟨m, h⟩
      funext st
      dsimp only [mlkemToFoLazyHandlerGen, totalProg]
      split_ifs with hh
      · simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.interpret_pure, totalHandler, OracleComp.sumHandler,
          Scheme.romHandler, romProgram, ROQuery.dispatch,
          roG, roH, roHashG, roHashH, RandomOracle.zoomStateT, hstBind, hstPure,
          bind_assoc, pure_bind]
      · simp only [OracleComp.interpret_query]
        rfl
    | J x =>
      funext st
      dsimp only [mlkemToFoLazyHandlerGen, totalProg]
      simp only [OracleComp.interpret_query]
      rfl
    | decaps c =>
      funext st
      dsimp only [mlkemToFoLazyHandlerGen, totalProg, Scheme.romHandler,
        romProgram, ROQuery.dispatch]
      by_cases hc : c = cStar
      · simp only [hc, ↓reduceIte]
        rfl
      · simp only [hc, ↓reduceIte, OracleComp.interpret_map,
          Scheme.notBotDecaps, Scheme.decapsNotBotM_eq]
        cases hdec : S.pke.dec dk.sk c with
        | none =>
          simp only [OracleComp.interpret_query, OracleComp.sumHandler,
            totalHandler, roH, roHashH, RandomOracle.zoomStateT,
            hstMap, bind_assoc, pure_bind]
        | some m' =>
          simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
            OracleComp.sumHandler, totalHandler, roG, roH,
            roHashG, RandomOracle.zoomStateT, hstBind, hstMap]
          simp only [bind_assoc, pure_bind]
          congr 1; funext ⟨r, g'⟩
          split_ifs <;> simp [OracleComp.interpret_query, RandomOracle.zoomStateT,
            roHashH, OracleComp.sumHandler]
  have hnilG : pi dG_m = RandomOracle.complete dG_m (RandomOracle.ofList []) := by
    rw [RandomOracle.ofList_nil]; rfl
  have hnilJ : pi dJ_m = RandomOracle.complete dJ_m (RandomOracle.ofList []) := by
    rw [RandomOracle.ofList_nil]; rfl
  rw [hcomp, RandomOracle.eval_run_interpret_eq_complete_bind _ _ mlkemTotalTables hans]
  dsimp only [mlkemTotalTables]
  rw [← RandomOracle.complete_ofList_singleton (distribution := dG_fo) mStar rStar,
    ← RandomOracle.complete_ofList_singleton (distribution := dH_fo) (false, mStar, cStar) kReal,
    hnilG, hnilJ, ← RandomOracle.bind_complete_sum, ← RandomOracle.bind_complete_sum,
    ← RandomOracle.bind_complete_sum]
  congr 1 with T : 1
  have hsplit : (fun q : ((M × Hk ⊕ Z × CT) ⊕ M) ⊕ Bool × M × CT => _root_.PMF.pure (T q)) =
      OracleComp.sumHandler
        (OracleComp.sumHandler
          (OracleComp.sumHandler (fun x => _root_.PMF.pure (T (.inl (.inl (.inl x)))))
            (fun x => _root_.PMF.pure (T (.inl (.inl (.inr x))))))
          (fun x => _root_.PMF.pure (T (.inl (.inr x)))))
        (fun x => _root_.PMF.pure (T (.inr x))) := by
    funext x; rcases x with ((x | x) | x) | x <;> rfl
  rw [hsplit]
  conv_lhs => rw [OracleComp.interpret_interpret]
  conv_rhs => rw [OracleComp.interpret_interpret]
  refine congrArg (OracleComp.interpret · prog) (funext fun q => ?_); cases q with
  | G x => rcases x with ⟨m, h⟩; dsimp only [mlkemToFoHandler, totalProg]; split_ifs with hh <;>
    simp [Scheme.eagerHandler, ROQuery.dispatch]
  | J x => simp [mlkemToFoHandler, totalProg]
  | decaps c =>
    dsimp only [mlkemToFoHandler, totalProg]
    by_cases hc : c = cStar
    · simp [hc, Scheme.eagerHandler, ROQuery.dispatch]
    · simp only [hc, ↓reduceIte, OracleComp.interpret_map, OracleComp.interpret_query,
        Scheme.eagerHandler, ROQuery.dispatch, Scheme.decapsNotBotM_eq]
      cases hdec : S.pke.dec dk.sk c with
      | none => simp [Scheme.decapsNotBot_eq, decT_eq, hdec, OracleComp.interpret_query]
      | some m' =>
        simp only [Scheme.decapsNotBot_eq, decT_eq, hdec, encT]
        by_cases hre : S.pke.encDet dk.pk m' (T (.inl (.inr m'))) = c <;>
          simp [hre, OracleComp.interpret_query]

private theorem eval_romIndCcaGameWord_mlkemToFo_eq {P : WordPKE} {H : ℕ → List Bool → List Bool}
    {hkLen seedLen keyLen : ℕ → ℕ} (hfit : P.CiphertextFits)
    (hHlen : ∀ n pk, (H n pk).length = hkLen n) {n : ℕ} [Fintype (P.Ciphertext n)]
    {A : ℕ → List Bool → WordOracleComp MLKEMWordOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ)
    (hreplay : MLKEMReplays P hkLen seedLen keyLen n A machine c d keyC keyD) (b : Bool) :
    ProbComp.eval (P.romIndCcaGameWord keyLen (mlkemToFoWordAdversary P H hkLen seedLen keyLen A)
        b n) =
      ProbComp.eval ((mlkemToFoAdversary (P.finitePKE n).encDet (P.finitePKE n).sampleCoins
        (ProbComp.uniform (BitString (keyLen n))) (fun pk => BitString.ofList (hkLen n) (H n pk))
        (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n)).play
        (P.finiteScheme keyLen n).roIndCcaGame b) := by
  let S := P.finiteScheme keyLen n
  let H_typed (pk : List Bool) : BitString (hkLen n) := BitString.ofList _ (H n pk)
  let A_t := mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n
  let B_t := mlkemToFoAdversary (P.finitePKE n).encDet (P.finitePKE n).sampleCoins
    (ProbComp.uniform (BitString (keyLen n))) H_typed A_t
  have hRHS_eager : ProbComp.eval (B_t.play S.roIndCcaGame b) =
      (ProbComp.eval A_t.coins).bind fun ω =>
      (ProbComp.eval S.keyGenNotBot).bind fun ⟨pk, dk⟩ =>
      (mlkemGTable (P.finitePKE n) S.sampleKey).bind fun gAux =>
      (mlkemJTable S.sampleKey).bind fun jTbl =>
      S.coinTable.bind fun G_fo =>
      (S.keyTable (Bool × BitString (P.msgLen n) × P.Ciphertext n)).bind fun H_fo =>
      (ProbComp.eval S.sampleMsg).bind fun mStar =>
      (ProbComp.eval S.sampleKey).bind fun kRand =>
        let cStar := (P.finitePKE n).encDet pk mStar (G_fo mStar)
        let kReal := H_fo (false, mStar, cStar)
        OracleComp.interpret (S.eagerHandler G_fo H_fo dk cStar)
          (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
            (A_t.run ω ⟨pk, cStar, if b then kRand else kReal⟩)) := by
    have hg : (ProbComp.eval (OracleComp.replicateFin
        (Fintype.card (BitString (P.msgLen n) × BitString (hkLen n)))
        (Prod.mk <$> ProbComp.uniform (BitString (keyLen n)) <*> (P.finitePKE n).sampleCoins))).map
        (fun f x => f (Fintype.equivFin _ x)) = mlkemGTable (P.finitePKE n) S.sampleKey := by
      rw [ProbComp.eval_replicateFin]; exact pi_map_comp_equiv _ (Fintype.equivFin _)
    have hj : (ProbComp.eval (OracleComp.replicateFin
        (Fintype.card (BitString (seedLen n) × P.Ciphertext n))
        (ProbComp.uniform (BitString (keyLen n))))).map
        (fun f x => f (Fintype.equivFin _ x)) = mlkemJTable S.sampleKey := by
      rw [ProbComp.eval_replicateFin]; exact pi_map_comp_equiv _ (Fintype.equivFin _)
    simp only [RandomizedROAdversary.play, S.eval_roIndCcaGame_eq_eagerIndCcaGame, B_t,
      mlkemToFoAdversary, ProbComp.eval_bind, ProbComp.eval_pure, _root_.PMF.bind_bind,
      _root_.PMF.pure_bind, Scheme.eagerIndCcaGame, monad_bind_eq_bind, Scheme.encapsNotBot,
      Scheme.encapsBot, encT]
    pmf_hoist (ProbComp.eval A_t.coins)
    congr 1 with ω : 1
    pmf_hoist (ProbComp.eval S.keyGenNotBot)
    congr 1 with ⟨pk, dk⟩ : 1
    rw [← hg, _root_.PMF.bind_map]
    congr 1 with gAux : 1
    dsimp only [Function.comp_def]
    rw [← hj, _root_.PMF.bind_map]
    dsimp only [Function.comp_def]
    rfl
  rw [hRHS_eager]
  simp only [WordPKE.romIndCcaGameWord, WordPKE.romIndCcaExperimentWord, WordPKE.keyGenNotBot,
    Scheme.keyGenNotBot, WordPKE.scheme, WordPKE.finitePKE,
    BitString.eval_sampleList, uniformList_eq_map_ofFn, ProbComp.eval_bind, ProbComp.eval_pure,
    pmf_norm, Function.comp_def]
  rw [PMF.bind_comm (ProbComp.eval A_t.coins)]
  apply PMF.bind_congr_on_support
  rintro ⟨pk, sk⟩ hkeys
  have hfit' := hfit n pk sk hkeys
  -- Encapsulation equivalence against `P.withRO`!
  have hEncaps : ProbComp.eval ((P.withRO keyLen n (P.encaps keyLen n pk)).run {}) =
      (ProbComp.eval (ProbComp.uniform (BitString (P.msgLen n)))).bind fun mStar =>
      (ProbComp.eval (ProbComp.uniform (BitString (P.coinLen n)))).bind fun rStar =>
      (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun kReal =>
        PMF.pure ((((P.finitePKE n).encDet pk mStar rStar).val, List.ofFn kReal),
          foCacheRep P keyLen n
            ⟨[(mStar, rStar)],
              [((false, mStar, (P.finitePKE n).encDet pk mStar rStar), kReal)]⟩) := by
    rw [WordPKE.withRO, ProbOracleComp.eval_run_interpret_eq_runWith]
    simp only [WordPKE.encaps, ProbOracleComp.runWith_sample_bind, BitString.eval_sampleList,
      uniformList_eq_map_ofFn, PMF.bind_map]
    congr 1 with mStar : 1
    have hG : ProbOracleComp.runWith (fun q st => ProbComp.eval (P.roWordOracle keyLen n q st))
        (P.queryG n (List.ofFn mStar)) {} =
        (ProbComp.eval (ProbComp.uniform (BitString (P.coinLen n)))).map fun r =>
          (List.ofFn r, { gCache := [(List.ofFn mStar, List.ofFn r)] }) := by
      simp only [WordPKE.queryG, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        WordPKE.roWordOracle, List.length_ofFn, ↓reduceIte, roHashG, RandomOracle.zoomStateT,
        memoize, List.lookup, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
        uniformList_eq_map_ofFn, _root_.PMF.map, _root_.PMF.bind_bind, _root_.PMF.pure_bind,
        Function.comp_def]
      congr 1; funext r
      simp [List.take_of_length_le (show (List.ofFn r).length ≤ P.coinLen n by simp)]
    simp only [Function.comp_def, ProbOracleComp.runWith_bind, hG, PMF.bind_map]
    congr 1 with rStar : 1
    have hc := hfit' _ _ (List.length_ofFn (f := mStar)) (List.length_ofFn (f := rStar))
    have hx : P.isHQuery n (encHQuery (false, List.ofFn mStar,
        P.encDet n pk (List.ofFn mStar) (List.ofFn rStar))) = true := by
      unfold WordPKE.isHQuery; rw [hQueryDecoder.decode_enc]; simp [hc]
    simp only [queryH, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      WordPKE.roWordOracle, hx, ↓reduceIte, hQueryDecoder.decode_enc, ProbOracleComp.runWith_pure,
      roHashH, RandomOracle.zoomStateT, memoize, List.lookup, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, uniformList_eq_map_ofFn, _root_.PMF.map,
      _root_.PMF.bind_bind, _root_.PMF.pure_bind, Function.comp_def]
    congr 1 with kReal : 1
    simp only [foCacheRep, WordPKE.finitePKE, mlkemFoHKeyEmb, mlkemOfFnEmb,
      Function.Embedding.prodMap, Function.Embedding.refl, Function.Embedding.subtype_apply,
      Function.Embedding.coeFn_mk, Prod.map, List.map, id_eq, WordPKE.toCiphertext_val hc,
      List.take_of_length_le (show (List.ofFn kReal).length ≤ keyLen n by simp)]
  simp only [hEncaps, pmf_norm]
  have hrun (fallback : BitString (P.msgLen n)) (mStar : BitString (P.msgLen n))
      (rStar : BitString (P.coinLen n)) (kReal kRand : BitString (keyLen n)) :
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n ⟨sk, pk, List.ofFn fallback⟩)
            ((P.finitePKE n).encDet pk mStar rStar).val))
        (mlkemToFoWordAdversary P H hkLen seedLen keyLen A n
          (Encryption.encKEMChallenge (pk, if b = true then List.ofFn kRand else List.ofFn kReal,
            ((P.finitePKE n).encDet pk mStar rStar).val)))).run
        (foCacheRep P keyLen n ⟨[(mStar, rStar)],
          [((false, mStar, (P.finitePKE n).encDet pk mStar rStar), kReal)]⟩))).bind
        (fun p => _root_.PMF.pure p.1) =
      (ProbComp.eval A_t.coins).bind fun ω =>
      (mlkemGTable (P.finitePKE n) S.sampleKey).bind fun gAux =>
      (mlkemJTable S.sampleKey).bind fun jTbl =>
      (pi (Function.update (fun _ : BitString (P.msgLen n) => ProbComp.eval S.pke.sampleCoins)
        mStar (_root_.PMF.pure rStar))).bind fun G_fo =>
      (pi (Function.update (fun _ : Bool × BitString (P.msgLen n) × P.Ciphertext n =>
        ProbComp.eval S.sampleKey) (false, mStar, (P.finitePKE n).encDet pk mStar rStar)
        (_root_.PMF.pure kReal))).bind fun H_fo =>
        OracleComp.interpret (S.eagerHandler G_fo H_fo ⟨sk, pk, fallback⟩
            ((P.finitePKE n).encDet pk mStar rStar))
          (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
            (A_t.run ω
              ⟨pk, (P.finitePKE n).encDet pk mStar rStar, if b then kRand else kReal⟩)) := by
    have hite : (if b = true then List.ofFn kRand else List.ofFn kReal) =
        List.ofFn (if b = true then kRand else kReal) := by cases b <;> rfl
    have hflat : (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n ⟨sk, pk, List.ofFn fallback⟩)
            ((P.finitePKE n).encDet pk mStar rStar).val))
        (mlkemToFoWordAdversary P H hkLen seedLen keyLen A n
          (Encryption.encKEMChallenge (pk, List.ofFn (if b = true then kRand else kReal),
            ((P.finitePKE n).encDet pk mStar rStar).val)))).run
        (foCacheRep P keyLen n ⟨[(mStar, rStar)],
          [((false, mStar, (P.finitePKE n).encDet pk mStar rStar), kReal)]⟩))).map Prod.fst =
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval do
            let res ← (OracleComp.interpret
              (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
                (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n ⟨sk, pk, List.ofFn fallback⟩)
                  ((P.finitePKE n).encDet pk mStar rStar).val))
              (mlkemToFoWordHandler P H hkLen seedLen keyLen
                (n, Encryption.encKEMChallenge (pk, List.ofFn (if b = true then kRand else kReal),
                  ((P.finitePKE n).encDet pk mStar rStar).val)) q st.1)).run st.2
            return (res.1.1, (res.1.2, res.2)))
          (A n (Encryption.encKEMChallenge (pk, List.ofFn (if b = true then kRand else kReal),
            ((P.finitePKE n).encDet pk mStar rStar).val)))
          (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (foCacheRep P keyLen n)
            ({ gCache := [], jCache := [] }, ⟨[(mStar, rStar)],
              [((false, mStar, (P.finitePKE n).encDet pk mStar rStar), kReal)]⟩))).map
          Prod.fst := by
      have hr := run_interpret_mlkemToFoWord
        (mlkemToFoWordHandler P H hkLen seedLen keyLen
          (n, Encryption.encKEMChallenge (pk, List.ofFn (if b = true then kRand else kReal),
            ((P.finitePKE n).encDet pk mStar rStar).val)))
        (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n ⟨sk, pk, List.ofFn fallback⟩)
          ((P.finitePKE n).encDet pk mStar rStar).val)
        (A n (Encryption.encKEMChallenge (pk, List.ofFn (if b = true then kRand else kReal),
          ((P.finitePKE n).encDet pk mStar rStar).val)))
        ([], [])
        (foCacheRep P keyLen n ⟨[(mStar, rStar)],
          [((false, mStar, (P.finitePKE n).encDet pk mStar rStar), kReal)]⟩)
      simp only [mlkemToFoWordAdversary, OracleComp.interpret_bind, OracleComp.interpret_pure,
        StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, _root_.PMF.map,
        _root_.PMF.bind_bind, _root_.PMF.pure_bind, Function.comp_def] at hr ⊢
      exact hr
    have hct : ((P.finitePKE n).encDet pk mStar rStar).val =
        P.encDet n pk (List.ofFn mStar) (List.ofFn rStar) :=
      WordPKE.toCiphertext_val (hfit' _ _ (by simp) (by simp))
    have hrep := hreplay pk ((P.finitePKE n).encDet pk mStar rStar)
      (if b then kRand else kReal)
      (by rw [hct]; exact mem_support_mlkemChallengeWords P keyLen hkeys mStar rStar _)
      (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (foCacheRep P keyLen n))
      (mlkemToFoLazyHandler P hkLen seedLen keyLen n H_typed pk ⟨sk, pk, fallback⟩
        ((P.finitePKE n).encDet pk mStar rStar))
      (fun q st => do
        let res ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n ⟨sk, pk, List.ofFn fallback⟩)
              ((P.finitePKE n).encDet pk mStar rStar).val))
          (mlkemToFoWordHandler P H hkLen seedLen keyLen
            (n, Encryption.encKEMChallenge (pk, List.ofFn (if b = true then kRand else kReal),
              ((P.finitePKE n).encDet pk mStar rStar).val)) q st.1)).run st.2
        return (res.1.1, (res.1.2, res.2)))
      (fun op w => represents_mlkemToFoWordComposed P H hkLen seedLen keyLen n pk
        ⟨sk, pk, fallback⟩ hfit' rfl
        (hHlen n pk) ((P.finitePKE n).encDet pk mStar rStar) (if b then kRand else kReal) op w)
      ({ gCache := [], jCache := [] }, ⟨[(mStar, rStar)],
        [((false, mStar, (P.finitePKE n).encDet pk mStar rStar), kReal)]⟩)
    rw [mlkemToFoLazyHandler] at hrep
    change (_root_.PMF.map Prod.fst _ = _)
    rw [hite, hflat, hrep, _root_.PMF.map_bind]
    congr 1 with ω : 1
    rw [_root_.PMF.map_comp]
    exact eval_mlkemToFoLazy_eq_eager S H_typed pk ⟨sk, pk, fallback⟩
      ((P.finitePKE n).encDet pk mStar rStar) mStar rStar kReal (A_t.run ω ⟨pk,
        (P.finitePKE n).encDet pk mStar rStar, if b then kRand else kReal⟩)
  simp_rw [hrun]
  -- Hoist `A_t.coins`, `fallback`, `gAux`, `jTbl`, and fold `bind_pi_update`!
  pmf_hoist (ProbComp.eval A_t.coins); congr 1 with ω : 1
  congr 1 with fallback : 1
  let dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)) := ⟨sk, pk, fallback⟩
  pmf_hoist (mlkemGTable (P.finitePKE n) S.sampleKey); congr 1 with gAux : 1
  pmf_hoist (mlkemJTable S.sampleKey); congr 1 with jTbl : 1
  dsimp only [S, WordPKE.finiteScheme]
  pmf_hoist (ProbComp.eval (ProbComp.uniform (BitString (P.msgLen n)))); congr 1 with mStar : 1
  have hpiH (rStar : BitString (P.coinLen n)) :
      (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind (fun kReal =>
        (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun kRand =>
        (pi (Function.update (fun _ => ProbComp.eval (P.finitePKE n).sampleCoins) mStar
          (_root_.PMF.pure rStar))).bind fun G_fo =>
        (pi (Function.update (fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
          (false, mStar, (P.finitePKE n).encDet pk mStar rStar)
          (_root_.PMF.pure kReal))).bind fun H_fo =>
          OracleComp.interpret (S.eagerHandler G_fo H_fo dk ((P.finitePKE n).encDet pk mStar rStar))
            (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
              (A_t.run ω ⟨pk, (P.finitePKE n).encDet pk mStar rStar,
                if b then kRand else kReal⟩))) =
      (pi (Function.update (fun _ => ProbComp.eval (P.finitePKE n).sampleCoins) mStar
          (_root_.PMF.pure rStar))).bind fun G_fo =>
        (S.keyTable (Bool × BitString (P.msgLen n) × P.Ciphertext n)).bind fun H_fo =>
        (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun kRand =>
          OracleComp.interpret (S.eagerHandler G_fo H_fo dk ((P.finitePKE n).encDet pk mStar rStar))
            (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
              (A_t.run ω ⟨pk, (P.finitePKE n).encDet pk mStar rStar,
                if b then kRand else
                  H_fo (false, mStar, (P.finitePKE n).encDet pk mStar rStar)⟩)) := by
    have hsw : ∀ kReal : BitString (keyLen n),
        ((ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun kRand =>
          (pi (Function.update (fun _ => ProbComp.eval (P.finitePKE n).sampleCoins) mStar
            (_root_.PMF.pure rStar))).bind fun G_fo =>
          (pi (Function.update (fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
            (false, mStar, (P.finitePKE n).encDet pk mStar rStar)
            (_root_.PMF.pure kReal))).bind fun H_fo =>
            OracleComp.interpret
              (S.eagerHandler G_fo H_fo dk ((P.finitePKE n).encDet pk mStar rStar))
              (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
                (A_t.run ω ⟨pk, (P.finitePKE n).encDet pk mStar rStar,
                  if b then kRand else kReal⟩))) =
        (pi (Function.update (fun _ => ProbComp.eval (P.finitePKE n).sampleCoins) mStar
          (_root_.PMF.pure rStar))).bind fun G_fo =>
        (pi (Function.update (fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
          (false, mStar, (P.finitePKE n).encDet pk mStar rStar)
          (_root_.PMF.pure kReal))).bind fun H_fo =>
        (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun kRand =>
          OracleComp.interpret (S.eagerHandler G_fo H_fo dk ((P.finitePKE n).encDet pk mStar rStar))
            (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
              (A_t.run ω ⟨pk, (P.finitePKE n).encDet pk mStar rStar,
                if b then kRand else kReal⟩)) := by
      intro kReal
      rw [PMF.bind_comm]
      congr 1 with G_fo : 1
      exact PMF.bind_comm _ _ _
    simp_rw [hsw]
    pmf_hoist (pi (Function.update (fun _ => ProbComp.eval (P.finitePKE n).sampleCoins) mStar
      (_root_.PMF.pure rStar)))
    congr 1 with G_fo : 1
    exact bind_pi_update (fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
      (false, mStar, (P.finitePKE n).encDet pk mStar rStar) fun kReal H_fo =>
        (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun kRand =>
          OracleComp.interpret (S.eagerHandler G_fo H_fo dk ((P.finitePKE n).encDet pk mStar rStar))
            (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
              (A_t.run ω ⟨pk, (P.finitePKE n).encDet pk mStar rStar,
                if b then kRand else kReal⟩))
  dsimp only [S, WordPKE.finiteScheme, dk] at hpiH ⊢
  rw [congrArg (PMF.bind (ProbComp.eval (ProbComp.uniform (BitString (P.coinLen n)))))
    (funext hpiH)]
  exact bind_pi_update (fun _ => ProbComp.eval S.pke.sampleCoins) mStar fun rStar G_fo =>
    (S.keyTable (Bool × BitString (P.msgLen n) × P.Ciphertext n)).bind fun H_fo =>
    (ProbComp.eval S.sampleKey).bind fun kRand =>
      OracleComp.interpret (S.eagerHandler G_fo H_fo dk ((P.finitePKE n).encDet pk mStar rStar))
        (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
          (A_t.run ω ⟨pk, (P.finitePKE n).encDet pk mStar rStar,
            if b then kRand else H_fo (false, mStar, (P.finitePKE n).encDet pk mStar rStar)⟩))

private theorem mlkem_advantage_word_le {P : WordPKE} {H : ℕ → List Bool → List Bool}
    {hkLen seedLen keyLen : ℕ → ℕ} (hfit : P.CiphertextFits)
    (hHlen : ∀ n pk, (H n pk).length = hkLen n) (n : ℕ) [Finite (P.Ciphertext n)]
    {A : ℕ → List Bool → WordOracleComp MLKEMWordOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ)
    (hreplay : MLKEMReplays P hkLen seedLen keyLen n A machine c d keyC keyD) :
    ((Game.advantage
        (ProbComp.eval (mlkemRomIndCcaGameWord P H hkLen seedLen keyLen A false n))
        (ProbComp.eval (mlkemRomIndCcaGameWord P H hkLen seedLen keyLen A true n)) : ℝ≥0) : ℝ) ≤
        (((Game.advantage
          (ProbComp.eval (P.romIndCcaGameWord keyLen
            (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) false n))
          (ProbComp.eval (P.romIndCcaGameWord keyLen
            (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) true n)) +
          2 * (savedCoinBudget c d keyC keyD n : ℝ≥0) * ((2 : ℝ≥0) ^ seedLen n)⁻¹ +
          2 * (savedCoinBudget c d keyC keyD n : ℝ≥0) * ((2 : ℝ≥0) ^ P.msgLen n)⁻¹ : ℝ≥0) :
          ℝ)) := by
  let : Fintype (P.Ciphertext n) := Fintype.ofFinite _
  have hq_t := mlkemSavedCoinAdversary_queryBounds P hkLen seedLen keyLen machine c d keyC keyD n
  have hAdv := mlkemTransform_indCcaRomAdvantage_le_fo (P.finitePKE n)
    (ProbComp.uniform (BitString (P.msgLen n))) (ProbComp.uniform (BitString (seedLen n)))
    (ProbComp.uniform (BitString (keyLen n)))
    (fun pk => BitString.ofList (hkLen n) (H n pk))
    (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n) hq_t
    (pMsg := ((2 : ℝ≥0) ^ P.msgLen n)⁻¹) (fun m => by
      simp [ProbComp.eval_uniform, Fintype.card_pi, Fintype.card_bool])
    (pSeed := ((2 : ℝ≥0) ^ seedLen n)⁻¹) (fun z => by
      simp [ProbComp.eval_uniform, Fintype.card_pi, Fintype.card_bool])
  have hscheme : P.finiteScheme keyLen n =
      ⟨P.finitePKE n, ProbComp.uniform (BitString (P.msgLen n)),
        ProbComp.uniform (BitString (keyLen n))⟩ := rfl
  dsimp only [mlkemIndCcaRomAdvantage, Experiment.advantage] at hAdv
  rw [← hscheme] at hAdv
  rw [← eval_mlkemRomIndCcaGameWord_eq hfit hHlen machine c d keyC keyD hreplay false,
    ← eval_mlkemRomIndCcaGameWord_eq hfit hHlen machine c d keyC keyD hreplay true,
    ← eval_romIndCcaGameWord_mlkemToFo_eq hfit hHlen machine c d keyC keyD hreplay false,
    ← eval_romIndCcaGameWord_mlkemToFo_eq hfit hHlen machine c d keyC keyD hreplay true] at hAdv
  push_cast
  exact hAdv

/-- **Word-level ROM IND-CCA2 security of `MLKEMTransform`** from any `WordPKE.INDCPA` family. -/
theorem mlkem_rom_indcca2_of_indCPA {P : WordPKE} (hcpa : P.INDCPA) (hP : P.IsEfficient)
    (hfit : P.CiphertextFits) {H : ℕ → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : ℕ × List Bool => H p.1 p.2)
      (encPair encUnary encBits) encBits)
    {hkLen seedLen keyLen : ℕ → ℕ} (hHlen : ∀ n pk, (H n pk).length = hkLen n)
    (hhk : ComputableInPolyTime hkLen encUnary encUnary)
    (hseed : ComputableInPolyTime seedLen encUnary encUnary)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {δ : ℕ → ℝ≥0} (hδ : P.DeltaCorrect δ) (hδneg : Negligible δ)
    (hmsgNeg : Negligible fun n => ((2 : ℝ≥0) ^ P.msgLen n)⁻¹)
    (hseedNeg : Negligible fun n => ((2 : ℝ≥0) ^ seedLen n)⁻¹) :
    MLKEMROMINDCCA P H hkLen seedLen keyLen := by
  intro A hA
  obtain ⟨k, Control, _, machine, c, d, keyC, keyD, hreplay⟩ :=
    exists_mlkemSavedCoins hP hkeyLen hkLen seedLen hA
  have hfoNeg : Negligible (fun n => Game.advantage
      (ProbComp.eval (P.romIndCcaGameWord keyLen
        (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) false n))
      (ProbComp.eval (P.romIndCcaGameWord keyLen
        (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) true n))) :=
    (WordPKE.INDCPA.romINDCCA hcpa hP hkeyLen hfit hδ hδneg hmsgNeg)
      (mlkemToFoWordAdversary P H hkLen seedLen keyLen A)
      (isOraclePPT_mlkemToFoWordAdversary hP hH hhk hseed hkeyLen hA)
  let q := savedCoinBudget c d keyC keyD
  have hqPoly : PolynomiallyBounded q := polynomiallyBounded_savedCoinBudget c d keyC keyD
  have hbound : Negligible fun n =>
      (Game.advantage
        (ProbComp.eval (P.romIndCcaGameWord keyLen
          (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) false n))
        (ProbComp.eval (P.romIndCcaGameWord keyLen
          (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) true n)) +
        2 * (q n : ℝ≥0) * ((2 : ℝ≥0) ^ seedLen n)⁻¹ +
        2 * (q n : ℝ≥0) * ((2 : ℝ≥0) ^ P.msgLen n)⁻¹) := by
    negligible
  negligible using fun n =>
    @mlkem_advantage_word_le P H hkLen seedLen keyLen hfit hHlen n inferInstance
      A k Control machine c d keyC keyD (hreplay n)

/-- **Asymptotic FIPS 203 ML-KEM ROM IND-CCA2 Security from Decision Module-LWE**:
for any polynomial-time K-PKE parameter family `P` satisfying the two Module-LWE assumptions,
exponential message/seed space, and polynomial-rate K-PKE Hoeffding failure bounds, the word-level
`MLKEMTransform` family is ROM IND-CCA2 secure. -/
theorem mlkem_rom_indcca2_of_moduleLWE {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams)
    (hkey : DecisionModuleLWEWith (fun κ => (P κ).k) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁)
      (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁))
    (hct : DecisionModuleLWEWith (fun κ => (P κ).k + 1) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁)
      (fun κ => cbdLaw ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂))
    {B : ℕ → ℕ} {B₁ B₂ : ℕ → ℝ}
    (hB : ∀ κ, 4 * B κ + 2 < (P κ).q)
    (hsum : ∀ κ, B₁ κ + B₂ κ + (P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).dv + 1)) ≤ B κ)
    (hB₁ : ∀ κ, 0 < B₁ κ) (hB₂ : ∀ κ, 0 < B₂ κ)
    (htail1 : ∀ κ, (P κ).k * (P κ).n * (P κ).η₁ * (P κ).η₁ ≠ 0 →
      (κ : ℝ) ≤ B₁ κ ^ 2 / ((P κ).k * (P κ).n * (P κ).η₁ * (P κ).η₁ ^ 2))
    (htail2 : ∀ κ,
      (P κ).k * (P κ).n * (P κ).η₁ * ((P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).du + 1))) ≠ 0 →
      (κ : ℝ) ≤ B₂ κ ^ 2 /
        ((P κ).k * (P κ).n * (P κ).η₁ * ((P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).du + 1))) ^ 2))
    {H : ℕ → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : ℕ × List Bool => H p.1 p.2)
      (encPair encUnary encBits) encBits)
    {hkLen seedLen keyLen : ℕ → ℕ} (hHlen : ∀ n pk, (H n pk).length = hkLen n)
    (hhk : ComputableInPolyTime hkLen encUnary encUnary)
    (hseed : ComputableInPolyTime seedLen encUnary encUnary)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hmsgNeg : Negligible fun κ => ((2 : ℝ≥0) ^ (P κ).n)⁻¹)
    (hseedNeg : Negligible fun κ => ((2 : ℝ≥0) ^ seedLen κ)⁻¹) :
    MLKEMROMINDCCA (kpke P) H hkLen seedLen keyLen :=
  have ⟨hδ, hδneg⟩ := mlkem_family_deltaCorrect_negligible hP hB hsum hB₁ hB₂ htail1 htail2
  mlkem_rom_indcca2_of_indCPA (mlkem_kpke_indcpa_of_moduleLWE hP hkey hct)
    (kpke_isEfficient hP) (kpke_ciphertextFits P) hH hHlen hhk hseed hkeyLen hδ hδneg
    hmsgNeg hseedNeg

end AsymptoticMLKEMCCA

/-! ## Section 5: Concrete Non-Vacuity Witnesses (`mlkem512`/`768`/`1024` & Zero-Failure Family) -/

section ConcreteWitnesses

/-- Every FIPS 203 standard parameter set (`mlkem512`, `mlkem768`, `mlkem1024`) has `NeZero P.q`. -/
theorem standard_params_neZero_q {P : Params} (h : P.IsStandard) : NeZero P.q :=
  ⟨by rcases h with rfl | rfl | rfl <;> decide⟩

/-- The threshold choice `B = 831, B₁ = 310, B₂ = 415` satisfies `4 * B + 2 < P.q` and the
noise-sum budget for every FIPS 203 standard parameter set. -/
theorem standard_params_budget {P : Params} (h : P.IsStandard) :
    4 * 831 + 2 < P.q ∧
      (310 : ℝ) + 415 + P.η₂ + roundDiv P.q (2 ^ (P.dv + 1)) ≤ 831 := by
  rcases h with rfl | rfl | rfl <;> norm_num [mlkem512, mlkem768, mlkem1024, roundDiv]

/-- Non-vacuity of the FIPS 203 failure bound: for `mlkem512`, `mlkem768`, and `mlkem1024` at
thresholds `(B₁, B₂) = (310, 415)`, the certified failure bound `mlkemDeltaBound P 310 415` is
strictly below `1`. -/
theorem standard_params_deltaBound_lt_one {P : Params} (h : P.IsStandard) :
    mlkemDeltaBound P 310 415 < 1 := by
  have hexp_ge : (1024 : ℝ) < Real.exp ((139 : ℝ) / 20) := by
    have hpow : (1024 : ℝ) <
        ∑ i ∈ Finset.range 14, ((139 : ℝ) / 20) ^ i / (Nat.factorial i : ℝ) := by
      norm_num [Finset.sum_range_succ]
    exact hpow.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  have hexp_inv {x : ℝ} (hx : (139 : ℝ) / 20 ≤ x) : Real.exp (-x) < (1024 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by positivity) (hexp_ge.trans_le (Real.exp_le_exp.mpr hx))
  have hx1 : (139 : ℝ) / 20 ≤
      (310 : ℝ) ^ 2 / ((P.k : ℝ) * P.n * P.η₁ * (P.η₁ : ℝ) ^ 2) := by
    rcases h with rfl | rfl | rfl <;> norm_num [mlkem512, mlkem768, mlkem1024]
  have hx2 : (139 : ℝ) / 20 ≤
      (415 : ℝ) ^ 2 / ((P.k : ℝ) * P.n * P.η₁ *
        ((P.η₂ : ℝ) + roundDiv P.q (2 ^ (P.du + 1))) ^ 2) := by
    rcases h with rfl | rfl | rfl <;> norm_num [mlkem512, mlkem768, mlkem1024, roundDiv]
  have hne1 : P.k * P.n * P.η₁ * P.η₁ ≠ 0 := by
    rcases h with rfl | rfl | rfl <;> decide
  have hne2 : P.k * P.n * P.η₁ * (P.η₂ + roundDiv P.q (2 ^ (P.du + 1))) ≠ 0 := by
    rcases h with rfl | rfl | rfl <;> norm_num [mlkem512, mlkem768, mlkem1024, roundDiv]
  have hn : P.n = 256 := h.bounds.1
  dsimp only [mlkemDeltaBound, cbdInnerTail]
  simp only [hne1, ↓reduceIte, hne2]
  rw [hn]
  push_cast
  have ht1 : Real.exp (-(310 : ℝ) ^ 2 / ((P.k : ℝ) * 256 * P.η₁ * (P.η₁ : ℝ) ^ 2)) <
      (1024 : ℝ)⁻¹ := by
    rw [neg_div]; exact hexp_inv (by simpa [hn] using hx1)
  have ht2 : Real.exp (-(415 : ℝ) ^ 2 /
      ((P.k : ℝ) * 256 * P.η₁ * ((P.η₂ : ℝ) + roundDiv P.q (2 ^ (P.du + 1))) ^ 2)) <
      (1024 : ℝ)⁻¹ := by
    rw [neg_div]; exact hexp_inv (by simpa [hn] using hx2)
  linarith

/-- **Non-vacuous concrete FIPS 203 instantiation**: for every approved parameter set `P`
(`mlkem512`, `mlkem768`, `mlkem1024`), `mlkem_concrete_indcca2_le` yields an explicit Module-LWE
ROM IND-CCA2 bound with certified decryption-failure bound `mlkemDeltaBound P 310 415 < 1`. -/
theorem mlkem_standard_indcca2_le {P : Params} (h : P.IsStandard)
    (H : PublicKey P → Fin 256 → Bool)
    (A : MLKEMRandomizedROAdversary (PublicKey P) (Fin P.n → Bool) (Coins P)
      (Fin 256 → Bool) (Fin 256 → Bool) (Ciphertext P) (Fin 256 → Bool))
    {qG qJ : ℕ} (hq : A.QueryBounds qG qJ) :
    haveI : NeZero P.q := standard_params_neZero_q h
    let pke := toExplicitCoinPKE P
    let S : Scheme (PublicKey P) (SecretKey P) (Fin P.n → Bool) (Coins P)
      (Ciphertext P) (Fin 256 → Bool) :=
      ⟨pke, ProbComp.uniform (Fin P.n → Bool), ProbComp.uniform (Fin 256 → Bool)⟩
    let cred := S.romCpaReduction (mlkemToFoAdversary pke.encDet pke.sampleCoins
      (ProbComp.uniform (Fin 256 → Bool)) H A)
    (mlkemIndCcaRomAdvantage pke (ProbComp.uniform (Fin P.n → Bool))
        (ProbComp.uniform (Fin 256 → Bool)) (ProbComp.uniform (Fin 256 → Bool)) H A : ℝ) ≤
      2 * ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)) (mlweKeyReduction P cred false) : ℝ) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂)) (mlweReduction P cred false) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)) (mlweKeyReduction P cred true) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂)) (mlweReduction P cred true)) +
        2 * (qJ : ℝ) / 2 ^ 256 + 4 * (qG : ℝ) / 2 ^ 256 +
        2 * ((2 * qG + 1 : ℕ) : ℝ) * mlkemDeltaBound P 310 415 ∧
      mlkemDeltaBound P 310 415 < 1 := by
  have : NeZero P.q := standard_params_neZero_q h
  have ⟨hB, hsum⟩ := standard_params_budget h
  have hmain := mlkem_concrete_indcca2_le P H A hq hB hsum (by norm_num) (by norm_num)
  rw [show (2 : ℝ) ^ P.n = 2 ^ 256 by rw [h.bounds.1]] at hmain
  exact ⟨hmain, standard_params_deltaBound_lt_one h⟩

/-- Toy zero-failure ML-KEM parameter family verifying `4 * B + 2 < P.q` deterministically
(`δ = 0`). -/
@[expose] def toyZeroFailParams (κ : ℕ) : Params :=
  { n := κ + 2
    q := 16 * (κ + 2) + 32
    k := 1
    η₁ := 1
    η₂ := 1
    du := κ + 10
    dv := κ + 10 }

theorem toyZeroFailParams_neZero_q (κ : ℕ) : NeZero (toyZeroFailParams κ).q :=
  ⟨by simp [toyZeroFailParams]⟩

theorem toyZeroFailParams_roundDiv_eq_zero (κ : ℕ) :
    roundDiv (toyZeroFailParams κ).q (2 ^ ((toyZeroFailParams κ).du + 1)) = 0 ∧
      roundDiv (toyZeroFailParams κ).q (2 ^ ((toyZeroFailParams κ).dv + 1)) = 0 := by
  have hpow : 2 * (16 * (κ + 2) + 32) < 2 ^ (κ + 11) := by
    induction κ with
    | zero => decide
    | succ κ ih =>
      have : 2 * (16 * (κ + 1 + 2) + 32) ≤ 2 * (2 * (16 * (κ + 2) + 32)) := by omega
      calc 2 * (16 * (κ + 1 + 2) + 32)
          ≤ 2 * (2 * (16 * (κ + 2) + 32)) := this
        _ < 2 * 2 ^ (κ + 11) := by omega
        _ = 2 ^ (κ + 1 + 11) := by ring
  have hr : roundDiv (16 * (κ + 2) + 32) (2 ^ (κ + 11)) = 0 := by
    unfold roundDiv; exact Nat.div_eq_of_lt (by omega)
  simp only [toyZeroFailParams]
  exact ⟨hr, hr⟩

/-- Exact deterministic noise margin `4 * mlkemDetNoiseBound (toyZeroFailParams κ) + 2 < q`. -/
theorem toyZeroFailParams_detNoise_lt (κ : ℕ) :
    4 * mlkemDetNoiseBound (toyZeroFailParams κ) + 2 < (toyZeroFailParams κ).q := by
  have hr := toyZeroFailParams_roundDiv_eq_zero κ
  dsimp only [mlkemDetNoiseBound]
  rw [hr.1, hr.2]
  simp only [toyZeroFailParams]
  omega

/-- The `toyZeroFailParams` family is computable in polynomial time (`encUnary → encParams`). -/
theorem toyZeroFailParams_computable :
    ComputableInPolyTime toyZeroFailParams encUnary encParams := by
  fun_prop [toyZeroFailParams]

/-- Exact (`δ = 0`) correctness witness for `toExplicitCoinPKE (toyZeroFailParams κ)`. -/
theorem toyZeroFail_deltaCorrect_zero (κ : ℕ) :
    haveI := toyZeroFailParams_neZero_q κ
    (toExplicitCoinPKE (toyZeroFailParams κ)).DeltaCorrect 0 := by
  have := toyZeroFailParams_neZero_q κ
  exact mlkem_perfect_deltaCorrect_zero (toyZeroFailParams κ) (toyZeroFailParams_detNoise_lt κ)

/-- Exact (`δ = 0`) correctness witness for `(kpke toyZeroFailParams).finitePKE κ`. -/
theorem toyZeroFail_word_deltaCorrect_zero (κ : ℕ) :
    haveI := toyZeroFailParams_neZero_q κ
    ((kpke toyZeroFailParams).finitePKE κ).DeltaCorrect 0 := by
  have := toyZeroFailParams_neZero_q κ
  exact mlkem_word_perfect_deltaCorrect_zero toyZeroFailParams κ (toyZeroFailParams_detNoise_lt κ)

/-- Concrete zero-failure (`δ = 0`) ROM IND-CCA2 bound for `toyZeroFailParams κ`: the
decryption-failure penalty vanishes identically. -/
theorem toyZeroFail_indcca2_zeroFail_le (κ : ℕ)
    (H : PublicKey (toyZeroFailParams κ) → Fin 256 → Bool)
    (A : MLKEMRandomizedROAdversary (PublicKey (toyZeroFailParams κ))
      (Fin (toyZeroFailParams κ).n → Bool) (Coins (toyZeroFailParams κ))
      (Fin 256 → Bool) (Fin 256 → Bool) (Ciphertext (toyZeroFailParams κ)) (Fin 256 → Bool))
    {qG qJ : ℕ} (hq : A.QueryBounds qG qJ) :
    haveI := toyZeroFailParams_neZero_q κ
    let P := toyZeroFailParams κ
    let pke := toExplicitCoinPKE P
    let S : Scheme (PublicKey P) (SecretKey P) (Fin P.n → Bool) (Coins P)
      (Ciphertext P) (Fin 256 → Bool) :=
      ⟨pke, ProbComp.uniform (Fin P.n → Bool), ProbComp.uniform (Fin 256 → Bool)⟩
    let cred := S.romCpaReduction (mlkemToFoAdversary pke.encDet pke.sampleCoins
      (ProbComp.uniform (Fin 256 → Bool)) H A)
    (mlkemIndCcaRomAdvantage pke (ProbComp.uniform (Fin P.n → Bool))
        (ProbComp.uniform (Fin 256 → Bool)) (ProbComp.uniform (Fin 256 → Bool)) H A : ℝ) ≤
      2 * (S.pke.cpaAdvantage cred : ℝ) +
        2 * (qJ : ℝ) / 2 ^ 256 + 4 * (qG : ℝ) / 2 ^ (κ + 2) := by
  have := toyZeroFailParams_neZero_q κ
  have hseed : ∀ z : Fin 256 → Bool,
      ProbComp.eval (ProbComp.uniform (Fin 256 → Bool)) z ≤ ((2 : ℝ≥0) ^ 256)⁻¹ := by
    intro z; rw [ProbComp.eval_uniform, PMF.uniformOfFintype_apply]; norm_num
  have hm := mlkemTransform_indCcaRomAdvantage_le (toExplicitCoinPKE (toyZeroFailParams κ))
    (ProbComp.uniform (Fin (toyZeroFailParams κ).n → Bool))
    (ProbComp.uniform (Fin 256 → Bool)) (ProbComp.uniform (Fin 256 → Bool))
    H A hq (ProbComp.eval_uniform _) hseed (toyZeroFail_deltaCorrect_zero κ)
  have hcard : (Fintype.card (Fin (toyZeroFailParams κ).n → Bool) : ℝ) = 2 ^ (κ + 2) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num [toyZeroFailParams]
  have hdiv : 2 * (qJ : ℝ) * ((((2 : ℝ≥0) ^ 256)⁻¹ : ℝ≥0) : ℝ) = 2 * (qJ : ℝ) / 2 ^ 256 := by
    simp [div_eq_mul_inv]
  rw [hcard, hdiv, mul_zero, add_zero] at hm
  exact hm

end ConcreteWitnesses

end PaperLib.InformationTheory.Cryptography.LatticeEncryption
