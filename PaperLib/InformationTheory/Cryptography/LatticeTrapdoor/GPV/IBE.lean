/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
public import PaperLib.InformationTheory.Cryptography.LatticeTrapdoor.GPV.IBEEager
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance

/-!
# GPV '08 Dual-Regev IBE, ROM IND-ID-CPA Reduction to `DecisionLWE`, and Concrete Witnesses

This module formalizes the Gentry–Peikert–Vaikuntanathan identity-based encryption scheme
([GentryPeikertVaikuntanathan2008], Section 7.2) built from a `DualRegev.GPVTrapdoor`, proves
zero-error correctness (`gpvIBE_correct`), reduces adaptive random-oracle IND-ID-CPA security
directly to `DualRegev.advantage_game_le` (`DecisionLWE` with `m + 1` samples) via target-identity
index guessing (`q_1 + 1` factor) and trapdoor-free non-target simulation
(`gpvIBE_ind_id_cpa_advantage_le`), and supplies concrete non-vacuity parameter witnesses
(`witness_gpvIBE_params`, `witness_gpvIBE_small_margin`, `witness_gpvIBE_pigeonhole_bound`).

## Main Definitions

* `gpvIBE`: GPV '08 Dual-Regev `Cslib.Crypto.IBE` instantiation.

## Main Results

* `gpvIBE_correct`: zero-error `IBE.Correct` under `4 * (m * (bound * η) + η) < 2 ^ w`.
* `gpvIBE_ind_id_cpa_advantage_le`: concrete adaptive ROM IND-ID-CPA reduction to
  `DualRegev.advantage_game_le` (`(m + 1)`-sample `DecisionLWE` + `hidingError`).
* `witness_gpvIBE_params`: concrete non-vacuous MP12 instantiation (`n = 2, mbar = 4, w = 13,
  m = 30, bound = 26, η = 2`) proving `SamplesShortPreimages 26`, `IBE.Correct`, and
  `DualRegev.hidingError 2 30 13 = 1 / 4 < 1`.
* `witness_gpvIBE_small_margin`, `witness_gpvIBE_pigeonhole_bound`: verifies the small-parameter
  decryption margin `4 * (4 * (4 * 2) + 2) = 136 < 4096 = 2 ^ 12` and proves the counting lower
  bound `2 ^ (w * n) ≤ (2 * bound + 1) ^ m` for universal `SamplesShortPreimages`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New Cryptographic
  Constructions*, STOC 2008, Section 7.2][GentryPeikertVaikuntanathan2008].
-/

public section

namespace PaperLib.InformationTheory.Cryptography.LatticeTrapdoor

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev
open scoped BigOperators ENNReal NNReal Matrix

/-! ### GPV '08 Dual-Regev IBE Scheme and Zero-Error Correctness -/

/-- The GPV '08 Dual-Regev identity-based encryption scheme
([GentryPeikertVaikuntanathan2008], Section 7.2) built from a `DualRegev.GPVTrapdoor`. -/
@[expose] noncomputable def gpvIBE {n m w : ℕ} {Trapdoor ID : Type}
    (T : GPVTrapdoor n m w Trapdoor) (η : ℕ) (H : ID → Fin n → ZMod (2 ^ w)) :
    IBE (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) Trapdoor ID (Fin m → ℤ) Bool (Ciphertext m w) where
  setup := T.trapGen
  keyGen tr id := T.samplePre tr (H id)
  encrypt A id msg := DualRegev.encrypt η (A, H id) msg
  decrypt e c := some (DualRegev.decrypt e c)

/-- Zero-error correctness of `gpvIBE` under `T.SamplesShortPreimages bound` and the Dual-Regev
noise margin `4 * (m * (bound * η) + η) < 2 ^ w`. -/
theorem gpvIBE_correct {n m w bound η : ℕ} {Trapdoor ID : Type}
    (T : GPVTrapdoor n m w Trapdoor) (H : ID → Fin n → ZMod (2 ^ w))
    (hw : 0 < w) (hT : T.SamplesShortPreimages bound)
    (hmargin : 4 * (m * (bound * η) + η) < 2 ^ w) :
    (gpvIBE T η H).Correct := by
  intro keys hkeys id msg sk hsk ct hct
  obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := DualRegev.mem_support_encrypt hct
  exact congrArg some
    (DualRegev.GPVTrapdoor.decrypt_encryptWithCoins_extract T hT hkeys (H id) hsk msg s x x₀ hw hx
      hx₀ hmargin)

/-! ### Main Adaptive ROM IND-ID-CPA Reduction to `DualRegev.advantage_game_le` -/

private theorem gpvUnifPK_to_dualRegev_le (n m w η : ℕ) (drAdv : Encryption.Adversary) :
    Game.advantage
      (Encryption.publicKeyGame
        ((PMF.uniformOfFintype (PublicKey n m w)).map DualRegev.serializePublicKey)
        (fun _ => DualRegev.encryptSerialized n m w η) drAdv false 0)
      (Encryption.publicKeyGame
        ((PMF.uniformOfFintype (PublicKey n m w)).map DualRegev.serializePublicKey)
        (fun _ => DualRegev.encryptSerialized n m w η) drAdv true 0) ≤
    Encryption.advantage
      (Encryption.game (fun _ => DualRegev.keyGenSerialized n m w)
        (fun _ => DualRegev.encryptSerialized n m w η) drAdv) 0 +
      DualRegev.hidingError n m w := by
  let unifPK := (PMF.uniformOfFintype (PublicKey n m w)).map DualRegev.serializePublicKey
  let gReal (bit : Bool) : Game :=
    ProbComp.eval (Encryption.game (fun _ => DualRegev.keyGenSerialized n m w)
      (fun _ => DualRegev.encryptSerialized n m w η) drAdv bit 0)
  let gUnif (bit : Bool) : Game :=
    Encryption.publicKeyGame unifPK (fun _ => DualRegev.encryptSerialized n m w η) drAdv bit 0
  have hpk_dist : CloseTo ((ProbComp.eval (DualRegev.keyGen n m w)).map Prod.fst)
      (PMF.uniformOfFintype (PublicKey n m w))
      ((DualRegev.hidingError n m w / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, closeTo_ofReal_iff_dist_le (by positivity)]
    have hprod : PMF.uniformOfFintype (PublicKey n m w) =
        (do let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
            let u ← PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))
            return (A, u)) := (PMF.uniformOfFintype_prod _ _).symm
    rw [hprod]; simpa [DualRegev.hidingError] using DualRegev.dist_keyGen_uniform_le n m w
  have hgame_close (bit : Bool) :
      CloseTo (gReal bit) (gUnif bit) ((DualRegev.hidingError n m w / 2 : ℝ≥0) : ℝ≥0∞) := by
    dsimp only [gReal, gUnif]
    rw [Encryption.eval_game_eq_publicKeyGame, DualRegev.eval_keyGenSerialized_fst]
    unfold Encryption.publicKeyGame Encryption.publicKeyGameOn
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    have hmap : (ProbComp.eval (DualRegev.keyGen n m w)).map
        (fun keys => DualRegev.serializePublicKey keys.1) =
        ((ProbComp.eval (DualRegev.keyGen n m w)).map Prod.fst).map
          DualRegev.serializePublicKey := by
      rw [PMF.map_comp]; rfl
    rw [hmap]
    exact (hpk_dist.map DualRegev.serializePublicKey).bind_left _
  have hf := Game.closeTo_iff_advantage_le.mp (hgame_close false).symm
  have ht := Game.closeTo_iff_advantage_le.mp (hgame_close true).symm
  calc Game.advantage (gUnif false) (gUnif true)
      ≤ Game.advantage (gUnif false) (gReal false) +
          (Game.advantage (gReal false) (gReal true) +
            Game.advantage (gReal true) (gUnif true)) :=
        (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl (Game.advantage_triangle _ _ _))
    _ ≤ _ := by
        rw [Game.advantage_comm (gReal true)]
        refine (add_le_add hf (add_le_add le_rfl ht)).trans (le_of_eq ?_)
        change DualRegev.hidingError n m w / 2 +
          (Encryption.advantage _ 0 + DualRegev.hidingError n m w / 2) = _
        rw [add_comm (Encryption.advantage _ 0), ← add_assoc, add_halves, add_comm]

private theorem gpvGame4_to_unifPK_le {n m w η q_1 q_2 : ℕ} {ID : Type} [DecidableEq ID]
    (encID : ID ↪ List Bool) (preProg : ProbComp (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2) {ε_syn : ℝ≥0}
    (hsyn : ∀ A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)),
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (gpvSyndromeDist (ProbComp.eval preProg) A) ε_syn) :
    Game.advantage (gpvIBEGame4 (ProbComp.eval preProg) η q_1 adv false)
        (gpvIBEGame4 (ProbComp.eval preProg) η q_1 adv true) ≤
      Game.advantage
        (Encryption.publicKeyGame
          ((PMF.uniformOfFintype (PublicKey n m w)).map DualRegev.serializePublicKey)
          (fun _ => DualRegev.encryptSerialized n m w η)
          (gpvIBEToDualRegevAdversary (q_1 := q_1) encID preProg adv) false 0)
        (Encryption.publicKeyGame
          ((PMF.uniformOfFintype (PublicKey n m w)).map DualRegev.serializePublicKey)
          (fun _ => DualRegev.encryptSerialized n m w η)
          (gpvIBEToDualRegevAdversary (q_1 := q_1) encID preProg adv) true 0) + 2 * ε_syn := by
  let D := ProbComp.eval preProg
  let gSlot (b : Bool) := gpvIBEGamePreSlot D η q_1 (gpvSyndromeDist D) adv b
  let gUnif (b : Bool) := gpvIBEGamePreSlot D η q_1 (fun _ => PMF.uniformOfFintype _) adv b
  have h4_eq (b : Bool) : gpvIBEGame4 D η q_1 adv b = gSlot b :=
    (gpvIBE_game4_eq_game4a D adv hq b).trans (gpvIBE_game4a_eq_preSlot D adv hq b)
  have hslot_close (b : Bool) : CloseTo (gSlot b) (gUnif b) ε_syn :=
    CloseTo.bind_right _ fun A _ => (hsyn A).symm.bind_left _
  rw [h4_eq false, h4_eq true,
    ← gpvIBE_preSlot_unif_eq_publicKeyGame encID preProg adv hq false,
    ← gpvIBE_preSlot_unif_eq_publicKeyGame encID preProg adv hq true]
  have hf : Game.advantage (gSlot false) (gUnif false) ≤ ε_syn :=
    Game.closeTo_iff_advantage_le.mp (hslot_close false)
  have ht : Game.advantage (gSlot true) (gUnif true) ≤ ε_syn :=
    Game.closeTo_iff_advantage_le.mp (hslot_close true)
  calc Game.advantage (gSlot false) (gSlot true)
      ≤ Game.advantage (gSlot false) (gUnif false) +
          (Game.advantage (gUnif false) (gUnif true) +
            Game.advantage (gUnif true) (gSlot true)) :=
        (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl (Game.advantage_triangle _ _ _))
    _ ≤ _ := by
        rw [Game.advantage_comm (gUnif true)]
        refine (add_le_add hf (add_le_add le_rfl ht)).trans (le_of_eq ?_); ring

/-- **GPV '08 Dual-Regev IBE Adaptive ROM IND-ID-CPA Security**
([GentryPeikertVaikuntanathan2008], Section 7.2): any `(q_1, q_2)`-query-bounded adaptive ROM
adversary `adv` against `gpvIBEGame T η adv` reduces explicitly via `gpvIBEToDualRegevAdversary`
to `DualRegev.advantage_game_le` (`DecisionLWE` with `m + 1` samples + `DualRegev.hidingError`),
losing a `(q_1 + 1)` target-slot guessing factor plus the trapdoor, preimage, and syndrome
statistical distances. -/
theorem gpvIBE_ind_id_cpa_advantage_le {n m w η q_1 q_2 : ℕ} {Trapdoor ID : Type} [DecidableEq ID]
    (encID : ID ↪ List Bool) (T : GPVTrapdoor n m w Trapdoor)
    (preProg : ProbComp (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID)
    (hq : adv.QueryBounded q_1 q_2)
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u,
      CloseTo (ProbComp.eval (T.samplePre keys.2 u))
        (gpvCondPre (ProbComp.eval preProg) keys.1 u) ε_pre)
    (hsyn : ∀ A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)),
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (gpvSyndromeDist (ProbComp.eval preProg) A) ε_syn) :
    Game.advantage (gpvIBEGame T η adv false) (gpvIBEGame T η adv true) ≤
      2 * ε_keyGen +
      2 * ((q_1 + q_2 : ℕ) : ℝ≥0) * ε_pre +
      2 * ((q_1 + q_2 + 1 : ℕ) : ℝ≥0) * ε_syn +
      ((q_1 + 1 : ℕ) : ℝ≥0) *
        (2 * ε_syn + 2 * DualRegev.hidingError n m w +
          2 * Game.advantage
            (distinguishingGame
              (LWE.realEnsemble (fun _ => n) (fun _ => m + 1) (fun _ => w)
                (fun _ => LWE.noiseLaw w η) 0)
              (DualRegev.lweDistinguisher (fun _ => n) (fun _ => m) (fun _ => w)
                (gpvIBEToDualRegevAdversary (q_1 := q_1) encID preProg adv) 0))
            (distinguishingGame
              (LWE.uniformEnsemble (fun _ => n) (fun _ => m + 1) (fun _ => w) 0)
              (DualRegev.lweDistinguisher (fun _ => n) (fun _ => m) (fun _ => w)
                (gpvIBEToDualRegevAdversary (q_1 := q_1) encID preProg adv) 0))) := by
  let D := ProbComp.eval preProg
  let drAdv := gpvIBEToDualRegevAdversary (q_1 := q_1) encID preProg adv
  have h03 := gpvIBE_hop03_advantage_le (η := η) T D adv hq hkey hpre hsyn
  rw [gpvIBE_game3_eq_mul_game4 (q_1 := q_1) D adv] at h03
  have h4_to_unif := gpvGame4_to_unifPK_le (η := η) encID preProg adv hq hsyn
  have hdr := DualRegev.advantage_game_le (fun _ => n) (fun _ => m) (fun _ => w) (fun _ => η)
    drAdv 0
  let aLWE : ℝ≥0 := Game.advantage
    (distinguishingGame
      (LWE.realEnsemble (fun _ => n) (fun _ => m + 1) (fun _ => w) (fun _ => LWE.noiseLaw w η) 0)
      (DualRegev.lweDistinguisher (fun _ => n) (fun _ => m) (fun _ => w) drAdv 0))
    (distinguishingGame
      (LWE.uniformEnsemble (fun _ => n) (fun _ => m + 1) (fun _ => w) 0)
      (DualRegev.lweDistinguisher (fun _ => n) (fun _ => m) (fun _ => w) drAdv 0))
  have hinner : Game.advantage (gpvIBEGame4 D η q_1 adv false) (gpvIBEGame4 D η q_1 adv true) ≤
      2 * ε_syn + 2 * DualRegev.hidingError n m w + 2 * aLWE := by
    have h1 := h4_to_unif.trans (add_le_add (gpvUnifPK_to_dualRegev_le n m w η drAdv) le_rfl)
    have h2 := h1.trans (add_le_add (add_le_add hdr le_rfl) le_rfl)
    refine h2.trans (le_of_eq ?_); ring
  have hstep := h03.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)) le_rfl) le_rfl) le_rfl)
  refine hstep.trans (le_of_eq ?_); ring

/-! ### Concrete Non-Vacuity Witnesses -/

/-- **Concrete Non-Vacuous MP12–GPV IBE Witness**: at `n = 2, mbar = 4, w = 13, η_R = 1`
(giving `m = 4 + 2 * 13 = 30`), `bound = 26`, `η = 2`, the concrete trapdoor `gpvMPTrapdoor`
unconditionally satisfies `SamplesShortPreimages 26`, `(gpvIBE T 2 H).Correct` (margin
`4 * (30 * (26 * 2) + 2) = 6248 < 8192 = 2 ^ 13`), and non-trivial hiding error
`DualRegev.hidingError 2 30 13 = 1 / 4 < 1`. -/
theorem witness_gpvIBE_params {ID : Type} (H : ID → Fin 2 → ZMod (2 ^ 13))
    (s : ℝ) (hs : 0 < s) (N : ℕ) (hN : 0 < N) :
    let T := gpvMPTrapdoor 2 4 13 1 26 N hN s hs
    T.SamplesShortPreimages 26 ∧
    (gpvIBE T 2 H).Correct ∧
    DualRegev.hidingError 2 30 13 = (1 : ℝ≥0) / 4 ∧
    DualRegev.hidingError 2 30 13 < 1 := by
  intro T
  have hshort : T.SamplesShortPreimages 26 :=
    gpvMPTrapdoor_samplesShortPreimages 2 4 13 1 26 N hN s hs (by decide)
  have hcorr : (gpvIBE T 2 H).Correct :=
    gpvIBE_correct T H (by decide) hshort (by decide)
  have hhid : DualRegev.hidingError 2 30 13 = (1 : ℝ≥0) / 4 := by
    apply NNReal.eq
    have hcoe : (DualRegev.hidingError 2 30 13 : ℝ) =
        Real.sqrt ((2 : ℝ) ^ (13 * 2) / (2 : ℝ) ^ 30) := by simp [DualRegev.hidingError]
    rw [hcoe]
    have hq : (2 : ℝ) ^ (13 * 2) / (2 : ℝ) ^ 30 = ((1 : ℝ) / 4) ^ 2 := by norm_num
    rw [hq, Real.sqrt_sq (by positivity)]
    norm_num
  refine ⟨hshort, hcorr, hhid, ?_⟩
  rw [hhid]
  norm_num

/-- **Small-Parameter Decryption Margin Witness (`n = 2, m = 4, w = 12, bound = 4, η = 2`)**:
verifies `4 * (4 * (4 * 2) + 2) = 136 < 4096 = 2 ^ 12`, instantiates `gpvIBE_correct` for any
trapdoor with `bound = 4`, and certifies concrete zero-error Dual-Regev decryption for an explicit
`bound = 4` secret key. -/
theorem witness_gpvIBE_small_margin {Trapdoor ID : Type}
    (T : GPVTrapdoor 2 4 12 Trapdoor) (H : ID → Fin 2 → ZMod (2 ^ 12))
    (hT : T.SamplesShortPreimages 4) :
    4 * (4 * (4 * 2) + 2) < 2 ^ 12 ∧
    (gpvIBE T 2 H).Correct ∧
    (∀ (A : Matrix (Fin 4) (Fin 2) (ZMod (2 ^ 12))) (μ : Bool) (s : Fin 2 → ZMod (2 ^ 12))
      (x : Fin 4 → ℤ) (x₀ : ℤ), (∀ i, (x i).natAbs ≤ 2) → x₀.natAbs ≤ 2 →
      DualRegev.decrypt (fun _ : Fin 4 => (4 : ℤ))
        (DualRegev.encryptWithCoins (DualRegev.publicKeyOf A (fun _ => 4)) μ s x x₀) = μ) := by
  have hm : 4 * (4 * (4 * 2) + 2) < 2 ^ 12 := by decide
  refine ⟨hm, gpvIBE_correct T H (by decide) hT hm, fun A μ s x x₀ hx hx₀ => ?_⟩
  exact DualRegev.decrypt_encryptWithCoins A (fun _ => 4) μ s x x₀ (by decide)
    (fun _ => by decide) hx hx₀ hm

/-- **Pigeonhole Lower Bound for Universal Short Preimage Sampling**: any inhabited `GPVTrapdoor`
satisfying `SamplesShortPreimages bound` must map `[-bound, bound]^m` surjectively onto
`(ZMod (2 ^ w))^n`, hence `2 ^ (w * n) ≤ (2 * bound + 1) ^ m`. -/
theorem witness_gpvIBE_pigeonhole_bound {n m w bound : ℕ} {Trapdoor : Type}
    (T : GPVTrapdoor n m w Trapdoor) (hT : T.SamplesShortPreimages bound)
    (hsupp : (ProbComp.eval T.trapGen).support.Nonempty) :
    2 ^ (w * n) ≤ (2 * bound + 1) ^ m := by
  obtain ⟨keys, hkeys⟩ := hsupp
  let box := gpvBoundedBoxFinset m bound
  have hsurj : Function.Surjective
      (fun e : box => castVector w e.1 ᵥ* keys.1) := by
    intro u
    obtain ⟨e, he⟩ := (ProbComp.eval (T.samplePre keys.2 u)).support_nonempty
    obtain ⟨hu, hshort⟩ := hT keys hkeys u e he
    exact ⟨⟨e, (gpvMem_boundedBoxFinset_iff e).mpr hshort⟩, hu⟩
  have hle := Fintype.card_le_of_surjective _ hsurj
  have hcard_u : Fintype.card (Fin n → ZMod (2 ^ w)) = 2 ^ (w * n) := by
    simp [ZMod.card, pow_mul]
  have hcard_b : Fintype.card box = (2 * bound + 1) ^ m := by
    rw [Fintype.card_coe]
    have hcard_Icc : (Finset.Icc (-(bound : ℤ)) (bound : ℤ)).card = 2 * bound + 1 := by
      rw [Int.card_Icc]; omega
    simp [box, gpvBoundedBoxFinset, Fintype.card_piFinset, hcard_Icc]
  rwa [hcard_u, hcard_b] at hle

end PaperLib.InformationTheory.Cryptography.LatticeTrapdoor
