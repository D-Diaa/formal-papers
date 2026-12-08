module

public import PaperLib.InformationTheory.Cryptography.FunctionSecretSharing.DCF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform

/-!
# Single-key PRG privacy for distributed comparison and interval functions

This module proves computational single-key privacy for the tree-based distributed comparison
function (`DCF.lean`) and derived distributed interval function (`DIF`) over `ZMod (2 ^ m)` from
a uniform strict-PPT pseudorandom generator `G : {0,1}^λ → {0,1}^{2λ+2m+2}` (Boyle–Gilboa–Ishai
CCS 2016; Boyle–Chandran–Gilboa–Gupta–Ishai–Kumar–Rathee EUROCRYPT 2021).

The key step is the 6-tuple affine bijection `dcfLevelPerm_bijective`, mapping the hidden party's
ideal expansion `(s_L, v_L, t_L, s_R, v_R, t_R)` to `(sCW, vCW, tLCW, tRCW, s_other', V_α')` for
both party indices `b = false` and `b = true`. Because `v_other(!a)` masks `vCW` and the
independent slice `v_other(a)` masks the running share-sum `V_α'`, every ideal hop refreshes both
the hidden seed and the accumulator uniformly and independently. A `d`-hop hybrid argument with
uniform strict-PPT reductions (`isPPT_dcfHopReduction`) reduces single-key security to `G`, and at
`j = d` the leaf correction word `cwOut` is one-time-padded (by `V_α^{(d)}` for all `λ` when
`d ≥ 1`, and by `s_other` for `λ ≥ m` when `d = 0`).

## Main definitions

* `DCFExpFields`, `DCFLevelOut`, `dcfLevelPerm`: the 6-tuple level bijection.
* `dcfHybTail`, `dcfHybrid`, `uniformDCFKeyWord`: the `d + 1` hybrid distributions and ideal DCF
  key word.
* `dcfHopTail`, `dcfHopReduction`: the uniform strict-PPT PRG reductions.
* `uniformDIFKeyWord`: the ideal DIF key word (two independent uniform DCF key words).

## Main results

* `dcfLevelPerm_bijective`, `dcf_uniform_level`: uniformity and independence of one ideal DCF
  level for both parties.
* `isPPT_dcfHopReduction`: each hop reduction is uniform strict PPT.
* `dcf_singleKey_indistinguishable`, `dcf_keys_indistinguishable`,
  `dcfAux_keys_indistinguishable`: computational single-key privacy of the tree DCF over
  `ZMod (2 ^ m)`.
* `dif_singleKey_indistinguishable`, `dif_keys_indistinguishable`: computational single-key
  privacy of the two-key interval FSS `difGenZMod`.

## References

* E. Boyle, N. Gilboa, Y. Ishai, *Function Secret Sharing: Improvements and Extensions*,
  CCS 2016, doi:10.1145/2976749.2978429.
* E. Boyle, N. Chandran, N. Gilboa, D. Gupta, Y. Ishai, N. Kumar, M. Rathee,
  *Function Secret Sharing for Mixed-Mode and Fixed-Point Secure Computation*,
  EUROCRYPT 2021, doi:10.1007/978-3-030-77886-6_30.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.FunctionSecretSharing

open Cslib Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM

/-! ### Uniformity of one ideal DCF level (6-tuple bijection) -/

/-- Six expansion fields `(s_L, v_L, t_L, s_R, v_R, t_R)` over `ZMod (2 ^ m)`. -/
abbrev DCFExpFields (lam m : ℕ) :=
  (Fin lam → Bool) × ZMod (2 ^ m) × Bool × (Fin lam → Bool) × ZMod (2 ^ m) × Bool

/-- Output tuple `(sCW, vCW, tLCW, tRCW, s_other', V_α')` of one ideal DCF level. -/
abbrev DCFLevelOut (lam m : ℕ) :=
  (Fin lam → Bool) × ZMod (2 ^ m) × Bool × Bool × (Fin lam → Bool) × ZMod (2 ^ m)

/-- Assemble the six expansion fields into a `(2 * lam + 2 * m + 2)`-bit word. -/
def assembleDCFExp {lam m : ℕ} (x : DCFExpFields lam m) : List Bool :=
  List.ofFn x.1 ++ zmodPow2ToBits m x.2.1 ++
    x.2.2.1 :: (List.ofFn x.2.2.2.1 ++ zmodPow2ToBits m x.2.2.2.2.1 ++ [x.2.2.2.2.2])

theorem dcfExpSeed_assembleDCFExp {lam m : ℕ} (x : DCFExpFields lam m) (bit : Bool) :
    dcfExpSeed lam m (assembleDCFExp x) bit =
      List.ofFn (if bit then x.2.2.2.1 else x.1) := by
  obtain ⟨sL, vL, tL, sR, vR, tR⟩ := x
  cases bit
  · simp [dcfExpSeed_def, assembleDCFExp, List.append_assoc, chunk_append_zero]
  · have h := chunk_append_offset
      (List.ofFn sL ++ zmodPow2ToBits m vL ++ [tL])
      (List.ofFn sR ++ zmodPow2ToBits m vR ++ [tR]) 0 lam
    have hlen : (List.ofFn sL ++ zmodPow2ToBits m vL ++ [tL]).length = lam + m + 1 := by
      simp; omega
    rw [hlen, Nat.add_zero] at h
    simp only [List.append_assoc, List.singleton_append] at h
    simp only [dcfExpSeed_def, assembleDCFExp, ↓reduceIte, List.append_assoc]
    rw [h, chunk_append_zero List.length_ofFn]

theorem dcfExpVal_assembleDCFExp {lam m : ℕ} (x : DCFExpFields lam m) (bit : Bool) :
    bitsToZModPow2 m (dcfExpVal lam m (assembleDCFExp x) bit) =
      if bit then x.2.2.2.2.1 else x.2.1 := by
  obtain ⟨sL, vL, tL, sR, vR, tR⟩ := x
  cases bit
  · have h := chunk_append_offset (List.ofFn sL)
      (zmodPow2ToBits m vL ++ tL :: (List.ofFn sR ++ (zmodPow2ToBits m vR ++ [tR]))) 0 m
    simp only [List.length_ofFn, Nat.add_zero] at h
    simp only [dcfExpVal_def, assembleDCFExp, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [h, chunk_append_zero (length_zmodPow2ToBits m vL), bitsToZModPow2_zmodPow2ToBits]
  · have h := chunk_append_offset
      (List.ofFn sL ++ zmodPow2ToBits m vL ++ tL :: List.ofFn sR)
      (zmodPow2ToBits m vR ++ [tR]) 0 m
    have hlen : (List.ofFn sL ++ zmodPow2ToBits m vL ++ tL :: List.ofFn sR).length =
        2 * lam + m + 1 := by simp; omega
    rw [hlen, Nat.add_zero] at h
    simp only [List.append_assoc, List.cons_append] at h
    simp only [dcfExpVal_def, assembleDCFExp, ↓reduceIte, List.append_assoc]
    rw [h, chunk_append_zero (length_zmodPow2ToBits m vR), bitsToZModPow2_zmodPow2ToBits]

theorem dcfExpCtrl_assembleDCFExp {lam m : ℕ} (x : DCFExpFields lam m) (bit : Bool) :
    dcfExpCtrl lam m (assembleDCFExp x) bit = if bit then x.2.2.2.2.2 else x.2.2.1 := by
  obtain ⟨sL, vL, tL, sR, vR, tR⟩ := x
  cases bit
  · simp only [dcfExpCtrl_def, assembleDCFExp, Bool.false_eq_true, ↓reduceIte,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp),
      show lam + m - (List.ofFn sL ++ zmodPow2ToBits m vL).length = 0 by simp]
    rfl
  · simp only [dcfExpCtrl_def, assembleDCFExp, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [show List.ofFn sL ++ zmodPow2ToBits m vL ++
        tL :: (List.ofFn sR ++ zmodPow2ToBits m vR ++ [tR]) =
      (List.ofFn sL ++ zmodPow2ToBits m vL ++
        tL :: (List.ofFn sR ++ zmodPow2ToBits m vR)) ++ [tR] by simp [List.append_assoc]]
    rw [List.getElem?_append_right (by simp; omega),
      show 2 * lam + 2 * m + 1 -
        (List.ofFn sL ++ zmodPow2ToBits m vL ++
          tL :: (List.ofFn sR ++ zmodPow2ToBits m vR)).length = 0 by simp; omega]
    rfl

/-- Party-`b`-oriented level correction word given observed `(t, wb)` and hidden `wOther`. -/
def dcfLevelCWB (lam m : ℕ) (b a : Bool) (β_lt : ZMod (2 ^ m)) (t : Bool)
    (wb wOther : List Bool) (vAcc : ZMod (2 ^ m)) : DCFCorrectionWord (ZMod (2 ^ m)) :=
  dcfLevelCW (bitsToZModPow2 m) lam m a β_lt (if b then t else !t)
    (if b then wOther else wb) (if b then wb else wOther) vAcc

/-- Party-`b`-oriented next accumulator given observed `(t, wb)` and hidden `wOther`. -/
def dcfNextAccB (lam m : ℕ) (b a : Bool) (t : Bool) (wb wOther : List Bool)
    (vAcc vCW : ZMod (2 ^ m)) : ZMod (2 ^ m) :=
  dcfNextAcc (bitsToZModPow2 m) lam m a (if b then t else !t)
    (if b then wOther else wb) (if b then wb else wOther) vAcc vCW

/-- The 6-tuple affine bijection performed by one ideal DCF level for party `b` (both `false` and
`true`): maps `(s_L, v_L, t_L, s_R, v_R, t_R)` to `(sCW, vCW, tLCW, tRCW, s_other', V_α')`. -/
def dcfLevelPerm {lam m : ℕ} (b a t : Bool) (ms : Fin lam → Bool)
    (vbLose vbKeep vAcc β_lt : ZMod (2 ^ m)) (cL cR : Bool)
    (x : DCFExpFields lam m) : DCFLevelOut lam m :=
  let t₁ := if b then t else !t
  let sLose := if a then x.1 else x.2.2.2.1
  let sKeep := if a then x.2.2.2.1 else x.1
  let vLose := if a then x.2.1 else x.2.2.2.2.1
  let vKeep := if a then x.2.2.2.2.1 else x.2.1
  let sCW := fun i => ms i ^^ sLose i
  let vCW := signed t₁ (signed b (vLose - vbLose) - vAcc + if a then β_lt else 0)
  let vAcc' := vAcc + signed (!b) (vKeep - vbKeep) + signed t₁ vCW
  (sCW, vCW, cL ^^ x.2.2.1, cR ^^ x.2.2.2.2.2,
    fun i => sKeep i ^^ (!t && sCW i), vAcc')

private theorem bool_xor_left_cancel {x y z : Bool} (h : (x ^^ y) = (x ^^ z)) : y = z := by
  cases x <;> cases y <;> cases z <;> simp_all

private theorem bool_xor_right_cancel {x y z : Bool} (h : (y ^^ x) = (z ^^ x)) : y = z := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem dcfLevelPerm_injective {lam m : ℕ} (b a t : Bool) (ms : Fin lam → Bool)
    (vbLose vbKeep vAcc β_lt : ZMod (2 ^ m)) (cL cR : Bool) :
    Function.Injective (dcfLevelPerm b a t ms vbLose vbKeep vAcc β_lt cL cR) := by
  rintro ⟨sL, vL, tL, sR, vR, tR⟩ ⟨sL', vL', tL', sR', vR', tR'⟩ h
  simp only [dcfLevelPerm, Prod.mk.injEq, funext_iff] at h
  obtain ⟨hs1, hv1, htL', htR', hs2, hv2⟩ := h
  have htL : tL = tL' := bool_xor_left_cancel htL'
  have htR : tR = tR' := bool_xor_left_cancel htR'
  subst htL htR
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs1 hv1 hs2 hv2
    have hsR : sR = sR' := funext fun i => bool_xor_left_cancel (hs1 i)
    subst hsR
    have hsL : sL = sL' := funext fun i => bool_xor_right_cancel (hs2 i)
    have hvR : vR = vR' := by
      have h1 := congrArg (signed (if b then t else !t)) hv1
      simp only [signed_involutive, add_left_inj, sub_left_inj] at h1
      have h2 := congrArg (signed b) h1
      simpa only [signed_involutive, sub_left_inj] using h2
    subst hvR
    have hvL : vL = vL' := by
      simp only [add_left_inj, add_right_inj] at hv2
      have h2 := congrArg (signed (!b)) hv2
      simpa only [signed_involutive, sub_left_inj] using h2
    rw [hsL, hvL]
  · simp only [↓reduceIte] at hs1 hv1 hs2 hv2
    have hsL : sL = sL' := funext fun i => bool_xor_left_cancel (hs1 i)
    subst hsL
    have hsR : sR = sR' := funext fun i => bool_xor_right_cancel (hs2 i)
    have hvL : vL = vL' := by
      have h1 := congrArg (signed (if b then t else !t)) hv1
      simp only [signed_involutive, add_left_inj, sub_left_inj] at h1
      have h2 := congrArg (signed b) h1
      simpa only [signed_involutive, sub_left_inj] using h2
    subst hvL
    have hvR : vR = vR' := by
      simp only [add_left_inj, add_right_inj] at hv2
      have h2 := congrArg (signed (!b)) hv2
      simpa only [signed_involutive, sub_left_inj] using h2
    rw [hsR, hvR]

/-- **6-tuple bijection** for one ideal DCF level (valid for both `b = false` and `b = true`). -/
theorem dcfLevelPerm_bijective {lam m : ℕ} (b a t : Bool) (ms : Fin lam → Bool)
    (vbLose vbKeep vAcc β_lt : ZMod (2 ^ m)) (cL cR : Bool) :
    Function.Bijective (dcfLevelPerm b a t ms vbLose vbKeep vAcc β_lt cL cR) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨dcfLevelPerm_injective b a t ms vbLose vbKeep vAcc β_lt cL cR, ?_⟩
  simp only [Fintype.card_prod]
  ring

private theorem dcfLevelOut_assembleDCFExp {lam m : ℕ} (b a t : Bool) (β_lt vAcc : ZMod (2 ^ m))
    (wb : List Bool) (x : DCFExpFields lam m) :
    let cw := dcfLevelCWB lam m b a β_lt t wb (assembleDCFExp x) vAcc
    (dcfCWWord m cw, (dcfStepW lam m (assembleDCFExp x) (!t) cw a).1,
        dcfNextAccB lam m b a t wb (assembleDCFExp x) vAcc cw.2.1) =
      (fun y : DCFLevelOut lam m =>
        (List.ofFn y.1 ++ zmodPow2ToBits m y.2.1 ++ [y.2.2.1, y.2.2.2.1],
          List.ofFn y.2.2.2.2.1, y.2.2.2.2.2))
        (dcfLevelPerm b a t (fun i => (dcfExpSeed lam m wb (!a)).getD i false)
          (bitsToZModPow2 m (dcfExpVal lam m wb (!a)))
          (bitsToZModPow2 m (dcfExpVal lam m wb a))
          vAcc β_lt (dcfExpCtrl lam m wb false ^^ !a) (dcfExpCtrl lam m wb true ^^ a) x) := by
  obtain ⟨sL, vL, tL, sR, vR, tR⟩ := x
  cases b
  · simp only [dcfLevelCWB, dcfNextAccB, dcfLevelCW_def, dcfNextAcc_def, dcfCWWord_def,
      dcfStepW_def, dcfLevelPerm, dcfExpSeed_assembleDCFExp, dcfExpVal_assembleDCFExp,
      dcfExpCtrl_assembleDCFExp, xorBits_ofFn, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, signed_false, signed_true, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · cases a <;> simp [Bool.xor_comm, Bool.xor_left_comm]
    · cases a <;> cases t <;> simp [Bool.xor_comm]
    · cases a <;> simp
  · simp only [dcfLevelCWB, dcfNextAccB, dcfLevelCW_def, dcfNextAcc_def, dcfCWWord_def,
      dcfStepW_def, dcfLevelPerm, dcfExpSeed_assembleDCFExp, dcfExpVal_assembleDCFExp,
      dcfExpCtrl_assembleDCFExp, Bool.not_true, signed_false, signed_true, ↓reduceIte,
      Prod.mk.injEq]
    have hxor : ∀ (c : Bool) (f : Fin lam → Bool),
        xorBits lam (List.ofFn f) (dcfExpSeed lam m wb c) =
          List.ofFn fun i => (dcfExpSeed lam m wb c).getD i false ^^ f i := fun c f => by
      rw [xorBits_comm, xorBits_ofFn]
    refine ⟨?_, ?_, ?_⟩
    · cases a
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        rw [hxor]
        refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl (congrArg _ (congrArg _ (by abel)))) ?_
        simp [Bool.xor_comm, Bool.xor_left_comm]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hxor]
        refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl (congrArg _ (congrArg _ (by abel)))) ?_
        simp [Bool.xor_comm, Bool.xor_left_comm]
    · cases a <;> cases t <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.false_and, Bool.true_and, Bool.xor_false]
      · rw [hxor, xorBits_comm, xorBits_ofFn]
        apply congrArg List.ofFn; funext i
        simp [List.getD_eq_getElem?_getD, Bool.xor_comm]
      · rw [hxor, xorBits_comm, xorBits_ofFn]
        apply congrArg List.ofFn; funext i
        simp [List.getD_eq_getElem?_getD, Bool.xor_comm]
    · cases a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · have : bitsToZModPow2 m (dcfExpVal lam m wb true) - vR - vAcc + 0 =
            -(vR - bitsToZModPow2 m (dcfExpVal lam m wb true)) - vAcc + 0 := by abel
        rw [this]
      · have : bitsToZModPow2 m (dcfExpVal lam m wb false) - vL - vAcc + β_lt =
            -(vL - bitsToZModPow2 m (dcfExpVal lam m wb false)) - vAcc + β_lt := by abel
        rw [this]

private theorem uniformList_half (lam m : ℕ) :
    uniformList (lam + m + 1) =
      (PMF.uniformOfFintype ((Fin lam → Bool) × ZMod (2 ^ m) × Bool)).map
        (fun p => List.ofFn p.1 ++ zmodPow2ToBits m p.2.1 ++ [p.2.2]) := by
  rw [uniformList_snoc, uniformList_add lam m, ← uniformOfFintype_map_zmodPow2ToBits m]
  simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_map,
    PMF.bind_bind, PMF.map_comp, uniformList, Function.comp_def]

private theorem uniformList_dcfExp (lam m : ℕ) :
    uniformList (2 * lam + 2 * m + 2) =
      (PMF.uniformOfFintype (DCFExpFields lam m)).map assembleDCFExp := by
  let H := (Fin lam → Bool) × ZMod (2 ^ m) × Bool
  let f : H → List Bool := fun p => List.ofFn p.1 ++ zmodPow2ToBits m p.2.1 ++ [p.2.2]
  let e : DCFExpFields lam m ≃ H × H :=
    { toFun := fun x => ((x.1, x.2.1, x.2.2.1), (x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2))
      invFun := fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc uniformList (2 * lam + 2 * m + 2)
      = uniformList ((lam + m + 1) + (lam + m + 1)) := by rw [show 2 * lam + 2 * m + 2 =
          (lam + m + 1) + (lam + m + 1) by ring]
    _ = ((PMF.uniformOfFintype H).map f).bind fun u =>
          ((PMF.uniformOfFintype H).map f).map (u ++ ·) := by
        rw [uniformList_add, uniformList_half]
    _ = (PMF.uniformOfFintype (H × H)).map (fun p => f p.1 ++ f p.2) := by
        conv_rhs => rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
        simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    _ = ((PMF.uniformOfFintype (DCFExpFields lam m)).map e).map (fun p => f p.1 ++ f p.2) := by
        rw [Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
    _ = (PMF.uniformOfFintype (DCFExpFields lam m)).map assembleDCFExp := by
        rw [PMF.map_comp]
        congr 1; funext x
        simp [assembleDCFExp, f, e, List.append_assoc]

/-- **One ideal DCF level is uniform.** When the hidden party's expansion is uniform, the wire
correction word, the hidden party's next seed, and the next accumulator are mutually independent
and uniformly distributed. -/
theorem dcf_uniform_level (lam m : ℕ) (b a t : Bool) (β_lt vAcc : ZMod (2 ^ m)) (wb : List Bool) :
    (uniformList (2 * lam + 2 * m + 2)).map (fun w =>
        let cw := dcfLevelCWB lam m b a β_lt t wb w vAcc
        (dcfCWWord m cw, (dcfStepW lam m w (!t) cw a).1,
          dcfNextAccB lam m b a t wb w vAcc cw.2.1)) =
      (uniformList (lam + m + 2)).bind fun c =>
        (PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun vAcc' =>
          (uniformList lam).map fun s' => (c, s', vAcc') := by
  let CW := (Fin lam → Bool) × ZMod (2 ^ m) × Bool × Bool
  let fcw : CW → List Bool :=
    fun p => List.ofFn p.1 ++ zmodPow2ToBits m p.2.1 ++ [p.2.2.1, p.2.2.2]
  have hcw : uniformList (lam + m + 2) = (PMF.uniformOfFintype CW).map fcw := by
    rw [show lam + m + 2 = (lam + m + 1) + 1 by ring, uniformList_snoc, uniformList_half]
    simp only [PMF.bind_map, Function.comp_def, fcw, List.append_assoc, List.singleton_append]
    change _ = (PMF.uniformOfFintype ((Fin lam → Bool) × ZMod (2 ^ m) × Bool × Bool)).map _
    simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_map,
      PMF.bind_bind, PMF.map_comp, Function.comp_def]
  let e : DCFLevelOut lam m ≃ CW × ZMod (2 ^ m) × (Fin lam → Bool) :=
    { toFun := fun y => ((y.1, y.2.1, y.2.2.1, y.2.2.2.1), y.2.2.2.2.2, y.2.2.2.2.1)
      invFun := fun p => (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.2, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : DCFLevelOut lam m → List Bool × List Bool × ZMod (2 ^ m) := fun y =>
    (List.ofFn y.1 ++ zmodPow2ToBits m y.2.1 ++ [y.2.2.1, y.2.2.2.1],
      List.ofFn y.2.2.2.2.1, y.2.2.2.2.2)
  have hR : ((uniformList (lam + m + 2)).bind fun c =>
        (PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun vAcc' =>
          (uniformList lam).map fun s' => (c, s', vAcc')) =
      (PMF.uniformOfFintype (DCFLevelOut lam m)).map g := by
    calc _ = (PMF.uniformOfFintype (CW × ZMod (2 ^ m) × (Fin lam → Bool))).map
              (fun p => (fcw p.1, List.ofFn p.2.2, p.2.1)) := by
          rw [hcw]
          conv_rhs =>
            rw [← Cslib.Probability.PMF.uniformOfFintype_prod (α := CW),
              ← Cslib.Probability.PMF.uniformOfFintype_prod (α := ZMod (2 ^ m))]
          simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, uniformList, Function.comp_def]
      _ = ((PMF.uniformOfFintype (DCFLevelOut lam m)).map e).map
            (fun p => (fcw p.1, List.ofFn p.2.2, p.2.1)) := by
          rw [Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
      _ = (PMF.uniformOfFintype (DCFLevelOut lam m)).map g := by
          rw [PMF.map_comp]; rfl
  have hfun : (fun w =>
        let cw := dcfLevelCWB lam m b a β_lt t wb w vAcc
        (dcfCWWord m cw, (dcfStepW lam m w (!t) cw a).1,
          dcfNextAccB lam m b a t wb w vAcc cw.2.1)) ∘ assembleDCFExp =
      g ∘ dcfLevelPerm b a t (fun i => (dcfExpSeed lam m wb (!a)).getD i false)
          (bitsToZModPow2 m (dcfExpVal lam m wb (!a)))
          (bitsToZModPow2 m (dcfExpVal lam m wb a))
          vAcc β_lt (dcfExpCtrl lam m wb false ^^ !a) (dcfExpCtrl lam m wb true ^^ a) :=
    funext (dcfLevelOut_assembleDCFExp b a t β_lt vAcc wb)
  rw [hR, uniformList_dcfExp, PMF.map_comp, hfun, ← PMF.map_comp]
  congr 1
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _
    (dcfLevelPerm_bijective b a t _ _ _ _ _ _ _))

/-! ### Hybrids and hop reductions for DCF single-key privacy -/

/-- The encoded tail `cw₀ ‖ ⋯ ‖ cw_{d-1} ‖ cwOut` of party `b`'s key from observed state `σ`,
hidden seed `sOther` (with implicit control bit `!σ.2`), and accumulator `vAcc`. -/
def dcfTailWordB (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    (d : ℕ) → (Fin d → Bool) → List Bool × Bool → List Bool → ZMod (2 ^ m) → List Bool
  | 0, _, σ, sOther, vAcc =>
    let t₁ := if b then σ.2 else !σ.2
    let s₀ := if b then sOther else σ.1
    let s₁ := if b then σ.1 else sOther
    zmodPow2ToBits m (signed t₁ (bitsToZModPow2 m s₁ - bitsToZModPow2 m s₀ - vAcc + β_eq))
  | d + 1, α, σ, sOther, vAcc =>
    let cw := dcfLevelCWB lam m b (α 0) β_lt σ.2 (G σ.1) (G sOther) vAcc
    let vAcc' := dcfNextAccB lam m b (α 0) σ.2 (G σ.1) (G sOther) vAcc cw.2.1
    dcfCWWord m cw ++ dcfTailWordB G lam m b β_lt β_eq d (Fin.tail α)
      (dcfStepW lam m (G σ.1) σ.2 cw (α 0))
      (dcfStepW lam m (G sOther) (!σ.2) cw (α 0)).1 vAcc'

private theorem dcfTailWordB_eq_genCWs (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    ∀ (d : ℕ) (α : Fin d → Bool) (σ : List Bool × Bool) (sOther : List Bool)
      (vAcc : ZMod (2 ^ m)),
      let σ₀ := if b then (sOther, !σ.2) else σ
      let σ₁ := if b then σ else (sOther, !σ.2)
      let r := dcfGenCWs G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m β_lt β_eq d α σ₀ σ₁ vAcc
      dcfTailWordB G lam m b β_lt β_eq d α σ sOther vAcc =
        dcfCWsWord m d r.1 ++ zmodPow2ToBits m r.2
  | 0, _, σ, sOther, vAcc => by
    cases b <;> simp [dcfTailWordB, dcfGenCWs_zero, dcfCWsWord_zero]
  | d + 1, α, σ, sOther, vAcc => by
    set cw := dcfLevelCWB lam m b (α 0) β_lt σ.2 (G σ.1) (G sOther) vAcc
    set σ' := dcfStepW lam m (G σ.1) σ.2 cw (α 0)
    set σOther' := dcfStepW lam m (G sOther) (!σ.2) cw (α 0)
    set vAcc' := dcfNextAccB lam m b (α 0) σ.2 (G σ.1) (G sOther) vAcc cw.2.1
    have hctrl : σOther'.2 = !σ'.2 := by
      cases b
      · have h := dcfStepW_ctrl_on_path (bitsToZModPow2 m) lam m (α 0) β_lt
          (G σ.1) (G sOther) vAcc (t₀ := σ.2) (t₁ := !σ.2) (by cases σ.2 <;> rfl)
        change (σ'.2 ^^ σOther'.2) = true at h
        cases h1 : σ'.2 <;> cases h2 : σOther'.2 <;> simp_all
      · have h := dcfStepW_ctrl_on_path (bitsToZModPow2 m) lam m (α 0) β_lt
          (G sOther) (G σ.1) vAcc (t₀ := !σ.2) (t₁ := σ.2) (by cases σ.2 <;> rfl)
        change (σOther'.2 ^^ σ'.2) = true at h
        cases h1 : σ'.2 <;> cases h2 : σOther'.2 <;> simp_all
    have hpair : (σOther'.1, !σ'.2) = σOther' := Prod.ext rfl hctrl.symm
    have ih := dcfTailWordB_eq_genCWs G lam m b β_lt β_eq d (Fin.tail α) σ' σOther'.1 vAcc'
    simp only [dcfTailWordB]
    change dcfCWWord m cw ++ dcfTailWordB G lam m b β_lt β_eq d (Fin.tail α) σ' σOther'.1 vAcc' = _
    rw [ih, hpair]
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, dcfGenCWs_succ, dcfCWsWord_succ, Fin.cons_zero,
        Fin.tail_cons, List.append_assoc, cw, σ', σOther', vAcc', dcfLevelCWB, dcfNextAccB]

/-- Party `b`'s encoded DCF key has the law of a uniform seed paired with `dcfTailWordB`. -/
theorem map_eval_dcfGenAuxZMod (G : List Bool → List Bool) (lam m d : ℕ) (α : Fin d → Bool)
    (β_lt β_eq : ZMod (2 ^ m)) (b : Bool) :
    (ProbComp.eval (dcfGenAuxZMod G lam m d α β_lt β_eq)).map
        (fun p => encDCFKey d m (if b then p.2 else p.1)) =
      (uniformList lam).bind fun s =>
        (uniformList lam).map fun s' =>
          s ++ b :: dcfTailWordB G lam m b β_lt β_eq d α (s, b) s' 0 := by
  rw [dcfGenAuxZMod_def, eval_dcfGenAux]
  simp only [uniformList, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    encDCFKey_apply]
  cases b
  · congr 1; funext v₀; congr 1; funext v₁
    simp only [Bool.false_eq_true, ↓reduceIte, encodeDCFKey_def]
    have h := dcfTailWordB_eq_genCWs G lam m false β_lt β_eq d α (List.ofFn v₀, false)
      (List.ofFn v₁) 0
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h
    rw [h]
  · simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
    congr 1; funext v₁; congr 1; funext v₀
    simp only [↓reduceIte, encodeDCFKey_def]
    have h := dcfTailWordB_eq_genCWs G lam m true β_lt β_eq d α (List.ofFn v₁, true)
      (List.ofFn v₀) 0
    simp only [↓reduceIte, Bool.not_true] at h
    rw [h]

/-- Tail law of DCF hybrid `j`: the first `j` levels emit uniform `(lam + m + 2)`-bit correction
words, and after each ideal level a fresh uniform accumulator `V' ∈ ZMod (2 ^ m)` is drawn. -/
noncomputable def dcfHybTail (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    (j d : ℕ) → (Fin d → Bool) → List Bool × Bool → ZMod (2 ^ m) → PMF (List Bool)
  | 0, d, α, σ, vAcc =>
    (uniformList lam).map fun s' => dcfTailWordB G lam m b β_lt β_eq d α σ s' vAcc
  | _ + 1, 0, α, σ, vAcc =>
    (uniformList lam).map fun s' => dcfTailWordB G lam m b β_lt β_eq 0 α σ s' vAcc
  | j + 1, d + 1, α, σ, _ =>
    (uniformList (lam + m + 2)).bind fun c =>
      (PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun vAcc' =>
        (dcfHybTail G lam m b β_lt β_eq j d (Fin.tail α)
          (dcfStep G lam m σ (decodeDCFCW lam m c) (α 0)) vAcc').map (c ++ ·)

/-- Hybrid `j` of party `b`'s encoded DCF key word. -/
noncomputable def dcfHybrid (G : List Bool → List Bool) (m : ℕ) (β_lt β_eq : ZMod (2 ^ m))
    (d : ℕ) (α : Fin d → Bool) (b : Bool) (j lam : ℕ) : PMF (List Bool) :=
  (uniformList lam).bind fun s =>
    (dcfHybTail G lam m b β_lt β_eq j d α (s, b) 0).map (s ++ b :: ·)

/-- Ideal DCF key word for party `b`: uniform `lam`-bit seed, fixed control bit `b`, `d` uniform
`(lam + m + 2)`-bit correction words, and a uniform `m`-bit `cwOut`. -/
noncomputable def uniformDCFKeyWord (d m lam : ℕ) (b : Bool) : ProbComp (List Bool) := do
  let s ← BitString.sampleList lam
  let r ← BitString.sampleList (d * (lam + m + 2) + m)
  pure (s ++ b :: r)

theorem dcfHybrid_zero (G : List Bool → List Bool) (m : ℕ) (β_lt β_eq : ZMod (2 ^ m))
    (d : ℕ) (α : Fin d → Bool) (b : Bool) (lam : ℕ) :
    dcfHybrid G m β_lt β_eq d α b 0 lam =
      (ProbComp.eval (dcfGenAuxZMod G lam m d α β_lt β_eq)).map
        (fun p => encDCFKey d m (if b then p.2 else p.1)) := by
  rw [map_eval_dcfGenAuxZMod]
  simp only [dcfHybrid, dcfHybTail, PMF.map_comp, Function.comp_def]

private theorem zmod_affine_bijective {m : ℕ} (s₁ s₂ : Bool) (c : ZMod (2 ^ m)) :
    Function.Bijective (fun x : ZMod (2 ^ m) => signed s₁ (signed s₂ x + c)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y h => ?_, rfl⟩
  have h1 := congrArg (signed s₁) h
  simp only [signed_involutive, add_left_inj] at h1
  have h2 := congrArg (signed s₂) h1
  simpa only [signed_involutive] using h2

private theorem dcfHybTail_zero_zero {G : List Bool → List Bool} {lam m : ℕ} (hm : m ≤ lam)
    (b : Bool) (β_lt β_eq : ZMod (2 ^ m)) (α : Fin 0 → Bool) (σ : List Bool × Bool)
    (vAcc : ZMod (2 ^ m)) :
    dcfHybTail G lam m b β_lt β_eq 0 0 α σ vAcc = uniformList m := by
  set t₁ := if b then σ.2 else !σ.2
  set c : ZMod (2 ^ m) := -signed b (bitsToZModPow2 m σ.1) - vAcc + β_eq
  have hpt : ∀ s', dcfTailWordB G lam m b β_lt β_eq 0 α σ s' vAcc =
      zmodPow2ToBits m (signed t₁ (signed b (bitsToZModPow2 m s') + c)) := fun s' => by
    cases b <;> simp [dcfTailWordB, t₁, c] <;> abel_nf
  simp only [dcfHybTail, hpt]
  calc (uniformList lam).map (fun s' =>
          zmodPow2ToBits m (signed t₁ (signed b (bitsToZModPow2 m s') + c)))
      = (((uniformList lam).map (bitsToZModPow2 m)).map
          (fun x => signed t₁ (signed b x + c))).map (zmodPow2ToBits m) := by
        simp [PMF.map_comp, Function.comp_def]
    _ = ((PMF.uniformOfFintype (ZMod (2 ^ m))).map
          (Equiv.ofBijective _ (zmod_affine_bijective t₁ b c))).map (zmodPow2ToBits m) := by
        rw [uniformList_map_bitsToZModPow2 hm]; rfl
    _ = uniformList m := by
        rw [Cslib.Probability.PMF.uniformOfFintype_map_equiv,
          uniformOfFintype_map_zmodPow2ToBits]

private theorem dcfHybTail_one_one (G : List Bool → List Bool) (lam m : ℕ)
    (b : Bool) (β_lt β_eq : ZMod (2 ^ m)) (α : Fin 1 → Bool) (σ : List Bool × Bool)
    (vAcc : ZMod (2 ^ m)) :
    dcfHybTail G lam m b β_lt β_eq 1 1 α σ vAcc = uniformList ((lam + m + 2) + m) := by
  rw [uniformList_add]
  simp only [dcfHybTail]
  congr 1; funext c
  set σ' := dcfStep G lam m σ (decodeDCFCW lam m c) (α 0)
  simp only [PMF.map_comp, Function.comp_def]
  change (PMF.uniformOfFintype (ZMod (2 ^ m))).bind (fun vAcc' =>
      (uniformList lam).bind fun s' =>
        PMF.pure (c ++ dcfTailWordB G lam m b β_lt β_eq 0 (Fin.tail α) σ' s' vAcc')) =
    (uniformList m).map (c ++ ·)
  rw [PMF.bind_comm]
  have hconst : ∀ s' : List Bool,
      (PMF.uniformOfFintype (ZMod (2 ^ m))).bind (fun vAcc' =>
        PMF.pure (c ++ dcfTailWordB G lam m b β_lt β_eq 0 (Fin.tail α) σ' s' vAcc')) =
      (uniformList m).map (c ++ ·) := fun s' => by
    set t₁ := if b then σ'.2 else !σ'.2
    set s₀ := if b then s' else σ'.1
    set s₁ := if b then σ'.1 else s'
    set k : ZMod (2 ^ m) := bitsToZModPow2 m s₁ - bitsToZModPow2 m s₀ + β_eq
    have hpt : ∀ vAcc', dcfTailWordB G lam m b β_lt β_eq 0 (Fin.tail α) σ' s' vAcc' =
        zmodPow2ToBits m (signed t₁ (signed true vAcc' + k)) := fun vAcc' => by
      simp only [dcfTailWordB, t₁, s₀, s₁, k, signed_true]
      congr 2; abel
    change (PMF.uniformOfFintype (ZMod (2 ^ m))).map (fun vAcc' =>
      c ++ dcfTailWordB G lam m b β_lt β_eq 0 (Fin.tail α) σ' s' vAcc') = _
    simp only [hpt]
    calc (PMF.uniformOfFintype (ZMod (2 ^ m))).map
            (fun vAcc' => c ++ zmodPow2ToBits m (signed t₁ (signed true vAcc' + k)))
        = (((PMF.uniformOfFintype (ZMod (2 ^ m))).map
            (Equiv.ofBijective _ (zmod_affine_bijective t₁ true k))).map
            (zmodPow2ToBits m)).map (c ++ ·) := by
          simp [PMF.map_comp, Function.comp_def]
      _ = (uniformList m).map (c ++ ·) := by
          rw [Cslib.Probability.PMF.uniformOfFintype_map_equiv,
            uniformOfFintype_map_zmodPow2ToBits]
  simp only [hconst, PMF.bind_const]

/-- At the final hybrid `j = d`: for `d ≥ 1`, the uniform accumulator `V_α^{(d)}` one-time-pads
`cwOut` for every `lam`; for `d = 0`, the other party's seed pads `cwOut` whenever `m ≤ lam`. -/
theorem dcfHybTail_diag (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    ∀ (d : ℕ) (α : Fin d → Bool) (σ : List Bool × Bool) (vAcc : ZMod (2 ^ m)),
      (1 ≤ d ∨ m ≤ lam) →
      dcfHybTail G lam m b β_lt β_eq d d α σ vAcc = uniformList (d * (lam + m + 2) + m)
  | 0, α, σ, vAcc, h => by
    have hm : m ≤ lam := h.resolve_left (by omega)
    simpa only [Nat.zero_mul, Nat.zero_add] using
      dcfHybTail_zero_zero (G := G) hm b β_lt β_eq α σ vAcc
  | 1, α, σ, vAcc, _ => by
    simpa only [Nat.one_mul] using dcfHybTail_one_one G lam m b β_lt β_eq α σ vAcc
  | d + 2, α, σ, _, _ => by
    rw [show (d + 2) * (lam + m + 2) + m = (lam + m + 2) + ((d + 1) * (lam + m + 2) + m) by ring,
      uniformList_add]
    conv_lhs => rw [dcfHybTail]
    congr 1; funext c
    have ih : ∀ vAcc',
        dcfHybTail G lam m b β_lt β_eq (d + 1) (d + 1) (Fin.tail α)
          (dcfStep G lam m σ (decodeDCFCW lam m c) (α 0)) vAcc' =
        uniformList ((d + 1) * (lam + m + 2) + m) :=
      fun vAcc' => dcfHybTail_diag G lam m b β_lt β_eq (d + 1) _ _ vAcc' (Or.inl (by omega))
    simp only [ih, PMF.bind_const]

theorem dcfHybrid_last (G : List Bool → List Bool) (m : ℕ) (β_lt β_eq : ZMod (2 ^ m))
    (d : ℕ) (α : Fin d → Bool) (b : Bool) {lam : ℕ} (h : 1 ≤ d ∨ m ≤ lam) :
    dcfHybrid G m β_lt β_eq d α b d lam = ProbComp.eval (uniformDCFKeyWord d m lam b) := by
  simp only [dcfHybrid, dcfHybTail_diag G lam m b β_lt β_eq d α _ 0 h, uniformDCFKeyWord,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, PMF.map, Function.comp_def]

/-- Tail computed by the PRG reduction for hop `j`. -/
noncomputable def dcfHopTail (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    (j d : ℕ) → (Fin d → Bool) → List Bool × Bool → ZMod (2 ^ m) → List Bool →
      ProbComp (List Bool)
  | 0, 0, α, σ, vAcc, _ => pure (dcfTailWordB G lam m b β_lt β_eq 0 α σ [] vAcc)
  | 0, d + 1, α, σ, vAcc, w =>
    let cw := dcfLevelCWB lam m b (α 0) β_lt σ.2 (G σ.1) w vAcc
    let vAcc' := dcfNextAccB lam m b (α 0) σ.2 (G σ.1) w vAcc cw.2.1
    pure (dcfCWWord m cw ++ dcfTailWordB G lam m b β_lt β_eq d (Fin.tail α)
      (dcfStepW lam m (G σ.1) σ.2 cw (α 0))
      (dcfStepW lam m w (!σ.2) cw (α 0)).1 vAcc')
  | _ + 1, 0, α, σ, vAcc, _ => pure (dcfTailWordB G lam m b β_lt β_eq 0 α σ [] vAcc)
  | j + 1, d + 1, α, σ, _, w => do
    let c ← BitString.sampleList (lam + m + 2)
    let vBits ← BitString.sampleList m
    let rest ← dcfHopTail G lam m b β_lt β_eq j d (Fin.tail α)
      (dcfStep G lam m σ (decodeDCFCW lam m c) (α 0)) (bitsToZModPow2 m vBits) w
    pure (c ++ rest)

/-- Uniform PPT reduction for hop `j` of DCF single-key privacy. -/
noncomputable def dcfHopReduction (G : List Bool → List Bool) (m : ℕ) (β_lt β_eq : ZMod (2 ^ m))
    (d : ℕ) (α : Fin d → Bool) (b : Bool) (j lam : ℕ) (w : List Bool) : ProbComp (List Bool) := do
  let s ← BitString.sampleList lam
  let rest ← dcfHopTail G lam m b β_lt β_eq j d α (s, b) 0 w
  pure (s ++ b :: rest)

private theorem eval_dcfHopTail_succ (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) (j d : ℕ) (α : Fin (d + 1) → Bool) (σ : List Bool × Bool)
    (vAcc : ZMod (2 ^ m)) (w : List Bool) :
    ProbComp.eval (dcfHopTail G lam m b β_lt β_eq (j + 1) (d + 1) α σ vAcc w) =
      (uniformList (lam + m + 2)).bind fun c =>
        (PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun vAcc' =>
          (ProbComp.eval (dcfHopTail G lam m b β_lt β_eq j d (Fin.tail α)
            (dcfStep G lam m σ (decodeDCFCW lam m c) (α 0)) vAcc' w)).map (c ++ ·) := by
  simp only [dcfHopTail, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  congr 1; funext c
  rw [← uniformList_map_bitsToZModPow2 (le_refl m), PMF.bind_map]
  rfl

private theorem bind_dcfHopTail_succ (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) (j d : ℕ) (α : Fin (d + 1) → Bool) (σ : List Bool × Bool)
    (vAcc : ZMod (2 ^ m)) (p : PMF (List Bool)) :
    p.bind (fun w => ProbComp.eval (dcfHopTail G lam m b β_lt β_eq (j + 1) (d + 1) α σ vAcc w)) =
      (uniformList (lam + m + 2)).bind fun c =>
        (PMF.uniformOfFintype (ZMod (2 ^ m))).bind fun vAcc' =>
          (p.bind fun w => ProbComp.eval (dcfHopTail G lam m b β_lt β_eq j d (Fin.tail α)
            (dcfStep G lam m σ (decodeDCFCW lam m c) (α 0)) vAcc' w)).map (c ++ ·) := by
  simp only [eval_dcfHopTail_succ]
  rw [PMF.bind_comm]
  congr 1; funext c
  rw [PMF.bind_comm]
  congr 1; funext vAcc'
  simp only [PMF.map_bind]

theorem bind_generator_dcfHopTail (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    ∀ (j d : ℕ) (α : Fin d → Bool) (σ : List Bool × Bool) (vAcc : ZMod (2 ^ m)), j < d →
      (generatorEnsemble G lam).bind
          (fun w => ProbComp.eval (dcfHopTail G lam m b β_lt β_eq j d α σ vAcc w)) =
        dcfHybTail G lam m b β_lt β_eq j d α σ vAcc
  | _, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | 0, d + 1, α, σ, vAcc, _ => by
    simp only [generatorEnsemble, dcfHopTail, ProbComp.eval_pure, dcfHybTail, dcfTailWordB,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  | j + 1, d + 1, α, σ, vAcc, h => by
    rw [bind_dcfHopTail_succ]
    simp only [dcfHybTail]
    congr 1; funext c; congr 1; funext vAcc'
    rw [bind_generator_dcfHopTail G lam m b β_lt β_eq j d _ _ vAcc' (by omega)]

theorem bind_uniform_dcfHopTail (G : List Bool → List Bool) (lam m : ℕ) (b : Bool)
    (β_lt β_eq : ZMod (2 ^ m)) :
    ∀ (j d : ℕ) (α : Fin d → Bool) (σ : List Bool × Bool) (vAcc : ZMod (2 ^ m)), j < d →
      (uniformList (2 * lam + 2 * m + 2)).bind
          (fun w => ProbComp.eval (dcfHopTail G lam m b β_lt β_eq j d α σ vAcc w)) =
        dcfHybTail G lam m b β_lt β_eq (j + 1) d α σ vAcc
  | _, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | 0, d + 1, α, σ, vAcc, _ => by
    set F : List Bool × List Bool × ZMod (2 ^ m) → List Bool := fun p =>
      p.1 ++ dcfTailWordB G lam m b β_lt β_eq d (Fin.tail α)
        (dcfStep G lam m σ (decodeDCFCW lam m p.1) (α 0)) p.2.1 p.2.2 with hF
    have hpt : ∀ w,
        let cw := dcfLevelCWB lam m b (α 0) β_lt σ.2 (G σ.1) w vAcc
        let vAcc' := dcfNextAccB lam m b (α 0) σ.2 (G σ.1) w vAcc cw.2.1
        dcfCWWord m cw ++ dcfTailWordB G lam m b β_lt β_eq d (Fin.tail α)
          (dcfStepW lam m (G σ.1) σ.2 cw (α 0))
          (dcfStepW lam m w (!σ.2) cw (α 0)).1 vAcc' =
        F (dcfCWWord m cw, (dcfStepW lam m w (!σ.2) cw (α 0)).1, vAcc') := fun w => by
      have hlen : (dcfLevelCWB lam m b (α 0) β_lt σ.2 (G σ.1) w vAcc).1.length = lam := by
        simp [dcfLevelCWB]
      have hdec := decodeDCFCW_dcfCWWord_append hlen []
      simp only [List.append_nil] at hdec
      simp only [hF, dcfStep_def, hdec]
    simp only [dcfHopTail, ProbComp.eval_pure, hpt]
    have hL : ((uniformList (2 * lam + 2 * m + 2)).bind fun w =>
          let cw := dcfLevelCWB lam m b (α 0) β_lt σ.2 (G σ.1) w vAcc
          PMF.pure (F (dcfCWWord m cw, (dcfStepW lam m w (!σ.2) cw (α 0)).1,
            dcfNextAccB lam m b (α 0) σ.2 (G σ.1) w vAcc cw.2.1))) =
        ((uniformList (2 * lam + 2 * m + 2)).map fun w =>
          let cw := dcfLevelCWB lam m b (α 0) β_lt σ.2 (G σ.1) w vAcc
          (dcfCWWord m cw, (dcfStepW lam m w (!σ.2) cw (α 0)).1,
            dcfNextAccB lam m b (α 0) σ.2 (G σ.1) w vAcc cw.2.1)).map F := by
      rw [PMF.map_comp]; rfl
    rw [hL, dcf_uniform_level]
    simp only [dcfHybTail, PMF.map_bind, PMF.map_comp, Function.comp_def, hF]
  | j + 1, d + 1, α, σ, vAcc, h => by
    rw [bind_dcfHopTail_succ]
    simp only [dcfHybTail]
    congr 1; funext c; congr 1; funext vAcc'
    rw [bind_uniform_dcfHopTail G lam m b β_lt β_eq j d _ _ vAcc' (by omega)]

theorem bind_generator_dcfHopReduction (G : List Bool → List Bool) (m : ℕ)
    (β_lt β_eq : ZMod (2 ^ m)) {d : ℕ} (α : Fin d → Bool) (b : Bool) {j : ℕ} (hj : j < d)
    (lam : ℕ) :
    (generatorEnsemble G lam).bind
        (fun w => ProbComp.eval (dcfHopReduction G m β_lt β_eq d α b j lam w)) =
      dcfHybrid G m β_lt β_eq d α b j lam := by
  simp only [dcfHopReduction, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  simp only [dcfHybrid, ← bind_generator_dcfHopTail G lam m b β_lt β_eq j d α _ 0 hj,
    PMF.map, PMF.bind_bind, Function.comp_def]

theorem bind_uniform_dcfHopReduction (G : List Bool → List Bool) (m : ℕ)
    (β_lt β_eq : ZMod (2 ^ m)) {d : ℕ} (α : Fin d → Bool) (b : Bool) {j : ℕ} (hj : j < d)
    (lam : ℕ) :
    (uniformList (2 * lam + 2 * m + 2)).bind
        (fun w => ProbComp.eval (dcfHopReduction G m β_lt β_eq d α b j lam w)) =
      dcfHybrid G m β_lt β_eq d α b (j + 1) lam := by
  simp only [dcfHopReduction, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  simp only [dcfHybrid, ← bind_uniform_dcfHopTail G lam m b β_lt β_eq j d α _ 0 hj,
    PMF.map, PMF.bind_bind, Function.comp_def]

/-! ### Efficiency of the DCF reductions -/

section DCFPolyTime

variable {γ : Type} {input : γ ↪ List Bool}

private theorem polyTime_of_enc_eq {α β δ : Type*} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {encD : δ ↪ List Bool} {f : α → β} {g : α → δ}
    (hf : ComputableInPolyTime f encIn encB) (heq : ∀ a, encD (g a) = encB (f a)) :
    ComputableInPolyTime g encIn encD := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hf
  exact ⟨t, s, ht, hs, k, State, hfin, tm, fun a => by rw [heq a]; exact htm a⟩

private theorem polyTime_chunk {W : γ → List Bool} {Off N : γ → ℕ}
    (hW : ComputableInPolyTime W input encBits)
    (hOff : ComputableInPolyTime Off input encUnary)
    (hN : ComputableInPolyTime N input encUnary) :
    ComputableInPolyTime (fun x => chunk (W x) (Off x) (N x)) input encBits := by
  simp only [chunk_eq_map_range]
  fun_prop

private theorem polyTime_xorBits {N : γ → ℕ} {U V : γ → List Bool}
    (hN : ComputableInPolyTime N input encUnary)
    (hU : ComputableInPolyTime U input encBits)
    (hV : ComputableInPolyTime V input encBits) :
    ComputableInPolyTime (fun x => xorBits (N x) (U x) (V x)) input encBits := by
  simp only [xorBits_eq_map_range]
  fun_prop

private theorem polyTime_bitsToZModPow2 (m : ℕ) {W : γ → List Bool}
    (hW : ComputableInPolyTime W input encBits) :
    ComputableInPolyTime (fun x => bitsToZModPow2 m (W x)) input (encZModPow2 m) :=
  polyTime_of_enc_eq (encB := encBits) (f := fun x => chunk (W x) 0 m)
    (polyTime_chunk hW (by fun_prop) (by fun_prop))
    (fun x => by simp [zmodPow2ToBits_bitsToZModPow2])

private theorem polyTime_zmodPow2ToBits (m : ℕ) {V : γ → ZMod (2 ^ m)}
    (hV : ComputableInPolyTime V input (encZModPow2 m)) :
    ComputableInPolyTime (fun x => zmodPow2ToBits m (V x)) input encBits :=
  polyTime_of_enc_eq hV (fun _ => rfl)

private abbrev encDCFCW (m : ℕ) : DCFCorrectionWord (ZMod (2 ^ m)) ↪ List Bool :=
  encPair encBits (encPair (encZModPow2 m) (encPair encBool encBool))

private theorem polyTime_dcfExpSeed (m : ℕ) (bit : Bool) {N : γ → ℕ} {W : γ → List Bool}
    (hN : ComputableInPolyTime N input encUnary) (hW : ComputableInPolyTime W input encBits) :
    ComputableInPolyTime (fun x => dcfExpSeed (N x) m (W x) bit) input encBits := by
  simp only [dcfExpSeed_def]
  exact polyTime_chunk hW (by cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop)
    hN

private theorem polyTime_dcfExpVal (m : ℕ) (bit : Bool) {N : γ → ℕ} {W : γ → List Bool}
    (hN : ComputableInPolyTime N input encUnary) (hW : ComputableInPolyTime W input encBits) :
    ComputableInPolyTime (fun x => bitsToZModPow2 m (dcfExpVal (N x) m (W x) bit))
      input (encZModPow2 m) := by
  simp only [dcfExpVal_def]
  exact polyTime_bitsToZModPow2 m
    (polyTime_chunk hW (by cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop)
      (by fun_prop))

private theorem polyTime_dcfExpCtrl (m : ℕ) (bit : Bool) {N : γ → ℕ} {W : γ → List Bool}
    (hN : ComputableInPolyTime N input encUnary) (hW : ComputableInPolyTime W input encBits) :
    ComputableInPolyTime (fun x => dcfExpCtrl (N x) m (W x) bit) input encBool := by
  simp only [dcfExpCtrl_def]
  cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private theorem polyTime_dcfLevelCWB (m : ℕ) (b a : Bool) (β_lt : ZMod (2 ^ m))
    {N : γ → ℕ} {T : γ → Bool} {Wb Wo : γ → List Bool} {V : γ → ZMod (2 ^ m)}
    (hN : ComputableInPolyTime N input encUnary) (hT : ComputableInPolyTime T input encBool)
    (hWb : ComputableInPolyTime Wb input encBits) (hWo : ComputableInPolyTime Wo input encBits)
    (hV : ComputableInPolyTime V input (encZModPow2 m)) :
    ComputableInPolyTime
      (fun x => dcfLevelCWB (N x) m b a β_lt (T x) (Wb x) (Wo x) (V x))
      input (encDCFCW m) := by
  simp only [dcfLevelCWB, dcfLevelCW_def]
  have hW₀ : ComputableInPolyTime (fun x => if b then Wo x else Wb x) input encBits := by
    cases b <;> simpa
  have hW₁ : ComputableInPolyTime (fun x => if b then Wb x else Wo x) input encBits := by
    cases b <;> simpa
  have hT₁ : ComputableInPolyTime (fun x => if b then T x else !T x) input encBool := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop
    · simp only [↓reduceIte]; exact hT
  have hsCW := polyTime_xorBits hN (polyTime_dcfExpSeed m (!a) hN hW₀)
    (polyTime_dcfExpSeed m (!a) hN hW₁)
  have hv₀ := polyTime_dcfExpVal m (!a) hN hW₀
  have hv₁ := polyTime_dcfExpVal m (!a) hN hW₁
  let fVal : Bool × ZMod (2 ^ m) × ZMod (2 ^ m) × ZMod (2 ^ m) → ZMod (2 ^ m) :=
    fun p => signed p.1 (p.2.1 - p.2.2.1 - p.2.2.2 + if a then β_lt else 0)
  have hvCW := (ComputableInPolyTime.of_finite (encOut := encZModPow2 m) fVal).comp
    (hT₁.prod (hv₁.prod (hv₀.prod hV)))
  have hcL₀ := polyTime_dcfExpCtrl m false hN hW₀
  have hcL₁ := polyTime_dcfExpCtrl m false hN hW₁
  have hcR₀ := polyTime_dcfExpCtrl m true hN hW₀
  have hcR₁ := polyTime_dcfExpCtrl m true hN hW₁
  have htL : ComputableInPolyTime (fun x =>
      dcfExpCtrl (N x) m (if b then Wo x else Wb x) false ^^
        dcfExpCtrl (N x) m (if b then Wb x else Wo x) false ^^ !a) input encBool := by fun_prop
  have htR : ComputableInPolyTime (fun x =>
      dcfExpCtrl (N x) m (if b then Wo x else Wb x) true ^^
        dcfExpCtrl (N x) m (if b then Wb x else Wo x) true ^^ a) input encBool := by fun_prop
  exact hsCW.prod (hvCW.prod (htL.prod htR))

private theorem polyTime_dcfNextAccB (m : ℕ) (b a : Bool)
    {N : γ → ℕ} {T : γ → Bool} {Wb Wo : γ → List Bool} {V VCW : γ → ZMod (2 ^ m)}
    (hN : ComputableInPolyTime N input encUnary) (hT : ComputableInPolyTime T input encBool)
    (hWb : ComputableInPolyTime Wb input encBits) (hWo : ComputableInPolyTime Wo input encBits)
    (hV : ComputableInPolyTime V input (encZModPow2 m))
    (hVCW : ComputableInPolyTime VCW input (encZModPow2 m)) :
    ComputableInPolyTime
      (fun x => dcfNextAccB (N x) m b a (T x) (Wb x) (Wo x) (V x) (VCW x))
      input (encZModPow2 m) := by
  simp only [dcfNextAccB, dcfNextAcc_def]
  have hW₀ : ComputableInPolyTime (fun x => if b then Wo x else Wb x) input encBits := by
    cases b <;> simpa
  have hW₁ : ComputableInPolyTime (fun x => if b then Wb x else Wo x) input encBits := by
    cases b <;> simpa
  have hT₁ : ComputableInPolyTime (fun x => if b then T x else !T x) input encBool := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop
    · simp only [↓reduceIte]; exact hT
  have hv₀ := polyTime_dcfExpVal m a hN hW₀
  have hv₁ := polyTime_dcfExpVal m a hN hW₁
  let fNext : Bool × ZMod (2 ^ m) × ZMod (2 ^ m) × ZMod (2 ^ m) × ZMod (2 ^ m) → ZMod (2 ^ m) :=
    fun p => p.2.2.2.1 + (p.2.1 - p.2.2.1) + signed p.1 p.2.2.2.2
  exact (ComputableInPolyTime.of_finite fNext).comp
    (hT₁.prod (hv₀.prod (hv₁.prod (hV.prod hVCW))))

private theorem polyTime_dcfCWWord (m : ℕ) {C : γ → DCFCorrectionWord (ZMod (2 ^ m))}
    (hC : ComputableInPolyTime C input (encDCFCW m)) :
    ComputableInPolyTime (fun x => dcfCWWord m (C x)) input encBits := by
  simp only [dcfCWWord_def]
  have h1 : ComputableInPolyTime (fun x => (C x).1) input encBits := hC.fst'
  have h2 : ComputableInPolyTime (fun x => zmodPow2ToBits m (C x).2.1) input encBits :=
    polyTime_zmodPow2ToBits m hC.snd'.fst'
  have h3 : ComputableInPolyTime (fun x => (C x).2.2.1) input encBool := hC.snd'.snd'.fst'
  have h4 : ComputableInPolyTime (fun x => (C x).2.2.2) input encBool := hC.snd'.snd'.snd'
  fun_prop

private theorem polyTime_dcfStepW (m : ℕ) (bit : Bool) {N : γ → ℕ} {W : γ → List Bool}
    {T : γ → Bool} {C : γ → DCFCorrectionWord (ZMod (2 ^ m))}
    (hN : ComputableInPolyTime N input encUnary) (hW : ComputableInPolyTime W input encBits)
    (hT : ComputableInPolyTime T input encBool)
    (hC : ComputableInPolyTime C input (encDCFCW m)) :
    ComputableInPolyTime (fun x => dcfStepW (N x) m (W x) (T x) (C x) bit)
      input (encPair encBits encBool) := by
  simp only [dcfStepW_def]
  have hseed := polyTime_dcfExpSeed m bit hN hW
  have hxor := polyTime_xorBits hN hseed hC.fst'
  have hctrlW := polyTime_dcfExpCtrl m bit hN hW
  have hctrlC : ComputableInPolyTime (fun x => dcfCWCtrl (C x) bit) input encBool := by
    simp only [dcfCWCtrl_def]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hC.snd'.snd'.fst'
    · simp only [↓reduceIte]; exact hC.snd'.snd'.snd'
  fun_prop

private theorem polyTime_decodeDCFCW (m : ℕ) {N : γ → ℕ} {W : γ → List Bool}
    (hN : ComputableInPolyTime N input encUnary) (hW : ComputableInPolyTime W input encBits) :
    ComputableInPolyTime (fun x => decodeDCFCW (N x) m (W x)) input (encDCFCW m) := by
  simp only [decodeDCFCW_def]
  have h1 := polyTime_chunk hW (ComputableInPolyTime.const 0) hN
  have h2 := polyTime_bitsToZModPow2 m (polyTime_chunk hW hN (ComputableInPolyTime.const m))
  have h3 : ComputableInPolyTime (fun x => (W x).getD (N x + m) false) input encBool := by
    fun_prop
  have h4 : ComputableInPolyTime (fun x => (W x).getD (N x + m + 1) false) input encBool := by
    fun_prop
  exact h1.prod (h2.prod (h3.prod h4))

theorem polyTime_dcfTailWordB {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m : ℕ) (b : Bool) (β_lt β_eq : ZMod (2 ^ m)) :
    ∀ (d : ℕ) (α : Fin d → Bool) {γ : Type} {input : γ ↪ List Bool}
      {N : γ → ℕ} {S : γ → List Bool × Bool} {So : γ → List Bool} {V : γ → ZMod (2 ^ m)},
      ComputableInPolyTime N input encUnary →
      ComputableInPolyTime S input (encPair encBits encBool) →
      ComputableInPolyTime So input encBits →
      ComputableInPolyTime V input (encZModPow2 m) →
      ComputableInPolyTime
        (fun x => dcfTailWordB G (N x) m b β_lt β_eq d α (S x) (So x) (V x)) input encBits
  | 0, _, γ, input, _, S, So, V, _, hS, hSo, hV => by
    simp only [dcfTailWordB]
    have hT₁ : ComputableInPolyTime (fun x => if b then (S x).2 else !(S x).2) input encBool := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop
      · simp only [↓reduceIte]; fun_prop
    have hvS := polyTime_bitsToZModPow2 m
      (by fun_prop : ComputableInPolyTime (fun x => (S x).1) input encBits)
    have hvSo := polyTime_bitsToZModPow2 m hSo
    have hv₀ : ComputableInPolyTime (fun x => bitsToZModPow2 m (if b then So x else (S x).1))
        input (encZModPow2 m) := by cases b <;> simpa
    have hv₁ : ComputableInPolyTime (fun x => bitsToZModPow2 m (if b then (S x).1 else So x))
        input (encZModPow2 m) := by cases b <;> simpa
    let fLeaf : Bool × ZMod (2 ^ m) × ZMod (2 ^ m) × ZMod (2 ^ m) → ZMod (2 ^ m) :=
      fun p => signed p.1 (p.2.1 - p.2.2.1 - p.2.2.2 + β_eq)
    exact polyTime_zmodPow2ToBits m
      ((ComputableInPolyTime.of_finite fLeaf).comp (hT₁.prod (hv₁.prod (hv₀.prod hV))))
  | d + 1, α, γ, input, N, S, So, V, hN, hS, hSo, hV => by
    simp only [dcfTailWordB]
    have hWb : ComputableInPolyTime (fun x => G (S x).1) input encBits := by fun_prop
    have hWo : ComputableInPolyTime (fun x => G (So x)) input encBits := by fun_prop
    have hT : ComputableInPolyTime (fun x => (S x).2) input encBool := by fun_prop
    have hnT : ComputableInPolyTime (fun x => !(S x).2) input encBool := by fun_prop
    have hC := polyTime_dcfLevelCWB m b (α 0) β_lt hN hT hWb hWo hV
    have hV' := polyTime_dcfNextAccB m b (α 0) hN hT hWb hWo hV hC.snd'.fst'
    have hS' := polyTime_dcfStepW m (α 0) hN hWb hT hC
    have hSo' := (polyTime_dcfStepW m (α 0) hN hWo hnT hC).fst'
    exact ComputableInPolyTime.bitsAppend (polyTime_dcfCWWord m hC)
      (polyTime_dcfTailWordB hG m b β_lt β_eq d (Fin.tail α) hN hS' hSo' hV')

theorem isPPTOn_dcfHopTail {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m : ℕ) (b : Bool) (β_lt β_eq : ZMod (2 ^ m)) :
    ∀ (j d : ℕ) (α : Fin d → Bool) {γ : Type} {input : γ ↪ List Bool}
      {N : γ → ℕ} {S : γ → List Bool × Bool} {V : γ → ZMod (2 ^ m)} {W : γ → List Bool},
      ComputableInPolyTime N input encUnary →
      ComputableInPolyTime S input (encPair encBits encBool) →
      ComputableInPolyTime V input (encZModPow2 m) →
      ComputableInPolyTime W input encBits →
      IsPPTOn input encBits
        (fun x => dcfHopTail G (N x) m b β_lt β_eq j d α (S x) (V x) (W x))
  | 0, 0, α, γ, input, N, S, V, _, hN, hS, hV, _ => by
    simp only [dcfHopTail]
    exact (polyTime_dcfTailWordB hG m b β_lt β_eq 0 α hN hS (by fun_prop) hV).isPPTOn
  | _ + 1, 0, α, γ, input, N, S, V, _, hN, hS, hV, _ => by
    simp only [dcfHopTail]
    exact (polyTime_dcfTailWordB hG m b β_lt β_eq 0 α hN hS (by fun_prop) hV).isPPTOn
  | 0, d + 1, α, γ, input, N, S, V, W, hN, hS, hV, hW => by
    simp only [dcfHopTail]
    have hWb : ComputableInPolyTime (fun x => G (S x).1) input encBits := by fun_prop
    have hT : ComputableInPolyTime (fun x => (S x).2) input encBool := by fun_prop
    have hnT : ComputableInPolyTime (fun x => !(S x).2) input encBool := by fun_prop
    have hC := polyTime_dcfLevelCWB m b (α 0) β_lt hN hT hWb hW hV
    have hV' := polyTime_dcfNextAccB m b (α 0) hN hT hWb hW hV hC.snd'.fst'
    have hS' := polyTime_dcfStepW m (α 0) hN hWb hT hC
    have hSo' := (polyTime_dcfStepW m (α 0) hN hW hnT hC).fst'
    exact (ComputableInPolyTime.bitsAppend (polyTime_dcfCWWord m hC)
      (polyTime_dcfTailWordB hG m b β_lt β_eq d (Fin.tail α) hN hS' hSo' hV')).isPPTOn
  | j + 1, d + 1, α, γ, input, N, S, _, W, hN, hS, _, hW => by
    simp only [dcfHopTail]
    let enc1 := encPair input encBits
    let enc2 := encPair enc1 encBits
    have hN2 : ComputableInPolyTime (fun p : (γ × List Bool) × List Bool => N p.1.1)
        enc2 encUnary := by fun_prop
    have hS2 : ComputableInPolyTime (fun p : (γ × List Bool) × List Bool =>
        dcfStep G (N p.1.1) m (S p.1.1) (decodeDCFCW (N p.1.1) m p.1.2) (α 0))
        enc2 (encPair encBits encBool) := by
      simp only [dcfStep_def]
      exact polyTime_dcfStepW m (α 0) hN2 (by fun_prop) (by fun_prop)
        (polyTime_decodeDCFCW m hN2 (by fun_prop))
    have hV2 : ComputableInPolyTime (fun p : (γ × List Bool) × List Bool =>
        bitsToZModPow2 m p.2) enc2 (encZModPow2 m) := polyTime_bitsToZModPow2 m (by fun_prop)
    have hW2 : ComputableInPolyTime (fun p : (γ × List Bool) × List Bool => W p.1.1)
        enc2 encBits := by fun_prop
    exact (ComputableInPolyTime.sampleList (by fun_prop)).bind_with
      ((ComputableInPolyTime.sampleList (by fun_prop)).bind_with
        ((isPPTOn_dcfHopTail hG m b β_lt β_eq j d (Fin.tail α) hN2 hS2 hV2 hW2).bind_with
          (ComputableInPolyTime.isPPTOn (by fun_prop))))

/-- Every DCF hop reduction is uniform strict PPT whenever `G` is polynomial time. -/
theorem isPPT_dcfHopReduction {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m : ℕ) (β_lt β_eq : ZMod (2 ^ m))
    (d : ℕ) (α : Fin d → Bool) (b : Bool) (j : ℕ) :
    IsPPT encBits (dcfHopReduction G m β_lt β_eq d α b j) := by
  apply IsPPTOn.isPPT
  have hS : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => (p.2, b))
      (encPair (encPair encUnary encBits) encBits) (encPair encBits encBool) := by fun_prop
  exact (ComputableInPolyTime.sampleList (by fun_prop)).bind_with
    ((isPPTOn_dcfHopTail hG m b β_lt β_eq j d α (by fun_prop) hS (by fun_prop)
      (by fun_prop)).bind_with (ComputableInPolyTime.isPPTOn (by fun_prop)))

end DCFPolyTime

/-! ### Single-key DCF privacy -/

private theorem dcf_ci_congr {X X' Y Y' : ℕ → PMF (List Bool)} (hX : ∀ n, X n = X' n)
    (hY : ∀ n, Y n = Y' n) (h : ComputationallyIndistinguishable X Y) :
    ComputationallyIndistinguishable X' Y' := by
  rwa [← funext hX, ← funext hY]

private theorem dcf_ci_of_eventually_eq {X Y : ℕ → PMF (List Bool)} (n₀ : ℕ)
    (h : ∀ n, n₀ ≤ n → X n = Y n) :
    ComputationallyIndistinguishable X Y := by
  intro adversary _
  refine negligible_zero.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
  simp [h n hn]

/-- **DCF single-key privacy.** Under a PRG `G : {0,1}^λ → {0,1}^{2λ+2m+2}`, for fixed `m` and `d`,
party `b`, threshold `α`, and payloads `β_lt, β_eq : ZMod (2 ^ m)`, party `b`'s encoded key is
computationally indistinguishable from `uniformDCFKeyWord d m lam b`. -/
theorem dcf_singleKey_indistinguishable {G : List Bool → List Bool} {m : ℕ}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2 * m + 2)) (d : ℕ) (b : Bool)
    (α : Fin d → Bool) (β_lt β_eq : ZMod (2 ^ m)) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (dcfGenAuxZMod G lam m d α β_lt β_eq)).map
        (fun p => encDCFKey d m (if b then p.2 else p.1)))
      (fun lam => ProbComp.eval (uniformDCFKeyWord d m lam b)) := by
  have hprg := hG.indistinguishable
  have hop : ∀ j, j < d →
      ComputationallyIndistinguishable (dcfHybrid G m β_lt β_eq d α b j)
        (dcfHybrid G m β_lt β_eq d α b (j + 1)) := fun j hj =>
    dcf_ci_congr (bind_generator_dcfHopReduction G m β_lt β_eq α b hj)
      (bind_uniform_dcfHopReduction G m β_lt β_eq α b hj)
      (hprg.bind (isPPT_dcfHopReduction hG.polyTime m β_lt β_eq d α b j))
  have hchain : ∀ j, j ≤ d →
      ComputationallyIndistinguishable (dcfHybrid G m β_lt β_eq d α b 0)
        (dcfHybrid G m β_lt β_eq d α b j) := by
    intro j
    induction j with
    | zero => exact fun _ => ComputationallyIndistinguishable.refl _
    | succ j ih => exact fun hj => (ih (by omega)).trans (hop j (by omega))
  exact dcf_ci_congr (dcfHybrid_zero G m β_lt β_eq d α b) (fun _ => rfl)
    ((hchain d le_rfl).trans
      (dcf_ci_of_eventually_eq m fun n hn =>
        dcfHybrid_last G m β_lt β_eq d α b (Or.inr hn)))

/-- Any two strict comparison functions `(α₀, β₀)` and `(α₁, β₁)` over `ZMod (2 ^ m)` produce
computationally indistinguishable keys for each single party `b`. -/
theorem dcf_keys_indistinguishable {G : List Bool → List Bool} {m : ℕ}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2 * m + 2)) (d : ℕ) (b : Bool)
    (α₀ α₁ : Fin d → Bool) (β₀ β₁ : ZMod (2 ^ m)) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (dcfGenZMod G lam m d α₀ β₀)).map
        (fun p => encDCFKey d m (if b then p.2 else p.1)))
      (fun lam => (ProbComp.eval (dcfGenZMod G lam m d α₁ β₁)).map
        (fun p => encDCFKey d m (if b then p.2 else p.1))) := by
  simp only [dcfGenZMod_eq_aux]
  exact (dcf_singleKey_indistinguishable hG d b α₀ β₀ 0).trans
    (dcf_singleKey_indistinguishable hG d b α₁ β₁ 0).symm

/-- Any two generalized comparison functions produce computationally indistinguishable keys for
each single party `b`. -/
theorem dcfAux_keys_indistinguishable {G : List Bool → List Bool} {m : ℕ}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2 * m + 2)) (d : ℕ) (b : Bool)
    (α₀ α₁ : Fin d → Bool) (β_lt₀ β_lt₁ β_eq₀ β_eq₁ : ZMod (2 ^ m)) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (dcfGenAuxZMod G lam m d α₀ β_lt₀ β_eq₀)).map
        (fun p => encDCFKey d m (if b then p.2 else p.1)))
      (fun lam => (ProbComp.eval (dcfGenAuxZMod G lam m d α₁ β_lt₁ β_eq₁)).map
        (fun p => encDCFKey d m (if b then p.2 else p.1))) :=
  (dcf_singleKey_indistinguishable hG d b α₀ β_lt₀ β_eq₀).trans
    (dcf_singleKey_indistinguishable hG d b α₁ β_lt₁ β_eq₁).symm

/-! ### Layer 4b: Single-key DIF privacy -/

/-- Ideal DIF key word for `party`: concatenation of two independent uniform DCF key words. -/
noncomputable def uniformDIFKeyWord (d m lam : ℕ) (party : Bool) : ProbComp (List Bool) := do
  let wHi ← uniformDCFKeyWord d m lam party
  let wLo ← uniformDCFKeyWord d m lam party
  pure (wHi ++ wLo)

private noncomputable def sampleRealDCFKeyWord (G : List Bool → List Bool) (m d : ℕ)
    (α : Fin d → Bool) (β_lt β_eq : ZMod (2 ^ m)) (party : Bool) (lam : ℕ) :
    ProbComp (List Bool) := do
  let s ← BitString.sampleList lam
  let s' ← BitString.sampleList lam
  pure (s ++ party :: dcfTailWordB G lam m party β_lt β_eq d α (s, party) s' 0)

private theorem eval_sampleRealDCFKeyWord (G : List Bool → List Bool) (m d : ℕ)
    (α : Fin d → Bool) (β_lt β_eq : ZMod (2 ^ m)) (party : Bool) (lam : ℕ) :
    ProbComp.eval (sampleRealDCFKeyWord G m d α β_lt β_eq party lam) =
      (ProbComp.eval (dcfGenAuxZMod G lam m d α β_lt β_eq)).map
        (fun p => encDCFKey d m (if party then p.2 else p.1)) := by
  rw [map_eval_dcfGenAuxZMod]
  simp only [sampleRealDCFKeyWord, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure, PMF.map, Function.comp_def]

private theorem isPPTOn_sampleRealDCFKeyWord {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m d : ℕ) (α : Fin d → Bool)
    (β_lt β_eq : ZMod (2 ^ m)) (party : Bool) :
    IsPPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => sampleRealDCFKeyWord G m d α β_lt β_eq party p.1) := by
  simp only [sampleRealDCFKeyWord]
  have hN : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p.1.1.1)
      (encPair (encPair (encPair encUnary encBits) encBits) encBits) encUnary := by fun_prop
  have hS : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool => (p.1.2, party))
      (encPair (encPair (encPair encUnary encBits) encBits) encBits)
      (encPair encBits encBool) := by fun_prop
  have hSo : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p.2)
      (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits := by fun_prop
  have hV : ComputableInPolyTime
      (fun _ : ((ℕ × List Bool) × List Bool) × List Bool => (0 : ZMod (2 ^ m)))
      (encPair (encPair (encPair encUnary encBits) encBits) encBits) (encZModPow2 m) :=
    ComputableInPolyTime.const 0
  have htail := polyTime_dcfTailWordB hG m party β_lt β_eq d α hN hS hSo hV
  have hbody : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        p.1.2 ++ party :: dcfTailWordB G p.1.1.1 m party β_lt β_eq d α (p.1.2, party) p.2 0)
      (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits := by fun_prop
  exact (ComputableInPolyTime.sampleList (by fun_prop)).bind_with
    ((ComputableInPolyTime.sampleList (by fun_prop)).bind_with hbody.isPPTOn)

private theorem isPPTOn_uniformDCFKeyWord (d m : ℕ) (party : Bool) :
    IsPPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => uniformDCFKeyWord d m p.1 party) := by
  simp only [uniformDCFKeyWord]
  have h1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1)
      (encPair (encPair encUnary encBits) encBits) encUnary := by fun_prop
  have hlen : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => d * (p.1.1 + m + 2) + m)
      (encPair (encPair encUnary encBits) encBits) encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const d).prod
          (ComputableInPolyTime.unary_add.comp
            ((ComputableInPolyTime.unary_add.comp
              (h1.prod (ComputableInPolyTime.const m))).prod
              (ComputableInPolyTime.const 2))))).prod
        (ComputableInPolyTime.const m))
  exact (ComputableInPolyTime.sampleList (by fun_prop)).bind_with
    ((ComputableInPolyTime.sampleList hlen).bind_with
      (ComputableInPolyTime.isPPTOn (by fun_prop)))

/-- **DIF single-key privacy.** Under a PRG `G : {0,1}^λ → {0,1}^{2λ+2m+2}`, party `party`'s
encoded DIF key is computationally indistinguishable from two independent uniform DCF key words. -/
theorem dif_singleKey_indistinguishable {G : List Bool → List Bool} {m : ℕ}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2 * m + 2)) (d : ℕ) (party : Bool)
    (a b : Fin d → Bool) (β : ZMod (2 ^ m)) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (difGenZMod G lam m d a b β)).map
        (fun p => encDIFKey d m (if party then p.2 else p.1)))
      (fun lam => ProbComp.eval (uniformDIFKeyWord d m lam party)) := by
  set β' : ZMod (2 ^ m) := if bitLe a b then β else 0
  let postLo : ℕ → List Bool → ProbComp (List Bool) := fun lam wHi => do
    let wLo ← sampleRealDCFKeyWord G m d a β' 0 party lam
    pure (wHi ++ wLo)
  have hcatLo : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2 ++ p.2)
      (encPair (encPair encUnary encBits) encBits) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.fst _ _).snd'
      (ComputableInPolyTime.snd _ _)
  have hpostLo : IsPPT encBits postLo :=
    IsPPTOn.isPPT ((isPPTOn_sampleRealDCFKeyWord hG.polyTime m d a β' 0 party).bind_with
      hcatLo.isPPTOn)
  let postHi : ℕ → List Bool → ProbComp (List Bool) := fun lam wLo => do
    let wHi ← uniformDCFKeyWord d m lam party
    pure (wHi ++ wLo)
  have hcatHi : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2 ++ p.1.2)
      (encPair (encPair encUnary encBits) encBits) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.fst _ _).snd'
  have hpostHi : IsPPT encBits postHi :=
    IsPPTOn.isPPT ((isPPTOn_uniformDCFKeyWord d m party).bind_with hcatHi.isPPTOn)
  have h1 := (dcf_singleKey_indistinguishable hG d party b β' β').bind hpostLo
  have h2 := (dcf_singleKey_indistinguishable hG d party a β' 0).bind hpostHi
  have hmid : ∀ lam,
      (ProbComp.eval (uniformDCFKeyWord d m lam party)).bind
          (fun wHi => ProbComp.eval (postLo lam wHi)) =
      ((ProbComp.eval (dcfGenAuxZMod G lam m d a β' 0)).map
          (fun p => encDCFKey d m (if party then p.2 else p.1))).bind
          (fun wLo => ProbComp.eval (postHi lam wLo)) := fun lam => by
    simp only [postLo, postHi, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_sampleRealDCFKeyWord]
    exact PMF.bind_comm _ _ _
  refine (dcf_ci_congr (fun lam => (map_eval_difGenZMod G lam m d a b β party).symm)
    hmid ?_).trans (dcf_ci_congr (fun _ => rfl) (fun lam => ?_) h2)
  · exact dcf_ci_congr (fun lam => by
      simp only [postLo, ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleRealDCFKeyWord,
        PMF.map, Function.comp_def, β']) (fun _ => rfl) h1
  · simp only [postHi, uniformDIFKeyWord, ProbComp.eval_bind, ProbComp.eval_pure]
    exact PMF.bind_comm _ _ _

/-- Any two closed intervals `(a₀, b₀, β₀)` and `(a₁, b₁, β₁)` over `ZMod (2 ^ m)` produce
computationally indistinguishable DIF keys for each single party. -/
theorem dif_keys_indistinguishable {G : List Bool → List Bool} {m : ℕ}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2 * m + 2)) (d : ℕ) (party : Bool)
    (a₀ b₀ a₁ b₁ : Fin d → Bool) (β₀ β₁ : ZMod (2 ^ m)) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (difGenZMod G lam m d a₀ b₀ β₀)).map
        (fun p => encDIFKey d m (if party then p.2 else p.1)))
      (fun lam => (ProbComp.eval (difGenZMod G lam m d a₁ b₁ β₁)).map
        (fun p => encDIFKey d m (if party then p.2 else p.1))) :=
  (dif_singleKey_indistinguishable hG d party a₀ b₀ β₀).trans
    (dif_singleKey_indistinguishable hG d party a₁ b₁ β₁).symm

end PaperLib.InformationTheory.Cryptography.FunctionSecretSharing
