module

public import PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.StructureAware

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Uniform.Translate
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum.Prime

/-!
# Two-Stage GRS '22 Spatial-Hashing Fuzzy PSI Protocol

This module formalizes the **two-stage Garimella–Rosulek–Singh [GarimellaRS2022] spatial-hashing
fuzzy PSI protocol** (`twoStageSpatialFPSI`) stacked directly on
`PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.StructureAware`,
`ObliviousKeyValueStore.{Basic,VOLEPSI}` [GarimellaPRTY2021; RindalS2021], and
`FunctionSecretSharing.{DCF,DCFPrivacy}` [BoyleGI2016; BoyleCGIKR2021].

## Architecture (eliminating `3δ` single-stage leakage)

As shown by `spatialCellOnly_leaks_threeDelta`, any 1-stage spatial-cell PSI protocol that reveals
`cellInter δ X Y` leaks non-matches up to distance `3 * δ` with distinguishing advantage `1`.
`twoStageSpatialFPSI` eliminates this leakage completely via two stages:

1. **Stage 1 (Single-VOLE + slack-OKVS oblivious cell-to-share routing).** Using ONE randomized
   linear OKVS store `P ← encodeDist (O.rowMatrix (spatialQueryKeys δ Y)) R (H ∘ spatialQueryKeys)`
   with genuine slack `m > n_Q` (`n_Q = (queryCells δ Y).card ≤ n_Y * 2 ^ d`), ONE length-`m` VOLE
   correlation `c ← voleIdealDist F m`, and an outer random oracle `H₂ : F → (Fin d → ZMod M) × F`:
   * Receiver sends `A = P - c.u` (`m` field elements).
   * Sender holds fresh independent uniform additive shares `s_S : Fin n_X → (Fin d → ZMod M) × F`
     and sends
     `stage1Msg a = ((embedMod M (X a), 0) - s_S a) + H₂ (senderOPRF c P (gridCell (X a)))`.
   * Receiver locally derives
     `s_R a q = stage1Msg a - H₂ (receiverOPRF c (spatialQueryKeys δ Y q))`.
   * Because `s_S` one-time-pads `stage1Msg`, the Receiver's entire Stage-1 view (including `P`,
     `c.u`, `c.v`, `A`, its RO replies `oracleOnY`, and `stage1Msg`) is identically distributed to
     independent uniform randomness, revealing ZERO information about `cellInter` even at distance
     `2δ` or `3δ`!
2. **Stage 2 (Ideal `(F_ball, F_OR)` private `L_∞` ball membership + oblivious OR).** On the
   additive shares `(s_S a, s_R a q)`:
   * For cell matches `gridCell (2 * δ + 1) (X a) = spatialQueryKeys δ Y q`,
     `s_S a + s_R a q = (embedMod M (X a), 0)`, and with `4 * δ < M` the modular ball check has
     ZERO wraparound (`distLinf_le_of_inBallMod_of_mem_cellCoverLinf`), rejecting every
     `cellInter \ fuzzyInter` pair with probability `1`.
   * For cell mismatches, the authentication component equals `0` only on a raw VOLE-OPRF collision
     (`≤ 1 / |F|`) or an outer-RO collision (`≤ 1 / |F|`), yielding total false-positive probability
     `≤ 2 * n_X * n_Y * 2 ^ d / |F|` with ZERO `hsep` hypothesis!
   * `F_OR` outputs only the single Boolean per query point `Y b`, and `succinctBallDIF` in
     `StructureAware.lean` realizes `F_ball` with key size `O(d * w * (λ + m))` (independent of `δ`)
     and computational PRG key privacy.

## Scope and limitations

* Adversaries are semi-honest (honest-but-curious).
* Stage 1 operates in the ideal single-VOLE (`voleIdealDist F m`) and random-oracle (`H₂`) hybrid
  model; Stage 2 operates in the ideal `(F_ball, F_OR)` hybrid model (with `succinctBallDIF` in
  `StructureAware.lean` proving succinct key size and PRG key privacy for `F_ball`).

## References

* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRS2022]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from Vector-OLE*][RindalS2021]
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPRTY2021]
-/

public section

open Matrix Cslib.Crypto.Protocols.VOLE Cslib.Probability
open PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore
open scoped ENNReal Cslib.Probability.PMF

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.StructureAware

/-! ### 1. Spatial query enumeration and zero-wraparound modular `L_∞` ball check -/

section ModularBall

variable {d nY : ℕ}

/-- Canonical enumeration of the receiver's spatial cell query set `queryCells δ Y`, of size
`n_Q = (queryCells δ Y).card ≤ n_Y * 2 ^ d`. -/
noncomputable def spatialQueryKeys (δ : ℕ) (Y : Fin nY → Fin d → ℤ) :
    Fin (queryCells δ Y).card → Fin d → ℤ :=
  finsetKeys (queryCells δ Y)

/-- Coordinate-wise modular embedding `Fin d → ℤ` into `Fin d → ZMod M`. -/
@[expose] def embedMod (M : ℕ) (x : Fin d → ℤ) : Fin d → ZMod M :=
  fun r ↦ (x r : ZMod M)

/-- Modular `L_∞` ball membership predicate around `y` of radius `δ` in `(ZMod M)^d`. -/
@[expose] def inBallMod (M δ : ℕ) (y : Fin d → ℤ) (z : Fin d → ZMod M) : Prop :=
  ∀ r : Fin d, ∃ t ∈ Finset.Icc (-(δ : ℤ)) (δ : ℤ), z r = ((y r + t : ℤ) : ZMod M)

instance instDecidableInBallMod (M δ : ℕ) (y : Fin d → ℤ) (z : Fin d → ZMod M) :
    Decidable (inBallMod M δ y z) := by
  unfold inBallMod
  infer_instance

/-- Completeness of `inBallMod`: every point `x` with `distLinf x y ≤ δ` satisfies
`inBallMod M δ y (embedMod M x)` for every modulus `M`. -/
theorem inBallMod_of_distLinf_le {M δ : ℕ} {x y : Fin d → ℤ} (h : distLinf x y ≤ δ) :
    inBallMod M δ y (embedMod M x) := by
  intro r
  have hr : (x r - y r).natAbs ≤ δ := distLinf_le_iff.mp h r
  refine ⟨x r - y r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  simp [embedMod]

/-- **Zero-wraparound soundness on `cellCoverLinf`**: whenever `4 * δ < M` and
`gridCell (2 * δ + 1) x ∈ cellCoverLinf δ y`, modular ball membership
`inBallMod M δ y (embedMod M x)` implies exact lattice ball membership `distLinf x y ≤ δ`. -/
theorem distLinf_le_of_inBallMod_of_mem_cellCoverLinf {M δ : ℕ} (hM : 4 * δ < M)
    {x y : Fin d → ℤ} (hcell : gridCell (2 * δ + 1) x ∈ cellCoverLinf δ y)
    (hball : inBallMod M δ y (embedMod M x)) :
    distLinf x y ≤ δ := by
  have h3 : distLinf x y ≤ 3 * δ := distLinf_le_three_mul_of_mem_cellCoverLinf hcell
  rw [distLinf_le_iff]
  intro r
  have h3r : (x r - y r).natAbs ≤ 3 * δ := distLinf_le_iff.mp h3 r
  obtain ⟨t, ht, heq⟩ := hball r
  rw [Finset.mem_Icc] at ht
  have hdvd : (M : ℤ) ∣ ((y r + t) - x r) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (x r) (y r + t) M).mp heq
  have hdvdNat : M ∣ ((y r + t) - x r).natAbs := Int.ofNat_dvd_left.mp hdvd
  have hlt : ((y r + t) - x r).natAbs < M := by omega
  have hzero : ((y r + t) - x r).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvdNat hlt
  omega

end ModularBall

/-! ### 2. Complete view structures and Two-Stage GRS '22 Spatial-Hashing Fuzzy PSI -/

section TwoStageProtocol

variable {F : Type*} [Field F]

/-- Complete view of the Sender in `twoStageSpatialFPSI`: its VOLE correlation share
`(delta, tagVec)` and the Receiver's single Stage-1 masked OKVS message `msgA = P - u`. -/
@[ext]
structure TwoStageSenderView (F : Type*) (m : ℕ) where
  /-- Sender's VOLE global scalar key `Δ`. -/
  delta : F
  /-- Sender's VOLE tag vector `w = u · Δ + v`. -/
  tagVec : Fin m → F
  /-- Receiver's Stage-1 masked OKVS message `A = P - u`. -/
  msgA : Fin m → F
  deriving DecidableEq, Fintype

instance instNonemptyTwoStageSenderView {G : Type*} [Nonempty G] {m : ℕ} :
    Nonempty (TwoStageSenderView G m) :=
  ⟨⟨Classical.arbitrary G, fun _ ↦ Classical.arbitrary G, fun _ ↦ Classical.arbitrary G⟩⟩

/-- Equivalence between `TwoStageSenderView F m` and `((F × (Fin m → F)) × (Fin m → F))`. -/
@[expose] def twoStageSenderViewEquiv (F : Type*) (m : ℕ) :
    TwoStageSenderView F m ≃ (F × (Fin m → F)) × (Fin m → F) where
  toFun s := ((s.delta, s.tagVec), s.msgA)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Complete view of the Receiver in `twoStageSpatialFPSI`: EVERY local variable and transmitted
message — OKVS store `P`, VOLE vectors `(u, v)`, outgoing message `A = P - u`, outer random-oracle
replies `oracleOnY` on its `nQ` cell queries, incoming Stage-1 masked share table `stage1Msg`, and
Stage-2 `(F_ball, F_OR)` output bits `stage2Out`. -/
@[ext]
structure TwoStageReceiverView (F : Type*) (d m nQ nX nY M : ℕ) where
  /-- Receiver's randomized slack OKVS store `P`. -/
  storeP : Fin m → F
  /-- Receiver's VOLE vector `u`. -/
  voleU : Fin m → F
  /-- Receiver's VOLE vector `v`. -/
  voleV : Fin m → F
  /-- Receiver's outgoing Stage-1 message `A = P - u`. -/
  msgA : Fin m → F
  /-- Receiver's outer random-oracle responses `H₂ (receiverOPRF c (keysY q))`. -/
  oracleOnY : Fin nQ → (Fin d → ZMod M) × F
  /-- Sender's Stage-1 masked share table (one entry per sender center). -/
  stage1Msg : Fin nX → (Fin d → ZMod M) × F
  /-- Receiver's Stage-2 `(F_ball, F_OR)` output bits (one bit per receiver point `Y b`). -/
  stage2Out : Fin nY → Bool
  deriving DecidableEq

/-- Tuple equivalence for `TwoStageReceiverView`. -/
@[expose] def twoStageReceiverViewEquiv (F : Type*) (d m nQ nX nY M : ℕ) :
    TwoStageReceiverView F d m nQ nX nY M ≃
      (Fin m → F) × (Fin m → F) × (Fin m → F) × (Fin m → F) ×
        (Fin nQ → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F) × (Fin nY → Bool) where
  toFun r := (r.storeP, r.voleU, r.voleV, r.msgA, r.oracleOnY, r.stage1Msg, r.stage2Out)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeTwoStageReceiverView [Fintype F] {d m nQ nX nY M : ℕ} [NeZero M] :
    Fintype (TwoStageReceiverView F d m nQ nX nY M) :=
  Fintype.ofEquiv _ (twoStageReceiverViewEquiv F d m nQ nX nY M).symm

/-- Shared execution distribution of `twoStageSpatialFPSI`: samples ONE slack OKVS store `P`, ONE
length-`m` VOLE correlation `c`, ONE outer random oracle `H₂ : F → (Fin d → ZMod M) × F`, and
Sender's uniform Stage-1 additive shares `s_S : Fin nX → (Fin d → ZMod M) × F`. -/
@[expose] noncomputable def twoStageExecDist [Fintype F] [DecidableEq F] {d m nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M]
    (Y : Fin nY → Fin d → ℤ) (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F) (nX : ℕ) :
    PMF ((Fin m → F) × VOLECorrelation F m ×
      (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)) :=
  (singleVOLEExecDist O H (spatialQueryKeys δ Y) R).bind fun pc ↦
    (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).bind fun H₂ ↦
      (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map fun sS ↦
        (pc.1, pc.2, H₂, sS)

/-- Sender's Stage-1 message: masks `((embedMod M (X a), 0) - s_S a)` with `H₂ (senderOPRF ...)`. -/
@[expose] def twoStageStage1Msg {d m nX : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ)
    (X : Fin nX → Fin d → ℤ) (c : VOLECorrelation F m) (P : Fin m → F)
    (H₂ : F → (Fin d → ZMod M) × F) (sS : Fin nX → (Fin d → ZMod M) × F) :
    Fin nX → (Fin d → ZMod M) × F :=
  fun a ↦ ((embedMod M (X a), (0 : F)) - sS a) +
    H₂ (senderOPRF O H c P (gridCell (2 * δ + 1) (X a)))

/-- Receiver's local Stage-1 additive share for sender entry `a` and query cell `q`. -/
@[expose] noncomputable def twoStageReceiverShare {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (δ M : ℕ) (Y : Fin nY → Fin d → ℤ)
    (c : VOLECorrelation F m) (H₂ : F → (Fin d → ZMod M) × F)
    (stage1Msg : Fin nX → (Fin d → ZMod M) × F)
    (a : Fin nX) (q : Fin (queryCells δ Y).card) : (Fin d → ZMod M) × F :=
  stage1Msg a - H₂ (receiverOPRF O c (spatialQueryKeys δ Y q))

/-- Stage-2 ideal `F_ball` predicate on additive shares `(sS_a, sR_aq)`: checks both the encrypted
match-validity flag `(sS_a + sR_aq).2 = 0` and modular `L_∞` ball membership around `y`. -/
@[expose] def twoStageBallHit {d : ℕ} (M δ : ℕ) (y : Fin d → ℤ)
    (sS_a sR_aq : (Fin d → ZMod M) × F) : Prop :=
  (sS_a + sR_aq).2 = 0 ∧ inBallMod M δ y (sS_a + sR_aq).1

instance instDecidableTwoStageBallHit [DecidableEq F] {d : ℕ} (M δ : ℕ) (y : Fin d → ℤ)
    (sS_a sR_aq : (Fin d → ZMod M) × F) : Decidable (twoStageBallHit M δ y sS_a sR_aq) := by
  unfold twoStageBallHit
  infer_instance

/-- Key cancellation identity: `s_S a + s_R a q` depends ONLY on `(embedMod M (X a), 0)` and the
RO difference `H₂ (senderOPRF ...) - H₂ (receiverOPRF ...)`, independent of `sS`. -/
theorem twoStage_share_add_eq {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    (c : VOLECorrelation F m) (P : Fin m → F) (H₂ : F → (Fin d → ZMod M) × F)
    (sS : Fin nX → (Fin d → ZMod M) × F) (a : Fin nX) (q : Fin (queryCells δ Y).card) :
    sS a + twoStageReceiverShare O δ M Y c H₂ (twoStageStage1Msg O H δ M X c P H₂ sS) a q =
      (embedMod M (X a), (0 : F)) +
        (H₂ (senderOPRF O H c P (gridCell (2 * δ + 1) (X a))) -
          H₂ (receiverOPRF O c (spatialQueryKeys δ Y q))) := by
  simp only [twoStageReceiverShare, twoStageStage1Msg]
  abel

/-- Receiver's Stage-2 `(F_ball, F_OR)` output set in `twoStageSpatialFPSI`. -/
@[expose] noncomputable def twoStageSpatialFPSIOutput [DecidableEq F] {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    (c : VOLECorrelation F m) (P : Fin m → F) (H₂ : F → (Fin d → ZMod M) × F)
    (sS : Fin nX → (Fin d → ZMod M) × F) : Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y ↦
    ∃ a : Fin nX, ∃ q : Fin (queryCells δ Y).card,
      spatialQueryKeys δ Y q ∈ cellCoverLinf δ y ∧
        twoStageBallHit M δ y (sS a)
          (twoStageReceiverShare O δ M Y c H₂ (twoStageStage1Msg O H δ M X c P H₂ sS) a q)

/-- Receiver's Stage-2 `(F_ball, F_OR)` output bits (one Boolean per query point `Y b`). -/
@[expose] noncomputable def twoStageSpatialFPSIOutBits [DecidableEq F] {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    (c : VOLECorrelation F m) (P : Fin m → F) (H₂ : F → (Fin d → ZMod M) × F)
    (sS : Fin nX → (Fin d → ZMod M) × F) : Fin nY → Bool :=
  fun b ↦ decide (Y b ∈ twoStageSpatialFPSIOutput O H δ M X Y c P H₂ sS)

/-- Sender's complete view distribution in `twoStageSpatialFPSI`. -/
@[expose] noncomputable def twoStageSpatialFPSISenderView [Fintype F] [DecidableEq F]
    {d m nY : ℕ} (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M]
    (Y : Fin nY → Fin d → ℤ) (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F) (nX : ℕ) :
    PMF (TwoStageSenderView F m) :=
  (twoStageExecDist O H δ M Y R nX).map fun e ↦
    ⟨e.2.1.delta, e.2.1.w, voleReceiverMessage e.2.1 e.1⟩

/-- Receiver's complete view distribution in `twoStageSpatialFPSI` (containing ALL local and
transmitted objects: `storeP`, `voleU`, `voleV`, `msgA`, `oracleOnY`, `stage1Msg`, `stage2Out`). -/
@[expose] noncomputable def twoStageSpatialFPSIReceiverView [Fintype F] [DecidableEq F]
    {d m nX nY : ℕ} (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M]
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F) :
    PMF (TwoStageReceiverView F d m (queryCells δ Y).card nX nY M) :=
  (twoStageExecDist O H δ M Y R nX).map fun e ↦
    ⟨e.1, e.2.1.u, e.2.1.v, voleReceiverMessage e.2.1 e.1,
      fun q ↦ e.2.2.1 (receiverOPRF O e.2.1 (spatialQueryKeys δ Y q)),
      twoStageStage1Msg O H δ M X e.2.1 e.1 e.2.2.1 e.2.2.2,
      twoStageSpatialFPSIOutBits O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2⟩

/-- **Ideal simulator for the Receiver's complete view**: takes ONLY `(Y, idealInter)` (together
with public parameters `O, H, δ, M, R, nX`) — ZERO `X`, ZERO `P_S`, ZERO `matchOption`, ZERO
`cellInter`, ZERO `gridCell`! -/
@[expose] noncomputable def twoStageSim [Fintype F] [DecidableEq F] {d m nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M]
    (Y : Fin nY → Fin d → ℤ) (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F)
    (nX : ℕ) (idealInter : Finset (Fin d → ℤ)) :
    PMF (TwoStageReceiverView F d m (queryCells δ Y).card nX nY M) :=
  (encodeDist (O.rowMatrix (spatialQueryKeys δ Y)) R (H ∘ spatialQueryKeys δ Y)).bind fun P ↦
    (PMF.uniformOfFintype (Fin m → F)).bind fun u ↦
      (PMF.uniformOfFintype (Fin m → F)).bind fun v ↦
        (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).bind fun H₂ ↦
          (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map fun msg ↦
            ⟨P, u, v, P - u, fun q ↦ H₂ (O.decode v (spatialQueryKeys δ Y q)), msg,
              fun b ↦ decide (Y b ∈ idealInter)⟩

/-! ### 3. Security and correctness theorems for `twoStageSpatialFPSI` -/

private theorem twoStageExecDist_support_spec [Fintype F] [DecidableEq F] {d m nX nY : ℕ}
    {O : LinearOKVS (Fin d → ℤ) F m} {H : (Fin d → ℤ) → F} {δ M : ℕ} [NeZero M]
    {Y : Fin nY → Fin d → ℤ} {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {e : (Fin m → F) × VOLECorrelation F m ×
      (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)}
    (he : e ∈ (twoStageExecDist O H δ M Y R nX).support) :
    (∀ q, O.decode e.1 (spatialQueryKeys δ Y q) = H (spatialQueryKeys δ Y q)) ∧ e.2.1.Valid := by
  simp only [twoStageExecDist, singleVOLEExecDist, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at he
  obtain ⟨⟨P, c⟩, ⟨P', hP', c', hc', hpc⟩, H₂, -, sS, -, heq⟩ := he
  rcases hpc with ⟨rfl, rfl⟩
  cases heq
  exact ⟨encodeDist_correct O (spatialQueryKeys δ Y) hR (H ∘ spatialQueryKeys δ Y) P hP',
    valid_of_mem_support_voleIdealDist hc'⟩

/-- **Zero false negatives (`twoStageSpatialFPSI_correct_subset`)**: for EVERY execution in the
support of `twoStageExecDist`, the output contains `fuzzyInter δ X Y`. -/
theorem twoStageSpatialFPSI_correct_subset [Fintype F] [DecidableEq F] {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M]
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {e : (Fin m → F) × VOLECorrelation F m ×
      (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)}
    (he : e ∈ (twoStageExecDist O H δ M Y R nX).support) :
    fuzzyInter δ X Y ⊆ twoStageSpatialFPSIOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2 := by
  obtain ⟨hP, hvalid⟩ := twoStageExecDist_support_spec hR he
  intro y hy
  obtain ⟨hyY, a, ha⟩ := Finset.mem_filter.mp hy
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyY
  have hcell : gridCell (2 * δ + 1) (X a) ∈ cellCoverLinf δ (Y b) :=
    mem_cellCoverLinf_of_distLinf_le ha
  obtain ⟨q, hq⟩ := (mem_finsetKeys_iff (queryCells δ Y) _).mpr
    (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hcell⟩)
  have hq' : spatialQueryKeys δ Y q = gridCell (2 * δ + 1) (X a) := hq
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, a, q,
    hq'.symm ▸ hcell, ?_⟩
  rw [twoStageBallHit, twoStage_share_add_eq]
  have hoprf : senderOPRF O H e.2.1 e.1 (gridCell (2 * δ + 1) (X a)) =
      receiverOPRF O e.2.1 (spatialQueryKeys δ Y q) := by
    rw [← hq']
    exact voleOPRF_eq_on_mem O H hvalid hP q
  rw [hoprf, sub_self, add_zero]
  exact ⟨rfl, inBallMod_of_distLinf_le ha⟩

private theorem row_ne_of_rightInv_of_rowOutsideSpan {K : Type*} {m nQ : ℕ}
    {O : LinearOKVS K F m} {keys : Fin nQ → K} {R : Matrix (Fin m) (Fin nQ) F}
    (hR : O.rowMatrix keys * R = 1) {x : K}
    (hspan : x ∉ Set.range keys → RowOutsideSpan O keys x) {q : Fin nQ} (hne : x ≠ keys q) :
    O.row x ≠ O.row (keys q) := by
  by_cases hmem : x ∈ Set.range keys
  · obtain ⟨q', hq'⟩ := hmem
    intro hrow
    have hqq : q' ≠ q := fun heq ↦ hne (hq'.symm.trans (congrArg keys heq))
    have h1 := congrFun (congrFun hR q') q'
    have h0 := congrFun (congrFun hR q) q'
    simp only [Matrix.mul_apply, LinearOKVS.rowMatrix_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne hqq.symm] at h1 h0
    have hrow' : O.row (keys q') = O.row (keys q) := hq'.symm ▸ hrow
    rw [hrow'] at h1
    exact zero_ne_one (h0.symm.trans h1)
  · intro hrow
    exact hspan hmem (hrow ▸ Submodule.subset_span ⟨q, rfl⟩)

private theorem uniform_ro_auth_collision_prob [Fintype F] [DecidableEq F] {d M : ℕ} [NeZero M]
    {u v : F} (huv : u ≠ v) :
    (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).toOuterMeasure
        {H₂ | (H₂ u - H₂ v).2 = 0} = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let evalDiff : (F → (Fin d → ZMod M) × F) → F := fun H₂ ↦ (H₂ u).2 - (H₂ v).2
  have hmap : (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).map evalDiff =
      PMF.uniformOfFintype F := by
    have hshift : ∀ t : F,
        ((PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).map evalDiff).map (· + t) =
          (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).map evalDiff := fun t ↦ by
      let δf : F → (Fin d → ZMod M) × F := fun z ↦ if z = u then (0, t) else (0, 0)
      rw [PMF.map_comp]
      conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.addRight δf), PMF.map_comp]
      congr 1
      funext H₂
      simp only [Function.comp_apply, Equiv.coe_addRight, evalDiff, Pi.add_apply, δf, ↓reduceIte,
        huv.symm, Prod.snd_add, add_zero]
      ring
    have hconst : ∀ x : F,
        ((PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).map evalDiff) x =
          ((PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).map evalDiff) 0 := fun x ↦ by
      have h := congrArg (fun q : PMF F ↦ q x) (hshift x)
      rw [← h, show (· + x) = (Equiv.addRight x : F → F) from rfl, PMF.map_equiv_apply]
      simp
    have hsum : ∑ x : F,
        ((PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).map evalDiff) x = 1 := by
      let D : PMF F := (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).map evalDiff
      change ∑ x : F, D x = 1
      rw [← D.tsum_coe, tsum_fintype]
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    ext x
    rw [hconst, PMF.uniformOfFintype_apply]
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  have hset : {H₂ : F → (Fin d → ZMod M) × F | (H₂ u - H₂ v).2 = 0} = evalDiff ⁻¹' {0} := by
    ext H₂
    simp [evalDiff]
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]

private theorem twoStage_pair_inner_le [Fintype F] [DecidableEq F] {d m nX : ℕ}
    (M : ℕ) [NeZero M] (u₁ u₂ : F) (pc : (Fin m → F) × VOLECorrelation F m)
    (B : Set ((Fin m → F) × VOLECorrelation F m ×
      (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)))
    (hB : ∀ H₂ sS, (pc.1, pc.2, H₂, sS) ∈ B ↔ (H₂ u₁ - H₂ u₂).2 = 0) :
    ((PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).bind fun H₂ ↦
      (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map fun sS ↦
        (pc.1, pc.2, H₂, sS)).toOuterMeasure B ≤
      (if u₁ = u₂ then 1 else 0) + (Fintype.card F : ℝ≥0∞)⁻¹ := by
  by_cases hcoll : u₁ = u₂
  · simp only [hcoll, ↓reduceIte]
    exact (PMF.toOuterMeasure_le_one _ _).trans le_self_add
  · simp only [hcoll, ↓reduceIte, zero_add]
    rw [PMF.toOuterMeasure_bind_apply]
    have hH₂ : ∀ H₂ : F → (Fin d → ZMod M) × F,
        ((PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map fun sS ↦
          (pc.1, pc.2, H₂, sS)).toOuterMeasure B =
        if (H₂ u₁ - H₂ u₂).2 = 0 then 1 else 0 := fun H₂ ↦ by
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hh : (H₂ u₁ - H₂ u₂).2 = 0
      · have huniv : (fun sS ↦ (pc.1, pc.2, H₂, sS)) ⁻¹' B = Set.univ := by
          ext sS; exact ⟨fun _ ↦ trivial, fun _ ↦ (hB H₂ sS).mpr hh⟩
        rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
        simp only [hh, ↓reduceIte]
      · have hemp : (fun sS ↦ (pc.1, pc.2, H₂, sS)) ⁻¹' B = ∅ := by
          ext sS; exact ⟨fun h ↦ hh ((hB H₂ sS).mp h), False.elim⟩
        rw [hemp]
        simp only [hh, ↓reduceIte]
        simp
    simp only [hH₂]
    have hind : (∑' H₂ : F → (Fin d → ZMod M) × F,
        PMF.uniformOfFintype (F → (Fin d → ZMod M) × F) H₂ *
          if (H₂ u₁ - H₂ u₂).2 = 0 then (1 : ℝ≥0∞) else 0) =
        (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).toOuterMeasure
          {H₂ | (H₂ u₁ - H₂ u₂).2 = 0} := by
      rw [PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_congr fun H₂ ↦ ?_
      by_cases hh : (H₂ u₁ - H₂ u₂).2 = 0 <;>
        simp only [hh, ↓reduceIte, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
          mul_one, mul_zero]
    rw [hind]
    exact (uniform_ro_auth_collision_prob (d := d) (M := M) hcoll).le

private theorem twoStage_pair_bad_le [Fintype F] [DecidableEq F] {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M]
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F)
    (a : Fin nX) (q : Fin (queryCells δ Y).card)
    (hrow : O.row (gridCell (2 * δ + 1) (X a)) ≠ O.row (spatialQueryKeys δ Y q)) :
    (twoStageExecDist O H δ M Y R nX).toOuterMeasure
        {e | (e.2.2.1 (senderOPRF O H e.2.1 e.1 (gridCell (2 * δ + 1) (X a))) -
              e.2.2.1 (receiverOPRF O e.2.1 (spatialQueryKeys δ Y q))).2 = 0} ≤
      2 * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let g := gridCell (2 * δ + 1) (X a)
  let k := spatialQueryKeys δ Y q
  let B : Set ((Fin m → F) × VOLECorrelation F m ×
      (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)) :=
    {e | (e.2.2.1 (senderOPRF O H e.2.1 e.1 g) - e.2.2.1 (receiverOPRF O e.2.1 k)).2 = 0}
  rw [twoStageExecDist, PMF.toOuterMeasure_bind_apply]
  have hpc : ∀ pc : (Fin m → F) × VOLECorrelation F m,
      ((PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).bind fun H₂ ↦
        (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map fun sS ↦
          (pc.1, pc.2, H₂, sS)).toOuterMeasure B ≤
      (if senderOPRF O H pc.2 pc.1 g = receiverOPRF O pc.2 k then 1 else 0) +
        (Fintype.card F : ℝ≥0∞)⁻¹ := fun pc ↦
    twoStage_pair_inner_le M _ _ pc B (fun _ _ ↦ Iff.rfl)
  calc ∑' pc, singleVOLEExecDist O H (spatialQueryKeys δ Y) R pc * _
      ≤ ∑' pc, singleVOLEExecDist O H (spatialQueryKeys δ Y) R pc *
          ((if senderOPRF O H pc.2 pc.1 g = receiverOPRF O pc.2 k then 1 else 0) +
            (Fintype.card F : ℝ≥0∞)⁻¹) :=
        tsum_le_tsum fun pc ↦ mul_le_mul_right (hpc pc) _
    _ = (singleVOLEExecDist O H (spatialQueryKeys δ Y) R).toOuterMeasure
          {pc | senderOPRF O H pc.2 pc.1 g = receiverOPRF O pc.2 k} +
          (Fintype.card F : ℝ≥0∞)⁻¹ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        congr 1
        rw [PMF.toOuterMeasure_eq_tsum_mul_indicator]
        refine tsum_congr fun pc ↦ ?_
        by_cases h : senderOPRF O H pc.2 pc.1 g = receiverOPRF O pc.2 k <;>
          simp only [h, ↓reduceIte, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
            mul_one, mul_zero]
    _ = (Fintype.card F : ℝ≥0∞)⁻¹ + (Fintype.card F : ℝ≥0∞)⁻¹ := by
        congr 1
        rw [singleVOLEExecDist, PMF.toOuterMeasure_bind_apply]
        have hP : ∀ P : Fin m → F,
            ((voleIdealDist F m).map fun c ↦ (P, c)).toOuterMeasure
              {pc | senderOPRF O H pc.2 pc.1 g = receiverOPRF O pc.2 k} =
            (Fintype.card F : ℝ≥0∞)⁻¹ := fun P ↦ by
          rw [PMF.toOuterMeasure_map_apply]
          exact voleIdealDist_collision_prob O H P hrow
        simp only [hP, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ = 2 * (Fintype.card F : ℝ≥0∞)⁻¹ := by rw [two_mul]

private theorem twoStage_mismatch_mem_badPair [Fintype F] [DecidableEq F] {d m nX nY : ℕ}
    {O : LinearOKVS (Fin d → ℤ) F m} {H : (Fin d → ℤ) → F} {δ M : ℕ} [NeZero M]
    (hM : 4 * δ < M) {X : Fin nX → Fin d → ℤ} {Y : Fin nY → Fin d → ℤ}
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {e : (Fin m → F) × VOLECorrelation F m ×
      (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)}
    (he : e ∈ (twoStageExecDist O H δ M Y R nX).support)
    (hne : twoStageSpatialFPSIOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2 ≠ fuzzyInter δ X Y) :
    ∃ a : Fin nX, ∃ q : Fin (queryCells δ Y).card,
      gridCell (2 * δ + 1) (X a) ≠ spatialQueryKeys δ Y q ∧
      (e.2.2.1 (senderOPRF O H e.2.1 e.1 (gridCell (2 * δ + 1) (X a))) -
        e.2.2.1 (receiverOPRF O e.2.1 (spatialQueryKeys δ Y q))).2 = 0 := by
  have hinc := twoStageSpatialFPSI_correct_subset O H δ M X Y hR he
  obtain ⟨y, hy_out, hy_not⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hinc (Ne.symm hne))
  obtain ⟨hyY, a, q, hqy, hhit⟩ := Finset.mem_filter.mp hy_out
  rw [twoStageBallHit, twoStage_share_add_eq] at hhit
  have hneqCell : gridCell (2 * δ + 1) (X a) ≠ spatialQueryKeys δ Y q := by
    intro heqCell
    obtain ⟨hP, hvalid⟩ := twoStageExecDist_support_spec hR he
    have hoprf : senderOPRF O H e.2.1 e.1 (gridCell (2 * δ + 1) (X a)) =
        receiverOPRF O e.2.1 (spatialQueryKeys δ Y q) := by
      rw [heqCell]
      exact voleOPRF_eq_on_mem O H hvalid hP q
    rw [hoprf, sub_self, add_zero] at hhit
    have hdist := distLinf_le_of_inBallMod_of_mem_cellCoverLinf hM (heqCell ▸ hqy) hhit.2
    exact hy_not (Finset.mem_filter.mpr ⟨hyY, a, hdist⟩)
  exact ⟨a, q, hneqCell, by simpa only [Prod.snd_add, zero_add] using hhit.1⟩

/-- **False-positive bound (`twoStageSpatialFPSI_falsePositive_le`, NO `hsep` hypothesis!)**:
over ONE length-`m` VOLE, ONE slack OKVS store `P` (`RowOutsideSpan` on unmatched cells), and
`4 * δ < M` (eliminating ALL `cellInter \ fuzzyInter` wraparound), the probability that the output
differs from the exact fuzzy intersection `fuzzyInter δ X Y` is at most
`(2 * n_X * n_Y * 2 ^ d : ℝ) / |F|`. -/
theorem twoStageSpatialFPSI_falsePositive_le [Fintype F] [DecidableEq F] {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M]
    (hM : 4 * δ < M) (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    (hspan : ∀ a : Fin nX,
      gridCell (2 * δ + 1) (X a) ∉ Set.range (spatialQueryKeys δ Y) →
        RowOutsideSpan O (spatialQueryKeys δ Y) (gridCell (2 * δ + 1) (X a))) :
    ((twoStageExecDist O H δ M Y R nX).toOuterMeasure
        {e | twoStageSpatialFPSIOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2 ≠
          fuzzyInter δ X Y}).toReal ≤
      (2 * nX * nY * 2 ^ d : ℝ) / Fintype.card F := by
  let μ := twoStageExecDist O H δ M Y R nX
  let BadPair (a : Fin nX) (q : Fin (queryCells δ Y).card) :=
    {e : (Fin m → F) × VOLECorrelation F m ×
        (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F) |
      gridCell (2 * δ + 1) (X a) ≠ spatialQueryKeys δ Y q ∧
      (e.2.2.1 (senderOPRF O H e.2.1 e.1 (gridCell (2 * δ + 1) (X a))) -
        e.2.2.1 (receiverOPRF O e.2.1 (spatialQueryKeys δ Y q))).2 = 0}
  have hmono : μ.toOuterMeasure
        {e | twoStageSpatialFPSIOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2 ≠ fuzzyInter δ X Y} ≤
      μ.toOuterMeasure (⋃ a : Fin nX, ⋃ q : Fin (queryCells δ Y).card, BadPair a q) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun e ↦ ?_
    by_cases he : e ∈ μ.support
    · by_cases hs : twoStageSpatialFPSIOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2 ≠
          fuzzyInter δ X Y
      · obtain ⟨a, q, hneC, htag⟩ := twoStage_mismatch_mem_badPair hM hR he hs
        have hmem : e ∈ ⋃ a : Fin nX, ⋃ q : Fin (queryCells δ Y).card, BadPair a q :=
          Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨q, hneC, htag⟩⟩
        simp [hs, hmem]
      · simp [hs]
    · have h0 : μ e = 0 := (μ.apply_eq_zero_iff e).mpr he
      classical
      rw [Set.indicator_apply, Set.indicator_apply, h0]; simp
  have hpair : ∀ a q, μ.toOuterMeasure (BadPair a q) ≤ 2 * (Fintype.card F : ℝ≥0∞)⁻¹ := fun a q ↦ by
    by_cases hneq : gridCell (2 * δ + 1) (X a) = spatialQueryKeys δ Y q
    · have hemp : BadPair a q = ∅ := by ext e; simp [BadPair, hneq]
      simp [hemp]
    · have hrow := row_ne_of_rightInv_of_rowOutsideSpan hR (hspan a) hneq
      exact (μ.toOuterMeasure.mono fun e (he : e ∈ BadPair a q) ↦ he.2).trans
        (twoStage_pair_bad_le O H δ M X Y R a q hrow)
  have henn : μ.toOuterMeasure
        {e | twoStageSpatialFPSIOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2 ≠ fuzzyInter δ X Y} ≤
      ((2 * nX * (queryCells δ Y).card : ℕ) : ℝ≥0∞) / Fintype.card F :=
    hmono.trans <| (MeasureTheory.measure_iUnion_fintype_le _ _).trans <|
      (Finset.sum_le_sum fun a _ ↦ (MeasureTheory.measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun q _ ↦ hpair a q)).trans <| le_of_eq <| by
        simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv]; ring
  have hreal : (μ.toOuterMeasure
        {e | twoStageSpatialFPSIOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2 ≠
          fuzzyInter δ X Y}).toReal ≤
      ((2 * nX * (queryCells δ Y).card : ℕ) : ℝ) / Fintype.card F := by
    simpa [ENNReal.toReal_div] using
      ENNReal.toReal_mono (ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (by simp)).ne henn
  refine hreal.trans ?_
  have hcard : ((queryCells δ Y).card : ℝ) ≤ (nY : ℝ) * (2 : ℝ) ^ d := by
    exact_mod_cast card_queryCells_le δ Y
  have hnum : ((2 * nX * (queryCells δ Y).card : ℕ) : ℝ) ≤ (2 * nX * nY * 2 ^ d : ℝ) := by
    push_cast
    calc 2 * (nX : ℝ) * ((queryCells δ Y).card : ℝ)
        ≤ 2 * (nX : ℝ) * ((nY : ℝ) * (2 : ℝ) ^ d) := by gcongr
      _ = 2 * (nX : ℝ) * (nY : ℝ) * (2 : ℝ) ^ d := by ring
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)

/-- **Exact zero-error receiver privacy (`twoStageSpatialFPSI_receiver_private`)**: the Sender's
complete view `TwoStageSenderView` (`delta, tagVec, msgA`) is EXACTLY uniform, completely
independent of `Y`. -/
theorem twoStageSpatialFPSI_receiver_private [Fintype F] [DecidableEq F] {d m nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M]
    (Y : Fin nY → Fin d → ℤ) (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F) (nX : ℕ) :
    twoStageSpatialFPSISenderView O H δ M Y R nX =
      PMF.uniformOfFintype (TwoStageSenderView F m) := by
  have hproj : twoStageSpatialFPSISenderView O H δ M Y R nX =
      ((encodeDist (O.rowMatrix (spatialQueryKeys δ Y)) R (H ∘ spatialQueryKeys δ Y)).bind fun P ↦
        (voleIdealDist F m).map fun c ↦ (c.receiverView, voleReceiverMessage c P)).map
        (twoStageSenderViewEquiv F m).symm := by
    simp only [twoStageSpatialFPSISenderView, twoStageExecDist, singleVOLEExecDist,
      twoStageSenderViewEquiv, pmf_norm, PMF.map, Function.comp_def, PMF.bind_const,
      VOLECorrelation.receiverView]
    rfl
  rw [hproj, voleOPRF_receiver_private O H (spatialQueryKeys δ Y) R,
    PMF.uniformOfFintype_map_equiv]

private theorem twoStage_dist_map_pair_le {α β γ : Type*} [Finite α] [Finite β] [Fintype γ]
    (base : PMF α) (mk : α → β → γ) (f g : α → β) :
    dist (base.map fun t ↦ mk t (f t)) (base.map fun t ↦ mk t (g t)) ≤
      (base.toOuterMeasure {t | f t ≠ g t}).toReal := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  classical
  have h1 : (base.map fun t ↦ mk t (f t)) =
      (base.map fun t ↦ (t, f t)).map fun p ↦ mk p.1 p.2 := by
    simp [PMF.map_comp, Function.comp_def]
  have h2 : (base.map fun t ↦ mk t (g t)) =
      (base.map fun t ↦ (t, g t)).map fun p ↦ mk p.1 p.2 := by
    simp [PMF.map_comp, Function.comp_def]
  rw [h1, h2]
  refine (PMF.dist_map_le _ _ _).trans ?_
  have hf : (base.map fun t ↦ (t, f t)) = base.bind fun t ↦ (PMF.pure (f t)).map (t, ·) := by
    simp [PMF.map, Function.comp_def]
  have hg : (base.map fun t ↦ (t, g t)) = base.bind fun t ↦ (PMF.pure (g t)).map (t, ·) := by
    simp [PMF.map, Function.comp_def]
  rw [hf, hg, PMF.dist_bind_pair, PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  by_cases hEq : f t = g t
  · simp [hEq]
  · have hmem : t ∈ {t | f t ≠ g t} := hEq
    rw [ite_eq_left hmem]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (PMF.dist_le_one _ _)

private theorem twoStage_outBits_indep_sS [DecidableEq F] {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    (c : VOLECorrelation F m) (P : Fin m → F) (H₂ : F → (Fin d → ZMod M) × F)
    (sS : Fin nX → (Fin d → ZMod M) × F) :
    twoStageSpatialFPSIOutBits O H δ M X Y c P H₂ sS =
      twoStageSpatialFPSIOutBits O H δ M X Y c P H₂ 0 := by
  funext b
  simp only [twoStageSpatialFPSIOutBits, twoStageSpatialFPSIOutput,
    Finset.mem_filter, twoStageBallHit, twoStage_share_add_eq]

/-- **Semi-honest sender simulation (`twoStageSpatialFPSI_sender_sim_le`, ZERO `3δ` leakage, NO
`hsep`!)**: the Receiver's COMPLETE view (`storeP`, `voleU`, `voleV`, `msgA`, `oracleOnY`,
`stage1Msg`, `stage2Out`) is within `(2 * n_X * n_Y * 2 ^ d : ℝ) / |F|` of `twoStageSim`, which
receives **ONLY `(Y, fuzzyInter δ X Y)`** (zero `X`, zero `P_S`, zero `matchOption`, zero
`cellInter`, zero `gridCell`). -/
theorem twoStageSpatialFPSI_sender_sim_le [Fintype F] [DecidableEq F] {d m nX nY : ℕ}
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M]
    (hM : 4 * δ < M) (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    (hspan : ∀ a : Fin nX,
      gridCell (2 * δ + 1) (X a) ∉ Set.range (spatialQueryKeys δ Y) →
        RowOutsideSpan O (spatialQueryKeys δ Y) (gridCell (2 * δ + 1) (X a))) :
    dist (twoStageSpatialFPSIReceiverView O H δ M X Y R)
        (twoStageSim O H δ M Y R nX (fuzzyInter δ X Y)) ≤
      (2 * nX * nY * 2 ^ d : ℝ) / Fintype.card F := by
  let base := (singleVOLEExecDist O H (spatialQueryKeys δ Y) R).bind fun pc ↦
    (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).bind fun H₂ ↦
      (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map fun msg ↦
        (pc, H₂, msg)
  let mkView (t : ((Fin m → F) × VOLECorrelation F m) ×
      (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)) (out : Fin nY → Bool) :
      TwoStageReceiverView F d m (queryCells δ Y).card nX nY M :=
    ⟨t.1.1, t.1.2.u, t.1.2.v, voleReceiverMessage t.1.2 t.1.1,
      fun q ↦ t.2.1 (receiverOPRF O t.1.2 (spatialQueryKeys δ Y q)), t.2.2, out⟩
  let realOut (t : ((Fin m → F) × VOLECorrelation F m) ×
      (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)) : Fin nY → Bool :=
    twoStageSpatialFPSIOutBits O H δ M X Y t.1.2 t.1.1 t.2.1 0
  let idealOut : Fin nY → Bool := fun b ↦ decide (Y b ∈ fuzzyInter δ X Y)
  have hreal : twoStageSpatialFPSIReceiverView O H δ M X Y R =
      base.map fun t ↦ mkView t (realOut t) := by
    simp only [twoStageSpatialFPSIReceiverView, twoStageExecDist, base, pmf_norm]
    refine congrArg _ (funext fun pc ↦ congrArg _ (funext fun H₂ ↦ ?_))
    let shift : Fin nX → (Fin d → ZMod M) × F :=
      fun a ↦ (embedMod M (X a), (0 : F)) +
        H₂ (senderOPRF O H pc.2 pc.1 (gridCell (2 * δ + 1) (X a)))
    let e := Equiv.subLeft shift
    conv_rhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    simp only [PMF.map]
    refine congrArg _ (funext fun sS ↦ congrArg PMF.pure ?_)
    have hmsg : twoStageStage1Msg O H δ M X pc.2 pc.1 H₂ sS = e sS := by
      funext a
      simp only [twoStageStage1Msg, e, shift, Equiv.subLeft_apply, Pi.sub_apply]; abel
    simp only [Function.comp_apply, mkView, realOut,
      twoStage_outBits_indep_sS O H δ M X Y pc.2 pc.1 H₂ sS, hmsg]
  have hsim : twoStageSim O H δ M Y R nX (fuzzyInter δ X Y) =
      base.map fun t ↦ mkView t idealOut := by
    simp only [twoStageSim, base, singleVOLEExecDist, voleIdealDist, pmf_norm,
      voleReceiverMessage, voleCommitWitness, receiverOPRF, mkView, idealOut, voleSample_u,
      voleSample_v, PMF.bind_const]
  have hprob : (base.toOuterMeasure {t | realOut t ≠ idealOut}).toReal ≤
      ((twoStageExecDist O H δ M Y R nX).toOuterMeasure
        {e | twoStageSpatialFPSIOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2 ≠
          fuzzyInter δ X Y}).toReal := by
    let proj : ((Fin m → F) × VOLECorrelation F m ×
        (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)) →
        ((Fin m → F) × VOLECorrelation F m) ×
          (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F) :=
      fun e ↦ ((e.1, e.2.1), e.2.2.1, e.2.2.2)
    have hbaseEq : base = (twoStageExecDist O H δ M Y R nX).map proj := by
      simp only [base, twoStageExecDist, proj, pmf_norm]
    rw [hbaseEq, PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_toReal_mono _ fun e he hEq ↦ he (funext fun b ↦ ?_)
    have h1 := congrFun (twoStage_outBits_indep_sS O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2) b
    simp only [realOut, idealOut, proj] at h1 ⊢
    rw [← h1, twoStageSpatialFPSIOutBits, hEq]
  rw [hreal, hsim]
  exact (twoStage_dist_map_pair_le base mkView realOut (fun _ ↦ idealOut)).trans
    (hprob.trans (twoStageSpatialFPSI_falsePositive_le O H δ M hM X Y hR hspan))

end TwoStageProtocol

/-! ### 4. Concrete non-vacuity witness #4 (`d = 2, δ = 1, M = 5, F = ZMod 67, m = 10`) -/

section WitnessTwoStage

private local instance fact_prime_sixty_seven : Fact (Nat.Prime 67) := ⟨by norm_num⟩

private def w2X : Fin 2 → Fin 2 → ℤ := ![ ![(0 : ℤ), 0], ![4, 4] ]

private def w2Y : Fin 2 → Fin 2 → ℤ := ![ ![(1 : ℤ), 1], ![2, 2] ]

private def w2CellEnc (z : Fin 2 → ℤ) : ZMod 67 :=
  (z 0 : ZMod 67) + 8 * (z 1 : ZMod 67)

private def w2OKVS : LinearOKVS (Fin 2 → ℤ) (ZMod 67) 10 :=
  pullbackOKVS (vandermondeOKVS (ZMod 67) 10) w2CellEnc

private theorem w2X_separated : IsSeparated 1 w2X := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem w2Y0_mem_fuzzyInter : w2Y 0 ∈ fuzzyInter 1 w2X w2Y :=
  Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩, 0, by decide⟩

private theorem w2Y1_not_mem_fuzzyInter : w2Y 1 ∉ fuzzyInter 1 w2X w2Y := by
  intro hmem
  obtain ⟨-, a, ha⟩ := Finset.mem_filter.mp hmem
  fin_cases a <;> simp [w2X, w2Y, distLinf] at ha

private theorem w2Y1_mem_cellInter : w2Y 1 ∈ cellInter 1 w2X w2Y := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩, 0, ?_⟩
  rw [cellCoverLinf, Fintype.mem_piFinset]
  intro i
  fin_cases i <;> decide

private theorem w2QueryCells_subset :
    queryCells 1 w2Y ⊆
      ({![(0 : ℤ), 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ℤ)) := by
  intro z hz
  obtain ⟨b, -, hb⟩ := Finset.mem_biUnion.mp hz
  rw [cellCoverLinf, Fintype.mem_piFinset] at hb
  have h0 := hb 0
  have h1 := hb 1
  fin_cases b
  · have hz0 : z 0 = 0 := by simpa [w2Y, coordCells] using h0
    have hz1 : z 1 = 0 := by simpa [w2Y, coordCells] using h1
    have hzeq : z = ![(0 : ℤ), 0] := by ext i; fin_cases i <;> simp [hz0, hz1]
    simp [hzeq]
  · simp only [w2Y, coordCells, Finset.mem_insert, Finset.mem_singleton] at h0 h1
    have h0' : z 0 = 0 ∨ z 0 = 1 := by simpa using h0
    have h1' : z 1 = 0 ∨ z 1 = 1 := by simpa using h1
    rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1'
    · have : z = ![(0 : ℤ), 0] := by ext i; fin_cases i <;> simp [h0', h1']
      simp [this]
    · have : z = ![(0 : ℤ), 1] := by ext i; fin_cases i <;> simp [h0', h1']
      simp [this]
    · have : z = ![(1 : ℤ), 0] := by ext i; fin_cases i <;> simp [h0', h1']
      simp [this]
    · have : z = ![(1 : ℤ), 1] := by ext i; fin_cases i <;> simp [h0', h1']
      simp [this]

private theorem w2CellEnc_inj_on_queryCells :
    Function.Injective (w2CellEnc ∘ spatialQueryKeys 1 w2Y) := by
  intro i j hij
  have hi : spatialQueryKeys 1 w2Y i ∈
      ({![(0 : ℤ), 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ℤ)) :=
    w2QueryCells_subset ((mem_finsetKeys_iff (queryCells 1 w2Y) _).mp ⟨i, rfl⟩)
  have hj : spatialQueryKeys 1 w2Y j ∈
      ({![(0 : ℤ), 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ℤ)) :=
    w2QueryCells_subset ((mem_finsetKeys_iff (queryCells 1 w2Y) _).mp ⟨j, rfl⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  apply finsetKeys_injective (queryCells 1 w2Y)
  change spatialQueryKeys 1 w2Y i = spatialQueryKeys 1 w2Y j
  simp only [Function.comp_apply] at hij
  rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
    rw [hi, hj] at hij ⊢ <;> exact absurd hij (by decide)

/-- **Concrete witness #4 (`witness_twoStageSpatialFPSI_d2_delta1_F67`)**: at `d = 2, δ = 1,
M = 5, F = ZMod 67`, `X = [(0, 0), (4, 4)]` (`IsSeparated 1 X`), `Y = [(1, 1), (2, 2)]`, and slack
Vandermonde OKVS `m = 10 > 8 ≥ n_Q`:
1. `(1, 1) ∈ fuzzyInter 1 X Y`, while `(2, 2) ∈ cellInter 1 X Y \ fuzzyInter 1 X Y` (demonstrating
   exact rejection of the `cellInter \ fuzzyInter` non-match!),
2. Instantiates ALL FOUR headline protocol theorems (`twoStageSpatialFPSI_correct_subset`,
   `twoStageSpatialFPSI_falsePositive_le`, `twoStageSpatialFPSI_receiver_private`, and
   `twoStageSpatialFPSI_sender_sim_le`) with concrete bound `32 / 67 < 1 / 2` and ZERO `hsep`! -/
theorem witness_twoStageSpatialFPSI_d2_delta1_F67 :
    letI : Fact (Nat.Prime 67) := ⟨by decide⟩
    let X : Fin 2 → Fin 2 → ℤ := ![ ![(0 : ℤ), 0], ![4, 4] ]
    let Y : Fin 2 → Fin 2 → ℤ := ![ ![(1 : ℤ), 1], ![2, 2] ]
    IsSeparated 1 X ∧
      Y 0 ∈ fuzzyInter 1 X Y ∧
      Y 1 ∈ cellInter 1 X Y ∧
      Y 1 ∉ fuzzyInter 1 X Y ∧
      (queryCells 1 Y).card ≤ 8 ∧
      ∃ (O : LinearOKVS (Fin 2 → ℤ) (ZMod 67) 10) (H : (Fin 2 → ℤ) → ZMod 67)
        (R : Matrix (Fin 10) (Fin (queryCells 1 Y).card) (ZMod 67)),
        O.rowMatrix (spatialQueryKeys 1 Y) * R = 1 ∧
        (∀ e ∈ (twoStageExecDist O H 1 5 Y R 2).support,
          fuzzyInter 1 X Y ⊆ twoStageSpatialFPSIOutput O H 1 5 X Y e.2.1 e.1 e.2.2.1 e.2.2.2) ∧
        ((twoStageExecDist O H 1 5 Y R 2).toOuterMeasure
          {e | twoStageSpatialFPSIOutput O H 1 5 X Y e.2.1 e.1 e.2.2.1 e.2.2.2 ≠
            fuzzyInter 1 X Y}).toReal ≤ 32 / 67 ∧
        twoStageSpatialFPSISenderView O H 1 5 Y R 2 =
          PMF.uniformOfFintype (TwoStageSenderView (ZMod 67) 10) ∧
        dist (twoStageSpatialFPSIReceiverView O H 1 5 X Y R)
          (twoStageSim O H 1 5 Y R 2 (fuzzyInter 1 X Y)) ≤ 32 / 67 ∧
        (32 : ℝ) / 67 < 1 / 2 := by
  have hcard : (queryCells 1 w2Y).card ≤ 8 := by
    simpa using card_queryCells_le 1 w2Y
  obtain ⟨R, hR⟩ := vandermondeOKVS_exists_rightInv_of_le (F := ZMod 67) (m := 10)
    w2CellEnc_inj_on_queryCells (by omega)
  have hR' : w2OKVS.rowMatrix (spatialQueryKeys 1 w2Y) * R = 1 := hR
  have hspan : ∀ a : Fin 2,
      gridCell 3 (w2X a) ∉ Set.range (spatialQueryKeys 1 w2Y) →
        RowOutsideSpan w2OKVS (spatialQueryKeys 1 w2Y) (gridCell 3 (w2X a)) := by
    intro a hnot
    exfalso
    apply hnot
    have hmem : gridCell 3 (w2X a) ∈ queryCells 1 w2Y := by
      refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ 1, ?_⟩
      rw [cellCoverLinf, Fintype.mem_piFinset]
      intro i
      fin_cases a <;> fin_cases i <;> decide
    exact (mem_finsetKeys_iff (queryCells 1 w2Y) _).mpr hmem
  let H : (Fin 2 → ℤ) → ZMod 67 := fun z ↦ (w2CellEnc z) ^ 2
  have hbound : (2 * (2 : ℕ) * (2 : ℕ) * 2 ^ 2 : ℝ) / Fintype.card (ZMod 67) = 32 / 67 := by
    rw [ZMod.card]
    norm_num
  have hfp := twoStageSpatialFPSI_falsePositive_le w2OKVS H 1 5 (by omega) w2X w2Y hR' hspan
  have hsim := twoStageSpatialFPSI_sender_sim_le w2OKVS H 1 5 (by omega) w2X w2Y hR' hspan
  rw [hbound] at hfp hsim
  exact ⟨w2X_separated, w2Y0_mem_fuzzyInter, w2Y1_mem_cellInter, w2Y1_not_mem_fuzzyInter, hcard,
    w2OKVS, H, R, hR',
    fun e he ↦ twoStageSpatialFPSI_correct_subset w2OKVS H 1 5 w2X w2Y hR' he,
    hfp, twoStageSpatialFPSI_receiver_private w2OKVS H 1 5 w2Y R 2, hsim, by norm_num⟩

end WitnessTwoStage

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.StructureAware
