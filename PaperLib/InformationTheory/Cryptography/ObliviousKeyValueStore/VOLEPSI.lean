module

public import PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore.Basic
public import CslibFrontier.Crypto.Protocols.VOLE.World

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Uniform.Translate
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Probability.PMF.Uniform

/-!
# VOLE-Based Private Set Intersection from a Linear OKVS

The VOLE-PSI protocol of Rindal and Schoppmann [RindalS2021] builds a multi-point oblivious PRF,
and from it private set intersection (PSI), out of a linear oblivious key-value store
`O : LinearOKVS K F m` and one vector oblivious linear evaluation (VOLE) correlation of length `m`.
The receiver holds keys `Y : Fin n_Y → K`, the sender holds keys `X : Fin n_X → K`, and
`H : K → F` is a public key embedding. From the ideal VOLE functionality the receiver obtains
vectors `(u, v)` and the sender a key `Δ` and tags `w = u Δ + v`.

1. The receiver encodes `P` with `decode P (Y i) = H (Y i)` and sends `A = P - u` (`m` field
   elements).
2. The sender sets `B = w + Δ • A = v + Δ • P` and sends its OPRF values
   `senderOPRF x = decode B x - Δ * H x` for `x ∈ X` (`n_X` field elements).
3. The receiver computes `receiverOPRF y = decode v y` and outputs the matches.

Since `senderOPRF x = receiverOPRF x + Δ * (decode P x - H x)`, the two OPRF values agree on every
encoded key (no false negatives), while for a key with `decode P x ≠ H x` the sender's value is
uniform over `Δ`, so each pair collides with probability exactly `1 / |F|` and false positives occur
with probability at most `n_X n_Y / |F|`. The sender's view `((Δ, w), A)` is exactly uniform: for
fixed `(Δ, P)` the map `(u, v) ↦ (u Δ + v, P - u)` is a bijection, so the protocol has exact,
zero-error receiver privacy in the ideal VOLE world.

## Main definitions

* `voleReceiverMessage`, `voleSenderKey`, `senderOPRF`, `receiverOPRF`, `voleSenderMessage`:
  the messages and OPRF values of the protocol.
* `volePSIOutput`, `volePSIReceiverOutput`: the PSI outputs.
* `volePSISenderViewProgram`, `volePSISenderViewWorld`: the protocol as a program against the
  cached ideal VOLE world `voleWorld`, and the law of the sender's view.
* `volePSITranscript`: the full transcript.

## Main results

* `senderOPRF_eq`, `voleOPRF_eq_on_mem`, `voleOPRF_eq_on_mem_of_encodeDist`,
  `inter_subset_volePSIOutput`: the OPRF identity and the absence of false negatives.
* `senderOPRF_uniform`, `senderOPRF_collision_prob`, `voleOPRF_falsePositive_le`,
  `volePSIOutput_falsePositive_le`, `volePSIOutput_ne_inter_prob_le`: uniformity of non-encoded
  OPRF values, exact collision probability `1 / |F|`, the `n_X n_Y / |F|` false-positive bound, and
  exact intersection recovery with high probability.
* `voleIdealDist_map_senderView`, `voleOPRF_receiver_private`,
  `volePSISenderViewWorld_eq_uniform`: exact uniformity of the sender's view.
* `card_volePSITranscript`, `slots_lt_of_floor_rate`: the transcript has `m + n_X` field elements,
  and `m < (n_Y + 1) / α₁` at OKVS rate `α₁`.

## Implementation notes

* Probabilities over the sender's key are computed with the receiver's vectors `(u, v)` and its
  store `P` fixed, i.e. conditionally on everything else in the protocol.
* The PSI false-positive bound is stated for keys with `decode P x ≠ H x`; whether a non-member key
  satisfies this depends on the OKVS (for the encoder of
  `ObliviousKeyValueStore.Basic` and a row outside the row space of the receiver's matrix it fails
  with probability `1 / |F|` over the encoding randomness), which is not formalized here.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from Vector-OLE*][RindalS2021]
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPRTY2021]
* [B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *PSI from PaXoS: Fast, Malicious Private Set
  Intersection*][PinkasRTY2020]
-/

public section

open Cslib.Crypto.Protocols.VOLE Cslib.Probability
open scoped ENNReal

namespace PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore

variable {K F : Type*} [Field F] {m : ℕ}

/-! ### 1. The VOLE-based multi-point OPRF -/

section Protocol

/-- The receiver's single message `A = P - u`: its OKVS store `P` masked by the VOLE vector
`u`. -/
@[expose] def voleReceiverMessage (c : VOLECorrelation F m) (P : Fin m → F) : Fin m → F :=
  voleCommitWitness P c.u

/-- The sender's derived key vector `B = w + Δ • A`. -/
@[expose] def voleSenderKey (c : VOLECorrelation F m) (A : Fin m → F) : Fin m → F :=
  c.w + c.delta • A

variable (O : LinearOKVS K F m) (H : K → F)

/-- The sender's OPRF value at `x`: `decode B x - Δ * H x`. -/
@[expose] def senderOPRF (c : VOLECorrelation F m) (P : Fin m → F) (x : K) : F :=
  O.decode (voleSenderKey c (voleReceiverMessage c P)) x - c.delta * H x

/-- The receiver's OPRF value at `y`: `decode v y`. -/
@[expose] def receiverOPRF (c : VOLECorrelation F m) (y : K) : F :=
  O.decode c.v y

/-- The sender's single message: its OPRF values on its `n_X` keys. -/
@[expose] def voleSenderMessage {nX : ℕ} (c : VOLECorrelation F m) (P : Fin m → F)
    (X : Fin nX → K) : Fin nX → F :=
  fun a ↦ senderOPRF O H c P (X a)

/-- The PSI output: the sender keys whose OPRF value matches some receiver OPRF value. -/
@[expose] def volePSIOutput [DecidableEq K] [DecidableEq F] {nX nY : ℕ}
    (c : VOLECorrelation F m) (P : Fin m → F) (X : Fin nX → K) (Y : Fin nY → K) : Finset K :=
  (Finset.univ.image X).filter fun x ↦ ∃ b, senderOPRF O H c P x = receiverOPRF O c (Y b)

/-- The receiver-side PSI output, computed from the sender's message and the receiver's own data:
the receiver keys whose OPRF value appears in the sender's message. -/
@[expose] def volePSIReceiverOutput [DecidableEq K] [DecidableEq F] {nX nY : ℕ}
    (c : VOLECorrelation F m) (msg : Fin nX → F) (Y : Fin nY → K) : Finset K :=
  (Finset.univ.image Y).filter fun y ↦ ∃ a, msg a = receiverOPRF O c y

/-- For a valid VOLE correlation, the sender's derived key is `B = v + Δ • P`. -/
theorem voleSenderKey_eq {c : VOLECorrelation F m} (hc : c.Valid) (P : Fin m → F) :
    voleSenderKey c (voleReceiverMessage c P) = c.v + c.delta • P := by
  funext j
  simp only [voleSenderKey, voleReceiverMessage, voleCommitWitness, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hc j]
  ring

/-- **The OPRF identity**: for a valid correlation,
`senderOPRF x = receiverOPRF x + Δ * (decode P x - H x)`. -/
theorem senderOPRF_eq {c : VOLECorrelation F m} (hc : c.Valid) (P : Fin m → F) (x : K) :
    senderOPRF O H c P x = receiverOPRF O c x + c.delta * (O.decode P x - H x) := by
  rw [senderOPRF, receiverOPRF, voleSenderKey_eq hc, LinearOKVS.decode_add,
    LinearOKVS.decode_smul]
  ring

/-- **No false negatives**: on every encoded key the sender and receiver OPRF values agree. -/
theorem voleOPRF_eq_on_mem {nY : ℕ} {c : VOLECorrelation F m} (hc : c.Valid)
    {Y : Fin nY → K} {P : Fin m → F} (hP : ∀ i, O.decode P (Y i) = H (Y i)) (i : Fin nY) :
    senderOPRF O H c P (Y i) = receiverOPRF O c (Y i) := by
  rw [senderOPRF_eq O H hc, hP i, sub_self, mul_zero, add_zero]

/-- Every encoding produced by the affine-fiber encoder of the receiver's keys satisfies the
hypothesis of `voleOPRF_eq_on_mem`. -/
theorem voleOPRF_eq_on_mem_of_encodeDist [Fintype F] {nY : ℕ} {c : VOLECorrelation F m}
    (hc : c.Valid) {Y : Fin nY → K} {R : Matrix (Fin m) (Fin nY) F}
    (hR : O.rowMatrix Y * R = 1) {P : Fin m → F}
    (hP : P ∈ (encodeDist (O.rowMatrix Y) R (H ∘ Y)).support) (i : Fin nY) :
    senderOPRF O H c P (Y i) = receiverOPRF O c (Y i) :=
  voleOPRF_eq_on_mem O H hc (fun j ↦ encodeDist_correct O Y hR (H ∘ Y) P hP j) i

/-- The PSI output always contains the true intersection. -/
theorem inter_subset_volePSIOutput [DecidableEq K] [DecidableEq F] {nX nY : ℕ}
    {c : VOLECorrelation F m} (hc : c.Valid) {Y : Fin nY → K} {P : Fin m → F}
    (hP : ∀ i, O.decode P (Y i) = H (Y i)) (X : Fin nX → K) :
    Finset.univ.image X ∩ Finset.univ.image Y ⊆ volePSIOutput O H c P X Y := by
  intro x hx
  obtain ⟨hxX, hxY⟩ := Finset.mem_inter.1 hx
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hxY
  exact Finset.mem_filter.2 ⟨hxX, b, voleOPRF_eq_on_mem O H hc hP b⟩

/-- The receiver-side output computed from the sender's message coincides with the image under
the OPRF matching of the sender-side output. -/
theorem mem_volePSIReceiverOutput_iff [DecidableEq K] [DecidableEq F] {nX nY : ℕ}
    (c : VOLECorrelation F m) (P : Fin m → F) (X : Fin nX → K) (Y : Fin nY → K) (y : K) :
    y ∈ volePSIReceiverOutput O c (voleSenderMessage O H c P X) Y ↔
      (∃ b, Y b = y) ∧ ∃ a, senderOPRF O H c P (X a) = receiverOPRF O c y := by
  unfold volePSIReceiverOutput voleSenderMessage
  rw [Finset.mem_filter, Finset.mem_image]
  simp

end Protocol

/-! ### 2. False positives -/

section FalsePositive

variable [Fintype F] (O : LinearOKVS K F m) (H : K → F)

/-- **Uniformity of a non-encoded OPRF value**: with the receiver's VOLE vectors `(u, v)` and
store `P` fixed (hence also its message `A = P - u`), if `decode P x ≠ H x` then the sender's OPRF
value at `x` is uniformly distributed over the sender's uniform key `Δ`. -/
theorem senderOPRF_uniform (u v P : Fin m → F) {x : K} (hx : O.decode P x ≠ H x) :
    (PMF.uniformOfFintype F).map (fun Δ ↦ senderOPRF O H (voleSample u v Δ) P x) =
      PMF.uniformOfFintype F := by
  have hfun : (fun Δ ↦ senderOPRF O H (voleSample u v Δ) P x) =
      ⇑((Equiv.mulRight₀ (O.decode P x - H x) (sub_ne_zero.2 hx)).trans
        (Equiv.addLeft (O.decode v x))) := by
    funext Δ
    rw [senderOPRF_eq O H (valid_voleSample u v Δ)]
    simp [receiverOPRF]
  rw [hfun, PMF.uniformOfFintype_map_equiv]

/-- **Collision probability of a non-encoded key**: if `decode P x ≠ H x`, the sender's OPRF value
at `x` equals the receiver's OPRF value at any `y` with probability exactly `1 / |F|` over `Δ`. -/
theorem senderOPRF_collision_prob (u v P : Fin m → F) {x : K} (hx : O.decode P x ≠ H x)
    (y : K) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {Δ | senderOPRF O H (voleSample u v Δ) P x = receiverOPRF O (voleSample u v Δ) y} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hset : {Δ | senderOPRF O H (voleSample u v Δ) P x = receiverOPRF O (voleSample u v Δ) y} =
      (fun Δ ↦ senderOPRF O H (voleSample u v Δ) P x) ⁻¹' {O.decode v y} := by
    ext Δ
    simp [receiverOPRF]
  rw [hset, ← PMF.toOuterMeasure_map_apply, senderOPRF_uniform O H u v P hx,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]

/-- **PSI false-positive union bound**: over the sender's uniform key `Δ`, the probability that
some sender key `X a` with `decode P (X a) ≠ H (X a)` collides with some receiver OPRF value is at
most `n_X * n_Y / |F|`. -/
theorem voleOPRF_falsePositive_le {nX nY : ℕ} (u v P : Fin m → F) (X : Fin nX → K)
    (Y : Fin nY → K) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {Δ | ∃ a b, O.decode P (X a) ≠ H (X a) ∧
          senderOPRF O H (voleSample u v Δ) P (X a) = receiverOPRF O (voleSample u v Δ) (Y b)} ≤
      (nX * nY : ℝ≥0∞) / Fintype.card F := by
  have hset : {Δ | ∃ a b, O.decode P (X a) ≠ H (X a) ∧
      senderOPRF O H (voleSample u v Δ) P (X a) = receiverOPRF O (voleSample u v Δ) (Y b)} =
      ⋃ a, ⋃ b, {Δ | O.decode P (X a) ≠ H (X a) ∧
        senderOPRF O H (voleSample u v Δ) P (X a) = receiverOPRF O (voleSample u v Δ) (Y b)} := by
    ext Δ
    simp
  have hab : ∀ a b, (PMF.uniformOfFintype F).toOuterMeasure {Δ | O.decode P (X a) ≠ H (X a) ∧
      senderOPRF O H (voleSample u v Δ) P (X a) = receiverOPRF O (voleSample u v Δ) (Y b)} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := fun a b ↦ by
    by_cases hx : O.decode P (X a) = H (X a)
    · simp [hx]
    · rw [← senderOPRF_collision_prob O H u v P hx (Y b)]
      exact (PMF.uniformOfFintype F).toOuterMeasure.mono fun Δ hΔ ↦ hΔ.2
  rw [hset]
  calc _ ≤ ∑ a, (PMF.uniformOfFintype F).toOuterMeasure (⋃ b, {Δ | O.decode P (X a) ≠ H (X a) ∧
          senderOPRF O H (voleSample u v Δ) P (X a) =
            receiverOPRF O (voleSample u v Δ) (Y b)}) :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : Fin nX, ∑ _b : Fin nY, (Fintype.card F : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun a _ ↦
          (MeasureTheory.measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun b _ ↦ hab a b)
    _ = (nX * nY : ℝ≥0∞) / Fintype.card F := by
        simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv, mul_assoc]

/-- PSI false positives, stated on the PSI output: the probability over `Δ` that the output
contains some key `x` with `decode P x ≠ H x` is at most `n_X * n_Y / |F|`. -/
theorem volePSIOutput_falsePositive_le [DecidableEq K] [DecidableEq F] {nX nY : ℕ}
    (u v P : Fin m → F) (X : Fin nX → K) (Y : Fin nY → K) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {Δ | ∃ x ∈ volePSIOutput O H (voleSample u v Δ) P X Y, O.decode P x ≠ H x} ≤
      (nX * nY : ℝ≥0∞) / Fintype.card F := by
  refine le_trans ((PMF.uniformOfFintype F).toOuterMeasure.mono ?_)
    (voleOPRF_falsePositive_le O H u v P X Y)
  rintro Δ ⟨x, hx, hne⟩
  obtain ⟨hxX, b, hb⟩ := Finset.mem_filter.1 hx
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hxX
  exact ⟨a, b, hne, hb⟩

/-- **Exact intersection recovery with high probability**: if `P` encodes `H` on the receiver's
keys and every sender key outside the receiver's set decodes to a value different from its
embedding, then the PSI output equals the true intersection except with probability at most
`n_X * n_Y / |F|` over the sender's key `Δ`. -/
theorem volePSIOutput_ne_inter_prob_le [DecidableEq K] [DecidableEq F] {nX nY : ℕ}
    (u v : Fin m → F) {P : Fin m → F} {X : Fin nX → K} {Y : Fin nY → K}
    (hP : ∀ i, O.decode P (Y i) = H (Y i))
    (hXY : ∀ a, X a ∉ Finset.univ.image Y → O.decode P (X a) ≠ H (X a)) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {Δ | volePSIOutput O H (voleSample u v Δ) P X Y ≠
          Finset.univ.image X ∩ Finset.univ.image Y} ≤
      (nX * nY : ℝ≥0∞) / Fintype.card F := by
  refine le_trans ((PMF.uniformOfFintype F).toOuterMeasure.mono ?_)
    (volePSIOutput_falsePositive_le O H u v P X Y)
  intro Δ hΔ
  have hsub := inter_subset_volePSIOutput O H (valid_voleSample u v Δ) hP X
  obtain ⟨x, hx, hxinter⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hsub (Ne.symm hΔ))
  obtain ⟨hxX, -⟩ := Finset.mem_filter.1 hx
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hxX
  refine ⟨X a, hx, hXY a fun hY ↦ hxinter (Finset.mem_inter.2 ⟨hxX, hY⟩)⟩

end FalsePositive

/-! ### 3. Receiver privacy -/

section Privacy

variable [Fintype F]

omit [Field F] in
/-- Two independent uniform draws, paired, are a uniform pair (bind–pure form). -/
private theorem uniformOfFintype_bind_bind_pure (α β : Type*) [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a ↦ (PMF.uniformOfFintype β).bind fun b ↦
      PMF.pure (a, b)) = PMF.uniformOfFintype (α × β) := by
  rw [← PMF.uniformOfFintype_prod]
  rfl

/-- **Exact receiver privacy against the sender (fixed store)**: in the ideal VOLE functionality,
the sender's view `((Δ, w), A)` with `A = P - u` is exactly uniform, whatever the store `P`. -/
theorem voleIdealDist_map_senderView (P : Fin m → F) :
    (voleIdealDist F m).map (fun c ↦ (c.receiverView, voleReceiverMessage c P)) =
      PMF.uniformOfFintype ((F × (Fin m → F)) × (Fin m → F)) := by
  set U := PMF.uniformOfFintype (Fin m → F)
  set D := PMF.uniformOfFintype F
  have h1 : (voleIdealDist F m).map (fun c ↦ (c.receiverView, voleReceiverMessage c P)) =
      U.bind fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦
        PMF.pure ((Δ, fun i ↦ u i * Δ + v i), P - u) := by
    simp only [voleIdealDist, pmf_norm]
    refine congrArg _ (funext fun u ↦ ?_)
    rw [PMF.bind_comm]
    rfl
  have h2 : ∀ (u : Fin m → F) (Δ : F), (U.bind fun v ↦
      PMF.pure ((Δ, fun i ↦ u i * Δ + v i), P - u)) =
      U.bind fun v ↦ PMF.pure ((Δ, v), P - u) := fun u Δ ↦
    PMF.uniformOfFintype_bind_equiv (Equiv.addLeft fun i ↦ u i * Δ)
      (fun v ↦ PMF.pure ((Δ, v), P - u))
  have h3 : (U.bind fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦ PMF.pure ((Δ, v), P - u)) =
      U.bind fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦ PMF.pure ((Δ, v), u) :=
    PMF.uniformOfFintype_bind_sub_left P
      (fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦ PMF.pure ((Δ, v), u))
  have h4 : (U.bind fun u ↦ D.bind fun Δ ↦ U.bind fun v ↦ PMF.pure ((Δ, v), u)) =
      PMF.uniformOfFintype ((F × (Fin m → F)) × (Fin m → F)) := by
    rw [← uniformOfFintype_bind_bind_pure (F × (Fin m → F)) (Fin m → F),
      ← uniformOfFintype_bind_bind_pure F (Fin m → F)]
    simp only [PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun Δ ↦ ?_)
    rw [PMF.bind_comm]
  rw [h1]
  simp only [h2]
  rw [h3, h4]

/-- **Exact zero-error receiver privacy of VOLE-PSI**: in the ideal VOLE functionality, the
sender's entire view `((Δ, w), A)` is exactly uniform and hence independent of the receiver's set
`Y`, for any linear OKVS, key embedding `H`, and reconstruction matrix `R`. -/
theorem voleOPRF_receiver_private {nY : ℕ} (O : LinearOKVS K F m) (H : K → F)
    (Y : Fin nY → K) (R : Matrix (Fin m) (Fin nY) F) :
    ((encodeDist (O.rowMatrix Y) R (H ∘ Y)).bind fun P ↦
      (voleIdealDist F m).map fun c ↦ (c.receiverView, voleReceiverMessage c P)) =
      PMF.uniformOfFintype ((F × (Fin m → F)) × (Fin m → F)) := by
  simp only [voleIdealDist_map_senderView, PMF.bind_const]

end Privacy

/-! ### 4. The sender's view in the cached ideal VOLE world -/

section World

open Cslib

variable {F : Type} [Field F] [Fintype F]

/-- The PSI program in one session of the cached ideal VOLE world, recording the PSI sender's
view: the receiver reads its VOLE vectors `(u, v)` through the sender interface of the
correlation and sends `A = P - u`, while the PSI sender reads its share `(Δ, w)` through the
receiver interface. -/
noncomputable def volePSISenderViewProgram (P : Fin m → F) :
    ProbOracleComp (voleSenderSpec F m ⊕ₒ voleReceiverSpec F m)
      ((F × (Fin m → F)) × (Fin m → F)) := do
  let uv ← ProbOracleComp.query (Sum.inl ())
  let share ← ProbOracleComp.query (Sum.inr ())
  return (share, voleCommitWitness P uv.1)

/-- The law of the PSI sender's view in one session of `voleWorld`. -/
noncomputable def volePSISenderViewWorld (P : Fin m → F) :
    PMF ((F × (Fin m → F)) × (Fin m → F)) :=
  (voleWorld F m).eval (volePSISenderViewProgram P)

/-- **Exact zero-error receiver privacy in `voleWorld`**: the PSI sender's view in the cached
ideal VOLE world is exactly uniform, for every receiver store `P`. -/
theorem volePSISenderViewWorld_eq_uniform (P : Fin m → F) :
    volePSISenderViewWorld P = PMF.uniformOfFintype ((F × (Fin m → F)) × (Fin m → F)) := by
  rw [← voleIdealDist_map_senderView P]
  unfold volePSISenderViewWorld volePSISenderViewProgram
  simp only [voleWorld_eval, interp_norm, pmf_norm, ProbOracleComp.query, OracleComp.sumHandler,
    VOLECorrelation.senderView, PMF.map]
  rfl

end World

/-! ### 5. Communication -/

section Communication

variable (O : LinearOKVS K F m) (H : K → F)

/-- The full VOLE-PSI transcript: the receiver's `m` field elements `A = P - u` followed by the
sender's `n_X` OPRF values. -/
@[expose] def volePSITranscript {nX : ℕ} (c : VOLECorrelation F m) (P : Fin m → F)
    (X : Fin nX → K) : (Fin m → F) × (Fin nX → F) :=
  (voleReceiverMessage c P, voleSenderMessage O H c P X)

/-- The receiver's PSI output is a function of the transcript and the receiver's own data. -/
theorem volePSIReceiverOutput_transcript [DecidableEq K] [DecidableEq F] {nX nY : ℕ}
    (c : VOLECorrelation F m) (P : Fin m → F) (X : Fin nX → K) (Y : Fin nY → K) :
    volePSIReceiverOutput O c (volePSITranscript O H c P X).2 Y =
      volePSIReceiverOutput O c (voleSenderMessage O H c P X) Y := rfl

omit [Field F] in
/-- **Communication**: the transcript consists of exactly `m + n_X` field elements. -/
theorem card_volePSITranscript [Fintype F] (nX : ℕ) :
    Fintype.card ((Fin m → F) × (Fin nX → F)) = Fintype.card F ^ (m + nX) := by
  simp [Fintype.card_prod, pow_add]

omit [Field F] in
/-- At OKVS rate `α₁ > 0` with `n_Y = ⌊α₁ m⌋` receiver keys, the receiver's message has
`m < (n_Y + 1) / α₁` field elements. -/
theorem slots_lt_of_floor_rate {α₁ : ℝ} (hα₁ : 0 < α₁) :
    (m : ℝ) < ((⌊α₁ * (m : ℝ)⌋₊ : ℝ) + 1) / α₁ := by
  rw [lt_div_iff₀ hα₁, mul_comm]
  exact Nat.lt_floor_add_one _

end Communication

/-! ### 6. Concrete non-vacuity examples -/

section Examples

open Matrix

private local instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

private local instance fact_prime_one_hundred_one : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-- The rate-one polynomial OKVS over `ZMod 11` encodes arbitrary values at the keys `2, 5, 7`. -/
example : Function.Surjective ((vandermondeOKVS (ZMod 11) 3).rowMatrix ![2, 5, 7]).mulVec :=
  vandermondeOKVS_surjective (by decide)

/-- A `3 × 4` peelable PaXoS matrix over `ZMod 11` (rate `3 / 4`). -/
private def paxosExampleMatrix : Matrix (Fin 3) (Fin 4) (ZMod 11) :=
  !![1, 0, 0, 3; 2, 5, 0, 1; 0, 4, 6, 0]

/-- A peeling order of `paxosExampleMatrix`. -/
private def paxosExamplePeeling : PeelingOrder paxosExampleMatrix where
  σ := Equiv.refl _
  π := Fin.castSuccEmb
  diag_ne_zero := by decide
  upper_eq_zero := by decide

example : Function.Surjective paxosExampleMatrix.mulVec :=
  paxosExamplePeeling.peelable_surjective

example : paxosExampleMatrix *ᵥ paxosExamplePeeling.peelingEncode ![1, 2, 3] = ![1, 2, 3] :=
  paxosExamplePeeling.mulVec_peelingEncode _

/-- The VOLE-PSI example over `ZMod 11`: the polynomial OKVS with key embedding `H k = k³`,
receiver set `Y = {2, 5, 7}`, sender set `X = {1, 2, 5}`, and the interpolating store
`P = 4 + 7 t + 3 t²` of `H` on `Y`. -/
private abbrev psiO : LinearOKVS (ZMod 11) (ZMod 11) 3 := vandermondeOKVS (ZMod 11) 3

private abbrev psiH : ZMod 11 → ZMod 11 := fun k ↦ k ^ 3

private abbrev psiY : Fin 3 → ZMod 11 := ![2, 5, 7]

private abbrev psiX : Fin 3 → ZMod 11 := ![1, 2, 5]

private abbrev psiP : Fin 3 → ZMod 11 := ![4, 7, 3]

private theorem psiP_encodes : ∀ i, psiO.decode psiP (psiY i) = psiH (psiY i) := by decide

private theorem psiP_mem_support (R : Matrix (Fin 3) (Fin 3) (ZMod 11)) :
    psiP ∈ (encodeDist (psiO.rowMatrix psiY) R (psiH ∘ psiY)).support :=
  mem_support_encodeDist_of_mulVec_eq _ R (funext psiP_encodes)

/-- Exact intersection recovery at a concrete correlation. -/
example : volePSIOutput psiO psiH (voleSample ![1, 2, 3] ![0, 1, 0] 4) psiP psiX psiY =
    {2, 5} := by
  decide

/-- The PSI output equals the true intersection `{2, 5}` except with probability `≤ 9 / 11`. -/
example (u v : Fin 3 → ZMod 11) :
    (PMF.uniformOfFintype (ZMod 11)).toOuterMeasure
        {Δ | volePSIOutput psiO psiH (voleSample u v Δ) psiP psiX psiY ≠
          Finset.univ.image psiX ∩ Finset.univ.image psiY} ≤ (3 * 3 : ℝ≥0∞) / 11 := by
  have h := volePSIOutput_ne_inter_prob_le psiO psiH u v psiP_encodes (X := psiX) (by decide)
  simpa [ZMod.card] using h

/-- Receiver privacy for the example: the sender's view is exactly uniform. -/
example (R : Matrix (Fin 3) (Fin 3) (ZMod 11)) :
    ((encodeDist (psiO.rowMatrix psiY) R (psiH ∘ psiY)).bind fun P ↦
      (voleIdealDist (ZMod 11) 3).map fun c ↦ (c.receiverView, voleReceiverMessage c P)) =
      PMF.uniformOfFintype ((ZMod 11 × (Fin 3 → ZMod 11)) × (Fin 3 → ZMod 11)) :=
  voleOPRF_receiver_private psiO psiH psiY R

/-- Over `ZMod 101`, three-by-three PSI has false-positive probability below `1 / 10`. -/
example (u v P : Fin 3 → ZMod 101) (X Y : Fin 3 → ZMod 101) :
    ((PMF.uniformOfFintype (ZMod 101)).toOuterMeasure
        {Δ | ∃ a b, (vandermondeOKVS (ZMod 101) 3).decode P (X a) ≠ X a ^ 3 ∧
          senderOPRF (vandermondeOKVS (ZMod 101) 3) (· ^ 3) (voleSample u v Δ) P (X a) =
            receiverOPRF (vandermondeOKVS (ZMod 101) 3) (voleSample u v Δ) (Y b)}).toReal <
      1 / 10 := by
  have h := voleOPRF_falsePositive_le (vandermondeOKVS (ZMod 101) 3) (· ^ 3) u v P X Y
  have h' := ENNReal.toReal_mono (ENNReal.div_lt_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 3) (ENNReal.natCast_ne_top 3))
    (by simp [ZMod.card])).ne h
  refine lt_of_le_of_lt h' ?_
  simp [ZMod.card, ENNReal.toReal_div]
  norm_num

end Examples

end PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore
