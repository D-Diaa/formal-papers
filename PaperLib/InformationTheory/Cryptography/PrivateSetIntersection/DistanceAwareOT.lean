module

public import PaperLib.InformationTheory.Cryptography.FunctionSecretSharing.DCFPrivacy
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Distance-aware random OT and modular fuzzy PSI

Formalizes the distance-aware random oblivious transfer (`da-ROT`) framework for fuzzy private
set intersection of Piske–Singh–Trieu–Kolesnikov–Zikas (CCS 2025), with exact (perfect)
security statements over one unified execution law per protocol.

1. **Distances and wraparound** (`NatNear`, `ModBand`, `modBand_iff_natNear`,
   `modBand_false_match_of_lt`, `mem_clampedInterval_iff`, `shiftedWindow_iff_natNear`,
   `cyclicWindow_iff`): the naive test `(x - y) mod 2 ^ w ∈ [0, δ] ∪ [2 ^ w - δ, 2 ^ w - 1]`
   is exact under one bit of padding `B + δ ≤ 2 ^ w` (inputs below `B`), and has a false match
   at `x = 0`, `y = 2 ^ w - δ` whenever `2 ^ w < B + δ` (and `2 δ < 2 ^ w`).
2. **The `da-ROT` notion** (`idealKeys`, `DaROTProtocol`, `daROT_keys`, `daROT_correct`,
   `daROT_outOfRange_uniform`, `daROT_receiver_private`, `daROT_sender_private`, `daROTIdeal`):
   the sender's key `k_S` is uniform and the receiver's key is `k_S` on near inputs and an
   independent uniform key otherwise; the sender's view is independent of the receiver's input,
   and the receiver's key and view are simulated jointly with `k_S` from `(y, k_R)`.
3. **Information-theoretic 1D `da-ROT`** (`daROT1DOfBatchOT`): messages `m_t = k_S` if
   `Near x t` and fresh uniform `u_t` otherwise, transferred by the prefix-sum 1-out-of-`N`
   reduction to `N` ideal 1-out-of-2 transfers (`Cslib.Crypto.Protocols.MPC.batchOTAnswer`).
4. **Composition** (`idealKeys_add`, `DaROTProtocol.prod`, `daROTLinfOf1D`,
   `daROT_Linf_correct`, `daROT_Linf_outOfRange_uniform`, `daROTLpOfAdditive`): summing the
   keys of independent `da-ROT`s realizes the conjunction (`L_∞`); one far coordinate blinds the
   whole sum. Ideal additive shares of `∑_j |x_j - y_j| ^ p` under the no-wrap guard
   `d * D ^ p < M`, followed by one threshold `da-ROT` on the shares, realize `L_p`.
5. **Fuzzy PSI compiler** (`psiExec`, `fuzzyPSI_of_daROT_correct`,
   `fuzzyPSI_falsePositive_le`, `fuzzyPSI_of_daROT_receiver_private`,
   `fuzzyPSI_of_daROT_sender_private`): one `da-ROT` per pair, the sender reveals its keys, and
   the receiver outputs the matching indices — zero false negatives, false positives with
   probability at most `nX * nY / |G|`, an exactly simulatable sender view, and a receiver view
   simulated from the pairwise proximity pattern.
6. **Sublinear 1D `da-ROT` from interval FSS** (`daROT1DOfDIF`, `daROT1DOfDIF_correct`,
   `daROT1DOfDIF_far_collision`, `daROT1DOfDIF_key_private`, `daROT1DOfDIF_keyLength`,
   `daROT1DOfDIF_masks_uniform`): in the preprocessing (dealer) model, two `DIF` key pairs for
   the masked cyclic window `[r - δ, r + δ] mod 2 ^ w` give exact correctness (`k_R = k_S` on
   near inputs, `k_S - k_R = β` with hidden uniform `β` on far inputs, so far keys collide with
   probability `2 ^ (-m)`), computational key privacy from the PRG, `O(w · (λ + m))`-bit keys,
   and perfectly hiding masked inputs.
7. **Non-vacuity witness** `witness_daROT_w4_B8_delta2_G17`.

The ideal batched OT and the ideal additive-sharing step are the hybrid-model resources of the
constructions; the `DIF` route is stated in the preprocessing model and is computationally (not
perfectly) secure out of range. Semi-honest security is formalized.

## References
* L. Piske, J. Singh, N. Trieu, V. Kolesnikov, and V. Zikas, *Distance-Aware OT with Application
  to Fuzzy PSI*, ACM CCS 2025, doi:10.1145/3719027.3744857.
* E. Boyle, N. Gilboa, Y. Ishai, *Function Secret Sharing: Improvements and Extensions*,
  CCS 2016, doi:10.1145/2976749.2978429.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.DistanceAwareOT

open Cslib Cslib.Crypto Cslib.Probability
open PaperLib.InformationTheory.Cryptography.FunctionSecretSharing

/-! ## Section 1: Distances, modular wraparound, and clamped intervals -/

/-- `|x - y| ≤ δ` on `ℕ`, written without truncated subtraction. -/
def NatNear (δ x y : ℕ) : Prop := x ≤ y + δ ∧ y ≤ x + δ

instance (δ : ℕ) : DecidableRel (NatNear δ) := fun x y =>
  inferInstanceAs (Decidable (x ≤ y + δ ∧ y ≤ x + δ))

theorem natNear_iff_natAbs (δ x y : ℕ) : NatNear δ x y ↔ ((x : ℤ) - y).natAbs ≤ δ := by
  unfold NatNear; omega

theorem natNear_comm (δ x y : ℕ) : NatNear δ x y ↔ NatNear δ y x := by
  unfold NatNear; omega

/-- Value of a difference of two reduced naturals in `ZMod n`. -/
theorem val_natCast_sub_natCast {n a b : ℕ} (ha : a < n) (hb : b < n) :
    ((a : ZMod n) - b).val = if b ≤ a then a - b else n + a - b := by
  split_ifs with h
  · rw [← Nat.cast_sub h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · have e : (a : ZMod n) - b = ((n + a - b : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- The modular band test `(x - y) mod 2^w ∈ [0, δ] ∪ [2^w - δ, 2^w - 1]`, i.e. the naive
encoding of `x - y ∈ [-δ, δ]` in `ZMod (2 ^ w)`. -/
def ModBand (w δ x y : ℕ) : Prop :=
  ((x : ZMod (2 ^ w)) - y).val ≤ δ ∨ 2 ^ w - δ ≤ ((x : ZMod (2 ^ w)) - y).val

instance (w δ : ℕ) : DecidableRel (ModBand w δ) := fun x y =>
  inferInstanceAs (Decidable (((x : ZMod (2 ^ w)) - y).val ≤ δ ∨
    2 ^ w - δ ≤ ((x : ZMod (2 ^ w)) - y).val))

/-- **Exact modular band test under one bit of padding.** If both inputs lie below `B` and
`B + δ ≤ 2 ^ w`, the modular band test coincides with `|x - y| ≤ δ`. -/
theorem modBand_iff_natNear {w δ B x y : ℕ} (hB : B + δ ≤ 2 ^ w) (hx : x < B) (hy : y < B) :
    ModBand w δ x y ↔ NatNear δ x y := by
  rw [ModBand, val_natCast_sub_natCast (by omega) (by omega)]
  unfold NatNear
  split_ifs <;> omega

/-- **Wraparound false match.** Without the padding guard (`2 ^ w < B + δ`, with `2 δ < 2 ^ w`),
the modular band test accepts the far pair `x = 0`, `y = 2 ^ w - δ`. -/
theorem modBand_false_match_of_lt {w δ B : ℕ} (hB : 2 ^ w < B + δ) (hδ : 2 * δ < 2 ^ w) :
    ∃ x y, x < B ∧ y < B ∧ ModBand w δ x y ∧ ¬ NatNear δ x y := by
  refine ⟨0, 2 ^ w - δ, by omega, by omega, Or.inl ?_, by unfold NatNear; omega⟩
  have e : ((0 : ℕ) : ZMod (2 ^ w)) - ((2 ^ w - δ : ℕ) : ZMod (2 ^ w)) = (δ : ZMod (2 ^ w)) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- **Exact clamped unsigned interval.** For `t < 2 ^ w`, membership in the clamped interval
`[y - δ, min (2 ^ w - 1) (y + δ)]` (with truncated `ℕ` subtraction) is exactly `|t - y| ≤ δ`. -/
theorem mem_clampedInterval_iff {w δ y t : ℕ} (ht : t < 2 ^ w) :
    (y - δ ≤ t ∧ t ≤ min (2 ^ w - 1) (y + δ)) ↔ NatNear δ t y := by
  unfold NatNear; constructor <;> intro h <;> omega

/-- The shifted window test used by the interval-FSS construction: under the padding guard,
`(y - x + δ) mod 2^w ≤ 2 δ` is exactly `|x - y| ≤ δ`. -/
theorem shiftedWindow_iff_natNear {w δ B x y : ℕ} (hB : B + δ ≤ 2 ^ w) (hx : x < B)
    (hy : y < B) : ((y : ZMod (2 ^ w)) - x + δ).val ≤ 2 * δ ↔ NatNear δ x y := by
  have e : (y : ZMod (2 ^ w)) - x + δ = ((y + δ : ℕ) : ZMod (2 ^ w)) - x := by
    push_cast; ring
  rw [e, val_natCast_sub_natCast (by omega) (by omega)]
  unfold NatNear
  split_ifs <;> omega

/-- Membership in the cyclic window `[c, c + L] mod 2^w` splits into two ordinary intervals
`[c, min (c + L) (2^w - 1)]` and, when the window wraps, `[0, c + L - 2^w]`. -/
theorem cyclicWindow_iff {w c z L : ℕ} (hc : c < 2 ^ w) (hz : z < 2 ^ w) (hL : L < 2 ^ w) :
    ((z : ZMod (2 ^ w)) - c).val ≤ L ↔
      (c ≤ z ∧ z ≤ min (c + L) (2 ^ w - 1)) ∨ (2 ^ w ≤ c + L ∧ z ≤ c + L - 2 ^ w) := by
  rw [val_natCast_sub_natCast hz hc]
  split_ifs <;> omega

/-! ## Section 2: The `da-ROT` functionality and its security notion -/

/-- Mapping by a constant function gives a point mass. -/
theorem pmf_map_const {α β : Type*} (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const p b

/-- Mapping by the identity lambda is the identity. -/
theorem pmf_map_id' {α : Type*} (p : PMF α) : p.map (fun a => a) = p :=
  PMF.map_id p

section Ideal

variable (G : Type) [Fintype G] [Nonempty G]

/-- Ideal `da-ROT` key law: the sender's key `k_S` is uniform, and the receiver's key is `k_S` when
the inputs are near (`b = true`) and an independent uniform `u` otherwise. -/
noncomputable def idealKeys (b : Bool) : PMF (G × G) :=
  (PMF.uniformOfFintype G).bind fun k =>
    (PMF.uniformOfFintype G).map fun u => (k, if b then k else u)

/-- Out of range, the ideal keys are a uniform pair. -/
theorem idealKeys_false : idealKeys G false = PMF.uniformOfFintype (G × G) := by
  simp only [idealKeys, Bool.false_eq_true, ↓reduceIte]
  exact PMF.uniformOfFintype_prod G G

variable {G}

theorem eq_of_mem_support_idealKeys_true {p : G × G} (hp : p ∈ (idealKeys G true).support) :
    p.2 = p.1 := by
  simp only [idealKeys, ↓reduceIte, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
    Set.mem_image] at hp
  obtain ⟨k, -, u, -, rfl⟩ := hp
  rfl

/-- Any continuation reading only `k_S` sees a uniform key. -/
theorem idealKeys_bind_fst {α : Type*} (b : Bool) (f : G → PMF α) :
    ((idealKeys G b).bind fun p => f p.1) = (PMF.uniformOfFintype G).bind f := by
  simp only [idealKeys, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const]

/-- Any continuation reading only `k_R` sees a uniform key. -/
theorem idealKeys_bind_snd {α : Type*} (b : Bool) (f : G → PMF α) :
    ((idealKeys G b).bind fun p => f p.2) = (PMF.uniformOfFintype G).bind f := by
  cases b <;> simp only [idealKeys, PMF.bind_bind, PMF.bind_map, Function.comp_def,
    PMF.bind_const, Bool.false_eq_true, ↓reduceIte]

end Ideal

/-- A (one-sided) **distance-aware random OT** protocol for a decidable proximity relation `Near`
on sender inputs `X` and receiver inputs `Y`, with key group `G`. One execution law
`exec x y : PMF Ω` carries the sender key `keyS`, the receiver key `keyR`, and both parties'
views. Security is exact and simulation-based:

* `receiver_private`: the sender's view has the same law for every receiver input;
* `receiver_sim`: the receiver's key and view, *jointly with* the sender's key, are produced from
  the ideal key law `idealKeys G (decide (Near x y))` by a simulator that sees only the receiver's
  input `y` and its key `k_R`.

Correctness and out-of-range uniformity of `(k_S, k_R)` are consequences (`daROT_correct`,
`daROT_outOfRange_uniform`). -/
structure DaROTProtocol (X Y : Type) (Near : X → Y → Prop) [DecidableRel Near]
    (G : Type) [Fintype G] [Nonempty G] (Ω VS VR : Type) where
  /-- The joint execution law on inputs `x` (sender) and `y` (receiver). -/
  exec : X → Y → PMF Ω
  /-- The sender's output key. -/
  keyS : Ω → G
  /-- The receiver's output key. -/
  keyR : Ω → G
  /-- The sender's view. -/
  viewS : Ω → VS
  /-- The receiver's view. -/
  viewR : Ω → VR
  /-- The receiver-view simulator, from the receiver's input and key only. -/
  simR : Y → G → PMF VR
  /-- Receiver privacy: the sender's view is independent of the receiver's input. -/
  receiver_private : ∀ x y y', (exec x y).map viewS = (exec x y').map viewS
  /-- Sender privacy and key law: `(k_S, k_R, view_R)` is ideal keys plus a simulated view. -/
  receiver_sim : ∀ x y, (exec x y).map (fun ω => (keyS ω, keyR ω, viewR ω)) =
    (idealKeys G (decide (Near x y))).bind fun p => (simR y p.2).map fun v => (p.1, p.2, v)

namespace DaROTProtocol

variable {X Y : Type} {Near : X → Y → Prop} [DecidableRel Near] {G : Type} [Fintype G]
  [Nonempty G] {Ω VS VR : Type} (P : DaROTProtocol X Y Near G Ω VS VR)

/-- The **unified key law**: the output keys of every execution follow the ideal key law. -/
theorem daROT_keys (x : X) (y : Y) :
    (P.exec x y).map (fun ω => (P.keyS ω, P.keyR ω)) = idealKeys G (decide (Near x y)) := by
  have h := congrArg (PMF.map fun t : G × G × VR => (t.1, t.2.1)) (P.receiver_sim x y)
  rw [PMF.map_comp, PMF.map_bind] at h
  simp only [PMF.map_comp, Function.comp_def, pmf_map_const] at h
  rw [h]
  exact PMF.bind_pure _

/-- **Correctness**: on near inputs, every execution gives `k_R = k_S`. -/
theorem daROT_correct {x : X} {y : Y} (hxy : Near x y) {ω : Ω} (hω : ω ∈ (P.exec x y).support) :
    P.keyR ω = P.keyS ω := by
  have hmem : (P.keyS ω, P.keyR ω) ∈ (idealKeys G true).support := by
    rw [← decide_eq_true hxy, ← P.daROT_keys x y, PMF.support_map]
    exact ⟨ω, hω, rfl⟩
  exact eq_of_mem_support_idealKeys_true hmem

/-- **Out-of-range uniformity**: on far inputs, `(k_S, k_R)` is a uniform pair. -/
theorem daROT_outOfRange_uniform {x : X} {y : Y} (hxy : ¬ Near x y) :
    (P.exec x y).map (fun ω => (P.keyS ω, P.keyR ω)) = PMF.uniformOfFintype (G × G) := by
  rw [P.daROT_keys, decide_eq_false hxy, idealKeys_false]

/-- **Receiver privacy**: the sender's view has the same law for all receiver inputs. -/
theorem daROT_receiver_private (x : X) (y y' : Y) :
    (P.exec x y).map P.viewS = (P.exec x y').map P.viewS :=
  P.receiver_private x y y'

/-- **Sender privacy**: the receiver's view alone has the same law for all sender inputs. -/
theorem daROT_sender_private (x x' : X) (y : Y) :
    (P.exec x y).map P.viewR = (P.exec x' y).map P.viewR := by
  have h : ∀ x, (P.exec x y).map P.viewR = (PMF.uniformOfFintype G).bind (P.simR y) := by
    intro x
    have h := congrArg (PMF.map fun t : G × G × VR => t.2.2) (P.receiver_sim x y)
    rw [PMF.map_comp, PMF.map_bind] at h
    simp only [PMF.map_comp, Function.comp_def, pmf_map_id'] at h
    rw [h, idealKeys_bind_snd]
  rw [h, h]

end DaROTProtocol

/-- The ideal `da-ROT` functionality as a protocol: the parties see only their keys. -/
noncomputable def daROTIdeal {X Y : Type} (Near : X → Y → Prop) [DecidableRel Near]
    (G : Type) [Fintype G] [Nonempty G] : DaROTProtocol X Y Near G (G × G) Unit Unit where
  exec x y := idealKeys G (decide (Near x y))
  keyS p := p.1
  keyR p := p.2
  viewS _ := ()
  viewR _ := ()
  simR _ _ := PMF.pure ()
  receiver_private x y y' := by simp only [pmf_map_const]
  receiver_sim x y := by
    simp only [PMF.pure_map]
    exact (PMF.bind_pure_comp _ _).symm

/-! ## Section 3: Information-theoretic `da-ROT` from batched 1-out-of-2 OT -/

section BatchOT

open Cslib.Crypto.Protocols.MPC

/-- The evaluation marginal of a uniform function is uniform. -/
theorem uniformOfFintype_map_eval {G ι : Type} [Fintype G] [Nonempty G] [Fintype ι]
    [DecidableEq ι] (i : ι) :
    (PMF.uniformOfFintype (ι → G)).map (fun f => f i) = PMF.uniformOfFintype G := by
  have h := PMF.uniformOfFintype_pi_map_comp_embedding (α := G)
    (⟨fun _ : Unit => i, fun _ _ _ => rfl⟩ : Unit ↪ ι)
  rw [← PMF.uniformOfFintype_map_equiv (Equiv.funUnique Unit G), ← h, PMF.map_comp]
  rfl

/-- A continuation reading one coordinate of a uniform function sees a uniform value. -/
theorem uniformOfFintype_bind_eval {G ι α : Type} [Fintype G] [Nonempty G] [Fintype ι]
    [DecidableEq ι] (i : ι) (F : G → PMF α) :
    ((PMF.uniformOfFintype (ι → G)).bind fun f => F (f i)) = (PMF.uniformOfFintype G).bind F :=
  calc _ = ((PMF.uniformOfFintype (ι → G)).map fun f => f i).bind F := by
        rw [PMF.bind_map]; rfl
    _ = _ := by rw [uniformOfFintype_map_eval]

variable {G : Type} [AddCommGroup G] {N : ℕ}

/-- The prefix sum `∑_{i < j} a_i`. -/
def prefixSum (a : Fin N → G) (j : Fin N) : G :=
  ∑ i ∈ Finset.univ.filter (· < j), a i

/-- The sender's pair for the `j`-th 1-out-of-2 transfer: `(a_j, m_j + ∑_{i < j} a_i)`. -/
def botSenderQuery (m a : Fin N → G) : Fin N → Bool → G :=
  fun j b => if b then m j + prefixSum a j else a j

/-- The receiver's choice bits for index `c`: `true` exactly at position `c`. -/
def botChoice (c : Fin N) : Fin N → Bool := fun j => decide (j = c)

/-- The joint query to the ideal batched OT `batchOTSpec N G`. -/
def botQuery (m a : Fin N → G) (c : Fin N) : (s : Fin 2) → (batchOTSpec N G).Query () s :=
  Fin.cases (botSenderQuery m a) (fun _ => botChoice c)

/-- The receiver's answers from the ideal batched OT `batchOTAnswer`. -/
def botAnswers (m a : Fin N → G) (c : Fin N) : Fin N → G :=
  batchOTAnswer (botQuery m a c) 1

/-- Answers determined by the selected message `v = m_c` and the masks `a`. -/
def botAnswersOf (v : G) (a : Fin N → G) (c : Fin N) : Fin N → G :=
  fun j => if j = c then v + prefixSum a j else a j

/-- The receiver's decoding `ans_c - ∑_{i < c} ans_i`. -/
def botDecode (ans : Fin N → G) (c : Fin N) : G := ans c - prefixSum ans c

theorem botAnswers_apply (m a : Fin N → G) (c j : Fin N) :
    botAnswers m a c j = botSenderQuery m a j (botChoice c j) := by
  unfold botAnswers botQuery
  rfl

theorem botAnswers_eq (m a : Fin N → G) (c : Fin N) :
    botAnswers m a c = botAnswersOf (m c) a c := by
  funext j
  by_cases h : j = c
  · subst h; simp [botAnswers_apply, botAnswersOf, botSenderQuery, botChoice]
  · simp [botAnswers_apply, botAnswersOf, botSenderQuery, botChoice, h]

/-- The receiver recovers exactly the selected message `m_c`. -/
theorem botDecode_botAnswersOf (v : G) (a : Fin N → G) (c : Fin N) :
    botDecode (botAnswersOf v a c) c = v := by
  have hpre : prefixSum (botAnswersOf v a c) c = prefixSum a c :=
    Finset.sum_congr rfl fun i hi => by
      simp [botAnswersOf, ne_of_lt (Finset.mem_filter.mp hi).2]
  simp [botDecode, hpre, botAnswersOf]

/-- Sender coins: the key `k`, the fresh pads `u_t`, and the OT masks `a_t`. -/
abbrev BOTCoins (N : ℕ) (G : Type) := G × (Fin N → G) × (Fin N → G)

variable [Fintype G] [Nonempty G] {X : Type} (Near : X → Fin N → Prop) [DecidableRel Near]

/-- The sender's `N` messages `m_t = k` if `Near x t` and `m_t = u_t` otherwise. -/
def botMessages (x : X) (co : BOTCoins N G) : Fin N → G :=
  fun t => if Near x t then co.1 else co.2.1 t

/-- One execution outcome from sender coins: `(coins, answers, k_R)`. -/
def botOutcome (x : X) (c : Fin N) (co : BOTCoins N G) : BOTCoins N G × (Fin N → G) × G :=
  (co, botAnswers (botMessages Near x co) co.2.2 c,
    botDecode (botAnswers (botMessages Near x co) co.2.2 c) c)

variable (G) in
/-- **`daROT1DOfBatchOT`.** Information-theoretic `da-ROT` for any decidable `Near` on a
receiver domain `Fin N`: the sender prepares `m_t = k_S` if `Near x t` and a fresh uniform `u_t`
otherwise, and transfers `m_c` by the prefix-sum 1-out-of-`N` reduction to `N` ideal 1-out-of-2
transfers (`batchOTAnswer`). The sender's view is its coins; the receiver's view is its answers. -/
noncomputable def daROT1DOfBatchOT :
    DaROTProtocol X (Fin N) Near G (BOTCoins N G × (Fin N → G) × G) (BOTCoins N G)
      (Fin N → G) where
  exec x c := (PMF.uniformOfFintype G).bind fun k =>
    (PMF.uniformOfFintype (Fin N → G)).bind fun u =>
      (PMF.uniformOfFintype (Fin N → G)).map fun a => botOutcome Near x c (k, u, a)
  keyS ω := ω.1.1
  keyR ω := ω.2.2
  viewS ω := ω.1
  viewR ω := ω.2.1
  simR c v := (PMF.uniformOfFintype (Fin N → G)).map fun a => botAnswersOf v a c
  receiver_private x c c' := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, botOutcome]
  receiver_sim x c := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, botOutcome, botAnswers_eq,
      botDecode_botAnswersOf, idealKeys, PMF.bind_bind, PMF.bind_map, decide_eq_true_eq]
    refine congrArg _ (funext fun k => ?_)
    exact uniformOfFintype_bind_eval (G := G) c fun v =>
      (PMF.uniformOfFintype (Fin N → G)).map fun a =>
        (k, if Near x c then k else v, botAnswersOf (if Near x c then k else v) a c)

/-- Exact correctness of `daROT1DOfBatchOT`: on near inputs the receiver decodes `k_S`. -/
theorem daROT1DOfBatchOT_correct {x : X} {c : Fin N} (hxy : Near x c)
    {ω : BOTCoins N G × (Fin N → G) × G}
    (hω : ω ∈ ((daROT1DOfBatchOT G Near).exec x c).support) : ω.2.2 = ω.1.1 :=
  (daROT1DOfBatchOT G Near).daROT_correct hxy hω

/-- Exact out-of-range uniformity of `daROT1DOfBatchOT`. -/
theorem daROT1DOfBatchOT_outOfRange_uniform {x : X} {c : Fin N} (hxy : ¬ Near x c) :
    ((daROT1DOfBatchOT G Near).exec x c).map (fun ω => (ω.1.1, ω.2.2)) =
      PMF.uniformOfFintype (G × G) :=
  (daROT1DOfBatchOT G Near).daROT_outOfRange_uniform hxy

/-- Exact receiver privacy of `daROT1DOfBatchOT`: the sender's coins carry no information on
the receiver's index. -/
theorem daROT1DOfBatchOT_receiver_private (x : X) (c c' : Fin N) :
    ((daROT1DOfBatchOT G Near).exec x c).map (fun ω => ω.1) =
      ((daROT1DOfBatchOT G Near).exec x c').map (fun ω => ω.1) :=
  (daROT1DOfBatchOT G Near).daROT_receiver_private x c c'

end BatchOT

/-! ## Section 4: Modular composition and the `L_∞` `da-ROT` -/

section Compose

variable {G : Type} [Fintype G] [Nonempty G]

theorem idealKeys_eq_map (b : Bool) :
    idealKeys G b =
      (PMF.uniformOfFintype (G × G)).map fun t => (t.1, if b then t.1 else t.2) := by
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  rfl

/-- Two independent uniform draws, pushed through `g`, are one uniform pair pushed through `g`. -/
theorem uniform_bind_map_eq_prod {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] (g : α → β → γ) :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (g a)) =
      (PMF.uniformOfFintype (α × β)).map fun t => g t.1 t.2 := by
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]

/-- Pushing a uniform law through `φ ∘ Prod.fst ∘ e` for an equivalence `e`. -/
theorem uniform_map_fst_equiv {A B C γ : Type} [Fintype A] [Nonempty A] [Fintype B]
    [Nonempty B] [Finite C] [Nonempty C] (e : A ≃ B × C) (φ : B → γ) :
    (PMF.uniformOfFintype A).map (fun a => φ (e a).1) = (PMF.uniformOfFintype B).map φ := by
  have := Fintype.ofFinite C
  rw [show (fun a => φ (e a).1) = φ ∘ Prod.fst ∘ e from rfl, ← PMF.map_comp, ← PMF.map_comp,
    PMF.uniformOfFintype_map_equiv, PMF.uniformOfFintype_prod_map_fst]

variable [AddCommGroup G]

/-- Reparametrization for the case (near, near). -/
private def keySumEquivTT : (G × G) × (G × G) ≃ ((G × G) × G) × G where
  toFun t := (((t.1.1 + t.2.1, t.1.2), t.1.1), t.2.2)
  invFun s := ((s.1.2, s.1.1.2), (s.1.1.1 - s.1.2, s.2))
  left_inv := by rintro ⟨⟨a, b⟩, c, d⟩; simp
  right_inv := by rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; simp

/-- Reparametrization for the case (near, far). -/
private def keySumEquivTF : (G × G) × (G × G) ≃ ((G × G) × G) × G where
  toFun t := (((t.1.1 + t.2.1, t.1.1 + t.2.2), t.1.1), t.1.2)
  invFun s := ((s.1.2, s.2), (s.1.1.1 - s.1.2, s.1.1.2 - s.1.2))
  left_inv := by rintro ⟨⟨a, b⟩, c, d⟩; simp
  right_inv := by rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; simp

/-- Reparametrization for the case (far, near). -/
private def keySumEquivFT : (G × G) × (G × G) ≃ ((G × G) × G) × G where
  toFun t := (((t.1.1 + t.2.1, t.1.2 + t.2.1), t.1.2), t.2.2)
  invFun s := ((s.1.1.1 - (s.1.1.2 - s.1.2), s.1.2), (s.1.1.2 - s.1.2, s.2))
  left_inv := by
    rintro ⟨⟨a, b⟩, c, d⟩; simp only [Prod.mk.injEq]; exact ⟨⟨by abel, trivial⟩, by abel, trivial⟩
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; simp only [Prod.mk.injEq]
    exact ⟨⟨⟨by abel, by abel⟩, trivial⟩, trivial⟩

/-- Reparametrization for the case (far, far). -/
private def keySumEquivFF : (G × G) × (G × G) ≃ ((G × G) × G) × G where
  toFun t := (((t.1.1 + t.2.1, t.1.2 + t.2.2), t.1.2), t.1.1)
  invFun s := ((s.2, s.1.2), (s.1.1.1 - s.2, s.1.1.2 - s.1.2))
  left_inv := by rintro ⟨⟨a, b⟩, c, d⟩; simp
  right_inv := by rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; simp

/-- **Key-sum lemma.** Summing two independent ideal key pairs gives the ideal key pair for the
conjunction, and the first receiver key is an independent uniform split of the sum. -/
theorem idealKeys_add (b₁ b₂ : Bool) :
    ((idealKeys G b₁).bind fun p =>
        (idealKeys G b₂).map fun q => (p.1 + q.1, p.2 + q.2, p.2)) =
      (idealKeys G (b₁ && b₂)).bind fun p =>
        (PMF.uniformOfFintype G).map fun k => (p.1, p.2, k) := by
  rw [idealKeys_eq_map, idealKeys_eq_map, idealKeys_eq_map, PMF.bind_map, PMF.bind_map]
  simp only [Function.comp_def, PMF.map_comp, uniform_bind_map_eq_prod]
  cases b₁ <;> cases b₂ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true]
  · rw [← uniform_map_fst_equiv (keySumEquivFF (G := G)) fun s => (s.1.1, s.1.2, s.2)]; rfl
  · rw [← uniform_map_fst_equiv (keySumEquivFT (G := G)) fun s => (s.1.1, s.1.2, s.2)]; rfl
  · rw [← uniform_map_fst_equiv (keySumEquivTF (G := G)) fun s => (s.1.1, s.1.2, s.2)]; rfl
  · rw [← uniform_map_fst_equiv (keySumEquivTT (G := G)) fun s => (s.1.1, s.1.1, s.2)]; rfl

/-- Independent product of two laws, pushed through componentwise maps. -/
theorem pmf_map_prod_bind {α β γ δ : Type} (p : PMF α) (q : PMF β) (f : α → γ) (g : β → δ) :
    ((p.bind fun a => q.map fun b => (a, b)).map fun t => (f t.1, g t.2)) =
      (p.map f).bind fun c => (q.map g).map fun d => (c, d) := by
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

end Compose

namespace DaROTProtocol

section Prod

variable {G : Type} [Fintype G] [Nonempty G] [AddCommGroup G]
  {X₁ Y₁ X₂ Y₂ Ω₁ Ω₂ VS₁ VS₂ VR₁ VR₂ : Type} {N₁ : X₁ → Y₁ → Prop} {N₂ : X₂ → Y₂ → Prop}
  [DecidableRel N₁] [DecidableRel N₂]
  (P₁ : DaROTProtocol X₁ Y₁ N₁ G Ω₁ VS₁ VR₁) (P₂ : DaROTProtocol X₂ Y₂ N₂ G Ω₂ VS₂ VR₂)

/-- The receiver-view simulator of the sum composition: split `K` as `k + (K - k)` with `k`
uniform and run both component simulators. -/
noncomputable def prodSimR (y : Y₁ × Y₂) (K : G) : PMF (VR₁ × VR₂) :=
  (PMF.uniformOfFintype G).bind fun k =>
    (P₁.simR y.1 k).bind fun v₁ => (P₂.simR y.2 (K - k)).map fun v₂ => (v₁, v₂)

/-- The joint law `(K_S, K_R, view_R)` of the sum composition, as a function of the two component
laws `(k_S, k_R, view_R)`. -/
theorem prod_joint_eq (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (((P₁.exec x.1 y.1).bind fun ω₁ => (P₂.exec x.2 y.2).map fun ω₂ => (ω₁, ω₂)).map
        fun ω => (P₁.keyS ω.1 + P₂.keyS ω.2, P₁.keyR ω.1 + P₂.keyR ω.2,
          (P₁.viewR ω.1, P₂.viewR ω.2))) =
      ((P₁.exec x.1 y.1).map fun ω => (P₁.keyS ω, P₁.keyR ω, P₁.viewR ω)).bind fun t₁ =>
        ((P₂.exec x.2 y.2).map fun ω => (P₂.keyS ω, P₂.keyR ω, P₂.viewR ω)).map fun t₂ =>
          (t₁.1 + t₂.1, t₁.2.1 + t₂.2.1, (t₁.2.2, t₂.2.2)) := by
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- Composite receiver simulation from the component simulations and the key-sum lemma. -/
theorem prod_receiver_sim (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (((P₁.exec x.1 y.1).bind fun ω₁ => (P₂.exec x.2 y.2).map fun ω₂ => (ω₁, ω₂)).map
        fun ω => (P₁.keyS ω.1 + P₂.keyS ω.2, P₁.keyR ω.1 + P₂.keyR ω.2,
          (P₁.viewR ω.1, P₂.viewR ω.2))) =
      (idealKeys G (decide (N₁ x.1 y.1 ∧ N₂ x.2 y.2))).bind fun p =>
        (prodSimR P₁ P₂ y p.2).map fun v => (p.1, p.2, v) := by
  rw [prod_joint_eq, P₁.receiver_sim, P₂.receiver_sim, Bool.decide_and]
  set H : G × G × G → PMF (G × G × VR₁ × VR₂) := fun t =>
    (P₁.simR y.1 t.2.2).bind fun v₁ => (P₂.simR y.2 (t.2.1 - t.2.2)).map fun v₂ =>
      (t.1, t.2.1, (v₁, v₂)) with hH
  have hR : ((idealKeys G (decide (N₁ x.1 y.1) && decide (N₂ x.2 y.2))).bind fun p =>
      (prodSimR P₁ P₂ y p.2).map fun v => (p.1, p.2, v)) =
      ((idealKeys G (decide (N₁ x.1 y.1) && decide (N₂ x.2 y.2))).bind fun p =>
        (PMF.uniformOfFintype G).map fun k => (p.1, p.2, k)).bind H := by
    simp only [prodSimR, hH, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
  rw [hR, ← idealKeys_add]
  simp only [hH, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
    add_sub_cancel_left]
  refine congrArg _ (funext fun p => ?_)
  exact PMF.bind_comm _ _ _

/-- **Sum composition of two `da-ROT`s.** Running two independent `da-ROT`s and summing the keys
gives a `da-ROT` for the conjunction of the proximity relations. -/
noncomputable def prod :
    DaROTProtocol (X₁ × X₂) (Y₁ × Y₂) (fun x y => N₁ x.1 y.1 ∧ N₂ x.2 y.2) G (Ω₁ × Ω₂)
      (VS₁ × VS₂) (VR₁ × VR₂) where
  exec x y := (P₁.exec x.1 y.1).bind fun ω₁ => (P₂.exec x.2 y.2).map fun ω₂ => (ω₁, ω₂)
  keyS ω := P₁.keyS ω.1 + P₂.keyS ω.2
  keyR ω := P₁.keyR ω.1 + P₂.keyR ω.2
  viewS ω := (P₁.viewS ω.1, P₂.viewS ω.2)
  viewR ω := (P₁.viewR ω.1, P₂.viewR ω.2)
  simR := prodSimR P₁ P₂
  receiver_private x y y' := by
    rw [pmf_map_prod_bind, pmf_map_prod_bind, P₁.receiver_private x.1 y.1 y'.1,
      P₂.receiver_private x.2 y.2 y'.2]
  receiver_sim := prod_receiver_sim P₁ P₂

end Prod

section Reindex

variable {G : Type} [Fintype G] [Nonempty G] {X Y : Type} {Near : X → Y → Prop}
  [DecidableRel Near] {Ω VS VR : Type}

/-- The always-near `da-ROT` (both parties get the same uniform key); the unit of the sum
composition. -/
noncomputable def trivial (X Y : Type) (G : Type) [Fintype G] [Nonempty G] :
    DaROTProtocol X Y (fun _ _ => True) G G Unit Unit where
  exec _ _ := PMF.uniformOfFintype G
  keyS k := k
  keyR k := k
  viewS _ := ()
  viewR _ := ()
  simR _ _ := PMF.pure ()
  receiver_private _ _ _ := rfl
  receiver_sim _ _ := by
    simp only [decide_true, idealKeys, ↓reduceIte, PMF.pure_map, pmf_map_const, PMF.bind_bind,
      PMF.pure_bind]
    exact (PMF.bind_pure_comp _ _).symm

/-- Reindex a `da-ROT` along input maps. -/
def comap (P : DaROTProtocol X Y Near G Ω VS VR) {X' Y' : Type} (f : X' → X) (g : Y' → Y) :
    DaROTProtocol X' Y' (fun x y => Near (f x) (g y)) G Ω VS VR where
  exec x y := P.exec (f x) (g y)
  keyS := P.keyS
  keyR := P.keyR
  viewS := P.viewS
  viewR := P.viewR
  simR y := P.simR (g y)
  receiver_private x y y' := P.receiver_private (f x) (g y) (g y')
  receiver_sim x y := P.receiver_sim (f x) (g y)

/-- Replace the proximity relation by an equivalent one. -/
def congrNear (P : DaROTProtocol X Y Near G Ω VS VR) {Near' : X → Y → Prop} [DecidableRel Near']
    (h : ∀ x y, Near x y ↔ Near' x y) : DaROTProtocol X Y Near' G Ω VS VR where
  exec := P.exec
  keyS := P.keyS
  keyR := P.keyR
  viewS := P.viewS
  viewR := P.viewR
  simR := P.simR
  receiver_private := P.receiver_private
  receiver_sim x y := by rw [P.receiver_sim x y, decide_eq_decide.mpr (h x y)]

end Reindex

end DaROTProtocol

section Linf

variable {G : Type} [Fintype G] [Nonempty G] [AddCommGroup G] {X Y : Type}
  {Near : X → Y → Prop} [DecidableRel Near] {Ω VS VR : Type}

/-- Execution outcomes of the `d`-fold sum composition. -/
@[expose] def LinfOutcome (G Ω : Type) : ℕ → Type
  | 0 => G
  | d + 1 => Ω × LinfOutcome G Ω d

/-- Views of the `d`-fold sum composition. -/
@[expose] def LinfView (V : Type) : ℕ → Type
  | 0 => Unit
  | d + 1 => V × LinfView V d

/-- **`daROTLinfOf1D`.** The `L_∞` `da-ROT` on `d` coordinates obtained by running `d`
independent copies of a 1D `da-ROT` and summing the keys, `K_S = ∑ k_{S,j}` and
`K_R = ∑ k_{R,j}`: its proximity relation is `∀ j, Near (x j) (y j)`. -/
noncomputable def daROTLinfOf1D (P : DaROTProtocol X Y Near G Ω VS VR) :
    (d : ℕ) → DaROTProtocol (Fin d → X) (Fin d → Y) (fun x y => ∀ j, Near (x j) (y j)) G
      (LinfOutcome G Ω d) (LinfView VS d) (LinfView VR d)
  | 0 => (DaROTProtocol.trivial (Fin 0 → X) (Fin 0 → Y) G).congrNear fun _ _ => by simp
  | d + 1 => ((P.prod (daROTLinfOf1D P d)).comap (fun x : Fin (d + 1) → X => (x 0, Fin.tail x))
      (fun y : Fin (d + 1) → Y => (y 0, Fin.tail y))).congrNear fun x y => by
        simp only [Fin.forall_fin_succ, Fin.tail]

/-- The `L_∞` sender key is the sum of the coordinate keys. -/
theorem daROT_Linf_keyS_succ (P : DaROTProtocol X Y Near G Ω VS VR) (d : ℕ)
    (ω : Ω × LinfOutcome G Ω d) :
    (daROTLinfOf1D P (d + 1)).keyS ω = P.keyS ω.1 + (daROTLinfOf1D P d).keyS ω.2 := by
  rfl

/-- The `L_∞` receiver key is the sum of the coordinate keys. -/
theorem daROT_Linf_keyR_succ (P : DaROTProtocol X Y Near G Ω VS VR) (d : ℕ)
    (ω : Ω × LinfOutcome G Ω d) :
    (daROTLinfOf1D P (d + 1)).keyR ω = P.keyR ω.1 + (daROTLinfOf1D P d).keyR ω.2 := by
  rfl

/-- **`L_∞` correctness**: if every coordinate is near, the summed keys agree. -/
theorem daROT_Linf_correct (P : DaROTProtocol X Y Near G Ω VS VR) {d : ℕ} {x : Fin d → X}
    {y : Fin d → Y} (h : ∀ j, Near (x j) (y j)) {ω : LinfOutcome G Ω d}
    (hω : ω ∈ ((daROTLinfOf1D P d).exec x y).support) :
    (daROTLinfOf1D P d).keyR ω = (daROTLinfOf1D P d).keyS ω :=
  (daROTLinfOf1D P d).daROT_correct h hω

/-- **`L_∞` blinding**: if some coordinate `j*` is far, the summed keys are a uniform pair. -/
theorem daROT_Linf_outOfRange_uniform (P : DaROTProtocol X Y Near G Ω VS VR) {d : ℕ}
    {x : Fin d → X} {y : Fin d → Y} (h : ∃ j, ¬ Near (x j) (y j)) :
    ((daROTLinfOf1D P d).exec x y).map
        (fun ω => ((daROTLinfOf1D P d).keyS ω, (daROTLinfOf1D P d).keyR ω)) =
      PMF.uniformOfFintype (G × G) :=
  (daROTLinfOf1D P d).daROT_outOfRange_uniform fun hall =>
    let ⟨j, hj⟩ := h; hj (hall j)

end Linf

/-! ## Section 5: `L_p` `da-ROT` from additive distance shares and one threshold `da-ROT` -/

section Lp

variable {G : Type} [Fintype G] [Nonempty G] {M T : ℕ} [NeZero M] {Ω VS VR : Type}

/-- The `p`-th power distance sum `∑_j |x_j - y_j| ^ p`. -/
def lpPowDist {d : ℕ} (p : ℕ) (x y : Fin d → ℕ) : ℕ :=
  ∑ j, ((x j : ℤ) - y j).natAbs ^ p

/-- The `L_p` proximity relation `∑_j |x_j - y_j| ^ p ≤ T` on coordinates in `[0, D]`. -/
def LpNear {d D : ℕ} (p T : ℕ) (x y : Fin d → Fin (D + 1)) : Prop :=
  lpPowDist p (fun j => (x j : ℕ)) (fun j => (y j : ℕ)) ≤ T

instance {d D : ℕ} (p T : ℕ) : DecidableRel (LpNear (d := d) (D := D) p T) := fun x y =>
  inferInstanceAs (Decidable (lpPowDist p (fun j => (x j : ℕ)) (fun j => (y j : ℕ)) ≤ T))

/-- The threshold relation on additive shares `a + b ∈ ZMod M`: `(a + b).val ≤ T`. -/
def ShareNear (M T : ℕ) (a b : ZMod M) : Prop := (a + b).val ≤ T

instance (M T : ℕ) : DecidableRel (ShareNear M T) := fun a b =>
  inferInstanceAs (Decidable ((a + b).val ≤ T))

/-- The shared quantity `∑_j |x_j - y_j| ^ p` reduced into `ZMod M`. -/
def lpShare {d D : ℕ} (M p : ℕ) (x y : Fin d → Fin (D + 1)) : ZMod M :=
  (lpPowDist p (fun j => (x j : ℕ)) (fun j => (y j : ℕ)) : ZMod M)

/-- Bounded coordinates give `∑_j |x_j - y_j| ^ p ≤ d * D ^ p`. -/
theorem lpPowDist_le {d D : ℕ} (p : ℕ) (x y : Fin d → Fin (D + 1)) :
    lpPowDist p (fun j => (x j : ℕ)) (fun j => (y j : ℕ)) ≤ d * D ^ p := by
  unfold lpPowDist
  calc _ ≤ ∑ _j : Fin d, D ^ p := Finset.sum_le_sum fun j _ => by
        have hx := (x j).isLt
        have hy := (y j).isLt
        exact Nat.pow_le_pow_left (by dsimp only; omega) p
    _ = d * D ^ p := by simp

omit [NeZero M] in
/-- **No-wrap guard.** If `d * D ^ p < M`, any additive shares of the distance sum pass the share
threshold exactly when the inputs are `L_p`-near. -/
theorem shareNear_iff_lpNear {d D p : ℕ} (hM : d * D ^ p < M) {x y : Fin d → Fin (D + 1)}
    {a b : ZMod M} (hab : a + b = lpShare M p x y) : ShareNear M T a b ↔ LpNear p T x y := by
  rw [ShareNear, hab, lpShare, ZMod.val_natCast,
    Nat.mod_eq_of_lt ((lpPowDist_le p x y).trans_lt hM), LpNear]

variable {d D p : ℕ}

/-- The receiver-view simulator of the `L_p` compiler: a uniform share and the inner simulator. -/
noncomputable def lpSimR (P : DaROTProtocol (ZMod M) (ZMod M) (ShareNear M T) G Ω VS VR)
    (_y : Fin d → Fin (D + 1)) (k : G) : PMF (ZMod M × VR) :=
  (PMF.uniformOfFintype (ZMod M)).bind fun t => (P.simR t k).map fun v => (t, v)

/-- **`daROTLpOfAdditive`.** Ideal additive sharing `(s, Σ - s)` of
`Σ = ∑_j |x_j - y_j| ^ p mod M` (with `s` uniform), followed by one threshold `da-ROT` on the
shares, is an `L_p` `da-ROT` for `∑_j |x_j - y_j| ^ p ≤ T` under the guard `d * D ^ p < M`. -/
noncomputable def daROTLpOfAdditive
    (P : DaROTProtocol (ZMod M) (ZMod M) (ShareNear M T) G Ω VS VR) (hM : d * D ^ p < M) :
    DaROTProtocol (Fin d → Fin (D + 1)) (Fin d → Fin (D + 1)) (LpNear p T) G
      (ZMod M × ZMod M × Ω) (ZMod M × VS) (ZMod M × VR) where
  exec x y := (PMF.uniformOfFintype (ZMod M)).bind fun s =>
    (P.exec s (lpShare M p x y - s)).map fun ω => (s, lpShare M p x y - s, ω)
  keyS ω := P.keyS ω.2.2
  keyR ω := P.keyR ω.2.2
  viewS ω := (ω.1, P.viewS ω.2.2)
  viewR ω := (ω.2.1, P.viewR ω.2.2)
  simR := lpSimR P
  receiver_private x y y' := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun s => ?_)
    have h := congrArg (PMF.map fun v => (s, v))
      (P.receiver_private s (lpShare M p x y - s) (lpShare M p x y' - s))
    simpa only [PMF.map_comp, Function.comp_def] using h
  receiver_sim x y := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.subLeft (lpShare M p x y))]
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    have hinner : ∀ t : ZMod M,
        ((P.exec (lpShare M p x y - t) t).map fun ω => (P.keyS ω, P.keyR ω, t, P.viewR ω)) =
          (idealKeys G (decide (LpNear p T x y))).bind fun q =>
            (P.simR t q.2).map fun v => (q.1, q.2, t, v) := by
      intro t
      have h := congrArg (PMF.map fun z : G × G × VR => (z.1, z.2.1, t, z.2.2))
        (P.receiver_sim (lpShare M p x y - t) t)
      simp only [PMF.map_comp, Function.comp_def, PMF.map_bind] at h
      rw [h, decide_eq_decide.mpr (shareNear_iff_lpNear hM (sub_add_cancel _ _))]
    simp only [hinner, lpSimR, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _

end Lp

/-! ## Section 6: The modular fuzzy PSI compiler -/

section PSI

/-- The independent product of `n` laws on a common type. -/
noncomputable def pmfPi {α : Type} : (n : ℕ) → (Fin n → PMF α) → PMF (Fin n → α)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, f => (f 0).bind fun a => (pmfPi n fun i => f i.succ).map fun r => Fin.cons a r

theorem pmfPi_map {α β : Type} : ∀ (n : ℕ) (f : Fin n → PMF α) (g : Fin n → α → β),
    pmfPi n (fun i => (f i).map (g i)) = (pmfPi n f).map fun ω i => g i (ω i)
  | 0, f, g => by
    simp only [pmfPi, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i => i.elim0)
  | n + 1, f, g => by
    simp only [pmfPi, pmfPi_map n, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun a =>
      congrArg (fun F => PMF.map F _) (funext fun r => funext fun i => ?_))
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem pmfPi_map_eval {α : Type} : ∀ (n : ℕ) (f : Fin n → PMF α) (i : Fin n),
    (pmfPi n f).map (fun ω => ω i) = f i
  | 0, _, i => i.elim0
  | n + 1, f, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [pmfPi, PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.cons_zero,
        pmf_map_const]
      exact PMF.bind_pure _
    · simp only [pmfPi, PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.cons_succ]
      rw [show ((pmfPi n fun i => f i.succ).map fun r => r j) = f j.succ from
        pmfPi_map_eval n _ j, PMF.bind_const]

theorem mem_support_pmfPi {α : Type} {n : ℕ} {f : Fin n → PMF α} {ω : Fin n → α}
    (h : ω ∈ (pmfPi n f).support) (i : Fin n) : ω i ∈ (f i).support := by
  rw [← pmfPi_map_eval n f i, PMF.support_map]
  exact ⟨ω, h, rfl⟩

variable {X Y : Type} {Near : X → Y → Prop} [DecidableRel Near] {G : Type} [Fintype G]
  [Nonempty G] {Ω VS VR : Type} (P : DaROTProtocol X Y Near G Ω VS VR) {nX nY : ℕ}

/-- The fuzzy PSI execution: one independent `da-ROT` per pair `(x_i, y_j)`. -/
noncomputable def psiExec (xs : Fin nX → X) (ys : Fin nY → Y) : PMF (Fin nX → Fin nY → Ω) :=
  pmfPi nX fun i => pmfPi nY fun j => P.exec (xs i) (ys j)

/-- The receiver's output: indices `j` whose key `k_{R,ij}` matches the sender's `k_{S,ij}` for
some `i`. -/
noncomputable def psiOutput [DecidableEq G] (ω : Fin nX → Fin nY → Ω) : Finset (Fin nY) :=
  Finset.univ.filter fun j => ∃ i, P.keyR (ω i j) = P.keyS (ω i j)

/-- The sender's view: its views in all `da-ROT`s. -/
def psiSenderView (ω : Fin nX → Fin nY → Ω) : Fin nX → Fin nY → VS :=
  fun i j => P.viewS (ω i j)

/-- The receiver's view: the sender's keys `k_{S,ij}` (sent in the clear) and the receiver's own
keys and views. -/
def psiReceiverView (ω : Fin nX → Fin nY → Ω) : Fin nX → Fin nY → G × G × VR :=
  fun i j => (P.keyS (ω i j), P.keyR (ω i j), P.viewR (ω i j))

/-- The receiver simulator, from the receiver's inputs and the pairwise proximity pattern. -/
noncomputable def psiSimR (ys : Fin nY → Y) (b : Fin nX → Fin nY → Bool) :
    PMF (Fin nX → Fin nY → G × G × VR) :=
  pmfPi nX fun i => pmfPi nY fun j =>
    (idealKeys G (b i j)).bind fun q => (P.simR (ys j) q.2).map fun v => (q.1, q.2, v)

theorem psiExec_map_eval (xs : Fin nX → X) (ys : Fin nY → Y) (i : Fin nX) (j : Fin nY) :
    (psiExec P xs ys).map (fun ω => ω i j) = P.exec (xs i) (ys j) := by
  rw [show (fun ω : Fin nX → Fin nY → Ω => ω i j) = (fun r => r j) ∘ (fun ω => ω i) from rfl,
    ← PMF.map_comp, psiExec, pmfPi_map_eval, pmfPi_map_eval]

/-- **Zero false negatives**: every `y_j` near some `x_i` is output. -/
theorem fuzzyPSI_of_daROT_correct [DecidableEq G] {xs : Fin nX → X} {ys : Fin nY → Y}
    {ω : Fin nX → Fin nY → Ω} (hω : ω ∈ (psiExec P xs ys).support) {i : Fin nX} {j : Fin nY}
    (h : Near (xs i) (ys j)) : j ∈ psiOutput P ω := by
  simp only [psiOutput, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨i, P.daROT_correct h (mem_support_pmfPi (mem_support_pmfPi hω i) j)⟩

/-- **Exact sender-side simulation (receiver privacy)**: the sender's view has the same law for
all receiver sets. -/
theorem fuzzyPSI_of_daROT_receiver_private (xs : Fin nX → X) (ys ys' : Fin nY → Y) :
    (psiExec P xs ys).map (psiSenderView P) = (psiExec P xs ys').map (psiSenderView P) := by
  have h : ∀ ys : Fin nY → Y, (psiExec P xs ys).map (psiSenderView P) =
      pmfPi nX fun i => pmfPi nY fun j => (P.exec (xs i) (ys j)).map P.viewS := by
    intro ys
    simp only [psiExec, pmfPi_map]
    rfl
  rw [h, h]
  exact congrArg (pmfPi nX) (funext fun i =>
    congrArg (pmfPi nY) (funext fun j => P.receiver_private _ _ _))

/-- **Exact receiver-side simulation (sender privacy)**: the receiver's whole view is simulated
from its inputs and the pairwise proximity pattern `Near (x_i, y_j)` alone. -/
theorem fuzzyPSI_of_daROT_sender_private (xs : Fin nX → X) (ys : Fin nY → Y) :
    (psiExec P xs ys).map (psiReceiverView P) =
      psiSimR P ys fun i j => decide (Near (xs i) (ys j)) := by
  simp only [psiExec, psiSimR, ← P.receiver_sim, pmfPi_map]
  rfl

omit [Nonempty G] in
/-- A uniform pair collides with probability `1 / |G|`. -/
theorem uniform_pair_diag [Nonempty G] :
    (PMF.uniformOfFintype (G × G)).toOuterMeasure {p | p.1 = p.2} =
      (Fintype.card G : ENNReal)⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype]
  have hcard : (Finset.univ.filter (· ∈ {p : G × G | p.1 = p.2})).card = Fintype.card G := by
    rw [show Fintype.card G = (Finset.univ : Finset G).diag.card by simp]
    congr 1
    ext p
    simp [Finset.mem_diag]
  have h0 : (Fintype.card G : ENNReal) ≠ 0 := by simp
  have ht : (Fintype.card G : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hcard, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl h0) (Or.inl ht),
    ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- **False-positive bound**: the receiver wrongly matches some far pair with probability at most
`nX * nY / |G|`. -/
theorem fuzzyPSI_falsePositive_le (xs : Fin nX → X) (ys : Fin nY → Y) :
    (psiExec P xs ys).toOuterMeasure
        {ω | ∃ i j, ¬ Near (xs i) (ys j) ∧ P.keyS (ω i j) = P.keyR (ω i j)} ≤
      (nX * nY : ENNReal) * (Fintype.card G : ENNReal)⁻¹ := by
  have hsub : {ω : Fin nX → Fin nY → Ω | ∃ i j, ¬ Near (xs i) (ys j) ∧
      P.keyS (ω i j) = P.keyR (ω i j)} ⊆ ⋃ ij : Fin nX × Fin nY,
        {ω | ¬ Near (xs ij.1) (ys ij.2) ∧ P.keyS (ω ij.1 ij.2) = P.keyR (ω ij.1 ij.2)} := by
    rintro ω ⟨i, j, h⟩
    exact Set.mem_iUnion.mpr ⟨(i, j), h⟩
  have hterm : ∀ ij : Fin nX × Fin nY, (psiExec P xs ys).toOuterMeasure
      {ω | ¬ Near (xs ij.1) (ys ij.2) ∧ P.keyS (ω ij.1 ij.2) = P.keyR (ω ij.1 ij.2)} ≤
        (Fintype.card G : ENNReal)⁻¹ := by
    rintro ⟨i, j⟩
    by_cases hn : Near (xs i) (ys j)
    · simp [hn]
    · have hset : {ω : Fin nX → Fin nY → Ω | ¬ Near (xs i) (ys j) ∧
          P.keyS (ω i j) = P.keyR (ω i j)} =
          (fun ω => (P.keyS (ω i j), P.keyR (ω i j))) ⁻¹' {p | p.1 = p.2} := by
        ext ω; simp [hn]
      have hmap : (psiExec P xs ys).map (fun ω => (P.keyS (ω i j), P.keyR (ω i j))) =
          (P.exec (xs i) (ys j)).map fun ω => (P.keyS ω, P.keyR ω) := by
        rw [← psiExec_map_eval P xs ys i j, PMF.map_comp]
        rfl
      rw [hset, ← PMF.toOuterMeasure_map_apply, hmap, P.daROT_outOfRange_uniform hn,
        uniform_pair_diag]
  calc _ ≤ (psiExec P xs ys).toOuterMeasure (⋃ ij : Fin nX × Fin nY,
        {ω | ¬ Near (xs ij.1) (ys ij.2) ∧ P.keyS (ω ij.1 ij.2) = P.keyR (ω ij.1 ij.2)}) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ ij : Fin nX × Fin nY, (psiExec P xs ys).toOuterMeasure
        {ω | ¬ Near (xs ij.1) (ys ij.2) ∧ P.keyS (ω ij.1 ij.2) = P.keyR (ω ij.1 ij.2)} :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ij : Fin nX × Fin nY, (Fintype.card G : ENNReal)⁻¹ :=
        Finset.sum_le_sum fun ij _ => hterm ij
    _ = _ := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

end PSI

/-! ## Section 7: Sublinear 1D `da-ROT` from distributed interval functions -/

section DIF

/-- `bitsToNat` as an equivalence between `d`-bit vectors and `Fin (2 ^ d)`. -/
noncomputable def bitsEquivFin (d : ℕ) : (Fin d → Bool) ≃ Fin (2 ^ d) :=
  Equiv.ofBijective (fun x => ⟨bitsToNat x, bitsToNat_lt_two_pow x⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => bitsToNat_injective (congrArg Fin.val h), by simp⟩

/-- MSB-first `d`-bit encoding of `n mod 2 ^ d`, inverse to `bitsToNat`. -/
noncomputable def natBits (d n : ℕ) : Fin d → Bool :=
  (bitsEquivFin d).symm ⟨n % 2 ^ d, Nat.mod_lt _ (by positivity)⟩

theorem bitsToNat_natBits (d n : ℕ) : bitsToNat (natBits d n) = n % 2 ^ d := by
  have h := congrArg Fin.val ((bitsEquivFin d).apply_symm_apply
    ⟨n % 2 ^ d, Nat.mod_lt _ (by positivity)⟩)
  exact h

/-- `natBits`-encoded comparison is the `ℕ` comparison. -/
theorem bitLe_natBits {d u v : ℕ} (hu : u < 2 ^ d) (hv : v < 2 ^ d) :
    bitLe (natBits d u) (natBits d v) = true ↔ u ≤ v := by
  rw [bitLe_eq_true_iff_bitsToNat_le, bitsToNat_natBits, bitsToNat_natBits,
    Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]

/-- Interval FSS on `natBits`-encoded points evaluates the `ℕ` interval test. -/
theorem intervalFn_natBits {G : Type*} [Zero G] {d a b z : ℕ} (ha : a < 2 ^ d) (hb : b < 2 ^ d)
    (hz : z < 2 ^ d) (β : G) :
    intervalFn (natBits d a) (natBits d b) β (natBits d z) = if a ≤ z ∧ z ≤ b then β else 0 := by
  rw [intervalFn_apply]
  simp [bitLe_natBits ha hz, bitLe_natBits hz hb]

/-- Upper endpoint `min (c + 2 δ) (2 ^ w - 1)` of the first window interval. -/
def cycHi (w δ c : ℕ) : ℕ := min (c + 2 * δ) (2 ^ w - 1)

/-- Upper endpoint `c + 2 δ - 2 ^ w` of the wrapped window interval `[0, c + 2 δ - 2 ^ w]`. -/
def cycWrap (w δ c : ℕ) : ℕ := c + 2 * δ - 2 ^ w

/-- The two interval functions of the decomposition sum to the cyclic window indicator. -/
theorem cycWindow_sum {G : Type*} [AddCommGroup G] (β : G) {w δ c z : ℕ} (hc : c < 2 ^ w)
    (hz : z < 2 ^ w) (hδ : 2 * δ < 2 ^ w) :
    ((if c ≤ z ∧ z ≤ cycHi w δ c then β else 0) +
        if 0 ≤ z ∧ z ≤ cycWrap w δ c then (if 2 ^ w ≤ c + 2 * δ then β else 0) else 0) =
      if ((z : ZMod (2 ^ w)) - c).val ≤ 2 * δ then β else 0 := by
  have := cyclicWindow_iff (L := 2 * δ) hc hz hδ
  unfold cycHi cycWrap
  split_ifs <;> first | (exfalso; omega) | simp

variable (prg : List Bool → List Bool) (lam m w δ : ℕ)

/-- **`daROT1DOfDIF`** (preprocessing model). A dealer samples an input mask `r` (shared as
`rS`, `r - rS`), a hidden payload `β`, and a pad `s` (shared as `s`, `s - β`), and generates two
`DIF` key pairs for the cyclic window `[r - δ, r + δ] mod 2 ^ w`, split into the intervals
`[c, min (c + 2 δ) (2 ^ w - 1)]` and `[0, c + 2 δ - 2 ^ w]` with `c = (r - δ) mod 2 ^ w` (for
`r = 0` this is exactly `[2 ^ w - δ, 2 ^ w - 1] ∪ [0, δ]`). Online, the parties publish the masked
inputs `rS - x` and `(r - rS) + y`, evaluate their keys at `ẑ = r + y - x`, and output
`k_S = s - e_S` and `k_R = (s - β) + e_R`. The result records `(β, k_S, k_R)`; `β` is the dealer's
secret, given to neither party. -/
noncomputable def daROT1DOfDIF (x y : ℕ) :
    ProbComp (ZMod (2 ^ m) × ZMod (2 ^ m) × ZMod (2 ^ m)) := do
  let r ← ProbComp.uniform (ZMod (2 ^ w))
  let rS ← ProbComp.uniform (ZMod (2 ^ w))
  let β ← ProbComp.uniform (ZMod (2 ^ m))
  let s ← ProbComp.uniform (ZMod (2 ^ m))
  let c := (r - (δ : ZMod (2 ^ w))).val
  let κ ← difGenZMod prg lam m w (natBits w c) (natBits w (cycHi w δ c)) β
  let κ' ← difGenZMod prg lam m w (natBits w 0) (natBits w (cycWrap w δ c))
    (if 2 ^ w ≤ c + 2 * δ then β else 0)
  let z := natBits w ((rS - (x : ZMod (2 ^ w))) + ((r - rS) + (y : ZMod (2 ^ w)))).val
  let ev : DIFKey w (ZMod (2 ^ m)) → ZMod (2 ^ m) :=
    fun k => difEval prg (bitsToZModPow2 m) (bitsToZModPow2 m) lam m k z
  pure (β, s - (ev κ.1 + ev κ'.1), (s - β) + (ev κ.2 + ev κ'.2))

/-- **Exact correctness of `daROT1DOfDIF`** (via `difEval_add_eq_intervalFn`). Under the padding
guard `B + δ ≤ 2 ^ w` (inputs below `B`) and `2 δ < 2 ^ w`, every execution `(β, k_S, k_R)`
satisfies `k_R = k_S` on near inputs and `k_S - k_R = β` (the dealer's hidden uniform payload)
on far inputs. -/
theorem daROT1DOfDIF_correct {B x y : ℕ} (hB : B + δ ≤ 2 ^ w) (hδ : 2 * δ < 2 ^ w)
    (hx : x < B) (hy : y < B) {o : ZMod (2 ^ m) × ZMod (2 ^ m) × ZMod (2 ^ m)}
    (ho : o ∈ (ProbComp.eval (daROT1DOfDIF prg lam m w δ x y)).support) :
    (NatNear δ x y → o.2.2 = o.2.1) ∧ (¬ NatNear δ x y → o.2.1 - o.2.2 = o.1) := by
  simp only [daROT1DOfDIF, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
    PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at ho
  obtain ⟨r, -, rS, -, β, -, s, -, ⟨κ₀, κ₁⟩, hκ, ⟨κ₀', κ₁'⟩, hκ', rfl⟩ := ho
  rw [difGenZMod_eq] at hκ hκ'
  have hcl := ZMod.val_lt (r - (δ : ZMod (2 ^ w)))
  have hzl := ZMod.val_lt (rS - (x : ZMod (2 ^ w)) + (r - rS + (y : ZMod (2 ^ w))))
  have h1 := difEval_add_eq_intervalFn prg _ _ lam m w _ _ β hκ
    (natBits w (rS - (x : ZMod (2 ^ w)) + (r - rS + (y : ZMod (2 ^ w)))).val)
  have h2 := difEval_add_eq_intervalFn prg _ _ lam m w _ _ _ hκ'
    (natBits w (rS - (x : ZMod (2 ^ w)) + (r - rS + (y : ZMod (2 ^ w)))).val)
  rw [intervalFn_natBits hcl (by unfold cycHi; omega) hzl] at h1
  rw [intervalFn_natBits (by positivity) (by unfold cycWrap; omega) hzl] at h2
  have hwin : (((rS - (x : ZMod (2 ^ w)) + (r - rS + (y : ZMod (2 ^ w)))).val : ZMod (2 ^ w)) -
      ((r - (δ : ZMod (2 ^ w))).val : ZMod (2 ^ w))).val ≤ 2 * δ ↔ NatNear δ x y := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← shiftedWindow_iff_natNear hB hx hy]
    rw [show rS - (x : ZMod (2 ^ w)) + (r - rS + y) - (r - δ) = (y : ZMod (2 ^ w)) - x + δ by
      ring]
  have hsum := cycWindow_sum β hcl hzl hδ
  simp only [hwin] at hsum
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · simp only [hn, ↓reduceIte] at hsum
    linear_combination h1 + h2 + hsum
  · simp only [hn, ↓reduceIte] at hsum
    linear_combination -(h1 + h2 + hsum)

/-- The dealer's payload `β` is uniform under the whole execution law. -/
theorem daROT1DOfDIF_map_payload (x y : ℕ) :
    (ProbComp.eval (daROT1DOfDIF prg lam m w δ x y)).map Prod.fst =
      PMF.uniformOfFintype (ZMod (2 ^ m)) := by
  simp only [daROT1DOfDIF, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.map_bind, PMF.pure_map, PMF.bind_const]
  exact PMF.bind_pure _

/-- **Far collisions.** On far inputs the parties' keys collide with probability exactly
`2 ^ (-m)` (exactly when the hidden payload is `0`). -/
theorem daROT1DOfDIF_far_collision {B x y : ℕ} (hB : B + δ ≤ 2 ^ w) (hδ : 2 * δ < 2 ^ w)
    (hx : x < B) (hy : y < B) (hn : ¬ NatNear δ x y) :
    (ProbComp.eval (daROT1DOfDIF prg lam m w δ x y)).toOuterMeasure {o | o.2.2 = o.2.1} =
      (Fintype.card (ZMod (2 ^ m)) : ENNReal)⁻¹ := by
  set μ := ProbComp.eval (daROT1DOfDIF prg lam m w δ x y)
  have hset : {o | o.2.2 = o.2.1} ∩ μ.support = (Prod.fst ⁻¹' {0}) ∩ μ.support := by
    ext o
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun ⟨h, ho⟩ => ⟨?_, ho⟩, fun ⟨h, ho⟩ => ⟨?_, ho⟩⟩
    · rw [← (daROT1DOfDIF_correct prg lam m w δ hB hδ hx hy ho).2 hn, h, sub_self]
    · have := (daROT1DOfDIF_correct prg lam m w δ hB hδ hx hy ho).2 hn
      rw [h] at this
      exact (sub_eq_zero.mp this).symm
  rw [← PMF.toOuterMeasure_apply_inter_support, hset, PMF.toOuterMeasure_apply_inter_support,
    ← PMF.toOuterMeasure_map_apply, daROT1DOfDIF_map_payload,
    PMF.toOuterMeasure_uniformOfFintype]
  simp [Finset.filter_eq']

/-- **Key privacy** (via `dif_singleKey_indistinguishable`, itself the two-key lift of
`dcf_singleKey_indistinguishable`). For every mask `r` and payload `β`, each party's encoded key
of both window intervals is computationally indistinguishable from an ideal uniform DIF key word,
which depends on neither `r`, `β`, nor the inputs. -/
theorem daROT1DOfDIF_key_private (hG : PseudorandomGenerator prg (fun lam => 2 * lam + 2 * m + 2))
    (r : ZMod (2 ^ w)) (β : ZMod (2 ^ m)) (party : Bool) :
    ComputationallyIndistinguishable
        (fun lam => (ProbComp.eval (difGenZMod prg lam m w
          (natBits w (r - (δ : ZMod (2 ^ w))).val)
          (natBits w (cycHi w δ (r - (δ : ZMod (2 ^ w))).val)) β)).map
            fun p => encDIFKey w m (if party then p.2 else p.1))
        (fun lam => ProbComp.eval (uniformDIFKeyWord w m lam party)) ∧
      ComputationallyIndistinguishable
        (fun lam => (ProbComp.eval (difGenZMod prg lam m w (natBits w 0)
          (natBits w (cycWrap w δ (r - (δ : ZMod (2 ^ w))).val))
          (if 2 ^ w ≤ (r - (δ : ZMod (2 ^ w))).val + 2 * δ then β else 0))).map
            fun p => encDIFKey w m (if party then p.2 else p.1))
        (fun lam => ProbComp.eval (uniformDIFKeyWord w m lam party)) :=
  ⟨dif_singleKey_indistinguishable hG w party _ _ β,
    dif_singleKey_indistinguishable hG w party _ _ _⟩

/-- **Sublinear communication.** Each party's preprocessing consists of two DIF keys of exactly
`2 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1)` bits each, i.e. `O(w · (λ + m))` in total. -/
theorem daROT1DOfDIF_keyLength {a b a' b' : Fin w → Bool} {β β' : ZMod (2 ^ m)}
    {k₀ k₁ k₀' k₁' : DIFKey w (ZMod (2 ^ m))}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (difGenZMod prg lam m w a b β)).support)
    (hk' : (k₀', k₁') ∈ (ProbComp.eval (difGenZMod prg lam m w a' b' β')).support)
    (party : Bool) :
    (encDIFKey w m (if party then k₁ else k₀)).length +
        (encDIFKey w m (if party then k₁' else k₀')).length =
      4 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1) := by
  rw [difKey_bitLength_eq hk party, difKey_bitLength_eq hk' party]
  ring

/-- **Perfectly hiding online messages.** The sender's view `(rS, (r - rS) + y)` and the
receiver's view `(r - rS, rS - x)` of the masks and masked inputs are uniform pairs, for all
inputs. -/
theorem daROT1DOfDIF_masks_uniform (x y : ℕ) :
    ((PMF.uniformOfFintype (ZMod (2 ^ w))).bind fun r =>
        (PMF.uniformOfFintype (ZMod (2 ^ w))).map fun rS => (rS, r - rS + (y : ZMod (2 ^ w)))) =
      PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w)) ∧
    ((PMF.uniformOfFintype (ZMod (2 ^ w))).bind fun r =>
        (PMF.uniformOfFintype (ZMod (2 ^ w))).map fun rS => (r - rS, rS - (x : ZMod (2 ^ w)))) =
      PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w)) := by
  rw [uniform_bind_map_eq_prod, uniform_bind_map_eq_prod]
  constructor
  · exact PMF.uniformOfFintype_map_equiv
      { toFun := fun t => (t.2, t.1 - t.2 + (y : ZMod (2 ^ w)))
        invFun := fun t => (t.2 - y + t.1, t.1)
        left_inv := fun t => by simp
        right_inv := fun t => by simp }
  · exact PMF.uniformOfFintype_map_equiv
      { toFun := fun t => (t.1 - t.2, t.2 - (x : ZMod (2 ^ w)))
        invFun := fun t => (t.1 + (t.2 + x), t.2 + x)
        left_inv := fun t => by simp
        right_inv := fun t => by simp }

end DIF

/-! ## Section 8: Concrete non-vacuity witness -/

/-- The 1D `da-ROT` for `|x - t| ≤ 2` on `t ∈ Fin 8` over `G = ZMod 17`, from batched OT. -/
noncomputable abbrev witnessDaROT1D :=
  daROT1DOfBatchOT (ZMod 17) (fun (x : ℕ) (t : Fin 8) => NatNear 2 x t)

/-- **Non-vacuity witness** (`w = 4`, `2 ^ w = 16`, `B = 8`, `δ = 2`, `G = ZMod 17`): the padding
guard `B + δ = 10 ≤ 16` makes the modular band test exact, while the unpadded pair `x = 0`,
`y = 15` is a wraparound false match; the clamped intervals at `y = 0` and `y = 7` are `[0, 2]` and
`[5, 9]`; the 2D `L_∞` composition matches `(1, 1)` vs `(0, 0)` with equal keys and blinds
`(0, 5)` vs `(0, 0)` into a uniform key pair; the fuzzy PSI false-positive bound for
`nX = nY = 2` is `4 / 17 < 1`; and the DIF construction gives equal keys on the near pair
`(3, 4)` and colliding keys with probability `2 ^ (-m)` on the far pair `(0, 7)`. -/
theorem witness_daROT_w4_B8_delta2_G17 :
    (8 + 2 ≤ 2 ^ 4 ∧ ∀ x y, x < 8 → y < 8 → (ModBand 4 2 x y ↔ NatNear 2 x y)) ∧
    (ModBand 4 2 0 15 ∧ ¬ NatNear 2 0 15) ∧
    ((0 - 2 = 0 ∧ min (2 ^ 4 - 1) (0 + 2) = 2) ∧ (7 - 2 = 5 ∧ min (2 ^ 4 - 1) (7 + 2) = 9) ∧
      ∀ t, t < 2 ^ 4 → ((0 - 2 ≤ t ∧ t ≤ min (2 ^ 4 - 1) (0 + 2)) ↔ NatNear 2 t 0)) ∧
    (∀ ω ∈ ((daROTLinfOf1D witnessDaROT1D 2).exec ![1, 1] ![0, 0]).support,
      (daROTLinfOf1D witnessDaROT1D 2).keyR ω = (daROTLinfOf1D witnessDaROT1D 2).keyS ω) ∧
    (((daROTLinfOf1D witnessDaROT1D 2).exec ![0, 5] ![0, 0]).map
        (fun ω => ((daROTLinfOf1D witnessDaROT1D 2).keyS ω,
          (daROTLinfOf1D witnessDaROT1D 2).keyR ω)) =
      PMF.uniformOfFintype (ZMod 17 × ZMod 17)) ∧
    (∀ (xs : Fin 2 → ℕ) (ys : Fin 2 → Fin 8),
      (psiExec witnessDaROT1D xs ys).toOuterMeasure
          {ω | ∃ i j, ¬ NatNear 2 (xs i) (ys j) ∧
            witnessDaROT1D.keyS (ω i j) = witnessDaROT1D.keyR (ω i j)} < 1) ∧
    (∀ (prg : List Bool → List Bool) (lam m : ℕ) o,
      o ∈ (ProbComp.eval (daROT1DOfDIF prg lam m 4 2 3 4)).support → o.2.2 = o.2.1) ∧
    (∀ (prg : List Bool → List Bool) (lam m : ℕ),
      (ProbComp.eval (daROT1DOfDIF prg lam m 4 2 0 7)).toOuterMeasure {o | o.2.2 = o.2.1} =
        (Fintype.card (ZMod (2 ^ m)) : ENNReal)⁻¹) := by
  refine ⟨⟨by norm_num, fun x y hx hy => modBand_iff_natNear (by norm_num) hx hy⟩,
    ⟨by decide, by decide⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun t ht => mem_clampedInterval_iff ht⟩,
    fun ω hω => daROT_Linf_correct _ (by decide) hω,
    daROT_Linf_outOfRange_uniform _ ⟨1, by decide⟩, fun xs ys => ?_,
    fun prg lam m o ho => (daROT1DOfDIF_correct prg lam m 4 2 (B := 8) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ho).1 (by decide),
    fun prg lam m => daROT1DOfDIF_far_collision prg lam m 4 2 (B := 8) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  refine (fuzzyPSI_falsePositive_le witnessDaROT1D xs ys).trans_lt ?_
  rw [ZMod.card, ← div_eq_mul_inv, ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.DistanceAwareOT
