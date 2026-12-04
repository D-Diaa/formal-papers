module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Static Cell-Probe Protocols and Minimax Risk

Formalizes randomized static cell-probe protocols with four standard Borel seed components
(public seed, encoder-private coins, query-time seed, decoder-private coins), full-read
protocols, reader access classes (query-oblivious, query-independent branching, staged adaptive,
and unrestricted adaptive), worst-case and minimax risk functionals, and access-class nesting
comparisons.

## Main declarations

- Protocols & constructors: `InformationTheory.CellProbeProtocol`,
  `InformationTheory.FullReadProtocol`, `.ofProd`, `.det`, `.fixSeeds`, `.ulift`, `.const`,
  `InformationTheory.FullReadProtocol.toCellProbeProtocol`.
- Execution & access classes: `CellProbeProtocol.readPrefix`, `.transcript`, `.addressSeq`,
  `.reconstructAddr`, `.eval`, `FullReadProtocol.eval`, `InformationTheory.IsQueryOblivious`,
  `InformationTheory.IsQueryIndepBranching`, `InformationTheory.IsStagedAdaptive`.
- Risk & comparisons: `InformationTheory.sqLoss`, `.pairRisk`, `.worstCaseRisk`,
  `InformationTheory.cellProbeMinimaxRisk`, `InformationTheory.fullReadMinimaxRisk`,
  `InformationTheory.indepBranchingMinimaxRisk_le_oblivious`,
  `InformationTheory.adaptiveMinimaxRisk_le_indepBranching`,
  `InformationTheory.adaptiveMinimaxRisk_le_staged`,
  `InformationTheory.obliviousMinimaxRisk_le_fullRead`,
  `InformationTheory.cellProbeMinimaxRisk_sqLoss_lt_top`,
  `InformationTheory.fullReadMinimaxRisk_sqLoss_lt_top`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace InformationTheory

universe u₁ u₂ u₃ u₄ u v

section StandardBorelAux

private lemma measurable_eval_fin {w : ℕ} {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : (Fin w → α) × Fin w ↦ p.1 p.2) := by
  intro s hs
  have heq : (fun p : (Fin w → α) × Fin w ↦ p.1 p.2) ⁻¹' s =
      ⋃ i : Fin w, ((fun f : Fin w → α ↦ f i) ⁻¹' s) ×ˢ {i} := by
    ext ⟨f, j⟩
    simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨i, hi, hij⟩ ↦ hij ▸ hi⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦
    ((measurable_pi_apply i) hs).prod (measurableSet_singleton i)

private lemma measurable_snoc_fin {k : ℕ} {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : (Fin k → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (k + 1) → α)) := by
  refine .of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have heq : (fun p : (Fin k → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (k + 1) → α) (Fin.last k)) =
        Prod.snd := funext fun p ↦ by simp
    rw [heq]
    exact measurable_snd
  · have heq : (fun p : (Fin k → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (k + 1) → α) j.castSucc) =
        fun p ↦ p.1 j := funext fun p ↦ by simp
    rw [heq]
    exact (measurable_pi_apply j).comp measurable_fst

end StandardBorelAux

section ProtocolStructures

/-- A randomized static cell-probe protocol storing `w` cells in alphabet `α` for sources in `𝒳`,
performing `r` probes guided by queries in `𝒴`, and returning estimates in `𝒵`. The four random
seed components (`Ωpub`, `Ωenc`, `Ωq`, `Ωdec`) take values in standard Borel spaces with joint
probability measure `μΩ` independent of the inputs. -/
structure CellProbeProtocol
    (𝒳 : Type u₁) (𝒴 : Type u₂) (α : Type u₃) (𝒵 : Type u₄)
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
    (w r : ℕ) where
  /-- Public seed space shared by the encoder, reader, and decoder. -/
  Ωpub : Type u
  /-- Encoder-private coin space. -/
  Ωenc : Type u
  /-- Query-time seed space shared by the reader and decoder. -/
  Ωq : Type u
  /-- Decoder-private coin space. -/
  Ωdec : Type u
  /-- Measurable structure on `Ωpub`. -/
  [mPub : MeasurableSpace Ωpub]
  /-- Measurable structure on `Ωenc`. -/
  [mEnc : MeasurableSpace Ωenc]
  /-- Measurable structure on `Ωq`. -/
  [mQ : MeasurableSpace Ωq]
  /-- Measurable structure on `Ωdec`. -/
  [mDec : MeasurableSpace Ωdec]
  /-- Standard Borel structure on `Ωpub`. -/
  [sbPub : StandardBorelSpace Ωpub]
  /-- Standard Borel structure on `Ωenc`. -/
  [sbEnc : StandardBorelSpace Ωenc]
  /-- Standard Borel structure on `Ωq`. -/
  [sbQ : StandardBorelSpace Ωq]
  /-- Standard Borel structure on `Ωdec`. -/
  [sbDec : StandardBorelSpace Ωdec]
  /-- Joint probability distribution of `(ω_pub, ω_enc, ω_q, ω_dec)`. -/
  μΩ : Measure (Ωpub × Ωenc × Ωq × Ωdec)
  /-- Confirmation that `μΩ` is a probability measure. -/
  prob_μΩ : IsProbabilityMeasure μΩ
  /-- Jointly measurable encoder producing `w` stored cells before the query arrives. -/
  enc : Ωpub × Ωenc × 𝒳 → (Fin w → α)
  /-- Joint measurability of `enc`. -/
  measurable_enc : Measurable enc
  /-- Jointly measurable probe address rule at step `t : Fin r`. -/
  addr : (t : Fin r) → Ωpub × Ωq × 𝒴 × (Fin t → α) → Fin w
  /-- Joint measurability of `addr t` for every probe step `t`. -/
  measurable_addr : ∀ t : Fin r, Measurable (addr t)
  /-- Jointly measurable decoder mapping query, seeds, and returned transcript to `𝒵`. -/
  dec : Ωpub × Ωq × Ωdec × 𝒴 × (Fin r → α) → 𝒵
  /-- Joint measurability of `dec`. -/
  measurable_dec : Measurable dec

attribute [instance] CellProbeProtocol.mPub CellProbeProtocol.mEnc CellProbeProtocol.mQ
  CellProbeProtocol.mDec CellProbeProtocol.sbPub CellProbeProtocol.sbEnc CellProbeProtocol.sbQ
  CellProbeProtocol.sbDec CellProbeProtocol.prob_μΩ

/-- A randomized full-read protocol storing an `m`-symbol message in alphabet `α` before the query
arrives and passing the entire message to the decoder. -/
structure FullReadProtocol
    (𝒳 : Type u₁) (𝒴 : Type u₂) (α : Type u₃) (𝒵 : Type u₄)
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
    (m : ℕ) where
  /-- Public seed space shared by the encoder and decoder. -/
  Ωpub : Type u
  /-- Encoder-private coin space. -/
  Ωenc : Type u
  /-- Query-time seed space. -/
  Ωq : Type u
  /-- Decoder-private coin space. -/
  Ωdec : Type u
  /-- Measurable structure on `Ωpub`. -/
  [mPub : MeasurableSpace Ωpub]
  /-- Measurable structure on `Ωenc`. -/
  [mEnc : MeasurableSpace Ωenc]
  /-- Measurable structure on `Ωq`. -/
  [mQ : MeasurableSpace Ωq]
  /-- Measurable structure on `Ωdec`. -/
  [mDec : MeasurableSpace Ωdec]
  /-- Standard Borel structure on `Ωpub`. -/
  [sbPub : StandardBorelSpace Ωpub]
  /-- Standard Borel structure on `Ωenc`. -/
  [sbEnc : StandardBorelSpace Ωenc]
  /-- Standard Borel structure on `Ωq`. -/
  [sbQ : StandardBorelSpace Ωq]
  /-- Standard Borel structure on `Ωdec`. -/
  [sbDec : StandardBorelSpace Ωdec]
  /-- Joint probability distribution of `(ω_pub, ω_enc, ω_q, ω_dec)`. -/
  μΩ : Measure (Ωpub × Ωenc × Ωq × Ωdec)
  /-- Confirmation that `μΩ` is a probability measure. -/
  prob_μΩ : IsProbabilityMeasure μΩ
  /-- Jointly measurable encoder producing an `m`-symbol message. -/
  enc : Ωpub × Ωenc × 𝒳 → (Fin m → α)
  /-- Joint measurability of `enc`. -/
  measurable_enc : Measurable enc
  /-- Jointly measurable decoder mapping seeds, query, and message to `𝒵`. -/
  dec : Ωpub × Ωq × Ωdec × 𝒴 × (Fin m → α) → 𝒵
  /-- Joint measurability of `dec`. -/
  measurable_dec : Measurable dec

attribute [instance] FullReadProtocol.mPub FullReadProtocol.mEnc FullReadProtocol.mQ
  FullReadProtocol.mDec FullReadProtocol.sbPub FullReadProtocol.sbEnc FullReadProtocol.sbQ
  FullReadProtocol.sbDec FullReadProtocol.prob_μΩ

end ProtocolStructures

section Execution

variable {𝒳 : Type u₁} {𝒴 : Type u₂} {α : Type u₃} {𝒵 : Type u₄}
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
  {w r m : ℕ}

/-- Recursive execution of the first `k ≤ r` probes on stored record `z` with seeds `(ωpub, ωq)`
and query `y`. -/
def CellProbeProtocol.readPrefix (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (z : Fin w → α) (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y : 𝒴) :
    (k : ℕ) → k ≤ r → (Fin k → α)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := prot.readPrefix z ωpub ωq y k (Nat.le_of_succ_le hk)
    let a := prot.addr ⟨k, hk⟩ (ωpub, ωq, y, prev)
    Fin.snoc prev (z a)

@[simp]
theorem CellProbeProtocol.readPrefix_zero
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (z : Fin w → α) (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y : 𝒴) (h0 : 0 ≤ r) :
    prot.readPrefix z ωpub ωq y 0 h0 = Fin.elim0 := by rfl

/-- Definitional recursion step for `CellProbeProtocol.readPrefix`. -/
theorem CellProbeProtocol.readPrefix_succ
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (z : Fin w → α) (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y : 𝒴) (k : ℕ) (hk : k + 1 ≤ r) :
    prot.readPrefix z ωpub ωq y (k + 1) hk =
      Fin.snoc (prot.readPrefix z ωpub ωq y k (Nat.le_of_succ_le hk))
        (z (prot.addr ⟨k, hk⟩
          (ωpub, ωq, y, prot.readPrefix z ωpub ωq y k (Nat.le_of_succ_le hk)))) := by rfl

@[simp]
theorem CellProbeProtocol.readPrefix_castSucc
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (z : Fin w → α) (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y : 𝒴) (k : ℕ) (hk : k + 1 ≤ r)
    (i : Fin k) :
    prot.readPrefix z ωpub ωq y (k + 1) hk i.castSucc =
      prot.readPrefix z ωpub ωq y k (Nat.le_of_succ_le hk) i := by
  rw [CellProbeProtocol.readPrefix_succ, Fin.snoc_castSucc]

@[simp]
theorem CellProbeProtocol.readPrefix_last
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (z : Fin w → α) (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y : 𝒴) (k : ℕ) (hk : k + 1 ≤ r) :
    prot.readPrefix z ωpub ωq y (k + 1) hk (Fin.last k) =
      z (prot.addr ⟨k, hk⟩
        (ωpub, ωq, y, prot.readPrefix z ωpub ωq y k (Nat.le_of_succ_le hk))) := by
  rw [CellProbeProtocol.readPrefix_succ, Fin.snoc_last]

/-- Every prefix entry of `readPrefix` agrees with the corresponding shorter prefix. -/
theorem CellProbeProtocol.readPrefix_castLE
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (z : Fin w → α) (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y : 𝒴) :
    ∀ {k n : ℕ} (hkn : k ≤ n) (hn : n ≤ r) (i : Fin k),
      prot.readPrefix z ωpub ωq y n hn (Fin.castLE hkn i) =
        prot.readPrefix z ωpub ωq y k (hkn.trans hn) i
  | k, n, hkn, hn, i => by
    induction n with
    | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkn
      subst hk0
      exact Fin.elim0 i
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
      · simp
      · have hle : k ≤ n := Nat.lt_succ_iff.mp hlt
        have hcast : Fin.castLE hkn i = (Fin.castLE hle i).castSucc := rfl
        rw [hcast, prot.readPrefix_castSucc, ih hle (Nat.le_of_succ_le hn)]

/-- Joint measurability of `CellProbeProtocol.readPrefix` in `(z, ωpub, ωq, y)`. -/
theorem CellProbeProtocol.measurable_readPrefix
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (k : ℕ) (hk : k ≤ r) :
    Measurable (fun p : (Fin w → α) × prot.Ωpub × prot.Ωq × 𝒴 ↦
      prot.readPrefix p.1 p.2.1 p.2.2.1 p.2.2.2 k hk) := by
  induction k with
  | zero =>
    have h0 : (fun p : (Fin w → α) × prot.Ωpub × prot.Ωq × 𝒴 ↦
        prot.readPrefix p.1 p.2.1 p.2.2.1 p.2.2.2 0 hk) = fun _ ↦ Fin.elim0 := by
      funext p
      exact prot.readPrefix_zero p.1 p.2.1 p.2.2.1 p.2.2.2 hk
    rw [h0]
    exact measurable_const
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    have haddr : Measurable (fun p : (Fin w → α) × prot.Ωpub × prot.Ωq × 𝒴 ↦
        prot.addr ⟨k, hk⟩ (p.2.1, p.2.2.1, p.2.2.2,
          prot.readPrefix p.1 p.2.1 p.2.2.1 p.2.2.2 k (Nat.le_of_succ_le hk))) :=
      (prot.measurable_addr ⟨k, hk⟩).comp
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk hprev)))
    have hlast : Measurable (fun p : (Fin w → α) × prot.Ωpub × prot.Ωq × 𝒴 ↦
        p.1 (prot.addr ⟨k, hk⟩ (p.2.1, p.2.2.1, p.2.2.2,
          prot.readPrefix p.1 p.2.1 p.2.2.1 p.2.2.2 k (Nat.le_of_succ_le hk)))) :=
      measurable_eval_fin.comp (measurable_fst.prodMk haddr)
    have heq : (fun p : (Fin w → α) × prot.Ωpub × prot.Ωq × 𝒴 ↦
        prot.readPrefix p.1 p.2.1 p.2.2.1 p.2.2.2 (k + 1) hk) =
        fun p ↦ Fin.snoc (prot.readPrefix p.1 p.2.1 p.2.2.1 p.2.2.2 k (Nat.le_of_succ_le hk))
          (p.1 (prot.addr ⟨k, hk⟩ (p.2.1, p.2.2.1, p.2.2.2,
            prot.readPrefix p.1 p.2.1 p.2.2.1 p.2.2.2 k (Nat.le_of_succ_le hk)))) :=
      funext fun p ↦ prot.readPrefix_succ p.1 p.2.1 p.2.2.1 p.2.2.2 k hk
    rw [heq]
    exact measurable_snoc_fin.comp (hprev.prodMk hlast)

/-- The length-`r` returned transcript `T = (z₁, ..., zᵣ)` produced by running `prot` on `(x, y)`
with seeds `ω = (ω_pub, ω_enc, ω_q, ω_dec)`. -/
def CellProbeProtocol.transcript (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) (x : 𝒳) (y : 𝒴) : Fin r → α :=
  prot.readPrefix (prot.enc (ω.1, ω.2.1, x)) ω.1 ω.2.2.1 y r le_rfl

/-- Definitional unfolding of `CellProbeProtocol.transcript`. -/
theorem CellProbeProtocol.transcript_def
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) (x : 𝒳) (y : 𝒴) :
    prot.transcript ω x y =
      prot.readPrefix (prot.enc (ω.1, ω.2.1, x)) ω.1 ω.2.2.1 y r le_rfl := by rfl

/-- Joint measurability of `CellProbeProtocol.transcript` in `(ω, x, y)`. -/
theorem CellProbeProtocol.measurable_transcript_uncurry
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) :
    Measurable (fun p : (prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) × 𝒳 × 𝒴 ↦
      prot.transcript p.1 p.2.1 p.2.2) := by
  have henc : Measurable (fun p : (prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) × 𝒳 × 𝒴 ↦
      prot.enc (p.1.1, p.1.2.1, p.2.1)) :=
    prot.measurable_enc.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd)))
  have hpub : Measurable (fun p : (prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) × 𝒳 × 𝒴 ↦
      p.1.1) :=
    measurable_fst.comp measurable_fst
  have hq : Measurable (fun p : (prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) × 𝒳 × 𝒴 ↦
      p.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hy : Measurable (fun p : (prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) × 𝒳 × 𝒴 ↦
      p.2.2) :=
    measurable_snd.comp measurable_snd
  have heq : (fun p : (prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) × 𝒳 × 𝒴 ↦
      prot.transcript p.1 p.2.1 p.2.2) =
      fun p ↦ prot.readPrefix (prot.enc (p.1.1, p.1.2.1, p.2.1)) p.1.1 p.1.2.2.1 p.2.2 r le_rfl :=
    funext fun p ↦ prot.transcript_def p.1 p.2.1 p.2.2
  rw [heq]
  exact (prot.measurable_readPrefix r le_rfl).comp (henc.prodMk (hpub.prodMk (hq.prodMk hy)))

/-- Measurability of `CellProbeProtocol.transcript` in the seed tuple `ω` for fixed `(x, y)`. -/
theorem CellProbeProtocol.measurable_transcript
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (x : 𝒳) (y : 𝒴) : Measurable (fun ω ↦ prot.transcript ω x y) := by
  change Measurable (fun ω ↦
    (fun p : (prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) × 𝒳 × 𝒴 ↦
      prot.transcript p.1 p.2.1 p.2.2) (ω, x, y))
  exact prot.measurable_transcript_uncurry.comp (measurable_id.prodMk measurable_const)

/-- The sequence of cell addresses `aₜ` probed by `prot` on `(x, y)` under seeds `ω`. -/
def CellProbeProtocol.addressSeq (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) (x : 𝒳) (y : 𝒴) (t : Fin r) : Fin w :=
  prot.addr t (ω.1, ω.2.2.1, y,
    prot.readPrefix (prot.enc (ω.1, ω.2.1, x)) ω.1 ω.2.2.1 y t.1 t.2.le)

/-- Definitional unfolding of `CellProbeProtocol.addressSeq`. -/
theorem CellProbeProtocol.addressSeq_def
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) (x : 𝒳) (y : 𝒴) (t : Fin r) :
    prot.addressSeq ω x y t =
      prot.addr t (ω.1, ω.2.2.1, y,
        prot.readPrefix (prot.enc (ω.1, ω.2.1, x)) ω.1 ω.2.2.1 y t.1 t.2.le) := by rfl

/-- Each entry of `prot.transcript` equals the stored cell at the corresponding probed address. -/
theorem CellProbeProtocol.transcript_apply
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) (x : 𝒳) (y : 𝒴) (t : Fin r) :
    prot.transcript ω x y t = prot.enc (ω.1, ω.2.1, x) (prot.addressSeq ω x y t) := by
  rw [CellProbeProtocol.transcript_def, CellProbeProtocol.addressSeq_def]
  have hcast : t = Fin.castLE t.2 (Fin.last t.1) := by
    ext
    simp
  have hle : t.1 + 1 ≤ r := t.2
  have h1 : prot.readPrefix (prot.enc (ω.1, ω.2.1, x)) ω.1 ω.2.2.1 y r le_rfl t =
      prot.readPrefix (prot.enc (ω.1, ω.2.1, x)) ω.1 ω.2.2.1 y (t.1 + 1) hle (Fin.last t.1) := by
    calc prot.readPrefix (prot.enc (ω.1, ω.2.1, x)) ω.1 ω.2.2.1 y r le_rfl t
        = prot.readPrefix (prot.enc (ω.1, ω.2.1, x)) ω.1 ω.2.2.1 y r le_rfl
            (Fin.castLE hle (Fin.last t.1)) := by rw [← hcast]
      _ = prot.readPrefix (prot.enc (ω.1, ω.2.1, x)) ω.1 ω.2.2.1 y (t.1 + 1) hle
            (Fin.last t.1) :=
          prot.readPrefix_castLE _ _ _ _ hle le_rfl (Fin.last t.1)
  rw [h1, prot.readPrefix_last]

/-- Reconstructs the `t`-th probed address from `(ω_pub, ω_q, y)` and a returned transcript
`T : Fin r → α`, without consulting the source record. -/
def CellProbeProtocol.reconstructAddr
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y : 𝒴) (T : Fin r → α) (t : Fin r) : Fin w :=
  prot.addr t (ωpub, ωq, y, fun i : Fin t.1 ↦ T (Fin.castLE t.2.le i))

/-- Definitional unfolding of `CellProbeProtocol.reconstructAddr`. -/
theorem CellProbeProtocol.reconstructAddr_def
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y : 𝒴) (T : Fin r → α) (t : Fin r) :
    prot.reconstructAddr ωpub ωq y T t =
      prot.addr t (ωpub, ωq, y, fun i : Fin t.1 ↦ T (Fin.castLE t.2.le i)) := by rfl

/-- Evaluating `reconstructAddr` on the realized transcript recovers `addressSeq`. -/
@[simp]
theorem CellProbeProtocol.reconstructAddr_transcript
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) (x : 𝒳) (y : 𝒴) (t : Fin r) :
    prot.reconstructAddr ω.1 ω.2.2.1 y (prot.transcript ω x y) t = prot.addressSeq ω x y t := by
  rw [CellProbeProtocol.reconstructAddr_def, CellProbeProtocol.addressSeq_def]
  congr 1
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  ext i
  exact prot.readPrefix_castLE _ _ _ _ t.2.le le_rfl i

/-- Joint measurability of `CellProbeProtocol.reconstructAddr` at step `t`. -/
theorem CellProbeProtocol.measurable_reconstructAddr
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) (t : Fin r) :
    Measurable (fun p : prot.Ωpub × prot.Ωq × 𝒴 × (Fin r → α) ↦
      prot.reconstructAddr p.1 p.2.1 p.2.2.1 p.2.2.2 t) := by
  have hprefix : Measurable (fun T : Fin r → α ↦ fun i : Fin t.1 ↦ T (Fin.castLE t.2.le i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE t.2.le i)
  refine (prot.measurable_addr t).comp ?_
  exact measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (hprefix.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

/-- Output estimate `dec (ω_pub, ω_q, ω_dec, y, transcript ω x y)` of a cell-probe protocol
`prot` on source `x`, query `y`, and random seeds `ω`. -/
def CellProbeProtocol.eval (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) (x : 𝒳) (y : 𝒴) : 𝒵 :=
  prot.dec (ω.1, ω.2.2.1, ω.2.2.2, y, prot.transcript ω x y)

/-- Definitional unfolding of `CellProbeProtocol.eval`. -/
theorem CellProbeProtocol.eval_def (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) (x : 𝒳) (y : 𝒴) :
    prot.eval ω x y = prot.dec (ω.1, ω.2.2.1, ω.2.2.2, y, prot.transcript ω x y) := by rfl

/-- Joint measurability of `CellProbeProtocol.eval` in `(ω, x, y)`. -/
theorem CellProbeProtocol.measurable_eval_uncurry
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) :
    Measurable (fun p : (prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) × 𝒳 × 𝒴 ↦
      prot.eval p.1 p.2.1 p.2.2) := by
  have heq : (fun p : (prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) × 𝒳 × 𝒴 ↦
      prot.eval p.1 p.2.1 p.2.2) =
      fun p ↦ prot.dec (p.1.1, p.1.2.2.1, p.1.2.2.2, p.2.2, prot.transcript p.1 p.2.1 p.2.2) :=
    funext fun p ↦ prot.eval_def p.1 p.2.1 p.2.2
  rw [heq]
  exact prot.measurable_dec.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
        ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
          ((measurable_snd.comp measurable_snd).prodMk prot.measurable_transcript_uncurry))))

/-- Measurability of `CellProbeProtocol.eval` in the seed tuple `ω` for fixed `(x, y)`. -/
theorem CellProbeProtocol.measurable_eval
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (x : 𝒳) (y : 𝒴) : Measurable (fun ω ↦ prot.eval ω x y) := by
  change Measurable (fun ω ↦
    (fun p : (prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) × 𝒳 × 𝒴 ↦
      prot.eval p.1 p.2.1 p.2.2) (ω, x, y))
  exact prot.measurable_eval_uncurry.comp (measurable_id.prodMk measurable_const)

/-- Output estimate `dec (ω_pub, ω_q, ω_dec, y, enc (ω_pub, ω_enc, x))` of a full-read protocol
`Φ` on source `x`, query `y`, and random seeds `ω`. -/
def FullReadProtocol.eval (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m)
    (ω : Φ.Ωpub × Φ.Ωenc × Φ.Ωq × Φ.Ωdec) (x : 𝒳) (y : 𝒴) : 𝒵 :=
  Φ.dec (ω.1, ω.2.2.1, ω.2.2.2, y, Φ.enc (ω.1, ω.2.1, x))

/-- Definitional unfolding of `FullReadProtocol.eval`. -/
theorem FullReadProtocol.eval_def (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m)
    (ω : Φ.Ωpub × Φ.Ωenc × Φ.Ωq × Φ.Ωdec) (x : 𝒳) (y : 𝒴) :
    Φ.eval ω x y = Φ.dec (ω.1, ω.2.2.1, ω.2.2.2, y, Φ.enc (ω.1, ω.2.1, x)) := by rfl

/-- Joint measurability of `FullReadProtocol.eval` in `(ω, x, y)`. -/
theorem FullReadProtocol.measurable_eval_uncurry
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m) :
    Measurable (fun p : (Φ.Ωpub × Φ.Ωenc × Φ.Ωq × Φ.Ωdec) × 𝒳 × 𝒴 ↦
      Φ.eval p.1 p.2.1 p.2.2) := by
  have henc : Measurable (fun p : (Φ.Ωpub × Φ.Ωenc × Φ.Ωq × Φ.Ωdec) × 𝒳 × 𝒴 ↦
      Φ.enc (p.1.1, p.1.2.1, p.2.1)) :=
    Φ.measurable_enc.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd)))
  have heq : (fun p : (Φ.Ωpub × Φ.Ωenc × Φ.Ωq × Φ.Ωdec) × 𝒳 × 𝒴 ↦
      Φ.eval p.1 p.2.1 p.2.2) =
      fun p ↦ Φ.dec (p.1.1, p.1.2.2.1, p.1.2.2.2, p.2.2, Φ.enc (p.1.1, p.1.2.1, p.2.1)) :=
    funext fun p ↦ Φ.eval_def p.1 p.2.1 p.2.2
  rw [heq]
  exact Φ.measurable_dec.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
        ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
          ((measurable_snd.comp measurable_snd).prodMk henc))))

/-- Measurability of `FullReadProtocol.eval` in the seed tuple `ω` for fixed `(x, y)`. -/
theorem FullReadProtocol.measurable_eval (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m)
    (x : 𝒳) (y : 𝒴) : Measurable (fun ω ↦ Φ.eval ω x y) := by
  change Measurable (fun ω ↦
    (fun p : (Φ.Ωpub × Φ.Ωenc × Φ.Ωq × Φ.Ωdec) × 𝒳 × 𝒴 ↦
      Φ.eval p.1 p.2.1 p.2.2) (ω, x, y))
  exact Φ.measurable_eval_uncurry.comp (measurable_id.prodMk measurable_const)

end Execution

section Constructors

variable {𝒳 : Type u₁} {𝒴 : Type u₂} {α : Type u₃} {𝒵 : Type u₄}
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
  {w r m : ℕ}

/-- Constructs a `CellProbeProtocol` from four independent standard Borel seed measures
`μpub`, `μenc`, `μq`, `μdec`. -/
abbrev CellProbeProtocol.ofProd {Ωpub Ωenc Ωq Ωdec : Type u}
    [MeasurableSpace Ωpub] [MeasurableSpace Ωenc] [MeasurableSpace Ωq] [MeasurableSpace Ωdec]
    [StandardBorelSpace Ωpub] [StandardBorelSpace Ωenc]
    [StandardBorelSpace Ωq] [StandardBorelSpace Ωdec]
    (μpub : Measure Ωpub) (μenc : Measure Ωenc) (μq : Measure Ωq) (μdec : Measure Ωdec)
    [IsProbabilityMeasure μpub] [IsProbabilityMeasure μenc]
    [IsProbabilityMeasure μq] [IsProbabilityMeasure μdec]
    (enc : Ωpub × Ωenc × 𝒳 → (Fin w → α)) (hEnc : Measurable enc)
    (addr : (t : Fin r) → Ωpub × Ωq × 𝒴 × (Fin t → α) → Fin w)
    (hAddr : ∀ t : Fin r, Measurable (addr t))
    (dec : Ωpub × Ωq × Ωdec × 𝒴 × (Fin r → α) → 𝒵) (hDec : Measurable dec) :
    CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r where
  Ωpub := Ωpub
  Ωenc := Ωenc
  Ωq := Ωq
  Ωdec := Ωdec
  μΩ := μpub.prod (μenc.prod (μq.prod μdec))
  prob_μΩ := inferInstance
  enc := enc
  measurable_enc := hEnc
  addr := addr
  measurable_addr := hAddr
  dec := dec
  measurable_dec := hDec

/-- Constructs a `FullReadProtocol` from four independent standard Borel seed measures
`μpub`, `μenc`, `μq`, `μdec`. -/
abbrev FullReadProtocol.ofProd {Ωpub Ωenc Ωq Ωdec : Type u}
    [MeasurableSpace Ωpub] [MeasurableSpace Ωenc] [MeasurableSpace Ωq] [MeasurableSpace Ωdec]
    [StandardBorelSpace Ωpub] [StandardBorelSpace Ωenc]
    [StandardBorelSpace Ωq] [StandardBorelSpace Ωdec]
    (μpub : Measure Ωpub) (μenc : Measure Ωenc) (μq : Measure Ωq) (μdec : Measure Ωdec)
    [IsProbabilityMeasure μpub] [IsProbabilityMeasure μenc]
    [IsProbabilityMeasure μq] [IsProbabilityMeasure μdec]
    (enc : Ωpub × Ωenc × 𝒳 → (Fin m → α)) (hEnc : Measurable enc)
    (dec : Ωpub × Ωq × Ωdec × 𝒴 × (Fin m → α) → 𝒵) (hDec : Measurable dec) :
    FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m where
  Ωpub := Ωpub
  Ωenc := Ωenc
  Ωq := Ωq
  Ωdec := Ωdec
  μΩ := μpub.prod (μenc.prod (μq.prod μdec))
  prob_μΩ := inferInstance
  enc := enc
  measurable_enc := hEnc
  dec := dec
  measurable_dec := hDec

/-- Deterministic static cell-probe protocol with trivial `PUnit` seeds and Dirac seed law. -/
abbrev CellProbeProtocol.det
    (enc : 𝒳 → (Fin w → α)) (hEnc : Measurable enc)
    (addr : (t : Fin r) → 𝒴 × (Fin t → α) → Fin w)
    (hAddr : ∀ t : Fin r, Measurable (addr t))
    (dec : 𝒴 × (Fin r → α) → 𝒵) (hDec : Measurable dec) :
    CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r :=
  let sb : StandardBorelSpace PUnit.{u + 1} := by
    let : TopologicalSpace PUnit.{u + 1} := ⊥
    have : DiscreteTopology PUnit.{u + 1} := ⟨rfl⟩
    infer_instance
  { Ωpub := PUnit.{u + 1}
    Ωenc := PUnit.{u + 1}
    Ωq := PUnit.{u + 1}
    Ωdec := PUnit.{u + 1}
    sbPub := sb
    sbEnc := sb
    sbQ := sb
    sbDec := sb
    μΩ := Measure.dirac (PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit)
    prob_μΩ := inferInstance
    enc := fun (_, _, x) ↦ enc x
    measurable_enc := hEnc.comp (measurable_snd.comp measurable_snd)
    addr := fun t (_, _, y, z) ↦ addr t (y, z)
    measurable_addr := fun t ↦ (hAddr t).comp (measurable_snd.comp measurable_snd)
    dec := fun (_, _, _, y, tr) ↦ dec (y, tr)
    measurable_dec := hDec.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)) }

/-- Deterministic full-read protocol with trivial `PUnit` seeds and Dirac seed law. -/
abbrev FullReadProtocol.det
    (enc : 𝒳 → (Fin m → α)) (hEnc : Measurable enc)
    (dec : 𝒴 × (Fin m → α) → 𝒵) (hDec : Measurable dec) :
    FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m :=
  let sb : StandardBorelSpace PUnit.{u + 1} := by
    let : TopologicalSpace PUnit.{u + 1} := ⊥
    have : DiscreteTopology PUnit.{u + 1} := ⟨rfl⟩
    infer_instance
  { Ωpub := PUnit.{u + 1}
    Ωenc := PUnit.{u + 1}
    Ωq := PUnit.{u + 1}
    Ωdec := PUnit.{u + 1}
    sbPub := sb
    sbEnc := sb
    sbQ := sb
    sbDec := sb
    μΩ := Measure.dirac (PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit)
    prob_μΩ := inferInstance
    enc := fun (_, _, x) ↦ enc x
    measurable_enc := hEnc.comp (measurable_snd.comp measurable_snd)
    dec := fun (_, _, _, y, msg) ↦ dec (y, msg)
    measurable_dec := hDec.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)) }

/-- Fixes all random seeds of `prot` at `ω = (ω_pub, ω_enc, ω_q, ω_dec)` to yield a
deterministic cell-probe protocol. -/
abbrev CellProbeProtocol.fixSeeds
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) :
    CellProbeProtocol.{u₁, u₂, u₃, u₄, v} 𝒳 𝒴 α 𝒵 w r :=
  CellProbeProtocol.det
    (fun x ↦ prot.enc (ω.1, ω.2.1, x))
    (prot.measurable_enc.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (fun t (y, z) ↦ prot.addr t (ω.1, ω.2.2.1, y, z))
    (fun t ↦ (prot.measurable_addr t).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (fun (y, tr) ↦ prot.dec (ω.1, ω.2.2.1, ω.2.2.2, y, tr))
    (prot.measurable_dec.comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))

/-- Fixing seeds at `ω` reproduces `prot.transcript ω x y`. -/
@[simp]
theorem CellProbeProtocol.transcript_fixSeeds
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec)
    (ω' : (prot.fixSeeds.{u₁, u₂, u₃, u₄, u, v} ω).Ωpub ×
      (prot.fixSeeds.{u₁, u₂, u₃, u₄, u, v} ω).Ωenc ×
      (prot.fixSeeds.{u₁, u₂, u₃, u₄, u, v} ω).Ωq ×
      (prot.fixSeeds.{u₁, u₂, u₃, u₄, u, v} ω).Ωdec)
    (x : 𝒳) (y : 𝒴) :
    (prot.fixSeeds.{u₁, u₂, u₃, u₄, u, v} ω).transcript ω' x y = prot.transcript ω x y := by
  rw [CellProbeProtocol.transcript_def, CellProbeProtocol.transcript_def]
  have hgen : ∀ (k : ℕ) (hk : k ≤ r),
      (prot.fixSeeds.{u₁, u₂, u₃, u₄, u, v} ω).readPrefix
        ((prot.fixSeeds.{u₁, u₂, u₃, u₄, u, v} ω).enc (ω'.1, ω'.2.1, x))
        ω'.1 ω'.2.2.1 y k hk =
        prot.readPrefix (prot.enc (ω.1, ω.2.1, x)) ω.1 ω.2.2.1 y k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [CellProbeProtocol.readPrefix_succ, CellProbeProtocol.readPrefix_succ,
        ih (Nat.le_of_succ_le hk)]
  exact hgen r le_rfl

/-- Fixing seeds at `ω` reproduces `prot.eval ω x y`. -/
@[simp]
theorem CellProbeProtocol.eval_fixSeeds
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec)
    (ω' : (prot.fixSeeds.{u₁, u₂, u₃, u₄, u, v} ω).Ωpub ×
      (prot.fixSeeds.{u₁, u₂, u₃, u₄, u, v} ω).Ωenc ×
      (prot.fixSeeds.{u₁, u₂, u₃, u₄, u, v} ω).Ωq ×
      (prot.fixSeeds.{u₁, u₂, u₃, u₄, u, v} ω).Ωdec)
    (x : 𝒳) (y : 𝒴) :
    (prot.fixSeeds.{u₁, u₂, u₃, u₄, u, v} ω).eval ω' x y = prot.eval ω x y := by
  rw [CellProbeProtocol.eval_def, CellProbeProtocol.eval_def,
    CellProbeProtocol.transcript_fixSeeds]

/-- Constant cell-probe protocol outputting a fixed estimate `z₀ : 𝒵` for every input when
`r ≤ w` and `α` is nonempty. -/
abbrev CellProbeProtocol.const [Nonempty α] (hrw : r ≤ w) (z₀ : 𝒵) :
    CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r :=
  CellProbeProtocol.det
    (fun _ _ ↦ Classical.arbitrary α) measurable_const
    (fun t _ ↦ ⟨t.1, lt_of_lt_of_le t.2 hrw⟩) (fun _ ↦ measurable_const)
    (fun _ ↦ z₀) measurable_const

/-- Evaluating the constant cell-probe protocol always yields `z₀`. -/
@[simp]
theorem CellProbeProtocol.eval_const [Nonempty α] (hrw : r ≤ w) (z₀ : 𝒵)
    (ω : (CellProbeProtocol.const.{u₁, u₂, u₃, u₄, u} (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) hrw z₀).Ωpub ×
      (CellProbeProtocol.const.{u₁, u₂, u₃, u₄, u} (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) hrw z₀).Ωenc ×
      (CellProbeProtocol.const.{u₁, u₂, u₃, u₄, u} (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) hrw z₀).Ωq ×
      (CellProbeProtocol.const.{u₁, u₂, u₃, u₄, u} (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) hrw z₀).Ωdec)
    (x : 𝒳) (y : 𝒴) :
    (CellProbeProtocol.const.{u₁, u₂, u₃, u₄, u} hrw z₀).eval ω x y = z₀ := by rfl

/-- Constant full-read protocol outputting a fixed estimate `z₀ : 𝒵` for every input when
`α` is nonempty. -/
abbrev FullReadProtocol.const [Nonempty α] (z₀ : 𝒵) :
    FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m :=
  FullReadProtocol.det
    (fun _ _ ↦ Classical.arbitrary α) measurable_const
    (fun _ ↦ z₀) measurable_const

/-- Evaluating the constant full-read protocol always yields `z₀`. -/
@[simp]
theorem FullReadProtocol.eval_const [Nonempty α] (z₀ : 𝒵)
    (ω : (FullReadProtocol.const.{u₁, u₂, u₃, u₄, u}
        (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) (m := m) z₀).Ωpub ×
      (FullReadProtocol.const.{u₁, u₂, u₃, u₄, u}
        (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) (m := m) z₀).Ωenc ×
      (FullReadProtocol.const.{u₁, u₂, u₃, u₄, u}
        (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) (m := m) z₀).Ωq ×
      (FullReadProtocol.const.{u₁, u₂, u₃, u₄, u}
        (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) (m := m) z₀).Ωdec)
    (x : 𝒳) (y : 𝒴) :
    (FullReadProtocol.const.{u₁, u₂, u₃, u₄, u} z₀).eval ω x y = z₀ := by rfl

/-- Universe-lifts the four standard Borel seed spaces of a `CellProbeProtocol` to
`Type (max u v)` while preserving the seed law and protocol execution. -/
abbrev CellProbeProtocol.ulift
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) :
    CellProbeProtocol.{u₁, u₂, u₃, u₄, max u v} 𝒳 𝒴 α 𝒵 w r :=
  let sb {Ω : Type u} [MeasurableSpace Ω] [hΩ : StandardBorelSpace Ω] :
      StandardBorelSpace (ULift.{v} Ω) := by
    obtain ⟨τ, hB, _⟩ := hΩ.polish
    let : TopologicalSpace Ω := τ; have : BorelSpace Ω := hB
    exact ⟨⟨inferInstance, inferInstance, Homeomorph.ulift.isClosedEmbedding.polishSpace⟩⟩
  let mup {Ω : Type u} [MeasurableSpace Ω] : Measurable (ULift.up : Ω → ULift.{v} Ω) :=
    fun _ hs ↦ hs
  let mdn {Ω : Type u} [MeasurableSpace Ω] : Measurable (ULift.down : ULift.{v} Ω → Ω) :=
    fun _ hs ↦ hs
  let e : (prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) →
      (ULift.{v} prot.Ωpub × ULift.{v} prot.Ωenc × ULift.{v} prot.Ωq × ULift.{v} prot.Ωdec) :=
    fun ω ↦ (ULift.up ω.1, ULift.up ω.2.1, ULift.up ω.2.2.1, ULift.up ω.2.2.2)
  have he : Measurable e :=
    (mup.comp measurable_fst).prodMk ((mup.comp (measurable_fst.comp measurable_snd)).prodMk
      ((mup.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        (mup.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  { Ωpub := ULift.{v} prot.Ωpub, Ωenc := ULift.{v} prot.Ωenc
    Ωq := ULift.{v} prot.Ωq, Ωdec := ULift.{v} prot.Ωdec
    sbPub := sb, sbEnc := sb, sbQ := sb, sbDec := sb
    μΩ := prot.μΩ.map e
    prob_μΩ := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
    enc := fun p ↦ prot.enc (p.1.down, p.2.1.down, p.2.2)
    measurable_enc := prot.measurable_enc.comp ((mdn.comp measurable_fst).prodMk
      ((mdn.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
    addr := fun t p ↦ prot.addr t (p.1.down, p.2.1.down, p.2.2.1, p.2.2.2)
    measurable_addr := fun t ↦ (prot.measurable_addr t).comp ((mdn.comp measurable_fst).prodMk
      ((mdn.comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    dec := fun p ↦ prot.dec (p.1.down, p.2.1.down, p.2.2.1.down, p.2.2.2.1, p.2.2.2.2)
    measurable_dec := prot.measurable_dec.comp ((mdn.comp measurable_fst).prodMk
      ((mdn.comp (measurable_fst.comp measurable_snd)).prodMk
        ((mdn.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
            (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))) }

/-- Universe-lifting preserves the realized transcript of `prot`. -/
@[simp]
theorem CellProbeProtocol.transcript_ulift
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) (x : 𝒳) (y : 𝒴) :
    (CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot).transcript
      (ULift.up ω.1, ULift.up ω.2.1, ULift.up ω.2.2.1, ULift.up ω.2.2.2) x y =
      prot.transcript ω x y := by
  rw [CellProbeProtocol.transcript_def, CellProbeProtocol.transcript_def]
  have hgen : ∀ (k : ℕ) (hk : k ≤ r),
      (CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot).readPrefix
        ((CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot).enc
          (ULift.up ω.1, ULift.up ω.2.1, x))
        (ULift.up ω.1) (ULift.up ω.2.2.1) y k hk =
        prot.readPrefix (prot.enc (ω.1, ω.2.1, x)) ω.1 ω.2.2.1 y k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [CellProbeProtocol.readPrefix_succ, CellProbeProtocol.readPrefix_succ,
        ih (Nat.le_of_succ_le hk)]
  exact hgen r le_rfl

/-- Universe-lifting preserves the output estimate of `prot`. -/
@[simp]
theorem CellProbeProtocol.eval_ulift
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) (x : 𝒳) (y : 𝒴) :
    (CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot).eval
      (ULift.up ω.1, ULift.up ω.2.1, ULift.up ω.2.2.1, ULift.up ω.2.2.2) x y =
      prot.eval ω x y := by
  rw [CellProbeProtocol.eval_def, CellProbeProtocol.eval_def, CellProbeProtocol.transcript_ulift]

/-- Universe-lifts the four standard Borel seed spaces of a `FullReadProtocol` to
`Type (max u v)`. -/
abbrev FullReadProtocol.ulift
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m) :
    FullReadProtocol.{u₁, u₂, u₃, u₄, max u v} 𝒳 𝒴 α 𝒵 m :=
  let sb {Ω : Type u} [MeasurableSpace Ω] [hΩ : StandardBorelSpace Ω] :
      StandardBorelSpace (ULift.{v} Ω) := by
    obtain ⟨τ, hB, _⟩ := hΩ.polish
    let : TopologicalSpace Ω := τ; have : BorelSpace Ω := hB
    exact ⟨⟨inferInstance, inferInstance, Homeomorph.ulift.isClosedEmbedding.polishSpace⟩⟩
  let mup {Ω : Type u} [MeasurableSpace Ω] : Measurable (ULift.up : Ω → ULift.{v} Ω) :=
    fun _ hs ↦ hs
  let mdn {Ω : Type u} [MeasurableSpace Ω] : Measurable (ULift.down : ULift.{v} Ω → Ω) :=
    fun _ hs ↦ hs
  let e : (Φ.Ωpub × Φ.Ωenc × Φ.Ωq × Φ.Ωdec) →
      (ULift.{v} Φ.Ωpub × ULift.{v} Φ.Ωenc × ULift.{v} Φ.Ωq × ULift.{v} Φ.Ωdec) :=
    fun ω ↦ (ULift.up ω.1, ULift.up ω.2.1, ULift.up ω.2.2.1, ULift.up ω.2.2.2)
  have he : Measurable e :=
    (mup.comp measurable_fst).prodMk ((mup.comp (measurable_fst.comp measurable_snd)).prodMk
      ((mup.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        (mup.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  { Ωpub := ULift.{v} Φ.Ωpub, Ωenc := ULift.{v} Φ.Ωenc
    Ωq := ULift.{v} Φ.Ωq, Ωdec := ULift.{v} Φ.Ωdec
    sbPub := sb, sbEnc := sb, sbQ := sb, sbDec := sb
    μΩ := Φ.μΩ.map e
    prob_μΩ := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
    enc := fun p ↦ Φ.enc (p.1.down, p.2.1.down, p.2.2)
    measurable_enc := Φ.measurable_enc.comp ((mdn.comp measurable_fst).prodMk
      ((mdn.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
    dec := fun p ↦ Φ.dec (p.1.down, p.2.1.down, p.2.2.1.down, p.2.2.2.1, p.2.2.2.2)
    measurable_dec := Φ.measurable_dec.comp ((mdn.comp measurable_fst).prodMk
      ((mdn.comp (measurable_fst.comp measurable_snd)).prodMk
        ((mdn.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
            (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))) }

/-- Universe-lifting preserves the output estimate of `Φ`. -/
@[simp]
theorem FullReadProtocol.eval_ulift (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m)
    (ω : Φ.Ωpub × Φ.Ωenc × Φ.Ωq × Φ.Ωdec) (x : 𝒳) (y : 𝒴) :
    (FullReadProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} Φ).eval
      (ULift.up ω.1, ULift.up ω.2.1, ULift.up ω.2.2.1, ULift.up ω.2.2.2) x y =
      Φ.eval ω x y := by rfl

/-- Embeds an `r`-cell full-read protocol into the first `r` cells of a `w`-cell array (`r ≤ w`),
reading cells `0, ..., r - 1` in fixed order. -/
abbrev FullReadProtocol.toCellProbeProtocol [Nonempty α]
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 r)
    (hrw : r ≤ w) : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r where
  Ωpub := Φ.Ωpub
  Ωenc := Φ.Ωenc
  Ωq := Φ.Ωq
  Ωdec := Φ.Ωdec
  μΩ := Φ.μΩ
  prob_μΩ := Φ.prob_μΩ
  enc := fun p i ↦
    if hi : i.1 < r then Φ.enc p ⟨i.1, hi⟩ else Classical.arbitrary α
  measurable_enc := by
    refine .of_eval fun i ↦ ?_
    by_cases hi : i.1 < r
    · simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply ⟨i.1, hi⟩).comp Φ.measurable_enc
    · simp only [hi, ↓reduceDIte]
      exact measurable_const
  addr := fun t _ ↦ ⟨t.1, lt_of_lt_of_le t.2 hrw⟩
  measurable_addr := fun _ ↦ measurable_const
  dec := Φ.dec
  measurable_dec := Φ.measurable_dec

/-- The embedded cell-probe protocol recovers the full-read message as its transcript. -/
@[simp]
theorem FullReadProtocol.transcript_toCellProbeProtocol [Nonempty α]
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 r) (hrw : r ≤ w)
    (ω : Φ.Ωpub × Φ.Ωenc × Φ.Ωq × Φ.Ωdec) (x : 𝒳) (y : 𝒴) :
    (Φ.toCellProbeProtocol hrw).transcript ω x y = Φ.enc (ω.1, ω.2.1, x) := by
  ext t
  rw [CellProbeProtocol.transcript_apply, CellProbeProtocol.addressSeq_def]
  change (if h : t.1 < r then Φ.enc (ω.1, ω.2.1, x) ⟨t.1, h⟩ else Classical.arbitrary α) =
    Φ.enc (ω.1, ω.2.1, x) t
  simp [t.isLt]

/-- The embedded cell-probe protocol produces the same output estimate as `Φ`. -/
@[simp]
theorem FullReadProtocol.eval_toCellProbeProtocol [Nonempty α]
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 r) (hrw : r ≤ w)
    (ω : Φ.Ωpub × Φ.Ωenc × Φ.Ωq × Φ.Ωdec) (x : 𝒳) (y : 𝒴) :
    (Φ.toCellProbeProtocol hrw).eval ω x y = Φ.eval ω x y := by
  rw [CellProbeProtocol.eval_def, FullReadProtocol.transcript_toCellProbeProtocol,
    FullReadProtocol.eval_def]

end Constructors

section AccessClasses

variable {𝒳 : Type u₁} {𝒴 : Type u₂} {α : Type u₃} {𝒵 : Type u₄}
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
  {w r : ℕ}

/-- A reader is **query-oblivious** if, for every fixed public seed and query-time seed, all probe
addresses are fixed independently of both the query `y` and previously returned cell values. -/
def IsQueryOblivious (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) : Prop :=
  ∀ (t : Fin r) (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y₁ y₂ : 𝒴) (z₁ z₂ : Fin t → α),
    prot.addr t (ωpub, ωq, y₁, z₁) = prot.addr t (ωpub, ωq, y₂, z₂)

/-- Definitional unfolding of `IsQueryOblivious`. -/
theorem isQueryOblivious_def (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) :
    IsQueryOblivious prot ↔
      ∀ (t : Fin r) (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y₁ y₂ : 𝒴) (z₁ z₂ : Fin t → α),
        prot.addr t (ωpub, ωq, y₁, z₁) = prot.addr t (ωpub, ωq, y₂, z₂) := by rfl

/-- A reader is **query-independent branching** if, for every fixed public seed and query-time
seed, each probe address depends only on previously returned cell values and not on the query `y`.
-/
def IsQueryIndepBranching (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) : Prop :=
  ∀ (t : Fin r) (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y₁ y₂ : 𝒴) (z : Fin t → α),
    prot.addr t (ωpub, ωq, y₁, z) = prot.addr t (ωpub, ωq, y₂, z)

/-- Definitional unfolding of `IsQueryIndepBranching`. -/
theorem isQueryIndepBranching_def (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) :
    IsQueryIndepBranching prot ↔
      ∀ (t : Fin r) (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y₁ y₂ : 𝒴) (z : Fin t → α),
        prot.addr t (ωpub, ωq, y₁, z) = prot.addr t (ωpub, ωq, y₂, z) := by rfl

/-- A reader is **`staged(J)`** (`1 ≤ J ≤ r`) if it partitions the `r` probes into `J` batches
with fixed boundaries `0 = t₀ < t₁ < ... < t_J = r` such that every address in batch `j` depends
only on `(ω_pub, ω_q, y)` and the bits returned by batches strictly before `j`. -/
def IsStagedAdaptive (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) (J : ℕ) : Prop :=
  1 ≤ J ∧ ∃ t : Fin (J + 1) → ℕ,
    t 0 = 0 ∧ t ⟨J, Nat.lt_succ_self J⟩ = r ∧ StrictMono t ∧
      ∀ (j : Fin J) (s : Fin r), t j.castSucc ≤ s.1 → s.1 < t j.succ →
        ∀ (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y : 𝒴) (z₁ z₂ : Fin s.1 → α),
          (∀ i : Fin s.1, i.1 < t j.castSucc → z₁ i = z₂ i) →
            prot.addr s (ωpub, ωq, y, z₁) = prot.addr s (ωpub, ωq, y, z₂)

/-- Definitional unfolding of `IsStagedAdaptive`. -/
theorem isStagedAdaptive_def (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (J : ℕ) :
    IsStagedAdaptive prot J ↔
      1 ≤ J ∧ ∃ t : Fin (J + 1) → ℕ,
        t 0 = 0 ∧ t ⟨J, Nat.lt_succ_self J⟩ = r ∧ StrictMono t ∧
          ∀ (j : Fin J) (s : Fin r), t j.castSucc ≤ s.1 → s.1 < t j.succ →
            ∀ (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y : 𝒴) (z₁ z₂ : Fin s.1 → α),
              (∀ i : Fin s.1, i.1 < t j.castSucc → z₁ i = z₂ i) →
                prot.addr s (ωpub, ωq, y, z₁) = prot.addr s (ωpub, ωq, y, z₂) := by rfl

/-- Every query-oblivious reader is query-independent branching. -/
theorem IsQueryOblivious.isQueryIndepBranching
    {prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r}
    (h : IsQueryOblivious prot) : IsQueryIndepBranching prot :=
  fun t ωpub ωq y₁ y₂ z ↦ h t ωpub ωq y₁ y₂ z z

/-- Characterization of `staged(1)` when `1 ≤ r`: addresses depend on `(ω_pub, ω_q, y)` and not on
any previously returned cell values (query-dependent nonadaptive reading). -/
theorem isStagedAdaptive_one_iff (hr : 1 ≤ r)
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) :
    IsStagedAdaptive prot 1 ↔
      ∀ (s : Fin r) (ωpub : prot.Ωpub) (ωq : prot.Ωq) (y : 𝒴) (z₁ z₂ : Fin s.1 → α),
        prot.addr s (ωpub, ωq, y, z₁) = prot.addr s (ωpub, ωq, y, z₂) := by
  constructor
  · rintro ⟨_, t, ht0, htr, -, hbatch⟩ s ωpub ωq y z₁ z₂
    have ht0_le : t (0 : Fin 1).castSucc ≤ s.1 := by
      change t 0 ≤ s.1
      rw [ht0]
      exact Nat.zero_le s.1
    have hs_lt : s.1 < t (0 : Fin 1).succ := by
      have hsucc : (0 : Fin 1).succ = ⟨1, Nat.lt_succ_self 1⟩ := rfl
      rw [hsucc, htr]
      exact s.isLt
    exact hbatch 0 s ht0_le hs_lt ωpub ωq y z₁ z₂ fun i hi ↦ by
      change i.1 < t 0 at hi
      rw [ht0] at hi
      omega
  · intro h
    refine ⟨le_rfl, fun i : Fin 2 ↦ if i.1 = 0 then 0 else r, rfl, rfl, ?_, ?_⟩
    · intro a b hab
      have ha : a.1 = 0 := by omega
      have hb : b.1 = 1 := by omega
      simpa only [ha, hb, ↓reduceIte, one_ne_zero] using Nat.succ_le_iff.mp hr
    · intro j s _ _ ωpub ωq y z₁ z₂ _
      exact h s ωpub ωq y z₁ z₂

/-- For `1 ≤ r`, every query-oblivious reader is `staged(1)`. -/
theorem IsQueryOblivious.isStagedAdaptive_one
    {prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r}
    (hr : 1 ≤ r) (h : IsQueryOblivious prot) : IsStagedAdaptive prot 1 :=
  (isStagedAdaptive_one_iff hr prot).mpr fun s ωpub ωq y z₁ z₂ ↦ h s ωpub ωq y y z₁ z₂

/-- When `1 ≤ r`, every adaptive cell-probe reader is `staged(r)`. -/
theorem isStagedAdaptive_self (hr : 1 ≤ r)
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) :
    IsStagedAdaptive prot r := by
  refine ⟨hr, fun i ↦ i.1, rfl, rfl, fun _ _ h ↦ h, ?_⟩
  intro j s hle hlt ωpub ωq y z₁ z₂ hagree
  have hj : j.1 = s.1 := by
    change j.1 ≤ s.1 at hle
    change s.1 < j.1 + 1 at hlt
    omega
  congr 1
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  ext i
  exact hagree i (by change i.1 < j.1; omega)

/-- Every `staged(J)` protocol satisfies `1 ≤ J` and `J ≤ r`. -/
theorem IsStagedAdaptive.one_le_and_le
    {prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r} {J : ℕ}
    (h : IsStagedAdaptive prot J) : 1 ≤ J ∧ J ≤ r := by
  rcases h with ⟨h1, t, ht0, htr, hmono, -⟩
  refine ⟨h1, ?_⟩
  have hle : ∀ k : Fin (J + 1), k.1 ≤ t k := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      change (0 : ℕ) ≤ t 0
      rw [ht0]
    | succ k ih =>
      have hk1 : k < J + 1 := Nat.lt_of_succ_lt hk
      have hlt : t ⟨k, hk1⟩ < t ⟨k + 1, hk⟩ := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hih := ih hk1
      dsimp at hih ⊢
      omega
  simpa [htr] using hle ⟨J, Nat.lt_succ_self J⟩

/-- When `r = 0`, every cell-probe protocol returns the empty transcript `Fin.elim0`. -/
theorem transcript_eq_elim0_of_zero
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w 0)
    (ω : prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) (x : 𝒳) (y : 𝒴) :
    prot.transcript ω x y = Fin.elim0 := by rfl

/-- Every zero-probe protocol (`r = 0`) is trivially query-oblivious. -/
theorem isQueryOblivious_of_zero (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w 0) :
    IsQueryOblivious prot :=
  fun t ↦ Fin.elim0 t

/-- Every zero-probe protocol (`r = 0`) is trivially query-independent branching. -/
theorem isQueryIndepBranching_of_zero
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w 0) :
    IsQueryIndepBranching prot :=
  (isQueryOblivious_of_zero prot).isQueryIndepBranching

/-- The constant cell-probe protocol is query-oblivious. -/
theorem isQueryOblivious_const [Nonempty α] (hrw : r ≤ w) (z₀ : 𝒵) :
    IsQueryOblivious
      (CellProbeProtocol.const.{u₁, u₂, u₃, u₄, u} (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) hrw z₀) :=
  fun _ _ _ _ _ _ _ ↦ rfl

/-- The constant cell-probe protocol is query-independent branching. -/
theorem isQueryIndepBranching_const [Nonempty α] (hrw : r ≤ w) (z₀ : 𝒵) :
    IsQueryIndepBranching
      (CellProbeProtocol.const.{u₁, u₂, u₃, u₄, u} (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) hrw z₀) :=
  (isQueryOblivious_const.{u₁, u₂, u₃, u₄, u} hrw z₀).isQueryIndepBranching

/-- Embedding a full-read protocol via `toCellProbeProtocol` yields a query-oblivious reader. -/
theorem isQueryOblivious_toCellProbeProtocol [Nonempty α]
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 r) (hrw : r ≤ w) :
    IsQueryOblivious (Φ.toCellProbeProtocol hrw) :=
  fun _ _ _ _ _ _ _ ↦ rfl

/-- Universe-lifting preserves query-obliviousness. -/
theorem isQueryOblivious_ulift {prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r}
    (h : IsQueryOblivious prot) :
    IsQueryOblivious (CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot) :=
  fun t ωpub ωq y₁ y₂ z₁ z₂ ↦ h t ωpub.down ωq.down y₁ y₂ z₁ z₂

/-- Universe-lifting preserves query-independent branching. -/
theorem isQueryIndepBranching_ulift {prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r}
    (h : IsQueryIndepBranching prot) :
    IsQueryIndepBranching (CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot) :=
  fun t ωpub ωq y₁ y₂ z ↦ h t ωpub.down ωq.down y₁ y₂ z

/-- Universe-lifting preserves `staged(J)` adaptivity. -/
theorem isStagedAdaptive_ulift {prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r}
    {J : ℕ} (h : IsStagedAdaptive prot J) :
    IsStagedAdaptive (CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot) J := by
  rcases h with ⟨h1, t, ht0, htr, hmono, hbatch⟩
  exact ⟨h1, t, ht0, htr, hmono, fun j s hle hlt ωpub ωq y z₁ z₂ hagree ↦
    hbatch j s hle hlt ωpub.down ωq.down y z₁ z₂ hagree⟩

end AccessClasses

section SqLoss

variable {𝒳 : Type u₁} {𝒴 : Type u₂}

/-- Extended-nonnegative squared-error loss `(target x y - z) ^ 2` embedded in `ℝ≥0∞`. -/
def sqLoss (target : 𝒳 → 𝒴 → ℝ) (x : 𝒳) (y : 𝒴) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((target x y - z) ^ 2)

/-- Definitional unfolding of `sqLoss`. -/
theorem sqLoss_def (target : 𝒳 → 𝒴 → ℝ) (x : 𝒳) (y : 𝒴) (z : ℝ) :
    sqLoss target x y z = ENNReal.ofReal ((target x y - z) ^ 2) := by rfl

end SqLoss

section MinimaxRisk

variable {𝒳 : Type u₁} {𝒴 : Type u₂} {α : Type u₃} {𝒵 : Type u₄}
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
  {w r m : ℕ}

/-- Expected loss of cell-probe protocol `prot` on the fixed pair `(x, y)`. -/
def CellProbeProtocol.pairRisk (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) (x : 𝒳) (y : 𝒴) : ℝ≥0∞ :=
  ∫⁻ ω, loss x y (prot.eval ω x y) ∂prot.μΩ

/-- Definitional unfolding of `CellProbeProtocol.pairRisk`. -/
theorem CellProbeProtocol.pairRisk_def
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) (x : 𝒳) (y : 𝒴) :
    prot.pairRisk loss x y = ∫⁻ ω, loss x y (prot.eval ω x y) ∂prot.μΩ := by rfl

/-- Worst-case expected loss of cell-probe protocol `prot` over `(x, y) ∈ 𝒳 × 𝒴`. -/
def CellProbeProtocol.worstCaseRisk (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ x : 𝒳, ⨆ y : 𝒴, prot.pairRisk loss x y

/-- Definitional unfolding of `CellProbeProtocol.worstCaseRisk`. -/
theorem CellProbeProtocol.worstCaseRisk_def
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) :
    prot.worstCaseRisk loss = ⨆ x : 𝒳, ⨆ y : 𝒴, prot.pairRisk loss x y := by rfl

/-- Fixed-pair risk is bounded above by worst-case risk. -/
theorem CellProbeProtocol.pairRisk_le_worstCaseRisk
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) (x : 𝒳) (y : 𝒴) :
    prot.pairRisk loss x y ≤ prot.worstCaseRisk loss :=
  le_iSup_of_le x (le_iSup (fun y' ↦ prot.pairRisk loss x y') y)

/-- Pointwise bound on pair risks implies the same bound on worst-case risk. -/
theorem CellProbeProtocol.worstCaseRisk_le
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) {C : ℝ≥0∞} (hC : ∀ x y, prot.pairRisk loss x y ≤ C) :
    prot.worstCaseRisk loss ≤ C :=
  iSup_le fun x ↦ iSup_le fun y ↦ hC x y

/-- Minimax risk over cell-probe protocols satisfying access constraint `P`. -/
def cellProbeMinimaxRisk
    (P : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r → Prop)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) (_ : P prot),
    prot.worstCaseRisk loss

/-- Definitional unfolding of `cellProbeMinimaxRisk`. -/
theorem cellProbeMinimaxRisk_def
    (P : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r → Prop)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) :
    cellProbeMinimaxRisk P loss =
      ⨅ (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) (_ : P prot),
        prot.worstCaseRisk loss := by rfl

/-- Expected loss of full-read protocol `Φ` on the fixed pair `(x, y)`. -/
def FullReadProtocol.pairRisk (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) (x : 𝒳) (y : 𝒴) : ℝ≥0∞ :=
  ∫⁻ ω, loss x y (Φ.eval ω x y) ∂Φ.μΩ

/-- Definitional unfolding of `FullReadProtocol.pairRisk`. -/
theorem FullReadProtocol.pairRisk_def
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) (x : 𝒳) (y : 𝒴) :
    Φ.pairRisk loss x y = ∫⁻ ω, loss x y (Φ.eval ω x y) ∂Φ.μΩ := by rfl

/-- Worst-case expected loss of full-read protocol `Φ` over `(x, y) ∈ 𝒳 × 𝒴`. -/
def FullReadProtocol.worstCaseRisk (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ x : 𝒳, ⨆ y : 𝒴, Φ.pairRisk loss x y

/-- Definitional unfolding of `FullReadProtocol.worstCaseRisk`. -/
theorem FullReadProtocol.worstCaseRisk_def
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) :
    Φ.worstCaseRisk loss = ⨆ x : 𝒳, ⨆ y : 𝒴, Φ.pairRisk loss x y := by rfl

/-- Fixed-pair full-read risk is bounded above by worst-case risk. -/
theorem FullReadProtocol.pairRisk_le_worstCaseRisk
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) (x : 𝒳) (y : 𝒴) :
    Φ.pairRisk loss x y ≤ Φ.worstCaseRisk loss :=
  le_iSup_of_le x (le_iSup (fun y' ↦ Φ.pairRisk loss x y') y)

/-- Pointwise bound on full-read pair risks implies the same bound on worst-case risk. -/
theorem FullReadProtocol.worstCaseRisk_le
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) {C : ℝ≥0∞} (hC : ∀ x y, Φ.pairRisk loss x y ≤ C) :
    Φ.worstCaseRisk loss ≤ C :=
  iSup_le fun x ↦ iSup_le fun y ↦ hC x y

end MinimaxRisk

section FullReadRiskDef

/-- Minimax risk over full-read `m`-cell protocols. -/
def fullReadMinimaxRisk (𝒳 : Type u₁) (𝒴 : Type u₂) (α : Type u₃) (𝒵 : Type u₄)
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
    (m : ℕ) (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m), Φ.worstCaseRisk loss

/-- Definitional unfolding of `fullReadMinimaxRisk`. -/
theorem fullReadMinimaxRisk_def (𝒳 : Type u₁) (𝒴 : Type u₂) (α : Type u₃) (𝒵 : Type u₄)
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
    (m : ℕ) (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) :
    fullReadMinimaxRisk.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m loss =
      ⨅ (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m), Φ.worstCaseRisk loss := by rfl

end FullReadRiskDef

section MinimaxRisk

variable {𝒳 : Type u₁} {𝒴 : Type u₂} {α : Type u₃} {𝒵 : Type u₄}
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
  {w r m : ℕ}

/-- Cell-probe minimax risk is bounded above by the worst-case risk of any admissible protocol. -/
theorem cellProbeMinimaxRisk_le
    {P : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r → Prop}
    {loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞}
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r) (hP : P prot) :
    cellProbeMinimaxRisk P loss ≤ prot.worstCaseRisk loss :=
  iInf₂_le prot hP

/-- Uniform lower bound on all `P`-admissible cell-probe protocols bounds minimax risk below. -/
theorem le_cellProbeMinimaxRisk
    {P : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r → Prop}
    {loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r,
      P prot → C ≤ prot.worstCaseRisk loss) :
    C ≤ cellProbeMinimaxRisk P loss :=
  le_iInf₂ hC

/-- Full-read minimax risk is bounded above by the worst-case risk of any `m`-cell full-read
protocol. -/
theorem fullReadMinimaxRisk_le {loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞}
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m) :
    fullReadMinimaxRisk.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m loss ≤ Φ.worstCaseRisk loss :=
  iInf_le _ Φ

/-- Uniform lower bound on all `m`-cell full-read protocols bounds full-read minimax risk below. -/
theorem le_fullReadMinimaxRisk {loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m, C ≤ Φ.worstCaseRisk loss) :
    C ≤ fullReadMinimaxRisk.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m loss :=
  le_iInf hC

/-- Universe-lifting preserves fixed-pair cell-probe risk for measurable loss functions. -/
@[simp]
theorem CellProbeProtocol.pairRisk_ulift
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) (x : 𝒳) (y : 𝒴) (hm : Measurable (loss x y)) :
    (CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot).pairRisk loss x y =
      prot.pairRisk loss x y := by
  let mup {Ω : Type u} [MeasurableSpace Ω] : Measurable (ULift.up : Ω → ULift.{v} Ω) :=
    fun _ hs ↦ hs
  let e : (prot.Ωpub × prot.Ωenc × prot.Ωq × prot.Ωdec) →
      (ULift.{v} prot.Ωpub × ULift.{v} prot.Ωenc × ULift.{v} prot.Ωq × ULift.{v} prot.Ωdec) :=
    fun ω ↦ (ULift.up ω.1, ULift.up ω.2.1, ULift.up ω.2.2.1, ULift.up ω.2.2.2)
  have he : Measurable e :=
    (mup.comp measurable_fst).prodMk ((mup.comp (measurable_fst.comp measurable_snd)).prodMk
      ((mup.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        (mup.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  rw [CellProbeProtocol.pairRisk_def, CellProbeProtocol.pairRisk_def]
  change ∫⁻ ω', (loss x y ∘ fun ω ↦
      (CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot).eval ω x y) ω'
      ∂(prot.μΩ.map e) =
    ∫⁻ ω, loss x y (prot.eval ω x y) ∂prot.μΩ
  rw [lintegral_map
    (hm.comp ((CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot).measurable_eval x y)) he]
  refine lintegral_congr fun ω ↦ ?_
  exact congrArg (loss x y) (CellProbeProtocol.eval_ulift prot ω x y)

/-- Universe-lifting preserves worst-case cell-probe risk. -/
theorem CellProbeProtocol.worstCaseRisk_ulift
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    {loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞} (hm : ∀ x y, Measurable (loss x y)) :
    (CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot).worstCaseRisk loss =
      prot.worstCaseRisk loss := by
  rw [CellProbeProtocol.worstCaseRisk_def, CellProbeProtocol.worstCaseRisk_def]
  exact iSup_congr fun x ↦ iSup_congr fun y ↦ prot.pairRisk_ulift loss x y (hm x y)

/-- A lower-universe protocol whose lift satisfies `P` upper-bounds higher-universe minimax risk.
-/
theorem cellProbeMinimaxRisk_le_of_ulift
    {P : CellProbeProtocol.{u₁, u₂, u₃, u₄, max u v} 𝒳 𝒴 α 𝒵 w r → Prop}
    {loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞} (hm : ∀ x y, Measurable (loss x y))
    (prot : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r)
    (hP : P (CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot)) :
    cellProbeMinimaxRisk.{u₁, u₂, u₃, u₄, max u v} P loss ≤ prot.worstCaseRisk loss :=
  (cellProbeMinimaxRisk_le (CellProbeProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} prot) hP).trans_eq
    (prot.worstCaseRisk_ulift hm)

/-- Universe-lifting preserves fixed-pair full-read risk for measurable loss functions. -/
@[simp]
theorem FullReadProtocol.pairRisk_ulift
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) (x : 𝒳) (y : 𝒴) (hm : Measurable (loss x y)) :
    (FullReadProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} Φ).pairRisk loss x y = Φ.pairRisk loss x y := by
  let mup {Ω : Type u} [MeasurableSpace Ω] : Measurable (ULift.up : Ω → ULift.{v} Ω) :=
    fun _ hs ↦ hs
  let e : (Φ.Ωpub × Φ.Ωenc × Φ.Ωq × Φ.Ωdec) →
      (ULift.{v} Φ.Ωpub × ULift.{v} Φ.Ωenc × ULift.{v} Φ.Ωq × ULift.{v} Φ.Ωdec) :=
    fun ω ↦ (ULift.up ω.1, ULift.up ω.2.1, ULift.up ω.2.2.1, ULift.up ω.2.2.2)
  have he : Measurable e :=
    (mup.comp measurable_fst).prodMk ((mup.comp (measurable_fst.comp measurable_snd)).prodMk
      ((mup.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        (mup.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  rw [FullReadProtocol.pairRisk_def, FullReadProtocol.pairRisk_def]
  change ∫⁻ ω', (loss x y ∘ fun ω ↦
      (FullReadProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} Φ).eval ω x y) ω'
      ∂(Φ.μΩ.map e) =
    ∫⁻ ω, loss x y (Φ.eval ω x y) ∂Φ.μΩ
  rw [lintegral_map
    (hm.comp ((FullReadProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} Φ).measurable_eval x y)) he]
  refine lintegral_congr fun ω ↦ ?_
  exact congrArg (loss x y) (FullReadProtocol.eval_ulift Φ ω x y)

/-- Universe-lifting preserves worst-case full-read risk. -/
theorem FullReadProtocol.worstCaseRisk_ulift
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m)
    {loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞} (hm : ∀ x y, Measurable (loss x y)) :
    (FullReadProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} Φ).worstCaseRisk loss =
      Φ.worstCaseRisk loss := by
  rw [FullReadProtocol.worstCaseRisk_def, FullReadProtocol.worstCaseRisk_def]
  refine iSup_congr fun x ↦ iSup_congr fun y ↦ ?_
  exact Φ.pairRisk_ulift loss x y (hm x y)

/-- A lower-universe full-read protocol upper-bounds higher-universe full-read minimax risk. -/
theorem fullReadMinimaxRisk_le_of_ulift
    {loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞} (hm : ∀ x y, Measurable (loss x y))
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 m) :
    fullReadMinimaxRisk.{u₁, u₂, u₃, u₄, max u v} 𝒳 𝒴 α 𝒵 m loss ≤ Φ.worstCaseRisk loss :=
  (fullReadMinimaxRisk_le (FullReadProtocol.ulift.{u₁, u₂, u₃, u₄, u, v} Φ)).trans_eq
    (Φ.worstCaseRisk_ulift hm)

/-- Embedding a full-read protocol preserves fixed-pair risk. -/
theorem FullReadProtocol.pairRisk_toCellProbeProtocol [Nonempty α]
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 r) (hrw : r ≤ w)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) (x : 𝒳) (y : 𝒴) :
    (Φ.toCellProbeProtocol hrw).pairRisk loss x y = Φ.pairRisk loss x y := by
  rw [CellProbeProtocol.pairRisk_def, FullReadProtocol.pairRisk_def]
  refine lintegral_congr fun ω ↦ ?_
  rw [FullReadProtocol.eval_toCellProbeProtocol]

/-- Embedding a full-read protocol preserves worst-case risk. -/
theorem FullReadProtocol.worstCaseRisk_toCellProbeProtocol [Nonempty α]
    (Φ : FullReadProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 r) (hrw : r ≤ w)
    (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) :
    (Φ.toCellProbeProtocol hrw).worstCaseRisk loss = Φ.worstCaseRisk loss := by
  rw [CellProbeProtocol.worstCaseRisk_def, FullReadProtocol.worstCaseRisk_def]
  refine iSup_congr fun x ↦ iSup_congr fun y ↦ ?_
  exact Φ.pairRisk_toCellProbeProtocol hrw loss x y

/-- Monotonicity of minimax risk: enlarging the admissible protocol class cannot increase
minimax risk. -/
theorem cellProbeMinimaxRisk_anti
    {P₁ P₂ : CellProbeProtocol.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 w r → Prop}
    (hsub : ∀ prot, P₁ prot → P₂ prot) (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) :
    cellProbeMinimaxRisk P₂ loss ≤ cellProbeMinimaxRisk P₁ loss :=
  le_iInf₂ fun prot hP₁ ↦ cellProbeMinimaxRisk_le prot (hsub prot hP₁)

end MinimaxRisk

section AccessRiskInclusions

/-- Query-independent branching minimax risk is at most query-oblivious minimax risk. -/
theorem indepBranchingMinimaxRisk_le_oblivious
    (𝒳 : Type u₁) (𝒴 : Type u₂) (α : Type u₃) (𝒵 : Type u₄)
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
    (w r : ℕ) (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) :
    @cellProbeMinimaxRisk.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 _ _ _ _ w r IsQueryIndepBranching loss ≤
      @cellProbeMinimaxRisk.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 _ _ _ _ w r IsQueryOblivious loss :=
  cellProbeMinimaxRisk_anti (fun _ h ↦ h.isQueryIndepBranching) loss

/-- Unrestricted query-adaptive minimax risk is at most query-independent branching minimax risk. -/
theorem adaptiveMinimaxRisk_le_indepBranching
    (𝒳 : Type u₁) (𝒴 : Type u₂) (α : Type u₃) (𝒵 : Type u₄)
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
    (w r : ℕ) (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) :
    @cellProbeMinimaxRisk.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 _ _ _ _ w r (fun _ ↦ True) loss ≤
      @cellProbeMinimaxRisk.{u₁, u₂, u₃, u₄, u}
        𝒳 𝒴 α 𝒵 _ _ _ _ w r IsQueryIndepBranching loss :=
  cellProbeMinimaxRisk_anti (fun _ _ ↦ trivial) loss

/-- Unrestricted query-adaptive minimax risk is at most `staged(J)` minimax risk for every `J`. -/
theorem adaptiveMinimaxRisk_le_staged
    (𝒳 : Type u₁) (𝒴 : Type u₂) (α : Type u₃) (𝒵 : Type u₄)
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
    (w r J : ℕ) (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) :
    @cellProbeMinimaxRisk.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 _ _ _ _ w r (fun _ ↦ True) loss ≤
      @cellProbeMinimaxRisk.{u₁, u₂, u₃, u₄, u}
        𝒳 𝒴 α 𝒵 _ _ _ _ w r (fun prot ↦ IsStagedAdaptive prot J) loss :=
  cellProbeMinimaxRisk_anti (fun _ _ ↦ trivial) loss

/-- Placing an `r`-cell full-read message in the first `r` cells of a `w`-cell array (`r ≤ w`)
shows query-oblivious minimax risk is at most `r`-cell full-read minimax risk. -/
theorem obliviousMinimaxRisk_le_fullRead
    (𝒳 : Type u₁) (𝒴 : Type u₂) (α : Type u₃) (𝒵 : Type u₄)
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] [MeasurableSpace 𝒵]
    [Nonempty α] {w r : ℕ} (hrw : r ≤ w) (loss : 𝒳 → 𝒴 → 𝒵 → ℝ≥0∞) :
    @cellProbeMinimaxRisk.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 _ _ _ _ w r IsQueryOblivious loss ≤
      fullReadMinimaxRisk.{u₁, u₂, u₃, u₄, u} 𝒳 𝒴 α 𝒵 r loss := by
  refine le_fullReadMinimaxRisk fun Φ ↦ ?_
  calc cellProbeMinimaxRisk.{u₁, u₂, u₃, u₄, u} IsQueryOblivious loss
      ≤ (Φ.toCellProbeProtocol hrw).worstCaseRisk loss :=
        cellProbeMinimaxRisk_le _ (isQueryOblivious_toCellProbeProtocol Φ hrw)
    _ = Φ.worstCaseRisk loss := Φ.worstCaseRisk_toCellProbeProtocol hrw loss

end AccessRiskInclusions

section SqLossRisk

variable {𝒳 : Type u₁} {𝒴 : Type u₂} {α : Type u₃}
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace α] {w r m : ℕ}

/-- Worst-case squared-error risk of the constant-zero protocol under a uniform target bound
`|target x y| ≤ C` is at most `ENNReal.ofReal (C ^ 2)`. -/
theorem CellProbeProtocol.worstCaseRisk_sqLoss_const_zero_le [Nonempty α]
    {hrw : r ≤ w} {target : 𝒳 → 𝒴 → ℝ} {C : ℝ} (ht : ∀ x y, |target x y| ≤ C) :
    (CellProbeProtocol.const.{u₁, u₂, u₃, 0, u}
        (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) hrw (0 : ℝ)).worstCaseRisk (sqLoss target) ≤
      ENNReal.ofReal (C ^ 2) := by
  let c := CellProbeProtocol.const.{u₁, u₂, u₃, 0, u} (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) hrw (0 : ℝ)
  refine c.worstCaseRisk_le _ fun x y ↦ ?_
  rw [CellProbeProtocol.pairRisk_def]
  have hle : ∀ ω, sqLoss target x y (c.eval ω x y) ≤ ENNReal.ofReal (C ^ 2) := fun ω ↦ by
    rw [show c.eval ω x y = 0 from CellProbeProtocol.eval_const hrw 0 ω x y, sqLoss_def, sub_zero]
    exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by
      rw [abs_of_nonneg ((abs_nonneg (target x y)).trans (ht x y))]; exact ht x y))
  exact (lintegral_mono hle).trans_eq (by simp)

/-- Minimax squared-error risk under constraint `P` is bounded by `ENNReal.ofReal (C ^ 2)`
whenever the constant-zero protocol satisfies `P` and `|target x y| ≤ C`. -/
theorem cellProbeMinimaxRisk_sqLoss_le_of_abs_le [Nonempty α] {hrw : r ≤ w}
    {P : CellProbeProtocol.{u₁, u₂, u₃, 0, u} 𝒳 𝒴 α ℝ w r → Prop}
    (hP : P (CellProbeProtocol.const.{u₁, u₂, u₃, 0, u} hrw 0))
    {target : 𝒳 → 𝒴 → ℝ} {C : ℝ} (ht : ∀ x y, |target x y| ≤ C) :
    cellProbeMinimaxRisk.{u₁, u₂, u₃, 0, u} P (sqLoss target) ≤ ENNReal.ofReal (C ^ 2) :=
  (cellProbeMinimaxRisk_le _ hP).trans
    (CellProbeProtocol.worstCaseRisk_sqLoss_const_zero_le.{u₁, u₂, u₃, u} ht)

/-- Under a uniform target bound `|target x y| ≤ C`, minimax squared-error risk is finite (`< ⊤`)
whenever the constant-zero protocol belongs to `P`. -/
theorem cellProbeMinimaxRisk_sqLoss_lt_top [Nonempty α] {hrw : r ≤ w}
    {P : CellProbeProtocol.{u₁, u₂, u₃, 0, u} 𝒳 𝒴 α ℝ w r → Prop}
    (hP : P (CellProbeProtocol.const.{u₁, u₂, u₃, 0, u} hrw 0))
    {target : 𝒳 → 𝒴 → ℝ} {C : ℝ} (ht : ∀ x y, |target x y| ≤ C) :
    cellProbeMinimaxRisk.{u₁, u₂, u₃, 0, u} P (sqLoss target) < ⊤ :=
  lt_of_le_of_lt (cellProbeMinimaxRisk_sqLoss_le_of_abs_le hP ht) ENNReal.ofReal_lt_top

/-- Under a uniform target bound `|target x y| ≤ C`, full-read minimax squared-error risk is
bounded by `ENNReal.ofReal (C ^ 2)`. -/
theorem fullReadMinimaxRisk_sqLoss_le_of_abs_le [Nonempty α]
    {target : 𝒳 → 𝒴 → ℝ} {C : ℝ} (ht : ∀ x y, |target x y| ≤ C) :
    fullReadMinimaxRisk.{u₁, u₂, u₃, 0, u} 𝒳 𝒴 α ℝ m (sqLoss target) ≤
      ENNReal.ofReal (C ^ 2) := by
  let c := FullReadProtocol.const.{u₁, u₂, u₃, 0, u} (𝒳 := 𝒳) (𝒴 := 𝒴) (α := α) (m := m) (0 : ℝ)
  refine (fullReadMinimaxRisk_le c).trans (c.worstCaseRisk_le _ fun x y ↦ ?_)
  rw [FullReadProtocol.pairRisk_def]
  have hle : ∀ ω, sqLoss target x y (c.eval ω x y) ≤ ENNReal.ofReal (C ^ 2) := fun ω ↦ by
    rw [show c.eval ω x y = 0 from FullReadProtocol.eval_const 0 ω x y, sqLoss_def, sub_zero]
    exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by
      rw [abs_of_nonneg ((abs_nonneg (target x y)).trans (ht x y))]; exact ht x y))
  exact (lintegral_mono hle).trans_eq (by simp)

/-- Under a uniform target bound `|target x y| ≤ C`, full-read minimax squared-error risk is
strictly less than `⊤`. -/
theorem fullReadMinimaxRisk_sqLoss_lt_top [Nonempty α]
    {target : 𝒳 → 𝒴 → ℝ} {C : ℝ} (ht : ∀ x y, |target x y| ≤ C) :
    fullReadMinimaxRisk.{u₁, u₂, u₃, 0, u} 𝒳 𝒴 α ℝ m (sqLoss target) < ⊤ :=
  lt_of_le_of_lt (fullReadMinimaxRisk_sqLoss_le_of_abs_le.{u₁, u₂, u₃, u} ht) ENNReal.ofReal_lt_top

end SqLossRisk

end InformationTheory
