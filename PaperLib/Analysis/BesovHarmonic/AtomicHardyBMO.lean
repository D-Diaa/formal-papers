module

public import PaperLib.Analysis.HarmonicAnalysis.AtomicHardy
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Log
import TauCeti.MeasureTheory.Integral.Average

/-!
# Atomic Hardy Banach Space and $\mathrm{BMO}$ Quotient Normed Space

This module constructs the Banach-space realization of the real-variable `(1, q)` atomic Hardy
space and the quotient normed space `BMO(E) / ℝ`, together with the clamping bound for `BMO`
and concrete non-degenerate witnesses on `(ℝ, volume)`:

1. **Banach real atomic Hardy space (`MeasureTheory.AtomicHardySpace`)**: establishes countable
   `ℓ¹`-series completeness (`MeasureTheory.memAtomicHardy_tsum_of_summable`) via Cantor pairing,
   realizes the `(1, q)` atomic Hardy space `H^{1, q}_at(E; F)` (`1 ≤ q ≤ ∞`, `F` a real Banach
   space) as a complete normed subspace of `Lp F 1 volume`, equips it with the contractive
   embedding `toLpCLM : AtomicHardySpace E F q →L[ℝ] Lp F 1 volume` and the atomic embedding
   `ofAtom`, and proves density of the finite `ℝ`-linear span of `(1, q)`-atoms
   (`dense_span_atoms`).
2. **Quotient normed space `BMO(E) / ℝ` (`MeasureTheory.BMOQuotient`)**: builds the real normed
   quotient `bmoSubmodule E ⧸ bmoConstSubmodule E` of `TauCeti.MemBMO` functions modulo
   vanishing `BMO` seminorm (almost-everywhere constants on proper spaces), with exact norm
   `‖BMOQuotient.mk hb‖ = (TauCeti.bmoSeminorm b volume).toReal`, equivalence characterization
   `BMOQuotient.mk_eq_mk_iff`, and the clamping inequality `bmoSeminorm_clamp_le`.
3. **Concrete witnesses on `(ℝ, volume)`**: exact unit norm and non-vanishing of the Haar atom
   in `AtomicHardySpace ℝ ℝ q`, strict inclusion `H^{1, 2}_at(ℝ) ⊊ L¹(ℝ)`, and the unbounded
   `BMO` witness `x ↦ Real.log |x|`.

## Main declarations

* `MeasureTheory.memAtomicHardy_tsum_of_summable`, `MeasureTheory.AtomicHardySpace`,
  `MeasureTheory.AtomicHardySpace.ext`, `MeasureTheory.AtomicHardySpace.toLp_injective`,
  `MeasureTheory.AtomicHardySpace.ofMem`, `MeasureTheory.AtomicHardySpace.coeFn_ofMem`,
  `MeasureTheory.AtomicHardySpace.ofAtom`, `MeasureTheory.AtomicHardySpace.coeFn_ofAtom`,
  `MeasureTheory.AtomicHardySpace.ofAtom_eq_ofMem`,
  `MeasureTheory.AtomicHardySpace.norm_def`, `MeasureTheory.AtomicHardySpace.ofReal_norm_eq`,
  `MeasureTheory.AtomicHardySpace.norm_ofMem`,
  `MeasureTheory.AtomicHardySpace.norm_ofAtom_le_one`,
  `MeasureTheory.AtomicHardySpace.norm_toLp_le`,
  `MeasureTheory.AtomicHardySpace.toLpCLM`, `MeasureTheory.AtomicHardySpace.toLpCLM_apply`,
  `MeasureTheory.AtomicHardySpace.norm_toLpCLM_le_one`,
  `MeasureTheory.AtomicHardySpace.completeSpace_atomicHardySpace`,
  `MeasureTheory.AtomicHardySpace.atomSpan`, `MeasureTheory.AtomicHardySpace.atomSpan_def`,
  `MeasureTheory.AtomicHardySpace.ofAtom_mem_atomSpan`,
  `MeasureTheory.AtomicHardySpace.dense_span_atoms`,
  `MeasureTheory.AtomicHardySpace.ext_of_ofAtom`.
* `MeasureTheory.bmoSubmodule`, `MeasureTheory.mem_bmoSubmodule_iff`,
  `MeasureTheory.bmoConstSubmodule`, `MeasureTheory.mem_bmoConstSubmodule_iff`,
  `MeasureTheory.mem_bmoConstSubmodule_iff_ae_const`, `MeasureTheory.BMOQuotient`,
  `MeasureTheory.BMOQuotient.mk`, `MeasureTheory.BMOQuotient.toQuot_mk`,
  `MeasureTheory.BMOQuotient.induction_on`, `MeasureTheory.BMOQuotient.norm_mk`,
  `MeasureTheory.BMOQuotient.mk_const`, `MeasureTheory.BMOQuotient.mk_congr_ae`,
  `MeasureTheory.BMOQuotient.mk_eq_zero_iff`, `MeasureTheory.BMOQuotient.mk_eq_mk_iff`,
  `MeasureTheory.bmoSeminorm_clamp_le`.
* `MeasureTheory.norm_ofAtom_realHaarAtom`, `MeasureTheory.ofAtom_realHaarAtom_ne_zero`,
  `MeasureTheory.indicator_Ioo_neg_one_one_toLp_not_mem_range_toLpCLM_real`,
  `MeasureTheory.memBMO_log_abs_real`, `MeasureTheory.not_memLp_top_log_abs_real`.
-/

public section

open Filter Finset Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Countable `ℓ¹`-Series Completeness and Banach Space `AtomicHardySpace` -/

section AtomicHardyCompleteness

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {q : ℝ≥0∞}

private lemma summable_abs_of_tsum_enorm_ne_top {lam : ℕ → ℝ} (h : ∑' k, ‖lam k‖ₑ ≠ ∞) :
    Summable fun k ↦ |lam k| := by
  have hnn : Summable fun k ↦ ‖lam k‖₊ :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa only [eNorm_eq_nnNorm] using h)
  simpa only [coe_nnNorm, Real.norm_eq_abs] using NNReal.summable_coe.2 hnn

private lemma exists_decomp_tsum_le_add {f : X → F} (hf : eAtomicHardyNorm μ q f < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (lam : ℕ → ℝ) (a : ℕ → X → F), IsAtomicHardyDecomp μ q f lam a ∧
      ∑' k, ‖lam k‖ₑ ≤ eAtomicHardyNorm μ q f + ε := by
  have hlt : eAtomicHardyNorm μ q f < eAtomicHardyNorm μ q f + ε :=
    ENNReal.lt_add_right hf.ne hε.ne'
  rw [eAtomicHardyNorm_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨lam, a, hdec, rfl⟩, hle⟩ := hlt
  exact ⟨lam, a, hdec, hle.le⟩

private lemma ennreal_le_of_forall_pos_add {a b : ℝ≥0∞} (hb : b ≠ ∞)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ → a ≤ b + ε) : a ≤ b := by
  by_contra hgt
  rw [not_le] at hgt
  rcases eq_or_ne a ∞ with rfl | ha
  · exact (ENNReal.add_lt_top.2 ⟨hb.lt_top, ENNReal.one_lt_top⟩).not_ge
      (h 1 one_pos ENNReal.one_ne_top)
  · have hpos : 0 < a - b := tsub_pos_of_lt hgt
    have hlt_sub : (a - b) / 2 < a - b :=
      ENNReal.half_lt_self hpos.ne' (tsub_le_self.trans_lt ha.lt_top).ne
    have hε0 : 0 < (a - b) / 2 := ENNReal.div_pos hpos.ne' ENNReal.ofNat_ne_top
    have hεtop : (a - b) / 2 ≠ ∞ :=
      ((hlt_sub.le.trans tsub_le_self).trans_lt ha.lt_top).ne
    have hle := h ((a - b) / 2) hε0 hεtop
    have hlt' : b + (a - b) / 2 < a :=
      (ENNReal.add_lt_add_left hb hlt_sub).trans_eq (add_tsub_cancel_of_le hgt.le)
    exact hlt'.not_ge hle

/-- Countable `ℓ¹`-series completeness of `MemAtomicHardy μ q` (`1 ≤ q`, `[CompleteSpace F]`):
if `∑' n, eAtomicHardyNorm μ q (f n) < ∞` and `g =ᵐ[μ] fun x ↦ ∑' n, f n x`, then
`MemAtomicHardy μ q g` with `eAtomicHardyNorm μ q g ≤ ∑' n, eAtomicHardyNorm μ q (f n)`. -/
theorem memAtomicHardy_tsum_of_summable [CompleteSpace F] (hq : 1 ≤ q) {f : ℕ → X → F}
    {g : X → F} (hsum : ∑' n, eAtomicHardyNorm μ q (f n) < ∞)
    (hg : g =ᵐ[μ] fun x ↦ ∑' n, f n x) :
    MemAtomicHardy μ q g ∧ eAtomicHardyNorm μ q g ≤ ∑' n, eAtomicHardyNorm μ q (f n) := by
  have hfn_lt : ∀ n, eAtomicHardyNorm μ q (f n) < ∞ := fun n ↦
    (le_tsum (fun k ↦ eAtomicHardyNorm μ q (f k)) n).trans_lt hsum
  have hbound : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ →
      MemAtomicHardy μ q g ∧
        eAtomicHardyNorm μ q g ≤ (∑' n, eAtomicHardyNorm μ q (f n)) + ε := by
    intro ε hε hε_top
    have hεn_pos : ∀ n : ℕ, 0 < ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦
      ENNReal.mul_pos hε.ne'
        (ENNReal.pow_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) _)
    have hchoice : ∀ n, ∃ (lam : ℕ → ℝ) (a : ℕ → X → F),
        IsAtomicHardyDecomp μ q (f n) lam a ∧
          ∑' k, ‖lam k‖ₑ ≤ eAtomicHardyNorm μ q (f n) + ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
      fun n ↦ exists_decomp_tsum_le_add (hfn_lt n) (hεn_pos n)
    choose lam a hdec hcost using hchoice
    let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
    let lam' : ℕ → ℝ := fun m ↦ lam (e.symm m).1 (e.symm m).2
    let a' : ℕ → X → F := fun m ↦ a (e.symm m).1 (e.symm m).2
    have htsum_eq : ∑' m, ‖lam' m‖ₑ = ∑' n, ∑' k, ‖lam n k‖ₑ := by
      rw [← e.tsum_eq (fun m ↦ ‖lam' m‖ₑ)]
      simpa only [lam', e.symm_apply_apply] using tsum_prod (f := fun n k ↦ ‖lam n k‖ₑ)
    have htsum_le : ∑' m, ‖lam' m‖ₑ ≤ (∑' n, eAtomicHardyNorm μ q (f n)) + ε := by
      rw [htsum_eq]
      calc ∑' n, ∑' k, ‖lam n k‖ₑ
          ≤ ∑' n, (eAtomicHardyNorm μ q (f n) + ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1)) :=
            _root_.tsum_le_tsum hcost
        _ = (∑' n, eAtomicHardyNorm μ q (f n)) + ∑' n, ε * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := tsum_add
        _ = (∑' n, eAtomicHardyNorm μ q (f n)) + ε := by
            congr 1
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one,
              ENNReal.one_sub_inv_two, inv_inv,
              ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    have htsum_ne_top : ∑' m, ‖lam' m‖ₑ ≠ ∞ :=
      (htsum_le.trans_lt (ENNReal.add_lt_top.2 ⟨hsum, hε_top.lt_top⟩)).ne
    have hlam'_sum : Summable fun m ↦ |lam' m| := summable_abs_of_tsum_enorm_ne_top htsum_ne_top
    have ha'_atom : ∀ m, IsBallHardyAtom μ q (a' m) := fun m ↦ (hdec _).2.1 _
    have htsum_eLp_ne_top : ∑' m, eLpNorm (fun x ↦ lam' m • a' m x) 1 μ ≠ ∞ := by
      refine ne_top_of_le_ne_top htsum_ne_top (_root_.tsum_le_tsum fun m ↦ ?_)
      rw [show (fun x ↦ lam' m • a' m x) = lam' m • a' m from rfl, eLpNorm_const_smul]
      exact mul_le_of_le_one_right zero_le ((ha'_atom m).eLpNorm_one_le hq)
    have hae_sum_m : ∀ᵐ x ∂μ, Summable fun m ↦ lam' m • a' m x := by
      filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl htsum_eLp_ne_top]
        with x hx using hx.of_norm
    have hae_all_f : ∀ᵐ x ∂μ, ∀ n, f n x = ∑' k, lam n k • a n k x :=
      ae_all_iff.2 fun n ↦ (hdec n).2.2
    have hae_all_sum : ∀ᵐ x ∂μ, ∀ n, Summable fun k ↦ lam n k • a n k x :=
      ae_all_iff.2 fun n ↦ (hdec n).summable_ae hq
    have hae_g : g =ᵐ[μ] fun x ↦ ∑' m, lam' m • a' m x := by
      filter_upwards [hg, hae_sum_m, hae_all_f, hae_all_sum] with x hgx hsm hf_eq hsk
      rw [hgx, ← e.tsum_eq (fun m ↦ lam' m • a' m x)]
      have hprod_sum : Summable (fun p : ℕ × ℕ ↦ lam p.1 p.2 • a p.1 p.2 x) := by
        simpa only [Function.comp_def, lam', a', e.symm_apply_apply] using
          (e.summable_iff (f := fun m ↦ lam' m • a' m x)).2 hsm
      have hprod_eq : (∑' p : ℕ × ℕ, lam p.1 p.2 • a p.1 p.2 x) =
          ∑' n, ∑' k, lam n k • a n k x := hprod_sum.tsum_prod' hsk
      simp only [lam', a', e.symm_apply_apply]
      rw [hprod_eq]
      exact tsum_congr hf_eq
    have hdec_g : IsAtomicHardyDecomp μ q g lam' a' := ⟨hlam'_sum, ha'_atom, hae_g⟩
    exact ⟨⟨lam', a', hdec_g⟩, hdec_g.eAtomicHardyNorm_le.trans htsum_le⟩
  exact ⟨(hbound 1 one_pos ENNReal.one_ne_top).1,
    ennreal_le_of_forall_pos_add hsum.ne fun ε hε hε_top ↦ (hbound ε hε hε_top).2⟩

end AtomicHardyCompleteness

section AtomicHardyBanach

/-- The real atomic Hardy Banach space `H^{1, q}_at(E; F)`, realized as the subspace of
`Lp F 1 (volume : Measure E)` whose representatives belong to `MemAtomicHardy volume q`, equipped
with the atomic norm `‖f‖ = (eAtomicHardyNorm volume q (f.toLp : E → F)).toReal`. -/
structure AtomicHardySpace (E F : Type*) [PseudoMetricSpace E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (q : ℝ≥0∞) where
  /-- The underlying `L¹` equivalence class. -/
  toLp : Lp F 1 (volume : Measure E)
  /-- Membership of the `L¹` representative in `MemAtomicHardy volume q`. -/
  mem : MemAtomicHardy (volume : Measure E) q (toLp : E → F)

namespace AtomicHardySpace

variable {E F : Type*} [PseudoMetricSpace E] [MeasureSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℝ≥0∞}

/-- Two elements of `AtomicHardySpace` are equal iff their underlying `L¹` classes agree. -/
@[ext]
theorem ext {f g : AtomicHardySpace E F q} (h : f.toLp = g.toLp) : f = g := by
  cases f; cases g; congr

/-- Injectivity of the forgetful map `toLp : AtomicHardySpace E F q → Lp F 1 volume`. -/
theorem toLp_injective : Function.Injective (toLp : AtomicHardySpace E F q → Lp F 1 volume) :=
  fun _ _ h ↦ ext h

/-- Embed a function `f ∈ MemAtomicHardy volume q` into `AtomicHardySpace E F q`. -/
noncomputable def ofMem [CompleteSpace F] [Fact (1 ≤ q)] {f : E → F}
    (hf : MemAtomicHardy (volume : Measure E) q f) : AtomicHardySpace E F q :=
  ⟨(memLp_one_iff_integrable.2 (hf.integrable Fact.out)).toLp f,
    hf.congr_ae (MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (hf.integrable Fact.out))).symm⟩

/-- Almost-everywhere representative of `ofMem hf`. -/
theorem coeFn_ofMem [CompleteSpace F] [Fact (1 ≤ q)] {f : E → F}
    (hf : MemAtomicHardy (volume : Measure E) q f) :
    ((ofMem hf).toLp : E → F) =ᵐ[volume] f :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (hf.integrable Fact.out))

/-- Embed a `(1, q)`-atom `a` into `AtomicHardySpace E F q`. -/
noncomputable def ofAtom {a : E → F} (ha : IsBallHardyAtom (volume : Measure E) q a) :
    AtomicHardySpace E F q :=
  ⟨(memLp_one_iff_integrable.2 ha.integrable).toLp a,
    ha.memAtomicHardy.congr_ae
      (MemLp.coeFn_toLp (memLp_one_iff_integrable.2 ha.integrable)).symm⟩

/-- Almost-everywhere representative of `ofAtom ha`. -/
theorem coeFn_ofAtom {a : E → F} (ha : IsBallHardyAtom (volume : Measure E) q a) :
    ((ofAtom ha).toLp : E → F) =ᵐ[volume] a :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.2 ha.integrable)

/-- Agreement between `ofAtom ha` and `ofMem ha.memAtomicHardy`. -/
theorem ofAtom_eq_ofMem [CompleteSpace F] [Fact (1 ≤ q)] {a : E → F}
    (ha : IsBallHardyAtom (volume : Measure E) q a) :
    ofAtom ha = ofMem ha.memAtomicHardy := by
  apply ext
  exact Lp.ext ((coeFn_ofAtom ha).trans (coeFn_ofMem ha.memAtomicHardy).symm)

noncomputable instance [Nonempty E] [IsLocallyFiniteMeasure (volume : Measure E)]
    [(volume : Measure E).IsOpenPosMeasure] : Zero (AtomicHardySpace E F q) :=
  ⟨⟨0, memAtomicHardy_zero.congr_ae (Lp.coeFn_zero F 1 volume).symm⟩⟩

noncomputable instance [CompleteSpace F] [Fact (1 ≤ q)] : Add (AtomicHardySpace E F q) :=
  ⟨fun f g ↦ ⟨f.toLp + g.toLp, (f.mem.add Fact.out g.mem).congr_ae (Lp.coeFn_add _ _).symm⟩⟩

noncomputable instance : Neg (AtomicHardySpace E F q) :=
  ⟨fun f ↦ ⟨-f.toLp, f.mem.neg.congr_ae (Lp.coeFn_neg _).symm⟩⟩

noncomputable instance [CompleteSpace F] [Fact (1 ≤ q)] : Sub (AtomicHardySpace E F q) :=
  ⟨fun f g ↦ ⟨f.toLp - g.toLp, (f.mem.sub Fact.out g.mem).congr_ae (Lp.coeFn_sub _ _).symm⟩⟩

noncomputable instance : SMul ℝ (AtomicHardySpace E F q) :=
  ⟨fun c f ↦ ⟨c • f.toLp, (f.mem.const_smul c).congr_ae (Lp.coeFn_smul c f.toLp).symm⟩⟩

/-- Underlying `L¹` class of `0 : AtomicHardySpace E F q`. -/
@[simp] theorem toLp_zero [Nonempty E] [IsLocallyFiniteMeasure (volume : Measure E)]
    [(volume : Measure E).IsOpenPosMeasure] : (0 : AtomicHardySpace E F q).toLp = 0 := rfl

/-- Underlying `L¹` class of `f + g`. -/
@[simp] theorem toLp_add [CompleteSpace F] [Fact (1 ≤ q)] (f g : AtomicHardySpace E F q) :
    (f + g).toLp = f.toLp + g.toLp := rfl

/-- Underlying `L¹` class of `-f`. -/
@[simp] theorem toLp_neg (f : AtomicHardySpace E F q) : (-f).toLp = -f.toLp := rfl

/-- Underlying `L¹` class of `f - g`. -/
@[simp] theorem toLp_sub [CompleteSpace F] [Fact (1 ≤ q)] (f g : AtomicHardySpace E F q) :
    (f - g).toLp = f.toLp - g.toLp := rfl

/-- Underlying `L¹` class of `c • f`. -/
@[simp] theorem toLp_smul (c : ℝ) (f : AtomicHardySpace E F q) :
    (c • f).toLp = c • f.toLp := rfl

noncomputable instance [Nonempty E] [IsLocallyFiniteMeasure (volume : Measure E)]
    [(volume : Measure E).IsOpenPosMeasure] [CompleteSpace F] [Fact (1 ≤ q)] :
    AddCommGroup (AtomicHardySpace E F q) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

noncomputable instance [Nonempty E] [IsLocallyFiniteMeasure (volume : Measure E)]
    [(volume : Measure E).IsOpenPosMeasure] [CompleteSpace F] [Fact (1 ≤ q)] :
    Module ℝ (AtomicHardySpace E F q) where
  one_smul f := ext (one_smul ℝ f.toLp)
  mul_smul a b f := ext (mul_smul a b f.toLp)
  smul_zero a := ext (smul_zero a)
  smul_add a f g := ext (smul_add a f.toLp g.toLp)
  add_smul a b f := ext (add_smul a b f.toLp)
  zero_smul f := ext (zero_smul ℝ f.toLp)

noncomputable instance : Norm (AtomicHardySpace E F q) :=
  ⟨fun f ↦ (eAtomicHardyNorm (volume : Measure E) q (f.toLp : E → F)).toReal⟩

/-- Definitional formula for the norm on `AtomicHardySpace E F q`. -/
theorem norm_def (f : AtomicHardySpace E F q) :
    ‖f‖ = (eAtomicHardyNorm (volume : Measure E) q (f.toLp : E → F)).toReal := rfl

/-- Conversion from `ENNReal.ofReal ‖f‖` to `eAtomicHardyNorm`. -/
theorem ofReal_norm_eq (f : AtomicHardySpace E F q) :
    ENNReal.ofReal ‖f‖ = eAtomicHardyNorm (volume : Measure E) q (f.toLp : E → F) :=
  ENNReal.ofReal_toReal (eAtomicHardyNorm_lt_top_iff_memAtomicHardy.2 f.mem).ne

/-- Norm formula on `ofMem hf`. -/
theorem norm_ofMem [CompleteSpace F] [Fact (1 ≤ q)] {f : E → F}
    (hf : MemAtomicHardy (volume : Measure E) q f) :
    ‖ofMem hf‖ = (eAtomicHardyNorm (volume : Measure E) q f).toReal := by
  rw [norm_def, eAtomicHardyNorm_congr_ae (coeFn_ofMem hf)]

/-- Every `(1, q)`-atom has `AtomicHardySpace` norm at most `1`. -/
theorem norm_ofAtom_le_one {a : E → F} (ha : IsBallHardyAtom (volume : Measure E) q a) :
    ‖ofAtom ha‖ ≤ 1 := by
  rw [norm_def, eAtomicHardyNorm_congr_ae (coeFn_ofAtom ha)]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top ha.eAtomicHardyNorm_le_one).trans_eq
    ENNReal.toReal_one

/-- Contractive `L¹` norm bound `‖f.toLp‖ ≤ ‖f‖`. -/
theorem norm_toLp_le [CompleteSpace F] [Fact (1 ≤ q)] (f : AtomicHardySpace E F q) :
    ‖f.toLp‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, norm_def]
  exact ENNReal.toReal_mono (eAtomicHardyNorm_lt_top_iff_memAtomicHardy.2 f.mem).ne
    (eLpNorm_one_le_eAtomicHardyNorm Fact.out _)

private lemma norm_add_le_aux [CompleteSpace F] [Fact (1 ≤ q)] (f g : AtomicHardySpace E F q) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [norm_def, norm_def, norm_def, toLp_add, eAtomicHardyNorm_congr_ae (Lp.coeFn_add _ _)]
  exact (ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨(eAtomicHardyNorm_lt_top_iff_memAtomicHardy.2 f.mem).ne,
      (eAtomicHardyNorm_lt_top_iff_memAtomicHardy.2 g.mem).ne⟩)
    (eAtomicHardyNorm_add_le Fact.out _ _)).trans_eq
    (ENNReal.toReal_add (eAtomicHardyNorm_lt_top_iff_memAtomicHardy.2 f.mem).ne
      (eAtomicHardyNorm_lt_top_iff_memAtomicHardy.2 g.mem).ne)

noncomputable instance [Nonempty E] [IsLocallyFiniteMeasure (volume : Measure E)]
    [(volume : Measure E).IsOpenPosMeasure] [CompleteSpace F] [Fact (1 ≤ q)] :
    NormedAddCommGroup (AtomicHardySpace E F q) where
  dist f g := ‖f - g‖
  dist_self f := by
    rw [sub_self, norm_def, toLp_zero, eAtomicHardyNorm_congr_ae (Lp.coeFn_zero F 1 volume),
      eAtomicHardyNorm_zero, ENNReal.toReal_zero]
  dist_comm f g := by
    have h : g - f = -(f - g) := (neg_sub f g).symm
    rw [h, norm_def, norm_def, toLp_neg, eAtomicHardyNorm_congr_ae (Lp.coeFn_neg _),
      eAtomicHardyNorm_neg]
  dist_triangle f g h := by
    have heq : f - h = (f - g) + (g - h) := by abel
    rw [heq]; exact norm_add_le_aux _ _
  dist_eq x y := by
    have h : -x + y = -(x - y) := by abel
    rw [h, norm_def, norm_def, toLp_neg, eAtomicHardyNorm_congr_ae (Lp.coeFn_neg _),
      eAtomicHardyNorm_neg]
  eq_of_dist_eq_zero := fun {f g} h0 ↦ by
    have hlp : ‖(f - g).toLp‖ ≤ 0 := h0 ▸ norm_toLp_le (f - g)
    have hz : (f - g).toLp = 0 := norm_eq_zero.1 (le_antisymm hlp (norm_nonneg _))
    rw [toLp_sub, sub_eq_zero] at hz
    exact ext hz

noncomputable instance [Nonempty E] [IsLocallyFiniteMeasure (volume : Measure E)]
    [(volume : Measure E).IsOpenPosMeasure] [CompleteSpace F] [Fact (1 ≤ q)] :
    NormedSpace ℝ (AtomicHardySpace E F q) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, toLp_smul, eAtomicHardyNorm_congr_ae (Lp.coeFn_smul c f.toLp),
      eAtomicHardyNorm_const_smul c _, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg c), Real.norm_eq_abs]

section BanachAPI

variable [Nonempty E] [IsLocallyFiniteMeasure (volume : Measure E)]
  [(volume : Measure E).IsOpenPosMeasure] [CompleteSpace F] [Fact (1 ≤ q)]

/-- Continuous linear inclusion `AtomicHardySpace E F q →L[ℝ] Lp F 1 volume` of norm `≤ 1`. -/
noncomputable def toLpCLM : AtomicHardySpace E F q →L[ℝ] Lp F 1 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := AtomicHardySpace.toLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      change ‖f.toLp‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact norm_toLp_le f)

/-- Evaluation of `toLpCLM` on `f : AtomicHardySpace E F q`. -/
@[simp] theorem toLpCLM_apply (f : AtomicHardySpace E F q) : toLpCLM f = f.toLp := by rfl

/-- The canonical embedding `toLpCLM : AtomicHardySpace E F q →L[ℝ] Lp F 1 volume` has operator
norm at most `1`. -/
theorem norm_toLpCLM_le_one : ‖(toLpCLM (E := E) (F := F) (q := q))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul, toLpCLM_apply] using norm_toLp_le f

private lemma toLp_finset_sum_ae {ι : Type*} (s : Finset ι) (f : ι → AtomicHardySpace E F q) :
    ((∑ k ∈ s, f k).toLp : E → F) =ᵐ[volume] fun x ↦ ∑ k ∈ s, ((f k).toLp : E → F) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, toLp_zero]
    exact Lp.coeFn_zero F 1 (volume : Measure E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, toLp_add]
    filter_upwards [Lp.coeFn_add (f a).toLp (∑ k ∈ s, f k).toLp, ih] with x h1 h2
    simp only [Pi.add_apply] at h1
    rw [h1, h2]

/-- Completeness of `AtomicHardySpace E F q` (Banach space structure). -/
theorem completeSpace_atomicHardySpace : CompleteSpace (AtomicHardySpace E F q) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun f hf ↦ ?_
  have hsum_en : (∑' n, eAtomicHardyNorm (volume : Measure E) q ((f n).toLp : E → F)) < ∞ := by
    have heq : (fun n ↦ eAtomicHardyNorm (volume : Measure E) q ((f n).toLp : E → F)) =
        fun n ↦ ENNReal.ofReal ‖f n‖ := funext fun n ↦ (ofReal_norm_eq (f n)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg (f n)) hf]
    exact ENNReal.ofReal_lt_top
  obtain ⟨hg_mem, _⟩ := memAtomicHardy_tsum_of_summable Fact.out hsum_en EventuallyEq.rfl
  let S : AtomicHardySpace E F q := ofMem hg_mem
  refine ⟨S, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun N ↦ ∑' n, ‖f (n + N)‖) atTop (𝓝 0) := by
    have h1 := hf.hasSum.tendsto_sum_nat.const_sub (∑' n, ‖f n‖)
    rw [sub_self] at h1
    refine h1.congr fun N ↦ ?_
    linarith [hf.sum_add_tsum_nat_add N]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 htail) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have htsum_ae : ∀ᵐ x ∂(volume : Measure E), Summable (fun n ↦ (f n).toLp x) :=
    (summable_norm_of_tsum_eLpNorm_ne_top le_rfl (ne_top_of_le_ne_top hsum_en.ne
      (tsum_le_tsum fun n ↦ eLpNorm_one_le_eAtomicHardyNorm Fact.out _))).mono
      fun _ hx ↦ hx.of_norm
  have hsub_ae : ((S - ∑ k ∈ Finset.range N, f k).toLp : E → F) =ᵐ[volume]
      fun x ↦ ∑' n, (f (n + N)).toLp x := by
    filter_upwards [Lp.coeFn_sub S.toLp (∑ k ∈ Finset.range N, f k).toLp, coeFn_ofMem hg_mem,
      toLp_finset_sum_ae (Finset.range N) f, htsum_ae] with x hsub hS hsum hsm
    change (S.toLp - (∑ k ∈ Finset.range N, f k).toLp : Lp F 1 volume) x = _
    rw [hsub, Pi.sub_apply, hS, hsum, ← hsm.sum_add_tsum_nat_add N]
    abel
  have htail_en :
      (∑' n, eAtomicHardyNorm (volume : Measure E) q ((f (n + N)).toLp : E → F)) < ∞ := by
    have heq : (fun n ↦ eAtomicHardyNorm (volume : Measure E) q ((f (n + N)).toLp : E → F)) =
        fun n ↦ ENNReal.ofReal ‖f (n + N)‖ :=
      funext fun n ↦ (ofReal_norm_eq (f (n + N))).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg _)
      ((summable_nat_add_iff N).2 hf)]
    exact ENNReal.ofReal_lt_top
  have hnorm_le : ‖S - ∑ k ∈ Finset.range N, f k‖ ≤ ∑' n, ‖f (n + N)‖ := by
    rw [norm_def, eAtomicHardyNorm_congr_ae hsub_ae]
    have hle := (memAtomicHardy_tsum_of_summable Fact.out htail_en EventuallyEq.rfl).2
    have heq : (∑' n, eAtomicHardyNorm (volume : Measure E) q ((f (n + N)).toLp : E → F)) =
        ENNReal.ofReal (∑' n, ‖f (n + N)‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg _)
        ((summable_nat_add_iff N).2 hf)]
      exact tsum_congr fun n ↦ (ofReal_norm_eq (f (n + N))).symm
    rw [heq] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ norm_nonneg _))
  rw [dist_comm, dist_eq_norm]
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n ↦ norm_nonneg _)] at hlt
  exact hnorm_le.trans_lt hlt

noncomputable instance : CompleteSpace (AtomicHardySpace E F q) :=
  completeSpace_atomicHardySpace

variable (E F q) in
/-- The `ℝ`-submodule of `AtomicHardySpace E F q` spanned by all `(1, q)`-atoms. -/
noncomputable def atomSpan : Submodule ℝ (AtomicHardySpace E F q) :=
  Submodule.span ℝ {g : AtomicHardySpace E F q |
    ∃ (a : E → F) (ha : IsBallHardyAtom (volume : Measure E) q a), g = ofAtom ha}

variable (E F q) in
/-- Definitional characterization of `atomSpan E F q` as the `ℝ`-linear span of `(1, q)`-atoms. -/
theorem atomSpan_def :
    atomSpan E F q = Submodule.span ℝ {g : AtomicHardySpace E F q |
      ∃ (a : E → F) (ha : IsBallHardyAtom (volume : Measure E) q a), g = ofAtom ha} := by rfl

/-- Every `(1, q)`-atom lies in `atomSpan E F q`. -/
theorem ofAtom_mem_atomSpan {a : E → F} (ha : IsBallHardyAtom (volume : Measure E) q a) :
    ofAtom ha ∈ atomSpan E F q :=
  Submodule.subset_span ⟨a, ha, rfl⟩

/-- Finite `ℝ`-linear combinations of `(1, q)`-atoms are dense in `AtomicHardySpace E F q`. -/
theorem dense_span_atoms : Dense (atomSpan E F q : Set (AtomicHardySpace E F q)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨lam, a, hdec⟩ := f.mem
  have htail : Tendsto (fun N ↦ ∑' k, |lam (k + N)|) atTop (𝓝 0) := by
    have h1 := hdec.1.hasSum.tendsto_sum_nat.const_sub (∑' k, |lam k|)
    rw [sub_self] at h1
    refine h1.congr fun N ↦ ?_
    linarith [hdec.1.sum_add_tsum_nat_add N]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htail) ε hε
  let g : AtomicHardySpace E F q := ∑ k ∈ Finset.range N, lam k • ofAtom (hdec.2.1 k)
  have hg_mem : g ∈ atomSpan E F q :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (ofAtom_mem_atomSpan (hdec.2.1 k))
  have hterm_ae : ∀ k, ((lam k • ofAtom (hdec.2.1 k)).toLp : E → F) =ᵐ[volume]
      fun x ↦ lam k • a k x := fun k ↦ by
    filter_upwards [Lp.coeFn_smul (lam k) (ofAtom (hdec.2.1 k)).toLp,
      coeFn_ofAtom (hdec.2.1 k)] with x h1 h2
    simp only [toLp_smul, Pi.smul_apply] at h1 ⊢
    rw [h1, h2]
  have hg_ae : (g.toLp : E → F) =ᵐ[volume] fun x ↦ ∑ k ∈ Finset.range N, lam k • a k x := by
    filter_upwards [toLp_finset_sum_ae (Finset.range N) (fun k ↦ lam k • ofAtom (hdec.2.1 k)),
      ae_all_iff.2 hterm_ae] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun k _ ↦ h2 k
  have hdiff_ae : ((f - g).toLp : E → F) =ᵐ[volume]
      fun x ↦ ∑' k, lam (k + N) • a (k + N) x := by
    filter_upwards [Lp.coeFn_sub f.toLp g.toLp, hdec.2.2, hg_ae,
      hdec.summable_ae Fact.out] with x hsub hfx hgx hsm
    change (f.toLp - g.toLp : Lp F 1 volume) x = _
    rw [hsub, Pi.sub_apply, hfx, hgx, ← hsm.sum_add_tsum_nat_add N]
    abel
  have hdec_tail : IsAtomicHardyDecomp (volume : Measure E) q ((f - g).toLp : E → F)
      (fun k ↦ lam (k + N)) (fun k ↦ a (k + N)) :=
    ⟨(summable_nat_add_iff N).2 hdec.1, fun k ↦ hdec.2.1 (k + N), hdiff_ae⟩
  have hdist : dist g f < ε := by
    rw [dist_comm, dist_eq_norm, norm_def]
    have hsum_en : (∑' k, ‖lam (k + N)‖ₑ) = ENNReal.ofReal (∑' k, |lam (k + N)|) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
        ((summable_nat_add_iff N).2 hdec.1)]
      exact tsum_congr fun k ↦ Real.eNorm_eq_ofReal_abs _
    have hle : (eAtomicHardyNorm (volume : Measure E) q ((f - g).toLp : E → F)).toReal ≤
        ∑' k, |lam (k + N)| := by
      have h1 := hdec_tail.eAtomicHardyNorm_le
      rw [hsum_en] at h1
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
        (ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ abs_nonneg _))
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hlt
    exact hle.trans_lt hlt
  exact ⟨g, hdist, hg_mem⟩

/-- Two continuous `ℝ`-linear maps out of `AtomicHardySpace E F q` agree if they agree on all
`(1, q)`-atoms. -/
theorem ext_of_ofAtom {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T₁ T₂ : AtomicHardySpace E F q →L[ℝ] G}
    (h : ∀ {a : E → F} (ha : IsBallHardyAtom (volume : Measure E) q a),
      T₁ (ofAtom ha) = T₂ (ofAtom ha)) : T₁ = T₂ := by
  have hspan : Set.EqOn T₁ T₂ (atomSpan E F q : Set (AtomicHardySpace E F q)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact h ha
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul c _ _ ih => simp [ih]
  exact DFunLike.coe_injective
    (Continuous.ext_on dense_span_atoms T₁.continuous T₂.continuous hspan)

end BanachAPI

end AtomicHardySpace

end AtomicHardyBanach

/-! ### 2. Quotient Normed Space `BMOQuotient E` (`BMO(E) / ℝ`) and Clamping Bound -/

section BMOQuotientDefs

/-- The `ℝ`-submodule of real-valued functions in `TauCeti.MemBMO · volume`. -/
noncomputable def bmoSubmodule (E : Type*) [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasureSpace E] : Submodule ℝ (E → ℝ) where
  carrier := {b | TauCeti.MemBMO b (volume : Measure E)}
  zero_mem' := TauCeti.memBMO_zero
  add_mem' hb₁ hb₂ := hb₁.add hb₂
  smul_mem' c _ hb := hb.const_smul c

/-- Membership characterization for `bmoSubmodule E`. -/
@[simp, grind =] theorem mem_bmoSubmodule_iff {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasureSpace E] {b : E → ℝ} :
    b ∈ bmoSubmodule E ↔ TauCeti.MemBMO b (volume : Measure E) := by rfl

/-- The `ℝ`-submodule of `bmoSubmodule E` consisting of functions with vanishing BMO seminorm. -/
noncomputable def bmoConstSubmodule (E : Type*) [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasureSpace E] : Submodule ℝ (bmoSubmodule E) where
  carrier := {b | TauCeti.bmoSeminorm b.1 (volume : Measure E) = 0}
  zero_mem' := TauCeti.bmoSeminorm_zero
  add_mem' {a b} ha hb := by
    change TauCeti.bmoSeminorm a.1 (volume : Measure E) = 0 at ha
    change TauCeti.bmoSeminorm b.1 (volume : Measure E) = 0 at hb
    change TauCeti.bmoSeminorm (a.1 + b.1) (volume : Measure E) = 0
    exact nonpos_iff_eq_zero.1 <|
      (TauCeti.bmoSeminorm_add_le
        (mem_bmoSubmodule_iff.1 a.2).locallyIntegrable.aestronglyMeasurable
        (mem_bmoSubmodule_iff.1 b.2).locallyIntegrable.aestronglyMeasurable).trans
        (by simp [ha, hb])
  smul_mem' c a ha := by
    change TauCeti.bmoSeminorm a.1 (volume : Measure E) = 0 at ha
    change TauCeti.bmoSeminorm (c • a.1) (volume : Measure E) = 0
    simp [TauCeti.bmoSeminorm_const_smul, ha]

/-- Membership characterization for `bmoConstSubmodule E`. -/
@[simp, grind =] theorem mem_bmoConstSubmodule_iff {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasureSpace E] {b : bmoSubmodule E} :
    b ∈ bmoConstSubmodule E ↔ TauCeti.bmoSeminorm b.1 (volume : Measure E) = 0 := by rfl

/-- On a proper space with a measure finite on compact sets, `bmoConstSubmodule E` consists
precisely of the almost-everywhere constant functions in `bmoSubmodule E`. -/
theorem mem_bmoConstSubmodule_iff_ae_const {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasureSpace E] [ProperSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {b : bmoSubmodule E} :
    b ∈ bmoConstSubmodule E ↔ ∃ c : ℝ, b.1 =ᵐ[volume] fun _ ↦ c := by
  exact TauCeti.bmoSeminorm_eq_zero_iff (mem_bmoSubmodule_iff.1 b.2).locallyIntegrable

/-- The quotient normed space `BMO(E) / ℝ` of locally integrable real-valued functions of bounded
mean oscillation modulo vanishing BMO seminorm (a.e. constant functions on proper spaces). -/
@[ext]
structure BMOQuotient (E : Type*) [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasureSpace E] where
  ofQuot ::
  /-- The underlying equivalence class in `bmoSubmodule E ⧸ bmoConstSubmodule E`. -/
  toQuot : bmoSubmodule E ⧸ bmoConstSubmodule E

end BMOQuotientDefs

namespace BMOQuotient

variable {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E] [MeasureSpace E]

/-- Canonical quotient projection from `b ∈ TauCeti.MemBMO · volume` into `BMOQuotient E`. -/
noncomputable def mk {b : E → ℝ} (hb : TauCeti.MemBMO b (volume : Measure E)) : BMOQuotient E :=
  ofQuot (Submodule.Quotient.mk ⟨b, mem_bmoSubmodule_iff.2 hb⟩)

/-- Underlying quotient class of `BMOQuotient.mk hb`. -/
@[simp] theorem toQuot_mk {b : E → ℝ} (hb : TauCeti.MemBMO b (volume : Measure E)) :
    (mk hb).toQuot = Submodule.Quotient.mk ⟨b, mem_bmoSubmodule_iff.2 hb⟩ := by rfl

/-- Induction principle for `BMOQuotient E` via representatives `b ∈ TauCeti.MemBMO · volume`. -/
theorem induction_on {P : BMOQuotient E → Prop}
    (h : ∀ {b : E → ℝ} (hb : TauCeti.MemBMO b (volume : Measure E)), P (mk hb)) :
    ∀ q : BMOQuotient E, P q := by
  rintro ⟨q⟩
  induction q using Quotient.inductionOn' with
  | h f => exact h (mem_bmoSubmodule_iff.1 f.2)

noncomputable instance : Zero (BMOQuotient E) := ⟨ofQuot 0⟩

noncomputable instance : Add (BMOQuotient E) := ⟨fun p q ↦ ofQuot (p.toQuot + q.toQuot)⟩

noncomputable instance : Neg (BMOQuotient E) := ⟨fun p ↦ ofQuot (-p.toQuot)⟩

noncomputable instance : Sub (BMOQuotient E) := ⟨fun p q ↦ ofQuot (p.toQuot - q.toQuot)⟩

noncomputable instance : SMul ℝ (BMOQuotient E) := ⟨fun c p ↦ ofQuot (c • p.toQuot)⟩

/-- Underlying quotient class of `0 : BMOQuotient E`. -/
@[simp] theorem toQuot_zero : (0 : BMOQuotient E).toQuot = 0 := rfl

/-- Underlying quotient class of `p + q`. -/
@[simp] theorem toQuot_add (p q : BMOQuotient E) : (p + q).toQuot = p.toQuot + q.toQuot := rfl

/-- Underlying quotient class of `-p`. -/
@[simp] theorem toQuot_neg (p : BMOQuotient E) : (-p).toQuot = -p.toQuot := rfl

/-- Underlying quotient class of `p - q`. -/
@[simp] theorem toQuot_sub (p q : BMOQuotient E) : (p - q).toQuot = p.toQuot - q.toQuot := rfl

/-- Underlying quotient class of `c • p`. -/
@[simp] theorem toQuot_smul (c : ℝ) (p : BMOQuotient E) : (c • p).toQuot = c • p.toQuot := rfl

noncomputable instance : AddCommGroup (BMOQuotient E) where
  add_assoc _ _ _ := BMOQuotient.ext (add_assoc _ _ _)
  zero_add _ := BMOQuotient.ext (zero_add _)
  add_zero _ := BMOQuotient.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := BMOQuotient.ext (neg_add_cancel _)
  add_comm _ _ := BMOQuotient.ext (add_comm _ _)
  sub_eq_add_neg _ _ := BMOQuotient.ext (sub_eq_add_neg _ _)

noncomputable instance : Module ℝ (BMOQuotient E) where
  one_smul _ := BMOQuotient.ext (one_smul ℝ _)
  mul_smul _ _ _ := BMOQuotient.ext (mul_smul _ _ _)
  smul_zero _ := BMOQuotient.ext (smul_zero _)
  smul_add _ _ _ := BMOQuotient.ext (smul_add _ _ _)
  add_smul _ _ _ := BMOQuotient.ext (add_smul _ _ _)
  zero_smul _ := BMOQuotient.ext (zero_smul ℝ _)

/-- The zero function maps to `0` in `BMOQuotient E`. -/
@[simp] theorem mk_zero : mk (E := E) TauCeti.memBMO_zero = 0 := by rfl

/-- Additivity of `BMOQuotient.mk`. -/
@[simp] theorem mk_add {b₁ b₂ : E → ℝ} (hb₁ : TauCeti.MemBMO b₁ volume)
    (hb₂ : TauCeti.MemBMO b₂ volume) : mk (hb₁.add hb₂) = mk hb₁ + mk hb₂ := by rfl

/-- Negation under `BMOQuotient.mk`. -/
@[simp] theorem mk_neg {b : E → ℝ} (hb : TauCeti.MemBMO b volume) : mk hb.neg = -mk hb := by rfl

/-- Subtraction under `BMOQuotient.mk`. -/
@[simp] theorem mk_sub {b₁ b₂ : E → ℝ} (hb₁ : TauCeti.MemBMO b₁ volume)
    (hb₂ : TauCeti.MemBMO b₂ volume) : mk (hb₁.sub hb₂) = mk hb₁ - mk hb₂ := by rfl

/-- Scalar multiplication under `BMOQuotient.mk`. -/
@[simp] theorem mk_smul (c : ℝ) {b : E → ℝ} (hb : TauCeti.MemBMO b volume) :
    mk (hb.const_smul c) = c • mk hb := by rfl

/-- Constants map to `0` in `BMOQuotient E`. -/
theorem mk_const [IsLocallyFiniteMeasure (volume : Measure E)] (c : ℝ) :
    mk (TauCeti.memBMO_const (X := E) (μ := volume) c) = 0 := by
  apply BMOQuotient.ext
  rw [toQuot_mk, toQuot_zero, Submodule.Quotient.mk_eq_zero, mem_bmoConstSubmodule_iff]
  exact TauCeti.bmoSeminorm_const c

/-- Almost-everywhere equal BMO functions define the same element of `BMOQuotient E`. -/
theorem mk_congr_ae {b₁ b₂ : E → ℝ} (hb₁ : TauCeti.MemBMO b₁ volume)
    (hb₂ : TauCeti.MemBMO b₂ volume) (h : b₁ =ᵐ[volume] b₂) : mk hb₁ = mk hb₂ := by
  apply BMOQuotient.ext
  rw [toQuot_mk, toQuot_mk, Submodule.Quotient.eq, mem_bmoConstSubmodule_iff, Submodule.coe_sub]
  have hsub : (b₁ - b₂) =ᵐ[volume] (0 : E → ℝ) := by
    filter_upwards [h] with x hx; simp [hx]
  rw [TauCeti.bmoSeminorm_congr_ae hsub, TauCeti.bmoSeminorm_zero]

/-- Kernel characterization of `BMOQuotient.mk`: `mk hb = 0` iff `b` is a.e. constant. -/
theorem mk_eq_zero_iff [ProperSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {b : E → ℝ} (hb : TauCeti.MemBMO b volume) :
    mk hb = 0 ↔ ∃ c : ℝ, b =ᵐ[volume] fun _ ↦ c := by
  rw [BMOQuotient.ext_iff, toQuot_mk, toQuot_zero, Submodule.Quotient.mk_eq_zero]
  exact mem_bmoConstSubmodule_iff_ae_const

/-- Equality characterization in `BMOQuotient E`: two classes coincide iff their representatives
differ by an almost-everywhere constant. -/
theorem mk_eq_mk_iff [ProperSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {b₁ b₂ : E → ℝ} (hb₁ : TauCeti.MemBMO b₁ volume) (hb₂ : TauCeti.MemBMO b₂ volume) :
    mk hb₁ = mk hb₂ ↔ ∃ c : ℝ, (fun x ↦ b₁ x - b₂ x) =ᵐ[volume] fun _ ↦ c := by
  rw [← sub_eq_zero, ← mk_sub, mk_eq_zero_iff]
  rfl

noncomputable instance : Norm (BMOQuotient E) :=
  ⟨fun q ↦ Quotient.liftOn' q.toQuot
    (fun f ↦ (TauCeti.bmoSeminorm f.1 (volume : Measure E)).toReal)
    (fun f g h ↦ by
      have hmem : f - g ∈ bmoConstSubmodule E := (Submodule.quotientRel_def _).1 h
      have hdiff' : TauCeti.bmoSeminorm (f.1 - g.1) (volume : Measure E) = 0 :=
        mem_bmoConstSubmodule_iff.1 hmem
      have hdiff : TauCeti.bmoSeminorm (g.1 - f.1) (volume : Measure E) = 0 := by
        rw [← neg_sub, TauCeti.bmoSeminorm_neg, hdiff']
      have hf_loc := (mem_bmoSubmodule_iff.1 f.2).locallyIntegrable
      have hg_loc := (mem_bmoSubmodule_iff.1 g.2).locallyIntegrable
      have hle₁ : TauCeti.bmoSeminorm f.1 volume ≤ TauCeti.bmoSeminorm g.1 volume := by
        have hsplit : f.1 = (f.1 - g.1) + g.1 := by ext x; simp
        rw [hsplit]
        exact (TauCeti.bmoSeminorm_add_le (hf_loc.sub hg_loc).aestronglyMeasurable
          hg_loc.aestronglyMeasurable).trans (by simp [hdiff'])
      have hle₂ : TauCeti.bmoSeminorm g.1 volume ≤ TauCeti.bmoSeminorm f.1 volume := by
        have hsplit : g.1 = (g.1 - f.1) + f.1 := by ext x; simp
        rw [hsplit]
        exact (TauCeti.bmoSeminorm_add_le (hg_loc.sub hf_loc).aestronglyMeasurable
          hf_loc.aestronglyMeasurable).trans (by simp [hdiff])
      exact congrArg ENNReal.toReal (le_antisymm hle₁ hle₂))⟩

/-- Exact norm formula on quotient classes:
`‖BMOQuotient.mk hb‖ = (TauCeti.bmoSeminorm b volume).toReal`. -/
@[simp] theorem norm_mk {b : E → ℝ} (hb : TauCeti.MemBMO b (volume : Measure E)) :
    ‖mk hb‖ = (TauCeti.bmoSeminorm b (volume : Measure E)).toReal := by rfl

private lemma norm_add_le_aux (p q : BMOQuotient E) : ‖p + q‖ ≤ ‖p‖ + ‖q‖ := by
  induction p using induction_on with
  | h hb₁ =>
    induction q using induction_on with
    | h hb₂ =>
      rw [← mk_add, norm_mk, norm_mk, norm_mk]
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb₁.bmoSeminorm_ne_top,
        hb₂.bmoSeminorm_ne_top⟩) (TauCeti.bmoSeminorm_add_le
          hb₁.locallyIntegrable.aestronglyMeasurable
          hb₂.locallyIntegrable.aestronglyMeasurable)).trans_eq
        (ENNReal.toReal_add hb₁.bmoSeminorm_ne_top hb₂.bmoSeminorm_ne_top)

noncomputable instance : NormedAddCommGroup (BMOQuotient E) where
  dist p q := ‖p - q‖
  dist_self p := by
    rw [sub_self, ← mk_zero, norm_mk, TauCeti.bmoSeminorm_zero, ENNReal.toReal_zero]
  dist_comm p q := by
    induction p using induction_on with
    | h hb₁ =>
      induction q using induction_on with
      | h hb₂ =>
        rw [← mk_sub, ← mk_sub, norm_mk, norm_mk, ← neg_sub, TauCeti.bmoSeminorm_neg]
  dist_triangle p q r := by
    have heq : p - r = (p - q) + (q - r) := by abel
    rw [heq]; exact norm_add_le_aux _ _
  dist_eq p q := by
    have h : -p + q = -(p - q) := by abel
    rw [h]
    induction (p - q) using induction_on with
    | h hb => rw [← mk_neg, norm_mk, norm_mk, TauCeti.bmoSeminorm_neg]
  eq_of_dist_eq_zero := fun {p q} h0 ↦ by
    induction p using induction_on with
    | h hb₁ =>
      induction q using induction_on with
      | h hb₂ =>
        rw [← mk_sub, norm_mk] at h0
        have hzero : TauCeti.bmoSeminorm (_ - _) (volume : Measure E) = 0 :=
          (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (hb₁.sub hb₂).bmoSeminorm_ne_top
        rw [← sub_eq_zero, ← mk_sub]
        apply BMOQuotient.ext
        rw [toQuot_mk, toQuot_zero, Submodule.Quotient.mk_eq_zero, mem_bmoConstSubmodule_iff]
        exact hzero

noncomputable instance : NormedSpace ℝ (BMOQuotient E) where
  norm_smul_le c p := by
    induction p using induction_on with
    | h hb =>
      rw [← mk_smul, norm_mk, norm_mk, TauCeti.bmoSeminorm_const_smul, ENNReal.toReal_mul,
        Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c), Real.norm_eq_abs]

end BMOQuotient

section BMOClamping

private lemma abs_clamp_sub_clamp_le (M x y : ℝ) :
    |max (-M) (min M x) - max (-M) (min M y)| ≤ |x - y| := by
  have hmin : ∀ a b : ℝ, |min M a - min M b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    constructor
    · rcases min_choice M a with h | h <;>
        linarith [min_le_left M b, min_le_right M b, neg_le_abs (a - b), abs_nonneg (a - b)]
    · rcases min_choice M b with h | h <;>
        linarith [min_le_left M a, min_le_right M a, le_abs_self (a - b), abs_nonneg (a - b)]
  have hmax : ∀ a b : ℝ, |max (-M) a - max (-M) b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    constructor
    · rcases max_choice (-M) b with h | h <;>
        linarith [le_max_left (-M) a, le_max_right (-M) a, neg_le_abs (a - b), abs_nonneg (a - b)]
    · rcases max_choice (-M) a with h | h <;>
        linarith [le_max_left (-M) b, le_max_right (-M) b, le_abs_self (a - b),
          abs_nonneg (a - b)]
  exact (hmax _ _).trans (hmin x y)

private lemma abs_clamp_le_min {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |max (-M) (min M x)| ≤ M ∧ |max (-M) (min M x)| ≤ |x| := by
  constructor
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rcases le_total x (-M) with h1 | h1
    · have : max (-M) (min M x) = -M := by
        rw [min_eq_right (by linarith), max_eq_left h1]
      rw [this, abs_neg, abs_of_nonneg hM, abs_of_nonpos (by linarith)]; linarith
    · rcases le_total x M with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]
      · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg hM,
          abs_of_nonneg (hM.trans h2)]
        exact h2

/-- Truncation preserves BMO with factor at most `2`: for `M ≥ 0` and any locally integrable
`b : X → ℝ` on a proper space with a measure finite on compacts, clamping `b` to `[-M, M]`
satisfies `TauCeti.bmoSeminorm (fun x ↦ max (-M) (min M (b x))) μ ≤ 2 * TauCeti.bmoSeminorm b μ`.
-/
theorem bmoSeminorm_clamp_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ProperSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {b : X → ℝ} (hb : LocallyIntegrable b μ) {M : ℝ} (hM : 0 ≤ M) :
    TauCeti.bmoSeminorm (fun x ↦ max (-M) (min M (b x))) μ ≤ 2 * TauCeti.bmoSeminorm b μ := by
  let bM : X → ℝ := fun x ↦ max (-M) (min M (b x))
  have hbM_meas : AEStronglyMeasurable bM μ :=
    ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      hb.aestronglyMeasurable)
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
  have hbM_on : IntegrableOn bM (ball c r) μ :=
    Measure.integrableOn_of_bounded measure_ball_lt_top.ne hbM_meas (M := M)
      (.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using (abs_clamp_le_min hM (b x)).1)
  set a : ℝ := max (-M) (min M (⨍ z in ball c r, b z ∂μ))
  calc ⨍⁻ y in ball c r, ‖bM y - ⨍ z in ball c r, bM z ∂μ‖ₑ ∂μ
      ≤ 2 * ⨍⁻ y in ball c r, ‖bM y - a‖ₑ ∂μ :=
        TauCeti.setLAverage_enorm_sub_setAverage_le hbM_on a
    _ ≤ 2 * ⨍⁻ y in ball c r, ‖b y - ⨍ z in ball c r, b z ∂μ‖ₑ ∂μ := by
        rw [setLAverage_eq, setLAverage_eq]
        gcongr with y
        simp only [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (abs_clamp_sub_clamp_le M (b y) _)
    _ ≤ 2 * TauCeti.bmoSeminorm b μ := by
        gcongr
        exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b μ c r

end BMOClamping

/-! ### 3. Concrete Non-Degenerate Witnesses on `(ℝ, volume)` -/

section RealWitnesses

/-- The canonical Haar atom `realHaarAtom` has exact norm `1` in `AtomicHardySpace ℝ ℝ q`
(`1 ≤ q ≤ ∞`). -/
theorem norm_ofAtom_realHaarAtom {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    ‖AtomicHardySpace.ofAtom (isBallHardyAtom_realHaarAtom (q := q) Fact.out)‖ = 1 := by
  refine le_antisymm (AtomicHardySpace.norm_ofAtom_le_one _) ?_
  refine le_trans ?_ (AtomicHardySpace.norm_toLp_le _)
  have hae := AtomicHardySpace.coeFn_ofAtom (isBallHardyAtom_realHaarAtom (q := q) Fact.out)
  rw [Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm
    isBallHardyAtom_top_realHaarAtom.integrable.1]
  have habs : (fun x : ℝ ↦ ‖realHaarAtom x‖ₑ) =
      (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1).indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) := by
    ext x
    by_cases hx₁ : x ∈ Ioo (-1 : ℝ) 0
    · simp [hx₁, Real.eNorm_eq_ofReal_abs]
    · by_cases hx₂ : x ∈ Ioo (0 : ℝ) 1
      · simp [hx₂, Real.eNorm_eq_ofReal_abs]
      · simp [hx₁, hx₂]
  have hdisj : Disjoint (Ioo (-1 : ℝ) 0) (Ioo (0 : ℝ) 1) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_gt h2.1
  rw [habs, lintegral_indicator (measurableSet_Ioo.union measurableSet_Ioo),
    setLIntegral_const, measure_union hdisj measurableSet_Ioo,
    Real.volume_Ioo, Real.volume_Ioo]
  norm_num

/-- Non-vanishing of the Haar atom in `AtomicHardySpace ℝ ℝ q` (`1 ≤ q ≤ ∞`). -/
theorem ofAtom_realHaarAtom_ne_zero {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    AtomicHardySpace.ofAtom (isBallHardyAtom_realHaarAtom (q := q) Fact.out) ≠ 0 := by
  intro h
  have h1 := norm_ofAtom_realHaarAtom (q := q)
  rw [h, norm_zero] at h1
  norm_num at h1

/-- Strict inclusion `H^{1, q}_at(ℝ) ⊊ L¹(ℝ)` (`1 ≤ q ≤ ∞`): the `L¹` class of
`(-1, 1).indicator 1` does not lie in the range of `AtomicHardySpace.toLpCLM`. -/
theorem indicator_Ioo_neg_one_one_toLp_not_mem_range_toLpCLM_real {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    (memLp_one_iff_integrable.2 integrable_indicator_Ioo_neg_one_one_real).toLp _ ∉
      Set.range (AtomicHardySpace.toLpCLM (E := ℝ) (F := ℝ) (q := q)) := by
  rintro ⟨g, hg⟩
  have hae : (g.toLp : ℝ → ℝ) =ᵐ[volume] (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) := by
    rw [AtomicHardySpace.toLpCLM_apply] at hg
    rw [hg]
    exact MemLp.coeFn_toLp
      (memLp_one_iff_integrable.2 integrable_indicator_Ioo_neg_one_one_real)
  exact not_memAtomicHardy_indicator_Ioo_neg_one_one_real (q := q) Fact.out
    (g.mem.congr_ae hae)

/-- `x ↦ Real.log |x|` belongs to `BMO(ℝ)`. -/
theorem memBMO_log_abs_real : TauCeti.MemBMO (fun x : ℝ ↦ Real.log |x|) volume := by
  simpa only [Real.norm_eq_abs] using (TauCeti.memBMO_log_norm (E := ℝ) (μ := volume))

/-- `x ↦ Real.log |x|` is not essentially bounded on `(ℝ, volume)`. -/
theorem not_memLp_top_log_abs_real : ¬ MemLp (fun x : ℝ ↦ Real.log |x|) ∞ volume := by
  simpa only [Real.norm_eq_abs] using (TauCeti.not_memLp_top_log_norm (E := ℝ) (μ := volume))

end RealWitnesses

end MeasureTheory
