/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.DiscreteMellinSymbol
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Discrete 1D Calderón–Zygmund Decomposition and $\ell^q(\mathbb{Z})$ Mellin Bounds

Bounded linear realization `mellinDiffConvCLM` on $\ell^2(\mathbb{Z})$, non-recursive dyadic
1D Calderón–Zygmund decomposition with Hörmander kernel regularity estimate, weak type $(1, 1)$
via finite-support localization, and Marcinkiewicz interpolation to `eLpNorm_mellinTotalConv_le`
for all $1 < q \le 2$ with polynomial-in-$|u|$ constant.

## Main declarations

* `MeasureTheory.mellinDiffConvCLM`: `mellinDiffConv u N` as a continuous linear operator on
  `Lp ℂ 2 (Measure.count : Measure ℤ)` with operator norm bounded by `mellinDiffSymbolBound u`.
* `MeasureTheory.mellinWeakOneOneBound`, `MeasureTheory.weakType_one_mellinDiffConvCLM`:
  uniform weak $(1, 1)$ bound on `mellinDiffConvCLM u N`.
* `MeasureTheory.mellinTotalConvConst`, `MeasureTheory.eLpNorm_mellinTotalConv_le`:
  uniform $\ell^q(\mathbb{Z})$ bound ($1 < q \le 2$) for `mellinTotalConv u N` with
  polynomial-in-$|u|$ growth `mellinTotalConvConst_le`.

## Source correspondence

* Literature: Coifman–Rochberg–Weiss (1978); Cowling (1983), *Ann. of Math.* (2) **117**,
  267–283.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators
open Filter MeasureTheory Set

namespace MeasureTheory

/-! ### 1. Counting-Measure `L^2` Operator Realization -/

/-- Almost-everywhere equality with respect to `Measure.count` is pointwise equality. -/
theorem ae_eq_iff_eq_count {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {f g : α → β} :
    f =ᵐ[Measure.count] g ↔ f = g := by
  constructor
  · intro h
    funext x
    by_contra hne
    rw [Filter.EventuallyEq, ae_iff] at h
    have h1 : (1 : ℝ≥0∞) ≤ Measure.count {y : α | f y ≠ g y} := by
      rw [← Measure.count_singleton x]
      exact measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [h] at h1
    exact one_ne_zero (le_antisymm h1 bot_le)
  · intro h
    rw [h]

/-- Discrete Mellin difference convolution preserves $\ell^2(\mathbb{Z})$ membership. -/
theorem memLp_mellinDiffConv (u : ℝ) (N : ℕ) (g : Lp ℂ 2 (Measure.count : Measure ℤ)) :
    MemLp (mellinDiffConv u N (g : ℤ → ℂ)) 2 (Measure.count : Measure ℤ) :=
  (eLpNorm_mellinDiffConv_two_le u N (g : ℤ → ℂ)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp g).eLpNorm_lt_top)

/-- Discrete Mellin difference convolution as a continuous linear operator on
$\ell^2(\mathbb{Z})$. -/
def mellinDiffConvCLM (u : ℝ) (N : ℕ) :
    Lp ℂ 2 (Measure.count : Measure ℤ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure ℤ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mellinDiffConv u N g).toLp (mellinDiffConv u N (g : ℤ → ℂ))
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hfg : ((f + g : Lp ℂ 2 Measure.count) : ℤ → ℂ) =
            (f : ℤ → ℂ) + (g : ℤ → ℂ) :=
          ae_eq_iff_eq_count.mp (Lp.coeFn_add f g)
        have h1 : ((memLp_mellinDiffConv u N (f + g)).toLp _ : ℤ → ℂ) =
            mellinDiffConv u N ((f : ℤ → ℂ) + (g : ℤ → ℂ)) := by
          rw [ae_eq_iff_eq_count.mp (MemLp.coeFn_toLp _), hfg]
        have h2 : (((memLp_mellinDiffConv u N f).toLp _ +
            (memLp_mellinDiffConv u N g).toLp _ : Lp ℂ 2 Measure.count) : ℤ → ℂ) =
            mellinDiffConv u N (f : ℤ → ℂ) + mellinDiffConv u N (g : ℤ → ℂ) := by
          rw [ae_eq_iff_eq_count.mp (Lp.coeFn_add _ _),
            ae_eq_iff_eq_count.mp (MemLp.coeFn_toLp _),
            ae_eq_iff_eq_count.mp (MemLp.coeFn_toLp _)]
        refine EventuallyEq.of_eq ?_
        rw [h1, h2]
        ext m
        exact mellinDiffConv_add u N (f : ℤ → ℂ) (g : ℤ → ℂ) m
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have hcf : ((c • f : Lp ℂ 2 Measure.count) : ℤ → ℂ) = c • (f : ℤ → ℂ) :=
          ae_eq_iff_eq_count.mp (Lp.coeFn_smul c f)
        have h1 : ((memLp_mellinDiffConv u N (c • f)).toLp _ : ℤ → ℂ) =
            mellinDiffConv u N (c • (f : ℤ → ℂ)) := by
          rw [ae_eq_iff_eq_count.mp (MemLp.coeFn_toLp _), hcf]
        have h2 : ((c • (memLp_mellinDiffConv u N f).toLp _ : Lp ℂ 2 Measure.count) : ℤ → ℂ) =
            c • mellinDiffConv u N (f : ℤ → ℂ) := by
          rw [ae_eq_iff_eq_count.mp (Lp.coeFn_smul _ _),
            ae_eq_iff_eq_count.mp (MemLp.coeFn_toLp _)]
        refine EventuallyEq.of_eq ?_
        dsimp only [RingHom.id_apply]
        rw [h1, h2]
        ext m
        exact mellinDiffConv_smul u N c (f : ℤ → ℂ) m }
    (mellinDiffSymbolBound u)
    (fun g ↦ by
      change ‖(memLp_mellinDiffConv u N g).toLp (mellinDiffConv u N (g : ℤ → ℂ))‖ ≤
        mellinDiffSymbolBound u * ‖g‖
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_mellinDiffConv u N g))]
      have hle := eLpNorm_mellinDiffConv_two_le u N (g : ℤ → ℂ)
      have hB : 0 ≤ mellinDiffSymbolBound u := (mellinDiffSymbolBound_pos u).le
      have hrhs : (ENNReal.ofReal (mellinDiffSymbolBound u) *
          eLpNorm (g : ℤ → ℂ) 2 Measure.count).toReal =
          mellinDiffSymbolBound u * (eLpNorm (g : ℤ → ℂ) 2 Measure.count).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]
      rw [← hrhs]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_lt_top.ne) hle)

/-- Definitional unfolding of `MeasureTheory.mellinDiffConvCLM` applied to an $L^2(\mathbb{Z})$
vector. -/
theorem mellinDiffConvCLM_def (u : ℝ) (N : ℕ) (g : Lp ℂ 2 (Measure.count : Measure ℤ)) :
    mellinDiffConvCLM u N g =
      (memLp_mellinDiffConv u N g).toLp (mellinDiffConv u N (g : ℤ → ℂ)) :=
  rfl

/-- Pointwise evaluation of `mellinDiffConvCLM u N g` everywhere on $\mathbb{Z}$. -/
@[simp]
theorem mellinDiffConvCLM_coeFn (u : ℝ) (N : ℕ) (g : Lp ℂ 2 (Measure.count : Measure ℤ)) :
    (mellinDiffConvCLM u N g : ℤ → ℂ) = mellinDiffConv u N (g : ℤ → ℂ) :=
  ae_eq_iff_eq_count.mp (MemLp.coeFn_toLp (memLp_mellinDiffConv u N g))

/-- Uniform $\ell^2(\mathbb{Z})$ operator-norm bound `‖mellinDiffConvCLM u N‖ ≤ B(u)`. -/
theorem norm_mellinDiffConvCLM_le (u : ℝ) (N : ℕ) :
    ‖mellinDiffConvCLM u N‖ ≤ mellinDiffSymbolBound u :=
  LinearMap.mkContinuous_norm_le _ (mellinDiffSymbolBound_pos u).le _

/-! ### 2. Non-Recursive 1D Dyadic Calderón–Zygmund Decomposition -/

private def dyadicBlock (a : ℤ) (j r : ℕ) : Finset ℤ :=
  Finset.Ico (a + (r : ℤ) * 2 ^ j) (a + ((r : ℤ) + 1) * 2 ^ j)

private lemma dyadicBlock_card (a : ℤ) (j r : ℕ) :
    (dyadicBlock a j r).card = 2 ^ j := by
  rw [dyadicBlock, Int.card_Ico]
  have hdiff : a + ((r : ℤ) + 1) * 2 ^ j - (a + (r : ℤ) * 2 ^ j) = ((2 ^ j : ℕ) : ℤ) := by
    push_cast; ring
  rw [hdiff, Int.toNat_natCast]

private lemma mem_dyadicBlock_iff (a x : ℤ) (j r : ℕ) (hx : a ≤ x) :
    x ∈ dyadicBlock a j r ↔ (x - a).toNat / 2 ^ j = r := by
  rw [dyadicBlock, Finset.mem_Ico]
  set t : ℕ := (x - a).toNat
  have hxt : x = a + (t : ℤ) := by
    have : 0 ≤ x - a := sub_nonneg.mpr hx
    dsimp [t]; omega
  rw [hxt]
  have hp : 0 < 2 ^ j := pow_pos (by norm_num) j
  constructor
  · rintro ⟨h1, h2⟩
    have hn1 : r * 2 ^ j ≤ t := by exact_mod_cast (by linarith : (r : ℤ) * 2 ^ j ≤ t)
    have hn2 : t < (r + 1) * 2 ^ j := by
      have : (t : ℤ) < ((r : ℤ) + 1) * 2 ^ j := by linarith
      exact_mod_cast this
    exact Nat.div_eq_of_lt_le hn1 hn2
  · rintro rfl
    have h1 : t / 2 ^ j * 2 ^ j ≤ t := Nat.div_mul_le_self t (2 ^ j)
    have h2 : t < (t / 2 ^ j + 1) * 2 ^ j :=
      (Nat.lt_mul_div_succ t hp).trans_eq (mul_comm _ _)
    have h1z : ((t / 2 ^ j : ℕ) : ℤ) * 2 ^ j ≤ t := by exact_mod_cast h1
    have h2z : (t : ℤ) < (((t / 2 ^ j : ℕ) : ℤ) + 1) * 2 ^ j := by exact_mod_cast h2
    constructor <;> linarith

private lemma dyadicBlock_subset_root (a : ℤ) {j r K : ℕ} (hj : j ≤ K) (hr : r < 2 ^ (K - j)) :
    dyadicBlock a j r ⊆ dyadicBlock a K 0 := by
  intro x hx
  rw [dyadicBlock, Finset.mem_Ico] at hx ⊢
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
  have h0 : 0 ≤ (r : ℤ) * 2 ^ j := by positivity
  have hpow : (2 ^ (K - j) : ℤ) * 2 ^ j = 2 ^ K := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hr1 : (r : ℤ) + 1 ≤ 2 ^ (K - j) := by exact_mod_cast hr
  have hmul : ((r : ℤ) + 1) * 2 ^ j ≤ 2 ^ K := by
    calc ((r : ℤ) + 1) * 2 ^ j ≤ (2 ^ (K - j) : ℤ) * 2 ^ j := by gcongr
      _ = 2 ^ K := hpow
  constructor <;> linarith

private lemma dyadicBlock_subset_ancestor (a : ℤ) {j d r : ℕ} :
    dyadicBlock a j r ⊆ dyadicBlock a (j + d) (r / 2 ^ d) := by
  intro x hx
  have hax : a ≤ x := by
    rw [dyadicBlock, Finset.mem_Ico] at hx
    have : (0 : ℤ) ≤ (r : ℤ) * 2 ^ j := by positivity
    linarith
  rw [mem_dyadicBlock_iff a x j r hax] at hx
  rw [mem_dyadicBlock_iff a x (j + d) (r / 2 ^ d) hax, pow_add, ← Nat.div_div_eq_div_mul, hx]

private def blockAbsSum (a : ℤ) (g : ℤ → ℂ) (j r : ℕ) : ℝ :=
  ∑ x ∈ dyadicBlock a j r, ‖g x‖

private def isMaxBadCell (a : ℤ) (α : ℝ) (g : ℤ → ℂ) (K j r : ℕ) : Prop :=
  j < K ∧ r < 2 ^ (K - j) ∧ α * (2 ^ j : ℝ) < blockAbsSum a g j r ∧
    ∀ d : ℕ, 1 ≤ d → j + d ≤ K → blockAbsSum a g (j + d) (r / 2 ^ d) ≤ α * (2 ^ (j + d) : ℝ)

private noncomputable instance decidableIsMaxBadCell (a : ℤ) (α : ℝ) (g : ℤ → ℂ) (K j r : ℕ) :
    Decidable (isMaxBadCell a α g K j r) :=
  Classical.propDecidable _

private def czBadCells (a : ℤ) (α : ℝ) (g : ℤ → ℂ) (K : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range K).biUnion fun j ↦ (Finset.range (2 ^ (K - j))).map
    ⟨fun r ↦ (j, r), fun _ _ h ↦ (Prod.mk.inj h).2⟩).filter
    fun c ↦ isMaxBadCell a α g K c.1 c.2

private lemma mem_czBadCells_iff {a : ℤ} {α : ℝ} {g : ℤ → ℂ} {K : ℕ} {c : ℕ × ℕ} :
    c ∈ czBadCells a α g K ↔ isMaxBadCell a α g K c.1 c.2 := by
  simp only [czBadCells, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
  constructor
  · rintro ⟨_, hc⟩; exact hc
  · intro hc; exact ⟨⟨c.1, hc.1, c.2, hc.2.1, rfl⟩, hc⟩

private lemma czBadCells_pairwiseDisjoint (a : ℤ) (α : ℝ) (g : ℤ → ℂ) (K : ℕ) :
    (czBadCells a α g K : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun c ↦ dyadicBlock a c.1 c.2) := by
  intro c₁ hc₁ c₂ hc₂ hne
  rw [Finset.mem_coe, mem_czBadCells_iff] at hc₁ hc₂
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have hax : a ≤ x := by
    rw [dyadicBlock, Finset.mem_Ico] at hx₁
    have : (0 : ℤ) ≤ (c₁.2 : ℤ) * 2 ^ c₁.1 := by positivity
    linarith
  rw [mem_dyadicBlock_iff a x c₁.1 c₁.2 hax] at hx₁
  rw [mem_dyadicBlock_iff a x c₂.1 c₂.2 hax] at hx₂
  rcases Nat.lt_trichotomy c₁.1 c₂.1 with hlt | heq | hgt
  · have hanc : (x - a).toNat / 2 ^ c₂.1 = c₁.2 / 2 ^ (c₂.1 - c₁.1) := by
      conv_lhs =>
        rw [show c₂.1 = c₁.1 + (c₂.1 - c₁.1) by omega, pow_add, ← Nat.div_div_eq_div_mul, hx₁]
    have hc₂_eq : c₂.2 = c₁.2 / 2 ^ (c₂.1 - c₁.1) := hx₂.symm.trans hanc
    have hc₂K : c₂.1 ≤ K := hc₂.1.le
    have hupper := hc₁.2.2.2 (c₂.1 - c₁.1) (by omega) (by omega)
    rw [show c₁.1 + (c₂.1 - c₁.1) = c₂.1 by omega, ← hc₂_eq] at hupper
    linarith [hc₂.2.2.1]
  · apply hne
    ext
    · exact heq
    · rw [← hx₁, ← hx₂, heq]
  · have hanc : (x - a).toNat / 2 ^ c₁.1 = c₂.2 / 2 ^ (c₁.1 - c₂.1) := by
      conv_lhs =>
        rw [show c₁.1 = c₂.1 + (c₁.1 - c₂.1) by omega, pow_add, ← Nat.div_div_eq_div_mul, hx₂]
    have hc₁_eq : c₁.2 = c₂.2 / 2 ^ (c₁.1 - c₂.1) := hx₁.symm.trans hanc
    have hc₁K : c₁.1 ≤ K := hc₁.1.le
    have hupper := hc₂.2.2.2 (c₁.1 - c₂.1) (by omega) (by omega)
    rw [show c₂.1 + (c₁.1 - c₂.1) = c₁.1 by omega, ← hc₁_eq] at hupper
    linarith [hc₁.2.2.1]

private lemma czBadCells_blockAbsSum_le {a : ℤ} {α : ℝ} {g : ℤ → ℂ} {K : ℕ}
    {c : ℕ × ℕ} (hc : c ∈ czBadCells a α g K) :
    blockAbsSum a g c.1 c.2 ≤ 2 * α * (2 ^ c.1 : ℝ) := by
  rw [mem_czBadCells_iff] at hc
  have hsub : dyadicBlock a c.1 c.2 ⊆ dyadicBlock a (c.1 + 1) (c.2 / 2 ^ 1) :=
    dyadicBlock_subset_ancestor a
  have hle : blockAbsSum a g c.1 c.2 ≤ blockAbsSum a g (c.1 + 1) (c.2 / 2 ^ 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ norm_nonneg _)
  have hc_lt : c.1 < K := hc.1
  have hpar := hc.2.2.2 1 le_rfl (by omega)
  calc blockAbsSum a g c.1 c.2
      ≤ blockAbsSum a g (c.1 + 1) (c.2 / 2 ^ 1) := hle
    _ ≤ α * (2 ^ (c.1 + 1) : ℝ) := hpar
    _ = 2 * α * (2 ^ c.1 : ℝ) := by rw [pow_succ]; ring

private lemma cz_norm_le_of_notMem {a : ℤ} {α : ℝ} {g : ℤ → ℂ} {K : ℕ}
    (hroot : blockAbsSum a g K 0 ≤ α * (2 ^ K : ℝ)) {x : ℤ} (hx : x ∈ dyadicBlock a K 0)
    (hnot : ∀ c ∈ czBadCells a α g K, x ∉ dyadicBlock a c.1 c.2) :
    ‖g x‖ ≤ α := by
  by_contra hlt
  push Not at hlt
  rw [dyadicBlock, Finset.mem_Ico] at hx
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] at hx
  have hax : a ≤ x := hx.1
  set t : ℕ := (x - a).toNat
  have htK : t < 2 ^ K := by
    have htKz : (t : ℤ) < ((2 ^ K : ℕ) : ℤ) := by
      push_cast
      dsimp [t]
      omega
    exact_mod_cast htKz
  set S : Finset ℕ := (Finset.range (K + 1)).filter
    fun j ↦ α * (2 ^ j : ℝ) < blockAbsSum a g j (t / 2 ^ j)
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_pos K, ?_⟩
    have hblk0 : dyadicBlock a 0 (t / 2 ^ 0) = {x} := by
      ext y
      rw [dyadicBlock, Finset.mem_Ico, Finset.mem_singleton]
      have hxt : (t : ℤ) = x - a := by dsimp [t]; omega
      simp only [pow_zero, mul_one, Nat.div_one, hxt]
      omega
    rw [pow_zero, mul_one, blockAbsSum, hblk0, Finset.sum_singleton]
    exact hlt
  set jmax : ℕ := S.max' ⟨0, h0S⟩
  have hjmaxS : jmax ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  rw [Finset.mem_filter, Finset.mem_range] at hjmaxS
  have hj_lt_K : jmax < K := by
    by_contra hge
    have hj_eq : jmax = K := by omega
    rw [hj_eq, Nat.div_eq_of_lt htK] at hjmaxS
    linarith [hjmaxS.2]
  have hmax_bad : isMaxBadCell a α g K jmax (t / 2 ^ jmax) := by
    refine ⟨hj_lt_K, Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) jmax) |>.mpr (by
      rwa [← pow_add, Nat.sub_add_cancel hj_lt_K.le]), hjmaxS.2, fun d hd1 hdK ↦ ?_⟩
    by_contra hbad_anc
    push Not at hbad_anc
    have hm : jmax + d ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      simpa only [pow_add, Nat.div_div_eq_div_mul] using hbad_anc
    have hle := Finset.le_max' S (jmax + d) hm
    omega
  have hx_mem : x ∈ dyadicBlock a jmax (t / 2 ^ jmax) :=
    (mem_dyadicBlock_iff a x jmax (t / 2 ^ jmax) hax).mpr rfl
  exact hnot (jmax, t / 2 ^ jmax) (mem_czBadCells_iff.mpr hmax_bad) hx_mem

/-! ### 3. Hörmander Tail Estimate and Weak Type $(1, 1)$ -/

/-- Quadratic-in-$|u|$ Hörmander kernel regularity bound for `mellinDiffRampKernel`. -/
def mellinHormanderBound (u : ℝ) : ℝ :=
  12 * u ^ 2 + 4 * |u|

/-- Definitional unfolding of `MeasureTheory.mellinHormanderBound`. -/
theorem mellinHormanderBound_def (u : ℝ) :
    mellinHormanderBound u = 12 * u ^ 2 + 4 * |u| :=
  rfl

private lemma mellinHormanderBound_nonneg (u : ℝ) : 0 ≤ mellinHormanderBound u := by
  dsimp [mellinHormanderBound]; positivity

private lemma hormander_kernel_tail_sum (u : ℝ) (N ℓ : ℕ) (hℓ : 1 ≤ ℓ) (M : ℕ) :
    (ℓ : ℝ) * ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M,
      ‖mellinDiffRampKernel u N j - mellinDiffRampKernel u N (j + 1)‖ ≤
      mellinHormanderBound u := by
  have hbound : ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M,
      ‖mellinDiffRampKernel u N j - mellinDiffRampKernel u N (j + 1)‖ ≤
      ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M,
        ((if N ≠ 0 ∧ (j : ℝ) < N ∧ (N : ℝ) / 2 < (j : ℝ) + 1 then
          2 * |u| / ((N : ℝ) * (j : ℝ)) else 0) + (6 * u ^ 2 + |u|) / (j : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    exact norm_mellinDiffRampKernel_sub_succ_le hj1
  rw [Finset.sum_add_distrib] at hbound
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hramp : (ℓ : ℝ) * ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M,
      (if N ≠ 0 ∧ (j : ℝ) < N ∧ (N : ℝ) / 2 < (j : ℝ) + 1 then
        2 * |u| / ((N : ℝ) * (j : ℝ)) else 0) ≤ 2 * |u| := by
    by_cases hN : N = 0
    · simp [hN]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    set F' : Finset ℤ := (Finset.Icc ((ℓ : ℤ) + 1) M).filter
      fun j ↦ N ≠ 0 ∧ (j : ℝ) < N ∧ (N : ℝ) / 2 < (j : ℝ) + 1
    have hsub_F' : F' ⊆ Finset.Icc (1 : ℤ) N := fun j hj ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hjN : j < N := by exact_mod_cast hj.2.2.1
      rw [Finset.mem_Icc]
      omega
    have hcard_F' : (F'.card : ℝ) ≤ N := by
      have hc : F'.card ≤ (Finset.Icc (1 : ℤ) N).card := Finset.card_le_card hsub_F'
      rw [Int.card_Icc] at hc
      have hc2 : F'.card ≤ N := by omega
      exact_mod_cast hc2
    have hsum_eq : ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M,
        (if N ≠ 0 ∧ (j : ℝ) < N ∧ (N : ℝ) / 2 < (j : ℝ) + 1 then
          2 * |u| / ((N : ℝ) * (j : ℝ)) else 0) =
        ∑ j ∈ F', 2 * |u| / ((N : ℝ) * (j : ℝ)) := by
      rw [← Finset.sum_filter]
    rw [hsum_eq, Finset.mul_sum]
    calc ∑ j ∈ F', (ℓ : ℝ) * (2 * |u| / ((N : ℝ) * (j : ℝ)))
        ≤ ∑ _j ∈ F', 2 * |u| / (N : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          have hj_gt : (ℓ : ℝ) < (j : ℝ) := by exact_mod_cast hj.1.1
          have hjpos : (0 : ℝ) < j := hℓpos.trans hj_gt
          calc (ℓ : ℝ) * (2 * |u| / ((N : ℝ) * (j : ℝ)))
              = ((ℓ : ℝ) / (j : ℝ)) * (2 * |u| / (N : ℝ)) := by ring
            _ ≤ 1 * (2 * |u| / (N : ℝ)) := by
                gcongr; exact (div_le_one hjpos).mpr hj_gt.le
            _ = 2 * |u| / (N : ℝ) := one_mul _
      _ = (F'.card : ℝ) * (2 * |u| / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 * |u| / (N : ℝ)) := by gcongr
      _ = 2 * |u| := mul_div_cancel₀ _ hNpos.ne'
  have hinv_sum : (ℓ : ℝ) * ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M,
      (6 * u ^ 2 + |u|) / (j : ℝ) ^ 2 ≤ 12 * u ^ 2 + 2 * |u| := by
    have hfac : ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M, (6 * u ^ 2 + |u|) / (j : ℝ) ^ 2 =
        (6 * u ^ 2 + |u|) * ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M, (1 : ℝ) / (j : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]
    have hinv := sum_inv_sq_Icc_le ℓ M
    simp only [Nat.pos_iff_ne_zero.mp hℓ, ↓reduceIte] at hinv
    have hℓ1 : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
    calc (ℓ : ℝ) * ((6 * u ^ 2 + |u|) *
          ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M, (1 : ℝ) / (j : ℝ) ^ 2)
        ≤ (ℓ : ℝ) * ((6 * u ^ 2 + |u|) * (2 / ((ℓ : ℝ) + 1))) := by gcongr
      _ = ((ℓ : ℝ) / ((ℓ : ℝ) + 1)) * (12 * u ^ 2 + 2 * |u|) := by ring
      _ ≤ 1 * (12 * u ^ 2 + 2 * |u|) := by gcongr; exact (div_le_one hℓ1).mpr (by linarith)
      _ = 12 * u ^ 2 + 2 * |u| := one_mul _
  calc (ℓ : ℝ) * ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M,
        ‖mellinDiffRampKernel u N j - mellinDiffRampKernel u N (j + 1)‖
      ≤ (ℓ : ℝ) * (∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M,
          (if N ≠ 0 ∧ (j : ℝ) < N ∧ (N : ℝ) / 2 < (j : ℝ) + 1 then
            2 * |u| / ((N : ℝ) * (j : ℝ)) else 0) +
          ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M, (6 * u ^ 2 + |u|) / (j : ℝ) ^ 2) := by
        gcongr
    _ = (ℓ : ℝ) * ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M,
          (if N ≠ 0 ∧ (j : ℝ) < N ∧ (N : ℝ) / 2 < (j : ℝ) + 1 then
            2 * |u| / ((N : ℝ) * (j : ℝ)) else 0) +
        (ℓ : ℝ) * ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M, (6 * u ^ 2 + |u|) / (j : ℝ) ^ 2 := by
        rw [mul_add]
    _ ≤ 2 * |u| + (12 * u ^ 2 + 2 * |u|) := add_le_add hramp hinv_sum
    _ = mellinHormanderBound u := by dsimp [mellinHormanderBound]; ring

private lemma norm_kernel_sub_le_sum_Ico (u : ℝ) (N : ℕ) {a b : ℤ} (hab : a ≤ b) :
    ‖mellinDiffRampKernel u N a - mellinDiffRampKernel u N b‖ ≤
      ∑ j ∈ Finset.Ico a b, ‖mellinDiffRampKernel u N j - mellinDiffRampKernel u N (j + 1)‖ := by
  set d : ℕ := (b - a).toNat
  have hbd : b = a + (d : ℤ) := by dsimp [d]; omega
  rw [hbd]
  clear hbd hab
  induction d with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) =
        insert (a + (n : ℤ)) (Finset.Ico a (a + (n : ℤ))) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    have htri : ‖mellinDiffRampKernel u N a - mellinDiffRampKernel u N (a + ((n + 1 : ℕ) : ℤ))‖ ≤
        ‖mellinDiffRampKernel u N a - mellinDiffRampKernel u N (a + (n : ℤ))‖ +
          ‖mellinDiffRampKernel u N (a + (n : ℤ)) -
            mellinDiffRampKernel u N (a + (n : ℤ) + 1)‖ := by
      have heq : mellinDiffRampKernel u N a - mellinDiffRampKernel u N (a + ((n + 1 : ℕ) : ℤ)) =
          (mellinDiffRampKernel u N a - mellinDiffRampKernel u N (a + (n : ℤ))) +
            (mellinDiffRampKernel u N (a + (n : ℤ)) -
              mellinDiffRampKernel u N (a + (n : ℤ) + 1)) := by
        rw [show a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 by push_cast; ring]
        ring
      rw [heq]
      exact norm_add_le _ _
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    linarith [ih]

private lemma sum_norm_mellinDiffConv_bad_outside_le (u : ℝ) (N : ℕ) (c₀ : ℤ) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) (b : ℤ → ℂ) (hb_supp : ∀ y, y ∉ Finset.Ico c₀ (c₀ + ℓ) → b y = 0)
    (hb_sum : ∑ y ∈ Finset.Ico c₀ (c₀ + ℓ), b y = 0) (F : Finset ℤ)
    (hF : ∀ m ∈ F, m ∉ Finset.Ico c₀ (c₀ + 2 * ℓ)) :
    ∑ m ∈ F, ‖mellinDiffConv u N b m‖ ≤
      mellinHormanderBound u * ∑ y ∈ Finset.Ico c₀ (c₀ + ℓ), ‖b y‖ := by
  set F_pos : Finset ℤ := F.filter (fun m ↦ c₀ + 2 * (ℓ : ℤ) ≤ m)
  have hzero_neg : ∀ m ∈ F, m ∉ F_pos → mellinDiffConv u N b m = 0 := fun m hm hnot ↦ by
    have hm_lt : m < c₀ := by
      have hm2 := hF m hm
      rw [Finset.mem_Ico] at hm2
      rw [Finset.mem_filter] at hnot
      by_contra hge
      exact hm2 ⟨not_lt.mp hge, lt_of_not_ge fun hge2 ↦ hnot ⟨hm, hge2⟩⟩
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : 0 ≤ k := (Finset.mem_Icc.mp hk).1
    have hnot_blk : m - k ∉ Finset.Ico c₀ (c₀ + ℓ) := by
      rw [Finset.mem_Ico]; omega
    rw [hb_supp _ hnot_blk, mul_zero]
  have hsum_F : ∑ m ∈ F, ‖mellinDiffConv u N b m‖ =
      ∑ m ∈ F_pos, ‖mellinDiffConv u N b m‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun m ↦ c₀ + 2 * (ℓ : ℤ) ≤ m)]
    have h0 : ∑ m ∈ F.filter (fun m ↦ ¬ c₀ + 2 * (ℓ : ℤ) ≤ m), ‖mellinDiffConv u N b m‖ = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        obtain ⟨hmF, hm_neg⟩ := Finset.mem_filter.mp hm
        have hnot_Fpos : m ∉ F_pos := by simp [F_pos, hm_neg]
        rw [hzero_neg m hmF hnot_Fpos, norm_zero]
    rw [h0, add_zero]
  rw [hsum_F]
  have hconv_eq : ∀ m ∈ F_pos,
      mellinDiffConv u N b m =
        ∑ y ∈ Finset.Ico c₀ (c₀ + ℓ),
          (mellinDiffRampKernel u N (m - y) - mellinDiffRampKernel u N (m - c₀)) * b y := by
    intro m hm
    have hm_ge : c₀ + 2 * (ℓ : ℤ) ≤ m := (Finset.mem_filter.mp hm).2
    have hm_sub_pos : ∀ y ∈ Finset.Ico c₀ (c₀ + ℓ), 1 ≤ m - y := fun y hy ↦ by
      rw [Finset.mem_Ico] at hy; omega
    have hbij : mellinDiffConv u N b m =
        ∑ y ∈ Finset.Ico c₀ (c₀ + ℓ), mellinDiffRampKernel u N (m - y) * b y := by
      have h1 : mellinDiffConv u N b m =
          ∑ k ∈ (Finset.Icc (0 : ℤ) N).filter (fun k ↦ m - k ∈ Finset.Ico c₀ (c₀ + ℓ)),
            mellinDiffRampKernel u N k * b (m - k) := by
        rw [mellinDiffConv_def, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc (0 : ℤ) N)
          (fun k ↦ m - k ∈ Finset.Ico c₀ (c₀ + ℓ))]
        have hz : ∑ k ∈ (Finset.Icc (0 : ℤ) N).filter (fun k ↦ m - k ∉ Finset.Ico c₀ (c₀ + ℓ)),
            mellinDiffRampKernel u N k * b (m - k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [hb_supp _ (Finset.mem_filter.mp hk).2, mul_zero]
        rw [hz, add_zero]
      have h2 : ∑ y ∈ Finset.Ico c₀ (c₀ + ℓ), mellinDiffRampKernel u N (m - y) * b y =
          ∑ y ∈ (Finset.Ico c₀ (c₀ + ℓ)).filter (fun y ↦ m - y ∈ Finset.Icc (0 : ℤ) N),
            mellinDiffRampKernel u N (m - y) * b y := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico c₀ (c₀ + ℓ))
          (fun y ↦ m - y ∈ Finset.Icc (0 : ℤ) N)]
        have hz : ∑ y ∈ (Finset.Ico c₀ (c₀ + ℓ)).filter (fun y ↦ m - y ∉ Finset.Icc (0 : ℤ) N),
            mellinDiffRampKernel u N (m - y) * b y = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by
            rw [Finset.mem_filter] at hy
            have hne0 : m - y ≠ 0 := by have := hm_sub_pos y hy.1; omega
            have hgeN : (N : ℤ) ≤ m - y := by
              have h1' := hm_sub_pos y hy.1
              have hmem := hy.2
              rw [Finset.mem_Icc] at hmem
              omega
            rw [mellinDiffRampKernel_of_ge hgeN hne0, zero_mul]
        rw [hz, add_zero]
      rw [h1, h2]
      refine Finset.sum_bij' (fun k _ ↦ m - k) (fun y _ ↦ m - y) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.2, by simpa using hk.1⟩
      · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.2, by simpa using hy.1⟩
      · intro k _; simp
      · intro y _; simp
      · intro k _; simp
    rw [hbij]
    have hsub0 : ∑ y ∈ Finset.Ico c₀ (c₀ + ℓ), mellinDiffRampKernel u N (m - c₀) * b y = 0 := by
      rw [← Finset.mul_sum, hb_sum, mul_zero]
    rw [← sub_zero (∑ y ∈ Finset.Ico c₀ (c₀ + ℓ), mellinDiffRampKernel u N (m - y) * b y),
      ← hsub0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  set M : ℕ := F_pos.sup (fun m ↦ (m - c₀).natAbs)
  have htail_y : ∀ y ∈ Finset.Ico c₀ (c₀ + ℓ),
      ∑ m ∈ F_pos, ‖mellinDiffRampKernel u N (m - y) - mellinDiffRampKernel u N (m - c₀)‖ ≤
        mellinHormanderBound u := fun y hy ↦ by
    have hy_mem := Finset.mem_Ico.mp hy
    set d : ℤ → ℝ := fun j ↦ ‖mellinDiffRampKernel u N j - mellinDiffRampKernel u N (j + 1)‖
    calc ∑ m ∈ F_pos, ‖mellinDiffRampKernel u N (m - y) - mellinDiffRampKernel u N (m - c₀)‖
        ≤ ∑ m ∈ F_pos, ∑ j ∈ Finset.Ico (m - y) (m - c₀), d j := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          exact norm_kernel_sub_le_sum_Ico u N (by omega)
      _ ≤ ∑ m ∈ F_pos, ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M,
            if j ∈ Finset.Ico (m - y) (m - c₀) then d j else 0 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_ge : c₀ + 2 * (ℓ : ℤ) ≤ m := (Finset.mem_filter.mp hm).2
          have hm_M : (m - c₀).natAbs ≤ M := Finset.le_sup (f := fun m ↦ (m - c₀).natAbs) hm
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ norm_nonneg _)
          have hj_mem : j ∈ Finset.Ico (m - y) (m - c₀) := hj
          rw [Finset.mem_filter, Finset.mem_Icc]
          rw [Finset.mem_Ico] at hj
          exact ⟨⟨by omega, by omega⟩, hj_mem⟩
      _ = ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M, ∑ m ∈ F_pos,
            if j ∈ Finset.Ico (m - y) (m - c₀) then d j else 0 := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M, (ℓ : ℝ) * d j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hsub_m : F_pos.filter (fun m ↦ j ∈ Finset.Ico (m - y) (m - c₀)) ⊆
              Finset.Icc (j + c₀ + 1) (j + y) := fun m hm ↦ by
            rw [Finset.mem_filter, Finset.mem_Ico] at hm
            rw [Finset.mem_Icc]
            omega
          have hcard_m : (F_pos.filter (fun m ↦ j ∈ Finset.Ico (m - y) (m - c₀))).card ≤ ℓ := by
            have hc := Finset.card_le_card hsub_m
            rw [Int.card_Icc] at hc
            omega
          exact_mod_cast hcard_m
      _ = (ℓ : ℝ) * ∑ j ∈ Finset.Icc ((ℓ : ℤ) + 1) M, d j := by rw [← Finset.mul_sum]
      _ ≤ mellinHormanderBound u := hormander_kernel_tail_sum u N ℓ hℓ M
  calc ∑ m ∈ F_pos, ‖mellinDiffConv u N b m‖
      ≤ ∑ m ∈ F_pos, ∑ y ∈ Finset.Ico c₀ (c₀ + ℓ),
          ‖mellinDiffRampKernel u N (m - y) - mellinDiffRampKernel u N (m - c₀)‖ * ‖b y‖ := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [hconv_eq m hm]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
        rw [norm_mul]
    _ = ∑ y ∈ Finset.Ico c₀ (c₀ + ℓ),
          (∑ m ∈ F_pos,
            ‖mellinDiffRampKernel u N (m - y) - mellinDiffRampKernel u N (m - c₀)‖) * ‖b y‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ by rw [Finset.sum_mul]
    _ ≤ ∑ y ∈ Finset.Ico c₀ (c₀ + ℓ), mellinHormanderBound u * ‖b y‖ :=
        Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right (htail_y y hy) (norm_nonneg _)
    _ = mellinHormanderBound u * ∑ y ∈ Finset.Ico c₀ (c₀ + ℓ), ‖b y‖ := by
        rw [← Finset.mul_sum]

/-- Universal degree-4 polynomial-in-$|u|$ constant for the weak $(1, 1)$ bound on
`mellinDiffConvCLM u N`. -/
def mellinWeakOneOneBound (u : ℝ) : ℝ :=
  2 + 8 * mellinDiffSymbolBound u ^ 2 + 4 * mellinHormanderBound u

/-- Definitional unfolding of `MeasureTheory.mellinWeakOneOneBound`. -/
theorem mellinWeakOneOneBound_def (u : ℝ) :
    mellinWeakOneOneBound u =
      2 + 8 * mellinDiffSymbolBound u ^ 2 + 4 * mellinHormanderBound u :=
  rfl

/-- Lower bound `2 ≤ mellinWeakOneOneBound u`. -/
theorem two_le_mellinWeakOneOneBound (u : ℝ) : 2 ≤ mellinWeakOneOneBound u := by
  have h1 := (mellinDiffSymbolBound_pos u).le
  have h2 := mellinHormanderBound_nonneg u
  dsimp [mellinWeakOneOneBound]
  nlinarith [sq_nonneg (mellinDiffSymbolBound u)]

/-- Strict positivity of `mellinWeakOneOneBound u`. -/
theorem mellinWeakOneOneBound_pos (u : ℝ) : 0 < mellinWeakOneOneBound u :=
  zero_lt_two.trans_le (two_le_mellinWeakOneOneBound u)

private lemma weakType_one_mellinDiffConv_finset (u : ℝ) (N : ℕ) {s : ℝ} (hs : 0 < s)
    (g : ℤ → ℂ) (S_supp : Finset ℤ) (hg_supp : ∀ x ∉ S_supp, g x = 0)
    (F : Finset ℤ) (hF : ∀ m ∈ F, s < ‖mellinDiffConv u N g m‖) :
    s * (F.card : ℝ) ≤ mellinWeakOneOneBound u * ∑ x ∈ S_supp, ‖g x‖ := by
  set L1 : ℝ := ∑ x ∈ S_supp, ‖g x‖
  have hL1_nn : 0 ≤ L1 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rcases eq_or_lt_of_le hL1_nn with hL0 | hLpos
  · have hg0 : ∀ x, g x = 0 := fun x ↦ by
      by_cases hx : x ∈ S_supp
      · exact norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).mp
          hL0.symm x hx)
      · exact hg_supp x hx
    have hF0 : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ by
      have hm_lt := hF m hm
      have hconv0 : mellinDiffConv u N g m = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [hg0]
      rw [hconv0, norm_zero] at hm_lt
      linarith
    rw [hF0, Finset.card_empty, Nat.cast_zero, mul_zero, ← hL0, mul_zero]
  set M₀ : ℕ := S_supp.sup Int.natAbs
  set a : ℤ := -(M₀ : ℤ)
  have hpow_ten : Tendsto (fun K : ℕ ↦ (2 ^ K : ℝ)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
    (hpow_ten.eventually_ge_atTop ((2 * M₀ + 1 : ℕ) : ℝ))
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (hpow_ten.eventually_ge_atTop (L1 / s))
  set K : ℕ := max 1 (max K₁ K₂)
  have hK_size : (2 * M₀ + 1 : ℕ) ≤ 2 ^ K := by
    have h1 : ((2 * M₀ + 1 : ℕ) : ℝ) ≤ (2 ^ K : ℝ) :=
      hK₁ K (le_trans (le_max_left K₁ K₂) (le_max_right 1 _))
    exact_mod_cast h1
  have hK_root : L1 ≤ s * (2 ^ K : ℝ) := by
    have h2 : L1 / s ≤ (2 ^ K : ℝ) :=
      hK₂ K (le_trans (le_max_right K₁ K₂) (le_max_right 1 _))
    have hmul : L1 ≤ (2 ^ K : ℝ) * s := (div_le_iff₀ hs).mp h2
    linarith
  have hS_sub_root : S_supp ⊆ dyadicBlock a K 0 := fun x hx ↦ by
    have hxabs : x.natAbs ≤ M₀ := Finset.le_sup hx
    have hpowZ : ((2 * M₀ + 1 : ℕ) : ℤ) ≤ (2 : ℤ) ^ K := by exact_mod_cast hK_size
    rw [dyadicBlock, Finset.mem_Ico]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
    dsimp [a]
    push_cast at hpowZ ⊢
    omega
  have hroot_sum : blockAbsSum a g K 0 = L1 := by
    rw [blockAbsSum, ← Finset.sum_subset hS_sub_root]
    intro x _ hxnot
    rw [hg_supp x hxnot, norm_zero]
  have hroot_le : blockAbsSum a g K 0 ≤ s * (2 ^ K : ℝ) := hroot_sum.symm ▸ hK_root
  set B : Finset (ℕ × ℕ) := czBadCells a s g K
  let Q_set : ℕ × ℕ → Finset ℤ := fun c ↦ dyadicBlock a c.1 c.2
  let Q_double : ℕ × ℕ → Finset ℤ := fun c ↦
    Finset.Ico (a + (c.2 : ℤ) * 2 ^ c.1) (a + (c.2 : ℤ) * 2 ^ c.1 + 2 * (2 ^ c.1 : ℕ))
  let avg : ℕ × ℕ → ℂ := fun c ↦ (1 / ((2 ^ c.1 : ℝ) : ℂ)) * ∑ y ∈ Q_set c, g y
  let g_bad : (ℕ × ℕ) → ℤ → ℂ := fun c y ↦ if y ∈ Q_set c then g y - avg c else 0
  let g_good : ℤ → ℂ := fun x ↦
    if x ∈ dyadicBlock a K 0 then
      if ∃ c ∈ B, x ∈ Q_set c then ∑ c ∈ B, (if x ∈ Q_set c then avg c else 0)
      else g x
    else 0
  have hB_sub_root : ∀ c ∈ B, Q_set c ⊆ dyadicBlock a K 0 := fun c hc ↦ by
    rw [mem_czBadCells_iff] at hc
    exact dyadicBlock_subset_root a hc.1.le hc.2.1
  have hB_disj := czBadCells_pairwiseDisjoint a s g K
  have hdecomp : ∀ x : ℤ, g x = g_good x + ∑ c ∈ B, g_bad c x := fun x ↦ by
    by_cases hx_root : x ∈ dyadicBlock a K 0
    · by_cases hxB : ∃ c ∈ B, x ∈ Q_set c
      · obtain ⟨c₀, hc₀, hxc₀⟩ := hxB
        have hEx : ∃ c ∈ B, x ∈ Q_set c := ⟨c₀, hc₀, hxc₀⟩
        have huniq : ∀ c ∈ B, c ≠ c₀ → x ∉ Q_set c := fun c hc hne hxc ↦
          Finset.disjoint_left.mp (hB_disj hc hc₀ hne) hxc hxc₀
        have hsum_avg : ∑ c ∈ B, (if x ∈ Q_set c then avg c else 0) = avg c₀ := by
          rw [Finset.sum_eq_single c₀]
          · simp [hxc₀]
          · intro c hc hne; simp [huniq c hc hne]
          · intro hc₀'; exact absurd hc₀ hc₀'
        have hsum_bad : ∑ c ∈ B, g_bad c x = g x - avg c₀ := by
          rw [Finset.sum_eq_single c₀]
          · simp [g_bad, hxc₀]
          · intro c hc hne; simp [g_bad, huniq c hc hne]
          · intro hc₀'; exact absurd hc₀ hc₀'
        simp only [g_good, hx_root, hEx, ↓reduceIte, hsum_avg, hsum_bad]
        ring
      · have hsum_bad : ∑ c ∈ B, g_bad c x = 0 :=
          Finset.sum_eq_zero fun c hc ↦ by
            have hnot : x ∉ Q_set c := fun hxc ↦ hxB ⟨c, hc, hxc⟩
            simp [g_bad, hnot]
        simp only [g_good, hx_root, ↓reduceIte, hxB, hsum_bad, add_zero]
    · have hg0 : g x = 0 := hg_supp x (fun hxs ↦ hx_root (hS_sub_root hxs))
      have hsum_bad : ∑ c ∈ B, g_bad c x = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          have hnot : x ∉ Q_set c := fun hxc ↦ hx_root (hB_sub_root c hc hxc)
          simp [g_bad, hnot]
      simp [g_good, hx_root, hg0, hsum_bad]
  have havg_le : ∀ c ∈ B, ‖avg c‖ ≤ 2 * s := fun c hc ↦ by
    have hpow_pos : (0 : ℝ) < (2 ^ c.1 : ℝ) := by positivity
    have hnorm : ‖avg c‖ ≤ (1 / (2 ^ c.1 : ℝ)) * blockAbsSum a g c.1 c.2 := by
      dsimp [avg, blockAbsSum, Q_set]
      rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hpow_pos.le]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    calc ‖avg c‖ ≤ (1 / (2 ^ c.1 : ℝ)) * blockAbsSum a g c.1 c.2 := hnorm
      _ ≤ (1 / (2 ^ c.1 : ℝ)) * (2 * s * (2 ^ c.1 : ℝ)) := by
          gcongr; exact czBadCells_blockAbsSum_le hc
      _ = 2 * s := by field_simp [hpow_pos.ne']
  have hgood_pt : ∀ x : ℤ, ‖g_good x‖ ≤ 2 * s := fun x ↦ by
    by_cases hx_root : x ∈ dyadicBlock a K 0
    · by_cases hxB : ∃ c ∈ B, x ∈ Q_set c
      · obtain ⟨c₀, hc₀, hxc₀⟩ := hxB
        have hEx : ∃ c ∈ B, x ∈ Q_set c := ⟨c₀, hc₀, hxc₀⟩
        have huniq : ∀ c ∈ B, c ≠ c₀ → x ∉ Q_set c := fun c hc hne hxc ↦
          Finset.disjoint_left.mp (hB_disj hc hc₀ hne) hxc hxc₀
        have hsum_avg : ∑ c ∈ B, (if x ∈ Q_set c then avg c else 0) = avg c₀ := by
          rw [Finset.sum_eq_single c₀]
          · simp [hxc₀]
          · intro c hc hne; simp [huniq c hc hne]
          · intro hc₀'; exact absurd hc₀ hc₀'
        simp only [g_good, hx_root, hEx, ↓reduceIte, hsum_avg]
        exact havg_le c₀ hc₀
      · simp only [g_good, hx_root, ↓reduceIte, hxB]
        push Not at hxB
        exact (cz_norm_le_of_notMem hroot_le hx_root hxB).trans (by linarith)
    · simp only [g_good, hx_root, ↓reduceIte, norm_zero]; positivity
  have hgood_L1 : ∑ x ∈ dyadicBlock a K 0, ‖g_good x‖ ≤ L1 := by
    set Ω : Finset ℤ := B.biUnion Q_set
    have hΩ_sub : Ω ⊆ dyadicBlock a K 0 := Finset.biUnion_subset.mpr hB_sub_root
    rw [← Finset.sum_sdiff hΩ_sub]
    have hpart1 : ∑ x ∈ dyadicBlock a K 0 \ Ω, ‖g_good x‖ =
        ∑ x ∈ dyadicBlock a K 0 \ Ω, ‖g x‖ := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_sdiff] at hx
      have hnot : ¬ ∃ c ∈ B, x ∈ Q_set c := fun ⟨c, hc, hxc⟩ ↦
        hx.2 (Finset.mem_biUnion.mpr ⟨c, hc, hxc⟩)
      simp [g_good, hx.1, hnot]
    have hpart2 : ∑ x ∈ Ω, ‖g_good x‖ ≤ ∑ x ∈ Ω, ‖g x‖ := by
      rw [Finset.sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦ hB_disj hc₁ hc₂ hne),
        Finset.sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦ hB_disj hc₁ hc₂ hne)]
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hconst : ∑ x ∈ Q_set c, ‖g_good x‖ = ∑ _x ∈ Q_set c, ‖avg c‖ := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx_root := hB_sub_root c hc hx
        have hEx : ∃ c' ∈ B, x ∈ Q_set c' := ⟨c, hc, hx⟩
        have huniq : ∀ c' ∈ B, c' ≠ c → x ∉ Q_set c' := fun c' hc' hne hxc' ↦
          Finset.disjoint_left.mp (hB_disj hc' hc hne) hxc' hx
        have hsum_avg : ∑ c' ∈ B, (if x ∈ Q_set c' then avg c' else 0) = avg c := by
          rw [Finset.sum_eq_single c]
          · simp [hx]
          · intro c' hc' hne; simp [huniq c' hc' hne]
          · intro hc'; exact absurd hc hc'
        simp only [g_good, hx_root, hEx, ↓reduceIte, hsum_avg]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, dyadicBlock_card]
      have hpow_pos : (0 : ℝ) < (2 ^ c.1 : ℝ) := by positivity
      calc ((2 ^ c.1 : ℕ) : ℝ) * ‖avg c‖
          ≤ ((2 ^ c.1 : ℕ) : ℝ) * ((1 / (2 ^ c.1 : ℝ)) * blockAbsSum a g c.1 c.2) := by
            gcongr
            dsimp [avg, blockAbsSum, Q_set]
            rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hpow_pos.le]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = blockAbsSum a g c.1 c.2 := by push_cast; field_simp [hpow_pos.ne']
    calc ∑ x ∈ dyadicBlock a K 0 \ Ω, ‖g_good x‖ + ∑ x ∈ Ω, ‖g_good x‖
        ≤ ∑ x ∈ dyadicBlock a K 0 \ Ω, ‖g x‖ + ∑ x ∈ Ω, ‖g x‖ :=
          add_le_add hpart1.le hpart2
      _ = ∑ x ∈ dyadicBlock a K 0, ‖g x‖ := Finset.sum_sdiff hΩ_sub
      _ = L1 := hroot_sum
  have hB_card_sum : ∑ c ∈ B, ((2 ^ c.1 : ℕ) : ℝ) ≤ L1 / s := by
    have hterm : ∀ c ∈ B, ((2 ^ c.1 : ℕ) : ℝ) ≤ blockAbsSum a g c.1 c.2 / s := fun c hc ↦ by
      rw [le_div_iff₀ hs]
      have hc' := (mem_czBadCells_iff.mp hc).2.2.1
      push_cast
      linarith
    calc ∑ c ∈ B, ((2 ^ c.1 : ℕ) : ℝ)
        ≤ ∑ c ∈ B, blockAbsSum a g c.1 c.2 / s := Finset.sum_le_sum hterm
      _ = (∑ c ∈ B, ∑ x ∈ Q_set c, ‖g x‖) / s := by rw [← Finset.sum_div]; rfl
      _ = (∑ x ∈ B.biUnion Q_set, ‖g x‖) / s := by
          rw [Finset.sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦ hB_disj hc₁ hc₂ hne)]
      _ ≤ (∑ x ∈ dyadicBlock a K 0, ‖g x‖) / s :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hB_sub_root)
              (fun _ _ _ ↦ norm_nonneg _))
            hs.le
      _ = L1 / s := by rw [show ∑ x ∈ dyadicBlock a K 0, ‖g x‖ = L1 from hroot_sum]
  set F_bad : Finset ℤ := F.filter (fun m ↦ ∃ c ∈ B, m ∈ Q_double c)
  set F_good : Finset ℤ := F.filter (fun m ↦ s / 2 < ‖mellinDiffConv u N g_good m‖)
  set F_tail : Finset ℤ := (F \ F_bad).filter
    (fun m ↦ s / 2 ≤ ‖∑ c ∈ B, mellinDiffConv u N (g_bad c) m‖)
  have hF_cov : F ⊆ F_bad ∪ (F_good ∪ F_tail) := fun m hm ↦ by
    by_cases hmb : m ∈ F_bad
    · exact Finset.mem_union_left _ hmb
    · refine Finset.mem_union_right _ ?_
      have hm_sdiff : m ∈ F \ F_bad := Finset.mem_sdiff.mpr ⟨hm, hmb⟩
      have hconv_split : mellinDiffConv u N g m =
          mellinDiffConv u N g_good m + ∑ c ∈ B, mellinDiffConv u N (g_bad c) m := by
        have hfn : g = g_good + ∑ c ∈ B, g_bad c := funext fun x ↦ by
          simpa only [Pi.add_apply, Finset.sum_apply] using hdecomp x
        rw [hfn, mellinDiffConv_add]
        congr 1
        exact mellinDiffConv_sum B u N g_bad m
      have hgt := hF m hm
      rw [hconv_split] at hgt
      have htri : ‖mellinDiffConv u N g_good m + ∑ c ∈ B, mellinDiffConv u N (g_bad c) m‖ ≤
          ‖mellinDiffConv u N g_good m‖ + ‖∑ c ∈ B, mellinDiffConv u N (g_bad c) m‖ :=
        norm_add_le _ _
      by_cases hmg : s / 2 < ‖mellinDiffConv u N g_good m‖
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hmg⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm_sdiff, ?_⟩)
        linarith
  have hbad_bd : s * (F_bad.card : ℝ) ≤ 2 * L1 := by
    have hsub_bad : F_bad ⊆ B.biUnion Q_double := fun m hm ↦ by
      rw [Finset.mem_biUnion]
      exact (Finset.mem_filter.mp hm).2
    have hcard_bad : (F_bad.card : ℝ) ≤ ∑ c ∈ B, 2 * ((2 ^ c.1 : ℕ) : ℝ) := by
      have h1 : F_bad.card ≤ (B.biUnion Q_double).card := Finset.card_le_card hsub_bad
      have h2 : (B.biUnion Q_double).card ≤ ∑ c ∈ B, (Q_double c).card := Finset.card_biUnion_le
      have h3 : ∀ c ∈ B, (Q_double c).card = 2 * 2 ^ c.1 := fun c _ ↦ by
        dsimp [Q_double]
        rw [Int.card_Ico]
        have hd : a + (c.2 : ℤ) * 2 ^ c.1 + 2 * (2 : ℤ) ^ c.1 - (a + (c.2 : ℤ) * 2 ^ c.1) =
            ((2 * 2 ^ c.1 : ℕ) : ℤ) := by push_cast; ring
        rw [hd, Int.toNat_natCast]
      calc (F_bad.card : ℝ) ≤ ((B.biUnion Q_double).card : ℝ) := by exact_mod_cast h1
        _ ≤ ((∑ c ∈ B, (Q_double c).card : ℕ) : ℝ) := by exact_mod_cast h2
        _ = ∑ c ∈ B, 2 * ((2 ^ c.1 : ℕ) : ℝ) := by
            push_cast
            refine Finset.sum_congr rfl fun c hc ↦ ?_
            exact_mod_cast h3 c hc
    calc s * (F_bad.card : ℝ)
        ≤ s * ∑ c ∈ B, 2 * ((2 ^ c.1 : ℕ) : ℝ) := by gcongr
      _ = 2 * s * ∑ c ∈ B, ((2 ^ c.1 : ℕ) : ℝ) := by rw [← Finset.mul_sum]; ring
      _ ≤ 2 * s * (L1 / s) := by gcongr
      _ = 2 * L1 := by field_simp [hs.ne']
  have hgood_bd : s * (F_good.card : ℝ) ≤ 8 * mellinDiffSymbolBound u ^ 2 * L1 := by
    set M₁ : ℕ := max (F_good.sup Int.natAbs) (max M₀ ((dyadicBlock a K 0).sup Int.natAbs))
    have hFg_sub : F_good ⊆ Finset.Icc (-(M₁ : ℤ)) M₁ := fun m hm ↦ by
      have hle : m.natAbs ≤ F_good.sup Int.natAbs := Finset.le_sup hm
      rw [Finset.mem_Icc]
      omega
    have hroot_sub_M1 : dyadicBlock a K 0 ⊆ Finset.Icc (-(M₁ : ℤ) - N) M₁ := fun x hx ↦ by
      have hle : x.natAbs ≤ (dyadicBlock a K 0).sup Int.natAbs := Finset.le_sup hx
      rw [Finset.mem_Icc]
      omega
    have hgood_supp : ∀ n ∉ Finset.Icc (-(M₁ : ℤ) - N) M₁, g_good n = 0 := fun n hn ↦ by
      have hnot : n ∉ dyadicBlock a K 0 := fun hnx ↦ hn (hroot_sub_M1 hnx)
      simp [g_good, hnot]
    have hL2_good : ∑ n ∈ Finset.Icc (-(M₁ : ℤ) - N) M₁, ‖g_good n‖ ^ 2 ≤ 2 * s * L1 := by
      have hsub_sum : ∑ n ∈ Finset.Icc (-(M₁ : ℤ) - N) M₁, ‖g_good n‖ ^ 2 =
          ∑ n ∈ dyadicBlock a K 0, ‖g_good n‖ ^ 2 := by
        rw [← Finset.sum_subset hroot_sub_M1]
        intro n _ hn
        simp [g_good, hn]
      rw [hsub_sum]
      calc ∑ n ∈ dyadicBlock a K 0, ‖g_good n‖ ^ 2
          ≤ ∑ n ∈ dyadicBlock a K 0, (2 * s) * ‖g_good n‖ := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hgood_pt n) (norm_nonneg _)
        _ = (2 * s) * ∑ n ∈ dyadicBlock a K 0, ‖g_good n‖ := by rw [Finset.mul_sum]
        _ ≤ (2 * s) * L1 := by gcongr
    have hl2_conv := sum_sq_mellinDiffConv_le_of_finset u N M₁ g_good
    have hcheb : (s / 2) ^ 2 * (F_good.card : ℝ) ≤
        mellinDiffSymbolBound u ^ 2 * (2 * s * L1) := by
      calc (s / 2) ^ 2 * (F_good.card : ℝ)
          = ∑ _m ∈ F_good, (s / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ F_good, ‖mellinDiffConv u N g_good m‖ ^ 2 := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm' := (Finset.mem_filter.mp hm).2
            exact pow_le_pow_left₀ (by positivity) hm'.le 2
        _ ≤ ∑ m ∈ Finset.Icc (-(M₁ : ℤ)) M₁, ‖mellinDiffConv u N g_good m‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hFg_sub (fun _ _ _ ↦ sq_nonneg _)
        _ ≤ mellinDiffSymbolBound u ^ 2 * ∑ n ∈ Finset.Icc (-(M₁ : ℤ) - N) M₁, ‖g_good n‖ ^ 2 :=
            hl2_conv
        _ ≤ mellinDiffSymbolBound u ^ 2 * (2 * s * L1) := by gcongr
    have h4 : s * (F_good.card : ℝ) * s = 4 * ((s / 2) ^ 2 * (F_good.card : ℝ)) := by ring
    nlinarith
  have htail_bd : s * (F_tail.card : ℝ) ≤ 4 * mellinHormanderBound u * L1 := by
    have hsum_bad : ∑ c ∈ B, ∑ y ∈ Q_set c, ‖g_bad c y‖ ≤ 2 * L1 := by
      have hterm : ∀ c ∈ B,
          ∑ y ∈ Q_set c, ‖g_bad c y‖ ≤ 2 * blockAbsSum a g c.1 c.2 := fun c hc ↦ by
        calc ∑ y ∈ Q_set c, ‖g_bad c y‖
            ≤ ∑ y ∈ Q_set c, (‖g y‖ + ‖avg c‖) := by
              refine Finset.sum_le_sum fun y hy ↦ ?_
              simp only [g_bad, hy, ↓reduceIte]
              exact norm_sub_le _ _
          _ = blockAbsSum a g c.1 c.2 + (Q_set c).card * ‖avg c‖ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; rfl
          _ ≤ blockAbsSum a g c.1 c.2 + blockAbsSum a g c.1 c.2 := by
              gcongr
              dsimp [Q_set, avg, blockAbsSum]
              rw [dyadicBlock_card]
              have hpow_pos : (0 : ℝ) < (2 ^ c.1 : ℝ) := by positivity
              calc ((2 ^ c.1 : ℕ) : ℝ) *
                    ‖(1 / ((2 ^ c.1 : ℝ) : ℂ)) * ∑ y ∈ dyadicBlock a c.1 c.2, g y‖
                  ≤ ((2 ^ c.1 : ℕ) : ℝ) *
                      ((1 / (2 ^ c.1 : ℝ)) * ∑ y ∈ dyadicBlock a c.1 c.2, ‖g y‖) := by
                    gcongr
                    rw [norm_mul, norm_div, norm_one, Complex.norm_real,
                      Real.norm_of_nonneg hpow_pos.le]
                    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
                _ = ∑ y ∈ dyadicBlock a c.1 c.2, ‖g y‖ := by
                    push_cast; field_simp [hpow_pos.ne']
          _ = 2 * blockAbsSum a g c.1 c.2 := by ring
      calc ∑ c ∈ B, ∑ y ∈ Q_set c, ‖g_bad c y‖
          ≤ ∑ c ∈ B, 2 * blockAbsSum a g c.1 c.2 := Finset.sum_le_sum hterm
        _ = 2 * ∑ c ∈ B, ∑ x ∈ Q_set c, ‖g x‖ := by rw [← Finset.mul_sum]; rfl
        _ = 2 * ∑ x ∈ B.biUnion Q_set, ‖g x‖ := by
            rw [Finset.sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦ hB_disj hc₁ hc₂ hne)]
        _ ≤ 2 * ∑ x ∈ dyadicBlock a K 0, ‖g x‖ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hB_sub_root)
                (fun _ _ _ ↦ norm_nonneg _))
              zero_le_two
        _ = 2 * L1 := by rw [show ∑ x ∈ dyadicBlock a K 0, ‖g x‖ = L1 from hroot_sum]
    have hcheb : (s / 2) * (F_tail.card : ℝ) ≤ 2 * mellinHormanderBound u * L1 := by
      calc (s / 2) * (F_tail.card : ℝ)
          = ∑ _m ∈ F_tail, (s / 2) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ F_tail, ‖∑ c ∈ B, mellinDiffConv u N (g_bad c) m‖ :=
            Finset.sum_le_sum fun m hm ↦ (Finset.mem_filter.mp hm).2
        _ ≤ ∑ m ∈ F_tail, ∑ c ∈ B, ‖mellinDiffConv u N (g_bad c) m‖ :=
            Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
        _ = ∑ c ∈ B, ∑ m ∈ F_tail, ‖mellinDiffConv u N (g_bad c) m‖ := Finset.sum_comm
        _ ≤ ∑ c ∈ B, mellinHormanderBound u * ∑ y ∈ Q_set c, ‖g_bad c y‖ := by
            refine Finset.sum_le_sum fun c hc ↦ ?_
            set c₀ : ℤ := a + (c.2 : ℤ) * 2 ^ c.1
            set ℓ : ℕ := 2 ^ c.1
            have hℓ : 1 ≤ ℓ := Nat.one_le_pow _ _ (by norm_num)
            have hQ_eq : Q_set c = Finset.Ico c₀ (c₀ + ℓ) := by
              dsimp [Q_set, dyadicBlock, c₀, ℓ]; congr 1; ring
            have hQd_eq : Q_double c = Finset.Ico c₀ (c₀ + 2 * ℓ) := by
              dsimp [Q_double, c₀, ℓ]
            have hb_supp : ∀ y, y ∉ Finset.Ico c₀ (c₀ + ℓ) → g_bad c y = 0 := fun y hy ↦ by
              rw [← hQ_eq] at hy; simp [g_bad, hy]
            have hb_sum : ∑ y ∈ Finset.Ico c₀ (c₀ + ℓ), g_bad c y = 0 := by
              rw [← hQ_eq]
              have h1 : ∑ y ∈ Q_set c, g_bad c y = ∑ y ∈ Q_set c, (g y - avg c) :=
                Finset.sum_congr rfl fun y hy ↦ by simp [g_bad, hy]
              rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
              dsimp [avg, Q_set]
              rw [dyadicBlock_card]
              have hpow_ne : ((2 ^ c.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
              push_cast
              field_simp [hpow_ne]
              ring
            have hF_disj : ∀ m ∈ F_tail, m ∉ Finset.Ico c₀ (c₀ + 2 * ℓ) := fun m hm hmQ ↦ by
              have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2
              apply hnot
              refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1,
                ⟨c, hc, ?_⟩⟩
              rwa [hQd_eq]
            simpa only [← hQ_eq] using sum_norm_mellinDiffConv_bad_outside_le u N c₀ ℓ hℓ
              (g_bad c) hb_supp hb_sum F_tail hF_disj
        _ = mellinHormanderBound u * ∑ c ∈ B, ∑ y ∈ Q_set c, ‖g_bad c y‖ := by
            rw [← Finset.mul_sum]
        _ ≤ mellinHormanderBound u * (2 * L1) := by
            gcongr; exact mellinHormanderBound_nonneg u
        _ = 2 * mellinHormanderBound u * L1 := by ring
    linarith
  have hcard_union : (F.card : ℝ) ≤ (F_bad.card : ℝ) + (F_good.card : ℝ) + (F_tail.card : ℝ) := by
    have h1 : F.card ≤ F_bad.card + (F_good ∪ F_tail).card :=
      (Finset.card_le_card hF_cov).trans (Finset.card_union_le _ _)
    have h2 : (F_good ∪ F_tail).card ≤ F_good.card + F_tail.card := Finset.card_union_le _ _
    have h3 : F.card ≤ F_bad.card + F_good.card + F_tail.card := by omega
    exact_mod_cast h3
  calc s * (F.card : ℝ)
      ≤ s * ((F_bad.card : ℝ) + (F_good.card : ℝ) + (F_tail.card : ℝ)) := by gcongr
    _ = s * (F_bad.card : ℝ) + s * (F_good.card : ℝ) + s * (F_tail.card : ℝ) := by ring
    _ ≤ 2 * L1 + 8 * mellinDiffSymbolBound u ^ 2 * L1 + 4 * mellinHormanderBound u * L1 :=
        add_le_add (add_le_add hbad_bd hgood_bd) htail_bd
    _ = mellinWeakOneOneBound u * L1 := by dsimp [mellinWeakOneOneBound]; ring

/-- Uniform weak type $(1, 1)$ inequality for `mellinDiffConvCLM u N`. -/
theorem weakType_one_mellinDiffConvCLM (u : ℝ) (N : ℕ)
    (g : Lp ℂ 2 (Measure.count : Measure ℤ)) (s : ℝ≥0∞) :
    s ^ (1 : ℝ) * Measure.count {y : ℤ | s < ‖mellinDiffConvCLM u N g y‖ₑ} ≤
      ENNReal.ofReal (mellinWeakOneOneBound u) *
        ∫⁻ x, ‖g x‖ₑ ∂(Measure.count : Measure ℤ) := by
  rw [ENNReal.rpow_one]
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rcases eq_or_ne s ⊤ with rfl | hstop
  · have hempty : {y : ℤ | (⊤ : ℝ≥0∞) < ‖mellinDiffConvCLM u N g y‖ₑ} = ∅ := by
      ext y; simp
    rw [hempty, measure_empty, mul_zero]; exact bot_le
  set L1_en : ℝ≥0∞ := ∫⁻ x, ‖g x‖ₑ ∂(Measure.count : Measure ℤ)
  rcases eq_or_ne L1_en ⊤ with hLtop | hLne
  · rw [hLtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mellinWeakOneOneBound_pos u)).ne']
    exact le_top
  set s₀ : ℝ := s.toReal
  have hs₀ : 0 < s₀ := ENNReal.toReal_pos hs0 hstop
  have hs_eq : ENNReal.ofReal s₀ = s := ENNReal.ofReal_toReal hstop
  have hfin_bound : ∀ F : Finset ℤ,
      (F : Set ℤ) ⊆ {y : ℤ | s < ‖mellinDiffConvCLM u N g y‖ₑ} →
      s * (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (mellinWeakOneOneBound u) * L1_en := fun F hF ↦ by
    set M : ℕ := F.sup Int.natAbs + N
    set S_supp : Finset ℤ := Finset.Icc (-(M : ℤ)) M
    set g_trunc : ℤ → ℂ := fun x ↦ if x ∈ S_supp then (g : ℤ → ℂ) x else 0
    have hF_real : ∀ m ∈ F, s₀ < ‖mellinDiffConv u N g_trunc m‖ := fun m hm ↦ by
      have hmE : s < ‖mellinDiffConvCLM u N g m‖ₑ := hF hm
      have hconv_eq : mellinDiffConv u N g_trunc m = mellinDiffConv u N (g : ℤ → ℂ) m := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hmk : m - k ∈ S_supp := by
          have hmle : m.natAbs ≤ F.sup Int.natAbs := Finset.le_sup hm
          have hkle := Finset.mem_Icc.mp hk
          rw [Finset.mem_Icc]
          omega
        simp [g_trunc, hmk]
      rw [mellinDiffConvCLM_coeFn, ← hconv_eq, ← hs_eq, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs₀.le] at hmE
      exact hmE
    have htrunc_supp : ∀ x ∉ S_supp, g_trunc x = 0 := fun x hx ↦ by simp [g_trunc, hx]
    have hweak := weakType_one_mellinDiffConv_finset u N hs₀ g_trunc S_supp htrunc_supp F hF_real
    have hL1_sum : ENNReal.ofReal (∑ x ∈ S_supp, ‖g_trunc x‖) ≤ L1_en := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
      have hpt : ∑ x ∈ S_supp, ENNReal.ofReal ‖g_trunc x‖ = ∑ x ∈ S_supp, ‖(g : ℤ → ℂ) x‖ₑ := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [g_trunc, hx, ofReal_norm]
      rw [hpt, show L1_en = ∑' x : ℤ, ‖(g : ℤ → ℂ) x‖ₑ by simp [L1_en, lintegral_count]]
      exact sum_le_tsum _
    calc s * (F.card : ℝ≥0∞)
        = ENNReal.ofReal (s₀ * (F.card : ℝ)) := by
          rw [← hs_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hs₀.le]
      _ ≤ ENNReal.ofReal (mellinWeakOneOneBound u * ∑ x ∈ S_supp, ‖g_trunc x‖) :=
          ENNReal.ofReal_le_ofReal hweak
      _ = ENNReal.ofReal (mellinWeakOneOneBound u) * ENNReal.ofReal (∑ x ∈ S_supp, ‖g_trunc x‖) :=
          ENNReal.ofReal_mul (mellinWeakOneOneBound_pos u).le
      _ ≤ ENNReal.ofReal (mellinWeakOneOneBound u) * L1_en := by gcongr
  set E : Set ℤ := {y : ℤ | s < ‖mellinDiffConvCLM u N g y‖ₑ}
  by_cases hfin : E.Finite
  · simpa [Measure.count_apply_finite E hfin] using
      hfin_bound hfin.toFinset (by simp)
  · exfalso
    have hinf : E.Infinite := hfin
    have hRtop : ENNReal.ofReal (mellinWeakOneOneBound u) * L1_en < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLne.lt_top
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hRtop.ne hs0)
    obtain ⟨F, hFE, hFcard⟩ := hinf.exists_subset_card_eq n
    have hle := hfin_bound F hFE
    rw [hFcard] at hle
    have hmul : (ENNReal.ofReal (mellinWeakOneOneBound u) * L1_en) < s * (n : ℝ≥0∞) := by
      rw [ENNReal.div_lt_iff (Or.inl hs0) (Or.inl hstop), mul_comm (n : ℝ≥0∞) s] at hn
      exact hn
    exact (hle.trans_lt hmul).false

/-! ### 4. Marcinkiewicz Interpolation on $\ell^q(\mathbb{Z})$ ($1 < q \le 2$) -/

/-- Universal constant for the $\ell^q(\mathbb{Z})$ bound on `mellinTotalConv u N`
for $1 < q \le 2$. -/
def mellinTotalConvConst (q u : ℝ) : ℝ :=
  if q = 2 then mellinDiffSymbolBound u + 1
  else
    (max 0 (q / (q - 1) * (2 * mellinWeakOneOneBound u) +
      q / (2 - q) * (4 * mellinDiffSymbolBound u ^ 2))) ^ (1 / q) + 1

/-- Definitional unfolding of `MeasureTheory.mellinTotalConvConst`. -/
theorem mellinTotalConvConst_def (q u : ℝ) :
    mellinTotalConvConst q u =
      if q = 2 then mellinDiffSymbolBound u + 1
      else
        (max 0 (q / (q - 1) * (2 * mellinWeakOneOneBound u) +
          q / (2 - q) * (4 * mellinDiffSymbolBound u ^ 2))) ^ (1 / q) + 1 :=
  rfl

/-- Lower bound `1 ≤ mellinTotalConvConst q u`. -/
theorem one_le_mellinTotalConvConst (q u : ℝ) : 1 ≤ mellinTotalConvConst q u := by
  dsimp [mellinTotalConvConst]
  split_ifs
  · linarith [(mellinDiffSymbolBound_pos u).le]
  · have hnn : 0 ≤ (max 0 (q / (q - 1) * (2 * mellinWeakOneOneBound u) +
        q / (2 - q) * (4 * mellinDiffSymbolBound u ^ 2))) ^ (1 / q) :=
      Real.rpow_nonneg (le_max_left 0 _) (1 / q)
    linarith

/-- Polynomial-in-$|u|$ coefficient for `mellinTotalConvConst q u`. -/
def mellinTotalConvPolyConst (q : ℝ) : ℝ :=
  if q = 2 then 15
  else (max 0 (q / (q - 1) * 3236 + q / (2 - q) * 784)) ^ (1 / q) + 1

/-- Definitional unfolding of `MeasureTheory.mellinTotalConvPolyConst`. -/
theorem mellinTotalConvPolyConst_def (q : ℝ) :
    mellinTotalConvPolyConst q =
      if q = 2 then 15
      else (max 0 (q / (q - 1) * 3236 + q / (2 - q) * 784)) ^ (1 / q) + 1 :=
  rfl

/-- Strict positivity of `mellinTotalConvPolyConst q`. -/
theorem mellinTotalConvPolyConst_pos (q : ℝ) : 0 < mellinTotalConvPolyConst q := by
  dsimp [mellinTotalConvPolyConst]
  split_ifs
  · norm_num
  · have := Real.rpow_nonneg (le_max_left 0 (q / (q - 1) * 3236 + q / (2 - q) * 784)) (1 / q)
    linarith

/-- Quartic-in-$|u|$ growth bound `mellinTotalConvConst q u ≤ P_q (1 + |u|)^4` ($1 < q \le 2$). -/
theorem mellinTotalConvConst_le {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (u : ℝ) :
    mellinTotalConvConst q u ≤ mellinTotalConvPolyConst q * (1 + |u|) ^ 4 := by
  have hu1 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have hu_sq : (1 + |u|) ^ 2 ≤ (1 + |u|) ^ 4 := by
    have : 1 ≤ (1 + |u|) ^ 2 := one_le_pow₀ hu1
    nlinarith
  have hu_one : 1 ≤ (1 + |u|) ^ 4 := one_le_pow₀ hu1
  have hB : mellinDiffSymbolBound u ≤ 14 * (1 + |u|) ^ 2 := by
    rw [mellinDiffSymbolBound_def]
    have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith [abs_nonneg u]
  rcases hq2.eq_or_lt with rfl | hq_lt
  · rw [mellinTotalConvConst, mellinTotalConvPolyConst, ite_eq_left rfl, ite_eq_left rfl]
    calc mellinDiffSymbolBound u + 1
        ≤ 14 * (1 + |u|) ^ 2 + 1 := by linarith
      _ ≤ 14 * (1 + |u|) ^ 4 + (1 + |u|) ^ 4 := by gcongr
      _ = 15 * (1 + |u|) ^ 4 := by ring
  · have hq0 : 0 < q := zero_lt_one.trans hq1
    have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
    have h2mq : 0 < 2 - q := sub_pos.mpr hq_lt
    have hB_sq : mellinDiffSymbolBound u ^ 2 ≤ 196 * (1 + |u|) ^ 4 := by
      have h1 : mellinDiffSymbolBound u ^ 2 ≤ (14 * (1 + |u|) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (mellinDiffSymbolBound_pos u).le hB 2
      linarith [show (14 * (1 + |u|) ^ 2) ^ 2 = 196 * (1 + |u|) ^ 4 by ring]
    have hH : mellinHormanderBound u ≤ 12 * (1 + |u|) ^ 2 := by
      dsimp [mellinHormanderBound]
      have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
      nlinarith [abs_nonneg u]
    have hW : mellinWeakOneOneBound u ≤ 1618 * (1 + |u|) ^ 4 := by
      dsimp [mellinWeakOneOneBound]
      calc 2 + 8 * mellinDiffSymbolBound u ^ 2 + 4 * mellinHormanderBound u
          ≤ 2 * (1 + |u|) ^ 4 + 8 * (196 * (1 + |u|) ^ 4) + 4 * (12 * (1 + |u|) ^ 4) := by
            refine add_le_add (add_le_add (by linarith) (by gcongr)) ?_
            have hH4 : mellinHormanderBound u ≤ 12 * (1 + |u|) ^ 4 :=
              hH.trans (by gcongr)
            gcongr
        _ = 1618 * (1 + |u|) ^ 4 := by ring
    have hq_ne : q ≠ 2 := hq_lt.ne
    rw [mellinTotalConvConst, mellinTotalConvPolyConst, ite_eq_right hq_ne, ite_eq_right hq_ne]
    set Cq : ℝ := q / (q - 1) * 3236 + q / (2 - q) * 784
    have hCq_nn : 0 ≤ Cq := by positivity
    have hinner : max 0 (q / (q - 1) * (2 * mellinWeakOneOneBound u) +
        q / (2 - q) * (4 * mellinDiffSymbolBound u ^ 2)) ≤ Cq * (1 + |u|) ^ 4 := by
      refine max_le (mul_nonneg hCq_nn (by positivity)) ?_
      calc q / (q - 1) * (2 * mellinWeakOneOneBound u) +
            q / (2 - q) * (4 * mellinDiffSymbolBound u ^ 2)
          ≤ q / (q - 1) * (2 * (1618 * (1 + |u|) ^ 4)) +
            q / (2 - q) * (4 * (196 * (1 + |u|) ^ 4)) := by gcongr
        _ = Cq * (1 + |u|) ^ 4 := by dsimp [Cq]; ring
    have hrpow_u : ((1 + |u|) ^ 4) ^ (1 / q) ≤ (1 + |u|) ^ 4 := by
      rw [show (1 + |u|) ^ 4 = (1 + |u|) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
      have : 4 * (1 / q) ≤ 4 * 1 := by
        gcongr; exact (div_le_one hq0).mpr hq1.le
      linarith
    have hmul_rpow : (Cq * (1 + |u|) ^ 4) ^ (1 / q) = Cq ^ (1 / q) * ((1 + |u|) ^ 4) ^ (1 / q) :=
      Real.mul_rpow hCq_nn (by positivity)
    calc (max 0 (q / (q - 1) * (2 * mellinWeakOneOneBound u) +
            q / (2 - q) * (4 * mellinDiffSymbolBound u ^ 2))) ^ (1 / q) + 1
        ≤ (Cq * (1 + |u|) ^ 4) ^ (1 / q) + 1 := by gcongr
      _ = Cq ^ (1 / q) * ((1 + |u|) ^ 4) ^ (1 / q) + 1 := by rw [hmul_rpow]
      _ ≤ Cq ^ (1 / q) * (1 + |u|) ^ 4 + (1 + |u|) ^ 4 := by
          refine add_le_add ?_ hu_one
          exact mul_le_mul_of_nonneg_left hrpow_u (Real.rpow_nonneg hCq_nn _)
      _ = (max 0 Cq ^ (1 / q) + 1) * (1 + |u|) ^ 4 := by
          rw [max_eq_right hCq_nn]; ring

private lemma eLpNorm_two_le_eLpNorm_count {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) (g : ℤ → ℂ) :
    eLpNorm g 2 (Measure.count : Measure ℤ) ≤
      eLpNorm g (ENNReal.ofReal q) (Measure.count : Measure ℤ) := by
  set S : ℝ≥0∞ := eLpNorm g (ENNReal.ofReal q) (Measure.count : Measure ℤ)
  rcases eq_or_ne S ⊤ with htop | hne_top
  · simp [htop]
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_ne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : AEStronglyMeasurable g (Measure.count : Measure ℤ) :=
    (measurable_of_countable _).aestronglyMeasurable
  have hS_eq : S = (∑' x : ℤ, ‖g x‖ₑ ^ q) ^ (1 / q) := by
    dsimp [S]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_ne_top hm, ENNReal.toReal_ofReal hq0.le,
      lintegral_count]
  have hS_pow : ∑' x : ℤ, ‖g x‖ₑ ^ q = S ^ q := by
    rw [hS_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hpt_le : ∀ x : ℤ, ‖g x‖ₑ ≤ S := fun x ↦ by
    have h1 : ‖g x‖ₑ ^ q ≤ ∑' y : ℤ, ‖g y‖ₑ ^ q := by
      simpa using sum_le_tsum ({x} : Finset ℤ) (f := fun y : ℤ ↦ ‖g y‖ₑ ^ q)
    rw [hS_pow] at h1
    exact (ENNReal.rpow_le_rpow_iff hq0).mp h1
  have h2_le : ∑' x : ℤ, ‖g x‖ₑ ^ (2 : ℝ) ≤ S ^ (2 : ℝ) := by
    have hterm : ∀ x : ℤ, ‖g x‖ₑ ^ (2 : ℝ) ≤ ‖g x‖ₑ ^ q * S ^ (2 - q) := fun x ↦ by
      conv_lhs =>
        rw [show (2 : ℝ) = q + (2 - q) by ring,
          ENNReal.rpow_add_of_nonneg q (2 - q) hq0.le (sub_nonneg.mpr hq2)]
      gcongr
      exact hpt_le x
    calc ∑' x : ℤ, ‖g x‖ₑ ^ (2 : ℝ)
        ≤ ∑' x : ℤ, ‖g x‖ₑ ^ q * S ^ (2 - q) := tsum_le_tsum hterm
      _ = (∑' x : ℤ, ‖g x‖ₑ ^ q) * S ^ (2 - q) := ENNReal.tsum_mul_right
      _ = S ^ q * S ^ (2 - q) := by rw [hS_pow]
      _ = S ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg q (2 - q) hq0.le (sub_nonneg.mpr hq2), add_sub_cancel]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    ENNReal.toReal_ofNat, lintegral_count]
  calc (∑' x : ℤ, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ (S ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow h2_le (by norm_num)
    _ = S := by rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]

/-- Uniform $\ell^q(\mathbb{Z})$ convolution bound for `mellinTotalConv u N` ($1 < q \le 2$). -/
theorem eLpNorm_mellinTotalConv_le {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (u : ℝ) (N : ℕ)
    (g : ℤ → ℂ) :
    eLpNorm (mellinTotalConv u N g) (ENNReal.ofReal q) (Measure.count : Measure ℤ) ≤
      ENNReal.ofReal (mellinTotalConvConst q u) *
        eLpNorm g (ENNReal.ofReal q) (Measure.count : Measure ℤ) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq_ge1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq1.le
  have htotal_eq : mellinTotalConv u N g = mellinDiffConv u N g +
      (fun m : ℤ ↦ ∑ k ∈ Finset.Icc (0 : ℤ) N, mellinRampDiffKernel u N k * g (m - k)) := by
    ext m
    simp only [mellinTotalConv_def, mellinDiffConv_def, Pi.add_apply, mellinTotalKernel_eq_add,
      add_mul, Finset.sum_add_distrib]
  have hramp := eLpNorm_mellinRampDiffConv_le u N hq_ge1 g
  have hdiff_le : eLpNorm (mellinDiffConv u N g) (ENNReal.ofReal q) (Measure.count : Measure ℤ) ≤
      ENNReal.ofReal (mellinTotalConvConst q u - 1) *
        eLpNorm g (ENNReal.ofReal q) (Measure.count : Measure ℤ) := by
    rcases hq2.eq_or_lt with rfl | hq_lt
    · have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have hc2 : mellinTotalConvConst 2 u - 1 = mellinDiffSymbolBound u := by
        simp [mellinTotalConvConst]
      rw [h2, hc2]
      exact eLpNorm_mellinDiffConv_two_le u N g
    · rcases eq_or_ne (eLpNorm g (ENNReal.ofReal q) Measure.count) ⊤ with htop | hne_top
      · have hpos : 0 < mellinTotalConvConst q u - 1 := by
          have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
          have h2mq : 0 < 2 - q := sub_pos.mpr hq_lt
          have hW := mellinWeakOneOneBound_pos u
          have hB := (mellinDiffSymbolBound_pos u).le
          dsimp [mellinTotalConvConst]
          rw [ite_eq_right hq_lt.ne, add_sub_cancel_right]
          refine Real.rpow_pos_of_pos (lt_max_iff.mpr (Or.inr ?_)) _
          positivity
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
        exact le_top
      · have hg2 : MemLp g 2 (Measure.count : Measure ℤ) :=
          (eLpNorm_two_le_eLpNorm_count hq0 hq2 g).trans_lt hne_top.lt_top
        have hmarc := ContinuousLinearMap.eLpNorm_le_of_rpow_mul_meas_lt_le
          (mellinDiffConvCLM u N) zero_lt_one
          (show (1 : ℝ≥0∞) < ENNReal.ofReal q by
            rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hq0).mpr hq1)
          (show ENNReal.ofReal q < 2 by
            rw [← ENNReal.ofReal_ofNat]
            exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hq_lt)
          ENNReal.ofNat_ne_top (fun f s ↦ by simpa using weakType_one_mellinDiffConvCLM u N f s)
          (hg2.toLp g)
        have hT_eq : ((mellinDiffConvCLM u N (hg2.toLp g) : Lp ℂ 2 Measure.count) : ℤ → ℂ) =
            mellinDiffConv u N g := by
          rw [mellinDiffConvCLM_coeFn, ae_eq_iff_eq_count.mp hg2.coeFn_toLp]
        rw [hT_eq, eLpNorm_congr_ae hg2.coeFn_toLp] at hmarc
        refine hmarc.trans ?_
        gcongr
        have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
        have h2mq : 0 < 2 - q := sub_pos.mpr hq_lt
        have hW := mellinWeakOneOneBound_pos u
        have hB := (mellinDiffSymbolBound_pos u).le
        have hop : ‖mellinDiffConvCLM u N‖ₑ ≤ ENNReal.ofReal (mellinDiffSymbolBound u) := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_mellinDiffConvCLM_le u N)
        have hc_eq : mellinTotalConvConst q u - 1 =
            (q / (q - 1) * (2 * mellinWeakOneOneBound u) +
              q / (2 - q) * (4 * mellinDiffSymbolBound u ^ 2)) ^ (1 / q) := by
          dsimp [mellinTotalConvConst]
          rw [ite_eq_right hq_lt.ne, add_sub_cancel_right, max_eq_right (by positivity)]
        rw [hc_eq, ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_one, ENNReal.toReal_ofNat]
        calc (ENNReal.ofReal (q / (q - 1)) *
                (2 ^ (1 : ℝ) * ENNReal.ofReal (mellinWeakOneOneBound u)) +
              ENNReal.ofReal (q / (2 - q)) *
                (2 ^ (2 : ℝ) * ‖mellinDiffConvCLM u N‖ₑ ^ (2 : ℝ))) ^ (1 / q)
            ≤ (ENNReal.ofReal (q / (q - 1)) *
                  (2 ^ (1 : ℝ) * ENNReal.ofReal (mellinWeakOneOneBound u)) +
                ENNReal.ofReal (q / (2 - q)) *
                  (2 ^ (2 : ℝ) * ENNReal.ofReal (mellinDiffSymbolBound u) ^ (2 : ℝ))) ^
                (1 / q) := by
              gcongr
          _ = ENNReal.ofReal ((q / (q - 1) * (2 * mellinWeakOneOneBound u) +
                q / (2 - q) * (4 * mellinDiffSymbolBound u ^ 2)) ^ (1 / q)) := by
              have hterm1 : ENNReal.ofReal (q / (q - 1)) *
                  ((2 : ℝ≥0∞) ^ (1 : ℝ) * ENNReal.ofReal (mellinWeakOneOneBound u)) =
                  ENNReal.ofReal (q / (q - 1) * (2 * mellinWeakOneOneBound u)) := by
                rw [ENNReal.rpow_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                  ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              have hterm2 : ENNReal.ofReal (q / (2 - q)) *
                  ((2 : ℝ≥0∞) ^ (2 : ℝ) * ENNReal.ofReal (mellinDiffSymbolBound u) ^ (2 : ℝ)) =
                  ENNReal.ofReal (q / (2 - q) * (4 * mellinDiffSymbolBound u ^ 2)) := by
                rw [ENNReal.rpow_two, ENNReal.rpow_two,
                  show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num,
                  sq (ENNReal.ofReal (mellinDiffSymbolBound u)), ← ENNReal.ofReal_mul hB,
                  ← sq, ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (by positivity)]
              rw [hterm1, hterm2, ← ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  have h1c : 1 ≤ mellinTotalConvConst q u := one_le_mellinTotalConvConst q u
  calc eLpNorm (mellinTotalConv u N g) (ENNReal.ofReal q) Measure.count
      ≤ eLpNorm (mellinDiffConv u N g) (ENNReal.ofReal q) Measure.count +
          eLpNorm (fun m : ℤ ↦ ∑ k ∈ Finset.Icc (0 : ℤ) N, mellinRampDiffKernel u N k * g (m - k))
            (ENNReal.ofReal q) Measure.count := by
        rw [htotal_eq]; exact eLpNorm_add_le hq_ge1
    _ ≤ ENNReal.ofReal (mellinTotalConvConst q u - 1) * eLpNorm g (ENNReal.ofReal q) Measure.count +
          1 * eLpNorm g (ENNReal.ofReal q) Measure.count := by
        rw [one_mul]; exact add_le_add hdiff_le hramp
    _ = ENNReal.ofReal (mellinTotalConvConst q u) * eLpNorm g (ENNReal.ofReal q) Measure.count := by
        rw [← add_mul, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
          ← ENNReal.ofReal_add (sub_nonneg.mpr h1c) zero_le_one, sub_add_cancel]

end MeasureTheory
