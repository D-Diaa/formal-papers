/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.AtomKernel

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Monomial

/-!
# Atomic Decomposition of Periodic Mixed Besov Spaces

Periodic atomic decomposition bound for Besov spaces with dominating mixed smoothness
$S^r_{p,q} B(\mathbb{T}^d)$ on `UnitAddTorus (Fin d) = (ℝ / ℤ)^d` (`1 ≤ p, q ≤ ∞`, `r > 0`).

## Main definitions

* `PaperLib.UnitAddTorus.atomSeqInnerENorm`, `PaperLib.UnitAddTorus.atomSeqWeight`,
  `PaperLib.UnitAddTorus.atomSeqENorm`, `PaperLib.UnitAddTorus.extendAtomSeq`: the
  $\mathbb{N}^d$-indexed sequence-space extended norm $\|\lambda\|_{s^r_{p,q} b}$ and its
  zero-extension to $\mathbb{Z}^d$.
* `PaperLib.UnitAddTorus.periodicAtomLevelSum`, `PaperLib.UnitAddTorus.periodicAtomSeries`:
  single-level atomic linear combination and infinite atomic series
  $\sum_{\mathbf{j}} \sum_{\mathbf{k}} \lambda_{\mathbf{j}, \mathbf{k}} a_{\mathbf{j}, \mathbf{k}}$.

## Main results

* `PaperLib.UnitAddTorus.atomSeqENorm_eq_faberSeqENorm`: exact identification of `atomSeqENorm`
  with `PaperLib.FaberSchauder.faberSeqENorm` on the zero-extended array.
* `PaperLib.UnitAddTorus.integral_abs_periodicAtomLevelSum`,
  `PaperLib.UnitAddTorus.mixedDyadicBlock_periodicAtomLevelSum`: exact $L^1$ norm and Littlewood–
  Paley dyadic block expansion of a single-level periodic atomic combination.
* `PaperLib.UnitAddTorus.mixedBesovENorm_sum_periodicAtom_le`,
  `PaperLib.UnitAddTorus.memMixedBesov_sum_periodicAtom`: finite-sum atomic norm bound and
  membership in $S^r_{p,q} B(\mathbb{T}^d)$.
* `PaperLib.UnitAddTorus.mixedBesovENorm_periodicAtomSeries_le`,
  `PaperLib.UnitAddTorus.memMixedBesov_periodicAtomSeries`: full infinite-series atomic
  decomposition theorem for $1 \le p, q \le \infty$ and $r > 0$.
* `PaperLib.UnitAddTorus.memMixedBesov_single_bump_atom`: concrete smooth bump atom in
  $S^r_{p,q} B(\mathbb{T}^d)$.

## References

* J. Vybíral, *Function spaces with dominating mixed smoothness*, Dissertationes Math. 436 (2006),
  DOI `10.4064/dm436-0-1`.
* W. Sickel and T. Ullrich, *Tensor products of Sobolev–Besov spaces and applications to
  approximation from the hyperbolic cross*, J. Approx. Theory 161 (2009),
  DOI `10.1016/j.jat.2009.01.001`.
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser (1992), DOI `10.1007/978-3-0346-0419-2`.
* H. Triebel, *Theory of Function Spaces III*, Birkhäuser (2006), DOI `10.1007/3-7643-7582-5`.
* H. Triebel, *Bases in Function Spaces, Sampling, Discrepancy, Numerical Integration*, EMS (2010),
  DOI `10.4171/085`.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped BigOperators ContDiff ENNReal NNReal

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

/-! ### 1. Atomic Sequence Space Extended Norm and Zero-Extension Bridge -/

section AtomSeqSpace

/-- Inner $\ell^p(\mathbb{B}_{\mathbf{j}})$ extended norm of a periodic atomic coefficient array
at dyadic level $\mathbf{j} \in \mathbb{N}^d$. -/
def atomSeqInnerENorm {d : ℕ} (p : ℝ≥0∞)
    (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) : ℝ≥0∞ :=
  if p = ⊤ then ⨆ k ∈ periodicAtomBox j, ENNReal.ofReal |lam j k|
  else (∑ k ∈ periodicAtomBox j, (ENNReal.ofReal |lam j k|) ^ p.toReal) ^ (1 / p.toReal)

/-- Definitional unfolding of `PaperLib.UnitAddTorus.atomSeqInnerENorm`. -/
theorem atomSeqInnerENorm_def {d : ℕ} (p : ℝ≥0∞)
    (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) :
    atomSeqInnerENorm p lam j =
      if p = ⊤ then ⨆ k ∈ periodicAtomBox j, ENNReal.ofReal |lam j k|
      else (∑ k ∈ periodicAtomBox j, (ENNReal.ofReal |lam j k|) ^ p.toReal) ^ (1 / p.toReal) := by
  rfl

/-- Evaluation of `atomSeqInnerENorm` at `p = ⊤`. -/
@[simp]
theorem atomSeqInnerENorm_top {d : ℕ} (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) :
    atomSeqInnerENorm ⊤ lam j = ⨆ k ∈ periodicAtomBox j, ENNReal.ofReal |lam j k| := by
  simp [atomSeqInnerENorm_def]

/-- Evaluation of `atomSeqInnerENorm` for `p ≠ ⊤`. -/
theorem atomSeqInnerENorm_of_ne_top {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ ⊤)
    (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) :
    atomSeqInnerENorm p lam j =
      (∑ k ∈ periodicAtomBox j, (ENNReal.ofReal |lam j k|) ^ p.toReal) ^ (1 / p.toReal) := by
  simp [atomSeqInnerENorm_def, hp]

/-- Each entry in `periodicAtomBox j` is bounded by `atomSeqInnerENorm p lam j` when `0 < p`. -/
theorem ofReal_abs_le_atomSeqInnerENorm {d : ℕ} {p : ℝ≥0∞} (hp : 0 < p)
    (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) {j k : Fin d → ℕ} (hk : k ∈ periodicAtomBox j) :
    ENNReal.ofReal |lam j k| ≤ atomSeqInnerENorm p lam j := by
  by_cases hpt : p = ⊤
  · subst hpt; rw [atomSeqInnerENorm_top]
    exact le_iSup₂ (f := fun k (_ : k ∈ periodicAtomBox j) ↦ ENNReal.ofReal |lam j k|) k hk
  · rw [atomSeqInnerENorm_of_ne_top hpt]
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
    have hle := Finset.single_le_sum (f := fun k' ↦ (ENNReal.ofReal |lam j k'|) ^ p.toReal)
      (fun _ _ ↦ zero_le) hk
    calc ENNReal.ofReal |lam j k|
        = ((ENNReal.ofReal |lam j k|) ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ (∑ k' ∈ periodicAtomBox j, (ENNReal.ofReal |lam j k'|) ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hle (by positivity)

/-- `atomSeqInnerENorm` is always finite because `periodicAtomBox j` is finite. -/
theorem atomSeqInnerENorm_ne_top {d : ℕ} {p : ℝ≥0∞} (hp : 0 < p)
    (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) :
    atomSeqInnerENorm p lam j ≠ ⊤ := by
  by_cases hpt : p = ⊤
  · subst hpt; rw [atomSeqInnerENorm_top]
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k ∈ periodicAtomBox j, |lam j k| ≤ M := by
      rcases (periodicAtomBox j).eq_empty_or_nonempty with he | hne
      · exact ⟨0, by simp [he]⟩
      · exact ⟨(periodicAtomBox j).sup' hne fun k ↦ |lam j k|,
          fun k hk ↦ Finset.le_sup' (fun k ↦ |lam j k|) hk⟩
    exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M))
      (iSup₂_le fun k hk ↦ ENNReal.ofReal_le_ofReal (hM k hk))
  · rw [atomSeqInnerENorm_of_ne_top hpt]
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    exact (ENNReal.sum_lt_top.mpr fun k _ ↦
      (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top).lt_top).ne

/-- Vanishing of `atomSeqInnerENorm` when all coefficients on `periodicAtomBox j` vanish. -/
theorem atomSeqInnerENorm_eq_zero_of_forall {d : ℕ} {p : ℝ≥0∞} (hp : 0 < p)
    {lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ} {j : Fin d → ℕ}
    (h0 : ∀ k ∈ periodicAtomBox j, lam j k = 0) :
    atomSeqInnerENorm p lam j = 0 := by
  by_cases hpt : p = ⊤
  · subst hpt; rw [atomSeqInnerENorm_top]
    exact le_antisymm (iSup₂_le fun k hk ↦ by simp [h0 k hk]) bot_le
  · rw [atomSeqInnerENorm_of_ne_top hpt]
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
    rw [Finset.sum_eq_zero fun k hk ↦ by
        rw [h0 k hk, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0],
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)]

@[simp]
theorem atomSeqInnerENorm_zero {d : ℕ} {p : ℝ≥0∞} (hp : 0 < p) (j : Fin d → ℕ) :
    atomSeqInnerENorm p 0 j = 0 :=
  atomSeqInnerENorm_eq_zero_of_forall hp fun _ _ ↦ rfl

/-- Dyadic smoothness weight $2^{|\mathbf{j}|_1 (r - 1 / p)}$ (`1 / ∞ = 0`) on $\mathbb{N}^d$. -/
def atomSeqWeight (d : ℕ) (r : ℝ) (p : ℝ≥0∞) (j : Fin d → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (r - if p = ⊤ then 0 else 1 / p.toReal)))

/-- Definitional unfolding of `PaperLib.UnitAddTorus.atomSeqWeight`. -/
theorem atomSeqWeight_def (d : ℕ) (r : ℝ) (p : ℝ≥0∞) (j : Fin d → ℕ) :
    atomSeqWeight d r p j =
      ENNReal.ofReal
        ((2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (r - if p = ⊤ then 0 else 1 / p.toReal))) := by
  rfl

@[simp]
theorem atomSeqWeight_zero (d : ℕ) (r : ℝ) (p : ℝ≥0∞) :
    atomSeqWeight d r p 0 = 1 := by simp [atomSeqWeight_def]

/-- Sequence-space extended norm $\|\lambda\|_{s^r_{p,q} b} \in [0, \infty]$ on
$\mathbb{N}^d$-indexed periodic atomic coefficient arrays. -/
def atomSeqENorm (d : ℕ) (r : ℝ) (p q : ℝ≥0∞)
    (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) : ℝ≥0∞ :=
  if q = ⊤ then ⨆ j : Fin d → ℕ, atomSeqWeight d r p j * atomSeqInnerENorm p lam j
  else (∑' j : Fin d → ℕ,
    (atomSeqWeight d r p j * atomSeqInnerENorm p lam j) ^ q.toReal) ^ (1 / q.toReal)

/-- Definitional unfolding of `PaperLib.UnitAddTorus.atomSeqENorm`. -/
theorem atomSeqENorm_def (d : ℕ) (r : ℝ) (p q : ℝ≥0∞)
    (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) :
    atomSeqENorm d r p q lam =
      if q = ⊤ then ⨆ j : Fin d → ℕ, atomSeqWeight d r p j * atomSeqInnerENorm p lam j
      else (∑' j : Fin d → ℕ,
        (atomSeqWeight d r p j * atomSeqInnerENorm p lam j) ^ q.toReal) ^ (1 / q.toReal) := by
  rfl

/-- Evaluation of `atomSeqENorm` at `q = ⊤`. -/
@[simp]
theorem atomSeqENorm_top (d : ℕ) (r : ℝ) (p : ℝ≥0∞)
    (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) :
    atomSeqENorm d r p ⊤ lam =
      ⨆ j : Fin d → ℕ, atomSeqWeight d r p j * atomSeqInnerENorm p lam j := by
  simp [atomSeqENorm_def]

/-- Evaluation of `atomSeqENorm` for `q ≠ ⊤`. -/
theorem atomSeqENorm_of_ne_top (d : ℕ) (r : ℝ) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) :
    atomSeqENorm d r p q lam =
      (∑' j : Fin d → ℕ,
        (atomSeqWeight d r p j * atomSeqInnerENorm p lam j) ^ q.toReal) ^ (1 / q.toReal) := by
  simp [atomSeqENorm_def, hq]

@[simp]
theorem atomSeqENorm_zero {d : ℕ} (r : ℝ) {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) :
    atomSeqENorm d r p q 0 = 0 := by
  by_cases hqt : q = ⊤
  · subst hqt; simp [atomSeqInnerENorm_zero hp]
  · rw [atomSeqENorm_of_ne_top d r p hqt]
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
    simp_rw [atomSeqInnerENorm_zero hp, mul_zero, ENNReal.zero_rpow_of_pos hq0, tsum_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)]

/-- Each weighted dyadic level $\ell^p$ norm is bounded by `atomSeqENorm d r p q lam`. -/
theorem atomSeqWeight_mul_inner_le_atomSeqENorm {d : ℕ} {r : ℝ} {p q : ℝ≥0∞} (hq : 0 < q)
    (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) :
    atomSeqWeight d r p j * atomSeqInnerENorm p lam j ≤ atomSeqENorm d r p q lam := by
  by_cases hqt : q = ⊤
  · subst hqt; rw [atomSeqENorm_top]
    exact le_iSup (fun j' : Fin d → ℕ ↦ atomSeqWeight d r p j' * atomSeqInnerENorm p lam j') j
  · rw [atomSeqENorm_of_ne_top d r p hqt]
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
    have hle := le_tsum
      (f := fun j' : Fin d → ℕ ↦ (atomSeqWeight d r p j' * atomSeqInnerENorm p lam j') ^ q.toReal) j
    calc atomSeqWeight d r p j * atomSeqInnerENorm p lam j
        = ((atomSeqWeight d r p j * atomSeqInnerENorm p lam j) ^ q.toReal) ^ (1 / q.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ (∑' j' : Fin d → ℕ,
            (atomSeqWeight d r p j' * atomSeqInnerENorm p lam j') ^ q.toReal) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow hle (by positivity)

/-- Zero-extension of an $\mathbb{N}^d$-indexed atomic coefficient array to $\mathbb{Z}^d$,
vanishing whenever some coordinate is negative. -/
def extendAtomSeq {d : ℕ} (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ)
    (j : Fin d → ℤ) (k : Fin d → ℕ) : ℝ :=
  if ∀ i : Fin d, 0 ≤ j i then lam (fun i ↦ (j i).toNat) k else 0

/-- Definitional unfolding of `PaperLib.UnitAddTorus.extendAtomSeq`. -/
theorem extendAtomSeq_def {d : ℕ} (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ)
    (j : Fin d → ℤ) (k : Fin d → ℕ) :
    extendAtomSeq lam j k =
      if ∀ i : Fin d, 0 ≤ j i then lam (fun i ↦ (j i).toNat) k else 0 := by rfl

/-- Evaluation of `extendAtomSeq` on nonnegative multi-indices `(j i : ℤ)`. -/
@[simp]
theorem extendAtomSeq_natCast {d : ℕ} (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ)
    (j k : Fin d → ℕ) :
    extendAtomSeq lam (fun i ↦ (j i : ℤ)) k = lam j k := by
  simp [extendAtomSeq_def]

/-- Vanishing of `extendAtomSeq` when some coordinate of `j` is negative. -/
theorem extendAtomSeq_of_exists_neg {d : ℕ} (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ)
    {j : Fin d → ℤ} (hj : ∃ i : Fin d, j i < 0) (k : Fin d → ℕ) :
    extendAtomSeq lam j k = 0 := by
  obtain ⟨i, hi⟩ := hj
  rw [extendAtomSeq_def, ite_eq_right (fun hall ↦ not_lt_of_ge (hall i) hi)]

/-- Exact identification of `atomSeqENorm` with `PaperLib.FaberSchauder.faberSeqENorm` applied
to the zero-extended sequence `extendAtomSeq lam`. -/
theorem atomSeqENorm_eq_faberSeqENorm {d : ℕ} (r : ℝ) {p q : ℝ≥0∞}
    (hp : p ≠ 0) (hq : q ≠ 0) (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) :
    atomSeqENorm d r p q lam =
      PaperLib.FaberSchauder.faberSeqENorm d r p q (extendAtomSeq lam) := by
  let emb : (Fin d → ℕ) → {j : Fin d → ℤ // ∀ i, -1 ≤ j i} :=
    fun j ↦ ⟨fun i ↦ (j i : ℤ), fun i ↦ by linarith [Int.natCast_nonneg (j i)]⟩
  have hemb_inj : Function.Injective emb := fun j₁ j₂ h ↦ by
    funext i; exact Int.ofNat.inj (congr_fun (congrArg Subtype.val h) i)
  have hinner_eq (j : Fin d → ℕ) :
      PaperLib.FaberSchauder.faberSeqInnerENorm p (extendAtomSeq lam) (emb j).1 =
        atomSeqInnerENorm p lam j := by
    rw [PaperLib.FaberSchauder.faberSeqInnerENorm_def, atomSeqInnerENorm_def,
      ← periodicAtomBox_eq_dyadicIndices]
    simp only [emb, extendAtomSeq_natCast]
  have hweight_eq (j : Fin d → ℕ) :
      PaperLib.FaberSchauder.faberSeqWeight d r p (emb j).1 = atomSeqWeight d r p j := by
    simp [PaperLib.FaberSchauder.faberSeqWeight_def, atomSeqWeight_def, emb]
  have hterm_zero (z : {j : Fin d → ℤ // ∀ i, -1 ≤ j i})
      (hz : ¬ ∀ i : Fin d, 0 ≤ z.1 i) :
      PaperLib.FaberSchauder.faberSeqWeight d r p z.1 *
        PaperLib.FaberSchauder.faberSeqInnerENorm p (extendAtomSeq lam) z.1 = 0 := by
    push Not at hz
    rw [PaperLib.FaberSchauder.faberSeqInnerENorm_eq_zero_of_forall hp
      (fun k _ ↦ extendAtomSeq_of_exists_neg lam hz k), mul_zero]
  by_cases hqt : q = ⊤
  · subst hqt
    rw [atomSeqENorm_top, PaperLib.FaberSchauder.faberSeqENorm_def, ite_eq_left rfl]
    refine le_antisymm (iSup_le fun j ↦ ?_) (iSup_le fun z ↦ ?_)
    · rw [← hweight_eq j, ← hinner_eq j]
      exact le_iSup (fun z : {j : Fin d → ℤ // ∀ i, -1 ≤ j i} ↦
        PaperLib.FaberSchauder.faberSeqWeight d r p z.1 *
          PaperLib.FaberSchauder.faberSeqInnerENorm p (extendAtomSeq lam) z.1) (emb j)
    · by_cases hz : ∀ i : Fin d, 0 ≤ z.1 i
      · let j : Fin d → ℕ := fun i ↦ (z.1 i).toNat
        have hzj : z = emb j := Subtype.ext (funext fun i ↦ (Int.toNat_of_nonneg (hz i)).symm)
        rw [hzj, hweight_eq j, hinner_eq j]
        exact le_iSup (fun j' : Fin d → ℕ ↦ atomSeqWeight d r p j' * atomSeqInnerENorm p lam j') j
      · rw [hterm_zero z hz]; exact bot_le
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq hqt
    rw [atomSeqENorm_of_ne_top d r p hqt, PaperLib.FaberSchauder.faberSeqENorm_def,
      ite_eq_right hqt]
    congr 1
    let g : {j : Fin d → ℤ // ∀ i, -1 ≤ j i} → ℝ≥0∞ := fun z ↦
      (PaperLib.FaberSchauder.faberSeqWeight d r p z.1 *
        PaperLib.FaberSchauder.faberSeqInnerENorm p (extendAtomSeq lam) z.1) ^ q.toReal
    have hg_emb (j : Fin d → ℕ) :
        (atomSeqWeight d r p j * atomSeqInnerENorm p lam j) ^ q.toReal = g (emb j) := by
      dsimp only [g]; rw [hweight_eq j, hinner_eq j]
    simp_rw [hg_emb]
    exact Function.Injective.tsum_eq (f := g) hemb_inj fun z hz ↦ by
      by_cases hall : ∀ i : Fin d, 0 ≤ z.1 i
      · exact ⟨fun i ↦ (z.1 i).toNat, Subtype.ext (funext fun i ↦ Int.toNat_of_nonneg (hall i))⟩
      · exfalso; apply hz
        dsimp only [g]
        rw [hterm_zero z hall, ENNReal.zero_rpow_of_pos hq0]

end AtomSeqSpace

/-! ### 2. Single-Level Periodic Atomic Sums -/

section LevelSum

/-- Single-level periodic atomic linear combination
$g_{\mathbf{j}}(x) = \sum_{\mathbf{k} \in \mathbb{B}_{\mathbf{j}}} c_{\mathbf{k}}
a_{\mathbf{j}, \mathbf{k}}(x)$ on `UnitAddTorus (Fin d)`. -/
def periodicAtomLevelSum {d : ℕ} (ψ : ℝ → ℝ) (j : Fin d → ℕ) (c : (Fin d → ℕ) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ k ∈ periodicAtomBox j, c k * periodicAtom ψ j k x

/-- Definitional unfolding of `PaperLib.UnitAddTorus.periodicAtomLevelSum`. -/
theorem periodicAtomLevelSum_def {d : ℕ} (ψ : ℝ → ℝ) (j : Fin d → ℕ) (c : (Fin d → ℕ) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    periodicAtomLevelSum ψ j c x =
      ∑ k ∈ periodicAtomBox j, c k * periodicAtom ψ j k x := by rfl

@[simp]
theorem periodicAtomLevelSum_zero {d : ℕ} (ψ : ℝ → ℝ) (j : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    periodicAtomLevelSum ψ j 0 x = 0 := by simp [periodicAtomLevelSum_def]

/-- Continuity of a single-level periodic atomic linear combination. -/
theorem continuous_periodicAtomLevelSum {d : ℕ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) (j : Fin d → ℕ) (c : (Fin d → ℕ) → ℝ) :
    Continuous (periodicAtomLevelSum ψ j c) := by
  rw [show periodicAtomLevelSum ψ j c =
      fun x ↦ ∑ k ∈ periodicAtomBox j, c k * periodicAtom ψ j k x from
    funext (periodicAtomLevelSum_def ψ j c)]
  exact continuous_finsetSum _ fun k hk ↦
    continuous_const.mul (continuous_periodicAtom hψ hsupp hk)

/-- Haar integrability of a single-level periodic atomic linear combination. -/
theorem integrable_periodicAtomLevelSum {d : ℕ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) (j : Fin d → ℕ) (c : (Fin d → ℕ) → ℝ) :
    Integrable (periodicAtomLevelSum ψ j c) volume :=
  (continuous_periodicAtomLevelSum hψ hsupp j c).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- Disjoint-support identity for the absolute value of `periodicAtomLevelSum`. -/
theorem abs_periodicAtomLevelSum_eq_sum {d : ℕ} {ψ : ℝ → ℝ}
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) (j : Fin d → ℕ) (c : (Fin d → ℕ) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    |periodicAtomLevelSum ψ j c x| =
      ∑ k ∈ periodicAtomBox j, |c k| * |periodicAtom ψ j k x| := by
  classical
  by_cases hex : ∃ k₀ ∈ periodicAtomBox j, periodicAtom ψ j k₀ x ≠ 0
  · obtain ⟨k₀, hk₀, hne₀⟩ := hex
    have hother : ∀ k ∈ periodicAtomBox j, k ≠ k₀ → periodicAtom ψ j k x = 0 := fun k _ hne ↦ by
      rcases mul_eq_zero.mp (periodicAtom_mul_eq_zero_of_ne hsupp hne x) with h1 | h2
      · exact h1
      · exact absurd h2 hne₀
    rw [periodicAtomLevelSum_def,
      Finset.sum_eq_single k₀ (fun k hk hne ↦ by rw [hother k hk hne, mul_zero])
        (fun hnot ↦ absurd hk₀ hnot),
      Finset.sum_eq_single k₀ (fun k hk hne ↦ by rw [hother k hk hne, abs_zero, mul_zero])
        (fun hnot ↦ absurd hk₀ hnot),
      abs_mul]
  · push Not at hex
    rw [periodicAtomLevelSum_def,
      Finset.sum_eq_zero (fun k hk ↦ by rw [hex k hk, mul_zero]), abs_zero,
      Finset.sum_eq_zero (fun k hk ↦ by rw [hex k hk, abs_zero, mul_zero])]

/-- Exact $L^1$ norm of `periodicAtomLevelSum` by pointwise support disjointness. -/
theorem integral_abs_periodicAtomLevelSum {d : ℕ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) (j : Fin d → ℕ) (c : (Fin d → ℕ) → ℝ) :
    ∫ x : UnitAddTorus (Fin d), |periodicAtomLevelSum ψ j c x| =
      (∫ u : ℝ, |ψ u|) ^ d * (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℤ))) *
        ∑ k ∈ periodicAtomBox j, |c k| := by
  simp_rw [abs_periodicAtomLevelSum_eq_sum hsupp j c]
  rw [integral_finsetSum _ fun k hk ↦
    ((continuous_periodicAtom hψ hsupp hk).abs.const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)]
  simp_rw [integral_const_mul]
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [integral_abs_periodicAtom hsupp hk]]
  rw [← Finset.sum_mul]; ring

/-- Linearity of `mixedDyadicBlock` across `periodicAtomLevelSum`, expressed via the tensorized 1D
atom block kernels. -/
theorem mixedDyadicBlock_periodicAtomLevelSum {d : ℕ} (φ : ℕ → ℝ → ℝ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    (m j : Fin d → ℕ) (c : (Fin d → ℕ) → ℝ) (x : UnitAddTorus (Fin d)) :
    mixedDyadicBlock φ m (fun z ↦ (periodicAtomLevelSum ψ j c z : ℂ)) x =
      ∑ k ∈ periodicAtomBox j, (c k : ℂ) *
        ∏ i : Fin d, atomBlockKernel1D φ ψ (m i) (j i)
          (x i - ((((k i : ℝ) * (2 : ℝ) ^ (-(j i : ℤ))) : ℝ) : UnitAddCircle)) := by
  have hmfc : ∀ ν : Fin d → ℤ,
      mFourierCoeff (fun z : UnitAddTorus (Fin d) ↦ (periodicAtomLevelSum ψ j c z : ℂ)) ν =
        ∑ k ∈ periodicAtomBox j, (c k : ℂ) *
          mFourierCoeff (fun z : UnitAddTorus (Fin d) ↦ (periodicAtom ψ j k z : ℂ)) ν := by
    intro ν
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp_rw [periodicAtomLevelSum_def, Complex.ofReal_sum, Complex.ofReal_mul, Finset.smul_sum]
    rw [integral_finsetSum _ fun k hk ↦ by
      refine (((mFourier (-ν)).continuous).smul ?_).integrable_of_hasCompactSupport
        (.of_compactSpace _)
      exact continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_periodicAtom hψ hsupp hk))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun z : UnitAddTorus (Fin d) ↦
          mFourier (-ν) z • ((c k : ℂ) * (periodicAtom ψ j k z : ℂ))) =
        fun z ↦ (c k : ℂ) * (mFourier (-ν) z • (periodicAtom ψ j k z : ℂ)) from
      funext fun z ↦ by simp [smul_eq_mul]; ring,
      integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  rw [mixedDyadicBlock_apply]
  simp_rw [hmfc, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← mixedDyadicBlock_periodicAtom φ hsupp m hk x, mixedDyadicBlock_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by ring

end LevelSum

/-! ### 3. Single-Level Schur-Type $L^p$ Block Bound -/

section SingleLevelBlockBound

private def atomDecayFactor (L : ℝ) (n j : ℕ) : ℝ :=
  if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * L)

private lemma atomDecayFactor_pos (L : ℝ) (n j : ℕ) : 0 < atomDecayFactor L n j := by
  dsimp [atomDecayFactor]; split_ifs <;> positivity

private lemma atomDecayFactor_mono {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) (n j : ℕ) :
    atomDecayFactor L₂ n j ≤ atomDecayFactor L₁ n j := by
  dsimp [atomDecayFactor]; split_ifs with hnj
  · exact le_rfl
  · exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (n - j)])

private lemma eLpNorm_periodicAtomLevelSum_block_le {d : ℕ} (φ : ℕ → ℝ → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {C_K L₀ : ℝ} (hCK : 0 < C_K)
    (hK_int : ∀ n j : ℕ,
      ∫ y : UnitAddCircle, ‖atomBlockKernel1D φ ψ n j y‖ ≤
        C_K * atomDecayFactor L₀ n j * (2 : ℝ) ^ (-(j : ℤ)))
    (hK_sum : ∀ n j : ℕ, ∀ x : UnitAddCircle,
      ∑ k ∈ Finset.range (2 ^ j),
        ‖atomBlockKernel1D φ ψ n j
          (x - ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : UnitAddCircle))‖ ≤
        C_K * atomDecayFactor L₀ n j)
    (m j : Fin d → ℕ) (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) :
    eLpNorm (mixedDyadicBlock φ m (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ))) p volume ≤
      ENNReal.ofReal (C_K ^ d * (∏ i : Fin d, atomDecayFactor L₀ (m i) (j i)) *
        (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * (if p = ⊤ then 0 else 1 / p.toReal))) *
        atomSeqInnerENorm p lam j := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let W : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℝ := fun k x ↦
    ∏ i : Fin d, ‖atomBlockKernel1D φ ψ (m i) (j i)
      (x i - ((((k i : ℝ) * (2 : ℝ) ^ (-(j i : ℤ))) : ℝ) : UnitAddCircle))‖
  have hW_nonneg (k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) : 0 ≤ W k x :=
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hW_cont (k : Fin d → ℕ) : Continuous (W k) := by
    dsimp only [W]
    exact continuous_finsetProd _ fun i _ ↦
      ((continuous_atomBlockKernel1D φ ψ (m i) (j i)).comp
        ((continuous_apply i).sub continuous_const)).norm
  have hW_sum_le (x : UnitAddTorus (Fin d)) :
      ∑ k ∈ periodicAtomBox j, W k x ≤ C_K ^ d * ∏ i : Fin d, atomDecayFactor L₀ (m i) (j i) := by
    dsimp only [W]
    rw [periodicAtomBox_def, ← Finset.prod_univ_sum
      (t := fun i ↦ Finset.range (2 ^ (j i)))
      (f := fun i k ↦ ‖atomBlockKernel1D φ ψ (m i) (j i)
        (x i - ((((k : ℝ) * (2 : ℝ) ^ (-(j i : ℤ))) : ℝ) : UnitAddCircle))‖)]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      fun i _ ↦ hK_sum (m i) (j i) (x i)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hW_int_le (k : Fin d → ℕ) :
      ∫ x : UnitAddTorus (Fin d), W k x ≤
        C_K ^ d * (∏ i : Fin d, atomDecayFactor L₀ (m i) (j i)) *
          (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ))) := by
    change ∫ x : Fin d → UnitAddCircle, W k x ≤ _
    dsimp only [W]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun (i : Fin d) (y : UnitAddCircle) ↦ ‖atomBlockKernel1D φ ψ (m i) (j i)
        (y - ((((k i : ℝ) * (2 : ℝ) ^ (-(j i : ℤ))) : ℝ) : UnitAddCircle))‖)]
    have hshift (i : Fin d) :
        ∫ y : UnitAddCircle, ‖atomBlockKernel1D φ ψ (m i) (j i)
          (y - ((((k i : ℝ) * (2 : ℝ) ^ (-(j i : ℤ))) : ℝ) : UnitAddCircle))‖ =
          ∫ y : UnitAddCircle, ‖atomBlockKernel1D φ ψ (m i) (j i) y‖ :=
      integral_sub_right_eq_self (fun y : UnitAddCircle ↦ ‖atomBlockKernel1D φ ψ (m i) (j i) y‖) _
    simp_rw [hshift]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun i _ ↦ hK_int (m i) (j i)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    simp_rw [← Real.rpow_intCast (2 : ℝ), Int.cast_neg, Int.cast_natCast]
    rw [← Real.rpow_sum_of_pos two_pos, Finset.sum_neg_distrib]
  have hpt_block (x : UnitAddTorus (Fin d)) :
      ‖mixedDyadicBlock φ m (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ)) x‖ ≤
        ∑ k ∈ periodicAtomBox j, |lam j k| * W k x := by
    rw [mixedDyadicBlock_periodicAtomLevelSum φ hψ hsupp m j (lam j) x]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
  have hvol : (volume : Measure (UnitAddTorus (Fin d))) univ = 1 := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, measure_univ]
  by_cases hpt : p = ⊤
  · subst hpt
    simp only [↓reduceIte, mul_zero, Real.rpow_zero, mul_one]
    set M := (atomSeqInnerENorm ⊤ lam j).toReal
    have hfin := atomSeqInnerENorm_ne_top hp0 lam j
    have hk_le (k : Fin d → ℕ) (hk : k ∈ periodicAtomBox j) : |lam j k| ≤ M := by
      have h1 := ofReal_abs_le_atomSeqInnerENorm (p := ⊤) hp0 lam hk
      have h2 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr h1
      rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
    have hae_bd : ∀ x : UnitAddTorus (Fin d),
        ‖mixedDyadicBlock φ m (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ)) x‖ ≤
          (C_K ^ d * ∏ i : Fin d, atomDecayFactor L₀ (m i) (j i)) * M := fun x ↦ by
      calc ‖mixedDyadicBlock φ m (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ)) x‖
          ≤ ∑ k ∈ periodicAtomBox j, |lam j k| * W k x := hpt_block x
        _ ≤ ∑ k ∈ periodicAtomBox j, M * W k x :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hk_le k hk) (hW_nonneg k x)
        _ = M * ∑ k ∈ periodicAtomBox j, W k x := (Finset.mul_sum _ _ _).symm
        _ ≤ M * (C_K ^ d * ∏ i : Fin d, atomDecayFactor L₀ (m i) (j i)) :=
            mul_le_mul_of_nonneg_left (hW_sum_le x) ENNReal.toReal_nonneg
        _ = (C_K ^ d * ∏ i : Fin d, atomDecayFactor L₀ (m i) (j i)) * M := mul_comm _ _
    have heLp : eLpNorm (mixedDyadicBlock φ m
          (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ))) ⊤ volume ≤
        ENNReal.ofReal ((C_K ^ d * ∏ i : Fin d, atomDecayFactor L₀ (m i) (j i)) * M) := by
      simpa [hvol] using eLpNorm_le_of_ae_bound (μ := volume) (p := ⊤)
        (continuous_mixedDyadicBlock φ m _).aestronglyMeasurable (Eventually.of_forall hae_bd)
    refine heLp.trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hCK.le _)
      (Finset.prod_nonneg fun _ _ ↦ (atomDecayFactor_pos _ _ _).le)),
      ENNReal.ofReal_toReal hfin]
  · simp only [hpt, ↓reduceIte]
    have hpR : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
    have hpR_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpR
    set D := C_K ^ d * ∏ i : Fin d, atomDecayFactor L₀ (m i) (j i)
    have hD_pos : 0 < D := mul_pos (pow_pos hCK _)
      (Finset.prod_pos fun _ _ ↦ atomDecayFactor_pos _ _ _)
    have hpt_rpow (x : UnitAddTorus (Fin d)) :
        ‖mixedDyadicBlock φ m (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ)) x‖ ^ p.toReal ≤
          D ^ (p.toReal - 1) * ∑ k ∈ periodicAtomBox j, W k x * |lam j k| ^ p.toReal := by
      have hholder := Real.inner_le_weight_mul_Lp_of_nonneg (periodicAtomBox j) hpR
        (fun k ↦ W k x) (fun k ↦ |lam j k|) (fun k ↦ hW_nonneg k x) (fun k ↦ abs_nonneg _)
      have h1 : ‖mixedDyadicBlock φ m
          (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ)) x‖ ≤
          (∑ k ∈ periodicAtomBox j, W k x) ^ (1 - p.toReal⁻¹) *
            (∑ k ∈ periodicAtomBox j, W k x * |lam j k| ^ p.toReal) ^ p.toReal⁻¹ := by
        refine (hpt_block x).trans ?_
        simpa [mul_comm] using hholder
      have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 hpR_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ hW_nonneg k x) _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hW_nonneg k x) (Real.rpow_nonneg (abs_nonneg _) _)) _),
        ← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ hW_nonneg k x),
        ← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hW_nonneg k x) (Real.rpow_nonneg (abs_nonneg _) _)),
        inv_mul_cancel₀ hpR_pos.ne', Real.rpow_one,
        show (1 - p.toReal⁻¹) * p.toReal = p.toReal - 1 by field_simp [hpR_pos.ne']] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ hW_nonneg k x) (hW_sum_le x)
          (sub_nonneg.mpr hpR))
        (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hW_nonneg k x) (Real.rpow_nonneg (abs_nonneg _) _)))
    have hint_rpow : ∫ x : UnitAddTorus (Fin d),
        ‖mixedDyadicBlock φ m (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ)) x‖ ^ p.toReal ≤
        D ^ p.toReal * (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ))) *
          ∑ k ∈ periodicAtomBox j, |lam j k| ^ p.toReal := by
      have hcont_lhs : Continuous (fun x : UnitAddTorus (Fin d) ↦
          ‖mixedDyadicBlock φ m (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ)) x‖ ^ p.toReal) :=
        ((continuous_mixedDyadicBlock φ m _).norm).rpow_const fun _ ↦ Or.inr hpR_pos.le
      have hcont_rhs : Continuous (fun x : UnitAddTorus (Fin d) ↦
          D ^ (p.toReal - 1) * ∑ k ∈ periodicAtomBox j, W k x * |lam j k| ^ p.toReal) :=
        continuous_const.mul (continuous_finsetSum _ fun k _ ↦ (hW_cont k).mul continuous_const)
      refine (integral_mono
        (hcont_lhs.integrable_of_hasCompactSupport (.of_compactSpace _))
        (hcont_rhs.integrable_of_hasCompactSupport (.of_compactSpace _)) hpt_rpow).trans ?_
      rw [integral_const_mul, integral_finsetSum (s := periodicAtomBox j)
        (f := fun k x ↦ W k x * |lam j k| ^ p.toReal) fun k _ ↦
          ((hW_cont k).mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)]
      simp_rw [integral_mul_const]
      have hsum_int : ∑ k ∈ periodicAtomBox j,
          (∫ x : UnitAddTorus (Fin d), W k x) * |lam j k| ^ p.toReal ≤
          ∑ k ∈ periodicAtomBox j,
            (D * (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)))) * |lam j k| ^ p.toReal :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hW_int_le k)
          (Real.rpow_nonneg (abs_nonneg _) _)
      refine (mul_le_mul_of_nonneg_left hsum_int (Real.rpow_nonneg hD_pos.le _)).trans_eq ?_
      rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc,
        show D ^ (p.toReal - 1) * D = D ^ p.toReal by
          rw [← Real.rpow_add_one hD_pos.ne', sub_add_cancel]]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hpt
      (continuous_mixedDyadicBlock φ m _).aestronglyMeasurable]
    have hlin : ∫⁻ x : UnitAddTorus (Fin d),
        ‖mixedDyadicBlock φ m (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ)) x‖ₑ ^ p.toReal =
        ENNReal.ofReal (∫ x : UnitAddTorus (Fin d),
          ‖mixedDyadicBlock φ m
            (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ)) x‖ ^ p.toReal) := by
      have hcont_lhs : Continuous (fun x : UnitAddTorus (Fin d) ↦
          ‖mixedDyadicBlock φ m (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ)) x‖ ^ p.toReal) :=
        ((continuous_mixedDyadicBlock φ m _).norm).rpow_const fun _ ↦ Or.inr hpR_pos.le
      rw [ofReal_integral_eq_lintegral_ofReal
        (hcont_lhs.integrable_of_hasCompactSupport (.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpR_pos.le]
    rw [hlin]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_rpow)
      (one_div_pos.mpr hpR_pos).le).trans_eq ?_
    have hsum_eq : ENNReal.ofReal (∑ k ∈ periodicAtomBox j, |lam j k| ^ p.toReal) =
        ∑ k ∈ periodicAtomBox j, (ENNReal.ofReal |lam j k|) ^ p.toReal := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      exact Finset.sum_congr rfl fun k _ ↦
        (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpR_pos.le).symm
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hD_pos.le _)
      (Real.rpow_nonneg zero_le_two _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg hD_pos.le _),
      ← ENNReal.ofReal_rpow_of_nonneg hD_pos.le hpR_pos.le,
      hsum_eq,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hpR_pos).le,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hpR_pos).le,
      ← ENNReal.rpow_mul, mul_one_div_cancel hpR_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg zero_le_two _) (one_div_pos.mpr hpR_pos).le,
      ← Real.rpow_mul zero_le_two, ← ENNReal.ofReal_mul hD_pos.le,
      atomSeqInnerENorm_of_ne_top hpt]

/-- Weighted Besov block estimate for a single atomic level `j` at frequency block `m`. -/
private lemma mixedBesovBlockTerm_periodicAtomLevelSum_le {d : ℕ} (φ : ℕ → ℝ → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    {r : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {C_K L₀ : ℝ} (hCK : 0 < C_K)
    (hK_int : ∀ n j : ℕ,
      ∫ y : UnitAddCircle, ‖atomBlockKernel1D φ ψ n j y‖ ≤
        C_K * atomDecayFactor L₀ n j * (2 : ℝ) ^ (-(j : ℤ)))
    (hK_sum : ∀ n j : ℕ, ∀ x : UnitAddCircle,
      ∑ k ∈ Finset.range (2 ^ j),
        ‖atomBlockKernel1D φ ψ n j
          (x - ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : UnitAddCircle))‖ ≤
        C_K * atomDecayFactor L₀ n j)
    (m j : Fin d → ℕ) (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) :
    mixedBesovBlockTerm φ r p (periodicAtomLevelSum ψ j (lam j)) m ≤
      ENNReal.ofReal (C_K ^ d * ∏ i : Fin d,
        ((2 : ℝ) ^ (((m i : ℝ) - (j i : ℝ)) * r) * atomDecayFactor L₀ (m i) (j i))) *
        (atomSeqWeight d r p j * atomSeqInnerENorm p lam j) := by
  rw [mixedBesovBlockTerm_def]
  refine (mul_le_mul_right
    (eLpNorm_periodicAtomLevelSum_block_le φ hψ hsupp hp hCK hK_int hK_sum m j lam) _).trans_eq ?_
  set α : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  have hreal :
      (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * r) *
        (C_K ^ d * (∏ i : Fin d, atomDecayFactor L₀ (m i) (j i)) *
          (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * α)) =
        (C_K ^ d * ∏ i : Fin d,
          ((2 : ℝ) ^ (((m i : ℝ) - (j i : ℝ)) * r) * atomDecayFactor L₀ (m i) (j i))) *
          (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (r - α)) := by
    have hinv : (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * α) =
        (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * r) *
          (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (r - α)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have hmr : (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * r) *
        (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * r) =
        ∏ i : Fin d, (2 : ℝ) ^ (((m i : ℝ) - (j i : ℝ)) * r) := by
      rw [← Real.rpow_add two_pos,
        show (∑ i : Fin d, (m i : ℝ)) * r + -(∑ i : Fin d, (j i : ℝ)) * r =
          ∑ i : Fin d, (((m i : ℝ) - (j i : ℝ)) * r) by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib]; ring,
        Real.rpow_sum_of_pos two_pos]
    calc (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * r) *
          (C_K ^ d * (∏ i : Fin d, atomDecayFactor L₀ (m i) (j i)) *
            (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * α))
        = C_K ^ d * (((2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * r) *
            (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * r)) *
            ∏ i : Fin d, atomDecayFactor L₀ (m i) (j i)) *
            (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (r - α)) := by rw [hinv]; ring
      _ = (C_K ^ d * ∏ i : Fin d,
            ((2 : ℝ) ^ (((m i : ℝ) - (j i : ℝ)) * r) * atomDecayFactor L₀ (m i) (j i))) *
            (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (r - α)) := by
          rw [hmr, Finset.prod_mul_distrib]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), hreal,
    ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hCK.le _)
      (Finset.prod_nonneg fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg zero_le_two _) (atomDecayFactor_pos _ _ _).le)),
    mul_assoc, atomSeqWeight_def]

end SingleLevelBlockBound

/-! ### 4. Schur Matrix Bound Across Dyadic Scales -/

section SchurScaleSum

private def scaleKernel1D (r L₀ : ℝ) (n j : ℕ) : ℝ :=
  (2 : ℝ) ^ (((n : ℝ) - (j : ℝ)) * r) * atomDecayFactor L₀ n j

private lemma scaleKernel1D_pos (r L₀ : ℝ) (n j : ℕ) : 0 < scaleKernel1D r L₀ n j :=
  mul_pos (Real.rpow_pos_of_pos two_pos _) (atomDecayFactor_pos L₀ n j)

private lemma summable_and_tsum_scaleKernel1D_le {r L₀ : ℝ} (hr : 0 < r) (hL : r < L₀) :
    ∃ A : ℝ, 0 < A ∧
      (∀ n : ℕ, Summable (fun j : ℕ ↦ scaleKernel1D r L₀ n j) ∧
        ∑' j : ℕ, scaleKernel1D r L₀ n j ≤ A) ∧
      (∀ j : ℕ, Summable (fun n : ℕ ↦ scaleKernel1D r L₀ n j) ∧
        ∑' n : ℕ, scaleKernel1D r L₀ n j ≤ A) := by
  let ρ₁ : ℝ := (2 : ℝ) ^ (-r)
  let ρ₂ : ℝ := (2 : ℝ) ^ (-(L₀ - r))
  have hρ₁_0 : 0 < ρ₁ := Real.rpow_pos_of_pos two_pos _
  have hρ₁_1 : ρ₁ < 1 := (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)).trans_eq
    (Real.rpow_zero 2)
  have hρ₂_0 : 0 < ρ₂ := Real.rpow_pos_of_pos two_pos _
  have hρ₂_1 : ρ₂ < 1 := (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)).trans_eq
    (Real.rpow_zero 2)
  have hg1 := hasSum_geometric_of_lt_one hρ₁_0.le hρ₁_1
  have hg2 := hasSum_geometric_of_lt_one hρ₂_0.le hρ₂_1
  let A : ℝ := (1 - ρ₁)⁻¹ + (1 - ρ₂)⁻¹
  have hA_pos : 0 < A := add_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith))
  have hK_le_row (n j : ℕ) :
      scaleKernel1D r L₀ n j ≤
        (if n ≤ j then ρ₁ ^ (j - n) else 0) + (if j < n then ρ₂ ^ (n - j) else 0) := by
    dsimp only [scaleKernel1D, atomDecayFactor]
    by_cases hnj : n ≤ j
    · simp only [hnj, not_lt_of_ge hnj, ↓reduceIte, mul_one, add_zero]
      rw [← Real.rpow_natCast ρ₁, ← Real.rpow_mul zero_le_two, Nat.cast_sub hnj]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    · have hjn : j < n := Nat.lt_of_not_ge hnj
      simp only [hnj, hjn, ↓reduceIte, zero_add, ← Real.rpow_add two_pos]
      rw [← Real.rpow_natCast ρ₂, ← Real.rpow_mul zero_le_two, Nat.cast_sub hjn.le]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by ring_nf; exact le_rfl)
  refine ⟨A, hA_pos, fun n ↦ ?_, fun j ↦ ?_⟩
  · have hs1 : Summable (fun j : ℕ ↦ if n ≤ j then ρ₁ ^ (j - n) else 0) := by
      rw [← summable_nat_add_iff n]
      simpa using hg1.summable
    have hs2 : Summable (fun j : ℕ ↦ if j < n then ρ₂ ^ (n - j) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range n) fun j hj ↦
        ite_eq_right (by simpa using hj)
    have hdom := hs1.add hs2
    have hsum_K : Summable (fun j : ℕ ↦ scaleKernel1D r L₀ n j) :=
      Summable.of_nonneg_of_le (fun j ↦ (scaleKernel1D_pos r L₀ n j).le) (hK_le_row n) hdom
    refine ⟨hsum_K, (hsum_K.tsum_le_tsum (hK_le_row n) hdom).trans ?_⟩
    rw [hs1.tsum_add hs2]
    have ht1 : ∑' j : ℕ, (if n ≤ j then ρ₁ ^ (j - n) else 0) ≤ (1 - ρ₁)⁻¹ := by
      have heq : ∑' j : ℕ, (if n ≤ j then ρ₁ ^ (j - n) else 0) =
          ∑ j ∈ Finset.range n, (if n ≤ j then ρ₁ ^ (j - n) else 0) +
            ∑' k : ℕ, (if n ≤ k + n then ρ₁ ^ (k + n - n) else 0) :=
        (hs1.sum_add_tsum_nat_add n).symm
      rw [heq, Finset.sum_eq_zero
        (fun j hj ↦ ite_eq_right (not_le_of_gt (Finset.mem_range.mp hj))), zero_add]
      simpa using hg1.tsum_eq.le
    have ht2 : ∑' j : ℕ, (if j < n then ρ₂ ^ (n - j) else 0) ≤ (1 - ρ₂)⁻¹ := by
      rw [tsum_eq_sum (s := Finset.range n) fun j hj ↦ ite_eq_right (by simpa using hj)]
      have hbij : ∑ j ∈ Finset.range n, (if j < n then ρ₂ ^ (n - j) else 0) =
          ∑ k ∈ Finset.Icc 1 n, ρ₂ ^ k := by
        rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)]
        exact Finset.sum_nbij (t := Finset.Icc 1 n) (g := fun k ↦ ρ₂ ^ k) (fun j ↦ n - j)
          (fun j hj ↦ by have := Finset.mem_range.mp hj; rw [Finset.mem_Icc]; omega)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂
            dsimp only at h; omega)
          (fun k hk ↦ by
            simp only [Finset.mem_coe, Finset.mem_Icc] at hk
            exact ⟨n - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
              by dsimp only; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      exact (hg2.summable.sum_le_tsum (Finset.Icc 1 n) fun _ _ ↦ pow_nonneg hρ₂_0.le _).trans_eq
        hg2.tsum_eq
    exact add_le_add ht1 ht2
  · have hs1 : Summable (fun n : ℕ ↦ if n ≤ j then ρ₁ ^ (j - n) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (j + 1)) fun n hn ↦
        ite_eq_right (by have := Finset.mem_range.not.mp hn; omega)
    have hs2 : Summable (fun n : ℕ ↦ if j < n then ρ₂ ^ (n - j) else 0) := by
      rw [← summable_nat_add_iff (j + 1)]
      have : (fun k : ℕ ↦ if j < k + (j + 1) then ρ₂ ^ (k + (j + 1) - j) else 0) =
          fun k : ℕ ↦ ρ₂ * ρ₂ ^ k := by
        funext k; rw [ite_eq_left (by omega), show k + (j + 1) - j = k + 1 by omega, pow_succ']
      rw [this]; exact hg2.summable.mul_left ρ₂
    have hdom := hs1.add hs2
    have hsum_K : Summable (fun n : ℕ ↦ scaleKernel1D r L₀ n j) :=
      Summable.of_nonneg_of_le (fun n ↦ (scaleKernel1D_pos r L₀ n j).le)
        (fun n ↦ hK_le_row n j) hdom
    refine ⟨hsum_K, (hsum_K.tsum_le_tsum (fun n ↦ hK_le_row n j) hdom).trans ?_⟩
    rw [hs1.tsum_add hs2]
    have ht1 : ∑' n : ℕ, (if n ≤ j then ρ₁ ^ (j - n) else 0) ≤ (1 - ρ₁)⁻¹ := by
      rw [tsum_eq_sum (s := Finset.range (j + 1)) fun n hn ↦
        ite_eq_right (by have := Finset.mem_range.not.mp hn; omega)]
      have hbij : ∑ n ∈ Finset.range (j + 1), (if n ≤ j then ρ₁ ^ (j - n) else 0) =
          ∑ k ∈ Finset.range (j + 1), ρ₁ ^ k := by
        rw [Finset.sum_congr rfl fun n hn ↦
          ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
        exact Finset.sum_nbij (t := Finset.range (j + 1)) (g := fun k ↦ ρ₁ ^ k) (fun n ↦ j - n)
          (fun n hn ↦ by have := Finset.mem_range.mp hn; rw [Finset.mem_range]; omega)
          (fun n₁ hn₁ n₂ hn₂ h ↦ by
            have := Finset.mem_range.mp hn₁; have := Finset.mem_range.mp hn₂
            dsimp only at h; omega)
          (fun k hk ↦ by
            simp only [Finset.mem_coe, Finset.mem_range] at hk
            exact ⟨j - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
              by dsimp only; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      exact (hg1.summable.sum_le_tsum (Finset.range (j + 1))
        fun _ _ ↦ pow_nonneg hρ₁_0.le _).trans_eq hg1.tsum_eq
    have ht2 : ∑' n : ℕ, (if j < n then ρ₂ ^ (n - j) else 0) ≤ (1 - ρ₂)⁻¹ := by
      have heq : ∑' n : ℕ, (if j < n then ρ₂ ^ (n - j) else 0) =
          ∑ n ∈ Finset.range (j + 1), (if j < n then ρ₂ ^ (n - j) else 0) +
            ∑' k : ℕ, (if j < k + (j + 1) then ρ₂ ^ (k + (j + 1) - j) else 0) :=
        (hs2.sum_add_tsum_nat_add (j + 1)).symm
      rw [heq, Finset.sum_eq_zero (fun n hn ↦
        ite_eq_right (not_lt_of_ge (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))), zero_add]
      have hbody : (fun k : ℕ ↦ if j < k + (j + 1) then ρ₂ ^ (k + (j + 1) - j) else 0) =
          fun k : ℕ ↦ ρ₂ * ρ₂ ^ k := by
        funext k; rw [ite_eq_left (by omega), show k + (j + 1) - j = k + 1 by omega, pow_succ']
      rw [hbody, tsum_mul_left, hg2.tsum_eq]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) hρ₂_1.le
    exact add_le_add ht1 ht2

private lemma tsum_pi_prod_ennreal_nat :
    ∀ (d : ℕ) (a : Fin d → ℕ → ℝ≥0∞),
      (∑' x : Fin d → ℕ, ∏ i : Fin d, a i (x i)) = ∏ i : Fin d, ∑' y : ℕ, a i y
  | 0, _ => by simp [tsum_fintype]
  | d + 1, a => by
      let e : (ℕ × (Fin d → ℕ)) ≃ (Fin (d + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
      rw [← e.tsum_eq]
      have hbody (p : ℕ × (Fin d → ℕ)) :
          (∏ i : Fin (d + 1), a i (e p i)) = a 0 p.1 * ∏ i : Fin d, a i.succ (p.2 i) := by
        rw [Fin.prod_univ_succ]; rfl
      simp_rw [hbody, tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        tsum_pi_prod_ennreal_nat d (fun i ↦ a i.succ), Fin.prod_univ_succ]

/-- Discrete Schur test in `ℝ≥0∞` on `(Fin d → ℕ)`: if a nonnegative matrix `M m j` has row and
column sums bounded by `B`, then the `ℓ^q`-norm of `fun m ↦ ∑' j, M m j * u j` is bounded by
`B * ‖u‖_{ℓ^q}` for every `1 ≤ q ≤ ∞`. -/
private lemma schur_lq_tsum_le {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {B : ℝ≥0∞}
    {M : (Fin d → ℕ) → (Fin d → ℕ) → ℝ≥0∞}
    (hrow : ∀ m : Fin d → ℕ, ∑' j : Fin d → ℕ, M m j ≤ B)
    (hcol : ∀ j : Fin d → ℕ, ∑' m : Fin d → ℕ, M m j ≤ B)
    (u : (Fin d → ℕ) → ℝ≥0∞) :
    (if q = ⊤ then ⨆ m : Fin d → ℕ, ∑' j : Fin d → ℕ, M m j * u j
     else (∑' m : Fin d → ℕ, (∑' j : Fin d → ℕ, M m j * u j) ^ q.toReal) ^ (1 / q.toReal)) ≤
    B * (if q = ⊤ then ⨆ j : Fin d → ℕ, u j
         else (∑' j : Fin d → ℕ, (u j) ^ q.toReal) ^ (1 / q.toReal)) := by
  by_cases hqt : q = ⊤
  · subst hqt; simp only [↓reduceIte]
    refine iSup_le fun m ↦ ?_
    calc ∑' j : Fin d → ℕ, M m j * u j
        ≤ ∑' j : Fin d → ℕ, M m j * (⨆ k : Fin d → ℕ, u k) :=
          tsum_le_tsum fun j ↦ by gcongr; exact le_iSup u j
      _ = (∑' j : Fin d → ℕ, M m j) * (⨆ k : Fin d → ℕ, u k) := ENNReal.tsum_mul_right
      _ ≤ B * (⨆ k : Fin d → ℕ, u k) := by gcongr; exact hrow m
  · simp only [hqt, ↓reduceIte]
    have hqR : 1 ≤ q.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hqt).mpr hq
    have hqR_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hqR
    rcases eq_or_lt_of_le hqR with hq1 | hq_gt1
    · rw [← hq1, div_one, ENNReal.rpow_one, ENNReal.rpow_one]
      simp_rw [ENNReal.rpow_one]
      rw [tsum_comm]
      calc ∑' j : Fin d → ℕ, ∑' m : Fin d → ℕ, M m j * u j
          = ∑' j : Fin d → ℕ, (∑' m : Fin d → ℕ, M m j) * u j := by
            simp_rw [ENNReal.tsum_mul_right]
        _ ≤ ∑' j : Fin d → ℕ, B * u j :=
            tsum_le_tsum fun j ↦ by gcongr; exact hcol j
        _ = B * ∑' j : Fin d → ℕ, u j := ENNReal.tsum_mul_left
    · set qR := q.toReal
      set q' := qR.conjExponent
      have hpq : qR.HolderConjugate q' := Real.HolderConjugate.conjExponent hq_gt1
      have hq'_pos : 0 < q' := hpq.symm.pos
      have hrow_rpow (m : Fin d → ℕ) :
          (∑' j : Fin d → ℕ, M m j * u j) ^ qR ≤
            B ^ (qR - 1) * ∑' j : Fin d → ℕ, M m j * (u j) ^ qR := by
        let μc : Measure (Fin d → ℕ) := Measure.count
        let f₁ : (Fin d → ℕ) → ℝ≥0∞ := fun j ↦ (M m j) ^ (1 / q')
        let f₂ : (Fin d → ℕ) → ℝ≥0∞ := fun j ↦ (M m j) ^ (1 / qR) * u j
        have hf_prod (j : Fin d → ℕ) : M m j * u j = (f₁ * f₂) j := by
          dsimp only [Pi.mul_apply, f₁, f₂]
          rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q') (1 / qR)
            (by positivity) (by positivity),
            hpq.symm.one_div_add_one_div, div_one, ENNReal.rpow_one]
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μc hpq.symm
          (Measurable.of_discrete (f := f₁)).aemeasurable
          (Measurable.of_discrete (f := f₂)).aemeasurable
        rw [lintegral_count, lintegral_count, lintegral_count] at hhold
        simp_rw [← hf_prod] at hhold
        have hf1_pow (j : Fin d → ℕ) : f₁ j ^ q' = M m j := by
          dsimp only [f₁]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'_pos.ne', ENNReal.rpow_one]
        have hf2_pow (j : Fin d → ℕ) : f₂ j ^ qR = M m j * (u j) ^ qR := by
          dsimp only [f₂]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hqR_pos.ne', ENNReal.rpow_one]
        simp_rw [hf1_pow, hf2_pow] at hhold
        have hrpow := ENNReal.rpow_le_rpow hhold hqR_pos.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, one_div_mul_cancel hqR_pos.ne', ENNReal.rpow_one,
          show 1 / q' * qR = qR - 1 by
            have := hpq.one_div_add_one_div
            have hmul : (1 / qR + 1 / q') * qR = (1 / 1) * qR := congrArg (· * qR) this
            rw [add_mul, one_div_mul_cancel hqR_pos.ne', div_one, one_mul] at hmul
            linarith] at hrpow
        exact hrpow.trans (by gcongr; exact hrow m)
      have hsum_le :
          ∑' m : Fin d → ℕ, (∑' j : Fin d → ℕ, M m j * u j) ^ qR ≤
            B ^ qR * ∑' j : Fin d → ℕ, (u j) ^ qR := by
        have hBq : B ^ (qR - 1) * B = B ^ qR := by
          have h := ENNReal.rpow_add_of_nonneg (x := B) (qR - 1) 1 (by linarith) zero_le_one
          rw [sub_add_cancel, ENNReal.rpow_one] at h
          exact h.symm
        calc ∑' m : Fin d → ℕ, (∑' j : Fin d → ℕ, M m j * u j) ^ qR
            ≤ ∑' m : Fin d → ℕ, B ^ (qR - 1) * ∑' j : Fin d → ℕ, M m j * (u j) ^ qR :=
              tsum_le_tsum hrow_rpow
          _ = B ^ (qR - 1) * ∑' j : Fin d → ℕ, (∑' m : Fin d → ℕ, M m j) * (u j) ^ qR := by
              rw [ENNReal.tsum_mul_left, tsum_comm]
              congr 1; simp_rw [ENNReal.tsum_mul_right]
          _ ≤ B ^ (qR - 1) * ∑' j : Fin d → ℕ, B * (u j) ^ qR :=
              mul_le_mul_right (tsum_le_tsum fun j ↦ by gcongr; exact hcol j) _
          _ = B ^ qR * ∑' j : Fin d → ℕ, (u j) ^ qR := by
              rw [ENNReal.tsum_mul_left, ← mul_assoc, hBq]
      calc (∑' m : Fin d → ℕ, (∑' j : Fin d → ℕ, M m j * u j) ^ qR) ^ (1 / qR)
          ≤ (B ^ qR * ∑' j : Fin d → ℕ, (u j) ^ qR) ^ (1 / qR) :=
            ENNReal.rpow_le_rpow hsum_le (by positivity)
        _ = B * (∑' j : Fin d → ℕ, (u j) ^ qR) ^ (1 / qR) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hqR_pos.ne', ENNReal.rpow_one]

end SchurScaleSum

/-! ### 5. Finite-Level-Set and Infinite-Series Atomic Decomposition -/

section AtomicDecomposition

/-- Infinite periodic atomic series
$f(x) = \sum_{\mathbf{j} \in \mathbb{N}^d} \sum_{\mathbf{k} \in \mathbb{B}_{\mathbf{j}}}
\lambda_{\mathbf{j}, \mathbf{k}} a_{\mathbf{j}, \mathbf{k}}(x)$ on `UnitAddTorus (Fin d)`. -/
def periodicAtomSeries {d : ℕ} (ψ : ℝ → ℝ) (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑' j : Fin d → ℕ, periodicAtomLevelSum ψ j (lam j) x

/-- Definitional unfolding of `PaperLib.UnitAddTorus.periodicAtomSeries`. -/
theorem periodicAtomSeries_def {d : ℕ} (ψ : ℝ → ℝ) (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    periodicAtomSeries ψ lam x =
      ∑' j : Fin d → ℕ, periodicAtomLevelSum ψ j (lam j) x := by rfl

@[simp]
theorem periodicAtomSeries_zero {d : ℕ} (ψ : ℝ → ℝ) (x : UnitAddTorus (Fin d)) :
    periodicAtomSeries ψ 0 x = 0 := by simp [periodicAtomSeries_def]

/-- Finite-support reduction of `periodicAtomSeries` when `lam j` vanishes outside a finite set of
levels `S`. -/
theorem periodicAtomSeries_eq_sum_of_support {d : ℕ} (ψ : ℝ → ℝ)
    (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ))
    (hsupp : ∀ j ∉ S, ∀ k ∈ periodicAtomBox j, lam j k = 0) (x : UnitAddTorus (Fin d)) :
    periodicAtomSeries ψ lam x = ∑ j ∈ S, periodicAtomLevelSum ψ j (lam j) x := by
  rw [periodicAtomSeries_def]
  exact tsum_eq_sum fun j hj ↦ by
    rw [periodicAtomLevelSum_def]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [hsupp j hj k hk, zero_mul]

/-- Shared atomic decomposition constant construction from `exists_atomBlockKernel1D_schur_bounds`
and `summable_and_tsum_scaleKernel1D_le`. -/
private lemma exists_atomic_schur_matrix_data {d : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) :
    ∃ (C_K L₀ A : ℝ), 0 < C_K ∧ 0 < A ∧ r < L₀ ∧
      (∀ n j : ℕ,
        ∫ y : UnitAddCircle, ‖atomBlockKernel1D φ ψ n j y‖ ≤
          C_K * atomDecayFactor L₀ n j * (2 : ℝ) ^ (-(j : ℤ))) ∧
      (∀ n j : ℕ, ∀ x : UnitAddCircle,
        ∑ k ∈ Finset.range (2 ^ j),
          ‖atomBlockKernel1D φ ψ n j
            (x - ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : UnitAddCircle))‖ ≤
          C_K * atomDecayFactor L₀ n j) ∧
      (∀ m : Fin d → ℕ,
        ∑' j : Fin d → ℕ,
          ENNReal.ofReal (C_K ^ d * ∏ i : Fin d, scaleKernel1D r L₀ (m i) (j i)) ≤
          ENNReal.ofReal ((C_K * A) ^ d)) ∧
      (∀ j : Fin d → ℕ,
        ∑' m : Fin d → ℕ,
          ENNReal.ofReal (C_K ^ d * ∏ i : Fin d, scaleKernel1D r L₀ (m i) (j i)) ≤
          ENNReal.ofReal ((C_K * A) ^ d)) := by
  let L : ℕ := Nat.ceil r + 3
  let L₀ : ℝ := (L : ℝ) - 2
  have hL₀_gt : r < L₀ := by
    dsimp [L₀, L]; push_cast
    linarith [Nat.le_ceil r]
  obtain ⟨C_K, hCK_pos, hschur⟩ := exists_atomBlockKernel1D_schur_bounds hφ hψ hsupp L
  obtain ⟨A, hA_pos, hrow1D, hcol1D⟩ := summable_and_tsum_scaleKernel1D_le hr hL₀_gt
  have hK_int (n j : ℕ) :
      ∫ y : UnitAddCircle, ‖atomBlockKernel1D φ ψ n j y‖ ≤
        C_K * atomDecayFactor L₀ n j * (2 : ℝ) ^ (-(j : ℤ)) := by
    refine (hschur n j).1.trans ?_
    gcongr
    exact atomDecayFactor_mono (by dsimp [L₀]; linarith : L₀ ≤ (L : ℝ)) n j
  have hK_sum (n j : ℕ) (x : UnitAddCircle) :
      ∑ k ∈ Finset.range (2 ^ j),
        ‖atomBlockKernel1D φ ψ n j
          (x - ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : UnitAddCircle))‖ ≤
        C_K * atomDecayFactor L₀ n j := (hschur n j).2 x
  have hmat_prod {f : Fin d → ℕ → ℝ} (hf_pos : ∀ i k, 0 < f i k)
      (hf_sum : ∀ i, Summable (f i) ∧ ∑' k : ℕ, f i k ≤ A) :
      ∑' idx : Fin d → ℕ, ENNReal.ofReal (C_K ^ d * ∏ i : Fin d, f i (idx i)) ≤
        ENNReal.ofReal ((C_K * A) ^ d) := by
    have hrewrite (idx : Fin d → ℕ) :
        ENNReal.ofReal (C_K ^ d * ∏ i : Fin d, f i (idx i)) =
          ENNReal.ofReal (C_K ^ d) * ∏ i : Fin d, ENNReal.ofReal (f i (idx i)) := by
      rw [ENNReal.ofReal_mul (pow_nonneg hCK_pos.le _),
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hf_pos i (idx i)).le]
    simp_rw [hrewrite, ENNReal.tsum_mul_left,
      tsum_pi_prod_ennreal_nat d (fun i k ↦ ENNReal.ofReal (f i k))]
    have hfac (i : Fin d) : ∑' k : ℕ, ENNReal.ofReal (f i k) ≤ ENNReal.ofReal A := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hf_pos i k).le) (hf_sum i).1]
      exact ENNReal.ofReal_le_ofReal (hf_sum i).2
    calc ENNReal.ofReal (C_K ^ d) * ∏ i : Fin d, ∑' k : ℕ, ENNReal.ofReal (f i k)
        ≤ ENNReal.ofReal (C_K ^ d) * ∏ _i : Fin d, ENNReal.ofReal A :=
          mul_le_mul_right (Finset.prod_le_prod fun i _ ↦ hfac i) _
      _ = ENNReal.ofReal ((C_K * A) ^ d) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow hA_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hCK_pos.le _),
            mul_pow]
  exact ⟨C_K, L₀, A, hCK_pos, hA_pos, hL₀_gt, hK_int, hK_sum,
    fun m ↦ hmat_prod (fun i k ↦ scaleKernel1D_pos r L₀ (m i) k) (fun i ↦ hrow1D (m i)),
    fun j ↦ hmat_prod (fun i n ↦ scaleKernel1D_pos r L₀ n (j i)) (fun i ↦ hcol1D (j i))⟩

/-- Combine a pointwise levelwise Schur bound `mixedBesovBlockTerm f m ≤ ∑' j, M m j * u j` with
the discrete Schur test `schur_lq_tsum_le` to bound `mixedBesovENorm`. -/
private lemma mixedBesovENorm_le_of_schur_block {d : ℕ} {φ : ℕ → ℝ → ℝ} {r : ℝ}
    {p q : ℝ≥0∞} (hq : 1 ≤ q) {B : ℝ≥0∞} {M : (Fin d → ℕ) → (Fin d → ℕ) → ℝ≥0∞}
    (hrow : ∀ m : Fin d → ℕ, ∑' j : Fin d → ℕ, M m j ≤ B)
    (hcol : ∀ j : Fin d → ℕ, ∑' m : Fin d → ℕ, M m j ≤ B)
    (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) (f : UnitAddTorus (Fin d) → ℝ)
    (hblock : ∀ m : Fin d → ℕ, mixedBesovBlockTerm φ r p f m ≤
      ∑' j : Fin d → ℕ, M m j * (atomSeqWeight d r p j * atomSeqInnerENorm p lam j)) :
    mixedBesovENorm φ r p q f ≤ B * atomSeqENorm d r p q lam := by
  have hschur := schur_lq_tsum_le hq hrow hcol
    (fun j ↦ atomSeqWeight d r p j * atomSeqInnerENorm p lam j)
  rw [mixedBesovENorm_def, atomSeqENorm_def]
  by_cases hqt : q = ⊤
  · simp only [hqt, ↓reduceIte] at hschur ⊢
    exact (iSup_mono hblock).trans hschur
  · simp only [hqt, ↓reduceIte] at hschur ⊢
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hqt
    exact (ENNReal.rpow_le_rpow
      (tsum_le_tsum fun m ↦ ENNReal.rpow_le_rpow (hblock m) hq0.le)
      (one_div_pos.mpr hq0).le).trans hschur

/-- **Finite-sum atomic decomposition bound**: for `1 ≤ p, q ≤ ∞`, `0 < r`, and smooth compactly
supported mother atom `ψ` with `tsupport ψ ⊆ (0, 1)`, there exists a constant `C > 0`
(independent of `S` and `lam`) such that every finite-level-set atomic combination satisfies
`‖∑_{j ∈ S} ∑_{k ∈ B_j} lam j k * a_{j,k}‖_{S^r_{p,q} B} ≤ C * ‖lam‖_{s^r_{p,q} b}`. -/
theorem mixedBesovENorm_sum_periodicAtom_le {d : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) {r : ℝ} (hr : 0 < r)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Fin d → ℕ)) (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ),
      mixedBesovENorm φ r p q
        (fun x ↦ ∑ j ∈ S, periodicAtomLevelSum ψ j (lam j) x) ≤
        ENNReal.ofReal C * atomSeqENorm d r p q lam := by
  obtain ⟨C_K, L₀, A, hCK_pos, hA_pos, _, hK_int, hK_sum, hmat_row, hmat_col⟩ :=
    exists_atomic_schur_matrix_data (d := d) hφ hψ hsupp hr
  refine ⟨(C_K * A) ^ d, pow_pos (mul_pos hCK_pos hA_pos) d, fun S lam ↦ ?_⟩
  refine mixedBesovENorm_le_of_schur_block hq hmat_row hmat_col lam _ fun m ↦ ?_
  have hsub : ∀ T : Finset (Fin d → ℕ),
      mixedBesovBlockTerm φ r p
        (fun x ↦ ∑ j ∈ T, periodicAtomLevelSum ψ j (lam j) x) m ≤
        ∑ j ∈ T, mixedBesovBlockTerm φ r p (periodicAtomLevelSum ψ j (lam j)) m := by
    classical
    intro T; induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change mixedBesovBlockTerm φ r p 0 m ≤ 0
      rw [mixedBesovBlockTerm_zero]
    | insert j₀ T hj₀ ih =>
      have hsum_eq : (fun x : UnitAddTorus (Fin d) ↦
          ∑ j ∈ insert j₀ T, periodicAtomLevelSum ψ j (lam j) x) =
          periodicAtomLevelSum ψ j₀ (lam j₀) +
            fun x ↦ ∑ j ∈ T, periodicAtomLevelSum ψ j (lam j) x := by
        ext x; simp [Finset.sum_insert hj₀]
      rw [hsum_eq, Finset.sum_insert hj₀]
      exact (mixedBesovBlockTerm_add_le φ r hp
        (integrable_periodicAtomLevelSum hψ.continuous hsupp j₀ (lam j₀))
        (integrable_finsetSum _ fun j _ ↦
          integrable_periodicAtomLevelSum hψ.continuous hsupp j (lam j)) m).trans
        (add_le_add le_rfl ih)
  exact (hsub S).trans ((Finset.sum_le_sum fun j _ ↦
    mixedBesovBlockTerm_periodicAtomLevelSum_le φ hψ.continuous hsupp hp hCK_pos hK_int hK_sum
      m j lam).trans (sum_le_tsum S))

/-- Membership in $S^r_{p,q} B(\mathbb{T}^d)$ for any finite-level-set periodic atomic linear
combination. -/
theorem memMixedBesov_sum_periodicAtom {d : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) {r : ℝ} (hr : 0 < r)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (S : Finset (Fin d → ℕ)) (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) :
    MemMixedBesov φ r p q (fun x ↦ ∑ j ∈ S, periodicAtomLevelSum ψ j (lam j) x) := by
  rw [memMixedBesov_iff]
  refine ⟨integrable_finsetSum _ fun j _ ↦
    integrable_periodicAtomLevelSum hψ.continuous hsupp j (lam j), ?_⟩
  let lamS : (Fin d → ℕ) → (Fin d → ℕ) → ℝ := fun j k ↦ if j ∈ S then lam j k else 0
  have heq : (fun x : UnitAddTorus (Fin d) ↦ ∑ j ∈ S, periodicAtomLevelSum ψ j (lam j) x) =
      fun x ↦ ∑ j ∈ S, periodicAtomLevelSum ψ j (lamS j) x := by
    ext x; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [periodicAtomLevelSum_def, lamS, hj]
  rw [heq]
  obtain ⟨C, _, hbd⟩ := mixedBesovENorm_sum_periodicAtom_le (d := d) hφ hψ hsupp hr hp hq
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hlamS_fin : atomSeqENorm d r p q lamS ≠ ⊤ := by
    have hterm_fin (j : Fin d → ℕ) :
        atomSeqWeight d r p j * atomSeqInnerENorm p lamS j ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (atomSeqInnerENorm_ne_top hp0 lamS j)
    have hterm_zero (j : Fin d → ℕ) (hj : j ∉ S) :
        atomSeqWeight d r p j * atomSeqInnerENorm p lamS j = 0 := by
      rw [atomSeqInnerENorm_eq_zero_of_forall hp0 (fun k _ ↦ by simp [lamS, hj]), mul_zero]
    by_cases hqt : q = ⊤
    · subst hqt; rw [atomSeqENorm_top]
      have hsup_eq : (⨆ j : Fin d → ℕ, atomSeqWeight d r p j * atomSeqInnerENorm p lamS j) ≤
          ∑ j ∈ S, atomSeqWeight d r p j * atomSeqInnerENorm p lamS j := by
        refine iSup_le fun j ↦ ?_
        by_cases hj : j ∈ S
        · exact Finset.single_le_sum
            (f := fun j' ↦ atomSeqWeight d r p j' * atomSeqInnerENorm p lamS j')
            (fun _ _ ↦ zero_le) hj
        · rw [hterm_zero j hj]; exact zero_le
      exact ne_top_of_le_ne_top
        (ENNReal.sum_lt_top.mpr fun j _ ↦ (hterm_fin j).lt_top).ne hsup_eq
    · rw [atomSeqENorm_of_ne_top d r p hqt]
      have hqR_pos : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hqt
      rw [tsum_eq_sum (s := S) fun j hj ↦ by
        rw [hterm_zero j hj, ENNReal.zero_rpow_of_pos hqR_pos]]
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.sum_lt_top.mpr fun j _ ↦
          (ENNReal.rpow_ne_top_of_nonneg hqR_pos.le (hterm_fin j)).lt_top).ne
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlamS_fin) (hbd S lamS)

/-- $L^1$ norm bound for a single atomic level in terms of the weighted sequence term:
`∫ |periodicAtomLevelSum ψ j (lam j) x| ≤ (∫ |ψ|)^d * 2^(-r |j|_1) * (atomSeqWeight * inner)`. -/
private lemma integral_abs_periodicAtomLevelSum_le_weight {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) (r : ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) (j : Fin d → ℕ) :
    ∫ x : UnitAddTorus (Fin d), |periodicAtomLevelSum ψ j (lam j) x| ≤
      (∫ u : ℝ, |ψ u|) ^ d * (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * r) *
        (atomSeqWeight d r p j * atomSeqInnerENorm p lam j).toReal := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hfin_in := atomSeqInnerENorm_ne_top hp0 lam j
  rw [integral_abs_periodicAtomLevelSum hψ hsupp j (lam j), atomSeqWeight_def,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _)]
  have hsum_le : (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℤ))) * ∑ k ∈ periodicAtomBox j, |lam j k| ≤
      (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * (if p = ⊤ then 0 else 1 / p.toReal)) *
        (atomSeqInnerENorm p lam j).toReal := by
    by_cases hpt : p = ⊤
    · subst hpt
      simp only [↓reduceIte, mul_zero, Real.rpow_zero, one_mul]
      have hk_le (k : Fin d → ℕ) (hk : k ∈ periodicAtomBox j) :
          |lam j k| ≤ (atomSeqInnerENorm ⊤ lam j).toReal := by
        have h1 := ofReal_abs_le_atomSeqInnerENorm (p := ⊤) hp0 lam hk
        have h2 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin_in).mpr h1
        rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
      calc (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℤ))) * ∑ k ∈ periodicAtomBox j, |lam j k|
          ≤ (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℤ))) *
              ∑ _k ∈ periodicAtomBox j, (atomSeqInnerENorm ⊤ lam j).toReal :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk_le) (by positivity)
        _ = (atomSeqInnerENorm ⊤ lam j).toReal := by
            rw [Finset.sum_const, nsmul_eq_mul, card_periodicAtomBox, ← mul_assoc]
            have hcanc : (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℤ))) *
                ((2 ^ (∑ i : Fin d, j i) : ℕ) : ℝ) = 1 := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_sum, neg_add_cancel, zpow_zero]
            rw [hcanc, one_mul]
    · simp only [hpt, ↓reduceIte]
      have hpR : 1 ≤ p.toReal := by
        simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
      have hpR_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpR
      have hholder := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := periodicAtomBox j)
        (f := fun k ↦ |lam j k|) hpR (fun k _ ↦ abs_nonneg _)
      have hroot := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg _) _) hholder
        (one_div_pos.mpr hpR_pos).le
      rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ abs_nonneg _),
        mul_one_div_cancel hpR_pos.ne', Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (Nat.cast_nonneg _)] at hroot
      have hcard_exp : ((periodicAtomBox j).card : ℝ) ^ ((p.toReal - 1) * (1 / p.toReal)) =
          (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (1 - 1 / p.toReal)) := by
        rw [card_periodicAtomBox, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two, Nat.cast_sum]
        congr 1; field_simp [hpR_pos.ne']
      have hin_eq : (∑ k ∈ periodicAtomBox j, |lam j k| ^ p.toReal) ^ (1 / p.toReal) =
          (atomSeqInnerENorm p lam j).toReal := by
        rw [atomSeqInnerENorm_of_ne_top hpt]
        have hsum_ofR : ∑ k ∈ periodicAtomBox j, (ENNReal.ofReal |lam j k|) ^ p.toReal =
            ENNReal.ofReal (∑ k ∈ periodicAtomBox j, |lam j k| ^ p.toReal) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
          exact Finset.sum_congr rfl fun k _ ↦
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (lam j k)) hpR_pos.le
        rw [hsum_ofR, ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (one_div_pos.mpr hpR_pos).le,
          ENNReal.toReal_ofReal (Real.rpow_nonneg
            (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)]
      rw [hcard_exp, hin_eq] at hroot
      calc (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℤ))) * ∑ k ∈ periodicAtomBox j, |lam j k|
          ≤ (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℤ))) *
              ((2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (1 - 1 / p.toReal)) *
                (atomSeqInnerENorm p lam j).toReal) :=
            mul_le_mul_of_nonneg_left hroot (by positivity)
        _ = (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * (1 / p.toReal)) *
              (atomSeqInnerENorm p lam j).toReal := by
            rw [← mul_assoc]; congr 1
            rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_sum]
            simp_rw [Int.cast_natCast]
            rw [← Real.rpow_add two_pos]; congr 1; ring
  have hI_nn : 0 ≤ (∫ u : ℝ, |ψ u|) ^ d := pow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) d
  set α : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  calc (∫ u : ℝ, |ψ u|) ^ d * (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℤ))) *
        ∑ k ∈ periodicAtomBox j, |lam j k|
      = (∫ u : ℝ, |ψ u|) ^ d *
          ((2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℤ))) * ∑ k ∈ periodicAtomBox j, |lam j k|) :=
        mul_assoc _ _ _
    _ ≤ (∫ u : ℝ, |ψ u|) ^ d *
          ((2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * α) * (atomSeqInnerENorm p lam j).toReal) :=
        mul_le_mul_of_nonneg_left hsum_le hI_nn
    _ = (∫ u : ℝ, |ψ u|) ^ d * (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * r) *
          ((2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (r - α)) *
            (atomSeqInnerENorm p lam j).toReal) := by
        have hexp : (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * α) =
            (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * r) *
              (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (r - α)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        rw [hexp]; ring

/-- Absolute $L^1$ summability, integrability of `periodicAtomSeries`, and termwise evaluation of
`mixedDyadicBlock` whenever `0 < r` and `atomSeqENorm d r p q lam ≠ ⊤`. -/
private lemma integrable_and_hasSum_mixedDyadicBlock_periodicAtomSeries {d : ℕ} (φ : ℕ → ℝ → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q)
    {lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ} (hlam : atomSeqENorm d r p q lam ≠ ⊤) :
    Integrable (periodicAtomSeries ψ lam) volume ∧
      ∀ m : Fin d → ℕ, ∀ x : UnitAddTorus (Fin d),
        HasSum (fun j : Fin d → ℕ ↦
          mixedDyadicBlock φ m (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ)) x)
          (mixedDyadicBlock φ m (fun z ↦ (periodicAtomSeries ψ lam z : ℂ)) x) := by
  let g : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℝ := fun j ↦ periodicAtomLevelSum ψ j (lam j)
  have hg_cont (j : Fin d → ℕ) : Continuous (g j) :=
    continuous_periodicAtomLevelSum hψ hsupp j (lam j)
  have hg_int (j : Fin d → ℕ) : Integrable (g j) volume :=
    integrable_periodicAtomLevelSum hψ hsupp j (lam j)
  set B : ℝ := (atomSeqENorm d r p q lam).toReal
  let ρ : ℝ := (2 : ℝ) ^ (-r)
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ1 : ρ < 1 := (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)).trans_eq
    (Real.rpow_zero 2)
  have hgeom : Summable (fun j : Fin d → ℕ ↦ ∏ i : Fin d, ρ ^ (j i)) := by
    have hpi : ∀ k : ℕ, Summable (fun j : Fin k → ℕ ↦ ∏ i : Fin k, ρ ^ (j i)) := by
      intro k; induction k with
      | zero => exact (hasSum_fintype _).summable
      | succ k ih =>
        let e : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
        have hp_sum := (summable_geometric_of_lt_one hρ0.le hρ1).mul_of_nonneg ih
          (fun _ ↦ pow_nonneg hρ0.le _) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ0.le _)
        exact e.summable_iff.mp (hp_sum.congr fun q' ↦ by
          dsimp only [Function.comp_def, e]
          rw [Fin.prod_univ_succ]; rfl)
    exact hpi d
  have hsum_l1 : Summable (fun j : Fin d → ℕ ↦ ∫ x : UnitAddTorus (Fin d), ‖g j x‖) := by
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (hgeom.mul_left ((∫ u : ℝ, |ψ u|) ^ d * B))
    have hle_B : (atomSeqWeight d r p j * atomSeqInnerENorm p lam j).toReal ≤ B := by
      have h1 := atomSeqWeight_mul_inner_le_atomSeqENorm (r := r) (p := p) hq lam j
      exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hlam h1) hlam).mpr h1
    have hprod_eq : (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * r) = ∏ i : Fin d, ρ ^ (j i) := by
      simp_rw [show ∀ i : Fin d, ρ ^ (j i) = (2 : ℝ) ^ (-(j i : ℝ) * r) from fun i ↦ by
        rw [← Real.rpow_natCast ρ, ← Real.rpow_mul zero_le_two]; congr 1; ring]
      rw [← Real.rpow_sum_of_pos two_pos, ← Finset.sum_mul, Finset.sum_neg_distrib]
    have hbd := (integral_abs_periodicAtomLevelSum_le_weight hψ hsupp r hp lam j).trans
      (mul_le_mul_of_nonneg_left hle_B
        (mul_nonneg (pow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) d)
          (Real.rpow_nonneg zero_le_two _)))
    rw [hprod_eq] at hbd
    simpa [Real.norm_eq_abs, g, mul_assoc, mul_left_comm, mul_comm] using hbd
  have htsum_lint : ∑' j : Fin d → ℕ, ∫⁻ x : UnitAddTorus (Fin d), ‖g j x‖ₑ ≠ ⊤ := by
    have heq (j : Fin d → ℕ) : ∫⁻ x : UnitAddTorus (Fin d), ‖g j x‖ₑ =
        ENNReal.ofReal (∫ x : UnitAddTorus (Fin d), ‖g j x‖) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (hg_int j)).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_l1]
    exact ENNReal.ofReal_ne_top
  have hlin_tsum : ∫⁻ x : UnitAddTorus (Fin d), ∑' j : Fin d → ℕ, ‖g j x‖ₑ ≠ ⊤ := by
    rwa [lintegral_tsum fun j ↦ (hg_int j).1.eNorm]
  have hf_int : Integrable (periodicAtomSeries ψ lam) volume := by
    have hmeas : StronglyMeasurable (periodicAtomSeries ψ lam) := by
      rw [show periodicAtomSeries ψ lam = fun x ↦ ∑' j : Fin d → ℕ, g j x from
        funext (periodicAtomSeries_def ψ lam)]
      exact StronglyMeasurable.tsum fun j ↦ (hg_cont j).stronglyMeasurable
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    dsimp [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlin_tsum.lt_top
    rw [periodicAtomSeries_def]
    exact eNorm_tsum_le_tsum_eNorm
  have hae_summable :
      ∀ᵐ x : UnitAddTorus (Fin d) ∂volume, Summable (fun j : Fin d → ℕ ↦ g j x) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j ↦ (hg_int j).1.eNorm) hlin_tsum]
      with x hx
    exact Summable.of_norm (tsum_eNorm_ne_top_iff_summable_norm.mp hx.ne)
  have hmfc_hasSum (ν : Fin d → ℤ) :
      HasSum (fun j : Fin d → ℕ ↦ mFourierCoeff (fun z ↦ (g j z : ℂ)) ν)
        (mFourierCoeff (fun z ↦ (periodicAtomSeries ψ lam z : ℂ)) ν) := by
    let F : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℂ := fun j z ↦ mFourier (-ν) z • (g j z : ℂ)
    have hF_int (j : Fin d → ℕ) : Integrable (F j) volume :=
      (((mFourier (-ν)).continuous).smul
        (Complex.continuous_ofReal.comp (hg_cont j))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hF_norm (j : Fin d → ℕ) (z : UnitAddTorus (Fin d)) : ‖F j z‖ = ‖g j z‖ := by
      dsimp only [F]
      rw [smul_eq_mul, norm_mul, norm_mFourier_apply, one_mul, Complex.norm_real]
    have hF_sum : Summable (fun j : Fin d → ℕ ↦ ∫ z : UnitAddTorus (Fin d), ‖F j z‖) := by
      simpa [hF_norm] using hsum_l1
    have hhs := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    have hae_eq : (fun z : UnitAddTorus (Fin d) ↦ ∑' j : Fin d → ℕ, F j z) =ᵐ[volume]
        fun z ↦ mFourier (-ν) z • (periodicAtomSeries ψ lam z : ℂ) := by
      filter_upwards [hae_summable] with z hz
      have hC : HasSum (fun j : Fin d → ℕ ↦ (g j z : ℂ)) (periodicAtomSeries ψ lam z : ℂ) := by
        rw [periodicAtomSeries_def]
        exact Complex.ofRealCLM.hasSum hz.hasSum
      exact (hC.mul_left (mFourier (-ν) z)).tsum_eq
    rw [integral_congr_ae hae_eq] at hhs
    simpa only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, F] using hhs
  refine ⟨hf_int, fun m x ↦ ?_⟩
  rw [mixedDyadicBlock_apply]
  have hterm (ν : Fin d → ℤ) :
      HasSum (fun j : Fin d → ℕ ↦ mFourierCoeff (fun z ↦ (g j z : ℂ)) ν *
          (∏ i : Fin d, (φ (m i) (ν i : ℝ) : ℂ)) * mFourier ν x)
        (mFourierCoeff (fun z ↦ (periodicAtomSeries ψ lam z : ℂ)) ν *
          (∏ i : Fin d, (φ (m i) (ν i : ℝ) : ℂ)) * mFourier ν x) :=
    ((hmfc_hasSum ν).mul_right (∏ i : Fin d, (φ (m i) (ν i : ℝ) : ℂ))).mul_right (mFourier ν x)
  simpa only [mixedDyadicBlock_apply, g] using hasSum_sum (s := mixedFreqBox m) fun ν _ ↦ hterm ν

/-- **Infinite-series atomic decomposition bound**: for `1 ≤ p, q ≤ ∞`, `0 < r`, and smooth
compactly supported mother atom `ψ` with `tsupport ψ ⊆ (0, 1)`, there exists `C > 0`
(depending only on `d, r, φ, ψ`) such that for every array `lam`,
`‖periodicAtomSeries ψ lam‖_{S^r_{p,q} B} ≤ C * ‖lam‖_{s^r_{p,q} b}`. -/
theorem mixedBesovENorm_periodicAtomSeries_le {d : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) {r : ℝ} (hr : 0 < r)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ,
      mixedBesovENorm φ r p q (periodicAtomSeries ψ lam) ≤
        ENNReal.ofReal C * atomSeqENorm d r p q lam := by
  obtain ⟨C_K, L₀, A, hCK_pos, hA_pos, _, hK_int, hK_sum, hmat_row, hmat_col⟩ :=
    exists_atomic_schur_matrix_data (d := d) hφ hψ hsupp hr
  refine ⟨(C_K * A) ^ d, pow_pos (mul_pos hCK_pos hA_pos) d, fun lam ↦ ?_⟩
  by_cases hlam : atomSeqENorm d r p q lam = ⊤
  · rw [hlam, ENNReal.mul_top (by positivity : ENNReal.ofReal ((C_K * A) ^ d) ≠ 0)]
    exact le_top
  obtain ⟨_, hhasSum_block⟩ := integrable_and_hasSum_mixedDyadicBlock_periodicAtomSeries φ
    hψ.continuous hsupp hr hp (lt_of_lt_of_le zero_lt_one hq) hlam
  refine mixedBesovENorm_le_of_schur_block hq hmat_row hmat_col lam _ fun m ↦ ?_
  let F_j : (Fin d → ℕ) → UnitAddTorus (Fin d) → ℂ := fun j ↦
    mixedDyadicBlock φ m (fun z ↦ (periodicAtomLevelSum ψ j (lam j) z : ℂ))
  let F_tot : UnitAddTorus (Fin d) → ℂ :=
    mixedDyadicBlock φ m (fun z ↦ (periodicAtomSeries ψ lam z : ℂ))
  have hpartial_le (S : Finset (Fin d → ℕ)) :
      eLpNorm (fun x ↦ ∑ j ∈ S, F_j j x) p volume ≤
        ∑' j : Fin d → ℕ, eLpNorm (F_j j) p volume := by
    have hfn : (fun x : UnitAddTorus (Fin d) ↦ ∑ j ∈ S, F_j j x) = ∑ j ∈ S, F_j j := by
      ext x; simp
    rw [hfn]
    exact (eLpNorm_sum_le hp).trans (sum_le_tsum S)
  have heLp_tot : eLpNorm F_tot p volume ≤ ∑' j : Fin d → ℕ, eLpNorm (F_j j) p volume :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hpartial_le)
      (fun S ↦ (continuous_finsetSum S fun j _ ↦
        continuous_mixedDyadicBlock φ m _).aestronglyMeasurable)
      (continuous_mixedDyadicBlock φ m _).aestronglyMeasurable
      (Eventually.of_forall (hhasSum_block m))
  rw [mixedBesovBlockTerm_def]
  calc ENNReal.ofReal ((2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * r)) * eLpNorm F_tot p volume
      ≤ ENNReal.ofReal ((2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * r)) *
          ∑' j : Fin d → ℕ, eLpNorm (F_j j) p volume := mul_le_mul_right heLp_tot _
    _ = ∑' j : Fin d → ℕ, mixedBesovBlockTerm φ r p (periodicAtomLevelSum ψ j (lam j)) m := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun j ↦ (mixedBesovBlockTerm_def φ r p _ m).symm
    _ ≤ ∑' j : Fin d → ℕ, ENNReal.ofReal (C_K ^ d * ∏ i : Fin d, scaleKernel1D r L₀ (m i) (j i)) *
          (atomSeqWeight d r p j * atomSeqInnerENorm p lam j) :=
        tsum_le_tsum fun j ↦
          mixedBesovBlockTerm_periodicAtomLevelSum_le φ hψ.continuous hsupp hp hCK_pos hK_int
            hK_sum m j lam

/-- **Periodic atomic decomposition membership theorem**
(`\label{thm:an-fs-atomic-decomposition}`): if `1 ≤ p, q ≤ ∞`, `0 < r`, `ψ ∈ C^∞(ℝ)` with
`tsupport ψ ⊆ (0, 1)`, and `atomSeqENorm d r p q lam ≠ ⊤`, then `periodicAtomSeries ψ lam`
belongs to $S^r_{p,q} B(\mathbb{T}^d)$. -/
theorem memMixedBesov_periodicAtomSeries {d : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) {r : ℝ} (hr : 0 < r)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ} (hlam : atomSeqENorm d r p q lam ≠ ⊤) :
    MemMixedBesov φ r p q (periodicAtomSeries ψ lam) := by
  obtain ⟨hf_int, _⟩ := integrable_and_hasSum_mixedDyadicBlock_periodicAtomSeries φ
    hψ.continuous hsupp hr hp (lt_of_lt_of_le zero_lt_one hq) hlam
  obtain ⟨C, _, hbd⟩ := mixedBesovENorm_periodicAtomSeries_le (d := d) hφ hψ hsupp hr hp hq
  rw [memMixedBesov_iff]
  exact ⟨hf_int, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlam) (hbd lam)⟩

end AtomicDecomposition

/-! ### 6. Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness: there exists a smooth bump mother atom
$\psi \in C_c^\infty(\mathbb{R})$ with $\mathrm{supp}(\psi) \subset (0, 1)$ and $\psi(1 / 2) = 1$
such that the nontrivial periodic atom $a_{\mathbf{0}, \mathbf{0}}$ evaluates to $1$ at
$(1 / 2, \dots, 1 / 2)$, vanishes at $0$ when $d \ge 1$, and belongs to $S^r_{p,q} B(\mathbb{T}^d)$
for all $1 \le p, q \le \infty$ and $r > 0$. -/
theorem memMixedBesov_single_bump_atom {d : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) {r : ℝ} (hr : 0 < r)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo (0 : ℝ) 1 ∧ ψ (1 / 2) = 1 ∧
      periodicAtom ψ (0 : Fin d → ℕ) 0
        (fun _ : Fin d ↦ ((1 / 2 : ℝ) : UnitAddCircle)) = 1 ∧
      (1 ≤ d → periodicAtom ψ 0 0 (0 : UnitAddTorus (Fin d)) = 0) ∧
      MemMixedBesov φ r p q (periodicAtom ψ (0 : Fin d → ℕ) 0) := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hb_smooth : ContDiff ℝ ∞ b := b.contDiff
  have hb_supp : tsupport (b : ℝ → ℝ) ⊆ Ioo (0 : ℝ) 1 := by
    rw [b.tsupport_eq]
    intro u hu
    rw [Metric.mem_closedBall, Real.dist_eq] at hu
    have habs := abs_le.mp hu
    exact ⟨by dsimp [b] at habs; linarith, by dsimp [b] at habs; linarith⟩
  have hb_half : (b : ℝ → ℝ) (1 / 2) = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [b]; norm_num))
  have hatom_half :
      periodicAtom b (0 : Fin d → ℕ) 0
        (fun _ : Fin d ↦ ((1 / 2 : ℝ) : UnitAddCircle)) = 1 := by
    rw [periodicAtom_def]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hev : (AddCircle.equivIco (1 : ℝ) 0 (((1 / 2 : ℝ) : UnitAddCircle)) : ℝ) = 1 / 2 :=
      AddCircle.equivIco_coe_of_mem (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ico 0 (0 + 1))
    simp only [Pi.zero_apply, pow_zero, one_mul, Nat.cast_zero, sub_zero]
    rw [hev, hb_half]
  have hatom_zero (hd : 1 ≤ d) : periodicAtom b 0 0 (0 : UnitAddTorus (Fin d)) = 0 := by
    let i₀ : Fin d := ⟨0, hd⟩
    rw [periodicAtom_def]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hev : (AddCircle.equivIco (1 : ℝ) 0 ((0 : UnitAddTorus (Fin d)) i₀) : ℝ) = 0 := by
      change (AddCircle.equivIco (1 : ℝ) 0 ((0 : ℝ) : UnitAddCircle) : ℝ) = 0
      exact AddCircle.equivIco_coe_of_mem (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Ico 0 (0 + 1))
    simp only [Pi.zero_apply, pow_zero, one_mul, Nat.cast_zero, sub_zero] at *
    rw [hev]
    exact b.zero_of_le_dist (by rw [Real.dist_eq]; dsimp [b]; norm_num)
  let lam : (Fin d → ℕ) → (Fin d → ℕ) → ℝ := fun j k ↦ if j = 0 ∧ k = 0 then 1 else 0
  have hmem0 : (0 : Fin d → ℕ) ∈ periodicAtomBox (0 : Fin d → ℕ) := by
    rw [mem_periodicAtomBox]; intro i; simp
  have hser_eq : periodicAtomSeries b lam = periodicAtom b (0 : Fin d → ℕ) 0 := by
    funext x
    rw [periodicAtomSeries_eq_sum_of_support b lam {0}
      (fun j hj k _ ↦ by simp [lam, show j ≠ 0 by simpa using hj]) x,
      Finset.sum_singleton, periodicAtomLevelSum_def,
      Finset.sum_eq_single 0
        (fun k _ hne ↦ by simp [lam, hne])
        (fun hnot ↦ absurd hmem0 hnot)]
    simp [lam]
  have hmem := memMixedBesov_sum_periodicAtom (d := d) hφ hb_smooth hb_supp hr hp hq {0} lam
  have hsum_eq : (fun x : UnitAddTorus (Fin d) ↦ ∑ j ∈ ({0} : Finset (Fin d → ℕ)),
      periodicAtomLevelSum b j (lam j) x) = periodicAtom b (0 : Fin d → ℕ) 0 := by
    rw [← hser_eq]; funext x
    exact (periodicAtomSeries_eq_sum_of_support b lam {0}
      (fun j hj k _ ↦ by simp [lam, show j ≠ 0 by simpa using hj]) x).symm
  rw [hsum_eq] at hmem
  exact ⟨b, hb_smooth, hb_supp, hb_half, hatom_half, hatom_zero, hmem⟩

end Witness

end PaperLib.UnitAddTorus
