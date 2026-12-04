module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SharpGarding.FriedrichsTaylor

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Frequency-Averaging Remainder (`T₀ - a ∈ S⁰_{0,0}`) for Friedrichs Symmetrization

Establishes via symmetric second-order Taylor expansion in the rescaling parameter `s ∈ [-1, 1]`
that the zeroth-order spatial piece `(∫ η, t0Slice a η p) - a p` of `friedrichsSymbol a - a`
belongs to the uniform symbol class `S⁰_{0,0}`.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap Topology

namespace TauCeti.Symbol

section SharedHelpers

variable {n : ℕ}

private theorem one_add_norm_sq_pos'' (ζ : CoordinateSpace n) : (0 : ℝ) < 1 + ‖ζ‖ ^ 2 := by
  positivity

/-- Positivity of the Friedrichs bracket ratio `friedrichsRatio u s ζ`. -/
theorem friedrichsRatio_pos (u : CoordinateSpace n) (s : ℝ) (ζ : CoordinateSpace n) :
    0 < friedrichsRatio u s ζ := by
  rw [friedrichsRatio_def]
  exact div_pos (one_add_norm_sq_pos'' _) (one_add_norm_sq_pos'' _)

/-- Finite sums of uniform symbols remain in the same symbol class `S^m_{ρ,δ}`. -/
theorem isUniformSymbol_finset_sum {V W ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {m ρ δ : ℝ} (s : Finset ι) (f : ι → CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (hf : ∀ i ∈ s, IsUniformSymbol m ρ δ (f i)) :
    IsUniformSymbol m ρ δ (fun p ↦ ∑ i ∈ s, f i p) := by
  induction s using Finset.cons_induction with
  | empty =>
    change IsUniformSymbol m ρ δ (0 : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    exact isUniformSymbol_zero m ρ δ
  | cons i s' hi ih =>
    have hsp : (fun p ↦ ∑ j ∈ Finset.cons i s' hi, f j p) =
        fun p ↦ f i p + ∑ j ∈ s', f j p := by
      ext1 p; simp [Finset.sum_cons]
    rw [hsp]
    exact (hf i (Finset.mem_cons_self _ _)).add (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private theorem mixedDeriv_finset_sum {A ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (s : Finset ι) (f : ι → CoordinateSpace n × CoordinateSpace n → A)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (α β : List (Fin n)) (x ζ : CoordinateSpace n) :
    mixedDeriv α β (fun q ↦ ∑ i ∈ s, f i q) x ζ = ∑ i ∈ s, mixedDeriv α β (f i) x ζ := by
  induction s using Finset.cons_induction with
  | empty =>
    change mixedDeriv α β 0 x ζ = 0
    simp [mixedDeriv_zero]
  | cons i s' hi ih =>
    have hsp : (fun q ↦ ∑ j ∈ Finset.cons i s' hi, f j q) =
        f i + fun q ↦ ∑ j ∈ s', f j q := by
      ext q; simp [Finset.sum_cons]
    have hfi : ContDiff ℝ ∞ (f i) := hf i (Finset.mem_cons_self _ _)
    have hfs : ∀ j ∈ s', ContDiff ℝ ∞ (f j) := fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    rw [hsp, mixedDeriv_add hfi (ContDiff.sum hfs), ih hfs, Finset.sum_cons]

private theorem integral_neg_coord {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : CoordinateSpace n → A) :
    ∫ u : CoordinateSpace n, f (-u) = ∫ u : CoordinateSpace n, f u := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure (CoordinateSpace n))) f (-1 : ℝ)
  simpa [neg_one_smul, abs_inv, abs_pow] using h

end SharedHelpers

section Term0Remainder

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private def phi0 (n : ℕ) (q : CoordinateSpace n × ℝ) : ℝ :=
  q.2 ^ (-(n : ℝ) / 4) * (friedrichsMollifier n (q.2 ^ (-1 / 4 : ℝ) • q.1)) ^ 2

private def phi1 (n : ℕ) (q : CoordinateSpace n × ℝ) : ℝ :=
  fderiv ℝ (phi0 n) q (0, 1)

private def phi2 (n : ℕ) (q : CoordinateSpace n × ℝ) : ℝ :=
  fderiv ℝ (phi1 n) q (0, 1)

private theorem contDiffOn_phi0 (n : ℕ) :
    ContDiffOn ℝ ∞ (phi0 n) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have hp1 : ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × ℝ ↦ q.2 ^ (-(n : ℝ) / 4))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    contDiffOn_snd.rpow_const_of_ne fun q hq ↦ (Set.mem_Ioi.1 hq.2).ne'
  have hp2 : ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × ℝ ↦ q.2 ^ (-1 / 4 : ℝ))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    contDiffOn_snd.rpow_const_of_ne fun q hq ↦ (Set.mem_Ioi.1 hq.2).ne'
  exact hp1.mul (((friedrichsMollifier n).smooth'.comp_contDiffOn (hp2.smul contDiffOn_fst)).pow 2)

private theorem contDiffOn_phi1 (n : ℕ) :
    ContDiffOn ℝ ∞ (phi1 n) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : CoordinateSpace n), (1 : ℝ))).contDiff.comp_contDiffOn
    ((contDiffOn_phi0 n).fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioi) (by simp))

private theorem contDiffOn_phi2 (n : ℕ) :
    ContDiffOn ℝ ∞ (phi2 n) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : CoordinateSpace n), (1 : ℝ))).contDiff.comp_contDiffOn
    ((contDiffOn_phi1 n).fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioi) (by simp))

private theorem hasDerivAt_phi0 (n : ℕ) (u : CoordinateSpace n) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun d' : ℝ ↦ phi0 n (u, d')) (phi1 n (u, d)) d := by
  have hdiff : DifferentiableAt ℝ (phi0 n) (u, d) :=
    ((contDiffOn_phi0 n).differentiableOn (by simp)).differentiableAt
      ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, Set.mem_Ioi.2 hd⟩)
  exact hdiff.hasFDerivAt.comp_hasDerivAt d ((hasDerivAt_const d u).prodMk (hasDerivAt_id d))

private theorem hasDerivAt_phi1 (n : ℕ) (u : CoordinateSpace n) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun d' : ℝ ↦ phi1 n (u, d')) (phi2 n (u, d)) d := by
  have hdiff : DifferentiableAt ℝ (phi1 n) (u, d) :=
    ((contDiffOn_phi1 n).differentiableOn (by simp)).differentiableAt
      ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, Set.mem_Ioi.2 hd⟩)
  exact hdiff.hasFDerivAt.comp_hasDerivAt d ((hasDerivAt_const d u).prodMk (hasDerivAt_id d))

private def ratioDeriv1 (u : CoordinateSpace n) (s : ℝ) (ζ : CoordinateSpace n) : ℝ :=
  2 * (⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ)) +
    2 * s * (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ))

private def ratioDeriv2 (u : CoordinateSpace n) (ζ : CoordinateSpace n) : ℝ :=
  2 * (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ))

private def h0Weight (u : CoordinateSpace n) (s : ℝ) (ζ : CoordinateSpace n) : ℝ :=
  phi0 n (u, friedrichsRatio u s ζ)

private def h1Weight (u : CoordinateSpace n) (s : ℝ) (ζ : CoordinateSpace n) : ℝ :=
  phi1 n (u, friedrichsRatio u s ζ) * ratioDeriv1 u s ζ

private def h2Weight (u : CoordinateSpace n) (s : ℝ) (ζ : CoordinateSpace n) : ℝ :=
  phi2 n (u, friedrichsRatio u s ζ) * (ratioDeriv1 u s ζ * ratioDeriv1 u s ζ) +
    phi1 n (u, friedrichsRatio u s ζ) * ratioDeriv2 u ζ

private def t0SecondDeriv (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (u : CoordinateSpace n) (s : ℝ) (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  h2Weight u s p.2 • a (p.1, friedrichsShift u s p.2) +
    (∑ j : Fin n, (2 * h1Weight u s p.2 * ((1 + ‖p.2‖ ^ 2) ^ (1 / 4 : ℝ) * u j)) •
      coordinateDeriv [j] (fun ξ ↦ a (p.1, ξ)) (friedrichsShift u s p.2)) +
    (∑ j : Fin n, ∑ k : Fin n,
      (h0Weight u s p.2 * ((1 + ‖p.2‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k))) •
        coordinateDeriv [k, j] (fun ξ ↦ a (p.1, ξ)) (friedrichsShift u s p.2))

private theorem contDiff_h0Weight (u : CoordinateSpace n) (s : ℝ) :
    ContDiff ℝ ∞ (h0Weight u s) :=
  (contDiffOn_phi0 n).comp_contDiff (contDiff_const.prodMk (contDiff_friedrichsRatio u s))
    fun y ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos u s y)⟩

private theorem contDiff_ratioDeriv1 (u : CoordinateSpace n) (s : ℝ) :
    ContDiff ℝ ∞ (ratioDeriv1 u s) := by
  have hbr (r : ℝ) : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ r) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
      fun y ↦ (one_add_norm_sq_pos'' y).ne'
  exact (contDiff_const.mul ((contDiff_id.inner ℝ contDiff_const).mul (hbr (-3 / 4)))).add
    (contDiff_const.mul (contDiff_const.mul (hbr (-1 / 2))))

private theorem contDiff_ratioDeriv2 (u : CoordinateSpace n) :
    ContDiff ℝ ∞ (ratioDeriv2 u) :=
  contDiff_const.mul (contDiff_const.mul
    ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
      fun y ↦ (one_add_norm_sq_pos'' y).ne'))

private theorem contDiff_h1Weight (u : CoordinateSpace n) (s : ℝ) :
    ContDiff ℝ ∞ (h1Weight u s) :=
  ((contDiffOn_phi1 n).comp_contDiff (contDiff_const.prodMk (contDiff_friedrichsRatio u s))
    fun y ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos u s y)⟩).mul (contDiff_ratioDeriv1 u s)

private theorem contDiff_h2Weight (u : CoordinateSpace n) (s : ℝ) :
    ContDiff ℝ ∞ (h2Weight u s) := by
  have h1 : ContDiff ℝ ∞ (fun y ↦ phi1 n (u, friedrichsRatio u s y)) :=
    (contDiffOn_phi1 n).comp_contDiff (contDiff_const.prodMk (contDiff_friedrichsRatio u s))
      fun y ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos u s y)⟩
  have h2 : ContDiff ℝ ∞ (fun y ↦ phi2 n (u, friedrichsRatio u s y)) :=
    (contDiffOn_phi2 n).comp_contDiff (contDiff_const.prodMk (contDiff_friedrichsRatio u s))
      fun y ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos u s y)⟩
  exact (h2.mul ((contDiff_ratioDeriv1 u s).mul (contDiff_ratioDeriv1 u s))).add
    (h1.mul (contDiff_ratioDeriv2 u))

private theorem exists_iteratedFDeriv_h0Weight_le (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : CoordinateSpace n) (s : ℝ), ‖u‖ ≤ 1 / 4 → |s| ≤ 1 →
      ∀ ζ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ i (h0Weight u s) ζ‖ ≤ M * (1 + ‖ζ‖ ^ 2) ^ (0 - (i : ℝ) / 2) := by
  obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_comp_friedrichsRatio_le (contDiffOn_phi0 n) i
  exact ⟨M, hM0, fun u s hu hs ζ ↦ by
    change ‖iteratedFDeriv ℝ i (fun y ↦ phi0 n (u, friedrichsRatio u s y)) ζ‖ ≤ _
    convert hM u s hu hs ζ using 3; ring⟩

private theorem exists_iteratedFDeriv_h1Weight_le (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : CoordinateSpace n) (s : ℝ), ‖u‖ ≤ 1 / 4 → |s| ≤ 1 →
      ∀ ζ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ i (h1Weight u s) ζ‖ ≤ M * (1 + ‖ζ‖ ^ 2) ^ (-1 / 4 - (i : ℝ) / 2) := by
  let P : Type := {p : CoordinateSpace n × ℝ // ‖p.1‖ ≤ 1 / 4 ∧ |p.2| ≤ 1}
  obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_mul_bracket_bound (S := P)
    (g₁ := fun p y ↦ phi1 n (p.1.1, friedrichsRatio p.1.1 p.1.2 y))
    (g₂ := fun p y ↦ ratioDeriv1 p.1.1 p.1.2 y) (m₁ := 0) (m₂ := -1 / 4)
    (fun p ↦ (contDiffOn_phi1 n).comp_contDiff
      (contDiff_const.prodMk (contDiff_friedrichsRatio p.1.1 p.1.2))
      fun y ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos p.1.1 p.1.2 y)⟩)
    (fun p ↦ contDiff_ratioDeriv1 p.1.1 p.1.2)
    (fun k ↦ by
      obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_comp_friedrichsRatio_le (contDiffOn_phi1 n) k
      exact ⟨M, hM0, fun p ζ ↦ by convert hM p.1.1 p.1.2 p.2.1 p.2.2 ζ using 3; ring⟩)
    (fun k ↦ by
      obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_friedrichsRatio_deriv_s_le (n := n) k
      exact ⟨M, hM0, fun p ζ ↦ hM p.1.1 p.1.2 p.2.1 p.2.2 ζ⟩)
    i
  exact ⟨M, hM0, fun u s hu hs ζ ↦ by
    change ‖iteratedFDeriv ℝ i (fun y ↦ phi1 n (u, friedrichsRatio u s y) *
      ratioDeriv1 u s y) ζ‖ ≤ _
    convert hM ⟨(u, s), hu, hs⟩ ζ using 3; ring⟩

private theorem exists_iteratedFDeriv_h2Weight_le (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : CoordinateSpace n) (s : ℝ), ‖u‖ ≤ 1 / 4 → |s| ≤ 1 →
      ∀ ζ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ i (h2Weight u s) ζ‖ ≤ M * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 - (i : ℝ) / 2) := by
  let P : Type := {p : CoordinateSpace n × ℝ // ‖p.1‖ ≤ 1 / 4 ∧ |p.2| ≤ 1}
  have hD1_bd (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : P) (ζ : CoordinateSpace n),
      ‖iteratedFDeriv ℝ k (ratioDeriv1 p.1.1 p.1.2) ζ‖ ≤
        M * (1 + ‖ζ‖ ^ 2) ^ (-1 / 4 - (k : ℝ) / 2) := by
    obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_friedrichsRatio_deriv_s_le (n := n) k
    exact ⟨M, hM0, fun p ζ ↦ hM p.1.1 p.1.2 p.2.1 p.2.2 ζ⟩
  have hD2_bd (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : P) (ζ : CoordinateSpace n),
      ‖iteratedFDeriv ℝ k (ratioDeriv2 p.1.1) ζ‖ ≤ M * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 - (k : ℝ) / 2) := by
    obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_friedrichsRatio_deriv2_s_le (n := n) k
    exact ⟨M, hM0, fun p ζ ↦ hM p.1.1 p.2.1 ζ⟩
  have hD1sq (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : P) (ζ : CoordinateSpace n),
      ‖iteratedFDeriv ℝ k (fun y ↦ ratioDeriv1 p.1.1 p.1.2 y * ratioDeriv1 p.1.1 p.1.2 y) ζ‖ ≤
        M * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 - (k : ℝ) / 2) := by
    obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_mul_bracket_bound (S := P)
      (g₁ := fun p y ↦ ratioDeriv1 p.1.1 p.1.2 y) (g₂ := fun p y ↦ ratioDeriv1 p.1.1 p.1.2 y)
      (m₁ := -1 / 4) (m₂ := -1 / 4)
      (fun p ↦ contDiff_ratioDeriv1 p.1.1 p.1.2) (fun p ↦ contDiff_ratioDeriv1 p.1.1 p.1.2)
      hD1_bd hD1_bd k
    exact ⟨M, hM0, fun p ζ ↦ by convert hM p ζ using 3; ring⟩
  obtain ⟨Ma, hMa0, hMa⟩ := exists_iteratedFDeriv_mul_bracket_bound (S := P)
    (g₁ := fun p y ↦ phi2 n (p.1.1, friedrichsRatio p.1.1 p.1.2 y))
    (g₂ := fun p y ↦ ratioDeriv1 p.1.1 p.1.2 y * ratioDeriv1 p.1.1 p.1.2 y)
    (m₁ := 0) (m₂ := -1 / 2)
    (fun p ↦ (contDiffOn_phi2 n).comp_contDiff
      (contDiff_const.prodMk (contDiff_friedrichsRatio p.1.1 p.1.2))
      fun y ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos p.1.1 p.1.2 y)⟩)
    (fun p ↦ (contDiff_ratioDeriv1 p.1.1 p.1.2).mul (contDiff_ratioDeriv1 p.1.1 p.1.2))
    (fun k ↦ by
      obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_comp_friedrichsRatio_le (contDiffOn_phi2 n) k
      exact ⟨M, hM0, fun p ζ ↦ by convert hM p.1.1 p.1.2 p.2.1 p.2.2 ζ using 3; ring⟩)
    hD1sq i
  obtain ⟨Mb, hMb0, hMb⟩ := exists_iteratedFDeriv_mul_bracket_bound (S := P)
    (g₁ := fun p y ↦ phi1 n (p.1.1, friedrichsRatio p.1.1 p.1.2 y))
    (g₂ := fun p y ↦ ratioDeriv2 p.1.1 y) (m₁ := 0) (m₂ := -1 / 2)
    (fun p ↦ (contDiffOn_phi1 n).comp_contDiff
      (contDiff_const.prodMk (contDiff_friedrichsRatio p.1.1 p.1.2))
      fun y ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos p.1.1 p.1.2 y)⟩)
    (fun p ↦ contDiff_ratioDeriv2 p.1.1)
    (fun k ↦ by
      obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_comp_friedrichsRatio_le (contDiffOn_phi1 n) k
      exact ⟨M, hM0, fun p ζ ↦ by convert hM p.1.1 p.1.2 p.2.1 p.2.2 ζ using 3; ring⟩)
    hD2_bd i
  refine ⟨Ma + Mb, add_nonneg hMa0 hMb0, fun u s hu hs ζ ↦ ?_⟩
  have hp2 : ContDiff ℝ ∞ (fun y ↦ phi2 n (u, friedrichsRatio u s y)) :=
    (contDiffOn_phi2 n).comp_contDiff (contDiff_const.prodMk (contDiff_friedrichsRatio u s))
      fun y ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos u s y)⟩
  have hp1 : ContDiff ℝ ∞ (fun y ↦ phi1 n (u, friedrichsRatio u s y)) :=
    (contDiffOn_phi1 n).comp_contDiff (contDiff_const.prodMk (contDiff_friedrichsRatio u s))
      fun y ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos u s y)⟩
  have ha_at : ContDiffAt ℝ i (fun y ↦
      phi2 n (u, friedrichsRatio u s y) * (ratioDeriv1 u s y * ratioDeriv1 u s y)) ζ :=
    ((hp2.mul ((contDiff_ratioDeriv1 u s).mul (contDiff_ratioDeriv1 u s))).of_le
      (by simp)).contDiffAt
  have hb_at : ContDiffAt ℝ i (fun y ↦ phi1 n (u, friedrichsRatio u s y) * ratioDeriv2 u y) ζ :=
    ((hp1.mul (contDiff_ratioDeriv2 u)).of_le (by simp)).contDiffAt
  change ‖iteratedFDeriv ℝ i ((fun y ↦ phi2 n (u, friedrichsRatio u s y) *
      (ratioDeriv1 u s y * ratioDeriv1 u s y)) +
    (fun y ↦ phi1 n (u, friedrichsRatio u s y) * ratioDeriv2 u y)) ζ‖ ≤ _
  rw [iteratedFDeriv_add_apply ha_at hb_at, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · convert hMa ⟨(u, s), hu, hs⟩ ζ using 3; ring
  · convert hMb ⟨(u, s), hu, hs⟩ ζ using 3; ring

private theorem deriv2_t0Path_eq {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha_sm : ContDiff ℝ ∞ a) (u : CoordinateSpace n) (s : ℝ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    deriv (deriv (fun s' : ℝ ↦ h0Weight u s' p.2 • a (p.1, friedrichsShift u s' p.2))) s =
      t0SecondDeriv a u s p := by
  rcases p with ⟨x, ζ⟩
  have hD_deriv (s' : ℝ) :
      HasDerivAt (fun t : ℝ ↦ friedrichsRatio u t ζ) (ratioDeriv1 u s' ζ) s' := by
    have heq : (fun t : ℝ ↦ friedrichsRatio u t ζ) = fun t ↦
        1 + 2 * t * (⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ)) +
          t ^ 2 * (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by
      ext t; exact friedrichsRatio_eq_expand u t ζ
    rw [heq]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t * (⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ)))
        (2 * (⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ))) s' := by
      simpa using ((hasDerivAt_id s').const_mul 2).mul_const (⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ))
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ)))
        (2 * s' * (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ))) s' := by
      simpa [pow_one] using ((hasDerivAt_pow 2 s')).mul_const
        (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ))
    simpa [ratioDeriv1] using ((hasDerivAt_const s' (1 : ℝ)).fun_add hd1).fun_add hd2
  have hD1_deriv (s' : ℝ) :
      HasDerivAt (fun t : ℝ ↦ ratioDeriv1 u t ζ) (ratioDeriv2 u ζ) s' := by
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * t * (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ)))
        (2 * (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ))) s' := by
      simpa using ((hasDerivAt_id s').const_mul 2).mul_const
        (‖u‖ ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (-1 / 2 : ℝ))
    simpa [ratioDeriv1, ratioDeriv2] using
      (hasDerivAt_const s' (2 * (⟪ζ, u⟫ * (1 + ‖ζ‖ ^ 2) ^ (-3 / 4 : ℝ)))).fun_add hd
  have hh0_deriv (s' : ℝ) :
      HasDerivAt (fun t : ℝ ↦ h0Weight u t ζ) (h1Weight u s' ζ) s' := by
    change HasDerivAt ((fun d ↦ phi0 n (u, d)) ∘ fun t ↦ friedrichsRatio u t ζ) _ s'
    exact (hasDerivAt_phi0 n u (friedrichsRatio_pos u s' ζ)).comp s' (hD_deriv s')
  have hh1_deriv (s' : ℝ) :
      HasDerivAt (fun t : ℝ ↦ h1Weight u t ζ) (h2Weight u s' ζ) s' := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ phi1 n (u, friedrichsRatio u t ζ))
        (phi2 n (u, friedrichsRatio u s' ζ) * ratioDeriv1 u s' ζ) s' := by
      change HasDerivAt ((fun d ↦ phi1 n (u, d)) ∘ fun t ↦ friedrichsRatio u t ζ) _ s'
      exact (hasDerivAt_phi1 n u (friedrichsRatio_pos u s' ζ)).comp s' (hD_deriv s')
    have hmul := hd1.fun_mul (hD1_deriv s')
    change HasDerivAt (fun t ↦ phi1 n (u, friedrichsRatio u t ζ) * ratioDeriv1 u t ζ) _ s'
    convert hmul using 1
    simp only [h2Weight]; ring
  set v : CoordinateSpace n := (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) • u
  have hv_basis : v = ∑ j : Fin n, ((1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) * u j) •
      EuclideanSpace.single j (1 : ℝ) := by
    have hrep : u = ∑ j : Fin n, u j • EuclideanSpace.single j (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u).symm
    conv_lhs => rw [show v = (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) • u from rfl, hrep]
    simp [Finset.smul_sum, smul_smul]
  have hsh_deriv (s' : ℝ) : HasDerivAt (fun t : ℝ ↦ friedrichsShift u t ζ) v s' := by
    have heq : (fun t : ℝ ↦ friedrichsShift u t ζ) = fun t ↦ ζ + t • v := by
      ext t; rw [friedrichsShift_def, smul_smul]
    rw [heq]
    simpa using (hasDerivAt_const s' ζ).fun_add ((hasDerivAt_id s').smul_const v)
  have ha_ξ : ContDiff ℝ ∞ (fun ξ : CoordinateSpace n ↦ a (x, ξ)) :=
    ha_sm.comp (contDiff_const.prodMk contDiff_id)
  let A0 : ℝ → V →L[ℂ] W := fun t ↦ a (x, friedrichsShift u t ζ)
  let A1 : ℝ → V →L[ℂ] W := fun t ↦
    ∑ j : Fin n, ((1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) * u j) •
      coordinateDeriv [j] (fun ξ ↦ a (x, ξ)) (friedrichsShift u t ζ)
  let A2 : ℝ → V →L[ℂ] W := fun t ↦
    ∑ j : Fin n, ∑ k : Fin n, ((1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k)) •
      coordinateDeriv [k, j] (fun ξ ↦ a (x, ξ)) (friedrichsShift u t ζ)
  have hA0_deriv (s' : ℝ) : HasDerivAt A0 (A1 s') s' := by
    have hd : HasDerivAt ((fun ξ ↦ a (x, ξ)) ∘ fun t ↦ friedrichsShift u t ζ)
        (fderiv ℝ (fun ξ ↦ a (x, ξ)) (friedrichsShift u s' ζ) v) s' :=
      (ha_ξ.differentiable (by simp) (friedrichsShift u s' ζ)).hasFDerivAt.comp_hasDerivAt
        s' (hsh_deriv s')
    have hval : fderiv ℝ (fun ξ ↦ a (x, ξ)) (friedrichsShift u s' ζ) v = A1 s' := by
      rw [hv_basis, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, coordinateDeriv_cons, coordinateDeriv_nil]
    rw [← hval]
    exact hd
  have hA1_deriv (s' : ℝ) : HasDerivAt A1 (A2 s') s' := by
    have hbr_sq : (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) =
        (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (one_add_norm_sq_pos'' ζ)]; norm_num
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t ↦ ((1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) * u j) •
            coordinateDeriv [j] (fun ξ ↦ a (x, ξ)) (friedrichsShift u t ζ))
          (∑ k : Fin n, ((1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k)) •
            coordinateDeriv [k, j] (fun ξ ↦ a (x, ξ)) (friedrichsShift u s' ζ)) s' := by
      intro j _
      have hdj_sm : ContDiff ℝ ∞ (coordinateDeriv [j] (fun ξ ↦ a (x, ξ))) :=
        ha_ξ.coordinateDeriv [j]
      have hd : HasDerivAt (fun t ↦ coordinateDeriv [j] (fun ξ ↦ a (x, ξ)) (friedrichsShift u t ζ))
          (fderiv ℝ (coordinateDeriv [j] (fun ξ ↦ a (x, ξ))) (friedrichsShift u s' ζ) v) s' :=
        (hdj_sm.differentiable (by simp)
          (friedrichsShift u s' ζ)).hasFDerivAt.comp_hasDerivAt s' (hsh_deriv s')
      have hds := hd.const_smul ((1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) * u j)
      have hval : ((1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) * u j) •
            fderiv ℝ (coordinateDeriv [j] (fun ξ ↦ a (x, ξ))) (friedrichsShift u s' ζ) v =
          ∑ k : Fin n, ((1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k)) •
            coordinateDeriv [k, j] (fun ξ ↦ a (x, ξ)) (friedrichsShift u s' ζ) := by
        rw [hv_basis, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_smul, coordinateDeriv_cons]
        congr 1
        calc (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) * u j * ((1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) * u k)
            = ((1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ)) * (u j * u k) := by ring
          _ = (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k) := by rw [hbr_sq]
      rw [← hval]
      exact hds
    exact HasDerivAt.fun_sum hterm
  have h1 : deriv (fun s' : ℝ ↦ h0Weight u s' ζ • a (x, friedrichsShift u s' ζ)) =
      fun s' ↦ h1Weight u s' ζ • A0 s' + h0Weight u s' ζ • A1 s' := by
    ext1 s'
    have hd := (hh0_deriv s').fun_smul (hA0_deriv s')
    rw [add_comm] at hd
    exact hd.deriv
  rw [h1]
  have hd2 := ((hh1_deriv s).fun_smul (hA0_deriv s)).fun_add ((hh0_deriv s).fun_smul (hA1_deriv s))
  rw [hd2.deriv]
  simp only [t0SecondDeriv, A0, A1, A2]
  have hmid : h1Weight u s ζ •
        (∑ j : Fin n, ((1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) * u j) •
          coordinateDeriv [j] (fun ξ ↦ a (x, ξ)) (friedrichsShift u s ζ)) +
      h1Weight u s ζ •
        (∑ j : Fin n, ((1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) * u j) •
          coordinateDeriv [j] (fun ξ ↦ a (x, ξ)) (friedrichsShift u s ζ)) =
      ∑ j : Fin n, (2 * h1Weight u s ζ * ((1 + ‖ζ‖ ^ 2) ^ (1 / 4 : ℝ) * u j)) •
        coordinateDeriv [j] (fun ξ ↦ a (x, ξ)) (friedrichsShift u s ζ) := by
    rw [← add_smul, ← two_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
  have hlast : h0Weight u s ζ •
        (∑ j : Fin n, ∑ k : Fin n, ((1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k)) •
          coordinateDeriv [k, j] (fun ξ ↦ a (x, ξ)) (friedrichsShift u s ζ)) =
      ∑ j : Fin n, ∑ k : Fin n,
        (h0Weight u s ζ * ((1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k))) •
          coordinateDeriv [k, j] (fun ξ ↦ a (x, ξ)) (friedrichsShift u s ζ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  rw [← hmid, ← hlast]
  abel

private theorem exists_mixedDeriv_t0Term1_bound
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (j : Fin n) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : CoordinateSpace n) (s : ℝ), ‖u‖ ≤ 1 / 4 → |s| ≤ 1 →
      ∀ x ζ : CoordinateSpace n,
        ‖mixedDeriv α β (fun q ↦ (2 * h1Weight u s q.2 * ((1 + ‖q.2‖ ^ 2) ^ (1 / 4 : ℝ) * u j)) •
          coordinateDeriv [j] (fun ξ ↦ a (q.1, ξ)) (friedrichsShift u s q.2)) x ζ‖ ≤ C := by
  let P : Type := {p : CoordinateSpace n × ℝ // ‖p.1‖ ≤ 1 / 4 ∧ |p.2| ≤ 1}
  have hbr_sm : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
      fun y ↦ (one_add_norm_sq_pos'' y).ne'
  refine exists_mixedDeriv_smul_comp_friedrichsShift_bound
    (g := fun u s y ↦ 2 * h1Weight u s y * ((1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ) * u j))
    (b := fun q ↦ coordinateDeriv [j] (fun ξ ↦ a (q.1, ξ)) q.2)
    (m_g := 0) (m_b := 0) (by norm_num)
    (fun u s ↦ (contDiff_const.mul (contDiff_h1Weight u s)).mul (hbr_sm.mul contDiff_const))
    (fun i ↦ by
      obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_mul_bracket_bound (S := P)
        (g₁ := fun p y ↦ 2 * h1Weight p.1.1 p.1.2 y)
        (g₂ := fun p y ↦ (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ) * p.1.1 j) (m₁ := -1 / 4) (m₂ := 1 / 4)
        (fun p ↦ contDiff_const.mul (contDiff_h1Weight p.1.1 p.1.2))
        (fun _ ↦ hbr_sm.mul contDiff_const)
        (fun k ↦ by
          obtain ⟨M1, hM10, hM1⟩ := exists_iteratedFDeriv_h1Weight_le (n := n) k
          refine ⟨2 * M1, by positivity, fun p ζ ↦ ?_⟩
          change ‖iteratedFDeriv ℝ k ((2 : ℝ) • h1Weight p.1.1 p.1.2) ζ‖ ≤ _
          rw [iteratedFDeriv_const_smul_apply
              ((contDiff_h1Weight p.1.1 p.1.2).contDiffAt.of_le (by simp)),
            norm_smul, Real.norm_of_nonneg zero_le_two, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hM1 p.1.1 p.1.2 p.2.1 p.2.2 ζ) zero_le_two)
        (fun k ↦ by
          obtain ⟨C, hC⟩ :=
            TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := CoordinateSpace n)
              (1 / 4 : ℝ) k
          refine ⟨max C 0, le_max_right _ _, fun p ζ ↦ ?_⟩
          have hfun : (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ) * p.1.1 j) =
              (p.1.1 j) • fun y ↦ (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ) := by
            ext y; simp [mul_comm]
          rw [hfun, iteratedFDeriv_const_smul_apply (hbr_sm.contDiffAt.of_le (by simp)),
            norm_smul, Real.norm_eq_abs]
          have huj : |p.1.1 j| ≤ 1 := ((PiLp.norm_apply_le p.1.1 j).trans p.2.1).trans (by norm_num)
          have hC' : ‖iteratedFDeriv ℝ k (fun y : CoordinateSpace n ↦
              (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ)) ζ‖ ≤ max C 0 * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 - (k : ℝ) / 2) :=
            (hC ζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          calc |p.1.1 j| * ‖iteratedFDeriv ℝ k (fun y : CoordinateSpace n ↦
                  (1 + ‖y‖ ^ 2) ^ (1 / 4 : ℝ)) ζ‖
              ≤ 1 * (max C 0 * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 - (k : ℝ) / 2)) := by gcongr
            _ = max C 0 * (1 + ‖ζ‖ ^ 2) ^ (1 / 4 - (k : ℝ) / 2) := one_mul _)
        i
      exact ⟨M, hM0, fun u s hu hs ζ ↦ by convert hM ⟨(u, s), hu, hs⟩ ζ using 3; ring⟩)
    (by simpa using isUniformSymbol_coord_deriv_snd ha [j]) α β

private theorem exists_mixedDeriv_t0Term2_bound
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (j k : Fin n) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : CoordinateSpace n) (s : ℝ), ‖u‖ ≤ 1 / 4 → |s| ≤ 1 →
      ∀ x ζ : CoordinateSpace n,
        ‖mixedDeriv α β (fun q ↦ (h0Weight u s q.2 * ((1 + ‖q.2‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k)))
          • coordinateDeriv [k, j] (fun ξ ↦ a (q.1, ξ)) (friedrichsShift u s q.2)) x ζ‖ ≤ C := by
  let P : Type := {p : CoordinateSpace n × ℝ // ‖p.1‖ ≤ 1 / 4 ∧ |p.2| ≤ 1}
  have hbr_sm : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
      fun y ↦ (one_add_norm_sq_pos'' y).ne'
  refine exists_mixedDeriv_smul_comp_friedrichsShift_bound
    (g := fun u s y ↦ h0Weight u s y * ((1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k)))
    (b := fun q ↦ coordinateDeriv [k, j] (fun ξ ↦ a (q.1, ξ)) q.2)
    (m_g := 1 / 2) (m_b := -1) (by norm_num)
    (fun u s ↦ (contDiff_h0Weight u s).mul (hbr_sm.mul contDiff_const))
    (fun i ↦ by
      obtain ⟨M, hM0, hM⟩ := exists_iteratedFDeriv_mul_bracket_bound (S := P)
        (g₁ := fun p y ↦ h0Weight p.1.1 p.1.2 y)
        (g₂ := fun p y ↦ (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) * (p.1.1 j * p.1.1 k)) (m₁ := 0) (m₂ := 1 / 2)
        (fun p ↦ contDiff_h0Weight p.1.1 p.1.2)
        (fun _ ↦ hbr_sm.mul contDiff_const)
        (fun l ↦ by
          obtain ⟨M0, hM00, hM0⟩ := exists_iteratedFDeriv_h0Weight_le (n := n) l
          exact ⟨M0, hM00, fun p ζ ↦ hM0 p.1.1 p.1.2 p.2.1 p.2.2 ζ⟩)
        (fun l ↦ by
          obtain ⟨C, hC⟩ :=
            TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := CoordinateSpace n)
              (1 / 2 : ℝ) l
          refine ⟨max C 0, le_max_right _ _, fun p ζ ↦ ?_⟩
          have hfun : (fun y : CoordinateSpace n ↦
              (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) * (p.1.1 j * p.1.1 k)) =
              (p.1.1 j * p.1.1 k) • fun y ↦ (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by
            ext y; simp [mul_comm]
          rw [hfun, iteratedFDeriv_const_smul_apply (hbr_sm.contDiffAt.of_le (by simp)),
            norm_smul, Real.norm_eq_abs, abs_mul]
          have huj : |p.1.1 j| ≤ 1 := ((PiLp.norm_apply_le p.1.1 j).trans p.2.1).trans (by norm_num)
          have huk : |p.1.1 k| ≤ 1 := ((PiLp.norm_apply_le p.1.1 k).trans p.2.1).trans (by norm_num)
          have hprod : |p.1.1 j| * |p.1.1 k| ≤ 1 := by nlinarith [abs_nonneg (p.1.1 j)]
          have hC' : ‖iteratedFDeriv ℝ l (fun y : CoordinateSpace n ↦
              (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ζ‖ ≤ max C 0 * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 - (l : ℝ) / 2) :=
            (hC ζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          calc |p.1.1 j| * |p.1.1 k| * ‖iteratedFDeriv ℝ l (fun y : CoordinateSpace n ↦
                  (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) ζ‖
              ≤ 1 * (max C 0 * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 - (l : ℝ) / 2)) := by gcongr
            _ = max C 0 * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 - (l : ℝ) / 2) := one_mul _)
        i
      exact ⟨M, hM0, fun u s hu hs ζ ↦ by convert hM ⟨(u, s), hu, hs⟩ ζ using 3; ring⟩)
    (by convert isUniformSymbol_coord_deriv_snd ha [k, j] using 1; norm_num) α β

private theorem exists_mixedDeriv_t0SecondDeriv_bound
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : CoordinateSpace n) (s : ℝ), ‖u‖ ≤ 1 / 4 → |s| ≤ 1 →
      ∀ x ζ : CoordinateSpace n, ‖mixedDeriv α β (t0SecondDeriv a u s) x ζ‖ ≤ C := by
  obtain ⟨C0, hC00, hC0⟩ := exists_mixedDeriv_smul_comp_friedrichsShift_bound (m_g := -1 / 2)
    (m_b := 1) (by norm_num) contDiff_h2Weight exists_iteratedFDeriv_h2Weight_le ha α β
  choose C1 hC10 hC1 using fun j ↦ exists_mixedDeriv_t0Term1_bound ha j α β
  choose C2 hC20 hC2 using fun j k ↦ exists_mixedDeriv_t0Term2_bound ha j k α β
  refine ⟨C0 + (∑ j : Fin n, C1 j) + ∑ j : Fin n, ∑ k : Fin n, C2 j k,
    add_nonneg (add_nonneg hC00 (Finset.sum_nonneg fun j _ ↦ hC10 j))
      (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hC20 j k),
    fun u s hu hs x ζ ↦ ?_⟩
  obtain ⟨ha_sm, _⟩ := isUniformSymbol_iff.1 ha
  have hbr_sm (r : ℝ) : ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦ (1 + ‖y‖ ^ 2) ^ r) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
      fun y ↦ (one_add_norm_sq_pos'' y).ne'
  have hsh_p : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (q.1, friedrichsShift u s q.2)) :=
    contDiff_fst.prodMk ((contDiff_friedrichsShift u s).comp contDiff_snd)
  have hf0 : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      h2Weight u s q.2 • a (q.1, friedrichsShift u s q.2)) :=
    ((contDiff_h2Weight u s).comp contDiff_snd).smul (ha_sm.comp hsh_p)
  have hf1_j (j : Fin n) : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (2 * h1Weight u s q.2 * ((1 + ‖q.2‖ ^ 2) ^ (1 / 4 : ℝ) * u j)) •
        coordinateDeriv [j] (fun ξ ↦ a (q.1, ξ)) (friedrichsShift u s q.2)) :=
    (((contDiff_const.mul (contDiff_h1Weight u s)).mul
      ((hbr_sm (1 / 4)).mul contDiff_const)).comp contDiff_snd).smul
      ((ha_sm.coordinateDeriv_snd [j]).comp hsh_p)
  have hf2_jk (j k : Fin n) : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (h0Weight u s q.2 * ((1 + ‖q.2‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k))) •
        coordinateDeriv [k, j] (fun ξ ↦ a (q.1, ξ)) (friedrichsShift u s q.2)) :=
    (((contDiff_h0Weight u s).mul ((hbr_sm (1 / 2)).mul contDiff_const)).comp contDiff_snd).smul
      ((ha_sm.coordinateDeriv_snd [k, j]).comp hsh_p)
  have hsum1 : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      ∑ j : Fin n, (2 * h1Weight u s q.2 * ((1 + ‖q.2‖ ^ 2) ^ (1 / 4 : ℝ) * u j)) •
        coordinateDeriv [j] (fun ξ ↦ a (q.1, ξ)) (friedrichsShift u s q.2)) :=
    ContDiff.sum fun j _ ↦ hf1_j j
  have hsum2 : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      ∑ j : Fin n, ∑ k : Fin n,
        (h0Weight u s q.2 * ((1 + ‖q.2‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k))) •
          coordinateDeriv [k, j] (fun ξ ↦ a (q.1, ξ)) (friedrichsShift u s q.2)) :=
    ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦ hf2_jk j k
  have hsplit : t0SecondDeriv a u s =
      (fun q ↦ h2Weight u s q.2 • a (q.1, friedrichsShift u s q.2) +
        ∑ j : Fin n, (2 * h1Weight u s q.2 * ((1 + ‖q.2‖ ^ 2) ^ (1 / 4 : ℝ) * u j)) •
          coordinateDeriv [j] (fun ξ ↦ a (q.1, ξ)) (friedrichsShift u s q.2)) +
      (fun q ↦ ∑ j : Fin n, ∑ k : Fin n,
        (h0Weight u s q.2 * ((1 + ‖q.2‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k))) •
          coordinateDeriv [k, j] (fun ξ ↦ a (q.1, ξ)) (friedrichsShift u s q.2)) := rfl
  have hadd01 : mixedDeriv α β
      (fun q ↦ h2Weight u s q.2 • a (q.1, friedrichsShift u s q.2) +
        ∑ j : Fin n, (2 * h1Weight u s q.2 * ((1 + ‖q.2‖ ^ 2) ^ (1 / 4 : ℝ) * u j)) •
          coordinateDeriv [j] (fun ξ ↦ a (q.1, ξ)) (friedrichsShift u s q.2)) x ζ =
      mixedDeriv α β (fun q ↦ h2Weight u s q.2 • a (q.1, friedrichsShift u s q.2)) x ζ +
      mixedDeriv α β (fun q ↦ ∑ j : Fin n,
        (2 * h1Weight u s q.2 * ((1 + ‖q.2‖ ^ 2) ^ (1 / 4 : ℝ) * u j)) •
          coordinateDeriv [j] (fun ξ ↦ a (q.1, ξ)) (friedrichsShift u s q.2)) x ζ :=
    mixedDeriv_add hf0 hsum1 α β x ζ
  rw [hsplit, mixedDeriv_add (hf0.add hsum1) hsum2, hadd01,
    mixedDeriv_finset_sum Finset.univ _ (fun j _ ↦ hf1_j j),
    mixedDeriv_finset_sum Finset.univ _ (fun j _ ↦ ContDiff.sum fun k _ ↦ hf2_jk j k)]
  have hm2 : ∀ j : Fin n,
      mixedDeriv α β (fun q ↦ ∑ k : Fin n,
        (h0Weight u s q.2 * ((1 + ‖q.2‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k))) •
          coordinateDeriv [k, j] (fun ξ ↦ a (q.1, ξ)) (friedrichsShift u s q.2)) x ζ =
      ∑ k : Fin n, mixedDeriv α β (fun q ↦
        (h0Weight u s q.2 * ((1 + ‖q.2‖ ^ 2) ^ (1 / 2 : ℝ) * (u j * u k))) •
          coordinateDeriv [k, j] (fun ξ ↦ a (q.1, ξ)) (friedrichsShift u s q.2)) x ζ := fun j ↦
    mixedDeriv_finset_sum Finset.univ _ (fun k _ ↦ hf2_jk j k) α β x ζ
  simp_rw [hm2]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (hC0 u s hu hs x ζ) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hC1 j u s hu hs x ζ))))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hC2 j k u s hu hs x ζ))))

private theorem contDiff_t0SecondDeriv_joint
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha_sm : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun q : (CoordinateSpace n × ℝ) × (CoordinateSpace n × CoordinateSpace n) ↦
      t0SecondDeriv a q.1.1 q.1.2 q.2) := by
  let Q := (CoordinateSpace n × ℝ) × (CoordinateSpace n × CoordinateSpace n)
  let proj : Q → (CoordinateSpace n × ℝ) × CoordinateSpace n := fun q ↦ (q.1, q.2.2)
  have hproj : ContDiff ℝ ∞ proj := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hsh : ContDiff ℝ ∞ (fun q : Q ↦ friedrichsShift q.1.1 q.1.2 q.2.2) :=
    contDiff_friedrichsShift_joint.comp hproj
  have hD : ContDiff ℝ ∞ (fun q : Q ↦ friedrichsRatio q.1.1 q.1.2 q.2.2) :=
    contDiff_friedrichsRatio_joint.comp hproj
  have hbr (r : ℝ) : ContDiff ℝ ∞ (fun q : Q ↦ (1 + ‖q.2.2‖ ^ 2) ^ r) :=
    (contDiff_const.add
      ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd))).rpow_const_of_ne
      fun q ↦ (one_add_norm_sq_pos'' q.2.2).ne'
  have hphi (Φ : CoordinateSpace n × ℝ → ℝ)
      (hΦ : ContDiffOn ℝ ∞ Φ (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :
      ContDiff ℝ ∞ (fun q : Q ↦ Φ (q.1.1, friedrichsRatio q.1.1 q.1.2 q.2.2)) :=
    hΦ.comp_contDiff ((contDiff_fst.comp contDiff_fst).prodMk hD)
      fun q ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos q.1.1 q.1.2 q.2.2)⟩
  have hD1 : ContDiff ℝ ∞ (fun q : Q ↦ ratioDeriv1 q.1.1 q.1.2 q.2.2) :=
    (contDiff_const.mul
      (((contDiff_snd.comp contDiff_snd).inner ℝ (contDiff_fst.comp contDiff_fst)).mul
        (hbr (-3 / 4)))).add
      ((contDiff_const.mul (contDiff_snd.comp contDiff_fst)).mul
        (((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_fst)).mul (hbr (-1 / 2))))
  have hD2 : ContDiff ℝ ∞ (fun q : Q ↦ ratioDeriv2 q.1.1 q.2.2) :=
    contDiff_const.mul
      (((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_fst)).mul (hbr (-1 / 2)))
  have hh0 := hphi (phi0 n) (contDiffOn_phi0 n)
  have hh1 := (hphi (phi1 n) (contDiffOn_phi1 n)).mul hD1
  have hh2 := ((hphi (phi2 n) (contDiffOn_phi2 n)).mul (hD1.mul hD1)).add
    ((hphi (phi1 n) (contDiffOn_phi1 n)).mul hD2)
  have harg : ContDiff ℝ ∞ (fun q : Q ↦ (q.2.1, friedrichsShift q.1.1 q.1.2 q.2.2)) :=
    (contDiff_fst.comp contDiff_snd).prodMk hsh
  have hcoord (j : Fin n) : ContDiff ℝ ∞ (fun q : Q ↦ q.1.1 j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_fst.comp contDiff_fst)
  exact ((hh2.smul (ha_sm.comp harg)).add
    (ContDiff.sum fun j _ ↦
      ((contDiff_const.mul hh1).mul ((hbr (1 / 4)).mul (hcoord j))).smul
        ((ha_sm.coordinateDeriv_snd [j]).comp harg))).add
    (ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦
      (hh0.mul ((hbr (1 / 2)).mul ((hcoord j).mul (hcoord k)))).smul
        ((ha_sm.coordinateDeriv_snd [k, j]).comp harg))

private def t0Kernel (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (q : CoordinateSpace n × ℝ) (p : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  ((1 / 2 : ℝ) * (1 - q.2)) • (t0SecondDeriv a q.1 q.2 p + t0SecondDeriv a q.1 (-q.2) p)

private theorem contDiff_t0Kernel_joint
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha_sm : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun q : (CoordinateSpace n × ℝ) × (CoordinateSpace n × CoordinateSpace n) ↦
      t0Kernel a q.1 q.2) := by
  let Q := (CoordinateSpace n × ℝ) × (CoordinateSpace n × CoordinateSpace n)
  have hpos := contDiff_t0SecondDeriv_joint ha_sm
  have hmap : ContDiff ℝ ∞ (fun q : Q ↦ ((q.1.1, -q.1.2), q.2)) :=
    ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_fst).neg).prodMk
      contDiff_snd
  have hneg : ContDiff ℝ ∞ (fun q : Q ↦ t0SecondDeriv a q.1.1 (-q.1.2) q.2) := by
    change ContDiff ℝ ∞ ((fun q : Q ↦ t0SecondDeriv a q.1.1 q.1.2 q.2) ∘
      fun q : Q ↦ ((q.1.1, -q.1.2), q.2))
    exact hpos.comp hmap
  exact (contDiff_const.mul (contDiff_const.sub (contDiff_snd.comp contDiff_fst))).smul
    (hpos.add hneg)

private theorem contDiff_t0SecondDeriv_slice
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha_sm : ContDiff ℝ ∞ a) (u : CoordinateSpace n) (s : ℝ) :
    ContDiff ℝ ∞ (t0SecondDeriv a u s) := by
  let Q := (CoordinateSpace n × ℝ) × (CoordinateSpace n × CoordinateSpace n)
  change ContDiff ℝ ∞ ((fun q : Q ↦ t0SecondDeriv a q.1.1 q.1.2 q.2) ∘
    fun p : CoordinateSpace n × CoordinateSpace n ↦ ((u, s), p))
  exact (contDiff_t0SecondDeriv_joint ha_sm).comp (contDiff_const.prodMk contDiff_id)

private theorem t0_sub_eq_integral_t0Kernel [CompleteSpace W]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha_sm : ContDiff ℝ ∞ a) (p : CoordinateSpace n × CoordinateSpace n) :
    (∫ η : CoordinateSpace n, t0Slice a η p) - a p =
      ∫ q, t0Kernel a q p ∂((volume.restrict
        (Metric.closedBall (0 : CoordinateSpace n) (1 / 4))).prod
        (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  rcases p with ⟨x, ζ⟩
  let B : Set (CoordinateSpace n) := Metric.closedBall (0 : CoordinateSpace n) (1 / 4)
  let I : Set ℝ := Set.Ioc (0 : ℝ) 1
  let μ₀ : Measure (CoordinateSpace n × ℝ) := (volume.restrict B).prod (volume.restrict I)
  have hcov : ∫ η : CoordinateSpace n, t0Slice a η (x, ζ) =
      ∫ u in B, h0Weight u 1 ζ • a (x, friedrichsShift u 1 ζ) := by
    have h := integral_friedrichsCov (χ := fun θ ↦ (friedrichsMollifier n θ) ^ 2)
      (fun θ hθ ↦ by simp [friedrichsMollifier_eq_zero_of_le_norm n hθ]) (fun η ↦ a (x, η)) ζ
    simpa only [t0Slice_def, h0Weight, phi0] using h
  have hsym : ∫ u in B, h0Weight u 1 ζ • a (x, friedrichsShift u 1 ζ) =
      ∫ u in B, h0Weight u (-1) ζ • a (x, friedrichsShift u (-1) ζ) := by
    have hpt : ∀ u : CoordinateSpace n,
        h0Weight (-u) 1 ζ • a (x, friedrichsShift (-u) 1 ζ) =
          h0Weight u (-1) ζ • a (x, friedrichsShift u (-1) ζ) := by
      intro u
      have hsh : friedrichsShift (-u) 1 ζ = friedrichsShift u (-1) ζ := by
        simp [friedrichsShift_def, smul_neg, neg_smul]
      have hrat : friedrichsRatio (-u) 1 ζ = friedrichsRatio u (-1) ζ := by
        rw [friedrichsRatio_def, friedrichsRatio_def, hsh]
      have hph : h0Weight (-u) 1 ζ = h0Weight u (-1) ζ := by
        simp only [h0Weight, phi0, hrat, smul_neg, friedrichsMollifier_neg]
      rw [hsh, hph]
    rw [← integral_indicator measurableSet_closedBall,
      ← integral_indicator measurableSet_closedBall, ← integral_neg_coord]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    have hmem : -u ∈ B ↔ u ∈ B := by simp [B, Metric.mem_closedBall, dist_zero_right]
    by_cases hu : u ∈ B
    · rw [Set.indicator_of_mem (hmem.2 hu), Set.indicator_of_mem hu, hpt u]
    · rw [Set.indicator_of_notMem (mt hmem.1 hu), Set.indicator_of_notMem hu]
  have hzero : a (x, ζ) = ∫ u in B, h0Weight u 0 ζ • a (x, friedrichsShift u 0 ζ) := by
    have hpt : (fun u : CoordinateSpace n ↦ h0Weight u 0 ζ • a (x, friedrichsShift u 0 ζ)) =
        fun u ↦ (friedrichsMollifier n u) ^ 2 • a (x, ζ) := by
      ext1 u
      have hsh : friedrichsShift u 0 ζ = ζ := by simp [friedrichsShift_def]
      have hrat : friedrichsRatio u 0 ζ = 1 := by
        rw [friedrichsRatio_def, hsh, div_self (one_add_norm_sq_pos'' ζ).ne']
      simp only [h0Weight, phi0, hsh, hrat, Real.one_rpow, one_mul, one_smul]
    rw [hpt, integral_smul_const, setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
      simp only [B, Metric.mem_closedBall, dist_zero_right, not_le] at hu
      simp [friedrichsMollifier_eq_zero_of_le_norm n (by linarith : (1 / 8 : ℝ) ≤ ‖u‖)],
      integral_friedrichsMollifier_sq, one_smul]
  have hcont_F (s : ℝ) : Continuous fun u : CoordinateSpace n ↦
      h0Weight u s ζ • a (x, friedrichsShift u s ζ) := by
    have hsh : Continuous fun u : CoordinateSpace n ↦ friedrichsShift u s ζ := by
      simp_rw [friedrichsShift_def]; fun_prop
    have hrat : Continuous fun u : CoordinateSpace n ↦ friedrichsRatio u s ζ := by
      simp_rw [friedrichsRatio_def]
      exact (continuous_const.add (hsh.norm.pow 2)).div_const _
    have hh0 : Continuous fun u : CoordinateSpace n ↦ h0Weight u s ζ :=
      (contDiffOn_phi0 n).continuousOn.comp_continuous (continuous_id.prodMk hrat)
        fun u ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos u s ζ)⟩
    exact hh0.smul (ha_sm.continuous.comp (continuous_const.prodMk hsh))
  have hint_F (s : ℝ) : IntegrableOn (fun u : CoordinateSpace n ↦
      h0Weight u s ζ • a (x, friedrichsShift u s ζ)) B volume :=
    (hcont_F s).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hint_half : IntegrableOn (fun u : CoordinateSpace n ↦
      (1 / 2 : ℝ) • (h0Weight u 1 ζ • a (x, friedrichsShift u 1 ζ) +
        h0Weight u (-1) ζ • a (x, friedrichsShift u (-1) ζ))) B volume :=
    ((hint_F 1).add (hint_F (-1))).smul (1 / 2 : ℝ)
  have hstep1 : (∫ η : CoordinateSpace n, t0Slice a η (x, ζ)) - a (x, ζ) =
      ∫ u in B, ((1 / 2 : ℝ) • (h0Weight u 1 ζ • a (x, friedrichsShift u 1 ζ) +
          h0Weight u (-1) ζ • a (x, friedrichsShift u (-1) ζ)) -
        h0Weight u 0 ζ • a (x, friedrichsShift u 0 ζ)) := by
    have hhalf : ∫ u in B, h0Weight u 1 ζ • a (x, friedrichsShift u 1 ζ) =
        (1 / 2 : ℝ) • ((∫ u in B, h0Weight u 1 ζ • a (x, friedrichsShift u 1 ζ)) +
          (∫ u in B, h0Weight u (-1) ζ • a (x, friedrichsShift u (-1) ζ))) := by
      rw [← hsym, ← two_smul ℝ, smul_smul]; norm_num
    rw [hcov, hhalf, hzero, ← integral_add (hint_F 1) (hint_F (-1)), ← integral_smul,
      ← integral_sub hint_half (hint_F 0)]
  have hstep2 : ∀ u : CoordinateSpace n,
      (1 / 2 : ℝ) • (h0Weight u 1 ζ • a (x, friedrichsShift u 1 ζ) +
          h0Weight u (-1) ζ • a (x, friedrichsShift u (-1) ζ)) -
        h0Weight u 0 ζ • a (x, friedrichsShift u 0 ζ) =
      ∫ t in I, t0Kernel a (u, t) (x, ζ) := by
    intro u
    have hf_sm : ContDiff ℝ ∞ (fun s : ℝ ↦ h0Weight u s ζ • a (x, friedrichsShift u s ζ)) := by
      have hsh : ContDiff ℝ ∞ (fun s : ℝ ↦ friedrichsShift u s ζ) := by
        simp_rw [friedrichsShift_def]
        exact contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)
      have hrat : ContDiff ℝ ∞ (fun s : ℝ ↦ friedrichsRatio u s ζ) := by
        simp_rw [friedrichsRatio_def]
        exact (contDiff_const.add ((contDiff_norm_sq ℝ).comp hsh)).div_const _
      have hh0 : ContDiff ℝ ∞ (fun s : ℝ ↦ h0Weight u s ζ) :=
        (contDiffOn_phi0 n).comp_contDiff (contDiff_const.prodMk hrat)
          fun s ↦ ⟨trivial, Set.mem_Ioi.2 (friedrichsRatio_pos u s ζ)⟩
      exact hh0.smul (ha_sm.comp (contDiff_const.prodMk hsh))
    rw [taylor_second_order_symmetric hf_sm, ← integral_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [t0Kernel]
    rw [deriv2_t0Path_eq ha_sm u t (x, ζ), deriv2_t0Path_eq ha_sm u (-t) (x, ζ), smul_smul]
  have hK_int : Integrable (fun q : CoordinateSpace n × ℝ ↦ t0Kernel a q (x, ζ)) μ₀ := by
    have hcont_q : Continuous fun q : CoordinateSpace n × ℝ ↦ t0Kernel a q (x, ζ) :=
      (contDiff_t0Kernel_joint ha_sm).continuous.comp (continuous_id.prodMk continuous_const)
    have hK_on : IntegrableOn (fun q : CoordinateSpace n × ℝ ↦ t0Kernel a q (x, ζ))
        (B ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
      hcont_q.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)
    have hprod_eq : μ₀ = (volume.prod volume).restrict (B ×ˢ I) := Measure.prod_restrict B I
    rw [hprod_eq]
    exact hK_on.mono_set (Set.prod_mono Subset.rfl Set.Ioc_subset_Icc_self)
  rw [hstep1, integral_congr_ae (.of_forall fun u ↦ hstep2 u), ← integral_prod _ hK_int]

/-- The frequency-averaging remainder `T₀ - a` belongs to `S⁰_{0,0}`. -/
theorem isUniformSymbol_t0_sub [CompleteSpace W]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 1 1 0 a) :
    IsUniformSymbol 0 0 0 (fun p ↦ (∫ η : CoordinateSpace n, t0Slice a η p) - a p) := by
  obtain ⟨ha_sm, _⟩ := isUniformSymbol_iff.1 ha
  let B : Set (CoordinateSpace n) := Metric.closedBall (0 : CoordinateSpace n) (1 / 4)
  let I : Set ℝ := Set.Ioc (0 : ℝ) 1
  let μ₀ : Measure (CoordinateSpace n × ℝ) := (volume.restrict B).prod (volume.restrict I)
  have hK_joint := contDiff_t0Kernel_joint ha_sm
  have heq : (fun p : CoordinateSpace n × CoordinateSpace n ↦
        (∫ η : CoordinateSpace n, t0Slice a η p) - a p) =
      fun p ↦ ∫ q, t0Kernel a q p ∂μ₀ := by
    ext1 p; exact t0_sub_eq_integral_t0Kernel ha_sm p
  rw [heq]
  have hmix : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ B ×ˢ I, ∀ x ζ : CoordinateSpace n,
      ‖mixedDeriv α β (t0Kernel a q) x ζ‖ ≤ C := by
    intro α β
    obtain ⟨C, hC0, hC⟩ := exists_mixedDeriv_t0SecondDeriv_bound ha α β
    refine ⟨C, hC0, fun q hq x ζ ↦ ?_⟩
    have hu : ‖q.1‖ ≤ 1 / 4 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hq.1
    have ht1 : |q.2| ≤ 1 := abs_le.2 ⟨by linarith [hq.2.1], hq.2.2⟩
    have ht2 : |-q.2| ≤ 1 := by simpa [abs_neg] using ht1
    have hc_le : |(1 / 2 : ℝ) * (1 - q.2)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (by linarith [hq.2.2])]
      linarith [hq.2.1]
    have hsm_pos := contDiff_t0SecondDeriv_slice ha_sm q.1 q.2
    have hsm_neg := contDiff_t0SecondDeriv_slice ha_sm q.1 (-q.2)
    have hKq : t0Kernel a q = ((1 / 2 : ℝ) * (1 - q.2)) •
        (t0SecondDeriv a q.1 q.2 + t0SecondDeriv a q.1 (-q.2)) := rfl
    rw [hKq, mixedDeriv_const_smul, mixedDeriv_add hsm_pos hsm_neg, norm_smul, Real.norm_eq_abs]
    calc |(1 / 2 : ℝ) * (1 - q.2)| *
            ‖mixedDeriv α β (t0SecondDeriv a q.1 q.2) x ζ +
              mixedDeriv α β (t0SecondDeriv a q.1 (-q.2)) x ζ‖
        ≤ (1 / 2 : ℝ) * (C + C) := mul_le_mul hc_le
            ((norm_add_le _ _).trans (add_le_add (hC q.1 q.2 hu ht1 x ζ)
              (hC q.1 (-q.2) hu ht2 x ζ))) (norm_nonneg _) (by norm_num)
      _ = C := by ring
  choose Cmix hCmix0 hCmix using hmix
  have hprod_eq : μ₀ = (volume.prod volume).restrict (B ×ˢ I) := Measure.prod_restrict B I
  have hBI_meas : MeasurableSet (B ×ˢ I) := measurableSet_closedBall.prod measurableSet_Ioc
  have hBI_fin : (volume.prod volume) (B ×ˢ I) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_Ioc_lt_top
  refine isUniformSymbol_zero_zero_zero_integral_list (μ := μ₀) (u := t0Kernel a)
    (bound := fun α β _ ↦ Cmix α β)
    (.of_forall fun q ↦ by
      change ContDiff ℝ ∞ ((fun r : (CoordinateSpace n × ℝ) ×
        (CoordinateSpace n × CoordinateSpace n) ↦ t0Kernel a r.1 r.2) ∘ fun p ↦ (q, p))
      exact hK_joint.comp (contDiff_const.prodMk contDiff_id))
    (fun k p ↦ by
      have hcont := continuousOn_iteratedFDeriv_prod_right_of_isOpen isOpen_univ
        hK_joint.contDiffOn k p
      exact (continuousOn_univ.1 hcont).aestronglyMeasurable)
    (fun α β ↦ by rw [hprod_eq]; exact integrableOn_const (hs := hBI_fin.ne))
    (fun α β _ ↦ hCmix0 α β)
    (fun α β ↦ by
      rw [hprod_eq]
      exact (ae_restrict_mem hBI_meas).mono fun q hq x ζ ↦ hCmix α β q hq x ζ)

end Term0Remainder

end TauCeti.Symbol
