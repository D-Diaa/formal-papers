/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicViscosity.OneDimComparison

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# One-Dimensional Barles--Souganidis Convergence

standard Lean axioms Barles--Souganidis convergence of monotone, stable, consistent explicit
finite-difference
schemes to one-dimensional parabolic viscosity solutions on `ℝ × [0, T]`, together with the
Erratum 1 sharpness counterexample showing that singleton-family monotonicity is insufficient.

## Main declarations

* `TauCeti.PDE.fdStep1D`, `TauCeti.PDE.fdGrid1D`, `TauCeti.PDE.fdScheme1D`,
  `TauCeti.PDE.dualFD1D`: explicit 3-point finite-difference step, grid, piecewise-constant scheme,
  and dual discrete operator.
* `TauCeti.PDE.upperHalfLim1D`, `TauCeti.PDE.lowerHalfLim1D`,
  `TauCeti.PDE.upperHalfLim1D_smoothBoundedSubsol1D`,
  `TauCeti.PDE.lowerHalfLim1D_smoothBoundedSupersol1D`: Barles--Souganidis half-relaxed limits and
  their viscosity sub- and supersolution properties.
* `TauCeti.PDE.barles_souganidis_1D`, `TauCeti.PDE.barles_souganidis_1D_of_shift_equivariant`:
  repaired Barles--Souganidis convergence theorems.
* `TauCeti.PDE.exists_erratum1_singleton_monotonicity_counterexample`: Erratum 1 sharpness
  counterexample.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Metric Set Topology

section BarlesSouganidis

/-- One-step explicit finite-difference update `b - Δt · G^N(a, b, c)`. -/
def fdStep1D (dt : ℝ) (GN : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ := b - dt * GN a b c

/-- Definitional unfolding of `TauCeti.PDE.fdStep1D`. -/
theorem fdStep1D_def (dt : ℝ) (GN : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    fdStep1D dt GN a b c = b - dt * GN a b c := by rw [fdStep1D]

/-- Characterization of `TauCeti.PDE.fdStep1D`. -/
@[simp, grind =]
theorem fdStep1D_apply (dt : ℝ) (GN : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    fdStep1D dt GN a b c = b - dt * GN a b c := fdStep1D_def dt GN a b c

/-- Discrete time-stepped grid function for the explicit 3-point scheme initialized at
`v₀(⌊x / Δx⌋ · Δx)`. -/
def fdGrid1D (dt dx : ℝ) (GN : ℝ → ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => v₀ (⌊x / dx⌋ * dx)
  | k + 1, x => fdStep1D dt GN (fdGrid1D dt dx GN v₀ k (x - dx))
      (fdGrid1D dt dx GN v₀ k x) (fdGrid1D dt dx GN v₀ k (x + dx))

@[simp, grind =]
theorem fdGrid1D_zero (dt dx : ℝ) (GN : ℝ → ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ) (x : ℝ) :
    fdGrid1D dt dx GN v₀ 0 x = v₀ (⌊x / dx⌋ * dx) := by rw [fdGrid1D]

@[simp, grind =]
theorem fdGrid1D_succ (dt dx : ℝ) (GN : ℝ → ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    fdGrid1D dt dx GN v₀ (k + 1) x = fdStep1D dt GN (fdGrid1D dt dx GN v₀ k (x - dx))
      (fdGrid1D dt dx GN v₀ k x) (fdGrid1D dt dx GN v₀ k (x + dx)) := by rw [fdGrid1D]

/-- Piecewise-constant-in-time finite-difference approximation `v^N(x, t)` of `e.approxscheme`. -/
def fdScheme1D (dt dx : ℝ) (GN : ℝ → ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  fdGrid1D dt dx GN v₀ ⌊t / dt⌋₊ x

/-- Definitional unfolding of `TauCeti.PDE.fdScheme1D`. -/
theorem fdScheme1D_def (dt dx : ℝ) (GN : ℝ → ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ) (x t : ℝ) :
    fdScheme1D dt dx GN v₀ x t = fdGrid1D dt dx GN v₀ ⌊t / dt⌋₊ x := by rw [fdScheme1D]

/-- Characterization of `TauCeti.PDE.fdScheme1D`. -/
@[simp, grind =]
theorem fdScheme1D_apply (dt dx : ℝ) (GN : ℝ → ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ) (x t : ℝ) :
    fdScheme1D dt dx GN v₀ x t = fdGrid1D dt dx GN v₀ ⌊t / dt⌋₊ x := fdScheme1D_def dt dx GN v₀ x t

theorem fdScheme1D_eq_fdGrid1D_mul {dt dx : ℝ} (hdt : 0 < dt) (GN : ℝ → ℝ → ℝ → ℝ)
    (v₀ : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    fdScheme1D dt dx GN v₀ x (k * dt) = fdGrid1D dt dx GN v₀ k x := by
  simp [fdScheme1D_apply, mul_div_cancel_right₀ _ hdt.ne']

theorem fdScheme1D_step {dt dx : ℝ} (hdt : 0 < dt) (GN : ℝ → ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fdScheme1D dt dx GN v₀ x (t + dt) = fdStep1D dt GN (fdScheme1D dt dx GN v₀ (x - dx) t)
      (fdScheme1D dt dx GN v₀ x t) (fdScheme1D dt dx GN v₀ (x + dx) t) := by
  rw [fdScheme1D_apply, show (t + dt) / dt = t / dt + 1 by field_simp [hdt.ne'],
    Nat.floor_add_one (div_nonneg ht hdt.le), fdGrid1D_succ]; simp [fdScheme1D_apply]

/-- Dual discrete finite-difference operator `G^{N,*}(a, b, c) = -G^N(-a, -b, -c)`. -/
def dualFD1D (GN : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ := -GN (-a) (-b) (-c)

/-- Definitional unfolding of `TauCeti.PDE.dualFD1D`. -/
theorem dualFD1D_def (GN : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    dualFD1D GN a b c = -GN (-a) (-b) (-c) := by rw [dualFD1D]

@[simp, grind =]
theorem dualFD1D_apply (GN : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) :
    dualFD1D GN a b c = -GN (-a) (-b) (-c) := dualFD1D_def GN a b c

theorem fdGrid1D_dualFD1D (dt dx : ℝ) (GN : ℝ → ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    fdGrid1D dt dx (dualFD1D GN) (fun y ↦ -v₀ y) k x = -fdGrid1D dt dx GN v₀ k x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => simp only [fdGrid1D_succ, fdStep1D_apply, dualFD1D_apply, ih, neg_neg]; ring

theorem fdScheme1D_dualFD1D (dt dx : ℝ) (GN : ℝ → ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ) (x t : ℝ) :
    fdScheme1D dt dx (dualFD1D GN) (fun y ↦ -v₀ y) x t = -fdScheme1D dt dx GN v₀ x t := by
  simp only [fdScheme1D_apply, fdGrid1D_dualFD1D]

/-- Barles--Souganidis upper half-relaxed limit `v^*(x, t)` on `ℝ × [0, T]`. -/
def upperHalfLim1D (u : ℕ → ℝ → ℝ → ℝ) (T x t : ℝ) : ℝ :=
  sInf {L : ℝ | ∃ r > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T,
    dist (x', t') (x, t) < r → u N x' t' ≤ L}

/-- Definitional unfolding of `TauCeti.PDE.upperHalfLim1D`. -/
theorem upperHalfLim1D_def (u : ℕ → ℝ → ℝ → ℝ) (T x t : ℝ) :
    upperHalfLim1D u T x t = sInf {L : ℝ | ∃ r > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x' : ℝ,
      ∀ t' ∈ Set.Icc 0 T, dist (x', t') (x, t) < r → u N x' t' ≤ L} := by rw [upperHalfLim1D]

/-- Barles--Souganidis lower half-relaxed limit `v_*(x, t) = -(-v)^*(x, t)` on `ℝ × [0, T]`. -/
def lowerHalfLim1D (u : ℕ → ℝ → ℝ → ℝ) (T x t : ℝ) : ℝ :=
  -upperHalfLim1D (fun N x' t' ↦ -u N x' t') T x t

/-- Definitional unfolding of `TauCeti.PDE.lowerHalfLim1D`. -/
theorem lowerHalfLim1D_def (u : ℕ → ℝ → ℝ → ℝ) (T x t : ℝ) :
    lowerHalfLim1D u T x t = -upperHalfLim1D (fun N x' t' ↦ -u N x' t') T x t := by
  rw [lowerHalfLim1D]

/-- Characterization of `TauCeti.PDE.lowerHalfLim1D`. -/
@[simp, grind =]
theorem lowerHalfLim1D_apply (u : ℕ → ℝ → ℝ → ℝ) (T x t : ℝ) :
    lowerHalfLim1D u T x t = -upperHalfLim1D (fun N x' t' ↦ -u N x' t') T x t :=
  lowerHalfLim1D_def u T x t

private lemma upperHalfLim1D_bddBelow_and_nonempty {u : ℕ → ℝ → ℝ → ℝ} {T M x t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (hbd : ∀ᶠ N in atTop, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, |u N x' t'| ≤ M) :
    let B : Set ℝ := {L : ℝ | ∃ r > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T,
      dist (x', t') (x, t) < r → u N x' t' ≤ L}
    B.Nonempty ∧ BddBelow B := by
  obtain ⟨N_M, hNM⟩ := eventually_atTop.mp hbd
  refine ⟨⟨M, 1, zero_lt_one, N_M, fun N hN x' t' ht' _ ↦
    (abs_le.mp (hNM N hN x' t' ht')).2⟩, ⟨-M, fun L ⟨r, hr, N₀, hL⟩ ↦ ?_⟩⟩
  linarith [(abs_le.mp (hNM (max N₀ N_M) (le_max_right _ _) x t ht)).1,
    hL (max N₀ N_M) (le_max_left _ _) x t ht (by simpa using hr)]

theorem abs_upperHalfLim1D_le {u : ℕ → ℝ → ℝ → ℝ} {T M x t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hbd : ∀ᶠ N in atTop, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, |u N x' t'| ≤ M) :
    |upperHalfLim1D u T x t| ≤ M := by
  rw [upperHalfLim1D_def]
  obtain ⟨hne, hbb⟩ := upperHalfLim1D_bddBelow_and_nonempty (x := x) ht hbd
  obtain ⟨N_M, hNM⟩ := eventually_atTop.mp hbd
  refine abs_le.mpr ⟨le_csInf hne fun L ⟨r, hr, N₀, hL⟩ ↦ ?_,
    csInf_le hbb ⟨1, zero_lt_one, N_M, fun N hN x' t' ht' _ ↦ (abs_le.mp (hNM N hN x' t' ht')).2⟩⟩
  linarith [(abs_le.mp (hNM (max N₀ N_M) (le_max_right _ _) x t ht)).1,
    hL (max N₀ N_M) (le_max_left _ _) x t ht (by simpa using hr)]

theorem abs_lowerHalfLim1D_le {u : ℕ → ℝ → ℝ → ℝ} {T M x t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hbd : ∀ᶠ N in atTop, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, |u N x' t'| ≤ M) :
    |lowerHalfLim1D u T x t| ≤ M := by
  rw [lowerHalfLim1D_apply, abs_neg]
  exact abs_upperHalfLim1D_le ht
    (hbd.mono fun N hN x' t' ht' ↦ by simpa only [abs_neg] using hN x' t' ht')

theorem lowerHalfLim1D_le_upperHalfLim1D {u : ℕ → ℝ → ℝ → ℝ} {T M x t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hbd : ∀ᶠ N in atTop, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, |u N x' t'| ≤ M) :
    lowerHalfLim1D u T x t ≤ upperHalfLim1D u T x t := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hbd_neg : ∀ᶠ N in atTop, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, |-u N x' t'| ≤ M :=
    hbd.mono fun N hN x' t' ht' ↦ by simpa only [abs_neg] using hN x' t' ht'
  have hlt1 : upperHalfLim1D u T x t < upperHalfLim1D u T x t + ε / 2 := by linarith
  have hlt2 : upperHalfLim1D (fun N x' t' ↦ -u N x' t') T x t <
      upperHalfLim1D (fun N x' t' ↦ -u N x' t') T x t + ε / 2 := by linarith
  rw [upperHalfLim1D_def] at hlt1 hlt2
  obtain ⟨L₁, ⟨r₁, hr₁, N₁, hL₁⟩, hL₁_lt⟩ :=
    exists_lt_of_csInf_lt (upperHalfLim1D_bddBelow_and_nonempty (x := x) ht hbd).1 hlt1
  obtain ⟨L₂, ⟨r₂, hr₂, N₂, hL₂⟩, hL₂_lt⟩ :=
    exists_lt_of_csInf_lt (upperHalfLim1D_bddBelow_and_nonempty (x := x) ht hbd_neg).1 hlt2
  have hu1 := hL₁ (max N₁ N₂) (le_max_left _ _) x t ht (by simpa using hr₁)
  have hu2 := hL₂ (max N₁ N₂) (le_max_right _ _) x t ht (by simpa using hr₂)
  rw [← upperHalfLim1D_def] at hL₁_lt hL₂_lt
  rw [lowerHalfLim1D_apply]; linarith

theorem uscOn_upperHalfLim1D {u : ℕ → ℝ → ℝ → ℝ} {T M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, |u N x' t'| ≤ M) :
    UpperSemicontinuousOn (Function.uncurry (upperHalfLim1D u T)) (Set.univ ×ˢ Set.Icc 0 T) := by
  intro ⟨x₀, t₀⟩ ⟨_, ht₀⟩ c hc; rw [Function.uncurry_apply_pair, upperHalfLim1D_def] at hc
  obtain ⟨L, ⟨r, hr, N₀, hL⟩, hLc⟩ :=
    exists_lt_of_csInf_lt (upperHalfLim1D_bddBelow_and_nonempty (x := x₀) ht₀ hbd).1 hc
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨r / 2, half_pos hr, fun ⟨x, t⟩ hdist ⟨_, ht⟩ ↦ ?_⟩)
  change upperHalfLim1D u T x t < c; rw [upperHalfLim1D_def]
  exact (csInf_le (upperHalfLim1D_bddBelow_and_nonempty (x := x) ht hbd).2
    ⟨r / 2, half_pos hr, N₀, fun N hN x' t' ht' hdx ↦
      hL N hN x' t' ht' ((dist_triangle (x', t') (x, t) (x₀, t₀)).trans_lt
        (add_lt_add hdx hdist |>.trans_eq (add_halves r)))⟩).trans_lt hLc

theorem lscOn_lowerHalfLim1D {u : ℕ → ℝ → ℝ → ℝ} {T M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, |u N x' t'| ≤ M) :
    LowerSemicontinuousOn (Function.uncurry (lowerHalfLim1D u T)) (Set.univ ×ˢ Set.Icc 0 T) := by
  intro ⟨x, t⟩ ⟨_, ht⟩ c hc
  have hmem := (uscOn_upperHalfLim1D (u := fun N x' t' ↦ -u N x' t')
    (hbd.mono fun N hN x' t' ht' ↦ by simpa only [abs_neg] using hN x' t' ht'))
    (x, t) ⟨trivial, ht⟩ (-c) (by
      change upperHalfLim1D (fun N x' t' ↦ -u N x' t') T x t < -c
      rw [Function.uncurry_apply_pair, lowerHalfLim1D_apply] at hc; linarith)
  exact hmem.mono fun q hq ↦ by
    change c < lowerHalfLim1D u T q.1 q.2
    change upperHalfLim1D (fun N x' t' ↦ -u N x' t') T q.1 q.2 < -c at hq
    rw [lowerHalfLim1D_apply]; linarith

theorem exists_seq_tendsto_upperHalfLim1D {u : ℕ → ℝ → ℝ → ℝ} {T M x t : ℝ}
    (ht : t ∈ Set.Icc 0 T)
    (hbd : ∀ᶠ N in atTop, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, |u N x' t'| ≤ M) :
    ∃ (NSeq : ℕ → ℕ) (xSeq tSeq : ℕ → ℝ), StrictMono NSeq ∧ (∀ k, tSeq k ∈ Set.Icc 0 T) ∧
      Tendsto (fun k ↦ (xSeq k, tSeq k)) atTop (𝓝 (x, t)) ∧
      Tendsto (fun k ↦ u (NSeq k) (xSeq k) (tSeq k)) atTop (𝓝 (upperHalfLim1D u T x t)) := by
  obtain ⟨hne, hbb⟩ := upperHalfLim1D_bddBelow_and_nonempty (x := x) ht hbd
  have hstep (k Nmin : ℕ) : ∃ N ≥ Nmin, ∃ x' : ℝ, ∃ t' ∈ Set.Icc 0 T,
      dist (x', t') (x, t) < 1 / (k + 1 : ℝ) ∧
      |u N x' t' - upperHalfLim1D u T x t| < 1 / (k + 1 : ℝ) := by
    have hlt : upperHalfLim1D u T x t < upperHalfLim1D u T x t + 1 / (k + 1 : ℝ) := by
      linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]
    rw [upperHalfLim1D_def] at hlt
    obtain ⟨L, ⟨r, hr, N₀, hL⟩, hL_lt⟩ := exists_lt_of_csInf_lt hne hlt
    have hnot : ¬ ∃ r' > 0, ∃ N' : ℕ, ∀ N ≥ N', ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T,
        dist (x', t') (x, t) < r' → u N x' t' ≤ upperHalfLim1D u T x t - 1 / (k + 1 : ℝ) :=
      fun hm ↦ by
        rw [upperHalfLim1D_def] at hm
        have hle := csInf_le hbb (by simpa only [Set.mem_ofPred_eq] using hm)
        rw [← upperHalfLim1D_def] at hle
        linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]
    push Not at hnot
    obtain ⟨N, hN, x', t', ht', hdist, hgt⟩ :=
      hnot (min r (1 / (k + 1 : ℝ))) (lt_min hr (by positivity)) (max N₀ Nmin)
    refine ⟨N, le_trans (le_max_right _ _) hN, x', t', ht', hdist.trans_le (min_le_right _ _),
      abs_lt.mpr ⟨by linarith, sub_lt_iff_lt_add'.mpr ?_⟩⟩
    rw [upperHalfLim1D_def]
    exact (hL N (le_trans (le_max_left _ _) hN) x' t' ht'
      (hdist.trans_le (min_le_left _ _))).trans_lt hL_lt
  let pick (k Nmin : ℕ) : {p : ℕ × ℝ × ℝ // Nmin ≤ p.1 ∧ p.2.2 ∈ Set.Icc 0 T ∧
      dist (p.2.1, p.2.2) (x, t) < 1 / (k + 1 : ℝ) ∧
      |u p.1 p.2.1 p.2.2 - upperHalfLim1D u T x t| < 1 / (k + 1 : ℝ)} :=
    let N := Classical.choose (hstep k Nmin); let h1 := Classical.choose_spec (hstep k Nmin)
    let x' := Classical.choose h1.2; let h2 := Classical.choose_spec h1.2
    let t' := Classical.choose h2; let h3 := Classical.choose_spec h2
    ⟨⟨N, x', t'⟩, h1.1, h3.1, h3.2.1, h3.2.2⟩
  let g : (n : ℕ) → {p : ℕ × ℝ × ℝ // p.2.2 ∈ Set.Icc 0 T ∧
      dist (p.2.1, p.2.2) (x, t) < 1 / (n + 1 : ℝ) ∧
      |u p.1 p.2.1 p.2.2 - upperHalfLim1D u T x t| < 1 / (n + 1 : ℝ)} :=
    Nat.rec ⟨(pick 0 0).1, (pick 0 0).2.2⟩
      fun n prev ↦ ⟨(pick (n + 1) (prev.1.1 + 1)).1, (pick (n + 1) (prev.1.1 + 1)).2.2⟩
  refine ⟨fun k ↦ (g k).1.1, fun k ↦ (g k).1.2.1, fun k ↦ (g k).1.2.2,
    strictMono_nat_of_lt_succ fun k ↦ (pick (k + 1) ((g k).1.1 + 1)).2.1,
    fun k ↦ (g k).2.1, ?_, ?_⟩ <;>
  · rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ ?_⟩
    exact ((by first | exact (g k).2.2.1 | exact (g k).2.2.2 : _ < 1 / (k + 1 : ℝ))).trans_le
      ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans
        hK.le)

theorem upperHalfLim1D_le_of_eventually_le {u : ℕ → ℝ → ℝ → ℝ} {T M x t L : ℝ}
    (ht : t ∈ Set.Icc 0 T) (hbd : ∀ᶠ N in atTop, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, |u N x' t'| ≤ M)
    (hle : ∃ r > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T,
      dist (x', t') (x, t) < r → u N x' t' ≤ L) :
    upperHalfLim1D u T x t ≤ L := by
  rw [upperHalfLim1D_def]
  exact csInf_le (upperHalfLim1D_bddBelow_and_nonempty (x := x) ht hbd).2 hle

theorem tendstoLocallyUniformlyOn_of_upperHalfLim1D_eq_lowerHalfLim1D
    {u : ℕ → ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ} {T M : ℝ}
    (hbd : ∀ᶠ N in atTop, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, |u N x' t'| ≤ M)
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hup : ∀ x, ∀ t ∈ Set.Icc 0 T, upperHalfLim1D u T x t = v x t)
    (hlo : ∀ x, ∀ t ∈ Set.Icc 0 T, lowerHalfLim1D u T x t = v x t) :
    TendstoLocallyUniformlyOn (fun N (q : ℝ × ℝ) ↦ u N q.1 q.2) (Function.uncurry v)
      atTop (Set.univ ×ˢ Set.Icc 0 T) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]; intro ε hε ⟨x₀, t₀⟩ ⟨_, ht₀⟩
  have hbd_neg : ∀ᶠ N in atTop, ∀ x' : ℝ, ∀ t' ∈ Set.Icc 0 T, |-u N x' t'| ≤ M :=
    hbd.mono fun N hN x' t' ht' ↦ by simpa only [abs_neg] using hN x' t' ht'
  have hlt1 : upperHalfLim1D u T x₀ t₀ < v x₀ t₀ + ε / 2 := by rw [hup x₀ t₀ ht₀]; linarith
  have hlt2 : upperHalfLim1D (fun N x' t' ↦ -u N x' t') T x₀ t₀ < -v x₀ t₀ + ε / 2 := by
    linarith [hlo x₀ t₀ ht₀, lowerHalfLim1D_apply u T x₀ t₀]
  rw [upperHalfLim1D_def] at hlt1 hlt2
  obtain ⟨L₁, ⟨r₁, hr₁, N₁, hL₁⟩, hL₁_lt⟩ :=
    exists_lt_of_csInf_lt (upperHalfLim1D_bddBelow_and_nonempty (x := x₀) ht₀ hbd).1 hlt1
  obtain ⟨L₂, ⟨r₂, hr₂, N₂, hL₂⟩, hL₂_lt⟩ :=
    exists_lt_of_csInf_lt (upperHalfLim1D_bddBelow_and_nonempty (x := x₀) ht₀ hbd_neg).1 hlt2
  obtain ⟨r₃, hr₃, hv_ball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((hv_cont (x₀, t₀) ⟨trivial, ht₀⟩).eventually
      (Metric.ball_mem_nhds (v x₀ t₀) (half_pos hε))))
  refine ⟨Metric.ball (x₀, t₀) (min (min r₁ r₂) r₃) ∩ (Set.univ ×ˢ Set.Icc 0 T),
    Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (lt_min (lt_min hr₁ hr₂) hr₃)))
      self_mem_nhdsWithin,
    eventually_atTop.mpr ⟨max N₁ N₂, fun N hN ⟨x, t⟩ ⟨hdist, _, ht⟩ ↦ ?_⟩⟩
  have h1 := hL₁ N (le_trans (le_max_left _ _) hN) x t ht
    (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have h2 := hL₂ N (le_trans (le_max_right _ _) hN) x t ht
    (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hv_dist := hv_ball (hdist.trans_le (min_le_right _ _)) ⟨trivial, ht⟩
  rw [Function.uncurry_apply_pair, Real.dist_eq, abs_lt] at hv_dist ⊢
  exact ⟨by linarith, by linarith⟩

private abbrev FDSchemeHypotheses (G : ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ) (T M r_m : ℝ)
    (dt dx : ℕ → ℝ) (GN : ℕ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ᶠ N in atTop, 0 < dt N) ∧ (∀ᶠ N in atTop, 0 < dx N) ∧
  Tendsto dt atTop (𝓝 0) ∧ Tendsto dx atTop (𝓝 0) ∧
  (∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |fdScheme1D (dt N) (dx N) (GN N) v₀ x t| ≤ M) ∧
  (∀ᶠ N in atTop, ∀ a b c a' b' c' : ℝ,
    |b - a| ≤ r_m → |c - b| ≤ r_m → |b' - a'| ≤ r_m → |c' - b'| ≤ r_m →
    a ≤ a' → b ≤ b' → c ≤ c' →
      fdStep1D (dt N) (GN N) a b c ≤ fdStep1D (dt N) (GN N) a' b' c') ∧
  (∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
    |fdScheme1D (dt N) (dx N) (GN N) v₀ (x + dx N) t -
      fdScheme1D (dt N) (dx N) (GN N) v₀ x t| ≤ r_m) ∧
  (∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry φ) → (∃ C : ℝ, ∀ x t, |φ x t| ≤ C) →
    ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T, Tendsto (fun q : ℕ × ℝ × ℝ × ℝ ↦
      GN q.1 (φ (q.2.1 - dx q.1) q.2.2.1 + q.2.2.2) (φ q.2.1 q.2.2.1 + q.2.2.2)
        (φ (q.2.1 + dx q.1) q.2.2.1 + q.2.2.2))
      (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 0)
      (𝓝 (G (deriv (fun z ↦ φ z t) x) (deriv (deriv (fun z ↦ φ z t)) x))))

private lemma contDiffBump_sub_lipschitz (χ : ContDiffBump (0 : ℝ)) {A : ℝ} (hA : 0 ≤ A) :
    ∃ L > 0, ∀ x y : ℝ, |A * (1 - χ x) - A * (1 - χ y)| ≤ L * |x - y| := by
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc (a := -χ.rOut - 1)
    (b := χ.rOut + 1)).exists_bound_of_continuousOn
      ((χ.contDiff (n := (2 : ℕ∞))).deriv' (n := 1)).continuous.continuousOn
  refine ⟨A * max L₀ 0 + 1, by positivity, fun x y ↦ ?_⟩
  have hderiv_bd : ∀ z : ℝ, ‖deriv (χ : ℝ → ℝ) z‖ ≤ max L₀ 0 := fun z ↦ by
    by_cases hz : z ∈ Set.Icc (-χ.rOut - 1) (χ.rOut + 1)
    · exact (hL₀ z hz).trans (le_max_left _ _)
    · have hev : (χ : ℝ → ℝ) =ᶠ[𝓝 z] 0 := by
        refine Filter.eventually_of_mem
          ((isClosed_Icc (a := -χ.rOut - 1) (b := χ.rOut + 1)).isOpen_compl.mem_nhds hz)
          fun w hw ↦ χ.zero_of_le_dist ?_
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hw
        rw [Real.dist_eq, sub_zero]
        rcases hw with h | h <;> linarith [neg_le_abs w, le_abs_self w]
      rw [hev.deriv_eq, Pi.zero_def, deriv_const, norm_zero]; exact le_max_right _ _
  have hlip := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (χ.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero z)
    (fun z _ ↦ hderiv_bd z) (Set.mem_univ y) (Set.mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  calc |A * (1 - χ x) - A * (1 - χ y)| = A * |χ x - χ y| := by
        rw [show A * (1 - χ x) - A * (1 - χ y) = A * -(χ x - χ y) by ring,
          abs_mul, abs_neg, abs_of_nonneg hA]
    _ ≤ (A * max L₀ 0 + 1) * |x - y| := by
        nlinarith [mul_le_mul_of_nonneg_left hlip hA, abs_nonneg (x - y)]

private lemma upperHalfLim1D_init_GN_lower {G : ℝ → ℝ → ℝ} {T Ma r₀ : ℝ}
    (hT : 0 < T) (hMa : 0 ≤ Ma) (hG_cont : Continuous (Function.uncurry G))
    {dx : ℕ → ℝ} {GN : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hcons : ∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry φ) → (∃ C : ℝ, ∀ x t, |φ x t| ≤ C) →
      ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T, Tendsto (fun q : ℕ × ℝ × ℝ × ℝ ↦
        GN q.1 (φ (q.2.1 - dx q.1) q.2.2.1 + q.2.2.2) (φ q.2.1 q.2.2.1 + q.2.2.2)
          (φ (q.2.1 + dx q.1) q.2.2.1 + q.2.2.2))
        (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 0)
        (𝓝 (G (deriv (fun z ↦ φ z t) x) (deriv (deriv (fun z ↦ φ z t)) x))))
    (χ : ContDiffBump (0 : ℝ)) :
    let b : ℝ → ℝ := fun z ↦ (2 * Ma + 1) * (1 - χ z)
    ∃ (K₀ : ℝ) (N₁ : ℕ), 1 ≤ K₀ ∧ ∀ N ≥ N₁, ∀ z ∈ Set.Icc (-r₀) r₀,
      ∀ c ∈ Set.Icc (-Ma - 1) (Ma + 1),
        0 ≤ K₀ + GN N (b (z - dx N) + c) (b z + c) (b (z + dx N) + c) := by
  intro b
  have hb_cd : ContDiff ℝ 2 b :=
    contDiff_const.mul (contDiff_const.sub (χ.contDiff (n := (2 : ℕ∞))))
  have hb_bd : ∀ z, 0 ≤ b z ∧ b z ≤ 2 * Ma + 1 := fun z ↦
    ⟨mul_nonneg (by positivity) (sub_nonneg.mpr χ.le_one),
      mul_le_of_le_one_right (by positivity) (by linarith [χ.nonneg' z])⟩
  have hG_bcont : Continuous (fun z : ℝ ↦ G (deriv b z) (deriv (deriv b) z)) :=
    hG_cont.comp (((hb_cd.deriv' (n := 1)).continuous).prodMk
      (((hb_cd.deriv' (n := 1)).deriv' (n := 0)).continuous))
  obtain ⟨CG, hCG⟩ := (isCompact_Icc (a := -r₀) (b := r₀)).exists_bound_of_continuousOn
    hG_bcont.continuousOn
  set K₀ := max CG 0 + 2; let S_box := Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-Ma - 1) (Ma + 1)
  have hcover : ∀ p ∈ S_box, ∃ (Np : ℕ) (rp : ℝ), 0 < rp ∧ ∀ N ≥ Np, ∀ q : ℝ × ℝ, dist q p < rp →
      |GN N (b (q.1 - dx N) + q.2) (b q.1 + q.2) (b (q.1 + dx N) + q.2) -
        G (deriv b p.1) (deriv (deriv b) p.1)| < 1 := by
    intro ⟨z₀, c₀⟩ _; let φ : ℝ → ℝ → ℝ := fun z _ ↦ b z + c₀
    have hU := (hcons φ ((hb_cd.comp contDiff_fst).add contDiff_const)
      ⟨2 * Ma + 1 + |c₀|, fun z _ ↦ abs_le.mpr
        ⟨by linarith [(hb_bd z).1, neg_abs_le c₀], by linarith [(hb_bd z).2, le_abs_self c₀]⟩⟩
      z₀ (T / 2) ⟨half_pos hT, half_le_self hT.le⟩) (Metric.ball_mem_nhds _ zero_lt_one)
    rw [Filter.mem_map, Filter.mem_prod_iff] at hU
    obtain ⟨U₁, hU₁, U₂, hU₂, hUprod⟩ := hU; obtain ⟨Np, hNp⟩ := Filter.mem_atTop_sets.mp hU₁
    obtain ⟨Vy, hVy, Vst, hVst, hVprod⟩ := Filter.mem_prod_iff.mp hU₂
    obtain ⟨Vs, hVs, Vε, hVε, hVprod2⟩ := Filter.mem_prod_iff.mp hVst
    obtain ⟨ry, hry, hry_sub⟩ := Metric.mem_nhds_iff.mp hVy
    obtain ⟨rε, hrε, hrε_sub⟩ := Metric.mem_nhds_iff.mp hVε
    refine ⟨Np, min ry rε, lt_min hry hrε, fun N hN ⟨z, c⟩ hdist ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hmem := @hUprod (N, z, T / 2, c - c₀) ⟨hNp N hN, hVprod
      ⟨hry_sub (Metric.mem_ball.mpr (hdist.1.trans_le (min_le_left ry rε))),
        hVprod2 ⟨mem_of_mem_nhds hVs, hrε_sub (Metric.mem_ball.mpr
          (by simpa [Real.dist_eq] using hdist.2.trans_le (min_le_right ry rε)))⟩⟩⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hmem
    have hdx : deriv (fun y ↦ b y + c₀) = fun y ↦ deriv b y := funext fun y ↦
      ((hb_cd.differentiable (by norm_num) y).hasDerivAt.add_const c₀).deriv
    simpa only [φ, add_assoc, add_sub_cancel, hdx] using hmem
  choose Np rp hrp_pos hNp_bd using fun p (hp : p ∈ S_box) ↦ hcover p hp
  obtain ⟨t_fin, ht_mem, ht_sub⟩ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact S_box).elim_nhds_subcover
      (fun p ↦ Metric.ball p (if hp : p ∈ S_box then rp p hp else (1 : ℝ)))
      (fun p _ ↦ Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self
        (by by_cases h : p ∈ S_box <;> simp [h, hrp_pos, zero_lt_one])))
  let N₁ := t_fin.sup fun p ↦ if hp : p ∈ S_box then Np p hp else 0
  refine ⟨K₀, N₁, by linarith [le_max_right CG 0], fun N hN z hz c hc ↦ ?_⟩
  obtain ⟨p, hp_fin, hp_ball⟩ := Set.mem_iUnion₂.mp (ht_sub (⟨hz, hc⟩ : (z, c) ∈ S_box))
  have hp_mem : p ∈ S_box := ht_mem p hp_fin; split_ifs at hp_ball
  have hNp_le : Np p hp_mem ≤ N₁ := by
    simpa [hp_mem] using Finset.le_sup (f := fun q ↦ if hq : q ∈ S_box then Np q hq else 0) hp_fin
  have h1 := abs_lt.mp (hNp_bd p hp_mem N (hNp_le.trans hN) (z, c) hp_ball)
  have h2 := abs_le.mp (by simpa [Real.norm_eq_abs] using hCG p.1 hp_mem.1 :
    |G (deriv b p.1) (deriv (deriv b) p.1)| ≤ CG)
  dsimp only [K₀]; linarith [le_max_left CG 0]

private lemma upperHalfLim1D_init_step {v₀ : ℝ → ℝ} {GN : ℝ → ℝ → ℝ → ℝ}
    {dt dx T M M₀ r_m δ₁ r₀ K₀ L_b t' x₀ : ℝ} {χ : ContDiffBump (0 : ℝ)}
    (hr₀_eq : χ.rOut = r₀ / 2) (hdtN : 0 < dt) (hdxN : 0 < dx) (hdx_r : dx < r₀ / 2)
    (hdx_lip : L_b * dx ≤ r_m) (hδ₁ : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1) (hK₀ : 1 ≤ K₀) (ht' : t' ≤ T)
    (ht'_t1 : t' ≤ δ₁ / (4 * K₀)) (hv₀_bd : ∀ x, |v₀ x| ≤ M₀)
    (hv₀_unif : ∀ ⦃x y : ℝ⦄, dist x y < r₀ → dist (v₀ x) (v₀ y) < δ₁ / 4)
    (hstabN : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |fdScheme1D dt dx GN v₀ x t| ≤ M)
    (hmonoN : ∀ a b c a' b' c' : ℝ, |b - a| ≤ r_m → |c - b| ≤ r_m → |b' - a'| ≤ r_m →
      |c' - b'| ≤ r_m → a ≤ a' → b ≤ b' → c ≤ c' → fdStep1D dt GN a b c ≤ fdStep1D dt GN a' b' c')
    (hincN : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |fdScheme1D dt dx GN v₀ (x + dx) t - fdScheme1D dt dx GN v₀ x t| ≤ r_m)
    (hGN_loc : ∀ z ∈ Set.Icc (-r₀) r₀, ∀ c ∈ Set.Icc (-max M M₀ - 1) (max M M₀ + 1),
      0 ≤ K₀ + ((2 * max M M₀ + 1) * (1 - χ (z - dx)) + c |> fun a ↦
        GN a ((2 * max M M₀ + 1) * (1 - χ z) + c) ((2 * max M M₀ + 1) * (1 - χ (z + dx)) + c)))
    (hb_lip : ∀ x y : ℝ,
      |(2 * max M M₀ + 1) * (1 - χ x) - (2 * max M M₀ + 1) * (1 - χ y)| ≤ L_b * |x - y|)
    {j : ℕ} (hj : (j : ℝ) * dt ≤ t') (z : ℝ) :
    fdGrid1D dt dx GN v₀ j z ≤
      v₀ x₀ + δ₁ / 2 + (2 * max M M₀ + 1) * (1 - χ (z - x₀)) + K₀ * ((j : ℝ) * dt) := by
  let Ma := max M M₀; let b : ℝ → ℝ := fun w ↦ (2 * Ma + 1) * (1 - χ w)
  have hMa : 0 ≤ Ma := le_max_of_le_right ((abs_nonneg _).trans (hv₀_bd x₀))
  have hb_bd : ∀ w, 0 ≤ b w ∧ b w ≤ 2 * Ma + 1 := fun w ↦
    ⟨mul_nonneg (by linarith) (sub_nonneg.mpr χ.le_one),
      mul_le_of_le_one_right (by linarith) (by linarith [χ.nonneg' w])⟩
  induction j generalizing z with
  | zero =>
      rw [Nat.cast_zero, zero_mul, mul_zero, add_zero, fdGrid1D_zero]
      by_cases hz : |z - x₀| < r₀ / 2
      · have hfl : |⌊z / dx⌋ * dx - z| < dx := by
          rw [abs_sub_comm, abs_of_nonneg (Int.sub_floor_div_mul_nonneg z hdxN)]
          exact Int.sub_floor_div_mul_lt z hdxN
        have hvu := abs_lt.mp (by simpa [Real.dist_eq] using hv₀_unif (by
          rw [Real.dist_eq]; exact (abs_sub_le _ z x₀).trans_lt
            (add_lt_add (hfl.trans hdx_r) hz |>.trans_eq (add_halves r₀))))
        linarith [(hb_bd (z - x₀)).1]
      · rw [not_lt] at hz
        have hb_val : b (z - x₀) = 2 * Ma + 1 := by
          dsimp only [b]; rw [χ.zero_of_le_dist (show χ.rOut ≤ dist (z - x₀) 0 from by
            rw [hr₀_eq, Real.dist_eq, sub_zero]; linarith)]; ring
        linarith [(abs_le.mp (hv₀_bd (⌊z / dx⌋ * dx))).2,
          (abs_le.mp (hv₀_bd x₀)).1, le_max_right M M₀]
  | succ j ih =>
      have hj_le : (j : ℝ) * dt ≤ t' :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hdtN.le) hj
      have hjt_mem : (j : ℝ) * dt ∈ Set.Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg j) hdtN.le, hj_le.trans ht'⟩
      have hc_le : K₀ * ((j : ℝ) * dt) ≤ δ₁ / 4 := by
        calc K₀ * ((j : ℝ) * dt) ≤ K₀ * (δ₁ / (4 * K₀)) :=
              mul_le_mul_of_nonneg_left (hj_le.trans ht'_t1) (by linarith)
          _ = δ₁ / 4 := by field_simp [show K₀ ≠ 0 by linarith]
      have hc_nn : 0 ≤ K₀ * ((j : ℝ) * dt) :=
        mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg j) hdtN.le)
      by_cases hz : |z - x₀| ≤ r₀
      · have hv_inc1 : |fdGrid1D dt dx GN v₀ j z - fdGrid1D dt dx GN v₀ j (z - dx)| ≤ r_m := by
          simpa only [fdScheme1D_eq_fdGrid1D_mul hdtN, sub_add_cancel] using
            hincN (z - dx) ((j : ℝ) * dt) hjt_mem
        have hv_inc2 : |fdGrid1D dt dx GN v₀ j (z + dx) - fdGrid1D dt dx GN v₀ j z| ≤ r_m := by
          simpa only [fdScheme1D_eq_fdGrid1D_mul hdtN] using hincN z ((j : ℝ) * dt) hjt_mem
        have hw_inc (u₁ u₂ : ℝ) (hu : u₁ - u₂ = dx) :
            |(v₀ x₀ + δ₁ / 2 + b u₁ + K₀ * ((j : ℝ) * dt)) -
              (v₀ x₀ + δ₁ / 2 + b u₂ + K₀ * ((j : ℝ) * dt))| ≤ r_m := by
          rw [show (v₀ x₀ + δ₁ / 2 + b u₁ + K₀ * ((j : ℝ) * dt)) -
              (v₀ x₀ + δ₁ / 2 + b u₂ + K₀ * ((j : ℝ) * dt)) = b u₁ - b u₂ by ring]
          exact (hb_lip u₁ u₂).trans (by rwa [hu, abs_of_pos hdxN])
        have hmono_z := hmonoN _ _ _ _ _ _ hv_inc1 hv_inc2
          (hw_inc (z - x₀) (z - dx - x₀) (by ring)) (hw_inc (z + dx - x₀) (z - x₀) (by ring))
          (ih hj_le (z - dx)) (ih hj_le z) (ih hj_le (z + dx))
        let c := v₀ x₀ + δ₁ / 2 + K₀ * ((j : ℝ) * dt)
        have hGN_z := hGN_loc (z - x₀) (abs_le.mp hz) c (by
          have := abs_le.mp (hv₀_bd x₀); dsimp only [c, Ma]
          exact ⟨by linarith [le_max_right M M₀], by linarith [le_max_right M M₀]⟩)
        dsimp only at hGN_z
        rw [show z - x₀ - dx = z - dx - x₀ by ring, show z - x₀ + dx = z + dx - x₀ by ring]
          at hGN_z
        have hGN_eq : GN (v₀ x₀ + δ₁ / 2 + b (z - dx - x₀) + K₀ * ((j : ℝ) * dt))
            (v₀ x₀ + δ₁ / 2 + b (z - x₀) + K₀ * ((j : ℝ) * dt))
            (v₀ x₀ + δ₁ / 2 + b (z + dx - x₀) + K₀ * ((j : ℝ) * dt)) =
            GN (b (z - dx - x₀) + c) (b (z - x₀) + c) (b (z + dx - x₀) + c) := by
          dsimp only [c]; ring_nf
        rw [fdGrid1D_succ]; refine hmono_z.trans ?_
        rw [fdStep1D_apply, hGN_eq,
          show K₀ * (((j + 1 : ℕ) : ℝ) * dt) = K₀ * ((j : ℝ) * dt) + K₀ * dt by push_cast; ring]
        change v₀ x₀ + δ₁ / 2 + b (z - x₀) + K₀ * ((j : ℝ) * dt) -
            dt * GN (b (z - dx - x₀) + c) (b (z - x₀) + c) (b (z + dx - x₀) + c) ≤
          v₀ x₀ + δ₁ / 2 + b (z - x₀) + (K₀ * ((j : ℝ) * dt) + K₀ * dt)
        nlinarith [mul_nonneg hdtN.le hGN_z]
      · rw [not_le] at hz
        have hb_val : b (z - x₀) = 2 * Ma + 1 := by
          dsimp only [b]; rw [χ.zero_of_le_dist (show χ.rOut ≤ dist (z - x₀) 0 from by
            rw [hr₀_eq, Real.dist_eq, sub_zero]; linarith [χ.rOut_pos])]; ring
        have hv_bd := (abs_le.mp (hstabN z (((j + 1 : ℕ) : ℝ) * dt)
          ⟨mul_nonneg (Nat.cast_nonneg _) hdtN.le, hj.trans ht'⟩)).2
        rw [fdScheme1D_eq_fdGrid1D_mul hdtN] at hv_bd
        have hK0_nn : 0 ≤ K₀ * (((j + 1 : ℕ) : ℝ) * dt) :=
          mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hdtN.le)
        linarith [(abs_le.mp (hv₀_bd x₀)).1, le_max_left M M₀, le_max_right M M₀]

private lemma upperHalfLim1D_init_unif {G : ℝ → ℝ → ℝ} {v₀ : ℝ → ℝ} {T M M₀ r_m : ℝ}
    (hT : 0 < T) (hr_m : 0 < r_m) (hG_cont : Continuous (Function.uncurry G))
    (hv₀_uc : UniformContinuous v₀) (hv₀_bd : ∀ x, |v₀ x| ≤ M₀)
    {dt dx : ℕ → ℝ} {GN : ℕ → ℝ → ℝ → ℝ → ℝ} (hyps : FDSchemeHypotheses G v₀ T M r_m dt dx GN) :
    ∀ δ > 0, ∃ s₀ > 0, ∀ x₀ y s, s ∈ Set.Icc 0 T → |y - x₀| < s₀ → s < s₀ →
      upperHalfLim1D (fun N x t ↦ fdScheme1D (dt N) (dx N) (GN N) v₀ x t) T y s ≤ v₀ x₀ + δ := by
  rcases hyps with ⟨hdt_pos, hdx_pos, hdt_lim, hdx_lim, hstab, hmono, hinc, hcons⟩
  intro δ hδ; set δ₁ := min δ 1; have hδ₁ : 0 < δ₁ := lt_min hδ zero_lt_one
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hv₀_bd 0)
  have hM : 0 ≤ M := by
    obtain ⟨N, hN⟩ := hstab.exists; exact (abs_nonneg _).trans (hN 0 0 (Set.left_mem_Icc.mpr hT.le))
  set Ma := max M M₀
  obtain ⟨r₀, hr₀, hv₀_unif⟩ := Metric.uniformContinuous_iff.mp hv₀_uc (δ₁ / 4) (by positivity)
  let χ : ContDiffBump (0 : ℝ) := ⟨r₀ / 3, r₀ / 2, by positivity, by linarith⟩
  obtain ⟨L_b, hL_b, hb_lip⟩ := contDiffBump_sub_lipschitz χ (by positivity : 0 ≤ 2 * Ma + 1)
  obtain ⟨K₀, N₁, hK₀, hGN_loc⟩ :=
    upperHalfLim1D_init_GN_lower hT (le_trans hM0 (le_max_right M M₀)) hG_cont hcons χ
  set t₁ := min (δ₁ / (4 * K₀)) T; have ht₁ : 0 < t₁ := lt_min (by positivity) hT
  have hev := (eventually_ge_atTop N₁).and (hdt_pos.and (hdx_pos.and
    ((hdx_lim.eventually (Iio_mem_nhds (half_pos hr₀))).and
    (((hdx_lim.eventually (Iio_mem_nhds (div_pos hr_m hL_b))).mono fun N hN ↦
      (mul_le_mul_of_nonneg_left hN.le hL_b.le).trans_eq (mul_div_cancel₀ _ hL_b.ne')).and
    ((hdt_lim.eventually (Iio_mem_nhds ht₁)).and (hstab.and (hmono.and hinc)))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨min (r₀ / 6) t₁, lt_min (by positivity) ht₁, fun x₀ y s hs hyx hs_lt ↦ ?_⟩
  refine upperHalfLim1D_le_of_eventually_le hs hstab ⟨min (r₀ / 6) (t₁ - s),
    lt_min (by positivity) (sub_pos.mpr (hs_lt.trans_le (min_le_right _ _))),
    N₀, fun N hN x' t' ht' hdist ↦ ?_⟩
  rcases hN₀ N hN with ⟨hN₁, hdtN, hdxN, hdx_r, hdx_lip, _, hstabN, hmonoN, hincN⟩
  have hx'_dist : |x' - x₀| < r₀ / 3 := by
    have h1 := (max_lt_iff.mp hdist).1.trans_le (min_le_left _ _)
    rw [Real.dist_eq] at h1; linarith [abs_sub_le x' y x₀, hyx.trans_le (min_le_left _ _)]
  have ht'_dist : t' < t₁ := by
    have h1 := (max_lt_iff.mp hdist).2.trans_le (min_le_right _ _)
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
  let k := ⌊t' / dt N⌋₊
  have hk_mul : (k : ℝ) * dt N ≤ t' :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht'.1 hdtN.le)) hdtN.le).trans_eq
      (div_mul_cancel₀ t' hdtN.ne')
  have hfin := upperHalfLim1D_init_step (x₀ := x₀) (rfl : χ.rOut = r₀ / 2) hdtN hdxN hdx_r
    hdx_lip hδ₁ (min_le_right _ _) hK₀ ht'.2 (ht'_dist.le.trans (min_le_left _ _)) hv₀_bd
    hv₀_unif hstabN hmonoN hincN (hGN_loc N hN₁) hb_lip hk_mul x'
  have hb0 : (2 * Ma + 1) * (1 - χ (x' - x₀)) = 0 := by
    simp [χ.one_of_mem_closedBall (show x' - x₀ ∈ Metric.closedBall (0 : ℝ) (r₀ / 3) by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hx'_dist.le)]
  have hKt : K₀ * ((k : ℝ) * dt N) ≤ δ₁ / 4 := by
    refine (mul_le_mul_of_nonneg_left (hk_mul.trans (ht'_dist.le.trans (min_le_left _ _)))
      (by linarith)).trans_eq (by field_simp [show K₀ ≠ 0 by linarith])
  rw [fdScheme1D_apply]; rw [hb0] at hfin; linarith [min_le_left δ 1]

private lemma upperHalfLim1D_psi_derivs {φ ψ : ℝ → ℝ → ℝ} {T x₀ t₀ c₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (hφ_cd : ContDiff ℝ 2 (Function.uncurry φ))
    (hψ_ev : ∀ᶠ q in 𝓝 (x₀, t₀),
      ψ q.1 q.2 = φ q.1 q.2 + ((q.1 - x₀) ^ 4 + (q.2 - t₀) ^ 2) + c₀) :
    derivWithin (fun s ↦ ψ x₀ s) (Set.Ioc 0 T) t₀ =
      derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀ ∧
    deriv (fun y ↦ ψ y t₀) x₀ = deriv (fun y ↦ φ y t₀) x₀ ∧
    deriv (deriv (fun y ↦ ψ y t₀)) x₀ = deriv (deriv (fun y ↦ φ y t₀)) x₀ := by
  have hφt : DifferentiableAt ℝ (fun s ↦ φ x₀ s) t₀ :=
    (hφ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t₀
  have hφx : ContDiff ℝ 2 (fun y ↦ φ y t₀) := hφ_cd.comp (contDiff_id.prodMk contDiff_const)
  have ht_ev : (fun s ↦ ψ x₀ s) =ᶠ[𝓝 t₀] fun s ↦ φ x₀ s + (s - t₀) ^ 2 + c₀ := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hψ_ev]
      with s hs; simpa using hs
  have hx_ev : (fun y ↦ ψ y t₀) =ᶠ[𝓝 x₀] fun y ↦ φ y t₀ + (y - x₀) ^ 4 + c₀ := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hψ_ev]
      with y hy; simpa using hy
  obtain ⟨rx, hrx, hball⟩ := Metric.eventually_nhds_iff.mp hx_ev
  have hd_ev : deriv (fun y ↦ ψ y t₀) =ᶠ[𝓝 x₀]
      fun y ↦ deriv (fun z ↦ φ z t₀) y + 4 * (y - x₀) ^ 3 :=
    Metric.eventually_nhds_iff.mpr ⟨rx, hrx, fun y hy ↦ by
      have hev_y : (fun z ↦ ψ z t₀) =ᶠ[𝓝 y] fun z ↦ φ z t₀ + (z - x₀) ^ 4 + c₀ :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hy))
          fun z hz ↦ hball (Metric.mem_ball.mp hz)
      rw [hev_y.deriv_eq]
      exact (((hφx.differentiable (by norm_num) y).hasDerivAt.fun_add
        (by simpa using ((hasDerivAt_id' y).sub_const x₀).fun_pow 4)).add_const c₀).deriv⟩
  refine ⟨?_, ?_, ?_⟩
  · have h2 : HasDerivAt (fun s ↦ φ x₀ s + (s - t₀) ^ 2 + c₀) (deriv (fun s ↦ φ x₀ s) t₀) t₀ := by
      simpa using (hφt.hasDerivAt.fun_add
        (((hasDerivAt_id' t₀).sub_const t₀).fun_pow 2)).add_const c₀
    rw [(ht_ev.filter_mono nhdsWithin_le_nhds).derivWithin_eq ht_ev.eq_of_nhds,
      h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T t₀ ht₀),
      hφt.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T t₀ ht₀)]
  · have h2 : HasDerivAt (fun y ↦ φ y t₀ + (y - x₀) ^ 4 + c₀) (deriv (fun y ↦ φ y t₀) x₀) x₀ := by
      simpa using (((hφx.differentiable (by norm_num) x₀).hasDerivAt.fun_add
        (((hasDerivAt_id' x₀).sub_const x₀).fun_pow 4)).add_const c₀)
    rw [hx_ev.deriv_eq, h2.deriv]
  · have hdφ := ((hφx.deriv' (n := 1)).differentiable one_ne_zero x₀).hasDerivAt
    have h4 : HasDerivAt (fun y : ℝ ↦ 4 * (y - x₀) ^ 3) 0 x₀ := by
      simpa using (((hasDerivAt_id' x₀).sub_const x₀).fun_pow 3).const_mul 4
    rw [hd_ev.deriv_eq, (by simpa using hdφ.fun_add h4 :
      HasDerivAt (fun y ↦ deriv (fun z ↦ φ z t₀) y + 4 * (y - x₀) ^ 3)
        (deriv (deriv (fun z ↦ φ z t₀)) x₀) x₀).deriv]

private lemma upperHalfLim1D_max_seq_tendsto {vN : ℕ → ℝ → ℝ → ℝ} {ψ bump : ℝ → ℝ → ℝ}
    {T M Cψ x₀ t₀ : ℝ} {K : Set (ℝ × ℝ)} {dt : ℕ → ℝ} {NSeq : ℕ → ℕ} {ySeq sSeq : ℕ → ℝ}
    (hK_comp : IsCompact K) (h0_mem : (x₀, t₀) ∈ K) (hK_sub_Icc : K ⊆ Set.univ ×ˢ Set.Icc 0 T)
    (hCψ : ∀ x t, |ψ x t| ≤ Cψ) (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ0_eq : ψ x₀ t₀ = upperHalfLim1D vN T x₀ t₀)
    (hbump_pos : ∀ q, q ≠ (x₀, t₀) → 0 < bump q.1 q.2)
    (hu_le_ψ : ∀ q ∈ K, upperHalfLim1D vN T q.1 q.2 - ψ q.1 q.2 ≤ -bump q.1 q.2)
    (hdt_lim : Tendsto dt atTop (𝓝 0))
    (hstab : ∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |vN N x t| ≤ M)
    (hN_mono : StrictMono NSeq) (hys_tend : Tendsto (fun k ↦ (ySeq k, sSeq k)) atTop (𝓝 (x₀, t₀)))
    (hv_tend : Tendsto (fun k ↦ vN (NSeq k) (ySeq k) (sSeq k)) atTop
      (𝓝 (upperHalfLim1D vN T x₀ t₀)))
    (hev_k_N : ∀ᶠ k in atTop, 0 < dt (NSeq k) ∧ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |vN (NSeq k) x t| ≤ M)
    (hev_k_ys : ∀ᶠ k in atTop, (ySeq k, sSeq k) ∈ K) :
    ∃ qSeq : ℕ → ℝ × ℝ, (∀ k, qSeq k ∈ K) ∧ Tendsto qSeq atTop (𝓝 (x₀, t₀)) ∧
      ∀ k, (0 < dt (NSeq k) ∧ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |vN (NSeq k) x t| ≤ M) →
        ∀ q' ∈ K, vN (NSeq k) q'.1 q'.2 - ψ q'.1 q'.2 <
          vN (NSeq k) (qSeq k).1 (qSeq k).2 - ψ (qSeq k).1 (qSeq k).2 + (dt (NSeq k)) ^ 2 := by
  have hchoose_z : ∀ k : ℕ, ∃ q ∈ K,
      (0 < dt (NSeq k) ∧ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |vN (NSeq k) x t| ≤ M) →
      ∀ q' ∈ K, vN (NSeq k) q'.1 q'.2 - ψ q'.1 q'.2 <
        vN (NSeq k) q.1 q.2 - ψ q.1 q.2 + (dt (NSeq k)) ^ 2 := fun k ↦ by
    by_cases hcond : 0 < dt (NSeq k) ∧ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |vN (NSeq k) x t| ≤ M
    · have hbdd : BddAbove (Set.image (fun q : ℝ × ℝ ↦ vN (NSeq k) q.1 q.2 - ψ q.1 q.2) K) :=
        ⟨M + Cψ, by rintro _ ⟨q, hqK, rfl⟩; linarith
          [(abs_le.mp (hcond.2 q.1 q.2 (hK_sub_Icc hqK).2)).2, (abs_le.mp (hCψ q.1 q.2)).1]⟩
      set S := sSup (Set.image (fun q : ℝ × ℝ ↦ vN (NSeq k) q.1 q.2 - ψ q.1 q.2) K)
      obtain ⟨_, ⟨q, hqK, rfl⟩, hq_gt⟩ := exists_lt_of_lt_csSup
        (Set.Nonempty.image _ ⟨(x₀, t₀), h0_mem⟩)
        (by linarith [sq_pos_of_pos hcond.1] : S - (dt (NSeq k)) ^ 2 < S)
      exact ⟨q, hqK, fun _ q' hq'K ↦ lt_of_le_of_lt (le_csSup hbdd ⟨q', hq'K, rfl⟩) (by linarith)⟩
    · exact ⟨(x₀, t₀), h0_mem, fun h ↦ absurd h hcond⟩
  choose qSeq hqSeq_K hqSeq_max using hchoose_z; refine ⟨qSeq, hqSeq_K, ?_, hqSeq_max⟩
  rw [Metric.tendsto_atTop]; intro ε hε; by_contra! hnot
  let pickSub (N : ℕ) : {k : ℕ // N ≤ k ∧ ε ≤ dist (qSeq k) (x₀, t₀)} :=
    ⟨Classical.choose (hnot N), Classical.choose_spec (hnot N)⟩
  let sub : ℕ → ℕ := Nat.rec (pickSub 0).1 fun _ prev ↦ (pickSub (prev + 1)).1
  have hsub_mono : StrictMono sub := strictMono_nat_of_lt_succ fun j ↦ (pickSub (sub j + 1)).2.1
  have hsub_far : ∀ j, ε ≤ dist (qSeq (sub j)) (x₀, t₀) := fun j ↦ match j with
    | 0 => (pickSub 0).2.2 | j + 1 => (pickSub (sub j + 1)).2.2
  obtain ⟨qbar, hqbar_K, φ_sub, hφ_mono, hq_sub⟩ := hK_comp.tendsto_subseq fun j ↦ hqSeq_K (sub j)
  have hqbar_ne : qbar ≠ (x₀, t₀) := fun heq ↦ by
    have hlim : Tendsto (fun j ↦ dist (qSeq (sub (φ_sub j))) (x₀, t₀)) atTop (𝓝 0) := by
      simpa [heq] using hq_sub.dist (tendsto_const_nhds (x := (x₀, t₀)))
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Eventually.of_forall fun j ↦ hsub_far (φ_sub j))]
  have hbp := hbump_pos qbar hqbar_ne
  have hbp8 : (0 : ℝ) < bump qbar.1 qbar.2 / 8 := by positivity
  have hlt : upperHalfLim1D vN T qbar.1 qbar.2 <
      upperHalfLim1D vN T qbar.1 qbar.2 + bump qbar.1 qbar.2 / 2 := by linarith
  rw [upperHalfLim1D_def] at hlt
  obtain ⟨L, ⟨r', hr', N', hL⟩, hL_lt⟩ := exists_lt_of_csInf_lt
    (upperHalfLim1D_bddBelow_and_nonempty (x := qbar.1) (hK_sub_Icc hqbar_K).2 hstab).1 hlt
  let idx := sub ∘ φ_sub; have hidx_tend := (hsub_mono.comp hφ_mono).tendsto_atTop
  have hev_j := (((hN_mono.tendsto_atTop.comp hidx_tend).eventually (eventually_ge_atTop N')).and
    ((hidx_tend.eventually hev_k_N).and ((hidx_tend.eventually hev_k_ys).and
      ((hq_sub.eventually (Metric.ball_mem_nhds qbar hr')).and
        (((hv_tend.comp hidx_tend).eventually
          (Metric.ball_mem_nhds (upperHalfLim1D vN T x₀ t₀) hbp8)).and
        ((((hψ_cont.tendsto (x₀, t₀)).comp (hys_tend.comp hidx_tend)).eventually
          (Metric.ball_mem_nhds (ψ x₀ t₀) hbp8)).and
        ((((hψ_cont.tendsto qbar).comp hq_sub).eventually
          (Metric.ball_mem_nhds (ψ qbar.1 qbar.2) hbp8)).and
        ((hdt_lim.comp (hN_mono.tendsto_atTop.comp hidx_tend)).eventually
          (Metric.ball_mem_nhds (0 : ℝ) (lt_min hbp8 zero_lt_one))))))))))
  obtain ⟨j, hNj, ⟨hdtj, hjM⟩, hysj, hqj, hvj, hψyj, hψqj, hdtj_sm⟩ := hev_j.exists
  have hmaxj := hqSeq_max (idx j) ⟨hdtj, hjM⟩ _ hysj
  have hupj := hL (NSeq (idx j)) hNj (qSeq (idx j)).1 (qSeq (idx j)).2
    (hK_sub_Icc (hqSeq_K (idx j))).2 hqj
  rw [Real.dist_eq, abs_lt] at hvj hψyj hψqj hdtj_sm
  dsimp only [Function.comp_apply, idx] at *
  rw [Function.uncurry_apply_pair] at hψyj; rw [Function.uncurry_def] at hψqj; dsimp only at hψqj
  have hdtsq : (dt (NSeq (sub (φ_sub j)))) ^ 2 < bump qbar.1 qbar.2 / 8 := by
    have ha : |dt (NSeq (sub (φ_sub j)))| < min (bump qbar.1 qbar.2 / 8) 1 :=
      abs_lt.mpr ⟨by linarith [hdtj_sm.1], by linarith [hdtj_sm.2]⟩
    have h1 : |dt (NSeq (sub (φ_sub j)))| < 1 := ha.trans_le (min_le_right _ _)
    nlinarith [sq_abs (dt (NSeq (sub (φ_sub j)))), abs_nonneg (dt (NSeq (sub (φ_sub j)))),
      ha.trans_le (min_le_left _ _)]
  rw [← upperHalfLim1D_def] at hL_lt; have := hu_le_ψ qbar hqbar_K; linarith

private lemma upperHalfLim1D_MSeq_tendsto {vN : ℕ → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    {T M x₀ t₀ : ℝ} {K : Set (ℝ × ℝ)} {dt : ℕ → ℝ} {NSeq : ℕ → ℕ}
    {ySeq sSeq : ℕ → ℝ} {qSeq : ℕ → ℝ × ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 T)
    (hqSeq_K : ∀ k, qSeq k ∈ K) (hK_sub_Icc : K ⊆ Set.univ ×ˢ Set.Icc 0 T)
    (hψ_cont : Continuous (Function.uncurry ψ)) (hψ0_eq : ψ x₀ t₀ = upperHalfLim1D vN T x₀ t₀)
    (hdt_lim : Tendsto dt atTop (𝓝 0))
    (hstab : ∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |vN N x t| ≤ M)
    (hN_mono : StrictMono NSeq) (hys_tend : Tendsto (fun k ↦ (ySeq k, sSeq k)) atTop (𝓝 (x₀, t₀)))
    (hqSeq_tend : Tendsto qSeq atTop (𝓝 (x₀, t₀)))
    (hv_tend : Tendsto (fun k ↦ vN (NSeq k) (ySeq k) (sSeq k)) atTop
      (𝓝 (upperHalfLim1D vN T x₀ t₀)))
    (hev_k_N : ∀ᶠ k in atTop, 0 < dt (NSeq k) ∧ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |vN (NSeq k) x t| ≤ M)
    (hev_k_ys : ∀ᶠ k in atTop, (ySeq k, sSeq k) ∈ K)
    (hqSeq_max : ∀ k, (0 < dt (NSeq k) ∧ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |vN (NSeq k) x t| ≤ M) →
      ∀ q' ∈ K, vN (NSeq k) q'.1 q'.2 - ψ q'.1 q'.2 <
        vN (NSeq k) (qSeq k).1 (qSeq k).2 - ψ (qSeq k).1 (qSeq k).2 + (dt (NSeq k)) ^ 2) :
    Tendsto (fun k ↦ vN (NSeq k) (qSeq k).1 (qSeq k).2 - ψ (qSeq k).1 (qSeq k).2 +
      (dt (NSeq k)) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro η hη; have hη3 : (0 : ℝ) < η / 3 := by positivity
  have hlt : upperHalfLim1D vN T x₀ t₀ < upperHalfLim1D vN T x₀ t₀ + η / 3 := by linarith
  rw [upperHalfLim1D_def] at hlt
  obtain ⟨L, ⟨r', hr', N', hL⟩, hL_lt⟩ := exists_lt_of_csInf_lt
    (upperHalfLim1D_bddBelow_and_nonempty (x := x₀) ⟨ht₀.1.le, ht₀.2⟩ hstab).1 hlt
  have hev_k := ((hN_mono.tendsto_atTop.eventually (eventually_ge_atTop N')).and
    (hev_k_N.and (hev_k_ys.and ((hqSeq_tend.eventually (Metric.ball_mem_nhds (x₀, t₀) hr')).and
      ((hv_tend.eventually (Metric.ball_mem_nhds (upperHalfLim1D vN T x₀ t₀) hη3)).and
      ((((hψ_cont.tendsto (x₀, t₀)).comp hys_tend).eventually
        (Metric.ball_mem_nhds (ψ x₀ t₀) hη3)).and
      ((((hψ_cont.tendsto (x₀, t₀)).comp hqSeq_tend).eventually
        (Metric.ball_mem_nhds (ψ x₀ t₀) hη3)).and
      ((hdt_lim.comp hN_mono.tendsto_atTop).eventually
        (Metric.ball_mem_nhds (0 : ℝ) (lt_min hη3 zero_lt_one))))))))))
  refine eventually_atTop.mp (hev_k.mono fun k ⟨hNk, ⟨hdtk, hkM⟩, hysk, hqk, hvk, hψyk, hψqk,
      hdtk_sm⟩ ↦ ?_)
  have hmaxk := hqSeq_max k ⟨hdtk, hkM⟩ _ hysk
  have hupk := hL (NSeq k) hNk (qSeq k).1 (qSeq k).2 (hK_sub_Icc (hqSeq_K k)).2 hqk
  rw [Real.dist_eq, abs_lt] at hvk hψyk hψqk hdtk_sm ⊢
  dsimp only [Function.comp_apply] at *
  rw [Function.uncurry_apply_pair] at hψyk; rw [Function.uncurry_def] at hψqk; dsimp only at hψqk
  have hdtsq : (dt (NSeq k)) ^ 2 < η / 3 := by
    have ha : |dt (NSeq k)| < min (η / 3) 1 :=
      abs_lt.mpr ⟨by linarith [hdtk_sm.1], by linarith [hdtk_sm.2]⟩
    have h1 : |dt (NSeq k)| < 1 := ha.trans_le (min_le_right _ _)
    nlinarith [sq_abs (dt (NSeq k)), abs_nonneg (dt (NSeq k)), ha.trans_le (min_le_left _ _)]
  rw [← upperHalfLim1D_def] at hL_lt; exact ⟨by linarith, by linarith⟩

private lemma upperHalfLim1D_fd_ineq {v₀ : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {T M r_m δ L_ψ x₀ t₀ : ℝ}
    {K : Set (ℝ × ℝ)} {dt dx : ℕ → ℝ} {GN : ℕ → ℝ → ℝ → ℝ → ℝ}
    {NSeq : ℕ → ℕ} {qSeq : ℕ → ℝ × ℝ} {MSeq : ℕ → ℝ}
    (hK_def : K = Set.Icc (x₀ - δ) (x₀ + δ) ×ˢ Set.Icc (t₀ - δ) (min T (t₀ + δ)))
    (hK_sub_Icc : K ⊆ Set.univ ×ˢ Set.Icc 0 T) (hδ : 0 < δ)
    (hqSeq_K : ∀ k, qSeq k ∈ K) (hqSeq_tend : Tendsto qSeq atTop (𝓝 (x₀, t₀)))
    (hψ_cd : ContDiff ℝ 2 (Function.uncurry ψ))
    (hψ_lip : ∀ x₁ x₂ t, (x₁, t) ∈ K → (x₂, t) ∈ K → |ψ x₁ t - ψ x₂ t| ≤ L_ψ * |x₁ - x₂|)
    (hev_k_N : ∀ᶠ k in atTop, 0 < dt (NSeq k) ∧ 0 < dx (NSeq k) ∧ dt (NSeq k) < δ / 2 ∧
      dx (NSeq k) < δ / 2 ∧ L_ψ * dx (NSeq k) ≤ r_m ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        |fdScheme1D (dt (NSeq k)) (dx (NSeq k)) (GN (NSeq k)) v₀ x t| ≤ M) ∧
      (∀ a b c a' b' c' : ℝ, |b - a| ≤ r_m → |c - b| ≤ r_m → |b' - a'| ≤ r_m → |c' - b'| ≤ r_m →
        a ≤ a' → b ≤ b' → c ≤ c' →
        fdStep1D (dt (NSeq k)) (GN (NSeq k)) a b c ≤
          fdStep1D (dt (NSeq k)) (GN (NSeq k)) a' b' c') ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        |fdScheme1D (dt (NSeq k)) (dx (NSeq k)) (GN (NSeq k)) v₀ (x + dx (NSeq k)) t -
          fdScheme1D (dt (NSeq k)) (dx (NSeq k)) (GN (NSeq k)) v₀ x t| ≤ r_m))
    (hMSeq_def : ∀ k, MSeq k = fdScheme1D (dt (NSeq k)) (dx (NSeq k)) (GN (NSeq k)) v₀
      (qSeq k).1 (qSeq k).2 - ψ (qSeq k).1 (qSeq k).2 + (dt (NSeq k)) ^ 2)
    (hqSeq_max : ∀ k, (0 < dt (NSeq k) ∧ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |fdScheme1D (dt (NSeq k)) (dx (NSeq k)) (GN (NSeq k)) v₀ x t| ≤ M) →
      ∀ q' ∈ K, fdScheme1D (dt (NSeq k)) (dx (NSeq k)) (GN (NSeq k)) v₀ q'.1 q'.2 - ψ q'.1 q'.2 <
        fdScheme1D (dt (NSeq k)) (dx (NSeq k)) (GN (NSeq k)) v₀ (qSeq k).1 (qSeq k).2 -
          ψ (qSeq k).1 (qSeq k).2 + (dt (NSeq k)) ^ 2) :
    (∀ᶠ k in atTop,
      (ψ (qSeq k).1 (qSeq k).2 - ψ (qSeq k).1 ((qSeq k).2 - dt (NSeq k))) / dt (NSeq k) +
        GN (NSeq k) (ψ ((qSeq k).1 - dx (NSeq k)) ((qSeq k).2 - dt (NSeq k)) + MSeq k)
          (ψ (qSeq k).1 ((qSeq k).2 - dt (NSeq k)) + MSeq k)
          (ψ ((qSeq k).1 + dx (NSeq k)) ((qSeq k).2 - dt (NSeq k)) + MSeq k) ≤ dt (NSeq k)) ∧
    ∃ ξSeq : ℕ → ℝ, (∀ᶠ k in atTop, ξSeq k ∈ Set.Icc ((qSeq k).2 - dt (NSeq k)) (qSeq k).2) ∧
      (∀ᶠ k in atTop, (ψ (qSeq k).1 (qSeq k).2 - ψ (qSeq k).1 ((qSeq k).2 - dt (NSeq k))) /
        dt (NSeq k) = deriv (fun τ ↦ ψ (qSeq k).1 τ) (ξSeq k)) := by
  refine ⟨?_, ?_⟩
  · refine (hev_k_N.and (hqSeq_tend.eventually (Metric.ball_mem_nhds (x₀, t₀) (half_pos hδ)))).mono
      fun k ⟨⟨hdtk, hdxk, _, _, hLdx, hstabk, hmonok, hinck⟩, hqk⟩ ↦ ?_
    rw [Prod.dist_eq, max_lt_iff] at hqk
    have hx_bd := abs_lt.mp (by simpa [Real.dist_eq] using hqk.1)
    have ht_bd := abs_lt.mp (by simpa [Real.dist_eq] using hqk.2)
    have hqk_K : ((qSeq k).1, (qSeq k).2) ∈ K := hqSeq_K k; rw [hK_def] at hqk_K
    set y := (qSeq k).1; set s := (qSeq k).2; set dtN := dt (NSeq k); set dxN := dx (NSeq k)
    have hK_m : (y - dxN, s - dtN) ∈ K := by
      rw [hK_def]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith [hqk_K.2.2]⟩⟩
    have hK_0 : (y, s - dtN) ∈ K := by
      rw [hK_def]; exact ⟨hqk_K.1, ⟨by linarith, by linarith [hqk_K.2.2]⟩⟩
    have hK_p : (y + dxN, s - dtN) ∈ K := by
      rw [hK_def]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith [hqk_K.2.2]⟩⟩
    have hs_Icc : s - dtN ∈ Set.Icc 0 T := (hK_sub_Icc hK_0).2
    have hle_pt (q : ℝ × ℝ) (hq : q ∈ K) :
        fdScheme1D dtN dxN (GN (NSeq k)) v₀ q.1 q.2 ≤ ψ q.1 q.2 + MSeq k := by
      linarith [hMSeq_def k, (hqSeq_max k ⟨hdtk, hstabk⟩ q hq).le]
    have hψ1 : |(ψ y (s - dtN) + MSeq k) - (ψ (y - dxN) (s - dtN) + MSeq k)| ≤ r_m := by
      rw [add_sub_add_right_eq_sub]; exact (hψ_lip y (y - dxN) (s - dtN) hK_0 hK_m).trans
        (by simpa [sub_sub_cancel, abs_of_pos hdxk] using hLdx)
    have hψ2 : |(ψ (y + dxN) (s - dtN) + MSeq k) - (ψ y (s - dtN) + MSeq k)| ≤ r_m := by
      rw [add_sub_add_right_eq_sub]; exact (hψ_lip (y + dxN) y (s - dtN) hK_p hK_0).trans
        (by simpa [add_sub_cancel_left, abs_of_pos hdxk] using hLdx)
    have hmono_k := hmonok _ _ _ _ _ _
      (by simpa [sub_add_cancel] using hinck (y - dxN) (s - dtN) hs_Icc)
      (hinck y (s - dtN) hs_Icc) hψ1 hψ2 (hle_pt _ hK_m) (hle_pt _ hK_0) (hle_pt _ hK_p)
    have hstep_v : fdScheme1D dtN dxN (GN (NSeq k)) v₀ y s = fdStep1D dtN (GN (NSeq k))
        (fdScheme1D dtN dxN (GN (NSeq k)) v₀ (y - dxN) (s - dtN))
        (fdScheme1D dtN dxN (GN (NSeq k)) v₀ y (s - dtN))
        (fdScheme1D dtN dxN (GN (NSeq k)) v₀ (y + dxN) (s - dtN)) := by
      conv_lhs => rw [← sub_add_cancel s dtN]
      exact fdScheme1D_step (dx := dxN) hdtk (GN (NSeq k)) v₀ y hs_Icc.1
    have hdiv := (show fdScheme1D dtN dxN (GN (NSeq k)) v₀ y s = ψ y s + MSeq k - dtN ^ 2 by
      rw [hMSeq_def k]; ring) ▸ hstep_v ▸ hmono_k
    rw [fdStep1D_apply] at hdiv; rw [div_add' _ _ _ hdtk.ne', div_le_iff₀ hdtk]; linarith
  · have hmvt_all : ∀ k, ∃ ξ : ℝ, 0 < dt (NSeq k) →
        ξ ∈ Set.Icc ((qSeq k).2 - dt (NSeq k)) (qSeq k).2 ∧
        (ψ (qSeq k).1 (qSeq k).2 - ψ (qSeq k).1 ((qSeq k).2 - dt (NSeq k))) / dt (NSeq k) =
          deriv (fun τ ↦ ψ (qSeq k).1 τ) ξ := fun k ↦ by
      by_cases hdtk : 0 < dt (NSeq k)
      · have hcd : ContDiff ℝ 2 (fun τ ↦ ψ (qSeq k).1 τ) :=
          hψ_cd.comp (contDiff_const.prodMk contDiff_id)
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ ψ (qSeq k).1 τ)
          (fun τ ↦ deriv (fun s ↦ ψ (qSeq k).1 s) τ) (sub_lt_self _ hdtk)
          hcd.continuous.continuousOn (fun τ _ ↦ (hcd.differentiable (by norm_num) τ).hasDerivAt)
        rw [sub_sub_cancel] at hξ_eq
        exact ⟨ξ, fun _ ↦ ⟨⟨hξ_mem.1.le, hξ_mem.2.le⟩, hξ_eq.symm⟩⟩
      · exact ⟨0, fun h ↦ absurd h hdtk⟩
    choose ξSeq hξ_spec using hmvt_all
    exact ⟨ξSeq, hev_k_N.mono fun k hk ↦ (hξ_spec k hk.1).1,
      hev_k_N.mono fun k hk ↦ (hξ_spec k hk.1).2⟩

private lemma contDiff_partial_deriv_cont {ψ : ℝ → ℝ → ℝ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    Continuous (fun q : ℝ × ℝ ↦ deriv (fun y ↦ ψ y q.2) q.1) ∧
    Continuous (fun q : ℝ × ℝ ↦ deriv (fun s ↦ ψ q.1 s) q.2) := by
  have hx : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ ψ y q.2) q.1) =
      fun q ↦ fderiv ℝ (Function.uncurry ψ) q (1, 0) := funext fun ⟨x, t⟩ ↦
    (by simpa [Function.comp_def] using
      ((hψ.differentiable (by norm_num) (x, t)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).hasDerivAt :
      HasDerivAt (fun y ↦ ψ y t) (fderiv ℝ (Function.uncurry ψ) (x, t) (1, 0)) x).deriv
  have ht : (fun q : ℝ × ℝ ↦ deriv (fun s ↦ ψ q.1 s) q.2) =
      fun q ↦ fderiv ℝ (Function.uncurry ψ) q (0, 1) := funext fun ⟨x, t⟩ ↦
    (by simpa [Function.comp_def] using
      ((hψ.differentiable (by norm_num) (x, t)).hasFDerivAt.comp t
        ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))).hasDerivAt :
      HasDerivAt (fun s ↦ ψ x s) (fderiv ℝ (Function.uncurry ψ) (x, t) (0, 1)) t).deriv
  exact ⟨hx ▸ (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const,
    ht ▸ (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const⟩

/-- The Barles--Souganidis upper half-relaxed limit `upperHalfLim1D` of a stable, locally
monotone, consistent explicit scheme with bounded discrete spatial increments is a
`SmoothBoundedSubsol1D`. -/
theorem upperHalfLim1D_smoothBoundedSubsol1D {G : ℝ → ℝ → ℝ} {v₀ : ℝ → ℝ} {T M r_m : ℝ}
    (hr_m : 0 < r_m)
    {dt dx : ℕ → ℝ} {GN : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hdt_pos : ∀ᶠ N in atTop, 0 < dt N) (hdx_pos : ∀ᶠ N in atTop, 0 < dx N)
    (hdt_lim : Tendsto dt atTop (𝓝 0)) (hdx_lim : Tendsto dx atTop (𝓝 0))
    (hstab : ∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |fdScheme1D (dt N) (dx N) (GN N) v₀ x t| ≤ M)
    (hmono : ∀ᶠ N in atTop, ∀ a b c a' b' c' : ℝ,
      |b - a| ≤ r_m → |c - b| ≤ r_m → |b' - a'| ≤ r_m → |c' - b'| ≤ r_m →
      a ≤ a' → b ≤ b' → c ≤ c' →
        fdStep1D (dt N) (GN N) a b c ≤ fdStep1D (dt N) (GN N) a' b' c')
    (hinc : ∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |fdScheme1D (dt N) (dx N) (GN N) v₀ (x + dx N) t -
        fdScheme1D (dt N) (dx N) (GN N) v₀ x t| ≤ r_m)
    (hcons : ∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry φ) → (∃ C : ℝ, ∀ x t, |φ x t| ≤ C) →
      ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T, Tendsto (fun q : ℕ × ℝ × ℝ × ℝ ↦
        GN q.1 (φ (q.2.1 - dx q.1) q.2.2.1 + q.2.2.2) (φ q.2.1 q.2.2.1 + q.2.2.2)
          (φ (q.2.1 + dx q.1) q.2.2.1 + q.2.2.2))
        (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 0)
        (𝓝 (G (deriv (fun z ↦ φ z t) x) (deriv (deriv (fun z ↦ φ z t)) x)))) :
    SmoothBoundedSubsol1D
      (upperHalfLim1D (fun N x t ↦ fdScheme1D (dt N) (dx N) (GN N) v₀ x t) T) G T := by
  let vN : ℕ → ℝ → ℝ → ℝ := fun N x t ↦ fdScheme1D (dt N) (dx N) (GN N) v₀ x t
  let u := upperHalfLim1D vN T
  rw [smoothBoundedSubsol1D_iff]; intro φ hφ_cd ⟨Cφ, hφ_bd⟩ x₀ t₀ ht₀ hmax
  obtain ⟨r₁, hr₁, hloc⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmax)
  set δ := min (r₁ / 2) (t₀ / 2); have hδ : 0 < δ := lt_min (half_pos hr₁) (half_pos ht₀.1)
  let K : Set (ℝ × ℝ) := Set.Icc (x₀ - δ) (x₀ + δ) ×ˢ Set.Icc (t₀ - δ) (min T (t₀ + δ))
  have hK_sub : K ⊆ Set.univ ×ˢ Set.Ioc 0 T := fun _ hq ↦
    ⟨trivial, lt_of_lt_of_le (by linarith [min_le_right (r₁ / 2) (t₀ / 2)]) hq.2.1,
      hq.2.2.trans (min_le_left _ _)⟩
  have hK_sub_Icc : K ⊆ Set.univ ×ˢ Set.Icc 0 T :=
    fun _ hq ↦ ⟨trivial, (hK_sub hq).2.1.le, (hK_sub hq).2.2⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h0_mem : (x₀, t₀) ∈ K :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, le_min ht₀.2 (by linarith)⟩⟩
  let χ : ContDiffBump (x₀, t₀) := ⟨δ + 1, δ + 2, by linarith, by linarith⟩
  let bump : ℝ → ℝ → ℝ := fun x t ↦ (x - x₀) ^ 4 + (t - t₀) ^ 2
  let ψ : ℝ → ℝ → ℝ := fun x t ↦ φ x t + χ (x, t) * bump x t + (u x₀ t₀ - φ x₀ t₀)
  have hψ_cd : ContDiff ℝ 2 (Function.uncurry ψ) :=
    (hφ_cd.add ((χ.contDiff (n := (2 : ℕ∞))).mul (by fun_prop))).add contDiff_const
  obtain ⟨Cψ, hCψ⟩ : ∃ Cψ : ℝ, ∀ x t, |ψ x t| ≤ Cψ := by
    obtain ⟨Bχ, hBχ⟩ := (isCompact_closedBall (x₀, t₀) (δ + 2)).exists_bound_of_continuousOn
      (by fun_prop : Continuous (fun q : ℝ × ℝ ↦ (q.1 - x₀) ^ 4 + (q.2 - t₀) ^ 2)).continuousOn
    refine ⟨Cφ + max Bχ 0 + |u x₀ t₀ - φ x₀ t₀|, fun x t ↦ ?_⟩
    have hcb : |χ (x, t) * bump x t| ≤ max Bχ 0 := by
      by_cases hm : (x, t) ∈ Metric.closedBall (x₀, t₀) (δ + 2)
      · rw [abs_mul, abs_of_nonneg χ.nonneg]
        exact (mul_le_mul χ.le_one ((hBχ (x, t) hm).trans (le_max_left _ _))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [Metric.mem_closedBall, not_le] at hm; simp [χ.zero_of_le_dist hm.le]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (hφ_bd x t) hcb)) le_rfl)
  have hψ_deriv := upperHalfLim1D_psi_derivs (ψ := ψ) (c₀ := u x₀ t₀ - φ x₀ t₀) ht₀ hφ_cd
    ((χ.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self (by positivity))).mono fun q hq ↦ by
      dsimp only [ψ, bump]; rw [show χ (q.1, q.2) = 1 from hq, one_mul])
  have hψ_eq_K : ∀ q ∈ K, ψ q.1 q.2 = φ q.1 q.2 + bump q.1 q.2 + (u x₀ t₀ - φ x₀ t₀) := by
    rintro ⟨x, t⟩ hq; dsimp only [ψ, bump]
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by
      rw [Prod.dist_eq, max_le_iff]; exact ⟨abs_le.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
        abs_le.mpr ⟨by linarith [hq.2.1],
          by linarith [hq.2.2.trans (min_le_right _ _)]⟩⟩)), one_mul]
  have hu_le_ψ : ∀ q ∈ K, u q.1 q.2 - ψ q.1 q.2 ≤ -bump q.1 q.2 := fun q hq ↦ by
    have hδr : δ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
    have hqmax := hloc (by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨abs_lt.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
        abs_lt.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2.trans (min_le_right _ _)]⟩⟩)
      (hK_sub hq)
    dsimp only at hqmax; rw [hψ_eq_K q hq]; linarith
  obtain ⟨hψ_x_cont, hψ_t_cont⟩ := contDiff_partial_deriv_cont hψ_cd
  obtain ⟨L_ψ0, hL_ψ0⟩ := hK_comp.exists_bound_of_continuousOn hψ_x_cont.continuousOn
  set L_ψ := max L_ψ0 1; have hL_ψ : 0 < L_ψ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ_lip : ∀ x₁ x₂ t, (x₁, t) ∈ K → (x₂, t) ∈ K → |ψ x₁ t - ψ x₂ t| ≤ L_ψ * |x₁ - x₂| := by
    intro x₁ x₂ t h1 h2
    have hcd : ContDiff ℝ 2 (fun y ↦ ψ y t) := hψ_cd.comp (contDiff_id.prodMk contDiff_const)
    simpa [Real.norm_eq_abs] using (convex_Icc (x₀ - δ) (x₀ + δ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hcd.differentiable (by norm_num) z)
      (fun z hz ↦ (hL_ψ0 (z, t) ⟨hz, h1.2⟩).trans (le_max_left _ _)) h2.1 h1.1
  obtain ⟨NSeq, ySeq, sSeq, hN_mono, hs_mem, hys_tend, hv_tend⟩ :=
    exists_seq_tendsto_upperHalfLim1D ⟨ht₀.1.le, ht₀.2⟩ hstab
  have hev_k_N := hN_mono.tendsto_atTop.eventually
    (hdt_pos.and (hdx_pos.and ((hdt_lim.eventually (Iio_mem_nhds (half_pos hδ))).and
      ((hdx_lim.eventually (Iio_mem_nhds (half_pos hδ))).and
      (((hdx_lim.eventually (Iio_mem_nhds (div_pos hr_m hL_ψ))).mono fun N hN ↦
        (mul_le_mul_of_nonneg_left hN.le hL_ψ.le).trans_eq (mul_div_cancel₀ _ hL_ψ.ne')).and
      (hstab.and (hmono.and hinc)))))))
  have hev_k_ys : ∀ᶠ k in atTop, (ySeq k, sSeq k) ∈ K :=
    (hys_tend.eventually (Metric.ball_mem_nhds (x₀, t₀) hδ)).mono fun k hk ↦ by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hk
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, le_min (hs_mem k).2 (by linarith)⟩⟩
  have hψ0_eq : ψ x₀ t₀ = u x₀ t₀ := by
    have := hψ_eq_K (x₀, t₀) h0_mem; simp [bump] at this; linarith
  have hbump_pos : ∀ q : ℝ × ℝ, q ≠ (x₀, t₀) → 0 < bump q.1 q.2 := fun q hne ↦ by
    rcases not_and_or.mp (fun h ↦ hne (Prod.ext h.1 h.2)) with h1 | h2
    · exact add_pos_of_pos_of_nonneg (by positivity : 0 < (q.1 - x₀) ^ 4) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_iff.mpr (sub_ne_zero.mpr h2))
  obtain ⟨qSeq, hqSeq_K, hqSeq_tend, hqSeq_max⟩ := upperHalfLim1D_max_seq_tendsto hK_comp h0_mem
    hK_sub_Icc hCψ hψ_cd.continuous hψ0_eq hbump_pos hu_le_ψ hdt_lim hstab hN_mono hys_tend hv_tend
    (hev_k_N.mono fun _ hk ↦ ⟨hk.1, hk.2.2.2.2.2.1⟩) hev_k_ys
  let MSeq (k : ℕ) : ℝ :=
    vN (NSeq k) (qSeq k).1 (qSeq k).2 - ψ (qSeq k).1 (qSeq k).2 + (dt (NSeq k)) ^ 2
  have hM_tend := upperHalfLim1D_MSeq_tendsto ht₀ hqSeq_K hK_sub_Icc hψ_cd.continuous hψ0_eq
    hdt_lim hstab hN_mono hys_tend hqSeq_tend hv_tend
    (hev_k_N.mono fun _ hk ↦ ⟨hk.1, hk.2.2.2.2.2.1⟩) hev_k_ys hqSeq_max
  obtain ⟨hev_ineq, ξSeq, hξ_mem, hξ_eq⟩ := upperHalfLim1D_fd_ineq (v₀ := v₀) (GN := GN) rfl
    hK_sub_Icc hδ hqSeq_K hqSeq_tend hψ_cd hψ_lip hev_k_N (fun _ ↦ rfl) hqSeq_max
  have hξ_tend : Tendsto (fun k ↦ ((qSeq k).1, ξSeq k)) atTop (𝓝 (x₀, t₀)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    refine eventually_atTop.mp (((hqSeq_tend.eventually (Metric.ball_mem_nhds (x₀, t₀)
      (half_pos hε))).and (((hdt_lim.comp hN_mono.tendsto_atTop).eventually
      (Metric.ball_mem_nhds 0 (half_pos hε))).and hξ_mem)).mono fun k ⟨hqk, hdtk, hξk⟩ ↦ ?_)
    rw [Prod.dist_eq, max_lt_iff] at hqk ⊢
    rw [Real.dist_eq, abs_lt] at hdtk
    have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hqk.2)
    dsimp only [Function.comp_apply] at hdtk
    refine ⟨hqk.1.trans (half_lt_self hε), ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hξk.1], by linarith [hξk.2]⟩
  have hdt_lim_k : Tendsto (fun k ↦ deriv (fun τ ↦ ψ (qSeq k).1 τ) (ξSeq k)) atTop
      (𝓝 (derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 T) t₀)) := by
    have hd : DifferentiableAt ℝ (fun τ ↦ ψ x₀ τ) t₀ :=
      (hψ_cd.comp ((contDiff_const (c := x₀)).prodMk contDiff_id)).differentiable (by norm_num) t₀
    have hdt_eq : derivWithin (fun s ↦ ψ x₀ s) (Set.Ioc 0 T) t₀ =
        deriv (fun τ ↦ ψ x₀ τ) t₀ :=
      hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T t₀ ht₀)
    rw [← hψ_deriv.1, hdt_eq]
    exact (hψ_t_cont.tendsto (x₀, t₀)).comp hξ_tend
  have hG_lim_k : Tendsto (fun k ↦
      GN (NSeq k) (ψ ((qSeq k).1 - dx (NSeq k)) ((qSeq k).2 - dt (NSeq k)) + MSeq k)
        (ψ (qSeq k).1 ((qSeq k).2 - dt (NSeq k)) + MSeq k)
        (ψ ((qSeq k).1 + dx (NSeq k)) ((qSeq k).2 - dt (NSeq k)) + MSeq k)) atTop
      (𝓝 (G (deriv (fun y ↦ φ y t₀) x₀) (deriv (deriv (fun y ↦ φ y t₀)) x₀))) := by
    rw [← hψ_deriv.2.1, ← hψ_deriv.2.2]
    have hts : Tendsto (fun k ↦ (qSeq k).2 - dt (NSeq k)) atTop (𝓝 t₀) := by
      simpa using (continuous_snd.continuousAt.tendsto.comp hqSeq_tend).sub
        (hdt_lim.comp hN_mono.tendsto_atTop)
    exact (hcons ψ hψ_cd ⟨Cψ, hCψ⟩ x₀ t₀ ht₀).comp (hN_mono.tendsto_atTop.prodMk
      ((continuous_fst.continuousAt.tendsto.comp hqSeq_tend).prodMk (hts.prodMk hM_tend)))
  exact le_of_tendsto_of_tendsto ((hdt_lim_k.congr' (hξ_eq.mono fun _ hk ↦ hk.symm)).add hG_lim_k)
    (hdt_lim.comp hN_mono.tendsto_atTop) hev_ineq

private lemma dualFD1D_hypotheses {G : ℝ → ℝ → ℝ} {v₀ : ℝ → ℝ} {T M r_m : ℝ}
    {dt dx : ℕ → ℝ} {GN : ℕ → ℝ → ℝ → ℝ → ℝ} (hyps : FDSchemeHypotheses G v₀ T M r_m dt dx GN) :
    FDSchemeHypotheses (dualOp1D G) (fun y ↦ -v₀ y) T M r_m dt dx (fun N ↦ dualFD1D (GN N)) := by
  rcases hyps with ⟨hdt_pos, hdx_pos, hdt_lim, hdx_lim, hstab, hmono, hinc, hcons⟩
  refine ⟨hdt_pos, hdx_pos, hdt_lim, hdx_lim,
    hstab.mono fun N hN x t ht ↦ by simpa only [fdScheme1D_dualFD1D, abs_neg] using hN x t ht,
    hmono.mono fun N hN a b c a' b' c' h1 h2 h3 h4 hab hbc hca ↦ ?_,
    hinc.mono fun N hN x t ht ↦ ?_, fun φ hφ_cd ⟨C, hC⟩ x t ht ↦ ?_⟩
  · have hle := hN (-a') (-b') (-c') (-a) (-b) (-c)
      (by rwa [neg_sub_neg, abs_sub_comm]) (by rwa [neg_sub_neg, abs_sub_comm])
      (by rwa [neg_sub_neg, abs_sub_comm]) (by rwa [neg_sub_neg, abs_sub_comm])
      (neg_le_neg hab) (neg_le_neg hbc) (neg_le_neg hca)
    simp only [fdStep1D_apply, dualFD1D_apply] at hle ⊢; linarith
  · rw [fdScheme1D_dualFD1D, fdScheme1D_dualFD1D, neg_sub_neg, abs_sub_comm]; exact hN x t ht
  · have hcons' := (hcons (fun x t ↦ -φ x t) hφ_cd.neg ⟨C, fun y s ↦ by simpa using hC y s⟩
      x t ht).neg
    have hneg : Tendsto (fun q : ℕ × ℝ × ℝ × ℝ ↦ -q.2.2.2)
        (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_snd.snd.snd.neg :
        Tendsto (fun q : ℕ × ℝ × ℝ × ℝ ↦ -q.2.2.2)
          (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))))
    have hmap : Tendsto (fun q : ℕ × ℝ × ℝ × ℝ ↦ (q.1, q.2.1, q.2.2.1, -q.2.2.2))
        (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 0) (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 0) :=
      tendsto_fst.prodMk (tendsto_snd.fst.prodMk (tendsto_snd.snd.fst.prodMk hneg))
    have hd1 : deriv (fun z ↦ -φ z t) x = -deriv (fun z ↦ φ z t) x := deriv.neg
    have hd2 : deriv (deriv (fun z ↦ -φ z t)) x = -deriv (deriv (fun z ↦ φ z t)) x := by
      change deriv (fun y ↦ deriv (fun z ↦ -φ z t) y) x =
        -deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x
      rw [show (fun y ↦ deriv (fun z ↦ -φ z t) y) = fun y ↦ -deriv (fun z ↦ φ z t) y from
        funext fun _ ↦ deriv.neg]
      exact deriv.neg
    rw [hd1, hd2] at hcons'; rw [dualOp1D_apply]
    exact (hcons'.comp hmap).congr fun q ↦ by
      simp only [Function.comp_apply, dualFD1D_apply, neg_add]

/-- The negated Barles--Souganidis lower half-relaxed limit `-lowerHalfLim1D` of a stable,
locally monotone, consistent explicit scheme with bounded discrete spatial increments is a
`SmoothBoundedSubsol1D` for `dualOp1D G`. -/
theorem lowerHalfLim1D_smoothBoundedSupersol1D {G : ℝ → ℝ → ℝ} {v₀ : ℝ → ℝ} {T M r_m : ℝ}
    (hr_m : 0 < r_m)
    {dt dx : ℕ → ℝ} {GN : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hdt_pos : ∀ᶠ N in atTop, 0 < dt N) (hdx_pos : ∀ᶠ N in atTop, 0 < dx N)
    (hdt_lim : Tendsto dt atTop (𝓝 0)) (hdx_lim : Tendsto dx atTop (𝓝 0))
    (hstab : ∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |fdScheme1D (dt N) (dx N) (GN N) v₀ x t| ≤ M)
    (hmono : ∀ᶠ N in atTop, ∀ a b c a' b' c' : ℝ,
      |b - a| ≤ r_m → |c - b| ≤ r_m → |b' - a'| ≤ r_m → |c' - b'| ≤ r_m →
      a ≤ a' → b ≤ b' → c ≤ c' →
        fdStep1D (dt N) (GN N) a b c ≤ fdStep1D (dt N) (GN N) a' b' c')
    (hinc : ∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |fdScheme1D (dt N) (dx N) (GN N) v₀ (x + dx N) t -
        fdScheme1D (dt N) (dx N) (GN N) v₀ x t| ≤ r_m)
    (hcons : ∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry φ) → (∃ C : ℝ, ∀ x t, |φ x t| ≤ C) →
      ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T, Tendsto (fun q : ℕ × ℝ × ℝ × ℝ ↦
        GN q.1 (φ (q.2.1 - dx q.1) q.2.2.1 + q.2.2.2) (φ q.2.1 q.2.2.1 + q.2.2.2)
          (φ (q.2.1 + dx q.1) q.2.2.1 + q.2.2.2))
        (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 0)
        (𝓝 (G (deriv (fun z ↦ φ z t) x) (deriv (deriv (fun z ↦ φ z t)) x)))) :
    SmoothBoundedSubsol1D
      (fun x t ↦ -lowerHalfLim1D (fun N x t ↦ fdScheme1D (dt N) (dx N) (GN N) v₀ x t) T x t)
      (dualOp1D G) T := by
  obtain ⟨hdt', hdx', hdtl', hdxl', hs', hm', hi', hc'⟩ :=
    dualFD1D_hypotheses ⟨hdt_pos, hdx_pos, hdt_lim, hdx_lim, hstab, hmono, hinc, hcons⟩
  have hsub := upperHalfLim1D_smoothBoundedSubsol1D hr_m hdt' hdx' hdtl' hdxl' hs' hm' hi' hc'
  simpa only [lowerHalfLim1D_apply, neg_neg, fdScheme1D_dualFD1D] using hsub

private lemma lowerHalfLim1D_init_unif {G : ℝ → ℝ → ℝ} {v₀ : ℝ → ℝ} {T M M₀ r_m : ℝ}
    (hT : 0 < T) (hr_m : 0 < r_m) (hG_cont : Continuous (Function.uncurry G))
    (hv₀_uc : UniformContinuous v₀) (hv₀_bd : ∀ x, |v₀ x| ≤ M₀)
    {dt dx : ℕ → ℝ} {GN : ℕ → ℝ → ℝ → ℝ → ℝ} (hyps : FDSchemeHypotheses G v₀ T M r_m dt dx GN) :
    ∀ δ > 0, ∃ s₀ > 0, ∀ x₀ y s, s ∈ Set.Icc 0 T → |y - x₀| < s₀ → s < s₀ →
      v₀ x₀ - δ ≤ lowerHalfLim1D (fun N x t ↦ fdScheme1D (dt N) (dx N) (GN N) v₀ x t) T y s := by
  have hup := upperHalfLim1D_init_unif hT hr_m (continuous_dualOp1D hG_cont) hv₀_uc.neg
    (fun x ↦ by simpa using hv₀_bd x) (dualFD1D_hypotheses hyps)
  intro δ hδ; obtain ⟨s₀, hs₀, hle⟩ := hup δ hδ; refine ⟨s₀, hs₀, fun x₀ y s hs hyx hs_lt ↦ ?_⟩
  have h1 := hle x₀ y s hs hyx hs_lt; simp only [fdScheme1D_dualFD1D] at h1
  linarith [lowerHalfLim1D_apply (fun N x t ↦ fdScheme1D (dt N) (dx N) (GN N) v₀ x t) T y s]

/-- **Repaired one-dimensional Barles--Souganidis convergence theorem**: if `v` is the bounded
uniformly continuous viscosity solution of `v_t + G(v_x, v_{xx}) = 0` with initial datum `v₀`,
and the explicit finite-difference scheme `fdScheme1D` is uniformly stable, locally monotone with
bounded discrete spatial increments, and consistent (including additive constant shifts), then
`fdScheme1D (dt N) (dx N) (GN N) v₀` converges locally uniformly to `v` on `ℝ × [0, T]`. -/
theorem barles_souganidis_1D {G : ℝ → ℝ → ℝ} {v₀ : ℝ → ℝ} {v : ℝ → ℝ → ℝ} {T M r_m : ℝ}
    (hT : 0 < T) (hr_m : 0 < r_m)
    (hG_deg : IsDegenerateElliptic1D G) (hG_cont : Continuous (Function.uncurry G))
    (hv_sol : IsParabolicViscositySol1D v G v₀ T)
    (hv_uc : UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_bd : ∃ Mv : ℝ, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |v x t| ≤ Mv)
    {dt dx : ℕ → ℝ} {GN : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hdt_pos : ∀ᶠ N in atTop, 0 < dt N) (hdx_pos : ∀ᶠ N in atTop, 0 < dx N)
    (hdt_lim : Tendsto dt atTop (𝓝 0)) (hdx_lim : Tendsto dx atTop (𝓝 0))
    (hstab : ∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |fdScheme1D (dt N) (dx N) (GN N) v₀ x t| ≤ M)
    (hmono : ∀ᶠ N in atTop, ∀ a b c a' b' c' : ℝ,
      |b - a| ≤ r_m → |c - b| ≤ r_m → |b' - a'| ≤ r_m → |c' - b'| ≤ r_m →
      a ≤ a' → b ≤ b' → c ≤ c' →
        fdStep1D (dt N) (GN N) a b c ≤ fdStep1D (dt N) (GN N) a' b' c')
    (hinc : ∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |fdScheme1D (dt N) (dx N) (GN N) v₀ (x + dx N) t -
        fdScheme1D (dt N) (dx N) (GN N) v₀ x t| ≤ r_m)
    (hcons : ∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry φ) → (∃ C : ℝ, ∀ x t, |φ x t| ≤ C) →
      ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T, Tendsto (fun q : ℕ × ℝ × ℝ × ℝ ↦
        GN q.1 (φ (q.2.1 - dx q.1) q.2.2.1 + q.2.2.2) (φ q.2.1 q.2.2.1 + q.2.2.2)
          (φ (q.2.1 + dx q.1) q.2.2.1 + q.2.2.2))
        (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 0)
        (𝓝 (G (deriv (fun z ↦ φ z t) x) (deriv (deriv (fun z ↦ φ z t)) x)))) :
    TendstoLocallyUniformlyOn (fun N (q : ℝ × ℝ) ↦ fdScheme1D (dt N) (dx N) (GN N) v₀ q.1 q.2)
      (Function.uncurry v) atTop (Set.univ ×ˢ Set.Icc 0 T) := by
  let vN : ℕ → ℝ → ℝ → ℝ := fun N x t ↦ fdScheme1D (dt N) (dx N) (GN N) v₀ x t
  let u := upperHalfLim1D vN T; let w := lowerHalfLim1D vN T; obtain ⟨Mv, hMv⟩ := hv_bd
  have hv0 := eq_initial_of_isParabolicViscositySol1D hT.le hv_sol hv_uc.continuousOn
  have hv₀_uc : UniformContinuous v₀ := Metric.uniformContinuous_iff.mpr fun ε hε ↦ by
    obtain ⟨r, hr, hvr⟩ := Metric.uniformContinuousOn_iff.mp hv_uc ε hε
    exact ⟨r, hr, fun {x y} hxy ↦ by
      rw [← hv0 x, ← hv0 y]; exact hvr (x, 0) ⟨trivial, Set.left_mem_Icc.mpr hT.le⟩
        (y, 0) ⟨trivial, Set.left_mem_Icc.mpr hT.le⟩ (by simpa [Prod.dist_eq, dist_self] using hxy)⟩
  have hv₀_bd : ∀ x, |v₀ x| ≤ Mv := fun x ↦ by
    rw [← hv0 x]; exact hMv x 0 (Set.left_mem_Icc.mpr hT.le)
  have hyps : FDSchemeHypotheses G v₀ T M r_m dt dx GN :=
    ⟨hdt_pos, hdx_pos, hdt_lim, hdx_lim, hstab, hmono, hinc, hcons⟩
  have hup_init := upperHalfLim1D_init_unif hT hr_m hG_cont hv₀_uc hv₀_bd hyps
  have hlo_init := lowerHalfLim1D_init_unif hT hr_m hG_cont hv₀_uc hv₀_bd hyps
  have hv_sol' := isParabolicViscositySol1D_iff.mp hv_sol
  have hup_le_v : ∀ x, ∀ t ∈ Set.Ioc 0 T, u x t ≤ v x t := by
    refine parabolic_comparison_1D_core hT hG_deg hG_cont
      (upperHalfLim1D_smoothBoundedSubsol1D hr_m hdt_pos hdx_pos hdt_lim hdx_lim
        hstab hmono hinc hcons)
      (smoothBoundedSubsol1D_of_subsol (isParabolicViscositySupersol1D_iff_neg.mp hv_sol'.2.1))
      ((uscOn_upperHalfLim1D hstab).mono (Set.prod_mono_right Set.Ioc_subset_Icc_self))
      ((hv_uc.continuousOn.mono
        (Set.prod_mono_right Set.Ioc_subset_Icc_self)).lowerSemicontinuousOn)
      ⟨max M Mv, fun x t ht ↦ ⟨(abs_upperHalfLim1D_le ⟨ht.1.le, ht.2⟩ hstab).trans
        (le_max_left _ _), (hMv x t ⟨ht.1.le, ht.2⟩).trans (le_max_right _ _)⟩⟩ fun δ hδ ↦ ?_
    obtain ⟨s₁, hs₁, h1⟩ := hup_init (δ / 2) (half_pos hδ)
    obtain ⟨s₂, hs₂, h2⟩ := Metric.uniformContinuousOn_iff.mp hv_uc (δ / 2) (half_pos hδ)
    refine ⟨min s₁ s₂, lt_min hs₁ hs₂, fun x y t s ht hs hxy htr hsr ↦ ?_⟩
    have hu1 : u x t ≤ v₀ x + δ / 2 :=
      h1 x x t ⟨ht.1.le, ht.2⟩ (by simp [hs₁]) (htr.trans_le (min_le_left _ _))
    have hv1 := h2 (y, s) ⟨trivial, hs.1.le, hs.2⟩ (x, 0) ⟨trivial, Set.left_mem_Icc.mpr hT.le⟩
      (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs.1, abs_sub_comm]
          exact max_lt (hxy.trans_le (min_le_right _ _)) (hsr.trans_le (min_le_right _ _)))
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      hv0 x, Real.dist_eq, abs_lt] at hv1; linarith
  have hv_le_lo : ∀ x, ∀ t ∈ Set.Ioc 0 T, v x t ≤ w x t := by
    refine parabolic_comparison_1D_core hT hG_deg hG_cont
      (smoothBoundedSubsol1D_of_subsol hv_sol'.1)
      (lowerHalfLim1D_smoothBoundedSupersol1D hr_m hdt_pos hdx_pos hdt_lim hdx_lim
        hstab hmono hinc hcons)
      ((hv_uc.continuousOn.mono
        (Set.prod_mono_right Set.Ioc_subset_Icc_self)).upperSemicontinuousOn)
      ((lscOn_lowerHalfLim1D hstab).mono (Set.prod_mono_right Set.Ioc_subset_Icc_self))
      ⟨max M Mv, fun x t ht ↦ ⟨(hMv x t ⟨ht.1.le, ht.2⟩).trans (le_max_right _ _),
        (abs_lowerHalfLim1D_le ⟨ht.1.le, ht.2⟩ hstab).trans (le_max_left _ _)⟩⟩ fun δ hδ ↦ ?_
    obtain ⟨s₁, hs₁, h1⟩ := hlo_init (δ / 2) (half_pos hδ)
    obtain ⟨s₂, hs₂, h2⟩ := Metric.uniformContinuousOn_iff.mp hv_uc (δ / 2) (half_pos hδ)
    refine ⟨min s₁ s₂, lt_min hs₁ hs₂, fun x y t s ht hs hxy htr hsr ↦ ?_⟩
    have hw1 : v₀ x - δ / 2 ≤ w y s := h1 x y s ⟨hs.1.le, hs.2⟩
      (by rw [abs_sub_comm]; exact hxy.trans_le (min_le_left _ _)) (hsr.trans_le (min_le_left _ _))
    have hv1 := h2 (x, t) ⟨trivial, ht.1.le, ht.2⟩ (x, 0) ⟨trivial, Set.left_mem_Icc.mpr hT.le⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos ht.1]
          exact max_lt hs₂ (htr.trans_le (min_le_right _ _)))
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      hv0 x, Real.dist_eq, abs_lt] at hv1; linarith
  have hv_le0 : ∀ x, v₀ x ≤ w x 0 := fun x ↦ le_of_forall_pos_le_add fun δ hδ ↦ by
    obtain ⟨s₀, hs₀, h1⟩ := hlo_init δ hδ
    linarith [h1 x x 0 (Set.left_mem_Icc.mpr hT.le) (by simpa using hs₀) hs₀]
  have hup_eq : ∀ x, ∀ t ∈ Set.Icc 0 T, u x t = v x t := fun x t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · have hu_le : u x 0 ≤ v₀ x := le_of_forall_pos_le_add fun δ hδ ↦ by
        obtain ⟨s₀, hs₀, h1⟩ := hup_init δ hδ
        exact h1 x x 0 (Set.left_mem_Icc.mpr hT.le) (by simpa using hs₀) hs₀
      rw [hv0 x]
      exact le_antisymm hu_le ((hv_le0 x).trans (lowerHalfLim1D_le_upperHalfLim1D ht hstab))
    · exact le_antisymm (hup_le_v x t ⟨htpos, ht.2⟩)
        ((hv_le_lo x t ⟨htpos, ht.2⟩).trans (lowerHalfLim1D_le_upperHalfLim1D ht hstab))
  have hlo_eq : ∀ x, ∀ t ∈ Set.Icc 0 T, w x t = v x t := fun x t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · rw [hv0 x]; exact le_antisymm ((lowerHalfLim1D_le_upperHalfLim1D ht hstab).trans
        (by rw [← hv0 x]; exact (hup_eq x 0 ht).le)) (hv_le0 x)
    · exact le_antisymm ((lowerHalfLim1D_le_upperHalfLim1D ht hstab).trans
        (hup_le_v x t ⟨htpos, ht.2⟩)) (hv_le_lo x t ⟨htpos, ht.2⟩)
  exact tendstoLocallyUniformlyOn_of_upperHalfLim1D_eq_lowerHalfLim1D hstab hv_uc.continuousOn
    hup_eq hlo_eq

/-- Shift-equivariant specialization of `TauCeti.PDE.barles_souganidis_1D`: when
`GN N (a + d) (b + d) (c + d) = GN N a b c` eventually, consistency without additive constant
shifts suffices for locally uniform convergence. -/
theorem barles_souganidis_1D_of_shift_equivariant {G : ℝ → ℝ → ℝ} {v₀ : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    {T M r_m : ℝ} (hT : 0 < T) (hr_m : 0 < r_m)
    (hG_deg : IsDegenerateElliptic1D G) (hG_cont : Continuous (Function.uncurry G))
    (hv_sol : IsParabolicViscositySol1D v G v₀ T)
    (hv_uc : UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hv_bd : ∃ Mv : ℝ, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |v x t| ≤ Mv)
    {dt dx : ℕ → ℝ} {GN : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hdt_pos : ∀ᶠ N in atTop, 0 < dt N) (hdx_pos : ∀ᶠ N in atTop, 0 < dx N)
    (hdt_lim : Tendsto dt atTop (𝓝 0)) (hdx_lim : Tendsto dx atTop (𝓝 0))
    (hstab : ∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |fdScheme1D (dt N) (dx N) (GN N) v₀ x t| ≤ M)
    (hmono : ∀ᶠ N in atTop, ∀ a b c a' b' c' : ℝ,
      |b - a| ≤ r_m → |c - b| ≤ r_m → |b' - a'| ≤ r_m → |c' - b'| ≤ r_m →
      a ≤ a' → b ≤ b' → c ≤ c' →
        fdStep1D (dt N) (GN N) a b c ≤ fdStep1D (dt N) (GN N) a' b' c')
    (hinc : ∀ᶠ N in atTop, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |fdScheme1D (dt N) (dx N) (GN N) v₀ (x + dx N) t -
        fdScheme1D (dt N) (dx N) (GN N) v₀ x t| ≤ r_m)
    (hshift : ∀ᶠ N in atTop, ∀ a b c d : ℝ, GN N (a + d) (b + d) (c + d) = GN N a b c)
    (hcons₀ : ∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry φ) →
      (∃ C : ℝ, ∀ x t, |φ x t| ≤ C) → ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 T, Tendsto (fun q : ℕ × ℝ × ℝ ↦
        GN q.1 (φ (q.2.1 - dx q.1) q.2.2) (φ q.2.1 q.2.2) (φ (q.2.1 + dx q.1) q.2.2))
        (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t)
        (𝓝 (G (deriv (fun z ↦ φ z t) x) (deriv (deriv (fun z ↦ φ z t)) x)))) :
    TendstoLocallyUniformlyOn (fun N (q : ℝ × ℝ) ↦ fdScheme1D (dt N) (dx N) (GN N) v₀ q.1 q.2)
      (Function.uncurry v) atTop (Set.univ ×ˢ Set.Icc 0 T) := by
  refine barles_souganidis_1D hT hr_m hG_deg hG_cont hv_sol hv_uc hv_bd
    hdt_pos hdx_pos hdt_lim hdx_lim hstab hmono hinc fun φ hφ_cd hφ_bd x t ht ↦ ?_
  refine ((hcons₀ φ hφ_cd hφ_bd x t ht).comp (tendsto_fst.prodMk
    (tendsto_snd.fst.prodMk tendsto_snd.snd.fst))).congr'
      ((tendsto_fst.eventually hshift).mono fun q hq ↦ (hq _ _ _ _).symm)

private lemma isParabolicViscositySubsol1D_const_time_zero (f : ℝ → ℝ) :
    IsParabolicViscositySubsol1D (fun x _ ↦ f x) (fun _ _ ↦ 0) 1 := by
  rw [isParabolicViscositySubsol1D_iff]; intro φ hφ x₀ t₀ ht₀ hmax
  have hφt := (isParabolicTestFun1D_iff.mp hφ).2.2.1 x₀ t₀ ht₀
  have hle_slope : ∀ᶠ s in 𝓝[<] t₀, slope (fun u ↦ φ x₀ u) t₀ s ≤ 0 := by
    obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmax)
    refine Filter.mem_of_superset (Ioo_mem_nhdsLT (max_lt ht₀.1 (sub_lt_self t₀ hr))) fun s hs ↦ ?_
    have hdist : dist (x₀, s) (x₀, t₀) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [dist_self] using hr, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
      linarith [le_max_right 0 (t₀ - r), hs.1]
    have hle := hloc hdist ⟨trivial, (le_max_left 0 _).trans_lt hs.1, hs.2.le.trans ht₀.2⟩
    change f x₀ - φ x₀ s ≤ f x₀ - φ x₀ t₀ at hle
    change slope (fun u ↦ φ x₀ u) t₀ s ≤ 0
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (by linarith) (sub_neg.mpr hs.2).le
  have hsub_tend : Tendsto (slope (fun u ↦ φ x₀ u) t₀) (𝓝[<] t₀)
      (𝓝 (derivWithin (fun s ↦ φ x₀ s) (Set.Ioc 0 1) t₀)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hφt.hasDerivWithinAt).mono_left (nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀.1)
        fun _ hs ↦ ⟨⟨hs.1, hs.2.le.trans ht₀.2⟩, hs.2.ne⟩))
  linarith [le_of_tendsto hsub_tend hle_slope]

private lemma erratum1_counterexample_cons
    (dt dx : ℕ → ℝ) (hdt : ∀ N, dt N = 1 / ((N : ℝ) + 1)) (hdx : ∀ N, dx N = 1 / ((N : ℝ) + 1))
    (GN : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hGN : ∀ N a b c,
      GN N a b c = ((b - 1 / 2) / dt N) * min 1 ((a - 2 * b + c) ^ 4 / (dx N) ^ 6)) :
    ∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry φ) → (∃ C : ℝ, ∀ x t, |φ x t| ≤ C) →
      ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 1, Tendsto (fun q : ℕ × ℝ × ℝ × ℝ ↦
        GN q.1 (φ (q.2.1 - dx q.1) q.2.2.1 + q.2.2.2) (φ q.2.1 q.2.2.1 + q.2.2.2)
          (φ (q.2.1 + dx q.1) q.2.2.1 + q.2.2.2))
        (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 0) (𝓝 0) := by
  intro φ hφ_cd ⟨C, hC⟩ x t _
  have hd2_cont : Continuous (fun q : ℝ × ℝ ↦ deriv (deriv (fun z ↦ φ z q.2)) q.1) := by
    have hf2 : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry φ))) :=
      (hφ_cd.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    have hfn : (fun q : ℝ × ℝ ↦ deriv (deriv (fun z ↦ φ z q.2)) q.1) =
        fun q ↦ fderiv ℝ (fderiv ℝ (Function.uncurry φ)) q (1, 0) (1, 0) := funext fun ⟨x', t'⟩ ↦ by
      have h1 : ∀ y, deriv (fun z ↦ φ z t') y = fderiv ℝ (Function.uncurry φ) (y, t') (1, 0) :=
        fun y ↦ (by simpa [Function.comp_def] using
          ((hφ_cd.differentiable (by norm_num) (y, t')).hasFDerivAt.comp y
            ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t' y))).hasDerivAt :
          HasDerivAt (fun z ↦ φ z t') (fderiv ℝ (Function.uncurry φ) (y, t') (1, 0)) y).deriv
      change deriv (fun y ↦ deriv (fun z ↦ φ z t') y) x' = _; rw [funext h1]
      have hd := (by simpa [Function.comp_def] using
        (((hφ_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (x', t')).hasFDerivAt.comp
          x' ((hasFDerivAt_id x').prodMk (hasFDerivAt_const t' x'))).hasDerivAt :
        HasDerivAt (fun y ↦ fderiv ℝ (Function.uncurry φ) (y, t'))
          (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x', t') (1, 0)) x')
      simpa using (hd.clm_apply (hasDerivAt_const x' (1, 0))).deriv
    rw [hfn]; exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ (1, 0)).continuous.comp hf2))
  let Kbox : Set (ℝ × ℝ) := Set.Icc (x - 2) (x + 2) ×ˢ Set.Icc (t - 1) (t + 1)
  obtain ⟨M₂0, hM₂0⟩ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact Kbox).exists_bound_of_continuousOn
      hd2_cont.continuousOn
  set M₂ := max M₂0 0; have hM₂ : 0 ≤ M₂ := le_max_right _ _
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hbound : ∀ y s : ℝ, ∀ N : ℕ, |y - x| < 1 → |s - t| < 1 →
      |(φ (y - dx N) s + 0) - 2 * (φ y s + 0) + (φ (y + dx N) s + 0)| ≤ 2 * M₂ * (dx N) ^ 2 := by
    intro y s N hyx hst
    have hdx_pos : 0 < dx N := by rw [hdx]; positivity
    have hdx_le1 : dx N ≤ 1 := by rw [hdx, div_le_one (by positivity)]; linarith
    have hcd : ContDiff ℝ 2 (fun z ↦ φ z s) := hφ_cd.comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨ξ₁, hξ₁, h1⟩ := exists_hasDerivAt_eq_slope (fun z ↦ φ z s)
      (fun z ↦ deriv (fun w ↦ φ w s) z) (lt_add_of_pos_right y hdx_pos)
      hcd.continuous.continuousOn (fun z _ ↦ (hcd.differentiable (by norm_num) z).hasDerivAt)
    obtain ⟨ξ₂, hξ₂, h2⟩ := exists_hasDerivAt_eq_slope (fun z ↦ φ z s)
      (fun z ↦ deriv (fun w ↦ φ w s) z) (sub_lt_self y hdx_pos)
      hcd.continuous.continuousOn (fun z _ ↦ (hcd.differentiable (by norm_num) z).hasDerivAt)
    have hdiff_d := (convex_Icc (x - 2) (x + 2)).norm_image_sub_le_of_norm_deriv_le (C := M₂)
      (fun z _ ↦ ((hcd.deriv' (n := 1)).differentiable one_ne_zero z))
      (fun z hz ↦ (hM₂0 (z, s) ⟨hz,
        by rcases abs_lt.mp hst with ⟨_, _⟩; constructor <;> linarith⟩).trans (le_max_left _ _))
      (show ξ₂ ∈ Set.Icc (x - 2) (x + 2) from
        by rcases abs_lt.mp hyx with ⟨_, _⟩; constructor <;> linarith [hξ₂.1, hξ₂.2])
      (show ξ₁ ∈ Set.Icc (x - 2) (x + 2) from
        by rcases abs_lt.mp hyx with ⟨_, _⟩; constructor <;> linarith [hξ₁.1, hξ₁.2])
    have h_eq : (φ (y - dx N) s + 0) - 2 * (φ y s + 0) + (φ (y + dx N) s + 0) =
        dx N * (deriv (fun w ↦ φ w s) ξ₁ - deriv (fun w ↦ φ w s) ξ₂) := by
      have h1' : φ (y + dx N) s - φ y s = dx N * deriv (fun w ↦ φ w s) ξ₁ := by
        rw [h1, add_sub_cancel_left]; field_simp [hdx_pos.ne']
      have h2' : φ y s - φ (y - dx N) s = dx N * deriv (fun w ↦ φ w s) ξ₂ := by
        rw [h2, sub_sub_cancel]; field_simp [hdx_pos.ne']
      linarith
    rw [h_eq, abs_mul, abs_of_pos hdx_pos]
    have hξ_dist : |ξ₁ - ξ₂| ≤ 2 * dx N :=
      abs_le.mpr ⟨by linarith [hξ₁.1, hξ₂.2], by linarith [hξ₁.2, hξ₂.1]⟩
    calc dx N * |deriv (fun w ↦ φ w s) ξ₁ - deriv (fun w ↦ φ w s) ξ₂|
        ≤ dx N * (M₂ * |ξ₁ - ξ₂|) := mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using hdiff_d) hdx_pos.le
      _ ≤ dx N * (M₂ * (2 * dx N)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hξ_dist hM₂) hdx_pos.le
      _ = 2 * M₂ * (dx N) ^ 2 := by ring
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((C + 2) * (2 * M₂) ^ 4 / ε)
  have hev : ∀ᶠ q : ℕ × ℝ × ℝ × ℝ in atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 (0 : ℝ),
      N₀ ≤ q.1 ∧ |q.2.1 - x| < 1 ∧ |q.2.2.1 - t| < 1 ∧ |q.2.2.2| < 1 :=
    (tendsto_fst.eventually (eventually_ge_atTop N₀)).and
      (((tendsto_snd.fst.eventually (Metric.ball_mem_nhds x zero_lt_one)).mono fun _ h ↦ by
          simpa [Real.dist_eq] using h).and
      (((tendsto_snd.snd.fst.eventually (Metric.ball_mem_nhds t zero_lt_one)).mono fun _ h ↦ by
          simpa [Real.dist_eq] using h).and
      ((tendsto_snd.snd.snd.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)).mono fun _ h ↦ by
          simpa [Real.dist_eq] using h)))
  refine hev.mono ?_; rintro ⟨N, y, s, δ⟩ ⟨hN, hy, hs, hδ⟩
  rw [Real.dist_eq, sub_zero, hGN, abs_mul]
  have hdtN : 0 < dt N := by rw [hdt]; positivity
  have hdxN : 0 < dx N := by rw [hdx]; positivity
  have hb : |φ y s + δ - 1 / 2| ≤ C + 2 := by
    have := abs_le.mp (hC y s); have := abs_lt.mp hδ; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmin_le : |min 1 ((φ (y - dx N) s + δ - 2 * (φ y s + δ) + (φ (y + dx N) s + δ)) ^ 4 /
      (dx N) ^ 6)| ≤ (2 * M₂) ^ 4 * (dx N) ^ 2 := by
    have heq : (φ (y - dx N) s + δ - 2 * (φ y s + δ) + (φ (y + dx N) s + δ)) =
        (φ (y - dx N) s + 0) - 2 * (φ y s + 0) + (φ (y + dx N) s + 0) := by ring
    have h4 : (φ (y - dx N) s + δ - 2 * (φ y s + δ) + (φ (y + dx N) s + δ)) ^ 4 ≤
        (2 * M₂ * (dx N) ^ 2) ^ 4 := by
      rw [← Even.pow_abs (by decide : Even 4)]
      exact pow_le_pow_left₀ (abs_nonneg _) (heq ▸ hbound y s N hy hs) 4
    have hpow : (φ (y - dx N) s + δ - 2 * (φ y s + δ) + (φ (y + dx N) s + δ)) ^ 4 / (dx N) ^ 6 ≤
        (2 * M₂) ^ 4 * (dx N) ^ 2 := by
      rw [div_le_iff₀ (pow_pos hdxN 6)]; exact h4.trans_eq (by ring)
    rw [abs_of_nonneg (le_min zero_le_one (by positivity))]; exact (min_le_right _ _).trans hpow
  have hdiv : (C + 2) / dt N * ((2 * M₂) ^ 4 * (dx N) ^ 2) < ε := by
    rw [hdt N, hdx N]; have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [show (C + 2) / (1 / ((N : ℝ) + 1)) * ((2 * M₂) ^ 4 * (1 / ((N : ℝ) + 1)) ^ 2) =
        (C + 2) * (2 * M₂) ^ 4 / ((N : ℝ) + 1) by field_simp [hN1.ne'], div_lt_iff₀ hN1]
    have h1 : (C + 2) * (2 * M₂) ^ 4 / ε < (N : ℝ) + 1 :=
      hN₀.trans_le (by exact_mod_cast le_trans hN (Nat.le_succ _))
    linarith [(div_lt_iff₀ hε).mp h1]
  calc |(φ y s + δ - 1 / 2) / dt N| *
      |min 1 ((φ (y - dx N) s + δ - 2 * (φ y s + δ) + (φ (y + dx N) s + δ)) ^ 4 / (dx N) ^ 6)|
      ≤ ((C + 2) / dt N) * ((2 * M₂) ^ 4 * (dx N) ^ 2) := by
        rw [abs_div, abs_of_pos hdtN]
        exact mul_le_mul (div_le_div_of_nonneg_right hb hdtN.le) hmin_le (abs_nonneg _)
          (by positivity)
    _ < ε := hdiv

/-- **Erratum 1 sharpness counterexample**: monotonicity restricted to the singleton family
`{v₀}` holds vacuously for a bounded, consistent explicit scheme that fails to converge to the
unique bounded uniformly continuous viscosity solution. -/
theorem exists_erratum1_singleton_monotonicity_counterexample :
    ∃ (G : ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
      (dt dx : ℕ → ℝ) (GN : ℕ → ℝ → ℝ → ℝ → ℝ),
      IsDegenerateElliptic1D G ∧ Continuous (Function.uncurry G) ∧ UniformContinuous v₀ ∧
      (∀ x : ℝ, |v₀ x| ≤ 1) ∧ IsParabolicViscositySol1D v G v₀ 1 ∧
      UniformContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 1) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 1, |v x t| ≤ 1) ∧ (∀ N : ℕ, 0 < dt N ∧ 0 < dx N) ∧
      Tendsto dt atTop (𝓝 0) ∧ Tendsto dx atTop (𝓝 0) ∧
      (∀ N : ℕ, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 1, |fdScheme1D (dt N) (dx N) (GN N) v₀ x t| ≤ 1) ∧
      (∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry φ) →
        (∃ C : ℝ, ∀ x t, |φ x t| ≤ C) → ∀ x : ℝ, ∀ t ∈ Set.Ioc 0 1,
          Tendsto (fun q : ℕ × ℝ × ℝ × ℝ ↦
            GN q.1 (φ (q.2.1 - dx q.1) q.2.2.1 + q.2.2.2) (φ q.2.1 q.2.2.1 + q.2.2.2)
              (φ (q.2.1 + dx q.1) q.2.2.1 + q.2.2.2))
            (atTop ×ˢ 𝓝 x ×ˢ 𝓝 t ×ˢ 𝓝 0)
            (𝓝 (G (deriv (fun z ↦ φ z t) x) (deriv (deriv (fun z ↦ φ z t)) x)))) ∧
      (∀ N : ℕ, ∀ u₀ ∈ ({v₀} : Set (ℝ → ℝ)), ∀ w₀ ∈ ({v₀} : Set (ℝ → ℝ)),
        (∀ x : ℝ, u₀ x ≤ w₀ x) → ∀ x t : ℝ,
          fdScheme1D (dt N) (dx N) (GN N) u₀ x t ≤ fdScheme1D (dt N) (dx N) (GN N) w₀ x t) ∧
      ¬ Tendsto (fun N ↦ fdScheme1D (dt N) (dx N) (GN N) v₀ 0 1) atTop (𝓝 (v 0 1)) := by
  let G : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let v₀ : ℝ → ℝ := fun x ↦ min 1 |x|
  let v : ℝ → ℝ → ℝ := fun x _ ↦ v₀ x
  let dt : ℕ → ℝ := fun N ↦ 1 / ((N : ℝ) + 1); let dx : ℕ → ℝ := fun N ↦ 1 / ((N : ℝ) + 1)
  let GN : ℕ → ℝ → ℝ → ℝ → ℝ :=
    fun N a b c ↦ ((b - 1 / 2) / dt N) * min 1 ((a - 2 * b + c) ^ 4 / (dx N) ^ 6)
  have hv₀_bd : ∀ x, |v₀ x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨by linarith [le_min zero_le_one (abs_nonneg x)], min_le_left _ _⟩
  have hv₀_lip : ∀ x y, |v₀ x - v₀ y| ≤ |x - y| := fun x y ↦ by
    have h1 : abs (min 1 |x| - min 1 |y|) ≤ abs (|x| - |y|) := by
      rcases le_total 1 |x| with hx | hx <;> rcases le_total 1 |y| with hy | hy
      · simp [min_eq_left hx, min_eq_left hy]
      · rw [min_eq_left hx, min_eq_right hy]
        exact abs_le.mpr
          ⟨by linarith [abs_nonneg (|x| - |y|)], by linarith [le_abs_self (|x| - |y|)]⟩
      · rw [min_eq_right hx, min_eq_left hy]
        exact abs_le.mpr
          ⟨by linarith [neg_abs_le (|x| - |y|)], by linarith [abs_nonneg (|x| - |y|)]⟩
      · simp [min_eq_right hx, min_eq_right hy]
    exact h1.trans (abs_abs_sub_abs_le_abs_sub x y)
  have hv₀_uc : UniformContinuous v₀ := Metric.uniformContinuous_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {x y} hxy ↦ (hv₀_lip x y).trans_lt (by simpa [Real.dist_eq] using hxy)⟩
  have hdG : dualOp1D G = fun _ _ ↦ 0 := funext fun _ ↦ funext fun _ ↦ by
    simp [dualOp1D_apply, G]
  have hv_sol : IsParabolicViscositySol1D v G v₀ 1 :=
    isParabolicViscositySol1D_iff.mpr ⟨isParabolicViscositySubsol1D_const_time_zero v₀,
      (isParabolicViscositySupersol1D_iff_neg (v := v) (G := G) (T := 1)).mpr
        (hdG ▸ isParabolicViscositySubsol1D_const_time_zero (fun x ↦ -v₀ x)),
      fun x ↦ ((continuous_const.min continuous_abs).comp
        continuous_fst).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  have hdt_lim : Tendsto dt atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨G, v₀, v, dt, dx, GN, isDegenerateElliptic1D_iff.mpr fun _ _ _ _ ↦ le_rfl,
    continuous_const, hv₀_uc, hv₀_bd, hv_sol,
    (hv₀_uc.comp uniformContinuous_fst).uniformContinuousOn,
    fun x _ _ ↦ hv₀_bd x, fun N ↦ ⟨by dsimp only [dt]; positivity, by dsimp only [dx]; positivity⟩,
    hdt_lim, hdt_lim, fun N x t _ ↦ ?_,
    erratum1_counterexample_cons dt dx (fun _ ↦ rfl) (fun _ ↦ rfl) GN (fun _ _ _ _ ↦ rfl),
    fun N u₀ hu₀ w₀ hw₀ _ x t ↦ by rw [Set.mem_singleton_iff.mp hu₀, Set.mem_singleton_iff.mp hw₀],
    ?_⟩
  · have hgrid : ∀ k x, |fdGrid1D (dt N) (dx N) (GN N) v₀ k x| ≤ 1 := fun k ↦ by
      induction k with
      | zero => intro x; simp [hv₀_bd]
      | succ k ih =>
          intro x; rw [fdGrid1D_succ, fdStep1D_apply]
          set θ := min 1 ((fdGrid1D (dt N) (dx N) (GN N) v₀ k (x - dx N) -
            2 * fdGrid1D (dt N) (dx N) (GN N) v₀ k x +
            fdGrid1D (dt N) (dx N) (GN N) v₀ k (x + dx N)) ^ 4 / (dx N) ^ 6)
          have hdtN : dt N ≠ 0 := by dsimp only [dt]; positivity
          have hθ0 : 0 ≤ θ := le_min zero_le_one (by positivity)
          have hθ1 : θ ≤ 1 := min_le_left _ _
          have halg (u w : ℝ) :
              u - dt N * ((u - 1 / 2) / dt N * w) = (1 - w) * u + w * (1 / 2) := by
            field_simp [hdtN]; ring
          dsimp only [GN]; rw [halg _ θ]
          have hb := abs_le.mp (ih x); exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    exact hgrid _ x
  · intro hlim
    have hval : ∀ N, fdScheme1D (dt N) (dx N) (GN N) v₀ 0 1 = 1 / 2 := fun N ↦ by
      have hfl : ⌊1 / dt N⌋₊ = N + 1 := by
        dsimp only [dt]; rw [one_div_one_div, ← Nat.cast_add_one, Nat.floor_natCast]
      have hdx_le1 : dx N ≤ 1 := by dsimp only [dx]; rw [div_le_one (by positivity)]; linarith
      have hdxN : dx N ≠ 0 := by dsimp only [dx]; positivity
      have hdx_pos : 0 < dx N := by dsimp only [dx]; positivity
      have hgrid_m : fdGrid1D (dt N) (dx N) (GN N) v₀ 0 (-dx N) = dx N := by
        have hflm : ⌊-dx N / dx N⌋ = -1 := by rw [neg_div, div_self hdxN]; norm_num
        rw [fdGrid1D_zero, hflm]; simp [v₀, abs_of_pos hdx_pos, min_eq_right hdx_le1]
      have hgrid1 : fdGrid1D (dt N) (dx N) (GN N) v₀ 1 0 = 1 / 2 := by
        rw [fdGrid1D_succ, fdStep1D_apply, zero_sub, zero_add, hgrid_m]
        simp only [fdGrid1D_zero, zero_div, Int.floor_zero, Int.cast_zero, zero_mul, v₀,
          abs_zero, show min (1 : ℝ) 0 = 0 by norm_num, div_self hdxN, Int.floor_one,
          Int.cast_one, one_mul, abs_of_pos hdx_pos, min_eq_right hdx_le1]
        have h16 : 1 ≤ (dx N - 2 * 0 + dx N) ^ 4 / (dx N) ^ 6 := by
          rw [le_div_iff₀ (pow_pos hdx_pos 6)]
          calc 1 * (dx N) ^ 6 = (dx N) ^ 2 * (dx N) ^ 4 := by ring
            _ ≤ 16 * (dx N) ^ 4 := mul_le_mul_of_nonneg_right
                ((pow_le_pow_left₀ hdx_pos.le hdx_le1 2).trans (by norm_num)) (by positivity)
            _ = (dx N - 2 * 0 + dx N) ^ 4 := by ring
        have hdtN : dt N ≠ 0 := by dsimp only [dt]; positivity
        dsimp only [GN]; rw [min_eq_left h16]; field_simp [hdtN]; ring
      have hgrid_ge1 : ∀ k, 1 ≤ k → fdGrid1D (dt N) (dx N) (GN N) v₀ k 0 = 1 / 2 := fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        induction m with
        | zero => exact hgrid1
        | succ m ih =>
            rw [show m + 1 + 1 = (m + 1) + 1 from rfl, fdGrid1D_succ, fdStep1D_apply,
              ih (Nat.le_add_left 1 m)]
            simp [GN]
      rw [fdScheme1D_apply, hfl]; exact hgrid_ge1 (N + 1) (Nat.le_add_left 1 N)
    have h0 : v 0 1 = 0 := by simp [v, v₀]
    rw [h0] at hlim
    linarith [tendsto_nhds_unique (hlim.congr hval) tendsto_const_nhds]

end BarlesSouganidis

end TauCeti.PDE
