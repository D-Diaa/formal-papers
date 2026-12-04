/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Semigroups.SectorialForm.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Spectral Gap, Form Cores, and Exponential Decay for Closed Accretive Forms

Variational spectral gap (Poincaré constant) relative to a reference vector `ψ₀` for a closed
accretive sesquilinear form `a : ClosedAccretiveForm E` on a complex Hilbert space `E`,
form-core invariance and form monotonicity, invariance of `{ψ₀}ᗮ` under the associated contraction
semigroup, and exponential decay of semigroup orbits orthogonal to `ψ₀`.

## Main declarations

* `PaperLib.SectorialForm.ClosedAccretiveForm.formSpectralGap`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.formSpectralGap_def`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.formSpectralGap_nonneg`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.formSpectralGap_le_rayleigh`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.formSpectralGap_mul_norm_sq_le`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.le_formSpectralGap_of_forall`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.exists_mem_domain_sub_proj_ne_zero`:
  variational spectral gap
  `inf { Re a(u, u) / ‖u - ⟪ψ₀, u⟫ ψ₀‖² : u ∈ D(a), u - ⟪ψ₀, u⟫ ψ₀ ≠ 0 }` and Poincaré
  inequality API.
* `PaperLib.SectorialForm.ClosedAccretiveForm.formSpectralGap_eq_sInf_core`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.formSpectralGap_mono_of_formCore`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.formSpectralGap_mono`: form-core variational
  equality and spectral-gap monotonicity under form comparison.
* `PaperLib.SectorialForm.ClosedAccretiveForm.mem_operator_domain_of_form_eq_zero`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.operator_eq_zero_of_form_eq_zero`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.semigroup_eq_self_of_form_eq_zero`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.adjoint_semigroup_eq_self_of_form_eq_zero`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.inner_semigroup_eq_zero_of_form_eq_zero`:
  stationarity of zero-form vectors for both `a.semigroup` and `a.adjoint.semigroup`, and
  invariance of `{ψ₀}ᗮ`.
* `PaperLib.SectorialForm.ClosedAccretiveForm.norm_semigroup_orth_le_exp_of_mem_domain`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.norm_semigroup_orth_le_exp`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.norm_semigroup_sub_proj_le_exp`: exponential decay
  at rate `a.formSpectralGap ψ₀` on `{ψ₀}ᗮ` and for the orthogonal complement projection.

## References

* E. M. Ouhabaz, *Analysis of Heat Equations on Domains*, Princeton University Press, 2005,
  doi:10.1515/9781400826483.
* L. Saloff-Coste, *Aspects of Sobolev-Type Inequalities*, Cambridge University Press, 2001,
  doi:10.1017/cbo9780511549762.
* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  De Gruyter, 2010, doi:10.1515/9783110218091.
* M. Röckner and F.-Y. Wang, *Weak Poincaré Inequalities and L2-Convergence Rates of Markov
  Semigroups*, J. Funct. Anal. (2001), doi:10.1006/jfan.2001.3776.
* E. B. Davies and B. Simon, *Ultracontractivity and the heat kernel for Schrödinger operators and
  Dirichlet Laplacians*, J. Funct. Anal. (1984), doi:10.1016/0022-1236(84)90076-4.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

universe u

namespace PaperLib.SectorialForm

namespace ClosedAccretiveForm

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### Variational spectral gap and Poincaré inequalities -/

/-- The variational spectral gap of a closed accretive form `a` orthogonal to a vector `ψ₀`,
defined as the infimum of `(a.form u u).re / ‖u - ⟪ψ₀, u⟫_ℂ • ψ₀‖²` over `u ∈ a.domain` with
`u - ⟪ψ₀, u⟫_ℂ • ψ₀ ≠ 0`. -/
def formSpectralGap (a : ClosedAccretiveForm E) (ψ₀ : E) : ℝ :=
  sInf {r : ℝ | ∃ u : a.domain,
    (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ ≠ 0 ∧
      r = (a.form u u).re / ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2}

/-- Unfolding identity for `formSpectralGap`. -/
theorem formSpectralGap_def (a : ClosedAccretiveForm E) (ψ₀ : E) :
    a.formSpectralGap ψ₀ =
      sInf {r : ℝ | ∃ u : a.domain,
        (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ ≠ 0 ∧
          r = (a.form u u).re / ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2} := by rfl

private lemma bddBelow_rayleighSet (a : ClosedAccretiveForm E) (ψ₀ : E) :
    BddBelow {r : ℝ | ∃ u : a.domain,
      (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ ≠ 0 ∧
        r = (a.form u u).re / ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2} := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, _, rfl⟩
  exact div_nonneg (a.accretive u) (sq_nonneg _)

/-- The variational spectral gap of a closed accretive form is nonnegative. -/
theorem formSpectralGap_nonneg (a : ClosedAccretiveForm E) (ψ₀ : E) :
    0 ≤ a.formSpectralGap ψ₀ := by
  rw [formSpectralGap_def]
  exact Real.sInf_nonneg fun r ⟨u, _, hr⟩ ↦ hr ▸ div_nonneg (a.accretive u) (sq_nonneg _)

/-- The variational spectral gap is bounded above by every nonzero-denominator Rayleigh
quotient on `a.domain`. -/
theorem formSpectralGap_le_rayleigh (a : ClosedAccretiveForm E) (ψ₀ : E) {u : a.domain}
    (hu : (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ ≠ 0) :
    a.formSpectralGap ψ₀ ≤
      (a.form u u).re / ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2 :=
  csInf_le (bddBelow_rayleighSet a ψ₀) ⟨u, hu, rfl⟩

/-- Variational Poincaré inequality for `a.formSpectralGap ψ₀` across all `u : a.domain`. -/
theorem formSpectralGap_mul_norm_sq_le (a : ClosedAccretiveForm E) (ψ₀ : E) (u : a.domain) :
    a.formSpectralGap ψ₀ * ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2 ≤ (a.form u u).re := by
  by_cases h0 : (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ = 0
  · rw [h0, norm_zero, sq, mul_zero, mul_zero]
    exact a.accretive u
  · have hpos : 0 < ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr h0)
    exact (le_div_iff₀ hpos).mp (a.formSpectralGap_le_rayleigh ψ₀ h0)

/-- A uniform Poincaré lower bound on `a.domain`, together with a nonzero-projection test vector,
yields a lower bound on `a.formSpectralGap ψ₀`. -/
theorem le_formSpectralGap_of_forall (a : ClosedAccretiveForm E) (ψ₀ : E) {lam : ℝ}
    (hne : ∃ u : a.domain, (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ ≠ 0)
    (hle : ∀ u : a.domain, lam * ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2 ≤ (a.form u u).re) :
    lam ≤ a.formSpectralGap ψ₀ := by
  rw [formSpectralGap_def]
  obtain ⟨u₀, hu₀⟩ := hne
  refine le_csInf ⟨_, ⟨u₀, hu₀, rfl⟩⟩ ?_
  rintro r ⟨u, hu, rfl⟩
  have hpos : 0 < ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hu)
  exact (le_div_iff₀ hpos).mpr (hle u)

omit [CompleteSpace E] in
private lemma continuous_sub_proj (ψ₀ : E) :
    Continuous (fun y : E ↦ y - ⟪ψ₀, y⟫_ℂ • ψ₀) :=
  continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)

/-- Density of `a.domain` transfers existence of a vector with `y - ⟪ψ₀, y⟫_ℂ • ψ₀ ≠ 0` from `E`
to `a.domain`. -/
theorem exists_mem_domain_sub_proj_ne_zero (a : ClosedAccretiveForm E) (ψ₀ : E)
    (hne : ∃ y : E, y - ⟪ψ₀, y⟫_ℂ • ψ₀ ≠ 0) :
    ∃ u : a.domain, (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ ≠ 0 := by
  obtain ⟨y, hy⟩ := hne
  have hopen : IsOpen {z : E | z - ⟪ψ₀, z⟫_ℂ • ψ₀ ≠ 0} :=
    isOpen_ne.preimage (continuous_sub_proj ψ₀)
  obtain ⟨u, hu_mem, hu_ne⟩ := a.dense_domain.exists_mem_open hopen ⟨y, hy⟩
  exact ⟨⟨u, hu_mem⟩, hu_ne⟩

/-! ### Form cores and monotonicity -/

private lemma continuous_formHilbert_re_form (a : ClosedAccretiveForm E) :
    Continuous (fun w : FormHilbert a ↦ (a.form w.val w.val).re) := by
  refine continuous_iff_continuousAt.mpr fun w₀ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set C : ℝ := a.continuityConst * (2 * ‖w₀‖ + 1) + 1
  have hC : 0 < C := by
    have := a.continuityConst_pos
    have := norm_nonneg w₀
    positivity
  refine ⟨min 1 (ε / C), lt_min one_pos (div_pos hε hC), fun {w} hw ↦ ?_⟩
  rw [dist_eq_norm] at hw
  have hw1 : ‖w - w₀‖ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
  have hwε : ‖w - w₀‖ < ε / C := lt_of_lt_of_le hw (min_le_right _ _)
  have hnorm_w : ‖w‖ ≤ ‖w₀‖ + 1 := by
    calc ‖w‖ = ‖(w - w₀) + w₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖w₀‖ := by linarith
      _ = ‖w₀‖ + 1 := add_comm _ _
  have hdiff : a.form w.val w.val - a.form w₀.val w₀.val =
      a.form (w - w₀).val w.val + a.form w₀.val (w - w₀).val := by
    rw [FormHilbert.val_sub, map_sub, LinearMap.sub_apply, map_sub]
    ring
  have h1 : ‖a.form (w - w₀).val w.val‖ ≤ a.continuityConst * ‖w - w₀‖ * ‖w‖ := by
    simpa only [FormHilbert.norm_eq_formNorm] using a.norm_form_le (w - w₀).val w.val
  have h2 : ‖a.form w₀.val (w - w₀).val‖ ≤ a.continuityConst * ‖w₀‖ * ‖w - w₀‖ := by
    simpa only [FormHilbert.norm_eq_formNorm] using a.norm_form_le w₀.val (w - w₀).val
  have hre : |(a.form w.val w.val).re - (a.form w₀.val w₀.val).re| ≤
      a.continuityConst * (‖w‖ + ‖w₀‖) * ‖w - w₀‖ := by
    calc |(a.form w.val w.val).re - (a.form w₀.val w₀.val).re|
        = |(a.form w.val w.val - a.form w₀.val w₀.val).re| := by rw [Complex.sub_re]
      _ ≤ ‖a.form w.val w.val - a.form w₀.val w₀.val‖ := Complex.abs_re_le_norm _
      _ = ‖a.form (w - w₀).val w.val + a.form w₀.val (w - w₀).val‖ := by rw [hdiff]
      _ ≤ ‖a.form (w - w₀).val w.val‖ + ‖a.form w₀.val (w - w₀).val‖ := norm_add_le _ _
      _ ≤ a.continuityConst * ‖w - w₀‖ * ‖w‖ + a.continuityConst * ‖w₀‖ * ‖w - w₀‖ :=
          add_le_add h1 h2
      _ = a.continuityConst * (‖w‖ + ‖w₀‖) * ‖w - w₀‖ := by ring
  have hleC : a.continuityConst * (‖w‖ + ‖w₀‖) < C := by
    have h1' : a.continuityConst * (‖w‖ + ‖w₀‖) ≤ a.continuityConst * (2 * ‖w₀‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) a.continuityConst_pos.le
    linarith
  rw [Real.dist_eq]
  calc |(a.form w.val w.val).re - (a.form w₀.val w₀.val).re|
      ≤ a.continuityConst * (‖w‖ + ‖w₀‖) * ‖w - w₀‖ := hre
    _ ≤ C * ‖w - w₀‖ := mul_le_mul_of_nonneg_right hleC.le (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hwε hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma dense_of_dense_formHilbert (a : ClosedAccretiveForm E) {D : Submodule ℂ E}
    (hdense : Dense {u : FormHilbert a | (u.val : E) ∈ D}) :
    Dense (D : Set E) := by
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v, hvD, hvy⟩ := Metric.mem_closure_iff.mp (a.dense_domain y) (ε / 2) (half_pos hε)
  obtain ⟨u, huD, huv⟩ := Metric.mem_closure_iff.mp
    (hdense ⟨⟨v, hvD⟩⟩) (ε / 2) (half_pos hε)
  refine ⟨(u.val : E), huD, ?_⟩
  have h1 : dist (u.val : E) v ≤ dist u ⟨⟨v, hvD⟩⟩ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (u - ⟨⟨v, hvD⟩⟩).norm_val_le
  calc dist y (u.val : E) ≤ dist y v + dist v (u.val : E) := dist_triangle _ _ _
    _ = dist y v + dist (u.val : E) v := by rw [dist_comm v]
    _ < ε / 2 + ε / 2 := add_lt_add hvy (h1.trans_lt (by simpa [dist_comm] using huv))
    _ = ε := add_halves ε

/-- Variational characterization of the spectral gap on any form core `D` of `a`. -/
theorem formSpectralGap_eq_sInf_core (a : ClosedAccretiveForm E) (ψ₀ : E)
    {D : Submodule ℂ E} (hle : D ≤ a.domain)
    (hdense : Dense {u : FormHilbert a | (u.val : E) ∈ D}) :
    a.formSpectralGap ψ₀ =
      sInf {r : ℝ | ∃ u : D,
        (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ ≠ 0 ∧
          r = (a.form ⟨u.1, hle u.2⟩ ⟨u.1, hle u.2⟩).re /
            ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2} := by
  let Sfull : Set ℝ := {r : ℝ | ∃ u : a.domain,
    (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ ≠ 0 ∧
      r = (a.form u u).re / ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2}
  let Score : Set ℝ := {r : ℝ | ∃ u : D,
    (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ ≠ 0 ∧
      r = (a.form ⟨u.1, hle u.2⟩ ⟨u.1, hle u.2⟩).re /
        ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2}
  change a.formSpectralGap ψ₀ = sInf Score
  rw [formSpectralGap_def]
  change sInf Sfull = sInf Score
  have hsub : Score ⊆ Sfull := by
    rintro r ⟨u, hu, rfl⟩
    exact ⟨⟨u.1, hle u.2⟩, hu, rfl⟩
  have hP : Continuous (fun w : FormHilbert a ↦ (w.val : E) - ⟪ψ₀, (w.val : E)⟫_ℂ • ψ₀) := by
    have h1 : (fun w : FormHilbert a ↦ (w.val : E) - ⟪ψ₀, (w.val : E)⟫_ℂ • ψ₀) =
        (fun y : E ↦ y - ⟪ψ₀, y⟫_ℂ • ψ₀) ∘ FormHilbert.toH a := by
      ext w
      simp only [Function.comp_apply, FormHilbert.toH_apply]
    rw [h1]
    exact (continuous_sub_proj ψ₀).comp (FormHilbert.toH a).continuous
  by_cases hne : Sfull.Nonempty
  · have hcore_ne : Score.Nonempty := by
      obtain ⟨r, u₀, hu₀, _⟩ := hne
      have hopen : IsOpen {w : FormHilbert a | (w.val : E) - ⟪ψ₀, (w.val : E)⟫_ℂ • ψ₀ ≠ 0} :=
        isOpen_ne.preimage hP
      obtain ⟨w, hwD, hw_ne⟩ := hdense.exists_mem_open hopen ⟨⟨u₀⟩, hu₀⟩
      exact ⟨_, ⟨w.val.1, hwD⟩, hw_ne, rfl⟩
    refine le_antisymm (csInf_le_csInf (bddBelow_rayleighSet a ψ₀) hcore_ne hsub) ?_
    set s₀ : ℝ := sInf Score
    have hbd_core : BddBelow Score := (bddBelow_rayleighSet a ψ₀).mono hsub
    have hcore_ineq : ∀ w ∈ {w : FormHilbert a | (w.val : E) ∈ D},
        s₀ * ‖(w.val : E) - ⟪ψ₀, (w.val : E)⟫_ℂ • ψ₀‖ ^ 2 ≤ (a.form w.val w.val).re := by
      intro w hwD
      by_cases h0 : (w.val : E) - ⟪ψ₀, (w.val : E)⟫_ℂ • ψ₀ = 0
      · rw [h0, norm_zero, sq, mul_zero, mul_zero]
        exact a.accretive w.val
      · have hpos : 0 < ‖(w.val : E) - ⟪ψ₀, (w.val : E)⟫_ℂ • ψ₀‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr h0)
        have hmem : (a.form w.val w.val).re / ‖(w.val : E) - ⟪ψ₀, (w.val : E)⟫_ℂ • ψ₀‖ ^ 2 ∈
            Score := ⟨⟨w.val.1, hwD⟩, h0, rfl⟩
        exact (le_div_iff₀ hpos).mp (csInf_le hbd_core hmem)
    have hcontL : Continuous (fun w : FormHilbert a ↦
        s₀ * ‖(w.val : E) - ⟪ψ₀, (w.val : E)⟫_ℂ • ψ₀‖ ^ 2) :=
      continuous_const.mul ((hP.norm).pow 2)
    have hfull_ineq : ∀ w : FormHilbert a,
        s₀ * ‖(w.val : E) - ⟪ψ₀, (w.val : E)⟫_ℂ • ψ₀‖ ^ 2 ≤ (a.form w.val w.val).re := fun w ↦
      (isClosed_le hcontL (continuous_formHilbert_re_form a)).closure_subset_iff.mpr
        hcore_ineq (hdense w)
    refine le_csInf hne ?_
    rintro r ⟨u, hu, rfl⟩
    have hpos : 0 < ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hu)
    exact (le_div_iff₀ hpos).mpr (hfull_ineq ⟨u⟩)
  · have hSfull : Sfull = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hScore : Score = ∅ := Set.eq_empty_of_subset hsub hSfull
    rw [hSfull, hScore]

/-- Spectral-gap monotonicity under form comparison on a common core `D` (requiring `D` to be a
form core of `a₁` and `D ≤ a₂.domain`). -/
theorem formSpectralGap_mono_of_formCore {a₁ a₂ : ClosedAccretiveForm E} (ψ₀ : E)
    {D : Submodule ℂ E} (h₁ : D ≤ a₁.domain)
    (hdense₁ : Dense {u : FormHilbert a₁ | (u.val : E) ∈ D})
    (h₂ : D ≤ a₂.domain)
    (hle : ∀ u : D,
      (a₂.form ⟨u.1, h₂ u.2⟩ ⟨u.1, h₂ u.2⟩).re ≤
        (a₁.form ⟨u.1, h₁ u.2⟩ ⟨u.1, h₁ u.2⟩).re) :
    a₂.formSpectralGap ψ₀ ≤ a₁.formSpectralGap ψ₀ := by
  rw [a₁.formSpectralGap_eq_sInf_core ψ₀ h₁ hdense₁]
  by_cases hne : ∃ u : D, (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ ≠ 0
  · obtain ⟨u₀, hu₀⟩ := hne
    refine le_csInf ⟨_, ⟨u₀, hu₀, rfl⟩⟩ ?_
    rintro r ⟨u, hu, rfl⟩
    have hray := a₂.formSpectralGap_le_rayleigh ψ₀ (u := ⟨u.1, h₂ u.2⟩) hu
    have hdiv : (a₂.form ⟨u.1, h₂ u.2⟩ ⟨u.1, h₂ u.2⟩).re /
          ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2 ≤
        (a₁.form ⟨u.1, h₁ u.2⟩ ⟨u.1, h₁ u.2⟩).re /
          ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2 :=
      div_le_div_of_nonneg_right (hle u) (sq_nonneg _)
    exact hray.trans hdiv
  · push Not at hne
    have hD_dense : Dense (D : Set E) := dense_of_dense_formHilbert a₁ hdense₁
    have hzero : ∀ y : E, y - ⟪ψ₀, y⟫_ℂ • ψ₀ = 0 := by
      have hclosed : IsClosed {y : E | y - ⟪ψ₀, y⟫_ℂ • ψ₀ = 0} :=
        isClosed_eq (continuous_sub_proj ψ₀) continuous_const
      intro y
      exact hclosed.closure_subset_iff.mpr (fun z hz ↦ hne ⟨z, hz⟩) (hD_dense y)
    have hS2 : {r : ℝ | ∃ u : a₂.domain,
        (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ ≠ 0 ∧
          r = (a₂.form u u).re / ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro u hu
      exact False.elim (hu (hzero (u : E)))
    have hS1 : {r : ℝ | ∃ u : D,
        (u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀ ≠ 0 ∧
          r = (a₁.form ⟨u.1, h₁ u.2⟩ ⟨u.1, h₁ u.2⟩).re /
            ‖(u : E) - ⟪ψ₀, (u : E)⟫_ℂ • ψ₀‖ ^ 2} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro u hu
      exact False.elim (hu (hne u))
    rw [formSpectralGap_def, hS2, hS1, Real.sInf_empty]

/-- Spectral-gap monotonicity under form comparison `a₂ ≤ a₁` (`a₁.domain ≤ a₂.domain` and
`Re a₂(u, u) ≤ Re a₁(u, u)` on `a₁.domain`). -/
theorem formSpectralGap_mono {a₁ a₂ : ClosedAccretiveForm E} (ψ₀ : E)
    (hdom : a₁.domain ≤ a₂.domain)
    (hle : ∀ u : a₁.domain,
      (a₂.form ⟨u.1, hdom u.2⟩ ⟨u.1, hdom u.2⟩).re ≤ (a₁.form u u).re) :
    a₂.formSpectralGap ψ₀ ≤ a₁.formSpectralGap ψ₀ :=
  formSpectralGap_mono_of_formCore ψ₀ le_rfl (by
    have huniv : {u : FormHilbert a₁ | (u.val : E) ∈ a₁.domain} = Set.univ := by
      ext u; simp
    rw [huniv]
    exact dense_univ) hdom hle

/-! ### Stationary vectors, invariant orthogonal complement, and exponential decay -/

/-- If `ψ₀ ∈ a.domain` satisfies `a(ψ₀, v) = 0` for all `v ∈ a.domain`, then
`ψ₀ ∈ a.operator.domain`. -/
theorem mem_operator_domain_of_form_eq_zero (a : ClosedAccretiveForm E) {ψ₀ : E}
    (hψ₀ : ∃ h : ψ₀ ∈ a.domain, ∀ v : a.domain, a.form ⟨ψ₀, h⟩ v = 0) :
    ψ₀ ∈ a.operator.domain := by
  obtain ⟨h, hz⟩ := hψ₀
  exact (a.mem_operator_domain_iff ψ₀).mpr ⟨h, 0, fun v ↦ by rw [hz v, inner_zero_right]⟩

/-- If `ψ₀ ∈ a.domain` satisfies `a(ψ₀, v) = 0` for all `v ∈ a.domain`, then
`a.operator ψ₀ = 0`. -/
theorem operator_eq_zero_of_form_eq_zero (a : ClosedAccretiveForm E) {ψ₀ : E}
    (hψ₀ : ∃ h : ψ₀ ∈ a.domain, ∀ v : a.domain, a.form ⟨ψ₀, h⟩ v = 0) :
    a.operator ⟨ψ₀, a.mem_operator_domain_of_form_eq_zero hψ₀⟩ = 0 := by
  obtain ⟨h, hz⟩ := hψ₀
  exact a.operator_apply_eq ⟨ψ₀, a.mem_operator_domain_of_form_eq_zero ⟨h, hz⟩⟩ fun v ↦ by
    rw [hz v, inner_zero_right]

omit [CompleteSpace E] in
private lemma hasDerivWithinAt_norm_sq {u : ℝ → E} {u' : E} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r ↦ ‖u r‖ ^ 2) (2 * (⟪u t, u'⟫_ℂ).re) s t := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have hi := HasDerivWithinAt.inner ℝ hu hu
  have hfun : (fun r ↦ ⟪u r, u r⟫_ℝ) = (fun r ↦ ‖u r‖ ^ 2) := by
    ext r
    exact real_inner_self_eq_norm_sq (u r)
  have hderiv : ⟪u t, u'⟫_ℝ + ⟪u', u t⟫_ℝ = 2 * (⟪u t, u'⟫_ℂ).re := by
    have h1 : ⟪u t, u'⟫_ℝ = (⟪u t, u'⟫_ℂ).re := by
      rw [real_inner_eq_re_inner, RCLike.re_to_complex]
    have h2 : ⟪u', u t⟫_ℝ = (⟪u t, u'⟫_ℂ).re := by
      rw [real_inner_comm]
      exact h1
    rw [h1, h2]
    ring
  rwa [hfun, hderiv] at hi

/-- Any `ψ₀ ∈ a.domain` annihilating `a(ψ₀, ·)` is fixed by `a.semigroup t` for all `t ≥ 0`. -/
theorem semigroup_eq_self_of_form_eq_zero (a : ClosedAccretiveForm E) {ψ₀ : E}
    (hψ₀ : ∃ h : ψ₀ ∈ a.domain, ∀ v : a.domain, a.form ⟨ψ₀, h⟩ v = 0) (t : ℝ≥0) :
    a.semigroup t ψ₀ = ψ₀ := by
  let S := a.semigroup.toStronglyContinuousSemigroup
  have hL : ψ₀ ∈ a.operator.domain := a.mem_operator_domain_of_form_eq_zero hψ₀
  have hgen_dom : ψ₀ ∈ S.generator.domain := by
    rw [a.semigroup_generator_eq]
    exact (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mpr hL
  have hS_dom : ψ₀ ∈ S.domain := by rwa [← S.generator_domain]
  have hgen_zero : S.generator ⟨ψ₀, hgen_dom⟩ = 0 := by
    have hdom' : ψ₀ ∈ ((-a.operator).restrictScalars ℝ).domain :=
      (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mpr hL
    rw [LinearPMap.congr_fun a.semigroup_generator_eq hgen_dom hdom',
      LinearPMap.restrictScalars_apply, LinearPMap.neg_apply,
      a.operator_eq_zero_of_form_eq_zero hψ₀, neg_zero]
  have hderiv : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt (fun r : ℝ ↦ ‖S.realOperator r ψ₀ - ψ₀‖ ^ 2) 0
        (interior (Set.Ici (0 : ℝ))) s := by
    intro s hs
    have hs_nn : 0 ≤ s := (interior_subset hs : 0 ≤ s)
    have hd := S.realOperator_hasDerivWithinAt_Ici ⟨ψ₀, hS_dom⟩ hs_nn
    have hmap : S.generator ⟨S.realOperator s ψ₀,
        by rw [S.generator_domain]; exact S.realOperator_mem_domain hS_dom⟩ = 0 := by
      rw [S.realOperator_generator_map ⟨ψ₀, hS_dom⟩, hgen_zero, map_zero]
    rw [hmap] at hd
    have hsub : HasDerivWithinAt (fun r : ℝ ↦ S.realOperator r ψ₀ - ψ₀) 0 (Set.Ici 0) s := by
      have h1 : (fun r : ℝ ↦ S.realOperator r ψ₀ - ψ₀) =
          (fun r : ℝ ↦ S.realOperator r ψ₀) - (fun _ : ℝ ↦ ψ₀) := rfl
      rw [h1]
      simpa only [sub_zero] using hd.sub (hasDerivWithinAt_const s (Set.Ici 0) ψ₀)
    have hnorm := hasDerivWithinAt_norm_sq (hsub.mono interior_subset)
    simpa only [inner_zero_right, Complex.zero_re, mul_zero] using hnorm
  have hcont : ContinuousOn (fun r : ℝ ↦ ‖S.realOperator r ψ₀ - ψ₀‖ ^ 2) (Set.Ici 0) :=
    ((S.realOperator_continuousOn_Ici ψ₀).sub continuousOn_const).norm.pow 2
  have hant : AntitoneOn (fun r : ℝ ↦ ‖S.realOperator r ψ₀ - ψ₀‖ ^ 2) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont hderiv (fun _ _ ↦ le_rfl)
  have hle0 : ‖S.realOperator (t : ℝ) ψ₀ - ψ₀‖ ^ 2 ≤ ‖S.realOperator 0 ψ₀ - ψ₀‖ ^ 2 :=
    hant (by simp) t.2 t.2
  rw [S.realOperator_zero_apply, sub_self, norm_zero] at hle0
  have h0 : ‖S.realOperator (t : ℝ) ψ₀ - ψ₀‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (S.realOperator (t : ℝ) ψ₀ - ψ₀)]) (norm_nonneg _)
  have heq : S.realOperator (t : ℝ) ψ₀ = ψ₀ := sub_eq_zero.mp (norm_eq_zero.mp h0)
  simpa only [S, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply] using heq

/-- Any `ψ₀ ∈ a.domain` annihilating `a(·, ψ₀)` is fixed by `a.adjoint.semigroup t` for all
`t ≥ 0`. -/
theorem adjoint_semigroup_eq_self_of_form_eq_zero (a : ClosedAccretiveForm E) {ψ₀ : E}
    (hψ₀' : ∃ h : ψ₀ ∈ a.domain, ∀ v : a.domain, a.form v ⟨ψ₀, h⟩ = 0) (t : ℝ≥0) :
    a.adjoint.semigroup t ψ₀ = ψ₀ := by
  obtain ⟨h, hz⟩ := hψ₀'
  have hadj_mem : ψ₀ ∈ a.adjoint.domain := a.adjoint_domain.symm.le h
  refine a.adjoint.semigroup_eq_self_of_form_eq_zero ⟨hadj_mem, fun v ↦ ?_⟩ t
  have hv_mem : (v : E) ∈ a.domain := a.adjoint_domain.le v.2
  have hzero : a.form ⟨v.1, hv_mem⟩ ⟨ψ₀, h⟩ = 0 := hz ⟨v.1, hv_mem⟩
  have hadj : a.adjoint.form ⟨ψ₀, hadj_mem⟩ v = star (a.form ⟨v.1, hv_mem⟩ ⟨ψ₀, h⟩) :=
    a.adjoint_form_apply ⟨ψ₀, hadj_mem⟩ v
  rw [hadj, hzero, star_zero]

/-- If `ψ₀ ∈ a.domain` annihilates `a(·, ψ₀)`, then `{ψ₀}ᗮ` is invariant under
`a.semigroup t` for all `t ≥ 0`. -/
theorem inner_semigroup_eq_zero_of_form_eq_zero (a : ClosedAccretiveForm E) {ψ₀ : E}
    (hψ₀' : ∃ h : ψ₀ ∈ a.domain, ∀ v : a.domain, a.form v ⟨ψ₀, h⟩ = 0)
    {y : E} (hy : ⟪ψ₀, y⟫_ℂ = 0) (t : ℝ≥0) :
    ⟪ψ₀, a.semigroup t y⟫_ℂ = 0 := by
  let S := a.semigroup.toStronglyContinuousSemigroup
  let Sadj := a.adjoint.semigroup.toStronglyContinuousSemigroup
  calc ⟪ψ₀, a.semigroup t y⟫_ℂ
      = ⟪ψ₀, S.complexLinearOperator a.isComplexLinear_semigroup t y⟫_ℂ := by
          rw [S.complexLinearOperator_apply a.isComplexLinear_semigroup t y]
          rfl
    _ = ⟪ContinuousLinearMap.adjoint
            (S.complexLinearOperator a.isComplexLinear_semigroup t) ψ₀, y⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪Sadj.complexLinearOperator a.adjoint.isComplexLinear_semigroup t ψ₀, y⟫_ℂ := by
          rw [a.adjoint_semigroup_apply t]
    _ = ⟪a.adjoint.semigroup t ψ₀, y⟫_ℂ := by
          rw [Sadj.complexLinearOperator_apply a.adjoint.isComplexLinear_semigroup t ψ₀]
          rfl
    _ = ⟪ψ₀, y⟫_ℂ := by rw [a.adjoint_semigroup_eq_self_of_form_eq_zero hψ₀' t]
    _ = 0 := hy

/-- Exponential decay at rate `a.formSpectralGap ψ₀` for any `y ∈ a.operator.domain` whose
semigroup orbit stays orthogonal to `ψ₀`. -/
theorem norm_semigroup_orth_le_exp_of_mem_domain (a : ClosedAccretiveForm E) (ψ₀ : E)
    {y : E} (hy : y ∈ a.operator.domain)
    (horth : ∀ t : ℝ≥0, ⟪ψ₀, a.semigroup t y⟫_ℂ = 0) (t : ℝ≥0) :
    ‖a.semigroup t y‖ ≤ Real.exp (-(a.formSpectralGap ψ₀ * (t : ℝ))) * ‖y‖ := by
  let S := a.semigroup.toStronglyContinuousSemigroup
  set lam : ℝ := a.formSpectralGap ψ₀
  have hgen_dom : y ∈ S.generator.domain := by
    rw [a.semigroup_generator_eq]
    exact (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mpr hy
  have hS_dom : y ∈ S.domain := by rwa [← S.generator_domain]
  let φ : ℝ → ℝ := fun r ↦ Real.exp (2 * lam * r) * ‖S.realOperator r y‖ ^ 2
  have hmem_op : ∀ {s : ℝ}, 0 ≤ s → S.realOperator s y ∈ a.operator.domain := by
    intro s _
    have hs_dom : S.realOperator s y ∈ S.generator.domain := by
      rw [S.generator_domain]
      exact S.realOperator_mem_domain hS_dom
    rw [a.semigroup_generator_eq] at hs_dom
    exact (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mp hs_dom
  have hnonpos : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      ∃ d : ℝ, HasDerivWithinAt φ d (interior (Set.Ici (0 : ℝ))) s ∧ d ≤ 0 := by
    intro s hs
    have hs_nn : 0 ≤ s := (interior_subset hs : 0 ≤ s)
    have huL : S.realOperator s y ∈ a.operator.domain := hmem_op hs_nn
    have hd_orb := S.realOperator_hasDerivWithinAt_Ici ⟨y, hS_dom⟩ hs_nn
    have hgen_eq : S.generator ⟨S.realOperator s y,
        by rw [S.generator_domain]; exact S.realOperator_mem_domain hS_dom⟩ =
        -a.operator ⟨S.realOperator s y, huL⟩ := by
      have h1 : S.realOperator s y ∈ S.generator.domain := by
        rw [S.generator_domain]; exact S.realOperator_mem_domain hS_dom
      have h2 : S.realOperator s y ∈ ((-a.operator).restrictScalars ℝ).domain :=
        (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mpr huL
      rw [LinearPMap.congr_fun a.semigroup_generator_eq h1 h2,
        LinearPMap.restrictScalars_apply, LinearPMap.neg_apply]
    rw [hgen_eq] at hd_orb
    have hd_nsq := hasDerivWithinAt_norm_sq (hd_orb.mono interior_subset)
    rw [inner_neg_right, Complex.neg_re, mul_neg] at hd_nsq
    have hd_exp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (2 * lam * r))
        (2 * lam * Real.exp (2 * lam * s)) (interior (Set.Ici (0 : ℝ))) s := by
      have hlin := ((hasDerivAt_id s).const_mul (2 * lam)).exp.hasDerivWithinAt
        (s := interior (Set.Ici (0 : ℝ)))
      simpa only [id_eq, mul_one, mul_comm (Real.exp _)] using hlin
    have hmul := hd_exp.mul hd_nsq
    set d : ℝ := 2 * Real.exp (2 * lam * s) *
      (lam * ‖S.realOperator s y‖ ^ 2 - (⟪S.realOperator s y, a.operator ⟨_, huL⟩⟫_ℂ).re)
    have hd_eq : d = 2 * lam * Real.exp (2 * lam * s) * ‖S.realOperator s y‖ ^ 2 +
        Real.exp (2 * lam * s) * -(2 * (⟪S.realOperator s y, a.operator ⟨_, huL⟩⟫_ℂ).re) := by
      dsimp only [d]
      ring
    refine ⟨d, hd_eq ▸ hmul, ?_⟩
    have horth_s : ⟪ψ₀, S.realOperator s y⟫_ℂ = 0 := by
      have hreal : S.realOperator s y = a.semigroup s.toNNReal y := by
        have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs_nn
        conv_lhs => rw [← hcoe, S.realOperator_coe]
        rfl
      rw [hreal]
      exact horth s.toNNReal
    have hgap := a.formSpectralGap_mul_norm_sq_le ψ₀ ⟨S.realOperator s y, a.operator_domain_le huL⟩
    have hsub :
        (S.realOperator s y : E) - ⟪ψ₀, S.realOperator s y⟫_ℂ • ψ₀ = S.realOperator s y := by
      rw [horth_s, zero_smul, sub_zero]
    rw [hsub, a.form_eq_inner_operator ⟨S.realOperator s y, huL⟩
      ⟨S.realOperator s y, a.operator_domain_le huL⟩] at hgap
    have hle0 : lam * ‖S.realOperator s y‖ ^ 2 -
        (⟪S.realOperator s y, a.operator ⟨S.realOperator s y, huL⟩⟫_ℂ).re ≤ 0 := by
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0
  have hcont : ContinuousOn φ (Set.Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul ((S.realOperator_continuousOn_Ici y).norm.pow 2)
  classical
  have hant : AntitoneOn φ (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
      (fun s hs ↦ by
        change HasDerivWithinAt φ
          (@dite ℝ (s ∈ interior (Set.Ici (0 : ℝ))) (Classical.propDecidable _)
            (fun hs' ↦ (hnonpos s hs').choose) (fun _ ↦ 0))
          (interior (Set.Ici (0 : ℝ))) s
        rw [dite_eq_left_of_eq_true (eq_true hs)]
        exact (hnonpos s hs).choose_spec.1)
      (fun s hs ↦ by
        change (@dite ℝ (s ∈ interior (Set.Ici (0 : ℝ))) (Classical.propDecidable _)
            (fun hs' ↦ (hnonpos s hs').choose) (fun _ ↦ 0)) ≤ 0
        rw [dite_eq_left_of_eq_true (eq_true hs)]
        exact (hnonpos s hs).choose_spec.2)
  have hle0 : φ (t : ℝ) ≤ φ 0 := hant (by simp) t.2 t.2
  have h0_eq : φ 0 = ‖y‖ ^ 2 := by
    simp only [φ, mul_zero, Real.exp_zero, one_mul, S.realOperator_zero_apply]
  have ht_eq : φ (t : ℝ) = Real.exp (2 * lam * (t : ℝ)) * ‖a.semigroup t y‖ ^ 2 := by
    simp only [φ, S, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  rw [h0_eq, ht_eq] at hle0
  have hsq : ‖a.semigroup t y‖ ^ 2 ≤ (Real.exp (-(lam * (t : ℝ))) * ‖y‖) ^ 2 := by
    have hexp_pos : 0 < Real.exp (2 * lam * (t : ℝ)) := Real.exp_pos _
    have h1 : ‖a.semigroup t y‖ ^ 2 ≤ Real.exp (-(2 * lam * (t : ℝ))) * ‖y‖ ^ 2 := by
      rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ hexp_pos, mul_comm]
      exact hle0
    have h2 : (Real.exp (-(lam * (t : ℝ))) * ‖y‖) ^ 2 =
        Real.exp (-(2 * lam * (t : ℝ))) * ‖y‖ ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    exact h1.trans_eq h2.symm
  have hnonneg : 0 ≤ Real.exp (-(lam * (t : ℝ))) * ‖y‖ := by positivity
  nlinarith [norm_nonneg (a.semigroup t y), hnonneg]

/-- Exponential decay at rate `a.formSpectralGap ψ₀` for all `y ∈ {ψ₀}ᗮ` when `ψ₀` satisfies
the left and right zero-form conditions and `‖ψ₀‖ = 1 ∨ ψ₀ = 0`. -/
theorem norm_semigroup_orth_le_exp (a : ClosedAccretiveForm E) {ψ₀ : E}
    (hnorm : ‖ψ₀‖ = 1 ∨ ψ₀ = 0)
    (hψ₀ : ∃ h : ψ₀ ∈ a.domain,
      (∀ v : a.domain, a.form ⟨ψ₀, h⟩ v = 0) ∧ (∀ v : a.domain, a.form v ⟨ψ₀, h⟩ = 0))
    {y : E} (hy : ⟪ψ₀, y⟫_ℂ = 0) (t : ℝ≥0) :
    ‖a.semigroup t y‖ ≤ Real.exp (-(a.formSpectralGap ψ₀ * (t : ℝ))) * ‖y‖ := by
  obtain ⟨hmem, hleft, hright⟩ := hψ₀
  have hψL : ψ₀ ∈ a.operator.domain := a.mem_operator_domain_of_form_eq_zero ⟨hmem, hleft⟩
  let Q : E → E := fun z ↦ z - ⟪ψ₀, z⟫_ℂ • ψ₀
  have hQ_cont : Continuous Q := continuous_sub_proj ψ₀
  have hQ_orth : ∀ z : E, ⟪ψ₀, Q z⟫_ℂ = 0 := by
    intro z
    rcases hnorm with h1 | rfl
    · dsimp only [Q]
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
      simp
    · simp only [inner_zero_left]
  have hQ_dom : ∀ z ∈ (a.operator.domain : Set E),
      ‖a.semigroup t (Q z)‖ ≤ Real.exp (-(a.formSpectralGap ψ₀ * (t : ℝ))) * ‖Q z‖ := by
    intro z hz
    have hzQ : Q z ∈ a.operator.domain :=
      a.operator.domain.sub_mem hz (a.operator.domain.smul_mem _ hψL)
    have horth : ∀ s : ℝ≥0, ⟪ψ₀, a.semigroup s (Q z)⟫_ℂ = 0 := fun s ↦
      a.inner_semigroup_eq_zero_of_form_eq_zero ⟨hmem, hright⟩ (hQ_orth z) s
    exact a.norm_semigroup_orth_le_exp_of_mem_domain ψ₀ hzQ horth t
  have hcontL : Continuous (fun z : E ↦ ‖a.semigroup t (Q z)‖) :=
    ((a.semigroup t).continuous.comp hQ_cont).norm
  have hcontR : Continuous (fun z : E ↦ Real.exp (-(a.formSpectralGap ψ₀ * (t : ℝ))) * ‖Q z‖) :=
    continuous_const.mul hQ_cont.norm
  have hQ_all : ∀ z : E,
      ‖a.semigroup t (Q z)‖ ≤ Real.exp (-(a.formSpectralGap ψ₀ * (t : ℝ))) * ‖Q z‖ := fun z ↦
    (isClosed_le hcontL hcontR).closure_subset_iff.mpr hQ_dom (a.dense_operator_domain z)
  have hQy : Q y = y := by simp only [Q, hy, zero_smul, sub_zero]
  simpa only [hQy] using hQ_all y

/-- Exponential convergence of `a.semigroup t x` toward the projection `⟪ψ₀, x⟫_ℂ • ψ₀`
for arbitrary `x : E` when `‖ψ₀‖ = 1` and `ψ₀` annihilates both arguments of `a`. -/
theorem norm_semigroup_sub_proj_le_exp (a : ClosedAccretiveForm E) {ψ₀ : E}
    (hnorm : ‖ψ₀‖ = 1)
    (hψ₀ : ∃ h : ψ₀ ∈ a.domain,
      (∀ v : a.domain, a.form ⟨ψ₀, h⟩ v = 0) ∧ (∀ v : a.domain, a.form v ⟨ψ₀, h⟩ = 0))
    (t : ℝ≥0) (x : E) :
    ‖a.semigroup t x - ⟪ψ₀, x⟫_ℂ • ψ₀‖ ≤
      Real.exp (-(a.formSpectralGap ψ₀ * (t : ℝ))) * ‖x - ⟪ψ₀, x⟫_ℂ • ψ₀‖ := by
  obtain ⟨hmem, hleft, hright⟩ := hψ₀
  have hfix : a.semigroup t ψ₀ = ψ₀ := a.semigroup_eq_self_of_form_eq_zero ⟨hmem, hleft⟩ t
  have horth : ⟪ψ₀, x - ⟪ψ₀, x⟫_ℂ • ψ₀⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hsub : a.semigroup t x - ⟪ψ₀, x⟫_ℂ • ψ₀ = a.semigroup t (x - ⟪ψ₀, x⟫_ℂ • ψ₀) := by
    rw [map_sub, ← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      a.isComplexLinear_semigroup.map_smul,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply, hfix]
  rw [hsub]
  exact a.norm_semigroup_orth_le_exp (Or.inl hnorm) ⟨hmem, hleft, hright⟩ horth t

end ClosedAccretiveForm

/-! ### Non-degenerate witness on `EuclideanSpace ℂ (Fin 2)` -/

private lemma re_inner_self_euclid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private def euclidCoordOneProj :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 (1 : ℂ))

private lemma euclidCoordOneProj_apply (x : EuclideanSpace ℂ (Fin 2)) :
    euclidCoordOneProj x = EuclideanSpace.single 1 (x.ofLp 1) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change (x.ofLp 1 • (EuclideanSpace.single 1 (1 : ℂ))).ofLp 0 =
      (EuclideanSpace.single 1 (x.ofLp 1)).ofLp 0
    simp [EuclideanSpace.single]
  · change (x.ofLp 1 • (EuclideanSpace.single 1 (1 : ℂ))).ofLp 1 =
      (EuclideanSpace.single 1 (x.ofLp 1)).ofLp 1
    simp [EuclideanSpace.single]

private lemma norm_euclidCoordOneProj_le (x : EuclideanSpace ℂ (Fin 2)) :
    ‖euclidCoordOneProj x‖ ≤ ‖x‖ := by
  have hsq : ‖euclidCoordOneProj x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [euclidCoordOneProj_apply x, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [EuclideanSpace.single, PiLp.single_apply, Fin.sum_univ_two, Fin.isValue]
    norm_num
  nlinarith [norm_nonneg (euclidCoordOneProj x), norm_nonneg x]

private noncomputable def euclidCoordOneSesq :
    (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) →ₗ[ℂ]
      (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦
        ⟪euclidCoordOneProj (v : EuclideanSpace ℂ (Fin 2)),
          euclidCoordOneProj (u : EuclideanSpace ℂ (Fin 2))⟫_ℂ
      map_add' := fun v₁ v₂ ↦ by simp [map_add, inner_add_left]
      map_smul' := fun c v ↦ by simp [map_smul, inner_smul_left] }
  map_add' u₁ u₂ := by ext v; simp [map_add, inner_add_right]
  map_smul' c u := by ext v; simp [map_smul, inner_smul_right]

private lemma euclidCoordOneSesq_apply
    (u v : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) :
    euclidCoordOneSesq u v =
      ⟪euclidCoordOneProj (v : EuclideanSpace ℂ (Fin 2)),
        euclidCoordOneProj (u : EuclideanSpace ℂ (Fin 2))⟫_ℂ := rfl

private lemma euclidCoordOne_continuous_bound
    (u v : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) :
    ‖euclidCoordOneSesq u v‖ ≤
      1 * Real.sqrt ((euclidCoordOneSesq u u).re + ‖(u : EuclideanSpace ℂ (Fin 2))‖ ^ 2) *
        Real.sqrt ((euclidCoordOneSesq v v).re + ‖(v : EuclideanSpace ℂ (Fin 2))‖ ^ 2) := by
  rw [euclidCoordOneSesq_apply, euclidCoordOneSesq_apply, euclidCoordOneSesq_apply,
    one_mul, re_inner_self_euclid, re_inner_self_euclid]
  have hu : ‖euclidCoordOneProj (u : EuclideanSpace ℂ (Fin 2))‖ ≤
      Real.sqrt (‖euclidCoordOneProj (u : EuclideanSpace ℂ (Fin 2))‖ ^ 2 +
        ‖(u : EuclideanSpace ℂ (Fin 2))‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(u : EuclideanSpace ℂ (Fin 2))‖]))
  have hv : ‖euclidCoordOneProj (v : EuclideanSpace ℂ (Fin 2))‖ ≤
      Real.sqrt (‖euclidCoordOneProj (v : EuclideanSpace ℂ (Fin 2))‖ ^ 2 +
        ‖(v : EuclideanSpace ℂ (Fin 2))‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(v : EuclideanSpace ℂ (Fin 2))‖]))
  calc ‖⟪euclidCoordOneProj (v : EuclideanSpace ℂ (Fin 2)),
        euclidCoordOneProj (u : EuclideanSpace ℂ (Fin 2))⟫_ℂ‖
      ≤ ‖euclidCoordOneProj (v : EuclideanSpace ℂ (Fin 2))‖ *
          ‖euclidCoordOneProj (u : EuclideanSpace ℂ (Fin 2))‖ := norm_inner_le_norm _ _
    _ = ‖euclidCoordOneProj (u : EuclideanSpace ℂ (Fin 2))‖ *
          ‖euclidCoordOneProj (v : EuclideanSpace ℂ (Fin 2))‖ := mul_comm _ _
    _ ≤ Real.sqrt (‖euclidCoordOneProj (u : EuclideanSpace ℂ (Fin 2))‖ ^ 2 +
            ‖(u : EuclideanSpace ℂ (Fin 2))‖ ^ 2) *
          Real.sqrt (‖euclidCoordOneProj (v : EuclideanSpace ℂ (Fin 2))‖ ^ 2 +
            ‖(v : EuclideanSpace ℂ (Fin 2))‖ ^ 2) :=
        mul_le_mul hu hv (norm_nonneg _) (Real.sqrt_nonneg _)

private lemma euclidCoordOne_isClosed
    (u : ℕ → (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))))
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (euclidCoordOneSesq (u m - u n) (u m - u n)).re +
        ‖((u m - u n : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) :
          EuclideanSpace ℂ (Fin 2))‖ ^ 2 < ε) :
    ∃ v : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))), ∀ ε > 0, ∃ N, ∀ n ≥ N,
      (euclidCoordOneSesq (u n - v) (u n - v)).re +
        ‖((u n - v : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) :
          EuclideanSpace ℂ (Fin 2))‖ ^ 2 < ε := by
  have hc : CauchySeq fun n ↦
      ((u n : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))) :
        EuclideanSpace ℂ (Fin 2)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h := hN m hm n hn
    rw [euclidCoordOneSesq_apply, re_inner_self_euclid, Submodule.coe_sub] at h
    rw [dist_eq_norm]
    nlinarith [norm_nonneg ((u m : EuclideanSpace ℂ (Fin 2)) - (u n : EuclideanSpace ℂ (Fin 2))),
      sq_nonneg ‖euclidCoordOneProj ((u m : EuclideanSpace ℂ (Fin 2)) -
        (u n : EuclideanSpace ℂ (Fin 2)))‖]
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨v, Submodule.mem_top⟩, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (Real.sqrt (ε / 2))
    (Real.sqrt_pos.mpr (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [euclidCoordOneSesq_apply, re_inner_self_euclid, Submodule.coe_sub]
  have hd : ‖(u n : EuclideanSpace ℂ (Fin 2)) - v‖ < Real.sqrt (ε / 2) := by
    simpa [dist_eq_norm] using hN n hn
  have hsq : ‖(u n : EuclideanSpace ℂ (Fin 2)) - v‖ ^ 2 < ε / 2 :=
    (by nlinarith [norm_nonneg ((u n : EuclideanSpace ℂ (Fin 2)) - v)] :
      ‖(u n : EuclideanSpace ℂ (Fin 2)) - v‖ ^ 2 < (Real.sqrt (ε / 2)) ^ 2).trans_eq
        (Real.sq_sqrt (half_pos hε).le)
  have hPsq : ‖euclidCoordOneProj ((u n : EuclideanSpace ℂ (Fin 2)) - v)‖ ^ 2 ≤
      ‖(u n : EuclideanSpace ℂ (Fin 2)) - v‖ ^ 2 := by
    have := norm_euclidCoordOneProj_le ((u n : EuclideanSpace ℂ (Fin 2)) - v)
    nlinarith [norm_nonneg (euclidCoordOneProj ((u n : EuclideanSpace ℂ (Fin 2)) - v)),
      norm_nonneg ((u n : EuclideanSpace ℂ (Fin 2)) - v)]
  linarith

private noncomputable def euclidCoordOneForm : ClosedAccretiveForm (EuclideanSpace ℂ (Fin 2)) where
  domain := ⊤
  dense_domain := by
    simpa only [Submodule.top_coe] using
      (dense_univ : Dense (Set.univ : Set (EuclideanSpace ℂ (Fin 2))))
  form := euclidCoordOneSesq
  accretive u := by
    rw [euclidCoordOneSesq_apply, re_inner_self_euclid]
    positivity
  continuityConst := 1
  continuityConst_pos := one_pos
  continuous_bound := euclidCoordOne_continuous_bound
  isClosed_form := euclidCoordOne_isClosed

/-- Non-degenerate witness on `EuclideanSpace ℂ (Fin 2)` with stationary vector
`ψ₀ = EuclideanSpace.single 0 1`, rank-1 projection form `a(u, v) = ⟪P v, P u⟫_ℂ` onto
coordinate `1`, spectral gap `a.formSpectralGap ψ₀ = 1`, and strict exponential decay. -/
private theorem exists_formSpectralGap_euclidFinTwo_witness :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
    ∃ (ψ₀ : EuclideanSpace ℂ (Fin 2))
      (P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (a : ClosedAccretiveForm (EuclideanSpace ℂ (Fin 2))),
      ψ₀ = EuclideanSpace.single 0 1 ∧
      ‖ψ₀‖ = 1 ∧
      (∀ x : EuclideanSpace ℂ (Fin 2), P x = EuclideanSpace.single 1 (x.ofLp 1)) ∧
      a.domain = ⊤ ∧
      (∀ u v : a.domain, a.form u v = ⟪P (v : EuclideanSpace ℂ (Fin 2)),
        P (u : EuclideanSpace ℂ (Fin 2))⟫_ℂ) ∧
      a.formSpectralGap ψ₀ = 1 ∧
      (∀ t : ℝ≥0, a.semigroup t ψ₀ = ψ₀) ∧
      (∃ y : EuclideanSpace ℂ (Fin 2),
        ⟪ψ₀, y⟫_ℂ = 0 ∧
        ‖y‖ = 1 ∧
        (∀ t : ℝ≥0, ‖a.semigroup t y‖ ≤ Real.exp (-(t : ℝ))) ∧
        ‖a.semigroup 1 y‖ < ‖y‖) := by
  let ψ₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin 2)) := ⟨⟨ψ₀, 0, fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) h
    simp [ψ₀, EuclideanSpace.single] at h0⟩⟩
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    simp [ψ₀, EuclideanSpace.single, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by
    simp [e₁, EuclideanSpace.single, PiLp.norm_single]
  have hP_ψ₀ : euclidCoordOneProj ψ₀ = 0 := by
    rw [euclidCoordOneProj_apply ψ₀]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [ψ₀, EuclideanSpace.single]
  have hP_e₁ : euclidCoordOneProj e₁ = e₁ := by
    rw [euclidCoordOneProj_apply e₁]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [e₁, EuclideanSpace.single]
  have hsub_proj : ∀ x : EuclideanSpace ℂ (Fin 2),
      x - ⟪ψ₀, x⟫_ℂ • ψ₀ = euclidCoordOneProj x := by
    intro x
    apply PiLp.ext
    intro i
    rw [euclidCoordOneProj_apply x]
    fin_cases i <;>
      simp [ψ₀, EuclideanSpace.inner_single_left, EuclideanSpace.single]
  have hform_ann : ∃ h : ψ₀ ∈ euclidCoordOneForm.domain,
      (∀ v : euclidCoordOneForm.domain, euclidCoordOneForm.form ⟨ψ₀, h⟩ v = 0) ∧
      (∀ v : euclidCoordOneForm.domain, euclidCoordOneForm.form v ⟨ψ₀, h⟩ = 0) := by
    refine ⟨Submodule.mem_top, fun v ↦ ?_, fun v ↦ ?_⟩
    · change ⟪euclidCoordOneProj (v : EuclideanSpace ℂ (Fin 2)), euclidCoordOneProj ψ₀⟫_ℂ = 0
      rw [hP_ψ₀, inner_zero_right]
    · change ⟪euclidCoordOneProj ψ₀, euclidCoordOneProj (v : EuclideanSpace ℂ (Fin 2))⟫_ℂ = 0
      rw [hP_ψ₀, inner_zero_left]
  have he₁_orth : ⟪ψ₀, e₁⟫_ℂ = 0 := by
    simp [ψ₀, e₁, EuclideanSpace.inner_single_left, EuclideanSpace.single]
  have he₁_ne : (⟨e₁, Submodule.mem_top⟩ : euclidCoordOneForm.domain) -
      ⟪ψ₀, e₁⟫_ℂ • ψ₀ ≠ 0 := by
    rw [he₁_orth, zero_smul, sub_zero]
    intro h0
    have := congrArg norm h0
    rw [he₁_norm, norm_zero] at this
    exact one_ne_zero this
  have hgap_eq : euclidCoordOneForm.formSpectralGap ψ₀ = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := euclidCoordOneForm.formSpectralGap_le_rayleigh ψ₀
        (u := ⟨e₁, Submodule.mem_top⟩) he₁_ne
      have hnum : (euclidCoordOneForm.form ⟨e₁, Submodule.mem_top⟩
          ⟨e₁, Submodule.mem_top⟩).re = 1 := by
        change (⟪euclidCoordOneProj e₁, euclidCoordOneProj e₁⟫_ℂ).re = 1
        rw [hP_e₁, re_inner_self_euclid, he₁_norm, one_pow]
      have hden : ‖(e₁ : EuclideanSpace ℂ (Fin 2)) - ⟪ψ₀, e₁⟫_ℂ • ψ₀‖ ^ 2 = 1 := by
        rw [he₁_orth, zero_smul, sub_zero, he₁_norm, one_pow]
      rwa [hnum, hden, div_one] at hle
    · refine euclidCoordOneForm.le_formSpectralGap_of_forall ψ₀
        ⟨⟨e₁, Submodule.mem_top⟩, he₁_ne⟩ fun u ↦ ?_
      rw [one_mul, hsub_proj (u : EuclideanSpace ℂ (Fin 2))]
      change ‖euclidCoordOneProj (u : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤
        (⟪euclidCoordOneProj (u : EuclideanSpace ℂ (Fin 2)),
          euclidCoordOneProj (u : EuclideanSpace ℂ (Fin 2))⟫_ℂ).re
      rw [re_inner_self_euclid]
  have hfix : ∀ t : ℝ≥0, euclidCoordOneForm.semigroup t ψ₀ = ψ₀ := fun t ↦
    euclidCoordOneForm.semigroup_eq_self_of_form_eq_zero ⟨hform_ann.1, hform_ann.2.1⟩ t
  have hdecay : ∀ t : ℝ≥0, ‖euclidCoordOneForm.semigroup t e₁‖ ≤ Real.exp (-(t : ℝ)) :=
    fun t ↦ by
      have h := euclidCoordOneForm.norm_semigroup_orth_le_exp (Or.inl hψ₀_norm) hform_ann he₁_orth t
      rwa [hgap_eq, one_mul, he₁_norm, mul_one] at h
  have hstrict : ‖euclidCoordOneForm.semigroup 1 e₁‖ < ‖e₁‖ := by
    have h1 := hdecay 1
    rw [NNReal.coe_one] at h1
    rw [he₁_norm]
    exact h1.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  exact ⟨hnt, ψ₀, euclidCoordOneProj, euclidCoordOneForm, rfl, hψ₀_norm,
    euclidCoordOneProj_apply, rfl, fun _ _ ↦ rfl, hgap_eq, hfix,
    e₁, he₁_orth, he₁_norm, hdecay, hstrict⟩

end PaperLib.SectorialForm

