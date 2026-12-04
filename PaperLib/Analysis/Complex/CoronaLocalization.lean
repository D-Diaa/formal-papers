/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyCorona

import Mathlib.Analysis.Complex.Liouville

/-!
# Local Corona Solvability, Neumann Bézout Upgrade, and Pullback Transfer

This module develops local corona solvability on planar complements (`IsLocallyCoronaSolvableAt`),
plane and punctured-plane Liouville corona Bézout base cases, a zero-tuple non-solvability
counterexample on compact complements, unconditional exterior and singleton local corona
solvability witnesses, Neumann-series Bézout upgrading for approximate solutions, and pullback
corona tuple transfer under uniform approximation. All results are proved under standard Lean
axioms.

## Main definitions

- `PaperLib.Complex.IsLocallyCoronaSolvableAt`, `PaperLib.Complex.isLocallyCoronaSolvableAt_iff`:
  local corona solvability of a planar set `K : Set ℂ` at `ζ : ℂ`.

## Main results

- `PaperLib.Complex.corona_bezout_empty`: global corona Bézout solution with bound `δ⁻¹` on `∅ᶜ`
  via Liouville's theorem.
- `PaperLib.Complex.corona_bezout_singleton`: global corona Bézout solution with bound `δ⁻¹` on
  `{z₀}ᶜ` via punctured-plane Liouville rigidity.
- `PaperLib.Complex.not_hasCoronaBezoutSolutionOn_zero_compl_compact`: non-solvability of the zero
  tuple on compact complements.
- `PaperLib.Complex.isLocallyCoronaSolvableAt_of_notMem`: local corona solvability of a closed set
  at exterior points.
- `PaperLib.Complex.isLocallyCoronaSolvableAt_singleton`: local corona solvability of singletons at
  every point of `ℂ`.
- `PaperLib.Complex.hasCoronaBezoutSolutionOn_of_approx_one`: Neumann-series Bézout upgrade from an
  approximate identity `‖∑ i, f i z * p i z - 1‖ ≤ r < 1`.
- `PaperLib.Complex.isCoronaTupleOn_pullback_of_approx`: pullback corona tuple transfer under
  uniform approximation.

## References

- T. W. Gamelin, *Localization of the corona problem*, Pacific J. Math. **34** (1970), 73–81.
- J. B. Garnett, *Bounded Analytic Functions*, rev. 1st ed., Graduate Texts in Mathematics **236**,
  Springer, 2007, doi:10.1007/0-387-49763-3.
-/

public section

namespace PaperLib.Complex

open _root_.Complex

/-- Local corona solvability of a set $K \subseteq \mathbb{C}$ at $\zeta \in \mathbb{C}$: there
exists a radius $r > 0$ such that on $(\overline{B}(\zeta, r) \cap K)^c$, every $\delta$-corona
$n$-tuple admits a corona Bézout solution for some norm bound $C \in \mathbb{R}$. -/
@[expose] def IsLocallyCoronaSolvableAt (K : Set ℂ) (ζ : ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ →
    ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn (Metric.closedBall ζ r ∩ K)ᶜ δ f →
      ∃ C : ℝ, HasCoronaBezoutSolutionOn (Metric.closedBall ζ r ∩ K)ᶜ C f

/-- Definitional characterization of `PaperLib.Complex.IsLocallyCoronaSolvableAt`. -/
@[grind =]
lemma isLocallyCoronaSolvableAt_iff {K : Set ℂ} {ζ : ℂ} :
    IsLocallyCoronaSolvableAt K ζ ↔
      ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ →
        ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn (Metric.closedBall ζ r ∩ K)ᶜ δ f →
          ∃ C : ℝ, HasCoronaBezoutSolutionOn (Metric.closedBall ζ r ∩ K)ᶜ C f :=
  Iff.rfl

private lemma hasCoronaBezoutSolutionOn_of_eq_const_tuple {Ω : Set ℂ} {n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) {f : Fin n → ℂ → ℂ} (c : Fin n → ℂ)
    (hconst : ∀ j : Fin n, ∀ z ∈ Ω, f j z = c j) (hlow : ∃ j₀ : Fin n, δ ≤ ‖c j₀‖) :
    HasCoronaBezoutSolutionOn Ω δ⁻¹ f := by
  rcases hlow with ⟨j₀, hj₀⟩
  have hcj₀_ne : c j₀ ≠ 0 := norm_pos_iff.mp (hδ.trans_le hj₀)
  let g : Fin n → ℂ → ℂ := fun j _ ↦ if j = j₀ then (c j₀)⁻¹ else 0
  rw [hasCoronaBezoutSolutionOn_iff]
  refine ⟨by positivity, g, fun _ ↦ isBoundedHolomorphicOn_const Ω _, fun j _ _ ↦ ?_, ?_⟩
  · dsimp only [g]
    split_ifs with h
    · rw [norm_inv]
      exact inv_anti₀ hδ hj₀
    · rw [norm_zero]
      positivity
  · intro z hz
    calc ∑ j : Fin n, f j z * g j z
        = ∑ j : Fin n, if j = j₀ then c j₀ * (c j₀)⁻¹ else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hconst j z hz]
            dsimp only [g]
            split_ifs with h <;> simp only [h, mul_zero]
      _ = c j₀ * (c j₀)⁻¹ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = 1 := mul_inv_cancel₀ hcj₀_ne

/-- Global corona Bézout solvability on $\emptyset^c = \mathbb{C}$: by Liouville's theorem, every
bounded holomorphic $\delta$-corona $n$-tuple on $\mathbb{C}$ is componentwise constant and admits a
corona Bézout solution with bound $\delta^{-1}$. -/
theorem corona_bezout_empty {n : ℕ} {δ : ℝ} {f : Fin n → ℂ → ℂ}
    (hf : IsCoronaTupleOn (∅ : Set ℂ)ᶜ δ f) :
    HasCoronaBezoutSolutionOn (∅ : Set ℂ)ᶜ δ⁻¹ f := by
  rw [Set.compl_empty] at hf ⊢
  rw [isCoronaTupleOn_iff] at hf
  rcases hf with ⟨_, hδ, hhol, hle1, hlow⟩
  have hconst : ∀ j : Fin n, ∀ z ∈ (Set.univ : Set ℂ), f j z = f j 0 := fun j z _ ↦ by
    have hentire : Differentiable ℂ (f j) := differentiableOn_univ.mp (hhol j).differentiableOn
    have hbdd : Bornology.IsBounded (Set.range (f j)) := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨1, ?_⟩
      rintro _ ⟨w, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hle1 j w (Set.mem_univ w)
    exact hentire.apply_eq_apply_of_bounded hbdd z 0
  exact hasCoronaBezoutSolutionOn_of_eq_const_tuple hδ (fun j ↦ f j 0) hconst
    (hlow 0 (Set.mem_univ 0))

/-- Global corona Bézout solvability on a punctured plane $\{z_0\}^c$: by punctured-plane Liouville
rigidity, every bounded holomorphic $\delta$-corona $n$-tuple on $\{z_0\}^c$ equals its limit at
infinity and admits a corona Bézout solution with bound $\delta^{-1}$. -/
theorem corona_bezout_singleton (z₀ : ℂ) {n : ℕ} {δ : ℝ} {f : Fin n → ℂ → ℂ}
    (hf : IsCoronaTupleOn ({z₀} : Set ℂ)ᶜ δ f) :
    HasCoronaBezoutSolutionOn ({z₀} : Set ℂ)ᶜ δ⁻¹ f := by
  rw [isCoronaTupleOn_iff] at hf
  rcases hf with ⟨_, hδ, hhol, _, hlow⟩
  have hconst : ∀ j : Fin n, ∀ z ∈ ({z₀} : Set ℂ)ᶜ, f j z = limitAtInfty (f j) :=
    fun j ↦ eq_const_of_isBoundedHolomorphicOn_compl_singleton (hhol j)
  have hz₁ : z₀ + 1 ∈ ({z₀} : Set ℂ)ᶜ := by simp only [Set.mem_compl_iff, Set.mem_singleton_iff,
    add_eq_left, one_ne_zero, not_false_eq_true]
  rcases hlow (z₀ + 1) hz₁ with ⟨j₀, hj₀⟩
  rw [hconst j₀ (z₀ + 1) hz₁] at hj₀
  exact hasCoronaBezoutSolutionOn_of_eq_const_tuple hδ (fun j ↦ limitAtInfty (f j)) hconst
    ⟨j₀, hj₀⟩

/-- Non-solvability of the zero tuple on compact complements: for every compact set
$K \subseteq \mathbb{C}$, every $n \in \mathbb{N}$, and every $C \in \mathbb{R}$, the identically
vanishing $n$-tuple on $K^c$ admits no corona Bézout solution. -/
theorem not_hasCoronaBezoutSolutionOn_zero_compl_compact {K : Set ℂ} (hK : IsCompact K)
    {n : ℕ} (C : ℝ) :
    ¬ HasCoronaBezoutSolutionOn Kᶜ C (fun _ : Fin n ↦ (0 : ℂ → ℂ)) := by
  intro hbez_sol
  rw [hasCoronaBezoutSolutionOn_iff] at hbez_sol
  rcases hbez_sol with ⟨_, g, _, _, hbez⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let z : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
  have hz : z ∈ Kᶜ := by
    intro hzK
    have hle : ‖z‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR hzK
    have hnorm : ‖z‖ = max R 0 + 1 := by
      rw [show z = ((max R 0 + 1 : ℝ) : ℂ) from rfl, _root_.Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    linarith [le_max_left R 0]
  have h1 := hbez z hz
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_ne_one] at h1

/-- Exterior local corona solvability: for every closed set $K \subseteq \mathbb{C}$ and every
point $\zeta \notin K$, $K$ is locally corona solvable at $\zeta$. -/
theorem isLocallyCoronaSolvableAt_of_notMem {K : Set ℂ} (hK : IsClosed K) {ζ : ℂ} (hζ : ζ ∉ K) :
    IsLocallyCoronaSolvableAt K ζ := by
  rw [isLocallyCoronaSolvableAt_iff]
  obtain ⟨R, hR_pos, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl ζ hζ
  refine ⟨R / 2, half_pos hR_pos, fun n _ δ _ f hf ↦ ?_⟩
  have hempty : Metric.closedBall ζ (R / 2) ∩ K = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz_cb, hzK⟩ ↦ ?_
    exact hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz_cb).trans_lt
      (half_lt_self hR_pos))) hzK
  rw [hempty] at hf ⊢
  exact ⟨δ⁻¹, corona_bezout_empty hf⟩

/-- Local corona solvability of singletons: every singleton $\{z_0\} \subseteq \mathbb{C}$ is
locally corona solvable at every point $\zeta \in \mathbb{C}$. -/
theorem isLocallyCoronaSolvableAt_singleton (z₀ ζ : ℂ) :
    IsLocallyCoronaSolvableAt {z₀} ζ := by
  by_cases hζ : ζ = z₀
  · subst hζ
    rw [isLocallyCoronaSolvableAt_iff]
    refine ⟨1, zero_lt_one, fun n _ δ _ f hf ↦ ?_⟩
    have hinter : Metric.closedBall ζ 1 ∩ ({ζ} : Set ℂ) = {ζ} :=
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self zero_le_one))
    rw [hinter] at hf ⊢
    exact ⟨δ⁻¹, corona_bezout_singleton ζ hf⟩
  · exact isLocallyCoronaSolvableAt_of_notMem isClosed_singleton hζ

/-- Neumann series Bézout upgrade: if $f_1, \dots, f_n, p_1, \dots, p_n \in H^\infty(\Omega)$
satisfy $\|p_i(z)\| \le B$ ($B \ge 0$) and $\bigl\|\sum_{i=1}^n f_i(z) p_i(z) - 1\bigr\| \le r <
1$ on $\Omega$, then $q_i := p_i / \sum_{j=1}^n f_j p_j \in H^\infty(\Omega)$ solve
$\sum_{i=1}^n f_i q_i = 1$ on $\Omega$ with norm bound $B / (1 - r)$. -/
theorem hasCoronaBezoutSolutionOn_of_approx_one {Ω : Set ℂ} {n : ℕ} {B r : ℝ} {f p : Fin n → ℂ → ℂ}
    (hf : ∀ i : Fin n, IsBoundedHolomorphicOn Ω (f i))
    (hp : ∀ i : Fin n, IsBoundedHolomorphicOn Ω (p i)) (hB : 0 ≤ B)
    (hp_le : ∀ i : Fin n, ∀ z ∈ Ω, ‖p i z‖ ≤ B) (hr : r < 1)
    (happrox : ∀ z ∈ Ω, ‖(∑ i : Fin n, f i z * p i z) - 1‖ ≤ r) :
    HasCoronaBezoutSolutionOn Ω (B / (1 - r)) f := by
  let h : ℂ → ℂ := fun z ↦ ∑ i : Fin n, f i z * p i z
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr
  have hh_diff : DifferentiableOn ℂ h Ω :=
    (DifferentiableOn.sum (u := Finset.univ)
      fun i _ ↦ (hf i).differentiableOn.mul (hp i).differentiableOn).congr
        fun _ _ ↦ by simp only [Finset.sum_apply, Pi.mul_apply, h]
  have hh_lb : ∀ z ∈ Ω, 1 - r ≤ ‖h z‖ := fun z hz ↦ by
    have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - h z‖ + ‖h z‖ := by
      simpa only [norm_one] using norm_le_norm_sub_add (1 : ℂ) (h z)
    rw [norm_sub_rev] at htri
    linarith [happrox z hz]
  have hh_ne : ∀ z ∈ Ω, h z ≠ 0 := fun z hz h0 ↦ by
    have hlb := hh_lb z hz
    rw [h0, norm_zero] at hlb
    linarith
  let q : Fin n → ℂ → ℂ := fun i z ↦ p i z / h z
  have hq_diff : ∀ i : Fin n, DifferentiableOn ℂ (q i) Ω :=
    fun i ↦ (hp i).differentiableOn.div hh_diff hh_ne
  have hq_le : ∀ i : Fin n, ∀ z ∈ Ω, ‖q i z‖ ≤ B / (1 - r) := fun i z hz ↦ by
    dsimp only [q]
    rw [norm_div]
    exact (div_le_div_of_nonneg_right (hp_le i z hz) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hB h1mr_pos (hh_lb z hz))
  rw [hasCoronaBezoutSolutionOn_iff]
  refine ⟨div_nonneg hB h1mr_pos.le, q,
    fun i ↦ isBoundedHolomorphicOn_iff.mpr ⟨hq_diff i, B / (1 - r), div_nonneg hB h1mr_pos.le,
      hq_le i⟩,
    hq_le, fun z hz ↦ ?_⟩
  have hpull : ∑ i : Fin n, f i z * q i z = h z / h z := by
    dsimp only [q, h]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_div_assoc _ _ _).symm
  rw [hpull]
  exact div_self (hh_ne z hz)

/-- Pullback corona tuple transfer: if $F$ is a $\delta$-corona $n$-tuple on $E^c$ and
$\tilde{g}_i \in H^\infty((\rho^{-1}(E))^c)$ satisfy $\|\tilde{g}_i\|_{H^\infty} \le C_S$
($C_S > 0$) and $\|F_i(\rho(z)) - \tilde{g}_i(z)\| \le \varepsilon < \delta$ on
$(\rho^{-1}(E))^c$, then the rescaled tuple $C_S^{-1} \tilde{g}$ is a
$((\delta - \varepsilon) / C_S)$-corona $n$-tuple on $(\rho^{-1}(E))^c$. -/
theorem isCoronaTupleOn_pullback_of_approx {E : Set ℂ} {n : ℕ} {δ C_S ε : ℝ}
    {F g_tilde : Fin n → ℂ → ℂ} {ρ : ℂ → ℂ} (hF : IsCoronaTupleOn Eᶜ δ F) (hCS : 0 < C_S)
    (hg_hol : ∀ i : Fin n, IsBoundedHolomorphicOn (ρ ⁻¹' E)ᶜ (g_tilde i))
    (hg_sup : ∀ i : Fin n, BoundedHolomorphicAlg.supNorm (ρ ⁻¹' E)ᶜ (g_tilde i) ≤ C_S)
    (hε : ε < δ)
    (happrox : ∀ i : Fin n, ∀ z ∈ (ρ ⁻¹' E)ᶜ, ‖F i (ρ z) - g_tilde i z‖ ≤ ε) :
    IsCoronaTupleOn (ρ ⁻¹' E)ᶜ ((δ - ε) / C_S) (fun i z ↦ (C_S : ℂ)⁻¹ * g_tilde i z) := by
  rw [isCoronaTupleOn_iff] at hF ⊢
  rcases hF with ⟨hn, _, _, _, hF_low⟩
  refine ⟨hn, div_pos (sub_pos.mpr hε) hCS, fun i ↦ (hg_hol i).smul (C_S : ℂ)⁻¹,
    fun i z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [norm_mul, norm_inv, _root_.Complex.norm_of_nonneg hCS.le, inv_mul_le_iff₀ hCS, mul_one]
    exact (BoundedHolomorphicAlg.norm_apply_le_supNorm (hg_hol i) hz).trans (hg_sup i)
  · rcases hF_low (ρ z) hz with ⟨i₀, hi₀⟩
    refine ⟨i₀, ?_⟩
    have htri : ‖F i₀ (ρ z)‖ ≤ ‖F i₀ (ρ z) - g_tilde i₀ z‖ + ‖g_tilde i₀ z‖ :=
      norm_le_norm_sub_add _ _
    have hg_lb : δ - ε ≤ ‖g_tilde i₀ z‖ := by linarith [happrox i₀ z hz]
    rw [norm_mul, norm_inv, _root_.Complex.norm_of_nonneg hCS.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hg_lb (inv_nonneg.mpr hCS.le)

end PaperLib.Complex

end
