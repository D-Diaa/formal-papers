/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.HilbertSphereMorse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.CalculusOfVariations.SphereDeformation
import PaperLib.Analysis.CalculusOfVariations.SphereRadialTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Struwe--Jeanjean Constrained Monotonicity Trick with Approximate Morse Index

This module formalizes the Struwe--Jeanjean monotonicity trick with second-order
(approximate Morse index) information on a Hilbert $L^2$-sphere (Borthwick--Chang--Jeanjean--Soave,
Fang--Ghoussoub, Jeanjean), without finite-dimensionality assumptions on the ambient Hilbert spaces.

Given two real Hilbert spaces $E$ and $H$, a bounded linear map $j : E \to H$, and $\mu > 0$,
we study the constrained sphere $S_\mu = \{u \in E \mid \|j u\|_H^2 = \mu\}$ (exported via
`PaperLib.Analysis.CalculusOfVariations.HilbertSphereMorse`). For a one-parameter family
$\Phi_\rho(u) = A(u) - \rho B(u)$ ($B \ge 0$ on $S_\mu$) with locally $\alpha$-Hölder first
and second Fréchet derivatives, coercivity on $S_\mu$, and uniform mountain pass geometry over
$\rho \in [a, b]$ ($0 < a < b$), for almost every $\rho \in (a, b)$ there exists a bounded
constrained Palais--Smale sequence $\{u_n\} \subset S_\mu$ at the mountain pass level $c_\rho$
together with $\zeta_n \to 0^+$ such that the approximate constrained Morse index
$\tilde{m}_{\zeta_n}(u_n) \le 1$. We also prove the cone-preserving variant when an invariant
continuous retraction into a cone $P \subseteq E$ is given, the lower-semicontinuity transfer to a
convergent critical point, and a concrete nontrivial witness on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `PaperLib.CalculusOfVariations.IsLocallyHolderDeriv.sub_const_mul`: closure of
  `PaperLib.CalculusOfVariations.IsLocallyHolderDeriv` under linear combinations `A - ρ * B`.
- `PaperLib.CalculusOfVariations.exists_bounded_ps_seq_approxMorseIndex_le_one`,
  `PaperLib.CalculusOfVariations.exists_bounded_ps_seq_approxMorseIndex_le_one_mem`:
  Struwe--Jeanjean monotonicity trick with approximate Morse index $\le 1$ on Hilbert $L^2$-spheres
  and its cone-preserving variant.
- `PaperLib.CalculusOfVariations.approxConstrainedMorseIndex_zero_le_one_of_tendsto`:
  lower-semicontinuity transfer giving `approxConstrainedMorseIndex j φ u₀ 0 ≤ 1` at the strong
  limit of `u n`.
- `PaperLib.CalculusOfVariations.exists_constrainedMonotonicity_witness_euclidean_fin_three`:
  concrete nontrivial witness on `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

- Borthwick--Chang--Jeanjean--Soave (2024) / Fang--Ghoussoub (1994), Section 3 (general
  Hilbert-sphere monotonicity trick with second-order approximate Morse index information and its
  cone-preserving variant).

## References

* J. Borthwick, X. Chang, L. Jeanjean, and N. Soave, *Bounded Palais--Smale sequences with
  Morse type information for some constrained functionals*, Trans. Amer. Math. Soc. **377**
  (2024), 4481--4517.
* G. Fang and N. Ghoussoub, *Morse-type information on Palais--Smale sequences obtained by
  minimax principles*, Comm. Pure Appl. Math. **47** (1994), 1595--1653.
* L. Jeanjean, *On the existence of bounded Palais--Smale sequences and application to a
  Landesman--Lazer-type problem set on $\mathbb{R}^N$*, Proc. Roy. Soc. Edinburgh Sect. A
  **129** (1999), 787--809.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

open TauCeti

namespace PaperLib.CalculusOfVariations

/-! ### Constrained Struwe–Jeanjean monotonicity trick and concrete witness -/

section ConstrainedMonotonicityAndWitnesses

/-- If `A` and `B` satisfy `IsLocallyHolderDeriv` with the same exponent `α`, then so does
`u ↦ A u - ρ * B u` for every `ρ : ℝ`. -/
theorem IsLocallyHolderDeriv.sub_const_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : E → ℝ} {α : ℝ}
    (hA : IsLocallyHolderDeriv A α) (hB : IsLocallyHolderDeriv B α) (ρ : ℝ) :
    IsLocallyHolderDeriv (fun u ↦ A u - ρ * B u) α := by
  rcases hA with ⟨hα0, hα1, hAc2, hAh⟩
  rcases hB with ⟨-, -, hBc2, hBh⟩
  have hΦc2 : ContDiff ℝ 2 (fun u ↦ A u - ρ * B u) := hAc2.sub (contDiff_const.mul hBc2)
  have hf1 : ∀ x : E, fderiv ℝ (fun u ↦ A u - ρ * B u) x =
      fderiv ℝ A x - ρ • fderiv ℝ B x := fun x ↦ by
    have hdA := (hAc2.differentiable (by norm_num)).differentiableAt (x := x)
    have hdB := (hBc2.differentiable (by norm_num)).differentiableAt (x := x)
    exact (hdA.hasFDerivAt.sub (hdB.hasFDerivAt.const_smul ρ)).fderiv
  have hf2 : ∀ x : E, fderiv ℝ (fderiv ℝ (fun u ↦ A u - ρ * B u)) x =
      fderiv ℝ (fderiv ℝ A) x - ρ • fderiv ℝ (fderiv ℝ B) x := fun x ↦ by
    rw [show fderiv ℝ (fun u ↦ A u - ρ * B u) = fun u ↦ fderiv ℝ A u - ρ • fderiv ℝ B u from
      funext hf1]
    have hdA : HasFDerivAt (fderiv ℝ A) (fderiv ℝ (fderiv ℝ A) x) x :=
      hAc2.contDiffAt.hasFDerivAt_fderiv le_rfl
    have hdB : HasFDerivAt (fderiv ℝ B) (fderiv ℝ (fderiv ℝ B) x) x :=
      hBc2.contDiffAt.hasFDerivAt_fderiv le_rfl
    exact (hdA.sub (hdB.const_smul ρ)).fderiv
  refine ⟨hα0, hα1, hΦc2, fun R hR ↦ ?_⟩
  obtain ⟨MA, hMA_pos, hMA⟩ := hAh R hR
  obtain ⟨MB, hMB_pos, hMB⟩ := hBh R hR
  refine ⟨MA + |ρ| * MB + 1, by positivity, fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  obtain ⟨hA1, hA2⟩ := hMA u₁ u₂ hu₁ hu₂
  obtain ⟨hB1, hB2⟩ := hMB u₁ u₂ hu₁ hu₂
  have hpow_nn : 0 ≤ ‖u₁ - u₂‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
  refine ⟨?_, ?_⟩
  · rw [hf1 u₁, hf1 u₂, show (fderiv ℝ A u₁ - ρ • fderiv ℝ B u₁) -
      (fderiv ℝ A u₂ - ρ • fderiv ℝ B u₂) =
      (fderiv ℝ A u₁ - fderiv ℝ A u₂) - ρ • (fderiv ℝ B u₁ - fderiv ℝ B u₂) by module]
    have hB1_abs : ‖ρ • (fderiv ℝ B u₁ - fderiv ℝ B u₂)‖ ≤ |ρ| * (MB * ‖u₁ - u₂‖ ^ α) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hB1 (abs_nonneg ρ)
    have h1 := (norm_sub_le _ _).trans (add_le_add hA1 hB1_abs)
    calc ‖fderiv ℝ A u₁ - fderiv ℝ A u₂ - ρ • (fderiv ℝ B u₁ - fderiv ℝ B u₂)‖
        ≤ MA * ‖u₁ - u₂‖ ^ α + |ρ| * (MB * ‖u₁ - u₂‖ ^ α) := h1
      _ = (MA + |ρ| * MB) * ‖u₁ - u₂‖ ^ α := by ring
      _ ≤ (MA + |ρ| * MB + 1) * ‖u₁ - u₂‖ ^ α :=
          mul_le_mul_of_nonneg_right (by linarith) hpow_nn
  · rw [hf2 u₁, hf2 u₂, show (fderiv ℝ (fderiv ℝ A) u₁ - ρ • fderiv ℝ (fderiv ℝ B) u₁) -
      (fderiv ℝ (fderiv ℝ A) u₂ - ρ • fderiv ℝ (fderiv ℝ B) u₂) =
      (fderiv ℝ (fderiv ℝ A) u₁ - fderiv ℝ (fderiv ℝ A) u₂) -
        ρ • (fderiv ℝ (fderiv ℝ B) u₁ - fderiv ℝ (fderiv ℝ B) u₂) by module]
    have hB2_abs : ‖ρ • (fderiv ℝ (fderiv ℝ B) u₁ - fderiv ℝ (fderiv ℝ B) u₂)‖ ≤
        |ρ| * (MB * ‖u₁ - u₂‖ ^ α) :=
      (ContinuousLinearMap.opNorm_smul_le ρ _).trans <| by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hB2 (abs_nonneg ρ)
    have h1 := (norm_sub_le (E := E →L[ℝ] E →L[ℝ] ℝ) _ _).trans (add_le_add hA2 hB2_abs)
    calc ‖fderiv ℝ (fderiv ℝ A) u₁ - fderiv ℝ (fderiv ℝ A) u₂ -
          ρ • (fderiv ℝ (fderiv ℝ B) u₁ - fderiv ℝ (fderiv ℝ B) u₂)‖
        ≤ MA * ‖u₁ - u₂‖ ^ α + |ρ| * (MB * ‖u₁ - u₂‖ ^ α) := h1
      _ = (MA + |ρ| * MB) * ‖u₁ - u₂‖ ^ α := by ring
      _ ≤ (MA + |ρ| * MB + 1) * ‖u₁ - u₂‖ ^ α :=
          mul_le_mul_of_nonneg_right (by linarith) hpow_nn

private theorem jeanjean_step1_paths {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {j : E →L[ℝ] H} {μ : ℝ} {w₁ w₂ : E} (hne : (sphereMountainPassPaths j μ w₁ w₂).Nonempty)
    {A B : E → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hB_nn : ∀ u ∈ hilbertSphere j μ, 0 ≤ B u)
    (hcoer : ∀ M : ℝ, ∃ R > 0, ∀ u ∈ hilbertSphere j μ, R ≤ ‖u‖ → M ≤ A u ∨ M ≤ B u)
    {a b ρ : ℝ} (hρ : ρ ∈ Ioo a b) (ha_pos : 0 < a)
    (hdiff : DifferentiableAt ℝ
      (fun r ↦ sphereMountainPassLevel j μ w₁ w₂ (fun u ↦ A u - r * B u)) ρ) :
    let c := fun r ↦ sphereMountainPassLevel j μ w₁ w₂ (fun u ↦ A u - r * B u)
    ∃ (K : ℝ) (ε_seq : ℕ → ℝ) (γ_seq : ℕ → C(Icc (0 : ℝ) 1, E)),
      0 ≤ K ∧ (∀ n, 0 < ε_seq n) ∧ Tendsto ε_seq atTop (𝓝 0) ∧
      (∀ n, γ_seq n ∈ sphereMountainPassPaths j μ w₁ w₂) ∧
      (∀ n (t : Icc (0 : ℝ) 1), A (γ_seq n t) - ρ * B (γ_seq n t) ≤ c ρ + ε_seq n) ∧
      (∀ n (t : Icc (0 : ℝ) 1), c ρ - ε_seq n ≤ A (γ_seq n t) - ρ * B (γ_seq n t) →
        ‖γ_seq n t‖ ≤ K) := by
  intro c
  have hρ_pos : 0 < ρ := ha_pos.trans hρ.1
  let M_B : ℝ := 2 * (-deriv c ρ + 2)
  let M_A : ℝ := |c a| + b * M_B + b + 2
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hcoer (max M_A M_B + 1)
  have hd_lim : Tendsto (fun r ↦ (c ρ - c r) / (ρ - r)) (𝓝[<] ρ) (𝓝 (deriv c ρ)) := by
    have h := hdiff.hasDerivAt.tendsto_slope_zero_left
    have hmap : Tendsto (fun r ↦ r - ρ) (𝓝[<] ρ) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_id.sub tendsto_const_nhds :
          Tendsto (fun r ↦ r - ρ) (𝓝 ρ) (𝓝 (ρ - ρ))).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr; simp; linarith [mem_Iio.mp hr]
    refine (h.comp hmap).congr fun r ↦ ?_
    simp only [Function.comp_def, add_sub_cancel, smul_eq_mul]
    by_cases hne0 : r = ρ
    · simp [hne0]
    · field_simp [sub_ne_zero.mpr hne0, sub_ne_zero.mpr (Ne.symm hne0)]; ring
  have hev : ∀ᶠ r in 𝓝[<] ρ, a < r ∧ (c r - c ρ) / (ρ - r) ≤ -deriv c ρ + 1 := by
    have h1 : ∀ᶠ r in 𝓝[<] ρ, r ∈ Ioo a ρ := Ioo_mem_nhdsLT hρ.1
    have h2 : ∀ᶠ r in 𝓝[<] ρ, deriv c ρ - 1 < (c ρ - c r) / (ρ - r) :=
      hd_lim.eventually (lt_mem_nhds (by linarith))
    filter_upwards [h1, h2] with r hr1 hr2
    refine ⟨hr1.1, ?_⟩
    have hneg : (c r - c ρ) / (ρ - r) = -((c ρ - c r) / (ρ - r)) := by ring
    linarith
  obtain ⟨δ_r, hδr_pos, hδr⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let r_seq : ℕ → ℝ := fun n ↦ ρ - min (δ_r / 2) ((ρ - a) / 2) / (n + 1 : ℝ)
  have hstep_pos : ∀ n, 0 < ρ - r_seq n := fun n ↦ by
    dsimp [r_seq]; rw [sub_sub_cancel]
    exact div_pos (lt_min (by positivity) (by linarith [hρ.1])) (by positivity)
  have hr_props : ∀ n, a < r_seq n ∧ r_seq n < ρ ∧
      c (r_seq n) - c ρ ≤ (-deriv c ρ + 1) * (ρ - r_seq n) := fun n ↦ by
    have hlt : r_seq n < ρ := by linarith [hstep_pos n]
    have hd : dist (r_seq n) ρ < δ_r := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (hstep_pos n)]
      have h1 : min (δ_r / 2) ((ρ - a) / 2) / (n + 1 : ℝ) ≤ min (δ_r / 2) ((ρ - a) / 2) :=
        div_le_self (by linarith [lt_min (half_pos hδr_pos) (half_pos (sub_pos.mpr hρ.1))])
          (by linarith)
      linarith [min_le_left (δ_r / 2) ((ρ - a) / 2)]
    obtain ⟨har, hquot⟩ := hδr ⟨hd, hlt⟩
    exact ⟨har, hlt, (div_le_iff₀ (hstep_pos n)).mp hquot⟩
  have hderiv_nonpos : deriv c ρ ≤ 0 := by
    have hant := antitone_sphereMountainPassLevel hA_cont hB_cont hB_nn hne
    refine le_of_tendsto hd_lim ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hcr : c ρ ≤ c r := hant (mem_Iio.mp hr).le
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [mem_Iio.mp hr])
  let ε_seq : ℕ → ℝ := fun n ↦ (-deriv c ρ + 2) * (ρ - r_seq n)
  have hε_pos : ∀ n, 0 < ε_seq n := fun n ↦ mul_pos (by linarith) (hstep_pos n)
  have hε_tend : Tendsto ε_seq atTop (𝓝 0) := by
    have hstep_eq : (fun n : ℕ ↦ ρ - r_seq n) =
        fun n : ℕ ↦ min (δ_r / 2) ((ρ - a) / 2) * (1 / ((n : ℝ) + 1)) := by
      ext n; dsimp [r_seq]; ring
    have ht0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht1 : Tendsto (fun n ↦ ρ - r_seq n) atTop (𝓝 0) := by
      rw [hstep_eq]
      simpa using ht0.const_mul (min (δ_r / 2) ((ρ - a) / 2))
    simpa using ht1.const_mul (-deriv c ρ + 2)
  have hex_γ : ∀ n, ∃ γ ∈ sphereMountainPassPaths j μ w₁ w₂,
      ∀ t : Icc (0 : ℝ) 1, A (γ t) - r_seq n * B (γ t) ≤ c (r_seq n) + (ρ - r_seq n) := by
    intro n
    have hcont_r : Continuous (fun u ↦ A u - r_seq n * B u) :=
      hA_cont.sub (continuous_const.mul hB_cont)
    have hlt_inf : sInf ((fun γ : C(Icc (0 : ℝ) 1, E) ↦
        sSup (Set.range ((fun u ↦ A u - r_seq n * B u) ∘ γ))) ''
        sphereMountainPassPaths j μ w₁ w₂) < c (r_seq n) + (ρ - r_seq n) := by
      rw [← sphereMountainPassLevel_def]
      exact lt_add_of_pos_right (c (r_seq n)) (hstep_pos n)
    obtain ⟨v, ⟨γ, hγ_mem, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt (hne.image _) hlt_inf
    exact ⟨γ, hγ_mem, fun t ↦ (le_sSup_range_comp hcont_r γ t).trans hv_lt.le⟩
  choose γ_seq hγ_mem hγ_rn using hex_γ
  refine ⟨R₀, ε_seq, γ_seq, hR₀_pos.le, hε_pos, hε_tend, hγ_mem, fun n t ↦ ?_, fun n t hlow ↦ ?_⟩
  · have hsph := (mem_sphereMountainPassPaths_iff.mp (hγ_mem n)).1 t
    have hBn := hB_nn (γ_seq n t) hsph
    have h1 := hγ_rn n t
    have h2 := (hr_props n).2.2
    have h3 : A (γ_seq n t) - ρ * B (γ_seq n t) ≤ A (γ_seq n t) - r_seq n * B (γ_seq n t) := by
      nlinarith [hstep_pos n]
    dsimp [ε_seq]; linarith
  · by_contra! hgt
    have hsph := (mem_sphereMountainPassPaths_iff.mp (hγ_mem n)).1 t
    have hBn := hB_nn (γ_seq n t) hsph
    have h1 := hγ_rn n t
    have h2 := (hr_props n).2.2
    have hB_le : B (γ_seq n t) ≤ M_B := by
      have hmul : (ρ - r_seq n) * B (γ_seq n t) ≤ (ρ - r_seq n) * M_B := by
        have hstep_eq : (ρ - r_seq n) * B (γ_seq n t) =
            (A (γ_seq n t) - r_seq n * B (γ_seq n t)) - (A (γ_seq n t) - ρ * B (γ_seq n t)) := by
          ring
        dsimp [M_B]; dsimp [ε_seq] at hlow
        calc (ρ - r_seq n) * B (γ_seq n t)
            = (A (γ_seq n t) - r_seq n * B (γ_seq n t)) -
                (A (γ_seq n t) - ρ * B (γ_seq n t)) := hstep_eq
          _ ≤ (c (r_seq n) + (ρ - r_seq n)) -
                (c ρ - (-deriv c ρ + 2) * (ρ - r_seq n)) := by linarith
          _ = (c (r_seq n) - c ρ) + (-deriv c ρ + 3) * (ρ - r_seq n) := by ring
          _ ≤ (-deriv c ρ + 1) * (ρ - r_seq n) + (-deriv c ρ + 3) * (ρ - r_seq n) := by linarith
          _ = (ρ - r_seq n) * (2 * (-deriv c ρ + 2)) := by ring
      exact le_of_mul_le_mul_left hmul (hstep_pos n)
    have hant := antitone_sphereMountainPassLevel hA_cont hB_cont hB_nn hne
    have hcr_le : c (r_seq n) ≤ c a := hant (hr_props n).1.le
    have hca_le : c a ≤ |c a| := le_abs_self _
    have hr_le_b : r_seq n ≤ b := (hr_props n).2.1.le.trans hρ.2.le
    have hstep_le_b : ρ - r_seq n ≤ b := by linarith [(hr_props n).1, ha_pos, hρ.2]
    have hA_le : A (γ_seq n t) ≤ M_A := by
      have hrB : r_seq n * B (γ_seq n t) ≤ b * M_B :=
        mul_le_mul hr_le_b hB_le hBn (by linarith [ha_pos, hρ.1, hρ.2])
      dsimp [M_A]; linarith
    rcases hR₀ (γ_seq n t) hsph hgt.le with hA_big | hB_big
    · linarith [le_max_left M_A M_B]
    · linarith [le_max_right M_A M_B]

/-- **Cone-Preserving Struwe–Jeanjean Constrained Monotonicity Trick with Approximate Morse Index
$\le 1$.** Given two real Hilbert spaces `E` and `H`, a bounded linear map `j : E →L[ℝ] H`,
`0 < μ`, endpoints `w₁, w₂ ∈ P` joined in `sphereMountainPassPaths j μ w₁ w₂`, a subset `P ⊆ E`
equipped with a continuous sphere-preserving retraction `R_P : E → E` under which `A` and `B` are
invariant and `‖R_P u‖ ≤ ‖u‖` on `hilbertSphere j μ`, local `α`-Hölder continuity of first and
second derivatives of `A` and `B`, nonnegativity `B ≥ 0` on `hilbertSphere j μ`, coercivity of
`max (A u) (B u)` on `hilbertSphere j μ`, and uniform mountain pass geometry over `[a, b]`
(`0 < a < b`), for Lebesgue-almost every `ρ ∈ Ioo a b` there exist a bounded constrained
Palais–Smale sequence `u : ℕ → E` in `hilbertSphere j μ ∩ P` at level `c(ρ)` and `ζ : ℕ → ℝ` with
`0 < ζ n`, `ζ n → 0`, and `approxConstrainedMorseIndex j (Φ ρ) (u n) (ζ n) ≤ 1`. -/
theorem exists_bounded_ps_seq_approxMorseIndex_le_one_mem
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ)
    {P : Set E} {R_P : E → E} (hR_cont : Continuous R_P)
    (hR_mem : ∀ u ∈ hilbertSphere j μ, R_P u ∈ hilbertSphere j μ ∧ R_P u ∈ P ∧ ‖R_P u‖ ≤ ‖u‖)
    {w₁ w₂ : E} (hw₁ : R_P w₁ = w₁) (hw₂ : R_P w₂ = w₂)
    (hne : (sphereMountainPassPaths j μ w₁ w₂).Nonempty)
    {A B : E → ℝ} {α : ℝ}
    (hA : IsLocallyHolderDeriv A α) (hB : IsLocallyHolderDeriv B α)
    (hA_inv : ∀ u ∈ hilbertSphere j μ, A (R_P u) = A u)
    (hB_inv : ∀ u ∈ hilbertSphere j μ, B (R_P u) = B u)
    (hB_nn : ∀ u ∈ hilbertSphere j μ, 0 ≤ B u)
    (hcoer : ∀ M : ℝ, ∃ R > 0, ∀ u ∈ hilbertSphere j μ, R ≤ ‖u‖ → M ≤ A u ∨ M ≤ B u)
    {a b : ℝ} (ha_pos : 0 < a) (hab : a < b)
    (hmp : ∀ ρ ∈ Icc a b,
      max (A w₁ - ρ * B w₁) (A w₂ - ρ * B w₂) <
        sphereMountainPassLevel j μ w₁ w₂ (fun u ↦ A u - ρ * B u)) :
    ∀ᵐ ρ ∂(volume.restrict (Ioo a b)),
      let Φ : E → ℝ := fun u ↦ A u - ρ * B u
      let c_ρ : ℝ := sphereMountainPassLevel j μ w₁ w₂ Φ
      ∃ (u : ℕ → E) (ζ : ℕ → ℝ),
        (∀ n, u n ∈ hilbertSphere j μ ∧ u n ∈ P) ∧
        Bornology.IsBounded (Set.range u) ∧
        (∀ n, 0 < ζ n) ∧ Tendsto ζ atTop (𝓝 0) ∧
        Tendsto (Φ ∘ u) atTop (𝓝 c_ρ) ∧
        Tendsto (fun n ↦ constrainedDerivNorm j (u n) (fderiv ℝ Φ (u n))) atTop (𝓝 0) ∧
        (∀ n, approxConstrainedMorseIndex j Φ (u n) (ζ n) ≤ 1) := by
  let scale : ℝ := (‖j‖ + 1)⁻¹
  have hscale_pos : 0 < scale := by positivity
  let j' : E →L[ℝ] H := scale • j
  have hj' : ‖j'‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]
    exact (inv_mul_le_iff₀ (by positivity)).mpr (by linarith [norm_nonneg j])
  let μ' : ℝ := scale ^ 2 * μ
  have hμ' : 0 < μ' := by positivity
  have hsph_eq : hilbertSphere j' μ' = hilbertSphere j μ := by
    ext u
    simp only [mem_hilbertSphere_iff, j', μ', smul_apply, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_right_inj' (sq_pos_of_pos hscale_pos).ne'
  have htan_eq : ∀ u : E, hilbertSphereTangent j' u = hilbertSphereTangent j u := fun u ↦ by
    ext v
    simp only [mem_hilbertSphereTangent_iff, j', smul_apply,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    exact mul_eq_zero_iff_left (mul_ne_zero hscale_pos.ne' hscale_pos.ne')
  have hcdn_eq : ∀ u L, constrainedDerivNorm j' u L = constrainedDerivNorm j u L := fun u L ↦ by
    simp only [constrainedDerivNorm_def]
    have hsub : ∀ w : E, w ∈ hilbertSphereTangent j' u ↔ w ∈ hilbertSphereTangent j u := fun w ↦ by
      rw [htan_eq u]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun w ↦ ?_
      have h := (L.comp (hilbertSphereTangent j u).subtypeL).le_opNorm ⟨w.1, (hsub w.1).mp w.2⟩
      simpa using h
    · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun w ↦ ?_
      have h := (L.comp (hilbertSphereTangent j' u).subtypeL).le_opNorm ⟨w.1, (hsub w.1).mpr w.2⟩
      simpa using h
  have hcsd_eq : ∀ φ u v w, u ∈ hilbertSphere j μ →
      constrainedSecondDeriv j' φ u v w = constrainedSecondDeriv j φ u v w :=
    fun φ u v w hu ↦ by
      have hu' : u ∈ hilbertSphere j' μ' := hsph_eq.symm ▸ hu
      rw [constrainedSecondDeriv_def, constrainedSecondDeriv_def,
        mem_hilbertSphere_iff.mp hu', mem_hilbertSphere_iff.mp hu]
      simp only [j', μ', smul_apply, real_inner_smul_left, real_inner_smul_right]
      field_simp [hscale_pos.ne', hμ.ne']
  have hmorse_eq : ∀ φ u θ, u ∈ hilbertSphere j μ →
      approxConstrainedMorseIndex j' φ u θ = approxConstrainedMorseIndex j φ u θ :=
    fun φ u θ hu ↦ by
      rw [approxConstrainedMorseIndex_def, approxConstrainedMorseIndex_def]
      have hT := htan_eq u
      let e : hilbertSphereTangent j' u ≃ₗ[ℝ] hilbertSphereTangent j u := LinearEquiv.ofEq _ _ hT
      rw [← Submodule.enatMorseIndex_comp_linearEquiv _ e]
      congr 1; ext v
      have hv_eq : (e v : E) = v.1 := rfl
      rw [Function.comp_apply, hv_eq, hcsd_eq φ u v.1 v.1 hu]
  have hpaths_eq : sphereMountainPassPaths j' μ' w₁ w₂ = sphereMountainPassPaths j μ w₁ w₂ := by
    simp only [sphereMountainPassPaths_def, hsph_eq]
  have hA_cont := hA.2.2.1.continuous
  have hB_cont := hB.2.2.1.continuous
  let c_fn : ℝ → ℝ := fun r ↦ sphereMountainPassLevel j μ w₁ w₂ (fun u ↦ A u - r * B u)
  have hant := antitone_sphereMountainPassLevel hA_cont hB_cont hB_nn hne
  have hae := ae_differentiableAt_deriv_nonpos_of_antitone (a := a) (b := b) hant
  have _ := hab
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae] with ρ hρ ⟨_, hdiff, _⟩
  dsimp only
  let Φ : E → ℝ := fun u ↦ A u - ρ * B u
  have hΦ_hold : IsLocallyHolderDeriv Φ α := hA.sub_const_mul hB ρ
  have hΦ_cont := hΦ_hold.2.2.1.continuous
  obtain ⟨K, ε_seq, γ_seq, hK_nn, hε_pos, hε_tend, hγ_mem, hγ_up, hγ_K⟩ :=
    jeanjean_step1_paths hne hA_cont hB_cont hB_nn hcoer hρ ha_pos hdiff
  let γ_P : ℕ → C(Icc (0 : ℝ) 1, E) := fun n ↦ ⟨R_P ∘ γ_seq n, hR_cont.comp (γ_seq n).continuous⟩
  have hγP_mem : ∀ n, γ_P n ∈ sphereMountainPassPaths j' μ' w₁ w₂ := fun n ↦ by
    rw [hpaths_eq, mem_sphereMountainPassPaths_iff]
    obtain ⟨hsph, h0, h1⟩ := mem_sphereMountainPassPaths_iff.mp (hγ_mem n)
    refine ⟨fun t ↦ (hR_mem _ (hsph t)).1, ?_, ?_⟩
    · change R_P (γ_seq n ⟨0, left_mem_Icc.mpr zero_le_one⟩) = w₁
      rw [h0, hw₁]
    · change R_P (γ_seq n ⟨1, right_mem_Icc.mpr zero_le_one⟩) = w₂
      rw [h1, hw₂]
  have hΦ_inv : ∀ u ∈ hilbertSphere j μ, Φ (R_P u) = Φ u := fun u hu ↦ by
    dsimp [Φ]; rw [hA_inv u hu, hB_inv u hu]
  have hmp_ρ : max (Φ w₁) (Φ w₂) < c_fn ρ := hmp ρ (Ioo_subset_Icc_self hρ)
  obtain ⟨ε₀, hε₀_pos, hdef⟩ :=
    exists_ps_morse_point_along_path hj' hμ' hΦ_hold hmp_ρ hK_nn
  obtain ⟨N₁, hN₁⟩ := (hε_tend.eventually (ge_mem_nhds hε₀_pos)).exists_forall_of_atTop
  have hsub_step : ∀ k : ℕ, ∃ t : Icc (0 : ℝ) 1,
      c_fn ρ - ε_seq (k + N₁) ≤ Φ (γ_P (k + N₁) t) ∧
      constrainedDerivNorm j' (γ_P (k + N₁) t) (fderiv ℝ Φ (γ_P (k + N₁) t)) ≤
        ε_seq (k + N₁) ^ (α / (2 * (α + 2))) ∧
      approxConstrainedMorseIndex j' Φ (γ_P (k + N₁) t)
        (ε_seq (k + N₁) ^ (α / (2 * (α + 2)))) ≤ 1 := fun k ↦ by
    refine hdef (ε_seq (k + N₁)) (hε_pos _) (hN₁ (k + N₁) (Nat.le_add_left N₁ k))
      (γ_P (k + N₁)) (hγP_mem _) (fun t ↦ ?_) (fun t hge ↦ ?_) (fun γ' hγ' ↦ ?_)
    · have hs := (mem_sphereMountainPassPaths_iff.mp (hγ_mem (k + N₁))).1 t
      dsimp [γ_P]; rw [hΦ_inv _ hs]; exact hγ_up (k + N₁) t
    · have hs := (mem_sphereMountainPassPaths_iff.mp (hγ_mem (k + N₁))).1 t
      dsimp [γ_P] at hge ⊢
      rw [hΦ_inv _ hs] at hge
      exact (hR_mem _ hs).2.2.trans (hγ_K (k + N₁) t hge)
    · rw [hpaths_eq] at hγ'
      exact sphereMountainPassLevel_le_sSup hΦ_cont hγ'
  choose t_sub ht_low ht_cdn ht_morse using hsub_step
  let u : ℕ → E := fun k ↦ γ_P (k + N₁) (t_sub k)
  let ε_k : ℕ → ℝ := fun k ↦ ε_seq (k + N₁)
  let ζ : ℕ → ℝ := fun k ↦ ε_k k ^ (α / (2 * (α + 2)))
  have hα_exp : 0 < α / (2 * (α + 2)) := by have := hA.1; positivity
  have hεk_tend : Tendsto ε_k atTop (𝓝 0) := hε_tend.comp (tendsto_add_atTop_nat N₁)
  have hζ_pos : ∀ k, 0 < ζ k := fun k ↦ Real.rpow_pos_of_pos (hε_pos (k + N₁)) _
  have hζ_tend : Tendsto ζ atTop (𝓝 0) := by
    simpa [ζ, Real.zero_rpow hα_exp.ne'] using hεk_tend.rpow_const (Or.inr hα_exp.le)
  have hu_mem : ∀ k, u k ∈ hilbertSphere j μ ∧ u k ∈ P := fun k ↦ by
    have hs := (mem_sphereMountainPassPaths_iff.mp (hγ_mem (k + N₁))).1 (t_sub k)
    exact ⟨(hR_mem _ hs).1, (hR_mem _ hs).2.1⟩
  have hu_norm : ∀ k, ‖u k‖ ≤ K := fun k ↦ by
    have hs := (mem_sphereMountainPassPaths_iff.mp (hγ_mem (k + N₁))).1 (t_sub k)
    have hlow := ht_low k
    dsimp [γ_P] at hlow
    rw [hΦ_inv _ hs] at hlow
    exact (hR_mem _ hs).2.2.trans (hγ_K (k + N₁) (t_sub k) hlow)
  have hu_bdd : Bornology.IsBounded (Set.range u) :=
    (Metric.isBounded_closedBall (x := (0 : E)) (r := K)).subset <|
      Set.range_subset_iff.mpr fun k ↦ mem_closedBall_zero_iff.mpr (hu_norm k)
  have hΦ_tend : Tendsto (Φ ∘ u) atTop (𝓝 (c_fn ρ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hεk_tend
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    have hlow := ht_low k
    have hs := (mem_sphereMountainPassPaths_iff.mp (hγ_mem (k + N₁))).1 (t_sub k)
    have hup : Φ (u k) ≤ c_fn ρ + ε_k k := by
      change Φ (R_P (γ_seq (k + N₁) (t_sub k))) ≤ c_fn ρ + ε_k k
      rw [hΦ_inv _ hs]; exact hγ_up (k + N₁) (t_sub k)
    exact ⟨by dsimp [Function.comp_def]; linarith, by dsimp [Function.comp_def]; linarith⟩
  have hcdn_tend : Tendsto (fun k ↦ constrainedDerivNorm j (u k) (fderiv ℝ Φ (u k))) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ constrainedDerivNorm_nonneg j (u k) _)
      (fun k ↦ by rw [← hcdn_eq]; exact ht_cdn k) hζ_tend
  exact ⟨u, ζ, hu_mem, hu_bdd, hζ_pos, hζ_tend, hΦ_tend, hcdn_tend,
    fun k ↦ by rw [← hmorse_eq Φ (u k) (ζ k) (hu_mem k).1]; exact ht_morse k⟩

/-- **Struwe–Jeanjean Constrained Monotonicity Trick with Approximate Morse Index $\le 1$.**
Specialization of
`PaperLib.CalculusOfVariations.exists_bounded_ps_seq_approxMorseIndex_le_one_mem` to `P = Set.univ`
and `R_P = id`. -/
theorem exists_bounded_ps_seq_approxMorseIndex_le_one
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →L[ℝ] H) {μ : ℝ} (hμ : 0 < μ)
    {w₁ w₂ : E} (hne : (sphereMountainPassPaths j μ w₁ w₂).Nonempty)
    {A B : E → ℝ} {α : ℝ}
    (hA : IsLocallyHolderDeriv A α) (hB : IsLocallyHolderDeriv B α)
    (hB_nn : ∀ u ∈ hilbertSphere j μ, 0 ≤ B u)
    (hcoer : ∀ M : ℝ, ∃ R > 0, ∀ u ∈ hilbertSphere j μ, R ≤ ‖u‖ → M ≤ A u ∨ M ≤ B u)
    {a b : ℝ} (ha_pos : 0 < a) (hab : a < b)
    (hmp : ∀ ρ ∈ Icc a b,
      max (A w₁ - ρ * B w₁) (A w₂ - ρ * B w₂) <
        sphereMountainPassLevel j μ w₁ w₂ (fun u ↦ A u - ρ * B u)) :
    ∀ᵐ ρ ∂(volume.restrict (Ioo a b)),
      let Φ : E → ℝ := fun u ↦ A u - ρ * B u
      let c_ρ : ℝ := sphereMountainPassLevel j μ w₁ w₂ Φ
      ∃ (u : ℕ → E) (ζ : ℕ → ℝ),
        (∀ n, u n ∈ hilbertSphere j μ) ∧
        Bornology.IsBounded (Set.range u) ∧
        (∀ n, 0 < ζ n) ∧ Tendsto ζ atTop (𝓝 0) ∧
        Tendsto (Φ ∘ u) atTop (𝓝 c_ρ) ∧
        Tendsto (fun n ↦ constrainedDerivNorm j (u n) (fderiv ℝ Φ (u n))) atTop (𝓝 0) ∧
        (∀ n, approxConstrainedMorseIndex j Φ (u n) (ζ n) ≤ 1) := by
  filter_upwards [exists_bounded_ps_seq_approxMorseIndex_le_one_mem j hμ (P := Set.univ)
    (R_P := id) continuous_id (fun u hu ↦ ⟨hu, trivial, le_rfl⟩) rfl rfl hne hA hB
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hB_nn hcoer ha_pos hab hmp] with ρ hρ
  rcases hρ with ⟨u, ζ, hu_mem, hu_bdd, hζ_pos, hζ_tend, hΦ, hcdn, hm⟩
  exact ⟨u, ζ, fun n ↦ (hu_mem n).1, hu_bdd, hζ_pos, hζ_tend, hΦ, hcdn, hm⟩

/-- **Lower Semicontinuity of Approximate Constrained Morse Index Along Convergent Sequences.**
If `φ : E → ℝ` satisfies `IsLocallyHolderDeriv φ α`, `u n ∈ hilbertSphere j μ` converges to `u₀`,
`0 < ζ n`, `ζ n → 0`, and `approxConstrainedMorseIndex j φ (u n) (ζ n) ≤ 1` for all `n`, then
`u₀ ∈ hilbertSphere j μ` and `approxConstrainedMorseIndex j φ u₀ 0 ≤ 1`. -/
theorem approxConstrainedMorseIndex_zero_le_one_of_tendsto
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {j : E →L[ℝ] H} {μ : ℝ} (hμ : 0 < μ)
    {φ : E → ℝ} {α : ℝ} (hφ : IsLocallyHolderDeriv φ α)
    {u : ℕ → E} {u₀ : E} {ζ : ℕ → ℝ}
    (hu_sph : ∀ n, u n ∈ hilbertSphere j μ) (hu_lim : Tendsto u atTop (𝓝 u₀))
    (hζ_tend : Tendsto ζ atTop (𝓝 0))
    (hmorse : ∀ n, approxConstrainedMorseIndex j φ (u n) (ζ n) ≤ 1) :
    u₀ ∈ hilbertSphere j μ ∧ approxConstrainedMorseIndex j φ u₀ 0 ≤ 1 := by
  have hu₀_sph : u₀ ∈ hilbertSphere j μ :=
    (isClosed_hilbertSphere j μ).mem_of_tendsto hu_lim (Eventually.of_forall hu_sph)
  refine ⟨hu₀_sph, ?_⟩
  by_contra! hgt
  have h2 : (2 : ℕ∞) ≤ approxConstrainedMorseIndex j φ u₀ 0 := Order.add_one_le_of_lt hgt
  obtain ⟨W, hW_le, hW_fd, hW_rank, hW_neg⟩ :=
    exists_finrank_two_isNegDefOn_of_two_le_approxConstrainedMorseIndex h2
  have hcomp_S : IsCompact (Metric.sphere (0 : W) 1) := isCompact_sphere 0 1
  have hne_S : (Metric.sphere (0 : W) 1).Nonempty := by
    let bW := Module.finBasis ℝ W
    have hb0 : bW ⟨0, by omega⟩ ≠ 0 := bW.ne_zero _
    refine ⟨‖bW ⟨0, by omega⟩‖⁻¹ • bW ⟨0, by omega⟩, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.mpr hb0), inv_mul_cancel₀ (norm_pos_iff.mpr hb0).ne']
  have hQ_cont : Continuous (fun w : W ↦ constrainedSecondDeriv j φ u₀ w.1 w.1) := by
    have hB_cont : Continuous (fun w : W ↦ fderiv ℝ (fderiv ℝ φ) u₀ w.1 w.1) :=
      (fderiv ℝ (fderiv ℝ φ) u₀).continuous₂.comp₂ continuous_subtype_val continuous_subtype_val
    have hJ_cont : Continuous (fun w : W ↦ (fderiv ℝ φ u₀ u₀ / ‖j u₀‖ ^ 2) * ⟪j w.1, j w.1⟫_ℝ) :=
      continuous_const.mul (Continuous.inner (j.continuous.comp continuous_subtype_val)
        (j.continuous.comp continuous_subtype_val))
    simp_rw [constrainedSecondDeriv_def]
    exact hB_cont.sub hJ_cont
  obtain ⟨w_max, hw_max_mem, hw_max_ge⟩ := hcomp_S.exists_isMaxOn hne_S hQ_cont.continuousOn
  have hw_max_norm : ‖(w_max : E)‖ = 1 := mem_sphere_zero_iff_norm.mp hw_max_mem
  have hw_max_ne : (w_max : E) ≠ 0 := fun h ↦ by simp [h] at hw_max_norm
  let β : ℝ := -(constrainedSecondDeriv j φ u₀ w_max.1 w_max.1) / 2
  have hβ_pos : 0 < β := by
    have hneg := hW_neg w_max.1 w_max.2 hw_max_ne
    simp only [zero_mul, add_zero] at hneg
    dsimp [β]; linarith
  have hW_unif : ∀ w ∈ W, ‖w‖ = 1 → constrainedSecondDeriv j φ u₀ w w ≤ -2 * β := fun w hw hwn ↦ by
    have hmem : (⟨w, hw⟩ : W) ∈ Metric.sphere (0 : W) 1 := mem_sphere_zero_iff_norm.mpr hwn
    have hle : constrainedSecondDeriv j φ u₀ w w ≤
        constrainedSecondDeriv j φ u₀ w_max.1 w_max.1 := hw_max_ge hmem
    dsimp [β]; linarith
  let scale : ℝ := (‖j‖ + 1)⁻¹
  have hscale_pos : 0 < scale := by positivity
  let j' : E →L[ℝ] H := scale • j
  have hj' : ‖j'‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]
    exact (inv_mul_le_iff₀ (by positivity)).mpr (by linarith [norm_nonneg j])
  let μ' : ℝ := scale ^ 2 * μ
  have hμ' : 0 < μ' := by positivity
  have hsph_eq : hilbertSphere j' μ' = hilbertSphere j μ := by
    ext x
    simp only [mem_hilbertSphere_iff, j', μ', smul_apply, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_right_inj' (sq_pos_of_pos hscale_pos).ne'
  have htan_eq : ∀ x : E, hilbertSphereTangent j' x = hilbertSphereTangent j x := fun x ↦ by
    ext v
    simp only [mem_hilbertSphereTangent_iff, j', smul_apply,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    exact mul_eq_zero_iff_left (mul_ne_zero hscale_pos.ne' hscale_pos.ne')
  have hcsd_eq : ∀ x v w, x ∈ hilbertSphere j μ →
      constrainedSecondDeriv j' φ x v w = constrainedSecondDeriv j φ x v w := fun x v w hx ↦ by
    have hx' : x ∈ hilbertSphere j' μ' := hsph_eq.symm ▸ hx
    rw [constrainedSecondDeriv_def, constrainedSecondDeriv_def,
      mem_hilbertSphere_iff.mp hx', mem_hilbertSphere_iff.mp hx]
    simp only [j', μ', smul_apply, real_inner_smul_left, real_inner_smul_right]
    field_simp [hscale_pos.ne', hμ.ne']
  let K : ℝ := ‖u₀‖ + 1
  obtain ⟨M, L₀, H₀, hM_pos, hL₀_pos, hH₀_pos, hM, hLH⟩ :=
    isLocallyHolderDeriv_ball_bounds hφ (by positivity : 0 < K + 1)
  let C_P : ℝ := (K + 1) / μ' + 1
  let C₃ : ℝ := 4 * M + 3 * H₀ * C_P + 4 * (M * (K + 1) + L₀) / μ' +
    3 * L₀ * (K + 1) * C_P / μ' + 1
  have hα_pos := hφ.1; have hα_le := hφ.2.1
  let η : ℝ := min (1 / 2) (min (1 / (2 * C_P)) ((β / (2 * C₃)) ^ (1 / α)))
  have hη_pos : 0 < η := lt_min (by positivity)
    (lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hη_rpow : η ≤ η ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hη_pos.le hη_le1 hα_pos.le hα_le
  have hη_CP : C_P * η ≤ 1 / 2 := by
    have hc : η ≤ 1 / (2 * C_P) := (min_le_right _ _).trans (min_le_left _ _)
    have hCP_pos : (0 : ℝ) < C_P := by positivity
    calc C_P * η ≤ C_P * (1 / (2 * C_P)) := mul_le_mul_of_nonneg_left hc hCP_pos.le
      _ = 1 / 2 := by field_simp [hCP_pos.ne']
  have hη_C₃ : C₃ * η ^ α ≤ β / 2 := by
    have hc : η ≤ (β / (2 * C₃)) ^ (1 / α) := (min_le_right _ _).trans (min_le_right _ _)
    have hpow : η ^ α ≤ β / (2 * C₃) :=
      (Real.rpow_le_rpow hη_pos.le hc hα_pos.le).trans_eq <| by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hC₃_pos : (0 : ℝ) < C₃ := by positivity
    calc C₃ * η ^ α ≤ C₃ * (β / (2 * C₃)) := mul_le_mul_of_nonneg_left hpow hC₃_pos.le
      _ = β / 2 := by field_simp [hC₃_pos.ne']
  have hev_u : ∀ᶠ n in atTop, ‖u n - u₀‖ < η := by
    simpa [dist_eq_norm] using hu_lim.eventually (Metric.ball_mem_nhds u₀ hη_pos)
  have hev_ζ : ∀ᶠ n in atTop, ζ n < β / 4 := hζ_tend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hn_u, hn_ζ⟩ := (hev_u.and hev_ζ).exists
  have hun_bd : ‖u n‖ ≤ K + 1 := by
    have h := norm_sub_le_norm_sub_add_norm_sub (u n) u₀ 0
    simp only [sub_zero] at h; dsimp [K]; linarith [hn_u.le, hη_le1]
  have hu₀_bd : ‖u₀‖ ≤ K + 1 := by dsimp [K]; linarith
  let P_n : E →L[ℝ] E := obliqueProjCLM j' μ' (u n)
  have hPn_inj : ∀ w ∈ W, P_n w = 0 → w = 0 := fun w hw h0 ↦ by
    by_contra hw_ne
    let w₁ : E := ‖w‖⁻¹ • w
    have hw₁_n : ‖w₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw_ne),
        inv_mul_cancel₀ (norm_pos_iff.mpr hw_ne).ne']
    have hw₁_tan : w₁ ∈ hilbertSphereTangent j' u₀ := by
      rw [htan_eq]; exact Submodule.smul_mem _ _ (hW_le hw)
    have hP0 : obliqueProj j' μ' (u n) w₁ = 0 := by
      rw [← obliqueProjCLM_apply]; dsimp [w₁]; rw [map_smul, h0, smul_zero]
    have hsub := obliqueProj_sub_norm_le hj' hμ' hw₁_tan hw₁_n (x := u n)
    have hdiv : ‖u n‖ / μ' ≤ C_P := by
      dsimp [C_P]; linarith [div_le_div_of_nonneg_right hun_bd hμ'.le]
    have hle : ‖obliqueProj j' μ' (u n) w₁ - w₁‖ ≤ 1 / 2 :=
      (hsub.trans (mul_le_mul hdiv hn_u.le (norm_nonneg _) (by positivity))).trans hη_CP
    rw [hP0, zero_sub, norm_neg, hw₁_n] at hle
    linarith
  let T_n := hilbertSphereTangent j (u n)
  have hPn_mem : ∀ w : W, P_n w.1 ∈ T_n := fun w ↦ by
    change P_n w.1 ∈ hilbertSphereTangent j (u n)
    rw [← htan_eq (u n), obliqueProjCLM_apply, obliqueProj_def]
    exact sub_inner_div_smul_mem_hilbertSphereTangent hμ' (hsph_eq.symm ▸ hu_sph n) w.1
  let f_lin : W →ₗ[ℝ] T_n :=
    { toFun := fun w ↦ ⟨P_n w.1, hPn_mem w⟩
      map_add' := fun w₁ w₂ ↦ by ext; simp [map_add]
      map_smul' := fun r w ↦ by ext; simp [map_smul] }
  have hf_inj : Function.Injective f_lin := fun w₁ w₂ heq ↦ by
    have hsub : P_n (w₁.1 - w₂.1) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val heq
    exact Subtype.ext (sub_eq_zero.mp (hPn_inj _ (W.sub_mem w₁.2 w₂.2) hsub))
  let Y : Submodule ℝ T_n := LinearMap.range f_lin
  have hY_fd : FiniteDimensional ℝ Y := Module.Finite.range f_lin
  have hY_rank : Module.finrank ℝ Y = 2 := (LinearMap.finrank_range_of_inj hf_inj).trans hW_rank
  have hY_neg : Y.IsNegDefOn
      (fun v : T_n ↦ constrainedSecondDeriv j φ (u n) v.1 v.1 + ζ n * ‖v.1‖ ^ 2) := by
    rintro _ ⟨w, rfl⟩ hv_ne
    have hw_ne : w.1 ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext (by dsimp [f_lin]; rw [h0, map_zero]))
    have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr hw_ne
    let w₁ : E := ‖w.1‖⁻¹ • w.1
    have hw₁_mem : w₁ ∈ W := W.smul_mem _ w.2
    have hw₁_n : ‖w₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
    have hw₁_tan : w₁ ∈ hilbertSphereTangent j' u₀ := by rw [htan_eq]; exact hW_le hw₁_mem
    have hv'_sub : ‖obliqueProj j' μ' (u n) w₁ - w₁‖ ≤ C_P * η := by
      have h1 := obliqueProj_sub_norm_le hj' hμ' hw₁_tan hw₁_n (x := u n)
      have hdiv : ‖u n‖ / μ' ≤ C_P := by
        dsimp [C_P]; linarith [div_le_div_of_nonneg_right hun_bd hμ'.le]
      exact h1.trans (mul_le_mul hdiv hn_u.le (norm_nonneg _) (by positivity))
    have hv'_bd : ‖obliqueProj j' μ' (u n) w₁‖ ≤ 2 := by
      have := norm_sub_norm_le (obliqueProj j' μ' (u n) w₁) w₁
      linarith [hw₁_n]
    have hC₃_le : 4 * M + 3 * H₀ * C_P +
        (4 * (M * (K + 1) + L₀) / μ' + 3 * L₀ * (K + 1) * C_P / μ') ≤ C₃ := by
      dsimp [C₃]; linarith
    have hstab := constrainedSecondDeriv_obliqueProj_sub_le hj' hμ' hα_pos hM_pos hL₀_pos hH₀_pos
      hη_pos hη_rpow hM hLH hC₃_le (hsph_eq.symm ▸ hu_sph n) (hsph_eq.symm ▸ hu₀_sph)
      hun_bd hu₀_bd hn_u.le hw₁_n hv'_sub hv'_bd
    rw [hcsd_eq (u n) _ _ (hu_sph n), hcsd_eq u₀ _ _ hu₀_sph] at hstab
    have hcsd_unit : constrainedSecondDeriv j φ (u n) (P_n w₁) (P_n w₁) +
        ζ n * ‖P_n w₁‖ ^ 2 < 0 := by
      rw [show P_n w₁ = obliqueProj j' μ' (u n) w₁ from obliqueProjCLM_apply j' μ' (u n) w₁]
      have h1 := (le_abs_self _).trans (hstab.trans hη_C₃)
      have h2 := hW_unif w₁ hw₁_mem hw₁_n
      have hsq : ‖obliqueProj j' μ' (u n) w₁‖ ^ 2 ≤ 4 :=
        (pow_le_pow_left₀ (norm_nonneg _) hv'_bd 2).trans_eq (by norm_num)
      have hζ_term : ζ n * ‖obliqueProj j' μ' (u n) w₁‖ ^ 2 < β := by
        by_cases hζ0 : ζ n ≤ 0
        · linarith [mul_nonpos_of_nonpos_of_nonneg hζ0 (sq_nonneg (‖obliqueProj j' μ' (u n) w₁‖))]
        · push Not at hζ0
          calc ζ n * ‖obliqueProj j' μ' (u n) w₁‖ ^ 2 ≤ ζ n * 4 :=
                mul_le_mul_of_nonneg_left hsq hζ0.le
            _ < (β / 4) * 4 := mul_lt_mul_of_pos_right hn_ζ (by norm_num)
            _ = β := by ring
      linarith
    have hw_scale : P_n w.1 = ‖w.1‖ • P_n w₁ := by
      change P_n w.1 = ‖w.1‖ • P_n (‖w.1‖⁻¹ • w.1)
      rw [map_smul, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    change constrainedSecondDeriv j φ (u n) (P_n w.1) (P_n w.1) + ζ n * ‖P_n w.1‖ ^ 2 < 0
    rw [hw_scale, constrainedSecondDeriv_smul_self, norm_smul, Real.norm_eq_abs,
      abs_of_pos hw_pos, mul_pow]
    have hrew : ‖w.1‖ ^ 2 * constrainedSecondDeriv j φ (u n) (P_n w₁) (P_n w₁) +
        ζ n * (‖w.1‖ ^ 2 * ‖P_n w₁‖ ^ 2) =
        ‖w.1‖ ^ 2 * (constrainedSecondDeriv j φ (u n) (P_n w₁) (P_n w₁) +
          ζ n * ‖P_n w₁‖ ^ 2) := by ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hw_pos) hcsd_unit
  have hle_morse : (2 : ℕ∞) ≤ approxConstrainedMorseIndex j φ (u n) (ζ n) := by
    rw [← Nat.cast_two, ← hY_rank, approxConstrainedMorseIndex_def]
    exact Submodule.finrank_le_enatMorseIndex_of_isNegDefOn hY_neg
  exact absurd (hle_morse.trans (hmorse n)) (by decide)

/-- **Domain-authentic witness on `EuclideanSpace ℝ (Fin 3)`.**
On `E = H = EuclideanSpace ℝ (Fin 3)` with `j = id` and `μ = 1`, the `C²` functionals
`A u = 1 - (u 0)² + ‖u‖²` and `B u = (u 0)²` satisfy all hypotheses of
`PaperLib.CalculusOfVariations.exists_bounded_ps_seq_approxMorseIndex_le_one` over `[1/4, 1/2]`
between the antipodal endpoints `w₁ = (1, 0, 0)` and `w₂ = (-1, 0, 0)` on the unit sphere, yielding
for almost every `ρ ∈ Ioo (1/4) (1/2)` a bounded constrained Palais–Smale sequence with approximate
constrained Morse index at most `1`. -/
theorem exists_constrainedMonotonicity_witness_euclidean_fin_three :
    let E := EuclideanSpace ℝ (Fin 3)
    let j : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let w₁ : E := EuclideanSpace.single 0 1
    let w₂ : E := EuclideanSpace.single 0 (-1)
    let A : E → ℝ := fun u ↦ 1 + ‖u‖ ^ 2 - (u 0) ^ 2
    let B : E → ℝ := fun u ↦ (u 0) ^ 2
    w₁ ∈ hilbertSphere j 1 ∧ w₂ ∈ hilbertSphere j 1 ∧
    (sphereMountainPassPaths j 1 w₁ w₂).Nonempty ∧
    IsLocallyHolderDeriv A 1 ∧ IsLocallyHolderDeriv B 1 ∧
    ∀ᵐ ρ ∂(volume.restrict (Ioo (1 / 4 : ℝ) (1 / 2))),
      ∃ (u : ℕ → E) (ζ : ℕ → ℝ),
        (∀ n, u n ∈ hilbertSphere j 1) ∧
        Bornology.IsBounded (Set.range u) ∧
        (∀ n, 0 < ζ n) ∧ Tendsto ζ atTop (𝓝 0) ∧
        Tendsto ((fun x ↦ A x - ρ * B x) ∘ u) atTop
          (𝓝 (sphereMountainPassLevel j 1 w₁ w₂ (fun x ↦ A x - ρ * B x))) ∧
        Tendsto (fun n ↦
          constrainedDerivNorm j (u n) (fderiv ℝ (fun x ↦ A x - ρ * B x) (u n))) atTop (𝓝 0) ∧
        (∀ n, approxConstrainedMorseIndex j (fun x ↦ A x - ρ * B x) (u n) (ζ n) ≤ 1) := by
  intro E j w₁ w₂ A B
  let π₀ : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hsingle_norm : ∀ (i : Fin 3) (r : ℝ), ‖EuclideanSpace.single i r‖ = |r| := fun i r ↦ by
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ k : Fin 3, ‖(EuclideanSpace.single i r : E) k‖ ^ 2 = r ^ 2 := by
      simp [PiLp.single_apply]
    rw [hsum, Real.sqrt_sq_eq_abs]
  have hw₁_sph : w₁ ∈ hilbertSphere j 1 := by
    rw [mem_hilbertSphere_iff]; dsimp [j]; rw [hsingle_norm 0 1]; norm_num
  have hw₂_sph : w₂ ∈ hilbertSphere j 1 := by
    rw [mem_hilbertSphere_iff]; dsimp [j]; rw [hsingle_norm 0 (-1)]; norm_num
  let e₁ : E := EuclideanSpace.single 1 1
  have he₁_norm : ‖e₁‖ = 1 := by rw [hsingle_norm 1 1]; norm_num
  have hw₁_norm : ‖w₁‖ = 1 := by rw [hsingle_norm 0 1]; norm_num
  have hw₂_norm : ‖w₂‖ = 1 := by rw [hsingle_norm 0 (-1)]; norm_num
  have hw₁_e₁ : ⟪w₁, e₁⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [e₁]
  let γ₀ : C(Icc (0 : ℝ) 1, E) :=
    ⟨fun t ↦ Real.cos (Real.pi * (t : ℝ)) • w₁ + Real.sin (Real.pi * (t : ℝ)) • e₁, by fun_prop⟩
  have hγ₀_mem : γ₀ ∈ sphereMountainPassPaths j 1 w₁ w₂ := by
    rw [mem_sphereMountainPassPaths_iff]
    refine ⟨fun t ↦ ?_, by simp [γ₀], ?_⟩
    · rw [mem_hilbertSphere_iff]
      dsimp [j, γ₀]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, hw₁_e₁, mul_zero, mul_zero, mul_zero, add_zero,
        mul_pow, mul_pow, sq_abs, sq_abs, hw₁_norm, he₁_norm, one_pow, mul_one, mul_one,
        Real.cos_sq_add_sin_sq]
    · simp only [γ₀, ContinuousMap.coe_mk, mul_one, Real.cos_pi, Real.sin_pi, zero_smul, add_zero,
        neg_one_smul]
      ext i
      change -(w₁ i) = w₂ i
      simp only [w₁, w₂, PiLp.single_apply]
      split_ifs <;> ring
  have hB_eq : B = fun u ↦ (π₀ u) ^ 2 := rfl
  have hB_fd1 : ∀ x : E, HasFDerivAt B ((2 * π₀ x) • π₀) x := fun x ↦ by
    have h1 := (π₀.hasFDerivAt (x := x)).pow 2
    convert h1 using 1
    ext v
    simp only [smul_apply, smul_eq_mul, two_smul]
    ring
  have hB_fd2 : ∀ x : E, HasFDerivAt (fderiv ℝ B)
      (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) ((2 : ℝ) • π₀) π₀) x := fun x ↦ by
    rw [show fderiv ℝ B = fun u : E ↦ ((2 : ℝ) • π₀) u • π₀ by
      ext u v; rw [(hB_fd1 u).fderiv]; simp [mul_assoc]]
    exact (((2 : ℝ) • π₀).smulRight π₀).hasFDerivAt
  have hB_hold : IsLocallyHolderDeriv B 1 := by
    refine ⟨zero_lt_one, le_rfl, (π₀.contDiff.pow 2), fun R _ ↦ ⟨2 * ‖π₀‖ ^ 2 + 1, by positivity,
      fun u₁ u₂ _ _ ↦ ⟨?_, ?_⟩⟩⟩
    · rw [(hB_fd1 u₁).fderiv, (hB_fd1 u₂).fderiv, ← sub_smul, norm_smul, Real.norm_eq_abs,
        Real.rpow_one]
      have h1 : |2 * π₀ u₁ - 2 * π₀ u₂| ≤ 2 * (‖π₀‖ * ‖u₁ - u₂‖) := by
        rw [show 2 * π₀ u₁ - 2 * π₀ u₂ = 2 * π₀ (u₁ - u₂) by rw [map_sub]; ring,
          abs_mul, abs_of_pos zero_lt_two]
        exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ π₀.le_opNorm _)) zero_le_two
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg π₀)
      linarith [mul_nonneg (norm_nonneg (u₁ - u₂)) (sq_nonneg ‖π₀‖), norm_nonneg (u₁ - u₂)]
    · rw [(hB_fd2 u₁).fderiv, (hB_fd2 u₂).fderiv, sub_self, ContinuousLinearMap.opNorm_zero]
      positivity
  have hN_fd1 : ∀ x : E, HasFDerivAt (fun u : E ↦ ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    fun x ↦ by
      convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
      ext v; simp [two_mul]
  let D : E →L[ℝ] StrongDual ℝ E :=
    { toLinearMap := (InnerProductSpace.toDual ℝ E).toLinearMap
      cont := (InnerProductSpace.toDual ℝ E).continuous }
  have hN_fd2 : ∀ x : E, HasFDerivAt (fderiv ℝ (fun u : E ↦ ‖u‖ ^ 2)) ((2 : ℝ) • D) x :=
    fun x ↦ by
      rw [show fderiv ℝ (fun u : E ↦ ‖u‖ ^ 2) = fun u ↦ ((2 : ℝ) • D) u by
        ext u v; rw [(hN_fd1 u).fderiv]; rfl]
      exact ((2 : ℝ) • D).hasFDerivAt
  have hN_hold : IsLocallyHolderDeriv (fun u : E ↦ ‖u‖ ^ 2) 1 := by
    refine ⟨zero_lt_one, le_rfl, contDiff_id.norm_sq ℝ, fun R _ ↦ ⟨3, by positivity,
      fun u₁ u₂ _ _ ↦ ⟨?_, ?_⟩⟩⟩
    · rw [(hN_fd1 u₁).fderiv, (hN_fd1 u₂).fderiv, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos zero_lt_two, Real.rpow_one]
      have hiso : ‖innerSL ℝ u₁ - innerSL ℝ u₂‖ = ‖u₁ - u₂‖ := by
        rw [show innerSL ℝ u₁ - innerSL ℝ u₂ = (InnerProductSpace.toDual ℝ E) (u₁ - u₂) by
          ext v; simp, LinearIsometryEquiv.norm_map]
      rw [hiso]; linarith [norm_nonneg (u₁ - u₂)]
    · rw [(hN_fd2 u₁).fderiv, (hN_fd2 u₂).fderiv, sub_self, ContinuousLinearMap.opNorm_zero]
      positivity
  have hconst_hold : IsLocallyHolderDeriv (fun _ : E ↦ (1 : ℝ)) 1 := by
    refine ⟨zero_lt_one, le_rfl, contDiff_const, fun R _ ↦ ⟨1, zero_lt_one, fun u₁ u₂ _ _ ↦ ?_⟩⟩
    have h1 : ‖fderiv ℝ (fun _ : E ↦ (1 : ℝ)) u₁ - fderiv ℝ (fun _ : E ↦ (1 : ℝ)) u₂‖ ≤
        1 * ‖u₁ - u₂‖ ^ (1 : ℝ) := by
      simp only [fderiv_const_apply, sub_self, norm_zero]
      exact mul_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)
    have h2 : ‖fderiv ℝ (fderiv ℝ (fun _ : E ↦ (1 : ℝ))) u₁ -
        fderiv ℝ (fderiv ℝ (fun _ : E ↦ (1 : ℝ))) u₂‖ ≤ 1 * ‖u₁ - u₂‖ ^ (1 : ℝ) := by
      rw [show fderiv ℝ (fun _ : E ↦ (1 : ℝ)) = fun _ ↦ 0 by ext x v; simp]
      simp only [fderiv_const_apply, sub_self, ContinuousLinearMap.opNorm_zero]
      exact mul_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)
    exact ⟨h1, h2⟩
  have hA_hold : IsLocallyHolderDeriv A 1 := by
    have heq : A = fun u ↦ (1 - (-1 : ℝ) * ‖u‖ ^ 2) - 1 * B u := by ext u; dsimp [A, B]; ring
    rw [heq]
    exact (hconst_hold.sub_const_mul hN_hold (-1)).sub_const_mul hB_hold 1
  have hcoer : ∀ M : ℝ, ∃ R > 0, ∀ u ∈ hilbertSphere j 1, R ≤ ‖u‖ → M ≤ A u ∨ M ≤ B u := by
    intro M
    refine ⟨2, zero_lt_two, fun u hu hR ↦ ?_⟩
    have hu1 : ‖u‖ ^ 2 = 1 := by simpa [mem_hilbertSphere_iff, j] using hu
    nlinarith [norm_nonneg u]
  have hmp : ∀ ρ ∈ Icc (1 / 4 : ℝ) (1 / 2),
      max (A w₁ - ρ * B w₁) (A w₂ - ρ * B w₂) <
        sphereMountainPassLevel j 1 w₁ w₂ (fun u ↦ A u - ρ * B u) := by
    intro ρ hρ
    have hw1_0 : w₁ 0 = 1 := by simp [w₁]
    have hw2_0 : w₂ 0 = -1 := by simp [w₂]
    have hmax : max (A w₁ - ρ * B w₁) (A w₂ - ρ * B w₂) = 1 - ρ := by
      simp [A, B, hw₁_norm, hw₂_norm, hw1_0, hw2_0]
    rw [hmax]
    have hlb : (2 : ℝ) ≤ sphereMountainPassLevel j 1 w₁ w₂ (fun u ↦ A u - ρ * B u) := by
      rw [sphereMountainPassLevel_def]
      refine le_csInf (Nonempty.image _ ⟨γ₀, hγ₀_mem⟩) ?_
      rintro _ ⟨γ, hγ, rfl⟩
      let f0 : ℝ → ℝ := fun t ↦ (γ (projIcc 0 1 zero_le_one t)) 0
      have hf0_cont : ContinuousOn f0 (Icc 0 1) :=
        (π₀.continuous.comp (γ.continuous.comp continuous_projIcc)).continuousOn
      have hf0_0 : f0 0 = 1 := by
        dsimp [f0]
        rw [projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one),
          (mem_sphereMountainPassPaths_iff.mp hγ).2.1, hw1_0]
      have hf0_1 : f0 1 = -1 := by
        dsimp [f0]
        rw [projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one),
          (mem_sphereMountainPassPaths_iff.mp hγ).2.2, hw2_0]
      have hivt : (0 : ℝ) ∈ f0 '' Icc 0 1 :=
        intermediate_value_Icc' zero_le_one hf0_cont ⟨by linarith [hf0_1], by linarith [hf0_0]⟩
      obtain ⟨t_r, ht_mem, ht0⟩ := hivt
      let t_mid : Icc (0 : ℝ) 1 := ⟨t_r, ht_mem⟩
      have ht0' : (γ t_mid) 0 = 0 := by
        have hp : projIcc 0 1 zero_le_one t_r = t_mid := projIcc_of_mem zero_le_one ht_mem
        simpa [f0, hp] using ht0
      have hs_mid : ‖γ t_mid‖ ^ 2 = 1 := by
        simpa [mem_hilbertSphere_iff, j] using (mem_sphereMountainPassPaths_iff.mp hγ).1 t_mid
      have hval : A (γ t_mid) - ρ * B (γ t_mid) = 2 := by
        dsimp [A, B]; rw [hs_mid, ht0']; ring
      have hcont_Φ : Continuous (fun u ↦ A u - ρ * B u) :=
        (hA_hold.sub_const_mul hB_hold ρ).2.2.1.continuous
      exact hval ▸ le_sSup_range_comp hcont_Φ γ t_mid
    linarith [hρ.1]
  exact ⟨hw₁_sph, hw₂_sph, ⟨γ₀, hγ₀_mem⟩, hA_hold, hB_hold,
    exists_bounded_ps_seq_approxMorseIndex_le_one j zero_lt_one ⟨γ₀, hγ₀_mem⟩ hA_hold hB_hold
      (fun u _ ↦ sq_nonneg _) hcoer (by positivity) (by norm_num) hmp⟩

end ConstrainedMonotonicityAndWitnesses

end PaperLib.CalculusOfVariations
