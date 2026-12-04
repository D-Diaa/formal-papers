/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exhaustion-Dominated Convergence with Vanishing Tails

This module develops filter-general exhaustion-dominated convergence theorems for extended-valued
Lebesgue integrals (`lintegral`), Banach-space Bochner integrals (`integral`), and nonnegative real
integrals bounded on each set of a finite-measure exhaustion, together with concrete sharpness
counterexamples on $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \mathcal{L}^1)$, proved under standard
Lean axioms.

Classical dominated convergence requires a single integrable majorant over the entire measure space.
In singular-perturbation and nonlocal problems on unbounded or irregular domains, one instead has a
sequence of measurable subsets $E_0, E_1, \dots \subseteq X$ on each of which the integrands
$F_\alpha$ are eventually dominated, coupled with uniform asymptotic vanishing of the exterior tail
integrals $\limsup_{\alpha \to \mathcal{F}} \int_{X \setminus E_i} \|F_\alpha\|\,d\mu \to 0$ as
$i \to \infty$.

## Main definitions

* `MeasureTheory.takashiSignedPulse`: escaping negative unit-box pulse $-\mathbf{1}_{[n, n + 1]}$.
* `MeasureTheory.takashiOscillatingPulse`: escaping zero-mean dipole pulse
  $\mathbf{1}_{[n, n + 1]} - \mathbf{1}_{[n + 1, n + 2]}$.
* `MeasureTheory.takashiSpreadingPulse`: spreading nonnegative pulse
  $(n + 1)^{-1} \mathbf{1}_{[0, n + 1]}$.

## Main results

* `MeasureTheory.tendsto_setLIntegral_compl_zero_of_exhaustion`: for an increasing exhaustion
  $E_0 \subseteq E_1 \subseteq \cdots$ covering $X$ and a function $F$ with
  $\int_X F\,d\mu \ne \infty$, the exterior tail integrals $\int_{E_i^c} F\,d\mu$ tend to $0$.
* `MeasureTheory.tendsto_lintegral_of_dominated_on_of_tendsto_limsup_compl`: exhaustion-dominated
  convergence for extended-valued Lebesgue integrals along a countably generated filter when both
  $\limsup_{\alpha} \int_{E_i^c} F_\alpha\,d\mu \to 0$ and $\int_{E_i^c} F\,d\mu \to 0$.
* `MeasureTheory.lintegral_lt_top_of_exhaustion_dominated`,
  `MeasureTheory.tendsto_lintegral_of_exhaustion_dominated`: automatic finiteness
  $\int_X F\,d\mu < \infty$ and convergence $\int_X F_\alpha\,d\mu \to \int_X F\,d\mu$ along a
  proper countably generated filter when $E_0 \subseteq E_1 \subseteq \cdots$ exhausts $X$.
* `MeasureTheory.eventually_integrable_of_exhaustion_dominated`,
  `MeasureTheory.integrable_of_exhaustion_dominated`,
  `MeasureTheory.tendsto_integral_norm_sub_of_exhaustion_dominated`,
  `MeasureTheory.tendsto_integral_of_exhaustion_dominated`: exhaustion-dominated Bochner
  integrability, $L^1$ norm convergence $\int_X \|F_\alpha - F\|\,d\mu \to 0$, and Bochner integral
  convergence $\int_X F_\alpha\,d\mu \to \int_X F\,d\mu$.
* `MeasureTheory.integrable_and_tendsto_integral_of_nonneg_of_bounded_on_exhaustion`,
  `MeasureTheory.tendsto_integral_of_nonneg_of_bounded_on_exhaustion`: Takashi's convergence
  criterion for eventually nonnegative real functions eventually bounded by constants $M_i$ on a
  finite-measure exhaustion.
* `MeasureTheory.exists_counterexample_signed_tail_exhaustion`,
  `MeasureTheory.exists_counterexample_oscillating_signed_tail_exhaustion`,
  `MeasureTheory.exists_counterexample_infinite_measure_bounded_exhaustion`: concrete sharpness
  counterexamples on $\mathbb{R}$ refuting signed one-sided/cancelling tail bounds without
  nonnegativity and uniform boundedness on $E_i$ without $\mu(E_i) < \infty$.

## References

* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007, ISBN 978-3-540-34513-8,
  doi:10.1007/978-3-540-34514-5.
* D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser Advanced Texts, Springer, New York, 2013,
  ISBN 978-1-4614-6955-1, doi:10.1007/978-1-4614-6956-8.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, ISBN 978-3-030-61871-1, doi:10.1007/978-3-030-61871-1.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section LIntegral

variable {X Λ : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter Λ}

/-- Along an increasing measurable exhaustion $E_0 \subseteq E_1 \subseteq \cdots$ whose union is
all of $X$, any extended-valued function $F \colon X \to [0, \infty]$ with finite integral
$\int_X F\,d\mu \ne \infty$ has vanishing exterior tail integrals
$\lim_{i \to \infty} \int_{E_i^c} F\,d\mu = 0$. -/
theorem tendsto_setLIntegral_compl_zero_of_exhaustion
    {F : X → ℝ≥0∞} {E : ℕ → Set X}
    (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_mono : Monotone E)
    (hE_union : ⋃ i, E i = univ)
    (hF_fin : ∫⁻ x, F x ∂μ ≠ ∞) :
    Tendsto (fun i ↦ ∫⁻ x in (E i)ᶜ, F x ∂μ) atTop (𝓝 0) := by
  have hsup : ⨆ i, ∫⁻ x in E i, F x ∂μ = ∫⁻ x, F x ∂μ := by
    rw [← setLIntegral_iUnion_of_directed F hE_mono.directed_le, hE_union, setLIntegral_univ]
  have hconv_E : Tendsto (fun i ↦ ∫⁻ x in E i, F x ∂μ) atTop (𝓝 (∫⁻ x, F x ∂μ)) := by
    rw [← hsup]
    exact tendsto_atTop_iSup fun i j hij ↦ lintegral_mono_set (hE_mono hij)
  have hcompl_eq : ∀ i, ∫⁻ x in (E i)ᶜ, F x ∂μ = (∫⁻ x, F x ∂μ) - ∫⁻ x in E i, F x ∂μ := fun i ↦
    setLIntegral_compl (hE_meas i) (ne_top_of_le_ne_top hF_fin (setLIntegral_le_lintegral (E i) F))
  simp_rw [hcompl_eq]
  simpa [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds hconv_E (Or.inl hF_fin)

/-- **Exhaustion-dominated convergence for extended-valued Lebesgue integrals** (general subset
form with explicit limit tail vanishing). Let $F_\alpha, F \colon X \to [0, \infty]$ and let
$(E_i)_{i \in \mathbb{N}}$ be measurable subsets of $X$. Suppose that along a countably generated
filter $l$:
1. $F_\alpha$ is eventually $\mu$-a.e. measurable on each $E_i$, and dominated there eventually
   $\mu$-a.e. by a function $G_i$ with $\int_{E_i} G_i\,d\mu \ne \infty$;
2. for every $i$, $F_\alpha \to F$ $\mu$-a.e. on $E_i$;
3. $\lim_{i \to \infty} \limsup_{\alpha \to l} \int_{E_i^c} F_\alpha\,d\mu = 0$ and
   $\lim_{i \to \infty} \int_{E_i^c} F\,d\mu = 0$.

Then $\int_X F\,d\mu < \infty$ whenever $l$ is nontrivial (or unconditionally from the tail bound
and domination on some $E_i$), and $\lim_{\alpha \to l} \int_X F_\alpha\,d\mu = \int_X F\,d\mu$. -/
theorem tendsto_lintegral_of_dominated_on_of_tendsto_limsup_compl
    [l.IsCountablyGenerated]
    {F_α : Λ → X → ℝ≥0∞} {F : X → ℝ≥0∞} {E : ℕ → Set X}
    (hE_meas : ∀ i, MeasurableSet (E i))
    (hF_meas : ∀ i, ∀ᶠ α in l, AEMeasurable (F_α α) (μ.restrict (E i)))
    (hdom : ∀ i, ∃ G : X → ℝ≥0∞, ∫⁻ x in E i, G x ∂μ ≠ ∞ ∧
      ∀ᶠ α in l, ∀ᵐ x ∂μ.restrict (E i), F_α α x ≤ G x)
    (hlim : ∀ i, ∀ᵐ x ∂μ.restrict (E i), Tendsto (fun α ↦ F_α α x) l (𝓝 (F x)))
    (htail_α : Tendsto (fun i ↦ limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l) atTop (𝓝 0))
    (htail_F : Tendsto (fun i ↦ ∫⁻ x in (E i)ᶜ, F x ∂μ) atTop (𝓝 0)) :
    (l.NeBot → ∫⁻ x, F x ∂μ < ∞) ∧
      Tendsto (fun α ↦ ∫⁻ x, F_α α x ∂μ) l (𝓝 (∫⁻ x, F x ∂μ)) := by
  have hconv_on : ∀ i, Tendsto (fun α ↦ ∫⁻ x in E i, F_α α x ∂μ) l (𝓝 (∫⁻ x in E i, F x ∂μ)) := by
    intro i
    obtain ⟨G, hG_fin, hG_le⟩ := hdom i
    exact tendsto_lintegral_filter_of_dominated_convergence' G (hF_meas i) hG_le hG_fin (hlim i)
  have hF_E_lt_top : l.NeBot → ∀ i, ∫⁻ x in E i, F x ∂μ < ∞ := by
    intro hl i
    obtain ⟨G, hG_fin, hG_le⟩ := hdom i
    have hle : ∀ᶠ α in l, ∫⁻ x in E i, F_α α x ∂μ ≤ ∫⁻ x in E i, G x ∂μ :=
      hG_le.mono fun α hα ↦ lintegral_mono_ae hα
    exact (le_of_tendsto (hconv_on i) hle).trans_lt hG_fin.lt_top
  have hF_lt_top : l.NeBot → ∫⁻ x, F x ∂μ < ∞ := by
    intro hl
    obtain ⟨i, hi⟩ := (htail_F.eventually (gt_mem_nhds zero_lt_one)).exists
    rw [← lintegral_add_compl F (hE_meas i)]
    exact ENNReal.add_lt_top.mpr ⟨hF_E_lt_top hl i, hi.trans_le le_top⟩
  refine ⟨hF_lt_top, ?_⟩
  rcases eq_or_neBot l with rfl | hl
  · exact tendsto_bot
  have hF_fin : ∫⁻ x, F x ∂μ ≠ ∞ := (hF_lt_top hl).ne
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have h_ge : ∀ i, ∫⁻ x in E i, F x ∂μ ≤ liminf (fun α ↦ ∫⁻ x, F_α α x ∂μ) l := by
      intro i
      rw [← (hconv_on i).liminf_eq]
      exact liminf_le_liminf <| .of_forall fun α ↦ setLIntegral_le_lintegral (E i) (F_α α)
    have h_tendsto_E : Tendsto (fun i ↦ ∫⁻ x in E i, F x ∂μ) atTop (𝓝 (∫⁻ x, F x ∂μ)) := by
      have h_eq : ∀ i, ∫⁻ x in E i, F x ∂μ = (∫⁻ x, F x ∂μ) - ∫⁻ x in (E i)ᶜ, F x ∂μ := by
        intro i
        have hc : ∫⁻ x in (E i)ᶜ, F x ∂μ ≠ ∞ :=
          ne_top_of_le_ne_top hF_fin (setLIntegral_le_lintegral (E i)ᶜ F)
        rw [← lintegral_add_compl (μ := μ) F (hE_meas i), ENNReal.add_sub_cancel_right hc]
      simp_rw [h_eq]
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds htail_F (Or.inr ENNReal.zero_ne_top)
    exact le_of_tendsto' h_tendsto_E h_ge
  · have h_le : ∀ i, limsup (fun α ↦ ∫⁻ x, F_α α x ∂μ) l ≤
        (∫⁻ x, F x ∂μ) + limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l := by
      intro i
      have hsplit : (fun α ↦ ∫⁻ x, F_α α x ∂μ) =
          fun α ↦ (∫⁻ x in E i, F_α α x ∂μ) + ∫⁻ x in (E i)ᶜ, F_α α x ∂μ :=
        funext fun α ↦ (lintegral_add_compl (F_α α) (hE_meas i)).symm
      rw [hsplit]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
      have h1 : ∀ᶠ α in l, ∫⁻ x in E i, F_α α x ∂μ ≤ (∫⁻ x in E i, F x ∂μ) + ε / 2 := by
        have hlt : (∫⁻ x in E i, F x ∂μ) < (∫⁻ x in E i, F x ∂μ) + ε / 2 :=
          ENNReal.lt_add_right (hF_E_lt_top hl i).ne hε2.ne'
        exact ((hconv_on i).eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
      by_cases htop : limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l = ∞
      · simp [htop]
      have h2 : ∀ᶠ α in l,
          ∫⁻ x in (E i)ᶜ, F_α α x ∂μ ≤
            limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l + ε / 2 := by
        have hlt : limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l <
            limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l + ε / 2 :=
          ENNReal.lt_add_right htop hε2.ne'
        exact (eventually_lt_of_limsup_lt hlt).mono fun _ h ↦ h.le
      have hsum : ∀ᶠ α in l,
          (∫⁻ x in E i, F_α α x ∂μ) + ∫⁻ x in (E i)ᶜ, F_α α x ∂μ ≤
            (∫⁻ x, F x ∂μ) + limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l + ε := by
        filter_upwards [h1, h2] with α hα1 hα2
        calc
          (∫⁻ x in E i, F_α α x ∂μ) + ∫⁻ x in (E i)ᶜ, F_α α x ∂μ
            ≤ ((∫⁻ x in E i, F x ∂μ) + ε / 2) +
                (limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l + ε / 2) := add_le_add hα1 hα2
          _ = (∫⁻ x in E i, F x ∂μ) + limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l +
                (ε / 2 + ε / 2) := by ac_rfl
          _ = (∫⁻ x in E i, F x ∂μ) + limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l + ε := by
                rw [ENNReal.add_halves]
          _ ≤ (∫⁻ x, F x ∂μ) + limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l + ε :=
                add_le_add (add_le_add (setLIntegral_le_lintegral (E i) F) le_rfl) le_rfl
      exact limsup_le_of_le (by isBoundedDefault) hsum
    have h_rhs : Tendsto
        (fun i ↦ (∫⁻ x, F x ∂μ) + limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l)
        atTop (𝓝 (∫⁻ x, F x ∂μ)) := by
      simpa using tendsto_const_nhds.add htail_α
    exact ge_of_tendsto' h_rhs h_le

/-- **Fatou finiteness under exhaustion tail control.** Let $E_0 \subseteq E_1 \subseteq \cdots$ be
an increasing sequence of subsets with $\bigcup_{i=0}^\infty E_i = X$, and let $l$ be a proper
countably generated filter. If on each $E_i$ the functions $F_\alpha \colon X \to [0, \infty]$ are
eventually $\mu$-a.e. measurable and dominated by $G_i$ with $\int_{E_i} G_i\,d\mu \ne \infty$,
$F_\alpha \to F$ $\mu$-a.e. on $X$, and
$\lim_{i \to \infty} \limsup_{\alpha \to l} \int_{E_i^c} F_\alpha\,d\mu = 0$, then
$\int_X F\,d\mu < \infty$. -/
theorem lintegral_lt_top_of_exhaustion_dominated
    [l.NeBot] [l.IsCountablyGenerated]
    {F_α : Λ → X → ℝ≥0∞} {F : X → ℝ≥0∞} {E : ℕ → Set X}
    (hE_mono : Monotone E)
    (hE_union : ⋃ i, E i = univ)
    (hF_meas : ∀ i, ∀ᶠ α in l, AEMeasurable (F_α α) (μ.restrict (E i)))
    (hdom : ∀ i, ∃ G : X → ℝ≥0∞, ∫⁻ x in E i, G x ∂μ ≠ ∞ ∧
      ∀ᶠ α in l, ∀ᵐ x ∂μ.restrict (E i), F_α α x ≤ G x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun α ↦ F_α α x) l (𝓝 (F x)))
    (htail : Tendsto (fun i ↦ limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l) atTop (𝓝 0)) :
    ∫⁻ x, F x ∂μ < ∞ := by
  obtain ⟨i₀, hi₀⟩ := (htail.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨G₀, hG₀_fin, hG₀_le⟩ := hdom i₀
  have htail_ev : ∀ᶠ α in l, ∫⁻ x in (E i₀)ᶜ, F_α α x ∂μ < 1 := eventually_lt_of_limsup_lt hi₀
  have hbound_j : ∀ j, ∫⁻ x in E j, F x ∂μ ≤ (∫⁻ x in E i₀, G₀ x ∂μ) + 1 := by
    intro j
    have hk : i₀ ≤ max i₀ j := le_max_left i₀ j
    set k := max i₀ j
    have hEj_le : ∫⁻ x in E j, F x ∂μ ≤ ∫⁻ x in E k, F x ∂μ :=
      lintegral_mono_set (hE_mono (le_max_right i₀ j))
    refine hEj_le.trans ?_
    obtain ⟨u, hu_tendsto⟩ := exists_seq_tendsto l
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hu_tendsto.eventually ((hF_meas k).and (hG₀_le.and htail_ev)))
    have hmeas_seq : ∀ n, AEMeasurable (F_α (u (n + N))) (μ.restrict (E k)) :=
      fun n ↦ (hN (n + N) (Nat.le_add_left N n)).1
    have hlim_k : ∀ᵐ x ∂μ.restrict (E k),
        Tendsto (fun n ↦ F_α (u (n + N)) x) atTop (𝓝 (F x)) := by
      filter_upwards [ae_restrict_of_ae hlim] with x hx
      exact hx.comp (hu_tendsto.comp (tendsto_add_atTop_nat N))
    have hfatou : ∫⁻ x in E k, F x ∂μ ≤
        liminf (fun n ↦ ∫⁻ x in E k, F_α (u (n + N)) x ∂μ) atTop := by
      calc
        ∫⁻ x in E k, F x ∂μ = ∫⁻ x in E k, liminf (fun n ↦ F_α (u (n + N)) x) atTop ∂μ :=
          lintegral_congr_ae (hlim_k.mono fun _ hx ↦ hx.liminf_eq.symm)
        _ ≤ liminf (fun n ↦ ∫⁻ x in E k, F_α (u (n + N)) x ∂μ) atTop :=
          lintegral_liminf_le' hmeas_seq
    refine hfatou.trans (liminf_le_of_frequently_le' <| Frequently.of_forall fun n ↦ ?_)
    obtain ⟨_, hG₀_n, htail_n⟩ := hN (n + N) (Nat.le_add_left N n)
    have hsplit : E k = E i₀ ∪ (E k \ E i₀) := (union_sdiff_cancel (hE_mono hk)).symm
    calc
      ∫⁻ x in E k, F_α (u (n + N)) x ∂μ
        ≤ (∫⁻ x in E i₀, F_α (u (n + N)) x ∂μ) + ∫⁻ x in E k \ E i₀, F_α (u (n + N)) x ∂μ := by
          conv_lhs => rw [hsplit]
          exact lintegral_union_le _ _ _
      _ ≤ (∫⁻ x in E i₀, G₀ x ∂μ) + ∫⁻ x in (E i₀)ᶜ, F_α (u (n + N)) x ∂μ :=
          add_le_add (lintegral_mono_ae hG₀_n) (lintegral_mono_set fun _ hx ↦ hx.2)
      _ ≤ (∫⁻ x in E i₀, G₀ x ∂μ) + 1 := add_le_add le_rfl htail_n.le
  rw [← setLIntegral_univ, ← hE_union, setLIntegral_iUnion_of_directed F hE_mono.directed_le]
  exact (iSup_le hbound_j).trans_lt (ENNReal.add_lt_top.mpr ⟨hG₀_fin.lt_top, ENNReal.one_lt_top⟩)

/-- **Exhaustion-dominated convergence for extended-valued Lebesgue integrals.** Let
$E_0 \subseteq E_1 \subseteq \cdots$ be an increasing sequence of measurable subsets exhausting $X$
($\bigcup_{i=0}^\infty E_i = X$), and let $l$ be a proper countably generated filter on $\Lambda$.
Assume:
1. On each $E_i$, $F_\alpha$ is eventually $\mu$-a.e. measurable and eventually dominated $\mu$-a.e.
   by some $G_i \colon X \to [0, \infty]$ with $\int_{E_i} G_i\,d\mu \ne \infty$;
2. $F_\alpha(x) \to F(x)$ along $l$ for $\mu$-almost every $x \in \bigcup_{i=0}^\infty E_i$;
3. $\lim_{i \to \infty} \limsup_{\alpha \to l} \int_{E_i^c} F_\alpha\,d\mu = 0$.

Then $\int_X F\,d\mu < \infty$ and $\lim_{\alpha \to l} \int_X F_\alpha\,d\mu = \int_X F\,d\mu$
without assuming finiteness or tail vanishing of $F$ a priori. -/
theorem tendsto_lintegral_of_exhaustion_dominated
    [l.NeBot] [l.IsCountablyGenerated]
    {F_α : Λ → X → ℝ≥0∞} {F : X → ℝ≥0∞} {E : ℕ → Set X}
    (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_mono : Monotone E)
    (hE_union : ⋃ i, E i = univ)
    (hF_meas : ∀ i, ∀ᶠ α in l, AEMeasurable (F_α α) (μ.restrict (E i)))
    (hdom : ∀ i, ∃ G : X → ℝ≥0∞, ∫⁻ x in E i, G x ∂μ ≠ ∞ ∧
      ∀ᶠ α in l, ∀ᵐ x ∂μ.restrict (E i), F_α α x ≤ G x)
    (hlim : ∀ᵐ x ∂μ.restrict (⋃ i, E i), Tendsto (fun α ↦ F_α α x) l (𝓝 (F x)))
    (htail : Tendsto (fun i ↦ limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, F_α α x ∂μ) l) atTop (𝓝 0)) :
    ∫⁻ x, F x ∂μ < ∞ ∧ Tendsto (fun α ↦ ∫⁻ x, F_α α x ∂μ) l (𝓝 (∫⁻ x, F x ∂μ)) := by
  have hlim_univ : ∀ᵐ x ∂μ, Tendsto (fun α ↦ F_α α x) l (𝓝 (F x)) := by
    rwa [hE_union, Measure.restrict_univ] at hlim
  have hF_lt : ∫⁻ x, F x ∂μ < ∞ :=
    lintegral_lt_top_of_exhaustion_dominated hE_mono hE_union hF_meas hdom hlim_univ htail
  have htail_F : Tendsto (fun i ↦ ∫⁻ x in (E i)ᶜ, F x ∂μ) atTop (𝓝 0) :=
    tendsto_setLIntegral_compl_zero_of_exhaustion hE_meas hE_mono hE_union hF_lt.ne
  exact ⟨hF_lt, (tendsto_lintegral_of_dominated_on_of_tendsto_limsup_compl hE_meas hF_meas hdom
    (fun i ↦ ae_restrict_of_ae hlim_univ) htail htail_F).2⟩

end LIntegral

section Bochner

variable {X Λ V : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter Λ}
  [NormedAddCommGroup V]

/-- Eventual global Bochner integrability of $F_\alpha$ from domination on a subset $s$ and eventual
integrability on $s^c$. -/
theorem eventually_integrable_of_exhaustion_dominated
    {F_α : Λ → X → V} {s : Set X}
    (hF_meas : ∀ᶠ α in l, AEStronglyMeasurable (F_α α) μ)
    (hdom₀ : ∃ G : X → ℝ, IntegrableOn G s μ ∧
      ∀ᶠ α in l, ∀ᵐ x ∂μ.restrict s, ‖F_α α x‖ ≤ G x)
    (hint_compl₀ : ∀ᶠ α in l, IntegrableOn (F_α α) sᶜ μ) :
    ∀ᶠ α in l, Integrable (F_α α) μ := by
  obtain ⟨G₀, hG₀_int, hG₀_le⟩ := hdom₀
  filter_upwards [hF_meas, hG₀_le, hint_compl₀] with α hα_meas hα_dom hα_compl
  have hα_s : IntegrableOn (F_α α) s μ := hG₀_int.mono' hα_meas.restrict hα_dom
  rw [← integrableOn_univ, ← union_compl_self s]
  exact hα_s.union hα_compl

private lemma tendsto_limsup_enorm_compl_of_real
    [l.NeBot]
    {F_α : Λ → X → V} {E : ℕ → Set X}
    (hint_ev : ∀ᶠ α in l, Integrable (F_α α) μ)
    (h_bdd : ∀ᶠ i in atTop, l.IsBoundedUnder (· ≤ ·) fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ)
    (htail : Tendsto (fun i ↦ limsup (fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ) l) atTop (𝓝 0)) :
    Tendsto (fun i ↦ limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, ‖F_α α x‖ₑ ∂μ) l) atTop (𝓝 0) := by
  have h_ofReal : Tendsto
      (fun i ↦ ENNReal.ofReal (limsup (fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ) l))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp htail
  refine h_ofReal.congr' ?_
  filter_upwards [h_bdd] with i hi_bdd
  have hi_cobdd : l.IsCoboundedUnder (· ≤ ·) fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ :=
    IsCoboundedUnder.of_frequently_ge (a := 0) <|
      Frequently.of_forall fun α ↦ integral_nonneg fun _ ↦ norm_nonneg _
  rw [ENNReal.ofReal_limsup hi_cobdd hi_bdd]
  refine limsup_congr ?_
  filter_upwards [hint_ev] with α hα
  exact ofReal_integral_norm_eq_lintegral_eNorm hα.restrict

/-- **Exhaustion-dominated integrability of the pointwise limit.** Under a proper countably
generated filter $l$ and an increasing measurable exhaustion $E_0 \subseteq E_1 \subseteq \cdots$
covering $X$, if $F_\alpha \to F$ $\mu$-a.e., $\|F_\alpha\| \le G_i$ eventually $\mu$-a.e. on each
$E_i$ with $G_i$ integrable on $E_i$, $F_\alpha$ is eventually integrable on $E_0^c$, and the
exterior real $L^1$ tails satisfy $\limsup_{\alpha \to l} \int_{E_i^c} \|F_\alpha\|\,d\mu \to 0$
(with eventual boundedness under $l$), then the limit $F$ is Bochner integrable on $X$. -/
theorem integrable_of_exhaustion_dominated
    [l.NeBot] [l.IsCountablyGenerated]
    {F_α : Λ → X → V} {F : X → V} {E : ℕ → Set X}
    (hE_mono : Monotone E)
    (hE_union : ⋃ i, E i = univ)
    (hF_meas : ∀ᶠ α in l, AEStronglyMeasurable (F_α α) μ)
    (hdom : ∀ i, ∃ G : X → ℝ, IntegrableOn G (E i) μ ∧
      ∀ᶠ α in l, ∀ᵐ x ∂μ.restrict (E i), ‖F_α α x‖ ≤ G x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun α ↦ F_α α x) l (𝓝 (F x)))
    (hint_compl₀ : ∀ᶠ α in l, IntegrableOn (F_α α) (E 0)ᶜ μ)
    (h_bdd : ∀ᶠ i in atTop, l.IsBoundedUnder (· ≤ ·) fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ)
    (htail : Tendsto (fun i ↦ limsup (fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ) l) atTop (𝓝 0)) :
    Integrable F μ := by
  have hint_ev : ∀ᶠ α in l, Integrable (F_α α) μ :=
    eventually_integrable_of_exhaustion_dominated hF_meas (hdom 0) hint_compl₀
  have hF_asm : AEStronglyMeasurable F μ := by
    obtain ⟨u, hu⟩ := exists_seq_tendsto l
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hF_meas)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ↦ F_α (u (n + N)))
      (fun n ↦ hN (n + N) (Nat.le_add_left N n)) ?_
    filter_upwards [hlim] with x hx
    exact hx.comp (hu.comp (tendsto_add_atTop_nat N))
  have hdom_enorm : ∀ i, ∃ G : X → ℝ≥0∞, ∫⁻ x in E i, G x ∂μ ≠ ∞ ∧
      ∀ᶠ α in l, ∀ᵐ x ∂μ.restrict (E i), ‖F_α α x‖ₑ ≤ G x := by
    intro i
    obtain ⟨G, hG_int, hG_le⟩ := hdom i
    refine ⟨fun x ↦ ENNReal.ofReal (G x), ?_, ?_⟩
    · exact ((lintegral_ofReal_le_lintegral_eNorm G).trans_lt hG_int.hasFiniteIntegral).ne
    · filter_upwards [hG_le] with α hα
      filter_upwards [hα] with x hx
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx
  have htail_enorm := tendsto_limsup_enorm_compl_of_real hint_ev h_bdd htail
  have hF_lt : ∫⁻ x, ‖F x‖ₑ ∂μ < ∞ :=
    lintegral_lt_top_of_exhaustion_dominated hE_mono hE_union
      (fun i ↦ hF_meas.mono fun α hα ↦ hα.restrict.eNorm)
      hdom_enorm
      (hlim.mono fun x hx ↦ hx.eNorm)
      htail_enorm
  exact ⟨hF_asm, hF_lt⟩

private lemma limsup_add_const_le_ennreal (f : Λ → ℝ≥0∞) (c : ℝ≥0∞) :
    limsup (fun α ↦ f α + c) l ≤ limsup f l + c := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases htop : limsup f l = ∞
  · simp [htop]
  have hlt : limsup f l < limsup f l + ε := ENNReal.lt_add_right htop hε.ne'
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_limsup_lt hlt] with α hα
  calc
    f α + c ≤ (limsup f l + ε) + c := add_le_add hα.le le_rfl
    _ = limsup f l + c + ε := by ac_rfl

/-- **Exhaustion-dominated $L^1$ norm convergence.** Under the hypotheses of
`MeasureTheory.integrable_of_exhaustion_dominated` for measurable sets $E_i$, the $L^1$ error
$\int_X \|F_\alpha(x) - F(x)\|\,d\mu(x)$ converges to $0$ along $l$. -/
theorem tendsto_integral_norm_sub_of_exhaustion_dominated
    [l.NeBot] [l.IsCountablyGenerated]
    {F_α : Λ → X → V} {F : X → V} {E : ℕ → Set X}
    (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_mono : Monotone E)
    (hE_union : ⋃ i, E i = univ)
    (hF_meas : ∀ᶠ α in l, AEStronglyMeasurable (F_α α) μ)
    (hdom : ∀ i, ∃ G : X → ℝ, IntegrableOn G (E i) μ ∧
      ∀ᶠ α in l, ∀ᵐ x ∂μ.restrict (E i), ‖F_α α x‖ ≤ G x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun α ↦ F_α α x) l (𝓝 (F x)))
    (hint_compl₀ : ∀ᶠ α in l, IntegrableOn (F_α α) (E 0)ᶜ μ)
    (h_bdd : ∀ᶠ i in atTop, l.IsBoundedUnder (· ≤ ·) fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ)
    (htail : Tendsto (fun i ↦ limsup (fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ) l) atTop (𝓝 0)) :
    Tendsto (fun α ↦ ∫ x, ‖F_α α x - F x‖ ∂μ) l (𝓝 0) := by
  have hint_ev : ∀ᶠ α in l, Integrable (F_α α) μ :=
    eventually_integrable_of_exhaustion_dominated hF_meas (hdom 0) hint_compl₀
  have hF_int : Integrable F μ :=
    integrable_of_exhaustion_dominated hE_mono hE_union hF_meas hdom hlim
      hint_compl₀ h_bdd htail
  have htail_enorm := tendsto_limsup_enorm_compl_of_real hint_ev h_bdd htail
  have htail_F : Tendsto (fun i ↦ ∫⁻ x in (E i)ᶜ, ‖F x‖ₑ ∂μ) atTop (𝓝 0) :=
    tendsto_setLIntegral_compl_zero_of_exhaustion hE_meas hE_mono hE_union
      hF_int.hasFiniteIntegral.ne
  have hdom_err : ∀ i, ∃ H : X → ℝ≥0∞, ∫⁻ x in E i, H x ∂μ ≠ ∞ ∧
      ∀ᶠ α in l, ∀ᵐ x ∂μ.restrict (E i), ‖F_α α x - F x‖ₑ ≤ H x := by
    intro i
    obtain ⟨G, hG_int, hG_le⟩ := hdom i
    refine ⟨fun x ↦ ENNReal.ofReal (G x + ‖F x‖), ?_, ?_⟩
    · have hGF : IntegrableOn (fun x ↦ G x + ‖F x‖) (E i) μ := hG_int.add hF_int.norm.integrableOn
      exact ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hGF.hasFiniteIntegral).ne
    · filter_upwards [hG_le] with α hα
      filter_upwards [hα] with x hx
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add hx le_rfl))
  have htail_err : Tendsto
      (fun i ↦ limsup (fun α ↦ ∫⁻ x in (E i)ᶜ, ‖F_α α x - F x‖ₑ ∂μ) l) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htail_enorm.add htail_F) (fun _ ↦ zero_le) fun i ↦ ?_
    have hle_i : ∀ᶠ α in l,
        ∫⁻ x in (E i)ᶜ, ‖F_α α x - F x‖ₑ ∂μ ≤
          (∫⁻ x in (E i)ᶜ, ‖F_α α x‖ₑ ∂μ) + ∫⁻ x in (E i)ᶜ, ‖F x‖ₑ ∂μ := by
      filter_upwards [hF_meas] with α hα
      rw [← lintegral_add_left' hα.restrict.eNorm]
      exact lintegral_mono fun x ↦ eNorm_sub_le
    exact (limsup_le_limsup hle_i (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_add_const_le_ennreal _ _)
  have hlim_err : ∀ᵐ x ∂μ.restrict (⋃ i, E i),
      Tendsto (fun α ↦ ‖F_α α x - F x‖ₑ) l (𝓝 ((0 : X → ℝ≥0∞) x)) := by
    rw [hE_union, Measure.restrict_univ]
    filter_upwards [hlim] with x hx
    simpa using (hx.sub_const (F x)).eNorm
  have hlint_zero : Tendsto (fun α ↦ ∫⁻ x, ‖F_α α x - F x‖ₑ ∂μ) l (𝓝 0) := by
    simpa using (tendsto_lintegral_of_exhaustion_dominated hE_meas hE_mono hE_union
      (fun i ↦ hF_meas.mono fun α hα ↦ (hα.sub hF_int.aestronglyMeasurable).restrict.eNorm)
      hdom_err hlim_err htail_err).2
  have htoReal : Tendsto (fun α ↦ (∫⁻ x, ‖F_α α x - F x‖ₑ ∂μ).toReal) l (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlint_zero
  refine htoReal.congr' ?_
  filter_upwards [hint_ev] with α hα
  exact (integral_norm_eq_lintegral_eNorm (hα.sub hF_int).aestronglyMeasurable).symm

/-- **Exhaustion-dominated Bochner convergence.** Let $V$ be a Banach space (or normed space over
$\mathbb{R}$), let $l$ be a proper countably generated filter on $\Lambda$, and let
$E_0 \subseteq E_1 \subseteq \cdots$ be an increasing sequence of measurable subsets with
$\bigcup_{i=0}^\infty E_i = X$. Assume:
1. $F_\alpha$ is eventually $\mu$-a.e. strongly measurable, and for each $i$ there exists $G_i$
   integrable on $E_i$ such that eventually $\|F_\alpha(x)\| \le G_i(x)$ for $\mu$-a.e. $x \in E_i$;
2. $F_\alpha(x) \to F(x)$ along $l$ for $\mu$-a.e. $x \in X$;
3. $F_\alpha$ is eventually integrable on $E_0^c$, the exterior tail norms
   $\alpha \mapsto \int_{E_i^c} \|F_\alpha\|\,d\mu$ are eventually bounded above along $l$ for large
   $i$, and $\lim_{i \to \infty} \limsup_{\alpha \to l} \int_{E_i^c} \|F_\alpha\|\,d\mu = 0$.

Then $\lim_{\alpha \to l} \int_X F_\alpha(x)\,d\mu(x) = \int_X F(x)\,d\mu(x)$. -/
theorem tendsto_integral_of_exhaustion_dominated
    [NormedSpace ℝ V] [l.NeBot] [l.IsCountablyGenerated]
    {F_α : Λ → X → V} {F : X → V} {E : ℕ → Set X}
    (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_mono : Monotone E)
    (hE_union : ⋃ i, E i = univ)
    (hF_meas : ∀ᶠ α in l, AEStronglyMeasurable (F_α α) μ)
    (hdom : ∀ i, ∃ G : X → ℝ, IntegrableOn G (E i) μ ∧
      ∀ᶠ α in l, ∀ᵐ x ∂μ.restrict (E i), ‖F_α α x‖ ≤ G x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun α ↦ F_α α x) l (𝓝 (F x)))
    (hint_compl₀ : ∀ᶠ α in l, IntegrableOn (F_α α) (E 0)ᶜ μ)
    (h_bdd : ∀ᶠ i in atTop, l.IsBoundedUnder (· ≤ ·) fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ)
    (htail : Tendsto (fun i ↦ limsup (fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ) l) atTop (𝓝 0)) :
    Tendsto (fun α ↦ ∫ x, F_α α x ∂μ) l (𝓝 (∫ x, F x ∂μ)) := by
  have hint_ev : ∀ᶠ α in l, Integrable (F_α α) μ :=
    eventually_integrable_of_exhaustion_dominated hF_meas (hdom 0) hint_compl₀
  have hF_int : Integrable F μ :=
    integrable_of_exhaustion_dominated hE_mono hE_union hF_meas hdom hlim
      hint_compl₀ h_bdd htail
  have hL1 : Tendsto (fun α ↦ ∫ x, ‖F_α α x - F x‖ ∂μ) l (𝓝 0) :=
    tendsto_integral_norm_sub_of_exhaustion_dominated hE_meas hE_mono hE_union hF_meas hdom hlim
      hint_compl₀ h_bdd htail
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL1
    (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hint_ev] with α hα
  rw [← integral_sub hα hF_int]
  exact norm_integral_le_integral_norm _

end Bochner

section NonnegBounded

variable {X Λ : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter Λ}

/-- **Takashi's bounded-on-exhaustion convergence criterion for nonnegative functions.** Let
$E_0 \subseteq E_1 \subseteq \cdots$ be an increasing sequence of measurable subsets of finite
measure ($\mu(E_i) < \infty$) exhausting $X$ ($\bigcup_{i=0}^\infty E_i = X$), and let $l$ be a
proper countably generated filter on $\Lambda$. Assume:
1. $F_\alpha \colon X \to \mathbb{R}$ is eventually $\mu$-a.e. strongly measurable, eventually
   satisfies $0 \le F_\alpha$ $\mu$-a.e. on $X$, and is eventually integrable on $E_0^c$;
2. for every $i \in \mathbb{N}$, there exists $M_i \in \mathbb{R}$ such that eventually
   $F_\alpha(x) \le M_i$ for $\mu$-a.e. $x \in E_i$;
3. $F_\alpha(x) \to F(x)$ along $l$ for $\mu$-a.e. $x \in X$;
4. the exterior tail integrals $\alpha \mapsto \int_{E_i^c} F_\alpha\,d\mu$ are eventually bounded
   above along $l$ for large $i$ and satisfy
   $\lim_{i \to \infty} \limsup_{\alpha \to l} \int_{E_i^c} F_\alpha\,d\mu = 0$.

Then $F$ is $\mu$-integrable on $X$, $0 \le F$ $\mu$-almost everywhere, and
$\lim_{\alpha \to l} \int_X F_\alpha\,d\mu = \int_X F\,d\mu$. -/
theorem integrable_and_tendsto_integral_of_nonneg_of_bounded_on_exhaustion
    [l.NeBot] [l.IsCountablyGenerated]
    {F_α : Λ → X → ℝ} {F : X → ℝ} {E : ℕ → Set X}
    (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_mono : Monotone E)
    (hE_union : ⋃ i, E i = univ)
    (hE_fin : ∀ i, μ (E i) < ∞)
    (hF_meas : ∀ᶠ α in l, AEStronglyMeasurable (F_α α) μ)
    (hF_nonneg : ∀ᶠ α in l, 0 ≤ᵐ[μ] F_α α)
    (hint_compl₀ : ∀ᶠ α in l, IntegrableOn (F_α α) (E 0)ᶜ μ)
    (hbdd_on : ∀ i, ∃ M : ℝ, ∀ᶠ α in l, ∀ᵐ x ∂μ.restrict (E i), F_α α x ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun α ↦ F_α α x) l (𝓝 (F x)))
    (h_bdd : ∀ᶠ i in atTop, l.IsBoundedUnder (· ≤ ·) fun α ↦ ∫ x in (E i)ᶜ, F_α α x ∂μ)
    (htail : Tendsto (fun i ↦ limsup (fun α ↦ ∫ x in (E i)ᶜ, F_α α x ∂μ) l) atTop (𝓝 0)) :
    Integrable F μ ∧ (0 ≤ᵐ[μ] F) ∧ Tendsto (fun α ↦ ∫ x, F_α α x ∂μ) l (𝓝 (∫ x, F x ∂μ)) := by
  have hdom : ∀ i, ∃ G : X → ℝ, IntegrableOn G (E i) μ ∧
      ∀ᶠ α in l, ∀ᵐ x ∂μ.restrict (E i), ‖F_α α x‖ ≤ G x := by
    intro i
    obtain ⟨M, hM⟩ := hbdd_on i
    refine ⟨fun _ ↦ max M 0, integrableOn_const (hs := (hE_fin i).ne), ?_⟩
    filter_upwards [hM, hF_nonneg] with α hα_le hα_nn
    filter_upwards [hα_le, ae_restrict_of_ae hα_nn] with x hx_le hx_nn
    rw [Real.norm_of_nonneg hx_nn]
    exact hx_le.trans (le_max_left M 0)
  have hnorm_eq : ∀ i, (fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ) =ᶠ[l]
      fun α ↦ ∫ x in (E i)ᶜ, F_α α x ∂μ := by
    intro i
    filter_upwards [hF_nonneg] with α hα_nn
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hα_nn] with x hx
    exact Real.norm_of_nonneg hx
  have h_bdd_norm : ∀ᶠ i in atTop,
      l.IsBoundedUnder (· ≤ ·) fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ := by
    filter_upwards [h_bdd] with i ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [eventually_map] at hb ⊢
    filter_upwards [hb, hnorm_eq i] with α hα h_eq
    exact h_eq.le.trans hα
  have htail_norm : Tendsto
      (fun i ↦ limsup (fun α ↦ ∫ x in (E i)ᶜ, ‖F_α α x‖ ∂μ) l) atTop (𝓝 0) :=
    htail.congr fun i ↦ (limsup_congr (hnorm_eq i)).symm
  have hF_int : Integrable F μ :=
    integrable_of_exhaustion_dominated hE_mono hE_union hF_meas hdom hlim
      hint_compl₀ h_bdd_norm htail_norm
  have hconv : Tendsto (fun α ↦ ∫ x, F_α α x ∂μ) l (𝓝 (∫ x, F x ∂μ)) :=
    tendsto_integral_of_exhaustion_dominated hE_meas hE_mono hE_union hF_meas hdom hlim
      hint_compl₀ h_bdd_norm htail_norm
  have hF_nn : 0 ≤ᵐ[μ] F := by
    obtain ⟨u, hu⟩ := exists_seq_tendsto l
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hF_nonneg)
    have hall : ∀ᵐ x ∂μ, ∀ n, 0 ≤ F_α (u (n + N)) x :=
      ae_all_iff.mpr fun n ↦ hN (n + N) (Nat.le_add_left N n)
    filter_upwards [hall, hlim] with x hx_nn hx_lim
    exact ge_of_tendsto' (hx_lim.comp (hu.comp (tendsto_add_atTop_nat N))) hx_nn
  exact ⟨hF_int, hF_nn, hconv⟩

/-- Integral convergence projection of
`MeasureTheory.integrable_and_tendsto_integral_of_nonneg_of_bounded_on_exhaustion`. -/
theorem tendsto_integral_of_nonneg_of_bounded_on_exhaustion
    [l.NeBot] [l.IsCountablyGenerated]
    {F_α : Λ → X → ℝ} {F : X → ℝ} {E : ℕ → Set X}
    (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_mono : Monotone E)
    (hE_union : ⋃ i, E i = univ)
    (hE_fin : ∀ i, μ (E i) < ∞)
    (hF_meas : ∀ᶠ α in l, AEStronglyMeasurable (F_α α) μ)
    (hF_nonneg : ∀ᶠ α in l, 0 ≤ᵐ[μ] F_α α)
    (hint_compl₀ : ∀ᶠ α in l, IntegrableOn (F_α α) (E 0)ᶜ μ)
    (hbdd_on : ∀ i, ∃ M : ℝ, ∀ᶠ α in l, ∀ᵐ x ∂μ.restrict (E i), F_α α x ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun α ↦ F_α α x) l (𝓝 (F x)))
    (h_bdd : ∀ᶠ i in atTop, l.IsBoundedUnder (· ≤ ·) fun α ↦ ∫ x in (E i)ᶜ, F_α α x ∂μ)
    (htail : Tendsto (fun i ↦ limsup (fun α ↦ ∫ x in (E i)ᶜ, F_α α x ∂μ) l) atTop (𝓝 0)) :
    Tendsto (fun α ↦ ∫ x, F_α α x ∂μ) l (𝓝 (∫ x, F x ∂μ)) :=
  (integrable_and_tendsto_integral_of_nonneg_of_bounded_on_exhaustion hE_meas hE_mono hE_union
    hE_fin hF_meas hF_nonneg hint_compl₀ hbdd_on hlim h_bdd htail).2.2

end NonnegBounded

section Counterexamples

/-- Escaping negative unit-box pulse $F_n = -\mathbf{1}_{[n, n + 1]}$ on $\mathbb{R}$, witnessing
that signed one-sided exterior tail bounds $\limsup_{n \to \infty} \int_{E_i^c} F_n \le 0$ do not
imply $\int_{\mathbb{R}} F_n \to 0$. -/
@[expose] noncomputable def takashiSignedPulse (n : ℕ) (x : ℝ) : ℝ :=
  -(Icc (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ) x

/-- Definitional formula for `takashiSignedPulse`. -/
theorem takashiSignedPulse_def (n : ℕ) (x : ℝ) :
    takashiSignedPulse n x = -(Icc (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ) x := rfl

/-- Pointwise evaluation of `takashiSignedPulse`. -/
@[simp, grind =]
theorem takashiSignedPulse_apply (n : ℕ) (x : ℝ) :
    takashiSignedPulse n x = if x ∈ Icc (n : ℝ) ((n : ℝ) + 1) then -1 else 0 := by
  by_cases hx : x ∈ Icc (n : ℝ) ((n : ℝ) + 1) <;> simp [takashiSignedPulse, hx]

/-- Escaping zero-mean dipole pulse
$\widetilde{F}_n = \mathbf{1}_{[n, n + 1]} - \mathbf{1}_{[n + 1, n + 2]}$ on $\mathbb{R}$,
witnessing that exact signed exterior tail vanishing
$\lim_{n \to \infty} \int_{E_i^c} \widetilde{F}_n = 0$ without absolute-value control fails to
imply $L^1$ norm convergence $\int_{\mathbb{R}} |\widetilde{F}_n| \to 0$. -/
@[expose] noncomputable def takashiOscillatingPulse (n : ℕ) (x : ℝ) : ℝ :=
  (Icc (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ) x -
    (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)).indicator (1 : ℝ → ℝ) x

/-- Definitional formula for `takashiOscillatingPulse`. -/
theorem takashiOscillatingPulse_def (n : ℕ) (x : ℝ) :
    takashiOscillatingPulse n x =
      (Icc (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ) x -
        (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)).indicator (1 : ℝ → ℝ) x := rfl

/-- Pointwise evaluation of `takashiOscillatingPulse`. -/
@[simp, grind =]
theorem takashiOscillatingPulse_apply (n : ℕ) (x : ℝ) :
    takashiOscillatingPulse n x =
      (if x ∈ Icc (n : ℝ) ((n : ℝ) + 1) then (1 : ℝ) else 0) -
        if x ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2) then 1 else 0 := by
  simp [takashiOscillatingPulse, indicator]

/-- Spreading nonnegative pulse $F_n = \frac{1}{n + 1} \mathbf{1}_{[0, n + 1]}$ on $\mathbb{R}$,
witnessing that uniform boundedness on an exhaustion $E_i = \mathbb{R}$ fails when
$\mu(E_i) = \infty$. -/
@[expose] noncomputable def takashiSpreadingPulse (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * (Icc (0 : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ) x

/-- Definitional formula for `takashiSpreadingPulse`. -/
theorem takashiSpreadingPulse_def (n : ℕ) (x : ℝ) :
    takashiSpreadingPulse n x =
      ((n : ℝ) + 1)⁻¹ * (Icc (0 : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ) x := rfl

/-- Pointwise evaluation of `takashiSpreadingPulse`. -/
@[simp, grind =]
theorem takashiSpreadingPulse_apply (n : ℕ) (x : ℝ) :
    takashiSpreadingPulse n x =
      if x ∈ Icc (0 : ℝ) ((n : ℝ) + 1) then ((n : ℝ) + 1)⁻¹ else 0 := by
  by_cases hx : x ∈ Icc (0 : ℝ) ((n : ℝ) + 1) <;> simp [takashiSpreadingPulse, hx]

private lemma integrable_indicator_unit_Icc (a : ℝ) :
    Integrable ((Icc a (a + 1)).indicator (1 : ℝ → ℝ)) volume :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private lemma integral_indicator_unit_Icc (a : ℝ) :
    ∫ x, (Icc a (a + 1)).indicator (1 : ℝ → ℝ) x = 1 := by
  rw [integral_indicator measurableSet_Icc]
  change ∫ _ in Icc a (a + 1), (1 : ℝ) = 1
  rw [setIntegral_one_eq_measureReal, Measure.real, Real.volume_Icc]
  norm_num

private lemma monotone_Icc_neg_nat : Monotone fun i : ℕ ↦ Icc (-(i : ℝ)) (i : ℝ) :=
  fun i j hij _ hx ↦ by
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma iUnion_Icc_nat_eq_univ : (⋃ i : ℕ, Icc (-(i : ℝ)) (i : ℝ)) = univ := by
  ext x
  simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
  refine ⟨⌈|x|⌉₊, ?_, ?_⟩
  · linarith [neg_abs_le x, Nat.le_ceil |x|]
  · exact (le_abs_self x).trans (Nat.le_ceil |x|)

/-- **Sharpness of nonnegativity (escaping negative pulse).** On $(\mathbb{R}, \mathcal{L}^1)$, the
sets $E_i = [-i, i]$ form an increasing finite-measure measurable exhaustion of $\mathbb{R}$, and
$F_n = -\mathbf{1}_{[n, n + 1]}$ (`takashiSignedPulse n`) satisfies:
- every $F_n$ is integrable on $\mathbb{R}$ with $|F_n(x)| \le 1$ for all $x \in \mathbb{R}$;
- $F_n(x) \to 0$ for every $x \in \mathbb{R}$;
- for every $i \in \mathbb{N}$, $\limsup_{n \to \infty} \int_{E_i^c} F_n(x)\,dx = -1 \le 0$;
- yet $\int_{\mathbb{R}} F_n(x)\,dx = -1$ for all $n$, so
  $\int_{\mathbb{R}} F_n(x)\,dx \not\to 0 = \int_{\mathbb{R}} 0\,dx$. -/
theorem exists_counterexample_signed_tail_exhaustion :
    let E : ℕ → Set ℝ := fun i ↦ Icc (-(i : ℝ)) (i : ℝ)
    (∀ i, MeasurableSet (E i)) ∧
      Monotone E ∧
      (⋃ i, E i = univ) ∧
      (∀ i, volume (E i) < ∞) ∧
      (∀ n, Integrable (takashiSignedPulse n) volume) ∧
      (∀ n x, |takashiSignedPulse n x| ≤ 1) ∧
      (∀ x, Tendsto (fun n ↦ takashiSignedPulse n x) atTop (𝓝 0)) ∧
      (∀ i, limsup (fun n ↦ ∫ x in (E i)ᶜ, takashiSignedPulse n x) atTop = -1) ∧
      (∀ n, ∫ x, takashiSignedPulse n x = -1) ∧
      ¬ Tendsto (fun n ↦ ∫ x, takashiSignedPulse n x) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
  intro E
  have hE_meas : ∀ i, MeasurableSet (E i) := fun _ ↦ measurableSet_Icc
  have hF_int : ∀ n, Integrable (takashiSignedPulse n) volume :=
    fun n ↦ (integrable_indicator_unit_Icc (n : ℝ)).neg
  have hF_abs : ∀ n x, |takashiSignedPulse n x| ≤ 1 := by
    intro n x
    rw [takashiSignedPulse_apply]
    split_ifs <;> norm_num
  have hF_ptwise : ∀ x, Tendsto (fun n ↦ takashiSignedPulse n x) atTop (𝓝 0) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈|x|⌉₊] with n hn
    have hx_lt : x < (n : ℝ) :=
      (le_abs_self x).trans_lt ((Nat.le_ceil |x|).trans_lt (Nat.cast_lt.mpr hn))
    have hnot : x ∉ Icc (n : ℝ) ((n : ℝ) + 1) := fun hmem ↦ hx_lt.not_ge hmem.1
    simp [takashiSignedPulse_apply, hnot]
  have hF_int_val : ∀ n, ∫ x, takashiSignedPulse n x = -1 := by
    intro n
    simp_rw [takashiSignedPulse_def]
    rw [integral_neg, integral_indicator_unit_Icc]
  have hF_tail : ∀ i, limsup (fun n ↦ ∫ x in (E i)ᶜ, takashiSignedPulse n x) atTop = -1 := by
    intro i
    have hev : ∀ᶠ n in atTop, ∫ x in (E i)ᶜ, takashiSignedPulse n x = -1 := by
      filter_upwards [eventually_gt_atTop i] with n hn
      have hn' : (i : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
      have hdisj : Disjoint (Icc (n : ℝ) ((n : ℝ) + 1)) (E i) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ (hx2.2.trans_lt hn').not_ge hx1.1
      have hsub : Icc (n : ℝ) ((n : ℝ) + 1) ⊆ (E i)ᶜ := hdisj.subset_compl_right
      rw [setIntegral_compl (hE_meas i) (hF_int n), hF_int_val n]
      have hzero : ∫ x in E i, takashiSignedPulse n x = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hnot : x ∉ Icc (n : ℝ) ((n : ℝ) + 1) := fun hmem ↦ hsub hmem hx
        simp [takashiSignedPulse_apply, hnot]
      linarith
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limsup_eq
  refine ⟨hE_meas, monotone_Icc_neg_nat, iUnion_Icc_nat_eq_univ, fun _ ↦ measure_Icc_lt_top,
    hF_int, hF_abs, hF_ptwise, hF_tail, hF_int_val, fun hconv ↦ ?_⟩
  simp only [hF_int_val, integral_zero] at hconv
  linarith [tendsto_nhds_unique (tendsto_const_nhds (x := (-1 : ℝ))) hconv]

/-- **Sharpness of absolute-value tail control (oscillating dipole pulse).** On
$(\mathbb{R}, \mathcal{L}^1)$ with $E_i = [-i, i]$, the dipole sequence
$\widetilde{F}_n = \mathbf{1}_{[n, n + 1]} - \mathbf{1}_{[n + 1, n + 2]}$
(`takashiOscillatingPulse n`) satisfies:
- every $\widetilde{F}_n$ is integrable on $\mathbb{R}$ with $|\widetilde{F}_n(x)| \le 1$ for all
  $x \in \mathbb{R}$, and $\widetilde{F}_n(x) \to 0$ for every $x \in \mathbb{R}$;
- for every $i \in \mathbb{N}$, $\lim_{n \to \infty} \int_{E_i^c} \widetilde{F}_n(x)\,dx = 0$;
- yet $\int_{\mathbb{R}} |\widetilde{F}_n(x)|\,dx = 2$ for every $n \in \mathbb{N}$, so
  $\int_{\mathbb{R}} |\widetilde{F}_n(x)|\,dx \not\to 0$. -/
theorem exists_counterexample_oscillating_signed_tail_exhaustion :
    let E : ℕ → Set ℝ := fun i ↦ Icc (-(i : ℝ)) (i : ℝ)
    (∀ i, MeasurableSet (E i)) ∧
      Monotone E ∧
      (⋃ i, E i = univ) ∧
      (∀ i, volume (E i) < ∞) ∧
      (∀ n, Integrable (takashiOscillatingPulse n) volume) ∧
      (∀ n x, |takashiOscillatingPulse n x| ≤ 1) ∧
      (∀ x, Tendsto (fun n ↦ takashiOscillatingPulse n x) atTop (𝓝 0)) ∧
      (∀ i, Tendsto (fun n ↦ ∫ x in (E i)ᶜ, takashiOscillatingPulse n x) atTop (𝓝 0)) ∧
      (∀ n, ∫ x, |takashiOscillatingPulse n x| = 2) ∧
      ¬ Tendsto (fun n ↦ ∫ x, |takashiOscillatingPulse n x|) atTop (𝓝 0) := by
  intro E
  have hE_meas : ∀ i, MeasurableSet (E i) := fun _ ↦ measurableSet_Icc
  have hi2 (n : ℕ) :
      Integrable ((Icc ((n : ℝ) + 1) ((n : ℝ) + 2)).indicator (1 : ℝ → ℝ)) volume := by
    simpa [add_assoc, one_add_one_eq_two] using integrable_indicator_unit_Icc ((n : ℝ) + 1)
  have hint2 (n : ℕ) :
      ∫ x, (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)).indicator (1 : ℝ → ℝ) x = 1 := by
    simpa [add_assoc, one_add_one_eq_two] using integral_indicator_unit_Icc ((n : ℝ) + 1)
  have hF_int : ∀ n, Integrable (takashiOscillatingPulse n) volume :=
    fun n ↦ (integrable_indicator_unit_Icc (n : ℝ)).sub (hi2 n)
  have hF_abs_le : ∀ n x, |takashiOscillatingPulse n x| ≤ 1 := by
    intro n x
    rw [takashiOscillatingPulse_apply]
    by_cases h1 : x ∈ Icc (n : ℝ) ((n : ℝ) + 1) <;>
      by_cases h2 : x ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2) <;>
      simp [h1, h2]
  have hF_ptwise : ∀ x, Tendsto (fun n ↦ takashiOscillatingPulse n x) atTop (𝓝 0) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈|x|⌉₊] with n hn
    have hx_lt : x < (n : ℝ) :=
      (le_abs_self x).trans_lt ((Nat.le_ceil |x|).trans_lt (Nat.cast_lt.mpr hn))
    have hnot1 : x ∉ Icc (n : ℝ) ((n : ℝ) + 1) := fun hmem ↦ hx_lt.not_ge hmem.1
    have hnot2 : x ∉ Icc ((n : ℝ) + 1) ((n : ℝ) + 2) := fun hmem ↦ by linarith [hmem.1]
    simp [takashiOscillatingPulse_apply, hnot1, hnot2]
  have hF_zero_mean : ∀ n, ∫ x, takashiOscillatingPulse n x = 0 := by
    intro n
    simp_rw [takashiOscillatingPulse_def]
    rw [integral_sub (integrable_indicator_unit_Icc (n : ℝ)) (hi2 n),
      integral_indicator_unit_Icc, hint2 n, sub_self]
  have hF_tail : ∀ i, Tendsto (fun n ↦ ∫ x in (E i)ᶜ, takashiOscillatingPulse n x) atTop (𝓝 0) := by
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    have hn' : (i : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
    rw [setIntegral_compl (hE_meas i) (hF_int n), hF_zero_mean n]
    have hzero : ∫ x in E i, takashiOscillatingPulse n x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hnot1 : x ∉ Icc (n : ℝ) ((n : ℝ) + 1) := fun hmem ↦ (hx.2.trans_lt hn').not_ge hmem.1
      have hnot2 : x ∉ Icc ((n : ℝ) + 1) ((n : ℝ) + 2) := fun hmem ↦ by linarith [hx.2, hmem.1]
      simp [takashiOscillatingPulse_apply, hnot1, hnot2]
    linarith
  have hF_L1 : ∀ n, ∫ x, |takashiOscillatingPulse n x| = 2 := by
    intro n
    have hae : (fun x ↦ |takashiOscillatingPulse n x|) =ᵐ[volume]
        fun x ↦ (Icc (n : ℝ) ((n : ℝ) + 1)).indicator (1 : ℝ → ℝ) x +
          (Icc ((n : ℝ) + 1) ((n : ℝ) + 2)).indicator (1 : ℝ → ℝ) x := by
      have hne_pt : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (n : ℝ) + 1 := by
        rw [ae_iff]
        simp
      filter_upwards [hne_pt] with x hx
      rw [takashiOscillatingPulse_apply]
      by_cases h1 : x ∈ Icc (n : ℝ) ((n : ℝ) + 1)
      · have h2 : x ∉ Icc ((n : ℝ) + 1) ((n : ℝ) + 2) := fun hm ↦ hx (le_antisymm h1.2 hm.1)
        simp [h1, h2]
      · by_cases h2 : x ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2) <;> simp [h1, h2]
    rw [integral_congr_ae hae, integral_add (integrable_indicator_unit_Icc (n : ℝ)) (hi2 n),
      integral_indicator_unit_Icc, hint2 n]
    norm_num
  refine ⟨hE_meas, monotone_Icc_neg_nat, iUnion_Icc_nat_eq_univ, fun _ ↦ measure_Icc_lt_top,
    hF_int, hF_abs_le, hF_ptwise, hF_tail, hF_L1, fun hconv ↦ ?_⟩
  simp only [hF_L1] at hconv
  linarith [tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ))) hconv]

/-- **Sharpness of $\mu(E_i) < \infty$ under uniform boundedness on $E_i$.** Taking
$E_i = \mathbb{R}$ for all $i \in \mathbb{N}$ and
$F_n = \frac{1}{n + 1} \mathbf{1}_{[0, n + 1]}$ (`takashiSpreadingPulse n`) on
$(\mathbb{R}, \mathcal{L}^1)$:
- $0 \le F_n(x) \le 1$ for all $x \in E_i$, and every $F_n$ is integrable on $\mathbb{R}$;
- $F_n(x) \to 0$ for every $x \in \mathbb{R}$;
- $\int_{E_i^c} F_n(x)\,dx = 0$ for all $i, n \in \mathbb{N}$;
- yet $\int_{\mathbb{R}} F_n(x)\,dx = 1$ for all $n \in \mathbb{N}$, so
  $\int_{\mathbb{R}} F_n(x)\,dx \not\to 0 = \int_{\mathbb{R}} 0\,dx$. -/
theorem exists_counterexample_infinite_measure_bounded_exhaustion :
    let E : ℕ → Set ℝ := fun _ ↦ univ
    (∀ i, MeasurableSet (E i)) ∧
      Monotone E ∧
      (⋃ i, E i = univ) ∧
      (∀ i, volume (E i) = ∞) ∧
      (∀ n, Integrable (takashiSpreadingPulse n) volume) ∧
      (∀ n x, 0 ≤ takashiSpreadingPulse n x ∧ takashiSpreadingPulse n x ≤ 1) ∧
      (∀ x, Tendsto (fun n ↦ takashiSpreadingPulse n x) atTop (𝓝 0)) ∧
      (∀ i n, ∫ x in (E i)ᶜ, takashiSpreadingPulse n x = 0) ∧
      (∀ n, ∫ x, takashiSpreadingPulse n x = 1) ∧
      ¬ Tendsto (fun n ↦ ∫ x, takashiSpreadingPulse n x) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
  intro E
  have hpos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hF_int : ∀ n, Integrable (takashiSpreadingPulse n) volume := fun n ↦
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).const_mul _
  have hF_bounds : ∀ n x, 0 ≤ takashiSpreadingPulse n x ∧ takashiSpreadingPulse n x ≤ 1 := by
    intro n x
    rw [takashiSpreadingPulse_apply]
    split_ifs
    · exact ⟨inv_nonneg.mpr (hpos n).le,
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hF_ptwise : ∀ x, Tendsto (fun n ↦ takashiSpreadingPulse n x) atTop (𝓝 0) := by
    intro x
    refine squeeze_zero (fun n ↦ (hF_bounds n x).1) (fun n ↦ ?_)
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    rw [takashiSpreadingPulse_apply]
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (hpos n).le
  have hF_int_val : ∀ n, ∫ x, takashiSpreadingPulse n x = 1 := by
    intro n
    simp_rw [takashiSpreadingPulse_def]
    rw [integral_const_mul, integral_indicator measurableSet_Icc]
    change ((n : ℝ) + 1)⁻¹ * ∫ _ in Icc (0 : ℝ) ((n : ℝ) + 1), (1 : ℝ) = 1
    rw [setIntegral_one_eq_measureReal, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (hpos n).le, inv_mul_cancel₀ (hpos n).ne']
  refine ⟨fun _ ↦ MeasurableSet.univ, monotone_const, iUnion_const univ,
    fun _ ↦ Real.volume_univ, hF_int, hF_bounds, hF_ptwise, ?_, hF_int_val, fun hconv ↦ ?_⟩
  · intro i n
    simp [E]
  · simp only [hF_int_val, integral_zero] at hconv
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hconv)

end Counterexamples

end MeasureTheory
