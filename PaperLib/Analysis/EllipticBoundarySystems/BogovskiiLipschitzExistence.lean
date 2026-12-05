/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiLipschitzLp

import PaperLib.Analysis.StokesOseenExterior.BogovskiiKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Existence of the $L^q$ Bogovskii Right Inverse on Bounded Lipschitz Domains

This module establishes Bogovskii's $L^q$ ($1 < q < \infty$) divergence right-inverse theorem on
bounded connected Lipschitz domains $\Omega \subset \mathbb{R}^3$ (Bogovskii, *Dokl. Akad. Nauk
SSSR* 248 (1979), 1037--1040; Galdi, *An Introduction to the Mathematical Theory of the
Navier--Stokes Equations*, 2nd ed., Springer, 2011, Theorem III.3.1, p. 179): the admissible set
$\mathcal{A}_{\mathrm{Bog}}(\Omega, q)$ is nonempty, the canonical Bogovskii constant
$C_{\mathrm{Bog}}(\Omega, q)$ is strictly positive, and $C_{\mathrm{Bog}}(\Omega, q)$ is itself
attained in $\mathcal{A}_{\mathrm{Bog}}(\Omega, q)$.

## Main declarations

* `Bogovskii.exists_bogovskii_boundedLipschitz_lp`: nonemptiness of
  $\mathcal{A}_{\mathrm{Bog}}(\Omega, q)$, positivity $C_{\mathrm{Bog}}(\Omega, q) > 0$, and
  admissibility $C_{\mathrm{Bog}}(\Omega, q) \in \mathcal{A}_{\mathrm{Bog}}(\Omega, q)$ on every
  bounded connected Lipschitz domain $\Omega \subset \mathbb{R}^3$ for $1 < q < \infty$.
-/

public section

noncomputable section

namespace Bogovskii

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Real Topology

local instance instFactOneLeOfRealMaxOneExistence (q : ℝ) : Fact (1 ≤ ENNReal.ofReal (max 1 q)) :=
  ⟨ENNReal.one_le_ofReal.mpr (le_max_left 1 q)⟩

private abbrev op (Ω : Set Euclid3) (hΩ : IsOpen Ω) : Opens Euclid3 := ⟨Ω, hΩ⟩

private abbrev pMax (q : ℝ) : ENNReal := ENNReal.ofReal (max 1 q)

private abbrev W1qVec (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ) : Type :=
  TauCeti.W1p (E := Euclid3) volume (op Ω hΩ) (pMax q)

private abbrev tfLp (Ω : Set Euclid3) (hΩ : IsOpen Ω) (p : ENNReal)
    (φ : 𝓓(op Ω hΩ, ℝ)) : Lp ℝ p (volume.restrict Ω) :=
  TauCeti.testFunctionLp (mu := volume) (Omega := op Ω hΩ) p φ

private lemma eLpNorm_le_of_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Euclid3} {p : ENNReal} {f : Euclid3 → E} {g : Euclid3 → F}
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    eLpNorm f p μ ≤ eLpNorm g p μ :=
  eLpNorm_mono_eNorm_ae hf (h.mono fun x hx ↦ by
    rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx)

private lemma volume_lt_top_of_isBounded {Ω : Set Euclid3} (hbdd : IsBounded Ω) :
    volume Ω < ⊤ := by
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : Euclid3)
  exact lt_of_le_of_lt (measure_mono hR) measure_ball_lt_top

private lemma integrable_of_smoothCompact {U : Set Euclid3} {f : Euclid3 → ℝ}
    (hf : IsSmoothCompactSupportedOn U f) : Integrable f volume :=
  hf.2.1.continuous.integrable_of_hasCompactSupport hf.1

private lemma eLpNorm_of_smoothCompact_ne_top {U : Set Euclid3} {f : Euclid3 → ℝ}
    (hf : IsSmoothCompactSupportedOn U f) (p : ENNReal) : eLpNorm f p volume ≠ ⊤ :=
  (hf.2.1.continuous.memLp_of_hasCompactSupport hf.1).eLpNorm_ne_top

private lemma hasCompactSupport_of_tsupport_ball {E : Type*} [Zero E]
    {f : Euclid3 → E} {R : ℝ} (h : tsupport f ⊆ ball 0 R) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    ((subset_tsupport _).trans (h.trans ball_subset_closedBall))

private lemma eLpNorm_sub_right {E : Type*} [NormedAddCommGroup E] (f : Euclid3 → E)
    (c : Euclid3) (p : ENNReal) :
    eLpNorm (fun x ↦ f (x - c)) p volume = eLpNorm f p volume := by
  calc eLpNorm (fun x ↦ f (x - c)) p volume
      = eLpNorm (f ∘ Homeomorph.subRight c) p volume := rfl
    _ = eLpNorm f p (Measure.map (Homeomorph.subRight c) volume) :=
        ((Homeomorph.subRight c).measurableEmbedding.eLpNorm_map_measure).symm
    _ = eLpNorm f p volume := by
        have hmap := (measurePreserving_sub_right volume c).map_eq
        simpa only [Homeomorph.coe_subRight] using
          congrArg (fun μ : Measure Euclid3 ↦ eLpNorm f p μ) hmap

private lemma eLpNorm_add_right {E : Type*} [NormedAddCommGroup E] (f : Euclid3 → E)
    (c : Euclid3) (p : ENNReal) :
    eLpNorm (fun x ↦ f (x + c)) p volume = eLpNorm f p volume := by
  calc eLpNorm (fun x ↦ f (x + c)) p volume
      = eLpNorm (f ∘ Homeomorph.addRight c) p volume := rfl
    _ = eLpNorm f p (Measure.map (Homeomorph.addRight c) volume) :=
        ((Homeomorph.addRight c).measurableEmbedding.eLpNorm_map_measure).symm
    _ = eLpNorm f p volume := by
        have hmap := (measurePreserving_add_right volume c).map_eq
        simpa only [Homeomorph.coe_addRight] using
          congrArg (fun μ : Measure Euclid3 ↦ eLpNorm f p μ) hmap

private lemma gradient_apply_eq_partialDerivReal (g : Euclid3 → ℝ) (y : Euclid3) (l : Fin 3) :
    gradient g y l = partialDerivReal l g y := by
  rw [gradient, partialDerivReal_apply, ← one_mul (((InnerProductSpace.toDual ℝ Euclid3).symm _) l)]
  have h1 : (1 : ℝ) * ((InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ g y)) l =
      inner ℝ (EuclideanSpace.single l (1 : ℝ))
        ((InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ g y)) := by
    rw [EuclideanSpace.inner_single_left, conj_trivial]
  rw [h1, real_inner_comm, InnerProductSpace.toDual_symm_apply]

private lemma holder_ofReal_abs_integral_le {Ω : Set Euclid3}
    {q : ℝ} (hq : 1 < q) {h : Euclid3 → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict Ω)) :
    ENNReal.ofReal |∫ y in Ω, h y| ≤
      eLpNorm (fun _ : Euclid3 ↦ (1 : ℝ)) (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω) *
        eLpNorm h (ENNReal.ofReal q) (volume.restrict Ω) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqsub : 0 < q - 1 := sub_pos.mpr hq
  have hq'_pos : 0 < q / (q - 1) := div_pos hq_pos hqsub
  have hconj : Real.HolderConjugate q (q / (q - 1)) := Real.holderConjugate_iff.mpr
    ⟨hq, by field_simp [hq_pos.ne', hqsub.ne']; ring⟩
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) hconj
    hh.eNorm
    ((aestronglyMeasurable_const :
      AEStronglyMeasurable (fun _ : Euclid3 ↦ (1 : ℝ)) (volume.restrict Ω))).eNorm
  simp only [Pi.mul_apply, eNorm_one, mul_one] at hholder
  have hdom1 : (∫⁻ y in Ω, ‖h y‖ₑ ^ q) ^ (1 / q) =
      eLpNorm h (ENNReal.ofReal q) (volume.restrict Ω) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hh, ENNReal.toReal_ofReal hq_pos.le]
  have hdom2 : (∫⁻ _ in Ω, (1 : ℝ≥0∞) ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) =
      eLpNorm (fun _ : Euclid3 ↦ (1 : ℝ)) (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq'_pos).ne'
      ENNReal.ofReal_ne_top aestronglyMeasurable_const, ENNReal.toReal_ofReal hq'_pos.le]; simp
  rw [← Real.eNorm_eq_ofReal_abs]
  calc ‖∫ y in Ω, h y‖ₑ
      ≤ ∫⁻ y in Ω, ‖h y‖ₑ := eNorm_integral_le_lintegral_eNorm h
    _ ≤ (∫⁻ y in Ω, ‖h y‖ₑ ^ q) ^ (1 / q) *
          (∫⁻ _ in Ω, (1 : ℝ≥0∞) ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) := hholder
    _ = eLpNorm (fun _ : Euclid3 ↦ (1 : ℝ)) (ENNReal.ofReal (q / (q - 1))) (volume.restrict Ω) *
          eLpNorm h (ENNReal.ofReal q) (volume.restrict Ω) := by rw [hdom1, hdom2, mul_comm]

private lemma norm_toLp3_le_sum {E : Type*} [NormedAddCommGroup E] (f : Fin 3 → E) :
    ‖WithLp.toLp 2 f‖ ≤ ∑ j : Fin 3, ‖f j‖ := by
  rw [show WithLp.toLp 2 f = ∑ j : Fin 3, WithLp.toLp 2 (Pi.single j (f j)) by
    apply PiLp.ext; intro j; simp [Pi.single_apply]]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma aestronglyMeasurable_toLp3 {μ : Measure Euclid3} {f : Fin 3 → Euclid3 → Euclid3}
    (hf : ∀ j : Fin 3, AEStronglyMeasurable (f j) μ) :
    AEStronglyMeasurable (fun x : Euclid3 ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ f j x)) μ := by
  rw [show (fun x : Euclid3 ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ f j x)) =
      ∑ j : Fin 3, fun x : Euclid3 ↦ WithLp.toLp 2 (Pi.single j (f j x)) by
    ext x j; simp [Pi.single_apply]]
  refine Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ ?_
  have hcont : Continuous (fun v : Euclid3 ↦ WithLp.toLp 2 (Pi.single j v)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ Euclid3)).comp (continuous_pi fun i ↦ by
      by_cases h : i = j
      · subst h; simp only [Pi.single_eq_same]; exact continuous_id
      · simp only [Pi.single_eq_of_ne h]; exact continuous_const)
  exact hcont.comp_aestronglyMeasurable (hf j)

/-! ### Section 1: Smooth Compactly Supported Solver on Connected Bounded Lipschitz Domains -/

section SmoothSolver

private lemma exists_smooth_unit_bump {V : Set Euclid3} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn V ψ ∧ ∫ x : Euclid3, ψ x = 1 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  let b : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨b.normed volume, ⟨b.hasCompactSupport_normed, b.contDiff_normed, ?_⟩,
    b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  exact (closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hball

private lemma isSmoothCompactSupportedOn_zero (U : Set Euclid3) :
    IsSmoothCompactSupportedOn U (fun _ : Euclid3 ↦ (0 : ℝ)) :=
  ⟨HasCompactSupport.zero, contDiff_const, by simp⟩

private lemma isSmoothCompactSupportedOn_add {U : Set Euclid3} {f g : Euclid3 → ℝ}
    (hf : IsSmoothCompactSupportedOn U f) (hg : IsSmoothCompactSupportedOn U g) :
    IsSmoothCompactSupportedOn U (fun x ↦ f x + g x) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩

private lemma isSmoothCompactSupportedOn_sub {U : Set Euclid3} {f g : Euclid3 → ℝ}
    (hf : IsSmoothCompactSupportedOn U f) (hg : IsSmoothCompactSupportedOn U g) :
    IsSmoothCompactSupportedOn U (fun x ↦ f x - g x) :=
  ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, (tsupport_sub f g).trans (union_subset hf.2.2 hg.2.2)⟩

private lemma isSmoothCompactSupportedOn_smul {U : Set Euclid3} (c : ℝ) {f : Euclid3 → ℝ}
    (hf : IsSmoothCompactSupportedOn U f) :
    IsSmoothCompactSupportedOn U (fun x ↦ c * f x) :=
  ⟨HasCompactSupport.mul_left hf.1, contDiff_const.mul hf.2.1,
    (tsupport_smul_subset_right (fun _ : Euclid3 ↦ c) f).trans hf.2.2⟩

private lemma isSmoothCompactSupportedOn_finsetSum {ι : Type*} (s : Finset ι) {U : Set Euclid3}
    {f : ι → Euclid3 → ℝ} (hf : ∀ i ∈ s, IsSmoothCompactSupportedOn U (f i)) :
    IsSmoothCompactSupportedOn U (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothCompactSupportedOn_zero U
  | insert a t ha ih =>
    simpa [Finset.sum_insert ha] using isSmoothCompactSupportedOn_add
      (hf a (Finset.mem_insert_self a t)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isSmoothCompactSupportedOn_mono {U V : Set Euclid3} (hUV : U ⊆ V) {f : Euclid3 → ℝ}
    (hf : IsSmoothCompactSupportedOn U f) : IsSmoothCompactSupportedOn V f :=
  ⟨hf.1, hf.2.1, hf.2.2.trans hUV⟩

private lemma reflTransGen_adj_open {N : ℕ} {Ω : Set Euclid3} (hconn : IsConnected Ω)
    {U : Fin N → Set Euclid3} (hU_open : ∀ j, IsOpen (U j)) (hU_sub : ∀ j, U j ⊆ Ω)
    (hU_ne : ∀ j, (U j).Nonempty) (hΩ_cov : Ω ⊆ ⋃ j, U j) (a b : Fin N) :
    Relation.ReflTransGen (fun i j : Fin N ↦ (U i ∩ U j).Nonempty) a b := by
  let S : Set (Fin N) := {j | Relation.ReflTransGen (fun i k : Fin N ↦ (U i ∩ U k).Nonempty) a j}
  let A : Set Euclid3 := ⋃ j ∈ S, U j
  let B : Set Euclid3 := ⋃ j ∈ Sᶜ, U j
  have hAB : Ω ⊆ A ∪ B := fun x hx ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hΩ_cov hx)
    by_cases hjs : j ∈ S
    · exact Or.inl (mem_iUnion₂.mpr ⟨j, hjs, hj⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, hjs, hj⟩)
  have hAne : (Ω ∩ A).Nonempty := by
    obtain ⟨x, hx⟩ := hU_ne a
    exact ⟨x, hU_sub a hx, mem_iUnion₂.mpr ⟨a, Relation.ReflTransGen.refl, hx⟩⟩
  have hdisj : ¬ (Ω ∩ (A ∩ B)).Nonempty := by
    rintro ⟨x, _, hxA, hxB⟩
    obtain ⟨i, hiS, hxi⟩ := mem_iUnion₂.mp hxA
    obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.mp hxB
    exact hjS (Relation.ReflTransGen.tail hiS ⟨x, hxi, hxj⟩)
  by_contra hbS; obtain ⟨y, hy⟩ := hU_ne b
  exact hdisj (hconn.isPreconnected A B (isOpen_biUnion fun j _ ↦ hU_open j)
    (isOpen_biUnion fun j _ ↦ hU_open j) hAB hAne
    ⟨y, hU_sub b hy, mem_iUnion₂.mpr ⟨b, hbS, hy⟩⟩)

private lemma exists_massTransfer_smooth {N : ℕ} (hN : 0 < N) {Ω : Set Euclid3}
    (hconn : IsConnected Ω) {U : Fin N → Set Euclid3}
    (hU_open : ∀ j, IsOpen (U j)) (hU_sub : ∀ j, U j ⊆ Ω)
    (hU_ne : ∀ j, (U j).Nonempty) (hΩ_cov : Ω ⊆ ⋃ j, U j) :
    let r : Fin N := ⟨0, hN⟩
    ∃ ψ : Fin N → Fin N → Euclid3 → ℝ,
      (∀ m j, IsSmoothCompactSupportedOn (U j) (ψ m j)) ∧
      (∀ m x, ∑ j : Fin N, ψ m j x = 0) ∧
      (∀ m j, ∫ x : Euclid3, ψ m j x =
        (if j = r then (1 : ℝ) else 0) - (if j = m then (1 : ℝ) else 0)) := by
  classical
  let r : Fin N := ⟨0, hN⟩
  have hfor : ∀ m : Fin N, ∃ ψ : Fin N → Euclid3 → ℝ,
      (∀ j, IsSmoothCompactSupportedOn (U j) (ψ j)) ∧
      (∀ x, ∑ j : Fin N, ψ j x = 0) ∧
      (∀ j, ∫ x : Euclid3, ψ j x =
        (if j = r then (1 : ℝ) else 0) - (if j = m then (1 : ℝ) else 0)) := fun m ↦ by
    induction reflTransGen_adj_open hconn hU_open hU_sub hU_ne hΩ_cov m r
        using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨fun _ _ ↦ 0, fun j ↦ isSmoothCompactSupportedOn_zero (U j),
        fun _ ↦ by simp, fun j ↦ by simp⟩
    | @head a b hab _ ih =>
      obtain ⟨ψb, hψb_supp, hψb_sum, hψb_int⟩ := ih
      obtain ⟨η, hη_supp, hη_int⟩ := exists_smooth_unit_bump ((hU_open a).inter (hU_open b)) hab
      let ψ : Fin N → Euclid3 → ℝ := fun j x ↦
        ψb j x + (if j = b then η x else 0) - (if j = a then η x else 0)
      refine ⟨ψ, fun j ↦ ?_, fun x ↦ ?_, fun j ↦ ?_⟩
      · refine isSmoothCompactSupportedOn_sub (isSmoothCompactSupportedOn_add (hψb_supp j) ?_) ?_
        · by_cases hjb : j = b
          · subst hjb; simpa using isSmoothCompactSupportedOn_mono inter_subset_right hη_supp
          · simpa [hjb] using isSmoothCompactSupportedOn_zero (U j)
        · by_cases hja : j = a
          · subst hja; simpa using isSmoothCompactSupportedOn_mono inter_subset_left hη_supp
          · simpa [hja] using isSmoothCompactSupportedOn_zero (U j)
      · simp only [ψ, Finset.sum_sub_distrib, Finset.sum_add_distrib, hψb_sum x, zero_add,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
      · have hint1 : Integrable (ψb j) volume := integrable_of_smoothCompact (hψb_supp j)
        have hintη : Integrable η volume := integrable_of_smoothCompact hη_supp
        have hint2 : Integrable (fun x ↦ if j = b then η x else 0) volume := by
          by_cases hjb : j = b <;> simp [hjb, hintη]
        have hint3 : Integrable (fun x ↦ if j = a then η x else 0) volume := by
          by_cases hja : j = a <;> simp [hja, hintη]
        have heq_int : (∫ y : Euclid3, (ψb j y + (if j = b then η y else 0) -
            (if j = a then η y else 0))) =
            (∫ y : Euclid3, ψb j y) + (∫ y : Euclid3, if j = b then η y else 0) -
              (∫ y : Euclid3, if j = a then η y else 0) :=
          (integral_sub (hint1.add hint2) hint3).trans
            (congrArg (fun z ↦ z - ∫ y : Euclid3, if j = a then η y else 0)
              (integral_add hint1 hint2))
        change (∫ y : Euclid3, (ψb j y + (if j = b then η y else 0) -
            (if j = a then η y else 0))) = _
        rw [heq_int, hψb_int j]
        have hi2 : (∫ x : Euclid3, if j = b then η x else 0) = if j = b then 1 else 0 := by
          by_cases hjb : j = b <;> simp [hjb, hη_int]
        have hi3 : (∫ x : Euclid3, if j = a then η x else 0) = if j = a then 1 else 0 := by
          by_cases hja : j = a <;> simp [hja, hη_int]
        rw [hi2, hi3]; ring
  choose ψ hψ_supp hψ_sum hψ_int using hfor
  exact ⟨ψ, hψ_supp, hψ_sum, hψ_int⟩

private lemma isBounded_of_isBoundedLipschitzDomain {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) : Bornology.IsBounded Ω := by
  obtain ⟨N, V, x₀, _, R₁, _, _, hcov, hstar, _, _⟩ :=
    TauCeti.PDE.exists_starShaped_cover_of_isBoundedLipschitzDomain hΩ
  refine (isBounded_iUnion.mpr fun i : Fin N ↦ isBounded_ball (x := x₀ i) (r := R₁ i)).subset ?_
  intro x hx; obtain ⟨i, hiV⟩ := mem_iUnion.mp (hcov (subset_closure hx))
  exact mem_iUnion.mpr ⟨i, (TauCeti.PDE.isStarShapedBall_iff.mp (hstar i)).2.2.2.2.1 ⟨hx, hiV⟩⟩

private lemma isStarShapedWRT_of_isStarShapedBall {U : Set Euclid3} {x₀ : Euclid3} {r₀ R₁ : ℝ}
    (h : TauCeti.PDE.IsStarShapedBall U x₀ r₀ R₁) :
    TauCeti.PDE.IsStarShapedWRT U (ball x₀ r₀) := by
  intro x hx y hy t ht
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hseg := (TauCeti.PDE.isStarShapedBall_iff.mp h).2.2.2.2.2 y hy x hx (1 - t) h1t
  rwa [sub_sub_cancel, add_comm] at hseg

private lemma exists_smooth_bogovskii_boundedLipschitz_lp {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) (hconn : IsConnected Ω) {q : ℝ} (hq : 1 < q) :
    ∃ (B : 𝓓(op Ω hΩ.isOpen, ℝ) →ₗ[ℝ] Fin 3 → 𝓓(op Ω hΩ.isOpen, ℝ)) (C₀ : ℝ),
      0 < C₀ ∧
      (∀ φ : 𝓓(op Ω hΩ.isOpen, ℝ), ∫ x : Euclid3, φ x = 0 →
        ∀ x : Euclid3, ∑ j : Fin 3, partialDerivReal j (B φ j) x = φ x) ∧
      ∀ φ : 𝓓(op Ω hΩ.isOpen, ℝ),
        (eLpNorm (fun x : Euclid3 ↦ WithLp.toLp 2 (fun j : Fin 3 ↦
            gradient (B φ j : Euclid3 → ℝ) x)) (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤
          C₀ * (eLpNorm (φ : Euclid3 → ℝ) (ENNReal.ofReal q) (volume.restrict Ω)).toReal := by
  classical
  obtain ⟨N, V, x₀, r₀, R₁, θ, hV_open, hV_cov, hstar, hθ_supp, hθ_sum⟩ :=
    TauCeti.PDE.exists_starShaped_cover_of_isBoundedLipschitzDomain hΩ
  let U : Fin N → Set Euclid3 := fun j ↦ Ω ∩ V j
  have hU_open : ∀ j, IsOpen (U j) := fun j ↦ hΩ.isOpen.inter (hV_open j)
  have hU_sub : ∀ j, U j ⊆ Ω := fun _ ↦ inter_subset_left
  have hr₀ : ∀ j, 0 < r₀ j := fun j ↦ (TauCeti.PDE.isStarShapedBall_iff.mp (hstar j)).2.1
  have hR₁_pos : ∀ j, 0 < R₁ j := fun j ↦
    (hr₀ j).trans (TauCeti.PDE.isStarShapedBall_iff.mp (hstar j)).2.2.1
  have hB_sub_U : ∀ j, ball (x₀ j) (r₀ j) ⊆ U j := fun j ↦
    (TauCeti.PDE.isStarShapedBall_iff.mp (hstar j)).2.2.2.1
  have hU_sub_R₁ : ∀ j, U j ⊆ ball (x₀ j) (R₁ j) := fun j ↦
    (TauCeti.PDE.isStarShapedBall_iff.mp (hstar j)).2.2.2.2.1
  have hU_ne : ∀ j, (U j).Nonempty := fun j ↦ ⟨x₀ j, hB_sub_U j (mem_ball_self (hr₀ j))⟩
  have hN : 0 < N := by
    obtain ⟨y₀, hy₀⟩ := hconn.nonempty
    obtain ⟨j₀, _⟩ := mem_iUnion.mp (hV_cov (subset_closure hy₀))
    exact Fin.pos j₀
  have hΩ_cov : Ω ⊆ ⋃ j, U j := fun x hx ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hV_cov (subset_closure hx))
    exact mem_iUnion.mpr ⟨j, hx, hj⟩
  choose bump hbump_supp hbump_int using
    fun j : Fin N ↦ exists_smooth_unit_bump isOpen_ball (⟨x₀ j, mem_ball_self (hr₀ j)⟩)
  obtain ⟨ψ, hψ_supp, hψ_sum, hψ_int⟩ :=
    exists_massTransfer_smooth hN hconn hU_open hU_sub hU_ne hΩ_cov
  let piece : Fin N → (Euclid3 → ℝ) → Euclid3 → ℝ := fun j f x ↦
    θ j x * f x + ∑ m : Fin N, (∫ y : Euclid3, θ m y * f y) * ψ m j x
  have hpiece_supp : ∀ (j : Fin N) (φ : 𝓓(op Ω hΩ.isOpen, ℝ)),
      IsSmoothCompactSupportedOn (U j) (piece j φ) := fun j φ ↦
    isSmoothCompactSupportedOn_add
      ⟨φ.hasCompactSupport.mul_left, (hθ_supp j).1.2.1.mul φ.contDiff,
        subset_inter ((tsupport_mul_subset_right (f := θ j) (g := φ)).trans φ.tsupport_subset)
          ((tsupport_mul_subset_left (f := θ j) (g := φ)).trans (hθ_supp j).1.2.2)⟩
      (isSmoothCompactSupportedOn_finsetSum Finset.univ
        fun m _ ↦ isSmoothCompactSupportedOn_smul _ (hψ_supp m j))
  have hpiece_int : ∀ (j : Fin N) (φ : 𝓓(op Ω hΩ.isOpen, ℝ)),
      ∫ x : Euclid3, φ x = 0 → ∫ x : Euclid3, piece j φ x = 0 := by
    intro j φ hφ0
    have hint_θ : ∀ m : Fin N, Integrable (fun x : Euclid3 ↦ θ m x * φ x) volume := fun m ↦
      ((hθ_supp m).1.2.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left
    have hint_ψ : ∀ m : Fin N,
        Integrable (fun x : Euclid3 ↦ (∫ y : Euclid3, θ m y * φ y) * ψ m j x) volume := fun m ↦
      (integrable_of_smoothCompact (hψ_supp m j)).const_mul _
    have hsum_θ : ∑ m : Fin N, ∫ y : Euclid3, θ m y * φ y = 0 := by
      rw [← integral_finsetSum Finset.univ fun m _ ↦ hint_θ m]
      have heq : (fun y : Euclid3 ↦ ∑ m : Fin N, θ m y * φ y) = φ := by
        ext y; rw [← Finset.sum_mul]
        by_cases hy : y ∈ Ω
        · rw [hθ_sum y (subset_closure hy), one_mul]
        · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (φ.tsupport_subset hm)]
      rw [heq, hφ0]
    dsimp only [piece]
    rw [integral_add (hint_θ j) (integrable_finsetSum Finset.univ fun m _ ↦ hint_ψ m),
      integral_finsetSum Finset.univ fun m _ ↦ hint_ψ m]
    simp_rw [integral_const_mul, hψ_int _ j, mul_sub]
    have hs1 : (∑ m : Fin N, (∫ y : Euclid3, θ m y * φ y) * if j = ⟨0, hN⟩ then 1 else 0) =
        (∑ m : Fin N, ∫ y : Euclid3, θ m y * φ y) * if j = ⟨0, hN⟩ then 1 else 0 :=
      (Finset.sum_mul _ _ _).symm
    have hs2 : (∑ m : Fin N, (∫ y : Euclid3, θ m y * φ y) * if j = m then 1 else 0) =
        ∫ y : Euclid3, θ j y * φ y := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [Finset.sum_sub_distrib, hs1, hs2, hsum_θ, zero_mul, zero_sub, add_neg_cancel]
  let rawPiece : Fin N → (Euclid3 → ℝ) → Fin 3 → Euclid3 → ℝ := fun j f k x ↦
    (TauCeti.PDE.bogovskiiRawCoord (bump j) (fun y ↦ (piece j f y : ℂ)) k x).re
  have hraw_supp : ∀ (j : Fin N) (φ : 𝓓(op Ω hΩ.isOpen, ℝ)) (k : Fin 3),
      IsSmoothCompactSupportedOn Ω (rawPiece j φ k) := fun j φ k ↦ by
    have hre : IsSmoothCompactSupportedOn (U j) (fun x : Euclid3 ↦ (piece j φ x : ℂ).re) :=
      hpiece_supp j φ
    exact isSmoothCompactSupportedOn_mono (hU_sub j)
      (TauCeti.PDE.isSmoothCompactVec3TestOn_bogovskiiRaw
        (isStarShapedWRT_of_isStarShapedBall (hstar j)) (hbump_supp j)
        hre (by simpa using isSmoothCompactSupportedOn_zero (U j)) k).1
  let Bfun : 𝓓(op Ω hΩ.isOpen, ℝ) → Fin 3 → 𝓓(op Ω hΩ.isOpen, ℝ) := fun φ k ↦
    ⟨fun x ↦ ∑ j : Fin N, rawPiece j φ k x,
      (isSmoothCompactSupportedOn_finsetSum Finset.univ fun j _ ↦ hraw_supp j φ k).2.1,
      (isSmoothCompactSupportedOn_finsetSum Finset.univ fun j _ ↦ hraw_supp j φ k).1,
      (isSmoothCompactSupportedOn_finsetSum Finset.univ fun j _ ↦ hraw_supp j φ k).2.2⟩
  have hpiece_linear : ∀ (j : Fin N) (c₁ c₂ : ℝ) (φ₁ φ₂ : 𝓓(op Ω hΩ.isOpen, ℝ)),
      piece j (c₁ • φ₁ + c₂ • φ₂) = c₁ • piece j φ₁ + c₂ • piece j φ₂ := by
    intro j c₁ c₂ φ₁ φ₂
    have hint_θ : ∀ (m : Fin N) (g : 𝓓(op Ω hΩ.isOpen, ℝ)),
        Integrable (fun y : Euclid3 ↦ θ m y * g y) volume := fun m g ↦
      ((hθ_supp m).1.2.1.continuous.mul g.continuous).integrable_of_hasCompactSupport
        g.hasCompactSupport.mul_left
    ext x
    simp only [piece, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hint_m : ∀ m : Fin N,
        (∫ y : Euclid3, θ m y * (c₁ * φ₁ y + c₂ * φ₂ y)) =
          c₁ * (∫ y : Euclid3, θ m y * φ₁ y) + c₂ * (∫ y : Euclid3, θ m y * φ₂ y) := fun m ↦ by
      have heq : (fun y : Euclid3 ↦ θ m y * (c₁ * φ₁ y + c₂ * φ₂ y)) =
          fun y ↦ c₁ * (θ m y * φ₁ y) + c₂ * (θ m y * φ₂ y) := by ext y; ring
      rw [heq, integral_add ((hint_θ m φ₁).const_mul c₁) ((hint_θ m φ₂).const_mul c₂),
        integral_const_mul, integral_const_mul]
    simp_rw [hint_m, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]; ring
  let B : 𝓓(op Ω hΩ.isOpen, ℝ) →ₗ[ℝ] Fin 3 → 𝓓(op Ω hΩ.isOpen, ℝ) :=
    { toFun := Bfun
      map_add' := fun φ₁ φ₂ ↦ by
        ext k x
        have hsum : ∀ j : Fin N, rawPiece j (φ₁ + φ₂) k x =
            rawPiece j φ₁ k x + rawPiece j φ₂ k x := fun j ↦ by
          have hp := hpiece_linear j 1 1 φ₁ φ₂; simp only [one_smul] at hp
          have hC : (fun y : Euclid3 ↦ (piece j (φ₁ + φ₂) y : ℂ)) =
              Complex.ofReal ∘ piece j φ₁ + Complex.ofReal ∘ piece j φ₂ := by ext y; simp [hp]
          dsimp only [rawPiece]
          rw [hC, TauCeti.PDE.bogovskiiRawCoord_add_left (hbump_supp j).2.1.continuous
            (hbump_supp j).1
            (Complex.continuous_ofReal.comp (hpiece_supp j φ₁).2.1.continuous)
            ((hpiece_supp j φ₁).1.comp_left Complex.ofReal_zero)
            (Complex.continuous_ofReal.comp (hpiece_supp j φ₂).2.1.continuous)
            ((hpiece_supp j φ₂).1.comp_left Complex.ofReal_zero) k]; rfl
        change ∑ j : Fin N, rawPiece j (φ₁ + φ₂) k x =
          (∑ j : Fin N, rawPiece j φ₁ k x) + (∑ j : Fin N, rawPiece j φ₂ k x)
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hsum j
      map_smul' := fun c φ ↦ by
        ext k x
        have hsm : ∀ j : Fin N, rawPiece j (c • φ) k x = c * rawPiece j φ k x := fun j ↦ by
          have hp : piece j (c • φ) = c • piece j φ := by simpa using hpiece_linear j c 0 φ 0
          have hC : (fun y : Euclid3 ↦ (piece j (c • φ) y : ℂ)) =
              (c : ℂ) • (fun y ↦ (piece j φ y : ℂ)) := by ext y; simp [hp]
          dsimp only [rawPiece]; rw [hC, TauCeti.PDE.bogovskiiRawCoord_smul_left]; simp
        change ∑ j : Fin N, rawPiece j (c • φ) k x = c * ∑ j : Fin N, rawPiece j φ k x
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hsm j }
  have hraw_bd : ∀ j : Fin N, ∃ Cj : ℝ≥0, ∀ (k l : Fin 3) (φ : 𝓓(op Ω hΩ.isOpen, ℝ)),
      eLpNorm (partialDerivReal l (rawPiece j φ k)) (ENNReal.ofReal q) volume ≤
        Cj * eLpNorm (piece j φ) (ENNReal.ofReal q) volume := by
    intro j
    let bumpShift : Euclid3 → ℝ := fun y ↦ bump j (y + x₀ j)
    have hbs_cd : ContDiff ℝ ∞ bumpShift :=
      (hbump_supp j).2.1.comp (contDiff_id.add contDiff_const)
    have hbs_supp : tsupport bumpShift ⊆ ball 0 (R₁ j) := fun y hy ↦ by
      have hy' : y + x₀ j ∈ tsupport (bump j) := by
        rw [tsupport] at hy ⊢
        exact (continuous_id.add continuous_const).closure_preimage_subset _ hy
      rw [mem_ball_zero_iff]
      simpa [mem_ball, dist_eq_norm] using hU_sub_R₁ j (hB_sub_U j ((hbump_supp j).2.2 hy'))
    obtain ⟨Cj, hCj⟩ := TauCeti.PDE.exists_eLpNorm_partialDeriv_bogovskiiRawCoord_le
      hbs_cd (hR₁_pos j) hbs_supp hq
    refine ⟨Cj, fun k l φ ↦ ?_⟩
    let hShift : Euclid3 → ℂ := fun y ↦ (piece j φ (y + x₀ j) : ℂ)
    have hhS_cd : ContDiff ℝ ∞ hShift :=
      Complex.ofRealCLM.contDiff.comp ((hpiece_supp j φ).2.1.comp (contDiff_id.add contDiff_const))
    have hhS_supp : tsupport hShift ⊆ ball 0 (R₁ j) := fun y hy ↦ by
      have hy' : y + x₀ j ∈ tsupport (piece j φ) := by
        have hpre : Function.support hShift =
            (fun z ↦ z + x₀ j) ⁻¹' Function.support (piece j φ) := by ext z; simp [hShift]
        rw [tsupport, hpre] at hy
        exact (continuous_id.add continuous_const).closure_preimage_subset _ hy
      rw [mem_ball_zero_iff]
      simpa [mem_ball, dist_eq_norm] using hU_sub_R₁ j ((hpiece_supp j φ).2.2 hy')
    have hshift_raw : ∀ z : Euclid3,
        TauCeti.PDE.bogovskiiRawCoord (bump j) (fun y ↦ (piece j φ y : ℂ)) k z =
          TauCeti.PDE.bogovskiiRawCoord bumpShift hShift k (z - x₀ j) := fun z ↦ by
      simp only [TauCeti.PDE.bogovskiiRawCoord_apply, bumpShift, hShift]
      congr 1; refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      congr 1; refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
      rw [show z - x₀ j + w + x₀ j = z + w by abel,
        show z - x₀ j - s • w + x₀ j = z - s • w by abel,
        show z - x₀ j + s • w + x₀ j = z + s • w by abel,
        show z - x₀ j - w + x₀ j = z - w by abel]
    have hcd_s := TauCeti.PDE.contDiff_bogovskiiRawCoord hbs_cd
      (hasCompactSupport_of_tsupport_ball hbs_supp)
      hhS_cd (hasCompactSupport_of_tsupport_ball hhS_supp) k
    have hshift_deriv : ∀ z : Euclid3,
        partialDerivReal l (rawPiece j φ k) z =
          (partialDerivComplex l
            (TauCeti.PDE.bogovskiiRawCoord bumpShift hShift k) (z - x₀ j)).re := fun z ↦ by
      have hfn : rawPiece j φ k = fun u ↦
          (TauCeti.PDE.bogovskiiRawCoord bumpShift hShift k (u - x₀ j)).re := by
        ext u; simp [rawPiece, hshift_raw u]
      rw [hfn, partialDerivReal_apply, partialDerivComplex_apply]
      have hd1 : HasFDerivAt (fun u : Euclid3 ↦
          TauCeti.PDE.bogovskiiRawCoord bumpShift hShift k (u - x₀ j))
          (fderiv ℝ (TauCeti.PDE.bogovskiiRawCoord bumpShift hShift k) (z - x₀ j)) z := by
        have h0 := (hcd_s.differentiable (by simp) _).hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const (x₀ j))
        rwa [ContinuousLinearMap.comp_id] at h0
      have hd2 := Complex.reCLM.hasFDerivAt.comp z hd1
      change fderiv ℝ (Complex.reCLM ∘ fun u ↦
        TauCeti.PDE.bogovskiiRawCoord bumpShift hShift k (u - x₀ j)) z _ = _
      rw [hd2.fderiv]; rfl
    have hm_raw : AEStronglyMeasurable (partialDerivReal l (rawPiece j φ k)) volume :=
      (((hraw_supp j φ k).2.1.fderiv_right (m := 0) (by simp)).clm_apply
        contDiff_const).continuous.aestronglyMeasurable
    have hm_hS : AEStronglyMeasurable (fun y : Euclid3 ↦ (piece j φ y : ℂ)) volume :=
      (Complex.continuous_ofReal.comp (hpiece_supp j φ).2.1.continuous).aestronglyMeasurable
    calc eLpNorm (partialDerivReal l (rawPiece j φ k)) (ENNReal.ofReal q) volume
        ≤ eLpNorm (fun z : Euclid3 ↦
            partialDerivComplex l
              (TauCeti.PDE.bogovskiiRawCoord bumpShift hShift k) (z - x₀ j))
            (ENNReal.ofReal q) volume :=
          eLpNorm_le_of_norm_le hm_raw (ae_of_all _ fun z ↦ by
            rw [hshift_deriv z, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
      _ = eLpNorm (partialDerivComplex l
            (TauCeti.PDE.bogovskiiRawCoord bumpShift hShift k)) (ENNReal.ofReal q) volume :=
          eLpNorm_sub_right _ (x₀ j) _
      _ ≤ Cj * eLpNorm hShift (ENNReal.ofReal q) volume := hCj k l hShift hhS_cd hhS_supp
      _ = Cj * eLpNorm (fun y : Euclid3 ↦ (piece j φ y : ℂ)) (ENNReal.ofReal q) volume := by
          rw [eLpNorm_add_right (fun y : Euclid3 ↦ (piece j φ y : ℂ)) (x₀ j) _]
      _ = Cj * eLpNorm (piece j φ) (ENNReal.ofReal q) volume := by
          congr 1; exact eLpNorm_congr_norm_ae hm_hS
            (hpiece_supp j φ).2.1.continuous.aestronglyMeasurable
            (ae_of_all _ fun y ↦ by simp [Complex.norm_real])
  choose Craw hCraw using hraw_bd
  have hΩ_fin : volume Ω < ⊤ :=
    volume_lt_top_of_isBounded (isBounded_of_isBoundedLipschitzDomain hΩ)
  have hpiece_bd : ∀ j : Fin N, ∃ Cp : ℝ≥0, ∀ φ : 𝓓(op Ω hΩ.isOpen, ℝ),
      eLpNorm (piece j φ) (ENNReal.ofReal q) volume ≤
        Cp * eLpNorm (φ : Euclid3 → ℝ) (ENNReal.ofReal q) volume := by
    intro j
    let p : ENNReal := ENNReal.ofReal q
    have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
    let p' : ENNReal := ENNReal.ofReal (q / (q - 1))
    let Cvol : ℝ≥0 := (eLpNorm (fun _ : Euclid3 ↦ (1 : ℝ)) p' (volume.restrict Ω)).toNNReal
    have hCvol_ne : eLpNorm (fun _ : Euclid3 ↦ (1 : ℝ)) p' (volume.restrict Ω) ≠ ⊤ := by
      have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_fin⟩
      exact (memLp_const (1 : ℝ)).eLpNorm_ne_top
    let Cp : ℝ≥0 := 1 + ∑ m : Fin N, Cvol * (eLpNorm (ψ m j) p volume).toNNReal
    refine ⟨Cp, fun φ ↦ ?_⟩
    have hθ_mul_le : ∀ m : Fin N,
        eLpNorm (fun x : Euclid3 ↦ θ m x * φ x) p volume ≤
          eLpNorm (φ : Euclid3 → ℝ) p volume := fun m ↦
      eLpNorm_le_of_norm_le ((hθ_supp m).1.2.1.continuous.mul φ.continuous).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hθ_supp m).2 x).1]
          exact mul_le_of_le_one_left (abs_nonneg _) ((hθ_supp m).2 x).2)
    have h2 : ∀ m : Fin N,
        eLpNorm (fun x : Euclid3 ↦ (∫ y : Euclid3, θ m y * φ y) * ψ m j x) p volume ≤
          (Cvol * (eLpNorm (ψ m j) p volume).toNNReal : ℝ≥0∞) *
            eLpNorm (φ : Euclid3 → ℝ) p volume := fun m ↦ by
      have hint_eq : ∫ y : Euclid3, θ m y * φ y = ∫ y in Ω, θ m y * φ y := by
        rw [← integral_indicator hΩ.isOpen.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ Ω
        · rw [indicator_of_mem hy]
        · simp [indicator_of_notMem hy,
            image_eq_zero_of_notMem_tsupport fun hm ↦ hy (φ.tsupport_subset hm)]
      have hdom_θφ : eLpNorm (fun y : Euclid3 ↦ θ m y * φ y) p (volume.restrict Ω) ≤
          eLpNorm (φ : Euclid3 → ℝ) p volume :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hθ_mul_le m)
      have habs_int : ENNReal.ofReal |∫ y : Euclid3, θ m y * φ y| ≤
          (Cvol : ℝ≥0∞) * eLpNorm (φ : Euclid3 → ℝ) p volume := by
        dsimp only [Cvol]; rw [hint_eq, ENNReal.coe_toNNReal hCvol_ne]
        exact (holder_ofReal_abs_integral_le hq
          ((hθ_supp m).1.2.1.continuous.mul φ.continuous).aestronglyMeasurable).trans
          (mul_le_mul' le_rfl hdom_θφ)
      change eLpNorm ((∫ y : Euclid3, θ m y * φ y) • ψ m j) p volume ≤ _
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
        ENNReal.coe_toNNReal (eLpNorm_of_smoothCompact_ne_top (hψ_supp m j) p)]
      calc ENNReal.ofReal |∫ y : Euclid3, θ m y * φ y| * eLpNorm (ψ m j) p volume
          ≤ ((Cvol : ℝ≥0∞) * eLpNorm (φ : Euclid3 → ℝ) p volume) * eLpNorm (ψ m j) p volume :=
            mul_le_mul' habs_int le_rfl
        _ = (Cvol : ℝ≥0∞) * eLpNorm (ψ m j) p volume * eLpNorm (φ : Euclid3 → ℝ) p volume := by ring
    calc eLpNorm (piece j φ) p volume
        ≤ eLpNorm (fun x : Euclid3 ↦ θ j x * φ x) p volume +
            eLpNorm (fun x : Euclid3 ↦ ∑ m : Fin N, (∫ y : Euclid3, θ m y * φ y) * ψ m j x)
              p volume := eLpNorm_add_le hp1
      _ ≤ eLpNorm (φ : Euclid3 → ℝ) p volume +
            ∑ m : Fin N, eLpNorm (fun x : Euclid3 ↦
              (∫ y : Euclid3, θ m y * φ y) * ψ m j x) p volume := by
          refine add_le_add (hθ_mul_le j) ?_
          rw [← Finset.sum_fn]
          exact eLpNorm_sum_le hp1
      _ ≤ 1 * eLpNorm (φ : Euclid3 → ℝ) p volume +
            ∑ m : Fin N, (Cvol * (eLpNorm (ψ m j) p volume).toNNReal : ℝ≥0∞) *
              eLpNorm (φ : Euclid3 → ℝ) p volume := by
          rw [one_mul]; exact add_le_add le_rfl (Finset.sum_le_sum fun m _ ↦ h2 m)
      _ = (Cp : ℝ≥0∞) * eLpNorm (φ : Euclid3 → ℝ) p volume := by
          rw [← Finset.sum_mul]; dsimp only [Cp]; push_cast; ring
  choose Cpiece hCpiece using hpiece_bd
  let Ctot : ℝ := 9 * (∑ j : Fin N, (Craw j : ℝ) * (Cpiece j : ℝ)) + 1
  have hCtot_pos : 0 < Ctot := by dsimp only [Ctot]; positivity
  refine ⟨B, Ctot, hCtot_pos, fun φ hφ0 x ↦ ?_, fun φ ↦ ?_⟩
  · have hdiv_j : ∀ j : Fin N,
        ∑ k : Fin 3, partialDerivReal k (rawPiece j φ k) x = piece j φ x := fun j ↦ by
      have hp := hpiece_supp j φ
      have hdivC := TauCeti.PDE.divOfGrad_classicalGrad_bogovskiiRaw
        (hbump_supp j).2.1 (hbump_supp j).1
        (Complex.ofRealCLM.contDiff.comp hp.2.1)
        (hp.1.comp_left Complex.ofReal_zero) x
      have hre_lhs : (TauCeti.PDE.divOfGrad
          (TauCeti.PDE.classicalGradVec3C
            (TauCeti.PDE.bogovskiiRaw (bump j) (fun y ↦ (piece j φ y : ℂ))) x)).re =
          ∑ k : Fin 3, partialDerivReal k (rawPiece j φ k) x := by
        simp only [TauCeti.PDE.divOfGrad_def, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hdiff : ∀ i : Fin 3, DifferentiableAt ℝ
            (fun y ↦ TauCeti.PDE.bogovskiiRaw (bump j) (fun z ↦ (piece j φ z : ℂ)) y i) x :=
          fun i ↦ ((TauCeti.PDE.contDiff_bogovskiiRawCoord (hbump_supp j).2.1 (hbump_supp j).1
            (Complex.ofRealCLM.contDiff.comp hp.2.1)
            (hp.1.comp_left Complex.ofReal_zero) i).differentiable (by simp)).differentiableAt
        rw [TauCeti.PDE.classicalGradVec3C_eq_partialDerivComplex hdiff k k,
          TauCeti.PDE.partialDerivComplex_eq_re_add_I_im (hdiff k) k]; simp [rawPiece]
      have hre_rhs : (((∫ y : Euclid3, bump j y : ℝ) : ℂ) * (piece j φ x : ℂ) -
          (∫ y : Euclid3, (piece j φ y : ℂ)) * (bump j x : ℂ)).re = piece j φ x := by
        have hintC : ∫ y : Euclid3, (piece j φ y : ℂ) = 0 := by
          rw [integral_complex_ofReal, hpiece_int j φ hφ0, Complex.ofReal_zero]
        rw [hbump_int j, hintC]; simp
      exact hre_lhs.symm.trans ((congrArg Complex.re hdivC).trans hre_rhs)
    have hpd_sum : ∀ k : Fin 3,
        partialDerivReal k (B φ k) x =
          ∑ j : Fin N, partialDerivReal k (rawPiece j φ k) x := fun k ↦ by
      have hdiff : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          DifferentiableAt ℝ (rawPiece j φ k) x := fun j _ ↦
        ((hraw_supp j φ k).2.1.differentiable (by simp)).differentiableAt
      rw [partialDerivReal_apply]
      have hBeq : (B φ k : Euclid3 → ℝ) = ∑ j ∈ Finset.univ, fun y ↦ rawPiece j φ k y := by
        ext y; simp [B, Bfun]
      rw [hBeq, fderiv_sum hdiff, sum_apply]; rfl
    simp_rw [hpd_sum]; rw [Finset.sum_comm]; simp_rw [hdiv_j]
    simp only [piece, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hzero : ∑ j : Fin N, ∑ m : Fin N, (∫ y : Euclid3, θ m y * φ y) * ψ m j x = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [← Finset.mul_sum, hψ_sum m x, mul_zero]
    rw [hzero, add_zero]
    by_cases hx : x ∈ Ω
    · rw [hθ_sum x (subset_closure hx), one_mul]
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)]
  · let p : ENNReal := ENNReal.ofReal q
    have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
    have hgrad_pt : ∀ y : Euclid3,
        ‖WithLp.toLp 2 (fun k : Fin 3 ↦ gradient (B φ k : Euclid3 → ℝ) y)‖ ≤
          ∑ k : Fin 3, ∑ l : Fin 3, ∑ j : Fin N,
            |partialDerivReal l (rawPiece j φ k) y| := fun y ↦ by
      refine (norm_toLp3_le_sum _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hg_norm : ‖gradient (B φ k : Euclid3 → ℝ) y‖ ≤
          ∑ l : Fin 3, |gradient (B φ k : Euclid3 → ℝ) y l| := by
        simpa [Real.norm_eq_abs] using
          norm_toLp3_le_sum (fun l : Fin 3 ↦ gradient (B φ k : Euclid3 → ℝ) y l)
      refine hg_norm.trans (Finset.sum_le_sum fun l _ ↦ ?_)
      have hgl : gradient (B φ k : Euclid3 → ℝ) y l =
          ∑ j : Fin N, partialDerivReal l (rawPiece j φ k) y := by
        rw [gradient_apply_eq_partialDerivReal, partialDerivReal_apply]
        have hdiff : ∀ j ∈ (Finset.univ : Finset (Fin N)),
            DifferentiableAt ℝ (rawPiece j φ k) y := fun j _ ↦
          ((hraw_supp j φ k).2.1.differentiable (by simp)).differentiableAt
        have hBeq : (B φ k : Euclid3 → ℝ) = ∑ j ∈ Finset.univ, fun z ↦ rawPiece j φ k z := by
          ext z; simp [B, Bfun]
        rw [hBeq, fderiv_sum hdiff, sum_apply]; simp [partialDerivReal_apply]
      rw [hgl]; exact Finset.abs_sum_le_sum_abs _ _
    have hm_pd : ∀ k l j, AEStronglyMeasurable (partialDerivReal l (rawPiece j φ k)) volume :=
      fun k l j ↦ (((hraw_supp j φ k).2.1.fderiv_right (m := 0) (by simp)).clm_apply
        contDiff_const).continuous.aestronglyMeasurable
    have hm_grad : AEStronglyMeasurable
        (fun y : Euclid3 ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ gradient (B φ k : Euclid3 → ℝ) y))
        volume :=
      aestronglyMeasurable_toLp3 fun k ↦
        (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp_aestronglyMeasurable
          ((B φ k).contDiff.fderiv_right (m := 0) (by simp)).continuous.aestronglyMeasurable
    have hφ_res : eLpNorm (φ : Euclid3 → ℝ) p volume =
        eLpNorm (φ : Euclid3 → ℝ) p (volume.restrict Ω) :=
      (eLpNorm_restrict_eq_of_support_subset φ.continuous.aestronglyMeasurable
        ((subset_tsupport _).trans φ.tsupport_subset)).symm
    have hφ_fin : eLpNorm (φ : Euclid3 → ℝ) p (volume.restrict Ω) ≠ ⊤ := by
      rw [← hφ_res]
      exact (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).eLpNorm_ne_top
    have h_eLp : eLpNorm (fun y : Euclid3 ↦
        WithLp.toLp 2 (fun k : Fin 3 ↦ gradient (B φ k : Euclid3 → ℝ) y)) p (volume.restrict Ω) ≤
        ENNReal.ofReal Ctot * eLpNorm (φ : Euclid3 → ℝ) p (volume.restrict Ω) := by
      calc eLpNorm (fun y : Euclid3 ↦
              WithLp.toLp 2 (fun k : Fin 3 ↦ gradient (B φ k : Euclid3 → ℝ) y))
            p (volume.restrict Ω)
          ≤ eLpNorm (fun y : Euclid3 ↦
              WithLp.toLp 2 (fun k : Fin 3 ↦ gradient (B φ k : Euclid3 → ℝ) y)) p volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
        _ ≤ eLpNorm (fun y : Euclid3 ↦ ∑ k : Fin 3, ∑ l : Fin 3, ∑ j : Fin N,
              |partialDerivReal l (rawPiece j φ k) y|) p volume :=
            eLpNorm_le_of_norm_le hm_grad (ae_of_all _ fun y ↦ (hgrad_pt y).trans_eq
              (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm)
        _ ≤ ∑ k : Fin 3, ∑ l : Fin 3, ∑ j : Fin N,
              eLpNorm (partialDerivReal l (rawPiece j φ k)) p volume := by
            rw [← Finset.sum_fn]
            refine (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [← Finset.sum_fn]
            refine (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun l _ ↦ ?_)
            rw [← Finset.sum_fn]
            refine (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            exact (eLpNorm_norm (partialDerivReal l (rawPiece j φ k)) (hm_pd k l j)).le
        _ ≤ ∑ _k : Fin 3, ∑ _l : Fin 3, ∑ j : Fin N,
              ((Craw j : ℝ≥0∞) * (Cpiece j : ℝ≥0∞)) *
                eLpNorm (φ : Euclid3 → ℝ) p volume := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
              Finset.sum_le_sum fun j _ ↦ ?_
            calc eLpNorm (partialDerivReal l (rawPiece j φ k)) p volume
                ≤ (Craw j : ℝ≥0∞) * eLpNorm (piece j φ) p volume := hCraw j k l φ
              _ ≤ (Craw j : ℝ≥0∞) * ((Cpiece j : ℝ≥0∞) * eLpNorm (φ : Euclid3 → ℝ) p volume) :=
                  mul_le_mul' le_rfl (hCpiece j φ)
              _ = ((Craw j : ℝ≥0∞) * (Cpiece j : ℝ≥0∞)) *
                    eLpNorm (φ : Euclid3 → ℝ) p volume := by ring
        _ ≤ ENNReal.ofReal Ctot * eLpNorm (φ : Euclid3 → ℝ) p (volume.restrict Ω) := by
            rw [← hφ_res]
            simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_ofNat]
            refine mul_le_mul' ?_ le_rfl
            have hsum_nn : 0 ≤ ∑ j : Fin N, (Craw j : ℝ) * (Cpiece j : ℝ) :=
              Finset.sum_nonneg fun j _ ↦ by positivity
            have heq : (3 : ℝ≥0∞) * (3 * ∑ j : Fin N, (Craw j : ℝ≥0∞) * (Cpiece j : ℝ≥0∞)) =
                ENNReal.ofReal (3 * (3 * ∑ j : Fin N, (Craw j : ℝ) * (Cpiece j : ℝ))) := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity)]
              simp [ENNReal.ofReal_mul]
            rw [mul_assoc, heq]; exact ENNReal.ofReal_le_ofReal (by dsimp only [Ctot]; linarith)
    rw [← ENNReal.toReal_ofReal hCtot_pos.le, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_fin) h_eLp

end SmoothSolver

/-! ### Section 2: Density Extension and Main Bogovskii Existence Theorem -/

section DensityExtension

private lemma exists_seq_testFunction_zeroMean_tendsto {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hbdd : IsBounded Ω) (hne : Ω.Nonempty) {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)} (hf : f ∈ lqZeroMeanSubmodule Ω q) :
    ∃ φ : ℕ → 𝓓(op Ω hΩ, ℝ),
      (∀ n : ℕ, ∫ x : Euclid3, φ n x = 0) ∧
      Tendsto (fun n : ℕ ↦ tfLp Ω hΩ (ENNReal.ofReal q) (φ n)) atTop (𝓝 f) := by
  let p : ENNReal := ENNReal.ofReal q
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
  have hp_top : p ≠ ⊤ := ENNReal.ofReal_ne_top
  let f₀ : Euclid3 → ℝ := Ω.indicator (f : Euclid3 → ℝ)
  have hf₀ : MemLp f₀ p volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr (Lp.memLp f)
  have hΩ_ne_univ : Ω ≠ univ := by
    intro huniv
    obtain ⟨R, hR⟩ := (huniv ▸ hbdd).subset_ball (0 : Euclid3)
    have hpt := mem_ball_zero_iff.mp (hR (mem_univ (WithLp.toLp 2 (fun _ : Fin 3 ↦ R + 1))))
    have hge := PiLp.norm_apply_le (WithLp.toLp 2 (fun _ : Fin 3 ↦ R + 1)) (0 : Fin 3)
    simp only [Real.norm_eq_abs,
      abs_of_pos (by linarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 3 ↦ R + 1))] : 0 < R + 1)]
      at hge
    linarith
  have hcompl_ne : Ωᶜ.Nonempty := nonempty_compl.mpr hΩ_ne_univ
  let K : ℕ → Set Euclid3 := fun m ↦
    closure Ω ∩ {x : Euclid3 | ((m : ℝ) + 1)⁻¹ ≤ Metric.infDist x Ωᶜ}
  have hK_closed : ∀ m : ℕ, IsClosed (K m) := fun m ↦
    isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ))
  have hK_sub : ∀ m : ℕ, K m ⊆ Ω := fun m x hx ↦ by
    by_contra hxΩ
    have hle : ((m : ℝ) + 1)⁻¹ ≤ 0 :=
      Metric.infDist_zero_of_mem ((mem_compl_iff Ω x).mpr hxΩ) ▸ hx.2
    linarith [show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]
  have hK_tend : Tendsto (fun m : ℕ ↦ eLpNorm ((K m).indicator f₀ - f₀) p volume) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp_top
      (Eventually.of_forall fun m ↦
        (hf₀.indicator (hK_closed m).measurableSet.nullMeasurableSet).aestronglyMeasurable)
      hf₀ (C := 1) (Eventually.of_forall fun m ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ K m
        · rw [indicator_of_mem hx, sub_self, eNorm_zero]; simp
        · rw [indicator_of_notMem hx, zero_sub, eNorm_neg, ENNReal.coe_one, one_mul])
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hxΩ : x ∈ Ω
    · have hd_pos : 0 < Metric.infDist x Ωᶜ :=
        ((isClosed_compl_iff.mpr hΩ).notMem_iff_infDist_pos hcompl_ne).mp (not_not.mpr hxΩ)
      have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      refine tendsto_const_nhds.congr'
        ((hinv.eventually (Iio_mem_nhds hd_pos)).mono fun (m : ℕ) hm ↦ ?_)
      dsimp only
      rw [indicator_of_mem (s := K m) (a := x) ⟨subset_closure hxΩ, hm.le⟩]
    · exact tendsto_const_nhds.congr fun m ↦ by
        simp [indicator_of_notMem (fun hm ↦ hxΩ (hK_sub m hm)), f₀, indicator_of_notMem hxΩ]
  have hg_ex : ∀ n : ℕ, ∃ g : Euclid3 → ℝ,
      HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ω ∧
      eLpNorm (f₀ - g) p volume ≤ ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1))) := fun n ↦ by
    have hε : 0 < 1 / (4 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.mp hK_tend
      (ENNReal.ofReal (1 / (4 * ((n : ℝ) + 1)))) (ENNReal.ofReal_pos.mpr hε)).exists
    have hm1 : eLpNorm (f₀ - (K m).indicator f₀) p volume ≤
        ENNReal.ofReal (1 / (4 * ((n : ℝ) + 1))) := by rwa [eLpNorm_sub_comm]
    have hKm := hf₀.indicator (hK_closed m).measurableSet.nullMeasurableSet
    obtain ⟨g, hg_cs, hg_cd, hg_ts, hg_sub⟩ :=
      hKm.exist_contDiff_tsupport_subset_eLpNorm_sub_le hp_top hp1 (hK_closed m)
        (hΩ.mem_nhdsSet.mpr (hK_sub m)) (ae_of_all _ fun y hy ↦ indicator_of_notMem hy f₀) hε
    refine ⟨g, hg_cs, hg_cd, hg_ts, ?_⟩
    have htri : eLpNorm (f₀ - g) p volume ≤
        eLpNorm (f₀ - (K m).indicator f₀) p volume +
          eLpNorm ((K m).indicator f₀ - g) p volume := by
      have heq : f₀ - g = (f₀ - (K m).indicator f₀) + ((K m).indicator f₀ - g) := by ext y; simp
      rw [heq]; exact eLpNorm_add_le hp1
    refine htri.trans ((add_le_add hm1 hg_sub).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; field_simp; ring
  choose g hg_cs hg_cd hg_ts hg_bd using hg_ex
  obtain ⟨φ₀, hφ₀_supp, hφ₀_int⟩ := exists_smooth_unit_bump hΩ hne
  let φ : ℕ → 𝓓(op Ω hΩ, ℝ) := fun n ↦
    ⟨g n - (fun _ : Euclid3 ↦ ∫ y : Euclid3, g n y) • φ₀,
      (hg_cd n).sub (contDiff_const.mul hφ₀_supp.2.1),
      (hg_cs n).sub (hφ₀_supp.1.smul_left),
      (tsupport_sub (g n) ((fun _ : Euclid3 ↦ ∫ y : Euclid3, g n y) • φ₀)).trans
        (union_subset (hg_ts n)
          ((tsupport_smul_subset_right (fun _ : Euclid3 ↦ ∫ y : Euclid3, g n y) φ₀).trans
            hφ₀_supp.2.2))⟩
  have hφ_int : ∀ n : ℕ, ∫ x : Euclid3, φ n x = 0 := fun n ↦ by
    change ∫ x : Euclid3, (g n x - (∫ y : Euclid3, g n y) * φ₀ x) = 0
    rw [integral_sub ((hg_cd n).continuous.integrable_of_hasCompactSupport (hg_cs n))
      ((integrable_of_smoothCompact hφ₀_supp).const_mul _),
      integral_const_mul, hφ₀_int, mul_one, sub_self]
  let p' : ENNReal := ENNReal.ofReal (q / (q - 1))
  let Cvol : ℝ := (eLpNorm (fun _ : Euclid3 ↦ (1 : ℝ)) p' (volume.restrict Ω)).toReal
  have hCvol_ne : eLpNorm (fun _ : Euclid3 ↦ (1 : ℝ)) p' (volume.restrict Ω) ≠ ⊤ := by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using volume_lt_top_of_isBounded hbdd⟩
    exact (memLp_const (1 : ℝ)).eLpNorm_ne_top
  have hint_g_err : ∀ n : ℕ, |∫ y : Euclid3, g n y| ≤
      Cvol * (eLpNorm (f₀ - g n) p volume).toReal := fun n ↦ by
    have hint_gn : ∫ y : Euclid3, g n y = ∫ y in Ω, (g n y - f₀ y) := by
      have heq1 : ∫ y : Euclid3, g n y = ∫ y in Ω, g n y := by
        rw [← integral_indicator hΩ.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ Ω
        · rw [indicator_of_mem hy]
        · simp [indicator_of_notMem hy,
            image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hg_ts n hm)]
      have heq2 : ∫ y in Ω, f₀ y = 0 := by
        dsimp only [f₀]; rw [setIntegral_indicator hΩ.measurableSet, inter_self]
        exact ((mem_lqZeroMeanSubmodule_iff f).mp hf).2
      have hfi : IntegrableOn f₀ Ω volume := ((mem_lqZeroMeanSubmodule_iff f).mp hf).1.congr
        (ae_restrict_of_forall_mem hΩ.measurableSet fun y hy ↦ (indicator_of_mem hy _).symm)
      rw [heq1, integral_sub
        ((hg_cd n).continuous.integrable_of_hasCompactSupport (hg_cs n)).integrableOn hfi,
        heq2, sub_zero]
    rw [hint_gn]
    have hae_gf : AEStronglyMeasurable (fun y : Euclid3 ↦ g n y - f₀ y) (volume.restrict Ω) :=
      (((hg_cd n).continuous.memLp_of_hasCompactSupport (hg_cs n)).sub
        hf₀).aestronglyMeasurable.restrict
    have h_en : ENNReal.ofReal |∫ y in Ω, (g n y - f₀ y)| ≤
        eLpNorm (fun _ : Euclid3 ↦ (1 : ℝ)) p' (volume.restrict Ω) *
          eLpNorm (f₀ - g n) p volume :=
      (holder_ofReal_abs_integral_le hq hae_gf).trans
        (mul_le_mul' le_rfl
          ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
            (eLpNorm_sub_comm (g n) f₀ p volume)))
    have hfin_fg : eLpNorm (f₀ - g n) p volume ≠ ⊤ :=
      (hf₀.sub ((hg_cd n).continuous.memLp_of_hasCompactSupport (hg_cs n))).eLpNorm_ne_top
    rw [← ENNReal.toReal_ofReal (abs_nonneg _), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hCvol_ne hfin_fg) h_en
  refine ⟨φ, hφ_int, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let M₀ : ℝ := (eLpNorm φ₀ p volume).toReal + 1
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  let Ktot : ℝ := 1 + Cvol * M₀
  have hKtot_pos : 0 < Ktot := by dsimp only [Ktot]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Ktot / ε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdist_eq : dist (tfLp Ω hΩ p (φ n)) f =
      (eLpNorm (f₀ - (φ n : Euclid3 → ℝ)) p volume).toReal := by
    rw [dist_eq_norm, Lp.norm_def]
    have hae : ((tfLp Ω hΩ p (φ n) - f : Lp ℝ p (volume.restrict Ω)) : Euclid3 → ℝ)
        =ᵐ[volume.restrict Ω] fun x ↦ (φ n : Euclid3 → ℝ) x - f x := by
      filter_upwards [Lp.coeFn_sub (tfLp Ω hΩ p (φ n)) f,
        TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := op Ω hΩ) p (φ n)] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [eLpNorm_congr_ae hae, eLpNorm_sub_comm]; congr 1
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet]
    refine eLpNorm_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simp [f₀, indicator_of_mem hx]
    · simp [f₀, indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((φ n).tsupport_subset hm)]
  have hfg_real : (eLpNorm (f₀ - g n) p volume).toReal ≤ 1 / (2 * ((n : ℝ) + 1)) := by
    rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg_bd n)
  have hφ₀_fin : eLpNorm φ₀ p volume ≠ ⊤ := eLpNorm_of_smoothCompact_ne_top hφ₀_supp p
  have hfg_fin : eLpNorm (f₀ - g n) p volume ≠ ⊤ :=
    (hf₀.sub ((hg_cd n).continuous.memLp_of_hasCompactSupport (hg_cs n))).eLpNorm_ne_top
  have hφn_bound : (eLpNorm (f₀ - (φ n : Euclid3 → ℝ)) p volume).toReal ≤
      Ktot * (1 / (2 * ((n : ℝ) + 1))) := by
    have heq : f₀ - (φ n : Euclid3 → ℝ) = (f₀ - g n) + ((∫ y : Euclid3, g n y) • φ₀) := by
      ext x
      change f₀ x - (g n x - (∫ y : Euclid3, g n y) * φ₀ x) =
        (f₀ x - g n x) + (∫ y : Euclid3, g n y) * φ₀ x
      ring
    have htri : eLpNorm (f₀ - (φ n : Euclid3 → ℝ)) p volume ≤
        eLpNorm (f₀ - g n) p volume +
          ENNReal.ofReal |∫ y : Euclid3, g n y| * eLpNorm φ₀ p volume := by
      rw [heq]; refine (eLpNorm_add_le hp1).trans (add_le_add le_rfl ?_)
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    have hfin_rhs : eLpNorm (f₀ - g n) p volume +
        ENNReal.ofReal |∫ y : Euclid3, g n y| * eLpNorm φ₀ p volume ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hfg_fin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ₀_fin⟩
    calc (eLpNorm (f₀ - (φ n : Euclid3 → ℝ)) p volume).toReal
        ≤ (eLpNorm (f₀ - g n) p volume +
            ENNReal.ofReal |∫ y : Euclid3, g n y| * eLpNorm φ₀ p volume).toReal :=
          ENNReal.toReal_mono hfin_rhs htri
      _ = (eLpNorm (f₀ - g n) p volume).toReal +
            |∫ y : Euclid3, g n y| * (eLpNorm φ₀ p volume).toReal := by
          rw [ENNReal.toReal_add hfg_fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ₀_fin),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
      _ ≤ (eLpNorm (f₀ - g n) p volume).toReal +
            (Cvol * (eLpNorm (f₀ - g n) p volume).toReal) * M₀ := by
          refine add_le_add le_rfl (mul_le_mul (hint_g_err n) (by dsimp only [M₀]; linarith)
            ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      _ = Ktot * (eLpNorm (f₀ - g n) p volume).toReal := by dsimp only [Ktot]; ring
      _ ≤ Ktot * (1 / (2 * ((n : ℝ) + 1))) := mul_le_mul_of_nonneg_left hfg_real hKtot_pos.le
  dsimp only [p] at hdist_eq; rw [hdist_eq]
  have hn_ge : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hdiv_lt : Ktot / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : Ktot < ε * (N₀ : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN₀]
    nlinarith
  calc (eLpNorm (f₀ - (φ n : Euclid3 → ℝ)) p volume).toReal
      ≤ Ktot * (1 / (2 * ((n : ℝ) + 1))) := hφn_bound
    _ ≤ Ktot / ((n : ℝ) + 1) := by
        rw [div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left ?_ hKtot_pos.le
        rw [one_mul, inv_le_inv₀ (by positivity) hn_pos]; linarith
    _ < ε := hdiv_lt

private def testVecToW1q0 (Ω : Set Euclid3) (hΩ : IsOpen Ω) (q : ℝ)
    (ψ : Fin 3 → 𝓓(op Ω hΩ, ℝ)) : SobolevW1q0Vec Ω hΩ q := fun j ↦
  ⟨TauCeti.W1p.ofTestFunctionₗ volume (op Ω hΩ) (pMax q) (ψ j),
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψ j)⟩

private lemma testVecToW1q0_coord_coe {Ω : Set Euclid3} (hΩ : IsOpen Ω) (q : ℝ)
    (ψ : Fin 3 → 𝓓(op Ω hΩ, ℝ)) (j : Fin 3) :
    ((testVecToW1q0 Ω hΩ q ψ j : W1qVec Ω hΩ q)) =
      TauCeti.W1p.ofTestFunctionₗ volume (op Ω hΩ) (pMax q) (ψ j) := rfl

private lemma testVecToW1q0_add {Ω : Set Euclid3} (hΩ : IsOpen Ω) (q : ℝ)
    (ψ₁ ψ₂ : Fin 3 → 𝓓(op Ω hΩ, ℝ)) :
    testVecToW1q0 Ω hΩ q (ψ₁ + ψ₂) =
      testVecToW1q0 Ω hΩ q ψ₁ + testVecToW1q0 Ω hΩ q ψ₂ := by
  funext j; apply Subtype.ext
  exact (TauCeti.W1p.ofTestFunctionₗ volume (op Ω hΩ) (pMax q)).map_add (ψ₁ j) (ψ₂ j)

private lemma testVecToW1q0_smul {Ω : Set Euclid3} (hΩ : IsOpen Ω) (q : ℝ)
    (c : ℝ) (ψ : Fin 3 → 𝓓(op Ω hΩ, ℝ)) :
    testVecToW1q0 Ω hΩ q (c • ψ) = c • testVecToW1q0 Ω hΩ q ψ := by
  funext j; apply Subtype.ext
  exact (TauCeti.W1p.ofTestFunctionₗ volume (op Ω hΩ) (pMax q)).map_smul c (ψ j)

private lemma testVecToW1q0_sub {Ω : Set Euclid3} (hΩ : IsOpen Ω) (q : ℝ)
    (ψ₁ ψ₂ : Fin 3 → 𝓓(op Ω hΩ, ℝ)) :
    testVecToW1q0 Ω hΩ q (ψ₁ - ψ₂) =
      testVecToW1q0 Ω hΩ q ψ₁ - testVecToW1q0 Ω hΩ q ψ₂ := by
  funext j; apply Subtype.ext
  exact (TauCeti.W1p.ofTestFunctionₗ volume (op Ω hΩ) (pMax q)).map_sub (ψ₁ j) (ψ₂ j)

private lemma sobolevW1qDiv0L_testVecToW1q0_ae {Ω : Set Euclid3} (hΩ : IsOpen Ω) {q : ℝ}
    (hq : 1 ≤ q) (ψ : Fin 3 → 𝓓(op Ω hΩ, ℝ)) :
    ∀ᵐ x ∂volume.restrict Ω,
      (sobolevW1qDiv0L Ω hΩ q (testVecToW1q0 Ω hΩ q ψ) : Euclid3 → ℝ) x =
        ∑ j : Fin 3, partialDerivReal j (ψ j) x :=
  sobolevW1qDiv0L_ofTestFunction_ae hΩ hq ψ

private lemma norm_sobolevW1qDiv0L_le {Ω : Set Euclid3} (hΩ : IsOpen Ω) {q : ℝ} (hq : 1 ≤ q)
    (v : SobolevW1q0Vec Ω hΩ q) :
    ‖sobolevW1qDiv0L Ω hΩ q v‖ ≤ 3 * ‖v‖ := by
  have hp_eq : pMax q = ENNReal.ofReal q := by dsimp only [pMax]; rw [max_eq_right hq]
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  rw [Lp.norm_def]
  have hae_le : ∀ᵐ x ∂volume.restrict Ω,
      ‖(sobolevW1qDiv0L Ω hΩ q v : Euclid3 → ℝ) x‖ ≤
        ∑ j : Fin 3, ‖TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q) x‖ := by
    filter_upwards [sobolevW1qDiv0L_apply_ae hΩ hq v] with x hx
    rw [hx, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q) x) j
  have heLp : eLpNorm (sobolevW1qDiv0L Ω hΩ q v : Euclid3 → ℝ) (ENNReal.ofReal q)
      (volume.restrict Ω) ≤ ∑ j : Fin 3, eLpNorm
        (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q)) (pMax q) (volume.restrict Ω) := by
    calc eLpNorm (sobolevW1qDiv0L Ω hΩ q v : Euclid3 → ℝ) (ENNReal.ofReal q) (volume.restrict Ω)
        ≤ eLpNorm (fun x ↦ ∑ j : Fin 3, ‖TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q) x‖)
            (ENNReal.ofReal q) (volume.restrict Ω) :=
          eLpNorm_le_of_norm_le (Lp.memLp _).aestronglyMeasurable (hae_le.mono fun x hx ↦
            hx.trans_eq (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm)
      _ ≤ ∑ j : Fin 3, eLpNorm (fun x ↦ ‖TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q) x‖)
            (ENNReal.ofReal q) (volume.restrict Ω) := by
          rw [← Finset.sum_fn]; exact eLpNorm_sum_le hp1
      _ = ∑ j : Fin 3, eLpNorm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
            (pMax q) (volume.restrict Ω) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hp_eq]
            exact eLpNorm_norm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
              (Lp.memLp _).aestronglyMeasurable
  have hfin : (∑ j : Fin 3, eLpNorm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
      (pMax q) (volume.restrict Ω)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ (Lp.memLp _).eLpNorm_lt_top).ne
  have hreal := ENNReal.toReal_mono hfin heLp
  have hsum_eq : (∑ j : Fin 3, eLpNorm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
      (pMax q) (volume.restrict Ω)).toReal =
      ∑ j : Fin 3, (eLpNorm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
        (pMax q) (volume.restrict Ω)).toReal :=
    ENNReal.toReal_sum fun _ _ ↦ (Lp.memLp _).eLpNorm_ne_top
  calc (eLpNorm (sobolevW1qDiv0L Ω hΩ q v : Euclid3 → ℝ) (ENNReal.ofReal q)
        (volume.restrict Ω)).toReal
      ≤ (∑ j : Fin 3, eLpNorm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
          (pMax q) (volume.restrict Ω)).toReal := hreal
    _ = ∑ j : Fin 3, (eLpNorm (TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q))
          (pMax q) (volume.restrict Ω)).toReal := hsum_eq
    _ = ∑ j : Fin 3, ‖TauCeti.W1p.gradient (v j : W1qVec Ω hΩ q)‖ :=
        Finset.sum_congr rfl fun j _ ↦ (Lp.norm_def _).symm
    _ ≤ ∑ _j : Fin 3, ‖v‖ := Finset.sum_le_sum fun j _ ↦
        (TauCeti.W1p.norm_gradient_le _).trans (norm_le_pi_norm v j)
    _ = 3 * ‖v‖ := by simp [Nat.cast_ofNat]

private lemma eq_of_tendsto_zero_w1q0 {Ω : Set Euclid3} (hΩ : IsOpen Ω) {q : ℝ}
    {d : ℕ → SobolevW1q0Vec Ω hΩ q} {a b : SobolevW1q0Vec Ω hΩ q}
    (hd_lim : Tendsto d atTop (𝓝 (a - b))) (hd_zero : Tendsto d atTop (𝓝 0)) :
    a = b := by
  have hnorm_zero : ‖a - b‖ = 0 := by
    have hnorm1 : Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 ‖a - b‖) := hd_lim.norm
    have hnorm2 : Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 ‖(0 : SobolevW1q0Vec Ω hΩ q)‖) := hd_zero.norm
    rw [norm_zero] at hnorm2
    exact tendsto_nhds_unique hnorm1 hnorm2
  rw [← sub_eq_zero]
  funext j
  apply Subtype.ext
  have hj : ‖((a - b) j : W1qVec Ω hΩ q)‖ = 0 :=
    le_antisymm ((norm_le_pi_norm (a - b) j).trans_eq hnorm_zero) (norm_nonneg _)
  exact norm_eq_zero.mp hj

private lemma tfLp_add (Ω : Set Euclid3) (hΩ : IsOpen Ω) (p : ENNReal)
    (ψ₁ ψ₂ : 𝓓(op Ω hΩ, ℝ)) :
    tfLp Ω hΩ p (ψ₁ + ψ₂) = tfLp Ω hΩ p ψ₁ + tfLp Ω hΩ p ψ₂ := by
  dsimp only [tfLp]; rw [TauCeti.testFunctionLp_add]

private lemma tfLp_smul (Ω : Set Euclid3) (hΩ : IsOpen Ω) (p : ENNReal) (c : ℝ)
    (ψ : 𝓓(op Ω hΩ, ℝ)) :
    tfLp Ω hΩ p (c • ψ) = c • tfLp Ω hΩ p ψ := by
  dsimp only [tfLp]; rw [TauCeti.testFunctionLp_smul]

private lemma tfLp_sub (Ω : Set Euclid3) (hΩ : IsOpen Ω) (p : ENNReal)
    (ψ₁ ψ₂ : 𝓓(op Ω hΩ, ℝ)) :
    tfLp Ω hΩ p (ψ₁ - ψ₂) = tfLp Ω hΩ p ψ₁ - tfLp Ω hΩ p ψ₂ := by
  rw [sub_eq_add_neg, tfLp_add, ← neg_one_smul ℝ ψ₂, tfLp_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma exists_bogovskii_limit_of_smooth {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hbdd : IsBounded Ω) (hne : Ω.Nonempty) {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (B : 𝓓(op Ω hΩ, ℝ) →ₗ[ℝ] Fin 3 → 𝓓(op Ω hΩ, ℝ))
    {C₀ K_p : ℝ} (hKp_pos : 0 < K_p)
    (hB_div : ∀ φ : 𝓓(op Ω hΩ, ℝ), ∫ x : Euclid3, φ x = 0 →
      ∀ x : Euclid3, ∑ j : Fin 3, partialDerivReal j (B φ j) x = φ x)
    (h_grad_lift : ∀ ψ : 𝓓(op Ω hΩ, ℝ),
      gradLpNorm Ω hΩ q (testVecToW1q0 Ω hΩ q (B ψ)) ≤
        C₀ * ‖tfLp Ω hΩ (ENNReal.ofReal q) ψ‖)
    (h_norm_lift : ∀ ψ : 𝓓(op Ω hΩ, ℝ),
      ‖testVecToW1q0 Ω hΩ q (B ψ)‖ ≤ K_p * ‖tfLp Ω hΩ (ENNReal.ofReal q) ψ‖)
    (f : lqZeroMeanSubmodule Ω q) :
    ∃ (u_lim : SobolevW1q0Vec Ω hΩ q) (φ : ℕ → 𝓓(op Ω hΩ, ℝ)),
      Tendsto (fun n ↦ tfLp Ω hΩ (ENNReal.ofReal q) (φ n))
        atTop (𝓝 (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω))) ∧
      Tendsto (fun n ↦ testVecToW1q0 Ω hΩ q (B (φ n))) atTop (𝓝 u_lim) ∧
      sobolevW1qDiv0L Ω hΩ q u_lim =
        (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) ∧
      gradLpNorm Ω hΩ q u_lim ≤
        C₀ * ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω))‖ := by
  obtain ⟨φ, hφ_int, hφ_tend⟩ :=
    exists_seq_testFunction_zeroMean_tendsto hΩ hbdd hne hq f.2
  let lift := testVecToW1q0 Ω hΩ q
  let u : ℕ → SobolevW1q0Vec Ω hΩ q := fun n ↦ lift (B (φ n))
  have h_div_u : ∀ n : ℕ,
      sobolevW1qDiv0L Ω hΩ q (u n) = tfLp Ω hΩ (ENNReal.ofReal q) (φ n) := fun n ↦ by
    apply Lp.ext
    filter_upwards [sobolevW1qDiv0L_testVecToW1q0_ae hΩ hq.le (B (φ n)),
      TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := op Ω hΩ)
        (ENNReal.ofReal q) (φ n)] with x h1 h2
    change ((sobolevW1qDiv0L Ω hΩ q (testVecToW1q0 Ω hΩ q (B (φ n))) :
      Euclid3 → ℝ) x) = (TauCeti.testFunctionLp (ENNReal.ofReal q) (φ n) : Euclid3 → ℝ) x
    rw [h1, h2, hB_div (φ n) (hφ_int n) x]
  have h_cauchy : CauchySeq u := by
    have hφ_cauchy := hφ_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hφ_cauchy ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hφ_cauchy (ε / K_p) (div_pos hε hKp_pos)
    refine ⟨N₀, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub_eq : u n - u m = lift (B (φ n - φ m)) := by
      dsimp only [u, lift]
      rw [map_sub, testVecToW1q0_sub]
    have hdist_φ : ‖tfLp Ω hΩ (ENNReal.ofReal q) (φ n) -
        tfLp Ω hΩ (ENNReal.ofReal q) (φ m)‖ < ε / K_p := by
      simpa [dist_eq_norm] using hN₀ n hn m hm
    calc ‖u n - u m‖
        = ‖lift (B (φ n - φ m))‖ := by rw [hsub_eq]
      _ ≤ K_p * ‖tfLp Ω hΩ (ENNReal.ofReal q) (φ n - φ m)‖ :=
          h_norm_lift (φ n - φ m)
      _ = K_p * ‖tfLp Ω hΩ (ENNReal.ofReal q) (φ n) -
            tfLp Ω hΩ (ENNReal.ofReal q) (φ m)‖ := by rw [tfLp_sub]
      _ < K_p * (ε / K_p) := mul_lt_mul_of_pos_left hdist_φ hKp_pos
      _ = ε := mul_div_cancel₀ ε hKp_pos.ne'
  obtain ⟨u_lim, hu_tend⟩ := cauchySeq_tendsto_of_complete h_cauchy
  refine ⟨u_lim, φ, hφ_tend, hu_tend, ?_, ?_⟩
  · rw [← sub_eq_zero, ← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu_tend (ε / 6) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hφ_tend (ε / 2) (by positivity)
    let n : ℕ := max N₁ N₂
    have h1 : ‖sobolevW1qDiv0L Ω hΩ q u_lim -
        tfLp Ω hΩ (ENNReal.ofReal q) (φ n)‖ ≤ 3 * ‖u_lim - u n‖ := by
      rw [← h_div_u n, ← map_sub]
      exact norm_sobolevW1qDiv0L_le hΩ hq.le (u_lim - u n)
    have h1' : 3 * ‖u_lim - u n‖ < ε / 2 := by
      have hd : dist (u n) u_lim < ε / 6 := hN₁ n (le_max_left _ _)
      rw [dist_eq_norm, norm_sub_rev] at hd
      linarith
    have h2' : ‖tfLp Ω hΩ (ENNReal.ofReal q) (φ n) -
        (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω))‖ < ε / 2 := by
      have hd : dist (tfLp Ω hΩ (ENNReal.ofReal q) (φ n))
          (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) < ε / 2 :=
        hN₂ n (le_max_right _ _)
      rwa [dist_eq_norm] at hd
    have htri : ‖sobolevW1qDiv0L Ω hΩ q u_lim -
        (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω))‖ ≤
        ‖sobolevW1qDiv0L Ω hΩ q u_lim - tfLp Ω hΩ (ENNReal.ofReal q) (φ n)‖ +
        ‖tfLp Ω hΩ (ENNReal.ofReal q) (φ n) -
          (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  · exact le_of_tendsto_of_tendsto'
      (((continuous_gradLpNorm Ω hΩ q).tendsto u_lim).comp hu_tend)
      (tendsto_const_nhds.mul ((continuous_norm.tendsto f.1).comp hφ_tend))
      fun n ↦ h_grad_lift (φ n)

private lemma bog_map_add_of_limits {Ω : Set Euclid3} (hΩ : IsOpen Ω) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)]
    (B : 𝓓(op Ω hΩ, ℝ) →ₗ[ℝ] Fin 3 → 𝓓(op Ω hΩ, ℝ))
    {K_p : ℝ}
    (h_norm_lift : ∀ ψ : 𝓓(op Ω hΩ, ℝ),
      ‖testVecToW1q0 Ω hΩ q (B ψ)‖ ≤ K_p * ‖tfLp Ω hΩ (ENNReal.ofReal q) ψ‖)
    (BogFun : lqZeroMeanSubmodule Ω q → SobolevW1q0Vec Ω hΩ q)
    (φ_of : lqZeroMeanSubmodule Ω q → ℕ → 𝓓(op Ω hΩ, ℝ))
    (hφ_tend : ∀ f : lqZeroMeanSubmodule Ω q,
      Tendsto (fun n ↦ tfLp Ω hΩ (ENNReal.ofReal q) (φ_of f n))
        atTop (𝓝 (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω))))
    (hBog_tend : ∀ f : lqZeroMeanSubmodule Ω q,
      Tendsto (fun n ↦ testVecToW1q0 Ω hΩ q (B (φ_of f n))) atTop (𝓝 (BogFun f)))
    (f₁ f₂ : lqZeroMeanSubmodule Ω q) :
    BogFun (f₁ + f₂) = BogFun f₁ + BogFun f₂ := by
  let lift := testVecToW1q0 Ω hΩ q
  let d : ℕ → SobolevW1q0Vec Ω hΩ q :=
    fun n ↦ lift (B (φ_of (f₁ + f₂) n)) - (lift (B (φ_of f₁ n)) + lift (B (φ_of f₂ n)))
  have hd_lim : Tendsto d atTop (𝓝 (BogFun (f₁ + f₂) - (BogFun f₁ + BogFun f₂))) :=
    (hBog_tend (f₁ + f₂)).sub ((hBog_tend f₁).add (hBog_tend f₂))
  have hd_eq : ∀ n : ℕ, d n = lift (B (φ_of (f₁ + f₂) n - (φ_of f₁ n + φ_of f₂ n))) :=
    fun n ↦ by
      dsimp only [d, lift]
      rw [map_sub, map_add, testVecToW1q0_sub, testVecToW1q0_add]
  have hlp_diff : Tendsto (fun n ↦
      tfLp Ω hΩ (ENNReal.ofReal q) (φ_of (f₁ + f₂) n) -
        (tfLp Ω hΩ (ENNReal.ofReal q) (φ_of f₁ n) +
          tfLp Ω hΩ (ENNReal.ofReal q) (φ_of f₂ n))) atTop (𝓝 0) := by
    have hsub := (hφ_tend (f₁ + f₂)).sub ((hφ_tend f₁).add (hφ_tend f₂))
    rw [Submodule.coe_add, sub_self] at hsub
    exact hsub
  have hnorm_rhs : Tendsto (fun n ↦ K_p * ‖
      tfLp Ω hΩ (ENNReal.ofReal q) (φ_of (f₁ + f₂) n) -
        (tfLp Ω hΩ (ENNReal.ofReal q) (φ_of f₁ n) +
          tfLp Ω hΩ (ENNReal.ofReal q) (φ_of f₂ n))‖) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := K_p)).mul hlp_diff.norm
    rwa [norm_zero, mul_zero] at h
  have hnorm_zero : Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ by
        rw [hd_eq n]
        exact (h_norm_lift _).trans_eq (by rw [tfLp_sub, tfLp_add]))
  have hd_zero : Tendsto d atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  exact eq_of_tendsto_zero_w1q0 hΩ hd_lim hd_zero

private lemma bog_map_smul_of_limits {Ω : Set Euclid3} (hΩ : IsOpen Ω) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)]
    (B : 𝓓(op Ω hΩ, ℝ) →ₗ[ℝ] Fin 3 → 𝓓(op Ω hΩ, ℝ))
    {K_p : ℝ}
    (h_norm_lift : ∀ ψ : 𝓓(op Ω hΩ, ℝ),
      ‖testVecToW1q0 Ω hΩ q (B ψ)‖ ≤ K_p * ‖tfLp Ω hΩ (ENNReal.ofReal q) ψ‖)
    (BogFun : lqZeroMeanSubmodule Ω q → SobolevW1q0Vec Ω hΩ q)
    (φ_of : lqZeroMeanSubmodule Ω q → ℕ → 𝓓(op Ω hΩ, ℝ))
    (hφ_tend : ∀ f : lqZeroMeanSubmodule Ω q,
      Tendsto (fun n ↦ tfLp Ω hΩ (ENNReal.ofReal q) (φ_of f n))
        atTop (𝓝 (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω))))
    (hBog_tend : ∀ f : lqZeroMeanSubmodule Ω q,
      Tendsto (fun n ↦ testVecToW1q0 Ω hΩ q (B (φ_of f n))) atTop (𝓝 (BogFun f)))
    (c : ℝ) (f : lqZeroMeanSubmodule Ω q) :
    BogFun (c • f) = c • BogFun f := by
  let lift := testVecToW1q0 Ω hΩ q
  let d : ℕ → SobolevW1q0Vec Ω hΩ q :=
    fun n ↦ lift (B (φ_of (c • f) n)) - c • lift (B (φ_of f n))
  have hd_lim : Tendsto d atTop (𝓝 (BogFun (c • f) - c • BogFun f)) :=
    (hBog_tend (c • f)).sub ((hBog_tend f).const_smul c)
  have hd_eq : ∀ n : ℕ, d n = lift (B (φ_of (c • f) n - c • φ_of f n)) :=
    fun n ↦ by
      dsimp only [d, lift]
      rw [map_sub, map_smul, testVecToW1q0_sub, testVecToW1q0_smul]
  have hlp_diff : Tendsto (fun n ↦
      tfLp Ω hΩ (ENNReal.ofReal q) (φ_of (c • f) n) -
        c • tfLp Ω hΩ (ENNReal.ofReal q) (φ_of f n)) atTop (𝓝 0) := by
    have hsub := (hφ_tend (c • f)).sub ((hφ_tend f).const_smul c)
    rw [SetLike.val_smul, sub_self] at hsub
    exact hsub
  have hnorm_rhs : Tendsto (fun n ↦ K_p * ‖
      tfLp Ω hΩ (ENNReal.ofReal q) (φ_of (c • f) n) -
        c • tfLp Ω hΩ (ENNReal.ofReal q) (φ_of f n)‖) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := K_p)).mul hlp_diff.norm
    rwa [norm_zero, mul_zero] at h
  have hnorm_zero : Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ by
        rw [hd_eq n]
        exact (h_norm_lift _).trans_eq (by rw [tfLp_sub, tfLp_smul]))
  have hd_zero : Tendsto d atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  exact eq_of_tendsto_zero_w1q0 hΩ hd_lim hd_zero

private lemma exists_bogovskii_admissible_boundedLipschitz_lp {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) (hconn : IsConnected Ω) {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ C₀ : ℝ, C₀ ∈ bogovskiiAdmissibleSet Ω hΩ.isOpen q := by
  obtain ⟨B, C₀, hC₀_pos, hB_div, hB_grad⟩ :=
    exists_smooth_bogovskii_boundedLipschitz_lp hΩ hconn hq
  have hbdd : IsBounded Ω := isBounded_of_isBoundedLipschitzDomain hΩ
  obtain ⟨R_ball, hΩ_ball⟩ := hbdd.subset_ball (0 : Euclid3)
  have hR_pos : 0 < R_ball := by
    obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    exact lt_of_le_of_lt (norm_nonneg x₀) (mem_ball_zero_iff.mp (hΩ_ball hx₀))
  let lift := testVecToW1q0 Ω hΩ.isOpen q
  have h_grad_lift : ∀ ψ : 𝓓(op Ω hΩ.isOpen, ℝ),
      gradLpNorm Ω hΩ.isOpen q (lift (B ψ)) ≤
        C₀ * ‖tfLp Ω hΩ.isOpen (ENNReal.ofReal q) ψ‖ := fun ψ ↦ by
    have hgrad_ae : ∀ j : Fin 3,
        (TauCeti.W1p.gradient (lift (B ψ) j : W1qVec Ω hΩ.isOpen q) : Euclid3 → Euclid3)
          =ᵐ[volume.restrict Ω] fun x ↦ gradient (B ψ j : Euclid3 → ℝ) x := fun j ↦ by
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := op Ω hΩ.isOpen) (pMax q) (B ψ j)] with x hx
      dsimp only [lift]
      rw [testVecToW1q0_coord_coe, TauCeti.W1p.gradient_ofTestFunctionₗ, hx]
    have hG_ae : (fun x : Euclid3 ↦ WithLp.toLp 2 (fun j : Fin 3 ↦
        TauCeti.W1p.gradient (lift (B ψ) j : W1qVec Ω hΩ.isOpen q) x)) =ᵐ[volume.restrict Ω]
        fun x ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ gradient (B ψ j : Euclid3 → ℝ) x) := by
      filter_upwards [ae_all_iff.mpr hgrad_ae] with x hx
      apply PiLp.ext; intro j; exact hx j
    have hp_eq : ENNReal.ofReal (max 1 q) = ENNReal.ofReal q := by rw [max_eq_right hq.le]
    rw [gradLpNorm_def, eLpNorm_congr_ae hG_ae, hp_eq, TauCeti.norm_testFunctionLp]
    exact hB_grad ψ
  let K_p : ℝ := (2 * R_ball + 1) * C₀
  have hKp_pos : 0 < K_p := by dsimp only [K_p]; positivity
  have h_norm_lift : ∀ ψ : 𝓓(op Ω hΩ.isOpen, ℝ),
      ‖lift (B ψ)‖ ≤ K_p * ‖tfLp Ω hΩ.isOpen (ENNReal.ofReal q) ψ‖ := fun ψ ↦ by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hKp_pos.le (norm_nonneg _))]
    intro j
    have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (c := (0 : Euclid3)) (R := R_ball) hΩ_ball
      (u := (lift (B ψ) j : W1qVec Ω hΩ.isOpen q)) (lift (B ψ) j).2
    have hjet_le := TauCeti.W1p.norm_le_norm_value_add_norm_gradient
      (lift (B ψ) j : W1qVec Ω hΩ.isOpen q)
    have hgrad_le := norm_gradient_coord_le_gradLpNorm Ω hΩ.isOpen q (lift (B ψ)) j
    have hnorm_j : ‖lift (B ψ) j‖ = ‖(lift (B ψ) j : W1qVec Ω hΩ.isOpen q)‖ := rfl
    calc ‖lift (B ψ) j‖
        ≤ (2 * R_ball + 1) *
            ‖TauCeti.W1p.gradient (lift (B ψ) j : W1qVec Ω hΩ.isOpen q)‖ := by
          rw [hnorm_j]; linarith
      _ ≤ (2 * R_ball + 1) * gradLpNorm Ω hΩ.isOpen q (lift (B ψ)) :=
          mul_le_mul_of_nonneg_left hgrad_le (by positivity)
      _ ≤ K_p * ‖tfLp Ω hΩ.isOpen (ENNReal.ofReal q) ψ‖ := by
          have := mul_le_mul_of_nonneg_left (h_grad_lift ψ)
            (by positivity : 0 ≤ 2 * R_ball + 1)
          dsimp only [K_p]; linarith
  choose BogFun φ_of hφ_tend hBog_tend hBog_div hBog_grad using
    fun f : lqZeroMeanSubmodule Ω q ↦
      exists_bogovskii_limit_of_smooth hΩ.isOpen hbdd hconn.nonempty hq B
        hKp_pos hB_div h_grad_lift h_norm_lift f
  let Bog : lqZeroMeanSubmodule Ω q →ₗ[ℝ] SobolevW1q0Vec Ω hΩ.isOpen q :=
    { toFun := BogFun
      map_add' := fun f₁ f₂ ↦
        bog_map_add_of_limits hΩ.isOpen B h_norm_lift BogFun φ_of hφ_tend hBog_tend f₁ f₂
      map_smul' := fun c f ↦
        bog_map_smul_of_limits hΩ.isOpen B h_norm_lift BogFun φ_of hφ_tend hBog_tend c f }
  exact ⟨C₀, hC₀_pos, Bog, fun f ↦ ⟨hBog_div f, hBog_grad f⟩⟩

/-- **Bogovskii's $L^q$ Divergence Right-Inverse Theorem on Bounded Connected Lipschitz Domains**:
for every bounded connected Lipschitz domain $\Omega \subset \mathbb{R}^3$ and every exponent
$1 < q < \infty$, the admissible set $\mathrm{bogovskiiAdmissibleSet}(\Omega, q)$ is nonempty and
the canonical Bogovskii constant $C_{\mathrm{Bog}}(\Omega, q) > 0$ itself belongs to
$\mathrm{bogovskiiAdmissibleSet}(\Omega, q)$ (with a linear operator
$\mathrm{Bog} : L^q_0(\Omega) \to W^{1,q}_0(\Omega; \mathbb{R}^3)$). -/
theorem exists_bogovskii_boundedLipschitz_lp {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) (hconn : IsConnected Ω) {q : ℝ} (hq : 1 < q) :
    (bogovskiiAdmissibleSet Ω hΩ.isOpen q).Nonempty ∧
      0 < bogovskiiConstant Ω hΩ.isOpen q ∧
      bogovskiiConstant Ω hΩ.isOpen q ∈ bogovskiiAdmissibleSet Ω hΩ.isOpen q := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  obtain ⟨C₀, hC₀⟩ := exists_bogovskii_admissible_boundedLipschitz_lp hΩ hconn hq
  have hne : (bogovskiiAdmissibleSet Ω hΩ.isOpen q).Nonempty := ⟨C₀, hC₀⟩
  have hinf_ge : 1 / 3 ≤ sInf (bogovskiiAdmissibleSet Ω hΩ.isOpen q) :=
    le_csInf hne fun _ hC ↦
      one_third_le_of_mem_bogovskiiAdmissibleSet hΩ.isOpen
        (isBounded_of_isBoundedLipschitzDomain hΩ) hconn.nonempty hq hC
  have hconst_pos : 0 < bogovskiiConstant Ω hΩ.isOpen q := by
    rw [bogovskiiConstant_def]; linarith
  have hinf_lt : sInf (bogovskiiAdmissibleSet Ω hΩ.isOpen q) <
      bogovskiiConstant Ω hΩ.isOpen q := by
    rw [bogovskiiConstant_def]; linarith
  obtain ⟨C₁, hC₁, hC₁_lt⟩ := exists_lt_of_csInf_lt hne hinf_lt
  obtain ⟨Bog, hBog⟩ := hC₁.2
  refine ⟨hne, hconst_pos, hconst_pos, Bog, fun f ↦ ?_⟩
  exact ⟨(hBog f).1,
    (hBog f).2.trans (mul_le_mul_of_nonneg_right hC₁_lt.le (norm_nonneg _))⟩

end DensityExtension

end Bogovskii
