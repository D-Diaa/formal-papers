/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.TruncationConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import PaperLib.MeasureTheory.Function.VitaliConvergence

/-!
# Limit Renormalized Compact-Support Equation and Smooth Approximation

This module provides the limit compact-support renormalized equation and smooth approximation
tools for the Dal Maso–Murat–Orsina–Prignet renormalized stability proof: uniform bounds and
Stone–Weierstrass smooth approximation on compact sets, Scheffé $L^1$ norm-power convergence, and
passage to the limit in the compactly supported renormalized identity.

## Main declarations

* `TauCeti.PDE.exists_val_and_grad_bound_of_hasCompactSupport`,
  `TauCeti.PDE.exists_contDiff_compactSupport_approx_on_isCompact`: uniform $C^1$ bounds and
  Stone–Weierstrass smooth compactly supported approximation on compact subsets of $\mathbb{R}^N$.
* `TauCeti.PDE.symmTruncEReal_lt_iff`, `TauCeti.PDE.neg_lt_symmTruncEReal_iff`,
  `TauCeti.PDE.tendsto_integral_abs_rpow_sub_zero`: strict truncation threshold equivalences and
  Scheffé $L^1$ convergence of $\|g_n\|^p \to \|g\|^p$.
* `TauCeti.PDE.RenormLimit`, `TauCeti.PDE.RenormLimit.neg`,
  `TauCeti.PDE.tendsto_integral_deriv_comp_norm_rpow`,
  `TauCeti.PDE.tendsto_integral_comp_grad_inner_g`, `TauCeti.PDE.toRenormLimit_renorm_compact`,
  `TauCeti.PDE.toRenormLimit`: bundled limit renormalized data, sign-reversal symmetry, energy and
  divergence-pairing convergence, and construction from `StrongTruncLimit`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE PaperLib.MeasureTheory

section LimitDataSection

variable {N : ℕ}

private lemma integrable_norm_rpow_of_memLp {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hv : MemLp v (ENNReal.ofReal r) (volume.restrict Ω)) :
    Integrable (fun x ↦ ‖v x‖ ^ r) (volume.restrict Ω) := by
  simpa [ENNReal.toReal_ofReal hr.le] using
    hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

/-- Uniform value and gradient bounds for any compactly supported `C^1` function on `ℝ^N`. -/
public theorem exists_val_and_grad_bound_of_hasCompactSupport
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (hψ_cs : HasCompactSupport ψ) :
    ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧ (∀ x, |ψ x| ≤ B) ∧ (∀ x, ‖gradient ψ x‖ ≤ G) := by
  obtain ⟨B0, hB0⟩ := hψ_cs.exists_bound_of_continuous hψ_cd.continuous
  obtain ⟨G0, hG0⟩ := hψ_cs.exists_bound_of_continuousOn
    (hψ_cd.continuous_gradient one_ne_zero).continuousOn
  refine ⟨max B0 0, max G0 0, le_max_right _ _, le_max_right _ _,
    fun x ↦ (show |ψ x| ≤ B0 by simpa only [Real.norm_eq_abs] using hB0 x).trans
      (le_max_left _ _), fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · exact (hG0 x hx).trans (le_max_left _ _)
  · rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero, norm_zero]
    exact le_max_right _ _

/-- Uniform approximation of any continuous function on a compact set `K ⊆ ℝ^N` by a compactly
supported `C^1` function via Stone–Weierstrass. -/
public theorem exists_contDiff_compactSupport_approx_on_isCompact
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ ∀ x ∈ K, |g x - f x| < ε := by
  let A : Subalgebra ℝ C(EuclideanSpace ℝ (Fin N), ℝ) :=
    { carrier := {h | ContDiff ℝ 1 h}
      mul_mem' := fun {a b} ha hb ↦ show ContDiff ℝ 1 (fun x ↦ a x * b x) from ha.mul hb
      one_mem' := show ContDiff ℝ 1 (fun _ ↦ (1 : ℝ)) from contDiff_const
      add_mem' := fun {a b} ha hb ↦ show ContDiff ℝ 1 (fun x ↦ a x + b x) from ha.add hb
      zero_mem' := show ContDiff ℝ 1 (fun _ ↦ (0 : ℝ)) from contDiff_const
      algebraMap_mem' := fun r ↦ show ContDiff ℝ 1 (fun _ ↦ r) from contDiff_const }
  have hA_sep : A.SeparatesPoints := fun x y hxy ↦ by
    have hex : ∃ i : Fin N, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (PiLp.ext hall)
    obtain ⟨i, hi⟩ := hex
    refine ⟨_, ⟨⟨⇑(EuclideanSpace.proj (𝕜 := ℝ) i), (EuclideanSpace.proj (𝕜 := ℝ) i).continuous⟩,
      show ContDiff ℝ 1 ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) from
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff, rfl⟩, hi⟩
  obtain ⟨g0, hg0_mem, hg0_near⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hA_sep ⟨f, hf⟩ hK hε
  obtain ⟨χ, hχ_cd, hχ_cs, _, _, hχ_K⟩ :=
    exists_smoothUrysohn_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  refine ⟨fun x ↦ χ x * g0 x, (hχ_cd.of_le (by simp)).mul hg0_mem, hχ_cs.mul_right, fun x hxK ↦ ?_⟩
  dsimp only
  rw [hχ_K x hxK, one_mul]
  simpa only [Real.norm_eq_abs, ContinuousMap.coe_mk] using hg0_near x hxK

/-- Characterization of `symmTruncEReal k z < k` for `k > 0`. -/
public theorem symmTruncEReal_lt_iff {k : ℝ} (hk : 0 < k) (z : EReal) :
    symmTruncEReal k z < k ↔ z < (k : EReal) := by
  cases z using EReal.rec with
  | bot =>
    simp only [symmTruncEReal_bot, EReal.bot_lt_coe, iff_true]
    linarith
  | top =>
    simp [symmTruncEReal_top]
  | coe r =>
    simp only [symmTruncEReal_coe, symmTrunc_def, max_lt_iff, min_lt_iff, EReal.coe_lt_coe_iff]
    constructor
    · rintro ⟨_, h | h⟩
      · exact (lt_irrefl k h).elim
      · exact h
    · intro h
      exact ⟨by linarith, Or.inr h⟩

/-- Characterization of `-k < symmTruncEReal k z` for `k > 0`. -/
public theorem neg_lt_symmTruncEReal_iff {k : ℝ} (hk : 0 < k) (z : EReal) :
    -k < symmTruncEReal k z ↔ ((-k : ℝ) : EReal) < z := by
  have h := symmTruncEReal_lt_iff hk (-z)
  rw [symmTruncEReal_neg hk.le] at h
  constructor <;> intro h1
  · have h2 : -z < (k : EReal) := h.mp (by linarith)
    simpa [EReal.coe_neg] using EReal.neg_lt_neg_iff.mpr h2
  · have h2 : -z < (k : EReal) := by
      simpa [EReal.coe_neg] using EReal.neg_lt_neg_iff.mpr h1
    linarith [h.mpr h2]

/-- Scheffé `L^1` convergence of `‖g_n‖^p → ‖g‖^p` from a.e. convergence and strong `L^p`
convergence `g_n → g`. -/
public theorem tendsto_integral_abs_rpow_sub_zero {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hgSeq : ∀ n, MemLp (gSeq n) (ENNReal.ofReal p) (volume.restrict Ω))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict Ω))
    (hae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ gSeq n x) atTop (𝓝 (g x)))
    (hstrong : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in Ω, |‖gSeq n x‖ ^ p - ‖g x‖ ^ p| ∂volume) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpE_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  have hgn_int : ∀ n, Integrable (fun x ↦ ‖gSeq n x‖ ^ p) (volume.restrict Ω) :=
    fun n ↦ integrable_norm_rpow_of_memLp hp0 (hgSeq n)
  have hg_int : Integrable (fun x ↦ ‖g x‖ ^ p) (volume.restrict Ω) :=
    integrable_norm_rpow_of_memLp hp0 hg
  have hnorm_tend : Tendsto (fun n ↦ (eLpNorm (gSeq n) (ENNReal.ofReal p)
      (volume.restrict Ω)).toReal) atTop
      (𝓝 (eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω)).toReal) := by
    have hdiff_tr : Tendsto (fun n ↦ (eLpNorm (fun x ↦ gSeq n x - g x)
        (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hstrong
    rw [Metric.tendsto_atTop] at hdiff_tr ⊢
    intro ε hε
    obtain ⟨N0, hN0⟩ := hdiff_tr ε hε
    refine ⟨N0, fun n hn ↦ ?_⟩
    have hdn : (eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal < ε := by
      have := hN0 n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this
    have hle1 : eLpNorm (gSeq n) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal p) (volume.restrict Ω) +
        eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω) := by
      have hsum : gSeq n = (fun x ↦ gSeq n x - g x) + g := by ext x; simp
      calc eLpNorm (gSeq n) (ENNReal.ofReal p) (volume.restrict Ω)
          = eLpNorm ((fun x ↦ gSeq n x - g x) + g) (ENNReal.ofReal p) (volume.restrict Ω) :=
            by rw [← hsum]
        _ ≤ eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal p) (volume.restrict Ω) +
            eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω) := eLpNorm_add_le hpE_ge
    have hle2 : eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal p) (volume.restrict Ω) +
        eLpNorm (gSeq n) (ENNReal.ofReal p) (volume.restrict Ω) := by
      have hneg : eLpNorm (fun x ↦ g x - gSeq n x) (ENNReal.ofReal p) (volume.restrict Ω) =
          eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal p) (volume.restrict Ω) := by
        have : (fun x ↦ g x - gSeq n x) = -(fun x ↦ gSeq n x - g x) := by ext x; simp
        rw [this, eLpNorm_neg]
      rw [← hneg]
      have hsum : g = (fun x ↦ g x - gSeq n x) + gSeq n := by ext x; simp
      calc eLpNorm g (ENNReal.ofReal p) (volume.restrict Ω)
          = eLpNorm ((fun x ↦ g x - gSeq n x) + gSeq n) (ENNReal.ofReal p) (volume.restrict Ω) :=
            by rw [← hsum]
        _ ≤ eLpNorm (fun x ↦ g x - gSeq n x) (ENNReal.ofReal p) (volume.restrict Ω) +
            eLpNorm (gSeq n) (ENNReal.ofReal p) (volume.restrict Ω) := eLpNorm_add_le hpE_ge
    have hd_ne : eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal p)
        (volume.restrict Ω) ≠ ⊤ := ((hgSeq n).sub hg).eLpNorm_lt_top.ne
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd_ne, hg.eLpNorm_lt_top.ne⟩) hle1
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hd_ne, (hgSeq n).eLpNorm_lt_top.ne⟩) hle2
    rw [ENNReal.toReal_add hd_ne hg.eLpNorm_lt_top.ne] at h1
    rw [ENNReal.toReal_add hd_ne (hgSeq n).eLpNorm_lt_top.ne] at h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hint_tend : Tendsto (fun n ↦ ∫ x in Ω, ‖gSeq n x‖ ^ p ∂volume) atTop
      (𝓝 (∫ x in Ω, ‖g x‖ ^ p ∂volume)) := by
    have hrp := hnorm_tend.rpow_const (p := p) (Or.inr hp0.le)
    simp_rw [eLpNorm_toReal_rpow_eq_integral hp0 (hgSeq _),
      eLpNorm_toReal_rpow_eq_integral hp0 hg] at hrp
    exact hrp
  have hmin_int : ∀ n, Integrable (fun x ↦ min (‖gSeq n x‖ ^ p) (‖g x‖ ^ p))
      (volume.restrict Ω) := fun n ↦
    hg_int.mono' ((hgn_int n).aestronglyMeasurable.inf hg_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (by positivity))]
        exact min_le_right _ _)
  have hmin_tend : Tendsto (fun n ↦ ∫ x in Ω, min (‖gSeq n x‖ ^ p) (‖g x‖ ^ p) ∂volume) atTop
      (𝓝 (∫ x in Ω, ‖g x‖ ^ p ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖ ^ p)
      (fun n ↦ (hmin_int n).aestronglyMeasurable) hg_int
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (by positivity))]
        exact min_le_right _ _) ?_
    filter_upwards [hae] with x hx
    have h1 := (hx.norm).rpow_const (p := p) (Or.inr hp0.le)
    simpa [min_self] using h1.min (tendsto_const_nhds (x := ‖g x‖ ^ p))
  have heq : ∀ n, ∫ x in Ω, |‖gSeq n x‖ ^ p - ‖g x‖ ^ p| ∂volume =
      (∫ x in Ω, ‖gSeq n x‖ ^ p ∂volume) + (∫ x in Ω, ‖g x‖ ^ p ∂volume) -
      2 * ∫ x in Ω, min (‖gSeq n x‖ ^ p) (‖g x‖ ^ p) ∂volume := fun n ↦ by
    have hpt : ∀ x, |‖gSeq n x‖ ^ p - ‖g x‖ ^ p| =
        (‖gSeq n x‖ ^ p + ‖g x‖ ^ p) - 2 * min (‖gSeq n x‖ ^ p) (‖g x‖ ^ p) := fun x ↦ by
      rcases le_total (‖gSeq n x‖ ^ p) (‖g x‖ ^ p) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
    have hadd_int : Integrable (fun x ↦ ‖gSeq n x‖ ^ p + ‖g x‖ ^ p) (volume.restrict Ω) :=
      (hgn_int n).add hg_int
    have h2m_int : Integrable (fun x ↦ 2 * min (‖gSeq n x‖ ^ p) (‖g x‖ ^ p)) (volume.restrict Ω) :=
      (hmin_int n).const_mul 2
    simp_rw [hpt]
    rw [integral_sub hadd_int h2m_int, integral_add (hgn_int n) hg_int, integral_const_mul]
  simp_rw [heq]
  have h0 : (∫ x in Ω, ‖g x‖ ^ p ∂volume) + (∫ x in Ω, ‖g x‖ ^ p ∂volume) -
      2 * (∫ x in Ω, ‖g x‖ ^ p ∂volume) = 0 := by ring
  rw [← h0]
  exact (hint_tend.add tendsto_const_nhds).sub (hmin_tend.const_mul 2)

/-- Bundled regularity and compact-support renormalized equation data for a limit function `u`
with generalized gradient `gradU` and diffuse measures `μ₀Pos, μ₀Neg`. -/
public structure RenormLimit (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))) where
  /-- Limit `EReal`-valued function `u`. -/
  u : EuclideanSpace ℝ (Fin N) → EReal
  /-- Generalized gradient `gradU` of `u`. -/
  gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  /-- Weak Dirichlet gradients `gradTrunc k` of `T_k(u)` for `k > 0`. -/
  gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  /-- Borel measurability of `u`. -/
  meas_u : Measurable u
  /-- Zero extension outside `Ω`. -/
  zero_compl_u : ∀ x ∈ Ωᶜ, u x = 0
  /-- Almost-everywhere finiteness of `u` on `Ω`. -/
  ae_finite_u : ∀ᵐ x ∂(volume.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤
  /-- Measurability of `gradU`. -/
  aestronglyMeasurable_gradU : AEStronglyMeasurable gradU (volume.restrict Ω)
  /-- `HasWeakDirichletGrad` for `(T_k(u), gradTrunc k)` for every `k > 0`. -/
  hasWeakDirichletGrad_trunc : ∀ k : ℝ, 0 < k →
    HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) (gradTrunc k)
  /-- Consistency `gradTrunc k = 1_{-k ≤ u ≤ k} gradU` a.e. on `Ω`. -/
  gradTrunc_ae : ∀ k : ℝ, 0 < k →
    gradTrunc k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal) then gradU x else 0
  /-- Strict consistency `gradTrunc k = 1_{-k < u < k} gradU` a.e. on `Ω`. -/
  gradTrunc_ae_strict : ∀ k : ℝ, 0 < k →
    gradTrunc k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal) then gradU x else 0
  /-- Finiteness of `μ₀Pos` on `Ω`. -/
  finite_μ₀Pos : IsFiniteMeasure (μ₀Pos.restrict Ω)
  /-- Finiteness of `μ₀Neg` on `Ω`. -/
  finite_μ₀Neg : IsFiniteMeasure (μ₀Neg.restrict Ω)
  /-- `p`-capacity diffuseness of `μ₀Pos`. -/
  diffuse_μ₀Pos : IsPCapDiffuseOn p Ω μ₀Pos
  /-- `p`-capacity diffuseness of `μ₀Neg`. -/
  diffuse_μ₀Neg : IsPCapDiffuseOn p Ω μ₀Neg
  /-- Compactly supported limit renormalized equation against `μ₀Pos - μ₀Neg`. -/
  renorm_compact : ∀ {R : ℝ}, 0 < R → ∀ {h : ℝ → ℝ}, ContDiff ℝ 1 h →
    (∀ t : ℝ, R ≤ |t| → h t = 0) →
    ∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ}
      {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
      HasWeakDirichletGrad p Ω φ gradPhi → ∀ {Mφ : ℝ}, 0 ≤ Mφ → (∀ x, |φ x| ≤ Mφ) →
      (∫ x in Ω, h (symmTruncEReal R (u x)) *
          ⟪pLaplaceVec p (gradTrunc R x), gradPhi x⟫_ℝ ∂volume) +
        (∫ x in Ω, deriv h (symmTruncEReal R (u x)) * φ x * ‖gradTrunc R x‖ ^ p ∂volume) =
        (∫ x in Ω, h (symmTruncEReal R (u x)) * φ x ∂μ₀Pos) -
        (∫ x in Ω, h (symmTruncEReal R (u x)) * φ x ∂μ₀Neg)

/-- Sign-reversal involution on `RenormLimit`, swapping `μ₀Pos` and `μ₀Neg`. -/
@[expose] public noncomputable def RenormLimit.neg {p : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) (hp1 : 1 < p) (hΩ : IsOpen Ω) :
    RenormLimit p Ω μ₀Neg μ₀Pos where
  u := -D.u
  gradU := -D.gradU
  gradTrunc k := Ω.indicator (-D.gradTrunc k)
  meas_u := continuous_neg.measurable.comp D.meas_u
  zero_compl_u x hx := by simp [D.zero_compl_u x hx]
  ae_finite_u := D.ae_finite_u.mono fun _ ⟨hb, ht⟩ ↦
    ⟨fun h ↦ ht (by simpa using congrArg Neg.neg h),
      fun h ↦ hb (by simpa using congrArg Neg.neg h)⟩
  aestronglyMeasurable_gradU := D.aestronglyMeasurable_gradU.neg
  hasWeakDirichletGrad_trunc k hk := by
    have hfun : (fun x ↦ symmTruncEReal k ((-D.u) x)) = -(fun x ↦ symmTruncEReal k (D.u x)) :=
      funext fun x ↦ symmTruncEReal_neg hk.le (D.u x)
    rw [hfun]
    exact (D.hasWeakDirichletGrad_trunc k hk).neg hp1 hΩ
  gradTrunc_ae k hk := by
    filter_upwards [D.gradTrunc_ae k hk, ae_restrict_mem hΩ.measurableSet] with x hgt hxΩ
    rw [indicator_of_mem hxΩ, Pi.neg_apply, hgt]
    have hiff : (((-k : ℝ) : EReal) ≤ (-D.u) x ∧ (-D.u) x ≤ (k : EReal)) ↔
        (((-k : ℝ) : EReal) ≤ D.u x ∧ D.u x ≤ (k : EReal)) := by
      simp only [Pi.neg_apply, EReal.coe_neg]
      constructor <;> rintro ⟨a, b⟩ <;>
        exact ⟨by simpa using EReal.neg_le_neg_iff.mpr b,
          by simpa using EReal.neg_le_neg_iff.mpr a⟩
    by_cases h : ((-k : ℝ) : EReal) ≤ D.u x ∧ D.u x ≤ (k : EReal)
    · have h' := hiff.mpr h
      simp only [Pi.neg_apply] at h' ⊢
      simp only [h, h', and_self, ↓reduceIte]
    · have h' : ¬(((-k : ℝ) : EReal) ≤ (-D.u) x ∧ (-D.u) x ≤ (k : EReal)) := mt hiff.mp h
      simp only [Pi.neg_apply] at h' ⊢
      simp only [h, h', ↓reduceIte, neg_zero]
  gradTrunc_ae_strict k hk := by
    filter_upwards [D.gradTrunc_ae_strict k hk, ae_restrict_mem hΩ.measurableSet] with x hgt hxΩ
    rw [indicator_of_mem hxΩ, Pi.neg_apply, hgt]
    have hiff : (((-k : ℝ) : EReal) < (-D.u) x ∧ (-D.u) x < (k : EReal)) ↔
        (((-k : ℝ) : EReal) < D.u x ∧ D.u x < (k : EReal)) := by
      simp only [Pi.neg_apply, EReal.coe_neg]
      constructor <;> rintro ⟨a, b⟩ <;>
        exact ⟨by simpa using EReal.neg_lt_neg_iff.mpr b,
          by simpa using EReal.neg_lt_neg_iff.mpr a⟩
    by_cases h : ((-k : ℝ) : EReal) < D.u x ∧ D.u x < (k : EReal)
    · have h' := hiff.mpr h
      simp only [Pi.neg_apply] at h' ⊢
      simp only [h, h', and_self, ↓reduceIte]
    · have h' : ¬(((-k : ℝ) : EReal) < (-D.u) x ∧ (-D.u) x < (k : EReal)) := mt hiff.mp h
      simp only [Pi.neg_apply] at h' ⊢
      simp only [h, h', ↓reduceIte, neg_zero]
  finite_μ₀Pos := D.finite_μ₀Neg
  finite_μ₀Neg := D.finite_μ₀Pos
  diffuse_μ₀Pos := D.diffuse_μ₀Neg
  diffuse_μ₀Neg := D.diffuse_μ₀Pos
  renorm_compact {R} hR {h} hh_cd hh_zero {φ gradPhi} hφ {Mφ} hMφ hφ_b := by
    let hN : ℝ → ℝ := fun t ↦ h (-t)
    have hhN_cd : ContDiff ℝ 1 hN := hh_cd.comp contDiff_neg
    have hhN_zero : ∀ t, R ≤ |t| → hN t = 0 := fun t ht ↦ hh_zero (-t) (by rwa [abs_neg])
    have hhN_deriv : ∀ t, deriv hN t = -deriv h (-t) := fun t ↦ by
      have hd : HasDerivAt hN (deriv h (-t) * (-1)) t :=
        ((hh_cd.differentiable one_ne_zero (-t)).hasDerivAt).comp t (hasDerivAt_neg t)
      simpa using hd.deriv
    have hφN : HasWeakDirichletGrad p Ω (-φ) (Ω.indicator (-gradPhi)) := hφ.neg hp1 hΩ
    have hφN_b : ∀ x, |(-φ) x| ≤ Mφ := fun x ↦ by simpa [abs_neg] using hφ_b x
    have hreq := D.renorm_compact hR hhN_cd hhN_zero hφN hMφ hφN_b
    have ht1 : (∫ x in Ω, h (symmTruncEReal R ((-D.u) x)) *
          ⟪pLaplaceVec p (Ω.indicator (-D.gradTrunc R) x), gradPhi x⟫_ℝ ∂volume) =
        ∫ x in Ω, hN (symmTruncEReal R (D.u x)) *
          ⟪pLaplaceVec p (D.gradTrunc R x), Ω.indicator (-gradPhi) x⟫_ℝ ∂volume := by
      refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
      simp only [hN, Pi.neg_apply, symmTruncEReal_neg hR.le, indicator_of_mem hxΩ,
        pLaplaceVec_neg, inner_neg_left, inner_neg_right]
    have ht2 : (∫ x in Ω, deriv h (symmTruncEReal R ((-D.u) x)) * φ x *
          ‖Ω.indicator (-D.gradTrunc R) x‖ ^ p ∂volume) =
        ∫ x in Ω, deriv hN (symmTruncEReal R (D.u x)) * (-φ) x *
          ‖D.gradTrunc R x‖ ^ p ∂volume := by
      refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
      simp only [Pi.neg_apply, symmTruncEReal_neg hR.le, hhN_deriv, indicator_of_mem hxΩ, norm_neg]
      ring
    have hr1 : (∫ x in Ω, h (symmTruncEReal R ((-D.u) x)) * φ x ∂μ₀Neg) =
        -(∫ x in Ω, hN (symmTruncEReal R (D.u x)) * (-φ) x ∂μ₀Neg) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      simp [hN, symmTruncEReal_neg hR.le]
    have hr2 : (∫ x in Ω, h (symmTruncEReal R ((-D.u) x)) * φ x ∂μ₀Pos) =
        -(∫ x in Ω, hN (symmTruncEReal R (D.u x)) * (-φ) x ∂μ₀Pos) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      simp [hN, symmTruncEReal_neg hR.le]
    linarith

/-- The underlying function of the sign-reversed limit `D.neg hp1 hΩ` is `-D.u`. -/
@[simp] public theorem RenormLimit.neg_u {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) (hp1 : 1 < p) (hΩ : IsOpen Ω) :
    (D.neg hp1 hΩ).u = -D.u := rfl

/-- The generalized gradient of the sign-reversed limit `D.neg hp1 hΩ` is `-D.gradU`. -/
@[simp] public theorem RenormLimit.neg_gradU {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) (hp1 : 1 < p) (hΩ : IsOpen Ω) :
    (D.neg hp1 hΩ).gradU = -D.gradU := rfl

/-- The truncation gradient of `D.neg hp1 hΩ` at height `k` is `Ω.indicator (-D.gradTrunc k)`. -/
@[simp] public theorem RenormLimit.neg_gradTrunc {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg : Measure (EuclideanSpace ℝ (Fin N))}
    (D : RenormLimit p Ω μ₀Pos μ₀Neg) (hp1 : 1 < p) (hΩ : IsOpen Ω) (k : ℝ) :
    (D.neg hp1 hΩ).gradTrunc k = Ω.indicator (-D.gradTrunc k) := rfl

private lemma trunc_tendsto_and_meas {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    {huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n)}
    (S : StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq)
    {R : ℝ} (hR : 0 < R) :
    (∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n ↦ symmTruncEReal R (uSeq (S.φ n) x)) atTop (𝓝 (symmTruncEReal R (S.u x)))) ∧
    (∀ n, Measurable (fun x ↦ symmTruncEReal R (uSeq (S.φ n) x))) ∧
    Measurable (fun x ↦ symmTruncEReal R (S.u x)) :=
  ⟨S.ae_tendsto_u.mono fun _ hx ↦ (continuous_symmTruncEReal hR.le).continuousAt.tendsto.comp hx,
   fun n ↦ (continuous_symmTruncEReal hR.le).measurable.comp (huSeq (S.φ n)).1,
   (continuous_symmTruncEReal hR.le).measurable.comp S.meas_u⟩

private lemma tendsto_integral_comp_flux_inner {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    {huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n)}
    (S : StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq)
    {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hh_cd : ContDiff ℝ 1 h)
    {Mh : ℝ} (hMh_nn : 0 ≤ Mh) (hh_b : ∀ t, |h t| ≤ Mh)
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hgφ_lp : MemLp gradPhi (ENNReal.ofReal p) (volume.restrict Ω)) :
    Tendsto (fun n ↦ ∫ x in Ω, h (symmTruncEReal R (uSeq (S.φ n) x)) *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (S.φ n)) R x), gradPhi x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, h (symmTruncEReal R (S.u x)) *
        ⟪pLaplaceVec p (S.gradTrunc R x), gradPhi x⟫_ℝ ∂volume)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpE_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  have hgt_lp := (hasWeakDirichletGrad_iff.mp (S.hasWeakDirichletGrad_trunc R hR)).2.2.1
  have hgn_lp : ∀ n, MemLp (renormGradTrunc (huSeq (S.φ n)) R)
      (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun n ↦ (hasWeakDirichletGrad_iff.mp
      (hasWeakDirichletGrad_renormGradTrunc (huSeq (S.φ n)) hR)).2.2.1
  obtain ⟨hTr_ae, hTr_meas, hTrU_meas⟩ := trunc_tendsto_and_meas S hR
  have hΦ_lp : MemLp (fun x ↦ h (symmTruncEReal R (S.u x)) • gradPhi x)
      (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hgφ_lp.const_smul Mh).mono
      ((hh_cd.continuous.measurable.comp hTrU_meas).aestronglyMeasurable.smul
        hgφ_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hMh_nn]
        exact mul_le_mul_of_nonneg_right (hh_b _) (norm_nonneg _))
  have hmain := S.tendsto_weak_fluxTrunc R hR hΦ_lp
  have hgn_tr_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (eLpNorm (fun x ↦ pLaplaceVec p (renormGradTrunc (huSeq (S.φ n)) R x))
        (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal ≤ C := by
    have hdiff_tr : Tendsto (fun n ↦ (eLpNorm (fun x ↦ renormGradTrunc (huSeq (S.φ n)) R x -
        S.gradTrunc R x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (S.tendsto_gradTrunc_Lp R hR)
    obtain ⟨M0, hM0⟩ := hdiff_tr.isBoundedUnder_le
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp hM0
    have hne0 : (Finset.range (N0 + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N0)⟩
    let Ssup := (Finset.range (N0 + 1)).sup' hne0
      (fun i ↦ (eLpNorm (renormGradTrunc (huSeq (S.φ i)) R) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal)
    have hSsup_nn : 0 ≤ Ssup :=
      le_trans ENNReal.toReal_nonneg (Finset.le_sup' (f := fun i ↦ (eLpNorm
        (renormGradTrunc (huSeq (S.φ i)) R) (ENNReal.ofReal p) (volume.restrict Ω)).toReal)
        (Finset.mem_range.mpr (Nat.succ_pos N0)))
    let B := Ssup + (eLpNorm (S.gradTrunc R) (ENNReal.ofReal p) (volume.restrict Ω)).toReal +
      max M0 0 + 1
    have hB_nn : 0 ≤ B := by
      have := ENNReal.toReal_nonneg (a := eLpNorm (S.gradTrunc R) (ENNReal.ofReal p)
        (volume.restrict Ω))
      have := le_max_right M0 0
      linarith
    have hgn_le : ∀ n, (eLpNorm (renormGradTrunc (huSeq (S.φ n)) R) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal ≤ B := fun n ↦ by
      by_cases hn : n < N0 + 1
      · have hle : (eLpNorm (renormGradTrunc (huSeq (S.φ n)) R) (ENNReal.ofReal p)
            (volume.restrict Ω)).toReal ≤ Ssup :=
          Finset.le_sup' (f := fun i ↦ (eLpNorm (renormGradTrunc (huSeq (S.φ i)) R)
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal) (Finset.mem_range.mpr hn)
        linarith [ENNReal.toReal_nonneg (a := eLpNorm (S.gradTrunc R) (ENNReal.ofReal p)
          (volume.restrict Ω)), le_max_right M0 0]
      · have htri : eLpNorm (renormGradTrunc (huSeq (S.φ n)) R) (ENNReal.ofReal p)
            (volume.restrict Ω) ≤
            eLpNorm (fun x ↦ renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x)
              (ENNReal.ofReal p) (volume.restrict Ω) +
            eLpNorm (S.gradTrunc R) (ENNReal.ofReal p) (volume.restrict Ω) := by
          have hsum : renormGradTrunc (huSeq (S.φ n)) R =
              (fun x ↦ renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x) +
              S.gradTrunc R := by
            ext x; simp
          calc eLpNorm (renormGradTrunc (huSeq (S.φ n)) R) (ENNReal.ofReal p) (volume.restrict Ω)
              = eLpNorm ((fun x ↦ renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x) +
                  S.gradTrunc R) (ENNReal.ofReal p) (volume.restrict Ω) := by rw [← hsum]
            _ ≤ eLpNorm (fun x ↦ renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x)
                  (ENNReal.ofReal p) (volume.restrict Ω) +
                eLpNorm (S.gradTrunc R) (ENNReal.ofReal p) (volume.restrict Ω) :=
              eLpNorm_add_le hpE_ge
        have hd_ne : eLpNorm (fun x ↦ renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x)
            (ENNReal.ofReal p) (volume.restrict Ω) ≠ ⊤ := ((hgn_lp n).sub hgt_lp).eLpNorm_lt_top.ne
        have h1 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨hd_ne, hgt_lp.eLpNorm_lt_top.ne⟩) htri
        rw [ENNReal.toReal_add hd_ne hgt_lp.eLpNorm_lt_top.ne] at h1
        have h2 : (eLpNorm (fun x ↦ renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x)
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ max M0 0 :=
          (hN0 n (by omega)).trans (le_max_left M0 0)
        dsimp only [B]; linarith [hSsup_nn]
    refine ⟨B ^ (p - 1), by positivity, fun n ↦ ?_⟩
    have hen : ∫ x in Ω, ‖renormGradTrunc (huSeq (S.φ n)) R x‖ ^ p ∂volume ≤ B ^ p := by
      rw [← eLpNorm_toReal_rpow_eq_integral hp0 (hgn_lp n)]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg (hgn_le n) hp0.le
    have hfl := eLpNorm_pLaplaceVec_le_of_energy hp1 (hgn_lp n) hen
    have hpow : (B ^ p) ^ ((p - 1) / p) = B ^ (p - 1) := by
      rw [← Real.rpow_mul hB_nn, mul_div_cancel₀ _ hp0.ne']
    rwa [hpow] at hfl
  obtain ⟨CF, hCF_nn, hCF_le⟩ := hgn_tr_bdd
  have hsm_zero : Tendsto (fun n ↦ (eLpNorm
      (fun x ↦ (h (symmTruncEReal R (uSeq (S.φ n) x)) - h (symmTruncEReal R (S.u x))) •
        gradPhi x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    have ht := tendsto_eLpNorm_smul_zero (C := 2 * Mh) (by positivity)
      (a := fun n x ↦ h (symmTruncEReal R (uSeq (S.φ n) x)) - h (symmTruncEReal R (S.u x))) hgφ_lp
      (fun n ↦ ((hh_cd.continuous.measurable.comp (hTr_meas n)).aestronglyMeasurable.sub
        (hh_cd.continuous.measurable.comp hTrU_meas).aestronglyMeasurable))
      (fun n ↦ Eventually.of_forall fun x ↦ by
        have h1 := hh_b (symmTruncEReal R (uSeq (S.φ n) x))
        have h2 := hh_b (symmTruncEReal R (S.u x))
        exact (abs_sub _ _).trans (by linarith))
      (hTr_ae.mono fun x hx ↦ by
        simpa using (hh_cd.continuous.continuousAt.tendsto.comp hx).sub
          (tendsto_const_nhds (x := h (symmTruncEReal R (S.u x)))))
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hdiff_lp_n : ∀ n, MemLp (fun x ↦ (h (symmTruncEReal R (uSeq (S.φ n) x)) -
      h (symmTruncEReal R (S.u x))) • gradPhi x) (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun n ↦ (hgφ_lp.const_smul (2 * Mh)).mono
      (((hh_cd.continuous.measurable.comp (hTr_meas n)).aestronglyMeasurable.sub
        (hh_cd.continuous.measurable.comp hTrU_meas).aestronglyMeasurable).smul
        hgφ_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Mh)]
        have h1 := hh_b (symmTruncEReal R (uSeq (S.φ n) x))
        have h2 := hh_b (symmTruncEReal R (S.u x))
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (norm_nonneg _))
  have herr : Tendsto (fun n ↦ ∫ x in Ω,
      (h (symmTruncEReal R (uSeq (S.φ n) x)) - h (symmTruncEReal R (S.u x))) *
      ⟪pLaplaceVec p (renormGradTrunc (huSeq (S.φ n)) R x), gradPhi x⟫_ℝ ∂volume) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ (eLpNorm
      (fun x ↦ (h (symmTruncEReal R (uSeq (S.φ n) x)) - h (symmTruncEReal R (S.u x))) •
        gradPhi x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal * CF) (fun n ↦ ?_)
      (by simpa using hsm_zero.mul_const CF)
    have hrew : (∫ x in Ω,
        (h (symmTruncEReal R (uSeq (S.φ n) x)) - h (symmTruncEReal R (S.u x))) *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (S.φ n)) R x), gradPhi x⟫_ℝ ∂volume) =
        ∫ x in Ω, ⟪(h (symmTruncEReal R (uSeq (S.φ n) x)) - h (symmTruncEReal R (S.u x))) •
          gradPhi x, pLaplaceVec p (renormGradTrunc (huSeq (S.φ n)) R x)⟫_ℝ ∂volume :=
      setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
        rw [real_inner_smul_left, real_inner_comm]
    rw [Real.norm_eq_abs, hrew]
    exact (abs_integral_inner_le_eLpNorm_mul hp1 (hdiff_lp_n n)
      (memLp_pLaplaceVec_of_memLp hp1 (hgn_lp n))).trans
      (mul_le_mul_of_nonneg_left (hCF_le n) ENNReal.toReal_nonneg)
  have hsplit : ∀ n, (∫ x in Ω, h (symmTruncEReal R (uSeq (S.φ n) x)) *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (S.φ n)) R x), gradPhi x⟫_ℝ ∂volume) =
      (∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (huSeq (S.φ n)) R x),
        h (symmTruncEReal R (S.u x)) • gradPhi x⟫_ℝ ∂volume) +
      (∫ x in Ω, (h (symmTruncEReal R (uSeq (S.φ n) x)) - h (symmTruncEReal R (S.u x))) *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (S.φ n)) R x),
          gradPhi x⟫_ℝ ∂volume) := fun n ↦ by
    have hi1 : Integrable (fun x ↦ ⟪pLaplaceVec p (renormGradTrunc (huSeq (S.φ n)) R x),
        h (symmTruncEReal R (S.u x)) • gradPhi x⟫_ℝ) (volume.restrict Ω) :=
      (integrable_inner_of_memLp hp1 hΦ_lp (memLp_pLaplaceVec_of_memLp hp1 (hgn_lp n))).congr
        (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    have hi2 : Integrable (fun x ↦
        (h (symmTruncEReal R (uSeq (S.φ n) x)) - h (symmTruncEReal R (S.u x))) *
        ⟪pLaplaceVec p (renormGradTrunc (huSeq (S.φ n)) R x), gradPhi x⟫_ℝ) (volume.restrict Ω) :=
      (integrable_inner_of_memLp hp1 (hdiff_lp_n n)
        (memLp_pLaplaceVec_of_memLp hp1 (hgn_lp n))).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_smul_left, real_inner_comm])
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
      rw [inner_smul_right]; ring
  simp_rw [hsplit]
  have hlim_eq : (∫ x in Ω, ⟪pLaplaceVec p (S.gradTrunc R x),
        h (symmTruncEReal R (S.u x)) • gradPhi x⟫_ℝ ∂volume) + 0 =
      ∫ x in Ω, h (symmTruncEReal R (S.u x)) *
        ⟪pLaplaceVec p (S.gradTrunc R x), gradPhi x⟫_ℝ ∂volume := by
    rw [add_zero]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by rw [inner_smul_right]
  rw [← hlim_eq]
  exact hmain.add herr

/-- Convergence of the `h'(T_R(u_n)) φ ‖∇T_R(u_n)‖^p` energy term along a `StrongTruncLimit`. -/
public theorem tendsto_integral_deriv_comp_norm_rpow {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    {huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n)}
    (S : StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq)
    {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hh_cd : ContDiff ℝ 1 h)
    {Dh : ℝ} (hDh_nn : 0 ≤ Dh) (hh_db : ∀ t, |deriv h t| ≤ Dh)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_asm : AEStronglyMeasurable φ (volume.restrict Ω))
    {Mφ : ℝ} (hφ_b : ∀ x, |φ x| ≤ Mφ) :
    Tendsto (fun n ↦ ∫ x in Ω, deriv h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x *
        ‖renormGradTrunc (huSeq (S.φ n)) R x‖ ^ p ∂volume) atTop
      (𝓝 (∫ x in Ω, deriv h (symmTruncEReal R (S.u x)) * φ x *
        ‖S.gradTrunc R x‖ ^ p ∂volume)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hgt_lp := (hasWeakDirichletGrad_iff.mp (S.hasWeakDirichletGrad_trunc R hR)).2.2.1
  have hgn_lp : ∀ n, MemLp (renormGradTrunc (huSeq (S.φ n)) R)
      (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun n ↦ (hasWeakDirichletGrad_iff.mp
      (hasWeakDirichletGrad_renormGradTrunc (huSeq (S.φ n)) hR)).2.2.1
  obtain ⟨hTr_ae, hTr_meas, hTrU_meas⟩ := trunc_tendsto_and_meas S hR
  have hscheffe := tendsto_integral_abs_rpow_sub_zero hp1 hgn_lp hgt_lp
    (S.ae_tendsto_gradTrunc R hR) (S.tendsto_gradTrunc_Lp R hR)
  have hgt_int := integrable_norm_rpow_of_memLp hp0 hgt_lp
  have hpart2 : Tendsto (fun n ↦ ∫ x in Ω, (deriv h (symmTruncEReal R (uSeq (S.φ n) x)) -
        deriv h (symmTruncEReal R (S.u x))) * φ x * ‖S.gradTrunc R x‖ ^ p ∂volume) atTop
      (𝓝 0) := by
    have h0 : ∫ x in Ω, (0 : ℝ) ∂volume = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * Dh * Mφ * ‖S.gradTrunc R x‖ ^ p)
      (fun n ↦ ((((hh_cd.continuous_deriv le_rfl).measurable.comp
        (hTr_meas n)).aestronglyMeasurable.sub
        ((hh_cd.continuous_deriv le_rfl).measurable.comp
          hTrU_meas).aestronglyMeasurable).mul
        hφ_asm).mul hgt_int.aestronglyMeasurable)
      (hgt_int.const_mul _) (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        have hd : |deriv h (symmTruncEReal R (uSeq (S.φ n) x)) -
            deriv h (symmTruncEReal R (S.u x))| ≤ 2 * Dh := by
          have h1 := hh_db (symmTruncEReal R (uSeq (S.φ n) x))
          have h2 := hh_db (symmTruncEReal R (S.u x))
          exact (abs_sub _ _).trans (by linarith)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hd (hφ_b x) (abs_nonneg _) (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) p)) ?_
    filter_upwards [hTr_ae] with x hx
    have hdh := ((hh_cd.continuous_deriv le_rfl).continuousAt.tendsto.comp hx).sub
      (tendsto_const_nhds (x := deriv h (symmTruncEReal R (S.u x))))
    simpa using (hdh.mul_const (φ x)).mul_const (‖S.gradTrunc R x‖ ^ p)
  have hpart1 : Tendsto (fun n ↦ ∫ x in Ω, deriv h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x *
        (‖renormGradTrunc (huSeq (S.φ n)) R x‖ ^ p - ‖S.gradTrunc R x‖ ^ p) ∂volume)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ (Dh * Mφ) *
      ∫ x in Ω, |‖renormGradTrunc (huSeq (S.φ n)) R x‖ ^ p - ‖S.gradTrunc R x‖ ^ p| ∂volume)
      (fun n ↦ ?_) (by simpa using hscheffe.const_mul (Dh * Mφ))
    have habs_int : Integrable (fun x ↦ |‖renormGradTrunc (huSeq (S.φ n)) R x‖ ^ p -
        ‖S.gradTrunc R x‖ ^ p|) (volume.restrict Ω) :=
      ((integrable_norm_rpow_of_memLp hp0 (hgn_lp n)).sub hgt_int).abs
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (habs_int.const_mul _)
      (Eventually.of_forall fun x ↦ ?_))
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hh_db _) (hφ_b x) (abs_nonneg _) hDh_nn) (abs_nonneg _)
  have hsplit : ∀ n, (∫ x in Ω, deriv h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x *
        ‖renormGradTrunc (huSeq (S.φ n)) R x‖ ^ p ∂volume) =
      (∫ x in Ω, deriv h (symmTruncEReal R (S.u x)) * φ x * ‖S.gradTrunc R x‖ ^ p ∂volume) +
      (∫ x in Ω, deriv h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x *
        (‖renormGradTrunc (huSeq (S.φ n)) R x‖ ^ p - ‖S.gradTrunc R x‖ ^ p) ∂volume) +
      (∫ x in Ω, (deriv h (symmTruncEReal R (uSeq (S.φ n) x)) -
        deriv h (symmTruncEReal R (S.u x))) * φ x * ‖S.gradTrunc R x‖ ^ p ∂volume) := fun n ↦ by
    have hi0 : Integrable (fun x ↦ deriv h (symmTruncEReal R (S.u x)) * φ x *
        ‖S.gradTrunc R x‖ ^ p) (volume.restrict Ω) :=
      (hgt_int.const_mul (Dh * Mφ)).mono'
        ((((hh_cd.continuous_deriv le_rfl).measurable.comp
          hTrU_meas).aestronglyMeasurable.mul hφ_asm).mul hgt_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hh_db _) (hφ_b x) (abs_nonneg _) hDh_nn) (by positivity))
    have hi1 : Integrable (fun x ↦ deriv h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x *
        (‖renormGradTrunc (huSeq (S.φ n)) R x‖ ^ p - ‖S.gradTrunc R x‖ ^ p))
        (volume.restrict Ω) :=
      (((integrable_norm_rpow_of_memLp hp0 (hgn_lp n)).sub hgt_int).abs.const_mul (Dh * Mφ)).mono'
        ((((hh_cd.continuous_deriv le_rfl).measurable.comp
          (hTr_meas n)).aestronglyMeasurable.mul hφ_asm).mul
          ((integrable_norm_rpow_of_memLp hp0 (hgn_lp n)).sub hgt_int).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hh_db _) (hφ_b x) (abs_nonneg _) hDh_nn) (abs_nonneg _))
    have hi2 : Integrable (fun x ↦ (deriv h (symmTruncEReal R (uSeq (S.φ n) x)) -
        deriv h (symmTruncEReal R (S.u x))) * φ x * ‖S.gradTrunc R x‖ ^ p)
        (volume.restrict Ω) :=
      (hgt_int.const_mul (2 * Dh * Mφ)).mono'
        (((((hh_cd.continuous_deriv le_rfl).measurable.comp
          (hTr_meas n)).aestronglyMeasurable.sub
          ((hh_cd.continuous_deriv le_rfl).measurable.comp
            hTrU_meas).aestronglyMeasurable).mul
          hφ_asm).mul hgt_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          have hd : |deriv h (symmTruncEReal R (uSeq (S.φ n) x)) -
              deriv h (symmTruncEReal R (S.u x))| ≤ 2 * Dh := by
            have h1 := hh_db (symmTruncEReal R (uSeq (S.φ n) x))
            have h2 := hh_db (symmTruncEReal R (S.u x))
            exact (abs_sub _ _).trans (by linarith)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hd (hφ_b x) (abs_nonneg _) (by positivity))
            (by positivity))
    have hi01 : Integrable (fun x ↦ deriv h (symmTruncEReal R (S.u x)) * φ x *
        ‖S.gradTrunc R x‖ ^ p + deriv h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x *
        (‖renormGradTrunc (huSeq (S.φ n)) R x‖ ^ p - ‖S.gradTrunc R x‖ ^ p))
        (volume.restrict Ω) :=
      hi0.add hi1
    rw [← integral_add hi0 hi1, ← integral_add hi01 hi2]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by ring
  simp_rw [hsplit]
  simpa using (tendsto_const_nhds.add hpart1).add hpart2

/-- Convergence of the `⟪∇(h(T_R(u_n)) φ), g_n⟫` pairing term along a `StrongTruncLimit`. -/
public theorem tendsto_integral_comp_grad_inner_g {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    {huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n)}
    (S : StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg_lp : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hh_cd : ContDiff ℝ 1 h)
    {Mh Dh : ℝ} (hMh_nn : 0 ≤ Mh) (hDh_nn : 0 ≤ Dh)
    (hh_b : ∀ t, |h t| ≤ Mh) (hh_db : ∀ t, |deriv h t| ≤ Dh)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ_asm : AEStronglyMeasurable φ (volume.restrict Ω))
    (hgφ_lp : MemLp gradPhi (ENNReal.ofReal p) (volume.restrict Ω))
    {Mφ : ℝ} (hMφ : 0 ≤ Mφ) (hφ_b : ∀ x, |φ x| ≤ Mφ) :
    Tendsto (fun n ↦ ∫ x in Ω, ⟪(deriv h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x) •
        renormGradTrunc (huSeq (S.φ n)) R x + h (symmTruncEReal R (uSeq (S.φ n) x)) • gradPhi x,
        gSeq (S.φ n) x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, ⟪(deriv h (symmTruncEReal R (S.u x)) * φ x) • S.gradTrunc R x +
        h (symmTruncEReal R (S.u x)) • gradPhi x, g x⟫_ℝ ∂volume)) := by
  have hpE_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  have hgt_lp := (hasWeakDirichletGrad_iff.mp (S.hasWeakDirichletGrad_trunc R hR)).2.2.1
  have hgn_lp : ∀ n, MemLp (renormGradTrunc (huSeq (S.φ n)) R)
      (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun n ↦ (hasWeakDirichletGrad_iff.mp
      (hasWeakDirichletGrad_renormGradTrunc (huSeq (S.φ n)) hR)).2.2.1
  obtain ⟨hTr_ae, hTr_meas, hTrU_meas⟩ := trunc_tendsto_and_meas S hR
  let Vn : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun n x ↦
    (deriv h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x) • renormGradTrunc (huSeq (S.φ n)) R x +
      h (symmTruncEReal R (uSeq (S.φ n) x)) • gradPhi x
  let V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
    (deriv h (symmTruncEReal R (S.u x)) * φ x) • S.gradTrunc R x +
      h (symmTruncEReal R (S.u x)) • gradPhi x
  have hV_lp : MemLp V (ENNReal.ofReal p) (volume.restrict Ω) := by
    have h1 : MemLp (fun x ↦ (deriv h (symmTruncEReal R (S.u x)) * φ x) • S.gradTrunc R x)
        (ENNReal.ofReal p) (volume.restrict Ω) :=
      (hgt_lp.const_smul (Dh * Mφ)).mono
        ((((hh_cd.continuous_deriv le_rfl).measurable.comp
          hTrU_meas).aestronglyMeasurable.mul hφ_asm).smul hgt_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ Dh * Mφ)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hh_db _) (hφ_b x) (abs_nonneg _) hDh_nn) (norm_nonneg _))
    have h2 : MemLp (fun x ↦ h (symmTruncEReal R (S.u x)) • gradPhi x)
        (ENNReal.ofReal p) (volume.restrict Ω) :=
      (hgφ_lp.const_smul Mh).mono
        ((hh_cd.continuous.measurable.comp hTrU_meas).aestronglyMeasurable.smul
          hgφ_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hMh_nn]
          exact mul_le_mul_of_nonneg_right (hh_b _) (norm_nonneg _))
    exact h1.add h2
  have hVn_lp : ∀ n, MemLp (Vn n) (ENNReal.ofReal p) (volume.restrict Ω) := fun n ↦ by
    have h1 : MemLp (fun x ↦ (deriv h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x) •
        renormGradTrunc (huSeq (S.φ n)) R x) (ENNReal.ofReal p) (volume.restrict Ω) :=
      ((hgn_lp n).const_smul (Dh * Mφ)).mono
        ((((hh_cd.continuous_deriv le_rfl).measurable.comp
          (hTr_meas n)).aestronglyMeasurable.mul hφ_asm).smul (hgn_lp n).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ Dh * Mφ)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hh_db _) (hφ_b x) (abs_nonneg _) hDh_nn) (norm_nonneg _))
    have h2 : MemLp (fun x ↦ h (symmTruncEReal R (uSeq (S.φ n) x)) • gradPhi x)
        (ENNReal.ofReal p) (volume.restrict Ω) :=
      (hgφ_lp.const_smul Mh).mono
        ((hh_cd.continuous.measurable.comp (hTr_meas n)).aestronglyMeasurable.smul
          hgφ_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hMh_nn]
          exact mul_le_mul_of_nonneg_right (hh_b _) (norm_nonneg _))
    exact h1.add h2
  have hVn_conv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ Vn n x - V x)
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    have ha : Tendsto (fun n ↦ eLpNorm (fun x ↦
        (deriv h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x) •
          (renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x))
        (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
      have hmul0 : Tendsto (fun n ↦ ENNReal.ofReal (Dh * Mφ) *
          eLpNorm (fun x ↦ renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x)
            (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul (S.tendsto_gradTrunc_Lp R hR) (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0 (fun _ ↦ zero_le)
        (fun n ↦ ?_)
      have hle : eLpNorm (fun x ↦ (deriv h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x) •
          (renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x))
          (ENNReal.ofReal p) (volume.restrict Ω) ≤
          eLpNorm (fun x ↦ (Dh * Mφ) • (renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x))
          (ENNReal.ofReal p) (volume.restrict Ω) :=
        eLpNorm_mono
          ((((hh_cd.continuous_deriv le_rfl).measurable.comp
            (hTr_meas n)).aestronglyMeasurable.mul hφ_asm).smul
            ((hgn_lp n).sub hgt_lp).aestronglyMeasurable)
          fun x ↦ by
            simp only [norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ Dh * Mφ)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hh_db _) (hφ_b x) (abs_nonneg _) hDh_nn) (norm_nonneg _)
      refine hle.trans_eq ?_
      have heqf : (fun x ↦ (Dh * Mφ) • (renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x)) =
          (Dh * Mφ) • (fun x ↦ renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x) := rfl
      rw [heqf, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    have hb : Tendsto (fun n ↦ eLpNorm (fun x ↦
        ((deriv h (symmTruncEReal R (uSeq (S.φ n) x)) - deriv h (symmTruncEReal R (S.u x))) * φ x) •
          S.gradTrunc R x) (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) :=
      tendsto_eLpNorm_smul_zero (C := 2 * Dh * Mφ) (by positivity)
        (a := fun n x ↦ (deriv h (symmTruncEReal R (uSeq (S.φ n) x)) -
          deriv h (symmTruncEReal R (S.u x))) * φ x) hgt_lp
        (fun n ↦ (((hh_cd.continuous_deriv le_rfl).measurable.comp
          (hTr_meas n)).aestronglyMeasurable.sub
          ((hh_cd.continuous_deriv le_rfl).measurable.comp
            hTrU_meas).aestronglyMeasurable).mul hφ_asm)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [abs_mul]
          have hd : |deriv h (symmTruncEReal R (uSeq (S.φ n) x)) -
              deriv h (symmTruncEReal R (S.u x))| ≤ 2 * Dh := by
            have h1 := hh_db (symmTruncEReal R (uSeq (S.φ n) x))
            have h2 := hh_db (symmTruncEReal R (S.u x))
            exact (abs_sub _ _).trans (by linarith)
          exact mul_le_mul hd (hφ_b x) (abs_nonneg _) (by positivity))
        (hTr_ae.mono fun x hx ↦ by
          simpa using (((hh_cd.continuous_deriv le_rfl).continuousAt.tendsto.comp hx).sub
            (tendsto_const_nhds (x := deriv h (symmTruncEReal R (S.u x))))).mul_const (φ x))
    have hc : Tendsto (fun n ↦ eLpNorm (fun x ↦
        (h (symmTruncEReal R (uSeq (S.φ n) x)) - h (symmTruncEReal R (S.u x))) • gradPhi x)
        (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) :=
      tendsto_eLpNorm_smul_zero (C := 2 * Mh) (by positivity)
        (a := fun n x ↦ h (symmTruncEReal R (uSeq (S.φ n) x)) - h (symmTruncEReal R (S.u x)))
        hgφ_lp
        (fun n ↦ ((hh_cd.continuous.measurable.comp (hTr_meas n)).aestronglyMeasurable.sub
          (hh_cd.continuous.measurable.comp hTrU_meas).aestronglyMeasurable))
        (fun n ↦ Eventually.of_forall fun x ↦ by
          have h1 := hh_b (symmTruncEReal R (uSeq (S.φ n) x))
          have h2 := hh_b (symmTruncEReal R (S.u x))
          exact (abs_sub _ _).trans (by linarith))
        (hTr_ae.mono fun x hx ↦ by
          simpa using (hh_cd.continuous.continuousAt.tendsto.comp hx).sub
            (tendsto_const_nhds (x := h (symmTruncEReal R (S.u x)))))
    have hsum_t : Tendsto (fun n ↦ eLpNorm (fun x ↦ Vn n x - V x)
        (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (ha.add hb).add hc) (fun _ ↦ zero_le) (fun n ↦ ?_)
      let F1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
        (deriv h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x) •
          (renormGradTrunc (huSeq (S.φ n)) R x - S.gradTrunc R x)
      let F2 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
        ((deriv h (symmTruncEReal R (uSeq (S.φ n) x)) - deriv h (symmTruncEReal R (S.u x))) * φ x) •
          S.gradTrunc R x
      let F3 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
        (h (symmTruncEReal R (uSeq (S.φ n) x)) - h (symmTruncEReal R (S.u x))) • gradPhi x
      have hdecomp : (fun x ↦ Vn n x - V x) = (F1 + F2) + F3 := by
        funext x; dsimp only [Vn, V, F1, F2, F3, Pi.add_apply]
        rw [smul_sub, sub_mul, sub_smul, sub_smul]; abel
      have h12 : eLpNorm (F1 + F2) (ENNReal.ofReal p) (volume.restrict Ω) ≤
          eLpNorm F1 (ENNReal.ofReal p) (volume.restrict Ω) +
          eLpNorm F2 (ENNReal.ofReal p) (volume.restrict Ω) := eLpNorm_add_le hpE_ge
      have h123 : eLpNorm ((F1 + F2) + F3) (ENNReal.ofReal p) (volume.restrict Ω) ≤
          eLpNorm (F1 + F2) (ENNReal.ofReal p) (volume.restrict Ω) +
          eLpNorm F3 (ENNReal.ofReal p) (volume.restrict Ω) := eLpNorm_add_le hpE_ge
      rw [hdecomp]
      exact h123.trans (add_le_add h12 le_rfl)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsum_t
  have hg_sub : Tendsto (fun n ↦ (eLpNorm (fun x ↦ gSeq (S.φ n) x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (hg_conv.comp S.strictMono_φ.tendsto_atTop)
  have hgn_lp' : ∀ n, MemLp (gSeq (S.φ n)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) :=
    fun n ↦ (isSignedCapacityDecomp_iff.mp (huSeq (S.φ n)).2.1).2.2.2.2.2.2.2.2.2.2.1
  have h1 : Tendsto (fun n ↦ ∫ x in Ω, ⟪Vn n x - V x, gSeq (S.φ n) x - g x⟫_ℝ ∂volume)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hVn_conv.mul hg_sub)
    rw [Real.norm_eq_abs]
    exact abs_integral_inner_le_eLpNorm_mul hp1 ((hVn_lp n).sub hV_lp) ((hgn_lp' n).sub hg_lp)
  have h2 : Tendsto (fun n ↦ ∫ x in Ω, ⟪Vn n x - V x, g x⟫_ℝ ∂volume) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using hVn_conv.mul_const (eLpNorm g (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict Ω)).toReal)
    rw [Real.norm_eq_abs]
    exact abs_integral_inner_le_eLpNorm_mul hp1 ((hVn_lp n).sub hV_lp) hg_lp
  have h3 : Tendsto (fun n ↦ ∫ x in Ω, ⟪V x, gSeq (S.φ n) x - g x⟫_ℝ ∂volume) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using hg_sub.const_mul (eLpNorm V (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal)
    rw [Real.norm_eq_abs]
    exact abs_integral_inner_le_eLpNorm_mul hp1 hV_lp ((hgn_lp' n).sub hg_lp)
  have hsplit : ∀ n, (∫ x in Ω, ⟪Vn n x, gSeq (S.φ n) x⟫_ℝ ∂volume) =
      (∫ x in Ω, ⟪V x, g x⟫_ℝ ∂volume) +
      (∫ x in Ω, ⟪Vn n x - V x, gSeq (S.φ n) x - g x⟫_ℝ ∂volume) +
      (∫ x in Ω, ⟪Vn n x - V x, g x⟫_ℝ ∂volume) +
      (∫ x in Ω, ⟪V x, gSeq (S.φ n) x - g x⟫_ℝ ∂volume) := fun n ↦ by
    have hi0 : Integrable (fun x ↦ ⟪V x, g x⟫_ℝ) (volume.restrict Ω) :=
      integrable_inner_of_memLp hp1 hV_lp hg_lp
    have hi1 : Integrable (fun x ↦ ⟪Vn n x - V x, gSeq (S.φ n) x - g x⟫_ℝ) (volume.restrict Ω) :=
      integrable_inner_of_memLp hp1 ((hVn_lp n).sub hV_lp) ((hgn_lp' n).sub hg_lp)
    have hi2 : Integrable (fun x ↦ ⟪Vn n x - V x, g x⟫_ℝ) (volume.restrict Ω) :=
      integrable_inner_of_memLp hp1 ((hVn_lp n).sub hV_lp) hg_lp
    have hi3 : Integrable (fun x ↦ ⟪V x, gSeq (S.φ n) x - g x⟫_ℝ) (volume.restrict Ω) :=
      integrable_inner_of_memLp hp1 hV_lp ((hgn_lp' n).sub hg_lp)
    have hi01 : Integrable (fun x ↦ ⟪V x, g x⟫_ℝ + ⟪Vn n x - V x, gSeq (S.φ n) x - g x⟫_ℝ)
        (volume.restrict Ω) := hi0.add hi1
    have hi012 : Integrable (fun x ↦ (⟪V x, g x⟫_ℝ + ⟪Vn n x - V x, gSeq (S.φ n) x - g x⟫_ℝ) +
        ⟪Vn n x - V x, g x⟫_ℝ) (volume.restrict Ω) := hi01.add hi2
    rw [← integral_add hi0 hi1, ← integral_add hi01 hi2, ← integral_add hi012 hi3]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
      simp only [inner_sub_left, inner_sub_right]; ring
  change Tendsto (fun n ↦ ∫ x in Ω, ⟪Vn n x, gSeq (S.φ n) x⟫_ℝ ∂volume) atTop
    (𝓝 (∫ x in Ω, ⟪V x, g x⟫_ℝ ∂volume))
  simp_rw [hsplit]
  simpa using ((tendsto_const_nhds.add h1).add h2).add h3

/-- Limit compact-support renormalized equation along a `StrongTruncLimit`. -/
public theorem toRenormLimit_renorm_compact {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    (S : StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq)
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hdLim : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hh_cd : ContDiff ℝ 1 h)
    (hh_zero : ∀ t, R ≤ |t| → h t = 0)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p Ω φ gradPhi) {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_b : ∀ x, |φ x| ≤ Mφ) :
    (∫ x in Ω, h (symmTruncEReal R (S.u x)) *
        ⟪pLaplaceVec p (S.gradTrunc R x), gradPhi x⟫_ℝ ∂volume) +
      (∫ x in Ω, deriv h (symmTruncEReal R (S.u x)) * φ x *
        ‖S.gradTrunc R x‖ ^ p ∂volume) =
    (∫ x in Ω, h (symmTruncEReal R (S.u x)) * φ x ∂μ₀Pos) -
      (∫ x in Ω, h (symmTruncEReal R (S.u x)) * φ x ∂μ₀Neg) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  rcases isSignedCapacityDecomp_iff.mp hdLim with
    ⟨_, _, _, _, _, _, _, _, _, hf_int, hg_lp, _⟩
  obtain ⟨Mh0, hMh0⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hh_cd.continuous.continuousOn
  obtain ⟨Dh0, hDh0⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (hh_cd.continuous_deriv le_rfl).continuousOn
  set Mh := max Mh0 0
  set Dh := max Dh0 0
  have hMh_nn : 0 ≤ Mh := le_max_right _ _
  have hDh_nn : 0 ≤ Dh := le_max_right _ _
  have hh_b : ∀ t, |h t| ≤ Mh := fun t ↦ by
    by_cases ht : |t| ≤ R
    · have hb : |h t| ≤ Mh0 := by simpa only [Real.norm_eq_abs] using hMh0 t (abs_le.mp ht)
      exact hb.trans (le_max_left _ _)
    · rw [hh_zero t (le_of_not_ge ht), abs_zero]; exact hMh_nn
  have hh_db : ∀ t, |deriv h t| ≤ Dh := fun t ↦ by
    by_cases ht : |t| ≤ R
    · have hb : |deriv h t| ≤ Dh0 := by simpa only [Real.norm_eq_abs] using hDh0 t (abs_le.mp ht)
      exact hb.trans (le_max_left _ _)
    · push Not at ht
      have heq : h =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
        exact hh_zero s hs.le
      rw [heq.deriv_eq, deriv_const, abs_zero]; exact hDh_nn
  have hφ_lp := (hasWeakDirichletGrad_iff.mp hφ).2.1
  have hgφ_lp := (hasWeakDirichletGrad_iff.mp hφ).2.2.1
  obtain ⟨hTr_ae, hTr_meas, hTrU_meas⟩ := trunc_tendsto_and_meas S hR
  have hT1 := tendsto_integral_comp_flux_inner hp1 hΩ S hR hh_cd hMh_nn hh_b hgφ_lp
  have hT2 := tendsto_integral_deriv_comp_norm_rpow hp1 hΩ S hR hh_cd hDh_nn hh_db
    hφ_lp.aestronglyMeasurable hφ_b
  have hT3 : Tendsto (fun n ↦ ∫ x in Ω, fSeq (S.φ n) x *
        (h (symmTruncEReal R (uSeq (S.φ n) x)) * φ x) ∂volume) atTop
      (𝓝 (∫ x in Ω, f x * (h (symmTruncEReal R (S.u x)) * φ x) ∂volume)) :=
    tendsto_integral_mul_of_weakL1_ae
      (fun n ↦ (isSignedCapacityDecomp_iff.mp (huSeq (S.φ n)).2.1).2.2.2.2.2.2.2.2.2.1)
      hf_int (fun ψ hψm hψb ↦ (hf_weak ψ hψm hψb).comp S.strictMono_φ.tendsto_atTop)
      (fun n ↦ (hh_cd.continuous.measurable.comp (hTr_meas n)).aestronglyMeasurable.mul
        hφ_lp.aestronglyMeasurable)
      ((hh_cd.continuous.measurable.comp hTrU_meas).aestronglyMeasurable.mul
        hφ_lp.aestronglyMeasurable)
      (by positivity : 0 ≤ Mh * Mφ)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [abs_mul]; exact mul_le_mul (hh_b _) (hφ_b x) (abs_nonneg _) hMh_nn)
      (Eventually.of_forall fun x ↦ by
        rw [abs_mul]; exact mul_le_mul (hh_b _) (hφ_b x) (abs_nonneg _) hMh_nn)
      (hTr_ae.mono fun x hx ↦ (hh_cd.continuous.continuousAt.tendsto.comp hx).mul_const (φ x))
  have hT4 := tendsto_integral_comp_grad_inner_g hp1 hΩ S hg_lp hg_conv hR hh_cd hMh_nn hDh_nn
    hh_b hh_db hφ_lp.aestronglyMeasurable hgφ_lp hMφ hφ_b
  let V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
    (deriv h (symmTruncEReal R (S.u x)) * φ x) • S.gradTrunc R x +
      h (symmTruncEReal R (S.u x)) • gradPhi x
  have hlim_fg : (∫ x in Ω, h (symmTruncEReal R (S.u x)) *
        ⟪pLaplaceVec p (S.gradTrunc R x), gradPhi x⟫_ℝ ∂volume) +
      (∫ x in Ω, deriv h (symmTruncEReal R (S.u x)) * φ x * ‖S.gradTrunc R x‖ ^ p ∂volume) =
      (∫ x in Ω, f x * (h (symmTruncEReal R (S.u x)) * φ x) ∂volume) +
      (∫ x in Ω, ⟪V x, g x⟫_ℝ ∂volume) := by
    refine tendsto_nhds_unique (hT1.add hT2) ((hT3.add hT4).congr fun n ↦ ?_)
    exact (renorm_mul_comp_compact (huSeq (S.φ n))
      hp1 hΩ hΩb hR hh_cd hh_zero hφ hMφ hφ_b).symm
  have hprod_hw : HasWeakDirichletGrad p Ω (fun x ↦ h (symmTruncEReal R (S.u x)) * φ x)
      (Ω.indicator V) :=
    hasWeakDirichletGrad_mul_comp_contDiff hp1 hΩ hΩb (S.hasWeakDirichletGrad_trunc R hR) hφ
      hh_cd hMh_nn hDh_nn hMφ hh_b hh_db hφ_b
  have hpair := signedCapacityDecomp_pairing_of_hasWeakDirichletGrad hp1 hdLim hprod_hw
    (by positivity : 0 ≤ Mh * Mφ) (fun x ↦ by
      rw [abs_mul]; exact mul_le_mul (hh_b _) (hφ_b x) (abs_nonneg _) hMh_nn)
  have hVg : ∫ x in Ω, ⟪Ω.indicator V x, g x⟫_ℝ ∂volume = ∫ x in Ω, ⟪V x, g x⟫_ℝ ∂volume :=
    setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ by rw [indicator_of_mem hxΩ]
  rw [hVg] at hpair
  linarith

/-- Constructs `RenormLimit` from a `StrongTruncLimit` by passing to the limit `n → ∞` in
`renorm_mul_comp_compact` and eliminating `(f, g)` via
`signedCapacityDecomp_pairing_of_hasWeakDirichletGrad`. -/
@[expose] public noncomputable def toRenormLimit {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    (S : StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq)
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hdLim : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0)) :
    RenormLimit p Ω μ₀Pos μ₀Neg where
  u := S.u
  gradU := S.gradU
  gradTrunc := S.gradTrunc
  meas_u := S.meas_u
  zero_compl_u := S.zero_compl_u
  ae_finite_u := S.ae_finite_u
  aestronglyMeasurable_gradU := S.aestronglyMeasurable_gradU
  hasWeakDirichletGrad_trunc := S.hasWeakDirichletGrad_trunc
  gradTrunc_ae := S.gradTrunc_ae
  gradTrunc_ae_strict := S.gradTrunc_ae_strict
  finite_μ₀Pos := (isSignedCapacityDecomp_iff.mp hdLim).1
  finite_μ₀Neg := (isSignedCapacityDecomp_iff.mp hdLim).2.1
  diffuse_μ₀Pos := (isSignedCapacityDecomp_iff.mp hdLim).2.2.2.2.1
  diffuse_μ₀Neg := (isSignedCapacityDecomp_iff.mp hdLim).2.2.2.2.2.1
  renorm_compact := toRenormLimit_renorm_compact hp1 hΩ hΩb huSeq S hdLim hf_weak hg_conv

/-- The underlying function of `toRenormLimit` coincides with `S.u`. -/
@[simp] public theorem toRenormLimit_u {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    (S : StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq)
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hdLim : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0)) :
    (toRenormLimit hp1 hΩ hΩb huSeq S hdLim hf_weak hg_conv).u = S.u := rfl

/-- The generalized gradient of `toRenormLimit` coincides with `S.gradU`. -/
@[simp] public theorem toRenormLimit_gradU {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    (S : StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq)
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hdLim : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0)) :
    (toRenormLimit hp1 hΩ hΩb huSeq S hdLim hf_weak hg_conv).gradU = S.gradU := rfl

/-- The truncation gradients of `toRenormLimit` coincide with `S.gradTrunc`. -/
@[simp] public theorem toRenormLimit_gradTrunc {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    (S : StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq)
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hdLim : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0)) :
    (toRenormLimit hp1 hΩ hΩb huSeq S hdLim hf_weak hg_conv).gradTrunc = S.gradTrunc := rfl

end LimitDataSection

end TauCeti.PDE
