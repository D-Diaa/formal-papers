/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness
public import TauCeti.Analysis.PDE.Regularity.HolderContinuity
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecificLimits.DecayIteration
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.EssSup
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# De Giorgi continuity for divergence-form right-hand sides

This module extends De Giorgi's interior regularity theory on `EuclideanSpace ℝ ι` (`Nonempty ι`)
with an additive Haar measure `mu` to weak solutions `u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = -div F`
(`a(u, v) = -∫_Ω ⟪F, ∇v⟫`) with measurable uniformly elliptic coefficients `a` and `F ∈ L^q`
locally for `q > max(2, card ι)`.

The architecture mirrors `TauCeti.Analysis.PDE.Regularity.Inhomogeneous`:
1. On each ball `B = B(x₀, ρ) ⊆ Ω`, solve the Dirichlet subproblem `w ∈ H¹₀(B)` with datum
   `-div F` and bound `|w|` via Stampacchia's divergence estimate
   `TauCeti.PDE.exists_ae_abs_value_le_mul_div_mul_rpow_divergence` (exponent `1 - n/q > 0`).
2. Transfer homogeneous De Giorgi local boundedness and oscillation decay to `u = h + w`.
3. Iterate the oscillation step to obtain local Hölder continuity and continuity of the precise
   representative `preciseRepresentative mu (W1p.value u)` on `Ω`.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Matrix Metric Module Set TopologicalSpace
open TauCeti.MeasureTheory
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

namespace PDE

/-! ### Splitting off a divergence-form right-hand side on a ball -/

/-- Existence and uniqueness of a weak Dirichlet solution `w ∈ H¹₀(Ω)` to `-∂ᵢ(aⁱʲ ∂ⱼw) = -div F`
on any finite-measure open set `Ω` when `F ∈ L²(Ω)`. -/
theorem UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_neg_setIntegral_inner
    [Nonempty ι] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hOmega : mu Omega ≠ ∞)
    (hF : MemLp F 2 (mu.restrict Omega)) :
    ∃! w : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (w : W1p mu Omega 2) (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  set ν := mu.restrict (Omega : Set (EuclideanSpace ℝ ι))
  obtain ⟨P, hPfin, hP⟩ : ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ v : W1p0 mu Omega 2,
      eLpNorm (W1p.value (v : W1p mu Omega 2)) 2 ν ≤ P * ‖W1p.gradient (v : W1p mu Omega 2)‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfin, sub_zero]; positivity) hOmega), fun v ↦
      W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (mu := mu) (q := 2)
        ENNReal.ofNat_ne_top hOmega le_rfl (δ := 0) (by simp) (by rw [hfin]; positivity) v.2⟩
  have hPR : ∀ v : W1p0 mu Omega 2,
      ‖W1p.value (v : W1p mu Omega 2)‖ ≤ P.toReal * ‖W1p.gradient (v : W1p mu Omega 2)‖ :=
    fun v ↦ by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top hPfin eNorm_ne_top) (hP v)
      rwa [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def] at this
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
    h.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ h.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hlower : ∀ w : W1p0 mu Omega 2, lam / (P.toReal ^ 2 + 1) * ‖w‖ ^ 2 ≤
      energyFormH1 a 0 0 (w : W1p mu Omega 2) (w : W1p mu Omega 2) := fun w ↦
    h.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0) (gamma := 0)
      ha aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (hPR w)
  have hcoer : IsCoercive (energyFormH1L0 hcoeff) :=
    isCoercive_energyFormH1L0 hcoeff (by have := h.pos; positivity) hlower
  let ℓ : StrongDual ℝ (W1p0 mu Omega 2) :=
    -((innerSL ℝ hF.toLp).comp
      (W1p.gradientL.comp (w1p0Submodule mu Omega 2).toSubmodule.subtypeL))
  have hℓ (v : W1p0 mu Omega 2) :
      ℓ v = -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
    simp only [ℓ, neg_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, W1p.gradientL_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      L2.inner_def, neg_inj]
    refine integral_congr_ae (hF.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
  simpa only [energyFormH1L0_apply, hℓ] using hcoer.existsUnique_forall_eq ℓ

/-- On a ball `B(x₀, ρ) ⊆ Ω`, a weak solution `u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = -div F` with
`F ∈ L^q(B(x₀, ρ))` (`q > 2`, `q > card ι`) splits as `u = h + w` with `h` homogeneous on `B`
and `|u - h| ≤ K ρ^(1 - n/q) ‖F‖_{L^q(B)} / λ` almost everywhere on `B`. -/
theorem exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_divergence_divergence_regul [Nonempty ι]
    {q : ℝ≥0}
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp F q (mu.restrict (ball x₀ ρ)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < ρ → ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∃ h : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a 0 0 h (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value h x| ≤
          K * ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
            (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal / lam := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨C, hC, hstamp⟩ := exists_ae_abs_value_le_mul_div_mul_rpow_divergence (mu := mu) hq hqn
  set e : ℝ := n⁻¹ - (q : ℝ)⁻¹
  refine ⟨C * mu.real (ball (0 : EuclideanSpace ℝ ι) 1) ^ e,
    mul_pos hC (Real.rpow_pos_of_pos (measureReal_ball_pos _ _ one_pos) _), ?_⟩
  intro Omega a lam Lam F u x₀ ρ h ha hF hu hρ hball
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ ρ, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have hBfin : mu (B : Set (EuclideanSpace ℝ ι)) ≠ ∞ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hBfin
  have hBell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam := h.mono_set hball
  have hBmeas : AEStronglyMeasurable a (mu.restrict B) :=
    ha.mono_measure (Measure.restrict_mono hball le_rfl)
  have hF2 : MemLp F 2 (mu.restrict B) := hF.mono_exponent (by exact_mod_cast hq.le)
  obtain ⟨w, hw, -⟩ :=
    hBell.existsUnique_forall_energyFormH1_eq_neg_setIntegral_inner hBmeas hBfin hF2
  have hwbound := hstamp (Omega := B) (c := 0) (gamma := 0) hBfin hBell hBmeas
    aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hF hw
  have huB := energyFormH1_restrictL_eq_neg_setIntegral_inner hB hu
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
    hBell.upper_nonneg hBmeas aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ hBell.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  refine ⟨W1p.restrictL hB u - (w : W1p mu B 2), fun v ↦ ?_, ?_⟩
  · rw [energyFormH1_sub_left hcoeff, huB v, hw v, sub_self]
  have hmeas : mu.real (ball x₀ ρ) ^ e =
      ρ ^ (1 - n / q) * mu.real (ball (0 : EuclideanSpace ℝ ι) 1) ^ e := by
    rw [Measure.addHaar_real_ball_of_pos _ _ hρ, finrank_euclideanSpace,
      Real.mul_rpow (by positivity) measureReal_nonneg, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 2
    simp only [e, n]
    field_simp
  filter_upwards [hwbound, W1p.value_sub_ae (W1p.restrictL hB u) (w : W1p mu B 2),
    W1p.value_restrictL_ae hB u] with x hx hxs hxr
  rw [hxs, Pi.sub_apply, hxr, sub_sub_cancel]
  refine hx.trans_eq ?_
  simp only [B, Opens.coe_mk, hmeas]
  ring

/-! ### Local boundedness and oscillation decay -/

/-- Local boundedness of weak solutions of `-∂ᵢ(aⁱʲ ∂ⱼu) = -div F` with `F ∈ L^q(B(x₀, R))`,
`q > max(2, card ι)`. -/
theorem exists_ae_abs_value_le_mul_add_of_divergence_memLp [Nonempty ι] {lam Lam : ℝ} {q : ℝ≥0}
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          R ^ (1 - (Fintype.card ι : ℝ) / q) *
            (eLpNorm F q (mu.restrict (ball x₀ R))).toReal / lam) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨K, hK, hsplit⟩ :=
    exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_divergence_divergence_regul
    (mu := mu) hq hqn
  obtain ⟨D₀, hD₀, hbound⟩ := exists_ae_abs_value_le_mul_rpow_mul_sqrt_setIntegral
    (mu := mu) (lam := lam) (Lam := Lam)
  set ω := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
  refine ⟨max (√2 * D₀) ((√2 * D₀ * √ω + 1) * K), lt_max_of_lt_left (by positivity), ?_⟩
  intro Omega a F u x₀ R h ha hF hu hR hball
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  obtain ⟨g, hg, hug⟩ := hsplit h ha hF hu hR hball
  set W := K * R ^ (1 - n / q) * (eLpNorm F q (mu.restrict (ball x₀ R))).toReal / lam
  have hgbound := hbound (Omega := B) (h.mono_set hball)
    (ha.mono_measure (Measure.restrict_mono hball le_rfl)) hg hR (subset_refl _)
  have : IsFiniteMeasure (mu.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hsqrt := TauCeti.MeasureTheory.sqrt_integral_sq_le_of_ae_abs_sub_le
    (((Lp.memLp (W1p.value u)).integrable_sq).mono_measure (Measure.restrict_mono hball le_rfl))
    (hug.mono fun x hx ↦ hx)
  rw [measureReal_restrict_apply_univ, Measure.sqrt_addHaar_real_ball mu x₀ hR,
    finrank_euclideanSpace] at hsqrt
  have hR' : R ^ (-n / 2) * R ^ (n / 2) = 1 := by
    rw [← Real.rpow_add hR, neg_div, neg_add_cancel, Real.rpow_zero]
  filter_upwards [hgbound, ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (half_le_self hR.le)) hug] with x hx hxu
  set Q := R ^ (-n / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu)
  set P := R ^ (1 - n / q) * (eLpNorm F q (mu.restrict (ball x₀ R))).toReal / lam
  have hP : 0 ≤ P := by have := h.pos; positivity
  have hWP : W = K * P := by simp only [W, P]; ring
  calc |W1p.value u x| ≤ |W1p.value g x| + |W1p.value u x - W1p.value g x| := by
        simpa using abs_add_le (W1p.value g x) (W1p.value u x - W1p.value g x)
    _ ≤ D₀ * R ^ (-n / 2) * √(∫ x in ball x₀ R, W1p.value g x ^ 2 ∂mu) + W :=
        add_le_add hx hxu
    _ ≤ D₀ * R ^ (-n / 2) * (√2 * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          √2 * W * (R ^ (n / 2) * √ω)) + W := by gcongr
    _ = √2 * D₀ * Q + (√2 * D₀ * √ω + 1) * K * P := by
        rw [hWP]
        linear_combination (√2 * D₀ * K * P * √ω) * hR'
    _ ≤ max (√2 * D₀) ((√2 * D₀ * √ω + 1) * K) * Q +
          max (√2 * D₀) ((√2 * D₀ * √ω + 1) * K) * P := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := by ring

/-- One step of oscillation decay for `-∂ᵢ(aⁱʲ ∂ⱼu) = -div F` with `F ∈ L^q(B(x₀, ρ))`. -/
theorem exists_essSup_sub_essInf_le_mul_rpow_mul_add_of_divergence_memLp [Nonempty ι]
    {lam Lam : ℝ} {q : ℝ≥0} (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ α C K : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ 0 < K ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
        {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
        {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {ρ s M : ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        MemLp F q (mu.restrict (ball x₀ ρ)) →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
        0 < s → s ≤ ρ → ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        (∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x| ≤ M) →
        essSup (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ s)) -
            essInf (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ s)) ≤
          C * (s / ρ) ^ α *
              (essSup (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ ρ)) -
                essInf (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ ρ))) +
            K * ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal / lam := by
  obtain ⟨α₀, C₀, hα₀, hα₀1, hC₀, hpow⟩ := exists_ae_value_mem_Icc_add_mul_rpow_mul_sub
    (mu := mu) (lam := lam) (Lam := Lam)
  obtain ⟨K, hK, hsplit⟩ :=
    exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_divergence_divergence_regul
    (mu := mu) hq hqn
  refine ⟨α₀, C₀, (2 * C₀ + 2) * K, hα₀, hα₀1, hC₀, by positivity, ?_⟩
  intro Omega a F u x₀ ρ s M h ha hF hu hs hsρ hball hM
  have hρ : 0 < ρ := hs.trans_le hsρ
  have : (ae (mu.restrict (ball x₀ s))).NeBot :=
    ae_restrict_neBot.2 (measure_ball_pos mu x₀ hs).ne'
  obtain ⟨g, hg, hug⟩ := hsplit h ha hF hu hρ hball
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = K * ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
      (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal / lam := ⟨_, rfl⟩
  rw [← hWdef] at hug
  have hW0 : 0 ≤ W := by rw [hWdef]; have := h.pos; positivity
  set m := essInf (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ ρ))
  set m₁ := essSup (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ ρ))
  have hgI : ∀ᵐ x ∂mu.restrict (ball x₀ ρ), W1p.value g x ∈ Icc (m - W) (m₁ + W) := by
    filter_upwards [ae_le_essSup (isBoundedUnder_of_eventually_le (a := M)
        (hM.mono fun _ hx ↦ (abs_le.1 hx).2)),
      ae_essInf_le (isBoundedUnder_of_eventually_ge (a := -M)
        (hM.mono fun _ hx ↦ (abs_le.1 hx).1)), hug] with x hx₁ hx₂ hxg
    rw [abs_le] at hxg
    exact ⟨by linarith only [hx₂, hxg.2], by linarith only [hx₁, hxg.1]⟩
  obtain ⟨m', hm'⟩ := hpow (Omega := ⟨ball x₀ ρ, isOpen_ball⟩) (h.mono_set hball)
    (ha.mono_measure (Measure.restrict_mono hball le_rfl)) hg hs hsρ (subset_refl _) hgI
  have hosc := essSup_sub_essInf_le (f := (W1p.value u : EuclideanSpace ℝ ι → ℝ))
    (ν := mu.restrict (ball x₀ s)) (m := m' - W)
    (L := C₀ * (s / ρ) ^ α₀ * (m₁ + W - (m - W)) + 2 * W) <| by
    filter_upwards [hm', ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hsρ) hug]
      with x hx hxg
    rw [abs_le] at hxg
    exact ⟨by linarith only [hx.1, hxg.1], by linarith only [hx.2, hxg.2]⟩
  have hsρ1 : C₀ * (s / ρ) ^ α₀ ≤ C₀ :=
    mul_le_of_le_one_right hC₀.le
      (Real.rpow_le_one (by positivity) ((div_le_one hρ).2 hsρ) hα₀.le)
  calc _ ≤ C₀ * (s / ρ) ^ α₀ * (m₁ + W - (m - W)) + 2 * W := hosc
    _ = C₀ * (s / ρ) ^ α₀ * (m₁ - m) + (2 * (C₀ * (s / ρ) ^ α₀) + 2) * W := by ring
    _ ≤ C₀ * (s / ρ) ^ α₀ * (m₁ - m) + (2 * C₀ + 2) * W := by gcongr
    _ = _ := by rw [hWdef]; ring

/-- Interior oscillation estimate for `-∂ᵢ(aⁱʲ ∂ⱼu) = -div F` with `F ∈ L^q(B(x₀, R))`. -/
theorem exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_divergence_memLp [Nonempty ι]
    {lam Lam : ℝ} {q : ℝ≥0} (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
        {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
        {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R s : ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        MemLp F q (mu.restrict (ball x₀ R)) →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
        0 < s → s ≤ R / 2 → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∃ m' : ℝ, ∀ᵐ x ∂mu.restrict (ball x₀ s), W1p.value u x ∈ Icc m' (m' + C * (s / R) ^ α *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal / lam)) := by
  obtain ⟨α₀, C₀, K, hα₀, hα₀1, hC₀, hK, hosc⟩ :=
    exists_essSup_sub_essInf_le_mul_rpow_mul_add_of_divergence_memLp
      (mu := mu) (lam := lam) (Lam := Lam) hq hqn
  obtain ⟨D, hD, hloc⟩ := exists_ae_abs_value_le_mul_add_of_divergence_memLp
    (mu := mu) (lam := lam) (Lam := Lam) hq hqn
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = 1 - (Fintype.card ι : ℝ) / q := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) < q := by linarith
  have hγ : 0 < γ := hγdef ▸ sub_pos.2 ((div_lt_one hq0).2 hqn)
  obtain ⟨β, C, hβ, hβα, hC, hiter⟩ := exists_le_mul_rpow_of_essOsc_step hα₀ hC₀.le hK.le hD.le hγ
  refine ⟨β, C, hβ, hβα.le.trans hα₀1, hC, ?_⟩
  intro Omega a F u x₀ R s h ha hF hu hs hsR hball
  rw [← hγdef]
  have hR : 0 < R := by linarith only [hs, hsR]
  have hlam := h.pos
  obtain ⟨Fnorm, hFdef⟩ : ∃ Fnorm : ℝ,
      Fnorm = (eLpNorm F q (mu.restrict (ball x₀ R))).toReal / lam := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ,
      Q = R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) := ⟨_, rfl⟩
  obtain ⟨M₀, hM₀def⟩ : ∃ M₀ : ℝ, M₀ = D * (Q + R ^ γ * Fnorm) := ⟨_, rfl⟩
  have hM : ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤ M₀ := by
    filter_upwards [hloc h ha hF hu hR hball] with x hx
    exact hx.trans_eq (by rw [hM₀def, hQdef, hFdef, hγdef]; ring)
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ, φ = fun ρ ↦
      essSup (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ ρ)) -
        essInf (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ ρ)) := ⟨_, rfl⟩
  have hMρ : ∀ ρ, ρ ≤ R / 2 → ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x| ≤ M₀ :=
    fun ρ hρ ↦ ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρ) hM
  obtain ⟨hφ0, hmono, hφR₁⟩ := essSup_sub_essInf_nonneg_monotoneOn_ball (mu := mu) x₀
    (φ := φ) (fun ρ ↦ by rw [hφdef]) (half_pos hR) hM
  have hstep : ∀ s ρ, 0 < s → s ≤ ρ → ρ ≤ R / 2 →
      φ s ≤ C₀ * (s / ρ) ^ α₀ * φ ρ + K * ρ ^ γ * Fnorm := by
    intro s ρ hs hsρ hρR₁
    have hρ : 0 < ρ := hs.trans_le hsρ
    have hρR : ball x₀ ρ ⊆ ball x₀ R := ball_subset_ball (hρR₁.trans (half_le_self hR.le))
    have hFρ : (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal / lam ≤ Fnorm := hFdef ▸
      div_le_div_of_nonneg_right
        (lpNorm_mono_measure hF (Measure.restrict_mono hρR le_rfl)) hlam.le
    calc φ s ≤ C₀ * (s / ρ) ^ α₀ * φ ρ +
          K * ρ ^ γ * ((eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal / lam) := by
          simpa only [hφdef, hγdef, add_zero, mul_div_assoc] using
            hosc h ha (hF.mono_measure (Measure.restrict_mono hρR le_rfl)) hu hs hsρ
              (hρR.trans hball) (hMρ ρ hρR₁)
      _ ≤ _ := by gcongr
  have hφs := hiter hs hsR (by rw [hQdef]; positivity) (by rw [hFdef]; positivity) hmono hφ0
    (hM₀def ▸ hφR₁) hstep
  obtain ⟨hb₁, hb₂⟩ :=
    isBoundedUnder_le_abs.mp (isBoundedUnder_of_eventually_le (hMρ s hsR))
  rw [← hQdef, mul_div_assoc, ← hFdef]
  rw [hφdef] at hφs
  refine ⟨essInf (W1p.value u : EuclideanSpace ℝ ι → ℝ) (mu.restrict (ball x₀ s)), ?_⟩
  filter_upwards [ae_le_essSup hb₁, ae_essInf_le hb₂] with x hx₁ hx₂
  exact ⟨hx₂, by linarith only [hφs, hx₁]⟩

/-! ### Hölder continuity and interior continuity for divergence-form RHS -/

omit [DecidableEq ι] in
private theorem scaled_norm_ball_le_divergence
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {u : W1p mu Omega 2} {lam R : ℝ} {q : ℝ≥0}
    {x : EuclideanSpace ℝ ι} (hlam : 0 < lam) (hR : 0 ≤ R)
    (hF : MemLp F q (mu.restrict Omega))
    (hball : ball x R ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in ball x R, W1p.value u y ^ 2 ∂mu) +
        R ^ (1 - (Fintype.card ι : ℝ) / q) * (eLpNorm F q (mu.restrict (ball x R))).toReal / lam ≤
      R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
        R ^ (1 - (Fintype.card ι : ℝ) / q) * (eLpNorm F q (mu.restrict Omega)).toReal / lam := by
  gcongr
  · exact ae_of_all _ fun y ↦ sq_nonneg _
  · exact (Lp.memLp (W1p.value u)).integrable_sq
  · exact hF.eLpNorm_ne_top

/-- **De Giorgi's theorem with a divergence-form right-hand side**: if `u ∈ H¹(Ω)` solves
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div F` with `F ∈ L^q(Ω)` (`q > max(2, card ι)`), then its precise representative
is Hölder continuous on every set `K` whose closed `R`-thickening lies in `Ω`. -/
theorem exists_holderOnWith_preciseRepresentative_of_divergence_memLp [Nonempty ι] {lam Lam : ℝ}
    {q : ℝ≥0} (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
        {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
        {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) →
        MemLp F q (mu.restrict Omega) →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
        0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
          HolderOnWith (C * R ^ (-(α : ℝ)) *
            (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
              R ^ (1 - (Fintype.card ι : ℝ) / q) *
                (eLpNorm F q (mu.restrict Omega)).toReal / lam)).toNNReal α
            (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α, C₀, hα, hα1, hC₀, hosc⟩ :=
    exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_divergence_memLp
      (mu := mu) (lam := lam) (Lam := Lam) hq hqn
  obtain ⟨D, hD, hbound⟩ := exists_ae_abs_value_le_mul_add_of_divergence_memLp
    (mu := mu) (lam := lam) (Lam := Lam) hq hqn
  lift α to ℝ≥0 using hα.le
  refine ⟨α, max C₀ (4 * D), NNReal.coe_pos.1 hα, NNReal.coe_le_one.1 hα1,
    lt_max_of_lt_left hC₀, ?_⟩
  intro Omega a F u K R h ha hF hu hR hRK
  have hlam := h.pos
  have hKΩ : K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := (self_subset_cthickening K).trans hRK
  have hball : ∀ x ∈ K, ball x R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := fun x hx ↦
    (ball_subset_thickening hx R).trans ((thickening_subset_cthickening R K).trans hRK)
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N =
      R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
        R ^ (1 - (Fintype.card ι : ℝ) / q) * (eLpNorm F q (mu.restrict Omega)).toReal / lam :=
    ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hNdef]; positivity
  have hN := fun x (hx : x ∈ K) ↦
    (scaled_norm_ball_le_divergence (mu := mu) (u := u) hlam hR.le hF (hball x hx)).trans_eq
      hNdef.symm
  have hFx : ∀ x ∈ K, MemLp F q (mu.restrict (ball x R)) := fun x hx ↦
    hF.mono_measure (Measure.restrict_mono (hball x hx) le_rfl)
  have hint : ∀ x ∈ K, IntegrableAtFilter (W1p.value u) (𝓝 x) mu := fun x hx ↦
    W1p.integrableAtFilter_value_of_mem u (hKΩ hx)
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, (C : ℝ) = C₀ * N / R ^ (α : ℝ) / 2 := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, (M : ℝ) = D * N := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, (ρ : ℝ) = R / 2 := ⟨⟨_, by positivity⟩, rfl⟩
  refine (holderOnWith_preciseRepresentative (C := C) (M := M) (ρ := ρ)
    (NNReal.coe_pos.1 hα) (NNReal.coe_pos.1 (hρ ▸ half_pos hR)) hint
    (fun x hx s hs hsR ↦ ?_) (fun x hx ↦ ?_)).mono_const ?_
  · rw [hρ] at hsR
    obtain ⟨m', hm'⟩ := hosc h ha (hFx x hx) hu hs hsR (hball x hx)
    have hL := Real.mul_rpow_div_mul_le_two_mul (α := (α : ℝ)) hC₀.le hs.le hR (hN x hx) hC
    refine ⟨m' + C * s ^ (α : ℝ), ?_⟩
    filter_upwards [hm'] with y hy
    rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rw [hρ]
    filter_upwards [hbound h ha (hFx x hx) hu hR (hball x hx)] with y hy
    rw [Real.norm_eq_abs, hM]
    exact hy.trans (mul_le_mul_of_nonneg_left (hN x hx) hD.le)
  · rw [← hNdef]
    exact NNReal.max_two_mul_le_toNNReal hα1 hR hC₀.le hD.le hN0 hC hM hρ

/-- **Continuity of weak solutions with a locally `L^q` divergence-form right-hand side**:
if `q > max(2, card ι)` and `u ∈ H¹(Ω)` solves `a(u, φ) = -∫_Ω ⟪F, ∇φ⟫` against every test
function `φ ∈ 𝓓(Ω, ℝ)` where `F ∈ L^q(K)` on every compact `K ⊆ Ω`, then the precise
representative of `u` is continuous on `Ω`. -/
theorem continuousOn_preciseRepresentative_of_forall_divergence_memLp [Nonempty ι] {lam Lam : ℝ}
    {q : ℝ≥0} (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q)
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {u : W1p mu Omega 2}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hF : ∀ K, IsCompact K → K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      MemLp F q (mu.restrict K))
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) :
    ContinuousOn (preciseRepresentative mu (W1p.value u)) Omega := by
  obtain ⟨α, C, hα, -, -, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_of_divergence_memLp
      (mu := mu) (lam := lam) (Lam := Lam) hq hqn
  intro x hx
  obtain ⟨ε, hε, hεΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x ε, isOpen_ball⟩
  have hBΩ : B ≤ Omega := ball_subset_closedBall.trans hεΩ
  have : IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hFB : MemLp F q (mu.restrict B) := (hF _ (isCompact_closedBall x ε) hεΩ).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hB : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam := h.mono_set hBΩ
  have haB : AEStronglyMeasurable a (mu.restrict B) :=
    ha.mono_measure (Measure.restrict_mono hBΩ le_rfl)
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
    hB.upper_nonneg haB aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hy eta xi ↦ hB.upper_bound hy eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hG2 : MemLp (fun y ↦ -F y - 0) 2 (mu.restrict B) :=
    (hFB.mono_exponent (by exact_mod_cast hq.le)).neg.ae_eq (Eventually.of_forall fun y ↦ by simp)
  have huG : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ y in Omega, ⟪-F y, ∇ (φ : EuclideanSpace ℝ ι → ℝ) y⟫_ℝ ∂mu := fun φ ↦ by
    rw [hu φ, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp)
  have huB : ∀ v : W1p0 mu B 2,
      energyFormH1 a 0 0 (W1p.restrictL hBΩ u) (v : W1p mu B 2) =
        -∫ y in B, ⟪F y, W1p.gradient (v : W1p mu B 2) y⟫_ℝ ∂mu := fun v ↦ by
    rw [forall_energyFormH1_restrictL_eq_inner hBΩ hcoeff huG (c := 0) hG2 v, L2.inner_def,
      ← integral_neg]
    refine integral_congr_ae (hG2.coeFn_toLp.mono fun y hy ↦ ?_)
    change ⟪(hG2.toLp : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) y,
      W1p.gradient (v : W1p mu B 2) y⟫_ℝ = -⟪F y, W1p.gradient (v : W1p mu B 2) y⟫_ℝ
    rw [hy]
    simp only [sub_zero, inner_neg_left]
  have hK : cthickening (ε / 4) (closedBall x (ε / 2)) ⊆ (B : Set (EuclideanSpace ℝ ι)) := by
    rw [cthickening_closedBall (by positivity) (by positivity)]
    exact closedBall_subset_ball (by linarith)
  have hcont : ContinuousAt (preciseRepresentative mu (W1p.value (W1p.restrictL hBΩ u))) x :=
    ((hhol hB haB hFB huB (by positivity) hK).continuousOn hα).continuousAt
      (closedBall_mem_nhds x (by positivity))
  have heq : preciseRepresentative mu (W1p.value (W1p.restrictL hBΩ u)) =ᶠ[𝓝 x]
      preciseRepresentative mu (W1p.value u) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with y hy
    exact preciseRepresentative_congr_ae_nhds (isOpen_ball.mem_nhds hy)
      (W1p.value_restrictL_ae hBΩ u)
  exact (hcont.congr heq).continuousWithinAt

end PDE

end TauCeti
