/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SiegelKoopmanShapiro

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Step Haar–Bochner Convolution Smoothing of Measurable Hilbert 2-Cocycles

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`SiegelKoopmanShapiro` and `TauCeti.MeasureTheory.Group.ModularCharacter`, inhomogeneous Hilbert
representation `1`-cocycles and `2`-cocycles together with Blanc–Guichardet two-step Haar–Bochner
convolution smoothing on locally compact second-countable Hausdorff groups:

1. **Inhomogeneous Hilbert `1`-Cocycles, `2`-Cocycles, and Coboundaries**:
   defines `IsCrossedHom`, `repCobdry`, and `IsRepCocycle`, proving `crossedHom_one`,
   `crossedHom_cobdry`, `cocycle_repCobdry`, `cocycle_sub_cobdry`, and `repCocycle_unit`.
2. **Two-Step Haar–Bochner Convolution Smoothing (`smooth_rep_cocycle`)**:
   modifies any Borel `StronglyMeasurable` locally compactly bounded unitary representation
   `2`-cocycle on an inversion-invariant locally compact second-countable group by a Borel
   `StronglyMeasurable` `1`-cochain to obtain a jointly continuous normalized `2`-cocycle,
   accompanied by `ground_bochner_smooth`.
-/

public noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped Pointwise

namespace PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth

/-! ### 1. Inhomogeneous Representation `1`-Cocycles, `2`-Cocycles, and Coboundaries -/

/-- Identity action law `π 1 v = v` (`\label{prop:gs-bcs-laws}`). -/
@[scoped simp]
theorem rep_one_apply {G V : Type*} [Monoid G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (v : V) :
    π 1 v = v := by
  rw [map_one, one_apply_eq_self]

/-- Multiplicative action law `π (g * h) v = π g (π h v)` (`\label{prop:gs-bcs-laws}`). -/
@[scoped simp]
theorem rep_mul_apply {G V : Type*} [Monoid G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (g h : G) (v : V) :
    π (g * h) v = π g (π h v) := by
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Inhomogeneous `1`-cocycle (`u(g * h) = u(g) + π(g)(u(h))`) for a continuous representation `π`
(`\label{def:gs-bcs-cocycle}`). -/
@[expose]
def IsCrossedHom {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (u : G → V) : Prop :=
  ∀ g h : G, u (g * h) = u g + π g (u h)

/-- Unfolding characterization of `IsCrossedHom` (`\label{def:gs-bcs-cocycle}`). -/
theorem isCrossedHom_iff {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (u : G → V) :
    IsCrossedHom π u ↔ ∀ g h : G, u (g * h) = u g + π g (u h) :=
  Iff.rfl

/-- Every `1`-cocycle vanishes at `1 : G` (`\label{prop:gs-bcs-laws}`). -/
theorem crossedHom_one {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    {π : ContRepresentation ℝ G V} {u : G → V} (hu : IsCrossedHom π u) :
    u 1 = 0 := by
  have h := hu 1 1
  rw [one_mul, rep_one_apply] at h
  have h2 : u 1 + u 1 = u 1 + 0 := by
    rw [add_zero]
    exact h.symm
  exact add_left_cancel h2

/-- Every `1`-coboundary `g ↦ π g v - v` satisfies `IsCrossedHom`
(`\label{prop:gs-bcs-laws}`). -/
theorem crossedHom_cobdry {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (v : V) :
    IsCrossedHom π (fun g ↦ π g v - v) := by
  intro g h
  dsimp only
  rw [rep_mul_apply, map_sub]
  abel

/-- Inhomogeneous `2`-coboundary `(dF)(g, h) = π(g)(F(h)) - F(g * h) + F(g)` for `π`
(`\label{def:gs-bcs-cocycle}`). -/
@[expose]
def repCobdry {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (F : G → V) (p : G × G) : V :=
  π p.1 (F p.2) - F (p.1 * p.2) + F p.1

/-- Pointwise evaluation of `repCobdry` (`\label{def:gs-bcs-cocycle}`). -/
@[scoped simp]
theorem repCobdry_apply {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (F : G → V) (g h : G) :
    repCobdry π F (g, h) = π g (F h) - F (g * h) + F g :=
  rfl

/-- Inhomogeneous `2`-cocycle predicate `π(g)(β(h, k)) - β(g * h, k) + β(g, h * k) - β(g, h) = 0`
(`\label{def:gs-bcs-cocycle}`). -/
@[expose]
def IsRepCocycle {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (β : G × G → V) : Prop :=
  ∀ g h k : G, π g (β (h, k)) - β (g * h, k) + β (g, h * k) - β (g, h) = 0

/-- Unfolding characterization of `IsRepCocycle` (`\label{def:gs-bcs-cocycle}`). -/
theorem isRepCocycle_iff {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (β : G × G → V) :
    IsRepCocycle π β ↔
      ∀ g h k : G, π g (β (h, k)) - β (g * h, k) + β (g, h * k) - β (g, h) = 0 :=
  Iff.rfl

/-- Every `2`-coboundary `repCobdry π F` satisfies `IsRepCocycle π`
(`\label{prop:gs-bcs-laws}`). -/
theorem cocycle_repCobdry {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    (π : ContRepresentation ℝ G V) (F : G → V) :
    IsRepCocycle π (repCobdry π F) := by
  intro g h k
  simp only [repCobdry_apply, map_sub, map_add, rep_mul_apply, mul_assoc]
  abel

/-- Subtracting `repCobdry π F` from a `2`-cocycle preserves `IsRepCocycle π`
(`\label{prop:gs-bcs-laws}`). -/
theorem cocycle_sub_cobdry {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    {π : ContRepresentation ℝ G V} {β : G × G → V} (hβ : IsRepCocycle π β) (F : G → V) :
    IsRepCocycle π (fun p ↦ β p - repCobdry π F p) := by
  intro g h k
  have h1 := hβ g h k
  have h2 := cocycle_repCobdry π F g h k
  rw [map_sub]
  calc π g (β (h, k)) - π g (repCobdry π F (h, k)) -
        (β (g * h, k) - repCobdry π F (g * h, k)) +
        (β (g, h * k) - repCobdry π F (g, h * k)) -
        (β (g, h) - repCobdry π F (g, h))
      = (π g (β (h, k)) - β (g * h, k) + β (g, h * k) - β (g, h)) -
        (π g (repCobdry π F (h, k)) - repCobdry π F (g * h, k) +
          repCobdry π F (g, h * k) - repCobdry π F (g, h)) := by abel
    _ = 0 := by rw [h1, h2, sub_zero]

/-- Identity vanishing `β(1, g) = 0` and `β(g, 1) = 0` for any `2`-cocycle satisfying
`β(1, 1) = 0` (`\label{prop:gs-bcs-laws}`). -/
theorem repCocycle_unit {G V : Type*} [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V]
    {π : ContRepresentation ℝ G V} {β : G × G → V}
    (hβ : IsRepCocycle π β) (hUnit : β (1, 1) = 0) (g : G) :
    β (1, g) = 0 ∧ β (g, 1) = 0 := by
  constructor
  · have h1 := hβ 1 1 g
    rw [rep_one_apply, one_mul, one_mul, hUnit, sub_zero] at h1
    have hsimp : β (1, g) - β (1, g) + β (1, g) = β (1, g) := by abel
    rwa [hsimp] at h1
  · have h2 := hβ g 1 1
    rw [hUnit, map_zero, mul_one, one_mul] at h2
    have hsimp : (0 : V) - β (g, 1) + β (g, 1) - β (g, 1) = -β (g, 1) := by abel
    rw [hsimp, neg_eq_zero] at h2
    exact h2

/-! ### 2. Two-Step Haar–Bochner Convolution Smoothing -/

/-- **Two-Step Haar–Bochner Convolution Smoothing (`smooth_rep_cocycle`)**: on any locally compact
second-countable Hausdorff group `G` with inversion-invariant Borel left Haar measure `μ`, every
Borel `StronglyMeasurable` locally compactly bounded unitary `2`-cocycle `β : G × G → V` into a
complete real Hilbert space `V` is cohomologous via a Borel `StronglyMeasurable` `1`-cochain
`F : G → V` to a jointly continuous `2`-cocycle `γ` satisfying `γ(1, 1) = 0`
(`\label{thm:gs-bcs-smooth}`). -/
theorem smooth_rep_cocycle {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hinv : μ.inv = μ)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {π : ContRepresentation ℝ G V} (hunit : π.IsUnitary) (hsc : π.IsJointlyContinuous)
    {β : G × G → V} (hβ_meas : StronglyMeasurable β) (hβ_coc : IsRepCocycle π β)
    (hβ_bdd : ∀ {Ω : Set G}, IsCompact Ω → ∃ M : ℝ, 0 ≤ M ∧
      ∀ {g₁ g₂ : G}, g₁ ∈ Ω → g₂ ∈ Ω → ‖β (g₁, g₂)‖ ≤ M) :
    ∃ (F : G → V) (γ : G × G → V),
      StronglyMeasurable F ∧ Continuous γ ∧ IsRepCocycle π γ ∧ γ (1, 1) = 0 ∧
        ∀ g₁ g₂ : G, β (g₁, g₂) - γ (g₁, g₂) = repCobdry π F (g₁, g₂) := by
  obtain ⟨ρ₀, hρ₀_cs, hρ₀_nn, hρ₀_pos⟩ := exists_continuous_nonneg_pos (1 : G)
  let I₀ : ℝ := ∫ x, ρ₀ x ∂μ
  have hI₀_pos : 0 < I₀ :=
    ρ₀.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hρ₀_cs hρ₀_nn hρ₀_pos
  let ρ : G → ℝ := fun x ↦ I₀⁻¹ * ρ₀ x
  let K_ρ : Set G := tsupport ρ₀
  have hK_ρ : IsCompact K_ρ := hρ₀_cs
  have hρ_cont : Continuous ρ := continuous_const.mul ρ₀.continuous
  have hρ_zero : ∀ {x : G}, x ∉ K_ρ → ρ x = 0 := fun {x} hx ↦ by
    dsimp only [ρ]
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hρ_cs : HasCompactSupport ρ := HasCompactSupport.intro hK_ρ fun _ hx ↦ hρ_zero hx
  have hρ_nn : ∀ x : G, 0 ≤ ρ x :=
    fun x ↦ mul_nonneg (inv_nonneg.mpr hI₀_pos.le) (hρ₀_nn x)
  have hρ_int : ∫ x, ρ x ∂μ = 1 := by
    dsimp only [ρ]
    rw [integral_const_mul, inv_mul_cancel₀ hI₀_pos.ne']
  have hρ_intble : Integrable ρ μ := hρ_cont.integrable_of_hasCompactSupport hρ_cs
  obtain ⟨R₀, hR₀⟩ := hρ_cs.exists_bound_of_continuous hρ_cont
  let R_max : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R_max := le_max_right R₀ 0
  have hρ_le : ∀ x : G, ‖ρ x‖ ≤ R_max := fun x ↦ (hR₀ x).trans (le_max_left R₀ 0)
  let F₁ (g : G) : V := ∫ x, ρ x • β (g, x) ∂μ
  have hF₁_meas : StronglyMeasurable F₁ :=
    ((hρ_cont.comp continuous_snd).stronglyMeasurable.smul hβ_meas).integral_prod_right'
  have hF₁_int : ∀ {Ω : Set G}, IsCompact Ω → ∃ M : ℝ, 0 ≤ M ∧
      (∀ g ∈ Ω, Integrable (fun x ↦ ρ x • β (g, x)) μ) ∧
      (∀ g ∈ Ω, ‖F₁ g‖ ≤ M) := fun {Ω} hΩ ↦ by
    obtain ⟨M, hM_nn, hM⟩ := hβ_bdd (hΩ.union hK_ρ)
    refine ⟨M, hM_nn, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · refine (hρ_intble.const_mul M).mono'
        (hρ_cont.stronglyMeasurable.smul
          (hβ_meas.comp_measurable (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ K_ρ
      · rw [norm_smul, Real.norm_of_nonneg (hρ_nn x), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM (Or.inl hg) (Or.inr hx)) (hρ_nn x)
      · rw [hρ_zero hx, zero_smul, mul_zero, norm_zero]
    · calc ‖F₁ g‖
          ≤ ∫ x, ‖ρ x • β (g, x)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, M * ρ x ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hρ_intble.const_mul M) (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            by_cases hx : x ∈ K_ρ
            · rw [norm_smul, Real.norm_of_nonneg (hρ_nn x), mul_comm]
              exact mul_le_mul_of_nonneg_right (hM (Or.inl hg) (Or.inr hx)) (hρ_nn x)
            · rw [hρ_zero hx, zero_smul, norm_zero, mul_zero]
        _ = M := by rw [integral_const_mul, hρ_int, mul_one]
  let β₁ (p : G × G) : V := β p - repCobdry π F₁ p
  have hβ₁_coc : IsRepCocycle π β₁ := cocycle_sub_cobdry hβ_coc F₁
  have hβ₁_eq : ∀ g₁ g₂ : G,
      β₁ (g₁, g₂) = (∫ y, ρ (g₂⁻¹ * y) • β (g₁, y) ∂μ) - F₁ g₁ := fun g₁ g₂ ↦ by
    have hΩ_pair : IsCompact ({g₁, g₂, g₁ * g₂} : Set G) :=
      ((isCompact_singleton (x := g₁ * g₂)).insert g₂).insert g₁
    obtain ⟨_, _, hint_pair, _⟩ := hF₁_int hΩ_pair
    have hg₂_int : Integrable (fun x ↦ ρ x • β (g₂, x)) μ :=
      hint_pair g₂ (Set.mem_insert_of_mem g₁ (Set.mem_insert g₂ _))
    have hg₁₂_int : Integrable (fun x ↦ ρ x • β (g₁ * g₂, x)) μ :=
      hint_pair (g₁ * g₂)
        (Set.mem_insert_of_mem g₁ (Set.mem_insert_of_mem g₂ (Set.mem_singleton _)))
    have hconst_int : Integrable (fun x ↦ ρ x • β (g₁, g₂)) μ := hρ_intble.smul_const _
    have hπ_comm : π g₁ (F₁ g₂) = ∫ x, ρ x • π g₁ (β (g₂, x)) ∂μ := by
      dsimp only [F₁]
      rw [← ContinuousLinearMap.integral_comp_comm (π g₁) hg₂_int]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ (π g₁).map_smul (ρ x) (β (g₂, x)))
    have hπ_int : Integrable (fun x ↦ ρ x • π g₁ (β (g₂, x))) μ := by
      have hcomp := (π g₁).integrable_comp hg₂_int
      exact hcomp.congr (Eventually.of_forall fun x ↦ (π g₁).map_smul (ρ x) (β (g₂, x)))
    have hconst_val : β (g₁, g₂) = ∫ x, ρ x • β (g₁, g₂) ∂μ := by
      rw [integral_smul_const, hρ_int, one_smul]
    have hcomb : β (g₁, g₂) - π g₁ (F₁ g₂) + F₁ (g₁ * g₂) =
        ∫ x, ρ x • β (g₁, g₂ * x) ∂μ := by
      rw [hconst_val, hπ_comm]
      dsimp only [F₁]
      have hdiff_int : Integrable (fun x ↦ ρ x • β (g₁, g₂) - ρ x • π g₁ (β (g₂, x))) μ :=
        hconst_int.sub hπ_int
      rw [← integral_sub hconst_int hπ_int, ← integral_add hdiff_int hg₁₂_int]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hcoc := hβ_coc g₁ g₂ x
      have hvec : β (g₁, g₂) - π g₁ (β (g₂, x)) + β (g₁ * g₂, x) = β (g₁, g₂ * x) := by
        calc β (g₁, g₂) - π g₁ (β (g₂, x)) + β (g₁ * g₂, x)
            = β (g₁, g₂ * x) -
              (π g₁ (β (g₂, x)) - β (g₁ * g₂, x) + β (g₁, g₂ * x) - β (g₁, g₂)) := by abel
          _ = β (g₁, g₂ * x) := by rw [hcoc, sub_zero]
      rw [← smul_sub, ← smul_add, hvec]
    have hhaar : (∫ x, ρ x • β (g₁, g₂ * x) ∂μ) = ∫ y, ρ (g₂⁻¹ * y) • β (g₁, y) ∂μ := by
      have hshift := integral_mul_left_eq_self (μ := μ) (fun y ↦ ρ (g₂⁻¹ * y) • β (g₁, y)) g₂
      simpa only [inv_mul_cancel_left] using hshift
    dsimp only [β₁, repCobdry]
    calc β (g₁, g₂) - (π g₁ (F₁ g₂) - F₁ (g₁ * g₂) + F₁ g₁)
        = (β (g₁, g₂) - π g₁ (F₁ g₂) + F₁ (g₁ * g₂)) - F₁ g₁ := by abel
      _ = (∫ y, ρ (g₂⁻¹ * y) • β (g₁, y) ∂μ) - F₁ g₁ := by rw [hcomb, hhaar]
  have hβ₁_meas : StronglyMeasurable β₁ := by
    have hfun : β₁ = fun p : G × G ↦ (∫ y, ρ (p.2⁻¹ * y) • β (p.1, y) ∂μ) - F₁ p.1 :=
      funext fun ⟨g₁, g₂⟩ ↦ hβ₁_eq g₁ g₂
    rw [hfun]
    have hker : StronglyMeasurable
        fun t : (G × G) × G ↦ ρ (t.1.2⁻¹ * t.2) • β (t.1.1, t.2) :=
      (hρ_cont.comp (((continuous_snd.comp continuous_fst).inv).mul continuous_snd)
        |>.stronglyMeasurable).smul
        (hβ_meas.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hker.integral_prod_right'.sub (hF₁_meas.comp_measurable measurable_fst)
  have hβ₁_bdd : ∀ {Ω : Set G}, IsCompact Ω → ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      ∀ {g₁ g₂ : G}, g₁ ∈ Ω → g₂ ∈ Ω → ‖β₁ (g₁, g₂)‖ ≤ M₁ := fun {Ω} hΩ ↦ by
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := hβ_bdd hΩ
    obtain ⟨M', hM'_nn, _, hF₁_le⟩ := hF₁_int (hΩ.union (hΩ.mul hΩ))
    refine ⟨M₀ + 3 * M', by positivity, fun {g₁ g₂} hg₁ hg₂ ↦ ?_⟩
    dsimp only [β₁, repCobdry]
    have h1 : ‖β (g₁, g₂)‖ ≤ M₀ := hM₀ hg₁ hg₂
    have h2 : ‖π g₁ (F₁ g₂)‖ ≤ M' := by
      rw [hunit.norm_map]
      exact hF₁_le g₂ (Or.inl hg₂)
    have h3 : ‖F₁ (g₁ * g₂)‖ ≤ M' := hF₁_le (g₁ * g₂) (Or.inr (Set.mul_mem_mul hg₁ hg₂))
    have h4 : ‖F₁ g₁‖ ≤ M' := hF₁_le g₁ (Or.inl hg₁)
    calc ‖β (g₁, g₂) - (π g₁ (F₁ g₂) - F₁ (g₁ * g₂) + F₁ g₁)‖
        ≤ ‖β (g₁, g₂)‖ + ‖π g₁ (F₁ g₂) - F₁ (g₁ * g₂) + F₁ g₁‖ := norm_sub_le _ _
      _ ≤ ‖β (g₁, g₂)‖ + (‖π g₁ (F₁ g₂) - F₁ (g₁ * g₂)‖ + ‖F₁ g₁‖) :=
          add_le_add le_rfl (norm_add_le _ _)
      _ ≤ ‖β (g₁, g₂)‖ + (‖π g₁ (F₁ g₂)‖ + ‖F₁ (g₁ * g₂)‖ + ‖F₁ g₁‖) :=
          add_le_add le_rfl (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ M₀ + 3 * M' := by linarith
  have hβ₁_cont₂ : ∀ g₁ : G, Continuous (fun g₂ : G ↦ β₁ (g₁, g₂)) := fun g₁ ↦ by
    have hfun : (fun g₂ : G ↦ β₁ (g₁, g₂)) =
        fun g₂ ↦ (∫ y, ρ (g₂⁻¹ * y) • β (g₁, y) ∂μ) - F₁ g₁ :=
      funext (hβ₁_eq g₁)
    rw [hfun, continuous_iff_continuousAt]
    intro g₂₀
    refine ContinuousAt.sub ?_ continuousAt_const
    obtain ⟨W₂, hW₂_comp, hW₂_nhds⟩ := exists_compact_mem_nhds g₂₀
    let L : Set G := W₂ * K_ρ
    have hL : IsCompact L := hW₂_comp.mul hK_ρ
    obtain ⟨M₁, _, hM₁⟩ := hβ_bdd (isCompact_singleton.union hL)
    let bound₁ : G → ℝ := L.indicator fun _ ↦ R_max * M₁
    have hbound₁_int : Integrable bound₁ μ :=
      (integrable_indicator_iff hL.isClosed.measurableSet).mpr
        (integrableOn_const hL.measure_lt_top.ne)
    refine tendsto_integral_filter_of_dominated_convergence bound₁
      (Eventually.of_forall fun _ ↦
        ((hρ_cont.comp (continuous_const.mul continuous_id)).stronglyMeasurable.smul
          (hβ_meas.comp_measurable (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      ?_ hbound₁_int (Eventually.of_forall fun _ ↦ ?_)
    · filter_upwards [hW₂_nhds] with g₂ hg₂
      refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ L
      · dsimp only [bound₁]
        rw [Set.indicator_of_mem hy, norm_smul]
        exact mul_le_mul (hρ_le _)
          (hM₁ (Or.inl (Set.mem_singleton g₁)) (Or.inr hy)) (norm_nonneg _) hR_nn
      · have hnot : g₂⁻¹ * y ∉ K_ρ := fun hmem ↦ by
          have hy' : y = g₂ * (g₂⁻¹ * y) := (mul_inv_cancel_left g₂ y).symm
          exact hy (hy' ▸ Set.mul_mem_mul hg₂ hmem)
        dsimp only [bound₁]
        rw [hρ_zero hnot, zero_smul, norm_zero, Set.indicator_of_notMem hy]
    · exact ((hρ_cont.comp (continuous_inv.mul continuous_const)).smul continuous_const
        |>.continuousAt)
  let F₂ (g : G) : V := -∫ x, ρ x • β₁ (x, x⁻¹ * g) ∂μ
  have hF₂_int : ∀ g : G, Integrable (fun x ↦ ρ x • β₁ (x, x⁻¹ * g)) μ := fun g ↦ by
    obtain ⟨M₂, _, hM₂⟩ := hβ₁_bdd (hK_ρ.union (hK_ρ.inv.mul (isCompact_singleton (x := g))))
    refine (hρ_intble.const_mul M₂).mono'
      (hρ_cont.stronglyMeasurable.smul
        (hβ₁_meas.comp_measurable
          (measurable_id.prodMk (measurable_inv.mul measurable_const)))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K_ρ
    · rw [norm_smul, Real.norm_of_nonneg (hρ_nn x), mul_comm]
      have hx_inv : x⁻¹ ∈ K_ρ⁻¹ := Set.inv_mem_inv.mpr hx
      exact mul_le_mul_of_nonneg_right
        (hM₂ (Or.inl hx) (Or.inr (Set.mul_mem_mul hx_inv (Set.mem_singleton g)))) (hρ_nn x)
    · rw [hρ_zero hx, zero_smul, mul_zero, norm_zero]
  have hF₂_cont : Continuous F₂ := by
    rw [continuous_iff_continuousAt]
    intro g₀
    refine ContinuousAt.neg ?_
    obtain ⟨W₀, hW₀_comp, hW₀_nhds⟩ := exists_compact_mem_nhds g₀
    obtain ⟨M₂, _, hM₂⟩ := hβ₁_bdd (hK_ρ.union (hK_ρ.inv.mul hW₀_comp))
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ M₂ * ρ x)
      (Eventually.of_forall fun g ↦ (hF₂_int g).aestronglyMeasurable)
      ?_ (hρ_intble.const_mul M₂) (Eventually.of_forall fun x ↦ ?_)
    · filter_upwards [hW₀_nhds] with g hg
      refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ K_ρ
      · rw [norm_smul, Real.norm_of_nonneg (hρ_nn x), mul_comm]
        have hx_inv : x⁻¹ ∈ K_ρ⁻¹ := Set.inv_mem_inv.mpr hx
        exact mul_le_mul_of_nonneg_right
          (hM₂ (Or.inl hx) (Or.inr (Set.mul_mem_mul hx_inv hg))) (hρ_nn x)
      · rw [hρ_zero hx, zero_smul, norm_zero, mul_zero]
    · exact (continuous_const.smul
        ((hβ₁_cont₂ x).comp (continuous_const.mul continuous_id))).continuousAt
  let β₂ (p : G × G) : V := β₁ p - repCobdry π F₂ p
  have hβ₂_coc : IsRepCocycle π β₂ := cocycle_sub_cobdry hβ₁_coc F₂
  have hβ₂_eq : ∀ g₁ g₂ : G,
      β₂ (g₁, g₂) = -π g₁ (F₂ g₂) +
        ∫ z, ρ (g₁ * z⁻¹) • π (g₁ * z⁻¹) (β₁ (z, g₂)) ∂μ := fun g₁ g₂ ↦ by
    have hconst_int : Integrable (fun x ↦ ρ x • β₁ (g₁, g₂)) μ := hρ_intble.smul_const _
    have hconst_val : β₁ (g₁, g₂) = ∫ x, ρ x • β₁ (g₁, g₂) ∂μ := by
      rw [integral_smul_const, hρ_int, one_smul]
    have hf₂_diff : F₂ (g₁ * g₂) - F₂ g₁ =
        -(∫ x, ρ x • β₁ (x, x⁻¹ * (g₁ * g₂)) ∂μ) +
          ∫ x, ρ x • β₁ (x, x⁻¹ * g₁) ∂μ := by
      dsimp only [F₂]
      abel
    have hcomb : β₁ (g₁, g₂) + F₂ (g₁ * g₂) - F₂ g₁ =
        ∫ x, ρ x • π x (β₁ (x⁻¹ * g₁, g₂)) ∂μ := by
      have hsub : β₁ (g₁, g₂) + F₂ (g₁ * g₂) - F₂ g₁ =
          (∫ x, ρ x • β₁ (g₁, g₂) ∂μ) -
            (∫ x, ρ x • β₁ (x, x⁻¹ * (g₁ * g₂)) ∂μ) +
            ∫ x, ρ x • β₁ (x, x⁻¹ * g₁) ∂μ := by
        rw [← hconst_val]
        calc β₁ (g₁, g₂) + F₂ (g₁ * g₂) - F₂ g₁
            = β₁ (g₁, g₂) + (F₂ (g₁ * g₂) - F₂ g₁) := by abel
          _ = β₁ (g₁, g₂) - (∫ x, ρ x • β₁ (x, x⁻¹ * (g₁ * g₂)) ∂μ) +
                ∫ x, ρ x • β₁ (x, x⁻¹ * g₁) ∂μ := by
              rw [hf₂_diff]
              abel
      have hdiff₂_int : Integrable (fun x ↦ ρ x • β₁ (g₁, g₂) - ρ x • β₁ (x, x⁻¹ * (g₁ * g₂))) μ :=
        hconst_int.sub (hF₂_int (g₁ * g₂))
      rw [hsub, ← integral_sub hconst_int (hF₂_int (g₁ * g₂)),
        ← integral_add hdiff₂_int (hF₂_int g₁)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hcoc := hβ₁_coc x (x⁻¹ * g₁) g₂
      rw [mul_inv_cancel_left, mul_assoc] at hcoc
      have hvec : β₁ (g₁, g₂) - β₁ (x, x⁻¹ * (g₁ * g₂)) + β₁ (x, x⁻¹ * g₁) =
          π x (β₁ (x⁻¹ * g₁, g₂)) := by
        calc β₁ (g₁, g₂) - β₁ (x, x⁻¹ * (g₁ * g₂)) + β₁ (x, x⁻¹ * g₁)
            = π x (β₁ (x⁻¹ * g₁, g₂)) -
              (π x (β₁ (x⁻¹ * g₁, g₂)) - β₁ (g₁, g₂) +
                β₁ (x, x⁻¹ * (g₁ * g₂)) - β₁ (x, x⁻¹ * g₁)) := by abel
          _ = π x (β₁ (x⁻¹ * g₁, g₂)) := by rw [hcoc, sub_zero]
      rw [← smul_sub, ← smul_add, hvec]
    let H (z : G) : V := ρ (g₁ * z⁻¹) • π (g₁ * z⁻¹) (β₁ (z, g₂))
    have hH_eval : ∀ x : G, H (x⁻¹ * g₁) = ρ x • π x (β₁ (x⁻¹ * g₁, g₂)) := fun x ↦ by
      have hx : g₁ * (x⁻¹ * g₁)⁻¹ = x := by group
      dsimp only [H]
      rw [hx]
    have hhaar : (∫ x, ρ x • π x (β₁ (x⁻¹ * g₁, g₂)) ∂μ) = ∫ z, H z ∂μ := by
      simp_rw [← hH_eval]
      rw [← integral_mul_left_eq_self (μ := μ) (fun x ↦ H (x⁻¹ * g₁)) g₁]
      have hinv_id : ∀ y : G, (g₁ * y)⁻¹ * g₁ = y⁻¹ := fun y ↦ by group
      simp_rw [hinv_id]
      rw [← TauCeti.integral_inv_measure H μ, hinv]
    dsimp only [β₂, repCobdry]
    calc β₁ (g₁, g₂) - (π g₁ (F₂ g₂) - F₂ (g₁ * g₂) + F₂ g₁)
        = -π g₁ (F₂ g₂) + (β₁ (g₁, g₂) + F₂ (g₁ * g₂) - F₂ g₁) := by abel
      _ = -π g₁ (F₂ g₂) + ∫ z, H z ∂μ := by rw [hcomb, hhaar]
  have hβ₂_cont : Continuous β₂ := by
    have hfun : β₂ = fun p : G × G ↦ -π p.1 (F₂ p.2) +
        ∫ z, ρ (p.1 * z⁻¹) • π (p.1 * z⁻¹) (β₁ (z, p.2)) ∂μ :=
      funext fun ⟨g₁, g₂⟩ ↦ hβ₂_eq g₁ g₂
    rw [hfun]
    refine (hsc.continuous_comp continuous_fst (hF₂_cont.comp continuous_snd)).neg.add ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨g₁₀, g₂₀⟩
    obtain ⟨U₁, hU₁_comp, hU₁_nhds⟩ := exists_compact_mem_nhds g₁₀
    obtain ⟨U₂, hU₂_comp, hU₂_nhds⟩ := exists_compact_mem_nhds g₂₀
    let L₂ : Set G := K_ρ⁻¹ * U₁
    have hL₂ : IsCompact L₂ := hK_ρ.inv.mul hU₁_comp
    obtain ⟨M₃, _, hM₃⟩ := hβ₁_bdd (hL₂.union hU₂_comp)
    let bound₂ : G → ℝ := L₂.indicator fun _ ↦ R_max * M₃
    have hbound₂_int : Integrable bound₂ μ :=
      (integrable_indicator_iff hL₂.isClosed.measurableSet).mpr
        (integrableOn_const hL₂.measure_lt_top.ne)
    refine tendsto_integral_filter_of_dominated_convergence bound₂
      (Eventually.of_forall fun p ↦ ?_) ?_ hbound₂_int
      (Eventually.of_forall fun z ↦ ?_)
    · have hact_sm : StronglyMeasurable fun z : G ↦ π (p.1 * z⁻¹) (β₁ (z, p.2)) :=
        (ContRepresentation.isJointlyContinuous_iff.mp hsc).comp_stronglyMeasurable
          (((continuous_const.mul continuous_inv).stronglyMeasurable).prodMk
            (hβ₁_meas.comp_measurable (measurable_id.prodMk measurable_const)))
      exact ((hρ_cont.comp (continuous_const.mul continuous_inv)).stronglyMeasurable.smul
        hact_sm).aestronglyMeasurable
    · filter_upwards [prod_mem_nhds hU₁_nhds hU₂_nhds] with p hp
      refine Eventually.of_forall fun z ↦ ?_
      by_cases hz : z ∈ L₂
      · dsimp only [bound₂]
        rw [Set.indicator_of_mem hz, norm_smul, hunit.norm_map]
        exact mul_le_mul (hρ_le _) (hM₃ (Or.inl hz) (Or.inr hp.2)) (norm_nonneg _) hR_nn
      · have hnot : p.1 * z⁻¹ ∉ K_ρ := fun hmem ↦ by
          have hz_eq : z = (p.1 * z⁻¹)⁻¹ * p.1 := by group
          exact hz (hz_eq ▸ Set.mul_mem_mul (Set.inv_mem_inv.mpr hmem) hp.1)
        dsimp only [bound₂]
        rw [hρ_zero hnot, zero_smul, norm_zero, Set.indicator_of_notMem hz]
    · exact ((hρ_cont.comp (continuous_fst.mul continuous_const)).smul
        (hsc.continuous_comp (continuous_fst.mul continuous_const)
          ((hβ₁_cont₂ z).comp continuous_snd))).continuousAt
  let c₀ : V := β₂ (1, 1)
  let F (g : G) : V := F₁ g + F₂ g + c₀
  let γ (p : G × G) : V := β₂ p - repCobdry π (fun _ ↦ c₀) p
  have hF_meas : StronglyMeasurable F :=
    (hF₁_meas.add hF₂_cont.stronglyMeasurable).add stronglyMeasurable_const
  have hγ_cont : Continuous γ :=
    hβ₂_cont.sub
      (((hsc.continuous_comp continuous_fst continuous_const).sub continuous_const).add
        continuous_const)
  have hγ_coc : IsRepCocycle π γ := cocycle_sub_cobdry hβ₂_coc (fun _ ↦ c₀)
  have hγ_unit : γ (1, 1) = 0 := by
    dsimp only [γ, repCobdry, c₀]
    rw [rep_one_apply]
    abel
  refine ⟨F, γ, hF_meas, hγ_cont, hγ_coc, hγ_unit, fun g₁ g₂ ↦ ?_⟩
  dsimp only [γ, β₂, β₁, F, repCobdry]
  rw [map_add, map_add]
  abel

/-! ### 3. Concrete Ground Realization -/

/-- Ground witness exercising `IsCrossedHom`, `repCobdry`, `IsRepCocycle`, `crossedHom_cobdry`,
and `cocycle_repCobdry` (`\label{prop:gs-bcs-ground}`). -/
theorem ground_bochner_smooth :
    IsCrossedHom (ContRepresentation.trivial ℝ Unit ℝ)
      (fun g ↦ ContRepresentation.trivial ℝ Unit ℝ g (1 : ℝ) - 1) ∧
      IsRepCocycle (ContRepresentation.trivial ℝ Unit ℝ)
        (repCobdry (ContRepresentation.trivial ℝ Unit ℝ) (fun _ ↦ (1 : ℝ))) :=
  ⟨crossedHom_cobdry (ContRepresentation.trivial ℝ Unit ℝ) 1,
    cocycle_repCobdry (ContRepresentation.trivial ℝ Unit ℝ) (fun _ ↦ 1)⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
