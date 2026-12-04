/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Fréchet Singular Subdifferentials, Epigraph Shift Inclusions, and Distance Subgradients

This module develops three foundational pillars of first-order variational geometry in real
seminormed and normed spaces:

1. **Fréchet singular subdifferentials (`frechetSingularSubdiff`, `frechetSingularSubdiffReal`)**:
   horizontal Fréchet epigraph normal cones, closed convex cone structure, the vertical-coordinate
   dichotomy of `frechetNormalCone (epigraphSet f) (x, (f x).toReal)` into singular vs regular
   Fréchet subgradients, locally Lipschitz collapse to `{0}`, and universal `[Nontrivial X]`
   non-vanishing witnesses via closed half-space indicators.
2. **Vertical downward shift inclusions on epigraph normal cones**: unconditional downward vertical
   shift inclusions for `epsNormalSet` and `frechetNormalCone` on `epigraphSet f`, continuity-driven
   downward shift inclusion for `mordukhovichNormalCone`, and the lower semicontinuous step-linear
   counterexample `epigraphStepFun` demonstrating sharpness of continuity at `(0, 1)` vs `(0, 0)`.
3. **Fréchet subdifferentials of Lipschitz, distance, and norm functionals**: dual-norm bounds under
   `LipschitzWith`, exact identification of `frechetSubdiff (Metric.infDist · S) x` for `x ∈ S` as
   `frechetNormalCone S x ∩ Metric.closedBall 0 1`, and unit-norm alignment of Fréchet subgradients
   of `y ↦ ‖x₀ - y‖` away from `x₀`.

## Main declarations

- `VariationalAnalysis.frechetSingularSubdiff`, `VariationalAnalysis.frechetSingularSubdiffReal`,
  `VariationalAnalysis.convex_frechetSingularSubdiff`,
  `VariationalAnalysis.isClosed_frechetSingularSubdiff`.
- `VariationalAnalysis.snd_nonpos_of_mem_frechetNormalCone_epigraphSet`,
  `VariationalAnalysis.inl_mem_frechetSingularSubdiff_of_mem_frechetNormalCone_epigraphSet`,
  `VariationalAnalysis.smul_inl_mem_frechetSubdiff_of_mem_frechetNormalCone_epigraphSet`,
  `VariationalAnalysis.frechetSingularSubdiff_eq_singleton_zero_of_lipschitz`,
  `VariationalAnalysis.frechetSingularSubdiffReal_eq_singleton_zero_of_lipschitzOnWith`,
  `VariationalAnalysis.exists_nontrivial_frechetSingularSubdiff_ne_singleton_zero`.
- `VariationalAnalysis.epsNormalSet_epigraphSet_subset`,
  `VariationalAnalysis.frechetNormalCone_epigraphSet_subset`,
  `VariationalAnalysis.mordukhovichNormalCone_epigraphSet_subset_of_continuousAt`,
  `VariationalAnalysis.frechetNormalCone_epigraphSet_coe_subset`,
  `VariationalAnalysis.mordukhovichNormalCone_epigraphSet_coe_subset_of_continuousAt`.
- `VariationalAnalysis.epigraphStepFun`,
  `VariationalAnalysis.not_continuousAt_epigraphStepFun_zero`,
  `VariationalAnalysis.mem_mordukhovichNormalCone_epigraphSet_epigraphStepFun_zero_iff`,
  `VariationalAnalysis.neg_snd_mem_mordukhovichNormalCone_epigraphSet_epigraphStepFun_zero_one`,
  `VariationalAnalysis.neg_snd_notMem_mordukhovichNormalCone_epigraphSet_epigraphStepFun_zero_zero`.
- `VariationalAnalysis.norm_le_of_mem_frechetSubdiff_of_lipschitzWith`,
  `VariationalAnalysis.norm_le_one_of_mem_frechetSubdiff_infDist`,
  `VariationalAnalysis.frechetSubdiff_infDist_of_mem`,
  `VariationalAnalysis.mem_frechetSubdiff_norm_sub_iff_of_ne`,
  `VariationalAnalysis.mem_frechetSubdiff_norm_sub_of_ne`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace VariationalAnalysis

/-! ### Private Helpers -/

section PrivateHelpers

private lemma opNorm_le_of_apply_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {ξ : StrongDual ℝ X} {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : X, ξ v ≤ C * ‖v‖) : ‖ξ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h' := h (-v); rw [ξ.map_neg, norm_neg] at h'; linarith, h v⟩

private lemma apply_eq_zero_of_norm_eq_zero {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (ξ : StrongDual ℝ X) {v : X} (hv : ‖v‖ = 0) : ξ v = 0 := by
  have h := ξ.le_opNorm v
  rw [hv, mul_zero, Real.norm_eq_abs, abs_nonpos_iff] at h
  exact h

private lemma clm_prod_real_decomp {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (ζ : StrongDual ℝ (X × ℝ)) :
    ζ = (ζ.comp (ContinuousLinearMap.inl ℝ X ℝ)).comp (ContinuousLinearMap.fst ℝ X ℝ) +
      ζ (0, 1) • ContinuousLinearMap.snd ℝ X ℝ :=
  ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ by
    have h : (v, t) = (v, 0) + t • ((0 : X), (1 : ℝ)) := by ext <;> simp
    change ζ (v, t) = ζ (v, 0) + ζ (0, 1) * t
    conv_lhs => rw [h]
    rw [ζ.map_add, ζ.map_smul, smul_eq_mul]
    ring

private lemma tendsto_toReal_of_tendsto_coe {α : Type*} {l : Filter α} {g : α → EReal} {a : ℝ}
    (hg : Tendsto g l (𝓝 (a : EReal))) :
    Tendsto (fun i ↦ (g i).toReal) l (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : Set.Ioo ((a - ε : ℝ) : EReal) ((a + ε : ℝ) : EReal) ∈ 𝓝 (a : EReal) :=
    Ioo_mem_nhds (EReal.coe_lt_coe_iff.2 (sub_lt_self a hε))
      (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right a hε))
  filter_upwards [hg.eventually hmem] with i ⟨hlo, hhi⟩
  have hbot : g i ≠ ⊥ := fun h ↦ not_lt_bot (h ▸ hlo)
  have htop : g i ≠ ⊤ := fun h ↦ not_top_lt (h ▸ hhi)
  have heq : g i = ((g i).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [heq, EReal.coe_lt_coe_iff] at hlo hhi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end PrivateHelpers

/-! ### Fréchet Singular Subdifferential -/

section FrechetSingularSeminormed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Fréchet (regular) singular subdifferential of `f : X → EReal` at `x : X`, empty when
`f x = ⊥` or `f x = ⊤`, and otherwise consisting of all `ξ : StrongDual ℝ X` whose horizontal
epigraphical lift `(u, t) ↦ ξ u` belongs to
`frechetNormalCone (epigraphSet f) (x, (f x).toReal)`. -/
def frechetSingularSubdiff (f : X → EReal) (x : X) : Set (StrongDual ℝ X) :=
  {ξ | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
    ξ.comp (ContinuousLinearMap.fst ℝ X ℝ) ∈
      frechetNormalCone (epigraphSet f) (x, (f x).toReal)}

/-- Definitional unfolding of `VariationalAnalysis.frechetSingularSubdiff`. -/
theorem frechetSingularSubdiff_def (f : X → EReal) (x : X) :
    frechetSingularSubdiff f x =
      {ξ | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
        ξ.comp (ContinuousLinearMap.fst ℝ X ℝ) ∈
          frechetNormalCone (epigraphSet f) (x, (f x).toReal)} := rfl

/-- Membership characterization for `VariationalAnalysis.frechetSingularSubdiff`. -/
@[simp, grind =]
theorem mem_frechetSingularSubdiff_iff {f : X → EReal} {x : X} {ξ : StrongDual ℝ X} :
    ξ ∈ frechetSingularSubdiff f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
        ξ.comp (ContinuousLinearMap.fst ℝ X ℝ) ∈
          frechetNormalCone (epigraphSet f) (x, (f x).toReal) := Iff.rfl

/-- The Fréchet singular subdifferential of a real-valued function `f : X → ℝ` at `x : X`. -/
def frechetSingularSubdiffReal (f : X → ℝ) (x : X) : Set (StrongDual ℝ X) :=
  frechetSingularSubdiff (fun z ↦ (f z : EReal)) x

/-- Definitional unfolding of `VariationalAnalysis.frechetSingularSubdiffReal`. -/
theorem frechetSingularSubdiffReal_def (f : X → ℝ) (x : X) :
    frechetSingularSubdiffReal f x = frechetSingularSubdiff (fun z ↦ (f z : EReal)) x := rfl

/-- Membership characterization for `VariationalAnalysis.frechetSingularSubdiffReal`. -/
@[simp, grind =]
theorem mem_frechetSingularSubdiffReal_iff {f : X → ℝ} {x : X} {ξ : StrongDual ℝ X} :
    ξ ∈ frechetSingularSubdiffReal f x ↔
      ξ.comp (ContinuousLinearMap.fst ℝ X ℝ) ∈
        frechetNormalCone (epigraphSet (fun z ↦ (f z : EReal))) (x, f x) := by
  simp only [frechetSingularSubdiffReal_def, mem_frechetSingularSubdiff_iff, ne_eq,
    EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe, true_and]

/-- Where `f x = ⊥`, `frechetSingularSubdiff f x` is empty. -/
theorem frechetSingularSubdiff_of_eq_bot {f : X → EReal} {x : X} (hx : f x = ⊥) :
    frechetSingularSubdiff f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hξ ↦ hξ.1 hx

/-- Where `f x = ⊤`, `frechetSingularSubdiff f x` is empty. -/
theorem frechetSingularSubdiff_of_eq_top {f : X → EReal} {x : X} (hx : f x = ⊤) :
    frechetSingularSubdiff f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hξ ↦ hξ.2.1 hx

/-- The zero functional belongs to `frechetSingularSubdiff f x` iff `f x` is finite. -/
@[grind =]
theorem zero_mem_frechetSingularSubdiff_iff {f : X → EReal} {x : X} :
    (0 : StrongDual ℝ X) ∈ frechetSingularSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ := by
  rw [mem_frechetSingularSubdiff_iff, ContinuousLinearMap.zero_comp,
    zero_mem_frechetNormalCone_iff, mem_epigraphSet_iff]
  exact ⟨fun ⟨hb, ht, _⟩ ↦ ⟨hb, ht⟩, fun ⟨hb, ht⟩ ↦ ⟨hb, ht, (EReal.coe_toReal ht hb).ge⟩⟩

/-- The zero functional always belongs to `frechetSingularSubdiffReal f x`. -/
theorem zero_mem_frechetSingularSubdiffReal (f : X → ℝ) (x : X) :
    (0 : StrongDual ℝ X) ∈ frechetSingularSubdiffReal f x := by
  rw [frechetSingularSubdiffReal_def, zero_mem_frechetSingularSubdiff_iff]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- `frechetSingularSubdiff f x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_frechetSingularSubdiff {f : X → EReal} {x : X} {c : ℝ} {ξ : StrongDual ℝ X}
    (hc : 0 ≤ c) (hξ : ξ ∈ frechetSingularSubdiff f x) :
    c • ξ ∈ frechetSingularSubdiff f x :=
  ⟨hξ.1, hξ.2.1, ContinuousLinearMap.smul_comp c ξ (ContinuousLinearMap.fst ℝ X ℝ) ▸
    smul_mem_frechetNormalCone hc hξ.2.2⟩

/-- `frechetSingularSubdiff f x` is closed under addition. -/
theorem add_mem_frechetSingularSubdiff {f : X → EReal} {x : X} {ξ₁ ξ₂ : StrongDual ℝ X}
    (h₁ : ξ₁ ∈ frechetSingularSubdiff f x) (h₂ : ξ₂ ∈ frechetSingularSubdiff f x) :
    ξ₁ + ξ₂ ∈ frechetSingularSubdiff f x :=
  ⟨h₁.1, h₁.2.1, ContinuousLinearMap.add_comp ξ₁ ξ₂ (ContinuousLinearMap.fst ℝ X ℝ) ▸
    add_mem_frechetNormalCone h₁.2.2 h₂.2.2⟩

/-- At every point `x : X`, `frechetSingularSubdiff f x` is convex. -/
theorem convex_frechetSingularSubdiff (f : X → EReal) (x : X) :
    Convex ℝ (frechetSingularSubdiff f x) :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦ add_mem_frechetSingularSubdiff
    (smul_mem_frechetSingularSubdiff ha h₁) (smul_mem_frechetSingularSubdiff hb h₂)

/-- At every point `x : X`, `frechetSingularSubdiff f x` is norm-closed in `StrongDual ℝ X`. -/
theorem isClosed_frechetSingularSubdiff (f : X → EReal) (x : X) :
    IsClosed (frechetSingularSubdiff f x) := by
  by_cases hfin : f x ≠ ⊥ ∧ f x ≠ ⊤
  · have hcont : Continuous
        (fun ξ : StrongDual ℝ X ↦ ξ.comp (ContinuousLinearMap.fst ℝ X ℝ)) :=
      ((ContinuousLinearMap.compL ℝ (X × ℝ) X ℝ).flip
        (ContinuousLinearMap.fst ℝ X ℝ)).continuous
    rw [show frechetSingularSubdiff f x =
        (fun ξ : StrongDual ℝ X ↦ ξ.comp (ContinuousLinearMap.fst ℝ X ℝ)) ⁻¹'
          frechetNormalCone (epigraphSet f) (x, (f x).toReal) by
      ext ξ; simp [hfin.1, hfin.2]]
    exact (isClosed_frechetNormalCone _ _).preimage hcont
  · rw [show frechetSingularSubdiff f x = ∅ from
        eq_empty_of_forall_notMem fun _ h ↦ hfin ⟨h.1, h.2.1⟩]
    exact isClosed_empty

/-- `frechetSingularSubdiffReal f x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_frechetSingularSubdiffReal {f : X → ℝ} {x : X} {c : ℝ} {ξ : StrongDual ℝ X}
    (hc : 0 ≤ c) (hξ : ξ ∈ frechetSingularSubdiffReal f x) :
    c • ξ ∈ frechetSingularSubdiffReal f x :=
  smul_mem_frechetSingularSubdiff hc hξ

/-- `frechetSingularSubdiffReal f x` is closed under addition. -/
theorem add_mem_frechetSingularSubdiffReal {f : X → ℝ} {x : X} {ξ₁ ξ₂ : StrongDual ℝ X}
    (h₁ : ξ₁ ∈ frechetSingularSubdiffReal f x) (h₂ : ξ₂ ∈ frechetSingularSubdiffReal f x) :
    ξ₁ + ξ₂ ∈ frechetSingularSubdiffReal f x :=
  add_mem_frechetSingularSubdiff h₁ h₂

/-- At every point `x : X`, `frechetSingularSubdiffReal f x` is convex. -/
theorem convex_frechetSingularSubdiffReal (f : X → ℝ) (x : X) :
    Convex ℝ (frechetSingularSubdiffReal f x) :=
  convex_frechetSingularSubdiff _ x

/-- At every point `x : X`, `frechetSingularSubdiffReal f x` is norm-closed in `StrongDual ℝ X`. -/
theorem isClosed_frechetSingularSubdiffReal (f : X → ℝ) (x : X) :
    IsClosed (frechetSingularSubdiffReal f x) :=
  isClosed_frechetSingularSubdiff _ x

/-- Every Fréchet normal `ζ` to `epigraphSet f` at any point `p : X × ℝ` has nonpositive vertical
component `ζ (0, 1) ≤ 0`. -/
theorem snd_nonpos_of_mem_frechetNormalCone_epigraphSet {f : X → EReal} {p : X × ℝ}
    {ζ : StrongDual ℝ (X × ℝ)} (hζ : ζ ∈ frechetNormalCone (epigraphSet f) p) :
    ζ (0, 1) ≤ 0 := by
  rw [mem_frechetNormalCone_iff_exists_pos] at hζ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := hζ.2 ε hε
  let t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  have hsub : (p.1, p.2 + t) - p = t • ((0 : X), (1 : ℝ)) := by ext <;> simp
  have hnorm : ‖(p.1, p.2 + t) - p‖ = t := by
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.le, Prod.norm_def]
    simp
  have hp_epi : (p.1, p.2 + t) ∈ epigraphSet f :=
    mem_epigraphSet_iff.2 ((mem_epigraphSet_iff.1 hζ.1).trans
      (EReal.coe_le_coe_iff.2 (by linarith)))
  have hineq := hball (p.1, p.2 + t) hp_epi (hnorm.symm ▸ half_lt_self hδ)
  rw [hnorm, hsub, ζ.map_smul, smul_eq_mul] at hineq
  have hmul : t * ζ (0, 1) ≤ t * ε := by linarith
  linarith [(mul_le_mul_iff_right₀ ht).1 hmul]

/-- Horizontal epigraph normal projection: if `f x` is finite and
`ζ ∈ frechetNormalCone (epigraphSet f) (x, (f x).toReal)` satisfies `ζ (0, 1) = 0`, then
`ζ.comp (ContinuousLinearMap.inl ℝ X ℝ) ∈ frechetSingularSubdiff f x`. -/
theorem inl_mem_frechetSingularSubdiff_of_mem_frechetNormalCone_epigraphSet
    {f : X → EReal} {x : X} {ζ : StrongDual ℝ (X × ℝ)}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤)
    (hζ : ζ ∈ frechetNormalCone (epigraphSet f) (x, (f x).toReal))
    (hzero : ζ (0, 1) = 0) :
    ζ.comp (ContinuousLinearMap.inl ℝ X ℝ) ∈ frechetSingularSubdiff f x := by
  refine ⟨hbot, htop, ?_⟩
  have heq : (ζ.comp (ContinuousLinearMap.inl ℝ X ℝ)).comp (ContinuousLinearMap.fst ℝ X ℝ) = ζ := by
    conv_rhs => rw [clm_prod_real_decomp ζ, hzero, zero_smul, add_zero]
  rwa [heq]

/-- Non-horizontal epigraph normal projection: if `f x` is finite and
`ζ ∈ frechetNormalCone (epigraphSet f) (x, (f x).toReal)` satisfies `ζ (0, 1) < 0`, then
`(-ζ (0, 1))⁻¹ • ζ.comp (ContinuousLinearMap.inl ℝ X ℝ) ∈ frechetSubdiff f x`. -/
theorem smul_inl_mem_frechetSubdiff_of_mem_frechetNormalCone_epigraphSet
    {f : X → EReal} {x : X} {ζ : StrongDual ℝ (X × ℝ)}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤)
    (hζ : ζ ∈ frechetNormalCone (epigraphSet f) (x, (f x).toReal))
    (hneg : ζ (0, 1) < 0) :
    (-ζ (0, 1))⁻¹ • ζ.comp (ContinuousLinearMap.inl ℝ X ℝ) ∈ frechetSubdiff f x := by
  let c : ℝ := -ζ (0, 1)
  have hc_pos : 0 < c := neg_pos.2 hneg
  let ξ : StrongDual ℝ X := c⁻¹ • ζ.comp (ContinuousLinearMap.inl ℝ X ℝ)
  let r : ℝ := (f x).toReal
  have hepi_lin : epigraphLinear ξ = c⁻¹ • ζ :=
    ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ by
      have hdecomp := congrArg (· (v, t)) (clm_prod_real_decomp ζ)
      simp only [epigraphLinear_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, ξ] at hdecomp ⊢
      rw [hdecomp, show ζ (0, 1) = -c by dsimp [c]; ring]
      field_simp [hc_pos.ne']
      ring
  have hmem_epi : epigraphLinear ξ ∈ frechetNormalCone (epigraphSet f) (x, r) := by
    rw [hepi_lin]
    exact smul_mem_frechetNormalCone (inv_nonneg.2 hc_pos.le) hζ
  rw [mem_frechetSubdiff_iff_exists_pos]
  refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  let M : ℝ := 1 + ‖ξ‖ + ε / 2
  have hM_pos : 0 < M := by positivity
  let ε' : ℝ := min (1 / 2) (ε / (4 * M))
  have hε'_pos : 0 < ε' := lt_min (by positivity) (div_pos hε (by positivity))
  obtain ⟨δ, hδ, hball⟩ := (mem_frechetNormalCone_iff_exists_pos.1 hmem_epi).2 ε' hε'_pos
  refine ⟨δ / M, div_pos hδ hM_pos, fun y hy_norm ↦ ?_⟩
  by_contra! hlt
  by_cases hy0 : ‖y - x‖ = 0
  · have hξ0 : ξ (y - x) = 0 := apply_eq_zero_of_norm_eq_zero ξ hy0
    rw [hy0, hξ0, add_zero, mul_zero, sub_zero] at hlt
    obtain ⟨a, hfa, har⟩ := EReal.exists_between_coe_real hlt
    let t : ℝ := min (δ / 2) (r - a)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (sub_pos.2 (EReal.coe_lt_coe_iff.1 har))
    have ht_epi : (y, r - t) ∈ epigraphSet f :=
      mem_epigraphSet_iff.2 (hfa.le.trans
        (EReal.coe_le_coe_iff.2 (by linarith [min_le_right (δ / 2) (r - a)])))
    have ht_norm : ‖(y, r - t) - (x, r)‖ = t := by
      rw [Prod.norm_def]
      change max ‖y - x‖ ‖(r - t) - r‖ = t
      rw [hy0, show (r - t) - r = -t by ring, norm_neg, Real.norm_of_nonneg ht_pos.le,
        max_eq_right ht_pos.le]
    have hineq := hball (y, r - t) ht_epi
      (ht_norm.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hδ))
    have hphi : epigraphLinear ξ ((y, r - t) - (x, r)) = t := by
      change ξ (y - x) - ((r - t) - r) = t
      rw [hξ0]; ring
    rw [hphi, ht_norm] at hineq
    have hle_half : ε' * t ≤ (1 / 2) * t :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) ht_pos.le
    linarith
  · have hpos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    let s : ℝ := r + ξ (y - x) - (ε / 2) * ‖y - x‖
    have hs_epi : (y, s) ∈ epigraphSet f :=
      mem_epigraphSet_iff.2 (hlt.le.trans
        (EReal.coe_le_coe_iff.2 (by dsimp [s, r]; linarith [mul_pos hε hpos])))
    have hsr_norm : ‖s - r‖ ≤ M * ‖y - x‖ := by
      have hs_sub : s - r = ξ (y - x) - (ε / 2) * ‖y - x‖ := by dsimp [s]; ring
      rw [hs_sub]
      calc ‖ξ (y - x) - (ε / 2) * ‖y - x‖‖
          ≤ ‖ξ (y - x)‖ + ‖(ε / 2) * ‖y - x‖‖ := norm_sub_le _ _
        _ ≤ ‖ξ‖ * ‖y - x‖ + (ε / 2) * ‖y - x‖ := by
            gcongr
            · exact ξ.le_opNorm (y - x)
            · rw [Real.norm_of_nonneg (by positivity)]
        _ ≤ M * ‖y - x‖ := by dsimp [M]; nlinarith
    have hprod_le : ‖(y, s) - (x, r)‖ ≤ M * ‖y - x‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ hsr_norm
      change ‖y - x‖ ≤ M * ‖y - x‖
      have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg ξ]
      nlinarith
    have hprod_lt : ‖(y, s) - (x, r)‖ < δ :=
      hprod_le.trans_lt (by rwa [lt_div_iff₀ hM_pos, mul_comm] at hy_norm)
    have hineq := hball (y, s) hs_epi hprod_lt
    have hphi : epigraphLinear ξ ((y, s) - (x, r)) = (ε / 2) * ‖y - x‖ := by
      change ξ (y - x) - (s - r) = _
      dsimp [s]; ring
    have hrhs : ε' * ‖(y, s) - (x, r)‖ ≤ (ε / 4) * ‖y - x‖ := by
      calc ε' * ‖(y, s) - (x, r)‖
          ≤ (ε / (4 * M)) * ‖(y, s) - (x, r)‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ ≤ (ε / (4 * M)) * (M * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left hprod_le (div_pos hε (by positivity)).le
        _ = (ε / 4) * ‖y - x‖ := by field_simp
    rw [hphi] at hineq
    linarith [hineq.trans hrhs, mul_pos hε hpos]

/-- Locally Lipschitz collapse for extended-real functionals: if `f` is finite and Lipschitz on a
neighborhood `s ∈ 𝓝 x`, then `frechetSingularSubdiff f x = {0}`. -/
theorem frechetSingularSubdiff_eq_singleton_zero_of_lipschitz
    {f : X → EReal} {s : Set X} {x : X} {K : ℝ}
    (hs : s ∈ 𝓝 x) (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) (hK : 0 ≤ K)
    (hLip : ∀ y ∈ s, f y ≠ ⊥ ∧ f y ≠ ⊤ ∧ |(f y).toReal - (f x).toReal| ≤ K * ‖y - x‖) :
    frechetSingularSubdiff f x = {0} := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_)
    (singleton_subset_iff.2 (zero_mem_frechetSingularSubdiff_iff.2 ⟨hbot, htop⟩))
  rw [mem_singleton_iff]
  have hle : ∀ v : X, ξ v ≤ 0 := by
    intro v
    by_cases hv0 : ‖v‖ = 0
    · rw [apply_eq_zero_of_norm_eq_zero ξ hv0]
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      let M : ℝ := max 1 K
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 K)
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hs
      obtain ⟨r₂, hr₂, hball₂⟩ :=
        (mem_frechetNormalCone_iff_exists_pos.1 hξ.2.2).2 (δ / (M * ‖v‖))
          (div_pos hδ (mul_pos hM_pos hv_pos))
      let t : ℝ := min r₁ (r₂ / M) / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos (lt_min hr₁ (div_pos hr₂ hM_pos)) (by positivity)
      have htv_eq : t * ‖v‖ = min r₁ (r₂ / M) / 2 := by dsimp [t]; field_simp
      have htv_lt : t * ‖v‖ < min r₁ (r₂ / M) :=
        htv_eq ▸ half_lt_self (lt_min hr₁ (div_pos hr₂ hM_pos))
      let y : X := x + t • v
      have hy_norm : ‖y - x‖ = t * ‖v‖ := by
        dsimp [y]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hy_s : y ∈ s := hball₁ (by
        rw [Metric.mem_ball, dist_eq_norm, hy_norm]
        exact htv_lt.trans_le (min_le_left _ _))
      obtain ⟨hy_bot, hy_top, hy_lip⟩ := hLip y hy_s
      let β : ℝ := (f x).toReal + K * (t * ‖v‖)
      have hp_epi : (y, β) ∈ epigraphSet f := by
        rw [mem_epigraphSet_iff, ← EReal.coe_toReal hy_top hy_bot, EReal.coe_le_coe_iff]
        dsimp [β]
        linarith [le_abs_self ((f y).toReal - (f x).toReal), hy_norm ▸ hy_lip]
      have hp_norm_le : ‖(y, β) - (x, (f x).toReal)‖ ≤ M * (t * ‖v‖) := by
        rw [Prod.norm_def]
        change max ‖y - x‖ ‖β - (f x).toReal‖ ≤ M * (t * ‖v‖)
        rw [hy_norm, show β - (f x).toReal = K * (t * ‖v‖) by dsimp [β]; ring,
          Real.norm_of_nonneg (mul_nonneg hK (by positivity))]
        have htv_nn : 0 ≤ t * ‖v‖ := by positivity
        exact max_le
          (by linarith [mul_le_mul_of_nonneg_right (le_max_left 1 K) htv_nn])
          (mul_le_mul_of_nonneg_right (le_max_right 1 K) htv_nn)
      have hp_norm_lt : ‖(y, β) - (x, (f x).toReal)‖ < r₂ := by
        have hlt_r₂ : t * ‖v‖ < r₂ / M := htv_lt.trans_le (min_le_right _ _)
        exact hp_norm_le.trans_lt (by rwa [lt_div_iff₀ hM_pos, mul_comm] at hlt_r₂)
      have hineq := hball₂ (y, β) hp_epi hp_norm_lt
      have hlhs : (ξ.comp (ContinuousLinearMap.fst ℝ X ℝ)) ((y, β) - (x, (f x).toReal)) =
          t * ξ v := by
        change ξ (y - x) = t * ξ v
        dsimp [y]; rw [add_sub_cancel_left, ξ.map_smul, smul_eq_mul]
      have hrhs : (δ / (M * ‖v‖)) * ‖(y, β) - (x, (f x).toReal)‖ ≤ t * δ := by
        calc (δ / (M * ‖v‖)) * ‖(y, β) - (x, (f x).toReal)‖
            ≤ (δ / (M * ‖v‖)) * (M * (t * ‖v‖)) :=
              mul_le_mul_of_nonneg_left hp_norm_le (by positivity)
          _ = t * δ := by field_simp
      rw [hlhs] at hineq
      linarith [(mul_le_mul_iff_right₀ ht_pos).1 (hineq.trans hrhs)]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change ξ v = 0
  exact le_antisymm (hle v) (by have hneg := hle (-v); rw [ξ.map_neg] at hneg; linarith)

/-- Locally Lipschitz collapse for real-valued functions: if `f : X → ℝ` satisfies
`LipschitzOnWith K f s` on `s ∈ 𝓝 x`, then `frechetSingularSubdiffReal f x = {0}`. -/
theorem frechetSingularSubdiffReal_eq_singleton_zero_of_lipschitzOnWith
    {f : X → ℝ} {K : ℝ≥0} {s : Set X} {x : X}
    (hs : s ∈ 𝓝 x) (hLip : LipschitzOnWith K f s) :
    frechetSingularSubdiffReal f x = {0} := by
  rw [frechetSingularSubdiffReal_def]
  refine frechetSingularSubdiff_eq_singleton_zero_of_lipschitz hs
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _) K.coe_nonneg fun y hy ↦
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
  simpa only [EReal.toReal_coe, ← Real.dist_eq, dist_eq_norm] using
    hLip.dist_le_mul y hy x (mem_of_mem_nhds hs)

end FrechetSingularSeminormed

section FrechetSingularNontrivial

/-- On every nontrivial real normed space `X`, there exist a proper lower semicontinuous functional
`f : X → EReal` and a point `x : X` with `f x ≠ ⊤` such that `frechetSingularSubdiff f x ≠ {0}`. -/
theorem exists_nontrivial_frechetSingularSubdiff_ne_singleton_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    ∃ (f : X → EReal) (x : X),
      (∀ y, f y ≠ ⊥) ∧ LowerSemicontinuous f ∧ f x ≠ ⊤ ∧
        frechetSingularSubdiff f x ≠ {0} := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨ξ, _, hξ_apply⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
  have hξ_ne : ξ ≠ 0 := fun h ↦ hv (by simpa [h] using hξ_apply.symm)
  let S : Set X := {u : X | ξ u ≤ 0}
  have h0S : (0 : X) ∈ S := by simp [S]
  have hS_closed : IsClosed S := isClosed_Iic.preimage ξ.continuous
  refine ⟨charIndicator S, 0, charIndicator_ne_bot S,
    lowerSemicontinuous_charIndicator_iff.2 hS_closed,
    by rw [charIndicator_of_mem h0S]; exact EReal.coe_ne_top 0, ?_⟩
  intro heq
  have hmem : ξ ∈ frechetSingularSubdiff (charIndicator S) 0 := by
    rw [mem_frechetSingularSubdiff_iff, charIndicator_of_mem h0S]
    refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, ?_⟩
    rw [EReal.toReal_zero, mem_frechetNormalCone_iff]
    refine ⟨mem_epigraphSet_iff.2 (by rw [charIndicator_of_mem h0S]; exact le_rfl),
      fun ε hε ↦ eventually_nhdsWithin_iff.2 (Eventually.of_forall fun p hp ↦ ?_)⟩
    rw [mem_epigraphSet_iff] at hp
    have hp1 : p.1 ∈ S := by
      by_contra hnot
      rw [charIndicator_of_notMem hnot, top_le_iff] at hp
      exact EReal.coe_ne_top p.2 hp
    have hle0 : (ξ.comp (ContinuousLinearMap.fst ℝ X ℝ)) (p - (0, 0)) ≤ 0 := by
      simpa [S] using hp1
    exact hle0.trans (mul_nonneg hε.le (norm_nonneg _))
  rw [heq, mem_singleton_iff] at hmem
  exact hξ_ne hmem

end FrechetSingularNontrivial

/-! ### Vertical Downward Shift Inclusions on Epigraph Normal Cones -/

section VerticalShift

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Downward vertical shift inclusion for analytic `ε`-normal sets on epigraphs: if `f z ≠ ⊥` and
`(z, r) ∈ epigraphSet f`, then
`epsNormalSet ε (epigraphSet f) (z, r) ⊆ epsNormalSet ε (epigraphSet f) (z, (f z).toReal)`. -/
theorem epsNormalSet_epigraphSet_subset {ε : ℝ} {f : X → EReal} {z : X} {r : ℝ}
    (hz : f z ≠ ⊥) (hzr : (z, r) ∈ epigraphSet f) :
    epsNormalSet ε (epigraphSet f) (z, r) ⊆
      epsNormalSet ε (epigraphSet f) (z, (f z).toReal) := by
  have hzr_le : f z ≤ (r : EReal) := mem_epigraphSet_iff.1 hzr
  have hz_top : f z ≠ ⊤ := fun h ↦ EReal.coe_ne_top r (top_le_iff.1 (h ▸ hzr_le))
  have hz_eq : f z = ((f z).toReal : EReal) := (EReal.coe_toReal hz_top hz).symm
  have hle_r : (f z).toReal ≤ r := EReal.coe_le_coe_iff.1 (hz_eq ▸ hzr_le)
  let d : ℝ := r - (f z).toReal
  have hd : 0 ≤ d := sub_nonneg.2 hle_r
  intro ζ hζ
  rw [mem_epsNormalSet_iff_exists_pos] at hζ ⊢
  refine ⟨hζ.1, mem_epigraphSet_iff.2 hz_eq.le, fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hζ.2.2 η hη
  refine ⟨δ, hδ, fun p hp hp_norm ↦ ?_⟩
  let q : X × ℝ := (p.1, p.2 + d)
  have hq_epi : q ∈ epigraphSet f :=
    mem_epigraphSet_iff.2 ((mem_epigraphSet_iff.1 hp).trans
      (EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right hd)))
  have hsub : q - (z, r) = p - (z, (f z).toReal) := by
    ext
    · rfl
    · dsimp [q, d]; ring
  simpa only [hsub] using hball q hq_epi (hsub.symm ▸ hp_norm)

/-- Downward vertical shift inclusion for Fréchet normal cones on epigraphs: if `f z ≠ ⊥` and
`(z, r) ∈ epigraphSet f`, then
`frechetNormalCone (epigraphSet f) (z, r) ⊆ frechetNormalCone (epigraphSet f) (z, (f z).toReal)`. -/
theorem frechetNormalCone_epigraphSet_subset {f : X → EReal} {z : X} {r : ℝ}
    (hz : f z ≠ ⊥) (hzr : (z, r) ∈ epigraphSet f) :
    frechetNormalCone (epigraphSet f) (z, r) ⊆
      frechetNormalCone (epigraphSet f) (z, (f z).toReal) := by
  simpa only [epsNormalSet_zero_eq_frechetNormalCone] using
    epsNormalSet_epigraphSet_subset (ε := 0) hz hzr

/-- Downward vertical shift inclusion for Mordukhovich normal cones on epigraphs under continuity:
if `∀ x, f x ≠ ⊥`, `(z, r) ∈ epigraphSet f`, and `ContinuousAt f z`, then
`mordukhovichNormalCone (epigraphSet f) (z, r) ⊆
  mordukhovichNormalCone (epigraphSet f) (z, (f z).toReal)`. -/
theorem mordukhovichNormalCone_epigraphSet_subset_of_continuousAt
    {f : X → EReal} {z : X} {r : ℝ}
    (hf_bot : ∀ x, f x ≠ ⊥) (hzr : (z, r) ∈ epigraphSet f) (hcont : ContinuousAt f z) :
    mordukhovichNormalCone (epigraphSet f) (z, r) ⊆
      mordukhovichNormalCone (epigraphSet f) (z, (f z).toReal) := by
  have hzr_le : f z ≤ (r : EReal) := mem_epigraphSet_iff.1 hzr
  have hz_top : f z ≠ ⊤ := fun h ↦ EReal.coe_ne_top r (top_le_iff.1 (h ▸ hzr_le))
  have hz_eq : f z = ((f z).toReal : EReal) := (EReal.coe_toReal hz_top (hf_bot z)).symm
  intro ζ hζ
  rcases mem_mordukhovichNormalCone_iff.1 hζ with
    ⟨_, p, ε, η, hε0, hε, hp_epi, hp_lim, hmem, hweak⟩
  have hp_top : ∀ n, f (p n).1 ≠ ⊤ := fun n h ↦ by
    have hp_le : f (p n).1 ≤ ((p n).2 : EReal) := mem_epigraphSet_iff.1 (hp_epi n)
    exact EReal.coe_ne_top (p n).2 (top_le_iff.1 (h ▸ hp_le))
  let q : ℕ → X × ℝ := fun n ↦ ((p n).1, (f (p n).1).toReal)
  have hq_epi : ∀ n, q n ∈ epigraphSet f := fun n ↦
    mem_epigraphSet_iff.2 (EReal.coe_toReal (hp_top n) (hf_bot (p n).1)).ge
  have hp1_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 z) :=
    (continuous_fst.tendsto (z, r)).comp hp_lim
  have hf_lim : Tendsto (fun n ↦ f (p n).1) atTop (𝓝 (((f z).toReal : EReal))) :=
    hz_eq ▸ hcont.tendsto.comp hp1_lim
  have hq_lim : Tendsto q atTop (𝓝 (z, (f z).toReal)) :=
    hp1_lim.prodMk_nhds (tendsto_toReal_of_tendsto_coe hf_lim)
  exact mem_mordukhovichNormalCone_iff.2
    ⟨mem_epigraphSet_iff.2 hz_eq.le, q, ε, η, hε0, hε, hq_epi, hq_lim,
      fun n ↦ epsNormalSet_epigraphSet_subset (hf_bot (p n).1) (hp_epi n) (hmem n), hweak⟩

/-- Downward vertical shift inclusion for Fréchet normal cones to the epigraph of a real-valued
function `f : X → ℝ` whenever `f z ≤ r`. -/
theorem frechetNormalCone_epigraphSet_coe_subset {f : X → ℝ} {z : X} {r : ℝ} (hzr : f z ≤ r) :
    frechetNormalCone (epigraphSet (fun x ↦ (f x : EReal))) (z, r) ⊆
      frechetNormalCone (epigraphSet (fun x ↦ (f x : EReal))) (z, f z) := by
  simpa only [EReal.toReal_coe] using
    frechetNormalCone_epigraphSet_subset (f := fun x ↦ (f x : EReal))
      (EReal.coe_ne_bot _) (mem_epigraphSet_iff.2 (EReal.coe_le_coe_iff.2 hzr))

/-- Downward vertical shift inclusion for Mordukhovich normal cones to the epigraph of a
real-valued function `f : X → ℝ` continuous at `z` whenever `f z ≤ r`. -/
theorem mordukhovichNormalCone_epigraphSet_coe_subset_of_continuousAt
    {f : X → ℝ} {z : X} {r : ℝ} (hzr : f z ≤ r) (hcont : ContinuousAt f z) :
    mordukhovichNormalCone (epigraphSet (fun x ↦ (f x : EReal))) (z, r) ⊆
      mordukhovichNormalCone (epigraphSet (fun x ↦ (f x : EReal))) (z, f z) := by
  simpa only [EReal.toReal_coe] using
    mordukhovichNormalCone_epigraphSet_subset_of_continuousAt
      (f := fun x ↦ (f x : EReal)) (fun _ ↦ EReal.coe_ne_bot _)
      (mem_epigraphSet_iff.2 (EReal.coe_le_coe_iff.2 hzr))
      (continuous_coe_real_ereal.continuousAt.comp hcont)

end VerticalShift

/-! ### Discontinuous Epigraph Vertical Shift Counterexample -/

section StepFunCounterexample

/-- Step-linear counterexample function on `ℝ`, equal to `1` for `0 < x` and `x` for `x ≤ 0`,
demonstrating that downward vertical shift of `mordukhovichNormalCone` on `epigraphSet` fails
without continuity at the basepoint even for lower semicontinuous functions. -/
noncomputable def epigraphStepFun (x : ℝ) : ℝ :=
  if 0 < x then 1 else x

/-- Definitional unfolding of `VariationalAnalysis.epigraphStepFun`. -/
theorem epigraphStepFun_def (x : ℝ) :
    epigraphStepFun x = if 0 < x then 1 else x := rfl

/-- On `(0, ∞)`, `epigraphStepFun x = 1`. -/
@[simp, grind =]
theorem epigraphStepFun_of_pos {x : ℝ} (hx : 0 < x) : epigraphStepFun x = 1 := by
  simp [epigraphStepFun_def, hx]

/-- On `(-∞, 0]`, `epigraphStepFun x = x`. -/
theorem epigraphStepFun_of_nonpos {x : ℝ} (hx : x ≤ 0) : epigraphStepFun x = x := by
  simp [epigraphStepFun_def, hx.not_gt]

/-- At `0`, `epigraphStepFun 0 = 0`. -/
@[simp, grind =]
theorem epigraphStepFun_zero : epigraphStepFun 0 = 0 :=
  epigraphStepFun_of_nonpos le_rfl

/-- `epigraphStepFun` is globally lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_epigraphStepFun : LowerSemicontinuous epigraphStepFun := by
  intro x a ha
  change a < epigraphStepFun x at ha
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [epigraphStepFun_of_nonpos hx.le] at ha
    filter_upwards [Iio_mem_nhds hx, Ioi_mem_nhds ha] with y hy0 hya
    change a < epigraphStepFun y
    rwa [epigraphStepFun_of_nonpos hy0.le]
  · rw [epigraphStepFun_zero] at ha
    filter_upwards [Ioi_mem_nhds ha] with y hya
    change a < epigraphStepFun y
    rcases lt_or_ge 0 y with hy | hy
    · rw [epigraphStepFun_of_pos hy]
      linarith
    · rwa [epigraphStepFun_of_nonpos hy]
  · rw [epigraphStepFun_of_pos hx] at ha
    filter_upwards [Ioi_mem_nhds hx] with y hy
    change a < epigraphStepFun y
    rwa [epigraphStepFun_of_pos hy]

/-- `epigraphStepFun` is discontinuous at `0`. -/
theorem not_continuousAt_epigraphStepFun_zero : ¬ ContinuousAt epigraphStepFun 0 := by
  intro hcont
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hu_pos : ∀ n, 0 < u n := fun n ↦ by dsimp [u]; positivity
  have hu_lim : Tendsto u atTop (𝓝 (0 : ℝ)) := by
    simpa [u] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hf_lim : Tendsto (fun n ↦ epigraphStepFun (u n)) atTop (𝓝 (epigraphStepFun 0)) :=
    hcont.tendsto.comp hu_lim
  have hf_one : Tendsto (fun n ↦ epigraphStepFun (u n)) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr fun n ↦ (epigraphStepFun_of_pos (hu_pos n)).symm
  rw [epigraphStepFun_zero] at hf_lim
  exact one_ne_zero (tendsto_nhds_unique hf_one hf_lim)

/-- Exact characterization of the Mordukhovich normal cone to the epigraph of `epigraphStepFun` at
`(0, 0)`: `ζ` belongs to the cone iff `0 ≤ ζ (1, 0) + ζ (0, 1)` and `ζ (0, 1) ≤ 0`. -/
theorem mem_mordukhovichNormalCone_epigraphSet_epigraphStepFun_zero_iff
    {ζ : StrongDual ℝ (ℝ × ℝ)} :
    ζ ∈ mordukhovichNormalCone (epigraphSet (fun x ↦ (epigraphStepFun x : EReal))) (0, 0) ↔
      0 ≤ ζ (1, 0) + ζ (0, 1) ∧ ζ (0, 1) ≤ 0 := by
  let C : Set (ℝ × ℝ) := {p | p.1 ≤ 0 ∧ p.1 ≤ p.2}
  have hC_conv : Convex ℝ C := by
    rintro p₁ ⟨hp₁0, hp₁2⟩ p₂ ⟨hp₂0, hp₂2⟩ a b ha hb _
    exact ⟨by change a * p₁.1 + b * p₂.1 ≤ 0; nlinarith,
      by change a * p₁.1 + b * p₂.1 ≤ a * p₁.2 + b * p₂.2; nlinarith⟩
  have h0C : ((0 : ℝ), (0 : ℝ)) ∈ C := ⟨le_rfl, le_rfl⟩
  have hev : epigraphSet (fun x ↦ (epigraphStepFun x : EReal)) =ᶠ[𝓝 (0, 0)] C := by
    have hopen : IsOpen {p : ℝ × ℝ | p.2 < 1} := isOpen_lt continuous_snd continuous_const
    filter_upwards [hopen.mem_nhds (show ((0 : ℝ), (0 : ℝ)).2 < 1 by norm_num)] with p hp
    rw [mem_epigraphSet_iff, EReal.coe_le_coe_iff]
    rcases lt_or_ge 0 p.1 with hpos | hnonpos
    · rw [epigraphStepFun_of_pos hpos]
      have hp_lt : p.2 < 1 := hp
      exact ⟨fun hle ↦ absurd hle hp_lt.not_ge, fun ⟨h1, _⟩ ↦ absurd h1 hpos.not_ge⟩
    · rw [epigraphStepFun_of_nonpos hnonpos]
      exact ⟨fun hle ↦ ⟨hnonpos, hle⟩, fun ⟨_, hle⟩ ↦ hle⟩
  rw [mordukhovichNormalCone_eq_of_eventuallyEq_nhds hev,
    mordukhovichNormalCone_eq_frechetNormalCone_of_convex hC_conv h0C,
    mem_frechetNormalCone_iff_of_convex hC_conv h0C]
  have hpair (x y : ℝ) : ζ ((x, y) - (0, 0)) = x * ζ (1, 0) + y * ζ (0, 1) := by
    have hsplit : (x, y) - ((0 : ℝ), (0 : ℝ)) =
        x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  constructor
  · intro h
    have h1 := h (-1, -1) ⟨by norm_num, le_rfl⟩
    have h2 := h (0, 1) ⟨le_rfl, zero_le_one⟩
    rw [hpair] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hsum, hsnd⟩ ⟨x, y⟩ ⟨hx0, hxy⟩
    rw [hpair]
    have h1 : (ζ (1, 0) + ζ (0, 1)) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsum hx0
    have h2 : ζ (0, 1) * (y - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsnd (sub_nonneg.2 hxy)
    linarith

/-- `-ContinuousLinearMap.snd ℝ ℝ ℝ` belongs to the Mordukhovich normal cone to the epigraph of
`epigraphStepFun` at `(0, 1)`. -/
theorem neg_snd_mem_mordukhovichNormalCone_epigraphSet_epigraphStepFun_zero_one :
    -ContinuousLinearMap.snd ℝ ℝ ℝ ∈
      mordukhovichNormalCone (epigraphSet (fun x ↦ (epigraphStepFun x : EReal))) (0, 1) := by
  let S : Set (ℝ × ℝ) := epigraphSet (fun x ↦ (epigraphStepFun x : EReal))
  let p : ℕ → ℝ × ℝ := fun n ↦ (((n : ℝ) + 1)⁻¹, 1)
  have hp_pos : ∀ n, 0 < (p n).1 := fun n ↦ by dsimp [p]; positivity
  have hp_mem : ∀ n, p n ∈ S := fun n ↦ by
    rw [mem_epigraphSet_iff, EReal.coe_le_coe_iff, epigraphStepFun_of_pos (hp_pos n)]
  have hu_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hp_lim : Tendsto p atTop (𝓝 ((0 : ℝ), (1 : ℝ))) :=
    hu_lim.prodMk_nhds tendsto_const_nhds
  have hnorm_mem : ∀ n, -ContinuousLinearMap.snd ℝ ℝ ℝ ∈ epsNormalSet 0 S (p n) := fun n ↦ by
    rw [epsNormalSet_zero_eq_frechetNormalCone, mem_frechetNormalCone_iff]
    refine ⟨hp_mem n, fun ε hε ↦ eventually_nhdsWithin_iff.2 ?_⟩
    have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [hopen.mem_nhds (hp_pos n)] with q hq_pos hqS
    rw [mem_epigraphSet_iff, EReal.coe_le_coe_iff, epigraphStepFun_of_pos hq_pos] at hqS
    have hlhs : (-ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p n) ≤ 0 := by
      change -(q.2 - 1) ≤ 0
      linarith
    exact hlhs.trans (mul_nonneg hε.le (norm_nonneg _))
  exact mem_mordukhovichNormalCone_iff.2
    ⟨mem_epigraphSet_iff.2 (by simp), p, fun _ ↦ 0, fun _ ↦ -ContinuousLinearMap.snd ℝ ℝ ℝ,
      fun _ ↦ le_rfl, tendsto_const_nhds, hp_mem, hp_lim, hnorm_mem, tendsto_const_nhds⟩

/-- `-ContinuousLinearMap.snd ℝ ℝ ℝ` does not belong to the Mordukhovich normal cone to the
epigraph of `epigraphStepFun` at `(0, 0)`. -/
theorem neg_snd_notMem_mordukhovichNormalCone_epigraphSet_epigraphStepFun_zero_zero :
    -ContinuousLinearMap.snd ℝ ℝ ℝ ∉
      mordukhovichNormalCone (epigraphSet (fun x ↦ (epigraphStepFun x : EReal))) (0, 0) := by
  rw [mem_mordukhovichNormalCone_epigraphSet_epigraphStepFun_zero_iff]
  rintro ⟨hsum, _⟩
  have heval : (-ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) +
      (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) = -1 := by norm_num
  linarith

end StepFunCounterexample

/-! ### Fréchet Subdifferential of the Distance Function and Norm Function -/

section DistanceSubdiff

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every Fréchet subgradient of a globally `K`-Lipschitz real function `g : X → ℝ` has operator
norm at most `K`. -/
theorem norm_le_of_mem_frechetSubdiff_of_lipschitzWith {g : X → ℝ} {K : ℝ≥0} {x : X}
    {ξ : StrongDual ℝ X} (hg : LipschitzWith K g)
    (hξ : ξ ∈ frechetSubdiff (fun u ↦ (g u : EReal)) x) :
    ‖ξ‖ ≤ K := by
  refine opNorm_le_of_apply_le K.coe_nonneg fun v ↦ ?_
  by_cases hv0 : ‖v‖ = 0
  · rw [apply_eq_zero_of_norm_eq_zero ξ hv0, hv0, mul_zero]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
      ((mem_frechetSubdiff_coe_iff.1 hξ) (δ / ‖v‖) (div_pos hδ hv_pos))
    let t : ℝ := r / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hr (by positivity)
    have htv_lt : dist (x + t • v) x < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
        show t * ‖v‖ = r / 2 by dsimp [t]; field_simp]
      exact half_lt_self hr
    have hsub := hball htv_lt
    have hlip : g (x + t • v) - g x ≤ (K : ℝ) * (t * ‖v‖) :=
      (le_abs_self _).trans (by
        simpa [Real.dist_eq, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht_pos.le] using
          hg.dist_le_mul (x + t • v) x)
    rw [add_sub_cancel_left, ξ.map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hsub
    have hineq : t * ξ v ≤ t * ((K : ℝ) * ‖v‖ + (δ / ‖v‖) * ‖v‖) := by linarith
    rw [div_mul_cancel₀ δ hv_pos.ne', mul_le_mul_iff_right₀ ht_pos] at hineq
    exact hineq

/-- Every Fréchet subgradient of the distance function `u ↦ Metric.infDist u S` has operator norm
at most `1`. -/
theorem norm_le_one_of_mem_frechetSubdiff_infDist {S : Set X} {x : X} {ξ : StrongDual ℝ X}
    (hξ : ξ ∈ frechetSubdiff (fun u ↦ ((Metric.infDist u S : ℝ) : EReal)) x) :
    ‖ξ‖ ≤ 1 := by
  simpa using norm_le_of_mem_frechetSubdiff_of_lipschitzWith (Metric.lipschitz_infDist_pt S) hξ

/-- At any point `x ∈ S`, the Fréchet subdifferential of `u ↦ Metric.infDist u S` equals the
unit-ball truncation `frechetNormalCone S x ∩ Metric.closedBall 0 1` of the Fréchet normal cone. -/
theorem frechetSubdiff_infDist_of_mem {S : Set X} {x : X} (hx : x ∈ S) :
    frechetSubdiff (fun u ↦ ((Metric.infDist u S : ℝ) : EReal)) x =
      frechetNormalCone S x ∩ Metric.closedBall 0 1 := by
  ext ξ
  rw [mem_inter_iff, mem_closedBall_zero_iff]
  constructor
  · intro hξ
    refine ⟨?_, norm_le_one_of_mem_frechetSubdiff_infDist hξ⟩
    rw [mem_frechetNormalCone_iff]
    refine ⟨hx, fun ε hε ↦ ?_⟩
    filter_upwards [((mem_frechetSubdiff_coe_iff.1 hξ) ε hε).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hsub hyS
    rw [Metric.infDist_zero_of_mem hx, Metric.infDist_zero_of_mem hyS] at hsub
    linarith
  · rintro ⟨hN, hnorm⟩
    rw [mem_frechetSubdiff_coe_iff, Metric.infDist_zero_of_mem hx]
    intro ε hε
    let η : ℝ := ε / 2
    have hη_pos : 0 < η := half_pos hε
    obtain ⟨δ, hδ, hball⟩ := (mem_frechetNormalCone_iff_exists_pos.1 hN).2 η hη_pos
    filter_upwards [Metric.ball_mem_nhds x (div_pos hδ zero_lt_three)] with y hy_ball
    have hyx : ‖y - x‖ < δ / 3 := by simpa [dist_eq_norm] using hy_ball
    have hinf_le : Metric.infDist y S ≤ ‖y - x‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hx
    suffices hle : ξ (y - x) ≤ Metric.infDist y S + ε * ‖y - x‖ by linarith
    refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    let σ : ℝ := min (δ / 3) (τ / (1 + η))
    have hσ_pos : 0 < σ := lt_min (div_pos hδ zero_lt_three) (div_pos hτ (by positivity))
    obtain ⟨z, hzS, hyz⟩ :=
      (Metric.infDist_lt_iff (x := y) (s := S) ⟨x, hx⟩).1 (lt_add_of_pos_right _ hσ_pos)
    have hyz_norm : ‖y - z‖ < Metric.infDist y S + σ := by simpa [dist_eq_norm] using hyz
    have hzx_le : ‖z - x‖ ≤ ‖y - z‖ + ‖y - x‖ := by
      rw [norm_sub_rev y z]
      exact norm_sub_le_norm_sub_add_norm_sub z y x
    have hzx_lt : ‖z - x‖ < δ := by
      have hσ1 : σ ≤ δ / 3 := min_le_left _ _
      linarith
    have h1 : ξ (y - z) ≤ Metric.infDist y S + σ := by
      calc ξ (y - z) ≤ ‖ξ (y - z)‖ := Real.le_norm_self _
        _ ≤ ‖ξ‖ * ‖y - z‖ := ξ.le_opNorm _
        _ ≤ 1 * ‖y - z‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ ≤ Metric.infDist y S + σ := by linarith
    have h2 : ξ (z - x) ≤ η * (2 * ‖y - x‖ + σ) := by
      calc ξ (z - x) ≤ η * ‖z - x‖ := hball z hzS hzx_lt
        _ ≤ η * (‖y - z‖ + ‖y - x‖) := mul_le_mul_of_nonneg_left hzx_le hη_pos.le
        _ ≤ η * (2 * ‖y - x‖ + σ) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
    have hsplit : ξ (y - x) = ξ (y - z) + ξ (z - x) := by
      rw [← map_add]; congr 1; abel
    have hσ_err : (1 + η) * σ ≤ τ := by
      have hle_div : σ ≤ τ / (1 + η) := min_le_right _ _
      exact (mul_le_mul_of_nonneg_left hle_div (by positivity)).trans_eq
        (mul_div_cancel₀ τ (by positivity))
    rw [hsplit]
    dsimp [η] at h2 hσ_err
    linarith

end DistanceSubdiff

section NormSubSubdiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exact characterization of the Fréchet subdifferential of `y ↦ ‖x₀ - y‖` at `u ≠ x₀`:
`ξ` is a Fréchet subgradient iff `‖ξ‖ = 1` and `(-ξ) (x₀ - u) = ‖x₀ - u‖`. -/
theorem mem_frechetSubdiff_norm_sub_iff_of_ne {x₀ u : X} {ξ : StrongDual ℝ X} (hu : u ≠ x₀) :
    ξ ∈ frechetSubdiff (fun y ↦ ((‖x₀ - y‖ : ℝ) : EReal)) u ↔
      ‖ξ‖ = 1 ∧ (-ξ) (x₀ - u) = ‖x₀ - u‖ := by
  have hpos : 0 < ‖x₀ - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hu.symm)
  constructor
  · intro hξ
    have hlip : LipschitzWith 1 (fun y : X ↦ ‖x₀ - y‖) :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        exact (abs_norm_sub_norm_le (x₀ - y₁) (x₀ - y₂)).trans_eq (by
          rw [show (x₀ - y₁) - (x₀ - y₂) = y₂ - y₁ by abel, norm_sub_rev])
    have hnorm_le : ‖ξ‖ ≤ 1 := norm_le_of_mem_frechetSubdiff_of_lipschitzWith hlip hξ
    have hupper : (-ξ) (x₀ - u) ≤ ‖x₀ - u‖ := by
      calc (-ξ) (x₀ - u) ≤ ‖(-ξ) (x₀ - u)‖ := Real.le_norm_self _
        _ ≤ ‖-ξ‖ * ‖x₀ - u‖ := (-ξ).le_opNorm _
        _ = ‖ξ‖ * ‖x₀ - u‖ := by rw [norm_neg]
        _ ≤ 1 * ‖x₀ - u‖ := mul_le_mul_of_nonneg_right hnorm_le hpos.le
        _ = ‖x₀ - u‖ := one_mul _
    have hlower : ‖x₀ - u‖ ≤ (-ξ) (x₀ - u) := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
        ((mem_frechetSubdiff_coe_iff.1 hξ) (δ / ‖x₀ - u‖) (div_pos hδ hpos))
      let t : ℝ := min (1 / 2) (r / (2 * ‖x₀ - u‖))
      have ht_pos : 0 < t := lt_min (by positivity) (div_pos hr (by positivity))
      have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let y : X := u + t • (x₀ - u)
      have hy_dist : dist y u < r := by
        rw [dist_eq_norm]
        dsimp [y]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖x₀ - u‖ ≤ (r / (2 * ‖x₀ - u‖)) * ‖x₀ - u‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
          _ = r / 2 := by field_simp
          _ < r := half_lt_self hr
      have hsub := hball hy_dist
      have hx₀y : ‖x₀ - y‖ = (1 - t) * ‖x₀ - u‖ := by
        have heq : x₀ - y = (1 - t) • (x₀ - u) := by
          dsimp [y]; rw [sub_smul, one_smul]; abel
        rw [heq, norm_smul, Real.norm_of_nonneg (sub_pos.2 ht_lt_one).le]
      have hyu : y - u = t • (x₀ - u) := by dsimp [y]; exact add_sub_cancel_left _ _
      rw [hx₀y, hyu, ξ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hsub
      have hineq : t * ‖x₀ - u‖ ≤ t * (-ξ (x₀ - u) + (δ / ‖x₀ - u‖) * ‖x₀ - u‖) := by nlinarith
      rw [div_mul_cancel₀ δ hpos.ne', mul_le_mul_iff_right₀ ht_pos] at hineq
      simpa using hineq
    have heval : (-ξ) (x₀ - u) = ‖x₀ - u‖ := le_antisymm hupper hlower
    refine ⟨le_antisymm hnorm_le ?_, heval⟩
    have hmul : 1 * ‖x₀ - u‖ ≤ ‖ξ‖ * ‖x₀ - u‖ := by
      calc 1 * ‖x₀ - u‖ = (-ξ) (x₀ - u) := by rw [one_mul, heval]
        _ ≤ ‖(-ξ) (x₀ - u)‖ := Real.le_norm_self _
        _ ≤ ‖-ξ‖ * ‖x₀ - u‖ := (-ξ).le_opNorm _
        _ = ‖ξ‖ * ‖x₀ - u‖ := by rw [norm_neg]
    exact (mul_le_mul_iff_left₀ hpos).1 hmul
  · rintro ⟨hnorm, heval⟩
    rw [mem_frechetSubdiff_coe_iff]
    intro ε hε
    refine Eventually.of_forall fun y ↦ ?_
    have hglob : ‖x₀ - u‖ + ξ (y - u) ≤ ‖x₀ - y‖ := by
      calc ‖x₀ - u‖ + ξ (y - u)
          = (-ξ) (x₀ - u) - (-ξ) (y - u) := by
              rw [heval]; change ‖x₀ - u‖ + ξ (y - u) = ‖x₀ - u‖ - -(ξ (y - u)); ring
        _ = (-ξ) ((x₀ - u) - (y - u)) := (map_sub (-ξ) _ _).symm
        _ = (-ξ) (x₀ - y) := by congr 1; abel
        _ ≤ ‖(-ξ) (x₀ - y)‖ := Real.le_norm_self _
        _ ≤ ‖-ξ‖ * ‖x₀ - y‖ := (-ξ).le_opNorm _
        _ = ‖x₀ - y‖ := by rw [norm_neg, hnorm, one_mul]
    linarith [mul_nonneg hε.le (norm_nonneg (y - u))]

/-- Any Fréchet subgradient `ξ` of `y ↦ ‖x₀ - y‖` at `u ≠ x₀` satisfies `‖ξ‖ = 1` and
`(-ξ) (x₀ - u) = ‖x₀ - u‖`. -/
theorem mem_frechetSubdiff_norm_sub_of_ne {x₀ u : X} {ξ : StrongDual ℝ X} (hu : u ≠ x₀)
    (hξ : ξ ∈ frechetSubdiff (fun y ↦ ((‖x₀ - y‖ : ℝ) : EReal)) u) :
    ‖ξ‖ = 1 ∧ (-ξ) (x₀ - u) = ‖x₀ - u‖ :=
  (mem_frechetSubdiff_norm_sub_iff_of_ne hu).1 hξ

end NormSubSubdiff

end VariationalAnalysis
