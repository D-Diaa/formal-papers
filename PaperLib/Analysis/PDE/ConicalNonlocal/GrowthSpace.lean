module

public import PaperLib.Analysis.FractionalSobolev.PoissonKernel

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional Nonlocal Growth Space `ℒ_s(E)`

For a finite-dimensional real inner product space `E` and fractional order `s : ℝ`, this module
develops the pointwise exterior growth space `ℒ_s(E)` consisting of locally integrable functions
`u : E → ℝ` whose growth at infinity is strictly subcritical with respect to `‖x‖^{2s}`:
`limsup_{‖x‖ → ∞} |u x| / ‖x‖^{2s - δ} < ∞` for some `δ ∈ (0, 2s]`.

Unlike the integral-weighted tail space `L_s(E)` (`TauCeti.RealFracSobolev.MemWeightedLs`), which
measures exterior decay in a weighted `L^1` sense against `(1 + ‖x‖^{dim E + 2s})⁻¹`, membership in
`ℒ_s(E)` imposes a pointwise power bound outside a large ball. This stronger exterior control is
needed when pairing `u` against singular barrier test functions `x_N^α ψ(x)` for anisotropic and
conical nonlocal operators whose kernels are bounded above by `D ‖y‖^{-(dim E + 2s)}` without
uniform ellipticity outside a cone.

## Main declarations

* `ConicalNonlocal.MemGrowthLs`, `ConicalNonlocal.memGrowthLs_def`,
  `ConicalNonlocal.memGrowthLs_iff`,
  `ConicalNonlocal.memGrowthLs_iff_exists_radius_bound`,
  `ConicalNonlocal.not_memGrowthLs_of_nonpos`,
  `ConicalNonlocal.MemGrowthLs.locallyIntegrable`,
  `ConicalNonlocal.MemGrowthLs.pos`:
  definition of `ℒ_s(E)` via `EReal`-valued cobounded `limsup`, equivalence with exterior radius
  power bounds, and positivity of `s`.
* `ConicalNonlocal.MemGrowthLs.zero`, `ConicalNonlocal.MemGrowthLs.const`,
  `ConicalNonlocal.MemGrowthLs.neg`, `ConicalNonlocal.MemGrowthLs.abs`,
  `ConicalNonlocal.MemGrowthLs.smul`, `ConicalNonlocal.MemGrowthLs.const_mul`,
  `ConicalNonlocal.MemGrowthLs.add`, `ConicalNonlocal.MemGrowthLs.sub`,
  `ConicalNonlocal.MemGrowthLs.max`, `ConicalNonlocal.MemGrowthLs.min`,
  `ConicalNonlocal.MemGrowthLs.indicator`, `ConicalNonlocal.MemGrowthLs.mono_dom`,
  `ConicalNonlocal.MemGrowthLs.of_bounded`,
  `ConicalNonlocal.MemGrowthLs.comp_add_right`,
  `ConicalNonlocal.MemGrowthLs.comp_sub`,
  `ConicalNonlocal.MemGrowthLs.comp_smul`:
  vector-space, lattice, indicator, exterior domination, translation, and nonzero dilation closure.
* `ConicalNonlocal.MemGrowthLs.exists_global_one_add_norm_bound`,
  `ConicalNonlocal.MemGrowthLs.exists_global_one_add_norm_bound_of_continuous`,
  `ConicalNonlocal.MemGrowthLs.of_one_add_norm_bound`:
  global `C (1 + ‖x‖)^{2s - δ}` characterization on locally bounded functions.
* `ConicalNonlocal.MemGrowthLs.memWeightedLs`:
  embedding `ℒ_s(E) ⊆ L_s(E)` into `TauCeti.RealFracSobolev.MemWeightedLs`.
* `ConicalNonlocal.memGrowthLs_one_add_norm_rpow_iff`,
  `ConicalNonlocal.exists_nonneg_memLp_one_not_memGrowthLs_of_ae_eq`,
  `ConicalNonlocal.exists_memLp_one_memWeightedLs_not_memGrowthLs`:
  sharp `α < 2s` exponent threshold for `(1 + ‖x‖)^α` and explicit smooth nonnegative witness
  in `L^1(E) ∩ L_s(E)` failing `ℒ_s(E)` on nontrivial spaces.
-/

public section

noncomputable section

namespace ConicalNonlocal

open Bornology Filter MeasureTheory Metric Set TauCeti.RealFracSobolev
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal NNReal Topology

section Helpers

private theorem one_le_one_add_norm_rpow {E : Type*} [SeminormedAddCommGroup E] (x : E) (r : ℝ) :
    1 ≤ 1 + ‖x‖ ^ r :=
  le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) r)

private theorem pos_one_add_norm_rpow {E : Type*} [SeminormedAddCommGroup E] (x : E) (r : ℝ) :
    0 < 1 + ‖x‖ ^ r :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_norm_rpow x r)

private theorem exists_unit_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ hvn]

private theorem eventually_cobounded_of_norm_ge {E : Type*} [SeminormedAddCommGroup E]
    {P : E → Prop} (R : ℝ) (hP : ∀ x : E, R ≤ ‖x‖ → P x) :
    ∀ᶠ x in cobounded E, P x := by
  rw [Filter.Eventually, ← isCobounded_def, ← isBounded_compl_iff]
  refine (isBounded_closedBall (x := (0 : E)) (r := R)).subset fun x hx ↦ ?_
  rw [mem_compl_iff, mem_ofPred_eq] at hx
  rw [mem_closedBall_zero_iff]
  by_contra! hlt
  exact hx (hP x hlt.le)

private theorem exists_radius_of_eventually_cobounded {E : Type*} [SeminormedAddCommGroup E]
    {P : E → Prop} (hP : ∀ᶠ x in cobounded E, P x) :
    ∃ R ≥ (1 : ℝ), ∀ x : E, R ≤ ‖x‖ → P x := by
  have hbd : IsBounded {x : E | P x}ᶜ := by
    rwa [isBounded_compl_iff, isCobounded_def]
  obtain ⟨R₀, hR₀⟩ := hbd.subset_closedBall (0 : E)
  refine ⟨max 1 (R₀ + 1), le_max_left 1 (R₀ + 1), fun x hx ↦ ?_⟩
  by_contra hxP
  have hx_ball : x ∈ closedBall (0 : E) R₀ := hR₀ hxP
  rw [mem_closedBall_zero_iff] at hx_ball
  have hlt : R₀ + 1 ≤ R₀ := (le_max_right 1 (R₀ + 1)).trans (hx.trans hx_ball)
  linarith

end Helpers

section GrowthSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Definition and exterior radius characterizations -/

/-- Membership in the fractional nonlocal growth space `ℒ_s(E)`: `u` is locally integrable on `E`
and satisfies `limsup_{‖x‖ → ∞} |u x| / ‖x‖^{2s - δ} < ∞` in `EReal` for some `δ ∈ (0, 2s]`. -/
def MemGrowthLs (s : ℝ) (u : E → ℝ) : Prop :=
  LocallyIntegrable u volume ∧
    ∃ δ ∈ Set.Ioc 0 (2 * s),
      Filter.limsup (fun x : E ↦ ((|u x| / ‖x‖ ^ (2 * s - δ) : ℝ) : EReal))
        (Bornology.cobounded E) < ⊤

/-- Definitional characterization of `MemGrowthLs`. -/
theorem memGrowthLs_def (s : ℝ) (u : E → ℝ) :
    MemGrowthLs s u ↔
      LocallyIntegrable u volume ∧
        ∃ δ ∈ Set.Ioc 0 (2 * s),
          Filter.limsup (fun x : E ↦ ((|u x| / ‖x‖ ^ (2 * s - δ) : ℝ) : EReal))
            (Bornology.cobounded E) < ⊤ :=
  Iff.rfl

@[simp, grind =]
theorem memGrowthLs_iff (s : ℝ) (u : E → ℝ) :
    MemGrowthLs s u ↔
      LocallyIntegrable u volume ∧
        ∃ δ ∈ Set.Ioc 0 (2 * s),
          Filter.limsup (fun x : E ↦ ((|u x| / ‖x‖ ^ (2 * s - δ) : ℝ) : EReal))
            (Bornology.cobounded E) < ⊤ :=
  Iff.rfl

/-- Underlying local integrability of a function in `ℒ_s(E)`. -/
theorem MemGrowthLs.locallyIntegrable {s : ℝ} {u : E → ℝ} (hu : MemGrowthLs s u) :
    LocallyIntegrable u volume :=
  hu.1

/-- Underlying a.e. strong measurability of a function in `ℒ_s(E)`. -/
theorem MemGrowthLs.aestronglyMeasurable {s : ℝ} {u : E → ℝ} (hu : MemGrowthLs s u) :
    AEStronglyMeasurable u volume :=
  hu.locallyIntegrable.aestronglyMeasurable

/-- For `s ≤ 0`, the interval `(0, 2s]` is empty, so no function belongs to `ℒ_s(E)`. -/
theorem not_memGrowthLs_of_nonpos {s : ℝ} (hs : s ≤ 0) (u : E → ℝ) : ¬ MemGrowthLs s u := by
  rintro ⟨_, δ, ⟨hδ0, hδ2s⟩, _⟩
  linarith

/-- Membership in `ℒ_s(E)` forces `0 < s`. -/
theorem MemGrowthLs.pos {s : ℝ} {u : E → ℝ} (hu : MemGrowthLs s u) : 0 < s := by
  by_contra! hs
  exact not_memGrowthLs_of_nonpos hs u hu

/-- Exterior radius-bound characterization of `MemGrowthLs`: `u ∈ ℒ_s(E)` if and only if `u` is
locally integrable and bounded outside a closed ball of radius `R ≥ 1` by `C ‖x‖^{2s - δ}` for
some `δ ∈ (0, 2s]` and `C ≥ 0`. -/
theorem memGrowthLs_iff_exists_radius_bound (s : ℝ) (u : E → ℝ) :
    MemGrowthLs s u ↔
      LocallyIntegrable u volume ∧
        ∃ δ ∈ Set.Ioc 0 (2 * s), ∃ R ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ),
          ∀ x : E, R ≤ ‖x‖ → |u x| ≤ C * ‖x‖ ^ (2 * s - δ) := by
  rw [memGrowthLs_def]
  refine and_congr_right' (exists_congr fun δ ↦ and_congr_right fun _ ↦ ⟨fun hlim ↦ ?_, ?_⟩)
  · rw [Filter.limsup_eq, sInf_lt_iff] at hlim
    obtain ⟨a, ha_ev, ha_lt⟩ := hlim
    set C : ℝ := max a.toReal 0
    have hC0 : 0 ≤ C := le_max_right _ _
    have haC : a ≤ (C : EReal) := by
      induction a with
      | bot => exact bot_le
      | coe r =>
        exact EReal.coe_le_coe_iff.mpr (le_max_left r 0)
      | top => exact (lt_irrefl ⊤ ha_lt).elim
    have hev : ∀ᶠ x in cobounded E, |u x| / ‖x‖ ^ (2 * s - δ) ≤ C := by
      filter_upwards [ha_ev] with x hx
      exact EReal.coe_le_coe_iff.mp (hx.trans haC)
    obtain ⟨R, hR1, hR⟩ := exists_radius_of_eventually_cobounded hev
    refine ⟨R, hR1, C, hC0, fun x hx ↦ ?_⟩
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one (hR1.trans hx)
    have hrpow_pos : 0 < ‖x‖ ^ (2 * s - δ) := Real.rpow_pos_of_pos hx_pos _
    exact (div_le_iff₀ hrpow_pos).mp (hR x hx)
  · rintro ⟨R, hR1, C, _, hbd⟩
    have hev : ∀ᶠ x in cobounded E,
        ((|u x| / ‖x‖ ^ (2 * s - δ) : ℝ) : EReal) ≤ (C : EReal) := by
      refine eventually_cobounded_of_norm_ge R fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one (hR1.trans hx)
      have hrpow_pos : 0 < ‖x‖ ^ (2 * s - δ) := Real.rpow_pos_of_pos hx_pos _
      exact (div_le_iff₀ hrpow_pos).mpr (hbd x hx)
    exact lt_of_le_of_lt (Filter.limsup_le_of_le (h := hev)) (EReal.coe_lt_top C)

/-! ### 2. Algebraic, order, translation, and dilation closure -/

/-- Exterior domination rule for `MemGrowthLs`: if `v ∈ ℒ_s(E)`, `u` is locally integrable, and
`|u x| ≤ |v x|` eventually along `Bornology.cobounded E`, then `u ∈ ℒ_s(E)`. -/
theorem MemGrowthLs.mono_dom {s : ℝ} {u v : E → ℝ} (hv : MemGrowthLs s v)
    (hu_loc : LocallyIntegrable u volume) (hdom : ∀ᶠ x in cobounded E, |u x| ≤ |v x|) :
    MemGrowthLs s u := by
  rw [memGrowthLs_iff_exists_radius_bound] at hv ⊢
  obtain ⟨_, δ, hδ, R₁, hR₁, C, hC, hv_bd⟩ := hv
  obtain ⟨R₂, _, hR₂⟩ := exists_radius_of_eventually_cobounded hdom
  refine ⟨hu_loc, δ, hδ, max R₁ R₂, hR₁.trans (le_max_left R₁ R₂), C, hC, fun x hx ↦ ?_⟩
  exact (hR₂ x ((le_max_right R₁ R₂).trans hx)).trans (hv_bd x ((le_max_left R₁ R₂).trans hx))

/-- The zero function belongs to `ℒ_s(E)` whenever `0 < s`. -/
theorem MemGrowthLs.zero {s : ℝ} (hs : 0 < s) : MemGrowthLs s (0 : E → ℝ) := by
  rw [memGrowthLs_iff_exists_radius_bound]
  refine ⟨locallyIntegrable_const 0, 2 * s, ⟨by positivity, le_rfl⟩, 1, le_rfl, 0, le_rfl,
    fun x _ ↦ ?_⟩
  simp

/-- Every constant function belongs to `ℒ_s(E)` whenever `0 < s`. -/
theorem MemGrowthLs.const {s : ℝ} (hs : 0 < s) (c : ℝ) : MemGrowthLs s (fun _ : E ↦ c) := by
  rw [memGrowthLs_iff_exists_radius_bound]
  refine ⟨locallyIntegrable_const c, 2 * s, ⟨by positivity, le_rfl⟩, 1, le_rfl, |c|,
    abs_nonneg c, fun x _ ↦ ?_⟩
  rw [sub_self, Real.rpow_zero, mul_one]

/-- Every globally bounded a.e. strongly measurable function belongs to `ℒ_s(E)` (`0 < s`). -/
theorem MemGrowthLs.of_bounded {s : ℝ} (hs : 0 < s) {u : E → ℝ}
    (hmeas : AEStronglyMeasurable u volume) {C : ℝ} (hbd : ∀ x, |u x| ≤ C) :
    MemGrowthLs s u := by
  have hloc : LocallyIntegrable u volume := by
    refine (locallyIntegrable_const (max C 0)).mono hmeas (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_max_right C 0)]
    exact (hbd x).trans (le_max_left C 0)
  refine (MemGrowthLs.const hs (max C 0)).mono_dom hloc (.of_forall fun x ↦ ?_)
  exact (hbd x).trans ((le_max_left C 0).trans (le_abs_self _))

/-- Closure of `ℒ_s(E)` under pointwise negation. -/
theorem MemGrowthLs.neg {s : ℝ} {u : E → ℝ} (hu : MemGrowthLs s u) : MemGrowthLs s (-u) :=
  hu.mono_dom hu.locallyIntegrable.neg (.of_forall fun x ↦ by simp)

/-- Closure of `ℒ_s(E)` under pointwise absolute value. -/
theorem MemGrowthLs.abs {s : ℝ} {u : E → ℝ} (hu : MemGrowthLs s u) :
    MemGrowthLs s (fun x ↦ |u x|) :=
  hu.mono_dom (hu.locallyIntegrable.mono hu.aestronglyMeasurable.norm
    (.of_forall fun x ↦ by simp)) (.of_forall fun x ↦ by simp)

/-- Closure of `ℒ_s(E)` under scalar multiplication. -/
theorem MemGrowthLs.smul {s : ℝ} (c : ℝ) {u : E → ℝ} (hu : MemGrowthLs s u) :
    MemGrowthLs s (c • u) := by
  rw [memGrowthLs_iff_exists_radius_bound] at hu ⊢
  obtain ⟨hloc, δ, hδ, R, hR, C, hC, hbd⟩ := hu
  refine ⟨hloc.smul c, δ, hδ, R, hR, |c| * C, mul_nonneg (abs_nonneg c) hC, fun x hx ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd x hx) (abs_nonneg c)

/-- Closure of `ℒ_s(E)` under left multiplication by a constant. -/
theorem MemGrowthLs.const_mul {s : ℝ} (c : ℝ) {u : E → ℝ} (hu : MemGrowthLs s u) :
    MemGrowthLs s (fun x ↦ c * u x) :=
  hu.smul c

/-- Closure of `ℒ_s(E)` under pointwise addition. -/
theorem MemGrowthLs.add {s : ℝ} {u v : E → ℝ} (hu : MemGrowthLs s u) (hv : MemGrowthLs s v) :
    MemGrowthLs s (u + v) := by
  rw [memGrowthLs_iff_exists_radius_bound] at hu hv ⊢
  obtain ⟨hu_loc, δ₁, ⟨hδ₁0, hδ₁2s⟩, R₁, hR₁, C₁, hC₁, hu_bd⟩ := hu
  obtain ⟨hv_loc, δ₂, ⟨hδ₂0, hδ₂2s⟩, R₂, hR₂, C₂, hC₂, hv_bd⟩ := hv
  set δ : ℝ := min δ₁ δ₂
  have hδ : δ ∈ Set.Ioc 0 (2 * s) := ⟨lt_min hδ₁0 hδ₂0, (min_le_left δ₁ δ₂).trans hδ₁2s⟩
  refine ⟨hu_loc.add hv_loc, δ, hδ, max R₁ R₂, hR₁.trans (le_max_left R₁ R₂), C₁ + C₂,
    add_nonneg hC₁ hC₂, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ ‖x‖ := hR₁.trans ((le_max_left R₁ R₂).trans hx)
  have h1 : ‖x‖ ^ (2 * s - δ₁) ≤ ‖x‖ ^ (2 * s - δ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (sub_le_sub_left (min_le_left δ₁ δ₂) (2 * s))
  have h2 : ‖x‖ ^ (2 * s - δ₂) ≤ ‖x‖ ^ (2 * s - δ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (sub_le_sub_left (min_le_right δ₁ δ₂) (2 * s))
  calc |(u + v) x|
      ≤ |u x| + |v x| := abs_add_le (u x) (v x)
    _ ≤ C₁ * ‖x‖ ^ (2 * s - δ₁) + C₂ * ‖x‖ ^ (2 * s - δ₂) :=
        add_le_add (hu_bd x ((le_max_left R₁ R₂).trans hx))
          (hv_bd x ((le_max_right R₁ R₂).trans hx))
    _ ≤ C₁ * ‖x‖ ^ (2 * s - δ) + C₂ * ‖x‖ ^ (2 * s - δ) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hC₁) (mul_le_mul_of_nonneg_left h2 hC₂)
    _ = (C₁ + C₂) * ‖x‖ ^ (2 * s - δ) := (add_mul C₁ C₂ _).symm

/-- Closure of `ℒ_s(E)` under pointwise subtraction. -/
theorem MemGrowthLs.sub {s : ℝ} {u v : E → ℝ} (hu : MemGrowthLs s u) (hv : MemGrowthLs s v) :
    MemGrowthLs s (u - v) :=
  sub_eq_add_neg u v ▸ hu.add hv.neg

/-- Closure of `ℒ_s(E)` under pointwise maximum. -/
theorem MemGrowthLs.max {s : ℝ} {u v : E → ℝ} (hu : MemGrowthLs s u) (hv : MemGrowthLs s v) :
    MemGrowthLs s (fun x ↦ Max.max (u x) (v x)) := by
  have heq : (fun x ↦ Max.max (u x) (v x)) = (2 : ℝ)⁻¹ • (u + v + fun x ↦ |(u - v) x|) := by
    ext x
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    rcases le_total (u x) (v x) with hle | hle
    · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
  rw [heq]
  exact ((hu.add hv).add (hu.sub hv).abs).smul 2⁻¹

/-- Closure of `ℒ_s(E)` under pointwise minimum. -/
theorem MemGrowthLs.min {s : ℝ} {u v : E → ℝ} (hu : MemGrowthLs s u) (hv : MemGrowthLs s v) :
    MemGrowthLs s (fun x ↦ Min.min (u x) (v x)) := by
  have heq : (fun x ↦ Min.min (u x) (v x)) = (2 : ℝ)⁻¹ • (u + v - fun x ↦ |(u - v) x|) := by
    ext x
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    rcases le_total (u x) (v x) with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
  rw [heq]
  exact ((hu.add hv).sub (hu.sub hv).abs).smul 2⁻¹

/-- Closure of `ℒ_s(E)` under multiplication by the indicator of a measurable set. -/
theorem MemGrowthLs.indicator {s : ℝ} {S : Set E} (hS : MeasurableSet S) {u : E → ℝ}
    (hu : MemGrowthLs s u) : MemGrowthLs s (S.indicator u) :=
  hu.mono_dom (hu.locallyIntegrable.indicator hS)
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using norm_indicator_le_norm_self u x)

/-- Translation invariance of `ℒ_s(E)` under `x ↦ u (x + x₀)`. -/
theorem MemGrowthLs.comp_add_right {s : ℝ} {u : E → ℝ} (hu : MemGrowthLs s u) (x₀ : E) :
    MemGrowthLs s (fun x ↦ u (x + x₀)) := by
  rw [memGrowthLs_iff_exists_radius_bound] at hu ⊢
  obtain ⟨hu_loc, δ, hδ, R₀, hR₀, C₀, hC₀, hu_bd⟩ := hu
  have hloc : LocallyIntegrable (fun x ↦ u (x + x₀)) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    set K' : Set E := (fun x ↦ x + x₀) '' K
    have hK' : IsCompact K' := hK.image (continuous_id.add continuous_const)
    have hint : Integrable (K'.indicator u) volume :=
      (integrable_indicator_iff hK'.isClosed.measurableSet).mpr
        (hu_loc.integrableOn_isCompact hK')
    have hcomp : Integrable (fun x ↦ K'.indicator u (x + x₀)) volume :=
      (measurePreserving_add_right volume x₀).integrable_comp_of_integrable hint
    exact hcomp.integrableOn.congr_fun
      (fun x hx ↦ indicator_of_mem (mem_image_of_mem _ hx) u) hK.isClosed.measurableSet
  set α : ℝ := 2 * s - δ
  have hα0 : 0 ≤ α := sub_nonneg.mpr hδ.2
  set R : ℝ := Max.max (2 * R₀) (2 * ‖x₀‖)
  have hR1 : 1 ≤ R := (by linarith : (1 : ℝ) ≤ 2 * R₀).trans (le_max_left _ _)
  refine ⟨hloc, δ, hδ, R, hR1, C₀ * 2 ^ α, by positivity, fun x hx ↦ ?_⟩
  have hx_R₀ : 2 * R₀ ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hx_x₀ : 2 * ‖x₀‖ ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hsub : R₀ ≤ ‖x + x₀‖ := by
    have htri : ‖x‖ - ‖-x₀‖ ≤ ‖x + x₀‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le x (-x₀)
    rw [norm_neg] at htri
    linarith
  have hadd : ‖x + x₀‖ ≤ 2 * ‖x‖ := by
    have htri := norm_add_le x x₀
    linarith
  calc |u (x + x₀)|
      ≤ C₀ * ‖x + x₀‖ ^ α := hu_bd (x + x₀) hsub
    _ ≤ C₀ * (2 * ‖x‖) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hadd hα0) hC₀
    _ = C₀ * 2 ^ α * ‖x‖ ^ α := by
        rw [Real.mul_rpow zero_le_two (norm_nonneg x), mul_assoc]

/-- Translation invariance of `ℒ_s(E)` under `x ↦ u (x - x₀)`. -/
theorem MemGrowthLs.comp_sub {s : ℝ} {u : E → ℝ} (hu : MemGrowthLs s u) (x₀ : E) :
    MemGrowthLs s (fun x ↦ u (x - x₀)) := by
  simpa [sub_eq_add_neg] using hu.comp_add_right (-x₀)

/-- Dilation invariance of `ℒ_s(E)` under `x ↦ u (r • x)` for `r ≠ 0`. -/
theorem MemGrowthLs.comp_smul {s : ℝ} {u : E → ℝ} (hu : MemGrowthLs s u) {r : ℝ} (hr : r ≠ 0) :
    MemGrowthLs s (fun x ↦ u (r • x)) := by
  rw [memGrowthLs_iff_exists_radius_bound] at hu ⊢
  obtain ⟨hu_loc, δ, hδ, R₀, hR₀, C₀, hC₀, hu_bd⟩ := hu
  have hloc : LocallyIntegrable (fun x ↦ u (r • x)) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    set K' : Set E := (fun x : E ↦ r • x) '' K
    have hK' : IsCompact K' := hK.image (continuous_const_smul r)
    have hint : Integrable (K'.indicator u) volume :=
      (integrable_indicator_iff hK'.isClosed.measurableSet).mpr
        (hu_loc.integrableOn_isCompact hK')
    have hcomp : Integrable (fun x ↦ K'.indicator u (r • x)) volume := hint.comp_smul hr
    exact hcomp.integrableOn.congr_fun
      (fun x hx ↦ indicator_of_mem (mem_image_of_mem _ hx) u) hK.isClosed.measurableSet
  set α : ℝ := 2 * s - δ
  have hr_abs : 0 < |r| := abs_pos.mpr hr
  set R : ℝ := Max.max 1 (R₀ / |r|)
  refine ⟨hloc, δ, hδ, R, le_max_left _ _, C₀ * |r| ^ α, by positivity, fun x hx ↦ ?_⟩
  have hx_div : R₀ / |r| ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hnorm_smul : R₀ ≤ ‖r • x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (div_le_iff₀' hr_abs).mp hx_div
  calc |u (r • x)|
      ≤ C₀ * ‖r • x‖ ^ α := hu_bd (r • x) hnorm_smul
    _ = C₀ * |r| ^ α * ‖x‖ ^ α := by
        rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow hr_abs.le (norm_nonneg x), mul_assoc]

/-! ### 3. Global `(1 + ‖x‖)^{2s - δ}` characterization on locally bounded functions -/

/-- Every function in `ℒ_s(E)` that is bounded on closed centered balls admits a global pointwise
bound `|u x| ≤ C * (1 + ‖x‖)^{2s - δ}` with `δ ∈ (0, 2s]` and `C > 0`. -/
theorem MemGrowthLs.exists_global_one_add_norm_bound {s : ℝ} {u : E → ℝ} (hu : MemGrowthLs s u)
    (hloc_bdd : ∀ R > 0, ∃ M, ∀ x ∈ Metric.closedBall (0 : E) R, |u x| ≤ M) :
    ∃ δ ∈ Set.Ioc 0 (2 * s), ∃ C > 0, ∀ x : E, |u x| ≤ C * (1 + ‖x‖) ^ (2 * s - δ) := by
  obtain ⟨_, δ, hδ, R, hR1, C₁, hC₁, hu_bd⟩ := (memGrowthLs_iff_exists_radius_bound s u).mp hu
  obtain ⟨M, hM⟩ := hloc_bdd R (lt_of_lt_of_le zero_lt_one hR1)
  set α : ℝ := 2 * s - δ
  have hα0 : 0 ≤ α := sub_nonneg.mpr hδ.2
  set C : ℝ := Max.max M C₁ + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ Max.max M C₁ := hC₁.trans (le_max_right M C₁)
    linarith
  refine ⟨δ, hδ, C, hC_pos, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · have hx_ball : x ∈ closedBall (0 : E) R := mem_closedBall_zero_iff.mpr hx
    have hMC : M ≤ C := (le_max_left M C₁).trans (by linarith)
    have hone : 1 ≤ (1 + ‖x‖) ^ α := Real.one_le_rpow (by linarith [norm_nonneg x]) hα0
    calc |u x|
        ≤ M := hM x hx_ball
      _ ≤ C * 1 := by linarith
      _ ≤ C * (1 + ‖x‖) ^ α := mul_le_mul_of_nonneg_left hone hC_pos.le
  · push Not at hx
    have hC₁C : C₁ ≤ C := (le_max_right M C₁).trans (by linarith)
    have hrpow : ‖x‖ ^ α ≤ (1 + ‖x‖) ^ α :=
      Real.rpow_le_rpow (norm_nonneg x) (by linarith) hα0
    calc |u x|
        ≤ C₁ * ‖x‖ ^ α := hu_bd x hx.le
      _ ≤ C * (1 + ‖x‖) ^ α := mul_le_mul hC₁C hrpow (by positivity) hC_pos.le

/-- Every continuous function in `ℒ_s(E)` admits a global bound `C * (1 + ‖x‖)^{2s - δ}`. -/
theorem MemGrowthLs.exists_global_one_add_norm_bound_of_continuous {s : ℝ} {u : E → ℝ}
    (hu : MemGrowthLs s u) (hcont : Continuous u) :
    ∃ δ ∈ Set.Ioc 0 (2 * s), ∃ C > 0, ∀ x : E, |u x| ≤ C * (1 + ‖x‖) ^ (2 * s - δ) := by
  refine hu.exists_global_one_add_norm_bound fun R _ ↦ ?_
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : E) R).bddAbove_image (continuous_abs.comp hcont).continuousOn
  exact ⟨M, fun x hx ↦ hM (mem_image_of_mem _ hx)⟩

/-- Converse global `(1 + ‖x‖)^{2s - δ}` criterion for `MemGrowthLs`. -/
theorem MemGrowthLs.of_one_add_norm_bound {s : ℝ} {u : E → ℝ} (hloc : LocallyIntegrable u volume)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (2 * s)) {C : ℝ}
    (hbd : ∀ x : E, |u x| ≤ C * (1 + ‖x‖) ^ (2 * s - δ)) :
    MemGrowthLs s u := by
  have hC0 : 0 ≤ C := by
    have h0 := hbd 0
    rw [norm_zero, add_zero, Real.one_rpow, mul_one] at h0
    exact (abs_nonneg (u 0)).trans h0
  set α : ℝ := 2 * s - δ
  have hα0 : 0 ≤ α := sub_nonneg.mpr hδ.2
  rw [memGrowthLs_iff_exists_radius_bound]
  refine ⟨hloc, δ, hδ, 1, le_rfl, C * 2 ^ α, by positivity, fun x hx ↦ ?_⟩
  calc |u x|
      ≤ C * (1 + ‖x‖) ^ α := hbd x
    _ ≤ C * (2 * ‖x‖) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hα0) hC0
    _ = C * 2 ^ α * ‖x‖ ^ α := by
        rw [Real.mul_rpow zero_le_two (norm_nonneg x), mul_assoc]

/-! ### 4. Embedding into the weighted tail space `L_s(E)` -/

/-- Every function in the exterior growth space `ℒ_s(E)` belongs to the weighted tail space
`L_s(E)` (`TauCeti.RealFracSobolev.MemWeightedLs`). -/
theorem MemGrowthLs.memWeightedLs {s : ℝ} {u : E → ℝ} (hu : MemGrowthLs s u) :
    MemWeightedLs s u := by
  have hs : 0 < s := hu.pos
  obtain ⟨hloc, δ, ⟨hδ0, _⟩, R, hR1, C, hC0, hbd⟩ :=
    (memGrowthLs_iff_exists_radius_bound s u).mp hu
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set γ : ℝ := d + 2 * s
  have hγ0 : 0 ≤ γ := by dsimp only [γ, d]; positivity
  have hw_cont : Continuous (fun x : E ↦ (1 + ‖x‖ ^ γ)⁻¹) :=
    (continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hγ0)).inv₀
      fun x ↦ (pos_one_add_norm_rpow x γ).ne'
  have hdiv_meas : AEStronglyMeasurable (fun x : E ↦ u x / (1 + ‖x‖ ^ γ)) volume :=
    (hloc.aestronglyMeasurable.mul hw_cont.aestronglyMeasurable).congr
      (.of_forall fun x ↦ (div_eq_mul_inv (u x) _).symm)
  rw [memWeightedLs_iff]
  refine ⟨hloc.aestronglyMeasurable, ?_⟩
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) R), integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (hloc.integrableOn_isCompact (isCompact_closedBall (0 : E) R)).norm.mono'
      hdiv_meas.restrict (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (pos_one_add_norm_rpow x γ)]
    exact div_le_self (abs_nonneg (u x)) (one_le_one_add_norm_rpow x γ)
  · rcases subsingleton_or_nontrivial E with hsub | hnt
    · have hemp : (closedBall (0 : E) R)ᶜ = ∅ := by
        ext x
        simp only [mem_compl_iff, mem_closedBall_zero_iff, mem_empty_iff_false, iff_false,
          not_not, Subsingleton.elim x 0, norm_zero]
        linarith
      rw [hemp]
      exact integrableOn_empty
    · have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
      have hexp : -(d + δ) < -d := by linarith
      have htail : IntegrableOn (fun x : E ↦ C * ‖x‖ ^ (-(d + δ))) (closedBall (0 : E) R)ᶜ volume :=
        ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hR_pos).mpr
          hexp).const_mul C
      refine htail.mono' hdiv_meas.restrict
        ((ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mpr (.of_forall fun x hx ↦ ?_))
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
      have hx_pos : 0 < ‖x‖ := hR_pos.trans hx
      have hrpow_pos : 0 < ‖x‖ ^ γ := Real.rpow_pos_of_pos hx_pos γ
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pos_one_add_norm_rpow x γ)]
      calc |u x| / (1 + ‖x‖ ^ γ)
          ≤ (C * ‖x‖ ^ (2 * s - δ)) / (1 + ‖x‖ ^ γ) :=
            div_le_div_of_nonneg_right (hbd x hx.le) (pos_one_add_norm_rpow x γ).le
        _ ≤ (C * ‖x‖ ^ (2 * s - δ)) / ‖x‖ ^ γ :=
            div_le_div_of_nonneg_left (by positivity) hrpow_pos (by linarith)
        _ = C * (‖x‖ ^ (2 * s - δ) / ‖x‖ ^ γ) := mul_div_assoc _ _ _
        _ = C * ‖x‖ ^ (-(d + δ)) := by
            rw [← Real.rpow_sub hx_pos]
            congr 2
            dsimp only [γ]
            ring

/-! ### 5. Sharp power profile and nontrivial separation witnesses -/

/-- Sharp power-profile threshold on a nontrivial space: for `0 < s` and any `α : ℝ`,
`x ↦ (1 + ‖x‖)^α` belongs to `ℒ_s(E)` if and only if `α < 2s`. -/
theorem memGrowthLs_one_add_norm_rpow_iff [Nontrivial E] {s : ℝ} (hs : 0 < s) (α : ℝ) :
    MemGrowthLs s (fun x : E ↦ (1 + ‖x‖) ^ α) ↔ α < 2 * s := by
  refine ⟨fun hu ↦ ?_, fun hα ↦ ?_⟩
  · by_contra! hle
    obtain ⟨_, δ, ⟨hδ0, _⟩, R, hR1, C, hC0, hbd⟩ :=
      (memGrowthLs_iff_exists_radius_bound s _).mp hu
    obtain ⟨e, he⟩ := exists_unit_norm (E := E)
    set t : ℝ := max R ((C + 1) ^ δ⁻¹)
    have htR : R ≤ t := le_max_left _ _
    have ht1 : 1 ≤ t := hR1.trans htR
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hnorm : ‖t • e‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he, mul_one]
    have hstep := hbd (t • e) (by rw [hnorm]; exact htR)
    rw [hnorm, abs_of_pos (Real.rpow_pos_of_pos (by positivity) α)] at hstep
    have hα0 : 0 ≤ α := (by positivity : (0 : ℝ) ≤ 2 * s).trans hle
    have hprod : t ^ (2 * s - δ) * t ^ δ ≤ C * t ^ (2 * s - δ) := by
      calc t ^ (2 * s - δ) * t ^ δ
          = t ^ (2 * s) := by
            rw [← Real.rpow_add ht_pos, sub_add_cancel]
        _ ≤ t ^ α := Real.rpow_le_rpow_of_exponent_le ht1 hle
        _ ≤ (1 + t) ^ α := Real.rpow_le_rpow ht_pos.le (by linarith) hα0
        _ ≤ C * t ^ (2 * s - δ) := hstep
    have htδ : t ^ δ ≤ C :=
      le_of_mul_le_mul_right (by simpa [mul_comm] using hprod) (Real.rpow_pos_of_pos ht_pos _)
    have hC1 : C + 1 ≤ t ^ δ := by
      calc C + 1
          = ((C + 1) ^ δ⁻¹) ^ δ := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hδ0.ne', Real.rpow_one]
        _ ≤ t ^ δ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hδ0.le
    linarith
  · have hcont : Continuous (fun x : E ↦ (1 + ‖x‖) ^ α) :=
      (continuous_const.add continuous_norm).rpow_const
        fun x ↦ Or.inl (by simp only [Pi.add_apply]; positivity)
    set δ : ℝ := min (2 * s) (2 * s - α)
    have hδ : δ ∈ Set.Ioc 0 (2 * s) :=
      ⟨lt_min (by positivity) (sub_pos.mpr hα), min_le_left _ _⟩
    have hexp : α ≤ 2 * s - δ := by
      have : δ ≤ 2 * s - α := min_le_right _ _
      linarith
    refine MemGrowthLs.of_one_add_norm_bound hcont.locallyIntegrable hδ (C := 1) fun x ↦ ?_
    rw [one_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [norm_nonneg x]) α)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hexp

/-- On any nontrivial space `E` and `0 < s`, there exists a smooth nonnegative, non-null
function `u ∈ C^∞(E) ∩ L^1(E) ∩ L_s(E)` such that no a.e.-equivalent representative
`v =ᵐ[volume] u` belongs to `ℒ_s(E)`. -/
theorem exists_nonneg_memLp_one_not_memGrowthLs_of_ae_eq [Nontrivial E] {s : ℝ} (hs : 0 < s) :
    ∃ u : E → ℝ, (∀ x, 0 ≤ u x) ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧ ¬ (u =ᵐ[volume] 0) ∧
      MemLp u 1 volume ∧ MemWeightedLs s u ∧
      ∀ v : E → ℝ, v =ᵐ[volume] u → ¬ MemGrowthLs s v := by
  obtain ⟨e, he⟩ := exists_unit_norm (E := E)
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  set c : ℕ → E := fun k ↦ ((k : ℝ) + 2) • e
  set h : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) ^ (2 * s + 1)
  have hh_pos : ∀ k : ℕ, 0 < h k := fun k ↦ Real.rpow_pos_of_pos (by positivity) _
  set r : ℕ → ℝ := fun k ↦ min (4⁻¹ : ℝ) (((2 : ℝ) ^ k * h k)⁻¹)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by
    have := hh_pos k
    exact lt_min (by norm_num) (by positivity)
  have hr_quarter : ∀ k : ℕ, r k ≤ 4⁻¹ := fun k ↦ min_le_left _ _
  set B : ℕ → Set E := fun k ↦ ball (c k) (r k)
  set Bin : ℕ → Set E := fun k ↦ ball (c k) (r k / 2)
  have hdist_ge : ∀ {j k : ℕ}, j ≠ k → 1 ≤ dist (c j) (c k) := by
    intro j k hjk
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, he, mul_one]
    have hne : (j : ℤ) ≠ (k : ℤ) := by exact_mod_cast hjk
    have hint : (1 : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
    have hreal : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by exact_mod_cast hint
    simpa [add_sub_add_right_eq_sub] using hreal
  have hdisj : Pairwise fun j k ↦ Disjoint (B j) (B k) := by
    intro j k hjk
    refine Metric.ball_disjoint_ball ?_
    have hdist := hdist_ge hjk
    have hrj := hr_quarter j
    have hrk := hr_quarter k
    linarith
  let b : ∀ k : ℕ, ContDiffBump (c k) := fun k ↦
    { rIn := r k / 2
      rOut := r k
      rIn_pos := half_pos (hr_pos k)
      rIn_lt_rOut := half_lt_self (hr_pos k) }
  set f : ℕ → E → ℝ := fun k x ↦ h k * b k x
  have hf_nn : ∀ k x, 0 ≤ f k x := fun k x ↦ mul_nonneg (hh_pos k).le (b k).nonneg
  have hf_notMem : ∀ k {x : E}, x ∉ B k → f k x = 0 := by
    intro k x hx
    have hle : (b k).rOut ≤ dist x (c k) := by simpa [b, B, mem_ball, not_lt] using hx
    simp [f, (b k).zero_of_le_dist hle]
  have hf_le_ind : ∀ k x, f k x ≤ (B k).indicator (fun _ ↦ h k) x := by
    intro k x
    by_cases hx : x ∈ B k
    · rw [indicator_of_mem hx]
      exact mul_le_of_le_one_right (hh_pos k).le (b k).le_one
    · rw [indicator_of_notMem hx, hf_notMem k hx]
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ measurable_const.mul (b k).continuous.measurable
  have hf_sum : ∀ x : E, Summable (fun k ↦ f k x) := by
    intro x
    by_cases hx : ∃ m : ℕ, x ∈ B m
    · obtain ⟨m, hm⟩ := hx
      refine summable_of_ne_finset_zero (s := {m}) fun k hk ↦ ?_
      rw [Finset.mem_singleton] at hk
      exact hf_notMem k ((hdisj hk).notMem_of_mem_right hm)
    · push Not at hx
      exact summable_of_ne_finset_zero (s := ∅) fun k _ ↦ hf_notMem k (hx k)
  set u : E → ℝ := fun x ↦ ∑' k : ℕ, f k x
  have hu_nn : ∀ x : E, 0 ≤ u x := fun x ↦ tsum_nonneg fun k ↦ hf_nn k x
  have hu_on_ball : ∀ m : ℕ, ∀ x ∈ Bin m, u x = h m := by
    intro m x hx
    have hxB : x ∈ B m := ball_subset_ball (half_le_self (hr_pos m).le) hx
    have hx_cl : x ∈ closedBall (c m) (b m).rIn := ball_subset_closedBall hx
    dsimp only [u]
    rw [tsum_eq_single m]
    · simp [f, (b m).one_of_mem_closedBall hx_cl]
    · intro k hk
      exact hf_notMem k ((hdisj hk).notMem_of_mem_right hxB)
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    let U : Set E := ball x₀ (4⁻¹ : ℝ)
    have hU_mem : U ∈ 𝓝 x₀ := ball_mem_nhds x₀ (by norm_num)
    have huniq : ∀ {j k : ℕ}, (U ∩ B j).Nonempty → (U ∩ B k).Nonempty → j = k := by
      rintro j k ⟨y, hyU, hyj⟩ ⟨z, hzU, hzk⟩
      by_contra hjk
      have hdist := hdist_ge hjk
      have h1 : dist (c j) y < 4⁻¹ := (mem_ball'.mp hyj).trans_le (hr_quarter j)
      have h2 : dist y x₀ < 4⁻¹ := mem_ball.mp hyU
      have h3 : dist x₀ z < 4⁻¹ := mem_ball'.mp hzU
      have h4 : dist z (c k) < 4⁻¹ := (mem_ball.mp hzk).trans_le (hr_quarter k)
      have htri : dist (c j) (c k) ≤ dist (c j) y + dist y x₀ + dist x₀ z + dist z (c k) := by
        linarith [dist_triangle (c j) y x₀, dist_triangle (c j) x₀ z, dist_triangle (c j) z (c k)]
      linarith
    by_cases hm : ∃ m : ℕ, (U ∩ B m).Nonempty
    · obtain ⟨m, hm⟩ := hm
      have hev : u =ᶠ[𝓝 x₀] f m := by
        filter_upwards [hU_mem] with y hyU
        dsimp only [u]
        rw [tsum_eq_single m]
        intro k hkm
        by_contra hfk
        have hyk : y ∈ B k := by
          by_contra hyk'
          exact hfk (hf_notMem k hyk')
        exact hkm (huniq ⟨y, hyU, hyk⟩ hm)
      exact (contDiffAt_const.mul (b m).contDiffAt).congr_of_eventuallyEq hev
    · push Not at hm
      have hev : u =ᶠ[𝓝 x₀] (0 : E → ℝ) := by
        filter_upwards [hU_mem] with y hyU
        have hzero : ∀ k : ℕ, f k y = 0 := fun k ↦ by
          refine hf_notMem k fun hyk ↦ ?_
          exact (Set.not_nonempty_iff_eq_empty.mpr (hm k)) ⟨y, hyU, hyk⟩
        simp [u, hzero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hu_meas : AEStronglyMeasurable u volume := hu_smooth.continuous.aestronglyMeasurable
  have hu_int : Integrable u volume := by
    refine ⟨hu_meas, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : ∀ x : E, ‖u x‖ₑ = ∑' k : ℕ, ENNReal.ofReal (f k x) := by
      intro x
      rw [Real.eNorm_eq_ofReal (hu_nn x)]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hf_nn k x) (hf_sum x)
    simp_rw [heq]
    rw [lintegral_tsum fun k ↦ (hf_meas k).ennreal_ofReal.aemeasurable]
    set V₁ : ℝ≥0∞ := volume (ball (0 : E) 1)
    have hterm : ∀ k : ℕ,
        ∫⁻ x, ENNReal.ofReal (f k x) ∂volume ≤ (2⁻¹ : ℝ≥0∞) ^ k * V₁ := by
      intro k
      have hind_le : ∀ x : E,
          ENNReal.ofReal (f k x) ≤ (B k).indicator (fun _ ↦ ENNReal.ofReal (h k)) x := by
        intro x
        by_cases hx : x ∈ B k
        · rw [indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal (by simpa [indicator_of_mem hx] using hf_le_ind k x)
        · rw [indicator_of_notMem hx, hf_notMem k hx, ENNReal.ofReal_zero]
      have hlint : ∫⁻ x, ENNReal.ofReal (f k x) ∂volume ≤
          ENNReal.ofReal (h k * r k ^ d) * V₁ := by
        calc ∫⁻ x, ENNReal.ofReal (f k x) ∂volume
            ≤ ∫⁻ x, (B k).indicator (fun _ ↦ ENNReal.ofReal (h k)) x ∂volume :=
              lintegral_mono hind_le
          _ = ENNReal.ofReal (h k) * volume (B k) :=
              lintegral_indicator_const measurableSet_ball _
          _ = ENNReal.ofReal (h k * r k ^ d) * V₁ := by
              rw [(volume : Measure E).addHaar_ball_of_pos (c k) (hr_pos k), ← mul_assoc,
                ← ENNReal.ofReal_mul (hh_pos k).le]
      have hr1 : r k ≤ 1 := (hr_quarter k).trans (by norm_num)
      have hpow : r k ^ d ≤ r k := pow_le_of_le_one (hr_pos k).le hr1 (Nat.ne_of_gt hd_pos)
      have hprod : h k * r k ^ d ≤ (2⁻¹ : ℝ) ^ k := by
        have hr_inv : r k ≤ ((2 : ℝ) ^ k * h k)⁻¹ := min_le_right _ _
        calc h k * r k ^ d
            ≤ h k * r k := mul_le_mul_of_nonneg_left hpow (hh_pos k).le
          _ ≤ h k * ((2 : ℝ) ^ k * h k)⁻¹ := mul_le_mul_of_nonneg_left hr_inv (hh_pos k).le
          _ = (2⁻¹ : ℝ) ^ k := by
              rw [mul_inv, inv_pow]
              field_simp [(hh_pos k).ne']
      have hofReal : ENNReal.ofReal (h k * r k ^ d) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
        calc ENNReal.ofReal (h k * r k ^ d)
            ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) := ENNReal.ofReal_le_ofReal hprod
          _ = (2⁻¹ : ℝ≥0∞) ^ k := by
              rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
                ENNReal.ofReal_ofNat]
      exact hlint.trans (mul_le_mul_left hofReal V₁)
    refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ measure_ball_lt_top
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      have htwo : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
      exact ENNReal.sub_eq_of_eq_add (by simp) htwo.symm
    rw [hsub, inv_inv]
    exact ENNReal.ofNat_lt_top
  have hu_Lp : MemLp u 1 volume := memLp_one_iff_integrable.mpr hu_int
  have hu_W : MemWeightedLs s u := memWeightedLs_of_memLp hs le_rfl hu_Lp
  have hu_ne : ¬ (u =ᵐ[volume] 0) := by
    intro h0
    have hpos : 0 < volume (Bin 0) := measure_ball_pos volume (c 0) (half_pos (hr_pos 0))
    have hne : (Bin 0 ∩ {x : E | u x = 0}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Bin 0 ⊆ {x : E | u x = 0}ᶜ := subset_compl_iff_disjoint_right.mpr
        (Set.disjoint_iff_inter_eq_empty.mpr hemp)
      have hnull : volume {x : E | u x = 0}ᶜ = 0 := mem_ae_iff.mp h0
      exact hpos.ne' (measure_mono_null hsub hnull)
    obtain ⟨x, hxB, hx0⟩ := hne
    have hval := hu_on_ball 0 x hxB
    rw [mem_ofPred_eq] at hx0
    linarith [hh_pos 0]
  refine ⟨u, hu_nn, hu_smooth, hu_ne, hu_Lp, hu_W, fun v hvu hv ↦ ?_⟩
  obtain ⟨_, δ, ⟨hδ0, hδ2s⟩, R, hR1, C, hC0, hv_bd⟩ :=
    (memGrowthLs_iff_exists_radius_bound s v).mp hv
  obtain ⟨k, hk⟩ := exists_nat_gt (Max.max R (C * (2 : ℝ) ^ (2 * s)))
  have hpos_k : 0 < volume (Bin k) := measure_ball_pos volume (c k) (half_pos (hr_pos k))
  have hne_k : (Bin k ∩ {x : E | v x = u x}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Bin k ⊆ {x : E | v x = u x}ᶜ := subset_compl_iff_disjoint_right.mpr
      (Set.disjoint_iff_inter_eq_empty.mpr hemp)
    have hnull : volume {x : E | v x = u x}ᶜ = 0 := mem_ae_iff.mp hvu
    exact hpos_k.ne' (measure_mono_null hsub hnull)
  obtain ⟨x, hxB, hvu_x⟩ := hne_k
  have hx_dist : ‖x - c k‖ < 4⁻¹ := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hxB).trans_le ((half_le_self (hr_pos k).le).trans (hr_quarter k))
  have hc_norm : ‖c k‖ = (k : ℝ) + 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he, mul_one]
  have hx_low : (k : ℝ) + 1 ≤ ‖x‖ := by
    have htri : ‖c k‖ - ‖c k - x‖ ≤ ‖x‖ := by
      simpa [sub_sub_cancel] using norm_sub_norm_le (c k) (c k - x)
    rw [norm_sub_rev] at htri
    linarith
  have hx_high : ‖x‖ ≤ 2 * ((k : ℝ) + 2) := by
    have htri : ‖x‖ ≤ ‖c k‖ + ‖x - c k‖ := norm_le_insert' x (c k)
    linarith
  have hxR : R ≤ ‖x‖ := ((le_max_left _ _).trans hk.le).trans (by linarith)
  have hx1 : 1 ≤ ‖x‖ := hR1.trans hxR
  have hv_x : |v x| = ((k : ℝ) + 2) ^ (2 * s + 1) := by
    rw [mem_ofPred_eq.mp hvu_x, hu_on_ball k x hxB, abs_of_pos (hh_pos k)]
  have hstep := hv_bd x hxR
  rw [hv_x] at hstep
  have hrpow_bound : ‖x‖ ^ (2 * s - δ) ≤ (2 : ℝ) ^ (2 * s) * ((k : ℝ) + 2) ^ (2 * s) := by
    calc ‖x‖ ^ (2 * s - δ)
        ≤ ‖x‖ ^ (2 * s) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ (2 * ((k : ℝ) + 2)) ^ (2 * s) :=
          Real.rpow_le_rpow (norm_nonneg x) hx_high (by positivity)
      _ = (2 : ℝ) ^ (2 * s) * ((k : ℝ) + 2) ^ (2 * s) :=
          Real.mul_rpow zero_le_two (by positivity)
  have hprod : ((k : ℝ) + 2) * ((k : ℝ) + 2) ^ (2 * s) ≤
      (C * (2 : ℝ) ^ (2 * s)) * ((k : ℝ) + 2) ^ (2 * s) := by
    calc ((k : ℝ) + 2) * ((k : ℝ) + 2) ^ (2 * s)
        = ((k : ℝ) + 2) ^ (2 * s + 1) := by
          rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
      _ ≤ C * ‖x‖ ^ (2 * s - δ) := hstep
      _ ≤ C * ((2 : ℝ) ^ (2 * s) * ((k : ℝ) + 2) ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left hrpow_bound hC0
      _ = (C * (2 : ℝ) ^ (2 * s)) * ((k : ℝ) + 2) ^ (2 * s) := (mul_assoc _ _ _).symm
  have hk_le : (k : ℝ) + 2 ≤ C * (2 : ℝ) ^ (2 * s) :=
    le_of_mul_le_mul_right hprod (Real.rpow_pos_of_pos (by positivity) _)
  have hk_gt : C * (2 : ℝ) ^ (2 * s) < (k : ℝ) := (le_max_right _ _).trans_lt hk
  linarith

/-- Smooth separation witness between `L^1(E) ∩ L_s(E)` and `ℒ_s(E)`: on any nontrivial space
`E` and `0 < s`, there exists a smooth nonnegative function `u : E → ℝ` belonging to `L^1(E)` and
`MemWeightedLs s` that fails `MemGrowthLs s`. -/
theorem exists_memLp_one_memWeightedLs_not_memGrowthLs [Nontrivial E] {s : ℝ} (hs : 0 < s) :
    ∃ u : E → ℝ, (∀ x, 0 ≤ u x) ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧
      MemLp u 1 volume ∧ MemWeightedLs s u ∧ ¬ MemGrowthLs s u := by
  obtain ⟨u, hu_nn, hu_smooth, _, hu_Lp, hu_W, hnot⟩ :=
    exists_nonneg_memLp_one_not_memGrowthLs_of_ae_eq (E := E) hs
  exact ⟨u, hu_nn, hu_smooth, hu_Lp, hu_W, hnot u Filter.EventuallyEq.rfl⟩

end GrowthSpace

end ConicalNonlocal
