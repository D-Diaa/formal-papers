module

public import PaperLib.Analysis.CompressibleNavierStokes.HolderShift
public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Local Parabolic Contraction and One-Step Spatial Differentiation

This module constructs the local well-posedness and one-step spatial differentiation engine for the
one-dimensional barotropic compressible Navier–Stokes system in Lagrangian mass coordinates on
parabolic Hölder slabs `ℝ × [t₀, t₁]`:

1. **Time-independent slab lift and spatial regularity predicates**: `slabLiftL`, `HasSpatialDeriv`,
   and `SmoothUpTo` with algebraic and real-power closure laws.
2. **Uniform frozen-coefficient Banach contraction**: `exists_local_parabolic_solution` constructs
   a local solution `(u, v, v₁)` on `[t₀, t₁]` for `t₁ - t₀ ≤ δ` with `δ > 0` depending only on
   `(γ, α, c_low, C_high, M_v, M_u)`, together with uniform linear contraction bounds at exponents
   `1/2` and `1/4`; `eq_of_local_parabolic_solution` establishes local uniqueness on short slabs.
3. **One-step coupled parabolic spatial differentiation**: `differentiate_coupled_parabolic`
   differentiates a coupled linear parabolic-integral system `∂_t u - a ∂_x^2 u = R + d₀ v₁`,
   `v₁ = v₁(t₀) + ∫_{t₀}^t ∂_x^2 u` via Banach contraction at exponent `1/2` and difference-quotient
   convergence at exponent `1/4`.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

/-! ### Exponent Constants, Slab Lift, and Lowering Commutation -/

section SlabLiftAndConstants

theorem one_half_pos : (0 : ℝ≥0) < 1 / 2 := by norm_num

theorem one_half_lt_one : (1 / 2 : ℝ≥0) < 1 := by norm_num

theorem one_half_le_one : (1 / 2 : ℝ≥0) ≤ 1 := one_half_lt_one.le

theorem one_quarter_pos : (0 : ℝ≥0) < 1 / 4 := by norm_num

theorem one_quarter_lt_one_half : (1 / 4 : ℝ≥0) < 1 / 2 := by norm_num

theorem one_quarter_le_one_half : (1 / 4 : ℝ≥0) ≤ 1 / 2 := one_quarter_lt_one_half.le

theorem one_quarter_lt_one : (1 / 4 : ℝ≥0) < 1 := by norm_num

theorem one_quarter_le_one : (1 / 4 : ℝ≥0) ≤ 1 := one_quarter_lt_one.le

theorem one_sub_half_div_two : (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) / 2 = 3 / 4 := by norm_num

theorem one_sub_quarter_div_two : (1 : ℝ) - ((1 / 4 : ℝ≥0) : ℝ) / 2 = 7 / 8 := by norm_num

/-- Spatial projection `slab t₀ t₁ → E1`. -/
def slabSpaceProj {t₀ t₁ : ℝ} (p : slab (E := E1) t₀ t₁) : E1 :=
  (p : ParabolicSpaceTime E1).space

@[simp]
theorem slabSpaceProj_slabMk {t₀ t₁ : ℝ} (x : E1) (t : Icc t₀ t₁) :
    slabSpaceProj (slabMk x t) = x := by
  simp [slabSpaceProj]

theorem lipschitzWith_slabSpaceProj {t₀ t₁ : ℝ} :
    LipschitzWith 1 (slabSpaceProj (t₀ := t₀) (t₁ := t₁)) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    simpa [slabSpaceProj, Subtype.dist_eq] using dist_space_le (p : ParabolicSpaceTime E1) q

/-- Lift of a purely spatial Hölder function on `E1` to a time-independent function on a slab. -/
def slabLiftL {α : ℝ≥0} {t₀ t₁ : ℝ} :
    HolderSpace α E1 ℝ →L[ℝ] HolderSpace α (slab (E := E1) t₀ t₁) ℝ :=
  HolderSpace.compLipschitzL (α := α) (slabSpaceProj (t₀ := t₀) (t₁ := t₁))
    lipschitzWith_slabSpaceProj

@[simp]
theorem slabLiftL_apply {α : ℝ≥0} {t₀ t₁ : ℝ} (f : HolderSpace α E1 ℝ)
    (p : slab (E := E1) t₀ t₁) :
    slabLiftL f p = f (p : ParabolicSpaceTime E1).space := by
  simp [slabLiftL, HolderSpace.compLipschitzL_apply, slabSpaceProj]

theorem norm_slabLiftL_le {α : ℝ≥0} {t₀ t₁ : ℝ} (f : HolderSpace α E1 ℝ) :
    ‖slabLiftL (t₀ := t₀) (t₁ := t₁) f‖ ≤ ‖f‖ := by
  have h := (slabLiftL (α := α) (t₀ := t₀) (t₁ := t₁)).le_opNorm f
  have hop : ‖slabLiftL (α := α) (t₀ := t₀) (t₁ := t₁)‖ ≤ 1 := by
    simpa [slabLiftL] using
      HolderSpace.norm_compLipschitzL_le (α := α) (Y := ℝ)
        (lipschitzWith_slabSpaceProj (t₀ := t₀) (t₁ := t₁))
  exact h.trans (by nlinarith [norm_nonneg f])

theorem holderLowerL_mul {α β : ℝ≥0} {X : Type*} [MetricSpace X]
    (hβα : β ≤ α) (f g : HolderSpace α X ℝ) :
    holderLowerL hβα (f * g) = holderLowerL hβα f * holderLowerL hβα g :=
  HolderSpace.ext fun x ↦ by simp

theorem holderLowerL_holderShiftL {α β : ℝ≥0} {t₀ t₁ : ℝ}
    (hβα : β ≤ α) (h : E1) (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) :
    holderLowerL hβα (holderShiftL h f) = holderShiftL h (holderLowerL hβα f) :=
  HolderSpace.ext fun p ↦ by simp

theorem holderShiftL_mul {α : ℝ≥0} {t₀ t₁ : ℝ} (h : E1)
    (f g : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) :
    holderShiftL h (f * g) = holderShiftL h f * holderShiftL h g :=
  HolderSpace.ext fun p ↦ by simp

theorem holderLowerL_dx2L {α β : ℝ≥0} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hβα : β ≤ α) (u : ParabolicC2HolderSpace α E1 ℝ ht) :
    holderLowerL hβα (dx2L u) = dx2L (parabolicLowerL hβα u) :=
  HolderSpace.ext fun p ↦ by simp [dx2L_apply, spatialSecondFDerivL_parabolicLowerL]

theorem holderLowerL_timeDerivL {α β : ℝ≥0} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hβα : β ≤ α) (u : ParabolicC2HolderSpace α E1 ℝ ht) :
    holderLowerL hβα (timeDerivL u) = timeDerivL (parabolicLowerL hβα u) :=
  HolderSpace.ext fun p ↦ by simp [timeDerivL_parabolicLowerL]

theorem holderLowerL_timeIntL {α β : ℝ≥0} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hα : α ≤ 1) (hβα : β ≤ α) (f : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) :
    holderLowerL hβα (timeIntL ht hα f) = timeIntL ht (hβα.trans hα) (holderLowerL hβα f) :=
  HolderSpace.ext fun p ↦ by
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    simp only [holderLowerL_apply, timeIntL_slabMk]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [timeExtension_def]

theorem norm_valueHolderL_le_mul {α : ℝ≥0} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hα : α ≤ 1) (u : ParabolicC2HolderSpace α E1 ℝ ht) :
    ‖valueHolderL hα u‖ ≤ 24 * ‖u‖ := by
  have h := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα u
  linarith [norm_nonneg (spatialFDerivHolderL hα u)]

end SlabLiftAndConstants

/-! ### Spatial Derivative Predicate `HasSpatialDeriv` and All-Order `SmoothUpTo` -/

section SpatialDerivatives

/-- `HasSpatialDeriv f f'` asserts that `f'` is the pointwise 1D spatial derivative of `f` on
every time slice `t ∈ [t₀, t₁]`. -/
@[expose] def HasSpatialDeriv {t₀ t₁ : ℝ} {α : ℝ≥0}
    (f f' : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) : Prop :=
  ∀ (t : Icc t₀ t₁) (x : ℝ),
    HasDerivAt (fun y : ℝ ↦ f (slabMk (coord1.symm y) t))
      (f' (slabMk (coord1.symm x) t)) x

namespace HasSpatialDeriv

variable {t₀ t₁ : ℝ} {α : ℝ≥0}

theorem unique {f g₁ g₂ : HolderSpace α (slab (E := E1) t₀ t₁) ℝ}
    (h₁ : HasSpatialDeriv f g₁) (h₂ : HasSpatialDeriv f g₂) : g₁ = g₂ := by
  refine HolderSpace.ext fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  have h := (h₁ t (coord1 x)).unique (h₂ t (coord1 x))
  simpa [coord1.symm_apply_apply] using h

theorem zero : HasSpatialDeriv (0 : HolderSpace α (slab (E := E1) t₀ t₁) ℝ) 0 := fun _ x ↦ by
  simpa using hasDerivAt_const x (0 : ℝ)

theorem const (c : ℝ) :
    HasSpatialDeriv (HolderSpace.const (α := α) (X := slab (E := E1) t₀ t₁) c) 0 := fun _ x ↦ by
  simpa using hasDerivAt_const x c

theorem add {f f' g g' : HolderSpace α (slab (E := E1) t₀ t₁) ℝ}
    (hf : HasSpatialDeriv f f') (hg : HasSpatialDeriv g g') :
    HasSpatialDeriv (f + g) (f' + g') := fun t x ↦ by
  simpa [HolderSpace.add_apply] using (hf t x).fun_add (hg t x)

theorem sub {f f' g g' : HolderSpace α (slab (E := E1) t₀ t₁) ℝ}
    (hf : HasSpatialDeriv f f') (hg : HasSpatialDeriv g g') :
    HasSpatialDeriv (f - g) (f' - g') := fun t x ↦ by
  simpa [HolderSpace.sub_apply] using (hf t x).fun_sub (hg t x)

theorem smul (c : ℝ) {f f' : HolderSpace α (slab (E := E1) t₀ t₁) ℝ}
    (hf : HasSpatialDeriv f f') :
    HasSpatialDeriv (c • f) (c • f') := fun t x ↦ by
  simpa [HolderSpace.smul_apply, smul_eq_mul] using (hf t x).const_mul c

theorem mul {f f' g g' : HolderSpace α (slab (E := E1) t₀ t₁) ℝ}
    (hf : HasSpatialDeriv f f') (hg : HasSpatialDeriv g g') :
    HasSpatialDeriv (f * g) (f' * g + f * g') := fun t x ↦ by
  simpa [HolderSpace.mul_apply, HolderSpace.add_apply] using (hf t x).fun_mul (hg t x)

theorem holderRpow (p : ℝ) {f f' : HolderSpace α (slab (E := E1) t₀ t₁) ℝ}
    {c C : ℝ} (hc : 0 < c) (hbd : ∀ q, c ≤ f q ∧ f q ≤ C)
    (hf : HasSpatialDeriv f f') :
    HasSpatialDeriv (CompressibleNavierStokes.holderRpow p f hc hbd)
      (p • (CompressibleNavierStokes.holderRpow (p - 1) f hc hbd * f')) := fun t x ↦ by
  have hpos : f (slabMk (coord1.symm x) t) ≠ 0 := (hc.trans_le (hbd _).1).ne'
  have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos)).comp x (hf t x)
  simpa [Function.comp_def, HolderSpace.smul_apply, HolderSpace.mul_apply, holderRpow_apply,
    smul_eq_mul, mul_assoc] using h1

theorem timeIntL {ht : t₀ < t₁} (hα : α ≤ 1)
    {f f' : HolderSpace α (slab (E := E1) t₀ t₁) ℝ} (hf : HasSpatialDeriv f f') :
    HasSpatialDeriv (CompressibleNavierStokes.timeIntL ht hα f)
      (CompressibleNavierStokes.timeIntL ht hα f') :=
  hasDerivAt_timeIntL_of_hasDerivAt ht hα f f' hf

theorem valueHolderL {ht : t₀ < t₁} (hα : α ≤ 1) (u : ParabolicC2HolderSpace α E1 ℝ ht) :
    HasSpatialDeriv (ParabolicC2HolderSpace.valueHolderL hα u) (dx1L hα u) := fun t x ↦ by
  simpa [ParabolicC2HolderSpace.valueHolderL_apply] using
    hasDerivAt_spatialSlice_coord1 hα u t x

theorem dx1L {ht : t₀ < t₁} (hα : α ≤ 1) (u : ParabolicC2HolderSpace α E1 ℝ ht) :
    HasSpatialDeriv (CompressibleNavierStokes.dx1L hα u) (dx2L u) :=
  hasDerivAt_dx1L_coord1 hα u

theorem slabLiftL_of_boundedC2 (hα : α ≤ 1) (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    {M0 M1 M2 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hb0 : ∀ x, |g x| ≤ M0) (hb1 : ∀ x, |deriv g x| ≤ M1) (hb2 : ∀ x, |deriv (deriv g) x| ≤ M2) :
    HasSpatialDeriv
      (slabLiftL (t₀ := t₀) (t₁ := t₁)
        (holderSpaceOfBoundedC1 hα g (hg.of_le (by norm_num)) hM0 hM1 hb0 hb1))
      (slabLiftL (t₀ := t₀) (t₁ := t₁)
        (holderSpaceOfBoundedC1 hα (deriv g) hg.deriv' hM1 hM2 hb1 hb2)) := fun t x ↦ by
  have hd : HasDerivAt g (deriv g x) x :=
    ((hg.of_le (by norm_num)).differentiable one_ne_zero x).hasDerivAt
  simpa [slabLiftL_apply, holderSpaceOfBoundedC1_apply, coord1.apply_symm_apply] using hd

/-- Extracting `HasSpatialDeriv` from convergence of spatial difference quotients in a lower
Hölder space. -/
theorem of_tendsto_diffQuot {β : ℝ≥0} (hβα : β ≤ α)
    {f f' : HolderSpace α (slab (E := E1) t₀ t₁) ℝ}
    (htend : Tendsto
      (fun h : ℝ ↦ h⁻¹ • (holderShiftL (h • e0) (holderLowerL hβα f) - holderLowerL hβα f) -
        holderLowerL hβα f') (𝓝[≠] 0) (𝓝 0)) :
    HasSpatialDeriv f f' := by
  intro t x
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  set p := slabMk (coord1.symm x) t
  have hnorm : Tendsto
      (fun h : ℝ ↦ ‖h⁻¹ • (holderShiftL (h • e0) (holderLowerL hβα f) - holderLowerL hβα f) -
        holderLowerL hβα f'‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 htend
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun h ↦ ?_) hnorm
  have hpt := (h⁻¹ • (holderShiftL (h • e0) (holderLowerL hβα f) - holderLowerL hβα f) -
    holderLowerL hβα f').norm_apply_le p
  have hsh : slabSpatialShift (h • e0) p = slabMk (coord1.symm (x + h)) t := by
    simp only [p, slabSpatialShift_slabMk, coord1_symm_apply, add_smul]
  simp only [HolderSpace.sub_apply, HolderSpace.smul_apply, holderShiftL_apply,
    holderLowerL_apply, smul_eq_mul, Real.norm_eq_abs, hsh] at hpt
  simpa only [slope_def_field, div_eq_inv_mul, smul_eq_mul, Real.norm_eq_abs, vadd_eq_add,
    add_comm h x, p] using hpt

/-- Extracting `HasSpatialDeriv` for `u`, `∂_x u`, `∂_x^2 u`, and `∂_t u` from convergence of
spatial difference quotients in `ParabolicC2HolderSpace β`. -/
theorem of_tendsto_parabolic_diffQuot {ht : t₀ < t₁} {β : ℝ≥0} (hα : α ≤ 1) (hβα : β ≤ α)
    {u w : ParabolicC2HolderSpace α E1 ℝ ht}
    (htend : Tendsto
      (fun h : ℝ ↦ h⁻¹ • (parabolicShiftL (h • e0) (parabolicLowerL hβα u) -
        parabolicLowerL hβα u) - parabolicLowerL hβα w) (𝓝[≠] 0) (𝓝 0)) :
    HasSpatialDeriv (ParabolicC2HolderSpace.valueHolderL hα u)
        (ParabolicC2HolderSpace.valueHolderL hα w) ∧
      HasSpatialDeriv (CompressibleNavierStokes.dx1L hα u) (CompressibleNavierStokes.dx1L hα w) ∧
      HasSpatialDeriv (dx2L u) (dx2L w) ∧
      HasSpatialDeriv (timeDerivL u) (timeDerivL w) := by
  have hβ : β ≤ 1 := hβα.trans hα
  have hmap : ∀ (L : ParabolicC2HolderSpace β E1 ℝ ht →L[ℝ]
        HolderSpace β (slab (E := E1) t₀ t₁) ℝ)
      (g g' : HolderSpace α (slab (E := E1) t₀ t₁) ℝ),
      (∀ v : ParabolicC2HolderSpace β E1 ℝ ht, ∀ h : ℝ,
        L (parabolicShiftL (h • e0) v) = holderShiftL (h • e0) (L v)) →
      L (parabolicLowerL hβα u) = holderLowerL hβα g →
      L (parabolicLowerL hβα w) = holderLowerL hβα g' →
      HasSpatialDeriv g g' := by
    intro L g g' hcomm hgu hgw
    refine of_tendsto_diffQuot hβα ?_
    have h1 := ((L.continuous.tendsto 0).comp htend)
    rw [map_zero] at h1
    refine h1.congr fun h ↦ ?_
    simp only [Function.comp_apply, map_sub, map_smul, hcomm, hgu, hgw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hmap (ParabolicC2HolderSpace.valueHolderL hβ) _ _
      (fun v h ↦ HolderSpace.ext fun p ↦ by simp [parabolicShiftL_apply])
      (HolderSpace.ext fun p ↦ by simp [parabolicLowerL_apply])
      (HolderSpace.ext fun p ↦ by simp [parabolicLowerL_apply])
  · refine hmap (CompressibleNavierStokes.dx1L hβ) _ _
      (fun v h ↦ dx1L_parabolicShiftL hβ (h • e0) v)
      (HolderSpace.ext fun p ↦ by simp [dx1L_apply, spatialFDerivL_parabolicLowerL])
      (HolderSpace.ext fun p ↦ by simp [dx1L_apply, spatialFDerivL_parabolicLowerL])
  · refine hmap dx2L _ _
      (fun v h ↦ dx2L_parabolicShiftL (h • e0) v)
      (holderLowerL_dx2L hβα u).symm (holderLowerL_dx2L hβα w).symm
  · refine hmap timeDerivL _ _
      (fun v h ↦ timeDerivL_parabolicShiftL (h • e0) v)
      (holderLowerL_timeDerivL hβα u).symm (holderLowerL_timeDerivL hβα w).symm

end HasSpatialDeriv

/-- Existence of `m` iterated spatial derivatives in `HolderSpace (1 / 2) (slab t₀ t₁) ℝ`. -/
@[expose] def SmoothUpTo {t₀ t₁ : ℝ} : ℕ → HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ → Prop
  | 0, _ => True
  | m + 1, f => ∃ f', HasSpatialDeriv f f' ∧ SmoothUpTo m f'

namespace SmoothUpTo

variable {t₀ t₁ : ℝ}

theorem mono {m n : ℕ} (hmn : m ≤ n) {f : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ} :
    SmoothUpTo n f → SmoothUpTo m f := by
  induction m generalizing n f with
  | zero => intro _; trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rintro ⟨f', hf', hsm⟩
      exact ⟨f', hf', ih (by omega) hsm⟩

theorem zero (m : ℕ) : SmoothUpTo m (0 : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ) := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨0, HasSpatialDeriv.zero, ih⟩

theorem const (m : ℕ) (c : ℝ) :
    SmoothUpTo m (HolderSpace.const (α := (1 / 2 : ℝ≥0)) (X := slab (E := E1) t₀ t₁) c) := by
  cases m with
  | zero => trivial
  | succ m => exact ⟨0, HasSpatialDeriv.const c, zero m⟩

theorem add {m : ℕ} {f g : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ}
    (hf : SmoothUpTo m f) (hg : SmoothUpTo m g) : SmoothUpTo m (f + g) := by
  induction m generalizing f g with
  | zero => trivial
  | succ m ih =>
    rcases hf with ⟨f', hf', hfm⟩
    rcases hg with ⟨g', hg', hgm⟩
    exact ⟨f' + g', hf'.add hg', ih hfm hgm⟩

theorem sub {m : ℕ} {f g : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ}
    (hf : SmoothUpTo m f) (hg : SmoothUpTo m g) : SmoothUpTo m (f - g) := by
  induction m generalizing f g with
  | zero => trivial
  | succ m ih =>
    rcases hf with ⟨f', hf', hfm⟩
    rcases hg with ⟨g', hg', hgm⟩
    exact ⟨f' - g', hf'.sub hg', ih hfm hgm⟩

theorem smul {m : ℕ} (c : ℝ) {f : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ}
    (hf : SmoothUpTo m f) : SmoothUpTo m (c • f) := by
  induction m generalizing f with
  | zero => trivial
  | succ m ih =>
    rcases hf with ⟨f', hf', hfm⟩
    exact ⟨c • f', hf'.smul c, ih hfm⟩

theorem mul {m : ℕ} {f g : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ}
    (hf : SmoothUpTo m f) (hg : SmoothUpTo m g) : SmoothUpTo m (f * g) := by
  induction m generalizing f g with
  | zero => trivial
  | succ m ih =>
    rcases hf with ⟨f', hf', hfm⟩
    rcases hg with ⟨g', hg', hgm⟩
    exact ⟨f' * g + f * g', hf'.mul hg',
      add (ih hfm (mono (Nat.le_succ m) ⟨g', hg', hgm⟩))
        (ih (mono (Nat.le_succ m) ⟨f', hf', hfm⟩) hgm)⟩

theorem holderRpow {m : ℕ} (p : ℝ) {f : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ}
    {c C : ℝ} (hc : 0 < c) (hbd : ∀ q, c ≤ f q ∧ f q ≤ C)
    (hf : SmoothUpTo m f) : SmoothUpTo m (CompressibleNavierStokes.holderRpow p f hc hbd) := by
  induction m generalizing p with
  | zero => trivial
  | succ m ih =>
    rcases hf with ⟨f', hf', hfm⟩
    refine ⟨p • (CompressibleNavierStokes.holderRpow (p - 1) f hc hbd * f'),
      hf'.holderRpow p hc hbd, ?_⟩
    exact smul p (mul (ih (p - 1) (mono (Nat.le_succ m) ⟨f', hf', hfm⟩)) hfm)

theorem slabLiftL_of_smooth (m : ℕ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ k : ℕ, ∃ M ≥ 0, ∀ x, |iteratedDeriv k g x| ≤ M)
    {M0 M1 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (hb0 : ∀ x, |g x| ≤ M0) (hb1 : ∀ x, |deriv g x| ≤ M1) :
    SmoothUpTo m
      (slabLiftL (t₀ := t₀) (t₁ := t₁)
        (holderSpaceOfBoundedC1 one_half_le_one g (hg.of_le (by simp)) hM0 hM1 hb0 hb1)) := by
  induction m generalizing g M0 M1 with
  | zero => trivial
  | succ m ih =>
    have hg' : ContDiff ℝ ∞ (deriv g) := hg.deriv'
    have hbd' : ∀ k : ℕ, ∃ M ≥ 0, ∀ x, |iteratedDeriv k (deriv g) x| ≤ M := fun k ↦ by
      obtain ⟨M, hM, hk⟩ := hbd (k + 1)
      exact ⟨M, hM, fun x ↦ by simpa [iteratedDeriv_succ'] using hk x⟩
    obtain ⟨M2, hM2, hb2⟩ := hbd' 1
    have hb2' : ∀ x, |deriv (deriv g) x| ≤ M2 := fun x ↦ by
      simpa [iteratedDeriv_one] using hb2 x
    refine ⟨slabLiftL (t₀ := t₀) (t₁ := t₁)
        (holderSpaceOfBoundedC1 one_half_le_one (deriv g) (hg'.of_le (by simp)) hM1 hM2 hb1 hb2'),
      HasSpatialDeriv.slabLiftL_of_boundedC2 one_half_le_one g (hg.of_le (by simp))
        hM0 hM1 hM2 hb0 hb1 hb2',
      ih (deriv g) hg' hbd' hM1 hM2 hb1 hb2'⟩

end SmoothUpTo

end SpatialDerivatives

/-! ### Uniform Frozen-Coefficient Local Existence and Uniqueness -/

section LocalContraction

private lemma exists_delta_tau_le {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ s : ℝ, 0 < s → s ≤ δ → s + s ^ q ≤ ε := by
  let δ := min 1 ((ε / 2) ^ q⁻¹)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hε) _)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  refine ⟨δ, hδ_pos, hδ1, fun s hs hsδ ↦ ?_⟩
  have hs1 : s ≤ 1 := hsδ.trans hδ1
  have hsq : s ≤ s ^ q := by
    have := Real.rpow_le_rpow_of_exponent_ge hs hs1 hq1
    simpa using this
  have hpow : s ^ q ≤ ε / 2 := by
    calc s ^ q ≤ δ ^ q := Real.rpow_le_rpow hs.le hsδ hq.le
      _ ≤ ((ε / 2) ^ q⁻¹) ^ q := Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hq.le
      _ = ε / 2 := by rw [← Real.rpow_mul (half_pos hε).le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  linarith

private lemma exists_fixedPoint_closedBall {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {R : ℝ} (hR : 0 ≤ R) {T : Metric.closedBall (0 : E) R → Metric.closedBall (0 : E) R}
    {K : ℝ≥0} (hT : ContractingWith K T) :
    ∃ u : Metric.closedBall (0 : E) R, T u = u := by
  have := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
  obtain ⟨u, hu, -, -⟩ := hT.exists_fixedPoint ⟨0, Metric.mem_closedBall_self hR⟩ (edist_ne_top _ _)
  exact ⟨u, hu⟩

private def rpow_norm_bound (p c C M : ℝ) : ℝ :=
  max (c ^ p) (C ^ p) + |p| * max (c ^ (p - 1)) (C ^ (p - 1)) * M

private def rpow_lip_bound (p c C M : ℝ) : ℝ :=
  |p| * max (c ^ (p - 1)) (C ^ (p - 1)) +
    |p| * |p - 1| * max (c ^ (p - 2)) (C ^ (p - 2)) * (2 * M)

private lemma rpow_norm_bound_nonneg {p c C M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    0 ≤ rpow_norm_bound p c C M := by
  unfold rpow_norm_bound
  have h1 : 0 ≤ max (c ^ p) (C ^ p) := (Real.rpow_pos_of_pos hc _).le.trans (le_max_left _ _)
  have h2 : 0 ≤ max (c ^ (p - 1)) (C ^ (p - 1)) :=
    (Real.rpow_pos_of_pos hc _).le.trans (le_max_left _ _)
  positivity

private lemma rpow_lip_bound_nonneg {p c C M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    0 ≤ rpow_lip_bound p c C M := by
  unfold rpow_lip_bound
  have h1 : 0 ≤ max (c ^ (p - 1)) (C ^ (p - 1)) :=
    (Real.rpow_pos_of_pos hc _).le.trans (le_max_left _ _)
  have h2 : 0 ≤ max (c ^ (p - 2)) (C ^ (p - 2)) :=
    (Real.rpow_pos_of_pos hc _).le.trans (le_max_left _ _)
  positivity

private lemma holderRpow_norm_le_bound {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (p : ℝ) (f : HolderSpace α X ℝ) {c C M : ℝ} (hc : 0 < c)
    (hf : ∀ x, c ≤ f x ∧ f x ≤ C) (hfn : ‖f‖ ≤ M) :
    ‖holderRpow p f hc hf‖ ≤ rpow_norm_bound p c C M := by
  refine (norm_holderRpow_le p f hc hf).trans ?_
  unfold rpow_norm_bound
  have h1 : 0 ≤ max (c ^ (p - 1)) (C ^ (p - 1)) :=
    (Real.rpow_pos_of_pos hc _).le.trans (le_max_left _ _)
  gcongr

private lemma holderRpow_sub_le_bound {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (p : ℝ) (f g : HolderSpace α X ℝ) {c C M : ℝ} (hc : 0 < c)
    (hf : ∀ x, c ≤ f x ∧ f x ≤ C) (hg : ∀ x, c ≤ g x ∧ g x ≤ C)
    (hfn : ‖f‖ ≤ M) (hgn : ‖g‖ ≤ M) :
    ‖holderRpow p f hc hf - holderRpow p g hc hg‖ ≤ rpow_lip_bound p c C M * ‖f - g‖ := by
  refine (norm_holderRpow_sub_le p f g hc hf hg).trans ?_
  unfold rpow_lip_bound
  have h2 : 0 ≤ max (c ^ (p - 2)) (C ^ (p - 2)) :=
    (Real.rpow_pos_of_pos hc _).le.trans (le_max_left _ _)
  have hfg : ‖f‖ + ‖g‖ ≤ 2 * M := by linarith
  gcongr

private lemma norm_holderSpaceOfBoundedC1_le_three {α : ℝ≥0} (hα : α ≤ 1) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) {M : ℝ} (hM : 0 ≤ M)
    (hb0 : ∀ x, |f x| ≤ M) (hb1 : ∀ x, |deriv f x| ≤ M) :
    ‖holderSpaceOfBoundedC1 hα f hf hM hM hb0 hb1‖ ≤ 3 * M := by
  refine (norm_holderSpaceOfBoundedC1_le hα f hf hM hM hb0 hb1).trans ?_
  have : max (2 * M) M = 2 * M := max_eq_left (by linarith)
  linarith

private lemma coeff_lower_bound {γ α c C : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hc : 0 < c) {v : ℝ} (hv : c ≤ v ∧ v ≤ C) :
    γ * C ^ (-α - 1) ≤ γ * v ^ (-α - 1) := by
  have hvpos : 0 < v := hc.trans_le hv.1
  have hexp : -α - 1 ≤ 0 := by linarith
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hvpos hv.2 hexp) hγ.le

private lemma norm_sub_mul_le {R : Type*} [NonUnitalSeminormedRing R] (a a' b b' : R) :
    ‖a * b - a' * b'‖ ≤ ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ := by
  have h : a * b - a' * b' = (a - a') * b + a' * (b - b') := by
    rw [sub_mul, mul_sub]; abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- Evaluation of the 1D parabolic operator with zero drift and zero reaction. -/
theorem euclideanParabolicOperatorL_oneD_zero_apply {t₀ t₁ : ℝ} {ht : t₀ < t₁} {α : ℝ≥0}
    (hα : α ≤ 1) (a : HolderSpace α (slab (E := E1) t₀ t₁) ℝ)
    (u : ParabolicC2HolderSpace α E1 ℝ ht) (p : slab (E := E1) t₀ t₁) :
    euclideanParabolicOperatorL hα (fun _ _ : Fin 1 ↦ a) 0 0 u p =
      timeDerivL u p - a p * dx2L u p := by
  rw [show (0 : Fin 1 → HolderSpace α (slab (E := E1) t₀ t₁) ℝ) = fun _ ↦ 0 from rfl,
    euclideanParabolicOperatorL_oneD_apply]
  simp

/-- Polymorphic `dist = ‖· - ·‖` rewrite avoiding irreducible-type norm diamonds. -/
theorem dist_eq_norm_of_nacg {G : Type*} [NormedAddCommGroup G] (u v : G) :
    dist u v = ‖u - v‖ :=
  dist_eq_norm u v

/-- Polymorphic closed-ball-at-zero membership rewrite avoiding irreducible-type norm diamonds. -/
private lemma mem_closedBall_zero_iff_norm_le {G : Type*} [NormedAddCommGroup G] {R : ℝ} {u : G} :
    u ∈ Metric.closedBall 0 R ↔ ‖u‖ ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right]

/-- Zero-norm implies zero in `ParabolicC2HolderSpace`, avoiding irreducible-type norm diamonds. -/
theorem parabolic_eq_zero_of_norm_eq_zero {t₀ t₁ : ℝ} {ht : t₀ < t₁} {α : ℝ≥0}
    {u : ParabolicC2HolderSpace α E1 ℝ ht} (h : ‖u‖ = 0) : u = 0 := by
  refine ParabolicC2HolderSpace.ext fun p ↦ ?_
  have h1 : ‖u p‖ ≤ ‖ParabolicC2HolderSpace.valueL u‖ :=
    (ParabolicC2HolderSpace.valueL u).norm_coe_le_norm p
  have h2 : ‖ParabolicC2HolderSpace.valueL u‖ ≤ ‖u‖ :=
    ParabolicC2HolderSpace.norm_valueL_le u
  have h3 : ‖u p‖ = 0 := le_antisymm (h1.trans (h2.trans h.le)) (norm_nonneg _)
  simpa [ParabolicC2HolderSpace.zero_apply] using norm_eq_zero.1 h3

private def frozenRhs {t₀ t₁ : ℝ} {ht : t₀ < t₁} (γ α c2 C2 : ℝ) (hc2 : 0 < c2)
    (a₀ b₀ v v₁ : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ)
    (hv_in : ∀ p, c2 ≤ v p ∧ v p ≤ C2) (u : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht) :
    HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ :=
  (γ • holderRpow (-α - 1) v hc2 hv_in - a₀) * dx2L u +
  (-(γ * (α + 1)) • (holderRpow (-α - 2) v hc2 hv_in * v₁) - b₀) * dx1L one_half_le_one u +
  γ • (holderRpow (-γ - 1) v hc2 hv_in * v₁)

private lemma frozenRhs_pde_equiv {t₀ t₁ : ℝ} {ht : t₀ < t₁} {γ α c2 C2 : ℝ} (hc2 : 0 < c2)
    (a₀ b₀ v v₁ : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ)
    (hv_in : ∀ p, c2 ≤ v p ∧ v p ≤ C2) (u : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht) :
    euclideanParabolicOperatorL one_half_le_one (fun _ _ ↦ a₀) (fun _ ↦ b₀) 0 u =
      frozenRhs γ α c2 C2 hc2 a₀ b₀ v v₁ hv_in u ↔
    euclideanParabolicOperatorL one_half_le_one
        (fun _ _ ↦ γ • holderRpow (-α - 1) v hc2 hv_in) 0 0 u =
      (γ • holderRpow (-γ - 1) v hc2 hv_in -
        (γ * (α + 1)) • (holderRpow (-α - 2) v hc2 hv_in * dx1L one_half_le_one u)) * v₁ := by
  constructor <;> (
    intro h
    refine HolderSpace.ext fun p ↦ ?_
    have hp := congrArg (fun F : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ ↦ F p) h
    dsimp only [frozenRhs] at hp ⊢
    simp only [euclideanParabolicOperatorL_oneD_apply, euclideanParabolicOperatorL_oneD_zero_apply,
      HolderSpace.zero_apply, zero_mul, HolderSpace.add_apply, HolderSpace.sub_apply,
      HolderSpace.mul_apply, HolderSpace.smul_apply, smul_eq_mul] at hp ⊢
    linear_combination hp)

/-- Frozen-coefficient nonlinear right-hand side Lipschitz and deviation estimate on
`closedBall 0 R`. Factored out so local existence and uniqueness share the contraction bound. -/
private lemma frozen_rhs_estimates
    {γ α c_low C_high M_v R : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hc : 0 < c_low) (hcC : c_low ≤ C_high)
    (hMv : 0 ≤ M_v) (hR : 0 ≤ R) :
    ∃ K_dev ≥ 0, ∃ K_lip ≥ 0,
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁),
        (t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ) ≤ 1 →
        ((t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)) * (24 * R) ≤ c_low / 2 →
        ∀ (v0_s v0'_s : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ)
          (_hv0_bd : ∀ p, c_low ≤ v0_s p ∧ v0_s p ≤ C_high)
          (hv0_in : ∀ p, c_low / 2 ≤ v0_s p ∧ v0_s p ≤ 2 * C_high)
          (_hv0_norm : ‖v0_s‖ ≤ 3 * M_v) (_hv0'_norm : ‖v0'_s‖ ≤ 3 * M_v)
          (u u' : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht),
          ‖u‖ ≤ R → ‖u'‖ ≤ R →
          (∀ p, c_low / 2 ≤ (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u)) p ∧
            (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u)) p ≤ 2 * C_high) ∧
          (∀ p, c_low / 2 ≤ (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u')) p ∧
            (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u')) p ≤ 2 * C_high) ∧
          ∀ (hv_in : ∀ p, c_low / 2 ≤
              (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u)) p ∧
              (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u)) p ≤ 2 * C_high)
            (hv'_in : ∀ p, c_low / 2 ≤
              (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u')) p ∧
              (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u')) p ≤ 2 * C_high),
            ‖v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u)‖ ≤ 3 * M_v + c_low / 2 ∧
            ‖frozenRhs γ α (c_low / 2) (2 * C_high) (half_pos hc)
                (γ • holderRpow (-α - 1) v0_s (half_pos hc) hv0_in)
                (-(γ * (α + 1)) • (holderRpow (-α - 2) v0_s (half_pos hc) hv0_in * v0'_s))
                (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u))
                (v0'_s + timeIntL ht one_half_le_one (dx2L u)) hv_in u -
              γ • (holderRpow (-γ - 1) v0_s (half_pos hc) hv0_in * v0'_s)‖ ≤
                K_dev * ((t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)) ∧
            ‖frozenRhs γ α (c_low / 2) (2 * C_high) (half_pos hc)
                (γ • holderRpow (-α - 1) v0_s (half_pos hc) hv0_in)
                (-(γ * (α + 1)) • (holderRpow (-α - 2) v0_s (half_pos hc) hv0_in * v0'_s))
                (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u))
                (v0'_s + timeIntL ht one_half_le_one (dx2L u)) hv_in u -
              frozenRhs γ α (c_low / 2) (2 * C_high) (half_pos hc)
                (γ • holderRpow (-α - 1) v0_s (half_pos hc) hv0_in)
                (-(γ * (α + 1)) • (holderRpow (-α - 2) v0_s (half_pos hc) hv0_in * v0'_s))
                (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u'))
                (v0'_s + timeIntL ht one_half_le_one (dx2L u')) hv'_in u'‖ ≤
                K_lip * ((t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)) * ‖u - u'‖ := by
  let c2 := c_low / 2
  let C2 := 2 * C_high
  let Mv1 := 3 * M_v + c2
  have hc2 : 0 < c2 := half_pos hc
  have hMv1 : 0 ≤ Mv1 := by positivity
  let Na1 := rpow_norm_bound (-α - 1) c2 C2 Mv1
  let La1 := rpow_lip_bound (-α - 1) c2 C2 Mv1
  let Na2 := rpow_norm_bound (-α - 2) c2 C2 Mv1
  let La2 := rpow_lip_bound (-α - 2) c2 C2 Mv1
  let Ng1 := rpow_norm_bound (-γ - 1) c2 C2 Mv1
  let Lg1 := rpow_lip_bound (-γ - 1) c2 C2 Mv1
  have hNa1 : 0 ≤ Na1 := rpow_norm_bound_nonneg hc2 hMv1
  have hLa1 : 0 ≤ La1 := rpow_lip_bound_nonneg hc2 hMv1
  have hNa2 : 0 ≤ Na2 := rpow_norm_bound_nonneg hc2 hMv1
  have hLa2 : 0 ≤ La2 := rpow_lip_bound_nonneg hc2 hMv1
  have hNg1 : 0 ≤ Ng1 := rpow_norm_bound_nonneg hc2 hMv1
  have hLg1 : 0 ≤ Lg1 := rpow_lip_bound_nonneg hc2 hMv1
  let Mv1' := 3 * M_v + R
  let C_bdev := (γ * (α + 1)) * (La2 * (24 * R) * Mv1' + Na2 * R)
  let C_fdev := γ * (Lg1 * (24 * R) * Mv1' + Ng1 * R)
  let K_dev := (γ * La1 * (24 * R)) * R + C_bdev * (24 * R) + C_fdev
  let C_blip := (γ * (α + 1)) * (La2 * 24 * Mv1' + Na2)
  let C_flip := γ * (Lg1 * 24 * Mv1' + Ng1)
  let K_lip := (γ * La1 * 24 * R + γ * La1 * (24 * R)) +
    (C_blip * (24 * R) + C_bdev * 24) + C_flip
  have hK_dev : 0 ≤ K_dev := by positivity
  have hK_lip : 0 ≤ K_lip := by positivity
  refine ⟨K_dev, hK_dev, K_lip, hK_lip, ?_⟩
  intro t₀ t₁ ht hτ1 hτc v0_s v0'_s hv0_bd hv0_in hv0_norm hv0'_norm u u' hu hu'
  set τ := (t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)
  have hτ_nn : 0 ≤ τ := add_nonneg (sub_nonneg.2 ht.le) (by positivity)
  have htime : ‖timeIntL (α := (1 / 2 : ℝ≥0)) ht one_half_le_one‖ ≤ τ := by
    have h := norm_timeIntL_le (α := (1 / 2 : ℝ≥0)) ht one_half_le_one
    have hexp : (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) / 2 = 3 / 4 := by norm_num
    rwa [hexp] at h
  have hti_dx1 : ∀ w : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht,
      ‖timeIntL ht one_half_le_one (dx1L one_half_le_one w)‖ ≤ τ * (24 * ‖w‖) := fun w ↦ by
    have h1 := (timeIntL ht one_half_le_one).le_opNorm (dx1L one_half_le_one w)
    have h2 := norm_dx1L_le one_half_le_one w
    exact h1.trans (mul_le_mul htime h2 (norm_nonneg _) hτ_nn)
  have hti_dx2 : ∀ w : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht,
      ‖timeIntL ht one_half_le_one (dx2L w)‖ ≤ τ * ‖w‖ := fun w ↦ by
    have h1 := (timeIntL ht one_half_le_one).le_opNorm (dx2L w)
    have h2 := norm_dx2L_le w
    exact h1.trans (mul_le_mul htime h2 (norm_nonneg _) hτ_nn)
  have hv_box : ∀ w : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht, ‖w‖ ≤ R →
      ∀ p, c2 ≤ (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one w)) p ∧
        (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one w)) p ≤ C2 := fun w hw p ↦ by
    have hpt : |timeIntL ht one_half_le_one (dx1L one_half_le_one w) p| ≤ c2 := by
      have h1 : |timeIntL ht one_half_le_one (dx1L one_half_le_one w) p| ≤
          ‖timeIntL ht one_half_le_one (dx1L one_half_le_one w)‖ := by
        simpa [Real.norm_eq_abs] using
          (timeIntL ht one_half_le_one (dx1L one_half_le_one w)).norm_apply_le p
      have h2 := (hti_dx1 w).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) hτ_nn)
      exact (h1.trans h2).trans hτc
    have hb := hv0_bd p
    have hab := abs_le.1 hpt
    rw [HolderSpace.add_apply]
    dsimp only [c2, C2] at hab ⊢
    exact ⟨by linarith, by linarith⟩
  refine ⟨hv_box u hu, hv_box u' hu', ?_⟩
  intro hv_in hv'_in
  set v := v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u)
  set v' := v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u')
  set v₁ := v0'_s + timeIntL ht one_half_le_one (dx2L u)
  set v₁' := v0'_s + timeIntL ht one_half_le_one (dx2L u')
  set a₀ := γ • holderRpow (-α - 1) v0_s hc2 hv0_in
  set b₀ := -(γ * (α + 1)) • (holderRpow (-α - 2) v0_s hc2 hv0_in * v0'_s)
  set f₀ := γ • (holderRpow (-γ - 1) v0_s hc2 hv0_in * v0'_s)
  set a := γ • holderRpow (-α - 1) v hc2 hv_in
  set a' := γ • holderRpow (-α - 1) v' hc2 hv'_in
  set b := -(γ * (α + 1)) • (holderRpow (-α - 2) v hc2 hv_in * v₁)
  set b' := -(γ * (α + 1)) • (holderRpow (-α - 2) v' hc2 hv'_in * v₁')
  set f := γ • (holderRpow (-γ - 1) v hc2 hv_in * v₁)
  set f' := γ • (holderRpow (-γ - 1) v' hc2 hv'_in * v₁')
  have hv_norm : ‖v‖ ≤ Mv1 := by
    have h1 := norm_add_le v0_s (timeIntL ht one_half_le_one (dx1L one_half_le_one u))
    have h2 := (hti_dx1 u).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by norm_num)) hτ_nn)
    dsimp only [Mv1, c2]; linarith [h2.trans hτc]
  have hv'_norm : ‖v'‖ ≤ Mv1 := by
    have h1 := norm_add_le v0_s (timeIntL ht one_half_le_one (dx1L one_half_le_one u'))
    have h2 := (hti_dx1 u').trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' (by norm_num)) hτ_nn)
    dsimp only [Mv1, c2]; linarith [h2.trans hτc]
  have hv0_norm1 : ‖v0_s‖ ≤ Mv1 := by dsimp only [Mv1, c2]; linarith
  have hv1_norm : ‖v₁‖ ≤ Mv1' := by
    have h1 := norm_add_le v0'_s (timeIntL ht one_half_le_one (dx2L u))
    have h2 := (hti_dx2 u).trans (mul_le_mul hτ1 hu (norm_nonneg _) zero_le_one)
    dsimp only [Mv1']; linarith
  have hv1'_norm : ‖v₁'‖ ≤ Mv1' := by
    have h1 := norm_add_le v0'_s (timeIntL ht one_half_le_one (dx2L u'))
    have h2 := (hti_dx2 u').trans (mul_le_mul hτ1 hu' (norm_nonneg _) zero_le_one)
    dsimp only [Mv1']; linarith
  have hdv0 : ∀ w : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht, ‖w‖ ≤ R →
      ‖(v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one w)) - v0_s‖ ≤ 24 * R * τ :=
    fun w hw ↦ by
      rw [add_sub_cancel_left]
      calc ‖timeIntL ht one_half_le_one (dx1L one_half_le_one w)‖
          ≤ τ * (24 * ‖w‖) := hti_dx1 w
        _ ≤ τ * (24 * R) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) hτ_nn
        _ = 24 * R * τ := by ring
  have hdv10 : ∀ w : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht, ‖w‖ ≤ R →
      ‖(v0'_s + timeIntL ht one_half_le_one (dx2L w)) - v0'_s‖ ≤ R * τ := fun w hw ↦ by
    rw [add_sub_cancel_left]
    calc ‖timeIntL ht one_half_le_one (dx2L w)‖ ≤ τ * ‖w‖ := hti_dx2 w
      _ ≤ τ * R := mul_le_mul_of_nonneg_left hw hτ_nn
      _ = R * τ := by ring
  have hvv' : ‖v - v'‖ ≤ 24 * τ * ‖u - u'‖ := by
    have hsub : v - v' = timeIntL ht one_half_le_one (dx1L one_half_le_one (u - u')) := by
      simp only [v, v', add_sub_add_left_eq_sub, ← map_sub]
    rw [hsub]
    exact (hti_dx1 (u - u')).trans_eq (by ring)
  have hv1v1' : ‖v₁ - v₁'‖ ≤ τ * ‖u - u'‖ := by
    have hsub : v₁ - v₁' = timeIntL ht one_half_le_one (dx2L (u - u')) := by
      simp only [v₁, v₁', add_sub_add_left_eq_sub, ← map_sub]
    rw [hsub]
    exact hti_dx2 (u - u')
  have ha_dev : ‖a - a₀‖ ≤ γ * La1 * (24 * R) * τ := by
    rw [show a - a₀ = γ • (holderRpow (-α - 1) v hc2 hv_in - holderRpow (-α - 1) v0_s hc2 hv0_in) by
      simp [a, a₀, smul_sub]]
    rw [norm_smul, Real.norm_of_nonneg hγ.le]
    have h1 := holderRpow_sub_le_bound (-α - 1) v v0_s hc2 hv_in hv0_in hv_norm hv0_norm1
    have h2 := hdv0 u hu
    calc γ * ‖holderRpow (-α - 1) v hc2 hv_in - holderRpow (-α - 1) v0_s hc2 hv0_in‖
        ≤ γ * (La1 * ‖v - v0_s‖) := mul_le_mul_of_nonneg_left h1 hγ.le
      _ ≤ γ * (La1 * (24 * R * τ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hLa1) hγ.le
      _ = γ * La1 * (24 * R) * τ := by ring
  have ha'_dev : ‖a' - a₀‖ ≤ γ * La1 * (24 * R) * τ := by
    rw [show a' - a₀ =
      γ • (holderRpow (-α - 1) v' hc2 hv'_in - holderRpow (-α - 1) v0_s hc2 hv0_in) by
      simp [a', a₀, smul_sub]]
    rw [norm_smul, Real.norm_of_nonneg hγ.le]
    have h1 := holderRpow_sub_le_bound (-α - 1) v' v0_s hc2 hv'_in hv0_in hv'_norm hv0_norm1
    have h2 := hdv0 u' hu'
    calc γ * ‖holderRpow (-α - 1) v' hc2 hv'_in - holderRpow (-α - 1) v0_s hc2 hv0_in‖
        ≤ γ * (La1 * ‖v' - v0_s‖) := mul_le_mul_of_nonneg_left h1 hγ.le
      _ ≤ γ * (La1 * (24 * R * τ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hLa1) hγ.le
      _ = γ * La1 * (24 * R) * τ := by ring
  have ha_lip : ‖a - a'‖ ≤ γ * La1 * 24 * τ * ‖u - u'‖ := by
    rw [show a - a' = γ • (holderRpow (-α - 1) v hc2 hv_in - holderRpow (-α - 1) v' hc2 hv'_in) by
      simp [a, a', smul_sub]]
    rw [norm_smul, Real.norm_of_nonneg hγ.le]
    have h1 := holderRpow_sub_le_bound (-α - 1) v v' hc2 hv_in hv'_in hv_norm hv'_norm
    calc γ * ‖holderRpow (-α - 1) v hc2 hv_in - holderRpow (-α - 1) v' hc2 hv'_in‖
        ≤ γ * (La1 * ‖v - v'‖) := mul_le_mul_of_nonneg_left h1 hγ.le
      _ ≤ γ * (La1 * (24 * τ * ‖u - u'‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvv' hLa1) hγ.le
      _ = γ * La1 * 24 * τ * ‖u - u'‖ := by ring
  have hb_dev_gen : ∀ (w : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht) (hw : ‖w‖ ≤ R)
      (hwin : ∀ p, c2 ≤ (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one w)) p ∧
        (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one w)) p ≤ C2),
      ‖v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one w)‖ ≤ Mv1 →
      ‖v0'_s + timeIntL ht one_half_le_one (dx2L w)‖ ≤ Mv1' →
      ‖-(γ * (α + 1)) • (holderRpow (-α - 2) _ hc2 hwin *
          (v0'_s + timeIntL ht one_half_le_one (dx2L w))) - b₀‖ ≤ C_bdev * τ := by
    intro w hw hwin hwn hw1n
    rw [show -(γ * (α + 1)) • (holderRpow (-α - 2) _ hc2 hwin *
        (v0'_s + timeIntL ht one_half_le_one (dx2L w))) - b₀ =
      -(γ * (α + 1)) • (holderRpow (-α - 2) _ hc2 hwin *
          (v0'_s + timeIntL ht one_half_le_one (dx2L w)) -
        holderRpow (-α - 2) v0_s hc2 hv0_in * v0'_s) by simp [b₀, smul_sub]]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : 0 ≤ γ * (α + 1))]
    have hmul := norm_sub_mul_le (holderRpow (-α - 2) _ hc2 hwin)
      (holderRpow (-α - 2) v0_s hc2 hv0_in) (v0'_s + timeIntL ht one_half_le_one (dx2L w)) v0'_s
    have h1 := holderRpow_sub_le_bound (-α - 2) _ v0_s hc2 hwin hv0_in hwn hv0_norm1
    have h2 := holderRpow_norm_le_bound (-α - 2) v0_s hc2 hv0_in hv0_norm1
    have h3 := hdv0 w hw
    have h4 := hdv10 w hw
    have hA : ‖holderRpow (-α - 2) _ hc2 hwin - holderRpow (-α - 2) v0_s hc2 hv0_in‖ *
        ‖v0'_s + timeIntL ht one_half_le_one (dx2L w)‖ ≤ La2 * (24 * R * τ) * Mv1' :=
      mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h3 hLa2)) hw1n (norm_nonneg _)
        (by positivity)
    have hB : ‖holderRpow (-α - 2) v0_s hc2 hv0_in‖ *
        ‖(v0'_s + timeIntL ht one_half_le_one (dx2L w)) - v0'_s‖ ≤ Na2 * (R * τ) :=
      mul_le_mul h2 h4 (norm_nonneg _) hNa2
    have hstep : ‖holderRpow (-α - 2) _ hc2 hwin * (v0'_s + timeIntL ht one_half_le_one (dx2L w)) -
        holderRpow (-α - 2) v0_s hc2 hv0_in * v0'_s‖ ≤
        (La2 * (24 * R) * Mv1' + Na2 * R) * τ := by linarith
    calc γ * (α + 1) * ‖holderRpow (-α - 2) _ hc2 hwin *
          (v0'_s + timeIntL ht one_half_le_one (dx2L w)) -
        holderRpow (-α - 2) v0_s hc2 hv0_in * v0'_s‖
        ≤ γ * (α + 1) * ((La2 * (24 * R) * Mv1' + Na2 * R) * τ) := by gcongr
      _ = C_bdev * τ := by dsimp only [C_bdev]; ring
  have hb_dev : ‖b - b₀‖ ≤ C_bdev * τ := hb_dev_gen u hu hv_in hv_norm hv1_norm
  have hb'_dev : ‖b' - b₀‖ ≤ C_bdev * τ := hb_dev_gen u' hu' hv'_in hv'_norm hv1'_norm
  have hb_lip : ‖b - b'‖ ≤ C_blip * τ * ‖u - u'‖ := by
    rw [show b - b' = -(γ * (α + 1)) • (holderRpow (-α - 2) v hc2 hv_in * v₁ -
        holderRpow (-α - 2) v' hc2 hv'_in * v₁') by simp [b, b', smul_sub]]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : 0 ≤ γ * (α + 1))]
    have hmul := norm_sub_mul_le (holderRpow (-α - 2) v hc2 hv_in)
      (holderRpow (-α - 2) v' hc2 hv'_in) v₁ v₁'
    have h1 := holderRpow_sub_le_bound (-α - 2) v v' hc2 hv_in hv'_in hv_norm hv'_norm
    have h2 := holderRpow_norm_le_bound (-α - 2) v' hc2 hv'_in hv'_norm
    have hA : ‖holderRpow (-α - 2) v hc2 hv_in - holderRpow (-α - 2) v' hc2 hv'_in‖ * ‖v₁‖ ≤
        La2 * (24 * τ * ‖u - u'‖) * Mv1' :=
      mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hvv' hLa2)) hv1_norm (norm_nonneg _)
        (by positivity)
    have hB : ‖holderRpow (-α - 2) v' hc2 hv'_in‖ * ‖v₁ - v₁'‖ ≤ Na2 * (τ * ‖u - u'‖) :=
      mul_le_mul h2 hv1v1' (norm_nonneg _) hNa2
    have hstep : ‖holderRpow (-α - 2) v hc2 hv_in * v₁ - holderRpow (-α - 2) v' hc2 hv'_in * v₁'‖ ≤
        (La2 * 24 * Mv1' + Na2) * τ * ‖u - u'‖ := by linarith
    calc γ * (α + 1) * ‖holderRpow (-α - 2) v hc2 hv_in * v₁ -
          holderRpow (-α - 2) v' hc2 hv'_in * v₁'‖
        ≤ γ * (α + 1) * ((La2 * 24 * Mv1' + Na2) * τ * ‖u - u'‖) := by gcongr
      _ = C_blip * τ * ‖u - u'‖ := by dsimp only [C_blip]; ring
  have hf_dev : ‖f - f₀‖ ≤ C_fdev * τ := by
    rw [show f - f₀ = γ • (holderRpow (-γ - 1) v hc2 hv_in * v₁ -
        holderRpow (-γ - 1) v0_s hc2 hv0_in * v0'_s) by simp [f, f₀, smul_sub]]
    rw [norm_smul, Real.norm_of_nonneg hγ.le]
    have hmul := norm_sub_mul_le (holderRpow (-γ - 1) v hc2 hv_in)
      (holderRpow (-γ - 1) v0_s hc2 hv0_in) v₁ v0'_s
    have h1 := holderRpow_sub_le_bound (-γ - 1) v v0_s hc2 hv_in hv0_in hv_norm hv0_norm1
    have h2 := holderRpow_norm_le_bound (-γ - 1) v0_s hc2 hv0_in hv0_norm1
    have h3 := hdv0 u hu
    have h4 := hdv10 u hu
    have hA : ‖holderRpow (-γ - 1) v hc2 hv_in - holderRpow (-γ - 1) v0_s hc2 hv0_in‖ * ‖v₁‖ ≤
        Lg1 * (24 * R * τ) * Mv1' :=
      mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h3 hLg1)) hv1_norm (norm_nonneg _)
        (by positivity)
    have hB : ‖holderRpow (-γ - 1) v0_s hc2 hv0_in‖ * ‖v₁ - v0'_s‖ ≤ Ng1 * (R * τ) :=
      mul_le_mul h2 h4 (norm_nonneg _) hNg1
    have hstep : ‖holderRpow (-γ - 1) v hc2 hv_in * v₁ -
        holderRpow (-γ - 1) v0_s hc2 hv0_in * v0'_s‖ ≤ (Lg1 * (24 * R) * Mv1' + Ng1 * R) * τ := by
      linarith
    calc γ * ‖holderRpow (-γ - 1) v hc2 hv_in * v₁ - holderRpow (-γ - 1) v0_s hc2 hv0_in * v0'_s‖
        ≤ γ * ((Lg1 * (24 * R) * Mv1' + Ng1 * R) * τ) := by gcongr
      _ = C_fdev * τ := by dsimp only [C_fdev]; ring
  have hf_lip : ‖f - f'‖ ≤ C_flip * τ * ‖u - u'‖ := by
    rw [show f - f' = γ • (holderRpow (-γ - 1) v hc2 hv_in * v₁ -
        holderRpow (-γ - 1) v' hc2 hv'_in * v₁') by simp [f, f', smul_sub]]
    rw [norm_smul, Real.norm_of_nonneg hγ.le]
    have hmul := norm_sub_mul_le (holderRpow (-γ - 1) v hc2 hv_in)
      (holderRpow (-γ - 1) v' hc2 hv'_in) v₁ v₁'
    have h1 := holderRpow_sub_le_bound (-γ - 1) v v' hc2 hv_in hv'_in hv_norm hv'_norm
    have h2 := holderRpow_norm_le_bound (-γ - 1) v' hc2 hv'_in hv'_norm
    have hA : ‖holderRpow (-γ - 1) v hc2 hv_in - holderRpow (-γ - 1) v' hc2 hv'_in‖ * ‖v₁‖ ≤
        Lg1 * (24 * τ * ‖u - u'‖) * Mv1' :=
      mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hvv' hLg1)) hv1_norm (norm_nonneg _)
        (by positivity)
    have hB : ‖holderRpow (-γ - 1) v' hc2 hv'_in‖ * ‖v₁ - v₁'‖ ≤ Ng1 * (τ * ‖u - u'‖) :=
      mul_le_mul h2 hv1v1' (norm_nonneg _) hNg1
    have hstep : ‖holderRpow (-γ - 1) v hc2 hv_in * v₁ - holderRpow (-γ - 1) v' hc2 hv'_in * v₁'‖ ≤
        (Lg1 * 24 * Mv1' + Ng1) * τ * ‖u - u'‖ := by linarith
    calc γ * ‖holderRpow (-γ - 1) v hc2 hv_in * v₁ - holderRpow (-γ - 1) v' hc2 hv'_in * v₁'‖
        ≤ γ * ((Lg1 * 24 * Mv1' + Ng1) * τ * ‖u - u'‖) := by gcongr
      _ = C_flip * τ * ‖u - u'‖ := by dsimp only [C_flip]; ring
  refine ⟨hv_norm, ?_, ?_⟩
  · have hsub : frozenRhs γ α c2 C2 hc2 a₀ b₀ v v₁ hv_in u - f₀ =
        (a - a₀) * dx2L u + (b - b₀) * dx1L one_half_le_one u + (f - f₀) := by
      change ((a - a₀) * dx2L u + (b - b₀) * dx1L one_half_le_one u + f) - f₀ = _
      abel
    rw [hsub]
    have h1 := (norm_mul_le (a - a₀) (dx2L u)).trans
      (mul_le_mul ha_dev ((norm_dx2L_le u).trans hu) (norm_nonneg _) (by positivity))
    have hdx1_u : ‖dx1L one_half_le_one u‖ ≤ 24 * R :=
      (norm_dx1L_le one_half_le_one u).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
    have h2 := (norm_mul_le (b - b₀) (dx1L one_half_le_one u)).trans
      (mul_le_mul hb_dev hdx1_u (norm_nonneg _) (by positivity))
    have htri : ‖(a - a₀) * dx2L u + (b - b₀) * dx1L one_half_le_one u + (f - f₀)‖ ≤
        ‖(a - a₀) * dx2L u‖ + ‖(b - b₀) * dx1L one_half_le_one u‖ + ‖f - f₀‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc ‖(a - a₀) * dx2L u + (b - b₀) * dx1L one_half_le_one u + (f - f₀)‖
        ≤ ‖(a - a₀) * dx2L u‖ + ‖(b - b₀) * dx1L one_half_le_one u‖ + ‖f - f₀‖ := htri
      _ ≤ γ * La1 * (24 * R) * τ * R + C_bdev * τ * (24 * R) + C_fdev * τ := by linarith
      _ = K_dev * τ := by dsimp only [K_dev]; ring
  · have hsub : frozenRhs γ α c2 C2 hc2 a₀ b₀ v v₁ hv_in u -
          frozenRhs γ α c2 C2 hc2 a₀ b₀ v' v₁' hv'_in u' =
        ((a - a₀) * dx2L u - (a' - a₀) * dx2L u') +
        ((b - b₀) * dx1L one_half_le_one u - (b' - b₀) * dx1L one_half_le_one u') + (f - f') := by
      change ((a - a₀) * dx2L u + (b - b₀) * dx1L one_half_le_one u + f) -
        ((a' - a₀) * dx2L u' + (b' - b₀) * dx1L one_half_le_one u' + f') = _
      abel
    rw [hsub]
    have hA : ‖(a - a₀) * dx2L u - (a' - a₀) * dx2L u'‖ ≤
        (γ * La1 * 24 * R + γ * La1 * (24 * R)) * τ * ‖u - u'‖ := by
      have hm := norm_sub_mul_le (a - a₀) (a' - a₀) (dx2L u) (dx2L u')
      rw [sub_sub_sub_cancel_right, ← map_sub] at hm
      have h1 : ‖a - a'‖ * ‖dx2L u‖ ≤ (γ * La1 * 24 * τ * ‖u - u'‖) * R :=
        mul_le_mul ha_lip ((norm_dx2L_le u).trans hu) (norm_nonneg _) (by positivity)
      have h2 : ‖a' - a₀‖ * ‖dx2L (u - u')‖ ≤ (γ * La1 * (24 * R) * τ) * ‖u - u'‖ :=
        mul_le_mul ha'_dev (norm_dx2L_le (u - u')) (norm_nonneg _) (by positivity)
      linarith
    have hB : ‖(b - b₀) * dx1L one_half_le_one u - (b' - b₀) * dx1L one_half_le_one u'‖ ≤
        (C_blip * (24 * R) + C_bdev * 24) * τ * ‖u - u'‖ := by
      have hm := norm_sub_mul_le (b - b₀) (b' - b₀) (dx1L one_half_le_one u)
        (dx1L one_half_le_one u')
      rw [sub_sub_sub_cancel_right, ← map_sub] at hm
      have hdx1_u : ‖dx1L one_half_le_one u‖ ≤ 24 * R :=
        (norm_dx1L_le one_half_le_one u).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
      have h1 : ‖b - b'‖ * ‖dx1L one_half_le_one u‖ ≤ (C_blip * τ * ‖u - u'‖) * (24 * R) :=
        mul_le_mul hb_lip hdx1_u (norm_nonneg _) (by positivity)
      have h2 : ‖b' - b₀‖ * ‖dx1L one_half_le_one (u - u')‖ ≤
          (C_bdev * τ) * (24 * ‖u - u'‖) :=
        mul_le_mul hb'_dev (norm_dx1L_le one_half_le_one (u - u')) (norm_nonneg _) (by positivity)
      linarith
    have htri : ‖((a - a₀) * dx2L u - (a' - a₀) * dx2L u') +
          ((b - b₀) * dx1L one_half_le_one u - (b' - b₀) * dx1L one_half_le_one u') + (f - f')‖ ≤
        ‖(a - a₀) * dx2L u - (a' - a₀) * dx2L u'‖ +
          ‖(b - b₀) * dx1L one_half_le_one u - (b' - b₀) * dx1L one_half_le_one u'‖ + ‖f - f'‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc ‖((a - a₀) * dx2L u - (a' - a₀) * dx2L u') +
          ((b - b₀) * dx1L one_half_le_one u - (b' - b₀) * dx1L one_half_le_one u') + (f - f')‖
        ≤ _ := htri
      _ ≤ (γ * La1 * 24 * R + γ * La1 * (24 * R)) * τ * ‖u - u'‖ +
          (C_blip * (24 * R) + C_bdev * 24) * τ * ‖u - u'‖ + C_flip * τ * ‖u - u'‖ := by linarith
      _ = K_lip * τ * ‖u - u'‖ := by dsimp only [K_lip]; ring

/-- **Uniform local parabolic well-posedness**: for `γ > 0`, `α > 0`, and initial bounds
`(c_low, C_high, M_v, M_u)`, there exist a uniform step size `δ ∈ (0, 1]` and ball radius `R > 0`
such that for any `t₀ < t₁` with `t₁ - t₀ ≤ δ` and any initial pair `(v₀, u₀)` satisfying those
bounds, the 1D Lagrangian compressible Navier–Stokes system admits a `ParabolicC2HolderSpace (1/2)`
solution `(u, v, v₁)` on `[t₀, t₁]`, together with linear contraction bounds at exponents `1/2`
and `1/4` for the all-order spatial regularity bootstrap. -/
theorem exists_local_parabolic_solution
    {γ α c_low C_high M_v M_u : ℝ}
    (hγ : 0 < γ) (hα : 0 < α)
    (hc : 0 < c_low) (hcC : c_low ≤ C_high)
    (hMv : 0 ≤ M_v) (hMu : 0 ≤ M_u) :
    ∃ δ > 0, δ ≤ 1 ∧
      ∃ R > 0,
        ∀ (t₀ : ℝ) (v₀ u₀ : ℝ → ℝ),
          ContDiff ℝ 2 v₀ → ContDiff ℝ 3 u₀ →
          (∀ x, c_low ≤ v₀ x ∧ v₀ x ≤ C_high) →
          (∀ i ≤ 2, ∀ x, |iteratedDeriv i v₀ x| ≤ M_v) →
          (∀ i ≤ 3, ∀ x, |iteratedDeriv i u₀ x| ≤ M_u) →
          ∀ {t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ δ →
            ∃ (u : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht)
              (v v₁ : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ)
              (hv_bd : ∀ p, c_low / 2 ≤ v p ∧ v p ≤ 2 * C_high),
              ‖u‖ ≤ R ∧
              (∀ x, u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩ x = u₀ (coord1 x)) ∧
              (∀ p, v p = v₀ (coord1 (p : ParabolicSpaceTime E1).space) +
                timeIntL ht one_half_le_one (dx1L one_half_le_one u) p) ∧
              (∀ p, v₁ p = deriv v₀ (coord1 (p : ParabolicSpaceTime E1).space) +
                timeIntL ht one_half_le_one (dx2L u) p) ∧
              HasSpatialDeriv v v₁ ∧
              (let a := γ • holderRpow (-α - 1) v (half_pos hc) hv_bd
               let d₀ := γ • holderRpow (-γ - 1) v (half_pos hc) hv_bd -
                 (γ * (α + 1)) • (holderRpow (-α - 2) v (half_pos hc) hv_bd *
                   dx1L one_half_le_one u)
               euclideanParabolicOperatorL one_half_le_one (fun _ _ ↦ a) 0 0 u = d₀ * v₁ ∧
               (∃ C_half > 0,
                 (∀ (ha_low : ∀ p (ξ : E1),
                   γ * (2 * C_high) ^ (-α - 1) * ‖ξ‖ ^ 2 ≤
                     (Matrix.of fun (_ _ : Fin 1) ↦ a p).toQuadraticForm' ξ),
                  ∀ f g, ‖(euclideanCauchyDataCLE ht one_half_pos one_half_lt_one
                    (fun _ _ ↦ a) 0 0
                    (mul_pos hγ (Real.rpow_pos_of_pos (mul_pos two_pos (hc.trans_le hcC)) _))
                    ha_low).symm (f, g)‖ ≤ C_half * (‖f‖ + ‖g‖)) ∧
                 C_half * ‖d₀‖ * ((t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)) ≤ 1 / 2) ∧
               (∃ C_qtr > 0,
                 (∀ (ha_low : ∀ p (ξ : E1),
                   γ * (2 * C_high) ^ (-α - 1) * ‖ξ‖ ^ 2 ≤
                     (Matrix.of fun (_ _ : Fin 1) ↦
                       holderLowerL one_quarter_le_one_half a p).toQuadraticForm' ξ),
                  ∀ f g, ‖(euclideanCauchyDataCLE ht one_quarter_pos one_quarter_lt_one
                    (fun _ _ ↦ holderLowerL one_quarter_le_one_half a) 0 0
                    (mul_pos hγ (Real.rpow_pos_of_pos (mul_pos two_pos (hc.trans_le hcC)) _))
                    ha_low).symm (f, g)‖ ≤ C_qtr * (‖f‖ + ‖g‖)) ∧
                 C_qtr * ‖holderLowerL one_quarter_le_one_half d₀‖ *
                   ((t₁ - t₀) + (t₁ - t₀) ^ (7 / 8 : ℝ)) ≤ 1 / 2)) := by
  let c2 := c_low / 2
  let C2 := 2 * C_high
  let Mv1 := 3 * M_v + c2
  have hc2 : 0 < c2 := half_pos hc
  have hC2 : 0 < C2 := mul_pos two_pos (hc.trans_le hcC)
  have hMv1 : 0 ≤ Mv1 := by positivity
  have hlam : 0 < γ * (2 * C_high) ^ (-α - 1) :=
    mul_pos hγ (Real.rpow_pos_of_pos (mul_pos two_pos (hc.trans_le hcC)) _)
  let Ma := γ * rpow_norm_bound (-α - 1) c2 C2 Mv1
  let Mb0 := (γ * (α + 1)) * rpow_norm_bound (-α - 2) c2 C2 Mv1 * (3 * M_v)
  let Mf0 := γ * rpow_norm_bound (-γ - 1) c2 C2 Mv1 * (3 * M_v)
  let M_coeff := max Ma Mb0
  have hMa : 0 ≤ Ma := mul_nonneg hγ.le (rpow_norm_bound_nonneg hc2 hMv1)
  have hMb0 : 0 ≤ Mb0 :=
    mul_nonneg (mul_nonneg (by positivity) (rpow_norm_bound_nonneg hc2 hMv1)) (by positivity)
  have hMf0 : 0 ≤ Mf0 :=
    mul_nonneg (mul_nonneg hγ.le (rpow_norm_bound_nonneg hc2 hMv1)) (by positivity)
  have hM_coeff : 0 ≤ M_coeff := hMa.trans (le_max_left _ _)
  obtain ⟨C_par, hCpar_pos, hCpar⟩ :=
    exists_norm_euclideanCauchyDataCLE_symm_le_of_norm_le (ι := Fin 1)
      one_half_pos one_half_lt_one hlam hM_coeff zero_le_one
  let R := C_par * (Mf0 + 1 + 5 * M_u) + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨K_dev, hK_dev, K_lip, hK_lip, hfr⟩ :=
    frozen_rhs_estimates hγ hα hc hcC hMv hR_pos.le
  obtain ⟨C_half, hChalf_pos, hChalf⟩ :=
    exists_norm_euclideanCauchyDataCLE_symm_le_of_norm_le (ι := Fin 1)
      one_half_pos one_half_lt_one hlam hMa zero_le_one
  obtain ⟨C_qtr, hCqtr_pos, hCqtr⟩ :=
    exists_norm_euclideanCauchyDataCLE_symm_le_of_norm_le (ι := Fin 1)
      one_quarter_pos one_quarter_lt_one hlam (by positivity : 0 ≤ 3 * Ma) zero_le_one
  let Md0 := γ * rpow_norm_bound (-γ - 1) c2 C2 Mv1 +
    (γ * (α + 1)) * rpow_norm_bound (-α - 2) c2 C2 Mv1 * (24 * R)
  have hMd0 : 0 ≤ Md0 := add_nonneg
    (mul_nonneg hγ.le (rpow_norm_bound_nonneg hc2 hMv1))
    (mul_nonneg (mul_nonneg (by positivity) (rpow_norm_bound_nonneg hc2 hMv1)) (by positivity))
  let ε₁ := min (min 1 (c2 / (24 * R + 1)))
    (min (1 / (K_dev + 1)) (min (1 / (2 * C_par * K_lip + 1)) (1 / (2 * C_half * Md0 + 1))))
  have hε₁ : 0 < ε₁ := by
    refine lt_min (lt_min zero_lt_one (div_pos hc2 (by positivity)))
      (lt_min (div_pos zero_lt_one (by positivity))
        (lt_min (div_pos zero_lt_one (by positivity)) (div_pos zero_lt_one (by positivity))))
  let ε₂ := 1 / (6 * C_qtr * Md0 + 1)
  have hε₂ : 0 < ε₂ := div_pos zero_lt_one (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁1, hδ₁⟩ :=
    exists_delta_tau_le (q := (3 / 4 : ℝ)) (by norm_num) (by norm_num) hε₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂1, hδ₂⟩ :=
    exists_delta_tau_le (q := (7 / 8 : ℝ)) (by norm_num) (by norm_num) hε₂
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans hδ₁1
  refine ⟨δ, hδ_pos, hδ1, R, hR_pos,
    fun t₀ v₀ u₀ hv₀ hu₀ hv₀_bd hv₀_M hu₀_M {t₁} ht htδ ↦ ?_⟩
  have hlen_pos : 0 < t₁ - t₀ := sub_pos.2 ht
  have hlen1 : t₁ - t₀ ≤ 1 := htδ.trans hδ1
  let τ := (t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)
  let τq := (t₁ - t₀) + (t₁ - t₀) ^ (7 / 8 : ℝ)
  have hτ_le : τ ≤ ε₁ := hδ₁ (t₁ - t₀) hlen_pos (htδ.trans (min_le_left _ _))
  have hτq_le : τq ≤ ε₂ := hδ₂ (t₁ - t₀) hlen_pos (htδ.trans (min_le_right _ _))
  have hτnn : 0 ≤ τ := add_nonneg hlen_pos.le (by positivity)
  have hτ1 : τ ≤ 1 := hτ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτc : τ * (24 * R) ≤ c2 := by
    have h1 : τ ≤ c2 / (24 * R + 1) := hτ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : τ * (24 * R + 1) ≤ c2 := (le_div_iff₀ (by positivity)).1 h1
    exact (mul_le_mul_of_nonneg_left (by linarith) hτnn).trans h2
  let v0_s : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ :=
    slabLiftL (holderSpaceOfBoundedC1 one_half_le_one v₀ (hv₀.of_le (by norm_num)) hMv hMv
      (fun x ↦ by simpa [iteratedDeriv_zero] using hv₀_M 0 (by norm_num) x)
      (fun x ↦ by simpa [iteratedDeriv_one] using hv₀_M 1 (by norm_num) x))
  let v0'_s : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ :=
    slabLiftL (holderSpaceOfBoundedC1 one_half_le_one (deriv v₀) hv₀.deriv' hMv hMv
      (fun x ↦ by simpa [iteratedDeriv_one] using hv₀_M 1 (by norm_num) x)
      (fun x ↦ by
        have h2 := hv₀_M 2 le_rfl x
        rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
        exact h2))
  let u0_ck : CkHolderSpace 2 (1 / 2) E1 ℝ :=
    ckHolder2OfBoundedC3 one_half_le_one u₀ hu₀ hMu hu₀_M
  have hv0_bd_s : ∀ p, c_low ≤ v0_s p ∧ v0_s p ≤ C_high := fun p ↦ by
    simpa [v0_s, slabLiftL_apply, holderSpaceOfBoundedC1_apply] using
      hv₀_bd (coord1 (p : ParabolicSpaceTime E1).space)
  have hv0_in : ∀ p, c2 ≤ v0_s p ∧ v0_s p ≤ C2 := fun p ↦ by
    have hb := hv0_bd_s p
    dsimp only [c2, C2]
    exact ⟨by linarith, by linarith⟩
  have hv0_norm3 : ‖v0_s‖ ≤ 3 * M_v :=
    (norm_slabLiftL_le _).trans
      (norm_holderSpaceOfBoundedC1_le_three one_half_le_one _ _ hMv _ _)
  have hv0_norm : ‖v0_s‖ ≤ Mv1 := by
    dsimp only [Mv1, c2]; linarith
  have hv0'_norm : ‖v0'_s‖ ≤ 3 * M_v :=
    (norm_slabLiftL_le _).trans
      (norm_holderSpaceOfBoundedC1_le_three one_half_le_one _ _ hMv _ _)
  let a₀ := γ • holderRpow (-α - 1) v0_s hc2 hv0_in
  let b₀ := -(γ * (α + 1)) • (holderRpow (-α - 2) v0_s hc2 hv0_in * v0'_s)
  let f₀ := γ • (holderRpow (-γ - 1) v0_s hc2 hv0_in * v0'_s)
  have ha₀_low : ∀ p (ξ : E1),
      γ * (2 * C_high) ^ (-α - 1) * ‖ξ‖ ^ 2 ≤
        (Matrix.of fun (_ _ : Fin 1) ↦ a₀ p).toQuadraticForm' ξ :=
    uniformlyElliptic_oneD fun p ↦ by
      simp only [a₀, HolderSpace.smul_apply, smul_eq_mul, holderRpow_apply]
      exact coeff_lower_bound hγ hα hc2 (hv0_in p)
  have ha₀_norm : ‖a₀‖ ≤ M_coeff := by
    have h1 : ‖a₀‖ ≤ Ma := by
      rw [norm_smul, Real.norm_of_nonneg hγ.le]
      exact mul_le_mul_of_nonneg_left
        (holderRpow_norm_le_bound (-α - 1) v0_s hc2 hv0_in hv0_norm) hγ.le
    exact h1.trans (le_max_left _ _)
  have hb₀_norm : ‖b₀‖ ≤ M_coeff := by
    have h1 : ‖b₀‖ ≤ Mb0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : 0 ≤ γ * (α + 1))]
      have hmul := (norm_mul_le _ _).trans
        (mul_le_mul (holderRpow_norm_le_bound (-α - 2) v0_s hc2 hv0_in hv0_norm) hv0'_norm
          (norm_nonneg _) (rpow_norm_bound_nonneg hc2 hMv1))
      calc γ * (α + 1) * ‖holderRpow (-α - 2) v0_s hc2 hv0_in * v0'_s‖
          ≤ γ * (α + 1) * (rpow_norm_bound (-α - 2) c2 C2 Mv1 * (3 * M_v)) := by gcongr
        _ = Mb0 := by dsimp only [Mb0]; ring
    exact h1.trans (le_max_right _ _)
  have hf₀_norm : ‖f₀‖ ≤ Mf0 := by
    rw [norm_smul, Real.norm_of_nonneg hγ.le]
    have hmul := (norm_mul_le _ _).trans
      (mul_le_mul (holderRpow_norm_le_bound (-γ - 1) v0_s hc2 hv0_in hv0_norm) hv0'_norm
        (norm_nonneg _) (rpow_norm_bound_nonneg hc2 hMv1))
    calc γ * ‖holderRpow (-γ - 1) v0_s hc2 hv0_in * v0'_s‖
        ≤ γ * (rpow_norm_bound (-γ - 1) c2 C2 Mv1 * (3 * M_v)) := by gcongr
      _ = Mf0 := by dsimp only [Mf0]; ring
  let Φ₀ := euclideanCauchyDataCLE ht one_half_pos one_half_lt_one
    (fun _ _ ↦ a₀) (fun _ ↦ b₀) 0 hlam ha₀_low
  have hΦ₀ : ∀ f g, ‖Φ₀.symm (f, g)‖ ≤ C_par * (‖f‖ + ‖g‖) := fun f g ↦ by
    dsimp only [Φ₀]
    exact (hCpar ht hlen1 (fun _ _ ↦ a₀) (fun _ ↦ b₀) 0 ha₀_low
      (fun _ _ ↦ ha₀_norm) (fun _ ↦ hb₀_norm) (by simpa using hM_coeff)).1 f g
  have hKdev_tau : K_dev * τ ≤ 1 := by
    have h1 : τ ≤ 1 / (K_dev + 1) :=
      hτ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : τ * (K_dev + 1) ≤ 1 := (le_div_iff₀ (by positivity : 0 < K_dev + 1)).1 h1
    rw [mul_comm K_dev τ]
    exact (mul_le_mul_of_nonneg_left (by linarith) hτnn).trans h2
  have hKlip_tau : C_par * (K_lip * τ) ≤ 1 / 2 := by
    have h1 : τ ≤ 1 / (2 * C_par * K_lip + 1) :=
      hτ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : τ * (2 * C_par * K_lip + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 2 * C_par * K_lip + 1)).1 h1
    have h3 : 2 * (C_par * (K_lip * τ)) ≤ τ * (2 * C_par * K_lip + 1) := by
      calc 2 * (C_par * (K_lip * τ)) = τ * (2 * C_par * K_lip) := by ring
        _ ≤ τ * (2 * C_par * K_lip + 1) := mul_le_mul_of_nonneg_left (by linarith) hτnn
    linarith
  let B := Metric.closedBall (0 : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht) R
  have hball_norm : ∀ x : B, ‖x.1‖ ≤ R := fun x ↦ mem_closedBall_zero_iff_norm_le.1 x.2
  have hfr_ball := fun (x y : B) ↦
    hfr ht hτ1 hτc v0_s v0'_s hv0_bd_s hv0_in hv0_norm3 hv0'_norm
      x.1 y.1 (hball_norm x) (hball_norm y)
  have hv_box_ball : ∀ x : B, ∀ p,
      c2 ≤ (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one x.1)) p ∧
      (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one x.1)) p ≤ C2 :=
    fun x ↦ (hfr_ball x x).1
  let rhsOf : B → HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ := fun x ↦
    frozenRhs γ α c2 C2 hc2 a₀ b₀
      (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one x.1))
      (v0'_s + timeIntL ht one_half_le_one (dx2L x.1)) (hv_box_ball x) x.1
  let T : B → B := fun x ↦
    ⟨Φ₀.symm (rhsOf x, u0_ck), mem_closedBall_zero_iff_norm_le.2 <| by
      have hdev : ‖rhsOf x - f₀‖ ≤ 1 :=
        ((hfr_ball x x).2.2 (hv_box_ball x) (hv_box_ball x)).2.1.trans hKdev_tau
      have hrhs_norm : ‖rhsOf x‖ ≤ Mf0 + 1 := by
        have := norm_add_le (rhsOf x - f₀) f₀
        rw [sub_add_cancel] at this
        linarith
      have hu0_norm : ‖u0_ck‖ ≤ 5 * M_u := norm_ckHolder2OfBoundedC3_le _ _ _ hMu _
      have hT_le := hΦ₀ (rhsOf x) u0_ck
      calc ‖Φ₀.symm (rhsOf x, u0_ck)‖ ≤ C_par * (‖rhsOf x‖ + ‖u0_ck‖) := hT_le
        _ ≤ C_par * (Mf0 + 1 + 5 * M_u) :=
            mul_le_mul_of_nonneg_left (by linarith) hCpar_pos.le
        _ ≤ R := by dsimp only [R]; linarith⟩
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm_of_nacg, dist_eq_norm_of_nacg]
    have hsub : (T x).1 - (T y).1 = Φ₀.symm (rhsOf x - rhsOf y, 0) := by
      dsimp only [T]
      rw [← map_sub]
      simp [Prod.mk_sub_mk]
    rw [hsub]
    have hΦsub := hΦ₀ (rhsOf x - rhsOf y) 0
    rw [norm_zero, add_zero] at hΦsub
    have hlip_rhs : ‖rhsOf x - rhsOf y‖ ≤ K_lip * τ * ‖x.1 - y.1‖ :=
      ((hfr_ball x y).2.2 (hv_box_ball x) (hv_box_ball y)).2.2
    refine hΦsub.trans ?_
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    calc C_par * ‖rhsOf x - rhsOf y‖ ≤ C_par * (K_lip * τ * ‖x.1 - y.1‖) :=
          mul_le_mul_of_nonneg_left hlip_rhs hCpar_pos.le
      _ = (C_par * (K_lip * τ)) * ‖x.1 - y.1‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x.1 - y.1‖ :=
          mul_le_mul_of_nonneg_right hKlip_tau (norm_nonneg _)
  obtain ⟨⟨u, hu_mem⟩, hu_fix⟩ := exists_fixedPoint_closedBall hR_pos.le hT_contr
  have hu_norm : ‖u‖ ≤ R := mem_closedBall_zero_iff_norm_le.1 hu_mem
  let u_ball : B := ⟨u, hu_mem⟩
  let v := v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u)
  let v₁ := v0'_s + timeIntL ht one_half_le_one (dx2L u)
  have hv_in : ∀ p, c2 ≤ v p ∧ v p ≤ C2 := hv_box_ball u_ball
  have hv_norm : ‖v‖ ≤ Mv1 := ((hfr_ball u_ball u_ball).2.2 hv_in hv_in).1
  have hfix_eq : Φ₀.symm (rhsOf u_ball, u0_ck) = u := congrArg Subtype.val hu_fix
  have ⟨hpde0, htr0⟩ :=
    (euclideanCauchyDataCLE_symm_eq_iff ht one_half_pos one_half_lt_one
      (fun _ _ ↦ a₀) (fun _ ↦ b₀) 0 hlam ha₀_low (rhsOf u_ball) u0_ck u).1 hfix_eq
  let a := γ • holderRpow (-α - 1) v hc2 hv_in
  let d₀ := γ • holderRpow (-γ - 1) v hc2 hv_in -
    (γ * (α + 1)) • (holderRpow (-α - 2) v hc2 hv_in * dx1L one_half_le_one u)
  have ha_norm : ‖a‖ ≤ Ma := by
    rw [norm_smul, Real.norm_of_nonneg hγ.le]
    exact mul_le_mul_of_nonneg_left (holderRpow_norm_le_bound (-α - 1) v hc2 hv_in hv_norm) hγ.le
  have hd₀_norm : ‖d₀‖ ≤ Md0 := by
    have h1 : ‖γ • holderRpow (-γ - 1) v hc2 hv_in‖ ≤
        γ * rpow_norm_bound (-γ - 1) c2 C2 Mv1 := by
      rw [norm_smul, Real.norm_of_nonneg hγ.le]
      exact mul_le_mul_of_nonneg_left (holderRpow_norm_le_bound (-γ - 1) v hc2 hv_in hv_norm) hγ.le
    have h2 : ‖(γ * (α + 1)) • (holderRpow (-α - 2) v hc2 hv_in * dx1L one_half_le_one u)‖ ≤
        (γ * (α + 1)) * rpow_norm_bound (-α - 2) c2 C2 Mv1 * (24 * R) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ γ * (α + 1))]
      have hm := (norm_mul_le _ _).trans
        (mul_le_mul (holderRpow_norm_le_bound (-α - 2) v hc2 hv_in hv_norm)
          ((norm_dx1L_le one_half_le_one u).trans
            (mul_le_mul_of_nonneg_left hu_norm (by norm_num)))
          (norm_nonneg _) (rpow_norm_bound_nonneg hc2 hMv1))
      calc γ * (α + 1) * ‖holderRpow (-α - 2) v hc2 hv_in * dx1L one_half_le_one u‖
          ≤ γ * (α + 1) * (rpow_norm_bound (-α - 2) c2 C2 Mv1 * (24 * R)) := by gcongr
        _ = _ := by ring
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  refine ⟨u, v, v₁, hv_in, hu_norm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [htr0, ckHolder2OfBoundedC3_apply]
  · intro p; simp [v, v0_s, slabLiftL_apply, holderSpaceOfBoundedC1_apply]
  · intro p; simp [v₁, v0'_s, slabLiftL_apply, holderSpaceOfBoundedC1_apply]
  · refine (HasSpatialDeriv.slabLiftL_of_boundedC2 one_half_le_one v₀ hv₀ hMv hMv hMv
      (fun x ↦ by simpa [iteratedDeriv_zero] using hv₀_M 0 (by norm_num) x)
      (fun x ↦ by simpa [iteratedDeriv_one] using hv₀_M 1 (by norm_num) x)
      (fun x ↦ by
        have h2 := hv₀_M 2 le_rfl x
        rw [iteratedDeriv_succ, iteratedDeriv_one] at h2; exact h2)).add ?_
    exact (HasSpatialDeriv.dx1L one_half_le_one u).timeIntL one_half_le_one
  · exact (frozenRhs_pde_equiv hc2 a₀ b₀ v v₁ hv_in u).1 hpde0
  · refine ⟨C_half, hChalf_pos, ?_, ?_⟩
    · intro ha_low f g
      refine le_trans (le_of_eq ?_)
        ((hChalf ht hlen1 (fun _ _ ↦ γ • holderRpow (-α - 1) v hc2 hv_in) 0 0 ha_low
          (fun _ _ ↦ ha_norm) (fun _ ↦ by simpa using hMa) (by simpa using hMa)).1 f g)
      congr 1
    · have h1 : τ ≤ 1 / (2 * C_half * Md0 + 1) :=
        hτ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * C_half * Md0 + 1)).1 h1
      have h3 : C_half * ‖d₀‖ * τ ≤ C_half * Md0 * τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd₀_norm hChalf_pos.le) hτnn
      linarith
  · refine ⟨C_qtr, hCqtr_pos, ?_, ?_⟩
    · intro ha_low f g
      refine le_trans (le_of_eq ?_)
        ((hCqtr ht hlen1
          (fun _ _ ↦ holderLowerL one_quarter_le_one_half (γ • holderRpow (-α - 1) v hc2 hv_in)) 0 0
          ha_low
          (fun _ _ ↦ ((holderLowerL one_quarter_le_one_half).le_opNorm a).trans
            (mul_le_mul (norm_holderLowerL_le one_quarter_le_one_half) ha_norm (norm_nonneg _)
              (by norm_num)))
          (fun _ ↦ by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hMa)
          (by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hMa)).1 f g)
      congr 1
    · have hdq : ‖holderLowerL one_quarter_le_one_half d₀‖ ≤ 3 * Md0 :=
        ((holderLowerL one_quarter_le_one_half).le_opNorm d₀).trans
          (mul_le_mul (norm_holderLowerL_le one_quarter_le_one_half) hd₀_norm (norm_nonneg _)
            (by norm_num))
      have h2 := (le_div_iff₀ (by positivity : 0 < 6 * C_qtr * Md0 + 1)).1 hτq_le
      have hτqnn : 0 ≤ τq := add_nonneg hlen_pos.le (by positivity)
      have h3 : C_qtr * ‖holderLowerL one_quarter_le_one_half d₀‖ * τq ≤ C_qtr * (3 * Md0) * τq :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdq hCqtr_pos.le) hτqnn
      linarith

/-- **Local uniqueness on short slabs**: any two `ParabolicC2HolderSpace (1/2)` solutions with
norm `≤ R` agreeing with the same initial data `(v₀, u₀)` at `t₀` coincide on `[t₀, t₁]` whenever
`t₁ - t₀` is sufficiently small (depending on `γ, α, c_low, C_high, M_v, R`). -/
theorem eq_of_local_parabolic_solution
    {γ α c_low C_high M_v R : ℝ}
    (hγ : 0 < γ) (hα : 0 < α)
    (hc : 0 < c_low) (hcC : c_low ≤ C_high)
    (hMv : 0 ≤ M_v) (hR : 0 ≤ R) :
    ∃ δ > 0, δ ≤ 1 ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ δ →
        ∀ (v₀ u₀ : ℝ → ℝ),
          ContDiff ℝ 2 v₀ →
          (∀ x, c_low ≤ v₀ x ∧ v₀ x ≤ C_high) →
          (∀ i ≤ 2, ∀ x, |iteratedDeriv i v₀ x| ≤ M_v) →
          ∀ (u₁ u₂ : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht),
            ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
            (∀ x, u₁.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩ x = u₀ (coord1 x)) →
            (∀ x, u₂.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩ x = u₀ (coord1 x)) →
            ∀ (v₁ v₂ w₁ w₂ : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ)
              (hv₁ : ∀ p, c_low / 2 ≤ v₁ p ∧ v₁ p ≤ 2 * C_high)
              (hv₂ : ∀ p, c_low / 2 ≤ v₂ p ∧ v₂ p ≤ 2 * C_high),
              (∀ p, v₁ p = v₀ (coord1 (p : ParabolicSpaceTime E1).space) +
                timeIntL ht one_half_le_one (dx1L one_half_le_one u₁) p) →
              (∀ p, v₂ p = v₀ (coord1 (p : ParabolicSpaceTime E1).space) +
                timeIntL ht one_half_le_one (dx1L one_half_le_one u₂) p) →
              (∀ p, w₁ p = deriv v₀ (coord1 (p : ParabolicSpaceTime E1).space) +
                timeIntL ht one_half_le_one (dx2L u₁) p) →
              (∀ p, w₂ p = deriv v₀ (coord1 (p : ParabolicSpaceTime E1).space) +
                timeIntL ht one_half_le_one (dx2L u₂) p) →
              euclideanParabolicOperatorL one_half_le_one
                  (fun _ _ ↦ γ • holderRpow (-α - 1) v₁ (half_pos hc) hv₁) 0 0 u₁ =
                (γ • holderRpow (-γ - 1) v₁ (half_pos hc) hv₁ -
                  (γ * (α + 1)) • (holderRpow (-α - 2) v₁ (half_pos hc) hv₁ *
                    dx1L one_half_le_one u₁)) * w₁ →
              euclideanParabolicOperatorL one_half_le_one
                  (fun _ _ ↦ γ • holderRpow (-α - 1) v₂ (half_pos hc) hv₂) 0 0 u₂ =
                (γ • holderRpow (-γ - 1) v₂ (half_pos hc) hv₂ -
                  (γ * (α + 1)) • (holderRpow (-α - 2) v₂ (half_pos hc) hv₂ *
                    dx1L one_half_le_one u₂)) * w₂ →
              u₁ = u₂ := by
  let c2 := c_low / 2
  let C2 := 2 * C_high
  let Mv1 := 3 * M_v + c2
  have hc2 : 0 < c2 := half_pos hc
  have hC2 : 0 < C2 := mul_pos two_pos (hc.trans_le hcC)
  have hMv1 : 0 ≤ Mv1 := by positivity
  have hlam : 0 < γ * (2 * C_high) ^ (-α - 1) :=
    mul_pos hγ (Real.rpow_pos_of_pos (mul_pos two_pos (hc.trans_le hcC)) _)
  let Ma := γ * rpow_norm_bound (-α - 1) c2 C2 Mv1
  let Mb0 := (γ * (α + 1)) * rpow_norm_bound (-α - 2) c2 C2 Mv1 * (3 * M_v)
  let M_coeff := max Ma Mb0
  have hMa : 0 ≤ Ma := mul_nonneg hγ.le (rpow_norm_bound_nonneg hc2 hMv1)
  have hMb0 : 0 ≤ Mb0 :=
    mul_nonneg (mul_nonneg (by positivity) (rpow_norm_bound_nonneg hc2 hMv1)) (by positivity)
  have hM_coeff : 0 ≤ M_coeff := hMa.trans (le_max_left _ _)
  obtain ⟨C_par, hCpar_pos, hCpar⟩ :=
    exists_norm_euclideanCauchyDataCLE_symm_le_of_norm_le (ι := Fin 1)
      one_half_pos one_half_lt_one hlam hM_coeff zero_le_one
  obtain ⟨_, _, K_lip, hK_lip, hfr⟩ := frozen_rhs_estimates hγ hα hc hcC hMv hR
  let ε := min (min 1 (c2 / (24 * R + 1))) (1 / (2 * C_par * K_lip + 1))
  have hε : 0 < ε := lt_min (lt_min zero_lt_one (div_pos hc2 (by positivity)))
    (div_pos zero_lt_one (by positivity))
  obtain ⟨δ, hδ_pos, hδ1, hδ⟩ :=
    exists_delta_tau_le (q := (3 / 4 : ℝ)) (by norm_num) (by norm_num) hε
  refine ⟨δ, hδ_pos, hδ1, fun {t₀ t₁} ht htδ v₀ u₀ hv₀ hv₀_bd hv₀_M
    u₁ u₂ hu₁ hu₂ htr₁ htr₂ v₁ v₂ w₁ w₂ hv₁ hv₂ hv₁_eq hv₂_eq hw₁_eq hw₂_eq hpde₁ hpde₂ ↦ ?_⟩
  have hlen_pos : 0 < t₁ - t₀ := sub_pos.2 ht
  have hlen1 : t₁ - t₀ ≤ 1 := htδ.trans hδ1
  let τ := (t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)
  have hτ_le : τ ≤ ε := hδ (t₁ - t₀) hlen_pos htδ
  have hτnn : 0 ≤ τ := add_nonneg hlen_pos.le (by positivity)
  have hτ1 : τ ≤ 1 := hτ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτc : τ * (24 * R) ≤ c2 := by
    have h1 : τ ≤ c2 / (24 * R + 1) := hτ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : τ * (24 * R + 1) ≤ c2 := (le_div_iff₀ (by positivity : 0 < 24 * R + 1)).1 h1
    exact (mul_le_mul_of_nonneg_left (by linarith) hτnn).trans h2
  let v0_s : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ :=
    slabLiftL (holderSpaceOfBoundedC1 one_half_le_one v₀ (hv₀.of_le (by norm_num)) hMv hMv
      (fun x ↦ by simpa [iteratedDeriv_zero] using hv₀_M 0 (by norm_num) x)
      (fun x ↦ by simpa [iteratedDeriv_one] using hv₀_M 1 (by norm_num) x))
  let v0'_s : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ :=
    slabLiftL (holderSpaceOfBoundedC1 one_half_le_one (deriv v₀) hv₀.deriv' hMv hMv
      (fun x ↦ by simpa [iteratedDeriv_one] using hv₀_M 1 (by norm_num) x)
      (fun x ↦ by
        have h2 := hv₀_M 2 le_rfl x
        rw [iteratedDeriv_succ, iteratedDeriv_one] at h2; exact h2))
  have hv0_bd_s : ∀ p, c_low ≤ v0_s p ∧ v0_s p ≤ C_high := fun p ↦ by
    simpa [v0_s, slabLiftL_apply, holderSpaceOfBoundedC1_apply] using
      hv₀_bd (coord1 (p : ParabolicSpaceTime E1).space)
  have hv0_in : ∀ p, c2 ≤ v0_s p ∧ v0_s p ≤ C2 := fun p ↦ by
    have hb := hv0_bd_s p
    dsimp only [c2, C2]
    exact ⟨by linarith, by linarith⟩
  have hv0_norm3 : ‖v0_s‖ ≤ 3 * M_v :=
    (norm_slabLiftL_le _).trans
      (norm_holderSpaceOfBoundedC1_le_three one_half_le_one _ _ hMv _ _)
  have hv0_norm : ‖v0_s‖ ≤ Mv1 := by
    dsimp only [Mv1, c2]; linarith
  have hv0'_norm : ‖v0'_s‖ ≤ 3 * M_v :=
    (norm_slabLiftL_le _).trans
      (norm_holderSpaceOfBoundedC1_le_three one_half_le_one _ _ hMv _ _)
  let a₀ := γ • holderRpow (-α - 1) v0_s hc2 hv0_in
  let b₀ := -(γ * (α + 1)) • (holderRpow (-α - 2) v0_s hc2 hv0_in * v0'_s)
  have ha₀_low : ∀ p (ξ : E1),
      γ * (2 * C_high) ^ (-α - 1) * ‖ξ‖ ^ 2 ≤
        (Matrix.of fun (_ _ : Fin 1) ↦ a₀ p).toQuadraticForm' ξ :=
    uniformlyElliptic_oneD fun p ↦ by
      simp only [a₀, HolderSpace.smul_apply, smul_eq_mul, holderRpow_apply]
      exact coeff_lower_bound hγ hα hc2 (hv0_in p)
  have ha₀_norm : ‖a₀‖ ≤ M_coeff := by
    have h1 : ‖a₀‖ ≤ Ma := by
      rw [norm_smul, Real.norm_of_nonneg hγ.le]
      exact mul_le_mul_of_nonneg_left
        (holderRpow_norm_le_bound (-α - 1) v0_s hc2 hv0_in hv0_norm) hγ.le
    exact h1.trans (le_max_left _ _)
  have hb₀_norm : ‖b₀‖ ≤ M_coeff := by
    have h1 : ‖b₀‖ ≤ Mb0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : 0 ≤ γ * (α + 1))]
      have hmul := (norm_mul_le _ _).trans
        (mul_le_mul (holderRpow_norm_le_bound (-α - 2) v0_s hc2 hv0_in hv0_norm) hv0'_norm
          (norm_nonneg _) (rpow_norm_bound_nonneg hc2 hMv1))
      calc γ * (α + 1) * ‖holderRpow (-α - 2) v0_s hc2 hv0_in * v0'_s‖
          ≤ γ * (α + 1) * (rpow_norm_bound (-α - 2) c2 C2 Mv1 * (3 * M_v)) := by gcongr
        _ = Mb0 := by dsimp only [Mb0]; ring
    exact h1.trans (le_max_right _ _)
  let Φ₀ := euclideanCauchyDataCLE ht one_half_pos one_half_lt_one
    (fun _ _ ↦ a₀) (fun _ ↦ b₀) 0 hlam ha₀_low
  have hΦ₀ : ∀ f g, ‖Φ₀.symm (f, g)‖ ≤ C_par * (‖f‖ + ‖g‖) := fun f g ↦ by
    dsimp only [Φ₀]
    exact (hCpar ht hlen1 (fun _ _ ↦ a₀) (fun _ ↦ b₀) 0 ha₀_low
      (fun _ _ ↦ ha₀_norm) (fun _ ↦ hb₀_norm) (by simpa using hM_coeff)).1 f g
  have hv₁_def : v₁ = v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u₁) :=
    HolderSpace.ext fun p ↦ by simp [hv₁_eq p, v0_s, slabLiftL_apply, holderSpaceOfBoundedC1_apply]
  have hv₂_def : v₂ = v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u₂) :=
    HolderSpace.ext fun p ↦ by simp [hv₂_eq p, v0_s, slabLiftL_apply, holderSpaceOfBoundedC1_apply]
  have hw₁_def : w₁ = v0'_s + timeIntL ht one_half_le_one (dx2L u₁) :=
    HolderSpace.ext fun p ↦ by simp [hw₁_eq p, v0'_s, slabLiftL_apply, holderSpaceOfBoundedC1_apply]
  have hw₂_def : w₂ = v0'_s + timeIntL ht one_half_le_one (dx2L u₂) :=
    HolderSpace.ext fun p ↦ by simp [hw₂_eq p, v0'_s, slabLiftL_apply, holderSpaceOfBoundedC1_apply]
  subst hv₁_def hv₂_def hw₁_def hw₂_def
  let rhs₁ := frozenRhs γ α c2 C2 hc2 a₀ b₀
    (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u₁))
    (v0'_s + timeIntL ht one_half_le_one (dx2L u₁)) hv₁ u₁
  let rhs₂ := frozenRhs γ α c2 C2 hc2 a₀ b₀
    (v0_s + timeIntL ht one_half_le_one (dx1L one_half_le_one u₂))
    (v0'_s + timeIntL ht one_half_le_one (dx2L u₂)) hv₂ u₂
  have hsub_L : euclideanParabolicOperatorL one_half_le_one (fun _ _ ↦ a₀) (fun _ ↦ b₀) 0
      (u₁ - u₂) = rhs₁ - rhs₂ := by
    rw [map_sub, (frozenRhs_pde_equiv hc2 a₀ b₀ _ _ hv₁ u₁).2 hpde₁,
      (frozenRhs_pde_equiv hc2 a₀ b₀ _ _ hv₂ u₂).2 hpde₂]
  have hsub_tr : (u₁ - u₂).spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩ = 0 := by
    rw [spatialTrace_sub, sub_eq_zero]
    ext x
    exact (htr₁ x).trans (htr₂ x).symm
  have hinv : Φ₀.symm (rhs₁ - rhs₂, 0) = u₁ - u₂ :=
    (euclideanCauchyDataCLE_symm_eq_iff ht one_half_pos one_half_lt_one
      (fun _ _ ↦ a₀) (fun _ ↦ b₀) 0 hlam ha₀_low (rhs₁ - rhs₂) 0 (u₁ - u₂)).2 ⟨hsub_L, hsub_tr⟩
  have hest := (hfr ht hτ1 hτc v0_s v0'_s hv0_bd_s hv0_in hv0_norm3 hv0'_norm
    u₁ u₂ hu₁ hu₂).2.2 hv₁ hv₂
  have hklip : C_par * (K_lip * τ) ≤ 1 / 2 := by
    have h1 : τ ≤ 1 / (2 * C_par * K_lip + 1) := hτ_le.trans (min_le_right _ _)
    have h2 : τ * (2 * C_par * K_lip + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 2 * C_par * K_lip + 1)).1 h1
    have h3 : 2 * (C_par * (K_lip * τ)) ≤ τ * (2 * C_par * K_lip + 1) := by
      calc 2 * (C_par * (K_lip * τ)) = τ * (2 * C_par * K_lip) := by ring
        _ ≤ τ * (2 * C_par * K_lip + 1) := mul_le_mul_of_nonneg_left (by linarith) hτnn
    linarith
  have hnorm_le : ‖u₁ - u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
    have h1 := hΦ₀ (rhs₁ - rhs₂) 0
    rw [norm_zero, add_zero] at h1
    calc ‖u₁ - u₂‖ = ‖Φ₀.symm (rhs₁ - rhs₂, 0)‖ := congrArg norm hinv.symm
      _ ≤ C_par * ‖rhs₁ - rhs₂‖ := h1
      _ ≤ C_par * (K_lip * τ * ‖u₁ - u₂‖) := mul_le_mul_of_nonneg_left hest.2.2 hCpar_pos.le
      _ = (C_par * (K_lip * τ)) * ‖u₁ - u₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hklip (norm_nonneg _)
  have hzero : ‖u₁ - u₂‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (parabolic_eq_zero_of_norm_eq_zero hzero)

end LocalContraction

end CompressibleNavierStokes

end
