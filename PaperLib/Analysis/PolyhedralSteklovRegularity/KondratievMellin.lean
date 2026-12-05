module

public import PaperLib.Analysis.MellinTransform.Differential
public import PaperLib.Analysis.MellinTransform.Plancherel

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Kondratiev Weighted Spaces, Sharp Radial Hardy Inequality, and Mellin Pencil Resolvents

Along each vertical line $\mathrm{Re}\,s = \sigma$, `MeasureTheory.mellinPlancherelₗᵢ` identifies
`Lp ℂ 2 (mellinMeasure σ)` isometrically with `Lp ℂ 2 mellinVerticalMeasure` and intertwines
`MeasureTheory.eulerHomogOp` with multiplication by `-s`. This module develops radial
Kondratiev--Euler spaces and corner Mellin pencils, the equivalence between Euler homogeneity norms
and weighted radial derivative norms, the sharp weighted radial Hardy inequality and its critical
obstruction at `α = -1 / 2`, and the Mellin--Plancherel pencil resolvent and two-derivative shift.

## Main declarations

- `MeasureTheory.MemKondratievEuler`, `MeasureTheory.kondratievEulerNormSq`,
  `MeasureTheory.kondratievEulerNorm`, `MeasureTheory.radialCornerPencil`,
  `MeasureTheory.mellinPencilSymbol`, `MeasureTheory.mellinPencilGap`
- `MeasureTheory.eulerHomogOp_identities_of_contDiffOn`, `MeasureTheory.memKondratievEuler_two_iff`,
  `MeasureTheory.one_third_mul_sum_le_kondratievEulerNormSq_two`,
  `MeasureTheory.kondratievEulerNormSq_two_le_three_mul_sum`
- `MeasureTheory.weighted_radial_hardy_interval_of_contDiffAt`,
  `MeasureTheory.weighted_radial_hardy_interval`, `MeasureTheory.weighted_radial_hardy_Ioi`,
  `MeasureTheory.exists_gt_weighted_radial_hardy_critical`,
  `MeasureTheory.not_exists_weighted_radial_hardy_critical`
- `MeasureTheory.norm_sq_mellinPencilSymbol`, `MeasureTheory.sInf_norm_mellinPencilSymbol`,
  `MeasureTheory.exists_elliptic_bound_mellinPencilSymbol_iff`,
  `MeasureTheory.mellinPencilResolventCLM`, `MeasureTheory.norm_mellinPencilResolventCLM_le`,
  `MeasureTheory.mellinPencilResolventCLM_radialCornerPencil`,
  `MeasureTheory.kondratievEulerNormSq_two_le_mellinPencilGap`
- `MeasureTheory.exists_memKondratievEuler_resolvent_ne_zero`,
  `MeasureTheory.not_memKondratievEuler_const_one`, `MeasureTheory.exists_not_memKondratievEuler`
-/

public section

open Filter Set Real Complex
open scoped Topology ContDiff ENNReal

namespace MeasureTheory

/-! ### Kondratiev radial Euler spaces and Mellin pencil symbols (`def:psr-kondratiev-mellin`) -/

section KondratievDefs

/-- Radial Kondratiev--Euler membership predicate $\mathcal{K}_\sigma^m(0, \infty)$: `f : ℝ → ℂ`
satisfies `MemKondratievEuler f σ m` when `eulerHomogOp^[k] f` lies in `Lp ℂ 2 (mellinMeasure σ)`
for every `0 ≤ k ≤ m`. -/
def MemKondratievEuler (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) : Prop :=
  ∀ k ≤ m, MemLp (eulerHomogOp^[k] f) 2 (mellinMeasure σ)

/-- Definitional unfolding of `MemKondratievEuler`. -/
theorem memKondratievEuler_def (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) :
    MemKondratievEuler f σ m ↔ ∀ k ≤ m, MemLp (eulerHomogOp^[k] f) 2 (mellinMeasure σ) := by rfl

/-- Zeroth-order `MemKondratievEuler` membership reduces to `MemLp f 2 (mellinMeasure σ)`. -/
@[simp, grind =] theorem memKondratievEuler_zero_right (f : ℝ → ℂ) (σ : ℝ) :
    MemKondratievEuler f σ 0 ↔ MemLp f 2 (mellinMeasure σ) :=
  ⟨fun h ↦ by simpa using h 0 le_rfl, fun h k hk ↦ by
    obtain rfl := Nat.eq_zero_of_le_zero hk; simpa using h⟩

/-- Recursive step characterization of `MemKondratievEuler` at order `m + 1`. -/
@[simp, grind =] theorem memKondratievEuler_succ (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) :
    MemKondratievEuler f σ (m + 1) ↔
      MemKondratievEuler f σ m ∧ MemLp (eulerHomogOp^[m + 1] f) 2 (mellinMeasure σ) :=
  ⟨fun h ↦ ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (m + 1) le_rfl⟩,
   fun ⟨hm, hs⟩ k hk ↦ (Nat.of_le_succ hk).elim (hm k) fun h ↦ h ▸ hs⟩

/-- Projection to individual Euler iterate `MemLp` bounds from `MemKondratievEuler`. -/
theorem MemKondratievEuler.memLp {f : ℝ → ℂ} {σ : ℝ} {m : ℕ} (hf : MemKondratievEuler f σ m)
    (k : ℕ) (hk : k ≤ m) : MemLp (eulerHomogOp^[k] f) 2 (mellinMeasure σ) := hf k hk

/-- Order monotonicity of `MemKondratievEuler` for `n ≤ m`. -/
theorem MemKondratievEuler.mono {f : ℝ → ℂ} {σ : ℝ} {n m : ℕ} (hf : MemKondratievEuler f σ m)
    (hnm : n ≤ m) : MemKondratievEuler f σ n := fun k hk ↦ hf k (hk.trans hnm)

private lemma eulerHomogOp_iterate_zero_fn (k : ℕ) : eulerHomogOp^[k] (0 : ℝ → ℂ) = 0 :=
  Nat.rec rfl (fun k ih ↦ by rw [eulerHomogOp_iterate_succ, ih, eulerHomogOp_zero]) k

/-- The zero function belongs to `MemKondratievEuler` for every weight `σ` and order `m`. -/
@[simp] theorem memKondratievEuler_zero (σ : ℝ) (m : ℕ) : MemKondratievEuler 0 σ m := fun k _ ↦ by
  rw [eulerHomogOp_iterate_zero_fn]; exact MemLp.zero

/-- Negation closure of `MemKondratievEuler`. -/
theorem MemKondratievEuler.neg {f : ℝ → ℂ} {σ : ℝ} {m : ℕ}
    (hf : MemKondratievEuler f σ m) : MemKondratievEuler (-f) σ m := fun k hk ↦ by
  rw [eulerHomogOp_iterate_neg]; exact (hf k hk).neg

/-- Negation invariance of `MemKondratievEuler`. -/
@[simp] theorem memKondratievEuler_neg (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) :
    MemKondratievEuler (-f) σ m ↔ MemKondratievEuler f σ m :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, MemKondratievEuler.neg⟩

/-- Scalar multiplication closure of `MemKondratievEuler` over normed fields commuting with `ℝ`. -/
theorem MemKondratievEuler.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] {f : ℝ → ℂ} {σ : ℝ} {m : ℕ}
    (hf : MemKondratievEuler f σ m) (c : 𝕜) : MemKondratievEuler (c • f) σ m := fun k hk ↦ by
  rw [eulerHomogOp_iterate_const_smul]; exact (hf k hk).const_smul c

private lemma contDiffOn_eulerHomogOp_iterate {f : ℝ → ℂ} {m k : ℕ} (hk : k ≤ m)
    (hf : ContDiffOn ℝ m f (Ioi 0)) : ContDiffOn ℝ (m - k : ℕ) (eulerHomogOp^[k] f) (Ioi 0) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have hsub : ((m - (k + 1) : ℕ) : ℕ∞ω) + 1 ≤ ((m - k : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : m - (k + 1) + 1 ≤ m - k)
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_def]
    exact contDiffOn_id.smul ((ih (Nat.le_of_succ_le hk)).deriv_of_isOpen isOpen_Ioi hsub)

private lemma differentiableOn_eulerHomogOp_iterate {f : ℝ → ℂ} {m k : ℕ} (hk : k < m)
    (hf : ContDiffOn ℝ m f (Ioi 0)) : DifferentiableOn ℝ (eulerHomogOp^[k] f) (Ioi 0) :=
  (contDiffOn_eulerHomogOp_iterate hk.le hf).differentiableOn
    (by exact_mod_cast (by omega : m - k ≠ 0))

private lemma eqOn_eulerHomogOp_iterate_add {f g : ℝ → ℂ} {m k : ℕ} (hk : k ≤ m)
    (hf : ContDiffOn ℝ m f (Ioi 0)) (hg : ContDiffOn ℝ m g (Ioi 0)) :
    EqOn (eulerHomogOp^[k] (f + g)) (eulerHomogOp^[k] f + eulerHomogOp^[k] g) (Ioi 0) := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    have hlt : k < m := Nat.lt_of_succ_le hk
    have hdf := differentiableOn_eulerHomogOp_iterate hlt hf
    have hdg := differentiableOn_eulerHomogOp_iterate hlt hg
    intro t ht
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_congr_open isOpen_Ioi (ih hlt.le) ht,
      eulerHomogOp_add ((hdf t ht).differentiableAt (isOpen_Ioi.mem_nhds ht))
        ((hdg t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)),
      Pi.add_apply, ← eulerHomogOp_iterate_succ, ← eulerHomogOp_iterate_succ]

/-- Addition closure of `MemKondratievEuler` for `C^m` profiles on `(0, ∞)`. -/
theorem MemKondratievEuler.add {f g : ℝ → ℂ} {σ : ℝ} {m : ℕ} (hf_c : ContDiffOn ℝ m f (Ioi 0))
    (hg_c : ContDiffOn ℝ m g (Ioi 0)) (hf : MemKondratievEuler f σ m)
    (hg : MemKondratievEuler g σ m) : MemKondratievEuler (f + g) σ m := fun k hk ↦
  ((hf k hk).add (hg k hk)).ae_eq <| ae_mellinMeasure_iff.2 <|
    eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun _ ht ↦
      (eqOn_eulerHomogOp_iterate_add hk hf_c hg_c ht).symm

/-- Subtraction closure of `MemKondratievEuler` for `C^m` profiles on `(0, ∞)`. -/
theorem MemKondratievEuler.sub {f g : ℝ → ℂ} {σ : ℝ} {m : ℕ} (hf_c : ContDiffOn ℝ m f (Ioi 0))
    (hg_c : ContDiffOn ℝ m g (Ioi 0)) (hf : MemKondratievEuler f σ m)
    (hg : MemKondratievEuler g σ m) : MemKondratievEuler (f - g) σ m :=
  sub_eq_add_neg f g ▸ hf.add hf_c hg_c.neg hg.neg

/-- Squared radial Kondratiev--Euler norm
`∑ k ∈ Finset.range (m + 1), ∫ t, ‖eulerHomogOp^[k] f t‖ ^ 2 ∂mellinMeasure σ`. -/
noncomputable def kondratievEulerNormSq (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), ∫ t, ‖eulerHomogOp^[k] f t‖ ^ 2 ∂mellinMeasure σ

/-- Definitional formula for `kondratievEulerNormSq`. -/
theorem kondratievEulerNormSq_def (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) : kondratievEulerNormSq f σ m =
      ∑ k ∈ Finset.range (m + 1), ∫ t, ‖eulerHomogOp^[k] f t‖ ^ 2 ∂mellinMeasure σ := by rfl

/-- Zeroth-order squared Kondratiev--Euler norm equals the weighted `L^2` integral of `f`. -/
@[simp, grind =] theorem kondratievEulerNormSq_zero_right (f : ℝ → ℂ) (σ : ℝ) :
    kondratievEulerNormSq f σ 0 = ∫ t, ‖f t‖ ^ 2 ∂mellinMeasure σ := by
  simp [kondratievEulerNormSq_def]

/-- Recursive expansion of `kondratievEulerNormSq` from order `m` to `m + 1`. -/
@[simp, grind =] theorem kondratievEulerNormSq_succ (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) :
    kondratievEulerNormSq f σ (m + 1) =
      kondratievEulerNormSq f σ m + ∫ t, ‖eulerHomogOp^[m + 1] f t‖ ^ 2 ∂mellinMeasure σ := by
  rw [kondratievEulerNormSq_def, kondratievEulerNormSq_def, Finset.sum_range_succ]

/-- The squared Kondratiev--Euler norm of `0` vanishes. -/
@[simp] theorem kondratievEulerNormSq_zero (σ : ℝ) (m : ℕ) : kondratievEulerNormSq 0 σ m = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ by simp [eulerHomogOp_iterate_zero_fn]

/-- Negation invariance of `kondratievEulerNormSq`. -/
@[simp] theorem kondratievEulerNormSq_neg (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) :
    kondratievEulerNormSq (-f) σ m = kondratievEulerNormSq f σ m := by
  simp [kondratievEulerNormSq_def, eulerHomogOp_iterate_neg]

/-- Homogeneous scaling of `kondratievEulerNormSq` under scalar multiplication. -/
theorem kondratievEulerNormSq_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] (c : 𝕜) (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) :
    kondratievEulerNormSq (c • f) σ m = ‖c‖ ^ 2 * kondratievEulerNormSq f σ m := by
  rw [kondratievEulerNormSq_def, kondratievEulerNormSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp_rw [eulerHomogOp_iterate_const_smul, Pi.smul_apply, norm_smul, mul_pow,
      integral_const_mul]

/-- `kondratievEulerNormSq f σ m` is always nonnegative. -/
theorem kondratievEulerNormSq_nonneg (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) :
    0 ≤ kondratievEulerNormSq f σ m :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Explicit power-weighted integral representation of `kondratievEulerNormSq` over `(0, ∞)`. -/
theorem kondratievEulerNormSq_eq_sum_setIntegral (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) :
    kondratievEulerNormSq f σ m = ∑ k ∈ Finset.range (m + 1),
      ∫ t : ℝ in Ioi 0, t ^ (2 * σ - 1) * ‖eulerHomogOp^[k] f t‖ ^ 2 :=
  Finset.sum_congr rfl fun k _ ↦ integral_norm_sq_mellinMeasure σ (eulerHomogOp^[k] f)

/-- Radial Kondratiev--Euler seminorm `√(kondratievEulerNormSq f σ m)`. -/
noncomputable def kondratievEulerNorm (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) : ℝ :=
  √(kondratievEulerNormSq f σ m)

/-- Definitional formula for `kondratievEulerNorm`. -/
theorem kondratievEulerNorm_def (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) :
    kondratievEulerNorm f σ m = √(kondratievEulerNormSq f σ m) := by rfl

/-- Zeroth-order `kondratievEulerNorm` equals the weighted `L^2` norm of `f`. -/
@[simp, grind =] theorem kondratievEulerNorm_zero_right (f : ℝ → ℂ) (σ : ℝ) :
    kondratievEulerNorm f σ 0 = √(∫ t, ‖f t‖ ^ 2 ∂mellinMeasure σ) := by
  rw [kondratievEulerNorm_def, kondratievEulerNormSq_zero_right]

/-- The Kondratiev--Euler norm of `0` vanishes. -/
@[simp] theorem kondratievEulerNorm_zero (σ : ℝ) (m : ℕ) : kondratievEulerNorm 0 σ m = 0 := by
  simp [kondratievEulerNorm_def]

/-- Negation invariance of `kondratievEulerNorm`. -/
@[simp] theorem kondratievEulerNorm_neg (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) :
    kondratievEulerNorm (-f) σ m = kondratievEulerNorm f σ m := by simp [kondratievEulerNorm_def]

/-- `kondratievEulerNorm f σ m` is always nonnegative. -/
theorem kondratievEulerNorm_nonneg (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) : 0 ≤ kondratievEulerNorm f σ m :=
  Real.sqrt_nonneg _

/-- Squaring `kondratievEulerNorm` recovers `kondratievEulerNormSq`. -/
@[simp] theorem sq_kondratievEulerNorm (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) :
    kondratievEulerNorm f σ m ^ 2 = kondratievEulerNormSq f σ m :=
  Real.sq_sqrt (kondratievEulerNormSq_nonneg f σ m)

/-- Homogeneous scaling of `kondratievEulerNorm` under scalar multiplication. -/
theorem kondratievEulerNorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] (c : 𝕜) (f : ℝ → ℂ) (σ : ℝ) (m : ℕ) :
    kondratievEulerNorm (c • f) σ m = ‖c‖ * kondratievEulerNorm f σ m := by
  rw [kondratievEulerNorm_def, kondratievEulerNorm_def, kondratievEulerNormSq_const_smul,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

/-- Radial corner pencil operator `(𝒫_λ f)(t) = (ϑ² f)(t) - λ² • f(t)` at angular mode `lam`. -/
noncomputable def radialCornerPencil (lam : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  eulerHomogOp^[2] f t - (lam ^ 2 : ℝ) • f t

/-- Definitional formula for `radialCornerPencil` as a function. -/
theorem radialCornerPencil_def (lam : ℝ) (f : ℝ → ℂ) :
    radialCornerPencil lam f = eulerHomogOp^[2] f - (lam ^ 2 : ℝ) • f := by rfl

/-- Pointwise evaluation of `radialCornerPencil`. -/
@[simp, grind =] theorem radialCornerPencil_apply (lam : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    radialCornerPencil lam f t = eulerHomogOp^[2] f t - (lam ^ 2 : ℝ) • f t := by rfl

/-- If `MemKondratievEuler f σ 2`, `radialCornerPencil lam f` lies in `Lp ℂ 2 (mellinMeasure σ)`. -/
theorem MemKondratievEuler.memLp_radialCornerPencil {f : ℝ → ℂ} {σ : ℝ}
    (hf : MemKondratievEuler f σ 2) (lam : ℝ) :
    MemLp (radialCornerPencil lam f) 2 (mellinMeasure σ) := by
  rw [radialCornerPencil_def]
  exact (hf.memLp 2 le_rfl).sub ((hf.memLp 0 (by omega)).const_smul (lam ^ 2))

/-- Mellin convergence of `radialCornerPencil lam f` from `f` and `eulerHomogOp^[2] f`. -/
theorem mellinConvergent_radialCornerPencil {f : ℝ → ℂ} {s : ℂ} (lam : ℝ)
    (hf0 : MellinConvergent f s) (hf2 : MellinConvergent (eulerHomogOp^[2] f) s) :
    MellinConvergent (radialCornerPencil lam f) s :=
  (hasMellin_sub hf2 (hf0.const_smul (lam ^ 2))).1

/-- Complex Mellin pencil symbol `p_{σ, λ}(τ) = (σ + i τ)² - λ²` along `Re s = σ`. -/
noncomputable def mellinPencilSymbol (σ lam τ : ℝ) : ℂ :=
  ((σ : ℂ) + (τ : ℂ) * I) ^ 2 - (lam : ℂ) ^ 2

/-- Definitional formula for `mellinPencilSymbol` as a function of `τ`. -/
theorem mellinPencilSymbol_def (σ lam : ℝ) :
    mellinPencilSymbol σ lam = fun τ : ℝ ↦ ((σ : ℂ) + (τ : ℂ) * I) ^ 2 - (lam : ℂ) ^ 2 := by rfl

/-- Pointwise evaluation of `mellinPencilSymbol`. -/
@[simp, grind =] theorem mellinPencilSymbol_apply (σ lam τ : ℝ) :
    mellinPencilSymbol σ lam τ = ((σ : ℂ) + (τ : ℂ) * I) ^ 2 - (lam : ℂ) ^ 2 := by rfl

/-- Quantitative vertical-line ellipticity constant `min ((σ² - λ²)²) (min (σ² + λ²) 1)`. -/
noncomputable def mellinPencilGap (σ lam : ℝ) : ℝ :=
  min ((σ ^ 2 - lam ^ 2) ^ 2) (min (σ ^ 2 + lam ^ 2) 1)

/-- Pointwise evaluation of `mellinPencilGap`. -/
@[simp, grind =] theorem mellinPencilGap_apply (σ lam : ℝ) :
    mellinPencilGap σ lam = min ((σ ^ 2 - lam ^ 2) ^ 2) (min (σ ^ 2 + lam ^ 2) 1) := by rfl

/-- `mellinPencilGap σ lam` is nonnegative for all `σ, lam : ℝ`. -/
theorem mellinPencilGap_nonneg (σ lam : ℝ) : 0 ≤ mellinPencilGap σ lam := by
  rw [mellinPencilGap_apply]; positivity

end KondratievDefs

/-! ### Derivative norms and Euler norms (`lem:psr-kondratiev-euler-bridge`) -/

section KondratievEulerBridge

/-- Derivative of `eulerHomogOp f` on `(0, ∞)` for `f ∈ C²((0, ∞); ℂ)`. -/
theorem hasDerivAt_eulerHomogOp_of_contDiffOn {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) {t : ℝ} (ht : t ∈ Ioi 0) :
    HasDerivAt (eulerHomogOp f) (t • deriv (deriv f) t + deriv f t) t := by
  have hdf_diff : DifferentiableAt ℝ (deriv f) t :=
    ((hf.deriv_of_isOpen isOpen_Ioi (by norm_num)).contDiffAt
      (isOpen_Ioi.mem_nhds ht)).differentiableAt one_ne_zero
  rw [eulerHomogOp_def f]
  convert (hasDerivAt_id t).smul hdf_diff.hasDerivAt using 1
  · ext x; simp
  · simp

/-- Second-order Euler homogeneity expansion `(ϑ² f)(t) = t² • f''(t) + t • f'(t)` on `(0, ∞)`. -/
theorem eulerHomogOp_iterate_two_eq_of_contDiffOn {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) {t : ℝ} (ht : t ∈ Ioi 0) :
    eulerHomogOp^[2] f t = (t ^ 2 : ℝ) • deriv (deriv f) t + t • deriv f t := by
  change eulerHomogOp (eulerHomogOp f) t = _
  rw [eulerHomogOp_apply, (hasDerivAt_eulerHomogOp_of_contDiffOn hf ht).deriv,
    smul_add, smul_smul, sq]

/-- Pointwise recovery `t² • f''(t) = (ϑ² f)(t) - (ϑ f)(t)` on `(0, ∞)` for `f ∈ C²((0, ∞); ℂ)`. -/
theorem sq_smul_deriv_deriv_eq_eulerHomogOp_sub {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {t : ℝ} (ht : t ∈ Ioi 0) :
    (t ^ 2 : ℝ) • deriv (deriv f) t = eulerHomogOp^[2] f t - eulerHomogOp f t := by
  rw [eulerHomogOp_iterate_two_eq_of_contDiffOn hf ht, eulerHomogOp_apply, add_sub_cancel_right]

/-- Combined pointwise Euler--derivative bridge identities on `(0, ∞)` for `f ∈ C²((0, ∞); ℂ)`. -/
theorem eulerHomogOp_identities_of_contDiffOn {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {t : ℝ} (ht : t ∈ Ioi 0) :
    eulerHomogOp f t = t • deriv f t ∧
      eulerHomogOp^[2] f t = (t ^ 2 : ℝ) • deriv (deriv f) t + t • deriv f t ∧
      (t ^ 2 : ℝ) • deriv (deriv f) t = eulerHomogOp^[2] f t - eulerHomogOp f t :=
  ⟨eulerHomogOp_apply f t, eulerHomogOp_iterate_two_eq_of_contDiffOn hf ht,
    sq_smul_deriv_deriv_eq_eulerHomogOp_sub hf ht⟩

/-- **Equivalence of Kondratiev radial derivative membership and Euler homogeneity membership**:
for `f ∈ C²((0, ∞); ℂ)`, `MemKondratievEuler f σ 2` holds iff `t ↦ (t ^ k : ℝ) • deriv^[k] f t`
belongs to `Lp ℂ 2 (mellinMeasure σ)` for `k ∈ {0, 1, 2}`. -/
theorem memKondratievEuler_two_iff {f : ℝ → ℂ} {σ : ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    MemKondratievEuler f σ 2 ↔
      ∀ k ∈ ({0, 1, 2} : Finset ℕ),
        MemLp (fun t : ℝ ↦ (t ^ k : ℝ) • deriv^[k] f t) 2 (mellinMeasure σ) := by
  have hae_two : (eulerHomogOp^[2] f) =ᵐ[mellinMeasure σ]
      (fun t : ℝ ↦ (t ^ 2 : ℝ) • deriv^[2] f t + (t ^ 1 : ℝ) • deriv^[1] f t) :=
    ae_mellinMeasure_iff.2 <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [Function.iterate_succ_apply'] using eulerHomogOp_iterate_two_eq_of_contDiffOn hf ht
  have hae_sub : (fun t : ℝ ↦ (t ^ 2 : ℝ) • deriv^[2] f t) =ᵐ[mellinMeasure σ]
      (eulerHomogOp^[2] f - eulerHomogOp f) :=
    ae_mellinMeasure_iff.2 <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [Function.iterate_succ_apply'] using sq_smul_deriv_deriv_eq_eulerHomogOp_sub hf ht
  constructor
  · intro hK k hk
    fin_cases hk
    · simpa using hK.memLp 0 (by omega)
    · simpa [eulerHomogOp_def] using hK.memLp 1 (by omega)
    · exact ((hK.memLp 2 le_rfl).sub (hK.memLp 1 (by omega)) :
        MemLp (eulerHomogOp^[2] f - eulerHomogOp f) 2 (mellinMeasure σ)).ae_eq hae_sub.symm
  · intro hd
    have h0 : MemLp f 2 (mellinMeasure σ) := by simpa using hd 0 (by simp)
    have h1 : MemLp (eulerHomogOp f) 2 (mellinMeasure σ) := by
      simpa [eulerHomogOp_def] using hd 1 (by simp)
    intro k hk; interval_cases k
    · exact h0
    · exact h1
    · exact ((hd 2 (by simp)).add (hd 1 (by simp))).ae_eq hae_two.symm

private lemma norm_add_sq_le_two_mul_add_sq (u v : ℂ) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_sub_sq_le_two_mul_add_sq (u v : ℂ) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul_add_sq u (-v)

private lemma integral_norm_sq_le_two_mul_add {μ : Measure ℝ} {F G H : ℝ → ℂ}
    (hF : Integrable (fun t ↦ ‖F t‖ ^ 2) μ) (hG : Integrable (fun t ↦ ‖G t‖ ^ 2) μ)
    (hH : Integrable (fun t ↦ ‖H t‖ ^ 2) μ)
    (hpoint : ∀ᵐ t ∂μ, ‖F t‖ ^ 2 ≤ 2 * ‖G t‖ ^ 2 + 2 * ‖H t‖ ^ 2) :
    (∫ t, ‖F t‖ ^ 2 ∂μ) ≤ 2 * (∫ t, ‖G t‖ ^ 2 ∂μ) + 2 * (∫ t, ‖H t‖ ^ 2 ∂μ) :=
  calc
    (∫ t, ‖F t‖ ^ 2 ∂μ) ≤ ∫ t, (2 * ‖G t‖ ^ 2 + 2 * ‖H t‖ ^ 2) ∂μ :=
      integral_mono_ae hF ((hG.const_mul 2).add (hH.const_mul 2)) hpoint
    _ = 2 * (∫ t, ‖G t‖ ^ 2 ∂μ) + 2 * (∫ t, ‖H t‖ ^ 2 ∂μ) := by
      rw [integral_add (hG.const_mul 2) (hH.const_mul 2), integral_const_mul, integral_const_mul]

private lemma sum_range_three_deriv_norm_sq (f : ℝ → ℂ) (σ : ℝ) :
    ∑ k ∈ Finset.range 3, (∫ t : ℝ, ‖(t ^ k : ℝ) • deriv^[k] f t‖ ^ 2 ∂mellinMeasure σ) =
      (∫ t : ℝ, ‖f t‖ ^ 2 ∂mellinMeasure σ) + (∫ t : ℝ, ‖eulerHomogOp f t‖ ^ 2 ∂mellinMeasure σ) +
        (∫ t : ℝ, ‖(t ^ 2 : ℝ) • deriv (deriv f) t‖ ^ 2 ∂mellinMeasure σ) := by
  simp [Finset.sum_range_succ, Function.iterate_succ_apply']

private lemma kondratievEulerNormSq_two_expand (f : ℝ → ℂ) (σ : ℝ) :
    kondratievEulerNormSq f σ 2 =
      (∫ t : ℝ, ‖f t‖ ^ 2 ∂mellinMeasure σ) + (∫ t : ℝ, ‖eulerHomogOp f t‖ ^ 2 ∂mellinMeasure σ) +
        (∫ t : ℝ, ‖eulerHomogOp^[2] f t‖ ^ 2 ∂mellinMeasure σ) := by
  simp [kondratievEulerNormSq_succ, kondratievEulerNormSq_zero_right]

/-- **Lower Kondratiev--Euler derivative bridge bound (`1 / 3` factor)**: for `f ∈ C²((0, ∞); ℂ)`
satisfying `MemKondratievEuler f σ 2`, one-third of the sum of squared weighted radial derivative
norms (`k ∈ {0, 1, 2}`) is at most `kondratievEulerNormSq f σ 2`. -/
theorem one_third_mul_sum_le_kondratievEulerNormSq_two {f : ℝ → ℂ} {σ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hK : MemKondratievEuler f σ 2) :
    (1 / 3 : ℝ) *
        ∑ k ∈ Finset.range 3, (∫ t : ℝ, ‖(t ^ k : ℝ) • deriv^[k] f t‖ ^ 2 ∂mellinMeasure σ) ≤
      kondratievEulerNormSq f σ 2 := by
  have hd := (memKondratievEuler_two_iff hf).1 hK
  have hi_e1 : Integrable (fun t : ℝ ↦ ‖eulerHomogOp f t‖ ^ 2) (mellinMeasure σ) :=
    (hK.memLp 1 (by omega)).integrable_norm_pow two_ne_zero
  have hi_e2 := (hK.memLp 2 le_rfl).integrable_norm_pow two_ne_zero
  have hi_d2 : Integrable (fun t : ℝ ↦ ‖(t ^ 2 : ℝ) • deriv (deriv f) t‖ ^ 2)
      (mellinMeasure σ) := by
    simpa [Function.iterate_succ_apply'] using (hd 2 (by simp)).integrable_norm_pow two_ne_zero
  have hbound := integral_norm_sq_le_two_mul_add hi_d2 hi_e2 hi_e1 <| ae_mellinMeasure_iff.2 <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [sq_smul_deriv_deriv_eq_eulerHomogOp_sub hf ht]; exact norm_sub_sq_le_two_mul_add_sq _ _
  rw [sum_range_three_deriv_norm_sq, kondratievEulerNormSq_two_expand]
  linarith [integral_nonneg (μ := mellinMeasure σ) fun t : ℝ ↦ sq_nonneg ‖f t‖,
    integral_nonneg (μ := mellinMeasure σ) fun t : ℝ ↦ sq_nonneg ‖eulerHomogOp^[2] f t‖]

/-- **Upper Kondratiev--Euler derivative bridge bound (`3` factor)**: for `f ∈ C²((0, ∞); ℂ)`
satisfying `MemKondratievEuler f σ 2`, `kondratievEulerNormSq f σ 2` is at most `3` times the sum
of squared weighted radial derivative norms (`k ∈ {0, 1, 2}`). -/
theorem kondratievEulerNormSq_two_le_three_mul_sum {f : ℝ → ℂ} {σ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hK : MemKondratievEuler f σ 2) :
    kondratievEulerNormSq f σ 2 ≤
      3 * ∑ k ∈ Finset.range 3, (∫ t : ℝ, ‖(t ^ k : ℝ) • deriv^[k] f t‖ ^ 2 ∂mellinMeasure σ) := by
  have hd := (memKondratievEuler_two_iff hf).1 hK
  have hi_e1 : Integrable (fun t : ℝ ↦ ‖eulerHomogOp f t‖ ^ 2) (mellinMeasure σ) :=
    (hK.memLp 1 (by omega)).integrable_norm_pow two_ne_zero
  have hi_e2 := (hK.memLp 2 le_rfl).integrable_norm_pow two_ne_zero
  have hi_d2 : Integrable (fun t : ℝ ↦ ‖(t ^ 2 : ℝ) • deriv (deriv f) t‖ ^ 2)
      (mellinMeasure σ) := by
    simpa [Function.iterate_succ_apply'] using (hd 2 (by simp)).integrable_norm_pow two_ne_zero
  have hbound := integral_norm_sq_le_two_mul_add hi_e2 hi_d2 hi_e1 <| ae_mellinMeasure_iff.2 <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [eulerHomogOp_iterate_two_eq_of_contDiffOn hf ht, ← eulerHomogOp_apply]
    exact norm_add_sq_le_two_mul_add_sq _ _
  rw [sum_range_three_deriv_norm_sq, kondratievEulerNormSq_two_expand]
  linarith [integral_nonneg (μ := mellinMeasure σ) fun t : ℝ ↦ sq_nonneg ‖f t‖,
    integral_nonneg (μ := mellinMeasure σ) fun t : ℝ ↦
      sq_nonneg ‖(t ^ 2 : ℝ) • deriv (deriv f) t‖]

end KondratievEulerBridge

/-! ### Sharp weighted radial Hardy inequality (`thm:psr-weighted-hardy`) -/

section WeightedHardy

/-- **Sharp weighted radial Hardy inequality on `[a, b] ⊂ (0, ∞)`** (pointwise `ContDiffAt` form):
if `0 < a ≤ b`, `2 * α + 1 ≠ 0`, `f` is `C¹` at every point of `[a, b]`, and `f a = f b = 0`, then
`∫ t in a..b, t ^ (2 * α) * f t ^ 2` is bounded by
`(4 / (2 * α + 1) ^ 2) * ∫ t in a..b, t ^ (2 * α + 2) * deriv f t ^ 2`. -/
theorem weighted_radial_hardy_interval_of_contDiffAt {a b α : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hα : 2 * α + 1 ≠ 0)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f t) (hfa : f a = 0) (hfb : f b = 0) :
    (∫ t : ℝ in a..b, t ^ (2 * α) * f t ^ 2) ≤
      (4 / (2 * α + 1) ^ 2) * ∫ t : ℝ in a..b, t ^ (2 * α + 2) * deriv f t ^ 2 := by
  let c : ℝ := (2 * α + 1) / 2
  let g : ℝ → ℝ := fun t ↦ t ^ (2 * α + 1) * f t ^ 2
  let g' : ℝ → ℝ :=
    fun t ↦ (2 * α + 1) * (t ^ (2 * α) * f t ^ 2) + 2 * (t ^ (2 * α + 1) * f t * deriv f t)
  have hf_cont : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le hab]; exact fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hdf_cont : ContinuousOn (deriv f) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht ↦ ((hf t ht).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hpos_uIcc : ∀ t ∈ uIcc a b, 0 < t := fun t ht ↦
    ha.trans_le (uIcc_of_le hab ▸ ht).1
  have hrpow_cont (p : ℝ) : ContinuousOn (fun t : ℝ ↦ t ^ p) (uIcc a b) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      continuousAt_rpow_const t p (Or.inl (hpos_uIcc t ht).ne')
  have hg_deriv : ∀ t ∈ uIcc a b, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := hpos_uIcc t ht
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * α + 1)) ((2 * α + 1) * t ^ (2 * α)) t := by
      simpa only [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (x := t) (p := 2 * α + 1) (Or.inl ht_pos.ne')
    have hdf_at : HasDerivAt f (deriv f t) t :=
      ((hf t (uIcc_of_le hab ▸ ht)).differentiableAt one_ne_zero).hasDerivAt
    have hd2 : HasDerivAt (fun x : ℝ ↦ f x ^ 2) (2 * f t * deriv f t) t := by
      convert hdf_at.mul hdf_at using 1
      · ext x; exact sq (f x)
      · ring
    convert hd1.mul hd2 using 1; dsimp only [g']; ring
  have hi_u : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * α) * f t ^ 2) volume a b :=
    ((hrpow_cont (2 * α)).mul (hf_cont.pow 2)).intervalIntegrable
  have hi_v : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * α + 2) * deriv f t ^ 2) volume a b :=
    ((hrpow_cont (2 * α + 2)).mul (hdf_cont.pow 2)).intervalIntegrable
  have hi_g' : IntervalIntegrable g' volume a b :=
    ((((hrpow_cont (2 * α)).mul (hf_cont.pow 2)).const_mul (2 * α + 1)).add
      ((((hrpow_cont (2 * α + 1)).mul hf_cont).mul hdf_cont).const_mul 2)).intervalIntegrable
  have hftc : ∫ t : ℝ in a..b, g' t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hi_g']; simp [g, hfa, hfb]
  have hpoint : ∀ t ∈ Icc a b,
      c ^ 2 * (t ^ (2 * α) * f t ^ 2) ≤ c * g' t + t ^ (2 * α + 2) * deriv f t ^ 2 := fun t ht ↦ by
    have ht0 : 0 < t := ha.trans_le ht.1
    have hsq_p (p : ℝ) : (t ^ p) ^ 2 = t ^ (2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    have hA := hsq_p α
    have hAB : t ^ α * t ^ (α + 1) = t ^ (2 * α + 1) := by rw [← Real.rpow_add ht0]; congr 1; ring
    have hB : (t ^ (α + 1)) ^ 2 = t ^ (2 * α + 2) := by rw [hsq_p]; congr 1; ring
    have hid : c ^ 2 * (t ^ (2 * α) * f t ^ 2) +
        (c * (t ^ α * f t) + t ^ (α + 1) * deriv f t) ^ 2 =
        c * g' t + t ^ (2 * α + 2) * deriv f t ^ 2 := by
      dsimp only [c, g']; rw [← hA, ← hAB, ← hB]; ring
    linarith [sq_nonneg (c * (t ^ α * f t) + t ^ (α + 1) * deriv f t)]
  have hint_le := intervalIntegral.integral_mono_on hab (hi_u.const_mul (c ^ 2))
    ((hi_g'.const_mul c).add hi_v) hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi_g'.const_mul c) hi_v,
    intervalIntegral.integral_const_mul, hftc, mul_zero, zero_add,
    show c ^ 2 = (2 * α + 1) ^ 2 / 4 by dsimp [c]; ring] at hint_le
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_ne_zero hα)]; linarith

/-- **Sharp weighted radial Hardy inequality on `[a, b] ⊂ (0, ∞)`**: for `0 < a < b`,
`2 * α + 1 ≠ 0`, and `f ∈ C¹(ℝ; ℝ)` with `f a = f b = 0`, the `4 / (2 * α + 1) ^ 2` weighted
radial Hardy bound holds on `a..b`. -/
theorem weighted_radial_hardy_interval {a b α : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hα : 2 * α + 1 ≠ 0)
    (hf : ContDiff ℝ 1 f) (hfa : f a = 0) (hfb : f b = 0) :
    (∫ t : ℝ in a..b, t ^ (2 * α) * f t ^ 2) ≤
      (4 / (2 * α + 1) ^ 2) * ∫ t : ℝ in a..b, t ^ (2 * α + 2) * deriv f t ^ 2 :=
  weighted_radial_hardy_interval_of_contDiffAt ha hab.le hα (fun _ _ ↦ hf.contDiffAt) hfa hfb

/-- **Sharp weighted radial Hardy inequality on `(0, ∞)`**: for `2 * α + 1 ≠ 0` and every
compactly supported `f ∈ C_c¹((0, ∞); ℝ)` (`ContDiff ℝ 1 f`, `HasCompactSupport f`,
`tsupport f ⊆ Set.Ioi 0`), the `4 / (2 * α + 1) ^ 2` weighted radial Hardy bound holds on
`Set.Ioi 0`. -/
theorem weighted_radial_hardy_Ioi {α : ℝ} {f : ℝ → ℝ} (hα : 2 * α + 1 ≠ 0) (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (htsupp : tsupport f ⊆ Ioi 0) :
    (∫ t : ℝ in Ioi 0, t ^ (2 * α) * f t ^ 2) ≤
      (4 / (2 * α + 1) ^ 2) * ∫ t : ℝ in Ioi 0, t ^ (2 * α + 2) * deriv f t ^ 2 := by
  have hab_exists : ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport f ⊆ Ioo a b := by
    rcases (tsupport f).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, 2, zero_lt_one, one_lt_two, hemp.symm ▸ empty_subset _⟩
    · have hm_pos : 0 < sInf (tsupport f) := htsupp (hsupp.isCompact.sInf_mem hne)
      have hm_le_M : sInf (tsupport f) ≤ sSup (tsupport f) :=
        csInf_le hsupp.isCompact.bddBelow (hsupp.isCompact.sSup_mem hne)
      refine ⟨sInf (tsupport f) / 2, sSup (tsupport f) + 1, by linarith, by linarith, fun t ht ↦ ?_⟩
      exact ⟨by linarith [csInf_le hsupp.isCompact.bddBelow ht],
        by linarith [le_csSup hsupp.isCompact.bddAbove ht]⟩
  obtain ⟨a, b, ha, hab, hsub⟩ := hab_exists
  have hfa : f a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsub h).1.ne rfl
  have hfb : f b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsub h).2.ne rfl
  have h_eq_int (p : ℝ) (g : ℝ → ℝ) (hg_supp : tsupport g ⊆ tsupport f) :
      (∫ t : ℝ in Ioi 0, t ^ p * g t ^ 2) = ∫ t : ℝ in a..b, t ^ p * g t ^ 2 := by
    have hind : EqOn (fun t : ℝ ↦ t ^ p * g t ^ 2)
        (indicator (Ioc a b) (fun t : ℝ ↦ t ^ p * g t ^ 2)) (Ioi 0) := fun t _ ↦ by
      by_cases ht_mem : t ∈ Ioc a b
      · rw [indicator_of_mem ht_mem]
      · rw [indicator_of_notMem ht_mem]
        simp [image_eq_zero_of_notMem_tsupport fun hg_t ↦
          ht_mem (Ioo_subset_Ioc_self (hsub (hg_supp hg_t)))]
    rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)),
      intervalIntegral.integral_of_le hab.le]
  rw [h_eq_int (2 * α) f Subset.rfl, h_eq_int (2 * α + 2) (deriv f) tsupport_deriv_subset]
  exact weighted_radial_hardy_interval ha hab hα hf hfa hfb

private noncomputable def unitLogBumpBase : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def criticalLogBump (L : ℝ) (t : ℝ) : ℝ :=
  if 0 < t then unitLogBumpBase (Real.log t / L) else 0

private lemma unitLogBumpBase_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    unitLogBumpBase x = 0 := by
  apply unitLogBumpBase.zero_of_le_dist; simpa [unitLogBumpBase, Real.dist_eq] using hx

private lemma criticalLogBump_eq_zero_of_le_exp_neg {L t : ℝ} (hL : 0 < L)
    (ht : t ≤ Real.exp (-L)) : criticalLogBump L t = 0 := by
  by_cases ht0 : 0 < t
  · have hdiv : Real.log t / L ≤ -1 :=
      (div_le_iff₀ hL).2 (by linarith [Real.log_le_log ht0 ht, Real.log_exp (-L)])
    simp only [criticalLogBump, ht0, ↓reduceIte]
    exact unitLogBumpBase_zero_of_one_le_abs (by rw [abs_of_neg (by linarith)]; linarith)
  · simp [criticalLogBump, ht0]

private lemma criticalLogBump_eq_zero_of_exp_le {L t : ℝ} (hL : 0 < L)
    (ht : Real.exp L ≤ t) : criticalLogBump L t = 0 := by
  have ht0 : 0 < t := (Real.exp_pos L).trans_le ht
  have hdiv : 1 ≤ Real.log t / L :=
    (le_div_iff₀ hL).2 (by linarith [Real.log_le_log (Real.exp_pos L) ht, Real.log_exp L])
  simp only [criticalLogBump, ht0, ↓reduceIte]
  exact unitLogBumpBase_zero_of_one_le_abs (by rw [abs_of_pos (by linarith)]; exact hdiv)

private lemma tsupport_criticalLogBump_subset {L : ℝ} (hL : 0 < L) :
    tsupport (criticalLogBump L) ⊆ Icc (Real.exp (-L)) (Real.exp L) :=
  closure_minimal (fun _ ht ↦
    ⟨le_of_not_gt fun h ↦ ht (criticalLogBump_eq_zero_of_le_exp_neg hL h.le),
    le_of_not_gt fun h ↦ ht (criticalLogBump_eq_zero_of_exp_le hL h.le)⟩) isClosed_Icc

private lemma hasCompactSupport_criticalLogBump {L : ℝ} (hL : 0 < L) :
    HasCompactSupport (criticalLogBump L) :=
  .of_support_subset_isCompact isCompact_Icc
    (subset_closure.trans (tsupport_criticalLogBump_subset hL))

private lemma contDiff_criticalLogBump {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ ∞ (criticalLogBump L) := by
  rw [contDiff_iff_contDiffAt]; intro x
  rcases lt_or_ge 0 x with hx | hx
  · have hev : criticalLogBump L =ᶠ[𝓝 x] fun t : ℝ ↦ unitLogBumpBase (Real.log t / L) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t (ht : 0 < t); simp [criticalLogBump, ht]
    exact ((unitLogBumpBase.contDiff (n := ⊤)).contDiffAt.comp x
      ((Real.contDiffAt_log.2 hx.ne').div_const L)).congr_of_eventuallyEq hev
  · have hev : criticalLogBump L =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds (hx.trans_lt (Real.exp_pos (-L)))] with t ht
      exact criticalLogBump_eq_zero_of_le_exp_neg hL ht.le
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma deriv_criticalLogBump_of_pos {L t : ℝ} (ht : 0 < t) :
    deriv (criticalLogBump L) t = deriv unitLogBumpBase (Real.log t / L) * (t⁻¹ / L) := by
  have hev : criticalLogBump L =ᶠ[𝓝 t] fun x : ℝ ↦ unitLogBumpBase (Real.log x / L) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x (hx : 0 < x); simp [criticalLogBump, hx]
  have hd_outer : HasDerivAt unitLogBumpBase (deriv unitLogBumpBase (Real.log t / L))
      (Real.log t / L) :=
    ((unitLogBumpBase.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  rw [hev.deriv_eq]
  exact (hd_outer.comp t ((Real.hasDerivAt_log ht.ne').div_const L)).deriv

private lemma integral_inv_mul_criticalLogBump_sq {L : ℝ} (hL : 0 < L) :
    (∫ t : ℝ in Ioi 0, t⁻¹ * criticalLogBump L t ^ 2) = L * ∫ w : ℝ, unitLogBumpBase w ^ 2 := by
  rw [← integral_comp_exp (fun t : ℝ ↦ t⁻¹ * criticalLogBump L t ^ 2)]
  have hcongr : (fun u : ℝ ↦ Real.exp u • ((Real.exp u)⁻¹ * criticalLogBump L (Real.exp u) ^ 2)) =
      fun u : ℝ ↦ unitLogBumpBase (u / L) ^ 2 := by
    ext u; have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    simp only [smul_eq_mul, criticalLogBump, hexp_pos, ↓reduceIte, Real.log_exp]
    rw [← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul]
  rw [hcongr, Measure.integral_comp_div (fun w : ℝ ↦ unitLogBumpBase w ^ 2) L,
    abs_of_pos hL, smul_eq_mul]

private lemma integral_mul_deriv_criticalLogBump_sq {L : ℝ} (hL : 0 < L) :
    (∫ t : ℝ in Ioi 0, t * deriv (criticalLogBump L) t ^ 2) =
      L⁻¹ * ∫ w : ℝ, deriv unitLogBumpBase w ^ 2 := by
  rw [← integral_comp_exp (fun t : ℝ ↦ t * deriv (criticalLogBump L) t ^ 2)]
  have hcongr : (fun u : ℝ ↦
      Real.exp u • (Real.exp u * deriv (criticalLogBump L) (Real.exp u) ^ 2)) =
      fun u : ℝ ↦ L ^ (-2 : ℤ) * deriv unitLogBumpBase (u / L) ^ 2 := by
    ext u; have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    rw [smul_eq_mul, deriv_criticalLogBump_of_pos (Real.exp_pos u), Real.log_exp, zpow_neg,
      zpow_two]
    field_simp [hexp, hL.ne']
  rw [hcongr, integral_const_mul,
    Measure.integral_comp_div (fun w : ℝ ↦ deriv unitLogBumpBase w ^ 2) L,
    abs_of_pos hL, smul_eq_mul, ← mul_assoc, zpow_neg, zpow_two]
  congr 1; field_simp [hL.ne']

private lemma one_le_integral_unitLogBumpBase_sq : 1 ≤ ∫ w : ℝ, unitLogBumpBase w ^ 2 := by
  have hint : Integrable (fun w : ℝ ↦ unitLogBumpBase w ^ 2) volume :=
    (unitLogBumpBase.continuous.pow 2).integrable_of_hasCompactSupport
      (unitLogBumpBase.hasCompactSupport.comp_left (zero_pow two_ne_zero))
  have hle := setIntegral_le_integral (s := Ioc (-(1 / 2 : ℝ)) (1 / 2)) hint
    (.of_forall fun _ ↦ sq_nonneg _)
  have hcongr : EqOn (fun w : ℝ ↦ unitLogBumpBase w ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
      (Ioc (-(1 / 2 : ℝ)) (1 / 2)) := fun w hw ↦ by
    have hball : w ∈ Metric.closedBall (0 : ℝ) unitLogBumpBase.rIn := by
      change |w - 0| ≤ 1 / 2; rw [sub_zero, abs_le]; exact ⟨hw.1.le, hw.2⟩
    simp [unitLogBumpBase.one_of_mem_closedBall hball]
  have heq : (∫ w : ℝ in Ioc (-(1 / 2 : ℝ)) (1 / 2), unitLogBumpBase w ^ 2) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]; simp; norm_num
  linarith

/-- **Critical-line failure of the weighted radial Hardy inequality at `α = -1 / 2`**:
for every `C ≥ 0`, there exists `f ∈ C_c^∞((0, ∞); ℝ)` violating the critical Hardy bound. -/
theorem exists_gt_weighted_radial_hardy_critical (C : ℝ) (hC : 0 ≤ C) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioi 0 ∧
      C * (∫ t : ℝ in Ioi 0, t * deriv f t ^ 2) < ∫ t : ℝ in Ioi 0, t⁻¹ * f t ^ 2 := by
  let I₀ : ℝ := ∫ w : ℝ, unitLogBumpBase w ^ 2
  let I₁ : ℝ := ∫ w : ℝ, deriv unitLogBumpBase w ^ 2
  have hI₀ : 1 ≤ I₀ := one_le_integral_unitLogBumpBase_sq
  have hCI₁ : 0 ≤ C * I₁ := mul_nonneg hC (integral_nonneg fun _ ↦ sq_nonneg _)
  let L : ℝ := C * I₁ + 1
  have hL_ge : 1 ≤ L := by dsimp [L]; linarith
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge
  refine ⟨criticalLogBump L, contDiff_criticalLogBump hL_pos,
    hasCompactSupport_criticalLogBump hL_pos,
    (tsupport_criticalLogBump_subset hL_pos).trans fun _ ht ↦ (Real.exp_pos (-L)).trans_le ht.1,
    ?_⟩
  rw [integral_inv_mul_criticalLogBump_sq hL_pos, integral_mul_deriv_criticalLogBump_sq hL_pos]
  change C * (L⁻¹ * I₁) < L * I₀
  have h1 : C * (L⁻¹ * I₁) ≤ C * I₁ := by
    nlinarith [mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hL_ge) hCI₁]
  nlinarith [mul_le_mul_of_nonneg_left hI₀ hL_pos.le]

/-- Negated uniform-constant form of the critical-line Hardy obstruction at `α = -1 / 2`. -/
theorem not_exists_weighted_radial_hardy_critical :
    ¬ ∃ C ≥ (0 : ℝ), ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ioi 0 →
      (∫ t : ℝ in Ioi 0, t⁻¹ * f t ^ 2) ≤ C * ∫ t : ℝ in Ioi 0, t * deriv f t ^ 2 :=
  fun ⟨C, hC, hb⟩ ↦
    let ⟨f, hc, hs, ht, hgt⟩ := exists_gt_weighted_radial_hardy_critical C hC
    (not_le_of_gt hgt) (hb f hc hs ht)

end WeightedHardy

/-! ### Mellin pencil ellipticity and Plancherel resolvent (`thm:psr-mellin-pencil-resolvent`) -/

section MellinPencilResolvent

/-- **Biquadratic positivity decomposition of the Mellin pencil symbol**:
`‖mellinPencilSymbol σ lam τ‖ ^ 2` equals
`(σ ^ 2 - lam ^ 2) ^ 2 + 2 * (σ ^ 2 + lam ^ 2) * τ ^ 2 + τ ^ 4`. -/
theorem norm_sq_mellinPencilSymbol (σ lam τ : ℝ) : ‖mellinPencilSymbol σ lam τ‖ ^ 2 =
      (σ ^ 2 - lam ^ 2) ^ 2 + 2 * (σ ^ 2 + lam ^ 2) * τ ^ 2 + τ ^ 4 := by
  have hre : (mellinPencilSymbol σ lam τ).re = σ ^ 2 - lam ^ 2 - τ ^ 2 := by
    rw [mellinPencilSymbol_apply, sq, sq]; simp [Complex.mul_re]; ring
  have him : (mellinPencilSymbol σ lam τ).im = 2 * σ * τ := by
    rw [mellinPencilSymbol_apply, sq, sq]; simp [Complex.mul_im]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring

/-- Uniform vertical lower bound `|σ ^ 2 - lam ^ 2| ≤ ‖mellinPencilSymbol σ lam τ‖`. -/
theorem abs_sub_sq_le_norm_mellinPencilSymbol (σ lam τ : ℝ) :
    |σ ^ 2 - lam ^ 2| ≤ ‖mellinPencilSymbol σ lam τ‖ := by
  have hsq : (σ ^ 2 - lam ^ 2) ^ 2 ≤ ‖mellinPencilSymbol σ lam τ‖ ^ 2 := by
    rw [norm_sq_mellinPencilSymbol]
    linarith [show 0 ≤ 2 * (σ ^ 2 + lam ^ 2) * τ ^ 2 by positivity, show 0 ≤ τ ^ 4 by positivity]
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- Attainment of `|σ ^ 2 - lam ^ 2|` at `τ = 0`. -/
theorem norm_mellinPencilSymbol_zero (σ lam : ℝ) :
    ‖mellinPencilSymbol σ lam 0‖ = |σ ^ 2 - lam ^ 2| := by
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] using
    congrArg Real.sqrt (by rw [norm_sq_mellinPencilSymbol]; ring :
      ‖mellinPencilSymbol σ lam 0‖ ^ 2 = (σ ^ 2 - lam ^ 2) ^ 2)

/-- Exact infimum `sInf (Set.range fun τ ↦ ‖mellinPencilSymbol σ lam τ‖) = |σ ^ 2 - lam ^ 2|`. -/
theorem sInf_norm_mellinPencilSymbol (σ lam : ℝ) :
    sInf (Set.range fun τ : ℝ ↦ ‖mellinPencilSymbol σ lam τ‖) = |σ ^ 2 - lam ^ 2| :=
  le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨0, norm_mellinPencilSymbol_zero _ _⟩)
    (le_csInf ⟨_, 0, rfl⟩ fun _ ⟨τ, hτ⟩ ↦ hτ ▸ abs_sub_sq_le_norm_mellinPencilSymbol σ lam τ)

/-- Characterization of strict positivity of `mellinPencilGap σ lam`. -/
theorem mellinPencilGap_pos_iff (σ lam : ℝ) : 0 < mellinPencilGap σ lam ↔ σ ^ 2 ≠ lam ^ 2 := by
  rw [mellinPencilGap_apply, lt_min_iff, lt_min_iff]
  exact ⟨fun h heq ↦ by simp [heq] at h, fun hne ↦ ⟨sq_pos_of_ne_zero (sub_ne_zero.2 hne),
    by by_contra hle; exact hne (by nlinarith [sq_nonneg σ, sq_nonneg lam]), zero_lt_one⟩⟩

/-- Strict positivity `0 < mellinPencilGap σ lam` when `σ ^ 2 ≠ lam ^ 2`. -/
theorem mellinPencilGap_pos {σ lam : ℝ} (hσlam : σ ^ 2 ≠ lam ^ 2) : 0 < mellinPencilGap σ lam :=
  (mellinPencilGap_pos_iff σ lam).2 hσlam

/-- Quantitative quadratic lower bound
`mellinPencilGap σ lam * (1 + τ ^ 2) ^ 2 ≤ ‖mellinPencilSymbol σ lam τ‖ ^ 2`. -/
theorem mellinPencilGap_mul_sq_le_norm_sq_mellinPencilSymbol (σ lam τ : ℝ) :
    mellinPencilGap σ lam * (1 + τ ^ 2) ^ 2 ≤ ‖mellinPencilSymbol σ lam τ‖ ^ 2 := by
  have h1 : mellinPencilGap σ lam ≤ (σ ^ 2 - lam ^ 2) ^ 2 := min_le_left _ _
  have h2 : mellinPencilGap σ lam ≤ σ ^ 2 + lam ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : mellinPencilGap σ lam ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  rw [norm_sq_mellinPencilSymbol]
  nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * τ ^ 2 by positivity),
    mul_le_mul_of_nonneg_right h3 (show 0 ≤ τ ^ 4 by positivity)]

/-- **Spectral-line ellipticity dichotomy**: `(∃ c > 0, ∀ τ, c * (1 + τ ^ 2) ≤ ‖p_{σ,λ}(τ)‖)` iff
`σ ^ 2 ≠ lam ^ 2`. -/
theorem exists_elliptic_bound_mellinPencilSymbol_iff (σ lam : ℝ) :
    (∃ c > 0, ∀ τ : ℝ, c * (1 + τ ^ 2) ≤ ‖mellinPencilSymbol σ lam τ‖) ↔ σ ^ 2 ≠ lam ^ 2 := by
  constructor
  · rintro ⟨c, hc, hbound⟩ h_eq
    have h0 := hbound 0; rw [norm_mellinPencilSymbol_zero, h_eq, sub_self, abs_zero] at h0; linarith
  · intro hne
    refine ⟨√(mellinPencilGap σ lam), Real.sqrt_pos.2 (mellinPencilGap_pos hne), fun τ ↦ ?_⟩
    have hsq : (√(mellinPencilGap σ lam) * (1 + τ ^ 2)) ^ 2 ≤ ‖mellinPencilSymbol σ lam τ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mellinPencilGap_nonneg σ lam)]
      exact mellinPencilGap_mul_sq_le_norm_sq_mellinPencilSymbol σ lam τ
    have hnn : 0 ≤ √(mellinPencilGap σ lam) * (1 + τ ^ 2) := by positivity
    simpa only [Real.sqrt_sq hnn, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma mellinPencilSymbol_ne_zero {σ lam : ℝ} (hσlam : σ ^ 2 ≠ lam ^ 2) (τ : ℝ) :
    mellinPencilSymbol σ lam τ ≠ 0 :=
  norm_pos_iff.1 ((abs_pos.2 (sub_ne_zero.2 hσlam)).trans_le
    (abs_sub_sq_le_norm_mellinPencilSymbol σ lam τ))

private lemma norm_inv_mellinPencilSymbol_le {σ lam : ℝ} (hσlam : σ ^ 2 ≠ lam ^ 2) (τ : ℝ) :
    ‖(mellinPencilSymbol σ lam τ)⁻¹‖ ≤ |σ ^ 2 - lam ^ 2|⁻¹ :=
  norm_inv (mellinPencilSymbol σ lam τ) ▸ inv_anti₀ (abs_pos.2 (sub_ne_zero.2 hσlam))
    (abs_sub_sq_le_norm_mellinPencilSymbol σ lam τ)

private lemma memLp_inv_mellinPencilSymbol {σ lam : ℝ} (hσlam : σ ^ 2 ≠ lam ^ 2) :
    MemLp (fun τ : ℝ ↦ (mellinPencilSymbol σ lam τ)⁻¹) ∞ mellinVerticalMeasure := by
  have hcont : Continuous (fun τ : ℝ ↦ (mellinPencilSymbol σ lam τ)⁻¹) := by
    refine Continuous.inv₀ ?_ (mellinPencilSymbol_ne_zero hσlam)
    rw [mellinPencilSymbol_def]; fun_prop
  exact memLp_top_of_bound hcont.measurable.aestronglyMeasurable |σ ^ 2 - lam ^ 2|⁻¹
    (.of_forall (norm_inv_mellinPencilSymbol_le hσlam))

private lemma norm_toLp_inv_mellinPencilSymbol_le {σ lam : ℝ} (hσlam : σ ^ 2 ≠ lam ^ 2) :
    ‖(memLp_inv_mellinPencilSymbol hσlam).toLp
      (fun τ : ℝ ↦ (mellinPencilSymbol σ lam τ)⁻¹)‖ ≤ |σ ^ 2 - lam ^ 2|⁻¹ := by
  rw [Lp.norm_toLp]; refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [eLpNorm_exponent_top]
  · exact eLpNormEssSup_le_of_ae_bound (.of_forall (norm_inv_mellinPencilSymbol_le hσlam))
  · exact (memLp_inv_mellinPencilSymbol hσlam).aestronglyMeasurable

/-- **Bounded Mellin--Plancherel resolvent operator** on `Lp ℂ 2 (mellinMeasure σ)` when
`σ ^ 2 ≠ lam ^ 2`, conjugating vertical `L²` multiplication by `(mellinPencilSymbol σ lam τ)⁻¹`
with `mellinPlancherelₗᵢ ℂ σ`. -/
noncomputable def mellinPencilResolventCLM (σ lam : ℝ) (hσlam : σ ^ 2 ≠ lam ^ 2) :
    Lp ℂ 2 (mellinMeasure σ) →L[ℂ] Lp ℂ 2 (mellinMeasure σ) :=
  (mellinPlancherelₗᵢ ℂ σ).symm.toLinearIsometry.toContinuousLinearMap ∘L
    Lp.multiplicationOperator ((memLp_inv_mellinPencilSymbol hσlam).toLp
      (fun τ : ℝ ↦ (mellinPencilSymbol σ lam τ)⁻¹)) ∘L
    (mellinPlancherelₗᵢ ℂ σ).toLinearIsometry.toContinuousLinearMap

/-- Operator norm bound `‖mellinPencilResolventCLM σ lam hσlam‖ ≤ |σ ^ 2 - lam ^ 2|⁻¹`. -/
theorem norm_mellinPencilResolventCLM_le {σ lam : ℝ} (hσlam : σ ^ 2 ≠ lam ^ 2) :
    ‖mellinPencilResolventCLM σ lam hσlam‖ ≤ |σ ^ 2 - lam ^ 2|⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
  let a := (memLp_inv_mellinPencilSymbol hσlam).toLp (fun τ : ℝ ↦ (mellinPencilSymbol σ lam τ)⁻¹)
  change ‖(mellinPlancherelₗᵢ ℂ σ).symm (Lp.multiplicationOperator a
    (mellinPlancherelₗᵢ ℂ σ g))‖ ≤ |σ ^ 2 - lam ^ 2|⁻¹ * ‖g‖
  rw [(mellinPlancherelₗᵢ ℂ σ).symm.norm_map]
  calc
    ‖Lp.multiplicationOperator a (mellinPlancherelₗᵢ ℂ σ g)‖
      ≤ ‖a‖ * ‖mellinPlancherelₗᵢ ℂ σ g‖ := Lp.norm_multiplicationOperator_apply_le a _
    _ = ‖a‖ * ‖g‖ := by rw [(mellinPlancherelₗᵢ ℂ σ).norm_map]
    _ ≤ |σ ^ 2 - lam ^ 2|⁻¹ * ‖g‖ :=
        mul_le_mul_of_nonneg_right (norm_toLp_inv_mellinPencilSymbol_le hσlam) (norm_nonneg g)

/-- Spectral multiplier action of `mellinPencilResolventCLM` under `mellinPlancherelₗᵢ ℂ σ`. -/
theorem coeFn_mellinPlancherel_mellinPencilResolventCLM {σ lam : ℝ} (hσlam : σ ^ 2 ≠ lam ^ 2)
    (g : Lp ℂ 2 (mellinMeasure σ)) :
    (mellinPlancherelₗᵢ ℂ σ (mellinPencilResolventCLM σ lam hσlam g) : ℝ → ℂ) =ᵐ[
      mellinVerticalMeasure]
      fun τ : ℝ ↦ (mellinPencilSymbol σ lam τ)⁻¹ * mellinPlancherelₗᵢ ℂ σ g τ := by
  let a := (memLp_inv_mellinPencilSymbol hσlam).toLp (fun τ : ℝ ↦ (mellinPencilSymbol σ lam τ)⁻¹)
  rw [show mellinPlancherelₗᵢ ℂ σ (mellinPencilResolventCLM σ lam hσlam g) =
      Lp.multiplicationOperator a (mellinPlancherelₗᵢ ℂ σ g) from
    (mellinPlancherelₗᵢ ℂ σ).apply_symm_apply _]
  filter_upwards [Lp.multiplicationOperator_ae a (mellinPlancherelₗᵢ ℂ σ g),
    (memLp_inv_mellinPencilSymbol hσlam).coeFn_toLp] with τ hmul ha
  rw [hmul, ha, smul_eq_mul]

/-- **Operational Mellin identity for the radial corner pencil**: along `Re s = σ`,
`mellin (radialCornerPencil lam f) (σ + τ * I)` equals
`mellinPencilSymbol σ lam τ * mellin f (σ + τ * I)`. -/
theorem mellin_radialCornerPencil_vertical {σ lam : ℝ} {f : ℝ → ℂ}
    (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (hconv : ∀ k ≤ 2, MellinConvergent (eulerHomogOp^[k] f) σ) (τ : ℝ) :
    mellin (radialCornerPencil lam f) ((σ : ℂ) + (τ : ℂ) * I) =
      mellinPencilSymbol σ lam τ * mellin f ((σ : ℂ) + (τ : ℂ) * I) := by
  let s : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hconv_s : ∀ k ≤ 2, MellinConvergent (eulerHomogOp^[k] f) s :=
    fun k hk ↦ (mellinConvergent_add_mul_I_iff τ).2 (hconv k hk)
  have hdiff : ∀ k < 2, DifferentiableOn ℝ (eulerHomogOp^[k] f) (Ioi 0) :=
    fun k hk ↦ differentiableOn_eulerHomogOp_iterate hk hf_c2
  have hm2 := mellin_eulerHomogOp_iterate hdiff hconv_s
  have hfs : MellinConvergent f s := by simpa using hconv_s 0 (by omega)
  have hm0 : HasMellin ((lam ^ 2 : ℝ) • f) s ((lam ^ 2 : ℝ) • mellin f s) :=
    hasMellin_const_smul hfs (lam ^ 2)
  change mellin (fun t ↦ eulerHomogOp^[2] f t - ((lam ^ 2 : ℝ) • f) t) s = _
  rw [(hasMellin_sub (hconv_s 2 le_rfl) hm0.1).2, hm2, hm0.2, mellinPencilSymbol_apply,
    smul_eq_mul, Complex.real_smul]
  dsimp only [s]; push_cast; ring

/-- **`Lp` left-inverse property of `mellinPencilResolventCLM`**: when `σ ^ 2 ≠ lam ^ 2` and
`f ∈ C²((0, ∞); ℂ)` has Mellin-convergent Euler iterates (`k ≤ 2`) with `f` and
`radialCornerPencil lam f` in `Lp ℂ 2 (mellinMeasure σ)`, `mellinPencilResolventCLM` recovers
`hf.toLp f` from `hPf.toLp (radialCornerPencil lam f)`. -/
theorem mellinPencilResolventCLM_radialCornerPencil {σ lam : ℝ} (hσlam : σ ^ 2 ≠ lam ^ 2)
    {f : ℝ → ℂ} (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (hconv : ∀ k ≤ 2, MellinConvergent (eulerHomogOp^[k] f) σ)
    (hf : MemLp f 2 (mellinMeasure σ))
    (hPf : MemLp (radialCornerPencil lam f) 2 (mellinMeasure σ)) :
    mellinPencilResolventCLM σ lam hσlam (hPf.toLp (radialCornerPencil lam f)) = hf.toLp f := by
  apply (mellinPlancherelₗᵢ ℂ σ).injective; apply Lp.ext
  have hf_conv : MellinConvergent f σ := by simpa using hconv 0 (by omega)
  have hPf_conv := mellinConvergent_radialCornerPencil lam hf_conv (hconv 2 le_rfl)
  filter_upwards [
    coeFn_mellinPlancherel_mellinPencilResolventCLM hσlam (hPf.toLp (radialCornerPencil lam f)),
    coeFn_mellinPlancherelₗᵢ_toLp_mellinVerticalMeasure hPf_conv hPf,
    coeFn_mellinPlancherelₗᵢ_toLp_mellinVerticalMeasure hf_conv hf] with τ hres hP_ae hf_ae
  rw [hres, hP_ae, hf_ae, mellin_radialCornerPencil_vertical hf_c2 hconv τ,
    inv_mul_cancel_left₀ (mellinPencilSymbol_ne_zero hσlam τ)]

private lemma vertical_quadratic_poly_le (σ τ : ℝ) : 1 + (σ ^ 2 + τ ^ 2) + (σ ^ 2 + τ ^ 2) ^ 2 ≤
      (1 + 2 * max (σ ^ 2) 1 + 2 * max (σ ^ 4) 1) * (1 + τ ^ 2) ^ 2 := by
  let M₂ := max (σ ^ 2) 1; let M₄ := max (σ ^ 4) 1
  have hM2 : σ ^ 2 ≤ M₂ ∧ 1 ≤ M₂ := ⟨le_max_left _ _, le_max_right _ _⟩
  have hM4 : σ ^ 4 ≤ M₄ ∧ 1 ≤ M₄ := ⟨le_max_left _ _, le_max_right _ _⟩
  have ht2 : σ ^ 2 + τ ^ 2 ≤ 2 * M₂ * (1 + τ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg τ, sq_nonneg (τ ^ 2), mul_nonneg (zero_le_one.trans hM2.2) (sq_nonneg τ),
      mul_nonneg (zero_le_one.trans hM2.2) (sq_nonneg (τ ^ 2)),
      (by nlinarith [sq_nonneg τ] : τ ^ 2 ≤ M₂ * τ ^ 2)]
  have ht3 : (σ ^ 2 + τ ^ 2) ^ 2 ≤ 2 * M₄ * (1 + τ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (σ ^ 2 - τ ^ 2), sq_nonneg τ,
      mul_nonneg (zero_le_one.trans hM4.2) (sq_nonneg τ),
      (by nlinarith [sq_nonneg (τ ^ 2)] : τ ^ 4 ≤ M₄ * τ ^ 4)]
  change 1 + (σ ^ 2 + τ ^ 2) + (σ ^ 2 + τ ^ 2) ^ 2 ≤ (1 + 2 * M₂ + 2 * M₄) * (1 + τ ^ 2) ^ 2
  nlinarith [sq_nonneg τ]

/-- **A priori Kondratiev--Mellin two-derivative elliptic shift estimate**: when `σ ^ 2 ≠ lam ^ 2`
and `f ∈ C²((0, ∞); ℂ)` satisfies `MellinConvergent (eulerHomogOp^[k] f) σ` (`k ≤ 2`) and
`MemKondratievEuler f σ 2`, `kondratievEulerNormSq f σ 2` is bounded by
`((1 + 2 * max (σ ^ 2) 1 + 2 * max (σ ^ 4) 1) / mellinPencilGap σ lam)` times the squared
`mellinMeasure σ` norm of `radialCornerPencil lam f`. -/
theorem kondratievEulerNormSq_two_le_mellinPencilGap {σ lam : ℝ} (hσlam : σ ^ 2 ≠ lam ^ 2)
    {f : ℝ → ℂ} (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (hconv : ∀ k ≤ 2, MellinConvergent (eulerHomogOp^[k] f) σ)
    (hK : MemKondratievEuler f σ 2) :
    kondratievEulerNormSq f σ 2 ≤
      ((1 + 2 * max (σ ^ 2) 1 + 2 * max (σ ^ 4) 1) / mellinPencilGap σ lam) *
        ∫ t : ℝ, ‖radialCornerPencil lam f t‖ ^ 2 ∂mellinMeasure σ := by
  let K : ℝ := (1 + 2 * max (σ ^ 2) 1 + 2 * max (σ ^ 4) 1) / mellinPencilGap σ lam
  have hδ_pos : 0 < mellinPencilGap σ lam := mellinPencilGap_pos hσlam
  have hdiff : ∀ k < 2, DifferentiableOn ℝ (eulerHomogOp^[k] f) (Ioi 0) :=
    fun k hk ↦ differentiableOn_eulerHomogOp_iterate hk hf_c2
  have hpl (k : ℕ) (hk : k ≤ 2) :
      (∫ t : ℝ, ‖eulerHomogOp^[k] f t‖ ^ 2 ∂mellinMeasure σ) =
        (2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖mellin (eulerHomogOp^[k] f) ((σ : ℂ) + τ * I)‖ ^ 2 :=
    (integral_norm_sq_mellinMeasure σ (eulerHomogOp^[k] f)).trans
      (mellin_plancherel_norm_sq (hconv k hk) (hK.memLp k hk)).symm
  have hik (k : ℕ) (hk : k ∈ Finset.range 3) :
      Integrable (fun τ : ℝ ↦ ‖mellin (eulerHomogOp^[k] f) ((σ : ℂ) + τ * I)‖ ^ 2) volume :=
    (memLp_mellin_vertical_two (hconv k (by simp at hk; omega))
      (hK.memLp k (by simp at hk; omega))).integrable_norm_pow two_ne_zero
  have hPf_conv := mellinConvergent_radialCornerPencil lam
    (by simpa using hconv 0 (by omega)) (hconv 2 le_rfl)
  have hPf_lp := hK.memLp_radialCornerPencil lam
  have hpl_P := (integral_norm_sq_mellinMeasure σ (radialCornerPencil lam f)).trans
    (mellin_plancherel_norm_sq hPf_conv hPf_lp).symm
  have hint_P := (memLp_mellin_vertical_two hPf_conv hPf_lp).integrable_norm_pow two_ne_zero
  have hpoint (τ : ℝ) :
      ∑ k ∈ Finset.range 3, ‖mellin (eulerHomogOp^[k] f) ((σ : ℂ) + τ * I)‖ ^ 2 ≤
        K * ‖mellin (radialCornerPencil lam f) ((σ : ℂ) + τ * I)‖ ^ 2 := by
    let s : ℂ := (σ : ℂ) + (τ : ℂ) * I
    have hconv_s : ∀ k ≤ 2, MellinConvergent (eulerHomogOp^[k] f) s :=
      fun k hk ↦ (mellinConvergent_add_mul_I_iff τ).2 (hconv k hk)
    have hm1 : mellin (eulerHomogOp f) s = -s • mellin f s :=
      mellin_eulerHomogOp (hdiff 0 zero_lt_two) (by simpa using hconv_s 0 (by omega))
        (by simpa using hconv_s 1 (by omega))
    have hm2 := mellin_eulerHomogOp_iterate hdiff hconv_s
    have hs_norm : ‖s‖ ^ 2 = σ ^ 2 + τ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
    have h1_sq : ‖mellin (eulerHomogOp f) s‖ ^ 2 = (σ ^ 2 + τ ^ 2) * ‖mellin f s‖ ^ 2 := by
      rw [hm1, norm_smul, norm_neg, mul_pow, hs_norm]
    have h2_sq : ‖mellin (eulerHomogOp^[2] f) s‖ ^ 2 = (σ ^ 2 + τ ^ 2) ^ 2 * ‖mellin f s‖ ^ 2 := by
      rw [hm2, norm_smul, norm_pow, norm_neg, mul_pow, ← pow_mul, mul_comm 2 2, pow_mul, hs_norm]
    have hP_sq : ‖mellin (radialCornerPencil lam f) s‖ ^ 2 =
        ‖mellinPencilSymbol σ lam τ‖ ^ 2 * ‖mellin f s‖ ^ 2 := by
      rw [mellin_radialCornerPencil_vertical hf_c2 hconv τ, norm_mul, mul_pow]
    have hsym_le : 1 + (σ ^ 2 + τ ^ 2) + (σ ^ 2 + τ ^ 2) ^ 2 ≤
        K * ‖mellinPencilSymbol σ lam τ‖ ^ 2 := by
      have hp := vertical_quadratic_poly_le σ τ
      rw [← div_mul_cancel₀ (1 + 2 * max (σ ^ 2) 1 + 2 * max (σ ^ 4) 1) hδ_pos.ne'] at hp
      exact hp.trans <| (mul_assoc K _ _).le.trans <| mul_le_mul_of_nonneg_left
        (mellinPencilGap_mul_sq_le_norm_sq_mellinPencilSymbol σ lam τ)
        (div_nonneg (by positivity) hδ_pos.le)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      eulerHomogOp_iterate_zero, eulerHomogOp_iterate_one]
    change ‖mellin f s‖ ^ 2 + ‖mellin (eulerHomogOp f) s‖ ^ 2 +
      ‖mellin (eulerHomogOp^[2] f) s‖ ^ 2 ≤ K * ‖mellin (radialCornerPencil lam f) s‖ ^ 2
    rw [h1_sq, h2_sq, hP_sq]
    linarith [mul_le_mul_of_nonneg_right hsym_le (sq_nonneg ‖mellin f s‖)]
  have hint_le := integral_mono (integrable_finsetSum _ hik) (hint_P.const_mul K) hpoint
  rw [integral_finsetSum _ hik, integral_const_mul] at hint_le
  rw [kondratievEulerNormSq_def, show ∑ k ∈ Finset.range 3,
      (∫ t, ‖eulerHomogOp^[k] f t‖ ^ 2 ∂mellinMeasure σ) = (2 * Real.pi)⁻¹ *
      ∑ k ∈ Finset.range 3, ∫ τ : ℝ, ‖mellin (eulerHomogOp^[k] f) ((σ : ℂ) + τ * I)‖ ^ 2 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ hpl k (by simp at hk; omega),
    hpl_P]
  nlinarith [mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 Real.two_pi_pos.le)]

end MellinPencilResolvent

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private lemma memLp_pow_mul_exp_neg (n : ℕ) :
    MemLp (fun t : ℝ ↦ (t : ℂ) ^ n * (Real.exp (-t) : ℂ)) 2 (mellinMeasure 1) := by
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  have hc1 : ContinuousOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1 / 2)) (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht))
  have hc2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ n * (Real.exp (-t) : ℂ)) (Ioi 0) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm ((hc1.smul hc2).aestronglyMeasurable measurableSet_Ioi :
    AEStronglyMeasurable (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1 / 2) • _) _)]
  have hgamma := (integrable_indicator_iff measurableSet_Ioi).2
    (Real.GammaIntegral_convergent (s := (2 * n + 2 : ℝ)) (by positivity))
  have hcomp : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(2 * t)) * (2 * t) ^ ((2 * n + 2 : ℝ) - 1)) (Ioi 0) volume :=
    (hgamma.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).integrableOn.congr_fun
      (fun _ ht ↦ indicator_of_mem (mul_pos two_pos ht) _) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hcomp.const_mul ((2 : ℝ) ^ (-(2 * (n : ℝ) + 1)))) (fun t ht ↦ ?_)
    measurableSet_Ioi
  have ht0 : 0 < t := ht
  rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.norm_of_nonneg ht0.le,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_pow,
    ← Real.rpow_natCast (t ^ ((1 : ℝ) - 1 / 2)) 2, ← Real.rpow_mul ht0.le,
    show ((1 : ℝ) - 1 / 2) * ((2 : ℕ) : ℝ) = 1 by push_cast; ring,
    Real.rpow_one, ← pow_mul, ← Real.exp_nat_mul,
    show (2 : ℕ) * -t = -(2 * t) by push_cast; ring,
    show (2 * (n : ℝ) + 2) - 1 = 2 * (n : ℝ) + 1 by ring, Real.mul_rpow zero_le_two ht0.le,
    show 2 * (n : ℝ) + 1 = ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  have h2ne : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  calc
    ((2 : ℝ) ^ (2 * n + 1))⁻¹ * (Real.exp (-(2 * t)) * ((2 : ℝ) ^ (2 * n + 1) * t ^ (2 * n + 1)))
      = (((2 : ℝ) ^ (2 * n + 1))⁻¹ * (2 : ℝ) ^ (2 * n + 1)) *
          (t * (t ^ (n * 2) * Real.exp (-(2 * t)))) := by rw [pow_succ', mul_comm 2 n]; ring
    _ = t * (t ^ (n * 2) * Real.exp (-(2 * t))) := by rw [inv_mul_cancel₀ h2ne, one_mul]

private lemma mellinConvergent_exp_neg_iterates :
    ∀ k ≤ 2, MellinConvergent (eulerHomogOp^[k] fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (1 : ℝ) := by
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  have hg_pos : ∀ {s : ℂ}, 0 < s.re → MellinConvergent g s := fun {s} hs ↦ by
    refine mellinConvergent_of_isBigO_rpow_exp (a := 1) (b := 0) zero_lt_one ?_ ?_ ?_ hs
    · exact ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp continuous_neg)).locallyIntegrable).locallyIntegrableOn _
    · exact Asymptotics.IsBigO.of_bound 1 (.of_forall fun t ↦ by
        rw [Complex.norm_real, one_mul, neg_one_mul])
    · refine Asymptotics.IsBigO.of_bound 1 (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_zero, Real.rpow_zero,
        Real.norm_of_nonneg zero_le_one, one_mul]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt ht))
  have hm (p : ℂ) (hp : 0 < (1 + p).re) :
      MellinConvergent (fun t : ℝ ↦ (t : ℂ) ^ p • g t) (1 : ℝ) :=
    MellinConvergent.cpow_smul.2 (hg_pos hp)
  have hm1 := hm 1 (by norm_num); have hm2 := hm 2 (by norm_num)
  intro k hk; interval_cases k
  · exact hg_pos (by norm_num)
  · exact (hm1.const_smul (-1 : ℂ)).congr_fun (fun t _ ↦ by
      dsimp only [g]
      rw [eulerHomogOp_iterate_one, eulerHomogOp_exp_neg, cpow_one, smul_eq_mul, smul_eq_mul]
      ring) measurableSet_Ioi
  · exact (hasMellin_sub hm2 hm1).1.congr_fun (fun t _ ↦ by
      dsimp only [g]
      rw [eulerHomogOp_iterate_two_exp_neg, cpow_one,
        show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, smul_eq_mul, smul_eq_mul]
      ring) measurableSet_Ioi

/-- Positive non-vacuity witness: `t ↦ (Real.exp (-t) : ℂ)` satisfies `MemKondratievEuler · 1 2`. -/
theorem memKondratievEuler_exp_neg :
    MemKondratievEuler (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) 1 2 := by
  intro k hk; interval_cases k
  · simpa using memLp_pow_mul_exp_neg 0
  · exact (memLp_pow_mul_exp_neg 1).neg.ae_eq
      (.of_forall fun t ↦ by simpa using (eulerHomogOp_exp_neg t).symm)
  · exact ((memLp_pow_mul_exp_neg 2).sub (memLp_pow_mul_exp_neg 1)).ae_eq (.of_forall fun t ↦ by
      dsimp only [Pi.sub_apply]; rw [eulerHomogOp_iterate_two_exp_neg]; ring)

/-- Concrete resolvent evaluation witness on `t ↦ (Real.exp (-t) : ℂ)` at `σ = 1, lam = 0`. -/
theorem mellinPencilResolventCLM_exp_neg : let f : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
    let hf : MemLp f 2 (mellinMeasure 1) := memKondratievEuler_exp_neg.memLp 0 (by omega)
    let hPf : MemLp (radialCornerPencil 0 f) 2 (mellinMeasure 1) :=
      memKondratievEuler_exp_neg.memLp_radialCornerPencil 0
    mellinPencilResolventCLM 1 0 (by norm_num) (hPf.toLp (radialCornerPencil 0 f)) = hf.toLp f :=
  mellinPencilResolventCLM_radialCornerPencil (by norm_num)
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
    mellinConvergent_exp_neg_iterates _ _

/-- Nonzero witness verifying nontrivial action of `MemKondratievEuler` and
`mellinPencilResolventCLM` on `Lp ℂ 2 (mellinMeasure 1)`. -/
theorem exists_memKondratievEuler_resolvent_ne_zero :
    ∃ (f : ℝ → ℂ) (hf : MemLp f 2 (mellinMeasure 1))
      (hPf : MemLp (radialCornerPencil 0 f) 2 (mellinMeasure 1)),
      MemKondratievEuler f 1 2 ∧
      mellinPencilResolventCLM 1 0 (by norm_num) (hPf.toLp (radialCornerPencil 0 f)) =
        hf.toLp f ∧ hf.toLp f ≠ 0 := by
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  let hf : MemLp f 2 (mellinMeasure 1) := memKondratievEuler_exp_neg.memLp 0 (by omega)
  refine ⟨f, hf, memKondratievEuler_exp_neg.memLp_radialCornerPencil 0,
    memKondratievEuler_exp_neg, mellinPencilResolventCLM_exp_neg, fun hzero ↦ ?_⟩
  have hae := ae_mellinMeasure_iff.1
    (hf.coeFn_toLp.symm.trans (hzero ▸ Lp.coeFn_zero ℂ 2 (mellinMeasure 1)))
  exact Complex.ofReal_ne_zero.2 (Real.exp_ne_zero (-1))
    (Measure.eqOn_open_of_ae_eq hae isOpen_Ioi (by fun_prop) continuousOn_const zero_lt_one)

/-- Negative non-tautology witness: `fun _ ↦ 1` does not belong to `MemKondratievEuler · 1 2`. -/
theorem not_memKondratievEuler_const_one : ¬ MemKondratievEuler (fun _ ↦ 1) 1 2 :=
  fun h ↦ not_memLp_two_mellinMeasure_const_one (h.memLp 0 (by omega))

/-- Existential non-tautology witness for `MemKondratievEuler`. -/
theorem exists_not_memKondratievEuler : ∃ f : ℝ → ℂ, ¬ MemKondratievEuler f 1 2 :=
  ⟨fun _ ↦ 1, not_memKondratievEuler_const_one⟩

end Witnesses

end MeasureTheory
