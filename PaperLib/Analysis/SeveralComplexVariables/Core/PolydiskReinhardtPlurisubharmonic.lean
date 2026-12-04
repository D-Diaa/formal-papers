/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Kugelsatz
public import PaperLib.Analysis.SeveralComplexVariables.MixedPartialDeriv
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Analysis.SeveralComplexVariables.ShilovBoundary
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Analysis.Complex.LeviForm
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Figure
import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.HolomorphicPullback
import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Polydisks, Reinhardt Domains, Hartogs Shell Extension, and Plurisubharmonic Functions

This module unifies the core foundations of several complex variables under standard Lean axioms:

1. **Polydisks, Shilov Torus, and Cauchy Estimates**: canonical universe-polymorphic
   `openPolydisk`, `closedPolydisk`, `shilovTorus`, and `polydiskShell`, together with Shilov
   boundary identification (`shilovTorus_eq_shilovBoundary_unit`), strict containment in the
   topological frontier for `n ≥ 2` (`shilovTorus_ssubset_frontier_closedPolydisk`), general-center
   mixed partial derivative formula (`mixedPartialDeriv_eq_factorial_mul_holomorphicTaylorCoeff`),
   and the combined polydisk Cauchy integral, power-series expansion, Cauchy inequalities, and
   Shilov-boundary maximum principle (`polydisk_cauchyIntegral_and_estimates`).
2. **Reinhardt Domains and Logarithmic Convexity**: monomial series convergence domain convexity
   (`monomialSeries_domain_logConvex`), complete Reinhardt logarithmic convexity and holomorphic
   extension (`reinhardtDomain_logConvex_convergence`), and the L-shaped Reinhardt sharpness
   witness in `ℂ²`.
3. **Hartogs Shell Extension on Polydisks**: holomorphic extension from `polydiskShell a r R` to
   `openPolydisk a R` for `n ≥ 2` (`hartogsBallShell_extension_polydisk`, realized explicitly by
   `Complex.hartogsPolydiscExtend`) contrasted with the `n = 1` punctured-disk obstruction
   (`not_hartogsShell_extension_dim_one`).
4. **Plurisubharmonic Functions and the `C²` Levi Criterion**: `IsPlurisubharmonicOn` extending
   `Complex.IsPlurisubharmonicOn`, monotonicity, holomorphic pullback invariance, `log ‖f‖`
   plurisubharmonicity, explicit `ℂ^n` Wirtinger Levi-form identity (`leviForm_eq_wirtingerSum`),
   coordinate-free (`c2_psh_iff_leviForm_nonneg`) and `ℂ^n` Wirtinger
   (`c2_psh_iff_leviForm_posSemidef`) `C²` Levi criteria, and positive/negative witnesses.

## Main declarations

* `ComplexAnalysis.SeveralVariables.openPolydisk`, `closedPolydisk`, `shilovTorus`,
  `polydiskShell`, `shilovTorus_eq_shilovBoundary_unit`,
  `shilovTorus_ssubset_frontier_closedPolydisk`,
  `mixedPartialDeriv_eq_factorial_mul_holomorphicTaylorCoeff`,
  `polydisk_cauchyIntegral_and_estimates`.
* `ComplexAnalysis.SeveralVariables.monomialSeries_domain_logConvex`,
  `reinhardtDomain_logConvex_convergence`,
  `reinhardtDomain_lShaped_extension_sharpness`.
* `ComplexAnalysis.SeveralVariables.hartogsBallShell_extension_polydisk`,
  `hartogsBallShell_extension_polydisk_explicit`, `not_hartogsShell_extension_dim_one`.
* `ComplexAnalysis.SeveralVariables.IsPlurisubharmonicOn`,
  `ComplexAnalysis.SeveralVariables.IsPlurisubharmonicOn.mono`,
  `ComplexAnalysis.SeveralVariables.IsPlurisubharmonicOn.comp_holomorphic`,
  `isPlurisubharmonicOn_log_norm`, `leviForm_eq_wirtingerSum`, `c2_psh_iff_leviForm_nonneg`,
  `c2_psh_iff_leviForm_posSemidef`, `isPlurisubharmonicOn_norm_sq`,
  `not_isPlurisubharmonicOn_neg_norm_sq`, `isPlurisubharmonicOn_log_norm_witness_fin_two`.
-/

namespace ComplexAnalysis.SeveralVariables

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Polydisks, Shilov Torus, and Cauchy Estimates -/

section PolydiskDefs

variable {ι : Type*}

/-- The open polydisk `∏ j, ball (a j) (r j)` in `ι → ℂ` centered at `a` with polyradius `r`. -/
noncomputable def openPolydisk (a : ι → ℂ) (r : ι → ℝ) : Set (ι → ℂ) :=
  Set.univ.pi fun j ↦ Metric.ball (a j) (r j)

/-- Definitional unfolding of `openPolydisk`. -/
theorem openPolydisk_def (a : ι → ℂ) (r : ι → ℝ) :
    openPolydisk a r = Set.univ.pi fun j ↦ Metric.ball (a j) (r j) := by
  rfl

/-- Membership characterization for `openPolydisk`. -/
@[simp, grind =]
theorem mem_openPolydisk_iff {a z : ι → ℂ} {r : ι → ℝ} :
    z ∈ openPolydisk a r ↔ ∀ j, ‖z j - a j‖ < r j := by
  simp [openPolydisk, Metric.mem_ball, dist_eq_norm]

/-- The closed polydisk `∏ j, closedBall (a j) (r j)` in `ι → ℂ`. -/
noncomputable def closedPolydisk (a : ι → ℂ) (r : ι → ℝ) : Set (ι → ℂ) :=
  Set.univ.pi fun j ↦ Metric.closedBall (a j) (r j)

/-- Definitional unfolding of `closedPolydisk`. -/
theorem closedPolydisk_def (a : ι → ℂ) (r : ι → ℝ) :
    closedPolydisk a r = Set.univ.pi fun j ↦ Metric.closedBall (a j) (r j) := by
  rfl

/-- Membership characterization for `closedPolydisk`. -/
@[simp, grind =]
theorem mem_closedPolydisk_iff {a z : ι → ℂ} {r : ι → ℝ} :
    z ∈ closedPolydisk a r ↔ ∀ j, ‖z j - a j‖ ≤ r j := by
  simp [closedPolydisk, Metric.mem_closedBall, dist_eq_norm]

/-- The distinguished boundary (Shilov torus) `∏ j, sphere (a j) (r j)` in `ι → ℂ`. -/
noncomputable def shilovTorus (a : ι → ℂ) (r : ι → ℝ) : Set (ι → ℂ) :=
  Set.univ.pi fun j ↦ Metric.sphere (a j) (r j)

/-- Definitional unfolding of `shilovTorus`. -/
theorem shilovTorus_def (a : ι → ℂ) (r : ι → ℝ) :
    shilovTorus a r = Set.univ.pi fun j ↦ Metric.sphere (a j) (r j) := by
  rfl

/-- Membership characterization for `shilovTorus`. -/
@[simp, grind =]
theorem mem_shilovTorus_iff {a z : ι → ℂ} {r : ι → ℝ} :
    z ∈ shilovTorus a r ↔ ∀ j, ‖z j - a j‖ = r j := by
  simp [shilovTorus]

/-- The polydisk shell `openPolydisk a R \ closedPolydisk a r` in `ι → ℂ`. -/
noncomputable def polydiskShell (a : ι → ℂ) (r R : ι → ℝ) : Set (ι → ℂ) :=
  openPolydisk a R \ closedPolydisk a r

/-- Definitional unfolding of `polydiskShell`. -/
theorem polydiskShell_def (a : ι → ℂ) (r R : ι → ℝ) :
    polydiskShell a r R = openPolydisk a R \ closedPolydisk a r := by
  rfl

/-- Membership characterization for `polydiskShell`. -/
@[simp, grind =]
theorem mem_polydiskShell_iff {a z : ι → ℂ} {r R : ι → ℝ} :
    z ∈ polydiskShell a r R ↔ (∀ j, ‖z j - a j‖ < R j) ∧ ∃ j, r j < ‖z j - a j‖ := by
  simp [polydiskShell]

/-- The open polydisk is open when `ι` is finite. -/
theorem isOpen_openPolydisk [Finite ι] (a : ι → ℂ) (r : ι → ℝ) :
    IsOpen (openPolydisk a r) :=
  isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball

/-- The closed polydisk is closed. -/
theorem isClosed_closedPolydisk (a : ι → ℂ) (r : ι → ℝ) :
    IsClosed (closedPolydisk a r) :=
  isClosed_set_pi fun _ _ ↦ Metric.isClosed_closedBall

/-- The closed polydisk is compact. -/
theorem isCompact_closedPolydisk (a : ι → ℂ) (r : ι → ℝ) :
    IsCompact (closedPolydisk a r) :=
  isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _

/-- The Shilov torus is compact. -/
theorem isCompact_shilovTorus (a : ι → ℂ) (r : ι → ℝ) :
    IsCompact (shilovTorus a r) :=
  isCompact_univ_pi fun _ ↦ isCompact_sphere _ _

/-- The polydisk shell is open when `ι` is finite. -/
theorem isOpen_polydiskShell [Finite ι] (a : ι → ℂ) (r R : ι → ℝ) :
    IsOpen (polydiskShell a r R) :=
  (isOpen_openPolydisk a R).sdiff (isClosed_closedPolydisk a r)

/-- The open polydisk is contained in the closed polydisk. -/
theorem openPolydisk_subset_closedPolydisk (a : ι → ℂ) (r : ι → ℝ) :
    openPolydisk a r ⊆ closedPolydisk a r :=
  Set.pi_mono fun _ _ ↦ Metric.ball_subset_closedBall

/-- The Shilov torus is contained in the closed polydisk. -/
theorem shilovTorus_subset_closedPolydisk (a : ι → ℂ) (r : ι → ℝ) :
    shilovTorus a r ⊆ closedPolydisk a r :=
  Set.pi_mono fun _ _ ↦ Metric.sphere_subset_closedBall

/-- Monotonicity of `openPolydisk` in the polyradius. -/
theorem openPolydisk_mono (a : ι → ℂ) {r R : ι → ℝ} (hrR : ∀ j, r j ≤ R j) :
    openPolydisk a r ⊆ openPolydisk a R :=
  Set.pi_mono fun j _ ↦ Metric.ball_subset_ball (hrR j)

/-- Monotonicity of `closedPolydisk` in the polyradius. -/
theorem closedPolydisk_mono (a : ι → ℂ) {r R : ι → ℝ} (hrR : ∀ j, r j ≤ R j) :
    closedPolydisk a r ⊆ closedPolydisk a R :=
  Set.pi_mono fun j _ ↦ Metric.closedBall_subset_closedBall (hrR j)

/-- When `∀ j, r j < R j`, the closed polydisk of radius `r` lies inside the open polydisk of
radius `R`. -/
theorem closedPolydisk_subset_openPolydisk (a : ι → ℂ) {r R : ι → ℝ} (hrR : ∀ j, r j < R j) :
    closedPolydisk a r ⊆ openPolydisk a R :=
  Set.pi_mono fun j _ ↦ Metric.closedBall_subset_ball (hrR j)

/-- When `∀ j, 0 < r j`, the center `a` lies in `openPolydisk a r`. -/
theorem center_mem_openPolydisk {a : ι → ℂ} {r : ι → ℝ} (hr : ∀ j, 0 < r j) :
    a ∈ openPolydisk a r :=
  mem_openPolydisk_iff.mpr fun j ↦ by simpa using hr j

/-- When `∀ j, 0 ≤ r j`, the center `a` lies in `closedPolydisk a r`. -/
theorem center_mem_closedPolydisk {a : ι → ℂ} {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) :
    a ∈ closedPolydisk a r :=
  mem_closedPolydisk_iff.mpr fun j ↦ by simpa using hr j

/-- The unit Shilov torus coincides with the Shilov boundary of the closed unit polydisc
`Metric.closedBall (0 : ι → ℂ) 1` for every finite index type `ι`. -/
theorem shilovTorus_eq_shilovBoundary_unit [Fintype ι] :
    shilovTorus (0 : ι → ℂ) (fun _ ↦ 1) =
      Complex.shilovBoundary (Metric.closedBall (0 : ι → ℂ) 1) := by
  simpa only [shilovTorus_def, Pi.zero_apply] using
    (Complex.shilovBoundary_closedBall_eq_pi_sphere (ι := ι)).symm

/-- For `n ≥ 2` and `∀ j, 0 < r j`, the `n`-dimensional Shilov torus `shilovTorus a r` is a strict
subset of the `(2n - 1)`-dimensional topological frontier of `closedPolydisk a r`. -/
theorem shilovTorus_ssubset_frontier_closedPolydisk {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℂ) {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) :
    shilovTorus a r ⊂ frontier (closedPolydisk a r) := by
  have hsub : shilovTorus a r ⊆ frontier (closedPolydisk a r) := by
    intro ζ hζ
    have hζ_cl : ζ ∈ closure (closedPolydisk a r) :=
      (isClosed_closedPolydisk a r).closure_eq.symm ▸ shilovTorus_subset_closedPolydisk a r hζ
    have hζ_not_int : ζ ∉ interior (closedPolydisk a r) := by
      rw [closedPolydisk_def, interior_pi_set finite_univ]
      intro h_int
      have h0 : ζ ⟨0, by omega⟩ ∈ interior (closedBall (a ⟨0, by omega⟩) (r ⟨0, by omega⟩)) :=
        h_int ⟨0, by omega⟩ trivial
      rw [interior_closedBall _ (hr _).ne'] at h0
      have hlt := Metric.mem_ball.mp h0
      rw [dist_eq_norm] at hlt
      exact hlt.ne (mem_shilovTorus_iff.mp hζ ⟨0, by omega⟩)
    exact ⟨hζ_cl, hζ_not_int⟩
  refine ⟨hsub, ?_⟩
  let z₀ : Fin n → ℂ := fun j ↦ if j = ⟨0, by omega⟩ then a j + (r j : ℂ) else a j
  have hz₀_cl : z₀ ∈ closedPolydisk a r := mem_closedPolydisk_iff.mpr fun j ↦ by
    dsimp [z₀]
    split_ifs
    · simp [abs_of_pos (hr j)]
    · simp [(hr j).le]
  have hz₀_fr : z₀ ∈ frontier (closedPolydisk a r) := by
    refine ⟨subset_closure hz₀_cl, ?_⟩
    rw [closedPolydisk_def, interior_pi_set finite_univ]
    intro h_int
    have h0 : z₀ ⟨0, by omega⟩ ∈ interior (closedBall (a ⟨0, by omega⟩) (r ⟨0, by omega⟩)) :=
      h_int ⟨0, by omega⟩ trivial
    rw [interior_closedBall _ (hr _).ne'] at h0
    have hlt := Metric.mem_ball.mp h0
    simp [z₀, dist_eq_norm, abs_of_pos (hr _)] at hlt
  intro hfront_sub
  have hz₀_sh : z₀ ∈ shilovTorus a r := hfront_sub hz₀_fr
  have h1 := mem_shilovTorus_iff.mp hz₀_sh ⟨1, by omega⟩
  have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have hz1 : z₀ ⟨1, by omega⟩ = a ⟨1, by omega⟩ := ite_eq_right_iff.mpr fun h ↦ absurd h hne
  rw [hz1, sub_self, norm_zero] at h1
  exact (hr ⟨1, by omega⟩).ne h1

end PolydiskDefs

section CauchyAndTaylor

private lemma coordIteratedDeriv_comp_add_smul {n : ℕ} (a : Fin n → ℂ) {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) (i : Fin n) (m : ℕ) (f : (Fin n → ℂ) → ℂ) (w : Fin n → ℂ) :
    Complex.coordIteratedDeriv i m (fun y ↦ f (fun j ↦ a j + r j * y j)) w =
      ((r i : ℂ) ^ m) * Complex.coordIteratedDeriv i m f (fun j ↦ a j + r j * w j) := by
  rw [Complex.coordIteratedDeriv_apply, Complex.coordIteratedDeriv_apply]
  let g : ℂ → ℂ := fun ζ ↦ f (Function.update (fun j ↦ a j + r j * w j) i ζ)
  have hfun : (fun ζ : ℂ ↦ f (fun j ↦ a j + r j * Function.update w i ζ j)) =
      fun ζ : ℂ ↦ g (a i + r i * ζ) := by
    ext ζ
    congr 1
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]
  have hshift : (fun ζ : ℂ ↦ g (a i + r i * ζ)) =
      fun ζ : ℂ ↦ g ((r i : ℂ) * ζ + a i) := by
    ext ζ; ring_nf
  rw [hfun, hshift]
  have hr_ne : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr i).ne'
  have hcomp : (fun ζ : ℂ ↦ g ((r i : ℂ) * ζ + a i)) =
      fun ζ : ℂ ↦ (fun η : ℂ ↦ g ((r i : ℂ) * η)) (ζ + a i / r i) := by
    ext ζ; congr 1; field_simp [hr_ne]
  have h1 : iteratedDeriv m (fun ζ : ℂ ↦ g ((r i : ℂ) * ζ + a i)) (w i) =
      iteratedDeriv m (fun ζ : ℂ ↦ g ((r i : ℂ) * ζ)) (w i + a i / r i) := by
    rw [hcomp]
    exact congr_fun
      (iteratedDeriv_comp_add_const (n := m) (f := fun η : ℂ ↦ g ((r i : ℂ) * η))
        (s := a i / r i))
      (w i)
  rw [h1, TauCeti.iteratedDeriv_comp_mul_left]
  simp only [smul_eq_mul, g]
  have hpt : (r i : ℂ) * (w i + a i / r i) = a i + r i * w i := by
    field_simp [hr_ne]
    ring
  rw [hpt]

private lemma foldr_coordIteratedDeriv_comp_add_smul {n : ℕ} (a : Fin n → ℂ) {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) :
    ∀ {m : ℕ} (idx : Fin m → Fin n) (ord : Fin m → ℕ) (f : (Fin n → ℂ) → ℂ) (w : Fin n → ℂ),
      Fin.foldr m (fun l g ↦ Complex.coordIteratedDeriv (idx l) (ord l) g)
          (fun y ↦ f (fun j ↦ a j + r j * y j)) w =
        (∏ l : Fin m, (r (idx l) : ℂ) ^ ord l) *
          Fin.foldr m (fun l g ↦ Complex.coordIteratedDeriv (idx l) (ord l) g) f
            (fun j ↦ a j + r j * w j)
  | 0, _, _, _, _ => by simp
  | m + 1, idx, ord, f, w => by
    simp only [Fin.foldr_succ, Fin.prod_univ_succ]
    have ih := foldr_coordIteratedDeriv_comp_add_smul a hr
      (fun l ↦ idx l.succ) (fun l ↦ ord l.succ) f
    have hfun : Fin.foldr m
        (fun l g ↦ Complex.coordIteratedDeriv (idx l.succ) (ord l.succ) g)
        (fun y ↦ f (fun j ↦ a j + r j * y j)) =
        fun y ↦ ((∏ l : Fin m, (r (idx l.succ) : ℂ) ^ ord l.succ) *
          Fin.foldr m (fun l g ↦ Complex.coordIteratedDeriv (idx l.succ) (ord l.succ) g)
            f (fun j ↦ a j + r j * y j)) :=
      funext ih
    rw [hfun]
    have hconst : ∀ (c : ℂ) (h : (Fin n → ℂ) → ℂ) (j : Fin n) (k : ℕ) (z : Fin n → ℂ),
        Complex.coordIteratedDeriv j k (fun y ↦ c * h y) z =
          c * Complex.coordIteratedDeriv j k h z := by
      intro c h j k z
      rw [Complex.coordIteratedDeriv_apply, Complex.coordIteratedDeriv_apply,
        ← iteratedDeriv_const_mul_field]
    rw [hconst, coordIteratedDeriv_comp_add_smul a hr]
    ring

private lemma mixedPartialDeriv_comp_add_smul {n : ℕ} (a : Fin n → ℂ) {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) (k : Fin n → ℕ) (f : (Fin n → ℂ) → ℂ) (w : Fin n → ℂ) :
    Complex.mixedPartialDeriv k (fun y ↦ f (fun j ↦ a j + r j * y j)) w =
      (∏ j : Fin n, (r j : ℂ) ^ k j) *
        Complex.mixedPartialDeriv k f (fun j ↦ a j + r j * w j) := by
  rw [Complex.mixedPartialDeriv_def, Complex.mixedPartialDeriv_def]
  exact foldr_coordIteratedDeriv_comp_add_smul a hr id k f w

private lemma holomorphicTaylorCoeff_comp_add_smul {n : ℕ} (a : Fin n → ℂ) {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) (f : (Fin n → ℂ) → ℂ) (k : Fin n → ℕ) :
    Complex.holomorphicTaylorCoeff (fun y ↦ f (fun j ↦ a j + r j * y j)) 0 k =
      (∏ j : Fin n, (r j : ℂ) ^ k j) * Complex.holomorphicTaylorCoeff f a k := by
  let L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    { toFun := fun y j ↦ r j * y j
      invFun := fun y j ↦ (r j : ℂ)⁻¹ * y j
      map_add' := fun x y ↦ funext fun j ↦ by simp [mul_add]
      map_smul' := fun c x ↦ funext fun j ↦ by simp; ring
      left_inv := fun x ↦ funext fun j ↦ by
        have hne : (r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr j).ne'
        simp [hne]
      right_inv := fun x ↦ funext fun j ↦ by
        have hne : (r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr j).ne'
        simp [hne]
      continuous_toFun := continuous_pi fun j ↦ continuous_const.mul (continuous_apply j)
      continuous_invFun := continuous_pi fun j ↦ continuous_const.mul (continuous_apply j) }
  have hcomp : (fun y ↦ f (fun j ↦ a j + r j * y j)) = (fun x ↦ f (a + x)) ∘ L := rfl
  have hiter : iteratedFDeriv ℂ (∑ j, k j) ((fun x ↦ f (a + x)) ∘ L) 0 =
      (iteratedFDeriv ℂ (∑ j, k j) (fun x ↦ f (a + x)) 0).compContinuousLinearMap
        fun _ ↦ (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := by
    have hL0 : L 0 = 0 := map_zero L
    simpa only [iteratedFDerivWithin_univ, preimage_univ, hL0] using
      L.iteratedFDerivWithin_comp_right (fun x ↦ f (a + x)) uniqueDiffOn_univ
        (mem_univ (L 0)) (∑ j, k j)
  rw [hcomp, Complex.holomorphicTaylorCoeff_def, Complex.holomorphicTaylorCoeff_def, hiter]
  simp only [smul_eq_mul]
  rw [← mul_left_comm]
  apply congr_arg (((∑ j, k j).factorial : ℂ)⁻¹ * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hL_single (m : Fin (∑ j, k j)) :
      (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (Pi.single (c m) 1) =
        (r (c m) : ℂ) • Pi.single (c m) 1 := by
    ext j
    simp only [ContinuousLinearEquiv.coe_coe, Pi.smul_apply, smul_eq_mul, L]
    by_cases hjc : j = c m
    · subst hjc; simp
    · simp [Pi.single_eq_of_ne hjc]
  simp_rw [hL_single]
  rw [ContinuousMultilinearMap.map_smul_univ]
  have hshift : iteratedFDeriv ℂ (∑ j, k j) (fun x ↦ f (a + x)) 0 =
      iteratedFDeriv ℂ (∑ j, k j) f a := by
    simpa only [add_zero] using iteratedFDeriv_comp_add_left (𝕜 := ℂ) (∑ j, k j) a 0
  rw [hshift]
  have hprod : (∏ x : Fin (∑ j, k j), (r (c x) : ℂ)) = ∏ j : Fin n, (r j : ℂ) ^ k j := by
    rw [← Fintype.prod_fiberwise c (fun x ↦ (r (c x) : ℂ))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcard := (Finset.mem_filter.mp hc).2 j
    have hconst : ∀ y : {x // c x = j}, (r (c y.1) : ℂ) = (r j : ℂ) := fun y ↦ by rw [y.2]
    simp_rw [hconst, Finset.prod_const, Finset.card_univ, hcard]
  rw [hprod, smul_eq_mul]

/-- **Mixed partial derivative and Taylor coefficient formula at an arbitrary center `a`**.
Extending `Complex.mixedPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff` by affine
rescaling `y ↦ (a j + r j * y j)_j`, for any function `f` complex differentiable on an open set `U`
containing `openPolydisk a r` with `∀ j, 0 < r j`,
`mixedPartialDeriv k f a = (∏ j, (k j)!) * Complex.holomorphicTaylorCoeff f a k`. -/
theorem mixedPartialDeriv_eq_factorial_mul_holomorphicTaylorCoeff {n : ℕ}
    {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} {a : Fin n → ℂ} {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) (hsub : openPolydisk a r ⊆ U) (hf : DifferentiableOn ℂ f U)
    (k : Fin n → ℕ) :
    Complex.mixedPartialDeriv k f a =
      (∏ j : Fin n, ((k j).factorial : ℂ)) * Complex.holomorphicTaylorCoeff f a k := by
  let g : (Fin n → ℂ) → ℂ := fun y ↦ f (fun j ↦ a j + r j * y j)
  have hg_diff : DifferentiableOn ℂ g (unitPolydisc n) := by
    have hmaps : MapsTo (fun y : Fin n → ℂ ↦ fun j ↦ a j + r j * y j) (unitPolydisc n) U := by
      intro y hy
      refine hsub (mem_openPolydisk_iff.mpr fun j ↦ ?_)
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hr j).le]
      exact mul_lt_of_lt_one_right (hr j) (mem_unitPolydisc_iff.mp hy j)
    refine hf.comp ?_ hmaps
    exact (differentiable_pi.mpr fun j ↦
      (differentiable_const _).add ((differentiable_const _).mul (differentiable_apply j)))
      |>.differentiableOn
  have h0 := Complex.mixedPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hg_diff k
  have hL : Complex.mixedPartialDeriv k g 0 =
      (∏ j : Fin n, (r j : ℂ) ^ k j) * Complex.mixedPartialDeriv k f a := by
    simpa [g] using mixedPartialDeriv_comp_add_smul a hr k f 0
  have hR : Complex.holomorphicTaylorCoeff g 0 k =
      (∏ j : Fin n, (r j : ℂ) ^ k j) * Complex.holomorphicTaylorCoeff f a k := by
    simpa [g] using holomorphicTaylorCoeff_comp_add_smul a hr f k
  rw [hL, hR] at h0
  have hprod_ne : (∏ j : Fin n, (r j : ℂ) ^ k j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hr j).ne')
  exact mul_left_cancel₀ hprod_ne (by linear_combination h0)

private lemma summable_prod_ratio_mul_const {n : ℕ} {q : Fin n → ℝ} (hq₀ : ∀ j, 0 ≤ q j)
    (hq₁ : ∀ j, q j < 1) (C : ℝ) :
    Summable (fun α : Fin n → ℕ ↦ C * ∏ j, q j ^ α j) := by
  have hgeom := TauCeti.hasSum_prod_geometric_of_norm_lt_one (𝕜 := ℝ) (r := q) fun j ↦ by
    rw [Real.norm_of_nonneg (hq₀ j)]
    exact hq₁ j
  exact hgeom.summable.mul_left C

private lemma polydisk_cauchy_summable_norm {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {a : Fin n → ℂ} {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) (hsub : closedPolydisk a r ⊆ U) (hf : DifferentiableOn ℂ f U)
    {M : ℝ} (hM : ∀ ζ ∈ shilovTorus a r, ‖f ζ‖ ≤ M) {z : Fin n → ℂ}
    (hz : z ∈ openPolydisk a r) :
    Summable (fun α : Fin n → ℕ ↦
      ‖(∏ j, (z j - a j) ^ α j) * Complex.holomorphicTaylorCoeff f a α‖) := by
  have hcauchy : ∀ α : Fin n → ℕ,
      ‖Complex.holomorphicTaylorCoeff f a α‖ ≤ M * ∏ j, (r j)⁻¹ ^ α j :=
    fun α ↦ Complex.norm_holomorphicTaylorCoeff_le hU hf hr hsub hM α
  have hMaj : ∀ α : Fin n → ℕ,
      ‖(∏ j, (z j - a j) ^ α j) * Complex.holomorphicTaylorCoeff f a α‖ ≤
        (max M 0) * ∏ j, (‖z j - a j‖ / r j) ^ α j := by
    intro α
    rw [norm_mul, norm_prod]
    have hM0 : M ≤ max M 0 := le_max_left _ _
    have hle : ‖Complex.holomorphicTaylorCoeff f a α‖ ≤ max M 0 * ∏ j, (r j)⁻¹ ^ α j :=
      (hcauchy α).trans (mul_le_mul_of_nonneg_right hM0
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (inv_nonneg.mpr (hr j).le) _))
    calc
      (∏ j, ‖(z j - a j) ^ α j‖) * ‖Complex.holomorphicTaylorCoeff f a α‖
          ≤ (∏ j, ‖z j - a j‖ ^ α j) * (max M 0 * ∏ j, (r j)⁻¹ ^ α j) := by
            simp only [norm_pow]
            exact mul_le_mul_of_nonneg_left hle
              (Finset.prod_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) _)
      _ = max M 0 * ∏ j, (‖z j - a j‖ / r j) ^ α j := by
            rw [mul_left_comm, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← mul_pow, div_eq_mul_inv]
  have hgeom : Summable (fun α : Fin n → ℕ ↦ (max M 0) * ∏ j, (‖z j - a j‖ / r j) ^ α j) :=
    summable_prod_ratio_mul_const
      (fun j ↦ div_nonneg (norm_nonneg _) (hr j).le)
      (fun j ↦ (div_lt_one (hr j)).mpr (mem_openPolydisk_iff.mp hz j))
      (max M 0)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hMaj hgeom

private lemma polydisk_cauchy_tendstoUniformlyOn {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {a : Fin n → ℂ} {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) (hsub : closedPolydisk a r ⊆ U) (hf : DifferentiableOn ℂ f U)
    {M : ℝ} (hM : ∀ ζ ∈ shilovTorus a r, ‖f ζ‖ ≤ M) {ρ : Fin n → ℝ}
    (hρ0 : ∀ j, 0 ≤ ρ j) (hρr : ∀ j, ρ j < r j) :
    TendstoUniformlyOn
      (fun s : Finset (Fin n → ℕ) ↦ fun z ↦
        ∑ α ∈ s, (∏ j, (z j - a j) ^ α j) * Complex.holomorphicTaylorCoeff f a α)
      f atTop (closedPolydisk a ρ) := by
  have hcauchy : ∀ α : Fin n → ℕ,
      ‖Complex.holomorphicTaylorCoeff f a α‖ ≤ M * ∏ j, (r j)⁻¹ ^ α j :=
    fun α ↦ Complex.norm_holomorphicTaylorCoeff_le hU hf hr hsub hM α
  let u₀ : (Fin n → ℕ) → ℝ := fun α ↦ (max M 0) * ∏ j, (ρ j / r j) ^ α j
  have hu₀_sum : Summable u₀ :=
    summable_prod_ratio_mul_const
      (fun j ↦ div_nonneg (hρ0 j) (hr j).le)
      (fun j ↦ (div_lt_one (hr j)).mpr (hρr j))
      (max M 0)
  have hbound : ∀ α : Fin n → ℕ, ∀ z ∈ closedPolydisk a ρ,
      ‖(∏ j, (z j - a j) ^ α j) * Complex.holomorphicTaylorCoeff f a α‖ ≤ u₀ α := by
    intro α z hz
    have hzr : ∀ j, ‖z j - a j‖ ≤ ρ j := mem_closedPolydisk_iff.mp hz
    rw [norm_mul, norm_prod]
    have hM0 : M ≤ max M 0 := le_max_left _ _
    have hle : ‖Complex.holomorphicTaylorCoeff f a α‖ ≤ max M 0 * ∏ j, (r j)⁻¹ ^ α j :=
      (hcauchy α).trans (mul_le_mul_of_nonneg_right hM0
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (inv_nonneg.mpr (hr j).le) _))
    calc
      (∏ j, ‖(z j - a j) ^ α j‖) * ‖Complex.holomorphicTaylorCoeff f a α‖
          ≤ (∏ j, ρ j ^ α j) * (max M 0 * ∏ j, (r j)⁻¹ ^ α j) := by
            refine mul_le_mul ?_ hle (norm_nonneg _)
              (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hρ0 j) _)
            refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hzr j) _
      _ = u₀ α := by
            dsimp [u₀]
            rw [mul_left_comm, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← mul_pow, div_eq_mul_inv]
  have htsum_unif := tendstoUniformlyOn_tsum hu₀_sum hbound
  refine htsum_unif.congr_right fun z hz ↦ ?_
  exact (Complex.hasSum_holomorphicTaylorCoeff hU hf hr hsub
    (closedPolydisk_subset_openPolydisk a hρr hz)).tsum_eq

/-- **Cauchy integral formula, power-series expansion, Cauchy estimates, and Shilov maximum
principle on a polydisk.** -/
theorem polydisk_cauchyIntegral_and_estimates {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {a : Fin n → ℂ} {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) (hsub : closedPolydisk a r ⊆ U) (hf : DifferentiableOn ℂ f U)
    {M : ℝ} (hM : ∀ ζ ∈ shilovTorus a r, ‖f ζ‖ ≤ M) :
    (∀ z ∈ openPolydisk a r,
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n •
        (∯ ζ in T(a, r), (∏ j, (ζ j - z j))⁻¹ • f ζ) = f z) ∧
    (∀ z ∈ openPolydisk a r,
      HasSum (fun α : Fin n → ℕ ↦ (∏ j, (z j - a j) ^ α j) * Complex.holomorphicTaylorCoeff f a α)
        (f z) ∧
      Summable (fun α : Fin n → ℕ ↦
        ‖(∏ j, (z j - a j) ^ α j) * Complex.holomorphicTaylorCoeff f a α‖)) ∧
    (∀ ρ : Fin n → ℝ, (∀ j, 0 ≤ ρ j) → (∀ j, ρ j < r j) →
      TendstoUniformlyOn
        (fun s : Finset (Fin n → ℕ) ↦ fun z ↦
          ∑ α ∈ s, (∏ j, (z j - a j) ^ α j) * Complex.holomorphicTaylorCoeff f a α)
        f atTop (closedPolydisk a ρ)) ∧
    (∀ α : Fin n → ℕ, ‖Complex.holomorphicTaylorCoeff f a α‖ ≤ M * ∏ j, (r j)⁻¹ ^ α j) ∧
    (∀ α : Fin n → ℕ, ‖Complex.mixedPartialDeriv α f a‖ ≤
      (∏ j, ((α j).factorial : ℝ)) * M * ∏ j, (r j)⁻¹ ^ α j) ∧
    (∀ z ∈ closedPolydisk a r, ‖f z‖ ≤ M) := by
  have hfc : DifferentiableOn ℂ f (univ.pi fun j ↦ closedBall (a j) (r j)) := hf.mono hsub
  have hcauchy_coeff : ∀ α : Fin n → ℕ,
      ‖Complex.holomorphicTaylorCoeff f a α‖ ≤ M * ∏ j, (r j)⁻¹ ^ α j :=
    fun α ↦ Complex.norm_holomorphicTaylorCoeff_le hU hf hr hsub hM α
  refine ⟨?_, ?_, ?_, hcauchy_coeff, ?_, ?_⟩
  · intro z hz
    rw [hfc.torusIntegral_prod_sub_inv_smul hz, smul_smul, ← mul_pow,
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_pow, one_smul]
  · intro z hz
    exact ⟨by simpa only [smul_eq_mul] using Complex.hasSum_holomorphicTaylorCoeff hU hf hr hsub hz,
      polydisk_cauchy_summable_norm hU hr hsub hf hM hz⟩
  · intro ρ hρ0 hρr
    exact polydisk_cauchy_tendstoUniformlyOn hU hr hsub hf hM hρ0 hρr
  · intro α
    have hmpd := mixedPartialDeriv_eq_factorial_mul_holomorphicTaylorCoeff hr
      ((openPolydisk_subset_closedPolydisk a r).trans hsub) hf α
    rw [hmpd, norm_mul, norm_prod]
    have hfac : (∏ j : Fin n, ‖((α j).factorial : ℂ)‖) = ∏ j : Fin n, ((α j).factorial : ℝ) :=
      Finset.prod_congr rfl fun j _ ↦ by simp
    rw [hfac, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcauchy_coeff α)
      (Finset.prod_nonneg fun j _ ↦ Nat.cast_nonneg _)
  · intro z hz
    exact Complex.norm_le_of_forall_mem_pi_sphere_of_differentiableOn hr hf hsub hM hz

end CauchyAndTaylor

/-! ### 2. Reinhardt Domains and Logarithmic Convexity -/

section ReinhardtDomains

/-- **Bochner's theorem on monomial convergence domains**: for any Banach-valued coefficient family
`c : (ι → ℕ) → E`, the open domain of absolute convergence `Complex.monomialConvDomain c` is
open, complete Reinhardt, and logarithmically convex, and the sum of the series is complex
differentiable on `Complex.monomialConvDomain c`. -/
theorem monomialSeries_domain_logConvex {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (c : (ι → ℕ) → E) :
    IsOpen (Complex.monomialConvDomain c) ∧
      Complex.IsCompleteReinhardt (Complex.monomialConvDomain c) ∧
      Complex.IsLogConvex (Complex.monomialConvDomain c) ∧
      (∀ z ∈ Complex.monomialConvDomain c,
        Summable (fun α : ι → ℕ ↦ ‖(∏ j, z j ^ α j) • c α‖)) ∧
      DifferentiableOn ℂ (fun z : ι → ℂ ↦ ∑' α : ι → ℕ, (∏ j, z j ^ α j) • c α)
        (Complex.monomialConvDomain c) :=
  ⟨Complex.isOpen_monomialConvDomain c,
    Complex.isCompleteReinhardt_monomialConvDomain c,
    Complex.isLogConvex_monomialConvDomain c,
    fun _ hz ↦ Complex.summable_norm_of_mem_monomialConvDomain hz,
    Complex.differentiableOn_tsum_monomialConvDomain c⟩

/-- **Logarithmic convexity and forced extension of holomorphic functions on complete Reinhardt
domains**: for any open nonempty complete Reinhardt domain `U ⊆ Fin n → ℂ` and any Banach-valued
holomorphic function `f : (Fin n → ℂ) → E` on `U`, the domain of absolute convergence of the
origin Taylor series `Complex.monomialConvDomain (Complex.holomorphicTaylorCoeff f 0)` is
complete Reinhardt and logarithmically convex, contains `Complex.logReinhardtHull U`, gives a
globally convergent holomorphic monomial series on `Complex.monomialConvDomain` agreeing with `f`
on `U`, and uniquely characterizes every holomorphic extension of `f` to
`Complex.logReinhardtHull U`. -/
theorem reinhardtDomain_logConvex_convergence {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set (Fin n → ℂ)} (hne : U.Nonempty)
    (hU_open : IsOpen U) (hU_comp : Complex.IsCompleteReinhardt U) {f : (Fin n → ℂ) → E}
    (hf : DifferentiableOn ℂ f U) :
    Complex.IsCompleteReinhardt (Complex.monomialConvDomain (Complex.holomorphicTaylorCoeff f 0)) ∧
      Complex.IsLogConvex (Complex.monomialConvDomain (Complex.holomorphicTaylorCoeff f 0)) ∧
      Complex.logReinhardtHull U ⊆
        Complex.monomialConvDomain (Complex.holomorphicTaylorCoeff f 0) ∧
      (∀ z ∈ Complex.monomialConvDomain (Complex.holomorphicTaylorCoeff f 0),
        Summable (fun α : Fin n → ℕ ↦
          ‖(∏ j, z j ^ α j) • Complex.holomorphicTaylorCoeff f 0 α‖)) ∧
      DifferentiableOn ℂ
        (fun z : Fin n → ℂ ↦
          ∑' α : Fin n → ℕ, (∏ j, z j ^ α j) • Complex.holomorphicTaylorCoeff f 0 α)
        (Complex.monomialConvDomain (Complex.holomorphicTaylorCoeff f 0)) ∧
      Set.EqOn
        (fun z : Fin n → ℂ ↦
          ∑' α : Fin n → ℕ, (∏ j, z j ^ α j) • Complex.holomorphicTaylorCoeff f 0 α)
        f U ∧
      ∀ F : (Fin n → ℂ) → E, DifferentiableOn ℂ F (Complex.logReinhardtHull U) →
        Set.EqOn F f U →
        Set.EqOn F
          (fun z : Fin n → ℂ ↦
            ∑' α : Fin n → ℕ, (∏ j, z j ^ α j) • Complex.holomorphicTaylorCoeff f 0 α)
          (Complex.logReinhardtHull U) := by
  have hcomp := Complex.isCompleteReinhardt_monomialConvDomain (Complex.holomorphicTaylorCoeff f 0)
  have hlog := Complex.isLogConvex_monomialConvDomain (Complex.holomorphicTaylorCoeff f 0)
  have hhull := Complex.logReinhardtHull_subset_monomialConvDomain hU_open hU_comp hf
  have hsum : ∀ z ∈ Complex.monomialConvDomain (Complex.holomorphicTaylorCoeff f 0),
      Summable (fun α : Fin n → ℕ ↦
        ‖(∏ j, z j ^ α j) • Complex.holomorphicTaylorCoeff f 0 α‖) :=
    fun _ hz ↦ Complex.summable_norm_of_mem_monomialConvDomain hz
  have hdiff := Complex.differentiableOn_tsum_monomialConvDomain
    (Complex.holomorphicTaylorCoeff f 0)
  have heq := Complex.eqOn_tsum_holomorphicTaylorCoeff_of_isCompleteReinhardt hU_open hU_comp hf
  refine ⟨hcomp, hlog, hhull, hsum, hdiff, heq, fun F hF hFU ↦ ?_⟩
  exact Complex.eqOn_logReinhardtHull_of_differentiableOn hne hU_open hU_comp.isReinhardt hF
    (hdiff.mono hhull) (hFU.trans heq.symm)

/-- **Sharpness witness on Hartogs's L-shaped Reinhardt domain**: for `0 < r < R`,
`Complex.lShapedReinhardt r R` is not logarithmically convex (`U` is strictly contained in
`Complex.logReinhardtHull U`), yet every holomorphic function `f` on `Complex.lShapedReinhardt r R`
extends uniquely to `Complex.logReinhardtHull (Complex.lShapedReinhardt r R)`. -/
theorem reinhardtDomain_lShaped_extension_sharpness {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : (Fin 2 → ℂ) → E} (hf : DifferentiableOn ℂ f (Complex.lShapedReinhardt r R)) :
    ¬ Complex.IsLogConvex (Complex.lShapedReinhardt r R) ∧
      (fun _ : Fin 2 ↦ (((r + Real.sqrt (r * R)) / 2 : ℝ) : ℂ)) ∈
        Complex.logReinhardtHull (Complex.lShapedReinhardt r R) \ Complex.lShapedReinhardt r R ∧
      ∃ F : (Fin 2 → ℂ) → E,
        DifferentiableOn ℂ F (Complex.logReinhardtHull (Complex.lShapedReinhardt r R)) ∧
        Set.EqOn F f (Complex.lShapedReinhardt r R) ∧
        ∀ G : (Fin 2 → ℂ) → E,
          DifferentiableOn ℂ G (Complex.logReinhardtHull (Complex.lShapedReinhardt r R)) →
          Set.EqOn G f (Complex.lShapedReinhardt r R) →
          Set.EqOn G F (Complex.logReinhardtHull (Complex.lShapedReinhardt r R)) :=
  ⟨Complex.not_isLogConvex_lShapedReinhardt hr hrR,
    Complex.diagPoint_mem_logReinhardtHull_diff_lShapedReinhardt hr hrR,
    Complex.existsUnique_differentiableOn_logReinhardtHull_lShapedReinhardt hr hrR hf⟩

end ReinhardtDomains

/-! ### 3. Hartogs Shell Extension on Polydisks -/

section HartogsShell

/-- **Explicit Hartogs shell extension on polydisks (`n ≥ 2`)**: the Cauchy integral operator
`Complex.hartogsPolydiscExtend a r R (closedPolydisk a r) f` extends any Banach-valued
holomorphic function `f` on `polydiskShell a r R` uniquely to a holomorphic function on
`openPolydisk a R`. -/
theorem hartogsBallShell_extension_polydisk_explicit {n : ℕ} (hn : 2 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (a : Fin n → ℂ) {r R : Fin n → ℝ} (hr : ∀ j, 0 < r j) (hrR : ∀ j, r j < R j)
    {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (polydiskShell a r R)) :
    let F := Complex.hartogsPolydiscExtend a r R (closedPolydisk a r) f
    DifferentiableOn ℂ F (openPolydisk a R) ∧
      Set.EqOn F f (polydiskShell a r R) ∧
      ∀ G : (Fin n → ℂ) → E, DifferentiableOn ℂ G (openPolydisk a R) →
        Set.EqOn G f (polydiskShell a r R) → Set.EqOn G F (openPolydisk a R) := by
  have hn1 : 1 ≤ n := by omega
  have hr0 : ∀ j, 0 ≤ r j := fun j ↦ (hr j).le
  have hUo : IsOpen (openPolydisk a R) := isOpen_openPolydisk a R
  have hKc : IsClosed (closedPolydisk a r) := isClosed_closedPolydisk a r
  have hconn : IsConnected (openPolydisk a R \ closedPolydisk a r) :=
    Complex.isConnected_pi_ball_diff_pi_closedBall hn1 hr0 hrR
  have hdiff : DifferentiableOn ℂ
      (Complex.hartogsPolydiscExtend a r R (closedPolydisk a r) f) (openPolydisk a R) :=
    Complex.differentiableOn_hartogsPolydiscExtend hn hUo hr0 hrR subset_rfl hKc subset_rfl
      hconn hf
  have heq : Set.EqOn (Complex.hartogsPolydiscExtend a r R (closedPolydisk a r) f) f
      (polydiskShell a r R) :=
    Complex.eqOn_hartogsPolydiscExtend_sdiff a r R (openPolydisk a R) (closedPolydisk a r) f
  refine ⟨hdiff, heq, fun G hGd hGf ↦ ?_⟩
  exact Complex.eqOn_of_differentiableOn_of_eqOn_sdiff hUo hrR subset_rfl hKc subset_rfl
    hconn.nonempty hdiff hGd heq hGf

/-- **Hartogs's ball-shell extension theorem on polydisks (`n ≥ 2`)**: every Banach-valued
holomorphic function on `polydiskShell a r R` extends uniquely to a holomorphic function on
`openPolydisk a R`. -/
theorem hartogsBallShell_extension_polydisk {n : ℕ} (hn : 2 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a : Fin n → ℂ} {r R : Fin n → ℝ} (hr : ∀ j, 0 < r j) (hrR : ∀ j, r j < R j)
    {f : (Fin n → ℂ) → E} (hf : DifferentiableOn ℂ f (polydiskShell a r R)) :
    ∃ F : (Fin n → ℂ) → E,
      DifferentiableOn ℂ F (openPolydisk a R) ∧
      Set.EqOn F f (polydiskShell a r R) ∧
      ∀ G : (Fin n → ℂ) → E, DifferentiableOn ℂ G (openPolydisk a R) →
        Set.EqOn G f (polydiskShell a r R) → Set.EqOn G F (openPolydisk a R) :=
  ⟨Complex.hartogsPolydiscExtend a r R (closedPolydisk a r) f,
    hartogsBallShell_extension_polydisk_explicit hn a hr hrR hf⟩

/-- **Dimension-one obstruction to Hartogs shell extension**: for `0 < r < R`, the function
`z ↦ (z 0)⁻¹` is holomorphic on the 1-dimensional shell `polydiskShell 0 (fun _ ↦ r) (fun _ ↦ R)`
but admits no holomorphic extension to `openPolydisk 0 (fun _ ↦ R)`. -/
theorem not_hartogsShell_extension_dim_one {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ (z 0)⁻¹)
        (polydiskShell (0 : Fin 1 → ℂ) (fun _ ↦ r) (fun _ ↦ R)) ∧
      ¬ ∃ F : (Fin 1 → ℂ) → ℂ,
        DifferentiableOn ℂ F (openPolydisk (0 : Fin 1 → ℂ) (fun _ ↦ R)) ∧
        Set.EqOn F (fun z : Fin 1 → ℂ ↦ (z 0)⁻¹)
          (polydiskShell (0 : Fin 1 → ℂ) (fun _ ↦ r) (fun _ ↦ R)) := by
  have hdiff : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ (z 0)⁻¹)
      (polydiskShell (0 : Fin 1 → ℂ) (fun _ ↦ r) (fun _ ↦ R)) := by
    refine (differentiable_apply 0).differentiableOn.inv fun z hz hz0 ↦ ?_
    obtain ⟨_, j, hj⟩ := mem_polydiskShell_iff.mp hz
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    simp only [Pi.zero_apply, sub_zero, hz0, norm_zero] at hj
    linarith
  refine ⟨hdiff, ?_⟩
  rintro ⟨F, hFd, hFeq⟩
  let ρ : ℝ := (r + R) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := hr.trans hrρ
  let z₀ : Fin 1 → ℂ := fun _ ↦ (ρ : ℂ)
  have hz₀_shell : z₀ ∈ polydiskShell (0 : Fin 1 → ℂ) (fun _ ↦ r) (fun _ ↦ R) := by
    refine mem_polydiskShell_iff.mpr ⟨fun _ ↦ ?_, 0, ?_⟩
    · simpa [z₀, Real.norm_of_nonneg hρ_pos.le] using hρR
    · simpa [z₀, Real.norm_of_nonneg hρ_pos.le] using hrρ
  have hprod : ∀ z ∈ openPolydisk (0 : Fin 1 → ℂ) (fun _ ↦ R), z 0 * F z = 1 := by
    let G : (Fin 1 → ℂ) → ℂ := fun z ↦ z 0 * F z
    have hOpen : IsOpen (openPolydisk (0 : Fin 1 → ℂ) (fun _ ↦ R)) :=
      isOpen_openPolydisk _ _
    have hGa : AnalyticOnNhd ℂ G (openPolydisk (0 : Fin 1 → ℂ) (fun _ ↦ R)) :=
      (((differentiable_apply 0).differentiableOn.mul hFd).analyticOnNhd_of_finiteDimensional
        hOpen)
    have hOne : AnalyticOnNhd ℂ (fun _ : Fin 1 → ℂ ↦ (1 : ℂ))
        (openPolydisk (0 : Fin 1 → ℂ) (fun _ ↦ R)) :=
      fun _ _ ↦ analyticAt_const
    have hPreconn : IsPreconnected (openPolydisk (0 : Fin 1 → ℂ) (fun _ ↦ R)) :=
      isPreconnected_univ_pi fun _ ↦ (convex_ball _ _).isPreconnected
    have hz₀_open : z₀ ∈ openPolydisk (0 : Fin 1 → ℂ) (fun _ ↦ R) := hz₀_shell.1
    have hEv : G =ᶠ[𝓝 z₀] fun _ ↦ (1 : ℂ) := by
      filter_upwards [(isOpen_polydiskShell _ _ _).mem_nhds hz₀_shell] with z hz
      have hznz : z 0 ≠ 0 := by
        intro h0
        obtain ⟨_, j, hj⟩ := mem_polydiskShell_iff.mp hz
        have hj0 : j = 0 := Subsingleton.elim j 0
        subst hj0
        simp only [Pi.zero_apply, sub_zero, h0, norm_zero] at hj
        linarith
      simp only [G, hFeq hz, mul_inv_cancel₀ hznz]
    exact hGa.eqOn_of_preconnected_of_eventuallyEq hOne hPreconn hz₀_open hEv
  have h0_mem : (0 : Fin 1 → ℂ) ∈ openPolydisk (0 : Fin 1 → ℂ) (fun _ ↦ R) :=
    center_mem_openPolydisk fun _ ↦ hr.trans hrR
  have hcontra := hprod 0 h0_mem
  simp at hcontra

end HartogsShell

/-! ### 4. Plurisubharmonic Functions and the `C²` Levi Criterion -/

section Plurisubharmonic

/-- Plurisubharmonicity on `U ⊆ V`, directly wrapping the canonical
`Complex.IsPlurisubharmonicOn` predicate. -/
abbrev IsPlurisubharmonicOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (u : V → EReal) (U : Set V) : Prop :=
  Complex.IsPlurisubharmonicOn u U

/-- Definitional unfolding of `IsPlurisubharmonicOn`. -/
theorem isPlurisubharmonicOn_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (u : V → EReal) (U : Set V) :
    IsPlurisubharmonicOn u U = Complex.IsPlurisubharmonicOn u U := by
  rfl

/-- Equivalence characterization of `IsPlurisubharmonicOn`. -/
theorem isPlurisubharmonicOn_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {u : V → EReal} {U : Set V} :
    IsPlurisubharmonicOn u U ↔ Complex.IsPlurisubharmonicOn u U :=
  Iff.rfl

/-- Restriction of a plurisubharmonic function to a subset remains plurisubharmonic. -/
theorem IsPlurisubharmonicOn.mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {u : V → EReal} {U U' : Set V} (hu : IsPlurisubharmonicOn u U) (hsub : U' ⊆ U) :
    IsPlurisubharmonicOn u U' :=
  Complex.IsPlurisubharmonicOn.mono hu hsub

/-- Holomorphic pullback invariance of plurisubharmonicity. -/
theorem IsPlurisubharmonicOn.comp_holomorphic {W V : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {u : V → EReal} {U : Set V} {U₀ : Set W} {f : W → V} (hU₀ : IsOpen U₀) (hU : IsOpen U)
    (hu : IsPlurisubharmonicOn u U) (hf : DifferentiableOn ℂ f U₀) (hmaps : MapsTo f U₀ U) :
    IsPlurisubharmonicOn (fun z ↦ u (f z)) U₀ :=
  Complex.IsPlurisubharmonicOn.comp_differentiableOn hU₀ hU hu hf hmaps

/-- For any holomorphic function `f : V → ℂ` on an open set `U`, `z ↦ log ‖f z‖` (encoded as
`ENNReal.log (ENNReal.ofReal ‖f z‖)`) is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_log_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} {U : Set V} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    IsPlurisubharmonicOn (fun z ↦ ENNReal.log (ENNReal.ofReal ‖f z‖)) U :=
  Complex.isPlurisubharmonicOn_log_ofReal_norm hU hf

/-- On `Fin n → ℂ`, the Levi form `TauCeti.leviForm u z w w` of a `C²` real function `u` agrees
with the mixed Wirtinger Hessian quadratic sum
`∑ j, ∑ k, w j * conj (w k) * ∂²u / ∂z_j ∂(conj z_k)`. -/
theorem leviForm_eq_wirtingerSum {n : ℕ} {u : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hu : ContDiffAt ℝ 2 u z) (w : Fin n → ℂ) :
    TauCeti.leviForm u z w w =
      ∑ j : Fin n, ∑ k : Fin n,
        w j * (starRingEnd ℂ) (w k) *
          TauCeti.wirtingerDeriv
            (fun y ↦ TauCeti.conjWirtingerDeriv (fun ζ ↦ (u ζ : ℂ)) y (Pi.single k 1))
            z (Pi.single j 1) := by
  let b := Pi.basisFun ℂ (Fin n)
  have hsum := TauCeti.sum_wirtingerDeriv_conjWirtingerDeriv_eq_hessianQuadraticForm hu b w
  rw [← TauCeti.leviForm_apply_self hu w] at hsum
  refine hsum.symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp [b, Pi.basisFun_repr]

/-- **Coordinate-free `C²` Levi criterion**: on any open subset `Ω` of a complex normed space `V`,
a `C²` real function `u : V → ℝ` is plurisubharmonic on `Ω` if and only if
`0 ≤ (TauCeti.leviForm u z w w).re` for all `z ∈ Ω` and `w : V`. -/
theorem c2_psh_iff_leviForm_nonneg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Ω : Set V} (hΩ : IsOpen Ω) {u : V → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω ↔
      ∀ z ∈ Ω, ∀ w : V, 0 ≤ (TauCeti.leviForm u z w w).re :=
  Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hΩ hu

/-- **Explicit `ℂ^n` Wirtinger `C²` Levi criterion**: for `u : (Fin n → ℂ) → ℝ` of class `C²` on
an open set `Ω ⊆ Fin n → ℂ`, `u` is plurisubharmonic on `Ω` if and only if its complex Hessian
(Levi matrix) `(∂²u / ∂z_j ∂(conj z_k))` is positive semidefinite at every `z ∈ Ω`. -/
theorem c2_psh_iff_leviForm_posSemidef {n : ℕ} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    {u : (Fin n → ℂ) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω ↔
      ∀ z ∈ Ω, ∀ w : Fin n → ℂ,
        0 ≤ (∑ j : Fin n, ∑ k : Fin n,
          w j * (starRingEnd ℂ) (w k) *
            TauCeti.wirtingerDeriv
              (fun y ↦ TauCeti.conjWirtingerDeriv (fun ζ ↦ (u ζ : ℂ)) y (Pi.single k 1))
              z (Pi.single j 1)).re := by
  rw [c2_psh_iff_leviForm_nonneg hΩ hu]
  refine ⟨fun h z hz w ↦ ?_, fun h z hz w ↦ ?_⟩
  · simpa only [← leviForm_eq_wirtingerSum (hu.contDiffAt (hΩ.mem_nhds hz)) w] using h z hz w
  · simpa only [leviForm_eq_wirtingerSum (hu.contDiffAt (hΩ.mem_nhds hz)) w] using h z hz w

/-- Positive witness: on any open subset `Ω` of a complex inner product space `E`, `z ↦ ‖z‖ ^ 2`
is plurisubharmonic on `Ω`. -/
theorem isPlurisubharmonicOn_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Ω : Set E} (hΩ : IsOpen Ω) :
    IsPlurisubharmonicOn (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) Ω := by
  refine (c2_psh_iff_leviForm_nonneg hΩ (contDiff_norm_sq ℂ).contDiffOn).2 fun z _ w ↦ ?_
  rw [TauCeti.leviForm_norm_sq, innerₛₗ_apply_apply]
  have hre : (inner ℂ w w).re = ‖w‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) w
  rw [hre]
  exact sq_nonneg ‖w‖

/-- Negative witness: on any nonempty open subset `Ω` of a nontrivial complex inner product space
`E`, `z ↦ -‖z‖ ^ 2` fails to be plurisubharmonic on `Ω`. -/
theorem not_isPlurisubharmonicOn_neg_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ IsPlurisubharmonicOn (fun z : E ↦ ((-‖z‖ ^ 2 : ℝ) : EReal)) Ω :=
  Complex.not_isPlurisubharmonicOn_neg_norm_sq hΩ hne

/-- Concrete holomorphic logarithmic-norm plurisubharmonicity witness on `ℂ²`:
`z ↦ log ‖z 0 ^ 2 - z 1‖` is plurisubharmonic on `Fin 2 → ℂ`. -/
theorem isPlurisubharmonicOn_log_norm_witness_fin_two :
    IsPlurisubharmonicOn (fun z : Fin 2 → ℂ ↦ ENNReal.log (ENNReal.ofReal ‖z 0 ^ 2 - z 1‖))
      Set.univ := by
  have hdiff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 0 ^ 2 - z 1) :=
    ((differentiable_apply 0).pow 2).sub (differentiable_apply 1)
  exact isPlurisubharmonicOn_log_norm isOpen_univ hdiff.differentiableOn

end Plurisubharmonic

end

end ComplexAnalysis.SeveralVariables
