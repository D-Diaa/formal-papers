module

public import PaperLib.Analysis.FractionalCalculus.FractalCurve.Derivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parvate–Gangal $F^\alpha$-Calculus on Fractal Subsets of $\mathbb{R}$

This module develops Parvate–Gangal (2009) $F^\alpha$-calculus on fractal subsets
$F \subseteq \mathbb{R}$, building on
`PaperLib.Analysis.FractionalCalculus.FractalCurve.Derivative`:

1. **Flag function, set $\alpha$-mass, $\gamma$-dimension, and staircase function**:
   `PaperLib.FractalCurveCalculus.flagFunction`, `PaperLib.FractalCurveCalculus.setSigmaAlpha`,
   `PaperLib.FractalCurveCalculus.setGammaDelta`,
   `PaperLib.FractalCurveCalculus.HasFractalSetMass`,
   `PaperLib.FractalCurveCalculus.fractalSetMass`,
   `PaperLib.FractalCurveCalculus.HasInfiniteFractalSetMass`,
   `PaperLib.FractalCurveCalculus.setGammaDimInf`, `PaperLib.FractalCurveCalculus.setGammaDimSup`,
   `PaperLib.FractalCurveCalculus.IsCriticalSetGammaDim`, and
   `PaperLib.FractalCurveCalculus.setStaircase`, with the full-line critical $\gamma$-dimension
   $\dim_\gamma(\mathbb{R}) = 1$ and $S_{\mathbb{R}}^1(x) = x - a_0$.
2. **Set $F^\alpha$-differentiation**:
   `PaperLib.FractalCurveCalculus.HasFDerivSetAt` and `PaperLib.FractalCurveCalculus.fDerivSet`
   specializing `PaperLib.FractalCurveCalculus.HasFDerivCurveAt` and
   `PaperLib.FractalCurveCalculus.fDerivCurve` to $X = E = \mathbb{R}$, together with linearity
   rules, staircase chain rule, and equivalence with classical `HasDerivAt` on $\mathbb{R}$ at
   $\alpha = 1$.
3. **Set Darboux $F^\alpha$-integration and Fundamental Theorems**:
   `PaperLib.FractalCurveCalculus.lowerSetFIntegral`,
   `PaperLib.FractalCurveCalculus.upperSetFIntegral`,
   `PaperLib.FractalCurveCalculus.IsSetFIntegrableOn`, and
   `PaperLib.FractalCurveCalculus.setFIntegral`, proving integrability of continuous functions, the
   First and Second Fundamental Theorems of $F^\alpha$-calculus on fractal sets, and conjugacy with
   classical `intervalIntegral` via $S$.

## Main declarations

- `PaperLib.FractalCurveCalculus.flagFunction`, `PaperLib.FractalCurveCalculus.setSigmaAlpha`,
  `PaperLib.FractalCurveCalculus.setGammaDelta`,
  `PaperLib.FractalCurveCalculus.HasFractalSetMass`,
  `PaperLib.FractalCurveCalculus.fractalSetMass`,
  `PaperLib.FractalCurveCalculus.HasInfiniteFractalSetMass`,
  `PaperLib.FractalCurveCalculus.setGammaDimInf`, `PaperLib.FractalCurveCalculus.setGammaDimSup`,
  `PaperLib.FractalCurveCalculus.IsCriticalSetGammaDim`,
  `PaperLib.FractalCurveCalculus.setGammaDimInf_eq_setGammaDimSup`,
  `PaperLib.FractalCurveCalculus.isCriticalSetGammaDim_univ`,
  `PaperLib.FractalCurveCalculus.setStaircase`,
  `PaperLib.FractalCurveCalculus.setStaircase_univ_one`.
- `PaperLib.FractalCurveCalculus.HasFDerivSetAt`, `PaperLib.FractalCurveCalculus.fDerivSet`,
  `PaperLib.FractalCurveCalculus.hasFDerivSetAt_iff_hasFDerivCurveAt`,
  `PaperLib.FractalCurveCalculus.hasFDerivSetAt_comp_staircase`,
  `PaperLib.FractalCurveCalculus.hasFDerivSetAt_univ_sub_iff_hasDerivAt`.
- `PaperLib.FractalCurveCalculus.lowerSetFIntegral`,
  `PaperLib.FractalCurveCalculus.upperSetFIntegral`,
  `PaperLib.FractalCurveCalculus.IsSetFIntegrableOn`,
  `PaperLib.FractalCurveCalculus.setFIntegral`,
  `PaperLib.FractalCurveCalculus.setFIntegral_const`,
  `PaperLib.FractalCurveCalculus.setFIntegral_self`,
  `PaperLib.FractalCurveCalculus.isSetFIntegrableOn_of_continuousOn`,
  `PaperLib.FractalCurveCalculus.hasFDerivSetAt_setFIntegral`,
  `PaperLib.FractalCurveCalculus.setFIntegral_fDerivSet_eq_sub`,
  `PaperLib.FractalCurveCalculus.setFIntegral_comp_staircase_eq_intervalIntegral`.
-/

public section

open Filter Set
open scoped Topology Interval

namespace PaperLib.FractalCurveCalculus

/-! ### Flag function, set $\alpha$-mass, $\gamma$-dimension, and staircase function -/

section FlagMass
/-- Indicator of whether `F ∩ [a, b]` is nonempty (`1` if nonempty, `0` otherwise). -/
noncomputable def flagFunction (F : Set ℝ) (a b : ℝ) : ℝ := by
  classical
  exact if (F ∩ Set.Icc a b).Nonempty then 1 else 0
/-- Explicit unfolding of `flagFunction`. -/
theorem flagFunction_def (F : Set ℝ) (a b : ℝ) :
    flagFunction F a b =
      @ite _ (F ∩ Set.Icc a b).Nonempty (Classical.propDecidable _) 1 0 := by rfl
/-- On the empty set, `flagFunction` vanishes identically. -/
theorem flagFunction_empty (a b : ℝ) : flagFunction ∅ a b = 0 := by
  classical
  change (if (∅ ∩ Set.Icc a b).Nonempty then (1 : ℝ) else 0) = 0; simp
/-- When `F ∩ [a, b]` is nonempty, `flagFunction F a b = 1`. -/
@[simp] theorem flagFunction_of_nonempty {F : Set ℝ} {a b : ℝ} (h : (F ∩ Set.Icc a b).Nonempty) :
    flagFunction F a b = 1 := by
  classical
  change (if (F ∩ Set.Icc a b).Nonempty then (1 : ℝ) else 0) = 1
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
/-- When `F` is disjoint from `[a, b]`, `flagFunction F a b = 0`. -/
@[simp] theorem flagFunction_of_disjoint {F : Set ℝ} {a b : ℝ} (h : Disjoint F (Set.Icc a b)) :
    flagFunction F a b = 0 := by
  classical
  change (if (F ∩ Set.Icc a b).Nonempty then (1 : ℝ) else 0) = 0
  exact ite_eq_right_iff.mpr fun hp ↦
    absurd hp (Set.not_nonempty_iff_eq_empty.mpr (Set.disjoint_iff_inter_eq_empty.mp h))
/-- `flagFunction F a b` is nonnegative. -/
@[simp] theorem flagFunction_nonneg (F : Set ℝ) (a b : ℝ) : 0 ≤ flagFunction F a b := by
  classical
  change 0 ≤ if (F ∩ Set.Icc a b).Nonempty then (1 : ℝ) else 0
  split_ifs <;> norm_num
/-- `flagFunction F a b` is at most `1`. -/
@[simp] theorem flagFunction_le_one (F : Set ℝ) (a b : ℝ) : flagFunction F a b ≤ 1 := by
  classical
  change (if (F ∩ Set.Icc a b).Nonempty then (1 : ℝ) else 0) ≤ 1
  split_ifs <;> norm_num
/-- Monotonicity of `flagFunction` in `F`. -/
@[simp] theorem flagFunction_mono {F₁ F₂ : Set ℝ} (h : F₁ ⊆ F₂) (a b : ℝ) :
    flagFunction F₁ a b ≤ flagFunction F₂ a b := by
  classical
  change (if (F₁ ∩ Set.Icc a b).Nonempty then (1 : ℝ) else 0) ≤
    if (F₂ ∩ Set.Icc a b).Nonempty then (1 : ℝ) else 0
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (h₁.mono (Set.inter_subset_inter_left _ h)) h₂
  · exact zero_le_one
  · exact le_rfl
/-- Monotonicity of `flagFunction` under closed-interval inclusion. -/
theorem flagFunction_mono_Icc (F : Set ℝ) {a₁ b₁ a₂ b₂ : ℝ} (h : Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂) :
    flagFunction F a₁ b₁ ≤ flagFunction F a₂ b₂ := by
  classical
  change (if (F ∩ Set.Icc a₁ b₁).Nonempty then (1 : ℝ) else 0) ≤
    if (F ∩ Set.Icc a₂ b₂).Nonempty then (1 : ℝ) else 0
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (h₁.mono (Set.inter_subset_inter_right _ h)) h₂
  · exact zero_le_one
  · exact le_rfl
/-- On `Set.univ` with `a ≤ b`, `flagFunction Set.univ a b = 1`. -/
theorem flagFunction_univ {a b : ℝ} (hab : a ≤ b) : flagFunction Set.univ a b = 1 :=
  flagFunction_of_nonempty ⟨a, Set.mem_univ a, Set.left_mem_Icc.mpr hab⟩
/-- Subdivision `α`-mass `σ^α[F, P] = ∑ i, Γ(α + 1) (t_{i+1} - t_i)^α flag(F, t_i, t_{i+1})`. -/
noncomputable def setSigmaAlpha (F : Set ℝ) (α : ℝ) {a b : ℝ} (P : IntervalSubdivision a b) : ℝ :=
  ∑ i : Fin P.n, Real.Gamma (α + 1) * (P.pts i.succ - P.pts i.castSucc) ^ α *
    flagFunction F (P.pts i.castSucc) (P.pts i.succ)
/-- Explicit unfolding of `setSigmaAlpha`. -/
theorem setSigmaAlpha_def (F : Set ℝ) (α : ℝ) {a b : ℝ} (P : IntervalSubdivision a b) :
    setSigmaAlpha F α P =
      ∑ i : Fin P.n, Real.Gamma (α + 1) * (P.pts i.succ - P.pts i.castSucc) ^ α *
        flagFunction F (P.pts i.castSucc) (P.pts i.succ) := by rfl
/-- For `0 < α`, `setSigmaAlpha F α P` is nonnegative. -/
theorem setSigmaAlpha_nonneg (F : Set ℝ) {α : ℝ} (hα : 0 < α) {a b : ℝ}
    (P : IntervalSubdivision a b) : 0 ≤ setSigmaAlpha F α P := by
  rw [setSigmaAlpha_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg
    (Real.Gamma_pos_of_pos (by linarith)).le (Real.rpow_nonneg (P.sub_nonneg_pts i) α))
    (flagFunction_nonneg F _ _)
/-- On `∅`, `setSigmaAlpha ∅ α P = 0`. -/
@[simp] theorem setSigmaAlpha_empty (α : ℝ) {a b : ℝ} (P : IntervalSubdivision a b) :
    setSigmaAlpha ∅ α P = 0 := by simp [setSigmaAlpha_def]
/-- Monotonicity of `setSigmaAlpha` in `F` for `0 < α`. -/
theorem setSigmaAlpha_mono {F₁ F₂ : Set ℝ} (hF : F₁ ⊆ F₂) {α : ℝ} (hα : 0 < α) {a b : ℝ}
    (P : IntervalSubdivision a b) : setSigmaAlpha F₁ α P ≤ setSigmaAlpha F₂ α P := by
  rw [setSigmaAlpha_def, setSigmaAlpha_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnonneg : 0 ≤ Real.Gamma (α + 1) * (P.pts i.succ - P.pts i.castSucc) ^ α :=
    mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.rpow_nonneg (P.sub_nonneg_pts i) α)
  exact mul_le_mul_of_nonneg_left (flagFunction_mono hF _ _) hnonneg
/-- On `Set.univ`, `setSigmaAlpha Set.univ α P = Γ(α + 1) ∑ i, (t_{i+1} - t_i)^α`. -/
theorem setSigmaAlpha_univ (α : ℝ) {a b : ℝ} (P : IntervalSubdivision a b) :
    setSigmaAlpha Set.univ α P =
      Real.Gamma (α + 1) * ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) ^ α := by
  rw [setSigmaAlpha_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [flagFunction_univ (P.pts_castSucc_le_succ i), mul_one]
/-- Coarse-grained `α`-mass `γ_δ^α(F, a, b) = inf { σ^α[F, P] | P.mesh ≤ δ }`. -/
noncomputable def setGammaDelta (F : Set ℝ) (α δ a b : ℝ) : ℝ :=
  sInf (setSigmaAlpha F α '' {P : IntervalSubdivision a b | P.mesh ≤ δ})
/-- Explicit unfolding of `setGammaDelta`. -/
theorem setGammaDelta_def (F : Set ℝ) (α δ a b : ℝ) :
    setGammaDelta F α δ a b =
      sInf (setSigmaAlpha F α '' {P : IntervalSubdivision a b | P.mesh ≤ δ}) := by rfl
private theorem nonempty_image_setSigmaAlpha_mesh_le (F : Set ℝ) (α : ℝ) {a b δ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) :
    (setSigmaAlpha F α '' {P : IntervalSubdivision a b | P.mesh ≤ δ}).Nonempty := by
  obtain ⟨P, hP⟩ := exists_subdivision_mesh_le hab hδ; exact ⟨setSigmaAlpha F α P, P, hP, rfl⟩
private theorem bddBelow_image_setSigmaAlpha (F : Set ℝ) {α : ℝ} (hα : 0 < α) (δ a b : ℝ) :
    BddBelow (setSigmaAlpha F α '' {P : IntervalSubdivision a b | P.mesh ≤ δ}) :=
  ⟨0, by rintro _ ⟨P, _, rfl⟩; exact setSigmaAlpha_nonneg F hα P⟩
/-- Coarse-grained set mass is bounded above by `setSigmaAlpha F α P` whenever `P.mesh ≤ δ`. -/
theorem setGammaDelta_le_setSigmaAlpha (F : Set ℝ) {α δ a b : ℝ} (hα : 0 < α)
    (P : IntervalSubdivision a b) (hP : P.mesh ≤ δ) :
    setGammaDelta F α δ a b ≤ setSigmaAlpha F α P :=
  csInf_le (bddBelow_image_setSigmaAlpha F hα δ a b) ⟨P, hP, rfl⟩
/-- For `0 < α`, `setGammaDelta F α δ a b` is nonnegative. -/
theorem setGammaDelta_nonneg (F : Set ℝ) {α : ℝ} (hα : 0 < α) (δ a b : ℝ) :
    0 ≤ setGammaDelta F α δ a b :=
  Real.sInf_nonneg <| by rintro _ ⟨P, _, rfl⟩; exact setSigmaAlpha_nonneg F hα P
/-- Coarse-grained set mass is antitone in the mesh threshold `δ > 0`. -/
theorem setGammaDelta_antitone (F : Set ℝ) {α a b δ₁ δ₂ : ℝ} (hα : 0 < α) (hab : a ≤ b)
    (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) : setGammaDelta F α δ₂ a b ≤ setGammaDelta F α δ₁ a b :=
  csInf_le_csInf (bddBelow_image_setSigmaAlpha F hα δ₂ a b)
    (nonempty_image_setSigmaAlpha_mesh_le F α hab hδ₁) (Set.image_mono fun _ hP ↦ le_trans hP hδ)
/-- On `[a, a]`, `setGammaDelta F α δ a a = 0` for `0 < α` and `0 < δ`. -/
theorem setGammaDelta_self (F : Set ℝ) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (a : ℝ) :
    setGammaDelta F α δ a a = 0 := by
  refine le_antisymm ?_ (setGammaDelta_nonneg F hα δ a a)
  let P := IntervalSubdivision.uniform (le_refl a) 1 Nat.one_pos
  have hmesh : P.mesh ≤ δ := by
    simp only [P, IntervalSubdivision.mesh_uniform, sub_self, zero_div]; exact hδ.le
  calc setGammaDelta F α δ a a ≤ setSigmaAlpha F α P := setGammaDelta_le_setSigmaAlpha F hα P hmesh
    _ = 0 := by
      rw [setSigmaAlpha_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi0 : P.pts i.castSucc = a :=
        le_antisymm (P.pts_mem_Icc i.castSucc).2 (P.pts_mem_Icc i.castSucc).1
      have hi1 : P.pts i.succ = a :=
        le_antisymm (P.pts_mem_Icc i.succ).2 (P.pts_mem_Icc i.succ).1
      simp [hi0, hi1, Real.zero_rpow hα.ne']
/-- Predicate asserting that `setGammaDelta F α δ a b` converges to `m` as `δ → 0⁺`. -/
def HasFractalSetMass (F : Set ℝ) (α a b m : ℝ) : Prop :=
  Tendsto (fun δ ↦ setGammaDelta F α δ a b) (nhdsWithin 0 (Set.Ioi 0)) (nhds m)
/-- Explicit unfolding of `HasFractalSetMass`. -/
theorem hasFractalSetMass_def (F : Set ℝ) (α a b m : ℝ) :
    HasFractalSetMass F α a b m =
      Tendsto (fun δ ↦ setGammaDelta F α δ a b) (nhdsWithin 0 (Set.Ioi 0)) (nhds m) := by rfl
/-- Characterization of `HasFractalSetMass`. -/
@[simp, grind =] theorem hasFractalSetMass_iff (F : Set ℝ) (α a b m : ℝ) :
    HasFractalSetMass F α a b m ↔
      Tendsto (fun δ ↦ setGammaDelta F α δ a b) (nhdsWithin 0 (Set.Ioi 0)) (nhds m) := by rfl
/-- The limiting fractal `α`-mass `γ^α(F, a, b) = lim_{δ → 0⁺} γ_δ^α(F, a, b)`. -/
noncomputable def fractalSetMass (F : Set ℝ) (α a b : ℝ) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun δ ↦ setGammaDelta F α δ a b)
/-- Explicit unfolding of `fractalSetMass`. -/
theorem fractalSetMass_def (F : Set ℝ) (α a b : ℝ) :
    fractalSetMass F α a b =
      limUnder (nhdsWithin 0 (Set.Ioi 0)) (fun δ ↦ setGammaDelta F α δ a b) := by rfl
/-- When `HasFractalSetMass F α a b m` holds, `fractalSetMass F α a b` equals `m`. -/
theorem HasFractalSetMass.fractalSetMass_eq {F : Set ℝ} {α a b m : ℝ}
    (h : HasFractalSetMass F α a b m) : fractalSetMass F α a b = m := h.limUnder_eq
/-- On `[a, a]`, every set `F` has fractal `α`-mass `0` for `0 < α`. -/
theorem hasFractalSetMass_self (F : Set ℝ) {α : ℝ} (hα : 0 < α) (a : ℝ) :
    HasFractalSetMass F α a a 0 := by
  rw [hasFractalSetMass_iff]; refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ; exact (setGammaDelta_self F hα hδ a).symm
/-- On `[a, a]`, `fractalSetMass F α a a = 0` for `0 < α`. -/
theorem fractalSetMass_self (F : Set ℝ) {α : ℝ} (hα : 0 < α) (a : ℝ) :
    fractalSetMass F α a a = 0 := (hasFractalSetMass_self F hα a).fractalSetMass_eq
/-- Predicate asserting that `setGammaDelta F α δ a b` diverges to `+∞` as `δ → 0⁺`. -/
def HasInfiniteFractalSetMass (F : Set ℝ) (α a b : ℝ) : Prop :=
  Tendsto (fun δ ↦ setGammaDelta F α δ a b) (nhdsWithin 0 (Set.Ioi 0)) atTop
/-- Explicit unfolding of `HasInfiniteFractalSetMass`. -/
theorem hasInfiniteFractalSetMass_def (F : Set ℝ) (α a b : ℝ) :
    HasInfiniteFractalSetMass F α a b =
      Tendsto (fun δ ↦ setGammaDelta F α δ a b) (nhdsWithin 0 (Set.Ioi 0)) atTop := by rfl
/-- Characterization of `HasInfiniteFractalSetMass`. -/
@[simp, grind =] theorem hasInfiniteFractalSetMass_iff (F : Set ℝ) (α a b : ℝ) :
    HasInfiniteFractalSetMass F α a b ↔
      Tendsto (fun δ ↦ setGammaDelta F α δ a b) (nhdsWithin 0 (Set.Ioi 0)) atTop := by rfl
/-- Infinite fractal set mass is incompatible with any finite fractal set mass limit `m`. -/
theorem HasInfiniteFractalSetMass.not_hasFractalSetMass {F : Set ℝ} {α a b : ℝ}
    (h : HasInfiniteFractalSetMass F α a b) (m : ℝ) : ¬ HasFractalSetMass F α a b m :=
  not_tendsto_nhds_of_tendsto_atTop h m
/-- Lower `γ`-dimension `inf { α > 0 | γ^α(F, a, b) = 0 }`. -/
noncomputable def setGammaDimInf (F : Set ℝ) (a b : ℝ) : ℝ :=
  sInf {α : ℝ | 0 < α ∧ HasFractalSetMass F α a b 0}
/-- Explicit unfolding of `setGammaDimInf`. -/
theorem setGammaDimInf_def (F : Set ℝ) (a b : ℝ) :
    setGammaDimInf F a b = sInf {α : ℝ | 0 < α ∧ HasFractalSetMass F α a b 0} := by rfl
/-- Upper `γ`-dimension `sup { α > 0 | γ^α(F, a, b) = ∞ }`. -/
noncomputable def setGammaDimSup (F : Set ℝ) (a b : ℝ) : ℝ :=
  sSup {α : ℝ | 0 < α ∧ HasInfiniteFractalSetMass F α a b}
/-- Explicit unfolding of `setGammaDimSup`. -/
theorem setGammaDimSup_def (F : Set ℝ) (a b : ℝ) :
    setGammaDimSup F a b = sSup {α : ℝ | 0 < α ∧ HasInfiniteFractalSetMass F α a b} := by rfl
/-- Predicate stating that `d > 0` is the sharp critical `γ`-dimension threshold of `F` on
`[a, b]`: `γ^α(F, a, b) = ∞` for `0 < α < d` and `γ^α(F, a, b) = 0` for `d < α`. -/
def IsCriticalSetGammaDim (F : Set ℝ) (a b d : ℝ) : Prop :=
  0 < d ∧ (∀ α : ℝ, 0 < α → α < d → HasInfiniteFractalSetMass F α a b) ∧
    (∀ α : ℝ, d < α → HasFractalSetMass F α a b 0)
/-- Explicit unfolding of `IsCriticalSetGammaDim`. -/
theorem isCriticalSetGammaDim_def (F : Set ℝ) (a b d : ℝ) :
    IsCriticalSetGammaDim F a b d =
      (0 < d ∧ (∀ α : ℝ, 0 < α → α < d → HasInfiniteFractalSetMass F α a b) ∧
        (∀ α : ℝ, d < α → HasFractalSetMass F α a b 0)) := by rfl
/-- Characterization of `IsCriticalSetGammaDim`. -/
@[grind =] theorem isCriticalSetGammaDim_iff (F : Set ℝ) (a b d : ℝ) :
    IsCriticalSetGammaDim F a b d ↔
      0 < d ∧ (∀ α : ℝ, 0 < α → α < d → HasInfiniteFractalSetMass F α a b) ∧
        (∀ α : ℝ, d < α → HasFractalSetMass F α a b 0) := by rfl
private lemma sInf_eq_of_Ioi_set {S : Set ℝ} {d : ℝ}
    (hgt : ∀ α : ℝ, d < α → α ∈ S) (hlb : ∀ α ∈ S, d ≤ α) : sInf S = d := by
  have hne : S.Nonempty := ⟨d + 1, hgt (d + 1) (by linarith)⟩
  refine le_antisymm ?_ (le_csInf hne hlb)
  exact le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨d, hlb⟩ (hgt (d + ε) (by linarith))
private lemma sSup_eq_of_Ioo_set {T : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hlt : ∀ α : ℝ, 0 < α → α < d → α ∈ T) (hub : ∀ α ∈ T, α ≤ d) : sSup T = d := by
  have hne : T.Nonempty := ⟨d / 2, hlt (d / 2) (half_pos hd) (half_lt_self hd)⟩
  refine le_antisymm (csSup_le hne hub) (le_of_forall_lt fun x hx ↦ ?_)
  let α : ℝ := max (d / 2) ((x + d) / 2)
  have hα0 : 0 < α := lt_of_lt_of_le (half_pos hd) (le_max_left _ _)
  have hαd : α < d := max_lt (half_lt_self hd) (by linarith)
  exact lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    (le_csSup ⟨d, hub⟩ (hlt α hα0 hαd))
/-- Under `IsCriticalSetGammaDim F a b d`, `setGammaDimInf F a b = d`. -/
theorem setGammaDimInf_eq_of_isCriticalSetGammaDim {F : Set ℝ} {a b d : ℝ}
    (h : IsCriticalSetGammaDim F a b d) : setGammaDimInf F a b = d := by
  rcases h with ⟨_, hinf, hzero⟩; rw [setGammaDimInf_def]
  exact sInf_eq_of_Ioi_set (fun α hα ↦ ⟨by linarith, hzero α hα⟩) fun α hα ↦ by
    by_contra hlt; exact (hinf α hα.1 (lt_of_not_ge hlt)).not_hasFractalSetMass 0 hα.2
/-- Under `IsCriticalSetGammaDim F a b d`, `setGammaDimSup F a b = d`. -/
theorem setGammaDimSup_eq_of_isCriticalSetGammaDim {F : Set ℝ} {a b d : ℝ}
    (h : IsCriticalSetGammaDim F a b d) : setGammaDimSup F a b = d := by
  rcases h with ⟨hd, hinf, hzero⟩; rw [setGammaDimSup_def]
  exact sSup_eq_of_Ioo_set hd (fun α hα0 hαd ↦ ⟨hα0, hinf α hα0 hαd⟩) fun α hα ↦ by
    by_contra hlt; exact hα.2.not_hasFractalSetMass 0 (hzero α (lt_of_not_ge hlt))
/-- Critical threshold equality: whenever `IsCriticalSetGammaDim F a b d` holds,
`setGammaDimInf F a b = setGammaDimSup F a b`. -/
theorem setGammaDimInf_eq_setGammaDimSup {F : Set ℝ} {a b d : ℝ}
    (h : IsCriticalSetGammaDim F a b d) : setGammaDimInf F a b = setGammaDimSup F a b := by
  rw [setGammaDimInf_eq_of_isCriticalSetGammaDim h, setGammaDimSup_eq_of_isCriticalSetGammaDim h]
private lemma sum_sub_pts_set_eq {a b : ℝ} (P : IntervalSubdivision a b) :
    ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) = b - a :=
  Order.sum_sub_apply_of_endpoints id P.pts_zero P.pts_last
private lemma tendsto_rpow_nhdsGT_zero_set {r : ℝ} (hr : 0 < r) :
    Tendsto (fun δ : ℝ ↦ δ ^ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simpa [Real.zero_rpow hr.ne'] using
    ((Real.continuous_rpow_const hr.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
/-- For `F = Set.univ` and `a < b`, the fractal `α`-mass is infinite whenever `0 < α < 1`. -/
theorem hasInfiniteFractalSetMass_univ {a b α : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α < 1) :
    HasInfiniteFractalSetMass Set.univ α a b := by
  rw [hasInfiniteFractalSetMass_iff]
  have hΓpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hlower : ∀ δ : ℝ, 0 < δ →
      Real.Gamma (α + 1) * (b - a) * (δ ^ (1 - α))⁻¹ ≤ setGammaDelta Set.univ α δ a b := by
    intro δ hδ; rw [setGammaDelta_def]
    refine le_csInf (nonempty_image_setSigmaAlpha_mesh_le Set.univ α hab.le hδ) ?_
    rintro _ ⟨P, hP, rfl⟩; rw [setSigmaAlpha_univ α P]
    have hsum : b - a ≤ (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) ^ α) * δ ^ (1 - α) := by
      rw [← sum_sub_pts_set_eq P, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      set d := P.pts i.succ - P.pts i.castSucc
      have hd0 : 0 ≤ d := P.sub_nonneg_pts i
      have hdδ : d ≤ δ := (P.sub_le_mesh i).trans hP
      rcases eq_or_lt_of_le hd0 with hzero | hpos
      · simp [← hzero, Real.zero_rpow hα0.ne']
      · calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
          _ = d ^ (α + (1 - α)) := by ring_nf
          _ = d ^ α * d ^ (1 - α) := Real.rpow_add hpos α (1 - α)
          _ ≤ d ^ α * δ ^ (1 - α) := by gcongr
    have hdiv : (b - a) * (δ ^ (1 - α))⁻¹ ≤
        ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) ^ α := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hδ (1 - α))]; exact hsum
    calc Real.Gamma (α + 1) * (b - a) * (δ ^ (1 - α))⁻¹
        = Real.Gamma (α + 1) * ((b - a) * (δ ^ (1 - α))⁻¹) := by ring
      _ ≤ Real.Gamma (α + 1) * ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) ^ α :=
          mul_le_mul_of_nonneg_left hdiv hΓpos.le
  have hrpow : Tendsto (fun δ : ℝ ↦ δ ^ (1 - α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_rpow_nhdsGT_zero_set h1α)
      (by filter_upwards [self_mem_nhdsWithin] with δ hδ; exact Real.rpow_pos_of_pos hδ (1 - α))
  refine tendsto_atTop_mono' (nhdsWithin 0 (Set.Ioi 0)) ?_
    (hrpow.inv_tendsto_nhdsGT_zero.const_mul_atTop (mul_pos hΓpos (sub_pos.mpr hab)))
  filter_upwards [self_mem_nhdsWithin] with δ hδ; exact hlower δ hδ
/-- For `F = Set.univ` and `a ≤ b`, the `1`-mass on `[a, b]` equals `b - a`. -/
theorem hasFractalSetMass_univ_one {a b : ℝ} (hab : a ≤ b) :
    HasFractalSetMass Set.univ 1 a b (b - a) := by
  rw [hasFractalSetMass_iff]; refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ; rw [setGammaDelta_def]
  have hconst : ∀ P : IntervalSubdivision a b, setSigmaAlpha Set.univ 1 P = b - a := fun P ↦ by
    rw [setSigmaAlpha_univ 1 P, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, one_mul]
    simp only [Real.rpow_one, sum_sub_pts_set_eq]
  have himg : setSigmaAlpha Set.univ 1 '' {P : IntervalSubdivision a b | P.mesh ≤ δ} = {b - a} := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨P, _, hP⟩ ↦ hP ▸ hconst P, fun hy ↦ ?_⟩
    obtain ⟨P, hP⟩ := exists_subdivision_mesh_le hab hδ; exact ⟨P, hP, hy ▸ hconst P⟩
  rw [himg, csInf_singleton]
/-- On `Set.univ`, `fractalSetMass Set.univ 1 a b = b - a` whenever `a ≤ b`. -/
theorem fractalSetMass_univ_one {a b : ℝ} (hab : a ≤ b) :
    fractalSetMass Set.univ 1 a b = b - a := (hasFractalSetMass_univ_one hab).fractalSetMass_eq
/-- For `F = Set.univ` and `a < b`, the fractal `α`-mass vanishes whenever `1 < α`. -/
theorem hasFractalSetMass_univ_zero_of_one_lt {a b α : ℝ} (hab : a < b) (hα1 : 1 < α) :
    HasFractalSetMass Set.univ α a b 0 := by
  rw [hasFractalSetMass_iff]
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hαsub : 0 < α - 1 := sub_pos.mpr hα1
  have hΓpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hupper : ∀ δ : ℝ, 0 < δ →
      setGammaDelta Set.univ α δ a b ≤ Real.Gamma (α + 1) * (b - a) * δ ^ (α - 1) := by
    intro δ hδ; obtain ⟨P, hP⟩ := exists_subdivision_mesh_le hab.le hδ
    calc setGammaDelta Set.univ α δ a b ≤ setSigmaAlpha Set.univ α P :=
          setGammaDelta_le_setSigmaAlpha Set.univ hα0 P hP
      _ = Real.Gamma (α + 1) * ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) ^ α :=
          setSigmaAlpha_univ α P
      _ ≤ Real.Gamma (α + 1) * ((b - a) * δ ^ (α - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hΓpos.le
          rw [← sum_sub_pts_set_eq P, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
          set d := P.pts i.succ - P.pts i.castSucc
          have hd0 : 0 ≤ d := P.sub_nonneg_pts i
          have hdδ : d ≤ δ := (P.sub_le_mesh i).trans hP
          rcases eq_or_lt_of_le hd0 with hzero | hpos
          · simp [← hzero, Real.zero_rpow hα0.ne']
          · calc d ^ α = d ^ (1 + (α - 1)) := by ring_nf
              _ = d ^ (1 : ℝ) * d ^ (α - 1) := Real.rpow_add hpos 1 (α - 1)
              _ = d * d ^ (α - 1) := by rw [Real.rpow_one]
              _ ≤ d * δ ^ (α - 1) := by gcongr
      _ = Real.Gamma (α + 1) * (b - a) * δ ^ (α - 1) := by ring
  have hlim : Tendsto (fun δ : ℝ ↦ Real.Gamma (α + 1) * (b - a) * δ ^ (α - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_rpow_nhdsGT_zero_set hαsub).const_mul (Real.Gamma (α + 1) * (b - a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun δ ↦ setGammaDelta_nonneg Set.univ hα0 δ a b) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ; exact hupper δ hδ
/-- Unit-interval witness: `Set.univ` has critical `γ`-dimension `1` on `[a, b]` (`a < b`). -/
theorem isCriticalSetGammaDim_univ {a b : ℝ} (hab : a < b) :
    IsCriticalSetGammaDim Set.univ a b 1 :=
  ⟨zero_lt_one, fun _ hα0 hα1 ↦ hasInfiniteFractalSetMass_univ hab hα0 hα1,
    fun _ hα1 ↦ hasFractalSetMass_univ_zero_of_one_lt hab hα1⟩
/-- The integral staircase function `S_F^α(x)` anchored at `a₀`. -/
noncomputable def setStaircase (F : Set ℝ) (α a₀ x : ℝ) : ℝ :=
  if a₀ ≤ x then fractalSetMass F α a₀ x else -fractalSetMass F α x a₀
/-- Explicit unfolding of `setStaircase`. -/
theorem setStaircase_def (F : Set ℝ) (α a₀ x : ℝ) :
    setStaircase F α a₀ x =
      if a₀ ≤ x then fractalSetMass F α a₀ x else -fractalSetMass F α x a₀ := by rfl
/-- Value of `setStaircase` when `a₀ ≤ x`. -/
theorem setStaircase_of_le (F : Set ℝ) (α : ℝ) {a₀ x : ℝ} (h : a₀ ≤ x) :
    setStaircase F α a₀ x = fractalSetMass F α a₀ x := by simp [setStaircase_def, h]
/-- Value of `setStaircase` when `x < a₀`. -/
theorem setStaircase_of_lt (F : Set ℝ) (α : ℝ) {a₀ x : ℝ} (h : x < a₀) :
    setStaircase F α a₀ x = -fractalSetMass F α x a₀ := by
  simp [setStaircase_def, not_le.mpr h]
/-- At its anchor `a₀`, `setStaircase F α a₀ a₀ = 0` for `0 < α`. -/
theorem setStaircase_base (F : Set ℝ) {α : ℝ} (hα : 0 < α) (a₀ : ℝ) :
    setStaircase F α a₀ a₀ = 0 := by
  rw [setStaircase_of_le F α le_rfl, fractalSetMass_self F hα a₀]
/-- Unit-interval witness: for `F = Set.univ` and `α = 1`,
`setStaircase Set.univ 1 a₀ x = x - a₀`. -/
theorem setStaircase_univ_one (a₀ x : ℝ) : setStaircase Set.univ 1 a₀ x = x - a₀ := by
  rcases le_or_gt a₀ x with hle | hlt
  · rw [setStaircase_of_le Set.univ 1 hle, fractalSetMass_univ_one hle]
  · rw [setStaircase_of_lt Set.univ 1 hlt, fractalSetMass_univ_one hlt.le]; ring

end FlagMass

/-! ### Set $F^\alpha$-differentiation -/

section SetDerivative
/-- `HasFDerivSetAt F S f x d` states that `d` is the set $F^\alpha$-derivative of `f` at `x`
along `F ⊆ ℝ` with respect to `S : ℝ → ℝ`. -/
def HasFDerivSetAt (F : Set ℝ) (S : ℝ → ℝ) (f : ℝ → ℝ) (x d : ℝ) : Prop :=
  HasFDerivCurveAt F S f x d
/-- Explicit unfolding of `HasFDerivSetAt`. -/
theorem hasFDerivSetAt_def (F : Set ℝ) (S f : ℝ → ℝ) (x d : ℝ) :
    HasFDerivSetAt F S f x d = HasFDerivCurveAt F S f x d := by rfl
/-- Characterization of `HasFDerivSetAt` in concrete `ε`–`δ` form on `ℝ`. -/
theorem hasFDerivSetAt_iff {F : Set ℝ} {S f : ℝ → ℝ} {x d : ℝ} :
    HasFDerivSetAt F S f x d ↔
      ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x' ∈ F, S x' ≠ S x → |x' - x| < δ →
        |(S x' - S x)⁻¹ * (f x' - f x) - d| < ε := by
  rw [hasFDerivSetAt_def, hasFDerivCurveAt_iff]; simp only [Real.norm_eq_abs, smul_eq_mul]
/-- Equivalence between `HasFDerivSetAt` and `HasFDerivCurveAt` on `X = E = ℝ`. -/
theorem hasFDerivSetAt_iff_hasFDerivCurveAt {F : Set ℝ} {S f : ℝ → ℝ} {x d : ℝ} :
    HasFDerivSetAt F S f x d ↔ HasFDerivCurveAt F S f x d := by rfl
/-- Restriction of `HasFDerivSetAt` to a subset of `F`. -/
theorem HasFDerivSetAt.mono {F₁ F₂ : Set ℝ} {S f : ℝ → ℝ} {x d : ℝ}
    (h : HasFDerivSetAt F₂ S f x d) (hsub : F₁ ⊆ F₂) : HasFDerivSetAt F₁ S f x d :=
  HasFDerivCurveAt.mono h hsub
/-- Congruence of `HasFDerivSetAt` under functions agreeing on `F` and at `x`. -/
theorem HasFDerivSetAt.congr {F : Set ℝ} {S f₁ f₂ : ℝ → ℝ} {x d : ℝ}
    (h : HasFDerivSetAt F S f₁ x d) (hF : ∀ x' ∈ F, f₁ x' = f₂ x') (hx : f₁ x = f₂ x) :
    HasFDerivSetAt F S f₂ x d := HasFDerivCurveAt.congr h hF hx
/-- Congruence of `HasFDerivSetAt` under staircase functions agreeing on `F` and at `x`. -/
theorem HasFDerivSetAt.congr_staircase {F : Set ℝ} {S₁ S₂ f : ℝ → ℝ} {x d : ℝ}
    (h : HasFDerivSetAt F S₁ f x d) (hF : ∀ x' ∈ F, S₁ x' = S₂ x') (hx : S₁ x = S₂ x) :
    HasFDerivSetAt F S₂ f x d := HasFDerivCurveAt.congr_staircase h hF hx
/-- Constant functions have set $F^\alpha$-derivative `0` at every point. -/
theorem hasFDerivSetAt_const (F : Set ℝ) (S : ℝ → ℝ) (c x : ℝ) :
    HasFDerivSetAt F S (fun _ ↦ c) x 0 := hasFDerivCurveAt_const F S c x
/-- The staircase function `S` itself has set $F^\alpha$-derivative `1` at every point. -/
theorem hasFDerivSetAt_staircase (F : Set ℝ) (S : ℝ → ℝ) (x : ℝ) :
    HasFDerivSetAt F S S x 1 := hasFDerivCurveAt_staircase F S x
/-- Sum rule for set $F^\alpha$-differentiation. -/
theorem HasFDerivSetAt.add {F : Set ℝ} {S f g : ℝ → ℝ} {x d₁ d₂ : ℝ}
    (hf : HasFDerivSetAt F S f x d₁) (hg : HasFDerivSetAt F S g x d₂) :
    HasFDerivSetAt F S (fun x' ↦ f x' + g x') x (d₁ + d₂) := HasFDerivCurveAt.add hf hg
/-- Scalar multiplication rule for set $F^\alpha$-differentiation. -/
theorem HasFDerivSetAt.const_smul {F : Set ℝ} {S f : ℝ → ℝ} {x d : ℝ}
    (hf : HasFDerivSetAt F S f x d) (c : ℝ) :
    HasFDerivSetAt F S (fun x' ↦ c * f x') x (c * d) := HasFDerivCurveAt.const_smul hf c
/-- Negation rule for set $F^\alpha$-differentiation. -/
theorem HasFDerivSetAt.neg {F : Set ℝ} {S f : ℝ → ℝ} {x d : ℝ}
    (hf : HasFDerivSetAt F S f x d) : HasFDerivSetAt F S (fun x' ↦ -f x') x (-d) :=
  HasFDerivCurveAt.neg hf
/-- Difference rule for set $F^\alpha$-differentiation. -/
theorem HasFDerivSetAt.sub {F : Set ℝ} {S f g : ℝ → ℝ} {x d₁ d₂ : ℝ}
    (hf : HasFDerivSetAt F S f x d₁) (hg : HasFDerivSetAt F S g x d₂) :
    HasFDerivSetAt F S (fun x' ↦ f x' - g x') x (d₁ - d₂) := HasFDerivCurveAt.sub hf hg
/-- Chain rule for compositions `g ∘ S` with the staircase function `S`. -/
theorem hasFDerivSetAt_comp_staircase {F : Set ℝ} {S g : ℝ → ℝ} {x d : ℝ}
    (hg : HasDerivAt g d (S x)) (hS : ContinuousWithinAt S F x) :
    HasFDerivSetAt F S (g ∘ S) x d := hasFDerivCurveAt_comp_staircase hg hS
/-- On `Set.univ` with `S x = x - a₀`, set $F^\alpha$-differentiation coincides with classical
`HasDerivAt`. -/
theorem hasFDerivSetAt_univ_sub_iff_hasDerivAt (a₀ : ℝ) (f : ℝ → ℝ) (x d : ℝ) :
    HasFDerivSetAt Set.univ (fun t ↦ t - a₀) f x d ↔ HasDerivAt f d x := by
  rw [hasFDerivSetAt_iff, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  simp only [Set.mem_univ, forall_true_left, Set.mem_compl_iff, Set.mem_singleton_iff,
    Real.dist_eq, slope_def_field, gt_iff_lt, sub_sub_sub_cancel_right]
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun x' ↦ ?_
  rw [sub_left_inj.ne, div_eq_inv_mul]
/-- The set $F^\alpha$-derivative of `f` at `x` along `F` with respect to `S`, defined as
`fDerivCurve F S f x` for `x ∈ F` and `0` otherwise. -/
noncomputable def fDerivSet (F : Set ℝ) (S f : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ F then fDerivCurve F S f x else 0
/-- Explicit unfolding of `fDerivSet`. -/
theorem fDerivSet_def (F : Set ℝ) (S f : ℝ → ℝ) (x : ℝ) :
    fDerivSet F S f x =
      @ite _ (x ∈ F) (Classical.propDecidable _) (fDerivCurve F S f x) 0 := by rfl
/-- Outside `F`, `fDerivSet F S f x = 0`. -/
@[simp] theorem fDerivSet_of_notMem {F : Set ℝ} {S f : ℝ → ℝ} {x : ℝ} (hx : x ∉ F) :
    fDerivSet F S f x = 0 := by
  classical
  change (if x ∈ F then fDerivCurve F S f x else 0) = 0
  exact ite_eq_right_iff.mpr fun hp ↦ absurd hp hx
/-- At points `x ∈ F`, `fDerivSet F S f x = fDerivCurve F S f x`. -/
theorem fDerivSet_eq_of_mem {F : Set ℝ} {S f : ℝ → ℝ} {x : ℝ} (hx : x ∈ F) :
    fDerivSet F S f x = fDerivCurve F S f x := by
  classical
  change (if x ∈ F then fDerivCurve F S f x else 0) = fDerivCurve F S f x
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hx hn
/-- When `x ∈ F` and `𝓝[{x' ∈ F | S x' ≠ S x}] x` is nontrivial, `HasFDerivSetAt F S f x d`
identifies `fDerivSet F S f x = d`. -/
theorem HasFDerivSetAt.fDerivSet_eq {F : Set ℝ} {S f : ℝ → ℝ} {x d : ℝ} (hx : x ∈ F)
    (hacc : (nhdsWithin x {x' ∈ F | S x' ≠ S x}).NeBot) (h : HasFDerivSetAt F S f x d) :
    fDerivSet F S f x = d := by
  have := hacc
  rw [fDerivSet_eq_of_mem hx]; exact HasFDerivCurveAt.fDerivCurve_eq h

end SetDerivative

/-! ### Set Darboux $F^\alpha$-integration and Fundamental Theorems -/

section SetIntegral
/-- The section `F ∩ [t₁, t₂]` of `F ⊆ ℝ` over `[t₁, t₂]`. -/
def setSection (F : Set ℝ) (t₁ t₂ : ℝ) : Set ℝ := F ∩ Set.Icc t₁ t₂
/-- Explicit unfolding of `setSection`. -/
theorem setSection_def (F : Set ℝ) (t₁ t₂ : ℝ) : setSection F t₁ t₂ = F ∩ Set.Icc t₁ t₂ := by rfl
/-- Membership characterization for `setSection`. -/
@[grind =]
theorem mem_setSection_iff {F : Set ℝ} {t₁ t₂ x : ℝ} :
    x ∈ setSection F t₁ t₂ ↔ x ∈ F ∧ t₁ ≤ x ∧ x ≤ t₂ := Iff.rfl
/-- Monotonicity of `setSection` under closed-interval inclusion. -/
theorem setSection_subset_of_Icc_subset (F : Set ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (h : Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂) : setSection F a₁ b₁ ⊆ setSection F a₂ b₂ :=
  Set.inter_subset_inter_right F h
/-- Upper Darboux bound `M[f, F ∩ [t₁, t₂]] = sup { f x | x ∈ F ∩ [t₁, t₂] }`. -/
noncomputable def upperSetBound (F : Set ℝ) (f : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  sSup (f '' setSection F t₁ t₂)
/-- Explicit unfolding of `upperSetBound`. -/
theorem upperSetBound_def (F : Set ℝ) (f : ℝ → ℝ) (t₁ t₂ : ℝ) :
    upperSetBound F f t₁ t₂ = sSup (f '' setSection F t₁ t₂) := by rfl
/-- Lower Darboux bound `m[f, F ∩ [t₁, t₂]] = inf { f x | x ∈ F ∩ [t₁, t₂] }`. -/
noncomputable def lowerSetBound (F : Set ℝ) (f : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  sInf (f '' setSection F t₁ t₂)
/-- Explicit unfolding of `lowerSetBound`. -/
theorem lowerSetBound_def (F : Set ℝ) (f : ℝ → ℝ) (t₁ t₂ : ℝ) :
    lowerSetBound F f t₁ t₂ = sInf (f '' setSection F t₁ t₂) := by rfl
/-- Upper Darboux set $F^\alpha$-sum of `f` along `(F, S)` over `P : IntervalSubdivision a b`. -/
noncomputable def upperSetFSum (F : Set ℝ) (S f : ℝ → ℝ) {a b : ℝ}
    (P : IntervalSubdivision a b) : ℝ :=
  ∑ i : Fin P.n, upperSetBound F f (P.pts i.castSucc) (P.pts i.succ) *
    (S (P.pts i.succ) - S (P.pts i.castSucc))
/-- Explicit unfolding of `upperSetFSum`. -/
theorem upperSetFSum_def (F : Set ℝ) (S f : ℝ → ℝ) {a b : ℝ} (P : IntervalSubdivision a b) :
    upperSetFSum F S f P =
      ∑ i : Fin P.n, upperSetBound F f (P.pts i.castSucc) (P.pts i.succ) *
        (S (P.pts i.succ) - S (P.pts i.castSucc)) := by rfl
/-- Lower Darboux set $F^\alpha$-sum of `f` along `(F, S)` over `P : IntervalSubdivision a b`. -/
noncomputable def lowerSetFSum (F : Set ℝ) (S f : ℝ → ℝ) {a b : ℝ}
    (P : IntervalSubdivision a b) : ℝ :=
  ∑ i : Fin P.n, lowerSetBound F f (P.pts i.castSucc) (P.pts i.succ) *
    (S (P.pts i.succ) - S (P.pts i.castSucc))
/-- Explicit unfolding of `lowerSetFSum`. -/
theorem lowerSetFSum_def (F : Set ℝ) (S f : ℝ → ℝ) {a b : ℝ} (P : IntervalSubdivision a b) :
    lowerSetFSum F S f P =
      ∑ i : Fin P.n, lowerSetBound F f (P.pts i.castSucc) (P.pts i.succ) *
        (S (P.pts i.succ) - S (P.pts i.castSucc)) := by rfl
/-- Lower Darboux set $F^\alpha$-integral of `f` along `(F, S)` over `[a, b]`. -/
noncomputable def lowerSetFIntegral (F : Set ℝ) (S f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup (lowerSetFSum F S f '' (Set.univ : Set (IntervalSubdivision a b)))
/-- Explicit unfolding of `lowerSetFIntegral`. -/
theorem lowerSetFIntegral_def (F : Set ℝ) (S f : ℝ → ℝ) (a b : ℝ) :
    lowerSetFIntegral F S f a b =
      sSup (lowerSetFSum F S f '' (Set.univ : Set (IntervalSubdivision a b))) := by rfl
/-- Upper Darboux set $F^\alpha$-integral of `f` along `(F, S)` over `[a, b]`. -/
noncomputable def upperSetFIntegral (F : Set ℝ) (S f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (upperSetFSum F S f '' (Set.univ : Set (IntervalSubdivision a b)))
/-- Explicit unfolding of `upperSetFIntegral`. -/
theorem upperSetFIntegral_def (F : Set ℝ) (S f : ℝ → ℝ) (a b : ℝ) :
    upperSetFIntegral F S f a b =
      sInf (upperSetFSum F S f '' (Set.univ : Set (IntervalSubdivision a b))) := by rfl
/-- `IsSetFIntegrableOn F S f a b` states that `f` is bounded on `F ∩ [a, b]` and its lower and
upper Darboux set $F^\alpha$-integrals over `[a, b]` coincide. -/
def IsSetFIntegrableOn (F : Set ℝ) (S f : ℝ → ℝ) (a b : ℝ) : Prop :=
  BddBelow (f '' setSection F a b) ∧ BddAbove (f '' setSection F a b) ∧
    lowerSetFIntegral F S f a b = upperSetFIntegral F S f a b
/-- Explicit unfolding of `IsSetFIntegrableOn`. -/
theorem isSetFIntegrableOn_def (F : Set ℝ) (S f : ℝ → ℝ) (a b : ℝ) :
    IsSetFIntegrableOn F S f a b =
      (BddBelow (f '' setSection F a b) ∧ BddAbove (f '' setSection F a b) ∧
        lowerSetFIntegral F S f a b = upperSetFIntegral F S f a b) := by rfl
/-- Characterization of `IsSetFIntegrableOn`. -/
@[grind =] theorem isSetFIntegrableOn_iff {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ} :
    IsSetFIntegrableOn F S f a b ↔
      BddBelow (f '' setSection F a b) ∧ BddAbove (f '' setSection F a b) ∧
        lowerSetFIntegral F S f a b = upperSetFIntegral F S f a b := by rfl
/-- The Darboux set $F^\alpha$-integral of `f` along `(F, S)` over `[a, b]`. -/
noncomputable def setFIntegral (F : Set ℝ) (S f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  lowerSetFIntegral F S f a b
/-- Explicit unfolding of `setFIntegral`. -/
theorem setFIntegral_def (F : Set ℝ) (S f : ℝ → ℝ) (a b : ℝ) :
    setFIntegral F S f a b = lowerSetFIntegral F S f a b := by rfl
private lemma sub_nonneg_set_of_monotoneOn {a b : ℝ} {S : ℝ → ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (P : IntervalSubdivision a b) (i : Fin P.n) :
    0 ≤ S (P.pts i.succ) - S (P.pts i.castSucc) :=
  sub_nonneg.mpr (hS (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ) (P.pts_castSucc_le_succ i))
private lemma cell_Icc_subset_set {a b : ℝ} (P : IntervalSubdivision a b) (i : Fin P.n) :
    Set.Icc (P.pts i.castSucc) (P.pts i.succ) ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2
private lemma sub_eq_zero_of_not_nonempty_setSection {F : Set ℝ} {S : ℝ → ℝ} {a b u v : ℝ}
    (hS_const : ∀ x y, a ≤ x → x ≤ y → y ≤ b → Disjoint F (Set.Icc x y) → S x = S y)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hne : ¬ (setSection F u v).Nonempty) :
    S v - S u = 0 := by
  rw [hS_const u v hau huv hvb
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)), sub_self]
private lemma nonempty_image_lowerSetFSum {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (lowerSetFSum F S f '' (Set.univ : Set (IntervalSubdivision a b))).Nonempty :=
  ⟨_, IntervalSubdivision.uniform hab 1 one_pos, Set.mem_univ _, rfl⟩
private lemma nonempty_image_upperSetFSum {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (upperSetFSum F S f '' (Set.univ : Set (IntervalSubdivision a b))).Nonempty :=
  ⟨_, IntervalSubdivision.uniform hab 1 one_pos, Set.mem_univ _, rfl⟩
private lemma image_univ_eq_singleton_set {α : Type*} (h : Nonempty α) (g : α → ℝ) (v : ℝ)
    (hg : ∀ x, g x = v) : g '' (Set.univ : Set α) = {v} := by
  ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hg x, fun hy ↦ hy ▸ ⟨h.some, hg h.some⟩⟩
/-- Every lower Darboux set sum is at most every upper Darboux set sum over `P`. -/
theorem lowerSetFSum_le_upperSetFSum {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ}
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hlo : BddBelow (f '' setSection F a b)) (hhi : BddAbove (f '' setSection F a b))
    (P : IntervalSubdivision a b) : lowerSetFSum F S f P ≤ upperSetFSum F S f P := by
  rw [lowerSetFSum_def, upperSetFSum_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hne : (setSection F (P.pts i.castSucc) (P.pts i.succ)).Nonempty
  · have hsub := Set.image_mono (f := f)
      (setSection_subset_of_Icc_subset F (cell_Icc_subset_set P i))
    obtain ⟨x, hx⟩ := hne
    exact mul_le_mul_of_nonneg_right
      ((csInf_le (hlo.mono hsub) ⟨x, hx, rfl⟩).trans (le_csSup (hhi.mono hsub) ⟨x, hx, rfl⟩))
      (sub_nonneg_set_of_monotoneOn hS_mono P i)
  · rw [sub_eq_zero_of_not_nonempty_setSection hS_const
      (P.pts_mem_Icc i.castSucc).1 (P.pts_castSucc_le_succ i) (P.pts_mem_Icc i.succ).2 hne,
      mul_zero, mul_zero]
private lemma sum_refine_le_set {a b : ℝ} {S : ℝ → ℝ} (g : ℝ → ℝ → ℝ)
    {P Q : IntervalSubdivision a b} (href : IsRefinement P Q)
    (hcell : ∀ (i : Fin P.n) (j : Fin Q.n),
      Set.Icc (Q.pts j.castSucc) (Q.pts j.succ) ⊆ Set.Icc (P.pts i.castSucc) (P.pts i.succ) →
        g (P.pts i.castSucc) (P.pts i.succ) * (S (Q.pts j.succ) - S (Q.pts j.castSucc)) ≤
          g (Q.pts j.castSucc) (Q.pts j.succ) * (S (Q.pts j.succ) - S (Q.pts j.castSucc))) :
    (∑ i : Fin P.n, g (P.pts i.castSucc) (P.pts i.succ) * (S (P.pts i.succ) - S (P.pts i.castSucc)))
      ≤ ∑ j : Fin Q.n,
          g (Q.pts j.castSucc) (Q.pts j.succ) * (S (Q.pts j.succ) - S (Q.pts j.castSucc)) := by
  classical
  rw [isRefinement_iff] at href
  have hne : ∀ i : Fin (P.n + 1),
      (Finset.univ.filter fun j : Fin (Q.n + 1) ↦ Q.pts j = P.pts i).Nonempty := fun i ↦ by
    obtain ⟨j, hj⟩ := href ⟨i, rfl⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let r : Fin (P.n + 1) → Fin (Q.n + 1) := fun i ↦
    if i = 0 then 0 else if i = Fin.last P.n then Fin.last Q.n
    else (Finset.univ.filter fun j : Fin (Q.n + 1) ↦ Q.pts j = P.pts i).min' (hne i)
  have hr0 : r 0 = 0 := by simp [r]
  have hrlast : r (Fin.last P.n) = Fin.last Q.n := by
    have h0 : Fin.last P.n ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at hv
      have := P.hn; omega
    simp only [r, h0, ↓reduceIte]
  have hrpts : ∀ i : Fin (P.n + 1), Q.pts (r i) = P.pts i := fun i ↦ by
    dsimp only [r]; split_ifs with h0 hl
    · rw [h0, Q.pts_zero, P.pts_zero]
    · rw [hl, Q.pts_last, P.pts_last]
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ (hne i))).2
  have hrmono : Monotone r := by
    intro i₁ i₂ hij; by_cases h1 : i₁ = 0
    · rw [h1, hr0]; exact Fin.zero_le _
    · by_cases h2 : i₂ = Fin.last P.n
      · rw [h2, hrlast]; exact Fin.le_last _
      · have h1l : i₁ ≠ Fin.last P.n := fun h ↦ h2 (le_antisymm (Fin.le_last _) (h ▸ hij))
        have h20 : i₂ ≠ 0 := fun h ↦ h1 (le_antisymm (h ▸ hij) (Fin.zero_le _))
        rcases eq_or_lt_of_le (P.monotone hij) with heq | hlt
        · have hset : (Finset.univ.filter fun j : Fin (Q.n + 1) ↦ Q.pts j = P.pts i₁) =
              (Finset.univ.filter fun j : Fin (Q.n + 1) ↦ Q.pts j = P.pts i₂) := by simp only [heq]
          simp only [r, h1, h1l, h20, h2, ↓reduceIte]; exact le_of_eq (by congr 1)
        · by_contra hnot
          have hqle := Q.monotone (le_of_not_ge hnot)
          rw [hrpts i₁, hrpts i₂] at hqle; exact not_lt_of_ge hqle hlt
  have huniv : (Finset.univ : Finset (Fin Q.n)) = Finset.univ.biUnion (fun i : Fin P.n ↦
      Finset.univ.filter fun j : Fin Q.n ↦ r i.castSucc ≤ j.castSucc ∧ j.succ ≤ r i.succ) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    let B : Finset (Fin (P.n + 1)) := Finset.univ.filter fun k : Fin (P.n + 1) ↦ r k ≤ j.castSucc
    have hB : B.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hr0 ▸ Fin.zero_le _⟩⟩
    set k := B.max' hB
    have hk_le : r k ≤ j.castSucc := (Finset.mem_filter.mp (B.max'_mem hB)).2
    have hk_lt : k.val < P.n := by
      by_contra hge
      have hM : Fin.last Q.n ≤ j.castSucc := hrlast ▸ (Fin.ext (by rw [Fin.val_last]; omega) :
        k = Fin.last P.n) ▸ hk_le
      rw [Fin.le_iff_val_le_val, Fin.val_last, Fin.val_castSucc] at hM; omega
    refine ⟨⟨k.val, hk_lt⟩, hk_le, ?_⟩; by_contra hnot
    have hsucc_le : r (⟨k.val, hk_lt⟩ : Fin P.n).succ ≤ j.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; rw [Fin.le_iff_val_le_val, Fin.val_succ] at hnot
      omega
    have hmax : (⟨k.val, hk_lt⟩ : Fin P.n).succ ≤ k :=
      B.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc_le⟩)
    rw [Fin.le_iff_val_le_val, Fin.val_succ] at hmax; dsimp only at hmax; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin P.n)) : Set (Fin P.n))
      (fun i : Fin P.n ↦
        Finset.univ.filter fun j : Fin Q.n ↦ r i.castSucc ≤ j.castSucc ∧ j.succ ≤ r i.succ) := by
    intro i₁ _ i₂ _ hne; refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
    have h₁ := (Finset.mem_filter.mp hj₁).2; have h₂ := (Finset.mem_filter.mp hj₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : i₁.succ ≤ i₂.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; rw [Fin.lt_def] at hlt; omega
      exact not_lt_of_ge (h₁.2.trans ((hrmono hle).trans h₂.1)) j.castSucc_lt_succ
    · have hle : i₂.succ ≤ i₁.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; rw [Fin.lt_def] at hgt; omega
      exact not_lt_of_ge (h₂.2.trans ((hrmono hle).trans h₁.1)) j.castSucc_lt_succ
  rw [huniv, Finset.sum_biUnion hdisj]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have htel : (∑ j ∈ Finset.univ.filter
      (fun j : Fin Q.n ↦ r i.castSucc ≤ j.castSucc ∧ j.succ ≤ r i.succ),
      (S (Q.pts j.succ) - S (Q.pts j.castSucc))) = S (P.pts i.succ) - S (P.pts i.castSucc) := by
    rw [Order.sum_filter_sub_apply_of_le S Q.pts (hrmono (Fin.castSucc_le_succ i)), hrpts, hrpts]
  rw [← htel, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
  have hb := (Finset.mem_filter.mp hj).2
  have hsub : Set.Icc (Q.pts j.castSucc) (Q.pts j.succ) ⊆
      Set.Icc (P.pts i.castSucc) (P.pts i.succ) := by
    rw [← hrpts i.castSucc, ← hrpts i.succ]
    exact Order.Icc_subset_Icc_of_refine Q.monotone hb.1 hb.2
  exact hcell i j hsub
/-- Lower Darboux set $F^\alpha$-sums are monotone under subdivision refinement. -/
theorem lowerSetFSum_le_of_isRefinement {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ}
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hlo : BddBelow (f '' setSection F a b)) {P Q : IntervalSubdivision a b}
    (href : IsRefinement P Q) : lowerSetFSum F S f P ≤ lowerSetFSum F S f Q := by
  refine sum_refine_le_set (lowerSetBound F f) href fun i j hsub ↦ ?_
  by_cases hne : (setSection F (Q.pts j.castSucc) (Q.pts j.succ)).Nonempty
  · have hlo_i :=
      hlo.mono (Set.image_mono (setSection_subset_of_Icc_subset F (cell_Icc_subset_set P i)))
    exact mul_le_mul_of_nonneg_right
      (csInf_le_csInf hlo_i (hne.image f) (Set.image_mono (setSection_subset_of_Icc_subset F hsub)))
      (sub_nonneg_set_of_monotoneOn hS_mono Q j)
  · rw [sub_eq_zero_of_not_nonempty_setSection hS_const
      (Q.pts_mem_Icc j.castSucc).1 (Q.pts_castSucc_le_succ j) (Q.pts_mem_Icc j.succ).2 hne,
      mul_zero, mul_zero]
/-- Upper Darboux set $F^\alpha$-sums are antitone under subdivision refinement. -/
theorem upperSetFSum_le_of_isRefinement {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ}
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hhi : BddAbove (f '' setSection F a b)) {P Q : IntervalSubdivision a b}
    (href : IsRefinement P Q) : upperSetFSum F S f Q ≤ upperSetFSum F S f P := by
  have hneg := sum_refine_le_set (fun x y ↦ -upperSetBound F f x y) href fun i j hsub ↦ by
    by_cases hne : (setSection F (Q.pts j.castSucc) (Q.pts j.succ)).Nonempty
    · have hhi_i :=
        hhi.mono (Set.image_mono (setSection_subset_of_Icc_subset F (cell_Icc_subset_set P i)))
      have hle := csSup_le_csSup hhi_i (hne.image f)
        (Set.image_mono (setSection_subset_of_Icc_subset F hsub))
      exact mul_le_mul_of_nonneg_right (neg_le_neg hle) (sub_nonneg_set_of_monotoneOn hS_mono Q j)
    · rw [sub_eq_zero_of_not_nonempty_setSection hS_const
        (Q.pts_mem_Icc j.castSucc).1 (Q.pts_castSucc_le_succ j) (Q.pts_mem_Icc j.succ).2 hne,
        mul_zero, mul_zero]
  rw [upperSetFSum_def, upperSetFSum_def]
  simpa only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] using hneg
/-- Every lower Darboux set sum is at most every upper Darboux set sum over any `P` and `Q`. -/
theorem lowerSetFSum_le_upperSetFSum_any {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ}
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hlo : BddBelow (f '' setSection F a b)) (hhi : BddAbove (f '' setSection F a b))
    (P Q : IntervalSubdivision a b) : lowerSetFSum F S f P ≤ upperSetFSum F S f Q := by
  obtain ⟨R, hPR, hQR⟩ := exists_common_refinement P Q
  exact (lowerSetFSum_le_of_isRefinement hS_mono hS_const hlo hPR).trans
    ((lowerSetFSum_le_upperSetFSum hS_mono hS_const hlo hhi R).trans
      (upperSetFSum_le_of_isRefinement hS_mono hS_const hhi hQR))
/-- `lowerSetFIntegral F S f a b ≤ upperSetFIntegral F S f a b` under monotonicity and constancy
on intervals disjoint from `F`. -/
theorem lowerSetFIntegral_le_upperSetFIntegral {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hlo : BddBelow (f '' setSection F a b)) (hhi : BddAbove (f '' setSection F a b)) :
    lowerSetFIntegral F S f a b ≤ upperSetFIntegral F S f a b := by
  rw [lowerSetFIntegral_def, upperSetFIntegral_def]
  refine csSup_le (nonempty_image_lowerSetFSum hab) ?_; rintro _ ⟨P, -, rfl⟩
  exact le_csInf (nonempty_image_upperSetFSum hab)
    (by rintro _ ⟨Q, -, rfl⟩; exact lowerSetFSum_le_upperSetFSum_any hS_mono hS_const hlo hhi P Q)
private lemma bddAbove_image_lowerSetFSum {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ}
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hhi : BddAbove (f '' setSection F a b)) :
    BddAbove (lowerSetFSum F S f '' (Set.univ : Set (IntervalSubdivision a b))) := by
  obtain ⟨M, hM⟩ := hhi; refine ⟨max M 0 * (S b - S a), ?_⟩; rintro _ ⟨P, -, rfl⟩
  rw [← Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last, Finset.mul_sum, lowerSetFSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hne : (setSection F (P.pts i.castSucc) (P.pts i.succ)).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hle : lowerSetBound F f (P.pts i.castSucc) (P.pts i.succ) ≤ max M 0 := by
      by_cases hlo_cell : BddBelow (f '' setSection F (P.pts i.castSucc) (P.pts i.succ))
      · exact (csInf_le hlo_cell ⟨x, hx, rfl⟩).trans
          ((hM ⟨x, setSection_subset_of_Icc_subset F (cell_Icc_subset_set P i) hx, rfl⟩).trans
            (le_max_left M 0))
      · rw [lowerSetBound_def, Real.sInf_of_not_bddBelow hlo_cell]; exact le_max_right M 0
    exact mul_le_mul_of_nonneg_right hle (sub_nonneg_set_of_monotoneOn hS_mono P i)
  · rw [sub_eq_zero_of_not_nonempty_setSection hS_const
      (P.pts_mem_Icc i.castSucc).1 (P.pts_castSucc_le_succ i) (P.pts_mem_Icc i.succ).2 hne,
      mul_zero, mul_zero]
private lemma bddBelow_image_upperSetFSum {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ}
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hlo : BddBelow (f '' setSection F a b)) :
    BddBelow (upperSetFSum F S f '' (Set.univ : Set (IntervalSubdivision a b))) := by
  obtain ⟨m, hm⟩ := hlo; refine ⟨min m 0 * (S b - S a), ?_⟩; rintro _ ⟨P, -, rfl⟩
  rw [← Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last, Finset.mul_sum, upperSetFSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hne : (setSection F (P.pts i.castSucc) (P.pts i.succ)).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hle : min m 0 ≤ upperSetBound F f (P.pts i.castSucc) (P.pts i.succ) := by
      by_cases hhi_cell : BddAbove (f '' setSection F (P.pts i.castSucc) (P.pts i.succ))
      · exact (min_le_left m 0).trans
          ((hm ⟨x, setSection_subset_of_Icc_subset F (cell_Icc_subset_set P i) hx, rfl⟩).trans
            (le_csSup hhi_cell ⟨x, hx, rfl⟩))
      · rw [upperSetBound_def, Real.sSup_of_not_bddAbove hhi_cell]; exact min_le_right m 0
    exact mul_le_mul_of_nonneg_right hle (sub_nonneg_set_of_monotoneOn hS_mono P i)
  · rw [sub_eq_zero_of_not_nonempty_setSection hS_const
      (P.pts_mem_Icc i.castSucc).1 (P.pts_castSucc_le_succ i) (P.pts_mem_Icc i.succ).2 hne,
      mul_zero, mul_zero]
/-- Darboux `ε`-criterion for `IsSetFIntegrableOn`. -/
theorem isSetFIntegrableOn_of_forall_pos_exists_subdivision {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hlo : BddBelow (f '' setSection F a b)) (hhi : BddAbove (f '' setSection F a b))
    (h : ∀ ε > 0, ∃ P : IntervalSubdivision a b, upperSetFSum F S f P - lowerSetFSum F S f P < ε) :
    IsSetFIntegrableOn F S f a b := by
  refine ⟨hlo, hhi, le_antisymm
    (lowerSetFIntegral_le_upperSetFIntegral hab hS_mono hS_const hlo hhi) ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; obtain ⟨P, hP⟩ := h ε hε
  have hL : lowerSetFSum F S f P ≤ lowerSetFIntegral F S f a b :=
    le_csSup (bddAbove_image_lowerSetFSum hS_mono hS_const hhi) ⟨P, Set.mem_univ P, rfl⟩
  have hU : upperSetFIntegral F S f a b ≤ upperSetFSum F S f P :=
    csInf_le (bddBelow_image_upperSetFSum hS_mono hS_const hlo) ⟨P, Set.mem_univ P, rfl⟩
  linarith
/-- Lower bound on `setFIntegral` from a uniform lower bound `m ≤ f` on `F ∩ [a, b]`. -/
theorem mul_sub_le_setFIntegral {F : Set ℝ} {S f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hhi : BddAbove (f '' setSection F a b)) (hm : ∀ x ∈ setSection F a b, m ≤ f x) :
    m * (S b - S a) ≤ setFIntegral F S f a b := by
  let P := IntervalSubdivision.uniform hab 1 one_pos
  have hsum : m * (S b - S a) ≤ lowerSetFSum F S f P := by
    rw [← Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last,
      Finset.mul_sum, lowerSetFSum_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hne : (setSection F (P.pts i.castSucc) (P.pts i.succ)).Nonempty
    · have hle : m ≤ lowerSetBound F f (P.pts i.castSucc) (P.pts i.succ) :=
        le_csInf (hne.image f) (by
          rintro _ ⟨x, hx, rfl⟩
          exact hm x (setSection_subset_of_Icc_subset F (cell_Icc_subset_set P i) hx))
      exact mul_le_mul_of_nonneg_right hle (sub_nonneg_set_of_monotoneOn hS_mono P i)
    · rw [sub_eq_zero_of_not_nonempty_setSection hS_const
        (P.pts_mem_Icc i.castSucc).1 (P.pts_castSucc_le_succ i) (P.pts_mem_Icc i.succ).2 hne,
        mul_zero, mul_zero]
  exact hsum.trans
    (le_csSup (bddAbove_image_lowerSetFSum hS_mono hS_const hhi) ⟨P, Set.mem_univ P, rfl⟩)
/-- Upper bound on `setFIntegral` from a uniform upper bound `f ≤ M` on `F ∩ [a, b]`. -/
theorem setFIntegral_le_mul_sub {F : Set ℝ} {S f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hlo : BddBelow (f '' setSection F a b)) (hM : ∀ x ∈ setSection F a b, f x ≤ M) :
    setFIntegral F S f a b ≤ M * (S b - S a) := by
  have hhi : BddAbove (f '' setSection F a b) := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩
  rw [setFIntegral_def, lowerSetFIntegral_def]
  refine csSup_le (nonempty_image_lowerSetFSum hab) ?_; rintro _ ⟨P, -, rfl⟩
  refine (lowerSetFSum_le_upperSetFSum hS_mono hS_const hlo hhi P).trans ?_
  rw [← Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last, Finset.mul_sum, upperSetFSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hne : (setSection F (P.pts i.castSucc) (P.pts i.succ)).Nonempty
  · have hle : upperSetBound F f (P.pts i.castSucc) (P.pts i.succ) ≤ M :=
      csSup_le (hne.image f) (by
        rintro _ ⟨x, hx, rfl⟩
        exact hM x (setSection_subset_of_Icc_subset F (cell_Icc_subset_set P i) hx))
    exact mul_le_mul_of_nonneg_right hle (sub_nonneg_set_of_monotoneOn hS_mono P i)
  · rw [sub_eq_zero_of_not_nonempty_setSection hS_const
      (P.pts_mem_Icc i.castSucc).1 (P.pts_castSucc_le_succ i) (P.pts_mem_Icc i.succ).2 hne,
      mul_zero, mul_zero]
private lemma lowerSetFSum_joinSubdivision {F : Set ℝ} {S f : ℝ → ℝ} {a c b : ℝ}
    (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b) :
    lowerSetFSum F S f (joinSubdivision P₁ P₂) =
      lowerSetFSum F S f P₁ + lowerSetFSum F S f P₂ := by
  have hleft : ∀ k : Fin (P₁.n + 1),
      (joinSubdivision P₁ P₂).pts ⟨k.val, by simp only [joinSubdivision_n]; omega⟩ = P₁.pts k :=
    fun k ↦ by
      have hk : k.val ≤ P₁.n := Nat.le_of_lt_succ k.isLt
      change (if h : k.val ≤ P₁.n then P₁.pts ⟨k.val, Nat.lt_succ_of_le h⟩ else _) = P₁.pts k
      rw [dite_eq_left hk]
  have hright : ∀ k : Fin (P₂.n + 1),
      (joinSubdivision P₁ P₂).pts
        ⟨P₁.n + k.val, by simp only [joinSubdivision_n]; omega⟩ = P₂.pts k := by
    intro k; by_cases hk0 : k.val = 0
    · have hle : P₁.n + k.val ≤ P₁.n := by omega
      change (if h : P₁.n + k.val ≤ P₁.n then P₁.pts ⟨P₁.n + k.val, Nat.lt_succ_of_le h⟩ else _) =
        P₂.pts k
      rw [dite_eq_left hle, show (⟨P₁.n + k.val, by omega⟩ : Fin (P₁.n + 1)) = Fin.last P₁.n from
        Fin.ext (by simp [hk0]), P₁.pts_last, (Fin.ext hk0 : k = 0), P₂.pts_zero]
    · have hnot : ¬ (P₁.n + k.val ≤ P₁.n) := by omega
      change (if h : P₁.n + k.val ≤ P₁.n then _ else P₂.pts ⟨P₁.n + k.val - P₁.n, by omega⟩) =
        P₂.pts k
      rw [dite_eq_right hnot,
        show (⟨P₁.n + k.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = k from Fin.ext (by simp)]
  rw [lowerSetFSum_def, lowerSetFSum_def, lowerSetFSum_def,
    show (∑ i : Fin (joinSubdivision P₁ P₂).n,
        lowerSetBound F f ((joinSubdivision P₁ P₂).pts i.castSucc)
          ((joinSubdivision P₁ P₂).pts i.succ) *
          (S ((joinSubdivision P₁ P₂).pts i.succ) -
            S ((joinSubdivision P₁ P₂).pts i.castSucc))) =
      ∑ i : Fin (P₁.n + P₂.n),
        lowerSetBound F f
          ((joinSubdivision P₁ P₂).pts ⟨i.val, by simp only [joinSubdivision_n]; omega⟩)
          ((joinSubdivision P₁ P₂).pts ⟨i.val + 1, by simp only [joinSubdivision_n]; omega⟩) *
          (S ((joinSubdivision P₁ P₂).pts ⟨i.val + 1, by simp only [joinSubdivision_n]; omega⟩) -
            S ((joinSubdivision P₁ P₂).pts ⟨i.val, by simp only [joinSubdivision_n]; omega⟩))
          from rfl,
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ congrArg₂
      (fun x y ↦ lowerSetBound F f x y * (S y - S x)) (hleft i.castSucc) (hleft i.succ)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : (⟨(i.natAdd P₁.n).val + 1, by simp only [joinSubdivision_n]; omega⟩ :
        Fin ((joinSubdivision P₁ P₂).n + 1)) =
      ⟨P₁.n + i.succ.val, by simp only [joinSubdivision_n]; omega⟩ :=
      Fin.ext (by simp [Fin.val_natAdd, Fin.val_succ, Nat.add_assoc])
    exact congrArg₂ (fun x y ↦ lowerSetBound F f x y * (S y - S x))
      (hright i.castSucc) (hidx ▸ hright i.succ)
/-- Interval additivity of `lowerSetFIntegral` across `[a, c]` and `[c, b]`. -/
theorem lowerSetFIntegral_add_adjacent {F : Set ℝ} {S f : ℝ → ℝ} {a c b : ℝ}
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hlo : BddBelow (f '' setSection F a b)) (hhi : BddAbove (f '' setSection F a b))
    (hac : a ≤ c) (hcb : c ≤ b) :
    lowerSetFIntegral F S f a c + lowerSetFIntegral F S f c b = lowerSetFIntegral F S f a b := by
  have hS_ac : MonotoneOn S (Set.Icc a c) := hS_mono.mono (Set.Icc_subset_Icc_right hcb)
  have hS_cb : MonotoneOn S (Set.Icc c b) := hS_mono.mono (Set.Icc_subset_Icc_left hac)
  have hc_ac : ∀ u v, a ≤ u → u ≤ v → v ≤ c → Disjoint F (Set.Icc u v) → S u = S v :=
    fun u v hau huv hvc hd ↦ hS_const u v hau huv (hvc.trans hcb) hd
  have hc_cb : ∀ u v, c ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v :=
    fun u v hcu huv hvb hd ↦ hS_const u v (hac.trans hcu) huv hvb hd
  have hhi_ac := hhi.mono (Set.image_mono (setSection_subset_of_Icc_subset F
    (Set.Icc_subset_Icc_right hcb)))
  have hhi_cb := hhi.mono (Set.image_mono (setSection_subset_of_Icc_subset F
    (Set.Icc_subset_Icc_left hac)))
  refine le_antisymm ?_ ?_
  · rw [← le_sub_iff_add_le, lowerSetFIntegral_def]
    refine csSup_le (nonempty_image_lowerSetFSum hac) ?_; rintro _ ⟨P₁, -, rfl⟩
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', lowerSetFIntegral_def]
    refine csSup_le (nonempty_image_lowerSetFSum hcb) ?_; rintro _ ⟨P₂, -, rfl⟩
    rw [le_sub_iff_add_le', ← lowerSetFSum_joinSubdivision]
    exact le_csSup (bddAbove_image_lowerSetFSum hS_mono hS_const hhi)
      ⟨joinSubdivision P₁ P₂, Set.mem_univ _, rfl⟩
  · rw [lowerSetFIntegral_def]
    refine csSup_le (nonempty_image_lowerSetFSum (hac.trans hcb)) ?_; rintro _ ⟨P, -, rfl⟩
    obtain ⟨P₁, P₂, href⟩ := exists_joinSubdivision_refinement hac hcb P
    calc lowerSetFSum F S f P
          ≤ lowerSetFSum F S f (joinSubdivision P₁ P₂) :=
            lowerSetFSum_le_of_isRefinement hS_mono hS_const hlo href
      _ = lowerSetFSum F S f P₁ + lowerSetFSum F S f P₂ := lowerSetFSum_joinSubdivision P₁ P₂
      _ ≤ lowerSetFIntegral F S f a c + lowerSetFIntegral F S f c b :=
            add_le_add
              (le_csSup (bddAbove_image_lowerSetFSum hS_ac hc_ac hhi_ac) ⟨P₁, Set.mem_univ _, rfl⟩)
              (le_csSup (bddAbove_image_lowerSetFSum hS_cb hc_cb hhi_cb) ⟨P₂, Set.mem_univ _, rfl⟩)
/-- Interval additivity of `setFIntegral` across adjacent subintervals `[a, c]` and `[c, b]`. -/
theorem setFIntegral_add_adjacent {F : Set ℝ} {S f : ℝ → ℝ} {a c b : ℝ}
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hlo : BddBelow (f '' setSection F a b)) (hhi : BddAbove (f '' setSection F a b))
    (hac : a ≤ c) (hcb : c ≤ b) :
    setFIntegral F S f a c + setFIntegral F S f c b = setFIntegral F S f a b :=
  lowerSetFIntegral_add_adjacent hS_mono hS_const hlo hhi hac hcb
/-- The set $F^\alpha$-integral of a constant `c` over `[a, b]` (`a ≤ b`)
equals `c * (S b - S a)`. -/
theorem setFIntegral_const (F : Set ℝ) (S : ℝ → ℝ) (c : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v) :
    setFIntegral F S (fun _ ↦ c) a b = c * (S b - S a) := by
  have hne : Nonempty (IntervalSubdivision a b) := ⟨IntervalSubdivision.uniform hab 1 one_pos⟩
  have hsum : ∀ P : IntervalSubdivision a b,
      lowerSetFSum F S (fun _ ↦ c) P = c * (S b - S a) := fun P ↦ by
    rw [lowerSetFSum_def, ← Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hne_i : (setSection F (P.pts i.castSucc) (P.pts i.succ)).Nonempty
    · obtain ⟨x, hx⟩ := hne_i
      have hbd : lowerSetBound F (fun _ ↦ c) (P.pts i.castSucc) (P.pts i.succ) = c :=
        le_antisymm (csInf_le ⟨c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩ ⟨x, hx, rfl⟩)
          (le_csInf ⟨c, x, hx, rfl⟩ (by rintro _ ⟨_, _, rfl⟩; exact le_rfl))
      rw [hbd]
    · rw [sub_eq_zero_of_not_nonempty_setSection hS_const
        (P.pts_mem_Icc i.castSucc).1 (P.pts_castSucc_le_succ i) (P.pts_mem_Icc i.succ).2 hne_i,
        mul_zero, mul_zero]
  rw [setFIntegral_def, lowerSetFIntegral_def,
    image_univ_eq_singleton_set hne _ _ hsum, csSup_singleton]
/-- The set $F^\alpha$-integral over a degenerate interval `[a, a]` is `0`. -/
theorem setFIntegral_self (F : Set ℝ) (S f : ℝ → ℝ) (a : ℝ) : setFIntegral F S f a a = 0 := by
  have hne : Nonempty (IntervalSubdivision a a) := ⟨IntervalSubdivision.uniform le_rfl 1 one_pos⟩
  have hzero : ∀ P : IntervalSubdivision a a, lowerSetFSum F S f P = 0 := fun P ↦ by
    rw [lowerSetFSum_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [le_antisymm (P.pts_mem_Icc i.castSucc).2 (P.pts_mem_Icc i.castSucc).1,
      le_antisymm (P.pts_mem_Icc i.succ).2 (P.pts_mem_Icc i.succ).1]
  rw [setFIntegral_def, lowerSetFIntegral_def,
    image_univ_eq_singleton_set hne _ _ hzero, csSup_singleton]
/-- Every continuous function on `[a, b]` (`a ≤ b`) is set $F^\alpha$-integrable on `[a, b]`
whenever `S` is monotone on `[a, b]` and constant on intervals disjoint from `F`. -/
theorem isSetFIntegrableOn_of_continuousOn {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hf : ContinuousOn f (Set.Icc a b)) : IsSetFIntegrableOn F S f a b := by
  have hcomp : IsCompact (f '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hf
  have hsub_all : f '' setSection F a b ⊆ f '' Set.Icc a b := Set.image_mono Set.inter_subset_right
  refine isSetFIntegrableOn_of_forall_pos_exists_subdivision hab hS_mono hS_const
    (hcomp.bddBelow.mono hsub_all) (hcomp.bddAbove.mono hsub_all) fun ε hε ↦ ?_
  have hSab : 0 ≤ S b - S a :=
    sub_nonneg.mpr (hS_mono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab)
  rcases eq_or_lt_of_le hSab with hzero | hpos
  · let P := IntervalSubdivision.uniform hab 1 one_pos
    have hdiff : ∀ i : Fin P.n, S (P.pts i.succ) - S (P.pts i.castSucc) = 0 := fun i ↦ by
      linarith [hS_mono (Set.left_mem_Icc.mpr hab) (P.pts_mem_Icc i.castSucc)
          (P.pts_mem_Icc i.castSucc).1,
        hS_mono (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ) (P.pts_castSucc_le_succ i),
        hS_mono (P.pts_mem_Icc i.succ) (Set.right_mem_Icc.mpr hab) (P.pts_mem_Icc i.succ).2]
    refine ⟨P, ?_⟩
    rw [show upperSetFSum F S f P = 0 from Finset.sum_eq_zero fun i _ ↦ by rw [hdiff i, mul_zero],
      show lowerSetFSum F S f P = 0 from Finset.sum_eq_zero fun i _ ↦ by rw [hdiff i, mul_zero],
      sub_self]
    exact hε
  · set η : ℝ := ε / (2 * (S b - S a))
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) η (div_pos hε (mul_pos two_pos hpos))
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / δ)
    let P := IntervalSubdivision.uniform hab (k + 1) (Nat.succ_pos k)
    refine ⟨P, ?_⟩
    have hstep_lt : (b - a) / ((k + 1 : ℕ) : ℝ) < δ := by
      have hk1 : (b - a) / δ < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos k))]; linarith [(div_lt_iff₀ hδ).mp hk1]
    have hsum : upperSetFSum F S f P - lowerSetFSum F S f P ≤ η * (S b - S a) := by
      rw [upperSetFSum_def, lowerSetFSum_def, ← Finset.sum_sub_distrib,
        ← Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← sub_mul]
      by_cases hne : (setSection F (P.pts i.castSucc) (P.pts i.succ)).Nonempty
      · have hcell_lt : P.pts i.succ - P.pts i.castSucc < δ :=
          (P.sub_le_mesh i).trans_lt
            (by simpa only [P, IntervalSubdivision.mesh_uniform] using hstep_lt)
        have hosc : upperSetBound F f (P.pts i.castSucc) (P.pts i.succ) -
            lowerSetBound F f (P.pts i.castSucc) (P.pts i.succ) ≤ η := by
          rw [sub_le_iff_le_add']; refine csSup_le (hne.image f) ?_; rintro _ ⟨t₁, ht₁, rfl⟩
          rw [← sub_le_iff_le_add]; refine le_csInf (hne.image f) ?_; rintro _ ⟨t₂, ht₂, rfl⟩
          have hdf : dist (f t₁) (f t₂) < η :=
            hdist t₁ (cell_Icc_subset_set P i ht₁.2) t₂ (cell_Icc_subset_set P i ht₂.2) (by
              rw [Real.dist_eq, abs_lt]
              constructor <;> linarith [ht₁.2.1, ht₁.2.2, ht₂.2.1, ht₂.2.2])
          rw [Real.dist_eq, abs_lt] at hdf; linarith
        exact mul_le_mul_of_nonneg_right hosc (sub_nonneg_set_of_monotoneOn hS_mono P i)
      · rw [sub_eq_zero_of_not_nonempty_setSection hS_const
          (P.pts_mem_Icc i.castSucc).1 (P.pts_castSucc_le_succ i) (P.pts_mem_Icc i.succ).2 hne,
          mul_zero, mul_zero]
    have hη_mul : η * (S b - S a) = ε / 2 := by simp only [η]; field_simp [hpos.ne']
    linarith
private lemma abs_inv_mul_setFIntegral_sub_lt {F : Set ℝ} {S f : ℝ → ℝ} {a b p q v ε : ℝ}
    (hap : a ≤ p) (hpq : p < q) (hqb : q ≤ b) (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hSpq : S p ≠ S q) (hε : 0 < ε)
    (hlo : BddBelow (f '' setSection F a b)) (hhi : BddAbove (f '' setSection F a b))
    (hbound : ∀ s ∈ setSection F p q, |f s - v| < ε / 2) :
    |(S q - S p)⁻¹ * setFIntegral F S f p q - v| < ε := by
  have hSpos : 0 < S q - S p := sub_pos.mpr
    (lt_of_le_of_ne (hS_mono ⟨hap, hpq.le.trans hqb⟩ ⟨hap.trans hpq.le, hqb⟩ hpq.le) hSpq)
  have hsub_icc : Set.Icc p q ⊆ Set.Icc a b := Set.Icc_subset_Icc hap hqb
  have hsub_img : f '' setSection F p q ⊆ f '' setSection F a b :=
    Set.image_mono (setSection_subset_of_Icc_subset F hsub_icc)
  have hc_pq : ∀ u w, p ≤ u → u ≤ w → w ≤ q → Disjoint F (Set.Icc u w) → S u = S w :=
    fun u w hpu huw hwq hd ↦ hS_const u w (hap.trans hpu) huw (hwq.trans hqb) hd
  have hlow := mul_sub_le_setFIntegral (m := v - ε / 2) hpq.le (hS_mono.mono hsub_icc) hc_pq
    (hhi.mono hsub_img) fun s hs ↦ by have hb := (abs_lt.mp (hbound s hs)).1; linarith
  have hup := setFIntegral_le_mul_sub (M := v + ε / 2) hpq.le (hS_mono.mono hsub_icc) hc_pq
    (hlo.mono hsub_img) fun s hs ↦ by have hb := (abs_lt.mp (hbound s hs)).2; linarith
  have hinv_pos : 0 < (S q - S p)⁻¹ := inv_pos.mpr hSpos
  have hlow' : v - ε / 2 ≤ (S q - S p)⁻¹ * setFIntegral F S f p q := by
    have hmul := mul_le_mul_of_nonneg_left hlow hinv_pos.le
    have hlhs : (S q - S p)⁻¹ * ((v - ε / 2) * (S q - S p)) = v - ε / 2 := by
      field_simp [hSpos.ne']
    linarith
  have hup' : (S q - S p)⁻¹ * setFIntegral F S f p q ≤ v + ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hup hinv_pos.le
    have hrhs : (S q - S p)⁻¹ * ((v + ε / 2) * (S q - S p)) = v + ε / 2 := by
      field_simp [hSpos.ne']
    linarith
  rw [abs_lt]; constructor <;> linarith
/-- First Fundamental Theorem of $F^\alpha$-calculus on fractal sets: for `a ≤ b`, if `S` is
monotone on `[a, b]` and constant on intervals disjoint from `F`, and `f` is continuous on `[a, b]`,
then `x ↦ setFIntegral F S f a x` has set $F^\alpha$-derivative `f x` at every `x ∈ [a, b]`. -/
theorem hasFDerivSetAt_setFIntegral {F : Set ℝ} {S f : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hS_mono : MonotoneOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hf : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    HasFDerivSetAt (F ∩ Set.Icc a b) S (fun s ↦ setFIntegral F S f a s) x (f x) := by
  have _ := hS_mono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hcomp : IsCompact (f '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hf
  have hsub_all : f '' setSection F a b ⊆ f '' Set.Icc a b := Set.image_mono Set.inter_subset_right
  have hlo_ab : BddBelow (f '' setSection F a b) := hcomp.bddBelow.mono hsub_all
  have hhi_ab : BddAbove (f '' setSection F a b) := hcomp.bddAbove.mono hsub_all
  rw [hasFDerivSetAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hf_close⟩ := Metric.continuousOn_iff.mp hf x hx (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x' hx' hSne hdist ↦ ?_⟩
  rcases lt_or_gt_of_ne (fun h : x' = x ↦ hSne (by rw [h])) with hlt | hgt
  · have hsub_ax : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
    have hadd : setFIntegral F S f a x' + setFIntegral F S f x' x = setFIntegral F S f a x :=
      setFIntegral_add_adjacent (hS_mono.mono hsub_ax)
        (fun u v hau huv hvx hd ↦ hS_const u v hau huv (hvx.trans hx.2) hd)
        (hlo_ab.mono (Set.image_mono (setSection_subset_of_Icc_subset F hsub_ax)))
        (hhi_ab.mono (Set.image_mono (setSection_subset_of_Icc_subset F hsub_ax)))
        hx'.2.1 hlt.le
    have hquot : (S x' - S x)⁻¹ * (setFIntegral F S f a x' - setFIntegral F S f a x) =
        (S x - S x')⁻¹ * setFIntegral F S f x' x := by
      rw [show setFIntegral F S f a x' - setFIntegral F S f a x = -setFIntegral F S f x' x by
        linarith, show S x' - S x = -(S x - S x') by ring, inv_neg, neg_mul_neg]
    rw [hquot]
    refine abs_inv_mul_setFIntegral_sub_lt hx'.2.1 hlt hx.2 hS_mono hS_const hSne hε hlo_ab hhi_ab
      fun s hs ↦ ?_
    have hst : dist s x < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2.2)]
      rw [abs_of_neg (sub_neg.mpr hlt)] at hdist; linarith [hs.2.1]
    simpa only [Real.dist_eq] using hf_close s (Set.Icc_subset_Icc hx'.2.1 hx.2 hs.2) hst
  · have hsub_ax' : Set.Icc a x' ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx'.2.2
    have hadd : setFIntegral F S f a x + setFIntegral F S f x x' = setFIntegral F S f a x' :=
      setFIntegral_add_adjacent (hS_mono.mono hsub_ax')
        (fun u v hau huv hvx' hd ↦ hS_const u v hau huv (hvx'.trans hx'.2.2) hd)
        (hlo_ab.mono (Set.image_mono (setSection_subset_of_Icc_subset F hsub_ax')))
        (hhi_ab.mono (Set.image_mono (setSection_subset_of_Icc_subset F hsub_ax')))
        hx.1 hgt.le
    rw [show setFIntegral F S f a x' - setFIntegral F S f a x = setFIntegral F S f x x' by linarith]
    refine abs_inv_mul_setFIntegral_sub_lt hx.1 hgt hx'.2.2 hS_mono hS_const hSne.symm hε
      hlo_ab hhi_ab fun s hs ↦ ?_
    have hst : dist s x < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2.1)]
      rw [abs_of_pos (sub_pos.mpr hgt)] at hdist; linarith [hs.2.2]
    simpa only [Real.dist_eq] using hf_close s (Set.Icc_subset_Icc hx.1 hx'.2.2 hs.2) hst
private lemma exists_seq_mem_setSection_tendsto {F : Set ℝ} {S : ℝ → ℝ} {a b p q c : ℝ}
    (hap : a ≤ p) (hpq : p < q) (hqb : q ≤ b)
    (hS_mono : StrictMonoOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hc : c ∈ Set.Icc p q) :
    ∃ xseq : ℕ → ℝ, (∀ k, xseq k ∈ setSection F p q) ∧ Tendsto xseq atTop (nhds c) := by
  classical
  have happrox : ∀ k : ℕ, ∃ xk ∈ setSection F p q, |xk - c| ≤ 1 / ((k : ℝ) + 1) := by
    intro k; have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr (by positivity)
    let u := max p (c - 1 / ((k : ℝ) + 1)); let v := min q (c + 1 / ((k : ℝ) + 1))
    have huv : u < v :=
      max_lt (lt_min hpq (by linarith [hc.1])) (lt_min (by linarith [hc.2]) (by linarith))
    have hu_icc : u ∈ Set.Icc a b :=
      ⟨hap.trans (le_max_left _ _), (huv.le.trans (min_le_left _ _)).trans hqb⟩
    have hv_icc : v ∈ Set.Icc a b :=
      ⟨hap.trans ((le_max_left _ _).trans huv.le), (min_le_left _ _).trans hqb⟩
    have hnotdisj : ¬ Disjoint F (Set.Icc u v) := fun hd ↦ (hS_mono hu_icc hv_icc huv).ne
      (hS_const u v (hap.trans (le_max_left _ _)) huv.le ((min_le_left _ _).trans hqb) hd)
    obtain ⟨xk, hxkF, hxk_uv⟩ := Set.not_disjoint_iff.mp hnotdisj
    refine ⟨xk, ⟨hxkF, (le_max_left _ _).trans hxk_uv.1, hxk_uv.2.trans (min_le_left _ _)⟩, ?_⟩
    rw [abs_le]
    constructor <;> linarith [(le_max_right _ _).trans hxk_uv.1, hxk_uv.2.trans (min_le_right _ _)]
  choose xseq hxseq_mem hxseq_dist using happrox
  refine ⟨xseq, hxseq_mem, Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  refine ⟨N, fun k hk ↦ ?_⟩; rw [Real.dist_eq]
  have hk1 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hdiv : 1 / ((k : ℝ) + 1) < η := by
    rw [div_lt_iff₀ (by positivity)]; have h1 : 1 < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN; nlinarith
  exact (hxseq_dist k).trans_lt hdiv
private lemma exists_dist_lt_of_continuousOn_injOn_set {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (hinj : Set.InjOn φ (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s ∈ Set.Icc a b, |φ s - φ t| < δ → |s - t| < η := by
  let K : Set ℝ := Set.Icc a b ∩ {s : ℝ | η ≤ |s - t|}
  have hK_closed : IsClosed K := isClosed_Icc.inter
    (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hImg_closed : IsClosed (φ '' K) :=
    ((isCompact_Icc.of_isClosed_subset hK_closed inter_subset_left).image_of_continuousOn
      (hφ.mono inter_subset_left)).isClosed
  have hnotmem : φ t ∉ φ '' K := by
    rintro ⟨s, ⟨hs_icc, hs_far⟩, hseq⟩
    have hle : η ≤ |s - t| := hs_far
    rw [hinj hs_icc ht hseq, sub_self, abs_zero] at hle; exact not_lt_of_ge hle hη
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hImg_closed.isOpen_compl (φ t) hnotmem
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩; by_contra hge
  exact hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hdist) ⟨s, ⟨hs, le_of_not_gt hge⟩, rfl⟩
private lemma exists_hasFDerivSetAt_eq_slope {F : Set ℝ} {S f h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hS_mono : StrictMonoOn S (Set.Icc a b)) (hS_cont : ContinuousOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasFDerivSetAt (F ∩ Set.Icc a b) S f t (h t)) :
    ∃ c ∈ Set.Ioo a b, h c * (S b - S a) = f b - f a := by
  classical
  have hSab : S a < S b := hS_mono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hS_img : S '' Set.Icc a b = Set.Icc (S a) (S b) :=
    hS_cont.image_Icc_of_monotoneOn hab.le hS_mono.monotoneOn
  let Sinv : ℝ → ℝ := Function.invFunOn S (Set.Icc a b)
  have hSinv_mem : ∀ y ∈ Set.Icc (S a) (S b), Sinv y ∈ Set.Icc a b := fun y hy ↦ by
    rw [← hS_img] at hy; exact Function.invFunOn_mem hy
  have hS_Sinv : ∀ y ∈ Set.Icc (S a) (S b), S (Sinv y) = y := fun y hy ↦ by
    rw [← hS_img] at hy; exact Function.invFunOn_eq hy
  have hSinv_S : ∀ t ∈ Set.Icc a b, Sinv (S t) = t := fun t ht ↦
    hS_mono.injOn (hSinv_mem (S t) (hS_img ▸ ⟨t, ht, rfl⟩)) ht
      (hS_Sinv (S t) (hS_img ▸ ⟨t, ht, rfl⟩))
  have hSinv_Ioo : ∀ y ∈ Set.Ioo (S a) (S b), Sinv y ∈ Set.Ioo a b := fun y hy ↦ by
    have hmem := hSinv_mem y (Ioo_subset_Icc_self hy)
    refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ hy.1.ne' ?_,
      lt_of_le_of_ne hmem.2 fun heq ↦ hy.2.ne ?_⟩
    · rw [← hS_Sinv y (Ioo_subset_Icc_self hy), ← heq]
    · rw [← hS_Sinv y (Ioo_subset_Icc_self hy), heq]
  have hSinv_cont : ContinuousOn Sinv (Set.Icc (S a) (S b)) := by
    rw [Metric.continuousOn_iff]; intro y hy η hη
    obtain ⟨δ, hδ, hlt⟩ := exists_dist_lt_of_continuousOn_injOn_set hS_cont hS_mono.injOn
      (hSinv_mem y hy) hη
    refine ⟨δ, hδ, fun y' hy' hdist ↦ ?_⟩; rw [Real.dist_eq] at hdist ⊢
    exact hlt (Sinv y') (hSinv_mem y' hy') (by rwa [hS_Sinv y' hy', hS_Sinv y hy])
  let Φ : ℝ → ℝ := fun y ↦ f (Sinv y)
  have hΦ_cont : ContinuousOn Φ (Set.Icc (S a) (S b)) := hf_cont.comp hSinv_cont hSinv_mem
  have hΦ_deriv : ∀ y ∈ Set.Ioo (S a) (S b), HasDerivAt Φ (h (Sinv y)) y := by
    intro y hy; have hy_icc : y ∈ Set.Icc (S a) (S b) := Ioo_subset_Icc_self hy
    have ht : Sinv y ∈ Set.Ioo a b := hSinv_Ioo y hy
    have ht_icc : Sinv y ∈ Set.Icc a b := Ioo_subset_Icc_self ht
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ₁, hδ₁, hq⟩ := (hasFDerivSetAt_iff.mp (hf_deriv (Sinv y) ht)) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hinv_close⟩ := Metric.continuousOn_iff.mp hSinv_cont y hy_icc δ₁ hδ₁
    let δ : ℝ := min δ₂ (min (y - S a) (S b - y))
    have hδ : 0 < δ := lt_min hδ₂ (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
    refine ⟨δ, hδ, fun y' hy'ne hdist ↦ ?_⟩
    have hy'dist : |y' - y| < δ := by simpa only [Real.dist_eq] using hdist
    have hy'_icc : y' ∈ Set.Icc (S a) (S b) := by
      have h1 : |y' - y| < y - S a := hy'dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : |y' - y| < S b - y := hy'dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [abs_lt] at h1 h2; exact ⟨by linarith, by linarith⟩
    have ht'_icc : Sinv y' ∈ Set.Icc a b := hSinv_mem y' hy'_icc
    have ht'_close : |Sinv y' - Sinv y| < δ₁ := by
      simpa only [Real.dist_eq] using hinv_close y' hy'_icc (hdist.trans_le (min_le_left _ _))
    obtain ⟨xseq, hxseq_mem, hxseq_tendsto⟩ :=
      exists_seq_mem_setSection_tendsto le_rfl hab le_rfl hS_mono hS_const ht'_icc
    have hxseq_within : Tendsto xseq atTop (nhdsWithin (Sinv y') (Set.Icc a b)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxseq_tendsto
        (Eventually.of_forall fun k ↦ (hxseq_mem k).2)
    have hS_lim : Tendsto (fun k ↦ S (xseq k)) atTop (nhds (S (Sinv y'))) :=
      (hS_cont (Sinv y') ht'_icc).tendsto.comp hxseq_within
    have hf_lim : Tendsto (fun k ↦ f (xseq k)) atTop (nhds (f (Sinv y'))) :=
      (hf_cont (Sinv y') ht'_icc).tendsto.comp hxseq_within
    have hne0 : S (Sinv y') - S (Sinv y) ≠ 0 := by
      rw [hS_Sinv y' hy'_icc, hS_Sinv y hy_icc]; exact sub_ne_zero.mpr hy'ne
    have hq_lim : Tendsto
        (fun k ↦ |(S (xseq k) - S (Sinv y))⁻¹ * (f (xseq k) - f (Sinv y)) - h (Sinv y)|)
        atTop (nhds |(S (Sinv y') - S (Sinv y))⁻¹ * (f (Sinv y') - f (Sinv y)) - h (Sinv y)|) :=
      (((hS_lim.sub_const _).inv₀ hne0).mul (hf_lim.sub_const _)).sub_const _ |>.abs
    have hev_close : ∀ᶠ k in atTop, |xseq k - Sinv y| < δ₁ := by
      have hball_mem := Metric.ball_mem_nhds (Sinv y') (sub_pos.mpr ht'_close)
      filter_upwards [hxseq_tendsto hball_mem] with k hk
      change xseq k ∈ Metric.ball (Sinv y') (δ₁ - |Sinv y' - Sinv y|) at hk
      rw [Metric.mem_ball, Real.dist_eq] at hk
      have htri : |xseq k - Sinv y| ≤ |xseq k - Sinv y'| + |Sinv y' - Sinv y| := by
        simpa [sub_add_sub_cancel] using abs_add_le (xseq k - Sinv y') (Sinv y' - Sinv y)
      linarith
    have hev_ne : ∀ᶠ k in atTop, S (xseq k) ≠ S (Sinv y) :=
      hS_lim.eventually_ne (by rw [hS_Sinv y' hy'_icc, hS_Sinv y hy_icc]; exact hy'ne)
    have hle_half :
        |(S (Sinv y') - S (Sinv y))⁻¹ * (f (Sinv y') - f (Sinv y)) - h (Sinv y)| ≤ ε / 2 := by
      refine le_of_tendsto hq_lim ?_
      filter_upwards [hev_close, hev_ne] with k hk_close hk_ne
      exact (hq (xseq k) (hxseq_mem k) hk_ne hk_close).le
    rw [hS_Sinv y' hy'_icc, hS_Sinv y hy_icc] at hle_half
    simpa only [Φ, Function.comp_apply, Real.dist_eq, slope_def_field, div_eq_inv_mul]
      using hle_half.trans_lt (half_lt_self hε)
  obtain ⟨y₀, hy₀, hslope⟩ :=
    exists_hasDerivAt_eq_slope Φ (fun y ↦ h (Sinv y)) hSab hΦ_cont hΦ_deriv
  refine ⟨Sinv y₀, hSinv_Ioo y₀ hy₀, ?_⟩
  have hΦa : Φ (S a) = f a := by dsimp only [Φ]; rw [hSinv_S a (left_mem_Icc.mpr hab.le)]
  have hΦb : Φ (S b) = f b := by dsimp only [Φ]; rw [hSinv_S b (right_mem_Icc.mpr hab.le)]
  rw [hΦa, hΦb] at hslope; rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hSab.ne')]
/-- Second Fundamental Theorem of $F^\alpha$-calculus on fractal sets (`HasFDerivSetAt` form):
for `a ≤ b`, if `S` is strictly increasing, continuous on `[a, b]`, and constant on intervals
disjoint from `F`, `f` is continuous on `[a, b]` with interior set $F^\alpha$-derivative `h`, and
`h` is continuous on `[a, b]`, then `setFIntegral F S h a b = f b - f a`. -/
theorem setFIntegral_eq_sub_of_hasFDerivSetAt {F : Set ℝ} {S f h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hS_mono : StrictMonoOn S (Set.Icc a b)) (hS_cont : ContinuousOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasFDerivSetAt (F ∩ Set.Icc a b) S f t (h t))
    (hh_cont : ContinuousOn h (Set.Icc a b)) :
    setFIntegral F S h a b = f b - f a := by
  have hh_int : IsSetFIntegrableOn F S h a b :=
    isSetFIntegrableOn_of_continuousOn hab hS_mono.monotoneOn hS_const hh_cont
  have hlo : BddBelow (h '' setSection F a b) := (isSetFIntegrableOn_iff.mp hh_int).1
  have hhi : BddAbove (h '' setSection F a b) := (isSetFIntegrableOn_iff.mp hh_int).2.1
  have hcell : ∀ P : IntervalSubdivision a b,
      lowerSetFSum F S h P ≤ f b - f a ∧ f b - f a ≤ upperSetFSum F S h P := by
    intro P
    rw [lowerSetFSum_def, upperSetFSum_def,
      ← Order.sum_sub_apply_of_endpoints f P.pts_zero P.pts_last]
    have hstep : ∀ i : Fin P.n,
        lowerSetBound F h (P.pts i.castSucc) (P.pts i.succ) *
            (S (P.pts i.succ) - S (P.pts i.castSucc)) ≤ f (P.pts i.succ) - f (P.pts i.castSucc) ∧
          f (P.pts i.succ) - f (P.pts i.castSucc) ≤
            upperSetBound F h (P.pts i.castSucc) (P.pts i.succ) *
              (S (P.pts i.succ) - S (P.pts i.castSucc)) := by
      intro i
      have hsub : Set.Icc (P.pts i.castSucc) (P.pts i.succ) ⊆ Set.Icc a b := cell_Icc_subset_set P i
      rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
      · simp [heq]
      · obtain ⟨c, hc, heq⟩ := exists_hasFDerivSetAt_eq_slope hlt (hS_mono.mono hsub)
          (hS_cont.mono hsub)
          (fun u v hpu huv hwq hd ↦ hS_const u v ((P.pts_mem_Icc i.castSucc).1.trans hpu) huv
            (hwq.trans (P.pts_mem_Icc i.succ).2) hd)
          (hf_cont.mono hsub)
          (fun t ht ↦ (hf_deriv t ⟨(P.pts_mem_Icc i.castSucc).1.trans_lt ht.1,
            ht.2.trans_le (P.pts_mem_Icc i.succ).2⟩).mono
            (Set.inter_subset_inter_right F hsub))
        have hSnonneg : 0 ≤ S (P.pts i.succ) - S (P.pts i.castSucc) :=
          sub_nonneg_set_of_monotoneOn hS_mono.monotoneOn P i
        have hlo_cell := hlo.mono (Set.image_mono (setSection_subset_of_Icc_subset F hsub))
        have hhi_cell := hhi.mono (Set.image_mono (setSection_subset_of_Icc_subset F hsub))
        obtain ⟨xseq, hxseq_mem, hxseq_tendsto⟩ := exists_seq_mem_setSection_tendsto
          (P.pts_mem_Icc i.castSucc).1 hlt (P.pts_mem_Icc i.succ).2 hS_mono hS_const
          (Ioo_subset_Icc_self hc)
        have hh_lim : Tendsto (fun k ↦ h (xseq k)) atTop (nhds (h c)) :=
          (hh_cont c (hsub (Ioo_subset_Icc_self hc))).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxseq_tendsto
              (Eventually.of_forall fun k ↦ hsub (hxseq_mem k).2))
        have hlow_hc : lowerSetBound F h (P.pts i.castSucc) (P.pts i.succ) ≤ h c :=
          ge_of_tendsto hh_lim (Eventually.of_forall fun k ↦
            csInf_le hlo_cell ⟨xseq k, hxseq_mem k, rfl⟩)
        have hup_hc : h c ≤ upperSetBound F h (P.pts i.castSucc) (P.pts i.succ) :=
          le_of_tendsto hh_lim (Eventually.of_forall fun k ↦
            le_csSup hhi_cell ⟨xseq k, hxseq_mem k, rfl⟩)
        rw [← heq]
        exact ⟨mul_le_mul_of_nonneg_right hlow_hc hSnonneg,
          mul_le_mul_of_nonneg_right hup_hc hSnonneg⟩
    exact ⟨Finset.sum_le_sum fun i _ ↦ (hstep i).1, Finset.sum_le_sum fun i _ ↦ (hstep i).2⟩
  refine le_antisymm ?_ ?_
  · rw [setFIntegral_def, lowerSetFIntegral_def]
    refine csSup_le (nonempty_image_lowerSetFSum hab) ?_; rintro _ ⟨P, -, rfl⟩; exact (hcell P).1
  · rw [setFIntegral_def, (isSetFIntegrableOn_iff.mp hh_int).2.2, upperSetFIntegral_def]
    refine le_csInf (nonempty_image_upperSetFSum hab) ?_; rintro _ ⟨P, -, rfl⟩; exact (hcell P).2
/-- Second Fundamental Theorem of $F^\alpha$-calculus on fractal sets expressed via
`fDerivSet`. -/
theorem setFIntegral_fDerivSet_eq_sub {F : Set ℝ} {S f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : Set.Ioo a b ⊆ F) (hS_mono : StrictMonoOn S (Set.Icc a b))
    (hS_cont : ContinuousOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ t ∈ Set.Ioo a b, ∃ d, HasFDerivSetAt (F ∩ Set.Icc a b) S f t d)
    (hh_cont : ContinuousOn (fDerivSet (F ∩ Set.Icc a b) S f) (Set.Icc a b)) :
    setFIntegral F S (fDerivSet (F ∩ Set.Icc a b) S f) a b = f b - f a := by
  refine setFIntegral_eq_sub_of_hasFDerivSetAt hab hS_mono hS_cont hS_const hf_cont ?_ hh_cont
  intro t ht; obtain ⟨d, hd⟩ := hf_deriv t ht
  have ht_mem : t ∈ F ∩ Set.Icc a b := ⟨hF ht, Ioo_subset_Icc_self ht⟩
  have hneBot : (nhdsWithin t {x' ∈ F ∩ Set.Icc a b | S x' ≠ S t}).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]; intro ε hε
    let s := min ((t + b) / 2) (t + ε / 2)
    have hts : t < s := lt_min (by linarith [ht.2]) (by linarith)
    have hsb : s < b := (min_le_left _ _).trans_lt (by linarith [ht.2])
    have hs_icc : s ∈ Set.Icc a b := ⟨ht.1.le.trans hts.le, hsb.le⟩
    refine ⟨s, ⟨⟨hF ⟨ht.1.trans hts, hsb⟩, hs_icc⟩,
      (hS_mono (Ioo_subset_Icc_self ht) hs_icc hts).ne'⟩, ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hts)]
    linarith [min_le_right ((t + b) / 2) (t + ε / 2)]
  have heq : fDerivSet (F ∩ Set.Icc a b) S f t = d := hd.fDerivSet_eq ht_mem hneBot
  rwa [heq]
/-- Conjugacy with classical interval integration: when `S` is strictly increasing and
continuous on `[a, b]` and constant on intervals disjoint from `F`, and `g` is continuous on
`[S a, S b]`, `setFIntegral F S (g ∘ S) a b = ∫ s in (S a)..(S b), g s`. -/
theorem setFIntegral_comp_staircase_eq_intervalIntegral {F : Set ℝ} {S g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hS_mono : StrictMonoOn S (Set.Icc a b))
    (hS_cont : ContinuousOn S (Set.Icc a b))
    (hS_const : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Disjoint F (Set.Icc u v) → S u = S v)
    (hg : ContinuousOn g (Set.Icc (S a) (S b))) :
    setFIntegral F S (g ∘ S) a b = ∫ s in (S a)..(S b), g s := by
  have hSab : S a ≤ S b := hS_mono.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hg_int : IntervalIntegrable g MeasureTheory.volume (S a) (S b) :=
    hg.intervalIntegrable_of_Icc hSab
  let G : ℝ → ℝ := fun u ↦ ∫ s in (S a)..u, g s
  have hG_cont : ContinuousOn G (Set.Icc (S a) (S b)) := by
    have hg_uIcc : MeasureTheory.IntegrableOn g [[S a, S b]] MeasureTheory.volume := by
      rw [uIcc_of_le hSab]; exact hg.integrableOn_Icc
    have hcont := intervalIntegral.continuousOn_primitive_interval hg_uIcc
    rwa [uIcc_of_le hSab] at hcont
  have hS_maps : Set.MapsTo S (Set.Icc a b) (Set.Icc (S a) (S b)) := fun t ht ↦
    ⟨hS_mono.monotoneOn (left_mem_Icc.mpr hab) ht ht.1,
      hS_mono.monotoneOn ht (right_mem_Icc.mpr hab) ht.2⟩
  have hGS_deriv : ∀ t ∈ Set.Ioo a b, HasFDerivSetAt (F ∩ Set.Icc a b) S (G ∘ S) t ((g ∘ S) t) := by
    intro t ht; have ht_icc : t ∈ Set.Icc a b := Ioo_subset_Icc_self ht
    have hSat : S a < S t := hS_mono (left_mem_Icc.mpr hab) ht_icc ht.1
    have hStb : S t < S b := hS_mono ht_icc (right_mem_Icc.mpr hab) ht.2
    have hderiv_G : HasDerivAt G (g (S t)) (S t) :=
      intervalIntegral.integral_hasDerivAt_right
        (hg_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hSat.le hStb.le)))
        ((hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (S t) ⟨hSat, hStb⟩)
        (hg.continuousAt (Icc_mem_nhds hSat hStb))
    exact hasFDerivSetAt_comp_staircase hderiv_G ((hS_cont t ht_icc).mono Set.inter_subset_right)
  have hftc := setFIntegral_eq_sub_of_hasFDerivSetAt hab hS_mono hS_cont hS_const
    (hG_cont.comp hS_cont hS_maps) hGS_deriv (hg.comp hS_cont hS_maps)
  simpa [G, intervalIntegral.integral_same] using hftc

end SetIntegral

end PaperLib.FractalCurveCalculus
