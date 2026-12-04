/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.MassAction
public import PaperLib.Analysis.ODE.QuasiFejer
public import PaperLib.Analysis.ODE.SignVector

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Siphon Dynamics and Boundary Persistence for Mass-Action Networks

Positive-orthant invariance, stoichiometric compatibility and ω-limit equilibrium properties,
structural siphons, and the Angeli--De Leenheer--Sontag boundary ω-limit siphon theorem for
finite mass-action chemical reaction networks:

1. **Positive-orthant invariance (`ODE.MassActionNetwork.pos_along_trajectory_on_Ici`)**:
   Vol'pert's theorem that any solution starting in `PaperLib.ODE.posOrthant σ` stays in
   `PaperLib.ODE.posOrthant σ` for all future times `t ≥ a` under nonnegative rates.
2. **Stoichiometric subspace & ω-limit equilibrium**:
   - `ODE.MassActionNetwork.sub_mem_stoichiometricSubspace_of_hasDerivAt`: trajectory increments
     `x b - x a` lie in `M.stoichiometricSubspace ℝ`.
   - `ODE.MassActionNetwork.mem_stoichiometricSubspace_sub_omegaLimitSet`: every ω-limit point
     `xStar ∈ ODE.omegaLimitSet x` satisfies `xStar - x a ∈ M.stoichiometricSubspace ℝ`.
   - `ODE.MassActionNetwork.massActionDrift_eq_zero_of_tendsto`: every convergent trajectory limit
     is an equilibrium (`M.massActionDrift xStar = 0`).
3. **Siphons & compatibility disjointness**:
   - `ODE.MassActionNetwork.IsSiphon` with `_def`, `_iff`, `.nonempty`, and `_withRate_iff` API.
   - `ODE.MassActionNetwork.compatClass_disjoint_posOrthant_of_conservation_supp`: a nonnegative
     state whose zero locus contains the support of a nontrivial nonnegative conservation law
     cannot lie in the stoichiometric compatibility class of any strictly positive state.
4. **Angeli--De Leenheer--Sontag boundary siphon theorem**:
   - `ODE.MassActionNetwork.isSiphon_zeroSupport_of_mem_omegaLimitSet`: for strictly positive
     rates and nonnegative initial data, any nonempty zero-support `{i | xStar i = 0}` of an
     ω-limit point `xStar ∈ ODE.omegaLimitSet x` is a siphon of `M`.
5. **Michaelis--Menten witnesses**:
   - `ODE.MassActionNetwork.isSiphon_enzymeComplex_michaelisMentenNetwork` (`{0, 2}`),
   - `ODE.MassActionNetwork.isSiphon_substrateComplexProduct_michaelisMentenNetwork`
     (`{1, 2, 3}`),
   - `ODE.MassActionNetwork.not_isSiphon_freeEnzyme_michaelisMentenNetwork` (`{0}`).

## Main declarations

- `ODE.MassActionNetwork.pos_along_trajectory_on_Ici`
- `ODE.MassActionNetwork.sub_mem_stoichiometricSubspace_of_hasDerivAt`
- `ODE.MassActionNetwork.mem_stoichiometricSubspace_sub_omegaLimitSet`
- `ODE.MassActionNetwork.massActionDrift_eq_zero_of_tendsto`
- `ODE.MassActionNetwork.IsSiphon`, `ODE.MassActionNetwork.isSiphon_def`,
  `ODE.MassActionNetwork.isSiphon_iff`, `ODE.MassActionNetwork.IsSiphon.nonempty`,
  `ODE.MassActionNetwork.isSiphon_withRate_iff`
- `ODE.MassActionNetwork.compatClass_disjoint_posOrthant_of_conservation_supp`
- `ODE.MassActionNetwork.isSiphon_zeroSupport_of_mem_omegaLimitSet`
- `ODE.MassActionNetwork.isSiphon_enzymeComplex_michaelisMentenNetwork`
- `ODE.MassActionNetwork.isSiphon_substrateComplexProduct_michaelisMentenNetwork`
- `ODE.MassActionNetwork.not_isSiphon_freeEnzyme_michaelisMentenNetwork`
-/

public section

open Filter Finset Matrix Set
open scoped Matrix Topology

namespace ODE.MassActionNetwork

/-! ## Positive-Orthant Forward Invariance -/

section PositiveOrthant

variable {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]

/-- **Vol'pert's positive-orthant forward invariance**: along any continuous trajectory `x`
solving `x' = M.massActionDrift (x t)` on `(a, ∞)` with nonnegative rates and strictly positive
initial state `x a ∈ PaperLib.ODE.posOrthant σ`, every coordinate remains strictly positive for all
`t ≥ a`. -/
theorem pos_along_trajectory_on_Ici (M : MassActionNetwork σ κ ρ ℝ) (hr : M.HasNonnegRates)
    {a : ℝ} {x : ℝ → σ → ℝ} (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    (hxa : x a ∈ PaperLib.ODE.posOrthant σ) : ∀ t ≥ a, x t ∈ PaperLib.ODE.posOrthant σ := by
  classical
  intro t ht i
  have hnn : ∀ s ≥ a, ∀ k, 0 ≤ x s k :=
    M.nonneg_along_trajectory_on_Ici hr hx_cont hx_deriv (fun k ↦ (hxa k).le)
  rcases eq_or_lt_of_le ht with rfl | _hat
  · exact hxa i
  · obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn
      (hx_cont.mono Icc_subset_Ici_self)).isBounded.subset_closedBall (0 : σ → ℝ)
    set R₁ : ℝ := max R 1
    have hR₁_ge : 1 ≤ R₁ := le_max_right R 1
    have hx_le : ∀ s ∈ Icc a t, ∀ k : σ, x s k ≤ R₁ := fun s hs k ↦ by
      have hmem := hR (mem_image_of_mem x hs)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hnorm : |x s k| ≤ ‖x s‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (x s) k
      exact (le_abs_self (x s k)).trans (hnorm.trans (hmem.trans (le_max_left R 1)))
    set C : ℝ := ∑ j : ρ, M.rate j * (M.complexMatrix i (M.sourceComplex j) : ℝ) *
      ∏ k : σ, R₁ ^ M.complexMatrix k (M.sourceComplex j)
    have hdrift_ge : ∀ s ∈ Icc a t, -(C * x s i) ≤ M.massActionDrift (x s) i := by
      intro s hs
      have hsnn : ∀ k, 0 ≤ x s k := hnn s hs.1
      rw [massActionDrift_eq_sum_unitReactionDrift, Finset.sum_apply, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, unitReactionDrift_apply]
      cases hm : M.complexMatrix i (M.sourceComplex j) with
      | zero =>
        have hterm_nn : 0 ≤ M.rate j * (M.stoichiometricMatrixRing ℝ i j *
            M.complexMonomial (x s) (M.sourceComplex j)) := by
          refine mul_nonneg (hr j) (mul_nonneg ?_ (M.complexMonomial_nonneg hsnn _))
          rw [stoichiometricMatrixRing_apply, hm, Nat.cast_zero, sub_zero]
          exact Nat.cast_nonneg _
        have hneg_le : -(M.rate j * (0 : ℕ) *
            (∏ k : σ, R₁ ^ M.complexMatrix k (M.sourceComplex j)) * x s i) ≤ 0 := by
          simp
        exact hneg_le.trans hterm_nn
      | succ m' =>
        have hsplit : M.complexMonomial (x s) (M.sourceComplex j) =
            x s i * (x s i ^ m' * ∏ k ∈ Finset.univ.erase i,
              x s k ^ M.complexMatrix k (M.sourceComplex j)) := by
          rw [complexMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            hm, pow_succ', mul_assoc]
        have hRsplit : ∏ k : σ, R₁ ^ M.complexMatrix k (M.sourceComplex j) =
            R₁ ^ (m' + 1) * ∏ k ∈ Finset.univ.erase i,
              R₁ ^ M.complexMatrix k (M.sourceComplex j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hm]
        have hpow_le : x s i ^ m' * ∏ k ∈ Finset.univ.erase i,
            x s k ^ M.complexMatrix k (M.sourceComplex j) ≤
            ∏ k : σ, R₁ ^ M.complexMatrix k (M.sourceComplex j) := by
          rw [hRsplit]
          refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun k _ ↦ pow_nonneg (hsnn k) _)
            (pow_nonneg (by linarith) _)
          · exact (pow_le_pow_left₀ (hsnn i) (hx_le s hs i) m').trans
              (pow_le_pow_right₀ hR₁_ge (Nat.le_succ m'))
          · refine Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (hsnn k) _) fun k _ ↦ ?_
            exact pow_le_pow_left₀ (hsnn k) (hx_le s hs k) _
        have hstoich_ge : -((m' + 1 : ℕ) : ℝ) ≤ M.stoichiometricMatrixRing ℝ i j := by
          rw [stoichiometricMatrixRing_apply, hm]
          linarith [show (0 : ℝ) ≤ (M.complexMatrix i (M.targetComplex j) : ℝ) from
            Nat.cast_nonneg _]
        have hmono_nn : 0 ≤ M.complexMonomial (x s) (M.sourceComplex j) :=
          M.complexMonomial_nonneg hsnn _
        calc -(M.rate j * ((m' + 1 : ℕ) : ℝ) *
              (∏ k : σ, R₁ ^ M.complexMatrix k (M.sourceComplex j)) * x s i)
          _ ≤ -(M.rate j * ((m' + 1 : ℕ) : ℝ) *
              (x s i ^ m' * ∏ k ∈ Finset.univ.erase i,
                x s k ^ M.complexMatrix k (M.sourceComplex j)) * x s i) := by
              rw [neg_le_neg_iff]
              refine mul_le_mul_of_nonneg_right ?_ (hsnn i)
              exact mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (hr j) (Nat.cast_nonneg _))
          _ = M.rate j * (-((m' + 1 : ℕ) : ℝ) *
              M.complexMonomial (x s) (M.sourceComplex j)) := by
              rw [hsplit]; ring
          _ ≤ M.rate j * (M.stoichiometricMatrixRing ℝ i j *
              M.complexMonomial (x s) (M.sourceComplex j)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstoich_ge hmono_nn) (hr j)
    let g : ℝ → ℝ := fun s ↦ Real.exp (C * s) * x s i
    have hg_cont : ContinuousOn g (Icc a t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((continuous_apply i).comp_continuousOn (hx_cont.mono Icc_subset_Ici_self))
    have hg_deriv : ∀ s ∈ interior (Icc a t),
        HasDerivWithinAt g (Real.exp (C * s) * (M.massActionDrift (x s) i + C * x s i))
          (interior (Icc a t)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hxs : HasDerivAt (fun u ↦ x u i) (M.massActionDrift (x s) i) s :=
        hasDerivAt_pi.mp (hx_deriv s hs.1) i
      have hexp : HasDerivAt (fun u ↦ Real.exp (C * u)) (Real.exp (C * s) * C) s := by
        simpa [mul_one] using ((hasDerivAt_id s).const_mul C).exp
      have hg' : HasDerivAt g (Real.exp (C * s) * (M.massActionDrift (x s) i + C * x s i)) s := by
        convert hexp.mul hxs using 1
        ring
      exact hg'.hasDerivWithinAt
    have hg_mono : MonotoneOn g (Icc a t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) hg_cont hg_deriv fun s hs ↦ by
        rw [interior_Icc] at hs
        have hle := hdrift_ge s (Ioo_subset_Icc_self hs)
        exact mul_nonneg (Real.exp_pos _).le (by linarith)
    have hg_le : g a ≤ g t := hg_mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    exact pos_of_mul_pos_right
      (lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hxa i)) hg_le) (Real.exp_pos _).le

end PositiveOrthant

/-! ## Stoichiometric Compatibility and ω-Limit Equilibria -/

section StoichiometryAndOmega

variable {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]

/-- Along any continuous trajectory `x` on `[a, b]` solving `x' = M.massActionDrift (x t)` on
`(a, b)`, the displacement `x b - x a` lies in `M.stoichiometricSubspace ℝ`. -/
theorem sub_mem_stoichiometricSubspace_of_hasDerivAt (M : MassActionNetwork σ κ ρ ℝ)
    {a b : ℝ} (hab : a ≤ b) {x : ℝ → σ → ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (M.massActionDrift (x t)) t) :
    x b - x a ∈ M.stoichiometricSubspace ℝ := by
  rw [← PaperLib.ODE.orthCompl_orthCompl (M.stoichiometricSubspace ℝ),
    PaperLib.ODE.mem_orthCompl_iff]
  intro w hw
  have hfi : M.IsStoichiometricFirstIntegral w :=
    (M.isStoichiometricFirstIntegral_iff_forall_mem_stoichiometricSubspace w).mpr fun v hv ↦ by
      rw [dotProduct_comm]
      exact hw v hv
  have hconst := M.dotProduct_eq_const_of_isStoichiometricFirstIntegral hfi hx_cont hx_deriv b
    ⟨hab, le_rfl⟩
  rw [dotProduct_sub, hconst, sub_self]

/-- Every ω-limit point `xStar ∈ ODE.omegaLimitSet x` of a trajectory on `[a, ∞)` lies in the
same stoichiometric compatibility class `x a + M.stoichiometricSubspace ℝ`. -/
theorem mem_stoichiometricSubspace_sub_omegaLimitSet (M : MassActionNetwork σ κ ρ ℝ)
    {a : ℝ} {x : ℝ → σ → ℝ} (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    {xStar : σ → ℝ} (hxStar : xStar ∈ ODE.omegaLimitSet x) :
    xStar - x a ∈ M.stoichiometricSubspace ℝ := by
  obtain ⟨t, ht_ge, _, hlim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge a).mp hxStar
  have hmem : ∀ k : ℕ, x (t k) - x a ∈ M.stoichiometricSubspace ℝ := fun k ↦
    M.sub_mem_stoichiometricSubspace_of_hasDerivAt (ht_ge k)
      (hx_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl)))
      (fun s hs ↦ hx_deriv s hs.1)
  have hclosed : IsClosed (M.stoichiometricSubspace ℝ : Set (σ → ℝ)) :=
    Submodule.isClosed_of_finiteDimensional (M.stoichiometricSubspace ℝ)
  exact hclosed.mem_of_tendsto (hlim.sub tendsto_const_nhds) (Eventually.of_forall hmem)

/-- Any convergent trajectory `x t → xStar` of `M.massActionDrift` converges to an equilibrium
`M.massActionDrift xStar = 0`. -/
theorem massActionDrift_eq_zero_of_tendsto (M : MassActionNetwork σ κ ρ ℝ)
    {a : ℝ} {x : ℝ → σ → ℝ} {xStar : σ → ℝ} (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    (hlim : Tendsto x atTop (𝓝 xStar)) : M.massActionDrift xStar = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i : σ, M.massActionDrift xStar i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  set c : ℝ := M.massActionDrift xStar i
  have hc_pos : 0 < |c| := abs_pos.mpr hi
  have hdrift_lim : Tendsto (fun t ↦ M.massActionDrift (x t) i) atTop (𝓝 c) :=
    ((continuous_apply i).comp M.continuous_massActionDrift).continuousAt.tendsto.comp hlim
  have hcoord_lim : Tendsto (fun t ↦ x t i) atTop (𝓝 (xStar i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hlim
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hdrift_lim (|c| / 2) (half_pos hc_pos)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hcoord_lim 1 zero_lt_one
  set T : ℝ := max a (max T₁ T₂)
  have hTa : a ≤ T := le_max_left _ _
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  set t : ℝ := T + 4 / |c| + 1
  have hTt : T < t := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hc_pos]
  have hsub : Icc T t ⊆ Ici a := fun _ hs ↦ hTa.trans hs.1
  have hmvt := exists_hasDerivAt_eq_slope (fun s ↦ x s i) (fun s ↦ M.massActionDrift (x s) i)
    hTt ((continuous_apply i).comp_continuousOn (hx_cont.mono hsub))
    (fun s hs ↦ hasDerivAt_pi.mp (hx_deriv s (hTa.trans_lt hs.1)) i)
  obtain ⟨s, hs, hslope⟩ := hmvt
  have hslope' : x t i - x T i = M.massActionDrift (x s) i * (t - T) := by
    rw [eq_div_iff (sub_ne_zero.mpr hTt.ne')] at hslope
    linarith
  have hs_dist : dist (M.massActionDrift (x s) i) c < |c| / 2 :=
    hT₁ s (hTT₁.trans hs.1.le)
  have hmag_ge : |c| / 2 ≤ |M.massActionDrift (x s) i| := by
    rw [Real.dist_eq] at hs_dist
    have htri : |c| - |M.massActionDrift (x s) i| ≤ |M.massActionDrift (x s) i - c| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    linarith
  have hdiff_ge : 2 ≤ |x t i - x T i| := by
    rw [hslope', abs_mul, abs_of_pos (sub_pos.mpr hTt)]
    have hlen : 4 / |c| ≤ t - T := by dsimp [t]; linarith
    have hmul := mul_le_mul hmag_ge hlen (div_nonneg (by norm_num) hc_pos.le) (abs_nonneg _)
    have hcancel : |c| / 2 * (4 / |c|) = 2 := by
      field_simp [hc_pos.ne']
      norm_num
    linarith
  have ht_dist : |x t i - xStar i| < 1 := by
    simpa [Real.dist_eq] using hT₂ t (hTT₂.trans hTt.le)
  have hT_dist : |x T i - xStar i| < 1 := by
    simpa [Real.dist_eq] using hT₂ T hTT₂
  have hdiff_lt : |x t i - x T i| < 2 := by
    calc |x t i - x T i| = |(x t i - xStar i) - (x T i - xStar i)| := by ring_nf
      _ ≤ |x t i - xStar i| + |x T i - xStar i| := abs_sub _ _
      _ < 1 + 1 := add_lt_add ht_dist hT_dist
      _ = 2 := by norm_num
  linarith

end StoichiometryAndOmega

/-! ## Siphons and Compatibility-Class Disjointness -/

section Siphons

variable {σ κ ρ R S : Type*}

/-- A **siphon** (also called a semi-locking set) of a mass-action network `M` is a nonempty
subset `Z : Set σ` of species such that every reaction producing any species in `Z` also consumes
at least one species in `Z`. -/
def IsSiphon (M : MassActionNetwork σ κ ρ R) (Z : Set σ) : Prop :=
  Z.Nonempty ∧ ∀ (r : ρ), ∀ i ∈ Z,
    M.complexMatrix i (M.targetComplex r) ≠ 0 →
    ∃ j ∈ Z, M.complexMatrix j (M.sourceComplex r) ≠ 0

/-- Definitional unfolding of `ODE.MassActionNetwork.IsSiphon`. -/
theorem isSiphon_def (M : MassActionNetwork σ κ ρ R) (Z : Set σ) :
    M.IsSiphon Z = (Z.Nonempty ∧ ∀ (r : ρ), ∀ i ∈ Z,
      M.complexMatrix i (M.targetComplex r) ≠ 0 →
      ∃ j ∈ Z, M.complexMatrix j (M.sourceComplex r) ≠ 0) := by
  rw [IsSiphon]

/-- Characterization of `ODE.MassActionNetwork.IsSiphon`. -/
@[grind =]
theorem isSiphon_iff (M : MassActionNetwork σ κ ρ R) (Z : Set σ) :
    M.IsSiphon Z ↔ Z.Nonempty ∧ ∀ (r : ρ), ∀ i ∈ Z,
      M.complexMatrix i (M.targetComplex r) ≠ 0 →
      ∃ j ∈ Z, M.complexMatrix j (M.sourceComplex r) ≠ 0 := by
  rw [isSiphon_def]

/-- Every siphon is nonempty. -/
theorem IsSiphon.nonempty {M : MassActionNetwork σ κ ρ R} {Z : Set σ}
    (hZ : M.IsSiphon Z) : Z.Nonempty := by
  rw [isSiphon_iff] at hZ
  exact hZ.1

/-- Replacing the rate constants preserves the siphon property. -/
@[simp, grind =]
theorem isSiphon_withRate_iff (M : MassActionNetwork σ κ ρ R) (k : ρ → S) (Z : Set σ) :
    (M.withRate k).IsSiphon Z ↔ M.IsSiphon Z := by
  simp only [isSiphon_iff, withRate_complexMatrix, withRate_targetComplex, withRate_sourceComplex]

/-- If a vector `xStar` vanishes on the support of a nontrivial nonnegative stoichiometric first
integral `w`, then the stoichiometric compatibility class of `xStar` is disjoint from the
strictly positive orthant `PaperLib.ODE.posOrthant σ`. -/
theorem compatClass_disjoint_posOrthant_of_conservation_supp [Fintype σ]
    (M : MassActionNetwork σ κ ρ ℝ) {xStar w : σ → ℝ}
    (hw : M.IsStoichiometricFirstIntegral w) (hw_nn : ∀ i, 0 ≤ w i) (hw_ne : w ≠ 0)
    (hsupp : {i | w i ≠ 0} ⊆ {i | xStar i = 0}) :
    ∀ x₀ ∈ PaperLib.ODE.posOrthant σ, xStar - x₀ ∉ M.stoichiometricSubspace ℝ := by
  intro x₀ hx₀ hmem
  have hzero_star : w ⬝ᵥ xStar = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hxi : xStar i = 0 := hsupp hwi
      simp [hxi]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, w i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw_ne (funext hall)
  have hwi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw_nn i₀) (Ne.symm hi₀)
  have hterm_pos : 0 < w i₀ * x₀ i₀ := mul_pos hwi₀_pos (hx₀ i₀)
  have hdot_pos : 0 < w ⬝ᵥ x₀ := lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (f := fun i ↦ w i * x₀ i)
      (fun i _ ↦ mul_nonneg (hw_nn i) (hx₀ i).le) (Finset.mem_univ i₀))
  have hdot_zero : w ⬝ᵥ (xStar - x₀) = 0 :=
    (M.isStoichiometricFirstIntegral_iff_forall_mem_stoichiometricSubspace w).mp hw _ hmem
  rw [dotProduct_sub, hzero_star, zero_sub, neg_eq_zero] at hdot_zero
  exact hdot_pos.ne' hdot_zero

end Siphons

/-! ## Angeli--De Leenheer--Sontag Boundary ω-Limit Siphon Theorem -/

section BoundarySiphon

variable {σ κ ρ : Type*} [Fintype σ] [Fintype ρ]

/-- **Angeli--De Leenheer--Sontag (2007, Proposition 5.4)**: for a mass-action network with
strictly positive rate constants and a trajectory starting in the nonnegative orthant, if
`xStar ∈ ODE.omegaLimitSet x` has nonempty zero support `Z = {i | xStar i = 0}`, then `Z` is a
siphon of `M`. -/
theorem isSiphon_zeroSupport_of_mem_omegaLimitSet (M : MassActionNetwork σ κ ρ ℝ)
    (hr : M.HasPosRates) {a : ℝ} {x : ℝ → σ → ℝ} (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    (hxa : ∀ i, 0 ≤ x a i) {xStar : σ → ℝ} (hxStar : xStar ∈ ODE.omegaLimitSet x)
    (hne : {i | xStar i = 0}.Nonempty) : M.IsSiphon {i | xStar i = 0} := by
  classical
  have hx_nn : ∀ t ≥ a, ∀ j, 0 ≤ x t j :=
    M.nonneg_along_trajectory_on_Ici hr.hasNonnegRates hx_cont hx_deriv hxa
  obtain ⟨t_seq, ht_ge, ht_lim, hx_lim⟩ :=
    (ODE.mem_omegaLimitSet_iff_exists_seq_ge a).mp hxStar
  have hxStar_nn : ∀ j, 0 ≤ xStar j := fun j ↦ ge_of_tendsto
    ((continuous_apply j).continuousAt.tendsto.comp hx_lim)
    (Eventually.of_forall fun k ↦ hx_nn (t_seq k) (ht_ge k) j)
  by_contra hnot
  rw [isSiphon_iff] at hnot
  push Not at hnot
  obtain ⟨r, i, hiZ, htgt_ne, hsrc_zero⟩ := hnot hne
  have hxi : xStar i = 0 := hiZ
  have hunit_nn : ∀ q : ρ, 0 ≤ M.unitReactionDrift q xStar i :=
    fun q ↦ M.unitReactionDrift_nonneg_of_coord_eq_zero hxStar_nn hxi q
  have hsrc_i : M.complexMatrix i (M.sourceComplex r) = 0 := hsrc_zero i hxi
  have hmono_r_pos : 0 < M.complexMonomial xStar (M.sourceComplex r) := by
    rw [complexMonomial_def]
    refine Finset.prod_pos fun j _ ↦ ?_
    by_cases hj : xStar j = 0
    · rw [hsrc_zero j hj, pow_zero]
      exact zero_lt_one
    · exact pow_pos (lt_of_le_of_ne (hxStar_nn j) (Ne.symm hj)) _
  have hunit_r_pos : 0 < M.unitReactionDrift r xStar i := by
    rw [unitReactionDrift_apply, stoichiometricMatrixRing_apply, hsrc_i, Nat.cast_zero, sub_zero]
    exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero htgt_ne)) hmono_r_pos
  have hdrift_pos : 0 < M.massActionDrift xStar i := by
    rw [massActionDrift_eq_sum_unitReactionDrift, Finset.sum_apply]
    refine lt_of_lt_of_le (by
      simpa only [Pi.smul_apply, smul_eq_mul] using mul_pos (hr r) hunit_r_pos) ?_
    refine Finset.single_le_sum (f := fun q ↦ (M.rate q • M.unitReactionDrift q xStar) i)
      (fun q _ ↦ ?_) (Finset.mem_univ r)
    simpa only [Pi.smul_apply, smul_eq_mul] using mul_nonneg (hr q).le (hunit_nn q)
  set δ : ℝ := M.massActionDrift xStar i
  have hcont_i : ContinuousAt (fun y ↦ M.massActionDrift y i) xStar :=
    ((continuous_apply i).comp M.continuous_massActionDrift).continuousAt
  obtain ⟨ε', hε'_pos, hε'⟩ := Metric.continuousAt_iff.mp hcont_i (δ / 2) (half_pos hdrift_pos)
  set ε : ℝ := ε' / 2
  have hε_pos : 0 < ε := half_pos hε'_pos
  have hdrift_lb : ∀ y, dist y xStar ≤ ε → δ / 2 ≤ M.massActionDrift y i := fun y hy ↦ by
    have hlt : dist y xStar < ε' := hy.trans_lt (half_lt_self hε'_pos)
    have hdy := hε' hlt
    rw [Real.dist_eq, abs_sub_lt_iff] at hdy
    linarith
  have hK_bdd : BddAbove ((fun y ↦ ‖M.massActionDrift y‖) '' Metric.closedBall xStar ε) :=
    ((isCompact_closedBall xStar ε).image
      (continuous_norm.comp M.continuous_massActionDrift)).bddAbove
  obtain ⟨K₀, hK₀⟩ := hK_bdd
  set K : ℝ := max K₀ 1
  have hK_ge_one : 1 ≤ K := le_max_right K₀ 1
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge_one
  have hnorm_le : ∀ y ∈ Metric.closedBall xStar ε, ‖M.massActionDrift y‖ ≤ K := fun y hy ↦
    (hK₀ (mem_image_of_mem _ hy)).trans (le_max_left K₀ 1)
  set τ : ℝ := ε / (4 * K)
  have hτ_pos : 0 < τ := div_pos hε_pos (mul_pos (by norm_num) hK_pos)
  set η : ℝ := min (ε / 2) ((δ / 2) * τ)
  have hη_pos : 0 < η := lt_min (half_pos hε_pos) (mul_pos (half_pos hdrift_pos) hτ_pos)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht_lim.eventually (eventually_gt_atTop (a + τ)))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hx_lim η hη_pos
  set k : ℕ := max N₁ N₂
  set T₀ : ℝ := t_seq k
  have hT₀_gt : a + τ < T₀ := hN₁ k (le_max_left _ _)
  have hT₀_dist : dist (x T₀) xStar < η := hN₂ k (le_max_right _ _)
  have hT₀_ball : dist (x T₀) xStar < ε / 2 := hT₀_dist.trans_le (min_le_left _ _)
  have hT₀_coord : x T₀ i < (δ / 2) * τ := by
    have hle : x T₀ i ≤ dist (x T₀) xStar := by
      have h1 : |x T₀ i - xStar i| ≤ ‖x T₀ - xStar‖ := by
        simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x T₀ - xStar) i
      rw [hxi, sub_zero] at h1
      rw [dist_eq_norm]
      exact (le_abs_self _).trans h1
    exact hle.trans_lt (hT₀_dist.trans_le (min_le_right _ _))
  have hIcc_sub : Icc (T₀ - τ) T₀ ⊆ Ici a := fun s hs ↦ by
    change a ≤ s; linarith [hs.1]
  have hstay : ∀ s ∈ Icc (T₀ - τ) T₀, x s ∈ Metric.closedBall xStar ε := by
    by_contra hexit
    push Not at hexit
    obtain ⟨s₀, hs₀_mem, hs₀_out⟩ := hexit
    rw [Metric.mem_closedBall, not_le] at hs₀_out
    let B : Set ℝ := {s ∈ Icc (T₀ - τ) T₀ | ε ≤ dist (x s) xStar}
    have hB_ne : B.Nonempty := ⟨s₀, hs₀_mem, hs₀_out.le⟩
    have hB_bdd : BddAbove B := ⟨T₀, fun _ hs ↦ hs.1.2⟩
    have hB_closed : IsClosed B := by
      have hcont_dist : ContinuousOn (fun s ↦ dist (x s) xStar) (Icc (T₀ - τ) T₀) :=
        continuous_dist.comp_continuousOn ((hx_cont.mono hIcc_sub).prodMk continuousOn_const)
      exact hcont_dist.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set s₁ : ℝ := sSup B
    have hs₁_mem : s₁ ∈ B := hB_closed.csSup_mem hB_ne hB_bdd
    have hs₁_ge_eps : ε ≤ dist (x s₁) xStar := hs₁_mem.2
    have hs₁_lt_T₀ : s₁ < T₀ := by
      refine lt_of_le_of_ne hs₁_mem.1.2 fun h_eq ↦ ?_
      rw [h_eq] at hs₁_ge_eps
      linarith
    have hIoc_lt : ∀ s ∈ Ioc s₁ T₀, dist (x s) xStar < ε := fun s hs ↦ by
      by_contra hnot_lt
      rw [not_lt] at hnot_lt
      have hs_in_B : s ∈ B := ⟨⟨hs₁_mem.1.1.trans hs.1.le, hs.2⟩, hnot_lt⟩
      exact (le_csSup hB_bdd hs_in_B).not_gt hs.1
    have hs₁_le_eps : dist (x s₁) xStar ≤ ε := by
      have hsub_s₁ : Icc s₁ T₀ ⊆ Ici a := fun s hs ↦ hIcc_sub ⟨hs₁_mem.1.1.trans hs.1, hs.2⟩
      have hcont_dist : ContinuousOn (fun s ↦ dist (x s) xStar) (Icc s₁ T₀) :=
        continuous_dist.comp_continuousOn ((hx_cont.mono hsub_s₁).prodMk continuousOn_const)
      have hcont_s₁ : ContinuousWithinAt (fun s ↦ dist (x s) xStar) (Icc s₁ T₀) s₁ :=
        hcont_dist s₁ (left_mem_Icc.mpr hs₁_lt_T₀.le)
      have hnhds : ∀ᶠ s in 𝓝[>] s₁, dist (x s) xStar ≤ ε := by
        filter_upwards [Ioc_mem_nhdsGT hs₁_lt_T₀] with s hs
        exact (hIoc_lt s hs).le
      have hle_filt : 𝓝[>] s₁ ≤ 𝓝[Icc s₁ T₀] s₁ :=
        nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hs₁_lt_T₀) Ioc_subset_Icc_self)
      exact le_of_tendsto (hcont_s₁.tendsto.mono_left hle_filt) hnhds
    have hball_s₁ : ∀ s ∈ Icc s₁ T₀, x s ∈ Metric.closedBall xStar ε := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact hs₁_le_eps
      · exact (hIoc_lt s ⟨hlt, hs.2⟩).le
    have hmvt_norm : ‖x T₀ - x s₁‖ ≤ K * (T₀ - s₁) := by
      have hsub_le := (convex_Icc s₁ T₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := x) (f' := fun s ↦ M.massActionDrift (x s))
        (fun s hs ↦ (hx_deriv s (by
          change a < s; linarith [hs₁_mem.1.1, hs.1])).hasDerivWithinAt)
        (fun s hs ↦ hnorm_le (x s) (hball_s₁ s hs))
        (left_mem_Icc.mpr hs₁_lt_T₀.le) (right_mem_Icc.mpr hs₁_lt_T₀.le)
      simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs₁_lt_T₀)] using hsub_le
    have hstep_le : dist (x s₁) (x T₀) ≤ ε / 4 := by
      rw [dist_comm, dist_eq_norm]
      have hlen : T₀ - s₁ ≤ τ := by linarith [hs₁_mem.1.1]
      calc ‖x T₀ - x s₁‖ ≤ K * (T₀ - s₁) := hmvt_norm
        _ ≤ K * τ := mul_le_mul_of_nonneg_left hlen hK_pos.le
        _ = ε / 4 := by dsimp [τ]; field_simp [hK_pos.ne']
    have htri : dist (x s₁) xStar ≤ dist (x s₁) (x T₀) + dist (x T₀) xStar :=
      dist_triangle _ _ _
    linarith
  have hmvt_coord := exists_hasDerivAt_eq_slope
    (fun s ↦ x s i) (fun s ↦ M.massActionDrift (x s) i) (show T₀ - τ < T₀ by linarith)
    ((continuous_apply i).comp_continuousOn (hx_cont.mono hIcc_sub))
    (fun s hs ↦ hasDerivAt_pi.mp (hx_deriv s (by change a < s; linarith [hs.1])) i)
  obtain ⟨c, hc_mem, hc_slope⟩ := hmvt_coord
  have hdrift_c : δ / 2 ≤ M.massActionDrift (x c) i :=
    hdrift_lb (x c) (hstay c (Ioo_subset_Icc_self hc_mem))
  have hslope' : x T₀ i - x (T₀ - τ) i = M.massActionDrift (x c) i * τ := by
    have hτ_eq : T₀ - (T₀ - τ) = τ := by ring
    rw [hτ_eq, eq_div_iff hτ_pos.ne'] at hc_slope
    linarith
  have hlb_diff : (δ / 2) * τ ≤ x T₀ i - x (T₀ - τ) i := by
    rw [hslope']
    exact mul_le_mul_of_nonneg_right hdrift_c hτ_pos.le
  have hneg : x (T₀ - τ) i < 0 := by linarith
  have hnonneg : 0 ≤ x (T₀ - τ) i := hx_nn (T₀ - τ) (by linarith) i
  linarith

end BoundarySiphon

/-! ## Michaelis--Menten Siphon Witnesses -/

section Witnesses

/-- The enzyme-complex set `{0, 2}` (`{E, C}`) is a siphon of the reversible Michaelis--Menten
network. -/
theorem isSiphon_enzymeComplex_michaelisMentenNetwork :
    (ODE.michaelisMentenNetwork (1 : ℝ) 1 1 1).IsSiphon ({0, 2} : Set (Fin 4)) := by
  rw [isSiphon_iff]
  refine ⟨⟨0, by simp⟩, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The substrate-complex-product set `{1, 2, 3}` (`{S, C, P}`) is a siphon of the reversible
Michaelis--Menten network. -/
theorem isSiphon_substrateComplexProduct_michaelisMentenNetwork :
    (ODE.michaelisMentenNetwork (1 : ℝ) 1 1 1).IsSiphon ({1, 2, 3} : Set (Fin 4)) := by
  rw [isSiphon_iff]
  refine ⟨⟨1, by simp⟩, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Negative witness: free enzyme alone (`{0}`) is not a siphon of the reversible
Michaelis--Menten network, since reaction `1 : C → E + S` produces `E` without consuming `E`. -/
theorem not_isSiphon_freeEnzyme_michaelisMentenNetwork :
    ¬ (ODE.michaelisMentenNetwork (1 : ℝ) 1 1 1).IsSiphon ({0} : Set (Fin 4)) := by
  intro h
  rw [isSiphon_iff] at h
  obtain ⟨j, hj, hj_src⟩ := h.2 1 0 (by simp) (by decide)
  simp only [Set.mem_singleton_iff] at hj
  subst hj
  exact absurd hj_src (by decide)

end Witnesses

end ODE.MassActionNetwork
