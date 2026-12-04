/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Optimization.Minimax.TwoSidedPL.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Gradient Descent–Ascent Vector Fields and Local Convergence under Two-Sided PL

This module develops continuous-time gradient descent–ascent (GDA) vector fields on `ℝ × ℝ` and
proves local asymptotic convergence of forward GDA trajectories under the two-sided
Polyak–Łojasiewicz (PL) condition on compact rectangles:

1. **GDA vector fields and $C^1$ regularity**: `PaperLib.Optimization.gdaVectorField` and its
   restricted counterpart `PaperLib.Optimization.gdaVectorFieldWithin`, agreement on open
   interiors, guarded evaluation from `HasFDerivAt`, and preservation of $C^m$ regularity on open
   domains.
2. **Open-domain Planar Indirect Lyapunov Theorem**:
   `PaperLib.Optimization.exists_ball_globalForwardODESol_tendsto_of_hurwitz_open` upgrades local
   asymptotic stability of a planar equilibrium with Hurwitz linearization (`M.trace < 0`,
   `0 < M.det`) from `Set.univ` to an open domain `U ⊆ ℝ × ℝ`, yielding a ball of initial states
   inside `U` whose global forward trajectories exist uniquely on `[0, ∞)` in `U` and converge to
   `x₀`.
3. **Local convergence of GDA under two-sided PL**:
   `PaperLib.Optimization.gda_jacobian_hurwitz_of_satisfiesTwoSidedPLOn` derives the Hurwitz GDA
   Jacobian from `PaperLib.Optimization.iteratedDerivWithin_two_pos_of_satisfiesPLOn` and Clairaut
   symmetry, and `PaperLib.Optimization.gda_local_convergence_of_satisfiesTwoSidedPLOn` (with
   unit-square specializations `PaperLib.Optimization.gda_local_convergence_unitSquare` and
   `PaperLib.Optimization.gda_local_convergence_unitSquare_of_contDiff`) establishes local
   convergence of GDA trajectories to interior critical points with non-constant coordinate
   slices.
4. **Active and sharpness witnesses**: private non-vacuity witness for the active coupled saddle
   `x^2/2 + xy - y^2/2` and private sharpness counterexample `-y^2/2` when the horizontal critical
   slice is constant.

## Main declarations

* `PaperLib.Optimization.gdaVectorField`, `PaperLib.Optimization.gdaVectorField_def`,
  `PaperLib.Optimization.gdaVectorField_apply`.
* `PaperLib.Optimization.gdaVectorFieldWithin`,
  `PaperLib.Optimization.gdaVectorFieldWithin_def`,
  `PaperLib.Optimization.gdaVectorFieldWithin_apply`,
  `PaperLib.Optimization.gdaVectorFieldWithin_eq_gdaVectorField_of_mem_interior`,
  `PaperLib.Optimization.gdaVectorField_eq_of_hasFDerivAt`,
  `PaperLib.Optimization.contDiffOn_gdaVectorField_of_contDiffOn_le`,
  `PaperLib.Optimization.contDiffOn_gdaVectorField_of_contDiffOn`,
  `PaperLib.Optimization.contDiffOn_gdaVectorFieldWithin_of_contDiffOn_le`,
  `PaperLib.Optimization.contDiffOn_gdaVectorFieldWithin_of_contDiffOn`.
* `PaperLib.Optimization.exists_ball_globalForwardODESol_tendsto_of_hurwitz_open`.
* `PaperLib.Optimization.gda_jacobian_hurwitz_of_satisfiesTwoSidedPLOn`,
  `PaperLib.Optimization.gda_local_convergence_of_satisfiesTwoSidedPLOn`,
  `PaperLib.Optimization.gda_local_convergence_unitSquare`,
  `PaperLib.Optimization.gda_local_convergence_unitSquare_of_contDiff`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### Continuous-time GDA vector fields and regularity -/

section VectorFields

/-- Continuous-time gradient descent–ascent (GDA) vector field `(-∂ₓ f, ∂ᵧ f)` of
`f : ℝ × ℝ → ℝ` at `p = (x, y)`, evaluated via slice `deriv`s. -/
noncomputable def gdaVectorField (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-deriv (fun x' ↦ f (x', p.2)) p.1, deriv (fun y' ↦ f (p.1, y')) p.2)

/-- Defining formula for `PaperLib.Optimization.gdaVectorField`. -/
theorem gdaVectorField_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gdaVectorField f p =
      (-deriv (fun x' ↦ f (x', p.2)) p.1, deriv (fun y' ↦ f (p.1, y')) p.2) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Optimization.gdaVectorField`. -/
@[simp, grind =]
theorem gdaVectorField_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gdaVectorField f p =
      (-deriv (fun x' ↦ f (x', p.2)) p.1, deriv (fun y' ↦ f (p.1, y')) p.2) := by
  rfl

/-- Restricted continuous-time GDA vector field of `f : ℝ × ℝ → ℝ` relative to sets `I J : Set ℝ`
at `p = (x, y)`, evaluated via `derivWithin`. -/
noncomputable def gdaVectorFieldWithin (f : ℝ × ℝ → ℝ) (I J : Set ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-derivWithin (fun x' ↦ f (x', p.2)) I p.1, derivWithin (fun y' ↦ f (p.1, y')) J p.2)

/-- Defining formula for `PaperLib.Optimization.gdaVectorFieldWithin`. -/
theorem gdaVectorFieldWithin_def (f : ℝ × ℝ → ℝ) (I J : Set ℝ) (p : ℝ × ℝ) :
    gdaVectorFieldWithin f I J p =
      (-derivWithin (fun x' ↦ f (x', p.2)) I p.1,
        derivWithin (fun y' ↦ f (p.1, y')) J p.2) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Optimization.gdaVectorFieldWithin`. -/
@[simp, grind =]
theorem gdaVectorFieldWithin_apply (f : ℝ × ℝ → ℝ) (I J : Set ℝ) (p : ℝ × ℝ) :
    gdaVectorFieldWithin f I J p =
      (-derivWithin (fun x' ↦ f (x', p.2)) I p.1,
        derivWithin (fun y' ↦ f (p.1, y')) J p.2) := by
  rfl

/-- At a differentiability point `p` with `p.1 ∈ interior I` and `p.2 ∈ interior J`, the
restricted GDA vector field `PaperLib.Optimization.gdaVectorFieldWithin` agrees with
`PaperLib.Optimization.gdaVectorField`. -/
theorem gdaVectorFieldWithin_eq_gdaVectorField_of_mem_interior
    {f : ℝ × ℝ → ℝ} {I J : Set ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hpI : p.1 ∈ interior I) (hpJ : p.2 ∈ interior J) :
    gdaVectorFieldWithin f I J p = gdaVectorField f p := by
  have hx : DifferentiableAt ℝ (fun x' ↦ f (x', p.2)) p.1 :=
    hf.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hy : DifferentiableAt ℝ (fun y' ↦ f (p.1, y')) p.2 :=
    hf.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
  rw [gdaVectorFieldWithin_apply, gdaVectorField_apply,
    hx.hasDerivAt.hasDerivWithinAt.derivWithin
      ((isOpen_interior.uniqueDiffWithinAt hpI).mono interior_subset),
    hy.hasDerivAt.hasDerivWithinAt.derivWithin
      ((isOpen_interior.uniqueDiffWithinAt hpJ).mono interior_subset)]

private lemma hasDerivAt_fst_slice_real {f : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f L p) :
    HasDerivAt (fun x' ↦ f (x', p.2)) (L (1, 0)) p.1 := by
  convert hf.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)) using 1
  rfl

private lemma hasDerivAt_snd_slice_real {f : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f L p) :
    HasDerivAt (fun y' ↦ f (p.1, y')) (L (0, 1)) p.2 := by
  convert hf.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)) using 1
  rfl

/-- Guarded evaluation of `PaperLib.Optimization.gdaVectorField` from a Fréchet derivative
`HasFDerivAt f L p`. -/
theorem gdaVectorField_eq_of_hasFDerivAt
    {f : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ} (hf : HasFDerivAt f L p) :
    gdaVectorField f p = (-L (1, 0), L (0, 1)) := by
  rw [gdaVectorField_apply, (hasDerivAt_fst_slice_real hf).deriv,
    (hasDerivAt_snd_slice_real hf).deriv]

/-- On an open set `U ⊆ ℝ × ℝ`, if `f` is `C^n` with `m + 1 ≤ n`, then
`PaperLib.Optimization.gdaVectorField f` is `C^m` on `U`. -/
theorem contDiffOn_gdaVectorField_of_contDiffOn_le {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {m n : WithTop ℕ∞} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (gdaVectorField f) U := by
  have h1n : (1 : WithTop ℕ∞) ≤ n := le_trans (le_add_of_nonneg_left bot_le) hmn
  have hdf : ContDiffOn ℝ m (fderiv ℝ f) U := hf.fderiv_of_isOpen hU hmn
  have hfst : ContDiffOn ℝ m (fun p ↦ -(fderiv ℝ f p (1, 0))) U :=
    (hdf.clm_apply contDiffOn_const).neg
  have hsnd : ContDiffOn ℝ m (fun p ↦ fderiv ℝ f p (0, 1)) U :=
    hdf.clm_apply contDiffOn_const
  refine (hfst.prodMk hsnd).congr fun p hp ↦ ?_
  have hdiff : DifferentiableAt ℝ f p :=
    (hf.differentiableOn (ne_of_gt (lt_of_lt_of_le zero_lt_one h1n)) p hp).differentiableAt
      (hU.mem_nhds hp)
  exact gdaVectorField_eq_of_hasFDerivAt hdiff.hasFDerivAt

/-- On an open set `U ⊆ ℝ × ℝ`, the GDA vector field of a `C²` function is `C¹` on `U`. -/
theorem contDiffOn_gdaVectorField_of_contDiffOn {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (gdaVectorField f) U :=
  contDiffOn_gdaVectorField_of_contDiffOn_le hU hf (by norm_num)

/-- On an open set `U ⊆ I ×ˢ J`, if `f` is `C^n` with `m + 1 ≤ n`, then
`PaperLib.Optimization.gdaVectorFieldWithin f I J` is `C^m` on `U`. -/
theorem contDiffOn_gdaVectorFieldWithin_of_contDiffOn_le {f : ℝ × ℝ → ℝ} {I J : Set ℝ}
    {U : Set (ℝ × ℝ)} {m n : WithTop ℕ∞} (hU : IsOpen U) (hUIJ : U ⊆ I ×ˢ J)
    (hf : ContDiffOn ℝ n f U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (gdaVectorFieldWithin f I J) U := by
  have h1n : (1 : WithTop ℕ∞) ≤ n := le_trans (le_add_of_nonneg_left bot_le) hmn
  have hUint : U ⊆ interior I ×ˢ interior J := by
    rw [← interior_prod_eq]
    exact interior_maximal hUIJ hU
  refine (contDiffOn_gdaVectorField_of_contDiffOn_le hU hf hmn).congr fun p hp ↦ ?_
  have hdiff : DifferentiableAt ℝ f p :=
    (hf.differentiableOn (ne_of_gt (lt_of_lt_of_le zero_lt_one h1n)) p hp).differentiableAt
      (hU.mem_nhds hp)
  exact gdaVectorFieldWithin_eq_gdaVectorField_of_mem_interior hdiff
    (hUint hp).1 (hUint hp).2

/-- On an open set `U ⊆ I ×ˢ J`, the restricted GDA vector field of a `C²` function is `C¹` on
`U`. -/
theorem contDiffOn_gdaVectorFieldWithin_of_contDiffOn {f : ℝ × ℝ → ℝ} {I J : Set ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUIJ : U ⊆ I ×ˢ J) (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (gdaVectorFieldWithin f I J) U :=
  contDiffOn_gdaVectorFieldWithin_of_contDiffOn_le hU hUIJ hf (by norm_num)

end VectorFields

/-! ### Open-domain Planar Indirect Lyapunov Theorem -/

section OpenIndirectLyapunov

private lemma locallyLipschitzOn_of_contDiffOn_open {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {v : E → F} (hv : ContDiffOn ℝ 1 v U) :
    LocallyLipschitzOn U v := fun p hp ↦ by
  obtain ⟨K, s, hs, hlip⟩ := ((hv p hp).contDiffAt (hU.mem_nhds hp)).exists_lipschitzOnWith
  exact ⟨K, s, nhdsWithin_le_nhds hs, hlip⟩

private lemma eqOn_of_eqOn_open_isGlobalForwardODESol {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U Ω : Set E} (hU : IsOpen U)
    {v v' : E → E} (hv : LocallyLipschitzOn U v) (hveq : EqOn v' v U)
    {z₀ : E} (hz₀ : z₀ ∈ U) {zStar z : ℝ → E}
    (hzStar : ODE.IsGlobalForwardODESol v U z₀ zStar)
    (hz : ODE.IsGlobalForwardODESol v' Ω z₀ z) :
    EqOn z zStar (Ici 0) := by
  have hstay : ∀ t ∈ Ici 0, z t ∈ U := by
    by_contra! hnot
    obtain ⟨T₀, hT₀_nn, hT₀_out⟩ := hnot
    set S : Set ℝ := {t ∈ Icc 0 T₀ | z t ∉ U}
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hz.continuousOn.mono Icc_subset_Ici_self |>.preimage_isClosed_of_isClosed
        isClosed_Icc hU.isClosed_compl)
      fun _ ht ↦ ht.1
    set tStar : ℝ := sInf S
    have htStar : tStar ∈ S := hS_compact.sInf_mem ⟨T₀, ⟨hT₀_nn, le_rfl⟩, hT₀_out⟩
    have htStar_pos : 0 < tStar := by
      refine lt_of_le_of_ne htStar.1.1 fun h0 ↦ ?_
      have hnot_mem : z tStar ∉ U := htStar.2
      rw [← h0, hz.apply_zero] at hnot_mem
      exact hnot_mem hz₀
    have hpre : ∀ s ∈ Ico 0 tStar, z s ∈ U := fun s hs ↦ by
      by_contra hs_out
      have hle : tStar ≤ s := csInf_le (isCompact_Icc.bddBelow.mono fun _ ht ↦ ht.1)
        ⟨⟨hs.1, hs.2.le.trans htStar.1.2⟩, hs_out⟩
      linarith [hs.2]
    have heq_Ioo : EqOn z zStar (Ioo 0 tStar) := fun s hs ↦ by
      have hz_loc : ODE.IsLocalForwardODESol v U z₀ s z := by
        refine ⟨hs.1.le, hz.apply_zero, fun τ hτ ↦ hpre τ ⟨hτ.1, hτ.2.trans_lt hs.2⟩,
          fun τ hτ ↦ ?_⟩
        have hτU : z τ ∈ U := hpre τ ⟨hτ.1, hτ.2.trans_lt hs.2⟩
        rw [← hveq hτU]
        exact (hz.hasDerivWithinAt hτ.1).mono Icc_subset_Ici_self
      exact ODE.eqOn_Icc_of_locallyLipschitzOn hv hz_loc (hzStar.restrict_Icc hs.1.le)
        ⟨hs.1.le, le_rfl⟩
    have hne_bot : (𝓝[Ioo (0 : ℝ) tStar] tStar).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT htStar_pos]; infer_instance
    have hlim_z : Tendsto z (𝓝[Ioo 0 tStar] tStar) (𝓝 (z tStar)) :=
      (hz.continuousOn tStar htStar.1.1).mono_left
        (nhdsWithin_mono tStar fun _ (hs : _ ∈ Ioo 0 tStar) ↦ hs.1.le)
    have hlim_zStar : Tendsto z (𝓝[Ioo 0 tStar] tStar) (𝓝 (zStar tStar)) :=
      ((hzStar.continuousOn tStar htStar.1.1).mono_left
        (nhdsWithin_mono tStar fun _ (hs : _ ∈ Ioo 0 tStar) ↦ hs.1.le)).congr' <| by
          filter_upwards [self_mem_nhdsWithin] with s hs; exact (heq_Ioo hs).symm
    have hzt : z tStar = zStar tStar := tendsto_nhds_unique hlim_z hlim_zStar
    exact htStar.2 (hzt ▸ hzStar.mem_domain htStar.1.1)
  have hz_U : ODE.IsGlobalForwardODESol v U z₀ z :=
    ⟨hz.apply_zero, hstay, fun t ht ↦ by
      rw [← hveq (hstay t ht)]
      exact hz.hasDerivWithinAt ht⟩
  exact ODE.eqOn_Ici_of_locallyLipschitzOn hv hz_U hzStar

/-- **Open-domain Planar Indirect Lyapunov Theorem**: if `v : ℝ × ℝ → ℝ × ℝ` is `C¹` on an open
set `U ⊆ ℝ × ℝ`, `x₀ ∈ U` is an equilibrium (`v x₀ = 0`), and the Fréchet derivative of `v` at
`x₀` is `ODE.prodMatrixCLM M` with `M.trace < 0` and `0 < M.det`, then there exists `r > 0` with
`Metric.ball x₀ r ⊆ U` such that for every `z₀ ∈ Metric.ball x₀ r`, `v` admits a global forward
ODE solution in `U` starting at `z₀` (unique on `[0, ∞)`), and every global forward ODE solution
in `U` starting at `z₀` converges to `x₀` as `t → +∞`. -/
theorem exists_ball_globalForwardODESol_tendsto_of_hurwitz_open
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {v : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ U)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hv : ContDiffOn ℝ 1 v U) (hv0 : v x₀ = 0)
    (hv' : HasFDerivAt v (ODE.prodMatrixCLM M) x₀) (htr : M.trace < 0) (hdet : 0 < M.det) :
    ∃ r > 0, Metric.ball x₀ r ⊆ U ∧
      ∀ z₀ ∈ Metric.ball x₀ r,
        (∃ z : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol v U z₀ z ∧
          ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol v U z₀ y → EqOn y z (Ici 0)) ∧
        ∀ z : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol v U z₀ z → Tendsto z atTop (𝓝 x₀) := by
  have hv1 : ContDiffOn ℝ (((0 : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) v U := by simpa using hv
  obtain ⟨vExt, _, _, _, hvExt_eq⟩ :=
    hv1.exists_lipschitzWith_contDiff_eventuallyEq_of_finiteDimensional (hU.mem_nhds hx₀)
  have hvExt0 : vExt x₀ = 0 := (hvExt_eq.eq_of_nhds).trans hv0
  have hvExt' : HasFDerivAt vExt (ODE.prodMatrixCLM M) x₀ :=
    hv'.congr_of_eventuallyEq hvExt_eq
  have hstab : ODE.IsLocallyAsymptoticallyStable vExt x₀ :=
    ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hvExt0 hvExt' htr hdet
  obtain ⟨ε, hε, hε_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hU.mem_nhds hx₀) hvExt_eq)
  have hK_sub : Metric.closedBall x₀ ε ⊆ U := hε_sub.trans inter_subset_left
  have hveq_ball : ∀ p ∈ Metric.closedBall x₀ ε, vExt p = v p :=
    fun _ hp ↦ (hε_sub.trans inter_subset_right) hp
  obtain ⟨δ₂, hδ₂, hlyap⟩ := hstab.1.2 ε hε
  obtain ⟨δ₁, hδ₁, hattr⟩ := hstab.2
  let r : ℝ := min ε (min δ₁ δ₂)
  have hr : 0 < r := lt_min hε (lt_min hδ₁ hδ₂)
  have hr_sub : Metric.ball x₀ r ⊆ U :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans
      (Metric.ball_subset_closedBall.trans hK_sub)
  have hv_loc : LocallyLipschitzOn U v := locallyLipschitzOn_of_contDiffOn_open hU hv
  refine ⟨r, hr, hr_sub, fun z₀ hz₀ ↦ ?_⟩
  have hz₀_dist : ‖z₀ - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz₀
  have hz₀_δ₁ : ‖z₀ - x₀‖ < δ₁ := hz₀_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz₀_δ₂ : ‖z₀ - x₀‖ < δ₂ := hz₀_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hz₀_K : z₀ ∈ Metric.closedBall x₀ ε :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hz₀)
  have htrap : ∀ T ≥ 0, ∀ y : ℝ → ℝ × ℝ, ODE.IsLocalForwardODESol v U z₀ T y →
      ∀ t ∈ Icc 0 T, y t ∈ Metric.closedBall x₀ ε := by
    intro T _ y hy
    have hlt : ∀ t ∈ Icc 0 T, ‖y t - x₀‖ < ε := by
      by_contra! hnot
      obtain ⟨t₁, ht₁, hge⟩ := hnot
      set S : Set ℝ := {t ∈ Icc 0 T | ε ≤ ‖y t - x₀‖}
      have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset
        (((hy.continuousOn.sub continuousOn_const).norm).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici)
        fun _ ht ↦ ht.1
      set tStar : ℝ := sInf S
      have htStar : tStar ∈ S := hS_compact.sInf_mem ⟨t₁, ht₁, hge⟩
      have htStar_pos : 0 < tStar := by
        refine lt_of_le_of_ne htStar.1.1 fun h0 ↦ ?_
        have hlt0 : ‖y 0 - x₀‖ < ε := by
          rw [hy.apply_zero]; exact hz₀_dist.trans_le (min_le_left _ _)
        have hge_t : ε ≤ ‖y tStar - x₀‖ := htStar.2
        rw [← h0] at hge_t
        linarith
      have hpre_lt : ∀ t ∈ Ico 0 tStar, ‖y t - x₀‖ < ε := fun t ht ↦ by
        by_contra! hle_t
        have hle : tStar ≤ t := csInf_le (isCompact_Icc.bddBelow.mono fun _ hs ↦ hs.1)
          ⟨⟨ht.1, ht.2.le.trans htStar.1.2⟩, hle_t⟩
        linarith [ht.2]
      have hne_bot : (𝓝[Ioo (0 : ℝ) tStar] tStar).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsLT htStar_pos]; infer_instance
      have hnorm_tStar : ‖y tStar - x₀‖ ≤ ε := by
        have hlim : Tendsto (fun t ↦ ‖y t - x₀‖) (𝓝[Ioo 0 tStar] tStar)
            (𝓝 ‖y tStar - x₀‖) :=
          ((hy.continuousOn tStar htStar.1).sub continuousWithinAt_const).norm.mono_left
            (nhdsWithin_mono tStar fun _ (hs : _ ∈ Ioo 0 tStar) ↦
              ⟨hs.1.le, hs.2.le.trans htStar.1.2⟩)
        refine le_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hpre_lt t ⟨ht.1.le, ht.2⟩).le
      have hy_ball : ∀ t ∈ Icc 0 tStar, y t ∈ Metric.closedBall x₀ ε := fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        rcases eq_or_lt_of_le ht.2 with rfl | hlt_t
        · exact hnorm_tStar
        · exact (hpre_lt t ⟨ht.1, hlt_t⟩).le
      have hy_vExt : ODE.IsLocalForwardODESol vExt univ (y 0) tStar y := by
        refine ⟨htStar.1.1, rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
        rw [hveq_ball (y t) (hy_ball t ht)]
        exact (hy.restrict_Icc htStar.1.1 htStar.1.2).hasDerivWithinAt ht
      have hstab_tStar := hlyap tStar htStar.1.1 y hy_vExt (by rwa [hy.apply_zero])
        tStar ⟨htStar.1.1, le_rfl⟩
      linarith [htStar.2]
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hlt t ht).le
  obtain ⟨zStar, hzStar, _, hzStar_uniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    hU hv_loc (isCompact_closedBall x₀ ε) hK_sub hz₀_K htrap
  refine ⟨⟨zStar, hzStar, hzStar_uniq⟩, fun z hz ↦ ?_⟩
  have hz_ball : ∀ t ∈ Ici 0, z t ∈ Metric.closedBall x₀ ε := fun t ht ↦
    htrap t ht z (hz.restrict_Icc ht) t ⟨ht, le_rfl⟩
  have hz_vExt : ODE.IsGlobalForwardODESol vExt univ (z 0) z :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ by
      rw [hveq_ball (z t) (hz_ball t ht)]
      exact hz.hasDerivWithinAt ht⟩
  exact hattr z hz_vExt (by rwa [hz.apply_zero])

end OpenIndirectLyapunov

/-! ### Local convergence of GDA under Two-Sided PL -/

section TwoSidedPLConvergence

private lemma contDiffAt_of_contDiffOn_Icc_prod {a b c d x y : ℝ} {f : ℝ × ℝ → ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo c d) (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d)) :
    ContDiffAt ℝ 2 f (x, y) :=
  (hf (x, y) ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩).contDiffAt
    (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, hy⟩)
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

private lemma deriv_fst_slice_eq_fderiv_of_mem_Ioo {a b c d x₀ y₀ : ℝ} {f : ℝ × ℝ → ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hy₀ : y₀ ∈ Ioo c d)
    (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d)) :
    let D₂ := fderiv ℝ (fderiv ℝ f) (x₀, y₀)
    iteratedDerivWithin 2 (fun x' ↦ f (x', y₀)) (Icc a b) x₀ = D₂ (1, 0) (1, 0) := by
  intro D₂
  have hf_at := contDiffAt_of_contDiffOn_Icc_prod hx₀ hy₀ hf
  have hdf : HasFDerivAt (fderiv ℝ f) D₂ (x₀, y₀) :=
    ((hf_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd_D₂ : HasDerivAt (fun x' ↦ fderiv ℝ f (x', y₀) (1, 0)) (D₂ (1, 0) (1, 0)) x₀ := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
      (x₀, y₀) hdf
    exact hasDerivAt_fst_slice_real (f := fun p ↦ fderiv ℝ f p (1, 0)) hcomp
  have hev_deriv : deriv (fun x' ↦ f (x', y₀)) =ᶠ[𝓝 x₀]
      (fun x' ↦ fderiv ℝ f (x', y₀) (1, 0)) := by
    filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with x' hx'
    have hdiff := (contDiffAt_of_contDiffOn_Icc_prod hx' hy₀ hf).differentiableAt two_ne_zero
    exact (hasDerivAt_fst_slice_real hdiff.hasFDerivAt).deriv
  have hd_eq : HasDerivAt (deriv (fun x' ↦ f (x', y₀))) (D₂ (1, 0) (1, 0)) x₀ :=
    hd_D₂.congr_of_eventuallyEq hev_deriv
  have hev_within : derivWithin (fun x' ↦ f (x', y₀)) (Icc a b) =ᶠ[𝓝 x₀]
      deriv (fun x' ↦ f (x', y₀)) := by
    filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with x' hx'
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hx'.1 hx'.2)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_of_mem_nhds (Icc_mem_nhds hx₀.1 hx₀.2), hev_within.deriv_eq, hd_eq.deriv]

private lemma deriv_neg_snd_slice_eq_fderiv_of_mem_Ioo {a b c d x₀ y₀ : ℝ} {f : ℝ × ℝ → ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hy₀ : y₀ ∈ Ioo c d)
    (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d)) :
    let D₂ := fderiv ℝ (fderiv ℝ f) (x₀, y₀)
    iteratedDerivWithin 2 (fun y' ↦ -f (x₀, y')) (Icc c d) y₀ = -D₂ (0, 1) (0, 1) := by
  intro D₂
  have hf_at := contDiffAt_of_contDiffOn_Icc_prod hx₀ hy₀ hf
  have hdf : HasFDerivAt (fderiv ℝ f) D₂ (x₀, y₀) :=
    ((hf_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd_D₂ : HasDerivAt (fun y' ↦ -(fderiv ℝ f (x₀, y') (0, 1))) (-D₂ (0, 1) (0, 1)) y₀ := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
      (x₀, y₀) hdf
    exact (hasDerivAt_snd_slice_real (f := fun p ↦ fderiv ℝ f p (0, 1)) hcomp).neg
  have hev_deriv : deriv (fun y' ↦ -f (x₀, y')) =ᶠ[𝓝 y₀]
      (fun y' ↦ -(fderiv ℝ f (x₀, y') (0, 1))) := by
    filter_upwards [Ioo_mem_nhds hy₀.1 hy₀.2] with y' hy'
    have hdiff := (contDiffAt_of_contDiffOn_Icc_prod hx₀ hy' hf).differentiableAt two_ne_zero
    have hdy' : HasDerivAt (fun t ↦ -f (x₀, t)) (-(fderiv ℝ f (x₀, y') (0, 1))) y' :=
      (hasDerivAt_snd_slice_real hdiff.hasFDerivAt).neg
    exact hdy'.deriv
  have hd_eq : HasDerivAt (deriv (fun y' ↦ -f (x₀, y'))) (-D₂ (0, 1) (0, 1)) y₀ :=
    hd_D₂.congr_of_eventuallyEq hev_deriv
  have hev_within : derivWithin (fun y' ↦ -f (x₀, y')) (Icc c d) =ᶠ[𝓝 y₀]
      deriv (fun y' ↦ -f (x₀, y')) := by
    filter_upwards [Ioo_mem_nhds hy₀.1 hy₀.2] with y' hy'
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hy'.1 hy'.2)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_of_mem_nhds (Icc_mem_nhds hy₀.1 hy₀.2), hev_within.deriv_eq, hd_eq.deriv]

/-- **Hurwitz GDA Jacobian under Two-Sided PL**: at an interior critical point `(x₀, y₀)` of a
`C²` function `f` satisfying `PaperLib.Optimization.SatisfiesTwoSidedPLOn f (Icc a b) (Icc c d) C`
with non-constant coordinate slices, the restricted GDA vector field has a Fréchet derivative
`ODE.prodMatrixCLM M` at `(x₀, y₀)` with `M.trace < 0` and `0 < M.det`. -/
theorem gda_jacobian_hurwitz_of_satisfiesTwoSidedPLOn
    {a b c d x₀ y₀ C : ℝ} {f : ℝ × ℝ → ℝ} (hab : a < b) (hcd : c < d)
    (hx₀ : x₀ ∈ Ioo a b) (hy₀ : y₀ ∈ Ioo c d)
    (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d))
    (hdx : derivWithin (fun x' ↦ f (x', y₀)) (Icc a b) x₀ = 0)
    (hdy : derivWithin (fun y' ↦ f (x₀, y')) (Icc c d) y₀ = 0)
    (hnc_x : ∃ x₁ ∈ Icc a b, ∃ x₂ ∈ Icc a b, f (x₁, y₀) ≠ f (x₂, y₀))
    (hnc_y : ∃ y₁ ∈ Icc c d, ∃ y₂ ∈ Icc c d, f (x₀, y₁) ≠ f (x₀, y₂))
    (hpl : SatisfiesTwoSidedPLOn f (Icc a b) (Icc c d) C) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      HasFDerivAt (gdaVectorFieldWithin f (Icc a b) (Icc c d))
        (ODE.prodMatrixCLM M) (x₀, y₀) ∧
      M.trace < 0 ∧ 0 < M.det := by
  have hx₀_Icc : x₀ ∈ Icc a b := Ioo_subset_Icc_self hx₀
  have hy₀_Icc : y₀ ∈ Icc c d := Ioo_subset_Icc_self hy₀
  have hf_at := contDiffAt_of_contDiffOn_Icc_prod hx₀ hy₀ hf
  set D₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ f) (x₀, y₀)
  set α : ℝ := D₂ (1, 0) (1, 0)
  set β : ℝ := -D₂ (0, 1) (0, 1)
  set γ : ℝ := D₂ (1, 0) (0, 1)
  have hsymm : D₂ (0, 1) (1, 0) = γ := (hf_at.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hfx_c2 : ContDiffOn ℝ 2 (fun x' ↦ f (x', y₀)) (Icc a b) :=
    hf.comp (contDiff_prodMk_left y₀).contDiffOn fun _ hx ↦ ⟨hx, hy₀_Icc⟩
  have hfy_c2 : ContDiffOn ℝ 2 (fun y' ↦ -f (x₀, y')) (Icc c d) :=
    (hf.comp (contDiff_prodMk_right x₀).contDiffOn fun _ hy ↦ ⟨hx₀_Icc, hy⟩).neg
  have hnc_y' : ∃ y₁ ∈ Icc c d, ∃ y₂ ∈ Icc c d, -f (x₀, y₁) ≠ -f (x₀, y₂) := by
    rcases hnc_y with ⟨y₁, hy₁, y₂, hy₂, hne⟩
    exact ⟨y₁, hy₁, y₂, hy₂, neg_inj.ne.mpr hne⟩
  have hdy' : derivWithin (fun y' ↦ -f (x₀, y')) (Icc c d) y₀ = 0 := by
    rw [derivWithin.fun_neg, hdy, neg_zero]
  have hα_pos : 0 < α := by
    rw [show α = iteratedDerivWithin 2 (fun x' ↦ f (x', y₀)) (Icc a b) x₀ from
      (deriv_fst_slice_eq_fderiv_of_mem_Ioo hx₀ hy₀ hf).symm]
    exact iteratedDerivWithin_two_pos_of_satisfiesPLOn hab hfx_c2 hnc_x
      (hpl.pl_fst hy₀_Icc) hx₀_Icc hdx
  have hβ_pos : 0 < β := by
    rw [show β = iteratedDerivWithin 2 (fun y' ↦ -f (x₀, y')) (Icc c d) y₀ from
      (deriv_neg_snd_slice_eq_fderiv_of_mem_Ioo hx₀ hy₀ hf).symm]
    exact iteratedDerivWithin_two_pos_of_satisfiesPLOn hcd hfy_c2 hnc_y'
      (hpl.pl_snd hx₀_Icc) hy₀_Icc hdy'
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -α else -γ) else (if j = 0 then γ else -β)
  have hdf : HasFDerivAt (fderiv ℝ f) D₂ (x₀, y₀) :=
    ((hf_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 : HasFDerivAt (fun p ↦ -(fderiv ℝ f p (1, 0)))
      (-((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp D₂)) (x₀, y₀) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x₀, y₀) hdf).neg
  have h2 : HasFDerivAt (fun p ↦ fderiv ℝ f p (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp D₂) (x₀, y₀) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x₀, y₀) hdf
  have hL_eq :
      (-((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp D₂)).prod
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp D₂) =
        ODE.prodMatrixCLM M := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hu : u = u.1 • (1, 0) + u.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hu]
    ext <;>
      simp only [ContinuousLinearMap.prod_apply, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, map_add, map_smul, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ODE.prodMatrixCLM_apply, M, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero] <;>
      dsimp only [α, β, γ]
    · rw [hsymm]; ring
    · ring
  have hfd_g : HasFDerivAt (fun p ↦ (-fderiv ℝ f p (1, 0), fderiv ℝ f p (0, 1)))
      (ODE.prodMatrixCLM M) (x₀, y₀) := by
    rw [← hL_eq]
    exact h1.prodMk h2
  have hev_v : gdaVectorFieldWithin f (Icc a b) (Icc c d) =ᶠ[𝓝 (x₀, y₀)]
      (fun p ↦ (-fderiv ℝ f p (1, 0), fderiv ℝ f p (0, 1))) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx₀, hy₀⟩] with p hp
    have hdiff := (contDiffAt_of_contDiffOn_Icc_prod hp.1 hp.2 hf).differentiableAt two_ne_zero
    have hUint : (Ioo a b ×ˢ Ioo c d) ⊆ interior (Icc a b) ×ˢ interior (Icc c d) := by
      rw [interior_Icc, interior_Icc]
    rw [gdaVectorFieldWithin_eq_gdaVectorField_of_mem_interior hdiff (hUint hp).1 (hUint hp).2,
      gdaVectorField_eq_of_hasFDerivAt hdiff.hasFDerivAt]
  refine ⟨M, hfd_g.congr_of_eventuallyEq hev_v, ?_, ?_⟩
  · rw [Matrix.trace_fin_two]
    dsimp [M]
    linarith
  · rw [Matrix.det_fin_two]
    dsimp [M]
    nlinarith [mul_pos hα_pos hβ_pos, sq_nonneg γ]

/-- **Local asymptotic convergence of GDA under the Two-Sided PL condition**: for a `C²` function
`f` on `Icc a b ×ˢ Icc c d` satisfying
`PaperLib.Optimization.SatisfiesTwoSidedPLOn f (Icc a b) (Icc c d) C`, at any interior critical
point `(x₀, y₀) ∈ Ioo a b ×ˢ Ioo c d` with non-constant coordinate slices `f (·, y₀)` and
`f (x₀, ·)`, there exists `r > 0` with `Metric.ball (x₀, y₀) r ⊆ Ioo a b ×ˢ Ioo c d` such that
every `z₀ ∈ Metric.ball (x₀, y₀) r` admits a unique global forward GDA trajectory in
`Ioo a b ×ˢ Ioo c d` (unique on `[0, ∞)`), and every global forward GDA trajectory in
`Icc a b ×ˢ Icc c d` starting at `z₀` converges to `(x₀, y₀)` as `t → +∞`. -/
theorem gda_local_convergence_of_satisfiesTwoSidedPLOn
    {a b c d x₀ y₀ C : ℝ} {f : ℝ × ℝ → ℝ} (hab : a < b) (hcd : c < d)
    (hx₀ : x₀ ∈ Ioo a b) (hy₀ : y₀ ∈ Ioo c d)
    (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc c d))
    (hdx : derivWithin (fun x' ↦ f (x', y₀)) (Icc a b) x₀ = 0)
    (hdy : derivWithin (fun y' ↦ f (x₀, y')) (Icc c d) y₀ = 0)
    (hnc_x : ∃ x₁ ∈ Icc a b, ∃ x₂ ∈ Icc a b, f (x₁, y₀) ≠ f (x₂, y₀))
    (hnc_y : ∃ y₁ ∈ Icc c d, ∃ y₂ ∈ Icc c d, f (x₀, y₁) ≠ f (x₀, y₂))
    (hpl : SatisfiesTwoSidedPLOn f (Icc a b) (Icc c d) C) :
    ∃ r > 0, Metric.ball (x₀, y₀) r ⊆ Ioo a b ×ˢ Ioo c d ∧
      ∀ z₀ ∈ Metric.ball (x₀, y₀) r,
        (∃ z : ℝ → ℝ × ℝ,
          ODE.IsGlobalForwardODESol (gdaVectorFieldWithin f (Icc a b) (Icc c d))
            (Ioo a b ×ˢ Ioo c d) z₀ z ∧
          ∀ y : ℝ → ℝ × ℝ,
            ODE.IsGlobalForwardODESol (gdaVectorFieldWithin f (Icc a b) (Icc c d))
              (Ioo a b ×ˢ Ioo c d) z₀ y → EqOn y z (Ici 0)) ∧
        ∀ z : ℝ → ℝ × ℝ,
          ODE.IsGlobalForwardODESol (gdaVectorFieldWithin f (Icc a b) (Icc c d))
            (Icc a b ×ˢ Icc c d) z₀ z → Tendsto z atTop (𝓝 (x₀, y₀)) := by
  let U : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  let v : ℝ × ℝ → ℝ × ℝ := gdaVectorFieldWithin f (Icc a b) (Icc c d)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUIJ : U ⊆ Icc a b ×ˢ Icc c d := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hv_c1 : ContDiffOn ℝ 1 v U :=
    contDiffOn_gdaVectorFieldWithin_of_contDiffOn hU hUIJ (hf.mono hUIJ)
  have hv0 : v (x₀, y₀) = 0 := by
    simp only [v, gdaVectorFieldWithin_apply, hdx, hdy, neg_zero]; rfl
  obtain ⟨M, hv', htr, hdet⟩ := gda_jacobian_hurwitz_of_satisfiesTwoSidedPLOn
    hab hcd hx₀ hy₀ hf hdx hdy hnc_x hnc_y hpl
  obtain ⟨r, hr, hr_sub, hconv⟩ := exists_ball_globalForwardODESol_tendsto_of_hurwitz_open
    hU ⟨hx₀, hy₀⟩ hv_c1 hv0 hv' htr hdet
  have hv_loc : LocallyLipschitzOn U v := locallyLipschitzOn_of_contDiffOn_open hU hv_c1
  refine ⟨r, hr, hr_sub, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨⟨zStar, hzStar, hzStar_uniq⟩, hU_tendsto⟩ := hconv z₀ hz₀
  refine ⟨⟨zStar, hzStar, hzStar_uniq⟩, fun z hz ↦ ?_⟩
  have heq : EqOn z zStar (Ici 0) := eqOn_of_eqOn_open_isGlobalForwardODESol hU hv_loc
    (fun _ _ ↦ rfl) (hr_sub hz₀) hzStar hz
  exact (hU_tendsto zStar hzStar).congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq ht).symm)

/-- **Unit-square specialization of local GDA convergence (`ContDiffOn` form)**: local convergence
to `(0, 0)` on `[-1, 1]^2` for `C²` functions on `Icc (-1) 1 ×ˢ Icc (-1) 1`. -/
theorem gda_local_convergence_unitSquare
    {C : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hdx : derivWithin (fun x' ↦ f (x', 0)) (Icc (-1) 1) 0 = 0)
    (hdy : derivWithin (fun y' ↦ f (0, y')) (Icc (-1) 1) 0 = 0)
    (hnc_x : ∃ x₁ ∈ Icc (-1 : ℝ) 1, ∃ x₂ ∈ Icc (-1 : ℝ) 1, f (x₁, 0) ≠ f (x₂, 0))
    (hnc_y : ∃ y₁ ∈ Icc (-1 : ℝ) 1, ∃ y₂ ∈ Icc (-1 : ℝ) 1, f (0, y₁) ≠ f (0, y₂))
    (hpl : SatisfiesTwoSidedPLOn f (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) C) :
    ∃ r > 0, Metric.ball (0, 0) r ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧
      ∀ z₀ ∈ Metric.ball (0, 0) r,
        (∃ z : ℝ → ℝ × ℝ,
          ODE.IsGlobalForwardODESol (gdaVectorFieldWithin f (Icc (-1) 1) (Icc (-1) 1))
            (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) z₀ z ∧
          ∀ y : ℝ → ℝ × ℝ,
            ODE.IsGlobalForwardODESol (gdaVectorFieldWithin f (Icc (-1) 1) (Icc (-1) 1))
              (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) z₀ y → EqOn y z (Ici 0)) ∧
        ∀ z : ℝ → ℝ × ℝ,
          ODE.IsGlobalForwardODESol (gdaVectorFieldWithin f (Icc (-1) 1) (Icc (-1) 1))
            (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) z₀ z → Tendsto z atTop (𝓝 (0, 0)) :=
  gda_local_convergence_of_satisfiesTwoSidedPLOn (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
    hf hdx hdy hnc_x hnc_y hpl

/-- **Unit-square specialization of local GDA convergence (global `ContDiff` form)**: for a
globally `C²` function `f : ℝ × ℝ → ℝ` with critical point `(0, 0)`, non-constant coordinate
slices on `[-1, 1]`, and two-sided PL on `[-1, 1]^2`, every global forward GDA trajectory of
`PaperLib.Optimization.gdaVectorField f` starting sufficiently close to `(0, 0)` converges to
`(0, 0)`. -/
theorem gda_local_convergence_unitSquare_of_contDiff
    {C : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hdx : deriv (fun x' ↦ f (x', 0)) 0 = 0)
    (hdy : deriv (fun y' ↦ f (0, y')) 0 = 0)
    (hnc_x : ∃ x₁ ∈ Icc (-1 : ℝ) 1, ∃ x₂ ∈ Icc (-1 : ℝ) 1, f (x₁, 0) ≠ f (x₂, 0))
    (hnc_y : ∃ y₁ ∈ Icc (-1 : ℝ) 1, ∃ y₂ ∈ Icc (-1 : ℝ) 1, f (0, y₁) ≠ f (0, y₂))
    (hpl : SatisfiesTwoSidedPLOn f (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) C) :
    ∃ r > 0, Metric.ball (0, 0) r ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧
      ∀ z₀ ∈ Metric.ball (0, 0) r,
        (∃ z : ℝ → ℝ × ℝ,
          ODE.IsGlobalForwardODESol (gdaVectorField f)
            (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) z₀ z ∧
          ∀ y : ℝ → ℝ × ℝ,
            ODE.IsGlobalForwardODESol (gdaVectorField f)
              (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) z₀ y → EqOn y z (Ici 0)) ∧
        ∀ z : ℝ → ℝ × ℝ,
          ODE.IsGlobalForwardODESol (gdaVectorField f) univ z₀ z →
            Tendsto z atTop (𝓝 (0, 0)) := by
  have hdx' : derivWithin (fun x' ↦ f (x', 0)) (Icc (-1) 1) 0 = 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)), hdx]
  have hdy' : derivWithin (fun y' ↦ f (0, y')) (Icc (-1) 1) 0 = 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)), hdy]
  obtain ⟨r, hr, hr_sub, hconv⟩ := gda_local_convergence_unitSquare
    hf.contDiffOn hdx' hdy' hnc_x hnc_y hpl
  let U : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hveq : EqOn (gdaVectorField f) (gdaVectorFieldWithin f (Icc (-1) 1) (Icc (-1) 1)) U := by
    intro p hp
    have hp_int : p.1 ∈ interior (Icc (-1 : ℝ) 1) ∧ p.2 ∈ interior (Icc (-1 : ℝ) 1) := by
      rw [interior_Icc]; exact hp
    exact (gdaVectorFieldWithin_eq_gdaVectorField_of_mem_interior
      (hf.differentiable two_ne_zero p) hp_int.1 hp_int.2).symm
  have hv_c1 : ContDiffOn ℝ 1 (gdaVectorField f) U :=
    contDiffOn_gdaVectorField_of_contDiffOn hU hf.contDiffOn
  have hv_loc : LocallyLipschitzOn U (gdaVectorField f) :=
    locallyLipschitzOn_of_contDiffOn_open hU hv_c1
  refine ⟨r, hr, hr_sub, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨⟨zStar, hzStar, hzStar_uniq⟩, hzStar_conv⟩ := hconv z₀ hz₀
  have hzStar_gda : ODE.IsGlobalForwardODESol (gdaVectorField f) U z₀ zStar :=
    ⟨hzStar.apply_zero, hzStar.2.1, fun t ht ↦ by
      rw [hveq (hzStar.mem_domain ht)]
      exact hzStar.hasDerivWithinAt ht⟩
  have hzStar_uniq_gda : ∀ y : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (gdaVectorField f) U z₀ y → EqOn y zStar (Ici 0) := fun y hy ↦
    hzStar_uniq y ⟨hy.apply_zero, hy.2.1, fun t ht ↦ by
      rw [← hveq (hy.mem_domain ht)]
      exact hy.hasDerivWithinAt ht⟩
  have hUIJ : U ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hlim_zStar : Tendsto zStar atTop (𝓝 (0, 0)) :=
    hzStar_conv zStar (hzStar.mono_domain hUIJ)
  refine ⟨⟨zStar, hzStar_gda, hzStar_uniq_gda⟩, fun z hz ↦ ?_⟩
  have heq : EqOn z zStar (Ici 0) := eqOn_of_eqOn_open_isGlobalForwardODESol hU hv_loc
    (fun _ _ ↦ rfl) (hr_sub hz₀) hzStar_gda hz
  exact hlim_zStar.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq ht).symm)

end TwoSidedPLConvergence

/-! ### Active and sharpness witnesses -/

section Witnesses

private lemma satisfiesTwoSidedPLOn_saddle_witness :
    SatisfiesTwoSidedPLOn (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2 + p.1 * p.2 - p.2 ^ 2 / 2)
      (Icc (-1) 1) (Icc (-1) 1) (1 / 2) := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  have hIcc_ne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  intro x hx y hy
  have hinf : -y ^ 2 ≤ sInf ((fun x' : ℝ ↦ x' ^ 2 / 2 + x' * y - y ^ 2 / 2) '' Icc (-1) 1) :=
    le_csInf (hIcc_ne.image _)
      (by rintro _ ⟨x', _, rfl⟩; nlinarith [sq_nonneg (x' + y)])
  have hsup : sSup ((fun y' : ℝ ↦ x ^ 2 / 2 + x * y' - y' ^ 2 / 2) '' Icc (-1) 1) ≤ x ^ 2 :=
    csSup_le (hIcc_ne.image _)
      (by rintro _ ⟨y', _, rfl⟩; nlinarith [sq_nonneg (x - y')])
  have hdx : derivWithin (fun x' : ℝ ↦ x' ^ 2 / 2 + x' * y - y ^ 2 / 2) (Icc (-1) 1) x =
      x + y := by
    have hd : HasDerivAt (fun x' : ℝ ↦ x' ^ 2 / 2 + x' * y - y ^ 2 / 2) (x + y) x :=
      ((((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_id x).mul_const y)).sub_const
        (y ^ 2 / 2)).congr_deriv (by norm_num)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h11 x hx)
  have hdy : derivWithin (fun y' : ℝ ↦ x ^ 2 / 2 + x * y' - y' ^ 2 / 2) (Icc (-1) 1) y =
      x - y := by
    have hd : HasDerivAt (fun y' : ℝ ↦ x ^ 2 / 2 + x * y' - y' ^ 2 / 2) (x - y) y :=
      ((((hasDerivAt_const y (x ^ 2 / 2)).add ((hasDerivAt_id y).const_mul x)).sub
        ((hasDerivAt_pow 2 y).div_const 2))).congr_deriv (by norm_num)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h11 y hy)
  rw [hdx, hdy]
  exact ⟨by linarith [show x ^ 2 / 2 + x * y - y ^ 2 / 2 - (-y ^ 2) = 1 / 2 * (x + y) ^ 2 by ring],
    by linarith [show x ^ 2 - (x ^ 2 / 2 + x * y - y ^ 2 / 2) = 1 / 2 * (x - y) ^ 2 by ring]⟩

/-- **Active coupled saddle GDA convergence witness**: for `f (x, y) = x^2 / 2 + x * y - y^2 / 2`,
every GDA trajectory initialized sufficiently close to `(0, 0)` exists globally and converges to
`(0, 0)`. -/
private theorem gda_local_convergence_saddle_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 / 2 + p.1 * p.2 - p.2 ^ 2 / 2
    ∃ r > 0, Metric.ball (0, 0) r ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧
      ∀ z₀ ∈ Metric.ball (0, 0) r,
        (∃ z : ℝ → ℝ × ℝ,
          ODE.IsGlobalForwardODESol (gdaVectorFieldWithin f (Icc (-1) 1) (Icc (-1) 1))
            (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) z₀ z ∧
          ∀ y : ℝ → ℝ × ℝ,
            ODE.IsGlobalForwardODESol (gdaVectorFieldWithin f (Icc (-1) 1) (Icc (-1) 1))
              (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) z₀ y → EqOn y z (Ici 0)) ∧
        ∀ z : ℝ → ℝ × ℝ,
          ODE.IsGlobalForwardODESol (gdaVectorFieldWithin f (Icc (-1) 1) (Icc (-1) 1))
            (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) z₀ z → Tendsto z atTop (𝓝 (0, 0)) := by
  intro f
  have hf_smooth : ContDiff ℝ 2 f := by
    change ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2 + p.1 * p.2 - p.2 ^ 2 / 2)
    fun_prop
  have hdx : derivWithin (fun x' ↦ f (x', 0)) (Icc (-1) 1) 0 = 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))]
    have hd : HasDerivAt (fun x' : ℝ ↦ x' ^ 2 / 2 + x' * 0 - (0 : ℝ) ^ 2 / 2) 0 0 := by
      simpa using (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).add
        ((hasDerivAt_id' (0 : ℝ)).mul_const 0)).sub_const ((0 : ℝ) ^ 2 / 2)
    exact hd.deriv
  have hdy : derivWithin (fun y' ↦ f (0, y')) (Icc (-1) 1) 0 = 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))]
    have hd : HasDerivAt (fun y' : ℝ ↦ (0 : ℝ) ^ 2 / 2 + 0 * y' - y' ^ 2 / 2) 0 0 := by
      convert (((hasDerivAt_const (0 : ℝ) ((0 : ℝ) ^ 2 / 2)).add
        ((hasDerivAt_id' (0 : ℝ)).const_mul 0)).sub
        ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2))
      norm_num
    exact hd.deriv
  have hnc_x : ∃ x₁ ∈ Icc (-1 : ℝ) 1, ∃ x₂ ∈ Icc (-1 : ℝ) 1, f (x₁, 0) ≠ f (x₂, 0) :=
    ⟨0, by norm_num, 1, by norm_num, by simp [f]⟩
  have hnc_y : ∃ y₁ ∈ Icc (-1 : ℝ) 1, ∃ y₂ ∈ Icc (-1 : ℝ) 1, f (0, y₁) ≠ f (0, y₂) :=
    ⟨0, by norm_num, 1, by norm_num, by simp [f]⟩
  exact gda_local_convergence_unitSquare hf_smooth.contDiffOn hdx hdy hnc_x hnc_y
    satisfiesTwoSidedPLOn_saddle_witness

/-- **Sharpness counterexample for constant horizontal slice**: `f (x, y) = -y^2 / 2` is smooth
on `[-1, 1]^2`, has a critical point at `(0, 0)`, has a non-constant vertical slice, and
satisfies `PaperLib.Optimization.SatisfiesTwoSidedPLOn f (Icc (-1) 1) (Icc (-1) 1) (1 / 2)`, yet
stationary points `(z₀, 0)` arbitrarily close to `(0, 0)` remain constant and fail to converge to
`(0, 0)`. -/
private theorem not_gda_local_convergence_const_slice_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ -p.2 ^ 2 / 2
    ContDiffOn ℝ 2 f (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
    derivWithin (fun x' ↦ f (x', 0)) (Icc (-1) 1) 0 = 0 ∧
    derivWithin (fun y' ↦ f (0, y')) (Icc (-1) 1) 0 = 0 ∧
    (∃ y₁ ∈ Icc (-1 : ℝ) 1, ∃ y₂ ∈ Icc (-1 : ℝ) 1, f (0, y₁) ≠ f (0, y₂)) ∧
    SatisfiesTwoSidedPLOn f (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) (1 / 2) ∧
    ¬ ∃ r > 0, ∀ z₀ ∈ Metric.ball (0, 0) r,
      ∀ z : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (gdaVectorFieldWithin f (Icc (-1) 1) (Icc (-1) 1))
          (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) z₀ z → Tendsto z atTop (𝓝 (0, 0)) := by
  intro f
  have h11 : (-1 : ℝ) < 1 := by norm_num
  have hIcc_ne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hf_smooth : ContDiff ℝ 2 f := by
    change ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ -p.2 ^ 2 / 2)
    fun_prop
  have hdx_all : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      derivWithin (fun x' ↦ f (x', y)) (Icc (-1) 1) x = 0 := fun x hx y _ ↦ by
    have hd : HasDerivAt (fun x' : ℝ ↦ -y ^ 2 / 2) 0 x := hasDerivAt_const x (-y ^ 2 / 2)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h11 x hx)
  have hdy_all : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      derivWithin (fun y' ↦ f (x, y')) (Icc (-1) 1) y = -y := fun x _ y hy ↦ by
    have hd : HasDerivAt (fun y' : ℝ ↦ -y' ^ 2 / 2) (-y) y := by
      simpa using (((hasDerivAt_pow 2 y).neg).div_const 2).congr_deriv (by ring)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h11 y hy)
  have hpl : SatisfiesTwoSidedPLOn f (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) (1 / 2) := by
    intro x hx y hy
    have hinf : -y ^ 2 / 2 ≤ sInf ((fun x' ↦ f (x', y)) '' Icc (-1) 1) :=
      le_csInf (hIcc_ne.image _) (by rintro _ ⟨x', _, rfl⟩; exact le_rfl)
    have hsup : sSup ((fun y' ↦ f (x, y')) '' Icc (-1) 1) ≤ 0 :=
      csSup_le (hIcc_ne.image _) (by rintro _ ⟨y', _, rfl⟩; dsimp [f]; nlinarith [sq_nonneg y'])
    rw [hdx_all x hx y hy, hdy_all x hx y hy]
    refine ⟨?_, ?_⟩
    · dsimp [f]; linarith
    · dsimp [f]; linarith
  refine ⟨hf_smooth.contDiffOn, hdx_all 0 (by norm_num) 0 (by norm_num),
    by simpa using hdy_all 0 (by norm_num) 0 (by norm_num),
    ⟨0, by norm_num, 1, by norm_num, by simp [f]; norm_num⟩, hpl, ?_⟩
  rintro ⟨r, hr, hconv⟩
  set c : ℝ := min (r / 2) (1 / 2)
  have hc_pos : 0 < c := lt_min (half_pos hr) (by norm_num)
  have hc_lt_r : c < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hc_lt_one : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hz₀_ball : ((c, 0) : ℝ × ℝ) ∈ Metric.ball (0, 0) r := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hc_pos, abs_zero, max_eq_left hc_pos.le]
    exact hc_lt_r
  have hvf : gdaVectorFieldWithin f (Icc (-1) 1) (Icc (-1) 1) (c, 0) = (0, 0) := by
    rw [gdaVectorFieldWithin_apply,
      hdx_all c ⟨by linarith, hc_lt_one.le⟩ 0 (by norm_num),
      hdy_all c ⟨by linarith, hc_lt_one.le⟩ 0 (by norm_num), neg_zero]
  have hsol : ODE.IsGlobalForwardODESol (gdaVectorFieldWithin f (Icc (-1) 1) (Icc (-1) 1))
      (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) (c, 0) (fun _ ↦ (c, 0)) := by
    refine ⟨rfl, fun _ _ ↦ ⟨⟨by linarith, hc_lt_one⟩, by norm_num⟩, fun t _ ↦ ?_⟩
    rw [hvf]
    exact hasDerivWithinAt_const t (Ici (0 : ℝ)) (c, (0 : ℝ))
  have hlim : Tendsto (fun _ : ℝ ↦ (c, (0 : ℝ))) atTop (𝓝 (0, 0)) :=
    hconv (c, 0) hz₀_ball (fun _ ↦ (c, 0)) hsol
  have hc0 : (c, (0 : ℝ)) = (0, 0) := tendsto_nhds_unique tendsto_const_nhds hlim
  have hc_eq : c = 0 := congrArg Prod.fst hc0
  linarith

end Witnesses

end PaperLib.Optimization
