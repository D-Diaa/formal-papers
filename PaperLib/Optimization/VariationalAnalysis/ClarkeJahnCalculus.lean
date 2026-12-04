/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.HypertangentCone

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hypertangent Rays, Constrained Clarke Calculus, and Within-Set Local Lipschitz Continuity

Translation invariance and perturbed-ray inclusions for Rockafellar's hypertangent cone
(`Rockafellar 1980`), additional calculus and optimality rules for the constrained Clarke
generalized directional derivative `PaperLib.VariationalAnalysis.clarkeDirDerivWithin`
(`Clarke 1990`; `Jahn 2020`; `Audet–Dennis 2006`), and within-set local Lipschitz continuity in
real seminormed vector spaces, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.VariationalAnalysis.IsLocallyLipschitzWithWithinAt`: local `K`-Lipschitz continuity
  of `f : E → ℝ` within `Ω` at `x`.
- `PaperLib.VariationalAnalysis.IsLocallyLipschitzWithinAt`: local Lipschitz continuity of
  `f : E → ℝ` within `Ω` at `x`.

## Main results

- **Translation invariance and perturbed ray inclusion**:
  `PaperLib.VariationalAnalysis.hypertangentCone_translate`,
  `PaperLib.VariationalAnalysis.eventually_add_smul_mem_of_mem_hypertangentCone`,
  `PaperLib.VariationalAnalysis.eventually_add_smul_dir_mem_of_mem_hypertangentCone`.
- **Constrained Clarke directional derivative calculus and optimality**:
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_zero_left`,
  `PaperLib.VariationalAnalysis.toReal_clarkeDirDerivWithin_add_le`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_eq_of_hasStrictFDerivAt`,
  `PaperLib.VariationalAnalysis.zero_le_clarkeDirDerivWithin_of_isLocalMinOn`.
- **Within-set local Lipschitz continuity and perturbed-sequence optimality**
  (in `PaperLib.VariationalAnalysis`):
  `isLocallyLipschitzWithWithinAt_def`,
  `isLocallyLipschitzWithWithinAt_iff`,
  `isLocallyLipschitzWithWithinAt_coe_iff_exists_lipschitzOnWith`,
  `isLocallyLipschitzWithinAt_def`,
  `isLocallyLipschitzWithinAt_iff`,
  `isLocallyLipschitzWithWithinAt_of_isLocallyLipschitzWithAt`,
  `isLocallyLipschitzWithinAt_of_isLocallyLipschitzAt`,
  `IsLocallyLipschitzWithWithinAt.continuousWithinAt`,
  `IsLocallyLipschitzWithWithinAt.zero_le_clarkeDirDerivWithin_of_tendsto`,
  `zero_le_clarkeDirDerivWithin_of_isLocallyLipschitzWithAt_of_tendsto`.
- **Concrete separation, derivative, and regularity witnesses**:
  `PaperLib.VariationalAnalysis.hypertangentCone_Ici_zero_ssubset_posTangentConeAt`,
  `PaperLib.VariationalAnalysis.clarkeDirDerivWithin_abs_Ici_zero`,
  `PaperLib.VariationalAnalysis.isLocallyLipschitzWithWithinAt_norm_zero`,
  `PaperLib.VariationalAnalysis.isLocallyLipschitzWithinAt_norm_zero`,
  `PaperLib.VariationalAnalysis.not_isLocallyLipschitzWithWithinAt_sqrt_Ici_zero`,
  `PaperLib.VariationalAnalysis.not_isLocallyLipschitzWithinAt_sqrt_Ici_zero`.

## References

- J. Jahn, *Introduction to the Theory of Nonlinear Optimization*, Springer, 2020,
  `doi:10.1007/978-3-030-42760-3`.
- F. H. Clarke, *Optimization and Nonsmooth Analysis*, Classics in Applied Mathematics, vol. 5,
  SIAM, Philadelphia, 1990, `doi:10.1137/1.9781611971309`.
- R. T. Rockafellar, *Directionally Lipschitzian functions and subdifferential calculus*,
  Proc. London Math. Soc. (1979), `doi:10.1112/plms/s3-39.2.331`.
- R. T. Rockafellar, *Generalized directional derivatives and subgradients of nonconvex functions*,
  Canad. J. Math. **32** (1980), no. 2, 257–280, `doi:10.4153/cjm-1980-020-7`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998,
  `doi:10.1007/978-3-642-02431-3`.
- C. Audet and J. E. Dennis Jr., *Mesh Adaptive Direct Search Algorithms for Constrained
  Optimization*, SIAM J. Optim. (2006), `doi:10.1137/040603371`.

## Tags

constrained Clarke directional derivative, hypertangent cone, local Lipschitz continuity,
variational analysis, nonsmooth optimization
-/

public section

open Filter Set
open scoped Topology NNReal
open VariationalAnalysis

namespace PaperLib.VariationalAnalysis

private lemma limsup_comp_le_ereal {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma limsup_mono_eventually_ereal {α : Type*} {l : Filter α} {u v : α → EReal}
    (h : ∀ᶠ x in l, u x ≤ v x) :
    Filter.limsup u l ≤ Filter.limsup v l := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2

private lemma ereal_le_limsup_of_eventually {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) :
    a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  exact limsup_mono_eventually_ereal h

/-! ### Translation Invariance and Filter-Ray Calculus for Hypertangent Cones -/

section HypertangentTranslationAndRays

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The hypertangent cone is invariant under simultaneous translation of `Ω` and `x`. -/
theorem hypertangentCone_translate (Ω : Set E) (x a : E) :
    hypertangentCone ((· + a) '' Ω) (x + a) = hypertangentCone Ω x := by
  ext v
  simp only [mem_hypertangentCone_iff]
  constructor
  · rintro ⟨⟨y₀, hy₀, hy₀_eq⟩, ε, hε, h⟩
    have hxΩ : x ∈ Ω := by
      have hyx : y₀ = x := add_right_cancel hy₀_eq
      rwa [← hyx]
    refine ⟨hxΩ, ε, hε, fun p hp w hw t ht ↦ ?_⟩
    have hp' : p + a ∈ (· + a) '' Ω ∩ Metric.ball (x + a) ε :=
      ⟨⟨p, hp.1, rfl⟩, by simpa [Metric.mem_ball, dist_add_right] using hp.2⟩
    obtain ⟨y, hyΩ, hy_eq⟩ := h (p + a) hp' w hw t ht
    change y + a = p + a + t • w at hy_eq
    have hy_pt : y = p + t • w := add_right_cancel (by rw [hy_eq]; abel)
    rwa [← hy_pt]
  · rintro ⟨hxΩ, ε, hε, h⟩
    refine ⟨⟨x, hxΩ, rfl⟩, ε, hε, fun p' hp' w hw t ht ↦ ?_⟩
    rcases hp' with ⟨⟨p, hpΩ, rfl⟩, hp_ball⟩
    have hpB : p ∈ Metric.ball x ε := by
      simpa [Metric.mem_ball, dist_add_right] using hp_ball
    exact ⟨p + t • w, h p ⟨hpΩ, hpB⟩ w hw t ht, by dsimp; abel⟩

/-- Perturbed feasible ray property: if `v ∈ hypertangentCone Ω x`, then along any filter `l` with
`p → x` (eventually in `Ω`), `w → v`, and `t → 0` (eventually `> 0`), eventually
`p k + t k • w k ∈ Ω`. -/
theorem eventually_add_smul_mem_of_mem_hypertangentCone {Ω : Set E} {x v : E}
    (hv : v ∈ hypertangentCone Ω x) {α : Type*} {l : Filter α}
    {p : α → E} {w : α → E} {t : α → ℝ}
    (hp_tend : Tendsto p l (𝓝 x)) (hp_mem : ∀ᶠ k in l, p k ∈ Ω)
    (hw_tend : Tendsto w l (𝓝 v))
    (ht_tend : Tendsto t l (𝓝 (0 : ℝ))) (ht_pos : ∀ᶠ k in l, 0 < t k) :
    ∀ᶠ k in l, p k + t k • w k ∈ Ω := by
  rcases mem_hypertangentCone_iff.mp hv with ⟨_, ε, hε, h⟩
  have hp_ball : ∀ᶠ k in l, p k ∈ Metric.ball x ε := hp_tend (Metric.ball_mem_nhds x hε)
  have hw_ball : ∀ᶠ k in l, w k ∈ Metric.ball v ε := hw_tend (Metric.ball_mem_nhds v hε)
  have ht_lt : ∀ᶠ k in l, t k < ε := ht_tend (Iio_mem_nhds hε)
  filter_upwards [hp_mem, hp_ball, hw_ball, ht_pos, ht_lt] with k hpΩ hpB hwB ht0 htε
  exact h (p k) ⟨hpΩ, hpB⟩ (w k) hwB (t k) ⟨ht0, htε⟩

/-- Constant-direction specialization of `eventually_add_smul_mem_of_mem_hypertangentCone`:
eventually `p k + t k • v ∈ Ω`. -/
theorem eventually_add_smul_dir_mem_of_mem_hypertangentCone {Ω : Set E} {x v : E}
    (hv : v ∈ hypertangentCone Ω x) {α : Type*} {l : Filter α}
    {p : α → E} {t : α → ℝ}
    (hp_tend : Tendsto p l (𝓝 x)) (hp_mem : ∀ᶠ k in l, p k ∈ Ω)
    (ht_tend : Tendsto t l (𝓝 (0 : ℝ))) (ht_pos : ∀ᶠ k in l, 0 < t k) :
    ∀ᶠ k in l, p k + t k • v ∈ Ω :=
  eventually_add_smul_mem_of_mem_hypertangentCone
    hv hp_tend hp_mem tendsto_const_nhds ht_tend ht_pos

end HypertangentTranslationAndRays

/-! ### Constrained Clarke Generalized Directional Derivative Calculus -/

section ClarkeDirDerivWithinCalculus

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For the zero function, `clarkeDirDerivWithin 0 Ω x v = 0` whenever
`v ∈ hypertangentCone Ω x`. -/
theorem clarkeDirDerivWithin_zero_left {Ω : Set E} {x v : E}
    (hv : v ∈ hypertangentCone Ω x) :
    clarkeDirDerivWithin (0 : E → ℝ) Ω x v = 0 := by
  have _ := hypertangent_filter_neBot hv
  rw [clarkeDirDerivWithin_def]
  simp

/-- Real-valued directional subadditivity of `(clarkeDirDerivWithin f Ω x ·).toReal` on
`hypertangentCone Ω x` under `IsLocallyLipschitzWithAt K f x`. -/
theorem toReal_clarkeDirDerivWithin_add_le {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) {Ω : Set E} {v w : E}
    (hv : v ∈ hypertangentCone Ω x) (hw : w ∈ hypertangentCone Ω x) :
    (clarkeDirDerivWithin f Ω x (v + w)).toReal ≤
      (clarkeDirDerivWithin f Ω x v).toReal + (clarkeDirDerivWithin f Ω x w).toReal := by
  have hvw : v + w ∈ hypertangentCone Ω x := add_mem_hypertangentCone hv hw
  rw [← EReal.coe_le_coe_iff, EReal.coe_add,
    coe_toReal_clarkeDirDerivWithin hf hvw,
    coe_toReal_clarkeDirDerivWithin hf hv,
    coe_toReal_clarkeDirDerivWithin hf hw]
  exact clarkeDirDerivWithin_add_le hf hv hw

/-- If `f` has strict Fréchet derivative `f'` at `x` and `v ∈ hypertangentCone Ω x`, then
`clarkeDirDerivWithin f Ω x v = (f' v : EReal)`. -/
theorem clarkeDirDerivWithin_eq_of_hasStrictFDerivAt {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrictFDerivAt f f' x) {Ω : Set E} {v : E}
    (hv : v ∈ hypertangentCone Ω x) :
    clarkeDirDerivWithin f Ω x v = (f' v : EReal) := by
  have _ := hypertangent_filter_neBot hv
  have hlim_real : Tendsto (fun q : E × ℝ ↦ (f (q.1 + q.2 • v) - f q.1) / q.2)
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (f' v)) := Metric.tendsto_nhds.2 fun δ hδ ↦ by
    let ε : ℝ := δ / (2 * (‖v‖ + 1))
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hψ : Tendsto (fun q : E × ℝ ↦ (q.1 + q.2 • v, q.1))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, x)) := by
      have hcont : Continuous (fun q : E × ℝ ↦ (q.1 + q.2 • v, q.1)) :=
        (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_fst
      have h0 : Tendsto (fun q : E × ℝ ↦ (q.1 + q.2 • v, q.1))
          (𝓝 (x, (0 : ℝ))) (𝓝 (x, x)) := by
        simpa using hcont.tendsto (x, (0 : ℝ))
      exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
    filter_upwards [hψ.eventually (hf.isLittleO.bound hε),
      prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with q hbd hq_pos
    have ht_pos : 0 < q.2 := hq_pos.2
    change ‖f (q.1 + q.2 • v) - f q.1 - f' (q.1 + q.2 • v - q.1)‖ ≤
      ε * ‖q.1 + q.2 • v - q.1‖ at hbd
    rw [add_sub_cancel_left, f'.map_smul, smul_eq_mul, Real.norm_eq_abs,
      norm_smul, Real.norm_of_nonneg ht_pos.le] at hbd
    rw [Real.dist_eq, show (f (q.1 + q.2 • v) - f q.1) / q.2 - f' v =
      (f (q.1 + q.2 • v) - f q.1 - q.2 * f' v) / q.2 by field_simp, abs_div, abs_of_pos ht_pos]
    exact ((div_le_div_of_nonneg_right hbd ht_pos.le).trans_eq (by field_simp)).trans_lt
      ((mul_le_mul_of_nonneg_left (by linarith : ‖v‖ ≤ ‖v‖ + 1) hε.le).trans_lt
        (by dsimp [ε]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)]
            exact half_lt_self hδ))
  have hsub : Tendsto id
      (𝓝[(Ω ×ˢ Set.Ioi (0 : ℝ)) ∩ {p : E × ℝ | p.1 + p.2 • v ∈ Ω}] (x, (0 : ℝ)))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
    (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk
      (tendsto_nhdsWithin_iff.2
        ⟨continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun p hp ↦ hp.1.2⟩)
  have hlim_sub : Tendsto (fun q : E × ℝ ↦ (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal))
      (𝓝[(Ω ×ˢ Set.Ioi (0 : ℝ)) ∩ {p : E × ℝ | p.1 + p.2 • v ∈ Ω}] (x, (0 : ℝ)))
      (𝓝 (f' v : EReal)) :=
    ((continuous_coe_real_ereal.tendsto (f' v)).comp hlim_real).comp hsub
  rw [clarkeDirDerivWithin_def]
  exact hlim_sub.limsup_eq

/-- Constrained Fermat optimality: if `IsLocalMinOn f Ω x` and `v ∈ hypertangentCone Ω x`, then
`0 ≤ clarkeDirDerivWithin f Ω x v`. -/
theorem zero_le_clarkeDirDerivWithin_of_isLocalMinOn {f : E → ℝ} {Ω : Set E} {x v : E}
    (hmin : IsLocalMinOn f Ω x) (hv : v ∈ hypertangentCone Ω x) :
    0 ≤ clarkeDirDerivWithin f Ω x v := by
  have hx : x ∈ Ω := mem_of_mem_hypertangentCone hv
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • v ∈ Ω :=
    eventually_add_smul_dir_mem_of_mem_hypertangentCone hv tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ hx) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      self_mem_nhdsWithin
  have hslice : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] (0 : ℝ))
      (𝓝[(Ω ×ˢ Set.Ioi (0 : ℝ)) ∩ {q : E × ℝ | q.1 + q.2 • v ∈ Ω}] (x, (0 : ℝ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [nhds_prod_eq]
      exact tendsto_const_nhds.prodMk (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    · filter_upwards [hev_mem, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht_mem ht_pos
      exact ⟨⟨hx, ht_pos⟩, ht_mem⟩
  have hline : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝[Ω] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev_mem⟩
    have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  have h0_le : (0 : EReal) ≤
      Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
    refine ereal_le_limsup_of_eventually ?_
    filter_upwards [hline.eventually hmin, self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
      with t ht (ht_pos : 0 < t)
    exact EReal.coe_le_coe_iff.2 (div_nonneg (sub_nonneg.2 ht) ht_pos.le)
  rw [clarkeDirDerivWithin_def]
  exact h0_le.trans
    (limsup_comp_le_ereal hslice
      (fun q : E × ℝ ↦ (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal)))

end ClarkeDirDerivWithinCalculus

/-! ### Within-Set Local Lipschitz Continuity and Perturbed-Sequence Optimality -/

section LocallyLipschitzWithinAt

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Local `K`-Lipschitz continuity of `f : E → ℝ` within `Ω` at `x`: `0 ≤ K` and there exists
`U ∈ 𝓝 x` such that `|f y - f z| ≤ K * ‖y - z‖` for all `y, z ∈ Ω ∩ U`. -/
def IsLocallyLipschitzWithWithinAt (K : ℝ) (f : E → ℝ) (Ω : Set E) (x : E) : Prop :=
  0 ≤ K ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ Ω ∩ U, ∀ z ∈ Ω ∩ U, |f y - f z| ≤ K * ‖y - z‖

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.IsLocallyLipschitzWithWithinAt`. -/
theorem isLocallyLipschitzWithWithinAt_def (K : ℝ) (f : E → ℝ) (Ω : Set E) (x : E) :
    IsLocallyLipschitzWithWithinAt K f Ω x =
      (0 ≤ K ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ Ω ∩ U, ∀ z ∈ Ω ∩ U, |f y - f z| ≤ K * ‖y - z‖) := by
  rfl

/-- Logical characterization of `PaperLib.VariationalAnalysis.IsLocallyLipschitzWithWithinAt`. -/
@[grind =]
theorem isLocallyLipschitzWithWithinAt_iff {K : ℝ} {f : E → ℝ} {Ω : Set E} {x : E} :
    IsLocallyLipschitzWithWithinAt K f Ω x ↔
      0 ≤ K ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ Ω ∩ U, ∀ z ∈ Ω ∩ U, |f y - f z| ≤ K * ‖y - z‖ := by
  rfl

/-- Equivalence between `IsLocallyLipschitzWithWithinAt (K : ℝ) f Ω x` (`K : ℝ≥0`) and existence
of a neighborhood `U ∈ 𝓝 x` satisfying `LipschitzOnWith K f (Ω ∩ U)`. -/
theorem isLocallyLipschitzWithWithinAt_coe_iff_exists_lipschitzOnWith
    {K : ℝ≥0} {f : E → ℝ} {Ω : Set E} {x : E} :
    IsLocallyLipschitzWithWithinAt (K : ℝ) f Ω x ↔ ∃ U ∈ 𝓝 x, LipschitzOnWith K f (Ω ∩ U) := by
  rw [isLocallyLipschitzWithWithinAt_iff, and_iff_right K.coe_nonneg]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  simp only [lipschitzOnWith_iff_dist_le_mul, dist_eq_norm, Real.norm_eq_abs]

/-- Local Lipschitz continuity of `f : E → ℝ` within `Ω` at `x`. -/
def IsLocallyLipschitzWithinAt (f : E → ℝ) (Ω : Set E) (x : E) : Prop :=
  ∃ K : ℝ, IsLocallyLipschitzWithWithinAt K f Ω x

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.IsLocallyLipschitzWithinAt`. -/
theorem isLocallyLipschitzWithinAt_def (f : E → ℝ) (Ω : Set E) (x : E) :
    IsLocallyLipschitzWithinAt f Ω x = (∃ K : ℝ, IsLocallyLipschitzWithWithinAt K f Ω x) := by
  rfl

/-- Logical characterization of `PaperLib.VariationalAnalysis.IsLocallyLipschitzWithinAt`. -/
@[grind =]
theorem isLocallyLipschitzWithinAt_iff {f : E → ℝ} {Ω : Set E} {x : E} :
    IsLocallyLipschitzWithinAt f Ω x ↔ ∃ K : ℝ, IsLocallyLipschitzWithWithinAt K f Ω x := by
  rfl

/-- Ambient local `K`-Lipschitz continuity at `x` implies local `K`-Lipschitz continuity within
any set `Ω` at `x`. -/
theorem isLocallyLipschitzWithWithinAt_of_isLocallyLipschitzWithAt
    {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x) (Ω : Set E) :
    IsLocallyLipschitzWithWithinAt K f Ω x := by
  rcases isLocallyLipschitzWithAt_iff.mp hf with ⟨hK, U, hU, hlip⟩
  exact ⟨hK, U, hU, fun y hy z hz ↦ hlip y hy.2 z hz.2⟩

/-- Ambient local Lipschitz continuity at `x` implies local Lipschitz continuity within any
set `Ω` at `x`. -/
theorem isLocallyLipschitzWithinAt_of_isLocallyLipschitzAt
    {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) (Ω : Set E) :
    IsLocallyLipschitzWithinAt f Ω x :=
  let ⟨K, hK⟩ := hf
  ⟨K, isLocallyLipschitzWithWithinAt_of_isLocallyLipschitzWithAt hK Ω⟩

/-- If `f` is locally `K`-Lipschitz within `Ω` at `x ∈ Ω`, then `f` is continuous within `Ω` at
`x`. -/
theorem IsLocallyLipschitzWithWithinAt.continuousWithinAt {K : ℝ} {f : E → ℝ} {Ω : Set E} {x : E}
    (hf : IsLocallyLipschitzWithWithinAt K f Ω x) (hx : x ∈ Ω) :
    ContinuousWithinAt f Ω x := by
  rcases isLocallyLipschitzWithWithinAt_iff.mp hf with ⟨hK, U, hU, hlip⟩
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hBall : Metric.ball x (ε / (K + 1)) ∈ 𝓝 x :=
    Metric.ball_mem_nhds x (div_pos hε (by linarith))
  have hMem : Ω ∩ (U ∩ Metric.ball x (ε / (K + 1))) ∈ 𝓝[Ω] x :=
    inter_mem_nhdsWithin Ω (Filter.inter_mem hU hBall)
  filter_upwards [hMem] with y ⟨hyΩ, hyU, hyB⟩
  have hdist : ‖y - x‖ < ε / (K + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
  rw [Real.dist_eq]
  have h1 : |f y - f x| ≤ K * ‖y - x‖ := hlip y ⟨hyΩ, hyU⟩ x ⟨hx, mem_of_mem_nhds hU⟩
  have h2 : K * ‖y - x‖ ≤ (K + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
  have h3 : (K + 1) * ‖y - x‖ < ε := by
    calc (K + 1) * ‖y - x‖ < (K + 1) * (ε / (K + 1)) :=
          mul_lt_mul_of_pos_left hdist (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  exact (h1.trans h2).trans_lt h3

end LocallyLipschitzWithinAt

section ClarkeDirDerivWithinPerturbed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Within-set perturbed-sequence lower bound: if `hf : IsLocallyLipschitzWithWithinAt K f Ω x`,
`hv : v ∈ hypertangentCone Ω x`, `[l.NeBot]`, `p → x` (eventually in `Ω`), `t → 0` (eventually
`> 0`), `w → v`, and eventually `f (p k) ≤ f (p k + t k • w k)`, then
`0 ≤ clarkeDirDerivWithin f Ω x v`. -/
theorem IsLocallyLipschitzWithWithinAt.zero_le_clarkeDirDerivWithin_of_tendsto
    {K : ℝ} {f : E → ℝ} {Ω : Set E} {x : E} (hf : IsLocallyLipschitzWithWithinAt K f Ω x)
    {v : E} (hv : v ∈ hypertangentCone Ω x)
    {α : Type*} {l : Filter α} [l.NeBot]
    {p : α → E} {w : α → E} {t : α → ℝ}
    (hp_tend : Tendsto p l (𝓝 x)) (hp_mem : ∀ᶠ k in l, p k ∈ Ω)
    (ht_tend : Tendsto t l (𝓝 (0 : ℝ))) (ht_pos : ∀ᶠ k in l, 0 < t k)
    (hw_tend : Tendsto w l (𝓝 v))
    (hle : ∀ᶠ k in l, f (p k) ≤ f (p k + t k • w k)) :
    0 ≤ clarkeDirDerivWithin f Ω x v := by
  rcases isLocallyLipschitzWithWithinAt_iff.mp hf with ⟨_, U, hU, hlip⟩
  have hpv_mem : ∀ᶠ k in l, p k + t k • v ∈ Ω :=
    eventually_add_smul_dir_mem_of_mem_hypertangentCone hv hp_tend hp_mem ht_tend ht_pos
  have hpw_mem : ∀ᶠ k in l, p k + t k • w k ∈ Ω :=
    eventually_add_smul_mem_of_mem_hypertangentCone hv hp_tend hp_mem hw_tend ht_tend ht_pos
  have hpv_tend : Tendsto (fun k ↦ p k + t k • v) l (𝓝 x) := by
    simpa using hp_tend.add (ht_tend.smul tendsto_const_nhds)
  have hpw_tend : Tendsto (fun k ↦ p k + t k • w k) l (𝓝 x) := by
    simpa using hp_tend.add (ht_tend.smul hw_tend)
  have hΦ : Tendsto (fun k ↦ (p k, t k)) l
      (𝓝[(Ω ×ˢ Set.Ioi (0 : ℝ)) ∩ {q : E × ℝ | q.1 + q.2 • v ∈ Ω}] (x, (0 : ℝ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by rw [nhds_prod_eq]; exact hp_tend.prodMk ht_tend, ?_⟩
    filter_upwards [hp_mem, ht_pos, hpv_mem] with k hpΩ ht0 hpvΩ
    exact ⟨⟨hpΩ, ht0⟩, hpvΩ⟩
  have herr_tend : Tendsto (fun k ↦ (((-(K * ‖v - w k‖) : ℝ) : EReal))) l (𝓝 (0 : EReal)) := by
    have hnorm : Tendsto (fun k ↦ ‖v - w k‖) l (𝓝 0) := by
      have hsub := tendsto_iff_norm_sub_tendsto_zero.mp hw_tend
      refine hsub.congr fun k ↦ norm_sub_rev (w k) v
    have hreal : Tendsto (fun k ↦ -(K * ‖v - w k‖)) l (𝓝 (0 : ℝ)) := by
      simpa using (hnorm.const_mul K).neg
    exact (continuous_coe_real_ereal.tendsto (0 : ℝ)).comp hreal
  have hlow : ∀ᶠ k in l, (((-(K * ‖v - w k‖) : ℝ) : EReal)) ≤
      (((f (p k + t k • v) - f (p k)) / t k : ℝ) : EReal) := by
    filter_upwards [hpv_mem, hpv_tend hU, hpw_mem, hpw_tend hU, ht_pos, hle]
      with k hpvΩ hpvU hpwΩ hpwU ht0 hfk
    rw [EReal.coe_le_coe_iff, le_div_iff₀ ht0]
    have hlip_vw : |f (p k + t k • v) - f (p k + t k • w k)| ≤
        K * ‖(p k + t k • v) - (p k + t k • w k)‖ :=
      hlip _ ⟨hpvΩ, hpvU⟩ _ ⟨hpwΩ, hpwU⟩
    have hdiff_norm : ‖(p k + t k • v) - (p k + t k • w k)‖ = t k * ‖v - w k‖ := by
      have heq : (p k + t k • v) - (p k + t k • w k) = t k • (v - w k) := by
        rw [smul_sub]
        abel
      rw [heq, norm_smul, Real.norm_of_nonneg ht0.le]
    rw [hdiff_norm] at hlip_vw
    have hsub_le : -(K * (t k * ‖v - w k‖)) ≤ f (p k + t k • v) - f (p k + t k • w k) :=
      (abs_le.mp hlip_vw).1
    nlinarith
  have hlim0 : (0 : EReal) ≤
      Filter.limsup (fun k ↦ (((f (p k + t k • v) - f (p k)) / t k : ℝ) : EReal)) l := by
    calc (0 : EReal) = Filter.limsup (fun k ↦ (((-(K * ‖v - w k‖) : ℝ) : EReal))) l :=
          herr_tend.limsup_eq.symm
      _ ≤ Filter.limsup (fun k ↦ (((f (p k + t k • v) - f (p k)) / t k : ℝ) : EReal)) l :=
          limsup_mono_eventually_ereal hlow
  rw [clarkeDirDerivWithin_def]
  exact hlim0.trans
    (limsup_comp_le_ereal hΦ
      (fun q : E × ℝ ↦ (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal)))

/-- Perturbed-sequence lower bound: if `hf : IsLocallyLipschitzWithAt K f x`,
`hv : v ∈ hypertangentCone Ω x`, `[l.NeBot]`, `p → x` (eventually in `Ω`), `t → 0` (eventually
`> 0`), `w → v`, and eventually `f (p k) ≤ f (p k + t k • w k)`, then
`0 ≤ clarkeDirDerivWithin f Ω x v`. -/
theorem zero_le_clarkeDirDerivWithin_of_isLocallyLipschitzWithAt_of_tendsto
    {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x)
    {Ω : Set E} {v : E} (hv : v ∈ hypertangentCone Ω x)
    {α : Type*} {l : Filter α} [l.NeBot]
    {p : α → E} {w : α → E} {t : α → ℝ}
    (hp_tend : Tendsto p l (𝓝 x)) (hp_mem : ∀ᶠ k in l, p k ∈ Ω)
    (ht_tend : Tendsto t l (𝓝 (0 : ℝ))) (ht_pos : ∀ᶠ k in l, 0 < t k)
    (hw_tend : Tendsto w l (𝓝 v))
    (hle : ∀ᶠ k in l, f (p k) ≤ f (p k + t k • w k)) :
    0 ≤ clarkeDirDerivWithin f Ω x v :=
  IsLocallyLipschitzWithWithinAt.zero_le_clarkeDirDerivWithin_of_tendsto
    (isLocallyLipschitzWithWithinAt_of_isLocallyLipschitzWithAt hf Ω)
    hv hp_tend hp_mem ht_tend ht_pos hw_tend hle

end ClarkeDirDerivWithinPerturbed

/-! ### Concrete Witnesses -/

section Witnesses

/-- Strict separation witness: `hypertangentCone (Set.Ici (0 : ℝ)) 0` is a proper subset of
`posTangentConeAt (Set.Ici (0 : ℝ)) 0` (witnessed by `0`). -/
theorem hypertangentCone_Ici_zero_ssubset_posTangentConeAt :
    hypertangentCone (Set.Ici (0 : ℝ)) 0 ⊂ posTangentConeAt (Set.Ici (0 : ℝ)) 0 := by
  refine ⟨hypertangentCone_subset_posTangentConeAt (Set.Ici (0 : ℝ)) 0, fun hsub ↦ ?_⟩
  have h0_pos : (0 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 :=
    innerTangentCone_subset_posTangentConeAt _ _
      (zero_mem_innerTangentCone_iff.mpr (subset_closure (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ))))
  have h0_hyp := hsub h0_pos
  rw [hypertangentCone_Ici_zero] at h0_hyp
  exact lt_irrefl (0 : ℝ) h0_hyp

/-- Concrete constrained Clarke directional derivative of `abs` on `Set.Ici (0 : ℝ)` at `0` in
direction `1`. -/
theorem clarkeDirDerivWithin_abs_Ici_zero :
    clarkeDirDerivWithin abs (Set.Ici (0 : ℝ)) 0 1 = 1 := by
  have _ := hypertangent_filter_neBot one_mem_hypertangentCone_Ici_zero
  rw [clarkeDirDerivWithin_def]
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hp : 0 ≤ q.1 := hq.1.1
  have ht : 0 < q.2 := hq.1.2
  rw [smul_eq_mul, mul_one, abs_of_nonneg (by positivity), abs_of_nonneg hp,
    add_sub_cancel_left, div_self ht.ne']
  rfl

example : clarkeDirDerivWithin (fun x : ℝ ↦ x ^ 2) (Set.Icc (-10 : ℝ) 10) 1 (-1) = (-2 : ℝ) := by
  have hx : (1 : ℝ) ∈ interior (Set.Icc (-10 : ℝ) 10) := by
    rw [interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  rw [clarkeDirDerivWithin_eq_clarkeDirDeriv_of_mem_interior _ hx]
  have hd : HasStrictDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (1 : ℝ) ^ 1) 1 :=
    hasStrictDerivAt_pow 2 (1 : ℝ)
  rw [hd.hasStrictFDerivAt.clarkeDirDeriv_eq (-1)]
  simp

/-- Positive witness: the norm is locally `1`-Lipschitz within any subset `Ω` at `0`. -/
theorem isLocallyLipschitzWithWithinAt_norm_zero {E : Type*} [SeminormedAddCommGroup E]
    (Ω : Set E) :
    IsLocallyLipschitzWithWithinAt 1 (fun x : E ↦ ‖x‖) Ω 0 :=
  isLocallyLipschitzWithWithinAt_of_isLocallyLipschitzWithAt (isLocallyLipschitzWithAt_norm 0) Ω

/-- Positive witness: the norm is locally Lipschitz within any subset `Ω` at `0`. -/
theorem isLocallyLipschitzWithinAt_norm_zero {E : Type*} [SeminormedAddCommGroup E]
    (Ω : Set E) :
    IsLocallyLipschitzWithinAt (fun x : E ↦ ‖x‖) Ω 0 :=
  ⟨1, isLocallyLipschitzWithWithinAt_norm_zero Ω⟩

/-- Negative witness: `Real.sqrt` is not locally `K`-Lipschitz within `Set.Ici (0 : ℝ)` at `0`
for any `K : ℝ`. -/
theorem not_isLocallyLipschitzWithWithinAt_sqrt_Ici_zero (K : ℝ) :
    ¬ IsLocallyLipschitzWithWithinAt K Real.sqrt (Set.Ici (0 : ℝ)) 0 := by
  rintro ⟨hK, U, hU, hlip⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  let y : ℝ := min (r / 2) (1 / (2 * (K + 1) ^ 2))
  have hy_pos : 0 < y := lt_min (half_pos hr) (div_pos zero_lt_one (by positivity))
  have hy_mem : y ∈ Set.Ici (0 : ℝ) ∩ U := by
    refine ⟨hy_pos.le, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) ∩ U := ⟨le_rfl, mem_of_mem_nhds hU⟩
  have hbd := hlip y hy_mem 0 h0_mem
  rw [Real.sqrt_zero, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hy_pos,
    abs_of_pos (Real.sqrt_pos.2 hy_pos)] at hbd
  have hy_small : y < 1 / (K + 1) ^ 2 := by
    have hle : y ≤ 1 / (2 * (K + 1) ^ 2) := min_le_right _ _
    have hlt : 1 / (2 * (K + 1) ^ 2) < 1 / (K + 1) ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    exact hle.trans_lt hlt
  have hsq : y ≤ K ^ 2 * y ^ 2 := by
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg y) hbd
    rwa [Real.mul_self_sqrt hy_pos.le, show K * y * (K * y) = K ^ 2 * y ^ 2 by ring] at hmul
  have hKy : K ^ 2 * y < 1 := by
    have hK2 : K ^ 2 ≤ (K + 1) ^ 2 := by nlinarith
    calc K ^ 2 * y ≤ (K + 1) ^ 2 * y := mul_le_mul_of_nonneg_right hK2 hy_pos.le
      _ < (K + 1) ^ 2 * (1 / (K + 1) ^ 2) :=
          mul_lt_mul_of_pos_left hy_small (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  nlinarith [mul_lt_mul_of_pos_right hKy hy_pos]

/-- Negative witness: `Real.sqrt` is not locally Lipschitz within `Set.Ici (0 : ℝ)` at `0`. -/
theorem not_isLocallyLipschitzWithinAt_sqrt_Ici_zero :
    ¬ IsLocallyLipschitzWithinAt Real.sqrt (Set.Ici (0 : ℝ)) 0 := by
  rintro ⟨K, hK⟩
  exact not_isLocallyLipschitzWithWithinAt_sqrt_Ici_zero K hK

end Witnesses

end PaperLib.VariationalAnalysis
