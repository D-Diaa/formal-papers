module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.EllipticPDE.DirichletFlattening
import PaperLib.Analysis.EllipticPDE.NeumannRegularity.ChartSetup
import PaperLib.Analysis.PolyhedralSteklovRegularity.DgjkHalfTrace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.Ellipticity.Extension
import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient

/-!
# Local Boundary Chart `H²` Regularity for the Homogeneous Neumann Problem

This module establishes local `W^{2,2}` regularity up to the boundary of a bounded `C^{1,1}`
domain `Ω ⊆ ℝᵈ` (`d ≥ 1`) for weak Neumann resolvent solutions `u₁ = neumannResolventW1p Ω hlam f`.
In each local `C^{1,1}` boundary-flattening chart, the weak Neumann equation transforms into a
uniformly elliptic, locally Lipschitz divergence-form equation on a half-space slice without any
boundary condition imposed on the flat boundary `{y₀ = 0}`. Testing against localized tangential
difference quotients `-D^{-t}_τ (ψ² D^t_τ w)` yields uniform `L²` bounds on tangential second
derivatives, after which normal second derivative recovery and `C^{1,1}` change of variables
in `W^{2,2}` yield `W^{2,2}` regularity on a neighborhood of the boundary point.

## Main declarations

* `TauCeti.PDE.exists_w22_chart_neumannResolventW1p`: for every boundary point `x₀ ∈ frontier Ω`
  of a `C^{1,1}` domain `Ω ⊆ ℝᵈ` (`d ≥ 1`), `λ > 0`, and `f ∈ L²(Ω)`, there exist an open
  neighborhood `W` of `x₀` and `w ∈ W^{2,2}(Ω ∩ W)` whose first-order part equals the restriction
  of `neumannResolventW1p Ω hlam f` to `Ω ∩ W`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace _root_.MeasureTheory Metric Set TopologicalSpace NeumannChart
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

/-! ### Localized tangential difference-quotient estimate and half-space `H²` regularity -/

section LocalRegularity

/-- Gradient `L²` estimate for `g = ψ² q` in terms of `X = ‖ψ • ∇q‖_{L²(H)}`. -/
private lemma norm_gradient_sq_cutoff_le {d : ℕ} (hn : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ01 : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) {Mψ : ℝ} (hMψ0 : 0 ≤ Mψ) (hgradM : ∀ x, ‖∇ ψ x‖ ≤ Mψ)
    {M2 : ℝ} (hM20 : 0 ≤ M2)
    (hψ2M : ∀ y ∈ (DirichletW2p.upperHalfSpace hn : Set _), |ψ y ^ 2| ≤ M2)
    (hgrad2M : ∀ y ∈ (DirichletW2p.upperHalfSpace hn : Set _), ‖∇ (fun z ↦ ψ z ^ 2) y‖ ≤ M2)
    (hgrad_ψ2 : ∀ y, ∇ (fun z ↦ ψ z ^ 2) y = (2 * ψ y) • ∇ ψ y)
    (q : W1p volume (DirichletW2p.upperHalfSpace hn) 2)
    {Mq : ℝ} (hq_val : ‖W1p.value q‖ ≤ Mq)
    (hψq_mem : MemLp (fun y ↦ ψ y • W1p.gradient q y) 2
      (volume.restrict (DirichletW2p.upperHalfSpace hn : Set _))) :
    ‖W1p.gradient (W1p.contDiffSMul (fun z ↦ ψ z ^ 2) (hψ.pow 2) hM20 hψ2M hgrad2M q)‖ ≤
      ‖hψq_mem.toLp _‖ + 2 * Mψ * Mq := by
  let H := DirichletW2p.upperHalfSpace hn
  let g := W1p.contDiffSMul (fun z ↦ ψ z ^ 2) (hψ.pow 2) hM20 hψ2M hgrad2M q
  let X_lp := hψq_mem.toLp (fun y ↦ ψ y • W1p.gradient q y)
  let X : ℝ := ‖X_lp‖
  have hMq0 : 0 ≤ Mq := (norm_nonneg _).trans hq_val
  have hg_grad : ‖W1p.gradient g‖ ≤ X + 2 * Mψ * Mq := by
    have hpw : ∀ᵐ y ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin d))),
        ‖W1p.gradient g y‖ ≤ ‖X_lp y‖ + (2 * Mψ) * |W1p.value q y| := by
      filter_upwards [W1p.gradient_contDiffSMul_ae (hψ.pow 2) hM20 hψ2M hgrad2M q,
        hψq_mem.coeFn_toLp] with y hgg hX
      rw [hgg, hgrad_ψ2]
      have h1 : ‖(ψ y ^ 2) • W1p.gradient q y‖ ≤ ‖X_lp y‖ := by
        rw [hX, show (ψ y ^ 2) • W1p.gradient q y = ψ y • (ψ y • W1p.gradient q y) by
          simp only [pow_two, mul_smul], norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ01 y).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hψ01 y).2
      have h2 : ‖W1p.value q y • (2 * ψ y) • ∇ ψ y‖ ≤ (2 * Mψ) * |W1p.value q y| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (hψ01 y).1]
        have hle : 2 * ψ y * ‖∇ ψ y‖ ≤ 2 * Mψ := by
          calc 2 * ψ y * ‖∇ ψ y‖ ≤ 2 * 1 * Mψ := by
                gcongr
                · exact (hψ01 y).2
                · exact hgradM y
            _ = 2 * Mψ := by ring
        calc |W1p.value q y| * (2 * ψ y * ‖∇ ψ y‖) ≤ |W1p.value q y| * (2 * Mψ) :=
              mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ = 2 * Mψ * |W1p.value q y| := mul_comm _ _
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hX_n : eLpNorm (fun y ↦ ‖X_lp y‖) 2 (volume.restrict (H : Set _)) = ENNReal.ofReal X := by
      rw [eLpNorm_norm (X_lp : _ → _) (Lp.aestronglyMeasurable _),
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top X_lp), ← Lp.norm_def]
    have hq_n : eLpNorm (fun y ↦ (2 * Mψ) * |W1p.value q y|) 2 (volume.restrict (H : Set _)) =
        ENNReal.ofReal (2 * Mψ) * ENNReal.ofReal ‖W1p.value q‖ := by
      rw [show (fun y ↦ (2 * Mψ) * |W1p.value q y|) =
            (2 * Mψ) • fun y ↦ ‖W1p.value q y‖ from funext fun _ ↦ rfl,
        eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity),
        eLpNorm_norm (W1p.value q : _ → _) (Lp.aestronglyMeasurable _),
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (W1p.value q)), ← Lp.norm_def]
    have hsum_eLp : eLpNorm (W1p.gradient g) 2 (volume.restrict (H : Set _)) ≤
        ENNReal.ofReal (X + 2 * Mψ * Mq) := by
      calc eLpNorm (W1p.gradient g) 2 (volume.restrict (H : Set _))
          ≤ eLpNorm (fun y ↦ ‖X_lp y‖ + (2 * Mψ) * |W1p.value q y|) 2
              (volume.restrict (H : Set _)) :=
            eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hpw.mono fun y hy ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hy)
        _ ≤ eLpNorm (fun y ↦ ‖X_lp y‖) 2 (volume.restrict (H : Set _)) +
              eLpNorm (fun y ↦ (2 * Mψ) * |W1p.value q y|) 2 (volume.restrict (H : Set _)) :=
            eLpNorm_add_le one_le_two
        _ = ENNReal.ofReal X + ENNReal.ofReal (2 * Mψ) * ENNReal.ofReal ‖W1p.value q‖ := by
            rw [hX_n, hq_n]
        _ ≤ ENNReal.ofReal X + ENNReal.ofReal (2 * Mψ) * ENNReal.ofReal Mq := by gcongr
        _ = ENNReal.ofReal (X + 2 * Mψ * Mq) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (norm_nonneg _)
              (by positivity)]
    rw [Lp.norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_eLp).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact hg_grad

private lemma integral_norm_mul_norm_le {α E₁ E₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (f : Lp E₁ 2 μ) (g : Lp E₂ 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  let fn : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp _
  let gn : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp _
  have h1 := abs_real_inner_le_norm fn gn
  have hL : ⟪fn, gn⟫_ℝ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx]; simp [RCLike.inner_apply, mul_comm]
  have hfn : ‖fn‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
  have hgn : ‖gn‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp g).norm.coeFn_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
  rw [hL, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity), hfn, hgn] at h1
  exact h1

private lemma matrixBilinearForm_sq_cutoff_expand {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (c s : ℝ) (v g : EuclideanSpace ℝ (Fin d)) :
    matrixBilinearForm M (c ^ 2 • g + s • (2 * c) • v) g =
      matrixBilinearForm M (c • g) (c • g) +
        (2 * s) * matrixBilinearForm M v (c • g) := by
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  ring

private lemma abs_sq_cutoff_cross_term_le {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn univ a lam Lam)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {Mψ : ℝ} (hgradM : ∀ x, ‖∇ ψ x‖ ≤ Mψ)
    (v : ℝ) (g : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    |(2 * v) * matrixBilinearForm (a y) (∇ ψ y) (ψ y • g)| ≤
      (2 * Lam * Mψ) * (‖v‖ * ‖ψ y • g‖) := by
  have hLam0 : 0 ≤ Lam := ha.upper_nonneg
  have hub : |matrixBilinearForm (a y) (∇ ψ y) (ψ y • g)| ≤ Lam * ‖∇ ψ y‖ * ‖ψ y • g‖ := by
    rw [matrixBilinearForm_apply]
    exact ha.upper_bound (mem_univ y) (∇ ψ y) (ψ y • g)
  have h1 : Lam * ‖∇ ψ y‖ * ‖ψ y • g‖ ≤ Lam * Mψ * ‖ψ y • g‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgradM y) hLam0) (norm_nonneg _)
  rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc 2 * |v| * |matrixBilinearForm (a y) (∇ ψ y) (ψ y • g)|
      ≤ 2 * |v| * (Lam * Mψ * ‖ψ y • g‖) :=
        mul_le_mul_of_nonneg_left (hub.trans h1) (by positivity)
    _ = 2 * Lam * Mψ * (‖v‖ * ‖ψ y • g‖) := by rw [Real.norm_eq_abs]; ring

private lemma integrable_and_lower_bound_sq_cutoff_main {d : ℕ} (hn : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ} {K' : ℝ≥0}
    (ha : UniformlyEllipticOn univ a lam Lam)
    (hK : LipschitzWith K' (fun y ↦ matrixBilinearForm (a y)))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (q : W1p volume (DirichletW2p.upperHalfSpace hn) 2)
    (hψq_mem : MemLp (fun y ↦ ψ y • W1p.gradient q y) 2
      (volume.restrict (DirichletW2p.upperHalfSpace hn : Set _))) :
    Integrable (fun y ↦ matrixBilinearForm (a y) (ψ y • W1p.gradient q y)
        (ψ y • W1p.gradient q y))
      (volume.restrict (DirichletW2p.upperHalfSpace hn : Set _)) ∧
    lam * ‖hψq_mem.toLp _‖ ^ 2 ≤
      ∫ y in (DirichletW2p.upperHalfSpace hn : Set _),
        matrixBilinearForm (a y) (ψ y • W1p.gradient q y) (ψ y • W1p.gradient q y) := by
  let H := DirichletW2p.upperHalfSpace hn
  let X_lp := hψq_mem.toLp (fun y ↦ ψ y • W1p.gradient q y)
  have hI_main : Integrable (fun y ↦ matrixBilinearForm (a y) (ψ y • W1p.gradient q y)
      (ψ y • W1p.gradient q y)) (volume.restrict (H : Set _)) := by
    refine (hψq_mem.norm.integrable_sq.const_mul Lam).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hK.continuous.aestronglyMeasurable.prodMk hψq_mem.aestronglyMeasurable)).prodMk
            hψq_mem.aestronglyMeasurable))
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, matrixBilinearForm_apply]
    exact (ha.upper_bound (mem_univ y) _ _).trans_eq (by ring)
  refine ⟨hI_main, ?_⟩
  have hX_sq :
      ∫ y in (H : Set (EuclideanSpace ℝ (Fin d))), ‖ψ y • W1p.gradient q y‖ ^ 2 = ‖X_lp‖ ^ 2 := by
    have h2 : ∫ y in (H : Set (EuclideanSpace ℝ (Fin d))), ‖X_lp y‖ ^ 2 = ‖X_lp‖ ^ 2 := by
      have hh := L2.inner_def (𝕜 := ℝ) X_lp X_lp
      rw [real_inner_self_eq_norm_sq] at hh
      rw [hh]
      exact integral_congr_ae (.of_forall fun y ↦ (real_inner_self_eq_norm_sq _).symm)
    rw [← h2]
    exact integral_congr_ae (hψq_mem.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [← hX_sq, ← integral_const_mul]
  refine integral_mono (hψq_mem.norm.integrable_sq.const_mul lam) hI_main fun y ↦ ?_
  rw [matrixBilinearForm_apply, ← Matrix.toQuadraticForm'_apply]
  exact ha.lower_bound (mem_univ y) _

private lemma integrable_and_bound_sq_cutoff_cross {d : ℕ} (hn : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ} {K' : ℝ≥0}
    (ha : UniformlyEllipticOn univ a lam Lam)
    (hK : LipschitzWith K' (fun y ↦ matrixBilinearForm (a y)))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {Mψ : ℝ} (hgradM : ∀ x, ‖∇ ψ x‖ ≤ Mψ)
    (q : W1p volume (DirichletW2p.upperHalfSpace hn) 2)
    {Mq : ℝ} (hq_val : ‖W1p.value q‖ ≤ Mq)
    (hψq_mem : MemLp (fun y ↦ ψ y • W1p.gradient q y) 2
      (volume.restrict (DirichletW2p.upperHalfSpace hn : Set _))) :
    Integrable (fun y ↦ (2 * W1p.value q y) *
        matrixBilinearForm (a y) (∇ ψ y) (ψ y • W1p.gradient q y))
      (volume.restrict (DirichletW2p.upperHalfSpace hn : Set _)) ∧
    |∫ y in (DirichletW2p.upperHalfSpace hn : Set _), (2 * W1p.value q y) *
        matrixBilinearForm (a y) (∇ ψ y) (ψ y • W1p.gradient q y)| ≤
      2 * Lam * Mψ * Mq * ‖hψq_mem.toLp _‖ := by
  let H := DirichletW2p.upperHalfSpace hn
  let X_lp := hψq_mem.toLp (fun y ↦ ψ y • W1p.gradient q y)
  have hLam0 : 0 ≤ Lam := ha.upper_nonneg
  have hMψ0 : 0 ≤ Mψ := (norm_nonneg _).trans (hgradM 0)
  have hptw : ∀ y, |(2 * W1p.value q y) *
      matrixBilinearForm (a y) (∇ ψ y) (ψ y • W1p.gradient q y)| ≤
      (2 * Lam * Mψ) * (‖W1p.value q y‖ * ‖ψ y • W1p.gradient q y‖) :=
    fun y ↦ abs_sq_cutoff_cross_term_le ha hgradM (W1p.value q y) (W1p.gradient q y) y
  have hI_err : Integrable (fun y ↦ (2 * W1p.value q y) *
      matrixBilinearForm (a y) (∇ ψ y) (ψ y • W1p.gradient q y))
      (volume.restrict (H : Set _)) :=
    (((Lp.memLp (W1p.value q)).norm.integrable_mul hψq_mem.norm).const_mul
      (2 * Lam * Mψ)).mono'
      ((aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable _)).mul
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
            (hK.continuous.aestronglyMeasurable.prodMk
              (hψ.gradient_right (m := 0) (by simp)).continuous.aestronglyMeasurable)).prodMk
                hψq_mem.aestronglyMeasurable)))
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hptw y)
  refine ⟨hI_err, ?_⟩
  have hcs := integral_norm_mul_norm_le (W1p.value q) X_lp
  calc |∫ y in (H : Set _), (2 * W1p.value q y) *
          matrixBilinearForm (a y) (∇ ψ y) (ψ y • W1p.gradient q y)|
      ≤ ∫ y in (H : Set _), |(2 * W1p.value q y) *
          matrixBilinearForm (a y) (∇ ψ y) (ψ y • W1p.gradient q y)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y in (H : Set _), (2 * Lam * Mψ) * (‖W1p.value q y‖ * ‖X_lp y‖) := by
        refine integral_mono_ae hI_err.abs
          (((Lp.memLp (W1p.value q)).norm.integrable_mul (Lp.memLp X_lp).norm).const_mul
            (2 * Lam * Mψ))
          (hψq_mem.coeFn_toLp.mono fun y hX ↦ by dsimp only; rw [hX]; exact hptw y)
    _ = (2 * Lam * Mψ) * ∫ y in (H : Set _), ‖W1p.value q y‖ * ‖X_lp y‖ := integral_const_mul _ _
    _ ≤ (2 * Lam * Mψ) * (Mq * ‖X_lp‖) := by
        refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hq_val (norm_nonneg _)
    _ = 2 * Lam * Mψ * Mq * ‖X_lp‖ := by ring

private lemma energyFormH1_lower_bound_sq_cutoff_energy {d : ℕ} (hn : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ} {K' : ℝ≥0}
    (ha : UniformlyEllipticOn univ a lam Lam)
    (hK : LipschitzWith K' (fun y ↦ matrixBilinearForm (a y)))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {Mψ : ℝ} (hgradM : ∀ x, ‖∇ ψ x‖ ≤ Mψ)
    {M2 : ℝ} (hM20 : 0 ≤ M2)
    (hψ2M : ∀ y ∈ (DirichletW2p.upperHalfSpace hn : Set _), |ψ y ^ 2| ≤ M2)
    (hgrad2M : ∀ y ∈ (DirichletW2p.upperHalfSpace hn : Set _), ‖∇ (fun z ↦ ψ z ^ 2) y‖ ≤ M2)
    (hgrad_ψ2 : ∀ y, ∇ (fun z ↦ ψ z ^ 2) y = (2 * ψ y) • ∇ ψ y)
    (q : W1p volume (DirichletW2p.upperHalfSpace hn) 2)
    {Mq : ℝ} (hq_val : ‖W1p.value q‖ ≤ Mq)
    (hψq_mem : MemLp (fun y ↦ ψ y • W1p.gradient q y) 2
      (volume.restrict (DirichletW2p.upperHalfSpace hn : Set _))) :
    lam * ‖hψq_mem.toLp _‖ ^ 2 - 2 * Lam * Mψ * Mq * ‖hψq_mem.toLp _‖ ≤
      energyFormH1 a 0 0 q
        (W1p.contDiffSMul (fun z ↦ ψ z ^ 2) (hψ.pow 2) hM20 hψ2M hgrad2M q) := by
  let H := DirichletW2p.upperHalfSpace hn
  let g := W1p.contDiffSMul (fun z ↦ ψ z ^ 2) (hψ.pow 2) hM20 hψ2M hgrad2M q
  obtain ⟨hI_main, hmain_ge⟩ := integrable_and_lower_bound_sq_cutoff_main hn ha hK q hψq_mem
  obtain ⟨hI_err, herr_abs⟩ :=
    integrable_and_bound_sq_cutoff_cross hn ha hK hψ hgradM q hq_val hψq_mem
  rw [energyFormH1_zero_zero_eq_setIntegral]
  have hsplit : ∫ y in (H : Set _),
        matrixBilinearForm (a y) (W1p.gradient g y) (W1p.gradient q y) =
      (∫ y in (H : Set _),
        matrixBilinearForm (a y) (ψ y • W1p.gradient q y) (ψ y • W1p.gradient q y)) +
      ∫ y in (H : Set _), (2 * W1p.value q y) *
        matrixBilinearForm (a y) (∇ ψ y) (ψ y • W1p.gradient q y) := by
    rw [← integral_add hI_main hI_err]
    refine integral_congr_ae
      ((W1p.gradient_contDiffSMul_ae (hψ.pow 2) hM20 hψ2M hgrad2M q).mono fun y hgg ↦ ?_)
    dsimp only
    rw [hgg, hgrad_ψ2]
    exact matrixBilinearForm_sq_cutoff_expand (a y) (ψ y) (W1p.value q y) (∇ ψ y)
      (W1p.gradient q y)
  linarith [(abs_le.1 herr_abs).1]

/-- Uniform `L²` bound on `ψ • ∇(D^t_τ w)` for tangential `τ` (`τ₀ = 0`), where `w ∈ W^{1,2}(H)`
satisfies the weak divergence equation against all `φ ∈ W^{1,2}(H)` supported in
`closedBall y₀ (3r)`. -/
private lemma local_neumann_tangential_dq_bound {d : ℕ} (hn : 0 < d)
    {y₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ} {K' : ℝ≥0}
    (ha : UniformlyEllipticOn univ a lam Lam)
    (hK : LipschitzWith K' (fun y ↦ matrixBilinearForm (a y)))
    {f_ext : Lp ℝ 2 (volume.restrict (DirichletW2p.upperHalfSpace hn : Set _))}
    {w : W1p volume (DirichletW2p.upperHalfSpace hn) 2}
    (hw_eq : ∀ φ : W1p volume (DirichletW2p.upperHalfSpace hn) 2,
      (∀ᵐ y ∂volume.restrict (DirichletW2p.upperHalfSpace hn : Set _),
        y ∉ closedBall y₀ (3 * r) → W1p.value φ y = 0) →
      energyFormH1 a 0 0 w φ =
        ∫ y in (DirichletW2p.upperHalfSpace hn : Set _), f_ext y * W1p.value φ y)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ01 : ∀ y, ψ y ∈ Icc (0 : ℝ) 1)
    (hψ_ts : tsupport ψ ⊆ ball y₀ (2 * r)) (hψ_cpt : HasCompactSupport ψ)
    {τ : EuclideanSpace ℝ (Fin d)} (hτ0 : τ ⟨0, hn⟩ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| * ‖τ‖ < r →
      eLpNorm (fun y ↦ ψ y • W1p.gradient
          (W1p.differenceQuotient le_rfl τ t (mapsTo_add_tangential_upperHalfSpace hn hτ0 t) w) y)
        2 (volume.restrict (DirichletW2p.upperHalfSpace hn : Set _)) ≤ ENNReal.ofReal C := by
  let H := DirichletW2p.upperHalfSpace hn
  have hlam : 0 < lam := ha.pos
  have hLam0 : 0 ≤ Lam := ha.upper_nonneg
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hmeas_a : AEStronglyMeasurable a (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) :=
    (continuousOn_of_continuousOn_matrixBilinearForm
      hK.continuous.continuousOn).aestronglyMeasurable H.isOpen.measurableSet
  have hcoeff : MemLp (fun y ↦ energyIntegrand (a y) 0 0) ⊤
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hLam0 hmeas_a
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun y _ ↦ ha.upper_bound (mem_univ y)) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  obtain ⟨Mψ, hMψ0, -, hgradM⟩ :=
    (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ_cpt
  let ψ2 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (ψ y) ^ 2
  have hψ2 : ContDiff ℝ ∞ ψ2 := hψ.pow 2
  have hgrad_ψ2 : ∀ y, ∇ ψ2 y = (2 * ψ y) • ∇ ψ y := fun y ↦ by
    apply ext_inner_right ℝ; intro z
    rw [inner_gradient_left, inner_smul_left, inner_gradient_left]
    have hd : HasFDerivAt ψ2 ((2 * ψ y) • fderiv ℝ ψ y) y := by
      simpa [ψ2, pow_two, two_mul, add_smul] using (hψ.differentiable (by simp) y).hasFDerivAt.pow 2
    rw [hd.fderiv, smul_apply, smul_eq_mul, RCLike.conj_to_real]
  let M2 : ℝ := max 1 (2 * Mψ)
  have hM20 : 0 ≤ M2 := zero_le_one.trans (le_max_left _ _)
  have hψ2M : ∀ y ∈ (H : Set (EuclideanSpace ℝ (Fin d))), |ψ2 y| ≤ M2 := fun y _ ↦ by
    have h01 := hψ01 y
    have hsq : |ψ2 y| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg (ψ y))]; nlinarith [h01.1, h01.2]
    exact hsq.trans (le_max_left _ _)
  have hgrad2M : ∀ y ∈ (H : Set (EuclideanSpace ℝ (Fin d))), ‖∇ ψ2 y‖ ≤ M2 := fun y _ ↦ by
    rw [hgrad_ψ2, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
      abs_of_nonneg (hψ01 y).1]
    have hle : 2 * ψ y * ‖∇ ψ y‖ ≤ 2 * Mψ := by
      calc 2 * ψ y * ‖∇ ψ y‖ ≤ 2 * 1 * Mψ := by
            gcongr
            · exact (hψ01 y).2
            · exact hgradM y
        _ = 2 * Mψ := by ring
    exact hle.trans (le_max_right _ _)
  let Mq : ℝ := 2 * ‖τ‖ * ‖W1p.gradient w‖
  let A_lin : ℝ := 2 * Lam * Mψ * Mq + K' * ‖τ‖ * ‖W1p.gradient w‖ + 2 * ‖τ‖ * ‖f_ext‖
  let B_const : ℝ := (K' * ‖τ‖ * ‖W1p.gradient w‖ + 2 * ‖τ‖ * ‖f_ext‖) * (2 * Mψ * Mq)
  let C_bound : ℝ := Real.sqrt (2 * (A_lin ^ 2 / (2 * lam) + B_const) / lam)
  refine ⟨C_bound, Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  have hmaps_pos := mapsTo_add_tangential_upperHalfSpace hn hτ0 t
  have hmaps_neg := mapsTo_add_tangential_upperHalfSpace hn hτ0 (-t)
  set q : W1p volume H 2 := W1p.differenceQuotient le_rfl τ t hmaps_pos w
  set g : W1p volume H 2 := W1p.contDiffSMul ψ2 hψ2 hM20 hψ2M hgrad2M q
  set φ : W1p volume H 2 := W1p.differenceQuotient le_rfl τ (-t) hmaps_neg g
  have hφ_supp : ∀ᵐ y ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin d))),
      y ∉ closedBall y₀ (3 * r) → W1p.value φ y = 0 := by
    have hmp_neg : MeasurePreserving (· + (-t) • τ)
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d))))
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) := by
      have heq : (H : Set (EuclideanSpace ℝ (Fin d))) =
          (· + (-t) • τ) ⁻¹' (H : Set (EuclideanSpace ℝ (Fin d))) := by
        ext y
        change y ∈ (DirichletW2p.upperHalfSpace hn : Set _) ↔
          y + (-t) • τ ∈ (DirichletW2p.upperHalfSpace hn : Set _)
        rw [DirichletW2p.mem_upperHalfSpace, DirichletW2p.mem_upperHalfSpace]
        simp [hτ0]
      simpa only [← heq] using (measurePreserving_add_right volume ((-t) • τ)).restrict_preimage
        H.isOpen.measurableSet
    filter_upwards [W1p.value_differenceQuotient_ae le_rfl τ (-t) hmaps_neg g,
      W1p.value_contDiffSMul_ae hψ2 hM20 hψ2M hgrad2M q,
      hmp_neg.quasiMeasurePreserving.ae_eq_comp
        (W1p.value_contDiffSMul_ae hψ2 hM20 hψ2M hgrad2M q)] with y h1 h2 h3 hy
    simp only [Function.comp_apply] at h3
    rw [h1, h2, h3]
    have hy1 : y ∉ tsupport ψ := fun h ↦ hy <| by
      have hb := hψ_ts h; rw [mem_ball] at hb; rw [mem_closedBall]; linarith
    have hy2 : y + (-t) • τ ∉ tsupport ψ := fun h ↦ hy <| by
      have hb := hψ_ts h; rw [mem_ball] at hb; rw [mem_closedBall]
      have htri := dist_triangle y (y + (-t) • τ) y₀
      have hstep : dist y (y + (-t) • τ) = |t| * ‖τ‖ := by
        rw [dist_eq_norm, show y - (y + (-t) • τ) = t • τ by simp [neg_smul],
          norm_smul, Real.norm_eq_abs]
      linarith
    have h01 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy1
    have h02 : ψ (y + (-t) • τ) = 0 := image_eq_zero_of_notMem_tsupport hy2
    dsimp only [ψ2]; rw [h01, h02]; simp
  have hsol := hw_eq φ hφ_supp
  have hDQ := abs_energyFormH1_differenceQuotient_add_le
    (mapsTo_add_tangential_upperHalfSpace hn hτ0) hcoeff
    (hK.lipschitzOnWith (s := (H : Set (EuclideanSpace ℝ (Fin d))))) t w g
  have hq_val : ‖W1p.value q‖ ≤ Mq :=
    norm_value_differenceQuotient_upperHalfSpace_le hn hτ0 t hmaps_pos w
  have hφ_bound : |energyFormH1 a 0 0 w φ| ≤ 2 * ‖τ‖ * ‖f_ext‖ * ‖W1p.gradient g‖ := by
    rw [hsol, show ∫ y in (H : Set (EuclideanSpace ℝ (Fin d))), f_ext y * W1p.value φ y =
        ⟪f_ext, W1p.value φ⟫_ℝ by
      rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)]
    have hφv := norm_value_differenceQuotient_upperHalfSpace_le hn hτ0 (-t) hmaps_neg g
    calc |⟪f_ext, W1p.value φ⟫_ℝ| ≤ ‖f_ext‖ * ‖W1p.value φ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖f_ext‖ * (2 * ‖τ‖ * ‖W1p.gradient g‖) := by gcongr
      _ = 2 * ‖τ‖ * ‖f_ext‖ * ‖W1p.gradient g‖ := by ring
  have hψq_mem : MemLp (fun y ↦ ψ y • W1p.gradient q y) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_top_of_bound hψ.continuous.aestronglyMeasurable 1 (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ01 y).1]; exact (hψ01 y).2)).smul (Lp.memLp _)
  have hg_grad := norm_gradient_sq_cutoff_le hn hψ hψ01 hMψ0 hgradM hM20 hψ2M hgrad2M hgrad_ψ2
    q hq_val hψq_mem
  have hlow := energyFormH1_lower_bound_sq_cutoff_energy hn ha hK hψ hgradM hM20 hψ2M
    hgrad2M hgrad_ψ2 q hq_val hψq_mem
  set X : ℝ := ‖hψq_mem.toLp _‖
  have hquad : lam * X ^ 2 ≤ A_lin * X + B_const := by
    have h1 := (abs_le.1 hDQ).2
    have h2 := (abs_le.1 hφ_bound).1
    have h3 : (K' * ‖τ‖ * ‖W1p.gradient w‖ + 2 * ‖τ‖ * ‖f_ext‖) * ‖W1p.gradient g‖ ≤
        (K' * ‖τ‖ * ‖W1p.gradient w‖ + 2 * ‖τ‖ * ‖f_ext‖) * (X + 2 * Mψ * Mq) :=
      mul_le_mul_of_nonneg_left hg_grad (by positivity)
    have hA_exp : A_lin * X + B_const = 2 * Lam * Mψ * Mq * X +
        (K' * ‖τ‖ * ‖W1p.gradient w‖ + 2 * ‖τ‖ * ‖f_ext‖) * (X + 2 * Mψ * Mq) := by
      dsimp only [A_lin, B_const]; ring
    linarith
  have hsq_absorb : A_lin * X ≤ (lam / 2) * X ^ 2 + A_lin ^ 2 / (2 * lam) := by
    have h0 : 0 ≤ (lam * X - A_lin) ^ 2 := sq_nonneg _
    have hdiv : A_lin ^ 2 / (2 * lam) * (2 * lam) = A_lin ^ 2 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  rw [← eLpNorm_congr_ae hψq_mem.coeFn_toLp, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    ← Lp.norm_def]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  rw [le_div_iff₀ hlam]; linarith

private lemma ae_inv_mul_sub_inner_gradient_eq_cutoff_dq {d : ℕ} (hn : 0 < d)
    {y₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} {z τ : EuclideanSpace ℝ (Fin d)}
    (hτ0 : τ ⟨0, hn⟩ = 0)
    {w : W1p volume (DirichletW2p.upperHalfSpace hn) 2}
    {U_flat : W1p volume (⟨ball y₀ r, isOpen_ball⟩ ⊓ DirichletW2p.upperHalfSpace hn) 2}
    (hw_grad_W₀ : (W1p.gradient U_flat : _ → _) =ᵐ[volume.restrict
        ((⟨ball y₀ r, isOpen_ball⟩ ⊓ DirichletW2p.upperHalfSpace hn : Opens _) : Set _)]
      W1p.gradient w)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_one : ∀ y ∈ closedBall y₀ r, ψ y = 1)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ ((⟨ball y₀ r, isOpen_ball⟩ ⊓ DirichletW2p.upperHalfSpace hn : Opens _) : Set _))
    (hSc : IsCompact S) {t : ℝ}
    (hmaps_S : MapsTo (· + t • τ) S
      ((⟨ball y₀ r, isOpen_ball⟩ ⊓ DirichletW2p.upperHalfSpace hn : Opens _) : Set _)) :
    (fun y ↦ t⁻¹ * (⟪W1p.gradient U_flat (y + t • τ), z⟫_ℝ -
        ⟪W1p.gradient U_flat y, z⟫_ℝ)) =ᵐ[volume.restrict S]
      fun y ↦ ⟪ψ y • W1p.gradient
        (W1p.differenceQuotient le_rfl τ t (mapsTo_add_tangential_upperHalfSpace hn hτ0 t) w) y,
        z⟫_ℝ := by
  let H := DirichletW2p.upperHalfSpace hn
  let W₀ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball y₀ r, isOpen_ball⟩ ⊓ H
  have hW₀_H : (W₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (H : Set _) := inf_le_right
  have hqmp_S : QuasiMeasurePreserving (· + t • τ) (volume.restrict S)
      (volume.restrict (W₀ : Set _)) := by
    have hmpW := (measurePreserving_add_right volume (t • τ)).restrict_preimage
      W₀.isOpen.measurableSet
    have hsub : S ⊆ (· + t • τ) ⁻¹' (W₀ : Set _) := fun y hy ↦ hmaps_S hy
    exact hmpW.quasiMeasurePreserving.mono_left
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub le_rfl))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hS hw_grad_W₀,
    hqmp_S.ae_eq_comp hw_grad_W₀,
    ae_restrict_of_ae_restrict_of_subset (hS.trans hW₀_H)
      (W1p.gradient_differenceQuotient_ae le_rfl τ t
        (mapsTo_add_tangential_upperHalfSpace hn hτ0 t) w),
    ae_restrict_mem hSc.measurableSet] with y hy1 hy2 hy3 hyS
  simp only [Function.comp_apply] at hy2
  rw [hy1, hy2, hy3, hψ_one y (ball_subset_closedBall (hS hyS).1), one_smul, inner_smul_left,
    inner_sub_left]
  simp [mul_sub]

private lemma eLpNorm_inner_cutoff_vec_le {d : ℕ}
    {S H : Set (EuclideanSpace ℝ (Fin d))} (hSH : S ⊆ H)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    (v : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict H))
    (z : EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (hC : eLpNorm (fun y ↦ ψ y • v y) 2 (volume.restrict H) ≤ ENNReal.ofReal C) :
    eLpNorm (fun y ↦ ⟪ψ y • v y, z⟫_ℝ) 2 (volume.restrict S) ≤ ENNReal.ofReal (‖z‖ * C) := by
  have hmeas_v : AEStronglyMeasurable (fun y ↦ ψ y • v y) (volume.restrict S) :=
    (hψ_cont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)).mono_measure
      (Measure.restrict_mono hSH le_rfl)
  have hmeas : AEStronglyMeasurable (fun y ↦ ⟪ψ y • v y, z⟫_ℝ) (volume.restrict S) :=
    hmeas_v.inner_const
  calc eLpNorm (fun y ↦ ⟪ψ y • v y, z⟫_ℝ) 2 (volume.restrict S)
      ≤ eLpNorm (‖z‖ • fun y ↦ ‖ψ y • v y‖) 2 (volume.restrict S) :=
        eLpNorm_mono_ae hmeas (.of_forall fun y ↦ by
          rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
          exact abs_real_inner_le_norm _ z)
    _ = ‖z‖ₑ * eLpNorm (fun y ↦ ψ y • v y) 2 (volume.restrict S) := by
        rw [eLpNorm_const_smul, eNorm_norm, eLpNorm_norm _ hmeas_v]
    _ ≤ ‖z‖ₑ * eLpNorm (fun y ↦ ψ y • v y) 2 (volume.restrict H) :=
        mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono hSH le_rfl)) _
    _ ≤ ‖z‖ₑ * ENNReal.ofReal C := by gcongr
    _ = ENNReal.ofReal (‖z‖ * C) := by rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg z)]

/-- Weak tangential directional derivatives of `∇ U_flat` on `W₀ = ball y₀ r ∩ upperHalfSpace`
from uniform localized tangential difference-quotient bounds. -/
private lemma exists_tangential_weakLineDeriv_on_ball_halfSpace {d : ℕ} (hn : 0 < d)
    {y₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {a' : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ} {K' : ℝ≥0}
    (ha'_ell : UniformlyEllipticOn univ a' lam Lam)
    (hK'_lip : LipschitzWith K' (fun y ↦ matrixBilinearForm (a' y)))
    {f_ext : Lp ℝ 2 (volume.restrict (DirichletW2p.upperHalfSpace hn : Set _))}
    {w : W1p volume (DirichletW2p.upperHalfSpace hn) 2}
    (hw_eq : ∀ φ : W1p volume (DirichletW2p.upperHalfSpace hn) 2,
      (∀ᵐ y ∂volume.restrict (DirichletW2p.upperHalfSpace hn : Set _),
        y ∉ closedBall y₀ (3 * r) → W1p.value φ y = 0) →
      energyFormH1 a' 0 0 w φ =
        ∫ y in (DirichletW2p.upperHalfSpace hn : Set _), f_ext y * W1p.value φ y)
    {U_flat : W1p volume (⟨ball y₀ r, isOpen_ball⟩ ⊓ DirichletW2p.upperHalfSpace hn) 2}
    (hw_grad_W₀ : (W1p.gradient U_flat : _ → _) =ᵐ[volume.restrict
        ((⟨ball y₀ r, isOpen_ball⟩ ⊓ DirichletW2p.upperHalfSpace hn : Opens _) : Set _)]
      W1p.gradient w) :
    ∀ (z τ : EuclideanSpace ℝ (Fin d)), ⟪τ, EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hn⟩⟫_ℝ = 0 →
      ∃ G : Lp ℝ 2 (volume.restrict
          ((⟨ball y₀ r, isOpen_ball⟩ ⊓ DirichletW2p.upperHalfSpace hn : Opens _) : Set _)),
        HasWeakLineDerivOn volume (⟨ball y₀ r, isOpen_ball⟩ ⊓ DirichletW2p.upperHalfSpace hn)
          (fun y ↦ ⟪W1p.gradient U_flat y, z⟫_ℝ) G τ := by
  let H := DirichletW2p.upperHalfSpace hn
  let W₀ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball y₀ r, isOpen_ball⟩ ⊓ H
  have hW₀_H : (W₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (H : Set _) := inf_le_right
  obtain ⟨ψ, hψ_cd, hψ_rng, hψ1_nhds, hψ_cpt, hψ_ts⟩ :=
    (isCompact_closedBall y₀ r).exists_contDiff_cutoff (isOpen_ball (x := y₀) (ε := 2 * r))
      (closedBall_subset_ball (by linarith))
  have hψ01 : ∀ y, ψ y ∈ Icc (0 : ℝ) 1 := fun y ↦ hψ_rng (mem_range_self y)
  have hψ_one : ∀ y ∈ closedBall y₀ r, ψ y = 1 := fun y hy ↦ interior_subset (hψ1_nhds hy)
  intro z τ hτ_in
  have hτ0 : τ ⟨0, hn⟩ = 0 := by simpa only [EuclideanSpace.inner_basisFun_real] using hτ_in
  obtain ⟨C, hC0, hC⟩ := local_neumann_tangential_dq_bound hn hr ha'_ell hK'_lip hw_eq
    hψ_cd hψ01 hψ_ts hψ_cpt hτ0
  have hloc : LocallyIntegrableOn (fun y ↦ ⟪W1p.gradient U_flat y, z⟫_ℝ) (W₀ : Set _) volume :=
    ((W1p.hasWeakFDerivOn U_flat).hasWeakLineDerivOn z).locallyIntegrableOn_deriv
  refine ⟨_, (exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
    hloc τ (mul_nonneg (norm_nonneg z) hC0) fun S hS hSc ↦ ?_).choose_spec.2⟩
  obtain ⟨δ, hδ, hδW⟩ := hSc.exists_cthickening_subset_open W₀.isOpen hS
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| * ‖τ‖ < min r δ :=
    nhdsWithin_le_nhds ((continuous_abs.mul continuous_const).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by simp [lt_min hr hδ])))
  refine hsmall.frequently.mono fun t ht ↦ ?_
  have htr : |t| * ‖τ‖ < r := lt_of_lt_of_le ht (min_le_left _ _)
  have htδ : |t| * ‖τ‖ < δ := lt_of_lt_of_le ht (min_le_right _ _)
  have hmaps_S : MapsTo (· + t • τ) S (W₀ : Set _) := fun y hy ↦ hδW <|
    Metric.mem_cthickening_of_dist_le _ y δ _ hy <| by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; exact htδ.le
  rw [eLpNorm_congr_ae (ae_inv_mul_sub_inner_gradient_eq_cutoff_dq hn hτ0 hw_grad_W₀ hψ_one hS hSc
    hmaps_S)]
  exact eLpNorm_inner_cutoff_vec_le (hS.trans hW₀_H) hψ_cd.continuous
    (W1p.gradient (W1p.differenceQuotient le_rfl τ t
      (mapsTo_add_tangential_upperHalfSpace hn hτ0 t) w)) z (hC t htr)

/-- Local `W^{2,2}` regularity in flattened chart coordinates on
`ball (ch.Φ x₀) r ∩ upperHalfSpace`. -/
private lemma exists_flat_w22_of_chart_eq {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (ch : DirichletW2p.C11Chart hn Ω x₀) (v₁ : W1p volume ch.flatSlice 2)
    (f_flat : Lp ℝ 2 (volume.restrict (ch.flatSlice : Set (EuclideanSpace ℝ (Fin d)))))
    (hchart_eq : ∀ (K : Set (EuclideanSpace ℝ (Fin d))), IsCompact K → K ⊆ (ch.V : Set _) →
      ∀ φ : W1p volume ch.flatSlice 2,
        (∀ᵐ y ∂volume.restrict (ch.flatSlice : Set _), y ∉ K → W1p.value φ y = 0) →
        energyFormH1 (neumannChartMatrix ch) 0 0 v₁ φ =
          ∫ y in (ch.flatSlice : Set _), f_flat y * W1p.value φ y) :
    ∃ (r : ℝ) (_ : 0 < r) (hsub : (⟨ball (ch.Φ x₀) r, isOpen_ball⟩ ⊓
        DirichletW2p.upperHalfSpace hn : Opens _) ≤ ch.flatSlice)
      (V_w22 : Wkp volume (⟨ball (ch.Φ x₀) r, isOpen_ball⟩ ⊓
        DirichletW2p.upperHalfSpace hn) 2 2),
      Wkp.firstOrder 1 V_w22 = W1p.restrictL hsub v₁ := by
  let H := DirichletW2p.upperHalfSpace hn
  set y₀ := ch.Φ x₀
  obtain ⟨R₀, hR₀, hBR₀⟩ := Metric.isOpen_iff.mp ch.V.isOpen y₀ (ch.mapsTo_Φ ch.mem_U)
  let r : ℝ := R₀ / 5
  have hr : 0 < r := by positivity
  have h4r : closedBall y₀ (4 * r) ⊆ (ch.V : Set _) :=
    (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hBR₀
  have h3r : closedBall y₀ (3 * r) ⊆ (ch.V : Set _) :=
    (closedBall_subset_closedBall (by linarith)).trans h4r
  obtain ⟨M_det, hMpos, -, ha_ell⟩ := neumannChartMatrix_uniformlyEllipticOn ch
  obtain ⟨a', K', U_a, h3r_Ua, -, ha'_ell, hK'_lip, ha'_eq⟩ :=
    ha_ell.exists_lipschitzWith_eqOn (neumannChartMatrix_locallyLipschitzOn ch)
      (isCompact_closedBall y₀ (3 * r)) h3r
  obtain ⟨η, hη_cd, -, hη1_nhds, hη_cpt, hη_ts⟩ :=
    (isCompact_closedBall y₀ (3 * r)).exists_contDiff_cutoff (isOpen_ball (x := y₀) (ε := 4 * r))
      (closedBall_subset_ball (by linarith))
  obtain ⟨Mη, hMη0, hηM, hgradηM⟩ :=
    (hη_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hη_cpt
  let v_cut : W1p volume ch.flatSlice 2 :=
    W1p.contDiffSMul η hη_cd hMη0 (fun y _ ↦ hηM y) (fun y _ ↦ hgradηM y) v₁
  have hv_cut_supp : ∀ᵐ y ∂volume.restrict (ch.flatSlice : Set _),
      y ∉ tsupport η → W1p.value v_cut y = 0 := by
    filter_upwards [W1p.value_contDiffSMul_ae hη_cd hMη0 (fun y _ ↦ hηM y) (fun y _ ↦ hgradηM y) v₁]
      with y hy hnot
    rw [hy, image_eq_zero_of_notMem_tsupport hnot, zero_smul]
  have hη_H : (H : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport η ⊆ (ch.flatSlice : Set _) :=
    fun y hy ↦ ⟨hy.1, h4r (ball_subset_closedBall (hη_ts hy.2))⟩
  obtain ⟨w, -, hw_grad⟩ :=
    exists_w1p_extendByZero_of_isClosed (isClosed_tsupport η) hη_H v_cut hv_cut_supp
  have hf_ext_mem : MemLp ((ch.flatSlice : Set _).indicator (f_flat : _ → ℝ)) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((memLp_indicator_iff_restrict ch.flatSlice.isOpen.measurableSet.nullMeasurableSet).2
      (Lp.memLp f_flat)).restrict _
  let f_ext : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) := hf_ext_mem.toLp _
  have hη_one : ∀ y ∈ closedBall y₀ (3 * r), η y = 1 ∧ ∇ η y = 0 := fun y hy ↦ by
    have hev : η =ᶠ[nhds y] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp (hη1_nhds hy)) fun z hz ↦ hz
    exact ⟨hev.eq_of_nhds, hev.gradient_eq.trans (gradient_fun_const y 1)⟩
  have hflat_le_H : (ch.flatSlice : Set (EuclideanSpace ℝ (Fin d))) ⊆ (H : Set _) := inf_le_left
  have hw_eq : ∀ φ : W1p volume H 2,
      (∀ᵐ y ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin d))),
        y ∉ closedBall y₀ (3 * r) → W1p.value φ y = 0) →
      energyFormH1 a' 0 0 w φ =
        ∫ y in (H : Set (EuclideanSpace ℝ (Fin d))), f_ext y * W1p.value φ y := by
    intro φ hφ_supp
    let φ_sl : W1p volume ch.flatSlice 2 := W1p.restrictL (inf_le_left : ch.flatSlice ≤ H) φ
    have hφ_sl_supp : ∀ᵐ y ∂volume.restrict (ch.flatSlice : Set _),
        y ∉ closedBall y₀ (3 * r) → W1p.value φ_sl y = 0 := by
      have hvr := W1p.value_restrictL_ae (inf_le_left : ch.flatSlice ≤ H) φ
      have hsub := ae_restrict_of_ae_restrict_of_subset hflat_le_H hφ_supp
      filter_upwards [hvr, hsub] with y h1 h2 hy
      change W1p.value φ_sl y = W1p.value φ y at h1
      rw [h1]; exact h2 hy
    have hgrad_φ_zero :=
      W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed isClosed_closedBall hφ_supp
    have hL : energyFormH1 a' 0 0 w φ = energyFormH1 (neumannChartMatrix ch) 0 0 v₁ φ_sl := by
      rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
      have hind : ∫ y in (H : Set (EuclideanSpace ℝ (Fin d))),
            (ch.flatSlice : Set _).indicator
              (fun y ↦ matrixBilinearForm (neumannChartMatrix ch y)
                (W1p.gradient φ_sl y) (W1p.gradient v₁ y)) y =
          ∫ y in (ch.flatSlice : Set _),
            matrixBilinearForm (neumannChartMatrix ch y)
              (W1p.gradient φ_sl y) (W1p.gradient v₁ y) := by
        rw [setIntegral_indicator ch.flatSlice.isOpen.measurableSet, inter_eq_right.mpr hflat_le_H]
      rw [← hind]
      refine integral_congr_ae ?_
      have hgc := (ae_restrict_iff' ch.flatSlice.isOpen.measurableSet).1
        (W1p.gradient_contDiffSMul_ae hη_cd hMη0 (fun y _ ↦ hηM y) (fun y _ ↦ hgradηM y) v₁)
      have hgr := (ae_restrict_iff' ch.flatSlice.isOpen.measurableSet).1
        (W1p.gradient_restrictL_ae (inf_le_left : ch.flatSlice ≤ H) φ)
      filter_upwards [hw_grad, hgrad_φ_zero, ae_restrict_of_ae hgc, ae_restrict_of_ae hgr,
        ae_restrict_mem H.isOpen.measurableSet] with y hwg hφ0 hgc_y hgr_y hyH
      have hgr_sl : y ∈ (ch.flatSlice : Set _) → W1p.gradient φ_sl y = W1p.gradient φ y := hgr_y
      by_cases hy3 : y ∈ closedBall y₀ (3 * r)
      · have hy_sl : y ∈ (ch.flatSlice : Set _) := ⟨hyH, h3r hy3⟩
        rw [indicator_of_mem hy_sl, hwg, indicator_of_mem hy_sl, hgc_y hy_sl, hgr_sl hy_sl,
          (hη_one y hy3).1, (hη_one y hy3).2, one_smul, smul_zero, add_zero, ha'_eq (h3r_Ua hy3)]
      · rw [hφ0 hy3, map_zero, zero_apply]
        by_cases hy_sl : y ∈ (ch.flatSlice : Set _)
        · rw [indicator_of_mem hy_sl, hgr_sl hy_sl, hφ0 hy3, map_zero, zero_apply]
        · rw [indicator_of_notMem hy_sl]
    have hR : ∫ y in (H : Set (EuclideanSpace ℝ (Fin d))), f_ext y * W1p.value φ y =
        ∫ y in (ch.flatSlice : Set _), f_flat y * W1p.value φ_sl y := by
      have hind : ∫ y in (H : Set (EuclideanSpace ℝ (Fin d))),
            (ch.flatSlice : Set _).indicator (fun y ↦ f_flat y * W1p.value φ_sl y) y =
          ∫ y in (ch.flatSlice : Set _), f_flat y * W1p.value φ_sl y := by
        rw [setIntegral_indicator ch.flatSlice.isOpen.measurableSet, inter_eq_right.mpr hflat_le_H]
      rw [← hind]
      refine integral_congr_ae ?_
      have hvr := (ae_restrict_iff' ch.flatSlice.isOpen.measurableSet).1
        (W1p.value_restrictL_ae (inf_le_left : ch.flatSlice ≤ H) φ)
      filter_upwards [hf_ext_mem.coeFn_toLp, ae_restrict_of_ae hvr] with y hfe hvr_y
      have hvr_sl : y ∈ (ch.flatSlice : Set _) → W1p.value φ_sl y = W1p.value φ y := hvr_y
      rw [hfe]
      by_cases hy_sl : y ∈ (ch.flatSlice : Set _)
      · rw [indicator_of_mem hy_sl, indicator_of_mem hy_sl, hvr_sl hy_sl]
      · rw [indicator_of_notMem hy_sl, indicator_of_notMem hy_sl, zero_mul]
    rw [hL, hR,
      hchart_eq (closedBall y₀ (3 * r)) (isCompact_closedBall y₀ (3 * r)) h3r φ_sl hφ_sl_supp]
  let W₀ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball y₀ r, isOpen_ball⟩ ⊓ H
  have hW₀_sl : W₀ ≤ ch.flatSlice := fun y hy ↦
    ⟨hy.2, h3r (ball_subset_closedBall (ball_subset_ball (by linarith : r ≤ 3 * r) hy.1))⟩
  have hW₀_sl_set : (W₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (ch.flatSlice : Set _) := hW₀_sl
  have hW₀_H : (W₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (H : Set _) := inf_le_right
  have hW₀_Ua : (W₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (U_a : Set _) := fun y hy ↦
    h3r_Ua (ball_subset_closedBall (ball_subset_ball (by linarith : r ≤ 3 * r) hy.1))
  let U_flat : W1p volume W₀ 2 := W1p.restrictL hW₀_sl v₁
  have hw_grad_W₀ :
      (W1p.gradient U_flat : _ → _) =ᵐ[volume.restrict (W₀ : Set _)] W1p.gradient w := by
    filter_upwards [W1p.gradient_restrictL_ae hW₀_sl v₁,
      ae_restrict_of_ae_restrict_of_subset hW₀_H hw_grad,
      ae_restrict_of_ae_restrict_of_subset hW₀_sl_set
        (W1p.gradient_contDiffSMul_ae hη_cd hMη0 (fun y _ ↦ hηM y) (fun y _ ↦ hgradηM y) v₁),
      ae_restrict_mem W₀.isOpen.measurableSet] with y h1 h2 h3 hy
    have hy3 : y ∈ closedBall y₀ (3 * r) :=
      ball_subset_closedBall (ball_subset_ball (by linarith : r ≤ 3 * r) hy.1)
    rw [h1, h2, indicator_of_mem (hW₀_sl hy), h3, (hη_one y hy3).1, (hη_one y hy3).2,
      one_smul, smul_zero, add_zero]
  have htan := exists_tangential_weakLineDeriv_on_ball_halfSpace hn hr ha'_ell hK'_lip hw_eq
    hw_grad_W₀
  have hf_W₀_mem : MemLp (f_flat : _ → ℝ) 2 (volume.restrict (W₀ : Set _)) :=
    (Lp.memLp f_flat).mono_measure (Measure.restrict_mono hW₀_sl_set le_rfl)
  let f_W₀ : Lp ℝ 2 (volume.restrict (W₀ : Set _)) := hf_W₀_mem.toLp (f_flat : _ → ℝ)
  have hU_int : ∀ φ : 𝓓(W₀, ℝ),
      energyFormH1 a' 0 0 U_flat (W1p.ofTestFunctionₗ volume W₀ 2 φ) =
        ∫ y in (W₀ : Set _), f_W₀ y * φ y := by
    intro φ
    let φ_sl : 𝓓(ch.flatSlice, ℝ) := TestFunction.monoCLM ℝ (Ω₂ := ch.flatSlice) φ
    have hcoe : (φ_sl : _ → ℝ) = (φ : _ → ℝ) := by
      ext y; simp [φ_sl, TestFunction.monoCLM_apply, hW₀_sl]
    have hφ_sl_supp : ∀ᵐ y ∂volume.restrict (ch.flatSlice : Set _),
        y ∉ tsupport (φ : _ → ℝ) →
          W1p.value (W1p.ofTestFunctionₗ volume ch.flatSlice 2 φ_sl) y = 0 := by
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ_sl] with y hy hnot
      rw [W1p.value_ofTestFunctionₗ, hy, hcoe, image_eq_zero_of_notMem_tsupport hnot]
    have h_sl := hchart_eq (tsupport (φ : _ → ℝ)) φ.hasCompactSupport
      (φ.tsupport_subset.trans fun y hy ↦ (hW₀_sl hy).2)
      (W1p.ofTestFunctionₗ volume ch.flatSlice 2 φ_sl) hφ_sl_supp
    have hL : energyFormH1 a' 0 0 U_flat (W1p.ofTestFunctionₗ volume W₀ 2 φ) =
        energyFormH1 (neumannChartMatrix ch) 0 0 v₁
          (W1p.ofTestFunctionₗ volume ch.flatSlice 2 φ_sl) := by
      rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
      have hind : ∫ y in (ch.flatSlice : Set _), (W₀ : Set _).indicator
            (fun y ↦ matrixBilinearForm (a' y)
              (W1p.gradient (W1p.ofTestFunctionₗ volume W₀ 2 φ) y) (W1p.gradient U_flat y)) y =
          ∫ y in (W₀ : Set _), matrixBilinearForm (a' y)
            (W1p.gradient (W1p.ofTestFunctionₗ volume W₀ 2 φ) y) (W1p.gradient U_flat y) := by
        rw [setIntegral_indicator W₀.isOpen.measurableSet, inter_eq_right.mpr hW₀_sl_set]
      rw [← hind]
      refine integral_congr_ae ?_
      have hgv := (ae_restrict_iff' W₀.isOpen.measurableSet).1 (W1p.gradient_restrictL_ae hW₀_sl v₁)
      have hgφ := (ae_restrict_iff' W₀.isOpen.measurableSet).1
        (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ_sl,
        ae_restrict_of_ae hgv, ae_restrict_of_ae hgφ] with y h1 h2 h3
      by_cases hy : y ∈ (W₀ : Set _)
      · rw [indicator_of_mem hy, W1p.gradient_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ,
          h1, h3 hy, h2 hy, hcoe, ha'_eq (hW₀_Ua hy)]
      · rw [indicator_of_notMem hy, W1p.gradient_ofTestFunctionₗ, h1, hcoe,
          gradient_of_notMem_tsupport (fun h ↦ hy (φ.tsupport_subset h)), map_zero, zero_apply]
    have hR : ∫ y in (ch.flatSlice : Set _),
          f_flat y * W1p.value (W1p.ofTestFunctionₗ volume ch.flatSlice 2 φ_sl) y =
        ∫ y in (W₀ : Set _), f_W₀ y * φ y := by
      have hind : ∫ y in (ch.flatSlice : Set _),
            (W₀ : Set _).indicator (fun y ↦ f_W₀ y * φ y) y =
          ∫ y in (W₀ : Set _), f_W₀ y * φ y := by
        rw [setIntegral_indicator W₀.isOpen.measurableSet, inter_eq_right.mpr hW₀_sl_set]
      rw [← hind]
      refine integral_congr_ae ?_
      have hfw := (ae_restrict_iff' W₀.isOpen.measurableSet).1 hf_W₀_mem.coeFn_toLp
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ_sl, ae_restrict_of_ae hfw]
        with y h1 h2
      rw [W1p.value_ofTestFunctionₗ, h1, hcoe]
      by_cases hy : y ∈ (W₀ : Set _)
      · rw [indicator_of_mem hy, h2 hy]
      · rw [indicator_of_notMem hy,
          image_eq_zero_of_notMem_tsupport (fun h ↦ hy (φ.tsupport_subset h)), mul_zero]
    rw [hL, h_sl, hR]
  have he₀_ne : EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hn⟩ ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩
    simp [EuclideanSpace.basisFun_apply] at this
  obtain ⟨V_w22, hV_w22⟩ := TauCeti.exists_lowerOrder_eq_of_tangential_derivs he₀_ne
    (ha'_ell.mono_set (subset_univ _)) (hK'_lip.lipschitzOnWith (s := (W₀ : Set _))) hU_int htan
  exact ⟨r, hr, hW₀_sl, V_w22, by rw [Wkp.firstOrder_one, hV_w22]⟩

/-- Pull back a `W^{2,2}` function on `ball (ch.Φ x₀) r ∩ upperHalfSpace` along `ch.Φ` to
`Ω ∩ (ch.U ∩ ch.Φ⁻¹(ball (ch.Φ x₀) r))` and identify its first-order part with `u₁`. -/
private lemma pullback_flat_w22_to_domain {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (ch : DirichletW2p.C11Chart hn Ω x₀) (u₁ : W1p volume Ω 2)
    (v₁ : W1p volume ch.flatSlice 2)
    (hv1_val : (W1p.value v₁ : _ → ℝ) =ᵐ[volume.restrict (ch.flatSlice : Set _)]
      fun y ↦ W1p.value u₁ (ch.Ψ y))
    (r : ℝ) (hr : 0 < r)
    (hW₀_sl : (⟨ball (ch.Φ x₀) r, isOpen_ball⟩ ⊓ DirichletW2p.upperHalfSpace hn : Opens _) ≤
      ch.flatSlice)
    (V_w22 : Wkp volume (⟨ball (ch.Φ x₀) r, isOpen_ball⟩ ⊓ DirichletW2p.upperHalfSpace hn) 2 2)
    (hV_fo : Wkp.firstOrder 1 V_w22 = W1p.restrictL hW₀_sl v₁) :
    ∃ (W : Opens (EuclideanSpace ℝ (Fin d))) (w : Wkp volume (Ω ⊓ W) 2 2),
      x₀ ∈ (W : Set (EuclideanSpace ℝ (Fin d))) ∧
      Wkp.firstOrder 1 w = W1p.restrictL inf_le_left u₁ := by
  let W₀ : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨ball (ch.Φ x₀) r, isOpen_ball⟩ ⊓ DirichletW2p.upperHalfSpace hn
  let W : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨(ch.U : Set _) ∩ ch.Φ ⁻¹' ball (ch.Φ x₀) r,
      ch.contDiffOn_Φ.continuousOn.isOpen_inter_preimage ch.U.isOpen isOpen_ball⟩
  have hx₀W : x₀ ∈ (W : Set (EuclideanSpace ℝ (Fin d))) :=
    ⟨ch.mem_U, by change ch.Φ x₀ ∈ ball (ch.Φ x₀) r; exact mem_ball_self hr⟩
  have hmaps_W : MapsTo ch.Φ (Ω ⊓ W) W₀ := fun x hx ↦
    ⟨hx.2.2, (DirichletW2p.mem_upperHalfSpace hn _).2 ((ch.mem_iff x hx.2.1).1 hx.1)⟩
  have hΩW_U : (Ω ⊓ W : Opens _) ≤ ch.U := fun _ hx ↦ hx.2.1
  obtain ⟨w_dom, hw_fo, -, -, -, -⟩ := DirichletW2p.exists_wkp2_comp_c11 (mu := volume)
    (p := 2) (by norm_num) ENNReal.ofNat_ne_top
    (ch.contDiffOn_Φ.mono hΩW_U) (ch.injOn_Φ.mono hΩW_U) hmaps_W
    ch.L_pos.le (fun x hx ↦ ch.norm_fderiv_Φ_le x hx.2.1) ch.c_pos
    (fun x hx ↦ ch.le_abs_det_Φ x hx.2.1) (ch.lipschitz_fderiv_Φ.mono hΩW_U) V_w22
  refine ⟨W, w_dom, hx₀W, ?_⟩
  rw [hw_fo, hV_fo]
  refine W1p.ext_value (Lp.ext ?_)
  have hΦW_diff : DifferentiableOn ℝ ch.Φ (Ω ⊓ W) :=
    (ch.contDiffOn_Φ.mono hΩW_U).differentiableOn one_ne_zero
  have hΦW_inj : InjOn ch.Φ (Ω ⊓ W) := ch.injOn_Φ.mono hΩW_U
  have hmapΦW := map_restrict_le_smul_restrict_of_differentiableOn volume (Ω ⊓ W).isOpen
    hΦW_diff hΦW_inj hmaps_W ch.c_pos (fun x hx ↦ ch.le_abs_det_Φ x hx.2.1)
  have haeΦW : ∀ {P : EuclideanSpace ℝ (Fin d) → Prop},
      (∀ᵐ y ∂volume.restrict (W₀ : Set _), P y) →
        ∀ᵐ x ∂volume.restrict ((Ω ⊓ W : Opens _) : Set _), P (ch.Φ x) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous
      (hΦW_diff.continuousOn.aemeasurable (Ω ⊓ W).isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmapΦW) hP
  filter_upwards [W1p.value_compL_ae ch.Φ ENNReal.ofNat_ne_top hΦW_diff hΦW_inj hmaps_W
      (fun x (hx : x ∈ ((Ω ⊓ W : Opens _) : Set _)) ↦ ch.norm_fderiv_Φ_le x (hΩW_U hx)) ch.c_pos
      (fun x (hx : x ∈ ((Ω ⊓ W : Opens _) : Set _)) ↦ ch.le_abs_det_Φ x (hΩW_U hx))
      (W1p.restrictL hW₀_sl v₁),
    haeΦW (W1p.value_restrictL_ae hW₀_sl v₁),
    haeΦW (ae_restrict_of_ae_restrict_of_subset hW₀_sl hv1_val),
    W1p.value_restrictL_ae (inf_le_left : Ω ⊓ W ≤ Ω) u₁,
    ae_restrict_mem (Ω ⊓ W).isOpen.measurableSet] with x h1 h2 h3 h4 hx
  rw [h1, h2, h3, ch.psi_phi (hΩW_U hx), h4]

/-- **Local boundary chart `H²` regularity for the weak Neumann resolvent.**
For every boundary point `x₀ ∈ frontier Ω` of a `C^{1,1}` domain `Ω ⊆ ℝᵈ` (`d ≥ 1`), `λ > 0`,
and `f ∈ L²(Ω)`, there exist an open neighborhood `W` of `x₀` and `w ∈ W^{2,2}(Ω ∩ W)` whose
first-order part equals the restriction of `neumannResolventW1p Ω hlam f` to `Ω ∩ W`. -/
theorem exists_w22_chart_neumannResolventW1p {d : ℕ} (hn : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (W : Opens (EuclideanSpace ℝ (Fin d))) (w : Wkp volume (Ω ⊓ W) 2 2),
      x₀ ∈ (W : Set (EuclideanSpace ℝ (Fin d))) ∧
      Wkp.firstOrder 1 w = W1p.restrictL inf_le_left (neumannResolventW1p Ω hlam f) := by
  classical
  obtain ⟨ch⟩ := DirichletW2p.exists_c11Chart hn hΩ hx₀
  let u₁ := neumannResolventW1p Ω hlam f
  have hΨ_diff : DifferentiableOn ℝ ch.Ψ ch.flatSlice :=
    (ch.contDiffOn_Ψ.mono inf_le_right).differentiableOn one_ne_zero
  have hΨ_inj : InjOn ch.Ψ ch.flatSlice := ch.injOn_Ψ.mono inf_le_right
  let v₁ : W1p volume ch.flatSlice 2 :=
    W1p.compL ch.Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice
      (fun y hy ↦ ch.norm_fderiv_Ψ_le y hy.2) ch.c_pos (fun y hy ↦ ch.le_abs_det_Ψ y hy.2)
      (W1p.restrictL (inf_le_left : ch.domainSlice ≤ Ω) u₁)
  have hv1_val : (W1p.value v₁ : _ → ℝ) =ᵐ[volume.restrict (ch.flatSlice : Set _)]
      fun y ↦ W1p.value u₁ (ch.Ψ y) := by
    have hmapΨ := map_restrict_le_smul_restrict_of_differentiableOn volume ch.flatSlice.isOpen
      hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice ch.c_pos (fun y hy ↦ ch.le_abs_det_Ψ y hy.2)
    have ha := W1p.value_compL_ae ch.Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice
      (fun y hy ↦ ch.norm_fderiv_Ψ_le y hy.2) ch.c_pos (fun y hy ↦ ch.le_abs_det_Ψ y hy.2)
      (W1p.restrictL (inf_le_left : ch.domainSlice ≤ Ω) u₁)
    have hb := ae_comp_of_map_absolutelyContinuous
      (hΨ_diff.continuousOn.aemeasurable ch.flatSlice.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmapΨ)
      (W1p.value_restrictL_ae (inf_le_left : ch.domainSlice ≤ Ω) u₁)
    filter_upwards [ha, hb] with y h1 h2
    exact h1.trans h2
  obtain ⟨f_flat, hchart_eq⟩ := chart_weak_neumann_eq ch hlam f
  obtain ⟨r, hr, hW₀_sl, V_w22, hV_fo⟩ := exists_flat_w22_of_chart_eq ch v₁ f_flat hchart_eq
  exact pullback_flat_w22_to_domain ch u₁ v₁ hv1_val r hr hW₀_sl V_w22 hV_fo

end LocalRegularity

end TauCeti.PDE
