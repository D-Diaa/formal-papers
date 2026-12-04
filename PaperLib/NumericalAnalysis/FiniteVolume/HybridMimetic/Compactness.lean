module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.NumericalAnalysis.FiniteVolume.HybridMimetic.DiscreteSobolev
public import PaperLib.NumericalAnalysis.FiniteVolume.HybridMimetic.Gradient
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.NumericalAnalysis.FiniteVolume.HybridMimetic.Estimates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Kernel
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Discrete Rellich Compactness for HMM Schemes on General Polytopal Meshes

Proves discrete Rellich compactness (`discrete_rellich_compactness`) in Lean under standard Lean
axioms for Hybrid Mimetic Mixed (HMM) discretizations on general $d$-dimensional polytopal meshes
(`PaperLib.NumericalAnalysis.HybridMimetic.PolytopalMesh`, $d \ge 1$) with vanishing
mesh size
$h_{\mathcal{T}_m} \to 0$ and uniformly bounded interior face ratio
$\frac{d_{K\sigma}}{d_{L\sigma}} \le \theta$:

1. **Global $L^2(\mathbb{R}^d)$ translation equicontinuity**: combining the unconditional $L^1$
   translation bound (`PolytopalMesh.integral_abs_cellInterp_add_sub_le`), the mesh-uniform
   discrete Sobolev inequality (`exists_uniform_eLpNorm_discreteSobolev`) at a supercritical
   exponent $p_0 > 2$, and log-convex $L^p$ interpolation
   (`eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`) yields uniform $L^2(\mathbb{R}^d)$ translation
   equicontinuity and Fréchet--Kolmogorov relative compactness
   (`exists_delta_eLpNorm_two_cellInterp_add_sub_le`, `exists_subseq_tendsto_cellInterp_two`).
2. **Discrete-to-continuous integration-by-parts residual estimate**: for homogeneous Dirichlet
   face values `M.IsDiscreteZeroDir q`, cellwise Gauss--Green and face-barycenter consistency give
   $\bigl|\int_\Omega (u_{\mathcal{T}}\,\mathrm{div}\,\Phi +
   \langle \overline{\nabla}_{\mathcal{D}} q, \Phi \rangle)\,dx\bigr| \le
   2 L h_{\mathcal{T}} \sqrt{d\,\mathrm{vol}(\Omega)}\,\|q\|_{1,\mathcal{D}}$
   (`abs_setIntegral_cellInterp_div_add_consistentGrad_le`,
   `abs_integral_cellInterp_lineDeriv_add_consistentGrad_le`).
3. **Subsequential strong $L^r(\Omega)$ and weak $L^2(\Omega)^d$ convergence into
   $W^{1,2}(\Omega)$ and $W^{1,2}_0(\Omega)$**: extracts a single subsequence converging strongly in
   $L^r(\Omega)$ for all subcritical exponents ($r \in [1, \infty)$ for $d \le 2$,
   $r \in [1, 2d/(d-2))$ for $d \ge 3$) and whose consistent discrete gradients converge weakly in
   $L^2(\Omega)^d$ to $\nabla c$ for a limit $c \in W^{1,2}(\Omega)$ (and $c \in W^{1,2}_0(\Omega)$
   whenever $\Omega$ is a bounded Lipschitz domain).

## Main declarations

* `PaperLib.NumericalAnalysis.HybridMimetic.PolytopalMesh.isBounded_domain`
* `PaperLib.NumericalAnalysis.HybridMimetic.exists_delta_eLpNorm_two_cellInterp_add_sub_le`
* `PaperLib.NumericalAnalysis.HybridMimetic.exists_subseq_tendsto_cellInterp_two`
* `PaperLib.NumericalAnalysis.HybridMimetic.abs_setIntegral_cellInterp_div_add_consistentGrad_le`
* `PaperLib.NumericalAnalysis.HybridMimetic.abs_integral_cellInterp_lineDeriv_add_consistentGrad_le`
* `PaperLib.NumericalAnalysis.HybridMimetic.exists_w1p_of_tendsto_weak_consistentGrad`
* `PaperLib.NumericalAnalysis.HybridMimetic.discrete_rellich_compactness`
* `PaperLib.NumericalAnalysis.HybridMimetic.discrete_rellich_compactness_integral`
* `PaperLib.NumericalAnalysis.HybridMimetic.tendsto_toWeakSpace_L2_iff_forall_setIntegral_inner`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace


namespace PaperLib.NumericalAnalysis.HybridMimetic

/-! ### 1. Domain Boundedness and Consistent Gradient $L^2$ Stability -/

section StabilityHelpers

/-- Every domain `Ω` supporting a `PolytopalMesh d Ω` is bounded in `ℝ^d`. -/
theorem PolytopalMesh.isBounded_domain {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolytopalMesh d Ω) : Bornology.IsBounded Ω := by
  have hcl : Bornology.IsBounded (closure Ω) := by
    rw [← M.iUnion_closure_cell]
    exact (isCompact_iUnion fun K ↦ M.isCompact_closure_cell K).isBounded
  exact hcl.subset subset_closure

private lemma eLpNorm_consistentGrad_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolytopalMesh d Ω) (q : M.DiscreteSpace) :
    eLpNorm (M.consistentGrad q) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal (Real.sqrt d * M.discreteH1Norm q.1 q.2) := by
  have hm := M.memLp_consistentGrad q 2 (Measure.restrict_le_self (s := Ω))
  have hint : IntegrableOn (fun x ↦ ‖M.consistentGrad q x‖ ^ 2) Ω volume :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hm.aestronglyMeasurable, eLpNorm']
  simp only [ENNReal.toReal_ofNat, one_div]
  have hl : (∫⁻ x in Ω, ‖M.consistentGrad q x‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal (∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hl, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
    ← one_div, ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (M.consistentGrad_norm_le q)

end StabilityHelpers

/-! ### 2. Global $L^2(\mathbb{R}^d)$ Translation Equicontinuity and Subcritical Compactness -/

section TranslationAndCompactness

private lemma supercritical_exponent_spec (d : ℕ) (hd : 0 < d) :
    let p₀ : ℝ := if 3 ≤ d then 2 * (d : ℝ) / ((d : ℝ) - 2) else 4
    2 < p₀ ∧
      ((3 ≤ d ∧ p₀ = 2 * (d : ℝ) / ((d : ℝ) - 2)) ∨ (d = 2 ∧ 1 ≤ p₀) ∨ (d = 1 ∧ 1 ≤ p₀)) := by
  intro p₀
  by_cases hd3 : 3 ≤ d
  · have h3 : (3 : ℝ) ≤ d := Nat.cast_le.2 hd3
    have hp₀ : p₀ = 2 * (d : ℝ) / ((d : ℝ) - 2) := ite_eq_left hd3
    exact ⟨by rw [hp₀, lt_div_iff₀ (by linarith)]; linarith, Or.inl ⟨hd3, hp₀⟩⟩
  · have hp₀ : p₀ = 4 := ite_eq_right hd3
    rcases (by omega : d = 2 ∨ d = 1) with rfl | rfl
    · exact ⟨by rw [hp₀]; norm_num, Or.inr (Or.inl ⟨rfl, by rw [hp₀]; norm_num⟩)⟩
    · exact ⟨by rw [hp₀]; norm_num, Or.inr (Or.inr ⟨rfl, by rw [hp₀]; norm_num⟩)⟩

private lemma uniform_eLpNorm_cellInterp_bound {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : ℕ → PolytopalMesh d Ω) {θ C r : ℝ} (hθ0 : 0 < θ)
    (hθ : ∀ m, ∀ σ ∈ (M m).intFaces, (M m).intFaceRatio σ ≤ θ)
    (q : ∀ m, (M m).DiscreteSpace) (hqExt : ∀ m, (M m).IsDiscreteZeroDir (q m))
    (hC : ∀ m, (M m).discreteH1Norm (q m).1 (q m).2 ≤ C)
    (hr : (3 ≤ d ∧ r = 2 * (d : ℝ) / ((d : ℝ) - 2)) ∨ (d ≤ 2 ∧ 1 ≤ r)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ m, eLpNorm ((M m).cellInterp (q m).1) (ENNReal.ofReal r) (volume.restrict Ω) ≤
        ENNReal.ofReal K := by
  have hr' : (3 ≤ d ∧ r = 2 * (d : ℝ) / ((d : ℝ) - 2)) ∨ (d = 2 ∧ 1 ≤ r) ∨ (d = 1 ∧ 1 ≤ r) := by
    rcases hr with h | ⟨hd2, hr1⟩
    · exact Or.inl h
    · have hd_pos : 0 < d := (M 0).dim_pos
      rcases (by omega : d = 2 ∨ d = 1) with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, hr1⟩)
      · exact Or.inr (Or.inr ⟨rfl, hr1⟩)
  obtain ⟨C₀, hC₀, hsob⟩ := exists_uniform_eLpNorm_discreteSobolev d Ω hθ0 hr'
  have hC_nonneg : 0 ≤ C := ((M 0).discreteH1Norm_nonneg (q 0).1 (q 0).2).trans (hC 0)
  refine ⟨C₀ * (C + 1), mul_pos hC₀ (by linarith), fun m ↦ ?_⟩
  refine (hsob (M m) (hθ m) (q m).1 (q m).2 (hqExt m)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left ((hC m).trans (by linarith)) hC₀.le

private lemma uniform_eLpNorm_two_cellInterp_bound {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : ℕ → PolytopalMesh d Ω) {θ C : ℝ} (hθ0 : 0 < θ)
    (hθ : ∀ m, ∀ σ ∈ (M m).intFaces, (M m).intFaceRatio σ ≤ θ)
    (q : ∀ m, (M m).DiscreteSpace) (hqExt : ∀ m, (M m).IsDiscreteZeroDir (q m))
    (hC : ∀ m, (M m).discreteH1Norm (q m).1 (q m).2 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ m, eLpNorm ((M m).cellInterp (q m).1) 2 volume ≤ ENNReal.ofReal K := by
  by_cases hd3 : 3 ≤ d
  · set p₀ := 2 * (d : ℝ) / ((d : ℝ) - 2)
    have hp₀_gt : 2 < p₀ := by
      have h3 : (3 : ℝ) ≤ d := Nat.cast_le.2 hd3
      dsimp [p₀]; rw [lt_div_iff₀ (by linarith)]; linarith
    obtain ⟨K₀, hK₀, hbdd⟩ := uniform_eLpNorm_cellInterp_bound M hθ0 hθ q hqExt hC
      (Or.inl ⟨hd3, rfl⟩)
    set V := (volume Ω) ^ (1 / (2 : ℝ) - 1 / p₀)
    have hV_ne : V ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp₀_gt.le; linarith)
        (M 0).domain_measure_lt_top.ne).ne
    refine ⟨K₀ * V.toReal + 1, by positivity, fun m ↦ ?_⟩
    rw [← (M m).eLpNorm_cellInterp_restrict_eq (q m).1 2]
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict Ω) (f := (M m).cellInterp (q m).1)
      (p := 2) (q := ENNReal.ofReal p₀)
      (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp₀_gt.le)
      ((M m).aestronglyMeasurable_cellInterp (q m).1 _)
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (by linarith)] at hcmp
    calc eLpNorm ((M m).cellInterp (q m).1) 2 (volume.restrict Ω)
        ≤ eLpNorm ((M m).cellInterp (q m).1) (ENNReal.ofReal p₀) (volume.restrict Ω) * V := hcmp
      _ ≤ ENNReal.ofReal K₀ * ENNReal.ofReal V.toReal := by
          rw [ENNReal.ofReal_toReal hV_ne]; exact mul_le_mul_left (hbdd m) _
      _ ≤ ENNReal.ofReal (K₀ * V.toReal + 1) := by
          rw [← ENNReal.ofReal_mul hK₀.le]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · obtain ⟨K, hK, hbdd⟩ := uniform_eLpNorm_cellInterp_bound M hθ0 hθ q hqExt hC
      (r := 2) (Or.inr ⟨by omega, by norm_num⟩)
    refine ⟨K, hK, fun m ↦ ?_⟩
    rw [← (M m).eLpNorm_cellInterp_restrict_eq (q m).1 2]
    simpa [ENNReal.ofReal_ofNat] using hbdd m

/-- **Global $L^2(\mathbb{R}^d)$ translation equicontinuity**: for any sequence of polytopal
meshes `M m` on `Ω` with uniform interior face ratio `≤ θ`, homogeneous Dirichlet face values,
and bounded discrete $H^1$ norm, the zero-extended piecewise-constant reconstructions are
equicontinuous with respect to spatial translations in $L^2(\mathbb{R}^d)$. -/
theorem exists_delta_eLpNorm_two_cellInterp_add_sub_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : ℕ → PolytopalMesh d Ω) {θ C : ℝ} (hθ0 : 0 < θ)
    (hθ : ∀ m, ∀ σ ∈ (M m).intFaces, (M m).intFaceRatio σ ≤ θ)
    (q : ∀ m, (M m).DiscreteSpace) (hqExt : ∀ m, (M m).IsDiscreteZeroDir (q m))
    (hC : ∀ m, (M m).discreteH1Norm (q m).1 (q m).2 ≤ C) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ (m : ℕ) (ξ : EuclideanSpace ℝ (Fin d)), ‖ξ‖ < δ →
      eLpNorm (fun x ↦ (M m).cellInterp (q m).1 (x + ξ) - (M m).cellInterp (q m).1 x) 2
        volume ≤ ε := by
  obtain ⟨h2lt, hp₀_spec⟩ := supercritical_exponent_spec d (M 0).dim_pos
  set p₀ : ℝ := if 3 ≤ d then 2 * (d : ℝ) / ((d : ℝ) - 2) else 4
  have hp₀_spec' : (3 ≤ d ∧ p₀ = 2 * (d : ℝ) / ((d : ℝ) - 2)) ∨ (d ≤ 2 ∧ 1 ≤ p₀) := by
    rcases hp₀_spec with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨le_rfl, h⟩
    · exact Or.inr ⟨by omega, h⟩
  obtain ⟨K₀, hK₀, hbdd⟩ := uniform_eLpNorm_cellInterp_bound M hθ0 hθ q hqExt hC hp₀_spec'
  have hp₀_ne : p₀ ≠ 0 := by linarith
  have hp₀1_ne : p₀ - 1 ≠ 0 := by linarith
  let α : ℝ := p₀ / (2 * (p₀ - 1))
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have h1mα_pos : 0 < 1 - α := by
    have h : 1 - α = (p₀ - 2) / (2 * (p₀ - 1)) := by dsimp [α]; field_simp; ring
    rw [h]; exact div_pos (by linarith) (by linarith)
  have hα_mem : α ∈ Icc (0 : ℝ) 1 := ⟨hα_pos.le, by linarith⟩
  have hexp : (2 : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 - α) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal α * (ENNReal.ofReal p₀)⁻¹ := by
    have hreal : (1 : ℝ) / 2 = (1 - α) * 1 + α * p₀⁻¹ := by dsimp [α]; field_simp; ring
    have h1 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num), one_div]
    rw [h1, hreal, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul h1mα_pos.le, ENNReal.ofReal_mul hα_pos.le,
      ENNReal.ofReal_one, inv_one, mul_one, ENNReal.ofReal_inv_of_pos (by linarith)]
  let A : ℝ := max 1 (Real.sqrt ((d : ℝ) * volume.real Ω) * C)
  have hA_pos : 0 < A := by positivity
  let B : ℝ := max 1 ((2 * K₀) ^ α)
  have hB_pos : 0 < B := by positivity
  intro ε hε
  by_cases hε_top : ε = ⊤
  · subst hε_top; exact ⟨1, one_pos, fun _ _ _ ↦ le_top⟩
  have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let ε₀ : ℝ := min 1 ε.toReal
  have hε₀_pos : 0 < ε₀ := lt_min one_pos hε_real
  let δ : ℝ := (ε₀ / B) ^ (1 - α)⁻¹ / A
  refine ⟨δ, by positivity, fun m ξ hξ ↦ ?_⟩
  let u := (M m).cellInterp (q m).1
  have hint_u : Integrable u volume := (M m).integrable_cellInterp (q m).1
  have hint_diff : Integrable (fun x ↦ u (x + ξ) - u x) volume :=
    (hint_u.comp_add_right ξ).sub hint_u
  have hL1 : eLpNorm (fun x ↦ u (x + ξ) - u x) 1 volume ≤ ENNReal.ofReal (‖ξ‖ * A) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable]
    have hl : (∫⁻ x, ‖u (x + ξ) - u x‖ₑ) = ENNReal.ofReal (∫ x, |u (x + ξ) - u x|) := by
      simp_rw [← Real.norm_eq_abs]
      rw [ofReal_integral_eq_lintegral_ofReal hint_diff.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    rw [hl]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ x, |u (x + ξ) - u x|
        ≤ ‖ξ‖ * Real.sqrt ((d : ℝ) * volume.real Ω) * (M m).discreteH1Norm (q m).1 (q m).2 :=
          (M m).integral_abs_cellInterp_add_sub_le (q m).1 (q m).2 (hqExt m) ξ
      _ ≤ ‖ξ‖ * Real.sqrt ((d : ℝ) * volume.real Ω) * C := by gcongr; exact hC m
      _ ≤ ‖ξ‖ * A := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg ξ)
  have hLp₀_u : eLpNorm u (ENNReal.ofReal p₀) volume ≤ ENNReal.ofReal K₀ := by
    rw [← (M m).eLpNorm_cellInterp_restrict_eq (q m).1 (ENNReal.ofReal p₀)]; exact hbdd m
  have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) ξ
  have hu_meas : AEStronglyMeasurable u volume :=
    (M m).aestronglyMeasurable_cellInterp (q m).1 volume
  have hLp₀_shift : eLpNorm (fun x ↦ u (x + ξ)) (ENNReal.ofReal p₀) volume =
      eLpNorm u (ENNReal.ofReal p₀) volume :=
    eLpNorm_comp_measurePreserving hu_meas hmp
  have hLp₀ : eLpNorm (fun x ↦ u (x + ξ) - u x) (ENNReal.ofReal p₀) volume ≤
      ENNReal.ofReal (2 * K₀) := by
    have hp₀_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p₀ := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have htri := eLpNorm_sub_le (μ := volume) (f := fun x ↦ u (x + ξ)) (g := u) hp₀_ge1
    calc eLpNorm (fun x ↦ u (x + ξ) - u x) (ENNReal.ofReal p₀) volume
        ≤ eLpNorm (fun x ↦ u (x + ξ)) (ENNReal.ofReal p₀) volume +
            eLpNorm u (ENNReal.ofReal p₀) volume := htri
      _ ≤ ENNReal.ofReal K₀ + ENNReal.ofReal K₀ := by
          rw [hLp₀_shift]; exact add_le_add hLp₀_u hLp₀_u
      _ = ENNReal.ofReal (2 * K₀) := by rw [← ENNReal.ofReal_add hK₀.le hK₀.le, two_mul]
  have hinterp := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow
    (f := fun x ↦ u (x + ξ) - u x) (μ := volume) hα_mem hexp
  have hrpow_bd : eLpNorm (fun x ↦ u (x + ξ) - u x) 1 volume ^ (1 - α) *
      eLpNorm (fun x ↦ u (x + ξ) - u x) (ENNReal.ofReal p₀) volume ^ α ≤
      ENNReal.ofReal (‖ξ‖ * A) ^ (1 - α) * ENNReal.ofReal (2 * K₀) ^ α :=
    mul_le_mul (ENNReal.rpow_le_rpow hL1 h1mα_pos.le) (ENNReal.rpow_le_rpow hLp₀ hα_pos.le)
      (by positivity) (by positivity)
  have hreal_bd : ENNReal.ofReal ((‖ξ‖ * A) ^ (1 - α) * (2 * K₀) ^ α) ≤ ε := by
    have h1 : ‖ξ‖ * A ≤ (ε₀ / B) ^ (1 - α)⁻¹ := by
      calc ‖ξ‖ * A ≤ δ * A := mul_le_mul_of_nonneg_right hξ.le hA_pos.le
        _ = (ε₀ / B) ^ (1 - α)⁻¹ := div_mul_cancel₀ _ hA_pos.ne'
    have h2 : (‖ξ‖ * A) ^ (1 - α) ≤ ε₀ / B :=
      (Real.rpow_le_rpow (mul_nonneg (norm_nonneg ξ) hA_pos.le) h1 h1mα_pos.le).trans_eq
        (Real.rpow_inv_rpow (div_nonneg hε₀_pos.le hB_pos.le) h1mα_pos.ne')
    have h3 : (‖ξ‖ * A) ^ (1 - α) * (2 * K₀) ^ α ≤ ε₀ := by
      calc (‖ξ‖ * A) ^ (1 - α) * (2 * K₀) ^ α ≤ (ε₀ / B) * B :=
            mul_le_mul h2 (le_max_right _ _) (by positivity) (div_nonneg hε₀_pos.le hB_pos.le)
        _ = ε₀ := div_mul_cancel₀ _ hB_pos.ne'
    calc ENNReal.ofReal ((‖ξ‖ * A) ^ (1 - α) * (2 * K₀) ^ α)
        ≤ ENNReal.ofReal ε₀ := ENNReal.ofReal_le_ofReal h3
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ε := ENNReal.ofReal_toReal hε_top
  refine hinterp.trans (hrpow_bd.trans ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (norm_nonneg ξ) hA_pos.le) h1mα_pos.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hα_pos.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (norm_nonneg ξ) hA_pos.le) _)]
  exact hreal_bd

/-- **Subsequential strong $L^2(\mathbb{R}^d)$ compactness**: extracts a strictly increasing
subsequence `φ₁` and a limit `c_full : Lp ℝ 2 volume` vanishing a.e. outside `Ω` such that
`(M (φ₁ m)).cellInterp (q (φ₁ m)).1 → c_full` strongly in `L^2(ℝ^d)`. -/
theorem exists_subseq_tendsto_cellInterp_two {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : ℕ → PolytopalMesh d Ω) {θ C : ℝ} (hθ0 : 0 < θ)
    (hθ : ∀ m, ∀ σ ∈ (M m).intFaces, (M m).intFaceRatio σ ≤ θ)
    (q : ∀ m, (M m).DiscreteSpace) (hqExt : ∀ m, (M m).IsDiscreteZeroDir (q m))
    (hC : ∀ m, (M m).discreteH1Norm (q m).1 (q m).2 ≤ C) :
    ∃ (c_full : Lp ℝ 2 volume) (φ₁ : ℕ → ℕ),
      StrictMono φ₁ ∧
      (∀ᵐ x ∂volume, x ∉ Ω → c_full x = 0) ∧
      Tendsto (fun m ↦ ((M (φ₁ m)).memLp_cellInterp (q (φ₁ m)).1 2 le_rfl).toLp _)
        atTop (𝓝 c_full) := by
  let uLp : ℕ → Lp ℝ 2 volume := fun m ↦
    ((M m).memLp_cellInterp (q m).1 2 le_rfl).toLp ((M m).cellInterp (q m).1)
  obtain ⟨K₂, _, hbdd₂⟩ := uniform_eLpNorm_two_cellInterp_bound M hθ0 hθ q hqExt hC
  have hsupp : ∀ f ∈ Set.range uLp, ∀ᵐ x ∂volume, x ∉ Ω → f x = 0 := by
    rintro f ⟨m, rfl⟩
    filter_upwards [((M m).memLp_cellInterp (q m).1 2 le_rfl).coeFn_toLp] with x hx hxΩ
    rw [hx]
    exact (M m).cellInterp_apply_of_not_mem (q m).1 fun K hxK ↦ hxΩ ((M m).cell_subset K hxK)
  have hbdd : ∀ f ∈ Set.range uLp, eLpNorm f 2 volume ≤ ENNReal.ofReal K₂ := by
    rintro f ⟨m, rfl⟩
    rw [eLpNorm_congr_ae ((M m).memLp_cellInterp (q m).1 2 le_rfl).coeFn_toLp]
    exact hbdd₂ m
  have htrans_raw := exists_delta_eLpNorm_two_cellInterp_add_sub_le M hθ0 hθ q hqExt hC
  have htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ f ∈ Set.range uLp,
      ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ →
      eLpNorm (fun x ↦ f (x + h) - f x) 2 volume ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hbd⟩ := htrans_raw ε hε
    refine ⟨δ, hδ, fun f hf h hh ↦ ?_⟩
    obtain ⟨m, rfl⟩ := hf
    have hae_shift : (fun x ↦ (uLp m) (x + h)) =ᵐ[volume]
        fun x ↦ (M m).cellInterp (q m).1 (x + h) :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
        ((M m).memLp_cellInterp (q m).1 2 le_rfl).coeFn_toLp
    have hae_diff : (fun x ↦ (uLp m) (x + h) - (uLp m) x) =ᵐ[volume]
        fun x ↦ (M m).cellInterp (q m).1 (x + h) - (M m).cellInterp (q m).1 x := by
      filter_upwards [hae_shift, ((M m).memLp_cellInterp (q m).1 2 le_rfl).coeFn_toLp]
        with x h1 h2
      rw [h1, h2]
    rw [eLpNorm_congr_ae hae_diff]
    exact hbd m h hh
  have hcomp : IsCompact (closure (Set.range uLp)) :=
    isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl
      ENNReal.ofNat_ne_top (M 0).isBounded_domain hsupp ENNReal.ofReal_ne_top hbdd htrans
  obtain ⟨c_full, _, φ₁, hφ₁_mono, hφ₁_lim⟩ := hcomp.isSeqCompact (fun m ↦ subset_closure ⟨m, rfl⟩)
  have htend_eLp : Tendsto (fun m ↦ eLpNorm (fun x ↦ uLp (φ₁ m) x - c_full x) 2 volume)
      atTop (𝓝 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.1 hφ₁_lim
    have heq (m : ℕ) : ENNReal.ofReal ‖uLp (φ₁ m) - c_full‖ =
        eLpNorm (fun x ↦ uLp (φ₁ m) x - c_full x) 2 volume := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae (Lp.coeFn_sub (uLp (φ₁ m)) c_full)
    have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    rw [ENNReal.ofReal_zero] at h0
    exact h0.congr (fun m ↦ heq m)
  have hmeas : TendstoInMeasure volume (fun m x ↦ uLp (φ₁ m) x) atTop c_full :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero htend_eLp
  obtain ⟨ψ, -, hψ_ae⟩ := hmeas.exists_seq_tendsto_ae'
  have hc_zero : ∀ᵐ x ∂volume, x ∉ Ω → c_full x = 0 := by
    filter_upwards [ae_all_iff.2 fun k ↦ hsupp _ ⟨φ₁ (ψ k), rfl⟩, hψ_ae] with x hxk hlim hxΩ
    exact tendsto_nhds_unique hlim (by simp [fun k ↦ hxk k hxΩ])
  exact ⟨c_full, φ₁, hφ₁_mono, hc_zero, hφ₁_lim⟩

private lemma tendsto_subcritical_eLpNorm_of_tendsto_L2 {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : ℕ → PolytopalMesh d Ω) {θ C : ℝ} (hθ0 : 0 < θ)
    (hθ : ∀ m, ∀ σ ∈ (M m).intFaces, (M m).intFaceRatio σ ≤ θ)
    (q : ∀ m, (M m).DiscreteSpace) (hqExt : ∀ m, (M m).IsDiscreteZeroDir (q m))
    (hC : ∀ m, (M m).discreteH1Norm (q m).1 (q m).2 ≤ C)
    {φ : ℕ → ℕ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict Ω))
    (hL2 : Tendsto (fun m ↦ eLpNorm (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - c x) 2
      (volume.restrict Ω)) atTop (𝓝 0))
    {r : ℝ} (hr : (d ≤ 2 ∧ 1 ≤ r) ∨ (3 ≤ d ∧ 1 ≤ r ∧ r < 2 * (d : ℝ) / ((d : ℝ) - 2))) :
    Tendsto (fun m ↦ eLpNorm (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - c x)
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0) := by
  have hr_pos : 0 < r := by rcases hr with ⟨_, h⟩ | ⟨_, h, _⟩ <;> linarith
  by_cases hr2 : r ≤ 2
  · have hvol : (volume.restrict Ω) Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]; exact (M 0).domain_measure_lt_top
    set V := (volume.restrict Ω Set.univ) ^ (1 / r - 1 / (2 : ℝ))
    have hV_ne : V ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by
        have := one_div_le_one_div_of_le hr_pos hr2; linarith) hvol.ne).ne
    have hmul : Tendsto (fun m ↦ eLpNorm (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - c x) 2
        (volume.restrict Ω) * V) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hL2 (Or.inr hV_ne)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ ↦ bot_le) (fun m ↦ ?_)
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict Ω) (f := fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - c x)
      (p := ENNReal.ofReal r) (q := 2)
      (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hr2)
      (((M (φ m)).aestronglyMeasurable_cellInterp (q (φ m)).1 _).sub hc_meas)
    simpa only [ENNReal.toReal_ofReal hr_pos.le, ENNReal.toReal_ofNat] using hcmp
  · push Not at hr2
    set p₁ : ℝ := if 3 ≤ d then 2 * (d : ℝ) / ((d : ℝ) - 2) else r + 1
    have hp₁_gt : r < p₁ := by
      rcases hr with ⟨hd2, _⟩ | ⟨hd3, _, hlt⟩
      · have hd3 : ¬ 3 ≤ d := by omega
        simp [p₁, hd3]
      · simp [p₁, hd3, hlt]
    have hp₁_spec : (3 ≤ d ∧ p₁ = 2 * (d : ℝ) / ((d : ℝ) - 2)) ∨ (d ≤ 2 ∧ 1 ≤ p₁) := by
      rcases hr with ⟨hd2, _⟩ | ⟨hd3, _, _⟩
      · have hd3 : ¬ 3 ≤ d := by omega
        exact Or.inr ⟨hd2, by simp [p₁, hd3]; linarith⟩
      · exact Or.inl ⟨hd3, ite_eq_left hd3⟩
    obtain ⟨K₁, hK₁, hbdd₁⟩ := uniform_eLpNorm_cellInterp_bound M hθ0 hθ q hqExt hC hp₁_spec
    have hmeas_in : TendstoInMeasure (volume.restrict Ω)
        (fun m ↦ (M (φ m)).cellInterp (q (φ m)).1) atTop c :=
      tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL2
    have hc_Lp₁ : eLpNorm c (ENNReal.ofReal p₁) (volume.restrict Ω) ≤ ENNReal.ofReal K₁ :=
      eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun m ↦ hbdd₁ (φ m))
        hmeas_in (fun m ↦ (M (φ m)).aestronglyMeasurable_cellInterp (q (φ m)).1 _)
    have hdiff_Lp₁ : ∀ m, eLpNorm (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - c x)
        (ENNReal.ofReal p₁) (volume.restrict Ω) ≤ ENNReal.ofReal (2 * K₁) := fun m ↦ by
      have hp₁_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p₁ := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
      refine (eLpNorm_sub_le (f := (M (φ m)).cellInterp (q (φ m)).1) (g := c) hp₁_ge1).trans ?_
      calc _ ≤ ENNReal.ofReal K₁ + ENNReal.ofReal K₁ := add_le_add (hbdd₁ (φ m)) hc_Lp₁
        _ = ENNReal.ofReal (2 * K₁) := by rw [← ENNReal.ofReal_add hK₁.le hK₁.le, two_mul]
    let β : ℝ := (1 / 2 - 1 / r) / (1 / 2 - 1 / p₁)
    have hden_pos : 0 < 1 / (2 : ℝ) - 1 / p₁ := by
      have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) (hr2.trans hp₁_gt); linarith
    have hnum_pos : 0 < 1 / (2 : ℝ) - 1 / r := by
      have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hr2; linarith
    have hnum_lt : 1 / (2 : ℝ) - 1 / r < 1 / (2 : ℝ) - 1 / p₁ := by
      have := one_div_lt_one_div_of_lt hr_pos hp₁_gt; linarith
    have hβ_pos : 0 < β := div_pos hnum_pos hden_pos
    have h1mβ_pos : 0 < 1 - β := sub_pos.2 ((div_lt_one hden_pos).2 hnum_lt)
    have hβ_mem : β ∈ Icc (0 : ℝ) 1 := ⟨hβ_pos.le, by linarith⟩
    have hexp : (ENNReal.ofReal r)⁻¹ =
        ENNReal.ofReal (1 - β) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal β * (ENNReal.ofReal p₁)⁻¹ := by
      have hp₁_pos : 0 < p₁ := by linarith
      have hp₁_ne : p₁ ≠ 0 := hp₁_pos.ne'
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hden_ne : (1 / (2 : ℝ) - 1 / p₁) ≠ 0 := hden_pos.ne'
      have h1mβ : 1 - β = (1 / r - 1 / p₁) / (1 / 2 - 1 / p₁) := by
        dsimp [β]; rw [one_sub_div hden_ne]; ring_nf
      have hreal : r⁻¹ = (1 - β) * (2 : ℝ)⁻¹ + β * p₁⁻¹ := by
        rw [h1mβ]; dsimp [β]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden_ne]
        field_simp; ring
      rw [← ENNReal.ofReal_inv_of_pos hr_pos, hreal,
        ENNReal.ofReal_add (mul_nonneg h1mβ_pos.le (by norm_num))
          (mul_nonneg hβ_pos.le (inv_nonneg.2 hp₁_pos.le)),
        ENNReal.ofReal_mul h1mβ_pos.le, ENNReal.ofReal_mul hβ_pos.le,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_inv_of_pos hp₁_pos]
    have htop_lim : Tendsto (fun m ↦
        eLpNorm (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - c x) 2
          (volume.restrict Ω) ^ (1 - β) * ENNReal.ofReal (2 * K₁) ^ β) atTop (𝓝 0) := by
      have hrpow_lim : Tendsto (fun m ↦
          eLpNorm (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - c x) 2
            (volume.restrict Ω) ^ (1 - β)) atTop (𝓝 0) := by
        have h := ((ENNReal.continuous_rpow_const (y := 1 - β)).tendsto (0 : ℝ≥0∞)).comp hL2
        rwa [ENNReal.zero_rpow_of_pos h1mβ_pos] at h
      have hmul : Tendsto (fun m ↦
          eLpNorm (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - c x) 2
            (volume.restrict Ω) ^ (1 - β) * ENNReal.ofReal (2 * K₁) ^ β) atTop
          (𝓝 (0 * ENNReal.ofReal (2 * K₁) ^ β)) :=
        ENNReal.Tendsto.mul_const hrpow_lim
          (Or.inr (ENNReal.rpow_lt_top_of_nonneg hβ_pos.le ENNReal.ofReal_ne_top).ne)
      rwa [zero_mul] at hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop_lim
      (fun _ ↦ bot_le) (fun m ↦ ?_)
    refine (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hβ_mem hexp).trans ?_
    gcongr
    exact hdiff_Lp₁ m

end TranslationAndCompactness

/-! ### 3. Discrete-to-Continuous Integration-by-Parts Residual Estimate -/

section DiscreteIBP

private lemma continuous_trace_fderiv {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have htr : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) =
      fun x ↦ ∑ i, ⟪(fderiv ℝ Φ x) (b i), b i⟫ := by
    ext x; rw [LinearMap.trace_eq_sum_inner _ b]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  rw [htr]
  fun_prop

private lemma integrableOn_face_of_continuous {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω) (σ : M.Face)
    {G : Type*} [NormedAddCommGroup G] {g : EuclideanSpace ℝ (Fin d) → G} (hg : Continuous g) :
    IntegrableOn g (M.face σ) μHE[d - 1] := by
  obtain ⟨C, hC⟩ := (M.isCompact_face σ).exists_bound_of_continuousOn hg.continuousOn
  exact Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top σ).ne
    hg.aestronglyMeasurable (ae_restrict_of_forall_mem (M.measurableSet_face σ) hC)

private lemma sum_cell_face_outNormal_faceIntegral_eq_zero {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)
    {q : M.DiscreteSpace} (hqExt : M.IsDiscreteZeroDir q)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K,
        q.2 σ * ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] = 0 := by
  classical
  rw [M.sum_cell_face_comm (fun K σ ↦ q.2 σ * ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1])]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rcases M.mem_int_or_ext σ with hσ | hσ
  · obtain ⟨K, L, hKL, hiff, -⟩ := M.intFaces_spec σ hσ
    have hK : σ ∈ M.cellFaces K := (hiff K).2 (Or.inl rfl)
    have hL : σ ∈ M.cellFaces L := (hiff L).2 (Or.inr rfl)
    rw [M.incidentCells_int hKL hK hL hσ, Finset.sum_pair hKL, M.outNormal_int_neg hKL hK hL]
    simp_rw [inner_neg_right, integral_neg]; ring
  · rw [M.incidentCells_ext_eq hσ, Finset.sum_singleton, hqExt σ hσ, zero_mul]

private lemma norm_sub_center_le_meshSize_of_mem_face {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)
    {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ M.face σ) :
    ‖M.center K - y‖ ≤ M.meshSize := by
  have h1 : dist (M.center K) y ≤ Metric.diam (closure (M.cell K)) :=
    Metric.dist_le_diam_of_mem (M.cell_isBounded K).closure (subset_closure (M.center_mem K))
      (frontier_subset_closure (M.frontier_cell_eq K ▸ mem_biUnion hK hy))
  rw [Metric.diam_closure, dist_eq_norm] at h1
  exact h1.trans (M.diam_cell_le_meshSize K)

/-- **Discrete-to-continuous integration-by-parts residual estimate**: for any `C¹` test vector
field `Φ : ℝ^d → ℝ^d` that is `L`-Lipschitz (`0 ≤ L`) and `M.IsDiscreteZeroDir q`,
`|\int_\Omega (u_{\mathcal{T}}\,\mathrm{div}\,\Phi +
\langle \overline{\nabla}_{\mathcal{D}} q, \Phi \rangle)\,dx|
\le 2 L h_{\mathcal{T}} \sqrt{d\,\mathrm{vol}(\Omega)}\,\|q\|_{1,\mathcal{D}}`. -/
theorem abs_setIntegral_cellInterp_div_add_consistentGrad_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)
    {q : M.DiscreteSpace} (hqExt : M.IsDiscreteZeroDir q)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖) :
    |∫ x in Ω, (M.cellInterp q.1 x *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) +
      ⟪M.consistentGrad q x, Φ x⟫)| ≤
      2 * L * M.meshSize * Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm q.1 q.2 := by
  let divΦ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  have hdiv_cont : Continuous divΦ := continuous_trace_fderiv hΦ
  have hint_cell (K : M.Cell) :
      IntegrableOn (fun x ↦ M.cellInterp q.1 x * divΦ x + ⟪M.consistentGrad q x, Φ x⟫)
        (M.cell K) volume := by
    have hcont : Continuous (fun x ↦ q.1 K * divΦ x + ⟪M.cellConsistentGrad q K, Φ x⟫) :=
      (continuous_const.mul hdiv_cont).add (continuous_const.inner hΦ.continuous)
    exact ((hcont.continuousOn.integrableOn_compact (M.isCompact_closure_cell K)).mono_set
      subset_closure).congr_fun (fun x hx ↦ by
        rw [M.cellInterp_apply_of_mem q.1 hx, M.consistentGrad_apply_of_mem q hx])
      (M.measurableSet_cell K)
  have hint_Ω : IntegrableOn (fun x ↦ M.cellInterp q.1 x * divΦ x + ⟪M.consistentGrad q x, Φ x⟫)
      Ω volume := by
    have hu : (⋃ K ∈ (Finset.univ : Finset M.Cell), M.cell K) = ⋃ K : M.Cell, M.cell K := by
      simp
    exact (integrableOn_finset_iUnion.2 fun K _ ↦ hint_cell K).congr_set_ae
      (by rw [hu]; exact M.ae_eq_iUnion_cell.symm)
  have hsum_Ω : ∫ x in Ω, (M.cellInterp q.1 x * divΦ x + ⟪M.consistentGrad q x, Φ x⟫) =
      ∑ K : M.Cell,
        ∫ x in M.cell K, (M.cellInterp q.1 x * divΦ x + ⟪M.consistentGrad q x, Φ x⟫) := by
    rw [setIntegral_congr_set M.ae_eq_iUnion_cell.symm,
      integral_iUnion M.measurableSet_cell M.cell_pairwise_disjoint
        (hint_Ω.congr_set_ae M.ae_eq_iUnion_cell), tsum_fintype]
  have hcell_eq (K : M.Cell) :
      ∫ x in M.cell K, (M.cellInterp q.1 x * divΦ x + ⟪M.consistentGrad q x, Φ x⟫) =
        (∫ x in M.cell K, ⟪M.cellConsistentGrad q K, Φ x - Φ (M.center K)⟫) +
          ∑ σ ∈ M.cellFaces K, (q.2 σ - q.1 K) *
            ∫ _ in M.face σ, ⟪Φ (M.center K), M.outNormal K σ⟫ ∂μHE[d - 1] +
          ∑ σ ∈ M.cellFaces K, q.1 K *
            ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] := by
    have hK_fin : volume (M.cell K) < ⊤ :=
      (measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top
    have hint_on {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
        IntegrableOn g (M.cell K) volume :=
      (hg.continuousOn.integrableOn_compact (M.isCompact_closure_cell K)).mono_set subset_closure
    have hcongr : ∫ x in M.cell K, (M.cellInterp q.1 x * divΦ x + ⟪M.consistentGrad q x, Φ x⟫) =
        ∫ x in M.cell K, (q.1 K * divΦ x + ⟪M.cellConsistentGrad q K, Φ x⟫) :=
      setIntegral_congr_fun (M.measurableSet_cell K) fun x hx ↦ by
        rw [M.cellInterp_apply_of_mem q.1 hx, M.consistentGrad_apply_of_mem q hx]
    have hi_div : IntegrableOn (fun x ↦ q.1 K * divΦ x) (M.cell K) volume :=
      hint_on (continuous_const.mul hdiv_cont)
    have hi_inn : IntegrableOn (fun x ↦ ⟪M.cellConsistentGrad q K, Φ x⟫) (M.cell K) volume :=
      hint_on (continuous_const.inner hΦ.continuous)
    rw [hcongr, integral_add hi_div hi_inn, integral_const_mul,
      M.setIntegral_cell_trace_fderiv K hΦ, Finset.mul_sum]
    have hsplit : ∫ x in M.cell K, ⟪M.cellConsistentGrad q K, Φ x⟫ =
        (∫ x in M.cell K, ⟪M.cellConsistentGrad q K, Φ x - Φ (M.center K)⟫) +
          M.cellMeasure K * ⟪M.cellConsistentGrad q K, Φ (M.center K)⟫ := by
      have h1 : (fun x ↦ ⟪M.cellConsistentGrad q K, Φ x⟫) =
          fun x ↦ ⟪M.cellConsistentGrad q K, Φ x - Φ (M.center K)⟫ +
            ⟪M.cellConsistentGrad q K, Φ (M.center K)⟫ := by
        ext x; rw [← inner_add_right, sub_add_cancel]
      have hi1 : IntegrableOn (fun x ↦ ⟪M.cellConsistentGrad q K, Φ x - Φ (M.center K)⟫)
          (M.cell K) volume :=
        hint_on (continuous_const.inner (Continuous.sub hΦ.continuous continuous_const))
      rw [h1, integral_add hi1 (integrableOn_const hK_fin.ne), setIntegral_const, smul_eq_mul,
        M.cellMeasure_def]
    rw [hsplit, M.inner_cellConsistentGrad q K (Φ (M.center K))]
    have hface_id : ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * (q.2 σ - q.1 K) *
        ⟪M.outNormal K σ, Φ (M.center K)⟫ =
        ∑ σ ∈ M.cellFaces K, (q.2 σ - q.1 K) *
          ∫ _ in M.face σ, ⟪Φ (M.center K), M.outNormal K σ⟫ ∂μHE[d - 1] :=
      Finset.sum_congr rfl fun σ _ ↦ by
        rw [setIntegral_const, smul_eq_mul, M.faceMeasure_def, real_inner_comm (M.outNormal K σ)]
        ring
    rw [hface_id]; ring
  have hrep : ∫ x in Ω, (M.cellInterp q.1 x * divΦ x + ⟪M.consistentGrad q x, Φ x⟫) =
      (∑ K : M.Cell, ∫ x in M.cell K, ⟪M.cellConsistentGrad q K, Φ x - Φ (M.center K)⟫) +
        ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, (q.2 σ - q.1 K) *
          ∫ y in M.face σ, ⟪Φ (M.center K) - Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] := by
    rw [hsum_Ω]
    simp_rw [hcell_eq, Finset.sum_add_distrib]
    have hsub0 : (∑ K : M.Cell, ∑ σ ∈ M.cellFaces K,
          (q.2 σ - q.1 K) * ∫ _ in M.face σ, ⟪Φ (M.center K), M.outNormal K σ⟫ ∂μHE[d - 1]) +
        (∑ K : M.Cell, ∑ σ ∈ M.cellFaces K,
          q.1 K * ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1]) =
        ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, (q.2 σ - q.1 K) *
          ∫ y in M.face σ, ⟪Φ (M.center K) - Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] := by
      rw [← sub_zero (_ + _), ← sum_cell_face_outNormal_faceIntegral_eq_zero M hqExt (Φ := Φ),
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hi1 : IntegrableOn (fun _ ↦ ⟪Φ (M.center K), M.outNormal K σ⟫) (M.face σ) μHE[d - 1] :=
        integrableOn_const (M.euclideanHausdorffMeasure_face_lt_top σ).ne
      have hi2 : IntegrableOn (fun y ↦ ⟪Φ y, M.outNormal K σ⟫) (M.face σ) μHE[d - 1] :=
        integrableOn_face_of_continuous M σ (hΦ.continuous.inner continuous_const)
      have hsub_int : ∫ y in M.face σ, ⟪Φ (M.center K) - Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] =
          (∫ _ in M.face σ, ⟪Φ (M.center K), M.outNormal K σ⟫ ∂μHE[d - 1]) -
            ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] := by
        simp_rw [inner_sub_left]; exact integral_sub hi1 hi2
      rw [hsub_int]; ring
    rw [add_assoc, hsub0]
  have hpart1 : |∑ K : M.Cell, ∫ x in M.cell K, ⟪M.cellConsistentGrad q K, Φ x - Φ (M.center K)⟫| ≤
      L * M.meshSize * Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm q.1 q.2 := by
    have hterm (K : M.Cell) :
        |∫ x in M.cell K, ⟪M.cellConsistentGrad q K, Φ x - Φ (M.center K)⟫| ≤
          M.cellMeasure K * (L * M.meshSize * ‖M.cellConsistentGrad q K‖) := by
      have hK_fin : volume (M.cell K) < ⊤ :=
        (measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top
      have hint_in : IntegrableOn
          (fun x ↦ ‖⟪M.cellConsistentGrad q K, Φ x - Φ (M.center K)⟫‖) (M.cell K) volume :=
        (((continuous_const.inner
          (hΦ.continuous.sub continuous_const)).norm.continuousOn.integrableOn_compact
          (M.isCompact_closure_cell K)).mono_set subset_closure)
      refine abs_integral_le_integral_abs.trans
        ((setIntegral_mono_on hint_in
          (integrableOn_const (C := L * M.meshSize * ‖M.cellConsistentGrad q K‖) hK_fin.ne)
          (M.measurableSet_cell K) fun x hx ↦ ?_).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, M.cellMeasure_def]))
      have hdist : ‖x - M.center K‖ ≤ M.meshSize :=
        (dist_eq_norm x (M.center K) ▸ Metric.dist_le_diam_of_mem (M.cell_isBounded K) hx
          (M.center_mem K)).trans (M.diam_cell_le_meshSize K)
      calc ‖⟪M.cellConsistentGrad q K, Φ x - Φ (M.center K)⟫‖
          ≤ ‖M.cellConsistentGrad q K‖ * ‖Φ x - Φ (M.center K)‖ := norm_inner_le_norm _ _
        _ ≤ ‖M.cellConsistentGrad q K‖ * (L * ‖x - M.center K‖) :=
            mul_le_mul_of_nonneg_left (hLip x (M.center K)) (norm_nonneg _)
        _ ≤ ‖M.cellConsistentGrad q K‖ * (L * M.meshSize) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hL) (norm_nonneg _)
        _ = L * M.meshSize * ‖M.cellConsistentGrad q K‖ := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset M.Cell)
      (fun K ↦ Real.sqrt (M.cellMeasure K))
      (fun K ↦ Real.sqrt (M.cellMeasure K) * ‖M.cellConsistentGrad q K‖)
    have hsum_m : ∑ K : M.Cell, Real.sqrt (M.cellMeasure K) *
        (Real.sqrt (M.cellMeasure K) * ‖M.cellConsistentGrad q K‖) =
        ∑ K : M.Cell, M.cellMeasure K * ‖M.cellConsistentGrad q K‖ :=
      Finset.sum_congr rfl fun K _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (M.cellMeasure_pos K).le]
    have ha_sq : ∑ K : M.Cell, Real.sqrt (M.cellMeasure K) ^ 2 = volume.real Ω := by
      rw [Finset.sum_congr rfl fun K _ ↦ Real.sq_sqrt (M.cellMeasure_pos K).le,
        M.sum_cellMeasure_eq_volume_real]
    have hb_sq : ∑ K : M.Cell, (Real.sqrt (M.cellMeasure K) * ‖M.cellConsistentGrad q K‖) ^ 2 ≤
        (d : ℝ) * (M.discreteH1Norm q.1 q.2) ^ 2 := by
      calc _ = ∑ K : M.Cell, M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2 :=
            Finset.sum_congr rfl fun K _ ↦ by rw [mul_pow, Real.sq_sqrt (M.cellMeasure_pos K).le]
        _ = ∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2 :=
            (M.setIntegral_domain_norm_sq_consistentGrad q).symm
        _ ≤ _ := by simpa [M.discreteH1Norm_def, Real.sq_sqrt (M.discreteH1NormSq_nonneg q.1 q.2)]
            using M.consistentGrad_norm_sq_le q
    rw [hsum_m, ha_sq] at hcs
    have hcs_sqrt : ∑ K : M.Cell, M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ≤
        Real.sqrt (volume.real Ω) * Real.sqrt ((d : ℝ) * (M.discreteH1Norm q.1 q.2) ^ 2) := by
      rw [← Real.sqrt_mul measureReal_nonneg]
      exact (Real.sqrt_sq (Finset.sum_nonneg fun K _ ↦
        mul_nonneg (M.cellMeasure_pos K).le (norm_nonneg _))).symm.trans_le
        (Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left hb_sq measureReal_nonneg)))
    calc |∑ K : M.Cell, ∫ x in M.cell K, ⟪M.cellConsistentGrad q K, Φ x - Φ (M.center K)⟫|
        ≤ ∑ K : M.Cell, |∫ x in M.cell K, ⟪M.cellConsistentGrad q K, Φ x - Φ (M.center K)⟫| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ L * M.meshSize * ∑ K : M.Cell, M.cellMeasure K * ‖M.cellConsistentGrad q K‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K _ ↦ (hterm K).trans_eq (by ring)
      _ ≤ L * M.meshSize * (Real.sqrt (volume.real Ω) *
            Real.sqrt ((d : ℝ) * (M.discreteH1Norm q.1 q.2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_sqrt (mul_nonneg hL M.meshSize_pos.le)
      _ = L * M.meshSize * Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm q.1 q.2 := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (M.discreteH1Norm_nonneg q.1 q.2),
            Real.sqrt_mul (Nat.cast_nonneg d)]; ring
  have hpart2 : |∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, (q.2 σ - q.1 K) *
        ∫ y in M.face σ, ⟪Φ (M.center K) - Φ y, M.outNormal K σ⟫ ∂μHE[d - 1]| ≤
      L * M.meshSize * Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm q.1 q.2 := by
    have hterm (K : M.Cell) {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
        |(q.2 σ - q.1 K) *
          ∫ y in M.face σ, ⟪Φ (M.center K) - Φ y, M.outNormal K σ⟫ ∂μHE[d - 1]| ≤
          L * M.meshSize * (M.faceMeasure σ * |q.1 K - q.2 σ|) := by
      rw [abs_mul, abs_sub_comm (q.2 σ) (q.1 K)]
      have hint_f : IntegrableOn (fun y ↦ ‖⟪Φ (M.center K) - Φ y, M.outNormal K σ⟫‖)
          (M.face σ) μHE[d - 1] :=
        (integrableOn_face_of_continuous M σ
          ((continuous_const.sub hΦ.continuous).inner continuous_const)).norm
      have hint_bd : |∫ y in M.face σ, ⟪Φ (M.center K) - Φ y, M.outNormal K σ⟫ ∂μHE[d - 1]| ≤
          M.faceMeasure σ * (L * M.meshSize) := by
        refine abs_integral_le_integral_abs.trans
          ((setIntegral_mono_on hint_f
            (integrableOn_const (C := L * M.meshSize)
              (M.euclideanHausdorffMeasure_face_lt_top σ).ne)
            (M.measurableSet_face σ) fun y hy ↦ ?_).trans_eq
            (by rw [setIntegral_const, smul_eq_mul, M.faceMeasure_def]))
        calc ‖⟪Φ (M.center K) - Φ y, M.outNormal K σ⟫‖
            ≤ ‖Φ (M.center K) - Φ y‖ * ‖M.outNormal K σ‖ := norm_inner_le_norm _ _
          _ ≤ (L * ‖M.center K - y‖) * 1 := by
              rw [M.outNormal_norm K σ hK]
              exact mul_le_mul_of_nonneg_right (hLip (M.center K) y) zero_le_one
          _ ≤ L * M.meshSize := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (norm_sub_center_le_meshSize_of_mem_face M hK hy) hL
      calc |q.1 K - q.2 σ| * |∫ y in M.face σ, ⟪Φ (M.center K) - Φ y, M.outNormal K σ⟫ ∂μHE[d - 1]|
          ≤ |q.1 K - q.2 σ| * (M.faceMeasure σ * (L * M.meshSize)) :=
            mul_le_mul_of_nonneg_left hint_bd (abs_nonneg _)
        _ = L * M.meshSize * (M.faceMeasure σ * |q.1 K - q.2 σ|) := by ring
    calc |∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, (q.2 σ - q.1 K) *
          ∫ y in M.face σ, ⟪Φ (M.center K) - Φ y, M.outNormal K σ⟫ ∂μHE[d - 1]|
        ≤ ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, |(q.2 σ - q.1 K) *
            ∫ y in M.face σ, ⟪Φ (M.center K) - Φ y, M.outNormal K σ⟫ ∂μHE[d - 1]| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ L * M.meshSize *
            ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * |q.1 K - q.2 σ| := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun K _ ↦ Finset.sum_le_sum fun σ hK ↦ hterm K hK
      _ ≤ L * M.meshSize * (Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm q.1 q.2) :=
          mul_le_mul_of_nonneg_left (M.sum_cell_face_faceMeasure_mul_abs_sub_le q.1 q.2)
            (mul_nonneg hL M.meshSize_pos.le)
      _ = L * M.meshSize * Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm q.1 q.2 := by ring
  rw [hrep]
  refine (abs_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))

/-- Scalar directional form of `abs_setIntegral_cellInterp_div_add_consistentGrad_le` integrated
over all of `ℝ^d`: for any `φ ∈ C¹(ℝ^d; ℝ)` with `‖fderiv ℝ φ x‖ ≤ L` everywhere and
`v ∈ ℝ^d`,
`|\int_{\mathbb{R}^d} (\partial_v \varphi\, u_{\mathcal{T}} +
\varphi\,\langle \overline{\nabla}_{\mathcal{D}} q, v \rangle)\,dx|
\le 2 (L \|v\|) h_{\mathcal{T}} \sqrt{d\,\mathrm{vol}(\Omega)}\,\|q\|_{1,\mathcal{D}}`. -/
theorem abs_integral_cellInterp_lineDeriv_add_consistentGrad_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)
    {q : M.DiscreteSpace} (hqExt : M.IsDiscreteZeroDir q)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x, ‖fderiv ℝ φ x‖ ≤ L) (v : EuclideanSpace ℝ (Fin d)) :
    |∫ x : EuclideanSpace ℝ (Fin d),
        lineDeriv ℝ φ x v * M.cellInterp q.1 x + φ x * ⟪M.consistentGrad q x, v⟫| ≤
      2 * (L * ‖v‖) * M.meshSize * Real.sqrt ((d : ℝ) * volume.real Ω) *
        M.discreteH1Norm q.1 q.2 := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ φ x • v
  have hΦ : ContDiff ℝ 1 Φ := hφ.smul contDiff_const
  have hΦ_lip : ∀ x y, ‖Φ x - Φ y‖ ≤ (L * ‖v‖) * ‖x - y‖ := fun x y ↦ by
    have hmv : ‖φ x - φ y‖ ≤ L * ‖x - y‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hφ.differentiable one_ne_zero z) (fun z _ ↦ hLip z) (mem_univ y) (mem_univ x)
    rw [show Φ x - Φ y = (φ x - φ y) • v by simp [Φ, sub_smul], norm_smul]
    exact (mul_le_mul_of_nonneg_right hmv (norm_nonneg v)).trans_eq (by ring)
  have hres := abs_setIntegral_cellInterp_div_add_consistentGrad_le M hqExt hΦ
    (mul_nonneg hL (norm_nonneg v)) hΦ_lip
  have heq : ∫ x : EuclideanSpace ℝ (Fin d),
        lineDeriv ℝ φ x v * M.cellInterp q.1 x + φ x * ⟪M.consistentGrad q x, v⟫ =
      ∫ x in Ω, (M.cellInterp q.1 x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) +
        ⟪M.consistentGrad q x, Φ x⟫) := by
    rw [← integral_indicator₀ M.domain_nullMeasurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxΩ : x ∈ Ω
    · rw [indicator_of_mem hxΩ]
      have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
          lineDeriv ℝ φ x v := by
        let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
        rw [((hφ.differentiable one_ne_zero x).hasFDerivAt.smul_const v).fderiv,
          LinearMap.trace_eq_sum_inner _ b, (hφ.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
        simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
          inner_smul_right]
        conv_rhs => rw [← b.sum_repr' v, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      have hsc : ⟪M.consistentGrad q x, Φ x⟫ = φ x * ⟪M.consistentGrad q x, v⟫ := by
        simp [Φ, real_inner_smul_right]
      dsimp only; rw [htr, hsc, mul_comm (lineDeriv ℝ φ x v)]
    · rw [indicator_of_notMem hxΩ]
      simp [M.cellInterp_apply_of_not_mem q.1 fun K hxK ↦ hxΩ (M.cell_subset K hxK),
        M.consistentGrad_apply_of_not_mem q fun K hxK ↦ hxΩ (M.cell_subset K hxK)]
  rwa [heq]

end DiscreteIBP

/-! ### 4. Weak Convergence, $W^{1,2}$ / $W^{1,2}_0$ Identification, and Discrete Rellich -/

section DiscreteRellich

private lemma ae_of_ae_restrict_top {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} {p : α → Prop}
    (h : ∀ᵐ x ∂μ.restrict ((⊤ : Opens α) : Set α), p x) : ∀ᵐ x ∂μ, p x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma restrictL_mem_w1p0Submodule_of_ae_zero_compl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω' : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ' : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    (W : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2)
    (hW0 : ∀ᵐ z ∂volume, z ∉ (Ω' : Set (WithLp 2 (ℝ × E))) → W1p.value W z = 0) :
    W1p.restrictL le_top W ∈ w1p0Submodule volume Ω' 2 := by
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨hψ₀, hψ₀c, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ'.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ
  refine (W1p.mem_w1p0Submodule_iff_forall_lipschitzChartTrace_eq_zero ENNReal.ofNat_ne_top hchart
    hψ₀ hψ₀c hψ₀Ω hψ hM (fun i x _ ↦ hψM i x) (fun i x _ ↦ hgM i x) hs
    (fun x hx ↦ hsum x (subset_closure hx)) (W1p.restrictL le_top W)).mpr fun i ↦ ?_
  rw [W1p.lipschitzChartTrace_apply, ← W1p.mem_w1p0Submodule_iff_normalEpigraphTrace_eq_zero,
    ← W1p.normalEpigraphEquivL_mem_w1p0Submodule_iff (p := 2) ENNReal.ofNat_ne_top
      (hchart i).lipschitzWith]
  let Wψ : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
    W1p.contDiffSMul (ψ i) (hψ i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) W
  have hpre_top : ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
      (e i).symm ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by simp
  let We := W1p.compAffineIsometryEquivL (e i).symm hpre_top Wψ
  let φC : C(E, ℝ) := ⟨φ i, (hchart i).lipschitzWith.continuous⟩
  let Φ := graphFlattening (φC : E → ℝ) φC.continuous
  have hmp_Φ : MeasurePreserving Φ.symm volume volume :=
    measurePreserving_graphFlattening_symm (φC : E → ℝ) φC.continuous
  have hlip_symm : LipschitzWith (1 + L) Φ.symm :=
    lipschitzWith_graphFlattening_symm (hchart i).lipschitzWith
  have hpre_top_Φ : ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
      Φ.symm ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by simp
  let Wflat := W1p.compMeasurePreservingL (M := 1 + L) hmp_Φ hpre_top_Φ
    hlip_symm.locallyLipschitz.locallyLipschitzOn
    (fun _ _ ↦ by simpa using norm_fderiv_le_of_lipschitz ℝ hlip_symm) We
  have hpre_H : Φ.symm ⁻¹' (normalEpigraph φC : Set (WithLp 2 (ℝ × E))) =
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    rw [← Homeomorph.image_eq_preimage_symm, coe_normalEpigraph, graphFlattening_image_lt]
    ext z; exact (mem_normalHalfSpace 0 z).symm
  have hflat_ae : ∀ᵐ y ∂volume, W1p.value Wflat y = W1p.value We (Φ.symm y) :=
    ae_of_ae_restrict_top <| W1p.value_compMeasurePreservingL_ae (p := 2) (M := 1 + L)
      (U := ⊤) (V := ⊤) hmp_Φ hpre_top_Φ hlip_symm.locallyLipschitz.locallyLipschitzOn
      (fun _ _ ↦ by simpa using norm_fderiv_le_of_lipschitz ℝ hlip_symm) We
  have hWe_ae : ∀ᵐ y ∂volume, W1p.value We (Φ.symm y) = W1p.value Wψ ((e i).symm (Φ.symm y)) :=
    hmp_Φ.quasiMeasurePreserving.ae <| ae_of_ae_restrict_top <|
      W1p.value_compAffineIsometryEquivL_ae (e i).symm hpre_top Wψ
  have hWψ_ae : ∀ᵐ y ∂volume, W1p.value Wψ ((e i).symm (Φ.symm y)) =
      ψ i ((e i).symm (Φ.symm y)) • W1p.value W ((e i).symm (Φ.symm y)) :=
    hmp_Φ.quasiMeasurePreserving.ae <|
      (e i).symm.measurePreserving.quasiMeasurePreserving.ae <| ae_of_ae_restrict_top <|
        W1p.value_contDiffSMul_ae (hψ i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) W
  have hflat_eq : W1p.normalEpigraphEquivL (φ := φC) (hchart i).lipschitzWith
      (W1p.lipschitzChartLocalizeL (hchart i) (ψ i) (hψ i) (hM i)
        (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) (W1p.restrictL le_top W)) =
      W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) Wflat := by
    refine W1p.ext_value (Lp.ext ?_)
    have hmp_H : MeasurePreserving Φ.symm (volume.restrict (normalHalfSpace (E := E) 0))
        (volume.restrict (normalEpigraph φC)) := by
      have h1 := hmp_Φ.restrict_preimage (normalEpigraph φC).isOpen.measurableSet
      rwa [hpre_H] at h1
    have hres_W' := hmp_Φ.quasiMeasurePreserving.ae
      ((e i).symm.measurePreserving.quasiMeasurePreserving.ae
        ((ae_restrict_iff' Ω'.isOpen.measurableSet).mp (W1p.value_restrictL_ae le_top W)))
    filter_upwards [W1p.value_normalEpigraphEquivL_ae (φ := φC) (hchart i).lipschitzWith
        (W1p.lipschitzChartLocalizeL (hchart i) (ψ i) (hψ i) (hM i)
          (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) (W1p.restrictL le_top W)),
      hmp_H.quasiMeasurePreserving.ae
        (W1p.value_lipschitzChartLocalizeL_ae (hchart i) (hψ i) (hM i)
          (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) (W1p.restrictL le_top W)),
      ae_restrict_of_ae hres_W', W1p.value_restrictL_ae le_top Wflat,
      ae_restrict_of_ae hflat_ae, ae_restrict_of_ae hWe_ae, ae_restrict_of_ae hWψ_ae,
      ae_restrict_mem (normalHalfSpace (E := E) 0).isOpen.measurableSet]
      with y hy1 hy2 hyW hyr hyfl hyWe hyWψ hyH
    have hyΦ : Φ.symm y ∈ (normalEpigraph φC : Set (WithLp 2 (ℝ × E))) := by
      rw [← hpre_H] at hyH; exact hyH
    refine (hy1.trans hy2).trans (Eq.trans ?_ (hyr.trans (hyfl.trans (hyWe.trans hyWψ))).symm)
    by_cases hyΩ : (e i).symm (Φ.symm y) ∈ (Ω' : Set (WithLp 2 (ℝ × E)))
    · rw [indicator_of_mem hyΩ, hyW hyΩ, smul_eq_mul]
    · rw [indicator_of_notMem hyΩ]
      have hnot_cyl : (e i).symm (Φ.symm y) ∉ tsupport (ψ i) := fun hts ↦
        hyΩ (chartEpigraph_inter_tsupport_subset (hchart i) (hs i)
          ⟨mem_chartEpigraph.mpr (by
            simpa only [φC, ContinuousMap.coe_mk, AffineIsometryEquiv.apply_symm_apply] using
              (mem_normalEpigraph φC (Φ.symm y)).mp hyΦ), hts⟩)
      rw [image_eq_zero_of_notMem_tsupport hnot_cyl, zero_smul]
  rw [hflat_eq]
  refine W1p.restrictL_mem_w1p0Submodule_normalHalfSpace ENNReal.ofNat_ne_top 0 Wflat ?_
  filter_upwards [hflat_ae, hWe_ae, hWψ_ae,
    hmp_Φ.quasiMeasurePreserving.ae ((e i).symm.measurePreserving.quasiMeasurePreserving.ae hW0)]
    with y hy1 hy2 hy3 hy0 hy_not
  rw [hy1, hy2, hy3]
  by_cases hts : (e i).symm (Φ.symm y) ∈ tsupport (ψ i)
  · by_cases hyΩ : (e i).symm (Φ.symm y) ∈ (Ω' : Set (WithLp 2 (ℝ × E)))
    · exfalso
      have hcyl : Φ.symm y ∈ (normalEpigraph φC : Set (WithLp 2 (ℝ × E))) :=
        (mem_normalEpigraph φC (Φ.symm y)).mpr (by
          simpa [φC] using ((hchart i).mem_iff (hs i hts)).mp hyΩ)
      exact hy_not (show y ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) by
        rw [← hpre_H]; exact hcyl)
    · rw [hy0 hyΩ, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hts, zero_smul]

private lemma restrictL_compAffineIsometryEquivL_top {F F' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    [MeasurableSpace F'] [BorelSpace F']
    (g : F ≃ᵃⁱ[ℝ] F') {U : Opens F} {V : Opens F'}
    (hUV : (U : Set F) = g ⁻¹' (V : Set F'))
    (v : W1p (volume : Measure F') ⊤ 2) :
    W1p.restrictL (le_top : U ≤ ⊤)
        (W1p.compAffineIsometryEquivL g (U := ⊤) (V := ⊤) (by simp) v) =
      W1p.compAffineIsometryEquivL g hUV (W1p.restrictL (le_top : V ≤ ⊤) v) := by
  refine W1p.ext_value (Lp.ext ?_)
  have h1 := W1p.value_restrictL_ae (le_top : U ≤ ⊤)
    (W1p.compAffineIsometryEquivL g (U := ⊤) (V := ⊤) (by simp) v)
  have hle : volume.restrict (U : Set F) ≤ volume.restrict ((⊤ : Opens F) : Set F) :=
    Measure.restrict_mono (subset_univ _) le_rfl
  have h2 := (W1p.value_compAffineIsometryEquivL_ae g (U := ⊤) (V := ⊤) (by simp) v).filter_mono
    (ae_mono hle)
  have h3 := W1p.value_compAffineIsometryEquivL_ae g hUV (W1p.restrictL (le_top : V ≤ ⊤) v)
  have hmp : MeasurePreserving g (volume.restrict (U : Set F)) (volume.restrict (V : Set F')) := by
    have := g.measurePreserving.restrict_preimage V.isOpen.measurableSet
    rwa [← hUV] at this
  have h4 := hmp.quasiMeasurePreserving.ae (W1p.value_restrictL_ae (le_top : V ≤ ⊤) v)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, hx3, hx4]

private lemma restrictL_mem_w1p0Submodule_of_ae_zero_compl_iso {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {Ω : Opens F} {L : ℝ≥0}
    (hLD : (g '' (Ω : Set F)).IsLipschitzDomainWith L)
    (hbdd : Bornology.IsBounded (g '' (Ω : Set F)))
    (W : W1p (volume : Measure F) ⊤ 2)
    (hW0 : ∀ᵐ x ∂volume, x ∉ (Ω : Set F) → W1p.value W x = 0) :
    W1p.restrictL le_top W ∈ w1p0Submodule volume Ω 2 := by
  let Ω' : Opens (WithLp 2 (ℝ × E)) := ⟨g '' (Ω : Set F), g.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  let W' : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
    W1p.compAffineIsometryEquivL g.symm (U := ⊤) (V := ⊤) (by simp) W
  have hW'0 : ∀ᵐ y ∂volume, y ∉ (Ω' : Set (WithLp 2 (ℝ × E))) → W1p.value W' y = 0 := by
    have hval : W1p.value W' =ᵐ[volume] fun y ↦ W1p.value W (g.symm y) :=
      ae_of_ae_restrict_top (W1p.value_compAffineIsometryEquivL_ae g.symm (U := ⊤) (V := ⊤)
        (by simp) W)
    have hpull := g.symm.measurePreserving.quasiMeasurePreserving.ae hW0
    filter_upwards [hval, hpull] with y hy1 hy2 hyNot
    rw [hy1]
    exact hy2 fun hmem ↦ hyNot ⟨g.symm y, hmem, g.apply_symm_apply y⟩
  have hmem' : W1p.restrictL (le_top : Ω' ≤ ⊤) W' ∈ w1p0Submodule volume Ω' 2 :=
    restrictL_mem_w1p0Submodule_of_ae_zero_compl hLD hbdd W' hW'0
  have hpre : (Ω : Set F) = g ⁻¹' (Ω' : Set (WithLp 2 (ℝ × E))) := by
    ext x; exact g.injective.mem_set_image.symm
  have hmem := W1p.compAffineIsometryEquivL_mem_w1p0Submodule g hpre hmem'
  have heq : W1p.compAffineIsometryEquivL g hpre (W1p.restrictL (le_top : Ω' ≤ ⊤) W') =
      W1p.restrictL (le_top : Ω ≤ ⊤) W := by
    have hcomp : W1p.compAffineIsometryEquivL g (U := ⊤) (V := ⊤) (by simp) W' = W :=
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g.symm (by simp) (by simp) W
    rw [← restrictL_compAffineIsometryEquivL_top g hpre W', hcomp]
  rwa [heq] at hmem

private lemma restrictL_mem_w1p0Submodule_of_ae_zero_compl_euclid {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (W : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2)
    (hW0 : ∀ᵐ x ∂volume, x ∉ (Ω : Set (EuclideanSpace ℝ (Fin d))) → W1p.value W x = 0) :
    W1p.restrictL le_top W ∈ w1p0Submodule volume Ω 2 := by
  obtain ⟨L, hLD, hbdd⟩ := TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image
    hΩ hd
  exact restrictL_mem_w1p0Submodule_of_ae_zero_compl_iso
    (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv hLD hbdd W hW0

/-- Equivalence between convergence in `WeakSpace ℝ (Lp E 2 (volume.restrict Ω))` and
convergence of $L^2(\Omega)$-inner-product pairings against any `MemLp Ψ 2 (volume.restrict Ω)`. -/
theorem tendsto_toWeakSpace_L2_iff_forall_setIntegral_inner {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : ℕ → EuclideanSpace ℝ (Fin d) → E} (hf : ∀ m, MemLp (f m) 2 (volume.restrict Ω))
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : MemLp g 2 (volume.restrict Ω)) :
    Tendsto (fun m ↦ toWeakSpace ℝ (Lp E 2 (volume.restrict Ω)) ((hf m).toLp (f m)))
        atTop (𝓝 (toWeakSpace ℝ _ (hg.toLp g))) ↔
      ∀ Ψ : EuclideanSpace ℝ (Fin d) → E, MemLp Ψ 2 (volume.restrict Ω) →
        Tendsto (fun m ↦ ∫ x in Ω, ⟪f m x, Ψ x⟫) atTop (𝓝 (∫ x in Ω, ⟪g x, Ψ x⟫)) := by
  let μ := volume.restrict Ω
  constructor
  · intro h Ψ hΨ
    have hweak := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 h
      (InnerProductSpace.toDual ℝ (Lp E 2 μ) (hΨ.toLp Ψ))
    have heq_m (m : ℕ) :
        InnerProductSpace.toDual ℝ (Lp E 2 μ) (hΨ.toLp Ψ) ((hf m).toLp (f m)) =
          ∫ x in Ω, ⟪f m x, Ψ x⟫ := by
      rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
      exact integral_congr_ae <| ((hf m).coeFn_toLp.and hΨ.coeFn_toLp).mono fun x ⟨h1, h2⟩ ↦ by
        dsimp only; rw [h1, h2, real_inner_comm]
    have heq_lim :
        InnerProductSpace.toDual ℝ (Lp E 2 μ) (hΨ.toLp Ψ) (hg.toLp g) =
          ∫ x in Ω, ⟪g x, Ψ x⟫ := by
      rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
      exact integral_congr_ae <| (hg.coeFn_toLp.and hΨ.coeFn_toLp).mono fun x ⟨h1, h2⟩ ↦ by
        dsimp only; rw [h1, h2, real_inner_comm]
    rw [heq_lim] at hweak
    exact hweak.congr heq_m
  · intro h
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun Λ ↦ ?_
    let ψLp : Lp E 2 μ := (InnerProductSpace.toDual ℝ (Lp E 2 μ)).symm Λ
    have hΛ (u : Lp E 2 μ) : Λ u = ⟪ψLp, u⟫ := by
      have h1 := congrArg (fun φ : StrongDual ℝ (Lp E 2 μ) ↦ φ u)
        ((InnerProductSpace.toDual ℝ (Lp E 2 μ)).apply_symm_apply Λ)
      simpa only [ψLp, InnerProductSpace.toDual_apply_apply] using h1.symm
    have heq_m (m : ℕ) : ∫ x in Ω, ⟪f m x, (ψLp : EuclideanSpace ℝ (Fin d) → E) x⟫ =
        Λ ((hf m).toLp (f m)) := by
      rw [hΛ ((hf m).toLp (f m)), L2.inner_def]
      exact (integral_congr_ae <| ((hf m).coeFn_toLp).mono fun x hx ↦ by
        rw [hx, real_inner_comm]).symm
    have heq_lim : ∫ x in Ω, ⟪g x, (ψLp : EuclideanSpace ℝ (Fin d) → E) x⟫ = Λ (hg.toLp g) := by
      rw [hΛ (hg.toLp g), L2.inner_def]
      exact (integral_congr_ae <| (hg.coeFn_toLp).mono fun x hx ↦ by
        rw [hx, real_inner_comm]).symm
    simpa only [heq_lim] using (h (ψLp : EuclideanSpace ℝ (Fin d) → E) (Lp.memLp ψLp)).congr heq_m

/-- **$W^{1,2}$ and $W^{1,2}_0$ identification of weak discrete-gradient limits**: if a sequence
of polytopal meshes `M m` on `Ω` has `meshSize → 0`, `q m` satisfies `IsDiscreteZeroDir` and
uniformly bounded `discreteH1Norm`, `(M m).cellInterp (q m).1 → u` weakly in `L²(Ω)`, and
`(M m).consistentGrad (q m) → G` weakly in `L²(Ω)^d`, then `(u, G)` belongs to `W1p volume Ω 2`
(and to `w1p0Submodule volume Ω 2` whenever `IsBoundedLipschitzDomain (Ω : Set _)`). -/
theorem exists_w1p_of_tendsto_weak_consistentGrad {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (M : ℕ → PolytopalMesh d (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsize : Tendsto (fun m ↦ (M m).meshSize) atTop (𝓝 0))
    (q : ∀ m, (M m).DiscreteSpace) (hqExt : ∀ m, (M m).IsDiscreteZeroDir (q m))
    {C : ℝ} (hC : ∀ m, (M m).discreteH1Norm (q m).1 (q m).2 ≤ C)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u 2 (volume.restrict (Ω : Set _)))
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : MemLp G 2 (volume.restrict (Ω : Set _)))
    (hu_weak : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp ψ 2 (volume.restrict (Ω : Set _)) →
      Tendsto (fun m ↦ ∫ x in (Ω : Set _), ψ x * (M m).cellInterp (q m).1 x) atTop
        (𝓝 (∫ x in (Ω : Set _), ψ x * u x)))
    (hG_weak : ∀ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      MemLp Ψ 2 (volume.restrict (Ω : Set _)) →
      Tendsto (fun m ↦ ∫ x in (Ω : Set _), ⟪(M m).consistentGrad (q m) x, Ψ x⟫) atTop
        (𝓝 (∫ x in (Ω : Set _), ⟪G x, Ψ x⟫))) :
    ∃ W : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2,
      W1p.value W =ᵐ[volume] (Ω : Set _).indicator u ∧
      W1p.gradient W =ᵐ[volume] (Ω : Set _).indicator G ∧
      let c : W1p volume Ω 2 := W1p.restrictL le_top W
      W1p.value c =ᵐ[volume.restrict (Ω : Set _)] u ∧
      W1p.gradient c =ᵐ[volume.restrict (Ω : Set _)] G ∧
      (IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        c ∈ w1p0Submodule volume Ω 2) := by
  let uExt := (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator u
  let GExt := (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator G
  have huExt : MemLp uExt 2 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hu
  have hGExt : MemLp GExt 2 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hG
  have hDExt : MemLp (fun x ↦ innerSL ℝ (GExt x)) 2 volume :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hGExt
  have hweak : HasWeakFDerivOn volume ⊤ uExt (fun x ↦ innerSL ℝ (GExt x)) := by
    refine hasWeakFDerivOn_iff.mpr fun v ↦ hasWeakLineDerivOn_iff_testFunction.mpr ?_
    have hu_loc : LocallyIntegrableOn uExt (⊤ : Opens (EuclideanSpace ℝ (Fin d))) volume :=
      (huExt.locallyIntegrable one_le_two).locallyIntegrableOn _
    have hGv_loc : LocallyIntegrableOn (fun x ↦ innerSL ℝ (GExt x) v)
        (⊤ : Opens (EuclideanSpace ℝ (Fin d))) volume :=
      ((by simpa only [innerSL_apply_apply] using hGExt.inner_const v :
        MemLp (fun x ↦ innerSL ℝ (GExt x) v) 2 volume).locallyIntegrable
        one_le_two).locallyIntegrableOn _
    refine ⟨inferInstance, hu_loc, hGv_loc, fun φ ↦ ?_⟩
    have hφ1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin d) → ℝ) := φ.contDiff.of_le (by simp)
    obtain ⟨L, hL_bd⟩ := (hφ1.continuous_fderiv one_ne_zero).norm.bounded_above_of_compact_support
      (φ.hasCompactSupport.fderiv ℝ).norm
    let L₀ := max L 0
    have hL₀ : 0 ≤ L₀ := le_max_right L 0
    have hLip : ∀ x, ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ L₀ := fun x ↦
      (Real.norm_of_nonneg (norm_nonneg _)).symm.trans_le ((hL_bd x).trans (le_max_left L 0))
    have hline_eq : (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v) =
        fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v :=
      funext fun x ↦ (hφ1.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    have hline_cont : Continuous (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v) := by
      rw [hline_eq]; exact (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hline_cpt :
        HasCompactSupport (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v) := by
      rw [hline_eq]; exact φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v
    have hline_mem := (hline_cont.memLp_of_hasCompactSupport (p := 2) (μ := volume)
      hline_cpt).restrict (Ω : Set _)
    have hΨ_mem : MemLp (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • v) 2
        (volume.restrict (Ω : Set _)) :=
      ((φ.continuous.smul continuous_const).memLp_of_hasCompactSupport (p := 2)
        (μ := volume) φ.hasCompactSupport.smul_right).restrict (Ω : Set _)
    have hlim_u : Tendsto (fun m ↦ ∫ x : EuclideanSpace ℝ (Fin d),
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * (M m).cellInterp (q m).1 x)
        atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin d),
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * uExt x)) := by
      have heq_m (m : ℕ) : ∫ x : EuclideanSpace ℝ (Fin d),
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * (M m).cellInterp (q m).1 x =
          ∫ x in (Ω : Set _),
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * (M m).cellInterp (q m).1 x := by
        rw [← integral_indicator₀ (M m).domain_nullMeasurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxΩ : x ∈ (Ω : Set _)
        · rw [indicator_of_mem hxΩ]
        · rw [indicator_of_notMem hxΩ]
          dsimp only
          rw [(M m).cellInterp_apply_of_not_mem (q m).1 fun K hxK ↦ hxΩ ((M m).cell_subset K hxK),
            mul_zero]
      have heq_lim : ∫ x : EuclideanSpace ℝ (Fin d),
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * uExt x =
          ∫ x in (Ω : Set _), lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * u x := by
        rw [← integral_indicator₀ Ω.isOpen.measurableSet.nullMeasurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxΩ : x ∈ (Ω : Set _) <;> simp [uExt, hxΩ]
      simp_rw [heq_m, heq_lim]; exact hu_weak _ hline_mem
    have hlim_G : Tendsto (fun m ↦ ∫ x : EuclideanSpace ℝ (Fin d),
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪(M m).consistentGrad (q m) x, v⟫)
        atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin d),
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪GExt x, v⟫)) := by
      have heq_m (m : ℕ) : ∫ x : EuclideanSpace ℝ (Fin d),
            (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪(M m).consistentGrad (q m) x, v⟫ =
          ∫ x in (Ω : Set _),
            ⟪(M m).consistentGrad (q m) x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • v⟫ := by
        rw [← integral_indicator₀ (M m).domain_nullMeasurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxΩ : x ∈ (Ω : Set _)
        · rw [indicator_of_mem hxΩ, real_inner_smul_right]
        · rw [indicator_of_notMem hxΩ]
          dsimp only
          rw [(M m).consistentGrad_apply_of_not_mem (q m) fun K hxK ↦ hxΩ ((M m).cell_subset K hxK)]
          simp
      have heq_lim : ∫ x : EuclideanSpace ℝ (Fin d),
            (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪GExt x, v⟫ =
          ∫ x in (Ω : Set _), ⟪G x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • v⟫ := by
        rw [← integral_indicator₀ Ω.isOpen.measurableSet.nullMeasurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxΩ : x ∈ (Ω : Set _) <;> simp [GExt, hxΩ, real_inner_smul_right]
      simp_rw [heq_m, heq_lim]; exact hG_weak _ hΨ_mem
    have hsum_lim : Tendsto (fun m ↦ ∫ x : EuclideanSpace ℝ (Fin d),
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * (M m).cellInterp (q m).1 x +
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪(M m).consistentGrad (q m) x, v⟫)
        atTop (𝓝 ((∫ x : EuclideanSpace ℝ (Fin d),
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * uExt x) +
          ∫ x : EuclideanSpace ℝ (Fin d), (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪GExt x, v⟫)) := by
      refine (hlim_u.add hlim_G).congr fun m ↦ ?_
      have hint1 := (hline_cont.memLp_of_hasCompactSupport (p := 2) (μ := volume)
        hline_cpt).integrable_mul ((M m).memLp_cellInterp (q m).1 2 le_rfl)
      have hint2 := (φ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
        φ.hasCompactSupport).integrable_mul
          (((M m).memLp_consistentGrad (q m) 2 le_rfl).inner_const v)
      exact (integral_add hint1 hint2).symm
    let K_res : ℝ := 2 * (L₀ * ‖v‖) *
      Real.sqrt ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        (Ω : Set (EuclideanSpace ℝ (Fin d)))) * C
    have habs_lim : Tendsto (fun m ↦ |∫ x : EuclideanSpace ℝ (Fin d),
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * (M m).cellInterp (q m).1 x +
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪(M m).consistentGrad (q m) x, v⟫|)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) (by simpa using hsize.const_mul K_res)
      refine (abs_integral_cellInterp_lineDeriv_add_consistentGrad_le (M m) (hqExt m)
        hφ1 hL₀ hLip v).trans ?_
      have hfac : 0 ≤ 2 * (L₀ * ‖v‖) * (M m).meshSize *
          Real.sqrt ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
            (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (M m).meshSize_pos.le)
          (Real.sqrt_nonneg _)
      exact (mul_le_mul_of_nonneg_left (hC m) hfac).trans_eq (by dsimp [K_res]; ring)
    have hzero_sum : (∫ x : EuclideanSpace ℝ (Fin d),
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * uExt x) +
          ∫ x : EuclideanSpace ℝ (Fin d), (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪GExt x, v⟫ = 0 :=
      abs_eq_zero.1 (tendsto_nhds_unique hsum_lim.abs habs_lim)
    simp only [smul_eq_mul, innerSL_apply_apply]; linarith
  have htop_eq : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  obtain ⟨W, hWv', hWg'⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn (p := 2)
    (by rwa [htop_eq]) (by rwa [htop_eq]) (by simpa only [htop_eq] using hweak)
  have hWv : W1p.value W =ᵐ[volume] uExt := ae_of_ae_restrict_top hWv'
  have hWg : W1p.gradient W =ᵐ[volume] GExt := by
    filter_upwards [ae_of_ae_restrict_top hWg'] with x hx
    rw [hx]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact ContinuousLinearMap.ext fun w ↦ by
      rw [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  let c : W1p volume Ω 2 := W1p.restrictL le_top W
  have hc_val : W1p.value c =ᵐ[volume.restrict (Ω : Set _)] u := by
    filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) W, ae_restrict_of_ae hWv,
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hx
    dsimp only [uExt] at h2
    rw [h1, h2, indicator_of_mem hx]
  have hc_grad : W1p.gradient c =ᵐ[volume.restrict (Ω : Set _)] G := by
    filter_upwards [W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) W, ae_restrict_of_ae hWg,
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hx
    dsimp only [GExt] at h2
    rw [h1, h2, indicator_of_mem hx]
  have hc_zero : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      c ∈ w1p0Submodule volume Ω 2 := fun hLip ↦ by
    refine restrictL_mem_w1p0Submodule_of_ae_zero_compl_euclid (M 0).dim_pos hLip W ?_
    filter_upwards [hWv] with x hx hxΩ
    dsimp only [uExt] at hx
    rw [hx, indicator_of_notMem hxΩ]
  exact ⟨W, hWv, hWg, hc_val, hc_grad, hc_zero⟩

/-- **Discrete Rellich compactness**: let `Ω ⊆ ℝ^d` (`d ≥ 1`) be a bounded open set and `M m` a
sequence of polytopal meshes on `Ω` with `h_{T_m} → 0` and uniform interior face ratio
`d_{Kσ} / d_{Lσ} ≤ θ`. For any sequence `q m` with `IsDiscreteZeroDir` and uniformly bounded
discrete $H^1$ norm `‖q m‖_{1,D} ≤ C`, there exist `c ∈ W^{1,2}(Ω)` (with `c ∈ W^{1,2}_0(Ω)`
whenever `Ω` is a bounded Lipschitz domain) and a strictly increasing subsequence `φ : ℕ → ℕ` such
that:
1. `(M (φ m)).cellInterp (q (φ m)).1 → c` strongly in `L^r(Ω)` for every `r ∈ [1, ∞)` when
   `d ≤ 2` and every `r ∈ [1, 2d/(d - 2))` when `d ≥ 3`;
2. `(M (φ m)).consistentGrad (q (φ m)) → ∇c` weakly in `L^2(Ω)^d`. -/
theorem discrete_rellich_compactness {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (M : ℕ → PolytopalMesh d (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsize : Tendsto (fun m ↦ (M m).meshSize) atTop (𝓝 0))
    {θ C : ℝ} (hθ0 : 0 < θ)
    (hθ : ∀ m, ∀ σ ∈ (M m).intFaces, (M m).intFaceRatio σ ≤ θ)
    (q : ∀ m, (M m).DiscreteSpace)
    (hqExt : ∀ m, (M m).IsDiscreteZeroDir (q m))
    (hC : ∀ m, (M m).discreteH1Norm (q m).1 (q m).2 ≤ C) :
    ∃ (c : W1p volume Ω 2) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        c ∈ w1p0Submodule volume Ω 2) ∧
      (∀ r : ℝ,
        ((d ≤ 2 ∧ 1 ≤ r) ∨ (3 ≤ d ∧ 1 ≤ r ∧ r < 2 * (d : ℝ) / ((d : ℝ) - 2))) →
        Tendsto (fun m ↦ eLpNorm
            (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - W1p.value c x)
            (ENNReal.ofReal r) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
          atTop (𝓝 0)) ∧
      Tendsto (fun m ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
          (((M (φ m)).memLp_consistentGrad (q (φ m)) 2 Measure.restrict_le_self).toLp _))
        atTop (𝓝 (toWeakSpace ℝ _ (W1p.gradient c))) := by
  obtain ⟨c_full, φ₁, hφ₁_mono, -, hφ₁_lim⟩ :=
    exists_subseq_tendsto_cellInterp_two M hθ0 hθ q hqExt hC
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let gLp : ℕ → Lp (EuclideanSpace ℝ (Fin d)) 2 μ := fun m ↦
    ((M (φ₁ m)).memLp_consistentGrad (q (φ₁ m)) 2 Measure.restrict_le_self).toLp _
  have hC_nonneg : 0 ≤ C := ((M 0).discreteH1Norm_nonneg (q 0).1 (q 0).2).trans (hC 0)
  let R : ℝ := Real.sqrt d * C
  have hg_ball : ∀ m, gLp m ∈ closedBall (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) R := fun m ↦ by
    rw [mem_closedBall_zero_iff, Lp.norm_def]
    have heLp : eLpNorm (gLp m) 2 μ ≤ ENNReal.ofReal R := by
      rw [eLpNorm_congr_ae ((M (φ₁ m)).memLp_consistentGrad (q (φ₁ m)) 2
        Measure.restrict_le_self).coeFn_toLp]
      exact (eLpNorm_consistentGrad_le (M (φ₁ m)) (q (φ₁ m))).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hC (φ₁ m)) (Real.sqrt_nonneg d)))
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ R)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
  have hSurj : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 μ)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
  obtain ⟨-, ⟨G_lp, _, rfl⟩, ψ, hψ_mono, hψ_lim⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hSurj 0 R))
      (x := fun m ↦ toWeakSpace ℝ _ (gLp m)) fun m ↦ ⟨gLp m, hg_ball m, rfl⟩
  let φ : ℕ → ℕ := φ₁ ∘ ψ
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hψ_mono
  have hu_lim : Tendsto (fun m ↦ eLpNorm
      (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - c_full x) 2 volume) atTop (𝓝 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.1 (hφ₁_lim.comp hψ_mono.tendsto_atTop)
    have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    rw [ENNReal.ofReal_zero] at h0
    refine h0.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (((M (φ m)).memLp_cellInterp (q (φ m)).1 2 le_rfl).toLp _) c_full,
      ((M (φ m)).memLp_cellInterp (q (φ m)).1 2 le_rfl).coeFn_toLp] with x h1 h2
    dsimp only [φ, Function.comp_apply] at h1 h2 ⊢
    rw [h1, Pi.sub_apply, h2]
  have hu_lim_Ω : Tendsto (fun m ↦ eLpNorm
      (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - c_full x) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim (fun _ ↦ bot_le)
      (fun m ↦ eLpNorm_mono_measure _ (Measure.restrict_le_self : μ ≤ volume))
  have hu_weak : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 2 μ →
      Tendsto (fun m ↦ ∫ x in (Ω : Set _), f x * (M (φ m)).cellInterp (q (φ m)).1 x)
        atTop (𝓝 (∫ x in (Ω : Set _), f x * c_full x)) := fun f hf ↦ by
    have hres_lim : Tendsto (fun m ↦
        |(∫ x in (Ω : Set _), f x * (M (φ m)).cellInterp (q (φ m)).1 x) -
          ∫ x in (Ω : Set _), f x * c_full x|) atTop (𝓝 0) := by
      have hf_norm : Tendsto (fun m ↦ ‖hf.toLp f‖ *
          ‖((M (φ m)).memLp_cellInterp (q (φ m)).1 2 le_rfl).toLp _ - c_full‖) atTop (𝓝 0) := by
        have h := (tendsto_iff_norm_sub_tendsto_zero.1
          (hφ₁_lim.comp hψ_mono.tendsto_atTop)).const_mul ‖hf.toLp f‖
        rwa [mul_zero] at h
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hf_norm
      have hi1 : IntegrableOn (fun x ↦ f x * (M (φ m)).cellInterp (q (φ m)).1 x)
          (Ω : Set _) volume :=
        hf.integrable_mul ((M (φ m)).memLp_cellInterp (q (φ m)).1 2 Measure.restrict_le_self)
      have hi2 : IntegrableOn (fun x ↦ f x * c_full x) (Ω : Set _) volume :=
        hf.integrable_mul ((Lp.memLp c_full).restrict _)
      rw [← integral_sub hi1 hi2]
      have hsub_fn : (fun x ↦ f x * (M (φ m)).cellInterp (q (φ m)).1 x - f x * c_full x) =
          fun x ↦ f x * ((M (φ m)).cellInterp (q (φ m)).1 x - c_full x) := by ext x; ring
      rw [hsub_fn]
      have hdiff_mem : MemLp (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - c_full x) 2 μ :=
        ((M (φ m)).memLp_cellInterp (q (φ m)).1 2 Measure.restrict_le_self).sub
          ((Lp.memLp c_full).restrict _)
      have hinner_eq : ∫ x in (Ω : Set _), f x * ((M (φ m)).cellInterp (q (φ m)).1 x - c_full x) =
          ⟪hf.toLp f, hdiff_mem.toLp _⟫ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp, hdiff_mem.coeFn_toLp] with x h1 h2
        rw [h1, h2, real_inner_comm]; rfl
      rw [hinner_eq]
      refine (abs_real_inner_le_norm (hf.toLp f) (hdiff_mem.toLp _)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      have hle : eLpNorm (hdiff_mem.toLp _) 2 μ ≤
          eLpNorm (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - c_full x) 2 volume := by
        rw [eLpNorm_congr_ae hdiff_mem.coeFn_toLp]
        exact eLpNorm_mono_measure _ Measure.restrict_le_self
      refine hle.trans (le_of_eq (eLpNorm_congr_ae ?_))
      filter_upwards [Lp.coeFn_sub (((M (φ m)).memLp_cellInterp (q (φ m)).1 2 le_rfl).toLp _)
        c_full, ((M (φ m)).memLp_cellInterp (q (φ m)).1 2 le_rfl).coeFn_toLp] with x h1 h2
      dsimp only [φ, Function.comp_apply] at h1 h2 ⊢
      rw [h1, Pi.sub_apply, h2]
    exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 hres_lim)
  have hG_weak : ∀ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), MemLp Ψ 2 μ →
      Tendsto (fun m ↦ ∫ x in (Ω : Set _), ⟪(M (φ m)).consistentGrad (q (φ m)) x, Ψ x⟫)
        atTop (𝓝 (∫ x in (Ω : Set _), ⟪G_lp x, Ψ x⟫)) := by
    have hiff := (tendsto_toWeakSpace_L2_iff_forall_setIntegral_inner
      (fun m ↦ (M (φ m)).memLp_consistentGrad (q (φ m)) 2 Measure.restrict_le_self)
      (Lp.memLp G_lp)).1
    have hG_eq : (Lp.memLp G_lp).toLp G_lp = G_lp := Lp.ext (Lp.memLp G_lp).coeFn_toLp
    rw [hG_eq] at hiff
    exact hiff hψ_lim
  obtain ⟨W, _, _, hc_val, hc_grad, hc_zero_w1p⟩ :=
    exists_w1p_of_tendsto_weak_consistentGrad (fun m ↦ M (φ m)) (hsize.comp hφ_mono.tendsto_atTop)
      (fun m ↦ q (φ m)) (fun m ↦ hqExt (φ m)) (fun m ↦ hC (φ m))
      ((Lp.memLp c_full).restrict (Ω : Set _)) (Lp.memLp G_lp) hu_weak hG_weak
  let c : W1p volume Ω 2 := W1p.restrictL le_top W
  have hc_sub : ∀ r : ℝ,
      ((d ≤ 2 ∧ 1 ≤ r) ∨ (3 ≤ d ∧ 1 ≤ r ∧ r < 2 * (d : ℝ) / ((d : ℝ) - 2))) →
      Tendsto (fun m ↦ eLpNorm
          (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - W1p.value c x)
          (ENNReal.ofReal r) μ) atTop (𝓝 0) := by
    intro r hr
    refine (tendsto_subcritical_eLpNorm_of_tendsto_L2 M hθ0 hθ q hqExt hC
      (Lp.aestronglyMeasurable c_full).restrict hu_lim_Ω hr).congr fun m ↦ eLpNorm_congr_ae ?_
    filter_upwards [hc_val] with x hx; rw [hx]
  have hgrad_eq : W1p.gradient c = G_lp := Lp.ext hc_grad
  refine ⟨c, φ, hφ_mono, hc_zero_w1p, hc_sub, ?_⟩
  rw [hgrad_eq]
  exact hψ_lim

/-- Integral and inner-product form of `discrete_rellich_compactness`: extracts `c ∈ W^{1,2}(Ω)`
(and `c ∈ W^{1,2}_0(Ω)` for bounded Lipschitz `Ω`) and a subsequence `φ` with
`∫_Ω |u_{T_{φ(m)}} - c|^r → 0` for all subcritical `r` and
`∫_Ω ⟪∇_{D_{φ(m)}} q_{φ(m)}, Ψ⟫ → ∫_Ω ⟪∇c, Ψ⟫` for all `Ψ ∈ L²(Ω)^d`. -/
theorem discrete_rellich_compactness_integral {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (M : ℕ → PolytopalMesh d (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsize : Tendsto (fun m ↦ (M m).meshSize) atTop (𝓝 0))
    {θ C : ℝ} (hθ0 : 0 < θ)
    (hθ : ∀ m, ∀ σ ∈ (M m).intFaces, (M m).intFaceRatio σ ≤ θ)
    (q : ∀ m, (M m).DiscreteSpace)
    (hqExt : ∀ m, (M m).IsDiscreteZeroDir (q m))
    (hC : ∀ m, (M m).discreteH1Norm (q m).1 (q m).2 ≤ C) :
    ∃ (c : W1p volume Ω 2) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        c ∈ w1p0Submodule volume Ω 2) ∧
      (∀ r : ℝ,
        ((d ≤ 2 ∧ 1 ≤ r) ∨ (3 ≤ d ∧ 1 ≤ r ∧ r < 2 * (d : ℝ) / ((d : ℝ) - 2))) →
        Tendsto (fun m ↦ ∫ x in (Ω : Set _),
            |(M (φ m)).cellInterp (q (φ m)).1 x - W1p.value c x| ^ r)
          atTop (𝓝 0)) ∧
      (∀ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        MemLp Ψ 2 (volume.restrict (Ω : Set _)) →
        Tendsto (fun m ↦ ∫ x in (Ω : Set _), ⟪(M (φ m)).consistentGrad (q (φ m)) x, Ψ x⟫)
          atTop (𝓝 (∫ x in (Ω : Set _), ⟪W1p.gradient c x, Ψ x⟫))) := by
  obtain ⟨c, φ, hφ_mono, hc_zero, hc_Lp, hgrad_weak⟩ :=
    discrete_rellich_compactness M hsize hθ0 hθ q hqExt hC
  refine ⟨c, φ, hφ_mono, hc_zero, fun r hr ↦ ?_, ?_⟩
  · have hr_pos : 0 < r := by rcases hr with ⟨_, h⟩ | ⟨_, h, _⟩ <;> linarith
    have heLp := hc_Lp r hr
    have hrpow : Tendsto (fun m ↦ (eLpNorm
        (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - W1p.value c x)
        (ENNReal.ofReal r) (volume.restrict (Ω : Set _))) ^ r) atTop (𝓝 0) := by
      have h := ((ENNReal.continuous_rpow_const (y := r)).tendsto (0 : ℝ≥0∞)).comp heLp
      rwa [ENNReal.zero_rpow_of_pos hr_pos] at h
    have hlint (m : ℕ) : (eLpNorm (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - W1p.value c x)
          (ENNReal.ofReal r) (volume.restrict (Ω : Set _))) ^ r =
        ∫⁻ x in (Ω : Set _), ‖(M (φ m)).cellInterp (q (φ m)).1 x - W1p.value c x‖ₑ ^ r := by
      rw [show (fun x ↦ (M (φ m)).cellInterp (q (φ m)).1 x - W1p.value c x) =
            (M (φ m)).cellInterp (q (φ m)).1 - W1p.value c from rfl,
        eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hr_pos).ne' ENNReal.ofReal_ne_top
          (((M (φ m)).aestronglyMeasurable_cellInterp (q (φ m)).1 _).sub
            (Lp.aestronglyMeasurable (W1p.value c))),
        eLpNorm', ENNReal.toReal_ofReal hr_pos.le, one_div, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ hr_pos.ne', ENNReal.rpow_one]
      simp only [Pi.sub_apply]
    simp_rw [hlint] at hrpow
    have hev_fin : ∀ᶠ m in atTop, ∫⁻ x in (Ω : Set _),
        ‖(M (φ m)).cellInterp (q (φ m)).1 x - W1p.value c x‖ₑ ^ r < ⊤ :=
      (tendsto_order.1 hrpow).2 1 one_pos |>.mono fun _ hm ↦ hm.trans ENNReal.one_lt_top
    have htoReal : Tendsto (fun m ↦ (∫⁻ x in (Ω : Set _),
        ‖(M (φ m)).cellInterp (q (φ m)).1 x - W1p.value c x‖ₑ ^ r).toReal) atTop (𝓝 0) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hrpow
    refine htoReal.congr' ?_
    filter_upwards [hev_fin] with m hm
    have hint : IntegrableOn (fun x ↦ |(M (φ m)).cellInterp (q (φ m)).1 x - W1p.value c x| ^ r)
        (Ω : Set _) volume := by
      refine ⟨(((M (φ m)).aestronglyMeasurable_cellInterp (q (φ m)).1 _).sub
        (Lp.aestronglyMeasurable (W1p.value c))).norm.aemeasurable.pow_const r
        |>.aestronglyMeasurable, ?_⟩
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x ↦ ?_)) hm
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le, Real.eNorm_eq_ofReal_abs]
    have hlint_eq : ∫⁻ x in (Ω : Set _),
        ‖(M (φ m)).cellInterp (q (φ m)).1 x - W1p.value c x‖ₑ ^ r =
        ∫⁻ x in (Ω : Set _),
          ENNReal.ofReal (|(M (φ m)).cellInterp (q (φ m)).1 x - W1p.value c x| ^ r) :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
    rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  · exact (tendsto_toWeakSpace_L2_iff_forall_setIntegral_inner
      (fun m ↦ (M (φ m)).memLp_consistentGrad (q (φ m)) 2 Measure.restrict_le_self)
      (Lp.memLp (W1p.gradient c))).1 (by
        have hEq : (Lp.memLp (W1p.gradient c)).toLp (W1p.gradient c) = W1p.gradient c :=
          Lp.ext (Lp.memLp (W1p.gradient c)).coeFn_toLp
        rwa [hEq])

end DiscreteRellich

end PaperLib.NumericalAnalysis.HybridMimetic
