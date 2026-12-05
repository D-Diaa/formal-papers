module

public import PaperLib.RepresentationTheory.Compact.ClassFunction
public import PaperLib.RepresentationTheory.Compact.GelfandPair
public import PaperLib.RepresentationTheory.Compact.HausdorffYoung.Schatten
public import PaperLib.RepresentationTheory.Continuous.CompactLieMollifier
public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.PeterWeyl
public import PaperLib.RepresentationTheory.SU2.FrobeniusSchur
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.RepresentationTheory.Compact.Convolution

import PaperLib.RepresentationTheory.SU2.ClebschGordan
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.RepresentationTheory.SU2.Weyl.Integration

/-!
# Invariant Heat Kernels on Compact Groups and Spherical Projections

Bi-invariant spectral heat kernels and convolution semigroups on compact topological groups over
`TauCeti`'s unitary Peter–Weyl skeleton (`TauCeti.IrrepModel`, `TauCeti.IsIrrepSkeleton`,
`TauCeti.convolutionOperator`, `TauCeti.continuousConv`), together with $K$-spherical heat
projections over closed subgroups and witnesses on $S^1$ and $\mathrm{SU}(2)$.

## Main declarations

* `ContRepresentation.invariantHeatTerm`, `invariantHeatKernel`, `invariantHeatKernelC`,
  `invariantHeatLp`, `invariantHeatOperator`: spectral heat kernel and semigroup.
* `ContRepresentation.invariantHeatKernel_conj`, `invariantHeatKernel_inv`,
  `invariantHeatKernel_one_re_pos`, `isSelfAdjoint_invariantHeatOperator`: symmetry & positivity.
* `ContRepresentation.fourierOp_invariantHeatKernelC`, `invariantHeatOperator_add`,
  `invariantHeatOperator_eq_peterWeylMultiplier`, `invariantHeatKernel_conv_eq_add`,
  `tendsto_invariantHeatOperator_zero_right`: Fourier multiplier, semigroup, strong continuity.
* `ContRepresentation.integral_invariantHeatKernel_eq_one`, `invariantHeatTimeDeriv`,
  `hasDerivAt_invariantHeatKernel`: unit Haar mass and spectral heat equation.
* `ContRepresentation.sphericalTraceCharacter`, `sphericalHeatKernel`, `sphericalHeatKernelC`,
  `sphericalHeatOperator`, `sphericalHeatOperator_add`: $K$-spherical heat semigroup.
* `ContRepresentation.circleSpectrum`, `circleHeatKernel`, `su2CasimirSpectrum`,
  `su2HeatKernel`: witnesses on $S^1 = \mathrm{Multiplicative}(\mathrm{AddCircle}\,1)$ and
  $\mathrm{SU}(2)$.
-/

public section

open Filter MeasureTheory TauCeti Topology
open scoped ENNReal InnerProductSpace

namespace ContRepresentation

section PrivateUtilities

private lemma clm_id_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Nontrivial V] :
    ContinuousLinearMap.id ℂ V ≠ 0 := fun h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : V); exact hv (by simpa using DFunLike.congr_fun h v)

private lemma sum_fin_eq_one_eval {E : Type*} [AddCommMonoid E] {n : ℕ} (hn : n = 1)
    (f : Fin n → E) : ∑ i : Fin n, f i = f ⟨0, hn ▸ zero_lt_one⟩ :=
  Finset.sum_eq_single ⟨0, hn ▸ zero_lt_one⟩
    (fun j _ hj ↦ absurd (Fin.ext (by have := j.isLt; omega)) hj) (by simp)

private lemma mul_exp_neg_le_inv_mul_exp {a s x : ℝ} (ha : 0 < a) (hs : 2 * a ≤ s)
    (hx : 0 ≤ x) : x * Real.exp (-s * x) ≤ a⁻¹ * Real.exp (-a * x) := by
  have hx1 : x * Real.exp (-a * x) ≤ a⁻¹ := by
    by_cases hx0 : x = 0
    · subst hx0; simp [ha.le]
    · have hax : 0 < a * x := mul_pos ha (lt_of_le_of_ne hx (Ne.symm hx0))
      have h1 : a * x ≤ Real.exp (a * x) := by linarith [Real.add_one_le_exp (a * x)]
      rw [neg_mul, Real.exp_neg]
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ hax h1) hx).trans_eq
        (by rw [mul_inv, mul_comm a⁻¹ x⁻¹, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul])
  have h2 : Real.exp (-(s - a) * x) ≤ Real.exp (-a * x) := Real.exp_le_exp.mpr (by nlinarith)
  rw [show x * Real.exp (-s * x) = x * Real.exp (-a * x) * Real.exp (-(s - a) * x) by
    rw [mul_assoc, ← Real.exp_add, show -a * x + -(s - a) * x = -s * x by ring]]
  exact mul_le_mul hx1 h2 (Real.exp_pos _).le (inv_nonneg.mpr ha.le)

private lemma tsum_continuousMap_apply {X ι : Type*} [TopologicalSpace X]
    {f : ι → C(X, ℂ)} (hf : Summable f) (x : X) : (∑' i : ι, f i) x = ∑' i : ι, f i x :=
  (hf.hasSum.map (ContinuousMap.evalCLM ℂ x) (ContinuousMap.evalCLM ℂ x).continuous).tsum_eq.symm

private lemma norm_character_le_dim {G : Type*} [Group G] [TopologicalSpace G]
    (m : IrrepModel ℂ G) (g : G) : ‖character m.rep m.continuous_rep g‖ ≤ m.dim := by
  simpa [finrank_euclideanSpace_fin] using
    norm_character_apply_le m.rep m.continuous_rep m.isUnitary g

end PrivateUtilities

section SpectralHeatSeries

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-- Single spectral heat mode in `C(G, ℂ)` for unitary model `m` and real weight `c`. -/
noncomputable def invariantHeatTerm (m : IrrepModel ℂ G) (c : ℝ) : C(G, ℂ) :=
  ((m.dim : ℂ) * (c : ℂ)) • character m.rep m.continuous_rep

/-- Definitional unfolding of `ContRepresentation.invariantHeatTerm`. -/
theorem invariantHeatTerm_def (m : IrrepModel ℂ G) (c : ℝ) : invariantHeatTerm m c =
    ((m.dim : ℂ) * (c : ℂ)) • character m.rep m.continuous_rep := by rw [invariantHeatTerm]

/-- Pointwise evaluation formula for `ContRepresentation.invariantHeatTerm`. -/
@[simp, grind =] theorem invariantHeatTerm_apply (m : IrrepModel ℂ G) (c : ℝ) (g : G) :
    invariantHeatTerm m c g = (m.dim : ℂ) * (c : ℂ) * character m.rep m.continuous_rep g := by
  rw [invariantHeatTerm_def, ContinuousMap.smul_apply, smul_eq_mul]

/-- Uniform sup-norm bound on a spectral heat mode when `[CompactSpace G]`. -/
theorem norm_invariantHeatTerm_le [CompactSpace G] (m : IrrepModel ℂ G) (c : ℝ) :
    ‖invariantHeatTerm m c‖ ≤ (m.dim : ℝ) ^ 2 * |c| := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun g ↦ ?_
  rw [invariantHeatTerm_apply, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (norm_character_le_dim m g) (by positivity)).trans_eq (by ring)

/-- Uniform sup-norm bound specialized to `Real.exp (-t * r)`. -/
theorem norm_invariantHeatTerm_exp_le [CompactSpace G] (m : IrrepModel ℂ G) (t r : ℝ) :
    ‖invariantHeatTerm m (Real.exp (-t * r))‖ ≤ (m.dim : ℝ) ^ 2 * Real.exp (-t * r) := by
  simpa only [Real.abs_exp] using norm_invariantHeatTerm_le m (Real.exp (-t * r))

/-- Pointwise spectral invariant heat kernel `p_t(g) = ∑' i, d_i * exp(-t * lam i) * χ_i(g)`. -/
noncomputable def invariantHeatKernel (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ)
    (g : G) : ℂ :=
  ∑' i : ι, ((models i).dim : ℂ) * (Real.exp (-t * lam i) : ℂ) *
    character (models i).rep (models i).continuous_rep g

/-- Definitional unfolding of `ContRepresentation.invariantHeatKernel`. -/
theorem invariantHeatKernel_def (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) :
    invariantHeatKernel models lam t = fun g : G ↦ ∑' i : ι, ((models i).dim : ℂ) *
      (Real.exp (-t * lam i) : ℂ) * character (models i).rep (models i).continuous_rep g := by
  funext g; rw [invariantHeatKernel]

/-- Pointwise evaluation formula for `ContRepresentation.invariantHeatKernel`. -/
@[simp, grind =] theorem invariantHeatKernel_apply (models : ι → IrrepModel ℂ G) (lam : ι → ℝ)
    (t : ℝ) (g : G) :
    invariantHeatKernel models lam t g = ∑' i : ι, ((models i).dim : ℂ) *
      (Real.exp (-t * lam i) : ℂ) * character (models i).rep (models i).continuous_rep g := by
  rw [invariantHeatKernel]

/-- Monotonicity of spectral $M$-test summability in `t` for non-negative `lam`. -/
theorem summable_invariantHeatKernel_of_le {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    (hlam : ∀ i : ι, 0 ≤ lam i) {t t' : ℝ} (htt' : t ≤ t')
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t' * lam i) :=
  hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg htt') (hlam i))) (sq_nonneg _)

/-- Automatic $M$-test summability of the spectral time-derivative weights for `t > 0`. -/
theorem summable_dim_sq_mul_lam_mul_exp {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    (hlam : ∀ i : ι, 0 ≤ lam i)
    (hsum : ∀ s > 0, Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-s * lam i))
    {t : ℝ} (ht : 0 < t) :
    Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * lam i * Real.exp (-t * lam i) := by
  have ht2 : 0 < t / 2 := half_pos ht
  refine Summable.of_nonneg_of_le (fun i ↦ by have := hlam i; positivity) (fun i ↦ ?_)
    ((hsum (t / 2) ht2).mul_left (t / 2)⁻¹)
  have hbd := mul_exp_neg_le_inv_mul_exp ht2 (by rw [two_mul, add_halves]) (hlam i)
  rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hbd (sq_nonneg _)).trans_eq (by ring)

/-- Weierstrass $M$-test summability in `C(G, ℂ)` for the spectral heat kernel series. -/
theorem summable_invariantHeatTerm [CompactSpace G] {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    {t : ℝ} (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    Summable fun i : ι ↦ invariantHeatTerm (models i) (Real.exp (-t * lam i)) :=
  Summable.of_norm_bounded hsum fun i ↦ norm_invariantHeatTerm_exp_le (models i) t (lam i)

/-- Pointwise summability of the spectral heat kernel series at every `g : G`. -/
theorem summable_invariantHeatKernel_apply [CompactSpace G] {models : ι → IrrepModel ℂ G}
    {lam : ι → ℝ} {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) (g : G) :
    Summable fun i : ι ↦ ((models i).dim : ℂ) * (Real.exp (-t * lam i) : ℂ) *
      character (models i).rep (models i).continuous_rep g :=
  ((summable_invariantHeatTerm hsum).map (ContinuousMap.evalCLM ℂ g)
    (ContinuousMap.evalCLM ℂ g).continuous).congr fun i ↦ by
      rw [Function.comp_apply, ContinuousMap.evalCLM_apply, invariantHeatTerm_apply]

/-- Continuity in `g : G` of `invariantHeatKernel models lam t` under $M$-test summability. -/
theorem continuous_invariantHeatKernel [CompactSpace G] {models : ι → IrrepModel ℂ G}
    {lam : ι → ℝ} {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    Continuous (invariantHeatKernel models lam t) := by
  have heq : invariantHeatKernel models lam t =
      ⇑(∑' i : ι, invariantHeatTerm (models i) (Real.exp (-t * lam i))) := by
    ext g; rw [tsum_continuousMap_apply (summable_invariantHeatTerm hsum) g,
      invariantHeatKernel_apply]
    exact tsum_congr fun i ↦ (invariantHeatTerm_apply (models i) _ g).symm
  exact heq ▸ ContinuousMap.continuous _

/-- Bundled continuous-map realization `C(G, ℂ)` of `invariantHeatKernel models lam t`. -/
noncomputable def invariantHeatKernelC (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) :
    C(G, ℂ) :=
  let _ := Classical.propDecidable (Continuous (invariantHeatKernel models lam t))
  if h : Continuous (invariantHeatKernel models lam t) then ⟨invariantHeatKernel models lam t, h⟩
  else 0

/-- Definitional unfolding of `ContRepresentation.invariantHeatKernelC`. -/
theorem invariantHeatKernelC_def (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) :
    invariantHeatKernelC models lam t =
      let _ := Classical.propDecidable (Continuous (invariantHeatKernel models lam t))
      if h : Continuous (invariantHeatKernel models lam t) then
        ⟨invariantHeatKernel models lam t, h⟩ else 0 := by rw [invariantHeatKernelC]

/-- Evaluation of `invariantHeatKernelC` whenever `invariantHeatKernel` is continuous. -/
theorem invariantHeatKernelC_of_continuous {models : ι → IrrepModel ℂ G} {lam : ι → ℝ} {t : ℝ}
    (hcont : Continuous (invariantHeatKernel models lam t)) :
    invariantHeatKernelC models lam t = ⟨invariantHeatKernel models lam t, hcont⟩ := by
  rw [invariantHeatKernelC_def, dite_eq_left hcont]

/-- Pointwise evaluation of `invariantHeatKernelC` under spectral $M$-test summability. -/
theorem invariantHeatKernelC_apply [CompactSpace G] {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    {t : ℝ} (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    (g : G) : invariantHeatKernelC models lam t g = invariantHeatKernel models lam t g := by
  rw [invariantHeatKernelC_of_continuous (continuous_invariantHeatKernel hsum),
    ContinuousMap.coe_mk]

/-- Uniform norm `HasSum` expansion of `invariantHeatKernelC` in `C(G, ℂ)`. -/
theorem hasSum_invariantHeatKernelC [CompactSpace G] {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    {t : ℝ} (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    HasSum (fun i : ι ↦ invariantHeatTerm (models i) (Real.exp (-t * lam i)))
      (invariantHeatKernelC models lam t) := by
  have hs := summable_invariantHeatTerm hsum; convert hs.hasSum; ext g
  rw [invariantHeatKernelC_apply hsum g, tsum_continuousMap_apply hs g, invariantHeatKernel_apply]
  exact tsum_congr fun i ↦ invariantHeatTerm_apply (models i) _ g

section LpAndOperator

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Embedding of `invariantHeatKernelC models lam t` into `Lp ℂ 2 (haarProb G)`. -/
noncomputable def invariantHeatLp (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) :
    Lp ℂ 2 (haarProb G) := ContinuousMap.toLp 2 (haarProb G) ℂ (invariantHeatKernelC models lam t)

/-- Definitional unfolding of `ContRepresentation.invariantHeatLp`. -/
theorem invariantHeatLp_def (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) :
    invariantHeatLp models lam t =
      ContinuousMap.toLp 2 (haarProb G) ℂ (invariantHeatKernelC models lam t) := by
  rw [invariantHeatLp]

/-- Almost-everywhere equality relating `invariantHeatLp` to `invariantHeatKernel`. -/
theorem coeFn_invariantHeatLp {models : ι → IrrepModel ℂ G} {lam : ι → ℝ} {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    (invariantHeatLp models lam t : G → ℂ) =ᵐ[haarProb G] invariantHeatKernel models lam t := by
  rw [invariantHeatLp_def]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G)
    (invariantHeatKernelC models lam t)] with g hg using
    hg.trans (invariantHeatKernelC_apply hsum g)

/-- `L²(G, μ_G)` `HasSum` expansion of `invariantHeatLp` in terms of character modes. -/
theorem hasSum_invariantHeatLp {models : ι → IrrepModel ℂ G} {lam : ι → ℝ} {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    HasSum (fun i : ι ↦ (((models i).dim : ℂ) * (Real.exp (-t * lam i) : ℂ)) •
        characterLp (models i).rep (models i).continuous_rep)
      (invariantHeatLp models lam t) := by
  have hhas := (hasSum_invariantHeatKernelC hsum).map
    (ContinuousMap.toLp 2 (haarProb G) ℂ) (ContinuousMap.toLp 2 (haarProb G) ℂ).continuous
  rw [← invariantHeatLp_def] at hhas
  exact hhas.congr_fun fun i ↦ by
    rw [Function.comp_apply, invariantHeatTerm_def, map_smul, characterLp_def]

/-- Heat convolution operator `T_t` on `Lp ℂ 2 (haarProb G)` via `invariantHeatKernelC`. -/
noncomputable def invariantHeatOperator (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) :
    Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G) :=
  convolutionOperator (invariantHeatKernelC models lam t)

/-- Definitional unfolding of `ContRepresentation.invariantHeatOperator`. -/
theorem invariantHeatOperator_def (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) :
    invariantHeatOperator models lam t =
      convolutionOperator (invariantHeatKernelC models lam t) := by rw [invariantHeatOperator]

end LpAndOperator

end SpectralHeatSeries

section SymmetryPositivityAndSelfAdjointness

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-- Pointwise conjugation invariance of `invariantHeatKernel`: `p_t(u * g * u⁻¹) = p_t(g)`. -/
theorem invariantHeatKernel_conj (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) (u g : G) :
    invariantHeatKernel models lam t (u * g * u⁻¹) = invariantHeatKernel models lam t g := by
  simp only [invariantHeatKernel_apply, character_conj]

/-- `invariantHeatKernel models lam t` is a class function on `G`. -/
theorem isClassFunction_invariantHeatKernel (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) :
    IsClassFunction (invariantHeatKernel models lam t) :=
  isClassFunction_iff.mpr fun g u ↦ invariantHeatKernel_conj models lam t u g

/-- `invariantHeatKernelC models lam t` is a class function on `G`. -/
theorem isClassFunction_invariantHeatKernelC (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) :
    IsClassFunction (invariantHeatKernelC models lam t) := by
  by_cases hcont : Continuous (invariantHeatKernel models lam t)
  · rw [invariantHeatKernelC_of_continuous hcont]; exact isClassFunction_invariantHeatKernel ..
  · rw [invariantHeatKernelC_def, dite_eq_right hcont]; exact isClassFunction_const 0

/-- Hermitian inversion symmetry `p_t(g⁻¹) = star (p_t(g))` of `invariantHeatKernel`. -/
theorem invariantHeatKernel_inv (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) (g : G) :
    invariantHeatKernel models lam t g⁻¹ = star (invariantHeatKernel models lam t g) := by
  rw [invariantHeatKernel_apply, invariantHeatKernel_apply, RCLike.star_def, Complex.conj_tsum]
  exact tsum_congr fun i ↦ by
    rw [character_apply_inv (models i).rep (models i).continuous_rep (models i).isUnitary g,
      map_mul, map_mul, map_natCast, Complex.conj_ofReal]

/-- Hermitian inversion symmetry `p_t(g⁻¹) = star (p_t(g))` of `invariantHeatKernelC`. -/
theorem invariantHeatKernelC_inv (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) (g : G) :
    invariantHeatKernelC models lam t g⁻¹ = star (invariantHeatKernelC models lam t g) := by
  by_cases hcont : Continuous (invariantHeatKernel models lam t)
  · rw [invariantHeatKernelC_of_continuous hcont]; exact invariantHeatKernel_inv ..
  · rw [invariantHeatKernelC_def, dite_eq_right hcont]; simp

/-- Evaluation of `invariantHeatKernel` at `1 : G`: `∑' i, d_i^2 * Real.exp (-t * lam i)`. -/
theorem invariantHeatKernel_one (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) :
    invariantHeatKernel models lam t 1 =
      ((∑' i : ι, ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i) : ℝ) : ℂ) := by
  rw [invariantHeatKernel_apply, Complex.ofReal_tsum]
  exact tsum_congr fun i ↦ by rw [character_one, finrank_euclideanSpace_fin]; push_cast; ring

/-- Positivity and reality of `invariantHeatKernel models lam t 1` for a nonempty family. -/
theorem invariantHeatKernel_one_re_pos [Nonempty ι] {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    {t : ℝ} (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    0 < (invariantHeatKernel models lam t 1).re ∧
      (invariantHeatKernel models lam t 1).im = 0 := by
  rw [invariantHeatKernel_one, Complex.ofReal_re, Complex.ofReal_im]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨(mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (models i₀).dim_pos))
    (Real.exp_pos _)).trans_le (Summable.le_tsum hsum i₀ fun _ _ ↦ by positivity), rfl⟩

/-- Peak-at-identity pointwise bound `‖p_t(g)‖ ≤ (p_t(1)).re` under $M$-test summability. -/
theorem norm_invariantHeatKernel_le_one_eval [CompactSpace G] {models : ι → IrrepModel ℂ G}
    {lam : ι → ℝ} {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) (g : G) :
    ‖invariantHeatKernel models lam t g‖ ≤ (invariantHeatKernel models lam t 1).re := by
  rw [invariantHeatKernel_apply, invariantHeatKernel_one, Complex.ofReal_re]
  refine (norm_tsum_le_tsum_norm (summable_invariantHeatKernel_apply hsum g).norm).trans
    (Summable.tsum_le_tsum (fun i ↦ ?_) (summable_invariantHeatKernel_apply hsum g).norm hsum)
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (norm_character_le_dim (models i) g) (by positivity)).trans_eq
    (by ring)

/-- Self-adjointness of `invariantHeatOperator models lam t` on `Lp ℂ 2 (haarProb G)`. -/
theorem isSelfAdjoint_invariantHeatOperator [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) :
    IsSelfAdjoint (invariantHeatOperator models lam t) :=
  isSelfAdjoint_convolutionOperator (invariantHeatKernelC models lam t)
    fun g ↦ invariantHeatKernelC_inv models lam t g

end SymmetryPositivityAndSelfAdjointness

section FourierMultiplierAndSemigroup

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private noncomputable def fourierOpCLM (m : IrrepModel ℂ G) :
    C(G, ℂ) →L[ℂ] (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ m.fourierOp f
      map_add' := fun f₁ f₂ ↦
        m.fourierOp_add (integrable_continuousMap G f₁) (integrable_continuousMap G f₂)
      map_smul' := fun c f ↦ by
        simpa only [ContinuousMap.coe_smul, RingHom.id_apply] using m.fourierOp_smul c f }
    1 fun f ↦ by
    rw [one_mul]
    exact (m.norm_fourierOp_le f).trans ((integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖f‖)
      (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)).trans_eq (by simp))

private lemma fourierOpCLM_apply (m : IrrepModel ℂ G) (f : C(G, ℂ)) :
    fourierOpCLM m f = m.fourierOp f := rfl

private lemma fourierOp_of_rep_eq_one (m : IrrepModel ℂ G) (htriv : ∀ g : G, m.rep g = 1)
    (f : G → ℂ) : m.fourierOp f =
      (∫ g : G, f g ∂haarProb G) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m.dim)) := by
  rw [IrrepModel.fourierOp_def, show (fun g : G ↦ f g • (m.rep g).adjoint) = fun g : G ↦
      f g • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m.dim)) by
    ext1 g; rw [htriv g, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id],
    integral_smul_const]

/-- Operator-valued Fourier coefficient of a single spectral heat mode. -/
theorem fourierOp_invariantHeatTerm {models : ι → IrrepModel ℂ G} (hskel : IsIrrepSkeleton models)
    [DecidableEq ι] (c : ι → ℝ) (i i₀ : ι) :
    (models i₀).fourierOp (invariantHeatTerm (models i) (c i)) =
      if i = i₀ then
        (c i₀ : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models i₀).dim))
      else 0 := by
  let F : ∀ j : ι, EuclideanSpace ℂ (Fin (models j).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models j).dim) :=
    fun j ↦ (c j : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models j).dim))
  have hterm : invariantHeatTerm (models i) (c i) = fourierSynthesis models {i} F := by
    ext x; rw [invariantHeatTerm_apply, fourierSynthesis_apply, Finset.sum_singleton]
    simp [F, character_apply, mul_assoc]
  rw [hterm, fourierOp_fourierSynthesis hskel {i} F i₀]
  simp only [Finset.mem_singleton, eq_comm (a := i₀)]; rfl

/-- **Fourier / Peter–Weyl multiplier formula for `invariantHeatKernelC`**. -/
theorem fourierOp_invariantHeatKernelC {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) (i₀ : ι) :
    (models i₀).fourierOp (invariantHeatKernelC models lam t) =
      (Real.exp (-t * lam i₀) : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models i₀).dim)) := by
  let _ := Classical.decEq ι
  have hhas := (hasSum_invariantHeatKernelC hsum).map (fourierOpCLM (models i₀))
    (fourierOpCLM (models i₀)).continuous
  simp_rw [Function.comp_def, fourierOpCLM_apply,
    fourierOp_invariantHeatTerm hskel (fun i ↦ Real.exp (-t * lam i)) _ i₀] at hhas
  exact hhas.unique (hasSum_ite_eq i₀ _)

/-- Operator-valued Fourier coefficient of `invariantHeatKernel`. -/
theorem fourierOp_invariantHeatKernel {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) (i₀ : ι) :
    (models i₀).fourierOp (invariantHeatKernel models lam t) =
      (Real.exp (-t * lam i₀) : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models i₀).dim)) := by
  rw [show (invariantHeatKernel models lam t : G → ℂ) = invariantHeatKernelC models lam t from
    funext fun g ↦ (invariantHeatKernelC_apply hsum g).symm]
  exact fourierOp_invariantHeatKernelC hskel hsum i₀

/-- **Spectral action of `invariantHeatOperator` on `L²(G, μ_G)`**. -/
theorem fourierOp_invariantHeatOperator {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    (f : Lp ℂ 2 (haarProb G)) (i₀ : ι) :
    (models i₀).fourierOp (invariantHeatOperator models lam t f) =
      (Real.exp (-t * lam i₀) : ℂ) • (models i₀).fourierOp f := by
  rw [invariantHeatOperator_def, (models i₀).fourierOp_congr_ae
      (coeFn_convolutionOperator (invariantHeatKernelC models lam t) f),
    (models i₀).fourierOp_convolutionCLM (invariantHeatKernelC models lam t) f,
    fourierOp_invariantHeatKernelC hskel hsum i₀, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Boundedness of the spectral multiplier `i ↦ (Real.exp (-t * lam i) : ℂ) • 1`. -/
theorem isBoundedMultiplier_heatSymbol {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    (hlam : ∀ i : ι, 0 ≤ lam i) {t : ℝ} (ht : 0 ≤ t) :
    IsBoundedMultiplier (models := models) fun i : ι ↦
      (Real.exp (-t * lam i) : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models i).dim)) := by
  rw [isBoundedMultiplier_iff]; refine ⟨1, ?_⟩; rintro _ ⟨i, rfl⟩; dsimp only
  have : Nontrivial (EuclideanSpace ℂ (Fin (models i).dim)) := (models i).isIrreducible.nontrivial
  rw [norm_smul, Complex.norm_of_nonneg (Real.exp_pos _).le, ContinuousLinearMap.norm_id, mul_one]
  exact Real.exp_le_one_iff.mpr (by nlinarith [hlam i])

/-- Realization of `invariantHeatOperator models lam t` as a `TauCeti.peterWeylMultiplier`. -/
theorem invariantHeatOperator_eq_peterWeylMultiplier {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i) {t : ℝ}
    (ht : 0 ≤ t) (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    invariantHeatOperator models lam t =
      peterWeylMultiplier hskel (isBoundedMultiplier_heatSymbol (models := models) hlam ht) :=
  eq_peterWeylMultiplier_of_fourierOp hskel _ _ fun f i ↦ by
    rw [fourierOp_invariantHeatOperator hskel hsum f i, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp]

/-- Exact $L^2$ operator norm of `invariantHeatOperator models lam t`. -/
theorem norm_invariantHeatOperator_eq {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i) {t : ℝ}
    (ht : 0 ≤ t) (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    ‖invariantHeatOperator models lam t‖ = ⨆ i : ι, Real.exp (-t * lam i) := by
  rw [invariantHeatOperator_eq_peterWeylMultiplier hskel hlam ht hsum, norm_peterWeylMultiplier]
  refine congrArg iSup (funext fun i ↦ ?_)
  have : Nontrivial (EuclideanSpace ℂ (Fin (models i).dim)) := (models i).isIrreducible.nontrivial
  rw [norm_smul, Complex.norm_of_nonneg (Real.exp_pos _).le, ContinuousLinearMap.norm_id, mul_one]

/-- Contraction bound `‖invariantHeatOperator models lam t‖ ≤ 1`. -/
theorem norm_invariantHeatOperator_le_one {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i) {t : ℝ}
    (ht : 0 ≤ t) (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    ‖invariantHeatOperator models lam t‖ ≤ 1 := by
  have : Nonempty ι := hskel.nonempty; rw [norm_invariantHeatOperator_eq hskel hlam ht hsum]
  exact ciSup_le fun i ↦ Real.exp_le_one_iff.mpr (by nlinarith [hlam i])

private lemma fourierOp_characterLp {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) [DecidableEq ι] (i i₀ : ι) :
    (models i).fourierOp (characterLp (models i₀).rep (models i₀).continuous_rep) =
      if i = i₀ then ((models i₀).dim : ℂ)⁻¹ •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models i).dim)) else 0 := by
  have hinv : characterLp (models i₀).rep (models i₀).continuous_rep =
      ((models i₀).dim : ℂ)⁻¹ • ContinuousMap.toLp 2 (haarProb G) ℂ
        (fourierSynthesis models {i₀} fun j ↦
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models j).dim))) := by
    rw [characterLp_def, ← map_smul]; congr 1; ext x
    rw [ContinuousMap.smul_apply, smul_eq_mul, fourierSynthesis_apply, Finset.sum_singleton,
      ContinuousLinearMap.comp_id, ← character_apply, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (models i₀).dim_pos.ne'), one_mul]
  rw [hinv, (models i).fourierOp_congr_ae (Lp.coeFn_smul _ _), (models i).fourierOp_smul,
    (models i).fourierOp_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) _),
    fourierOp_fourierSynthesis hskel {i₀} _ i]
  simp only [Finset.mem_singleton]; split_ifs with h
  · subst h; rfl
  · simp

/-- Every irreducible character is an eigenfunction of `invariantHeatOperator`. -/
theorem invariantHeatOperator_characterLp {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) (i₀ : ι) :
    invariantHeatOperator models lam t
        (characterLp (models i₀).rep (models i₀).continuous_rep) =
      (Real.exp (-t * lam i₀) : ℂ) • characterLp (models i₀).rep (models i₀).continuous_rep := by
  let _ := Classical.decEq ι; refine eq_of_fourierOp_eq_l2 hskel fun i ↦ ?_
  rw [fourierOp_invariantHeatOperator hskel hsum _ i,
    (models i).fourierOp_congr_ae (Lp.coeFn_smul _ _), (models i).fourierOp_smul,
    fourierOp_characterLp hskel i i₀]
  split_ifs with h <;> simp [h]

/-- **Chapman–Kolmogorov semigroup law on `L²`**: `T_t ∘L T_s = T_{t + s}`. -/
theorem invariantHeatOperator_add {models : ι → IrrepModel ℂ G} (hskel : IsIrrepSkeleton models)
    {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i) {t s : ℝ} (hs : 0 ≤ s)
    (hsum_t : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    (hsum_s : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-s * lam i)) :
    invariantHeatOperator models lam t ∘L invariantHeatOperator models lam s =
      invariantHeatOperator models lam (t + s) := by
  have hadd := summable_invariantHeatKernel_of_le hlam (le_add_of_nonneg_right hs) hsum_t
  refine ContinuousLinearMap.ext fun f ↦ eq_of_fourierOp_eq_l2 hskel fun i ↦ ?_
  rw [ContinuousLinearMap.comp_apply, fourierOp_invariantHeatOperator hskel hsum_t _ i,
    fourierOp_invariantHeatOperator hskel hsum_s f i,
    fourierOp_invariantHeatOperator hskel hadd f i, smul_smul, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 2; ring_nf

/-- **Continuous convolution Chapman–Kolmogorov identity** for `invariantHeatKernelC`. -/
theorem continuousConv_invariantHeatKernelC_add {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i) {t s : ℝ}
    (hs : 0 ≤ s)
    (hsum_t : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    (hsum_s : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-s * lam i)) :
    continuousConv (invariantHeatKernelC models lam t) (invariantHeatKernelC models lam s) =
      invariantHeatKernelC models lam (t + s) := by
  have hadd := summable_invariantHeatKernel_of_le hlam (le_add_of_nonneg_right hs) hsum_t
  refine hskel.eq_of_fourierOp_eq_continuousMap fun i ↦ ?_
  rw [continuousConv_def, (models i).fourierOp_convolutionCLM,
    fourierOp_invariantHeatKernelC hskel hsum_t i,
    (models i).fourierOp_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) _),
    fourierOp_invariantHeatKernelC hskel hsum_s i, fourierOp_invariantHeatKernelC hskel hadd i,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
    smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring_nf

/-- **Pointwise Chapman–Kolmogorov integral identity**:
`∫ y, p_t(g * y⁻¹) * p_s(y) ∂haarProb G = p_{t + s}(g)`. -/
theorem invariantHeatKernel_conv_eq_add {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i) {t s : ℝ}
    (hs : 0 ≤ s)
    (hsum_t : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    (hsum_s : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-s * lam i)) (g : G) :
    ∫ y : G, invariantHeatKernel models lam t (g * y⁻¹) * invariantHeatKernel models lam s y
        ∂haarProb G = invariantHeatKernel models lam (t + s) g := by
  have hadd := summable_invariantHeatKernel_of_le hlam (le_add_of_nonneg_right hs) hsum_t
  have hconv := congrArg (fun f : C(G, ℂ) ↦ f g)
    (continuousConv_invariantHeatKernelC_add hskel hlam hs hsum_t hsum_s)
  rw [continuousConv_apply_eq_integral_mul_inv, invariantHeatKernelC_apply hadd g] at hconv
  refine (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)).symm.trans hconv
  rw [invariantHeatKernelC_apply hsum_t (g * y⁻¹), invariantHeatKernelC_apply hsum_s y]

/-- Central convolution commutativity of `invariantHeatKernelC` with any `f : C(G, ℂ)`. -/
theorem continuousConv_invariantHeatKernelC_comm (models : ι → IrrepModel ℂ G) (lam : ι → ℝ)
    (t : ℝ) (f : C(G, ℂ)) :
    continuousConv (invariantHeatKernelC models lam t) f =
      continuousConv f (invariantHeatKernelC models lam t) :=
  (isClassFunction_invariantHeatKernelC models lam t).continuousConv_comm_all f

/-- Left-translation equivariance of `invariantHeatOperator models lam t`. -/
theorem invariantHeatOperator_leftRegularLp {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i) {t : ℝ}
    (ht : 0 ≤ t) (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    (g : G) (f : Lp ℂ 2 (haarProb G)) :
    invariantHeatOperator models lam t (leftRegularLp ℂ G g f) =
      leftRegularLp ℂ G g (invariantHeatOperator models lam t f) := by
  rw [invariantHeatOperator_eq_peterWeylMultiplier hskel hlam ht hsum,
    peterWeylMultiplier_leftRegularLp]

/-- Convolution of `invariantHeatKernelC` commutes with any continuous radial mollifier. -/
theorem continuousConv_invariantHeatKernelC_radialMollifier (models : ι → IrrepModel ℂ G)
    (lam : ι → ℝ) (t : ℝ) (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ} (hρ : Continuous ρ)
    (n : ℕ) (r : ℝ) :
    let mC : C(G, ℂ) := ⟨fun g ↦ (radialMollifier φ ρ n r g : ℂ),
      Complex.continuous_ofReal.comp (continuous_radialMollifier φ hρ n r)⟩
    continuousConv (invariantHeatKernelC models lam t) mC =
      continuousConv mC (invariantHeatKernelC models lam t) :=
  continuousConv_invariantHeatKernelC_comm models lam t _

/-- **Strong continuity ($C_0$-semigroup property) at `t = 0+`** on `L²(G, μ_G)`. -/
theorem tendsto_invariantHeatOperator_zero_right {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i)
    (hsum : ∀ t > 0, Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    (f : Lp ℂ 2 (haarProb G)) :
    Tendsto (fun t : ℝ ↦ invariantHeatOperator models lam t f) (𝓝[>] 0) (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let term : ℝ → ι → ℝ := fun t i ↦ ((models i).dim : ℝ) * (Real.exp (-t * lam i) - 1) ^ 2 *
    ((models i).fourierOp f).hilbertSchmidtNorm ^ 2
  have hnorm_eq : ∀ t > 0, ‖invariantHeatOperator models lam t f - f‖ ^ 2 = ∑' i : ι, term t i :=
    fun t ht ↦ by
      rw [← tsum_hilbertSchmidtNorm_sq_fourierOp hskel _]
      refine tsum_congr fun i ↦ ?_
      rw [(models i).fourierOp_congr_ae (Lp.coeFn_sub _ _), (models i).fourierOp_sub
          ((Lp.memLp _).integrable one_le_two) ((Lp.memLp f).integrable one_le_two),
        fourierOp_invariantHeatOperator hskel (hsum t ht) f i]
      nth_rw 2 [← one_smul ℂ ((models i).fourierOp f)]
      rw [← sub_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ContinuousLinearMap.hilbertSchmidtNorm_smul]
      simp only [Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, term]; ring
  have hpt : ∀ i : ι, Tendsto (fun t ↦ term t i) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    simpa [term] using ((show Continuous fun t : ℝ ↦ term t i by dsimp only [term]; fun_prop
      ).tendsto 0).mono_left nhdsWithin_le_nhds
  have hbd : ∀ᶠ t in 𝓝[>] 0, ∀ i : ι,
      ‖term t i‖ ≤ ((models i).dim : ℝ) * ((models i).fourierOp f).hilbertSchmidtNorm ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) i
    rw [Real.norm_of_nonneg (by dsimp [term]; positivity)]
    have h1 : Real.exp (-t * lam i) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam i])
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (by nlinarith [Real.exp_pos (-t * lam i)]))
      (sq_nonneg _)
  have hts : Tendsto (fun t : ℝ ↦ ∑' i : ι, term t i) (𝓝[>] 0) (𝓝 0) := by
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence (f := term) (g := fun _ : ι ↦ (0 : ℝ))
        (summable_hilbertSchmidtNorm_sq_fourierOp hskel f) hpt hbd
  have hsq : Tendsto (fun t : ℝ ↦ ‖invariantHeatOperator models lam t f - f‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
    hts.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hnorm_eq t ht).symm)
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ by simp [Real.sqrt_sq (norm_nonneg _)]

end FourierMultiplierAndSemigroup

section UnitMassAndHeatEquation

section TimeDerivDef

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-- Pointwise spectral time derivative `-∑' i, d_i * λ_i * exp(-t * λ_i) * χ_i(g)`. -/
noncomputable def invariantHeatTimeDeriv (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ)
    (g : G) : ℂ :=
  ∑' i : ι, -((models i).dim : ℂ) * (lam i : ℂ) * (Real.exp (-t * lam i) : ℂ) *
    character (models i).rep (models i).continuous_rep g

/-- Definitional unfolding of `ContRepresentation.invariantHeatTimeDeriv`. -/
theorem invariantHeatTimeDeriv_def (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (t : ℝ) :
    invariantHeatTimeDeriv models lam t = fun g : G ↦ ∑' i : ι, -((models i).dim : ℂ) *
      (lam i : ℂ) * (Real.exp (-t * lam i) : ℂ) *
        character (models i).rep (models i).continuous_rep g := by
  funext g; rw [invariantHeatTimeDeriv]

/-- Pointwise evaluation formula for `ContRepresentation.invariantHeatTimeDeriv`. -/
@[simp, grind =] theorem invariantHeatTimeDeriv_apply (models : ι → IrrepModel ℂ G)
    (lam : ι → ℝ) (t : ℝ) (g : G) :
    invariantHeatTimeDeriv models lam t g = ∑' i : ι, -((models i).dim : ℂ) * (lam i : ℂ) *
      (Real.exp (-t * lam i) : ℂ) * character (models i).rep (models i).continuous_rep g := by
  rw [invariantHeatTimeDeriv]

end TimeDerivDef

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Total Haar mass of `invariantHeatKernel`** when `models i₀` is trivial (`rep = 1`). -/
theorem integral_invariantHeatKernel_eq_exp {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    {i₀ : ι} (htriv : ∀ g : G, (models i₀).rep g = 1) :
    ∫ g : G, invariantHeatKernel models lam t g ∂haarProb G = (Real.exp (-t * lam i₀) : ℂ) := by
  have hfour := fourierOp_invariantHeatKernel hskel hsum i₀
  rw [fourierOp_of_rep_eq_one (models i₀) htriv] at hfour
  have := (models i₀).isIrreducible.nontrivial
  exact smul_left_injective ℂ clm_id_ne_zero hfour

/-- **Unit mass (`∫ p_t = 1`)** when the trivial representation index `i₀` has eigenvalue `0`. -/
theorem integral_invariantHeatKernel_eq_one {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    {i₀ : ι} (htriv : ∀ g : G, (models i₀).rep g = 1) (hlam0 : lam i₀ = 0) :
    ∫ g : G, invariantHeatKernel models lam t g ∂haarProb G = 1 := by
  rw [integral_invariantHeatKernel_eq_exp hskel hsum htriv, hlam0, mul_zero, Real.exp_zero,
    Complex.ofReal_one]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- **Heat equation (`HasDerivAt`) for `invariantHeatKernel`** for `t > 0`. -/
theorem hasDerivAt_invariantHeatKernel {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    (hlam : ∀ i : ι, 0 ≤ lam i)
    (hsum : ∀ s > 0, Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-s * lam i))
    {t : ℝ} (ht : 0 < t) (g : G) :
    HasDerivAt (fun s : ℝ ↦ invariantHeatKernel models lam s g)
      (invariantHeatTimeDeriv models lam t g) t := by
  let a : ℝ := t / 4; have ha : 0 < a := by positivity
  let term : ι → ℝ → ℂ := fun i s ↦ ((models i).dim : ℂ) * (Real.exp (-s * lam i) : ℂ) *
    character (models i).rep (models i).continuous_rep g
  let termDeriv : ι → ℝ → ℂ := fun i s ↦ -((models i).dim : ℂ) * (lam i : ℂ) *
    (Real.exp (-s * lam i) : ℂ) * character (models i).rep (models i).continuous_rep g
  have hderiv : ∀ (i : ι) (s : ℝ), s ∈ Set.Ioi (t / 2) →
      HasDerivAt (term i) (termDeriv i s) s := fun i s _ ↦ by
    have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z * lam i))
        (-lam i * Real.exp (-s * lam i)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).neg.mul_const (lam i)).exp
    convert (hexp.ofReal_comp.const_mul ((models i).dim : ℂ)).mul_const
      (character (models i).rep (models i).continuous_rep g) using 1
    simp only [termDeriv]; push_cast; ring
  have hbound : ∀ (i : ι) (s : ℝ), s ∈ Set.Ioi (t / 2) →
      ‖termDeriv i s‖ ≤ a⁻¹ * (((models i).dim : ℝ) ^ 2 * Real.exp (-a * lam i)) :=
    fun i s (hs : t / 2 < s) ↦ by
      have hli := hlam i
      have hexp := mul_exp_neg_le_inv_mul_exp ha (s := s) (by dsimp [a]; linarith) hli
      dsimp only [termDeriv]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast,
        Complex.norm_of_nonneg hli, Complex.norm_of_nonneg (Real.exp_pos _).le]
      have hc := norm_character_le_dim (models i) g
      have hnonneg : 0 ≤ ((models i).dim : ℝ) * (lam i * Real.exp (-s * lam i)) := by positivity
      have h1 : ((models i).dim : ℝ) * lam i * Real.exp (-s * lam i) *
          ‖character (models i).rep (models i).continuous_rep g‖ ≤
          ((models i).dim : ℝ) ^ 2 * (lam i * Real.exp (-s * lam i)) := by
        calc ((models i).dim : ℝ) * lam i * Real.exp (-s * lam i) *
              ‖character (models i).rep (models i).continuous_rep g‖
            = (((models i).dim : ℝ) * (lam i * Real.exp (-s * lam i))) *
                ‖character (models i).rep (models i).continuous_rep g‖ := by ring
          _ ≤ (((models i).dim : ℝ) * (lam i * Real.exp (-s * lam i))) *
                ((models i).dim : ℝ) := mul_le_mul_of_nonneg_left hc hnonneg
          _ = ((models i).dim : ℝ) ^ 2 * (lam i * Real.exp (-s * lam i)) := by ring
      calc ((models i).dim : ℝ) * lam i * Real.exp (-s * lam i) *
            ‖character (models i).rep (models i).continuous_rep g‖
          ≤ ((models i).dim : ℝ) ^ 2 * (lam i * Real.exp (-s * lam i)) := h1
        _ ≤ ((models i).dim : ℝ) ^ 2 * (a⁻¹ * Real.exp (-a * lam i)) :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
        _ = a⁻¹ * (((models i).dim : ℝ) ^ 2 * Real.exp (-a * lam i)) := by ring
  simpa only [invariantHeatKernel_def, invariantHeatTimeDeriv_def, term, termDeriv] using
    hasDerivAt_tsum_of_isPreconnected ((hsum a ha).mul_left a⁻¹) isOpen_Ioi isPreconnected_Ioi
      hderiv hbound (show t / 2 < t by linarith) (summable_invariantHeatKernel_apply (hsum t ht) g)
      (show t / 2 < t by linarith)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private lemma hasSum_invariantHeatTimeDerivC {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    (hlam : ∀ i : ι, 0 ≤ lam i)
    (hsum : ∀ s > 0, Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-s * lam i))
    {t : ℝ} (ht : 0 < t) :
    let termC : ι → C(G, ℂ) := fun i ↦
      invariantHeatTerm (models i) (-(lam i * Real.exp (-t * lam i)))
    Summable termC ∧ (invariantHeatTimeDeriv models lam t : G → ℂ) = (∑' i : ι, termC i) := by
  let termC : ι → C(G, ℂ) := fun i ↦
    invariantHeatTerm (models i) (-(lam i * Real.exp (-t * lam i)))
  have hts : Summable termC := Summable.of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun i ↦ by
      have hbd := norm_invariantHeatTerm_le (models i) (-(lam i * Real.exp (-t * lam i)))
      rw [abs_neg, abs_of_nonneg (mul_nonneg (hlam i) (Real.exp_pos _).le)] at hbd
      dsimp only [termC]; simpa [mul_assoc] using hbd)
    (summable_dim_sq_mul_lam_mul_exp hlam hsum ht))
  refine ⟨hts, ?_⟩; ext g; rw [invariantHeatTimeDeriv_apply, tsum_continuousMap_apply hts g]
  exact tsum_congr fun i ↦ by dsimp only [termC]; rw [invariantHeatTerm_apply]; push_cast; ring

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- Continuity in `g` of `invariantHeatTimeDeriv models lam t` for `t > 0`. -/
theorem continuous_invariantHeatTimeDeriv {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    (hlam : ∀ i : ι, 0 ≤ lam i)
    (hsum : ∀ s > 0, Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-s * lam i))
    {t : ℝ} (ht : 0 < t) : Continuous (invariantHeatTimeDeriv models lam t) := by
  obtain ⟨_, heq⟩ := hasSum_invariantHeatTimeDerivC hlam hsum ht
  rw [heq]; exact ContinuousMap.continuous _

/-- **Spectral heat ODE on Fourier coefficients**. -/
theorem fourierOp_invariantHeatTimeDeriv {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i)
    (hsum : ∀ s > 0, Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-s * lam i))
    {t : ℝ} (ht : 0 < t) (i₀ : ι) :
    (models i₀).fourierOp (invariantHeatTimeDeriv models lam t) =
      -(lam i₀ : ℂ) • (models i₀).fourierOp (invariantHeatKernel models lam t) := by
  let _ := Classical.decEq ι
  obtain ⟨hts, heq⟩ := hasSum_invariantHeatTimeDerivC hlam hsum ht
  have hhas := hts.hasSum.map (fourierOpCLM (models i₀)) (fourierOpCLM (models i₀)).continuous
  simp_rw [Function.comp_def, fourierOpCLM_apply,
    fourierOp_invariantHeatTerm hskel (fun i ↦ -(lam i * Real.exp (-t * lam i))) _ i₀] at hhas
  have hdC : (models i₀).fourierOp (invariantHeatTimeDeriv models lam t) =
      ((-(lam i₀ * Real.exp (-t * lam i₀)) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models i₀).dim)) := by
    rw [heq]; exact hhas.unique (hasSum_ite_eq i₀ _)
  rw [hdC, fourierOp_invariantHeatKernel hskel (hsum t ht) i₀, smul_smul]
  congr 1; push_cast; ring

end UnitMassAndHeatEquation

section SphericalHeatKernel

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

private lemma subgroupProjector_eq_integral (K : Subgroup G) [CompactSpace K]
    (m : IrrepModel ℂ G) :
    subgroupProjector K m.rep m.continuous_rep = ∫ k : K, m.rep (k : G) ∂haarProb K := by
  have hint : Integrable (fun k : K ↦ m.rep (k : G)) (haarProb K) :=
    (m.continuous_rep.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext v; rw [subgroupProjector_apply, ContinuousLinearMap.integral_apply hint]

private lemma norm_subgroupProjector_le_one (K : Subgroup G) [CompactSpace K]
    (m : IrrepModel ℂ G) : ‖subgroupProjector K m.rep m.continuous_rep‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, subgroupProjector_apply]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖v‖)
    (Filter.Eventually.of_forall fun k ↦ by dsimp only; rw [m.isUnitary.norm_map])).trans_eq
    (by simp [integral_const]))

/-- Spherical trace character `g ↦ tr(P_K ∘ m.rep g)` attached to a compact subgroup `K ≤ G`. -/
noncomputable def sphericalTraceCharacter (K : Subgroup G) [CompactSpace K]
    (m : IrrepModel ℂ G) : C(G, ℂ) where
  toFun g := LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
    ((subgroupProjector K m.rep m.continuous_rep).comp (m.rep g)).toLinearMap
  continuous_toFun := ((traceCLM ℂ (EuclideanSpace ℂ (Fin m.dim))).continuous.comp
    (continuous_const.clm_comp m.continuous_rep)).congr fun _ ↦ traceCLM_apply _

/-- Definitional unfolding of `ContRepresentation.sphericalTraceCharacter`. -/
theorem sphericalTraceCharacter_def (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G) :
    sphericalTraceCharacter K m =
      ⟨fun g ↦ LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
        ((subgroupProjector K m.rep m.continuous_rep).comp (m.rep g)).toLinearMap,
        ((traceCLM ℂ (EuclideanSpace ℂ (Fin m.dim))).continuous.comp
          (continuous_const.clm_comp m.continuous_rep)).congr fun _ ↦ traceCLM_apply _⟩ := by
  rw [sphericalTraceCharacter]

/-- Pointwise evaluation formula for `ContRepresentation.sphericalTraceCharacter`. -/
@[simp, grind =] theorem sphericalTraceCharacter_apply (K : Subgroup G) [CompactSpace K]
    (m : IrrepModel ℂ G) (g : G) :
    sphericalTraceCharacter K m g = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
      ((subgroupProjector K m.rep m.continuous_rep).comp (m.rep g)).toLinearMap := by
  rw [sphericalTraceCharacter_def, ContinuousMap.coe_mk]

/-- Every `sphericalTraceCharacter K m` is `K`-bi-invariant. -/
theorem isBiInvariant_sphericalTraceCharacter (K : Subgroup G) [CompactSpace K]
    (m : IrrepModel ℂ G) : IsBiInvariant K (sphericalTraceCharacter K m) := by
  rw [isBiInvariant_iff]; intro g k₁ k₂
  simp only [sphericalTraceCharacter_apply, map_mul, ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.comp_assoc, subgroupProjector_comp]
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
    ← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.comp_assoc,
    comp_subgroupProjector]

/-- Uniform sup-norm bound `‖sphericalTraceCharacter K m g‖ ≤ m.dim`. -/
theorem norm_sphericalTraceCharacter_le (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G)
    (g : G) : ‖sphericalTraceCharacter K m g‖ ≤ m.dim := by
  rw [sphericalTraceCharacter_apply, LinearMap.trace_eq_sum_inner _ m.basis]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
    (by simp : ∑ _a : Fin m.dim, (1 : ℝ) = m.dim))
  have h1 : ‖m.basis a‖ = 1 := m.basis.norm_eq_one a
  refine (norm_inner_le_norm _ _).trans ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, h1, one_mul]
  exact ((subgroupProjector K m.rep m.continuous_rep).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_subgroupProjector_le_one K m)).trans_eq
      (by rw [m.isUnitary.norm_map, h1]))

/-- Evaluation of `sphericalTraceCharacter K m` at `1` equals `finrank ℂ (K-invariants)`. -/
theorem sphericalTraceCharacter_one (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G) :
    sphericalTraceCharacter K m 1 =
      (Module.finrank ℂ ((m.rep.restrict K.subtype).invariants) : ℂ) := by
  rw [sphericalTraceCharacter_apply, map_one, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id, subgroupProjector_def, trace_haarAverageMap,
    integral_character_eq_finrank_invariants]

/-- Single `K`-spherical spectral heat mode in `C(G, ℂ)`. -/
noncomputable def sphericalHeatTerm (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G)
    (c : ℝ) : C(G, ℂ) := ((m.dim : ℂ) * (c : ℂ)) • sphericalTraceCharacter K m

/-- Definitional unfolding of `ContRepresentation.sphericalHeatTerm`. -/
theorem sphericalHeatTerm_def (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G) (c : ℝ) :
    sphericalHeatTerm K m c = ((m.dim : ℂ) * (c : ℂ)) • sphericalTraceCharacter K m := by
  rw [sphericalHeatTerm]

/-- Pointwise evaluation formula for `ContRepresentation.sphericalHeatTerm`. -/
@[simp, grind =] theorem sphericalHeatTerm_apply (K : Subgroup G) [CompactSpace K]
    (m : IrrepModel ℂ G) (c : ℝ) (g : G) :
    sphericalHeatTerm K m c g = (m.dim : ℂ) * (c : ℂ) * sphericalTraceCharacter K m g := by
  rw [sphericalHeatTerm_def, ContinuousMap.smul_apply, smul_eq_mul]

/-- $K$-spherical spectral heat kernel `p_t^K(g) = ∑' i, d_i e^{-t λ_i} tr(P_K ∘ π_i(g))`. -/
noncomputable def sphericalHeatKernel (models : ι → IrrepModel ℂ G) (lam : ι → ℝ)
    (K : Subgroup G) [CompactSpace K] (t : ℝ) (g : G) : ℂ :=
  ∑' i : ι, ((models i).dim : ℂ) * (Real.exp (-t * lam i) : ℂ) *
    sphericalTraceCharacter K (models i) g

/-- Definitional unfolding of `ContRepresentation.sphericalHeatKernel`. -/
theorem sphericalHeatKernel_def (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (K : Subgroup G)
    [CompactSpace K] (t : ℝ) :
    sphericalHeatKernel models lam K t = fun g : G ↦ ∑' i : ι, ((models i).dim : ℂ) *
      (Real.exp (-t * lam i) : ℂ) * sphericalTraceCharacter K (models i) g := by
  funext g; rw [sphericalHeatKernel]

/-- Pointwise evaluation formula for `ContRepresentation.sphericalHeatKernel`. -/
@[simp, grind =] theorem sphericalHeatKernel_apply (models : ι → IrrepModel ℂ G) (lam : ι → ℝ)
    (K : Subgroup G) [CompactSpace K] (t : ℝ) (g : G) :
    sphericalHeatKernel models lam K t g = ∑' i : ι, ((models i).dim : ℂ) *
      (Real.exp (-t * lam i) : ℂ) * sphericalTraceCharacter K (models i) g := by
  rw [sphericalHeatKernel]

/-- $K$-bi-invariance of `sphericalHeatKernel models lam K t`. -/
theorem isBiInvariant_sphericalHeatKernel (models : ι → IrrepModel ℂ G) (lam : ι → ℝ)
    (K : Subgroup G) [CompactSpace K] (t : ℝ) :
    IsBiInvariant K (sphericalHeatKernel models lam K t) := by
  rw [isBiInvariant_iff]; intro g k₁ k₂; simp only [sphericalHeatKernel_apply]
  exact tsum_congr fun i ↦
    congrArg _ ((isBiInvariant_sphericalTraceCharacter K (models i)).apply g k₁ k₂)

/-- Bundled continuous-map realization `C(G, ℂ)` of `sphericalHeatKernel models lam K t`. -/
noncomputable def sphericalHeatKernelC (models : ι → IrrepModel ℂ G) (lam : ι → ℝ)
    (K : Subgroup G) [CompactSpace K] (t : ℝ) : C(G, ℂ) :=
  let _ := Classical.propDecidable (Continuous (sphericalHeatKernel models lam K t))
  if h : Continuous (sphericalHeatKernel models lam K t) then
    ⟨sphericalHeatKernel models lam K t, h⟩ else 0

/-- Definitional unfolding of `ContRepresentation.sphericalHeatKernelC`. -/
theorem sphericalHeatKernelC_def (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (K : Subgroup G)
    [CompactSpace K] (t : ℝ) :
    sphericalHeatKernelC models lam K t =
      let _ := Classical.propDecidable (Continuous (sphericalHeatKernel models lam K t))
      if h : Continuous (sphericalHeatKernel models lam K t) then
        ⟨sphericalHeatKernel models lam K t, h⟩ else 0 := by rw [sphericalHeatKernelC]

/-- **Gelfand-pair zonal reduction**: when `finrank ℂ (K-invariants) ≤ 1`,
`sphericalTraceCharacter K m` is either `0` or the zonal matrix coefficient `⟪v, m.rep g v⟫_ℂ`. -/
theorem sphericalTraceCharacter_eq_zero_or_zonal (K : Subgroup G) [CompactSpace K]
    (m : IrrepModel ℂ G) (hle : Module.finrank ℂ ((m.rep.restrict K.subtype).invariants) ≤ 1) :
    sphericalTraceCharacter K m = 0 ∨
      ∃ v ∈ (m.rep.restrict K.subtype).invariants, ‖v‖ = 1 ∧
        ∀ g : G, sphericalTraceCharacter K m g = ⟪v, m.rep g v⟫_ℂ := by
  let P := subgroupProjector K m.rep m.continuous_rep
  let V := (m.rep.restrict K.subtype).invariants
  by_cases h0 : Module.finrank ℂ V = 0
  · left
    have hP0 : P = 0 := ContinuousLinearMap.ext fun v ↦ (Submodule.mem_bot ℂ).mp
      ((Submodule.finrank_eq_zero.mp h0) ▸
        subgroupProjector_mem_invariants K m.rep m.continuous_rep v)
    ext g; simp [sphericalTraceCharacter_apply, hP0, P]
  · right
    have h1 : Module.finrank ℂ V = 1 := le_antisymm hle (Nat.pos_of_ne_zero h0)
    obtain ⟨w, hw_ne, _⟩ := finrank_eq_one_iff'.mp h1
    let v : EuclideanSpace ℂ (Fin m.dim) :=
      (‖(w : EuclideanSpace ℂ (Fin m.dim))‖⁻¹ : ℂ) • (w : EuclideanSpace ℂ (Fin m.dim))
    have hv_mem : v ∈ V := Submodule.smul_mem _ _ w.property
    have hv_norm : ‖v‖ = 1 := by
      simp [v, norm_smul, norm_inv, Complex.norm_real,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h ↦ hw_ne (Subtype.ext h))]
    have hP_rank : P = InnerProductSpace.rankOne ℂ v v := by
      ext u
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨v, hv_mem⟩
        (Subtype.coe_ne_coe.mp (norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)))).mp
        h1 ⟨P u, subgroupProjector_mem_invariants K m.rep m.continuous_rep u⟩
      have hPu : P u = c • v := congrArg Subtype.val hc.symm
      have hc_eq : c = ⟪v, u⟫_ℂ := by
        have hs := congrArg (inner ℂ v) hPu
        have hsa : P.adjoint = P := by
          rw [← ContinuousLinearMap.star_eq_adjoint]
          exact (isSelfAdjoint_subgroupProjector K m.rep m.continuous_rep m.isUnitary).star_eq
        rw [← ContinuousLinearMap.adjoint_inner_left, hsa,
          subgroupProjector_eq_self_of_mem K m.rep m.continuous_rep hv_mem, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hv_norm] at hs
        simpa using hs.symm
      rw [hPu, hc_eq, InnerProductSpace.rankOne_apply]
    refine ⟨v, hv_mem, hv_norm, fun g ↦ ?_⟩
    rw [sphericalTraceCharacter_apply, show subgroupProjector K m.rep _ = P from rfl, hP_rank,
      LinearMap.trace_eq_sum_inner _ m.basis]
    have hunit (a : Fin m.dim) : ⟪v, m.rep g (m.basis a)⟫_ℂ = ⟪m.rep g⁻¹ v, m.basis a⟫_ℂ := by
      simpa using (m.isUnitary.inner_map_left g⁻¹ v (m.basis a)).symm
    have hsum : ∑ a : Fin m.dim, ⟪m.basis a, ((InnerProductSpace.rankOne ℂ v v).comp (m.rep g))
          (m.basis a)⟫_ℂ = ⟪m.rep g⁻¹ v, v⟫_ℂ := by
      simp_rw [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
        hunit, mul_comm (⟪m.rep g⁻¹ v, m.basis _⟫_ℂ)]
      rw [show (∑ a : Fin m.dim, ⟪m.basis a, v⟫_ℂ * ⟪m.rep g⁻¹ v, m.basis a⟫_ℂ) =
          ⟪m.rep g⁻¹ v, ∑ a : Fin m.dim, ⟪m.basis a, v⟫_ℂ • m.basis a⟫_ℂ by
        simp [inner_sum, inner_smul_right], m.basis.sum_repr' v]
    exact hsum.trans (by rw [m.isUnitary.inner_map_left, inv_inv])

section CompactGroup

variable [CompactSpace G]

/-- Bi-invariant subgroup averaging of an irreducible character equals its spherical trace. -/
theorem biInvariantAverage_character (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G) :
    biInvariantAverage K (character m.rep m.continuous_rep) = sphericalTraceCharacter K m := by
  ext g; rw [biInvariantAverage_apply, sphericalTraceCharacter_apply]
  have hP := subgroupProjector_eq_integral K m
  have hint : Integrable (fun k : K ↦ m.rep (k : G)) (haarProb K) :=
    (m.continuous_rep.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinner : ∀ k₁ : K,
      ∫ k₂ : K, character m.rep m.continuous_rep ((k₁ : G) * g * (k₂ : G)) ∂haarProb K =
        LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
          (((m.rep (k₁ : G)).comp (m.rep g)).comp
            (subgroupProjector K m.rep m.continuous_rep)).toLinearMap := fun k₁ ↦ by
    have hc := ((traceCLM ℂ (EuclideanSpace ℂ (Fin m.dim))).comp
      (ContinuousLinearMap.compL ℂ _ _ _ ((m.rep (k₁ : G)).comp (m.rep g)))).integral_comp_comm
      hint
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      traceCLM_apply] at hc; rw [← hP] at hc
    refine (integral_congr_ae (Filter.Eventually.of_forall fun k₂ ↦ ?_)).trans hc
    rw [character_apply, map_mul, map_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.mul_def]
  simp_rw [hinner]
  have hc₂ := ((traceCLM ℂ (EuclideanSpace ℂ (Fin m.dim))).comp
    ((ContinuousLinearMap.compL ℂ _ _ _).flip
      ((m.rep g).comp (subgroupProjector K m.rep m.continuous_rep)))).integral_comp_comm hint
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, traceCLM_apply] at hc₂; rw [← hP] at hc₂
  rw [(integral_congr_ae (Filter.Eventually.of_forall fun k₁ ↦ by
      rw [ContinuousLinearMap.comp_assoc])).trans hc₂]
  simp only [ContinuousLinearMap.toLinearMap_comp]
  rw [LinearMap.trace_comp_comm'
      ((m.rep g).toLinearMap ∘ₗ (subgroupProjector K m.rep m.continuous_rep).toLinearMap)
      (subgroupProjector K m.rep m.continuous_rep).toLinearMap,
    LinearMap.comp_assoc, ← ContinuousLinearMap.toLinearMap_comp, subgroupProjector_comp_self]
  exact (LinearMap.trace_comp_comm' (m.rep g).toLinearMap
    (subgroupProjector K m.rep m.continuous_rep).toLinearMap).symm

/-- Uniform $M$-test summability in `C(G, ℂ)` of the spherical heat modes. -/
theorem summable_sphericalHeatTerm {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    (K : Subgroup G) [CompactSpace K] {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    Summable fun i : ι ↦ sphericalHeatTerm K (models i) (Real.exp (-t * lam i)) := by
  refine Summable.of_norm_bounded hsum fun i ↦
    (ContinuousMap.norm_le _ (by positivity)).2 fun g ↦ ?_
  rw [sphericalHeatTerm_apply, norm_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (norm_sphericalTraceCharacter_le K (models i) g)
    (by positivity)).trans_eq (by ring)

/-- Continuity of `sphericalHeatKernel models lam K t` under spectral $M$-test summability. -/
theorem continuous_sphericalHeatKernel {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    (K : Subgroup G) [CompactSpace K] {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    Continuous (sphericalHeatKernel models lam K t) := by
  have heq : sphericalHeatKernel models lam K t =
      ⇑(∑' i : ι, sphericalHeatTerm K (models i) (Real.exp (-t * lam i))) := by
    ext g
    rw [tsum_continuousMap_apply (summable_sphericalHeatTerm K hsum) g, sphericalHeatKernel_apply]
    exact tsum_congr fun i ↦ (sphericalHeatTerm_apply K (models i) _ g).symm
  exact heq ▸ ContinuousMap.continuous _

/-- Evaluation of `sphericalHeatKernelC` at `g : G` under spectral $M$-test summability. -/
theorem sphericalHeatKernelC_apply {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    (K : Subgroup G) [CompactSpace K] {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) (g : G) :
    sphericalHeatKernelC models lam K t g = sphericalHeatKernel models lam K t g := by
  rw [sphericalHeatKernelC_def, dite_eq_left (continuous_sphericalHeatKernel K hsum),
    ContinuousMap.coe_mk]

/-- Uniform norm `HasSum` expansion of `sphericalHeatKernelC` in `C(G, ℂ)`. -/
theorem hasSum_sphericalHeatKernelC {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    (K : Subgroup G) [CompactSpace K] {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    HasSum (fun i : ι ↦ sphericalHeatTerm K (models i) (Real.exp (-t * lam i)))
      (sphericalHeatKernelC models lam K t) := by
  have hs := summable_sphericalHeatTerm K hsum; convert hs.hasSum; ext g
  rw [sphericalHeatKernelC_apply K hsum g, tsum_continuousMap_apply hs g,
    sphericalHeatKernel_apply]
  exact tsum_congr fun i ↦ sphericalHeatTerm_apply K (models i) _ g

/-- $K$-spherical heat convolution operator on `Lp ℂ 2 (haarProb G)`. -/
noncomputable def sphericalHeatOperator (models : ι → IrrepModel ℂ G) (lam : ι → ℝ)
    (K : Subgroup G) [CompactSpace K] (t : ℝ) :
    Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G) :=
  convolutionOperator (sphericalHeatKernelC models lam K t)

/-- Definitional unfolding of `ContRepresentation.sphericalHeatOperator`. -/
theorem sphericalHeatOperator_def (models : ι → IrrepModel ℂ G) (lam : ι → ℝ) (K : Subgroup G)
    [CompactSpace K] (t : ℝ) :
    sphericalHeatOperator models lam K t =
      convolutionOperator (sphericalHeatKernelC models lam K t) := by rw [sphericalHeatOperator]

/-- Averaging `invariantHeatKernelC` over `K × K` produces `sphericalHeatKernelC`. -/
theorem biInvariantAverage_invariantHeatKernelC {models : ι → IrrepModel ℂ G} {lam : ι → ℝ}
    (K : Subgroup G) [CompactSpace K] {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) :
    biInvariantAverage K (invariantHeatKernelC models lam t) =
      sphericalHeatKernelC models lam K t := by
  have hhas := (hasSum_invariantHeatKernelC hsum).map (biInvariantAverage K)
    (biInvariantAverage K).continuous
  simp_rw [Function.comp_def, invariantHeatTerm_def, map_smul, biInvariantAverage_character,
    ← sphericalHeatTerm_def] at hhas
  exact hhas.unique (hasSum_sphericalHeatKernelC K hsum)

/-- Operator-valued Fourier coefficient of `sphericalHeatKernelC`. -/
theorem fourierOp_sphericalHeatKernelC {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (K : Subgroup G) [CompactSpace K] {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i)) (i₀ : ι) :
    (models i₀).fourierOp (sphericalHeatKernelC models lam K t) =
      (Real.exp (-t * lam i₀) : ℂ) •
        subgroupProjector K (models i₀).rep (models i₀).continuous_rep := by
  let _ := Classical.decEq ι
  let F : ∀ j : ι, EuclideanSpace ℂ (Fin (models j).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models j).dim) := fun j ↦
    (Real.exp (-t * lam j) : ℂ) • subgroupProjector K (models j).rep (models j).continuous_rep
  have hhas := (hasSum_sphericalHeatKernelC K hsum).map (fourierOpCLM (models i₀))
    (fourierOpCLM (models i₀)).continuous
  have hterm : ∀ i : ι,
      (fourierOpCLM (models i₀)) (sphericalHeatTerm K (models i) (Real.exp (-t * lam i))) =
        if i = i₀ then F i₀ else 0 := fun i ↦ by
    have hsyn : sphericalHeatTerm K (models i) (Real.exp (-t * lam i)) =
        fourierSynthesis models {i} F := by
      ext x; rw [sphericalHeatTerm_apply, fourierSynthesis_apply, Finset.sum_singleton,
        sphericalTraceCharacter_apply]; dsimp only [F]
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul,
        smul_eq_mul, mul_assoc]; congr 2; simp only [ContinuousLinearMap.toLinearMap_comp]
      exact LinearMap.trace_comp_comm' ((models i).rep x).toLinearMap
        (subgroupProjector K (models i).rep (models i).continuous_rep).toLinearMap
    rw [fourierOpCLM_apply, hsyn, fourierOp_fourierSynthesis hskel {i} F i₀]
    simp only [Finset.mem_singleton, eq_comm (a := i₀)]
  simp_rw [Function.comp_def, hterm] at hhas; exact hhas.unique (hasSum_ite_eq i₀ (F i₀))

/-- **Chapman–Kolmogorov identity for `sphericalHeatKernelC`** under `continuousConv`. -/
theorem continuousConv_sphericalHeatKernelC_add {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i)
    (K : Subgroup G) [CompactSpace K] {t s : ℝ} (hs : 0 ≤ s)
    (hsum_t : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    (hsum_s : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-s * lam i)) :
    continuousConv (sphericalHeatKernelC models lam K t) (sphericalHeatKernelC models lam K s) =
      sphericalHeatKernelC models lam K (t + s) := by
  have hadd := summable_invariantHeatKernel_of_le hlam (le_add_of_nonneg_right hs) hsum_t
  refine hskel.eq_of_fourierOp_eq_continuousMap fun i ↦ ?_
  rw [continuousConv_def, (models i).fourierOp_convolutionCLM,
    fourierOp_sphericalHeatKernelC hskel K hsum_t i,
    (models i).fourierOp_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) _),
    fourierOp_sphericalHeatKernelC hskel K hsum_s i,
    fourierOp_sphericalHeatKernelC hskel K hadd i,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, subgroupProjector_comp_self,
    smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring_nf

/-- **Pointwise Chapman–Kolmogorov integral identity for the $K$-spherical heat kernel**. -/
theorem sphericalHeatKernel_conv_eq_add {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i)
    (K : Subgroup G) [CompactSpace K] {t s : ℝ} (hs : 0 ≤ s)
    (hsum_t : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    (hsum_s : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-s * lam i)) (g : G) :
    ∫ y : G, sphericalHeatKernel models lam K t (g * y⁻¹) * sphericalHeatKernel models lam K s y
        ∂haarProb G = sphericalHeatKernel models lam K (t + s) g := by
  have hadd := summable_invariantHeatKernel_of_le hlam (le_add_of_nonneg_right hs) hsum_t
  have hconv := congrArg (fun f : C(G, ℂ) ↦ f g)
    (continuousConv_sphericalHeatKernelC_add hskel hlam K hs hsum_t hsum_s)
  rw [continuousConv_apply_eq_integral_mul_inv, sphericalHeatKernelC_apply K hadd g] at hconv
  refine (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)).symm.trans hconv
  rw [sphericalHeatKernelC_apply K hsum_t (g * y⁻¹), sphericalHeatKernelC_apply K hsum_s y]

/-- **Semigroup composition law for the $K$-spherical heat operator** on `Lp ℂ 2 (haarProb G)`. -/
theorem sphericalHeatOperator_add {models : ι → IrrepModel ℂ G} (hskel : IsIrrepSkeleton models)
    {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i) (K : Subgroup G) [CompactSpace K] {t s : ℝ}
    (hs : 0 ≤ s)
    (hsum_t : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    (hsum_s : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-s * lam i)) :
    sphericalHeatOperator models lam K t ∘L sphericalHeatOperator models lam K s =
      sphericalHeatOperator models lam K (t + s) := by
  have hadd := summable_invariantHeatKernel_of_le hlam (le_add_of_nonneg_right hs) hsum_t
  refine ContinuousLinearMap.ext fun f ↦ eq_of_fourierOp_eq_l2 hskel fun i ↦ ?_
  have hcomp (k : C(G, ℂ)) (u : Lp ℂ 2 (haarProb G)) :
      (models i).fourierOp (convolutionOperator k u) =
        (models i).fourierOp u ∘L (models i).fourierOp k := by
    rw [(models i).fourierOp_congr_ae (coeFn_convolutionOperator k u),
      (models i).fourierOp_convolutionCLM]
  simp only [ContinuousLinearMap.comp_apply, sphericalHeatOperator_def]
  rw [hcomp, hcomp, hcomp, fourierOp_sphericalHeatKernelC hskel K hsum_t i,
    fourierOp_sphericalHeatKernelC hskel K hsum_s i,
    fourierOp_sphericalHeatKernelC hskel K hadd i]
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_assoc, subgroupProjector_comp_self, smul_smul,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring_nf

/-- Unit mass of the $K$-spherical heat kernel when the trivial mode has `lam i₀ = 0`. -/
theorem integral_sphericalHeatKernel_eq_one {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (K : Subgroup G) [CompactSpace K] {t : ℝ}
    (hsum : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    {i₀ : ι} (htriv : ∀ g : G, (models i₀).rep g = 1) (hlam0 : lam i₀ = 0) :
    ∫ g : G, sphericalHeatKernel models lam K t g ∂haarProb G = 1 := by
  have hfour := fourierOp_sphericalHeatKernelC hskel K hsum i₀
  have hP1 : subgroupProjector K (models i₀).rep (models i₀).continuous_rep =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models i₀).dim)) := by
    ext v; rw [subgroupProjector_apply]; simp [htriv]
  rw [fourierOp_of_rep_eq_one (models i₀) htriv, hP1, hlam0, mul_zero, Real.exp_zero,
    Complex.ofReal_one] at hfour
  have := (models i₀).isIrreducible.nontrivial
  exact (integral_congr_ae (Filter.Eventually.of_forall fun g ↦
    (sphericalHeatKernelC_apply K hsum g).symm)).trans
    (smul_left_injective ℂ clm_id_ne_zero hfour)

/-- Closed-subgroup specialization of `sphericalHeatKernel_conv_eq_add`. -/
theorem sphericalHeatKernel_conv_eq_add_of_isClosed {models : ι → IrrepModel ℂ G}
    (hskel : IsIrrepSkeleton models) {lam : ι → ℝ} (hlam : ∀ i : ι, 0 ≤ lam i)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) {t s : ℝ} (hs : 0 ≤ s)
    (hsum_t : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-t * lam i))
    (hsum_s : Summable fun i : ι ↦ ((models i).dim : ℝ) ^ 2 * Real.exp (-s * lam i)) (g : G) :
    let _ : CompactSpace K := compactSpace_of_isClosed_subgroup hK
    ∫ y : G, sphericalHeatKernel models lam K t (g * y⁻¹) * sphericalHeatKernel models lam K s y
        ∂haarProb G = sphericalHeatKernel models lam K (t + s) g := by
  let _ : CompactSpace K := compactSpace_of_isClosed_subgroup hK
  exact sphericalHeatKernel_conv_eq_add hskel hlam K hs hsum_t hsum_s g

end CompactGroup

end SphericalHeatKernel

section CircleWitness

private lemma int_natAbs_le_sq (n : ℤ) : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
    nlinarith [show (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 by simp]

private lemma circle_exp_le {c : ℝ} (hc : 0 ≤ c) (n : ℤ) :
    Real.exp (-c * (n : ℝ) ^ 2) ≤ Real.exp (-c * (n.natAbs : ℝ)) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (int_natAbs_le_sq n) (neg_nonpos.mpr hc))

private lemma character_fourierIrrepModel (n : ℤ) (x : Multiplicative (AddCircle (1 : ℝ))) :
    character (fourierIrrepModel 1 n).rep (fourierIrrepModel 1 n).continuous_rep x =
      fourier n (Multiplicative.toAdd x) := by
  rw [character_apply_eq_sum_inner _ (fourierIrrepModel 1 n).continuous_rep
      (fourierIrrepModel 1 n).basis, sum_fin_eq_one_eval (fourierIrrepModel_dim 1 n),
    fourierIrrepModel_rep_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (fourierIrrepModel 1 n).basis.norm_eq_one]
  simp

/-- Standard Laplacian eigenvalue spectrum `n ↦ (2 * π * n)^2` on `S¹`. -/
noncomputable def circleSpectrum (n : ℤ) : ℝ := (2 * Real.pi * (n : ℝ)) ^ 2

/-- Definitional unfolding of `ContRepresentation.circleSpectrum`. -/
theorem circleSpectrum_def (n : ℤ) :
    circleSpectrum n = (2 * Real.pi * (n : ℝ)) ^ 2 := by rw [circleSpectrum]

/-- Non-negativity of `circleSpectrum n`. -/
theorem circleSpectrum_nonneg (n : ℤ) : 0 ≤ circleSpectrum n := by
  rw [circleSpectrum_def]; positivity

/-- Vanishing of `circleSpectrum` at `n = 0`. -/
@[simp] theorem circleSpectrum_zero : circleSpectrum 0 = 0 := by simp [circleSpectrum_def]

/-- Evenness `circleSpectrum (-n) = circleSpectrum n`. -/
@[simp] theorem circleSpectrum_neg (n : ℤ) :
    circleSpectrum (-n) = circleSpectrum n := by simp [circleSpectrum_def]

/-- Summability of the circle heat spectrum `n ↦ d_n^2 * exp(-t * (2π n)^2)` for `t > 0`. -/
theorem summable_circleHeatSpectrum {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ ↦
      ((fourierIrrepModel 1 n).dim : ℝ) ^ 2 * Real.exp (-t * circleSpectrum n) := by
  have hc : 0 < t * (2 * Real.pi) ^ 2 := mul_pos ht (sq_pos_of_pos (by positivity))
  have hnat : Summable fun k : ℕ ↦ Real.exp (-(t * (2 * Real.pi) ^ 2) * (k : ℝ)) :=
    (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)).congr fun k ↦ by rw [mul_comm]
  let g : ℤ → ℝ := fun n ↦ Real.exp (-(t * (2 * Real.pi) ^ 2) * (n.natAbs : ℝ))
  have hg : Summable g := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hnat.congr fun k ↦ by simp [g], hnat.congr fun k ↦ by simp [g]⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hg
  rw [fourierIrrepModel_dim, Nat.cast_one, one_pow, one_mul, circleSpectrum_def,
    show -t * (2 * Real.pi * (n : ℝ)) ^ 2 = -(t * (2 * Real.pi) ^ 2) * (n : ℝ) ^ 2 by ring]
  exact circle_exp_le hc.le n

/-- Heat kernel on the unit circle `S¹ = Multiplicative (AddCircle (1 : ℝ))`. -/
noncomputable def circleHeatKernel (t : ℝ) (x : Multiplicative (AddCircle (1 : ℝ))) : ℂ :=
  invariantHeatKernel (fourierIrrepModel 1) circleSpectrum t x

/-- Definitional unfolding of `ContRepresentation.circleHeatKernel`. -/
theorem circleHeatKernel_def (t : ℝ) :
    circleHeatKernel t = invariantHeatKernel (fourierIrrepModel 1) circleSpectrum t := by
  funext x; rw [circleHeatKernel]

/-- Heat convolution semigroup on `Lp ℂ 2 (haarProb (Multiplicative (AddCircle (1 : ℝ))))`. -/
noncomputable def circleHeatOperator (t : ℝ) :
    Lp ℂ 2 (haarProb (Multiplicative (AddCircle (1 : ℝ)))) →L[ℂ]
      Lp ℂ 2 (haarProb (Multiplicative (AddCircle (1 : ℝ)))) :=
  invariantHeatOperator (fourierIrrepModel 1) circleSpectrum t

/-- Definitional unfolding of `ContRepresentation.circleHeatOperator`. -/
theorem circleHeatOperator_def (t : ℝ) :
    circleHeatOperator t = invariantHeatOperator (fourierIrrepModel 1) circleSpectrum t := by
  rw [circleHeatOperator]

/-- Explicit Fourier series identity for `circleHeatKernel t x`. -/
theorem circleHeatKernel_eq_tsum (t : ℝ) (x : Multiplicative (AddCircle (1 : ℝ))) :
    circleHeatKernel t x =
      ∑' n : ℤ, (Real.exp (-t * (2 * Real.pi * (n : ℝ)) ^ 2) : ℂ) *
        fourier n (Multiplicative.toAdd x) := by
  rw [circleHeatKernel_def, invariantHeatKernel_apply]
  exact tsum_congr fun n ↦ by
    rw [character_fourierIrrepModel, fourierIrrepModel_dim, Nat.cast_one, one_mul,
      circleSpectrum_def]

/-- Continuity of `circleHeatKernel t` for `t > 0`. -/
theorem continuous_circleHeatKernel {t : ℝ} (ht : 0 < t) : Continuous (circleHeatKernel t) :=
  continuous_invariantHeatKernel (summable_circleHeatSpectrum ht)

/-- Strict positivity of `circleHeatKernel t 1` for `t > 0`. -/
theorem circleHeatKernel_one_pos {t : ℝ} (ht : 0 < t) :
    0 < (circleHeatKernel t 1).re ∧ (circleHeatKernel t 1).im = 0 :=
  invariantHeatKernel_one_re_pos (summable_circleHeatSpectrum ht)

/-- Real-valuedness of `circleHeatKernel t x` for all `t : ℝ` and `x ∈ S¹`. -/
theorem circleHeatKernel_real (t : ℝ) (x : Multiplicative (AddCircle (1 : ℝ))) :
    (circleHeatKernel t x).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ((invariantHeatKernel_inv (fourierIrrepModel 1)
    circleSpectrum t x).symm.trans ?_)
  rw [← circleHeatKernel_def, circleHeatKernel_eq_tsum, circleHeatKernel_eq_tsum,
    ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun n ↦ by simp [Equiv.neg_apply, fourier_apply, neg_mul]

/-- Unit Haar mass of `circleHeatKernel t` for `t > 0`. -/
theorem integral_circleHeatKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : Multiplicative (AddCircle (1 : ℝ)), circleHeatKernel t x
        ∂haarProb (Multiplicative (AddCircle (1 : ℝ))) = 1 :=
  integral_invariantHeatKernel_eq_one (isIrrepSkeleton_fourierIrrepModel 1)
    (summable_circleHeatSpectrum ht) (fun _ ↦ by ext v; simp [fourierIrrepModel_rep_apply])
    circleSpectrum_zero

/-- Pointwise Chapman–Kolmogorov identity on `S¹` for `0 < t`, `0 < s`. -/
theorem circleHeatKernel_conv_eq_add {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x : Multiplicative (AddCircle (1 : ℝ))) :
    ∫ y : Multiplicative (AddCircle (1 : ℝ)), circleHeatKernel t (x * y⁻¹) * circleHeatKernel s y
        ∂haarProb (Multiplicative (AddCircle (1 : ℝ))) = circleHeatKernel (t + s) x :=
  invariantHeatKernel_conv_eq_add (isIrrepSkeleton_fourierIrrepModel 1) circleSpectrum_nonneg
    hs.le (summable_circleHeatSpectrum ht) (summable_circleHeatSpectrum hs) x

/-- Semigroup law `circleHeatOperator t ∘L circleHeatOperator s = circleHeatOperator (t + s)`. -/
theorem circleHeatOperator_add {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    circleHeatOperator t ∘L circleHeatOperator s = circleHeatOperator (t + s) :=
  invariantHeatOperator_add (isIrrepSkeleton_fourierIrrepModel 1) circleSpectrum_nonneg hs.le
    (summable_circleHeatSpectrum ht) (summable_circleHeatSpectrum hs)

/-- Classical heat equation (`HasDerivAt`) on `S¹` for `t > 0`. -/
theorem hasDerivAt_circleHeatKernel {t : ℝ} (ht : 0 < t)
    (x : Multiplicative (AddCircle (1 : ℝ))) :
    HasDerivAt (fun s : ℝ ↦ circleHeatKernel s x)
      (invariantHeatTimeDeriv (fourierIrrepModel 1) circleSpectrum t x) t :=
  hasDerivAt_invariantHeatKernel circleSpectrum_nonneg
    (fun _ hs ↦ summable_circleHeatSpectrum hs) ht x

end CircleWitness

section SU2Witness

open TauCeti.SU2

private lemma su2_weight_le {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ((d : ℝ) + 1) ^ 2 * Real.exp (-(2 * a) * ((d : ℝ) * ((d : ℝ) + 2))) ≤
      (a⁻¹ + 1) * Real.exp (-a * (d : ℝ)) := by
  let x : ℝ := (d : ℝ) * ((d : ℝ) + 2); have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have h1 := mul_exp_neg_le_inv_mul_exp ha le_rfl hx_nn
  have h2 : Real.exp (-(2 * a) * x) ≤ Real.exp (-a * x) := Real.exp_le_exp.mpr (by nlinarith)
  have hsum : ((d : ℝ) + 1) ^ 2 * Real.exp (-(2 * a) * x) ≤ (a⁻¹ + 1) * Real.exp (-a * x) := by
    rw [show ((d : ℝ) + 1) ^ 2 = x + 1 by dsimp [x]; ring, add_mul, one_mul]; linarith
  exact hsum.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (by dsimp [x]; nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d])
    (neg_nonpos.mpr ha.le))) (by positivity))

private lemma su2IrrepModel_zero_rep (g : SU2) : (su2IrrepModel 0).rep g = 1 := by
  have hdim : (su2IrrepModel 0).dim = 1 := su2IrrepModel_dim 0
  let i0 : Fin (su2IrrepModel 0).dim := ⟨0, hdim ▸ zero_lt_one⟩
  let e0 := (su2IrrepModel 0).basis i0
  have htr_e0 : ⟪e0, (su2IrrepModel 0).rep g e0⟫_ℂ = 1 := by
    have htr : LinearMap.trace ℂ _ ((su2IrrepModel 0).rep g).toLinearMap = 1 := by
      rw [← character_apply _ (su2IrrepModel 0).continuous_rep, character_su2IrrepModel,
        symPowerCharacter_zero, ContinuousMap.coe_one, Pi.one_apply]
    rw [← htr, LinearMap.trace_eq_sum_inner _ (su2IrrepModel 0).basis, sum_fin_eq_one_eval hdim]
    rfl
  have heq : (su2IrrepModel 0).rep g e0 = e0 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by rw [norm_sub_sq (𝕜 := ℂ), (su2IrrepModel 0).isUnitary.norm_map,
      (su2IrrepModel 0).basis.norm_eq_one i0, ← inner_conj_symm _ e0, htr_e0]; norm_num)))
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = ⟪e0, v⟫_ℂ • e0 :=
    ((su2IrrepModel 0).basis.sum_repr' v).symm.trans (sum_fin_eq_one_eval hdim _)
  rw [one_apply_eq_self]; conv_lhs => rw [hv, map_smul, heq, ← hv]

/-- Casimir / Laplacian spectrum `d ↦ d * (d + 2)` on `SU(2)`. -/
noncomputable def su2CasimirSpectrum (d : ℕ) : ℝ := (d : ℝ) * ((d : ℝ) + 2)

/-- Definitional unfolding of `ContRepresentation.su2CasimirSpectrum`. -/
theorem su2CasimirSpectrum_def (d : ℕ) :
    su2CasimirSpectrum d = (d : ℝ) * ((d : ℝ) + 2) := by rw [su2CasimirSpectrum]

/-- Non-negativity of `su2CasimirSpectrum d`. -/
theorem su2CasimirSpectrum_nonneg (d : ℕ) : 0 ≤ su2CasimirSpectrum d := by
  rw [su2CasimirSpectrum_def]; positivity

/-- Vanishing of `su2CasimirSpectrum` at `d = 0`. -/
@[simp] theorem su2CasimirSpectrum_zero :
    su2CasimirSpectrum 0 = 0 := by simp [su2CasimirSpectrum_def]

/-- Summability of the `SU(2)` heat kernel weights for `t > 0`. -/
theorem summable_su2HeatSpectrum {t : ℝ} (ht : 0 < t) :
    Summable fun d : ℕ ↦
      ((su2IrrepModel d).dim : ℝ) ^ 2 * Real.exp (-t * su2CasimirSpectrum d) := by
  have ht2 : 0 < t / 2 := half_pos ht
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun d ↦ ?_)
    (((Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ht2)).congr fun d ↦ by
      rw [mul_comm]).mul_left ((t / 2)⁻¹ + 1))
  rw [su2IrrepModel_dim, Nat.cast_add, Nat.cast_one, su2CasimirSpectrum_def,
    show -t = -(2 * (t / 2)) by ring]
  exact su2_weight_le ht2 d

/-- Spectral invariant heat kernel on `SU(2)`. -/
noncomputable def su2HeatKernel (t : ℝ) (g : SU2) : ℂ :=
  invariantHeatKernel su2IrrepModel su2CasimirSpectrum t g

/-- Definitional unfolding of `ContRepresentation.su2HeatKernel`. -/
theorem su2HeatKernel_def (t : ℝ) :
    su2HeatKernel t = invariantHeatKernel su2IrrepModel su2CasimirSpectrum t := by
  funext g; rw [su2HeatKernel]

/-- Heat convolution semigroup on `Lp ℂ 2 (haarProb SU2)`. -/
noncomputable def su2HeatOperator (t : ℝ) :
    Lp ℂ 2 (haarProb SU2) →L[ℂ] Lp ℂ 2 (haarProb SU2) :=
  invariantHeatOperator su2IrrepModel su2CasimirSpectrum t

/-- Definitional unfolding of `ContRepresentation.su2HeatOperator`. -/
theorem su2HeatOperator_def (t : ℝ) :
    su2HeatOperator t = invariantHeatOperator su2IrrepModel su2CasimirSpectrum t := by
  rw [su2HeatOperator]

/-- Explicit character series identity for `su2HeatKernel t g`. -/
theorem su2HeatKernel_eq_tsum (t : ℝ) (g : SU2) :
    su2HeatKernel t g =
      ∑' d : ℕ, ((d + 1 : ℕ) : ℂ) * (Real.exp (-t * ((d : ℝ) * ((d : ℝ) + 2))) : ℂ) *
        symPowerCharacter d g := by
  rw [su2HeatKernel_def, invariantHeatKernel_apply]
  exact tsum_congr fun d ↦ by
    rw [character_su2IrrepModel, su2IrrepModel_dim, su2CasimirSpectrum_def]

/-- Continuity of `su2HeatKernel t` for `t > 0`. -/
theorem continuous_su2HeatKernel {t : ℝ} (ht : 0 < t) : Continuous (su2HeatKernel t) :=
  continuous_invariantHeatKernel (summable_su2HeatSpectrum ht)

/-- Conjugation invariance of `su2HeatKernel t`. -/
theorem su2HeatKernel_conj (t : ℝ) (u g : SU2) :
    su2HeatKernel t (u * g * u⁻¹) = su2HeatKernel t g :=
  invariantHeatKernel_conj su2IrrepModel su2CasimirSpectrum t u g

/-- Real-valuedness of `su2HeatKernel t g` for all `t : ℝ` and `g : SU2`. -/
theorem su2HeatKernel_real (t : ℝ) (g : SU2) : (su2HeatKernel t g).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [su2HeatKernel_def, invariantHeatKernel_apply, Complex.conj_tsum]
  exact tsum_congr fun d ↦ by
    rw [character_su2IrrepModel, symPowerCharacter_apply, map_mul, map_mul, map_natCast,
      Complex.conj_ofReal, conj_character_symPower]

/-- Strict positivity of `su2HeatKernel t 1` for `t > 0`. -/
theorem su2HeatKernel_one_pos {t : ℝ} (ht : 0 < t) :
    0 < (su2HeatKernel t 1).re ∧ (su2HeatKernel t 1).im = 0 :=
  invariantHeatKernel_one_re_pos (summable_su2HeatSpectrum ht)

/-- Unit Haar mass `∫ g, su2HeatKernel t g ∂haarProb SU2 = 1` for `t > 0`. -/
theorem integral_su2HeatKernel {t : ℝ} (ht : 0 < t) :
    ∫ g : SU2, su2HeatKernel t g ∂haarProb SU2 = 1 :=
  integral_invariantHeatKernel_eq_one isIrrepSkeleton_su2IrrepModel
    (summable_su2HeatSpectrum ht) su2IrrepModel_zero_rep su2CasimirSpectrum_zero

/-- Weyl integration formula specialization for `su2HeatKernel t` (`t > 0`). -/
theorem weyl_integration_su2HeatKernel {t : ℝ} (ht : 0 < t) :
    (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi,
        su2HeatKernel t (torusExp θ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) = 1 := by
  rw [← weyl_integration_formula (continuous_su2HeatKernel ht) (su2HeatKernel_conj t)]
  exact integral_su2HeatKernel ht

/-- Pointwise Chapman–Kolmogorov identity on `SU(2)` for `0 < t`, `0 < s`. -/
theorem su2HeatKernel_conv_eq_add {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (g : SU2) :
    ∫ y : SU2, su2HeatKernel t (g * y⁻¹) * su2HeatKernel s y ∂haarProb SU2 =
      su2HeatKernel (t + s) g :=
  invariantHeatKernel_conv_eq_add isIrrepSkeleton_su2IrrepModel su2CasimirSpectrum_nonneg
    hs.le (summable_su2HeatSpectrum ht) (summable_su2HeatSpectrum hs) g

/-- Semigroup law `su2HeatOperator t ∘L su2HeatOperator s = su2HeatOperator (t + s)`. -/
theorem su2HeatOperator_add {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    su2HeatOperator t ∘L su2HeatOperator s = su2HeatOperator (t + s) :=
  invariantHeatOperator_add isIrrepSkeleton_su2IrrepModel su2CasimirSpectrum_nonneg hs.le
    (summable_su2HeatSpectrum ht) (summable_su2HeatSpectrum hs)

/-- Heat equation (`HasDerivAt`) on `SU(2)` for `t > 0`. -/
theorem hasDerivAt_su2HeatKernel {t : ℝ} (ht : 0 < t) (g : SU2) :
    HasDerivAt (fun s : ℝ ↦ su2HeatKernel s g)
      (invariantHeatTimeDeriv su2IrrepModel su2CasimirSpectrum t g) t :=
  hasDerivAt_invariantHeatKernel su2CasimirSpectrum_nonneg
    (fun _ hs ↦ summable_su2HeatSpectrum hs) ht g

end SU2Witness

end ContRepresentation
