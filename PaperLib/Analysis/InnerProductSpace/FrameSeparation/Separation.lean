module

public import PaperLib.Analysis.InnerProductSpace.FrameSeparation.Duals

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Joint Concentration, Cluster Coherence, and $\ell^1$ Frame Separation

Extended-nonnegative $\ell^1$ analysis norms, $\delta$-relative sparsity, joint concentration,
cluster coherence over synthesis pseudo-duals, sharp $\ell^2$-recovery bounds for $\ell^1$
separation minimizers, weak-star compactness existence of minimizers, and sharpness witnesses.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- Extended $\ell^1$ analysis norms & sparsity (`PaperLib.InnerProductSpace`): `analysisL1Norm`,
  `analysisL1NormUniv`, `IsRelativelySparse`, `IsL1SeparationMinimizer`.
- Joint concentration & cluster coherence (`PaperLib.InnerProductSpace`): `jointConcentration`,
  `clusterCoherence`, `dualClusterCoherence`.

## Main results

- Analysis-norm properties & lower frame bound (`PaperLib.InnerProductSpace`):
  `analysisL1Norm_add_compl`, `analysisL1Norm_sub_le`, `analysisL1NormUniv_sub_le`,
  `analysisL1NormUniv_eq_zero_iff_forall_inner_eq_zero`,
  `IsHilbertFrame.mul_norm_le_toReal_analysisL1NormUniv`.
- Concentration & coherence bounds (`PaperLib.InnerProductSpace`):
  `IsHilbertFrame.analysisL1Norm_add_le_jointConcentration`,
  `jointConcentration_le_max_clusterCoherence`, `jointConcentration_le_dualClusterCoherence`.
- Recovery bounds & minimizer existence (`PaperLib.InnerProductSpace`):
  `norm_sub_add_norm_sub_le_of_jointConcentration`,
  `norm_sub_add_norm_sub_le_max_of_jointConcentration`,
  `norm_sub_add_norm_sub_le_of_jointConcentration_of_isParsevalFrame`,
  `norm_sub_add_norm_sub_le_of_jointConcentration_of_finite`,
  `norm_sub_add_norm_sub_le_max_of_jointConcentration_of_finite`,
  `norm_sub_add_norm_sub_le_of_dualClusterCoherence`,
  `norm_sub_add_norm_sub_le_max_of_dualClusterCoherence`,
  `norm_sub_add_norm_sub_le_of_pseudoDual`,
  `norm_sub_add_norm_sub_le_max_of_pseudoDual`,
  `norm_sub_add_norm_sub_le_of_parsevalClusterCoherence`,
  `norm_sub_add_norm_sub_le_of_dualClusterCoherence_of_finite`,
  `norm_sub_add_norm_sub_le_max_of_dualClusterCoherence_of_finite`,
  `exists_isL1SeparationMinimizer`.
- Positive witness & sharpness counterexamples (`PaperLib.InnerProductSpace`):
  `exists_parseval_separation_witness_finTwo`,
  `exists_scaled_tightFrame_upperBound_counterexample`,
  `exists_infinite_l1_counterexample`.

## References

- D. L. Donoho and G. Kutyniok, *Microlocal Analysis of the Geometric Separation Problem*,
  Comm. Pure Appl. Math. **66** (2013), 1–47, doi:10.1002/cpa.21418.
- D. L. Donoho and G. Kutyniok, *Clustered Sparsity and Separation of Cartoon and Texture*,
  SIAM J. Imaging Sci. **6** (2013), no. 1, 560–596, doi:10.1137/120874990.
- D. L. Donoho and M. Elad, *Optimally sparse representation in general (nonorthogonal)
  dictionaries via $\ell^1$ minimization*, Proc. Natl. Acad. Sci. USA **100** (2003), no. 5,
  2197–2202, doi:10.1073/pnas.0437847100.
- M. Elad, J.-L. Starck, P. Querré, and D. L. Donoho, *Simultaneous cartoon and texture image
  inpainting using morphological component analysis (MCA)*, Appl. Comput. Harmon. Anal. **19**
  (2005), no. 3, 340–358, doi:10.1016/j.acha.2005.03.005.
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*,
  Birkhäuser, New York, 2013, doi:10.1007/978-0-8176-4948-7.
- O. Christensen, *An Introduction to Frames and Riesz Bases*, 2nd ed.,
  Birkhäuser, Cham, 2016, doi:10.1007/978-3-319-25613-9.
-/

open Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

public noncomputable section

/-! ### Extended $\ell^1$ analysis norms and relative sparsity -/

section L1AnalysisNorm

variable (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Restricted extended-nonnegative $\ell^1(\Lambda)$ analysis norm
`∑' i : Λ, ‖⟪v i, x⟫_𝕜‖₊` of `x : H` with respect to `v : ι → H`. -/
def analysisL1Norm (v : ι → H) (Λ : Set ι) (x : H) : ℝ≥0∞ :=
  ∑' i : Λ, (‖⟪v i, x⟫_𝕜‖₊ : ℝ≥0∞)

/-- Definitional equation for `PaperLib.InnerProductSpace.analysisL1Norm`. -/
theorem analysisL1Norm_def (v : ι → H) (Λ : Set ι) (x : H) :
    analysisL1Norm 𝕜 v Λ x = ∑' i : Λ, (‖⟪v i, x⟫_𝕜‖₊ : ℝ≥0∞) := by rfl

/-- Full extended-nonnegative $\ell^1(\iota)$ analysis norm
`∑' i : ι, ‖⟪v i, x⟫_𝕜‖₊` of `x : H` with respect to `v : ι → H`. -/
def analysisL1NormUniv (v : ι → H) (x : H) : ℝ≥0∞ :=
  ∑' i : ι, (‖⟪v i, x⟫_𝕜‖₊ : ℝ≥0∞)

/-- Definitional equation for `PaperLib.InnerProductSpace.analysisL1NormUniv`. -/
theorem analysisL1NormUniv_def (v : ι → H) (x : H) :
    analysisL1NormUniv 𝕜 v x = ∑' i : ι, (‖⟪v i, x⟫_𝕜‖₊ : ℝ≥0∞) := by rfl

variable {𝕜}

/-- The restricted $\ell^1$ analysis norm of `0` is `0`. -/
@[simp]
theorem analysisL1Norm_zero (v : ι → H) (Λ : Set ι) :
    analysisL1Norm 𝕜 v Λ 0 = 0 := by simp [analysisL1Norm]

/-- The full $\ell^1$ analysis norm of `0` is `0`. -/
@[simp]
theorem analysisL1NormUniv_zero (v : ι → H) :
    analysisL1NormUniv 𝕜 v 0 = 0 := by simp [analysisL1NormUniv]

/-- The $\ell^1$ analysis norm restricted to the empty set `∅` is `0`. -/
@[simp]
theorem analysisL1Norm_empty (v : ι → H) (x : H) :
    analysisL1Norm 𝕜 v ∅ x = 0 := by simp [analysisL1Norm]

/-- The $\ell^1$ analysis norm restricted to `Set.univ` equals `analysisL1NormUniv`. -/
@[simp]
theorem analysisL1Norm_univ (v : ι → H) (x : H) :
    analysisL1Norm 𝕜 v Set.univ x = analysisL1NormUniv 𝕜 v x :=
  tsum_univ (fun i ↦ (‖⟪v i, x⟫_𝕜‖₊ : ℝ≥0∞))

/-- Symmetry of `analysisL1Norm` under negation. -/
@[simp]
theorem analysisL1Norm_neg (v : ι → H) (Λ : Set ι) (x : H) :
    analysisL1Norm 𝕜 v Λ (-x) = analysisL1Norm 𝕜 v Λ x := by simp [analysisL1Norm]

/-- Symmetry of `analysisL1NormUniv` under negation. -/
@[simp]
theorem analysisL1NormUniv_neg (v : ι → H) (x : H) :
    analysisL1NormUniv 𝕜 v (-x) = analysisL1NormUniv 𝕜 v x := by simp [analysisL1NormUniv]

/-- Positive homogeneity of `analysisL1Norm` under scalar multiplication. -/
theorem analysisL1Norm_smul (v : ι → H) (Λ : Set ι) (c : 𝕜) (x : H) :
    analysisL1Norm 𝕜 v Λ (c • x) = (‖c‖₊ : ℝ≥0∞) * analysisL1Norm 𝕜 v Λ x := by
  simp only [analysisL1Norm, inner_smul_right, nnNorm_mul, ENNReal.coe_mul, ENNReal.tsum_mul_left]

/-- Positive homogeneity of `analysisL1NormUniv` under scalar multiplication. -/
theorem analysisL1NormUniv_smul (v : ι → H) (c : 𝕜) (x : H) :
    analysisL1NormUniv 𝕜 v (c • x) = (‖c‖₊ : ℝ≥0∞) * analysisL1NormUniv 𝕜 v x := by
  simp only [analysisL1NormUniv, inner_smul_right, nnNorm_mul, ENNReal.coe_mul,
    ENNReal.tsum_mul_left]

/-- Subadditivity of `analysisL1Norm`. -/
theorem analysisL1Norm_add_le (v : ι → H) (Λ : Set ι) (x y : H) :
    analysisL1Norm 𝕜 v Λ (x + y) ≤ analysisL1Norm 𝕜 v Λ x + analysisL1Norm 𝕜 v Λ y := by
  simp only [analysisL1Norm, ← tsum_add]
  refine tsum_le_tsum fun i ↦ ?_
  rw [inner_add_right, ← ENNReal.coe_add, ENNReal.coe_le_coe]; exact nnNorm_add_le _ _

/-- Subadditivity of `analysisL1NormUniv`. -/
theorem analysisL1NormUniv_add_le (v : ι → H) (x y : H) :
    analysisL1NormUniv 𝕜 v (x + y) ≤ analysisL1NormUniv 𝕜 v x + analysisL1NormUniv 𝕜 v y := by
  simpa using analysisL1Norm_add_le (𝕜 := 𝕜) v Set.univ x y

/-- Triangle inequality for differences in `analysisL1Norm`. -/
theorem analysisL1Norm_sub_le (v : ι → H) (Λ : Set ι) (x y : H) :
    analysisL1Norm 𝕜 v Λ (x - y) ≤ analysisL1Norm 𝕜 v Λ x + analysisL1Norm 𝕜 v Λ y := by
  rw [sub_eq_add_neg]
  exact (analysisL1Norm_add_le v Λ x (-y)).trans_eq (by rw [analysisL1Norm_neg])

/-- Triangle inequality for differences in `analysisL1NormUniv`. -/
theorem analysisL1NormUniv_sub_le (v : ι → H) (x y : H) :
    analysisL1NormUniv 𝕜 v (x - y) ≤ analysisL1NormUniv 𝕜 v x + analysisL1NormUniv 𝕜 v y := by
  simpa using analysisL1Norm_sub_le (𝕜 := 𝕜) v Set.univ x y

/-- Complementary coordinate decomposition
`analysisL1Norm 𝕜 v Λ x + analysisL1Norm 𝕜 v Λᶜ x = analysisL1NormUniv 𝕜 v x`. -/
theorem analysisL1Norm_add_compl (v : ι → H) (Λ : Set ι) (x : H) :
    analysisL1Norm 𝕜 v Λ x + analysisL1Norm 𝕜 v Λᶜ x = analysisL1NormUniv 𝕜 v x := by
  classical
  have h1 : analysisL1Norm 𝕜 v Λ x =
      ∑' i : ι, Λ.indicator (fun j ↦ (‖⟪v j, x⟫_𝕜‖₊ : ℝ≥0∞)) i :=
    _root_.tsum_subtype Λ (fun j ↦ (‖⟪v j, x⟫_𝕜‖₊ : ℝ≥0∞))
  have h2 : analysisL1Norm 𝕜 v Λᶜ x =
      ∑' i : ι, Λᶜ.indicator (fun j ↦ (‖⟪v j, x⟫_𝕜‖₊ : ℝ≥0∞)) i :=
    _root_.tsum_subtype Λᶜ (fun j ↦ (‖⟪v j, x⟫_𝕜‖₊ : ℝ≥0∞))
  rw [h1, h2, analysisL1NormUniv, ← tsum_add]
  congr 1; ext i; by_cases hi : i ∈ Λ <;> simp [hi]

/-- Monotonicity of `analysisL1Norm` with respect to subset inclusion. -/
theorem analysisL1Norm_mono (v : ι → H) {Λ₁ Λ₂ : Set ι} (h : Λ₁ ⊆ Λ₂) (x : H) :
    analysisL1Norm 𝕜 v Λ₁ x ≤ analysisL1Norm 𝕜 v Λ₂ x :=
  tsum_mono_subtype (fun i ↦ (‖⟪v i, x⟫_𝕜‖₊ : ℝ≥0∞)) h

/-- Dominance of `analysisL1Norm` by `analysisL1NormUniv`. -/
theorem analysisL1Norm_le_analysisL1NormUniv (v : ι → H) (Λ : Set ι) (x : H) :
    analysisL1Norm 𝕜 v Λ x ≤ analysisL1NormUniv 𝕜 v x := by
  simpa using analysisL1Norm_mono v (Set.subset_univ Λ) x

/-- Vanishing characterization: `analysisL1NormUniv 𝕜 v x = 0` iff `⟪v i, x⟫_𝕜 = 0` for all `i`. -/
theorem analysisL1NormUniv_eq_zero_iff_forall_inner_eq_zero (v : ι → H) (x : H) :
    analysisL1NormUniv 𝕜 v x = 0 ↔ ∀ i : ι, ⟪v i, x⟫_𝕜 = 0 := by
  simp [analysisL1NormUniv, tsum_eq_zero_iff]

/-- On a finite index type `ι`, `analysisL1NormUniv 𝕜 v x` is always finite. -/
@[simp]
theorem analysisL1NormUniv_ne_top_of_finite [Finite ι] (v : ι → H) (x : H) :
    analysisL1NormUniv 𝕜 v x ≠ ⊤ := by
  cases nonempty_fintype ι; simp [analysisL1NormUniv, tsum_fintype, ← ENNReal.ofNNReal_finsetSum]

/-- Frame lower-bound comparison between the Hilbert norm `‖x‖` and the finite $\ell^1$ analysis
norm `(analysisL1NormUniv 𝕜 v x).toReal` for any `(A, B)`-Hilbert frame `v`. -/
theorem IsHilbertFrame.mul_norm_le_toReal_analysisL1NormUniv {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) {x : H} (hx : analysisL1NormUniv 𝕜 v x ≠ ⊤) :
    √A * ‖x‖ ≤ (analysisL1NormUniv 𝕜 v x).toReal := by
  obtain ⟨hA, _, hframe_all⟩ := isHilbertFrame_iff.mp hf
  set S : ℝ := (analysisL1NormUniv 𝕜 v x).toReal
  have hfin : ∀ F : Finset ι, ∑ i ∈ F, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ S ^ 2 := fun F ↦ by
    have hsum_real : ∑ i ∈ F, ‖⟪v i, x⟫_𝕜‖ ≤ S := by
      simpa [S, ← ENNReal.ofNNReal_finsetSum] using ENNReal.toReal_mono hx (sum_le_tsum F)
    exact (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_real 2)
  have hsq : (√A * ‖x‖) ^ 2 ≤ S ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA.le]
    exact (hframe_all x).2.1.trans ((hframe_all x).1.tsum_le_of_sum_le hfin)
  exact (abs_le_of_sq_le_sq' hsq ENNReal.toReal_nonneg).2

variable (𝕜) in
/-- A vector `x : H` is `δ`-relatively sparse in `v : ι → H` with respect to `Λ : Set ι` if
`analysisL1Norm 𝕜 v Λᶜ x ≤ ENNReal.ofReal δ`. -/
def IsRelativelySparse (v : ι → H) (Λ : Set ι) (δ : ℝ) (x : H) : Prop :=
  analysisL1Norm 𝕜 v Λᶜ x ≤ ENNReal.ofReal δ

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.IsRelativelySparse`. -/
theorem isRelativelySparse_def (v : ι → H) (Λ : Set ι) (δ : ℝ) (x : H) :
    IsRelativelySparse 𝕜 v Λ δ x = (analysisL1Norm 𝕜 v Λᶜ x ≤ ENNReal.ofReal δ) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsRelativelySparse`. -/
@[simp, grind =]
theorem isRelativelySparse_iff {v : ι → H} {Λ : Set ι} {δ : ℝ} {x : H} :
    IsRelativelySparse 𝕜 v Λ δ x ↔ analysisL1Norm 𝕜 v Λᶜ x ≤ ENNReal.ofReal δ := by rfl

/-- Monotonicity of `IsRelativelySparse` in the sparsity threshold `δ`. -/
theorem IsRelativelySparse.mono_δ {v : ι → H} {Λ : Set ι} {δ δ' : ℝ} {x : H}
    (hx : IsRelativelySparse 𝕜 v Λ δ x) (hδ : δ ≤ δ') : IsRelativelySparse 𝕜 v Λ δ' x :=
  hx.trans (ENNReal.ofReal_le_ofReal hδ)

/-- Monotonicity of `IsRelativelySparse` under enlargement of the support set `Λ`. -/
theorem IsRelativelySparse.mono_set {v : ι → H} {Λ Λ' : Set ι} {δ : ℝ} {x : H}
    (hx : IsRelativelySparse 𝕜 v Λ δ x) (hΛ : Λ ⊆ Λ') : IsRelativelySparse 𝕜 v Λ' δ x :=
  (analysisL1Norm_mono v (Set.compl_subset_compl.mpr hΛ) x).trans hx

end L1AnalysisNorm

/-! ### $\ell^1$-separation minimizers, joint concentration, and cluster coherence -/

section ConcentrationAndCoherence

variable (𝕜 : Type*) {H ι₁ ι₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- A pair `(pStar, cStar) : H × H` is an $\ell^1$-separation minimizer for `f : H` with
respect to `v₁ : ι₁ → H` and `v₂ : ι₂ → H` if `pStar + cStar = f` and
`analysisL1NormUniv 𝕜 v₁ pStar + analysisL1NormUniv 𝕜 v₂ cStar` minimizes
`analysisL1NormUniv 𝕜 v₁ f₁ + analysisL1NormUniv 𝕜 v₂ f₂` over all `f₁ + f₂ = f`. -/
def IsL1SeparationMinimizer (v₁ : ι₁ → H) (v₂ : ι₂ → H) (f pStar cStar : H) : Prop :=
  pStar + cStar = f ∧ ∀ f₁ f₂ : H, f₁ + f₂ = f →
    analysisL1NormUniv 𝕜 v₁ pStar + analysisL1NormUniv 𝕜 v₂ cStar ≤
      analysisL1NormUniv 𝕜 v₁ f₁ + analysisL1NormUniv 𝕜 v₂ f₂

/-- Definitional equation for `PaperLib.InnerProductSpace.IsL1SeparationMinimizer`. -/
theorem isL1SeparationMinimizer_def (v₁ : ι₁ → H) (v₂ : ι₂ → H) (f pStar cStar : H) :
    IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar =
      (pStar + cStar = f ∧ ∀ f₁ f₂ : H, f₁ + f₂ = f →
        analysisL1NormUniv 𝕜 v₁ pStar + analysisL1NormUniv 𝕜 v₂ cStar ≤
          analysisL1NormUniv 𝕜 v₁ f₁ + analysisL1NormUniv 𝕜 v₂ f₂) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsL1SeparationMinimizer`. -/
@[grind =]
theorem isL1SeparationMinimizer_iff {v₁ : ι₁ → H} {v₂ : ι₂ → H} {f pStar cStar : H} :
    IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar ↔
      pStar + cStar = f ∧ ∀ f₁ f₂ : H, f₁ + f₂ = f →
        analysisL1NormUniv 𝕜 v₁ pStar + analysisL1NormUniv 𝕜 v₂ cStar ≤
          analysisL1NormUniv 𝕜 v₁ f₁ + analysisL1NormUniv 𝕜 v₂ f₂ := by rfl

variable {𝕜} in
/-- Reconstruction equality `pStar + cStar = f` for an $\ell^1$-separation minimizer. -/
theorem IsL1SeparationMinimizer.add_eq {v₁ : ι₁ → H} {v₂ : ι₂ → H} {f pStar cStar : H}
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) : pStar + cStar = f := hmin.1

variable {𝕜} in
/-- Optimality inequality for an $\ell^1$-separation minimizer against any decomposition
`f₁ + f₂ = f`. -/
theorem IsL1SeparationMinimizer.le {v₁ : ι₁ → H} {v₂ : ι₂ → H} {f pStar cStar : H}
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) {f₁ f₂ : H} (hf : f₁ + f₂ = f) :
    analysisL1NormUniv 𝕜 v₁ pStar + analysisL1NormUniv 𝕜 v₂ cStar ≤
      analysisL1NormUniv 𝕜 v₁ f₁ + analysisL1NormUniv 𝕜 v₂ f₂ := hmin.2 f₁ f₂ hf

/-- Joint concentration `⨆ p c, (‖T_{v₁, Λ₁} p‖₁ + ‖T_{v₂, Λ₂} c‖₁) / (‖T_{v₁} c‖₁ + ‖T_{v₂} p‖₁)`
of `(v₁, v₂)` relative to `(Λ₁, Λ₂)`. -/
def jointConcentration (v₁ : ι₁ → H) (v₂ : ι₂ → H) (Λ₁ : Set ι₁) (Λ₂ : Set ι₂) : ℝ≥0∞ :=
  ⨆ (p : H) (c : H),
    (analysisL1Norm 𝕜 v₁ Λ₁ p + analysisL1Norm 𝕜 v₂ Λ₂ c) /
      (analysisL1NormUniv 𝕜 v₁ c + analysisL1NormUniv 𝕜 v₂ p)

/-- Definitional equation for `PaperLib.InnerProductSpace.jointConcentration`. -/
theorem jointConcentration_def (v₁ : ι₁ → H) (v₂ : ι₂ → H) (Λ₁ : Set ι₁) (Λ₂ : Set ι₂) :
    jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ =
      ⨆ (p : H) (c : H),
        (analysisL1Norm 𝕜 v₁ Λ₁ p + analysisL1Norm 𝕜 v₂ Λ₂ c) /
          (analysisL1NormUniv 𝕜 v₁ c + analysisL1NormUniv 𝕜 v₂ p) := by rfl

variable {𝕜} in
/-- Symmetry of `jointConcentration` under swapping `(v₁, Λ₁)` and `(v₂, Λ₂)`. -/
theorem jointConcentration_comm (v₁ : ι₁ → H) (v₂ : ι₂ → H) (Λ₁ : Set ι₁) (Λ₂ : Set ι₂) :
    jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ = jointConcentration 𝕜 v₂ v₁ Λ₂ Λ₁ := by
  simp only [jointConcentration]; rw [iSup_comm]
  refine iSup_congr fun c ↦ iSup_congr fun p ↦ ?_
  rw [add_comm (analysisL1Norm 𝕜 v₁ Λ₁ p), add_comm (analysisL1NormUniv 𝕜 v₁ c)]

variable {𝕜} in
/-- Joint concentration bound for two Hilbert frames `v₁, v₂` on pairs `(p, c)` with finite
background $\ell^1$ analysis norms `analysisL1NormUniv 𝕜 v₁ c ≠ ⊤` and
`analysisL1NormUniv 𝕜 v₂ p ≠ ⊤`. -/
theorem IsHilbertFrame.analysisL1Norm_add_le_jointConcentration
    {v₁ : ι₁ → H} {v₂ : ι₂ → H} {A₁ B₁ A₂ B₂ : ℝ}
    (hf₁ : IsHilbertFrame 𝕜 v₁ A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v₂ A₂ B₂)
    (Λ₁ : Set ι₁) (Λ₂ : Set ι₂) {p c : H}
    (hc : analysisL1NormUniv 𝕜 v₁ c ≠ ⊤) (hp : analysisL1NormUniv 𝕜 v₂ p ≠ ⊤) :
    analysisL1Norm 𝕜 v₁ Λ₁ p + analysisL1Norm 𝕜 v₂ Λ₂ c ≤
      jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ *
        (analysisL1NormUniv 𝕜 v₁ c + analysisL1NormUniv 𝕜 v₂ p) := by
  set num := analysisL1Norm 𝕜 v₁ Λ₁ p + analysisL1Norm 𝕜 v₂ Λ₂ c
  set den := analysisL1NormUniv 𝕜 v₁ c + analysisL1NormUniv 𝕜 v₂ p
  have hdiv : num / den ≤ jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ :=
    le_iSup₂ (f := fun p' c' ↦
      (analysisL1Norm 𝕜 v₁ Λ₁ p' + analysisL1Norm 𝕜 v₂ Λ₂ c') /
        (analysisL1NormUniv 𝕜 v₁ c' + analysisL1NormUniv 𝕜 v₂ p')) p c
  by_cases h0 : den = 0
  · have hc0 : c = 0 := hf₁.eq_zero_of_forall_inner_eq_zero
      ((analysisL1NormUniv_eq_zero_iff_forall_inner_eq_zero v₁ c).mp (add_eq_zero.mp h0).1)
    have hp0 : p = 0 := hf₂.eq_zero_of_forall_inner_eq_zero
      ((analysisL1NormUniv_eq_zero_iff_forall_inner_eq_zero v₂ p).mp (add_eq_zero.mp h0).2)
    simp [num, hc0, hp0]
  · exact (ENNReal.div_le_iff h0 (ENNReal.add_ne_top.mpr ⟨hc, hp⟩)).mp hdiv

/-- Cluster coherence `⨆ j : ι₂, ∑' i : Λ, ‖⟪v₁ i, v₂ j⟫_𝕜‖₊` of `v₁ : ι₁ → H` and
`v₂ : ι₂ → H` with respect to `Λ : Set ι₁`. -/
def clusterCoherence (v₁ : ι₁ → H) (v₂ : ι₂ → H) (Λ : Set ι₁) : ℝ≥0∞ :=
  ⨆ j : ι₂, ∑' i : Λ, (‖⟪v₁ i, v₂ j⟫_𝕜‖₊ : ℝ≥0∞)

/-- Definitional equation for `PaperLib.InnerProductSpace.clusterCoherence`. -/
theorem clusterCoherence_def (v₁ : ι₁ → H) (v₂ : ι₂ → H) (Λ : Set ι₁) :
    clusterCoherence 𝕜 v₁ v₂ Λ = ⨆ j : ι₂, ∑' i : Λ, (‖⟪v₁ i, v₂ j⟫_𝕜‖₊ : ℝ≥0∞) := by rfl

variable {𝕜} in
/-- Express `clusterCoherence` as the supremum of restricted $\ell^1$ analysis norms. -/
theorem clusterCoherence_eq_iSup_analysisL1Norm (v₁ : ι₁ → H) (v₂ : ι₂ → H) (Λ : Set ι₁) :
    clusterCoherence 𝕜 v₁ v₂ Λ = ⨆ j : ι₂, analysisL1Norm 𝕜 v₁ Λ (v₂ j) := by rfl

/-- Cluster coherence over the empty index subset `∅` is `0`. -/
@[simp]
theorem clusterCoherence_empty (v₁ : ι₁ → H) (v₂ : ι₂ → H) :
    clusterCoherence 𝕜 v₁ v₂ ∅ = 0 := by simp [clusterCoherence]

variable {𝕜} in
/-- Monotonicity of `clusterCoherence` under subset inclusion. -/
theorem clusterCoherence_mono (v₁ : ι₁ → H) (v₂ : ι₂ → H) {Λ Λ' : Set ι₁} (h : Λ ⊆ Λ') :
    clusterCoherence 𝕜 v₁ v₂ Λ ≤ clusterCoherence 𝕜 v₁ v₂ Λ' :=
  iSup_mono fun j ↦ analysisL1Norm_mono v₁ h (v₂ j)

variable {𝕜} in
/-- Pointwise bound on restricted $\ell^1$ analysis norms of `v₂ j` by `clusterCoherence`. -/
theorem analysisL1Norm_le_clusterCoherence (v₁ : ι₁ → H) (v₂ : ι₂ → H) (Λ : Set ι₁) (j : ι₂) :
    analysisL1Norm 𝕜 v₁ Λ (v₂ j) ≤ clusterCoherence 𝕜 v₁ v₂ Λ :=
  le_iSup (fun k ↦ analysisL1Norm 𝕜 v₁ Λ (v₂ k)) j

/-- Infimal dual cluster coherence
`⨅ (w₁ : pseudoDualSet 𝕜 v₁) (w₂ : pseudoDualSet 𝕜 v₂), max (clusterCoherence 𝕜 v₁ w₂.1 Λ₁)
(clusterCoherence 𝕜 v₂ w₁.1 Λ₂)` over synthesis pseudo-duals of `v₁` and `v₂`. -/
def dualClusterCoherence (v₁ : ι₁ → H) (v₂ : ι₂ → H) (Λ₁ : Set ι₁) (Λ₂ : Set ι₂) : ℝ≥0∞ :=
  ⨅ (w₁ : pseudoDualSet 𝕜 v₁) (w₂ : pseudoDualSet 𝕜 v₂),
    max (clusterCoherence 𝕜 v₁ w₂.1 Λ₁) (clusterCoherence 𝕜 v₂ w₁.1 Λ₂)

/-- Definitional equation for `PaperLib.InnerProductSpace.dualClusterCoherence`. -/
theorem dualClusterCoherence_def (v₁ : ι₁ → H) (v₂ : ι₂ → H) (Λ₁ : Set ι₁) (Λ₂ : Set ι₂) :
    dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂ =
      ⨅ (w₁ : pseudoDualSet 𝕜 v₁) (w₂ : pseudoDualSet 𝕜 v₂),
        max (clusterCoherence 𝕜 v₁ w₂.1 Λ₁) (clusterCoherence 𝕜 v₂ w₁.1 Λ₂) := by rfl

variable {𝕜} in
/-- Symmetry of `dualClusterCoherence` under swapping `(v₁, Λ₁)` and `(v₂, Λ₂)`. -/
theorem dualClusterCoherence_comm (v₁ : ι₁ → H) (v₂ : ι₂ → H) (Λ₁ : Set ι₁) (Λ₂ : Set ι₂) :
    dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂ = dualClusterCoherence 𝕜 v₂ v₁ Λ₂ Λ₁ := by
  simp only [dualClusterCoherence]; rw [iInf_comm]
  exact iInf_congr fun w₂ ↦ iInf_congr fun w₁ ↦ max_comm _ _

variable {𝕜} in
/-- Upper bound on `dualClusterCoherence` from any pair of synthesis pseudo-duals
`w₁ ∈ pseudoDualSet 𝕜 v₁` and `w₂ ∈ pseudoDualSet 𝕜 v₂`. -/
theorem dualClusterCoherence_le_of_mem {v₁ : ι₁ → H} {v₂ : ι₂ → H}
    {w₁ : ι₁ → H} {w₂ : ι₂ → H} (hw₁ : w₁ ∈ pseudoDualSet 𝕜 v₁) (hw₂ : w₂ ∈ pseudoDualSet 𝕜 v₂)
    (Λ₁ : Set ι₁) (Λ₂ : Set ι₂) :
    dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂ ≤
      max (clusterCoherence 𝕜 v₁ w₂ Λ₁) (clusterCoherence 𝕜 v₂ w₁ Λ₂) :=
  iInf_le_of_le (⟨w₁, hw₁⟩ : pseudoDualSet 𝕜 v₁)
    (iInf_le (fun w₂' : pseudoDualSet 𝕜 v₂ ↦
      max (clusterCoherence 𝕜 v₁ w₂'.1 Λ₁) (clusterCoherence 𝕜 v₂ w₁ Λ₂)) ⟨w₂, hw₂⟩)

variable {𝕜} in
/-- For Parseval frames `v₁` and `v₂` in a Hilbert space, `dualClusterCoherence` is bounded
above by `max (clusterCoherence 𝕜 v₁ v₂ Λ₁) (clusterCoherence 𝕜 v₂ v₁ Λ₂)`. -/
theorem IsParsevalFrame.dualClusterCoherence_le [CompleteSpace H]
    {v₁ : ι₁ → H} {v₂ : ι₂ → H} (hp₁ : IsParsevalFrame 𝕜 v₁) (hp₂ : IsParsevalFrame 𝕜 v₂)
    (Λ₁ : Set ι₁) (Λ₂ : Set ι₂) :
    dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂ ≤
      max (clusterCoherence 𝕜 v₁ v₂ Λ₁) (clusterCoherence 𝕜 v₂ v₁ Λ₂) :=
  dualClusterCoherence_le_of_mem (IsParsevalFrame.self_mem_pseudoDualSet hp₁)
    (IsParsevalFrame.self_mem_pseudoDualSet hp₂) Λ₁ Λ₂

end ConcentrationAndCoherence

/-! ### Recovery bounds via joint concentration and cluster coherence -/

private lemma isHilbertFrame_pos (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) : 0 < A :=
  ((isHilbertFrame_iff (𝕜 := 𝕜)).mp hf).1

section RecoveryBounds

variable {𝕜 H ι₁ ι₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma ennreal_toReal_lt_half_of_lt {κ : ℝ≥0∞} (hκ : κ < 1 / 2) : κ.toReal < 1 / 2 := by
  simpa using ENNReal.toReal_strict_mono (by norm_num) hκ

private lemma one_sub_two_mul_toReal_pos {κ : ℝ≥0∞} (hκ : κ < 1 / 2) : 0 < 1 - 2 * κ.toReal := by
  linarith [ennreal_toReal_lt_half_of_lt hκ]

private lemma div_one_sub_two_mul_le_of_le {κ μ : ℝ≥0∞} (hκμ : κ ≤ μ) (hμ : μ < 1 / 2)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    (δ₁ + δ₂) / (1 - 2 * κ.toReal) ≤ (δ₁ + δ₂) / (1 - 2 * μ.toReal) := by
  have htoReal : κ.toReal ≤ μ.toReal := ENNReal.toReal_mono (ne_top_of_lt (hμ.trans_le le_top)) hκμ
  exact div_le_div_of_nonneg_left (add_nonneg hδ₁ hδ₂) (one_sub_two_mul_toReal_pos hμ) (by linarith)

private lemma four_div_add_mul_le_max_inv {A₁ A₂ X : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hX : 0 ≤ X) :
    (4 / (√A₁ + √A₂)) * X ≤ 2 * max (√A₁)⁻¹ (√A₂)⁻¹ * X := by
  have hs₁ : 0 < √A₁ := Real.sqrt_pos.mpr hA₁
  have hs₂ : 0 < √A₂ := Real.sqrt_pos.mpr hA₂
  have h2 : 2 / (√A₁ + √A₂) ≤ max (√A₁)⁻¹ (√A₂)⁻¹ := by
    rcases le_total √A₁ √A₂ with h | h
    · exact ((div_le_div_of_nonneg_left zero_le_two (mul_pos two_pos hs₁) (by linarith)).trans_eq
        (by rw [div_mul_eq_div_div, div_self two_ne_zero, one_div])).trans (le_max_left _ _)
    · exact ((div_le_div_of_nonneg_left zero_le_two (mul_pos two_pos hs₂) (by linarith)).trans_eq
        (by rw [div_mul_eq_div_div, div_self two_ne_zero, one_div])).trans (le_max_right _ _)
  rw [show (4 : ℝ) / (√A₁ + √A₂) = 2 * (2 / (√A₁ + √A₂)) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 zero_le_two) hX

private lemma ennreal_sum_le_of_jointConcentration
    {v₁ : ι₁ → H} {v₂ : ι₂ → H} {Λ₁ : Set ι₁} {Λ₂ : Set ι₂} {δ₁ δ₂ : ℝ}
    {p c pStar cStar e : H} {κ : ℝ≥0∞}
    (hκ_le : analysisL1Norm 𝕜 v₁ Λ₁ e + analysisL1Norm 𝕜 v₂ Λ₂ e ≤
      κ * (analysisL1NormUniv 𝕜 v₁ e + analysisL1NormUniv 𝕜 v₂ e))
    (he₁_compl : analysisL1Norm 𝕜 v₁ Λ₁ᶜ e ≤
      analysisL1Norm 𝕜 v₁ Λ₁ᶜ pStar + analysisL1Norm 𝕜 v₁ Λ₁ᶜ p)
    (he₂_compl : analysisL1Norm 𝕜 v₂ Λ₂ᶜ e ≤
      analysisL1Norm 𝕜 v₂ Λ₂ᶜ cStar + analysisL1Norm 𝕜 v₂ Λ₂ᶜ c)
    (hp_in : analysisL1Norm 𝕜 v₁ Λ₁ p ≤
      analysisL1Norm 𝕜 v₁ Λ₁ pStar + analysisL1Norm 𝕜 v₁ Λ₁ e)
    (hc_in : analysisL1Norm 𝕜 v₂ Λ₂ c ≤
      analysisL1Norm 𝕜 v₂ Λ₂ cStar + analysisL1Norm 𝕜 v₂ Λ₂ e)
    (hopt : analysisL1NormUniv 𝕜 v₁ pStar + analysisL1NormUniv 𝕜 v₂ cStar ≤
      analysisL1NormUniv 𝕜 v₁ p + analysisL1NormUniv 𝕜 v₂ c)
    (hp_sp : analysisL1Norm 𝕜 v₁ Λ₁ᶜ p ≤ ENNReal.ofReal δ₁)
    (hc_sp : analysisL1Norm 𝕜 v₂ Λ₂ᶜ c ≤ ENNReal.ofReal δ₂)
    (hinStar_fin : analysisL1Norm 𝕜 v₁ Λ₁ pStar + analysisL1Norm 𝕜 v₂ Λ₂ cStar ≠ ⊤) :
    analysisL1NormUniv 𝕜 v₁ e + analysisL1NormUniv 𝕜 v₂ e ≤
      2 * κ * (analysisL1NormUniv 𝕜 v₁ e + analysisL1NormUniv 𝕜 v₂ e) +
        2 * (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂) := by
  set S := analysisL1NormUniv 𝕜 v₁ e + analysisL1NormUniv 𝕜 v₂ e
  set inStar := analysisL1Norm 𝕜 v₁ Λ₁ pStar + analysisL1Norm 𝕜 v₂ Λ₂ cStar
  have hS_split : S = (analysisL1Norm 𝕜 v₁ Λ₁ e + analysisL1Norm 𝕜 v₂ Λ₂ e) +
      (analysisL1Norm 𝕜 v₁ Λ₁ᶜ e + analysisL1Norm 𝕜 v₂ Λ₂ᶜ e) := by
    dsimp [S]; rw [← analysisL1Norm_add_compl v₁ Λ₁ e, ← analysisL1Norm_add_compl v₂ Λ₂ e]; ring
  have hStar_split : (analysisL1Norm 𝕜 v₁ Λ₁ᶜ pStar + analysisL1Norm 𝕜 v₂ Λ₂ᶜ cStar) + inStar =
      analysisL1NormUniv 𝕜 v₁ pStar + analysisL1NormUniv 𝕜 v₂ cStar := by
    dsimp [inStar]
    rw [← analysisL1Norm_add_compl v₁ Λ₁ pStar, ← analysisL1Norm_add_compl v₂ Λ₂ cStar]; ring
  have hpc_split : analysisL1NormUniv 𝕜 v₁ p + analysisL1NormUniv 𝕜 v₂ c =
      (analysisL1Norm 𝕜 v₁ Λ₁ p + analysisL1Norm 𝕜 v₂ Λ₂ c) +
        (analysisL1Norm 𝕜 v₁ Λ₁ᶜ p + analysisL1Norm 𝕜 v₂ Λ₂ᶜ c) := by
    rw [← analysisL1Norm_add_compl v₁ Λ₁ p, ← analysisL1Norm_add_compl v₂ Λ₂ c]; ring
  have hadd : S + inStar ≤ (2 * κ * S + 2 * (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂)) + inStar := by
    calc S + inStar
        = (analysisL1Norm 𝕜 v₁ Λ₁ e + analysisL1Norm 𝕜 v₂ Λ₂ e) +
            (analysisL1Norm 𝕜 v₁ Λ₁ᶜ e + analysisL1Norm 𝕜 v₂ Λ₂ᶜ e) + inStar := by rw [hS_split]
      _ ≤ κ * S + ((analysisL1Norm 𝕜 v₁ Λ₁ᶜ pStar + analysisL1Norm 𝕜 v₁ Λ₁ᶜ p) +
            (analysisL1Norm 𝕜 v₂ Λ₂ᶜ cStar + analysisL1Norm 𝕜 v₂ Λ₂ᶜ c)) + inStar := by gcongr
      _ = κ * S + ((analysisL1Norm 𝕜 v₁ Λ₁ᶜ pStar + analysisL1Norm 𝕜 v₂ Λ₂ᶜ cStar) + inStar) +
            (analysisL1Norm 𝕜 v₁ Λ₁ᶜ p + analysisL1Norm 𝕜 v₂ Λ₂ᶜ c) := by ring
      _ = κ * S + (analysisL1NormUniv 𝕜 v₁ pStar + analysisL1NormUniv 𝕜 v₂ cStar) +
            (analysisL1Norm 𝕜 v₁ Λ₁ᶜ p + analysisL1Norm 𝕜 v₂ Λ₂ᶜ c) := by rw [hStar_split]
      _ ≤ κ * S + (analysisL1NormUniv 𝕜 v₁ p + analysisL1NormUniv 𝕜 v₂ c) +
            (analysisL1Norm 𝕜 v₁ Λ₁ᶜ p + analysisL1Norm 𝕜 v₂ Λ₂ᶜ c) :=
          add_le_add (add_le_add le_rfl hopt) le_rfl
      _ = κ * S + (analysisL1Norm 𝕜 v₁ Λ₁ p + analysisL1Norm 𝕜 v₂ Λ₂ c) +
            2 * (analysisL1Norm 𝕜 v₁ Λ₁ᶜ p + analysisL1Norm 𝕜 v₂ Λ₂ᶜ c) := by rw [hpc_split]; ring
      _ ≤ κ * S + ((analysisL1Norm 𝕜 v₁ Λ₁ pStar + analysisL1Norm 𝕜 v₁ Λ₁ e) +
            (analysisL1Norm 𝕜 v₂ Λ₂ cStar + analysisL1Norm 𝕜 v₂ Λ₂ e)) +
            2 * (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂) := by gcongr
      _ = κ * S + (inStar + (analysisL1Norm 𝕜 v₁ Λ₁ e + analysisL1Norm 𝕜 v₂ Λ₂ e)) +
            2 * (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂) := by ring
      _ ≤ κ * S + (inStar + κ * S) + 2 * (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂) := by gcongr
      _ = (2 * κ * S + 2 * (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂)) + inStar := by ring
  exact ENNReal.le_of_add_le_add_right hinStar_fin hadd

variable {v₁ : ι₁ → H} {v₂ : ι₂ → H} {A₁ B₁ A₂ B₂ : ℝ}
  {Λ₁ : Set ι₁} {Λ₂ : Set ι₂} {δ₁ δ₂ : ℝ} {f p c pStar cStar : H}

/-- Sharp $\ell^2$-recovery guarantee for $\ell^1$-separation minimizers in terms of the
joint concentration `κ = jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2`:
`‖pStar - p‖ + ‖cStar - c‖ ≤ (4 / (√A₁ + √A₂)) * ((δ₁ + δ₂) / (1 - 2 * κ.toReal))`. -/
theorem norm_sub_add_norm_sub_le_of_jointConcentration
    (hf₁ : IsHilbertFrame 𝕜 v₁ A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v₂ A₂ B₂)
    (hκ : jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hf : p + c = f)
    (hp_sparse : IsRelativelySparse 𝕜 v₁ Λ₁ δ₁ p) (hc_sparse : IsRelativelySparse 𝕜 v₂ Λ₂ δ₂ c)
    (hp_fin : analysisL1NormUniv 𝕜 v₁ p ≠ ⊤) (hc_fin : analysisL1NormUniv 𝕜 v₂ c ≠ ⊤)
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) :
    ‖pStar - p‖ + ‖cStar - c‖ ≤ (4 / (√A₁ + √A₂)) *
      ((δ₁ + δ₂) / (1 - 2 * (jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂).toReal)) := by
  have hA₁ := isHilbertFrame_pos 𝕜 hf₁; have hA₂ := isHilbertFrame_pos 𝕜 hf₂
  set κ := jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂; set e := pStar - p
  have hce : cStar - c = -e := by
    rw [eq_neg_iff_add_eq_zero]
    calc (cStar - c) + (pStar - p) = (pStar + cStar) - (p + c) := by abel
      _ = 0 := sub_eq_zero.mpr (hmin.1.trans hf.symm)
  have hmin_fin := (hmin.2 p c hf).trans_lt (ENNReal.add_lt_top.mpr ⟨hp_fin.lt_top, hc_fin.lt_top⟩)
  have he₁_fin : analysisL1NormUniv 𝕜 v₁ e ≠ ⊤ :=
    ((analysisL1NormUniv_sub_le v₁ pStar p).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(ENNReal.add_lt_top.mp hmin_fin).1, hp_fin.lt_top⟩)).ne
  have he₂_fin : analysisL1NormUniv 𝕜 v₂ e ≠ ⊤ := by
    rw [show e = -(cStar - c) by rw [hce, neg_neg], analysisL1NormUniv_neg]
    exact ((analysisL1NormUniv_sub_le v₂ cStar c).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(ENNReal.add_lt_top.mp hmin_fin).2, hc_fin.lt_top⟩)).ne
  have he₂_compl :
      analysisL1Norm 𝕜 v₂ Λ₂ᶜ e ≤ analysisL1Norm 𝕜 v₂ Λ₂ᶜ cStar + analysisL1Norm 𝕜 v₂ Λ₂ᶜ c := by
    rw [show e = -(cStar - c) by rw [hce, neg_neg], analysisL1Norm_neg]
    exact analysisL1Norm_sub_le v₂ Λ₂ᶜ cStar c
  have hp_in :
      analysisL1Norm 𝕜 v₁ Λ₁ p ≤ analysisL1Norm 𝕜 v₁ Λ₁ pStar + analysisL1Norm 𝕜 v₁ Λ₁ e := by
    rw [show p = pStar - e by simp [e]]; exact analysisL1Norm_sub_le v₁ Λ₁ pStar e
  have hc_in :
      analysisL1Norm 𝕜 v₂ Λ₂ c ≤ analysisL1Norm 𝕜 v₂ Λ₂ cStar + analysisL1Norm 𝕜 v₂ Λ₂ e := by
    rw [show c = cStar - (-e) by simp [← hce]]
    simpa [analysisL1Norm_neg] using analysisL1Norm_sub_le v₂ Λ₂ cStar (-e)
  have hinStar_fin : analysisL1Norm 𝕜 v₁ Λ₁ pStar + analysisL1Norm 𝕜 v₂ Λ₂ cStar ≠ ⊤ :=
    ((add_le_add (analysisL1Norm_le_analysisL1NormUniv v₁ Λ₁ pStar)
      (analysisL1Norm_le_analysisL1NormUniv v₂ Λ₂ cStar)).trans_lt hmin_fin).ne
  have hS_enn := ennreal_sum_le_of_jointConcentration
    (IsHilbertFrame.analysisL1Norm_add_le_jointConcentration hf₁ hf₂ Λ₁ Λ₂ he₁_fin he₂_fin)
    (analysisL1Norm_sub_le (𝕜 := 𝕜) v₁ Λ₁ᶜ pStar p) he₂_compl hp_in hc_in
    (hmin.2 p c hf) hp_sparse hc_sparse hinStar_fin
  set S_enn := analysisL1NormUniv 𝕜 v₁ e + analysisL1NormUniv 𝕜 v₂ e
  have hS_fin : S_enn ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨he₁_fin, he₂_fin⟩
  have hκ_fin : κ ≠ ⊤ := ne_top_of_lt (hκ.trans_le le_top)
  have hrhs_fin : 2 * κ * S_enn + 2 * (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂) ≠ ⊤ := by finiteness
  have hS_eq : S_enn.toReal =
      (analysisL1NormUniv 𝕜 v₁ e).toReal + (analysisL1NormUniv 𝕜 v₂ e).toReal :=
    ENNReal.toReal_add he₁_fin he₂_fin
  have hS_real : S_enn.toReal ≤ 2 * κ.toReal * S_enn.toReal + 2 * (δ₁ + δ₂) := by
    refine (ENNReal.toReal_mono hrhs_fin hS_enn).trans_eq ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ₁, ENNReal.toReal_ofReal hδ₂, hS_eq]
  have hS_bound : S_enn.toReal ≤ 2 * (δ₁ + δ₂) / (1 - 2 * κ.toReal) := by
    rw [le_div_iff₀ (one_sub_two_mul_toReal_pos hκ)]; linarith
  have hframe_sum : (√A₁ + √A₂) * ‖e‖ ≤ S_enn.toReal := by
    linarith [IsHilbertFrame.mul_norm_le_toReal_analysisL1NormUniv hf₁ he₁_fin,
      IsHilbertFrame.mul_norm_le_toReal_analysisL1NormUniv hf₂ he₂_fin]
  have he_bound : ‖e‖ ≤ S_enn.toReal / (√A₁ + √A₂) := by
    rw [le_div_iff₀ (add_pos (Real.sqrt_pos.mpr hA₁) (Real.sqrt_pos.mpr hA₂)), mul_comm]
    exact hframe_sum
  calc ‖pStar - p‖ + ‖cStar - c‖
      = 2 * ‖e‖ := by rw [hce, norm_neg, two_mul]
    _ ≤ 2 * (S_enn.toReal / (√A₁ + √A₂)) := mul_le_mul_of_nonneg_left he_bound zero_le_two
    _ = (2 / (√A₁ + √A₂)) * S_enn.toReal := by ring
    _ ≤ (2 / (√A₁ + √A₂)) * (2 * (δ₁ + δ₂) / (1 - 2 * κ.toReal)) :=
        mul_le_mul_of_nonneg_left hS_bound (by positivity)
    _ = (4 / (√A₁ + √A₂)) * ((δ₁ + δ₂) / (1 - 2 * κ.toReal)) := by ring

/-- Coarser $\ell^2$-recovery bound for $\ell^1$-separation minimizers in terms of
`max (√A₁)⁻¹ (√A₂)⁻¹` and `jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2`. -/
theorem norm_sub_add_norm_sub_le_max_of_jointConcentration
    (hf₁ : IsHilbertFrame 𝕜 v₁ A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v₂ A₂ B₂)
    (hκ : jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hf : p + c = f)
    (hp_sparse : IsRelativelySparse 𝕜 v₁ Λ₁ δ₁ p) (hc_sparse : IsRelativelySparse 𝕜 v₂ Λ₂ δ₂ c)
    (hp_fin : analysisL1NormUniv 𝕜 v₁ p ≠ ⊤) (hc_fin : analysisL1NormUniv 𝕜 v₂ c ≠ ⊤)
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) :
    ‖pStar - p‖ + ‖cStar - c‖ ≤ 2 * max (√A₁)⁻¹ (√A₂)⁻¹ *
      ((δ₁ + δ₂) / (1 - 2 * (jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂).toReal)) :=
  (norm_sub_add_norm_sub_le_of_jointConcentration hf₁ hf₂ hκ hδ₁ hδ₂ hf
    hp_sparse hc_sparse hp_fin hc_fin hmin).trans
    (four_div_add_mul_le_max_inv (isHilbertFrame_pos 𝕜 hf₁) (isHilbertFrame_pos 𝕜 hf₂)
      (div_nonneg (add_nonneg hδ₁ hδ₂) (one_sub_two_mul_toReal_pos hκ).le))

/-- Parseval-frame specialization of `norm_sub_add_norm_sub_le_of_jointConcentration`. -/
theorem norm_sub_add_norm_sub_le_of_jointConcentration_of_isParsevalFrame
    (hp₁ : IsParsevalFrame 𝕜 v₁) (hp₂ : IsParsevalFrame 𝕜 v₂)
    (hκ : jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hf : p + c = f)
    (hp_sparse : IsRelativelySparse 𝕜 v₁ Λ₁ δ₁ p) (hc_sparse : IsRelativelySparse 𝕜 v₂ Λ₂ δ₂ c)
    (hp_fin : analysisL1NormUniv 𝕜 v₁ p ≠ ⊤) (hc_fin : analysisL1NormUniv 𝕜 v₂ c ≠ ⊤)
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) :
    ‖pStar - p‖ + ‖cStar - c‖ ≤
      2 * ((δ₁ + δ₂) / (1 - 2 * (jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂).toReal)) := by
  have h1 := norm_sub_add_norm_sub_le_of_jointConcentration
    (isParsevalFrame_iff.mp hp₁) (isParsevalFrame_iff.mp hp₂)
    hκ hδ₁ hδ₂ hf hp_sparse hc_sparse hp_fin hc_fin hmin
  simpa [show (4 : ℝ) / (1 + 1) = 2 by norm_num] using h1

/-- Finite-frame specialization of `norm_sub_add_norm_sub_le_of_jointConcentration` when
`ι₁` and `ι₂` are finite (so background $\ell^1$ finiteness holds automatically). -/
theorem norm_sub_add_norm_sub_le_of_jointConcentration_of_finite [Finite ι₁] [Finite ι₂]
    (hf₁ : IsHilbertFrame 𝕜 v₁ A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v₂ A₂ B₂)
    (hκ : jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hf : p + c = f)
    (hp_sparse : IsRelativelySparse 𝕜 v₁ Λ₁ δ₁ p) (hc_sparse : IsRelativelySparse 𝕜 v₂ Λ₂ δ₂ c)
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) :
    ‖pStar - p‖ + ‖cStar - c‖ ≤ (4 / (√A₁ + √A₂)) *
      ((δ₁ + δ₂) / (1 - 2 * (jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂).toReal)) :=
  norm_sub_add_norm_sub_le_of_jointConcentration hf₁ hf₂ hκ hδ₁ hδ₂ hf
    hp_sparse hc_sparse (analysisL1NormUniv_ne_top_of_finite v₁ p)
    (analysisL1NormUniv_ne_top_of_finite v₂ c) hmin

/-- Finite-frame specialization of `norm_sub_add_norm_sub_le_max_of_jointConcentration`. -/
theorem norm_sub_add_norm_sub_le_max_of_jointConcentration_of_finite [Finite ι₁] [Finite ι₂]
    (hf₁ : IsHilbertFrame 𝕜 v₁ A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v₂ A₂ B₂)
    (hκ : jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hf : p + c = f)
    (hp_sparse : IsRelativelySparse 𝕜 v₁ Λ₁ δ₁ p) (hc_sparse : IsRelativelySparse 𝕜 v₂ Λ₂ δ₂ c)
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) :
    ‖pStar - p‖ + ‖cStar - c‖ ≤ 2 * max (√A₁)⁻¹ (√A₂)⁻¹ *
      ((δ₁ + δ₂) / (1 - 2 * (jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂).toReal)) :=
  norm_sub_add_norm_sub_le_max_of_jointConcentration hf₁ hf₂ hκ hδ₁ hδ₂ hf
    hp_sparse hc_sparse (analysisL1NormUniv_ne_top_of_finite v₁ p)
    (analysisL1NormUniv_ne_top_of_finite v₂ c) hmin

private lemma analysisL1Norm_le_clusterCoherence_mul
    {v₁' : ι₁ → H} {v₂' w₂ : ι₂ → H} (hw₂ : w₂ ∈ pseudoDualSet 𝕜 v₂')
    (Λ₁' : Set ι₁) (p' : H) :
    analysisL1Norm 𝕜 v₁' Λ₁' p' ≤
      clusterCoherence 𝕜 v₁' w₂ Λ₁' * analysisL1NormUniv 𝕜 v₂' p' := by
  have hpt : ∀ i : Λ₁', (‖⟪v₁' i, p'⟫_𝕜‖₊ : ℝ≥0∞) ≤
      ∑' j : ι₂, (‖⟪v₁' i, w₂ j⟫_𝕜‖₊ : ℝ≥0∞) * (‖⟪v₂' j, p'⟫_𝕜‖₊ : ℝ≥0∞) := fun i ↦ by
    have hs := IsSynthesisPseudoDual.hasSum_inner (mem_pseudoDualSet_iff.mp hw₂) (v₁' i) p'
    have htend : Tendsto
        (fun F : Finset ι₂ ↦ (‖∑ j ∈ F, ⟪v₂' j, p'⟫_𝕜 * ⟪v₁' i, w₂ j⟫_𝕜‖₊ : ℝ≥0∞))
        atTop (𝓝 (‖⟪v₁' i, p'⟫_𝕜‖₊ : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp continuous_nnNorm).continuousAt.tendsto.comp hs
    refine le_of_tendsto htend (Eventually.of_forall fun F ↦ ?_)
    exact (show (‖∑ j ∈ F, ⟪v₂' j, p'⟫_𝕜 * ⟪v₁' i, w₂ j⟫_𝕜‖₊ : ℝ≥0∞) ≤
        ∑ j ∈ F, (‖⟪v₁' i, w₂ j⟫_𝕜‖₊ : ℝ≥0∞) * (‖⟪v₂' j, p'⟫_𝕜‖₊ : ℝ≥0∞) by
      exact_mod_cast (nnNorm_sum_le F _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        rw [nnNorm_mul, mul_comm])).trans (sum_le_tsum F)
  calc analysisL1Norm 𝕜 v₁' Λ₁' p'
      = ∑' i : Λ₁', (‖⟪v₁' i, p'⟫_𝕜‖₊ : ℝ≥0∞) := rfl
    _ ≤ ∑' i : Λ₁', ∑' j : ι₂, (‖⟪v₁' i, w₂ j⟫_𝕜‖₊ : ℝ≥0∞) * (‖⟪v₂' j, p'⟫_𝕜‖₊ : ℝ≥0∞) :=
        tsum_le_tsum hpt
    _ = ∑' j : ι₂, (∑' i : Λ₁', (‖⟪v₁' i, w₂ j⟫_𝕜‖₊ : ℝ≥0∞)) * (‖⟪v₂' j, p'⟫_𝕜‖₊ : ℝ≥0∞) := by
        rw [tsum_comm]; simp_rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' j : ι₂, clusterCoherence 𝕜 v₁' w₂ Λ₁' * (‖⟪v₂' j, p'⟫_𝕜‖₊ : ℝ≥0∞) :=
        tsum_le_tsum fun j ↦ mul_le_mul_of_nonneg_right
          (le_iSup (fun k ↦ ∑' i : Λ₁', (‖⟪v₁' i, w₂ k⟫_𝕜‖₊ : ℝ≥0∞)) j) zero_le
    _ = clusterCoherence 𝕜 v₁' w₂ Λ₁' * analysisL1NormUniv 𝕜 v₂' p' := by
        rw [analysisL1NormUniv, ENNReal.tsum_mul_left]

/-- Pointwise bound on `jointConcentration` by the maximum cluster coherence of any pair of
synthesis pseudo-duals `(w₁, w₂) ∈ pseudoDualSet 𝕜 v₁ × pseudoDualSet 𝕜 v₂`. -/
theorem jointConcentration_le_max_clusterCoherence
    {w₁ : ι₁ → H} {w₂ : ι₂ → H}
    (hw₁ : w₁ ∈ pseudoDualSet 𝕜 v₁) (hw₂ : w₂ ∈ pseudoDualSet 𝕜 v₂)
    (Λ₁ : Set ι₁) (Λ₂ : Set ι₂) :
    jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ ≤
      max (clusterCoherence 𝕜 v₁ w₂ Λ₁) (clusterCoherence 𝕜 v₂ w₁ Λ₂) := by
  set M := max (clusterCoherence 𝕜 v₁ w₂ Λ₁) (clusterCoherence 𝕜 v₂ w₁ Λ₂)
  refine iSup₂_le fun p' c' ↦ ?_
  have hp' : analysisL1Norm 𝕜 v₁ Λ₁ p' ≤ M * analysisL1NormUniv 𝕜 v₂ p' :=
    (analysisL1Norm_le_clusterCoherence_mul hw₂ Λ₁ p').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)
  have hc' : analysisL1Norm 𝕜 v₂ Λ₂ c' ≤ M * analysisL1NormUniv 𝕜 v₁ c' :=
    (analysisL1Norm_le_clusterCoherence_mul hw₁ Λ₂ c').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)
  set num := analysisL1Norm 𝕜 v₁ Λ₁ p' + analysisL1Norm 𝕜 v₂ Λ₂ c'
  set den := analysisL1NormUniv 𝕜 v₁ c' + analysisL1NormUniv 𝕜 v₂ p'
  have hmul : num ≤ M * den := by
    calc num = analysisL1Norm 𝕜 v₁ Λ₁ p' + analysisL1Norm 𝕜 v₂ Λ₂ c' := rfl
      _ ≤ M * analysisL1NormUniv 𝕜 v₂ p' + M * analysisL1NormUniv 𝕜 v₁ c' := add_le_add hp' hc'
      _ = M * den := by simp only [den]; ring
  by_cases h0 : den = 0
  · simp [h0, le_zero_iff.mp (hmul.trans_eq (by simp [h0]))]
  · by_cases htop : den = ⊤
    · simp [htop]
    · exact (ENNReal.div_le_iff h0 htop).mpr hmul

/-- Bound on `jointConcentration` by `dualClusterCoherence`. -/
theorem jointConcentration_le_dualClusterCoherence
    (v₁ : ι₁ → H) (v₂ : ι₂ → H) (Λ₁ : Set ι₁) (Λ₂ : Set ι₂) :
    jointConcentration 𝕜 v₁ v₂ Λ₁ Λ₂ ≤ dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂ :=
  le_iInf₂ fun w₁ w₂ ↦ jointConcentration_le_max_clusterCoherence w₁.2 w₂.2 Λ₁ Λ₂

/-- Sharp $\ell^2$-recovery guarantee for $\ell^1$-separation minimizers in terms of
`dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2`. -/
theorem norm_sub_add_norm_sub_le_of_dualClusterCoherence
    (hf₁ : IsHilbertFrame 𝕜 v₁ A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v₂ A₂ B₂)
    (hμ : dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hf : p + c = f)
    (hp_sparse : IsRelativelySparse 𝕜 v₁ Λ₁ δ₁ p) (hc_sparse : IsRelativelySparse 𝕜 v₂ Λ₂ δ₂ c)
    (hp_fin : analysisL1NormUniv 𝕜 v₁ p ≠ ⊤) (hc_fin : analysisL1NormUniv 𝕜 v₂ c ≠ ⊤)
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) :
    ‖pStar - p‖ + ‖cStar - c‖ ≤ (4 / (√A₁ + √A₂)) *
      ((δ₁ + δ₂) / (1 - 2 * (dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂).toReal)) := by
  have hle := jointConcentration_le_dualClusterCoherence (𝕜 := 𝕜) v₁ v₂ Λ₁ Λ₂
  exact (norm_sub_add_norm_sub_le_of_jointConcentration hf₁ hf₂ (hle.trans_lt hμ)
    hδ₁ hδ₂ hf hp_sparse hc_sparse hp_fin hc_fin hmin).trans
    (mul_le_mul_of_nonneg_left (div_one_sub_two_mul_le_of_le hle hμ hδ₁ hδ₂) (by positivity))

/-- Coarser $\ell^2$-recovery bound for $\ell^1$-separation minimizers in terms of
`max (√A₁)⁻¹ (√A₂)⁻¹` and `dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2`. -/
theorem norm_sub_add_norm_sub_le_max_of_dualClusterCoherence
    (hf₁ : IsHilbertFrame 𝕜 v₁ A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v₂ A₂ B₂)
    (hμ : dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hf : p + c = f)
    (hp_sparse : IsRelativelySparse 𝕜 v₁ Λ₁ δ₁ p) (hc_sparse : IsRelativelySparse 𝕜 v₂ Λ₂ δ₂ c)
    (hp_fin : analysisL1NormUniv 𝕜 v₁ p ≠ ⊤) (hc_fin : analysisL1NormUniv 𝕜 v₂ c ≠ ⊤)
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) :
    ‖pStar - p‖ + ‖cStar - c‖ ≤ 2 * max (√A₁)⁻¹ (√A₂)⁻¹ *
      ((δ₁ + δ₂) / (1 - 2 * (dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂).toReal)) :=
  (norm_sub_add_norm_sub_le_of_dualClusterCoherence hf₁ hf₂ hμ hδ₁ hδ₂ hf
    hp_sparse hc_sparse hp_fin hc_fin hmin).trans
    (four_div_add_mul_le_max_inv (isHilbertFrame_pos 𝕜 hf₁) (isHilbertFrame_pos 𝕜 hf₂)
      (div_nonneg (add_nonneg hδ₁ hδ₂) (one_sub_two_mul_toReal_pos hμ).le))

/-- Sharp $\ell^2$-recovery guarantee for $\ell^1$-separation minimizers using any concrete pair
of synthesis pseudo-duals `w₁ ∈ pseudoDualSet 𝕜 v₁` and `w₂ ∈ pseudoDualSet 𝕜 v₂`. -/
theorem norm_sub_add_norm_sub_le_of_pseudoDual
    (hf₁ : IsHilbertFrame 𝕜 v₁ A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v₂ A₂ B₂)
    {w₁ : ι₁ → H} {w₂ : ι₂ → H} (hw₁ : w₁ ∈ pseudoDualSet 𝕜 v₁) (hw₂ : w₂ ∈ pseudoDualSet 𝕜 v₂)
    (hμ : max (clusterCoherence 𝕜 v₁ w₂ Λ₁) (clusterCoherence 𝕜 v₂ w₁ Λ₂) < 1 / 2)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hf : p + c = f)
    (hp_sparse : IsRelativelySparse 𝕜 v₁ Λ₁ δ₁ p) (hc_sparse : IsRelativelySparse 𝕜 v₂ Λ₂ δ₂ c)
    (hp_fin : analysisL1NormUniv 𝕜 v₁ p ≠ ⊤) (hc_fin : analysisL1NormUniv 𝕜 v₂ c ≠ ⊤)
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) :
    ‖pStar - p‖ + ‖cStar - c‖ ≤ (4 / (√A₁ + √A₂)) * ((δ₁ + δ₂) /
      (1 - 2 * (max (clusterCoherence 𝕜 v₁ w₂ Λ₁) (clusterCoherence 𝕜 v₂ w₁ Λ₂)).toReal)) := by
  have hle := dualClusterCoherence_le_of_mem hw₁ hw₂ Λ₁ Λ₂
  exact (norm_sub_add_norm_sub_le_of_dualClusterCoherence hf₁ hf₂ (hle.trans_lt hμ)
    hδ₁ hδ₂ hf hp_sparse hc_sparse hp_fin hc_fin hmin).trans
    (mul_le_mul_of_nonneg_left (div_one_sub_two_mul_le_of_le hle hμ hδ₁ hδ₂) (by positivity))

/-- Coarser $\ell^2$-recovery bound using any pair of synthesis pseudo-duals `(w₁, w₂)` and
`max (√A₁)⁻¹ (√A₂)⁻¹`. -/
theorem norm_sub_add_norm_sub_le_max_of_pseudoDual
    (hf₁ : IsHilbertFrame 𝕜 v₁ A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v₂ A₂ B₂)
    {w₁ : ι₁ → H} {w₂ : ι₂ → H} (hw₁ : w₁ ∈ pseudoDualSet 𝕜 v₁) (hw₂ : w₂ ∈ pseudoDualSet 𝕜 v₂)
    (hμ : max (clusterCoherence 𝕜 v₁ w₂ Λ₁) (clusterCoherence 𝕜 v₂ w₁ Λ₂) < 1 / 2)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hf : p + c = f)
    (hp_sparse : IsRelativelySparse 𝕜 v₁ Λ₁ δ₁ p) (hc_sparse : IsRelativelySparse 𝕜 v₂ Λ₂ δ₂ c)
    (hp_fin : analysisL1NormUniv 𝕜 v₁ p ≠ ⊤) (hc_fin : analysisL1NormUniv 𝕜 v₂ c ≠ ⊤)
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) :
    ‖pStar - p‖ + ‖cStar - c‖ ≤ 2 * max (√A₁)⁻¹ (√A₂)⁻¹ * ((δ₁ + δ₂) /
      (1 - 2 * (max (clusterCoherence 𝕜 v₁ w₂ Λ₁) (clusterCoherence 𝕜 v₂ w₁ Λ₂)).toReal)) :=
  (norm_sub_add_norm_sub_le_of_pseudoDual hf₁ hf₂ hw₁ hw₂ hμ hδ₁ hδ₂ hf
    hp_sparse hc_sparse hp_fin hc_fin hmin).trans
    (four_div_add_mul_le_max_inv (isHilbertFrame_pos 𝕜 hf₁) (isHilbertFrame_pos 𝕜 hf₂)
      (div_nonneg (add_nonneg hδ₁ hδ₂) (one_sub_two_mul_toReal_pos hμ).le))

/-- Parseval-frame specialization of `norm_sub_add_norm_sub_le_of_pseudoDual` using self-duality
`v₁ ∈ pseudoDualSet 𝕜 v₁` and `v₂ ∈ pseudoDualSet 𝕜 v₂`. -/
theorem norm_sub_add_norm_sub_le_of_parsevalClusterCoherence [CompleteSpace H]
    (hp₁ : IsParsevalFrame 𝕜 v₁) (hp₂ : IsParsevalFrame 𝕜 v₂)
    (hμ : max (clusterCoherence 𝕜 v₁ v₂ Λ₁) (clusterCoherence 𝕜 v₂ v₁ Λ₂) < 1 / 2)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hf : p + c = f)
    (hp_sparse : IsRelativelySparse 𝕜 v₁ Λ₁ δ₁ p) (hc_sparse : IsRelativelySparse 𝕜 v₂ Λ₂ δ₂ c)
    (hp_fin : analysisL1NormUniv 𝕜 v₁ p ≠ ⊤) (hc_fin : analysisL1NormUniv 𝕜 v₂ c ≠ ⊤)
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) :
    ‖pStar - p‖ + ‖cStar - c‖ ≤ 2 * ((δ₁ + δ₂) /
      (1 - 2 * (max (clusterCoherence 𝕜 v₁ v₂ Λ₁) (clusterCoherence 𝕜 v₂ v₁ Λ₂)).toReal)) := by
  simpa [show (4 : ℝ) / (1 + 1) = 2 by norm_num] using norm_sub_add_norm_sub_le_of_pseudoDual
    (isParsevalFrame_iff.mp hp₁) (isParsevalFrame_iff.mp hp₂)
    (IsParsevalFrame.self_mem_pseudoDualSet hp₁) (IsParsevalFrame.self_mem_pseudoDualSet hp₂)
    hμ hδ₁ hδ₂ hf hp_sparse hc_sparse hp_fin hc_fin hmin

/-- Finite-frame specialization of `norm_sub_add_norm_sub_le_of_dualClusterCoherence`. -/
theorem norm_sub_add_norm_sub_le_of_dualClusterCoherence_of_finite [Finite ι₁] [Finite ι₂]
    (hf₁ : IsHilbertFrame 𝕜 v₁ A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v₂ A₂ B₂)
    (hμ : dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hf : p + c = f)
    (hp_sparse : IsRelativelySparse 𝕜 v₁ Λ₁ δ₁ p) (hc_sparse : IsRelativelySparse 𝕜 v₂ Λ₂ δ₂ c)
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) :
    ‖pStar - p‖ + ‖cStar - c‖ ≤ (4 / (√A₁ + √A₂)) *
      ((δ₁ + δ₂) / (1 - 2 * (dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂).toReal)) :=
  norm_sub_add_norm_sub_le_of_dualClusterCoherence hf₁ hf₂ hμ hδ₁ hδ₂ hf
    hp_sparse hc_sparse (analysisL1NormUniv_ne_top_of_finite v₁ p)
    (analysisL1NormUniv_ne_top_of_finite v₂ c) hmin

/-- Finite-frame specialization of `norm_sub_add_norm_sub_le_max_of_dualClusterCoherence`. -/
theorem norm_sub_add_norm_sub_le_max_of_dualClusterCoherence_of_finite [Finite ι₁] [Finite ι₂]
    (hf₁ : IsHilbertFrame 𝕜 v₁ A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v₂ A₂ B₂)
    (hμ : dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂ < 1 / 2) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hf : p + c = f)
    (hp_sparse : IsRelativelySparse 𝕜 v₁ Λ₁ δ₁ p) (hc_sparse : IsRelativelySparse 𝕜 v₂ Λ₂ δ₂ c)
    (hmin : IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar) :
    ‖pStar - p‖ + ‖cStar - c‖ ≤ 2 * max (√A₁)⁻¹ (√A₂)⁻¹ *
      ((δ₁ + δ₂) / (1 - 2 * (dualClusterCoherence 𝕜 v₁ v₂ Λ₁ Λ₂).toReal)) :=
  norm_sub_add_norm_sub_le_max_of_dualClusterCoherence hf₁ hf₂ hμ hδ₁ hδ₂ hf
    hp_sparse hc_sparse (analysisL1NormUniv_ne_top_of_finite v₁ p)
    (analysisL1NormUniv_ne_top_of_finite v₂ c) hmin

end RecoveryBounds

/-! ### Existence of $\ell^1$-separation minimizers -/

section MinimizerExistence

private lemma lowerSemicontinuous_analysisL1NormUniv_toDual_symm
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (v : ι → H) :
    LowerSemicontinuous (fun w : WeakDual 𝕜 H ↦
      analysisL1NormUniv 𝕜 v ((toDual 𝕜 H).symm (WeakDual.toStrongDual w))) := by
  simp only [analysisL1NormUniv]
  refine lowerSemicontinuous_tsum fun i ↦ ?_
  have heq : (fun w : WeakDual 𝕜 H ↦
      (‖⟪v i, (toDual 𝕜 H).symm (WeakDual.toStrongDual w)⟫_𝕜‖₊ : ℝ≥0∞)) =
      fun w : WeakDual 𝕜 H ↦ (‖w (v i)‖₊ : ℝ≥0∞) := by
    ext w; rw [← nnNorm_star, ← inner_conj_symm]; simp [toDual_symm_apply]
  rw [heq]
  exact (ENNReal.continuous_coe.comp
    (continuous_nnNorm.comp (WeakDual.eval_continuous (v i)))).lowerSemicontinuous

/-- Existence of an $\ell^1$-separation minimizer `(pStar, cStar) : H × H` for any two Hilbert
frames `v₁, v₂` in a complete Hilbert space `H` and any target vector `f : H`. -/
theorem exists_isL1SeparationMinimizer
    {𝕜 H ι₁ ι₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {v₁ : ι₁ → H} {v₂ : ι₂ → H} {A₁ B₁ A₂ B₂ : ℝ}
    (hf₁ : IsHilbertFrame 𝕜 v₁ A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v₂ A₂ B₂) (f : H) :
    ∃ pStar cStar : H, IsL1SeparationMinimizer 𝕜 v₁ v₂ f pStar cStar := by
  have hA₁ := isHilbertFrame_pos 𝕜 hf₁; have hA₂ := isHilbertFrame_pos 𝕜 hf₂
  let Φ : H × H → ℝ≥0∞ := fun q ↦ analysisL1NormUniv 𝕜 v₁ q.1 + analysisL1NormUniv 𝕜 v₂ q.2
  by_cases htop : ∀ f₁ f₂ : H, f₁ + f₂ = f → Φ (f₁, f₂) = ⊤
  · refine ⟨f, 0, add_zero f, fun f₁ f₂ hf ↦ ?_⟩
    change Φ (f, 0) ≤ Φ (f₁, f₂); rw [htop f₁ f₂ hf]; exact le_top
  push Not at htop
  obtain ⟨p₀, c₀, hp₀c₀, hne_top⟩ := htop
  set M : ℝ := (Φ (p₀, c₀)).toReal
  set R : ℝ := max (M / √A₁) (M / √A₂)
  have hbound : ∀ f₁ f₂ : H, Φ (f₁, f₂) ≤ Φ (p₀, c₀) → ‖f₁‖ ≤ R ∧ ‖f₂‖ ≤ R := fun f₁ f₂ hle ↦ by
    have hlt := hle.trans_lt hne_top.lt_top
    have h1 : ‖f₁‖ ≤ M / √A₁ := (le_div_iff₀' (Real.sqrt_pos.mpr hA₁)).mpr
      ((IsHilbertFrame.mul_norm_le_toReal_analysisL1NormUniv hf₁
        (ENNReal.add_lt_top.mp hlt).1.ne).trans
        (ENNReal.toReal_mono hne_top (le_self_add.trans hle)))
    have h2 : ‖f₂‖ ≤ M / √A₂ := (le_div_iff₀' (Real.sqrt_pos.mpr hA₂)).mpr
      ((IsHilbertFrame.mul_norm_le_toReal_analysisL1NormUniv hf₂
        (ENNReal.add_lt_top.mp hlt).2.ne).trans
        (ENNReal.toReal_mono hne_top (le_add_self.trans hle)))
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  let ψ : WeakDual 𝕜 H → H := fun w ↦ (toDual 𝕜 H).symm (WeakDual.toStrongDual w)
  let ψInv : H → WeakDual 𝕜 H := fun x ↦ StrongDual.toWeakDual (toDual 𝕜 H x)
  have hψ_inv : ∀ x : H, ψ (ψInv x) = x := fun x ↦ by simp [ψ, ψInv]
  have hψ_norm : ∀ w : WeakDual 𝕜 H, ‖ψ w‖ = ‖WeakDual.toStrongDual w‖ := fun w ↦
    (toDual 𝕜 H).symm.norm_map _
  let K : Set (WeakDual 𝕜 H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 H) R
  have hC_closed : IsClosed {q : WeakDual 𝕜 H × WeakDual 𝕜 H | ψ q.1 + ψ q.2 = f} := by
    have heq : {q : WeakDual 𝕜 H × WeakDual 𝕜 H | ψ q.1 + ψ q.2 = f} =
        ⋂ y : H, {q : WeakDual 𝕜 H × WeakDual 𝕜 H | q.1 y + q.2 y = ⟪f, y⟫_𝕜} := by
      ext q; simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h y ↦ ?_, fun h ↦ ext_inner_right 𝕜 fun y ↦ ?_⟩
      · have hi : ⟪ψ q.1 + ψ q.2, y⟫_𝕜 = ⟪f, y⟫_𝕜 := by rw [h]
        rw [inner_add_left] at hi; simpa [ψ, toDual_symm_apply] using hi
      · rw [inner_add_left]; simpa [ψ, toDual_symm_apply] using h y
    rw [heq]
    exact isClosed_iInter fun y ↦ isClosed_singleton.preimage
      (((WeakDual.eval_continuous y).comp continuous_fst).add
        ((WeakDual.eval_continuous y).comp continuous_snd))
  let C : Set (WeakDual 𝕜 H × WeakDual 𝕜 H) :=
    (K ×ˢ K) ∩ {q : WeakDual 𝕜 H × WeakDual 𝕜 H | ψ q.1 + ψ q.2 = f}
  have hmem_C : ∀ x y : H, ‖x‖ ≤ R → ‖y‖ ≤ R → x + y = f → (ψInv x, ψInv y) ∈ C :=
    fun x y hx hy hxy ↦ ⟨⟨by simpa [K, ← hψ_norm, hψ_inv] using hx,
      by simpa [K, ← hψ_norm, hψ_inv] using hy⟩, by simp [hψ_inv, hxy]⟩
  have hC_compact : IsCompact C :=
    ((WeakDual.isCompact_closedBall 0 R).prod (WeakDual.isCompact_closedBall 0 R)).inter_right
      hC_closed
  have hC_nonempty : C.Nonempty := by
    obtain ⟨hp₀, hc₀⟩ := hbound p₀ c₀ le_rfl
    exact ⟨(ψInv p₀, ψInv c₀), hmem_C p₀ c₀ hp₀ hc₀ hp₀c₀⟩
  let Ψ : WeakDual 𝕜 H × WeakDual 𝕜 H → ℝ≥0∞ := fun q ↦ Φ (ψ q.1, ψ q.2)
  have hΨ_lsc : LowerSemicontinuous Ψ :=
    ((lowerSemicontinuous_analysisL1NormUniv_toDual_symm (𝕜 := 𝕜) v₁).comp continuous_fst).add
      ((lowerSemicontinuous_analysisL1NormUniv_toDual_symm (𝕜 := 𝕜) v₂).comp continuous_snd)
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ :=
    (hΨ_lsc.lowerSemicontinuousOn C).exists_isMinOn hC_nonempty hC_compact
  refine ⟨ψ qStar.1, ψ qStar.2, hqStar_mem.2, fun f₁ f₂ hf ↦ ?_⟩
  change Ψ qStar ≤ Φ (f₁, f₂)
  rcases le_total (Φ (p₀, c₀)) (Φ (f₁, f₂)) with hle | hle
  · obtain ⟨hp₀, hc₀⟩ := hbound p₀ c₀ le_rfl
    exact (hqStar_min (hmem_C p₀ c₀ hp₀ hc₀ hp₀c₀)).trans (by simpa [Ψ, hψ_inv] using hle)
  · obtain ⟨hf₁_norm, hf₂_norm⟩ := hbound f₁ f₂ hle
    simpa [Ψ, hψ_inv] using hqStar_min (hmem_C f₁ f₂ hf₁_norm hf₂_norm hf)

end MinimizerExistence

/-! ### Positive witness and sharpness counterexamples -/

section Witnesses

private lemma isParsevalFrame_of_tsum_eq {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (v : ι → H)
    (hv : ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
      (∑' i : ι, ‖⟪v i, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2) : IsParsevalFrame 𝕜 v := by
  refine isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
  obtain ⟨hs, heq⟩ := hv x; exact ⟨hs, by rw [heq, one_mul], by rw [heq, one_mul]⟩

private lemma isTightFrame_of_sum_eq {𝕜 H ι : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (v : ι → H) {A : ℝ} (hA : 0 < A)
    (hv : ∀ x : H, (∑ i : ι, ‖⟪v i, x⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2) : IsTightFrame 𝕜 v A := by
  refine isTightFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨hA, le_rfl, fun x ↦ ?_⟩)
  exact ⟨Summable.of_finite, by rw [tsum_fintype, hv x], by rw [tsum_fintype, hv x]⟩

private def stdBasisFinTwo : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]

private lemma isParsevalFrame_stdBasisFinTwo : IsParsevalFrame ℂ stdBasisFinTwo := by
  refine isParsevalFrame_of_tsum_eq stdBasisFinTwo fun x ↦ ⟨Summable.of_finite, ?_⟩
  rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [stdBasisFinTwo, PiLp.inner_apply, Fin.sum_univ_two]

private def ninePairParsevalFinTwo : Fin 2 × Fin 9 → EuclideanSpace ℂ (Fin 2)
  | (0, _) => WithLp.toLp 2 ![1 / 3, 0]
  | (1, _) => WithLp.toLp 2 ![0, 1 / 3]

private lemma isParsevalFrame_ninePairParsevalFinTwo :
    IsParsevalFrame ℂ ninePairParsevalFinTwo := by
  refine isParsevalFrame_of_tsum_eq ninePairParsevalFinTwo fun x ↦ ⟨Summable.of_finite, ?_⟩
  rw [tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp [ninePairParsevalFinTwo, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Concrete positive witness on `EuclideanSpace ℂ (Fin 2)` exhibiting two Parseval frames with
`dualClusterCoherence < 1 / 2`, `jointConcentration < 1 / 2`, existence of an $\ell^1$-separation
minimizer, and the explicit recovery error bound. -/
theorem exists_parseval_separation_witness_finTwo :
    ∃ (v₁ : Fin 2 → EuclideanSpace ℂ (Fin 2))
      (v₂ : Fin 2 × Fin 9 → EuclideanSpace ℂ (Fin 2))
      (Λ₁ : Set (Fin 2)) (Λ₂ : Set (Fin 2 × Fin 9))
      (f p c pStar cStar : EuclideanSpace ℂ (Fin 2)),
      IsParsevalFrame ℂ v₁ ∧ IsParsevalFrame ℂ v₂ ∧
      max (clusterCoherence ℂ v₁ v₂ Λ₁) (clusterCoherence ℂ v₂ v₁ Λ₂) < 1 / 2 ∧
      dualClusterCoherence ℂ v₁ v₂ Λ₁ Λ₂ < 1 / 2 ∧
      jointConcentration ℂ v₁ v₂ Λ₁ Λ₂ < 1 / 2 ∧
      p + c = f ∧ IsRelativelySparse ℂ v₁ Λ₁ (1 / 10) p ∧ IsRelativelySparse ℂ v₂ Λ₂ 0 c ∧
      IsL1SeparationMinimizer ℂ v₁ v₂ f pStar cStar ∧ ‖pStar - p‖ + ‖cStar - c‖ ≤ 3 / 5 := by
  let Λ₁ : Set (Fin 2) := {0}; let Λ₂ : Set (Fin 2 × Fin 9) := ∅
  have hcc₁ : clusterCoherence ℂ stdBasisFinTwo ninePairParsevalFinTwo Λ₁ ≤ 1 / 3 := by
    refine iSup_le fun ⟨a, b⟩ ↦ ?_
    have huniv : (Finset.univ : Finset Λ₁) = {⟨0, Set.mem_singleton 0⟩} := by
      ext ⟨i, hi⟩; fin_cases i
      · simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.ext_iff, true_iff]; rfl
      · simp [Λ₁] at hi
    rw [tsum_fintype, huniv, Finset.sum_singleton]
    fin_cases a <;>
      simp [stdBasisFinTwo, ninePairParsevalFinTwo, PiLp.inner_apply, Fin.sum_univ_two]
  have hmax_le : max (clusterCoherence ℂ stdBasisFinTwo ninePairParsevalFinTwo Λ₁)
      (clusterCoherence ℂ ninePairParsevalFinTwo stdBasisFinTwo Λ₂) ≤ 1 / 3 :=
    max_le hcc₁ (by simp [Λ₂])
  have hmax_lt := hmax_le.trans_lt (by norm_num : (1 / 3 : ℝ≥0∞) < 1 / 2)
  have hdual_lt := (IsParsevalFrame.dualClusterCoherence_le isParsevalFrame_stdBasisFinTwo
    isParsevalFrame_ninePairParsevalFinTwo Λ₁ Λ₂).trans_lt hmax_lt
  have hjoint_lt := (jointConcentration_le_dualClusterCoherence (𝕜 := ℂ) _ _ _ _).trans_lt hdual_lt
  let p : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, (1 / 10 : ℂ)]
  let c : EuclideanSpace ℂ (Fin 2) := 0
  obtain ⟨pStar, cStar, hmin⟩ := exists_isL1SeparationMinimizer
    (isParsevalFrame_iff.mp isParsevalFrame_stdBasisFinTwo)
    (isParsevalFrame_iff.mp isParsevalFrame_ninePairParsevalFinTwo) (p + c)
  have hp_sparse : IsRelativelySparse ℂ stdBasisFinTwo Λ₁ (1 / 10) p := by
    have hcompl : (Finset.univ : Finset (↥Λ₁ᶜ)) = {⟨1, by simp [Λ₁]⟩} := by
      ext ⟨i, hi⟩; fin_cases i
      · simp [Λ₁] at hi
      · simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.ext_iff, true_iff]; rfl
    rw [isRelativelySparse_iff, analysisL1Norm, tsum_fintype, hcompl, Finset.sum_singleton]
    have hnn : ‖⟪stdBasisFinTwo 1, p⟫_ℂ‖₊ = (1 / 10 : ℝ≥0) := by
      apply NNReal.coe_injective; simp [stdBasisFinTwo, p, PiLp.inner_apply, Fin.sum_univ_two]
    rw [hnn, ENNReal.ofReal_eq_coe_nnreal (by norm_num)]; norm_cast
  have hc_sparse : IsRelativelySparse ℂ ninePairParsevalFinTwo Λ₂ 0 c := by
    simp [IsRelativelySparse, c]
  have hbound := norm_sub_add_norm_sub_le_of_parsevalClusterCoherence
    isParsevalFrame_stdBasisFinTwo isParsevalFrame_ninePairParsevalFinTwo
    hmax_lt (by norm_num : (0 : ℝ) ≤ 1 / 10) le_rfl rfl hp_sparse hc_sparse
    (analysisL1NormUniv_ne_top_of_finite _ _) (analysisL1NormUniv_ne_top_of_finite _ _) hmin
  have hmax_toReal :
      (max (clusterCoherence ℂ stdBasisFinTwo ninePairParsevalFinTwo Λ₁)
        (clusterCoherence ℂ ninePairParsevalFinTwo stdBasisFinTwo Λ₂)).toReal ≤ 1 / 3 := by
    simpa using ENNReal.toReal_mono (by norm_num) hmax_le
  have hdiv := div_le_div_of_nonneg_left
    (b := 1 - 2 * (max (clusterCoherence ℂ stdBasisFinTwo ninePairParsevalFinTwo Λ₁)
      (clusterCoherence ℂ ninePairParsevalFinTwo stdBasisFinTwo Λ₂)).toReal)
    (by norm_num : (0 : ℝ) ≤ (1 / 10 : ℝ) + 0)
    (by norm_num : (0 : ℝ) < 1 - 2 * (1 / 3 : ℝ)) (by linarith)
  exact ⟨stdBasisFinTwo, ninePairParsevalFinTwo, Λ₁, Λ₂, p + c, p, c, pStar, cStar,
    isParsevalFrame_stdBasisFinTwo, isParsevalFrame_ninePairParsevalFinTwo, hmax_lt, hdual_lt,
    hjoint_lt, rfl, hp_sparse, hc_sparse, hmin,
    hbound.trans ((mul_le_mul_of_nonneg_left hdiv zero_le_two).trans_eq (by norm_num))⟩

private def scaledFrameOne : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1 / 10, 0]
  | 1 => WithLp.toLp 2 ![0, 1 / 10]

private def scaledFrameTwo (j : Fin 200) : EuclideanSpace ℂ (Fin 2) :=
  if (j : ℕ) < 100 then WithLp.toLp 2 ![1 / 100, 0] else WithLp.toLp 2 ![0, 1 / 100]

private lemma isTightFrame_scaledFrameOne : IsTightFrame ℂ scaledFrameOne (1 / 100) := by
  refine isTightFrame_of_sum_eq scaledFrameOne (by norm_num) fun x ↦ ?_
  rw [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [scaledFrameOne, PiLp.inner_apply, Fin.sum_univ_two]; ring

private lemma isTightFrame_scaledFrameTwo : IsTightFrame ℂ scaledFrameTwo (1 / 100) := by
  refine isTightFrame_of_sum_eq scaledFrameTwo (by norm_num) fun x ↦ ?_
  rw [show (∑ i : Fin 200, ‖⟪scaledFrameTwo i, x⟫_ℂ‖ ^ 2) =
      (∑ i : Fin 100, ‖⟪scaledFrameTwo (Fin.castAdd 100 i), x⟫_ℂ‖ ^ 2) +
        (∑ i : Fin 100, ‖⟪scaledFrameTwo (Fin.natAdd 100 i), x⟫_ℂ‖ ^ 2) from
      Fin.sum_univ_add (a := 100) (b := 100) _]
  have h0 : ∀ i : Fin 100, (Fin.castAdd 100 i : ℕ) < 100 := fun i ↦ i.isLt
  have h1 : ∀ i : Fin 100, ¬ ((Fin.natAdd 100 i : ℕ) < 100) := fun i ↦ by simp
  simp only [scaledFrameTwo, h0, ↓reduceIte, h1, PiLp.inner_apply, Fin.sum_univ_two,
    EuclideanSpace.norm_sq_eq]
  norm_num; ring

private lemma analysisL1NormUniv_scaledFrameOne (x : EuclideanSpace ℂ (Fin 2)) :
    analysisL1NormUniv ℂ scaledFrameOne x =
      ENNReal.ofReal ((1 / 10 : ℝ) * (‖x 0‖ + ‖x 1‖)) := by
  have hrow : ∀ i : Fin 2,
      (‖⟪scaledFrameOne i, x⟫_ℂ‖₊ : ℝ≥0∞) = ENNReal.ofReal ((1 / 10 : ℝ) * ‖x i‖) := fun i ↦ by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; congr 1; apply NNReal.coe_injective
    fin_cases i <;> simp [scaledFrameOne, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [analysisL1NormUniv, tsum_fintype, Fin.sum_univ_two, hrow 0, hrow 1,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

private lemma analysisL1NormUniv_scaledFrameTwo (x : EuclideanSpace ℂ (Fin 2)) :
    analysisL1NormUniv ℂ scaledFrameTwo x = ENNReal.ofReal (‖x 0‖ + ‖x 1‖) := by
  have h0 : ∀ i : Fin 100, (‖⟪scaledFrameTwo (Fin.castAdd 100 i), x⟫_ℂ‖₊ : ℝ≥0∞) =
      ENNReal.ofReal ((1 / 100 : ℝ) * ‖x 0‖) := fun i ↦ by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; congr 1; apply NNReal.coe_injective
    simp [scaledFrameTwo, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have h1 : ∀ i : Fin 100, (‖⟪scaledFrameTwo (Fin.natAdd 100 i), x⟫_ℂ‖₊ : ℝ≥0∞) =
      ENNReal.ofReal ((1 / 100 : ℝ) * ‖x 1‖) := fun i ↦ by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; congr 1; apply NNReal.coe_injective
    simp [scaledFrameTwo, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [analysisL1NormUniv, tsum_fintype,
    show (∑ i : Fin 200, (‖⟪scaledFrameTwo i, x⟫_ℂ‖₊ : ℝ≥0∞)) =
      (∑ i : Fin 100, (‖⟪scaledFrameTwo (Fin.castAdd 100 i), x⟫_ℂ‖₊ : ℝ≥0∞)) +
        (∑ i : Fin 100, (‖⟪scaledFrameTwo (Fin.natAdd 100 i), x⟫_ℂ‖₊ : ℝ≥0∞)) from
      Fin.sum_univ_add (a := 100) (b := 100) _]
  have hrow : ∀ a : Fin 2,
      (100 : ℝ≥0∞) * ENNReal.ofReal ((1 / 100 : ℝ) * ‖x a‖) = ENNReal.ofReal ‖x a‖ := fun a ↦ by
    rw [show (100 : ℝ≥0∞) = ENNReal.ofReal 100 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  simp_rw [h0, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_ofNat, hrow 0, hrow 1, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]

/-- Sharpness counterexample for the lower frame-bound scaling: for tight frames with
`A₁ = B₁ = A₂ = B₂ = 1 / 100`, replacing `max (√A₁)⁻¹ (√A₂)⁻¹` by `max B₁ B₂` in the
recovery bound fails strictly. -/
theorem exists_scaled_tightFrame_upperBound_counterexample :
    ∃ (v₁ : Fin 2 → EuclideanSpace ℂ (Fin 2)) (v₂ : Fin 200 → EuclideanSpace ℂ (Fin 2))
      (Λ₁ : Set (Fin 2)) (Λ₂ : Set (Fin 200))
      (δ₁ δ₂ : ℝ) (f p c pStar cStar : EuclideanSpace ℂ (Fin 2)),
      IsTightFrame ℂ v₁ (1 / 100) ∧ IsTightFrame ℂ v₂ (1 / 100) ∧
      jointConcentration ℂ v₁ v₂ Λ₁ Λ₂ < 1 / 2 ∧ 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ p + c = f ∧
      IsRelativelySparse ℂ v₁ Λ₁ δ₁ p ∧ IsRelativelySparse ℂ v₂ Λ₂ δ₂ c ∧
      analysisL1NormUniv ℂ v₁ p ≠ ⊤ ∧ analysisL1NormUniv ℂ v₂ c ≠ ⊤ ∧
      IsL1SeparationMinimizer ℂ v₁ v₂ f pStar cStar ∧
      2 * max (1 / 100 : ℝ) (1 / 100 : ℝ) *
        ((δ₁ + δ₂) / (1 - 2 * (jointConcentration ℂ v₁ v₂ Λ₁ Λ₂).toReal)) <
        ‖pStar - p‖ + ‖cStar - c‖ := by
  let Λ₁ : Set (Fin 2) := {0}; let Λ₂ : Set (Fin 200) := ∅
  have hκ_le : jointConcentration ℂ scaledFrameOne scaledFrameTwo Λ₁ Λ₂ ≤ 1 / 10 := by
    refine iSup₂_le fun p' c' ↦ ?_
    have hp'_sub : analysisL1Norm ℂ scaledFrameOne Λ₁ p' =
        ENNReal.ofReal ((1 / 10 : ℝ) * ‖p' 0‖) := by
      have huniv : (Finset.univ : Finset Λ₁) = {⟨0, Set.mem_singleton 0⟩} := by
        ext ⟨i, hi⟩; fin_cases i
        · simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.ext_iff, true_iff]; rfl
        · simp [Λ₁] at hi
      rw [analysisL1Norm, tsum_fintype, huniv, Finset.sum_singleton,
        ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      congr 1; apply NNReal.coe_injective
      simp [scaledFrameOne, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have hnum_le : analysisL1Norm ℂ scaledFrameOne Λ₁ p' +
        analysisL1Norm ℂ scaledFrameTwo Λ₂ c' ≤
        (1 / 10 : ℝ≥0∞) *
          (analysisL1NormUniv ℂ scaledFrameOne c' + analysisL1NormUniv ℂ scaledFrameTwo p') := by
      have h10_enn : (1 / 10 : ℝ≥0∞) = ENNReal.ofReal (1 / 10) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [analysisL1Norm_empty, add_zero, hp'_sub, analysisL1NormUniv_scaledFrameOne,
        analysisL1NormUniv_scaledFrameTwo, ← ENNReal.ofReal_add (by positivity) (by positivity),
        h10_enn, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hc'_nn : 0 ≤ (1 / 10 : ℝ) * (‖c' 0‖ + ‖c' 1‖) := by positivity
      linarith [norm_nonneg (p' 1)]
    set den := analysisL1NormUniv ℂ scaledFrameOne c' + analysisL1NormUniv ℂ scaledFrameTwo p'
    by_cases h0 : den = 0
    · simp [h0, le_zero_iff.mp (hnum_le.trans_eq (by simp [h0]))]
    · by_cases htop : den = ⊤
      · simp [htop]
      · exact (ENNReal.div_le_iff h0 htop).mpr hnum_le
  let p : EuclideanSpace ℂ (Fin 2) := 0
  let c : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hc_sparse : IsRelativelySparse ℂ scaledFrameTwo Λ₂ 1 c := by
    rw [isRelativelySparse_iff]
    change analysisL1Norm ℂ scaledFrameTwo (∅ : Set (Fin 200))ᶜ c ≤ ENNReal.ofReal 1
    rw [compl_empty, analysisL1Norm_univ, analysisL1NormUniv_scaledFrameTwo]; simp [c]
  have hmin : IsL1SeparationMinimizer ℂ scaledFrameOne scaledFrameTwo c c 0 := by
    refine ⟨add_zero c, fun f₁ f₂ hf ↦ ?_⟩
    rw [analysisL1NormUniv_zero, add_zero, analysisL1NormUniv_scaledFrameOne,
      analysisL1NormUniv_scaledFrameOne, analysisL1NormUniv_scaledFrameTwo,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc0 : c 0 = 0 := by simp [c]
    have hc1 : c 1 = 1 := by simp [c]
    have hf1 : f₁ 1 + f₂ 1 = 1 := by
      simpa [hc1] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hf
    have htri : (1 : ℝ) ≤ ‖f₁ 1‖ + ‖f₂ 1‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
        _ = ‖f₁ 1 + f₂ 1‖ := by rw [hf1]
        _ ≤ ‖f₁ 1‖ + ‖f₂ 1‖ := norm_add_le _ _
    simp only [hc0, norm_zero, hc1, norm_one, zero_add, mul_one]
    linarith [norm_nonneg (f₁ 0), norm_nonneg (f₂ 0), norm_nonneg (f₂ 1)]
  have hnorm_err : ‖c - p‖ + ‖(0 : EuclideanSpace ℂ (Fin 2)) - c‖ = 2 := by
    have hc_norm : ‖c‖ = 1 := by simp [c, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [show p = 0 from rfl, sub_zero, zero_sub, norm_neg, hc_norm]; norm_num
  have hκ_toReal : (jointConcentration ℂ scaledFrameOne scaledFrameTwo Λ₁ Λ₂).toReal ≤ 1 / 10 := by
    simpa using ENNReal.toReal_mono (by norm_num) hκ_le
  have hdiv := div_le_div_of_nonneg_left
    (b := 1 - 2 * (jointConcentration ℂ scaledFrameOne scaledFrameTwo Λ₁ Λ₂).toReal)
    (by norm_num : (0 : ℝ) ≤ (0 : ℝ) + 1) (by norm_num : (0 : ℝ) < 1 - 2 * (1 / 10 : ℝ))
    (by linarith)
  have hbad_lt : 2 * max (1 / 100 : ℝ) (1 / 100 : ℝ) * (((0 : ℝ) + 1) /
      (1 - 2 * (jointConcentration ℂ scaledFrameOne scaledFrameTwo Λ₁ Λ₂).toReal)) <
      ‖c - p‖ + ‖(0 : EuclideanSpace ℂ (Fin 2)) - c‖ := by
    rw [hnorm_err, max_self]
    exact (mul_le_mul_of_nonneg_left hdiv (by norm_num)).trans_lt (by norm_num)
  exact ⟨scaledFrameOne, scaledFrameTwo, Λ₁, Λ₂, 0, 1, c, p, c, c, 0,
    isTightFrame_scaledFrameOne, isTightFrame_scaledFrameTwo,
    hκ_le.trans_lt (by norm_num : (1 / 10 : ℝ≥0∞) < 1 / 2), le_rfl, zero_le_one,
    zero_add c, by simp [IsRelativelySparse, p], hc_sparse, analysisL1NormUniv_ne_top_of_finite _ _,
    analysisL1NormUniv_ne_top_of_finite _ _, hmin, hbad_lt⟩

private abbrev L2Seq := lp (fun _ : ℕ ↦ ℂ) 2

private def divMod8 : ℕ × Fin 8 ≃ ℕ where
  toFun kr := 8 * kr.1 + kr.2.val
  invFun n := (n / 8, ⟨n % 8, Nat.mod_lt n (by norm_num)⟩)
  left_inv kr := by rcases kr with ⟨k, r⟩; ext <;> dsimp <;> omega
  right_inv n := by dsimp; omega

private def stdL2Basis (n : ℕ) : L2Seq := lp.single 2 n (1 : ℂ)

private def repL2Frame (n : ℕ) : L2Seq := ((1 / √8 : ℝ) : ℂ) • stdL2Basis (n / 8)

private lemma inner_stdL2Basis (n : ℕ) (x : L2Seq) : ⟪stdL2Basis n, x⟫_ℂ = x n := by
  rw [stdL2Basis, lp.inner_single_left]; simp

private lemma inner_repL2Frame_divMod8 (k : ℕ) (r : Fin 8) (x : L2Seq) :
    ⟪repL2Frame (divMod8 (k, r)), x⟫_ℂ = ((1 / √8 : ℝ) : ℂ) * x k := by
  have hdiv : (8 * k + r.val) / 8 = k := by omega
  simp [repL2Frame, divMod8, hdiv, inner_smul_left, inner_stdL2Basis]

private lemma isParsevalFrame_stdL2Basis : IsParsevalFrame ℂ stdL2Basis := by
  refine isParsevalFrame_of_tsum_eq stdL2Basis fun x ↦ ?_
  simp_rw [inner_stdL2Basis]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have htsum : (∑' n : ℕ, ‖x n‖ ^ 2) = ‖x‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
  exact ⟨hsum, htsum⟩

private lemma isParsevalFrame_repL2Frame : IsParsevalFrame ℂ repL2Frame := by
  refine isParsevalFrame_of_tsum_eq repL2Frame fun x ↦ ?_
  have hstd := (isHilbertFrame_iff.mp (isParsevalFrame_iff.mp isParsevalFrame_stdL2Basis)).2.2 x
  simp_rw [inner_stdL2Basis] at hstd
  have hstd_eq : (∑' k : ℕ, ‖x k‖ ^ 2) = ‖x‖ ^ 2 :=
    le_antisymm (by simpa using hstd.2.2) (by simpa using hstd.2.1)
  have hrow : ∀ k : ℕ,
      ∑ r : Fin 8, ‖⟪repL2Frame (divMod8 (k, r)), x⟫_ℂ‖ ^ 2 = ‖x k‖ ^ 2 := fun k ↦ by
    have h8 : (√8 : ℝ) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    simp_rw [inner_repL2Frame_divMod8, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √8), mul_pow, one_div, inv_pow, h8,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hprod : Summable (fun kr : ℕ × Fin 8 ↦ ‖⟪repL2Frame (divMod8 kr), x⟫_ℂ‖ ^ 2) := by
    refine summable_of_sum_le (c := ‖x‖ ^ 2) (fun _ ↦ sq_nonneg _) fun F ↦ ?_
    calc ∑ kr ∈ F, ‖⟪repL2Frame (divMod8 kr), x⟫_ℂ‖ ^ 2
        ≤ ∑ kr ∈ F.image Prod.fst ×ˢ Finset.univ, ‖⟪repL2Frame (divMod8 kr), x⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun ⟨k, r⟩ hkr ↦
            Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hkr, Finset.mem_univ _⟩)
            (fun _ _ _ ↦ sq_nonneg _)
      _ = ∑ k ∈ F.image Prod.fst, ‖x k‖ ^ 2 := by rw [Finset.sum_product]; simp_rw [hrow]
      _ ≤ ‖x‖ ^ 2 := hstd_eq ▸ hstd.1.sum_le_tsum (F.image Prod.fst) (fun _ _ ↦ sq_nonneg _)
  refine ⟨(divMod8.summable_iff (f := fun n ↦ ‖⟪repL2Frame n, x⟫_ℂ‖ ^ 2)).mp hprod, ?_⟩
  rw [← divMod8.tsum_eq, hprod.tsum_prod]; simp_rw [tsum_fintype, hrow, hstd_eq]

private def sqrt8NN : ℝ≥0 := ⟨√8, Real.sqrt_nonneg 8⟩

private lemma inv_sqrt8_mul_repL2 (x : L2Seq) :
    (sqrt8NN : ℝ≥0∞)⁻¹ * analysisL1NormUniv ℂ repL2Frame x =
      analysisL1NormUniv ℂ stdL2Basis x := by
  have hc8_pos : 0 < sqrt8NN := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (sqrt8NN : ℝ≥0∞) * analysisL1NormUniv ℂ stdL2Basis x =
      analysisL1NormUniv ℂ repL2Frame x := by
    have hrhs : analysisL1NormUniv ℂ repL2Frame x =
        ∑' k : ℕ, ∑ r : Fin 8, (‖⟪repL2Frame (divMod8 (k, r)), x⟫_ℂ‖₊ : ℝ≥0∞) := by
      rw [analysisL1NormUniv, ← divMod8.tsum_eq, tsum_prod']
      exact tsum_congr fun k ↦ tsum_fintype _
    rw [hrhs, analysisL1NormUniv, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp_rw [inner_repL2Frame_divMod8, inner_stdL2Basis, nnNorm_mul, ENNReal.coe_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.coe_natCast, ← ENNReal.coe_mul]
    congr 2; apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_natCast, coe_nnNorm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √8)]
    change √8 = (8 : ℝ) * (1 / √8)
    rw [mul_one_div, eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)), ← sq,
      Real.sq_sqrt (by norm_num)]
  rw [← hmul, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc8_pos.ne')
    ENNReal.coe_ne_top, one_mul]

private lemma summable_norm_stdL2 {x : L2Seq} (hx : analysisL1NormUniv ℂ stdL2Basis x ≠ ⊤) :
    Summable (fun k : ℕ ↦ ‖x k‖) := by
  have h1 : (∑' k : ℕ, (‖x k‖₊ : ℝ≥0∞)) = analysisL1NormUniv ℂ stdL2Basis x :=
    tsum_congr fun k ↦ by rw [inner_stdL2Basis]
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp (h1 ▸ hx))

private lemma not_summable_one_div_nat_add :
    ¬ Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := by
  have h1 : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹) :=
    mt Real.summable_nat_pow_inv.mp (lt_irrefl 1)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).not.mpr h1

/-- Sharpness counterexample for infinite clusters: even for two Parseval frames on `ℓ²(ℕ, ℂ)`
with `jointConcentration < 1 / 2` and `0`-relative sparsity, dropping the background finiteness
hypothesis `analysisL1NormUniv ℂ v₁ p ≠ ⊤` allows a global $\ell^1$-separation minimizer to
violate the recovery bound. -/
theorem exists_infinite_l1_counterexample :
    ∃ (v₁ v₂ : ℕ → lp (fun _ : ℕ ↦ ℂ) 2) (Λ₁ Λ₂ : Set ℕ)
      (δ₁ δ₂ : ℝ) (f p c pStar cStar : lp (fun _ : ℕ ↦ ℂ) 2),
      IsParsevalFrame ℂ v₁ ∧ IsParsevalFrame ℂ v₂ ∧ Λ₁.Infinite ∧
      jointConcentration ℂ v₁ v₂ Λ₁ Λ₂ < 1 / 2 ∧ 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ p + c = f ∧
      IsRelativelySparse ℂ v₁ Λ₁ δ₁ p ∧ IsRelativelySparse ℂ v₂ Λ₂ δ₂ c ∧
      analysisL1NormUniv ℂ v₁ p = ⊤ ∧ analysisL1NormUniv ℂ v₂ c ≠ ⊤ ∧
      IsL1SeparationMinimizer ℂ v₁ v₂ f pStar cStar ∧
      (4 / (√1 + √1)) * ((δ₁ + δ₂) / (1 - 2 * (jointConcentration ℂ v₁ v₂ Λ₁ Λ₂).toReal)) <
        ‖pStar - p‖ + ‖cStar - c‖ := by
  have hc8_pos : 0 < sqrt8NN := Real.sqrt_pos.mpr (by norm_num)
  have hκ_le : jointConcentration ℂ stdL2Basis repL2Frame Set.univ ∅ ≤ (sqrt8NN : ℝ≥0∞)⁻¹ := by
    refine iSup₂_le fun p' c' ↦ ?_
    rw [analysisL1Norm_empty, add_zero, analysisL1Norm_univ]
    have hmul : analysisL1NormUniv ℂ stdL2Basis p' ≤ (sqrt8NN : ℝ≥0∞)⁻¹ *
        (analysisL1NormUniv ℂ stdL2Basis c' + analysisL1NormUniv ℂ repL2Frame p') := by
      rw [← inv_sqrt8_mul_repL2 p']; exact mul_le_mul_of_nonneg_left le_add_self zero_le
    set den := analysisL1NormUniv ℂ stdL2Basis c' + analysisL1NormUniv ℂ repL2Frame p'
    by_cases h0 : den = 0
    · simp [h0, le_zero_iff.mp (hmul.trans_eq (by simp [h0]))]
    · by_cases htop : den = ⊤
      · simp [htop]
      · exact (ENNReal.div_le_iff h0 htop).mpr hmul
  have hc8_lt : (sqrt8NN : ℝ≥0∞)⁻¹ < 1 / 2 := by
    rw [show (1 / 2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ by norm_num,
      ENNReal.inv_lt_inv, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    simp only [NNReal.coe_ofNat, sqrt8NN]; rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let pFun : ℕ → ℂ := fun k ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)
  have hp_mem : Memℓp pFun 2 := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_; rw [h2]
    have hbasel : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    refine hbasel.congr fun k ↦ ?_
    simp only [pFun, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs, one_div]
    rw [abs_of_pos (by positivity), inv_pow]
  let p : L2Seq := ⟨pFun, hp_mem⟩
  have hp_apply : ∀ k : ℕ, p k = pFun k := fun _ ↦ rfl
  have hp_val : ∀ k : ℕ, ‖p k‖ = ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    simp only [hp_apply k, pFun, Complex.norm_real, Real.norm_eq_abs, one_div]
    exact abs_of_pos (by positivity)
  have hp_top : analysisL1NormUniv ℂ stdL2Basis p = ⊤ := by
    by_contra hne; exact not_summable_one_div_nat_add ((summable_norm_stdL2 hne).congr hp_val)
  have hmin : IsL1SeparationMinimizer ℂ stdL2Basis repL2Frame p 0 p := by
    refine ⟨zero_add p, fun f₁ f₂ hf ↦ ?_⟩
    suffices hinf : analysisL1NormUniv ℂ stdL2Basis f₁ + analysisL1NormUniv ℂ repL2Frame f₂ = ⊤ by
      rw [hinf]; exact le_top
    by_contra hne
    have hlt := lt_top_iff_ne_top.mpr hne
    have hsum₁ := summable_norm_stdL2 (ENNReal.add_lt_top.mp hlt).1.ne
    have htop₂ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.coe_pos.mpr hc8_pos))
      (ENNReal.add_lt_top.mp hlt).2
    have hsum₂ := summable_norm_stdL2 ((inv_sqrt8_mul_repL2 f₂).symm ▸ htop₂.ne)
    refine not_summable_one_div_nat_add
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hsum₁.add hsum₂))
    have hf_eq : f₁ k + f₂ k = p k := by simpa using congrArg (fun v : L2Seq ↦ v k) hf
    rw [← hp_val k, ← hf_eq]; exact norm_add_le _ _
  have hbad_lt : (4 / (√1 + √1)) * (((0 : ℝ) + 0) /
      (1 - 2 * (jointConcentration ℂ stdL2Basis repL2Frame Set.univ ∅).toReal)) <
      ‖(0 : L2Seq) - p‖ + ‖p - 0‖ := by
    have hp_ne : p ≠ 0 := fun h0 ↦ by
      have hp0 : p 0 = 0 := by rw [h0]; rfl
      rw [hp_apply 0] at hp0; simp [pFun] at hp0
    simpa [zero_sub, norm_neg, sub_zero] using mul_pos two_pos (norm_pos_iff.mpr hp_ne)
  exact ⟨stdL2Basis, repL2Frame, Set.univ, ∅, 0, 0, p, p, 0, 0, p,
    isParsevalFrame_stdL2Basis, isParsevalFrame_repL2Frame, Set.infinite_univ,
    hκ_le.trans_lt hc8_lt, le_rfl, le_rfl, add_zero p,
    by simp [IsRelativelySparse], by simp [IsRelativelySparse], hp_top, by simp, hmin, hbad_lt⟩

end Witnesses

end

end PaperLib.InnerProductSpace
