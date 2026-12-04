module

public import PaperLib.Analysis.InnerProductSpace.KernelMeanEmbedding.ScalarInclusion
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Normed.Group.ZeroAtInfty
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# $C_0$-Universal Reproducing Kernels and the Real Gaussian RKHS

This module develops the topological and measure-theoretic theory of real scalar reproducing kernel
Hilbert spaces continuously embedded into $C_0(E, \mathbb{R})$ and establishes the full suite of
properties for the concrete Gaussian reproducing kernel
$k_{\mathrm{Gauss}}(x, y) = \exp(-(x - y)^2)$ on $\mathbb{R}$:

1. **$C_0(E)$-embedding, Banach–Steinhaus feature bound, and section criterion:** an RKHS
   $\mathscr{H}$ satisfies $\mathscr{H} \subseteq C_0(E, \mathbb{R})$ (`PaperLib.RKHS.IsC0Kernel`)
   if and only if its diagonal scalar kernel is bounded above and every kernel section belongs to
   $C_0(E, \mathbb{R})$; under `PaperLib.RKHS.IsC0Kernel`, the Banach–Steinhaus theorem yields a
   uniform norm bound on `PaperLib.RKHS.scalarFeatureMap ℋ` and a continuous linear injection
   `PaperLib.RKHS.toC0CLM : ℋ →L[ℝ] C₀(E, ℝ)` of norm
   $\sup(\{0\} \cup \{\|\varphi(x)\|_{\mathscr{H}} : x \in E\})$.
2. **Separability, measurability, and $L^p$-integrability:** over separable spaces $E$, every
   $C_0$-kernel RKHS is separable; when $\mathscr{H}$ is separable and open sets in $E$ are
   measurable, `PaperLib.RKHS.scalarFeatureMap ℋ` is strongly measurable and lies in
   $L^p(\mu; \mathscr{H})$ for every finite measure $\mu$.
3. **$C_0(E)$-universality and universal $L^2(\rho)$-density:** on a second-countable locally
   compact Hausdorff Borel space $E$, supremum density in $C_0(E, \mathbb{R})$
   (`PaperLib.RKHS.IsC0Universal`) is equivalent—via Hahn–Banach separation,
   Jordan–Riesz–Markov–Kakutani representation, and Radon–Nikodym differentiation—to
   $L^2(\rho)$-density across all Borel probability measures $\rho$ on $E$, and implies
   `PaperLib.RKHS.IsCharacteristic ℋ`.
4. **The concrete Gaussian RKHS on $\mathbb{R}$:** via an isometric Fock-space equivalence
   `PaperLib.RKHS.gaussianFockEquiv : GaussianRKHS ≃ₗᵢ[ℝ] ℓ²(ℕ, ℝ)`, we prove positive
   semidefiniteness, strict positive definiteness, membership of $x \mapsto x^n \exp(-x^2)$,
   linear independence of finite feature sets, infinite-dimensionality, separability,
   $C_0(\mathbb{R})$-membership, universal $L^2(\rho)$-density, $C_0(\mathbb{R})$-universality,
   and characteristicness.

## Main declarations

- `PaperLib.RKHS.IsC0Kernel`, `PaperLib.RKHS.toC0Map`,
  `PaperLib.RKHS.exists_norm_scalarFeatureMap_le_of_isC0Kernel`, `PaperLib.RKHS.toC0CLM`,
  `PaperLib.RKHS.norm_toC0CLM`, `PaperLib.RKHS.isC0Kernel_of_bdd_diag_of_c0_sections`,
  `PaperLib.RKHS.isC0Kernel_iff_bddAbove_diag_and_c0_sections`,
  `PaperLib.RKHS.separableSpace_of_isC0Kernel`,
  `PaperLib.RKHS.stronglyMeasurable_scalarFeatureMap_of_isC0Kernel`,
  `PaperLib.RKHS.memLp_scalarFeatureMap_of_isC0Kernel`,
  `PaperLib.RKHS.memLp_two_scalarFeatureMap_of_isC0Kernel`,
  `PaperLib.RKHS.integrable_scalarFeatureMap_of_isC0Kernel`
- `PaperLib.RKHS.IsC0Universal`, `PaperLib.RKHS.IsC0Universal.denseRange_toL2CLM`,
  `PaperLib.RKHS.IsC0Universal.isCharacteristic`,
  `PaperLib.RKHS.isC0Universal_of_forall_prob_denseRange_toL2CLM`,
  `PaperLib.RKHS.isC0Universal_iff_forall_prob_denseRange_toL2CLM`
- `PaperLib.RKHS.gaussianKernelFun`, `PaperLib.RKHS.gaussianKernelMatrix`,
  `PaperLib.RKHS.posSemidef_gaussianKernelMatrix`, `PaperLib.RKHS.GaussianRKHS`,
  `PaperLib.RKHS.scalarKernel_gaussianRKHS`, `PaperLib.RKHS.gaussianFockEquiv`,
  `PaperLib.RKHS.gaussianFockEquiv_eq_iff`,
  `PaperLib.RKHS.mem_gaussianRKHS_pow_mul_exp_neg_sq`,
  `PaperLib.RKHS.linearIndependent_scalarFeatureMap_gaussianRKHS`,
  `PaperLib.RKHS.not_finiteDimensional_gaussianRKHS`, `PaperLib.RKHS.isC0Kernel_gaussianRKHS`,
  `PaperLib.RKHS.denseRange_toL2CLM_gaussianRKHS`, `PaperLib.RKHS.isC0Universal_gaussianRKHS`,
  `PaperLib.RKHS.isCharacteristic_gaussianRKHS`

## References

* A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Springer, 2004, https://doi.org/10.1007/978-1-4419-9096-9.
* V. I. Paulsen and M. Raghupathi, *An Introduction to the Theory of Reproducing Kernel Hilbert
  Spaces*, Cambridge University Press, 2016, https://doi.org/10.1017/cbo9781316219232.
* B. K. Sriperumbudur, A. Gretton, K. Fukumizu, B. Schölkopf, and G. R. G. Lanckriet, *Hilbert
  space embeddings and metrics on probability measures*, Journal of Machine Learning Research 11
  (2010), 1517–1561, https://doi.org/10.5555/1756006.1859901.
* B. K. Sriperumbudur, K. Fukumizu, and G. R. G. Lanckriet, *Universality, Characteristic Kernels
  and RKHS Embedding of Measures*, Journal of Machine Learning Research (2011),
  https://doi.org/10.5555/1953048.2021077.
-/

public section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Submodule TopologicalSpace
open scoped CompactlySupported ENNReal InnerProductSpace lp Topology ZeroAtInfty

namespace PaperLib.RKHS

open _root_.RKHS

/-! ### 1. $C_0(E)$-embedding, Banach–Steinhaus feature bound, and section criterion -/

section C0Defs

variable {ℋ E : Type*} [TopologicalSpace E] [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
  [_root_.RKHS ℝ ℋ E ℝ]

variable (ℋ) in
/-- A real scalar RKHS $\mathscr{H}$ over a topological space $E$ is a **$C_0$-kernel RKHS** if
every function $f \in \mathscr{H}$ is continuous on $E$ and vanishes at infinity along
`Filter.cocompact E`. -/
def IsC0Kernel : Prop :=
  ∀ f : ℋ, Continuous f ∧ Tendsto f (cocompact E) (𝓝 0)

variable (ℋ) in
/-- Definitional formula for `PaperLib.RKHS.IsC0Kernel`. -/
theorem isC0Kernel_def :
    IsC0Kernel ℋ = (∀ f : ℋ, Continuous f ∧ Tendsto f (cocompact E) (𝓝 0)) := by
  rfl

@[grind =]
theorem isC0Kernel_iff :
    IsC0Kernel ℋ ↔ ∀ f : ℋ, Continuous f ∧ Tendsto f (cocompact E) (𝓝 0) := by
  rfl

/-- Every function in a $C_0$-kernel RKHS is continuous on $E$. -/
theorem IsC0Kernel.continuous (hC0 : IsC0Kernel ℋ) (f : ℋ) : Continuous f :=
  (hC0 f).1

/-- Every function in a $C_0$-kernel RKHS vanishes at infinity along `Filter.cocompact E`. -/
theorem IsC0Kernel.tendsto_cocompact (hC0 : IsC0Kernel ℋ) (f : ℋ) :
    Tendsto f (cocompact E) (𝓝 0) :=
  (hC0 f).2

/-- Bundled element of $C_0(E, \mathbb{R})$ associated with $f \in \mathscr{H}$ under
`PaperLib.RKHS.IsC0Kernel ℋ`. -/
noncomputable def toC0Map (hC0 : IsC0Kernel ℋ) (f : ℋ) : ZeroAtInftyContinuousMap E ℝ where
  toFun := f
  continuous_toFun := hC0.continuous f
  zero_at_infty' := hC0.tendsto_cocompact f

/-- Definitional formula for `PaperLib.RKHS.toC0Map`. -/
theorem toC0Map_def (hC0 : IsC0Kernel ℋ) (f : ℋ) :
    toC0Map hC0 f = ⟨⟨f, hC0.continuous f⟩, hC0.tendsto_cocompact f⟩ := by
  rfl

@[simp, grind =]
theorem toC0Map_apply (hC0 : IsC0Kernel ℋ) (f : ℋ) (x : E) :
    toC0Map hC0 f x = f x := by
  rfl

/-- Underlying function of `PaperLib.RKHS.toC0Map`. -/
theorem coe_toC0Map (hC0 : IsC0Kernel ℋ) (f : ℋ) :
    ⇑(toC0Map hC0 f) = f := by
  rfl

/-- `PaperLib.RKHS.toC0Map` is injective. -/
theorem toC0Map_injective (hC0 : IsC0Kernel ℋ) :
    Function.Injective (toC0Map hC0) := fun _ _ hfg ↦
  _root_.RKHS.ext fun x ↦ congr($hfg x)

end C0Defs

section C0BanachSteinhaus

variable {ℋ E : Type*} [TopologicalSpace E] [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
  [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]

/-- **Banach–Steinhaus uniform feature-map bound.** If $\mathscr{H}$ is a $C_0$-kernel RKHS on $E$,
there exists $C \ge 0$ such that $\|\varphi(x)\|_{\mathscr{H}} \le C$ for every $x \in E$. -/
theorem exists_norm_scalarFeatureMap_le_of_isC0Kernel (hC0 : IsC0Kernel ℋ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖scalarFeatureMap ℋ x‖ ≤ C := by
  have hpt : ∀ f : ℋ, ∃ M : ℝ, ∀ x : E, ‖_root_.RKHS.eval ℋ x f‖ ≤ M := fun f ↦
    ⟨‖toC0Map hC0 f‖, fun x ↦ by
      simpa only [_root_.RKHS.eval_apply, ← toC0Map_apply hC0 f x] using
        ZeroAtInftyContinuousMap.norm_coe_le_norm (toC0Map hC0 f) x⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  refine ⟨max C' 0, le_max_right _ _, fun x ↦ ?_⟩
  calc ‖scalarFeatureMap ℋ x‖
      = ‖_root_.RKHS.kerFun ℋ x 1‖ := by rw [scalarFeatureMap_def]
    _ ≤ ‖_root_.RKHS.kerFun ℋ x‖ * ‖(1 : ℝ)‖ := (_root_.RKHS.kerFun ℋ x).le_opNorm 1
    _ = ‖_root_.RKHS.eval ℋ x‖ := by
        rw [norm_one, mul_one, _root_.RKHS.kerFun_eq_adjoint_eval]
        exact ContinuousLinearMap.adjoint.norm_map (_root_.RKHS.eval ℋ x)
    _ ≤ max C' 0 := (hC' x).trans (le_max_left _ _)

/-- The canonical continuous linear inclusion $j : \mathscr{H} \to C_0(E, \mathbb{R})$ of a
$C_0$-kernel RKHS into $C_0(E, \mathbb{R})$. -/
noncomputable def toC0CLM (hC0 : IsC0Kernel ℋ) :
    ℋ →L[ℝ] ZeroAtInftyContinuousMap E ℝ :=
  let hspec := (exists_norm_scalarFeatureMap_le_of_isC0Kernel hC0).choose_spec
  LinearMap.mkContinuous
    { toFun := toC0Map hC0
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }
    (exists_norm_scalarFeatureMap_le_of_isC0Kernel hC0).choose fun f ↦
      (ZeroAtInftyContinuousMap.norm_le (mul_nonneg hspec.1 (norm_nonneg f))).2 fun x ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, toC0Map_apply, Real.norm_eq_abs]
        exact (abs_apply_le_norm_mul_norm_scalarFeatureMap f x).trans
          ((mul_le_mul_of_nonneg_left (hspec.2 x) (norm_nonneg f)).trans_eq (mul_comm _ _))

@[simp, grind =]
theorem toC0CLM_apply (hC0 : IsC0Kernel ℋ) (f : ℋ) :
    toC0CLM hC0 f = toC0Map hC0 f := by
  rfl

/-- `PaperLib.RKHS.toC0CLM` is injective. -/
theorem toC0CLM_injective (hC0 : IsC0Kernel ℋ) :
    Function.Injective (toC0CLM hC0) :=
  toC0Map_injective hC0

/-- Exact operator norm $\|j\| = \sup(\{0\} \cup \{\|\varphi(x)\|_{\mathscr{H}} : x \in E\})$ of
`PaperLib.RKHS.toC0CLM`. -/
theorem norm_toC0CLM (hC0 : IsC0Kernel ℋ) :
    ‖toC0CLM hC0‖ = sSup ({0} ∪ Set.range fun x : E ↦ ‖scalarFeatureMap ℋ x‖) := by
  set S : Set ℝ := {0} ∪ Set.range fun x : E ↦ ‖scalarFeatureMap ℋ x‖
  have hne : S.Nonempty := ⟨0, Set.mem_union_left _ rfl⟩
  obtain ⟨C, hC0_nn, hC⟩ := exists_norm_scalarFeatureMap_le_of_isC0Kernel hC0
  have hbdd : BddAbove S := ⟨C, by rintro r (rfl | ⟨x, rfl⟩); exacts [hC0_nn, hC x]⟩
  have hR0 : 0 ≤ sSup S := le_csSup hbdd (Set.mem_union_left _ rfl)
  refine le_antisymm ?_ (csSup_le hne ?_)
  · refine (toC0CLM hC0).opNorm_le_bound hR0 fun f ↦
      (ZeroAtInftyContinuousMap.norm_le (mul_nonneg hR0 (norm_nonneg f))).2 fun x ↦ ?_
    rw [toC0CLM_apply, toC0Map_apply, Real.norm_eq_abs]
    have hx : ‖scalarFeatureMap ℋ x‖ ≤ sSup S := le_csSup hbdd (Set.mem_union_right _ ⟨x, rfl⟩)
    exact (abs_apply_le_norm_mul_norm_scalarFeatureMap f x).trans
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg f)).trans_eq (mul_comm _ _))
  · rintro r (rfl | ⟨x, rfl⟩)
    · exact (toC0CLM hC0).opNorm_nonneg
    · dsimp only
      by_cases hφx : scalarFeatureMap ℋ x = 0
      · rw [hφx, norm_zero]
        exact (toC0CLM hC0).opNorm_nonneg
      · have hpos : 0 < ‖scalarFeatureMap ℋ x‖ := norm_pos_iff.mpr hφx
        set u : ℋ := ‖scalarFeatureMap ℋ x‖⁻¹ • scalarFeatureMap ℋ x
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        have hux : ‖toC0CLM hC0 u x‖ = ‖scalarFeatureMap ℋ x‖ := by
          rw [toC0CLM_apply, toC0Map_apply]
          change ‖(‖scalarFeatureMap ℋ x‖⁻¹ • scalarFeatureMap ℋ x) x‖ = ‖scalarFeatureMap ℋ x‖
          rw [_root_.RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, scalarFeatureMap_apply,
            ← norm_scalarFeatureMap_sq,
            sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, Real.norm_eq_abs, abs_of_pos hpos]
        calc ‖scalarFeatureMap ℋ x‖
            = ‖toC0CLM hC0 u x‖ := hux.symm
          _ ≤ ‖toC0CLM hC0 u‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm _ x
          _ ≤ ‖toC0CLM hC0‖ * ‖u‖ := (toC0CLM hC0).le_opNorm u
          _ = ‖toC0CLM hC0‖ := by rw [hu_norm, mul_one]

/-- **Carmeli–De Vito–Toigo–Umanità $C_0$-kernel criterion.** If the diagonal of the scalar kernel
is bounded above on $E$ and every section $y \mapsto k(x, y)$ belongs to $C_0(E, \mathbb{R})$, then
$\mathscr{H}$ is a $C_0$-kernel RKHS. -/
theorem isC0Kernel_of_bdd_diag_of_c0_sections {M : ℝ}
    (hbdd : ∀ x : E, scalarKernel ℋ x x ≤ M)
    (hc : ∀ x : E, Continuous (scalarKernel ℋ x))
    (h0 : ∀ x : E, Tendsto (scalarKernel ℋ x) (cocompact E) (𝓝 0)) :
    IsC0Kernel ℋ := by
  have hker_le : ∀ x : E, ‖_root_.RKHS.kerFun ℋ x‖ ≤ Real.sqrt (max M 0) := fun x ↦ by
    refine (_root_.RKHS.kerFun ℋ x).opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_
    have hv : _root_.RKHS.kerFun ℋ x v = v • scalarFeatureMap ℋ x := by
      rw [scalarFeatureMap_def, ← map_smul, smul_eq_mul, mul_one]
    rw [hv, norm_smul, mul_comm, norm_scalarFeatureMap]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt ((hbdd x).trans (le_max_left M 0))) (norm_nonneg v)
  have hspan : ∀ g ∈ Submodule.span ℝ (Set.range (scalarFeatureMap ℋ)),
      Continuous g ∧ Tendsto g (cocompact E) (𝓝 0) := fun g hg ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨x, rfl⟩
      have heq : (scalarFeatureMap ℋ x : E → ℝ) = scalarKernel ℋ x := by
        ext y; rw [scalarFeatureMap_apply, scalarKernel_comm]
      rw [heq]
      exact ⟨hc x, h0 x⟩
    · rw [_root_.RKHS.coe_zero]
      exact ⟨continuous_const, tendsto_const_nhds⟩
    · intro u v _ _ hu hv
      rw [_root_.RKHS.coe_add]
      exact ⟨hu.1.add hv.1, by simpa only [Pi.add_def, add_zero] using hu.2.add hv.2⟩
    · intro c u _ hu
      rw [_root_.RKHS.coe_smul]
      exact ⟨continuous_const.smul hu.1,
        by simpa only [Pi.smul_def, smul_eq_mul, mul_zero] using hu.2.const_smul c⟩
  intro f
  have hf_cl : f ∈ closure (Submodule.span ℝ (Set.range (scalarFeatureMap ℋ)) : Set ℋ) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_span_scalarFeatureMap]; trivial
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hf_cl
  have hunif : TendstoUniformly (fun n ↦ ⇑(u n)) (⇑f) atTop :=
    _root_.RKHS.tendstoUniformly_of_norm_kerFun_le hker_le hu_lim
  refine ⟨hunif.continuous (Eventually.of_forall fun n ↦ (hspan (u n) (hu_mem n)).1).frequently, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε)).exists
  filter_upwards [Metric.tendsto_nhds.mp (hspan (u N) (hu_mem N)).2 (ε / 2) (half_pos hε)]
    with y hy
  calc dist (f y) 0 ≤ dist (f y) (u N y) + dist (u N y) 0 := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hN y) hy
    _ = ε := add_halves ε

/-- Necessary and sufficient characterization of `PaperLib.RKHS.IsC0Kernel` in terms of boundedness
of the kernel diagonal and $C_0(E)$-membership of kernel sections. -/
theorem isC0Kernel_iff_bddAbove_diag_and_c0_sections :
    IsC0Kernel ℋ ↔
      BddAbove (Set.range fun x : E ↦ scalarKernel ℋ x x) ∧
        ∀ x : E,
          Continuous (scalarKernel ℋ x) ∧ Tendsto (scalarKernel ℋ x) (cocompact E) (𝓝 0) := by
  refine ⟨fun hC0 ↦ ?_, fun ⟨⟨M, hM⟩, hsec⟩ ↦
    isC0Kernel_of_bdd_diag_of_c0_sections (fun x ↦ hM ⟨x, rfl⟩) (fun x ↦ (hsec x).1)
      (fun x ↦ (hsec x).2)⟩
  obtain ⟨C, _, hC⟩ := exists_norm_scalarFeatureMap_le_of_isC0Kernel hC0
  refine ⟨⟨C ^ 2, ?_⟩, fun x ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    dsimp only
    rw [← norm_scalarFeatureMap_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  · have heq : scalarKernel ℋ x = (scalarFeatureMap ℋ x : E → ℝ) := by
      ext y; rw [scalarFeatureMap_apply, scalarKernel_comm]
    rw [heq]
    exact hC0 (scalarFeatureMap ℋ x)

/-- **Automatic separability of $C_0$-kernel RKHSs over separable spaces.** If $E$ is a separable
topological space and $\mathscr{H}$ is a $C_0$-kernel RKHS over $E$, then $\mathscr{H}$ is
separable. -/
theorem separableSpace_of_isC0Kernel [TopologicalSpace.SeparableSpace E]
    (hC0 : IsC0Kernel ℋ) : TopologicalSpace.SeparableSpace ℋ := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  let W : Submodule ℝ ℋ := Submodule.span ℝ (scalarFeatureMap ℋ '' D)
  have hW_sep : IsSeparable (W : Set ℋ) := (hD_cnt.image (scalarFeatureMap ℋ)).isSeparable.span
  have hW_orth : Wᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hfd : D ⊆ {x : E | f x = 0} := fun d hd ↦ by
      change f d = 0
      rw [← inner_scalarFeatureMap_left]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_image_of_mem (scalarFeatureMap ℋ) hd)) hf
    have hf_all : ∀ x : E, f x = 0 := fun x ↦
      closure_minimal hfd (isClosed_eq (hC0.continuous f) continuous_const) (hD_dense x)
    ext x
    simpa using hf_all x
  have hcl_univ : closure (W : Set ℋ) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, Submodule.topologicalClosure_eq_top_iff.mpr hW_orth,
      Submodule.top_coe]
  exact isSeparable_univ_iff.mp (hcl_univ ▸ hW_sep.closure)

/-- When $\mathscr{H}$ is separable and open sets in $E$ are measurable,
`PaperLib.RKHS.scalarFeatureMap ℋ` is strongly measurable under
`PaperLib.RKHS.IsC0Kernel ℋ`. -/
theorem stronglyMeasurable_scalarFeatureMap_of_isC0Kernel [MeasurableSpace E]
    [OpensMeasurableSpace E]
    [TopologicalSpace.SeparableSpace ℋ] (hC0 : IsC0Kernel ℋ) :
    StronglyMeasurable (scalarFeatureMap ℋ) := by
  rw [stronglyMeasurable_scalarFeatureMap_iff]
  intro x
  have heq : scalarKernel ℋ x = (scalarFeatureMap ℋ x : E → ℝ) := by
    ext y; rw [scalarFeatureMap_apply, scalarKernel_comm]
  rw [heq]
  exact (hC0.continuous (scalarFeatureMap ℋ x)).measurable

/-- Under `PaperLib.RKHS.IsC0Kernel ℋ`, `[OpensMeasurableSpace E]`, and `[SeparableSpace ℋ]`,
the canonical feature map belongs to $L^p(\mu; \mathscr{H})$ for every finite measure $\mu$ on $E$
and every $p \in [0, \infty]$. -/
theorem memLp_scalarFeatureMap_of_isC0Kernel [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace.SeparableSpace ℋ] (hC0 : IsC0Kernel ℋ) (μ : Measure E)
    [IsFiniteMeasure μ] (p : ℝ≥0∞) :
    MemLp (scalarFeatureMap ℋ) p μ := by
  obtain ⟨C, _, hC⟩ := exists_norm_scalarFeatureMap_le_of_isC0Kernel hC0
  exact MemLp.of_bound
    (stronglyMeasurable_scalarFeatureMap_of_isC0Kernel hC0).aestronglyMeasurable C
    (Eventually.of_forall hC)

/-- Square-integrability $\varphi \in L^2(\mu; \mathscr{H})$ of
`PaperLib.RKHS.scalarFeatureMap ℋ` against any finite measure $\mu$ for a separable $C_0$-kernel
RKHS. -/
theorem memLp_two_scalarFeatureMap_of_isC0Kernel [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace.SeparableSpace ℋ] (hC0 : IsC0Kernel ℋ) (μ : Measure E)
    [IsFiniteMeasure μ] :
    MemLp (scalarFeatureMap ℋ) 2 μ :=
  memLp_scalarFeatureMap_of_isC0Kernel hC0 μ 2

/-- Bochner integrability of `PaperLib.RKHS.scalarFeatureMap ℋ` against any finite measure $\mu$
for a separable $C_0$-kernel RKHS. -/
theorem integrable_scalarFeatureMap_of_isC0Kernel [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace.SeparableSpace ℋ] (hC0 : IsC0Kernel ℋ) (μ : Measure E)
    [IsFiniteMeasure μ] :
    Integrable (scalarFeatureMap ℋ) μ :=
  (memLp_one_iff_integrable).mp (memLp_scalarFeatureMap_of_isC0Kernel hC0 μ 1)

end C0BanachSteinhaus

/-! ### 2. $C_0$-universality, universal $L^2(\rho)$-density, and characteristicness -/

section C0UniversalityDefs

variable {ℋ E : Type*} [TopologicalSpace E] [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
  [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]

variable (ℋ) in
/-- A real scalar RKHS $\mathscr{H}$ over $E$ is **$C_0$-universal** if $\mathscr{H}$ embeds into
$C_0(E, \mathbb{R})$ (`PaperLib.RKHS.IsC0Kernel ℋ`) and `PaperLib.RKHS.toC0CLM` has dense range in
$C_0(E, \mathbb{R})$ with respect to the supremum norm. -/
def IsC0Universal : Prop :=
  ∃ hC0 : IsC0Kernel ℋ, DenseRange (toC0CLM hC0)

variable (ℋ) in
/-- Definitional formula for `PaperLib.RKHS.IsC0Universal`. -/
theorem isC0Universal_def :
    IsC0Universal ℋ = ∃ hC0 : IsC0Kernel ℋ, DenseRange (toC0CLM hC0) := by
  rfl

@[grind =]
theorem isC0Universal_iff :
    IsC0Universal ℋ ↔ ∃ hC0 : IsC0Kernel ℋ, DenseRange (toC0CLM hC0) := by
  rfl

/-- Every $C_0$-universal RKHS is a $C_0$-kernel RKHS. -/
theorem IsC0Universal.isC0Kernel (hU : IsC0Universal ℋ) : IsC0Kernel ℋ :=
  hU.1

/-- For a $C_0$-universal RKHS, `PaperLib.RKHS.toC0CLM` has dense range in
$C_0(E, \mathbb{R})$. -/
theorem IsC0Universal.denseRange_toC0CLM (hU : IsC0Universal ℋ) :
    DenseRange (toC0CLM hU.isC0Kernel) :=
  hU.2

end C0UniversalityDefs

section C0MeasureHelpers

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma integrable_c0 (μ : Measure E) [IsFiniteMeasure μ] (g : C₀(E, ℝ)) :
    Integrable g μ :=
  Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun x ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm g x)

private lemma memLp_two_c0 (μ : Measure E) [IsFiniteMeasure μ] (g : C₀(E, ℝ)) :
    MemLp g 2 μ :=
  MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun x ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm g x)

private noncomputable def integralC0CLM (μ : Measure E) [IsFiniteMeasure μ] :
    C₀(E, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x, g x ∂μ
      map_add' := fun f g ↦ integral_add (integrable_c0 μ f) (integrable_c0 μ g)
      map_smul' := fun c f ↦ by simp only [RingHom.id_apply]; exact integral_smul c f }
    (μ.real Set.univ) fun g ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_comm (μ.real Set.univ)] using
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦
          ZeroAtInftyContinuousMap.norm_coe_le_norm g x)

end C0MeasureHelpers

section C0CcDense

variable {E : Type*} [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]

/-- On a locally compact Hausdorff space $E$, compactly supported continuous functions are dense in
$C_0(E, \mathbb{R})$ in the supremum norm. -/
private lemma denseRange_ccToC0 :
    DenseRange (fun φ : C_c(E, ℝ) ↦ (φ : C₀(E, ℝ))) := by
  rw [Metric.denseRange_iff]
  intro g ε hε
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp <|
    (ZeroAtInftyContinuousMapClass.zero_at_infty g) (Metric.ball_mem_nhds 0 (half_pos hε))
  obtain ⟨χ, hχ_one, -, hχ_supp, hχ_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hK_comp isClosed_empty (Set.disjoint_empty K)
  let φ : C_c(E, ℝ) := g.toContinuousMap • ⟨χ, hχ_supp⟩
  refine ⟨φ, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).2 fun x ↦ ?_)
    (half_lt_self hε)
  change ‖g x * χ x - g x‖ ≤ ε / 2
  by_cases hx : x ∈ K
  · rw [hχ_one hx, Pi.one_apply, mul_one, sub_self, norm_zero]
    exact (half_pos hε).le
  · have hg_lt : ‖g x‖ < ε / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hK_sub hx
    have h1 : |χ x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_Icc x).1], by linarith [(hχ_Icc x).2]⟩
    calc ‖g x * χ x - g x‖ = |χ x - 1| * ‖g x‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]; ring_nf
      _ ≤ 1 * (ε / 2) := mul_le_mul h1 hg_lt.le (norm_nonneg _) zero_le_one
      _ = ε / 2 := one_mul _

end C0CcDense

section C0UniversalityLCH

variable {ℋ E : Type*} [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [_root_.RKHS ℝ ℋ E ℝ]

/-- **Forward universality-to-$L^2$ theorem.** On a second-countable locally compact Hausdorff
space $E$, if $\mathscr{H}$ is $C_0(E)$-universal, then for every finite Borel measure $\rho$ on
$E$, the canonical $L^2$-inclusion $i_\rho : \mathscr{H} \to L^2(\rho)$ has dense range. -/
theorem IsC0Universal.denseRange_toL2CLM [TopologicalSpace.SeparableSpace ℋ]
    (hU : IsC0Universal ℋ) (ρ : Measure E) [IsFiniteMeasure ρ] :
    DenseRange (toL2CLM (memLp_two_scalarFeatureMap_of_isC0Kernel hU.isC0Kernel ρ)) := by
  let hφ := memLp_two_scalarFeatureMap_of_isC0Kernel hU.isC0Kernel ρ
  let toBCFCLM : C₀(E, ℝ) →L[ℝ] BoundedContinuousFunction E ℝ :=
    { toFun := ZeroAtInftyContinuousMap.toBCF
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl
      cont := ZeroAtInftyContinuousMap.isometry_toBCF.continuous }
  let J : C₀(E, ℝ) →L[ℝ] Lp ℝ 2 ρ := (BoundedContinuousFunction.toLp 2 ρ ℝ).comp toBCFCLM
  have hJ_ae : ∀ g : C₀(E, ℝ), J g =ᵐ[ρ] g := fun g ↦
    BoundedContinuousFunction.coeFn_toLp 2 ρ ℝ g.toBCF
  have hcomp : toL2CLM hφ = J.comp (toC0CLM hU.isC0Kernel) := by
    ext1 f; rw [Lp.ext_iff]
    exact (coeFn_toL2CLM hφ f).trans (hJ_ae (toC0CLM hU.isC0Kernel f)).symm
  have hJ_dense : DenseRange J := by
    rw [Metric.denseRange_iff]
    intro k ε hε
    obtain ⟨g, hg_supp, hg_err, hg_cont, hg_mem⟩ :=
      (Lp.memLp k).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
        (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    let g₀ : C₀(E, ℝ) := ⟨⟨g, hg_cont⟩, hg_supp.is_zero_at_infty⟩
    have hJg₀ : J g₀ = hg_mem.toLp g := Lp.ext_iff.mpr ((hJ_ae g₀).trans hg_mem.coeFn_toLp.symm)
    refine ⟨g₀, ?_⟩
    rw [hJg₀, ← Lp.toLp_coeFn k (Lp.memLp k), Lp.dist_edist, Lp.edist_toLp_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_err).trans_lt
      ((ENNReal.toReal_ofReal (half_pos hε).le).trans_lt (half_lt_self hε))
  rw [hcomp]
  exact hJ_dense.comp hU.denseRange_toC0CLM J.continuous

/-- **$C_0$-universal RKHSs are characteristic.** On a second-countable locally compact Hausdorff
space $E$ with its Borel $\sigma$-algebra, every $C_0(E)$-universal RKHS is characteristic. -/
theorem IsC0Universal.isCharacteristic (hU : IsC0Universal ℋ) :
    IsCharacteristic ℋ := by
  have : TopologicalSpace.SeparableSpace ℋ := separableSpace_of_isC0Kernel hU.isC0Kernel
  rw [isCharacteristic_iff]
  intro μ ν _ _ _ _ hme
  have hφμ := integrable_scalarFeatureMap_of_isC0Kernel hU.isC0Kernel μ
  have hφν := integrable_scalarFeatureMap_of_isC0Kernel hU.isC0Kernel ν
  let L : C₀(E, ℝ) →L[ℝ] ℝ := integralC0CLM μ - integralC0CLM ν
  have hL_range : ∀ f : ℋ, L (toC0CLM hU.isC0Kernel f) = 0 := fun f ↦ by
    change ∫ x, f x ∂μ - ∫ x, f x ∂ν = 0
    rw [← inner_kernelMeanEmbedding hφμ f, ← inner_kernelMeanEmbedding hφν f, hme, sub_self]
  have hL_zero : ∀ g : C₀(E, ℝ), L g = 0 := fun g ↦
    closure_minimal (by rintro _ ⟨f, rfl⟩; exact hL_range f)
      (isClosed_eq L.continuous continuous_const) (hU.denseRange_toC0CLM g)
  exact Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦
    sub_eq_zero.mp (hL_zero (φ : C₀(E, ℝ)))

/-- Representation of a continuous linear functional $\Lambda \in C_0(E, \mathbb{R})^*$ as the
difference of integrals against two finite Borel measures on $E$. -/
private lemma exists_finite_measures_c0_dual (Λ : StrongDual ℝ C₀(E, ℝ)) :
    ∃ (μp μm : Measure E), IsFiniteMeasure μp ∧ IsFiniteMeasure μm ∧
      ∀ g : C₀(E, ℝ), Λ g = ∫ x, g x ∂μp - ∫ x, g x ∂μm := by
  let Λ₀ : C_c(E, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ Λ (φ : C₀(E, ℝ))
      map_add' := fun φ ψ ↦ by
        rw [show ((φ + ψ : C_c(E, ℝ)) : C₀(E, ℝ)) = (φ : C₀(E, ℝ)) + (ψ : C₀(E, ℝ)) by ext; rfl,
          map_add]
      map_smul' := fun c φ ↦ by
        rw [show ((c • φ : C_c(E, ℝ)) : C₀(E, ℝ)) = c • (φ : C₀(E, ℝ)) by ext; rfl, map_smul,
          RingHom.id_apply] }
  have hΛ₀_bdd : ∀ φ : C_c(E, ℝ), BddAbove (Λ₀ '' Set.Icc 0 φ) := fun φ ↦ by
    refine ⟨‖Λ‖ * ‖(φ : C₀(E, ℝ))‖, ?_⟩
    rintro _ ⟨ψ, ⟨hψ0, hψφ⟩, rfl⟩
    have hle : ‖(ψ : C₀(E, ℝ))‖ ≤ ‖(φ : C₀(E, ℝ))‖ :=
      (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun x ↦ by
        change ‖ψ x‖ ≤ ‖(φ : C₀(E, ℝ))‖
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 x)]
        exact (hψφ x).trans ((le_abs_self (φ x)).trans
          (ZeroAtInftyContinuousMap.norm_coe_le_norm (φ : C₀(E, ℝ)) x))
    exact (le_abs_self _).trans ((Λ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hle (norm_nonneg Λ)))
  let Ppos := TauCeti.RealRMK.posPart Λ₀ hΛ₀_bdd
  let Pneg := TauCeti.RealRMK.negPart Λ₀ hΛ₀_bdd
  let μp : Measure E := _root_.RealRMK.rieszMeasure Ppos
  let μm : Measure E := _root_.RealRMK.rieszMeasure Pneg
  have hriesz_le : ∀ (P : C_c(E, ℝ) →ₚ[ℝ] ℝ),
      (∀ χ : C_c(E, ℝ), (∀ x, 0 ≤ χ x) → (∀ x, χ x ≤ 1) → P χ ≤ ‖Λ‖) →
      _root_.RealRMK.rieszMeasure P Set.univ ≤ ENNReal.ofReal ‖Λ‖ := by
    intro P hP
    rw [isOpen_univ.measurableSet.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K _ ↦ iSup_le fun hK ↦ ?_
    obtain ⟨χ, hχ_one, -, hχ_supp, hχ_Icc⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
    let φ : C_c(E, ℝ) := ⟨χ, hχ_supp⟩
    exact (_root_.RealRMK.rieszMeasure_le_of_eq_one P (fun x ↦ (hχ_Icc x).1) hK
      (fun x hx ↦ hχ_one hx)).trans
      (ENNReal.ofReal_le_ofReal (hP φ (fun x ↦ (hχ_Icc x).1) (fun x ↦ (hχ_Icc x).2)))
  have h01 : ∀ ψ : C_c(E, ℝ), (∀ x, 0 ≤ ψ x) → (∀ x, ψ x ≤ 1) → ‖(ψ : C₀(E, ℝ))‖ ≤ 1 :=
    fun ψ h0 h1 ↦ (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun x ↦ by
      change ‖ψ x‖ ≤ 1; rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x
  have hfin_p : IsFiniteMeasure μp := ⟨(hriesz_le Ppos fun χ h0 h1 ↦
    TauCeti.RealRMK.posPart_apply_le hΛ₀_bdd h0 fun ψ hψ0 hψχ ↦
      (le_abs_self _).trans ((Λ.le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg Λ)
          (h01 ψ hψ0 fun x ↦ (hψχ x).trans (h1 x))))).trans_lt ENNReal.ofReal_lt_top⟩
  have hfin_m : IsFiniteMeasure μm := ⟨(hriesz_le Pneg fun χ h0 h1 ↦
    TauCeti.RealRMK.negPart_apply_le hΛ₀_bdd h0 fun ψ hψ0 hψχ ↦
      (neg_le_abs _).trans ((Λ.le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg Λ)
          (h01 ψ hψ0 fun x ↦ (hψχ x).trans (h1 x))))).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨μp, μm, hfin_p, hfin_m, fun g ↦ ?_⟩
  let R : C₀(E, ℝ) →L[ℝ] ℝ := integralC0CLM μp - integralC0CLM μm
  exact closure_minimal
    (by rintro _ ⟨φ, rfl⟩; exact
      (TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
        hΛ₀_bdd φ).symm)
    (isClosed_eq Λ.continuous R.continuous) (denseRange_ccToC0 g)

/-- **Converse $L^2$-to-universality theorem.** On a second-countable locally compact Hausdorff
space $E$, if $\mathscr{H}$ is a separable $C_0$-kernel RKHS whose $L^2$-inclusion $i_\rho$ has
dense range in $L^2(\rho)$ for every Borel probability measure $\rho$ on $E$, then $\mathscr{H}$ is
$C_0(E)$-universal. -/
theorem isC0Universal_of_forall_prob_denseRange_toL2CLM [TopologicalSpace.SeparableSpace ℋ]
    (hC0 : IsC0Kernel ℋ)
    (hd : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ],
      DenseRange (toL2CLM (memLp_two_scalarFeatureMap_of_isC0Kernel hC0 ρ))) :
    IsC0Universal ℋ := by
  refine ⟨hC0, ?_⟩
  by_contra hnot_dense
  let W : Submodule ℝ C₀(E, ℝ) :=
    (LinearMap.range (toC0CLM hC0).toLinearMap).topologicalClosure
  have hW_ne_top : W ≠ ⊤ := fun htop ↦ hnot_dense <| by
    change Dense (Set.range (toC0CLM hC0).toLinearMap)
    rw [dense_iff_closure_eq, ← LinearMap.coe_range, ← Submodule.topologicalClosure_coe]
    exact congrArg SetLike.coe htop
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : C₀(E, ℝ), g₀ ∉ W := by
    by_contra! hall; exact hW_ne_top (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨Λ, u, hΛW_lt, hu_g₀⟩ :=
    _root_.geometric_hahn_banach_closed_point W.convex (Submodule.isClosed_topologicalClosure _)
      hg₀
  have hu_pos : 0 < u := by simpa only [map_zero] using hΛW_lt 0 W.zero_mem
  have hΛW : ∀ a ∈ W, Λ a = 0 := fun a ha ↦ by
    by_contra hne
    have hlt := hΛW_lt _ (W.smul_mem (u / Λ a) ha)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hne] at hlt
    exact lt_irrefl u hlt
  have hΛ_rkhs : ∀ f : ℋ, Λ (toC0CLM hC0 f) = 0 := fun f ↦
    hΛW _ (Submodule.le_topologicalClosure _ ⟨f, rfl⟩)
  have hΛ_g₀_ne : Λ g₀ ≠ 0 := (hu_pos.trans hu_g₀).ne'
  obtain ⟨μp, μm, _, _, hΛ_rep⟩ := exists_finite_measures_c0_dual Λ
  set c : ℝ≥0∞ := (μp + μm) Set.univ
  have hc_top : c ≠ ∞ := measure_ne_top (μp + μm) Set.univ
  have hc_zero : c ≠ 0 := fun hc0 ↦ by
    have hsum0 : μp + μm = 0 := Measure.measure_univ_eq_zero.mp hc0
    have hp0 : μp = 0 := le_antisymm ((Measure.le_add_right le_rfl).trans_eq hsum0)
      (Measure.zero_le μp)
    have hm0 : μm = 0 := le_antisymm ((Measure.le_add_left le_rfl).trans_eq hsum0)
      (Measure.zero_le μm)
    have hg0_eq := hΛ_rep g₀
    simp only [hp0, hm0, integral_zero_measure, sub_self] at hg0_eq
    exact hΛ_g₀_ne hg0_eq
  let μp' : Measure E := c⁻¹ • μp
  let μm' : Measure E := c⁻¹ • μm
  let ρ : Measure E := μp' + μm'
  have : IsProbabilityMeasure ρ := ⟨by
    rw [show ρ = c⁻¹ • (μp + μm) from (smul_add c⁻¹ μp μm).symm, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hc_zero hc_top⟩
  have hμp'_le : μp' ≤ ρ := Measure.le_add_right le_rfl
  have hμm'_le : μm' ≤ ρ := Measure.le_add_left le_rfl
  have : IsFiniteMeasure μp' := isFiniteMeasure_of_le ρ hμp'_le
  have : IsFiniteMeasure μm' := isFiniteMeasure_of_le ρ hμm'_le
  have hμp'_ac : μp' ≪ ρ := Measure.absolutelyContinuous_of_le hμp'_le
  have hμm'_ac : μm' ≪ ρ := Measure.absolutelyContinuous_of_le hμm'_le
  let w : E → ℝ := fun x ↦ (μp'.rnDeriv ρ x).toReal - (μm'.rnDeriv ρ x).toReal
  have hw_meas : Measurable w :=
    (μp'.measurable_rnDeriv ρ).ennreal_toReal.sub (μm'.measurable_rnDeriv ρ).ennreal_toReal
  have hw_bdd : ∀ᵐ x ∂ρ, ‖w x‖ ≤ 1 := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hμp'_le, Measure.rnDeriv_le_one_of_le hμm'_le]
      with x hxp hxm
    have hp_le : (μp'.rnDeriv ρ x).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hxp
    have hm_le : (μm'.rnDeriv ρ x).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hxm
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ENNReal.toReal_nonneg (a := μp'.rnDeriv ρ x)],
      by linarith [ENNReal.toReal_nonneg (a := μm'.rnDeriv ρ x)]⟩
  have hw_mem : MemLp w 2 ρ := MemLp.of_bound hw_meas.aestronglyMeasurable 1 hw_bdd
  have hpair : ∀ g : C₀(E, ℝ),
      ⟪(memLp_two_c0 ρ g).toLp g, hw_mem.toLp w⟫_ℝ = c.toReal⁻¹ * Λ g := fun g ↦ by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(memLp_two_c0 ρ g).toLp g x, hw_mem.toLp w x⟫_ℝ) =ᵐ[ρ]
        fun x ↦ (μp'.rnDeriv ρ x).toReal * g x - (μm'.rnDeriv ρ x).toReal * g x := by
      filter_upwards [(memLp_two_c0 ρ g).coeFn_toLp, hw_mem.coeFn_toLp] with x hxg hxw
      rw [RCLike.inner_apply, conj_trivial, hxg, hxw]
      dsimp only [w]; ring
    rw [integral_congr_ae hae,
      integral_sub ((integrable_toReal_rnDeriv_mul_iff hμp'_ac).mpr (integrable_c0 μp' g))
        ((integrable_toReal_rnDeriv_mul_iff hμm'_ac).mpr (integrable_c0 μm' g)),
      integral_toReal_rnDeriv_mul hμp'_ac, integral_toReal_rnDeriv_mul hμm'_ac]
    have hsmul_int : ∀ ν : Measure E, ∫ x, g x ∂(c⁻¹ • ν) = c.toReal⁻¹ * ∫ x, g x ∂ν := fun ν ↦ by
      rw [show c⁻¹ = ENNReal.ofReal c.toReal⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hc_zero hc_top),
            ENNReal.ofReal_toReal hc_top],
        integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ENNReal.toReal_nonneg),
        smul_eq_mul]
    rw [hsmul_int μp, hsmul_int μm, ← mul_sub, hΛ_rep g]
  let hφ := memLp_two_scalarFeatureMap_of_isC0Kernel hC0 ρ
  have hw_orth : ∀ f : ℋ, ⟪toL2CLM hφ f, hw_mem.toLp w⟫_ℝ = 0 := fun f ↦ by
    have htoLp : toL2CLM hφ f =
        (memLp_two_c0 ρ (toC0CLM hC0 f)).toLp (toC0CLM hC0 f) :=
      Lp.ext_iff.mpr ((coeFn_toL2CLM hφ f).trans
        (memLp_two_c0 ρ (toC0CLM hC0 f)).coeFn_toLp.symm)
    rw [htoLp, hpair (toC0CLM hC0 f), hΛ_rkhs f, mul_zero]
  have hw_zero : hw_mem.toLp w = 0 := inner_self_eq_zero.mp <|
    closure_minimal (by rintro _ ⟨f, rfl⟩; exact hw_orth f)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
      ((hd ρ) (hw_mem.toLp w))
  have hg₀_zero := hpair g₀
  rw [hw_zero, inner_zero_right] at hg₀_zero
  exact hΛ_g₀_ne ((mul_eq_zero.mp hg₀_zero.symm).resolve_left
    (inv_ne_zero (ENNReal.toReal_pos hc_zero hc_top).ne'))

/-- **Carmeli–Sriperumbudur equivalence for $C_0$-universality.** On a second-countable locally
compact Hausdorff space $E$, a separable $C_0$-kernel RKHS $\mathscr{H}$ is $C_0(E)$-universal if
and only if its $L^2$-inclusion $i_\rho$ has dense range in $L^2(\rho)$ for every Borel probability
measure $\rho$ on $E$. -/
theorem isC0Universal_iff_forall_prob_denseRange_toL2CLM [TopologicalSpace.SeparableSpace ℋ]
    (hC0 : IsC0Kernel ℋ) :
    IsC0Universal ℋ ↔
      ∀ (ρ : Measure E) [IsProbabilityMeasure ρ],
        DenseRange (toL2CLM (memLp_two_scalarFeatureMap_of_isC0Kernel hC0 ρ)) :=
  ⟨fun hU ρ _ ↦ hU.denseRange_toL2CLM ρ, isC0Universal_of_forall_prob_denseRange_toL2CLM hC0⟩

end C0UniversalityLCH

/-! ### 3. The concrete Gaussian RKHS on $\mathbb{R}$ -/

section GaussianReal

/-- The **real Gaussian kernel** $k_{\mathrm{Gauss}}(x, y) \coloneqq \exp(-(x - y)^2)$ on
$\mathbb{R}$. -/
noncomputable def gaussianKernelFun (x y : ℝ) : ℝ :=
  Real.exp (-(x - y) ^ 2)

/-- Definitional formula for `PaperLib.RKHS.gaussianKernelFun`. -/
theorem gaussianKernelFun_def (x y : ℝ) :
    gaussianKernelFun x y = Real.exp (-(x - y) ^ 2) := by
  rfl

@[simp]
theorem gaussianKernelFun_self (x : ℝ) : gaussianKernelFun x x = 1 := by
  simp [gaussianKernelFun]

/-- Strict positivity $k_{\mathrm{Gauss}}(x, y) > 0$ for all $x, y \in \mathbb{R}$. -/
theorem gaussianKernelFun_pos (x y : ℝ) : 0 < gaussianKernelFun x y :=
  Real.exp_pos _

/-- Symmetry $k_{\mathrm{Gauss}}(x, y) = k_{\mathrm{Gauss}}(y, x)$. -/
theorem gaussianKernelFun_comm (x y : ℝ) : gaussianKernelFun x y = gaussianKernelFun y x := by
  rw [gaussianKernelFun_def, gaussianKernelFun_def]; ring_nf

/-- Explicit $n$-th Fock coordinate
$c_n(x) \coloneqq \exp(-x^2)\,(\sqrt{2}\,x)^n / \sqrt{n!}$ of the Gaussian kernel on
$\mathbb{R}$. -/
noncomputable def gaussianFockCoord (x : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(x ^ 2)) * (Real.sqrt 2 * x) ^ n / Real.sqrt (n.factorial : ℝ)

/-- Definitional formula for `PaperLib.RKHS.gaussianFockCoord`. -/
theorem gaussianFockCoord_def (x : ℝ) (n : ℕ) :
    gaussianFockCoord x n =
      Real.exp (-(x ^ 2)) * (Real.sqrt 2 * x) ^ n / Real.sqrt (n.factorial : ℝ) := by
  rfl

private lemma gaussianFockCoord_mul (x y : ℝ) (n : ℕ) :
    gaussianFockCoord x n * gaussianFockCoord y n =
      Real.exp (-(x ^ 2) - y ^ 2) * ((2 * x * y) ^ n / (n.factorial : ℝ)) := by
  rw [gaussianFockCoord_def, gaussianFockCoord_def, div_mul_div_comm,
    ← Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _)]
  have hpow : (Real.sqrt 2 * x) ^ n * (Real.sqrt 2 * y) ^ n = (2 * x * y) ^ n := by
    rw [← mul_pow]; congr 1
    calc Real.sqrt 2 * x * (Real.sqrt 2 * y) = (Real.sqrt 2 * Real.sqrt 2) * (x * y) := by ring
      _ = 2 * x * y := by rw [Real.mul_self_sqrt zero_le_two]; ring
  have hexp : Real.exp (-(x ^ 2)) * Real.exp (-(y ^ 2)) = Real.exp (-(x ^ 2) - y ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc (Real.exp (-(x ^ 2)) * (Real.sqrt 2 * x) ^ n *
          (Real.exp (-(y ^ 2)) * (Real.sqrt 2 * y) ^ n)) / (n.factorial : ℝ)
      = ((Real.exp (-(x ^ 2)) * Real.exp (-(y ^ 2))) *
          ((Real.sqrt 2 * x) ^ n * (Real.sqrt 2 * y) ^ n)) / (n.factorial : ℝ) := by ring
    _ = Real.exp (-(x ^ 2) - y ^ 2) * ((2 * x * y) ^ n / (n.factorial : ℝ)) := by
          rw [hexp, hpow, mul_div_assoc]

private lemma summable_gaussianFockCoord_mul (x y : ℝ) :
    Summable fun n : ℕ ↦ gaussianFockCoord x n * gaussianFockCoord y n := by
  simp_rw [gaussianFockCoord_mul]
  exact (Real.summable_pow_div_factorial (2 * x * y)).mul_left _

private lemma tsum_gaussianFockCoord_mul (x y : ℝ) :
    ∑' n : ℕ, gaussianFockCoord x n * gaussianFockCoord y n = gaussianKernelFun x y := by
  simp_rw [gaussianFockCoord_mul]
  have hexp : ∑' n : ℕ, (2 * x * y) ^ n / (n.factorial : ℝ) = Real.exp (2 * x * y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun NormedSpace.exp_eq_tsum_div (2 * x * y)).symm
  rw [tsum_mul_left, hexp, ← Real.exp_add, gaussianKernelFun_def]
  congr 1; ring

private lemma memℓp_two_gaussianFockCoord (x : ℝ) : Memℓp (gaussianFockCoord x) 2 := by
  refine memℓp_gen ?_
  have hcongr : (fun n : ℕ ↦ ‖gaussianFockCoord x n‖ ^ (2 : ℝ≥0∞).toReal) =
      fun n : ℕ ↦ gaussianFockCoord x n * gaussianFockCoord x n := by
    ext n
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq, abs_mul_abs_self]
  rw [hcongr]
  exact summable_gaussianFockCoord_mul x x

/-- The explicit Fock feature vector $c(x) \in \ell^2(\mathbb{N}, \mathbb{R})$ of the Gaussian
kernel on $\mathbb{R}$. -/
noncomputable def gaussianFockVec (x : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨gaussianFockCoord x, memℓp_two_gaussianFockCoord x⟩

@[simp]
theorem gaussianFockVec_apply (x : ℝ) (n : ℕ) :
    gaussianFockVec x n = gaussianFockCoord x n := by
  rfl

/-- Inner-product identity $\langle c(x), c(y) \rangle_{\ell^2} = k_{\mathrm{Gauss}}(x, y)$. -/
theorem inner_gaussianFockVec (x y : ℝ) :
    ⟪gaussianFockVec x, gaussianFockVec y⟫_ℝ = gaussianKernelFun x y := by
  change ∑' n : ℕ, ⟪gaussianFockCoord x n, gaussianFockCoord y n⟫_ℝ = gaussianKernelFun x y
  simp_rw [RCLike.inner_apply, conj_trivial, mul_comm (gaussianFockCoord y _)]
  exact tsum_gaussianFockCoord_mul x y

/-- Every Fock feature vector $c(x)$ has unit norm in $\ell^2(\mathbb{N}, \mathbb{R})$. -/
@[simp]
theorem norm_gaussianFockVec (x : ℝ) : ‖gaussianFockVec x‖ = 1 := by
  have hsq : ‖gaussianFockVec x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_gaussianFockVec, gaussianKernelFun_self]
  nlinarith [norm_nonneg (gaussianFockVec x)]

/-- The scalar Gaussian kernel matrix on $\mathbb{R}$ is positive semidefinite. -/
theorem posSemidef_gaussianKernelFun : (Matrix.of gaussianKernelFun).PosSemidef := by
  refine ⟨?_, fun c ↦ ?_⟩
  · ext x y; simp [Matrix.conjTranspose_apply, gaussianKernelFun_comm]
  · have hsum : (c.sum fun x a ↦ c.sum fun y b ↦ a * gaussianKernelFun x y * b) =
        ‖c.sum fun x a ↦ a • gaussianFockVec x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Finsupp.sum_inner]
      refine Finsupp.sum_congr fun x _ ↦ ?_
      rw [Finsupp.inner_sum]
      refine Finsupp.sum_congr fun y _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, inner_gaussianFockVec]; ring
    simp only [star_trivial, Matrix.of_apply]; rw [hsum]; positivity

private lemma sum_gaussianKernelFun_eq_norm_sq {m : ℕ} (pts : Fin m → ℝ) (c : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, c i * c j * gaussianKernelFun (pts i) (pts j)) =
      ‖∑ i : Fin m, c i • gaussianFockVec (pts i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_gaussianFockVec]; ring

/-- Nonnegativity of finite Gaussian quadratic forms on $\mathbb{R}$. -/
theorem sum_gaussianKernelFun_nonneg {m : ℕ} (pts : Fin m → ℝ) (c : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * gaussianKernelFun (pts i) (pts j) := by
  rw [sum_gaussianKernelFun_eq_norm_sq]; positivity

private lemma eq_zero_of_sum_smul_gaussianFockVec_eq_zero {m : ℕ} {pts : Fin m → ℝ}
    (hpts : Function.Injective pts) {c : Fin m → ℝ}
    (hsum : ∑ i : Fin m, c i • gaussianFockVec (pts i) = 0) :
    c = 0 := by
  have hvan : ∀ j : Fin m, ∑ i : Fin m, (c i * Real.exp (-(pts i ^ 2))) * pts i ^ (j : ℕ) = 0 := by
    intro j
    have hj := congr(($hsum : ℕ → ℝ) j)
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      gaussianFockVec_apply, gaussianFockCoord_def, lp.coeFn_zero, Pi.zero_apply] at hj
    have hrewrite :
        (∑ i : Fin m, c i * (Real.exp (-(pts i ^ 2)) * (Real.sqrt 2 * pts i) ^ (j : ℕ) /
            Real.sqrt ((j : ℕ).factorial : ℝ))) =
          ((Real.sqrt 2) ^ (j : ℕ) / Real.sqrt ((j : ℕ).factorial : ℝ)) *
            ∑ i : Fin m, (c i * Real.exp (-(pts i ^ 2))) * pts i ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow]; ring
    rw [hrewrite] at hj
    have hfac_ne : (Real.sqrt 2) ^ (j : ℕ) / Real.sqrt ((j : ℕ).factorial : ℝ) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr zero_lt_two))
        (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    exact (mul_eq_zero.mp hj).resolve_left hfac_ne
  have hcw := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hpts hvan
  ext i
  exact (mul_eq_zero.mp (congrFun hcw i)).resolve_right (Real.exp_ne_zero _)

/-- **Strict positive definiteness of the real Gaussian kernel.** For any injective tuple of points
$x_1, \dots, x_m \in \mathbb{R}$, $\sum_{i, j} c_i c_j \exp(-(x_i - x_j)^2) = 0$ if and only if
$c = 0$. -/
theorem sum_gaussianKernelFun_eq_zero_iff {m : ℕ} {pts : Fin m → ℝ}
    (hpts : Function.Injective pts) (c : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, c i * c j * gaussianKernelFun (pts i) (pts j) = 0) ↔ c = 0 := by
  rw [sum_gaussianKernelFun_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨eq_zero_of_sum_smul_gaussianFockVec_eq_zero hpts, fun hc ↦ by simp [hc]⟩

/-- Operator-valued Gaussian kernel matrix on $\mathbb{R}$ acting on $\mathbb{R}$ by scalar
multiplication by `PaperLib.RKHS.gaussianKernelFun x y`. -/
noncomputable def gaussianKernelMatrix : Matrix ℝ ℝ (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦ gaussianKernelFun x y • ContinuousLinearMap.id ℝ ℝ

/-- Definitional formula for `PaperLib.RKHS.gaussianKernelMatrix`. -/
theorem gaussianKernelMatrix_def :
    gaussianKernelMatrix =
      Matrix.of fun x y ↦ gaussianKernelFun x y • ContinuousLinearMap.id ℝ ℝ := by
  rfl

@[simp]
theorem gaussianKernelMatrix_apply (x y : ℝ) :
    gaussianKernelMatrix x y = gaussianKernelFun x y • ContinuousLinearMap.id ℝ ℝ := by
  rfl

/-- `PaperLib.RKHS.gaussianKernelMatrix` is positive semidefinite. -/
theorem posSemidef_gaussianKernelMatrix : gaussianKernelMatrix.PosSemidef := by
  rw [_root_.RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y
    rw [Matrix.conjTranspose_apply, star_eq_adjoint, gaussianKernelMatrix_apply,
      gaussianKernelMatrix_apply, ContinuousLinearMap.adjoint.map_smulₛₗ,
      ContinuousLinearMap.adjoint_id, conj_trivial, gaussianKernelFun_comm]
  · change 0 ≤ vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪gaussianKernelMatrix x' x w, w'⟫_ℝ
    have heq : (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪gaussianKernelMatrix x' x w, w'⟫_ℝ) =
        vv.sum fun x w ↦ vv.sum fun x' w' ↦ w * gaussianKernelFun x x' * w' :=
      Finsupp.sum_congr fun x _ ↦ Finsupp.sum_congr fun x' _ ↦ by
        simp only [gaussianKernelMatrix_apply, smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul, RCLike.inner_apply, conj_trivial, gaussianKernelFun_comm x' x]
        ring
    rw [heq]
    exact posSemidef_gaussianKernelFun.2 vv

/-- The **Gaussian reproducing kernel Hilbert space** $\mathscr{H}_{\mathrm{Gauss}}$ over
$\mathbb{R}$ generated by `PaperLib.RKHS.gaussianKernelMatrix`. -/
@[expose] noncomputable def GaussianRKHS : Type :=
  @_root_.RKHS.OfKernel ℝ _ ℝ ℝ _ _ _ gaussianKernelMatrix ⟨posSemidef_gaussianKernelMatrix⟩

noncomputable instance instNormedAddCommGroupGaussianRKHS : NormedAddCommGroup GaussianRKHS := by
  let _ : Fact gaussianKernelMatrix.PosSemidef := ⟨posSemidef_gaussianKernelMatrix⟩
  exact inferInstanceAs (NormedAddCommGroup (_root_.RKHS.OfKernel gaussianKernelMatrix))

noncomputable instance instInnerProductSpaceGaussianRKHS :
    InnerProductSpace ℝ GaussianRKHS := by
  let _ : Fact gaussianKernelMatrix.PosSemidef := ⟨posSemidef_gaussianKernelMatrix⟩
  exact inferInstanceAs (InnerProductSpace ℝ (_root_.RKHS.OfKernel gaussianKernelMatrix))

noncomputable instance instCompleteSpaceGaussianRKHS : CompleteSpace GaussianRKHS := by
  let _ : Fact gaussianKernelMatrix.PosSemidef := ⟨posSemidef_gaussianKernelMatrix⟩
  exact inferInstanceAs (CompleteSpace (_root_.RKHS.OfKernel gaussianKernelMatrix))

noncomputable instance instRKHSGaussianRKHS : _root_.RKHS ℝ GaussianRKHS ℝ ℝ := by
  let _ : Fact gaussianKernelMatrix.PosSemidef := ⟨posSemidef_gaussianKernelMatrix⟩
  exact inferInstanceAs (_root_.RKHS ℝ (_root_.RKHS.OfKernel gaussianKernelMatrix) ℝ ℝ)

private lemma kernel_gaussianRKHS :
    _root_.RKHS.kernel GaussianRKHS = gaussianKernelMatrix := by
  let _ : Fact gaussianKernelMatrix.PosSemidef := ⟨posSemidef_gaussianKernelMatrix⟩
  change _root_.RKHS.kernel (𝕜 := ℝ) (_root_.RKHS.OfKernel gaussianKernelMatrix) =
    gaussianKernelMatrix
  exact _root_.RKHS.OfKernel.kernel_ofKernel

/-- The scalar reproducing kernel of `PaperLib.RKHS.GaussianRKHS` is
`PaperLib.RKHS.gaussianKernelFun`. -/
theorem scalarKernel_gaussianRKHS : scalarKernel GaussianRKHS = gaussianKernelFun := by
  ext x y
  rw [_root_.RKHS.scalarKernel_def, kernel_gaussianRKHS, gaussianKernelMatrix_apply]
  simp

/-- Pointwise evaluation of `PaperLib.RKHS.scalarKernel GaussianRKHS`. -/
theorem scalarKernel_gaussianRKHS_apply (x y : ℝ) :
    scalarKernel GaussianRKHS x y = gaussianKernelFun x y :=
  congr_fun₂ scalarKernel_gaussianRKHS x y

/-- Every feature vector $\varphi_{\mathrm{Gauss}}(x)$ in `PaperLib.RKHS.GaussianRKHS` has unit
norm. -/
theorem norm_scalarFeatureMap_gaussianRKHS (x : ℝ) : ‖scalarFeatureMap GaussianRKHS x‖ = 1 := by
  rw [norm_scalarFeatureMap, scalarKernel_gaussianRKHS_apply, gaussianKernelFun_self, Real.sqrt_one]

/-- The canonical feature map of `PaperLib.RKHS.GaussianRKHS` is continuous on $\mathbb{R}$. -/
theorem continuous_scalarFeatureMap_gaussianRKHS : Continuous (scalarFeatureMap GaussianRKHS) := by
  rw [continuous_scalarFeatureMap_iff_continuous_scalarKernel, scalarKernel_gaussianRKHS]
  change Continuous fun p : ℝ × ℝ ↦ Real.exp (-(p.1 - p.2) ^ 2)
  fun_prop

/-- Typeclass witness that `PaperLib.RKHS.GaussianRKHS` is a separable Hilbert space. -/
instance instSeparableSpaceGaussianRKHS : TopologicalSpace.SeparableSpace GaussianRKHS := by
  refine separableSpace_of_continuous_scalarKernel ?_
  rw [scalarKernel_gaussianRKHS]
  change Continuous fun p : ℝ × ℝ ↦ Real.exp (-(p.1 - p.2) ^ 2)
  fun_prop

private lemma eq_zero_of_forall_inner_gaussianFockVec_eq_zero {a : lp (fun _ : ℕ ↦ ℝ) 2}
    (ha : ∀ x : ℝ, ⟪gaussianFockVec x, a⟫_ℝ = 0) : a = 0 := by
  let b : ℕ → ℝ := fun n ↦ a n * (Real.sqrt 2) ^ n / Real.sqrt (n.factorial : ℝ)
  have hb_sum : Summable fun n : ℕ ↦ |b n| := by
    have ha2 : Summable fun n : ℕ ↦ (a n) ^ 2 := by
      simpa only [RCLike.inner_apply, conj_trivial, sq] using lp.summable_inner (𝕜 := ℝ) a a
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      ((ha2.add (Real.summable_pow_div_factorial 2)).div_const 2)
    let v : ℝ := (Real.sqrt 2) ^ n / Real.sqrt (n.factorial : ℝ)
    have hv_sq : v ^ 2 = (2 : ℝ) ^ n / (n.factorial : ℝ) := by
      dsimp only [v]
      rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt zero_le_two,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    have hb_abs : |b n| = |a n| * v := by
      dsimp only [b, v]
      rw [mul_div_assoc, abs_mul, abs_of_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))]
    rw [hb_abs, ← sq_abs (a n), ← hv_sq]
    linarith [sq_nonneg (|a n| - v)]
  have htsum_zero : ∀ x : ℝ, ∑' n : ℕ, b n * x ^ n = 0 := fun x ↦ by
    have hx := ha x
    change ∑' n : ℕ, ⟪gaussianFockCoord x n, a n⟫_ℝ = 0 at hx
    have hterm : (fun n : ℕ ↦ ⟪gaussianFockCoord x n, a n⟫_ℝ) =
        fun n : ℕ ↦ Real.exp (-(x ^ 2)) * (b n * x ^ n) := by
      ext n; simp only [RCLike.inner_apply, conj_trivial, gaussianFockCoord_def, b]
      rw [mul_pow]; ring
    rw [hterm, tsum_mul_left] at hx
    exact (mul_eq_zero.mp hx).resolve_left (Real.exp_ne_zero _)
  have hb_all : ∀ N : ℕ, b N = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      set M : ℝ := ∑' m : ℕ, |b (N + 1 + m)|
      have htail_sum : Summable fun m : ℕ ↦ |b (N + 1 + m)| :=
        (hb_sum.comp_injective (add_left_injective (N + 1))).congr fun m ↦
          congrArg (fun k ↦ |b k|) (add_comm m (N + 1))
      have hbound : ∀ k : ℕ, |b N| ≤ M * (1 / (k + 1 : ℝ)) := fun k ↦ by
        set x : ℝ := 1 / (k + 1 : ℝ)
        have hx_pos : 0 < x := by positivity
        have hx_le : x ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have hdom : ∀ m (idx : ℕ), ‖b idx * x ^ m‖ ≤ |b idx| := fun m idx ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx_pos m)]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx_pos.le hx_le)
        have hsum_x : Summable fun n : ℕ ↦ b n * x ^ n :=
          .of_norm_bounded hb_sum fun n ↦ hdom n n
        have hsplit := hsum_x.sum_add_tsum_nat_add (N + 1)
        rw [htsum_zero x, Finset.sum_range_succ,
          Finset.sum_eq_zero (fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul]),
          zero_add] at hsplit
        have htail_eq : (∑' m : ℕ, b (m + (N + 1)) * x ^ (m + (N + 1))) =
            x ^ (N + 1) * ∑' m : ℕ, b (N + 1 + m) * x ^ m := by
          rw [← tsum_mul_left]; congr 1 with m; rw [add_comm m (N + 1), pow_add]; ring
        rw [htail_eq, pow_succ] at hsplit
        have hlin : b N = -(x * ∑' m : ℕ, b (N + 1 + m) * x ^ m) := by
          have hfac : x ^ N * (b N + x * ∑' m : ℕ, b (N + 1 + m) * x ^ m) = 0 := by linarith
          linarith [(mul_eq_zero.mp hfac).resolve_left (pow_ne_zero N hx_pos.ne')]
        have hnorm_sum : Summable fun m : ℕ ↦ ‖b (N + 1 + m) * x ^ m‖ :=
          .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hdom m (N + 1 + m)) htail_sum
        have htail_abs : |∑' m : ℕ, b (N + 1 + m) * x ^ m| ≤ M :=
          (Real.norm_eq_abs _).symm.trans_le <| (norm_tsum_le_tsum_norm hnorm_sum).trans
            (hnorm_sum.tsum_le_tsum (fun m ↦ hdom m (N + 1 + m)) htail_sum)
        calc |b N| = x * |∑' m : ℕ, b (N + 1 + m) * x ^ m| := by
              rw [hlin, abs_neg, abs_mul, abs_of_pos hx_pos]
          _ ≤ x * M := mul_le_mul_of_nonneg_left htail_abs hx_pos.le
          _ = M * (1 / (k + 1 : ℝ)) := mul_comm x M
      have htend : Tendsto (fun k : ℕ ↦ M * (1 / (k + 1 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := M)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hbound))
        (abs_nonneg _))
  ext n
  have h1 : a n * (Real.sqrt 2) ^ n = 0 :=
    (div_eq_zero_iff.mp (hb_all n)).resolve_right
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero n (Real.sqrt_ne_zero'.mpr zero_lt_two))

private def FockRKHS : Type := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable instance instNormedAddCommGroupFockRKHS : NormedAddCommGroup FockRKHS :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : ℕ ↦ ℝ) 2))

private noncomputable instance instInnerProductSpaceFockRKHS : InnerProductSpace ℝ FockRKHS :=
  inferInstanceAs (InnerProductSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

private instance instCompleteSpaceFockRKHS : CompleteSpace FockRKHS :=
  inferInstanceAs (CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2))

private noncomputable def fockRKHSEquiv : FockRKHS ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2)

private noncomputable def fockCoeCLM : FockRKHS →L[ℝ] ℝ → ℝ :=
  ContinuousLinearMap.pi fun x ↦
    (innerSL ℝ (gaussianFockVec x)).comp fockRKHSEquiv.toLinearIsometry.toContinuousLinearMap

private noncomputable instance instRKHSFockRKHS : _root_.RKHS ℝ FockRKHS ℝ ℝ where
  coeCLM := fockCoeCLM
  coeCLM_injective := by
    intro a b hab
    apply fockRKHSEquiv.injective
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_inner_gaussianFockVec_eq_zero fun x ↦ ?_
    have hx : ⟪gaussianFockVec x, fockRKHSEquiv a⟫_ℝ = ⟪gaussianFockVec x, fockRKHSEquiv b⟫_ℝ :=
      congrFun hab x
    rw [inner_sub_right, hx, sub_self]

private lemma fockRKHS_apply (a : FockRKHS) (x : ℝ) :
    (a : ℝ → ℝ) x = ⟪gaussianFockVec x, fockRKHSEquiv a⟫_ℝ := by
  rw [← _root_.RKHS.coeCLM_apply (𝕜 := ℝ)]
  rfl

private lemma kerFun_fockRKHS_one (x : ℝ) :
    _root_.RKHS.kerFun FockRKHS x 1 = fockRKHSEquiv.symm (gaussianFockVec x) := by
  refine ext_inner_right ℝ fun a ↦ ?_
  rw [_root_.RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, fockRKHS_apply,
    ← fockRKHSEquiv.inner_map_map, fockRKHSEquiv.apply_symm_apply]

private lemma kernel_fockRKHS : _root_.RKHS.kernel FockRKHS = gaussianKernelMatrix := by
  refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun u ↦ ?_
  have hu : _root_.RKHS.kerFun FockRKHS y u = u • _root_.RKHS.kerFun FockRKHS y 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [← _root_.RKHS.kerFun_apply, hu, _root_.RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    kerFun_fockRKHS_one, fockRKHS_apply, fockRKHSEquiv.apply_symm_apply, inner_gaussianFockVec,
    gaussianKernelMatrix_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm]

/-- **Isometric Fock-space identification for `PaperLib.RKHS.GaussianRKHS`.** Maps
$\varphi_{\mathrm{Gauss}}(x) \mapsto c(x) \in \ell^2(\mathbb{N}, \mathbb{R})$ and identifies
$a \in \ell^2(\mathbb{N}, \mathbb{R})$ with $x \mapsto \langle c(x), a \rangle_{\ell^2}$. -/
noncomputable def gaussianFockEquiv : GaussianRKHS ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (_root_.RKHS.equiv (kernel_gaussianRKHS.trans kernel_fockRKHS.symm)).trans fockRKHSEquiv

@[simp]
theorem gaussianFockEquiv_scalarFeatureMap (x : ℝ) :
    gaussianFockEquiv (scalarFeatureMap GaussianRKHS x) = gaussianFockVec x := by
  dsimp only [gaussianFockEquiv]
  rw [scalarFeatureMap_def, LinearIsometryEquiv.trans_apply, _root_.RKHS.equiv_kerFun,
    kerFun_fockRKHS_one, fockRKHSEquiv.apply_symm_apply]

/-- Pointwise evaluation of `PaperLib.RKHS.gaussianFockEquiv.symm a` at $x \in \mathbb{R}$. -/
@[simp]
theorem gaussianFockEquiv_symm_apply_eval (a : lp (fun _ : ℕ ↦ ℝ) 2) (x : ℝ) :
    gaussianFockEquiv.symm a x = ⟪gaussianFockVec x, a⟫_ℝ := by
  let h := kernel_gaussianRKHS.trans kernel_fockRKHS.symm
  have heq : fockRKHSEquiv.symm a = _root_.RKHS.equiv h (gaussianFockEquiv.symm a) := by
    dsimp only [gaussianFockEquiv]
    change fockRKHSEquiv.symm a =
      _root_.RKHS.equiv h (((_root_.RKHS.equiv h).symm) (fockRKHSEquiv.symm a))
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hval := congrFun (_root_.RKHS.coe_equiv h (gaussianFockEquiv.symm a)) x
  rw [← heq, fockRKHS_apply, fockRKHSEquiv.apply_symm_apply] at hval
  exact hval.symm

/-- Characterization of `PaperLib.RKHS.gaussianFockEquiv f = a` via pointwise inner products
against `PaperLib.RKHS.gaussianFockVec`. -/
theorem gaussianFockEquiv_eq_iff (f : GaussianRKHS) (a : lp (fun _ : ℕ ↦ ℝ) 2) :
    gaussianFockEquiv f = a ↔ ∀ x : ℝ, f x = ⟪gaussianFockVec x, a⟫_ℝ := by
  refine ⟨fun hfa x ↦ ?_, fun hfx ↦ ?_⟩
  · subst hfa
    simpa only [LinearIsometryEquiv.symm_apply_apply] using
      gaussianFockEquiv_symm_apply_eval (gaussianFockEquiv f) x
  · apply gaussianFockEquiv.symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply]
    refine _root_.RKHS.ext fun x ↦ ?_
    rw [gaussianFockEquiv_symm_apply_eval, hfx x]

/-- Every Gaussian-weighted monomial $x \mapsto x^n \exp(-x^2)$ ($n \in \mathbb{N}$) belongs to
`PaperLib.RKHS.GaussianRKHS`. -/
theorem mem_gaussianRKHS_pow_mul_exp_neg_sq (n : ℕ) :
    ∃ f : GaussianRKHS, ∀ x : ℝ, f x = x ^ n * Real.exp (-(x ^ 2)) := by
  let c : ℝ := Real.sqrt (n.factorial : ℝ) / (Real.sqrt 2) ^ n
  refine ⟨gaussianFockEquiv.symm (lp.single 2 n c), fun x ↦ ?_⟩
  rw [gaussianFockEquiv_symm_apply_eval]
  change ∑' k : ℕ, ⟪gaussianFockCoord x k, (lp.single 2 n c : ∀ _ : ℕ, ℝ) k⟫_ℝ =
    x ^ n * Real.exp (-(x ^ 2))
  have hterm : (fun k : ℕ ↦ ⟪gaussianFockCoord x k, (lp.single 2 n c : ∀ _ : ℕ, ℝ) k⟫_ℝ) =
      fun k : ℕ ↦ if k = n then c * gaussianFockCoord x n else 0 := by
    ext k; rw [lp.single_apply, Pi.single_apply, RCLike.inner_apply, conj_trivial]
    split_ifs with hkn <;> [subst hkn; skip] <;> ring
  rw [hterm, tsum_ite_eq]
  dsimp only [c, gaussianFockCoord]
  have h2 : (Real.sqrt 2) ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hfac : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  rw [mul_pow]; field_simp

/-- Feature vectors at pairwise distinct real points are linearly independent in
`PaperLib.RKHS.GaussianRKHS`. -/
theorem linearIndependent_scalarFeatureMap_gaussianRKHS {m : ℕ} {pts : Fin m → ℝ}
    (hpts : Function.Injective pts) :
    LinearIndependent ℝ (fun i : Fin m ↦ scalarFeatureMap GaussianRKHS (pts i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∑ i : Fin m, g i • gaussianFockVec (pts i) = 0 := by
    simpa only [map_sum, map_smul, gaussianFockEquiv_scalarFeatureMap, map_zero] using
      congrArg gaussianFockEquiv hg
  exact fun i ↦ congrFun (eq_zero_of_sum_smul_gaussianFockVec_eq_zero hpts hg') i

/-- `PaperLib.RKHS.GaussianRKHS` is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_gaussianRKHS : ¬ FiniteDimensional ℝ GaussianRKHS := by
  intro hfin
  let m : ℕ := Module.finrank ℝ GaussianRKHS + 1
  have hli : LinearIndependent ℝ (fun i : Fin m ↦ scalarFeatureMap GaussianRKHS (i : ℝ)) :=
    linearIndependent_scalarFeatureMap_gaussianRKHS fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- `PaperLib.RKHS.GaussianRKHS` is a $C_0(\mathbb{R})$-kernel RKHS. -/
theorem isC0Kernel_gaussianRKHS : IsC0Kernel GaussianRKHS := by
  refine isC0Kernel_of_bdd_diag_of_c0_sections (M := 1)
    (fun x ↦ by rw [scalarKernel_gaussianRKHS_apply, gaussianKernelFun_self])
    (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [scalarKernel_gaussianRKHS]
    change Continuous fun y : ℝ ↦ Real.exp (-(x - y) ^ 2)
    fun_prop
  · rw [scalarKernel_gaussianRKHS]
    refine zero_at_infty_of_norm_le _ fun ε hε ↦
      ⟨|x| + Real.sqrt (max 0 (-Real.log (ε / 2))) + 1, fun y hy ↦ ?_⟩
    rw [Real.norm_eq_abs] at hy ⊢
    change |Real.exp (-(x - y) ^ 2)| < ε
    rw [abs_of_pos (Real.exp_pos _)]
    have htri : |y| ≤ |x| + |x - y| := (by ring_nf : |y| = |x - (x - y)|).trans_le (abs_sub _ _)
    have h1 : Real.sqrt (max 0 (-Real.log (ε / 2))) < |x - y| := by linarith
    have h2 : (Real.sqrt (max 0 (-Real.log (ε / 2)))) ^ 2 < |x - y| ^ 2 :=
      pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (le_max_left _ _), sq_abs] at h2
    have hsq : -Real.log (ε / 2) < (x - y) ^ 2 := (le_max_right 0 (-Real.log (ε / 2))).trans_lt h2
    exact (Real.exp_lt_exp.mpr (by linarith : -(x - y) ^ 2 < Real.log (ε / 2))).trans
      ((Real.exp_log (half_pos hε)).trans_lt (half_lt_self hε))

private lemma ae_nonpos_of_withDensity_pos_neg_eq {ρ : Measure ℝ} {h : ℝ → ℝ} (hh : Measurable h)
    (heq : (ρ.withDensity fun x ↦ ENNReal.ofReal (max (h x) 0 * Real.exp (-(x ^ 2)))) =
      ρ.withDensity fun x ↦ ENNReal.ofReal (max (-h x) 0 * Real.exp (-(x ^ 2)))) :
    ∀ᵐ x ∂ρ, h x ≤ 0 := by
  let S : Set ℝ := {x : ℝ | 0 < h x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hh
  have hmS : (ρ.withDensity fun x ↦ ENNReal.ofReal (max (-h x) 0 * Real.exp (-(x ^ 2)))) S = 0 := by
    rw [withDensity_apply _ hS]
    refine setLIntegral_eq_zero hS fun x hx ↦ ?_
    have hx' : 0 < h x := hx
    simp [max_eq_right (neg_nonpos.mpr hx'.le)]
  have hpS : ∫⁻ x in S, ENNReal.ofReal (max (h x) 0 * Real.exp (-(x ^ 2))) ∂ρ = 0 := by
    rw [← withDensity_apply _ hS, heq]; exact hmS
  have hmeas_pos : Measurable fun x ↦ ENNReal.ofReal (max (h x) 0 * Real.exp (-(x ^ 2))) :=
    ((hh.max measurable_const).mul
      (Real.continuous_exp.comp (by fun_prop)).measurable).ennreal_ofReal
  have haeS := (lintegral_eq_zero_iff hmeas_pos).mp hpS
  rw [Filter.EventuallyEq, ae_restrict_iff' hS] at haeS
  filter_upwards [haeS] with x hx
  by_contra! hpos
  have h0 := hx hpos
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h0
  have hmax_pos : 0 < max (h x) 0 := lt_max_of_lt_left hpos
  linarith [mul_pos hmax_pos (Real.exp_pos (-(x ^ 2)))]

/-- **Universal $L^2(\rho)$-density of `PaperLib.RKHS.GaussianRKHS`.** For every finite Borel
measure $\rho$ on $\mathbb{R}$, the canonical $L^2$-inclusion of `PaperLib.RKHS.GaussianRKHS` into
$L^2(\rho)$ has dense range. -/
theorem denseRange_toL2CLM_gaussianRKHS (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    DenseRange (toL2CLM (memLp_two_scalarFeatureMap_of_isC0Kernel isC0Kernel_gaussianRKHS ρ)) := by
  let hφ := memLp_two_scalarFeatureMap_of_isC0Kernel isC0Kernel_gaussianRKHS ρ
  rw [denseRange_toL2CLM_iff_injective_adjoint, injective_iff_map_eq_zero]
  intro g hg
  let g₀ : ℝ → ℝ := (Lp.aestronglyMeasurable g).mk g
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable g).measurable_mk
  have hg₀_ae : g =ᵐ[ρ] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hg₀_int : Integrable g₀ ρ := ((Lp.memLp g).integrable one_le_two).congr hg₀_ae
  let wp : ℝ → ℝ := fun x ↦ max (g₀ x) 0 * Real.exp (-(x ^ 2))
  let wm : ℝ → ℝ := fun x ↦ max (-g₀ x) 0 * Real.exp (-(x ^ 2))
  have hwp_meas : Measurable wp :=
    (hg₀_meas.max measurable_const).mul (Real.continuous_exp.comp (by fun_prop)).measurable
  have hwm_meas : Measurable wm :=
    (hg₀_meas.neg.max measurable_const).mul (Real.continuous_exp.comp (by fun_prop)).measurable
  have hwp_nn : ∀ x : ℝ, 0 ≤ wp x := fun x ↦ mul_nonneg (le_max_right _ _) (Real.exp_nonneg _)
  have hwm_nn : ∀ x : ℝ, 0 ≤ wm x := fun x ↦ mul_nonneg (le_max_right _ _) (Real.exp_nonneg _)
  let μp : Measure ℝ := ρ.withDensity fun x ↦ ENNReal.ofReal (wp x)
  let μm : Measure ℝ := ρ.withDensity fun x ↦ ENNReal.ofReal (wm x)
  have hexp_bound : ∀ x : ℝ, Real.exp (-(x ^ 2)) * Real.exp (1 * |x|) ≤ Real.exp 1 := fun x ↦ by
    rw [← Real.exp_add, one_mul]
    exact Real.exp_le_exp.mpr (by have := sq_abs x; nlinarith [sq_nonneg (|x| - 1 / 2)])
  have hexp_int : ∀ w : ℝ → ℝ, Measurable w → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≤ |g₀ x| * Real.exp (-(x ^ 2))) →
      Integrable (fun x ↦ Real.exp (1 * |x|)) (ρ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
    intro w hw_m hw_nn hw_le
    rw [integrable_withDensity_iff hw_m.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (hg₀_int.norm.const_mul (Real.exp 1)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
        hw_m.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable) ?_
    filter_upwards with x
    simp only [ENNReal.toReal_ofReal (hw_nn x), Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hw_nn x)), mul_comm _ (w x)]
    calc w x * Real.exp (1 * |x|)
        ≤ |g₀ x| * (Real.exp (-(x ^ 2)) * Real.exp (1 * |x|)) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hw_le x) (Real.exp_nonneg _)
      _ ≤ Real.exp 1 * |g₀ x| :=
          (mul_le_mul_of_nonneg_left (hexp_bound x) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hwp_le : ∀ x : ℝ, wp x ≤ |g₀ x| * Real.exp (-(x ^ 2)) := fun x ↦
    mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (Real.exp_nonneg _)
  have hwm_le : ∀ x : ℝ, wm x ≤ |g₀ x| * Real.exp (-(x ^ 2)) := fun x ↦
    mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (Real.exp_nonneg _)
  have hmom : ∀ n : ℕ, ∫ x, x ^ n ∂μp = ∫ x, x ^ n ∂μm := fun n ↦ by
    obtain ⟨fn, hfn⟩ := mem_gaussianRKHS_pow_mul_exp_neg_sq n
    have hpow_bdd : ∀ x : ℝ, |x| ^ n * Real.exp (-(x ^ 2)) ≤ (n.factorial : ℝ) * Real.exp 1 := by
      intro x
      have hpos_fac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have h1 : |x| ^ n ≤ (n.factorial : ℝ) * Real.exp (1 * |x|) := by
        rw [one_mul, mul_comm, ← div_le_iff₀ hpos_fac]
        exact Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
      calc |x| ^ n * Real.exp (-(x ^ 2))
          ≤ (n.factorial : ℝ) * (Real.exp (-(x ^ 2)) * Real.exp (1 * |x|)) := by
            linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(x ^ 2)))]
        _ ≤ (n.factorial : ℝ) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left (hexp_bound x) (Nat.cast_nonneg _)
    have hint_w : ∀ w : ℝ → ℝ, Measurable w → (∀ x, 0 ≤ w x) →
        (∀ x, w x ≤ |g₀ x| * Real.exp (-(x ^ 2))) → Integrable (fun x ↦ w x * x ^ n) ρ := by
      intro w hw_m hw_nn hw_le
      refine (hg₀_int.norm.const_mul ((n.factorial : ℝ) * Real.exp 1)).mono'
        (hw_m.aestronglyMeasurable.mul (continuous_pow n).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn x), abs_pow, Real.norm_eq_abs]
      calc w x * |x| ^ n
          ≤ |g₀ x| * (|x| ^ n * Real.exp (-(x ^ 2))) := by
            linarith [mul_le_mul_of_nonneg_right (hw_le x) (pow_nonneg (abs_nonneg x) n)]
        _ ≤ (n.factorial : ℝ) * Real.exp 1 * |g₀ x| :=
            (mul_le_mul_of_nonneg_left (hpow_bdd x) (abs_nonneg _)).trans_eq (mul_comm _ _)
    rw [integral_withDensity_eq_integral_toReal_smul hwp_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hwm_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (hwp_nn _), ENNReal.toReal_ofReal (hwm_nn _)]
    rw [← sub_eq_zero, ← integral_sub (hint_w wp hwp_meas hwp_nn hwp_le)
      (hint_w wm hwm_meas hwm_nn hwm_le)]
    have hdiff : ∀ x : ℝ, wp x * x ^ n - wm x * x ^ n = fn x * g₀ x := fun x ↦ by
      have hmax : max (g₀ x) 0 - max (-g₀ x) 0 = g₀ x := by
        rcases le_total 0 (g₀ x) with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
      calc wp x * x ^ n - wm x * x ^ n
          = (max (g₀ x) 0 - max (-g₀ x) 0) * (x ^ n * Real.exp (-(x ^ 2))) := by
              dsimp only [wp, wm]; ring
        _ = fn x * g₀ x := by rw [hmax, hfn x, mul_comm]
    simp_rw [hdiff]
    have hae_fn : (fun x ↦ fn x * g₀ x) =ᵐ[ρ] fun x ↦ (toL2CLM hφ fn x) * (g x) := by
      filter_upwards [coeFn_toL2CLM hφ fn, hg₀_ae] with x hfnx hgx; rw [hfnx, hgx]
    rw [integral_congr_ae hae_fn]
    have hinner : ∫ x, (toL2CLM hφ fn x) * (g x) ∂ρ = ⟪toL2CLM hφ fn, g⟫_ℝ := by
      rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])
    rw [hinner, ← ContinuousLinearMap.adjoint_inner_right, hg, inner_zero_right]
  have hμ_eq : μp = μm :=
    TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp
      ⟨1, zero_lt_one, hexp_int wp hwp_meas hwp_nn hwp_le⟩
      ⟨1, zero_lt_one, hexp_int wm hwm_meas hwm_nn hwm_le⟩ hmom
  have hle_zero : ∀ᵐ x ∂ρ, g₀ x ≤ 0 := ae_nonpos_of_withDensity_pos_neg_eq hg₀_meas hμ_eq
  have hge_zero : ∀ᵐ x ∂ρ, -g₀ x ≤ 0 := ae_nonpos_of_withDensity_pos_neg_eq hg₀_meas.neg
    (by simpa only [neg_neg] using hμ_eq.symm)
  rw [Lp.ext_iff]
  filter_upwards [hg₀_ae, hle_zero, hge_zero, Lp.coeFn_zero ℝ 2 ρ] with x hgx hle hge hz
  rw [hgx, hz, Pi.zero_apply]
  linarith

/-- `PaperLib.RKHS.GaussianRKHS` is $C_0(\mathbb{R})$-universal. -/
theorem isC0Universal_gaussianRKHS : IsC0Universal GaussianRKHS :=
  (isC0Universal_iff_forall_prob_denseRange_toL2CLM isC0Kernel_gaussianRKHS).mpr fun ρ _ ↦
    denseRange_toL2CLM_gaussianRKHS ρ

/-- `PaperLib.RKHS.GaussianRKHS` is characteristic on $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$. -/
theorem isCharacteristic_gaussianRKHS : IsCharacteristic GaussianRKHS :=
  isC0Universal_gaussianRKHS.isCharacteristic

end GaussianReal

end PaperLib.RKHS
