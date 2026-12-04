module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.DivCurlLiouville
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Smooth Solenoidal Orthonormal Basis on $\mathbb{R}^3$

This module builds the smooth compactly supported divergence-free Galerkin basis and scalar
test-function density machinery used in the proof of Leray–Hopf global weak existence on
$\mathbb{R}^3 \times (0, T)$:

1. **Classical-to-distributional solenoidal compatibility and skew-symmetry**:
   smooth compactly supported divergence-free vector fields are distributionally divergence-free
   (`isDistributionalDivFreeOn_of_spatialDiv_eq_zero`), curls of $C^2$ vector fields are
   divergence-free (`spatialDiv_vecCurl_eq_zero`), and the self-convective pairing vanishes
   (`integral_convPairing_self_eq_zero`).
2. **Countable $L^2$-orthonormal smooth solenoidal basis** (`exists_solenoidal_orthonormal_basis`):
   a sequence $e_k \in C_{c,\sigma}^\infty(\mathbb{R}^3; \mathbb{R}^3)$ that is orthonormal in
   $L^2(\mathbb{R}^3; \mathbb{R}^3)$, complete in $L^2_\sigma(\mathbb{R}^3)$ (proved via
   `exists_const_ae_eq_of_divFree_of_curlFree_of_ball_sq_le`), and whose linear span is $C^1$-dense
   in $C_{c,\sigma}^\infty(\mathbb{R}^3; \mathbb{R}^3)$ with controlled compact ball support.
3. **Countable scalar test-function $C^1$-density** (`exists_countable_dense_scalar_test`).

## Main declarations

* `IncompressibleNavierStokes.isDistributionalDivFreeOn_of_spatialDiv_eq_zero`
* `IncompressibleNavierStokes.spatialDiv_vecCurl_eq_zero`
* `IncompressibleNavierStokes.integral_convPairing_self_eq_zero`
* `IncompressibleNavierStokes.exists_solenoidal_orthonormal_basis`
* `IncompressibleNavierStokes.exists_countable_dense_scalar_test`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace InnerProductSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

/-! ### Classical divergence-free properties and convective skew-symmetry -/

private lemma fderiv_coord_single_eq_gradient (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    fderiv ℝ f x (single i 1) = ∇ f x i := by
  have hi : ∇ f x i = ⟪∇ f x, single i (1 : ℝ)⟫ := by
    rw [PiLp.inner_apply]; simp
  rw [hi, inner_gradient_left]

private lemma lineDeriv_eq_fderiv_single {f : Vec3 → ℝ} (hf : Differentiable ℝ f)
    (x : Vec3) (i : Fin 3) :
    lineDeriv ℝ f x (single i 1) = fderiv ℝ f x (single i 1) :=
  (hf x).lineDeriv_eq_fderiv

/-- Every smooth vector field $w : \mathbb{R}^3 \to \mathbb{R}^3$ with vanishing classical
divergence $\mathrm{div}\,w = 0$ is distributionally divergence-free on $\mathbb{R}^3$. -/
theorem isDistributionalDivFreeOn_of_spatialDiv_eq_zero {w : Vec3 → Vec3}
    (hw : ContDiff ℝ ∞ w) (hdiv : ∀ x, spatialDiv w x = 0) :
    IsDistributionalDivFreeOn Set.univ w := by
  rw [isDistributionalDivFreeOn_iff]
  refine ⟨hw.continuous.locallyIntegrable.locallyIntegrableOn _, fun φ hφ hφ_cs _ ↦ ?_⟩
  rw [Measure.restrict_univ]
  have hwi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ w x i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hw
  have hprod_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ w x i * φ x) :=
    fun i ↦ (hwi i).mul hφ
  have hprod_cs : ∀ i : Fin 3, HasCompactSupport (fun x ↦ w x i * φ x) :=
    fun i ↦ hφ_cs.mul_left
  have hint_prod : ∀ i : Fin 3,
      ∫ x, lineDeriv ℝ (fun y ↦ w y i * φ y) x (single i 1) = 0 := fun i ↦ by
    let tf : 𝓓((⊤ : Opens Vec3), ℝ) := ⟨fun x ↦ w x i * φ x, hprod_cd i, hprod_cs i, subset_univ _⟩
    exact TestFunction.integral_lineDeriv_eq_zero tf (single i 1)
  have hpt : ∀ x : Vec3, ⟪w x, ∇ φ x⟫ =
      ∑ i : Fin 3, lineDeriv ℝ (fun y ↦ w y i * φ y) x (single i 1) := by
    intro x
    have hdivx := hdiv x
    rw [spatialDiv_apply] at hdivx
    rw [PiLp.inner_apply]
    have hterm : ∀ i : Fin 3, lineDeriv ℝ (fun y ↦ w y i * φ y) x (single i 1) =
        fderiv ℝ (fun y ↦ w y i) x (single i 1) * φ x + w x i * ∇ φ x i := fun i ↦ by
      rw [lineDeriv_eq_fderiv_single ((hprod_cd i).differentiable (by simp)),
        fderiv_fun_mul (((hwi i).differentiable (by simp)) x) ((hφ.differentiable (by simp)) x),
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        fderiv_coord_single_eq_gradient φ x i]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hdivx, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hint_ld : ∀ i : Fin 3,
      Integrable (fun x ↦ lineDeriv ℝ (fun y ↦ w y i * φ y) x (single i 1)) volume := fun i ↦ by
    let tf : 𝓓((⊤ : Opens Vec3), ℝ) := ⟨fun x ↦ w x i * φ x, hprod_cd i, hprod_cs i, subset_univ _⟩
    let dtf : 𝓓((⊤ : Opens Vec3), ℝ) := TestFunction.lineDerivCLM ℝ (single i 1) tf
    have hdtf : (dtf : Vec3 → ℝ) = fun x ↦ lineDeriv ℝ (fun y ↦ w y i * φ y) x (single i 1) :=
      funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le (by simp)
    rw [← hdtf]
    exact dtf.continuous.integrable_of_hasCompactSupport dtf.hasCompactSupport
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ hint_ld i]
  exact Finset.sum_eq_zero fun i _ ↦ hint_prod i

/-- The spatial divergence of the 3D curl of any $C^2$ vector field vanishes identically. -/
theorem spatialDiv_vecCurl_eq_zero {Φ : Vec3 → Vec3} (hΦ : ContDiff ℝ 2 Φ) (x : Vec3) :
    spatialDiv (vecCurl Φ) x = 0 := by
  let b := basisFun (Fin 3) ℝ
  have hb : ∀ j : Fin 3, single j (1 : ℝ) = b j := fun j ↦ by simp [b]
  have hΦi : ∀ k : Fin 3, ContDiff ℝ 2 (fun y ↦ Φ y k) :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.comp hΦ
  have hd_inner : ∀ k j : Fin 3, Differentiable ℝ (fun y ↦ fderiv ℝ (fun z ↦ Φ z k) y (b j)) :=
    fun k j ↦ (((hΦi k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
      |>.differentiable one_ne_zero
  have hsymm : ∀ k i j : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ Φ z k) y (b j)) x (b i) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ Φ z k) y (b i)) x (b j) := by
    intro k i j
    have hf' : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ Φ z k)) x :=
      ((hΦi k).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hs := ((hΦi k).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (b i) (b j)
    rw [fderiv_clm_apply hf' (differentiableAt_const _),
      fderiv_clm_apply hf' (differentiableAt_const _)]
    simpa using hs
  rw [spatialDiv_apply, Fin.sum_univ_three]
  simp only [vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two, hb]
  rw [fderiv_fun_sub (hd_inner 2 1 x) (hd_inner 1 2 x),
    fderiv_fun_sub (hd_inner 0 2 x) (hd_inner 2 0 x),
    fderiv_fun_sub (hd_inner 1 0 x) (hd_inner 0 1 x)]
  simp only [sub_apply]
  linarith [hsymm 0 1 2, hsymm 1 2 0, hsymm 2 0 1]

/-- Convective self-cancellation for smooth compactly supported divergence-free vector fields:
$\int_{\mathbb{R}^3} (w \otimes w) : \nabla w \, dx = 0$. -/
theorem integral_convPairing_self_eq_zero {w : Vec3 → Vec3}
    (hw : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hdiv : ∀ x, spatialDiv w x = 0) :
    ∫ x, convPairing (w x) (fun i j ↦ ∇ (fun y ↦ w y i) x j) = 0 := by
  have hwi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ w x i) :=
    fun i ↦ (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hw
  have hsq_cd : ContDiff ℝ ∞ (fun x ↦ ∑ i : Fin 3, w x i ^ 2) :=
    ContDiff.sum fun i _ ↦ (hwi i).pow 2
  have hflux_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x ↦ w x j * ∑ i : Fin 3, w x i ^ 2) :=
    fun j ↦ (hwi j).mul hsq_cd
  have hflux_cs : ∀ j : Fin 3, HasCompactSupport (fun x ↦ w x j * ∑ i : Fin 3, w x i ^ 2) :=
    fun j ↦ (hw_cs.comp_left (g := fun v : Vec3 ↦ v j) rfl).mul_right
  have hint_zero : ∀ j : Fin 3,
      ∫ x, lineDeriv ℝ (fun y ↦ w y j * ∑ i : Fin 3, w y i ^ 2) x (single j 1) = 0 := fun j ↦ by
    let tf : 𝓓((⊤ : Opens Vec3), ℝ) :=
      ⟨fun x ↦ w x j * ∑ i : Fin 3, w x i ^ 2, hflux_cd j, hflux_cs j, subset_univ _⟩
    exact TestFunction.integral_lineDeriv_eq_zero tf (single j 1)
  have hint_ld : ∀ j : Fin 3,
      Integrable (fun x ↦ lineDeriv ℝ (fun y ↦ w y j * ∑ i : Fin 3, w y i ^ 2) x (single j 1))
        volume := fun j ↦ by
    let tf : 𝓓((⊤ : Opens Vec3), ℝ) :=
      ⟨fun x ↦ w x j * ∑ i : Fin 3, w x i ^ 2, hflux_cd j, hflux_cs j, subset_univ _⟩
    let dtf : 𝓓((⊤ : Opens Vec3), ℝ) := TestFunction.lineDerivCLM ℝ (single j 1) tf
    have hdtf : (dtf : Vec3 → ℝ) =
        fun x ↦ lineDeriv ℝ (fun y ↦ w y j * ∑ i : Fin 3, w y i ^ 2) x (single j 1) :=
      funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le (by simp)
    rw [← hdtf]
    exact dtf.continuous.integrable_of_hasCompactSupport dtf.hasCompactSupport
  have hpt : ∀ x : Vec3, 2 * convPairing (w x) (fun i j ↦ ∇ (fun y ↦ w y i) x j) =
      ∑ j : Fin 3, lineDeriv ℝ (fun y ↦ w y j * ∑ i : Fin 3, w y i ^ 2) x (single j 1) := by
    intro x
    have hdivx := hdiv x
    rw [spatialDiv_apply] at hdivx
    have hsq_deriv : ∀ j : Fin 3,
        fderiv ℝ (fun y ↦ ∑ i : Fin 3, w y i ^ 2) x (single j 1) =
          ∑ i : Fin 3, 2 * w x i * ∇ (fun y ↦ w y i) x j := fun j ↦ by
      have hd_sq : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ w y i ^ 2) x :=
        fun i ↦ ((hwi i).pow 2).differentiable (by simp) x
      rw [fderiv_fun_sum fun i _ ↦ hd_sq i, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : fderiv ℝ (fun y ↦ w y i * w y i) x =
          w x i • fderiv ℝ (fun y ↦ w y i) x + w x i • fderiv ℝ (fun y ↦ w y i) x :=
        fderiv_fun_mul (((hwi i).differentiable (by simp)) x) (((hwi i).differentiable (by simp)) x)
      have hsq_eq : (fun y ↦ w y i ^ 2) = fun y ↦ w y i * w y i := funext fun y ↦ sq _
      rw [hsq_eq, h1, add_apply, smul_apply, smul_eq_mul, fderiv_coord_single_eq_gradient]
      ring
    have hterm : ∀ j : Fin 3,
        lineDeriv ℝ (fun y ↦ w y j * ∑ i : Fin 3, w y i ^ 2) x (single j 1) =
          fderiv ℝ (fun y ↦ w y j) x (single j 1) * (∑ i : Fin 3, w x i ^ 2) +
            w x j * ∑ i : Fin 3, 2 * w x i * ∇ (fun y ↦ w y i) x j := fun j ↦ by
      rw [lineDeriv_eq_fderiv_single ((hflux_cd j).differentiable (by simp)),
        fderiv_fun_mul (((hwi j).differentiable (by simp)) x)
          ((hsq_cd.differentiable (by simp)) x),
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hsq_deriv j]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hdivx, zero_mul, zero_add]
    rw [convPairing_apply, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : 2 * ∫ x, convPairing (w x) (fun i j ↦ ∇ (fun y ↦ w y i) x j) = 0 := by
    rw [← integral_const_mul]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ ↦ hint_ld j]
    exact Finset.sum_eq_zero fun j _ ↦ hint_zero j
  linarith

/-! ### Countable $C^1$-dense families of smooth compactly supported functions -/

private lemma contDiff_gradient_coord {w : Vec3 → Vec3} (hw : ContDiff ℝ ∞ w) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x ↦ ∇ (fun y ↦ w y i) x j) :=
  (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp
    (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hw).gradient_right (by simp))

private lemma exists_countable_dense_solenoidal_on_ball (N : ℕ) :
    ∃ v : ℕ → Vec3 → Vec3,
      (∀ m, ContDiff ℝ ∞ (v m) ∧ HasCompactSupport (v m) ∧
        tsupport (v m) ⊆ unitBall ((N : ℝ) + 1) ∧ ∀ x, spatialDiv (v m) x = 0) ∧
      ∀ (w : Vec3 → Vec3), ContDiff ℝ ∞ w → HasCompactSupport w →
        tsupport w ⊆ unitBall ((N : ℝ) + 1) → (∀ x, spatialDiv w x = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ m : ℕ,
          (∀ x, ‖v m x - w x‖ ≤ ε) ∧
          (∀ x i j, |∇ (fun y ↦ v m y i) x j - ∇ (fun y ↦ w y i) x j| ≤ ε) := by
  classical
  let K : Set Vec3 := closedBall (0 : Vec3) ((N : ℝ) + 1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 _)
  let Y := C(K, Vec3 × VelGrad3)
  let jet : (Vec3 → Vec3) → Y := fun w ↦
    if hw : ContDiff ℝ ∞ w then
      ⟨fun x ↦ (w x.1, fun i j ↦ ∇ (fun y ↦ w y i) x.1 j),
        Continuous.prodMk (hw.continuous.comp continuous_subtype_val)
          (continuous_pi fun i ↦ continuous_pi fun j ↦
            (contDiff_gradient_coord hw i j).continuous.comp continuous_subtype_val)⟩
    else 0
  let P : (Vec3 → Vec3) → Prop := fun w ↦
    ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ unitBall ((N : ℝ) + 1) ∧
      ∀ x, spatialDiv w x = 0
  let S : Set Y := jet '' {w | P w}
  have hS_ne : S.Nonempty := ⟨jet 0, 0, ⟨contDiff_const, HasCompactSupport.zero,
    by simp, fun _ ↦ by simp [spatialDiv]⟩, rfl⟩
  have hS_sep : TopologicalSpace.IsSeparable S := TopologicalSpace.IsSeparable.of_subtype S
  obtain ⟨D, hD_sub, hD_count, hD_dense⟩ := hS_sep.exists_countable_dense_subset
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    obtain ⟨y, hyS⟩ := hS_ne
    have := hD_dense hyS
    simp at this
  obtain ⟨seq, hseq_range⟩ := hD_count.exists_eq_range hD_ne
  have hmem : ∀ m, seq m ∈ S := fun m ↦ hD_sub (hseq_range ▸ Set.mem_range_self m)
  choose v hvP hv_eq using fun m ↦ hmem m
  refine ⟨v, hvP, fun w hw hw_cs hw_sub hw_div ε hε ↦ ?_⟩
  have hw_jet : jet w ∈ S := ⟨w, ⟨hw, hw_cs, hw_sub, hw_div⟩, rfl⟩
  have hball : Metric.ball (jet w) ε ∈ 𝓝 (jet w) := Metric.ball_mem_nhds _ hε
  obtain ⟨y, hy_ball, hyD⟩ := (mem_closure_iff_nhds.mp (hD_dense hw_jet)) _ hball
  rw [hseq_range] at hyD
  obtain ⟨m, rfl⟩ := hyD
  refine ⟨m, fun x ↦ ?_, fun x i j ↦ ?_⟩
  · by_cases hx : x ∈ K
    · have hd := ContinuousMap.dist_apply_le_dist (f := seq m) (g := jet w) ⟨x, hx⟩
      have hdist : dist (seq m ⟨x, hx⟩) (jet w ⟨x, hx⟩) < ε :=
        hd.trans_lt (Metric.mem_ball.mp hy_ball)
      have h1 : (seq m ⟨x, hx⟩).1 = v m x := by
        rw [← hv_eq m]; simp only [jet, (hvP m).1, ↓reduceDIte]; rfl
      have h2 : (jet w ⟨x, hx⟩).1 = w x := by
        simp only [jet, hw, ↓reduceDIte]; rfl
      have hfst : dist (v m x) (w x) ≤ dist (seq m ⟨x, hx⟩) (jet w ⟨x, hx⟩) := by
        rw [← h1, ← h2, Prod.dist_eq]; exact le_max_left _ _
      exact (dist_eq_norm (v m x) (w x) ▸ hfst).trans hdist.le
    · have hx1 : x ∉ tsupport (v m) := fun hm ↦
        hx (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp ((hvP m).2.2.1 hm)).le)
      have hx2 : x ∉ tsupport w := fun hm ↦
        hx (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp (hw_sub hm)).le)
      rw [image_eq_zero_of_notMem_tsupport hx1, image_eq_zero_of_notMem_tsupport hx2,
        sub_self, norm_zero]
      exact hε.le
  · by_cases hx : x ∈ K
    · have hd := ContinuousMap.dist_apply_le_dist (f := seq m) (g := jet w) ⟨x, hx⟩
      have hdist : dist (seq m ⟨x, hx⟩) (jet w ⟨x, hx⟩) < ε :=
        hd.trans_lt (Metric.mem_ball.mp hy_ball)
      have h1 : (seq m ⟨x, hx⟩).2 i j = ∇ (fun y ↦ v m y i) x j := by
        rw [← hv_eq m]; simp only [jet, (hvP m).1, ↓reduceDIte]; rfl
      have h2 : (jet w ⟨x, hx⟩).2 i j = ∇ (fun y ↦ w y i) x j := by
        simp only [jet, hw, ↓reduceDIte]; rfl
      have hsnd : dist ((seq m ⟨x, hx⟩).2 i j) ((jet w ⟨x, hx⟩).2 i j) ≤
          dist (seq m ⟨x, hx⟩) (jet w ⟨x, hx⟩) :=
        ((dist_le_pi_dist _ _ j).trans (dist_le_pi_dist _ _ i)).trans
          (by rw [Prod.dist_eq]; exact le_max_right _ _)
      rw [h1, h2, Real.dist_eq] at hsnd
      exact hsnd.trans hdist.le
    · have hx1 : x ∉ tsupport (fun y ↦ v m y i) := fun hm ↦
        hx (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp ((hvP m).2.2.1
          (tsupport_comp_subset (g := fun u : Vec3 ↦ u i) (by simp) (v m) hm))).le)
      have hx2 : x ∉ tsupport (fun y ↦ w y i) := fun hm ↦
        hx (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp (hw_sub
          (tsupport_comp_subset (g := fun u : Vec3 ↦ u i) (by simp) w hm))).le)
      rw [TauCeti.gradient_of_notMem_tsupport hx1, TauCeti.gradient_of_notMem_tsupport hx2,
        PiLp.zero_apply, sub_self, abs_zero]
      exact hε.le

private lemma exists_nontrivial_solenoidal_compact_unit :
    ∃ w₀ : Vec3 → Vec3, ContDiff ℝ ∞ w₀ ∧ HasCompactSupport w₀ ∧
      tsupport w₀ ⊆ unitBall 1 ∧ (∀ x, spatialDiv w₀ x = 0) ∧ ∃ x₀, w₀ x₀ ≠ 0 := by
  let b' : ContDiffBump (0 : Vec3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let Φ' : Vec3 → Vec3 := fun x ↦ WithLp.toLp 2 ![0, 0, b' x]
  have hΦ'_cd : ContDiff ℝ ∞ Φ' :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦
      by fin_cases j; exacts [contDiff_const, contDiff_const, b'.contDiff])
  have hΦ'_supp : Function.support Φ' ⊆ closedBall (0 : Vec3) (1 / 2) := fun x hx ↦ by
    have hb0 : b' x ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> simp [Φ', h])
    exact (b'.tsupport_eq ▸ subset_tsupport b' hb0)
  have hΦ'_tsupp : tsupport Φ' ⊆ closedBall (0 : Vec3) (1 / 2) :=
    closure_minimal hΦ'_supp isClosed_closedBall
  have hΦ'_cs : HasCompactSupport Φ' :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2)) hΦ'_supp
  refine ⟨vecCurl Φ', hΦ'_cd.vecCurl (by simp), hΦ'_cs.vecCurl, ?_,
    fun x ↦ spatialDiv_vecCurl_eq_zero (hΦ'_cd.of_le (by simp)) x, ?_⟩
  · refine (closure_minimal (fun x hx ↦ ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
    by_contra hnot
    exact hx (vecCurl_of_notMem_tsupport fun hm ↦ hnot (hΦ'_tsupp hm))
  · let g : ℝ → ℝ := fun s ↦ b' (s • single 0 1)
    have hb'_diff : Differentiable ℝ (b' : Vec3 → ℝ) :=
      (b'.contDiff (n := 1)).differentiable one_ne_zero
    have hg_diff : Differentiable ℝ g :=
      hb'_diff.comp (differentiable_id.smul_const (single (0 : Fin 3) (1 : ℝ)))
    have hg0 : g 0 = 1 := by
      simpa [g] using b'.one_of_mem_closedBall (mem_closedBall_self b'.rIn_pos.le)
    have hg1 : g 1 = 0 := by
      refine b'.zero_of_le_dist ?_
      simp [b', dist_zero_right, PiLp.norm_single]
      norm_num
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g zero_lt_one
      hg_diff.continuous.continuousOn (fun x _ ↦ hg_diff.differentiableAt.differentiableWithinAt)
    have hderiv_ne : deriv g c ≠ 0 := by rw [hc, hg1, hg0]; norm_num
    have hderiv_eq : deriv g c = fderiv ℝ b' (c • single 0 1) (single 0 1) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • single (0 : Fin 3) (1 : ℝ)) (single 0 1) c := by
        simpa using (hasDerivAt_id c).smul_const (single (0 : Fin 3) (1 : ℝ))
      exact ((hb'_diff _).hasFDerivAt.comp_hasDerivAt c h1).deriv
    refine ⟨c • single 0 1, fun hzero ↦ hderiv_ne ?_⟩
    have hcomp := congr_arg (fun v : Vec3 ↦ v 1) hzero
    simp only [vecCurl_apply, curlIndexPair_one, PiLp.zero_apply] at hcomp
    have h0 : fderiv ℝ (fun y ↦ Φ' y 0) (c • single 0 1) (single 2 1) = 0 := by
      have : (fun y ↦ Φ' y 0) = fun _ ↦ (0 : ℝ) := rfl
      rw [this]; simp
    have h2 : (fun y ↦ Φ' y 2) = fun y ↦ b' y := rfl
    rw [h0, h2, zero_sub, neg_eq_zero] at hcomp
    exact hderiv_eq.trans hcomp

private lemma exists_infinite_independent_solenoidal :
    ∃ w : ℕ → Vec3 → Vec3,
      (∀ m, ContDiff ℝ ∞ (w m) ∧ HasCompactSupport (w m) ∧ ∀ x, spatialDiv (w m) x = 0) ∧
      ∀ (S : Submodule ℝ (Vec3 → Vec3)), FiniteDimensional ℝ S → ∃ m, w m ∉ S := by
  obtain ⟨w₀, hw₀_cd, hw₀_cs, hw₀_sub, hw₀_div, x₀, hx₀⟩ :=
    exists_nontrivial_solenoidal_compact_unit
  let shift : ℕ → Vec3 := fun m ↦ (3 * (m : ℝ)) • single 0 1
  let w : ℕ → Vec3 → Vec3 := fun m x ↦ w₀ (x - shift m)
  have hw_prop : ∀ m, ContDiff ℝ ∞ (w m) ∧ HasCompactSupport (w m) ∧
      ∀ x, spatialDiv (w m) x = 0 := fun m ↦ by
    refine ⟨hw₀_cd.comp (contDiff_id.sub contDiff_const),
      hw₀_cs.comp_homeomorph (Homeomorph.subRight (shift m)), fun x ↦ ?_⟩
    have hdiv : spatialDiv (w m) x = spatialDiv w₀ (x - shift m) := by
      rw [spatialDiv_apply, spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : HasFDerivAt (fun y : Vec3 ↦ y - shift m) (ContinuousLinearMap.id ℝ Vec3) x :=
        (hasFDerivAt_id x).sub_const (shift m)
      have h2 := (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hw₀_cd).differentiable (by simp)
        (x - shift m)).hasFDerivAt.comp x h1
      have h2' : HasFDerivAt (fun y : Vec3 ↦ w m y i)
          ((fderiv ℝ (fun y ↦ w₀ y i) (x - shift m)).comp (ContinuousLinearMap.id ℝ Vec3)) x := h2
      simpa using congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single i 1)) h2'.fderiv
    rw [hdiv, hw₀_div]
  have hw_eval : ∀ m n, w m (x₀ + shift n) = if m = n then w₀ x₀ else 0 := fun m n ↦ by
    by_cases hmn : m = n
    · subst hmn; simp [w]
    · simp only [hmn, ↓reduceIte]
      change w₀ (x₀ + shift n - shift m) = 0
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      have hlt : ‖x₀ + shift n - shift m‖ < 1 := mem_unitBall_iff.mp (hw₀_sub hm)
      have hx0_lt : ‖x₀‖ < 1 := mem_unitBall_iff.mp (hw₀_sub (subset_tsupport w₀ hx₀))
      have hsh : ‖shift n - shift m‖ = 3 * |(n : ℝ) - (m : ℝ)| := by
        dsimp only [shift]
        rw [← sub_smul, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one,
          ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hge1 : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
        rcases lt_or_gt_of_ne hmn with h | h
        · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
          rw [abs_of_nonpos (by linarith)]; linarith
      have htri : ‖shift n - shift m‖ ≤ ‖x₀ + shift n - shift m‖ + ‖x₀‖ := by
        have : shift n - shift m = (x₀ + shift n - shift m) - x₀ := by abel
        rw [this]; exact norm_sub_le _ _
      linarith
  have hw_li : LinearIndependent ℝ w := by
    rw [linearIndependent_iff']
    intro s g hsum n hn
    have hev := congr_fun hsum (x₀ + shift n)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, hw_eval, smul_ite, smul_zero,
      Finset.sum_ite_eq', hn, ↓reduceIte] at hev
    exact (smul_eq_zero.mp hev).resolve_right hx₀
  refine ⟨w, hw_prop, fun S hS ↦ ?_⟩
  by_contra hall
  push Not at hall
  let d := Module.finrank ℝ S
  let f : Fin (d + 1) → S := fun j ↦ ⟨w j.1, hall j.1⟩
  have hf_li : LinearIndependent ℝ f := by
    have hcomp : ((↑) : S → Vec3 → Vec3) ∘ f = w ∘ (fun j : Fin (d + 1) ↦ j.1) := rfl
    have hli : LinearIndependent ℝ (((↑) : S → Vec3 → Vec3) ∘ f) := by
      rw [hcomp]; exact hw_li.comp _ Fin.val_injective
    exact LinearIndependent.of_comp S.subtype hli
  have hle := hf_li.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

/-! ### Gram–Schmidt orthonormalization in $L^2(\mathbb{R}^3; \mathbb{R}^3)$ -/

private lemma integral_inner_self_pos_of_ne_zero {w : Vec3 → Vec3}
    (hw : Continuous w) (hw_cs : HasCompactSupport w) (hne : w ≠ 0) :
    0 < ∫ x, ‖w x‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, w x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hcont : Continuous (fun x ↦ ‖w x‖ ^ 2) := hw.norm.pow 2
  have hcs : HasCompactSupport (fun x ↦ ‖w x‖ ^ 2) :=
    hw_cs.comp_left (g := fun v : Vec3 ↦ ‖v‖ ^ 2) (by simp)
  exact integral_pos_of_integrable_nonneg_ne_zero hcont
    (hcont.integrable_of_hasCompactSupport hcs)
    (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀))

private lemma integrable_inner_of_contDiff_cs {u v : Vec3 → Vec3}
    (hu : Continuous u) (hu_cs : HasCompactSupport u) (hv : Continuous v) :
    Integrable (fun x ↦ ⟪u x, v x⟫) volume :=
  (hu.inner hv).integrable_of_hasCompactSupport
    (hu_cs.mono fun x hx h ↦ hx (by simp [h]))

private lemma contDiff_finset_sum_smul {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → Vec3 → Vec3) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ s, a i • f i x) :=
  ContDiff.sum fun i hi ↦ (hf i hi).const_smul (a i)

private lemma hasCompactSupport_finset_sum_smul {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → Vec3 → Vec3) (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, a i • f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero (α := Vec3) (β := Vec3)
  | @insert j t hjt ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert j t, a i • f i x) =
        (fun x ↦ a j • f j x) + (fun x ↦ ∑ i ∈ t, a i • f i x) := by
      funext x; simp [Finset.sum_insert hjt]
    rw [h1]
    exact ((hf j (Finset.mem_insert_self j t)).comp_left (g := (a j • ·)) (smul_zero _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma spatialDiv_finset_sum_smul {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → Vec3 → Vec3) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    (hdiv : ∀ i ∈ s, ∀ x, spatialDiv (f i) x = 0) (x : Vec3) :
    spatialDiv (fun y ↦ ∑ i ∈ s, a i • f i y) x = 0 := by
  rw [spatialDiv_apply]
  have hcoord : ∀ m : Fin 3,
      fderiv ℝ (fun y ↦ (∑ i ∈ s, a i • f i y) m) x (single m 1) =
        ∑ i ∈ s, a i * fderiv ℝ (fun y ↦ f i y m) x (single m 1) := fun m ↦ by
    have heq : (fun y ↦ (∑ i ∈ s, a i • f i y) m) = fun y ↦ ∑ i ∈ s, a i * f i y m := by
      funext y
      change (proj m : Vec3 →L[ℝ] ℝ) (∑ i ∈ s, a i • f i y) = _
      simp [map_sum, map_smul, smul_eq_mul]
    have hfi : ∀ i ∈ s, DifferentiableAt ℝ (fun y ↦ f i y m) x := fun i hi ↦
      ((proj m : Vec3 →L[ℝ] ℝ).contDiff.comp (hf i hi)).differentiable (by simp) x
    have hdi : ∀ i ∈ s, DifferentiableAt ℝ (fun y ↦ a i * f i y m) x := fun i hi ↦
      (differentiableAt_const (a i)).mul (hfi i hi)
    rw [heq, fderiv_fun_sum hdi, sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [fderiv_const_mul (hfi i hi), smul_apply, smul_eq_mul]
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [← Finset.mul_sum]
  have := hdiv i hi x
  rw [spatialDiv_apply] at this
  rw [this, mul_zero]

private lemma gram_schmidt_step {v : ℕ → Vec3 → Vec3}
    (hv_prop : ∀ k, ContDiff ℝ ∞ (v k) ∧ HasCompactSupport (v k) ∧ ∀ x, spatialDiv (v k) x = 0)
    (hv_inf : ∀ (S : Submodule ℝ (Vec3 → Vec3)), FiniteDimensional ℝ S → ∃ k, v k ∉ S) :
    ∃ e : ℕ → Vec3 → Vec3,
      (∀ n, ContDiff ℝ ∞ (e n) ∧ HasCompactSupport (e n) ∧ ∀ x, spatialDiv (e n) x = 0) ∧
      (∀ i j, ∫ x, ⟪e i x, e j x⟫ = if i = j then 1 else 0) ∧
      (∀ k, v k ∈ Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ e j.1)) := by
  classical
  -- Construct `e : ℕ → Vec3 → Vec3` recursively via strong recursion on `n`.
  -- Package the invariant at stage `n` as a finite list `Fin n → Vec3 → Vec3`.
  let Valid : (n : ℕ) → (Fin n → Vec3 → Vec3) → Prop := fun n f ↦
    (∀ i : Fin n, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧ ∀ x, spatialDiv (f i) x = 0) ∧
    (∀ i j : Fin n, ∫ x, ⟪f i x, f j x⟫ = if i = j then 1 else 0) ∧
    (∀ k : ℕ, k < n → v k ∈ Submodule.span ℝ (Set.range f))
  have hstep : ∀ (n : ℕ) (f : Fin n → Vec3 → Vec3), Valid n f →
      ∃ g : Vec3 → Vec3, Valid (n + 1) (Fin.snoc f g) := by
    intro n f ⟨hf_prop, hf_orth, hf_span⟩
    let S : Submodule ℝ (Vec3 → Vec3) := Submodule.span ℝ (Set.range f)
    have hS_fd : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    have hex : ∃ k, v k ∉ S := hv_inf S hS_fd
    let k₀ : ℕ := Nat.find hex
    have hk₀_not : v k₀ ∉ S := Nat.find_spec hex
    have hk₀_min : ∀ k < k₀, v k ∈ S := fun k hk ↦ by
      by_contra h; exact Nat.find_min hex hk h
    let c : Fin n → ℝ := fun i ↦ ∫ x, ⟪v k₀ x, f i x⟫
    let r : Vec3 → Vec3 := fun x ↦ v k₀ x - ∑ i : Fin n, c i • f i x
    have hr_cd : ContDiff ℝ ∞ r :=
      (hv_prop k₀).1.sub (contDiff_finset_sum_smul Finset.univ c f fun i _ ↦ (hf_prop i).1)
    have hr_cs : HasCompactSupport r :=
      (hv_prop k₀).2.1.sub
        (hasCompactSupport_finset_sum_smul Finset.univ c f fun i _ ↦ (hf_prop i).2.1)
    have hr_div : ∀ x, spatialDiv r x = 0 := fun x ↦ by
      have h2 := spatialDiv_finset_sum_smul Finset.univ c f (fun i _ ↦ (hf_prop i).1)
        (fun i _ ↦ (hf_prop i).2.2) x
      rw [spatialDiv_apply]
      have hsub : ∀ m : Fin 3,
          fderiv ℝ (fun y ↦ r y m) x (single m 1) =
            fderiv ℝ (fun y ↦ v k₀ y m) x (single m 1) -
              fderiv ℝ (fun y ↦ (∑ i : Fin n, c i • f i y) m) x (single m 1) := fun m ↦ by
        have hf1 : DifferentiableAt ℝ (fun y ↦ v k₀ y m) x :=
          ((proj m : Vec3 →L[ℝ] ℝ).contDiff.comp (hv_prop k₀).1).differentiable (by simp) x
        have hf2 : DifferentiableAt ℝ (fun y ↦ (∑ i : Fin n, c i • f i y) m) x :=
          ((proj m : Vec3 →L[ℝ] ℝ).contDiff.comp
            (contDiff_finset_sum_smul Finset.univ c f fun i _ ↦ (hf_prop i).1)).differentiable
            (by simp) x
        have : (fun y ↦ r y m) = fun y ↦ v k₀ y m - (∑ i : Fin n, c i • f i y) m := by
          funext y; simp [r]
        rw [this, fderiv_fun_sub hf1 hf2, sub_apply]
      simp_rw [hsub, Finset.sum_sub_distrib]
      rw [← spatialDiv_apply, ← spatialDiv_apply, (hv_prop k₀).2.2 x, h2, sub_zero]
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply hk₀_not
      have hvk : v k₀ = ∑ i : Fin n, c i • f i := by
        funext x
        have := congr_fun hr0 x
        simp only [r, Pi.zero_apply, sub_eq_zero] at this
        simpa [Finset.sum_apply] using this
      rw [hvk]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have hnr_pos : 0 < ∫ x, ‖r x‖ ^ 2 :=
      integral_inner_self_pos_of_ne_zero hr_cd.continuous hr_cs hr_ne
    let normr : ℝ := Real.sqrt (∫ x, ‖r x‖ ^ 2)
    have hnormr_pos : 0 < normr := Real.sqrt_pos.mpr hnr_pos
    let g : Vec3 → Vec3 := fun x ↦ normr⁻¹ • r x
    have hg_prop : ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x, spatialDiv g x = 0 := by
      refine ⟨hr_cd.const_smul normr⁻¹,
        hr_cs.comp_left (g := (normr⁻¹ • ·)) (smul_zero _), fun x ↦ ?_⟩
      rw [spatialDiv_apply]
      have hsm : ∀ m : Fin 3, fderiv ℝ (fun y ↦ g y m) x (single m 1) =
          normr⁻¹ * fderiv ℝ (fun y ↦ r y m) x (single m 1) := fun m ↦ by
        have hrm : DifferentiableAt ℝ (fun y ↦ r y m) x :=
          ((proj m : Vec3 →L[ℝ] ℝ).contDiff.comp hr_cd).differentiable (by simp) x
        have : (fun y ↦ g y m) = fun y ↦ normr⁻¹ * r y m := by funext y; simp [g]
        rw [this, fderiv_const_mul hrm, smul_apply, smul_eq_mul]
      simp_rw [hsm, ← Finset.mul_sum, ← spatialDiv_apply, hr_div x, mul_zero]
    have hr_orth : ∀ i : Fin n, ∫ x, ⟪r x, f i x⟫ = 0 := fun i ↦ by
      have hint1 : Integrable (fun x ↦ ⟪v k₀ x, f i x⟫) volume :=
        integrable_inner_of_contDiff_cs (hv_prop k₀).1.continuous (hv_prop k₀).2.1
          (hf_prop i).1.continuous
      have hint2 : ∀ j : Fin n, Integrable (fun x ↦ c j * ⟪f j x, f i x⟫) volume := fun j ↦
        (integrable_inner_of_contDiff_cs (hf_prop j).1.continuous (hf_prop j).2.1
          (hf_prop i).1.continuous).const_mul (c j)
      have hpt : (fun x ↦ ⟪r x, f i x⟫) =
          fun x ↦ ⟪v k₀ x, f i x⟫ - ∑ j : Fin n, c j * ⟪f j x, f i x⟫ := funext fun x ↦ by
        simp only [r, inner_sub_left, sum_inner, real_inner_smul_left]
      rw [hpt, integral_sub hint1 (integrable_finsetSum _ fun j _ ↦ hint2 j),
        integral_finsetSum _ fun j _ ↦ hint2 j]
      simp [c, integral_const_mul, hf_orth _ i]
    have hg_norm : ∫ x, ⟪g x, g x⟫ = 1 := by
      have hpt : (fun x ↦ ⟪g x, g x⟫) = fun x ↦ (normr ^ 2)⁻¹ * ‖r x‖ ^ 2 := funext fun x ↦ by
        rw [real_inner_self_eq_norm_sq, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnormr_pos.le), mul_pow, inv_pow]
      rw [hpt, integral_const_mul, Real.sq_sqrt hnr_pos.le, inv_mul_cancel₀ hnr_pos.ne']
    have hg_orth : ∀ i : Fin n, ∫ x, ⟪g x, f i x⟫ = 0 := fun i ↦ by
      have hpt : (fun x ↦ ⟪g x, f i x⟫) = fun x ↦ normr⁻¹ * ⟪r x, f i x⟫ := funext fun x ↦ by
        simp [g, real_inner_smul_left]
      rw [hpt, integral_const_mul, hr_orth i, mul_zero]
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.snoc_last] using hg_prop
      · simpa only [Fin.snoc_castSucc] using hf_prop j
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.snoc_last, ↓reduceIte]; exact hg_norm
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne', ↓reduceIte]
          exact hg_orth j'
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last i').ne, ↓reduceIte]
          simpa only [real_inner_comm] using hg_orth i'
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]; exact hf_orth i' j'
    · intro k hk
      let S' : Submodule ℝ (Vec3 → Vec3) := Submodule.span ℝ (Set.range (Fin.snoc f g))
      have hS_le : S ≤ S' := Submodule.span_mono fun y ⟨i, hi⟩ ↦
        ⟨i.castSucc, by simpa only [Fin.snoc_castSucc] using hi⟩
      have hvk₀_mem : v k₀ ∈ S' := by
        have h1 : v k₀ = normr • g + ∑ i : Fin n, c i • f i := by
          funext x
          simp only [g, r, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
            smul_inv_smul₀ hnormr_pos.ne', sub_add_cancel]
        rw [h1]
        refine Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last n, by simp⟩))
          (Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc, by simp⟩))
      by_cases hkn : k < n
      · exact hS_le (hf_span k hkn)
      · have hkeq : k = n := by omega
        subst k
        have hk₀_ge : n ≤ k₀ := by
          by_contra hlt; push Not at hlt; exact hk₀_not (hf_span k₀ hlt)
        rcases hk₀_ge.eq_or_lt with heq | hlt
        · exact (congrArg (fun j ↦ v j ∈ S') heq).mpr hvk₀_mem
        · exact hS_le (hk₀_min n hlt)
  -- Build the tower of finite orthonormal tuples inductively.
  let tower : (n : ℕ) → {f : Fin n → Vec3 → Vec3 // Valid n f} := fun n ↦
    Nat.rec ⟨Fin.elim0,
        ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩⟩
      (fun m rec ↦ ⟨Fin.snoc rec.1 (Classical.choose (hstep m rec.1 rec.2)),
        Classical.choose_spec (hstep m rec.1 rec.2)⟩) n
  have htower_agree : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (tower n).1 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = (tower m).1 i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      have hlt : i.1 < k := lt_of_lt_of_le i.2 hmk
      change Fin.snoc (α := fun _ ↦ Vec3 → Vec3) (tower k).1 _ (Fin.castSucc ⟨i.1, hlt⟩) = _
      rw [Fin.snoc_castSucc]
      exact ih i
  let e : ℕ → Vec3 → Vec3 := fun n ↦ (tower (n + 1)).1 (Fin.last n)
  have he_eq : ∀ {n : ℕ} (i : Fin n), (tower n).1 i = e i.1 := fun {n} i ↦ by
    have h1 := htower_agree (Nat.succ_le_of_lt i.2) (Fin.last i.1)
    simpa [e] using h1
  refine ⟨e, fun n ↦ (tower (n + 1)).2.1 (Fin.last n), fun i j ↦ ?_, fun k ↦ ?_⟩
  · let N := max i j + 1
    have hi : i < N := by omega
    have hj : j < N := by omega
    have h := (tower N).2.2.1 ⟨i, hi⟩ ⟨j, hj⟩
    rw [he_eq ⟨i, hi⟩, he_eq ⟨j, hj⟩] at h
    simpa [Fin.ext_iff] using h
  · have h := (tower (k + 1)).2.2.2 k (Nat.lt_succ_self k)
    have hr : Set.range (tower (k + 1)).1 = Set.range (fun j : Fin (k + 1) ↦ e j.1) := by
      ext y; simp [he_eq]
    rwa [hr] at h

/-- **Smooth compactly supported solenoidal orthonormal basis of $L^2_\sigma(\mathbb{R}^3)$**:
there exists a sequence $e_k \in C_{c,\sigma}^\infty(\mathbb{R}^3; \mathbb{R}^3)$ which is
$L^2$-orthonormal, complete in $L^2_\sigma(\mathbb{R}^3)$, and whose finite linear combinations are
$C^1$-dense in $C_{c,\sigma}^\infty(\mathbb{R}^3; \mathbb{R}^3)$ with controlled ball support. -/
theorem exists_solenoidal_orthonormal_basis :
    ∃ e : ℕ → Vec3 → Vec3,
      (∀ k, ContDiff ℝ ∞ (e k) ∧ HasCompactSupport (e k) ∧ ∀ x, spatialDiv (e k) x = 0) ∧
      (∀ j k, ∫ x, ⟪e j x, e k x⟫ = if j = k then 1 else 0) ∧
      (∀ (w : Vec3 → Vec3), MemLp w 2 volume → IsDistributionalDivFreeOn Set.univ w →
        Tendsto (fun m ↦ ∫ x, ‖w x - ∑ k ∈ Finset.range m, (∫ y, ⟪w y, e k y⟫) • e k x‖ ^ 2)
          atTop (𝓝 0)) ∧
      (∀ (N : ℕ) (w : Vec3 → Vec3), ContDiff ℝ ∞ w → HasCompactSupport w →
        tsupport w ⊆ unitBall ((N : ℝ) + 1) → (∀ x, spatialDiv w x = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (a : Fin K → ℝ),
          (∀ x, x ∉ unitBall ((N : ℝ) + 1) → ∑ k : Fin K, a k • e k x = 0) ∧
          (∀ x, ‖(∑ k : Fin K, a k • e k x) - w x‖ ≤ ε) ∧
          (∀ x i j, |∇ (fun y ↦ (∑ k : Fin K, a k • e k y) i) x j - ∇ (fun y ↦ w y i) x j| ≤
            ε)) := by
  classical
  choose v_ball hv_ball_prop hv_ball_dense using exists_countable_dense_solenoidal_on_ball
  obtain ⟨w_inf, hw_inf_prop, hw_inf_not_fd⟩ := exists_infinite_independent_solenoidal
  let v : ℕ → Vec3 → Vec3 := fun n ↦
    if n % 2 = 0 then w_inf (n / 2)
    else let p := Nat.unpair (n / 2); v_ball p.1 p.2
  have hv_prop : ∀ k, ContDiff ℝ ∞ (v k) ∧ HasCompactSupport (v k) ∧ ∀ x, spatialDiv (v k) x = 0 :=
    fun k ↦ by
      dsimp only [v]; split_ifs
      · exact hw_inf_prop _
      · exact ⟨(hv_ball_prop _ _).1, (hv_ball_prop _ _).2.1, (hv_ball_prop _ _).2.2.2⟩
  have hv_inf : ∀ (S : Submodule ℝ (Vec3 → Vec3)), FiniteDimensional ℝ S → ∃ k, v k ∉ S := by
    intro S hS
    obtain ⟨m, hm⟩ := hw_inf_not_fd S hS
    refine ⟨2 * m, ?_⟩
    simpa [v] using hm
  obtain ⟨e, he_prop, he_orth, he_span⟩ := gram_schmidt_step hv_prop hv_inf
  have he_density : ∀ (N : ℕ) (w : Vec3 → Vec3), ContDiff ℝ ∞ w → HasCompactSupport w →
      tsupport w ⊆ unitBall ((N : ℝ) + 1) → (∀ x, spatialDiv w x = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (a : Fin K → ℝ),
        (∀ x, x ∉ unitBall ((N : ℝ) + 1) → ∑ k : Fin K, a k • e k x = 0) ∧
        (∀ x, ‖(∑ k : Fin K, a k • e k x) - w x‖ ≤ ε) ∧
        (∀ x i j, |∇ (fun y ↦ (∑ k : Fin K, a k • e k y) i) x j - ∇ (fun y ↦ w y i) x j| ≤
          ε) := by
    intro N w hw hw_cs hw_sub hw_div ε hε
    obtain ⟨m, hm1, hm2⟩ := hv_ball_dense N w hw hw_cs hw_sub hw_div ε hε
    let idx : ℕ := 2 * Nat.pair N m + 1
    have hv_idx : v idx = v_ball N m := by
      simp [v, idx, Nat.add_mod, Nat.mul_add_div, Nat.unpair_pair]
    have hmem : v_ball N m ∈ Submodule.span ℝ (Set.range fun j : Fin (idx + 1) ↦ e j.1) :=
      hv_idx ▸ he_span idx
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨a, ha⟩ := hmem
    have ha_pt : ∀ x, ∑ k : Fin (idx + 1), a k • e k x = v_ball N m x := fun x ↦ by
      have := congr_fun ha x
      simpa [Finset.sum_apply] using this
    refine ⟨idx + 1, a, fun x hx ↦ ?_, fun x ↦ by simpa [ha_pt x] using hm1 x, fun x i j ↦ ?_⟩
    · rw [ha_pt x]
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((hv_ball_prop N m).2.2.1 hm)
    · have hfeq : (fun y ↦ (∑ k : Fin (idx + 1), a k • e k y) i) = fun y ↦ v_ball N m y i :=
        funext fun y ↦ congr_arg (fun u : Vec3 ↦ u i) (ha_pt y)
      rw [hfeq]
      exact hm2 x i j
  refine ⟨e, he_prop, he_orth, ?_, he_density⟩
  -- Prove L²-completeness in L²_σ(ℝ³) via DivCurlLiouville.
  intro w hw_lp hw_div
  let eLp : ℕ → Lp Vec3 2 volume := fun k ↦
    ((he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1).toLp (e k)
  have heLp_coe : ∀ k, (eLp k : Vec3 → Vec3) =ᵐ[volume] e k := fun k ↦
    ((he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1).coeFn_toLp
  have hinner_e : ∀ (u : Lp Vec3 2 volume) (k : ℕ),
      ⟪u, eLp k⟫ = ∫ x, ⟪u x, e k x⟫ := fun u k ↦ by
    rw [L2.inner_def]
    exact integral_congr_ae ((heLp_coe k).mono fun x hx ↦ by simp [hx, real_inner_comm])
  have heLp_orth : Orthonormal ℝ eLp := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner_e (eLp i) j]
    exact (integral_congr_ae ((heLp_coe i).mono fun x hx ↦ by rw [hx])).trans (he_orth i j)
  let wLp : Lp Vec3 2 volume := hw_lp.toLp w
  let Ksub : Submodule ℝ (Lp Vec3 2 volume) := (Submodule.span ℝ (Set.range eLp)).topologicalClosure
  have : Ksub.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (K := Ksub)
  let rLp : Lp Vec3 2 volume := wLp - Ksub.starProjection wLp
  have hr_orth_K : rLp ∈ Ksubᗮ := Submodule.sub_starProjection_mem_orthogonal wLp
  have hr_orth_e : ∀ k, ∫ x, ⟪rLp x, e k x⟫ = 0 := fun k ↦ by
    have hmem : eLp k ∈ Ksub :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self k))
    have := hr_orth_K (eLp k) hmem
    rwa [real_inner_comm, hinner_e rLp k] at this
  -- Every compactly supported smooth solenoidal vector field pairs to 0 with rLp.
  have hr_orth_sol : ∀ (u : Vec3 → Vec3), ContDiff ℝ ∞ u → HasCompactSupport u →
      (∀ x, spatialDiv u x = 0) → ∫ x, ⟪rLp x, u x⟫ = 0 := by
    intro u hu hu_cs hu_div
    obtain ⟨R, hR⟩ := hu_cs.isBounded.subset_ball (0 : Vec3)
    let N : ℕ := ⌈max R 0⌉₊
    have hu_sub : tsupport u ⊆ unitBall ((N : ℝ) + 1) := by
      refine hR.trans (ball_subset_ball ?_)
      have : max R 0 ≤ N := Nat.le_ceil _
      linarith [le_max_left R 0]
    have hzero : |∫ x, ⟪rLp x, u x⟫| ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      let M : ℝ := (∫ x in unitBall ((N : ℝ) + 1), ‖rLp x‖) + 1
      have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
        (setIntegral_nonneg (by rw [unitBall_def]; exact (isOpen_euclidBall _ _).measurableSet)
          fun _ _ ↦ norm_nonneg _) zero_lt_one
      obtain ⟨K, a, hg_supp, hg_close, _⟩ :=
        he_density N u hu hu_cs hu_sub hu_div (δ / M) (div_pos hδ hM_pos)
      let g : Vec3 → Vec3 := fun x ↦ ∑ k : Fin K, a k • e k x
      have hrg : ∫ x, ⟪rLp x, g x⟫ = 0 := by
        have hint : ∀ k : Fin K, Integrable (fun x ↦ a k * ⟪rLp x, e k x⟫) volume := fun k ↦
          ((Lp.memLp rLp).integrable_inner
            ((he_prop k).1.continuous.memLp_of_hasCompactSupport (he_prop k).2.1)).const_mul (a k)
        have hpt : (fun x ↦ ⟪rLp x, g x⟫) = fun x ↦ ∑ k : Fin K, a k * ⟪rLp x, e k x⟫ :=
          funext fun x ↦ by simp [g, inner_sum, real_inner_smul_right]
        rw [hpt, integral_finsetSum _ fun k _ ↦ hint k]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hr_orth_e k, mul_zero]
      have hint_u : Integrable (fun x ↦ ⟪rLp x, u x⟫) volume :=
        (Lp.memLp rLp).integrable_inner (hu.continuous.memLp_of_hasCompactSupport hu_cs)
      have hint_g : Integrable (fun x ↦ ⟪rLp x, g x⟫) volume :=
        (Lp.memLp rLp).integrable_inner
          ((contDiff_finset_sum_smul Finset.univ a (fun k : Fin K ↦ e k.1)
            fun k _ ↦ (he_prop k).1).continuous.memLp_of_hasCompactSupport
            (hasCompactSupport_finset_sum_smul Finset.univ a (fun k : Fin K ↦ e k.1)
              fun k _ ↦ (he_prop k).2.1))
      have hdiff : ∫ x, ⟪rLp x, u x⟫ = ∫ x in unitBall ((N : ℝ) + 1), ⟪rLp x, u x - g x⟫ := by
        rw [show ∫ x, ⟪rLp x, u x⟫ = ∫ x, (⟪rLp x, u x⟫ - ⟪rLp x, g x⟫) by
            rw [integral_sub hint_u hint_g, hrg, sub_zero],
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := unitBall ((N : ℝ) + 1))]
        · refine setIntegral_congr_fun
            (by rw [unitBall_def]; exact (isOpen_euclidBall _ _).measurableSet)
            fun x _ ↦ (inner_sub_right _ _ _).symm
        · intro x hx
          have hux : u x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hu_sub hm)
          have hgx : g x = 0 := hg_supp x hx
          simp [hux, hgx]
      rw [hdiff]
      have hr_int_ball : IntegrableOn (fun x ↦ ‖rLp x‖) (unitBall ((N : ℝ) + 1)) volume := by
        have : IsFiniteMeasure (volume.restrict (unitBall ((N : ℝ) + 1))) := by
          rw [unitBall_def, euclidBall_def]; exact isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
        exact ((Lp.memLp rLp).restrict _).integrable one_le_two |>.norm
      calc |∫ x in unitBall ((N : ℝ) + 1), ⟪rLp x, u x - g x⟫|
          ≤ ∫ x in unitBall ((N : ℝ) + 1), ‖⟪rLp x, u x - g x⟫‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ x in unitBall ((N : ℝ) + 1), (δ / M) * ‖rLp x‖ := by
            refine integral_mono_ae
              ((hint_u.sub hint_g).integrableOn.norm.congr (Eventually.of_forall fun x ↦ by
                simp [inner_sub_right]))
              (hr_int_ball.const_mul (δ / M)) (Eventually.of_forall fun x ↦ ?_)
            calc ‖⟪rLp x, u x - g x⟫‖ ≤ ‖rLp x‖ * ‖u x - g x‖ := norm_inner_le_norm _ _
              _ = ‖rLp x‖ * ‖g x - u x‖ := by rw [norm_sub_rev]
              _ ≤ ‖rLp x‖ * (δ / M) := mul_le_mul_of_nonneg_left (hg_close x) (norm_nonneg _)
              _ = (δ / M) * ‖rLp x‖ := mul_comm _ _
        _ = (δ / M) * ∫ x in unitBall ((N : ℝ) + 1), ‖rLp x‖ := integral_const_mul _ _
        _ ≤ (δ / M) * M := mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith)
            (div_nonneg hδ.le hM_pos.le)
        _ = δ := div_mul_cancel₀ δ hM_pos.ne'
    exact abs_nonpos_iff.mp hzero
  -- Hence rLp is both distributionally curl-free and distributionally divergence-free!
  have hr_curl : IsDistributionalCurlFreeOn Set.univ rLp := by
    rw [isDistributionalCurlFreeOn_iff]
    refine ⟨((Lp.memLp rLp).locallyIntegrable one_le_two).locallyIntegrableOn _,
      fun Φ hΦ hΦ_cs _ ↦ ?_⟩
    rw [Measure.restrict_univ]
    exact hr_orth_sol (vecCurl Φ) (hΦ.vecCurl (by simp)) hΦ_cs.vecCurl
      (fun x ↦ spatialDiv_vecCurl_eq_zero (hΦ.of_le (by simp)) x)
  have hK_div : ∀ u ∈ Ksub, IsDistributionalDivFreeOn Set.univ (u : Vec3 → Vec3) := by
    intro u hu
    rw [isDistributionalDivFreeOn_iff]
    refine ⟨((Lp.memLp u).locallyIntegrable one_le_two).locallyIntegrableOn _,
      fun φ hφ hφ_cs _ ↦ ?_⟩
    rw [Measure.restrict_univ]
    have hgφ_lp : MemLp (∇ φ) 2 volume :=
      (hφ.gradient_right (m := ∞) (by simp)).continuous.memLp_of_hasCompactSupport hφ_cs.gradient
    let gφ : Lp Vec3 2 volume := hgφ_lp.toLp (∇ φ)
    have hinner_gφ : ∀ v : Lp Vec3 2 volume, ⟪v, gφ⟫ = ∫ x, ⟪v x, ∇ φ x⟫ := fun v ↦ by
      rw [L2.inner_def]
      exact integral_congr_ae (hgφ_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only [gφ]; rw [hx])
    rw [← hinner_gφ u]
    have hker : Submodule.span ℝ (Set.range eLp) ≤ (innerSL ℝ gφ).ker := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change ⟪gφ, eLp k⟫ = 0
      rw [real_inner_comm, hinner_gφ (eLp k)]
      have h1 : ∫ x, ⟪(eLp k : Vec3 → Vec3) x, ∇ φ x⟫ = ∫ x, ⟪e k x, ∇ φ x⟫ :=
        integral_congr_ae ((heLp_coe k).mono fun x hx ↦ by dsimp only; rw [hx])
      have h2 := (isDistributionalDivFreeOn_iff.mp
        (isDistributionalDivFreeOn_of_spatialDiv_eq_zero (he_prop k).1
          (he_prop k).2.2)).2 φ hφ hφ_cs (subset_univ _)
      rw [Measure.restrict_univ] at h2
      exact h1.trans h2
    have hcl : Ksub ≤ (innerSL ℝ gφ).ker :=
      Submodule.topologicalClosure_minimal _ hker
        (isClosed_eq (innerSL ℝ gφ).continuous continuous_const)
    have := hcl hu
    change ⟪gφ, u⟫ = 0 at this
    rwa [real_inner_comm] at this
  have hr_div : IsDistributionalDivFreeOn Set.univ rLp := by
    rw [isDistributionalDivFreeOn_iff]
    refine ⟨((Lp.memLp rLp).locallyIntegrable one_le_two).locallyIntegrableOn _,
      fun φ hφ hφ_cs _ ↦ ?_⟩
    rw [Measure.restrict_univ]
    have hproj_mem : Ksub.starProjection wLp ∈ Ksub := Ksub.starProjection_apply_mem wLp
    have hproj_div := (isDistributionalDivFreeOn_iff.mp
      (hK_div _ hproj_mem)).2 φ hφ hφ_cs (subset_univ _)
    rw [Measure.restrict_univ] at hproj_div
    have hw_div' := (isDistributionalDivFreeOn_iff.mp hw_div).2 φ hφ hφ_cs (subset_univ _)
    rw [Measure.restrict_univ] at hw_div'
    have hgrad_lp : MemLp (∇ φ) 2 volume :=
      (hφ.gradient_right (m := ∞) (by simp)).continuous.memLp_of_hasCompactSupport hφ_cs.gradient
    have hpt : (fun x ↦ ⟪rLp x, ∇ φ x⟫) =ᵐ[volume]
        fun x ↦ ⟪w x, ∇ φ x⟫ - ⟪(Ksub.starProjection wLp : Vec3 → Vec3) x, ∇ φ x⟫ := by
      filter_upwards [Lp.coeFn_sub wLp (Ksub.starProjection wLp), hw_lp.coeFn_toLp] with x hx1 hx2
      dsimp only [rLp, wLp] at *
      rw [hx1, Pi.sub_apply, hx2, inner_sub_left]
    rw [integral_congr_ae hpt,
      integral_sub (hw_lp.integrable_inner hgrad_lp)
        ((Lp.memLp (Ksub.starProjection wLp)).integrable_inner hgrad_lp),
      hw_div', hproj_div, sub_zero]
  -- Apply Liouville theorem: rLp = const a.e., and since rLp ∈ L²(ℝ³), const = 0!
  have hr_uloc : ∀ x₀ : Vec3,
      IntegrableOn (fun x ↦ ‖rLp x‖ ^ 2) (euclidBall x₀ 1) volume ∧
        (∫ x in euclidBall x₀ 1, ‖rLp x‖ ^ 2) ≤ ∫ x, ‖rLp x‖ ^ 2 := fun x₀ ↦
    ⟨(Lp.memLp rLp).norm.integrable_sq.integrableOn,
      setIntegral_le_integral (Lp.memLp rLp).norm.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)⟩
  obtain ⟨c, hc⟩ := exists_const_ae_eq_of_divFree_of_curlFree_of_ball_sq_le hr_div hr_curl hr_uloc
  have hc0 : c = 0 := by
    by_contra hne
    have hsq_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hmem_c : MemLp (Function.const Vec3 c) 2 volume := (Lp.memLp rLp).ae_eq hc
    have hint_c : Integrable (fun _ : Vec3 ↦ ‖c‖ ^ 2) volume := hmem_c.norm.integrable_sq
    have hfin : IsFiniteMeasure (volume : Measure Vec3) :=
      (integrable_const_iff.mp hint_c).resolve_left hsq_pos.ne'
    have hvol_lt : volume (Set.univ : Set Vec3) < ⊤ := hfin.measure_univ_lt_top
    have hb_pos : 0 < (volume (ball (0 : Vec3) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    let r : ℝ :=
      max 1 ((volume (Set.univ : Set Vec3)).toReal / (volume (ball (0 : Vec3) 1)).toReal + 1)
    have hr1 : 1 ≤ r := le_max_left _ _
    have hball_le : (volume (ball (0 : Vec3) r)).toReal ≤ (volume (Set.univ : Set Vec3)).toReal :=
      ENNReal.toReal_mono hvol_lt.ne (measure_mono (subset_univ _))
    have hball_eq : (volume (ball (0 : Vec3) r)).toReal =
        r ^ Module.finrank ℝ Vec3 * (volume (ball (0 : Vec3) 1)).toReal := by
      rw [Measure.addHaar_ball volume (0 : Vec3) (by linarith),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hdim : 1 ≤ Module.finrank ℝ Vec3 := by
      change 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)); simp
    have hr_le : r ≤ r ^ Module.finrank ℝ Vec3 := le_self_pow₀ hr1 (by omega)
    have hgt : (volume (Set.univ : Set Vec3)).toReal < r * (volume (ball (0 : Vec3) 1)).toReal := by
      have : (volume (Set.univ : Set Vec3)).toReal / (volume (ball (0 : Vec3) 1)).toReal < r :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      exact (div_lt_iff₀ hb_pos).mp this
    nlinarith
  have hr0 : rLp = 0 := by
    apply Lp.ext
    filter_upwards [hc, Lp.coeFn_zero Vec3 2 volume] with x hx1 hx2
    rw [hx1, hx2, Function.const_apply, hc0, Pi.zero_apply]
  have hw_mem_K : wLp ∈ Ksub := by
    have : wLp = Ksub.starProjection wLp := sub_eq_zero.mp hr0
    rw [this]; exact Ksub.starProjection_apply_mem wLp
  -- Now orthogonal projection of wLp onto span{e_0, ..., e_{m-1}} converges to wLp in L²!
  have hproj_conv : Tendsto (fun m ↦ ‖wLp - ∑ k ∈ Finset.range m, ⟪eLp k, wLp⟫ • eLp k‖ ^ 2)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcl : wLp ∈ closure (Submodule.span ℝ (Set.range eLp) : Set (Lp Vec3 2 volume)) := hw_mem_K
    obtain ⟨y, hy_span, hy_dist⟩ :=
      Metric.mem_closure_iff.mp hcl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
    obtain ⟨f, hf_eq⟩ := hy_span
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ k ∈ f.support, k < M :=
      ⟨(f.support.sup id) + 1, fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    let P_m : Lp Vec3 2 volume := ∑ k ∈ Finset.range m, ⟪eLp k, wLp⟫ • eLp k
    have hy_in : y ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ eLp j.1) := by
      rw [← hf_eq, Finsupp.sum]
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨k, (hM k hk).trans_le hm⟩, rfl⟩
    have horth_m : ∀ z ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ eLp j.1),
        ⟪wLp - P_m, z⟫ = 0 := by
      intro z hz
      rw [Submodule.mem_span_range_iff_exists_fun] at hz
      obtain ⟨b, rfl⟩ := hz
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_right, inner_sub_left, sum_inner]
      have hsum : ∑ k ∈ Finset.range m, ⟪⟪eLp k, wLp⟫ • eLp k, eLp j.1⟫ = ⟪wLp, eLp j.1⟫ := by
        simp [real_inner_smul_left, orthonormal_iff_ite.mp heLp_orth, Finset.mem_range.mpr j.2,
          real_inner_comm]
      rw [hsum, sub_self, mul_zero]
    have hPyth : ‖wLp - y‖ ^ 2 = ‖wLp - P_m‖ ^ 2 + ‖P_m - y‖ ^ 2 := by
      have hP_in : P_m ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ eLp j.1) := by
        refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩
      have hsplit : wLp - y = (wLp - P_m) + (P_m - y) := by abel
      rw [hsplit, norm_add_sq_real, horth_m (P_m - y) (Submodule.sub_mem _ hP_in hy_in),
        mul_zero, add_zero]
    have hle : ‖wLp - P_m‖ ^ 2 ≤ ‖wLp - y‖ ^ 2 := by linarith [sq_nonneg ‖P_m - y‖]
    have hlt : ‖wLp - y‖ ^ 2 < ε := by
      rw [← dist_eq_norm]
      calc dist wLp y ^ 2 < (Real.sqrt ε) ^ 2 :=
            pow_lt_pow_left₀ hy_dist dist_nonneg two_ne_zero
        _ = ε := Real.sq_sqrt hε.le
    exact hle.trans_lt hlt
  refine hproj_conv.congr fun m ↦ ?_
  have hnorm_sq : ‖wLp - ∑ k ∈ Finset.range m, ⟪eLp k, wLp⟫ • eLp k‖ ^ 2 =
      ∫ x, ‖((wLp - ∑ k ∈ Finset.range m, ⟪eLp k, wLp⟫ • eLp k : Lp Vec3 2 volume) : Vec3 → Vec3) x‖
        ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  rw [hnorm_sq]
  have hsum_ae : (∑ k ∈ Finset.range m, ⟪eLp k, wLp⟫ • eLp k : Lp Vec3 2 volume) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.range m, (∫ y, ⟪w y, e k y⟫) • e k x := by
    have h1 : ∀ k, (⟪eLp k, wLp⟫ • eLp k : Lp Vec3 2 volume) =ᵐ[volume]
        fun x ↦ (∫ y, ⟪w y, e k y⟫) • e k x := fun k ↦ by
      have hcoef : ⟪eLp k, wLp⟫ = ∫ y, ⟪w y, e k y⟫ := by
        rw [real_inner_comm, hinner_e wLp k]
        exact integral_congr_ae (hw_lp.coeFn_toLp.mono fun y hy ↦ by dsimp only [wLp]; rw [hy])
      filter_upwards [Lp.coeFn_smul ⟪eLp k, wLp⟫ (eLp k), heLp_coe k] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, hcoef]
    filter_upwards [Lp.coeFn_finsetSum (Finset.range m) (fun k ↦ ⟪eLp k, wLp⟫ • eLp k),
      ae_all_iff.mpr h1] with x hx1 hx2
    rw [hx1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hx2 k
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub wLp (∑ k ∈ Finset.range m, ⟪eLp k, wLp⟫ • eLp k),
    hw_lp.coeFn_toLp, hsum_ae] with x hx1 hx2 hx3
  dsimp only [wLp] at *
  simp only [hx1, hx2, hx3, Pi.sub_apply]

/-! ### Countable $C^1$-dense scalar test functions -/

/-- Countable $C^1$-dense family of smooth compactly supported scalar test functions on
$\mathbb{R}^3$ with controlled ball support. -/
theorem exists_countable_dense_scalar_test :
    ∃ φ : ℕ → Vec3 → ℝ,
      (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n)) ∧
      ∀ (N : ℕ) (ψ : Vec3 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ unitBall ((N : ℝ) + 1) →
        ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
          (∀ x, x ∉ unitBall ((N : ℝ) + 1) → φ n x = 0) ∧
          (∀ x, |φ n x - ψ x| ≤ ε) ∧
          (∀ x, ‖∇ (φ n) x - ∇ ψ x‖ ≤ ε) := by
  classical
  have hball : ∀ N : ℕ, ∃ v : ℕ → Vec3 → ℝ,
      (∀ m, ContDiff ℝ ∞ (v m) ∧ HasCompactSupport (v m) ∧
        tsupport (v m) ⊆ unitBall ((N : ℝ) + 1)) ∧
      ∀ (ψ : Vec3 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ unitBall ((N : ℝ) + 1) →
        ∀ ε : ℝ, 0 < ε → ∃ m : ℕ,
          (∀ x, |v m x - ψ x| ≤ ε) ∧ (∀ x, ‖∇ (v m) x - ∇ ψ x‖ ≤ ε) := by
    intro N
    let K : Set Vec3 := closedBall (0 : Vec3) ((N : ℝ) + 1)
    have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 _)
    let Y := C(K, ℝ × Vec3)
    let jet : (Vec3 → ℝ) → Y := fun ψ ↦
      if hψ : ContDiff ℝ ∞ ψ then
        ⟨fun x ↦ (ψ x.1, ∇ ψ x.1),
          Continuous.prodMk (hψ.continuous.comp continuous_subtype_val)
            ((hψ.gradient_right (m := ∞) (by simp)).continuous.comp continuous_subtype_val)⟩
      else 0
    let P : (Vec3 → ℝ) → Prop := fun ψ ↦
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ unitBall ((N : ℝ) + 1)
    let S : Set Y := jet '' {ψ | P ψ}
    have hS_ne : S.Nonempty := ⟨jet 0, 0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, rfl⟩
    have hS_sep : TopologicalSpace.IsSeparable S := TopologicalSpace.IsSeparable.of_subtype S
    obtain ⟨D, hD_sub, hD_count, hD_dense⟩ := hS_sep.exists_countable_dense_subset
    have hD_ne : D.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h; subst h
      obtain ⟨y, hyS⟩ := hS_ne
      have := hD_dense hyS; simp at this
    obtain ⟨seq, hseq_range⟩ := hD_count.exists_eq_range hD_ne
    choose v hvP hv_eq using fun m ↦ hD_sub (hseq_range ▸ Set.mem_range_self m)
    refine ⟨v, hvP, fun ψ hψ hψ_cs hψ_sub ε hε ↦ ?_⟩
    obtain ⟨y, hy_ball, hyD⟩ := (mem_closure_iff_nhds.mp
      (hD_dense ⟨ψ, ⟨hψ, hψ_cs, hψ_sub⟩, rfl⟩)) _ (Metric.ball_mem_nhds _ hε)
    rw [hseq_range] at hyD; obtain ⟨m, rfl⟩ := hyD
    refine ⟨m, fun x ↦ ?_, fun x ↦ ?_⟩
    · by_cases hx : x ∈ K
      · have hdist : dist (seq m ⟨x, hx⟩) (jet ψ ⟨x, hx⟩) < ε :=
          (ContinuousMap.dist_apply_le_dist ⟨x, hx⟩).trans_lt (Metric.mem_ball.mp hy_ball)
        have h1 : (seq m ⟨x, hx⟩).1 = v m x := by
          rw [← hv_eq m]; simp only [jet, (hvP m).1, ↓reduceDIte]; rfl
        have h2 : (jet ψ ⟨x, hx⟩).1 = ψ x := by
          simp only [jet, hψ, ↓reduceDIte]; rfl
        have hfst : dist (v m x) (ψ x) ≤ dist (seq m ⟨x, hx⟩) (jet ψ ⟨x, hx⟩) := by
          rw [← h1, ← h2, Prod.dist_eq]; exact le_max_left _ _
        rw [Real.dist_eq] at hfst
        exact hfst.trans hdist.le
      · have hx1 : x ∉ tsupport (v m) := fun hm ↦
          hx (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp ((hvP m).2.2 hm)).le)
        have hx2 : x ∉ tsupport ψ := fun hm ↦
          hx (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp (hψ_sub hm)).le)
        rw [image_eq_zero_of_notMem_tsupport hx1, image_eq_zero_of_notMem_tsupport hx2,
          sub_self, abs_zero]
        exact hε.le
    · by_cases hx : x ∈ K
      · have hdist : dist (seq m ⟨x, hx⟩) (jet ψ ⟨x, hx⟩) < ε :=
          (ContinuousMap.dist_apply_le_dist ⟨x, hx⟩).trans_lt (Metric.mem_ball.mp hy_ball)
        have h1 : (seq m ⟨x, hx⟩).2 = ∇ (v m) x := by
          rw [← hv_eq m]; simp only [jet, (hvP m).1, ↓reduceDIte]; rfl
        have h2 : (jet ψ ⟨x, hx⟩).2 = ∇ ψ x := by
          simp only [jet, hψ, ↓reduceDIte]; rfl
        have hsnd : dist (∇ (v m) x) (∇ ψ x) ≤ dist (seq m ⟨x, hx⟩) (jet ψ ⟨x, hx⟩) := by
          rw [← h1, ← h2, Prod.dist_eq]; exact le_max_right _ _
        rw [dist_eq_norm] at hsnd
        exact hsnd.trans hdist.le
      · have hx1 : x ∉ tsupport (v m) := fun hm ↦
          hx (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp ((hvP m).2.2 hm)).le)
        have hx2 : x ∉ tsupport ψ := fun hm ↦
          hx (mem_closedBall_zero_iff.mpr (mem_unitBall_iff.mp (hψ_sub hm)).le)
        rw [TauCeti.gradient_of_notMem_tsupport hx1, TauCeti.gradient_of_notMem_tsupport hx2,
          sub_self, norm_zero]
        exact hε.le
  choose v hv_prop hv_dense using hball
  let φ : ℕ → Vec3 → ℝ := fun n ↦ let p := Nat.unpair n; v p.1 p.2
  refine ⟨φ, fun n ↦ ⟨(hv_prop _ _).1, (hv_prop _ _).2.1⟩, fun N ψ hψ hψ_cs hψ_sub ε hε ↦ ?_⟩
  obtain ⟨m, hm1, hm2⟩ := hv_dense N ψ hψ hψ_cs hψ_sub ε hε
  refine ⟨Nat.pair N m, ?_, ?_, ?_⟩
  · intro x hx
    have : φ (Nat.pair N m) = v N m := by simp [φ, Nat.unpair_pair]
    rw [this]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((hv_prop N m).2.2 hm)
  · simpa [φ, Nat.unpair_pair] using hm1
  · simpa [φ, Nat.unpair_pair] using hm2

end IncompressibleNavierStokes

end
