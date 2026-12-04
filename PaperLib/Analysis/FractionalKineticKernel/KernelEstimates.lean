module

public import PaperLib.Analysis.FractionalKineticKernel.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Mixed Kinetic Derivatives, Hou--Zhang Majorant, Integrability, and Base Cases

On Euclidean phase space $\mathbb{R}^d \times \mathbb{R}^d$ ($d \ge 1$), this module develops
the mixed spatial-velocity iterated Fr\'echet calculus $D_x^m D_v^n$, the anisotropic
Hou--Zhang pointwise derivative majorant and canonical hypothesis
(`HouZhangKernelEstimateHypothesis`), unconditional tube integrability and sharpness of the
weighted majorant (`integrable_weighted_houZhangMajorant` for $l_1 + l_2 < \alpha$ and
`not_integrable_houZhangMajorant_of_le` for $l_1 + l_2 \ge \alpha$), and the unconditional
$\alpha = 2$ Kolmogorov Gaussian verification (`houZhangKernelEstimateHypothesis_two`) under
standard Lean axioms.

## Main declarations

* `FractionalKineticKernel.mixedIteratedFDeriv`,
  `FractionalKineticKernel.norm_mixedIteratedFDeriv_le_iteratedFDeriv`,
  `FractionalKineticKernel.norm_iteratedFDeriv_le_sum_mixedIteratedFDeriv`,
  `FractionalKineticKernel.mixedIteratedFDeriv_kineticHeatKernel_scaling`.
* `FractionalKineticKernel.japaneseBracketProd`, `FractionalKineticKernel.kineticSegmentDist`,
  `FractionalKineticKernel.houZhangMajorant`,
  `FractionalKineticKernel.HouZhangKernelEstimateHypothesis`.
* `FractionalKineticKernel.integrable_weighted_houZhangMajorant`,
  `FractionalKineticKernel.integrable_houZhangMajorant`,
  `FractionalKineticKernel.not_integrable_houZhangMajorant_of_le`.
* `FractionalKineticKernel.houZhangKernelEstimateHypothesis_two`.
-/

public section
noncomputable section
namespace FractionalKineticKernel

open Filter MeasureTheory Metric Module Real Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Mixed Spatial-Velocity Iterated Fréchet Derivatives -/

section MixedDerivatives

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The mixed $(m, n)$-order iterated Fréchet derivative $D_x^m D_v^n f(x, v)$ of
$f : E_1 \times E_2 \to F$. -/
def mixedIteratedFDeriv (m n : ℕ) (f : E₁ × E₂ → F) (x : E₁) (v : E₂) :
    E₁ [×m]→L[ℝ] (E₂ [×n]→L[ℝ] F) :=
  iteratedFDeriv ℝ m (fun y : E₁ ↦ iteratedFDeriv ℝ n (fun u : E₂ ↦ f (y, u)) v) x

theorem mixedIteratedFDeriv_def (m n : ℕ) (f : E₁ × E₂ → F) (x : E₁) (v : E₂) :
    mixedIteratedFDeriv m n f x v =
      iteratedFDeriv ℝ m (fun y : E₁ ↦ iteratedFDeriv ℝ n (fun u : E₂ ↦ f (y, u)) v) x := by rfl

@[simp, grind =]
theorem norm_mixedIteratedFDeriv_zero_left (n : ℕ) (f : E₁ × E₂ → F) (x : E₁) (v : E₂) :
    ‖mixedIteratedFDeriv 0 n f x v‖ = ‖iteratedFDeriv ℝ n (fun u : E₂ ↦ f (x, u)) v‖ := by
  rw [mixedIteratedFDeriv_def, norm_iteratedFDeriv_zero]

@[simp, grind =]
theorem norm_mixedIteratedFDeriv_zero_right (m : ℕ) (f : E₁ × E₂ → F) (x : E₁) (v : E₂) :
    ‖mixedIteratedFDeriv m 0 f x v‖ = ‖iteratedFDeriv ℝ m (fun y : E₁ ↦ f (y, v)) x‖ := by
  rw [mixedIteratedFDeriv_def, show (fun y : E₁ ↦ iteratedFDeriv ℝ 0 (fun u : E₂ ↦ f (y, u)) v) =
    (continuousMultilinearCurryFin0 ℝ E₂ F).symm ∘ (fun y : E₁ ↦ f (y, v)) by
      funext y; ext w; simp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]

theorem norm_mixedIteratedFDeriv_zero_zero (f : E₁ × E₂ → F) (x : E₁) (v : E₂) :
    ‖mixedIteratedFDeriv 0 0 f x v‖ = ‖f (x, v)‖ := by simp

@[simp, grind =]
theorem mixedIteratedFDeriv_zero_zero_apply
    (f : E₁ × E₂ → F) (x : E₁) (v : E₂) (dx : Fin 0 → E₁) (dv : Fin 0 → E₂) :
    mixedIteratedFDeriv 0 0 f x v dx dv = f (x, v) := by
  simp [mixedIteratedFDeriv_def]

@[grind =]
theorem norm_mixedIteratedFDeriv_one_zero (f : E₁ × E₂ → F) (x : E₁) (v : E₂) :
    ‖mixedIteratedFDeriv 1 0 f x v‖ = ‖fderiv ℝ (fun y : E₁ ↦ f (y, v)) x‖ := by
  rw [norm_mixedIteratedFDeriv_zero_right, norm_iteratedFDeriv_one]

@[grind =]
theorem norm_mixedIteratedFDeriv_zero_one (f : E₁ × E₂ → F) (x : E₁) (v : E₂) :
    ‖mixedIteratedFDeriv 0 1 f x v‖ = ‖fderiv ℝ (fun u : E₂ ↦ f (x, u)) v‖ := by
  rw [norm_mixedIteratedFDeriv_zero_left, norm_iteratedFDeriv_one]

theorem norm_mixedIteratedFDeriv_succ_left (m n : ℕ) (f : E₁ × E₂ → F) (x : E₁) (v : E₂) :
    ‖mixedIteratedFDeriv (m + 1) n f x v‖ =
      ‖fderiv ℝ (fun y : E₁ ↦ mixedIteratedFDeriv m n f y v) x‖ := by
  simp only [mixedIteratedFDeriv_def]
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]

/-- Joint $C^k$ smoothness of `mixedIteratedFDeriv m n f` when $f$ is $C^{k + m + n}$. -/
theorem contDiff_mixedIteratedFDeriv
    {k m n : ℕ} {f : E₁ × E₂ → F} (hf : ContDiff ℝ (k + m + n : ℕ) f) :
    ContDiff ℝ k (fun p : E₁ × E₂ ↦ mixedIteratedFDeriv m n f p.1 p.2) := by
  set inl := ContinuousLinearMap.inl ℝ E₁ E₂; set inr := ContinuousLinearMap.inr ℝ E₁ E₂
  have hinr_eq : ∀ p : E₁ × E₂, iteratedFDeriv ℝ n (fun u : E₂ ↦ f (p.1, u)) p.2 =
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n ↦ inr)
        (iteratedFDeriv ℝ n f p) := fun p ↦ by
    have hc : ContDiff ℝ n (fun q : E₁ × E₂ ↦ f ((p.1, 0) + q)) :=
      (hf.of_le (by exact_mod_cast Nat.le_add_left n (k + m))).comp
        (contDiff_const.add contDiff_id)
    rw [show (fun u : E₂ ↦ f (p.1, u)) = (fun q ↦ f ((p.1, 0) + q)) ∘ inr by ext u; simp [inr],
      inr.iteratedFDeriv_comp_right hc p.2 le_rfl, iteratedFDeriv_comp_add_left]
    ext w; simp [inr, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  set G : E₁ × E₂ → (E₂ [×n]→L[ℝ] F) := fun p ↦ iteratedFDeriv ℝ n (fun u : E₂ ↦ f (p.1, u)) p.2
  have hG : ContDiff ℝ (k + m : ℕ) G := by
    rw [show G = fun p ↦ ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n ↦ inr) (iteratedFDeriv ℝ n f p) from funext hinr_eq]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n ↦ inr)).contDiff.comp
      (hf.iteratedFDeriv_right (m := (k + m : ℕ)) (i := n) (by exact_mod_cast le_rfl))
  have hinl_eq : ∀ p : E₁ × E₂, mixedIteratedFDeriv m n f p.1 p.2 =
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m ↦ inl)
        (iteratedFDeriv ℝ m G p) := fun p ↦ by
    rw [mixedIteratedFDeriv_def]
    have hc : ContDiff ℝ m (fun q : E₁ × E₂ ↦ G ((0, p.2) + q)) :=
      (hG.of_le (by exact_mod_cast Nat.le_add_left m k)).comp (contDiff_const.add contDiff_id)
    rw [show (fun y : E₁ ↦ G (y, p.2)) = (fun q ↦ G ((0, p.2) + q)) ∘ inl by ext y; simp [inl],
      inl.iteratedFDeriv_comp_right hc p.1 le_rfl, iteratedFDeriv_comp_add_left]
    ext w; simp [inl, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [funext hinl_eq]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m ↦ inl)).contDiff.comp
    (hG.iteratedFDeriv_right (m := k) (i := m) (by exact_mod_cast le_rfl))

private theorem mixedIteratedFDeriv_apply_eq_iteratedFDerivAlong
    {m n : ℕ} {f : E₁ × E₂ → F} (hf : ContDiff ℝ (m + n : ℕ) f)
    (x : E₁) (v : E₂) (dx : Fin m → E₁) (dv : Fin n → E₂) :
    mixedIteratedFDeriv m n f x v dx dv =
      TauCeti.iteratedFDerivAlong ℝ
        ((List.ofFn dx).map (ContinuousLinearMap.inl ℝ E₁ E₂) ++
          (List.ofFn dv).map (ContinuousLinearMap.inr ℝ E₁ E₂)) f (x, v) := by
  set inl := ContinuousLinearMap.inl ℝ E₁ E₂; set inr := ContinuousLinearMap.inr ℝ E₁ E₂
  set ev : (E₂ [×n]→L[ℝ] F) →L[ℝ] F := ContinuousMultilinearMap.apply ℝ (fun _ ↦ E₂) F dv
  have hn_slice : ∀ y : E₁, iteratedFDeriv ℝ n (fun u : E₂ ↦ f (y, u)) v dv =
      TauCeti.iteratedFDerivAlong ℝ ((List.ofFn dv).map inr) f (y, v) := fun y ↦ by
    have hcy : ContDiff ℝ n (fun u : E₂ ↦ f (y, u)) := (hf.of_le
      (by exact_mod_cast Nat.le_add_left n m)).comp ((contDiff_const (c := y)).prodMk contDiff_id)
    rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hcy dv v]
    have haff : ∀ u : E₂, HasFDerivAt (fun u : E₂ ↦ (y, u)) inr u := fun u ↦ by
      have h := (hasFDerivAt_const (𝕜 := ℝ) y u).prodMk (hasFDerivAt_id u)
      rwa [show ContinuousLinearMap.prod (0 : E₂ →L[ℝ] E₁) (ContinuousLinearMap.id ℝ E₂) =
        inr from ContinuousLinearMap.ext fun _ ↦ rfl] at h
    exact TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt haff hf (List.ofFn dv) (by simp) v
  set G : E₁ × E₂ → F := TauCeti.iteratedFDerivAlong ℝ ((List.ofFn dv).map inr) f
  have hG_cd : ContDiff ℝ m G := hf.iteratedFDerivAlong _ (by simp)
  have hGx_cd : ContDiff ℝ m (fun y : E₁ ↦ iteratedFDeriv ℝ n (fun u : E₂ ↦ f (y, u)) v) := by
    have h0 := contDiff_mixedIteratedFDeriv (k := m) (m := 0) (n := n) (by simpa using hf)
    let c0 := (continuousMultilinearCurryFin0 ℝ E₁ (E₂ [×n]→L[ℝ] F)).toContinuousLinearEquiv
    have h1 := (c0.contDiff.comp h0).comp (contDiff_id.prodMk (contDiff_const (c := v)))
    exact (by funext y; simp [c0, mixedIteratedFDeriv_def] :
      (⇑c0 ∘ fun p : E₁ × E₂ ↦ mixedIteratedFDeriv 0 n f p.1 p.2) ∘ (fun y : E₁ ↦ (id y, v)) =
        fun y : E₁ ↦ iteratedFDeriv ℝ n (fun u : E₂ ↦ f (y, u)) v) ▸ h1
  change ev (iteratedFDeriv ℝ m
    (fun y : E₁ ↦ iteratedFDeriv ℝ n (fun u : E₂ ↦ f (y, u)) v) x dx) = _
  have hev_comm := congrArg (fun M ↦ M dx)
    (ev.iteratedFDeriv_comp_left (hGx_cd.contDiffAt (x := x)) (i := m) le_rfl)
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply] at hev_comm
  rw [← hev_comm, show (⇑ev ∘ fun y : E₁ ↦ iteratedFDeriv ℝ n (fun u : E₂ ↦ f (y, u)) v) =
    fun y : E₁ ↦ G (y, v) from funext hn_slice,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (f := fun y : E₁ ↦ G (y, v))
      (hG_cd.comp (contDiff_id.prodMk (contDiff_const (c := v)))) dx x]
  have haff_x : ∀ y : E₁, HasFDerivAt (fun y : E₁ ↦ (y, v)) inl y := fun y ↦ by
    have h := (hasFDerivAt_id y).prodMk (hasFDerivAt_const (𝕜 := ℝ) v y)
    rwa [show ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ E₁) (0 : E₁ →L[ℝ] E₂) = inl from
      ContinuousLinearMap.ext fun _ ↦ rfl] at h
  rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt haff_x hG_cd (List.ofFn dx) (by simp) x]
  exact (congrFun (TauCeti.iteratedFDerivAlong_append _ _ f) (x, v)).symm

/-- Directional evaluation of the spatial derivative of `mixedIteratedFDeriv m n f`. -/
theorem fderiv_fst_mixedIteratedFDeriv_apply
    (m n : ℕ) (f : E₁ × E₂ → F) (x : E₁) (v : E₂)
    (dx₀ : E₁) (dx : Fin m → E₁) (dv : Fin n → E₂) :
    fderiv ℝ (fun y : E₁ ↦ mixedIteratedFDeriv m n f y v) x dx₀ dx dv =
      mixedIteratedFDeriv (m + 1) n f x v (Fin.cons dx₀ dx) dv := by
  simp only [mixedIteratedFDeriv_def]
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
  simp

/-- Directional evaluation of the velocity derivative of `mixedIteratedFDeriv m n f` when $f$ is
$C^{1 + m + n}$. -/
theorem fderiv_snd_mixedIteratedFDeriv_apply
    {m n : ℕ} {f : E₁ × E₂ → F} (hf : ContDiff ℝ (1 + m + n : ℕ) f)
    (x : E₁) (v : E₂) (dv₀ : E₂) (dx : Fin m → E₁) (dv : Fin n → E₂) :
    fderiv ℝ (fun u : E₂ ↦ mixedIteratedFDeriv m n f x u) v dv₀ dx dv =
      mixedIteratedFDeriv m (n + 1) f x v dx (Fin.cons dv₀ dv) := by
  set inl := ContinuousLinearMap.inl ℝ E₁ E₂
  set inr := ContinuousLinearMap.inr ℝ E₁ E₂
  let ev : (E₁ [×m]→L[ℝ] (E₂ [×n]→L[ℝ] F)) →L[ℝ] F :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E₂) F dv).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E₁) (E₂ [×n]→L[ℝ] F) dx)
  have hcd : ContDiff ℝ 1 (fun u : E₂ ↦ mixedIteratedFDeriv m n f x u) :=
    (contDiff_mixedIteratedFDeriv hf).comp ((contDiff_const (c := x)).prodMk contDiff_id)
  have hcomp := congrArg (fun L : E₂ →L[ℝ] F ↦ L dv₀)
    ((ev.hasFDerivAt.comp v (hcd.differentiable one_ne_zero v).hasFDerivAt).fderiv)
  have hlhs : fderiv ℝ (fun u : E₂ ↦ mixedIteratedFDeriv m n f x u) v dv₀ dx dv =
      fderiv ℝ (fun u : E₂ ↦ mixedIteratedFDeriv m n f x u dx dv) v dv₀ := by
    simpa [ev, Function.comp_def] using hcomp.symm
  rw [hlhs]
  have hf_mn : ContDiff ℝ (m + n : ℕ) f :=
    hf.of_le (by exact_mod_cast (by omega : m + n ≤ 1 + m + n))
  have hfn : (fun u : E₂ ↦ mixedIteratedFDeriv m n f x u dx dv) =
      fun u : E₂ ↦ TauCeti.iteratedFDerivAlong ℝ
        ((List.ofFn dx).map inl ++ (List.ofFn dv).map inr) f (x, u) := by
    funext u; exact mixedIteratedFDeriv_apply_eq_iteratedFDerivAlong hf_mn x u dx dv
  rw [hfn]
  set vs : List (E₁ × E₂) := (List.ofFn dx).map inl ++ (List.ofFn dv).map inr
  have hG_cd : ContDiff ℝ 1 (TauCeti.iteratedFDerivAlong ℝ vs f) :=
    hf.iteratedFDerivAlong vs (by
      exact_mod_cast (show 1 + vs.length ≤ 1 + m + n by simp [vs]; omega))
  have haff : ∀ u : E₂, HasFDerivAt (fun r : E₂ ↦ (x, r)) inr u := fun u ↦ by
    have h := (hasFDerivAt_const (𝕜 := ℝ) x u).prodMk (hasFDerivAt_id u)
    rwa [show ContinuousLinearMap.prod (0 : E₂ →L[ℝ] E₁) (ContinuousLinearMap.id ℝ E₂) =
      inr from ContinuousLinearMap.ext fun _ ↦ rfl] at h
  have hfd : fderiv ℝ (fun u : E₂ ↦ TauCeti.iteratedFDerivAlong ℝ vs f (x, u)) v dv₀ =
      TauCeti.iteratedFDerivAlong ℝ (inr dv₀ :: vs) f (x, v) := by
    have hcomp' := ((hG_cd.differentiable one_ne_zero (x, v)).hasFDerivAt.comp v
      (haff v)).fderiv
    have happ := congrArg (fun L : E₂ →L[ℝ] F ↦ L dv₀) hcomp'
    simpa [TauCeti.iteratedFDerivAlong_cons_apply, Function.comp_def] using happ
  rw [hfd]
  have hperm : (inr dv₀ :: vs).Perm
      ((List.ofFn dx).map inl ++ (List.ofFn (Fin.cons dv₀ dv)).map inr) := by
    dsimp [vs]; simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.map_cons]
    exact List.perm_middle.symm
  have hf_mn1 : ContDiff ℝ (m + (n + 1) : ℕ) f :=
    hf.of_le (by exact_mod_cast (by omega : m + (n + 1) ≤ 1 + m + n))
  rw [congrFun (hperm.iteratedFDerivAlong_eq hf_mn1 (by
    exact_mod_cast (show (inr dv₀ :: vs).length ≤ m + (n + 1) by simp [vs]))) (x, v)]
  exact (mixedIteratedFDeriv_apply_eq_iteratedFDerivAlong hf_mn1 x v dx (Fin.cons dv₀ dv)).symm

/-- Operator-norm identity relating `mixedIteratedFDeriv m (n + 1) f` to the velocity Fr\'echet
derivative of `mixedIteratedFDeriv m n f` when $f$ is $C^{1 + m + n}$. -/
theorem norm_mixedIteratedFDeriv_succ_right
    {m n : ℕ} {f : E₁ × E₂ → F} (hf : ContDiff ℝ (1 + m + n : ℕ) f) (x : E₁) (v : E₂) :
    ‖mixedIteratedFDeriv m (n + 1) f x v‖ =
      ‖fderiv ℝ (fun u : E₂ ↦ mixedIteratedFDeriv m n f x u) v‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun dx ↦
      ContinuousMultilinearMap.opNorm_le_bound
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) fun dv ↦ ?_
    conv_lhs =>
      rw [← Fin.cons_self_tail dv,
        ← fderiv_snd_mixedIteratedFDeriv_apply hf x v (dv 0) dx (Fin.tail dv)]
    calc ‖fderiv ℝ (fun u : E₂ ↦ mixedIteratedFDeriv m n f x u) v (dv 0) dx (Fin.tail dv)‖
        ≤ ‖fderiv ℝ (fun u : E₂ ↦ mixedIteratedFDeriv m n f x u) v (dv 0) dx‖ *
            ∏ j : Fin n, ‖Fin.tail dv j‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fun u : E₂ ↦ mixedIteratedFDeriv m n f x u) v (dv 0)‖ *
            ∏ i : Fin m, ‖dx i‖) * ∏ j : Fin n, ‖Fin.tail dv j‖ :=
          mul_le_mul_of_nonneg_right
            (ContinuousMultilinearMap.le_opNorm
              (fderiv ℝ (fun u : E₂ ↦ mixedIteratedFDeriv m n f x u) v (dv 0)) dx)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ ≤ (‖fderiv ℝ (fun u : E₂ ↦ mixedIteratedFDeriv m n f x u) v‖ * ‖dv 0‖ *
            ∏ i : Fin m, ‖dx i‖) * ∏ j : Fin n, ‖Fin.tail dv j‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fun u : E₂ ↦ mixedIteratedFDeriv m n f x u) v‖ *
            (∏ i : Fin m, ‖dx i‖) * ∏ j : Fin (n + 1), ‖dv j‖ := by
          rw [Fin.prod_univ_succ]; simp only [Fin.tail]; ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun dv₀ ↦
      ContinuousMultilinearMap.opNorm_le_bound
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun dx ↦
        ContinuousMultilinearMap.opNorm_le_bound
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) fun dv ↦ ?_
    rw [fderiv_snd_mixedIteratedFDeriv_apply hf x v dv₀ dx dv]
    have h1 := (mixedIteratedFDeriv m (n + 1) f x v dx).le_opNorm (Fin.cons dv₀ dv)
    have h2 := (mixedIteratedFDeriv m (n + 1) f x v).le_opNorm dx
    have h3 : (∏ j : Fin (n + 1), ‖(Fin.cons dv₀ dv : Fin (n + 1) → E₂) j‖) =
        ‖dv₀‖ * ∏ j : Fin n, ‖dv j‖ := by
      rw [Fin.prod_univ_succ]; simp
    calc ‖mixedIteratedFDeriv m (n + 1) f x v dx (Fin.cons dv₀ dv)‖
        ≤ ‖mixedIteratedFDeriv m (n + 1) f x v dx‖ * (‖dv₀‖ * ∏ j : Fin n, ‖dv j‖) :=
          h1.trans_eq (by rw [h3])
      _ ≤ (‖mixedIteratedFDeriv m (n + 1) f x v‖ * ∏ i : Fin m, ‖dx i‖) *
            (‖dv₀‖ * ∏ j : Fin n, ‖dv j‖) := by gcongr
      _ = (‖mixedIteratedFDeriv m (n + 1) f x v‖ * ‖dv₀‖ *
            ∏ i : Fin m, ‖dx i‖) * ∏ j : Fin n, ‖dv j‖ := by ring

/-- The operator norm of `mixedIteratedFDeriv m n f x v` is bounded by the operator norm of the
full `(m + n)`-th Fréchet derivative `iteratedFDeriv ℝ (m + n) f (x, v)`. -/
theorem norm_mixedIteratedFDeriv_le_iteratedFDeriv
    {m n : ℕ} {f : E₁ × E₂ → F} (hf : ContDiff ℝ (m + n : ℕ) f) (x : E₁) (v : E₂) :
    ‖mixedIteratedFDeriv m n f x v‖ ≤ ‖iteratedFDeriv ℝ (m + n) f (x, v)‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun dx ↦
    ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) fun dv ↦ ?_
  rw [mixedIteratedFDeriv_apply_eq_iteratedFDerivAlong hf x v dx dv]
  set ws : List (E₁ × E₂) := (List.ofFn dx).map (ContinuousLinearMap.inl ℝ E₁ E₂) ++
    (List.ofFn dv).map (ContinuousLinearMap.inr ℝ E₁ E₂)
  have hlen : ws.length = m + n := by simp [ws]
  let g : Fin (m + n) → E₁ × E₂ := fun i ↦ ws.get (i.cast hlen.symm)
  have hofFn : List.ofFn g = ws := List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [g]
  rw [← hofFn, TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hf g (x, v)]
  refine ((iteratedFDeriv ℝ (m + n) f (x, v)).le_opNorm g).trans_eq ?_
  rw [show (∏ i : Fin (m + n), ‖g i‖) = (ws.map norm).prod by
    rw [← hofFn, List.map_ofFn, List.prod_ofFn]; rfl, mul_assoc]
  congr 1; simp only [ws, List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn]
  congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ ?_ <;> simp

private theorem list_prod_map_norm_nonneg {α : Type*} [SeminormedAddCommGroup α] (l : List α) :
    0 ≤ (l.map norm).prod :=
  List.prod_nonneg (by intro r hr; rw [List.mem_map] at hr; obtain ⟨a, _, rfl⟩ := hr; positivity)

private theorem norm_iteratedFDerivAlong_le_sum_mixed_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × E → F} :
    ∀ (ws : List (E × E)) (xs vs : List E),
      ContDiff ℝ (xs.length + vs.length + ws.length : ℕ) f → ∀ (x v : E),
        ‖TauCeti.iteratedFDerivAlong ℝ (xs.map (ContinuousLinearMap.inl ℝ E E) ++
          vs.map (ContinuousLinearMap.inr ℝ E E) ++ ws) f (x, v)‖ ≤
          (xs.map norm).prod * (vs.map norm).prod * (ws.map norm).prod *
            ((2 : ℝ) ^ ws.length * ∑ j ∈ Finset.range (ws.length + 1),
              ‖mixedIteratedFDeriv (xs.length + j) (vs.length + (ws.length - j)) f x v‖)
  | [], xs, vs, hf, x, v => by
      simp only [List.append_nil, List.length_nil, List.map_nil, List.prod_nil, mul_one,
        pow_zero, one_mul]
      let dx : Fin xs.length → E := xs.get; let dv : Fin vs.length → E := vs.get
      have hdx : List.ofFn dx = xs := List.ofFn_get xs
      have hdv : List.ofFn dv = vs := List.ofFn_get vs
      have hcall := mixedIteratedFDeriv_apply_eq_iteratedFDerivAlong (by simpa using hf) x v dx dv
      rw [hdx, hdv] at hcall; rw [← hcall]
      have hp₁ : (∏ i : Fin xs.length, ‖dx i‖) = (xs.map norm).prod := by
        rw [← List.prod_ofFn]; change (List.ofFn (norm ∘ dx)).prod = _; rw [← List.map_ofFn, hdx]
      have hp₂ : (∏ j : Fin vs.length, ‖dv j‖) = (vs.map norm).prod := by
        rw [← List.prod_ofFn]; change (List.ofFn (norm ∘ dv)).prod = _; rw [← List.map_ofFn, hdv]
      rw [show (∑ j ∈ Finset.range (0 + 1),
        ‖mixedIteratedFDeriv (xs.length + j) (vs.length + (0 - j)) f x v‖) =
        ‖mixedIteratedFDeriv xs.length vs.length f x v‖ by simp]
      calc ‖mixedIteratedFDeriv xs.length vs.length f x v dx dv‖
          ≤ ‖mixedIteratedFDeriv xs.length vs.length f x v dx‖ * ∏ j, ‖dv j‖ :=
            (mixedIteratedFDeriv xs.length vs.length f x v dx).le_opNorm dv
        _ ≤ (‖mixedIteratedFDeriv xs.length vs.length f x v‖ * ∏ i, ‖dx i‖) * ∏ j, ‖dv j‖ :=
            mul_le_mul_of_nonneg_right
              ((mixedIteratedFDeriv xs.length vs.length f x v).le_opNorm dx)
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        _ = _ := by rw [hp₁, hp₂]; ring
  | w :: ws, xs, vs, hf, x, v => by
      set inl := ContinuousLinearMap.inl ℝ E E; set inr := ContinuousLinearMap.inr ℝ E E
      set acc := xs.map inl ++ vs.map inr
      rw [congrFun (List.perm_middle.iteratedFDerivAlong_eq hf
        (by exact_mod_cast (show (acc ++ (w :: ws)).length ≤ _ by simp [acc]; omega))) (x, v),
        show TauCeti.iteratedFDerivAlong ℝ (w :: (acc ++ ws)) f (x, v) =
          TauCeti.iteratedFDerivAlong ℝ (inl w.1 :: (acc ++ ws)) f (x, v) +
            TauCeti.iteratedFDerivAlong ℝ (inr w.2 :: (acc ++ ws)) f (x, v) by
          rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
            TauCeti.iteratedFDerivAlong_cons_apply, ← map_add,
            ← (by ext <;> simp [inl, inr] : w = inl w.1 + inr w.2)]]
      have hperm₁ : (inl w.1 :: (acc ++ ws)).Perm ((w.1 :: xs).map inl ++ vs.map inr ++ ws) := by
        simp [acc]
      have hperm₂ : (inr w.2 :: (acc ++ ws)).Perm (xs.map inl ++ (w.2 :: vs).map inr ++ ws) := by
        simp only [acc, List.map_cons]; exact List.perm_middle.symm.append_right ws
      rw [congrFun (hperm₁.iteratedFDerivAlong_eq hf
          (by exact_mod_cast (show _ ≤ _ by simp [acc]; omega))) (x, v),
        congrFun (hperm₂.iteratedFDerivAlong_eq hf
          (by exact_mod_cast (show _ ≤ _ by simp [acc]; omega))) (x, v)]
      have ih₁ := norm_iteratedFDerivAlong_le_sum_mixed_aux ws (w.1 :: xs) vs
        (by rwa [show (w.1 :: xs).length + vs.length + ws.length =
          xs.length + vs.length + (w :: ws).length by simp; omega]) x v
      have ih₂ := norm_iteratedFDerivAlong_le_sum_mixed_aux ws xs (w.2 :: vs)
        (by rwa [show xs.length + (w.2 :: vs).length + ws.length =
          xs.length + vs.length + (w :: ws).length by simp; omega]) x v
      set P := (xs.map norm).prod * (vs.map norm).prod * (ws.map norm).prod
      have hP : 0 ≤ P := mul_nonneg (mul_nonneg (list_prod_map_norm_nonneg xs)
        (list_prod_map_norm_nonneg vs)) (list_prod_map_norm_nonneg ws)
      set S := ∑ j ∈ Finset.range ((ws.length + 1) + 1),
        ‖mixedIteratedFDeriv (xs.length + j) (vs.length + (ws.length + 1 - j)) f x v‖
      have hS₁ : (∑ j ∈ Finset.range (ws.length + 1),
          ‖mixedIteratedFDeriv ((w.1 :: xs).length + j) (vs.length + (ws.length - j)) f x v‖) ≤
          S := by
        rw [Finset.sum_congr rfl fun j _ ↦ show
            ‖mixedIteratedFDeriv ((w.1 :: xs).length + j) (vs.length + (ws.length - j)) f x v‖ =
              ‖mixedIteratedFDeriv (xs.length + (j + 1))
                (vs.length + (ws.length + 1 - (j + 1))) f x v‖ by
          rw [show (w.1 :: xs).length + j = xs.length + (j + 1) by simp; omega,
            show vs.length + (ws.length - j) = vs.length + (ws.length + 1 - (j + 1)) by omega]]
        dsimp [S]; rw [Finset.sum_range_succ' _ (ws.length + 1)]
        exact le_add_of_nonneg_right (norm_nonneg _)
      have hS₂ : (∑ j ∈ Finset.range (ws.length + 1),
          ‖mixedIteratedFDeriv (xs.length + j) ((w.2 :: vs).length + (ws.length - j)) f x v‖) ≤
          S := by
        rw [Finset.sum_congr rfl fun j hj ↦ show
            ‖mixedIteratedFDeriv (xs.length + j) ((w.2 :: vs).length + (ws.length - j)) f x v‖ =
              ‖mixedIteratedFDeriv (xs.length + j) (vs.length + (ws.length + 1 - j)) f x v‖ by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [show (w.2 :: vs).length + (ws.length - j) = vs.length + (ws.length + 1 - j) by
            simp; omega]]
        dsimp [S]; rw [Finset.sum_range_succ _ (ws.length + 1)]
        exact le_add_of_nonneg_right (norm_nonneg _)
      have hw₁ : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w; have hw₂ : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
      have hS_nn : 0 ≤ (2 : ℝ) ^ ws.length * S :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      calc ‖TauCeti.iteratedFDerivAlong ℝ ((w.1 :: xs).map inl ++ vs.map inr ++ ws) f (x, v) +
              TauCeti.iteratedFDerivAlong ℝ (xs.map inl ++ (w.2 :: vs).map inr ++ ws) f (x, v)‖
          ≤ (‖w.1‖ * P) * ((2 : ℝ) ^ ws.length * S) +
              (‖w.2‖ * P) * ((2 : ℝ) ^ ws.length * S) := by
            refine (norm_add_le _ _).trans (add_le_add (ih₁.trans ?_) (ih₂.trans ?_))
            · rw [show ((w.1 :: xs).map norm).prod * (vs.map norm).prod * (ws.map norm).prod =
                ‖w.1‖ * P by simp [P]; ring]; gcongr
            · rw [show (xs.map norm).prod * ((w.2 :: vs).map norm).prod * (ws.map norm).prod =
                ‖w.2‖ * P by simp [P]; ring]; gcongr
        _ ≤ (‖w‖ * P) * ((2 : ℝ) ^ ws.length * S) + (‖w‖ * P) * ((2 : ℝ) ^ ws.length * S) := by
            gcongr
        _ = (xs.map norm).prod * (vs.map norm).prod * ((w :: ws).map norm).prod *
              ((2 : ℝ) ^ (w :: ws).length * S) := by simp [P, pow_succ]; ring

/-- Full $k$-th Fréchet derivative bound on $E \times E$ in terms of mixed spatial-velocity
derivatives of total order $k$. -/
theorem norm_iteratedFDeriv_le_sum_mixedIteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : E × E → F} (hf : ContDiff ℝ k f) (x v : E) :
    ‖iteratedFDeriv ℝ k f (x, v)‖ ≤
      (2 : ℝ) ^ k * ∑ m ∈ Finset.range (k + 1), ‖mixedIteratedFDeriv m (k - m) f x v‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun w ↦ ?_
  rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hf w (x, v)]
  have haux := norm_iteratedFDerivAlong_le_sum_mixed_aux (List.ofFn w) [] [] (by simpa using hf)
    x v
  simp only [List.map_nil, List.nil_append, List.prod_nil, one_mul, List.length_nil] at haux
  rw [List.length_ofFn, show ((List.ofFn w).map norm).prod = ∏ i : Fin k, ‖w i‖ by
      rw [List.map_ofFn, List.prod_ofFn]; rfl,
    show (∑ m ∈ Finset.range (k + 1), ‖mixedIteratedFDeriv (0 + m) (0 + (k - m)) f x v‖) =
      ∑ m ∈ Finset.range (k + 1), ‖mixedIteratedFDeriv m (k - m) f x v‖ from
      Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.zero_add, Nat.zero_add]] at haux
  linarith

/-- Scaling of `mixedIteratedFDeriv` under anisotropic rescaling
$(x, v) \mapsto (r_1 x, r_2 v)$. -/
theorem mixedIteratedFDeriv_comp_smul
    {m n : ℕ} {f : E₁ × E₂ → F} {c r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (x : E₁) (v : E₂) :
    mixedIteratedFDeriv m n (fun p : E₁ × E₂ ↦ c • f (r₁ • p.1, r₂ • p.2)) x v =
      (c * r₁ ^ m * r₂ ^ n) • mixedIteratedFDeriv m n f (r₁ • x) (r₂ • v) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [mixedIteratedFDeriv_def]
  let e₁ : E₁ ≃L[ℝ] E₁ := ContinuousLinearEquiv.smulLeft (Units.mk0 r₁ hr₁.ne')
  let e₂ : E₂ ≃L[ℝ] E₂ := ContinuousLinearEquiv.smulLeft (Units.mk0 r₂ hr₂.ne')
  let ecF : F ≃L[ℝ] F := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have hslice : ∀ y : E₁, iteratedFDeriv ℝ n (fun u : E₂ ↦ c • f (r₁ • y, r₂ • u)) v =
      (c * r₂ ^ n) • iteratedFDeriv ℝ n (fun u : E₂ ↦ f (r₁ • y, u)) (r₂ • v) := fun y ↦ by
    change iteratedFDeriv ℝ n (ecF ∘ ((fun u' : E₂ ↦ f (r₁ • y, u')) ∘ e₂)) v = _
    rw [ecF.iteratedFDeriv_comp_left, ContinuousLinearEquiv.iteratedFDeriv_comp_right e₂]
    ext dv
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
      ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply]
    change c • (iteratedFDeriv ℝ n (fun u' ↦ f (r₁ • y, u')) (r₂ • v)) (fun i ↦ r₂ • dv i) = _
    rw [ContinuousMultilinearMap.map_smul_univ]; simp [smul_smul, mul_comm c]
  rw [mixedIteratedFDeriv_def, mixedIteratedFDeriv_def]; simp only [hslice]
  let ecM : (E₂ [×n]→L[ℝ] F) ≃L[ℝ] (E₂ [×n]→L[ℝ] F) :=
    ContinuousLinearEquiv.smulLeft
      (Units.mk0 (c * r₂ ^ n) (mul_ne_zero hc (pow_ne_zero n hr₂.ne')))
  change iteratedFDeriv ℝ m
    (ecM ∘ ((fun y' : E₁ ↦ iteratedFDeriv ℝ n (fun u : E₂ ↦ f (y', u)) (r₂ • v)) ∘ e₁)) x = _
  rw [ecM.iteratedFDeriv_comp_left, ContinuousLinearEquiv.iteratedFDeriv_comp_right e₁]
  ext dx dv
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply]
  change (c * r₂ ^ n) • ((iteratedFDeriv ℝ m
    (fun y' ↦ iteratedFDeriv ℝ n (fun u ↦ f (y', u)) (r₂ • v)) (r₁ • x))
      (fun i ↦ r₁ • dx i) dv) = _
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_apply, smul_smul]
  congr 1; ring

/-- Norm scaling of `mixedIteratedFDeriv` under anisotropic rescaling $(x, v) \mapsto
(r_1 x, r_2 v)$ ($r_1, r_2 > 0$). -/
theorem norm_mixedIteratedFDeriv_comp_smul
    {m n : ℕ} {f : E₁ × E₂ → F} {c r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (x : E₁) (v : E₂) :
    ‖mixedIteratedFDeriv m n (fun p : E₁ × E₂ ↦ c • f (r₁ • p.1, r₂ • p.2)) x v‖ =
      |c| * r₁ ^ m * r₂ ^ n * ‖mixedIteratedFDeriv m n f (r₁ • x) (r₂ • v)‖ := by
  rw [mixedIteratedFDeriv_comp_smul hr₁ hr₂, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (pow_pos hr₁ m), abs_of_pos (pow_pos hr₂ n)]

/-- **Anisotropic scaling of mixed spatial-velocity derivatives of `kineticHeatKernel`.** -/
theorem mixedIteratedFDeriv_kineticHeatKernel_scaling
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (m n : ℕ) (x v : V) :
    mixedIteratedFDeriv m n (fun p : V × V ↦ kineticHeatKernel α t p.1 p.2) x v =
      t ^ (-((2 * (Module.finrank ℝ V : ℝ) + (m : ℝ) + (n : ℝ)) / α) -
          (m : ℝ) - (Module.finrank ℝ V : ℝ)) •
        mixedIteratedFDeriv m n (fun p : V × V ↦ kineticHeatKernel α 1 p.1 p.2)
          (t ^ (-(1 / α) - 1) • x) (t ^ (-(1 / α)) • v) := by
  set d : ℕ := Module.finrank ℝ V
  have hfun : (fun p : V × V ↦ kineticHeatKernel α t p.1 p.2) =
      fun p : V × V ↦ t ^ (-(d : ℝ) - 2 * (d : ℝ) / α) •
        kineticHeatKernel α 1 (t ^ (-(1 / α) - 1) • p.1) (t ^ (-(1 / α)) • p.2) := by
    ext p; rw [smul_eq_mul, show -(1 / α) - 1 = -1 - 1 / α by ring]
    exact kineticHeatKernel_scaling hα ht p.1 p.2
  rw [hfun, mixedIteratedFDeriv_comp_smul (f := fun p : V × V ↦ kineticHeatKernel α 1 p.1 p.2)
    (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos ht _)]
  congr 1
  rw [← Real.rpow_natCast _ m, ← Real.rpow_natCast _ n, ← Real.rpow_mul ht.le,
    ← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]
  congr 1; field_simp [hα.ne']; ring

/-- **Operator-norm scaling of mixed spatial-velocity derivatives of `kineticHeatKernel`.** -/
theorem norm_mixedIteratedFDeriv_kineticHeatKernel_scaling
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (m n : ℕ) (x v : V) :
    ‖mixedIteratedFDeriv m n (fun p : V × V ↦ kineticHeatKernel α t p.1 p.2) x v‖ =
      t ^ (-((2 * (Module.finrank ℝ V : ℝ) + (m : ℝ) + (n : ℝ)) / α) -
          (m : ℝ) - (Module.finrank ℝ V : ℝ)) *
        ‖mixedIteratedFDeriv m n (fun p : V × V ↦ kineticHeatKernel α 1 p.1 p.2)
          (t ^ (-(1 / α) - 1) • x) (t ^ (-(1 / α)) • v)‖ := by
  rw [mixedIteratedFDeriv_kineticHeatKernel_scaling hα ht, norm_smul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le]

end MixedDerivatives

/-! ### 2. Japanese Bracket, Kinetic Segment Distance, and Hou--Zhang Hypothesis -/

section HouZhangMajorant

/-- Joint Japanese bracket $\langle X, V \rangle = \sqrt{1 + \|X\|^2 + \|V\|^2}$
on $E \times E$. -/
def japaneseBracketProd {E : Type*} [SeminormedAddCommGroup E] (X V : E) : ℝ :=
  Real.sqrt (1 + ‖X‖ ^ 2 + ‖V‖ ^ 2)

theorem japaneseBracketProd_def {E : Type*} [SeminormedAddCommGroup E] (X V : E) :
    japaneseBracketProd X V = Real.sqrt (1 + ‖X‖ ^ 2 + ‖V‖ ^ 2) := by rfl

@[simp, grind =]
theorem japaneseBracketProd_zero {E : Type*} [SeminormedAddCommGroup E] :
    japaneseBracketProd (0 : E) (0 : E) = 1 := by simp [japaneseBracketProd]

theorem one_le_japaneseBracketProd {E : Type*} [SeminormedAddCommGroup E] (X V : E) :
    1 ≤ japaneseBracketProd X V :=
  japaneseBracketProd_def X V ▸
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖X‖, sq_nonneg ‖V‖])

theorem japaneseBracketProd_pos {E : Type*} [SeminormedAddCommGroup E] (X V : E) :
    0 < japaneseBracketProd X V := lt_of_lt_of_le zero_lt_one (one_le_japaneseBracketProd X V)

theorem norm_fst_le_japaneseBracketProd {E : Type*} [SeminormedAddCommGroup E] (X V : E) :
    ‖X‖ ≤ japaneseBracketProd X V :=
  japaneseBracketProd_def X V ▸ Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖V‖])

theorem norm_snd_le_japaneseBracketProd {E : Type*} [SeminormedAddCommGroup E] (X V : E) :
    ‖V‖ ≤ japaneseBracketProd X V :=
  japaneseBracketProd_def X V ▸ Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖X‖])

theorem sq_japaneseBracketProd {E : Type*} [SeminormedAddCommGroup E] (X V : E) :
    japaneseBracketProd X V ^ 2 = 1 + ‖X‖ ^ 2 + ‖V‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem continuous_japaneseBracketProd {E : Type*} [SeminormedAddCommGroup E] :
    Continuous (fun p : E × E ↦ japaneseBracketProd p.1 p.2) := by
  unfold japaneseBracketProd; fun_prop

/-- Distance $\inf_{\sigma \in [0, 1]} \|X - \sigma V\|$ from $X$ to $\{\sigma V : \sigma \in
[0, 1]\}$. -/
def kineticSegmentDist {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (X V : E) : ℝ :=
  sInf ((fun σ : ℝ ↦ ‖X - σ • V‖) '' Set.Icc (0 : ℝ) 1)

theorem kineticSegmentDist_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (X V : E) :
    kineticSegmentDist X V = sInf ((fun σ : ℝ ↦ ‖X - σ • V‖) '' Set.Icc (0 : ℝ) 1) := by rfl

private theorem bddBelow_image_kineticSegment
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (X V : E) :
    BddBelow ((fun σ : ℝ ↦ ‖X - σ • V‖) '' Set.Icc (0 : ℝ) 1) :=
  ⟨0, by rintro _ ⟨σ, _, rfl⟩; exact norm_nonneg _⟩

private theorem nonempty_image_kineticSegment
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (X V : E) :
    ((fun σ : ℝ ↦ ‖X - σ • V‖) '' Set.Icc (0 : ℝ) 1).Nonempty :=
  (Set.nonempty_Icc.mpr zero_le_one).image _

/-- Every kinetic segment distance is attained at some $\sigma_0 \in [0, 1]$. -/
theorem exists_mem_Icc_kineticSegmentDist_eq
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (X V : E) :
    ∃ σ₀ ∈ Set.Icc (0 : ℝ) 1, kineticSegmentDist X V = ‖X - σ₀ • V‖ := by
  obtain ⟨σ₀, hσ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (by fun_prop : ContinuousOn (fun σ : ℝ ↦ ‖X - σ • V‖) (Set.Icc (0 : ℝ) 1))
  exact ⟨σ₀, hσ₀, le_antisymm (csInf_le (bddBelow_image_kineticSegment X V) ⟨σ₀, hσ₀, rfl⟩)
    (le_csInf (nonempty_image_kineticSegment X V) (by rintro _ ⟨σ, hσ, rfl⟩; exact hmin hσ))⟩

theorem kineticSegmentDist_nonneg
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (X V : E) :
    0 ≤ kineticSegmentDist X V :=
  le_csInf (nonempty_image_kineticSegment X V) (by rintro _ ⟨σ, _, rfl⟩; exact norm_nonneg _)

theorem kineticSegmentDist_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (X V : E)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) : kineticSegmentDist X V ≤ ‖X - σ • V‖ :=
  csInf_le (bddBelow_image_kineticSegment X V) ⟨σ, hσ, rfl⟩

theorem le_kineticSegmentDist {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {X V : E} {c : ℝ} (hc : ∀ σ ∈ Set.Icc (0 : ℝ) 1, c ≤ ‖X - σ • V‖) :
    c ≤ kineticSegmentDist X V :=
  le_csInf (nonempty_image_kineticSegment X V) (by rintro _ ⟨σ, hσ, rfl⟩; exact hc σ hσ)

theorem kineticSegmentDist_le_norm_fst
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (X V : E) :
    kineticSegmentDist X V ≤ ‖X‖ := by
  simpa using kineticSegmentDist_le X V (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)

@[simp, grind =]
theorem kineticSegmentDist_zero_right
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (X : E) :
    kineticSegmentDist X (0 : E) = ‖X‖ :=
  le_antisymm (kineticSegmentDist_le_norm_fst X 0) (le_kineticSegmentDist fun _ _ ↦ by simp)

@[simp, grind =]
theorem kineticSegmentDist_zero_left
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (V : E) :
    kineticSegmentDist (0 : E) V = 0 :=
  le_antisymm ((kineticSegmentDist_le_norm_fst 0 V).trans (by simp))
    (kineticSegmentDist_nonneg 0 V)

theorem abs_kineticSegmentDist_sub_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (X₁ V₁ X₂ V₂ : E) :
    |kineticSegmentDist X₁ V₁ - kineticSegmentDist X₂ V₂| ≤ ‖X₁ - X₂‖ + ‖V₁ - V₂‖ := by
  have hhalf : ∀ A B C D : E, kineticSegmentDist A B - kineticSegmentDist C D ≤
      ‖A - C‖ + ‖B - D‖ := fun A B C D ↦ by
    obtain ⟨σ, hσ, hmin⟩ := exists_mem_Icc_kineticSegmentDist_eq C D
    rw [sub_le_iff_le_add, hmin]
    calc kineticSegmentDist A B ≤ ‖A - σ • B‖ := kineticSegmentDist_le A B hσ
      _ = ‖(A - C) - σ • (B - D) + (C - σ • D)‖ := by congr 1; module
      _ ≤ ‖(A - C) - σ • (B - D)‖ + ‖C - σ • D‖ := norm_add_le _ _
      _ ≤ ‖A - C‖ + ‖σ • (B - D)‖ + ‖C - σ • D‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖A - C‖ + ‖B - D‖ + ‖C - σ • D‖ := by
          rw [norm_smul, Real.norm_of_nonneg hσ.1]; nlinarith [hσ.2, norm_nonneg (B - D)]
  exact abs_sub_le_iff.mpr ⟨hhalf X₁ V₁ X₂ V₂, by simpa [norm_sub_rev] using hhalf X₂ V₂ X₁ V₁⟩

theorem continuous_kineticSegmentDist {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun p : E × E ↦ kineticSegmentDist p.1 p.2) := by
  rw [Metric.continuous_iff]; intro p ε hε
  refine ⟨ε / 3, by positivity, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : ‖q.1 - p.1‖ ≤ dist q p := dist_eq_norm q p ▸ norm_fst_le (q - p)
  have h2 : ‖q.2 - p.2‖ ≤ dist q p := dist_eq_norm q p ▸ norm_snd_le (q - p)
  linarith [abs_kineticSegmentDist_sub_le q.1 q.2 p.1 p.2]

/-- The rescaled Hou--Zhang kinetic heat kernel majorant
$\langle X, V \rangle^{-(d + \alpha + 1)}
\bigl(1 + (\inf_{\sigma \in [0, 1]} \|X - \sigma V\|)^2\bigr)^{-(d + \alpha - 1)/2}$. -/
def houZhangMajorant {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (α : ℝ) (X V : E) : ℝ :=
  japaneseBracketProd X V ^ (-((d : ℝ) + α + 1)) *
    Real.sqrt (1 + kineticSegmentDist X V ^ 2) ^ (-((d : ℝ) + α - 1))

theorem houZhangMajorant_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (α : ℝ) (X V : E) :
    houZhangMajorant d α X V = japaneseBracketProd X V ^ (-((d : ℝ) + α + 1)) *
      Real.sqrt (1 + kineticSegmentDist X V ^ 2) ^ (-((d : ℝ) + α - 1)) := by rfl

theorem houZhangMajorant_pos {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (α : ℝ) (X V : E) : 0 < houZhangMajorant d α X V := by
  rw [houZhangMajorant_def]
  have := japaneseBracketProd_pos X V
  have : 0 < Real.sqrt (1 + kineticSegmentDist X V ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem continuous_houZhangMajorant {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (α : ℝ) : Continuous (fun p : E × E ↦ houZhangMajorant d α p.1 p.2) :=
  (continuous_japaneseBracketProd.rpow_const fun p ↦
    Or.inl (japaneseBracketProd_pos p.1 p.2).ne').mul
    ((Real.continuous_sqrt.comp (continuous_const.add (continuous_kineticSegmentDist.pow 2)))
      |>.rpow_const fun p ↦
        Or.inl (Real.sqrt_pos.mpr (by positivity : 0 < 1 + kineticSegmentDist p.1 p.2 ^ 2)).ne')

/-- **Pointwise Hou--Zhang kinetic heat kernel derivative estimate hypothesis**
(H. Hou and X. Zhang, *Heat Kernel Estimates for Nonlocal Kinetic Operators*, 2024, preprint
`arXiv:2410.18614`, Theorem 1.1 and Remark 1.6): for every spatial-velocity derivative order
$(m, n) \in \mathbb{N}^2$, there exists $C > 0$ such that for all $t > 0$ and
$(x, v) \in \mathbb{R}^d \times \mathbb{R}^d$,
$\|D_x^m D_v^n H_\alpha(t, x, v)\| \le C t^{-(2d + m + n)/\alpha - m - d}
\mathcal{M}_{d,\alpha}(t^{-1/\alpha - 1} x, t^{-1/\alpha} v)$. -/
def HouZhangKernelEstimateHypothesis (d : ℕ) (α : ℝ) : Prop :=
  ∀ m n : ℕ, ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ x v : EuclideanSpace ℝ (Fin d),
    ‖mixedIteratedFDeriv m n (fun p ↦ kineticHeatKernel α t p.1 p.2) x v‖ ≤
      C * t ^ (-((2 * (d : ℝ) + (m : ℝ) + (n : ℝ)) / α) - (m : ℝ) - (d : ℝ)) *
        houZhangMajorant d α (t ^ (-(1 / α) - 1) • x) (t ^ (-(1 / α)) • v)

theorem houZhangKernelEstimateHypothesis_def (d : ℕ) (α : ℝ) :
    HouZhangKernelEstimateHypothesis d α =
      ∀ m n : ℕ, ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ x v : EuclideanSpace ℝ (Fin d),
        ‖mixedIteratedFDeriv m n (fun p ↦ kineticHeatKernel α t p.1 p.2) x v‖ ≤
          C * t ^ (-((2 * (d : ℝ) + (m : ℝ) + (n : ℝ)) / α) - (m : ℝ) - (d : ℝ)) *
            houZhangMajorant d α (t ^ (-(1 / α) - 1) • x) (t ^ (-(1 / α)) • v) := by rfl

@[simp, grind =]
theorem houZhangKernelEstimateHypothesis_iff (d : ℕ) (α : ℝ) :
    HouZhangKernelEstimateHypothesis d α ↔
      ∀ m n : ℕ, ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ x v : EuclideanSpace ℝ (Fin d),
        ‖mixedIteratedFDeriv m n (fun p ↦ kineticHeatKernel α t p.1 p.2) x v‖ ≤
          C * t ^ (-((2 * (d : ℝ) + (m : ℝ) + (n : ℝ)) / α) - (m : ℝ) - (d : ℝ)) *
            houZhangMajorant d α (t ^ (-(1 / α) - 1) • x) (t ^ (-(1 / α)) • v) := by rfl

end HouZhangMajorant

/-! ### 3. Tube Integrability and Sharpness of the Weighted Hou--Zhang Majorant -/

section MajorantIntegrability

private def coordSplitLinearEquiv (m : ℕ) : WithLp 2 (ℝ × Euc m) ≃ₗ[ℝ] Euc (m + 1) where
  toFun p := WithLp.toLp 2 (Fin.cons p.ofLp.1 p.ofLp.2.ofLp)
  map_add' p q := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c p := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  invFun x := WithLp.toLp 2 (x.ofLp 0, WithLp.toLp 2 (Fin.tail x.ofLp))
  left_inv p := by apply WithLp.ofLp_injective; ext; (· rfl); simp [Fin.tail]
  right_inv x := by ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]

private def coordSplitIsometryEquiv (m : ℕ) : WithLp 2 (ℝ × Euc m) ≃ₗᵢ[ℝ] Euc (m + 1) :=
  { coordSplitLinearEquiv m with
    norm_map' p := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ, WithLp.prod_norm_sq_eq_of_L2]
      simp [coordSplitLinearEquiv, EuclideanSpace.norm_sq_eq] }

private theorem exists_unit_ortho_chart {d : ℕ} (hd : 1 ≤ d) {u : Euc d} (hu : ‖u‖ = 1) :
    ∃ Φ : WithLp 2 (ℝ × Euc (d - 1)) ≃ₗᵢ[ℝ] Euc d, Φ (WithLp.toLp 2 (1, 0)) = u ∧
      (∀ q : ℝ × Euc (d - 1), ‖Φ (WithLp.toLp 2 q)‖ ^ 2 = q.1 ^ 2 + ‖q.2‖ ^ 2) ∧
      (∀ (q : ℝ × Euc (d - 1)) (c : ℝ),
        ‖Φ (WithLp.toLp 2 q) - c • u‖ ^ 2 = (q.1 - c) ^ 2 + ‖q.2‖ ^ 2) := by
  let s : Set (Fin (d - 1 + 1)) := {0}
  have horth : Orthonormal ℝ (s.domRestrict fun _ : Fin (d - 1 + 1) ↦ u) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj; subst hi; subst hj; simp [hu]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Nat.sub_add_cancel hd] : Module.finrank ℝ (Euc d) = Fintype.card (Fin (d - 1 + 1)))
    horth
  let Φ := (coordSplitIsometryEquiv (d - 1)).trans b.repr.symm
  have hΦ1 : Φ (WithLp.toLp 2 (1, 0)) = u := by
    have hcs : coordSplitIsometryEquiv (d - 1) (WithLp.toLp 2 (1, 0)) =
        EuclideanSpace.single 0 1 := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [coordSplitIsometryEquiv, coordSplitLinearEquiv]
    simp [Φ, hcs, hb 0 (Set.mem_singleton 0)]
  have hnorm : ∀ q : ℝ × Euc (d - 1), ‖Φ (WithLp.toLp 2 q)‖ ^ 2 = q.1 ^ 2 + ‖q.2‖ ^ 2 :=
    fun q ↦ by
      rw [Φ.norm_map, WithLp.prod_norm_sq_eq_of_L2]
      change ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = q.1 ^ 2 + ‖q.2‖ ^ 2; rw [Real.norm_eq_abs, sq_abs]
  refine ⟨Φ, hΦ1, hnorm, fun q c ↦ ?_⟩
  rw [show Φ (WithLp.toLp 2 q) - c • u = Φ (WithLp.toLp 2 (q.1 - c, q.2)) by
    rw [← hΦ1, ← Φ.map_smul, ← Φ.map_sub]; congr 1; apply WithLp.ofLp_injective; ext <;> simp,
    hnorm]

private theorem lintegral_comp_unit_ortho_chart {d : ℕ}
    (Φ : WithLp 2 (ℝ × Euc (d - 1)) ≃ₗᵢ[ℝ] Euc d) (g : Euc d → ℝ≥0∞) :
    (∫⁻ X : Euc d, g X) = ∫⁻ p : ℝ × Euc (d - 1), g (Φ (WithLp.toLp 2 p)) :=
  ((Φ.measurePreserving.comp (WithLp.volume_preserving_toLp (U := ℝ) (V := Euc (d - 1))))
    |>.lintegral_comp_emb
      (Φ.toHomeomorph.measurableEmbedding.comp (MeasurableEquiv.toLp 2 _).measurableEmbedding)
      g).symm

private def majorantAux (d : ℕ) (α δ : ℝ) (X V : Euc d) : ℝ :=
  japaneseBracketProd X V ^ (-((d : ℝ) + 1 + δ)) *
    ((1 : ℝ) + kineticSegmentDist X V ^ 2) ^ (-((d : ℝ) + α - 1) / 2)

private theorem lintegral_majorantAux_le_of_norm_le
    {d : ℕ} (hd : 1 ≤ d) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {V : Euc d} (hV : ‖V‖ ≤ 2) :
    (∫⁻ X : Euc d, ENNReal.ofReal (majorantAux d α δ X V)) ≤
      ENNReal.ofReal ((∫ X : Euc d, ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2)) *
        (5 : ℝ) ^ (((d : ℝ) + δ) / 2) * ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2)) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hint : Integrable (fun X : Euc d ↦
      ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := Euc d) (r := (d : ℝ) + 1 + δ) (by simp; linarith)
  have hdom : ∀ X : Euc d, majorantAux d α δ X V ≤
      ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2) := fun X ↦ by
    dsimp [majorantAux]
    have h1 : japaneseBracketProd X V ^ (-((d : ℝ) + 1 + δ)) ≤
        ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2) := by
      rw [japaneseBracketProd_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * -((d : ℝ) + 1 + δ) = -((d : ℝ) + 1 + δ) / 2 by ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith [sq_nonneg ‖V‖]) (by linarith)
    have h2 : ((1 : ℝ) + kineticSegmentDist X V ^ 2) ^ (-((d : ℝ) + α - 1) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (kineticSegmentDist X V)])
        (by linarith)
    nlinarith [Real.rpow_pos_of_pos (japaneseBracketProd_pos X V) (-((d : ℝ) + 1 + δ)),
      Real.rpow_pos_of_pos (show 0 < (1 : ℝ) + kineticSegmentDist X V ^ 2 by positivity)
        (-((d : ℝ) + α - 1) / 2)]
  have hlint_eq : (∫⁻ X : Euc d,
      ENNReal.ofReal (((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2))) =
      ENNReal.ofReal (∫ X : Euc d, ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2)) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
  have hC₁ : 0 ≤ ∫ X : Euc d, ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2) :=
    integral_nonneg fun _ ↦ by positivity
  generalize (∫ X : Euc d, ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2)) = C₁ at hlint_eq hC₁ ⊢
  refine ((lintegral_mono fun X ↦ ENNReal.ofReal_le_ofReal (hdom X)).trans_eq hlint_eq).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hv_lb : (5 : ℝ) ^ (-((d : ℝ) + δ) / 2) ≤ ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg V]) (by linarith)
  calc C₁ = C₁ * ((5 : ℝ) ^ (((d : ℝ) + δ) / 2) * (5 : ℝ) ^ (-((d : ℝ) + δ) / 2)) := by
        rw [← Real.rpow_add (by norm_num),
          show ((d : ℝ) + δ) / 2 + -((d : ℝ) + δ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
    _ ≤ C₁ * ((5 : ℝ) ^ (((d : ℝ) + δ) / 2) * ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2)) := by
        gcongr
    _ = _ := by ring

private theorem lintegral_majorantAux_le_of_norm_gt
    {d : ℕ} (hd : 1 ≤ d) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {V : Euc d} (hV : 2 < ‖V‖) :
    (∫⁻ X : Euc d, ENNReal.ofReal (majorantAux d α δ X V)) ≤
      ENNReal.ofReal ((4 * (∫ w : Euc (d - 1), ((1 : ℝ) + ‖w‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2)) +
        (2 : ℝ) ^ ((d : ℝ) + α - 1) *
          (∫ X : Euc d, ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α) / 2))) *
          ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2)) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hV_pos : 0 < ‖V‖ := by linarith
  have hint_out : Integrable (fun X : Euc d ↦
      ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := Euc d) (r := (d : ℝ) + α) (by simp; linarith)
  have hint_perp : Integrable
      (fun w : Euc (d - 1) ↦ ((1 : ℝ) + ‖w‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := Euc (d - 1)) (r := (d : ℝ) + α - 1)
      (by simp [Nat.cast_sub hd]; linarith)
  have hl_perp : (∫⁻ w : Euc (d - 1),
      ENNReal.ofReal (((1 : ℝ) + ‖w‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2))) =
      ENNReal.ofReal (∫ w : Euc (d - 1), ((1 : ℝ) + ‖w‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2)) :=
    (ofReal_integral_eq_lintegral_ofReal hint_perp
      (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
  have hl_out : (∫⁻ X : Euc d, ENNReal.ofReal (((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α) / 2))) =
      ENNReal.ofReal (∫ X : Euc d, ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) :=
    (ofReal_integral_eq_lintegral_ofReal hint_out
      (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
  have hC₂ : 0 ≤ ∫ X : Euc d, ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α) / 2) :=
    integral_nonneg fun _ ↦ by positivity
  have hC₃ : 0 ≤ ∫ w : Euc (d - 1), ((1 : ℝ) + ‖w‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2) :=
    integral_nonneg fun _ ↦ by positivity
  generalize (∫ X : Euc d, ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) = C₂ at hl_out hC₂ ⊢
  generalize (∫ w : Euc (d - 1), ((1 : ℝ) + ‖w‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2)) = C₃
    at hl_perp hC₃ ⊢
  set u : Euc d := ‖V‖⁻¹ • V
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV_pos.le), inv_mul_cancel₀ hV_pos.ne']
  obtain ⟨Φ, _, hΦ_norm, hΦ_sub⟩ := exists_unit_ortho_chart hd hu
  rw [lintegral_comp_unit_ortho_chart Φ]
  set T : Set (ℝ × Euc (d - 1)) := {q | |q.1| ≤ 2 * ‖V‖}
  have hT_meas : MeasurableSet T :=
    (isClosed_le continuous_fst.abs continuous_const).measurableSet
  rw [← lintegral_add_compl (fun q : ℝ × Euc (d - 1) ↦
    ENNReal.ofReal (majorantAux d α δ (Φ (WithLp.toLp 2 q)) V)) hT_meas]
  have htube_dom : ∀ q ∈ T, majorantAux d α δ (Φ (WithLp.toLp 2 q)) V ≤
      ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2) *
        ((1 : ℝ) + ‖q.2‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2) := fun q _ ↦ by
    dsimp [majorantAux]
    have hj_le : japaneseBracketProd (Φ (WithLp.toLp 2 q)) V ^ (-((d : ℝ) + 1 + δ)) ≤
        ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2) := by
      rw [japaneseBracketProd_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * -((d : ℝ) + 1 + δ) = -((d : ℝ) + 1 + δ) / 2 by ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith [sq_nonneg ‖Φ (WithLp.toLp 2 q)‖]) (by linarith)
    have hdist_ge : ‖q.2‖ ≤ kineticSegmentDist (Φ (WithLp.toLp 2 q)) V := by
      refine le_kineticSegmentDist fun σ _ ↦ ?_
      have hVu : σ • V = (σ * ‖V‖) • u := by
        dsimp [u]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hV_pos.ne', mul_one]
      rw [hVu, ← Real.sqrt_sq (norm_nonneg (Φ (WithLp.toLp 2 q) - (σ * ‖V‖) • u)),
        hΦ_sub q (σ * ‖V‖)]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (q.1 - σ * ‖V‖)])
    exact mul_le_mul hj_le
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg q.2]) (by linarith))
      (by positivity) (by positivity)
  have hT_eq : T = Set.Icc (-2 * ‖V‖) (2 * ‖V‖) ×ˢ (Set.univ : Set (Euc (d - 1))) := by
    ext ⟨r, w⟩; simp [T, abs_le, neg_mul]
  have htube_int : (∫⁻ q in T, ENNReal.ofReal (majorantAux d α δ (Φ (WithLp.toLp 2 q)) V)) ≤
      ENNReal.ofReal (4 * C₃ * ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2)) := by
    set cV : ℝ≥0∞ := ENNReal.ofReal (((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2))
    calc (∫⁻ q in T, ENNReal.ofReal (majorantAux d α δ (Φ (WithLp.toLp 2 q)) V))
        ≤ ∫⁻ q in T, cV * ENNReal.ofReal (((1 : ℝ) + ‖q.2‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2)) := by
          refine setLIntegral_mono (by fun_prop) fun q hq ↦ ?_
          dsimp [cV]; rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (htube_dom q hq)
      _ = (∫⁻ _ in Set.Icc (-2 * ‖V‖) (2 * ‖V‖), cV) *
          (∫⁻ w : Euc (d - 1),
            ENNReal.ofReal (((1 : ℝ) + ‖w‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2))) := by
          rw [hT_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
          exact lintegral_prod_mul (f := fun _ : ℝ ↦ cV)
            (g := fun w : Euc (d - 1) ↦
              ENNReal.ofReal (((1 : ℝ) + ‖w‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2)))
            (by fun_prop) (by fun_prop)
      _ = ENNReal.ofReal (((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2) * (4 * ‖V‖)) *
          ENNReal.ofReal C₃ := by
          rw [hl_perp]; congr 1; dsimp [cV]
          rw [setLIntegral_const, Real.volume_Icc, show 2 * ‖V‖ - -2 * ‖V‖ = 4 * ‖V‖ by ring,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (4 * C₃ * ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
          have hv_le_br : ‖V‖ ≤ ((1 : ℝ) + ‖V‖ ^ 2) ^ (1 / 2 : ℝ) :=
            Real.sqrt_eq_rpow _ ▸ Real.le_sqrt_of_sq_le (by linarith)
          calc ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2) * (4 * ‖V‖) * C₃
              ≤ ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2) *
                  (4 * ((1 : ℝ) + ‖V‖ ^ 2) ^ (1 / 2 : ℝ)) * C₃ := by gcongr
            _ = 4 * C₃ * (((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2) *
                  ((1 : ℝ) + ‖V‖ ^ 2) ^ (1 / 2 : ℝ)) := by ring
            _ = 4 * C₃ * ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2) := by
                rw [← Real.rpow_add (by positivity)]; congr 2; ring
  have hout_dom : ∀ q ∈ Tᶜ, majorantAux d α δ (Φ (WithLp.toLp 2 q)) V ≤
      (2 : ℝ) ^ ((d : ℝ) + α - 1) * ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2) *
        ((1 : ℝ) + ‖Φ (WithLp.toLp 2 q)‖ ^ 2) ^ (-((d : ℝ) + α) / 2) := fun q hq ↦ by
    set X : Euc d := Φ (WithLp.toLp 2 q)
    have hr_gt : 2 * ‖V‖ < |q.1| := by simpa [T] using hq
    have hdist_lb : ‖X‖ / 2 ≤ kineticSegmentDist X V := by
      refine le_kineticSegmentDist fun σ hσ ↦ ?_
      have hVu : σ • V = (σ * ‖V‖) • u := by
        dsimp [u]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hV_pos.ne', mul_one]
      have hσV : |σ * ‖V‖| ≤ ‖V‖ := by
        rw [abs_mul, abs_of_nonneg hσ.1, abs_of_pos hV_pos]; nlinarith [hσ.2]
      have hdiff : |q.1| / 2 ≤ |q.1 - σ * ‖V‖| := by
        linarith [abs_sub_abs_le_abs_sub q.1 (σ * ‖V‖)]
      have hsq : (‖X‖ / 2) ^ 2 ≤ ‖X - σ • V‖ ^ 2 := by
        rw [hVu, hΦ_sub q (σ * ‖V‖), div_pow, hΦ_norm q]
        have hsq_r := pow_le_pow_left₀ (by positivity) hdiff 2
        rw [div_pow, sq_abs, sq_abs] at hsq_r; linarith [sq_nonneg ‖q.2‖]
      exact (abs_of_nonneg (by positivity : 0 ≤ ‖X‖ / 2)) ▸
        (abs_of_nonneg (norm_nonneg (X - σ • V))) ▸ sq_le_sq.mp hsq
    have hseg_ub : ((1 : ℝ) + kineticSegmentDist X V ^ 2) ^ (-((d : ℝ) + α - 1) / 2) ≤
        (2 : ℝ) ^ ((d : ℝ) + α - 1) * ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2) := by
      have hq4 : ((1 : ℝ) + ‖X‖ ^ 2) / 4 ≤ 1 + kineticSegmentDist X V ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hdist_lb 2; linarith
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hq4 (by linarith)).trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), mul_comm]; congr 1
      rw [show (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hj_ub : japaneseBracketProd X V ^ (-((d : ℝ) + 1 + δ)) ≤
        ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2) * ((1 : ℝ) + ‖X‖ ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [japaneseBracketProd_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * -((d : ℝ) + 1 + δ) = -((d : ℝ) + δ) / 2 + (-1 / 2 : ℝ) by ring,
        Real.rpow_add (by positivity)]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg ‖X‖])
          (by linarith))
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg ‖V‖]) (by norm_num))
        (by positivity) (by positivity)
    refine (mul_le_mul hj_ub hseg_ub (by positivity) (by positivity)).trans_eq ?_
    calc (((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2) * ((1 : ℝ) + ‖X‖ ^ 2) ^ (-1 / 2 : ℝ)) *
          ((2 : ℝ) ^ ((d : ℝ) + α - 1) * ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2))
        = (2 : ℝ) ^ ((d : ℝ) + α - 1) * ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2) *
            (((1 : ℝ) + ‖X‖ ^ 2) ^ (-1 / 2 : ℝ) *
              ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2)) := by ring
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 2; ring
  set pref : ℝ := (2 : ℝ) ^ ((d : ℝ) + α - 1) * ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2)
  have hpref_nn : 0 ≤ pref := by positivity
  have hout_int : (∫⁻ q in Tᶜ, ENNReal.ofReal (majorantAux d α δ (Φ (WithLp.toLp 2 q)) V)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + α - 1) * C₂ *
        ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2)) := by
    calc (∫⁻ q in Tᶜ, ENNReal.ofReal (majorantAux d α δ (Φ (WithLp.toLp 2 q)) V))
        ≤ ∫⁻ q in Tᶜ, ENNReal.ofReal
            (pref * ((1 : ℝ) + ‖Φ (WithLp.toLp 2 q)‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) :=
          setLIntegral_mono (by fun_prop) fun q hq ↦ ENNReal.ofReal_le_ofReal (hout_dom q hq)
      _ ≤ ∫⁻ q : ℝ × Euc (d - 1), ENNReal.ofReal
            (pref * ((1 : ℝ) + ‖Φ (WithLp.toLp 2 q)‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ X : Euc d, ENNReal.ofReal (pref * ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) :=
          (lintegral_comp_unit_ortho_chart Φ
            (fun X ↦ ENNReal.ofReal (pref * ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α) / 2)))).symm
      _ = ENNReal.ofReal pref * ENNReal.ofReal C₂ := by
          simp_rw [ENNReal.ofReal_mul hpref_nn]
          rw [lintegral_const_mul _ (by fun_prop), hl_out]
      _ = _ := by rw [← ENNReal.ofReal_mul hpref_nn]; congr 1; dsimp [pref]; ring
  refine (add_le_add htube_int hout_int).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private theorem exists_lintegral_majorantAux_le
    {d : ℕ} (hd : 1 ≤ d) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ K ≥ 0, ∀ V : Euc d, (∫⁻ X : Euc d, ENNReal.ofReal (majorantAux d α δ X V)) ≤
      ENNReal.ofReal (K * ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2)) := by
  have hK₁ : 0 ≤ (∫ X : Euc d, ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2)) *
      (5 : ℝ) ^ (((d : ℝ) + δ) / 2) :=
    mul_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)
  have hK₂ : 0 ≤ 4 * (∫ w : Euc (d - 1), ((1 : ℝ) + ‖w‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2)) +
      (2 : ℝ) ^ ((d : ℝ) + α - 1) *
        (∫ X : Euc d, ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) :=
    add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ by positivity))
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))
  have hb₁ := fun (V : Euc d) (hV : ‖V‖ ≤ 2) ↦ lintegral_majorantAux_le_of_norm_le hd hα hδ hV
  have hb₂ := fun (V : Euc d) (hV : 2 < ‖V‖) ↦ lintegral_majorantAux_le_of_norm_gt hd hα hδ hV
  generalize (∫ X : Euc d, ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + 1 + δ) / 2)) *
    (5 : ℝ) ^ (((d : ℝ) + δ) / 2) = K₁ at hK₁ hb₁
  generalize 4 * (∫ w : Euc (d - 1), ((1 : ℝ) + ‖w‖ ^ 2) ^ (-((d : ℝ) + α - 1) / 2)) +
    (2 : ℝ) ^ ((d : ℝ) + α - 1) *
      (∫ X : Euc d, ((1 : ℝ) + ‖X‖ ^ 2) ^ (-((d : ℝ) + α) / 2)) = K₂ at hK₂ hb₂
  refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, fun V ↦ ?_⟩
  by_cases hV : ‖V‖ ≤ 2
  · exact (hb₁ V hV).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  · exact (hb₂ V (lt_of_not_ge hV)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

/-- **Unconditional $L^1$ integrability of the weighted Hou--Zhang majorant** on
$\mathbb{R}^d \times \mathbb{R}^d$ whenever $d \ge 1$, $\alpha > 0$, $l_1, l_2 \ge 0$, and
$l_1 + l_2 < \alpha$. -/
theorem integrable_weighted_houZhangMajorant
    {d : ℕ} (hd : 1 ≤ d) {α l₁ l₂ : ℝ} (hα : 0 < α)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hl : l₁ + l₂ < α) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α p.1 p.2) volume := by
  set δ : ℝ := α - (l₁ + l₂); have hδ : 0 < δ := sub_pos.mpr hl
  have hF_meas : AEStronglyMeasurable
      (fun p : Euc d × Euc d ↦ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α p.1 p.2) volume :=
    (((measurable_fst.norm.pow_const l₁).mul (measurable_snd.norm.pow_const l₂)).mul
      (continuous_houZhangMajorant d α).measurable).aestronglyMeasurable
  have hFW : ∀ X V : Euc d,
      ‖X‖ ^ l₁ * ‖V‖ ^ l₂ * houZhangMajorant d α X V ≤ majorantAux d α δ X V := fun X V ↦ by
    dsimp [majorantAux]; rw [houZhangMajorant_def]
    have hj_pos := japaneseBracketProd_pos X V
    have hx_le := Real.rpow_le_rpow (norm_nonneg X) (norm_fst_le_japaneseBracketProd X V) hl₁
    have hv_le := Real.rpow_le_rpow (norm_nonneg V) (norm_snd_le_japaneseBracketProd X V) hl₂
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * -((d : ℝ) + α - 1) = -((d : ℝ) + α - 1) / 2 by ring]
    calc ‖X‖ ^ l₁ * ‖V‖ ^ l₂ * (japaneseBracketProd X V ^ (-((d : ℝ) + α + 1)) *
            ((1 : ℝ) + kineticSegmentDist X V ^ 2) ^ (-((d : ℝ) + α - 1) / 2))
        ≤ japaneseBracketProd X V ^ l₁ * japaneseBracketProd X V ^ l₂ *
            (japaneseBracketProd X V ^ (-((d : ℝ) + α + 1)) *
              ((1 : ℝ) + kineticSegmentDist X V ^ 2) ^ (-((d : ℝ) + α - 1) / 2)) := by gcongr
      _ = _ := by
          rw [← mul_assoc, ← Real.rpow_add hj_pos, ← Real.rpow_add hj_pos]
          congr 2; dsimp [δ]; ring
  have hW_meas : Measurable (fun p : Euc d × Euc d ↦ majorantAux d α δ p.1 p.2) := by
    unfold majorantAux
    exact (continuous_japaneseBracketProd.measurable.pow_const _).mul
      ((continuous_const.add (continuous_kineticSegmentDist.pow 2)).measurable.pow_const _)
  obtain ⟨K, hK, hslice⟩ := exists_lintegral_majorantAux_le hd hα hδ
  have hint_V : Integrable (fun V : Euc d ↦ ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := Euc d) (r := (d : ℝ) + δ) (by simp; linarith)
  refine ⟨hF_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc (∫⁻ p : Euc d × Euc d, ‖‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α p.1 p.2‖ₑ)
      ≤ ∫⁻ p : Euc d × Euc d, ENNReal.ofReal (majorantAux d α δ p.1 p.2) :=
        lintegral_mono fun p ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (houZhangMajorant_pos d α p.1 p.2).le)]
          exact ENNReal.ofReal_le_ofReal (hFW p.1 p.2)
    _ = ∫⁻ V : Euc d, ∫⁻ X : Euc d, ENNReal.ofReal (majorantAux d α δ X V) := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_symm _ hW_meas.ennreal_ofReal.aemeasurable
    _ ≤ ∫⁻ V : Euc d, ENNReal.ofReal (K * ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2)) :=
        lintegral_mono hslice
    _ = ENNReal.ofReal (∫ V : Euc d, K * ((1 : ℝ) + ‖V‖ ^ 2) ^ (-((d : ℝ) + δ) / 2)) :=
        (ofReal_integral_eq_lintegral_ofReal (hint_V.const_mul K)
          (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Unweighted $L^1$ integrability of `houZhangMajorant d α` on $\mathbb{R}^d \times \mathbb{R}^d$
for $d \ge 1$ and $\alpha > 0$. -/
theorem integrable_houZhangMajorant {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      houZhangMajorant d α p.1 p.2) volume := by
  simpa using integrable_weighted_houZhangMajorant hd hα le_rfl le_rfl (by simpa using hα)

/-- **Sharpness of the moment threshold $l_1 + l_2 < \alpha$:** when $d \ge 1$, $\alpha > 0$,
$l_1 \ge 0$, and $\alpha \le l_1 + l_2$, the weighted Hou--Zhang majorant fails to be
integrable on $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem not_integrable_houZhangMajorant_of_le
    {d : ℕ} (hd : 1 ≤ d) {α l₁ l₂ : ℝ} (hα : 0 < α) (hl₁ : 0 ≤ l₁) (hl : α ≤ l₁ + l₂) :
    ¬ Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α p.1 p.2) volume := by
  intro hint
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hNontriv : Nontrivial (Euc d) := ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    have h0 := congrArg (fun x : Euc d ↦ x.ofLp ⟨0, hd⟩) h; simp at h0⟩
  have hF_nn : ∀ p : Euc d × Euc d,
      0 ≤ ‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α p.1 p.2 := fun p ↦
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) (houZhangMajorant_pos d α p.1 p.2).le
  have hvolB_eq : volume (Metric.closedBall (0 : Euc (d - 1)) 1) =
      ENNReal.ofReal (volume.real (Metric.closedBall (0 : Euc (d - 1)) 1)) :=
    (ENNReal.ofReal_toReal
      (measure_closedBall_lt_top (x := (0 : Euc (d - 1))) (r := 1)).ne).symm
  have hvolB_pos : 0 < volume.real (Metric.closedBall (0 : Euc (d - 1)) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : Euc (d - 1)) one_pos).ne'
      measure_closedBall_lt_top.ne
  generalize volume.real (Metric.closedBall (0 : Euc (d - 1)) 1) = volB at hvolB_eq hvolB_pos
  have hdα1 : 0 ≤ (d : ℝ) + α - 1 := by linarith
  set c₀ : ℝ := (1 / 2 : ℝ) * volB * (4 : ℝ) ^ (-l₁) * (2 : ℝ) ^ (-((d : ℝ) + α + 1)) *
    Real.sqrt 2 ^ (-((d : ℝ) + α - 1))
  have hc₀ : 0 < c₀ := by positivity
  set s : ℝ := l₁ + l₂ - (d : ℝ) - α
  have hslice_lb : ∀ V ∈ (Metric.closedBall (0 : Euc d) 4)ᶜ, ENNReal.ofReal (c₀ * ‖V‖ ^ s) ≤
      ∫⁻ X : Euc d, ENNReal.ofReal (‖X‖ ^ l₁ * ‖V‖ ^ l₂ * houZhangMajorant d α X V) :=
    fun V hV ↦ by
    have hV4 : 4 < ‖V‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hV
    have hV_pos : 0 < ‖V‖ := by linarith
    set u : Euc d := ‖V‖⁻¹ • V
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV_pos.le), inv_mul_cancel₀ hV_pos.ne']
    obtain ⟨Φ, _, hΦ_norm, hΦ_sub⟩ := exists_unit_ortho_chart hd hu
    rw [lintegral_comp_unit_ortho_chart Φ]
    set cyl : Set (ℝ × Euc (d - 1)) :=
      Set.Icc (‖V‖ / 4) (3 * ‖V‖ / 4) ×ˢ Metric.closedBall (0 : Euc (d - 1)) 1
    have hcyl_meas : MeasurableSet cyl :=
      measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
    have hpt_lb : ∀ q ∈ cyl, (4 : ℝ) ^ (-l₁) * (2 : ℝ) ^ (-((d : ℝ) + α + 1)) *
        Real.sqrt 2 ^ (-((d : ℝ) + α - 1)) * ‖V‖ ^ (l₁ + l₂ - (d : ℝ) - α - 1) ≤
        ‖Φ (WithLp.toLp 2 q)‖ ^ l₁ * ‖V‖ ^ l₂ *
          houZhangMajorant d α (Φ (WithLp.toLp 2 q)) V := fun q ⟨⟨hr_lo, hr_hi⟩, hw_ball⟩ ↦ by
      set X : Euc d := Φ (WithLp.toLp 2 q)
      have hw_le : ‖q.2‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
      have hq1_nn : 0 ≤ q.1 := by linarith
      have hX_lb : ‖V‖ / 4 ≤ ‖X‖ := by
        rw [← Real.sqrt_sq (norm_nonneg X), hΦ_norm q]
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖q.2‖])
      have hX_sq_ub : ‖X‖ ^ 2 ≤ ‖V‖ ^ 2 := by
        rw [hΦ_norm q]; have : ‖q.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.2]
        nlinarith
      have hj_ub : japaneseBracketProd X V ≤ 2 * ‖V‖ :=
        japaneseBracketProd_def X V ▸ Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have hdist_ub : kineticSegmentDist X V ≤ 1 := by
        refine (kineticSegmentDist_le X V (σ := q.1 / ‖V‖)
          ⟨by positivity, (div_le_one hV_pos).mpr (by linarith)⟩).trans ?_
        have hVu : (q.1 / ‖V‖) • V = q.1 • u := by dsimp [u]; rw [div_eq_mul_inv, smul_smul]
        rw [hVu, ← Real.sqrt_sq (norm_nonneg _), hΦ_sub q q.1]
        simpa [sub_self, sq_abs] using Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩
      have hxl₁ : (4 : ℝ) ^ (-l₁) * ‖V‖ ^ l₁ ≤ ‖X‖ ^ l₁ := by
        rw [show (4 : ℝ) ^ (-l₁) * ‖V‖ ^ l₁ = (‖V‖ / 4) ^ l₁ by
          rw [div_eq_mul_inv, Real.mul_rpow hV_pos.le (by positivity), mul_comm,
            Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]]
        exact Real.rpow_le_rpow (by positivity) hX_lb hl₁
      have hj_pow : (2 : ℝ) ^ (-((d : ℝ) + α + 1)) * ‖V‖ ^ (-((d : ℝ) + α + 1)) ≤
          japaneseBracketProd X V ^ (-((d : ℝ) + α + 1)) := by
        rw [← Real.mul_rpow zero_le_two hV_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (japaneseBracketProd_pos X V) hj_ub (by linarith)
      have hd_pow : Real.sqrt 2 ^ (-((d : ℝ) + α - 1)) ≤
          Real.sqrt (1 + kineticSegmentDist X V ^ 2) ^ (-((d : ℝ) + α - 1)) :=
        Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by nlinarith [kineticSegmentDist_nonneg X V]))
          (neg_nonpos.mpr hdα1)
      have hj_pos := japaneseBracketProd_pos X V
      rw [houZhangMajorant_def]
      calc (4 : ℝ) ^ (-l₁) * (2 : ℝ) ^ (-((d : ℝ) + α + 1)) *
            Real.sqrt 2 ^ (-((d : ℝ) + α - 1)) * ‖V‖ ^ (l₁ + l₂ - (d : ℝ) - α - 1)
          = ((4 : ℝ) ^ (-l₁) * ‖V‖ ^ l₁) * ‖V‖ ^ l₂ *
              (((2 : ℝ) ^ (-((d : ℝ) + α + 1)) * ‖V‖ ^ (-((d : ℝ) + α + 1))) *
                Real.sqrt 2 ^ (-((d : ℝ) + α - 1))) := by
              rw [← show ‖V‖ ^ l₁ * ‖V‖ ^ l₂ * ‖V‖ ^ (-((d : ℝ) + α + 1)) =
                  ‖V‖ ^ (l₁ + l₂ - (d : ℝ) - α - 1) by
                rw [← Real.rpow_add hV_pos, ← Real.rpow_add hV_pos]; congr 1; ring]
              ring
        _ ≤ _ := by gcongr
    set B : ℝ := (4 : ℝ) ^ (-l₁) * (2 : ℝ) ^ (-((d : ℝ) + α + 1)) *
      Real.sqrt 2 ^ (-((d : ℝ) + α - 1)) * ‖V‖ ^ (l₁ + l₂ - (d : ℝ) - α - 1)
    calc ENNReal.ofReal (c₀ * ‖V‖ ^ s) = ENNReal.ofReal B * volume cyl := by
          dsimp [cyl]
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
            show 3 * ‖V‖ / 4 - ‖V‖ / 4 = ‖V‖ / 2 by ring, hvolB_eq,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [c₀, B, s]
          rw [← show ‖V‖ ^ (l₁ + l₂ - (d : ℝ) - α - 1) * ‖V‖ =
              ‖V‖ ^ (l₁ + l₂ - (d : ℝ) - α) by
            rw [← Real.rpow_add_one hV_pos.ne']; congr 1; ring]
          ring
      _ = ∫⁻ _ in cyl, ENNReal.ofReal B := (setLIntegral_const cyl _).symm
      _ ≤ ∫⁻ q in cyl, ENNReal.ofReal (‖Φ (WithLp.toLp 2 q)‖ ^ l₁ * ‖V‖ ^ l₂ *
            houZhangMajorant d α (Φ (WithLp.toLp 2 q)) V) :=
          setLIntegral_mono' hcyl_meas fun q hq ↦ ENNReal.ofReal_le_ofReal (hpt_lb q hq)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have htot_lt : (∫⁻ V in (Metric.closedBall (0 : Euc d) 4)ᶜ,
      ENNReal.ofReal (c₀ * ‖V‖ ^ s)) < ⊤ := by
    have hF_meas : AEMeasurable (fun p : Euc d × Euc d ↦
        ENNReal.ofReal (‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α p.1 p.2))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    calc (∫⁻ V in (Metric.closedBall (0 : Euc d) 4)ᶜ, ENNReal.ofReal (c₀ * ‖V‖ ^ s))
        ≤ ∫⁻ V in (Metric.closedBall (0 : Euc d) 4)ᶜ,
            ∫⁻ X : Euc d, ENNReal.ofReal (‖X‖ ^ l₁ * ‖V‖ ^ l₂ * houZhangMajorant d α X V) :=
          setLIntegral_mono' Metric.isClosed_closedBall.measurableSet.compl hslice_lb
      _ ≤ ∫⁻ V : Euc d, ∫⁻ X : Euc d,
            ENNReal.ofReal (‖X‖ ^ l₁ * ‖V‖ ^ l₂ * houZhangMajorant d α X V) :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ p : Euc d × Euc d,
            ENNReal.ofReal (‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α p.1 p.2) := by
          rw [Measure.volume_eq_prod, lintegral_prod_symm _ hF_meas]
      _ ≤ ∫⁻ p : Euc d × Euc d, ‖‖p.1‖ ^ l₁ * ‖p.2‖ ^ l₂ * houZhangMajorant d α p.1 p.2‖ₑ :=
          lintegral_mono fun p ↦ (Real.eNorm_eq_ofReal (hF_nn p)).symm.le
      _ < ⊤ := hint.2
  have hint_on : IntegrableOn (fun V : Euc d ↦ c₀ * ‖V‖ ^ s)
      (Metric.closedBall (0 : Euc d) 4)ᶜ volume := by
    refine ⟨(by fun_prop : Measurable fun V : Euc d ↦ c₀ * ‖V‖ ^ s).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]; refine lt_of_le_of_lt (lintegral_mono fun V ↦ ?_) htot_lt
    rw [Real.eNorm_eq_ofReal (mul_nonneg hc₀.le (Real.rpow_nonneg (norm_nonneg V) s))]
  have hint_rpow : IntegrableOn (fun V : Euc d ↦ ‖V‖ ^ s)
      (Metric.closedBall (0 : Euc d) 4)ᶜ volume := by
    simpa [IntegrableOn, inv_mul_cancel_left₀ hc₀.ne'] using Integrable.const_mul hint_on c₀⁻¹
  rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := Euc d)
    (by norm_num : (0 : ℝ) < 4),
    show (Module.finrank ℝ (Euc d) : ℝ) = (d : ℝ) by simp] at hint_rpow
  dsimp [s] at hint_rpow; linarith

end MajorantIntegrability

/-! ### 4. Unconditional Kolmogorov Gaussian Base Case -/

section KolmogorovBaseCase

private def kolmogorovQuadCLM (d : ℕ) : (Euc d × Euc d) →L[ℝ] WithLp 2 (Euc d × Euc d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc d)).symm.toContinuousLinearMap.comp
    ((Real.sqrt 3 • (ContinuousLinearMap.fst ℝ (Euc d) (Euc d) +
      (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ (Euc d) (Euc d))).prod
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ (Euc d) (Euc d)))

private theorem norm_sq_kolmogorovQuadCLM (d : ℕ) (X V : Euc d) :
    ‖kolmogorovQuadCLM d (X, V)‖ ^ 2 = 3 * ‖X + (1 / 2 : ℝ) • V‖ ^ 2 + ‖V‖ ^ 2 / 4 := by
  have happ : kolmogorovQuadCLM d (X, V) =
      WithLp.toLp 2 (Real.sqrt 3 • (X + (1 / 2 : ℝ) • V), (1 / 2 : ℝ) • V) := rfl
  rw [happ, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [Real.sq_sqrt (by norm_num)]; ring

private theorem kolmogorovQuadCLM_coercive (d : ℕ) (X V : Euc d) :
    (1 / 6 : ℝ) * (‖X‖ ^ 2 + ‖V‖ ^ 2) ≤ ‖kolmogorovQuadCLM d (X, V)‖ ^ 2 := by
  rw [norm_sq_kolmogorovQuadCLM]
  have htri : ‖X‖ ≤ ‖X + (1 / 2 : ℝ) • V‖ + (1 / 2 : ℝ) * ‖V‖ := by
    calc ‖X‖ = ‖(X + (1 / 2 : ℝ) • V) - (1 / 2 : ℝ) • V‖ := by congr 1; module
      _ ≤ ‖X + (1 / 2 : ℝ) • V‖ + ‖(1 / 2 : ℝ) • V‖ := norm_sub_le _ _
      _ = ‖X + (1 / 2 : ℝ) • V‖ + (1 / 2 : ℝ) * ‖V‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have := pow_le_pow_left₀ (norm_nonneg X) htri 2
  nlinarith [sq_nonneg (‖X + (1 / 2 : ℝ) • V‖ - (1 / 2 : ℝ) * ‖V‖)]

/-- **Unconditional verification of `HouZhangKernelEstimateHypothesis d 2`** for the Kolmogorov
Gaussian kinetic heat kernel $H_2(t, x, v)$ in every dimension $d \in \mathbb{N}$. -/
theorem houZhangKernelEstimateHypothesis_two (d : ℕ) :
    HouZhangKernelEstimateHypothesis d 2 := by
  rw [houZhangKernelEstimateHypothesis_iff]; intro m n
  set W := WithLp 2 (Euc d × Euc d); set L := kolmogorovQuadCLM d
  set cd : ℝ := (Real.sqrt 3 / (2 * Real.pi)) ^ d; have hcd_pos : 0 < cd := by positivity
  obtain ⟨Cg, hCg⟩ := TauCeti.exists_norm_iteratedFDeriv_exp_neg_mul_norm_sq_le (E := W) (m + n)
  set C₁ : ℝ := cd * max Cg 1 * max ‖L‖ 1 ^ (m + n); have hC₁_pos : 0 < C₁ := by positivity
  set N : ℕ := d + 2; have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set C₂ : ℝ := (12 * (N : ℝ)) ^ N; have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun {t} ht x v ↦ ?_⟩
  rw [norm_mixedIteratedFDeriv_kineticHeatKernel_scaling (by norm_num : (0 : ℝ) < 2) ht m n x v]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  set X : Euc d := t ^ (-(1 / (2 : ℝ)) - 1) • x; set V : Euc d := t ^ (-(1 / (2 : ℝ))) • v
  have hH1_eq : (fun p : Euc d × Euc d ↦ kineticHeatKernel 2 1 p.1 p.2) =
      cd • ((fun w : W ↦ Real.exp (-(1 * ‖w‖ ^ 2))) ∘ L) := by
    ext p; rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      kineticHeatKernel_two_eq (V := Euc d) one_pos p.1 p.2]
    simp only [finrank_euclideanSpace, Fintype.card_fin, one_pow, mul_one, div_one, one_mul]
    congr 2; rw [norm_sq_kolmogorovQuadCLM]; ring
  have hexp_cd : ContDiff ℝ (m + n : ℕ) (fun w : W ↦ Real.exp (-(1 * ‖w‖ ^ 2))) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)).neg
  have hunit : ‖mixedIteratedFDeriv m n (fun p ↦ kineticHeatKernel 2 1 p.1 p.2) X V‖ ≤
      C₁ * Real.exp (-((‖X‖ ^ 2 + ‖V‖ ^ 2) / 12)) := by
    have hcd1 : ContDiff ℝ (m + n : ℕ) (fun p : Euc d × Euc d ↦ kineticHeatKernel 2 1 p.1 p.2) :=
      (contDiff_kineticHeatKernel (by norm_num) one_pos).of_le (by exact_mod_cast le_top)
    refine (norm_mixedIteratedFDeriv_le_iteratedFDeriv hcd1 X V).trans ?_
    rw [hH1_eq, iteratedFDeriv_const_smul_apply (hexp_cd.comp L.contDiff).contDiffAt,
      L.iteratedFDeriv_comp_right hexp_cd (X, V) le_rfl, norm_smul,
      Real.norm_of_nonneg hcd_pos.le]
    have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ (m + n) (fun w : W ↦ Real.exp (-(1 * ‖w‖ ^ 2))) (L (X, V)))
      (fun _ : Fin (m + n) ↦ L)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcomp
    have hg_le : ‖iteratedFDeriv ℝ (m + n) (fun w : W ↦ Real.exp (-(1 * ‖w‖ ^ 2))) (L (X, V))‖ ≤
        max Cg 1 * Real.exp (-(1 * ‖L (X, V)‖ ^ 2) / 2) := by
      have hg0 := hCg 1 zero_le_one (L (X, V))
      simp only [Real.sqrt_one, one_pow, mul_one] at hg0
      exact hg0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hexp_le : Real.exp (-(1 * ‖L (X, V)‖ ^ 2) / 2) ≤
        Real.exp (-((‖X‖ ^ 2 + ‖V‖ ^ 2) / 12)) :=
      Real.exp_le_exp.mpr (by linarith [kolmogorovQuadCLM_coercive d X V])
    have hL_pow : ‖L‖ ^ (m + n) ≤ max ‖L‖ 1 ^ (m + n) :=
      pow_le_pow_left₀ (norm_nonneg L) (le_max_left _ _) _
    calc cd * ‖(iteratedFDeriv ℝ (m + n) (fun w : W ↦ Real.exp (-(1 * ‖w‖ ^ 2)))
            (L (X, V))).compContinuousLinearMap fun _ ↦ L‖
        ≤ cd * (‖iteratedFDeriv ℝ (m + n) (fun w : W ↦ Real.exp (-(1 * ‖w‖ ^ 2)))
            (L (X, V))‖ * ‖L‖ ^ (m + n)) := by gcongr
      _ ≤ cd * ((max Cg 1 * Real.exp (-((‖X‖ ^ 2 + ‖V‖ ^ 2) / 12))) * max ‖L‖ 1 ^ (m + n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hg_le.trans
            (mul_le_mul_of_nonneg_left hexp_le (by positivity))) hL_pow
            (by positivity) (by positivity)) hcd_pos.le
      _ = C₁ * Real.exp (-((‖X‖ ^ 2 + ‖V‖ ^ 2) / 12)) := by dsimp [C₁]; ring
  have hexp_dom : Real.exp (-((‖X‖ ^ 2 + ‖V‖ ^ 2) / 12)) ≤ C₂ * houZhangMajorant d 2 X V := by
    set s : ℝ := ‖X‖ ^ 2 + ‖V‖ ^ 2; have hs_nn : 0 ≤ s := by positivity
    have h1 : 1 + s ≤ (12 * (N : ℝ)) * Real.exp (s / (12 * (N : ℝ))) := by
      have h12 : (1 : ℝ) ≤ 12 * (N : ℝ) := by dsimp [N]; norm_cast; omega
      exact (show 1 + s ≤ (12 * (N : ℝ)) * (s / (12 * (N : ℝ)) + 1) by
        field_simp [hN_pos.ne']; linarith).trans
        (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    have hpow : (1 + s) ^ N ≤ C₂ * Real.exp (s / 12) := by
      calc (1 + s) ^ N ≤ ((12 * (N : ℝ)) * Real.exp (s / (12 * (N : ℝ)))) ^ N :=
            pow_le_pow_left₀ (by positivity) h1 N
        _ = C₂ * Real.exp (s / 12) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp [hN_pos.ne']
    have hmaj_lb : ((1 + s) ^ N)⁻¹ ≤ houZhangMajorant d 2 X V := by
      rw [houZhangMajorant_def]; have hj_pos := japaneseBracketProd_pos X V
      have hseg_le : Real.sqrt (1 + kineticSegmentDist X V ^ 2) ≤ japaneseBracketProd X V := by
        rw [japaneseBracketProd_def]; refine Real.sqrt_le_sqrt ?_
        have := pow_le_pow_left₀ (kineticSegmentDist_nonneg X V)
          (kineticSegmentDist_le_norm_fst X V) 2
        linarith [sq_nonneg ‖V‖]
      have hseg_pow : japaneseBracketProd X V ^ (-((d : ℝ) + 2 - 1)) ≤
          Real.sqrt (1 + kineticSegmentDist X V ^ 2) ^ (-((d : ℝ) + 2 - 1)) :=
        Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr (by positivity)) hseg_le (by linarith)
      calc ((1 + s) ^ N)⁻¹ = japaneseBracketProd X V ^ (-((d : ℝ) + 2 + 1)) *
              japaneseBracketProd X V ^ (-((d : ℝ) + 2 - 1)) := by
            rw [← Real.rpow_add hj_pos, japaneseBracketProd_def, Real.sqrt_eq_rpow,
              ← Real.rpow_mul (by positivity),
              show 1 + ‖X‖ ^ 2 + ‖V‖ ^ 2 = 1 + s by dsimp [s]; ring,
              show (1 / 2 : ℝ) * (-((d : ℝ) + 2 + 1) + -((d : ℝ) + 2 - 1)) = -(N : ℝ) by
                dsimp [N]; push_cast; ring,
              Real.rpow_neg (by positivity), Real.rpow_natCast]
        _ ≤ _ := by gcongr
    have hpN : 0 < (1 + s) ^ N := by positivity
    refine (show Real.exp (-(s / 12)) ≤ C₂ * ((1 + s) ^ N)⁻¹ by
      calc Real.exp (-(s / 12)) = Real.exp (-(s / 12)) * ((1 + s) ^ N * ((1 + s) ^ N)⁻¹) := by
            rw [mul_inv_cancel₀ hpN.ne', mul_one]
        _ ≤ Real.exp (-(s / 12)) * ((C₂ * Real.exp (s / 12)) * ((1 + s) ^ N)⁻¹) := by gcongr
        _ = C₂ * (Real.exp (-(s / 12)) * Real.exp (s / 12)) * ((1 + s) ^ N)⁻¹ := by ring
        _ = C₂ * ((1 + s) ^ N)⁻¹ := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]).trans
      (mul_le_mul_of_nonneg_left hmaj_lb hC₂_pos.le)
  have ht_pos : 0 ≤ t ^ (-((2 * (d : ℝ) + (m : ℝ) + (n : ℝ)) / 2) - (m : ℝ) - (d : ℝ)) :=
    (Real.rpow_pos_of_pos ht _).le
  calc t ^ (-((2 * (d : ℝ) + (m : ℝ) + (n : ℝ)) / 2) - (m : ℝ) - (d : ℝ)) *
        ‖mixedIteratedFDeriv m n (fun p : Euc d × Euc d ↦ kineticHeatKernel 2 1 p.1 p.2) X V‖
      ≤ t ^ (-((2 * (d : ℝ) + (m : ℝ) + (n : ℝ)) / 2) - (m : ℝ) - (d : ℝ)) *
          (C₁ * (C₂ * houZhangMajorant d 2 X V)) := by
        gcongr; exact hunit.trans (mul_le_mul_of_nonneg_left hexp_dom hC₁_pos.le)
    _ = C₁ * C₂ * t ^ (-((2 * (d : ℝ) + (m : ℝ) + (n : ℝ)) / 2) - (m : ℝ) - (d : ℝ)) *
          houZhangMajorant d 2 X V := by ring

end KolmogorovBaseCase

end FractionalKineticKernel
end
