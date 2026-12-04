module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.PressureRiesz

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Slicewise Distributional Pressure Poisson Identity for $L^4_{t,x}$ Leray–Hopf Solutions

Connects the real $L^2(\mathbb{R}^3)$ Riesz–Hessian multiplier `hessianRealCLM` constructed in
`PaperLib.Analysis.IncompressibleNavierStokesRegularity.PressureRiesz` to second directional
derivatives of the Laplacian on Schwartz functions and smooth compactly supported test functions,
and derives the global slicewise distributional Poisson equation
$\Delta_x \pi(\cdot, t) = -\sum_{i,j=0}^2 \partial_{x_i}\partial_{x_j}(u_i u_j(\cdot, t))$ on
almost every time slice $t \in (0, T)$ alongside $L^2 \cap L^{3/2}$ space-time pressure bounds.

## Main declarations
* `IncompressibleNavierStokes.hessianRealCLM_toLp_laplacian`: on every real Schwartz function
  $\varphi \in \mathcal{S}(\mathbb{R}^3, \mathbb{R})$,
  `hessianRealCLM i j ((Δ φ).toLp 2) = (∂_{e_i} ∂_{e_j} φ).toLp 2`.
* `IncompressibleNavierStokes.integral_mul_laplacian_eq_of_hessianRealCLM_pairing`: slicewise
  distributional Poisson identity against Schwartz functions for any real-valued function $p$
  satisfying the Riesz–Hessian pairing identity with $w_i w_j$.
* `IncompressibleNavierStokes.integral_mul_laplacian_eq_of_contDiff_hasCompactSupport`: slicewise
  distributional Poisson identity against smooth compactly supported test functions
  $\varphi \in C_c^\infty(\mathbb{R}^3, \mathbb{R})$.
* `IncompressibleNavierStokes.exists_rieszPressure_poisson_of_lerayHopf_l4`: existence of a
  jointly measurable Calderón–Zygmund pressure $\pi \in L^2 \cap L^{3/2}(\mathbb{R}^3 \times
  (0, T))$ satisfying the slicewise distributional Poisson identity on almost every time slice
  $t \in (0, T)$ simultaneously for all $\varphi \in C_c^\infty(\mathbb{R}^3, \mathbb{R})$.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Set Filter
open scoped ContDiff ENNReal Laplacian LineDeriv SchwartzMap

private lemma toLp_postcompCLM_eq_compLpL {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (φ : 𝓢(Vec3, F)) :
    (φ.postcompCLM L).toLp 2 (volume : Measure Vec3) =
      L.compLpL 2 (volume : Measure Vec3) (φ.toLp 2 (volume : Measure Vec3)) := by
  apply Lp.ext
  filter_upwards [(φ.postcompCLM L).coeFn_toLp 2 volume,
    L.coeFn_compLpL (φ.toLp 2 (volume : Measure Vec3)), φ.coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.postcompCLM_apply]

/-- On any real Schwartz function $\varphi \in \mathcal{S}(\mathbb{R}^3, \mathbb{R})$, the real
Hessian Fourier multiplier `hessianRealCLM i j` maps $\Delta \varphi \in L^2(\mathbb{R}^3)$ to
$\partial_{e_i}\partial_{e_j}\varphi \in L^2(\mathbb{R}^3)$. -/
theorem hessianRealCLM_toLp_laplacian (i j : Fin 3) (φ : 𝓢(Vec3, ℝ)) :
    hessianRealCLM i j ((Δ φ).toLp 2 (volume : Measure Vec3)) =
      (∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)).toLp 2
        (volume : Measure Vec3) := by
  let φc : 𝓢(Vec3, ℂ) := φ.postcompCLM Complex.ofRealCLM
  have hof : Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3)
      ((Δ φ).toLp 2 (volume : Measure Vec3)) = (Δ φc).toLp 2 (volume : Measure Vec3) := by
    rw [← toLp_postcompCLM_eq_compLpL Complex.ofRealCLM (Δ φ), TauCeti.laplacian_postcompCLM]
  rw [hessianRealCLM_apply, hof,
    ← SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_fourierMultiplierCLM φc
      (single i (1 : ℝ)) (single j (1 : ℝ))]
  have hderiv : ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φc) =
      (∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)).postcompCLM
        Complex.ofRealCLM := by
    rw [TauCeti.lineDerivOp_postcompCLM, TauCeti.lineDerivOp_postcompCLM]
  rw [hderiv, toLp_postcompCLM_eq_compLpL Complex.ofRealCLM]
  set f : Lp ℝ 2 (volume : Measure Vec3) :=
    (∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)).toLp 2
      (volume : Measure Vec3)
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL
      (Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) f),
    Complex.ofRealCLM.coeFn_compLpL f] with x h1 h2
  rw [h1, h2]
  simp

/-- Slicewise distributional Poisson identity against real Schwartz test functions for any
$p : \mathbb{R}^3 \to \mathbb{R}$ satisfying the Riesz–Hessian pairing identity with $w_i w_j$. -/
theorem integral_mul_laplacian_eq_of_hessianRealCLM_pairing {p : Vec3 → ℝ} {w : Vec3 → Vec3}
    (hpair : ∀ g : Lp ℝ 2 (volume : Measure Vec3),
      ∫ x : Vec3, p x * g x =
        -∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x : Vec3, (w x i * w x j) * hessianRealCLM i j g x)
    (φ : 𝓢(Vec3, ℝ)) :
    ∫ x : Vec3, p x * Δ (φ : Vec3 → ℝ) x =
      -∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x : Vec3, (w x i * w x j) *
          ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x := by
  let g : Lp ℝ 2 (volume : Measure Vec3) := (Δ φ).toLp 2 (volume : Measure Vec3)
  have hL : ∫ x : Vec3, p x * Δ (φ : Vec3 → ℝ) x = ∫ x : Vec3, p x * g x := by
    refine integral_congr_ae ?_
    filter_upwards [(Δ φ).coeFn_toLp 2 volume] with x hx
    rw [hx, SchwartzMap.laplacian_apply]
  rw [hL, hpair g]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show hessianRealCLM i j g =
      (∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)).toLp 2
        (volume : Measure Vec3) from hessianRealCLM_toLp_laplacian i j φ]
  refine integral_congr_ae ?_
  filter_upwards [(∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ)).coeFn_toLp 2
    volume] with x hx
  rw [hx]

/-- Slicewise distributional Poisson identity against any smooth compactly supported test function
$\varphi \in C_c^\infty(\mathbb{R}^3, \mathbb{R})$ for any $p$ satisfying the Riesz–Hessian
pairing identity with $w_i w_j$. -/
theorem integral_mul_laplacian_eq_of_contDiff_hasCompactSupport {p : Vec3 → ℝ} {w : Vec3 → Vec3}
    (hpair : ∀ g : Lp ℝ 2 (volume : Measure Vec3),
      ∫ x : Vec3, p x * g x =
        -∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x : Vec3, (w x i * w x j) * hessianRealCLM i j g x)
    {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    ∫ x : Vec3, p x * Δ φ x =
      -∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x : Vec3, (w x i * w x j) *
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y (single j (1 : ℝ))) x (single i (1 : ℝ)) := by
  let φS : 𝓢(Vec3, ℝ) := hφ_cs.toSchwartzMap hφ
  have hφS_coe : (φS : Vec3 → ℝ) = φ := funext (HasCompactSupport.toSchwartzMap_toFun hφ_cs hφ)
  have h1 := integral_mul_laplacian_eq_of_hessianRealCLM_pairing hpair φS
  rw [hφS_coe] at h1
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  let dj : 𝓢(Vec3, ℝ) := ∂_{(single j (1 : ℝ) : Vec3)} φS
  have hd1 : (dj : Vec3 → ℝ) = fun y ↦ lineDeriv ℝ φ y (single j (1 : ℝ)) := funext fun y ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hφS_coe,
      (hφ.differentiable (by simp) y).lineDeriv_eq_fderiv]
  have hd2 : ∂_{(single i (1 : ℝ) : Vec3)} dj x =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y (single j (1 : ℝ))) x (single i (1 : ℝ)) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hd1]
    have hdiff : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ φ y (single j (1 : ℝ))) x := by
      have heq : (fun y ↦ lineDeriv ℝ φ y (single j (1 : ℝ))) =
          fun y ↦ fderiv ℝ φ y (single j (1 : ℝ)) :=
        funext fun y ↦ (hφ.differentiable (by simp) y).lineDeriv_eq_fderiv
      rw [heq]
      exact (((hφ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable
        one_ne_zero) x
    exact hdiff.lineDeriv_eq_fderiv.symm
  rw [hd2]

/-- Global Calderón–Zygmund pressure $\pi \in L^2 \cap L^{3/2}(\mathbb{R}^3 \times (0, T))$ for a
Leray–Hopf weak solution $u$ with $\|u\|^4 \in L^1(\mathbb{R}^3 \times (0, T))$, satisfying the
slicewise distributional Poisson equation
$\int_{\mathbb{R}^3} \pi(x, t)\,\Delta \varphi(x)\,dx =
-\sum_{i,j} \int_{\mathbb{R}^3} u_i(x, t) u_j(x, t)\,\partial_{x_i}\partial_{x_j}\varphi(x)\,dx$
for almost every $t \in (0, T)$ and every $\varphi \in C_c^\infty(\mathbb{R}^3, \mathbb{R})$. -/
theorem exists_rieszPressure_poisson_of_lerayHopf_l4 {T : ℝ} {u₀ : Vec3 → Vec3}
    {u : Spacetime3 → Vec3}
    (hu : IsLerayHopfWeakSolution T u₀ u)
    (hl4 : IntegrableOn (fun z ↦ ‖u z‖ ^ 4) (univ ×ˢ Ioo 0 T) volume) :
    ∃ π : Spacetime3 → ℝ,
      AEStronglyMeasurable π (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
      MemLp π 2 (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
      IntegrableOn (fun z ↦ |π z| ^ 2) (univ ×ˢ Ioo 0 T) volume ∧
      IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (univ ×ˢ Ioo 0 T) volume ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∀ φ : Vec3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ x : Vec3, π (x, t) * Δ φ x =
            -∑ i : Fin 3, ∑ j : Fin 3,
              ∫ x : Vec3, (u (x, t) i * u (x, t) j) *
                lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y (single j (1 : ℝ))) x
                  (single i (1 : ℝ)) := by
  obtain ⟨π, hπ_meas, hπ2, hπ32, hpair⟩ := exists_rieszPressure_of_lerayHopf_l4 hu hl4
  have hπ_sq : IntegrableOn (fun z ↦ |π z| ^ 2) (univ ×ˢ Ioo 0 T) volume := by
    change Integrable (fun z ↦ |π z| ^ 2) (volume.restrict (univ ×ˢ Ioo 0 T))
    simpa only [Real.norm_eq_abs] using hπ2.norm.integrable_sq
  refine ⟨π, hπ_meas, hπ2, hπ_sq, hπ32, ?_⟩
  filter_upwards [hpair] with t ⟨_, _, hpair_t⟩ φ hφ hφ_cs
  exact integral_mul_laplacian_eq_of_contDiff_hasCompactSupport hpair_t hφ hφ_cs

end IncompressibleNavierStokes

end
