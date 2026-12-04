module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.Convection

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Distributional Pressure Poisson Equation

Derives the slice-wise weak pressure Poisson equation
$\int_{B_{2a}} \pi(\cdot, t) \Delta \theta = \int_{B_{2a}} \langle (u \cdot \nabla) u(\cdot, t),
\nabla \theta \rangle$ for suitable weak solutions on $B_{2a} \times (t_1, t_2)$.

## Main declarations
* `IncompressibleNavierStokes.ae_integral_pressure_mul_laplacian_eq_convectiveForce`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open ContinuousLinearMap EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions Gradient Laplacian RealInnerProductSpace Topology

/-! ### Classical calculus identities for scalar test potentials -/

private lemma tsupport_gradient_subset (f : Vec3 → ℝ) : tsupport (∇ f) ⊆ tsupport f :=
  closure_minimal (fun _ hx ↦ by_contra fun h ↦ hx (TauCeti.gradient_of_notMem_tsupport h))
    (isClosed_tsupport f)

private lemma fderiv_fderiv_comm {f : Vec3 → ℝ} (hf : ContDiff ℝ ∞ f) (v w x : Vec3) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w = fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
  have heq (u z : Vec3) : fderiv ℝ (fun y ↦ fderiv ℝ f y u) x z =
      (fderiv ℝ (fderiv ℝ f) x z) u := by
    let ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
    have hd := (ev.hasFDerivAt.comp x h1.hasFDerivAt).fderiv
    simpa [ev, Function.comp_def] using congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L z) hd
  rw [heq v w, heq w v]
  exact ((hf.contDiffAt.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt
    (by norm_num)).eq w v

private lemma gradient_apply_eq_fderiv (f : Vec3 → ℝ) (x : Vec3)
    (i : Fin 3) : ∇ f x i = fderiv ℝ f x (single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

private lemma spatialDiv_gradient_eq_laplacian {θ : Vec3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (x : Vec3) :
    spatialDiv (∇ θ) x = Δ θ x := by
  have hθf : DifferentiableAt ℝ (fderiv ℝ θ) x :=
    (hθ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
  rw [spatialDiv_apply, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (basisFun (Fin 3) ℝ) hθf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ ∇ θ y i) = fun y ↦ fderiv ℝ θ y (single i 1) :=
    funext fun y ↦ gradient_apply_eq_fderiv θ y i
  rw [hfun]
  simp

private lemma laplacian_gradient_apply_eq_gradient_laplacian {θ : Vec3 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (i : Fin 3) (x : Vec3) :
    Δ (fun y ↦ ∇ θ y i) x = ∇ (Δ θ) x i := by
  have hfun_i : (fun y ↦ ∇ θ y i) = fun y ↦ fderiv ℝ θ y (single i 1) :=
    funext fun y ↦ gradient_apply_eq_fderiv θ y i
  have hgi_cd : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ θ y (single i 1)) :=
    (hθ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hgi_f : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ fderiv ℝ θ y (single i 1))) x :=
    (hgi_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
  have hΔ_eq : Δ θ = fun y ↦ ∑ j : Fin 3,
      fderiv ℝ (fun z ↦ fderiv ℝ θ z (single j 1)) y (single j 1) := funext fun y ↦ by
    have hf := (hθ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero y
    simpa using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (basisFun (Fin 3) ℝ) hf
  have hterm_cd (j : Fin 3) : ContDiff ℝ ∞ (fun y ↦
      fderiv ℝ (fun z ↦ fderiv ℝ θ z (single j 1)) y (single j 1)) :=
    (((hθ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiff_const
  rw [hfun_i, gradient_apply_eq_fderiv (Δ θ),
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (basisFun (Fin 3) ℝ) hgi_f, hΔ_eq]
  have hfderiv_sum : fderiv ℝ (fun y ↦ ∑ j : Fin 3,
        fderiv ℝ (fun z ↦ fderiv ℝ θ z (single j 1)) y (single j 1)) x (single i 1) =
      ∑ j : Fin 3, fderiv ℝ (fun y ↦
        fderiv ℝ (fun z ↦ fderiv ℝ θ z (single j 1)) y (single j 1)) x (single i 1) := by
    have hd : HasFDerivAt (fun y ↦ ∑ j : Fin 3,
          fderiv ℝ (fun z ↦ fderiv ℝ θ z (single j 1)) y (single j 1))
        (∑ j : Fin 3, fderiv ℝ (fun y ↦
          fderiv ℝ (fun z ↦ fderiv ℝ θ z (single j 1)) y (single j 1)) x) x :=
      HasFDerivAt.fun_sum fun j _ ↦ ((hterm_cd j).differentiable (by simp) x).hasFDerivAt
    rw [hd.fderiv, sum_apply]
  rw [hfderiv_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [basisFun_apply]
  have hswap1 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ θ z (single i 1)) y (single j 1)) =
      fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ θ z (single j 1)) y (single i 1) :=
    funext fun y ↦ fderiv_fderiv_comm hθ (single i 1) (single j 1) y
  rw [hswap1]
  have hfj_cd : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ θ z (single j 1)) :=
    (hθ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact fderiv_fderiv_comm hfj_cd (single i 1) (single j 1) x

/-! ### Part 1: Weak pressure Poisson equation on $B_{2a} \times (t_1, t_2)$ -/

private lemma integral_velGradPairing_hessian_eq_zero {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} (hdiv : IsDistributionalDivFreeOn Ω w)
    (hG : HasWeakVelGradOn Ω w G) {θ : Vec3 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ_cs : HasCompactSupport θ) (hθ_sub : tsupport θ ⊆ Ω) :
    ∫ x in Ω, velGradPairing (G x) (fun i j ↦ ∇ (fun y ↦ ∇ θ y i) x j) = 0 := by
  have hF := (hasWeakVelGradOn_iff_hasWeakFDerivOn hΩ).mp hG
  have hgrad_cd : ContDiff ℝ ∞ (∇ θ) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (hθ.fderiv_right (m := ∞) (by simp))
  have hgi_cd (i : Fin 3) : ContDiff ℝ ∞ (fun y ↦ ∇ θ y i) :=
    (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hgrad_cd
  have hgi_supp (i : Fin 3) : tsupport (fun y ↦ ∇ θ y i) ⊆ tsupport θ :=
    (tsupport_comp_subset (f := ∇ θ) (g := fun v : Vec3 ↦ v i) rfl).trans
      (tsupport_gradient_subset θ)
  have hgi_cs (i : Fin 3) : HasCompactSupport (fun y ↦ ∇ θ y i) :=
    hθ_cs.of_isClosed_subset (isClosed_tsupport _) (hgi_supp i)
  let φ_tf (i : Fin 3) : 𝓓(⟨Ω, hΩ⟩, ℝ) :=
    ⟨fun y ↦ ∇ θ y i, hgi_cd i, hgi_cs i, (hgi_supp i).trans hθ_sub⟩
  have hterm (i : Fin 3) :
      ∫ x, ⟪∇ (fun y ↦ ∇ θ y i) x, WithLp.toLp 2 (G x i)⟫ =
        -∫ x, ∇ (Δ θ) x i * w x i := by
    have hlap := (hF i).integral_laplacian_smul_eq_neg_integral_inner (φ_tf i)
    have hptL : (fun x ↦ Δ (φ_tf i : Vec3 → ℝ) x • w x i) = fun x ↦ ∇ (Δ θ) x i * w x i :=
      funext fun x ↦ by
        change Δ (fun y ↦ ∇ θ y i) x * w x i = ∇ (Δ θ) x i * w x i
        rw [laplacian_gradient_apply_eq_gradient_laplacian hθ i x]
    rw [hptL] at hlap
    change ∫ x, ⟪∇ (φ_tf i : Vec3 → ℝ) x, WithLp.toLp 2 (G x i)⟫ = _
    linarith
  have hint_L (i : Fin 3) :
      Integrable (fun x ↦ ⟪∇ (fun y ↦ ∇ θ y i) x, WithLp.toLp 2 (G x i)⟫) volume := by
    have hsum : Integrable (fun x ↦ ∑ j : Fin 3, G x i j * ∇ (fun y ↦ ∇ θ y i) x j) volume := by
      refine integrable_finsetSum _ fun j _ ↦ ?_
      have hcd : ContDiff ℝ ∞ (fun x ↦ ∇ (fun y ↦ ∇ θ y i) x j) :=
        (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp
          ((InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp
            ((hgi_cd i).fderiv_right (m := ∞) (by simp)))
      have hsupp : tsupport (fun x ↦ ∇ (fun y ↦ ∇ θ y i) x j) ⊆ tsupport (fun y ↦ ∇ θ y i) :=
        (tsupport_comp_subset (f := ∇ (fun y ↦ ∇ θ y i)) (g := fun v : Vec3 ↦ v j) rfl).trans
          (tsupport_gradient_subset _)
      let ψ : 𝓓(⟨Ω, hΩ⟩, ℝ) :=
        ⟨fun x ↦ ∇ (fun y ↦ ∇ θ y i) x j, hcd,
          (hgi_cs i).of_isClosed_subset (isClosed_tsupport _) hsupp,
          (hsupp.trans (hgi_supp i)).trans hθ_sub⟩
      have hi : Integrable (fun x ↦ (ψ : Vec3 → ℝ) x * G x i j) volume :=
        ψ.integrable_smul (hG.2.1 i j)
      exact hi.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
    refine hsum.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [PiLp.inner_apply]; simp
  have hint_R (i : Fin 3) : Integrable (fun x ↦ ∇ (Δ θ) x i * w x i) volume := by
    have hcd : ContDiff ℝ ∞ (fun x ↦ ∇ (Δ θ) x i) :=
      (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp
        ((InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp
          ((hθ.laplacian (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)))
    have hsupp : tsupport (fun x ↦ ∇ (Δ θ) x i) ⊆ tsupport θ :=
      (tsupport_comp_subset (f := ∇ (Δ θ)) (g := fun v : Vec3 ↦ v i) rfl).trans
        ((tsupport_gradient_subset (Δ θ)).trans (TauCeti.tsupport_laplacian_subset θ))
    let ψ : 𝓓(⟨Ω, hΩ⟩, ℝ) :=
      ⟨fun x ↦ ∇ (Δ θ) x i, hcd, hθ_cs.of_isClosed_subset (isClosed_tsupport _) hsupp,
        hsupp.trans hθ_sub⟩
    exact ψ.integrable_smul ((hF i).locallyIntegrableOn)
  have hcompl : ∀ x ∉ Ω, velGradPairing (G x) (fun i j ↦ ∇ (fun y ↦ ∇ θ y i) x j) = 0 :=
    fun x hx ↦ by
      rw [velGradPairing_apply]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : ∇ (fun y ↦ ∇ θ y i) x = 0 :=
        TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (((hgi_supp i).trans hθ_sub) hm)
      rw [h0, PiLp.zero_apply, mul_zero]
  have hinner_eq : ∀ x, velGradPairing (G x) (fun i j ↦ ∇ (fun y ↦ ∇ θ y i) x j) =
      ∑ i : Fin 3, ⟪∇ (fun y ↦ ∇ θ y i) x, WithLp.toLp 2 (G x i)⟫ := fun x ↦ by
    rw [velGradPairing_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply]; simp
  have hΔθ_sub : tsupport (Δ θ) ⊆ Ω := (TauCeti.tsupport_laplacian_subset θ).trans hθ_sub
  have hdiv_Δ : ∫ x in Ω, ⟪w x, ∇ (Δ θ) x⟫ = 0 :=
    hdiv.2 (Δ θ) (hθ.laplacian (m := ∞) (by simp)) hθ_cs.laplacian hΔθ_sub
  have hsum_R : ∫ x, (∑ i : Fin 3, ∇ (Δ θ) x i * w x i) = ∫ x in Ω, ⟪w x, ∇ (Δ θ) x⟫ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (f := fun x ↦ ⟪w x, ∇ (Δ θ) x⟫) fun x hx ↦ by
        rw [TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hΔθ_sub hm), inner_zero_right]]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [PiLp.inner_apply]; simp [mul_comm]
  calc ∫ x in Ω, velGradPairing (G x) (fun i j ↦ ∇ (fun y ↦ ∇ θ y i) x j)
      = ∫ x, velGradPairing (G x) (fun i j ↦ ∇ (fun y ↦ ∇ θ y i) x j) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hcompl
    _ = ∫ x, ∑ i : Fin 3, ⟪∇ (fun y ↦ ∇ θ y i) x, WithLp.toLp 2 (G x i)⟫ := by
        simp_rw [hinner_eq]
    _ = ∑ i : Fin 3, ∫ x, ⟪∇ (fun y ↦ ∇ θ y i) x, WithLp.toLp 2 (G x i)⟫ :=
        integral_finsetSum _ fun i _ ↦ hint_L i
    _ = ∑ i : Fin 3, -(∫ x, ∇ (Δ θ) x i * w x i) := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = -(∑ i : Fin 3, ∫ x, ∇ (Δ θ) x i * w x i) := Finset.sum_neg_distrib _
    _ = -∫ x, ∑ i : Fin 3, ∇ (Δ θ) x i * w x i := by
        rw [integral_finsetSum _ fun i _ ↦ hint_R i]
    _ = -∫ x in Ω, ⟪w x, ∇ (Δ θ) x⟫ := by rw [hsum_R]
    _ = 0 := by rw [hdiv_Δ, neg_zero]

/-- Slice-wise weak pressure Poisson equation on $B_{2a} \times (t_1, t_2)$:
for any smooth compactly supported $\theta$ in $B_{2a}$, for a.e. $t \in (t_1, t_2)$,
$\int_{B_{2a}} \pi(x, t) \Delta \theta(x)\,dx =
\int_{B_{2a}} \langle (u \cdot \nabla) u(x, t), \nabla \theta(x) \rangle\,dx$. -/
theorem ae_integral_pressure_mul_laplacian_eq_convectiveForce {a t₁ t₂ E₀ : ℝ}
    {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (unitBall (2 * a) ×ˢ Ioo t₁ t₂)))
    (hG_meas : AEStronglyMeasurable G (volume.restrict (unitBall (2 * a) ×ˢ Ioo t₁ t₂)))
    (hπ_meas : AEStronglyMeasurable π (volume.restrict (unitBall (2 * a) ×ˢ Ioo t₁ t₂)))
    (hπ_int : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (unitBall (2 * a) ×ˢ Ioo t₁ t₂) volume)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (unitBall (2 * a) ×ˢ Ioo t₁ t₂) volume)
    (hb_int : IntegrableOn (fun z ↦ ‖convectiveForce u G z‖ ^ (9 / 8 : ℝ))
      (unitBall (2 * a) ×ˢ Ioo t₁ t₂) volume)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      IsDistributionalDivFreeOn (unitBall (2 * a)) (fun x ↦ u (x, t)) ∧
      MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (unitBall (2 * a))) ∧
      (∫ x in unitBall (2 * a), ‖u (x, t)‖ ^ 2) ≤ E₀ ∧
      HasWeakVelGradOn (unitBall (2 * a)) (fun x ↦ u (x, t)) (fun x ↦ G (x, t)))
    (hmom : IsDistributionalMomentumOn (unitBall (2 * a)) t₁ t₂ u G π)
    {θ : Vec3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ_cs : HasCompactSupport θ)
    (hθ_sub : tsupport θ ⊆ unitBall (2 * a)) :
    ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      ∫ x in unitBall (2 * a), π (x, t) * Δ θ x =
        ∫ x in unitBall (2 * a), ⟪convectiveForce u G (x, t), ∇ θ x⟫ := by
  let B := unitBall (2 * a)
  let I := Ioo t₁ t₂
  let μB := (volume : Measure Vec3).restrict B
  let νI := (volume : Measure ℝ).restrict I
  have : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure νI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hprod : (volume : Measure Spacetime3).restrict (B ×ˢ I) = μB.prod νI := by
    dsimp only [μB, νI]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict (B ×ˢ I)) := by rw [hprod]; infer_instance
  have hu2_int : IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (B ×ˢ I) volume := by
    rw [IntegrableOn, hprod, integrable_prod_iff' (hprod ▸ (hu_meas.norm.pow 2))]
    refine ⟨hslice.mono fun t ht ↦ ht.2.1.norm.integrable_sq, ?_⟩
    refine (integrable_const (max E₀ 0)).mono'
      (hprod ▸ (hu_meas.norm.pow 2)).prod_swap.norm.integral_prod_right'
      (hslice.mono fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : ∫ x, ‖‖u (x, t)‖ ^ 2‖ ∂μB = ∫ x in B, ‖u (x, t)‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
    exact heq.le.trans (ht.2.2.1.trans (le_max_left E₀ 0))
  have hu_int : IntegrableOn u (B ×ˢ I) volume := by
    refine ((integrable_const (1 : ℝ)).add hu2_int).mono' hu_meas (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖u z‖ - 1)]
  have hπ1_int : IntegrableOn π (B ×ˢ I) volume := by
    refine ((integrable_const (1 : ℝ)).add hπ_int).mono' hπ_meas (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    by_cases h1 : |π z| ≤ 1
    · linarith [Real.rpow_nonneg (abs_nonneg (π z)) (3 / 2 : ℝ)]
    · push Not at h1
      have hle : |π z| ≤ |π z| ^ (3 / 2 : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num : (1 : ℝ) ≤ 3 / 2)
      linarith
  have hb1_int : IntegrableOn (convectiveForce u G) (B ×ˢ I) volume := by
    have hbm := aestronglyMeasurable_convectiveForce hu_meas hG_meas
    refine ((integrable_const (1 : ℝ)).add hb_int).mono' hbm (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    by_cases h1 : ‖convectiveForce u G z‖ ≤ 1
    · linarith [Real.rpow_nonneg (norm_nonneg (convectiveForce u G z)) (9 / 8 : ℝ)]
    · push Not at h1
      have hle : ‖convectiveForce u G z‖ ≤ ‖convectiveForce u G z‖ ^ (9 / 8 : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num : (1 : ℝ) ≤ 9 / 8)
      linarith
  have hgradθ_cd : ContDiff ℝ ∞ (∇ θ) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (hθ.fderiv_right (m := ∞) (by simp))
  have hgradθ_cs : HasCompactSupport (∇ θ) :=
    hθ_cs.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset θ)
  have hΔθ_cont : Continuous (Δ θ) := (hθ.laplacian (m := 0) (by simp)).continuous
  obtain ⟨Mg, hMg⟩ := hgradθ_cs.exists_bound_of_continuous hgradθ_cd.continuous
  obtain ⟨MΔ, hMΔ⟩ := hθ_cs.laplacian.exists_bound_of_continuous hΔθ_cont
  have hMg_nn : 0 ≤ Mg := (norm_nonneg (∇ θ 0)).trans (hMg 0)
  have hMΔ_nn : 0 ≤ MΔ := (norm_nonneg (Δ θ 0)).trans (hMΔ 0)
  have hπΔ_int : Integrable (fun z ↦ π z * Δ θ z.1) (μB.prod νI) := by
    rw [← hprod]
    refine (hπ1_int.norm.mul_const MΔ).mono'
      (hπ_meas.mul (hΔθ_cont.comp continuous_fst).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul]; gcongr; exact hMΔ z.1
  have hbg_int : Integrable (fun z ↦ ⟪convectiveForce u G z, ∇ θ z.1⟫) (μB.prod νI) := by
    rw [← hprod]
    have hbm := aestronglyMeasurable_convectiveForce hu_meas hG_meas
    refine (hb1_int.norm.mul_const Mg).mono'
      (hbm.inner (hgradθ_cd.continuous.comp continuous_fst).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    calc ‖⟪convectiveForce u G z, ∇ θ z.1⟫‖
        ≤ ‖convectiveForce u G z‖ * ‖∇ θ z.1‖ := norm_inner_le_norm _ _
      _ ≤ ‖convectiveForce u G z‖ * Mg := by gcongr; exact hMg z.1
  let F : ℝ → ℝ := fun t ↦
    (∫ x in B, π (x, t) * Δ θ x) - ∫ x in B, ⟪convectiveForce u G (x, t), ∇ θ x⟫
  have hF_int : IntegrableOn F I volume :=
    hπΔ_int.integral_prod_right.sub hbg_int.integral_prod_right
  have hF_ae0 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hF_int.locallyIntegrableOn
    fun σ hσ hσ_cs hσ_sub ↦ ?_
  · exact ((ae_restrict_iff' measurableSet_Ioo).mpr hF_ae0).mono fun t ht ↦ sub_eq_zero.mp ht
  · let ψ : Spacetime3 → Vec3 := fun z ↦ σ z.2 • ∇ θ z.1
    have hψ_cd : ContDiff ℝ ∞ ψ := (hσ.comp contDiff_snd).smul (hgradθ_cd.comp contDiff_fst)
    have hψ_supp : tsupport ψ ⊆ B ×ˢ I := by
      refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport θ |>.prod (isClosed_tsupport σ))
        |>.trans (prod_mono hθ_sub hσ_sub)
      have hne : σ z.2 ≠ 0 ∧ ∇ θ z.1 ≠ 0 := by
        by_contra h
        push Not at h
        have : ψ z = 0 := by
          by_cases h1 : σ z.2 = 0
          · simp [ψ, h1]
          · simp [ψ, h h1]
        exact hz this
      exact ⟨tsupport_gradient_subset θ (subset_tsupport (∇ θ) hne.2),
        subset_tsupport σ hne.1⟩
    have hψ_cs : HasCompactSupport ψ :=
      (hθ_cs.prod hσ_cs).of_isClosed_subset (isClosed_tsupport ψ)
        (closure_minimal (fun z hz ↦ by
          have hne : σ z.2 ≠ 0 ∧ ∇ θ z.1 ≠ 0 := by
            by_contra h; push Not at h
            exact hz (by by_cases h1 : σ z.2 = 0 <;> simp [ψ, h1, h])
          exact ⟨tsupport_gradient_subset θ (subset_tsupport (∇ θ) hne.2),
            subset_tsupport σ hne.1⟩) (isClosed_tsupport θ |>.prod (isClosed_tsupport σ)))
    have hmom_eq := (hmom ψ hψ_cd hψ_cs hψ_supp).2
    have hdt : ∀ z : Spacetime3, timeDerivSpacetime ψ z = deriv σ z.2 • ∇ θ z.1 := fun z ↦ by
      rw [timeDerivSpacetime_apply]
      have hd : HasDerivAt (fun s ↦ σ s • ∇ θ z.1) (deriv σ z.2 • ∇ θ z.1) z.2 :=
        ((hσ.differentiable (by simp) z.2).hasDerivAt).smul_const (∇ θ z.1)
      exact hd.deriv
    have hgradψ : ∀ z i j, spatialVelGrad ψ z i j = σ z.2 * ∇ (fun y ↦ ∇ θ y i) z.1 j :=
      fun z i j ↦ by
        rw [spatialVelGrad_apply]
        have hfun : (fun x ↦ ψ (x, z.2) i) = fun x ↦ σ z.2 * ∇ θ x i := funext fun x ↦ by
          simp [ψ]
        rw [hfun]
        have hgi_d : Differentiable ℝ (fun x ↦ ∇ θ x i) :=
          ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hgradθ_cd).differentiable (by simp)
        rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
          ((hgi_d z.1).hasFDerivAt.const_mul (σ z.2)).fderiv, smul_apply, smul_eq_mul]
    have hdivψ : ∀ z : Spacetime3, spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = σ z.2 * Δ θ z.1 :=
      fun z ↦ by
        rw [spatialDiv_apply, ← spatialDiv_gradient_eq_laplacian hθ, spatialDiv_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hgi_d : Differentiable ℝ (fun x ↦ ∇ θ x i) :=
          ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hgradθ_cd).differentiable (by simp)
        have hfun : (fun y ↦ ψ (y, z.2) i) = fun y ↦ σ z.2 * ∇ θ y i := funext fun y ↦ by simp [ψ]
        rw [hfun, ((hgi_d z.1).hasFDerivAt.const_mul (σ z.2)).fderiv, smul_apply, smul_eq_mul]
    obtain ⟨Mσ, hMσ⟩ := hσ_cs.exists_bound_of_continuous hσ.continuous
    have hσ'_cont : Continuous (deriv σ) :=
      (hσ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
    obtain ⟨Mσ', hMσ'⟩ := hσ_cs.deriv.exists_bound_of_continuous hσ'_cont
    have hHθ_cd (i j : Fin 3) : ContDiff ℝ ∞ (fun x ↦ ∇ (fun y ↦ ∇ θ y i) x j) :=
      (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp
        ((InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp
          (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hgradθ_cd).fderiv_right (m := ∞) (by simp)))
    have hHθ_cs (i j : Fin 3) : HasCompactSupport (fun x ↦ ∇ (fun y ↦ ∇ θ y i) x j) :=
      hgradθ_cs.of_isClosed_subset (isClosed_tsupport _)
        ((tsupport_comp_subset (f := ∇ (fun y ↦ ∇ θ y i)) (g := fun v : Vec3 ↦ v j) rfl).trans
          ((tsupport_gradient_subset _).trans
            (tsupport_comp_subset (f := ∇ θ) (g := fun v : Vec3 ↦ v i) rfl)))
    have hHθ_bdd : ∃ MH : ℝ, 0 ≤ MH ∧ ∀ i j x, |∇ (fun y ↦ ∇ θ y i) x j| ≤ MH := by
      have hex (i j : Fin 3) := (hHθ_cs i j).exists_bound_of_continuous (hHθ_cd i j).continuous
      choose Mij hMij using hex
      refine ⟨∑ i : Fin 3, ∑ j : Fin 3, max (Mij i j) 0,
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _, fun i j x ↦ ?_⟩
      calc |∇ (fun y ↦ ∇ θ y i) x j| ≤ Mij i j := by simpa [Real.norm_eq_abs] using hMij i j x
        _ ≤ max (Mij i j) 0 := le_max_left _ _
        _ ≤ ∑ j' : Fin 3, max (Mij i j') 0 :=
            Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)
        _ ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, max (Mij i' j') 0 :=
            Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
              (Finset.mem_univ i)
    obtain ⟨MH, hMH_nn, hMH⟩ := hHθ_bdd
    have hMσ_nn : 0 ≤ Mσ := (norm_nonneg (σ 0)).trans (hMσ 0)
    have hMσ'_nn : 0 ≤ Mσ' := (norm_nonneg (deriv σ 0)).trans (hMσ' 0)
    have ht1_int : Integrable (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫) (μB.prod νI) := by
      rw [← hprod]
      have hm : AEStronglyMeasurable (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫)
          (volume.restrict (B ×ˢ I)) := by
        simp_rw [hdt]
        exact (hu_meas.inner (((hσ'_cont.comp continuous_snd).smul
          (hgradθ_cd.continuous.comp continuous_fst)).aestronglyMeasurable)).neg
      refine (hu_int.norm.mul_const (Mσ' * Mg)).mono' hm (Eventually.of_forall fun z ↦ ?_)
      rw [hdt, norm_neg]
      calc ‖⟪u z, deriv σ z.2 • ∇ θ z.1⟫‖
          ≤ ‖u z‖ * ‖deriv σ z.2 • ∇ θ z.1‖ := norm_inner_le_norm _ _
        _ = ‖u z‖ * (‖deriv σ z.2‖ * ‖∇ θ z.1‖) := by rw [norm_smul]
        _ ≤ ‖u z‖ * (Mσ' * Mg) := by gcongr; exacts [hMσ' z.2, hMg z.1]
    have ht2_int : Integrable (fun z ↦ velGradPairing (G z) (spatialVelGrad ψ z)) (μB.prod νI) := by
      rw [← hprod]
      have hm : AEStronglyMeasurable (fun z ↦ velGradPairing (G z) (spatialVelGrad ψ z))
          (volume.restrict (B ×ˢ I)) := by
        simp_rw [velGradPairing_apply, hgradψ]
        refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
        have hGij : AEStronglyMeasurable (fun z ↦ G z i j) (volume.restrict (B ×ˢ I)) :=
          (continuous_apply j).comp_aestronglyMeasurable
            ((continuous_apply i).comp_aestronglyMeasurable hG_meas)
        exact hGij.mul ((hσ.continuous.comp continuous_snd).mul
          ((hHθ_cd i j).continuous.comp continuous_fst)).aestronglyMeasurable
      refine (((integrable_const (9 * (Mσ * MH) ^ 2)).add hG_int).const_mul (1 / 2 : ℝ)).mono'
        hm (Eventually.of_forall fun z ↦ ?_)
      simp_rw [velGradPairing_apply, hgradψ, Real.norm_eq_abs]
      calc |∑ i : Fin 3, ∑ j : Fin 3, G z i j * (σ z.2 * ∇ (fun y ↦ ∇ θ y i) z.1 j)|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, |G z i j * (σ z.2 * ∇ (fun y ↦ ∇ θ y i) z.1 j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (1 / 2 : ℝ) * ((Mσ * MH) ^ 2 + G z i j ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have h1 : |σ z.2 * ∇ (fun y ↦ ∇ θ y i) z.1 j| ≤ Mσ * MH := by
              rw [abs_mul]; gcongr; exacts [by simpa [Real.norm_eq_abs] using hMσ z.2, hMH i j z.1]
            have h2 : |G z i j * (σ z.2 * ∇ (fun y ↦ ∇ θ y i) z.1 j)| ≤
                |G z i j| * (Mσ * MH) := by
              rw [abs_mul]; gcongr
            nlinarith [sq_nonneg (|G z i j| - Mσ * MH), sq_abs (G z i j)]
        _ = (1 / 2 : ℝ) * (9 * (Mσ * MH) ^ 2 + velGradNormSq (G z)) := by
            simp only [velGradNormSq_apply, ← Finset.mul_sum, Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have ht3_int : Integrable (fun z ↦ convPairing (u z) (spatialVelGrad ψ z)) (μB.prod νI) := by
      rw [← hprod]
      have hm : AEStronglyMeasurable (fun z ↦ convPairing (u z) (spatialVelGrad ψ z))
          (volume.restrict (B ×ˢ I)) := by
        simp_rw [convPairing_apply, hgradψ]
        refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
        have hui := (proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hu_meas
        have huj := (proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hu_meas
        exact (hui.mul huj).mul ((hσ.continuous.comp continuous_snd).mul
          ((hHθ_cd i j).continuous.comp continuous_fst)).aestronglyMeasurable
      refine (hu2_int.const_mul (9 * (Mσ * MH))).mono' hm (Eventually.of_forall fun z ↦ ?_)
      simp_rw [convPairing_apply, hgradψ, Real.norm_eq_abs]
      calc |∑ i : Fin 3, ∑ j : Fin 3, u z i * u z j * (σ z.2 * ∇ (fun y ↦ ∇ θ y i) z.1 j)|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, |u z i * u z j * (σ z.2 * ∇ (fun y ↦ ∇ θ y i) z.1 j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (Mσ * MH) * ‖u z‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have h1 : |σ z.2 * ∇ (fun y ↦ ∇ θ y i) z.1 j| ≤ Mσ * MH := by
              rw [abs_mul]; gcongr; exacts [by simpa [Real.norm_eq_abs] using hMσ z.2, hMH i j z.1]
            have hi : |u z i| ≤ ‖u z‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u z) i
            have hj : |u z j| ≤ ‖u z‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u z) j
            rw [abs_mul, abs_mul]
            calc |u z i| * |u z j| * |σ z.2 * ∇ (fun y ↦ ∇ θ y i) z.1 j|
                ≤ ‖u z‖ * ‖u z‖ * (Mσ * MH) := by gcongr
              _ = (Mσ * MH) * ‖u z‖ ^ 2 := by ring
        _ = 9 * (Mσ * MH) * ‖u z‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have ht4_int : Integrable (fun z ↦ π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) (μB.prod νI) := by
      have heq : (fun z ↦ π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) =
          fun z ↦ σ z.2 * (π z * Δ θ z.1) := funext fun z ↦ by rw [hdivψ]; ring
      rw [heq]
      refine (hπΔ_int.norm.const_mul Mσ).mono'
        (((hσ.continuous.comp continuous_snd).aestronglyMeasurable).mul
          hπΔ_int.aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul]; gcongr; exact hMσ z.2
    have hsplit : (∫ z in B ×ˢ I, -⟪u z, timeDerivSpacetime ψ z⟫) +
        (∫ z in B ×ˢ I, velGradPairing (G z) (spatialVelGrad ψ z)) -
        (∫ z in B ×ˢ I, convPairing (u z) (spatialVelGrad ψ z)) -
        (∫ z in B ×ˢ I, π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) = 0 := by
      have h12 : Integrable (fun z ↦
          -⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z))
          (μB.prod νI) := ht1_int.add ht2_int
      have h123 : Integrable (fun z ↦
          -⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z) -
            convPairing (u z) (spatialVelGrad ψ z)) (μB.prod νI) := h12.sub ht3_int
      rw [hprod] at hmom_eq ⊢
      rw [← integral_add ht1_int ht2_int, ← integral_sub h12 ht3_int, ← integral_sub h123 ht4_int]
      exact hmom_eq
    have hI1 : ∫ z in B ×ˢ I, -⟪u z, timeDerivSpacetime ψ z⟫ = 0 := by
      rw [hprod, integral_prod_symm _ ht1_int]
      refine integral_eq_zero_of_ae (hslice.mono fun t ht ↦ ?_)
      dsimp only [μB, B]
      simp_rw [hdt, inner_smul_right, integral_neg, integral_const_mul]
      rw [ht.1.2 θ hθ hθ_cs hθ_sub, mul_zero, neg_zero]; rfl
    have hI2 : ∫ z in B ×ˢ I, velGradPairing (G z) (spatialVelGrad ψ z) = 0 := by
      rw [hprod, integral_prod_symm _ ht2_int]
      refine integral_eq_zero_of_ae (hslice.mono fun t ht ↦ ?_)
      dsimp only [μB, B]; rw [unitBall_def, euclidBall_def]
      have hfac : ∀ x, velGradPairing (G (x, t)) (spatialVelGrad ψ (x, t)) =
          σ t * velGradPairing (G (x, t)) (fun i j ↦ ∇ (fun y ↦ ∇ θ y i) x j) := fun x ↦ by
        simp only [velGradPairing_apply, hgradψ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hfac, integral_const_mul]
      rw [integral_velGradPairing_hessian_eq_zero isOpen_ball ht.1 ht.2.2.2 hθ hθ_cs hθ_sub,
        mul_zero]; rfl
    have hG_slice : ∀ᵐ t ∂νI, Integrable (fun x ↦ velGradNormSq (G (x, t))) μB :=
      ((integrable_prod_iff' (hprod ▸ hG_int.aestronglyMeasurable)).mp (hprod ▸ hG_int)).1
    have hI3 : ∫ z in B ×ˢ I, convPairing (u z) (spatialVelGrad ψ z) =
        -∫ t in I, σ t * ∫ x in B, ⟪convectiveForce u G (x, t), ∇ θ x⟫ := by
      rw [hprod, integral_prod_symm _ ht3_int, ← integral_neg]
      refine integral_congr_ae ((hslice.and hG_slice).mono fun t ⟨ht, hGt⟩ ↦ ?_)
      dsimp only [μB, B]; rw [unitBall_def, euclidBall_def]
      have hfac : ∀ x, convPairing (u (x, t)) (spatialVelGrad ψ (x, t)) =
          σ t * convPairing (u (x, t)) (fun i j ↦ ∇ (fun y ↦ ∇ θ y i) x j) := fun x ↦ by
        simp only [convPairing_apply, hgradψ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hfac, integral_const_mul]
      have hG_lp : ∀ i j, MemLp (fun x ↦ G (x, t) i j) 2 μB := fun i j ↦
        memLp_velGrad_of_hasWeakVelGradOn ht.2.2.2 hGt i j
      rw [integral_convPairing_eq_neg_integral_inner_convectiveForce isOpen_ball ht.1 ht.2.2.2
        ht.2.1 hG_lp hgradθ_cd hgradθ_cs ((tsupport_gradient_subset θ).trans hθ_sub), mul_neg]
      rfl
    have hI4 : ∫ z in B ×ˢ I, π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1 =
        ∫ t in I, σ t * ∫ x in B, π (x, t) * Δ θ x := by
      rw [hprod, integral_prod_symm _ ht4_int]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [μB]
      have hfac : ∀ x, π (x, t) * spatialDiv (fun y ↦ ψ (y, t)) x = σ t * (π (x, t) * Δ θ x) :=
        fun x ↦ by rw [hdivψ (x, t)]; ring
      simp_rw [hfac, integral_const_mul]
    rw [hI1, hI2, hI3, hI4] at hsplit
    have hσF : ∫ t, σ t • F t =
        (∫ t in I, σ t * ∫ x in B, π (x, t) * Δ θ x) -
        (∫ t in I, σ t * ∫ x in B, ⟪convectiveForce u G (x, t), ∇ θ x⟫) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := I) fun t ht ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hσ_sub hm), zero_smul]]
      have h1 : Integrable (fun t ↦ σ t * ∫ x in B, π (x, t) * Δ θ x) νI :=
        (hπΔ_int.integral_prod_right.norm.const_mul Mσ).mono'
          (hσ.continuous.aestronglyMeasurable.mul hπΔ_int.integral_prod_right.aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ by rw [norm_mul]; gcongr; exact hMσ t)
      have h2 : Integrable (fun t ↦ σ t * ∫ x in B, ⟪convectiveForce u G (x, t), ∇ θ x⟫) νI :=
        (hbg_int.integral_prod_right.norm.const_mul Mσ).mono'
          (hσ.continuous.aestronglyMeasurable.mul hbg_int.integral_prod_right.aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ by rw [norm_mul]; gcongr; exact hMσ t)
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp [F, mul_sub]
    rw [hσF]
    linarith

end IncompressibleNavierStokes

end
