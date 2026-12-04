module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BoundaryElliptic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Microlocal Commutators, Cylinder Ellipticity, and Collar Pullbacks

Provides the analytic primitives for microlocal $\mathrm{b}$-elliptic regularity on a compact smooth
$(n + 1)$-dimensional manifold with boundary $(X, \rho)$ equipped with a collar `c : RhoCollar ρ`
and a `BChartAtlas c`:

1. **Coordinate commutators and cylindrical elliptic bounds**
   (`exists_coordDiffOp_comm_smul_bound`, `cylinder_local_elliptic_estimate`): order-$(k - 1)$
   commutator bounds $[P, M_\theta] : H^{r - 1} \to H^{r - k}$ and full-cylinder Bessel-potential
   elliptic estimates obtained by integrating `agmon_local_elliptic_estimate` over $\zeta$.
2. **Manifold cutoffs, elliptic locus, and collar pullbacks** (`exists_contMDiff_cutoff_between`,
   `baseEllipticSet`, `isOpen_baseEllipticSet`, `exists_collarTail_schwartz_and_bound`,
   `exists_compactCollarPullback_bound`): smooth cutoffs on $X$, openness of the base elliptic
   locus, deep-left-tail and compact-band collar pullbacks with explicit $H^r$ norm control.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: local commutator bounds,
  cylindrical Agmon integration, and collar pullback estimates.
-/

public section

noncomputable section

open MeasureTheory Real Filter Set Topology Bundle
open scoped ContDiff SchwartzMap InnerProductSpace LineDeriv FourierTransform Manifold
  BesselPotentialSpace
open PaperLib.Microlocal

namespace Microlocal
open PaperLib.Analysis.MicrolocalRadialPropagation

universe u

/-! ### Section 1: Coordinate Commutator and Cylindrical Elliptic Estimates -/

section CoordCommutatorAndCylinder

private lemma bounded_derivs_fderiv_dir {d : ℕ} {g : TauCeti.CoordinateSpace d → ℂ}
    (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C)
    (v : TauCeti.CoordinateSpace d) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ g x v) ∧
      ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ g y v) x‖ ≤ C := by
  refine ⟨(hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbd (m + 1)
  refine ⟨max C 0 * ‖v‖, fun x ↦ ?_⟩
  have h1 := ((ContinuousLinearMap.apply ℝ ℂ v).norm_iteratedFDeriv_comp_left
    (n := m) (x := x) ((hg.fderiv_right (m := ∞) (by simp)).contDiffAt (x := x))) (by simp)
  rw [norm_iteratedFDeriv_fderiv] at h1
  have h2 : ‖(ContinuousLinearMap.apply ℝ ℂ v :
      (TauCeti.CoordinateSpace d →L[ℝ] ℂ) →L[ℝ] ℂ)‖ ≤ ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L ↦ by
      simpa only [ContinuousLinearMap.apply_apply, mul_comm ‖v‖] using L.le_opNorm v
  calc ‖iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ g y v) x‖
      ≤ ‖(ContinuousLinearMap.apply ℝ ℂ v :
          (TauCeti.CoordinateSpace d →L[ℝ] ℂ) →L[ℝ] ℂ)‖ *
          ‖iteratedFDeriv ℝ (m + 1) g x‖ := h1
    _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (m + 1) g x‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ ‖v‖ * max C 0 := mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left C 0)) (norm_nonneg _)
    _ = max C 0 * ‖v‖ := mul_comm _ _

private lemma lineDerivOp_smulLeft_sub {d : ℕ} {θ : TauCeti.CoordinateSpace d → ℂ}
    (hθ_cd : ContDiff ℝ ∞ θ)
    (hθ_bd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m θ x‖ ≤ C)
    (v : TauCeti.CoordinateSpace d) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ∂_{v} (SchwartzMap.smulLeftCLM ℂ θ u) - SchwartzMap.smulLeftCLM ℂ θ (∂_{v} u) =
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ θ x v) u := by
  have hθ_tg := hasTemperateGrowth_of_bounded_derivs hθ_cd hθ_bd
  have hd := bounded_derivs_fderiv_dir hθ_cd hθ_bd v
  have hd_tg := hasTemperateGrowth_of_bounded_derivs hd.1 hd.2
  ext x
  change (∂_{v} (SchwartzMap.smulLeftCLM ℂ θ u)) x -
      (SchwartzMap.smulLeftCLM ℂ θ (∂_{v} u)) x =
    (SchwartzMap.smulLeftCLM ℂ (fun y ↦ fderiv ℝ θ y v) u) x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.smulLeftCLM_apply_apply hθ_tg,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.smulLeftCLM_apply_apply hd_tg]
  have hfun : (SchwartzMap.smulLeftCLM ℂ θ u : TauCeti.CoordinateSpace d → ℂ) =
      fun y ↦ θ y * u y := funext fun y ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply hθ_tg, smul_eq_mul]
  rw [hfun]
  have hf : HasFDerivAt (fun y ↦ θ y * u y)
      (θ x • fderiv ℝ (u : TauCeti.CoordinateSpace d → ℂ) x + u x • fderiv ℝ θ x) x :=
    (hθ_cd.differentiable (by simp) x).hasFDerivAt.mul
      (u.smooth'.differentiable (by simp) x).hasFDerivAt
  rw [hf.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma exists_iteratedLineDerivOp_comm_smul_bound {d : ℕ}
    {θ : TauCeti.CoordinateSpace d → ℂ} (hθ_cd : ContDiff ℝ ∞ θ)
    (hθ_bd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m θ x‖ ≤ C) (r : ℝ) :
    ∀ {m : ℕ} (w : Fin m → Fin d),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (m : ℝ)) 2
            (∂^{fun i : Fin m ↦ EuclideanSpace.single (w i) (1 : ℝ)}
                (SchwartzMap.smulLeftCLM ℂ θ u) -
              SchwartzMap.smulLeftCLM ℂ θ
                (∂^{fun i : Fin m ↦ EuclideanSpace.single (w i) (1 : ℝ)} u))‖ ≤
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖
  | 0, w => ⟨0, le_rfl, fun u ↦ by
      simp only [LineDeriv.iteratedLineDerivOp_fin_zero, sub_self, map_zero, norm_zero, zero_mul,
        le_rfl]⟩
  | m + 1, w => by
      obtain ⟨C_ih, hC_ih, hih⟩ :=
        exists_iteratedLineDerivOp_comm_smul_bound hθ_cd hθ_bd r (Fin.tail w)
      let e0 : TauCeti.CoordinateSpace d := EuclideanSpace.single (w 0) (1 : ℝ)
      have hd := bounded_derivs_fderiv_dir hθ_cd hθ_bd e0
      obtain ⟨C_sm, hC_sm, hsm⟩ :=
        exists_norm_smul_toBessel_le (r - ((m + 1 : ℕ) : ℝ)) hd.1 hd.2
      refine ⟨2 * π * C_ih + C_sm * (2 * π) ^ m, by positivity, fun u ↦ ?_⟩
      let v : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
        ∂^{fun i : Fin m ↦ EuclideanSpace.single (Fin.tail w i) (1 : ℝ)} u
      let vθ : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
        ∂^{fun i : Fin m ↦ EuclideanSpace.single (Fin.tail w i) (1 : ℝ)}
          (SchwartzMap.smulLeftCLM ℂ θ u)
      have hdecomp :
          ∂^{fun i : Fin (m + 1) ↦ EuclideanSpace.single (w i) (1 : ℝ)}
              (SchwartzMap.smulLeftCLM ℂ θ u) -
            SchwartzMap.smulLeftCLM ℂ θ
              (∂^{fun i : Fin (m + 1) ↦ EuclideanSpace.single (w i) (1 : ℝ)} u) =
          ∂_{e0} (vθ - SchwartzMap.smulLeftCLM ℂ θ v) +
            SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ θ x e0) v := by
        rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
          ← lineDerivOp_smulLeft_sub hθ_cd hθ_bd e0 v]
        have hsub : ∂_{e0} (vθ - SchwartzMap.smulLeftCLM ℂ θ v) =
            ∂_{e0} vθ - ∂_{e0} (SchwartzMap.smulLeftCLM ℂ θ v) :=
          map_sub (LineDeriv.lineDerivOpCLM ℝ (𝓢(TauCeti.CoordinateSpace d, ℂ)) e0) vθ _
        rw [hsub]
        change ∂_{e0} vθ - SchwartzMap.smulLeftCLM ℂ θ (∂_{e0} v) =
          ∂_{e0} vθ - ∂_{e0} (SchwartzMap.smulLeftCLM ℂ θ v) +
            (∂_{e0} (SchwartzMap.smulLeftCLM ℂ θ v) -
              SchwartzMap.smulLeftCLM ℂ θ (∂_{e0} v))
        abel
      rw [hdecomp, map_add]
      have hsub1 : r - ((m + 1 : ℕ) : ℝ) = (r - (m : ℝ)) - 1 := by push_cast; ring
      have hsub2 : r - ((m + 1 : ℕ) : ℝ) = (r - 1) - (m : ℝ) := by push_cast; ring
      have h1 : ‖SchwartzMap.toBesselPotentialSpaceCLM (r - ((m + 1 : ℕ) : ℝ)) 2
            (∂_{e0} (vθ - SchwartzMap.smulLeftCLM ℂ θ v))‖ ≤
          (2 * π * C_ih) * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖ := by
        rw [hsub1]
        have hstep := norm_toBessel_coordDeriv_le (r - (m : ℝ)) (w 0)
          (vθ - SchwartzMap.smulLeftCLM ℂ θ v)
        calc ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (m : ℝ) - 1) 2 _‖
            ≤ 2 * π * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (m : ℝ)) 2
                (vθ - SchwartzMap.smulLeftCLM ℂ θ v)‖ := hstep
          _ ≤ 2 * π * (C_ih * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖) :=
              mul_le_mul_of_nonneg_left (hih u) (by positivity)
          _ = (2 * π * C_ih) * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖ := by ring
      have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM (r - ((m + 1 : ℕ) : ℝ)) 2
            (SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ θ x e0) v)‖ ≤
          (C_sm * (2 * π) ^ m) * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖ := by
        have hstep := hsm v
        have hv_bd := norm_toBessel_iteratedLineDerivOp_le (r - 1) (Fin.tail w) u
        rw [← hsub2] at hv_bd
        calc ‖SchwartzMap.toBesselPotentialSpaceCLM (r - ((m + 1 : ℕ) : ℝ)) 2 _‖
            ≤ C_sm * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - ((m + 1 : ℕ) : ℝ)) 2 v‖ := hstep
          _ ≤ C_sm * ((2 * π) ^ m * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖) :=
              mul_le_mul_of_nonneg_left hv_bd hC_sm
          _ = (C_sm * (2 * π) ^ m) * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖ := by ring
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (2 * π * C_ih) * _ + (C_sm * (2 * π) ^ m) * _ := add_le_add h1 h2
        _ = (2 * π * C_ih + C_sm * (2 * π) ^ m) * _ := by ring

/-- Order-$(k - 1)$ commutator bound for $[P, M_\theta]$ on Bessel-potential spaces: for any
`P : CoordDiffOp d k` and smooth `θ` with globally bounded derivatives of all orders,
$\|[P, M_\theta] u\|_{H^{r - k}} \le C \|u\|_{H^{r - 1}}$. -/
theorem exists_coordDiffOp_comm_smul_bound {d k : ℕ} (P : CoordDiffOp d k)
    (hP_bdd : ∀ α m, ∃ C : ℝ, ∀ x : TauCeti.CoordinateSpace d,
      ‖iteratedFDeriv ℝ m (P.coeff α) x‖ ≤ C)
    {θ : TauCeti.CoordinateSpace d → ℂ} (hθ_cd : ContDiff ℝ ∞ θ)
    (hθ_bd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m θ x‖ ≤ C) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
          (P.applySchwartzMap (SchwartzMap.smulLeftCLM ℂ θ u) -
            SchwartzMap.smulLeftCLM ℂ θ (P.applySchwartzMap u))‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖ := by
  have hθ_tg := hasTemperateGrowth_of_bounded_derivs hθ_cd hθ_bd
  have hterm : ∀ α : MultiWord d k, ∃ Cα : ℝ, 0 ≤ Cα ∧
      ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
            (SchwartzMap.smulLeftCLM ℂ (P.coeff α)
              (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)}
                  (SchwartzMap.smulLeftCLM ℂ θ u) -
                SchwartzMap.smulLeftCLM ℂ θ
                  (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u)))‖ ≤
          Cα * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖ := fun α ↦ by
    obtain ⟨C1, hC1, h1⟩ := exists_norm_smul_toBessel_le (r - (k : ℝ)) (P.smooth α) (hP_bdd α)
    obtain ⟨C2, hC2, h2⟩ := exists_iteratedLineDerivOp_comm_smul_bound hθ_cd hθ_bd r α.2
    have hle : r - (k : ℝ) ≤ r - (α.1.1 : ℝ) := by
      have hk : (α.1.1 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ α.1.2)
      linarith
    refine ⟨C1 * C2, mul_nonneg hC1 hC2, fun u ↦ ?_⟩
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 _‖
        ≤ C1 * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 _‖ := h1 _
      _ ≤ C1 * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (α.1.1 : ℝ)) 2 _‖ :=
          mul_le_mul_of_nonneg_left (norm_toBessel_le_of_le hle _) hC1
      _ ≤ C1 * (C2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖) :=
          mul_le_mul_of_nonneg_left (h2 u) hC1
      _ = (C1 * C2) * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖ := by ring
  choose Cα hCα0 hCα using hterm
  refine ⟨∑ α : MultiWord d k, Cα α, Finset.sum_nonneg fun α _ ↦ hCα0 α, fun u ↦ ?_⟩
  have hsum_eq :
      P.applySchwartzMap (SchwartzMap.smulLeftCLM ℂ θ u) -
          SchwartzMap.smulLeftCLM ℂ θ (P.applySchwartzMap u) =
        ∑ α : MultiWord d k,
          SchwartzMap.smulLeftCLM ℂ (P.coeff α)
            (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)}
                (SchwartzMap.smulLeftCLM ℂ θ u) -
              SchwartzMap.smulLeftCLM ℂ θ
                (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u)) := by
    ext x
    rw [sub_apply, P.applySchwartzMap_apply hP_bdd, CoordDiffOp.applySchwartz_def,
      SchwartzMap.smulLeftCLM_apply_apply hθ_tg, smul_eq_mul, P.applySchwartzMap_apply hP_bdd,
      CoordDiffOp.applySchwartz_def, Finset.mul_sum, ← Finset.sum_sub_distrib, sum_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hα_tg := hasTemperateGrowth_of_bounded_derivs (P.smooth α) (hP_bdd α)
    rw [SchwartzMap.smulLeftCLM_apply_apply hα_tg, smul_eq_mul, sub_apply,
      SchwartzMap.smulLeftCLM_apply_apply hθ_tg, smul_eq_mul]
    change P.coeff α x *
        (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)}
          (SchwartzMap.smulLeftCLM ℂ θ u)) x -
        θ x * (P.coeff α x *
          (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u) x) = _
    ring
  rw [hsum_eq, map_sum]
  calc ‖∑ α : MultiWord d k, _‖
      ≤ ∑ α : MultiWord d k, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ α : MultiWord d k, Cα α * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖ :=
        Finset.sum_le_sum fun α _ ↦ hCα α u
    _ = (∑ α : MultiWord d k, Cα α) * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u‖ := by
        rw [Finset.sum_mul]

private lemma partialFourierX_smulLeft_tail {n : ℕ}
    (φ : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (ζ : ℝ) :
    partialFourierX
        (SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ φ (tailCoord p)) w)
        ζ =
      SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace n → ℂ) (partialFourierX w ζ) := by
  have hφ_bd := bounded_derivs_schwartz φ
  have htail := bounded_derivs_comp_tail hφ_bd.1 hφ_bd.2
  have htg := hasTemperateGrowth_of_bounded_derivs htail.1 htail.2
  ext z
  rw [partialFourierX_apply, SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth,
    partialFourierX_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, tailCoord_consCoord, Circle.smul_def,
    Circle.smul_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Full-cylinder local elliptic estimate on $\mathbb{R}^{n+1}$ for an $x_0$-independent operator
`N : CoordDiffOp (n + 1) k` with globally bounded derivatives, obtained by integrating
`agmon_local_elliptic_estimate` over $\zeta \in \mathbb{R}$. -/
theorem cylinder_local_elliptic_estimate {n k : ℕ} (N : CoordDiffOp (n + 1) k)
    (hN_bdd : ∀ α m, ∃ C : ℝ, ∀ p : TauCeti.CoordinateSpace (n + 1),
      ‖iteratedFDeriv ℝ m (N.coeff α) p‖ ≤ C)
    (hN_indep : ∀ α x z, N.coeff α (consCoord x z) = N.coeff α (consCoord 0 z))
    (φ χ χ' : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hφ : HasCompactSupport (φ : TauCeti.CoordinateSpace n → ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace n → ℂ))
    (hχ_eq : ∀ᶠ z in 𝓝ˢ (tsupport (φ : TauCeti.CoordinateSpace n → ℂ)), χ z = 1)
    (hχ'_eq : ∀ᶠ z in 𝓝ˢ (tsupport (χ : TauCeti.CoordinateSpace n → ℂ)), χ' z = 1)
    (hell : ∀ z ∈ tsupport (φ : TauCeti.CoordinateSpace n → ℂ),
      ∀ ξ : TauCeti.CoordinateSpace (n + 1), ξ ≠ 0 →
        N.principalPoly (consCoord 0 z) ξ ≠ 0)
    (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
          (SchwartzMap.smulLeftCLM ℂ
            (fun p : TauCeti.CoordinateSpace (n + 1) ↦ φ (tailCoord p)) w)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
          (SchwartzMap.smulLeftCLM ℂ
            (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ (tailCoord p))
            (N.applySchwartzMap w))‖ +
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2
          (SchwartzMap.smulLeftCLM ℂ
            (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ' (tailCoord p)) w)‖ := by
  obtain ⟨Cag, hCag0, hag⟩ :=
    agmon_local_elliptic_estimate N hN_indep φ χ χ' hφ hχ hχ_eq hχ'_eq hell r
  refine ⟨√Cag, Real.sqrt_nonneg _, fun w ↦ ?_⟩
  let wφ := SchwartzMap.smulLeftCLM ℂ
    (fun p : TauCeti.CoordinateSpace (n + 1) ↦ φ (tailCoord p)) w
  let wχN := SchwartzMap.smulLeftCLM ℂ
    (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ (tailCoord p)) (N.applySchwartzMap w)
  let wχ' := SchwartzMap.smulLeftCLM ℂ
    (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ' (tailCoord p)) w
  have hpt : ∀ ζ : ℝ,
      paramSobolevNormSq r ζ (partialFourierX wφ ζ) ≤
        Cag * paramSobolevNormSq (r - (k : ℝ)) ζ (partialFourierX wχN ζ) +
        Cag * paramSobolevNormSq (r - 1) ζ (partialFourierX wχ' ζ) := fun ζ ↦ by
    have h1 := hag ζ (partialFourierX w ζ)
    rw [← partialFourierX_smulLeft_tail φ w ζ, ← partialFourierX_smulLeft_tail χ' w ζ] at h1
    have hN_eq :
        ((hχ.mul_right (f' := (N.sliceOp ζ).applySchwartz (partialFourierX w ζ))).toSchwartzMap
            (χ.smooth'.mul ((N.sliceOp ζ).contDiff_applySchwartz (partialFourierX w ζ)))) =
          partialFourierX wχN ζ := by
      rw [partialFourierX_smulLeft_tail χ (N.applySchwartzMap w) ζ]
      ext z
      rw [HasCompactSupport.toSchwartzMap_toFun, Pi.mul_apply,
        SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul,
        N.sliceOp_applySchwartz_partialFourierX hN_indep w ζ z, partialFourierX_apply]
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [N.applySchwartzMap_apply hN_bdd w (consCoord x z)]
    rwa [hN_eq] at h1
  have hint1 := integrable_paramSobolevNormSq_partialFourierX r wφ
  have hint2 := (integrable_paramSobolevNormSq_partialFourierX (r - (k : ℝ)) wχN).const_mul Cag
  have hint3 := (integrable_paramSobolevNormSq_partialFourierX (r - 1) wχ').const_mul Cag
  have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 wφ‖ ^ 2 ≤
      (√Cag * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 wχN‖ +
        √Cag * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 wχ'‖) ^ 2 := by
    rw [norm_toBessel_sq_eq_integral_paramSobolevNormSq r wφ]
    have hint_le : ∫ ζ : ℝ, paramSobolevNormSq r ζ (partialFourierX wφ ζ) ≤
        ∫ ζ : ℝ, (Cag * paramSobolevNormSq (r - (k : ℝ)) ζ (partialFourierX wχN ζ) +
          Cag * paramSobolevNormSq (r - 1) ζ (partialFourierX wχ' ζ)) :=
      integral_mono hint1 (hint2.add hint3) hpt
    rw [integral_add hint2 hint3, integral_const_mul, integral_const_mul,
      ← norm_toBessel_sq_eq_integral_paramSobolevNormSq (r - (k : ℝ)) wχN,
      ← norm_toBessel_sq_eq_integral_paramSobolevNormSq (r - 1) wχ'] at hint_le
    have hnonneg : 0 ≤ 2 * (√Cag * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 wχN‖) *
        (√Cag * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 wχ'‖) := by positivity
    calc ∫ ζ : ℝ, paramSobolevNormSq r ζ (partialFourierX wφ ζ)
        ≤ Cag * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 wχN‖ ^ 2 +
          Cag * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 wχ'‖ ^ 2 := hint_le
      _ = (√Cag * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 wχN‖) ^ 2 +
          (√Cag * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 wχ'‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hCag0]
      _ ≤ (√Cag * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 wχN‖ +
          √Cag * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 wχ'‖) ^ 2 := by
            linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Compactly supported smooth local diffeomorphism pullback CLM on $H^r(\mathbb{R}^d, \mathbb{C})$.
-/
lemma exists_smooth_cutoff_pullback_clm {d : ℕ} (r : ℝ)
    {U V : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V) (hΨ_maps : MapsTo Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : LeftInvOn Φ Ψ V)
    {K : Set (TauCeti.CoordinateSpace d)} (hK_comp : IsCompact K) (hK_U : K ⊆ U)
    {ηFun : TauCeti.CoordinateSpace d → ℂ} (hη_zero : ∀ z ∉ K, ηFun z = 0)
    (hon : ContDiffOn ℝ ∞ ηFun U) :
    ∃ T : H^{r}(TauCeti.CoordinateSpace d, ℂ) →L[ℂ] H^{r}(TauCeti.CoordinateSpace d, ℂ),
      ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ∃ F : 𝓢(TauCeti.CoordinateSpace d, ℂ),
          (∀ z, F z = U.indicator (fun y ↦ ηFun y * w (Φ y)) z) ∧
          T (SchwartzMap.toBesselPotentialSpaceCLM r 2 w) =
            SchwartzMap.toBesselPotentialSpaceCLM r 2 F := by
  have hη_cs : HasCompactSupport ηFun := HasCompactSupport.intro hK_comp hη_zero
  have hη_U : tsupport ηFun ⊆ U :=
    (closure_minimal (fun _ hz ↦ by by_contra hm; exact hz (hη_zero _ hm))
      hK_comp.isClosed).trans hK_U
  have hη_cd : ContDiff ℝ ∞ ηFun := by
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ U
    · exact hon.contDiffAt (hU.mem_nhds hz)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hK_comp.isClosed.isOpen_compl.mem_nhds fun hm ↦ hz (hK_U hm))
          fun _ hw ↦ hη_zero _ hw)
  let η : 𝓢(TauCeti.CoordinateSpace d, ℂ) := hη_cs.toSchwartzMap hη_cd
  have hη_coe : (η : TauCeti.CoordinateSpace d → ℂ) = ηFun :=
    funext (HasCompactSupport.toSchwartzMap_toFun hη_cs hη_cd)
  have hη_cs' : HasCompactSupport (η : TauCeti.CoordinateSpace d → ℂ) := hη_coe ▸ hη_cs
  have hη_U' : tsupport (η : TauCeti.CoordinateSpace d → ℂ) ⊆ U := hη_coe ▸ hη_U
  refine ⟨compLocalDiffeoCLM r hU hΦ η hη_cs' hη_U', fun w ↦
    ⟨pullbackSchwartz hU hΦ η hη_cs' hη_U' w, fun z ↦ ?_,
      compLocalDiffeoCLM_toBessel r hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ
        η hη_cs' hη_U' w⟩⟩
  rw [pullbackSchwartz_apply, hη_coe]

end CoordCommutatorAndCylinder

/-! ### Section 2: Manifold Cutoffs, Base Elliptic Locus, and Collar Pullbacks -/

section ManifoldCutoffsAndPullbacks

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
/-- Smooth complex cutoff on $X$ supported in an open neighborhood `U` of a closed set `K` and
equal to `1` on an open neighborhood of `K`. -/
lemma exists_contMDiff_cutoff_between {K U : Set X} (hK : IsClosed K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (V : Set X),
      IsOpen V ∧ K ⊆ V ∧ tsupport (f : X → ℂ) ⊆ U ∧ ∀ x ∈ V, f x = 1 := by
  let Ufam : Bool → Set X := fun b ↦ if b then U else Kᶜ
  have hUfam : ∀ b : Bool, IsOpen (Ufam b) := fun b ↦ by
    cases b
    · exact hK.isOpen_compl
    · exact hU
  have hcov : (Set.univ : Set X) ⊆ ⋃ b : Bool, Ufam b := fun x _ ↦ by
    by_cases hx : x ∈ K
    · exact Set.mem_iUnion.mpr ⟨true, hKU hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  obtain ⟨pou, hpou⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ (n + 1))
    isClosed_univ Ufam hUfam hcov
  let f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨fun x ↦ ((pou true x : ℝ) : ℂ),
      Complex.ofRealCLM.contDiff.contMDiff.comp (pou true).contMDiff⟩
  let V : Set X := (tsupport (pou false : X → ℝ))ᶜ
  refine ⟨f, V, (isClosed_tsupport _).isOpen_compl, ?_, ?_, fun x hx ↦ ?_⟩
  · intro x hxK hxsup
    exact (hpou false hxsup) hxK
  · have hsup : tsupport (f : X → ℂ) ⊆ tsupport (pou true : X → ℝ) :=
      closure_mono fun x hx ↦ Complex.ofReal_ne_zero.mp hx
    exact hsup.trans (hpou true)
  · have hsum : pou true x + pou false x = 1 := by
      have h1 := pou.sum_eq_one (Set.mem_univ x)
      rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h1
      exact h1
    have h0 : pou false x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h1 : pou true x = 1 := by linarith
    change ((pou true x : ℝ) : ℂ) = 1
    rw [h1, Complex.ofReal_one]

/-- Base elliptic locus $\{x \in X \mid \forall q \in {}^{\mathrm{b}}S_x^* X,\;
\sigma_{\mathrm{b}, k}(G)(q) \ne 0\}$ of a $\mathrm{b}$-differential operator $G$ of order $k$. -/
def baseEllipticSet (c : RhoCollar ρ) (k : ℕ)
    (G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) : Set X :=
  {x : X | ∀ q : UnitTangentBundle n X, q.proj = x → diffPrincipalSymbol c k G q ≠ 0}

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
@[simp]
lemma mem_baseEllipticSet_iff (c : RhoCollar ρ) (k : ℕ)
    (G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) (x : X) :
    x ∈ baseEllipticSet c k G ↔
      ∀ q : UnitTangentBundle n X, q.proj = x → diffPrincipalSymbol c k G q ≠ 0 :=
  Iff.rfl

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma isOpen_baseEllipticSet (c : RhoCollar ρ) (k : ℕ)
    (G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ) :
    IsOpen (baseEllipticSet c k G) := by
  let Z : Set (UnitTangentBundle n X) :=
    {q : UnitTangentBundle n X | diffPrincipalSymbol c k G q = 0}
  have hZ_closed : IsClosed Z :=
    isClosed_eq (diffPrincipalSymbol c k G).contMDiff.continuous continuous_const
  have hIm_closed : IsClosed (UnitTangentBundle.baseProj '' Z) :=
    (hZ_closed.isCompact.image UnitTangentBundle.baseProj.contMDiff.continuous).isClosed
  have hEq : baseEllipticSet c k G = (UnitTangentBundle.baseProj '' Z)ᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_ofPred_eq, Z]
    constructor
    · rintro hx ⟨q, hq0, rfl⟩
      exact hx q rfl hq0
    · intro hx q hqx hq0
      exact hx ⟨q, hq0, hqx⟩
  rw [hEq]
  exact hIm_closed.isOpen_compl

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma exists_collarCyl_term (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i j : Fin atlas.bdryCov.count) (ℓ : ℝ)
    (χ : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hχ_cs : HasCompactSupport (χ : TauCeti.CoordinateSpace n → ℂ))
    (hχ_sub : tsupport (χ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target) :
    ∃ (F : vanishingToInfiniteOrder ρ → 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)),
      (∀ u p, F u p = (collarLogOpen c atlas i).indicator (fun q ↦
          χ (tailCoord q) *
            ((radCutVal0 c (Real.exp (q 0)) *
              (atlas.bdryCov.cutoff j ((chartAt (EuclideanSpace ℝ (Fin n))
                (atlas.bdryCov.center i)).symm (tailCoord q))) ^ 2 : ℝ) : ℂ) *
            ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i q)) p) ∧
      (∀ r : ℝ, ∃ T : H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
          H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
        ∀ u : vanishingToInfiniteOrder ρ,
          T (SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas j ℓ u)) =
            SchwartzMap.toBesselPotentialSpaceCLM r 2 (F u)) := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let ej := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center j)
  let U : Set (TauCeti.CoordinateSpace n) := ei.target ∩ ei.symm ⁻¹' ej.source
  let V : Set (TauCeti.CoordinateSpace n) := ej.target ∩ ej.symm ⁻¹' ei.source
  have hU : IsOpen U := ei.continuousOn_symm.isOpen_inter_preimage ei.open_target ej.open_source
  have hV : IsOpen V := ej.continuousOn_symm.isOpen_inter_preimage ej.open_target ei.open_source
  let Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n := ej ∘ ei.symm
  let Ψ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n := ei ∘ ej.symm
  have hΦ : ContDiffOn ℝ ∞ Φ U := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
      simpa [extChartAt, ei] using
        contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej ej.source := by
      simpa [extChartAt, ej] using
        contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := atlas.bdryCov.center j)
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp (h1.mono inter_subset_left) fun _ hz ↦ hz.2)
  have hΨ : ContDiffOn ℝ ∞ Ψ V := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej.symm ej.target := by
      simpa [extChartAt, ej] using
        contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center j)
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei ei.source := by
      simpa [extChartAt, ei] using
        contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := atlas.bdryCov.center i)
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp (h1.mono inter_subset_left) fun _ hz ↦ hz.2)
  have hΦ_maps : MapsTo Φ U V := fun z hz ↦
    ⟨ej.map_source hz.2, by
      simp only [Set.mem_preimage, Φ, Function.comp_apply, ej.left_inv hz.2]
      exact ei.map_target hz.1⟩
  have hΨ_maps : MapsTo Ψ V U := fun z hz ↦
    ⟨ei.map_source hz.2, by
      simp only [Set.mem_preimage, Ψ, Function.comp_apply, ei.left_inv hz.2]
      exact ej.map_target hz.1⟩
  have hΨΦ : LeftInvOn Ψ Φ U := fun z hz ↦ by
    simp only [Ψ, Φ, Function.comp_apply, ej.left_inv hz.2, ei.right_inv hz.1]
  have hΦΨ : LeftInvOn Φ Ψ V := fun z hz ↦ by
    simp only [Ψ, Φ, Function.comp_apply, ei.left_inv hz.2, ej.right_inv hz.1]
  let Kχ : Set (TauCeti.CoordinateSpace n) := tsupport (χ : TauCeti.CoordinateSpace n → ℂ)
  let KχB : Set ↥((𝓡∂ (n + 1)).boundary X) := ei.symm '' Kχ
  have hKχB_comp : IsCompact KχB :=
    hχ_cs.image_of_continuousOn (ei.continuousOn_symm.mono hχ_sub)
  let Kj : Set (TauCeti.CoordinateSpace n) :=
    ei '' (KχB ∩ tsupport (atlas.bdryCov.cutoff j : _ → ℝ))
  have hKj_comp : IsCompact Kj :=
    (hKχB_comp.inter_right (isClosed_tsupport _)).image_of_continuousOn
      (ei.continuousOn.mono fun y hy ↦ by
        rcases hy.1 with ⟨z, hzK, rfl⟩; exact ei.map_target (hχ_sub hzK))
  have hKj_U : Kj ⊆ U := by
    rintro _ ⟨y, ⟨⟨z, hzK, rfl⟩, hyj⟩, rfl⟩
    rw [ei.right_inv (hχ_sub hzK)]
    exact ⟨hχ_sub hzK, atlas.bdryCov.tsupport_cutoff_subset j hyj⟩
  let ηFun : TauCeti.CoordinateSpace n → ℂ := U.indicator fun z ↦
    χ z * ((atlas.bdryCov.cutoff j (ei.symm z) *
      (√(closedChartDensity atlas.bdryCov j (Φ z)))⁻¹ : ℝ) : ℂ)
  have hη_zero : ∀ z ∉ Kj, ηFun z = 0 := fun z hz ↦ by
    by_cases hzU : z ∈ U
    · by_cases hzK : z ∈ Kχ
      · have hnj : ei.symm z ∉ tsupport (atlas.bdryCov.cutoff j : _ → ℝ) := fun hj ↦
          hz ⟨ei.symm z, ⟨⟨z, hzK, rfl⟩, hj⟩, ei.right_inv hzU.1⟩
        dsimp only [ηFun]
        rw [Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hnj]
        simp
      · dsimp only [ηFun]
        rw [Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hzK]
        simp
    · exact Set.indicator_of_notMem hzU _
  have hη_cs : HasCompactSupport ηFun := HasCompactSupport.intro hKj_comp hη_zero
  have hη_tsub : tsupport ηFun ⊆ U :=
    (closure_minimal (fun _ hz ↦ by by_contra hm; exact hz (hη_zero _ hm))
      hKj_comp.isClosed).trans hKj_U
  have hη_cd : ContDiff ℝ ∞ ηFun := by
    have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm U := by
      have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
        simpa [extChartAt, ei] using
          contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)
      exact h1.mono inter_subset_left
    have hon : ContDiffOn ℝ ∞ ηFun U := by
      have hc : ContDiffOn ℝ ∞ (fun z ↦ atlas.bdryCov.cutoff j (ei.symm z)) U :=
        contMDiffOn_iff_contDiffOn.mp ((atlas.bdryCov.cutoff j).contMDiff.comp_contMDiffOn hsymm)
      have hd : ContDiffOn ℝ ∞ (fun z ↦ (√(closedChartDensity atlas.bdryCov j (Φ z)))⁻¹) U :=
        ((contDiffOn_inv_sqrt_closedChartDensity atlas.bdryCov j).mono
          inter_subset_left).comp hΦ hΦ_maps
      exact (χ.smooth'.contDiffOn.mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hc.mul hd))).congr
        fun _ hz ↦ Set.indicator_of_mem hz _
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ U
    · exact hon.contDiffAt (hU.mem_nhds hz)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKj_comp.isClosed.isOpen_compl.mem_nhds fun hm ↦ hz (hKj_U hm))
          fun _ hw ↦ hη_zero _ hw)
  let η : 𝓢(TauCeti.CoordinateSpace n, ℂ) := hη_cs.toSchwartzMap hη_cd
  have hη_coe : (η : TauCeti.CoordinateSpace n → ℂ) = ηFun :=
    funext (HasCompactSupport.toSchwartzMap_toFun hη_cs hη_cd)
  have hη_cs' : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ) := hη_coe ▸ hη_cs
  have hη_U' : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U := hη_coe ▸ hη_tsub
  refine ⟨fun u ↦ cylPullbackSchwartz hU hΦ η hη_cs' hη_U' (bCollarLocSchwartz hρ atlas j ℓ u),
    fun u p ↦ ?_, fun r ↦ ⟨compCylDiffeoCLM r hU hΦ η hη_cs' hη_U', fun u ↦
      compCylDiffeoCLM_toBessel r hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ η hη_cs' hη_U'
        (bCollarLocSchwartz hρ atlas j ℓ u)⟩⟩
  rw [cylPullbackSchwartz_apply]
  change U.indicator (fun y ↦ η y *
    bCollarLocSchwartz hρ atlas j ℓ u (consCoord (p 0) (Φ y))) (tailCoord p) = _
  rw [hη_coe]
  by_cases hpU : tailCoord p ∈ U
  · have hΦV : Φ (tailCoord p) ∈ ej.target := (hΦ_maps hpU).1
    have hpt_ej : ej.symm (Φ (tailCoord p)) = ei.symm (tailCoord p) := ej.left_inv hpU.2
    have hd_pos : 0 < √(closedChartDensity atlas.bdryCov j (Φ (tailCoord p))) :=
      Real.sqrt_pos.mpr (closedChartDensity_pos atlas.bdryCov j hΦV)
    by_cases hlt : p 0 < Real.log c.eps
    · have hpi : p ∈ collarLogOpen c atlas i := ⟨hlt, hpU.1⟩
      have hpj : consCoord (p 0) (Φ (tailCoord p)) ∈ collarLogOpen c atlas j := by
        refine ⟨?_, ?_⟩
        · simpa only [consCoord_zero] using hlt
        · simpa only [tailCoord_consCoord] using hΦV
      have hraw : collarRawParam atlas j (consCoord (p 0) (Φ (tailCoord p))) =
          collarRawParam atlas i p := by
        have hlt' : (consCoord (p 0) (Φ (tailCoord p))) 0 < Real.log c.eps := by
          simpa only [consCoord_zero] using hlt
        rw [collarRawParam_of_lt atlas j hlt', collarRawParam_of_lt atlas i hlt]
        simp only [consCoord_zero, tailCoord_consCoord]
        dsimp only [ej] at hpt_ej
        rw [hpt_ej]
      rw [Set.indicator_of_mem hpU, Set.indicator_of_mem hpi]
      dsimp only [ηFun]
      rw [Set.indicator_of_mem hpU, bCollarLocSchwartz_apply,
        bCollarLocFun_apply_of_mem atlas j ℓ u hpj]
      simp only [consCoord_zero, tailCoord_consCoord, hraw]
      dsimp only [ej] at hpt_ej
      rw [hpt_ej]
      have hd_ne : (√(closedChartDensity atlas.bdryCov j (Φ (tailCoord p))) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hd_pos.ne'
      have hinvC :
          (√(closedChartDensity atlas.bdryCov j (Φ (tailCoord p))) : ℂ)⁻¹ *
            (√(closedChartDensity atlas.bdryCov j (Φ (tailCoord p))) : ℂ) = 1 :=
        inv_mul_cancel₀ hd_ne
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
      calc χ (tailCoord p) *
            ((atlas.bdryCov.cutoff j (ei.symm (tailCoord p)) : ℂ) *
              (√(closedChartDensity atlas.bdryCov j (Φ (tailCoord p))) : ℂ)⁻¹) *
            ((Real.exp (-ℓ * p 0) : ℂ) *
              (radCutVal0 c (Real.exp (p 0)) : ℂ) *
              (atlas.bdryCov.cutoff j (ei.symm (tailCoord p)) : ℂ) *
              (√(closedChartDensity atlas.bdryCov j (Φ (tailCoord p))) : ℂ) *
              u.1 (collarRawParam atlas i p))
          = χ (tailCoord p) *
              ((radCutVal0 c (Real.exp (p 0)) : ℂ) *
                (atlas.bdryCov.cutoff j (ei.symm (tailCoord p)) : ℂ) ^ 2) *
              (Real.exp (-ℓ * p 0) : ℂ) * u.1 (collarRawParam atlas i p) *
              ((√(closedChartDensity atlas.bdryCov j (Φ (tailCoord p))) : ℂ)⁻¹ *
                (√(closedChartDensity atlas.bdryCov j (Φ (tailCoord p))) : ℂ)) := by ring
        _ = _ := by rw [hinvC, mul_one]
    · have hni : p ∉ collarLogOpen c atlas i := fun h ↦ hlt h.1
      have hnj : consCoord (p 0) (Φ (tailCoord p)) ∉ collarLogOpen c atlas j := fun h ↦
        hlt (by simpa only [consCoord_zero] using h.1)
      rw [Set.indicator_of_mem hpU, Set.indicator_of_notMem hni, bCollarLocSchwartz_apply,
        bCollarLocFun_apply_of_notMem atlas j ℓ u hnj, mul_zero]
  · rw [Set.indicator_of_notMem hpU]
    symm
    refine Set.indicator_apply_eq_zero.mpr fun hpi ↦ ?_
    have hns : ei.symm (tailCoord p) ∉ ej.source := fun hs ↦ hpU ⟨hpi.2, hs⟩
    have hnc : ei.symm (tailCoord p) ∉ tsupport (atlas.bdryCov.cutoff j : _ → ℝ) := fun hc ↦
      hns (atlas.bdryCov.tsupport_cutoff_subset j hc)
    rw [image_eq_zero_of_notMem_tsupport hnc]
    simp

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
/-- Deep-left-tail unweighted collar pullback Schwartz map: for `R₀ ≤ log (c.eps / 10) - 2` and
compactly supported `χ` inside boundary chart `i`, represents
`collarLeftCut R₀ (q 0) * χ (tailCoord q) * exp (-ℓ q 0) * u (collarRawParam i q)` with a global
$H^r$ norm bound in terms of `embedDotSmoothConst hρ atlas r ℓ u`. -/
lemma exists_collarTail_schwartz_and_bound (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) (ℓ : ℝ)
    (χ : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hχ_cs : HasCompactSupport (χ : TauCeti.CoordinateSpace n → ℂ))
    (hχ_sub : tsupport (χ : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target)
    {R₀ : ℝ} (hR₀ : R₀ ≤ Real.log (c.eps / 10) - 2) :
    ∃ W : vanishingToInfiniteOrder ρ → 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
      (∀ u p, W u p = (collarLogOpen c atlas i).indicator (fun q ↦
          collarLeftCut R₀ (q 0) * χ (tailCoord q) *
            ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i q)) p) ∧
      (∀ r : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : vanishingToInfiniteOrder ρ,
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (W u)‖ ≤
          C * ‖embedDotSmoothConst hρ atlas r ℓ u‖) := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  have hterms := fun j : Fin atlas.bdryCov.count ↦
    exists_collarCyl_term hρ atlas i j ℓ χ hχ_cs hχ_sub
  choose Fj hFj_val hFj_clm using hterms
  let cutFun : TauCeti.CoordinateSpace (n + 1) → ℂ := fun p ↦ collarLeftCut R₀ (p 0)
  have hcut_cd : ContDiff ℝ ∞ cutFun := (contDiff_collarLeftCut R₀).comp (headCLM n).contDiff
  have hcut_bd : ∀ m : ℕ, ∃ C, ∀ p : TauCeti.CoordinateSpace (n + 1),
      ‖iteratedFDeriv ℝ m cutFun p‖ ≤ C :=
    (bounded_derivs_comp_head (contDiff_collarLeftCut R₀) (bounded_derivs_collarLeftCut R₀)).2
  have hcut_tg := hasTemperateGrowth_of_bounded_derivs hcut_cd hcut_bd
  refine ⟨fun u ↦ SchwartzMap.smulLeftCLM ℂ cutFun (∑ j : Fin atlas.bdryCov.count, Fj j u),
    fun u p ↦ ?_, fun r ↦ ?_⟩
  · rw [SchwartzMap.smulLeftCLM_apply_apply hcut_tg, sum_apply, smul_eq_mul]
    simp_rw [hFj_val]
    by_cases hcut0 : collarLeftCut R₀ (p 0) = 0
    · dsimp only [cutFun]
      rw [hcut0, zero_mul]
      symm
      exact Set.indicator_apply_eq_zero.mpr fun _ ↦ by rw [hcut0, zero_mul, zero_mul, zero_mul]
    · have hlt_R : p 0 < R₀ + 1 := by
        by_contra hge
        exact hcut0 (collarLeftCut_eq_zero_of_ge R₀ (not_lt.mp hge))
      have hrad1 : radCutVal0 c (Real.exp (p 0)) = 1 := by
        refine radCutVal0_eq_one_of_le c ?_
        have hle : p 0 ≤ Real.log (c.eps / 10) := by linarith
        calc Real.exp (p 0) ≤ Real.exp (Real.log (c.eps / 10)) := Real.exp_le_exp.mpr hle
          _ = c.eps / 10 := Real.exp_log (by linarith [c.eps_pos])
      by_cases hpi : p ∈ collarLogOpen c atlas i
      · simp_rw [Set.indicator_of_mem hpi, hrad1, one_mul]
        have hsum1 : ∑ j : Fin atlas.bdryCov.count,
            (((atlas.bdryCov.cutoff j (ei.symm (tailCoord p))) ^ 2 : ℝ) : ℂ) = 1 := by
          exact_mod_cast atlas.bdryCov.sum_cutoff_sq (ei.symm (tailCoord p))
        have hfac : ∑ j : Fin atlas.bdryCov.count,
            χ (tailCoord p) * (((atlas.bdryCov.cutoff j (ei.symm (tailCoord p))) ^ 2 : ℝ) : ℂ) *
              ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i p) =
            χ (tailCoord p) * ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i p) := by
          calc ∑ j : Fin atlas.bdryCov.count,
                χ (tailCoord p) * (((atlas.bdryCov.cutoff j (ei.symm (tailCoord p))) ^ 2 : ℝ) : ℂ) *
                  ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i p)
              = (∑ j : Fin atlas.bdryCov.count,
                  (((atlas.bdryCov.cutoff j (ei.symm (tailCoord p))) ^ 2 : ℝ) : ℂ)) *
                  (χ (tailCoord p) * ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) *
                    u.1 (collarRawParam atlas i p)) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = _ := by rw [hsum1, one_mul]
        rw [hfac]
        dsimp only [cutFun]
        ring
      · simp_rw [Set.indicator_of_notMem hpi]
        simp
  · obtain ⟨Ccut, hCcut0, hCcut⟩ := exists_norm_smul_toBessel_le r hcut_cd hcut_bd
    choose Tj hTj using fun j ↦ hFj_clm j r
    refine ⟨Ccut * ∑ j : Fin atlas.bdryCov.count, ‖Tj j‖,
      mul_nonneg hCcut0 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), fun u ↦ ?_⟩
    have hsum_le : ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
          (∑ j : Fin atlas.bdryCov.count, Fj j u)‖ ≤
        (∑ j : Fin atlas.bdryCov.count, ‖Tj j‖) * ‖embedDotSmoothConst hρ atlas r ℓ u‖ := by
      rw [map_sum]
      calc ‖∑ j : Fin atlas.bdryCov.count, SchwartzMap.toBesselPotentialSpaceCLM r 2 (Fj j u)‖
          ≤ ∑ j : Fin atlas.bdryCov.count, ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (Fj j u)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin atlas.bdryCov.count, ‖Tj j‖ * ‖embedDotSmoothConst hρ atlas r ℓ u‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← hTj j u]
            calc ‖Tj j (SchwartzMap.toBesselPotentialSpaceCLM r 2
                    (bCollarLocSchwartz hρ atlas j ℓ u))‖
                ≤ ‖Tj j‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
                    (bCollarLocSchwartz hρ atlas j ℓ u)‖ := (Tj j).le_opNorm _
              _ ≤ ‖Tj j‖ * ‖embedDotSmoothConst hρ atlas r ℓ u‖ := by
                  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                  have hle := PiLp.norm_apply_le (embedDotSmoothConst hρ atlas r ℓ u).val.1 (.inr j)
                  change _ ≤ ‖(embedDotSmoothConst hρ atlas r ℓ u).val.1‖
                  simpa only [embedDotSmoothConst_val_apply, bChartLocSchwartz_inr] using hle
        _ = (∑ j : Fin atlas.bdryCov.count, ‖Tj j‖) * ‖embedDotSmoothConst hρ atlas r ℓ u‖ := by
            rw [Finset.sum_mul]
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 _‖
        ≤ Ccut * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
            (∑ j : Fin atlas.bdryCov.count, Fj j u)‖ := hCcut _
      _ ≤ Ccut * ((∑ j : Fin atlas.bdryCov.count, ‖Tj j‖) *
            ‖embedDotSmoothConst hρ atlas r ℓ u‖) := mul_le_mul_of_nonneg_left hsum_le hCcut0
      _ = (Ccut * ∑ j : Fin atlas.bdryCov.count, ‖Tj j‖) *
            ‖embedDotSmoothConst hρ atlas r ℓ u‖ := by ring

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
/-- Compactly supported pullback bound in log-collar chart `i`: for any compactly supported
`α : 𝓢(ℝ^{n+1}, ℂ)` with `tsupport α ⊆ collarLogOpen c atlas i`, the weighted pullback
`α * exp (-ℓ q 0) * (u ∘ collarRawParam i)` is bounded in $H^r$ by `embedDotSmoothConst r ℓ u`. -/
lemma exists_compactCollarPullback_bound (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) (i : Fin atlas.bdryCov.count)
    (α : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
    (hα_cs : HasCompactSupport (α : TauCeti.CoordinateSpace (n + 1) → ℂ))
    (hα_sub : tsupport (α : TauCeti.CoordinateSpace (n + 1) → ℂ) ⊆ collarLogOpen c atlas i) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : vanishingToInfiniteOrder ρ) (G : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)),
        (∀ p, G p = (collarLogOpen c atlas i).indicator
            (fun q ↦ α q * ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i q)) p) →
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 G‖ ≤
          C * ‖embedDotSmoothConst hρ atlas r ℓ u‖ := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let K : Set (TauCeti.CoordinateSpace (n + 1)) :=
    tsupport (α : TauCeti.CoordinateSpace (n + 1) → ℂ)
  let KX : Set X := collarRawParam atlas i '' K
  have hKX_comp : IsCompact KX :=
    hα_cs.image_of_continuousOn ((contMDiffOn_collarRawParam atlas i).continuousOn.mono hα_sub)
  have hKX_src : KX ⊆ collarChartSource atlas i := by
    rintro _ ⟨p, hpK, rfl⟩
    exact collarRawParam_mem_collarChartSource atlas i (hα_sub hpK)
  have hterm_int : ∀ b : Fin atlas.intCount,
      ∃ (C : ℝ), 0 ≤ C ∧ ∀ u : vanishingToInfiniteOrder ρ,
        ∃ F : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
          (∀ p, F p = (collarLogOpen c atlas i).indicator
            (fun q ↦ α q * (((intWeight atlas b (collarRawParam atlas i q)) ^ 2 : ℝ) : ℂ) *
              ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i q)) p) ∧
          ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 F‖ ≤
            C * ‖embedDotSmoothConst hρ atlas r ℓ u‖ := fun b ↦ by
    let eb := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter b)
    let Sb : Set X :=
      (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter b)).source ∩ {y | 0 < ρ y}
    have hSb : IsOpen Sb :=
      (chartAt _ _).open_source.inter (isOpen_lt continuous_const ρ.contMDiff.continuous)
    let U : Set (TauCeti.CoordinateSpace (n + 1)) :=
      collarLogOpen c atlas i ∩ collarRawParam atlas i ⁻¹' Sb
    let V : Set (TauCeti.CoordinateSpace (n + 1)) :=
      intChartOpen ρ (atlas.intCenter b) ∩ eb.symm ⁻¹' collarChartSource atlas i
    have hU : IsOpen U :=
      (contMDiffOn_collarRawParam atlas i).continuousOn.isOpen_inter_preimage
        (isOpen_collarLogOpen c atlas i) hSb
    have hV : IsOpen V :=
      (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).continuousOn.isOpen_inter_preimage
        (isOpen_intChartOpen hρ _) (isOpen_collarChartSource atlas i)
    let Φ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) :=
      eb ∘ collarRawParam atlas i
    let Ψ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) :=
      collarLogCoord atlas i ∘ eb.symm
    have hΦ : ContDiffOn ℝ ∞ Φ U := by
      have h1 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ∞ eb Sb :=
        (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := ∞) (x := atlas.intCenter b)).mono
          fun _ hy ↦ hy.1
      exact contMDiffOn_iff_contDiffOn.mp <| h1.comp
        ((contMDiffOn_collarRawParam atlas i).mono inter_subset_left) fun _ hp ↦ hp.2
    have hΨ : ContDiffOn ℝ ∞ Ψ V :=
      contMDiffOn_iff_contDiffOn.mp <| (contMDiffOn_collarLogCoord atlas i).comp
        ((contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).mono inter_subset_left)
        fun _ hz ↦ hz.2
    have hΦ_maps : MapsTo Φ U V := fun p hp ↦
      ⟨⟨collarRawParam atlas i p, hp.2, rfl⟩, by
        simp only [Set.mem_preimage, Φ, Function.comp_apply,
          eb.left_inv (by rw [extChartAt_source]; exact hp.2.1)]
        exact collarRawParam_mem_collarChartSource atlas i hp.1⟩
    have hΨ_maps : MapsTo Ψ V U := fun z hz ↦
      ⟨collarLogCoord_mem_collarLogOpen atlas i hz.2, by
        simp only [Set.mem_preimage, Ψ, Function.comp_apply,
          collarRawParam_collarLogCoord atlas i hz.2]
        exact symm_mem_intSource_of_mem_intChartOpen hz.1⟩
    have hΨΦ : LeftInvOn Ψ Φ U := fun p hp ↦ by
      simp only [Ψ, Φ, Function.comp_apply,
        eb.left_inv (by rw [extChartAt_source]; exact hp.2.1),
        collarLogCoord_collarRawParam atlas i hp.1]
    have hΦΨ : LeftInvOn Φ Ψ V := fun z hz ↦ by
      simp only [Ψ, Φ, Function.comp_apply, collarRawParam_collarLogCoord atlas i hz.2,
        eb.right_inv (intChartOpen_subset_target (ρ := ρ) _ hz.1)]
    let Kb : Set (TauCeti.CoordinateSpace (n + 1)) :=
      collarLogCoord atlas i '' (KX ∩ tsupport (intWeight atlas b : X → ℝ))
    have hKb_comp : IsCompact Kb :=
      (hKX_comp.inter_right (isClosed_tsupport _)).image_of_continuousOn
        ((contMDiffOn_collarLogCoord atlas i).continuousOn.mono fun _ hx ↦ hKX_src hx.1)
    have hKb_U : Kb ⊆ U := by
      rintro _ ⟨x, ⟨hxK, hxb⟩, rfl⟩
      refine ⟨collarLogCoord_mem_collarLogOpen atlas i (hKX_src hxK), ?_⟩
      simp only [Set.mem_preimage, collarRawParam_collarLogCoord atlas i (hKX_src hxK)]
      exact tsupport_intWeight_subset atlas b hxb
    let ηFun : TauCeti.CoordinateSpace (n + 1) → ℂ := U.indicator fun p ↦
      α p * ((Real.exp (-ℓ * p 0) * intWeight atlas b (collarRawParam atlas i p) *
        (√(intBDensity atlas b (Φ p)))⁻¹ : ℝ) : ℂ)
    have hη_zero : ∀ p ∉ Kb, ηFun p = 0 := fun p hp ↦ by
      by_cases hpU : p ∈ U
      · by_cases hpK : p ∈ K
        · have hnb : collarRawParam atlas i p ∉ tsupport (intWeight atlas b : X → ℝ) := fun hb ↦
            hp ⟨collarRawParam atlas i p, ⟨⟨p, hpK, rfl⟩, hb⟩,
              collarLogCoord_collarRawParam atlas i hpU.1⟩
          dsimp only [ηFun]
          rw [Set.indicator_of_mem hpU, image_eq_zero_of_notMem_tsupport hnb]
          simp
        · dsimp only [ηFun]
          rw [Set.indicator_of_mem hpU, image_eq_zero_of_notMem_tsupport hpK]
          simp
      · exact Set.indicator_of_notMem hpU _
    have hon : ContDiffOn ℝ ∞ ηFun U := by
      have hraw := (contMDiffOn_collarRawParam atlas i).mono
        (inter_subset_left (t := collarRawParam atlas i ⁻¹' Sb))
      have hexp : ContDiffOn ℝ ∞ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (-ℓ * p 0))
          U := (Real.contDiff_exp.comp (contDiff_const.mul (headCLM n).contDiff)).contDiffOn
      have hc : ContDiffOn ℝ ∞ (fun p ↦ intWeight atlas b (collarRawParam atlas i p)) U :=
        contMDiffOn_iff_contDiffOn.mp ((intWeight atlas b).contMDiff.comp_contMDiffOn hraw)
      have hd : ContDiffOn ℝ ∞ (fun p ↦ (√(intBDensity atlas b (Φ p)))⁻¹) U :=
        (contDiffOn_inv_sqrt_intBDensity atlas b).comp hΦ fun _ hp ↦ (hΦ_maps hp).1
      exact (α.smooth'.contDiffOn.mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn ((hexp.mul hc).mul hd))).congr
        fun _ hp ↦ Set.indicator_of_mem hp _
    obtain ⟨T, hT⟩ := exists_smooth_cutoff_pullback_clm r hU hV hΦ hΨ hΦ_maps hΨ_maps
      hΨΦ hΦΨ hKb_comp hKb_U hη_zero hon
    refine ⟨‖T‖, norm_nonneg _, fun u ↦ ?_⟩
    obtain ⟨F, hF_val, hF_eq⟩ := hT (bIntLocSchwartz hρ atlas b u)
    refine ⟨F, fun p ↦ ?_, ?_⟩
    · rw [hF_val]
      by_cases hpU : p ∈ U
      · have hΦb : Φ p ∈ intChartOpen ρ (atlas.intCenter b) := (hΦ_maps hpU).1
        have hleft : eb.symm (Φ p) = collarRawParam atlas i p :=
          eb.left_inv (by rw [extChartAt_source]; exact hpU.2.1)
        have hd_ne : (√(intBDensity atlas b (Φ p)) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (intBDensity_pos atlas b hΦb)).ne'
        rw [Set.indicator_of_mem hpU, Set.indicator_of_mem hpU.1]
        dsimp only [ηFun]
        rw [Set.indicator_of_mem hpU, bIntLocSchwartz_apply,
          bIntLocFun_apply_of_mem atlas b u hΦb, hleft]
        simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
        have hinv : (√(intBDensity atlas b (Φ p)) : ℂ)⁻¹ *
            (√(intBDensity atlas b (Φ p)) : ℂ) = 1 := inv_mul_cancel₀ hd_ne
        calc α p * ((Real.exp (-ℓ * p 0) : ℂ) * (intWeight atlas b (collarRawParam atlas i p) : ℂ) *
              (√(intBDensity atlas b (Φ p)) : ℂ)⁻¹) *
              ((intWeight atlas b (collarRawParam atlas i p) : ℂ) *
                (√(intBDensity atlas b (Φ p)) : ℂ) * u.1 (collarRawParam atlas i p))
            = α p * ((intWeight atlas b (collarRawParam atlas i p) : ℂ) ^ 2) *
                (Real.exp (-ℓ * p 0) : ℂ) * u.1 (collarRawParam atlas i p) *
                ((√(intBDensity atlas b (Φ p)) : ℂ)⁻¹ * (√(intBDensity atlas b (Φ p)) : ℂ)) :=
              by ring
          _ = _ := by rw [hinv, mul_one]
      · rw [Set.indicator_of_notMem hpU]
        symm
        refine Set.indicator_apply_eq_zero.mpr fun hpi ↦ ?_
        have hns : collarRawParam atlas i p ∉ Sb := fun hs ↦ hpU ⟨hpi, hs⟩
        have hnt : collarRawParam atlas i p ∉ tsupport (intWeight atlas b : X → ℝ) := fun ht ↦
          hns (tsupport_intWeight_subset atlas b ht)
        rw [image_eq_zero_of_notMem_tsupport hnt]
        simp
    · rw [← hF_eq]
      calc ‖T (SchwartzMap.toBesselPotentialSpaceCLM r 2 (bIntLocSchwartz hρ atlas b u))‖
          ≤ ‖T‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bIntLocSchwartz hρ atlas b u)‖ :=
            T.le_opNorm _
        _ ≤ ‖T‖ * ‖embedDotSmoothConst hρ atlas r ℓ u‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hle := PiLp.norm_apply_le (embedDotSmoothConst hρ atlas r ℓ u).val.1 (.inl b)
            change _ ≤ ‖(embedDotSmoothConst hρ atlas r ℓ u).val.1‖
            simpa only [embedDotSmoothConst_val_apply, bChartLocSchwartz_inl] using hle
  have hKtail_comp : IsCompact (tailCoord '' K) := hα_cs.image (continuous_tailCoord n)
  have hKtail_sub : tailCoord '' K ⊆ ei.target := by
    rintro _ ⟨p, hpK, rfl⟩
    exact (hα_sub hpK).2
  obtain ⟨θ, hθ_cs, hθ_sub, hθ_eq⟩ :=
    exists_complex_schwartz_cutoff_between hKtail_comp ei.open_target hKtail_sub
  let multFun : TauCeti.CoordinateSpace (n + 1) → ℂ :=
    fun p ↦ α p * ((radCutVal0 c (Real.exp (p 0)) : ℝ) : ℂ)
  have hmult_cs : HasCompactSupport multFun :=
    HasCompactSupport.of_support_subset_isCompact hα_cs fun p hp ↦
      subset_tsupport _ (fun h0 ↦ hp (by simp [multFun, h0]))
  have hmult_cd : ContDiff ℝ ∞ multFun :=
    α.smooth'.mul ((bounded_derivs_radCutVal0_exp c).1.comp (headCLM n).contDiff)
  let multS : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := hmult_cs.toSchwartzMap hmult_cd
  have hmult_coe : (multS : TauCeti.CoordinateSpace (n + 1) → ℂ) = multFun :=
    funext (HasCompactSupport.toSchwartzMap_toFun hmult_cs hmult_cd)
  have hmult_bd : ∀ m : ℕ, ∃ C, ∀ p, ‖iteratedFDeriv ℝ m multFun p‖ ≤ C := fun m ↦ by
    rw [← hmult_coe]
    exact (bounded_derivs_schwartz multS).2 m
  have hmult_tg := hasTemperateGrowth_of_bounded_derivs hmult_cd hmult_bd
  obtain ⟨Cm, hCm0, hCm⟩ := exists_norm_smul_toBessel_le r hmult_cd hmult_bd
  have hterm_col : ∀ j : Fin atlas.bdryCov.count,
      ∃ (C : ℝ), 0 ≤ C ∧ ∀ u : vanishingToInfiniteOrder ρ,
        ∃ H : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
          (∀ p, H p = (collarLogOpen c atlas i).indicator
            (fun q ↦ α q * (((collarWeight atlas j (collarRawParam atlas i q)) ^ 2 : ℝ) : ℂ) *
              ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i q)) p) ∧
          ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 H‖ ≤
            C * ‖embedDotSmoothConst hρ atlas r ℓ u‖ := fun j ↦ by
    obtain ⟨Fj, hFj_val, hFj_clm⟩ := exists_collarCyl_term hρ atlas i j ℓ θ hθ_cs hθ_sub
    obtain ⟨Tj, hTj⟩ := hFj_clm r
    refine ⟨Cm * ‖Tj‖, mul_nonneg hCm0 (norm_nonneg _), fun u ↦
      ⟨SchwartzMap.smulLeftCLM ℂ multFun (Fj u), fun p ↦ ?_, ?_⟩⟩
    · rw [SchwartzMap.smulLeftCLM_apply_apply hmult_tg, smul_eq_mul, hFj_val]
      by_cases hpi : p ∈ collarLogOpen c atlas i
      · rw [Set.indicator_of_mem hpi, Set.indicator_of_mem hpi]
        by_cases hpK : p ∈ K
        · have hθ1 : θ (tailCoord p) = 1 :=
            mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hθ_eq (tailCoord p) ⟨p, hpK, rfl⟩)
          have hsrc := collarRawParam_mem_collarChartSource atlas i hpi
          have hcol : collarRawParam atlas i p ∈ (c.collarOpens : Set X) := hsrc.2.1
          have hrho : ρ (collarRawParam atlas i p) = Real.exp (p 0) :=
            rho_collarRawParam atlas i hpi.1
          have ht : Real.exp (p 0) ∈ Set.Ico (0 : ℝ) c.eps :=
            ⟨(Real.exp_pos _).le, by
              calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hpi.1
                _ = c.eps := Real.exp_log c.eps_pos⟩
          have hproj : collarBdryProj c ⟨collarRawParam atlas i p, hcol⟩ =
              ei.symm (tailCoord p) := by
            have hsub : (⟨collarRawParam atlas i p, hcol⟩ : c.collarOpens) =
                ⟨collarParam c (ei.symm (tailCoord p)) ht,
                  collarParam_mem_collarOpens c _ ht⟩ :=
              Subtype.ext (collarRawParam_of_lt atlas i hpi.1)
            rw [hsub]
            exact collarBdryProj_collarParam c _ ht
          have hcw : collarWeight atlas j (collarRawParam atlas i p) =
              radCutVal0 c (Real.exp (p 0)) * atlas.bdryCov.cutoff j (ei.symm (tailCoord p)) := by
            rw [collarWeight_apply_of_mem atlas j hcol, radCut0_apply, hrho, hproj]
          rw [hθ1, one_mul, hcw]
          dsimp only [multFun]
          push_cast
          ring
        · have hα0 : α p = 0 := image_eq_zero_of_notMem_tsupport hpK
          dsimp only [multFun]
          rw [hα0]
          ring
      · rw [Set.indicator_of_notMem hpi, Set.indicator_of_notMem hpi, mul_zero]
    · calc ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
              (SchwartzMap.smulLeftCLM ℂ multFun (Fj u))‖
          ≤ Cm * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (Fj u)‖ := hCm _
        _ ≤ Cm * (‖Tj‖ * ‖embedDotSmoothConst hρ atlas r ℓ u‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hCm0
            rw [← hTj u]
            calc ‖Tj (SchwartzMap.toBesselPotentialSpaceCLM r 2
                    (bCollarLocSchwartz hρ atlas j ℓ u))‖
                ≤ ‖Tj‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
                    (bCollarLocSchwartz hρ atlas j ℓ u)‖ := Tj.le_opNorm _
              _ ≤ ‖Tj‖ * ‖embedDotSmoothConst hρ atlas r ℓ u‖ := by
                  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                  have hle := PiLp.norm_apply_le (embedDotSmoothConst hρ atlas r ℓ u).val.1 (.inr j)
                  change _ ≤ ‖(embedDotSmoothConst hρ atlas r ℓ u).val.1‖
                  simpa only [embedDotSmoothConst_val_apply, bChartLocSchwartz_inr] using hle
        _ = (Cm * ‖Tj‖) * ‖embedDotSmoothConst hρ atlas r ℓ u‖ := by ring
  choose C_int hC_int0 hInt using hterm_int
  choose C_col hC_col0 hCol using hterm_col
  refine ⟨(∑ b : Fin atlas.intCount, C_int b) + ∑ j : Fin atlas.bdryCov.count, C_col j,
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ hC_int0 _)
      (Finset.sum_nonneg fun _ _ ↦ hC_col0 _), fun u G hG_val ↦ ?_⟩
  choose Fb hFb_val hFb_le using fun b ↦ hInt b u
  choose Hj hHj_val hHj_le using fun j ↦ hCol j u
  have hG_eq : G = (∑ b : Fin atlas.intCount, Fb b) + ∑ j : Fin atlas.bdryCov.count, Hj j := by
    ext p
    rw [hG_val, add_apply, sum_apply, sum_apply]
    simp_rw [hFb_val, hHj_val]
    by_cases hpi : p ∈ collarLogOpen c atlas i
    · simp_rw [Set.indicator_of_mem hpi]
      have hsum1 : (∑ b : Fin atlas.intCount,
            (((intWeight atlas b (collarRawParam atlas i p)) ^ 2 : ℝ) : ℂ)) +
          (∑ j : Fin atlas.bdryCov.count,
            (((collarWeight atlas j (collarRawParam atlas i p)) ^ 2 : ℝ) : ℂ)) = 1 := by
        exact_mod_cast sum_sq_bWeights atlas (collarRawParam atlas i p)
      calc α p * ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i p)
          = ((∑ b : Fin atlas.intCount,
                (((intWeight atlas b (collarRawParam atlas i p)) ^ 2 : ℝ) : ℂ)) +
              (∑ j : Fin atlas.bdryCov.count,
                (((collarWeight atlas j (collarRawParam atlas i p)) ^ 2 : ℝ) : ℂ))) *
              (α p * ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i p)) := by
              rw [hsum1, one_mul]
        _ = (∑ b : Fin atlas.intCount,
              α p * (((intWeight atlas b (collarRawParam atlas i p)) ^ 2 : ℝ) : ℂ) *
                ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i p)) +
            (∑ j : Fin atlas.bdryCov.count,
              α p * (((collarWeight atlas j (collarRawParam atlas i p)) ^ 2 : ℝ) : ℂ) *
                ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * u.1 (collarRawParam atlas i p)) := by
              rw [add_mul, Finset.sum_mul, Finset.sum_mul]
              congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp_rw [Set.indicator_of_notMem hpi]
      simp
  rw [hG_eq, map_add, map_sum, map_sum]
  calc ‖(∑ b : Fin atlas.intCount, SchwartzMap.toBesselPotentialSpaceCLM r 2 (Fb b)) +
          ∑ j : Fin atlas.bdryCov.count, SchwartzMap.toBesselPotentialSpaceCLM r 2 (Hj j)‖
      ≤ ‖∑ b : Fin atlas.intCount, SchwartzMap.toBesselPotentialSpaceCLM r 2 (Fb b)‖ +
          ‖∑ j : Fin atlas.bdryCov.count, SchwartzMap.toBesselPotentialSpaceCLM r 2 (Hj j)‖ :=
        norm_add_le _ _
    _ ≤ (∑ b : Fin atlas.intCount, ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (Fb b)‖) +
          ∑ j : Fin atlas.bdryCov.count, ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (Hj j)‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ b : Fin atlas.intCount, C_int b * ‖embedDotSmoothConst hρ atlas r ℓ u‖) +
          ∑ j : Fin atlas.bdryCov.count, C_col j * ‖embedDotSmoothConst hρ atlas r ℓ u‖ :=
        add_le_add (Finset.sum_le_sum fun b _ ↦ hFb_le b) (Finset.sum_le_sum fun j _ ↦ hHj_le j)
    _ = ((∑ b : Fin atlas.intCount, C_int b) + ∑ j : Fin atlas.bdryCov.count, C_col j) *
          ‖embedDotSmoothConst hρ atlas r ℓ u‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]

end ManifoldCutoffsAndPullbacks

end Microlocal
