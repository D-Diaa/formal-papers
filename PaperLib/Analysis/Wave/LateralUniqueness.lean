/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.CylinderTrace
public import PaperLib.Geometry.Riemannian.MatrixMetric

import PaperLib.Analysis.Wave.EuclideanWave
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential

/-!
# Matrix-Metric Null-Cone Wavefront, Early-Time Agreement, and Window Sharpness

This module formalizes the Riemannian null-cone wavefront bundle for smooth positive-definite
matrix metrics on `ℝ³`, verifies Euclidean specialization and early-time fundamental-solution
agreement for `euclPointSourceDist`, and constructs an explicit Kirchhoff counterexample proving
sharpness of Tataru's `2 R` lateral observation window on `Spacetime3 = ℝ³ × ℝ`:

1. **Riemannian Null-Cone Wavefront Bundle (`HyperbolicWave.matrixGeodesic`,
   `HyperbolicWave.matrixGeodesicInterval`, `HyperbolicWave.matrixNullConeWaveFront`)**:
   maximal geodesics `γ_{p,ω}(t)` on their maximal existence interval `I_{p,ω}` and punctured
   forward null bicharacteristic cotangent rays
   `((γ_{p,ω}(t), t), (r g(γ_{p,ω}(t)) γ̇_{p,ω}(t), -r))` with unit `g(p)`-norm initial velocity
   `⟪g(p) ω, ω⟫ = 1` and `t ∈ I_{p,ω} ∩ (0, ∞)` for any smooth positive-definite matrix metric
   `g : ℝ³ → M₃(ℝ)`, together with `g(p) = 1` sphere reduction
   (`mem_matrixNullConeWaveFront_iff_of_eq_one`) and exact Euclidean specialization
   (`matrixGeodesicInterval_const_one`, `matrixGeodesic_const_one`,
   `matrixNullConeWaveFront_const_one`).
2. **Early-Time Exterior Agreement, Euclidean Forward Verification, and Window Sharpness**:
   `isVanishingOn_acousticWaveOpDist_euclPointSourceDist_sub` proves that whenever `A = 1` and
   `b = 0` outside `ball 0 R`, `ℒ_{A,b}(euclPointSourceDist p)` agrees with `pointSourceImpulse p`
   on `{t < ‖p‖ - R}`; `euclPointSourceDist_forward_properties` verifies the forward IVP, causal
   support, local `L²` regularity, and exact null-cone wavefront set for `(A, b) = (1, 0)`; and
   `exists_kirchhoff_counterexample_short_window` constructs a smooth nonzero classical wave on
   `ℝ³ × ℝ` vanishing on `{1 ≤ ‖x‖} × (-1/2, 1/2)` with `w 0 = 1`, showing sharpness of the `2 R`
   observation window.

## Main declarations

* `HyperbolicWave.matrixGeodesic`, `HyperbolicWave.matrixGeodesic_def`,
  `HyperbolicWave.matrixGeodesicInterval`, `HyperbolicWave.matrixGeodesicInterval_def`,
  `HyperbolicWave.matrixNullConeWaveFront`, `HyperbolicWave.matrixNullConeWaveFront_def`,
  `HyperbolicWave.mem_matrixNullConeWaveFront_iff`,
  `HyperbolicWave.mem_matrixNullConeWaveFront_iff_of_eq_one`
* `HyperbolicWave.matrixGeodesicInterval_const_one`, `HyperbolicWave.matrixGeodesic_const_one`,
  `HyperbolicWave.matrixNullConeWaveFront_const_one`
* `HyperbolicWave.isVanishingOn_acousticWaveOpDist_euclPointSourceDist_sub`,
  `HyperbolicWave.euclPointSourceDist_forward_properties`,
  `HyperbolicWave.exists_kirchhoff_counterexample_short_window`
-/

public section

noncomputable section

open Bundle Complex Distribution Filter Function InnerProductSpace Laplacian LineDeriv
  MeasureTheory Metric PaperLib Set TauCeti TauCeti.Manifold TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal Manifold RealInnerProductSpace

namespace HyperbolicWave

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "I3" => (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))

/-! ### 1. Matrix-metric geodesics and punctured null-cone wavefront bundle -/

section MatrixNullCone

/-- Maximal geodesic `γ_{p,u}(t)` in `(ℝ³, g)` starting at `p` with initial coordinate velocity `u`
for a smooth positive-definite matrix metric `g : ℝ³ → M₃(ℝ)` (geometric on its maximal existence
interval `matrixGeodesicInterval hg hpos p u`, and totalized to `p` outside that interval via
`TauCeti.Manifold.maximalGeodesic`). -/
def matrixGeodesic {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ g x i j))
    (hpos : ∀ x : EuclideanSpace ℝ (Fin 3), (g x).PosDef)
    (p u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (WithMetric (TauCeti.Manifold.matrixRiemannianMetric g hg hpos))
    (WithMetric.toWithMetric (TauCeti.Manifold.matrixRiemannianMetric g hg hpos) p)
    ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (WithMetric.toWithMetric (TauCeti.Manifold.matrixRiemannianMetric g hg hpos) p)).symm u)
    t).ofWithMetric

/-- Definitional unfolding of `HyperbolicWave.matrixGeodesic`. -/
theorem matrixGeodesic_def {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ g x i j))
    (hpos : ∀ x : EuclideanSpace ℝ (Fin 3), (g x).PosDef)
    (p u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    matrixGeodesic hg hpos p u t =
      (TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (WithMetric (TauCeti.Manifold.matrixRiemannianMetric g hg hpos))
        (WithMetric.toWithMetric (TauCeti.Manifold.matrixRiemannianMetric g hg hpos) p)
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (WithMetric.toWithMetric (TauCeti.Manifold.matrixRiemannianMetric g hg hpos) p)).symm u)
        t).ofWithMetric := by rfl

/-- Maximal existence interval `I_{p,u} ⊆ ℝ` of the geodesic `γ_{p,u}` in `(ℝ³, g)` starting at
`p` with initial coordinate velocity `u` for a smooth positive-definite matrix metric
`g : ℝ³ → M₃(ℝ)`. -/
def matrixGeodesicInterval {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ g x i j))
    (hpos : ∀ x : EuclideanSpace ℝ (Fin 3), (g x).PosDef)
    (p u : EuclideanSpace ℝ (Fin 3)) : Set ℝ :=
  TauCeti.Manifold.geodesicInterval 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (WithMetric (TauCeti.Manifold.matrixRiemannianMetric g hg hpos))
    (WithMetric.toWithMetric (TauCeti.Manifold.matrixRiemannianMetric g hg hpos) p)
    ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (WithMetric.toWithMetric (TauCeti.Manifold.matrixRiemannianMetric g hg hpos) p)).symm u)

/-- Definitional unfolding of `HyperbolicWave.matrixGeodesicInterval`. -/
theorem matrixGeodesicInterval_def {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ g x i j))
    (hpos : ∀ x : EuclideanSpace ℝ (Fin 3), (g x).PosDef)
    (p u : EuclideanSpace ℝ (Fin 3)) :
    matrixGeodesicInterval hg hpos p u =
      TauCeti.Manifold.geodesicInterval 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (WithMetric (TauCeti.Manifold.matrixRiemannianMetric g hg hpos))
        (WithMetric.toWithMetric (TauCeti.Manifold.matrixRiemannianMetric g hg hpos) p)
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (WithMetric.toWithMetric
            (TauCeti.Manifold.matrixRiemannianMetric g hg hpos) p)).symm u) := by rfl

/-- Punctured forward null-cone cotangent bundle `Λ_{p,g}^*` of `(ℝ³, g)` emanating from `p`:
`{((γ_{p,ω}(t), t), (r g(γ_{p,ω}(t)) γ̇_{p,ω}(t), -r)) | ⟨g(p) ω, ω⟩ = 1, t ∈ I_{p,ω} ∩ (0, ∞),
r ≠ 0}`. -/
def matrixNullConeWaveFront {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ g x i j))
    (hpos : ∀ x : EuclideanSpace ℝ (Fin 3), (g x).PosDef)
    (p : EuclideanSpace ℝ (Fin 3)) : Set (Spacetime 3 × Spacetime 3) :=
  {q | ∃ u : EuclideanSpace ℝ (Fin 3),
    ⟪Matrix.toEuclideanLin (g p) u, u⟫_ℝ = 1 ∧
    ∃ t > 0, t ∈ matrixGeodesicInterval hg hpos p u ∧ ∃ r : ℝ, r ≠ 0 ∧
      q.1 = toLp 2 (matrixGeodesic hg hpos p u t, t) ∧
      q.2 = toLp 2
        (r • Matrix.toEuclideanLin (g (matrixGeodesic hg hpos p u t))
          (deriv (matrixGeodesic hg hpos p u) t), -r)}

/-- Definitional unfolding of `HyperbolicWave.matrixNullConeWaveFront`. -/
theorem matrixNullConeWaveFront_def {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ g x i j))
    (hpos : ∀ x : EuclideanSpace ℝ (Fin 3), (g x).PosDef)
    (p : EuclideanSpace ℝ (Fin 3)) :
    matrixNullConeWaveFront hg hpos p =
      {q | ∃ u : EuclideanSpace ℝ (Fin 3),
        ⟪Matrix.toEuclideanLin (g p) u, u⟫_ℝ = 1 ∧
        ∃ t > 0, t ∈ matrixGeodesicInterval hg hpos p u ∧ ∃ r : ℝ, r ≠ 0 ∧
          q.1 = toLp 2 (matrixGeodesic hg hpos p u t, t) ∧
          q.2 = toLp 2
            (r • Matrix.toEuclideanLin (g (matrixGeodesic hg hpos p u t))
              (deriv (matrixGeodesic hg hpos p u) t), -r)} := by rfl

/-- Membership characterization for `HyperbolicWave.matrixNullConeWaveFront`. -/
@[simp, grind =]
theorem mem_matrixNullConeWaveFront_iff {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {hg : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ g x i j)}
    {hpos : ∀ x : EuclideanSpace ℝ (Fin 3), (g x).PosDef}
    {p : EuclideanSpace ℝ (Fin 3)} {z ζ : Spacetime 3} :
    (z, ζ) ∈ matrixNullConeWaveFront hg hpos p ↔
      ∃ u : EuclideanSpace ℝ (Fin 3),
        ⟪Matrix.toEuclideanLin (g p) u, u⟫_ℝ = 1 ∧
        ∃ t > 0, t ∈ matrixGeodesicInterval hg hpos p u ∧ ∃ r : ℝ, r ≠ 0 ∧
          z = toLp 2 (matrixGeodesic hg hpos p u t, t) ∧
          ζ = toLp 2
            (r • Matrix.toEuclideanLin (g (matrixGeodesic hg hpos p u t))
              (deriv (matrixGeodesic hg hpos p u) t), -r) := Iff.rfl

/-- Whenever `g p = 1`, the unit `g(p)`-norm condition in `matrixNullConeWaveFront` reduces to the
Euclidean unit sphere `u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem mem_matrixNullConeWaveFront_iff_of_eq_one
    {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {hg : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ g x i j)}
    {hpos : ∀ x : EuclideanSpace ℝ (Fin 3), (g x).PosDef}
    {p : EuclideanSpace ℝ (Fin 3)} (hgp : g p = 1) {z ζ : Spacetime 3} :
    (z, ζ) ∈ matrixNullConeWaveFront hg hpos p ↔
      ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ t > 0, t ∈ matrixGeodesicInterval hg hpos p u ∧ ∃ r : ℝ, r ≠ 0 ∧
          z = toLp 2 (matrixGeodesic hg hpos p u t, t) ∧
          ζ = toLp 2
            (r • Matrix.toEuclideanLin (g (matrixGeodesic hg hpos p u t))
              (deriv (matrixGeodesic hg hpos p u) t), -r) := by
  rw [mem_matrixNullConeWaveFront_iff]
  refine exists_congr fun u ↦ and_congr_left fun _ ↦ ?_
  have hlin : Matrix.toEuclideanLin (g p) u = u := by
    rw [hgp]; ext i; simp [Matrix.toEuclideanLin]
  rw [hlin, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg u], fun h ↦ by simp [h]⟩

private def constOneIsometry :
    RiemannianIsometry I3 I3
      (WithMetric (TauCeti.Manifold.matrixRiemannianMetric (n := 3) (m := ∞)
        (fun _ ↦ (1 : M3)) (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one))) E3 where
  toDiffeomorph := WithMetric.diffeomorph _ ∞
  inner_mfderiv' x v w := by
    have h1 : Matrix.toEuclideanLin (1 : M3)
        (NormedSpace.fromTangentSpace x.ofWithMetric
          (mfderiv I3 I3 WithMetric.ofWithMetric x w)) =
        NormedSpace.fromTangentSpace x.ofWithMetric
          (mfderiv I3 I3 WithMetric.ofWithMetric x w) := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [WithMetric.coe_diffeomorph, WithMetric.inner_def,
      TauCeti.Manifold.matrixRiemannianMetric_inner_eq_inner_toEuclideanLin, h1]
    rfl

/-- For the constant Euclidean identity metric `g = 1`, every maximal geodesic exists for all
time (`matrixGeodesicInterval = univ`). -/
theorem matrixGeodesicInterval_const_one (p u : EuclideanSpace ℝ (Fin 3)) :
    matrixGeodesicInterval (g := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one) p u = univ := by
  let gM := TauCeti.Manifold.matrixRiemannianMetric (n := 3) (m := ∞)
    (fun _ ↦ (1 : M3)) (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one)
  have : T2Space (WithMetric gM) := (WithMetric.homeomorph gM).symm.t2Space
  let Φ := constOneIsometry
  let xM : WithMetric gM := WithMetric.toWithMetric gM p
  let vM : TangentSpace I3 xM := (tangentSpaceCastModel I3 xM).symm u
  exact (Φ.geodesicInterval_mfderiv xM vM).symm.trans
    (TauCeti.Manifold.geodesicInterval_model_space (Φ xM) (mfderiv I3 I3 Φ xM vM))

/-- For the constant Euclidean identity metric `g = 1`, `matrixGeodesic` equals the straight line
`t ↦ p + t • u`. -/
theorem matrixGeodesic_const_one (p u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    matrixGeodesic (g := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one) p u t = p + t • u := by
  let gM := TauCeti.Manifold.matrixRiemannianMetric (n := 3) (m := ∞)
    (fun _ ↦ (1 : M3)) (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one)
  have : T2Space (WithMetric gM) := (WithMetric.homeomorph gM).symm.t2Space
  let Φ := constOneIsometry
  let xM : WithMetric gM := WithMetric.toWithMetric gM p
  let vM : TangentSpace I3 xM := (tangentSpaceCastModel I3 xM).symm u
  have hΦp : Φ xM = p := by
    change WithMetric.diffeomorph gM ∞ xM = p
    simp [xM]
  have hΦv : mfderiv I3 I3 Φ xM vM = u := by
    change mfderiv I3 I3 (WithMetric.diffeomorph gM ∞) xM vM = u
    rw [WithMetric.coe_diffeomorph, WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  have hiso := (TauCeti.Manifold.maximalGeodesic_model_space
      (Φ xM) (mfderiv I3 I3 Φ xM vM) t).symm.trans
    (Φ.maximalGeodesic_mfderiv xM vM t)
  rw [hΦv, hΦp] at hiso
  have hcoe : Φ (TauCeti.Manifold.maximalGeodesic I3 (WithMetric gM) xM vM t) =
      matrixGeodesic (g := fun _ ↦ (1 : M3))
        (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one) p u t := by
    change WithMetric.diffeomorph gM ∞ _ = _
    rw [WithMetric.coe_diffeomorph]
    rfl
  exact hcoe.symm.trans hiso.symm

/-- For the constant Euclidean identity metric `g = 1`, `matrixNullConeWaveFront` coincides with
`euclNullConeWaveFront`. -/
theorem matrixNullConeWaveFront_const_one (p : EuclideanSpace ℝ (Fin 3)) :
    matrixNullConeWaveFront (g := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one) p =
      euclNullConeWaveFront p := by
  ext ⟨z, ζ⟩
  rw [mem_matrixNullConeWaveFront_iff_of_eq_one (g := fun _ ↦ (1 : M3)) rfl,
    mem_euclNullConeWaveFront_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ exists_congr fun t ↦
    and_congr_right fun _ ↦ ?_
  simp only [matrixGeodesicInterval_const_one, mem_univ, true_and]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  have hgeo : matrixGeodesic (g := fun _ ↦ (1 : M3))
      (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one) p u = fun s ↦ p + s • u :=
    funext (matrixGeodesic_const_one p u)
  have hder : deriv (fun s : ℝ ↦ p + s • u) t = u := by
    simpa using (((hasDerivAt_id t).smul_const u).const_add p).deriv
  have hlin : Matrix.toEuclideanLin (1 : M3) u = u := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [hgeo, hder, hlin]

end MatrixNullCone

/-! ### 2. Early-time exterior agreement, Euclidean forward verification, and window sharpness -/

section EuclideanAndSharpness

/-- Early-time exterior PDE agreement: for any `R : ℝ` and `p : ℝ³`, whenever `A x = 1` and
`b x = 0` outside `ball 0 R`, `acousticWaveOpDist hA hb (c := 0) contDiff_const
(euclPointSourceDist p) - 4π • pointSourceImpulse p` vanishes distributionally on
`{z : Spacetime 3 | z.snd < ‖p‖ - R}` (so for `p ∉ closedBall 0 R`, `euclPointSourceDist p` solves
`ℒ_{A,b} U = 4π H(t) δ(x - p)` before waves from `p` reach `ball 0 R`). -/
theorem isVanishingOn_acousticWaveOpDist_euclPointSourceDist_sub
    {A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ b x i))
    {R : ℝ} (hA_out : ∀ x, x ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) R → A x = 1)
    (hb_out : ∀ x, x ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) R → b x = 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    IsVanishingOn
      (acousticWaveOpDist hA hb (c := fun _ ↦ (0 : ℝ)) contDiff_const (euclPointSourceDist p) -
        ((4 * Real.pi : ℝ) : ℂ) • pointSourceImpulse p)
      {z : Spacetime 3 | z.snd < ‖p‖ - R} := by
  rw [← acousticWaveOpDist_euclPointSourceDist p]
  intro φ hφ
  have hunot : ∀ ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ),
      tsupport ψ ⊆ {z : Spacetime 3 | z.snd < ‖z.fst - p‖} → (euclPointSourceDist p) ψ = 0 :=
    fun ψ hψ ↦ Distribution.isVanishingOn_compl_dsupport (euclPointSourceDist p) ψ
      (hψ.trans fun z hz hsupp ↦ by
        rw [dsupport_euclPointSourceDist] at hsupp
        linarith [mem_ofPred_eq.mp hz, mem_ofPred_eq.mp hsupp])
  have hopen : IsOpen {q : Spacetime 3 | q.snd < ‖p‖ - R ∧ ‖q.fst - p‖ < ‖p‖ - R} :=
    (isOpen_lt (WithLp.sndL 2 ℝ E3 ℝ).continuous continuous_const).inter
      (isOpen_lt (((WithLp.fstL 2 ℝ E3 ℝ).continuous.sub continuous_const).norm) continuous_const)
  have hsub_smul : ∀ {f : Spacetime 3 → ℝ} (hf : ContDiff ℝ ∞ f)
      (χ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)),
      tsupport (TestFunction.smulLeftCLM (F := ℝ) hf χ) ⊆ tsupport χ := fun hf χ ↦
    closure_mono fun z hz ↦ by
      intro h0
      exact hz (by simp [TestFunction.smulLeftCLM_apply, h0])
  have htermA : ∀ i j : Fin 3,
      (Distribution.smulLeftCLM ((hA i j).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff)
        (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial j} (euclPointSourceDist p)))) φ =
      (Distribution.smulLeftCLM
        ((contDiff_const (c := (1 : M3) i j)).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff)
        (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial j} (euclPointSourceDist p)))) φ :=
    fun i j ↦ by
      let φ₁ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) :=
        TestFunction.smulLeftCLM (F := ℝ) ((hA i j).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff) φ
      let φ₂ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) :=
        TestFunction.smulLeftCLM (F := ℝ)
          ((contDiff_const (c := (1 : M3) i j)).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff) φ
      let χ₁ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) := ∂_{spacetimeBasisSpatial i} φ₁
      let χ₂ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) := ∂_{spacetimeBasisSpatial i} φ₂
      let ψ₁ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) := ∂_{spacetimeBasisSpatial j} χ₁
      let ψ₂ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) := ∂_{spacetimeBasisSpatial j} χ₂
      simp only [Distribution.smulLeftCLM_apply, lineDerivOp_apply_apply, map_neg, neg_neg]
      refine sub_eq_zero.mp ?_
      rw [← map_sub]
      refine hunot (ψ₁ - ψ₂) fun z hz ↦ ?_
      by_contra hge
      have hlt_t : ‖z.fst - p‖ ≤ z.snd := not_lt.mp hge
      have hsub_φ : tsupport (ψ₁ - ψ₂) ⊆ tsupport φ :=
        (tsupport_sub _ _).trans (Set.union_subset
          ((TestFunction.tsupport_lineDerivOp_subset _ _).trans
            ((TestFunction.tsupport_lineDerivOp_subset _ _).trans (hsub_smul _ φ)))
          ((TestFunction.tsupport_lineDerivOp_subset _ _).trans
            ((TestFunction.tsupport_lineDerivOp_subset _ _).trans (hsub_smul _ φ))))
      have hzt : z.snd < ‖p‖ - R := hφ (hsub_φ hz)
      have hev : (⇑φ₁ : Spacetime 3 → ℝ) =ᶠ[𝓝 z] ⇑φ₂ := by
        filter_upwards [hopen.mem_nhds ⟨hzt, hlt_t.trans_lt hzt⟩] with q hq
        have hq_out : q.fst ∉ ball (0 : E3) R := by
          rw [mem_ball_zero_iff, not_lt]
          have htri : ‖p‖ - ‖q.fst‖ ≤ ‖q.fst - p‖ := by
            simpa [norm_sub_rev] using norm_sub_norm_le p q.fst
          linarith [hq.2]
        simp [φ₁, φ₂, TestFunction.smulLeftCLM_apply, hA_out q.fst hq_out]
      have hd1 : (⇑χ₁ : Spacetime 3 → ℝ) =ᶠ[𝓝 z] ⇑χ₂ := by
        filter_upwards [hev.eventually_nhds] with q hq
        rw [show χ₁ = ∂_{spacetimeBasisSpatial i} φ₁ from rfl,
          show χ₂ = ∂_{spacetimeBasisSpatial i} φ₂ from rfl,
          TestFunction.lineDerivOp_apply_eq_fderiv, TestFunction.lineDerivOp_apply_eq_fderiv,
          Filter.EventuallyEq.fderiv_eq hq]
      have hd2 : (⇑(ψ₁ - ψ₂) : Spacetime 3 → ℝ) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hd1.eventually_nhds] with q hq
        have hqj : ψ₁ q = ψ₂ q := by
          rw [show ψ₁ = ∂_{spacetimeBasisSpatial j} χ₁ from rfl,
            show ψ₂ = ∂_{spacetimeBasisSpatial j} χ₂ from rfl,
            TestFunction.lineDerivOp_apply_eq_fderiv, TestFunction.lineDerivOp_apply_eq_fderiv,
            Filter.EventuallyEq.fderiv_eq hq]
        simp [hqj]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hd2) hz
  have htermB : ∀ i : Fin 3,
      (Distribution.smulLeftCLM ((hb i).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff)
        (∂_{spacetimeBasisSpatial i} (euclPointSourceDist p))) φ =
      (Distribution.smulLeftCLM
        ((contDiff_const (c := (0 : E3) i)).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff)
        (∂_{spacetimeBasisSpatial i} (euclPointSourceDist p))) φ := fun i ↦ by
    let φ₁ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) :=
      TestFunction.smulLeftCLM (F := ℝ) ((hb i).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff) φ
    let φ₂ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) :=
      TestFunction.smulLeftCLM (F := ℝ)
        ((contDiff_const (c := (0 : E3) i)).comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff) φ
    let ψ₁ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) := ∂_{spacetimeBasisSpatial i} φ₁
    let ψ₂ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) := ∂_{spacetimeBasisSpatial i} φ₂
    simp only [Distribution.smulLeftCLM_apply, lineDerivOp_apply_apply, map_neg]
    refine congrArg Neg.neg (sub_eq_zero.mp ?_)
    rw [← map_sub]
    refine hunot (ψ₁ - ψ₂) fun z hz ↦ ?_
    by_contra hge
    have hlt_t : ‖z.fst - p‖ ≤ z.snd := not_lt.mp hge
    have hsub_φ : tsupport (ψ₁ - ψ₂) ⊆ tsupport φ :=
      (tsupport_sub _ _).trans (Set.union_subset
        ((TestFunction.tsupport_lineDerivOp_subset _ _).trans (hsub_smul _ φ))
        ((TestFunction.tsupport_lineDerivOp_subset _ _).trans (hsub_smul _ φ)))
    have hzt : z.snd < ‖p‖ - R := hφ (hsub_φ hz)
    have hev : (⇑φ₁ : Spacetime 3 → ℝ) =ᶠ[𝓝 z] ⇑φ₂ := by
      filter_upwards [hopen.mem_nhds ⟨hzt, hlt_t.trans_lt hzt⟩] with q hq
      have hq_out : q.fst ∉ ball (0 : E3) R := by
        rw [mem_ball_zero_iff, not_lt]
        have htri : ‖p‖ - ‖q.fst‖ ≤ ‖q.fst - p‖ := by
          simpa [norm_sub_rev] using norm_sub_norm_le p q.fst
        linarith [hq.2]
      simp [φ₁, φ₂, TestFunction.smulLeftCLM_apply, hb_out q.fst hq_out]
    have hd1 : (⇑(ψ₁ - ψ₂) : Spacetime 3 → ℝ) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hev.eventually_nhds] with q hq
      have hqi : ψ₁ q = ψ₂ q := by
        rw [show ψ₁ = ∂_{spacetimeBasisSpatial i} φ₁ from rfl,
          show ψ₂ = ∂_{spacetimeBasisSpatial i} φ₂ from rfl,
          TestFunction.lineDerivOp_apply_eq_fderiv, TestFunction.lineDerivOp_apply_eq_fderiv,
          Filter.EventuallyEq.fderiv_eq hq]
      simp [hqi]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hd1) hz
  simp only [sub_apply, sub_eq_zero, acousticWaveOpDist_apply]
  simp_rw [htermA, htermB]

/-- Unconditional verification of the Euclidean forward-propagation properties (retarded IVP,
causal support, local `L²` regularity, and exact null-cone wavefront set) for the Euclidean
fundamental solution `euclPointSourceDist p`. -/
theorem euclPointSourceDist_forward_properties (p : EuclideanSpace ℝ (Fin 3)) :
    let gM := TauCeti.Manifold.matrixRiemannianMetric (n := 3) (m := ∞)
      (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one)
    IsPointSourceIVPSolution
      (A := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) (b := fun _ ↦ 0)
      (fun _ _ ↦ contDiff_const) (fun _ ↦ contDiff_const) p (euclPointSourceDist p) ∧
    dsupport (euclPointSourceDist p) ⊆
      {z : Spacetime 3 |
        dist (WithMetric.toWithMetric gM p) (WithMetric.toWithMetric gM z.fst) ≤ z.snd} ∧
    (∃ f : Spacetime 3 → ℝ,
      (∀ K : Set (Spacetime 3), IsCompact K → MemLp f 2 (volume.restrict K)) ∧
      euclPointSourceDist p =
        Distribution.ofFun (⊤ : Opens (Spacetime 3)) (fun z ↦ (f z : ℂ)) volume ⊤) ∧
    (euclPointSourceDist p).waveFrontSet =
      matrixNullConeWaveFront (g := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one) p ∪ sourceAxisWaveFront p := by
  intro gM
  refine ⟨isPointSourceIVPSolution_euclPointSourceDist p, ?_,
    ⟨euclPointSourceFun p, fun K hK ↦
      Complex.reCLM.comp_memLp' (memLp_two_euclPointSourceFun_of_isCompact p hK), rfl⟩, ?_⟩
  · rw [dsupport_euclPointSourceDist]
    intro z hz
    rw [mem_ofPred_eq,
      (TauCeti.Manifold.dist_matrixRiemannianMetric_const_one_fin_three p z.fst).1, norm_sub_rev]
    exact hz
  · rw [matrixNullConeWaveFront_const_one, waveFrontSet_euclPointSourceDist]

/-- **Kirchhoff Counterexample for Subcritical Lateral Observation Windows**: on the unit ball
`closedBall 0 1 ⊆ ℝ³` (whose maximal Euclidean distance to `sphere 0 1` is `d = 1`), for the
subcritical time interval `(-1/2, 1/2)` of duration `1 < 2 d = 2`, there exists a smooth classical
wave `w : Spacetime 3 → ℝ` solving `(∂_t² - Δ_x) w = 0` everywhere on `Spacetime 3`, vanishing
on `{z | 1 ≤ ‖z.fst‖ ∧ z.snd ∈ Ioo (-1/2) (1/2)}`, yet satisfying `w 0 = 1 ≠ 0` at `t = 0`. -/
theorem exists_kirchhoff_counterexample_short_window :
    ∃ w : Spacetime 3 → ℝ,
      ContDiff ℝ ∞ w ∧
      (∀ z : Spacetime 3,
        acousticWaveOpClassical (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 w z = 0) ∧
      (∀ z : Spacetime 3, 1 ≤ ‖z.fst‖ → z.snd ∈ Ioo (-((1 : ℝ) / 2)) (1 / 2) → w z = 0) ∧
      w 0 = 1 := by
  let bf : ContDiffBump (0 : E3) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let f : E3 → ℝ := bf
  have hf : ContDiff ℝ ∞ f := bf.contDiff
  have hsupp_f : Function.support f ⊆ closedBall (0 : E3) (1 / 4) := by
    rw [bf.support_eq]
    exact ball_subset_closedBall
  have hf_zero : f 0 = 1 := bf.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  let w : Spacetime 3 → ℝ := fun z ↦ kirchhoffWaveOp f 0 0 z.snd z.fst
  have hw_smooth : ContDiff ℝ ∞ w := by
    have hk : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E3 ↦ kirchhoffWaveOp f 0 0 p.1 p.2) :=
      contDiff_kirchhoffWaveOp (k := (⊤ : ℕ∞)) (by simpa using hf) contDiff_const 0
    exact ((contDiff_infty.mp hk) |> contDiff_infty.mpr).comp
      ((WithLp.sndL 2 ℝ E3 ℝ).contDiff.prodMk (WithLp.fstL 2 ℝ E3 ℝ).contDiff)
  refine ⟨w, hw_smooth, fun z ↦ ?_, fun z hxz htz ↦ ?_, ?_⟩
  · rw [acousticWaveOpClassical_apply, PDE.nonDivergenceOp_one_zero_zero_eq_laplacian]
    have hdim : Module.finrank ℝ E3 = 3 := by simp
    exact kirchhoffWaveOp_waveEq hdim (hf.of_le (by simp)) (g := 0) contDiff_const 0 z.snd z.fst
  · refine kirchhoffWaveOp_eq_zero_of_abs_sub_lt (hf.of_le (by simp)) hsupp_f
      (by simp) (x := z.fst) (τ₀ := 0) (τ := z.snd) ?_
    rw [sub_zero, sub_zero]
    have habs : |z.snd| < 1 / 2 := abs_lt.mpr htz
    linarith
  · change kirchhoffWaveOp f 0 0 0 0 = 1
    rw [kirchhoffWaveOp_self (hf.of_le (by simp)) 0 0 0, hf_zero]

end EuclideanAndSharpness

end HyperbolicWave

end
