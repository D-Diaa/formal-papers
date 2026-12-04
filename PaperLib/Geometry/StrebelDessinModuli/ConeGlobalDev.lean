module

public import PaperLib.Geometry.StrebelDessinModuli.ConeSlitGeometry

/-!
# Global Slit-Plane Developing Atlas for `(3π, 3π, 3π, 3π)` Cone Metrics

This module constructs `SlitDevAtlas g`, a global slit-plane developing-map atlas for any
`(3π, 3π, 3π, 3π)` cone spherical metric `g` with `∞ ∉ g.1.divisor.support`, proving the
monodromy product relation `R 0 * R 1 * R 2 * R 3 = ± 1` and its `SU(2)` conjugation
`SlitDevAtlas.conj`.
-/

public noncomputable section

open Complex Filter Function Matrix Metric OnePoint Set Topology
open scoped Manifold MatrixGroups

namespace TauCeti.RiemannSurface

/-! ### Global Slit-Plane Developing Atlas (`SlitDevAtlas`) -/

/-- A global slit-plane developing-map atlas for a `(3π, 3π, 3π, 3π)` cone spherical metric `g`
with `∞ ∉ g.1.divisor.support`. -/
structure SlitDevAtlas (g : FourThreePiConeMetric) where
  /-- Basepoint in the slit plane away from all four cone rays. -/
  z₀ : ℂ
  /-- The four finite cone points of `g`. -/
  s : Fin 4 → ℂ
  /-- Strictly increasing ray angles in `(-π, 0)`. -/
  θ : Fin 4 → ℝ
  /-- Unit direction vectors `exp (i θ_i)` of the four slit rays. -/
  u : Fin 4 → ℂ
  /-- Half-width of the pairwise disjoint tubular half-strips around the rays. -/
  ε : ℝ
  /-- Radius of the inverted chart disk around `∞`. -/
  δInf : ℝ
  /-- Outer radius beyond which `z⁻¹ ∈ ball 0 δInf`. -/
  rBig : ℝ
  /-- Distance along each ray beyond which the half-strip lies inside `rBig < ‖z - z₀‖`. -/
  tFar : ℝ
  /-- Developing map on the star-shaped slit plane `slitPlaneOf s u`. -/
  f : ℂ → OnePoint ℂ
  /-- Analytic continuation of `f` across the `i`-th slit ray on `coneHalfStrip`. -/
  H : Fin 4 → ℂ → OnePoint ℂ
  /-- Logarithmic local developing map around the `i`-th cone point `s i`. -/
  fLoc : Fin 4 → ℂ → OnePoint ℂ
  /-- `SU(2)` monodromy matrix around the `i`-th cone point. -/
  R : Fin 4 → GL (Fin 2) ℂ
  /-- `SU(2)` diagonalizing matrix conjugating `R i` to `diag(±i, ∓i)`. -/
  U : Fin 4 → GL (Fin 2) ℂ
  /-- Local radius around `s i` on which the `3/2`-power expansion `K i` converges. -/
  r₂ : Fin 4 → ℝ
  /-- Nonvanishing holomorphic factor in the local `(z - s i)^{3/2}` expansion. -/
  K : Fin 4 → ℂ → ℂ
  /-- Smooth positive inverted-chart metric density near `∞`. -/
  ρInf : ℂ → ℝ
  /-- Local developing map in the inverted chart near `∞`. -/
  gInf : ℂ → OnePoint ℂ
  /-- `SU(2)` transition matrices matching `f` and `gInf` on the four far sectors. -/
  aInf : Fin 4 → GL (Fin 2) ℂ
  s_inj : Function.Injective s
  support_eq : ∀ z : ℂ, (z : OnePoint ℂ) ∈ g.1.divisor.support ↔ ∃ i, z = s i
  infty_notMem : (∞ : OnePoint ℂ) ∉ g.1.divisor.support
  θ_mem : ∀ i, -Real.pi < θ i ∧ θ i < 0
  θ_strictMono : StrictMono θ
  u_eq : ∀ i, u i = Complex.exp ((θ i : ℂ) * I)
  s_sub_z₀ : ∀ i, s i - z₀ = (‖s i - z₀‖ : ℂ) * u i
  s_dist_pos : ∀ i, 0 < ‖s i - z₀‖
  ε_pos : 0 < ε
  rays_sep : ∀ i j, i ≠ j → ∀ z₁ ∈ coneRay (s i) (u i), ∀ z₂ ∈ coneRay (s j) (u j),
    3 * ε ≤ ‖z₁ - z₂‖
  ball_avoid : ∀ i, ∀ z ∈ ball (s i) ε, z ≠ s i → (z : OnePoint ℂ) ∉ g.1.divisor.support
  halfStrip_avoid : ∀ i, ∀ z ∈ coneHalfStrip (s i) (u i) ε, (z : OnePoint ℂ) ∉ g.1.divisor.support
  halfStripPos_sub_slit : ∀ i, coneHalfStripPos (s i) (u i) ε ⊆ slitPlaneOf s u
  halfStripNeg_sub_slit : ∀ i, coneHalfStripNeg (s i) (u i) ε ⊆ slitPlaneOf s u
  slit_avoid : ∀ z ∈ slitPlaneOf s u, (z : OnePoint ℂ) ∉ g.1.divisor.support
  f_dev : IsSphericalDevMap g.1.density f (slitPlaneOf s u)
  H_dev : ∀ i, IsSphericalDevMap g.1.density (H i) (coneHalfStrip (s i) (u i) ε)
  H_eq_f_pos : ∀ i, ∀ z ∈ coneHalfStripPos (s i) (u i) ε, H i z = f z
  f_eq_R_H_neg : ∀ i, ∀ z ∈ coneHalfStripNeg (s i) (u i) ε, f z = R i • H i z
  F_loc_dev : ∀ i, IsSphericalDevMap
    (fun w ↦ g.1.density (s i + Complex.exp w) * ‖Complex.exp w‖ ^ 2)
    (fLoc i) {w : ℂ | w.re < Real.log ε}
  F_loc_eq_f : ∀ i, ∀ w : ℂ, w.re < Real.log ε → θ i < w.im → w.im < θ i + 2 * Real.pi →
    fLoc i w = f (s i + Complex.exp w)
  F_loc_eq_H : ∀ i, ∀ w : ℂ, w.re < Real.log ε → |w.im - θ i| < Real.pi / 4 →
    fLoc i w = H i (s i + Complex.exp w)
  R_traceZero : ∀ i, IsTraceZeroSU2 (R i)
  R_sq : ∀ i, ((R i : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = -1
  F_loc_mono : ∀ i, ∀ w : ℂ, w.re < Real.log ε → fLoc i (w + 2 * Real.pi * I) = R i • fLoc i w
  U_su2 : ∀ i, IsSU2 (U i)
  U_diag : ∀ i, (U i * R i * (U i)⁻¹) 0 1 = 0 ∧ (U i * R i * (U i)⁻¹) 1 0 = 0 ∧
    (((U i * R i * (U i)⁻¹) 0 0 = I ∧ (U i * R i * (U i)⁻¹) 1 1 = -I) ∨
     ((U i * R i * (U i)⁻¹) 0 0 = -I ∧ (U i * R i * (U i)⁻¹) 1 1 = I))
  r₂_pos : ∀ i, 0 < r₂ i
  r₂_le : ∀ i, r₂ i ≤ ε
  K_diff : ∀ i, DifferentiableOn ℂ (K i) (ball (s i) (r₂ i))
  K_ne : ∀ i, K i (s i) ≠ 0
  U_F_loc_eq : ∀ i, ∀ w : ℂ, w.re < Real.log (r₂ i) →
    U i • fLoc i w =
      ((Complex.exp ((3 / 2 : ℂ) * w) * K i (s i + Complex.exp w) : ℂ) : OnePoint ℂ)
  δ_inf_pos : 0 < δInf
  R_big_pos : 0 < rBig
  T_far_pos : 0 < tFar
  ρ_inf_pos : ∀ w ∈ ball (0 : ℂ) δInf, 0 < ρInf w
  ρ_inf_eq : ∀ w ∈ ball (0 : ℂ) δInf, w ≠ 0 →
    ((w⁻¹ : ℂ) : OnePoint ℂ) ∉ g.1.divisor.support ∧ ρInf w = ‖w‖ ^ (-4 : ℝ) * g.1.density w⁻¹
  G_inf_dev : IsSphericalDevMap ρInf gInf (ball (0 : ℂ) δInf)
  inv_mem_ball_inf : ∀ z : ℂ, rBig < ‖z - z₀‖ → z ≠ 0 ∧ z⁻¹ ∈ ball (0 : ℂ) δInf
  far_strip_inv : ∀ i, ∀ z : ℂ, tFar < ((z - s i) * star (u i)).re →
    |((z - s i) * star (u i)).im| < ε → rBig < ‖z - z₀‖
  ray_far_in_strip : ∀ i, ∀ z ∈ coneRay (s i) (u i), tFar + ‖s i - z₀‖ < ‖z - z₀‖ →
    tFar < ((z - s i) * star (u i)).re ∧ |((z - s i) * star (u i)).im| < ε
  A_inf_su2 : ∀ k, IsSU2 (aInf k)
  f_eq_A_inf : ∀ k, ∀ w : ℂ, Real.log rBig < w.re → sectorLo θ k < w.im → w.im < sectorHi θ k →
    f (z₀ + Complex.exp w) = aInf k • gInf (z₀ + Complex.exp w)⁻¹
  H_eq_A_inf : ∀ i, ∀ z : ℂ, tFar < ((z - s i) * star (u i)).re →
    |((z - s i) * star (u i)).im| < ε → H i z = aInf i • gInf z⁻¹
  A_inf_step : ∀ i : Fin 4,
    (((aInf (i - 1))⁻¹ * R i * aInf i : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
    (((aInf (i - 1))⁻¹ * R i * aInf i : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = -1
  R_prod : ((R 0 * R 1 * R 2 * R 3 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
    ((R 0 * R 1 * R 2 * R 3 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = -1

/-- Post-composition of a `SlitDevAtlas` by `W ∈ SU(2)`, simultaneously renormalizing `gInf` so
that the conjugated `aInf' 0 = 1`. -/
@[expose] def SlitDevAtlas.conj {g : FourThreePiConeMetric} (A : SlitDevAtlas g)
    (W : GL (Fin 2) ℂ) (hW : IsSU2 W) : SlitDevAtlas g where
  z₀ := A.z₀
  s := A.s
  θ := A.θ
  u := A.u
  ε := A.ε
  δInf := A.δInf
  rBig := A.rBig
  tFar := A.tFar
  f := fun z ↦ W • A.f z
  H := fun i z ↦ W • A.H i z
  fLoc := fun i w ↦ W • A.fLoc i w
  R := fun i ↦ W * A.R i * W⁻¹
  U := fun i ↦ A.U i * W⁻¹
  r₂ := A.r₂
  K := A.K
  ρInf := A.ρInf
  gInf := fun w ↦ (W * A.aInf 0) • A.gInf w
  aInf := fun k ↦ W * A.aInf k * (A.aInf 0)⁻¹ * W⁻¹
  s_inj := A.s_inj
  support_eq := A.support_eq
  infty_notMem := A.infty_notMem
  θ_mem := A.θ_mem
  θ_strictMono := A.θ_strictMono
  u_eq := A.u_eq
  s_sub_z₀ := A.s_sub_z₀
  s_dist_pos := A.s_dist_pos
  ε_pos := A.ε_pos
  rays_sep := A.rays_sep
  ball_avoid := A.ball_avoid
  halfStrip_avoid := A.halfStrip_avoid
  halfStripPos_sub_slit := A.halfStripPos_sub_slit
  halfStripNeg_sub_slit := A.halfStripNeg_sub_slit
  slit_avoid := A.slit_avoid
  f_dev := A.f_dev.smul_su2 (isOpen_slitPlaneOf A.s A.u) hW
  H_dev := fun i ↦ (A.H_dev i).smul_su2 (isOpen_coneHalfStrip (A.s i) (A.u i) A.ε) hW
  H_eq_f_pos := fun i z hz ↦ by rw [A.H_eq_f_pos i z hz]
  f_eq_R_H_neg := fun i z hz ↦ by
    rw [A.f_eq_R_H_neg i z hz]
    simp only [mul_smul, inv_smul_smul]
  F_loc_dev := fun i ↦
    (A.F_loc_dev i).smul_su2 (isOpen_lt Complex.continuous_re continuous_const) hW
  F_loc_eq_f := fun i w h1 h2 h3 ↦ by rw [A.F_loc_eq_f i w h1 h2 h3]
  F_loc_eq_H := fun i w h1 h2 ↦ by rw [A.F_loc_eq_H i w h1 h2]
  R_traceZero := fun i ↦ by
    refine ⟨isSU2_mul (isSU2_mul hW (A.R_traceZero i).1) (isSU2_inv hW), ?_⟩
    have htr : Matrix.trace ((W * A.R i * W⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.trace ((A.R i : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [Units.val_mul]
      rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
    have h0 : Matrix.trace ((A.R i : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using (A.R_traceZero i).2
    rw [h0] at htr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  R_sq := fun i ↦ by
    have hsq := A.R_sq i
    rw [sq] at hsq ⊢
    have hgroup : (W * A.R i * W⁻¹) * (W * A.R i * W⁻¹) = W * (A.R i * A.R i) * W⁻¹ := by group
    have hval := congrArg (fun M : GL (Fin 2) ℂ ↦ (M : Matrix (Fin 2) (Fin 2) ℂ)) hgroup
    simp only [Units.val_mul] at hval ⊢
    rw [hval, hsq, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Units.mul_inv]
  F_loc_mono := fun i w hw ↦ by
    rw [A.F_loc_mono i w hw]
    simp only [mul_smul, inv_smul_smul]
  U_su2 := fun i ↦ isSU2_mul (A.U_su2 i) (isSU2_inv hW)
  U_diag := fun i ↦ by
    have heq : (A.U i * W⁻¹) * (W * A.R i * W⁻¹) * (A.U i * W⁻¹)⁻¹ = A.U i * A.R i * (A.U i)⁻¹ := by
      group
    rw [heq]; exact A.U_diag i
  r₂_pos := A.r₂_pos
  r₂_le := A.r₂_le
  K_diff := A.K_diff
  K_ne := A.K_ne
  U_F_loc_eq := fun i w hw ↦ by
    rw [← A.U_F_loc_eq i w hw]
    simp only [mul_smul, inv_smul_smul]
  δ_inf_pos := A.δ_inf_pos
  R_big_pos := A.R_big_pos
  T_far_pos := A.T_far_pos
  ρ_inf_pos := A.ρ_inf_pos
  ρ_inf_eq := A.ρ_inf_eq
  G_inf_dev := A.G_inf_dev.smul_su2 isOpen_ball (isSU2_mul hW (A.A_inf_su2 0))
  inv_mem_ball_inf := A.inv_mem_ball_inf
  far_strip_inv := A.far_strip_inv
  ray_far_in_strip := A.ray_far_in_strip
  A_inf_su2 := fun k ↦
    isSU2_mul (isSU2_mul (isSU2_mul hW (A.A_inf_su2 k)) (isSU2_inv (A.A_inf_su2 0))) (isSU2_inv hW)
  f_eq_A_inf := fun k w h1 h2 h3 ↦ by
    rw [A.f_eq_A_inf k w h1 h2 h3]
    simp only [mul_smul, inv_smul_smul]
  H_eq_A_inf := fun i z h1 h2 ↦ by
    rw [A.H_eq_A_inf i z h1 h2]
    simp only [mul_smul, inv_smul_smul]
  A_inf_step := fun i ↦ by
    let P : GL (Fin 2) ℂ := W * A.aInf 0
    have hconj : (W * A.aInf (i - 1) * (A.aInf 0)⁻¹ * W⁻¹)⁻¹ * (W * A.R i * W⁻¹) *
        (W * A.aInf i * (A.aInf 0)⁻¹ * W⁻¹) =
        P * ((A.aInf (i - 1))⁻¹ * A.R i * A.aInf i) * P⁻¹ := by
      simp only [P]; group
    rw [hconj]
    rcases A.A_inf_step i with h | h
    · left
      simp only [Units.val_mul, h, Matrix.mul_one, Units.mul_inv]
    · right
      simp only [Units.val_mul, h, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Units.mul_inv]
  R_prod := by
    have hconj : (W * A.R 0 * W⁻¹) * (W * A.R 1 * W⁻¹) * (W * A.R 2 * W⁻¹) * (W * A.R 3 * W⁻¹) =
        W * (A.R 0 * A.R 1 * A.R 2 * A.R 3) * W⁻¹ := by group
    rw [hconj]
    rcases A.R_prod with h | h
    · left
      simp only [Units.val_mul, h, Matrix.mul_one, Units.mul_inv]
    · right
      simp only [Units.val_mul, h, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Units.mul_inv]

@[simp] lemma SlitDevAtlas.conj_s {g : FourThreePiConeMetric} (A : SlitDevAtlas g)
    (W : GL (Fin 2) ℂ) (hW : IsSU2 W) : (A.conj W hW).s = A.s := rfl

@[simp] lemma SlitDevAtlas.conj_u {g : FourThreePiConeMetric} (A : SlitDevAtlas g)
    (W : GL (Fin 2) ℂ) (hW : IsSU2 W) : (A.conj W hW).u = A.u := rfl

@[simp] lemma SlitDevAtlas.conj_ε {g : FourThreePiConeMetric} (A : SlitDevAtlas g)
    (W : GL (Fin 2) ℂ) (hW : IsSU2 W) : (A.conj W hW).ε = A.ε := rfl

@[simp] lemma SlitDevAtlas.conj_f {g : FourThreePiConeMetric} (A : SlitDevAtlas g)
    (W : GL (Fin 2) ℂ) (hW : IsSU2 W) (z : ℂ) : (A.conj W hW).f z = W • A.f z := rfl

@[simp] lemma SlitDevAtlas.conj_H {g : FourThreePiConeMetric} (A : SlitDevAtlas g)
    (W : GL (Fin 2) ℂ) (hW : IsSU2 W) (i : Fin 4) (z : ℂ) :
    (A.conj W hW).H i z = W • A.H i z := rfl

@[simp] lemma SlitDevAtlas.conj_R {g : FourThreePiConeMetric} (A : SlitDevAtlas g)
    (W : GL (Fin 2) ℂ) (hW : IsSU2 W) (i : Fin 4) :
    (A.conj W hW).R i = W * A.R i * W⁻¹ := rfl

@[simp] lemma SlitDevAtlas.conj_G_inf {g : FourThreePiConeMetric} (A : SlitDevAtlas g)
    (W : GL (Fin 2) ℂ) (hW : IsSU2 W) (w : ℂ) :
    (A.conj W hW).gInf w = (W * A.aInf 0) • A.gInf w := rfl

@[simp] lemma SlitDevAtlas.conj_A_inf_zero {g : FourThreePiConeMetric} (A : SlitDevAtlas g)
    (W : GL (Fin 2) ℂ) (hW : IsSU2 W) :
    (A.conj W hW).aInf 0 = 1 := by
  simp [SlitDevAtlas.conj]

/-- When `A.aInf 0 = 1` and every `A.R i` is diagonal or anti-diagonal, every `A.aInf k` is
also diagonal or anti-diagonal. -/
lemma SlitDevAtlas.isDiagOrAntiDiag_A_inf {g : FourThreePiConeMetric} (A : SlitDevAtlas g)
    (h0 : A.aInf 0 = 1) (hR : ∀ i, IsDiagOrAntiDiagSU2 (A.R i)) :
    ∀ k : Fin 4, IsDiagOrAntiDiagSU2 (A.aInf k) := by
  have hstep (i : Fin 4) (hi : IsDiagOrAntiDiagSU2 (A.aInf i)) :
      IsDiagOrAntiDiagSU2 (A.aInf (i - 1)) := by
    apply isDiagOrAntiDiagSU2_of_mat_eq_pm (A.A_inf_su2 (i - 1))
      (isDiagOrAntiDiagSU2_mul (hR i) hi)
    rcases A.A_inf_step i with h | h
    · left
      have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
        (A.aInf (i - 1) : Matrix (Fin 2) (Fin 2) ℂ) * M) h
      simp only [Units.val_mul, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv,
        Matrix.one_mul] at hmul
      exact hmul.symm
    · right
      have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
        (A.aInf (i - 1) : Matrix (Fin 2) (Fin 2) ℂ) * M) h
      simp only [Units.val_mul, Matrix.mul_neg, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv,
        Matrix.one_mul] at hmul
      rw [Units.val_mul, hmul, neg_neg]
  have hd0 : IsDiagOrAntiDiagSU2 (A.aInf 0) := by rw [h0]; exact isDiagOrAntiDiagSU2_one
  have hd3 : IsDiagOrAntiDiagSU2 (A.aInf 3) := by
    have h := hstep 0 hd0
    rwa [show (0 : Fin 4) - 1 = 3 by decide] at h
  have hd2 : IsDiagOrAntiDiagSU2 (A.aInf 2) := by
    have h := hstep 3 hd3
    rwa [show (3 : Fin 4) - 1 = 2 by decide] at h
  have hd1 : IsDiagOrAntiDiagSU2 (A.aInf 1) := by
    have h := hstep 2 hd2
    rwa [show (2 : Fin 4) - 1 = 1 by decide] at h
  intro k; fin_cases k <;> assumption

/-- Helper: if `w.im ∈ (θ i, θ i + 2π)` and `w.re < log ε`, then `s i + exp w ∈ slitPlaneOf s u`. -/
private lemma add_exp_mem_slitPlaneOf {s u : Fin 4 → ℂ} {θ : Fin 4 → ℝ} {ε : ℝ}
    (hu : ∀ i, u i = Complex.exp ((θ i : ℂ) * I))
    (hsep : ∀ i j, i ≠ j → ∀ z₁ ∈ coneRay (s i) (u i), ∀ z₂ ∈ coneRay (s j) (u j),
      3 * ε ≤ ‖z₁ - z₂‖)
    (hε : 0 < ε) (i : Fin 4) {w : ℂ}
    (hre : w.re < Real.log ε) (hlo : θ i < w.im) (hhi : w.im < θ i + 2 * Real.pi) :
    s i + Complex.exp w ∈ slitPlaneOf s u := by
  intro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
  by_cases hji : j = i
  · subst hji
    have hexp : (s j + Complex.exp w - s j) * star (u j) =
        (Real.exp w.re : ℂ) * Complex.exp (((w.im - θ j : ℝ) : ℂ) * I) := by
      rw [add_sub_cancel_left, hu j, Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; apply Complex.ext <;> simp [sub_eq_add_neg]
    have hre_ge : 0 ≤ ((s j + Complex.exp w - s j) * star (u j)).re := hj.1
    have him_eq : ((s j + Complex.exp w - s j) * star (u j)).im = 0 := hj.2
    rw [hexp] at hre_ge him_eq
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
      at hre_ge him_eq
    have hsin0 : Real.sin (w.im - θ j) = 0 :=
      (mul_eq_zero.mp him_eq).resolve_left (Real.exp_pos _).ne'
    have hcos_ge : 0 ≤ Real.cos (w.im - θ j) :=
      nonneg_of_mul_nonneg_right hre_ge (Real.exp_pos _)
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hk_gt : (0 : ℝ) < (k : ℝ) := by
      have : 0 < (k : ℝ) * Real.pi := by linarith
      exact pos_of_mul_pos_left this Real.pi_pos.le
    have hk_lt : (k : ℝ) < 2 := by
      have : (k : ℝ) * Real.pi < 2 * Real.pi := by linarith
      exact lt_of_mul_lt_mul_right this Real.pi_pos.le
    have hk1 : k = 1 := by
      have h1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
      have h2 : k < (2 : ℤ) := by exact_mod_cast hk_lt
      omega
    rw [← hk, hk1, Int.cast_one, one_mul, Real.cos_pi] at hcos_ge
    linarith
  · have hsi : s i ∈ coneRay (s i) (u i) := self_mem_coneRay (s i) (u i)
    have h3ε := hsep i j (Ne.symm hji) (s i) hsi (s i + Complex.exp w) hj
    have hdist : ‖s i - (s i + Complex.exp w)‖ < ε := by
      rw [show s i - (s i + Complex.exp w) = -Complex.exp w by ring, norm_neg, Complex.norm_exp]
      exact (Real.exp_lt_exp.mpr hre).trans_eq (Real.exp_log hε)
    linarith

/-- Existence of a global slit-plane developing-map atlas for any `(3π, 3π, 3π, 3π)` metric
with `∞ ∉ g.1.divisor.support`. -/
theorem exists_slitDevAtlas (g : FourThreePiConeMetric)
    (hinf : (∞ : OnePoint ℂ) ∉ g.1.divisor.support) :
    Nonempty (SlitDevAtlas g) := by
  obtain ⟨z₀, s, θ, u, ε, hs_inj, hsupp, hθ_mem, hθ_mono, hu_eq, hs_sub, hs_pos, hε_pos, hsep⟩ :=
    exists_four_cone_rays g hinf
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦ by rw [hu_eq i]; exact Complex.norm_exp_ofReal_mul_I _
  have huu : ∀ i, u i * star (u i) = 1 := fun i ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm i]; norm_num
  have hsi_ray : ∀ i, s i ∈ coneRay (s i) (u i) := fun i ↦ self_mem_coneRay (s i) (u i)
  have hslit_open : IsOpen (slitPlaneOf s u) := isOpen_slitPlaneOf s u
  have hz₀_slit : z₀ ∈ slitPlaneOf s u := by
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    have h1 : (z₀ - s i) * star (u i) = -(‖s i - z₀‖ : ℂ) := by
      have hneg : z₀ - s i = -((‖s i - z₀‖ : ℂ) * u i) := by
        linear_combination -hs_sub i
      rw [hneg, neg_mul, mul_assoc, huu i, mul_one]
    have hre := hi.1
    rw [h1] at hre
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith [hs_pos i]
  have hslit_star : StarConvex ℝ z₀ (slitPlaneOf s u) := by
    intro z hz a b ha hb hab hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    obtain ⟨t, ht, htz⟩ := (mem_coneRay_iff (hu_norm i)).mp hi
    have hw_sub : a • z₀ + b • z - z₀ = (b : ℂ) * (z - z₀) := by
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      simp only [Complex.real_smul]
      linear_combination z₀ * habC
    have hrad : (b : ℂ) * (z - z₀) = ((‖s i - z₀‖ + t : ℝ) : ℂ) * u i := by
      push_cast
      linear_combination -hw_sub + htz + hs_sub i
    have hb_pos : 0 < b := by
      rcases eq_or_lt_of_le hb with rfl | hbp
      · simp only [Complex.ofReal_zero, zero_mul] at hrad
        have hnz : ((‖s i - z₀‖ + t : ℝ) : ℂ) * u i ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [hs_pos i]))
            (by rw [hu_eq i]; exact Complex.exp_ne_zero _)
        exact absurd hrad.symm hnz
      · exact hbp
    have hb_le : b ≤ 1 := by linarith
    have ht' : 0 ≤ (‖s i - z₀‖ + t) / b - ‖s i - z₀‖ := by
      have h1 : ‖s i - z₀‖ ≤ (‖s i - z₀‖ + t) / b := by
        rw [le_div_iff₀ hb_pos]; nlinarith [hs_pos i]
      linarith
    have hz_eq : z = s i + (((‖s i - z₀‖ + t) / b - ‖s i - z₀‖ : ℝ) : ℂ) * u i := by
      have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
      have hz0 : z - z₀ = (((‖s i - z₀‖ + t) / b : ℝ) : ℂ) * u i := by
        have := congrArg (fun x : ℂ ↦ (b : ℂ)⁻¹ * x) hrad
        simp only [← mul_assoc, inv_mul_cancel₀ hbC, one_mul] at this
        rw [this, Complex.ofReal_div, div_eq_inv_mul, Complex.ofReal_add]
      push_cast at hz0 ⊢
      linear_combination hz0 - hs_sub i
    exact hz (Set.mem_iUnion.mpr ⟨i, (mem_coneRay_iff (hu_norm i)).mpr ⟨_, ht', hz_eq⟩⟩)
  have hslit_avoid : ∀ z ∈ slitPlaneOf s u, (z : OnePoint ℂ) ∉ g.1.divisor.support := by
    intro z hz hmem
    obtain ⟨i, rfl⟩ := (hsupp z).mp hmem
    exact hz (Set.mem_iUnion.mpr ⟨i, hsi_ray i⟩)
  have hball_avoid : ∀ i, ∀ z ∈ ball (s i) ε, z ≠ s i → (z : OnePoint ℂ) ∉ g.1.divisor.support := by
    intro i z hz hne hmem
    obtain ⟨j, rfl⟩ := (hsupp z).mp hmem
    have hij : i ≠ j := fun h ↦ hne (congrArg s h.symm)
    have h3ε := hsep i j hij (s i) (hsi_ray i) (s j) (hsi_ray j)
    have hlt : ‖s i - s j‖ < ε := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz
    linarith
  have hstrip_avoid_other : ∀ i j, j ≠ i → ∀ z ∈ coneHalfStrip (s i) (u i) ε,
      z ∉ coneRay (s j) (u j) := by
    intro i j hji z hz hray
    let t : ℝ := ((z - s i) * star (u i)).re
    let y : ℝ := ((z - s i) * star (u i)).im
    let zp : ℂ := s i + (t : ℂ) * u i
    have hzp : zp ∈ coneRay (s i) (u i) := (mem_coneRay_iff (hu_norm i)).mpr ⟨t, hz.1.le, rfl⟩
    have h3ε := hsep i j (Ne.symm hji) zp hzp z hray
    have hdiff_star : (z - zp) * star (u i) = (y : ℂ) * I := by
      have h1 : (z - s i) * star (u i) = (t : ℂ) + (y : ℂ) * I :=
        (Complex.re_add_im _).symm
      have h2 : (zp - s i) * star (u i) = (t : ℂ) := by
        simp only [zp, add_sub_cancel_left, mul_assoc, huu i, mul_one]
      calc (z - zp) * star (u i) = (z - s i) * star (u i) - (zp - s i) * star (u i) := by ring
        _ = (y : ℂ) * I := by rw [h1, h2]; ring
    have hzn : ‖zp - z‖ < ε := by
      rw [norm_sub_rev]
      have hnorm : ‖z - zp‖ = |y| := by
        calc ‖z - zp‖ = ‖(z - zp) * star (u i)‖ := by
              rw [norm_mul, norm_star, hu_norm i, mul_one]
          _ = ‖(y : ℂ) * I‖ := by rw [hdiff_star]
          _ = |y| := by simp [Real.norm_eq_abs]
      rw [hnorm]; exact hz.2
    linarith
  have hstrip_avoid : ∀ i, ∀ z ∈ coneHalfStrip (s i) (u i) ε,
      (z : OnePoint ℂ) ∉ g.1.divisor.support := by
    intro i z hz hmem
    obtain ⟨j, rfl⟩ := (hsupp z).mp hmem
    by_cases hji : j = i
    · subst hji; have := hz.1; simp at this
    · exact hstrip_avoid_other i j hji (s j) hz (hsi_ray j)
  have hpos_sub_strip : ∀ i, coneHalfStripPos (s i) (u i) ε ⊆ coneHalfStrip (s i) (u i) ε :=
    fun i z hz ↦ ⟨hz.1, abs_lt.mpr ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hneg_sub_strip : ∀ i, coneHalfStripNeg (s i) (u i) ε ⊆ coneHalfStrip (s i) (u i) ε :=
    fun i z hz ↦ ⟨hz.1, abs_lt.mpr ⟨hz.2.1, by linarith [hz.2.2]⟩⟩
  have hpos_sub_slit : ∀ i, coneHalfStripPos (s i) (u i) ε ⊆ slitPlaneOf s u := by
    intro i z hz hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; linarith [hz.2.1, hj.2]
    · exact hstrip_avoid_other i j hji z (hpos_sub_strip i hz) hj
  have hneg_sub_slit : ∀ i, coneHalfStripNeg (s i) (u i) ε ⊆ slitPlaneOf s u := by
    intro i z hz hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; linarith [hz.2.2, hj.2]
    · exact hstrip_avoid_other i j hji z (hneg_sub_strip i hz) hj
  -- Step 1: Global developing map `f` on `slitPlaneOf s u`.
  obtain ⟨f, hf_dev⟩ := exists_developing_map_starConvex hslit_open hslit_star hz₀_slit
    (fun z hz ↦ g.1.density_pos z (hslit_avoid z hz))
    (fun z hz ↦ g.1.smooth_log_density z (hslit_avoid z hz))
    (fun z hz ↦ g.1.curvature_one z (hslit_avoid z hz))
  -- Step 2: For each `i`, construct `fLoc i`, `R i`, `U i`, `r₂ i`, `K i`, and `H i`.
  have hex_cone : ∀ i : Fin 4,
      ∃ (fLoc : ℂ → OnePoint ℂ) (H : ℂ → OnePoint ℂ)
        (R U : GL (Fin 2) ℂ) (r₂ : ℝ) (K : ℂ → ℂ),
      IsSphericalDevMap (fun w ↦ g.1.density (s i + Complex.exp w) * ‖Complex.exp w‖ ^ 2)
        fLoc {w : ℂ | w.re < Real.log ε} ∧
      (∀ w : ℂ, w.re < Real.log ε → θ i < w.im → w.im < θ i + 2 * Real.pi →
        fLoc w = f (s i + Complex.exp w)) ∧
      IsSphericalDevMap g.1.density H (coneHalfStrip (s i) (u i) ε) ∧
      (∀ z ∈ coneHalfStripPos (s i) (u i) ε, H z = f z) ∧
      (∀ z ∈ coneHalfStripNeg (s i) (u i) ε, f z = R • H z) ∧
      (∀ w : ℂ, w.re < Real.log ε → |w.im - θ i| < Real.pi / 4 →
        fLoc w = H (s i + Complex.exp w)) ∧
      IsTraceZeroSU2 R ∧ ((R : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = -1 ∧
      (∀ w : ℂ, w.re < Real.log ε → fLoc (w + 2 * Real.pi * I) = R • fLoc w) ∧
      IsSU2 U ∧ (U * R * U⁻¹) 0 1 = 0 ∧ (U * R * U⁻¹) 1 0 = 0 ∧
      (((U * R * U⁻¹) 0 0 = I ∧ (U * R * U⁻¹) 1 1 = -I) ∨
       ((U * R * U⁻¹) 0 0 = -I ∧ (U * R * U⁻¹) 1 1 = I)) ∧
      0 < r₂ ∧ r₂ ≤ ε ∧ DifferentiableOn ℂ K (ball (s i) r₂) ∧ K (s i) ≠ 0 ∧
      (∀ w : ℂ, w.re < Real.log r₂ →
        U • fLoc w =
          ((Complex.exp ((3 / 2 : ℂ) * w) * K (s i + Complex.exp w) : ℂ) : OnePoint ℂ)) := by
    intro i
    let ρs : ℂ → ℝ := fun w ↦ g.1.density (s i + Complex.exp w) * ‖Complex.exp w‖ ^ 2
    let Hhalf : Set ℂ := {w : ℂ | w.re < Real.log ε}
    let Ω : Set ℂ := {w : ℂ | w.re < Real.log ε ∧ θ i < w.im ∧ w.im < θ i + 2 * Real.pi}
    have hΩo : IsOpen Ω :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hΩc : IsPreconnected Ω := convex_leftHalfStrip.isPreconnected
    have hΩne : Ω.Nonempty := ⟨(Real.log ε - 1 : ℝ) + ((θ i + Real.pi : ℝ) : ℂ) * I, by
      refine ⟨by simp, by simp [Real.pi_pos], by simp [Real.pi_pos]⟩⟩
    have hΩsubH : Ω ⊆ Hhalf := fun _ hw ↦ hw.1
    have hΩmap : MapsTo (fun w ↦ s i + Complex.exp w) Ω (slitPlaneOf s u) := fun w hw ↦
      add_exp_mem_slitPlaneOf hu_eq hsep hε_pos i hw.1 hw.2.1 hw.2.2
    have hρs_pos : ∀ w ∈ Hhalf, 0 < ρs w := fun w hw ↦ by
      have hmb : s i + Complex.exp w ∈ ball (s i) ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
        exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log hε_pos)
      exact mul_pos (g.1.density_pos _ (hball_avoid i _ hmb (by simp [Complex.exp_ne_zero])))
        (pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero w)) 2)
    obtain ⟨F_raw, hF_raw⟩ :=
      PaperLib.Geometry.StrebelDessinModuli.exists_halfPlane_devMap_at_cone
        g.1 hε_pos (hball_avoid i)
    have hf_pull : IsSphericalDevMap ρs (f ∘ fun w ↦ s i + Complex.exp w) Ω := by
      have hdiff : DifferentiableOn ℂ (fun w ↦ s i + Complex.exp w) Ω := fun w _ ↦
        ((differentiableAt_const (s i)).add (Complex.differentiableAt_exp)).differentiableWithinAt
      have hpb := hf_dev.comp_holo hΩo hslit_open hdiff hΩmap
      have hder : ∀ w, deriv (fun t ↦ s i + Complex.exp t) w = Complex.exp w := fun w ↦
        ((Complex.hasDerivAt_exp w).const_add (s i)).deriv
      simpa [ρs, hder] using hpb
    obtain ⟨C, hC_su2, hC_eq⟩ := psu2_rigidity_onePoint hΩo hΩc hΩne
      (fun w hw ↦ hρs_pos w (hΩsubH hw)) (hF_raw.mono hΩsubH) hf_pull
    let fLoc : ℂ → OnePoint ℂ := fun w ↦ C • F_raw w
    have hF_dev : IsSphericalDevMap ρs fLoc Hhalf :=
      hF_raw.smul_su2 (isOpen_lt Complex.continuous_re continuous_const) hC_su2
    have hF_eq_f : ∀ w ∈ Ω, fLoc w = f (s i + Complex.exp w) := fun w hw ↦ (hC_eq w hw).symm
    have hdiv_si : g.1.divisor (s i : OnePoint ℂ) = 1 / 2 := by
      rcases g.2 with ⟨S, _, hdiv⟩
      have hmem : (s i : OnePoint ℂ) ∈ S := by
        rw [← support_fourThreePiDivisor S, ← hdiv]
        exact (hsupp (s i)).mpr ⟨i, rfl⟩
      rw [hdiv, fourThreePiDivisor_apply_of_mem hmem]
    obtain ⟨R, U, r₂, K, hR_su2, hU_su2, hR_mono, hR_tr_zero, hR_sq, hUdiag_mat,
      hr₂_pos, hr₂_le, hK_diff, hK_ne, hUF⟩ :=
      PaperLib.Geometry.StrebelDessinModuli.local_cone_three_pi_monodromy
        g.1 hε_pos hdiv_si (hball_avoid i) hF_dev
    have hR_tr : R 0 0 + R 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hR_tr_zero
    have hU01 : (U * R * U⁻¹) 0 1 = 0 := by
      rcases hUdiag_mat with h | h <;>
        simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    have hU10 : (U * R * U⁻¹) 1 0 = 0 := by
      rcases hUdiag_mat with h | h <;>
        simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
    have hUdiag : ((U * R * U⁻¹) 0 0 = I ∧ (U * R * U⁻¹) 1 1 = -I) ∨
        ((U * R * U⁻¹) 0 0 = -I ∧ (U * R * U⁻¹) 1 1 = I) := by
      rcases hUdiag_mat with h | h
      · exact Or.inl ⟨by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h,
          by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h⟩
      · exact Or.inr ⟨by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h,
          by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h⟩
    -- Construct `H` on `coneHalfStrip (s i) (u i) ε` agreeing with `f` on `coneHalfStripPos`.
    let S_strip := coneHalfStrip (s i) (u i) ε
    let S_pos := coneHalfStripPos (s i) (u i) ε
    let S_neg := coneHalfStripNeg (s i) (u i) ε
    have hz_pos_mem : s i + ((1 : ℂ) + ((ε / 2 : ℝ) : ℂ) * I) * u i ∈ S_pos := by
      have hcalc : (s i + ((1 : ℂ) + ((ε / 2 : ℝ) : ℂ) * I) * u i - s i) * star (u i) =
          (1 : ℂ) + ((ε / 2 : ℝ) : ℂ) * I := by
        rw [add_sub_cancel_left, mul_assoc, huu i, mul_one]
      change 0 < _ ∧ 0 < _ ∧ _
      rw [hcalc]; simp; linarith
    have hz_neg_mem : s i + ((1 : ℂ) - ((ε / 2 : ℝ) : ℂ) * I) * u i ∈ S_neg := by
      have hcalc : (s i + ((1 : ℂ) - ((ε / 2 : ℝ) : ℂ) * I) * u i - s i) * star (u i) =
          (1 : ℂ) - ((ε / 2 : ℝ) : ℂ) * I := by
        rw [add_sub_cancel_left, mul_assoc, huu i, mul_one]
      change 0 < _ ∧ _ < _ ∧ _
      rw [hcalc]; simp; linarith
    obtain ⟨H_raw, hH_raw⟩ := exists_developing_map_starConvex
      (isOpen_coneHalfStrip (s i) (u i) ε)
      ((convex_coneHalfStrip (s i) (u i) ε).starConvex (hpos_sub_strip i hz_pos_mem))
      (hpos_sub_strip i hz_pos_mem)
      (fun z hz ↦ g.1.density_pos z (hstrip_avoid i z hz))
      (fun z hz ↦ g.1.smooth_log_density z (hstrip_avoid i z hz))
      (fun z hz ↦ g.1.curvature_one z (hstrip_avoid i z hz))
    obtain ⟨D, hD_su2, hD_eq⟩ := psu2_rigidity_onePoint
      (isOpen_coneHalfStripPos (s i) (u i) ε)
      (convex_coneHalfStripPos (s i) (u i) ε).isPreconnected
      ⟨_, hz_pos_mem⟩
      (fun z hz ↦ g.1.density_pos z (hstrip_avoid i z (hpos_sub_strip i hz)))
      (hH_raw.mono (hpos_sub_strip i)) (hf_dev.mono (hpos_sub_slit i))
    let H : ℂ → OnePoint ℂ := fun z ↦ D • H_raw z
    have hH_dev : IsSphericalDevMap g.1.density H S_strip :=
      hH_raw.smul_su2 (isOpen_coneHalfStrip (s i) (u i) ε) hD_su2
    have hH_eq_f_pos : ∀ z ∈ S_pos, H z = f z := fun z hz ↦ (hD_eq z hz).symm
    -- Match `fLoc` with `H (s i + exp ·)` on `Q = {w | w.re < log ε ∧ |w.im - θ i| < π/4}`.
    let Q : Set ℂ := {w : ℂ | w.re < Real.log ε ∧ θ i - Real.pi / 4 < w.im ∧
      w.im < θ i + Real.pi / 4}
    have hQo : IsOpen Q :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hQc : IsPreconnected Q := convex_leftHalfStrip.isPreconnected
    have hQmap : MapsTo (fun w ↦ s i + Complex.exp w) Q S_strip := by
      intro w hw
      have hexp : (s i + Complex.exp w - s i) * star (u i) =
          (Real.exp w.re : ℂ) * Complex.exp (((w.im - θ i : ℝ) : ℂ) * I) := by
        rw [add_sub_cancel_left, hu_eq i, Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; apply Complex.ext <;> simp [sub_eq_add_neg]
      change 0 < _ ∧ |_| < ε
      rw [hexp]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
      refine ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hw.2.1, Real.pi_pos], by linarith [hw.2.2, Real.pi_pos]⟩), ?_⟩
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp w.re < ε := (Real.exp_lt_exp.mpr hw.1).trans_eq (Real.exp_log hε_pos)
      have h2 : |Real.sin (w.im - θ i)| ≤ 1 := Real.abs_sin_le_one _
      nlinarith [Real.exp_pos w.re]
    have hH_pull : IsSphericalDevMap ρs (H ∘ fun w ↦ s i + Complex.exp w) Q := by
      have hdiff : DifferentiableOn ℂ (fun w ↦ s i + Complex.exp w) Q := fun w _ ↦
        ((differentiableAt_const (s i)).add (Complex.differentiableAt_exp)).differentiableWithinAt
      have hpb := hH_dev.comp_holo hQo (isOpen_coneHalfStrip (s i) (u i) ε) hdiff hQmap
      have hder : ∀ w, deriv (fun t ↦ s i + Complex.exp t) w = Complex.exp w := fun w ↦
        ((Complex.hasDerivAt_exp w).const_add (s i)).deriv
      simpa [ρs, hder] using hpb
    let w_plus : ℂ := (Real.log ε - 1 : ℝ) + ((θ i + Real.pi / 8 : ℝ) : ℂ) * I
    have hw_plus_Q : w_plus ∈ Q := by
      change w_plus.re < Real.log ε ∧ θ i - Real.pi / 4 < w_plus.im ∧ w_plus.im < θ i + Real.pi / 4
      dsimp only [w_plus]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
        Complex.mul_im]
      exact ⟨by linarith, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hF_eq_H_Q : ∀ w ∈ Q, fLoc w = H (s i + Complex.exp w) := by
      apply devMap_eqOn_of_eventuallyEq hQo hQc
        (fun w hw ↦ hρs_pos w hw.1) (hF_dev.mono fun _ hw ↦ hw.1) hH_pull hw_plus_Q
      let Qp : Set ℂ := {w : ℂ | w.re < Real.log ε ∧ θ i < w.im ∧ w.im < θ i + Real.pi / 4}
      have hQpo : IsOpen Qp :=
        (isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const))
      have hwp_Qp : w_plus ∈ Qp := by
        change w_plus.re < Real.log ε ∧ θ i < w_plus.im ∧ w_plus.im < θ i + Real.pi / 4
        dsimp only [w_plus]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
          Complex.mul_im]
        exact ⟨by linarith, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      filter_upwards [hQpo.mem_nhds hwp_Qp] with w hw
      have hwΩ : w ∈ Ω := ⟨hw.1, hw.2.1, by linarith [hw.2.2, Real.pi_pos]⟩
      have hwpos : s i + Complex.exp w ∈ S_pos := by
        have hst := hQmap ⟨hw.1, by linarith [hw.2.1, Real.pi_pos], hw.2.2⟩
        have hexp : (s i + Complex.exp w - s i) * star (u i) =
            (Real.exp w.re : ℂ) * Complex.exp (((w.im - θ i : ℝ) : ℂ) * I) := by
          rw [add_sub_cancel_left, hu_eq i, Complex.star_def, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; apply Complex.ext <;> simp [sub_eq_add_neg]
        refine ⟨hst.1, ?_, (abs_lt.mp hst.2).2⟩
        rw [hexp]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.2.1])
          (by linarith [hw.2.2, Real.pi_pos]))
      rw [hF_eq_f w hwΩ, Function.comp_apply, hH_eq_f_pos _ hwpos]
    -- Deduce `f z = R • H z` on `S_neg` via rigidity on `S_neg` + matching on `Q⁻`.
    obtain ⟨M, hM_su2, hM_eq⟩ := psu2_rigidity_onePoint
      (isOpen_coneHalfStripNeg (s i) (u i) ε)
      (convex_coneHalfStripNeg (s i) (u i) ε).isPreconnected
      ⟨_, hz_neg_mem⟩
      (fun z hz ↦ g.1.density_pos z (hstrip_avoid i z (hneg_sub_strip i hz)))
      (hH_dev.mono (hneg_sub_strip i)) (hf_dev.mono (hneg_sub_slit i))
    let Qm : Set ℂ := {w : ℂ | w.re < Real.log ε ∧ θ i - Real.pi / 4 < w.im ∧ w.im < θ i}
    have hQmo : IsOpen Qm :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    let w_minus : ℂ := (Real.log ε - 1 : ℝ) + ((θ i - Real.pi / 8 : ℝ) : ℂ) * I
    have hwm_Qm : w_minus ∈ Qm := by
      change w_minus.re < Real.log ε ∧ θ i - Real.pi / 4 < w_minus.im ∧ w_minus.im < θ i
      dsimp only [w_minus]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
        Complex.mul_im]
      exact ⟨by linarith, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hMR_fix : ∀ᶠ w in 𝓝 w_minus, (M⁻¹ * R) • fLoc w = fLoc w := by
      filter_upwards [hQmo.mem_nhds hwm_Qm] with w hw
      have hwQ : w ∈ Q := ⟨hw.1, hw.2.1, by linarith [hw.2.2, Real.pi_pos]⟩
      have h2pi_im : (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi := by simp
      have hw2pi : w + 2 * Real.pi * I ∈ Ω := by
        refine ⟨by simpa using hw.1, ?_, ?_⟩
        · rw [Complex.add_im, h2pi_im]; linarith [hw.2.1, Real.pi_pos]
        · rw [Complex.add_im, h2pi_im]; linarith [hw.2.2]
      have hwneg : s i + Complex.exp w ∈ S_neg := by
        have hst := hQmap hwQ
        have hexp : (s i + Complex.exp w - s i) * star (u i) =
            (Real.exp w.re : ℂ) * Complex.exp (((w.im - θ i : ℝ) : ℂ) * I) := by
          rw [add_sub_cancel_left, hu_eq i, Complex.star_def, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; apply Complex.ext <;> simp [sub_eq_add_neg]
        refine ⟨hst.1, (abs_lt.mp hst.2).1, ?_⟩
        rw [hexp]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        have hsin_neg : Real.sin (w.im - θ i) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (x := θ i - w.im)
            (by linarith [hw.2.2]) (by linarith [hw.2.1, Real.pi_pos])
          rw [show w.im - θ i = -(θ i - w.im) by ring, Real.sin_neg]; linarith
        exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin_neg
      have hper : Complex.exp (w + 2 * Real.pi * I) = Complex.exp w := by
        rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have h1 : f (s i + Complex.exp w) = R • fLoc w := by
        rw [← hper, ← hF_eq_f _ hw2pi, hR_mono w hw.1]
      have h2 : f (s i + Complex.exp w) = M • fLoc w := by
        rw [hF_eq_H_Q w hwQ, ← hM_eq _ hwneg]
      rw [mul_smul, ← h1, h2, inv_smul_smul]
    have hMR_id := su2_eq_id_of_smul_eqOn_devMap
      (isOpen_lt Complex.continuous_re continuous_const) hF_dev hwm_Qm.1 (hρs_pos _ hwm_Qm.1)
      (isSU2_mul (isSU2_inv hM_su2) hR_su2) hMR_fix
    have hf_eq_R_H : ∀ z ∈ S_neg, f z = R • H z := by
      intro z hz
      rw [hM_eq z hz]
      have := hMR_id (H z)
      rw [mul_smul] at this
      have h3 := congrArg (fun x ↦ M • x) this
      simpa [smul_inv_smul] using h3.symm
    refine ⟨fLoc, H, R, U, r₂, K, hF_dev, fun w h1 h2 h3 ↦ hF_eq_f w ⟨h1, h2, h3⟩,
      hH_dev, hH_eq_f_pos, hf_eq_R_H,
      fun w h1 h2 ↦ hF_eq_H_Q w ⟨h1, (abs_lt.mp h2).1 |> fun h ↦ by linarith,
        (abs_lt.mp h2).2 |> fun h ↦ by linarith⟩,
      ⟨hR_su2, hR_tr⟩, hR_sq, hR_mono, hU_su2, hU01, hU10, hUdiag,
      hr₂_pos, hr₂_le, hK_diff, hK_ne, hUF⟩
  choose fLoc H R U r₂ K hcone using hex_cone
  -- Step 3: Local developing map `gInf` at `∞` and sector transitions `aInf`.
  obtain ⟨δInf, ρInf, gInf, hδ_pos, hρ_inf_pos, hρ_inf_eq, hG_dev⟩ :=
    exists_inv_devMap_at_infty g hinf
  let maxS : ℝ := (Finset.univ.image fun i : Fin 4 ↦ ‖s i - z₀‖).max' (by simp)
  have hmaxS_ge : ∀ i, ‖s i - z₀‖ ≤ maxS := fun i ↦
    Finset.le_max' (Finset.univ.image fun j : Fin 4 ↦ ‖s j - z₀‖) ‖s i - z₀‖
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hmaxS_pos : 0 < maxS := lt_of_lt_of_le (hs_pos 0) (hmaxS_ge 0)
  let rBig : ℝ := max (δInf⁻¹ + ‖z₀‖ + 2) (maxS + 2)
  have hR_big_pos : 0 < rBig := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let tFar : ℝ := rBig + 1
  have hT_far_pos : 0 < tFar := by positivity
  have hinv_ball : ∀ z : ℂ, rBig < ‖z - z₀‖ → z ≠ 0 ∧ z⁻¹ ∈ ball (0 : ℂ) δInf := by
    intro z hz
    have hzn : δInf⁻¹ + 2 < ‖z‖ := by
      have htri : ‖z - z₀‖ ≤ ‖z‖ + ‖z₀‖ := norm_sub_le z z₀
      have hle : δInf⁻¹ + ‖z₀‖ + 2 ≤ rBig := le_max_left _ _
      linarith
    have hz_pos : 0 < ‖z‖ := lt_trans (by positivity) hzn
    have hzne : z ≠ 0 := norm_pos_iff.mp hz_pos
    refine ⟨hzne, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    have h1 : δInf⁻¹ < ‖z‖ := by linarith
    have := (inv_lt_inv₀ hz_pos (inv_pos.mpr hδ_pos)).mpr h1
    simpa [inv_inv] using this
  have hfar_strip_inv : ∀ i, ∀ z : ℂ, tFar < ((z - s i) * star (u i)).re →
      |((z - s i) * star (u i)).im| < ε → rBig < ‖z - z₀‖ := by
    intro i z hre _
    have h1 : (z - z₀) * star (u i) = (z - s i) * star (u i) + (‖s i - z₀‖ : ℂ) := by
      linear_combination star (u i) * hs_sub i + (‖s i - z₀‖ : ℂ) * huu i
    have hge : ((z - s i) * star (u i)).re + ‖s i - z₀‖ ≤ ‖z - z₀‖ := by
      calc ((z - s i) * star (u i)).re + ‖s i - z₀‖
          = ((z - z₀) * star (u i)).re := by rw [h1]; simp
        _ ≤ ‖(z - z₀) * star (u i)‖ := Complex.re_le_norm _
        _ = ‖z - z₀‖ := by rw [norm_mul, norm_star, hu_norm i, mul_one]
    linarith [hs_pos i]
  have hray_far : ∀ i, ∀ z ∈ coneRay (s i) (u i), tFar + ‖s i - z₀‖ < ‖z - z₀‖ →
      tFar < ((z - s i) * star (u i)).re ∧ |((z - s i) * star (u i)).im| < ε := by
    intro i z hz hnorm
    obtain ⟨t, ht, rfl⟩ := (mem_coneRay_iff (hu_norm i)).mp hz
    have hcalc : (s i + (t : ℂ) * u i - s i) * star (u i) = (t : ℂ) := by
      rw [add_sub_cancel_left, mul_assoc, huu i, mul_one]
    have hzn : ‖s i + (t : ℂ) * u i - z₀‖ = ‖s i - z₀‖ + t := by
      have : s i + (t : ℂ) * u i - z₀ = ((‖s i - z₀‖ + t : ℝ) : ℂ) * u i := by
        push_cast; linear_combination hs_sub i
      rw [this, norm_mul, hu_norm i, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hs_pos i])]
    rw [hzn] at hnorm
    rw [hcalc]
    simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨by linarith, hε_pos⟩
  -- Pullback developing map `gInf ∘ inv` on `{z | rBig < ‖z - z₀‖}` and via `z₀ + exp w`.
  let U_out : Set ℂ := {z : ℂ | rBig < ‖z - z₀‖}
  have hU_out_open : IsOpen U_out :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  have hG_inv_dev : IsSphericalDevMap g.1.density (fun z ↦ gInf z⁻¹) U_out := by
    have hmap : MapsTo (fun z : ℂ ↦ z⁻¹) U_out (ball (0 : ℂ) δInf) :=
      fun z hz ↦ (hinv_ball z hz).2
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) U_out := fun z hz ↦
      (differentiableAt_id.inv (hinv_ball z hz).1).differentiableWithinAt
    have hpb := hG_dev.comp_holo hU_out_open isOpen_ball hdiff hmap
    have hdens : ∀ z ∈ U_out, ρInf z⁻¹ * ‖deriv (fun t : ℂ ↦ t⁻¹) z‖ ^ 2 = g.1.density z := by
      intro z hz
      have ⟨hzne, hzb⟩ := hinv_ball z hz
      have hne' : z⁻¹ ≠ 0 := inv_ne_zero hzne
      rw [(hρ_inf_eq z⁻¹ hzb hne').2, inv_inv, (hasDerivAt_inv hzne).deriv]
      simp only [norm_neg, norm_inv, norm_pow, inv_pow,
        show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (inv_nonneg.mpr (norm_nonneg z)),
        Real.rpow_natCast, inv_inv]
      have h4 : ‖z‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hzne)
      have h22 : (‖z‖ ^ 2) ^ 2 = ‖z‖ ^ 4 := by ring
      rw [h22]; field_simp [h4]
    refine ⟨hpb.1, fun z hz hne ↦ ?_, fun z hz hne ↦ ?_⟩
    · have h1 := hpb.2.1 z hz hne
      dsimp only at h1
      rw [hdens z hz] at h1
      exact h1
    · have h1 := hpb.2.2 z hz hne
      dsimp only at h1
      rw [hdens z hz] at h1
      exact h1
  let ρ_out : ℂ → ℝ := fun w ↦ g.1.density (z₀ + Complex.exp w) * ‖Complex.exp w‖ ^ 2
  let H_out : Set ℂ := {w : ℂ | Real.log rBig < w.re}
  have hH_out_open : IsOpen H_out := isOpen_lt continuous_const Complex.continuous_re
  have hH_out_map : MapsTo (fun w ↦ z₀ + Complex.exp w) H_out U_out := fun w hw ↦ by
    change rBig < ‖z₀ + Complex.exp w - z₀‖
    rw [add_sub_cancel_left, Complex.norm_exp]
    exact (Real.exp_log hR_big_pos).symm.trans_lt (Real.exp_lt_exp.mpr hw)
  have hF_out_inf_dev : IsSphericalDevMap ρ_out (fun w ↦ gInf (z₀ + Complex.exp w)⁻¹) H_out := by
    have hdiff : DifferentiableOn ℂ (fun w ↦ z₀ + Complex.exp w) H_out := fun w _ ↦
      ((differentiableAt_const z₀).add Complex.differentiableAt_exp).differentiableWithinAt
    have hpb := hG_inv_dev.comp_holo hH_out_open hU_out_open hdiff hH_out_map
    have hder : ∀ w, deriv (fun t ↦ z₀ + Complex.exp t) w = Complex.exp w := fun w ↦
      ((Complex.hasDerivAt_exp w).const_add z₀).deriv
    simpa [ρ_out, Function.comp_def, hder] using hpb
  have hρ_out_pos : ∀ w ∈ H_out, 0 < ρ_out w := fun w hw ↦ by
    have ⟨hzne, hzb⟩ := hinv_ball _ (hH_out_map hw)
    have hns := (hρ_inf_eq _ hzb (inv_ne_zero hzne)).1
    rw [inv_inv] at hns
    exact mul_pos (g.1.density_pos _ hns) (pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero w)) 2)
  -- For each sector `k : Fin 4`, match `f (z₀ + exp w)` with `aInf k • gInf (z₀ + exp w)⁻¹`.
  have hsec_lt : ∀ k : Fin 4, sectorLo θ k < sectorHi θ k := fun k ↦ by
    fin_cases k
    · exact hθ_mono (by decide : (0 : Fin 4) < 1)
    · exact hθ_mono (by decide : (1 : Fin 4) < 2)
    · exact hθ_mono (by decide : (2 : Fin 4) < 3)
    · change θ 3 < θ 0 + 2 * Real.pi; linarith [hθ_mem 0, hθ_mem 3]
  have hsec_map_slit : ∀ k : Fin 4, ∀ w : ℂ, Real.log rBig < w.re →
      sectorLo θ k < w.im → w.im < sectorHi θ k → z₀ + Complex.exp w ∈ slitPlaneOf s u := by
    intro k w hre hlo hhi hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
    obtain ⟨t, ht, htz⟩ := (mem_coneRay_iff (hu_norm j)).mp hj
    have heq : Complex.exp w = ((‖s j - z₀‖ + t : ℝ) : ℂ) * Complex.exp ((θ j : ℂ) * I) := by
      have h1 : Complex.exp w = ((‖s j - z₀‖ + t : ℝ) : ℂ) * u j := by
        push_cast; linear_combination htz + hs_sub j
      rw [h1, hu_eq j]
    have hnorm : Real.exp w.re = ‖s j - z₀‖ + t := by
      have := congrArg norm heq
      rw [Complex.norm_exp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [hs_pos j])] at this
      exact this
    have hexp_im : Complex.exp (((w.im - θ j : ℝ) : ℂ) * I) = 1 := by
      have h1 : Complex.exp w = (Real.exp w.re : ℂ) * Complex.exp ((w.im : ℂ) * I) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; apply Complex.ext <;> simp
      rw [h1, hnorm] at heq
      have hpos_r : ((‖s j - z₀‖ + t : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [hs_pos j])
      have h2 := mul_left_cancel₀ hpos_r heq
      rw [show ((w.im - θ j : ℝ) : ℂ) * I = (w.im : ℂ) * I - (θ j : ℂ) * I by push_cast; ring,
        Complex.exp_sub, h2, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_im
    have hdiff : w.im - θ j = (m : ℝ) * (2 * Real.pi) := by
      have hmul := congrArg Complex.im hm
      have hL : (((w.im - θ j : ℝ) : ℂ) * I).im = w.im - θ j := by simp
      have hR : ((m : ℂ) * (2 * (Real.pi : ℂ) * I)).im = (m : ℝ) * (2 * Real.pi) := by simp
      linarith
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by
      have h1 : θ 0 ≤ sectorLo θ k := by
        fin_cases k
        · exact le_rfl
        · exact (hθ_mono (by decide : (0 : Fin 4) < 1)).le
        · exact (hθ_mono (by decide : (0 : Fin 4) < 2)).le
        · exact (hθ_mono (by decide : (0 : Fin 4) < 3)).le
      have h2 : -2 * Real.pi < w.im - θ j := by
        linarith [hθ_mem 0, hθ_mem j]
      have : -(2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith
      nlinarith [Real.pi_pos]
    have hm_lt : (m : ℝ) < 2 := by
      have h1 : sectorHi θ k ≤ θ 0 + 2 * Real.pi := by
        fin_cases k
        · change θ 1 ≤ θ 0 + 2 * Real.pi; linarith [hθ_mem 0, hθ_mem 1]
        · change θ 2 ≤ θ 0 + 2 * Real.pi; linarith [hθ_mem 0, hθ_mem 2]
        · change θ 3 ≤ θ 0 + 2 * Real.pi; linarith [hθ_mem 0, hθ_mem 3]
        · exact le_rfl
      have : (m : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi) := by
        linarith [hθ_mem 0, hθ_mem j]
      nlinarith [Real.pi_pos]
    have hm01 : m = 0 ∨ m = 1 := by
      have hge : (0 : ℤ) ≤ m := by
        have : (-1 : ℤ) < m := by exact_mod_cast hm_gt
        omega
      have hle : m ≤ (1 : ℤ) := by
        have : m < (2 : ℤ) := by exact_mod_cast hm_lt
        omega
      omega
    rcases hm01 with rfl | rfl
    · simp only [Int.cast_zero, zero_mul] at hdiff
      have hw_eq : w.im = θ j := by linarith
      rw [hw_eq] at hlo hhi
      fin_cases k <;> fin_cases j <;>
        simp only [sectorLo_apply, sectorHi_0, sectorHi_1, sectorHi_2, sectorHi_3,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlo hhi <;>
        linarith [hθ_mono (by decide : (0 : Fin 4) < 1),
          hθ_mono (by decide : (1 : Fin 4) < 2),
          hθ_mono (by decide : (2 : Fin 4) < 3), hθ_mem 0, hθ_mem 3]
    · simp only [Int.cast_one, one_mul] at hdiff
      have hw_eq : w.im = θ j + 2 * Real.pi := by linarith
      rw [hw_eq] at hlo hhi
      fin_cases k <;> fin_cases j <;>
        simp only [sectorLo_apply, sectorHi_0, sectorHi_1, sectorHi_2, sectorHi_3,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlo hhi <;>
        linarith [hθ_mono (by decide : (0 : Fin 4) < 1),
          hθ_mono (by decide : (1 : Fin 4) < 2),
          hθ_mono (by decide : (2 : Fin 4) < 3), hθ_mem 0, hθ_mem 3]
  have hex_Ainf : ∀ k : Fin 4, ∃ A : GL (Fin 2) ℂ, IsSU2 A ∧
      ∀ w : ℂ, Real.log rBig < w.re → sectorLo θ k < w.im → w.im < sectorHi θ k →
        f (z₀ + Complex.exp w) = A • gInf (z₀ + Complex.exp w)⁻¹ := by
    intro k
    let Wk : Set ℂ := {w : ℂ | Real.log rBig < w.re ∧ sectorLo θ k < w.im ∧ w.im < sectorHi θ k}
    have hWko : IsOpen Wk :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hWkc : IsPreconnected Wk := convex_rightHalfStrip.isPreconnected
    have hWkne : Wk.Nonempty := ⟨(Real.log rBig + 1 : ℝ) +
      (((sectorLo θ k + sectorHi θ k) / 2 : ℝ) : ℂ) * I, by
      have hlt : θ k < sectorHi θ k := by simpa only [sectorLo_apply] using hsec_lt k
      refine ⟨by simp, by simp; linarith, by simp; linarith⟩⟩
    have hf_pull : IsSphericalDevMap ρ_out (f ∘ fun w ↦ z₀ + Complex.exp w) Wk := by
      have hdiff : DifferentiableOn ℂ (fun w ↦ z₀ + Complex.exp w) Wk := fun w _ ↦
        ((differentiableAt_const z₀).add Complex.differentiableAt_exp).differentiableWithinAt
      have hpb := hf_dev.comp_holo hWko hslit_open hdiff
        (fun w hw ↦ hsec_map_slit k w hw.1 hw.2.1 hw.2.2)
      have hder : ∀ w, deriv (fun t ↦ z₀ + Complex.exp t) w = Complex.exp w := fun w ↦
        ((Complex.hasDerivAt_exp w).const_add z₀).deriv
      simpa [ρ_out, hder] using hpb
    obtain ⟨A, hA_su2, hA_eq⟩ := psu2_rigidity_onePoint hWko hWkc hWkne
      (fun w hw ↦ hρ_out_pos w hw.1) (hF_out_inf_dev.mono fun _ hw ↦ hw.1) hf_pull
    exact ⟨A, hA_su2, fun w h1 h2 h3 ↦ hA_eq w ⟨h1, h2, h3⟩⟩
  choose aInf hA_inf_su2 hf_eq_Ainf using hex_Ainf
  -- Step 4: Cross each ray `θ i` at large radius `R_B` to relate `H i`, `aInf i`, `aInf (i - 1)`.
  let R_B : ℝ := 2 * (tFar + maxS + 2)
  have hR_B_pos : 0 < R_B := by positivity
  have hR_B_gt : rBig < R_B := by linarith [hmaxS_pos]
  let gapMin : ℝ :=
    min (min (θ 1 - θ 0) (θ 2 - θ 1)) (min (θ 3 - θ 2) (θ 0 + 2 * Real.pi - θ 3))
  have hgap_pos : 0 < gapMin := by
    have h01 := hθ_mono (by decide : (0 : Fin 4) < 1)
    have h12 := hθ_mono (by decide : (1 : Fin 4) < 2)
    have h23 := hθ_mono (by decide : (2 : Fin 4) < 3)
    have h30 : θ 3 < θ 0 + 2 * Real.pi := by linarith [hθ_mem 0, hθ_mem 3]
    exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  let η : ℝ := min (min (gapMin / 3) (Real.pi / 6)) (ε / (2 * Real.exp (Real.log R_B + 1)))
  have hη_pos : 0 < η :=
    lt_min (lt_min (by positivity) (by positivity)) (div_pos hε_pos (by positivity))
  have hη_lt_gap : ∀ k : Fin 4, η < sectorHi θ k - sectorLo θ k := fun k ↦ by
    have h1 : η ≤ gapMin / 3 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : gapMin ≤ sectorHi θ k - sectorLo θ k := by
      fin_cases k
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hstep_and_H : ∀ i : Fin 4,
      (∀ z : ℂ, tFar < ((z - s i) * star (u i)).re → |((z - s i) * star (u i)).im| < ε →
        H i z = aInf i • gInf z⁻¹) ∧
      ((((aInf (i - 1))⁻¹ * R i * aInf i : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
       (((aInf (i - 1))⁻¹ * R i * aInf i : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = -1) := by
    intro i
    let B : Set ℂ := {w : ℂ | Real.log R_B < w.re ∧ w.re < Real.log R_B + 1 ∧
      θ i - η < w.im ∧ w.im < θ i + η}
    have hBo : IsOpen B :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))
    have hBc : IsPreconnected B := convex_rect.isPreconnected
    have hB_calc : ∀ w ∈ B,
        tFar < ((z₀ + Complex.exp w - s i) * star (u i)).re ∧
        |((z₀ + Complex.exp w - s i) * star (u i)).im| < ε ∧
        ((z₀ + Complex.exp w - s i) * star (u i)).im =
          Real.exp w.re * Real.sin (w.im - θ i) := by
      intro w hw
      have hexp : (z₀ + Complex.exp w - s i) * star (u i) =
          (Real.exp w.re : ℂ) * Complex.exp (((w.im - θ i : ℝ) : ℂ) * I) - (‖s i - z₀‖ : ℂ) := by
        have hpart1 : (z₀ + Complex.exp w - s i) * star (u i) =
            Complex.exp w * star (u i) - (‖s i - z₀‖ : ℂ) := by
          linear_combination -star (u i) * hs_sub i - (‖s i - z₀‖ : ℂ) * huu i
        rw [hpart1, hu_eq i, Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 2; apply Complex.ext <;> simp [sub_eq_add_neg]
      rw [hexp]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
      have hcos : 1 / 2 ≤ Real.cos (w.im - θ i) := by
        have habs : |w.im - θ i| ≤ Real.pi / 3 := by
          have h1 : η ≤ Real.pi / 6 := (min_le_left _ _).trans (min_le_right _ _)
          rw [abs_le]; constructor <;> linarith [hw.2.2.1, hw.2.2.2, Real.pi_pos]
        have hle := Real.strictAntiOn_cos.antitoneOn
          (Set.mem_Icc.mpr ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩)
          (Set.mem_Icc.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩) habs
        simpa [Real.cos_abs, Real.cos_pi_div_three] using hle
      have hexp_gt : R_B < Real.exp w.re :=
        (Real.exp_log hR_B_pos).symm.trans_lt (Real.exp_lt_exp.mpr hw.1)
      have hexp_lt : Real.exp w.re < Real.exp (Real.log R_B + 1) := Real.exp_lt_exp.mpr hw.2.1
      have hsin_le : |Real.sin (w.im - θ i)| ≤ |w.im - θ i| := Real.abs_sin_le_abs
      have habs_lt : |w.im - θ i| < η := abs_lt.mpr ⟨by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩
      have hη_le : η ≤ ε / (2 * Real.exp (Real.log R_B + 1)) := min_le_right _ _
      refine ⟨?_, ?_, trivial⟩
      · have hprod : R_B / 2 < Real.exp w.re * Real.cos (w.im - θ i) := by nlinarith
        linarith [hmaxS_ge i]
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hprod : Real.exp w.re * |Real.sin (w.im - θ i)| <
            Real.exp (Real.log R_B + 1) * η := by
          calc Real.exp w.re * |Real.sin (w.im - θ i)|
              ≤ Real.exp w.re * |w.im - θ i| :=
                mul_le_mul_of_nonneg_left hsin_le (Real.exp_pos _).le
            _ < Real.exp (Real.log R_B + 1) * η :=
                mul_lt_mul'' hexp_lt habs_lt (Real.exp_pos _).le (abs_nonneg _)
        have hbound : Real.exp (Real.log R_B + 1) * η ≤ ε / 2 := by
          have hpos_e : 0 < Real.exp (Real.log R_B + 1) := Real.exp_pos _
          calc Real.exp (Real.log R_B + 1) * η
              ≤ Real.exp (Real.log R_B + 1) * (ε / (2 * Real.exp (Real.log R_B + 1))) :=
                mul_le_mul_of_nonneg_left hη_le hpos_e.le
            _ = ε / 2 := by field_simp [hpos_e.ne']
        linarith
    have hBsub_out : B ⊆ H_out := fun w hw ↦
      lt_trans (Real.log_lt_log hR_big_pos hR_B_gt) hw.1
    have hH_pull_B : IsSphericalDevMap ρ_out (H i ∘ fun w ↦ z₀ + Complex.exp w) B := by
      have hmap : MapsTo (fun w ↦ z₀ + Complex.exp w) B (coneHalfStrip (s i) (u i) ε) :=
        fun w hw ↦ ⟨lt_trans hT_far_pos (hB_calc w hw).1, (hB_calc w hw).2.1⟩
      have hdiff : DifferentiableOn ℂ (fun w ↦ z₀ + Complex.exp w) B := fun w _ ↦
        ((differentiableAt_const z₀).add Complex.differentiableAt_exp).differentiableWithinAt
      have hpb := (hcone i).2.2.1.comp_holo hBo (isOpen_coneHalfStrip (s i) (u i) ε) hdiff hmap
      have hder : ∀ w, deriv (fun t ↦ z₀ + Complex.exp t) w = Complex.exp w := fun w ↦
        ((Complex.hasDerivAt_exp w).const_add z₀).deriv
      simpa [ρ_out, hder] using hpb
    let w_top : ℂ := (Real.log R_B + 1 / 2 : ℝ) + ((θ i + η / 2 : ℝ) : ℂ) * I
    have hw_top_B : w_top ∈ B := by
      change Real.log R_B < w_top.re ∧ w_top.re < Real.log R_B + 1 ∧
        θ i - η < w_top.im ∧ w_top.im < θ i + η
      dsimp only [w_top]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
        Complex.mul_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hH_eq_Ainf_B : ∀ w ∈ B, H i (z₀ + Complex.exp w) =
        aInf i • gInf (z₀ + Complex.exp w)⁻¹ := by
      apply devMap_eqOn_of_eventuallyEq hBo hBc (fun w hw ↦ hρ_out_pos w (hBsub_out hw))
        hH_pull_B ((hF_out_inf_dev.mono hBsub_out).smul_su2 hBo (hA_inf_su2 i)) hw_top_B
      let Bpos : Set ℂ := {w : ℂ | Real.log R_B < w.re ∧ w.re < Real.log R_B + 1 ∧
        θ i < w.im ∧ w.im < θ i + η}
      have hBpos_open : IsOpen Bpos :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
            ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const)))
      have hw_top_pos : w_top ∈ Bpos := by
        change Real.log R_B < w_top.re ∧ w_top.re < Real.log R_B + 1 ∧
          θ i < w_top.im ∧ w_top.im < θ i + η
        dsimp only [w_top]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
          Complex.mul_im]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      filter_upwards [hBpos_open.mem_nhds hw_top_pos] with w hw
      have hwB : w ∈ B := ⟨hw.1, hw.2.1, by linarith [hw.2.2.1], hw.2.2.2⟩
      have hbc := hB_calc w hwB
      have him_pos : 0 < ((z₀ + Complex.exp w - s i) * star (u i)).im := by
        rw [hbc.2.2]
        have hη_le : η ≤ Real.pi / 6 := (min_le_left _ _).trans (min_le_right _ _)
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
          (by linarith [hw.2.2.1]) (by linarith [hw.2.2.2, Real.pi_pos]))
      have hmem_pos : z₀ + Complex.exp w ∈ coneHalfStripPos (s i) (u i) ε :=
        ⟨lt_trans hT_far_pos hbc.1, him_pos, (abs_lt.mp hbc.2.1).2⟩
      rw [Function.comp_apply, (hcone i).2.2.2.1 _ hmem_pos]
      have hlo_eq : sectorLo θ i = θ i := by fin_cases i <;> rfl
      have hgap := hη_lt_gap i
      rw [hlo_eq] at hgap
      exact hf_eq_Ainf i w (hBsub_out hwB) (by rw [hlo_eq]; exact hw.2.2.1)
        (by linarith [hw.2.2.2])
    -- Extend `H i z = aInf i • gInf z⁻¹` to the entire convex far half-strip `S_far`.
    have hH_eq_far : ∀ z : ℂ, tFar < ((z - s i) * star (u i)).re →
        |((z - s i) * star (u i)).im| < ε → H i z = aInf i • gInf z⁻¹ := by
      let S_far : Set ℂ := {z : ℂ | tFar < ((z - s i) * star (u i)).re ∧
        |((z - s i) * star (u i)).im| < ε}
      have hS_far_open : IsOpen S_far :=
        (isOpen_lt continuous_const (Complex.continuous_re.comp
          ((continuous_id.sub continuous_const).mul continuous_const))).inter
        (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp
          ((continuous_id.sub continuous_const).mul continuous_const))) continuous_const)
      have hS_far_conv : Convex ℝ S_far := by
        intro x hx y hy a b ha hb hab
        have haff := affine_star_smul_add (s_i := s i) (u_i := u i) (x := x) (y := y) hab
        have hre : ((a • x + b • y - s i) * star (u i)).re =
            a * ((x - s i) * star (u i)).re + b * ((y - s i) * star (u i)).re := by
          rw [haff]; simp
        have him : ((a • x + b • y - s i) * star (u i)).im =
            a * ((x - s i) * star (u i)).im + b * ((y - s i) * star (u i)).im := by
          rw [haff]; simp
        refine ⟨by rw [hre]; exact convex_combo_gt ha hb hab hx.1 hy.1, ?_⟩
        rw [him, abs_lt]
        exact ⟨convex_combo_gt ha hb hab (abs_lt.mp hx.2).1 (abs_lt.mp hy.2).1,
          convex_combo_lt ha hb hab (abs_lt.mp hx.2).2 (abs_lt.mp hy.2).2⟩
      have hS_far_sub_strip : S_far ⊆ coneHalfStrip (s i) (u i) ε :=
        fun z hz ↦ ⟨lt_trans hT_far_pos hz.1, hz.2⟩
      have hS_far_sub_out : S_far ⊆ U_out := fun z hz ↦ hfar_strip_inv i z hz.1 hz.2
      have hzt_mem : z₀ + Complex.exp w_top ∈ S_far :=
        ⟨(hB_calc w_top hw_top_B).1, (hB_calc w_top hw_top_B).2.1⟩
      obtain ⟨M_far, hM_far_su2, hM_far_eq⟩ := psu2_rigidity_onePoint hS_far_open
        hS_far_conv.isPreconnected ⟨_, hzt_mem⟩
        (fun z hz ↦ g.1.density_pos z (hstrip_avoid i z (hS_far_sub_strip hz)))
        ((hG_inv_dev.mono hS_far_sub_out).smul_su2 hS_far_open (hA_inf_su2 i))
        ((hcone i).2.2.1.mono hS_far_sub_strip)
      have hM_fix : ∀ᶠ w in 𝓝 w_top, M_far • (aInf i • gInf (z₀ + Complex.exp w)⁻¹) =
          aInf i • gInf (z₀ + Complex.exp w)⁻¹ := by
        filter_upwards [hBo.mem_nhds hw_top_B] with w hw
        have hz_far : z₀ + Complex.exp w ∈ S_far := ⟨(hB_calc w hw).1, (hB_calc w hw).2.1⟩
        rw [← hM_far_eq _ hz_far, hH_eq_Ainf_B w hw]
      have hM_id := su2_eq_id_of_smul_eqOn_devMap hBo
        ((hF_out_inf_dev.mono hBsub_out).smul_su2 hBo (hA_inf_su2 i))
        hw_top_B (hρ_out_pos _ (hBsub_out hw_top_B)) hM_far_su2 hM_fix
      intro z h1 h2
      rw [hM_far_eq z ⟨h1, h2⟩, hM_id]
    -- Compare on the lower half `B⁻` to get `(aInf (i - 1))⁻¹ * R i * aInf i = ± 1`.
    let Bneg : Set ℂ := {w : ℂ | Real.log R_B < w.re ∧ w.re < Real.log R_B + 1 ∧
      θ i - η < w.im ∧ w.im < θ i}
    have hBneg_open : IsOpen Bneg :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))
    let w_bot : ℂ := (Real.log R_B + 1 / 2 : ℝ) + ((θ i - η / 2 : ℝ) : ℂ) * I
    have hw_bot_neg : w_bot ∈ Bneg := by
      change Real.log R_B < w_bot.re ∧ w_bot.re < Real.log R_B + 1 ∧
        θ i - η < w_bot.im ∧ w_bot.im < θ i
      dsimp only [w_bot]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
        Complex.mul_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hfix_step : ∀ᶠ w in 𝓝 w_bot,
        ((aInf (i - 1))⁻¹ * R i * aInf i) • gInf (z₀ + Complex.exp w)⁻¹ =
          gInf (z₀ + Complex.exp w)⁻¹ := by
      filter_upwards [hBneg_open.mem_nhds hw_bot_neg] with w hw
      have hwB : w ∈ B := ⟨hw.1, hw.2.1, hw.2.2.1, by linarith [hw.2.2.2]⟩
      have hbc := hB_calc w hwB
      have him_neg : ((z₀ + Complex.exp w - s i) * star (u i)).im < 0 := by
        rw [hbc.2.2]
        have hη_le : η ≤ Real.pi / 6 := (min_le_left _ _).trans (min_le_right _ _)
        have hsin_neg : Real.sin (w.im - θ i) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (x := θ i - w.im)
            (by linarith [hw.2.2.2]) (by linarith [hw.2.2.1, Real.pi_pos])
          rw [show w.im - θ i = -(θ i - w.im) by ring, Real.sin_neg]; linarith
        exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin_neg
      have hmem_neg : z₀ + Complex.exp w ∈ coneHalfStripNeg (s i) (u i) ε :=
        ⟨lt_trans hT_far_pos hbc.1, (abs_lt.mp hbc.2.1).1, him_neg⟩
      have hLHS : f (z₀ + Complex.exp w) = (R i * aInf i) • gInf (z₀ + Complex.exp w)⁻¹ := by
        rw [(hcone i).2.2.2.2.1 _ hmem_neg, hH_eq_Ainf_B w hwB, mul_smul]
      have hRHS : f (z₀ + Complex.exp w) = aInf (i - 1) • gInf (z₀ + Complex.exp w)⁻¹ := by
        have hw_re : Real.log rBig < w.re := hBsub_out hwB
        have hw1 : θ i - η < w.im := hw.2.2.1
        have hw2 : w.im < θ i := hw.2.2.2
        fin_cases i <;> dsimp only at hw1 hw2
        · have hper : Complex.exp (w + 2 * Real.pi * I) = Complex.exp w := by
            rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          have h2pi_im : (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi := by simp
          have hgap3 : η < θ 0 + 2 * Real.pi - θ 3 := hη_lt_gap 3
          have hlo : sectorLo θ 3 < (w + 2 * Real.pi * I).im := by
            change θ 3 < (w + 2 * Real.pi * I).im
            rw [Complex.add_im, h2pi_im]
            have h0' : θ 0 - η < w.im := hw1
            linarith
          have hhi : (w + 2 * Real.pi * I).im < sectorHi θ 3 := by
            change (w + 2 * Real.pi * I).im < θ 0 + 2 * Real.pi
            rw [Complex.add_im, h2pi_im]
            have h0' : w.im < θ 0 := hw2
            linarith
          have hre' : Real.log rBig < (w + 2 * Real.pi * I).re := by simpa using hw_re
          have h03 : ((0 : Fin 4) - 1) = 3 := by decide
          change f (z₀ + Complex.exp w) =
            aInf ((0 : Fin 4) - 1) • gInf (z₀ + Complex.exp w)⁻¹
          rw [h03]
          simpa [hper] using hf_eq_Ainf 3 (w + 2 * Real.pi * I) hre' hlo hhi
        · have hgap0 : η < θ 1 - θ 0 := hη_lt_gap 0
          have h10 : ((1 : Fin 4) - 1) = 0 := by decide
          have h1' : θ 1 - η < w.im := hw1
          have h2' : w.im < θ 1 := hw2
          change f (z₀ + Complex.exp w) =
            aInf ((1 : Fin 4) - 1) • gInf (z₀ + Complex.exp w)⁻¹
          rw [h10]
          exact hf_eq_Ainf 0 w hw_re (by change θ 0 < w.im; linarith) h2'
        · have hgap1 : η < θ 2 - θ 1 := hη_lt_gap 1
          have h21 : ((2 : Fin 4) - 1) = 1 := by decide
          have h1' : θ 2 - η < w.im := hw1
          have h2' : w.im < θ 2 := hw2
          change f (z₀ + Complex.exp w) =
            aInf ((2 : Fin 4) - 1) • gInf (z₀ + Complex.exp w)⁻¹
          rw [h21]
          exact hf_eq_Ainf 1 w hw_re (by change θ 1 < w.im; linarith) h2'
        · have hgap2 : η < θ 3 - θ 2 := hη_lt_gap 2
          have h32 : ((3 : Fin 4) - 1) = 2 := by decide
          have h1' : θ 3 - η < w.im := hw1
          have h2' : w.im < θ 3 := hw2
          change f (z₀ + Complex.exp w) =
            aInf ((3 : Fin 4) - 1) • gInf (z₀ + Complex.exp w)⁻¹
          rw [h32]
          exact hf_eq_Ainf 2 w hw_re (by change θ 2 < w.im; linarith) h2'
      rw [mul_assoc, mul_smul, ← hLHS, hRHS, inv_smul_smul]
    have hstep_su2 : IsSU2 ((aInf (i - 1))⁻¹ * R i * aInf i) :=
      isSU2_mul (isSU2_mul (isSU2_inv (hA_inf_su2 (i - 1))) (hcone i).2.2.2.2.2.2.1.1)
        (hA_inf_su2 i)
    have hstep_id := su2_eq_id_of_smul_eqOn_devMap hH_out_open hF_out_inf_dev
      (hBsub_out ⟨hw_bot_neg.1, hw_bot_neg.2.1, hw_bot_neg.2.2.1, by linarith [hw_bot_neg.2.2.2]⟩)
      (hρ_out_pos _ (hBsub_out ⟨hw_bot_neg.1, hw_bot_neg.2.1, hw_bot_neg.2.2.1,
        by linarith [hw_bot_neg.2.2.2]⟩)) hstep_su2 hfix_step
    exact ⟨hH_eq_far, su2_eq_pm_one_of_smul_eq_id hstep_su2 hstep_id⟩
  -- Step 5: Telescope `A_inf_step` over `i = 0, 3, 2, 1` to obtain `R 0 * R 1 * R 2 * R 3 = ± 1`.
  have hR_prod : ((R 0 * R 1 * R 2 * R 3 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
      ((R 0 * R 1 * R 2 * R 3 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    have hmul_pm : ∀ {X Y : Matrix (Fin 2) (Fin 2) ℂ},
        (X = 1 ∨ X = -1) → (Y = 1 ∨ Y = -1) → X * Y = 1 ∨ X * Y = -1 := by
      intro X Y hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp
    have h1 := (hstep_and_H 1).2
    have h2 := (hstep_and_H 2).2
    have h3 := (hstep_and_H 3).2
    have h0 := (hstep_and_H 0).2
    have hcomb := hmul_pm (hmul_pm (hmul_pm h1 h2) h3) h0
    have htel :
        (((aInf 0)⁻¹ * R 1 * aInf 1 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (((aInf 1)⁻¹ * R 2 * aInf 2 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (((aInf 2)⁻¹ * R 3 * aInf 3 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (((aInf 3)⁻¹ * R 0 * aInf 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (((aInf 0)⁻¹ * (R 1 * R 2 * R 3 * R 0) * aInf 0 : GL (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
      have hg : ((aInf 0)⁻¹ * R 1 * aInf 1) * ((aInf 1)⁻¹ * R 2 * aInf 2) *
          ((aInf 2)⁻¹ * R 3 * aInf 3) * ((aInf 3)⁻¹ * R 0 * aInf 0) =
          (aInf 0)⁻¹ * (R 1 * R 2 * R 3 * R 0) * aInf 0 := by group
      simpa [Units.val_mul] using
        congrArg (fun M : GL (Fin 2) ℂ ↦ (M : Matrix (Fin 2) (Fin 2) ℂ)) hg
    have h0_fin : ((0 : Fin 4) - 1) = 3 := by decide
    have h1_fin : ((1 : Fin 4) - 1) = 0 := by decide
    have h2_fin : ((2 : Fin 4) - 1) = 1 := by decide
    have h3_fin : ((3 : Fin 4) - 1) = 2 := by decide
    rw [h0_fin, h1_fin, h2_fin, h3_fin] at hcomb
    rw [htel] at hcomb
    -- Conjugate by `R 0 * aInf 0` to turn `(aInf 0)⁻¹ * (R 1 * R 2 * R 3 * R 0) * aInf 0`
    -- into `R 0 * R 1 * R 2 * R 3`.
    let Q : GL (Fin 2) ℂ := R 0 * aInf 0
    have hcyc : R 0 * R 1 * R 2 * R 3 =
        Q * ((aInf 0)⁻¹ * (R 1 * R 2 * R 3 * R 0) * aInf 0) * Q⁻¹ := by
      simp only [Q]; group
    rw [hcyc]
    rcases hcomb with h | h
    · left
      simp only [Units.val_mul, h, Matrix.mul_one, Units.mul_inv]
    · right
      simp only [Units.val_mul, h, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Units.mul_inv]
  exact ⟨{
    z₀ := z₀
    s := s
    θ := θ
    u := u
    ε := ε
    δInf := δInf
    rBig := rBig
    tFar := tFar
    f := f
    H := H
    fLoc := fLoc
    R := R
    U := U
    r₂ := r₂
    K := K
    ρInf := ρInf
    gInf := gInf
    aInf := aInf
    s_inj := hs_inj
    support_eq := hsupp
    infty_notMem := hinf
    θ_mem := hθ_mem
    θ_strictMono := hθ_mono
    u_eq := hu_eq
    s_sub_z₀ := hs_sub
    s_dist_pos := hs_pos
    ε_pos := hε_pos
    rays_sep := hsep
    ball_avoid := hball_avoid
    halfStrip_avoid := hstrip_avoid
    halfStripPos_sub_slit := hpos_sub_slit
    halfStripNeg_sub_slit := hneg_sub_slit
    slit_avoid := hslit_avoid
    f_dev := hf_dev
    H_dev := fun i ↦ (hcone i).2.2.1
    H_eq_f_pos := fun i ↦ (hcone i).2.2.2.1
    f_eq_R_H_neg := fun i ↦ (hcone i).2.2.2.2.1
    F_loc_dev := fun i ↦ (hcone i).1
    F_loc_eq_f := fun i ↦ (hcone i).2.1
    F_loc_eq_H := fun i ↦ (hcone i).2.2.2.2.2.1
    R_traceZero := fun i ↦ (hcone i).2.2.2.2.2.2.1
    R_sq := fun i ↦ (hcone i).2.2.2.2.2.2.2.1
    F_loc_mono := fun i ↦ (hcone i).2.2.2.2.2.2.2.2.1
    U_su2 := fun i ↦ (hcone i).2.2.2.2.2.2.2.2.2.1
    U_diag := fun i ↦ ⟨(hcone i).2.2.2.2.2.2.2.2.2.2.1,
      (hcone i).2.2.2.2.2.2.2.2.2.2.2.1, (hcone i).2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    r₂_pos := fun i ↦ (hcone i).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    r₂_le := fun i ↦ (hcone i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    K_diff := fun i ↦ (hcone i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    K_ne := fun i ↦ (hcone i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    U_F_loc_eq := fun i ↦ (hcone i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    δ_inf_pos := hδ_pos
    R_big_pos := hR_big_pos
    T_far_pos := hT_far_pos
    ρ_inf_pos := hρ_inf_pos
    ρ_inf_eq := hρ_inf_eq
    G_inf_dev := hG_dev
    inv_mem_ball_inf := hinv_ball
    far_strip_inv := hfar_strip_inv
    ray_far_in_strip := hray_far
    A_inf_su2 := hA_inf_su2
    f_eq_A_inf := hf_eq_Ainf
    H_eq_A_inf := fun i ↦ (hstep_and_H i).1
    A_inf_step := fun i ↦ (hstep_and_H i).2
    R_prod := hR_prod
  }⟩

end TauCeti.RiemannSurface
