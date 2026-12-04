/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness
public import TauCeti.Analysis.PDE.Regularity.Smooth
public import TauCeti.Analysis.Sobolev.W1p.Localization
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.Sobolev.Wkp.Leibniz

import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# Interior Smoothness, Global Boundedness, and Boundary Vanishing for Weighted Elliptic Equations

- `def:wdr:scalar-elliptic-matrix` -> `EllipticPDE.scalarEllipticMatrix`
- `lem:wdr:uniformly-elliptic-scalar` -> `EllipticPDE.uniformlyEllipticOn_scalarEllipticMatrix`
- `thm:wdr:moser-global-bound` -> `EllipticPDE.exists_ae_abs_value_le_of_linear_rhs`
- `thm:wdr:interior-smooth` -> `EllipticPDE.exists_contDiffOn_and_abs_le_of_weighted_eigen`
- `thm:wdr:frontier-tendsto-zero` -> `EllipticPDE.tendsto_zero_frontier_of_defining`

For a bounded open domain `Ω ⊆ ℝ^{d+1}` (`d : ℕ`) and a smooth scalar-isotropic divergence-form
operator `-div(σ ∇u)` with `0 < λ ≤ σ(x) ≤ Λ` on `Ω`, this module proves three regularity theorems
for weak `W^{1,2}_0(Ω)` solutions with linear-growth or smooth-weight right-hand sides:

1. **Moser–Stampacchia global `L^∞` bound** (`EllipticPDE.exists_ae_abs_value_le_of_linear_rhs`):
   every `u ∈ W^{1,2}_0(Ω)` solving `∫_Ω ⟨∇v, a ∇u⟩ = ∫_Ω f v` with `|f| ≤ M_f |u|` almost
   everywhere on bounded `Ω` is essentially bounded on `Ω`, proved by finite-measure Sobolev gain of
   integrability (`W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt`) on clamped power
   truncations followed by Stampacchia's global `L^r → L^∞` estimate (`r > (d + 1) / 2`).
2. **Interior `C^∞` bootstrap** (`EllipticPDE.exists_contDiffOn_and_abs_le_of_weighted_eigen`):
   when `a = σ • 1` and `f = κ ρ u` with smooth `σ, ρ`, concentric-ball higher Sobolev bootstrap
   produces a `C^∞(Ω)` representative `g` of `u` that is uniformly bounded on `Ω`.
3. **Smooth-boundary continuous vanishing** (`EllipticPDE.tendsto_zero_frontier_of_defining`):
   at every boundary point `ξ ∈ frontier Ω` admitting a local smooth defining function `ψ` with
   `∇ψ(ξ) ≠ 0` cutting out `Ω ∩ U = {x ∈ U | 0 < ψ x}`, an explicit exponential–quadratic barrier
   combined with weak comparison on `Ω ∩ B(ξ, r₀)` forces `g(x) → 0` within `Ω` as `x → ξ`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace EllipticPDE

/-! ### Section 1: Scalar-Isotropic Elliptic Coefficient Matrices -/

section ScalarMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The scalar-isotropic matrix field `x ↦ σ(x) • 1` associated with a scalar weight
`σ : EuclideanSpace ℝ ι → ℝ`. -/
def scalarEllipticMatrix (σ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  σ x • (1 : Matrix ι ι ℝ)

omit [Fintype ι] in
/-- Definitional unfolding of `EllipticPDE.scalarEllipticMatrix`. -/
theorem scalarEllipticMatrix_def (σ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    scalarEllipticMatrix σ x = σ x • (1 : Matrix ι ι ℝ) := (rfl)

omit [Fintype ι] in
/-- Entrywise evaluation of `EllipticPDE.scalarEllipticMatrix`. -/
@[simp]
theorem scalarEllipticMatrix_apply (σ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (i j : ι) :
    scalarEllipticMatrix σ x i j = if i = j then σ x else 0 := by
  simp [scalarEllipticMatrix, Matrix.one_apply]

/-- On `EuclideanSpace ℝ ι`, the bilinear form of `scalarEllipticMatrix σ x` scales the Euclidean
inner product by `σ x`. -/
theorem matrixBilinearForm_scalarEllipticMatrix (σ : EuclideanSpace ℝ ι → ℝ)
    (x u v : EuclideanSpace ℝ ι) :
    matrixBilinearForm (scalarEllipticMatrix σ x) u v = σ x * ⟪u, v⟫_ℝ := by
  rw [scalarEllipticMatrix_def, matrixBilinearForm_smul_apply, matrixBilinearForm_apply,
    Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

omit [Fintype ι] in
/-- Any a.e.-strongly measurable scalar weight induces an a.e.-strongly measurable scalar-isotropic
matrix field. -/
theorem aestronglyMeasurable_scalarEllipticMatrix {μ : Measure (EuclideanSpace ℝ ι)}
    {σ : EuclideanSpace ℝ ι → ℝ} (hσ : AEStronglyMeasurable σ μ) :
    AEStronglyMeasurable (scalarEllipticMatrix σ) μ :=
  hσ.smul_const (1 : Matrix ι ι ℝ)

/-- Whenever `0 < lam`, `lam ≤ Lam`, and `lam ≤ σ x ≤ Lam` for all `x ∈ S`, the matrix field
`scalarEllipticMatrix σ` is uniformly elliptic on `S`. -/
theorem uniformlyEllipticOn_scalarEllipticMatrix {S : Set (EuclideanSpace ℝ ι)}
    {σ : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hσ : ∀ x ∈ S, lam ≤ σ x ∧ σ x ≤ Lam) :
    UniformlyEllipticOn S (scalarEllipticMatrix σ) lam Lam := by
  refine UniformlyEllipticOn.of_bounds hlam hle (fun {x} hx ξ ↦ ?_) (fun {x} hx u v ↦ ?_)
  · rw [scalarEllipticMatrix_def, Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, dotProduct, sq, abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_right (hσ x hx).1
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i))
  · rw [← matrixBilinearForm_apply, matrixBilinearForm_scalarEllipticMatrix]
    calc |σ x * ⟪u, v⟫_ℝ|
        = |σ x| * |⟪u, v⟫_ℝ| := abs_mul _ _
      _ ≤ Lam * (‖u‖ * ‖v‖) := by
          have hpos : 0 < σ x := hlam.trans_le (hσ x hx).1
          exact mul_le_mul ((abs_of_pos hpos).trans_le (hσ x hx).2)
            (abs_real_inner_le_norm u v) (abs_nonneg _) (hlam.le.trans hle)
      _ = Lam * ‖u‖ * ‖v‖ := by ring

end ScalarMatrix

/-! ### Section 2: Signed Power Test Functions and Moser–Stampacchia Global `L^∞` Bound -/

section MoserGlobalBound

private lemma hasDerivAt_abs_rpow_mul_self {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ r * s) ((r + 1) * |t| ^ r) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ |s| ^ r * s) =ᶠ[𝓝 t] fun s : ℝ ↦ -((-s) ^ (r + 1)) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s (hs : s < 0)
      have hpos : 0 < -s := neg_pos.mpr hs
      rw [abs_of_neg hs, Real.rpow_add hpos, Real.rpow_one]
      ring
    have hd : HasDerivAt (fun s : ℝ ↦ -((-s) ^ (r + 1))) ((r + 1) * |t| ^ r) t := by
      have hpos : 0 < -t := neg_pos.mpr ht
      have h1 := ((Real.hasDerivAt_rpow_const (x := -t) (p := r + 1) (Or.inl hpos.ne')).comp t
        (hasDerivAt_neg t)).neg
      refine h1.congr_deriv ?_
      rw [abs_of_neg ht, add_sub_cancel_right]
      ring
    exact hd.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero, abs_zero, Real.zero_rpow hr.ne', mul_zero, mul_zero]
    have hcont : Continuous (fun h : ℝ ↦ |h| ^ r) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hr.le
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ r) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hr.ne'] using hcont.tendsto 0
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, sub_zero, smul_eq_mul]
    field_simp [hh]
  · have hev : (fun s : ℝ ↦ |s| ^ r * s) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (r + 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
      rw [abs_of_pos hs, Real.rpow_add hs, Real.rpow_one]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ (r + 1)) ((r + 1) * |t| ^ r) t := by
      refine (Real.hasDerivAt_rpow_const (x := t) (p := r + 1) (Or.inl ht.ne')).congr_deriv ?_
      rw [abs_of_pos ht, add_sub_cancel_right]
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_one_abs_rpow_mul_self {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 1 (fun s : ℝ ↦ |s| ^ r * s) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_abs_rpow_mul_self hr t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s : ℝ ↦ |s| ^ r * s) = fun t : ℝ ↦ (r + 1) * |t| ^ r :=
    funext fun t ↦ (hasDerivAt_abs_rpow_mul_self hr t).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hr.le)

private lemma exists_cutoff_signed_power {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    ∃ (F : ℝ → ℝ) (K : ℝ≥0),
      ContDiff ℝ 1 F ∧ (∀ t, ‖deriv F t‖₊ ≤ K) ∧ F 0 = 0 ∧
      (∀ t, |t| ≤ M → F t = |t| ^ r * t) ∧
      (∀ t, |t| < M → deriv F t = (r + 1) * |t| ^ r) := by
  let B : ContDiffBump (0 : ℝ) := ⟨M, 2 * M, hM, by linarith⟩
  let G : ℝ → ℝ := fun s ↦ |s| ^ r * s
  let F : ℝ → ℝ := fun s ↦ B s * G s
  have hB : ContDiff ℝ 1 B := B.contDiff
  have hG : ContDiff ℝ 1 G := contDiff_one_abs_rpow_mul_self hr
  have hF : ContDiff ℝ 1 F := hB.mul hG
  have hF_supp : HasCompactSupport F := B.hasCompactSupport.mul_right
  obtain ⟨C, hC⟩ :=
    (contDiff_one_iff_deriv.mp hF).2.bounded_above_of_compact_support hF_supp.deriv
  let K : ℝ≥0 := Real.toNNReal (max C 0)
  refine ⟨F, K, hF, fun t ↦ ?_, by simp [F, G, Real.zero_rpow hr.ne'], fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right C 0), coe_nnNorm]
    exact (hC t).trans (le_max_left C 0)
  · have hmem : t ∈ closedBall (0 : ℝ) M := by simpa [Real.dist_eq] using ht
    simp [F, G, B.one_of_mem_closedBall hmem]
  · have hmem : ball (0 : ℝ) M ∈ 𝓝 t := isOpen_ball.mem_nhds (by simpa [Real.dist_eq] using ht)
    have hev : F =ᶠ[𝓝 t] G := by
      filter_upwards [hmem] with s hs
      simp [F, B.one_of_mem_closedBall (ball_subset_closedBall hs)]
    rw [hev.deriv_eq, (hasDerivAt_abs_rpow_mul_self hr t).deriv]

private lemma moser_clamp_comp_ae {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {u : W1p volume Omega 2} (hu : u ∈ w1p0Submodule volume Omega 2)
    {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    ∃ v : W1p volume Omega 2, v ∈ w1p0Submodule volume Omega 2 ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        W1p.value v x =
          |min (max (W1p.value u x) (-M)) M| ^ r *
            min (max (W1p.value u x) (-M)) M) ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        W1p.gradient v x =
          if -M < W1p.value u x ∧ W1p.value u x < M then
            ((r + 1) * |W1p.value u x| ^ r) • W1p.gradient u x
          else 0) := by
  have hp2 : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  have ha : -M ≤ 0 := neg_nonpos.mpr hM.le
  let uM : W1p volume Omega 2 := W1p.clamp hp2 ha hM.le u
  have huM0 : uM ∈ w1p0Submodule volume Omega 2 := W1p.clamp_mem_w1p0Submodule hp2 ha hM.le hu
  obtain ⟨F, K, hF, hK, hF0, hF_eq, hdF_eq⟩ := exists_cutoff_signed_power hr hM
  let vW : W1p volume Omega 2 := W1p.contDiffComp hp2 hF hK hF0 uM
  have hvW0 : vW ∈ w1p0Submodule volume Omega 2 :=
    W1p.contDiffComp_mem_w1p0Submodule hp2 hF hK hF0 huM0
  refine ⟨vW, hvW0, ?_, ?_⟩
  · filter_upwards [W1p.value_contDiffComp_ae hp2 hF hK hF0 uM,
      W1p.value_clamp_ae hp2 ha hM.le u] with x hv hcl
    rw [hv, hcl, hF_eq]
    rw [abs_le]
    exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  · filter_upwards [W1p.gradient_contDiffComp_ae hp2 hF hK hF0 uM,
      W1p.value_clamp_ae hp2 ha hM.le u,
      W1p.gradient_clamp_ae hp2 ha hM.le u] with x hg hcl hgcl
    rw [hg, hcl, hgcl]
    by_cases hlt : -M < W1p.value u x ∧ W1p.value u x < M
    · have hmid : min (max (W1p.value u x) (-M)) M = W1p.value u x := by
        rw [max_eq_left hlt.1.le, min_eq_left hlt.2.le]
      have habs : |W1p.value u x| < M := abs_lt.mpr hlt
      simp [hlt, hmid, hdF_eq _ habs]
    · simp [hlt]

private lemma abs_clamp_le_abs (t : ℝ) {M : ℝ} (_hM : 0 ≤ M) :
    |min (max t (-M)) M| ≤ |t| := by
  rw [abs_le]
  exact ⟨le_min (le_max_of_le_left (neg_abs_le t)) (by linarith [abs_nonneg t]),
    min_le_of_left_le (max_le (le_abs_self t) (by linarith [abs_nonneg t]))⟩

private lemma moser_memLp_step {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {a : EuclideanSpace ℝ (Fin (d + 1)) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {lam Lam Mf : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) a lam Lam)
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hMf : 0 ≤ Mf) {q : ℝ≥0} (hq2 : 2 < (q : ℝ)) {S : ℝ≥0}
    (hsob : ∀ w ∈ w1p0Submodule volume Omega 2,
      eLpNorm (W1p.value w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) ≤
        S * ‖W1p.gradient w‖ₑ)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_meas : AEStronglyMeasurable f
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    {u : W1p volume Omega 2} (hu : u ∈ w1p0Submodule volume Omega 2)
    (hf_le : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |f x| ≤ Mf * |W1p.value u x|)
    (hu_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 u v.1 = ∫ x in Omega, f x * W1p.value v.1 x)
    {p : ℝ} (hp : 2 < p)
    (hu_p : MemLp (W1p.value u) (ENNReal.ofReal p)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    MemLp (W1p.value u) (ENNReal.ofReal (p * ((q : ℝ) / 2)))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  let Ωs : Set (EuclideanSpace ℝ (Fin (d + 1))) := (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let μ := volume.restrict Ωs
  have hlam : 0 < lam := ha.pos
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < (q : ℝ) := by linarith
  have hq_ne : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq0.ne'
  have hpq_pos : 0 < p * ((q : ℝ) / 2) := mul_pos hp0 (half_pos hq0)
  have hp_int : Integrable (fun x ↦ |W1p.value u x| ^ p) μ := by
    have hm := hu_p.norm_rpow_div (ENNReal.ofReal p)
    rw [ENNReal.div_self (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top] at hm
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using memLp_one_iff_integrable.mp hm
  let I_p : ℝ := ∫ x, |W1p.value u x| ^ p ∂μ
  have hp1 : 0 < p - 1 := by linarith
  let c_ell : ℝ := 4 * lam * (p - 1) / p ^ 2
  have hc_ell : 0 < c_ell := by dsimp only [c_ell]; positivity
  let C_grad : ℝ := Real.sqrt (Mf * I_p / c_ell)
  have hM_bound : ∀ k : ℕ,
      ∫⁻ x, ‖min (max (W1p.value u x) (-(k + 1 : ℝ))) (k + 1 : ℝ)‖ₑ ^ (p * ((q : ℝ) / 2)) ∂μ ≤
        ((S : ℝ≥0∞) * ENNReal.ofReal C_grad) ^ (q : ℝ) := by
    intro k
    let M : ℝ := (k : ℝ) + 1
    have hM : 0 < M := by dsimp only [M]; positivity
    obtain ⟨vW, hv0, hv_val, hv_grad⟩ := moser_clamp_comp_ae hu (r := p - 2) (by linarith) hM
    obtain ⟨wW, hw0, hw_val, hw_grad⟩ := moser_clamp_comp_ae hu (r := p / 2 - 1) (by linarith) hM
    have ha_mem : ∀ᵐ x ∂μ, x ∈ Ωs := ae_restrict_mem Omega.isOpen.measurableSet
    have hpt_grad : ∀ᵐ x ∂μ,
        c_ell * ‖W1p.gradient wW x‖ ^ 2 ≤
          matrixBilinearForm (a x) (W1p.gradient vW x) (W1p.gradient u x) := by
      filter_upwards [hv_grad, hw_grad, ha_mem] with x hvg hwg hxΩ
      rw [hvg, hwg]
      split_ifs with hlt
      · have hr1_nn : 0 ≤ (p / 2 - 1 + 1) * |W1p.value u x| ^ (p / 2 - 1) :=
          mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
        rw [norm_smul, Real.norm_of_nonneg hr1_nn, mul_pow,
          (matrixBilinearForm (a x)).map_smul]
        simp only [smul_apply, smul_eq_mul]
        have hlow : lam * ‖W1p.gradient u x‖ ^ 2 ≤
            matrixBilinearForm (a x) (W1p.gradient u x) (W1p.gradient u x) := by
          simpa only [matrixBilinearForm_self] using ha.lower_bound hxΩ (W1p.gradient u x)
        have hpow_eq : (|W1p.value u x| ^ (p / 2 - 1)) ^ 2 = |W1p.value u x| ^ (p - 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; push_cast; ring
        have hcoeff_eq : c_ell * ((p / 2 - 1 + 1) ^ 2 * (|W1p.value u x| ^ (p / 2 - 1)) ^ 2) =
            (p - 2 + 1) * |W1p.value u x| ^ (p - 2) * lam := by
          rw [hpow_eq]; dsimp only [c_ell]; field_simp; ring
        calc c_ell * (((p / 2 - 1 + 1) * |W1p.value u x| ^ (p / 2 - 1)) ^ 2 *
                ‖W1p.gradient u x‖ ^ 2)
            = (p - 2 + 1) * |W1p.value u x| ^ (p - 2) * (lam * ‖W1p.gradient u x‖ ^ 2) := by
                rw [mul_pow, ← mul_assoc, hcoeff_eq]; ring
          _ ≤ (p - 2 + 1) * |W1p.value u x| ^ (p - 2) *
                matrixBilinearForm (a x) (W1p.gradient u x) (W1p.gradient u x) :=
              mul_le_mul_of_nonneg_left hlow (by positivity)
      · simp
    have hpt_rhs_abs : ∀ᵐ x ∂μ,
        ‖f x * W1p.value vW x‖ ≤ Mf * |W1p.value u x| ^ p := by
      filter_upwards [hf_le, hv_val] with x hfx hvx
      rw [Real.norm_eq_abs, abs_mul]
      calc |f x| * |W1p.value vW x|
          ≤ (Mf * |W1p.value u x|) * |W1p.value vW x| :=
            mul_le_mul_of_nonneg_right hfx (abs_nonneg _)
        _ ≤ (Mf * |W1p.value u x|) * |W1p.value u x| ^ (p - 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hvx, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            let c := |min (max (W1p.value u x) (-M)) M|
            have hc_le : c ≤ |W1p.value u x| := abs_clamp_le_abs _ hM.le
            have hc_pow : c ^ (p - 2) * c ≤ c ^ (p - 1) := by
              rcases eq_or_lt_of_le (abs_nonneg (min (max (W1p.value u x) (-M)) M)) with h0 | hc0
              · simp [c, ← h0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
              · rw [← Real.rpow_add_one hc0.ne', show p - 2 + 1 = p - 1 by ring]
            exact hc_pow.trans (Real.rpow_le_rpow (abs_nonneg _) hc_le (by linarith))
        _ = Mf * |W1p.value u x| ^ p := by
            rcases eq_or_lt_of_le (abs_nonneg (W1p.value u x)) with h0 | hu0
            · simp [← h0, Real.zero_rpow hp0.ne']
            · rw [mul_assoc, ← Real.rpow_one_add' hu0.le (by linarith),
                show 1 + (p - 1) = p by ring]
    have hint_lhs : Integrable (fun x ↦ c_ell * ‖W1p.gradient wW x‖ ^ 2) μ :=
      ((Lp.memLp (W1p.gradient wW)).integrable_norm_pow two_ne_zero).const_mul c_ell
    have hint_bilin : Integrable
        (fun x ↦ matrixBilinearForm (a x) (W1p.gradient vW x) (W1p.gradient u x)) μ := by
      have h_int := ha.integrable_energyIntegrand_jetField (b := 0) (c := 0) (beta := 0)
        (gamma := 0) ha_meas aestronglyMeasurable_const aestronglyMeasurable_const
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) u vW
      refine h_int.congr (ae_of_all _ fun x ↦ ?_)
      simp [energyIntegrand_apply, jetField_apply]
    have hint_rhs : Integrable (fun x ↦ f x * W1p.value vW x) μ :=
      (hp_int.const_mul Mf).mono' (hf_meas.mul (Lp.aestronglyMeasurable _)) hpt_rhs_abs
    have hgrad_int_le : c_ell * ‖W1p.gradient wW‖ ^ 2 ≤ Mf * I_p := by
      have hnorm_sq : ∫ x, ‖W1p.gradient wW x‖ ^ 2 ∂μ = ‖W1p.gradient wW‖ ^ 2 := by
        simpa [jetField_apply] using integral_norm_jetField_snd_sq_eq_norm_gradient_sq wW
      calc c_ell * ‖W1p.gradient wW‖ ^ 2
          = ∫ x, c_ell * ‖W1p.gradient wW x‖ ^ 2 ∂μ := by rw [integral_const_mul, hnorm_sq]
        _ ≤ ∫ x, matrixBilinearForm (a x) (W1p.gradient vW x) (W1p.gradient u x) ∂μ :=
            integral_mono_ae hint_lhs hint_bilin hpt_grad
        _ = energyFormH1 a 0 0 u vW := (energyFormH1_zero_zero_eq_setIntegral a u vW).symm
        _ = ∫ x, f x * W1p.value vW x ∂μ := hu_eq ⟨vW, hv0⟩
        _ ≤ ∫ x, Mf * |W1p.value u x| ^ p ∂μ :=
            integral_mono_ae hint_rhs (hp_int.const_mul Mf)
              (hpt_rhs_abs.mono fun x hx ↦ (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hx))
        _ = Mf * I_p := integral_const_mul Mf _
    have hgrad_le : ‖W1p.gradient wW‖ ≤ C_grad :=
      Real.le_sqrt_of_sq_le ((le_div_iff₀' hc_ell).mpr hgrad_int_le)
    have henorm_le : ‖W1p.gradient wW‖ₑ ≤ ENNReal.ofReal C_grad := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hgrad_le
    have hsob_w : eLpNorm (W1p.value wW) q μ ≤ (S : ℝ≥0∞) * ENNReal.ofReal C_grad :=
      (hsob wW hw0).trans (by gcongr)
    have hlint : ∫⁻ x, ‖W1p.value wW x‖ₑ ^ (q : ℝ) ∂μ ≤
        ((S : ℝ≥0∞) * ENNReal.ofReal C_grad) ^ (q : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.coe_ne_top
        (Lp.aestronglyMeasurable _), ENNReal.coe_toReal] at hsob_w
      have hrp := ENNReal.rpow_le_rpow hsob_w hq0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hrp
    refine le_trans (le_of_eq ?_) hlint
    refine lintegral_congr_ae (hw_val.mono fun x hwx ↦ ?_)
    dsimp only
    let c := |min (max (W1p.value u x) (-M)) M|
    have hnorm_w : ‖W1p.value wW x‖ = c ^ (p / 2) := by
      rw [hwx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rcases eq_or_lt_of_le (abs_nonneg (min (max (W1p.value u x) (-M)) M)) with h0 | hc0
      · simp [c, ← h0, Real.zero_rpow (half_pos hp0).ne']
      · rw [← Real.rpow_add_one hc0.ne', show p / 2 - 1 + 1 = p / 2 by ring]
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, hnorm_w]
    dsimp only [c, M]
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (half_pos hp0).le,
      ← ENNReal.rpow_mul, show p / 2 * (q : ℝ) = p * ((q : ℝ) / 2) by ring]
  have hmeas_k : ∀ k : ℕ, AEMeasurable
      (fun x ↦ ‖min (max (W1p.value u x) (-(k + 1 : ℝ))) (k + 1 : ℝ)‖ₑ ^
        (p * ((q : ℝ) / 2))) μ := fun k ↦
    ((((Lp.aestronglyMeasurable (W1p.value u)).aemeasurable.max aemeasurable_const).min
      aemeasurable_const).eNorm).pow_const _
  have hlim_eq : ∀ x,
      liminf (fun k : ℕ ↦
        ‖min (max (W1p.value u x) (-(k + 1 : ℝ))) (k + 1 : ℝ)‖ₑ ^ (p * ((q : ℝ) / 2))) atTop =
      ‖W1p.value u x‖ₑ ^ (p * ((q : ℝ) / 2)) := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt |W1p.value u x|
    refine Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hlt : |W1p.value u x| < (k : ℝ) + 1 :=
      hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
    obtain ⟨h1, h2⟩ := abs_lt.mp hlt
    rw [max_eq_left h1.le, min_eq_left h2.le]
  have hlint_u : ∫⁻ x, ‖W1p.value u x‖ₑ ^ (p * ((q : ℝ) / 2)) ∂μ ≤
      ((S : ℝ≥0∞) * ENNReal.ofReal C_grad) ^ (q : ℝ) := by
    simp_rw [← hlim_eq]
    exact (lintegral_liminf_le' hmeas_k).trans (liminf_le_of_frequently_le'
      (Frequently.of_forall hM_bound))
  have hfin_rhs : ((S : ℝ≥0∞) * ENNReal.ofReal C_grad) ^ (q : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hq0.le
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpq_pos).ne'
    ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal hpq_pos.le]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpq_pos.le)
    (hlint_u.trans_lt hfin_rhs).ne

private lemma memLp_congr_exp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {p₁ p₂ : ℝ≥0∞} (hp : p₁ = p₂) (hg : MemLp g p₁ μ) : MemLp g p₂ μ :=
  hp ▸ hg

private lemma exists_sobolev_gain_two {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hvol_ne_top : volume (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) ≠ ⊤) :
    ∃ (q : ℝ≥0) (S : ℝ≥0), 2 < (q : ℝ) ∧
      ∀ w ∈ w1p0Submodule volume Omega 2,
        eLpNorm (W1p.value w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) ≤
          S * ‖W1p.gradient w‖ₑ := by
  let N : ℝ := (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ)
  have hN_ge : 1 ≤ N := by simp [N]
  let δ : ℝ := (4 * N)⁻¹
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδN : δ < N⁻¹ := by
    dsimp only [δ]
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    linarith
  have hhalf_sub : 0 < (2 : ℝ)⁻¹ - δ := by
    have : δ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    linarith
  let q : ℝ≥0 := Real.toNNReal ((2 : ℝ)⁻¹ - δ)⁻¹
  have hq_val : (q : ℝ) = ((2 : ℝ)⁻¹ - δ)⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr hhalf_sub.le)
  have hq2 : 2 < (q : ℝ) := by
    rw [hq_val]
    exact (lt_inv_comm₀ (by norm_num) hhalf_sub).mpr (by linarith)
  have hpq : (2 : ℝ≥0∞) ≤ q := by exact_mod_cast hq2.le
  obtain ⟨S_inf, hS_ne, hS⟩ : ∃ S_inf : ℝ≥0∞, S_inf ≠ ⊤ ∧
      ∀ w ∈ w1p0Submodule volume Omega 2,
        eLpNorm (W1p.value w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) q
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) ≤
          S_inf * ‖W1p.gradient w‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hδN.le) hvol_ne_top),
     fun w hw ↦ W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
       ENNReal.ofNat_ne_top hvol_ne_top hpq
       (by rw [ENNReal.toReal_ofNat, hq_val, inv_inv]; ring) hδN hw⟩
  exact ⟨q, S_inf.toNNReal, hq2, fun w hw ↦ by
    rw [ENNReal.coe_toNNReal hS_ne]
    exact hS w hw⟩

/-- **Moser–Stampacchia global `L^∞` bound for linear-growth weak Dirichlet equations.**
On a bounded open set `Ω ⊆ ℝ^{d+1}`, every `u ∈ W^{1,2}_0(Ω)` solving
`∫_Ω ⟨∇v, a ∇u⟩ = ∫_Ω f v` with uniformly elliptic `a` and `|f| ≤ M_f |u|` almost everywhere on `Ω`
is essentially bounded on `Ω`. -/
theorem exists_ae_abs_value_le_of_linear_rhs {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {a : EuclideanSpace ℝ (Fin (d + 1)) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {lam Lam Mf : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) a lam Lam)
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hMf : 0 ≤ Mf) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_meas : AEStronglyMeasurable f
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    {u : W1p0 volume Omega 2}
    (hf_le : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      |f x| ≤ Mf * |W1p.value u.1 x|)
    (hu_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 u.1 v.1 = ∫ x in Omega, f x * W1p.value v.1 x) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        |W1p.value u.1 x| ≤ B := by
  let Ωs : Set (EuclideanSpace ℝ (Fin (d + 1))) := (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let μ := volume.restrict Ωs
  have hvol_ne_top : volume Ωs ≠ ⊤ := hOmega.measure_lt_top.ne
  obtain ⟨q, S, hq2, hsob⟩ := exists_sobolev_gain_two hvol_ne_top
  have hu_q0 : MemLp (W1p.value u.1) (ENNReal.ofReal (q : ℝ)) μ :=
    memLp_congr_exp ENNReal.ofReal_coe_nnreal.symm
      ((hsob u.1 u.2).trans_lt (ENNReal.mul_lt_top ENNReal.coe_ne_top.lt_top eNorm_lt_top))
  let θ : ℝ := (q : ℝ) / 2
  have hθ_gt : 1 < θ := by dsimp only [θ]; linarith
  have hiter : ∀ m : ℕ, 2 < (q : ℝ) * θ ^ m ∧
      MemLp (W1p.value u.1) (ENNReal.ofReal ((q : ℝ) * θ ^ m)) μ := by
    intro m
    induction m with
    | zero =>
      exact ⟨by simpa only [pow_zero, mul_one] using hq2,
        memLp_congr_exp (by rw [pow_zero, mul_one]) hu_q0⟩
    | succ m ih =>
      have hgt : 2 < (q : ℝ) * θ ^ (m + 1) := by
        rw [pow_succ, ← mul_assoc]
        calc (2 : ℝ) < (q : ℝ) * θ ^ m := ih.1
          _ ≤ (q : ℝ) * θ ^ m * 1 := by ring_nf; rfl
          _ < (q : ℝ) * θ ^ m * θ := mul_lt_mul_of_pos_left hθ_gt (by linarith)
      refine ⟨hgt, memLp_congr_exp (by rw [pow_succ, ← mul_assoc]) ?_⟩
      exact moser_memLp_step ha ha_meas hMf hq2 hsob hf_meas u.2 hf_le hu_eq ih.1 ih.2
  obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hθ_gt).const_mul_atTop' (by linarith : 0 < (q : ℝ))))
    ((d + 1 : ℝ) + 1)
  let r : ℝ≥0 := Real.toNNReal ((q : ℝ) * θ ^ m)
  have hr_val : (r : ℝ) = (q : ℝ) * θ ^ m :=
    Real.coe_toNNReal _ (by linarith [(hiter m).1])
  have hr1 : (1 : ℝ≥0) < r := by
    rw [← NNReal.coe_lt_coe, hr_val]; push_cast; linarith [(hiter m).1]
  have hrn : (Fintype.card (Fin (d + 1)) : ℝ) < 2 * (r : ℝ) := by
    have hm_gt : (d + 1 : ℝ) < (q : ℝ) * θ ^ m := by linarith [hm m le_rfl]
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, hr_val]
    linarith [(hiter m).1]
  have hu_r : MemLp (W1p.value u.1) r μ :=
    memLp_congr_exp (by rw [← hr_val, ENNReal.ofReal_coe_nnreal]) (hiter m).2
  have hf_r : MemLp f r μ := by
    have hnorm_rhs (t : ℝ) : Mf * |t| = ‖Mf * ‖t‖‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hMf, abs_abs]
    refine MemLp.of_le (hu_r.norm.const_mul Mf) hf_meas ?_
    filter_upwards [hf_le] with x hx
    exact (Real.norm_eq_abs (f x)).trans_le (hx.trans_eq (hnorm_rhs _))
  obtain ⟨C_st, _, hstamp⟩ := exists_ae_abs_value_le_mul_div_mul_rpow (mu := volume) hr1 hrn
  have hae := hstamp (u := u) (c := 0) (gamma := 0) hvol_ne_top ha ha_meas aestronglyMeasurable_zero
    (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]) (fun _ _ ↦ le_rfl) hf_r hu_eq
  let B₀ : ℝ := C_st * (eLpNorm f r μ).toReal / lam *
    volume.real Ωs ^ (2 / (Fintype.card (Fin (d + 1)) : ℝ) - (r : ℝ)⁻¹)
  exact ⟨max B₀ 0, le_max_right _ _, hae.mono fun x hx ↦ hx.trans (le_max_left _ _)⟩

end MoserGlobalBound

/-! ### Section 3: Interior `C^∞` Bootstrap and Uniform Pointwise Bound -/

section InteriorSmoothBootstrap

private lemma le_of_continuousOn_of_ae_le {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {h₁ h₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hh₁ : ContinuousOn h₁ Omega) (hh₂ : ContinuousOn h₂ Omega)
    (hae : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), h₁ x ≤ h₂ x) :
    ∀ x ∈ Omega, h₁ x ≤ h₂ x := by
  intro x₀ hx₀
  by_contra hgt
  have hlt : h₂ x₀ < h₁ x₀ := not_le.mp hgt
  let S : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    {x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) | 0 < h₁ x - h₂ x}
  have hS_open : IsOpen S :=
    (hh₁.sub hh₂).isOpen_inter_preimage Omega.isOpen isOpen_Ioi
  have hpos : 0 < volume S := hS_open.measure_pos volume ⟨x₀, hx₀, sub_pos.mpr hlt⟩
  have hzero : volume S = 0 := by
    have hsub : S ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) := fun _ hx ↦ hx.1
    rw [← Measure.restrict_eq_self volume hsub]
    exact measure_mono_null (fun x hx ↦ (sub_pos.mp hx.2).not_ge) (ae_iff.mp hae)
  exact hpos.ne' hzero

private lemma abs_le_of_continuousOn_of_ae_le {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {B : ℝ}
    (hg : ContinuousOn g Omega)
    (hae : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), |g x| ≤ B) :
    ∀ x ∈ Omega, |g x| ≤ B :=
  le_of_continuousOn_of_ae_le (continuous_abs.comp_continuousOn hg) continuousOn_const hae

private lemma exists_wkp_concentric_ball {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {a : EuclideanSpace ℝ (Fin (d + 1)) → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {W : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {lam Lam : ℝ}
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) a lam Lam)
    (ha_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ a x i j))
    (hW_cd : ContDiff ℝ ∞ W)
    {u : W1p volume Omega 2}
    (hu_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 u v.1 = ∫ x in Omega, (W x * W1p.value u x) * W1p.value v.1 x)
    {x₀ : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ}
    (hRΩ : closedBall x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∀ (m : ℕ) {r : ℝ}, 0 < r → r < R →
      let B_r : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball x₀ r, isOpen_ball⟩
      ∃ U : Wkp volume B_r 2 m,
        (Wkp.value m U : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
          volume.restrict (B_r : Set (EuclideanSpace ℝ (Fin (d + 1))))] W1p.value u := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r hr hrR B_r
    have hBΩ : B_r ≤ Omega := fun y hy ↦
      hRΩ (ball_subset_closedBall (ball_subset_ball hrR.le hy))
    match m with
    | 0 =>
        refine ⟨W1p.value (W1p.restrictL hBΩ u), ?_⟩
        rw [Wkp.value_zero]; exact W1p.value_restrictL_ae hBΩ u
    | 1 =>
        let U₁ : Wkp volume B_r 2 1 := W1p.restrictL hBΩ u
        refine ⟨U₁, ?_⟩
        rw [Wkp.value_one U₁]; exact W1p.value_restrictL_ae hBΩ u
    | k + 2 =>
        let r' : ℝ := (r + R) / 2
        have hr'_pos : 0 < r' := by dsimp only [r']; linarith
        have hr_lt : r < r' := by dsimp only [r']; linarith
        have hr'_lt : r' < R := by dsimp only [r']; linarith
        let B' : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball x₀ r', isOpen_ball⟩
        have hB'Ω : B' ≤ Omega := fun y hy ↦
          hRΩ (ball_subset_closedBall (ball_subset_ball hr'_lt.le hy))
        have hcpB' : IsCompact (closure (B' : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
          (isCompact_closedBall x₀ r').of_isClosed_subset isClosed_closure
            closure_ball_subset_closedBall
        obtain ⟨Uk, hUk⟩ := ih k (Nat.lt_add_of_pos_right two_pos) hr'_pos hr'_lt
        obtain ⟨RHS, hRHS⟩ := Wkp.exists_value_ae_eq_mul_of_contDiffOn uniqueDiffOn_univ hcpB'
          (subset_univ _) k hW_cd.contDiffOn Uk
        have hRHS_ae : (Wkp.value k RHS : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
            volume.restrict (B' : Set (EuclideanSpace ℝ (Fin (d + 1))))]
            fun y ↦ W y * W1p.value u y := by
          filter_upwards [hRHS, hUk] with y hy1 hy2
          rw [hy1, hy2]
        have huB' : ∀ v : W1p0 volume B' 2,
            energyFormH1 a 0 0 (W1p.restrictL hB'Ω u) v.1 =
              ∫ y in B', Wkp.value k RHS y * W1p.value v.1 y := fun v ↦ by
          rw [energyFormH1_restrictL_eq_setIntegral hB'Ω hu_eq v]
          refine integral_congr_ae ?_
          filter_upwards [hRHS_ae] with y hy
          rw [hy]
        have hB_cl : closure (B_r : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ B' :=
          closure_ball_subset_closedBall.trans (closedBall_subset_ball hr_lt)
        have hB_cp : IsCompact (closure (B_r : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
          (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure
            closure_ball_subset_closedBall
        have hB'Ω_sub : (B' : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
            (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
          SetLike.coe_subset_coe.mpr hB'Ω
        obtain ⟨U, hU⟩ :=
          (ha_ell.mono_set hB'Ω_sub).exists_value_eq_value_restrictL_of_contDiffOn
            (fun i j ↦ (ha_cd i j).contDiffOn) contDiffOn_const contDiffOn_const k huB' hB_cp hB_cl
        refine ⟨U, ?_⟩
        rw [hU]
        exact (W1p.value_restrictL_ae _ _).trans (ae_restrict_of_ae_restrict_of_subset
          (subset_closure.trans hB_cl) (W1p.value_restrictL_ae hB'Ω u))

/-- **Interior `C^∞` regularity and global uniform bound for weighted eigenfunctions.**
On a bounded open domain `Ω ⊆ ℝ^{d+1}`, if `σ, ρ ∈ C^∞(ℝ^{d+1})` with `0 < lam ≤ σ ≤ Lam` and
`|ρ| ≤ R₀` on `Ω`, then every `u ∈ W^{1,2}_0(Ω)` solving
`energyFormH1 (scalarEllipticMatrix σ) 0 0 u v = ∫_Ω (κ ρ u) v` admits a smooth representative
`g ∈ C^∞(Ω)` agreeing almost everywhere with `u` on `Ω` and uniformly bounded on `Ω`. -/
theorem exists_contDiffOn_and_abs_le_of_weighted_eigen {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {σ ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {lam Lam R₀ κ : ℝ}
    (hσ_cd : ContDiff ℝ ∞ σ) (hρ_cd : ContDiff ℝ ∞ ρ)
    (hlam : 0 < lam) (hle : lam ≤ Lam) (hR₀ : 0 ≤ R₀)
    (hσ_bds : ∀ x ∈ Omega, lam ≤ σ x ∧ σ x ≤ Lam)
    (hρ_bds : ∀ x ∈ Omega, |ρ x| ≤ R₀)
    {u : W1p0 volume Omega 2}
    (hu_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (scalarEllipticMatrix σ) 0 0 u.1 v.1 =
        ∫ x in Omega, (κ * ρ x * W1p.value u.1 x) * W1p.value v.1 x) :
    ∃ (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (B : ℝ),
      0 ≤ B ∧ ContDiffOn ℝ ∞ g Omega ∧
      (W1p.value u.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))] g ∧
      ∀ x ∈ Omega, |g x| ≤ B := by
  let Ωs : Set (EuclideanSpace ℝ (Fin (d + 1))) := (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let a := scalarEllipticMatrix σ
  have ha_ell : UniformlyEllipticOn Ωs a lam Lam :=
    uniformlyEllipticOn_scalarEllipticMatrix hlam hle hσ_bds
  have ha_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ a x i j) := fun i j ↦ by
    by_cases hij : i = j <;> simp [a, hij, hσ_cd, contDiff_const]
  have ha_meas : AEStronglyMeasurable a (volume.restrict Ωs) :=
    aestronglyMeasurable_scalarEllipticMatrix hσ_cd.continuous.aestronglyMeasurable
  let W : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ κ * ρ x
  have hW_cd : ContDiff ℝ ∞ W := contDiff_const.mul hρ_cd
  let f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ W x * W1p.value u.1 x
  have hf_meas : AEStronglyMeasurable f (volume.restrict Ωs) :=
    hW_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hf_le : ∀ᵐ x ∂volume.restrict Ωs, |f x| ≤ (|κ| * R₀) * |W1p.value u.1 x| := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hxΩ
    dsimp only [f, W]
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hρ_bds x hxΩ) (abs_nonneg κ)) (abs_nonneg _)
  have hu_eq' : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 u.1 v.1 = ∫ x in Omega, f x * W1p.value v.1 x := fun v ↦ by
    simpa only [a, f, W, mul_assoc] using hu_eq v
  obtain ⟨B, hB_nn, hB_ae⟩ := exists_ae_abs_value_le_of_linear_rhs hOmega ha_ell
    ha_meas (mul_nonneg (abs_nonneg κ) hR₀) hf_meas hf_le hu_eq'
  have hsmooth : ∃ g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ, ContDiffOn ℝ ∞ g Omega ∧
      (W1p.value u.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict Ωs] g := by
    refine exists_contDiffOn_ae_eq_of_locally fun x₀ hx₀ ↦ ?_
    obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.mp (Omega.isOpen.mem_nhds hx₀)
    let B₀ : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball x₀ (R / 2), isOpen_ball⟩
    obtain ⟨g, hg, hug⟩ := exists_contDiffOn_ae_eq_of_forall_wkp (Omega := B₀) fun m ↦
      exists_wkp_concentric_ball ha_ell ha_cd hW_cd hu_eq' hRΩ m (half_pos hR) (half_lt_self hR)
    exact ⟨B₀, isOpen_ball.mem_nhds (mem_ball_self (half_pos hR)), g, hg, hug⟩
  obtain ⟨g, hg, hug⟩ := hsmooth
  have hg_ae_le : ∀ᵐ x ∂volume.restrict Ωs, |g x| ≤ B := by
    filter_upwards [hB_ae, hug] with x hx hux
    rwa [← hux]
  exact ⟨g, B, hB_nn, hg, hug, abs_le_of_continuousOn_of_ae_le hg.continuousOn hg_ae_le⟩

end InteriorSmoothBootstrap

/-! ### Section 4: Exponential–Quadratic Barrier and Smooth-Boundary Vanishing -/

section SmoothBoundaryBarrier

private lemma value_posPart_ae {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} (u : W1p volume Omega 2) :
    (W1p.value (W1p.posPart ENNReal.ofNat_ne_top u) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦ max (W1p.value u x) 0 := by
  rw [W1p.value_posPart]
  exact Lp.coeFn_posPart (W1p.value u)

private lemma value_sub_ae {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} (u w : W1p volume Omega 2) :
    (W1p.value (u - w) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun x ↦ W1p.value u x - W1p.value w x := by
  have hsub : W1p.value (u - w) = W1p.value u - W1p.value w := by
    simp only [← W1p.valueL_apply, map_sub]
  rw [hsub]
  exact Lp.coeFn_sub (W1p.value u) (W1p.value w)

private lemma posPart_sub_mem_w1p0Submodule_of_ae_nonneg {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {u w : W1p volume Omega 2}
    (hu : u ∈ w1p0Submodule volume Omega 2)
    (hw : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      0 ≤ W1p.value w x) :
    W1p.posPart ENNReal.ofNat_ne_top (u - w) ∈ w1p0Submodule volume Omega 2 := by
  have hp2 : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  let T : W1p volume Omega 2 → W1p volume Omega 2 := fun z ↦ W1p.posPart hp2 (z - w)
  have hT_cont : Continuous T :=
    (W1p.continuous_posPart hp2).comp (continuous_id.sub continuous_const)
  refine w1p0Submodule_subset_of_isClosed
    ((w1p0Submodule volume Omega 2).isClosed.preimage hT_cont) (fun φ ↦ ?_) hu
  apply W1p.mem_w1p0Submodule_of_isCompact hp2 φ.hasCompactSupport φ.tsupport_subset
  filter_upwards [value_posPart_ae (W1p.ofTestFunctionₗ volume Omega 2 φ - w),
    value_sub_ae (W1p.ofTestFunctionₗ volume Omega 2 φ) w,
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ, hw] with x hpos hsub hφ hwx hxK
  dsimp only [T]
  rw [hpos, hsub, hφ, image_eq_zero_of_notMem_tsupport hxK,
    zero_sub, max_eq_right (neg_nonpos.mpr hwx)]

private lemma posPart_sub_restrictL_eq {d : ℕ}
    {Omega V : Opens (EuclideanSpace ℝ (Fin (d + 1)))} (hV : V ≤ Omega)
    (u wΩ : W1p volume Omega 2) (wV : W1p volume V 2)
    {w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hwΩ : W1p.value wΩ =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))] w)
    (hwV : W1p.value wV =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin (d + 1))))] w) :
    W1p.posPart ENNReal.ofNat_ne_top (W1p.restrictL hV u - wV) =
      W1p.restrictL hV (W1p.posPart ENNReal.ofNat_ne_top (u - wΩ)) := by
  have hsub : (V : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ Omega :=
    SetLike.coe_subset_coe.mpr hV
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_posPart_ae (W1p.restrictL hV u - wV),
    value_sub_ae (W1p.restrictL hV u) wV,
    W1p.value_restrictL_ae hV u, hwV,
    W1p.value_restrictL_ae hV (W1p.posPart ENNReal.ofNat_ne_top (u - wΩ)),
    ae_restrict_of_ae_restrict_of_subset hsub (value_posPart_ae (u - wΩ)),
    ae_restrict_of_ae_restrict_of_subset hsub (value_sub_ae u wΩ),
    ae_restrict_of_ae_restrict_of_subset hsub hwΩ]
    with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

private lemma continuous_divMatrixGradient_scalar {d : ℕ}
    {σ w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hw : ContDiff ℝ ∞ w) :
    Continuous (divMatrixGradient (scalarEllipticMatrix σ) w) := by
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  have hgrad : ContDiff ℝ ∞ (∇ w) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.comp (hw.fderiv_right (by simp))
  have hdef : divMatrixGradient (scalarEllipticMatrix σ) w = fun x ↦
      ∑ i, lineDeriv ℝ
        (fun y ↦ matrixBilinearForm (scalarEllipticMatrix σ y) (b i) (∇ w y)) x (b i) :=
    funext fun x ↦ divMatrixGradient_def _ _ x
  rw [hdef, ← continuousOn_univ]
  refine continuousOn_finsetSum _ fun i _ ↦ ?_
  let q : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun y ↦ matrixBilinearForm (scalarEllipticMatrix σ y) (b i) (∇ w y)
  have hq : ContDiff ℝ ∞ q := by
    have hq_eq : q = fun y ↦ σ y * ⟪b i, ∇ w y⟫_ℝ := by
      funext y; simp only [q, matrixBilinearForm_scalarEllipticMatrix]
    rw [hq_eq]
    exact hσ.mul (contDiff_const.inner ℝ hgrad)
  have hq_eq_fd : (fun x ↦ lineDeriv ℝ q x (b i)) = fun x ↦ fderiv ℝ q x (b i) :=
    funext fun x ↦ (hq.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [hq_eq_fd]
  exact ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn

private lemma divMatrixGradient_add_smul {d : ℕ}
    {σ q e : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hq : ContDiff ℝ ∞ q) (he : ContDiff ℝ ∞ e) (A : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    divMatrixGradient (scalarEllipticMatrix σ) (fun y ↦ q y + A * e y) x =
      divMatrixGradient (scalarEllipticMatrix σ) q x +
        A * divMatrixGradient (scalarEllipticMatrix σ) e x := by
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  have hgrad_sum : ∇ (fun y ↦ q y + A * e y) = fun y ↦ ∇ q y + A • ∇ e y := by
    funext y
    have hdq := hq.differentiable (by simp) y
    have hde := he.differentiable (by simp) y
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_gradient_left, inner_gradient_left,
      fderiv_fun_add hdq (hde.const_mul A), add_apply,
      fderiv_const_mul hde, smul_apply, smul_eq_mul]
  have hgq : ContDiff ℝ ∞ (∇ q) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.comp (hq.fderiv_right (by simp))
  have hge : ContDiff ℝ ∞ (∇ e) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.comp (he.fderiv_right (by simp))
  simp only [divMatrixGradient_def, hgrad_sum, matrixBilinearForm_scalarEllipticMatrix,
    inner_add_right, inner_smul_right]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd1 : DifferentiableAt ℝ (fun y ↦ σ y * ⟪b i, ∇ q y⟫_ℝ) x :=
    (hσ.mul (contDiff_const.inner ℝ hgq)).differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ (fun y ↦ σ y * ⟪b i, ∇ e y⟫_ℝ) x :=
    (hσ.mul (contDiff_const.inner ℝ hge)).differentiable (by simp) x
  have hd_sum : DifferentiableAt ℝ
      (fun y ↦ σ y * ⟪b i, ∇ q y⟫_ℝ + A * (σ y * ⟪b i, ∇ e y⟫_ℝ)) x :=
    DifferentiableAt.add hd1 (hd2.const_mul A)
  have hfun : (fun y ↦ σ y * (⟪b i, ∇ q y⟫_ℝ + A * ⟪b i, ∇ e y⟫_ℝ)) =
      fun y ↦ σ y * ⟪b i, ∇ q y⟫_ℝ + A * (σ y * ⟪b i, ∇ e y⟫_ℝ) := by
    funext y; ring
  rw [hfun, hd_sum.lineDeriv_eq_fderiv, hd1.lineDeriv_eq_fderiv,
    hd2.lineDeriv_eq_fderiv, fderiv_fun_add hd1 (hd2.const_mul A), add_apply,
    fderiv_const_mul hd2, smul_apply, smul_eq_mul]

private lemma divMatrixGradient_exp_barrier {d : ℕ}
    {σ ψ₀ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hψ₀ : ContDiff ℝ ∞ ψ₀) (K : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    divMatrixGradient (scalarEllipticMatrix σ) (fun y ↦ 1 - Real.exp (-K * ψ₀ y)) x =
      Real.exp (-K * ψ₀ x) *
        (K * divMatrixGradient (scalarEllipticMatrix σ) ψ₀ x -
          σ x * K ^ 2 * ‖∇ ψ₀ x‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  have hgrad_ψ : ContDiff ℝ ∞ (∇ ψ₀) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.comp (hψ₀.fderiv_right (by simp))
  have hgrad_e : ∀ y, ∇ (fun z ↦ 1 - Real.exp (-K * ψ₀ z)) y =
      (K * Real.exp (-K * ψ₀ y)) • ∇ ψ₀ y := fun y ↦ by
    apply ext_inner_right ℝ
    intro v
    have hdψ : HasFDerivAt ψ₀ (fderiv ℝ ψ₀ y) y :=
      (hψ₀.differentiable (by simp) y).hasFDerivAt
    have hlin : HasFDerivAt (fun z ↦ -K * ψ₀ z) ((-K) • fderiv ℝ ψ₀ y) y :=
      hdψ.const_mul (-K)
    have hexp : HasFDerivAt (fun z ↦ Real.exp (-K * ψ₀ z))
        (Real.exp (-K * ψ₀ y) • ((-K) • fderiv ℝ ψ₀ y)) y := by
      change HasFDerivAt (Real.exp ∘ fun z ↦ -K * ψ₀ z) _ y
      exact (Real.hasDerivAt_exp (-K * ψ₀ y)).comp_hasFDerivAt y hlin
    have hsub : HasFDerivAt (fun z ↦ 1 - Real.exp (-K * ψ₀ z))
        (0 - Real.exp (-K * ψ₀ y) • ((-K) • fderiv ℝ ψ₀ y)) y :=
      (hasFDerivAt_const (1 : ℝ) y).sub hexp
    rw [inner_gradient_left, hsub.fderiv, inner_smul_left, RCLike.conj_to_real,
      inner_gradient_left, zero_sub, neg_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  simp only [divMatrixGradient_def, matrixBilinearForm_scalarEllipticMatrix]
  have hsum_norm : ∑ i, ⟪b i, ∇ ψ₀ x⟫_ℝ * ⟪b i, ∇ ψ₀ x⟫_ℝ = ‖∇ ψ₀ x‖ ^ 2 := by
    calc ∑ i, ⟪b i, ∇ ψ₀ x⟫_ℝ * ⟪b i, ∇ ψ₀ x⟫_ℝ
        = ∑ i, ⟪∇ ψ₀ x, b i⟫_ℝ * ⟪b i, ∇ ψ₀ x⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i)]
      _ = ⟪∇ ψ₀ x, ∇ ψ₀ x⟫_ℝ := b.sum_inner_mul_inner (∇ ψ₀ x) (∇ ψ₀ x)
      _ = ‖∇ ψ₀ x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hterm : ∀ i,
      lineDeriv ℝ (fun y ↦ σ y * ⟪b i, ∇ (fun z ↦ 1 - Real.exp (-K * ψ₀ z)) y⟫_ℝ) x (b i) =
        Real.exp (-K * ψ₀ x) *
          (K * lineDeriv ℝ (fun y ↦ σ y * ⟪b i, ∇ ψ₀ y⟫_ℝ) x (b i) -
            σ x * K ^ 2 * (⟪b i, ∇ ψ₀ x⟫_ℝ * ⟪b i, ∇ ψ₀ x⟫_ℝ)) := fun i ↦ by
    have hfun : (fun y ↦ σ y * ⟪b i, ∇ (fun z ↦ 1 - Real.exp (-K * ψ₀ z)) y⟫_ℝ) =
        fun y ↦ (K * Real.exp (-K * ψ₀ y)) * (σ y * ⟪b i, ∇ ψ₀ y⟫_ℝ) := by
      funext y
      rw [hgrad_e y, inner_smul_right]
      ring
    have hdψ : HasFDerivAt ψ₀ (fderiv ℝ ψ₀ x) x :=
      (hψ₀.differentiable (by simp) x).hasFDerivAt
    have hexp_raw : HasFDerivAt (fun y ↦ Real.exp (-K * ψ₀ y))
        (Real.exp (-K * ψ₀ x) • ((-K) • fderiv ℝ ψ₀ x)) x := by
      change HasFDerivAt (Real.exp ∘ fun y ↦ -K * ψ₀ y) _ x
      exact (Real.hasDerivAt_exp (-K * ψ₀ x)).comp_hasFDerivAt x (hdψ.const_mul (-K))
    have hexp : HasFDerivAt (fun y ↦ K * Real.exp (-K * ψ₀ y))
        ((K * Real.exp (-K * ψ₀ x) * (-K)) • fderiv ℝ ψ₀ x) x := by
      refine (hexp_raw.const_mul K).congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul]
      ring
    have hq_diff : DifferentiableAt ℝ (fun y ↦ σ y * ⟪b i, ∇ ψ₀ y⟫_ℝ) x :=
      (hσ.mul (contDiff_const.inner ℝ hgrad_ψ)).differentiable (by simp) x
    have hprod : HasFDerivAt (fun y ↦ (K * Real.exp (-K * ψ₀ y)) * (σ y * ⟪b i, ∇ ψ₀ y⟫_ℝ))
        ((K * Real.exp (-K * ψ₀ x)) • fderiv ℝ (fun y ↦ σ y * ⟪b i, ∇ ψ₀ y⟫_ℝ) x +
          (σ x * ⟪b i, ∇ ψ₀ x⟫_ℝ) • ((K * Real.exp (-K * ψ₀ x) * (-K)) • fderiv ℝ ψ₀ x)) x :=
      HasFDerivAt.mul hexp hq_diff.hasFDerivAt
    rw [hfun, hprod.differentiableAt.lineDeriv_eq_fderiv, hprod.fderiv,
      hq_diff.lineDeriv_eq_fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hfd_b : fderiv ℝ ψ₀ x (b i) = ⟪b i, ∇ ψ₀ x⟫_ℝ := by
      rw [← inner_gradient_left, real_inner_comm]
    rw [hfd_b]
    ring
  calc ∑ i, lineDeriv ℝ (fun y ↦ σ y * ⟪b i, ∇ (fun z ↦ 1 - Real.exp (-K * ψ₀ z)) y⟫_ℝ) x (b i)
      = ∑ i, Real.exp (-K * ψ₀ x) *
          (K * lineDeriv ℝ (fun y ↦ σ y * ⟪b i, ∇ ψ₀ y⟫_ℝ) x (b i) -
            σ x * K ^ 2 * (⟪b i, ∇ ψ₀ x⟫_ℝ * ⟪b i, ∇ ψ₀ x⟫_ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = Real.exp (-K * ψ₀ x) *
          (K * ∑ i, lineDeriv ℝ (fun y ↦ σ y * ⟪b i, ∇ ψ₀ y⟫_ℝ) x (b i) -
            σ x * K ^ 2 * ‖∇ ψ₀ x‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hsum_norm]

private lemma energyFormH1_smooth_eq_neg_divMatrixGradient {d : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ}
    (hVR : (V : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ ball x₀ R)
    {σ w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {lam Lam : ℝ}
    (hσ_cd : ContDiff ℝ ∞ σ) (hw_cd : ContDiff ℝ ∞ w)
    (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hσ_bds : ∀ x ∈ V, lam ≤ σ x ∧ σ x ≤ Lam) :
    ∃ wV : W1p volume V 2,
      W1p.value wV =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin (d + 1))))] w ∧
      ∀ v : W1p0 volume V 2,
        energyFormH1 (scalarEllipticMatrix σ) 0 0 wV v.1 =
          ∫ x in V, (-divMatrixGradient (scalarEllipticMatrix σ) w x) * W1p.value v.1 x := by
  let a := scalarEllipticMatrix σ
  have hVK : (V : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ closedBall x₀ R :=
    hVR.trans ball_subset_closedBall
  obtain ⟨wV, hwV_val, hwV_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := V) (p := 2)
      isOpen_univ (hw_cd.of_le (by simp)).contDiffOn (isCompact_closedBall x₀ R) hVK
      (subset_univ _)
  have ha_ell : UniformlyEllipticOn (V : Set (EuclideanSpace ℝ (Fin (d + 1)))) a lam Lam :=
    uniformlyEllipticOn_scalarEllipticMatrix hlam hle hσ_bds
  have ha_meas : AEStronglyMeasurable a (volume.restrict (V : Set _)) :=
    aestronglyMeasurable_scalarEllipticMatrix hσ_cd.continuous.aestronglyMeasurable
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (volume.restrict (V : Set _)) :=
    memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
      ha_ell.upper_nonneg ha_meas aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _x hx eta xi ↦ ha_ell.upper_bound hx eta xi)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ -divMatrixGradient a w x
  have hF_cont : Continuous F := (continuous_divMatrixGradient_scalar hσ_cd hw_cd).neg
  have hF_mem : MemLp F 2 (volume.restrict (V : Set _)) :=
    hF_cont.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedBall x₀ R)
      V.isOpen.measurableSet hVK 2
  refine ⟨wV, hwV_val, fun v ↦ ?_⟩
  refine ((forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff (hF_mem.toLp F)
    wV).2 (fun φ ↦ ?_) v).trans (integral_congr_ae ?_)
  · let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
    let q : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
      fun i y ↦ matrixBilinearForm (a y) (b i) (∇ w y)
    have hgw : ContDiff ℝ ∞ (∇ w) :=
      (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.comp (hw_cd.fderiv_right (by simp))
    have hq_cd : ∀ i, ContDiff ℝ ∞ (q i) := fun i ↦ by
      have hq_eq : q i = fun y ↦ σ y * ⟪b i, ∇ w y⟫_ℝ := by
        funext y; simp only [q, a, matrixBilinearForm_scalarEllipticMatrix]
      rw [hq_eq]
      exact hσ_cd.mul (contDiff_const.inner ℝ hgw)
    have hqd_cont : ∀ i, Continuous (fun x ↦ lineDeriv ℝ (q i) x (b i)) := fun i ↦ by
      have heq : (fun x ↦ lineDeriv ℝ (q i) x (b i)) = fun x ↦ fderiv ℝ (q i) x (b i) :=
        funext fun x ↦ ((hq_cd i).differentiable (by simp) x).lineDeriv_eq_fderiv
      rw [heq]
      exact ((hq_cd i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hqd : ∀ i, LocallyIntegrableOn (fun x ↦ lineDeriv ℝ (q i) x (b i)) V volume :=
      fun i ↦ (hqd_cont i).continuousOn.locallyIntegrableOn V.isOpen.measurableSet
    have hqweak : ∀ i, HasWeakLineDerivOn volume V (q i)
        (fun x ↦ lineDeriv ℝ (q i) x (b i)) (b i) := fun i ↦
      hasWeakLineDerivOn_of_hasLineDerivAt
        ((hq_cd i).continuous.continuousOn.locallyIntegrableOn V.isOpen.measurableSet) (hqd i)
        (fun x _ ↦ ((hq_cd i).differentiable (by simp) x).lineDifferentiableAt.hasLineDerivAt)
    have h1 : energyFormH1 a 0 0 wV (W1p.ofTestFunctionₗ volume V 2 φ) =
        ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x)
          (∇ w x) := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      have hsupp : ∀ x ∉ (V : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x)
            (∇ w x) = 0 := fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
          fun h ↦ hx (φ.tsupport_subset h)
        rw [gradient_of_notMem_tsupport hnot, map_zero, zero_apply]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, hwV_grad]
        with x hφg hwg'
      rw [W1p.gradient_ofTestFunctionₗ, hφg, hwg']
    have h2 : ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x)
          (∇ w x) =
        ∫ x in V, F x * φ x := by
      have hint : ∀ i, Integrable
          (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x (b i) * q i x)
          volume := fun i ↦ by
        simpa only [smul_eq_mul] using
          integrable_lineDeriv_smul_of_locallyIntegrableOn (hqweak i).locallyIntegrableOn φ (b i)
      calc ∫ x, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x) (∇ w x)
          = ∑ i, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x (b i) * q i x := by
              rw [← integral_finsetSum _ (fun i _ ↦ hint i)]
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              have hφd : ∀ v, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x v =
                  fderiv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x v := fun v ↦
                (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
              simpa only [hφd, ← inner_gradient_left] using
                (sum_inner_mul_matrixBilinearForm (A := a x)
                  (∇ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x) (∇ w x)).symm
        _ = -∫ x, φ x * divMatrixGradient a w x := by
              simp_rw [← smul_eq_mul, (hqweak _).integral_lineDeriv_smul_eq_neg_integral_smul φ]
              rw [Finset.sum_neg_distrib, ← integral_finsetSum _
                (fun i _ ↦ φ.integrable_smul (hqd i))]
              congr 1
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              simp only [divMatrixGradient_def, Finset.mul_sum, b, q, smul_eq_mul]
        _ = ∫ x in V, F x * φ x := by
              rw [← integral_neg]
              have hsupp : ∀ x ∉ (V : Set (EuclideanSpace ℝ (Fin (d + 1)))),
                  -(φ x * divMatrixGradient a w x) = 0 := fun x hx ↦ by
                simp [φ.zero_on_compl hx]
              rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              dsimp only [F]
              ring
    refine h1.trans (h2.trans ?_)
    refine integral_congr_ae ?_
    filter_upwards [hF_mem.coeFn_toLp] with x hx
    rw [hx]
  · filter_upwards [hF_mem.coeFn_toLp] with x hx
    rw [hx]

private lemma frontier_upper_barrier {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {σ ψ₀ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {lam Lam F₀ B γ₀ r₀ : ℝ}
    (hσ_cd : ContDiff ℝ ∞ σ) (hψ₀_cd : ContDiff ℝ ∞ ψ₀)
    (hlam : 0 < lam) (hle : lam ≤ Lam) (_hF₀ : 0 ≤ F₀) (hB : 0 ≤ B)
    (hγ₀ : 0 < γ₀) (hr₀ : 0 < r₀)
    (hσ_bds : ∀ x ∈ Omega, lam ≤ σ x ∧ σ x ≤ Lam)
    (hψ₀_nn : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), 0 ≤ ψ₀ x)
    {ξ : EuclideanSpace ℝ (Fin (d + 1))} (hψ₀_xi : ψ₀ ξ = 0)
    (hgrad_lb : ∀ x ∈ closedBall ξ r₀, γ₀ ≤ ‖∇ ψ₀ x‖)
    {f' : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf'_meas : AEStronglyMeasurable f'
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hf'_le : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), |f' x| ≤ F₀)
    {u' : W1p0 volume Omega 2}
    (hu'_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (scalarEllipticMatrix σ) 0 0 u'.1 v.1 =
        ∫ x in Omega, f' x * W1p.value v.1 x)
    {g' : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg'_cont : ContinuousOn g' Omega)
    (hu'g' : (W1p.value u'.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))] g')
    (hg'_bds : ∀ x ∈ Omega, |g' x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ 𝓝 ξ, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∩ s, g' x < ε := by
  let Ωs : Set (EuclideanSpace ℝ (Fin (d + 1))) := (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let a := scalarEllipticMatrix σ
  have ha_ell : UniformlyEllipticOn Ωs a lam Lam :=
    uniformlyEllipticOn_scalarEllipticMatrix hlam hle hσ_bds
  let Q : ℝ := (B + 1) / (r₀ / 2) ^ 2
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  let q_fn : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ ε / 4 + Q * ⟪x - ξ, x - ξ⟫_ℝ
  have hq_cd : ContDiff ℝ ∞ q_fn :=
    contDiff_const.add (contDiff_const.mul
      ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)))
  have hK_cp : IsCompact (closedBall ξ r₀) := isCompact_closedBall ξ r₀
  obtain ⟨M_q, hM_q⟩ := hK_cp.exists_bound_of_continuousOn
    (continuous_divMatrixGradient_scalar hσ_cd hq_cd).continuousOn
  obtain ⟨C₁, hC₁⟩ := hK_cp.exists_bound_of_continuousOn
    (continuous_divMatrixGradient_scalar hσ_cd hψ₀_cd).continuousOn
  obtain ⟨M_ψ, hM_ψ⟩ := hK_cp.exists_bound_of_continuousOn hψ₀_cd.continuous.continuousOn
  let K : ℝ := max 1 ((max C₁ 0 + 1) / (lam * γ₀ ^ 2))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ_K : ℝ := K * Real.exp (-K * max M_ψ 0)
  have hδ_K_pos : 0 < δ_K := mul_pos hK_pos (Real.exp_pos _)
  let A : ℝ := max 1 ((F₀ + max M_q 0 + 1) / δ_K)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let e_fn : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ 1 - Real.exp (-K * ψ₀ x)
  have he_cd : ContDiff ℝ ∞ e_fn :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul hψ₀_cd))
  let w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ q_fn x + A * e_fn x
  have hw_cd : ContDiff ℝ ∞ w := hq_cd.add (contDiff_const.mul he_cd)
  have hw_pos_on_Ω : ∀ x ∈ Ωs, 0 ≤ w x := fun x hxΩ ↦ by
    have hexp_le : Real.exp (-K * ψ₀ x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK_pos.le)
        (hψ₀_nn x hxΩ))
    have h1 : 0 ≤ q_fn x :=
      add_nonneg (by positivity) (mul_nonneg hQ_pos.le real_inner_self_nonneg)
    exact add_nonneg h1 (mul_nonneg hA_pos.le (sub_nonneg.mpr hexp_le))
  obtain ⟨R_Ω, -, hΩ_ball⟩ := hOmega.subset_ball_lt 0 0
  obtain ⟨wΩ, hwΩ_val, -⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Omega)
      (p := 2) isOpen_univ (hw_cd.of_le (by simp)).contDiffOn
      (isCompact_closedBall 0 R_Ω) (hΩ_ball.trans ball_subset_closedBall) (subset_univ _)
  let B_r₀ : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball ξ r₀, isOpen_ball⟩
  let V : Opens (EuclideanSpace ℝ (Fin (d + 1))) := Omega ⊓ B_r₀
  have hV_sub_Ω : V ≤ Omega := inf_le_left
  have hV_sub_ball : (V : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆ ball ξ r₀ :=
    fun _ hx ↦ hx.2
  obtain ⟨wV, hwV_val, hwV_eq⟩ := energyFormH1_smooth_eq_neg_divMatrixGradient hV_sub_ball
    hσ_cd hw_cd hlam hle (fun x hx ↦ hσ_bds x hx.1)
  have hp2 : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  have hpos_Ω_mem : W1p.posPart hp2 (u'.1 - wΩ) ∈ w1p0Submodule volume Omega 2 := by
    refine posPart_sub_mem_w1p0Submodule_of_ae_nonneg u'.2 ?_
    filter_upwards [hwΩ_val, ae_restrict_mem Omega.isOpen.measurableSet] with x hwx hxΩ
    rw [hwx]
    exact hw_pos_on_Ω x hxΩ
  have hpos_Ω_supp : ∀ᵐ x ∂volume.restrict Ωs,
      x ∉ closedBall ξ (r₀ / 2) → W1p.value (W1p.posPart hp2 (u'.1 - wΩ)) x = 0 := by
    filter_upwards [value_posPart_ae (u'.1 - wΩ), value_sub_ae u'.1 wΩ,
      hu'g', hwΩ_val, ae_restrict_mem Omega.isOpen.measurableSet]
      with x hpos hsub hux hwx hxΩ hx_out
    rw [hpos, hsub, hux, hwx, max_eq_right_iff, sub_nonpos]
    have hdist : r₀ / 2 < ‖x - ξ‖ := by
      simpa [mem_closedBall, dist_eq_norm] using hx_out
    have hsq : (r₀ / 2) ^ 2 ≤ ‖x - ξ‖ ^ 2 := sq_le_sq' (by linarith) hdist.le
    have hQ_ge : B + 1 ≤ Q * ⟪x - ξ, x - ξ⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]
      dsimp only [Q]
      calc B + 1 = (B + 1) / (r₀ / 2) ^ 2 * (r₀ / 2) ^ 2 := by
            field_simp [(half_pos hr₀).ne']
        _ ≤ (B + 1) / (r₀ / 2) ^ 2 * ‖x - ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    have hexp_le : Real.exp (-K * ψ₀ x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK_pos.le)
        (hψ₀_nn x hxΩ))
    have he_nn : 0 ≤ A * e_fn x := mul_nonneg hA_pos.le (sub_nonneg.mpr hexp_le)
    have hg_le : g' x ≤ B := (le_abs_self _).trans (hg'_bds x hxΩ)
    dsimp only [w, q_fn]
    linarith
  have hloc_mem : W1p.restrictL hV_sub_Ω (W1p.posPart hp2 (u'.1 - wΩ)) ∈
      w1p0Submodule volume V 2 :=
    W1p.restrictL_mem_w1p0Submodule_of_isCompact (isCompact_closedBall ξ (r₀ / 2))
      (closedBall_subset_ball (half_lt_self hr₀)) hpos_Ω_mem hpos_Ω_supp
  have hboundary : W1p.posPart (by norm_num) (W1p.restrictL hV_sub_Ω u'.1 - wV) ∈
      w1p0Submodule volume V 2 := by
    rw [posPart_sub_restrictL_eq hV_sub_Ω u'.1 wΩ wV hwΩ_val hwV_val]
    exact hloc_mem
  have hdiv_ge : ∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      F₀ ≤ -divMatrixGradient a w x := fun x hxV ↦ by
    have hx_cb : x ∈ closedBall ξ r₀ := ball_subset_closedBall hxV.2
    have hdiv_sum : divMatrixGradient a w x =
        divMatrixGradient a q_fn x + A * divMatrixGradient a e_fn x :=
      divMatrixGradient_add_smul hσ_cd hq_cd he_cd A x
    have hdiv_e : divMatrixGradient a e_fn x =
        Real.exp (-K * ψ₀ x) *
          (K * divMatrixGradient a ψ₀ x - σ x * K ^ 2 * ‖∇ ψ₀ x‖ ^ 2) :=
      divMatrixGradient_exp_barrier hσ_cd hψ₀_cd K x
    have hσ_lb : lam ≤ σ x := (hσ_bds x hxV.1).1
    have hgrad_sq : γ₀ ^ 2 ≤ ‖∇ ψ₀ x‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (∇ ψ₀ x)]) (hgrad_lb x hx_cb)
    have hK_ge : max C₁ 0 + 1 ≤ lam * K * γ₀ ^ 2 := by
      have h1 : (max C₁ 0 + 1) / (lam * γ₀ ^ 2) ≤ K := le_max_right _ _
      have hpos_den : 0 < lam * γ₀ ^ 2 := by positivity
      calc max C₁ 0 + 1 = (max C₁ 0 + 1) / (lam * γ₀ ^ 2) * (lam * γ₀ ^ 2) := by
            field_simp [hpos_den.ne']
        _ ≤ K * (lam * γ₀ ^ 2) := mul_le_mul_of_nonneg_right h1 hpos_den.le
        _ = lam * K * γ₀ ^ 2 := by ring
    have hC₁_x : divMatrixGradient a ψ₀ x ≤ max C₁ 0 := by
      have h1 : |divMatrixGradient a ψ₀ x| ≤ C₁ := by
        simpa [Real.norm_eq_abs] using hC₁ x hx_cb
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
    have hquad_dom : K * divMatrixGradient a ψ₀ x - σ x * K ^ 2 * ‖∇ ψ₀ x‖ ^ 2 ≤ -K := by
      have hprod_lb : K * (lam * K * γ₀ ^ 2) ≤ σ x * K ^ 2 * ‖∇ ψ₀ x‖ ^ 2 := by
        calc K * (lam * K * γ₀ ^ 2) = (lam * γ₀ ^ 2) * K ^ 2 := by ring
          _ ≤ (σ x * ‖∇ ψ₀ x‖ ^ 2) * K ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg K)
              exact mul_le_mul hσ_lb hgrad_sq (sq_nonneg γ₀) (hlam.le.trans hσ_lb)
          _ = σ x * K ^ 2 * ‖∇ ψ₀ x‖ ^ 2 := by ring
      have hlin_ub : K * divMatrixGradient a ψ₀ x ≤ K * max C₁ 0 :=
        mul_le_mul_of_nonneg_left hC₁_x hK_pos.le
      have hK_mul : K * (max C₁ 0 + 1) ≤ K * (lam * K * γ₀ ^ 2) :=
        mul_le_mul_of_nonneg_left hK_ge hK_pos.le
      linarith
    have hψ_ub : ψ₀ x ≤ max M_ψ 0 := by
      have h1 : |ψ₀ x| ≤ M_ψ := by simpa [Real.norm_eq_abs] using hM_ψ x hx_cb
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
    have hexp_lb : Real.exp (-K * max M_ψ 0) ≤ Real.exp (-K * ψ₀ x) :=
      Real.exp_le_exp.mpr (by nlinarith [hK_pos])
    have he_ub : divMatrixGradient a e_fn x ≤ -δ_K := by
      rw [hdiv_e]
      calc Real.exp (-K * ψ₀ x) *
              (K * divMatrixGradient a ψ₀ x - σ x * K ^ 2 * ‖∇ ψ₀ x‖ ^ 2)
          ≤ Real.exp (-K * ψ₀ x) * (-K) :=
            mul_le_mul_of_nonneg_left hquad_dom (Real.exp_pos _).le
        _ ≤ Real.exp (-K * max M_ψ 0) * (-K) := by nlinarith
        _ = -δ_K := by dsimp only [δ_K]; ring
    have hq_ub : divMatrixGradient a q_fn x ≤ max M_q 0 := by
      have h1 : |divMatrixGradient a q_fn x| ≤ M_q := by
        simpa [Real.norm_eq_abs] using hM_q x hx_cb
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
    have hA_ge : F₀ + max M_q 0 + 1 ≤ A * δ_K := by
      have h1 : (F₀ + max M_q 0 + 1) / δ_K ≤ A := le_max_right _ _
      calc F₀ + max M_q 0 + 1 = (F₀ + max M_q 0 + 1) / δ_K * δ_K := by
            field_simp [hδ_K_pos.ne']
        _ ≤ A * δ_K := mul_le_mul_of_nonneg_right h1 hδ_K_pos.le
    have hAe_ub : A * divMatrixGradient a e_fn x ≤ -(A * δ_K) := by
      have := mul_le_mul_of_nonneg_left he_ub hA_pos.le
      linarith
    linarith [hdiv_sum, hq_ub, hAe_ub, hA_ge]
  have ha_V : UniformlyEllipticOn (V : Set (EuclideanSpace ℝ (Fin (d + 1)))) a lam Lam :=
    ha_ell.mono_set (SetLike.coe_subset_coe.mpr hV_sub_Ω)
  have ha_V_meas : AEStronglyMeasurable a (volume.restrict (V : Set _)) :=
    aestronglyMeasurable_scalarEllipticMatrix hσ_cd.continuous.aestronglyMeasurable
  have hcoeff_V : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (volume.restrict (V : Set _)) :=
    memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
      ha_V.upper_nonneg ha_V_meas aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _x hx eta xi ↦ ha_V.upper_bound hx eta xi)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let C_coer : ℝ := (lam ^ 2 - 0 ^ 2 * (2 * r₀) ^ 2) / (2 * lam * ((2 * r₀) ^ 2 + 1))
  have hC_pos : 0 < C_coer := by dsimp only [C_coer]; ring_nf; positivity
  have hlower_V : ∀ z : W1p0 volume V 2,
      C_coer * ‖z‖ ^ 2 ≤ energyFormH1 a 0 0 z.1 z.1 := fun z ↦
    ha_V.mul_norm_sq_le_energyFormH1_self_of_subset_ball (b := 0) (c := 0) (beta := 0)
      (gamma := 0) ha_V_meas aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hV_sub_ball z.2
  obtain ⟨M_div, hM_div⟩ := hK_cp.exists_bound_of_continuousOn
    (continuous_divMatrixGradient_scalar hσ_cd hw_cd).neg.continuousOn
  have hcomp_ae : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      W1p.value (W1p.restrictL hV_sub_Ω u'.1) x ≤ W1p.value wV x := by
    refine value_le_of_energyFormH1_le hcoeff_V hboundary hC_pos hlower_V fun v hv_nn ↦ ?_
    refine (energyFormH1_restrictL_eq_setIntegral hV_sub_Ω hu'_eq v).trans_le
      ((?_ : ∫ x in V, f' x * W1p.value v.1 x ≤
          ∫ x in V, (-divMatrixGradient a w x) * W1p.value v.1 x).trans_eq (hwV_eq v).symm)
    let Vs : Set (EuclideanSpace ℝ (Fin (d + 1))) := (V : Set (EuclideanSpace ℝ (Fin (d + 1))))
    have hfin_V : IsFiniteMeasure (volume.restrict Vs) :=
      (isFiniteMeasure_restrict (μ := volume) (s := Vs)).mpr
        (isBounded_ball.subset hV_sub_ball).measure_lt_top.ne
    have hv_int : Integrable (W1p.value v.1) (volume.restrict Vs) :=
      (Lp.memLp (W1p.value v.1)).integrable one_le_two
    have hf'_V_meas : AEStronglyMeasurable f' (volume.restrict Vs) :=
      hf'_meas.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV_sub_Ω) le_rfl)
    have hf'_V_le : ∀ᵐ x ∂volume.restrict Vs, |f' x| ≤ F₀ :=
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hV_sub_Ω) hf'_le
    have hint_l : Integrable (fun x ↦ f' x * W1p.value v.1 x) (volume.restrict Vs) := by
      refine (hv_int.norm.const_mul F₀).mono' (hf'_V_meas.mul (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [hf'_V_le] with x hfx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hfx (abs_nonneg _)
    have hint_r : Integrable (fun x ↦ (-divMatrixGradient a w x) * W1p.value v.1 x)
        (volume.restrict Vs) := by
      refine (hv_int.norm.const_mul (max M_div 0)).mono'
        ((continuous_divMatrixGradient_scalar hσ_cd hw_cd).neg.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hxV
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hb0 : |-divMatrixGradient a w x| ≤ M_div := by
        simpa [Real.norm_eq_abs] using hM_div x (ball_subset_closedBall hxV.2)
      exact mul_le_mul_of_nonneg_right (hb0.trans (le_max_left _ _)) (abs_nonneg _)
    refine integral_mono_ae hint_l hint_r ?_
    filter_upwards [hf'_V_le, hv_nn, ae_restrict_mem V.isOpen.measurableSet] with x hfx hvx hxV
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hfx.trans (hdiv_ge x hxV))) hvx
  have hg'_le_w_ae : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      g' x ≤ w x := by
    filter_upwards [hcomp_ae, W1p.value_restrictL_ae hV_sub_Ω u'.1,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hV_sub_Ω) hu'g',
      hwV_val] with x hle_x hres hux hwx
    rwa [hres, hux, hwx] at hle_x
  have hg'_le_w : ∀ x ∈ V, g' x ≤ w x :=
    le_of_continuousOn_of_ae_le (hg'_cont.mono (SetLike.coe_subset_coe.mpr hV_sub_Ω))
      hw_cd.continuous.continuousOn hg'_le_w_ae
  have hw_xi : w ξ = ε / 4 := by
    simp [w, q_fn, e_fn, hψ₀_xi]
  have hs_nhds : ball ξ r₀ ∩ {x | w x < ε} ∈ 𝓝 ξ := by
    refine Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self hr₀)) ?_
    exact hw_cd.continuous.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by rw [hw_xi]; linarith))
  exact ⟨ball ξ r₀ ∩ {x | w x < ε}, hs_nhds, fun x hx ↦
    (hg'_le_w x ⟨hx.1, hx.2.1⟩).trans_lt hx.2.2⟩

/-- **Smooth-boundary continuous vanishing via an exponential–quadratic barrier.**
Suppose `u ∈ W^{1,2}_0(Ω)` solves `-div(σ ∇u) = f` weakly on a bounded open set `Ω ⊆ ℝ^{d+1}` with
`|f| ≤ F₀` a.e., `g` is a continuous representative of `u` on `Ω` bounded by `B`, and
`ξ ∈ frontier Ω` admits a local `C^∞` defining function `ψ` on a neighborhood `U` with
`U ∩ Ω = {x ∈ U | 0 < ψ x}` and `∇ψ(ξ) ≠ 0`. Then `g(x) → 0` as `x → ξ` within `Ω`. -/
theorem tendsto_zero_frontier_of_defining {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {σ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {lam Lam F₀ B : ℝ}
    (hσ_cd : ContDiff ℝ ∞ σ) (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hσ_bds : ∀ x ∈ Omega, lam ≤ σ x ∧ σ x ≤ Lam)
    (hF₀ : 0 ≤ F₀) (hB : 0 ≤ B)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_meas : AEStronglyMeasurable f
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hf_le : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), |f x| ≤ F₀)
    {u : W1p0 volume Omega 2}
    (hu_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (scalarEllipticMatrix σ) 0 0 u.1 v.1 =
        ∫ x in Omega, f x * W1p.value v.1 x)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg_cont : ContinuousOn g Omega)
    (hug : (W1p.value u.1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))] g)
    (hg_bds : ∀ x ∈ Omega, |g x| ≤ B)
    {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hU : IsOpen U) (hξU : ξ ∈ U)
    {ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hψ_cd : ContDiffOn ℝ ∞ ψ U)
    (hU_def : U ∩ (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) = {x ∈ U | 0 < ψ x})
    (hgrad_ne : ∇ ψ ξ ≠ 0) :
    Tendsto g (𝓝[(Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))] ξ) (𝓝 0) := by
  let Ωs : Set (EuclideanSpace ℝ (Fin (d + 1))) := (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let a := scalarEllipticMatrix σ
  have hξ_notMem : ξ ∉ Ωs := by
    have hmem_fr : ξ ∈ frontier Ωs := hξ
    rw [frontier, Omega.isOpen.interior_eq] at hmem_fr
    exact hmem_fr.2
  have hψ_le_zero : ψ ξ ≤ 0 := by
    by_contra hpos
    have hlt : 0 < ψ ξ := not_le.mp hpos
    have hmem : ξ ∈ {x ∈ U | 0 < ψ x} := ⟨hξU, hlt⟩
    rw [← hU_def] at hmem
    exact hξ_notMem hmem.2
  have hψ_ge_zero : 0 ≤ ψ ξ := by
    have hcl : ξ ∈ closure Ωs := hξ.1
    have hcont_at : ContinuousAt ψ ξ := (hψ_cd.contDiffAt (hU.mem_nhds hξU)).continuousAt
    by_contra hneg
    have hlt : ψ ξ < 0 := not_le.mp hneg
    have hev : {x | ψ x < 0} ∈ 𝓝 ξ := hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)
    obtain ⟨y, hy_in, hyΩ⟩ := mem_closure_iff_nhds.mp hcl (U ∩ {x | ψ x < 0})
      (Filter.inter_mem (hU.mem_nhds hξU) hev)
    have hy_mem : y ∈ U ∩ Ωs := ⟨hy_in.1, hyΩ⟩
    rw [hU_def] at hy_mem
    exact (lt_asymm hy_in.2 hy_mem.2).elim
  have hψ_xi : ψ ξ = 0 := le_antisymm hψ_le_zero hψ_ge_zero
  let γ₀ : ℝ := ‖∇ ψ ξ‖ / 2
  have hγ₀_pos : 0 < γ₀ := half_pos (norm_pos_iff.mpr hgrad_ne)
  have hgrad_cont : ContinuousOn (∇ ψ) U :=
    (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.continuous.comp_continuousOn
      ((hψ_cd.of_le (by simp)).continuousOn_fderiv_of_isOpen hU le_rfl)
  have hgrad_nhds : (U ∩ {x | γ₀ ≤ ‖∇ ψ x‖} : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∈ 𝓝 ξ := by
    refine Filter.inter_mem (hU.mem_nhds hξU) ?_
    exact ((continuous_norm.comp_continuousOn hgrad_cont).continuousAt
      (hU.mem_nhds hξU)).preimage_mem_nhds
      (Ici_mem_nhds (half_lt_self (norm_pos_iff.mpr hgrad_ne)))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := nhds_basis_closedBall.mem_iff.mp hgrad_nhds
  have hr₁U : closedBall ξ r₁ ⊆ U := fun x hx ↦ (hr₁_sub hx).1
  let θ : ContDiffBump ξ := ⟨r₁ / 2, r₁, half_pos hr₁, half_lt_self hr₁⟩
  let ψ₀ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ θ x * ψ x
  have hθ_supp : tsupport (θ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) ⊆ U := by
    rw [θ.tsupport_eq]
    exact hr₁U
  have hψ₀_cd : ContDiff ℝ ∞ ψ₀ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ U
    · exact θ.contDiff.contDiffAt.mul (hψ_cd.contDiffAt (hU.mem_nhds hxU))
    · have hx_not : x ∉ tsupport (θ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
        fun h ↦ hxU (hθ_supp h)
      have hev : ψ₀ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx_not] with y hy
        simp [ψ₀, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hψ₀_nonneg_on_Ω : ∀ x ∈ Ωs, 0 ≤ ψ₀ x := fun x hxΩ ↦ by
    by_cases hxU : x ∈ U
    · have hx_mem : x ∈ U ∩ Ωs := ⟨hxU, hxΩ⟩
      rw [hU_def] at hx_mem
      exact mul_nonneg θ.nonneg hx_mem.2.le
    · have hx_not : x ∉ tsupport (θ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
        fun h ↦ hxU (hθ_supp h)
      simp [ψ₀, image_eq_zero_of_notMem_tsupport hx_not]
  have hψ₀_xi : ψ₀ ξ = 0 := by simp [ψ₀, hψ_xi]
  let r₀ : ℝ := r₁ / 4
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hψ₀_eq_on : ∀ x ∈ ball ξ (r₁ / 2), ψ₀ =ᶠ[𝓝 x] ψ := fun x hx ↦ by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp [ψ₀, θ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hgrad_ψ₀_lb : ∀ x ∈ closedBall ξ r₀, γ₀ ≤ ‖∇ ψ₀ x‖ := fun x hx ↦ by
    have hx_ball : x ∈ ball ξ (r₁ / 2) :=
      closedBall_subset_ball (by dsimp only [r₀]; linarith) hx
    have hfd : fderiv ℝ ψ₀ x = fderiv ℝ ψ x := (hψ₀_eq_on x hx_ball).fderiv_eq
    have hgr : ∇ ψ₀ x = ∇ ψ x := by simp only [gradient, hfd]
    rw [hgr]
    exact (hr₁_sub (closedBall_subset_closedBall (by dsimp only [r₀]; linarith) hx)).2
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨s₁, hs₁, hub₁⟩ := frontier_upper_barrier hOmega hσ_cd hψ₀_cd hlam hle hF₀ hB
    hγ₀_pos hr₀ hσ_bds hψ₀_nonneg_on_Ω hψ₀_xi hgrad_ψ₀_lb hf_meas hf_le hu_eq hg_cont hug
    hg_bds hε
  have hneg_eq : ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 (-u).1 v.1 = ∫ x in Omega, (-f x) * W1p.value v.1 x := fun v ↦ by
    change energyFormH1 a 0 0 (-u.1) v.1 = _
    rw [← neg_one_smul ℝ u.1, energyFormH1_smul_left, hu_eq v, neg_one_mul, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hneg_ug : (W1p.value (-u).1 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict Ωs] fun x ↦ -g x := by
    have hval_neg : W1p.value (-u.1) = -W1p.value u.1 := by
      simp only [← W1p.valueL_apply, map_neg]
    change (W1p.value (-u.1) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict Ωs] _
    rw [hval_neg]
    filter_upwards [Lp.coeFn_neg (W1p.value u.1), hug] with x h1 h2
    rw [h1, Pi.neg_apply, h2]
  obtain ⟨s₂, hs₂, hub₂⟩ := frontier_upper_barrier hOmega hσ_cd hψ₀_cd hlam hle hF₀ hB
    hγ₀_pos hr₀ hσ_bds hψ₀_nonneg_on_Ω hψ₀_xi hgrad_ψ₀_lb hf_meas.neg
    (hf_le.mono fun x hx ↦ by simpa only [Pi.neg_apply, abs_neg] using hx) hneg_eq hg_cont.neg
    hneg_ug (fun x hx ↦ by simpa only [Pi.neg_apply, abs_neg] using hg_bds x hx) hε
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs₁ hs₂)
  refine ⟨δ, hδ, fun {x} hxΩ hdist ↦ ?_⟩
  have hmem := hδ_sub hdist
  have h1 : g x < ε := hub₁ x ⟨hxΩ, hmem.1⟩
  have h2 : -g x < ε := hub₂ x ⟨hxΩ, hmem.2⟩
  simpa [Real.dist_eq, abs_lt] using ⟨by linarith, h1⟩

end SmoothBoundaryBarrier

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete positive witness: the constant unit weight `σ = 1` on `ℝ²` yields a `[1, 1]`-uniformly
elliptic scalar matrix field. -/
theorem scalarEllipticMatrix_one_uniformlyEllipticOn_univ :
    UniformlyEllipticOn (univ : Set (EuclideanSpace ℝ (Fin 2)))
      (scalarEllipticMatrix fun _ ↦ (1 : ℝ)) 1 1 :=
  uniformlyEllipticOn_scalarEllipticMatrix zero_lt_one le_rfl fun _ _ ↦ ⟨le_rfl, le_rfl⟩

/-- Concrete positive witness instantiating `exists_contDiffOn_and_abs_le_of_weighted_eigen` on the
open unit disk in `ℝ²` for the zero eigenmode. -/
theorem exists_contDiffOn_zero_weighted_eigen_unitDisk :
    ∃ (g : EuclideanSpace ℝ (Fin (1 + 1)) → ℝ) (B : ℝ),
      0 ≤ B ∧
      ContDiffOn ℝ ∞ g (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (1 + 1)))) ∧
      (W1p.value
          (0 : W1p0 volume (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (1 + 1)))) 2).1 :
          EuclideanSpace ℝ (Fin (1 + 1)) → ℝ) =ᵐ[
        volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)] g ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1, |g x| ≤ B := by
  let D : Opens (EuclideanSpace ℝ (Fin (1 + 1))) := ⟨ball 0 1, isOpen_ball⟩
  refine exists_contDiffOn_and_abs_le_of_weighted_eigen (Omega := D)
    (σ := fun _ ↦ 1) (ρ := fun _ ↦ 1) (lam := 1) (Lam := 1) (R₀ := 1) (κ := 1)
    isBounded_ball contDiff_const contDiff_const zero_lt_one le_rfl zero_le_one
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ _ ↦ by norm_num) (u := 0) fun v ↦ ?_
  change energyFormH1 _ 0 0 (0 : W1p volume D 2) v.1 =
    ∫ x in D, (1 * 1 * W1p.value (0 : W1p volume D 2) x) * W1p.value v.1 x
  rw [energyFormH1_zero_left]
  have hval : W1p.value (0 : W1p volume D 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  rw [hval]
  symm
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin (1 + 1)))))]
    with x hx
  rw [hx, Pi.zero_apply]
  ring

/-- Sharpness witness for `tendsto_zero_frontier_of_defining`: the constant harmonic function
`g = 1` on the open unit ball in `ℝ¹` satisfies `-Δg = 0` in the interior, yet fails to converge to
`0` at the boundary point `e₀`, demonstrating that the homogeneous Sobolev boundary hypothesis
`u ∈ W^{1,2}_0(Ω)` is essential. -/
theorem not_tendsto_zero_const_one_unitBall :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ¬ Tendsto (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))
        (𝓝[ball (0 : EuclideanSpace ℝ (Fin 1)) 1] e₀) (𝓝 0) := by
  intro e₀ hlim
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hcl : e₀ ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero]
    simp [he₀_norm]
  have hne : (𝓝[ball (0 : EuclideanSpace ℝ (Fin 1)) 1] e₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hcl
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  exact one_ne_zero h10

end Witnesses

end EllipticPDE
