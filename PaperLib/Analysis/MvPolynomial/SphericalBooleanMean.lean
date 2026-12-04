module

public import PaperLib.Analysis.MvPolynomial.SphericalTranslation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Spherical de la Vallée Poussin Operators and Boolean Spherical Means

On the Euclidean unit sphere $\mathbb{S}^{n-1} \subset \mathbb{R}^n$ (`3 ≤ n`) with surface
measure `volume.toSphere` (`σₛ n`) and $L^p(\mathbb{S}^{n-1})$ (`1 ≤ p ≤ ∞`), we construct:

1. **Smooth plateau cutoff** (`sphereSmoothCutoff`): $\eta \in C^\infty(\mathbb{R})$ with
   $\eta \equiv 1$ on $(-\infty, 1]$, $\eta \equiv 0$ on $[2, \infty)$, and $0 \le \eta \le 1$.
2. **Smooth de la Vallée Poussin polynomial operators** (`sphereDeLaValleePoussinLp`):
   $V_N f = \omega_{n-1}^{-1} (K_N * f)$ built from `MeasureTheory.zonalKernel`, mapping
   $L^p(\mathbb{S}^{n-1})$ into $\Pi_{2N}^n$, reproducing $\Pi_N^n$, commuting with
   $S_\theta$ and $\Delta_\theta^r$, and uniformly bounded on $L^p$ across all `1 ≤ p ≤ ∞`
   and `1 ≤ N`.
3. **Boolean spherical mean operators** (`sphericalBooleanMeanLp`, `sphericalBooleanMeanFun`):
   $B_{r,\theta} = I - (-1)^r \Delta_\theta^r = \sum_{m=1}^r (-1)^{m+1} \binom{r}{m} S_\theta^m$,
   iterated remainder bounds $\|(I - B_{r,\theta}^L) f\|_p \le C_{r,L} \|\Delta_\theta^r f\|_p$,
   and pointwise geodesic cap localization for iterates $B_{r,\theta}^L$.

## Main declarations

* `MvPolynomial.sphereSmoothCutoff`, `MvPolynomial.sphereSmoothCutoff_def`,
  `MvPolynomial.sphereSmoothCutoff_contDiff`,
  `MvPolynomial.sphereSmoothCutoff_eq_one_of_le_one`,
  `MvPolynomial.sphereSmoothCutoff_eq_zero_of_two_le`,
  `MvPolynomial.sphereSmoothCutoff_nonneg`, `MvPolynomial.sphereSmoothCutoff_le_one`,
  `MvPolynomial.sphereSmoothCutoff_three_halves_mem_Ioo`.
* `MvPolynomial.sphereDeLaValleePoussinLp`, `MvPolynomial.sphereDeLaValleePoussinLp_def`,
  `MvPolynomial.zonalProjectionLp_sphereDeLaValleePoussinLp`,
  `MvPolynomial.sphereDeLaValleePoussinLp_mem_spherePolyLpSubmodule`,
  `MvPolynomial.sphereDeLaValleePoussinLp_eq_self_of_mem_spherePolyLpSubmodule`,
  `MvPolynomial.sphereDeLaValleePoussinLp_comp_sub_eq_zero`,
  `MvPolynomial.commute_sphereDeLaValleePoussinLp_sphericalTranslationLp`,
  `MvPolynomial.commute_sphereDeLaValleePoussinLp_sphericalDiffOp`,
  `MvPolynomial.commute_sphereDeLaValleePoussinLp`,
  `MvPolynomial.exists_opNorm_sphereDeLaValleePoussinLp_le`,
  `MvPolynomial.sphereDeLaValleePoussinLp_firstCoordHarmonic_eq_self`.
* `MvPolynomial.sphericalBooleanMeanLp`, `MvPolynomial.sphericalBooleanMeanLp_def`,
  `MvPolynomial.sphericalBooleanMeanLp_zero`, `MvPolynomial.sphericalBooleanMeanLp_one`,
  `MvPolynomial.id_sub_sphericalBooleanMeanLp`,
  `MvPolynomial.norm_sub_sphericalBooleanMeanLp_eq`,
  `MvPolynomial.opNorm_sphericalBooleanMeanLp_le`,
  `MvPolynomial.zonalProjectionLp_sphericalBooleanMeanLp`,
  `MvPolynomial.zonalProjectionLp_sphericalBooleanMeanLp_pow`,
  `MvPolynomial.commute_sphericalBooleanMeanLp_sphereDeLaValleePoussinLp`,
  `MvPolynomial.norm_sub_sphericalBooleanMeanLp_pow_le`.
* `MvPolynomial.sphericalBooleanMeanFun`, `MvPolynomial.sphericalBooleanMeanFun_def`,
  `MvPolynomial.abs_iterate_sphericalBooleanMeanFun_le_of_compl_cap`,
  `MvPolynomial.iterate_sphericalBooleanMeanFun_finsetSum_zonalHarmonic`,
  `MvPolynomial.integral_zonalHarmonic_mul_zonalHarmonic`,
  `MvPolynomial.zonalProjectionLp_zonalConvLp_finsetSum`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability Filter Polynomial
open scoped ENNReal Nat RealInnerProductSpace Topology

namespace MvPolynomial

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

/-! ### Section 1: Smooth plateau cutoff for de la Vallée Poussin kernels -/

section SmoothCutoff

/-- Smooth $C^\infty$ plateau cutoff equal to `1` on `(-∞, 1]` and `0` on `[2, ∞)`. -/
def sphereSmoothCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t)

/-- Definitional unfolding of `MvPolynomial.sphereSmoothCutoff`. -/
theorem sphereSmoothCutoff_def (t : ℝ) :
    sphereSmoothCutoff t = Real.smoothTransition (2 - t) := rfl

/-- `sphereSmoothCutoff` is smooth of every order `k : ℕ∞`. -/
theorem sphereSmoothCutoff_contDiff (k : ℕ∞) : ContDiff ℝ k sphereSmoothCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- `sphereSmoothCutoff` equals `1` for every `t ≤ 1`. -/
theorem sphereSmoothCutoff_eq_one_of_le_one {t : ℝ} (ht : t ≤ 1) :
    sphereSmoothCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `sphereSmoothCutoff` equals `0` for every `2 ≤ t`. -/
theorem sphereSmoothCutoff_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    sphereSmoothCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `sphereSmoothCutoff` is everywhere nonnegative. -/
theorem sphereSmoothCutoff_nonneg (t : ℝ) : 0 ≤ sphereSmoothCutoff t :=
  Real.smoothTransition.nonneg (2 - t)

/-- `sphereSmoothCutoff` is everywhere bounded above by `1`. -/
theorem sphereSmoothCutoff_le_one (t : ℝ) : sphereSmoothCutoff t ≤ 1 :=
  Real.smoothTransition.le_one (2 - t)

@[simp, grind =] theorem sphereSmoothCutoff_zero : sphereSmoothCutoff 0 = 1 :=
  sphereSmoothCutoff_eq_one_of_le_one zero_le_one

@[simp, grind =] theorem sphereSmoothCutoff_one : sphereSmoothCutoff 1 = 1 :=
  sphereSmoothCutoff_eq_one_of_le_one le_rfl

@[simp, grind =] theorem sphereSmoothCutoff_two : sphereSmoothCutoff 2 = 0 :=
  sphereSmoothCutoff_eq_zero_of_two_le le_rfl

/-- Active transition witness: `sphereSmoothCutoff (3 / 2) ∈ (0, 1)`. -/
theorem sphereSmoothCutoff_three_halves_mem_Ioo :
    sphereSmoothCutoff (3 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.pos_of_pos (by norm_num),
    Real.smoothTransition.lt_one_of_lt_one (by norm_num)⟩

end SmoothCutoff

/-! ### Section 2: Finite Gegenbauer sum projections and de la Vallée Poussin operators -/

section DeLaValleePoussin

/-- Orthogonality of zonal harmonics `zonalHarmonic j ξ` and `zonalHarmonic k ξ` on `𝕊 n`. -/
theorem integral_zonalHarmonic_mul_zonalHarmonic {n : ℕ} (j k : ℕ) (ξ : 𝕊 n) :
    ∫ y : 𝕊 n, (zonalHarmonic j ξ : C(𝕊 n, ℝ)) y * (zonalHarmonic k ξ : C(𝕊 n, ℝ)) y
        ∂uniformSphereMeasure (𝔼 n) =
      if j = k then (zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    exact integral_zonalHarmonic_mul j ξ (zonalHarmonic j ξ)
  · simp only [hjk, ↓reduceIte]
    rcases mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic j ξ).2 with ⟨p, hp, hpeq⟩
    rcases mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic k ξ).2 with ⟨q, hq, hqeq⟩
    simpa only [← hpeq, ← hqeq] using
      integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hp hq hjk

/-- Spectral multiplier formula for a finite Gegenbauer zonal convolution normalized by
`(sphereSurfaceArea n)⁻¹`. -/
theorem zonalProjectionLp_zonalConvLp_finsetSum {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (M : ℕ) (a : ℕ → ℝ) (j : ℕ) (f : Lp ℝ p (σₛ n)) :
    let g : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range M,
      a k * ((2 * (k : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2)) *
        (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval t
    have hg : ContinuousOn g (Icc (-1 : ℝ) 1) := (by fun_prop : Continuous g).continuousOn
    zonalProjectionLp n p hn j (((sphereSurfaceArea n)⁻¹ • zonalConvLp n p (by omega) g hg) f) =
      (if j < M then a j else 0) • zonalProjectionLp n p hn j f := by
  intro g hg
  rw [smul_apply, map_smul, zonalProjectionLp_zonalConvLp hn hg f, smul_smul]
  congr 1
  have hn1 : 1 ≤ n := by omega
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hscalar : (sphereSurfaceArea n)⁻¹ *
      (sphereSurfaceArea (n - 1) * ∫ θ in (0 : ℝ)..Real.pi,
        g (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2)) =
      sphereZonalNormConst n * ∫ θ in (0 : ℝ)..Real.pi,
        g (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) *
          (Real.sin θ) ^ (n - 2) := by
    rw [sphereZonalNormConst_eq_div_sphereSurfaceArea (by omega), div_eq_inv_mul, mul_assoc]
  rw [hscalar]
  let ξ : 𝕊 n := northPoleS hn1
  have hcont : Continuous (fun t : ℝ ↦ g t * (sphericalLegendrePoly n j).eval t) := by fun_prop
  rw [← integral_zonal_uniformSphereMeasure (by omega) ξ hcont.aestronglyMeasurable]
  have hlam : 0 < ((n : ℝ) - 2) / 2 := by linarith
  have hnum_pos : 0 < 2 * (j : ℝ) + (n : ℝ) - 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hden_pos : 0 < (n : ℝ) - 2 := by linarith
  have hc_pos : 0 < (2 * (j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2) *
      (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval 1 :=
    mul_pos (div_pos hnum_pos hden_pos) (eval_one_gegenbauerPoly_pos hlam j)
  have hdiag : (zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ =
      (2 * (j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2) *
        (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval 1 := by
    rw [zonalHarmonic_fin_apply hn j ξ ξ, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ξ,
      one_pow]
  have hP_eq (y : 𝕊 n) : (sphericalLegendrePoly n j).eval ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫ =
      ((zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ)⁻¹ * (zonalHarmonic j ξ : C(𝕊 n, ℝ)) y := by
    rw [zonalHarmonic_fin_apply hn j ξ y, hdiag, eval_sphericalLegendrePoly_eq_div]
    have hev : (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval 1 ≠ 0 :=
      (eval_one_gegenbauerPoly_pos hlam j).ne'
    field_simp [hnum_pos.ne', hden_pos.ne', hev]
  have hfn : (fun y : 𝕊 n ↦ g ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫ *
        (sphericalLegendrePoly n j).eval ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) =
      fun y : 𝕊 n ↦ ∑ k ∈ Finset.range M,
        (a k * ((zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ)⁻¹) *
          ((zonalHarmonic k ξ : C(𝕊 n, ℝ)) y * (zonalHarmonic j ξ : C(𝕊 n, ℝ)) y) := by
    funext y
    simp only [g, hP_eq y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zonalHarmonic_fin_apply hn k ξ y]
    ring
  have hint (k : ℕ) : Integrable (fun y : 𝕊 n ↦
      (a k * ((zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ)⁻¹) *
        ((zonalHarmonic k ξ : C(𝕊 n, ℝ)) y * (zonalHarmonic j ξ : C(𝕊 n, ℝ)) y))
      (uniformSphereMeasure (𝔼 n)) := by
    have hc : Continuous fun y : 𝕊 n ↦
        (a k * ((zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ)⁻¹) *
          ((zonalHarmonic k ξ : C(𝕊 n, ℝ)) y * (zonalHarmonic j ξ : C(𝕊 n, ℝ)) y) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hfn, integral_finsetSum _ fun k _ ↦ hint k]
  have hterm (k : ℕ) :
      ∫ y : 𝕊 n, (a k * ((zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ)⁻¹) *
          ((zonalHarmonic k ξ : C(𝕊 n, ℝ)) y * (zonalHarmonic j ξ : C(𝕊 n, ℝ)) y)
        ∂uniformSphereMeasure (𝔼 n) = if k = j then a j else 0 := by
    rw [integral_const_mul, integral_zonalHarmonic_mul_zonalHarmonic k j ξ]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte]
      rw [mul_assoc, inv_mul_cancel₀ (hdiag ▸ hc_pos.ne'), mul_one]
    · simp [hkj]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (Finset.range M) j (fun _ ↦ a j)]
  simp [Finset.mem_range]

/-- Smooth de la Vallée Poussin polynomial approximation operator
$V_N : L^p(\mathbb{S}^{n-1}) \to L^p(\mathbb{S}^{n-1})$ (`3 ≤ n`, `1 ≤ p ≤ ∞`, `1 ≤ N`)
built from `MeasureTheory.zonalKernel n sphereSmoothCutoff N`. -/
def sphereDeLaValleePoussinLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (N : ℕ) (hN : 1 ≤ N) : Lp ℝ p (σₛ n) →L[ℝ] Lp ℝ p (σₛ n) :=
  (sphereSurfaceArea n)⁻¹ •
    zonalConvLp n p (by omega) (zonalKernel n sphereSmoothCutoff N)
      (continuous_zonalKernel (B := 2) (fun _ ht ↦ sphereSmoothCutoff_eq_zero_of_two_le ht)
        hN).continuousOn

/-- Definitional unfolding of `MvPolynomial.sphereDeLaValleePoussinLp`. -/
theorem sphereDeLaValleePoussinLp_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (N : ℕ) (hN : 1 ≤ N) :
    sphereDeLaValleePoussinLp n p hn N hN =
      (sphereSurfaceArea n)⁻¹ •
        zonalConvLp n p (by omega) (zonalKernel n sphereSmoothCutoff N)
          (continuous_zonalKernel (B := 2) (fun _ ht ↦ sphereSmoothCutoff_eq_zero_of_two_le ht)
            hN).continuousOn := rfl

/-- Spectral multiplier formula for `sphereDeLaValleePoussinLp`:
$Y_j(V_N f) = \eta(j / N) Y_j f$ for every `j : ℕ`. -/
theorem zonalProjectionLp_sphereDeLaValleePoussinLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (N : ℕ) (hN : 1 ≤ N) (j : ℕ) (f : Lp ℝ p (σₛ n)) :
    zonalProjectionLp n p hn j (sphereDeLaValleePoussinLp n p hn N hN f) =
      sphereSmoothCutoff ((j : ℝ) / (N : ℝ)) • zonalProjectionLp n p hn j f := by
  have hB : ∀ t ≥ (2 : ℝ), sphereSmoothCutoff t = 0 := fun _ ht ↦
    sphereSmoothCutoff_eq_zero_of_two_le ht
  have hceil : Nat.ceil (max (2 : ℝ) 0 * (N : ℝ)) = 2 * N := by
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by
      push_cast; ring, Nat.ceil_natCast]
  let g : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (2 * N + 1),
    sphereSmoothCutoff ((k : ℝ) / (N : ℝ)) *
      ((2 * (k : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2)) *
      (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval t
  have hzk : zonalKernel n sphereSmoothCutoff N = g := by
    funext t
    rw [zonalKernel_eq_sum (B := 2) hB hN t, hceil]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hg : ContinuousOn g (Icc (-1 : ℝ) 1) := (by fun_prop : Continuous g).continuousOn
  have hV : sphereDeLaValleePoussinLp n p hn N hN =
      (sphereSurfaceArea n)⁻¹ • zonalConvLp n p (by omega) g hg := by
    rw [sphereDeLaValleePoussinLp_def]
    congr 1
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    have h1 := coeFn_zonalConvLp (n := n) (p := p) (by omega)
      (continuous_zonalKernel (d := n) (B := 2) hB hN).continuousOn u
    have h2 := coeFn_zonalConvLp (n := n) (p := p) (by omega) hg u
    have h12 : zonalConvFun n (zonalKernel n sphereSmoothCutoff N) u =ᵐ[σₛ n]
        zonalConvFun n g u := ae_of_all _ fun x ↦ by
      rw [zonalConvFun_def, zonalConvFun_def, hzk]
    exact h1.trans (h12.trans h2.symm)
  rw [hV]
  have hproj := zonalProjectionLp_zonalConvLp_finsetSum (p := p) hn (2 * N + 1)
    (fun k ↦ sphereSmoothCutoff ((k : ℝ) / (N : ℝ))) j f
  rw [hproj]
  by_cases hj : j < 2 * N + 1
  · simp [hj]
  · have hge2 : (2 : ℝ) ≤ (j : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
      have : (2 * N : ℕ) ≤ j := by omega
      have hcast : ((2 * N : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    simp [hj, sphereSmoothCutoff_eq_zero_of_two_le hge2]

/-- `sphereDeLaValleePoussinLp` maps every `f ∈ L^p(S^{n-1})` into $\Pi_{2N}^n$. -/
theorem sphereDeLaValleePoussinLp_mem_spherePolyLpSubmodule {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (N : ℕ) (hN : 1 ≤ N) (f : Lp ℝ p (σₛ n)) :
    sphereDeLaValleePoussinLp n p hn N hN f ∈ spherePolyLpSubmodule n p (2 * N) := by
  rw [mem_spherePolyLpSubmodule_iff hn]
  intro j hj
  rw [zonalProjectionLp_sphereDeLaValleePoussinLp hn N hN j f]
  have hge2 : (2 : ℝ) ≤ (j : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
    have hcast : ((2 * N : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.le
    push_cast at hcast; linarith
  rw [sphereSmoothCutoff_eq_zero_of_two_le hge2, zero_smul]

/-- Reproduction of spherical polynomials: if `f ∈ spherePolyLpSubmodule n p N`, then
`sphereDeLaValleePoussinLp n p hn N hN f = f`. -/
theorem sphereDeLaValleePoussinLp_eq_self_of_mem_spherePolyLpSubmodule {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) (N : ℕ) (hN : 1 ≤ N) {f : Lp ℝ p (σₛ n)}
    (hf : f ∈ spherePolyLpSubmodule n p N) :
    sphereDeLaValleePoussinLp n p hn N hN f = f := by
  refine sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  rw [map_sub, zonalProjectionLp_sphereDeLaValleePoussinLp hn N hN j f]
  by_cases hj : j ≤ N
  · have hle1 : (j : ℝ) / (N : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_nonneg N)
    rw [sphereSmoothCutoff_eq_one_of_le_one hle1, one_smul, sub_self]
  · rw [(mem_spherePolyLpSubmodule_iff hn).mp hf j (by omega), smul_zero, sub_self]

/-- Spectral orthogonality: whenever `2 * M ≤ N`, `V_M (f - V_N f) = 0`. -/
theorem sphereDeLaValleePoussinLp_comp_sub_eq_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : 2 * M ≤ N) (f : Lp ℝ p (σₛ n)) :
    sphereDeLaValleePoussinLp n p hn M hM (f - sphereDeLaValleePoussinLp n p hn N hN f) = 0 := by
  refine eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  rw [zonalProjectionLp_sphereDeLaValleePoussinLp hn M hM j, map_sub,
    zonalProjectionLp_sphereDeLaValleePoussinLp hn N hN j]
  by_cases hj : j ≤ N
  · have hle1 : (j : ℝ) / (N : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_nonneg N)
    rw [sphereSmoothCutoff_eq_one_of_le_one hle1, one_smul, sub_self, smul_zero]
  · have hge2 : (2 : ℝ) ≤ (j : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
      have hcast : ((2 * M : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 * M ≤ j by omega)
      push_cast at hcast; linarith
    rw [sphereSmoothCutoff_eq_zero_of_two_le hge2, zero_smul]

/-- Commutativity of `sphereDeLaValleePoussinLp` with `sphericalTranslationLp`. -/
theorem commute_sphereDeLaValleePoussinLp_sphericalTranslationLp {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) :
    Commute (sphereDeLaValleePoussinLp n p hn N hN) (sphericalTranslationLp n p hn θ) := by
  refine ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <|
    eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  change zonalProjectionLp n p hn j
    (sphereDeLaValleePoussinLp n p hn N hN (sphericalTranslationLp n p hn θ f) -
      sphericalTranslationLp n p hn θ (sphereDeLaValleePoussinLp n p hn N hN f)) = 0
  rw [map_sub, zonalProjectionLp_sphereDeLaValleePoussinLp,
    zonalProjectionLp_sphericalTranslationLp, zonalProjectionLp_sphericalTranslationLp,
    zonalProjectionLp_sphereDeLaValleePoussinLp, smul_smul, smul_smul, mul_comm, sub_self]

/-- Commutativity of `sphereDeLaValleePoussinLp` with `sphericalDiffOp`. -/
theorem commute_sphereDeLaValleePoussinLp_sphericalDiffOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (N : ℕ) (hN : 1 ≤ N) (r : ℕ) (θ : ℝ) :
    Commute (sphereDeLaValleePoussinLp n p hn N hN) (sphericalDiffOp n p hn r θ) := by
  rw [sphericalDiffOp_def, ← ContinuousLinearMap.one_def]
  exact ((commute_sphereDeLaValleePoussinLp_sphericalTranslationLp hn N hN θ).sub_right
    (Commute.one_right _)).pow_right r

/-- Mutual commutativity of `sphereDeLaValleePoussinLp` across scales `N₁, N₂`. -/
theorem commute_sphereDeLaValleePoussinLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (N₁ N₂ : ℕ) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    Commute (sphereDeLaValleePoussinLp n p hn N₁ hN₁)
      (sphereDeLaValleePoussinLp n p hn N₂ hN₂) := by
  refine ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <|
    eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  change zonalProjectionLp n p hn j
    (sphereDeLaValleePoussinLp n p hn N₁ hN₁ (sphereDeLaValleePoussinLp n p hn N₂ hN₂ f) -
      sphereDeLaValleePoussinLp n p hn N₂ hN₂ (sphereDeLaValleePoussinLp n p hn N₁ hN₁ f)) = 0
  rw [map_sub, zonalProjectionLp_sphereDeLaValleePoussinLp,
    zonalProjectionLp_sphereDeLaValleePoussinLp, zonalProjectionLp_sphereDeLaValleePoussinLp,
    zonalProjectionLp_sphereDeLaValleePoussinLp, smul_smul, smul_smul, mul_comm, sub_self]

/-- **Uniform $L^p$ operator norm bound for `sphereDeLaValleePoussinLp`** (`3 ≤ n`):
there exists `C > 0` depending only on `n` such that `‖V_N‖ ≤ C` for every `1 ≤ p ≤ ∞` and
every `1 ≤ N`. -/
theorem exists_opNorm_sphereDeLaValleePoussinLp_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ C > 0, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) (hN : 1 ≤ N),
      ‖sphereDeLaValleePoussinLp n p hn N hN‖ ≤ C := by
  obtain ⟨C, hCpos, hL1⟩ := integral_abs_zonalKernel_le hn (δ := 1) (B := 2) (c₀ := 1)
    one_pos one_lt_two (sphereSmoothCutoff_contDiff _)
    (fun _ ht ↦ sphereSmoothCutoff_eq_one_of_le_one ht.2)
    (fun _ ht ↦ sphereSmoothCutoff_eq_zero_of_two_le ht)
  refine ⟨C, hCpos, fun p _ N hN ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have harea_pos : 0 < sphereSurfaceArea n := sphereSurfaceArea_pos hn1
  rw [sphereDeLaValleePoussinLp_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr harea_pos)]
  have hcont : Continuous (fun t ↦ |zonalKernel n sphereSmoothCutoff N t|) :=
    (continuous_zonalKernel (B := 2) (fun _ ht ↦ sphereSmoothCutoff_eq_zero_of_two_le ht) hN).abs
  calc (sphereSurfaceArea n)⁻¹ * ‖zonalConvLp n p (by omega) (zonalKernel n sphereSmoothCutoff N) _‖
      ≤ (sphereSurfaceArea n)⁻¹ * (sphereSurfaceArea (n - 1) *
          ∫ θ in (0 : ℝ)..Real.pi,
            |zonalKernel n sphereSmoothCutoff N (Real.cos θ)| * (Real.sin θ) ^ (n - 2)) :=
        mul_le_mul_of_nonneg_left (opNorm_zonalConvLp_le (by omega) _) (inv_pos.mpr harea_pos).le
    _ = sphereZonalNormConst n * ∫ θ in (0 : ℝ)..Real.pi,
          |zonalKernel n sphereSmoothCutoff N (Real.cos θ)| * (Real.sin θ) ^ (n - 2) := by
        rw [sphereZonalNormConst_eq_div_sphereSurfaceArea (by omega), div_eq_inv_mul, mul_assoc]
    _ = ∫ ν : 𝕊 n,
          |zonalKernel n sphereSmoothCutoff N ⟪(northPoleS hn1 : 𝔼 n), (ν : 𝔼 n)⟫|
          ∂uniformSphereMeasure (𝔼 n) :=
        (integral_zonal_uniformSphereMeasure (by omega) (northPoleS hn1)
          hcont.aestronglyMeasurable).symm
    _ ≤ C := hL1 N hN (northPoleS hn1)

/-- Active non-vacuity witness: `sphereDeLaValleePoussinLp` at scale `N = 1` reproduces
`firstCoordHarmonic` identically. -/
theorem sphereDeLaValleePoussinLp_firstCoordHarmonic_eq_self {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) :
    sphereDeLaValleePoussinLp n p hn 1 le_rfl
        (ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega))) =
      ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega)) :=
  sphereDeLaValleePoussinLp_eq_self_of_mem_spherePolyLpSubmodule hn 1 le_rfl <|
    Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem le_rfl <|
      mem_sphericalHarmonicLpSubmoduleP_iff.mpr
        ⟨firstCoordHarmonic n (by omega),
          firstCoordHarmonic_mem_sphericalHarmonicSubmodule (by omega), rfl⟩

end DeLaValleePoussin

/-! ### Section 3: Boolean spherical mean operators and cap localization -/

section BooleanMean

/-- Order-`r` Boolean spherical mean operator on $L^p(\mathbb{S}^{n-1})$:
$B_{r,\theta} = I - (-1)^r \Delta_\theta^r = \sum_{m=1}^r (-1)^{m+1} \binom{r}{m} S_\theta^m$. -/
def sphericalBooleanMeanLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) (θ : ℝ) :
    Lp ℝ p (σₛ n) →L[ℝ] Lp ℝ p (σₛ n) :=
  ContinuousLinearMap.id ℝ (Lp ℝ p (σₛ n)) - (-1 : ℝ) ^ r • sphericalDiffOp n p hn r θ

/-- Definitional unfolding of `MvPolynomial.sphericalBooleanMeanLp`. -/
theorem sphericalBooleanMeanLp_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (θ : ℝ) :
    sphericalBooleanMeanLp n p hn r θ =
      ContinuousLinearMap.id ℝ (Lp ℝ p (σₛ n)) - (-1 : ℝ) ^ r • sphericalDiffOp n p hn r θ := rfl

@[simp, grind =] theorem sphericalBooleanMeanLp_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (θ : ℝ) :
    sphericalBooleanMeanLp n p hn 0 θ = 0 := by
  simp [sphericalBooleanMeanLp_def]

@[simp, grind =] theorem sphericalBooleanMeanLp_one {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (θ : ℝ) :
    sphericalBooleanMeanLp n p hn 1 θ = sphericalTranslationLp n p hn θ := by
  ext f
  simp [sphericalBooleanMeanLp_def]

/-- Remainder identity $I - B_{r,\theta} = (-1)^r \Delta_\theta^r$. -/
theorem id_sub_sphericalBooleanMeanLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (θ : ℝ) :
    ContinuousLinearMap.id ℝ (Lp ℝ p (σₛ n)) - sphericalBooleanMeanLp n p hn r θ =
      (-1 : ℝ) ^ r • sphericalDiffOp n p hn r θ := by
  rw [sphericalBooleanMeanLp_def, sub_sub_cancel]

/-- Exact norm identity `‖f - B_{r,θ} f‖ = ‖Δ_θ^r f‖`. -/
theorem norm_sub_sphericalBooleanMeanLp_eq {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (θ : ℝ) (f : Lp ℝ p (σₛ n)) :
    ‖f - sphericalBooleanMeanLp n p hn r θ f‖ = ‖sphericalDiffOp n p hn r θ f‖ := by
  have h : f - sphericalBooleanMeanLp n p hn r θ f =
      (-1 : ℝ) ^ r • sphericalDiffOp n p hn r θ f := by
    have h' := DFunLike.congr_fun (id_sub_sphericalBooleanMeanLp (p := p) hn r θ) f
    simpa using h'
  rw [h, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Uniform $L^p$ operator norm bound `‖B_{r,θ}‖ ≤ 1 + 2^r`. -/
theorem opNorm_sphericalBooleanMeanLp_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (θ : ℝ) :
    ‖sphericalBooleanMeanLp n p hn r θ‖ ≤ 1 + (2 : ℝ) ^ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [sphericalBooleanMeanLp_def, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
  calc ‖f - (-1 : ℝ) ^ r • sphericalDiffOp n p hn r θ f‖
      ≤ ‖f‖ + ‖(-1 : ℝ) ^ r • sphericalDiffOp n p hn r θ f‖ := norm_sub_le _ _
    _ = ‖f‖ + ‖sphericalDiffOp n p hn r θ f‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ‖f‖ + (2 : ℝ) ^ r * ‖f‖ := add_le_add_right (norm_sphericalDiffOp_le hn r θ f) _
    _ = (1 + (2 : ℝ) ^ r) * ‖f‖ := by ring

/-- Spectral multiplier of `sphericalBooleanMeanLp` on degree-`j` harmonics:
$Y_j(B_{r,\theta} f) = (1 - (1 - P_j^n(\cos \theta))^r) Y_j f$. -/
theorem zonalProjectionLp_sphericalBooleanMeanLp {n j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) (θ : ℝ) (f : Lp ℝ p (σₛ n)) :
    zonalProjectionLp n p hn j (sphericalBooleanMeanLp n p hn r θ f) =
      (1 - (1 - (sphericalLegendrePoly n j).eval (Real.cos θ)) ^ r) •
        zonalProjectionLp n p hn j f := by
  rw [sphericalBooleanMeanLp_def, sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub,
    map_smul, zonalProjectionLp_sphericalDiffOp, smul_smul]
  have hsign : (-1 : ℝ) ^ r * ((sphericalLegendrePoly n j).eval (Real.cos θ) - 1) ^ r =
      (1 - (sphericalLegendrePoly n j).eval (Real.cos θ)) ^ r := by
    rw [← mul_pow]; congr 1; ring
  rw [hsign, sub_smul, one_smul]

/-- Spectral multiplier of `sphericalBooleanMeanLp ^ L` on degree-`j` harmonics. -/
theorem zonalProjectionLp_sphericalBooleanMeanLp_pow {n j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (r L : ℕ) (θ : ℝ) (f : Lp ℝ p (σₛ n)) :
    zonalProjectionLp n p hn j (((sphericalBooleanMeanLp n p hn r θ) ^ L) f) =
      (1 - (1 - (sphericalLegendrePoly n j).eval (Real.cos θ)) ^ r) ^ L •
        zonalProjectionLp n p hn j f := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      zonalProjectionLp_sphericalBooleanMeanLp, ih, smul_smul, pow_succ']

/-- Commutativity of `sphericalBooleanMeanLp` with `sphereDeLaValleePoussinLp`. -/
theorem commute_sphericalBooleanMeanLp_sphereDeLaValleePoussinLp {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) (θ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    Commute (sphericalBooleanMeanLp n p hn r θ) (sphereDeLaValleePoussinLp n p hn N hN) := by
  rw [sphericalBooleanMeanLp_def, ← ContinuousLinearMap.one_def]
  exact (Commute.one_left _).sub_left
    ((commute_sphereDeLaValleePoussinLp_sphericalDiffOp hn N hN r θ).symm.smul_left _)

/-- Iterated Boolean remainder bound: for every `L : ℕ`,
`‖f - (B_{r,θ} ^ L) f‖ ≤ (L : ℝ) * (1 + 2^r) ^ L * ‖Δ_θ^r f‖`. -/
theorem norm_sub_sphericalBooleanMeanLp_pow_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r L : ℕ) (θ : ℝ) (f : Lp ℝ p (σₛ n)) :
    ‖f - ((sphericalBooleanMeanLp n p hn r θ) ^ L) f‖ ≤
      (L : ℝ) * (1 + (2 : ℝ) ^ r) ^ L * ‖sphericalDiffOp n p hn r θ f‖ := by
  set B := sphericalBooleanMeanLp n p hn r θ
  have hB : ‖B‖ ≤ 1 + (2 : ℝ) ^ r := opNorm_sphericalBooleanMeanLp_le hn r θ
  have h1le : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ r := le_add_of_nonneg_right (by positivity)
  induction L with
  | zero => simp
  | succ L ih =>
    have hsplit : f - (B ^ (L + 1)) f = (f - B f) + B (f - (B ^ L) f) := by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [hsplit]
    have hstep1 : ‖f - B f‖ = ‖sphericalDiffOp n p hn r θ f‖ :=
      norm_sub_sphericalBooleanMeanLp_eq hn r θ f
    have hstep2 : ‖B (f - (B ^ L) f)‖ ≤ (1 + (2 : ℝ) ^ r) * ‖f - (B ^ L) f‖ :=
      (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    have hpow : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ r) ^ (L + 1) := one_le_pow₀ h1le
    calc ‖(f - B f) + B (f - (B ^ L) f)‖
        ≤ ‖f - B f‖ + ‖B (f - (B ^ L) f)‖ := norm_add_le _ _
      _ ≤ ‖sphericalDiffOp n p hn r θ f‖ +
            (1 + (2 : ℝ) ^ r) * ((L : ℝ) * (1 + (2 : ℝ) ^ r) ^ L *
              ‖sphericalDiffOp n p hn r θ f‖) := by
          rw [hstep1]
          exact add_le_add_right (hstep2.trans (mul_le_mul_of_nonneg_left ih (by positivity))) _
      _ ≤ (1 + (2 : ℝ) ^ r) ^ (L + 1) * ‖sphericalDiffOp n p hn r θ f‖ +
            (L : ℝ) * (1 + (2 : ℝ) ^ r) ^ (L + 1) * ‖sphericalDiffOp n p hn r θ f‖ := by
          have h1 : ‖sphericalDiffOp n p hn r θ f‖ ≤
              (1 + (2 : ℝ) ^ r) ^ (L + 1) * ‖sphericalDiffOp n p hn r θ f‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hpow
          have h2 : (1 + (2 : ℝ) ^ r) * ((L : ℝ) * (1 + (2 : ℝ) ^ r) ^ L *
                ‖sphericalDiffOp n p hn r θ f‖) =
              (L : ℝ) * (1 + (2 : ℝ) ^ r) ^ (L + 1) * ‖sphericalDiffOp n p hn r θ f‖ := by
            rw [pow_succ']; ring
          linarith
      _ = ((L + 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ r) ^ (L + 1) *
            ‖sphericalDiffOp n p hn r θ f‖ := by push_cast; ring

/-- Pointwise order-`r` Boolean spherical mean on functions `(𝕊 n) → ℝ`:
$B_{r,\theta} f(x) = \sum_{m=1}^r (-1)^{m+1} \binom{r}{m} (S_\theta^{[m]} f)(x)$. -/
def sphericalBooleanMeanFun (n r : ℕ) (θ : ℝ) (f : (𝕊 n) → ℝ) (x : 𝕊 n) : ℝ :=
  ∑ m ∈ Finset.Icc 1 r,
    ((-1 : ℝ) ^ (m + 1) * (r.choose m : ℝ)) * ((sphericalTranslationFun n θ)^[m] f x)

/-- Definitional unfolding of `MvPolynomial.sphericalBooleanMeanFun`. -/
theorem sphericalBooleanMeanFun_def (n r : ℕ) (θ : ℝ) (f : (𝕊 n) → ℝ) (x : 𝕊 n) :
    sphericalBooleanMeanFun n r θ f x =
      ∑ m ∈ Finset.Icc 1 r,
        ((-1 : ℝ) ^ (m + 1) * (r.choose m : ℝ)) * ((sphericalTranslationFun n θ)^[m] f x) := rfl

private lemma arccos_inner_triangle {n : ℕ} (x y z : 𝕊 n) :
    Real.arccos ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ≤
      Real.arccos ⟪(x : 𝔼 n), (z : 𝔼 n)⟫ + Real.arccos ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ := by
  set a : ℝ := Real.arccos ⟪(x : 𝔼 n), (z : 𝔼 n)⟫
  set b : ℝ := Real.arccos ⟪(z : 𝔼 n), (y : 𝔼 n)⟫
  by_cases hab : a + b ≤ Real.pi
  · have hxz := inner_mem_Icc_of_mem_sphere x z
    have hzy := inner_mem_Icc_of_mem_sphere z y
    let u : 𝔼 n := (x : 𝔼 n) - ⟪(x : 𝔼 n), (z : 𝔼 n)⟫ • (z : 𝔼 n)
    let v : 𝔼 n := (y : 𝔼 n) - ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ • (z : 𝔼 n)
    have hu_sq : ‖u‖ ^ 2 = 1 - ⟪(x : 𝔼 n), (z : 𝔼 n)⟫ ^ 2 := by
      simp only [u, norm_sub_sq_real, norm_eq_of_mem_sphere x, one_pow, inner_smul_right,
        norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_eq_abs, sq_abs]; ring
    have hv_sq : ‖v‖ ^ 2 = 1 - ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ ^ 2 := by
      simp only [v, norm_sub_sq_real, norm_eq_of_mem_sphere y, one_pow, inner_smul_right,
        real_inner_comm (y : 𝔼 n) (z : 𝔼 n), norm_smul, norm_eq_of_mem_sphere z, mul_one,
        Real.norm_eq_abs, sq_abs]; ring
    have huv : ⟪u, v⟫ =
        ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ - ⟪(x : 𝔼 n), (z : 𝔼 n)⟫ * ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ := by
      simp only [u, v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow, mul_one,
        real_inner_comm (y : 𝔼 n) (z : 𝔼 n), RCLike.conj_to_real]; ring
    have hcs : |⟪u, v⟫| ≤ Real.sin a * Real.sin b := by
      calc |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
        _ = Real.sqrt (‖u‖ ^ 2) * Real.sqrt (‖v‖ ^ 2) := by
            rw [Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)]
        _ = Real.sin a * Real.sin b := by rw [hu_sq, hv_sq, Real.sin_arccos, Real.sin_arccos]
    have hcos_le : Real.cos (a + b) ≤ ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ := by
      rw [Real.cos_add, Real.cos_arccos hxz.1 hxz.2, Real.cos_arccos hzy.1 hzy.2]
      linarith [(abs_le.mp hcs).1, huv]
    rw [← Real.arccos_cos (add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)) hab]
    exact Real.arccos_le_arccos hcos_le
  · exact (Real.arccos_le_pi _).trans (le_of_not_ge hab)

private lemma abs_sphericalTranslationFun_le_of_compl_cap {n : ℕ} (hn : 2 ≤ n) (θ R M : ℝ)
    {f : (𝕊 n) → ℝ} (hf : Continuous f) (y : 𝕊 n)
    (hbound : ∀ z : 𝕊 n, R ≤ Real.arccos ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ → |f z| ≤ M)
    {x : 𝕊 n} (hx : R + |θ| ≤ Real.arccos ⟪(x : 𝔼 n), (y : 𝔼 n)⟫) :
    |sphericalTranslationFun n θ f x| ≤ M := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
  rw [sphericalTranslationFun_def hn1]
  have hcos_le : Real.arccos (Real.cos θ) ≤ |θ| := by
    rw [← Real.cos_abs]
    by_cases hpi : |θ| ≤ Real.pi
    · rw [Real.arccos_cos (abs_nonneg θ) hpi]
    · exact (Real.arccos_le_pi _).trans (le_of_not_ge hpi)
  have hpt : ∀ ξ : 𝕊 (n - 1), |f (geodesicPoint hn1 θ x ξ)| ≤ M := fun ξ ↦ by
    refine hbound _ ?_
    have hxz : Real.arccos ⟪(x : 𝔼 n), (geodesicPoint hn1 θ x ξ : 𝔼 n)⟫ ≤ |θ| := by
      rw [inner_geodesicPoint hn1 θ x ξ]; exact hcos_le
    linarith [arccos_inner_triangle x y (geodesicPoint hn1 θ x ξ)]
  have hint : Integrable (fun ξ : 𝕊 (n - 1) ↦ |f (geodesicPoint hn1 θ x ξ)|)
      (uniformSphereMeasure (𝔼 (n - 1))) :=
    ((hf.comp (continuous_geodesicPoint_right hn1 θ x)).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc |∫ ξ : 𝕊 (n - 1), f (geodesicPoint hn1 θ x ξ) ∂uniformSphereMeasure (𝔼 (n - 1))|
      ≤ ∫ ξ : 𝕊 (n - 1), |f (geodesicPoint hn1 θ x ξ)| ∂uniformSphereMeasure (𝔼 (n - 1)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ξ : 𝕊 (n - 1), M ∂uniformSphereMeasure (𝔼 (n - 1)) :=
        integral_mono hint (integrable_const M) hpt
    _ = M := by simp

private lemma continuous_iterate_sphericalTranslationFun {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) (m : ℕ)
    {f : (𝕊 n) → ℝ} (hf : Continuous f) :
    Continuous ((sphericalTranslationFun n θ)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact continuous_sphericalTranslationFun hn θ ih

private lemma abs_iterate_sphericalTranslationFun_le_of_compl_cap {n : ℕ} (hn : 2 ≤ n)
    (θ : ℝ) (m : ℕ) {R M : ℝ} {f : (𝕊 n) → ℝ} (hf : Continuous f) (y : 𝕊 n)
    (hbound : ∀ z : 𝕊 n, R ≤ Real.arccos ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ → |f z| ≤ M)
    {x : 𝕊 n} (hx : R + (m : ℝ) * |θ| ≤ Real.arccos ⟪(x : 𝔼 n), (y : 𝔼 n)⟫) :
    |(sphericalTranslationFun n θ)^[m] f x| ≤ M := by
  induction m generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero] at hx ⊢
    exact hbound x hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine abs_sphericalTranslationFun_le_of_compl_cap hn θ (R + (m : ℝ) * |θ|) M
      (continuous_iterate_sphericalTranslationFun hn θ m hf) y (fun z hz ↦ ih hz) ?_
    push_cast at hx
    linarith

private lemma continuous_sphericalBooleanMeanFun {n : ℕ} (hn : 2 ≤ n) (r : ℕ) (θ : ℝ)
    {f : (𝕊 n) → ℝ} (hf : Continuous f) :
    Continuous (sphericalBooleanMeanFun n r θ f) := by
  change Continuous fun x ↦ ∑ m ∈ Finset.Icc 1 r,
    ((-1 : ℝ) ^ (m + 1) * (r.choose m : ℝ)) * ((sphericalTranslationFun n θ)^[m] f x)
  exact continuous_finsetSum _ fun m _ ↦
    continuous_const.mul (continuous_iterate_sphericalTranslationFun hn θ m hf)

private lemma continuous_iterate_sphericalBooleanMeanFun {n : ℕ} (hn : 2 ≤ n) (r L : ℕ) (θ : ℝ)
    {f : (𝕊 n) → ℝ} (hf : Continuous f) :
    Continuous ((sphericalBooleanMeanFun n r θ)^[L] f) := by
  induction L with
  | zero => exact hf
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    exact continuous_sphericalBooleanMeanFun hn r θ ih

private lemma abs_sphericalBooleanMeanFun_le_of_compl_cap {n : ℕ} (hn : 2 ≤ n) (r : ℕ) (θ : ℝ)
    {R M : ℝ} (hM : 0 ≤ M) {f : (𝕊 n) → ℝ} (hf : Continuous f) (y : 𝕊 n)
    (hbound : ∀ z : 𝕊 n, R ≤ Real.arccos ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ → |f z| ≤ M)
    {x : 𝕊 n} (hx : R + (r : ℝ) * |θ| ≤ Real.arccos ⟪(x : 𝔼 n), (y : 𝔼 n)⟫) :
    |sphericalBooleanMeanFun n r θ f x| ≤ (2 : ℝ) ^ r * M := by
  rw [sphericalBooleanMeanFun_def]
  have hsum_choose : ∑ m ∈ Finset.Icc 1 r, (r.choose m : ℝ) ≤ (2 : ℝ) ^ r := by
    have hsub : Finset.Icc 1 r ⊆ Finset.range (r + 1) := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    calc ∑ m ∈ Finset.Icc 1 r, (r.choose m : ℝ)
        ≤ ∑ m ∈ Finset.range (r + 1), (r.choose m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      _ = (2 : ℝ) ^ r := by exact_mod_cast Nat.sum_range_choose r
  calc |∑ m ∈ Finset.Icc 1 r,
          ((-1 : ℝ) ^ (m + 1) * (r.choose m : ℝ)) * ((sphericalTranslationFun n θ)^[m] f x)|
      ≤ ∑ m ∈ Finset.Icc 1 r,
          |((-1 : ℝ) ^ (m + 1) * (r.choose m : ℝ)) * ((sphericalTranslationFun n θ)^[m] f x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 r, (r.choose m : ℝ) * M := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        have hmr : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
        have hxm : R + (m : ℝ) * |θ| ≤ Real.arccos ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ := by
          nlinarith [abs_nonneg θ]
        exact mul_le_mul_of_nonneg_left
          (abs_iterate_sphericalTranslationFun_le_of_compl_cap hn θ m hf y hbound hxm)
          (Nat.cast_nonneg _)
    _ = (∑ m ∈ Finset.Icc 1 r, (r.choose m : ℝ)) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ r * M := mul_le_mul_of_nonneg_right hsum_choose hM

/-- Geodesic cap-complement localization bound for iterates of `sphericalBooleanMeanFun`:
if `|f z| ≤ M` whenever `arccos ⟪z, y⟫ ≥ R`, then `|(B_{r,θ}^[L] f) x| ≤ (2^r)^L * M` whenever
`arccos ⟪x, y⟫ ≥ R + L * r * |θ|`. -/
theorem abs_iterate_sphericalBooleanMeanFun_le_of_compl_cap {n : ℕ} (hn : 2 ≤ n) (r L : ℕ)
    (θ : ℝ) {R M : ℝ} (hM : 0 ≤ M) {f : (𝕊 n) → ℝ} (hf : Continuous f) (y : 𝕊 n)
    (hbound : ∀ z : 𝕊 n, R ≤ Real.arccos ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ → |f z| ≤ M)
    {x : 𝕊 n} (hx : R + (L : ℝ) * (r : ℝ) * |θ| ≤ Real.arccos ⟪(x : 𝔼 n), (y : 𝔼 n)⟫) :
    |(sphericalBooleanMeanFun n r θ)^[L] f x| ≤ ((2 : ℝ) ^ r) ^ L * M := by
  induction L generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero, pow_zero,
      one_mul] at hx ⊢
    exact hbound x hx
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    have hstep := abs_sphericalBooleanMeanFun_le_of_compl_cap hn r θ
      (R := R + (L : ℝ) * (r : ℝ) * |θ|) (M := ((2 : ℝ) ^ r) ^ L * M) (by positivity)
      (continuous_iterate_sphericalBooleanMeanFun hn r L θ hf) y (fun z hz ↦ ih hz)
      (by push_cast at hx; linarith)
    exact hstep.trans_eq (by rw [pow_succ']; ring)

private lemma boolean_binom_identity (r : ℕ) (lam : ℝ) :
    ∑ m ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (m + 1) * (r.choose m : ℝ)) * lam ^ m =
      1 - (1 - lam) ^ r := by
  have h1 : (1 - lam) ^ r =
      ∑ m ∈ Finset.range (r + 1), ((-1 : ℝ) ^ m * (r.choose m : ℝ)) * lam ^ m := by
    rw [show (1 : ℝ) - lam = -lam + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [neg_pow]; ring
  have hsplit : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at h1
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h1
  have hneg : ∑ m ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ (m + 1) * (r.choose m : ℝ)) * lam ^ m =
      -(∑ m ∈ Finset.Icc 1 r, ((-1 : ℝ) ^ m * (r.choose m : ℝ)) * lam ^ m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pow_succ]; ring
  linarith

/-- Pointwise spectral action of `(sphericalBooleanMeanFun n r θ)^[L]` on a finite linear
combination of zonal harmonics. -/
theorem iterate_sphericalBooleanMeanFun_finsetSum_zonalHarmonic {n : ℕ} (hn : 3 ≤ n)
    (r L : ℕ) (θ : ℝ) (M : ℕ) (a : ℕ → ℝ) (y x : 𝕊 n) :
    (sphericalBooleanMeanFun n r θ)^[L]
      (fun z : 𝕊 n ↦ ∑ k ∈ Finset.range M, a k * (zonalHarmonic k y : C(𝕊 n, ℝ)) z) x =
      ∑ k ∈ Finset.range M,
        (1 - (1 - (sphericalLegendrePoly n k).eval (Real.cos θ)) ^ r) ^ L *
          a k * (zonalHarmonic k y : C(𝕊 n, ℝ)) x := by
  have hlin_trans : ∀ (m : ℕ) (c : ℕ → ℝ),
      (sphericalTranslationFun n θ)^[m]
        (fun z : 𝕊 n ↦ ∑ k ∈ Finset.range M, c k * (zonalHarmonic k y : C(𝕊 n, ℝ)) z) =
      fun z : 𝕊 n ↦ ∑ k ∈ Finset.range M,
        ((sphericalLegendrePoly n k).eval (Real.cos θ)) ^ m *
          (c k * (zonalHarmonic k y : C(𝕊 n, ℝ)) z) := by
    intro m c
    induction m with
    | zero => funext z; simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      funext z
      rw [sphericalTranslationFun_def (by omega)]
      have hint (k : ℕ) : Integrable (fun ξ : 𝕊 (n - 1) ↦
          ((sphericalLegendrePoly n k).eval (Real.cos θ)) ^ m *
            (c k * (zonalHarmonic k y : C(𝕊 n, ℝ)) (geodesicPoint (by omega) θ z ξ)))
          (uniformSphereMeasure (𝔼 (n - 1))) :=
        ((continuous_const.mul (continuous_const.mul
          ((zonalHarmonic k y : C(𝕊 n, ℝ)).continuous.comp
            (continuous_geodesicPoint_right (by omega) θ z)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      rw [integral_finsetSum _ fun k _ ↦ hint k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, integral_const_mul]
      have hzk := sphericalTranslationFun_of_mem_sphericalHarmonicSubmodule hn θ
        (zonalHarmonic k y).2 z
      rw [sphericalTranslationFun_def (by omega)] at hzk
      rw [hzk, pow_succ']; ring
  have hstep : ∀ (c : ℕ → ℝ),
      sphericalBooleanMeanFun n r θ
        (fun z : 𝕊 n ↦ ∑ k ∈ Finset.range M, c k * (zonalHarmonic k y : C(𝕊 n, ℝ)) z) =
      fun z : 𝕊 n ↦ ∑ k ∈ Finset.range M,
        ((1 - (1 - (sphericalLegendrePoly n k).eval (Real.cos θ)) ^ r) * c k) *
          (zonalHarmonic k y : C(𝕊 n, ℝ)) z := fun c ↦ by
    funext z
    rw [sphericalBooleanMeanFun_def]
    simp_rw [hlin_trans, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac : ∑ m ∈ Finset.Icc 1 r,
        ((-1 : ℝ) ^ (m + 1) * (r.choose m : ℝ)) *
          (((sphericalLegendrePoly n k).eval (Real.cos θ)) ^ m *
            (c k * (zonalHarmonic k y : C(𝕊 n, ℝ)) z)) =
        (∑ m ∈ Finset.Icc 1 r,
          ((-1 : ℝ) ^ (m + 1) * (r.choose m : ℝ)) *
            ((sphericalLegendrePoly n k).eval (Real.cos θ)) ^ m) *
          (c k * (zonalHarmonic k y : C(𝕊 n, ℝ)) z) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfac, boolean_binom_identity]
    ring
  have hind : ∀ (L' : ℕ) (c : ℕ → ℝ),
      (sphericalBooleanMeanFun n r θ)^[L']
        (fun z : 𝕊 n ↦ ∑ k ∈ Finset.range M, c k * (zonalHarmonic k y : C(𝕊 n, ℝ)) z) =
      fun z : 𝕊 n ↦ ∑ k ∈ Finset.range M,
        (1 - (1 - (sphericalLegendrePoly n k).eval (Real.cos θ)) ^ r) ^ L' *
          c k * (zonalHarmonic k y : C(𝕊 n, ℝ)) z := fun L' ↦ by
    induction L' with
    | zero => intro c; funext z; simp
    | succ L' ih =>
      intro c
      rw [Function.iterate_succ_apply, hstep c, ih]
      funext z
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]; ring
  exact congrFun (hind L a) x

end BooleanMean

end MvPolynomial
