module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Minimal Surfaces, the Hopf Differential, and Hyperelliptic Quadratic Differentials

Pointwise conformal energy-area defect identities and Hopf differential factorizations in
`EuclideanSpace ℝ (Fin n)`, planarity-colinearity equivalence for weakly conformal holomorphic
curves `v : ℂ → Fin n → ℂ` on preconnected sets, Weingarten curvature identities, `(ℤ/2ℤ)ⁿ`
coordinate reflection cocycles, isotropic obstructions in `ℂ³`, and hyperelliptic quadratic
differential polynomial families (`namespace Complex`).

## Main declarations
- `Complex.vecDirichletEnergyDensity`, `Complex.vecAreaDensity`, `Complex.vecHopfDiff`,
  `Complex.vecHolomorphicDeriv`, `Complex.vecDirichletEnergyDensity_eq_vecAreaDensity_iff`,
  `Complex.IsRealTwoPlaneValued`, `Complex.AreComplexColinearOn`,
  `Complex.isRealTwoPlaneValued_iff_areComplexColinearOn`.
- `Complex.frobSq_eq_two_mul_abs_det`, `Complex.coordReflectionMatrix_mulVec_crossProduct`,
  `Complex.exists_colinear_of_isotropic_fin_three`, `Complex.genusTwoQuadPoly_prod_eq`,
  `Complex.genusTwoQuadPoly_not_isSquare`, `Complex.genusThreeQuadPoly_linearIndependent`.
-/

public section

open InnerProductSpace Polynomial
open scoped Matrix RealInnerProductSpace

namespace Complex

/-! ### Part 1: Conformal energy-area inequality and Hopf differential in `ℝⁿ` -/

section HopfEnergyArea
variable {n : ℕ}

/-- Pointwise Dirichlet energy density `(‖u‖² + ‖v‖²) / 2` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def vecDirichletEnergyDensity (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2

theorem vecDirichletEnergyDensity_def (u v : EuclideanSpace ℝ (Fin n)) :
    vecDirichletEnergyDensity u v = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by rfl

@[simp, grind =] theorem vecDirichletEnergyDensity_zero_left (v : EuclideanSpace ℝ (Fin n)) :
    vecDirichletEnergyDensity 0 v = ‖v‖ ^ 2 / 2 := by simp [vecDirichletEnergyDensity_def]

@[simp, grind =] theorem vecDirichletEnergyDensity_zero_right (u : EuclideanSpace ℝ (Fin n)) :
    vecDirichletEnergyDensity u 0 = ‖u‖ ^ 2 / 2 := by simp [vecDirichletEnergyDensity_def]

/-- Nonnegativity of `Complex.vecDirichletEnergyDensity`. -/
theorem vecDirichletEnergyDensity_nonneg (u v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ vecDirichletEnergyDensity u v := by rw [vecDirichletEnergyDensity_def]; positivity

/-- Pointwise Jacobian area density `√(‖u‖² ‖v‖² - ⟪u, v⟫²)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def vecAreaDensity (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2)

theorem vecAreaDensity_def (u v : EuclideanSpace ℝ (Fin n)) :
    vecAreaDensity u v = Real.sqrt (‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2) := by rfl

@[simp, grind =] theorem vecAreaDensity_zero_left (v : EuclideanSpace ℝ (Fin n)) :
    vecAreaDensity 0 v = 0 := by simp [vecAreaDensity_def]

@[simp, grind =] theorem vecAreaDensity_zero_right (u : EuclideanSpace ℝ (Fin n)) :
    vecAreaDensity u 0 = 0 := by simp [vecAreaDensity_def]

@[simp, grind =] theorem vecAreaDensity_self (u : EuclideanSpace ℝ (Fin n)) :
    vecAreaDensity u u = 0 := by
  rw [vecAreaDensity_def, real_inner_self_eq_norm_sq]; ring_nf; exact Real.sqrt_zero

/-- Nonnegativity of `Complex.vecAreaDensity`. -/
theorem vecAreaDensity_nonneg (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ vecAreaDensity u v :=
  Real.sqrt_nonneg _

/-- Cauchy-Schwarz guard ensuring `vecAreaDensity u v ^ 2 = ‖u‖² ‖v‖² - ⟪u, v⟫²`. -/
theorem vecAreaDensity_sq (u v : EuclideanSpace ℝ (Fin n)) :
    vecAreaDensity u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  rw [vecAreaDensity_def, Real.sq_sqrt]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  rw [sq_abs] at hsq; linarith [mul_pow ‖u‖ ‖v‖ 2]

/-- Pointwise Hopf differential coefficient `((‖u‖² - ‖v‖²) / 4) - (⟪u, v⟫ / 2) I`. -/
noncomputable def vecHopfDiff (u v : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((‖u‖ ^ 2 - ‖v‖ ^ 2) / 4 : ℝ) : ℂ) - ((inner ℝ u v / 2 : ℝ) : ℂ) * Complex.I

theorem vecHopfDiff_def (u v : EuclideanSpace ℝ (Fin n)) : vecHopfDiff u v =
    (((‖u‖ ^ 2 - ‖v‖ ^ 2) / 4 : ℝ) : ℂ) - ((inner ℝ u v / 2 : ℝ) : ℂ) * Complex.I := by rfl

@[simp, grind =] theorem vecHopfDiff_re (u v : EuclideanSpace ℝ (Fin n)) :
    (vecHopfDiff u v).re = (‖u‖ ^ 2 - ‖v‖ ^ 2) / 4 := by
  simp only [vecHopfDiff_def, sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_zero]; ring

@[simp, grind =] theorem vecHopfDiff_im (u v : EuclideanSpace ℝ (Fin n)) :
    (vecHopfDiff u v).im = -(inner ℝ u v / 2) := by
  simp only [vecHopfDiff_def, sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero, zero_sub]

@[simp, grind =] theorem vecHopfDiff_zero_left (v : EuclideanSpace ℝ (Fin n)) :
    vecHopfDiff 0 v = ((-(‖v‖ ^ 2 / 4) : ℝ) : ℂ) := by
  rw [vecHopfDiff_def, norm_zero, inner_zero_left]; push_cast; ring

@[simp, grind =] theorem vecHopfDiff_zero_right (u : EuclideanSpace ℝ (Fin n)) :
    vecHopfDiff u 0 = ((‖u‖ ^ 2 / 4 : ℝ) : ℂ) := by
  rw [vecHopfDiff_def, norm_zero, inner_zero_right]; push_cast; ring

/-- Complex `(1, 0)`-derivative vector `i ↦ (u i - I * v i) / 2` in `Fin n → ℂ`. -/
noncomputable def vecHolomorphicDeriv (u v : EuclideanSpace ℝ (Fin n)) : Fin n → ℂ :=
  fun i ↦ ((u i : ℂ) - Complex.I * (v i : ℂ)) / 2

theorem vecHolomorphicDeriv_def (u v : EuclideanSpace ℝ (Fin n)) :
    vecHolomorphicDeriv u v = fun i ↦ ((u i : ℂ) - Complex.I * (v i : ℂ)) / 2 := by rfl

@[simp, grind =] theorem vecHolomorphicDeriv_apply (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecHolomorphicDeriv u v i = ((u i : ℂ) - Complex.I * (v i : ℂ)) / 2 := by rfl

/-- Complex factorization of the Hopf differential as `∑ i, (vecHolomorphicDeriv u v i)²`. -/
theorem vecHopfDiff_eq_sum_sq (u v : EuclideanSpace ℝ (Fin n)) :
    vecHopfDiff u v = ∑ i : Fin n, (vecHolomorphicDeriv u v i) ^ 2 := by
  have hcoord (x y : ℝ) : (((x : ℂ) - Complex.I * (y : ℂ)) / 2) ^ 2 =
      (((x ^ 2 - y ^ 2) / 4 : ℝ) : ℂ) - ((y * x / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination ((y : ℂ) ^ 2 / 4) * (Complex.I_sq : Complex.I ^ 2 = -1)
  simp_rw [vecHolomorphicDeriv_apply, hcoord]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, vecHopfDiff_def,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]; push_cast
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_sub_distrib]

/-- Complex factorization of Dirichlet energy as `2 * ∑ i, ‖vecHolomorphicDeriv u v i‖²`. -/
theorem vecDirichletEnergyDensity_eq_two_mul_sum_norm_sq (u v : EuclideanSpace ℝ (Fin n)) :
    vecDirichletEnergyDensity u v = 2 * ∑ i : Fin n, ‖vecHolomorphicDeriv u v i‖ ^ 2 := by
  rw [vecDirichletEnergyDensity_def, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecHolomorphicDeriv_apply, ← Complex.normSq_eq_norm_sq]
  simp only [map_div₀, Complex.normSq_apply, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    sub_im, mul_im]; norm_num; ring

/-- Exact defect identity `e(u, v)² - a(u, v)² = 4 ‖φ(u, v)‖²`. -/
theorem vecDirichletEnergyDensity_sq_sub_vecAreaDensity_sq (u v : EuclideanSpace ℝ (Fin n)) :
    vecDirichletEnergyDensity u v ^ 2 - vecAreaDensity u v ^ 2 = 4 * ‖vecHopfDiff u v‖ ^ 2 := by
  rw [vecDirichletEnergyDensity_def, vecAreaDensity_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, vecHopfDiff_re, vecHopfDiff_im]; ring

/-- Pointwise conformal energy-area inequality: area density never exceeds energy density. -/
theorem vecAreaDensity_le_vecDirichletEnergyDensity (u v : EuclideanSpace ℝ (Fin n)) :
    vecAreaDensity u v ≤ vecDirichletEnergyDensity u v :=
  (sq_le_sq₀ (vecAreaDensity_nonneg u v) (vecDirichletEnergyDensity_nonneg u v)).mp
    (by linarith [vecDirichletEnergyDensity_sq_sub_vecAreaDensity_sq u v,
      sq_nonneg ‖vecHopfDiff u v‖])

/-- Equality of Dirichlet energy and area density holds iff the Hopf differential vanishes. -/
theorem vecDirichletEnergyDensity_eq_vecAreaDensity_iff (u v : EuclideanSpace ℝ (Fin n)) :
    vecDirichletEnergyDensity u v = vecAreaDensity u v ↔ vecHopfDiff u v = 0 := by
  rw [← sq_eq_sq₀ (vecDirichletEnergyDensity_nonneg u v) (vecAreaDensity_nonneg u v),
    ← sub_eq_zero, vecDirichletEnergyDensity_sq_sub_vecAreaDensity_sq]; simp

/-- Vanishing of the Hopf differential is equivalent to `‖u‖ = ‖v‖` and `⟪u, v⟫ = 0`. -/
theorem vecHopfDiff_eq_zero_iff (u v : EuclideanSpace ℝ (Fin n)) :
    vecHopfDiff u v = 0 ↔ ‖u‖ = ‖v‖ ∧ inner ℝ u v = 0 := by
  rw [Complex.ext_iff, vecHopfDiff_re, vecHopfDiff_im, zero_re, zero_im]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨(sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp (by linarith),
    by linarith⟩, fun ⟨hn, hi⟩ ↦ ⟨by rw [hn]; ring, by rw [hi]; ring⟩⟩

end HopfEnergyArea

/-! ### Part 2: Planarity-colinearity dichotomy for weakly conformal holomorphic curves -/

section FlatnessColinearity
variable {n : ℕ}

/-- Real two-plane confinement of `v : ℂ → Fin n → ℂ` on `Ω ⊆ ℂ`: a real subspace `P` of
`EuclideanSpace ℝ (Fin n)` with `finrank ≤ 2` contains `Re (v z)` and `Im (v z)` for all `z ∈ Ω`. -/
def IsRealTwoPlaneValued (v : ℂ → Fin n → ℂ) (Ω : Set ℂ) : Prop :=
  ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P ≤ 2 ∧
    ∀ z ∈ Ω, (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (v z i).re) ∈ P ∧
      (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (v z i).im) ∈ P

theorem isRealTwoPlaneValued_iff (v : ℂ → Fin n → ℂ) (Ω : Set ℂ) :
    IsRealTwoPlaneValued v Ω ↔ ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ P ≤ 2 ∧ ∀ z ∈ Ω,
        (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (v z i).re) ∈ P ∧
          (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (v z i).im) ∈ P := by rfl

@[simp] theorem isRealTwoPlaneValued_empty (v : ℂ → Fin n → ℂ) : IsRealTwoPlaneValued v ∅ :=
  ⟨⊥, by simp, fun _ hz ↦ False.elim hz⟩

/-- Complex colinearity of `f : Fin n → ℂ → ℂ` on `Ω ⊆ ℂ`: `f i z = c i * g z` on `Ω`. -/
def AreComplexColinearOn (f : Fin n → ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∃ g : ℂ → ℂ, ∃ c : Fin n → ℂ, ∀ i, ∀ z ∈ Ω, f i z = c i * g z

theorem areComplexColinearOn_iff (f : Fin n → ℂ → ℂ) (Ω : Set ℂ) : AreComplexColinearOn f Ω ↔
    ∃ g : ℂ → ℂ, ∃ c : Fin n → ℂ, ∀ i, ∀ z ∈ Ω, f i z = c i * g z := by rfl

@[simp] theorem areComplexColinearOn_empty (f : Fin n → ℂ → ℂ) : AreComplexColinearOn f ∅ :=
  ⟨0, 0, fun _ _ hz ↦ False.elim hz⟩

private theorem finrank_span_pair_le_two {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) ≤ 2 := by
  classical
  rw [show ({a, b} : Set E) = ↑({a, b} : Finset E) by simp]
  exact (finrank_span_finset_le_card ({a, b} : Finset E)).trans
    ((Finset.card_insert_le a {b}).trans (by simp))

/-- Complex colinearity of coordinates implies real two-plane confinement on `Ω`. -/
theorem IsRealTwoPlaneValued.of_areComplexColinearOn {v : ℂ → Fin n → ℂ} {Ω : Set ℂ}
    (hcol : AreComplexColinearOn (fun i z ↦ v z i) Ω) : IsRealTwoPlaneValued v Ω := by
  rcases hcol with ⟨g, c, hcg⟩; dsimp only at hcg
  let a : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (c i).re)
  let b : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (c i).im)
  refine ⟨Submodule.span ℝ {a, b}, finrank_span_pair_le_two a b, fun z hz ↦ ?_⟩
  have hre : (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (v z i).re) =
      (g z).re • a - (g z).im • b := by
    ext i; simp only [a, b, hcg i z hz, mul_re, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_apply]; ring
  have him : (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (v z i).im) =
      (g z).im • a + (g z).re • b := by
    ext i; simp only [a, b, hcg i z hz, mul_im, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_apply]; ring
  have ha : a ∈ Submodule.span ℝ {a, b} := Submodule.subset_span (by simp)
  have hb : b ∈ Submodule.span ℝ {a, b} := Submodule.subset_span (by simp)
  exact ⟨hre ▸ Submodule.sub_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb),
    him ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)⟩

/-- On a preconnected set `Ω ⊆ ℂ`, analytic coordinates have complex-colinear squares iff they are
complex-colinear. -/
theorem areComplexColinearOn_sq_iff {v : ℂ → Fin n → ℂ} {Ω : Set ℂ}
    (hΩ : IsPreconnected Ω) (hv : ∀ i, AnalyticOnNhd ℂ (fun z ↦ v z i) Ω) :
    AreComplexColinearOn (fun i z ↦ (v z i) ^ 2) Ω ↔
      AreComplexColinearOn (fun i z ↦ v z i) Ω := by
  refine ⟨fun ⟨G, C, hCG⟩ ↦ ?_, fun ⟨g, c, hcg⟩ ↦ ?_⟩
  · dsimp only at hCG
    by_cases hall : ∀ i : Fin n, ∀ z ∈ Ω, v z i = 0
    · exact ⟨0, 0, fun i z hz ↦ by simp [hall i z hz]⟩
    · push Not at hall; rcases hall with ⟨i₀, z₀, hz₀, hvi₀⟩
      have hCi₀ : C i₀ ≠ 0 := fun h0 ↦
        hvi₀ (sq_eq_zero_iff.mp (by rw [hCG i₀ z₀ hz₀, h0, zero_mul]))
      have hsign (i : Fin n) : ∃ ci : ℂ, ∀ z ∈ Ω, v z i = ci * v z i₀ := by
        obtain ⟨α, hα⟩ := IsAlgClosed.isSquare (C i / C i₀)
        have hmul (z : ℂ) (hz : z ∈ Ω) : (v z i - α * v z i₀) * (v z i + α * v z i₀) = 0 := by
          have hrel : C i₀ * (v z i) ^ 2 = C i * (v z i₀) ^ 2 := by
            rw [hCG i z hz, hCG i₀ z hz]; ring
          have hdiv : (v z i) ^ 2 = (C i / C i₀) * (v z i₀) ^ 2 := by
            rw [div_mul_eq_mul_div, eq_div_iff hCi₀, mul_comm, hrel]
          rw [show (v z i - α * v z i₀) * (v z i + α * v z i₀) =
            (v z i) ^ 2 - (α * α) * (v z i₀) ^ 2 by ring, ← hα, sub_eq_zero]; exact hdiv
        rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
            ((hv i).sub ((analyticOnNhd_const (v := α)).mul (hv i₀)))
            ((hv i).add ((analyticOnNhd_const (v := α)).mul (hv i₀))) hmul hΩ with h1 | h2
        · exact ⟨α, fun z hz ↦ sub_eq_zero.mp (h1 z hz)⟩
        · exact ⟨-α, fun z hz ↦ by
            have h2z : v z i + α * v z i₀ = 0 := h2 z hz; linear_combination h2z⟩
      choose c hc using hsign; exact ⟨fun z ↦ v z i₀, c, fun i z hz ↦ hc i z hz⟩
  · dsimp only at hcg
    exact ⟨fun z ↦ (g z) ^ 2, fun i ↦ (c i) ^ 2, fun i z hz ↦ by dsimp only; rw [hcg i z hz]; ring⟩

/-- Planarity-colinearity equivalence for weakly conformal holomorphic curves on a preconnected set
`Ω ⊆ ℂ`: `IsRealTwoPlaneValued v Ω ↔ AreComplexColinearOn (fun i z ↦ v z i) Ω`. -/
theorem isRealTwoPlaneValued_iff_areComplexColinearOn {v : ℂ → Fin n → ℂ} {Ω : Set ℂ}
    (hΩ : IsPreconnected Ω) (hv : ∀ i, AnalyticOnNhd ℂ (fun z ↦ v z i) Ω)
    (hconf : ∀ z ∈ Ω, ∑ i : Fin n, (v z i) ^ 2 = 0) :
    IsRealTwoPlaneValued v Ω ↔ AreComplexColinearOn (fun i z ↦ v z i) Ω := by
  refine ⟨fun ⟨P, hdim, hmem⟩ ↦ ?_, IsRealTwoPlaneValued.of_areComplexColinearOn⟩
  obtain ⟨m, hm, ⟨b⟩⟩ : ∃ m ≤ 2, Nonempty (OrthonormalBasis (Fin m) ℝ P) :=
    ⟨Module.finrank ℝ P, hdim, ⟨stdOrthonormalBasis ℝ P⟩⟩
  let e : Fin m → EuclideanSpace ℝ (Fin n) := fun k ↦ (b k : EuclideanSpace ℝ (Fin n))
  let w : Fin m → ℂ → ℂ := fun k z ↦ ∑ i : Fin n, (e k i : ℂ) * v z i
  have hw_an (k : Fin m) : AnalyticOnNhd ℂ (w k) Ω :=
    Finset.univ.analyticOnNhd_fun_sum fun i _ ↦ analyticOnNhd_const.mul (hv i)
  have horth (k l : Fin m) : ∑ i : Fin n, (e k i : ℂ) * (e l i : ℂ) = if k = l then 1 else 0 := by
    have hsum : (∑ i : Fin n, e k i * e l i) = if k = l then 1 else 0 := by
      simpa [PiLp.inner_apply, real_inner_eq_re_inner, mul_comm] using
        orthonormal_iff_ite.mp b.orthonormal k l
    simpa [apply_ite Complex.ofReal] using congrArg Complex.ofReal hsum
  have hexp_p (u : P) (i : Fin n) : u.1 i = ∑ k : Fin m, (∑ j : Fin n, e k j * u.1 j) * e k i := by
    let proj : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
    have hu := congrArg (fun q : P ↦ proj q.1) (b.sum_repr' u).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, smul_eq_mul,
      proj, LinearMap.comp_apply, LinearMap.proj_apply] at hu
    refine hu.trans (Finset.sum_congr rfl fun k _ ↦ congrArg (· * e k i) ?_)
    change inner ℝ (e k) u.1 = _; simp [PiLp.inner_apply, mul_comm]
  have hv_exp (z : ℂ) (hz : z ∈ Ω) (i : Fin n) : v z i = ∑ k : Fin m, w k z * (e k i : ℂ) := by
    have hx := hexp_p ⟨(WithLp.equiv 2 (Fin n → ℝ)).symm (fun j ↦ (v z j).re), (hmem z hz).1⟩ i
    have hy := hexp_p ⟨(WithLp.equiv 2 (Fin n → ℝ)).symm (fun j ↦ (v z j).im), (hmem z hz).2⟩ i
    exact Complex.ext (by simpa [w, re_sum] using hx) (by simpa [w, im_sum] using hy)
  have hw_sq (z : ℂ) (hz : z ∈ Ω) : ∑ k : Fin m, (w k z) ^ 2 = 0 := by
    rw [← hconf z hz]
    calc ∑ k : Fin m, (w k z) ^ 2
        = ∑ k : Fin m, ∑ l : Fin m, w k z * w l z * (∑ i : Fin n, (e k i : ℂ) * (e l i : ℂ)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [horth, Ne.symm hlk])
              (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]; simp [horth, sq]
      _ = ∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin n,
            (w k z * (e k i : ℂ)) * (w l z * (e l i : ℂ)) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin n, (∑ k : Fin m, w k z * (e k i : ℂ)) ^ 2 := by
          simp_rw [sq, Finset.sum_mul_sum]
          conv_lhs => enter [2, k]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ i : Fin n, (v z i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [← hv_exp z hz i]
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  · exact ⟨0, 0, fun i z hz ↦ by dsimp only [Pi.zero_apply]; rw [hv_exp z hz i]; simp⟩
  · exact ⟨w 0, fun i ↦ (e 0 i : ℂ), fun i z hz ↦ by
      dsimp only; rw [hv_exp z hz i, Fin.sum_univ_one, mul_comm]⟩
  · have hprod (z : ℂ) (hz : z ∈ Ω) : (w 0 z - Complex.I * w 1 z) * (w 0 z + Complex.I * w 1 z) =
        0 := by
      have hsum0 : (w 0 z) ^ 2 + (w 1 z) ^ 2 = 0 := by simpa [Fin.sum_univ_two] using hw_sq z hz
      linear_combination hsum0 - (w 1 z) ^ 2 * (Complex.I_sq : Complex.I ^ 2 = -1)
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
        ((hw_an 0).sub ((analyticOnNhd_const (v := Complex.I)).mul (hw_an 1)))
        ((hw_an 0).add ((analyticOnNhd_const (v := Complex.I)).mul (hw_an 1))) hprod hΩ with h1 | h2
    · refine ⟨w 1, fun i ↦ Complex.I * (e 0 i : ℂ) + (e 1 i : ℂ), fun i z hz ↦ ?_⟩
      dsimp only; rw [hv_exp z hz i, Fin.sum_univ_two, sub_eq_zero.mp (h1 z hz)]; ring
    · refine ⟨w 1, fun i ↦ -Complex.I * (e 0 i : ℂ) + (e 1 i : ℂ), fun i z hz ↦ ?_⟩
      have h2z : w 0 z + Complex.I * w 1 z = 0 := h2 z hz
      dsimp only; rw [hv_exp z hz i, Fin.sum_univ_two,
        show w 0 z = -Complex.I * w 1 z by linear_combination h2z]; ring

/-- Planarity-squared-colinearity equivalence for weakly conformal holomorphic curves on `Ω`. -/
theorem isRealTwoPlaneValued_iff_areComplexColinearOn_sq {v : ℂ → Fin n → ℂ} {Ω : Set ℂ}
    (hΩ : IsPreconnected Ω) (hv : ∀ i, AnalyticOnNhd ℂ (fun z ↦ v z i) Ω)
    (hconf : ∀ z ∈ Ω, ∑ i : Fin n, (v z i) ^ 2 = 0) :
    IsRealTwoPlaneValued v Ω ↔ AreComplexColinearOn (fun i z ↦ (v z i) ^ 2) Ω :=
  (isRealTwoPlaneValued_iff_areComplexColinearOn hΩ hv hconf).trans
    (areComplexColinearOn_sq_iff hΩ hv).symm

end FlatnessColinearity

/-! ### Part 3: Minimal surface shape operators and `(ℤ/2ℤ)ⁿ` coordinate reflection cocycles -/

section ShapeAndReflections

private theorem isSymm_trace_eq_zero_entries {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) (htr : S.trace = 0) : S 1 0 = S 0 1 ∧ S 1 1 = -S 0 0 := ⟨hS.apply 0 1, by
  have h : S 0 0 + S 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  linarith⟩

/-- Any real symmetric traceless `2 × 2` matrix has nonpositive determinant. -/
theorem det_nonpos_of_isSymm_trace_eq_zero {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) (htr : S.trace = 0) : S.det ≤ 0 := by
  rcases isSymm_trace_eq_zero_entries hS htr with ⟨h10, h11⟩
  rw [Matrix.det_fin_two, h10, h11]; nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]

/-- Squared Frobenius norm `∑ i, ∑ j, (S i j)² = -2 * S.det` for symmetric traceless `S`. -/
theorem frobSq_eq_neg_two_mul_det {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) (htr : S.trace = 0) : (∑ i : Fin 2, ∑ j : Fin 2, (S i j) ^ 2) = -2 * S.det := by
  rcases isSymm_trace_eq_zero_entries hS htr with ⟨h10, h11⟩
  simp only [Fin.sum_univ_two, Matrix.det_fin_two, h10, h11]; ring

/-- Squared Frobenius norm `∑ i, ∑ j, (S i j)² = 2 * |S.det|` for symmetric traceless `S`. -/
theorem frobSq_eq_two_mul_abs_det {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) (htr : S.trace = 0) :
    (∑ i : Fin 2, ∑ j : Fin 2, (S i j) ^ 2) = 2 * |S.det| := by
  rw [abs_of_nonpos (det_nonpos_of_isSymm_trace_eq_zero hS htr), frobSq_eq_neg_two_mul_det hS htr]
  ring

/-- A real symmetric traceless `2 × 2` matrix vanishes if and only if its determinant vanishes. -/
theorem eq_zero_iff_det_eq_zero_of_isSymm_trace_eq_zero {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) (htr : S.trace = 0) : S = 0 ↔ S.det = 0 := by
  refine ⟨fun h ↦ by simp [h], fun hdet ↦ ?_⟩
  rcases isSymm_trace_eq_zero_entries hS htr with ⟨h10, h11⟩
  rw [Matrix.det_fin_two, h10, h11] at hdet
  have h00 : S 0 0 = 0 := by nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
  have h01 : S 0 1 = 0 := by nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- Coordinate reflection sign `±1` associated with `g : Fin n → ZMod 2` at coordinate `i`. -/
def coordReflectionSign {n : ℕ} (g : Fin n → ZMod 2) (i : Fin n) : ℝ := if g i = 0 then 1 else -1

theorem coordReflectionSign_def {n : ℕ} (g : Fin n → ZMod 2) (i : Fin n) :
    coordReflectionSign g i = if g i = 0 then 1 else -1 := by rfl

@[simp, grind =] theorem coordReflectionSign_zero {n : ℕ} (i : Fin n) :
    coordReflectionSign (0 : Fin n → ZMod 2) i = 1 := by simp [coordReflectionSign_def]

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- Additivity-to-multiplication law for `Complex.coordReflectionSign`. -/
theorem coordReflectionSign_add {n : ℕ} (g h : Fin n → ZMod 2) (i : Fin n) :
    coordReflectionSign (g + h) i = coordReflectionSign g i * coordReflectionSign h i := by
  rw [coordReflectionSign_def, coordReflectionSign_def, coordReflectionSign_def, Pi.add_apply]
  rcases zmod2_eq_zero_or_one (g i) with hg | hg <;>
    rcases zmod2_eq_zero_or_one (h i) with hh | hh <;> simp [hg, hh, zmod2_one_add_one]

@[simp, grind =] theorem coordReflectionSign_mul_self {n : ℕ} (g : Fin n → ZMod 2) (i : Fin n) :
    coordReflectionSign g i * coordReflectionSign g i = 1 := by
  rw [coordReflectionSign_def]; rcases zmod2_eq_zero_or_one (g i) with hg | hg <;> simp [hg]

@[simp, grind =] theorem coordReflectionSign_sq {n : ℕ} (g : Fin n → ZMod 2) (i : Fin n) :
    coordReflectionSign g i ^ 2 = 1 := by rw [sq, coordReflectionSign_mul_self]

/-- Diagonal coordinate hyperplane reflection matrix associated with `g : Fin n → ZMod 2`. -/
def coordReflectionMatrix {n : ℕ} (g : Fin n → ZMod 2) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (coordReflectionSign g)

theorem coordReflectionMatrix_def {n : ℕ} (g : Fin n → ZMod 2) :
    coordReflectionMatrix g = Matrix.diagonal (coordReflectionSign g) := by rfl

/-- Representation property `R(g + h) = R(g) * R(h)` for coordinate reflection matrices. -/
theorem coordReflectionMatrix_add {n : ℕ} (g h : Fin n → ZMod 2) :
    coordReflectionMatrix (g + h) = coordReflectionMatrix g * coordReflectionMatrix h := by
  rw [coordReflectionMatrix_def, coordReflectionMatrix_def, coordReflectionMatrix_def,
    Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext (coordReflectionSign_add g h))

/-- Identity property `R(0) = 1` for coordinate reflection matrices. -/
@[simp, grind =] theorem coordReflectionMatrix_zero {n : ℕ} :
    coordReflectionMatrix (0 : Fin n → ZMod 2) = 1 := by
  rw [coordReflectionMatrix_def, show coordReflectionSign (0 : Fin n → ZMod 2) = 1 from
    funext coordReflectionSign_zero]; exact Matrix.diagonal_one

/-- Involution property `R(g) * R(g) = 1` for coordinate reflection matrices. -/
@[simp, grind =] theorem coordReflectionMatrix_mul_self {n : ℕ} (g : Fin n → ZMod 2) :
    coordReflectionMatrix g * coordReflectionMatrix g = 1 := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [← coordReflectionMatrix_add, show g + g = 0 from funext fun i ↦ h2 (g i),
    coordReflectionMatrix_zero]

/-- Symmetry `R(g)ᵀ = R(g)` of coordinate reflection matrices. -/
@[simp, grind =] theorem coordReflectionMatrix_transpose {n : ℕ} (g : Fin n → ZMod 2) :
    (coordReflectionMatrix g)ᵀ = coordReflectionMatrix g := by
  rw [coordReflectionMatrix_def, Matrix.diagonal_transpose]

/-- Determinant formula `det R(g) = ∏ i, coordReflectionSign g i`. -/
@[simp, grind =] theorem det_coordReflectionMatrix {n : ℕ} (g : Fin n → ZMod 2) :
    (coordReflectionMatrix g).det = ∏ i : Fin n, coordReflectionSign g i := by
  rw [coordReflectionMatrix_def, Matrix.det_diagonal]

/-- Orientation-preserving coordinate reflection subgroup of `(ℤ/2ℤ)³` (`det R(g) = 1`). -/
def so3ReflectionSubgroup : AddSubgroup (Fin 3 → ZMod 2) where
  carrier := {g | (coordReflectionMatrix g).det = 1}
  zero_mem' := by simp
  add_mem' {g h} hg hh := by
    change (coordReflectionMatrix (g + h)).det = 1
    rw [coordReflectionMatrix_add, Matrix.det_mul, hg, hh, mul_one]
  neg_mem' {g} hg := by
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    simpa [show -g = g from funext fun i ↦ hneg (g i)] using hg

@[simp, grind =] theorem mem_so3ReflectionSubgroup_iff (g : Fin 3 → ZMod 2) :
    g ∈ so3ReflectionSubgroup ↔ (coordReflectionMatrix g).det = 1 := by rfl

/-- Parity-sum characterization `g ∈ so3ReflectionSubgroup ↔ ∑ i, g i = 0`. -/
theorem mem_so3ReflectionSubgroup_iff_sum_eq_zero (g : Fin 3 → ZMod 2) :
    g ∈ so3ReflectionSubgroup ↔ ∑ i : Fin 3, g i = 0 := by
  rw [mem_so3ReflectionSubgroup_iff, det_coordReflectionMatrix, Fin.prod_univ_three,
    Fin.sum_univ_three, coordReflectionSign_def, coordReflectionSign_def, coordReflectionSign_def]
  rcases zmod2_eq_zero_or_one (g 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (g 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (g 2) with h2 | h2 <;>
    simp [h0, h1, h2, zmod2_one_add_one] <;> norm_num

/-- The orientation-preserving coordinate reflection subgroup of `(ℤ/2ℤ)³` has cardinality `4`. -/
theorem card_so3ReflectionSubgroup : Nat.card so3ReflectionSubgroup = 4 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight mem_so3ReflectionSubgroup_iff_sum_eq_zero),
    Nat.card_eq_fintype_card]; decide

private theorem sign_cross_aux {s₀ s₁ s₂ x y z w : ℝ} (h₁ : s₁ ^ 2 = 1) (h₂ : s₂ ^ 2 = 1) :
    s₀ * (x * y - z * w) = s₀ * s₁ * s₂ * (s₁ * x * (s₂ * y) - s₂ * z * (s₁ * w)) := by
  calc s₀ * (x * y - z * w) = s₀ * 1 * 1 * (x * y - z * w) := by ring
    _ = s₀ * s₁ ^ 2 * s₂ ^ 2 * (x * y - z * w) := by rw [h₁, h₂]
    _ = s₀ * s₁ * s₂ * (s₁ * x * (s₂ * y) - s₂ * z * (s₁ * w)) := by ring

/-- Cross-product orientation cocycle under `(ℤ/2ℤ)³` coordinate reflections in `ℝ³`. -/
theorem coordReflectionMatrix_mulVec_crossProduct (g : Fin 3 → ZMod 2) (u v : Fin 3 → ℝ) :
    coordReflectionMatrix g *ᵥ (u ⨯₃ v) =
      (coordReflectionMatrix g).det • ((coordReflectionMatrix g *ᵥ u) ⨯₃
        (coordReflectionMatrix g *ᵥ v)) := by
  rw [det_coordReflectionMatrix, Fin.prod_univ_three]
  ext i; fin_cases i <;>
    simp only [coordReflectionMatrix_def, Matrix.mulVec_diagonal, cross_apply, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
  · exact sign_cross_aux (coordReflectionSign_sq g 1) (coordReflectionSign_sq g 2)
  · exact (sign_cross_aux (coordReflectionSign_sq g 2) (coordReflectionSign_sq g 0)).trans (by ring)
  · exact (sign_cross_aux (coordReflectionSign_sq g 0) (coordReflectionSign_sq g 1)).trans (by ring)

end ShapeAndReflections

/-! ### Part 4: Isotropic obstructions in `ℂ³` and hyperelliptic quadratic differential families -/

section HyperellipticFamilies

private theorem quadratic_poly_eq_zero_iff {R : Type*} [CommRing R] (c₀ c₁ c₂ : R) :
    (C c₀ + C c₁ * X + C c₂ * X ^ 2 : Polynomial R) = 0 ↔ c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ ↦ by simp [h0, h1, h2]⟩
  · simpa using congrArg (fun p : Polynomial R ↦ p.coeff 0) h
  · simpa using congrArg (fun p : Polynomial R ↦ p.coeff 1) h
  · simpa using congrArg (fun p : Polynomial R ↦ p.coeff 2) h

/-- Equivalence between `∑ i, (aᵢ + bᵢ X)² = 0` in `ℂ[X]` and `∑ aᵢ² = ∑ aᵢ bᵢ = ∑ bᵢ² = 0`. -/
theorem sum_linearPoly_sq_eq_zero_iff (a b : Fin 3 → ℂ) :
    (∑ i : Fin 3, (C (a i) + C (b i) * X) ^ 2 : Polynomial ℂ) = 0 ↔
      (∑ i : Fin 3, (a i) ^ 2 = 0 ∧ ∑ i : Fin 3, a i * b i = 0 ∧ ∑ i : Fin 3, (b i) ^ 2 = 0) := by
  have hexp : (∑ i : Fin 3, (C (a i) + C (b i) * X) ^ 2 : Polynomial ℂ) =
      C (∑ i : Fin 3, (a i) ^ 2) + C (2 * ∑ i : Fin 3, a i * b i) * X +
        C (∑ i : Fin 3, (b i) ^ 2) * X ^ 2 := by
    simp only [Fin.sum_univ_three, map_add, map_mul, map_pow, map_ofNat]; ring
  rw [hexp, quadratic_poly_eq_zero_iff]; simp

private theorem isotropic_minor_eq (a₀ a₁ a₂ b₀ b₁ b₂ : ℂ)
    (ha : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 0) (hab : a₀ * b₀ + a₁ * b₁ + a₂ * b₂ = 0)
    (hb : b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = 0) : a₁ * b₂ = a₂ * b₁ := by
  apply sub_eq_zero.mp ∘ sq_eq_zero_iff.mp
  have ha' : a₁ ^ 2 + a₂ ^ 2 = -a₀ ^ 2 := by linear_combination ha
  have hb' : b₁ ^ 2 + b₂ ^ 2 = -b₀ ^ 2 := by linear_combination hb
  have hab' : a₁ * b₁ + a₂ * b₂ = -a₀ * b₀ := by linear_combination hab
  rw [show (a₁ * b₂ - a₂ * b₁) ^ 2 =
    (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) - (a₁ * b₁ + a₂ * b₂) ^ 2 by ring, ha', hb', hab']; ring

/-- Maximal isotropic dimension obstruction in `ℂ³`: any two vectors spanning a totally isotropic
subspace for `∑ zᵢ²` are complex-colinear. -/
theorem exists_colinear_of_isotropic_fin_three {a b : Fin 3 → ℂ}
    (ha : ∑ i : Fin 3, (a i) ^ 2 = 0) (hab : ∑ i : Fin 3, a i * b i = 0)
    (hb : ∑ i : Fin 3, (b i) ^ 2 = 0) :
    ∃ w : Fin 2 → ℂ, ∃ c : Fin 3 → ℂ, ∀ i, a i = c i * w 0 ∧ b i = c i * w 1 := by
  rw [Fin.sum_univ_three] at ha hab hb
  have hm0 := isotropic_minor_eq (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) ha hab hb
  have hm1 := isotropic_minor_eq (a 1) (a 2) (a 0) (b 1) (b 2) (b 0)
    (by linear_combination ha) (by linear_combination hab) (by linear_combination hb)
  have hm2 := isotropic_minor_eq (a 2) (a 0) (a 1) (b 2) (b 0) (b 1)
    (by linear_combination ha) (by linear_combination hab) (by linear_combination hb)
  have hminor : ∀ i j : Fin 3, a i * b j = a j * b i
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => hm2
    | ⟨1, _⟩, ⟨0, _⟩ => hm2.symm
    | ⟨1, _⟩, ⟨2, _⟩ => hm0
    | ⟨2, _⟩, ⟨1, _⟩ => hm0.symm
    | ⟨2, _⟩, ⟨0, _⟩ => hm1
    | ⟨0, _⟩, ⟨2, _⟩ => hm1.symm
  by_cases hall : ∀ j : Fin 3, a j = 0
  · exact ⟨![0, 1], b, fun i ↦ by simp [hall i]⟩
  · push Not at hall; rcases hall with ⟨j₀, hj₀⟩
    refine ⟨![1, b j₀ / a j₀], a, fun i ↦ ⟨by simp, ?_⟩⟩
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_div_assoc', hminor i j₀, mul_div_cancel_left₀ _ hj₀]

/-- Polynomial form of the genus-two abelian isotropic obstruction in `ℂ[X]`. -/
theorem exists_colinear_of_sum_linearPoly_sq_eq_zero {a b : Fin 3 → ℂ}
    (hp : (∑ i : Fin 3, (C (a i) + C (b i) * X) ^ 2 : Polynomial ℂ) = 0) :
    ∃ w : Fin 2 → ℂ, ∃ c : Fin 3 → ℂ, ∀ i, a i = c i * w 0 ∧ b i = c i * w 1 := by
  rcases (sum_linearPoly_sq_eq_zero_iff a b).mp hp with ⟨ha, hab, hb⟩
  exact exists_colinear_of_isotropic_fin_three ha hab hb

section GenusTwoField
variable {K : Type*} [Field K]

/-- Scalar multiplier `μ(a, b) = -(b (b - 1)) / (b - a)` in the genus-two family. -/
def genusTwoMu (a b : K) : K := -(b * (b - 1)) / (b - a)

theorem genusTwoMu_def (a b : K) : genusTwoMu a b = -(b * (b - 1)) / (b - a) := by rfl

/-- Companion root `γ(a, b) = a (b - 1) / (b - a)` in the genus-two family. -/
def genusTwoC (a b : K) : K := a * (b - 1) / (b - a)

theorem genusTwoC_def (a b : K) : genusTwoC a b = a * (b - 1) / (b - a) := by rfl

/-- First polynomial `p₁ = X (X - 1)` of the genus-two quadratic differential family. -/
noncomputable def genusTwoQuadPoly1 : Polynomial K := X * (X - 1)

theorem genusTwoQuadPoly1_def : (genusTwoQuadPoly1 : Polynomial K) = X * (X - 1) := by rfl

/-- Second polynomial `p₂(a, b) = μ(a, b) (X - a)` of the genus-two family. -/
noncomputable def genusTwoQuadPoly2 (a b : K) : Polynomial K := C (genusTwoMu a b) * (X - C a)

theorem genusTwoQuadPoly2_def (a b : K) :
    genusTwoQuadPoly2 a b = C (genusTwoMu a b) * (X - C a) := by rfl

/-- Third polynomial `p₃(a, b) = -(p₁ + p₂(a, b))` of the genus-two family. -/
noncomputable def genusTwoQuadPoly3 (a b : K) : Polynomial K :=
  -(genusTwoQuadPoly1 + genusTwoQuadPoly2 a b)

theorem genusTwoQuadPoly3_def (a b : K) :
    genusTwoQuadPoly3 a b = -(genusTwoQuadPoly1 + genusTwoQuadPoly2 a b) := by rfl

/-- Zero-sum relation `p₁ + p₂(a, b) + p₃(a, b) = 0` for the genus-two polynomial triple. -/
@[simp, grind =] theorem genusTwoQuadPoly_sum_eq_zero (a b : K) :
    genusTwoQuadPoly1 + genusTwoQuadPoly2 a b + genusTwoQuadPoly3 a b = 0 := by
  rw [genusTwoQuadPoly3_def]; ring

/-- Linear factorization `p₃(a, b) = -((X - b)(X - γ(a, b)))` when `b ≠ a`. -/
theorem genusTwoQuadPoly3_eq_neg_mul {a b : K} (hba : b ≠ a) :
    genusTwoQuadPoly3 a b = -((X - C b) * (X - C (genusTwoC a b))) := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hClin := congrArg (C : K →+* Polynomial K) (show -1 + genusTwoMu a b =
    -(b + genusTwoC a b) by rw [genusTwoMu_def, genusTwoC_def]; field_simp [hsub]; ring)
  have hCcst := congrArg (C : K →+* Polynomial K) (show -genusTwoMu a b * a =
    b * genusTwoC a b by rw [genusTwoMu_def, genusTwoC_def]; field_simp [hsub])
  simp only [map_add, map_neg, map_one, map_mul] at hClin hCcst
  rw [genusTwoQuadPoly3_def, genusTwoQuadPoly1_def, genusTwoQuadPoly2_def]
  linear_combination -X * hClin - hCcst

/-- Five-factor product identity for `p₁ * p₂(a, b) * p₃(a, b)` when `b ≠ a`. -/
theorem genusTwoQuadPoly_prod_eq {a b : K} (hba : b ≠ a) :
    genusTwoQuadPoly1 * genusTwoQuadPoly2 a b * genusTwoQuadPoly3 a b =
      C (-genusTwoMu a b) *
        (X * (X - 1) * (X - C a) * (X - C b) * (X - C (genusTwoC a b))) := by
  rw [genusTwoQuadPoly3_eq_neg_mul hba, genusTwoQuadPoly1_def, genusTwoQuadPoly2_def, map_neg]; ring

private theorem genusTwoMu_ne_zero {a b : K} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hba : b ≠ a) :
    genusTwoMu a b ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hb0 (sub_ne_zero.mpr hb1))) (sub_ne_zero.mpr hba)

/-- Linear independence of `p₁` and `p₂(a, b)` over `K` whenever `b ∉ {0, 1, a}`. -/
theorem genusTwoQuadPoly_linearIndependent {a b : K} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hba : b ≠ a) :
    LinearIndependent K ![genusTwoQuadPoly1, genusTwoQuadPoly2 a b] := by
  rw [Fintype.linearIndependent_iff]; intro r hr; rw [Fin.sum_univ_two] at hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, genusTwoQuadPoly1_def,
    genusTwoQuadPoly2_def, Polynomial.smul_eq_C_mul] at hr
  have hexp : C (r 0) * (X * (X - 1)) + C (r 1) * (C (genusTwoMu a b) * (X - C a)) =
      C (-(r 1 * genusTwoMu a b * a)) + C (r 1 * genusTwoMu a b - r 0) * X + C (r 0) * X ^ 2 := by
    simp only [map_neg, map_sub, map_mul]; ring
  rw [hexp, quadratic_poly_eq_zero_iff] at hr
  rcases hr with ⟨_, h1, hr0⟩; rw [hr0, sub_zero] at h1
  have hr1 : r 1 = 0 := (mul_eq_zero.mp h1).resolve_right (genusTwoMu_ne_zero hb0 hb1 hba)
  intro i; fin_cases i <;> assumption

private theorem exists_eq_X_sub_C_mul_of_mul_eq_sq (p q : Polynomial K) (r : K)
    (hq : (X - C r) * p = q * q) : ∃ u : Polynomial K, q = (X - C r) * u := by
  have hev := congrArg (eval r) hq
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hev
  exact dvd_iff_isRoot.mpr (IsRoot.def.mpr (mul_self_eq_zero.mp hev.symm))

private theorem not_isSquare_C_mul_X_sub_C {s r : K} (hs : s ≠ 0) :
    ¬ IsSquare (C s * (X - C r)) := by
  rintro ⟨q, hq⟩
  obtain ⟨u, rfl⟩ := exists_eq_X_sub_C_mul_of_mul_eq_sq (C s) q r (by linear_combination hq)
  have hev := congrArg (eval r) (mul_left_cancel₀ (X_sub_C_ne_zero r)
    (show (X - C r) * C s = (X - C r) * ((X - C r) * (u * u)) by linear_combination hq))
  simp only [eval_C, eval_mul, eval_sub, eval_X, sub_self, zero_mul] at hev; exact hs hev

private theorem not_isSquare_C_mul_quad {s r₁ r₂ : K} (hs : s ≠ 0) (hr : r₁ ≠ r₂) :
    ¬ IsSquare (C s * ((X - C r₁) * (X - C r₂))) := by
  rintro ⟨q, hq⟩
  obtain ⟨u, rfl⟩ := exists_eq_X_sub_C_mul_of_mul_eq_sq (C s * (X - C r₂)) q r₁
    (by linear_combination hq)
  have hev₂ := congrArg (eval r₂) hq
  simp only [eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero] at hev₂
  have hu₂ := (mul_eq_zero.mp (mul_self_eq_zero.mp hev₂.symm)).resolve_left
    (sub_ne_zero.mpr hr.symm)
  obtain ⟨v, rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hu₂)
  have hev3 := congrArg (eval r₁) (mul_left_cancel₀
    (mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂))
    (show (X - C r₁) * (X - C r₂) * C s =
      (X - C r₁) * (X - C r₂) * ((X - C r₁) * (X - C r₂) * (v * v)) by linear_combination hq))
  simp only [eval_C, eval_mul, eval_sub, eval_X, sub_self, zero_mul] at hev3; exact hs hev3

/-- When `0, 1, a, b, γ(a, b)` are pairwise distinct in `K`, none of `p₁, p₂, p₃` is a square. -/
theorem genusTwoQuadPoly_not_isSquare {a b : K}
    (hdist : Function.Injective (![0, 1, a, b, genusTwoC a b] : Fin 5 → K)) :
    ¬ IsSquare (genusTwoQuadPoly1 : Polynomial K) ∧
      ¬ IsSquare (genusTwoQuadPoly2 a b) ∧ ¬ IsSquare (genusTwoQuadPoly3 a b) := by
  have hne (i j : Fin 5) (hij : i ≠ j) : (![0, 1, a, b, genusTwoC a b] : Fin 5 → K) i ≠
      (![0, 1, a, b, genusTwoC a b] : Fin 5 → K) j := fun h ↦ hij (hdist h)
  have hb0 : b ≠ 0 := hne 3 0 (by decide)
  have hb1 : b ≠ 1 := hne 3 1 (by decide)
  have hba : b ≠ a := hne 3 2 (by decide)
  have hbc : b ≠ genusTwoC a b := hne 3 4 (by decide)
  have hp1 : ¬ IsSquare (genusTwoQuadPoly1 : Polynomial K) := by
    rw [show (genusTwoQuadPoly1 : Polynomial K) = C 1 * ((X - C 0) * (X - C 1)) by
      rw [genusTwoQuadPoly1_def, map_one, map_zero, sub_zero, one_mul]]
    exact not_isSquare_C_mul_quad one_ne_zero zero_ne_one
  have hp3 : ¬ IsSquare (genusTwoQuadPoly3 a b) := by
    rw [show genusTwoQuadPoly3 a b = C (-1) * ((X - C b) * (X - C (genusTwoC a b))) by
      rw [genusTwoQuadPoly3_eq_neg_mul hba, map_neg, map_one, neg_one_mul]]
    exact not_isSquare_C_mul_quad (neg_ne_zero.mpr one_ne_zero) hbc
  exact ⟨hp1, not_isSquare_C_mul_X_sub_C (genusTwoMu_ne_zero hb0 hb1 hba), hp3⟩

end GenusTwoField

/-- Explicit evaluation `μ(-1, I) = 1` for the symmetric genus-two witness over `ℂ`. -/
@[simp, grind =] theorem genusTwoMu_neg_one_I : genusTwoMu (-1 : ℂ) Complex.I = 1 := by
  rw [genusTwoMu_def, div_eq_one_iff_eq (fun h ↦ by simpa using congrArg Complex.im h)]
  linear_combination -(Complex.I_sq : Complex.I ^ 2 = -1)

/-- Explicit evaluation `γ(-1, I) = -I` for the symmetric genus-two witness over `ℂ`. -/
@[simp, grind =] theorem genusTwoC_neg_one_I : genusTwoC (-1 : ℂ) Complex.I = -Complex.I := by
  rw [genusTwoC_def, div_eq_iff (fun h ↦ by simpa using congrArg Complex.im h)]
  linear_combination (Complex.I_sq : Complex.I ^ 2 = -1)

/-- Pairwise distinctness of the five symmetric branch points `0, 1, -1, I, -I` in `ℂ`. -/
theorem injective_genusTwoRoots_neg_one_I :
    Function.Injective (![0, 1, -1, Complex.I, genusTwoC (-1) Complex.I] : Fin 5 → ℂ) := by
  rw [genusTwoC_neg_one_I]; intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals rw [Complex.ext_iff] at hij; norm_num at hij

/-- Symmetric quintic factorization `X(X - 1)(X + 1)(X - I)(X + I) = X⁵ - X` in `ℂ[X]`. -/
theorem genusTwoLinearFactors_neg_one_I :
    (X * (X - 1) * (X - C (-1 : ℂ)) * (X - C Complex.I) * (X - C (-Complex.I)) : Polynomial ℂ) =
      X ^ 5 - X := by
  have hI : (C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  simp only [map_neg, map_one, sub_neg_eq_add]; linear_combination -(X ^ 3 - X) * hI

/-- Product identity `p₁ * p₂(-1, I) * p₃(-1, I) = -(X⁵ - X)` over `ℂ`. -/
theorem genusTwoQuadPoly_prod_neg_one_I : genusTwoQuadPoly1 * genusTwoQuadPoly2 (-1 : ℂ) Complex.I *
    genusTwoQuadPoly3 (-1 : ℂ) Complex.I = -(X ^ 5 - X : Polynomial ℂ) := by
  have hba : (Complex.I : ℂ) ≠ -1 := fun h ↦ by simpa using congrArg Complex.im h
  rw [genusTwoQuadPoly_prod_eq hba, genusTwoMu_neg_one_I, genusTwoC_neg_one_I,
    genusTwoLinearFactors_neg_one_I, map_neg, map_one, neg_one_mul]

/-- Isotropic sum-of-squares identity `((1 + X²)/2)² + (I(1 - X²)/2)² + (I X)² = 0` in `ℂ[X]`. -/
theorem genusThreeQuadPoly_sum_sq_eq_zero :
    (((1 + X ^ 2) / 2 : Polynomial ℂ)) ^ 2 + (C Complex.I * (1 - X ^ 2) / 2) ^ 2 +
      (C Complex.I * X) ^ 2 = 0 := by
  rw [show (2 : Polynomial ℂ) = C 2 from (map_ofNat C 2).symm, div_C, div_C]
  have hI : (C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hhalf : (C (2 : ℂ)⁻¹ : Polynomial ℂ) ^ 2 * 4 = 1 := by
    rw [show (4 : Polynomial ℂ) = C 4 from (map_ofNat C 4).symm, ← map_pow, ← map_mul]; norm_num
  linear_combination ((1 - X ^ 2) ^ 2 * (C (2 : ℂ)⁻¹) ^ 2 + X ^ 2) * hI + X ^ 2 * hhalf

/-- Linear independence over `ℂ` of `((1 + X²)/2, I(1 - X²)/2, I X)`. -/
theorem genusThreeQuadPoly_linearIndependent : LinearIndependent ℂ
    ![((1 + X ^ 2) / 2 : Polynomial ℂ), C Complex.I * (1 - X ^ 2) / 2, C Complex.I * X] := by
  rw [Fintype.linearIndependent_iff]; intro r hr; rw [Fin.sum_univ_three] at hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Polynomial.smul_eq_C_mul,
    show (2 : Polynomial ℂ) = C 2 from (map_ofNat C 2).symm, div_C] at hr
  have hexp : C (r 0) * ((1 + X ^ 2) * C (2 : ℂ)⁻¹) +
      C (r 1) * (C Complex.I * (1 - X ^ 2) * C (2 : ℂ)⁻¹) + C (r 2) * (C Complex.I * X) =
      C ((r 0 + r 1 * Complex.I) * (2 : ℂ)⁻¹) + C (r 2 * Complex.I) * X +
        C ((r 0 - r 1 * Complex.I) * (2 : ℂ)⁻¹) * X ^ 2 := by
    simp only [map_add, map_sub, map_mul]; ring
  rw [hexp, quadratic_poly_eq_zero_iff] at hr; rcases hr with ⟨hc0, hc1, hc2⟩
  have hsum : r 0 + r 1 * Complex.I = 0 := (mul_eq_zero.mp hc0).resolve_right (by norm_num)
  have hdiff : r 0 - r 1 * Complex.I = 0 := (mul_eq_zero.mp hc2).resolve_right (by norm_num)
  have hr2 : r 2 = 0 := (mul_eq_zero.mp hc1).resolve_right Complex.I_ne_zero
  have hr0 : r 0 = 0 := (mul_eq_zero.mp (show (2 : ℂ) * r 0 = 0 by
    linear_combination hsum + hdiff)).resolve_left two_ne_zero
  have hr1 : r 1 = 0 := (mul_eq_zero.mp (by rwa [hr0, zero_add] at hsum)).resolve_right
    Complex.I_ne_zero
  intro i; fin_cases i <;> assumption

end HyperellipticFamilies

/-! ### Part 5: Non-vacuity and hypothesis-sharpness witnesses in `ℝ³` and `ℂ³` -/

section Witnesses

/-- Enneper minimal surface Weierstrass map `z ↦ ((1 - z²)/2, I(1 + z²)/2, z)` into `ℂ³`. -/
noncomputable def enneperWeierstrassMap (z : ℂ) : Fin 3 → ℂ :=
  ![(1 - z ^ 2) / 2, Complex.I * (1 + z ^ 2) / 2, z]

theorem enneperWeierstrassMap_def (z : ℂ) :
    enneperWeierstrassMap z = ![(1 - z ^ 2) / 2, Complex.I * (1 + z ^ 2) / 2, z] := by rfl

/-- `Complex.enneperWeierstrassMap` is entire, weakly conformal, and not real two-plane-valued. -/
theorem enneperWeierstrassMap_spec :
    (∀ i, AnalyticOnNhd ℂ (fun z ↦ enneperWeierstrassMap z i) Set.univ) ∧
      (∀ z, ∑ i : Fin 3, (enneperWeierstrassMap z i) ^ 2 = 0) ∧
        ¬ IsRealTwoPlaneValued enneperWeierstrassMap Set.univ := by
  have han (i : Fin 3) : AnalyticOnNhd ℂ (fun z ↦ enneperWeierstrassMap z i) Set.univ := by
    fin_cases i
    · change AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 - z ^ 2) / 2) Set.univ; simp only [div_eq_mul_inv]
      exact (analyticOnNhd_const.sub (analyticOnNhd_id.pow 2)).mul analyticOnNhd_const
    · change AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.I * (1 + z ^ 2) / 2) Set.univ
      simp only [div_eq_mul_inv]
      exact (analyticOnNhd_const.mul (analyticOnNhd_const.add (analyticOnNhd_id.pow 2))).mul
        analyticOnNhd_const
    · exact analyticOnNhd_id
  have hsq (z : ℂ) : ∑ i : Fin 3, (enneperWeierstrassMap z i) ^ 2 = 0 := by
    simp only [enneperWeierstrassMap_def, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination ((1 + z ^ 2) ^ 2 / 4) * (Complex.I_sq : Complex.I ^ 2 = -1)
  refine ⟨han, hsq, ?_⟩
  rw [isRealTwoPlaneValued_iff_areComplexColinearOn isPreconnected_univ han (fun z _ ↦ hsq z)]
  rintro ⟨g, c, hcg⟩
  have h2_1 : (1 : ℂ) = c 2 * g 1 := by simpa [enneperWeierstrassMap_def] using hcg 2 1 trivial
  have hg1 : g 1 ≠ 0 := fun h0 ↦ by simp [h0] at h2_1
  have h0_1 : (0 : ℂ) = c 0 * g 1 := by simpa [enneperWeierstrassMap_def] using hcg 0 1 trivial
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h0_1.symm).resolve_right hg1
  have h0_0 : (1 / 2 : ℂ) = c 0 * g 0 := by simpa [enneperWeierstrassMap_def] using hcg 0 0 trivial
  rw [hc0, zero_mul] at h0_0; norm_num at h0_0

/-- Planar weakly conformal entire Weierstrass map `z ↦ (z, -I z, 0)` into `ℂ³`. -/
def planarWeierstrassMap (z : ℂ) : Fin 3 → ℂ := ![z, -Complex.I * z, 0]

theorem planarWeierstrassMap_def (z : ℂ) :
    planarWeierstrassMap z = ![z, -Complex.I * z, 0] := by rfl

/-- `Complex.planarWeierstrassMap` is entire, weakly conformal, and real two-plane-valued. -/
theorem planarWeierstrassMap_spec :
    (∀ i, AnalyticOnNhd ℂ (fun z ↦ planarWeierstrassMap z i) Set.univ) ∧
      (∀ z, ∑ i : Fin 3, (planarWeierstrassMap z i) ^ 2 = 0) ∧
        IsRealTwoPlaneValued planarWeierstrassMap Set.univ := ⟨fun i ↦ by
  fin_cases i
  · exact analyticOnNhd_id
  · exact analyticOnNhd_const.mul analyticOnNhd_id
  · exact analyticOnNhd_const,
  fun z ↦ by
    simp only [planarWeierstrassMap_def, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination z ^ 2 * (Complex.I_sq : Complex.I ^ 2 = -1),
  IsRealTwoPlaneValued.of_areComplexColinearOn
    ⟨id, ![1, -Complex.I, 0], fun i z _ ↦ by fin_cases i <;> simp [planarWeierstrassMap_def]⟩⟩

/-- Sharpness of weak conformality in `Complex.isRealTwoPlaneValued_iff_areComplexColinearOn`. -/
theorem exists_isRealTwoPlaneValued_and_not_areComplexColinearOn :
    ∃ v : ℂ → Fin 3 → ℂ, (∀ i, AnalyticOnNhd ℂ (fun z ↦ v z i) Set.univ) ∧
      IsRealTwoPlaneValued v Set.univ ∧ ¬ AreComplexColinearOn (fun i z ↦ v z i) Set.univ := by
  let v : ℂ → Fin 3 → ℂ := fun z ↦ ![1, z, 0]
  refine ⟨v, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> first | exact analyticOnNhd_const | exact analyticOnNhd_id
  · let e₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    refine ⟨Submodule.span ℝ {e₀, e₁}, finrank_span_pair_le_two e₀ e₁, fun z _ ↦ ?_⟩
    have h0 : e₀ ∈ Submodule.span ℝ {e₀, e₁} := Submodule.subset_span (by simp)
    have h1 : e₁ ∈ Submodule.span ℝ {e₀, e₁} := Submodule.subset_span (by simp)
    have hre : (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (v z i).re) = e₀ + z.re • e₁ := by
      ext i; fin_cases i <;> simp [v, e₀, e₁]
    have him : (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (v z i).im) = z.im • e₁ := by
      ext i; fin_cases i <;> simp [v, e₁]
    exact ⟨hre ▸ Submodule.add_mem _ h0 (Submodule.smul_mem _ _ h1),
      him ▸ Submodule.smul_mem _ _ h1⟩
  · rintro ⟨g, c, hcg⟩
    have h0_0 : (1 : ℂ) = c 0 * g 0 := by simpa [v] using hcg 0 0 trivial
    have h0_1 : (1 : ℂ) = c 0 * g 1 := by simpa [v] using hcg 0 1 trivial
    have hg01 : g 0 = g 1 := mul_left_cancel₀ (fun h ↦ by simp [h] at h0_0) (h0_0.symm.trans h0_1)
    have h1_0 : (0 : ℂ) = c 1 * g 0 := by simpa [v] using hcg 1 0 trivial
    have h1_1 : (1 : ℂ) = c 1 * g 1 := by simpa [v] using hcg 1 1 trivial
    rw [hg01] at h1_0; exact one_ne_zero (h1_1.trans h1_0.symm)

/-- Conformal tangent frame witness in `EuclideanSpace ℝ (Fin 3)` with energy and area `1`. -/
theorem exists_conformal_tangentFrame_fin_three : ∃ u v : EuclideanSpace ℝ (Fin 3),
    vecHopfDiff u v = 0 ∧ vecDirichletEnergyDensity u v = 1 ∧ vecAreaDensity u v = 1 :=
  ⟨!₂[1, 0, 0], !₂[0, 1, 0],
    by apply Complex.ext <;>
      simp [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three],
    by simp [vecDirichletEnergyDensity_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three],
    by simp [vecAreaDensity_def, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
      Fin.sum_univ_three]⟩

/-- Non-conformal tangent frame witness in `EuclideanSpace ℝ (Fin 3)` with strict gap. -/
theorem exists_nonconformal_tangentFrame_fin_three : ∃ u v : EuclideanSpace ℝ (Fin 3),
    vecHopfDiff u v ≠ 0 ∧ vecAreaDensity u v < vecDirichletEnergyDensity u v := by
  refine ⟨!₂[2, 0, 0], !₂[0, 1, 0], fun h ↦ ?_, ?_⟩
  · have hre := congrArg Complex.re h
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hre; norm_num at hre
  · rw [vecAreaDensity_def, vecDirichletEnergyDensity_def]
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
    rw [show (2 ^ 2 + 0 ^ 2 + 0 ^ 2) * (0 ^ 2 + 1 ^ 2 + 0 ^ 2) -
      (0 * 2 + 1 * 0 + 0 * 0) ^ 2 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]; norm_num

/-- Nonzero symmetric traceless `2 × 2` real matrix with `det = -1` and squared norm `2`. -/
theorem exists_ne_zero_isSymm_trace_eq_zero_det_eq_neg_one :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S ≠ 0 ∧ S.IsSymm ∧ S.trace = 0 ∧ S.det = -1 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, (S i j) ^ 2) = 2 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
  refine ⟨S, fun h0 ↦ by simpa [S] using congrArg (fun M ↦ M 0 0) h0,
    by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    by simp [S, Matrix.trace, Fin.sum_univ_two], by simp [S, Matrix.det_fin_two],
    by simp [S, Fin.sum_univ_two]; norm_num⟩

end Witnesses
end Complex
