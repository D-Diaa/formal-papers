/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Graded Adelic Small-Section Algebras and Distortion-Controlled Hermitian Approximations

This module defines `PaperLib.AlgebraicGeometry.AdelicSectionVolume.AdelicGradedSectionRing`, the
canonical algebraic-analytic carrier for graded adelically normed section algebras
$R = \bigoplus_{m \ge 0} H^0(\mathcal{X}, L^{\otimes m})$ of Hermitian and adelically metrized line
bundles over arithmetic varieties (Bost–Gillet–Soulé 1994, Zhang 1995, Moriwaki 2000/2009/2014,
Yuan 2008, Chen 2010).

Each degree $m$ carries:
- a finite-rank free $\mathbb{Z}$-lattice $R_m = H^0(\mathcal{X}, L^{\otimes m})$ embedded in an
  ambient commutative ring $A$, equipped with a $\mathbb{Z}$-basis of rank $r_m$;
- a submultiplicative, $\mathbb{Z}$-homogeneous sup-seminorm $\|\cdot\|_m$ on $R_m$ with
  $\|1\|_0 \le 1$;
- an approximating positive-definite Hermitian (Euclidean) Gram matrix $G_m$ on $R_m$ representing
  a John/Gromov ellipsoid approximation with explicit multiplicative distortion factor
  $c_m \ge 1$ satisfying $c_m^{-1} \|\cdot\|_{G_m} \le \|\cdot\|_m \le c_m \|\cdot\|_{G_m}$.

From these axioms alone — strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) — we prove finiteness of small-section balls, a coset-pigeonhole lattice-scaling
inequality, quantitative John/Gromov distortion comparison between sup-norm and Hermitian
log-counts $\widehat{h}^0$, a Minkowski / van der Corput lower bound comparing $\widehat{h}^0$ with
the Gillet–Soulé arithmetic Euler characteristic $\widehat{\chi}(R, m) = -\frac{1}{2}\log\det G_m$,
Veronese subalgebras $R^{[a]}$, constant-metric twists $R(0, c)$ with their exact $\widehat{\chi}$
shift law, and Frobenius–Schur coprime-degree persistence of nonzero small sections.

## Main declarations

- `PaperLib.AlgebraicGeometry.AdelicSectionVolume.basisCoordReal`,
  `PaperLib.AlgebraicGeometry.AdelicSectionVolume.hermitianNormOfGram`: real coordinate embedding
  and Gram-induced Euclidean norm on a finite-rank free $\mathbb{Z}$-lattice.
- `PaperLib.AlgebraicGeometry.AdelicSectionVolume.AdelicGradedSectionRing`: graded
  $\mathbb{Z}$-lattices with submultiplicative sup-norms and distortion-controlled Hermitian Gram
  approximations.
- `AdelicGradedSectionRing.smallSections`, `AdelicGradedSectionRing.scaledSmallSections`,
  `AdelicGradedSectionRing.hermitianSmallSections`, `AdelicGradedSectionRing.smallSectionLogCount`,
  `AdelicGradedSectionRing.hermitianSmallSectionLogCount`,
  `AdelicGradedSectionRing.arakelovEulerChar`: small-section sets, log-counts $\widehat{h}^0$,
  and arithmetic Euler characteristic $\widehat{\chi}$.
- `AdelicGradedSectionRing.ncard_scaledSmallSections_le`,
  `AdelicGradedSectionRing.abs_smallSectionLogCount_sub_hermitian_le`,
  `AdelicGradedSectionRing.arakelovEulerChar_sub_le_smallSectionLogCount`: coset scaling,
  John/Gromov distortion comparison, and Minkowski lower bound.
- `AdelicGradedSectionRing.veronese`, `AdelicGradedSectionRing.twistMetric`,
  `AdelicGradedSectionRing.exists_ne_zero_smallSection_of_coprime`: Veronese subalgebras,
  constant-metric twists, and eventual small-section existence.

## References

- J.-B. Bost, H. Gillet, C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. 7 (1994), 903–1027.
- S.-W. Zhang, *Positive line bundles on arithmetic varieties*,
  J. Amer. Math. Soc. 8 (1995), 187–221.
- A. Moriwaki, *Continuity of volume on arithmetic varieties*,
  J. Algebraic Geom. 18 (2009), 407–457.
- A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. 244, Amer. Math. Soc., 2014.
-/

public section

open Matrix MeasureTheory
open scoped BigOperators ENNReal Pointwise

namespace PaperLib.AlgebraicGeometry.AdelicSectionVolume

section HermitianGram

variable {A : Type*} [CommRing A]

/-- Real coordinate vector of a section with respect to a `ℤ`-basis of a submodule. -/
def basisCoordReal {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (s : M) : Fin r → ℝ :=
  fun i ↦ (b.repr s i : ℝ)

theorem basisCoordReal_def {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (s : M) :
    basisCoordReal b s = fun i ↦ (b.repr s i : ℝ) := by
  rfl

@[simp, grind =]
theorem basisCoordReal_apply {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (s : M) (i : Fin r) :
    basisCoordReal b s i = (b.repr s i : ℝ) := by
  rfl

@[simp]
theorem basisCoordReal_zero {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) :
    basisCoordReal b 0 = 0 := by
  ext i; simp [basisCoordReal_apply]

@[simp]
theorem basisCoordReal_add {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (s t : M) :
    basisCoordReal b (s + t) = basisCoordReal b s + basisCoordReal b t := by
  ext i; simp [basisCoordReal_apply]

@[simp]
theorem basisCoordReal_sub {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (s t : M) :
    basisCoordReal b (s - t) = basisCoordReal b s - basisCoordReal b t := by
  ext i; simp [basisCoordReal_apply]

@[simp]
theorem basisCoordReal_neg {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (s : M) :
    basisCoordReal b (-s) = -basisCoordReal b s := by
  ext i; simp [basisCoordReal_apply]

@[simp]
theorem basisCoordReal_zsmul {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (k : ℤ) (s : M) :
    basisCoordReal b (k • s) = (k : ℝ) • basisCoordReal b s := by
  ext i; simp [basisCoordReal_apply]

theorem basisCoordReal_injective {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) :
    Function.Injective (basisCoordReal b) := by
  intro s t h
  apply b.repr.injective
  ext i
  have hi := congrFun h i
  simp only [basisCoordReal_apply, Int.cast_inj] at hi
  exact hi

private lemma real_hermitian_dotProduct_mulVec_comm {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hH : G.IsHermitian) (u v : Fin r → ℝ) :
    v ⬝ᵥ G.mulVec u = u ⬝ᵥ G.mulVec v := by
  have hT : Gᵀ = G := by
    ext i j
    have hij := congrFun (congrFun hH i) j
    simpa [Matrix.conjTranspose_apply] using hij
  calc
    v ⬝ᵥ G.mulVec u = (v ᵥ* G) ⬝ᵥ u := dotProduct_mulVec v G u
    _ = (Gᵀ *ᵥ v) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
    _ = (G *ᵥ v) ⬝ᵥ u := by rw [hT]
    _ = u ⬝ᵥ G.mulVec v := dotProduct_comm _ _

/-- Euclidean (Hermitian) norm on a finite-rank free `ℤ`-module `M` induced by a positive-definite
real Gram matrix `G` in the `ℤ`-basis `b`. -/
noncomputable def hermitianNormOfGram {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (G : Matrix (Fin r) (Fin r) ℝ) (s : M) : ℝ :=
  Real.sqrt (star (basisCoordReal b s) ⬝ᵥ G.mulVec (basisCoordReal b s))

theorem hermitianNormOfGram_def {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (G : Matrix (Fin r) (Fin r) ℝ) (s : M) :
    hermitianNormOfGram b G s =
      Real.sqrt (star (basisCoordReal b s) ⬝ᵥ G.mulVec (basisCoordReal b s)) := by
  rfl

@[simp]
theorem hermitianNormOfGram_nonneg {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (G : Matrix (Fin r) (Fin r) ℝ) (s : M) :
    0 ≤ hermitianNormOfGram b G s :=
  Real.sqrt_nonneg _

@[simp]
theorem hermitianNormOfGram_zero {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (G : Matrix (Fin r) (Fin r) ℝ) :
    hermitianNormOfGram b G 0 = 0 := by
  simp [hermitianNormOfGram_def]

theorem hermitianNormOfGram_sq {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) (s : M) :
    hermitianNormOfGram b G s ^ 2 = star (basisCoordReal b s) ⬝ᵥ G.mulVec (basisCoordReal b s) :=
  Real.sq_sqrt (hG.posSemidef.dotProduct_mulVec_nonneg _)

theorem hermitianNormOfGram_zsmul {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (G : Matrix (Fin r) (Fin r) ℝ) (k : ℤ) (s : M) :
    hermitianNormOfGram b G (k • s) = |(k : ℝ)| * hermitianNormOfGram b G s := by
  rw [hermitianNormOfGram_def, hermitianNormOfGram_def, basisCoordReal_zsmul]
  have hquad :
      star ((k : ℝ) • basisCoordReal b s) ⬝ᵥ G.mulVec ((k : ℝ) • basisCoordReal b s) =
        (k : ℝ) ^ 2 * (star (basisCoordReal b s) ⬝ᵥ G.mulVec (basisCoordReal b s)) := by
    simp only [star_trivial, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, sq]
    ring
  rw [hquad, Real.sqrt_mul (sq_nonneg (k : ℝ)), Real.sqrt_sq_eq_abs]

theorem hermitianNormOfGram_neg {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (G : Matrix (Fin r) (Fin r) ℝ) (s : M) :
    hermitianNormOfGram b G (-s) = hermitianNormOfGram b G s := by
  simpa using hermitianNormOfGram_zsmul b G (-1) s

theorem hermitianNormOfGram_add_le {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) (s t : M) :
    hermitianNormOfGram b G (s + t) ≤ hermitianNormOfGram b G s + hermitianNormOfGram b G t := by
  set u := basisCoordReal b s
  set v := basisCoordReal b t
  have hcross : v ⬝ᵥ G.mulVec u = u ⬝ᵥ G.mulVec v :=
    real_hermitian_dotProduct_mulVec_comm hG.isHermitian u v
  have hq : ∀ x : Fin r → ℝ, 0 ≤ x ⬝ᵥ G.mulVec x := fun x ↦ by
    simpa [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg x
  have hcs_sq : (u ⬝ᵥ G.mulVec v) ^ 2 ≤ (u ⬝ᵥ G.mulVec u) * (v ⬝ᵥ G.mulVec v) := by
    by_cases hvv : v ⬝ᵥ G.mulVec v = 0
    · have hv0 : v = 0 := by
        by_contra hne
        exact ne_of_gt (by simpa [star_trivial] using hG.dotProduct_mulVec_pos hne) hvv
      simp [hv0]
    · have hvv_pos : 0 < v ⬝ᵥ G.mulVec v := lt_of_le_of_ne (hq v) (Ne.symm hvv)
      set α : ℝ := -(u ⬝ᵥ G.mulVec v) / (v ⬝ᵥ G.mulVec v)
      have h0 : 0 ≤ (u + α • v) ⬝ᵥ G.mulVec (u + α • v) := hq (u + α • v)
      have hexp :
          (u + α • v) ⬝ᵥ G.mulVec (u + α • v) =
            (u ⬝ᵥ G.mulVec u) + 2 * α * (u ⬝ᵥ G.mulVec v) + α ^ 2 * (v ⬝ᵥ G.mulVec v) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross]
        ring
      rw [hexp] at h0
      have hmul := mul_nonneg h0 (le_of_lt hvv_pos)
      have hsimp :
          ((u ⬝ᵥ G.mulVec u) + 2 * α * (u ⬝ᵥ G.mulVec v) + α ^ 2 * (v ⬝ᵥ G.mulVec v)) *
            (v ⬝ᵥ G.mulVec v) =
            (u ⬝ᵥ G.mulVec u) * (v ⬝ᵥ G.mulVec v) - (u ⬝ᵥ G.mulVec v) ^ 2 := by
        simp only [α]
        field_simp [ne_of_gt hvv_pos]
        ring
      linarith
  have hcs : u ⬝ᵥ G.mulVec v ≤ hermitianNormOfGram b G s * hermitianNormOfGram b G t := by
    have hsq : (u ⬝ᵥ G.mulVec v) ^ 2 ≤
        (hermitianNormOfGram b G s * hermitianNormOfGram b G t) ^ 2 := by
      rw [mul_pow, hermitianNormOfGram_sq b hG s, hermitianNormOfGram_sq b hG t]
      simpa [star_trivial] using hcs_sq
    nlinarith [mul_nonneg (hermitianNormOfGram_nonneg b G s) (hermitianNormOfGram_nonneg b G t)]
  have hsum_sq :
      (u + v) ⬝ᵥ G.mulVec (u + v) ≤
        (hermitianNormOfGram b G s + hermitianNormOfGram b G t) ^ 2 := by
    have hexp : (u + v) ⬝ᵥ G.mulVec (u + v) =
        (u ⬝ᵥ G.mulVec u) + 2 * (u ⬝ᵥ G.mulVec v) + (v ⬝ᵥ G.mulVec v) := by
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hcross]
      ring
    rw [hexp, add_sq]
    have hs := hermitianNormOfGram_sq b hG s
    have ht := hermitianNormOfGram_sq b hG t
    simp only [star_trivial] at hs ht
    linarith
  rw [hermitianNormOfGram_def, basisCoordReal_add]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (hermitianNormOfGram_nonneg b G s)
    (hermitianNormOfGram_nonneg b G t), ?_⟩
  simpa [star_trivial] using hsum_sq

theorem hermitianNormOfGram_eq_zero_iff {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) (s : M) :
    hermitianNormOfGram b G s = 0 ↔ s = 0 := by
  constructor
  · intro h
    have hsq : star (basisCoordReal b s) ⬝ᵥ G.mulVec (basisCoordReal b s) = 0 := by
      rw [← hermitianNormOfGram_sq b hG s, h, sq, mul_zero]
    by_contra hs
    have hne : basisCoordReal b s ≠ 0 := fun h0 ↦
      hs (basisCoordReal_injective b (by simpa using h0))
    exact ne_of_gt (hG.dotProduct_mulVec_pos hne) hsq
  · rintro rfl
    exact hermitianNormOfGram_zero b G

theorem hermitianNormOfGram_smul_gram {M : Submodule ℤ A} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (G : Matrix (Fin r) (Fin r) ℝ) {c : ℝ} (hc : 0 ≤ c) (s : M) :
    hermitianNormOfGram b (c • G) s = Real.sqrt c * hermitianNormOfGram b G s := by
  rw [hermitianNormOfGram_def, hermitianNormOfGram_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Real.sqrt_mul hc]

end HermitianGram

section CoreStructure

/-- A graded adelically normed section algebra $R = \bigoplus_{m \ge 0} R_m$ inside a commutative
ring `A`, modeling $R_m = H^0(\mathcal{X}, L^{\otimes m})$ equipped with submultiplicative
sup-seminorms and distortion-controlled positive-definite Hermitian (John/Gromov) Gram
approximations in every degree. -/
structure AdelicGradedSectionRing (A : Type*) [CommRing A] where
  /-- The degree-$m$ section lattice $R_m = H^0(\mathcal{X}, L^{\otimes m}) \subseteq A$. -/
  sections : ℕ → Submodule ℤ A
  /-- The unit section $1$ lies in degree $0$. -/
  one_mem : (1 : A) ∈ sections 0
  /-- Graded ring multiplication $R_m \cdot R_n \subseteq R_{m+n}$. -/
  mul_mem : ∀ {m n : ℕ} {s t : A}, s ∈ sections m → t ∈ sections n → s * t ∈ sections (m + n)
  /-- The $\mathbb{Z}$-rank $r_m = \mathrm{rk}_{\mathbb{Z}}(R_m)$. -/
  rank : ℕ → ℕ
  /-- A $\mathbb{Z}$-basis of $R_m$ indexed by `Fin (rank m)`. -/
  basis : ∀ m : ℕ, Module.Basis (Fin (rank m)) ℤ (sections m)
  /-- The adelic / archimedean sup-seminorm $\|\cdot\|_m$ on degree-$m$ sections. -/
  supNorm : ℕ → A → ℝ
  /-- Nonnegativity of `supNorm`. -/
  supNorm_nonneg : ∀ (m : ℕ) (s : A), 0 ≤ supNorm m s
  /-- Vanishing of `supNorm` on $0$. -/
  supNorm_zero : ∀ m : ℕ, supNorm m 0 = 0
  /-- $\mathbb{Z}$-homogeneity of `supNorm` on `sections m`. -/
  supNorm_zsmul :
    ∀ (m : ℕ) (k : ℤ) {s : A}, s ∈ sections m → supNorm m (k • s) = |(k : ℝ)| * supNorm m s
  /-- Triangle inequality for `supNorm` on `sections m`. -/
  supNorm_add_le :
    ∀ (m : ℕ) {s t : A}, s ∈ sections m → t ∈ sections m →
      supNorm m (s + t) ≤ supNorm m s + supNorm m t
  /-- Submultiplicativity of `supNorm` across degrees. -/
  supNorm_mul_le :
    ∀ {m n : ℕ} {s t : A}, s ∈ sections m → t ∈ sections n →
      supNorm (m + n) (s * t) ≤ supNorm m s * supNorm n t
  /-- Normalization $\|1\|_0 \le 1$. -/
  supNorm_one_le : supNorm 0 1 ≤ 1
  /-- Positive-definite Hermitian (Euclidean) Gram matrix $G_m$ approximating $\|\cdot\|_m$. -/
  gram : ∀ m : ℕ, Matrix (Fin (rank m)) (Fin (rank m)) ℝ
  /-- Positive definiteness of each Hermitian Gram matrix $G_m$. -/
  gram_posDef : ∀ m : ℕ, (gram m).PosDef
  /-- Multiplicative John/Gromov distortion factor $c_m \ge 1$ between sup-norm and Hermitian
  approximation in degree $m$. -/
  distortion : ℕ → ℝ
  /-- Every distortion factor satisfies $c_m \ge 1$. -/
  one_le_distortion : ∀ m : ℕ, 1 ≤ distortion m
  /-- Lower John/Gromov comparison $\|\cdot\|_{G_m} \le c_m \|\cdot\|_m$. -/
  hermitianNorm_le_distortion_mul_supNorm :
    ∀ (m : ℕ) {s : A} (hs : s ∈ sections m),
      hermitianNormOfGram (basis m) (gram m) ⟨s, hs⟩ ≤ distortion m * supNorm m s
  /-- Upper John/Gromov comparison $\|\cdot\|_m \le c_m \|\cdot\|_{G_m}$. -/
  supNorm_le_distortion_mul_hermitianNorm :
    ∀ (m : ℕ) {s : A} (hs : s ∈ sections m),
      supNorm m s ≤ distortion m * hermitianNormOfGram (basis m) (gram m) ⟨s, hs⟩

end CoreStructure

namespace AdelicGradedSectionRing

variable {A : Type*} [CommRing A]

/-- The Hermitian (Euclidean) approximation norm on `R.sections m` induced by `R.gram m`. -/
noncomputable def hermitianNorm (R : AdelicGradedSectionRing A) (m : ℕ) (s : R.sections m) : ℝ :=
  hermitianNormOfGram (R.basis m) (R.gram m) s

theorem hermitianNorm_def (R : AdelicGradedSectionRing A) (m : ℕ) (s : R.sections m) :
    R.hermitianNorm m s = hermitianNormOfGram (R.basis m) (R.gram m) s := by
  rfl

@[simp]
theorem hermitianNorm_nonneg (R : AdelicGradedSectionRing A) (m : ℕ) (s : R.sections m) :
    0 ≤ R.hermitianNorm m s :=
  hermitianNormOfGram_nonneg _ _ _

@[simp]
theorem hermitianNorm_zero (R : AdelicGradedSectionRing A) (m : ℕ) :
    R.hermitianNorm m 0 = 0 :=
  hermitianNormOfGram_zero _ _

theorem supNorm_neg (R : AdelicGradedSectionRing A) (m : ℕ) {s : A} (hs : s ∈ R.sections m) :
    R.supNorm m (-s) = R.supNorm m s := by
  simpa using R.supNorm_zsmul m (-1) hs

theorem supNorm_sub_le (R : AdelicGradedSectionRing A) (m : ℕ) {s t : A}
    (hs : s ∈ R.sections m) (ht : t ∈ R.sections m) :
    R.supNorm m (s - t) ≤ R.supNorm m s + R.supNorm m t := by
  rw [sub_eq_add_neg]
  calc
    R.supNorm m (s + -t) ≤ R.supNorm m s + R.supNorm m (-t) :=
      R.supNorm_add_le m hs (Submodule.neg_mem _ ht)
    _ = R.supNorm m s + R.supNorm m t := by rw [R.supNorm_neg m ht]

theorem supNorm_eq_zero_iff (R : AdelicGradedSectionRing A) (m : ℕ) {s : A}
    (hs : s ∈ R.sections m) :
    R.supNorm m s = 0 ↔ s = 0 := by
  constructor
  · intro h0
    have h1 : R.hermitianNorm m ⟨s, hs⟩ ≤ 0 := by
      have := R.hermitianNorm_le_distortion_mul_supNorm m hs
      rw [h0, mul_zero] at this
      exact this
    have h2 : R.hermitianNorm m ⟨s, hs⟩ = 0 :=
      le_antisymm h1 (R.hermitianNorm_nonneg m ⟨s, hs⟩)
    exact congrArg Subtype.val
      ((hermitianNormOfGram_eq_zero_iff (R.basis m) (R.gram_posDef m) ⟨s, hs⟩).mp h2)
  · rintro rfl
    exact R.supNorm_zero m

theorem pow_mem (R : AdelicGradedSectionRing A) {m : ℕ} {s : A} (hs : s ∈ R.sections m) :
    ∀ k : ℕ, s ^ k ∈ R.sections (k * m)
  | 0 => by simpa using R.one_mem
  | k + 1 => by
    simpa [pow_succ, Nat.succ_mul] using R.mul_mem (R.pow_mem hs k) hs

theorem supNorm_pow_le (R : AdelicGradedSectionRing A) {m : ℕ} {s : A} (hs : s ∈ R.sections m) :
    ∀ k : ℕ, R.supNorm (k * m) (s ^ k) ≤ R.supNorm m s ^ k
  | 0 => by simpa using R.supNorm_one_le
  | k + 1 => by
    have hmul := R.supNorm_mul_le (R.pow_mem hs k) hs
    have h1 : R.supNorm (k * m + m) (s ^ k * s) ≤ R.supNorm m s ^ k * R.supNorm m s :=
      le_trans hmul (mul_le_mul_of_nonneg_right (R.supNorm_pow_le hs k) (R.supNorm_nonneg m s))
    simpa [pow_succ, Nat.succ_mul] using h1

/-- Radius-$r$ small sections in degree $m$: $\{s \in R_m : \|s\|_m \le r\}$. -/
def scaledSmallSections (R : AdelicGradedSectionRing A) (m : ℕ) (r : ℝ) : Set A :=
  {s : A | s ∈ R.sections m ∧ R.supNorm m s ≤ r}

theorem scaledSmallSections_def (R : AdelicGradedSectionRing A) (m : ℕ) (r : ℝ) :
    R.scaledSmallSections m r = {s : A | s ∈ R.sections m ∧ R.supNorm m s ≤ r} := by
  rfl

@[simp, grind =]
theorem mem_scaledSmallSections_iff (R : AdelicGradedSectionRing A) (m : ℕ) (r : ℝ) (s : A) :
    s ∈ R.scaledSmallSections m r ↔ s ∈ R.sections m ∧ R.supNorm m s ≤ r := by
  rfl

/-- Small sections in degree $m$: $\widehat{H}^0(R, m) = \{s \in R_m : \|s\|_m \le 1\}$. -/
def smallSections (R : AdelicGradedSectionRing A) (m : ℕ) : Set A :=
  R.scaledSmallSections m 1

theorem smallSections_def (R : AdelicGradedSectionRing A) (m : ℕ) :
    R.smallSections m = {s : A | s ∈ R.sections m ∧ R.supNorm m s ≤ 1} := by
  rfl

@[simp, grind =]
theorem mem_smallSections_iff (R : AdelicGradedSectionRing A) (m : ℕ) (s : A) :
    s ∈ R.smallSections m ↔ s ∈ R.sections m ∧ R.supNorm m s ≤ 1 := by
  rfl

/-- Hermitian small sections in degree $m$: $\{s \in R_m : \|s\|_{G_m} \le r\}$. -/
def scaledHermitianSmallSections (R : AdelicGradedSectionRing A) (m : ℕ) (r : ℝ) : Set A :=
  {s : A | ∃ hs : s ∈ R.sections m, R.hermitianNorm m ⟨s, hs⟩ ≤ r}

theorem scaledHermitianSmallSections_def (R : AdelicGradedSectionRing A) (m : ℕ) (r : ℝ) :
    R.scaledHermitianSmallSections m r =
      {s : A | ∃ hs : s ∈ R.sections m, R.hermitianNorm m ⟨s, hs⟩ ≤ r} := by
  rfl

@[grind =]
theorem mem_scaledHermitianSmallSections_iff (R : AdelicGradedSectionRing A)
    (m : ℕ) (r : ℝ) (s : A) :
    s ∈ R.scaledHermitianSmallSections m r ↔
      ∃ hs : s ∈ R.sections m, R.hermitianNorm m ⟨s, hs⟩ ≤ r := by
  rfl

/-- Hermitian unit-ball small sections in degree $m$: $\{s \in R_m : \|s\|_{G_m} \le 1\}$. -/
def hermitianSmallSections (R : AdelicGradedSectionRing A) (m : ℕ) : Set A :=
  R.scaledHermitianSmallSections m 1

theorem hermitianSmallSections_def (R : AdelicGradedSectionRing A) (m : ℕ) :
    R.hermitianSmallSections m =
      {s : A | ∃ hs : s ∈ R.sections m, R.hermitianNorm m ⟨s, hs⟩ ≤ 1} := by
  rfl

@[grind =]
theorem mem_hermitianSmallSections_iff (R : AdelicGradedSectionRing A) (m : ℕ) (s : A) :
    s ∈ R.hermitianSmallSections m ↔
      ∃ hs : s ∈ R.sections m, R.hermitianNorm m ⟨s, hs⟩ ≤ 1 := by
  rfl

theorem zero_mem_scaledSmallSections (R : AdelicGradedSectionRing A) (m : ℕ)
    {r : ℝ} (hr : 0 ≤ r) :
    (0 : A) ∈ R.scaledSmallSections m r :=
  ⟨Submodule.zero_mem _, by rw [R.supNorm_zero]; exact hr⟩

theorem zero_mem_smallSections (R : AdelicGradedSectionRing A) (m : ℕ) :
    (0 : A) ∈ R.smallSections m :=
  R.zero_mem_scaledSmallSections m zero_le_one

theorem zero_mem_hermitianSmallSections (R : AdelicGradedSectionRing A) (m : ℕ) :
    (0 : A) ∈ R.hermitianSmallSections m := by
  refine ⟨Submodule.zero_mem _, ?_⟩
  change R.hermitianNorm m 0 ≤ 1
  rw [hermitianNorm_zero]
  exact zero_le_one

theorem one_mem_smallSections_zero (R : AdelicGradedSectionRing A) :
    (1 : A) ∈ R.smallSections 0 :=
  ⟨R.one_mem, R.supNorm_one_le⟩

theorem mul_mem_smallSections (R : AdelicGradedSectionRing A) {m n : ℕ} {s t : A}
    (hs : s ∈ R.smallSections m) (ht : t ∈ R.smallSections n) :
    s * t ∈ R.smallSections (m + n) := by
  refine ⟨R.mul_mem hs.1 ht.1, ?_⟩
  calc
    R.supNorm (m + n) (s * t) ≤ R.supNorm m s * R.supNorm n t := R.supNorm_mul_le hs.1 ht.1
    _ ≤ 1 * 1 := mul_le_mul hs.2 ht.2 (R.supNorm_nonneg n t) zero_le_one
    _ = 1 := one_mul 1

theorem pow_mem_smallSections (R : AdelicGradedSectionRing A) {m : ℕ} {s : A}
    (hs : s ∈ R.smallSections m) (k : ℕ) :
    s ^ k ∈ R.smallSections (k * m) := by
  refine ⟨R.pow_mem hs.1 k, ?_⟩
  calc
    R.supNorm (k * m) (s ^ k) ≤ R.supNorm m s ^ k := R.supNorm_pow_le hs.1 k
    _ ≤ 1 ^ k := pow_le_pow_left₀ (R.supNorm_nonneg m s) hs.2 k
    _ = 1 := one_pow k

theorem scaledSmallSections_mono (R : AdelicGradedSectionRing A) (m : ℕ) {r₁ r₂ : ℝ}
    (h : r₁ ≤ r₂) :
    R.scaledSmallSections m r₁ ⊆ R.scaledSmallSections m r₂ :=
  fun _ hs ↦ ⟨hs.1, le_trans hs.2 h⟩

theorem smallSections_subset_scaledHermitian (R : AdelicGradedSectionRing A) (m : ℕ) :
    R.smallSections m ⊆ R.scaledHermitianSmallSections m (R.distortion m) := by
  intro s hs; refine ⟨hs.1, ?_⟩
  calc
    R.hermitianNorm m ⟨s, hs.1⟩ ≤ R.distortion m * R.supNorm m s :=
      R.hermitianNorm_le_distortion_mul_supNorm m hs.1
    _ ≤ R.distortion m * 1 :=
      mul_le_mul_of_nonneg_left hs.2 (le_trans zero_le_one (R.one_le_distortion m))
    _ = R.distortion m := mul_one _

theorem hermitianSmallSections_subset_scaledSmall (R : AdelicGradedSectionRing A) (m : ℕ) :
    R.hermitianSmallSections m ⊆ R.scaledSmallSections m (R.distortion m) := by
  intro s ⟨hs, hnorm⟩; refine ⟨hs, ?_⟩
  calc
    R.supNorm m s ≤ R.distortion m * R.hermitianNorm m ⟨s, hs⟩ :=
      R.supNorm_le_distortion_mul_hermitianNorm m hs
    _ ≤ R.distortion m * 1 :=
      mul_le_mul_of_nonneg_left hnorm (le_trans zero_le_one (R.one_le_distortion m))
    _ = R.distortion m := mul_one _

/-! ### Finiteness of Lattice Balls via Positive-Definite Spectral Bounds -/

private lemma real_sqrt_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma real_spectral_eq {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hH : G.IsHermitian) :
    G = (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ) *
      Matrix.diagonal hH.eigenvalues * star (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ) := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Function.comp_def] using h

private lemma posDef_quadForm_lower_bound {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin r → ℝ, c * ∑ i : Fin r, (v i) ^ 2 ≤ star v ⬝ᵥ G.mulVec v := by
  by_cases hr : r = 0
  · subst hr; exact ⟨1, zero_lt_one, fun _ ↦ by simp⟩
  · have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
    have hH : G.IsHermitian := hG.isHermitian
    let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    have hμ_pos : 0 < μ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hG.eigenvalues_pos i
    refine ⟨μ, hμ_pos, fun v ↦ ?_⟩
    let U : Matrix (Fin r) (Fin r) ℝ := hH.eigenvectorUnitary
    have hU_mul_star : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
    set w : Fin r → ℝ := (star U).mulVec v
    have hspec : G = U * Matrix.diagonal hH.eigenvalues * star U := real_spectral_eq hH
    have hvU : v ᵥ* U = w := by
      ext j
      simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.star_apply, star_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hquad : star v ⬝ᵥ G.mulVec v = ∑ i : Fin r, hH.eigenvalues i * (w i) ^ 2 := by
      have h1 : G.mulVec v = U.mulVec ((Matrix.diagonal hH.eigenvalues).mulVec w) := by
        conv_lhs => rw [hspec]
        simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, star_trivial, dotProduct_mulVec, hvU]
      simp only [Matrix.mulVec_diagonal, dotProduct, sq]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hnorm : ∑ i : Fin r, (w i) ^ 2 = ∑ i : Fin r, (v i) ^ 2 := by
      have h1 : w ⬝ᵥ w = v ⬝ᵥ (U * star U).mulVec v := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec v U, hvU]
      rw [hU_mul_star, Matrix.one_mulVec] at h1
      simpa [dotProduct, sq] using h1
    rw [hquad, ← hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

theorem finite_int_quadForm_le {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) (B : ℝ) :
    {z : Fin r → ℤ | star (fun i ↦ (z i : ℝ)) ⬝ᵥ G.mulVec (fun i ↦ (z i : ℝ)) ≤ B}.Finite := by
  obtain ⟨c, hc_pos, hlb⟩ := posDef_quadForm_lower_bound hG
  set M : ℤ := (Nat.ceil (Real.sqrt (max B 0 / c)) : ℤ)
  have hsub :
      {z : Fin r → ℤ | star (fun i ↦ (z i : ℝ)) ⬝ᵥ G.mulVec (fun i ↦ (z i : ℝ)) ≤ B} ⊆
        Set.pi Set.univ (fun _ : Fin r ↦ Set.Icc (-M) M) := by
    intro z hz i _
    have hsum : c * ∑ j : Fin r, ((z j : ℝ)) ^ 2 ≤ B :=
      le_trans (hlb (fun j ↦ (z j : ℝ))) hz
    have hsq_i : ((z i : ℝ)) ^ 2 ≤ max B 0 / c := by
      have hterm : ((z i : ℝ)) ^ 2 ≤ ∑ j : Fin r, ((z j : ℝ)) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j : ℝ)) (Finset.mem_univ i)
      have hmul : c * ((z i : ℝ)) ^ 2 ≤ max B 0 :=
        le_trans (mul_le_mul_of_nonneg_left hterm (le_of_lt hc_pos))
          (le_trans hsum (le_max_left B 0))
      exact (le_div_iff₀ hc_pos).mpr (by linarith)
    have habs : |(z i : ℝ)| ≤ Real.sqrt (max B 0 / c) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_i
    have hleM : |(z i : ℝ)| ≤ (M : ℝ) :=
      le_trans habs (by exact_mod_cast Nat.le_ceil (Real.sqrt (max B 0 / c)))
    have hbounds := abs_le.mp hleM
    exact ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩
  exact (Set.Finite.pi fun _ ↦ Set.finite_Icc (-M) M).subset hsub

theorem finite_scaledHermitianSmallSections (R : AdelicGradedSectionRing A) (m : ℕ) (r : ℝ) :
    (R.scaledHermitianSmallSections m r).Finite := by
  let f : (Fin (R.rank m) → ℤ) → A :=
    fun z ↦ ((R.basis m).repr.symm (Finsupp.equivFunOnFinite.symm z) : A)
  have hsub :
      R.scaledHermitianSmallSections m r ⊆
        f '' {z : Fin (R.rank m) → ℤ |
          star (fun i ↦ (z i : ℝ)) ⬝ᵥ (R.gram m).mulVec (fun i ↦ (z i : ℝ)) ≤ (max r 0) ^ 2} := by
    intro s ⟨hs, hnorm⟩
    refine ⟨fun i ↦ (R.basis m).repr ⟨s, hs⟩ i, ?_, ?_⟩
    · have h1 : R.hermitianNorm m ⟨s, hs⟩ ≤ max r 0 := le_trans hnorm (le_max_left r 0)
      have h2 : R.hermitianNorm m ⟨s, hs⟩ ^ 2 ≤ (max r 0) ^ 2 :=
        pow_le_pow_left₀ (R.hermitianNorm_nonneg m ⟨s, hs⟩) h1 2
      simpa [hermitianNorm_def, hermitianNormOfGram_sq (R.basis m) (R.gram_posDef m),
        basisCoordReal_def] using h2
    · simp only [f]
      have heq : Finsupp.equivFunOnFinite.symm (fun i ↦ (R.basis m).repr ⟨s, hs⟩ i) =
          (R.basis m).repr ⟨s, hs⟩ := by ext i; simp
      rw [heq, LinearEquiv.symm_apply_apply]
  exact ((finite_int_quadForm_le (R.gram_posDef m) ((max r 0) ^ 2)).image f).subset hsub

theorem finite_hermitianSmallSections (R : AdelicGradedSectionRing A) (m : ℕ) :
    (R.hermitianSmallSections m).Finite :=
  R.finite_scaledHermitianSmallSections m 1

theorem finite_scaledSmallSections (R : AdelicGradedSectionRing A) (m : ℕ) (r : ℝ) :
    (R.scaledSmallSections m r).Finite := by
  have hsub :
      R.scaledSmallSections m r ⊆
        R.scaledHermitianSmallSections m (R.distortion m * max r 0) := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    calc
      R.hermitianNorm m ⟨s, hs.1⟩ ≤ R.distortion m * R.supNorm m s :=
        R.hermitianNorm_le_distortion_mul_supNorm m hs.1
      _ ≤ R.distortion m * max r 0 :=
        mul_le_mul_of_nonneg_left (le_trans hs.2 (le_max_left r 0))
          (le_trans zero_le_one (R.one_le_distortion m))
  exact (R.finite_scaledHermitianSmallSections m _).subset hsub

theorem finite_smallSections (R : AdelicGradedSectionRing A) (m : ℕ) :
    (R.smallSections m).Finite :=
  R.finite_scaledSmallSections m 1

theorem one_le_ncard_smallSections (R : AdelicGradedSectionRing A) (m : ℕ) :
    1 ≤ (R.smallSections m).ncard :=
  Nat.succ_le_of_lt ((Set.ncard_pos (R.finite_smallSections m)).mpr ⟨0, R.zero_mem_smallSections m⟩)

theorem one_le_ncard_hermitianSmallSections (R : AdelicGradedSectionRing A) (m : ℕ) :
    1 ≤ (R.hermitianSmallSections m).ncard :=
  Nat.succ_le_of_lt
    ((Set.ncard_pos (R.finite_hermitianSmallSections m)).mpr
      ⟨0, R.zero_mem_hermitianSmallSections m⟩)

/-! ### Arithmetic Log-Counts and Euler Characteristic -/

/-- Logarithmic small-section count $\widehat{h}^0(R, m) = \log \#\widehat{H}^0(R, m)$. -/
noncomputable def smallSectionLogCount (R : AdelicGradedSectionRing A) (m : ℕ) : ℝ :=
  Real.log ((R.smallSections m).ncard : ℝ)

theorem smallSectionLogCount_def (R : AdelicGradedSectionRing A) (m : ℕ) :
    R.smallSectionLogCount m = Real.log ((R.smallSections m).ncard : ℝ) := by
  rfl

@[simp]
theorem smallSectionLogCount_nonneg (R : AdelicGradedSectionRing A) (m : ℕ) :
    0 ≤ R.smallSectionLogCount m :=
  Real.log_nonneg (by exact_mod_cast R.one_le_ncard_smallSections m)

/-- Logarithmic Hermitian small-section count
$\widehat{h}^0_{\mathrm{herm}}(R, m) = \log \#\{s \in R_m : \|s\|_{G_m} \le 1\}$. -/
noncomputable def hermitianSmallSectionLogCount (R : AdelicGradedSectionRing A) (m : ℕ) : ℝ :=
  Real.log ((R.hermitianSmallSections m).ncard : ℝ)

theorem hermitianSmallSectionLogCount_def (R : AdelicGradedSectionRing A) (m : ℕ) :
    R.hermitianSmallSectionLogCount m = Real.log ((R.hermitianSmallSections m).ncard : ℝ) := by
  rfl

@[simp]
theorem hermitianSmallSectionLogCount_nonneg (R : AdelicGradedSectionRing A) (m : ℕ) :
    0 ≤ R.hermitianSmallSectionLogCount m :=
  Real.log_nonneg (by exact_mod_cast R.one_le_ncard_hermitianSmallSections m)

/-- Gillet–Soulé arithmetic Euler characteristic (Arakelov degree) of $(R_m, G_m)$:
$\widehat{\chi}(R, m) = -\log \mathrm{covol}(R_m, G_m) = -\frac{1}{2} \log \det G_m$. -/
noncomputable def arakelovEulerChar (R : AdelicGradedSectionRing A) (m : ℕ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (R.gram m).det

theorem arakelovEulerChar_def (R : AdelicGradedSectionRing A) (m : ℕ) :
    R.arakelovEulerChar m = -(1 / 2 : ℝ) * Real.log (R.gram m).det := by
  rfl

/-! ### Coset Pigeonhole Lattice-Scaling Inequalities -/

/-- General coset-pigeonhole scaling inequality for any finite subset of a free `ℤ`-lattice:
if every pairwise difference $x - y$ divisible by $N$ lies in $N \cdot B$, then
$|S| \le N^r |B|$. -/
theorem ncard_le_pow_mul_ncard_of_coset_diff {M : Submodule ℤ A} {r N : ℕ}
    (b : Module.Basis (Fin r) ℤ M) (hN : 0 < N) {S B : Set A}
    (hS_sub : S ⊆ (M : Set A)) (hS_fin : S.Finite) (hB_fin : B.Finite)
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, ∀ z : M, x - y = (N : ℤ) • (z : A) → (z : A) ∈ B) :
    S.ncard ≤ N ^ r * B.ncard := by
  classical
  let modMap : A → (Fin r → ZMod N) := fun x i ↦
    if hx : x ∈ M then ((b.repr ⟨x, hx⟩ i : ℤ) : ZMod N) else 0
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hcard_target : Fintype.card (Fin r → ZMod N) = N ^ r := by simp [ZMod.card]
  have hfiber : ∀ c : Fin r → ZMod N, (S ∩ modMap ⁻¹' {c}).ncard ≤ B.ncard := by
    intro c
    by_cases hne : (S ∩ modMap ⁻¹' {c}).Nonempty
    · obtain ⟨x₀, hx₀S, hx₀c⟩ := hne
      have hx₀M : x₀ ∈ M := hS_sub hx₀S
      have hex : ∀ y ∈ S ∩ modMap ⁻¹' {c}, ∃ z : M, y - x₀ = (N : ℤ) • (z : A) := by
        intro y ⟨hyS, hyc⟩
        have hyM : y ∈ M := hS_sub hyS
        have hdvd : ∀ i : Fin r, (N : ℤ) ∣ (b.repr ⟨y, hyM⟩ i - b.repr ⟨x₀, hx₀M⟩ i) := by
          intro i
          have hyeq : modMap y i = c i := congrFun hyc i
          have hx₀eq : modMap x₀ i = c i := congrFun hx₀c i
          simp only [modMap, hyM, hx₀M, ↓reduceDIte] at hyeq hx₀eq
          have hsub0 : ((b.repr ⟨y, hyM⟩ i - b.repr ⟨x₀, hx₀M⟩ i : ℤ) : ZMod N) = 0 := by
            push_cast; rw [hyeq, hx₀eq, sub_self]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hsub0
        let q : Fin r → ℤ := fun i ↦ (b.repr ⟨y, hyM⟩ i - b.repr ⟨x₀, hx₀M⟩ i) / (N : ℤ)
        let z : M := b.repr.symm (Finsupp.equivFunOnFinite.symm q)
        refine ⟨z, ?_⟩
        have hzM : (⟨y, hyM⟩ : M) - ⟨x₀, hx₀M⟩ = (N : ℤ) • z := by
          apply b.repr.injective
          ext i
          simp only [map_sub, map_zsmul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, z, LinearEquiv.apply_symm_apply, q]
          simpa using (Int.mul_ediv_cancel' (hdvd i)).symm
        simpa using congrArg Subtype.val hzM
      let chooseZ : {y // y ∈ S ∩ modMap ⁻¹' {c}} → M := fun y ↦ Classical.choose (hex y.1 y.2)
      let φ : {y // y ∈ S ∩ modMap ⁻¹' {c}} → A := fun y ↦ (chooseZ y : A)
      have hφ_mem : ∀ y, φ y ∈ B := fun y ↦
        hdiff y.1 y.2.1 x₀ hx₀S (chooseZ y) (Classical.choose_spec (hex y.1 y.2))
      have hφ_inj : Function.Injective φ := by
        intro y₁ y₂ heq
        apply Subtype.ext
        have h1 := Classical.choose_spec (hex y₁.1 y₁.2)
        have h2 := Classical.choose_spec (hex y₂.1 y₂.2)
        have hsub : y₁.1 - x₀ = y₂.1 - x₀ := by
          rw [h1, h2]
          exact congrArg ((N : ℤ) • ·) heq
        exact sub_left_inj.mp hsub
      have : Finite {y // y ∈ S ∩ modMap ⁻¹' {c}} :=
        (hS_fin.subset Set.inter_subset_left).to_subtype
      have : Finite B := hB_fin.to_subtype
      let ψ : {y // y ∈ S ∩ modMap ⁻¹' {c}} → B := fun y ↦ ⟨φ y, hφ_mem y⟩
      have hψ_inj : Function.Injective ψ := by
        intro y₁ y₂ h
        have hval : φ y₁ = φ y₂ := congrArg (fun x : B ↦ (x : A)) h
        exact hφ_inj hval
      have hcard_le : Nat.card {y // y ∈ S ∩ modMap ⁻¹' {c}} ≤ Nat.card B :=
        Nat.card_le_card_of_injective ψ hψ_inj
      rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard_le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le _
  have hS_toFinset : S.ncard ≤ ∑ c : Fin r → ZMod N, (S ∩ modMap ⁻¹' {c}).ncard := by
    let F : Finset A := hS_fin.toFinset
    rw [Set.ncard_eq_toFinset_card S hS_fin]
    have hsum_eq : F.card = ∑ c : Fin r → ZMod N, (F.filter (fun x ↦ modMap x = c)).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (s := F) (t := Finset.univ) (f := modMap)
        (fun _ _ ↦ Finset.mem_univ _))
    rw [hsum_eq]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [Set.ncard_eq_toFinset_card _ (hS_fin.subset Set.inter_subset_left)]
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, F] at hx ⊢
    exact ⟨hx.1, hx.2⟩
  calc
    S.ncard ≤ ∑ c : Fin r → ZMod N, (S ∩ modMap ⁻¹' {c}).ncard := hS_toFinset
    _ ≤ ∑ _c : Fin r → ZMod N, B.ncard := Finset.sum_le_sum fun c _ ↦ hfiber c
    _ = Fintype.card (Fin r → ZMod N) * B.ncard := by simp
    _ = N ^ r * B.ncard := by rw [hcard_target]

/-- Lattice-scaling inequality for sup-norm balls: for any integer $N \ge 1$ with $2 r \le N$,
$\#\{s \in R_m : \|s\|_m \le r\} \le N^{r_m} \#\widehat{H}^0(R, m)$. -/
theorem ncard_scaledSmallSections_le (R : AdelicGradedSectionRing A) (m : ℕ)
    {r : ℝ} {N : ℕ} (hN : 0 < N) (h2r : 2 * r ≤ (N : ℝ)) :
    (R.scaledSmallSections m r).ncard ≤ N ^ (R.rank m) * (R.smallSections m).ncard := by
  refine ncard_le_pow_mul_ncard_of_coset_diff (R.basis m) hN
    (fun _ hs ↦ hs.1) (R.finite_scaledSmallSections m r) (R.finite_smallSections m) ?_
  intro x hx y hy z hz
  refine ⟨z.2, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : (N : ℝ) * R.supNorm m (z : A) = R.supNorm m (x - y) := by
    have hsmul := R.supNorm_zsmul m (N : ℤ) z.2
    rw [← hz] at hsmul
    simpa [abs_of_pos hNpos] using hsmul.symm
  have h2 : R.supNorm m (x - y) ≤ 2 * r := by
    linarith [R.supNorm_sub_le m hx.1 hy.1, hx.2, hy.2]
  exact le_of_mul_le_mul_left (by linarith : (N : ℝ) * R.supNorm m (z : A) ≤ (N : ℝ) * 1) hNpos

/-- Logarithmic lattice-scaling inequality for sup-norm balls of radius $r \ge 1$. -/
theorem log_ncard_scaledSmallSections_le (R : AdelicGradedSectionRing A) (m : ℕ)
    {r : ℝ} (hr : 1 ≤ r) :
    Real.log ((R.scaledSmallSections m r).ncard : ℝ) ≤
      R.smallSectionLogCount m + (R.rank m : ℝ) * Real.log (Nat.ceil (2 * r) : ℝ) := by
  set N : ℕ := Nat.ceil (2 * r)
  have hN_ge : (2 : ℝ) * r ≤ (N : ℝ) := Nat.le_ceil (2 * r)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_real_pos
  have hcard := R.ncard_scaledSmallSections_le m hN_pos hN_ge
  have hS_pos : (0 : ℝ) < ((R.scaledSmallSections m r).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (R.finite_scaledSmallSections m r)).mpr
      ⟨0, R.zero_mem_scaledSmallSections m (by linarith)⟩
  have h1_pos : (0 : ℝ) < ((R.smallSections m).ncard : ℝ) := by
    exact_mod_cast R.one_le_ncard_smallSections m
  calc
    Real.log ((R.scaledSmallSections m r).ncard : ℝ)
        ≤ Real.log ((N : ℝ) ^ R.rank m * ((R.smallSections m).ncard : ℝ)) :=
      Real.log_le_log hS_pos (by exact_mod_cast hcard)
    _ = Real.log ((N : ℝ) ^ R.rank m) + Real.log ((R.smallSections m).ncard : ℝ) :=
      Real.log_mul (ne_of_gt (pow_pos hN_real_pos _)) (ne_of_gt h1_pos)
    _ = R.smallSectionLogCount m + (R.rank m : ℝ) * Real.log (N : ℝ) := by
      rw [Real.log_pow, smallSectionLogCount_def, add_comm]

/-- Lattice-scaling inequality for Hermitian norm balls. -/
theorem ncard_scaledHermitianSmallSections_le (R : AdelicGradedSectionRing A) (m : ℕ)
    {r : ℝ} {N : ℕ} (hN : 0 < N) (h2r : 2 * r ≤ (N : ℝ)) :
    (R.scaledHermitianSmallSections m r).ncard ≤
      N ^ (R.rank m) * (R.hermitianSmallSections m).ncard := by
  refine ncard_le_pow_mul_ncard_of_coset_diff (R.basis m) hN
    (fun _ ⟨hs, _⟩ ↦ hs) (R.finite_scaledHermitianSmallSections m r)
    (R.finite_hermitianSmallSections m) ?_
  intro x ⟨hxM, hx⟩ y ⟨hyM, hy⟩ z hz
  refine ⟨z.2, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsubM : (⟨x, hxM⟩ : R.sections m) - ⟨y, hyM⟩ = (N : ℤ) • z := Subtype.ext hz
  have h1 : (N : ℝ) * R.hermitianNorm m z = R.hermitianNorm m (⟨x, hxM⟩ - ⟨y, hyM⟩) := by
    rw [hsubM, hermitianNorm_def, hermitianNorm_def,
      hermitianNormOfGram_zsmul (R.basis m) (R.gram m)]
    simp [abs_of_pos hNpos]
  have h2 : R.hermitianNorm m (⟨x, hxM⟩ - ⟨y, hyM⟩) ≤ 2 * r := by
    have htri := hermitianNormOfGram_add_le (R.basis m) (R.gram_posDef m)
      ⟨x, hxM⟩ (-⟨y, hyM⟩)
    rw [hermitianNormOfGram_neg (R.basis m) (R.gram m)] at htri
    rw [hermitianNorm_def] at hx hy ⊢
    rw [sub_eq_add_neg]
    linarith
  exact le_of_mul_le_mul_left (by linarith : (N : ℝ) * R.hermitianNorm m z ≤ (N : ℝ) * 1) hNpos

/-- Quantitative John/Gromov distortion comparison between sup-norm and Hermitian log-counts:
$|\widehat{h}^0(R, m) - \widehat{h}^0_{\mathrm{herm}}(R, m)| \le r_m \log \lceil 2 c_m \rceil$. -/
theorem abs_smallSectionLogCount_sub_hermitian_le (R : AdelicGradedSectionRing A) (m : ℕ) :
    |R.smallSectionLogCount m - R.hermitianSmallSectionLogCount m| ≤
      (R.rank m : ℝ) * Real.log (Nat.ceil (2 * R.distortion m) : ℝ) := by
  set c : ℝ := R.distortion m
  have hc1 : 1 ≤ c := R.one_le_distortion m
  set N : ℕ := Nat.ceil (2 * c)
  have hN_ge : 2 * c ≤ (N : ℝ) := Nat.le_ceil (2 * c)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_real_pos
  have hS_pos : (0 : ℝ) < ((R.smallSections m).ncard : ℝ) := by
    exact_mod_cast R.one_le_ncard_smallSections m
  have hH_pos : (0 : ℝ) < ((R.hermitianSmallSections m).ncard : ℝ) := by
    exact_mod_cast R.one_le_ncard_hermitianSmallSections m
  have h_le1 : R.smallSectionLogCount m - R.hermitianSmallSectionLogCount m ≤
      (R.rank m : ℝ) * Real.log (N : ℝ) := by
    have hcard : (R.smallSections m).ncard ≤ N ^ R.rank m * (R.hermitianSmallSections m).ncard :=
      le_trans (Set.ncard_le_ncard (R.smallSections_subset_scaledHermitian m)
          (R.finite_scaledHermitianSmallSections m c))
        (R.ncard_scaledHermitianSmallSections_le m hN_pos hN_ge)
    have hlog : R.smallSectionLogCount m ≤
        (R.rank m : ℝ) * Real.log (N : ℝ) + R.hermitianSmallSectionLogCount m := by
      rw [smallSectionLogCount_def, hermitianSmallSectionLogCount_def, ← Real.log_pow,
        ← Real.log_mul (ne_of_gt (pow_pos hN_real_pos _)) (ne_of_gt hH_pos)]
      exact Real.log_le_log hS_pos (by exact_mod_cast hcard)
    linarith
  have h_le2 : R.hermitianSmallSectionLogCount m - R.smallSectionLogCount m ≤
      (R.rank m : ℝ) * Real.log (N : ℝ) := by
    have hcard : (R.hermitianSmallSections m).ncard ≤ N ^ R.rank m * (R.smallSections m).ncard :=
      le_trans (Set.ncard_le_ncard (R.hermitianSmallSections_subset_scaledSmall m)
          (R.finite_scaledSmallSections m c))
        (R.ncard_scaledSmallSections_le m hN_pos hN_ge)
    have hlog : R.hermitianSmallSectionLogCount m ≤
        (R.rank m : ℝ) * Real.log (N : ℝ) + R.smallSectionLogCount m := by
      rw [hermitianSmallSectionLogCount_def, smallSectionLogCount_def, ← Real.log_pow,
        ← Real.log_mul (ne_of_gt (pow_pos hN_real_pos _)) (ne_of_gt hS_pos)]
      exact Real.log_le_log hH_pos (by exact_mod_cast hcard)
    linarith
  exact abs_le.mpr ⟨by linarith, h_le1⟩

/-! ### Minkowski / van der Corput Lattice-Point Lower Bound -/

private lemma van_der_corput_int_cube_lower_bound {r : ℕ} {S : Set (Fin r → ℝ)}
    (hS_meas : MeasurableSet S) (hS_symm : ∀ x ∈ S, -x ∈ S) (hS_conv : Convex ℝ S)
    (hZ_fin : {z : Fin r → ℤ | (fun i ↦ (z i : ℝ)) ∈ S}.Finite) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(r : ℤ))) * volume S ≤
      ({z : Fin r → ℤ | (fun i ↦ (z i : ℝ)) ∈ S}.ncard : ℝ≥0∞) := by
  classical
  let halfS : Set (Fin r → ℝ) := (1 / 2 : ℝ) • S
  let Q : Set (Fin r → ℝ) := Set.pi Set.univ (fun _ : Fin r ↦ Set.Ico (0 : ℝ) 1)
  have hvol_halfS : volume halfS = ENNReal.ofReal ((2 : ℝ) ^ (-(r : ℤ))) * volume S := by
    have hsmul : volume ((1 / 2 : ℝ) • S) = ENNReal.ofReal |(1 / 2 : ℝ) ^ r| * volume S := by
      have h := Measure.addHaar_smul volume (1 / 2 : ℝ) S
      rwa [Module.finrank_fin_fun] at h
    have hpow : ENNReal.ofReal |(1 / 2 : ℝ) ^ r| = ENNReal.ofReal ((2 : ℝ) ^ (-(r : ℤ))) := by
      congr 1
      rw [abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ r), _root_.zpow_neg, zpow_natCast,
        one_div, inv_pow]
    rw [← hpow]; exact hsmul
  rw [← hvol_halfS]
  let T : (Fin r → ℤ) → Set (Fin r → ℝ) :=
    fun z ↦ (-(fun i ↦ (z i : ℝ))) +ᵥ (halfS ∩ ((fun i ↦ (z i : ℝ)) +ᵥ Q))
  have hhalfS_meas : MeasurableSet halfS := by
    have h1 : halfS = ((2 : ℝ) • ·) ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa [smul_smul] using hy
      · intro hx; exact ⟨(2 : ℝ) • x, hx, by simp [smul_smul]⟩
    rw [h1]; exact hS_meas.preimage (continuous_const_smul (2 : ℝ)).measurable
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hcover : ∀ x : Fin r → ℝ, ∃! z : Fin r → ℤ, x ∈ (fun i ↦ (z i : ℝ)) +ᵥ Q := by
    intro x
    refine ⟨fun i ↦ ⌊x i⌋, ?_, ?_⟩
    · refine ⟨fun i ↦ x i - (⌊x i⌋ : ℝ), fun i _ ↦
        ⟨sub_nonneg.mpr (Int.floor_le (x i)), by linarith [Int.lt_floor_add_one (x i)]⟩, ?_⟩
      ext i; simp
    · rintro z ⟨y, hy, rfl⟩
      ext i
      exact (Int.floor_eq_iff.mpr
        ⟨by simp [(hy i (Set.mem_univ i)).1], by simp [(hy i (Set.mem_univ i)).2]⟩).symm
  have hpart : halfS = ⋃ z : Fin r → ℤ, halfS ∩ ((fun i ↦ (z i : ℝ)) +ᵥ Q) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx ↦ let ⟨z, hz, _⟩ := hcover x; ⟨z, hx, hz⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun z : Fin r → ℤ ↦
      halfS ∩ ((fun i ↦ (z i : ℝ)) +ᵥ Q)) := by
    intro z₁ z₂ hne
    rw [Function.onFun, Set.disjoint_left]
    exact fun x hx₁ hx₂ ↦ hne ((hcover x).unique hx₁.2 hx₂.2)
  have hmeas_piece : ∀ z : Fin r → ℤ, MeasurableSet (halfS ∩ ((fun i ↦ (z i : ℝ)) +ᵥ Q)) :=
    fun z ↦ hhalfS_meas.inter (hQ_meas.const_vadd _)
  have hsum_vol : volume halfS = ∑' z : Fin r → ℤ, volume (T z) := by
    rw [hpart, measure_iUnion hdisj hmeas_piece]
    exact tsum_congr fun z ↦ (measure_vadd volume (-(fun i ↦ (z i : ℝ))) _).symm
  have hT_sub : ∀ z : Fin r → ℤ, T z ⊆ Q := by
    rintro z _ ⟨x, ⟨_, y, hy, rfl⟩, rfl⟩
    simpa [vadd_eq_add] using hy
  have hT_meas : ∀ z : Fin r → ℤ, MeasurableSet (T z) := fun z ↦ (hmeas_piece z).const_vadd _
  let count : (Fin r → ℝ) → ℝ≥0∞ := fun x ↦ ∑' z : Fin r → ℤ, (T z).indicator 1 x
  have hint_count : ∫⁻ x in Q, count x ∂volume = volume halfS := by
    rw [hsum_vol]
    calc
      ∫⁻ x in Q, ∑' z : Fin r → ℤ, (T z).indicator 1 x ∂volume
          = ∑' z : Fin r → ℤ, ∫⁻ x in Q, (T z).indicator 1 x ∂volume :=
        lintegral_tsum fun z ↦ (measurable_one.indicator (hT_meas z)).aemeasurable
      _ = ∑' z : Fin r → ℤ, volume (T z) := by
        refine tsum_congr fun z ↦ ?_
        rw [lintegral_indicator (hT_meas z)]
        simp [Measure.restrict_apply (hT_meas z), Set.inter_eq_left.mpr (hT_sub z)]
  have hvolQ : volume Q = 1 := by
    simp [Q, volume_pi, Measure.pi_pi, Real.volume_Ico]
  have hbound : ∀ x ∈ Q, count x ≤ ({z : Fin r → ℤ | (fun i ↦ (z i : ℝ)) ∈ S}.ncard : ℝ≥0∞) := by
    intro x _
    let Aset : Set (Fin r → ℤ) := {z : Fin r → ℤ | x ∈ T z}
    have hcount_eq : count x = ∑' z : Fin r → ℤ, if z ∈ Aset then (1 : ℝ≥0∞) else 0 := by
      simp [count, Aset, Set.indicator]
    rw [hcount_eq]
    by_cases hAne : Aset.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hAne
      have hA_sub : Aset ⊆ (fun z ↦ z - z₀) ⁻¹' {w : Fin r → ℤ | (fun i ↦ (w i : ℝ)) ∈ S} := by
        intro z hz
        obtain ⟨u, ⟨⟨u', hu'S, rfl⟩, _⟩, hu_eq⟩ := hz
        obtain ⟨v, ⟨⟨v', hv'S, rfl⟩, _⟩, hv_eq⟩ := hz₀
        have hdiff_eq : (fun i ↦ ((z - z₀) i : ℝ)) = (1 / 2 : ℝ) • u' + (1 / 2 : ℝ) • (-v') := by
          ext i
          have h1 := congrFun hu_eq i
          have h2 := congrFun hv_eq i
          simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
            Pi.sub_apply, Int.cast_sub] at h1 h2 ⊢
          linarith
        change (fun i ↦ ((z - z₀) i : ℝ)) ∈ S
        rw [hdiff_eq]
        exact hS_conv hu'S (hS_symm v' hv'S) (by positivity) (by positivity) (by norm_num)
      have hinj : Function.Injective (fun z : Fin r → ℤ ↦ z - z₀) := sub_left_injective
      have hA_fin : Aset.Finite := (hZ_fin.preimage hinj.injOn).subset hA_sub
      have hnc : Aset.ncard ≤ {w : Fin r → ℤ | (fun i ↦ (w i : ℝ)) ∈ S}.ncard := by
        rw [← Set.ncard_image_of_injective Aset hinj]
        exact Set.ncard_le_ncard (Set.image_subset_iff.mpr hA_sub) hZ_fin
      have htsum_eq : (∑' z : Fin r → ℤ, if z ∈ Aset then (1 : ℝ≥0∞) else 0) =
          (Aset.ncard : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := hA_fin.toFinset), Set.ncard_eq_toFinset_card Aset hA_fin,
          Finset.sum_congr rfl (fun z hz ↦ ite_eq_left (hA_fin.mem_toFinset.mp hz))]
        · simp
        · intro z hz; simp [hA_fin.mem_toFinset.not.mp hz]
      rw [htsum_eq]; exact_mod_cast hnc
    · simp [Set.not_nonempty_iff_eq_empty.mp hAne]
  calc
    volume halfS = ∫⁻ x in Q, count x ∂volume := hint_count.symm
    _ ≤ ∫⁻ _x in Q, ({z : Fin r → ℤ | (fun i ↦ (z i : ℝ)) ∈ S}.ncard : ℝ≥0∞) ∂volume :=
      setLIntegral_mono' hQ_meas hbound
    _ = ({z : Fin r → ℤ | (fun i ↦ (z i : ℝ)) ∈ S}.ncard : ℝ≥0∞) * volume Q :=
      setLIntegral_const Q _
    _ = ({z : Fin r → ℤ | (fun i ↦ (z i : ℝ)) ∈ S}.ncard : ℝ≥0∞) := by rw [hvolQ, mul_one]

/-- Minkowski / van der Corput lattice-point lower bound for any positive-definite real Gram matrix
`G` of size $r \ge 1$:
$-\frac{1}{2} \log \det G -
  \frac{r}{2} \log r \le \log \#\{z \in \mathbb{Z}^r : z^T G z \le 1\}$. -/
theorem minkowski_int_quadForm_lower_bound {r : ℕ} (hr : 1 ≤ r)
    {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) :
    -(1 / 2 : ℝ) * Real.log G.det - ((r : ℝ) / 2) * Real.log (r : ℝ) ≤
      Real.log ({z : Fin r → ℤ |
        star (fun i ↦ (z i : ℝ)) ⬝ᵥ G.mulVec (fun i ↦ (z i : ℝ)) ≤ 1}.ncard : ℝ) := by
  have hH : G.IsHermitian := hG.isHermitian
  let U : Matrix (Fin r) (Fin r) ℝ := hH.eigenvectorUnitary
  have hU_star_mul : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  let Dinv : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹)
  let T : Matrix (Fin r) (Fin r) ℝ := U * Dinv
  let E : Set (Fin r → ℝ) := {v : Fin r → ℝ | star v ⬝ᵥ G.mulVec v ≤ 1}
  have hE_meas : MeasurableSet E := by
    have hcont : Continuous (fun v : Fin r → ℝ ↦ star v ⬝ᵥ G.mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
      fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  have hE_symm : ∀ x ∈ E, -x ∈ E := by
    intro x hx
    have hx' : star x ⬝ᵥ G.mulVec x ≤ 1 := hx
    change star (-x) ⬝ᵥ G.mulVec (-x) ≤ 1
    simpa [Matrix.mulVec_neg] using hx'
  have hE_conv : Convex ℝ E := by
    intro x hx y hy a b ha hb hab
    change star (a • x + b • y) ⬝ᵥ G.mulVec (a • x + b • y) ≤ 1
    have hsymm : y ⬝ᵥ G.mulVec x = x ⬝ᵥ G.mulVec y :=
      real_hermitian_dotProduct_mulVec_comm hH x y
    have hcs_diff : 0 ≤ (x - y) ⬝ᵥ G.mulVec (x - y) := by
      simpa [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg (x - y)
    have hcs_exp : (x - y) ⬝ᵥ G.mulVec (x - y) =
        x ⬝ᵥ G.mulVec x - 2 * (x ⬝ᵥ G.mulVec y) + y ⬝ᵥ G.mulVec y := by
      simp only [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, add_dotProduct,
        dotProduct_add, neg_dotProduct, dotProduct_neg, hsymm]
      ring
    have : 2 * (x ⬝ᵥ G.mulVec y) ≤ x ⬝ᵥ G.mulVec x + y ⬝ᵥ G.mulVec y := by linarith
    have hexp : (a • x + b • y) ⬝ᵥ G.mulVec (a • x + b • y) =
        a ^ 2 * (x ⬝ᵥ G.mulVec x) + 2 * a * b * (x ⬝ᵥ G.mulVec y) +
          b ^ 2 * (y ⬝ᵥ G.mulVec y) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm]
      ring
    have hxx : x ⬝ᵥ G.mulVec x ≤ 1 := by simpa [E, star_trivial] using hx
    have hyy : y ⬝ᵥ G.mulVec y ≤ 1 := by simpa [E, star_trivial] using hy
    have h1 : 2 * a * b * (x ⬝ᵥ G.mulVec y) ≤ a * b * (x ⬝ᵥ G.mulVec x + y ⬝ᵥ G.mulVec y) := by
      nlinarith [mul_nonneg ha hb]
    have h2 : a ^ 2 * (x ⬝ᵥ G.mulVec x) + a * b * (x ⬝ᵥ G.mulVec x + y ⬝ᵥ G.mulVec y) +
        b ^ 2 * (y ⬝ᵥ G.mulVec y) =
        a * (a + b) * (x ⬝ᵥ G.mulVec x) + b * (a + b) * (y ⬝ᵥ G.mulVec y) := by ring
    simp only [star_trivial]
    rw [hexp]
    rw [hab] at h2
    nlinarith
  have hZ_fin : {z : Fin r → ℤ | (fun i ↦ (z i : ℝ)) ∈ E}.Finite := finite_int_quadForm_le hG 1
  have hvdc := van_der_corput_int_cube_lower_bound hE_meas hE_symm hE_conv hZ_fin
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let C : Set (Fin r → ℝ) :=
    Set.pi Set.univ (fun _ : Fin r ↦ Set.Icc (-(Real.sqrt (r : ℝ))⁻¹) (Real.sqrt (r : ℝ))⁻¹)
  have hTC_sub : T.mulVec '' C ⊆ E := by
    rintro _ ⟨u, hu, rfl⟩
    change star (T.mulVec u) ⬝ᵥ G.mulVec (T.mulVec u) ≤ 1
    have hspec : G = U * Matrix.diagonal hH.eigenvalues * star U := real_spectral_eq hH
    have hTGT : star T * G * T = 1 := by
      have hstarD : star Dinv = Dinv := by
        ext i j
        simp only [Dinv, Matrix.star_apply, star_trivial, Matrix.diagonal_apply]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      have hstarT : star T = Dinv * star U := by rw [star_mul, hstarD]
      rw [hstarT, hspec]
      have h1 : Dinv * star U * (U * Matrix.diagonal hH.eigenvalues * star U) * (U * Dinv) =
          Dinv * (star U * U) * Matrix.diagonal hH.eigenvalues * (star U * U) * Dinv := by
        simp [Matrix.mul_assoc]
      rw [h1, hU_star_mul, Matrix.mul_one, Matrix.mul_one,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have heig : 0 < hH.eigenvalues i := hG.eigenvalues_pos i
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        calc
          (Real.sqrt (hH.eigenvalues i))⁻¹ * hH.eigenvalues i * (Real.sqrt (hH.eigenvalues i))⁻¹
              = hH.eigenvalues i /
                  (Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i)) := by ring
          _ = hH.eigenvalues i / hH.eigenvalues i := by rw [Real.mul_self_sqrt (le_of_lt heig)]
          _ = 1 := div_self (ne_of_gt heig)
      · simp [hij]
    have hquad_eq : star (T.mulVec u) ⬝ᵥ G.mulVec (T.mulVec u) = ∑ i : Fin r, (u i) ^ 2 := by
      have hTu : T.mulVec u = u ᵥ* star T := by
        ext j
        simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.star_apply, star_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have h1 : (T.mulVec u) ⬝ᵥ G.mulVec (T.mulVec u) = u ⬝ᵥ (star T * G * T).mulVec u := by
        calc
          (T.mulVec u) ⬝ᵥ G.mulVec (T.mulVec u)
              = (u ᵥ* star T) ⬝ᵥ G.mulVec (T.mulVec u) := by rw [hTu]
          _ = u ⬝ᵥ (star T).mulVec (G.mulVec (T.mulVec u)) := (dotProduct_mulVec u (star T) _).symm
          _ = u ⬝ᵥ (star T * G * T).mulVec u := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [star_trivial, h1, hTGT, Matrix.one_mulVec]
      simp [dotProduct, sq]
    rw [hquad_eq]
    calc
      ∑ i : Fin r, (u i) ^ 2 ≤ ∑ _i : Fin r, ((r : ℝ))⁻¹ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have habs : |u i| ≤ (Real.sqrt (r : ℝ))⁻¹ := abs_le.mpr (hu i (Set.mem_univ i))
        have hsq : (u i) ^ 2 ≤ ((Real.sqrt (r : ℝ))⁻¹) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa [inv_pow, Real.sq_sqrt (le_of_lt hr_pos)] using hsq
      _ = (r : ℝ) * ((r : ℝ))⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hr_pos)
  have hdetU_abs : |U.det| = 1 := by
    have hsq : U.det ^ 2 = 1 := by
      have h1 := congrArg Matrix.det hU_star_mul
      rw [Matrix.det_mul, Matrix.det_one] at h1
      have hstarU : (star U).det = U.det := by
        change Uᴴ.det = U.det
        rw [Matrix.det_conjTranspose, star_trivial]
      rw [hstarU] at h1
      simpa [sq] using h1
    exact (sq_eq_one_iff.mp hsq).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  have hdetT_abs : |T.det| = (Real.sqrt G.det)⁻¹ := by
    have hdetD : Dinv.det = (Real.sqrt G.det)⁻¹ := by
      rw [Matrix.det_diagonal, hH.det_eq_prod_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [Finset.prod_inv_distrib,
        real_sqrt_prod Finset.univ hH.eigenvalues (fun i _ ↦ le_of_lt (hG.eigenvalues_pos i))]
    have hdetD_pos : 0 < Dinv.det := by
      rw [hdetD]; exact inv_pos.mpr (Real.sqrt_pos.mpr hG.det_pos)
    rw [Matrix.det_mul, abs_mul, hdetU_abs, one_mul, abs_of_pos hdetD_pos, hdetD]
  have hvolC : volume C = ENNReal.ofReal ((2 / Real.sqrt (r : ℝ)) ^ r) := by
    rw [volume_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.volume_Icc, sub_neg_eq_add, ← ENNReal.ofReal_pow (by positivity)]
    congr 2; ring
  have hvolTC : volume (T.mulVec '' C) =
      ENNReal.ofReal ((Real.sqrt G.det)⁻¹ * (2 / Real.sqrt (r : ℝ)) ^ r) := by
    have hlin : T.mulVec '' C = (Matrix.toLin' T) '' C := rfl
    rw [hlin, Measure.addHaar_image_linearMap, LinearMap.det_toLin', hdetT_abs, hvolC,
      ← ENNReal.ofReal_mul (by positivity)]
  have hvolE_ge : ENNReal.ofReal ((Real.sqrt G.det)⁻¹ * (2 / Real.sqrt (r : ℝ)) ^ r) ≤ volume E :=
    hvolTC ▸ measure_mono hTC_sub
  have hcomb :
      ENNReal.ofReal ((Real.sqrt G.det)⁻¹ * ((r : ℝ) ^ (-(r : ℝ) / 2))) ≤
        ({z : Fin r → ℤ | (fun i ↦ (z i : ℝ)) ∈ E}.ncard : ℝ≥0∞) := by
    have hval :
        (2 : ℝ) ^ (-(r : ℤ)) * ((Real.sqrt G.det)⁻¹ * (2 / Real.sqrt (r : ℝ)) ^ r) =
          (Real.sqrt G.det)⁻¹ * ((r : ℝ) ^ (-(r : ℝ) / 2)) := by
      have h2r : (2 : ℝ) ^ (-(r : ℤ)) * (2 / Real.sqrt (r : ℝ)) ^ r =
          (Real.sqrt (r : ℝ))⁻¹ ^ r := by
        rw [_root_.zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv, ← mul_assoc,
          inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ r ≠ 0), one_mul, inv_pow]
      have hsqrt_pow : (Real.sqrt (r : ℝ))⁻¹ ^ r = (r : ℝ) ^ (-(r : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hr_pos),
          ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos)]
        congr 1; ring
      calc
        (2 : ℝ) ^ (-(r : ℤ)) * ((Real.sqrt G.det)⁻¹ * (2 / Real.sqrt (r : ℝ)) ^ r)
            = (Real.sqrt G.det)⁻¹ * ((2 : ℝ) ^ (-(r : ℤ)) * (2 / Real.sqrt (r : ℝ)) ^ r) := by ring
        _ = (Real.sqrt G.det)⁻¹ * (Real.sqrt (r : ℝ))⁻¹ ^ r := by rw [h2r]
        _ = (Real.sqrt G.det)⁻¹ * (r : ℝ) ^ (-(r : ℝ) / 2) := by rw [hsqrt_pow]
    calc
      ENNReal.ofReal ((Real.sqrt G.det)⁻¹ * ((r : ℝ) ^ (-(r : ℝ) / 2)))
          = ENNReal.ofReal ((2 : ℝ) ^ (-(r : ℤ))) *
              ENNReal.ofReal ((Real.sqrt G.det)⁻¹ * (2 / Real.sqrt (r : ℝ)) ^ r) := by
            rw [← ENNReal.ofReal_mul (by positivity), hval]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(r : ℤ))) * volume E :=
            mul_le_mul_of_nonneg_left hvolE_ge zero_le
      _ ≤ ({z : Fin r → ℤ | (fun i ↦ (z i : ℝ)) ∈ E}.ncard : ℝ≥0∞) := hvdc
  have hreal_le :
      (Real.sqrt G.det)⁻¹ * ((r : ℝ) ^ (-(r : ℝ) / 2)) ≤
        ({z : Fin r → ℤ | (fun i ↦ (z i : ℝ)) ∈ E}.ncard : ℝ) := by
    have h1 := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hcomb
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast] at h1
  have hpos_lhs : 0 < (Real.sqrt G.det)⁻¹ * ((r : ℝ) ^ (-(r : ℝ) / 2)) :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hG.det_pos)) (Real.rpow_pos_of_pos hr_pos _)
  have hlog := Real.log_le_log hpos_lhs hreal_le
  have hlog_lhs :
      Real.log ((Real.sqrt G.det)⁻¹ * ((r : ℝ) ^ (-(r : ℝ) / 2))) =
        -(1 / 2 : ℝ) * Real.log G.det - ((r : ℝ) / 2) * Real.log (r : ℝ) := by
    rw [Real.log_mul (ne_of_gt (inv_pos.mpr (Real.sqrt_pos.mpr hG.det_pos)))
          (ne_of_gt (Real.rpow_pos_of_pos hr_pos _)),
      Real.log_inv, Real.log_sqrt (le_of_lt hG.det_pos), Real.log_rpow hr_pos]
    ring
  rw [hlog_lhs] at hlog
  exact hlog

/-- Minkowski / van der Corput lower bound for the Hermitian log-count of an
`AdelicGradedSectionRing` in any degree $m$ of positive rank $r_m \ge 1$. -/
theorem arakelovEulerChar_sub_le_hermitianSmallSectionLogCount (R : AdelicGradedSectionRing A)
    {m : ℕ} (hr : 1 ≤ R.rank m) :
    R.arakelovEulerChar m - ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) ≤
      R.hermitianSmallSectionLogCount m := by
  have hbound := minkowski_int_quadForm_lower_bound hr (R.gram_posDef m)
  have hcard_eq :
      ({z : Fin (R.rank m) → ℤ |
          star (fun i ↦ (z i : ℝ)) ⬝ᵥ (R.gram m).mulVec (fun i ↦ (z i : ℝ)) ≤ 1}.ncard) =
        (R.hermitianSmallSections m).ncard := by
    let φ : (Fin (R.rank m) → ℤ) → A :=
      fun z ↦ ((R.basis m).repr.symm (Finsupp.equivFunOnFinite.symm z) : A)
    have hφ_inj : Function.Injective φ := fun z₁ z₂ h ↦
      Finsupp.equivFunOnFinite.symm.injective ((R.basis m).repr.symm.injective (Subtype.ext h))
    have himg :
        φ '' {z : Fin (R.rank m) → ℤ |
            star (fun i ↦ (z i : ℝ)) ⬝ᵥ (R.gram m).mulVec (fun i ↦ (z i : ℝ)) ≤ 1} =
          R.hermitianSmallSections m := by
      ext s
      constructor
      · rintro ⟨z, hz, rfl⟩
        let sM : R.sections m := (R.basis m).repr.symm (Finsupp.equivFunOnFinite.symm z)
        refine ⟨sM.2, ?_⟩
        have hcoord : basisCoordReal (R.basis m) sM = fun i ↦ (z i : ℝ) := by
          ext i; simp [sM, basisCoordReal_apply]
        rw [hermitianNorm_def, hermitianNormOfGram_def, hcoord]
        exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hz⟩
      · rintro ⟨hs, hnorm⟩
        refine ⟨fun i ↦ (R.basis m).repr ⟨s, hs⟩ i, ?_, ?_⟩
        · have hsq : R.hermitianNorm m ⟨s, hs⟩ ^ 2 ≤ 1 := by
            nlinarith [R.hermitianNorm_nonneg m ⟨s, hs⟩, hnorm]
          simpa [hermitianNorm_def, hermitianNormOfGram_sq (R.basis m) (R.gram_posDef m),
            basisCoordReal_def] using hsq
        · simp only [φ]
          have heq : Finsupp.equivFunOnFinite.symm (fun i ↦ (R.basis m).repr ⟨s, hs⟩ i) =
              (R.basis m).repr ⟨s, hs⟩ := by ext i; simp
          rw [heq, LinearEquiv.symm_apply_apply]
    rw [← himg, Set.ncard_image_of_injective _ hφ_inj]
  rw [arakelovEulerChar_def, hermitianSmallSectionLogCount_def, ← hcard_eq]
  exact hbound

/-- Minkowski lower bound comparing $\widehat{\chi}(R, m)$ and $\widehat{h}^0(R, m)$ up to
explicit rank and John/Gromov distortion errors. -/
theorem arakelovEulerChar_sub_le_smallSectionLogCount (R : AdelicGradedSectionRing A)
    {m : ℕ} (hr : 1 ≤ R.rank m) :
    R.arakelovEulerChar m - ((R.rank m : ℝ) / 2) * Real.log (R.rank m : ℝ) -
        (R.rank m : ℝ) * Real.log (Nat.ceil (2 * R.distortion m) : ℝ) ≤
      R.smallSectionLogCount m := by
  have h1 := R.arakelovEulerChar_sub_le_hermitianSmallSectionLogCount hr
  have h2 := (abs_le.mp (R.abs_smallSectionLogCount_sub_hermitian_le m)).1
  linarith

/-! ### Veronese Subalgebras and Constant-Metric Twists -/

/-- The $a$-th Veronese subalgebra $R^{[a]}$ of an `AdelicGradedSectionRing`, with degree-$m$
piece $R^{[a]}_m = R_{a m}$, representing the tensor power $a \overline{L}$. -/
def veronese (R : AdelicGradedSectionRing A) (a : ℕ) : AdelicGradedSectionRing A where
  sections m := R.sections (a * m)
  one_mem := by simpa using R.one_mem
  mul_mem := fun hs ht ↦ by simpa [Nat.mul_add] using R.mul_mem hs ht
  rank m := R.rank (a * m)
  basis m := R.basis (a * m)
  supNorm m := R.supNorm (a * m)
  supNorm_nonneg m := R.supNorm_nonneg (a * m)
  supNorm_zero m := R.supNorm_zero (a * m)
  supNorm_zsmul m := R.supNorm_zsmul (a * m)
  supNorm_add_le m := R.supNorm_add_le (a * m)
  supNorm_mul_le := fun hs ht ↦ by simpa [Nat.mul_add] using R.supNorm_mul_le hs ht
  supNorm_one_le := by simpa using R.supNorm_one_le
  gram m := R.gram (a * m)
  gram_posDef m := R.gram_posDef (a * m)
  distortion m := R.distortion (a * m)
  one_le_distortion m := R.one_le_distortion (a * m)
  hermitianNorm_le_distortion_mul_supNorm m := R.hermitianNorm_le_distortion_mul_supNorm (a * m)
  supNorm_le_distortion_mul_hermitianNorm m := R.supNorm_le_distortion_mul_hermitianNorm (a * m)

@[simp, grind =]
theorem veronese_sections (R : AdelicGradedSectionRing A) (a m : ℕ) :
    (R.veronese a).sections m = R.sections (a * m) := by rfl

@[simp, grind =]
theorem veronese_rank (R : AdelicGradedSectionRing A) (a m : ℕ) :
    (R.veronese a).rank m = R.rank (a * m) := by rfl

@[simp, grind =]
theorem veronese_supNorm (R : AdelicGradedSectionRing A) (a m : ℕ) (s : A) :
    (R.veronese a).supNorm m s = R.supNorm (a * m) s := by rfl

@[simp, grind =]
theorem veronese_smallSections (R : AdelicGradedSectionRing A) (a m : ℕ) :
    (R.veronese a).smallSections m = R.smallSections (a * m) := by rfl

@[simp, grind =]
theorem veronese_smallSectionLogCount (R : AdelicGradedSectionRing A) (a m : ℕ) :
    (R.veronese a).smallSectionLogCount m = R.smallSectionLogCount (a * m) := by rfl

@[simp, grind =]
theorem veronese_arakelovEulerChar (R : AdelicGradedSectionRing A) (a m : ℕ) :
    (R.veronese a).arakelovEulerChar m = R.arakelovEulerChar (a * m) := by rfl

/-- Constant-metric twist $R(0, c)$ scaling degree-$m$ sup-norms by $e^{-m c}$ and Gram matrices
by $e^{-2 m c}$, preserving the John/Gromov distortion factors $c_m$. -/
noncomputable def twistMetric (R : AdelicGradedSectionRing A) (c : ℝ) :
    AdelicGradedSectionRing A where
  sections := R.sections
  one_mem := R.one_mem
  mul_mem := R.mul_mem
  rank := R.rank
  basis := R.basis
  supNorm m s := Real.exp (-(m : ℝ) * c) * R.supNorm m s
  supNorm_nonneg m s := mul_nonneg (le_of_lt (Real.exp_pos _)) (R.supNorm_nonneg m s)
  supNorm_zero m := by simp [R.supNorm_zero m]
  supNorm_zsmul m k s hs := by rw [R.supNorm_zsmul m k hs]; ring
  supNorm_add_le m s t hs ht := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (R.supNorm_add_le m hs ht) (le_of_lt (Real.exp_pos _))
  supNorm_mul_le := by
    intro m n s t hs ht
    calc
      Real.exp (-((m + n : ℕ) : ℝ) * c) * R.supNorm (m + n) (s * t)
          ≤ Real.exp (-((m + n : ℕ) : ℝ) * c) * (R.supNorm m s * R.supNorm n t) :=
        mul_le_mul_of_nonneg_left (R.supNorm_mul_le hs ht) (le_of_lt (Real.exp_pos _))
      _ = (Real.exp (-(m : ℝ) * c) * R.supNorm m s) *
            (Real.exp (-(n : ℝ) * c) * R.supNorm n t) := by
        have hexp : Real.exp (-((m + n : ℕ) : ℝ) * c) =
            Real.exp (-(m : ℝ) * c) * Real.exp (-(n : ℝ) * c) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
  supNorm_one_le := by simpa using R.supNorm_one_le
  gram m := Real.exp (-2 * (m : ℝ) * c) • R.gram m
  gram_posDef m := by
    have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    exact (R.gram_posDef m).smul (Real.exp_pos _)
  distortion := R.distortion
  one_le_distortion := R.one_le_distortion
  hermitianNorm_le_distortion_mul_supNorm m s hs := by
    rw [hermitianNormOfGram_smul_gram (R.basis m) (R.gram m) (le_of_lt (Real.exp_pos _))]
    have hsqrt : Real.sqrt (Real.exp (-2 * (m : ℝ) * c)) = Real.exp (-(m : ℝ) * c) := by
      have harg : -2 * (m : ℝ) * c = (-(m : ℝ) * c) + (-(m : ℝ) * c) := by ring
      rw [harg, Real.exp_add, Real.sqrt_mul_self (le_of_lt (Real.exp_pos _))]
    rw [hsqrt]
    calc
      Real.exp (-(m : ℝ) * c) * hermitianNormOfGram (R.basis m) (R.gram m) ⟨s, hs⟩
          ≤ Real.exp (-(m : ℝ) * c) * (R.distortion m * R.supNorm m s) :=
        mul_le_mul_of_nonneg_left (R.hermitianNorm_le_distortion_mul_supNorm m hs)
          (le_of_lt (Real.exp_pos _))
      _ = R.distortion m * (Real.exp (-(m : ℝ) * c) * R.supNorm m s) := by ring
  supNorm_le_distortion_mul_hermitianNorm m s hs := by
    rw [hermitianNormOfGram_smul_gram (R.basis m) (R.gram m) (le_of_lt (Real.exp_pos _))]
    have hsqrt : Real.sqrt (Real.exp (-2 * (m : ℝ) * c)) = Real.exp (-(m : ℝ) * c) := by
      have harg : -2 * (m : ℝ) * c = (-(m : ℝ) * c) + (-(m : ℝ) * c) := by ring
      rw [harg, Real.exp_add, Real.sqrt_mul_self (le_of_lt (Real.exp_pos _))]
    rw [hsqrt]
    calc
      Real.exp (-(m : ℝ) * c) * R.supNorm m s
          ≤ Real.exp (-(m : ℝ) * c) *
              (R.distortion m * hermitianNormOfGram (R.basis m) (R.gram m) ⟨s, hs⟩) :=
        mul_le_mul_of_nonneg_left (R.supNorm_le_distortion_mul_hermitianNorm m hs)
          (le_of_lt (Real.exp_pos _))
      _ = R.distortion m *
            (Real.exp (-(m : ℝ) * c) * hermitianNormOfGram (R.basis m) (R.gram m) ⟨s, hs⟩) := by
        ring

@[simp, grind =]
theorem twistMetric_sections (R : AdelicGradedSectionRing A) (c : ℝ) (m : ℕ) :
    (R.twistMetric c).sections m = R.sections m := by rfl

@[simp, grind =]
theorem twistMetric_rank (R : AdelicGradedSectionRing A) (c : ℝ) (m : ℕ) :
    (R.twistMetric c).rank m = R.rank m := by rfl

@[simp, grind =]
theorem twistMetric_distortion (R : AdelicGradedSectionRing A) (c : ℝ) (m : ℕ) :
    (R.twistMetric c).distortion m = R.distortion m := by rfl

@[simp, grind =]
theorem twistMetric_supNorm (R : AdelicGradedSectionRing A) (c : ℝ) (m : ℕ) (s : A) :
    (R.twistMetric c).supNorm m s = Real.exp (-(m : ℝ) * c) * R.supNorm m s := by rfl

theorem twistMetric_smallSections_eq_scaled (R : AdelicGradedSectionRing A) (c : ℝ) (m : ℕ) :
    (R.twistMetric c).smallSections m = R.scaledSmallSections m (Real.exp ((m : ℝ) * c)) := by
  ext s
  simp only [mem_smallSections_iff, mem_scaledSmallSections_iff, twistMetric_sections,
    twistMetric_supNorm]
  constructor
  · rintro ⟨hs, hle⟩
    refine ⟨hs, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos ((m : ℝ) * c)))
    have hcancel : Real.exp ((m : ℝ) * c) * Real.exp (-(m : ℝ) * c) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      R.supNorm m s = (Real.exp ((m : ℝ) * c) * Real.exp (-(m : ℝ) * c)) * R.supNorm m s := by
        rw [hcancel, one_mul]
      _ = Real.exp ((m : ℝ) * c) * (Real.exp (-(m : ℝ) * c) * R.supNorm m s) := by ring
      _ ≤ Real.exp ((m : ℝ) * c) * 1 := hmul
      _ = Real.exp ((m : ℝ) * c) := mul_one _
  · rintro ⟨hs, hle⟩
    refine ⟨hs, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-(m : ℝ) * c)))
    have hcancel : Real.exp (-(m : ℝ) * c) * Real.exp ((m : ℝ) * c) = 1 := by
      rw [← Real.exp_add]; simp
    linarith

/-- Exact finite-degree constant-metric twist identity for the arithmetic Euler characteristic:
$\widehat{\chi}(R(0, c), m) = \widehat{\chi}(R, m) + m c \cdot \mathrm{rk}(R_m)$. -/
theorem twistMetric_arakelovEulerChar (R : AdelicGradedSectionRing A) (c : ℝ) (m : ℕ) :
    (R.twistMetric c).arakelovEulerChar m =
      R.arakelovEulerChar m + (m : ℝ) * c * (R.rank m : ℝ) := by
  rw [arakelovEulerChar_def, arakelovEulerChar_def]
  change -(1 / 2 : ℝ) * Real.log (Real.exp (-2 * (m : ℝ) * c) • R.gram m).det =
    -(1 / 2 : ℝ) * Real.log (R.gram m).det + (m : ℝ) * c * (R.rank m : ℝ)
  rw [Matrix.det_smul, Fintype.card_fin]
  have hdet_pos : 0 < (R.gram m).det := (R.gram_posDef m).det_pos
  have hexp_pos : 0 < Real.exp (-2 * (m : ℝ) * c) ^ R.rank m := pow_pos (Real.exp_pos _) _
  rw [Real.log_mul (ne_of_gt hexp_pos) (ne_of_gt hdet_pos), Real.log_pow, Real.log_exp]
  ring

theorem twistMetric_smallSectionLogCount_mono (R : AdelicGradedSectionRing A) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) (m : ℕ) :
    (R.twistMetric c₁).smallSectionLogCount m ≤ (R.twistMetric c₂).smallSectionLogCount m := by
  rw [smallSectionLogCount_def, smallSectionLogCount_def]
  apply Real.log_le_log
  · exact_mod_cast (R.twistMetric c₁).one_le_ncard_smallSections m
  · exact_mod_cast Set.ncard_le_ncard
      (by
        rw [R.twistMetric_smallSections_eq_scaled c₁ m, R.twistMetric_smallSections_eq_scaled c₂ m]
        exact R.scaledSmallSections_mono m
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m))))
      ((R.twistMetric c₂).finite_smallSections m)

theorem twistMetric_smallSectionLogCount_le (R : AdelicGradedSectionRing A) {c : ℝ}
    (hc : 0 ≤ c) (m : ℕ) :
    (R.twistMetric c).smallSectionLogCount m ≤
      R.smallSectionLogCount m +
        (R.rank m : ℝ) * Real.log (Nat.ceil (2 * Real.exp ((m : ℝ) * c)) : ℝ) := by
  rw [smallSectionLogCount_def, R.twistMetric_smallSections_eq_scaled c m]
  exact R.log_ncard_scaledSmallSections_le m
    (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg m) hc))

theorem twistMetric_twistMetric_smallSections (R : AdelicGradedSectionRing A) (c₁ c₂ : ℝ)
    (m : ℕ) :
    ((R.twistMetric c₁).twistMetric c₂).smallSections m =
      (R.twistMetric (c₁ + c₂)).smallSections m := by
  ext s
  simp only [mem_smallSections_iff, twistMetric_sections, twistMetric_supNorm]
  have hexp : Real.exp (-(m : ℝ) * c₂) * (Real.exp (-(m : ℝ) * c₁) * R.supNorm m s) =
      Real.exp (-(m : ℝ) * (c₁ + c₂)) * R.supNorm m s := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hexp]

/-! ### Multiplicative Monotonicity and Coprime-Degree Small Sections -/

/-- Multiplying by a nonzero small section in degree $k$ embeds $\widehat{H}^0(R, m)$ into
$\widehat{H}^0(R, m + k)$, giving $\widehat{h}^0(R, m) \le \widehat{h}^0(R, m + k)$. -/
theorem smallSectionLogCount_le_add_of_exists_ne_zero [NoZeroDivisors A]
    (R : AdelicGradedSectionRing A) {k : ℕ}
    (hk : ∃ s₀ ∈ R.smallSections k, s₀ ≠ 0) (m : ℕ) :
    R.smallSectionLogCount m ≤ R.smallSectionLogCount (m + k) := by
  obtain ⟨s₀, hs₀, hs₀_ne⟩ := hk
  have hinj : Function.Injective (fun s : A ↦ s * s₀) := fun _ _ h ↦ mul_right_cancel₀ hs₀_ne h
  have hsub : (fun s : A ↦ s * s₀) '' R.smallSections m ⊆ R.smallSections (m + k) := by
    rintro _ ⟨s, hs, rfl⟩; exact R.mul_mem_smallSections hs hs₀
  have hcard : (R.smallSections m).ncard ≤ (R.smallSections (m + k)).ncard := by
    rw [← Set.ncard_image_of_injective (R.smallSections m) hinj]
    exact Set.ncard_le_ncard hsub (R.finite_smallSections (m + k))
  rw [smallSectionLogCount_def, smallSectionLogCount_def]
  exact Real.log_le_log (by exact_mod_cast R.one_le_ncard_smallSections m) (by exact_mod_cast hcard)

/-- Frobenius–Schur semigroup lemma: if $R$ has nonzero small sections in two coprime positive
degrees $a$ and $b$, then $R$ has a nonzero small section in every degree $m \ge a b$. -/
theorem exists_ne_zero_smallSection_of_coprime [NoZeroDivisors A]
    (R : AdelicGradedSectionRing A) {a b : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b)
    (hsa : ∃ s ∈ R.smallSections a, s ≠ 0) (hsb : ∃ t ∈ R.smallSections b, t ≠ 0) :
    ∀ m : ℕ, a * b ≤ m → ∃ u ∈ R.smallSections m, u ≠ 0 := by
  obtain ⟨s, hs, hs_ne⟩ := hsa
  obtain ⟨t, ht, ht_ne⟩ := hsb
  intro m hm
  have hmod : ∃ y : ℕ, y < a ∧ (y * b) % a = m % a := by
    have : NeZero a := ⟨Nat.ne_of_gt ha⟩
    have hunit : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hcop.symm
    let yZ : ZMod a := (m : ZMod a) * (hunit.unit⁻¹ : (ZMod a)ˣ)
    refine ⟨yZ.val, ZMod.val_lt yZ, ?_⟩
    have heqZ : ((yZ.val * b : ℕ) : ZMod a) = (m : ZMod a) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      change ((m : ZMod a) * ↑hunit.unit⁻¹) * (hunit.unit : ZMod a) = (m : ZMod a)
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp heqZ
  obtain ⟨y, hy_lt, hy_mod⟩ := hmod
  have hyb_le : y * b ≤ m := le_trans (Nat.mul_le_mul_right b (le_of_lt hy_lt)) hm
  have hdvd : a ∣ (m - y * b) := (Nat.modEq_iff_dvd' hyb_le).mp hy_mod
  obtain ⟨x, hx⟩ := hdvd
  have hm_eq : x * a + y * b = m := by
    have : a * x + y * b = m := by rw [← hx, Nat.sub_add_cancel hyb_le]
    linarith
  refine ⟨s ^ x * t ^ y, ?_, mul_ne_zero (pow_ne_zero x hs_ne) (pow_ne_zero y ht_ne)⟩
  rw [← hm_eq]
  exact R.mul_mem_smallSections (R.pow_mem_smallSections hs x) (R.pow_mem_smallSections ht y)

end AdelicGradedSectionRing

end PaperLib.AlgebraicGeometry.AdelicSectionVolume
