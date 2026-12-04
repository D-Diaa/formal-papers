module

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Split-Octonionic Cross Product and the Five-Dimensional Anti-de Sitter Quadric

This module constructs the symmetric bilinear form `splitOctonionBilin` of signature `(3, 4)` and
the `7`-dimensional cross product `splitOctonionCross` on `Fin 7 → ℝ ≅ Im O_s` arising from the
Cayley–Dickson split-octonion algebra `O_s = ℍ ⊕ ℍ ℓ` (`ℓ² = 1`), proves their alternating,
cyclic, double-cross, and Lagrange identities, and realizes the `5`-dimensional anti-de Sitter
quadric `AdSQuadric5` (`H⁵₂ ⊂ Im O_s`) as a smooth boundaryless `5`-manifold globally
homeomorphic to `S² × ℝ³` and smoothly immersed in `Fin 7 → ℝ` with tangent space `{e₀, x}⊥`.

## Main declarations
- `Manifold.splitOctonionBilin`, `Manifold.splitOctonionCross`, `Manifold.splitOctonionEll`:
  split-octonionic imaginary bilinear form of signature `(3, 4)`, `7`-dimensional cross product,
  and distinguished unit timelike basis vector `e₀ = ℓ`.
- `Manifold.splitOctonionBilin_cross_left`, `Manifold.splitOctonionCross_cross_self_left`,
  `Manifold.splitOctonionBilin_cross_cross`, `Manifold.splitOctonionBilin_cross_cross_self`:
  cyclic invariance, double cross-product identity, and polarized/quadratic Lagrange identities.
- `Manifold.AdSQuadric5`, `Manifold.adsQuadric5Val`, `Manifold.adsQuadric5Homeomorph`:
  the `5`-dimensional anti-de Sitter quadric `H⁵₂ = {x ∈ Im O_s | x 3 = 0 ∧ ⟨x, x⟩_{O_s} = 1}`
  and its explicit global homeomorphism with `S² × ℝ³`, inducing smooth `ChartedSpace` and
  `IsManifold` instances.
- `Manifold.contMDiff_adsQuadric5Val`, `Manifold.isImmersion_adsQuadric5Val`,
  `Manifold.mvfderiv_adsQuadric5Val_three`, `Manifold.splitOctonionBilin_adsQuadric5Val_mvfderiv`,
  `Manifold.mem_range_mvfderiv_adsQuadric5Val_iff`: smoothness and immersion property of the
  ambient inclusion `adsQuadric5Val`, and characterization of its tangent image `{e₀, x}⊥`.
-/

public section

open ContinuousLinearMap Metric Set TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace Manifold

/-! ### 1. Split-Octonionic Imaginary Bilinear Form and Cross Product -/

/-- Split-octonion imaginary bilinear form `⟨u, v⟩_{O_s} = u₀ v₀ + u₁ v₁ + u₂ v₂ - u₃ v₃ - u₄ v₄
- u₅ v₅ - u₆ v₆` on `Fin 7 → ℝ` (`Im O_s` in basis `(i, j, k, ℓ, iℓ, jℓ, kℓ)`). -/
def splitOctonionBilin : LinearMap.BilinForm ℝ (Fin 7 → ℝ) :=
  PseudoEuclidean.signedBilinForm ![1, 1, 1, -1, -1, -1, -1]

theorem splitOctonionBilin_def :
    splitOctonionBilin = PseudoEuclidean.signedBilinForm ![1, 1, 1, -1, -1, -1, -1] := by rfl

/-- Coordinate expansion of `splitOctonionBilin` on `Fin 7 → ℝ`. -/
@[grind =]
theorem splitOctonionBilin_apply (u v : Fin 7 → ℝ) :
    splitOctonionBilin u v =
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 - u 4 * v 4 - u 5 * v 5 - u 6 * v 6 := by
  rw [splitOctonionBilin_def, PseudoEuclidean.signedBilinForm_apply, Fin.sum_univ_seven]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Symmetry `⟨u, v⟩_{O_s} = ⟨v, u⟩_{O_s}` of `splitOctonionBilin`. -/
theorem splitOctonionBilin_comm (u v : Fin 7 → ℝ) :
    splitOctonionBilin u v = splitOctonionBilin v u := by
  simp only [splitOctonionBilin_apply]; ring

/-- Split-octonion cross product `u × v = Im(u v)` on `Fin 7 → ℝ ≅ Im O_s` obtained from the
Cayley–Dickson doubling `O_s = ℍ ⊕ ℍ ℓ` (`ℓ² = 1`) in basis `(i, j, k, ℓ, iℓ, jℓ, kℓ)`. -/
def splitOctonionCross : LinearMap.BilinMap ℝ (Fin 7 → ℝ) (Fin 7 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦
      ![u 1 * v 2 - u 2 * v 1 - u 3 * v 4 + u 4 * v 3 + u 5 * v 6 - u 6 * v 5,
        -u 0 * v 2 + u 2 * v 0 - u 3 * v 5 - u 4 * v 6 + u 5 * v 3 + u 6 * v 4,
        u 0 * v 1 - u 1 * v 0 - u 3 * v 6 + u 4 * v 5 - u 5 * v 4 + u 6 * v 3,
        -u 0 * v 4 - u 1 * v 5 - u 2 * v 6 + u 4 * v 0 + u 5 * v 1 + u 6 * v 2,
        u 0 * v 3 - u 1 * v 6 + u 2 * v 5 - u 3 * v 0 - u 5 * v 2 + u 6 * v 1,
        u 0 * v 6 + u 1 * v 3 - u 2 * v 4 - u 3 * v 1 + u 4 * v 2 - u 6 * v 0,
        -u 0 * v 5 + u 1 * v 4 + u 2 * v 3 - u 3 * v 2 - u 4 * v 1 + u 5 * v 0])
    (fun u₁ u₂ v ↦ by ext m; fin_cases m <;> dsimp <;> ring)
    (fun c u v ↦ by ext m; fin_cases m <;> dsimp <;> ring)
    (fun u v₁ v₂ ↦ by ext m; fin_cases m <;> dsimp <;> ring)
    (fun c u v ↦ by ext m; fin_cases m <;> dsimp <;> ring)

/-- Coordinate formula for `splitOctonionCross u v` in `Fin 7 → ℝ`. -/
theorem splitOctonionCross_apply (u v : Fin 7 → ℝ) :
    splitOctonionCross u v =
      ![u 1 * v 2 - u 2 * v 1 - u 3 * v 4 + u 4 * v 3 + u 5 * v 6 - u 6 * v 5,
        -u 0 * v 2 + u 2 * v 0 - u 3 * v 5 - u 4 * v 6 + u 5 * v 3 + u 6 * v 4,
        u 0 * v 1 - u 1 * v 0 - u 3 * v 6 + u 4 * v 5 - u 5 * v 4 + u 6 * v 3,
        -u 0 * v 4 - u 1 * v 5 - u 2 * v 6 + u 4 * v 0 + u 5 * v 1 + u 6 * v 2,
        u 0 * v 3 - u 1 * v 6 + u 2 * v 5 - u 3 * v 0 - u 5 * v 2 + u 6 * v 1,
        u 0 * v 6 + u 1 * v 3 - u 2 * v 4 - u 3 * v 1 + u 4 * v 2 - u 6 * v 0,
        -u 0 * v 5 + u 1 * v 4 + u 2 * v 3 - u 3 * v 2 - u 4 * v 1 + u 5 * v 0] := by rfl

@[simp, grind =]
theorem splitOctonionCross_self (u : Fin 7 → ℝ) : splitOctonionCross u u = 0 := by
  ext m; fin_cases m <;> simp [splitOctonionCross_apply] <;> ring

/-- Skew-symmetry `u × v = -v × u` of `splitOctonionCross`. -/
theorem splitOctonionCross_anticomm (u v : Fin 7 → ℝ) :
    splitOctonionCross u v = -splitOctonionCross v u := by
  ext m; fin_cases m <;> simp [splitOctonionCross_apply] <;> ring

/-- Cyclic invariance `⟨u × v, w⟩_{O_s} = ⟨u, v × w⟩_{O_s}` of the split-octonion cross product. -/
theorem splitOctonionBilin_cross_left (u v w : Fin 7 → ℝ) :
    splitOctonionBilin (splitOctonionCross u v) w =
      splitOctonionBilin u (splitOctonionCross v w) := by
  simp only [splitOctonionBilin_apply, splitOctonionCross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  ring

@[simp, grind =]
theorem splitOctonionBilin_cross_self_right (u v : Fin 7 → ℝ) :
    splitOctonionBilin (splitOctonionCross u v) u = 0 := by
  rw [splitOctonionBilin_comm, ← splitOctonionBilin_cross_left, splitOctonionCross_self, map_zero,
    LinearMap.zero_apply]

/-- Double cross product identity `u × (u × v) = -⟨u, u⟩_{O_s} v + ⟨u, v⟩_{O_s} u`. -/
theorem splitOctonionCross_cross_self_left (u v : Fin 7 → ℝ) :
    splitOctonionCross u (splitOctonionCross u v) =
      -splitOctonionBilin u u • v + splitOctonionBilin u v • u := by
  ext m; fin_cases m <;>
    · dsimp
      simp only [splitOctonionCross_apply, splitOctonionBilin_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      ring

/-- Polarized Lagrange identity
`⟨u × v, u × w⟩_{O_s} = ⟨u, u⟩_{O_s} ⟨v, w⟩_{O_s} - ⟨u, v⟩_{O_s} ⟨u, w⟩_{O_s}`. -/
theorem splitOctonionBilin_cross_cross (u v w : Fin 7 → ℝ) :
    splitOctonionBilin (splitOctonionCross u v) (splitOctonionCross u w) =
      splitOctonionBilin u u * splitOctonionBilin v w -
        splitOctonionBilin u v * splitOctonionBilin u w := by
  calc splitOctonionBilin (splitOctonionCross u v) (splitOctonionCross u w)
      = -splitOctonionBilin (splitOctonionCross v u) (splitOctonionCross u w) := by
          rw [splitOctonionCross_anticomm u v, LinearMap.map_neg, LinearMap.neg_apply]
    _ = -splitOctonionBilin v (splitOctonionCross u (splitOctonionCross u w)) := by
          rw [splitOctonionBilin_cross_left]
    _ = -splitOctonionBilin v (-splitOctonionBilin u u • w + splitOctonionBilin u w • u) := by
          rw [splitOctonionCross_cross_self_left]
    _ = splitOctonionBilin u u * splitOctonionBilin v w -
          splitOctonionBilin u v * splitOctonionBilin u w := by
          simp only [map_add, map_smul, smul_eq_mul, neg_smul, map_neg,
            splitOctonionBilin_comm v u]
          ring

/-- Norm-product Lagrange identity `⟨u × v, u × v⟩_{O_s} = ⟨u, u⟩_{O_s} ⟨v, v⟩_{O_s} - ⟨u, v⟩²`. -/
theorem splitOctonionBilin_cross_cross_self (u v : Fin 7 → ℝ) :
    splitOctonionBilin (splitOctonionCross u v) (splitOctonionCross u v) =
      splitOctonionBilin u u * splitOctonionBilin v v - splitOctonionBilin u v ^ 2 := by
  rw [splitOctonionBilin_cross_cross, sq]

/-- Distinguished unit timelike split-octonion basis element `e₀ = ℓ` (`![0, 0, 0, 1, 0, 0, 0]`). -/
def splitOctonionEll : Fin 7 → ℝ := ![0, 0, 0, 1, 0, 0, 0]

theorem splitOctonionEll_def : splitOctonionEll = ![0, 0, 0, 1, 0, 0, 0] := by rfl

@[simp, grind =]
theorem splitOctonionEll_three : splitOctonionEll 3 = 1 := by simp [splitOctonionEll_def]

@[simp, grind =]
theorem splitOctonionCross_ell_three (u : Fin 7 → ℝ) :
    splitOctonionCross splitOctonionEll u 3 = 0 := by
  simp [splitOctonionCross_apply, splitOctonionEll_def]

@[simp, grind =]
theorem splitOctonionBilin_ell_self :
    splitOctonionBilin splitOctonionEll splitOctonionEll = -1 := by
  simp [splitOctonionEll_def, splitOctonionBilin_apply]

/-- Pairing with `e₀ = ℓ` on the right extracts `-u 3`. -/
@[grind =]
theorem splitOctonionBilin_ell_right (u : Fin 7 → ℝ) :
    splitOctonionBilin u splitOctonionEll = -u 3 := by
  simp [splitOctonionEll_def, splitOctonionBilin_apply]

/-- Pairing with `e₀ = ℓ` on the left extracts `-u 3`. -/
@[grind =]
theorem splitOctonionBilin_ell_left (u : Fin 7 → ℝ) :
    splitOctonionBilin splitOctonionEll u = -u 3 := by
  rw [splitOctonionBilin_comm, splitOctonionBilin_ell_right]

/-! ### 2. Five-Dimensional Anti-de Sitter Quadric and Smooth Immersion -/

/-- Anti-de Sitter quadric `H⁵₂ = {x ∈ Im O_s | x 3 = 0 ∧ ⟨x, x⟩_{O_s} = 1}` in `Fin 7 → ℝ`,
equal to `{x ∈ e₀⊥ | b(x, x) = -1}` where `b = -⟨·, ·⟩_{O_s}`. -/
def AdSQuadric5 : Type :=
  {x : Fin 7 → ℝ // x 3 = 0 ∧ splitOctonionBilin x x = 1}

/-- Subspace topology on `AdSQuadric5` inherited from `Fin 7 → ℝ`. -/
instance instTopologicalSpaceAdSQuadric5 : TopologicalSpace AdSQuadric5 :=
  inferInstanceAs (TopologicalSpace {x : Fin 7 → ℝ // x 3 = 0 ∧ splitOctonionBilin x x = 1})

/-- Hausdorff (`T2Space`) instance on `AdSQuadric5`. -/
instance instT2SpaceAdSQuadric5 : T2Space AdSQuadric5 :=
  inferInstanceAs (T2Space {x : Fin 7 → ℝ // x 3 = 0 ∧ splitOctonionBilin x x = 1})

/-- Ambient inclusion `AdSQuadric5 → (Fin 7 → ℝ)`. -/
def adsQuadric5Val (x : AdSQuadric5) : Fin 7 → ℝ := Subtype.val x

/-- Injectivity of the ambient inclusion `adsQuadric5Val`. -/
theorem adsQuadric5Val_injective : Function.Injective adsQuadric5Val := Subtype.val_injective

/-- Two points of `AdSQuadric5` with the same ambient vector in `Fin 7 → ℝ` are equal. -/
@[ext]
theorem AdSQuadric5.ext {x y : AdSQuadric5} (h : adsQuadric5Val x = adsQuadric5Val y) : x = y :=
  Subtype.ext h

@[simp, grind =]
theorem adsQuadric5Val_three (x : AdSQuadric5) : adsQuadric5Val x 3 = 0 :=
  x.property.1

@[simp, grind =]
theorem splitOctonionBilin_adsQuadric5Val_self (x : AdSQuadric5) :
    splitOctonionBilin (adsQuadric5Val x) (adsQuadric5Val x) = 1 := x.2.2

@[simp, grind =]
theorem splitOctonionBilin_ell_adsQuadric5Val (x : AdSQuadric5) :
    splitOctonionBilin splitOctonionEll (adsQuadric5Val x) = 0 := by
  rw [splitOctonionBilin_ell_left, adsQuadric5Val_three, neg_zero]

/-- Basepoint `i = ![1, 0, 0, 0, 0, 0, 0]` on `AdSQuadric5`. -/
def adsQuadric5Basepoint : AdSQuadric5 :=
  ⟨![1, 0, 0, 0, 0, 0, 0], by simp [splitOctonionBilin_apply]⟩

@[simp, grind =]
theorem adsQuadric5Val_basepoint :
    adsQuadric5Val adsQuadric5Basepoint = ![1, 0, 0, 0, 0, 0, 0] := by rfl

/-- Inhabitedness of `AdSQuadric5` witnessed by `adsQuadric5Basepoint`. -/
instance instInhabitedAdSQuadric5 : Inhabited AdSQuadric5 := ⟨adsQuadric5Basepoint⟩

/-- Parameter carrier `S² × ℝ³` of `AdSQuadric5`. -/
abbrev AdSQuadric5Param : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (Fin 3 → ℝ)

private def adsParamFwd (q : AdSQuadric5Param) : Fin 7 → ℝ :=
  let r := Real.sqrt (1 + (q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2))
  ![r * q.1.1 0, r * q.1.1 1, r * q.1.1 2, 0, q.2 0, q.2 1, q.2 2]

private theorem norm_sq_sphere3 (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
  have hp : ‖p.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 p.2]; norm_num
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_three] at hp
  simpa only [Real.norm_eq_abs, sq_abs] using hp

private theorem adsParamFwd_mem (q : AdSQuadric5Param) :
    adsParamFwd q 3 = 0 ∧ splitOctonionBilin (adsParamFwd q) (adsParamFwd q) = 1 := by
  refine ⟨rfl, ?_⟩
  have hpos : 0 ≤ 1 + (q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2) := by positivity
  have hr2 : Real.sqrt (1 + (q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2)) ^ 2 =
      1 + (q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2) := Real.sq_sqrt hpos
  have hs := norm_sq_sphere3 q.1
  simp only [adsParamFwd, splitOctonionBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  calc _ = Real.sqrt (1 + (q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2)) ^ 2 *
        (q.1.1 0 ^ 2 + q.1.1 1 ^ 2 + q.1.1 2 ^ 2) -
        (q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2) := by ring
    _ = 1 := by rw [hr2, hs]; ring

private theorem adsQuadric5_pos_sum (x : AdSQuadric5) :
    adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 + adsQuadric5Val x 2 ^ 2 =
      1 + (adsQuadric5Val x 4 ^ 2 + adsQuadric5Val x 5 ^ 2 + adsQuadric5Val x 6 ^ 2) := by
  have h := splitOctonionBilin_adsQuadric5Val_self x
  rw [splitOctonionBilin_apply, adsQuadric5Val_three x] at h
  linarith

private def adsParamInv (x : AdSQuadric5) : AdSQuadric5Param :=
  let r := Real.sqrt (adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 + adsQuadric5Val x 2 ^ 2)
  (⟨WithLp.toLp 2 ![adsQuadric5Val x 0 / r, adsQuadric5Val x 1 / r, adsQuadric5Val x 2 / r], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have hpos : 0 < adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 +
          adsQuadric5Val x 2 ^ 2 := by rw [adsQuadric5_pos_sum x]; positivity
      have hr2 : r ^ 2 = adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 +
          adsQuadric5Val x 2 ^ 2 := Real.sq_sqrt hpos.le
      have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have hsum : (adsQuadric5Val x 0 / r) ^ 2 + (adsQuadric5Val x 1 / r) ^ 2 +
          (adsQuadric5Val x 2 / r) ^ 2 = 1 := by field_simp [hr0]; linarith
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.norm_eq_abs, sq_abs]
      change Real.sqrt ((adsQuadric5Val x 0 / r) ^ 2 + (adsQuadric5Val x 1 / r) ^ 2 +
        (adsQuadric5Val x 2 / r) ^ 2) = 1
      rw [hsum, Real.sqrt_one]⟩,
    ![adsQuadric5Val x 4, adsQuadric5Val x 5, adsQuadric5Val x 6])

/-- Explicit global homeomorphism `AdSQuadric5 ≃ₜ S² × ℝ³` (`AdSQuadric5Param`). -/
def adsQuadric5Homeomorph : AdSQuadric5 ≃ₜ AdSQuadric5Param where
  toFun := adsParamInv
  invFun q := ⟨adsParamFwd q, adsParamFwd_mem q⟩
  left_inv x := by
    apply Subtype.ext
    have hsum := adsQuadric5_pos_sum x
    have hpos : 0 < adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 +
        adsQuadric5Val x 2 ^ 2 := by rw [hsum]; positivity
    have hr0 : Real.sqrt (adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 +
        adsQuadric5Val x 2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hreq : Real.sqrt (1 + (adsQuadric5Val x 4 ^ 2 + adsQuadric5Val x 5 ^ 2 +
          adsQuadric5Val x 6 ^ 2)) =
        Real.sqrt (adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 +
          adsQuadric5Val x 2 ^ 2) := by rw [hsum]
    ext m; fin_cases m
    · dsimp [adsParamFwd, adsParamInv]; rw [hreq, mul_div_cancel₀ _ hr0]; rfl
    · dsimp [adsParamFwd, adsParamInv]; rw [hreq, mul_div_cancel₀ _ hr0]; rfl
    · dsimp [adsParamFwd, adsParamInv]; rw [hreq, mul_div_cancel₀ _ hr0]; rfl
    · exact x.2.1.symm
    · rfl
    · rfl
    · rfl
  right_inv q := by
    rcases q with ⟨p, y⟩
    have hpos : 0 < 1 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by positivity
    let r := Real.sqrt (1 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2))
    have hr_pos : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : (r * p.1 0) ^ 2 + (r * p.1 1) ^ 2 + (r * p.1 2) ^ 2 = r ^ 2 := by
      calc (r * p.1 0) ^ 2 + (r * p.1 1) ^ 2 + (r * p.1 2) ^ 2
          = r ^ 2 * (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) := by ring
        _ = r ^ 2 := by rw [norm_sq_sphere3 p, mul_one]
    have hsqrt_r : Real.sqrt ((r * p.1 0) ^ 2 + (r * p.1 1) ^ 2 + (r * p.1 2) ^ 2) = r := by
      rw [hr2, Real.sqrt_sq hr_pos.le]
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext j; fin_cases j <;>
        (dsimp [adsParamInv, adsParamFwd, adsQuadric5Val];
          rw [hsqrt_r, mul_div_cancel_left₀ _ hr_pos.ne'])
    · ext j; fin_cases j <;> rfl
  continuous_toFun := by
    have hc : Continuous adsQuadric5Val := continuous_subtype_val
    refine Continuous.prodMk (continuous_induced_rng.2 ?_) ?_
    · have hvec : Continuous fun x : AdSQuadric5 ↦
          let r := Real.sqrt (adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 +
            adsQuadric5Val x 2 ^ 2)
          ![adsQuadric5Val x 0 / r, adsQuadric5Val x 1 / r, adsQuadric5Val x 2 / r] := by
        rw [continuous_pi_iff]; intro j
        have h0 : Continuous fun x : AdSQuadric5 ↦
            adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 + adsQuadric5Val x 2 ^ 2 := by
          fun_prop
        have hr : Continuous fun x : AdSQuadric5 ↦
            Real.sqrt (adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 +
              adsQuadric5Val x 2 ^ 2) :=
          Real.continuous_sqrt.comp h0
        have hr_ne : ∀ x : AdSQuadric5, Real.sqrt (adsQuadric5Val x 0 ^ 2 +
            adsQuadric5Val x 1 ^ 2 + adsQuadric5Val x 2 ^ 2) ≠ 0 :=
          fun x ↦ (Real.sqrt_pos.2 (by rw [adsQuadric5_pos_sum x]; positivity)).ne'
        fin_cases j <;> exact Continuous.div ((continuous_apply _).comp hc) hr hr_ne
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hvec
    · rw [continuous_pi_iff]; intro j
      fin_cases j
      · exact (continuous_apply 4).comp hc
      · exact (continuous_apply 5).comp hc
      · exact (continuous_apply 6).comp hc
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi_iff.2 fun m ↦ ?_) _
    have hr : Continuous fun q : AdSQuadric5Param ↦
        Real.sqrt (1 + (q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2)) :=
      Real.continuous_sqrt.comp (by fun_prop)
    have hp (j : Fin 3) : Continuous fun q : AdSQuadric5Param ↦ q.1.1 j :=
      (EuclideanSpace.proj j).continuous.comp (continuous_subtype_val.comp continuous_fst)
    fin_cases m
    · exact hr.mul (hp 0)
    · exact hr.mul (hp 1)
    · exact hr.mul (hp 2)
    · exact continuous_const
    · exact (continuous_apply 0).comp continuous_snd
    · exact (continuous_apply 1).comp continuous_snd
    · exact (continuous_apply 2).comp continuous_snd

/-- Model vector space `(EuclideanSpace ℝ (Fin 2)) × (Fin 3 → ℝ)` of dimension `5` for
`AdSQuadric5`. -/
abbrev AdSQuadric5Model : Type :=
  EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)

/-- The model vector space `AdSQuadric5Model` has real dimension `5`. -/
theorem finrank_adsQuadric5Model : Module.finrank ℝ AdSQuadric5Model = 5 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_pi (R := ℝ)]
  simp

/-- Boundaryless `5`-dimensional `ModelProd` space for `AdSQuadric5`. -/
abbrev adsQuadric5ModelH : Type :=
  ModelProd (EuclideanSpace ℝ (Fin 2)) (Fin 3 → ℝ)

/-- Boundaryless `5`-dimensional `ModelWithCorners` `(𝓡 2).prod 𝓘(ℝ, Fin 3 → ℝ)` for
`AdSQuadric5`. -/
abbrev adsQuadric5ModelWithCorners : ModelWithCorners ℝ AdSQuadric5Model adsQuadric5ModelH :=
  (𝓡 2).prod 𝓘(ℝ, Fin 3 → ℝ)

/-- Charted space structure on `AdSQuadric5` pulled back along `adsQuadric5Homeomorph`. -/
instance instChartedSpaceAdSQuadric5 : ChartedSpace adsQuadric5ModelH AdSQuadric5 :=
  adsQuadric5Homeomorph.isLocalHomeomorph.chartedSpaceComap

/-- Smooth boundaryless `5`-manifold structure on `AdSQuadric5`. -/
instance instIsManifoldAdSQuadric5 : IsManifold adsQuadric5ModelWithCorners ∞ AdSQuadric5 :=
  adsQuadric5Homeomorph.isLocalHomeomorph.isManifold_chartedSpaceComap

private theorem contMDiff_adsParamFwd :
    ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) ∞ adsParamFwd := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_coe_sphere
  have hp (j : Fin 3) : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, ℝ) ∞
      (fun q : AdSQuadric5Param ↦ q.1.1 j) :=
    (EuclideanSpace.proj j).contDiff.contMDiff.comp (h1.comp contMDiff_fst)
  have hy (j : Fin 3) : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, ℝ) ∞
      (fun q : AdSQuadric5Param ↦ q.2 j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff.contMDiff.comp
      contMDiff_snd
  have hr : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, ℝ) ∞
      (fun q : AdSQuadric5Param ↦ Real.sqrt (1 + (q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2))) := by
    have hcd : ContDiff ℝ ∞ (fun y : Fin 3 → ℝ ↦
        Real.sqrt (1 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2))) := by
      have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff (n := ∞)
      have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff (n := ∞)
      have hp2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff (n := ∞)
      exact (contDiff_const.add (((hp0.pow 2).add (hp1.pow 2)).add (hp2.pow 2))).sqrt
        fun y ↦ by positivity
    exact hcd.contMDiff.comp contMDiff_snd
  rw [contMDiff_pi_module_iff]
  intro m; fin_cases m
  · exact hr.mul (hp 0)
  · exact hr.mul (hp 1)
  · exact hr.mul (hp 2)
  · exact contMDiff_const
  · exact hy 0
  · exact hy 1
  · exact hy 2

/-- Smoothness of the ambient inclusion `adsQuadric5Val : AdSQuadric5 → (Fin 7 → ℝ)`. -/
theorem contMDiff_adsQuadric5Val :
    ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) ∞ adsQuadric5Val := by
  have hloc : ContMDiff adsQuadric5ModelWithCorners adsQuadric5ModelWithCorners ∞
      adsQuadric5Homeomorph :=
    adsQuadric5Homeomorph.isLocalHomeomorph.contMDiff_chartedSpaceComap
  have heq : adsQuadric5Val = adsParamFwd ∘ adsQuadric5Homeomorph := by
    funext x; exact congrArg Subtype.val (adsQuadric5Homeomorph.left_inv x).symm
  rw [heq]
  exact contMDiff_adsParamFwd.comp hloc

private def adsRetract (z : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let s := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
  let r := Real.sqrt (1 + (z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2)) / Real.sqrt s
  ![r * z 0, r * z 1, r * z 2, 0, z 4, z 5, z 6]

private theorem contDiffAt_adsRetract {z : Fin 7 → ℝ} (hz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ adsRetract z := by
  have hsum : 0 < z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := lt_of_le_of_ne (by positivity) hz.symm
  let p (m : Fin 7) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) m
  have hs : ContDiffAt ℝ ∞ (fun w : Fin 7 → ℝ ↦ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) z :=
    ((((p 0).contDiff.pow 2).add ((p 1).contDiff.pow 2)).add ((p 2).contDiff.pow 2)).contDiffAt
  have hnum : ContDiffAt ℝ ∞
      (fun w : Fin 7 → ℝ ↦ Real.sqrt (1 + (w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2))) z :=
    ((contDiff_const.add ((((p 4).contDiff.pow 2).add ((p 5).contDiff.pow 2)).add
      ((p 6).contDiff.pow 2))).sqrt fun w ↦ by positivity).contDiffAt
  have hden : ContDiffAt ℝ ∞ (fun w : Fin 7 → ℝ ↦ Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) z :=
    (Real.contDiffAt_sqrt hsum.ne').comp z hs
  have hr := hnum.div hden (Real.sqrt_pos.2 hsum).ne'
  rw [contDiffAt_pi]; intro m; fin_cases m
  · exact hr.mul (p 0).contDiff.contDiffAt
  · exact hr.mul (p 1).contDiff.contDiffAt
  · exact hr.mul (p 2).contDiff.contDiffAt
  · exact contDiffAt_const
  · exact (p 4).contDiff.contDiffAt
  · exact (p 5).contDiff.contDiffAt
  · exact (p 6).contDiff.contDiffAt

private theorem adsRetract_adsQuadric5Val (x : AdSQuadric5) :
    adsRetract (adsQuadric5Val x) = adsQuadric5Val x := by
  have hsum := adsQuadric5_pos_sum x
  have hpos : 0 < adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 +
      adsQuadric5Val x 2 ^ 2 := by rw [hsum]; positivity
  have hdiv : Real.sqrt (1 + (adsQuadric5Val x 4 ^ 2 + adsQuadric5Val x 5 ^ 2 +
        adsQuadric5Val x 6 ^ 2)) /
      Real.sqrt (adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 +
        adsQuadric5Val x 2 ^ 2) = 1 := by
    rw [hsum, div_self (Real.sqrt_pos.2 (by rw [← hsum]; exact hpos)).ne']
  ext m; fin_cases m
  · dsimp [adsRetract]; rw [hdiv, one_mul]
  · dsimp [adsRetract]; rw [hdiv, one_mul]
  · dsimp [adsRetract]; rw [hdiv, one_mul]
  · exact (adsQuadric5Val_three x).symm
  · rfl
  · rfl
  · rfl

/-- `adsQuadric5Val` is a smooth immersion of `AdSQuadric5` into `Fin 7 → ℝ`. -/
theorem isImmersion_adsQuadric5Val :
    IsImmersion adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) ∞ adsQuadric5Val := by
  have hret_mem : ∀ z : Fin 7 → ℝ, z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≠ 0 →
      adsRetract z 3 = 0 ∧ splitOctonionBilin (adsRetract z) (adsRetract z) = 1 := by
    intro z hz
    refine ⟨rfl, ?_⟩
    have hz_pos : 0 < z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := lt_of_le_of_ne (by positivity) hz.symm
    have hnum_pos : 0 ≤ 1 + (z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2) := by positivity
    simp only [adsRetract, splitOctonionBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons]
    have hsq : (Real.sqrt (1 + (z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2)) /
        Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)) ^ 2 *
        (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) = 1 + (z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2) := by
      rw [div_pow, Real.sq_sqrt hnum_pos, Real.sq_sqrt hz_pos.le, div_mul_cancel₀ _ hz_pos.ne']
    calc _ = (Real.sqrt (1 + (z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2)) /
          Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)) ^ 2 *
          (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) - (z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2) := by ring
      _ = 1 := by rw [hsq]; ring
  let mkAdS (z : Fin 7 → ℝ) (h : z 3 = 0 ∧ splitOctonionBilin z z = 1) : AdSQuadric5 := ⟨z, h⟩
  let g : (Fin 7 → ℝ) → AdSQuadric5 := fun z ↦
    if hz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≠ 0 then mkAdS (adsRetract z) (hret_mem z hz)
    else adsQuadric5Basepoint
  have hopen : IsOpen {z : Fin 7 → ℝ | z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hg_diff (x : AdSQuadric5) :
      MDifferentiableAt 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5ModelWithCorners g (adsQuadric5Val x) := by
    have hx_mem : adsQuadric5Val x ∈ {z : Fin 7 → ℝ | z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≠ 0} := by
      change adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 + adsQuadric5Val x 2 ^ 2 ≠ 0
      have hpos : 0 < adsQuadric5Val x 0 ^ 2 + adsQuadric5Val x 1 ^ 2 +
          adsQuadric5Val x 2 ^ 2 := by rw [adsQuadric5_pos_sum x]; positivity
      exact hpos.ne'
    have hcomp : ContMDiffAt 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5ModelWithCorners ∞
        (adsQuadric5Homeomorph ∘ g) (adsQuadric5Val x) := by
      let p (m : Fin 7) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) m
      let sphMap : (Fin 7 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun w ↦
        WithLp.toLp 2 ![w 0 / Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2),
          w 1 / Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2),
          w 2 / Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)]
      let U : TopologicalSpace.Opens (Fin 7 → ℝ) :=
        ⟨{z | z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≠ 0}, hopen⟩
      let xU : U := ⟨adsQuadric5Val x, hx_mem⟩
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      have hU_sph : ContMDiff 𝓘(ℝ, Fin 7 → ℝ) (𝓡 2) ∞
          (fun z : U ↦ (adsParamInv (mkAdS (adsRetract z.1) (hret_mem z.1 z.2))).1) := by
        refine ContMDiff.codRestrict_sphere (f := fun z : U ↦ sphMap (adsRetract z.1)) ?_
          fun z ↦ (adsParamInv (mkAdS (adsRetract z.1) (hret_mem z.1 z.2))).1.2
        intro z
        have hz_ret := contDiffAt_adsRetract z.2
        have hz_rpos : 0 < adsRetract z.1 0 ^ 2 + adsRetract z.1 1 ^ 2 +
            adsRetract z.1 2 ^ 2 := by
          have h1 := (hret_mem z.1 z.2).2
          have h3 := (hret_mem z.1 z.2).1
          rw [splitOctonionBilin_apply, h3] at h1
          have : adsRetract z.1 0 ^ 2 + adsRetract z.1 1 ^ 2 + adsRetract z.1 2 ^ 2 =
              1 + (adsRetract z.1 4 ^ 2 + adsRetract z.1 5 ^ 2 + adsRetract z.1 6 ^ 2) := by
            linarith
          rw [this]; positivity
        have hz_norm : ContDiffAt ℝ ∞
            (fun w : Fin 7 → ℝ ↦ Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) (adsRetract z.1) :=
          (Real.contDiffAt_sqrt hz_rpos.ne').comp (adsRetract z.1)
            ((((p 0).contDiff.pow 2).add ((p 1).contDiff.pow 2)).add
              ((p 2).contDiff.pow 2)).contDiffAt
        have hz_sph : ContDiffAt ℝ ∞ sphMap (adsRetract z.1) := by
          rw [← (EuclideanSpace.equiv (Fin 3) ℝ).comp_contDiffAt_iff, contDiffAt_pi]
          intro j; fin_cases j
          · exact (p 0).contDiff.contDiffAt.div hz_norm (Real.sqrt_pos.2 hz_rpos).ne'
          · exact (p 1).contDiff.contDiffAt.div hz_norm (Real.sqrt_pos.2 hz_rpos).ne'
          · exact (p 2).contDiff.contDiffAt.div hz_norm (Real.sqrt_pos.2 hz_rpos).ne'
        exact (hz_sph.comp z.1 hz_ret).contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
      have hU_R3 : ContMDiff 𝓘(ℝ, Fin 7 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞
          (fun z : U ↦ (adsParamInv (mkAdS (adsRetract z.1) (hret_mem z.1 z.2))).2) := by
        rw [contMDiff_pi_module_iff]; intro j; fin_cases j
        · exact (p 4).contDiff.contMDiff.comp contMDiff_subtype_val
        · exact (p 5).contDiff.contMDiff.comp contMDiff_subtype_val
        · exact (p 6).contDiff.contMDiff.comp contMDiff_subtype_val
      have hU_tot : ContMDiffAt 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5ModelWithCorners ∞
          (fun z : U ↦ adsQuadric5Homeomorph (mkAdS (adsRetract z.1) (hret_mem z.1 z.2))) xU :=
        (hU_sph.prodMk hU_R3) xU
      have hext := hU_tot.extend_subtypeVal (fun _ ↦ adsQuadric5Homeomorph adsQuadric5Basepoint)
      refine hext.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hx_mem] with z hz
      have heq_ext := Subtype.val_injective.extend_apply
        (fun w : U ↦ adsQuadric5Homeomorph (mkAdS (adsRetract w.1) (hret_mem w.1 w.2)))
        (fun _ ↦ adsQuadric5Homeomorph adsQuadric5Basepoint) ⟨z, hz⟩
      dsimp only [Function.comp_apply, g]
      rw [dite_eq_left_of_eq_true (eq_true hz)]
      exact heq_ext.symm
    have hloc_iff := adsQuadric5Homeomorph.isLocalHomeomorph.contMDiffAt_chartedSpaceComap_iff
      (I := adsQuadric5ModelWithCorners) (I' := 𝓘(ℝ, Fin 7 → ℝ)) (n := ∞) (f := g)
      (z := adsQuadric5Val x)
    exact (hloc_iff.2
      ⟨(adsQuadric5Homeomorph.comp_continuousAt_iff g (adsQuadric5Val x)).mp hcomp.continuousAt,
        hcomp⟩).mdifferentiableAt (by simp)
  have hleft : Function.LeftInverse g adsQuadric5Val := fun y ↦ by
    have hy : adsQuadric5Val y 0 ^ 2 + adsQuadric5Val y 1 ^ 2 + adsQuadric5Val y 2 ^ 2 ≠ 0 := by
      have hpos : 0 < adsQuadric5Val y 0 ^ 2 + adsQuadric5Val y 1 ^ 2 +
          adsQuadric5Val y 2 ^ 2 := by rw [adsQuadric5_pos_sum y]; positivity
      exact hpos.ne'
    dsimp only [g]
    rw [dite_eq_left_of_eq_true (eq_true hy)]; exact Subtype.ext (adsRetract_adsQuadric5Val y)
  exact contMDiff_adsQuadric5Val.isImmersion_of_leftInverse (by simp) hg_diff hleft

/-- Every ambient pushforward `mvfderiv _ adsQuadric5Val x u` has vanishing `ℓ`-component (`3`). -/
@[simp, grind =]
theorem mvfderiv_adsQuadric5Val_three (x : AdSQuadric5)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u 3 = 0 := by
  let p3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 3
  have hc : p3 ∘ adsQuadric5Val = fun _ ↦ (0 : ℝ) := funext fun y ↦ adsQuadric5Val_three y
  have h := p3.mvfderiv_comp_apply (contMDiff_adsQuadric5Val.mdifferentiableAt (by simp)) u
  rw [hc] at h
  have h0 : mvfderiv adsQuadric5ModelWithCorners (fun _ : AdSQuadric5 ↦ (0 : ℝ)) x u = 0 := by
    rw [mvfderiv, mfderiv_const, ContinuousLinearMap.comp_zero, zero_apply]
  exact h.symm.trans h0

/-- Every ambient pushforward `mvfderiv _ adsQuadric5Val x u` is `splitOctonionBilin`-orthogonal
to `e₀ = ℓ`. -/
@[grind =]
theorem splitOctonionBilin_ell_mvfderiv_adsQuadric5Val (x : AdSQuadric5)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    splitOctonionBilin splitOctonionEll
      (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u) = 0 := by
  rw [splitOctonionBilin_ell_left, mvfderiv_adsQuadric5Val_three, neg_zero]

/-- Every ambient pushforward `mvfderiv _ adsQuadric5Val x u` is `splitOctonionBilin`-orthogonal
to the position vector `adsQuadric5Val x`. -/
@[grind =]
theorem splitOctonionBilin_adsQuadric5Val_mvfderiv (x : AdSQuadric5)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    splitOctonionBilin (adsQuadric5Val x)
      (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u) = 0 := by
  let B := splitOctonionBilin.toContinuousBilinearMap
  let diag : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) × (Fin 7 → ℝ) :=
    (ContinuousLinearMap.id ℝ (Fin 7 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin 7 → ℝ))
  let sqMap : (Fin 7 → ℝ) → ℝ := (fun q : (Fin 7 → ℝ) × (Fin 7 → ℝ) ↦ B q.1 q.2) ∘ diag
  have hsq : HasFDerivAt sqMap
      (B.isBoundedBilinearMap.deriv (diag (adsQuadric5Val x)) ∘L diag)
      (adsQuadric5Val x) :=
    HasFDerivAt.comp (adsQuadric5Val x)
      (B.isBoundedBilinearMap.hasFDerivAt (diag (adsQuadric5Val x))) diag.hasFDerivAt
  have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt hsq.differentiableAt
    (contMDiff_adsQuadric5Val.mdifferentiableAt (by simp)) u
  have hconst : sqMap ∘ adsQuadric5Val = fun _ ↦ (1 : ℝ) :=
    funext fun y ↦ splitOctonionBilin_adsQuadric5Val_self y
  rw [hconst, hsq.fderiv] at hcomp
  have h0 : mvfderiv adsQuadric5ModelWithCorners (fun _ : AdSQuadric5 ↦ (1 : ℝ)) x u = 0 := by
    rw [mvfderiv, mfderiv_const, ContinuousLinearMap.comp_zero, zero_apply]
  rw [h0] at hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply, diag] at hcomp
  change 0 = splitOctonionBilin (adsQuadric5Val x)
      (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u) +
    splitOctonionBilin (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)
      (adsQuadric5Val x) at hcomp
  rw [splitOctonionBilin_comm _ (adsQuadric5Val x)] at hcomp
  linarith

/-- Exact characterization of the tangent subspace `range (mvfderiv _ adsQuadric5Val x) =
{e₀, x}⊥` inside `Fin 7 → ℝ` by dimension counting (`5 = 7 - 2`). -/
theorem mem_range_mvfderiv_adsQuadric5Val_iff (x : AdSQuadric5) (w : Fin 7 → ℝ) :
    w ∈ LinearMap.range (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x).toLinearMap ↔
      w 3 = 0 ∧ splitOctonionBilin (adsQuadric5Val x) w = 0 := by
  let L := (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x).toLinearMap
  let W : Submodule ℝ (Fin 7 → ℝ) :=
    { carrier := {w | w 3 = 0 ∧ splitOctonionBilin (adsQuadric5Val x) w = 0}
      add_mem' := fun ⟨h1, h2⟩ ⟨k1, k2⟩ ↦ ⟨by simp [h1, k1], by simp [map_add, h2, k2]⟩
      zero_mem' := ⟨rfl, by simp⟩
      smul_mem' := fun c _ ⟨h1, h2⟩ ↦ ⟨by simp [h1], by simp [map_smul, h2]⟩ }
  have hle : LinearMap.range L ≤ W := by
    rintro _ ⟨u, rfl⟩
    exact ⟨mvfderiv_adsQuadric5Val_three x u, splitOctonionBilin_adsQuadric5Val_mvfderiv x u⟩
  suffices LinearMap.range L = W by exact SetLike.ext_iff.1 this w
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hinj : Function.Injective L :=
    TauCeti.injective_mvfderiv_iff.2 (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) x)
  have hrankL : Module.finrank ℝ (LinearMap.range L) = 5 := by
    rw [LinearMap.finrank_range_of_inj hinj]
    exact finrank_adsQuadric5Model
  let φ : (Fin 7 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    LinearMap.prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 3).toLinearMap
      (splitOctonionBilin (adsQuadric5Val x))
  have hker : LinearMap.ker φ = W := by ext z; simp [φ, W]
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, b⟩
    refine ⟨a • splitOctonionEll + b • adsQuadric5Val x, ?_⟩
    ext
    · change (a • splitOctonionEll + b • adsQuadric5Val x) 3 = a
      simp
    · change splitOctonionBilin (adsQuadric5Val x)
          (a • splitOctonionEll + b • adsQuadric5Val x) = b
      rw [map_add, map_smul, map_smul, splitOctonionBilin_comm _ splitOctonionEll,
        splitOctonionBilin_ell_adsQuadric5Val, splitOctonionBilin_adsQuadric5Val_self]
      simp
  have hrankW : Module.finrank ℝ W = 5 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
      Module.finrank_pi (R := ℝ), Fintype.card_fin, hker] at hnull
    omega
  rw [hrankL, hrankW]

end Manifold
