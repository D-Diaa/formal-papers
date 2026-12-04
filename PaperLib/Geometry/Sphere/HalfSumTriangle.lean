module

public import PaperLib.Geometry.Sphere.LambertQuad
public import PaperLib.Geometry.Sphere.Triangle

/-!
# Half-Sum Spherical Triangles and the Lambert Diagonal Pythagorean Law

Following Dickinson and Salmassi (*The College Mathematics Journal* 39(1):24–33, 2008), a
nondegenerate spherical triangle $(A, B, C)$ is a **half-sum** (or "right" right) spherical
triangle at apex $B$ when its interior spherical angle at $B$ equals the sum of the interior
spherical angles at $A$ and $C$:
$$\angle_B^S(A, C) = \angle_A^S(C, B) + \angle_C^S(B, A).$$
Equivalently, $\angle_B^S(A, C) = \pi / 2 + \Omega / 2$, where $\Omega$ is the spherical excess.

This module develops:
- **General half-sum spherical triangles** on the unit sphere `Metric.sphere (0 : E) 1` of any real
  inner product space $E$: `InnerProductGeometry.IsHalfSumSphericalTriangle`, symmetry in the outer
  vertices (`InnerProductGeometry.IsHalfSumSphericalTriangle.symm`), and the spherical-excess
  relation $\Omega = 2\angle_B^S(A, C) - \pi$
  (`InnerProductGeometry.IsHalfSumSphericalTriangle.sphericalExcess_eq`).
- **Dickinson–Salmassi spherical Pythagorean theorem on $S^2 \subset \mathbb{R}^3$**: for any
  linearly independent triple $(A, B, C)$ on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`,
  $(A, B, C)$ is a half-sum spherical triangle at $B$ if and only if
  $$1 + \langle A, C \rangle = \langle A, B \rangle + \langle B, C \rangle,$$
  equivalently $\sin^2(d_S(A, C) / 2) = \sin^2(d_S(A, B) / 2) + \sin^2(d_S(B, C) / 2)$, and
  equivalently the ambient Euclidean chord triangle satisfies $\|A - C\|^2 = \|A - B\|^2 +
  \|B - C\|^2$.
- **Lambert quadrilateral diagonal Pythagorean law and quadruple-reflection bridge on $S^2$**:
  every spherical Lambert quadrilateral $(A, B, C, D)$ on $S^2$ (with right angles at $A, B, C$)
  satisfies $\langle B, D \rangle^2 = \langle A, D \rangle^2 + \langle C, D \rangle^2 - 1$, i.e.,
  $$\sin^2 d_S(B, D) = \sin^2 d_S(A, D) + \sin^2 d_S(C, D).$$
  Reflecting $D$ across the great circle $BC$ (`InnerProductGeometry.lambertReflectBC`) and across
  the corner $B$ (`InnerProductGeometry.lambertReflectCenter`) produces a spherical triangle on
  $S^2$ that is linearly independent and half-sum if and only if $\langle B, D \rangle \neq 0$,
  together with concrete positive ($a = x = \pi / 6$, with rational cosines $3/5, 3/5, 1/5$) and
  negative (standard octant equilateral right triangle) witnesses.

## Main declarations

- `InnerProductGeometry.IsHalfSumSphericalTriangle`,
  `InnerProductGeometry.isHalfSumSphericalTriangle_def`,
  `InnerProductGeometry.isHalfSumSphericalTriangle_iff`,
  `InnerProductGeometry.IsHalfSumSphericalTriangle.symm`,
  `InnerProductGeometry.IsHalfSumSphericalTriangle.sphericalExcess_eq`,
  `InnerProductGeometry.IsHalfSumSphericalTriangle.pi_div_two_lt_sphericalAngle`: half-sum
  spherical triangle predicate, symmetry, excess identity, and strict obtuseness on $S^2$.
- `InnerProductGeometry.isHalfSumSphericalTriangle_iff_one_add_inner_eq`,
  `InnerProductGeometry.isHalfSumSphericalTriangle_iff_sin_half_angle_sq`,
  `InnerProductGeometry.isHalfSumSphericalTriangle_iff_norm_sub_sq`: Dickinson–Salmassi inner-
  product, half-angle sine-squared, and Euclidean chord Pythagorean characterizations on $S^2$.
- `InnerProductGeometry.IsSphericalLambertQuad.inner_diag_sq_eq`,
  `InnerProductGeometry.IsSphericalLambertQuad.sin_angle_diag_sq_eq_add`: diagonal Pythagorean law
  for spherical Lambert quadrilaterals on $S^2$.
- `InnerProductGeometry.lambertReflectBC`, `InnerProductGeometry.lambertReflectCenter`,
  `InnerProductGeometry.one_add_inner_lambertReflectCenter_eq`,
  `InnerProductGeometry.IsSphericalLambertQuad.tripleProd_lambertReflect_sq`,
  `InnerProductGeometry.IsSphericalLambertQuad.linearIndependent_lambertReflect_iff`,
  `InnerProductGeometry.isHalfSumSphericalTriangle_lambertReflect_iff`,
  `InnerProductGeometry.isHalfSumSphericalTriangle_lambertReflect_model`: quadruple-reflection
  operators and exact equivalence with half-sum spherical triangles on $S^2$.
- `InnerProductGeometry.isHalfSumSphericalTriangle_pi_div_six`,
  `InnerProductGeometry.exists_isHalfSumSphericalTriangle_witness`,
  `InnerProductGeometry.not_isHalfSumSphericalTriangle_octant_witness`: concrete positive and
  negative witnesses on $S^2$.
-/

public section

open Real Set
open scoped RealInnerProductSpace

namespace InnerProductGeometry

/-! ### 1. Half-sum spherical triangles on a general unit sphere -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A triple `(A, B, C)` of points on `Metric.sphere (0 : E) 1` is a **half-sum spherical triangle**
at apex `B` (in the sense of Dickinson and Salmassi) if all three edges are nondegenerate
(`|⟪u, v⟫| < 1`) and the spherical angle at `B` equals the sum of the spherical angles at `A`
and `C`. -/
def IsHalfSumSphericalTriangle (A B C : Metric.sphere (0 : E) 1) : Prop :=
  |inner ℝ A.1 B.1| < 1 ∧ |inner ℝ B.1 C.1| < 1 ∧ |inner ℝ C.1 A.1| < 1 ∧
  sphericalAngle A B C = sphericalAngle C A B + sphericalAngle B C A

/-- Definitional unfolding of `InnerProductGeometry.IsHalfSumSphericalTriangle`. -/
theorem isHalfSumSphericalTriangle_def (A B C : Metric.sphere (0 : E) 1) :
    IsHalfSumSphericalTriangle A B C =
      (|inner ℝ A.1 B.1| < 1 ∧ |inner ℝ B.1 C.1| < 1 ∧ |inner ℝ C.1 A.1| < 1 ∧
        sphericalAngle A B C = sphericalAngle C A B + sphericalAngle B C A) := by rfl

@[simp, grind =]
theorem isHalfSumSphericalTriangle_iff {A B C : Metric.sphere (0 : E) 1} :
    IsHalfSumSphericalTriangle A B C ↔
      |inner ℝ A.1 B.1| < 1 ∧ |inner ℝ B.1 C.1| < 1 ∧ |inner ℝ C.1 A.1| < 1 ∧
      sphericalAngle A B C = sphericalAngle C A B + sphericalAngle B C A := by rfl

/-- Swapping the outer vertices `A` and `C` preserves
`InnerProductGeometry.IsHalfSumSphericalTriangle`. -/
theorem IsHalfSumSphericalTriangle.symm {A B C : Metric.sphere (0 : E) 1}
    (h : IsHalfSumSphericalTriangle A B C) : IsHalfSumSphericalTriangle C B A := by
  obtain ⟨hab, hbc, hca, hang⟩ := isHalfSumSphericalTriangle_iff.mp h
  refine isHalfSumSphericalTriangle_iff.mpr
    ⟨by rwa [real_inner_comm], by rwa [real_inner_comm], by rwa [real_inner_comm], ?_⟩
  rw [sphericalAngle_comm C B A, sphericalAngle_comm A C B, sphericalAngle_comm B A C, add_comm]
  exact hang

/-- In a half-sum spherical triangle `(A, B, C)` at apex `B`, the spherical excess satisfies
`sphericalExcess A B C = 2 * sphericalAngle A B C - π`. -/
theorem IsHalfSumSphericalTriangle.sphericalExcess_eq {A B C : Metric.sphere (0 : E) 1}
    (h : IsHalfSumSphericalTriangle A B C) :
    sphericalExcess A B C = 2 * sphericalAngle A B C - π := by
  have hang := (isHalfSumSphericalTriangle_iff.mp h).2.2.2
  rw [sphericalExcess_def, sphericalAngle_comm B A C, sphericalAngle_comm C B A,
    sphericalAngle_comm A C B]
  linarith

/-- Householder reflection of `D` on `Metric.sphere (0 : E) 1` across the great subsphere
orthogonal to the tangent projection `A.1 - ⟪B.1, A.1⟫ • B.1` of `A` at `B` (which on $S^2$
is the great circle through `B` and `C` of a spherical Lambert quadrilateral `(A, B, C, D)`). -/
noncomputable def lambertReflectBC (A B D : Metric.sphere (0 : E) 1) : Metric.sphere (0 : E) 1 :=
  let u : E := A.1 - inner ℝ B.1 A.1 • B.1
  ⟨D.1 - (2 * inner ℝ D.1 u / ‖u‖ ^ 2) • u, by
    have hD : ‖D.1‖ = 1 := mem_sphere_zero_iff_norm.mp D.2
    have hsq : ‖D.1 - (2 * inner ℝ D.1 u / ‖u‖ ^ 2) • u‖ ^ 2 = 1 := by
      by_cases hu : u = 0
      · simp [hu, hD]
      · have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, hD]
        field_simp [hu2]
        ring
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (D.1 - (2 * inner ℝ D.1 u / ‖u‖ ^ 2) • u)]⟩

@[simp, grind =]
theorem lambertReflectBC_coe (A B D : Metric.sphere (0 : E) 1) :
    (lambertReflectBC A B D : E) =
      D.1 - (2 * inner ℝ D.1 (A.1 - inner ℝ B.1 A.1 • B.1) /
        ‖A.1 - inner ℝ B.1 A.1 • B.1‖ ^ 2) • (A.1 - inner ℝ B.1 A.1 • B.1) := by rfl

/-- Spherical point reflection (`180°` geodesic rotation) of `D` across `B` on
`Metric.sphere (0 : E) 1`, given by `(2 * ⟪B, D⟫) • B - D`. -/
noncomputable def lambertReflectCenter (B D : Metric.sphere (0 : E) 1) :
    Metric.sphere (0 : E) 1 :=
  ⟨(2 * inner ℝ B.1 D.1) • B.1 - D.1, by
    have hB : ‖B.1‖ = 1 := mem_sphere_zero_iff_norm.mp B.2
    have hD : ‖D.1‖ = 1 := mem_sphere_zero_iff_norm.mp D.2
    have hsq : ‖(2 * inner ℝ B.1 D.1) • B.1 - D.1‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left, hB, hD]
      ring
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg ((2 * inner ℝ B.1 D.1) • B.1 - D.1)]⟩

@[simp, grind =]
theorem lambertReflectCenter_coe (B D : Metric.sphere (0 : E) 1) :
    (lambertReflectCenter B D : E) = (2 * inner ℝ B.1 D.1) • B.1 - D.1 := by rfl

/-- Inner product of `D` with its spherical point reflection across `B`:
`⟪D, lambertReflectCenter B D⟫ = 2 * ⟪B, D⟫ ^ 2 - 1`. -/
theorem inner_lambertReflectCenter (B D : Metric.sphere (0 : E) 1) :
    inner ℝ D.1 (lambertReflectCenter B D).1 = 2 * inner ℝ B.1 D.1 ^ 2 - 1 := by
  have hD : ‖D.1‖ = 1 := mem_sphere_zero_iff_norm.mp D.2
  rw [lambertReflectCenter_coe, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hD, real_inner_comm B.1 D.1]
  ring

/-- Universal half-sum inner-product relation for `lambertReflectBC` and `lambertReflectCenter` on
`Metric.sphere (0 : E) 1`:
`1 + ⟪D, lambertReflectCenter B D⟫ = ⟪D, lambertReflectBC A B D⟫ + ⟪lambertReflectBC A B D,
lambertReflectCenter B D⟫`. -/
theorem one_add_inner_lambertReflectCenter_eq (A B D : Metric.sphere (0 : E) 1) :
    1 + inner ℝ D.1 (lambertReflectCenter B D).1 =
      inner ℝ D.1 (lambertReflectBC A B D).1 +
        inner ℝ (lambertReflectBC A B D).1 (lambertReflectCenter B D).1 := by
  have hB : ‖B.1‖ = 1 := mem_sphere_zero_iff_norm.mp B.2
  have hBu : inner ℝ B.1 (A.1 - inner ℝ B.1 A.1 • B.1) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hB]
    ring
  have hBD₁ : inner ℝ B.1 (lambertReflectBC A B D).1 = inner ℝ B.1 D.1 := by
    rw [lambertReflectBC_coe, inner_sub_right, real_inner_smul_right, hBu, mul_zero, sub_zero]
  rw [inner_lambertReflectCenter, lambertReflectCenter_coe, inner_sub_right,
    real_inner_smul_right, real_inner_comm B.1 (lambertReflectBC A B D).1, hBD₁,
    real_inner_comm D.1 (lambertReflectBC A B D).1]
  ring

end General

/-! ### 2. Dickinson–Salmassi spherical Pythagorean theorem on $S^2 \subset \mathbb{R}^3$ -/

section DickinsonSalmassi

private lemma norm_sphere_three (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖u.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.2

private lemma inner_eq_cos_angle_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Metric.sphere (0 : E) 1) : inner ℝ u.1 v.1 = cos (angle u.1 v.1) := by
  rw [cos_angle, mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp v.2,
    one_mul, div_one]

private lemma sin_half_sq_eq (θ : ℝ) : sin (θ / 2) ^ 2 = (1 - cos θ) / 2 := by
  have h := cos_two_mul' (θ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  linarith [sin_sq_add_cos_sq (θ / 2)]

private lemma abs_inner_lt_one_of_li2 {X Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hXY : LinearIndependent ℝ ![X.1, Y.1]) : |inner ℝ X.1 Y.1| < 1 := by
  have hcr : X.1.cross Y.1 ≠ 0 := EuclideanSpace.cross_ne_zero_iff_linearIndependent.mpr hXY
  have hpos : 0 < ‖X.1.cross Y.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hcr)
  rw [EuclideanSpace.norm_sq_cross, norm_sphere_three X, norm_sphere_three Y] at hpos
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma edges_nondeg_of_linearIndependent
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) :
    |inner ℝ A.1 B.1| < 1 ∧ |inner ℝ B.1 C.1| < 1 ∧ |inner ℝ C.1 A.1| < 1 := by
  have hcomp : ∀ f : Fin 2 → Fin 3, Function.Injective f →
      LinearIndependent ℝ (![A.1, B.1, C.1] ∘ f) := fun f hf ↦ hli.comp f hf
  refine ⟨abs_inner_lt_one_of_li2 ?_, abs_inner_lt_one_of_li2 ?_, abs_inner_lt_one_of_li2 ?_⟩
  · convert hcomp ![0, 1] (by decide) using 1; ext i; fin_cases i <;> rfl
  · convert hcomp ![1, 2] (by decide) using 1; ext i; fin_cases i <;> rfl
  · convert hcomp ![2, 0] (by decide) using 1; ext i; fin_cases i <;> rfl

/-- Every nondegenerate half-sum spherical triangle on $S^2$ has strictly obtuse apex angle
$\angle_B^S(A, C) > \pi / 2$. -/
theorem IsHalfSumSphericalTriangle.pi_div_two_lt_sphericalAngle
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1])
    (h : IsHalfSumSphericalTriangle A B C) :
    π / 2 < sphericalAngle A B C := by
  have hpos := sphericalExcess_pos hli
  rw [h.sphericalExcess_eq] at hpos
  linarith

private lemma sin_angle_pos_of_abs_inner_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : Metric.sphere (0 : E) 1} (huv : |inner ℝ u.1 v.1| < 1) :
    0 < sin (angle u.1 v.1) := by
  have hc := inner_eq_cos_angle_sphere u v
  have hsq : cos (angle u.1 v.1) ^ 2 < 1 := by
    rw [← hc]; nlinarith [sq_abs (inner ℝ u.1 v.1), abs_nonneg (inner ℝ u.1 v.1)]
  have hs2 : 0 < sin (angle u.1 v.1) ^ 2 := by linarith [sin_sq_add_cos_sq (angle u.1 v.1)]
  nlinarith [sin_angle_nonneg u.1 v.1]

private lemma sphericalAngle_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v w : Metric.sphere (0 : E) 1} (hs : 0 < sin (sphericalAngle u v w)) :
    0 < sphericalAngle u v w ∧ sphericalAngle u v w < π := by
  have h0 : 0 ≤ sphericalAngle u v w := by rw [sphericalAngle_def]; exact angle_nonneg _ _
  have hle : sphericalAngle u v w ≤ π := by rw [sphericalAngle_def]; exact angle_le_pi _ _
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [← h, sin_zero] at hs; linarith
    · exact h
  · rcases eq_or_lt_of_le hle with h | h
    · rw [h, sin_pi] at hs; linarith
    · exact h

private lemma cos_half_angle_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X Y : Metric.sphere (0 : E) 1} (hs : 0 < sin (angle X.1 Y.1)) :
    0 < cos (angle X.1 Y.1 / 2) := by
  have h0 := angle_nonneg X.1 Y.1
  have hlt : angle X.1 Y.1 < π := by
    rcases eq_or_lt_of_le (angle_le_pi X.1 Y.1) with h | h
    · rw [h, sin_pi] at hs; linarith
    · exact h
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

private lemma halfSum_key_identity
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hδ : 0 < EuclideanSpace.tripleProd A.1 B.1 C.1) :
    0 < sphericalAngle C A B ∧ sphericalAngle C A B < π ∧
    0 < sphericalAngle A B C ∧ sphericalAngle A B C < π ∧
    0 < sphericalAngle B C A ∧ sphericalAngle B C A < π ∧
    sin (angle B.1 C.1) * sin (angle A.1 C.1) ^ 2 * sin (angle A.1 B.1) *
      (cos (sphericalAngle C A B + sphericalAngle B C A) - cos (sphericalAngle A B C)) =
      (1 - inner ℝ A.1 C.1) *
        ((inner ℝ B.1 C.1 + inner ℝ A.1 B.1) ^ 2 - (1 + inner ℝ A.1 C.1) ^ 2) := by
  have hli : LinearIndependent ℝ ![A.1, B.1, C.1] :=
    EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp hδ.ne'
  obtain ⟨hab, hbc, hca⟩ := edges_nondeg_of_linearIndependent hli
  have hac : |inner ℝ A.1 C.1| < 1 := by rwa [real_inner_comm]
  set a := angle B.1 C.1
  set b := angle A.1 C.1
  set c := angle A.1 B.1
  set α := sphericalAngle C A B
  set β := sphericalAngle A B C
  set γ := sphericalAngle B C A
  set p := inner ℝ B.1 C.1
  set q := inner ℝ A.1 C.1
  set r := inner ℝ A.1 B.1
  set δ := EuclideanSpace.tripleProd A.1 B.1 C.1
  have hp : p = cos a := inner_eq_cos_angle_sphere B C
  have hq : q = cos b := inner_eq_cos_angle_sphere A C
  have hr : r = cos c := inner_eq_cos_angle_sphere A B
  have hsa : 0 < sin a := sin_angle_pos_of_abs_inner_lt_one hbc
  have hsb : 0 < sin b := sin_angle_pos_of_abs_inner_lt_one hac
  have hsc : 0 < sin c := sin_angle_pos_of_abs_inner_lt_one hab
  have hlaws := spherical_law_of_cosines A.1 B.1 C.1 (norm_sphere_three A) (norm_sphere_three B)
    (norm_sphere_three C) hli a b c α β γ rfl rfl rfl
    ((sphericalAngle_comm C A B).trans (sphericalAngle_def B A C))
    (sphericalAngle_def A B C)
    ((sphericalAngle_comm B C A).trans (sphericalAngle_def A C B))
  obtain ⟨hl1, hl2, hl3, _⟩ := hlaws
  rw [← hp, ← hq, ← hr] at hl1 hl2 hl3
  have hδ2 : δ ^ 2 = 1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2 := by
    have h := EuclideanSpace.tripleProd_sq_of_norm_one (norm_sphere_three A)
      (norm_sphere_three B) (norm_sphere_three C)
    rwa [real_inner_comm A.1 C.1] at h
  have hsin_prod : ∀ x y z sx sy cθ sθ : ℝ,
      sx ^ 2 + x ^ 2 = 1 → sy ^ 2 + y ^ 2 = 1 → sθ ^ 2 + cθ ^ 2 = 1 →
      0 < sx → 0 < sy → 0 ≤ sθ → z = x * y + sx * sy * cθ →
      δ ^ 2 = 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 →
      sx * sy * sθ = δ := by
    intro x y z sx sy cθ sθ hx hy hθ hsx hsy hsθ hl hD
    have hsq : (sx * sy * sθ) ^ 2 = δ ^ 2 := by
      linear_combination -hD + (1 - y ^ 2) * hx + sx ^ 2 * hy + sx ^ 2 * sy ^ 2 * hθ +
        (z - x * y + sx * sy * cθ) * hl
    have hnn : 0 ≤ sx * sy * sθ := by positivity
    nlinarith only [hsq, hnn, hδ]
  have hsnn : ∀ u v w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      0 ≤ sin (sphericalAngle u v w) := fun u v w ↦ by
    rw [sphericalAngle_def]; exact sin_angle_nonneg _ _
  have hsα : sin b * sin c * sin α = δ :=
    hsin_prod q r p (sin b) (sin c) (cos α) (sin α)
      (by rw [hq]; exact sin_sq_add_cos_sq b) (by rw [hr]; exact sin_sq_add_cos_sq c)
      (sin_sq_add_cos_sq α) hsb hsc (hsnn C A B) hl1 (by linarith only [hδ2])
  have hsβ : sin a * sin c * sin β = δ :=
    hsin_prod p r q (sin a) (sin c) (cos β) (sin β)
      (by rw [hp]; exact sin_sq_add_cos_sq a) (by rw [hr]; exact sin_sq_add_cos_sq c)
      (sin_sq_add_cos_sq β) hsa hsc (hsnn A B C) hl2 (by linarith only [hδ2])
  have hsγ : sin a * sin b * sin γ = δ :=
    hsin_prod p q r (sin a) (sin b) (cos γ) (sin γ)
      (by rw [hp]; exact sin_sq_add_cos_sq a) (by rw [hq]; exact sin_sq_add_cos_sq b)
      (sin_sq_add_cos_sq γ) hsa hsb (hsnn B C A) hl3 (by linarith only [hδ2])
  obtain ⟨hα_pos, hα_lt⟩ := sphericalAngle_bounds (u := C) (v := A) (w := B)
    (pos_of_mul_pos_right (by linarith only [hsα, hδ] : 0 < sin b * sin c * sin α) (by positivity))
  obtain ⟨hβ_pos, hβ_lt⟩ := sphericalAngle_bounds (u := A) (v := B) (w := C)
    (pos_of_mul_pos_right (by linarith only [hsβ, hδ] : 0 < sin a * sin c * sin β) (by positivity))
  obtain ⟨hγ_pos, hγ_lt⟩ := sphericalAngle_bounds (u := B) (v := C) (w := A)
    (pos_of_mul_pos_right (by linarith only [hsγ, hδ] : 0 < sin a * sin b * sin γ) (by positivity))
  refine ⟨hα_pos, hα_lt, hβ_pos, hβ_lt, hγ_pos, hγ_lt, ?_⟩
  have hb2 : sin b ^ 2 = 1 - q ^ 2 := by rw [hq]; linarith only [sin_sq_add_cos_sq b]
  have t1 : (sin b * sin c * cos α) * (sin a * sin b * cos γ) = (p - q * r) * (r - p * q) := by
    linear_combination -(r - p * q) * hl1 - (sin b * sin c * cos α) * hl3
  have t2 : (sin b * sin c * sin α) * (sin a * sin b * sin γ) = δ ^ 2 := by rw [hsα, hsγ, sq]
  have t3 : sin b ^ 2 * (sin a * sin c * cos β) = (1 - q ^ 2) * (q - p * r) := by
    rw [hb2]; linear_combination -(1 - q ^ 2) * hl2
  rw [cos_add]
  linear_combination t1 - t2 - t3 - hδ2

private lemma halfSum_angle_iff_of_tripleProd_pos
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hδ : 0 < EuclideanSpace.tripleProd A.1 B.1 C.1) :
    sphericalAngle A B C = sphericalAngle C A B + sphericalAngle B C A ↔
      1 + inner ℝ A.1 C.1 = inner ℝ A.1 B.1 + inner ℝ B.1 C.1 := by
  have hli : LinearIndependent ℝ ![A.1, B.1, C.1] :=
    EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp hδ.ne'
  obtain ⟨hab, hbc, hca⟩ := edges_nondeg_of_linearIndependent hli
  have hac : |inner ℝ A.1 C.1| < 1 := by rwa [real_inner_comm]
  obtain ⟨hα_pos, hα_lt, hβ_pos, hβ_lt, hγ_pos, hγ_lt, hkey⟩ := halfSum_key_identity hδ
  have hsa : 0 < sin (angle B.1 C.1) := sin_angle_pos_of_abs_inner_lt_one hbc
  have hsb : 0 < sin (angle A.1 C.1) := sin_angle_pos_of_abs_inner_lt_one hac
  have hsc : 0 < sin (angle A.1 B.1) := sin_angle_pos_of_abs_inner_lt_one hab
  obtain ⟨hq_gt, hq_lt⟩ := abs_lt.mp hac
  refine ⟨fun hβ_eq ↦ ?_, fun hsum_eq ↦ ?_⟩
  · rw [← hβ_eq, sub_self, mul_zero] at hkey
    have hsq_eq : (inner ℝ B.1 C.1 + inner ℝ A.1 B.1) ^ 2 = (1 + inner ℝ A.1 C.1) ^ 2 := by
      nlinarith only [hq_lt, hkey]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
    · linarith only [heq]
    · exfalso
      have hzero : 1 + ⟪B.1, C.1⟫ + ⟪C.1, A.1⟫ + ⟪A.1, B.1⟫ = 0 := by
        rw [real_inner_comm A.1 C.1]; linarith only [hneg]
      have hΩ := sphericalExcess_eq_pi_of_sum_eq_zero hli hzero
      rw [sphericalExcess_def, sphericalAngle_comm B A C, sphericalAngle_comm C B A,
        sphericalAngle_comm A C B] at hΩ
      linarith only [hΩ, hβ_eq, hβ_lt]
  · have hcos_eq : cos (sphericalAngle C A B + sphericalAngle B C A) =
        cos (sphericalAngle A B C) := by
      have hrhs : (1 - inner ℝ A.1 C.1) *
          ((inner ℝ B.1 C.1 + inner ℝ A.1 B.1) ^ 2 - (1 + inner ℝ A.1 C.1) ^ 2) = 0 := by
        rw [show inner ℝ B.1 C.1 + inner ℝ A.1 B.1 = 1 + inner ℝ A.1 C.1 by
          linarith only [hsum_eq], sub_self, mul_zero]
      have hfac : 0 < sin (angle B.1 C.1) * sin (angle A.1 C.1) ^ 2 * sin (angle A.1 B.1) := by
        positivity
      nlinarith only [hkey, hrhs, hfac]
    have hca2 : 0 < cos (angle B.1 C.1 / 2) := cos_half_angle_pos hsa
    have hcb2 : 0 < cos (angle C.1 A.1 / 2) :=
      cos_half_angle_pos (by rwa [angle_comm C.1 A.1])
    have hcc2 : 0 < cos (angle A.1 B.1 / 2) := cos_half_angle_pos hsc
    have hcosΩ_pos : 0 < cos (sphericalExcess A B C / 2) := by
      rw [cos_sphericalExcess_div_two hli]
      have hnum : 0 < 1 + ⟪B.1, C.1⟫ + ⟪C.1, A.1⟫ + ⟪A.1, B.1⟫ := by
        rw [real_inner_comm A.1 C.1]; linarith only [hsum_eq, hq_gt]
      exact div_pos hnum (by positivity)
    have hΩ_lt_pi : sphericalExcess A B C < π := by
      by_contra hge
      push Not at hge
      have hlt2 := sphericalExcess_lt_two_pi hli
      have h1 : π / 2 ≤ sphericalExcess A B C / 2 :=
        div_le_div_of_nonneg_right hge zero_le_two
      have h2 : sphericalExcess A B C / 2 ≤ π + π / 2 := by
        have h3 : sphericalExcess A B C / 2 ≤ π := by
          simpa using div_le_div_of_nonneg_right hlt2.le zero_le_two
        exact h3.trans (le_add_of_nonneg_right (by positivity))
      have hle0 := cos_nonpos_of_pi_div_two_le_of_le h1 h2
      linarith only [hcosΩ_pos, hle0]
    have hsum_lt : sphericalAngle C A B + sphericalAngle A B C + sphericalAngle B C A < 2 * π := by
      rw [sphericalExcess_def, sphericalAngle_comm B A C, sphericalAngle_comm C B A,
        sphericalAngle_comm A C B] at hΩ_lt_pi
      linarith only [hΩ_lt_pi]
    by_cases hle : sphericalAngle C A B + sphericalAngle B C A ≤ π
    · exact (injOn_cos ⟨by linarith only [hα_pos, hγ_pos], hle⟩
        ⟨by linarith only [hβ_pos], by linarith only [hβ_lt]⟩ hcos_eq).symm
    · push Not at hle
      exfalso
      have hcos2 : cos (2 * π - (sphericalAngle C A B + sphericalAngle B C A)) =
          cos (sphericalAngle A B C) := by rw [cos_two_pi_sub, hcos_eq]
      have heq2 := injOn_cos ⟨by linarith only [hα_lt, hγ_lt], by linarith only [hle]⟩
        ⟨by linarith only [hβ_pos], by linarith only [hβ_lt]⟩ hcos2
      linarith only [heq2, hsum_lt]

/-- **Dickinson–Salmassi Spherical Pythagorean Theorem (Inner-Product Form)**: for any linearly
independent triple `(A, B, C)` on $S^2$, `(A, B, C)` is a half-sum spherical triangle at apex `B`
if and only if `1 + ⟪A, C⟫ = ⟪A, B⟫ + ⟪B, C⟫`. -/
theorem isHalfSumSphericalTriangle_iff_one_add_inner_eq
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) :
    IsHalfSumSphericalTriangle A B C ↔
      1 + inner ℝ A.1 C.1 = inner ℝ A.1 B.1 + inner ℝ B.1 C.1 := by
  obtain ⟨hab, hbc, hca⟩ := edges_nondeg_of_linearIndependent hli
  rw [isHalfSumSphericalTriangle_iff, and_iff_right hab, and_iff_right hbc, and_iff_right hca]
  rcases lt_or_gt_of_ne (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli) with
    hneg | hpos
  · have hpos' : 0 < EuclideanSpace.tripleProd C.1 B.1 A.1 := by
      rw [EuclideanSpace.tripleProd_cyclic C.1 B.1 A.1,
        EuclideanSpace.tripleProd_cyclic B.1 A.1 C.1,
        EuclideanSpace.tripleProd_swap_last A.1 B.1 C.1]
      linarith
    have h := halfSum_angle_iff_of_tripleProd_pos hpos'
    rw [sphericalAngle_comm C B A, sphericalAngle_comm A C B, sphericalAngle_comm B A C,
      real_inner_comm A.1 C.1, real_inner_comm B.1 C.1, real_inner_comm A.1 B.1] at h
    constructor <;> intro hh
    · linarith [h.mp (by linarith)]
    · linarith [h.mpr (by linarith)]
  · exact halfSum_angle_iff_of_tripleProd_pos hpos

/-- **Dickinson–Salmassi Preferred Spherical Pythagorean Theorem (Half-Angle Sine Form)**: for any
linearly independent triple `(A, B, C)` on $S^2$, `(A, B, C)` is a half-sum spherical triangle at
apex `B` if and only if
`sin (angle A C / 2) ^ 2 = sin (angle A B / 2) ^ 2 + sin (angle B C / 2) ^ 2`. -/
theorem isHalfSumSphericalTriangle_iff_sin_half_angle_sq
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) :
    IsHalfSumSphericalTriangle A B C ↔
      Real.sin (angle A.1 C.1 / 2) ^ 2 =
        Real.sin (angle A.1 B.1 / 2) ^ 2 + Real.sin (angle B.1 C.1 / 2) ^ 2 := by
  rw [isHalfSumSphericalTriangle_iff_one_add_inner_eq hli, sin_half_sq_eq, sin_half_sq_eq,
    sin_half_sq_eq, ← inner_eq_cos_angle_sphere A C, ← inner_eq_cos_angle_sphere A B,
    ← inner_eq_cos_angle_sphere B C]
  constructor <;> intro h <;> linarith

/-- **Euclidean Chord Pythagorean Characterization**: a linearly independent spherical triangle
`(A, B, C)` on $S^2$ is a half-sum spherical triangle at `B` if and only if its ambient Euclidean
chord triangle in $\mathbb{R}^3$ satisfies the classical Pythagorean relation
`‖A - C‖ ^ 2 = ‖A - B‖ ^ 2 + ‖B - C‖ ^ 2`. -/
theorem isHalfSumSphericalTriangle_iff_norm_sub_sq
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) :
    IsHalfSumSphericalTriangle A B C ↔
      ‖A.1 - C.1‖ ^ 2 = ‖A.1 - B.1‖ ^ 2 + ‖B.1 - C.1‖ ^ 2 := by
  rw [isHalfSumSphericalTriangle_iff_one_add_inner_eq hli, norm_sub_sq_real, norm_sub_sq_real,
    norm_sub_sq_real, norm_sphere_three A, norm_sphere_three B, norm_sphere_three C]
  constructor <;> intro h <;> linarith

end DickinsonSalmassi

/-! ### 3. Lambert quadrilateral diagonal Pythagorean law and quadruple-reflection bridge -/

section LambertBridge

private lemma eq_zero_of_ortho_three {u₁ u₂ u₃ w : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : ‖u₃‖ = 1)
    (h12 : inner ℝ u₁ u₂ = 0) (h13 : inner ℝ u₁ u₃ = 0) (h23 : inner ℝ u₂ u₃ = 0)
    (hw1 : inner ℝ w u₁ = 0) (hw2 : inner ℝ w u₂ = 0) (hw3 : inner ℝ w u₃ = 0) :
    w = 0 := by
  have hc1 : (u₁.cross u₂).cross u₃ = 0 := by
    simp [EuclideanSpace.cross_cross_left, h13, h23]
  have hc2 : u₃.cross (u₁.cross u₂) = 0 := by
    rw [EuclideanSpace.cross_anticomm, hc1, neg_zero]
  have hc0 : u₃.cross 0 = 0 := by
    simpa using EuclideanSpace.cross_smul_right 0 u₃ u₃
  have hcol : u₁.cross u₂ = inner ℝ u₃ (u₁.cross u₂) • u₃ := by
    have h := EuclideanSpace.cross_cross_right u₃ u₃ (u₁.cross u₂)
    rw [hc2, hc0, real_inner_self_eq_norm_sq, hu₃, one_pow, one_smul] at h
    exact (eq_of_sub_eq_zero h.symm).symm
  have hwc : inner ℝ w (u₁.cross u₂) = 0 := by
    rw [hcol, real_inner_smul_right, hw3, mul_zero]
  have hwcr : w.cross (u₁.cross u₂) = 0 := by
    simp [EuclideanSpace.cross_cross_right, hw2, hw1]
  have hnsq := EuclideanSpace.norm_sq_cross w (u₁.cross u₂)
  rw [hwcr, norm_zero, zero_pow two_ne_zero, hwc, zero_pow two_ne_zero, sub_zero,
    EuclideanSpace.norm_sq_cross, h12, zero_pow two_ne_zero, sub_zero] at hnsq
  have hp1 : 0 < ‖u₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₁)
  have hp2 : 0 < ‖u₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₂)
  have hw0 : ‖w‖ ^ 2 = 0 := (mul_eq_zero.mp hnsq.symm).resolve_right (mul_pos hp1 hp2).ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)

private lemma parseval_ortho_three {u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : ‖u₃‖ = 1)
    (h12 : inner ℝ u₁ u₂ = 0) (h13 : inner ℝ u₁ u₃ = 0) (h23 : inner ℝ u₂ u₃ = 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = inner ℝ v u₁ ^ 2 / ‖u₁‖ ^ 2 + inner ℝ v u₂ ^ 2 / ‖u₂‖ ^ 2 +
      inner ℝ v u₃ ^ 2 := by
  have hn1 : ‖u₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₁)
  have hn2 : ‖u₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₂)
  have h21 : inner ℝ u₂ u₁ = 0 := by rwa [real_inner_comm]
  have h31 : inner ℝ u₃ u₁ = 0 := by rwa [real_inner_comm]
  have h32 : inner ℝ u₃ u₂ = 0 := by rwa [real_inner_comm]
  set c₁ := inner ℝ v u₁ / ‖u₁‖ ^ 2
  set c₂ := inner ℝ v u₂ / ‖u₂‖ ^ 2
  set c₃ := inner ℝ v u₃
  let w := v - c₁ • u₁ - c₂ • u₂ - c₃ • u₃
  have hw1 : inner ℝ w u₁ = 0 := by
    simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h21, h31]
    dsimp [c₁]; field_simp [hn1]; ring
  have hw2 : inner ℝ w u₂ = 0 := by
    simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h12, h32]
    dsimp [c₂]; field_simp [hn2]; ring
  have hw3 : inner ℝ w u₃ = 0 := by
    simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₃, h13, h23]
    dsimp [c₃]; ring
  have hw0 : w = 0 := eq_zero_of_ortho_three hu₁ hu₂ hu₃ h12 h13 h23 hw1 hw2 hw3
  have hv : v = c₁ • u₁ + c₂ • u₂ + c₃ • u₃ := by
    have hsub : v - (c₁ • u₁ + c₂ • u₂ + c₃ • u₃) = w := by dsimp [w]; module
    exact sub_eq_zero.mp (hsub.trans hw0)
  calc ‖v‖ ^ 2
      = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm
    _ = inner ℝ (c₁ • u₁ + c₂ • u₂ + c₃ • u₃) v := congrArg (fun x ↦ inner ℝ x v) hv
    _ = c₁ * inner ℝ u₁ v + c₂ * inner ℝ u₂ v + c₃ * inner ℝ u₃ v := by
          simp only [inner_add_left, real_inner_smul_left]
    _ = inner ℝ v u₁ ^ 2 / ‖u₁‖ ^ 2 + inner ℝ v u₂ ^ 2 / ‖u₂‖ ^ 2 + inner ℝ v u₃ ^ 2 := by
          rw [real_inner_comm v u₁, real_inner_comm v u₂, real_inner_comm v u₃]
          dsimp [c₁, c₂, c₃]; ring

/-- **Lambert Quadrilateral Diagonal Pythagorean Law (Inner-Product Form)**: for any spherical
Lambert quadrilateral `(A, B, C, D)` on $S^2$ (with right angles at `A`, `B`, `C`),
`⟪B, D⟫ ^ 2 = ⟪A, D⟫ ^ 2 + ⟪C, D⟫ ^ 2 - 1`. -/
theorem IsSphericalLambertQuad.inner_diag_sq_eq
    {A B C D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSphericalLambertQuad A B C D) :
    inner ℝ B.1 D.1 ^ 2 = inner ℝ A.1 D.1 ^ 2 + inner ℝ C.1 D.1 ^ 2 - 1 := by
  obtain ⟨hab, hbc, hcd, hda, hA, hB, hC⟩ := isSphericalLambertQuad_iff.mp h
  have hB_eq := (sphericalAngle_eq_pi_div_two_iff (by rwa [real_inner_comm]) hbc).mp hB
  have hA_eq := (sphericalAngle_eq_pi_div_two_iff (by rwa [real_inner_comm]) hab).mp hA
  have hC_eq := (sphericalAngle_eq_pi_div_two_iff (by rwa [real_inner_comm]) hcd).mp hC
  have hA' : ‖A.1‖ = 1 := norm_sphere_three A
  have hB' : ‖B.1‖ = 1 := norm_sphere_three B
  have hC' : ‖C.1‖ = 1 := norm_sphere_three C
  have hD' : ‖D.1‖ = 1 := norm_sphere_three D
  let u₁ := A.1 - inner ℝ B.1 A.1 • B.1
  let u₂ := C.1 - inner ℝ B.1 C.1 • B.1
  have hu₁_sq : ‖u₁‖ ^ 2 = 1 - inner ℝ A.1 B.1 ^ 2 := by
    dsimp [u₁]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, hA', hB', real_inner_comm A.1 B.1]
    ring
  have hu₂_sq : ‖u₂‖ ^ 2 = 1 - inner ℝ B.1 C.1 ^ 2 := by
    dsimp [u₂]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, hB', hC', real_inner_comm B.1 C.1]
    ring
  have hu₁_pos : 0 < ‖u₁‖ ^ 2 := by
    rw [hu₁_sq]; nlinarith [sq_abs (inner ℝ A.1 B.1), abs_nonneg (inner ℝ A.1 B.1)]
  have hu₂_pos : 0 < ‖u₂‖ ^ 2 := by
    rw [hu₂_sq]; nlinarith [sq_abs (inner ℝ B.1 C.1), abs_nonneg (inner ℝ B.1 C.1)]
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by simp [h0] at hu₁_pos
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ by simp [h0] at hu₂_pos
  have h12 : inner ℝ u₁ u₂ = 0 := by
    dsimp [u₁, u₂]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hB', real_inner_comm B.1 A.1]
    linarith [hB_eq]
  have h13 : inner ℝ u₁ B.1 = 0 := by
    dsimp [u₁]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hB',
      real_inner_comm B.1 A.1]
    ring
  have h23 : inner ℝ u₂ B.1 = 0 := by
    dsimp [u₂]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hB',
      real_inner_comm B.1 C.1]
    ring
  have hp := parseval_ortho_three hu₁_ne hu₂_ne hB' h12 h13 h23 D.1
  have hDu₁ : inner ℝ D.1 u₁ = inner ℝ A.1 D.1 * (1 - inner ℝ A.1 B.1 ^ 2) := by
    dsimp [u₁]
    rw [inner_sub_right, real_inner_smul_right, hA_eq, real_inner_comm A.1 D.1,
      real_inner_comm A.1 B.1]
    ring
  have hDu₂ : inner ℝ D.1 u₂ = inner ℝ C.1 D.1 * (1 - inner ℝ B.1 C.1 ^ 2) := by
    dsimp [u₂]
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm B.1 D.1, hC_eq,
      real_inner_comm C.1 D.1, real_inner_comm B.1 C.1]
    ring
  rw [hD', one_pow, hDu₁, hDu₂, hu₁_sq, hu₂_sq, real_inner_comm B.1 D.1] at hp
  have hc1 : (inner ℝ A.1 D.1 * (1 - inner ℝ A.1 B.1 ^ 2)) ^ 2 / (1 - inner ℝ A.1 B.1 ^ 2) =
      inner ℝ A.1 D.1 ^ 2 - inner ℝ B.1 D.1 ^ 2 := by
    have hne : 1 - inner ℝ A.1 B.1 ^ 2 ≠ 0 := by linarith [hu₁_sq, hu₁_pos]
    field_simp [hne]
    have hBD : inner ℝ B.1 D.1 = inner ℝ A.1 D.1 * inner ℝ A.1 B.1 := by
      rwa [real_inner_comm] at hA_eq
    rw [hBD]
    ring
  have hc2 : (inner ℝ C.1 D.1 * (1 - inner ℝ B.1 C.1 ^ 2)) ^ 2 / (1 - inner ℝ B.1 C.1 ^ 2) =
      inner ℝ C.1 D.1 ^ 2 - inner ℝ B.1 D.1 ^ 2 := by
    have hne : 1 - inner ℝ B.1 C.1 ^ 2 ≠ 0 := by linarith [hu₂_sq, hu₂_pos]
    field_simp [hne]
    rw [hC_eq, real_inner_comm B.1 C.1]
    ring
  linarith [hp, hc1, hc2]

/-- **Lambert Quadrilateral Diagonal Pythagorean Law (Sine Form)**: for any spherical Lambert
quadrilateral `(A, B, C, D)` on $S^2$, the diagonal `BD` and opposite sides `AD`, `CD` satisfy
`sin (angle B D) ^ 2 = sin (angle A D) ^ 2 + sin (angle C D) ^ 2`. -/
theorem IsSphericalLambertQuad.sin_angle_diag_sq_eq_add
    {A B C D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSphericalLambertQuad A B C D) :
    Real.sin (angle B.1 D.1) ^ 2 =
      Real.sin (angle A.1 D.1) ^ 2 + Real.sin (angle C.1 D.1) ^ 2 := by
  have hsB : sin (angle B.1 D.1) ^ 2 = 1 - inner ℝ B.1 D.1 ^ 2 := by
    rw [inner_eq_cos_angle_sphere]; linarith [sin_sq_add_cos_sq (angle B.1 D.1)]
  have hsA : sin (angle A.1 D.1) ^ 2 = 1 - inner ℝ A.1 D.1 ^ 2 := by
    rw [inner_eq_cos_angle_sphere]; linarith [sin_sq_add_cos_sq (angle A.1 D.1)]
  have hsC : sin (angle C.1 D.1) ^ 2 = 1 - inner ℝ C.1 D.1 ^ 2 := by
    rw [inner_eq_cos_angle_sphere]; linarith [sin_sq_add_cos_sq (angle C.1 D.1)]
  rw [hsB, hsA, hsC]
  linarith [h.inner_diag_sq_eq]

/-- For any spherical Lambert quadrilateral `(A, B, C, D)` on $S^2$, the inner product of `D`
with its reflection across `BC` equals `2 * ⟪C, D⟫ ^ 2 - 1`. -/
theorem IsSphericalLambertQuad.inner_lambertReflectBC
    {A B C D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSphericalLambertQuad A B C D) :
    inner ℝ D.1 (lambertReflectBC A B D).1 = 2 * inner ℝ C.1 D.1 ^ 2 - 1 := by
  obtain ⟨hab, _, _, hda, hA, _, _⟩ := isSphericalLambertQuad_iff.mp h
  have hA_eq := (sphericalAngle_eq_pi_div_two_iff (by rwa [real_inner_comm]) hab).mp hA
  have hA' : ‖A.1‖ = 1 := norm_sphere_three A
  have hB' : ‖B.1‖ = 1 := norm_sphere_three B
  have hD' : ‖D.1‖ = 1 := norm_sphere_three D
  let u := A.1 - inner ℝ B.1 A.1 • B.1
  have hu_sq : ‖u‖ ^ 2 = 1 - inner ℝ A.1 B.1 ^ 2 := by
    dsimp [u]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, hA', hB', real_inner_comm A.1 B.1]
    ring
  have hne : 1 - inner ℝ A.1 B.1 ^ 2 ≠ 0 := by
    have : inner ℝ A.1 B.1 ^ 2 < 1 := by
      nlinarith [sq_abs (inner ℝ A.1 B.1), abs_nonneg (inner ℝ A.1 B.1)]
    linarith
  have hDu : inner ℝ D.1 u = inner ℝ A.1 D.1 * (1 - inner ℝ A.1 B.1 ^ 2) := by
    dsimp [u]
    rw [inner_sub_right, real_inner_smul_right, hA_eq, real_inner_comm A.1 D.1,
      real_inner_comm A.1 B.1]
    ring
  rw [lambertReflectBC_coe, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hD', show A.1 - inner ℝ B.1 A.1 • B.1 = u from rfl, hDu, hu_sq]
  have hsimp : 1 ^ 2 - 2 * (inner ℝ A.1 D.1 * (1 - inner ℝ A.1 B.1 ^ 2)) /
      (1 - inner ℝ A.1 B.1 ^ 2) * (inner ℝ A.1 D.1 * (1 - inner ℝ A.1 B.1 ^ 2)) =
      1 - 2 * inner ℝ A.1 D.1 ^ 2 + 2 * (inner ℝ A.1 D.1 * inner ℝ A.1 B.1) ^ 2 := by
    field_simp [hne]; ring
  rw [hsimp, ← hA_eq, real_inner_comm B.1 D.1]
  linarith [h.inner_diag_sq_eq]

/-- For any spherical Lambert quadrilateral `(A, B, C, D)` on $S^2$, the inner product between
`lambertReflectBC A B D` and `lambertReflectCenter B D` equals `2 * ⟪A, D⟫ ^ 2 - 1`. -/
theorem IsSphericalLambertQuad.inner_lambertReflect_center
    {A B C D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSphericalLambertQuad A B C D) :
    inner ℝ (lambertReflectBC A B D).1 (lambertReflectCenter B D).1 =
      2 * inner ℝ A.1 D.1 ^ 2 - 1 := by
  have hrel := one_add_inner_lambertReflectCenter_eq A B D
  rw [inner_lambertReflectCenter, h.inner_lambertReflectBC] at hrel
  linarith [h.inner_diag_sq_eq, hrel]

/-- Squared scalar triple product of the quadruple-reflection triangle
`(D, lambertReflectBC A B D, lambertReflectCenter B D)` of a spherical Lambert quadrilateral on
$S^2$. -/
theorem IsSphericalLambertQuad.tripleProd_lambertReflect_sq
    {A B C D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSphericalLambertQuad A B C D) :
    EuclideanSpace.tripleProd D.1 (lambertReflectBC A B D).1
      (lambertReflectCenter B D).1 ^ 2 =
      16 * inner ℝ B.1 D.1 ^ 2 * (1 - inner ℝ C.1 D.1 ^ 2) *
        (1 - inner ℝ A.1 D.1 ^ 2) := by
  rw [EuclideanSpace.tripleProd_sq_of_norm_one (norm_sphere_three D)
      (norm_sphere_three (lambertReflectBC A B D))
      (norm_sphere_three (lambertReflectCenter B D)),
    h.inner_lambertReflect_center, real_inner_comm D.1 (lambertReflectCenter B D).1,
    inner_lambertReflectCenter, h.inner_lambertReflectBC, h.inner_diag_sq_eq]
  ring

/-- For a spherical Lambert quadrilateral `(A, B, C, D)` on $S^2$, the reflected triple
`(D, lambertReflectBC A B D, lambertReflectCenter B D)` is linearly independent over `ℝ` if and
only if `⟪B, D⟫ ≠ 0`. -/
theorem IsSphericalLambertQuad.linearIndependent_lambertReflect_iff
    {A B C D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSphericalLambertQuad A B C D) :
    LinearIndependent ℝ ![D.1, (lambertReflectBC A B D).1, (lambertReflectCenter B D).1] ↔
      inner ℝ B.1 D.1 ≠ 0 := by
  obtain ⟨_, _, hcd, hda, _, _, _⟩ := isSphericalLambertQuad_iff.mp h
  have hc_pos : 0 < 1 - inner ℝ C.1 D.1 ^ 2 := by
    nlinarith [sq_abs (inner ℝ C.1 D.1), abs_nonneg (inner ℝ C.1 D.1)]
  have ha_pos : 0 < 1 - inner ℝ A.1 D.1 ^ 2 := by
    rw [real_inner_comm] at hda
    nlinarith [sq_abs (inner ℝ A.1 D.1), abs_nonneg (inner ℝ A.1 D.1)]
  rw [← EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent]
  constructor
  · intro htp hBD
    have hsq := h.tripleProd_lambertReflect_sq
    rw [hBD] at hsq
    have h0 : EuclideanSpace.tripleProd D.1 (lambertReflectBC A B D).1
        (lambertReflectCenter B D).1 ^ 2 = 0 := by linarith
    exact htp (sq_eq_zero_iff.mp h0)
  · intro hBD htp
    have hsq := h.tripleProd_lambertReflect_sq
    rw [htp, zero_pow two_ne_zero] at hsq
    have hBD2 : 0 < inner ℝ B.1 D.1 ^ 2 := sq_pos_of_ne_zero hBD
    have hrhs : 0 < 16 * inner ℝ B.1 D.1 ^ 2 * (1 - inner ℝ C.1 D.1 ^ 2) *
        (1 - inner ℝ A.1 D.1 ^ 2) := by positivity
    linarith

/-- **Quadruple-Reflection Half-Sum Bridge**: for any spherical Lambert quadrilateral
`(A, B, C, D)` on $S^2$, `(D, lambertReflectBC A B D, lambertReflectCenter B D)` is a half-sum
spherical triangle if and only if `⟪B, D⟫ ≠ 0`. -/
theorem isHalfSumSphericalTriangle_lambertReflect_iff
    {A B C D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSphericalLambertQuad A B C D) :
    IsHalfSumSphericalTriangle D (lambertReflectBC A B D) (lambertReflectCenter B D) ↔
      inner ℝ B.1 D.1 ≠ 0 := by
  constructor
  · intro hhs hBD
    have hca := (isHalfSumSphericalTriangle_iff.mp hhs).2.2.1
    rw [real_inner_comm, inner_lambertReflectCenter, hBD] at hca
    norm_num at hca
  · intro hBD
    have hli := h.linearIndependent_lambertReflect_iff.mpr hBD
    exact (isHalfSumSphericalTriangle_iff_one_add_inner_eq hli).mpr
      (one_add_inner_lambertReflectCenter_eq A B D)

/-- Forward projection of `InnerProductGeometry.isHalfSumSphericalTriangle_lambertReflect_iff`
packaging both linear independence and the half-sum spherical triangle property when
`⟪B, D⟫ ≠ 0`. -/
theorem IsSphericalLambertQuad.isHalfSumSphericalTriangle_reflect
    {A B C D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSphericalLambertQuad A B C D) (hBD : inner ℝ B.1 D.1 ≠ 0) :
    LinearIndependent ℝ ![D.1, (lambertReflectBC A B D).1, (lambertReflectCenter B D).1] ∧
      IsHalfSumSphericalTriangle D (lambertReflectBC A B D) (lambertReflectCenter B D) :=
  ⟨h.linearIndependent_lambertReflect_iff.mpr hBD,
    (isHalfSumSphericalTriangle_lambertReflect_iff h).mpr hBD⟩

/-- For all $a, x \in (0, \pi / 2)$, the canonical 2-parameter spherical Lambert model
`(A(a), B, C(x), D(a, x))` on $S^2$ reflects to a linearly independent half-sum spherical
triangle `(D(a, x), lambertReflectBC A(a) B D(a, x), lambertReflectCenter B D(a, x))`. -/
theorem isHalfSumSphericalTriangle_lambertReflect_model {a x : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < π / 2) (hx₀ : 0 < x) (hx₁ : x < π / 2) :
    let A := sphericalLambertVertexA a
    let B := sphericalLambertVertexB
    let D := sphericalLambertVertexD a x
    LinearIndependent ℝ ![D.1, (lambertReflectBC A B D).1, (lambertReflectCenter B D).1] ∧
      IsHalfSumSphericalTriangle D (lambertReflectBC A B D) (lambertReflectCenter B D) := by
  have hquad := isSphericalLambertQuad_model ha₀ ha₁ hx₀ hx₁
  have hh := sphericalLambertHeight_mem_Ioo ha₀ ha₁ hx₀ hx₁
  have hch : 0 < cos (sphericalLambertHeight a x) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx₁⟩
  have hBD : inner ℝ sphericalLambertVertexB.1 (sphericalLambertVertexD a x).1 =
      cos (sphericalLambertHeight a x) * cos x := by
    simp only [sphericalLambertVertexB_coe, sphericalLambertVertexD_coe, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact hquad.isHalfSumSphericalTriangle_reflect (by rw [hBD]; exact (mul_pos hch hcx).ne')

/-! ### 4. Concrete positive and negative witnesses on $S^2$ -/

/-- **Concrete Positive Witness ($a = x = \pi / 6$)**: reflecting `D(π/6, π/6)` in the canonical
spherical Lambert model yields a linearly independent half-sum spherical triangle on $S^2$ with
exact rational edge cosines `3 / 5`, `3 / 5`, and `1 / 5`. -/
theorem isHalfSumSphericalTriangle_pi_div_six :
    let A := sphericalLambertVertexA (π / 6)
    let B := sphericalLambertVertexB
    let D := sphericalLambertVertexD (π / 6) (π / 6)
    let D₁ := lambertReflectBC A B D
    let D₂ := lambertReflectCenter B D
    LinearIndependent ℝ ![D.1, D₁.1, D₂.1] ∧
      IsHalfSumSphericalTriangle D D₁ D₂ ∧
      inner ℝ D.1 D₁.1 = (3 / 5 : ℝ) ∧
      inner ℝ D₁.1 D₂.1 = (3 / 5 : ℝ) ∧
      inner ℝ D.1 D₂.1 = (1 / 5 : ℝ) := by
  have ha₀ : (0 : ℝ) < π / 6 := by positivity
  have ha₁ : π / 6 < π / 2 := by linarith [pi_pos]
  have hquad := isSphericalLambertQuad_model ha₀ ha₁ ha₀ ha₁
  obtain ⟨hli, hhs⟩ := isHalfSumSphericalTriangle_lambertReflect_model ha₀ ha₁ ha₀ ha₁
  set A := sphericalLambertVertexA (π / 6)
  set B := sphericalLambertVertexB
  set C := sphericalLambertVertexC (π / 6)
  set D := sphericalLambertVertexD (π / 6) (π / 6)
  have htan : tan (π / 6) * cos (π / 6) = 1 / 2 := by
    rw [tan_eq_sin_div_cos, div_mul_cancel₀ _ (cos_pi_div_six ▸ by positivity), sin_pi_div_six]
  have hch2 : cos (sphericalLambertHeight (π / 6) (π / 6)) ^ 2 = 4 / 5 := by
    rw [sphericalLambertHeight_def, htan, cos_arctan]
    rw [div_pow, sq_sqrt (by norm_num)]
    norm_num
  have hCD : inner ℝ C.1 D.1 = cos (sphericalLambertHeight (π / 6) (π / 6)) := by
    simp only [C, D, sphericalLambertVertexC_coe, sphericalLambertVertexD_coe, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination cos (sphericalLambertHeight (π / 6) (π / 6)) * cos_sq_add_sin_sq (π / 6)
  have hBD : inner ℝ B.1 D.1 = cos (sphericalLambertHeight (π / 6) (π / 6)) * cos (π / 6) := by
    simp only [B, D, sphericalLambertVertexB_coe, sphericalLambertVertexD_coe, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hBD2 : inner ℝ B.1 D.1 ^ 2 = 3 / 5 := by
    rw [hBD, mul_pow, hch2, cos_pi_div_six, div_pow, sq_sqrt (by norm_num)]
    norm_num
  have hCD2 : inner ℝ C.1 D.1 ^ 2 = 4 / 5 := by rw [hCD, hch2]
  have hAD2 : inner ℝ A.1 D.1 ^ 2 = 4 / 5 := by
    have hdiag := hquad.inner_diag_sq_eq
    linarith
  refine ⟨hli, hhs, ?_, ?_, ?_⟩
  · rw [hquad.inner_lambertReflectBC, hCD2]; norm_num
  · rw [hquad.inner_lambertReflect_center, hAD2]; norm_num
  · rw [inner_lambertReflectCenter, hBD2]; norm_num

/-- Non-vacuity witness: there exists a linearly independent half-sum spherical triangle on
$S^2$. -/
theorem exists_isHalfSumSphericalTriangle_witness :
    ∃ P Q R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      LinearIndependent ℝ ![P.1, Q.1, R.1] ∧ IsHalfSumSphericalTriangle P Q R := by
  obtain ⟨hli, hhs, _⟩ := isHalfSumSphericalTriangle_pi_div_six
  exact ⟨_, _, _, hli, hhs⟩

/-- **Concrete Negative Witness**: the standard octant equilateral right spherical triangle
`((1, 0, 0), (0, 1, 0), (0, 0, 1))` on $S^2$ is linearly independent and has nondegenerate
edges, yet fails `IsHalfSumSphericalTriangle` (since $\pi / 2 \neq \pi / 2 + \pi / 2$). -/
theorem not_isHalfSumSphericalTriangle_octant_witness :
    let e₀ := sphericalLambertVertexB
    let e₁ := sphericalLambertVertexC (π / 2)
    let e₂ := sphericalLambertVertexA (π / 2)
    LinearIndependent ℝ ![e₀.1, e₁.1, e₂.1] ∧
      |inner ℝ e₀.1 e₁.1| < 1 ∧ |inner ℝ e₁.1 e₂.1| < 1 ∧ |inner ℝ e₂.1 e₀.1| < 1 ∧
      ¬ IsHalfSumSphericalTriangle e₀ e₁ e₂ := by
  set e₀ := sphericalLambertVertexB
  set e₁ := sphericalLambertVertexC (π / 2)
  set e₂ := sphericalLambertVertexA (π / 2)
  have htp : EuclideanSpace.tripleProd e₀.1 e₁.1 e₂.1 = 1 := by
    rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]
    simp [e₀, e₁, e₂]
  have hli : LinearIndependent ℝ ![e₀.1, e₁.1, e₂.1] :=
    EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp (by rw [htp]; norm_num)
  obtain ⟨h01, h12, h20⟩ := edges_nondeg_of_linearIndependent hli
  refine ⟨hli, h01, h12, h20, fun hhs ↦ ?_⟩
  have hpyth := (isHalfSumSphericalTriangle_iff_one_add_inner_eq hli).mp hhs
  have i01 : inner ℝ e₀.1 e₁.1 = 0 := by
    simp [e₀, e₁, PiLp.inner_apply, Fin.sum_univ_three]
  have i12 : inner ℝ e₁.1 e₂.1 = 0 := by
    simp [e₁, e₂, PiLp.inner_apply, Fin.sum_univ_three]
  have i02 : inner ℝ e₀.1 e₂.1 = 0 := by
    simp [e₀, e₂, PiLp.inner_apply, Fin.sum_univ_three]
  linarith

end LambertBridge

end InnerProductGeometry
