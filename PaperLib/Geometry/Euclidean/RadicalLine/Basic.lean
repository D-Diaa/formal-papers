module

public import PaperLib.Geometry.Euclidean.RadicalAxis
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Radical Lines and Radical Centers of Three Spheres

Under standard Lean axioms, this module develops the coordinate-free affine theory of the radical
line and radical center of three spheres in real Euclidean affine spaces of arbitrary dimension.

## Main definitions

* `PaperLib.EuclideanGeometry.Sphere.radicalLine`: the radical line (common power locus) of three
  spheres `s₁`, `s₂`, `s₃`, defined as `s₁.radicalAxis s₂ ⊓ s₂.radicalAxis s₃`.
* `PaperLib.EuclideanGeometry.Sphere.radicalCenter`: the explicit `2 × 2` Cramér/Gram solution in
  `affineSpan ℝ {s₁.center, s₂.center, s₃.center}` (defaulting to `s₁.center` when the Gram
  determinant vanishes).

## Main results

* **Radical line properties**: `PaperLib.EuclideanGeometry.Sphere.radicalLine_def`,
  `PaperLib.EuclideanGeometry.Sphere.mem_radicalLine_iff`,
  `PaperLib.EuclideanGeometry.Sphere.radicalLine_eq_inter_three`, permutation symmetries
  (`PaperLib.EuclideanGeometry.Sphere.radicalLine_comm₁₂`,
  `PaperLib.EuclideanGeometry.Sphere.radicalLine_comm₂₃`,
  `PaperLib.EuclideanGeometry.Sphere.radicalLine_cycle`), coincidence reductions
  (`PaperLib.EuclideanGeometry.Sphere.radicalLine_self_left`,
  `PaperLib.EuclideanGeometry.Sphere.radicalLine_self_right`),
  `PaperLib.EuclideanGeometry.Sphere.mem_radicalLine_of_mem_of_mem_of_mem`, orthogonality to
  center displacements `PaperLib.EuclideanGeometry.Sphere.inner_vsub_eq_zero_of_mem_radicalLine`,
  and `AffineIsometryEquiv` transport
  (`PaperLib.EuclideanGeometry.Sphere.mem_map_radicalLine_iff`,
  `PaperLib.EuclideanGeometry.Sphere.radicalLine_map_sphere`).
* **Gram determinant positivity**:
  `PaperLib.EuclideanGeometry.linearIndependent_vsub_pair_of_affineIndependent`,
  `PaperLib.EuclideanGeometry.gram_det_pos_of_linearIndependent_pair`, and
  `PaperLib.EuclideanGeometry.gram_det_vsub_pos_of_affineIndependent`.
* **Radical center characterization and geometry**:
  `PaperLib.EuclideanGeometry.Sphere.radicalCenter_def`,
  `PaperLib.EuclideanGeometry.Sphere.radicalCenter_mem_affineSpan`,
  `PaperLib.EuclideanGeometry.Sphere.radicalCenter_mem_radicalLine`,
  `PaperLib.EuclideanGeometry.Sphere.eq_radicalCenter_of_mem`,
  `PaperLib.EuclideanGeometry.Sphere.existsUnique_mem_radicalLine_inter_affineSpan`,
  `PaperLib.EuclideanGeometry.Sphere.power_radicalCenter_eq`,
  `PaperLib.EuclideanGeometry.Sphere.radicalLine_nonempty_of_affineIndependent`,
  `PaperLib.EuclideanGeometry.Sphere.mem_radicalLine_iff_vsub_radicalCenter_mem_orthogonal`,
  `PaperLib.EuclideanGeometry.Sphere.direction_radicalLine_of_affineIndependent`, Pythagorean power
  laws (`PaperLib.EuclideanGeometry.Sphere.power_eq_power_radicalCenter_add_dist_sq_of_center_mem`,
  `PaperLib.EuclideanGeometry.Sphere.power_left_eq_power_radicalCenter_add_dist_sq`,
  `PaperLib.EuclideanGeometry.Sphere.power_mid_eq_power_radicalCenter_add_dist_sq`,
  `PaperLib.EuclideanGeometry.Sphere.power_right_eq_power_radicalCenter_add_dist_sq`), permutation
  symmetries (`PaperLib.EuclideanGeometry.Sphere.radicalCenter_comm₁₂`,
  `PaperLib.EuclideanGeometry.Sphere.radicalCenter_comm₂₃`,
  `PaperLib.EuclideanGeometry.Sphere.radicalCenter_cycle`), and isometry equivariance
  `PaperLib.EuclideanGeometry.Sphere.radicalCenter_map_sphere`.

## References

* Marcel Berger, *Geometry I*, Springer, 1987, `doi:10.1007/978-3-540-93815-6`.
* Marcel Berger, *Geometry II*, Springer, 1987, `doi:10.1007/978-3-540-93816-3`.
* H. S. M. Coxeter, *Introduction to Geometry*, 2nd ed., Wiley, 1969.
* H. S. M. Coxeter and S. L. Greitzer, *Geometry Revisited*, Mathematical Association of America,
  1967, `doi:10.5948/upo9780883859346`.
-/

public section

open scoped Affine EuclideanSpace Real RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry

section RadicalLineGeneral

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma vectorSpan_triple_eq_span_pair (c₁ c₂ c₃ : P) :
    vectorSpan ℝ ({c₁, c₂, c₃} : Set P) = Submodule.span ℝ {c₂ -ᵥ c₁, c₃ -ᵥ c₁} := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert c₁ ({c₂, c₃} : Set P))]
  have himg : (fun p : P ↦ p -ᵥ c₁) '' ({c₁, c₂, c₃} : Set P) =
      insert (0 : V) {c₂ -ᵥ c₁, c₃ -ᵥ c₁} := by
    ext v
    simp
  rw [himg, Submodule.span_insert_zero]

/-- For three affinely independent points `p₁`, `p₂`, `p₃`, the displacement vectors `p₂ -ᵥ p₁`
and `p₃ -ᵥ p₁` are linearly independent. -/
theorem linearIndependent_vsub_pair_of_affineIndependent {p₁ p₂ p₃ : P}
    (haff : AffineIndependent ℝ ![p₁, p₂, p₃]) :
    LinearIndependent ℝ ![p₂ -ᵥ p₁, p₃ -ᵥ p₁] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p₁, p₂, p₃] 0] at haff
  have heq : (fun i : Fin 2 ↦
      ![p₁, p₂, p₃] ((0 : Fin 3).succAbove i) -ᵥ ![p₁, p₂, p₃] 0) =
      ![p₂ -ᵥ p₁, p₃ -ᵥ p₁] := by
    ext i
    fin_cases i <;> rfl
  rw [← heq]
  exact haff.comp (finSuccAboveEquiv (0 : Fin 3)) (finSuccAboveEquiv (0 : Fin 3)).injective

/-- Strict Cauchy–Schwarz inequality for two linearly independent vectors in a real inner product
space: the `2 × 2` Gram determinant `‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2` is strictly positive. -/
theorem gram_det_pos_of_linearIndependent_pair {u₁ u₂ : V}
    (hlin : LinearIndependent ℝ ![u₁, u₂]) :
    0 < ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2 := by
  have hu₁_ne : u₁ ≠ 0 := by simpa using hlin.ne_zero 0
  have ha_pos : 0 < ‖u₁‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hu₁_ne)
  let w : V := ‖u₁‖ ^ 2 • u₂ - ⟪u₁, u₂⟫ • u₁
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hcomb : (-⟪u₁, u₂⟫) • ![u₁, u₂] 0 + ‖u₁‖ ^ 2 • ![u₁, u₂] 1 = 0 := by
      change (-⟪u₁, u₂⟫) • u₁ + ‖u₁‖ ^ 2 • u₂ = 0
      rw [add_comm, neg_smul, ← sub_eq_add_neg]
      exact hw0
    have hcoeff := (Fintype.linearIndependent_iff.mp hlin) ![(-⟪u₁, u₂⟫), ‖u₁‖ ^ 2]
      (by simpa [Fin.sum_univ_two] using hcomb) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hcoeff
    exact ha_pos.ne' hcoeff
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hw_ne)
  have hid : ‖w‖ ^ 2 = ‖u₁‖ ^ 2 * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2) := by
    dsimp [w]
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (x := u₂) (y := u₁)]
    ring
  nlinarith

/-- Strict Cauchy–Schwarz inequality for the displacement vectors `p₂ -ᵥ p₁` and `p₃ -ᵥ p₁` of
three affinely independent points. -/
theorem gram_det_vsub_pos_of_affineIndependent {p₁ p₂ p₃ : P}
    (haff : AffineIndependent ℝ ![p₁, p₂, p₃]) :
    0 < ‖p₂ -ᵥ p₁‖ ^ 2 * ‖p₃ -ᵥ p₁‖ ^ 2 - ⟪p₂ -ᵥ p₁, p₃ -ᵥ p₁⟫ ^ 2 :=
  gram_det_pos_of_linearIndependent_pair (linearIndependent_vsub_pair_of_affineIndependent haff)

namespace Sphere

open _root_.EuclideanGeometry.Sphere

/-- The radical line (common power locus) of three spheres `s₁`, `s₂`, and `s₃`: the intersection
of the pairwise radical axes `s₁.radicalAxis s₂` and `s₂.radicalAxis s₃`. -/
def radicalLine (s₁ s₂ s₃ : Sphere P) : AffineSubspace ℝ P :=
  s₁.radicalAxis s₂ ⊓ s₂.radicalAxis s₃

/-- Definitional intersection formula for `PaperLib.EuclideanGeometry.Sphere.radicalLine`. -/
theorem radicalLine_def (s₁ s₂ s₃ : Sphere P) :
    radicalLine s₁ s₂ s₃ = s₁.radicalAxis s₂ ⊓ s₂.radicalAxis s₃ := by rfl

/-- A point lies on the radical line of `s₁`, `s₂`, and `s₃` if and only if its powers with
respect to `s₁`, `s₂`, and `s₃` are all equal. -/
@[grind =]
theorem mem_radicalLine_iff {s₁ s₂ s₃ : Sphere P} {p : P} :
    p ∈ radicalLine s₁ s₂ s₃ ↔ s₁.power p = s₂.power p ∧ s₂.power p = s₃.power p := by
  rw [radicalLine_def, AffineSubspace.mem_inf_iff, mem_radicalAxis_iff, mem_radicalAxis_iff]

/-- The radical line of three spheres equals the intersection of all three pairwise radical axes.
-/
theorem radicalLine_eq_inter_three (s₁ s₂ s₃ : Sphere P) :
    radicalLine s₁ s₂ s₃ = s₁.radicalAxis s₂ ⊓ s₂.radicalAxis s₃ ⊓ s₁.radicalAxis s₃ := by
  ext p
  simp only [AffineSubspace.mem_inf_iff, mem_radicalLine_iff, mem_radicalAxis_iff]
  exact ⟨fun ⟨h12, h23⟩ ↦ ⟨⟨h12, h23⟩, h12.trans h23⟩, fun ⟨⟨h12, h23⟩, _⟩ ↦ ⟨h12, h23⟩⟩

/-- Swapping the first two spheres preserves the radical line. -/
theorem radicalLine_comm₁₂ (s₁ s₂ s₃ : Sphere P) :
    radicalLine s₁ s₂ s₃ = radicalLine s₂ s₁ s₃ := by
  ext p
  simp only [mem_radicalLine_iff]
  exact ⟨fun ⟨h12, h23⟩ ↦ ⟨h12.symm, h12.trans h23⟩, fun ⟨h21, h13⟩ ↦ ⟨h21.symm, h21.trans h13⟩⟩

/-- Swapping the last two spheres preserves the radical line. -/
theorem radicalLine_comm₂₃ (s₁ s₂ s₃ : Sphere P) :
    radicalLine s₁ s₂ s₃ = radicalLine s₁ s₃ s₂ := by
  ext p
  simp only [mem_radicalLine_iff]
  exact ⟨fun ⟨h12, h23⟩ ↦ ⟨h12.trans h23, h23.symm⟩, fun ⟨h13, h32⟩ ↦ ⟨h13.trans h32, h32.symm⟩⟩

/-- Cyclic permutation of the three spheres preserves the radical line. -/
theorem radicalLine_cycle (s₁ s₂ s₃ : Sphere P) :
    radicalLine s₁ s₂ s₃ = radicalLine s₂ s₃ s₁ := by
  ext p
  simp only [mem_radicalLine_iff]
  exact ⟨fun ⟨h12, h23⟩ ↦ ⟨h23, (h12.trans h23).symm⟩,
    fun ⟨h23, h31⟩ ↦ ⟨(h23.trans h31).symm, h23⟩⟩

/-- When the first two spheres coincide, the radical line reduces to their pairwise radical axis
with the third sphere. -/
@[simp]
theorem radicalLine_self_left (s₁ s₂ : Sphere P) :
    radicalLine s₁ s₁ s₂ = s₁.radicalAxis s₂ := by
  rw [radicalLine_def, radicalAxis_self, top_inf_eq]

/-- When the last two spheres coincide, the radical line reduces to the pairwise radical axis of
the first two spheres. -/
@[simp]
theorem radicalLine_self_right (s₁ s₂ : Sphere P) :
    radicalLine s₁ s₂ s₂ = s₁.radicalAxis s₂ := by
  rw [radicalLine_def, radicalAxis_self, inf_top_eq]

/-- Any point lying on all three spheres belongs to their radical line. -/
theorem mem_radicalLine_of_mem_of_mem_of_mem {s₁ s₂ s₃ : Sphere P} {p : P}
    (hp₁ : p ∈ s₁) (hp₂ : p ∈ s₂) (hp₃ : p ∈ s₃) :
    p ∈ radicalLine s₁ s₂ s₃ := by
  rw [radicalLine_def, AffineSubspace.mem_inf_iff]
  exact ⟨mem_radicalAxis_of_mem_of_mem hp₁ hp₂, mem_radicalAxis_of_mem_of_mem hp₂ hp₃⟩

/-- Any displacement between two points of `radicalLine s₁ s₂ s₃` is orthogonal to all three
pairwise center-displacement vectors. -/
theorem inner_vsub_eq_zero_of_mem_radicalLine {s₁ s₂ s₃ : Sphere P} {p q : P}
    (hp : p ∈ radicalLine s₁ s₂ s₃) (hq : q ∈ radicalLine s₁ s₂ s₃) :
    ⟪q -ᵥ p, s₂.center -ᵥ s₁.center⟫ = 0 ∧
      ⟪q -ᵥ p, s₃.center -ᵥ s₂.center⟫ = 0 ∧
      ⟪q -ᵥ p, s₃.center -ᵥ s₁.center⟫ = 0 := by
  have h₁₃ : radicalLine s₁ s₂ s₃ ≤ s₁.radicalAxis s₃ := by
    rw [radicalLine_def]
    exact radicalAxis_inf_le_radicalAxis s₁ s₂ s₃
  rw [radicalLine_def, AffineSubspace.mem_inf_iff] at hp hq
  exact ⟨inner_vsub_centers_eq_zero_of_mem_radicalAxis hp.1 hq.1,
    inner_vsub_centers_eq_zero_of_mem_radicalAxis hp.2 hq.2,
    inner_vsub_centers_eq_zero_of_mem_radicalAxis (h₁₃ hp) (h₁₃ hq)⟩

section IsometryTransport

variable {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂]
  [NormedAddTorsor V₂ P₂]

/-- Membership in a mapped radical line corresponds to membership in the original radical line. -/
theorem mem_map_radicalLine_iff (e : P ≃ᵃⁱ[ℝ] P₂) (s₁ s₂ s₃ : Sphere P) (q : P₂) :
    q ∈ (radicalLine s₁ s₂ s₃).map e.toAffineMap ↔
      e.symm q ∈ radicalLine s₁ s₂ s₃ := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    change e.symm (e p) ∈ radicalLine s₁ s₂ s₃
    rw [AffineIsometryEquiv.symm_apply_apply]
    exact hp
  · intro h
    exact ⟨e.symm q, h, e.apply_symm_apply q⟩

/-- An affine isometry equivalence maps the radical line of `s₁`, `s₂`, and `s₃` onto the radical
line of their image spheres. -/
theorem radicalLine_map_sphere (e : P ≃ᵃⁱ[ℝ] P₂) (s₁ s₂ s₃ : Sphere P) :
    (radicalLine s₁ s₂ s₃).map e.toAffineMap =
      radicalLine ⟨e s₁.center, s₁.radius⟩ ⟨e s₂.center, s₂.radius⟩
        ⟨e s₃.center, s₃.radius⟩ := by
  ext q
  rw [mem_map_radicalLine_iff, mem_radicalLine_iff, mem_radicalLine_iff]
  have h₁ : (⟨e s₁.center, s₁.radius⟩ : Sphere P₂).power q = s₁.power (e.symm q) := by
    simpa only [AffineIsometryEquiv.apply_symm_apply] using power_map_eq e s₁ (e.symm q)
  have h₂ : (⟨e s₂.center, s₂.radius⟩ : Sphere P₂).power q = s₂.power (e.symm q) := by
    simpa only [AffineIsometryEquiv.apply_symm_apply] using power_map_eq e s₂ (e.symm q)
  have h₃ : (⟨e s₃.center, s₃.radius⟩ : Sphere P₂).power q = s₃.power (e.symm q) := by
    simpa only [AffineIsometryEquiv.apply_symm_apply] using power_map_eq e s₃ (e.symm q)
  rw [h₁, h₂, h₃]

end IsometryTransport

/-- The radical center of three spheres `s₁`, `s₂`, and `s₃`: the explicit `2 × 2` Cramér/Gram
solution in `affineSpan ℝ {s₁.center, s₂.center, s₃.center}` (defaulting to `s₁.center` when the
Gram determinant vanishes). -/
noncomputable def radicalCenter (s₁ s₂ s₃ : Sphere P) : P :=
  let u₁ : V := s₂.center -ᵥ s₁.center
  let u₂ : V := s₃.center -ᵥ s₁.center
  let det : ℝ := ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2
  let b₁ : ℝ := (‖u₁‖ ^ 2 + s₁.radius ^ 2 - s₂.radius ^ 2) / 2
  let b₂ : ℝ := (‖u₂‖ ^ 2 + s₁.radius ^ 2 - s₃.radius ^ 2) / 2
  let t₁ : ℝ := (b₁ * ‖u₂‖ ^ 2 - b₂ * ⟪u₁, u₂⟫) / det
  let t₂ : ℝ := (‖u₁‖ ^ 2 * b₂ - ⟪u₁, u₂⟫ * b₁) / det
  (t₁ • u₁ + t₂ • u₂) +ᵥ s₁.center

/-- Definitional Cramér/Gram formula for `PaperLib.EuclideanGeometry.Sphere.radicalCenter`. -/
theorem radicalCenter_def (s₁ s₂ s₃ : Sphere P) :
    radicalCenter s₁ s₂ s₃ =
      let u₁ : V := s₂.center -ᵥ s₁.center
      let u₂ : V := s₃.center -ᵥ s₁.center
      let det : ℝ := ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2
      let b₁ : ℝ := (‖u₁‖ ^ 2 + s₁.radius ^ 2 - s₂.radius ^ 2) / 2
      let b₂ : ℝ := (‖u₂‖ ^ 2 + s₁.radius ^ 2 - s₃.radius ^ 2) / 2
      let t₁ : ℝ := (b₁ * ‖u₂‖ ^ 2 - b₂ * ⟪u₁, u₂⟫) / det
      let t₂ : ℝ := (‖u₁‖ ^ 2 * b₂ - ⟪u₁, u₂⟫ * b₁) / det
      (t₁ • u₁ + t₂ • u₂) +ᵥ s₁.center := by rfl

private lemma power_sub_power_eq_vsub_left (s₁ s₂ : Sphere P) (p : P) :
    s₁.power p - s₂.power p =
      2 * ⟪p -ᵥ s₁.center, s₂.center -ᵥ s₁.center⟫ -
        (‖s₂.center -ᵥ s₁.center‖ ^ 2 + s₁.radius ^ 2 - s₂.radius ^ 2) := by
  have hm : p -ᵥ midpoint ℝ s₁.center s₂.center =
      (p -ᵥ s₁.center) - (2⁻¹ : ℝ) • (s₂.center -ᵥ s₁.center) := by
    rw [← vsub_sub_vsub_cancel_right p (midpoint ℝ s₁.center s₂.center) s₁.center,
      midpoint_vsub_left, invOf_eq_inv]
  rw [power_sub_power_eq, hm, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

/-- `radicalCenter s₁ s₂ s₃` lies in the affine span of the three centers. -/
theorem radicalCenter_mem_affineSpan (s₁ s₂ s₃ : Sphere P) :
    radicalCenter s₁ s₂ s₃ ∈ affineSpan ℝ {s₁.center, s₂.center, s₃.center} := by
  rw [radicalCenter_def]
  dsimp only
  have hc₁ : s₁.center ∈ affineSpan ℝ ({s₁.center, s₂.center, s₃.center} : Set P) :=
    mem_affineSpan ℝ (Set.mem_insert s₁.center _)
  have hc₂ : s₂.center ∈ affineSpan ℝ ({s₁.center, s₂.center, s₃.center} : Set P) :=
    mem_affineSpan ℝ (Set.mem_insert_of_mem s₁.center (Set.mem_insert s₂.center _))
  have hc₃ : s₃.center ∈ affineSpan ℝ ({s₁.center, s₂.center, s₃.center} : Set P) :=
    mem_affineSpan ℝ
      (Set.mem_insert_of_mem s₁.center (Set.mem_insert_of_mem s₂.center (Set.mem_singleton _)))
  have hu₁ : s₂.center -ᵥ s₁.center ∈
      (affineSpan ℝ ({s₁.center, s₂.center, s₃.center} : Set P)).direction :=
    AffineSubspace.vsub_mem_direction hc₂ hc₁
  have hu₂ : s₃.center -ᵥ s₁.center ∈
      (affineSpan ℝ ({s₁.center, s₂.center, s₃.center} : Set P)).direction :=
    AffineSubspace.vsub_mem_direction hc₃ hc₁
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hu₁) (Submodule.smul_mem _ _ hu₂)) hc₁

/-- When the three centers are affinely independent, `radicalCenter s₁ s₂ s₃` lies on the radical
line of `s₁`, `s₂`, and `s₃`. -/
theorem radicalCenter_mem_radicalLine {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center]) :
    radicalCenter s₁ s₂ s₃ ∈ radicalLine s₁ s₂ s₃ := by
  let u₁ : V := s₂.center -ᵥ s₁.center
  let u₂ : V := s₃.center -ᵥ s₁.center
  let det : ℝ := ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2
  have hdet : det ≠ 0 := (gram_det_vsub_pos_of_affineIndependent haff).ne'
  let b₁ : ℝ := (‖u₁‖ ^ 2 + s₁.radius ^ 2 - s₂.radius ^ 2) / 2
  let b₂ : ℝ := (‖u₂‖ ^ 2 + s₁.radius ^ 2 - s₃.radius ^ 2) / 2
  let t₁ : ℝ := (b₁ * ‖u₂‖ ^ 2 - b₂ * ⟪u₁, u₂⟫) / det
  let t₂ : ℝ := (‖u₁‖ ^ 2 * b₂ - ⟪u₁, u₂⟫ * b₁) / det
  let z : P := radicalCenter s₁ s₂ s₃
  have hv : z -ᵥ s₁.center = t₁ • u₁ + t₂ • u₂ := by
    dsimp [z, radicalCenter]
    exact vadd_vsub _ _
  have h₁₂ : s₁.power z = s₂.power z := by
    rw [← sub_eq_zero, power_sub_power_eq_vsub_left]
    change 2 * ⟪z -ᵥ s₁.center, u₁⟫ - (‖u₁‖ ^ 2 + s₁.radius ^ 2 - s₂.radius ^ 2) = 0
    rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm (x := u₁) (y := u₂)]
    dsimp [t₁, t₂, b₁, b₂]
    field_simp [hdet]
    ring
  have h₁₃ : s₁.power z = s₃.power z := by
    rw [← sub_eq_zero, power_sub_power_eq_vsub_left]
    change 2 * ⟪z -ᵥ s₁.center, u₂⟫ - (‖u₂‖ ^ 2 + s₁.radius ^ 2 - s₃.radius ^ 2) = 0
    rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    dsimp [t₁, t₂, b₁, b₂]
    field_simp [hdet]
    ring
  exact mem_radicalLine_iff.mpr ⟨h₁₂, h₁₂.symm.trans h₁₃⟩

/-- Any point lying simultaneously on the radical line and in the affine span of three affinely
independent centers equals `radicalCenter s₁ s₂ s₃`. -/
theorem eq_radicalCenter_of_mem {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center]) {p : P}
    (hp_rad : p ∈ radicalLine s₁ s₂ s₃)
    (hp_span : p ∈ affineSpan ℝ {s₁.center, s₂.center, s₃.center}) :
    p = radicalCenter s₁ s₂ s₃ := by
  let z := radicalCenter s₁ s₂ s₃
  have hz_rad : z ∈ radicalLine s₁ s₂ s₃ := radicalCenter_mem_radicalLine haff
  have hz_span : z ∈ affineSpan ℝ {s₁.center, s₂.center, s₃.center} :=
    radicalCenter_mem_affineSpan s₁ s₂ s₃
  have hv_dir : p -ᵥ z ∈ (affineSpan ℝ ({s₁.center, s₂.center, s₃.center} : Set P)).direction :=
    AffineSubspace.vsub_mem_direction hp_span hz_span
  rw [direction_affineSpan, vectorSpan_triple_eq_span_pair, Submodule.mem_span_pair] at hv_dir
  rcases hv_dir with ⟨α₁, α₂, hα⟩
  obtain ⟨h₁, -, h₃⟩ := inner_vsub_eq_zero_of_mem_radicalLine hz_rad hp_rad
  have hself : ⟪p -ᵥ z, p -ᵥ z⟫ = 0 := by
    calc
      ⟪p -ᵥ z, p -ᵥ z⟫
          = ⟪p -ᵥ z, α₁ • (s₂.center -ᵥ s₁.center) + α₂ • (s₃.center -ᵥ s₁.center)⟫ := by
            rw [hα]
      _ = α₁ * ⟪p -ᵥ z, s₂.center -ᵥ s₁.center⟫ +
            α₂ * ⟪p -ᵥ z, s₃.center -ᵥ s₁.center⟫ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = 0 := by rw [h₁, h₃, mul_zero, mul_zero, add_zero]
  exact vsub_eq_zero_iff_eq.mp (inner_self_eq_zero.mp hself)

/-- When the three centers are affinely independent, the radical line meets the affine span of the
centers in a unique point, namely `radicalCenter s₁ s₂ s₃`. -/
theorem existsUnique_mem_radicalLine_inter_affineSpan {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center]) :
    ∃! p, p ∈ radicalLine s₁ s₂ s₃ ∧ p ∈ affineSpan ℝ {s₁.center, s₂.center, s₃.center} :=
  ⟨radicalCenter s₁ s₂ s₃,
    ⟨radicalCenter_mem_radicalLine haff, radicalCenter_mem_affineSpan s₁ s₂ s₃⟩,
    fun _ ⟨hp₁, hp₂⟩ ↦ eq_radicalCenter_of_mem haff hp₁ hp₂⟩

/-- Equal power of `s₁`, `s₂`, and `s₃` at their radical center when their centers are affinely
independent. -/
theorem power_radicalCenter_eq {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center]) :
    s₁.power (radicalCenter s₁ s₂ s₃) = s₂.power (radicalCenter s₁ s₂ s₃) ∧
      s₂.power (radicalCenter s₁ s₂ s₃) = s₃.power (radicalCenter s₁ s₂ s₃) :=
  mem_radicalLine_iff.mp (radicalCenter_mem_radicalLine haff)

/-- When the three centers are affinely independent, their radical line is nonempty. -/
theorem radicalLine_nonempty_of_affineIndependent {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center]) :
    (radicalLine s₁ s₂ s₃ : Set P).Nonempty :=
  ⟨radicalCenter s₁ s₂ s₃, radicalCenter_mem_radicalLine haff⟩

/-- A point lies on the radical line of three spheres with affinely independent centers if and only
if its displacement from `radicalCenter s₁ s₂ s₃` is orthogonal to the vector span of the centers.
-/
theorem mem_radicalLine_iff_vsub_radicalCenter_mem_orthogonal {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center]) (x : P) :
    x ∈ radicalLine s₁ s₂ s₃ ↔
      x -ᵥ radicalCenter s₁ s₂ s₃ ∈ (vectorSpan ℝ {s₁.center, s₂.center, s₃.center})ᗮ := by
  let z := radicalCenter s₁ s₂ s₃
  have hz : z ∈ radicalLine s₁ s₂ s₃ := radicalCenter_mem_radicalLine haff
  rw [vectorSpan_triple_eq_span_pair, Submodule.mem_orthogonal]
  constructor
  · intro hx u hu
    rw [Submodule.mem_span_pair] at hu
    rcases hu with ⟨a, b, rfl⟩
    obtain ⟨h₁, -, h₃⟩ := inner_vsub_eq_zero_of_mem_radicalLine hz hx
    rw [real_inner_comm] at h₁ h₃
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h₁, h₃, mul_zero, mul_zero,
      add_zero]
  · intro hx
    have h₁ : ⟪x -ᵥ z, s₂.center -ᵥ s₁.center⟫ = 0 := by
      rw [real_inner_comm]
      exact hx _ (Submodule.subset_span (Set.mem_insert _ _))
    have h₃ : ⟪x -ᵥ z, s₃.center -ᵥ s₁.center⟫ = 0 := by
      rw [real_inner_comm]
      exact hx _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hpow := power_radicalCenter_eq haff
    have hx₁₂ : s₁.power x = s₂.power x := by
      rw [← sub_eq_zero, power_sub_power_eq_vsub_left,
        ← vsub_add_vsub_cancel x z s₁.center, inner_add_left, h₁, zero_add,
        ← power_sub_power_eq_vsub_left, hpow.1, sub_self]
    have hx₁₃ : s₁.power x = s₃.power x := by
      rw [← sub_eq_zero, power_sub_power_eq_vsub_left,
        ← vsub_add_vsub_cancel x z s₁.center, inner_add_left, h₃, zero_add,
        ← power_sub_power_eq_vsub_left, hpow.1.trans hpow.2, sub_self]
    exact mem_radicalLine_iff.mpr ⟨hx₁₂, hx₁₂.symm.trans hx₁₃⟩

/-- When the three centers are affinely independent, the direction of `radicalLine s₁ s₂ s₃` is
the orthogonal complement of `vectorSpan ℝ {s₁.center, s₂.center, s₃.center}`. -/
theorem direction_radicalLine_of_affineIndependent {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center]) :
    (radicalLine s₁ s₂ s₃).direction = (vectorSpan ℝ {s₁.center, s₂.center, s₃.center})ᗮ := by
  let z := radicalCenter s₁ s₂ s₃
  have hz : z ∈ radicalLine s₁ s₂ s₃ := radicalCenter_mem_radicalLine haff
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hz,
    mem_radicalLine_iff_vsub_radicalCenter_mem_orthogonal haff, vadd_vsub]

/-- Pythagorean power formula along the radical line for any sphere whose center lies in the
affine span of the three centers. -/
theorem power_eq_power_radicalCenter_add_dist_sq_of_center_mem {s₁ s₂ s₃ s : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center])
    (hs : s.center ∈ affineSpan ℝ {s₁.center, s₂.center, s₃.center})
    {x : P} (hx : x ∈ radicalLine s₁ s₂ s₃) :
    s.power x = s.power (radicalCenter s₁ s₂ s₃) + dist x (radicalCenter s₁ s₂ s₃) ^ 2 := by
  let z := radicalCenter s₁ s₂ s₃
  have horth : x -ᵥ z ∈ (vectorSpan ℝ {s₁.center, s₂.center, s₃.center})ᗮ :=
    (mem_radicalLine_iff_vsub_radicalCenter_mem_orthogonal haff x).mp hx
  have hdir : z -ᵥ s.center ∈ vectorSpan ℝ {s₁.center, s₂.center, s₃.center} := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (radicalCenter_mem_affineSpan s₁ s₂ s₃) hs
  have hinner : ⟪x -ᵥ z, z -ᵥ s.center⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp horth _ hdir
  have hdist : dist x s.center ^ 2 = dist x z ^ 2 + dist z s.center ^ 2 := by
    rw [dist_eq_norm_vsub V x s.center, dist_eq_norm_vsub V x z, dist_eq_norm_vsub V z s.center,
      ← vsub_add_vsub_cancel x z s.center, norm_add_sq_real, hinner]
    ring
  rw [power, power, hdist]
  ring

/-- Pythagorean power formula along the radical line with respect to `s₁`. -/
theorem power_left_eq_power_radicalCenter_add_dist_sq {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center])
    {x : P} (hx : x ∈ radicalLine s₁ s₂ s₃) :
    s₁.power x = s₁.power (radicalCenter s₁ s₂ s₃) + dist x (radicalCenter s₁ s₂ s₃) ^ 2 :=
  power_eq_power_radicalCenter_add_dist_sq_of_center_mem haff
    (mem_affineSpan ℝ (Set.mem_insert s₁.center _)) hx

/-- Pythagorean power formula along the radical line with respect to `s₂`. -/
theorem power_mid_eq_power_radicalCenter_add_dist_sq {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center])
    {x : P} (hx : x ∈ radicalLine s₁ s₂ s₃) :
    s₂.power x = s₂.power (radicalCenter s₁ s₂ s₃) + dist x (radicalCenter s₁ s₂ s₃) ^ 2 :=
  power_eq_power_radicalCenter_add_dist_sq_of_center_mem haff
    (mem_affineSpan ℝ (Set.mem_insert_of_mem s₁.center (Set.mem_insert s₂.center _))) hx

/-- Pythagorean power formula along the radical line with respect to `s₃`. -/
theorem power_right_eq_power_radicalCenter_add_dist_sq {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center])
    {x : P} (hx : x ∈ radicalLine s₁ s₂ s₃) :
    s₃.power x = s₃.power (radicalCenter s₁ s₂ s₃) + dist x (radicalCenter s₁ s₂ s₃) ^ 2 :=
  power_eq_power_radicalCenter_add_dist_sq_of_center_mem haff
    (mem_affineSpan ℝ
      (Set.mem_insert_of_mem s₁.center (Set.mem_insert_of_mem s₂.center (Set.mem_singleton _))))
    hx

/-- Swapping the first two spheres preserves the radical center when the centers are affinely
independent. -/
theorem radicalCenter_comm₁₂ {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center]) :
    radicalCenter s₁ s₂ s₃ = radicalCenter s₂ s₁ s₃ := by
  have haff' : AffineIndependent ℝ ![s₂.center, s₁.center, s₃.center] := by
    rw [← affineIndependent_equiv (Equiv.swap (0 : Fin 3) 1)]
    convert haff using 1
    ext x
    fin_cases x <;> rfl
  refine eq_radicalCenter_of_mem haff' ?_ ?_
  · rw [radicalLine_comm₁₂]
    exact radicalCenter_mem_radicalLine haff
  · rw [Set.insert_comm s₂.center s₁.center]
    exact radicalCenter_mem_affineSpan s₁ s₂ s₃

/-- Swapping the last two spheres preserves the radical center when the centers are affinely
independent. -/
theorem radicalCenter_comm₂₃ {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center]) :
    radicalCenter s₁ s₂ s₃ = radicalCenter s₁ s₃ s₂ := by
  have haff' : AffineIndependent ℝ ![s₁.center, s₃.center, s₂.center] := by
    rw [← affineIndependent_equiv (Equiv.swap (1 : Fin 3) 2)]
    convert haff using 1
    ext x
    fin_cases x <;> rfl
  refine eq_radicalCenter_of_mem haff' ?_ ?_
  · rw [radicalLine_comm₂₃]
    exact radicalCenter_mem_radicalLine haff
  · have hset : ({s₁.center, s₃.center, s₂.center} : Set P) =
        {s₁.center, s₂.center, s₃.center} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset]
    exact radicalCenter_mem_affineSpan s₁ s₂ s₃

/-- Cyclic permutation of the three spheres preserves the radical center when the centers are
affinely independent. -/
theorem radicalCenter_cycle {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center]) :
    radicalCenter s₁ s₂ s₃ = radicalCenter s₂ s₃ s₁ := by
  have haff' : AffineIndependent ℝ ![s₂.center, s₁.center, s₃.center] := by
    rw [← affineIndependent_equiv (Equiv.swap (0 : Fin 3) 1)]
    convert haff using 1
    ext x
    fin_cases x <;> rfl
  exact (radicalCenter_comm₁₂ haff).trans (radicalCenter_comm₂₃ haff')

/-- An affine isometry equivalence maps the radical center of three spheres with affinely
independent centers to the radical center of their image spheres. -/
theorem radicalCenter_map_sphere {V₂ P₂ : Type*} [NormedAddCommGroup V₂]
    [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]
    (e : P ≃ᵃⁱ[ℝ] P₂) (s₁ s₂ s₃ : Sphere P)
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center]) :
    e (radicalCenter s₁ s₂ s₃) =
      radicalCenter ⟨e s₁.center, s₁.radius⟩ ⟨e s₂.center, s₂.radius⟩
        ⟨e s₃.center, s₃.radius⟩ := by
  have haff' : AffineIndependent ℝ ![e s₁.center, e s₂.center, e s₃.center] := by
    have heq : (e.toAffineMap ∘ ![s₁.center, s₂.center, s₃.center]) =
        ![e s₁.center, e s₂.center, e s₃.center] := by
      ext i
      fin_cases i <;> rfl
    rw [← heq]
    exact (e.toAffineMap.affineIndependent_iff e.injective).mpr haff
  refine eq_radicalCenter_of_mem haff' ?_ ?_
  · rw [← radicalLine_map_sphere e s₁ s₂ s₃]
    exact AffineSubspace.mem_map_of_mem e.toAffineMap (radicalCenter_mem_radicalLine haff)
  · have himg : (e.toAffineMap '' ({s₁.center, s₂.center, s₃.center} : Set P)) =
        {e s₁.center, e s₂.center, e s₃.center} := by
      ext y
      simp
    rw [← himg, ← AffineSubspace.map_span]
    exact AffineSubspace.mem_map_of_mem e.toAffineMap (radicalCenter_mem_affineSpan s₁ s₂ s₃)

end Sphere

end RadicalLineGeneral

end PaperLib.EuclideanGeometry
