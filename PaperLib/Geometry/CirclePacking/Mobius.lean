module

public import PaperLib.Geometry.CirclePacking.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rotations and Disk Möbius Transformations of Circle Packings

This module develops planar rotations `rotateComplex` and disk automorphisms `diskMobius`
($z \mapsto e^{i\theta} (z + w) / (1 + \bar{w} z)$ with $\|w\| < 1$), proving:

1. Exact image formulas for open balls, closed balls, and spheres inside $\overline{\mathbb{D}}$
   (`diskMobiusCenter`, `diskMobiusRadius`, `image_diskMobius_ball`, `image_diskMobius_closedBall`,
   `image_diskMobius_sphere`).
2. Origin-centered circle radius contraction (`mobiusCircleCenter`, `mobiusCircleRadius`,
   `mobiusCircleRadius_le_self`, `mobiusCircleRadius_lt_self`,
   `one_add_half_log_inv_lt_of_mobius`) and the pure-rotation rigidity lemma: any `diskMobius θ w`
   mapping a disk centered at `0` (with `0 < r < 1`) to a disk centered at `0` must have `w = 0`,
   hence acts as `rotateComplex θ` on centers and preserves all radii
   (`eq_zero_of_diskMobiusCenter_zero_eq_zero`, `diskMobiusCenter_zero_param`,
   `diskMobiusRadius_zero_param`).
3. Full invariance of `CirclePacking`, `DiskCirclePacking`, `RootedDiskCirclePacking`,
   `IsTriangulationDiskPacking`, `IsRootedTriangulationPacking`, and
   `RespectsPlanarMapOrientation` under rotations, and invariance of `DiskCirclePacking` and
   `IsTriangulationDiskPacking` under arbitrary `diskMobius θ w`.
4. Explicit Möbius re-centering `recenterParam`, `DiskCirclePacking.recenterAt`,
   `IsTriangulationDiskPacking.recenterAt`, `DiskCirclePacking.r_le_recenterAt_r`, and
   `DiskCirclePacking.r_lt_recenterAt_r_of_ne_zero`.

## Main declarations

- `PlanarPacking.rotateComplex`, `PlanarPacking.rotateComplexHomeomorph`,
  `PlanarPacking.rotateComplex_neg_arg`, `PlanarPacking.real_axis_intersections_sub`,
  `PlanarPacking.RespectsPlanarMapOrientation.rotate`.
- `PlanarPacking.diskMobius`, `PlanarPacking.diskMobiusDenom`, `PlanarPacking.diskMobiusCenter`,
  `PlanarPacking.diskMobiusRadius`, `PlanarPacking.image_diskMobius_ball`,
  `PlanarPacking.image_diskMobius_closedBall`, `PlanarPacking.image_diskMobius_sphere`,
  `PlanarPacking.eq_zero_of_diskMobiusCenter_zero_eq_zero`,
  `PlanarPacking.diskMobiusCenter_zero_param`, `PlanarPacking.diskMobiusRadius_zero_param`.
- `PlanarPacking.mobiusCircleCenter`, `PlanarPacking.mobiusCircleRadius`,
  `PlanarPacking.mobiusCircleRadius_lt_self`, `PlanarPacking.one_add_half_log_inv_lt_of_mobius`.
- `PlanarPacking.DiskCirclePacking.diskMobius`,
  `PlanarPacking.IsTriangulationDiskPacking.diskMobius`,
  `PlanarPacking.recenterParam`, `PlanarPacking.DiskCirclePacking.recenterAt`,
  `PlanarPacking.IsTriangulationDiskPacking.recenterAt`,
  `PlanarPacking.DiskCirclePacking.r_le_recenterAt_r`,
  `PlanarPacking.DiskCirclePacking.r_lt_recenterAt_r_of_ne_zero`.
-/

@[expose] public section

namespace PlanarPacking

section ClosedUnitDiskHomeo

private lemma isClosed_closedUnitDisk : IsClosed closedUnitDisk := by
  rw [closedUnitDisk_def]
  exact Metric.isClosed_closedBall

private lemma image_image_eq_of_leftInvOn {f g : ℂ → ℂ} {S : Set ℂ}
    (hleft : Set.LeftInvOn g f closedUnitDisk) (hS : S ⊆ closedUnitDisk) :
    g '' (f '' S) = S := by
  ext x
  exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [hleft (hS hy)],
    fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hleft (hS hx)⟩⟩

private lemma image_closure_connectedComponentIn_of_closedUnitDisk_homeo
    {f g : ℂ → ℂ} (hf_maps : Set.MapsTo f closedUnitDisk closedUnitDisk)
    (hleft : Set.LeftInvOn g f closedUnitDisk) (hright : Set.RightInvOn g f closedUnitDisk)
    (hf_cont : ContinuousOn f closedUnitDisk) (hg_cont : ContinuousOn g closedUnitDisk)
    {S : Set ℂ} (hS : S ⊆ closedUnitDisk) {z : ℂ} (hz : z ∈ S) :
    f '' closure (connectedComponentIn S z) = closure (connectedComponentIn (f '' S) (f z)) := by
  have hcomp_sub : ∀ {f' : ℂ → ℂ} {S' : Set ℂ} {z' : ℂ},
      ContinuousOn f' closedUnitDisk → S' ⊆ closedUnitDisk → z' ∈ S' →
      f' '' connectedComponentIn S' z' ⊆ connectedComponentIn (f' '' S') (f' z') := by
    intro f' S' z' hf' hS' hz'
    have hcs := connectedComponentIn_subset S' z'
    exact ((isPreconnected_connectedComponentIn (F := S') (x := z')).image f'
      (hf'.mono (hcs.trans hS'))).subset_connectedComponentIn
        ⟨z', mem_connectedComponentIn hz', rfl⟩ (Set.image_mono hcs)
  have hcl_sub : ∀ {f' : ℂ → ℂ} {A' : Set ℂ},
      ContinuousOn f' closedUnitDisk → A' ⊆ closedUnitDisk →
      f' '' closure A' ⊆ closure (f' '' A') := by
    rintro f' A' hf' hA' _ ⟨x, hx, rfl⟩
    have hx_cl := isClosed_closedUnitDisk.closure_subset_iff.mpr hA' hx
    have : (nhdsWithin x A').NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact mem_closure_of_tendsto ((hf' x hx_cl).mono_left (nhdsWithin_mono x hA'))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun a ha ↦ ⟨a, ha, rfl⟩)
  have hfS_sub : f '' S ⊆ closedUnitDisk := by rintro _ ⟨x, hx, rfl⟩; exact hf_maps (hS hx)
  have hcomp_eq : f '' connectedComponentIn S z = connectedComponentIn (f '' S) (f z) := by
    refine Set.Subset.antisymm (hcomp_sub hf_cont hS hz) fun y hy ↦ ?_
    have hback := hcomp_sub hg_cont hfS_sub ⟨z, hz, rfl⟩
    rw [image_image_eq_of_leftInvOn hleft hS, hleft (hS hz)] at hback
    exact ⟨g y, hback ⟨y, hy, rfl⟩, hright (hfS_sub (connectedComponentIn_subset _ _ hy))⟩
  have hA : connectedComponentIn S z ⊆ closedUnitDisk := (connectedComponentIn_subset S z).trans hS
  have hfA_sub : f '' connectedComponentIn S z ⊆ closedUnitDisk := by
    rintro _ ⟨x, hx, rfl⟩; exact hf_maps (hA hx)
  rw [← hcomp_eq]
  refine Set.Subset.antisymm (hcl_sub hf_cont hA) fun y hy ↦ ?_
  have hback := hcl_sub hg_cont hfA_sub
  rw [image_image_eq_of_leftInvOn hleft hA] at hback
  exact ⟨g y, hback ⟨y, hy, rfl⟩,
    hright (isClosed_closedUnitDisk.closure_subset_iff.mpr hfA_sub hy)⟩

end ClosedUnitDiskHomeo

section Rotations

/-- Rotation of a complex number `z` by angle `θ : ℝ`, defined as `e^{iθ} z`. -/
noncomputable def rotateComplex (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) * z

/-- Definitional unfolding of `rotateComplex`. -/
lemma rotateComplex_def (θ : ℝ) (z : ℂ) :
    rotateComplex θ z = Complex.exp ((θ : ℂ) * Complex.I) * z := rfl

@[simp]
lemma rotateComplex_zero (θ : ℝ) : rotateComplex θ 0 = 0 := by
  simp [rotateComplex]

@[simp]
lemma rotateComplex_zero_angle (z : ℂ) : rotateComplex 0 z = z := by
  simp [rotateComplex]

/-- Composition of rotations adds the angles. -/
lemma rotateComplex_rotateComplex (θ₁ θ₂ : ℝ) (z : ℂ) :
    rotateComplex θ₁ (rotateComplex θ₂ z) = rotateComplex (θ₁ + θ₂) z := by
  simp only [rotateComplex, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_add, add_mul]

@[simp]
lemma rotateComplex_neg_cancel_left (θ : ℝ) (z : ℂ) :
    rotateComplex (-θ) (rotateComplex θ z) = z := by
  rw [rotateComplex_rotateComplex, neg_add_cancel, rotateComplex_zero_angle]

@[simp]
lemma rotateComplex_neg_cancel_right (θ : ℝ) (z : ℂ) :
    rotateComplex θ (rotateComplex (-θ) z) = z := by
  rw [rotateComplex_rotateComplex, add_neg_cancel, rotateComplex_zero_angle]

@[simp]
lemma norm_rotateComplex (θ : ℝ) (z : ℂ) : ‖rotateComplex θ z‖ = ‖z‖ := by
  rw [rotateComplex, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

@[simp]
lemma dist_rotateComplex (θ : ℝ) (z₁ z₂ : ℂ) :
    dist (rotateComplex θ z₁) (rotateComplex θ z₂) = dist z₁ z₂ := by
  rw [rotateComplex, rotateComplex, dist_eq_norm, ← mul_sub, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]

@[simp]
lemma rotateComplex_neg (θ : ℝ) (z : ℂ) : rotateComplex θ (-z) = -rotateComplex θ z :=
  mul_neg _ _

/-- Rotating both numerator and denominator by the same angle leaves their quotient unchanged. -/
lemma rotateComplex_div (θ : ℝ) (z w : ℂ) :
    rotateComplex θ z / rotateComplex θ w = z / w :=
  mul_div_mul_left z w (Complex.exp_ne_zero _)

/-- Rotating a nonzero complex number commutes with `unitDir`. -/
lemma unitDir_rotateComplex (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    unitDir (rotateComplex θ z) = rotateComplex θ (unitDir z) := by
  have hrot_ne : rotateComplex θ z ≠ 0 := by
    rw [rotateComplex]; exact mul_ne_zero (Complex.exp_ne_zero _) hz
  rw [unitDir_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hrot_ne),
    unitDir_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hz), norm_rotateComplex,
    rotateComplex, rotateComplex, mul_div_assoc]

/-- Rotating any complex number `z` by `-Complex.arg z` places it on the non-negative real axis at
`‖z‖`. -/
lemma rotateComplex_neg_arg (z : ℂ) : rotateComplex (-Complex.arg z) z = (‖z‖ : ℂ) := by
  calc rotateComplex (-Complex.arg z) z
    _ = Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) *
        ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
      rw [rotateComplex, Complex.norm_mul_exp_arg_mul_I]
    _ = (‖z‖ : ℂ) * Complex.exp ((((-Complex.arg z : ℝ) : ℂ) * Complex.I) +
        (Complex.arg z : ℂ) * Complex.I) := by rw [Complex.exp_add]; ring
    _ = (‖z‖ : ℂ) := by
      have h0 : ((-Complex.arg z : ℝ) : ℂ) * Complex.I + (Complex.arg z : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, mul_one]

/-- The two intersection points `t₁ = ‖c v‖ - r v` and `t₂ = ‖c v‖ + r v` of the rotated circle
`C_v` with the real axis satisfy `t₂ - t₁ = 2 * r v`. -/
lemma real_axis_intersections_sub {V : Type*} (c : V → ℂ) (r : V → ℝ) (v : V) :
    (‖c v‖ + r v) - (‖c v‖ - r v) = 2 * r v := by
  ring

/-- Rotation by angle `θ` as a homeomorphism `ℂ ≃ₜ ℂ`. -/
noncomputable def rotateComplexHomeomorph (θ : ℝ) : ℂ ≃ₜ ℂ where
  toFun := rotateComplex θ
  invFun := rotateComplex (-θ)
  left_inv := rotateComplex_neg_cancel_left θ
  right_inv := rotateComplex_neg_cancel_right θ
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

@[simp]
lemma rotateComplexHomeomorph_apply (θ : ℝ) (z : ℂ) :
    rotateComplexHomeomorph θ z = rotateComplex θ z := rfl

@[simp]
lemma rotateComplexHomeomorph_symm_apply (θ : ℝ) (z : ℂ) :
    (rotateComplexHomeomorph θ).symm z = rotateComplex (-θ) z := rfl

private lemma rotateComplex_injective (θ : ℝ) : Function.Injective (rotateComplex θ) :=
  (rotateComplexHomeomorph θ).injective

private lemma image_rotateComplex_closedBall (θ : ℝ) (a : ℂ) (s : ℝ) :
    rotateComplex θ '' Metric.closedBall a s = Metric.closedBall (rotateComplex θ a) s := by
  ext z
  refine ⟨by rintro ⟨x, hx, rfl⟩; simpa [Metric.mem_closedBall] using hx, fun hz ↦ ?_⟩
  refine ⟨rotateComplex (-θ) z, ?_, rotateComplex_neg_cancel_right θ z⟩
  rw [Metric.mem_closedBall] at hz ⊢
  simpa [← dist_rotateComplex θ (rotateComplex (-θ) z) a] using hz

private lemma image_rotateComplex_packingIntersticeComplement {V : Type*} (c : V → ℂ) (r : V → ℝ)
    (θ : ℝ) :
    rotateComplex θ '' packingIntersticeComplement c r =
      packingIntersticeComplement (fun u ↦ rotateComplex θ (c u)) r := by
  ext z
  refine ⟨by rintro ⟨x, hx, rfl⟩; rw [mem_packingIntersticeComplement] at hx ⊢; simpa using hx,
    fun hz ↦ ?_⟩
  refine ⟨rotateComplex (-θ) z, ?_, rotateComplex_neg_cancel_right θ z⟩
  rw [mem_packingIntersticeComplement] at hz ⊢
  exact ⟨by simpa using hz.1, fun u ↦ by
    simpa [← dist_rotateComplex θ (rotateComplex (-θ) z) (c u)] using hz.2 u⟩

private lemma rotate_interstice_pull {V : Type*} (c : V → ℂ) (r : V → ℝ) (θ : ℝ)
    {z : ℂ} (hz : z ∈ packingIntersticeComplement (fun u ↦ rotateComplex θ (c u)) r) :
    rotateComplex (-θ) z ∈ packingIntersticeComplement c r ∧
    rotateComplex θ ''
        closure (connectedComponentIn (packingIntersticeComplement c r) (rotateComplex (-θ) z)) =
      closure (connectedComponentIn
        (packingIntersticeComplement (fun u ↦ rotateComplex θ (c u)) r) z) := by
  have hz₀ : rotateComplex (-θ) z ∈ packingIntersticeComplement c r := by
    rw [← image_rotateComplex_packingIntersticeComplement c r θ] at hz
    rcases hz with ⟨x, hx, rfl⟩
    simpa using hx
  refine ⟨hz₀, ?_⟩
  have hmaps : Set.MapsTo (rotateComplex θ) closedUnitDisk closedUnitDisk := fun x hx ↦ by
    rw [mem_closedUnitDisk] at hx ⊢; simpa using hx
  have hsub : packingIntersticeComplement c r ⊆ closedUnitDisk := fun x hx ↦
    mem_closedUnitDisk.mpr (mem_packingIntersticeComplement.mp hx).1.le
  have hcl := image_closure_connectedComponentIn_of_closedUnitDisk_homeo (g := rotateComplex (-θ))
    hmaps (fun x _ ↦ rotateComplex_neg_cancel_left θ x)
    (fun x _ ↦ rotateComplex_neg_cancel_right θ x)
    (rotateComplexHomeomorph θ).continuous.continuousOn
    (rotateComplexHomeomorph (-θ)).continuous.continuousOn hsub hz₀
  rwa [image_rotateComplex_packingIntersticeComplement, rotateComplex_neg_cancel_right] at hcl

private lemma rotate_pull_meet_closedBall {V : Type*} (c : V → ℂ) (r : V → ℝ) (θ : ℝ)
    {z : ℂ} (hz : z ∈ packingIntersticeComplement (fun u ↦ rotateComplex θ (c u)) r) (u : V)
    (hu : (closure (connectedComponentIn
      (packingIntersticeComplement (fun x ↦ rotateComplex θ (c x)) r) z) ∩
      Metric.closedBall (rotateComplex θ (c u)) (r u)).Nonempty) :
    (closure (connectedComponentIn (packingIntersticeComplement c r) (rotateComplex (-θ) z)) ∩
      Metric.closedBall (c u) (r u)).Nonempty := by
  rcases hu with ⟨p, hp_cl, hp_ball⟩
  rw [← (rotate_interstice_pull c r θ hz).2] at hp_cl
  rw [← image_rotateComplex_closedBall] at hp_ball
  rcases hp_cl with ⟨x, hx, rfl⟩
  rcases hp_ball with ⟨y, hy, hyx⟩
  exact ⟨x, hx, (rotateComplex_injective θ hyx.symm) ▸ hy⟩

variable {V : Type*} {G : SimpleGraph V} {boundary : Set V} {ρ : V} {c : V → ℂ} {r : V → ℝ}

/-- Rotating all circle centers by angle `θ` preserves `CirclePacking` with the same radii `r`. -/
lemma CirclePacking.rotate (hp : CirclePacking G c r) (θ : ℝ) :
    CirclePacking G (fun v ↦ rotateComplex θ (c v)) r :=
  CirclePacking.of_add_r_le_dist hp.r_pos
    (fun _ _ hne ↦ by simpa using hp.add_r_le_dist hne)
    (fun _ _ hne ↦ by simpa using hp.adj_iff_tangent hne)

/-- Rotating all circle centers by angle `θ` preserves `DiskCirclePacking` with the same radii
`r`. -/
lemma DiskCirclePacking.rotate (hp : DiskCirclePacking G boundary c r) (θ : ℝ) :
    DiskCirclePacking G boundary (fun v ↦ rotateComplex θ (c v)) r where
  toCirclePacking := hp.toCirclePacking.rotate θ
  boundary_tangent v hv := by simpa using hp.boundary_tangent hv
  interior_in_disk v hv := by simpa using hp.interior_in_disk hv

/-- Rotating all circle centers by angle `θ` preserves `RootedDiskCirclePacking` with the same
radii `r`. -/
lemma RootedDiskCirclePacking.rotate (hp : RootedDiskCirclePacking G boundary ρ c r) (θ : ℝ) :
    RootedDiskCirclePacking G boundary ρ (fun v ↦ rotateComplex θ (c v)) r where
  toDiskCirclePacking := hp.toDiskCirclePacking.rotate θ
  root_not_mem_boundary := hp.root_not_mem_boundary
  center_root := by simp [hp.center_root]

/-- Given a rooted disk circle packing and any vertex `v`, rotating by `-Complex.arg (c v)` yields
a rooted disk circle packing with the same radii. -/
lemma RootedDiskCirclePacking.rotate_neg_arg (hp : RootedDiskCirclePacking G boundary ρ c r)
    (v : V) :
    RootedDiskCirclePacking G boundary ρ (fun u ↦ rotateComplex (-Complex.arg (c v)) (c u)) r :=
  hp.rotate (-Complex.arg (c v))

/-- Rotating all circle centers by angle `θ` preserves `IsTriangulationDiskPacking` with the same
radii `r`. -/
lemma IsTriangulationDiskPacking.rotate (hp : IsTriangulationDiskPacking G boundary c r) (θ : ℝ) :
    IsTriangulationDiskPacking G boundary (fun v ↦ rotateComplex θ (c v)) r where
  toDiskCirclePacking := hp.toDiskCirclePacking.rotate θ
  interstice_adj z hz u v hne hu hv :=
    hp.interstice_adj _ (rotate_interstice_pull c r θ hz).1 hne
      (rotate_pull_meet_closedBall c r θ hz u hu) (rotate_pull_meet_closedBall c r θ hz v hv)
  interstice_boundary z hz hcirc u hu := by
    obtain ⟨hz₀, hcl⟩ := rotate_interstice_pull c r θ hz
    have hcirc₀ :
        (closure (connectedComponentIn (packingIntersticeComplement c r) (rotateComplex (-θ) z)) ∩
          unitCircle).Nonempty := by
      rcases hcirc with ⟨p, hp_cl, hp_c⟩
      rw [← hcl] at hp_cl
      rcases hp_cl with ⟨x, hx, rfl⟩
      rw [mem_unitCircle, norm_rotateComplex] at hp_c
      exact ⟨x, hx, mem_unitCircle.mpr hp_c⟩
    exact hp.interstice_boundary _ hz₀ hcirc₀ (rotate_pull_meet_closedBall c r θ hz u hu)

/-- Rotating all circle centers by angle `θ` preserves `IsRootedTriangulationPacking` with the same
radii `r`. -/
lemma IsRootedTriangulationPacking.rotate
    (hp : IsRootedTriangulationPacking G boundary ρ c r) (θ : ℝ) :
    IsRootedTriangulationPacking G boundary ρ (fun v ↦ rotateComplex θ (c v)) r where
  toRootedDiskCirclePacking := hp.toRootedDiskCirclePacking.rotate θ
  interstice_adj := (hp.toIsTriangulationDiskPacking.rotate θ).interstice_adj
  interstice_boundary := (hp.toIsTriangulationDiskPacking.rotate θ).interstice_boundary
  interstice_halfPlane z hz := by
    obtain ⟨hz₀, hcl⟩ := rotate_interstice_pull c r θ hz
    rcases hp.interstice_halfPlane _ hz₀ with ⟨w, hw0, hp_re, hu_re⟩
    refine ⟨rotateComplex θ w, fun h0 ↦ hw0 (rotateComplex_injective θ (by simpa using h0)),
      fun p hp_cl ↦ ?_, fun u hu_ne hu_meet ↦ ?_⟩
    · rw [← hcl] at hp_cl
      rcases hp_cl with ⟨x, hx, rfl⟩
      rw [rotateComplex_div]
      exact hp_re x hx
    · rw [rotateComplex_div]
      exact hu_re u hu_ne (rotate_pull_meet_closedBall c r θ hz u hu_meet)

/-- Given a rooted triangulation packing and any vertex `v`, rotating by `-Complex.arg (c v)` yields
a rooted triangulation packing with the same radii. -/
lemma IsRootedTriangulationPacking.rotate_neg_arg
    (hp : IsRootedTriangulationPacking G boundary ρ c r) (v : V) :
    IsRootedTriangulationPacking G boundary ρ
      (fun u ↦ rotateComplex (-Complex.arg (c v)) (c u)) r :=
  hp.rotate (-Complex.arg (c v))

/-- Rotating all circle centers by angle `θ` preserves `RespectsPlanarMapOrientation`, provided
every outer-face vertex has nonzero center. -/
lemma RespectsPlanarMapOrientation.rotate {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (ho : RespectsPlanarMapOrientation M d_out c)
    (houter_ne : ∀ ⦃v : V⦄, SimpleGraph.onOuter M d_out v → c v ≠ 0) (θ : ℝ) :
    RespectsPlanarMapOrientation M d_out (fun v ↦ rotateComplex θ (c v)) where
  rot_ccw d d' hfst hne hne_rot := by
    have hsub : ∀ x y : V,
        rotateComplex θ (c x) - rotateComplex θ (c y) =
          Complex.exp ((θ : ℂ) * Complex.I) * (c x - c y) := fun x y ↦ by
      simp [rotateComplex, mul_sub]
    rw [hsub, hsub, hsub, ccwAngle_mul_left (Complex.exp_ne_zero _),
      ccwAngle_mul_left (Complex.exp_ne_zero _)]
    exact ho.rot_ccw hfst hne hne_rot
  outer_ccw d d' hd hd' hne hne_face := by
    have hc_d : c d.fst ≠ 0 := houter_ne ⟨d, hd, rfl⟩
    have hc_f : c (M.facePerm d).fst ≠ 0 := houter_ne ⟨M.facePerm d, hd.trans ⟨1, by simp⟩, rfl⟩
    have hc_d' : c d'.fst ≠ 0 := houter_ne ⟨d', hd', rfl⟩
    rw [unitDir_rotateComplex θ hc_d, unitDir_rotateComplex θ hc_f, unitDir_rotateComplex θ hc_d']
    simp only [rotateComplex]
    rw [ccwAngle_mul_left (Complex.exp_ne_zero _), ccwAngle_mul_left (Complex.exp_ne_zero _)]
    exact ho.outer_ccw hd hd' hne hne_face

/-- Rotating all circle centers by angle `θ` preserves `IsOrientedRootedTriangulationPacking`. -/
lemma IsOrientedRootedTriangulationPacking.rotate {M : SimpleGraph.PlanarMap G} {d_out : G.Dart}
    (hp : IsOrientedRootedTriangulationPacking M d_out ρ c r) (θ : ℝ) :
    IsOrientedRootedTriangulationPacking M d_out ρ (fun v ↦ rotateComplex θ (c v)) r where
  toIsRootedTriangulationPacking := hp.toIsRootedTriangulationPacking.rotate θ
  rot_ccw := (hp.toRespectsPlanarMapOrientation.rotate
    (fun _ hv ↦ hp.center_ne_zero_of_ne (fun h ↦ hp.root_not_mem_boundary (h ▸ hv))) θ).rot_ccw
  outer_ccw := (hp.toRespectsPlanarMapOrientation.rotate
    (fun _ hv ↦ hp.center_ne_zero_of_ne (fun h ↦ hp.root_not_mem_boundary (h ▸ hv))) θ).outer_ccw

end Rotations

section DiskMobius

/-- A Möbius transformation mapping the unit disk `𝔻` onto itself, given for `θ : ℝ` and `w : ℂ`
(with `‖w‖ < 1`) by `z ↦ e^{iθ} (z + w) / (1 + w̄ z)`. -/
noncomputable def diskMobius (θ : ℝ) (w z : ℂ) : ℂ :=
  rotateComplex θ ((z + w) / (1 + starRingEnd ℂ w * z))

/-- Definitional unfolding of `diskMobius`. -/
lemma diskMobius_def (θ : ℝ) (w z : ℂ) :
    diskMobius θ w z = rotateComplex θ ((z + w) / (1 + starRingEnd ℂ w * z)) := rfl

/-- Factoring `diskMobius θ w z` as a rotation applied to `diskMobius 0 w z`. -/
lemma diskMobius_eq_rotateComplex (θ : ℝ) (w z : ℂ) :
    diskMobius θ w z = rotateComplex θ (diskMobius 0 w z) := by
  simp [diskMobius]

@[simp]
lemma diskMobius_zero_zero (w : ℂ) : diskMobius 0 w 0 = w := by
  simp [diskMobius]

@[simp]
lemma diskMobius_neg_self (θ : ℝ) (w : ℂ) : diskMobius θ w (-w) = 0 := by
  simp [diskMobius]

/-- For `‖w‖ < 1` and `‖z‖ ≤ 1`, the product `starRingEnd ℂ w * z` has norm strictly less than
`1`. -/
lemma norm_conj_mul_lt_one {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖starRingEnd ℂ w * z‖ < 1 := by
  rw [norm_mul, Complex.norm_conj]
  calc ‖w‖ * ‖z‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg w)
    _ = ‖w‖ := mul_one ‖w‖
    _ < 1 := hw

/-- For `‖w‖ < 1` and `‖z‖ ≤ 1`, the denominator `1 + starRingEnd ℂ w * z` is non-zero. -/
lemma one_add_conj_mul_ne_zero {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 + starRingEnd ℂ w * z ≠ 0 := by
  intro h
  have h1 : starRingEnd ℂ w * z = -1 := eq_neg_of_add_eq_zero_right h
  have h2 : ‖starRingEnd ℂ w * z‖ = 1 := by rw [h1, norm_neg, norm_one]
  linarith [norm_conj_mul_lt_one hw hz]

/-- For `‖w‖ < 1` and `‖z‖ ≤ 1`, the norm `‖1 + starRingEnd ℂ w * z‖` is strictly positive. -/
lemma norm_one_add_conj_mul_pos {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    0 < ‖1 + starRingEnd ℂ w * z‖ :=
  norm_pos_iff.mpr (one_add_conj_mul_ne_zero hw hz)

/-- Fundamental algebraic identity for the Möbius numerator and denominator in `ℂ`:
`‖1 + w̄ z‖² - ‖z + w‖² = (1 - ‖w‖²) (1 - ‖z‖²)`. -/
lemma norm_one_add_conj_mul_sq_sub_norm_add_sq (w z : ℂ) :
    ‖1 + starRingEnd ℂ w * z‖ ^ 2 - ‖z + w‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Exact formula for `1 - ‖diskMobius θ w z‖²` when `‖w‖ < 1` and `‖z‖ ≤ 1`. -/
lemma one_sub_norm_diskMobius_sq (θ : ℝ) {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - ‖diskMobius θ w z‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + starRingEnd ℂ w * z‖ ^ 2 := by
  have hne : ‖1 + starRingEnd ℂ w * z‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_one_add_conj_mul_pos hw hz).ne'
  rw [diskMobius, norm_rotateComplex, norm_div, div_pow, one_sub_div hne,
    norm_one_add_conj_mul_sq_sub_norm_add_sq]

/-- If `‖w‖ < 1`, then `diskMobius θ w` maps the open unit disk `unitDisk` into `unitDisk`. -/
lemma diskMobius_mem_unitDisk (θ : ℝ) {w z : ℂ} (hw : ‖w‖ < 1) (hz : z ∈ unitDisk) :
    diskMobius θ w z ∈ unitDisk := by
  rw [mem_unitDisk] at hz ⊢
  have hpos : 0 < 1 - ‖diskMobius θ w z‖ ^ 2 := by
    rw [one_sub_norm_diskMobius_sq θ hw hz.le]
    exact div_pos (mul_pos (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg z]))
      (pow_pos (norm_one_add_conj_mul_pos hw hz.le) 2)
  nlinarith [norm_nonneg (diskMobius θ w z)]

/-- If `‖w‖ < 1`, then `diskMobius θ w` maps the unit circle `unitCircle` into `unitCircle`. -/
lemma diskMobius_mem_unitCircle (θ : ℝ) {w z : ℂ} (hw : ‖w‖ < 1) (hz : z ∈ unitCircle) :
    diskMobius θ w z ∈ unitCircle := by
  rw [mem_unitCircle] at hz ⊢
  have h0 : 1 - ‖diskMobius θ w z‖ ^ 2 = 0 := by
    rw [one_sub_norm_diskMobius_sq θ hw hz.le, hz, one_pow, sub_self, mul_zero, zero_div]
  nlinarith [norm_nonneg (diskMobius θ w z)]

/-- If `‖w‖ < 1`, then `diskMobius θ w` maps `closedUnitDisk` into `closedUnitDisk`. -/
lemma diskMobius_mem_closedUnitDisk (θ : ℝ) {w z : ℂ} (hw : ‖w‖ < 1) (hz : z ∈ closedUnitDisk) :
    diskMobius θ w z ∈ closedUnitDisk := by
  rw [mem_closedUnitDisk] at hz ⊢
  have hnonneg : 0 ≤ 1 - ‖diskMobius θ w z‖ ^ 2 := by
    rw [one_sub_norm_diskMobius_sq θ hw hz]
    exact div_nonneg (mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg z]))
      (sq_nonneg _)
  nlinarith [norm_nonneg (diskMobius θ w z)]

private lemma diskMobius_zero_neg_cancel_left {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    diskMobius 0 (-w) (diskMobius 0 w z) = z := by
  have hd1 : 1 + starRingEnd ℂ w * z ≠ 0 := one_add_conj_mul_ne_zero hw hz
  have hw_conj : 1 - starRingEnd ℂ w * w ≠ 0 := by
    have hmul : starRingEnd ℂ w * w = (‖w‖ ^ 2 : ℝ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul]
    exact_mod_cast (by nlinarith [norm_nonneg w] : (1 : ℝ) - ‖w‖ ^ 2 ≠ 0)
  simp only [diskMobius, rotateComplex_zero_angle, map_neg]
  have hnum : (z + w) / (1 + starRingEnd ℂ w * z) + -w =
      z * (1 - starRingEnd ℂ w * w) / (1 + starRingEnd ℂ w * z) := by
    rw [div_add' _ _ _ hd1, div_eq_div_iff hd1 hd1]; ring
  have hden : 1 + -starRingEnd ℂ w * ((z + w) / (1 + starRingEnd ℂ w * z)) =
      (1 - starRingEnd ℂ w * w) / (1 + starRingEnd ℂ w * z) := by
    rw [← mul_div_assoc, one_add_div hd1, div_eq_div_iff hd1 hd1]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hd1, mul_div_cancel_right₀ z hw_conj]

private lemma diskMobius_inv_left_eq_zero (θ : ℝ) (w z : ℂ) :
    diskMobius (-θ) (-rotateComplex θ w) (diskMobius θ w z) =
      diskMobius 0 (-w) (diskMobius 0 w z) := by
  simp only [diskMobius, rotateComplex_zero_angle, map_neg]
  have hexp :
      -starRingEnd ℂ (rotateComplex θ w) *
        rotateComplex θ ((z + w) / (1 + starRingEnd ℂ w * z)) =
      -starRingEnd ℂ w * ((z + w) / (1 + starRingEnd ℂ w * z)) := by
    dsimp [rotateComplex]
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    calc -(Complex.exp (-((θ : ℂ) * Complex.I)) * starRingEnd ℂ w) *
          (Complex.exp ((θ : ℂ) * Complex.I) * ((z + w) / (1 + starRingEnd ℂ w * z)))
      _ = (Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (-starRingEnd ℂ w * ((z + w) / (1 + starRingEnd ℂ w * z))) := by ring
      _ = -starRingEnd ℂ w * ((z + w) / (1 + starRingEnd ℂ w * z)) := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hexp]
  have hdiv : (rotateComplex θ ((z + w) / (1 + starRingEnd ℂ w * z)) + -rotateComplex θ w) /
        (1 + -starRingEnd ℂ w * ((z + w) / (1 + starRingEnd ℂ w * z))) =
      rotateComplex θ (((z + w) / (1 + starRingEnd ℂ w * z) + -w) /
        (1 + -starRingEnd ℂ w * ((z + w) / (1 + starRingEnd ℂ w * z)))) := by
    dsimp [rotateComplex]; ring
  rw [hdiv, rotateComplex_neg_cancel_left]

/-- Explicit left inverse of `diskMobius θ w` on the closed unit disk:
`diskMobius (-θ) (-rotateComplex θ w) (diskMobius θ w z) = z`. -/
lemma diskMobius_inv_left (θ : ℝ) {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    diskMobius (-θ) (-rotateComplex θ w) (diskMobius θ w z) = z := by
  rw [diskMobius_inv_left_eq_zero, diskMobius_zero_neg_cancel_left hw hz]

/-- Explicit right inverse of `diskMobius θ w` on the closed unit disk:
`diskMobius θ w (diskMobius (-θ) (-rotateComplex θ w) z) = z`. -/
lemma diskMobius_inv_right (θ : ℝ) {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    diskMobius θ w (diskMobius (-θ) (-rotateComplex θ w) z) = z := by
  have hw' : ‖-rotateComplex θ w‖ < 1 := by simpa using hw
  simpa using diskMobius_inv_left (-θ) hw' hz

/-- For `‖w‖ < 1`, `diskMobius θ w` is continuous on the closed unit disk `closedUnitDisk`. -/
lemma continuousOn_diskMobius_closedUnitDisk (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (diskMobius θ w) closedUnitDisk := by
  change ContinuousOn (fun z ↦ Complex.exp ((θ : ℂ) * Complex.I) *
    ((z + w) / (1 + starRingEnd ℂ w * z))) closedUnitDisk
  exact continuousOn_const.mul ((continuousOn_id.add continuousOn_const).div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    (fun z hz ↦ one_add_conj_mul_ne_zero hw (mem_closedUnitDisk.mp hz)))

private lemma diskMobius_injOn_closedUnitDisk (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    Set.InjOn (diskMobius θ w) closedUnitDisk := fun x hx y hy hxy ↦ by
  have := congrArg (diskMobius (-θ) (-rotateComplex θ w)) hxy
  rwa [diskMobius_inv_left θ hw (mem_closedUnitDisk.mp hx),
    diskMobius_inv_left θ hw (mem_closedUnitDisk.mp hy)] at this

private lemma image_diskMobius_eq_of_iff (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) {S T : Set ℂ}
    (hS : S ⊆ closedUnitDisk) (hT : T ⊆ closedUnitDisk)
    (hiff : ∀ z, ‖z‖ ≤ 1 → (diskMobius θ w z ∈ T ↔ z ∈ S)) :
    diskMobius θ w '' S = T := by
  have hw' : ‖-rotateComplex θ w‖ < 1 := by simpa using hw
  ext u
  refine ⟨by rintro ⟨z, hz, rfl⟩; exact (hiff z (mem_closedUnitDisk.mp (hS hz))).mpr hz,
    fun hu ↦ ?_⟩
  have hu1 : ‖u‖ ≤ 1 := mem_closedUnitDisk.mp (hT hu)
  refine ⟨diskMobius (-θ) (-rotateComplex θ w) u, ?_, diskMobius_inv_right θ hw hu1⟩
  have hz1 : ‖diskMobius (-θ) (-rotateComplex θ w) u‖ ≤ 1 :=
    mem_closedUnitDisk.mp (diskMobius_mem_closedUnitDisk (-θ) hw' (hT hu))
  rw [← hiff _ hz1, diskMobius_inv_right θ hw hu1]
  exact hu

/-- For `‖w‖ < 1`, `diskMobius θ w` maps `unitDisk` onto `unitDisk`. -/
lemma image_diskMobius_unitDisk (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    diskMobius θ w '' unitDisk = unitDisk :=
  image_diskMobius_eq_of_iff θ hw unitDisk_subset_closedUnitDisk unitDisk_subset_closedUnitDisk
    fun z hz ↦ ⟨fun h ↦ by
      have hw' : ‖-rotateComplex θ w‖ < 1 := by simpa using hw
      have h' := diskMobius_mem_unitDisk (-θ) hw' h
      rwa [diskMobius_inv_left θ hw hz] at h',
      diskMobius_mem_unitDisk θ hw⟩

/-- For `‖w‖ < 1`, `diskMobius θ w` maps `unitCircle` onto `unitCircle`. -/
lemma image_diskMobius_unitCircle (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    diskMobius θ w '' unitCircle = unitCircle :=
  image_diskMobius_eq_of_iff θ hw unitCircle_subset_closedUnitDisk unitCircle_subset_closedUnitDisk
    fun z hz ↦ ⟨fun h ↦ by
      have hw' : ‖-rotateComplex θ w‖ < 1 := by simpa using hw
      have h' := diskMobius_mem_unitCircle (-θ) hw' h
      rwa [diskMobius_inv_left θ hw hz] at h',
      diskMobius_mem_unitCircle θ hw⟩

/-- For `‖w‖ < 1`, `diskMobius θ w` maps `closedUnitDisk` onto `closedUnitDisk`. -/
lemma image_diskMobius_closedUnitDisk (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    diskMobius θ w '' closedUnitDisk = closedUnitDisk :=
  image_diskMobius_eq_of_iff θ hw Set.Subset.rfl Set.Subset.rfl fun _ hz ↦
    ⟨fun _ ↦ mem_closedUnitDisk.mpr hz, diskMobius_mem_closedUnitDisk θ hw⟩

end DiskMobius

section GeneralMobiusDiskImage

/-- Denominator `‖1 + a w̄‖² - r² ‖w‖²` appearing in the Möbius image of a disk of center `a` and
radius `r` under `diskMobius θ w`. -/
noncomputable def diskMobiusDenom (w a : ℂ) (r : ℝ) : ℝ :=
  ‖1 + a * starRingEnd ℂ w‖ ^ 2 - r ^ 2 * ‖w‖ ^ 2

/-- Definitional unfolding of `diskMobiusDenom`. -/
lemma diskMobiusDenom_def (w a : ℂ) (r : ℝ) :
    diskMobiusDenom w a r = ‖1 + a * starRingEnd ℂ w‖ ^ 2 - r ^ 2 * ‖w‖ ^ 2 := rfl

/-- Center of the image of `Metric.ball a r` under `diskMobius θ w`. -/
noncomputable def diskMobiusCenter (θ : ℝ) (w a : ℂ) (r : ℝ) : ℂ :=
  rotateComplex θ
    (((1 + starRingEnd ℂ a * w) * (a + w) - ((r ^ 2 : ℝ) : ℂ) * w) /
      ((diskMobiusDenom w a r : ℝ) : ℂ))

/-- Definitional unfolding of `diskMobiusCenter`. -/
lemma diskMobiusCenter_def (θ : ℝ) (w a : ℂ) (r : ℝ) :
    diskMobiusCenter θ w a r =
      rotateComplex θ
        (((1 + starRingEnd ℂ a * w) * (a + w) - ((r ^ 2 : ℝ) : ℂ) * w) /
          ((diskMobiusDenom w a r : ℝ) : ℂ)) := rfl

/-- Radius of the image of `Metric.ball a r` under `diskMobius θ w`. -/
noncomputable def diskMobiusRadius (w a : ℂ) (r : ℝ) : ℝ :=
  r * (1 - ‖w‖ ^ 2) / diskMobiusDenom w a r

/-- Definitional unfolding of `diskMobiusRadius`. -/
lemma diskMobiusRadius_def (w a : ℂ) (r : ℝ) :
    diskMobiusRadius w a r = r * (1 - ‖w‖ ^ 2) / diskMobiusDenom w a r := rfl

@[simp]
lemma diskMobiusDenom_zero_param (a : ℂ) (r : ℝ) : diskMobiusDenom 0 a r = 1 := by
  simp [diskMobiusDenom]

@[simp]
lemma diskMobiusCenter_zero_param (θ : ℝ) (a : ℂ) (r : ℝ) :
    diskMobiusCenter θ 0 a r = rotateComplex θ a := by
  simp [diskMobiusCenter]

@[simp]
lemma diskMobiusRadius_zero_param (a : ℂ) (r : ℝ) : diskMobiusRadius 0 a r = r := by
  simp [diskMobiusRadius]

private lemma norm_one_add_mul_conj_ge {w a : ℂ} {r : ℝ} (ha : ‖a‖ + r ≤ 1) :
    1 - ‖w‖ + r * ‖w‖ ≤ ‖1 + a * starRingEnd ℂ w‖ := by
  have htri : 1 - ‖a‖ * ‖w‖ ≤ ‖1 + a * starRingEnd ℂ w‖ := by
    have h := norm_sub_le (1 + a * starRingEnd ℂ w) (a * starRingEnd ℂ w)
    rw [add_sub_cancel_right, norm_one, norm_mul, Complex.norm_conj] at h
    linarith
  have h1 : (‖a‖ + r) * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg w)
  linarith

/-- For `‖w‖ < 1`, `0 ≤ r`, and `‖a‖ + r ≤ 1`, the denominator `diskMobiusDenom w a r` is
strictly positive. -/
lemma diskMobiusDenom_pos {w a : ℂ} {r : ℝ} (hw : ‖w‖ < 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    0 < diskMobiusDenom w a r := by
  rw [diskMobiusDenom]
  have hgt : r * ‖w‖ < ‖1 + a * starRingEnd ℂ w‖ := by
    linarith [norm_one_add_mul_conj_ge (w := w) ha]
  have hrw : 0 ≤ r * ‖w‖ := mul_nonneg hr (norm_nonneg w)
  nlinarith

/-- For `‖w‖ < 1`, `0 < r`, and `‖a‖ + r ≤ 1`, `diskMobiusRadius w a r` is strictly positive. -/
lemma diskMobiusRadius_pos {w a : ℂ} {r : ℝ} (hw : ‖w‖ < 1) (hr : 0 < r) (ha : ‖a‖ + r ≤ 1) :
    0 < diskMobiusRadius w a r :=
  div_pos (mul_pos hr (by nlinarith [norm_nonneg w])) (diskMobiusDenom_pos hw hr.le ha)

/-- For `‖w‖ < 1`, `0 ≤ r`, and `‖a‖ + r ≤ 1`, `diskMobiusRadius w a r` is non-negative. -/
lemma diskMobiusRadius_nonneg {w a : ℂ} {r : ℝ} (hw : ‖w‖ < 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    0 ≤ diskMobiusRadius w a r :=
  div_nonneg (mul_nonneg hr (by nlinarith [norm_nonneg w])) (diskMobiusDenom_pos hw hr ha).le

private lemma diskMobius_sub_center_num_eq (w a z : ℂ) (r : ℝ) :
    (z + w) * ((diskMobiusDenom w a r : ℝ) : ℂ) -
      (1 + starRingEnd ℂ w * z) *
        ((1 + starRingEnd ℂ a * w) * (a + w) - ((r ^ 2 : ℝ) : ℂ) * w) =
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * ((1 + starRingEnd ℂ a * w) * (z - a) + ((r ^ 2 : ℝ) : ℂ) * w) := by
  apply Complex.ext <;>
    (simp only [diskMobiusDenom, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring)

private lemma sq_mul_norm_denom_sub_sq_eq (w a z : ℂ) (r : ℝ) :
    r ^ 2 * ‖1 + starRingEnd ℂ w * z‖ ^ 2 -
      ‖(1 + starRingEnd ℂ a * w) * (z - a) + ((r ^ 2 : ℝ) : ℂ) * w‖ ^ 2 =
      (r ^ 2 - dist z a ^ 2) * diskMobiusDenom w a r := by
  rw [dist_eq_norm, diskMobiusDenom]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma dist_diskMobius_diskMobiusCenter (θ : ℝ) {w a z : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    dist (diskMobius θ w z) (diskMobiusCenter θ w a r) =
      (1 - ‖w‖ ^ 2) * ‖(1 + starRingEnd ℂ a * w) * (z - a) + ((r ^ 2 : ℝ) : ℂ) * w‖ /
        (‖1 + starRingEnd ℂ w * z‖ * diskMobiusDenom w a r) := by
  have hd1 : 1 + starRingEnd ℂ w * z ≠ 0 := one_add_conj_mul_ne_zero hw hz
  have hd2_pos : 0 < diskMobiusDenom w a r := diskMobiusDenom_pos hw hr ha
  have hd2 : ((diskMobiusDenom w a r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd2_pos.ne'
  rw [diskMobius, diskMobiusCenter, dist_rotateComplex, dist_eq_norm,
    div_sub_div _ _ hd1 hd2, diskMobius_sub_center_num_eq, norm_div, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg w]),
    Real.norm_of_nonneg hd2_pos.le]

/-- Exact algebraic identity relating `diskMobiusRadius w a r ^ 2 - dist(T z, c') ^ 2` to
`r ^ 2 - dist(z, a) ^ 2` for any disk `Metric.ball a r ⊆ 𝔻`. -/
lemma diskMobiusRadius_sq_sub_dist_sq (θ : ℝ) {w a z : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    diskMobiusRadius w a r ^ 2 - dist (diskMobius θ w z) (diskMobiusCenter θ w a r) ^ 2 =
      (1 - ‖w‖ ^ 2) ^ 2 * (r ^ 2 - dist z a ^ 2) /
        (‖1 + starRingEnd ℂ w * z‖ ^ 2 * diskMobiusDenom w a r) := by
  have hd1 : ‖1 + starRingEnd ℂ w * z‖ ≠ 0 := (norm_one_add_conj_mul_pos hw hz).ne'
  have hd2 : diskMobiusDenom w a r ≠ 0 := (diskMobiusDenom_pos hw hr ha).ne'
  rw [dist_diskMobius_diskMobiusCenter θ hw hz hr ha, diskMobiusRadius]
  have halg : ∀ (x y c d : ℝ), d ≠ 0 → c ≠ 0 →
      (r * x / d) ^ 2 - (x * y / (c * d)) ^ 2 =
        x ^ 2 * (r ^ 2 * c ^ 2 - y ^ 2) / (c ^ 2 * d ^ 2) := by
    intro x y c d hd_ne hc_ne
    field_simp [hd_ne, hc_ne]
  rw [halg (1 - ‖w‖ ^ 2) ‖(1 + starRingEnd ℂ a * w) * (z - a) + ((r ^ 2 : ℝ) : ℂ) * w‖
    ‖1 + starRingEnd ℂ w * z‖ (diskMobiusDenom w a r) hd2 hd1, sq_mul_norm_denom_sub_sq_eq]
  field_simp [hd1, hd2]

private lemma diskMobiusDenom_sub_mul_nonneg {w a : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    0 ≤ diskMobiusDenom w a r - r * (1 - ‖w‖ ^ 2) := by
  rw [diskMobiusDenom]
  have hge := norm_one_add_mul_conj_ge (w := w) ha
  have hlb : 0 ≤ 1 - ‖w‖ + r * ‖w‖ := by nlinarith [norm_nonneg w]
  have hsq : (1 - ‖w‖ + r * ‖w‖) ^ 2 ≤ ‖1 + a * starRingEnd ℂ w‖ ^ 2 := by nlinarith
  have hnonneg : 0 ≤ (1 - r) * (1 - ‖w‖) ^ 2 :=
    mul_nonneg (by linarith [norm_nonneg a]) (sq_nonneg _)
  linarith [show (1 - ‖w‖ + r * ‖w‖) ^ 2 - r ^ 2 * ‖w‖ ^ 2 - r * (1 - ‖w‖ ^ 2) =
    (1 - r) * (1 - ‖w‖) ^ 2 by ring]

private lemma diskMobiusDenom_sub_sq_sub_norm_center_num_sq (w a : ℂ) (r : ℝ) :
    (diskMobiusDenom w a r - r * (1 - ‖w‖ ^ 2)) ^ 2 -
      ‖(1 + starRingEnd ℂ a * w) * (a + w) - ((r ^ 2 : ℝ) : ℂ) * w‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * ((1 - r) ^ 2 - ‖a‖ ^ 2) * diskMobiusDenom w a r := by
  rw [diskMobiusDenom]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma one_sub_diskMobiusRadius_sq_sub_norm_center_sq (θ : ℝ) {w a : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    (1 - diskMobiusRadius w a r) ^ 2 - ‖diskMobiusCenter θ w a r‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * ((1 - r) ^ 2 - ‖a‖ ^ 2) / diskMobiusDenom w a r := by
  have hd_pos : 0 < diskMobiusDenom w a r := diskMobiusDenom_pos hw hr ha
  have hd : diskMobiusDenom w a r ≠ 0 := hd_pos.ne'
  rw [diskMobiusCenter, norm_rotateComplex, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hd_pos.le, diskMobiusRadius, one_sub_div hd, div_pow, div_pow, ← sub_div,
    diskMobiusDenom_sub_sq_sub_norm_center_num_sq]
  field_simp [hd]

/-- The image of a disk `Metric.closedBall a r ⊆ closedUnitDisk` under `diskMobius θ w` satisfies
`‖diskMobiusCenter θ w a r‖ + diskMobiusRadius w a r ≤ 1`. -/
lemma diskMobiusCenter_norm_add_radius_le_one (θ : ℝ) {w a : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    ‖diskMobiusCenter θ w a r‖ + diskMobiusRadius w a r ≤ 1 := by
  have hd_pos : 0 < diskMobiusDenom w a r := diskMobiusDenom_pos hw hr ha
  have h1r' : 0 ≤ 1 - diskMobiusRadius w a r := by
    rw [diskMobiusRadius, one_sub_div hd_pos.ne']
    exact div_nonneg (diskMobiusDenom_sub_mul_nonneg hw hr ha) hd_pos.le
  have hdiff := one_sub_diskMobiusRadius_sq_sub_norm_center_sq θ hw hr ha
  have hnonneg : 0 ≤ (1 - ‖w‖ ^ 2) * ((1 - r) ^ 2 - ‖a‖ ^ 2) / diskMobiusDenom w a r :=
    div_nonneg (mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg a])) hd_pos.le
  nlinarith [norm_nonneg (diskMobiusCenter θ w a r)]

/-- The image disk under `diskMobius θ w` is internally tangent to `∂𝔻` if and only if the original
disk is internally tangent to `∂𝔻`. -/
lemma diskMobiusCenter_norm_add_radius_eq_one_iff (θ : ℝ) {w a : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    ‖diskMobiusCenter θ w a r‖ + diskMobiusRadius w a r = 1 ↔ ‖a‖ + r = 1 := by
  have hd_pos : 0 < diskMobiusDenom w a r := diskMobiusDenom_pos hw hr ha
  have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h1r' : 0 ≤ 1 - diskMobiusRadius w a r := by
    linarith [diskMobiusCenter_norm_add_radius_le_one θ hw hr ha,
      norm_nonneg (diskMobiusCenter θ w a r)]
  have hdiff := one_sub_diskMobiusRadius_sq_sub_norm_center_sq θ hw hr ha
  constructor
  · intro h
    have h0 : (1 - ‖w‖ ^ 2) * ((1 - r) ^ 2 - ‖a‖ ^ 2) / diskMobiusDenom w a r = 0 := by
      have : 1 - diskMobiusRadius w a r = ‖diskMobiusCenter θ w a r‖ := by linarith
      rw [← hdiff, this, sub_self]
    have hsq0 : (1 - r) ^ 2 - ‖a‖ ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp h0 with hmul | hden
      · exact (mul_eq_zero.mp hmul).resolve_left hw2.ne'
      · exact absurd hden hd_pos.ne'
    nlinarith [norm_nonneg a]
  · intro h
    have hsq0 : (1 - r) ^ 2 - ‖a‖ ^ 2 = 0 := by nlinarith
    rw [hsq0, mul_zero, zero_div] at hdiff
    nlinarith [norm_nonneg (diskMobiusCenter θ w a r)]

/-- The image disk under `diskMobius θ w` lies strictly inside `𝔻` if and only if the original disk
lies strictly inside `𝔻`. -/
lemma diskMobiusCenter_norm_add_radius_lt_one_iff (θ : ℝ) {w a : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    ‖diskMobiusCenter θ w a r‖ + diskMobiusRadius w a r < 1 ↔ ‖a‖ + r < 1 :=
  ⟨fun h ↦ lt_of_le_of_ne ha (fun h' ↦ h.ne ((diskMobiusCenter_norm_add_radius_eq_one_iff θ hw hr
      ha).mpr h')),
    fun h ↦ lt_of_le_of_ne (diskMobiusCenter_norm_add_radius_le_one θ hw hr ha) (fun h' ↦ h.ne
      ((diskMobiusCenter_norm_add_radius_eq_one_iff θ hw hr ha).mp h'))⟩

/-- For `‖w‖ < 1`, `‖z‖ ≤ 1`, `0 ≤ r`, and `‖a‖ + r ≤ 1`, `diskMobius θ w z` lies in the open disk
`Metric.ball (diskMobiusCenter θ w a r) (diskMobiusRadius w a r)` iff `z ∈ Metric.ball a r`. -/
lemma diskMobius_mem_ball_iff (θ : ℝ) {w a z : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    diskMobius θ w z ∈ Metric.ball (diskMobiusCenter θ w a r) (diskMobiusRadius w a r) ↔
      z ∈ Metric.ball a r := by
  rw [Metric.mem_ball, Metric.mem_ball]
  have hrad := diskMobiusRadius_nonneg hw hr ha
  have hw2 : 0 < (1 - ‖w‖ ^ 2) ^ 2 := pow_pos (by nlinarith [norm_nonneg w]) 2
  have hden : 0 < ‖1 + starRingEnd ℂ w * z‖ ^ 2 * diskMobiusDenom w a r :=
    mul_pos (pow_pos (norm_one_add_conj_mul_pos hw hz) 2) (diskMobiusDenom_pos hw hr ha)
  have hdiff := diskMobiusRadius_sq_sub_dist_sq θ hw hz hr ha
  have hpos_iff : 0 < diskMobiusRadius w a r ^ 2 -
      dist (diskMobius θ w z) (diskMobiusCenter θ w a r) ^ 2 ↔ 0 < r ^ 2 - dist z a ^ 2 := by
    rw [hdiff, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hw2]
  have h1 : 0 ≤ dist (diskMobius θ w z) (diskMobiusCenter θ w a r) := dist_nonneg
  have h2 : 0 ≤ dist z a := dist_nonneg
  exact ⟨fun h ↦ by have := hpos_iff.mp (by nlinarith); nlinarith,
    fun h ↦ by have := hpos_iff.mpr (by nlinarith); nlinarith⟩

/-- For `‖w‖ < 1`, `‖z‖ ≤ 1`, `0 ≤ r`, and `‖a‖ + r ≤ 1`, `diskMobius θ w z` lies in the closed
disk `Metric.closedBall (diskMobiusCenter θ w a r) (diskMobiusRadius w a r)` iff
`z ∈ Metric.closedBall a r`. -/
lemma diskMobius_mem_closedBall_iff (θ : ℝ) {w a z : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    diskMobius θ w z ∈ Metric.closedBall (diskMobiusCenter θ w a r) (diskMobiusRadius w a r) ↔
      z ∈ Metric.closedBall a r := by
  rw [Metric.mem_closedBall, Metric.mem_closedBall]
  have hrad := diskMobiusRadius_nonneg hw hr ha
  have hw2 : 0 < (1 - ‖w‖ ^ 2) ^ 2 := pow_pos (by nlinarith [norm_nonneg w]) 2
  have hden : 0 < ‖1 + starRingEnd ℂ w * z‖ ^ 2 * diskMobiusDenom w a r :=
    mul_pos (pow_pos (norm_one_add_conj_mul_pos hw hz) 2) (diskMobiusDenom_pos hw hr ha)
  have hdiff := diskMobiusRadius_sq_sub_dist_sq θ hw hz hr ha
  have hnn_iff : 0 ≤ diskMobiusRadius w a r ^ 2 -
      dist (diskMobius θ w z) (diskMobiusCenter θ w a r) ^ 2 ↔ 0 ≤ r ^ 2 - dist z a ^ 2 := by
    rw [hdiff, div_nonneg_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨mul_nonneg hw2.le h, hden.le⟩⟩
    rcases h with ⟨hnum, _⟩ | ⟨_, hd⟩
    · exact nonneg_of_mul_nonneg_right hnum hw2
    · linarith
  have h1 : 0 ≤ dist (diskMobius θ w z) (diskMobiusCenter θ w a r) := dist_nonneg
  have h2 : 0 ≤ dist z a := dist_nonneg
  exact ⟨fun h ↦ by have := hnn_iff.mp (by nlinarith); nlinarith,
    fun h ↦ by have := hnn_iff.mpr (by nlinarith); nlinarith⟩

/-- For `‖w‖ < 1`, `‖z‖ ≤ 1`, `0 ≤ r`, and `‖a‖ + r ≤ 1`, `diskMobius θ w z` lies on the circle
`Metric.sphere (diskMobiusCenter θ w a r) (diskMobiusRadius w a r)` iff `z ∈ Metric.sphere a r`. -/
lemma diskMobius_mem_sphere_iff (θ : ℝ) {w a z : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    diskMobius θ w z ∈ Metric.sphere (diskMobiusCenter θ w a r) (diskMobiusRadius w a r) ↔
      z ∈ Metric.sphere a r := by
  have h1 := diskMobius_mem_closedBall_iff θ hw hz hr ha
  have h2 := diskMobius_mem_ball_iff θ hw hz hr ha
  simp only [Metric.mem_sphere, Metric.mem_closedBall, Metric.mem_ball] at h1 h2 ⊢
  exact ⟨fun h ↦ le_antisymm (h1.mp h.le) (not_lt.mp (fun hlt ↦ h.not_lt (h2.mpr hlt))),
    fun h ↦ le_antisymm (h1.mpr h.le) (not_lt.mp (fun hlt ↦ h.not_lt (h2.mp hlt)))⟩

private lemma closedBall_subset_closedUnitDisk_of_le {a : ℂ} {r : ℝ} (ha : ‖a‖ + r ≤ 1) :
    Metric.closedBall a r ⊆ closedUnitDisk := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  rw [mem_closedUnitDisk]
  have htri : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by
    calc ‖z‖ = ‖(z - a) + a‖ := by ring_nf
      _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
  linarith

/-- For `‖w‖ < 1`, `0 ≤ r`, and `‖a‖ + r ≤ 1`, `diskMobius θ w` maps `Metric.ball a r` onto
`Metric.ball (diskMobiusCenter θ w a r) (diskMobiusRadius w a r)`. -/
lemma image_diskMobius_ball (θ : ℝ) {w a : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    diskMobius θ w '' Metric.ball a r =
      Metric.ball (diskMobiusCenter θ w a r) (diskMobiusRadius w a r) :=
  image_diskMobius_eq_of_iff θ hw
    (Metric.ball_subset_closedBall.trans (closedBall_subset_closedUnitDisk_of_le ha))
    (Metric.ball_subset_closedBall.trans
      (closedBall_subset_closedUnitDisk_of_le (diskMobiusCenter_norm_add_radius_le_one θ hw hr ha)))
    (fun _ hz ↦ diskMobius_mem_ball_iff θ hw hz hr ha)

/-- For `‖w‖ < 1`, `0 ≤ r`, and `‖a‖ + r ≤ 1`, `diskMobius θ w` maps `Metric.closedBall a r` onto
`Metric.closedBall (diskMobiusCenter θ w a r) (diskMobiusRadius w a r)`. -/
lemma image_diskMobius_closedBall (θ : ℝ) {w a : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    diskMobius θ w '' Metric.closedBall a r =
      Metric.closedBall (diskMobiusCenter θ w a r) (diskMobiusRadius w a r) :=
  image_diskMobius_eq_of_iff θ hw
    (closedBall_subset_closedUnitDisk_of_le ha)
    (closedBall_subset_closedUnitDisk_of_le (diskMobiusCenter_norm_add_radius_le_one θ hw hr ha))
    (fun _ hz ↦ diskMobius_mem_closedBall_iff θ hw hz hr ha)

/-- For `‖w‖ < 1`, `0 ≤ r`, and `‖a‖ + r ≤ 1`, `diskMobius θ w` maps `Metric.sphere a r` onto
`Metric.sphere (diskMobiusCenter θ w a r) (diskMobiusRadius w a r)`. -/
lemma image_diskMobius_sphere (θ : ℝ) {w a : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr : 0 ≤ r) (ha : ‖a‖ + r ≤ 1) :
    diskMobius θ w '' Metric.sphere a r =
      Metric.sphere (diskMobiusCenter θ w a r) (diskMobiusRadius w a r) :=
  image_diskMobius_eq_of_iff θ hw
    (Metric.sphere_subset_closedBall.trans (closedBall_subset_closedUnitDisk_of_le ha))
    (Metric.sphere_subset_closedBall.trans
      (closedBall_subset_closedUnitDisk_of_le (diskMobiusCenter_norm_add_radius_le_one θ hw hr ha)))
    (fun _ hz ↦ diskMobius_mem_sphere_iff θ hw hz hr ha)

/-- Center of the image of the origin-centered circle `Metric.sphere 0 r` under `diskMobius θ w`. -/
noncomputable def mobiusCircleCenter (θ : ℝ) (w : ℂ) (r : ℝ) : ℂ :=
  diskMobiusCenter θ w 0 r

/-- Radius of the image of the origin-centered circle `Metric.sphere 0 r` under `diskMobius θ w`. -/
noncomputable def mobiusCircleRadius (w : ℂ) (r : ℝ) : ℝ :=
  diskMobiusRadius w 0 r

/-- Explicit formula `e^{iθ} ((1 - r²) w / (1 - ‖w‖² r²))` for `mobiusCircleCenter θ w r`. -/
lemma mobiusCircleCenter_eq (θ : ℝ) (w : ℂ) (r : ℝ) :
    mobiusCircleCenter θ w r =
      rotateComplex θ (((1 - r ^ 2 : ℝ) : ℂ) * w / ((1 - ‖w‖ ^ 2 * r ^ 2 : ℝ) : ℂ)) := by
  simp only [mobiusCircleCenter, diskMobiusCenter, diskMobiusDenom, map_zero, zero_mul, add_zero,
    zero_add, one_mul, norm_one, one_pow]
  congr 1; congr 1 <;> (push_cast; ring)

/-- Explicit formula `r (1 - ‖w‖²) / (1 - ‖w‖² r²)` for `mobiusCircleRadius w r`. -/
lemma mobiusCircleRadius_eq (w : ℂ) (r : ℝ) :
    mobiusCircleRadius w r = r * (1 - ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2 * r ^ 2) := by
  simp only [mobiusCircleRadius, diskMobiusRadius, diskMobiusDenom, zero_mul, add_zero, norm_one,
    one_pow, mul_comm (r ^ 2)]

/-- **Origin-centering rigidity**: if `‖w‖ < 1`, `0 ≤ r < 1`, and `diskMobius θ w` maps a disk
centered at the origin to a disk centered at the origin (`diskMobiusCenter θ w 0 r = 0`), then
`w = 0` (so the disk Möbius transformation is a pure rotation). -/
lemma eq_zero_of_diskMobiusCenter_zero_eq_zero {θ : ℝ} {w : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (h0 : diskMobiusCenter θ w 0 r = 0) :
    w = 0 := by
  have h1 : mobiusCircleCenter θ w r = 0 := h0
  rw [mobiusCircleCenter_eq] at h1
  have hdiv0 : ((1 - r ^ 2 : ℝ) : ℂ) * w / ((1 - ‖w‖ ^ 2 * r ^ 2 : ℝ) : ℂ) = 0 :=
    rotateComplex_injective θ (by simpa using h1)
  have hden_pos : 0 < 1 - ‖w‖ ^ 2 * r ^ 2 := by
    have h1r : r ^ 2 < 1 := by nlinarith
    have h1w : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    nlinarith [sq_nonneg ‖w‖, sq_nonneg r]
  have hden_ne : ((1 - ‖w‖ ^ 2 * r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hnum0 : ((1 - r ^ 2 : ℝ) : ℂ) * w = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hden_ne
  have h1r_ne : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by nlinarith : (1 : ℝ) - r ^ 2 ≠ 0)
  exact (mul_eq_zero.mp hnum0).resolve_left h1r_ne

/-- For `‖w‖ < 1` and `0 < r < 1`, `mobiusCircleRadius w r` is strictly positive. -/
lemma mobiusCircleRadius_pos {w : ℂ} {r : ℝ} (hw : ‖w‖ < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < mobiusCircleRadius w r :=
  diskMobiusRadius_pos hw hr0 (by simp [hr1.le])

private lemma one_sub_norm_sq_mul_sq_pos {w : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 < 1 - ‖w‖ ^ 2 * r ^ 2 := by
  simpa [diskMobiusDenom, mul_comm] using
    diskMobiusDenom_pos hw hr0 (by simp [hr1] : ‖(0 : ℂ)‖ + r ≤ 1)

private lemma self_sub_mobiusCircleRadius {w : ℂ} {r : ℝ}
    (hw : ‖w‖ < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r - mobiusCircleRadius w r =
      r * ‖w‖ ^ 2 * (1 - r ^ 2) / (1 - ‖w‖ ^ 2 * r ^ 2) := by
  rw [mobiusCircleRadius_eq, sub_div' (one_sub_norm_sq_mul_sq_pos hw hr0 hr1).ne']
  ring

/-- For `‖w‖ < 1` and `0 ≤ r ≤ 1`, `mobiusCircleRadius w r ≤ r`. -/
lemma mobiusCircleRadius_le_self {w : ℂ} {r : ℝ} (hw : ‖w‖ < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    mobiusCircleRadius w r ≤ r := by
  have h := self_sub_mobiusCircleRadius hw hr0 hr1
  have hnn : 0 ≤ r * ‖w‖ ^ 2 * (1 - r ^ 2) / (1 - ‖w‖ ^ 2 * r ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hr0 (sq_nonneg ‖w‖)) (by nlinarith))
      (one_sub_norm_sq_mul_sq_pos hw hr0 hr1).le
  linarith

/-- Strict radius contraction: for `w ≠ 0` with `‖w‖ < 1` and `0 < r < 1`,
`mobiusCircleRadius w r < r`. -/
lemma mobiusCircleRadius_lt_self {w : ℂ} {r : ℝ}
    (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    mobiusCircleRadius w r < r := by
  have h := self_sub_mobiusCircleRadius hw1 hr0.le hr1.le
  have hpos : 0 < r * ‖w‖ ^ 2 * (1 - r ^ 2) / (1 - ‖w‖ ^ 2 * r ^ 2) :=
    div_pos (mul_pos (mul_pos hr0 (sq_pos_of_pos (norm_pos_iff.mpr hw0))) (by nlinarith))
      (one_sub_norm_sq_mul_sq_pos hw1 hr0.le hr1.le)
  linarith

/-- Consequence of radius contraction: for `w ≠ 0` with `‖w‖ < 1` and `0 < r < 1`,
`1 + (1 / 2) * log (1 / r) < 1 + (1 / 2) * log (1 / mobiusCircleRadius w r)`. -/
lemma one_add_half_log_inv_lt_of_mobius {w : ℂ} {r : ℝ}
    (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    1 + 1 / 2 * Real.log (1 / r) < 1 + 1 / 2 * Real.log (1 / mobiusCircleRadius w r) := by
  have hinv := one_div_lt_one_div_of_lt (mobiusCircleRadius_pos hw1 hr0 hr1)
    (mobiusCircleRadius_lt_self hw0 hw1 hr0 hr1)
  linarith [Real.log_lt_log (one_div_pos.mpr hr0) hinv]

end GeneralMobiusDiskImage

section MobiusPackingInvariance

variable {V : Type*} {G : SimpleGraph V} {boundary : Set V} {c : V → ℂ} {r : V → ℝ}

/-- Applying a disk Möbius transformation `diskMobius θ w` (`‖w‖ < 1`) preserves
`DiskCirclePacking`. -/
theorem DiskCirclePacking.diskMobius (hp : DiskCirclePacking G boundary c r) (θ : ℝ) {w : ℂ}
    (hw : ‖w‖ < 1) :
    DiskCirclePacking G boundary
      (fun u ↦ diskMobiusCenter θ w (c u) (r u))
      (fun u ↦ diskMobiusRadius w (c u) (r u)) := by
  have hr_pos : ∀ u, 0 < diskMobiusRadius w (c u) (r u) := fun u ↦
    diskMobiusRadius_pos hw (hp.r_pos u) (hp.norm_add_r_le_one u)
  have hinj := diskMobius_injOn_closedUnitDisk θ hw
  have hdisj : Pairwise (fun u v ↦
      Disjoint (Metric.ball (diskMobiusCenter θ w (c u) (r u)) (diskMobiusRadius w (c u) (r u)))
        (Metric.ball (diskMobiusCenter θ w (c v) (r v)) (diskMobiusRadius w (c v) (r v)))) := by
    intro u v hne
    rw [← image_diskMobius_ball θ hw (hp.r_nonneg u) (hp.norm_add_r_le_one u),
      ← image_diskMobius_ball θ hw (hp.r_nonneg v) (hp.norm_add_r_le_one v), Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy := hinj (unitDisk_subset_closedUnitDisk (hp.ball_subset_unitDisk u hx))
      (unitDisk_subset_closedUnitDisk (hp.ball_subset_unitDisk v hy)) hyx.symm
    exact Set.disjoint_left.mp (hp.disjoint_ball hne) hx (hxy ▸ hy)
  refine
    { r_pos := hr_pos
      disjoint_ball := hdisj
      adj_iff_tangent := fun u v hne ↦ ?_
      boundary_tangent := fun v hv ↦
        (diskMobiusCenter_norm_add_radius_eq_one_iff θ hw (hp.r_nonneg v)
          (hp.norm_add_r_le_one v)).mpr (hp.boundary_tangent hv)
      interior_in_disk := fun v hv ↦
        (diskMobiusCenter_norm_add_radius_lt_one_iff θ hw (hp.r_nonneg v)
          (hp.norm_add_r_le_one v)).mpr (hp.interior_in_disk hv) }
  have hle := (disjoint_ball_iff (hr_pos u) (hr_pos v)).mp (hdisj hne)
  rw [← hp.inter_closedBall_nonempty_iff_adj hne]
  have hinter : (Metric.closedBall (c u) (r u) ∩ Metric.closedBall (c v) (r v)).Nonempty ↔
      (Metric.closedBall (diskMobiusCenter θ w (c u) (r u)) (diskMobiusRadius w (c u) (r u)) ∩
        Metric.closedBall (diskMobiusCenter θ w (c v) (r v))
          (diskMobiusRadius w (c v) (r v))).Nonempty := by
    rw [← image_diskMobius_closedBall θ hw (hp.r_nonneg u) (hp.norm_add_r_le_one u),
      ← image_diskMobius_closedBall θ hw (hp.r_nonneg v) (hp.norm_add_r_le_one v)]
    refine ⟨by rintro ⟨x, hxu, hxv⟩; exact ⟨PlanarPacking.diskMobius θ w x, ⟨x, hxu, rfl⟩,
        ⟨x, hxv, rfl⟩⟩,
      by rintro ⟨_, ⟨x, hxu, rfl⟩, ⟨y, hyv, hyx⟩⟩
         exact ⟨x, hxu, (hinj (hp.closedBall_subset_closedUnitDisk u hxu)
           (hp.closedBall_subset_closedUnitDisk v hyv) hyx.symm) ▸ hyv⟩⟩
  rw [hinter, inter_closedBall_nonempty_iff (hr_pos u).le (hr_pos v).le]
  exact ⟨fun h ↦ le_antisymm h hle, le_of_eq⟩

private lemma image_diskMobius_packingIntersticeComplement
    (hp : DiskCirclePacking G boundary c r) (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    diskMobius θ w '' packingIntersticeComplement c r =
      packingIntersticeComplement
        (fun u ↦ diskMobiusCenter θ w (c u) (r u))
        (fun u ↦ diskMobiusRadius w (c u) (r u)) := by
  have hw' : ‖-rotateComplex θ w‖ < 1 := by simpa using hw
  refine image_diskMobius_eq_of_iff θ hw
    (fun x hx ↦ mem_closedUnitDisk.mpr (mem_packingIntersticeComplement.mp hx).1.le)
    (fun x hx ↦ mem_closedUnitDisk.mpr (mem_packingIntersticeComplement.mp hx).1.le)
    fun z hz ↦ ?_
  rw [mem_packingIntersticeComplement, mem_packingIntersticeComplement]
  have hdisk : ‖diskMobius θ w z‖ < 1 ↔ ‖z‖ < 1 :=
    ⟨fun h ↦ by
        have h' := diskMobius_mem_unitDisk (-θ) hw' (mem_unitDisk.mpr h)
        rwa [diskMobius_inv_left θ hw hz, mem_unitDisk] at h',
      fun h ↦ mem_unitDisk.mp (diskMobius_mem_unitDisk θ hw (mem_unitDisk.mpr h))⟩
  have hball : ∀ u, diskMobiusRadius w (c u) (r u) <
      dist (diskMobius θ w z) (diskMobiusCenter θ w (c u) (r u)) ↔ r u < dist z (c u) := fun u ↦ by
    simpa only [Metric.mem_closedBall, not_le] using
      (diskMobius_mem_closedBall_iff θ hw hz (hp.r_nonneg u) (hp.norm_add_r_le_one u)).not
  exact and_congr hdisk (forall_congr' hball)

private lemma image_diskMobius_closure_component
    (hp : DiskCirclePacking G boundary c r) (θ : ℝ) {w z : ℂ} (hw : ‖w‖ < 1)
    (hz : z ∈ packingIntersticeComplement c r) :
    diskMobius θ w '' closure (connectedComponentIn (packingIntersticeComplement c r) z) =
      closure (connectedComponentIn
        (packingIntersticeComplement
          (fun u ↦ diskMobiusCenter θ w (c u) (r u))
          (fun u ↦ diskMobiusRadius w (c u) (r u)))
        (diskMobius θ w z)) := by
  have hw' : ‖-rotateComplex θ w‖ < 1 := by simpa using hw
  have hsub : packingIntersticeComplement c r ⊆ closedUnitDisk := fun x hx ↦
    mem_closedUnitDisk.mpr (mem_packingIntersticeComplement.mp hx).1.le
  rw [image_closure_connectedComponentIn_of_closedUnitDisk_homeo
      (g := diskMobius (-θ) (-rotateComplex θ w))
      (fun x hx ↦ diskMobius_mem_closedUnitDisk θ hw hx)
      (fun x hx ↦ diskMobius_inv_left θ hw (mem_closedUnitDisk.mp hx))
      (fun x hx ↦ diskMobius_inv_right θ hw (mem_closedUnitDisk.mp hx))
      (continuousOn_diskMobius_closedUnitDisk θ hw)
      (continuousOn_diskMobius_closedUnitDisk (-θ) hw') hsub hz,
    image_diskMobius_packingIntersticeComplement hp θ hw]

/-- Applying a disk Möbius transformation `diskMobius θ w` (`‖w‖ < 1`) preserves
`IsTriangulationDiskPacking`. -/
theorem IsTriangulationDiskPacking.diskMobius (hp : IsTriangulationDiskPacking G boundary c r)
    (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    IsTriangulationDiskPacking G boundary
      (fun u ↦ diskMobiusCenter θ w (c u) (r u))
      (fun u ↦ diskMobiusRadius w (c u) (r u)) := by
  have hw' : ‖-rotateComplex θ w‖ < 1 := by simpa using hw
  have hinj := diskMobius_injOn_closedUnitDisk θ hw
  let c' := fun u ↦ diskMobiusCenter θ w (c u) (r u)
  let r' := fun u ↦ diskMobiusRadius w (c u) (r u)
  have hpull_z : ∀ z ∈ packingIntersticeComplement c' r',
      PlanarPacking.diskMobius (-θ) (-rotateComplex θ w) z ∈ packingIntersticeComplement c r := by
    intro z hz
    rw [← image_diskMobius_packingIntersticeComplement hp.toDiskCirclePacking θ hw] at hz
    rcases hz with ⟨x, hx, rfl⟩
    rwa [diskMobius_inv_left θ hw (mem_packingIntersticeComplement.mp hx).1.le]
  have hcl_sub : ∀ z₀, closure (connectedComponentIn (packingIntersticeComplement c r) z₀) ⊆
      closedUnitDisk := fun z₀ ↦
    isClosed_closedUnitDisk.closure_subset_iff.mpr ((connectedComponentIn_subset _ _).trans
      fun q hq ↦ mem_closedUnitDisk.mpr (mem_packingIntersticeComplement.mp hq).1.le)
  have hpull_ball : ∀ z (hz : z ∈ packingIntersticeComplement c' r') (u : V),
      (closure (connectedComponentIn (packingIntersticeComplement c' r') z) ∩
        Metric.closedBall (c' u) (r' u)).Nonempty →
      (closure (connectedComponentIn (packingIntersticeComplement c r)
        (PlanarPacking.diskMobius (-θ) (-rotateComplex θ w) z)) ∩
        Metric.closedBall (c u) (r u)).Nonempty := by
    rintro z hz u ⟨p, hp_cl, hp_ball⟩
    have hcl := image_diskMobius_closure_component hp.toDiskCirclePacking θ hw (hpull_z z hz)
    rw [diskMobius_inv_right θ hw (mem_packingIntersticeComplement.mp hz).1.le] at hcl
    rw [← hcl] at hp_cl
    rw [← image_diskMobius_closedBall θ hw (hp.r_nonneg u) (hp.norm_add_r_le_one u)] at hp_ball
    rcases hp_cl with ⟨x, hx, rfl⟩
    rcases hp_ball with ⟨y, hy, hyx⟩
    exact ⟨x, hx, (hinj (hcl_sub _ hx) (hp.closedBall_subset_closedUnitDisk u hy) hyx.symm) ▸ hy⟩
  refine
    { toDiskCirclePacking := hp.toDiskCirclePacking.diskMobius θ hw
      interstice_adj := fun z hz u v hne hu hv ↦
        hp.interstice_adj _ (hpull_z z hz) hne (hpull_ball z hz u hu) (hpull_ball z hz v hv)
      interstice_boundary := fun z hz hcirc u hu ↦ ?_ }
  have hz₀ := hpull_z z hz
  have hcl := image_diskMobius_closure_component hp.toDiskCirclePacking θ hw hz₀
  rw [diskMobius_inv_right θ hw (mem_packingIntersticeComplement.mp hz).1.le] at hcl
  have hcirc₀ :
      (closure (connectedComponentIn (packingIntersticeComplement c r)
        (PlanarPacking.diskMobius (-θ) (-rotateComplex θ w) z)) ∩ unitCircle).Nonempty := by
    rcases hcirc with ⟨p, hp_cl, hp_c⟩
    rw [← hcl] at hp_cl
    rcases hp_cl with ⟨x, hx, rfl⟩
    have hx_c : x ∈ unitCircle := by
      have h := diskMobius_mem_unitCircle (-θ) hw' hp_c
      rwa [diskMobius_inv_left θ hw (mem_closedUnitDisk.mp (hcl_sub _ hx))] at h
    exact ⟨x, hx, hx_c⟩
  exact hp.interstice_boundary _ hz₀ hcirc₀ (hpull_ball z hz u hu)

end MobiusPackingInvariance

section Recentering

/-- Explicit Möbius re-centering parameter `recenterParam a r` for an interior disk
`Metric.ball a r` (`0 < r`, `‖a‖ + r < 1`): applying `diskMobius 0 (-recenterParam a r)` moves the
center of `Metric.ball a r` to the origin. -/
noncomputable def recenterParam (a : ℂ) (r : ℝ) : ℂ :=
  let p := Real.sqrt ((1 + (‖a‖ - r)) * (1 + (‖a‖ + r)))
  let q := Real.sqrt ((1 - (‖a‖ - r)) * (1 - (‖a‖ + r)))
  (((p - q) / (p + q) : ℝ) : ℂ) * unitDir a

/-- Definitional unfolding of `recenterParam`. -/
lemma recenterParam_def (a : ℂ) (r : ℝ) :
    recenterParam a r =
      (((Real.sqrt ((1 + (‖a‖ - r)) * (1 + (‖a‖ + r))) -
          Real.sqrt ((1 - (‖a‖ - r)) * (1 - (‖a‖ + r)))) /
        (Real.sqrt ((1 + (‖a‖ - r)) * (1 + (‖a‖ + r))) +
          Real.sqrt ((1 - (‖a‖ - r)) * (1 - (‖a‖ + r)))) : ℝ) : ℂ) * unitDir a := rfl

private lemma recenterParam_pq_props {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r < 1) :
    let p := Real.sqrt ((1 + (‖a‖ - r)) * (1 + (‖a‖ + r)))
    let q := Real.sqrt ((1 - (‖a‖ - r)) * (1 - (‖a‖ + r)))
    0 < p ∧ 0 < q ∧ q ≤ p ∧
      p ^ 2 = (1 + (‖a‖ - r)) * (1 + (‖a‖ + r)) ∧
      q ^ 2 = (1 - (‖a‖ - r)) * (1 - (‖a‖ + r)) := by
  have hp_arg : 0 < (1 + (‖a‖ - r)) * (1 + (‖a‖ + r)) :=
    mul_pos (by linarith [norm_nonneg a]) (by linarith [norm_nonneg a])
  have hq_arg : 0 < (1 - (‖a‖ - r)) * (1 - (‖a‖ + r)) :=
    mul_pos (by linarith [norm_nonneg a]) (by linarith)
  have hp_sq := Real.sq_sqrt hp_arg.le
  have hq_sq := Real.sq_sqrt hq_arg.le
  have hp_pos := Real.sqrt_pos.mpr hp_arg
  have hq_pos := Real.sqrt_pos.mpr hq_arg
  exact ⟨hp_pos, hq_pos, by nlinarith [norm_nonneg a], hp_sq, hq_sq⟩

/-- For any interior disk (`0 < r`, `‖a‖ + r < 1`), `‖recenterParam a r‖ < 1`. -/
lemma norm_recenterParam_lt_one {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r < 1) :
    ‖recenterParam a r‖ < 1 := by
  obtain ⟨hp_pos, hq_pos, hqp, _, _⟩ := recenterParam_pq_props hr ha
  rw [recenterParam_def, norm_mul, Complex.norm_real, norm_unitDir, mul_one,
    Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)), div_lt_one (by linarith)]
  linarith

/-- For any interior disk (`0 < r`, `‖a‖ + r < 1`), `recenterParam a r = 0` iff `a = 0`. -/
lemma recenterParam_eq_zero_iff {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r < 1) :
    recenterParam a r = 0 ↔ a = 0 := by
  obtain ⟨hp_pos, hq_pos, _, hp_sq, hq_sq⟩ := recenterParam_pq_props hr ha
  rw [recenterParam_def, mul_eq_zero]
  simp only [unitDir_ne_zero, or_false, Complex.ofReal_eq_zero, div_eq_zero_iff]
  have hsum_ne : Real.sqrt ((1 + (‖a‖ - r)) * (1 + (‖a‖ + r))) +
      Real.sqrt ((1 - (‖a‖ - r)) * (1 - (‖a‖ + r))) ≠ 0 := by linarith
  simp only [hsum_ne, or_false, sub_eq_zero]
  refine ⟨fun heq ↦ norm_eq_zero.mp (by nlinarith), fun ha0 ↦ ?_⟩
  subst ha0
  simp only [norm_zero, zero_sub, zero_add]
  congr 1; ring

/-- Applying `diskMobius 0 (-recenterParam a r)` moves the center of `Metric.ball a r` to `0`. -/
lemma diskMobiusCenter_neg_recenterParam {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r < 1) :
    diskMobiusCenter 0 (-recenterParam a r) a r = 0 := by
  obtain ⟨hp_pos, hq_pos, _, hp_sq, hq_sq⟩ := recenterParam_pq_props hr ha
  set p := Real.sqrt ((1 + (‖a‖ - r)) * (1 + (‖a‖ + r)))
  set q := Real.sqrt ((1 - (‖a‖ - r)) * (1 - (‖a‖ + r)))
  set t := (p - q) / (p + q)
  set w := -recenterParam a r
  have hsum : p + q ≠ 0 := by linarith
  have ht_eq : (1 - ‖a‖ * t) * (‖a‖ - t) + r ^ 2 * t = 0 := by
    have hquad : (1 - ‖a‖ * t) * (‖a‖ - t) + r ^ 2 * t =
        (‖a‖ * ((p + q) ^ 2 + (p - q) ^ 2) - (1 + ‖a‖ ^ 2 - r ^ 2) * (p ^ 2 - q ^ 2)) /
          (p + q) ^ 2 := by
      dsimp only [t]; field_simp [hsum]; ring
    rw [hquad]
    have hnum0 : ‖a‖ * ((p + q) ^ 2 + (p - q) ^ 2) -
        (1 + ‖a‖ ^ 2 - r ^ 2) * (p ^ 2 - q ^ 2) = 0 := by
      have hpq_add : p ^ 2 + q ^ 2 = 2 * (1 + ‖a‖ ^ 2 - r ^ 2) := by linarith
      have hpq_sub : p ^ 2 - q ^ 2 = 4 * ‖a‖ := by linarith
      nlinarith
    rw [hnum0, zero_div]
  set u := unitDir a
  have hconj_u : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitDir]; simp
  have hw_eq : w = (-(t : ℂ)) * u := by
    dsimp only [w, u]; rw [recenterParam_def]; simp only [p, q, t]; ring
  have ha_eq : a = (‖a‖ : ℂ) * u := (norm_mul_unitDir a).symm
  have hca_w : starRingEnd ℂ a * w = (-(‖a‖ * t) : ℝ) := by
    calc starRingEnd ℂ a * w
      _ = starRingEnd ℂ ((‖a‖ : ℂ) * u) * (-(t : ℂ) * u) := by rw [← ha_eq, hw_eq]
      _ = -(‖a‖ : ℂ) * (t : ℂ) * (starRingEnd ℂ u * u) := by
        rw [map_mul, Complex.conj_ofReal]; ring
      _ = (-(‖a‖ * t) : ℝ) := by rw [hconj_u]; push_cast; ring
  have hnum_zero : (1 + starRingEnd ℂ a * w) * (a + w) - ((r ^ 2 : ℝ) : ℂ) * w = 0 := by
    calc (1 + starRingEnd ℂ a * w) * (a + w) - ((r ^ 2 : ℝ) : ℂ) * w
      _ = (1 + ((-(‖a‖ * t) : ℝ) : ℂ)) * ((‖a‖ : ℂ) * u + -(t : ℂ) * u) -
          ((r ^ 2 : ℝ) : ℂ) * (-(t : ℂ) * u) := by rw [hca_w, hw_eq, ← ha_eq]
      _ = ((((1 - ‖a‖ * t) * (‖a‖ - t) + r ^ 2 * t : ℝ) : ℂ)) * u := by push_cast; ring
      _ = 0 := by rw [ht_eq, Complex.ofReal_zero, zero_mul]
  rw [diskMobiusCenter_def, hnum_zero, zero_div, rotateComplex_zero]

private lemma eq_radius_of_closedBall_eq {a₁ a₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (h : Metric.closedBall a₁ r₁ = Metric.closedBall a₂ r₂) :
    r₁ = r₂ := by
  have hle : ∀ {x y : ℂ} {rx ry : ℝ}, 0 ≤ ry →
      Metric.closedBall y ry ⊆ Metric.closedBall x rx → ‖y - x‖ + ry ≤ rx := by
    intro x y rx ry hry hsub
    let u := unitDir (y - x)
    have hmem : y + (ry : ℂ) * u ∈ Metric.closedBall y ry := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        norm_unitDir, mul_one, Real.norm_of_nonneg hry]
    have hmem' := Metric.mem_closedBall.mp (hsub hmem)
    rw [dist_eq_norm] at hmem'
    have heq : y + (ry : ℂ) * u - x = ((‖y - x‖ + ry : ℝ) : ℂ) * u := by
      push_cast; rw [add_mul, norm_mul_unitDir]; ring
    rw [heq, norm_mul, Complex.norm_real, norm_unitDir, mul_one,
      Real.norm_of_nonneg (by linarith [norm_nonneg (y - x)])] at hmem'
    exact hmem'
  have h1 := hle hr₂ h.symm.subset
  have h2 := hle hr₁ h.subset
  rw [norm_sub_rev] at h2
  linarith [norm_nonneg (a₂ - a₁)]

private lemma recenterParam_radius_bounds {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r < 1) :
    ‖recenterParam a r‖ < 1 ∧ 0 < diskMobiusRadius (-recenterParam a r) a r ∧
      diskMobiusRadius (-recenterParam a r) a r < 1 := by
  have hw₀ : ‖recenterParam a r‖ < 1 := norm_recenterParam_lt_one hr ha
  have hw₀_neg : ‖-recenterParam a r‖ < 1 := by simpa using hw₀
  have hr'_lt : diskMobiusRadius (-recenterParam a r) a r < 1 := by
    have h := (diskMobiusCenter_norm_add_radius_lt_one_iff 0 hw₀_neg hr.le ha.le).mpr ha
    rwa [diskMobiusCenter_neg_recenterParam hr ha, norm_zero, zero_add] at h
  exact ⟨hw₀, diskMobiusRadius_pos hw₀_neg hr ha.le, hr'_lt⟩

/-- Applying `mobiusCircleRadius (recenterParam a r)` to the re-centered radius
`diskMobiusRadius (-recenterParam a r) a r` recovers the original radius `r`. -/
lemma mobiusCircleRadius_recenterParam_diskMobiusRadius {a : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : ‖a‖ + r < 1) :
    mobiusCircleRadius (recenterParam a r) (diskMobiusRadius (-recenterParam a r) a r) = r := by
  obtain ⟨hw₀, hr'_pos, hr'_lt⟩ := recenterParam_radius_bounds hr ha
  set w₀ := recenterParam a r
  set r' := diskMobiusRadius (-w₀) a r
  have hw₀_neg : ‖-w₀‖ < 1 := by simpa using hw₀
  have hball_eq : Metric.closedBall a r =
      Metric.closedBall (mobiusCircleCenter 0 w₀ r') (mobiusCircleRadius w₀ r') := by
    have himg1 : diskMobius 0 (-w₀) '' Metric.closedBall a r = Metric.closedBall 0 r' := by
      rw [image_diskMobius_closedBall 0 hw₀_neg hr.le ha.le,
        diskMobiusCenter_neg_recenterParam hr ha]
    have himg2 : diskMobius 0 w₀ '' Metric.closedBall 0 r' =
        Metric.closedBall (mobiusCircleCenter 0 w₀ r') (mobiusCircleRadius w₀ r') :=
      image_diskMobius_closedBall 0 hw₀ hr'_pos.le (by simp [hr'_lt.le])
    rw [← himg2, ← himg1, ← Set.image_comp]
    ext z
    refine ⟨fun hz ↦ ?_, by
      rintro ⟨x, hx, rfl⟩
      have hx1 : ‖x‖ ≤ 1 := mem_closedUnitDisk.mp (closedBall_subset_closedUnitDisk_of_le ha.le hx)
      have hinv : diskMobius 0 w₀ (diskMobius 0 (-w₀) x) = x := by
        simpa using diskMobius_inv_left 0 hw₀_neg hx1
      simpa [Function.comp_apply, hinv] using hx⟩
    have hz1 : ‖z‖ ≤ 1 := mem_closedUnitDisk.mp (closedBall_subset_closedUnitDisk_of_le ha.le hz)
    refine ⟨z, hz, ?_⟩
    simpa [Function.comp_apply] using diskMobius_inv_left 0 hw₀_neg hz1
  exact (eq_radius_of_closedBall_eq hr.le (mobiusCircleRadius_pos hw₀ hr'_pos hr'_lt).le
    hball_eq).symm

/-- Re-centering an interior disk at the origin never decreases its radius. -/
lemma le_diskMobiusRadius_neg_recenterParam {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ + r < 1) :
    r ≤ diskMobiusRadius (-recenterParam a r) a r := by
  obtain ⟨hw₀, hr'_pos, hr'_lt⟩ := recenterParam_radius_bounds hr ha
  calc r = mobiusCircleRadius (recenterParam a r) (diskMobiusRadius (-recenterParam a r) a r) :=
      (mobiusCircleRadius_recenterParam_diskMobiusRadius hr ha).symm
    _ ≤ diskMobiusRadius (-recenterParam a r) a r :=
      mobiusCircleRadius_le_self hw₀ hr'_pos.le hr'_lt.le

/-- Re-centering an interior disk with nonzero center at the origin strictly increases its
radius. -/
lemma lt_diskMobiusRadius_neg_recenterParam {a : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : ‖a‖ + r < 1) (ha0 : a ≠ 0) :
    r < diskMobiusRadius (-recenterParam a r) a r := by
  obtain ⟨hw₀, hr'_pos, hr'_lt⟩ := recenterParam_radius_bounds hr ha
  have hw₀_ne : recenterParam a r ≠ 0 := mt (recenterParam_eq_zero_iff hr ha).mp ha0
  calc r = mobiusCircleRadius (recenterParam a r) (diskMobiusRadius (-recenterParam a r) a r) :=
      (mobiusCircleRadius_recenterParam_diskMobiusRadius hr ha).symm
    _ < diskMobiusRadius (-recenterParam a r) a r :=
      mobiusCircleRadius_lt_self hw₀_ne hw₀ hr'_pos hr'_lt

variable {V : Type*} {G : SimpleGraph V} {boundary : Set V} {c : V → ℂ} {r : V → ℝ}

/-- Re-centering a `DiskCirclePacking` at any interior vertex `v ∉ boundary` produces a
`RootedDiskCirclePacking` rooted at `v`. -/
theorem DiskCirclePacking.recenterAt (hp : DiskCirclePacking G boundary c r) {v : V}
    (hv : v ∉ boundary) :
    RootedDiskCirclePacking G boundary v
      (fun u ↦ diskMobiusCenter 0 (-recenterParam (c v) (r v)) (c u) (r u))
      (fun u ↦ diskMobiusRadius (-recenterParam (c v) (r v)) (c u) (r u)) where
  toDiskCirclePacking := hp.diskMobius 0 (by
    rw [norm_neg]
    exact norm_recenterParam_lt_one (hp.r_pos v) (hp.interior_in_disk hv))
  root_not_mem_boundary := hv
  center_root := diskMobiusCenter_neg_recenterParam (hp.r_pos v) (hp.interior_in_disk hv)

/-- Re-centering an `IsTriangulationDiskPacking` at any interior vertex `v ∉ boundary` produces an
`IsTriangulationDiskPacking` with vertex `v` centered at the origin. -/
theorem IsTriangulationDiskPacking.recenterAt (hp : IsTriangulationDiskPacking G boundary c r)
    {v : V} (hv : v ∉ boundary) :
    IsTriangulationDiskPacking G boundary
      (fun u ↦ diskMobiusCenter 0 (-recenterParam (c v) (r v)) (c u) (r u))
      (fun u ↦ diskMobiusRadius (-recenterParam (c v) (r v)) (c u) (r u)) :=
  hp.diskMobius 0 (by
    rw [norm_neg]
    exact norm_recenterParam_lt_one (hp.r_pos v) (hp.interior_in_disk hv))

/-- The radius of an interior vertex `v` in a `DiskCirclePacking` is at most its radius after
re-centering the packing at `v`. -/
theorem DiskCirclePacking.r_le_recenterAt_r (hp : DiskCirclePacking G boundary c r) {v : V}
    (hv : v ∉ boundary) :
    r v ≤ diskMobiusRadius (-recenterParam (c v) (r v)) (c v) (r v) :=
  le_diskMobiusRadius_neg_recenterParam (hp.r_pos v) (hp.interior_in_disk hv)

/-- If an interior vertex `v` in a `DiskCirclePacking` is not centered at the origin, its radius is
strictly smaller than its radius after re-centering the packing at `v`. -/
theorem DiskCirclePacking.r_lt_recenterAt_r_of_ne_zero (hp : DiskCirclePacking G boundary c r)
    {v : V} (hv : v ∉ boundary) (hc : c v ≠ 0) :
    r v < diskMobiusRadius (-recenterParam (c v) (r v)) (c v) (r v) :=
  lt_diskMobiusRadius_neg_recenterParam (hp.r_pos v) (hp.interior_in_disk hv) hc

end Recentering

end PlanarPacking
