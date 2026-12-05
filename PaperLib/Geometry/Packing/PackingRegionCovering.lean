module

public import Mathlib.Analysis.Convex.Segment
public import PaperLib.Geometry.Packing.PackingBoundaryWinding

/-!
# Regions and Local Boundary Behavior of Developing Circle Packings

This module defines the open inner triangles (`openTriOfDart`, `openTri`), open boundary caps
(`openCap`), 1-skeleton (`packingSkeleton`), and region covering count (`coverCount`) associated
with a developing circle packing of a combinatorial triangulation with boundary `(M, d_out)`, and
establishes local boundary and side-flip lemmas for these regions.

## Main definitions

* `cross2`: 2D signed area / cross product of complex numbers.
* `openTriOfDart`, `openTri`: open inner triangles indexed by darts and face orbits.
* `openCap`: open boundary cap in `unitDisk` associated to an outer dart.
* `packingSkeleton`: union of all closed edge segments and outer radial segments.
* `coverCount`: number of open inner triangles and open boundary caps containing a point `z : ℂ`.

## Main results

* `barycentric_sum`, `barycentric_combo`, `norm_le_max_of_mem_openTri`: barycentric identities and
  norm bound for points in an open positively oriented triangle.
* `openTri_eq_openTriOfDart`, `isOpen_openTri`, `isOpen_openCap`, `openCap_subset_unitDisk`: basic
  topological properties and well-definedness of the regions.
* `coverCount_eq_card_add_card`: unfolding `coverCount` as a sum of filtered cardinalities.
* `mem_tri_boundary_of_closure_diff`, `eventually_mem_openTriOfDart_const`,
  `eventually_mem_openTriOfDart_openSegment`: boundary characterization, local constancy, and
  side-flip across open edge segments for inner triangles.
* `eventually_mem_openCap_openSegment_edge`, `eventually_mem_openCap_openSegment_u0`,
  `eventually_mem_openCap_openSegment_u1`, `mem_cap_boundary_of_closure_diff`,
  `eventually_mem_openCap_const`: local side-flip, boundary characterization, and local constancy
  for open boundary caps in `unitDisk`.
-/

public section

namespace PaperLib.CirclePacking

open Equiv PlanarPacking

section RegionDefs

/-- Signed area / 2D cross product `(starRingEnd ℂ a * b).im`. -/
def cross2 (a b : ℂ) : ℝ := (starRingEnd ℂ a * b).im

lemma cross2_def (a b : ℂ) : cross2 a b = (starRingEnd ℂ a * b).im := by
  unfold cross2; rfl

lemma cross2_expand (a b : ℂ) : cross2 a b = a.re * b.im - a.im * b.re := by
  rw [cross2_def]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma isPosOrientedTriple_iff_cross2 (a b c : ℂ) :
    IsPosOrientedTriple a b c ↔ 0 < cross2 (b - a) (c - a) := by
  rw [isPosOrientedTriple_def, cross2_def]

@[simp] lemma cross2_self (a : ℂ) : cross2 a a = 0 := by rw [cross2_expand]; ring

lemma cross2_anticomm (a b : ℂ) : cross2 b a = -cross2 a b := by
  rw [cross2_expand, cross2_expand]; ring

lemma cross2_add_right (a b c : ℂ) : cross2 a (b + c) = cross2 a b + cross2 a c := by
  simp only [cross2_expand, Complex.add_re, Complex.add_im]; ring

lemma cross2_smul_right (t : ℝ) (a b : ℂ) : cross2 a ((t : ℂ) * b) = t * cross2 a b := by
  simp only [cross2_expand, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma cross2_smul_left (t : ℝ) (a b : ℂ) : cross2 ((t : ℂ) * a) b = t * cross2 a b := by
  simp only [cross2_expand, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma continuous_cross2_right (a b : ℂ) :
    Continuous (fun z : ℂ ↦ cross2 (b - a) (z - a)) := by
  have h : (fun z : ℂ ↦ cross2 (b - a) (z - a)) =
      fun z ↦ (b - a).re * (z.im - a.im) - (b - a).im * (z.re - a.re) := by
    ext z; simp only [cross2_expand, Complex.sub_re, Complex.sub_im]
  rw [h]
  exact ((continuous_const.mul (Complex.continuous_im.sub continuous_const)).sub
    (continuous_const.mul (Complex.continuous_re.sub continuous_const)))

lemma isOpen_isPosOrientedTriple_right (a b : ℂ) :
    IsOpen {z : ℂ | IsPosOrientedTriple a b z} := by
  have h : {z : ℂ | IsPosOrientedTriple a b z} =
      (fun z : ℂ ↦ cross2 (b - a) (z - a)) ⁻¹' Set.Ioi 0 := by
    ext z; exact isPosOrientedTriple_iff_cross2 a b z
  rw [h]
  exact isOpen_Ioi.preimage (continuous_cross2_right a b)

lemma isOpen_isPosOrientedTriple_mid (a c : ℂ) :
    IsOpen {z : ℂ | IsPosOrientedTriple a z c} := by
  have h : {z : ℂ | IsPosOrientedTriple a z c} = {z : ℂ | IsPosOrientedTriple c a z} := by
    ext z
    simp only [Set.mem_ofPred_eq, isPosOrientedTriple_iff_cross2, cross2_expand,
      Complex.sub_re, Complex.sub_im]
    constructor <;> intro h <;> linarith
  rw [h]
  exact isOpen_isPosOrientedTriple_right c a

lemma isPosOrientedTriple_swap (a b z : ℂ) :
    IsPosOrientedTriple b a z ↔ cross2 (b - a) (z - a) < 0 := by
  simp only [isPosOrientedTriple_iff_cross2, cross2_expand, Complex.sub_re, Complex.sub_im]
  constructor <;> intro h <;> linarith

/-- Barycentric identity for any three complex numbers `a, b, c`: the three signed areas with `z`
sum to the total signed area `A = cross2 (b - a) (c - a)` and reconstruct `A * z`. -/
lemma barycentric_sum (a b c z : ℂ) :
    cross2 (c - b) (z - b) + cross2 (a - c) (z - c) + cross2 (b - a) (z - a) =
      cross2 (b - a) (c - a) := by
  simp only [cross2_expand, Complex.sub_re, Complex.sub_im]; ring

/-- Vector barycentric reconstruction identity:
`α * a + β * b + γ * c = A * z` where `A = cross2 (b - a) (c - a)`. -/
lemma barycentric_combo (a b c z : ℂ) :
    ((cross2 (c - b) (z - b) : ℝ) : ℂ) * a + ((cross2 (a - c) (z - c) : ℝ) : ℂ) * b +
      ((cross2 (b - a) (z - a) : ℝ) : ℂ) * c = ((cross2 (b - a) (c - a) : ℝ) : ℂ) * z := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, cross2_expand, Complex.sub_re, Complex.sub_im]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, cross2_expand, Complex.sub_re, Complex.sub_im]
    ring

/-- Any point strictly inside a positively oriented triangle `(a, b, c)` is a strict convex
combination of `a, b, c`, and hence has norm at most `max (max ‖a‖ ‖b‖) ‖c‖`. -/
lemma norm_le_max_of_mem_openTri {a b c z : ℂ} (hpos : IsPosOrientedTriple a b c)
    (h1 : IsPosOrientedTriple a b z) (h2 : IsPosOrientedTriple b c z)
    (h3 : IsPosOrientedTriple c a z) :
    ‖z‖ ≤ max (max ‖a‖ ‖b‖) ‖c‖ := by
  set A := cross2 (b - a) (c - a)
  have hA : 0 < A := (isPosOrientedTriple_iff_cross2 a b c).mp hpos
  set α := cross2 (c - b) (z - b)
  set β := cross2 (a - c) (z - c)
  set γ := cross2 (b - a) (z - a)
  have hα : 0 < α := (isPosOrientedTriple_iff_cross2 b c z).mp h2
  have hβ : 0 < β := (isPosOrientedTriple_iff_cross2 c a z).mp h3
  have hγ : 0 < γ := (isPosOrientedTriple_iff_cross2 a b z).mp h1
  have hsum : α + β + γ = A := barycentric_sum a b c z
  have hcomb : ((α : ℝ) : ℂ) * a + ((β : ℝ) : ℂ) * b + ((γ : ℝ) : ℂ) * c =
      ((A : ℝ) : ℂ) * z := barycentric_combo a b c z
  have hnorm : A * ‖z‖ ≤ α * ‖a‖ + β * ‖b‖ + γ * ‖c‖ := by
    calc A * ‖z‖ = ‖((A : ℝ) : ℂ) * z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le]
      _ = ‖((α : ℝ) : ℂ) * a + ((β : ℝ) : ℂ) * b + ((γ : ℝ) : ℂ) * c‖ := by
            rw [← hcomb]
      _ ≤ ‖((α : ℝ) : ℂ) * a + ((β : ℝ) : ℂ) * b‖ + ‖((γ : ℝ) : ℂ) * c‖ :=
            norm_add_le _ _
      _ ≤ ‖(α : ℂ) * a‖ + ‖(β : ℂ) * b‖ + ‖(γ : ℂ) * c‖ :=
            add_le_add (norm_add_le _ _) le_rfl
      _ = α * ‖a‖ + β * ‖b‖ + γ * ‖c‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le,
              Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg hγ.le]
  set M := max (max ‖a‖ ‖b‖) ‖c‖
  have haM : ‖a‖ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hbM : ‖b‖ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcM : ‖c‖ ≤ M := le_max_right _ _
  have hle : A * ‖z‖ ≤ A * M :=
    calc A * ‖z‖ ≤ α * ‖a‖ + β * ‖b‖ + γ * ‖c‖ := hnorm
      _ ≤ α * M + β * M + γ * M := by gcongr
      _ = A * M := by rw [← hsum]; ring
  exact le_of_mul_le_mul_left hle hA

/-- Open interior triangle associated to a dart `e` of an inner triangular face: vertices
`(c e.snd, c e.fst, c (M.facePerm e).snd)` in counterclockwise order. -/
def openTriOfDart {V : Type*} {G : SimpleGraph V} (M : SimpleGraph.PlanarMap G)
    (c : V → ℂ) (e : G.Dart) : Set ℂ :=
  {z : ℂ | IsPosOrientedTriple (c e.snd) (c e.fst) z ∧
    IsPosOrientedTriple (c e.fst) (c (M.facePerm e).snd) z ∧
    IsPosOrientedTriple (c (M.facePerm e).snd) (c e.snd) z}

lemma isOpen_openTriOfDart {V : Type*} {G : SimpleGraph V} (M : SimpleGraph.PlanarMap G)
    (c : V → ℂ) (e : G.Dart) : IsOpen (openTriOfDart M c e) :=
  (isOpen_isPosOrientedTriple_right _ _).inter
    ((isOpen_isPosOrientedTriple_right _ _).inter (isOpen_isPosOrientedTriple_right _ _))

lemma openTriOfDart_facePerm {V : Type*} {G : SimpleGraph V} {M : SimpleGraph.PlanarMap G}
    {d_out : G.Dart} (hT : IsTriangulationWithBoundary M d_out) (c : V → ℂ) {e : G.Dart}
    (he : ¬ M.SameFace e d_out) :
    openTriOfDart M c (M.facePerm e) = openTriOfDart M c e := by
  have h3 : (M.facePerm ^ 3) e = e := hT.inner_face_triangle he
  have hfst : (M.facePerm e).fst = e.snd := M.facePerm_fst e
  have hfp2_snd : (M.facePerm (M.facePerm e)).snd = e.fst := by
    have hfp : M.facePerm (M.facePerm (M.facePerm e)) = e := by
      simpa only [pow_succ', pow_zero, Perm.mul_apply, Perm.one_apply] using h3
    have := congrArg (fun d : G.Dart ↦ d.fst) hfp
    rwa [M.facePerm_fst] at this
  ext z
  simp only [openTriOfDart, Set.mem_ofPred_eq, hfst, hfp2_snd]
  tauto

/-- Open triangle indexed by a face orbit `q` of `M.facePerm`. -/
noncomputable def openTri {V : Type*} {G : SimpleGraph V} (M : SimpleGraph.PlanarMap G)
    (c : V → ℂ) (q : Quotient (Perm.SameCycle.setoid M.facePerm)) : Set ℂ :=
  openTriOfDart M c (Quotient.out q)

lemma openTri_eq_openTriOfDart {V : Type*} {G : SimpleGraph V} {M : SimpleGraph.PlanarMap G}
    {d_out : G.Dart} (hT : IsTriangulationWithBoundary M d_out) (c : V → ℂ) {e : G.Dart}
    (he : ¬ M.SameFace e d_out) :
    openTri M c (Quotient.mk (Perm.SameCycle.setoid M.facePerm) e) = openTriOfDart M c e := by
  let s := Perm.SameCycle.setoid M.facePerm
  set q : Quotient s := Quotient.mk s e
  set e₀ : G.Dart := Quotient.out q
  have hsf : M.SameFace e₀ e := @Quotient.exact _ s e₀ e (Quotient.out_eq q)
  have he₀ : ¬ M.SameFace e₀ d_out := fun h ↦ he (hsf.symm.trans h)
  obtain ⟨k, hk⟩ := hsf
  have hstep : ∀ n : ℤ, openTriOfDart M c ((M.facePerm ^ n) e₀) = openTriOfDart M c e₀ := by
    intro n
    refine Int.induction_on n rfl (fun m ih ↦ ?_) (fun m ih ↦ ?_)
    · rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
      have hsf_m : M.SameFace e₀ ((M.facePerm ^ (m : ℤ)) e₀) := ⟨(m : ℤ), rfl⟩
      have hnot : ¬ M.SameFace ((M.facePerm ^ (m : ℤ)) e₀) d_out := fun h ↦
        he₀ (hsf_m.trans h)
      rw [openTriOfDart_facePerm hT c hnot, ih]
    · have hprev :
          M.facePerm ((M.facePerm ^ (-(m : ℤ) - 1)) e₀) = (M.facePerm ^ (-(m : ℤ))) e₀ := by
        rw [← Perm.mul_apply, ← zpow_one_add,
          show (1 : ℤ) + (-(m : ℤ) - 1) = -(m : ℤ) by ring]
      have hsf_m : M.SameFace e₀ ((M.facePerm ^ (-(m : ℤ) - 1)) e₀) :=
        ⟨-(m : ℤ) - 1, rfl⟩
      have hnot : ¬ M.SameFace ((M.facePerm ^ (-(m : ℤ) - 1)) e₀) d_out := fun h ↦
        he₀ (hsf_m.trans h)
      rw [← openTriOfDart_facePerm hT c hnot, hprev, ih]
  change openTriOfDart M c e₀ = openTriOfDart M c e
  rw [← hk, hstep k]

lemma isOpen_openTri {V : Type*} {G : SimpleGraph V} (M : SimpleGraph.PlanarMap G)
    (c : V → ℂ) (q : Quotient (Perm.SameCycle.setoid M.facePerm)) : IsOpen (openTri M c q) :=
  isOpen_openTriOfDart M c (Quotient.out q)

lemma isOpen_unitDisk_set : IsOpen unitDisk := Metric.isOpen_ball

/-- Open boundary cap associated to an outer dart `e` (`v₀ = e.fst`, `v₁ = e.snd`,
`u₀ = unitDir (c v₀)`, `u₁ = unitDir (c v₁)`), bounded by `[c v₀, c v₁]`, `[c v₀, u₀]`,
`[c v₁, u₁]`, and the counterclockwise unit-circle arc from `u₀` to `u₁`. -/
noncomputable def openCap {V : Type*} {G : SimpleGraph V} (c : V → ℂ) (e : G.Dart) : Set ℂ :=
  let u₀ := unitDir (c e.fst)
  let u₁ := unitDir (c e.snd)
  let φ := ccwAngle u₀ u₁
  if φ < Real.pi then
    {z ∈ unitDisk | IsPosOrientedTriple (c e.snd) (c e.fst) z ∧
      IsPosOrientedTriple 0 u₀ z ∧ IsPosOrientedTriple 0 z u₁}
  else if φ = Real.pi then
    {z ∈ unitDisk | IsPosOrientedTriple (c e.snd) (c e.fst) z}
  else
    {z ∈ unitDisk | IsPosOrientedTriple (c e.snd) (c e.fst) z ∨
      IsPosOrientedTriple 0 u₀ z ∨ IsPosOrientedTriple 0 z u₁}

lemma isOpen_openCap {V : Type*} {G : SimpleGraph V} (c : V → ℂ) (e : G.Dart) :
    IsOpen (openCap c e) := by
  unfold openCap
  dsimp only
  split_ifs
  · exact isOpen_unitDisk_set.inter ((isOpen_isPosOrientedTriple_right _ _).inter
      ((isOpen_isPosOrientedTriple_right _ _).inter (isOpen_isPosOrientedTriple_mid _ _)))
  · exact isOpen_unitDisk_set.inter (isOpen_isPosOrientedTriple_right _ _)
  · exact isOpen_unitDisk_set.inter ((isOpen_isPosOrientedTriple_right _ _).union
      ((isOpen_isPosOrientedTriple_right _ _).union (isOpen_isPosOrientedTriple_mid _ _)))

lemma openCap_subset_unitDisk {V : Type*} {G : SimpleGraph V} (c : V → ℂ) (e : G.Dart) :
    openCap c e ⊆ unitDisk := by
  unfold openCap; dsimp only; split_ifs <;> exact fun z hz ↦ hz.1

/-- The 1-skeleton of the developing packing inside `closedUnitDisk`: the union of all closed edge
segments `[c u, c v]` and all outer radial segments `[c v, unitDir (c v)]`. -/
noncomputable def packingSkeleton {V : Type*} {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (c : V → ℂ) : Set ℂ :=
  (⋃ d : G.Dart, segment ℝ (c d.fst) (c d.snd)) ∪
    (⋃ d : {d : G.Dart // M.SameFace d_out d}, segment ℝ (c d.1.fst) (unitDir (c d.1.fst)))

/-- The number of open inner triangles and open boundary caps containing a point `z : ℂ`. -/
noncomputable def coverCount {V : Type*} {G : SimpleGraph V} [Fintype G.Dart]
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (c : V → ℂ) (z : ℂ) : ℕ := by
  classical
  let Q := Quotient (Perm.SameCycle.setoid M.facePerm)
  let q_out : Q := Quotient.mk _ d_out
  exact (Finset.univ.filter (fun q : Q ↦ q ≠ q_out ∧ z ∈ openTri M c q)).card +
    (Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e ∧ z ∈ openCap c e)).card

lemma openTriOfDart_def {V : Type*} {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (c : V → ℂ) (e : G.Dart) (z : ℂ) :
    z ∈ openTriOfDart M c e ↔
      IsPosOrientedTriple (c e.snd) (c e.fst) z ∧
      IsPosOrientedTriple (c e.fst) (c (M.facePerm e).snd) z ∧
      IsPosOrientedTriple (c (M.facePerm e).snd) (c e.snd) z := by
  unfold openTriOfDart; rfl

lemma openTri_def {V : Type*} {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (c : V → ℂ)
    (q : Quotient (Perm.SameCycle.setoid M.facePerm)) :
    openTri M c q = openTriOfDart M c (Quotient.out q) := by
  unfold openTri; rfl

lemma openCap_def {V : Type*} {G : SimpleGraph V} (c : V → ℂ) (e : G.Dart) :
    openCap c e =
      let u₀ := unitDir (c e.fst)
      let u₁ := unitDir (c e.snd)
      let φ := ccwAngle u₀ u₁
      if φ < Real.pi then
        {z ∈ unitDisk | IsPosOrientedTriple (c e.snd) (c e.fst) z ∧
          IsPosOrientedTriple 0 u₀ z ∧ IsPosOrientedTriple 0 z u₁}
      else if φ = Real.pi then
        {z ∈ unitDisk | IsPosOrientedTriple (c e.snd) (c e.fst) z}
      else
        {z ∈ unitDisk | IsPosOrientedTriple (c e.snd) (c e.fst) z ∨
          IsPosOrientedTriple 0 u₀ z ∨ IsPosOrientedTriple 0 z u₁} := by
  unfold openCap; rfl

lemma packingSkeleton_def {V : Type*} {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (c : V → ℂ) :
    packingSkeleton M d_out c =
      (⋃ d : G.Dart, segment ℝ (c d.fst) (c d.snd)) ∪
        (⋃ d : {d : G.Dart // M.SameFace d_out d},
          segment ℝ (c d.1.fst) (unitDir (c d.1.fst))) := by
  unfold packingSkeleton; rfl

lemma coverCount_eq_card_add_card {V : Type*} {G : SimpleGraph V} [Fintype G.Dart]
    (M : SimpleGraph.PlanarMap G) (d_out : G.Dart) (c : V → ℂ) (z : ℂ)
    [Fintype (Quotient (Perm.SameCycle.setoid M.facePerm))]
    [DecidablePred fun q : Quotient (Perm.SameCycle.setoid M.facePerm) ↦
      q ≠ Quotient.mk _ d_out ∧ z ∈ openTri M c q]
    [DecidablePred fun e : G.Dart ↦ M.SameFace d_out e ∧ z ∈ openCap c e] :
    coverCount M d_out c z =
      (Finset.univ.filter (fun q : Quotient (Perm.SameCycle.setoid M.facePerm) ↦
        q ≠ Quotient.mk _ d_out ∧ z ∈ openTri M c q)).card +
      (Finset.univ.filter (fun e : G.Dart ↦ M.SameFace d_out e ∧ z ∈ openCap c e)).card := by
  unfold coverCount
  dsimp only
  congr 1
  · congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end RegionDefs

section LocalBoundary

lemma mem_segment_iff_complex (a b z : ℂ) :
    z ∈ segment ℝ a b ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b := by
  simp only [segment, Set.mem_ofPred_eq, Complex.real_smul]
  constructor
  · rintro ⟨x, y, hx, hy, hxy, hEq⟩
    exact ⟨y, hy, by linarith, by rw [← hEq]; congr 1; congr 1; congr 1; linarith⟩
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩

lemma mem_openSegment_iff_complex (a b z : ℂ) :
    z ∈ openSegment ℝ a b ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b := by
  simp only [openSegment, Set.mem_ofPred_eq, Complex.real_smul]
  constructor
  · rintro ⟨x, y, hx, hy, hxy, hEq⟩
    exact ⟨y, hy, by linarith, by rw [← hEq]; congr 1; congr 1; congr 1; linarith⟩
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩

lemma cross2_eq_zero_of_mem_segment {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    cross2 (b - a) (z - a) = 0 := by
  obtain ⟨t, _, _, rfl⟩ := (mem_segment_iff_complex a b z).mp hz
  simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma exists_param_of_cross2_zero {a b z : ℂ} (hab : a ≠ b) (h0 : cross2 (b - a) (z - a) = 0) :
    ∃ t : ℝ, z = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hre_or_im : (b - a).re ≠ 0 ∨ (b - a).im ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (Complex.ext h.1 h.2)
  rw [cross2_expand] at h0
  rcases hre_or_im with hre | him
  · refine ⟨(z - a).re / (b - a).re, Complex.ext ?_ ?_⟩
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.sub_re] at *
      field_simp [hre]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.sub_re, Complex.sub_im] at *
      field_simp [hre]; linarith
  · refine ⟨(z - a).im / (b - a).im, Complex.ext ?_ ?_⟩
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.sub_re, Complex.sub_im] at *
      field_simp [him]; linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.sub_im] at *
      field_simp [him]; ring

lemma exists_real_mul_of_cross2_zero {u z : ℂ} (hu : u ≠ 0) (h0 : cross2 u z = 0) :
    ∃ t : ℝ, z = (t : ℂ) * u := by
  have h : cross2 (u - 0) (z - 0) = 0 := by simpa using h0
  obtain ⟨t, ht⟩ := exists_param_of_cross2_zero hu.symm h
  exact ⟨t, by simpa using ht⟩

lemma sin_neg_of_pi_lt_of_lt_two_pi {x : ℝ} (h1 : Real.pi < x) (h2 : x < 2 * Real.pi) :
    Real.sin x < 0 := by
  have h : Real.sin x = -Real.sin (x - Real.pi) := by rw [Real.sin_sub_pi]; ring
  rw [h]
  linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < x - Real.pi) (by linarith)]

lemma cross2_unitDir_eq_sin (z₁ z₂ : ℂ) :
    cross2 (unitDir z₁) (unitDir z₂) = Real.sin (ccwAngle (unitDir z₁) (unitDir z₂)) := by
  have hu₁ : unitDir z₁ ≠ 0 := unitDir_ne_zero z₁
  have hu₂ : unitDir z₂ ≠ 0 := unitDir_ne_zero z₂
  have hdiv := unitDir_div_eq_exp_ccwAngle hu₁ hu₂
  rw [unitDir_unitDir z₁, unitDir_unitDir z₂] at hdiv
  have hmul : starRingEnd ℂ (unitDir z₁) * unitDir z₂ = unitDir z₂ / unitDir z₁ := by
    have h1 : ‖unitDir z₁‖ = 1 := norm_unitDir z₁
    have hinv : (unitDir z₁)⁻¹ = starRingEnd ℂ (unitDir z₁) := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1]; simp
    rw [div_eq_mul_inv, hinv, mul_comm]
  rw [cross2_def, hmul, hdiv, Complex.exp_ofReal_mul_I_im]

lemma unitDir_eq_neg_of_ccwAngle_eq_pi (z₁ z₂ : ℂ)
    (hpi : ccwAngle (unitDir z₁) (unitDir z₂) = Real.pi) :
    unitDir z₂ = -unitDir z₁ := by
  have hu₁ : unitDir z₁ ≠ 0 := unitDir_ne_zero z₁
  have hu₂ : unitDir z₂ ≠ 0 := unitDir_ne_zero z₂
  have hdiv := unitDir_div_eq_exp_ccwAngle hu₁ hu₂
  rw [unitDir_unitDir z₁, unitDir_unitDir z₂, hpi, Complex.exp_pi_mul_I] at hdiv
  exact (div_eq_iff hu₁).mp hdiv |>.trans (by ring)

lemma mul_unitDir_eq_self (z : ℂ) : ((‖z‖ : ℝ) : ℂ) * unitDir z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [unitDir_def, hz, ↓reduceIte]
    have hnorm : ((‖z‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp [hnorm]

lemma cross2_pos_of_openSegment_left {a b c p : ℂ} (hpos : IsPosOrientedTriple a b c)
    (hp : p ∈ openSegment ℝ a b) :
    IsPosOrientedTriple b c p ∧ IsPosOrientedTriple c a p := by
  obtain ⟨t, ht0, ht1, rfl⟩ := (mem_openSegment_iff_complex a b p).mp hp
  have hA : 0 < cross2 (b - a) (c - a) := (isPosOrientedTriple_iff_cross2 a b c).mp hpos
  refine ⟨(isPosOrientedTriple_iff_cross2 b c _).mpr ?_,
    (isPosOrientedTriple_iff_cross2 c a _).mpr ?_⟩
  · have h1 : cross2 (c - b) (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b - b) =
        (1 - t) * cross2 (b - a) (c - a) := by
      simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [h1]; nlinarith
  · have h2 : cross2 (a - c) (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b - c) =
        t * cross2 (b - a) (c - a) := by
      simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [h2]; nlinarith

/-- Closure of an open positively oriented triangle lies in the closed half-planes. -/
lemma closure_openTriOfDart_subset {V : Type*} {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (c : V → ℂ) (e : G.Dart) :
    closure (openTriOfDart M c e) ⊆
      {z : ℂ | 0 ≤ cross2 (c e.fst - c e.snd) (z - c e.snd) ∧
        0 ≤ cross2 (c (M.facePerm e).snd - c e.fst) (z - c e.fst) ∧
        0 ≤ cross2 (c e.snd - c (M.facePerm e).snd) (z - c (M.facePerm e).snd)} := by
  refine closure_minimal ?_ ?_
  · intro z ⟨h1, h2, h3⟩
    exact ⟨((isPosOrientedTriple_iff_cross2 _ _ _).mp h1).le,
      ((isPosOrientedTriple_iff_cross2 _ _ _).mp h2).le,
      ((isPosOrientedTriple_iff_cross2 _ _ _).mp h3).le⟩
  · exact (isClosed_Ici.preimage (continuous_cross2_right _ _)).inter
      ((isClosed_Ici.preimage (continuous_cross2_right _ _)).inter
        (isClosed_Ici.preimage (continuous_cross2_right _ _)))

/-- A point in the closure of an inner triangle that is not in the open triangle lies on one of its
three closed edge segments. -/
lemma mem_tri_boundary_of_closure_diff {a b d z : ℂ} (hpos : IsPosOrientedTriple a b d)
    (h1 : 0 ≤ cross2 (b - a) (z - a)) (h2 : 0 ≤ cross2 (d - b) (z - b))
    (h3 : 0 ≤ cross2 (a - d) (z - d))
    (hnot : ¬ (IsPosOrientedTriple a b z ∧ IsPosOrientedTriple b d z ∧
      IsPosOrientedTriple d a z)) :
    z ∈ segment ℝ a b ∪ segment ℝ b d ∪ segment ℝ d a := by
  set A := cross2 (b - a) (d - a)
  have hA : 0 < A := (isPosOrientedTriple_iff_cross2 a b d).mp hpos
  have hAc : ((A : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  set α := cross2 (d - b) (z - b)
  set β := cross2 (a - d) (z - d)
  set γ := cross2 (b - a) (z - a)
  have hsum : α + β + γ = A := barycentric_sum a b d z
  have hcomb : ((α : ℝ) : ℂ) * a + ((β : ℝ) : ℂ) * b + ((γ : ℝ) : ℂ) * d =
      ((A : ℝ) : ℂ) * z := barycentric_combo a b d z
  have hzero : γ = 0 ∨ α = 0 ∨ β = 0 := by
    by_contra hall; push Not at hall
    exact hnot ⟨(isPosOrientedTriple_iff_cross2 _ _ _).mpr (lt_of_le_of_ne h1 (Ne.symm hall.1)),
      (isPosOrientedTriple_iff_cross2 _ _ _).mpr (lt_of_le_of_ne h2 (Ne.symm hall.2.1)),
      (isPosOrientedTriple_iff_cross2 _ _ _).mpr (lt_of_le_of_ne h3 (Ne.symm hall.2.2))⟩
  rcases hzero with hγ | hα | hβ
  · left; left
    rw [mem_segment_iff_complex]
    refine ⟨β / A, div_nonneg h3 hA.le, (div_le_one hA).mpr (by linarith), ?_⟩
    have h1m : (1 : ℝ) - β / A = α / A := by field_simp [hA.ne']; linarith
    rw [h1m]
    apply mul_left_cancel₀ hAc
    rw [← hcomb, hγ]; push_cast; field_simp [hAc]; ring
  · left; right
    rw [mem_segment_iff_complex]
    refine ⟨γ / A, div_nonneg h1 hA.le, (div_le_one hA).mpr (by linarith), ?_⟩
    have h1m : (1 : ℝ) - γ / A = β / A := by field_simp [hA.ne']; linarith
    rw [h1m]
    apply mul_left_cancel₀ hAc
    rw [← hcomb, hα]; push_cast; field_simp [hAc]; ring
  · right
    rw [mem_segment_iff_complex]
    refine ⟨α / A, div_nonneg h2 hA.le, (div_le_one hA).mpr (by linarith), ?_⟩
    have h1m : (1 : ℝ) - α / A = γ / A := by field_simp [hA.ne']; linarith
    rw [h1m]
    apply mul_left_cancel₀ hAc
    rw [← hcomb, hβ]; push_cast; field_simp [hAc]; ring

lemma eventually_mem_openTriOfDart_const {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} (c : V → ℂ) {e : G.Dart}
    (hpos : IsPosOrientedTriple (c e.snd) (c e.fst) (c (M.facePerm e).snd))
    {p : ℂ} (hp : p ∉ segment ℝ (c e.snd) (c e.fst) ∪
      segment ℝ (c e.fst) (c (M.facePerm e).snd) ∪
      segment ℝ (c (M.facePerm e).snd) (c e.snd)) :
    ∀ᶠ z in nhds p, (z ∈ openTriOfDart M c e) ↔ (p ∈ openTriOfDart M c e) := by
  by_cases hmem : p ∈ openTriOfDart M c e
  · filter_upwards [(isOpen_openTriOfDart M c e).mem_nhds hmem] with z hz
    exact iff_of_true hz hmem
  · have hnotcl : p ∉ closure (openTriOfDart M c e) := by
      intro hcl
      have hle := closure_openTriOfDart_subset M c e hcl
      exact hp (mem_tri_boundary_of_closure_diff hpos hle.1 hle.2.1 hle.2.2 hmem)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnotcl] with z hz
    exact iff_of_false (fun h ↦ hz (subset_closure h)) hmem

lemma eventually_mem_openTriOfDart_openSegment {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} (c : V → ℂ) {e : G.Dart}
    (hpos : IsPosOrientedTriple (c e.snd) (c e.fst) (c (M.facePerm e).snd))
    {p : ℂ} (hp : p ∈ openSegment ℝ (c e.snd) (c e.fst)) :
    ∀ᶠ z in nhds p,
      z ∈ openTriOfDart M c e ↔ IsPosOrientedTriple (c e.snd) (c e.fst) z := by
  have h23 := cross2_pos_of_openSegment_left hpos hp
  have hopen : IsOpen {z : ℂ | IsPosOrientedTriple (c e.fst) (c (M.facePerm e).snd) z ∧
      IsPosOrientedTriple (c (M.facePerm e).snd) (c e.snd) z} :=
    (isOpen_isPosOrientedTriple_right _ _).inter (isOpen_isPosOrientedTriple_right _ _)
  filter_upwards [hopen.mem_nhds h23] with z ⟨h2, h3⟩
  exact ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, h2, h3⟩⟩

/-- Algebraic identities for the three defining linear functionals of `openCap c e`. -/
lemma openCap_cross2_edge_on_u0 (a b t : ℝ) (u₀ u₁ : ℂ) :
    cross2 (((a : ℝ) : ℂ) * u₀ - ((b : ℝ) : ℂ) * u₁)
        (((t : ℝ) : ℂ) * u₀ - ((b : ℝ) : ℂ) * u₁) =
      b * (t - a) * cross2 u₀ u₁ := by
  simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

lemma openCap_cross2_edge_on_u1 (a b t : ℝ) (u₀ u₁ : ℂ) :
    cross2 (((a : ℝ) : ℂ) * u₀ - ((b : ℝ) : ℂ) * u₁)
        (((t : ℝ) : ℂ) * u₁ - ((b : ℝ) : ℂ) * u₁) =
      a * (t - b) * cross2 u₀ u₁ := by
  simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

lemma openCap_cross2_u0_on_seg (a b t : ℝ) (u₀ u₁ : ℂ) :
    cross2 u₀ (((1 - t : ℝ) : ℂ) * ((a : ℂ) * u₀) + (t : ℂ) * ((b : ℂ) * u₁)) =
      t * b * cross2 u₀ u₁ := by
  simp only [cross2_expand, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

lemma openCap_cross2_u1_on_seg (a b t : ℝ) (u₀ u₁ : ℂ) :
    cross2 (((1 - t : ℝ) : ℂ) * ((a : ℂ) * u₀) + (t : ℂ) * ((b : ℂ) * u₁)) u₁ =
      (1 - t) * a * cross2 u₀ u₁ := by
  simp only [cross2_expand, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

lemma openCap_cross2_edge_pi (a b : ℝ) (u₀ z : ℂ) :
    cross2 (((a : ℝ) : ℂ) * u₀ - ((b : ℝ) : ℂ) * (-u₀))
        (z - ((b : ℝ) : ℂ) * (-u₀)) =
      (a + b) * cross2 u₀ z := by
  simp only [cross2_expand, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma openCap_setup {z₀ z₁ : ℂ} (h0 : z₀ ≠ 0) (h1 : z₁ ≠ 0)
    (hu_ne : unitDir z₀ ≠ unitDir z₁) :
    0 < ‖z₀‖ ∧ 0 < ‖z₁‖ ∧ z₀ = ((‖z₀‖ : ℝ) : ℂ) * unitDir z₀ ∧
      z₁ = ((‖z₁‖ : ℝ) : ℂ) * unitDir z₁ ∧
      cross2 (unitDir z₀) (unitDir z₁) = Real.sin (ccwAngle (unitDir z₀) (unitDir z₁)) ∧
      0 < ccwAngle (unitDir z₀) (unitDir z₁) ∧
      ccwAngle (unitDir z₀) (unitDir z₁) < 2 * Real.pi := by
  refine ⟨norm_pos_iff.mpr h0, norm_pos_iff.mpr h1, (mul_unitDir_eq_self z₀).symm,
    (mul_unitDir_eq_self z₁).symm, cross2_unitDir_eq_sin z₀ z₁, ?_,
    ccwAngle_lt_two_pi (unitDir z₀) (unitDir z₁)⟩
  refine lt_of_le_of_ne (ccwAngle_nonneg _ _) (fun hzero ↦ hu_ne ?_)
  have h := (ccwAngle_eq_zero_iff_unitDir_eq
    (unitDir_ne_zero z₀) (unitDir_ne_zero z₁)).mp hzero.symm
  simpa only [unitDir_unitDir] using h

/-- Local side-flip of `openCap c e` across the open edge segment `(c e.fst, c e.snd)`. -/
lemma eventually_mem_openCap_openSegment_edge {V : Type*} {G : SimpleGraph V}
    {c : V → ℂ} {e : G.Dart}
    (hc0 : c e.fst ≠ 0) (hc1 : c e.snd ≠ 0)
    (hu_ne : unitDir (c e.fst) ≠ unitDir (c e.snd))
    {p : ℂ} (hp_disk : p ∈ unitDisk) (hp : p ∈ openSegment ℝ (c e.fst) (c e.snd)) :
    ∀ᶠ z in nhds p, z ∈ openCap c e ↔ IsPosOrientedTriple (c e.snd) (c e.fst) z := by
  obtain ⟨ha, hb, hca, hcb, hsin, hφ_pos, hφ_lt⟩ := openCap_setup hc0 hc1 hu_ne
  set u₀ := unitDir (c e.fst); set u₁ := unitDir (c e.snd)
  set φ := ccwAngle u₀ u₁; set a := ‖c e.fst‖; set b := ‖c e.snd‖
  obtain ⟨t, ht0, ht1, rfl⟩ := (mem_openSegment_iff_complex _ _ p).mp hp
  set q : ℂ := ((1 - t : ℝ) : ℂ) * c e.fst + (t : ℂ) * c e.snd
  have hH0 : cross2 u₀ q = t * b * cross2 u₀ u₁ := by
    dsimp only [q]; rw [hca, hcb]; exact openCap_cross2_u0_on_seg a b t u₀ u₁
  have hH1 : cross2 q u₁ = (1 - t) * a * cross2 u₀ u₁ := by
    dsimp only [q]; rw [hca, hcb]; exact openCap_cross2_u1_on_seg a b t u₀ u₁
  unfold openCap
  dsimp only
  split_ifs with hlt heq
  · have hs_pos : 0 < cross2 u₀ u₁ := hsin ▸ Real.sin_pos_of_pos_of_lt_pi hφ_pos hlt
    have hp0 : IsPosOrientedTriple 0 u₀ q := by
      rw [isPosOrientedTriple_iff_cross2]; simp only [sub_zero]; rw [hH0]; positivity
    have hp1 : IsPosOrientedTriple 0 q u₁ := by
      rw [isPosOrientedTriple_iff_cross2]; simp only [sub_zero]; rw [hH1]; positivity
    have hU : IsOpen (unitDisk ∩ {z | IsPosOrientedTriple 0 u₀ z} ∩
        {z | IsPosOrientedTriple 0 z u₁}) :=
      (isOpen_unitDisk_set.inter (isOpen_isPosOrientedTriple_right _ _)).inter
        (isOpen_isPosOrientedTriple_mid _ _)
    filter_upwards [hU.mem_nhds ⟨⟨hp_disk, hp0⟩, hp1⟩] with z ⟨⟨hzd, hz0⟩, hz1⟩
    exact ⟨fun h ↦ h.2.1, fun he ↦ ⟨hzd, he, hz0, hz1⟩⟩
  · filter_upwards [isOpen_unitDisk_set.mem_nhds hp_disk] with z hzd
    exact ⟨fun h ↦ h.2, fun he ↦ ⟨hzd, he⟩⟩
  · have hgt : Real.pi < φ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hs_neg : cross2 u₀ u₁ < 0 := hsin ▸ sin_neg_of_pi_lt_of_lt_two_pi hgt hφ_lt
    have hp0 : cross2 (u₀ - 0) (q - 0) < 0 := by
      simp only [sub_zero]; rw [hH0]
      exact mul_neg_of_pos_of_neg (mul_pos ht0 hb) hs_neg
    have hp1 : cross2 (u₁ - 0) (q - 0) > 0 := by
      simp only [sub_zero]
      rw [cross2_anticomm, hH1]
      linarith [mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr ht1) ha) hs_neg]
    have hU : IsOpen (unitDisk ∩ ((fun z ↦ cross2 (u₀ - 0) (z - 0)) ⁻¹' Set.Iio 0) ∩
        ((fun z ↦ cross2 (u₁ - 0) (z - 0)) ⁻¹' Set.Ioi 0)) :=
      (isOpen_unitDisk_set.inter (isOpen_Iio.preimage (continuous_cross2_right 0 u₀))).inter
        (isOpen_Ioi.preimage (continuous_cross2_right 0 u₁))
    filter_upwards [hU.mem_nhds ⟨⟨hp_disk, hp0⟩, hp1⟩] with z ⟨⟨hzd, hz0⟩, hz1⟩
    refine ⟨fun h ↦ ?_, fun he ↦ ⟨hzd, Or.inl he⟩⟩
    rcases h.2 with he | h0 | h1
    · exact he
    · exact absurd ((isPosOrientedTriple_iff_cross2 0 u₀ z).mp h0) (not_lt.mpr hz0.le)
    · have h1' : 0 < cross2 z u₁ := by
        simpa only [sub_zero] using (isPosOrientedTriple_iff_cross2 0 z u₁).mp h1
      have h2' : 0 < cross2 u₁ z := by
        change 0 < cross2 (u₁ - 0) (z - 0) at hz1
        simpa only [sub_zero] using hz1
      rw [cross2_anticomm] at h2'
      linarith

/-- Local side-flip of `openCap c e` across the open radial segment
`(c e.fst, unitDir (c e.fst))`. -/
lemma eventually_mem_openCap_openSegment_u0 {V : Type*} {G : SimpleGraph V}
    {c : V → ℂ} {e : G.Dart}
    (hc0 : c e.fst ≠ 0) (hc1 : c e.snd ≠ 0) (ha1 : ‖c e.fst‖ < 1)
    (hu_ne : unitDir (c e.fst) ≠ unitDir (c e.snd))
    {p : ℂ} (hp_disk : p ∈ unitDisk)
    (hp : p ∈ openSegment ℝ (c e.fst) (unitDir (c e.fst))) :
    ∀ᶠ z in nhds p, z ∈ openCap c e ↔ IsPosOrientedTriple 0 (unitDir (c e.fst)) z := by
  obtain ⟨ha, hb, hca, hcb, hsin, hφ_pos, hφ_lt⟩ := openCap_setup hc0 hc1 hu_ne
  set u₀ := unitDir (c e.fst); set u₁ := unitDir (c e.snd)
  set φ := ccwAngle u₀ u₁; set a := ‖c e.fst‖; set b := ‖c e.snd‖
  obtain ⟨s, hs0, hs1, rfl⟩ := (mem_openSegment_iff_complex _ _ p).mp hp
  set q : ℂ := ((1 - s : ℝ) : ℂ) * c e.fst + (s : ℂ) * u₀
  set t := (1 - s) * a + s
  have ht_gt_a : a < t := by nlinarith
  have ht_pos : 0 < t := by linarith
  have hp_eq : q = ((t : ℝ) : ℂ) * u₀ := by
    dsimp only [q]; rw [hca]; push_cast [t]; ring
  have hHe : cross2 (c e.fst - c e.snd) (q - c e.snd) = b * (t - a) * cross2 u₀ u₁ := by
    rw [hp_eq, hca, hcb]; exact openCap_cross2_edge_on_u0 a b t u₀ u₁
  have hH1 : cross2 q u₁ = t * cross2 u₀ u₁ := by
    rw [hp_eq, cross2_smul_left]
  unfold openCap; dsimp only
  split_ifs with hlt heq
  · have hs_pos : 0 < cross2 u₀ u₁ := hsin ▸ Real.sin_pos_of_pos_of_lt_pi hφ_pos hlt
    have hpe : IsPosOrientedTriple (c e.snd) (c e.fst) q := by
      rw [isPosOrientedTriple_iff_cross2, hHe]
      exact mul_pos (mul_pos hb (sub_pos.mpr ht_gt_a)) hs_pos
    have hp1 : IsPosOrientedTriple 0 q u₁ := by
      rw [isPosOrientedTriple_iff_cross2]; simp only [sub_zero]; rw [hH1]; positivity
    have hU : IsOpen (unitDisk ∩ {z | IsPosOrientedTriple (c e.snd) (c e.fst) z} ∩
        {z | IsPosOrientedTriple 0 z u₁}) :=
      (isOpen_unitDisk_set.inter (isOpen_isPosOrientedTriple_right _ _)).inter
        (isOpen_isPosOrientedTriple_mid _ _)
    filter_upwards [hU.mem_nhds ⟨⟨hp_disk, hpe⟩, hp1⟩] with z ⟨⟨hzd, hze⟩, hz1⟩
    exact ⟨fun h ↦ h.2.2.1, fun h0 ↦ ⟨hzd, hze, h0, hz1⟩⟩
  · have hu1_neg : u₁ = -u₀ := unitDir_eq_neg_of_ccwAngle_eq_pi (c e.fst) (c e.snd) heq
    filter_upwards [isOpen_unitDisk_set.mem_nhds hp_disk] with z hzd
    have heq_cross : cross2 (c e.fst - c e.snd) (z - c e.snd) = (a + b) * cross2 u₀ z := by
      rw [hca, hcb, hu1_neg]; exact openCap_cross2_edge_pi a b u₀ z
    simp only [hzd, true_and, isPosOrientedTriple_iff_cross2, sub_zero, heq_cross]
    exact ⟨fun h ↦ pos_of_mul_pos_right h (by linarith), fun h ↦ mul_pos (by linarith) h⟩
  · have hgt : Real.pi < φ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hs_neg : cross2 u₀ u₁ < 0 := hsin ▸ sin_neg_of_pi_lt_of_lt_two_pi hgt hφ_lt
    have hpe : cross2 (c e.fst - c e.snd) (q - c e.snd) < 0 := by
      rw [hHe]; exact mul_neg_of_pos_of_neg (mul_pos hb (sub_pos.mpr ht_gt_a)) hs_neg
    have hp1 : cross2 (u₁ - 0) (q - 0) > 0 := by
      simp only [sub_zero]
      rw [cross2_anticomm, hH1]; nlinarith
    have hU : IsOpen (unitDisk ∩
        ((fun z ↦ cross2 (c e.fst - c e.snd) (z - c e.snd)) ⁻¹' Set.Iio 0) ∩
        ((fun z ↦ cross2 (u₁ - 0) (z - 0)) ⁻¹' Set.Ioi 0)) :=
      (isOpen_unitDisk_set.inter (isOpen_Iio.preimage (continuous_cross2_right _ _))).inter
        (isOpen_Ioi.preimage (continuous_cross2_right 0 u₁))
    filter_upwards [hU.mem_nhds ⟨⟨hp_disk, hpe⟩, hp1⟩] with z ⟨⟨hzd, hze⟩, hz1⟩
    refine ⟨fun h ↦ ?_, fun h0 ↦ ⟨hzd, Or.inr (Or.inl h0)⟩⟩
    rcases h.2 with he | h0 | h1
    · exact absurd ((isPosOrientedTriple_iff_cross2 _ _ _).mp he) (not_lt.mpr hze.le)
    · exact h0
    · have h1' : 0 < cross2 z u₁ := by
        simpa only [sub_zero] using (isPosOrientedTriple_iff_cross2 0 z u₁).mp h1
      have h2' : 0 < cross2 u₁ z := by
        change 0 < cross2 (u₁ - 0) (z - 0) at hz1
        simpa only [sub_zero] using hz1
      rw [cross2_anticomm] at h2'; linarith

/-- Local side-flip of `openCap c e` across the open radial segment
`(c e.snd, unitDir (c e.snd))`. -/
lemma eventually_mem_openCap_openSegment_u1 {V : Type*} {G : SimpleGraph V}
    {c : V → ℂ} {e : G.Dart}
    (hc0 : c e.fst ≠ 0) (hc1 : c e.snd ≠ 0) (hb1 : ‖c e.snd‖ < 1)
    (hu_ne : unitDir (c e.fst) ≠ unitDir (c e.snd))
    {p : ℂ} (hp_disk : p ∈ unitDisk)
    (hp : p ∈ openSegment ℝ (c e.snd) (unitDir (c e.snd))) :
    ∀ᶠ z in nhds p, z ∈ openCap c e ↔ IsPosOrientedTriple 0 z (unitDir (c e.snd)) := by
  obtain ⟨ha, hb, hca, hcb, hsin, hφ_pos, hφ_lt⟩ := openCap_setup hc0 hc1 hu_ne
  set u₀ := unitDir (c e.fst); set u₁ := unitDir (c e.snd)
  set φ := ccwAngle u₀ u₁; set a := ‖c e.fst‖; set b := ‖c e.snd‖
  obtain ⟨s, hs0, hs1, rfl⟩ := (mem_openSegment_iff_complex _ _ p).mp hp
  set q : ℂ := ((1 - s : ℝ) : ℂ) * c e.snd + (s : ℂ) * u₁
  set t := (1 - s) * b + s
  have ht_gt_b : b < t := by nlinarith
  have ht_pos : 0 < t := by linarith
  have hp_eq : q = ((t : ℝ) : ℂ) * u₁ := by
    dsimp only [q]; rw [hcb]; push_cast [t]; ring
  have hHe : cross2 (c e.fst - c e.snd) (q - c e.snd) = a * (t - b) * cross2 u₀ u₁ := by
    rw [hp_eq, hca, hcb]; exact openCap_cross2_edge_on_u1 a b t u₀ u₁
  have hH0 : cross2 u₀ q = t * cross2 u₀ u₁ := by
    rw [hp_eq, cross2_smul_right]
  unfold openCap; dsimp only
  split_ifs with hlt heq
  · have hs_pos : 0 < cross2 u₀ u₁ := hsin ▸ Real.sin_pos_of_pos_of_lt_pi hφ_pos hlt
    have hpe : IsPosOrientedTriple (c e.snd) (c e.fst) q := by
      rw [isPosOrientedTriple_iff_cross2, hHe]
      exact mul_pos (mul_pos ha (sub_pos.mpr ht_gt_b)) hs_pos
    have hp0 : IsPosOrientedTriple 0 u₀ q := by
      rw [isPosOrientedTriple_iff_cross2]; simp only [sub_zero]; rw [hH0]; positivity
    have hU : IsOpen (unitDisk ∩ {z | IsPosOrientedTriple (c e.snd) (c e.fst) z} ∩
        {z | IsPosOrientedTriple 0 u₀ z}) :=
      (isOpen_unitDisk_set.inter (isOpen_isPosOrientedTriple_right _ _)).inter
        (isOpen_isPosOrientedTriple_right _ _)
    filter_upwards [hU.mem_nhds ⟨⟨hp_disk, hpe⟩, hp0⟩] with z ⟨⟨hzd, hze⟩, hz0⟩
    exact ⟨fun h ↦ h.2.2.2, fun h1 ↦ ⟨hzd, hze, hz0, h1⟩⟩
  · have hu1_neg : u₁ = -u₀ := unitDir_eq_neg_of_ccwAngle_eq_pi (c e.fst) (c e.snd) heq
    filter_upwards [isOpen_unitDisk_set.mem_nhds hp_disk] with z hzd
    have heq_cross : cross2 (c e.fst - c e.snd) (z - c e.snd) = (a + b) * cross2 z u₁ := by
      rw [hca, hcb, hu1_neg]
      have h1 := openCap_cross2_edge_pi a b u₀ z
      rw [h1]
      have h2 : cross2 z (-u₀) = cross2 u₀ z := by
        simp only [cross2_expand, Complex.neg_re, Complex.neg_im]; ring
      rw [h2]
    simp only [hzd, true_and, isPosOrientedTriple_iff_cross2, sub_zero, heq_cross]
    exact ⟨fun h ↦ pos_of_mul_pos_right h (by linarith), fun h ↦ mul_pos (by linarith) h⟩
  · have hgt : Real.pi < φ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hs_neg : cross2 u₀ u₁ < 0 := hsin ▸ sin_neg_of_pi_lt_of_lt_two_pi hgt hφ_lt
    have hpe : cross2 (c e.fst - c e.snd) (q - c e.snd) < 0 := by
      rw [hHe]; exact mul_neg_of_pos_of_neg (mul_pos ha (sub_pos.mpr ht_gt_b)) hs_neg
    have hp0 : cross2 (u₀ - 0) (q - 0) < 0 := by
      simp only [sub_zero]; rw [hH0]; nlinarith
    have hU : IsOpen (unitDisk ∩
        ((fun z ↦ cross2 (c e.fst - c e.snd) (z - c e.snd)) ⁻¹' Set.Iio 0) ∩
        ((fun z ↦ cross2 (u₀ - 0) (z - 0)) ⁻¹' Set.Iio 0)) :=
      (isOpen_unitDisk_set.inter (isOpen_Iio.preimage (continuous_cross2_right _ _))).inter
        (isOpen_Iio.preimage (continuous_cross2_right 0 u₀))
    filter_upwards [hU.mem_nhds ⟨⟨hp_disk, hpe⟩, hp0⟩] with z ⟨⟨hzd, hze⟩, hz0⟩
    refine ⟨fun h ↦ ?_, fun h1 ↦ ⟨hzd, Or.inr (Or.inr h1)⟩⟩
    rcases h.2 with he | h0 | h1
    · exact absurd ((isPosOrientedTriple_iff_cross2 _ _ _).mp he) (not_lt.mpr hze.le)
    · exact absurd ((isPosOrientedTriple_iff_cross2 0 u₀ z).mp h0) (not_lt.mpr hz0.le)
    · exact h1

/-- Any point of `unitDisk ∩ closure (openCap c e)` not in `openCap c e` lies on one of the three
boundary segments `[c e.fst, c e.snd]`, `[c e.fst, u₀]`, `[c e.snd, u₁]`. -/
lemma mem_cap_boundary_of_closure_diff {V : Type*} {G : SimpleGraph V}
    {c : V → ℂ} {e : G.Dart}
    (hc0 : c e.fst ≠ 0) (hc1 : c e.snd ≠ 0) (ha1 : ‖c e.fst‖ < 1) (hb1 : ‖c e.snd‖ < 1)
    (hu_ne : unitDir (c e.fst) ≠ unitDir (c e.snd))
    {p : ℂ} (hp_disk : p ∈ unitDisk)
    (hcl : p ∈ closure (openCap c e)) (hnot : p ∉ openCap c e) :
    p ∈ segment ℝ (c e.fst) (c e.snd) ∪ segment ℝ (c e.fst) (unitDir (c e.fst)) ∪
      segment ℝ (c e.snd) (unitDir (c e.snd)) := by
  obtain ⟨ha, hb, hca, hcb, hsin, hφ_pos, hφ_lt⟩ := openCap_setup hc0 hc1 hu_ne
  set u₀ := unitDir (c e.fst); set u₁ := unitDir (c e.snd)
  set φ := ccwAngle u₀ u₁; set a := ‖c e.fst‖; set b := ‖c e.snd‖
  have hu0_ne : u₀ ≠ 0 := unitDir_ne_zero (c e.fst)
  have hu1_ne : u₁ ≠ 0 := unitDir_ne_zero (c e.snd)
  have hu0_norm : ‖u₀‖ = 1 := norm_unitDir (c e.fst)
  have hu1_norm : ‖u₁‖ = 1 := norm_unitDir (c e.snd)
  have hc_ne : c e.fst ≠ c e.snd := fun h ↦ hu_ne (congrArg unitDir h)
  have hp_norm : ‖p‖ < 1 := mem_unitDisk.mp hp_disk
  have hseg_u0 : ∀ t : ℝ, a ≤ t → t ≤ 1 → p = ((t : ℝ) : ℂ) * u₀ →
      p ∈ segment ℝ (c e.fst) u₀ := by
    intro t hat ht1 hp_eq
    rw [mem_segment_iff_complex]
    refine ⟨(t - a) / (1 - a), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith), ?_⟩
    have hcoeff : (1 - (t - a) / (1 - a)) * a + (t - a) / (1 - a) = t := by
      field_simp [show 1 - a ≠ 0 by linarith]; ring
    rw [hp_eq, hca]
    calc ((t : ℝ) : ℂ) * u₀
        = (((1 - (t - a) / (1 - a)) * a + (t - a) / (1 - a) : ℝ) : ℂ) * u₀ := by rw [hcoeff]
      _ = ((1 - (t - a) / (1 - a) : ℝ) : ℂ) * ((a : ℂ) * u₀) +
            (((t - a) / (1 - a) : ℝ) : ℂ) * u₀ := by push_cast; ring
  have hseg_u1 : ∀ t : ℝ, b ≤ t → t ≤ 1 → p = ((t : ℝ) : ℂ) * u₁ →
      p ∈ segment ℝ (c e.snd) u₁ := by
    intro t hbt ht1 hp_eq
    rw [mem_segment_iff_complex]
    refine ⟨(t - b) / (1 - b), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith), ?_⟩
    have hcoeff : (1 - (t - b) / (1 - b)) * b + (t - b) / (1 - b) = t := by
      field_simp [show 1 - b ≠ 0 by linarith]; ring
    rw [hp_eq, hcb]
    calc ((t : ℝ) : ℂ) * u₁
        = (((1 - (t - b) / (1 - b)) * b + (t - b) / (1 - b) : ℝ) : ℂ) * u₁ := by rw [hcoeff]
      _ = ((1 - (t - b) / (1 - b) : ℝ) : ℂ) * ((b : ℂ) * u₁) +
            (((t - b) / (1 - b) : ℝ) : ℂ) * u₁ := by push_cast; ring
  unfold openCap at hcl hnot
  dsimp only at hcl hnot
  split_ifs at hcl hnot with hlt heq
  · have hs_pos : 0 < cross2 u₀ u₁ := hsin ▸ Real.sin_pos_of_pos_of_lt_pi hφ_pos hlt
    have hcl_sub : closure {z ∈ unitDisk | IsPosOrientedTriple (c e.snd) (c e.fst) z ∧
        IsPosOrientedTriple 0 u₀ z ∧ IsPosOrientedTriple 0 z u₁} ⊆
        {z | 0 ≤ cross2 (c e.fst - c e.snd) (z - c e.snd) ∧
          0 ≤ cross2 u₀ z ∧ 0 ≤ cross2 z u₁} := by
      refine closure_minimal ?_ ?_
      · intro z hz
        refine ⟨((isPosOrientedTriple_iff_cross2 _ _ _).mp hz.2.1).le, ?_, ?_⟩
        · simpa only [sub_zero] using ((isPosOrientedTriple_iff_cross2 0 u₀ z).mp hz.2.2.1).le
        · simpa only [sub_zero] using ((isPosOrientedTriple_iff_cross2 0 z u₁).mp hz.2.2.2).le
      · have hcont1 : Continuous (fun z : ℂ ↦ cross2 u₀ z) := by
          simpa only [sub_zero] using continuous_cross2_right 0 u₀
        have hcont2 : Continuous (fun z : ℂ ↦ cross2 z u₁) := by
          have : (fun z : ℂ ↦ cross2 z u₁) = fun z ↦ -cross2 (u₁ - 0) (z - 0) := by
            ext z; rw [sub_zero, sub_zero, cross2_anticomm]
          rw [this]; exact (continuous_cross2_right 0 u₁).neg
        exact (isClosed_Ici.preimage (continuous_cross2_right _ _)).inter
          ((isClosed_Ici.preimage hcont1).inter (isClosed_Ici.preimage hcont2))
    obtain ⟨hpe, hp0, hp1⟩ := hcl_sub hcl
    have hzero : cross2 (c e.fst - c e.snd) (p - c e.snd) = 0 ∨
        cross2 u₀ p = 0 ∨ cross2 p u₁ = 0 := by
      by_contra hall; push Not at hall
      exact hnot ⟨hp_disk,
        (isPosOrientedTriple_iff_cross2 _ _ _).mpr (lt_of_le_of_ne hpe (Ne.symm hall.1)),
        (isPosOrientedTriple_iff_cross2 0 u₀ p).mpr (by
          simpa only [sub_zero] using lt_of_le_of_ne hp0 (Ne.symm hall.2.1)),
        (isPosOrientedTriple_iff_cross2 0 p u₁).mpr (by
          simpa only [sub_zero] using lt_of_le_of_ne hp1 (Ne.symm hall.2.2))⟩
    rcases hzero with h0 | h0 | h0
    · left; left
      have h0' : cross2 (c e.snd - c e.fst) (p - c e.fst) = 0 := by
        simp only [cross2_expand, Complex.sub_re, Complex.sub_im] at h0 ⊢; linarith
      obtain ⟨t, ht_eq⟩ := exists_param_of_cross2_zero hc_ne h0'
      rw [ht_eq, hca, hcb, openCap_cross2_u0_on_seg] at hp0
      rw [ht_eq, hca, hcb, openCap_cross2_u1_on_seg] at hp1
      exact (mem_segment_iff_complex _ _ p).mpr
        ⟨t, by nlinarith [mul_pos hb hs_pos], by nlinarith [mul_pos ha hs_pos], ht_eq⟩
    · left; right
      obtain ⟨t, ht_eq⟩ := exists_real_mul_of_cross2_zero hu0_ne h0
      have ht_le : t ≤ 1 := by
        have h1 : |t| < 1 := by
          simpa [ht_eq, norm_mul, hu0_norm] using hp_norm
        exact le_of_lt (le_abs_self t |>.trans_lt h1)
      rw [ht_eq, hca, hcb, openCap_cross2_edge_on_u0] at hpe
      exact hseg_u0 t (by nlinarith [mul_pos hb hs_pos]) ht_le ht_eq
    · right
      have h0' : cross2 u₁ p = 0 := by rw [cross2_anticomm]; linarith
      obtain ⟨t, ht_eq⟩ := exists_real_mul_of_cross2_zero hu1_ne h0'
      have ht_le : t ≤ 1 := by
        have h1 : |t| < 1 := by
          simpa [ht_eq, norm_mul, hu1_norm] using hp_norm
        exact le_of_lt (le_abs_self t |>.trans_lt h1)
      rw [ht_eq, hca, hcb, openCap_cross2_edge_on_u1] at hpe
      exact hseg_u1 t (by nlinarith [mul_pos ha hs_pos]) ht_le ht_eq
  · have hu1_neg : u₁ = -u₀ := unitDir_eq_neg_of_ccwAngle_eq_pi (c e.fst) (c e.snd) heq
    have hcl_sub : closure {z ∈ unitDisk | IsPosOrientedTriple (c e.snd) (c e.fst) z} ⊆
        {z | 0 ≤ cross2 (c e.fst - c e.snd) (z - c e.snd)} :=
      closure_minimal (fun z hz ↦ ((isPosOrientedTriple_iff_cross2 _ _ _).mp hz.2).le)
        (isClosed_Ici.preimage (continuous_cross2_right _ _))
    have hpe_ge : 0 ≤ cross2 (c e.fst - c e.snd) (p - c e.snd) := hcl_sub hcl
    have hpe_le : cross2 (c e.fst - c e.snd) (p - c e.snd) ≤ 0 := by
      by_contra hgt
      exact hnot ⟨hp_disk, (isPosOrientedTriple_iff_cross2 _ _ _).mpr (not_le.mp hgt)⟩
    have hpe_eq : cross2 (c e.fst - c e.snd) (p - c e.snd) = 0 := le_antisymm hpe_le hpe_ge
    rw [hca, hcb, hu1_neg, openCap_cross2_edge_pi] at hpe_eq
    have hu0p : cross2 u₀ p = 0 := by nlinarith
    obtain ⟨t, ht_eq⟩ := exists_real_mul_of_cross2_zero hu0_ne hu0p
    have ht_abs : |t| < 1 := by simpa [ht_eq, norm_mul, hu0_norm] using hp_norm
    have ht_lt1 : t < 1 := (le_abs_self t).trans_lt ht_abs
    have ht_gt_neg1 : -1 < t := by linarith [neg_le_abs t]
    by_cases hta : a ≤ t
    · left; right; exact hseg_u0 t hta ht_lt1.le ht_eq
    · by_cases htb : t ≤ -b
      · right
        refine hseg_u1 (-t) (by linarith) (by linarith) ?_
        rw [ht_eq, hu1_neg]; push_cast; ring
      · left; left
        rw [mem_segment_iff_complex]
        refine ⟨(a - t) / (a + b), div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith), ?_⟩
        have hcoeff : (1 - (a - t) / (a + b)) * a - (a - t) / (a + b) * b = t := by
          field_simp [show a + b ≠ 0 by linarith]; ring
        rw [ht_eq, hca, hcb, hu1_neg]
        calc ((t : ℝ) : ℂ) * u₀
            = (((1 - (a - t) / (a + b)) * a - (a - t) / (a + b) * b : ℝ) : ℂ) * u₀ := by
              rw [hcoeff]
          _ = ((1 - (a - t) / (a + b) : ℝ) : ℂ) * ((a : ℂ) * u₀) +
                (((a - t) / (a + b) : ℝ) : ℂ) * ((b : ℂ) * -u₀) := by push_cast; ring
  · have hgt : Real.pi < φ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hs_neg : cross2 u₀ u₁ < 0 := hsin ▸ sin_neg_of_pi_lt_of_lt_two_pi hgt hφ_lt
    have hle : cross2 (c e.fst - c e.snd) (p - c e.snd) ≤ 0 ∧
        cross2 u₀ p ≤ 0 ∧ cross2 p u₁ ≤ 0 := by
      refine ⟨?_, ?_, ?_⟩
      · by_contra h
        exact hnot ⟨hp_disk, Or.inl ((isPosOrientedTriple_iff_cross2 _ _ _).mpr (not_le.mp h))⟩
      · by_contra h
        exact hnot ⟨hp_disk, Or.inr (Or.inl ((isPosOrientedTriple_iff_cross2 0 u₀ p).mpr
          (by simpa only [sub_zero] using not_le.mp h)))⟩
      · by_contra h
        exact hnot ⟨hp_disk, Or.inr (Or.inr ((isPosOrientedTriple_iff_cross2 0 p u₁).mpr
          (by simpa only [sub_zero] using not_le.mp h)))⟩
    have hzero : cross2 (c e.fst - c e.snd) (p - c e.snd) = 0 ∨
        cross2 u₀ p = 0 ∨ cross2 p u₁ = 0 := by
      by_contra hall; push Not at hall
      have hpe : cross2 (c e.fst - c e.snd) (p - c e.snd) < 0 := lt_of_le_of_ne hle.1 hall.1
      have hp0 : cross2 (u₀ - 0) (p - 0) < 0 := by
        simpa only [sub_zero] using lt_of_le_of_ne hle.2.1 hall.2.1
      have hp1 : 0 < cross2 (u₁ - 0) (p - 0) := by
        rw [sub_zero, sub_zero, cross2_anticomm]
        linarith [lt_of_le_of_ne hle.2.2 hall.2.2]
      have hU : IsOpen (((fun z ↦ cross2 (c e.fst - c e.snd) (z - c e.snd)) ⁻¹' Set.Iio 0) ∩
          ((fun z ↦ cross2 (u₀ - 0) (z - 0)) ⁻¹' Set.Iio 0) ∩
          ((fun z ↦ cross2 (u₁ - 0) (z - 0)) ⁻¹' Set.Ioi 0)) :=
        ((isOpen_Iio.preimage (continuous_cross2_right _ _)).inter
          (isOpen_Iio.preimage (continuous_cross2_right 0 u₀))).inter
          (isOpen_Ioi.preimage (continuous_cross2_right 0 u₁))
      obtain ⟨z, ⟨⟨hze, hz0⟩, hz1⟩, hzcap⟩ :=
        mem_closure_iff.mp hcl _ hU ⟨⟨hpe, hp0⟩, hp1⟩
      rcases hzcap.2 with he | h0 | h1
      · exact absurd ((isPosOrientedTriple_iff_cross2 _ _ _).mp he) (not_lt.mpr hze.le)
      · exact absurd ((isPosOrientedTriple_iff_cross2 0 u₀ z).mp h0) (not_lt.mpr hz0.le)
      · have h1' : 0 < cross2 z u₁ := by
          simpa only [sub_zero] using (isPosOrientedTriple_iff_cross2 0 z u₁).mp h1
        have h2' : 0 < cross2 u₁ z := by
          change 0 < cross2 (u₁ - 0) (z - 0) at hz1
          simpa only [sub_zero] using hz1
        rw [cross2_anticomm] at h2'; linarith
    rcases hzero with h0 | h0 | h0
    · left; left
      have h0' : cross2 (c e.snd - c e.fst) (p - c e.fst) = 0 := by
        simp only [cross2_expand, Complex.sub_re, Complex.sub_im] at h0 ⊢; linarith
      obtain ⟨t, ht_eq⟩ := exists_param_of_cross2_zero hc_ne h0'
      have hp0 := hle.2.1; rw [ht_eq, hca, hcb, openCap_cross2_u0_on_seg] at hp0
      have hp1 := hle.2.2; rw [ht_eq, hca, hcb, openCap_cross2_u1_on_seg] at hp1
      exact (mem_segment_iff_complex _ _ p).mpr
        ⟨t, by nlinarith [mul_neg_of_pos_of_neg hb hs_neg],
          by nlinarith [mul_neg_of_pos_of_neg ha hs_neg], ht_eq⟩
    · left; right
      obtain ⟨t, ht_eq⟩ := exists_real_mul_of_cross2_zero hu0_ne h0
      have ht_le : t ≤ 1 := by
        have h1 : |t| < 1 := by simpa [ht_eq, norm_mul, hu0_norm] using hp_norm
        exact le_of_lt ((le_abs_self t).trans_lt h1)
      have hpe := hle.1; rw [ht_eq, hca, hcb, openCap_cross2_edge_on_u0] at hpe
      exact hseg_u0 t (by nlinarith [mul_neg_of_pos_of_neg hb hs_neg]) ht_le ht_eq
    · right
      have h0' : cross2 u₁ p = 0 := by rw [cross2_anticomm]; linarith
      obtain ⟨t, ht_eq⟩ := exists_real_mul_of_cross2_zero hu1_ne h0'
      have ht_le : t ≤ 1 := by
        have h1 : |t| < 1 := by simpa [ht_eq, norm_mul, hu1_norm] using hp_norm
        exact le_of_lt ((le_abs_self t).trans_lt h1)
      have hpe := hle.1; rw [ht_eq, hca, hcb, openCap_cross2_edge_on_u1] at hpe
      exact hseg_u1 t (by nlinarith [mul_neg_of_pos_of_neg ha hs_neg]) ht_le ht_eq

lemma eventually_mem_openCap_const {V : Type*} {G : SimpleGraph V}
    {c : V → ℂ} {e : G.Dart}
    (hc0 : c e.fst ≠ 0) (hc1 : c e.snd ≠ 0) (ha1 : ‖c e.fst‖ < 1) (hb1 : ‖c e.snd‖ < 1)
    (hu_ne : unitDir (c e.fst) ≠ unitDir (c e.snd))
    {p : ℂ} (hp_disk : p ∈ unitDisk)
    (hp : p ∉ segment ℝ (c e.fst) (c e.snd) ∪ segment ℝ (c e.fst) (unitDir (c e.fst)) ∪
      segment ℝ (c e.snd) (unitDir (c e.snd))) :
    ∀ᶠ z in nhds p, (z ∈ openCap c e) ↔ (p ∈ openCap c e) := by
  by_cases hmem : p ∈ openCap c e
  · filter_upwards [(isOpen_openCap c e).mem_nhds hmem] with z hz
    exact iff_of_true hz hmem
  · have hnotcl : p ∉ closure (openCap c e) := fun hcl ↦
      hp (mem_cap_boundary_of_closure_diff hc0 hc1 ha1 hb1 hu_ne hp_disk hcl hmem)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnotcl] with z hz
    exact iff_of_false (fun h ↦ hz (subset_closure h)) hmem

end LocalBoundary

end PaperLib.CirclePacking

