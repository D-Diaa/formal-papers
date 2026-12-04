module

public import PaperLib.Geometry.Euclidean.RadicalLine.Basic

/-!
# Three-Sphere Intersection Trichotomy and Euclidean Witnesses

Specialization of the affine radical-line and radical-center theory to three-dimensional real
Euclidean affine spaces under standard Lean axioms, establishing the three-sphere intersection
trichotomy; `section EuclideanSpaceWitnesses` provides private non-vacuity witnesses in
`EuclideanSpace ℝ (Fin 3)`.

## Main results

* `PaperLib.EuclideanGeometry.finrank_vectorSpan_triple_eq_two`: the vector span of three affinely
  independent points has dimension `2`.
* `PaperLib.EuclideanGeometry.exists_unitNormal_vectorSpan_triple`: existence of a unit normal
  vector spanning `(vectorSpan ℝ {p₁, p₂, p₃})ᗮ` in dimension `3`.
* `PaperLib.EuclideanGeometry.Sphere.finrank_direction_radicalLine`: in dimension `3`, the
  radical line of three spheres with affinely independent centers has direction of dimension `1`.
* `PaperLib.EuclideanGeometry.Sphere.mem_radicalLine_iff_exists_real_smul_vadd`: unit-normal
  parametric characterization `{t • n +ᵥ radicalCenter s₁ s₂ s₃ | t : ℝ}` of the radical line.
* `PaperLib.EuclideanGeometry.Sphere.inter_three_spheres_eq_empty_of_power_pos`: disjoint case of
  the three-sphere intersection trichotomy when the radical-center power is positive.
* `PaperLib.EuclideanGeometry.Sphere.inter_three_spheres_eq_singleton_of_power_zero`: tangent case
  of the three-sphere intersection trichotomy when the radical-center power vanishes.
* `PaperLib.EuclideanGeometry.Sphere.inter_three_spheres_eq_pair_of_power_neg`: transverse
  two-point case of the three-sphere intersection trichotomy with explicit unit normal `n`.
* `PaperLib.EuclideanGeometry.Sphere.exists_pair_inter_three_spheres_of_power_neg`: existential
  form of the transverse two-point case of the three-sphere intersection trichotomy.

## References

* Marcel Berger, *Geometry II*, Springer, 1987, `doi:10.1007/978-3-540-93816-3`.
* H. S. M. Coxeter, *Introduction to Geometry*, Wiley, 1969.
* H. S. M. Coxeter and S. L. Greitzer, *Geometry Revisited*, Mathematical Association of America,
  1967, `doi:10.5948/upo9780883859346`.
-/

public section

open scoped Affine EuclideanSpace Real RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry

section RadicalLineThreeDim

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma vectorSpan_triple_eq_span_pair {p₁ p₂ p₃ : P} :
    vectorSpan ℝ ({p₁, p₂, p₃} : Set P) = Submodule.span ℝ {p₂ -ᵥ p₁, p₃ -ᵥ p₁} := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert p₁ ({p₂, p₃} : Set P))]
  have himg : (fun p : P ↦ p -ᵥ p₁) '' ({p₁, p₂, p₃} : Set P) =
      insert (0 : V) {p₂ -ᵥ p₁, p₃ -ᵥ p₁} := by
    ext v
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, hx⟩
      · exact Or.inl (hx.symm.trans (vsub_self _))
      · exact Or.inr (Or.inl hx.symm)
      · exact Or.inr (Or.inr hx.symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨p₁, Or.inl rfl, vsub_self p₁⟩
      · exact ⟨p₂, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨p₃, Or.inr (Or.inr rfl), rfl⟩
  rw [himg, Submodule.span_insert_zero]

private lemma vectorSpan_triple_eq_span_range {p₁ p₂ p₃ : P} :
    vectorSpan ℝ ({p₁, p₂, p₃} : Set P) =
      Submodule.span ℝ (Set.range ![p₂ -ᵥ p₁, p₃ -ᵥ p₁]) := by
  have hrange : Set.range ![p₂ -ᵥ p₁, p₃ -ᵥ p₁] = {p₂ -ᵥ p₁, p₃ -ᵥ p₁} := by
    ext v
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [vectorSpan_triple_eq_span_pair, hrange]

/-- For three affinely independent points `p₁`, `p₂`, `p₃`, the vector span of `{p₁, p₂, p₃}` has
dimension `2`. -/
theorem finrank_vectorSpan_triple_eq_two {p₁ p₂ p₃ : P}
    (haff : AffineIndependent ℝ ![p₁, p₂, p₃]) :
    Module.finrank ℝ (vectorSpan ℝ ({p₁, p₂, p₃} : Set P)) = 2 := by
  rw [vectorSpan_triple_eq_span_range,
    finrank_span_eq_card (linearIndependent_vsub_pair_of_affineIndependent haff),
    Fintype.card_fin]

private lemma finrank_orthogonal_vectorSpan_triple_eq_one [Fact (Module.finrank ℝ V = 3)]
    {p₁ p₂ p₃ : P} (haff : AffineIndependent ℝ ![p₁, p₂, p₃]) :
    Module.finrank ℝ (vectorSpan ℝ ({p₁, p₂, p₃} : Set P))ᗮ = 1 := by
  have hpos : 0 < Module.finrank ℝ V := by
    rw [Fact.out (p := Module.finrank ℝ V = 3)]
    norm_num
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos hpos
  have hsum := Submodule.finrank_add_finrank_orthogonal
    (vectorSpan ℝ ({p₁, p₂, p₃} : Set P))
  rw [finrank_vectorSpan_triple_eq_two haff, Fact.out (p := Module.finrank ℝ V = 3)] at hsum
  omega

private lemma orthogonal_vectorSpan_triple_eq_span_singleton [Fact (Module.finrank ℝ V = 3)]
    {p₁ p₂ p₃ : P} (haff : AffineIndependent ℝ ![p₁, p₂, p₃]) {n : V}
    (hn_mem : n ∈ (vectorSpan ℝ ({p₁, p₂, p₃} : Set P))ᗮ) (hn_norm : ‖n‖ = 1) :
    (vectorSpan ℝ ({p₁, p₂, p₃} : Set P))ᗮ = ℝ ∙ n := by
  have hpos : 0 < Module.finrank ℝ V := by
    rw [Fact.out (p := Module.finrank ℝ V = 3)]
    norm_num
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos hpos
  have hn_ne : n ≠ 0 := norm_ne_zero_iff.mp (by rw [hn_norm]; exact one_ne_zero)
  have hle : ℝ ∙ n ≤ (vectorSpan ℝ ({p₁, p₂, p₃} : Set P))ᗮ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hn_mem)
  have hfin : Module.finrank ℝ (ℝ ∙ n) =
      Module.finrank ℝ (vectorSpan ℝ ({p₁, p₂, p₃} : Set P))ᗮ := by
    rw [finrank_span_singleton hn_ne, finrank_orthogonal_vectorSpan_triple_eq_one haff]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

/-- For three affinely independent points `p₁`, `p₂`, `p₃` in a three-dimensional Euclidean affine
space, there exists a unit normal vector `n` spanning `(vectorSpan ℝ {p₁, p₂, p₃})ᗮ`. -/
theorem exists_unitNormal_vectorSpan_triple [Fact (Module.finrank ℝ V = 3)] {p₁ p₂ p₃ : P}
    (haff : AffineIndependent ℝ ![p₁, p₂, p₃]) :
    ∃ n : V, ‖n‖ = 1 ∧ (vectorSpan ℝ ({p₁, p₂, p₃} : Set P))ᗮ = ℝ ∙ n := by
  have hfin := finrank_orthogonal_vectorSpan_triple_eq_one haff
  have hne_bot : (vectorSpan ℝ ({p₁, p₂, p₃} : Set P))ᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin
    exact one_ne_zero hfin.symm
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  let n : V := ‖v‖⁻¹ • v
  have hn_norm : ‖n‖ = 1 := by
    dsimp [n]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hv_norm]
  have hn_mem : n ∈ (vectorSpan ℝ ({p₁, p₂, p₃} : Set P))ᗮ :=
    Submodule.smul_mem _ _ hv_mem
  exact ⟨n, hn_norm, orthogonal_vectorSpan_triple_eq_span_singleton haff hn_mem hn_norm⟩

namespace Sphere

open _root_.EuclideanGeometry.Sphere

/-- In dimension `3`, the radical line of three spheres with affinely independent centers has
dimension `1`. -/
theorem finrank_direction_radicalLine [Fact (Module.finrank ℝ V = 3)] {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center]) :
    Module.finrank ℝ (radicalLine s₁ s₂ s₃).direction = 1 := by
  rw [direction_radicalLine_of_affineIndependent haff]
  exact finrank_orthogonal_vectorSpan_triple_eq_one haff

/-- In dimension `3`, for any unit normal vector `n` to the plane of three affinely independent
centers, the radical line is parameterized as `{t • n +ᵥ radicalCenter s₁ s₂ s₃ | t : ℝ}`. -/
theorem mem_radicalLine_iff_exists_real_smul_vadd [Fact (Module.finrank ℝ V = 3)]
    {s₁ s₂ s₃ : Sphere P} (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center])
    {n : V} (hn_mem : n ∈ (vectorSpan ℝ ({s₁.center, s₂.center, s₃.center} : Set P))ᗮ)
    (hn_norm : ‖n‖ = 1) (x : P) :
    x ∈ radicalLine s₁ s₂ s₃ ↔ ∃ t : ℝ, x = t • n +ᵥ radicalCenter s₁ s₂ s₃ := by
  rw [mem_radicalLine_iff_vsub_radicalCenter_mem_orthogonal haff x,
    orthogonal_vectorSpan_triple_eq_span_singleton haff hn_mem hn_norm,
    Submodule.mem_span_singleton]
  refine exists_congr fun t ↦ ?_
  rw [eq_vadd_iff_vsub_eq, eq_comm]

private lemma mem_sphere_iff_power_eq_zero {s : Sphere P} (hr : 0 ≤ s.radius) {x : P} :
    x ∈ s ↔ s.power x = 0 := by
  rw [mem_sphere, power, sub_eq_zero, sq_eq_sq₀ dist_nonneg hr]

private lemma mem_three_spheres_iff_mem_radicalLine_and_dist_sq {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center])
    (hr₁ : 0 ≤ s₁.radius) (hr₂ : 0 ≤ s₂.radius) (hr₃ : 0 ≤ s₃.radius) (x : P) :
    (x ∈ s₁ ∧ x ∈ s₂ ∧ x ∈ s₃) ↔
      x ∈ radicalLine s₁ s₂ s₃ ∧
        dist x (radicalCenter s₁ s₂ s₃) ^ 2 = -s₁.power (radicalCenter s₁ s₂ s₃) := by
  let z₀ := radicalCenter s₁ s₂ s₃
  constructor
  · rintro ⟨hx₁, hx₂, hx₃⟩
    have hx_rad : x ∈ radicalLine s₁ s₂ s₃ :=
      mem_radicalLine_of_mem_of_mem_of_mem hx₁ hx₂ hx₃
    have hpyth := power_left_eq_power_radicalCenter_add_dist_sq haff hx_rad
    have hp₁ : s₁.power x = 0 := (mem_sphere_iff_power_eq_zero hr₁).mp hx₁
    refine ⟨hx_rad, ?_⟩
    change dist x z₀ ^ 2 = -s₁.power z₀
    linarith
  · rintro ⟨hx_rad, hdist⟩
    have hpyth := power_left_eq_power_radicalCenter_add_dist_sq haff hx_rad
    have hp₁ : s₁.power x = 0 := by
      change dist x z₀ ^ 2 = -s₁.power z₀ at hdist
      change s₁.power x = s₁.power z₀ + dist x z₀ ^ 2 at hpyth
      linarith
    obtain ⟨h₁₂, h₂₃⟩ := mem_radicalLine_iff.mp hx_rad
    have hp₂ : s₂.power x = 0 := h₁₂.symm.trans hp₁
    have hp₃ : s₃.power x = 0 := h₂₃.symm.trans hp₂
    exact ⟨(mem_sphere_iff_power_eq_zero hr₁).mpr hp₁,
      (mem_sphere_iff_power_eq_zero hr₂).mpr hp₂,
      (mem_sphere_iff_power_eq_zero hr₃).mpr hp₃⟩

/-- **Three-sphere intersection trichotomy (disjoint case)**: when three spheres in dimension `3`
have affinely independent centers, nonnegative radii, and strictly positive power at their radical
center, their triple intersection is empty. -/
theorem inter_three_spheres_eq_empty_of_power_pos {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center])
    (hr₁ : 0 ≤ s₁.radius) (hr₂ : 0 ≤ s₂.radius) (hr₃ : 0 ≤ s₃.radius)
    (hpow : 0 < s₁.power (radicalCenter s₁ s₂ s₃)) :
    {x : P | x ∈ s₁ ∧ x ∈ s₂ ∧ x ∈ s₃} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨-, hdist⟩ :=
    (mem_three_spheres_iff_mem_radicalLine_and_dist_sq haff hr₁ hr₂ hr₃ x).mp hx
  have hsq : 0 ≤ dist x (radicalCenter s₁ s₂ s₃) ^ 2 := sq_nonneg _
  linarith

/-- **Three-sphere intersection trichotomy (tangent case)**: when three spheres in dimension `3`
have affinely independent centers, nonnegative radii, and zero power at their radical center,
their triple intersection is the singleton `{radicalCenter s₁ s₂ s₃}`. -/
theorem inter_three_spheres_eq_singleton_of_power_zero {s₁ s₂ s₃ : Sphere P}
    (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center])
    (hr₁ : 0 ≤ s₁.radius) (hr₂ : 0 ≤ s₂.radius) (hr₃ : 0 ≤ s₃.radius)
    (hpow : s₁.power (radicalCenter s₁ s₂ s₃) = 0) :
    {x : P | x ∈ s₁ ∧ x ∈ s₂ ∧ x ∈ s₃} = {radicalCenter s₁ s₂ s₃} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [mem_three_spheres_iff_mem_radicalLine_and_dist_sq haff hr₁ hr₂ hr₃ x, hpow, neg_zero,
    sq_eq_zero_iff, dist_eq_zero]
  exact and_iff_right_of_imp fun hx ↦ hx ▸ radicalCenter_mem_radicalLine haff

/-- **Three-sphere intersection trichotomy (transverse two-point case)**: when three spheres in
dimension `3` have affinely independent centers, nonnegative radii, and strictly negative power at
their radical center `z₀`, for any unit normal `n` to the plane of centers and
`h = √(-s₁.power z₀)`, the points `z₀ ± h • n` are distinct, symmetric with midpoint `z₀`, form
the exact triple intersection `{pPos, pNeg}`, and span the radical line `line[ℝ, pPos, pNeg]`. -/
theorem inter_three_spheres_eq_pair_of_power_neg [Fact (Module.finrank ℝ V = 3)]
    {s₁ s₂ s₃ : Sphere P} (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center])
    (hr₁ : 0 ≤ s₁.radius) (hr₂ : 0 ≤ s₂.radius) (hr₃ : 0 ≤ s₃.radius)
    (hpow : s₁.power (radicalCenter s₁ s₂ s₃) < 0) {n : V}
    (hn_mem : n ∈ (vectorSpan ℝ ({s₁.center, s₂.center, s₃.center} : Set P))ᗮ)
    (hn_norm : ‖n‖ = 1) :
    let z₀ := radicalCenter s₁ s₂ s₃
    let h := Real.sqrt (-s₁.power z₀)
    let pPos := h • n +ᵥ z₀
    let pNeg := (-h) • n +ᵥ z₀
    0 < h ∧ pPos ≠ pNeg ∧ midpoint ℝ pPos pNeg = z₀ ∧ pPos -ᵥ pNeg = (2 * h) • n ∧
      {x : P | x ∈ s₁ ∧ x ∈ s₂ ∧ x ∈ s₃} = {pPos, pNeg} ∧
      radicalLine s₁ s₂ s₃ = line[ℝ, pPos, pNeg] := by
  intro z₀ h pPos pNeg
  have hneg_pos : 0 < -s₁.power z₀ := neg_pos.mpr hpow
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hneg_pos
  have hh_sq : h ^ 2 = -s₁.power z₀ := Real.sq_sqrt hneg_pos.le
  have hvsub : pPos -ᵥ pNeg = (2 * h) • n := by
    dsimp [pPos, pNeg]
    rw [vadd_vsub_vadd_cancel_right, neg_smul, sub_neg_eq_add, ← two_smul ℝ (h • n), smul_smul]
  have hn_ne : n ≠ 0 := norm_ne_zero_iff.mp (by rw [hn_norm]; exact one_ne_zero)
  have hne : pPos ≠ pNeg := by
    rw [← vsub_ne_zero, hvsub]
    exact smul_ne_zero (by linarith) hn_ne
  have hmid : midpoint ℝ pPos pNeg = z₀ := by
    apply vsub_right_cancel (p := pPos)
    rw [left_vsub_midpoint, invOf_eq_inv, hvsub, smul_smul]
    have hhalf : (2⁻¹ : ℝ) * (2 * h) = h := by ring
    rw [hhalf]
    dsimp [pPos]
    rw [vadd_vsub]
  have hinter : {x : P | x ∈ s₁ ∧ x ∈ s₂ ∧ x ∈ s₃} = {pPos, pNeg} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [mem_three_spheres_iff_mem_radicalLine_and_dist_sq haff hr₁ hr₂ hr₃ x,
      mem_radicalLine_iff_exists_real_smul_vadd haff hn_mem hn_norm x]
    constructor
    · rintro ⟨⟨t, rfl⟩, hdist⟩
      have ht_sq : t ^ 2 = h ^ 2 := by
        have hnorm : dist (t • n +ᵥ z₀) z₀ ^ 2 = t ^ 2 := by
          rw [dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_eq_abs, hn_norm, mul_one,
            sq_abs]
        linarith [hnorm, hdist, hh_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht_sq with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · refine ⟨⟨h, rfl⟩, ?_⟩
        rw [dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_eq_abs, hn_norm, mul_one,
          sq_abs, hh_sq]
      · refine ⟨⟨-h, rfl⟩, ?_⟩
        rw [dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_eq_abs, hn_norm, mul_one,
          sq_abs, neg_sq, hh_sq]
  have hline : radicalLine s₁ s₂ s₃ = line[ℝ, pPos, pNeg] := by
    have hpos : 0 < Module.finrank ℝ V := by
      rw [Fact.out (p := Module.finrank ℝ V = 3)]
      norm_num
    have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos hpos
    have hpPos_rad : pPos ∈ radicalLine s₁ s₂ s₃ :=
      (mem_radicalLine_iff_exists_real_smul_vadd haff hn_mem hn_norm pPos).mpr ⟨h, rfl⟩
    have hpNeg_rad : pNeg ∈ radicalLine s₁ s₂ s₃ :=
      (mem_radicalLine_iff_exists_real_smul_vadd haff hn_mem hn_norm pNeg).mpr ⟨-h, rfl⟩
    have hle : line[ℝ, pPos, pNeg] ≤ radicalLine s₁ s₂ s₃ := by
      rw [affineSpan_le]
      intro y hy
      rcases hy with rfl | rfl
      · exact hpPos_rad
      · exact hpNeg_rad
    have hfin_line : Module.finrank ℝ (line[ℝ, pPos, pNeg]).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair_rev,
        finrank_span_singleton (vsub_ne_zero.mpr hne.symm)]
    have hdir : (line[ℝ, pPos, pNeg]).direction = (radicalLine s₁ s₂ s₃).direction :=
      Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
        (hfin_line.trans (finrank_direction_radicalLine haff).symm)
    exact (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
      ⟨pPos, left_mem_affineSpan_pair ℝ pPos pNeg⟩ hle).symm
  exact ⟨hh_pos, hne, hmid, hvsub, hinter, hline⟩

/-- Existential form of the transverse two-point case of the three-sphere intersection trichotomy
in dimension `3`, without specifying a unit normal vector explicitly. -/
theorem exists_pair_inter_three_spheres_of_power_neg [Fact (Module.finrank ℝ V = 3)]
    {s₁ s₂ s₃ : Sphere P} (haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center])
    (hr₁ : 0 ≤ s₁.radius) (hr₂ : 0 ≤ s₂.radius) (hr₃ : 0 ≤ s₃.radius)
    (hpow : s₁.power (radicalCenter s₁ s₂ s₃) < 0) :
    let z₀ := radicalCenter s₁ s₂ s₃
    ∃ pPos pNeg, pPos ≠ pNeg ∧ midpoint ℝ pPos pNeg = z₀ ∧
      {x : P | x ∈ s₁ ∧ x ∈ s₂ ∧ x ∈ s₃} = {pPos, pNeg} ∧
      radicalLine s₁ s₂ s₃ = line[ℝ, pPos, pNeg] := by
  obtain ⟨n, hn_norm, hn_span⟩ := exists_unitNormal_vectorSpan_triple haff
  have hn_mem : n ∈ (vectorSpan ℝ ({s₁.center, s₂.center, s₃.center} : Set P))ᗮ :=
    hn_span ▸ Submodule.subset_span (Set.mem_singleton n)
  obtain ⟨-, hne, hmid, -, hinter, hline⟩ :=
    inter_three_spheres_eq_pair_of_power_neg haff hr₁ hr₂ hr₃ hpow hn_mem hn_norm
  exact ⟨_, _, hne, hmid, hinter, hline⟩

end Sphere

end RadicalLineThreeDim

section EuclideanSpaceWitnesses

private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl

private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl

private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma r3_dist_sq (x y : EuclideanSpace ℝ (Fin 3)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

private lemma r3_eq_iff (x y : EuclideanSpace ℝ (Fin 3)) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  rw [PiLp.ext_iff]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> assumption

private lemma r3_centers_affineIndependent :
    AffineIndependent ℝ
      ![(WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3)),
        WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ
    ![(WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3)),
      WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]] 0]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at hc
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
  simp only [vec3_zero, vec3_one, vec3_two, vsub_eq_sub,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
    at h0 h1
  have hc2 : c ⟨2, by decide⟩ = 0 := by linarith
  have hc1 : c ⟨1, by decide⟩ = 0 := by linarith
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact False.elim (hi rfl)
  · exact hc1
  · exact hc2

private lemma r3Normal_mem_orthogonal :
    (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈
      (vectorSpan ℝ ({(WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3)),
        WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]} :
        Set (EuclideanSpace ℝ (Fin 3))))ᗮ := by
  rw [vectorSpan_triple_eq_span_pair, Submodule.mem_orthogonal]
  intro u hu
  rw [Submodule.mem_span_pair] at hu
  rcases hu with ⟨a, b, rfl⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, vsub_eq_sub,
    vec3_zero, vec3_one, vec3_two, smul_eq_mul, star_trivial]
  ring

private lemma r3Normal_norm :
    ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]
  simp only [vec3_zero, vec3_one, vec3_two, star_trivial]
  norm_num

private lemma r3_equal_radius_radicalCenter (R : ℝ) :
    let s₁ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![-1, 0, 0], R⟩
    let s₂ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![1, 0, 0], R⟩
    let s₃ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![0, 1, 0], R⟩
    let z₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    Sphere.radicalCenter s₁ s₂ s₃ = z₀ ∧ s₁.power z₀ = 1 - R ^ 2 := by
  intro s₁ s₂ s₃ z₀
  have hp₁ : s₁.power z₀ = 1 - R ^ 2 := by
    rw [_root_.EuclideanGeometry.Sphere.power, r3_dist_sq]
    simp only [s₁, z₀, vec3_zero, vec3_one, vec3_two]
    ring
  have hp₂ : s₂.power z₀ = 1 - R ^ 2 := by
    rw [_root_.EuclideanGeometry.Sphere.power, r3_dist_sq]
    simp only [s₂, z₀, vec3_zero, vec3_one, vec3_two]
    ring
  have hp₃ : s₃.power z₀ = 1 - R ^ 2 := by
    rw [_root_.EuclideanGeometry.Sphere.power, r3_dist_sq]
    simp only [s₃, z₀, vec3_zero, vec3_one, vec3_two]
    ring
  have hz_rad : z₀ ∈ Sphere.radicalLine s₁ s₂ s₃ :=
    Sphere.mem_radicalLine_iff.mpr ⟨hp₁.trans hp₂.symm, hp₂.trans hp₃.symm⟩
  have hmid : midpoint ℝ s₁.center s₂.center = z₀ := by
    apply vsub_right_cancel (p := s₁.center)
    rw [left_vsub_midpoint, invOf_eq_inv, r3_eq_iff]
    simp only [PiLp.smul_apply, PiLp.sub_apply, vsub_eq_sub, smul_eq_mul, s₁, s₂, z₀,
      vec3_zero, vec3_one, vec3_two]
    norm_num
  have hz_span : z₀ ∈ affineSpan ℝ ({s₁.center, s₂.center, s₃.center} :
      Set (EuclideanSpace ℝ (Fin 3))) := by
    have hm : midpoint ℝ s₁.center s₂.center ∈ line[ℝ, s₁.center, s₂.center] :=
      AffineMap.lineMap_mem_affineSpan_pair (⅟(2 : ℝ)) s₁.center s₂.center
    rw [hmid] at hm
    exact affineSpan_mono ℝ (fun y hy ↦ by
      rcases hy with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hm
  exact ⟨(Sphere.eq_radicalCenter_of_mem (s₁ := s₁) (s₂ := s₂) (s₃ := s₃)
    r3_centers_affineIndependent hz_rad hz_span).symm, hp₁⟩

private lemma r3_mem_radicalLine_iff_of_radicalCenter_eq
    {s₁ s₂ s₃ : Sphere (EuclideanSpace ℝ (Fin 3))} {z₀ : EuclideanSpace ℝ (Fin 3)}
    (hz : Sphere.radicalCenter s₁ s₂ s₃ = z₀)
    (hc₁ : s₁.center = WithLp.toLp 2 ![-1, 0, 0])
    (hc₂ : s₂.center = WithLp.toLp 2 ![1, 0, 0])
    (hc₃ : s₃.center = WithLp.toLp 2 ![0, 1, 0])
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ Sphere.radicalLine s₁ s₂ s₃ ↔ x 0 = z₀ 0 ∧ x 1 = z₀ 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  have haff : AffineIndependent ℝ ![s₁.center, s₂.center, s₃.center] := by
    rw [hc₁, hc₂, hc₃]
    exact r3_centers_affineIndependent
  have hn_mem : (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈
      (vectorSpan ℝ ({s₁.center, s₂.center, s₃.center} :
        Set (EuclideanSpace ℝ (Fin 3))))ᗮ := by
    rw [hc₁, hc₂, hc₃]
    exact r3Normal_mem_orthogonal
  rw [Sphere.mem_radicalLine_iff_exists_real_smul_vadd haff hn_mem r3Normal_norm x, hz]
  constructor
  · rintro ⟨t, rfl⟩
    rw [vadd_eq_add]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vec3_zero, vec3_one, mul_zero, zero_add, and_self]
  · rintro ⟨hx0, hx1⟩
    refine ⟨x 2 - z₀ 2, ?_⟩
    rw [r3_eq_iff, vadd_eq_add]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vec3_zero, vec3_one, vec3_two]
    exact ⟨by linarith, by linarith, by ring⟩

/- **Three-sphere witness in `ℝ³` (disjoint case)**: spheres of radius `1 / 2` centered at
`(-1, 0, 0)`, `(1, 0, 0)`, and `(0, 1, 0)` have radical center `(0, 0, 0)`, common power `3 / 4`,
radical line `{(0, 0, t) | t ∈ ℝ}`, and empty triple intersection. -/
private theorem three_spheres_r3_disjoint_witness :
    let s₁ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![-1, 0, 0], 1 / 2⟩
    let s₂ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![1, 0, 0], 1 / 2⟩
    let s₃ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![0, 1, 0], 1 / 2⟩
    let z₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    Sphere.radicalCenter s₁ s₂ s₃ = z₀ ∧ s₁.power z₀ = 3 / 4 ∧
      {x : EuclideanSpace ℝ (Fin 3) | x ∈ s₁ ∧ x ∈ s₂ ∧ x ∈ s₃} = ∅ ∧
      ∀ x, x ∈ Sphere.radicalLine s₁ s₂ s₃ ↔ x 0 = 0 ∧ x 1 = 0 := by
  intro s₁ s₂ s₃ z₀
  obtain ⟨hz, hp⟩ := r3_equal_radius_radicalCenter (1 / 2)
  have hp' : s₁.power z₀ = 3 / 4 := by linarith
  have hpow_pos : 0 < s₁.power (Sphere.radicalCenter s₁ s₂ s₃) := by rw [hz, hp']; norm_num
  have hinter := Sphere.inter_three_spheres_eq_empty_of_power_pos
    (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) r3_centers_affineIndependent
    (by norm_num) (by norm_num) (by norm_num) hpow_pos
  refine ⟨hz, hp', hinter, fun x ↦ ?_⟩
  rw [r3_mem_radicalLine_iff_of_radicalCenter_eq hz rfl rfl rfl x]
  dsimp only [z₀]
  rw [vec3_zero, vec3_one]

/- **Three-sphere witness in `ℝ³` (tangent case)**: spheres of radius `1` centered at
`(-1, 0, 0)`, `(1, 0, 0)`, and `(0, 1, 0)` have radical center `(0, 0, 0)`, common power `0`,
radical line `{(0, 0, t) | t ∈ ℝ}`, and unique common point `(0, 0, 0)`. -/
private theorem three_spheres_r3_tangent_witness :
    let s₁ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![-1, 0, 0], 1⟩
    let s₂ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![1, 0, 0], 1⟩
    let s₃ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![0, 1, 0], 1⟩
    let z₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    Sphere.radicalCenter s₁ s₂ s₃ = z₀ ∧ s₁.power z₀ = 0 ∧
      {x : EuclideanSpace ℝ (Fin 3) | x ∈ s₁ ∧ x ∈ s₂ ∧ x ∈ s₃} = {z₀} ∧
      ∀ x, x ∈ Sphere.radicalLine s₁ s₂ s₃ ↔ x 0 = 0 ∧ x 1 = 0 := by
  intro s₁ s₂ s₃ z₀
  obtain ⟨hz, hp⟩ := r3_equal_radius_radicalCenter 1
  have hp' : s₁.power z₀ = 0 := by linarith
  have hpow_zero : s₁.power (Sphere.radicalCenter s₁ s₂ s₃) = 0 := by rw [hz, hp']
  have hinter := Sphere.inter_three_spheres_eq_singleton_of_power_zero
    (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) r3_centers_affineIndependent
    (by norm_num) (by norm_num) (by norm_num) hpow_zero
  rw [hz] at hinter
  refine ⟨hz, hp', hinter, fun x ↦ ?_⟩
  rw [r3_mem_radicalLine_iff_of_radicalCenter_eq hz rfl rfl rfl x]
  dsimp only [z₀]
  rw [vec3_zero, vec3_one]

/- **Three-sphere witness in `ℝ³` (transverse two-point case)**: spheres of radius `2` centered at
`(-1, 0, 0)`, `(1, 0, 0)`, and `(0, 1, 0)` have radical center `(0, 0, 0)`, common power `-3`,
triple intersection `{(0, 0, √3), (0, 0, -√3)}`, and radical line `{(0, 0, t) | t ∈ ℝ}`. -/
private theorem three_spheres_r3_two_point_witness :
    let s₁ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![-1, 0, 0], 2⟩
    let s₂ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![1, 0, 0], 2⟩
    let s₃ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![0, 1, 0], 2⟩
    let z₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    let pPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, Real.sqrt 3]
    let pNeg : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -Real.sqrt 3]
    Sphere.radicalCenter s₁ s₂ s₃ = z₀ ∧ s₁.power z₀ = -3 ∧ pPos ≠ pNeg ∧
      {x : EuclideanSpace ℝ (Fin 3) | x ∈ s₁ ∧ x ∈ s₂ ∧ x ∈ s₃} = {pPos, pNeg} ∧
      Sphere.radicalLine s₁ s₂ s₃ = line[ℝ, pPos, pNeg] ∧
      ∀ x, x ∈ Sphere.radicalLine s₁ s₂ s₃ ↔ x 0 = 0 ∧ x 1 = 0 := by
  intro s₁ s₂ s₃ z₀ pPos pNeg
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨hz, hp⟩ := r3_equal_radius_radicalCenter 2
  have hp' : s₁.power z₀ = -3 := by linarith
  have hpow_neg : s₁.power (Sphere.radicalCenter s₁ s₂ s₃) < 0 := by rw [hz, hp']; norm_num
  obtain ⟨-, hne, -, -, hinter, hline⟩ :=
    Sphere.inter_three_spheres_eq_pair_of_power_neg
      (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) r3_centers_affineIndependent
      (by norm_num) (by norm_num) (by norm_num) hpow_neg r3Normal_mem_orthogonal r3Normal_norm
  dsimp only at hne hinter hline
  have hpPos_eq :
      Real.sqrt (-s₁.power (Sphere.radicalCenter s₁ s₂ s₃)) •
          (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) +ᵥ
        Sphere.radicalCenter s₁ s₂ s₃ = pPos := by
    rw [hz, hp', r3_eq_iff, vadd_eq_add]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pPos,
      vec3_zero, vec3_one, vec3_two]
    norm_num
  have hpNeg_eq :
      (-Real.sqrt (-s₁.power (Sphere.radicalCenter s₁ s₂ s₃))) •
          (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) +ᵥ
        Sphere.radicalCenter s₁ s₂ s₃ = pNeg := by
    rw [hz, hp', r3_eq_iff, vadd_eq_add]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pNeg,
      vec3_zero, vec3_one, vec3_two]
    norm_num
  rw [hpPos_eq, hpNeg_eq] at hne hinter hline
  refine ⟨hz, hp', hne, hinter, hline, fun x ↦ ?_⟩
  rw [r3_mem_radicalLine_iff_of_radicalCenter_eq hz rfl rfl rfl x]
  dsimp only [z₀]
  rw [vec3_zero, vec3_one]

/- **Three-sphere witness in `ℝ³` (asymmetric radii)**: spheres centered at `(-1, 0, 0)`,
`(1, 0, 0)`, and `(0, 1, 0)` with radii `2`, `2`, and `1` have radical center `(0, 3 / 2, 0)`,
common power `-3 / 4`, triple intersection `{(0, 3 / 2, √3 / 2), (0, 3 / 2, -√3 / 2)}`, and
radical line `{(0, 3 / 2, t) | t ∈ ℝ}`. -/
private theorem three_spheres_r3_asymmetric_witness :
    let s₁ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![-1, 0, 0], 2⟩
    let s₂ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![1, 0, 0], 2⟩
    let s₃ : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![0, 1, 0], 1⟩
    let z₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, (3 / 2 : ℝ), 0]
    let pPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, (3 / 2 : ℝ), Real.sqrt 3 / 2]
    let pNeg : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, (3 / 2 : ℝ), -(Real.sqrt 3 / 2)]
    Sphere.radicalCenter s₁ s₂ s₃ = z₀ ∧ s₁.power z₀ = -(3 / 4) ∧ pPos ≠ pNeg ∧
      {x : EuclideanSpace ℝ (Fin 3) | x ∈ s₁ ∧ x ∈ s₂ ∧ x ∈ s₃} = {pPos, pNeg} ∧
      Sphere.radicalLine s₁ s₂ s₃ = line[ℝ, pPos, pNeg] ∧
      ∀ x, x ∈ Sphere.radicalLine s₁ s₂ s₃ ↔ x 0 = 0 ∧ x 1 = 3 / 2 := by
  intro s₁ s₂ s₃ z₀ pPos pNeg
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hp₁ : s₁.power z₀ = -(3 / 4) := by
    rw [_root_.EuclideanGeometry.Sphere.power, r3_dist_sq]
    simp only [s₁, z₀, vec3_zero, vec3_one, vec3_two]
    norm_num
  have hp₂ : s₂.power z₀ = -(3 / 4) := by
    rw [_root_.EuclideanGeometry.Sphere.power, r3_dist_sq]
    simp only [s₂, z₀, vec3_zero, vec3_one, vec3_two]
    norm_num
  have hp₃ : s₃.power z₀ = -(3 / 4) := by
    rw [_root_.EuclideanGeometry.Sphere.power, r3_dist_sq]
    simp only [s₃, z₀, vec3_zero, vec3_one, vec3_two]
    norm_num
  have hz_rad : z₀ ∈ Sphere.radicalLine s₁ s₂ s₃ :=
    Sphere.mem_radicalLine_iff.mpr ⟨hp₁.trans hp₂.symm, hp₂.trans hp₃.symm⟩
  have hz_vadd : ((-(1 / 4 : ℝ)) • (s₂.center -ᵥ s₁.center) +
      (3 / 2 : ℝ) • (s₃.center -ᵥ s₁.center)) +ᵥ s₁.center = z₀ := by
    rw [r3_eq_iff, vadd_eq_add]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, vsub_eq_sub, smul_eq_mul,
      s₁, s₂, s₃, z₀, vec3_zero, vec3_one, vec3_two]
    norm_num
  have hz_span : z₀ ∈ affineSpan ℝ ({s₁.center, s₂.center, s₃.center} :
      Set (EuclideanSpace ℝ (Fin 3))) := by
    have hc₁ : s₁.center ∈ affineSpan ℝ ({s₁.center, s₂.center, s₃.center} :
        Set (EuclideanSpace ℝ (Fin 3))) :=
      mem_affineSpan ℝ (Set.mem_insert s₁.center _)
    have hc₂ : s₂.center ∈ affineSpan ℝ ({s₁.center, s₂.center, s₃.center} :
        Set (EuclideanSpace ℝ (Fin 3))) :=
      mem_affineSpan ℝ (Set.mem_insert_of_mem s₁.center (Set.mem_insert s₂.center _))
    have hc₃ : s₃.center ∈ affineSpan ℝ ({s₁.center, s₂.center, s₃.center} :
        Set (EuclideanSpace ℝ (Fin 3))) :=
      mem_affineSpan ℝ
        (Set.mem_insert_of_mem s₁.center (Set.mem_insert_of_mem s₂.center (Set.mem_singleton _)))
    have hu₁ : s₂.center -ᵥ s₁.center ∈
        (affineSpan ℝ ({s₁.center, s₂.center, s₃.center} :
          Set (EuclideanSpace ℝ (Fin 3)))).direction :=
      AffineSubspace.vsub_mem_direction hc₂ hc₁
    have hu₂ : s₃.center -ᵥ s₁.center ∈
        (affineSpan ℝ ({s₁.center, s₂.center, s₃.center} :
          Set (EuclideanSpace ℝ (Fin 3)))).direction :=
      AffineSubspace.vsub_mem_direction hc₃ hc₁
    rw [← hz_vadd]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hu₁) (Submodule.smul_mem _ _ hu₂)) hc₁
  have hz : Sphere.radicalCenter s₁ s₂ s₃ = z₀ :=
    (Sphere.eq_radicalCenter_of_mem (s₁ := s₁) (s₂ := s₂) (s₃ := s₃)
      r3_centers_affineIndependent hz_rad hz_span).symm
  have hpow_neg : s₁.power (Sphere.radicalCenter s₁ s₂ s₃) < 0 := by rw [hz, hp₁]; norm_num
  obtain ⟨-, hne, -, -, hinter, hline⟩ :=
    Sphere.inter_three_spheres_eq_pair_of_power_neg
      (s₁ := s₁) (s₂ := s₂) (s₃ := s₃) r3_centers_affineIndependent
      (by norm_num) (by norm_num) (by norm_num) hpow_neg r3Normal_mem_orthogonal r3Normal_norm
  dsimp only at hne hinter hline
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  have hsqrt : Real.sqrt (-(-(3 / 4 : ℝ))) = Real.sqrt 3 / 2 := by
    rw [neg_neg, Real.sqrt_div (by norm_num), h4, Real.sqrt_sq (by norm_num)]
  have hpPos_eq :
      Real.sqrt (-s₁.power (Sphere.radicalCenter s₁ s₂ s₃)) •
          (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) +ᵥ
        Sphere.radicalCenter s₁ s₂ s₃ = pPos := by
    rw [hz, hp₁, hsqrt, r3_eq_iff, vadd_eq_add]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z₀, pPos,
      vec3_zero, vec3_one, vec3_two]
    norm_num
  have hpNeg_eq :
      (-Real.sqrt (-s₁.power (Sphere.radicalCenter s₁ s₂ s₃))) •
          (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) +ᵥ
        Sphere.radicalCenter s₁ s₂ s₃ = pNeg := by
    rw [hz, hp₁, hsqrt, r3_eq_iff, vadd_eq_add]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z₀, pNeg,
      vec3_zero, vec3_one, vec3_two]
    norm_num
  rw [hpPos_eq, hpNeg_eq] at hne hinter hline
  refine ⟨hz, hp₁, hne, hinter, hline, fun x ↦ ?_⟩
  rw [r3_mem_radicalLine_iff_of_radicalCenter_eq hz rfl rfl rfl x]
  dsimp only [z₀]
  rw [vec3_zero, vec3_one]

end EuclideanSpaceWitnesses

end PaperLib.EuclideanGeometry
