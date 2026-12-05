module

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.LinearProjection
public import PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent
public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus

import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Projective Isotropic Quadrics, Conormal Varieties, and Collinearity Loci

Field- and ring-polymorphic projective geometry for symmetric bilinear pairings, isotropic and
diagonal quadrics, projective cotangent incidence, Jacobian conormal loci, quadric tangency
singularities, collinearity loci, local complete intersection chart reductions, and coordinate
linear projection fibers, built on `Projectivization`, `Projectivization.zeroLocus`,
`Projectivization.joinLine`, `Projectivization.linearProjection`, and
`MvPolynomial.zariskiTangentSubspace`.

## Main declarations

- **Quadrics and cone critical points**: `AlgebraicGeometry.isotropicQuadricPoly`,
  `AlgebraicGeometry.diagonalQuadricPoly`, `Projectivization.isotropicQuadric`,
  `AlgebraicGeometry.sqEuclideanDist`, `AlgebraicGeometry.IsCriticalConePoint`,
  `AlgebraicGeometry.dotProduct_self_eq_of_isCriticalConePoint`,
  `AlgebraicGeometry.not_isCriticalConePoint_of_isotropic`,
  `AlgebraicGeometry.eq_zero_or_one_of_isCriticalConePoint_smul`.
- **Cotangent incidence and conormal locus**: `Projectivization.cotangentIncidence`,
  `Projectivization.diagCotangentEquivIsotropicQuadric`, `Projectivization.conormalLocus`,
  `Projectivization.mk_mem_conormalLocus_iff`, `Projectivization.quadricSingularityLocus`,
  `Projectivization.diagConormalEquivQuadricSingularity`,
  `Projectivization.mem_conormalLocus_isotropicQuadric_iff`.
- **Collinearity minors, LCI chart reduction, and projection**: `AlgebraicGeometry.twoByTwoMinor`,
  `AlgebraicGeometry.threeByThreeCollinearityMinor`,
  `AlgebraicGeometry.threeByThreeCollinearityMinor_eq_det`, `AlgebraicGeometry.IsCollinearTriple`,
  `AlgebraicGeometry.twoByTwoMinor_mul_eq_add_threeByThreeCollinearityMinor`,
  `AlgebraicGeometry.isCollinearTriple_iff_exists_smul_add_of_twoByTwoMinor_ne_zero`,
  `Projectivization.exists_twoByTwoMinor_ne_zero_iff_mk_ne`, `Projectivization.collinearityLocus`,
  `Projectivization.collinearityFiber`, `Projectivization.mem_collinearityLocus_iff_mem_sup`,
  `Projectivization.mem_collinearityLocus_iff_mk_mem_joinLine`,
  `AlgebraicGeometry.span_threeByThreeCollinearityMinor_eq_span_chart_generators`,
  `AlgebraicGeometry.card_chartCollinearityIndices`, `Projectivization.dropZeroLinearMap`,
  `Projectivization.mem_collinearityFiber_single_zero_iff_linearProjection_eq`.
- **Non-vacuity and sharpness witnesses**:
  `Projectivization.exists_mem_and_notMem_isotropicQuadric_complex`,
  `Projectivization.notMem_isotropicQuadric_rat`,
  `Projectivization.exists_mem_and_notMem_cotangentIncidence_rat`,
  `Projectivization.exists_mem_and_notMem_conormalLocus_rat`,
  `Projectivization.exists_mem_and_notMem_quadricSingularityLocus_complex`,
  `Projectivization.exists_mem_and_notMem_collinearityFiber_rat`,
  `AlgebraicGeometry.exists_isCriticalConePoint_and_not_rat`.
-/

@[expose] public section

open MvPolynomial
open scoped LinearAlgebra.Projectivization Matrix

/-! ### Part 1: Isotropic quadric, diagonal quadric, and cone critical points -/

namespace AlgebraicGeometry

section QuadricPolynomials

/-- The isotropic quadric polynomial `∑ i, (X i) ^ 2` in `MvPolynomial ι R`. -/
noncomputable def isotropicQuadricPoly (R : Type*) [CommSemiring R] (ι : Type*) [Fintype ι] :
    MvPolynomial ι R := ∑ i : ι, (X i : MvPolynomial ι R) ^ 2

theorem isotropicQuadricPoly_def (R : Type*) [CommSemiring R] (ι : Type*) [Fintype ι] :
    isotropicQuadricPoly R ι = ∑ i : ι, (X i : MvPolynomial ι R) ^ 2 := rfl
variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The diagonal quadric polynomial `∑ i, C (q i) * (X i) ^ 2` with weights `q : ι → R`. -/
noncomputable def diagonalQuadricPoly (q : ι → R) : MvPolynomial ι R :=
  ∑ i : ι, C (q i) * (X i : MvPolynomial ι R) ^ 2

theorem diagonalQuadricPoly_def (q : ι → R) :
    diagonalQuadricPoly q = ∑ i : ι, C (q i) * (X i : MvPolynomial ι R) ^ 2 := rfl

/-- Setting all diagonal weights to `1` recovers `isotropicQuadricPoly R ι`. -/
@[simp, grind =]
theorem diagonalQuadricPoly_one :
    diagonalQuadricPoly (fun _ : ι ↦ (1 : R)) = isotropicQuadricPoly R ι := by
  simp [diagonalQuadricPoly_def, isotropicQuadricPoly_def]

/-- `diagonalQuadricPoly q` is homogeneous of degree `2`. -/
theorem isHomogeneous_diagonalQuadricPoly (q : ι → R) :
    (diagonalQuadricPoly q).IsHomogeneous 2 := by
  rw [diagonalQuadricPoly_def]
  exact IsHomogeneous.sum _ _ _ fun i _ ↦ by
    simpa using (isHomogeneous_C ι (q i)).mul ((isHomogeneous_X R i).pow 2)

/-- `isotropicQuadricPoly R ι` is homogeneous of degree `2`. -/
theorem isHomogeneous_isotropicQuadricPoly : (isotropicQuadricPoly R ι).IsHomogeneous 2 := by
  rw [← diagonalQuadricPoly_one]; exact isHomogeneous_diagonalQuadricPoly (fun _ : ι ↦ (1 : R))

@[simp, grind =]
theorem eval_diagonalQuadricPoly (q x : ι → R) :
    eval x (diagonalQuadricPoly q) = ∑ i : ι, q i * x i ^ 2 := by simp [diagonalQuadricPoly_def]

@[simp, grind =]
theorem eval_isotropicQuadricPoly (x : ι → R) :
    eval x (isotropicQuadricPoly R ι) = x ⬝ᵥ x := by
  simp [isotropicQuadricPoly_def, dotProduct, sq]

@[simp, grind =]
theorem pderiv_diagonalQuadricPoly (q : ι → R) (i : ι) :
    pderiv i (diagonalQuadricPoly q) = 2 * C (q i) * X i := by
  classical
  rw [diagonalQuadricPoly_def, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow, pderiv_X_self]
    simp only [Nat.cast_ofNat, mul_one]; ring
  · intro j _ hji
    rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_pow, pderiv_X,
      Pi.single_eq_of_ne hji, mul_zero, mul_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

@[simp, grind =]
theorem pderiv_isotropicQuadricPoly (i : ι) : pderiv i (isotropicQuadricPoly R ι) = 2 * X i := by
  rw [← diagonalQuadricPoly_one, pderiv_diagonalQuadricPoly, map_one, mul_one]

end QuadricPolynomials

section SqDistAndCriticalPoints
variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The algebraic squared Euclidean distance `∑ i, (x i - u i) ^ 2` between `u` and `x`. -/
def sqEuclideanDist (u x : ι → R) : R := ∑ i : ι, (x i - u i) ^ 2

theorem sqEuclideanDist_def (u x : ι → R) :
    sqEuclideanDist u x = ∑ i : ι, (x i - u i) ^ 2 := rfl

@[simp, grind =]
theorem sqEuclideanDist_apply (u x : ι → R) :
    sqEuclideanDist u x = ∑ i : ι, (x i - u i) ^ 2 := rfl

/-- Polarization expansion of `sqEuclideanDist u x` in terms of `dotProduct`. -/
theorem sqEuclideanDist_eq (u x : ι → R) :
    sqEuclideanDist u x = x ⬝ᵥ x - 2 * (u ⬝ᵥ x) + u ⬝ᵥ u := by
  simp only [sqEuclideanDist_def, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic directional expansion of `sqEuclideanDist u (x + t • v)` along `x + t • v`. -/
theorem sqEuclideanDist_add_smul (u x v : ι → R) (t : R) :
    sqEuclideanDist u (x + t • v) =
      sqEuclideanDist u x + 2 * t * ((x - u) ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ v) := by
  simp only [sqEuclideanDist_def, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A point `x : ι → R` is a *critical point* of the squared distance function from `u` relative
to a tangent set `T : Set (ι → R)` if `(x - u) ⬝ᵥ v = 0` for every `v ∈ T`. -/
def IsCriticalConePoint (T : Set (ι → R)) (u x : ι → R) : Prop :=
  ∀ v ∈ T, (x - u) ⬝ᵥ v = 0

@[simp, grind =]
theorem isCriticalConePoint_iff {T : Set (ι → R)} {u x : ι → R} :
    IsCriticalConePoint T u x ↔ ∀ v ∈ T, (x - u) ⬝ᵥ v = 0 := Iff.rfl

/-- Radial identity at a cone critical point: if `x ∈ T` and `IsCriticalConePoint T u x`, then
`x ⬝ᵥ x = u ⬝ᵥ x`. -/
theorem dotProduct_self_eq_of_isCriticalConePoint {T : Set (ι → R)} {u x : ι → R}
    (hxT : x ∈ T) (hcrit : IsCriticalConePoint T u x) : x ⬝ᵥ x = u ⬝ᵥ x := by
  have h0 := hcrit x hxT
  rwa [sub_dotProduct, sub_eq_zero] at h0

/-- Obstruction on the isotropic quadric: `x ∈ T`, `x ⬝ᵥ x = 0`, `u ⬝ᵥ x ≠ 0` implies
`¬ IsCriticalConePoint T u x`. -/
theorem not_isCriticalConePoint_of_isotropic {T : Set (ι → R)} {u x : ι → R}
    (hxT : x ∈ T) (hiso : x ⬝ᵥ x = 0) (hux : u ⬝ᵥ x ≠ 0) :
    ¬ IsCriticalConePoint T u x := fun hcrit ↦
  hux ((dotProduct_self_eq_of_isCriticalConePoint hxT hcrit).symm.trans hiso)

/-- **Projective uniqueness outside the isotropic quadric**: over an integral domain `R`, if
`x ⬝ᵥ x ≠ 0`, `x ∈ T`, `c • x ∈ T'`, `IsCriticalConePoint T u x`, and
`IsCriticalConePoint T' u (c • x)`, then `c = 0 ∨ c = 1`. -/
theorem eq_zero_or_one_of_isCriticalConePoint_smul [IsDomain R]
    {T T' : Set (ι → R)} {u x : ι → R} {c : R}
    (hnoniso : x ⬝ᵥ x ≠ 0) (hxT : x ∈ T) (hcxT' : c • x ∈ T')
    (hcrit : IsCriticalConePoint T u x) (hcrit' : IsCriticalConePoint T' u (c • x)) :
    c = 0 ∨ c = 1 := by
  have h1 := dotProduct_self_eq_of_isCriticalConePoint hxT hcrit
  have h2 := dotProduct_self_eq_of_isCriticalConePoint hcxT' hcrit'
  rw [smul_dotProduct, dotProduct_smul, dotProduct_smul, ← h1] at h2
  have hfac : c * (c - 1) * (x ⬝ᵥ x) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp hfac with h0 | h0
  · rcases mul_eq_zero.mp h0 with rfl | hc1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp hc1)
  · exact (hnoniso h0).elim

end SqDistAndCriticalPoints

end AlgebraicGeometry

/-! ### Part 2: Projective isotropic quadric, cotangent incidence, and conormal locus -/

namespace Projectivization

section IsotropicQuadric

/-- The projective isotropic quadric hypersurface
`Q = {[x] ∈ ℙ K (ι → K) | ∑ i, x i ^ 2 = 0}`. -/
noncomputable def isotropicQuadric (K : Type*) [Field K] (ι : Type*) [Fintype ι] :
    Set (ℙ K (ι → K)) :=
  zeroLocus (fun _ : Unit ↦ AlgebraicGeometry.isotropicQuadricPoly K ι)

theorem isotropicQuadric_def (K : Type*) [Field K] (ι : Type*) [Fintype ι] :
    isotropicQuadric K ι =
      zeroLocus (fun _ : Unit ↦ AlgebraicGeometry.isotropicQuadricPoly K ι) := rfl
variable {K ι : Type*} [Field K] [Fintype ι]
@[simp, grind =]
theorem mk_mem_isotropicQuadric_iff {x : ι → K} (hx : x ≠ 0) :
    mk K x hx ∈ isotropicQuadric K ι ↔ x ⬝ᵥ x = 0 := by
  rw [isotropicQuadric_def, mk_mem_zeroLocus_iff (d := fun _ : Unit ↦ 2)
    (fun _ ↦ AlgebraicGeometry.isHomogeneous_isotropicQuadricPoly)]
  simp

/-- Representative evaluation criterion for `Projectivization.isotropicQuadric`. -/
theorem mem_isotropicQuadric_iff_eval_rep {p : ℙ K (ι → K)} :
    p ∈ isotropicQuadric K ι ↔ p.rep ⬝ᵥ p.rep = 0 := by
  conv_lhs => rw [← p.mk_rep]
  exact mk_mem_isotropicQuadric_iff p.rep_ne_zero

end IsotropicQuadric

section CotangentAndConormal

/-- The projective cotangent incidence hypersurface
`{(p, q) ∈ ℙ K (ι → K) × ℙ K (ι → K) | p.rep ⬝ᵥ q.rep = 0}`. -/
def cotangentIncidence (K : Type*) [Field K] (ι : Type*) [Fintype ι] :
    Set (ℙ K (ι → K) × ℙ K (ι → K)) :=
  {p | p.1.rep ⬝ᵥ p.2.rep = 0}

theorem cotangentIncidence_def (K : Type*) [Field K] (ι : Type*) [Fintype ι] :
    cotangentIncidence K ι = {p | p.1.rep ⬝ᵥ p.2.rep = 0} := rfl
variable {K ι α : Type*} [Field K] [Fintype ι]
@[grind =]
theorem mem_cotangentIncidence_iff {p : ℙ K (ι → K) × ℙ K (ι → K)} :
    p ∈ cotangentIncidence K ι ↔ p.1.rep ⬝ᵥ p.2.rep = 0 := Iff.rfl

@[simp, grind =]
theorem mk_mem_cotangentIncidence_iff {x y : ι → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (mk K x hx, mk K y hy) ∈ cotangentIncidence K ι ↔ x ⬝ᵥ y = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x hx
  obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep K y hy
  rw [mem_cotangentIncidence_iff, ← ha, ← hb, Units.smul_def, Units.smul_def,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_eq_zero, mul_eq_zero, or_iff_right a.ne_zero, or_iff_right b.ne_zero]

/-- `Projectivization.cotangentIncidence` is symmetric under swapping the two projective factors. -/
theorem cotangentIncidence_symm {p q : ℙ K (ι → K)} :
    (p, q) ∈ cotangentIncidence K ι ↔ (q, p) ∈ cotangentIncidence K ι := by
  simp only [mem_cotangentIncidence_iff, dotProduct_comm]

/-- Canonical equivalence identifying the diagonal slice of `cotangentIncidence K ι` with
`isotropicQuadric K ι`. -/
def diagCotangentEquivIsotropicQuadric :
    {p : ℙ K (ι → K) × ℙ K (ι → K) // p.1 = p.2 ∧ p ∈ cotangentIncidence K ι} ≃
      isotropicQuadric K ι where
  toFun p := ⟨p.1.1, mem_isotropicQuadric_iff_eval_rep.mpr <| by
    have hmem : p.1.1.rep ⬝ᵥ p.1.2.rep = 0 := p.2.2
    rwa [← p.2.1] at hmem⟩
  invFun p := ⟨(p.1, p.1), rfl, mem_isotropicQuadric_iff_eval_rep.mp p.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.1)
  right_inv _ := rfl

@[simp, grind =]
theorem diagCotangentEquivIsotropicQuadric_apply
    (p : {q : ℙ K (ι → K) × ℙ K (ι → K) //
      q.1 = q.2 ∧ q ∈ cotangentIncidence K ι}) :
    (diagCotangentEquivIsotropicQuadric p : ℙ K (ι → K)) = p.1.1 := rfl

@[simp, grind =]
theorem diagCotangentEquivIsotropicQuadric_symm_apply (p : isotropicQuadric K ι) :
    (diagCotangentEquivIsotropicQuadric.symm p : ℙ K (ι → K) × ℙ K (ι → K)) =
      (p.1, p.1) := rfl

/-- For a homogeneous family `f : α → MvPolynomial ι K`, `zariskiTangentSubspace f x` is
invariant under nonzero scalar rescaling of `x`. -/
theorem zariskiTangentSubspace_smul {f : α → MvPolynomial ι K} {d : α → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) {c : K} (hc : c ≠ 0) (x : ι → K) :
    zariskiTangentSubspace f (c • x) = zariskiTangentSubspace f x := by
  ext v
  simp only [mem_zariskiTangentSubspace_iff, funext_iff, Pi.zero_apply, Matrix.mulVec, dotProduct,
    TauCeti.jacobiMatrixAt_smul_apply hf, mul_assoc, ← Finset.mul_sum, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hc)]

/-- The projective Jacobian conormal locus of `f : α → MvPolynomial ι K`: pairs `(p, q)` with
`p ∈ zeroLocus f`, `(p, q) ∈ cotangentIncidence K ι`, and `q.rep` orthogonal to
`zariskiTangentSubspace f p.rep`. -/
def conormalLocus (f : α → MvPolynomial ι K) : Set (ℙ K (ι → K) × ℙ K (ι → K)) :=
  {p | p.1 ∈ zeroLocus f ∧ p ∈ cotangentIncidence K ι ∧
    ∀ v ∈ zariskiTangentSubspace f p.1.rep, v ⬝ᵥ p.2.rep = 0}

theorem conormalLocus_def (f : α → MvPolynomial ι K) :
    conormalLocus f =
      {p | p.1 ∈ zeroLocus f ∧ p ∈ cotangentIncidence K ι ∧
        ∀ v ∈ zariskiTangentSubspace f p.1.rep, v ⬝ᵥ p.2.rep = 0} := rfl

@[grind =]
theorem mem_conormalLocus_iff {f : α → MvPolynomial ι K}
    {p : ℙ K (ι → K) × ℙ K (ι → K)} :
    p ∈ conormalLocus f ↔
      p.1 ∈ zeroLocus f ∧ p ∈ cotangentIncidence K ι ∧
        ∀ v ∈ zariskiTangentSubspace f p.1.rep, v ⬝ᵥ p.2.rep = 0 := Iff.rfl

/-- Homogeneous-coordinate criterion for `Projectivization.conormalLocus` for homogeneous `f`. -/
theorem mk_mem_conormalLocus_iff {f : α → MvPolynomial ι K} {d : α → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) {x y : ι → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (mk K x hx, mk K y hy) ∈ conormalLocus f ↔
      (∀ i, eval x (f i) = 0) ∧ x ⬝ᵥ y = 0 ∧
        ∀ v ∈ zariskiTangentSubspace f x, v ⬝ᵥ y = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x hx
  obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep K y hy
  rw [mem_conormalLocus_iff, mk_mem_zeroLocus_iff hf, mk_mem_cotangentIncidence_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← ha, ← hb, Units.smul_def, Units.smul_def, zariskiTangentSubspace_smul hf a.ne_zero]
  refine forall₂_congr fun v _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right b.ne_zero]

/-- The projective quadric-tangency / singularity locus of `f`: points
`p ∈ zeroLocus f ∩ isotropicQuadric K ι` whose representative kills
`zariskiTangentSubspace f p.rep`. -/
def quadricSingularityLocus (f : α → MvPolynomial ι K) : Set (ℙ K (ι → K)) :=
  {p | p ∈ zeroLocus f ∧ p ∈ isotropicQuadric K ι ∧
    ∀ v ∈ zariskiTangentSubspace f p.rep, v ⬝ᵥ p.rep = 0}

theorem quadricSingularityLocus_def (f : α → MvPolynomial ι K) :
    quadricSingularityLocus f =
      {p | p ∈ zeroLocus f ∧ p ∈ isotropicQuadric K ι ∧
        ∀ v ∈ zariskiTangentSubspace f p.rep, v ⬝ᵥ p.rep = 0} := rfl

@[simp, grind =]
theorem mem_quadricSingularityLocus_iff {f : α → MvPolynomial ι K} {p : ℙ K (ι → K)} :
    p ∈ quadricSingularityLocus f ↔
      p ∈ zeroLocus f ∧ p ∈ isotropicQuadric K ι ∧
        ∀ v ∈ zariskiTangentSubspace f p.rep, v ⬝ᵥ p.rep = 0 := Iff.rfl

/-- Homogeneous-coordinate criterion for `Projectivization.quadricSingularityLocus`. -/
theorem mk_mem_quadricSingularityLocus_iff {f : α → MvPolynomial ι K} {d : α → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) {x : ι → K} (hx : x ≠ 0) :
    mk K x hx ∈ quadricSingularityLocus f ↔
      (∀ i, eval x (f i) = 0) ∧ x ⬝ᵥ x = 0 ∧
        ∀ v ∈ zariskiTangentSubspace f x, v ⬝ᵥ x = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x hx
  rw [mem_quadricSingularityLocus_iff, mk_mem_zeroLocus_iff hf, mk_mem_isotropicQuadric_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← ha, Units.smul_def, zariskiTangentSubspace_smul hf a.ne_zero]
  refine forall₂_congr fun v _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right a.ne_zero]

@[simp, grind =]
theorem diag_mem_conormalLocus_iff {f : α → MvPolynomial ι K} {p : ℙ K (ι → K)} :
    (p, p) ∈ conormalLocus f ↔ p ∈ quadricSingularityLocus f := by
  simp only [mem_conormalLocus_iff, mem_quadricSingularityLocus_iff, mem_cotangentIncidence_iff,
    mem_isotropicQuadric_iff_eval_rep]

/-- Canonical equivalence identifying the diagonal slice of `conormalLocus f` with
`quadricSingularityLocus f`. -/
def diagConormalEquivQuadricSingularity (f : α → MvPolynomial ι K) :
    {p : ℙ K (ι → K) × ℙ K (ι → K) // p.1 = p.2 ∧ p ∈ conormalLocus f} ≃
      quadricSingularityLocus f where
  toFun p := ⟨p.1.1, diag_mem_conormalLocus_iff.mp <| by
    have hpair : (p.1.1, p.1.1) = p.1 := Prod.ext rfl p.2.1
    rw [hpair]; exact p.2.2⟩
  invFun p := ⟨(p.1, p.1), rfl, diag_mem_conormalLocus_iff.mpr p.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.1)
  right_inv _ := rfl

@[simp, grind =]
theorem diagConormalEquivQuadricSingularity_apply (f : α → MvPolynomial ι K)
    (p : {q : ℙ K (ι → K) × ℙ K (ι → K) // q.1 = q.2 ∧ q ∈ conormalLocus f}) :
    (diagConormalEquivQuadricSingularity f p : ℙ K (ι → K)) = p.1.1 := rfl

@[simp, grind =]
theorem diagConormalEquivQuadricSingularity_symm_apply (f : α → MvPolynomial ι K)
    (p : quadricSingularityLocus f) :
    ((diagConormalEquivQuadricSingularity f).symm p : ℙ K (ι → K) × ℙ K (ι → K)) =
      (p.1, p.1) := rfl

private theorem zariskiTangentSubspace_isotropicQuadricPoly (h2 : (2 : K) ≠ 0) (x : ι → K) :
    zariskiTangentSubspace (fun _ : Unit ↦ AlgebraicGeometry.isotropicQuadricPoly K ι) x =
      Submodule.euclideanDual (K ∙ x) := by
  ext v
  rw [mem_zariskiTangentSubspace_iff, Submodule.mem_euclideanDual_span, Set.forall_mem_singleton,
    funext_iff]
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply,
    AlgebraicGeometry.pderiv_isotropicQuadricPoly, map_mul, map_ofNat, eval_X, mul_assoc,
    ← Finset.mul_sum, mul_eq_zero, or_iff_right h2, Unique.forall_iff]

/-- **Self-duality of the isotropic quadric**: over a field with `(2 : K) ≠ 0`, the conormal locus
of `isotropicQuadricPoly K ι` is the diagonal over `isotropicQuadric K ι`. -/
theorem mem_conormalLocus_isotropicQuadric_iff (h2 : (2 : K) ≠ 0) {p q : ℙ K (ι → K)} :
    (p, q) ∈ conormalLocus (fun _ : Unit ↦ AlgebraicGeometry.isotropicQuadricPoly K ι) ↔
      p ∈ isotropicQuadric K ι ∧ q = p := by
  constructor
  · rintro ⟨hp, -, horth⟩
    have hq_mem : q.rep ∈ Submodule.euclideanDual (Submodule.euclideanDual (K ∙ p.rep)) := by
      rw [Submodule.mem_euclideanDual]
      intro v hv
      rw [← zariskiTangentSubspace_isotropicQuadricPoly h2 p.rep] at hv
      exact horth v hv
    rw [Submodule.euclideanDual_euclideanDual] at hq_mem
    exact ⟨hp, by rw [← q.mk_rep, ← p.mk_rep, mk_eq_mk_iff_mem_span]; exact hq_mem⟩
  · rintro ⟨hp, rfl⟩
    refine ⟨hp, mem_isotropicQuadric_iff_eval_rep.mp hp, fun v hv ↦ ?_⟩
    rw [zariskiTangentSubspace_isotropicQuadricPoly h2 q.rep, Submodule.mem_euclideanDual] at hv
    have hdot := hv q.rep (Submodule.mem_span_singleton_self q.rep)
    rw [dotProduct_comm]
    exact hdot

end CotangentAndConormal

end Projectivization

/-! ### Part 3: Collinearity minors, projective collinearity loci, LCI chart reduction, and
linear projection -/

namespace AlgebraicGeometry

section CollinearityMinors
variable {R ι : Type*} [CommRing R]

/-- The `2 × 2` Plücker minor `x i * y j - x j * y i` of two vectors `x, y : ι → R`. -/
def twoByTwoMinor (x y : ι → R) (i j : ι) : R := x i * y j - x j * y i

theorem twoByTwoMinor_def (x y : ι → R) (i j : ι) :
    twoByTwoMinor x y i j = x i * y j - x j * y i := rfl

@[grind =]
theorem twoByTwoMinor_apply (x y : ι → R) (i j : ι) :
    twoByTwoMinor x y i j = x i * y j - x j * y i := rfl

/-- Antisymmetry of `AlgebraicGeometry.twoByTwoMinor` in its coordinate indices. -/
theorem twoByTwoMinor_swap_idx (x y : ι → R) (i j : ι) :
    twoByTwoMinor x y j i = -twoByTwoMinor x y i j := by simp only [twoByTwoMinor_def]; ring

/-- Antisymmetry of `AlgebraicGeometry.twoByTwoMinor` in its vector arguments. -/
theorem twoByTwoMinor_swap_vec (x y : ι → R) (i j : ι) :
    twoByTwoMinor y x i j = -twoByTwoMinor x y i j := by simp only [twoByTwoMinor_def]; ring

@[simp]
theorem twoByTwoMinor_self_idx (x y : ι → R) (i : ι) : twoByTwoMinor x y i i = 0 := by
  simp [twoByTwoMinor_def]

@[simp]
theorem twoByTwoMinor_smul_left (c : R) (x y : ι → R) (i j : ι) :
    twoByTwoMinor (c • x) y i j = c * twoByTwoMinor x y i j := by
  simp only [twoByTwoMinor_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem twoByTwoMinor_smul_right (c : R) (x y : ι → R) (i j : ι) :
    twoByTwoMinor x (c • y) i j = c * twoByTwoMinor x y i j := by
  simp only [twoByTwoMinor_def, Pi.smul_apply, smul_eq_mul]; ring

/-- The `3 × 3` collinearity minor `det [x_i, x_j, x_k; y_i, y_j, y_k; u_i, u_j, u_k]`. -/
def threeByThreeCollinearityMinor (x y u : ι → R) (i j k : ι) : R :=
  x i * (y j * u k - y k * u j) - x j * (y i * u k - y k * u i) + x k * (y i * u j - y j * u i)

theorem threeByThreeCollinearityMinor_def (x y u : ι → R) (i j k : ι) :
    threeByThreeCollinearityMinor x y u i j k =
      x i * (y j * u k - y k * u j) - x j * (y i * u k - y k * u i) +
        x k * (y i * u j - y j * u i) := rfl

@[grind =]
theorem threeByThreeCollinearityMinor_apply (x y u : ι → R) (i j k : ι) :
    threeByThreeCollinearityMinor x y u i j k =
      x i * (y j * u k - y k * u j) - x j * (y i * u k - y k * u i) +
        x k * (y i * u j - y j * u i) := rfl

/-- `threeByThreeCollinearityMinor x y u i j k` equals the `3 × 3` determinant of the submatrix
with rows `x, y, u` and columns `i, j, k`. -/
theorem threeByThreeCollinearityMinor_eq_det (x y u : ι → R) (i j k : ι) :
    threeByThreeCollinearityMinor x y u i j k =
      Matrix.det (Matrix.of fun r c : Fin 3 ↦ (![x, y, u] r) (![i, j, k] c)) := by
  rw [Matrix.det_fin_three, threeByThreeCollinearityMinor_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

@[simp]
theorem threeByThreeCollinearityMinor_smul_left (c : R) (x y u : ι → R) (i j k : ι) :
    threeByThreeCollinearityMinor (c • x) y u i j k =
      c * threeByThreeCollinearityMinor x y u i j k := by
  simp only [threeByThreeCollinearityMinor_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem threeByThreeCollinearityMinor_smul_mid (c : R) (x y u : ι → R) (i j k : ι) :
    threeByThreeCollinearityMinor x (c • y) u i j k =
      c * threeByThreeCollinearityMinor x y u i j k := by
  simp only [threeByThreeCollinearityMinor_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem threeByThreeCollinearityMinor_smul_right (c : R) (x y u : ι → R) (i j k : ι) :
    threeByThreeCollinearityMinor x y (c • u) i j k =
      c * threeByThreeCollinearityMinor x y u i j k := by
  simp only [threeByThreeCollinearityMinor_def, Pi.smul_apply, smul_eq_mul]; ring

/-- **Cramer's rule minor identity**:
`twoByTwoMinor x y i j * u k = twoByTwoMinor u y i j * x k + twoByTwoMinor x u i j * y k +
threeByThreeCollinearityMinor x y u i j k`. -/
theorem twoByTwoMinor_mul_eq_add_threeByThreeCollinearityMinor (x y u : ι → R) (i j k : ι) :
    twoByTwoMinor x y i j * u k =
      twoByTwoMinor u y i j * x k + twoByTwoMinor x u i j * y k +
        threeByThreeCollinearityMinor x y u i j k := by
  simp only [twoByTwoMinor_def, threeByThreeCollinearityMinor_def]; ring

/-- Collinearity predicate on triples `(x, y, u)` in `ι → R`: all `3 × 3` minors vanish. -/
def IsCollinearTriple (x y u : ι → R) : Prop :=
  ∀ i j k : ι, threeByThreeCollinearityMinor x y u i j k = 0

@[simp, grind =]
theorem isCollinearTriple_iff {x y u : ι → R} :
    IsCollinearTriple x y u ↔ ∀ i j k : ι, threeByThreeCollinearityMinor x y u i j k = 0 :=
  Iff.rfl

/-- Any linear combination `a • x + b • y` forms a collinear triple with `x` and `y`. -/
theorem isCollinearTriple_of_linear_combination (x y : ι → R) (a b : R) :
    IsCollinearTriple x y (a • x + b • y) := fun i j k ↦ by
  simp only [threeByThreeCollinearityMinor_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Repeating the left vector gives a collinear triple `(x, x, u)` for every `u`. -/
theorem isCollinearTriple_self_left (x u : ι → R) : IsCollinearTriple x x u := fun i j k ↦ by
  simp only [threeByThreeCollinearityMinor_def]; ring

/-- Scaling the third vector preserves `IsCollinearTriple`. -/
theorem isCollinearTriple_smul_right {x y u : ι → R} (h : IsCollinearTriple x y u) (c : R) :
    IsCollinearTriple x y (c • u) := fun i j k ↦ by
  rw [threeByThreeCollinearityMinor_smul_right, h i j k, mul_zero]

/-- Scaling the first vector preserves `IsCollinearTriple`. -/
theorem isCollinearTriple_smul_left {x y u : ι → R} (h : IsCollinearTriple x y u) (c : R) :
    IsCollinearTriple (c • x) y u := fun i j k ↦ by
  rw [threeByThreeCollinearityMinor_smul_left, h i j k, mul_zero]

/-- Scaling the second vector preserves `IsCollinearTriple`. -/
theorem isCollinearTriple_smul_mid {x y u : ι → R} (h : IsCollinearTriple x y u) (c : R) :
    IsCollinearTriple x (c • y) u := fun i j k ↦ by
  rw [threeByThreeCollinearityMinor_smul_mid, h i j k, mul_zero]

end CollinearityMinors

section CollinearityField
variable {K ι : Type*} [Field K]

/-- Over a field `K`, if `twoByTwoMinor x y i j ≠ 0`, then `IsCollinearTriple x y u` holds iff
`u` is a `K`-linear combination of `x` and `y`. -/
theorem isCollinearTriple_iff_exists_smul_add_of_twoByTwoMinor_ne_zero {x y u : ι → K}
    {i j : ι} (hij : twoByTwoMinor x y i j ≠ 0) :
    IsCollinearTriple x y u ↔ ∃ a b : K, a • x + b • y = u := by
  refine ⟨fun hcol ↦ ⟨twoByTwoMinor u y i j / twoByTwoMinor x y i j,
      twoByTwoMinor x u i j / twoByTwoMinor x y i j, funext fun k ↦ ?_⟩,
    fun ⟨a, b, h⟩ ↦ h ▸ isCollinearTriple_of_linear_combination x y a b⟩
  have hc := twoByTwoMinor_mul_eq_add_threeByThreeCollinearityMinor x y u i j k
  rw [hcol i j k, add_zero] at hc
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hij]; linear_combination -hc

end CollinearityField

section LCIChartReduction
variable {R : Type*} [CommRing R]
private theorem threeByThreeCollinearityMinor_single_mem {n : ℕ} {z0 : Fin n} (x y : Fin n → R)
    {I : Ideal R} (htwo : ∀ p q : Fin n, p ≠ z0 → q ≠ z0 → twoByTwoMinor x y p q ∈ I)
    (a b c : Fin n) :
    threeByThreeCollinearityMinor x y (Pi.single z0 (1 : R)) a b c ∈ I := by
  have hsingle (m : Fin n) : (Pi.single z0 (1 : R) : Fin n → R) m = if m = z0 then 1 else 0 := by
    by_cases hm : m = z0
    · subst hm; simp
    · simp [hm]
  rw [threeByThreeCollinearityMinor_def, hsingle a, hsingle b, hsingle c]
  by_cases ha : a = z0 <;> by_cases hb : b = z0 <;> by_cases hc : c = z0 <;>
    simp only [ha, hb, hc, ↓reduceIte]
  · convert I.zero_mem using 1; ring
  · convert I.zero_mem using 1; ring
  · convert I.zero_mem using 1; ring
  · convert htwo b c hb hc using 1; rw [twoByTwoMinor_def]; ring
  · convert I.zero_mem using 1; ring
  · convert I.neg_mem (htwo a c ha hc) using 1; rw [twoByTwoMinor_def]; ring
  · convert htwo a b ha hb using 1; rw [twoByTwoMinor_def]; ring
  · convert I.zero_mem using 1; ring

/-- On the chart `x k = 1` (`k.1 ≠ 0`) with base vector `u = e₀` in `Fin n → R` (`0 < n`), the
ideal generated by all `3 × 3` collinearity minors of `(x, y, e₀)` equals the ideal generated by
the `n - 2` chart equations `y j - x j * y k` (`j.1 ≠ 0`, `j ≠ k`). -/
theorem span_threeByThreeCollinearityMinor_eq_span_chart_generators {n : ℕ} (hn : 0 < n)
    (x y : Fin n → R) {k : Fin n} (hk0 : k.1 ≠ 0) (hxk : x k = 1) :
    Ideal.span {r : R | ∃ a b c : Fin n,
        threeByThreeCollinearityMinor x y (Pi.single (⟨0, hn⟩ : Fin n) (1 : R)) a b c = r} =
      Ideal.span {r : R | ∃ j : Fin n, j.1 ≠ 0 ∧ j ≠ k ∧ y j - x j * y k = r} := by
  let z0 : Fin n := ⟨0, hn⟩
  have hk_ne : k ≠ z0 := fun h ↦ hk0 (congrArg Fin.val h)
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨a, b, c, rfl⟩
    set I := Ideal.span {r : R | ∃ j : Fin n, j.1 ≠ 0 ∧ j ≠ k ∧ y j - x j * y k = r}
    have hmem_I (j : Fin n) (hj0 : j ≠ z0) : y j - x j * y k ∈ I := by
      by_cases hjk : j = k
      · subst hjk; rw [hxk, one_mul, sub_self]; exact I.zero_mem
      · exact Ideal.subset_span ⟨j, fun hval ↦ hj0 (Fin.ext hval), hjk, rfl⟩
    refine threeByThreeCollinearityMinor_single_mem x y (fun p q hp hq ↦ ?_) a b c
    have hid : twoByTwoMinor x y p q = x p * (y q - x q * y k) - x q * (y p - x p * y k) := by
      rw [twoByTwoMinor_def]; ring
    rw [hid]
    exact I.sub_mem (I.mul_mem_left (x p) (hmem_I q hq)) (I.mul_mem_left (x q) (hmem_I p hp))
  · rw [Ideal.span_le]
    rintro _ ⟨j, hj0, -, rfl⟩
    have hj_ne : j ≠ z0 := fun h ↦ hj0 (congrArg Fin.val h)
    refine Ideal.subset_span ⟨z0, k, j, ?_⟩
    rw [threeByThreeCollinearityMinor_def, Pi.single_eq_same, Pi.single_eq_of_ne hk_ne,
      Pi.single_eq_of_ne hj_ne, hxk]
    ring

/-- For `2 ≤ n` and `k : Fin n` with `k.1 ≠ 0`, `{j : Fin n | j.1 ≠ 0 ∧ j ≠ k}` has
cardinality `n - 2`. -/
theorem card_chartCollinearityIndices {n : ℕ} (hn : 2 ≤ n) {k : Fin n} (hk0 : k.1 ≠ 0) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 ≠ 0 ∧ j ≠ k).card = n - 2 := by
  let z0 : Fin n := ⟨0, by omega⟩
  have hkz : k ≠ z0 := fun h ↦ hk0 (congrArg Fin.val h)
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 ≠ 0 ∧ j ≠ k) =
      (Finset.univ.erase z0).erase k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
      z0]
    tauto
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkz, Finset.mem_univ k⟩),
    Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
  omega

end LCIChartReduction

end AlgebraicGeometry

namespace Projectivization

section CollinearityLocus

/-- The projective collinearity locus `{((p, q), u) | IsCollinearTriple p.rep q.rep u}`. -/
def collinearityLocus (K : Type*) [Field K] (ι : Type*) :
    Set ((ℙ K (ι → K) × ℙ K (ι → K)) × (ι → K)) :=
  {z | AlgebraicGeometry.IsCollinearTriple z.1.1.rep z.1.2.rep z.2}

theorem collinearityLocus_def (K : Type*) [Field K] (ι : Type*) :
    collinearityLocus K ι =
      {z | AlgebraicGeometry.IsCollinearTriple z.1.1.rep z.1.2.rep z.2} := rfl
variable {K ι : Type*} [Field K]

/-- Two projective points `[x]` and `[y]` in `ℙ K (ι → K)` are distinct if and only if some
`2 × 2` Plücker minor `twoByTwoMinor x y i j` is nonzero. -/
theorem exists_twoByTwoMinor_ne_zero_iff_mk_ne {x y : ι → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∃ i j : ι, AlgebraicGeometry.twoByTwoMinor x y i j ≠ 0) ↔ mk K x hx ≠ mk K y hy := by
  constructor
  · rintro ⟨i, j, hij⟩ heq
    obtain ⟨c, rfl⟩ := (mk_eq_mk_iff' K x y hx hy).mp heq
    apply hij; rw [AlgebraicGeometry.twoByTwoMinor_smul_left, AlgebraicGeometry.twoByTwoMinor_def]
    ring
  · intro hne
    by_contra hzero; push Not at hzero
    obtain ⟨i, hyi⟩ := Function.ne_iff.mp hy
    apply hne; rw [mk_eq_mk_iff']
    refine ⟨x i * (y i)⁻¹, funext fun j ↦ ?_⟩
    have hij := hzero i j
    rw [AlgebraicGeometry.twoByTwoMinor_def, sub_eq_zero] at hij
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_comm (y i)⁻¹ (y j), ← mul_assoc, hij, mul_assoc, mul_inv_cancel₀ hyi,
      mul_one]

@[grind =]
theorem mem_collinearityLocus_iff {z : (ℙ K (ι → K) × ℙ K (ι → K)) × (ι → K)} :
    z ∈ collinearityLocus K ι ↔
      AlgebraicGeometry.IsCollinearTriple z.1.1.rep z.1.2.rep z.2 := Iff.rfl

/-- The fiber `Z_u` of `Projectivization.collinearityLocus` over a fixed vector `u : ι → K`. -/
def collinearityFiber (u : ι → K) : Set (ℙ K (ι → K) × ℙ K (ι → K)) :=
  {p | (p, u) ∈ collinearityLocus K ι}

theorem collinearityFiber_def (u : ι → K) :
    collinearityFiber u = {p | (p, u) ∈ collinearityLocus K ι} := rfl

@[grind =]
theorem mem_collinearityFiber_iff {u : ι → K} {p : ℙ K (ι → K) × ℙ K (ι → K)} :
    p ∈ collinearityFiber u ↔ (p, u) ∈ collinearityLocus K ι := Iff.rfl

@[simp, grind =]
theorem mk_mem_collinearityLocus_iff {x y : ι → K} (hx : x ≠ 0) (hy : y ≠ 0) (u : ι → K) :
    ((mk K x hx, mk K y hy), u) ∈ collinearityLocus K ι ↔
      AlgebraicGeometry.IsCollinearTriple x y u := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x hx
  obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep K y hy
  rw [mem_collinearityLocus_iff, ← ha, ← hb, Units.smul_def, Units.smul_def]
  refine ⟨fun h i j k ↦ ?_, fun h ↦
    AlgebraicGeometry.isCollinearTriple_smul_mid
      (AlgebraicGeometry.isCollinearTriple_smul_left h a) b⟩
  have h0 := h i j k
  rw [AlgebraicGeometry.threeByThreeCollinearityMinor_smul_left,
    AlgebraicGeometry.threeByThreeCollinearityMinor_smul_mid, mul_eq_zero, mul_eq_zero] at h0
  exact (h0.resolve_left a.ne_zero).resolve_left b.ne_zero

@[simp, grind =]
theorem mk_mem_collinearityFiber_iff {x y : ι → K} (hx : x ≠ 0) (hy : y ≠ 0) (u : ι → K) :
    (mk K x hx, mk K y hy) ∈ collinearityFiber u ↔ AlgebraicGeometry.IsCollinearTriple x y u :=
  mk_mem_collinearityLocus_iff hx hy u

@[simp]
theorem diag_mem_collinearityFiber (p : ℙ K (ι → K)) (u : ι → K) :
    (p, p) ∈ collinearityFiber u :=
  AlgebraicGeometry.isCollinearTriple_self_left p.rep u

/-- Off-diagonal submodule characterization of `Projectivization.collinearityLocus`: when
`p.1 ≠ p.2`, `(p, u) ∈ collinearityLocus K ι` iff `u ∈ p.1.submodule ⊔ p.2.submodule`. -/
theorem mem_collinearityLocus_iff_mem_sup {p : ℙ K (ι → K) × ℙ K (ι → K)}
    (hp : p.1 ≠ p.2) (u : ι → K) :
    (p, u) ∈ collinearityLocus K ι ↔ u ∈ p.1.submodule ⊔ p.2.submodule := by
  have hp' : mk K p.1.rep p.1.rep_ne_zero ≠ mk K p.2.rep p.2.rep_ne_zero := by
    simpa only [mk_rep] using hp
  obtain ⟨i, j, hij⟩ :=
    (exists_twoByTwoMinor_ne_zero_iff_mk_ne p.1.rep_ne_zero p.2.rep_ne_zero).mpr hp'
  rw [mem_collinearityLocus_iff,
    AlgebraicGeometry.isCollinearTriple_iff_exists_smul_add_of_twoByTwoMinor_ne_zero hij,
    p.1.submodule_eq, p.2.submodule_eq, Submodule.mem_sup]
  simp only [Submodule.mem_span_singleton, exists_exists_eq_and]

/-- Off-diagonal projective-join characterization of `Projectivization.collinearityLocus`: when
`p.1 ≠ p.2` and `u ≠ 0`, `(p, u) ∈ collinearityLocus K ι` iff `[u] ∈ joinLine p.1 p.2`. -/
theorem mem_collinearityLocus_iff_mk_mem_joinLine {p : ℙ K (ι → K) × ℙ K (ι → K)}
    (hp : p.1 ≠ p.2) {u : ι → K} (hu : u ≠ 0) :
    (p, u) ∈ collinearityLocus K ι ↔ mk K u hu ∈ joinLine p.1 p.2 := by
  rw [mem_collinearityLocus_iff_mem_sup hp u, mk_mem_joinLine_iff hu]

end CollinearityLocus

section DropZeroProjection

/-- Coordinate linear map `(Fin (n + 1) → R) →ₗ[R] (Fin n → R)` dropping entry `0`. -/
def dropZeroLinearMap (R : Type*) [Semiring R] (n : ℕ) :
    (Fin (n + 1) → R) →ₗ[R] (Fin n → R) :=
  LinearMap.funLeft R R Fin.succ

theorem dropZeroLinearMap_def (R : Type*) [Semiring R] (n : ℕ) :
    dropZeroLinearMap R n = LinearMap.funLeft R R Fin.succ := rfl

@[simp, grind =]
theorem dropZeroLinearMap_apply {R : Type*} [Semiring R] {n : ℕ}
    (v : Fin (n + 1) → R) (i : Fin n) : dropZeroLinearMap R n v i = v i.succ := rfl

/-- The kernel of `dropZeroLinearMap R n` is the line `R ∙ Pi.single 0 1`. -/
theorem ker_dropZeroLinearMap (R : Type*) [CommSemiring R] (n : ℕ) :
    LinearMap.ker (dropZeroLinearMap R n) = R ∙ (Pi.single (0 : Fin (n + 1)) (1 : R)) := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v 0, funext fun i ↦ Fin.cases (by simp) (fun j ↦ ?_) i⟩
    have hj := congrFun hv j
    simp only [dropZeroLinearMap_apply, Pi.zero_apply] at hj; simp [hj]
  · rintro ⟨c, rfl⟩; funext j; simp

/-- **Linear projection characterization of `Z_{e₀}`**: on `linearProjectionDomain π₀`,
`(p, q) ∈ collinearityFiber (Pi.single 0 1)` iff `π₀(p) = π₀(q)`. -/
theorem mem_collinearityFiber_single_zero_iff_linearProjection_eq {K : Type*} [Field K] {n : ℕ}
    [Nonempty (ℙ K (Fin n → K))] {p q : ℙ K (Fin (n + 1) → K)}
    (hp : p ∈ linearProjectionDomain (dropZeroLinearMap K n))
    (hq : q ∈ linearProjectionDomain (dropZeroLinearMap K n)) :
    (p, q) ∈ collinearityFiber (Pi.single (0 : Fin (n + 1)) (1 : K)) ↔
      linearProjection (dropZeroLinearMap K n) p = linearProjection (dropZeroLinearMap K n) q := by
  by_cases hpq : p = q
  · subst hpq; exact ⟨fun _ ↦ rfl, fun _ ↦ diag_mem_collinearityFiber p _⟩
  · have hker := ker_dropZeroLinearMap K n
    have hne0 : (Pi.single (0 : Fin (n + 1)) (1 : K) : Fin (n + 1) → K) ≠ 0 := by simp
    rw [mem_collinearityFiber_iff, mem_collinearityLocus_iff_mk_mem_joinLine hpq hne0,
      linearProjection_eq_iff_not_disjoint_joinLine hp hq hpq, Set.not_disjoint_iff]
    refine ⟨fun hmem ↦ ⟨mk K (Pi.single 0 1) hne0, hmem, ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff, hker]
      exact Submodule.mem_span_singleton_self _
    · rintro ⟨r, hrjoin, hrker⟩
      have hr_eq : r = mk K (Pi.single 0 1) hne0 := by
        rw [← r.mk_rep, mk_eq_mk_iff_mem_span]
        have hle : r.submodule ≤ LinearMap.ker (dropZeroLinearMap K n) :=
          (Submodule.mem_projectivization_iff_submodule_le _ _).mp hrker
        have hmem := hle (by rw [r.submodule_eq]; exact Submodule.mem_span_singleton_self _)
        rwa [hker] at hmem
      rwa [← hr_eq]

end DropZeroProjection

/-! ### Part 4: Concrete non-vacuity and sharpness witnesses -/

section Witnesses
private theorem vec_ne_zero_of_apply_ne_zero {R ι : Type*} [Zero R] {v : ι → R} {i : ι}
    (hi : v i ≠ 0) : v ≠ 0 := fun h ↦ hi (by simpa using congrFun h i)

/-- Over `ℂ`, `[1 : I]` lies on `isotropicQuadric ℂ (Fin 2)` while `[1 : 0]` does not. -/
theorem exists_mem_and_notMem_isotropicQuadric_complex :
    ∃ (p₁ p₂ : ℙ ℂ (Fin 2 → ℂ)),
      p₁ ∈ isotropicQuadric ℂ (Fin 2) ∧ p₂ ∉ isotropicQuadric ℂ (Fin 2) :=
  ⟨mk ℂ ![1, Complex.I] (vec_ne_zero_of_apply_ne_zero (i := (0 : Fin 2)) one_ne_zero),
    mk ℂ ![1, 0] (vec_ne_zero_of_apply_ne_zero (i := (0 : Fin 2)) one_ne_zero),
    by
      rw [mk_mem_isotropicQuadric_iff]
      simp [dotProduct, Fin.sum_univ_two],
    by
      rw [mk_mem_isotropicQuadric_iff]
      simp [dotProduct, Fin.sum_univ_two]⟩

/-- Over `ℚ`, no point lies on `isotropicQuadric ℚ (Fin 3)` (anisotropy sharpness). -/
theorem notMem_isotropicQuadric_rat (p : ℙ ℚ (Fin 3 → ℚ)) :
    p ∉ isotropicQuadric ℚ (Fin 3) := by
  rw [mem_isotropicQuadric_iff_eval_rep, dotProduct_self_eq_zero]
  exact p.rep_ne_zero

/-- Concrete positive and negative witnesses for `Projectivization.cotangentIncidence` in
`ℙ ℚ (Fin 3 → ℚ)`. -/
theorem exists_mem_and_notMem_cotangentIncidence_rat :
    ∃ (p₁ p₂ : ℙ ℚ (Fin 3 → ℚ) × ℙ ℚ (Fin 3 → ℚ)),
      p₁ ∈ cotangentIncidence ℚ (Fin 3) ∧ p₂ ∉ cotangentIncidence ℚ (Fin 3) :=
  let hv₁ : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 :=
    vec_ne_zero_of_apply_ne_zero (i := (0 : Fin 3)) one_ne_zero
  let hv₂ : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 :=
    vec_ne_zero_of_apply_ne_zero (i := (1 : Fin 3)) one_ne_zero
  ⟨(mk ℚ ![1, 0, 0] hv₁, mk ℚ ![0, 1, 0] hv₂),
    (mk ℚ ![1, 0, 0] hv₁, mk ℚ ![1, 0, 0] hv₁),
    by
      rw [mk_mem_cotangentIncidence_iff]
      simp [dotProduct, Fin.sum_univ_three],
    by
      rw [mk_mem_cotangentIncidence_iff]
      simp [dotProduct, Fin.sum_univ_three]⟩

/-- Concrete positive and negative witnesses for `Projectivization.conormalLocus` in
`ℙ ℚ (Fin 3 → ℚ)` for the coordinate hyperplane `X 2 = 0`. -/
theorem exists_mem_and_notMem_conormalLocus_rat :
    ∃ (f : Unit → MvPolynomial (Fin 3) ℚ)
      (p₁ p₂ : ℙ ℚ (Fin 3 → ℚ) × ℙ ℚ (Fin 3 → ℚ)),
      p₁ ∈ conormalLocus f ∧ p₂ ∉ conormalLocus f := by
  let f : Unit → MvPolynomial (Fin 3) ℚ := fun _ ↦ X 2
  have hf : ∀ u : Unit, (f u).IsHomogeneous 1 := fun _ ↦ isHomogeneous_X ℚ (2 : Fin 3)
  have hx : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 :=
    vec_ne_zero_of_apply_ne_zero (i := (0 : Fin 3)) one_ne_zero
  refine ⟨f,
    (mk ℚ ![1, 0, 0] hx,
      mk ℚ ![0, 0, 1] (vec_ne_zero_of_apply_ne_zero (i := (2 : Fin 3)) one_ne_zero)),
    (mk ℚ ![1, 0, 0] hx,
      mk ℚ ![0, 1, 0] (vec_ne_zero_of_apply_ne_zero (i := (1 : Fin 3)) one_ne_zero)), ?_, ?_⟩
  · rw [mk_mem_conormalLocus_iff hf]
    refine ⟨fun _ ↦ by simp [f],
      by simp [dotProduct, Fin.sum_univ_three], fun v hv ↦ ?_⟩
    have hv2 : v 2 = 0 := by
      have h0 := congrFun (mem_zariskiTangentSubspace_iff.mp hv) ()
      simpa [f, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pderiv_X] using h0
    simp [dotProduct, Fin.sum_univ_three, hv2]
  · rw [mk_mem_conormalLocus_iff hf]
    rintro ⟨-, -, horth⟩
    have h0 := horth ![0, 1, 0] <| by
      rw [mem_zariskiTangentSubspace_iff]
      ext u; simp [f, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pderiv_X]
    simp [dotProduct, Fin.sum_univ_three] at h0

/-- Concrete positive and negative witnesses for `Projectivization.quadricSingularityLocus` in
`ℙ ℂ (Fin 3 → ℂ)` for `isotropicQuadricPoly ℂ (Fin 3)`. -/
theorem exists_mem_and_notMem_quadricSingularityLocus_complex :
    ∃ (f : Unit → MvPolynomial (Fin 3) ℂ) (p₁ p₂ : ℙ ℂ (Fin 3 → ℂ)),
      p₁ ∈ quadricSingularityLocus f ∧ p₂ ∉ quadricSingularityLocus f := by
  let f : Unit → MvPolynomial (Fin 3) ℂ :=
    fun _ ↦ AlgebraicGeometry.isotropicQuadricPoly ℂ (Fin 3)
  refine ⟨f,
    mk ℂ ![1, Complex.I, 0] (vec_ne_zero_of_apply_ne_zero (i := (0 : Fin 3)) one_ne_zero),
    mk ℂ ![1, 0, 0] (vec_ne_zero_of_apply_ne_zero (i := (0 : Fin 3)) one_ne_zero), ?_, ?_⟩
  · rw [← diag_mem_conormalLocus_iff, mem_conormalLocus_isotropicQuadric_iff two_ne_zero]
    exact ⟨by
      rw [mk_mem_isotropicQuadric_iff]
      simp [dotProduct, Fin.sum_univ_three], rfl⟩
  · rw [← diag_mem_conormalLocus_iff, mem_conormalLocus_isotropicQuadric_iff two_ne_zero]
    rintro ⟨hmem, -⟩
    rw [mk_mem_isotropicQuadric_iff] at hmem
    simp [dotProduct, Fin.sum_univ_three] at hmem

/-- Concrete positive and negative witnesses for `Projectivization.collinearityFiber` in
`ℙ ℚ (Fin 3 → ℚ)` over `u = ![1, 0, 0]`. -/
theorem exists_mem_and_notMem_collinearityFiber_rat :
    ∃ (u : Fin 3 → ℚ) (p₁ p₂ : ℙ ℚ (Fin 3 → ℚ) × ℙ ℚ (Fin 3 → ℚ)),
      p₁ ∈ collinearityFiber u ∧ p₂ ∉ collinearityFiber u := by
  have hy₁ : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 :=
    vec_ne_zero_of_apply_ne_zero (i := (1 : Fin 3)) one_ne_zero
  refine ⟨![1, 0, 0],
    (mk ℚ ![1, 1, 0] (vec_ne_zero_of_apply_ne_zero (i := (0 : Fin 3)) one_ne_zero),
      mk ℚ ![0, 1, 0] hy₁),
    (mk ℚ ![0, 1, 0] hy₁,
      mk ℚ ![0, 0, 1] (vec_ne_zero_of_apply_ne_zero (i := (2 : Fin 3)) one_ne_zero)), ?_, ?_⟩
  · rw [mk_mem_collinearityFiber_iff]
    have hcomb :
        (1 : ℚ) • (![1, 1, 0] : Fin 3 → ℚ) + (-1 : ℚ) • (![0, 1, 0] : Fin 3 → ℚ) =
          ![1, 0, 0] := by ext i; fin_cases i <;> norm_num
    rw [← hcomb]; exact AlgebraicGeometry.isCollinearTriple_of_linear_combination _ _ 1 (-1)
  · rw [mk_mem_collinearityFiber_iff]; intro hcol; have h0 := hcol 0 1 2
    simp [AlgebraicGeometry.threeByThreeCollinearityMinor_def] at h0

end Witnesses

end Projectivization

namespace AlgebraicGeometry

section CriticalConeWitness
/-- Concrete positive and negative witnesses for `AlgebraicGeometry.IsCriticalConePoint` in
`Fin 2 → ℚ` on `T = {c • ![1, 0] | c : ℚ}` from `u = ![1, 1]`. -/
theorem exists_isCriticalConePoint_and_not_rat :
    ∃ (T : Set (Fin 2 → ℚ)) (u x₁ x₂ : Fin 2 → ℚ),
      x₁ ∈ T ∧ x₂ ∈ T ∧
        IsCriticalConePoint T u x₁ ∧ ¬ IsCriticalConePoint T u x₂ := by
  let T : Set (Fin 2 → ℚ) := {v | ∃ c : ℚ, v = c • ![1, 0]}
  refine ⟨T, ![1, 1], ![1, 0], ![2, 0], ⟨1, by simp⟩,
    ⟨2, by ext i; fin_cases i <;> norm_num⟩,
    fun _ ⟨c, hc⟩ ↦ by subst hc; simp [dotProduct, Fin.sum_univ_two], fun hcrit ↦ ?_⟩
  have h0 := hcrit ![1, 0] ⟨1, by simp⟩
  simp [dotProduct, Fin.sum_univ_two] at h0; norm_num at h0
end CriticalConeWitness

end AlgebraicGeometry
