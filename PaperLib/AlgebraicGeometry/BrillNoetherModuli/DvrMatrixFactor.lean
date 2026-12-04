module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.PluckerConvexHull
public import TauCeti.AlgebraicGeometry.Scheme.Regular
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal

/-!
# DVR Valuation Matrix Algebra and Factorizations on Curves

Let `C` be an integral locally Noetherian scheme (e.g. a smooth curve) with function field
`K = C.functionField`. At codimension-one points `x : CodimensionOnePoint C` whose local ring
`𝒪_{C, x}` is a discrete valuation ring, this file develops the matrix-valuation primitives
underlying adelic/lattice realizations of vector bundles:

1. **Integrality and unimodularity**: `IsIntegralMatrix` and `IsUnimodularAt`, closure under
   products, inverses, determinants, compound matrices (`ord_compoundMatrix_nonneg`), Kronecker
   products (`kronGL`, `isUnimodularAt_kronGL`), and finiteness of non-unimodular support on
   Noetherian schemes (`finite_not_isIntegralMatrix`, `finite_not_isUnimodularAt`).
2. **Cartan / Smith diagonalization**: `exists_cartan_decomp`, factoring every `g ∈ GL_r(K)` as
   `g = U * diag(ϖ^(e i)) * V` with `U, V ∈ GL_r(𝒪_{C, x})`.
3. **Rectangular column-echelon form**: `exists_col_echelon`, factoring every injective-column
   matrix `M : Matrix (Fin r) (Fin s) K` as `P * M * h = stdInclMatrix` with
   `P ∈ GL_r(𝒪_{C, x})` and `h ∈ GL_s(K)`.

## Main declarations

* `TauCeti.AlgebraicGeometry.CurveBundleLattice.IsIntegralMatrix`,
  `TauCeti.AlgebraicGeometry.CurveBundleLattice.IsUnimodularAt`,
  `TauCeti.AlgebraicGeometry.CurveBundleLattice.kronGL`,
  `TauCeti.AlgebraicGeometry.CurveBundleLattice.diagGL`,
  `TauCeti.AlgebraicGeometry.CurveBundleLattice.stdInclMatrix`.
* `TauCeti.AlgebraicGeometry.CurveBundleLattice.exists_not_isIntegralMatrix`,
  `TauCeti.AlgebraicGeometry.CurveBundleLattice.exists_not_isUnimodularAt`: negative non-tautology
  witnesses at any DVR codimension-one point.
* `TauCeti.AlgebraicGeometry.CurveBundleLattice.finite_not_isIntegralMatrix`,
  `TauCeti.AlgebraicGeometry.CurveBundleLattice.finite_not_isUnimodularAt`.
* `TauCeti.AlgebraicGeometry.CurveBundleLattice.exists_cartan_decomp`,
  `TauCeti.AlgebraicGeometry.CurveBundleLattice.exists_col_echelon`.
-/

@[expose] public section

open AlgebraicGeometry Order
open scoped BigOperators Matrix

namespace TauCeti.AlgebraicGeometry.CurveBundleLattice

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.KempfFlag

universe u

noncomputable section

/-! ### Section 1: Valuation Matrix Algebra and Factorizations over DVR Stalks -/

section DVRMatrices

variable {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]

/-- An `m × n` matrix over `C.functionField` is integral at a codimension-one point `x` when
every entry has nonnegative order of vanishing at `x`. -/
def IsIntegralMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) C.functionField)
    (x : CodimensionOnePoint C) : Prop :=
  ∀ i j, 0 ≤ C.ord (A i j) (x : C)

/-- An invertible `r × r` matrix over `C.functionField` is unimodular at `x` when both it and
its inverse have integral entries at `x` (i.e. it belongs to `GL_r(𝒪_{C, x})`). -/
def IsUnimodularAt {r : ℕ} (g : GL (Fin r) C.functionField)
    (x : CodimensionOnePoint C) : Prop :=
  IsIntegralMatrix g.1 x ∧ IsIntegralMatrix g⁻¹.1 x

private lemma ord_nonneg_of_algebraMap_stalk {x : CodimensionOnePoint C}
    (a : C.presheaf.stalk (x : C)) :
    0 ≤ C.ord (algebraMap (C.presheaf.stalk (x : C)) C.functionField a) (x : C) := by
  rw [Scheme.ord_algebraMap_stalk x.property a]
  exact Int.natCast_nonneg _

private lemma ord_nonneg_iff_exists_stalk {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))] (f : C.functionField) :
    0 ≤ C.ord f (x : C) ↔
      ∃ a : C.presheaf.stalk (x : C),
        algebraMap (C.presheaf.stalk (x : C)) C.functionField a = f :=
  ⟨Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg,
    fun ⟨a, ha⟩ ↦ ha ▸ ord_nonneg_of_algebraMap_stalk a⟩

private lemma isIntegralMatrix_iff_exists_map {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) C.functionField} {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))] :
    IsIntegralMatrix A x ↔
      ∃ A₀ : Matrix (Fin m) (Fin n) (C.presheaf.stalk (x : C)),
        A₀.map (algebraMap (C.presheaf.stalk (x : C)) C.functionField) = A := by
  constructor
  · intro hA
    have hex : ∀ i j, ∃ a : C.presheaf.stalk (x : C),
        algebraMap (C.presheaf.stalk (x : C)) C.functionField a = A i j :=
      fun i j ↦ (ord_nonneg_iff_exists_stalk (A i j)).mp (hA i j)
    choose A₀ hA₀ using hex
    exact ⟨A₀, Matrix.ext fun i j ↦ hA₀ i j⟩
  · rintro ⟨A₀, rfl⟩ i j
    exact ord_nonneg_of_algebraMap_stalk (A₀ i j)

/-- The identity matrix is integral at every codimension-one point. -/
@[simp]
lemma isIntegralMatrix_one {r : ℕ} (x : CodimensionOnePoint C) :
    IsIntegralMatrix (1 : Matrix (Fin r) (Fin r) C.functionField) x := by
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

/-- The identity matrix is unimodular at every codimension-one point. -/
@[simp]
lemma isUnimodularAt_one {r : ℕ} (x : CodimensionOnePoint C) :
    IsUnimodularAt (1 : GL (Fin r) C.functionField) x :=
  ⟨isIntegralMatrix_one x, isIntegralMatrix_one x⟩

/-- Unimodularity is preserved under inversion. -/
lemma isUnimodularAt_inv {r : ℕ} {g : GL (Fin r) C.functionField} {x : CodimensionOnePoint C}
    (hg : IsUnimodularAt g x) : IsUnimodularAt g⁻¹ x :=
  ⟨hg.2, by simpa using hg.1⟩

/-- Product of two integral matrices at a DVR codimension-one point is integral. -/
lemma isIntegralMatrix_mul {l m n : ℕ} {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {A : Matrix (Fin l) (Fin m) C.functionField}
    {B : Matrix (Fin m) (Fin n) C.functionField}
    (hA : IsIntegralMatrix A x) (hB : IsIntegralMatrix B x) :
    IsIntegralMatrix (A * B) x := by
  obtain ⟨A₀, rfl⟩ := isIntegralMatrix_iff_exists_map.mp hA
  obtain ⟨B₀, rfl⟩ := isIntegralMatrix_iff_exists_map.mp hB
  exact isIntegralMatrix_iff_exists_map.mpr ⟨A₀ * B₀, Matrix.map_mul⟩

/-- Product of two unimodular matrices at a DVR codimension-one point is unimodular. -/
lemma isUnimodularAt_mul {r : ℕ} {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {g h : GL (Fin r) C.functionField}
    (hg : IsUnimodularAt g x) (hh : IsUnimodularAt h x) :
    IsUnimodularAt (g * h) x :=
  ⟨isIntegralMatrix_mul hg.1 hh.1,
    by rw [mul_inv_rev]; exact isIntegralMatrix_mul hh.2 hg.2⟩

/-- Left multiplication of an integral vector by an integral matrix preserves integrality. -/
lemma ord_mulVec_nonneg {m n : ℕ} {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {A : Matrix (Fin m) (Fin n) C.functionField}
    {v : Fin n → C.functionField}
    (hA : IsIntegralMatrix A x) (hv : ∀ j, 0 ≤ C.ord (v j) (x : C)) (i : Fin m) :
    0 ≤ C.ord ((A *ᵥ v) i) (x : C) := by
  obtain ⟨A₀, rfl⟩ := isIntegralMatrix_iff_exists_map.mp hA
  choose v₀ hv₀ using fun j ↦ (ord_nonneg_iff_exists_stalk (v j)).mp (hv j)
  have hveq : (A₀.map (algebraMap _ C.functionField) *ᵥ v) i =
      algebraMap (C.presheaf.stalk (x : C)) C.functionField ((A₀ *ᵥ v₀) i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hv₀]
  rw [hveq]
  exact ord_nonneg_of_algebraMap_stalk _

/-- Unimodular left multiplication preserves vector integrality in both directions. -/
lemma forall_ord_mulVec_nonneg_iff {r : ℕ} {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {g : GL (Fin r) C.functionField} (hg : IsUnimodularAt g x)
    (v : Fin r → C.functionField) :
    (∀ i, 0 ≤ C.ord ((g.1 *ᵥ v) i) (x : C)) ↔ ∀ i, 0 ≤ C.ord (v i) (x : C) := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ord_mulVec_nonneg hg.1 h i⟩
  have heq : v = g⁻¹.1 *ᵥ (g.1 *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, g.inv_mul, Matrix.one_mulVec]
  rw [heq]
  exact ord_mulVec_nonneg hg.2 h i

/-- The determinant of an integral matrix has nonnegative order. -/
lemma ord_det_nonneg_of_isIntegralMatrix {r : ℕ} {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {A : Matrix (Fin r) (Fin r) C.functionField} (hA : IsIntegralMatrix A x) :
    0 ≤ C.ord A.det (x : C) := by
  obtain ⟨A₀, rfl⟩ := isIntegralMatrix_iff_exists_map.mp hA
  have hdet : (A₀.map (algebraMap (C.presheaf.stalk (x : C)) C.functionField)).det =
      algebraMap (C.presheaf.stalk (x : C)) C.functionField A₀.det :=
    (RingHom.map_det (algebraMap (C.presheaf.stalk (x : C)) C.functionField) A₀).symm
  rw [hdet]
  exact ord_nonneg_of_algebraMap_stalk _

/-- The determinant of a unimodular matrix has order zero. -/
lemma ord_det_eq_zero_of_isUnimodularAt {r : ℕ} {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {g : GL (Fin r) C.functionField} (hg : IsUnimodularAt g x) :
    C.ord g.1.det (x : C) = 0 := by
  have h1 : 0 ≤ C.ord g.1.det (x : C) := ord_det_nonneg_of_isIntegralMatrix hg.1
  have h2 : 0 ≤ C.ord g⁻¹.1.det (x : C) := ord_det_nonneg_of_isIntegralMatrix hg.2
  have hdet_ne : g.1.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit |>.ne_zero
  have hinv : g⁻¹.1.det = (g.1.det)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← Matrix.det_mul, g.inv_mul, Matrix.det_one]
  rw [hinv, Scheme.ord_inv] at h2
  omega

/-- The `s`-th compound matrix of an integral matrix is integral. -/
lemma ord_compoundMatrix_nonneg {r s : ℕ} {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {A : Matrix (Fin r) (Fin r) C.functionField} (hA : IsIntegralMatrix A x)
    (I J : PluckerIdx r s) :
    0 ≤ C.ord (compoundMatrix s A I J) (x : C) := by
  obtain ⟨A₀, rfl⟩ := isIntegralMatrix_iff_exists_map.mp hA
  have hmap := congrFun (congrFun (compoundMatrix_map s
    (algebraMap (C.presheaf.stalk (x : C)) C.functionField) A₀) I) J
  rw [← hmap]
  exact ord_nonneg_of_algebraMap_stalk _

/-- The Kronecker product of two integral matrices is integral. -/
lemma isIntegralMatrix_kronMatrix {r₁ r₂ : ℕ} {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {A : Matrix (Fin r₁) (Fin r₁) C.functionField}
    {B : Matrix (Fin r₂) (Fin r₂) C.functionField}
    (hA : IsIntegralMatrix A x) (hB : IsIntegralMatrix B x) :
    IsIntegralMatrix (kronMatrix A B) x := by
  obtain ⟨A₀, rfl⟩ := isIntegralMatrix_iff_exists_map.mp hA
  obtain ⟨B₀, rfl⟩ := isIntegralMatrix_iff_exists_map.mp hB
  exact isIntegralMatrix_iff_exists_map.mpr ⟨kronMatrix A₀ B₀, kronMatrix_map _ A₀ B₀⟩

/-- Kronecker product on `GL (Fin r₁) R × GL (Fin r₂) R → GL (Fin (r₁ * r₂)) R`. -/
def kronGL {R : Type*} [CommRing R] {r₁ r₂ : ℕ}
    (g₁ : GL (Fin r₁) R) (g₂ : GL (Fin r₂) R) : GL (Fin (r₁ * r₂)) R where
  val := kronMatrix g₁.1 g₂.1
  inv := kronMatrix g₁⁻¹.1 g₂⁻¹.1
  val_inv := by rw [← kronMatrix_mul, g₁.mul_inv, g₂.mul_inv, kronMatrix_one]
  inv_val := by rw [← kronMatrix_mul, g₁.inv_mul, g₂.inv_mul, kronMatrix_one]

/-- The underlying matrix of `kronGL g₁ g₂` is `kronMatrix g₁.1 g₂.1`. -/
@[simp]
lemma kronGL_val {R : Type*} [CommRing R] {r₁ r₂ : ℕ}
    (g₁ : GL (Fin r₁) R) (g₂ : GL (Fin r₂) R) :
    (kronGL g₁ g₂).1 = kronMatrix g₁.1 g₂.1 := rfl

/-- The underlying matrix of `(kronGL g₁ g₂)⁻¹` is `kronMatrix g₁⁻¹.1 g₂⁻¹.1`. -/
@[simp]
lemma kronGL_inv_val {R : Type*} [CommRing R] {r₁ r₂ : ℕ}
    (g₁ : GL (Fin r₁) R) (g₂ : GL (Fin r₂) R) :
    (kronGL g₁ g₂)⁻¹.1 = kronMatrix g₁⁻¹.1 g₂⁻¹.1 := rfl

/-- The Kronecker product of two unimodular matrices is unimodular. -/
lemma isUnimodularAt_kronGL {r₁ r₂ : ℕ} {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {g₁ : GL (Fin r₁) C.functionField} {g₂ : GL (Fin r₂) C.functionField}
    (h₁ : IsUnimodularAt g₁ x) (h₂ : IsUnimodularAt g₂ x) :
    IsUnimodularAt (kronGL g₁ g₂) x :=
  ⟨isIntegralMatrix_kronMatrix h₁.1 h₂.1, isIntegralMatrix_kronMatrix h₁.2 h₂.2⟩

/-- The determinant of an element of `GL (Fin r) K` is nonzero. -/
lemma det_gl_ne_zero {K : Type*} [Field K] {r : ℕ} (g : GL (Fin r) K) : g.1.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit).ne_zero

end DVRMatrices

section NoetherianFinite

variable {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]

/-- A single rational function has negative order at only finitely many codimension-one points. -/
lemma finite_ord_neg (f : C.functionField) :
    {x : CodimensionOnePoint C | ¬ 0 ≤ C.ord f (x : C)}.Finite := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · refine (SchemeWeilDivisor.finite_support_orderAt (X := C)
      (Additive.ofMul (Units.mk0 f hf))).subset fun x hx ↦ ?_
    intro hzero
    have h0 : C.ord f (x : C) = 0 := by simpa using hzero
    exact hx (by rw [h0])

/-- Any matrix over `C.functionField` is integral at all but finitely many codimension-one
points. -/
lemma finite_not_isIntegralMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) C.functionField) :
    {x : CodimensionOnePoint C | ¬ IsIntegralMatrix A x}.Finite := by
  have hsub : {x : CodimensionOnePoint C | ¬ IsIntegralMatrix A x} ⊆
      ⋃ p : Fin m × Fin n, {x : CodimensionOnePoint C | ¬ 0 ≤ C.ord (A p.1 p.2) (x : C)} := by
    intro x hx
    simp only [IsIntegralMatrix, not_forall] at hx
    obtain ⟨i, j, hij⟩ := hx
    exact Set.mem_iUnion.mpr ⟨(i, j), hij⟩
  exact (Set.finite_iUnion fun p : Fin m × Fin n ↦ finite_ord_neg (A p.1 p.2)).subset hsub

/-- Any invertible matrix over `C.functionField` is unimodular at all but finitely many
codimension-one points. -/
lemma finite_not_isUnimodularAt {r : ℕ} (g : GL (Fin r) C.functionField) :
    {x : CodimensionOnePoint C | ¬ IsUnimodularAt g x}.Finite := by
  have hsub : {x : CodimensionOnePoint C | ¬ IsUnimodularAt g x} ⊆
      {x : CodimensionOnePoint C | ¬ IsIntegralMatrix g.1 x} ∪
        {x : CodimensionOnePoint C | ¬ IsIntegralMatrix g⁻¹.1 x} := by
    intro x hx
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hx ⟨not_not.mp h.1, not_not.mp h.2⟩
  exact ((finite_not_isIntegralMatrix g.1).union (finite_not_isIntegralMatrix g⁻¹.1)).subset hsub

end NoetherianFinite

section DVRFactorizations

variable {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]

/-! #### Elementary GL building blocks for DVR factorizations -/

/-- Invertible diagonal matrix built from a family of units. -/
def diagGL {K : Type*} [Field K] {r : ℕ} (d : Fin r → Kˣ) : GL (Fin r) K where
  val := Matrix.diagonal fun i ↦ (d i : K)
  inv := Matrix.diagonal fun i ↦ ((d i)⁻¹ : K)
  val_inv := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  inv_val := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]

/-- The underlying matrix of `diagGL d` is the diagonal matrix with diagonal entries `d i`. -/
@[simp]
lemma diagGL_val {K : Type*} [Field K] {r : ℕ} (d : Fin r → Kˣ) :
    (diagGL d).1 = Matrix.diagonal fun i ↦ (d i : K) := rfl

/-- The underlying matrix of `(diagGL d)⁻¹` is the diagonal matrix with entries `(d i)⁻¹`. -/
@[simp]
lemma diagGL_inv_val {K : Type*} [Field K] {r : ℕ} (d : Fin r → Kˣ) :
    (diagGL d)⁻¹.1 = Matrix.diagonal fun i ↦ ((d i)⁻¹ : K) := rfl

/-- At a DVR codimension-one point `x`, every positive-dimension matrix space contains a matrix
that is not integral at `x` (witnessed by the inverse of a uniformizer of `𝒪_{C, x}`). -/
theorem exists_not_isIntegralMatrix {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x : CodimensionOnePoint C) [IsDiscreteValuationRing (C.presheaf.stalk (x : C))] :
    ∃ A : Matrix (Fin m) (Fin n) C.functionField, ¬ IsIntegralMatrix A x := by
  obtain ⟨fa, hfa⟩ := SchemeWeilDivisor.exists_orderAt_eq (X := C) x (-1)
  let f : C.functionFieldˣ := Additive.toMul fa
  have hf : C.ord (f : C.functionField) (x : C) = -1 := by
    simpa [f, SchemeWeilDivisor.orderAt_apply] using hfa
  refine ⟨Matrix.of fun _ _ ↦ (f : C.functionField), fun h ↦ ?_⟩
  have h0 := h ⟨0, hm⟩ ⟨0, hn⟩
  simp only [Matrix.of_apply, hf] at h0
  omega

/-- At a DVR codimension-one point `x`, every positive-rank general linear group `GL_r(K)` contains
an element that is not unimodular at `x` (witnessed by `diag(ϖ, ..., ϖ)` for a uniformizer `ϖ`,
whose inverse has diagonal entries of order `-1`). -/
theorem exists_not_isUnimodularAt {r : ℕ} (hr : 0 < r) (x : CodimensionOnePoint C)
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))] :
    ∃ g : GL (Fin r) C.functionField, ¬ IsUnimodularAt g x := by
  obtain ⟨ϖa, hϖa⟩ := SchemeWeilDivisor.exists_orderAt_eq (X := C) x 1
  let ϖ : C.functionFieldˣ := Additive.toMul ϖa
  have hϖ : C.ord (ϖ : C.functionField) (x : C) = 1 := by
    simpa [ϖ, SchemeWeilDivisor.orderAt_apply] using hϖa
  refine ⟨diagGL (fun _ ↦ ϖ), fun h ↦ ?_⟩
  have h0 := h.2 ⟨0, hr⟩ ⟨0, hr⟩
  rw [diagGL_inv_val, Matrix.diagonal_apply_eq, Scheme.ord_inv, hϖ] at h0
  omega

private def permGL {K : Type*} [Field K] {r : ℕ} (σ : Equiv.Perm (Fin r)) : GL (Fin r) K where
  val := Matrix.of fun i j ↦ if σ i = j then (1 : K) else 0
  inv := Matrix.of fun i j ↦ if σ.symm i = j then (1 : K) else 0
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma isUnimodularAt_permGL {r : ℕ} (σ : Equiv.Perm (Fin r))
    (x : CodimensionOnePoint C) : IsUnimodularAt (permGL (K := C.functionField) σ) x := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · change 0 ≤ C.ord (if σ i = j then (1 : C.functionField) else 0) (x : C)
    split_ifs <;> simp
  · change 0 ≤ C.ord (if σ.symm i = j then (1 : C.functionField) else 0) (x : C)
    split_ifs <;> simp

private lemma permGL_mul_apply {K : Type*} [Field K] {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) :
    ((permGL (K := K) σ).1 * A) i j = A (σ i) j := by
  simp only [permGL, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul_permGL_apply {K : Type*} [Field K] {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) :
    (A * (permGL (K := K) σ).1) i j = A i (σ.symm j) := by
  simp only [permGL, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro k _ hk
    have hne : σ k ≠ j := fun h ↦ hk (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lower-unipotent elimination matrix clearing column `0` below row `0`. -/
private def clearColZeroGL {K : Type*} [Field K] {r : ℕ} (c : Fin r → K) :
    GL (Fin (r + 1)) K where
  val := Matrix.of fun i j ↦
    if i = j then 1 else if j = 0 then Fin.cases 0 c i else 0
  inv := Matrix.of fun i j ↦
    if i = j then 1 else if j = 0 then Fin.cases 0 (fun k ↦ -c k) i else 0
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    cases i using Fin.cases with
    | zero =>
      rw [Finset.sum_eq_single (0 : Fin (r + 1))]
      · cases j using Fin.cases <;> simp
      · intro k _ hk
        have h0k : (0 : Fin (r + 1)) ≠ k := Ne.symm hk
        simp [h0k, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.cases_succ, mul_one]
        rw [Finset.sum_eq_single i']
        · simp
        · intro k _ hk; simp [Fin.succ_inj.ne.mpr (Ne.symm hk)]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ j' =>
        rw [Finset.sum_eq_single j'.succ]
        · by_cases h : i' = j'
          · subst h; simp
          · simp [Fin.succ_ne_zero, h]
        · intro k _ hk
          have hne : k ≠ j'.succ := hk
          simp [hne, Fin.succ_ne_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    cases i using Fin.cases with
    | zero =>
      rw [Finset.sum_eq_single (0 : Fin (r + 1))]
      · cases j using Fin.cases <;> simp
      · intro k _ hk
        have h0k : (0 : Fin (r + 1)) ≠ k := Ne.symm hk
        simp [h0k, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.cases_succ, mul_one]
        rw [Finset.sum_eq_single i']
        · simp
        · intro k _ hk; simp [Fin.succ_inj.ne.mpr (Ne.symm hk)]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ j' =>
        rw [Finset.sum_eq_single j'.succ]
        · by_cases h : i' = j'
          · subst h; simp
          · simp [Fin.succ_ne_zero, h]
        · intro k _ hk
          simp [hk, Fin.succ_ne_zero]
        · intro h; exact absurd (Finset.mem_univ _) h

private lemma isUnimodularAt_clearColZeroGL {r : ℕ} {c : Fin r → C.functionField}
    {x : CodimensionOnePoint C} (hc : ∀ k, 0 ≤ C.ord (c k) (x : C)) :
    IsUnimodularAt (clearColZeroGL c) x := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · change 0 ≤ C.ord (if i = j then (1 : C.functionField) else
      if j = 0 then Fin.cases 0 c i else 0) (x : C)
    split_ifs
    · simp
    · cases i using Fin.cases with
      | zero => simp
      | succ i' => exact hc i'
    · simp
  · change 0 ≤ C.ord (if i = j then (1 : C.functionField) else
      if j = 0 then Fin.cases 0 (fun k ↦ -c k) i else 0) (x : C)
    split_ifs
    · simp
    · cases i using Fin.cases with
      | zero => simp
      | succ i' =>
        change 0 ≤ C.ord (-c i') (x : C)
        rw [Scheme.ord_neg]
        exact hc i'
    · simp

private lemma clearColZeroGL_mul_zero {K : Type*} [Field K] {r n : ℕ} (c : Fin r → K)
    (A : Matrix (Fin (r + 1)) (Fin n) K) (j : Fin n) :
    ((clearColZeroGL c).1 * A) 0 j = A 0 j := by
  simp only [clearColZeroGL, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp
  · intro k _ hk; simp [Ne.symm hk, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma clearColZeroGL_mul_succ {K : Type*} [Field K] {r n : ℕ} (c : Fin r → K)
    (A : Matrix (Fin (r + 1)) (Fin n) K) (i : Fin r) (j : Fin n) :
    ((clearColZeroGL c).1 * A) i.succ j = c i * A 0 j + A i.succ j := by
  simp only [clearColZeroGL, Matrix.mul_apply, Matrix.of_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.cases_succ]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Fin.succ_inj.ne.mpr (Ne.symm hk)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Upper-unipotent elimination matrix clearing row `0` to the right of column `0`. -/
private def clearRowZeroGL {K : Type*} [Field K] {s : ℕ} (d : Fin s → K) :
    GL (Fin (s + 1)) K where
  val := (clearColZeroGL d).1.transpose
  inv := (clearColZeroGL d)⁻¹.1.transpose
  val_inv := by rw [← Matrix.transpose_mul, (clearColZeroGL d).inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, (clearColZeroGL d).mul_inv, Matrix.transpose_one]

private lemma isUnimodularAt_clearRowZeroGL {s : ℕ} {d : Fin s → C.functionField}
    {x : CodimensionOnePoint C} (hd : ∀ k, 0 ≤ C.ord (d k) (x : C)) :
    IsUnimodularAt (clearRowZeroGL d) x := by
  have h := isUnimodularAt_clearColZeroGL (C := C) hd
  exact ⟨fun i j ↦ h.1 j i, fun i j ↦ h.2 j i⟩

private lemma mul_clearRowZeroGL_zero {K : Type*} [Field K] {m s : ℕ} (d : Fin s → K)
    (A : Matrix (Fin m) (Fin (s + 1)) K) (i : Fin m) :
    (A * (clearRowZeroGL d).1) i 0 = A i 0 := by
  have ht : (A * (clearRowZeroGL d).1).transpose = (clearColZeroGL d).1 * A.transpose := by
    rw [Matrix.transpose_mul]; rfl
  have h := congrFun (congrFun ht 0) i
  simpa [clearColZeroGL_mul_zero] using h

private lemma mul_clearRowZeroGL_succ {K : Type*} [Field K] {m s : ℕ} (d : Fin s → K)
    (A : Matrix (Fin m) (Fin (s + 1)) K) (i : Fin m) (j : Fin s) :
    (A * (clearRowZeroGL d).1) i j.succ = A i 0 * d j + A i j.succ := by
  have ht : (A * (clearRowZeroGL d).1).transpose = (clearColZeroGL d).1 * A.transpose := by
    rw [Matrix.transpose_mul]; rfl
  have h := congrFun (congrFun ht j.succ) i
  simp only [Matrix.transpose_apply, clearColZeroGL_mul_succ] at h
  rw [h, mul_comm]

/-- Block-diagonal lift `1 ⊕ g : GL (Fin (r + 1)) K` of `g : GL (Fin r) K`. -/
private def liftSuccGL {K : Type*} [Field K] {r : ℕ} (g : GL (Fin r) K) :
    GL (Fin (r + 1)) K where
  val := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ g.1 i' j') j) i
  inv := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ g⁻¹.1 i' j') j) i
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ]
      cases j using Fin.cases with
      | zero => simp
      | succ j' => simp [(Fin.succ_ne_zero j').symm]
    | succ i' =>
      rw [Fin.sum_univ_succ]
      cases j using Fin.cases with
      | zero => simp
      | succ j' =>
        simp only [Fin.cases_succ, Fin.succ_inj]
        have h := congrFun (congrFun g.mul_inv i') j'
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ]
      cases j using Fin.cases with
      | zero => simp
      | succ j' => simp [(Fin.succ_ne_zero j').symm]
    | succ i' =>
      rw [Fin.sum_univ_succ]
      cases j using Fin.cases with
      | zero => simp
      | succ j' =>
        simp only [Fin.cases_succ, Fin.succ_inj]
        have h := congrFun (congrFun g.inv_mul i') j'
        simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma isUnimodularAt_liftSuccGL {r : ℕ} {g : GL (Fin r) C.functionField}
    {x : CodimensionOnePoint C} (hg : IsUnimodularAt g x) :
    IsUnimodularAt (liftSuccGL g) x := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> simp [liftSuccGL]
    | succ i' => cases j using Fin.cases with
      | zero => simp [liftSuccGL]
      | succ j' => exact hg.1 i' j'
  · cases i using Fin.cases with
    | zero => cases j using Fin.cases <;> simp [liftSuccGL]
    | succ i' => cases j using Fin.cases with
      | zero => simp [liftSuccGL]
      | succ j' => exact hg.2 i' j'

private lemma liftSuccGL_mul_apply {K : Type*} [Field K] {r n : ℕ} (g : GL (Fin r) K)
    (A : Matrix (Fin (r + 1)) (Fin n) K) :
    (∀ j, ((liftSuccGL g).1 * A) 0 j = A 0 j) ∧
    (∀ i j, ((liftSuccGL g).1 * A) i.succ j = ∑ k : Fin r, g.1 i k * A k.succ j) := by
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
  · simp [liftSuccGL, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [liftSuccGL, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma mul_liftSuccGL_apply {K : Type*} [Field K] {m s : ℕ} (g : GL (Fin s) K)
    (A : Matrix (Fin m) (Fin (s + 1)) K) :
    (∀ i, (A * (liftSuccGL g).1) i 0 = A i 0) ∧
    (∀ i j, (A * (liftSuccGL g).1) i j.succ = ∑ k : Fin s, A i k.succ * g.1 k j) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · simp [liftSuccGL, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [liftSuccGL, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **Cartan / Smith diagonalization over a DVR stalk**: every `g ∈ GL_r(K)` factors as
`g = U * diag(ϖ^(e i)) * V` with `U, V ∈ GL_r(𝒪_{C, x})` unimodular at `x`, for any uniformizer
`ϖ ∈ Kˣ` of order `1` at `x`. -/
theorem exists_cartan_decomp {r : ℕ} {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    {ϖ : C.functionFieldˣ} (hϖ : C.ord (ϖ : C.functionField) (x : C) = 1)
    (g : GL (Fin r) C.functionField) :
    ∃ (U V : GL (Fin r) C.functionField) (e : Fin r → ℤ),
      IsUnimodularAt U x ∧ IsUnimodularAt V x ∧
        g = U * diagGL (fun i ↦ ϖ ^ (e i)) * V := by
  classical
  induction r with
  | zero =>
    refine ⟨1, 1, Fin.elim0, isUnimodularAt_one x, isUnimodularAt_one x, ?_⟩
    ext i j; exact i.elim0
  | succ r ih =>
    -- Find a nonzero entry `(i₀, j₀)` of `g` minimizing `C.ord (g i j) x`.
    let NZ : Finset (Fin (r + 1) × Fin (r + 1)) :=
      Finset.univ.filter fun p ↦ g.1 p.1 p.2 ≠ 0
    have hNZ : NZ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hg0 : g.1 = 0 := by
        ext i j
        by_contra hne
        have hmem : (i, j) ∈ NZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [h] at hmem
        exact Finset.notMem_empty _ hmem
      have h1 : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) C.functionField) = 0 := by
        rw [← g.mul_inv, hg0, zero_mul]
      have h01 := congrFun (congrFun h1 0) 0
      simp at h01
    obtain ⟨⟨i₀, j₀⟩, hp₀, hp_min⟩ := Finset.exists_min_image NZ
      (fun p ↦ C.ord (g.1 p.1 p.2) (x : C)) hNZ
    have ha_ne : g.1 i₀ j₀ ≠ 0 := (Finset.mem_filter.mp hp₀).2
    let P₁ : GL (Fin (r + 1)) C.functionField := permGL (Equiv.swap 0 i₀)
    let Q₁ : GL (Fin (r + 1)) C.functionField := permGL (Equiv.swap 0 j₀)
    let g₁ : GL (Fin (r + 1)) C.functionField := P₁ * g * Q₁
    have hg₁_apply : ∀ i j, g₁.1 i j = g.1 (Equiv.swap 0 i₀ i) (Equiv.swap 0 j₀ j) := by
      intro i j
      change ((P₁.1 * g.1) * Q₁.1) i j = _
      rw [mul_permGL_apply, permGL_mul_apply, Equiv.symm_swap]
    have ha1_ne : g₁.1 0 0 ≠ 0 := by
      rw [hg₁_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]
      exact ha_ne
    have hmin1 : ∀ i j, g₁.1 i j ≠ 0 → C.ord (g₁.1 0 0) (x : C) ≤ C.ord (g₁.1 i j) (x : C) := by
      intro i j hij
      rw [hg₁_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]
      rw [hg₁_apply] at hij ⊢
      exact hp_min (Equiv.swap 0 i₀ i, Equiv.swap 0 j₀ j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    -- Clear column 0 below row 0 and row 0 to the right of column 0.
    let c : Fin r → C.functionField := fun i ↦ -(g₁.1 i.succ 0) * (g₁.1 0 0)⁻¹
    let d : Fin r → C.functionField := fun j ↦ -(g₁.1 0 j.succ) * (g₁.1 0 0)⁻¹
    have hdiv_nonneg : ∀ y : C.functionField, (y ≠ 0 → C.ord (g₁.1 0 0) (x : C) ≤ C.ord y (x : C)) →
        0 ≤ C.ord (-y * (g₁.1 0 0)⁻¹) (x : C) := by
      intro y hy
      rcases eq_or_ne y 0 with rfl | hyne
      · simp
      · rw [C.ord_mul (neg_ne_zero.mpr hyne) (inv_ne_zero ha1_ne), Scheme.ord_neg, Scheme.ord_inv]
        have hle := hy hyne
        omega
    have hc_int : ∀ i, 0 ≤ C.ord (c i) (x : C) := fun i ↦ hdiv_nonneg _ (hmin1 i.succ 0)
    have hd_int : ∀ j, 0 ≤ C.ord (d j) (x : C) := fun j ↦ hdiv_nonneg _ (hmin1 0 j.succ)
    let P₂ := clearColZeroGL c
    let Q₂ := clearRowZeroGL d
    let g₂ : GL (Fin (r + 1)) C.functionField := P₂ * g₁ * Q₂
    have hg₂_00 : g₂.1 0 0 = g₁.1 0 0 := by
      change ((P₂.1 * g₁.1) * Q₂.1) 0 0 = _
      rw [mul_clearRowZeroGL_zero, clearColZeroGL_mul_zero]
    have hg₂_succ0 : ∀ i : Fin r, g₂.1 i.succ 0 = 0 := by
      intro i
      change ((P₂.1 * g₁.1) * Q₂.1) i.succ 0 = 0
      rw [mul_clearRowZeroGL_zero, clearColZeroGL_mul_succ]
      simp only [c]
      field_simp [ha1_ne]
      ring
    have hg₂_0succ : ∀ j : Fin r, g₂.1 0 j.succ = 0 := by
      intro j
      change ((P₂.1 * g₁.1) * Q₂.1) 0 j.succ = 0
      rw [mul_clearRowZeroGL_succ, clearColZeroGL_mul_zero, clearColZeroGL_mul_zero]
      simp only [d]
      field_simp [ha1_ne]
      ring
    -- Extract the invertible `r × r` lower-right block of `g₂`.
    let A : Matrix (Fin r) (Fin r) C.functionField := fun i j ↦ g₂.1 i.succ j.succ
    let B : Matrix (Fin r) (Fin r) C.functionField := fun i j ↦ g₂⁻¹.1 i.succ j.succ
    have hg₂_inv_0succ : ∀ j : Fin r, g₂⁻¹.1 0 j.succ = 0 := by
      intro j
      have h := congrFun (congrFun g₂.mul_inv 0) j.succ
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
        (Fin.succ_ne_zero j).symm, ↓reduceIte] at h
      have hsum : ∑ k : Fin r, g₂.1 0 k.succ * g₂⁻¹.1 k.succ j.succ = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hg₂_0succ k, zero_mul]
      rw [hsum, add_zero, hg₂_00] at h
      exact (mul_eq_zero.mp h).resolve_left ha1_ne
    have hg₂_inv_succ0 : ∀ i : Fin r, g₂⁻¹.1 i.succ 0 = 0 := by
      intro i
      have h := congrFun (congrFun g₂.inv_mul i.succ) 0
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
        Fin.succ_ne_zero, ↓reduceIte] at h
      have hsum : ∑ k : Fin r, g₂⁻¹.1 i.succ k.succ * g₂.1 k.succ 0 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hg₂_succ0 k, mul_zero]
      rw [hsum, add_zero, hg₂_00] at h
      exact (mul_eq_zero.mp h).resolve_right ha1_ne
    let gSub : GL (Fin r) C.functionField :=
      { val := A
        inv := B
        val_inv := by
          ext i j
          have h := congrFun (congrFun g₂.mul_inv i.succ) j.succ
          simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.succ_inj,
            hg₂_succ0, zero_mul, zero_add] at h
          exact h
        inv_val := by
          ext i j
          have h := congrFun (congrFun g₂.inv_mul i.succ) j.succ
          simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, Fin.succ_inj,
            hg₂_inv_succ0, zero_mul, zero_add] at h
          exact h }
    obtain ⟨U', V', e', hU', hV', hgSub⟩ := ih gSub
    -- Factor `g₁.1 0 0 = u₀ * ϖ ^ e₀` with `u₀` of order 0 at `x`.
    let e₀ : ℤ := C.ord (g₁.1 0 0) (x : C)
    let u₀ : C.functionFieldˣ := Units.mk0 (g₁.1 0 0) ha1_ne * (ϖ ^ e₀)⁻¹
    have hu₀_ord : C.ord (u₀ : C.functionField) (x : C) = 0 := by
      have hpow_ord : C.ord ((ϖ ^ e₀ : C.functionFieldˣ) : C.functionField) (x : C) = e₀ := by
        have h1 := SchemeWeilDivisor.orderAt_apply x (e₀ • Additive.ofMul ϖ)
        rw [map_zsmul, SchemeWeilDivisor.orderAt_apply] at h1
        simp [hϖ]
      have hu₀_val : (u₀ : C.functionField) =
          g₁.1 0 0 * ((ϖ ^ e₀ : C.functionFieldˣ) : C.functionField)⁻¹ := by
        simp [u₀, Units.val_mul, Units.val_inv_eq_inv_val]
      rw [hu₀_val, C.ord_mul ha1_ne (inv_ne_zero (Units.ne_zero _)), Scheme.ord_inv, hpow_ord]
      omega
    let D₀ : GL (Fin (r + 1)) C.functionField := diagGL (Fin.cases u₀ fun _ ↦ 1)
    have hD₀_uni : IsUnimodularAt D₀ x := by
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · rw [diagGL_val]
        by_cases hij : i = j
        · subst hij
          cases i using Fin.cases with
          | zero => simp [hu₀_ord]
          | succ i' => simp
        · simp [Matrix.diagonal_apply_ne _ hij]
      · rw [diagGL_inv_val]
        by_cases hij : i = j
        · subst hij
          cases i using Fin.cases with
          | zero => simp [Scheme.ord_inv, hu₀_ord]
          | succ i' => simp
        · simp [Matrix.diagonal_apply_ne _ hij]
    let e : Fin (r + 1) → ℤ := Fin.cases e₀ e'
    let U : GL (Fin (r + 1)) C.functionField := P₁⁻¹ * P₂⁻¹ * D₀ * liftSuccGL U'
    let V : GL (Fin (r + 1)) C.functionField := liftSuccGL V' * Q₂⁻¹ * Q₁⁻¹
    have hU : IsUnimodularAt U x :=
      isUnimodularAt_mul (isUnimodularAt_mul
        (isUnimodularAt_mul (isUnimodularAt_inv (isUnimodularAt_permGL _ x))
          (isUnimodularAt_inv (isUnimodularAt_clearColZeroGL hc_int))) hD₀_uni)
        (isUnimodularAt_liftSuccGL hU')
    have hV : IsUnimodularAt V x :=
      isUnimodularAt_mul (isUnimodularAt_mul (isUnimodularAt_liftSuccGL hV')
        (isUnimodularAt_inv (isUnimodularAt_clearRowZeroGL hd_int)))
        (isUnimodularAt_inv (isUnimodularAt_permGL _ x))
    refine ⟨U, V, e, hU, hV, ?_⟩
    have hg₂_eq : g₂ = D₀ * liftSuccGL U' * diagGL (fun i ↦ ϖ ^ (e i)) * liftSuccGL V' := by
      ext i j
      have hdiag_split : (D₀ * liftSuccGL U' * diagGL (fun k ↦ ϖ ^ (e k)) * liftSuccGL V').1 =
          D₀.1 * (liftSuccGL U').1 * (diagGL (fun k ↦ ϖ ^ (e k))).1 * (liftSuccGL V').1 := rfl
      rw [hdiag_split]
      have hD₀U'_0 : ∀ k : Fin (r + 1), (D₀.1 * (liftSuccGL U').1) 0 k =
          Fin.cases (u₀ : C.functionField) (fun _ ↦ 0) k := by
        intro k
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        cases k using Fin.cases with
        | zero => simp [D₀, liftSuccGL]
        | succ k' => simp [D₀, liftSuccGL, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero _).symm]
      have hD₀U'_succ0 : ∀ i' : Fin r, (D₀.1 * (liftSuccGL U').1) i'.succ 0 = 0 := by
        intro i'
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [D₀, liftSuccGL]
      have hD₀U'_succ : ∀ i' k : Fin r, (D₀.1 * (liftSuccGL U').1) i'.succ k.succ = U'.1 i' k := by
        intro i' k
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [D₀, diagGL_val, liftSuccGL, Matrix.of_apply, Fin.cases_succ,
          Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero _), zero_mul, zero_add]
        rw [Finset.sum_eq_single i']
        · simp
        · intro l _ hl; simp [Matrix.diagonal_apply_ne _ (Fin.succ_inj.ne.mpr (Ne.symm hl))]
        · intro h; exact absurd (Finset.mem_univ _) h
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          rw [hg₂_00, (mul_liftSuccGL_apply V' _).1, Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [hD₀U'_0, Fin.cases_zero, Fin.cases_succ, diagGL_val,
            Matrix.diagonal_apply_eq, e, zero_mul, Finset.sum_const_zero, add_zero]
          rw [show (u₀ : C.functionField) =
              g₁.1 0 0 * ((ϖ ^ e₀ : C.functionFieldˣ) : C.functionField)⁻¹ by
            simp [u₀, Units.val_mul, Units.val_inv_eq_inv_val]]
          rw [mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one]
        | succ j' =>
          rw [hg₂_0succ j', (mul_liftSuccGL_apply V' _).2]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hzk : (D₀.1 * (liftSuccGL U').1 * (diagGL fun l ↦ ϖ ^ e l).1) 0 k.succ = 0 := by
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            simp [hD₀U'_0, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero k).symm]
          rw [hzk, zero_mul]
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          rw [hg₂_succ0 i', (mul_liftSuccGL_apply V' _).1, Matrix.mul_apply, Fin.sum_univ_succ]
          simp [hD₀U'_succ0]
        | succ j' =>
          have hsub : gSub.1 i' j' = ((U'.1 * (diagGL fun i ↦ ϖ ^ e' i).1) * V'.1) i' j' :=
            congrFun (congrFun (congrArg (fun g : GL (Fin r) C.functionField ↦ g.1) hgSub) i') j'
          change gSub.1 i' j' = _
          rw [hsub, (mul_liftSuccGL_apply V' _).2, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, hD₀U'_succ0, zero_mul,
            zero_add]
          rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
          · simp [hD₀U'_succ, e]
          · intro l _ hl; simp [Matrix.diagonal_apply_ne _ (Fin.succ_inj.ne.mpr hl)]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro l _ hl; simp [Matrix.diagonal_apply_ne _ hl]
          · intro h; exact absurd (Finset.mem_univ _) h
    have hsolve : g = P₁⁻¹ * P₂⁻¹ * g₂ * Q₂⁻¹ * Q₁⁻¹ := by
      simp only [g₂, g₁, mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left]
    rw [hsolve, hg₂_eq]
    simp only [U, V, mul_assoc]

/-- The standard `r × s` inclusion matrix with `1` on the main diagonal `i.1 = j.1` and `0`
elsewhere. -/
def stdInclMatrix (K : Type*) [Field K] (r s : ℕ) : Matrix (Fin r) (Fin s) K :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Entrywise evaluation of `stdInclMatrix`: `1` when `i.1 = j.1` and `0` otherwise. -/
@[simp]
lemma stdInclMatrix_apply {K : Type*} [Field K] {r s : ℕ} (i : Fin r) (j : Fin s) :
    stdInclMatrix K r s i j = if i.1 = j.1 then 1 else 0 := rfl

/-- **Rectangular column-echelon factorization over a DVR stalk**: for any `r × s` matrix `M` over
`K` with linearly independent columns (`Function.Injective M.mulVec`), there exist
`P ∈ GL_r(𝒪_{C, x})` unimodular at `x` and `h ∈ GL_s(K)` such that `P * M * h = stdInclMatrix`. -/
theorem exists_col_echelon {r s : ℕ} {x : CodimensionOnePoint C}
    [IsDiscreteValuationRing (C.presheaf.stalk (x : C))]
    (M : Matrix (Fin r) (Fin s) C.functionField) (hM : Function.Injective M.mulVec) :
    ∃ (P : GL (Fin r) C.functionField) (h : GL (Fin s) C.functionField),
      IsUnimodularAt P x ∧ P.1 * M * h.1 = stdInclMatrix C.functionField r s := by
  classical
  induction s generalizing r with
  | zero =>
    refine ⟨1, 1, isUnimodularAt_one x, ?_⟩
    ext i j; exact j.elim0
  | succ s ih =>
    -- Since `M.mulVec` is injective, column 0 is nonzero, so `r ≥ 1`.
    have hcol0 : ∃ i : Fin r, M i 0 ≠ 0 := by
      by_contra h
      push Not at h
      have hz : M.mulVec (Pi.single 0 1) = M.mulVec 0 := by
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, h]
      have h01 := congrFun (hM hz) 0
      simp at h01
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := by
      obtain ⟨i, _⟩ := hcol0
      exact ⟨r - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos i).ne')).symm⟩
    -- Minimize `C.ord (M i 0) x` among nonzero entries in column 0.
    let NZ : Finset (Fin (r' + 1)) := Finset.univ.filter fun i ↦ M i 0 ≠ 0
    have hNZ : NZ.Nonempty := by
      obtain ⟨i, hi⟩ := hcol0
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨i₀, hi₀, hi_min⟩ := Finset.exists_min_image NZ (fun i ↦ C.ord (M i 0) (x : C)) hNZ
    have ha_ne : M i₀ 0 ≠ 0 := (Finset.mem_filter.mp hi₀).2
    let P₁ : GL (Fin (r' + 1)) C.functionField := permGL (Equiv.swap 0 i₀)
    let M₁ : Matrix (Fin (r' + 1)) (Fin (s + 1)) C.functionField := P₁.1 * M
    have hM₁_00 : M₁ 0 0 = M i₀ 0 := by
      simp [M₁, P₁, permGL_mul_apply]
    have ha1_ne : M₁ 0 0 ≠ 0 := hM₁_00 ▸ ha_ne
    let c : Fin r' → C.functionField := fun i ↦ -(M₁ i.succ 0) * (M₁ 0 0)⁻¹
    have hc_int : ∀ i : Fin r', 0 ≤ C.ord (c i) (x : C) := by
      intro i
      rcases eq_or_ne (M₁ i.succ 0) 0 with h0 | hne
      · simp [c, h0]
      · have hle : C.ord (M₁ 0 0) (x : C) ≤ C.ord (M₁ i.succ 0) (x : C) := by
          rw [hM₁_00]
          have hM₁_eq : M₁ i.succ 0 = M (Equiv.swap 0 i₀ i.succ) 0 := permGL_mul_apply _ _ _ _
          rw [hM₁_eq] at hne ⊢
          exact hi_min _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [show c i = (-M₁ i.succ 0) * (M₁ 0 0)⁻¹ from rfl,
          C.ord_mul (neg_ne_zero.mpr hne) (inv_ne_zero ha1_ne), Scheme.ord_neg, Scheme.ord_inv]
        omega
    let P₂ : GL (Fin (r' + 1)) C.functionField := clearColZeroGL c
    let M₂ : Matrix (Fin (r' + 1)) (Fin (s + 1)) C.functionField := P₂.1 * M₁
    have hM₂_00 : M₂ 0 0 = M₁ 0 0 := clearColZeroGL_mul_zero c M₁ 0
    have hM₂_succ0 : ∀ i : Fin r', M₂ i.succ 0 = 0 := by
      intro i
      rw [show M₂ i.succ 0 = (P₂.1 * M₁) i.succ 0 from rfl, clearColZeroGL_mul_succ]
      simp only [c]; field_simp [ha1_ne]; ring
    -- Scale column 0 by `(M₁ 0 0)⁻¹` and clear row 0 to the right.
    let D₁ : GL (Fin (s + 1)) C.functionField :=
      diagGL (Fin.cases (Units.mk0 (M₁ 0 0) ha1_ne)⁻¹ fun _ ↦ 1)
    let Q₁ : GL (Fin (s + 1)) C.functionField :=
      clearRowZeroGL (fun j : Fin s ↦ -M₂ 0 j.succ)
    let H₁ : GL (Fin (s + 1)) C.functionField := D₁ * Q₁
    let M₃ : Matrix (Fin (r' + 1)) (Fin (s + 1)) C.functionField := M₂ * H₁.1
    have hM₂D₁_00 : (M₂ * D₁.1) 0 0 = 1 := by
      simp [D₁, Matrix.mul_apply, Fin.sum_univ_succ, hM₂_00, ha1_ne]
    have hM₂D₁_succ0 : ∀ i : Fin r', (M₂ * D₁.1) i.succ 0 = 0 := by
      intro i
      simp [D₁, Matrix.mul_apply, Fin.sum_univ_succ, hM₂_succ0 i]
    have hM₂D₁_succ : ∀ i : Fin (r' + 1), ∀ j : Fin s, (M₂ * D₁.1) i j.succ = M₂ i j.succ := by
      intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [D₁, diagGL_val, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm, mul_zero,
        zero_add]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Matrix.diagonal_apply_ne _ (Fin.succ_inj.ne.mpr hk)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hM₃_split : M₃ = (M₂ * D₁.1) * Q₁.1 := by
      simp [M₃, H₁, Matrix.mul_assoc]
    have hM₃_00 : M₃ 0 0 = 1 := by
      rw [hM₃_split, mul_clearRowZeroGL_zero, hM₂D₁_00]
    have hM₃_succ0 : ∀ i : Fin r', M₃ i.succ 0 = 0 := by
      intro i
      rw [hM₃_split, mul_clearRowZeroGL_zero, hM₂D₁_succ0 i]
    have hM₃_0succ : ∀ j : Fin s, M₃ 0 j.succ = 0 := by
      intro j
      rw [hM₃_split, mul_clearRowZeroGL_succ, hM₂D₁_00, hM₂D₁_succ]
      ring
    -- The lower-right `r' × s` submatrix `M'` has injective `mulVec`.
    let M' : Matrix (Fin r') (Fin s) C.functionField := fun i j ↦ M₃ i.succ j.succ
    have hM'_inj : Function.Injective M'.mulVec := by
      intro u₁ u₂ hu
      let v₁ : Fin (s + 1) → C.functionField := Fin.cases 0 u₁
      let v₂ : Fin (s + 1) → C.functionField := Fin.cases 0 u₂
      have hv : M₃.mulVec v₁ = M₃.mulVec v₂ := by
        ext i
        cases i using Fin.cases with
        | zero =>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, v₁, v₂, hM₃_0succ]
        | succ i' =>
          have hi := congrFun hu i'
          simpa [M', Matrix.mulVec, dotProduct, Fin.sum_univ_succ, v₁, v₂] using hi
      have hM₃_eq : M₃ = (P₂ * P₁).1 * (M * H₁.1) := by
        simp [M₃, M₂, M₁, Matrix.mul_assoc]
      have hv1 : (M * H₁.1).mulVec v₁ = (M * H₁.1).mulVec v₂ := by
        have h1 : (P₂ * P₁).1.mulVec ((M * H₁.1).mulVec v₁) =
            (P₂ * P₁).1.mulVec ((M * H₁.1).mulVec v₂) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hM₃_eq]
          exact hv
        have h2 := congrArg ((P₂ * P₁)⁻¹.1.mulVec) h1
        simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Units.inv_mul,
          Matrix.one_mul] using h2
      have hv2 : M.mulVec (H₁.1.mulVec v₁) = M.mulVec (H₁.1.mulVec v₂) := by
        simpa only [Matrix.mulVec_mulVec] using hv1
      have hH := congrArg (H₁⁻¹.1.mulVec) (hM hv2)
      simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at hH
      ext j
      exact congrFun hH j.succ
    obtain ⟨P', h', hP'_uni, hP'M'⟩ := ih M' hM'_inj
    let P : GL (Fin (r' + 1)) C.functionField := liftSuccGL P' * P₂ * P₁
    let h : GL (Fin (s + 1)) C.functionField := H₁ * liftSuccGL h'
    have hP_uni : IsUnimodularAt P x :=
      isUnimodularAt_mul (isUnimodularAt_mul (isUnimodularAt_liftSuccGL hP'_uni)
        (isUnimodularAt_clearColZeroGL hc_int)) (isUnimodularAt_permGL _ x)
    refine ⟨P, h, hP_uni, ?_⟩
    have hprod : P.1 * M * h.1 = (liftSuccGL P').1 * M₃ * (liftSuccGL h').1 := by
      simp [P, h, M₃, M₂, M₁, Matrix.mul_assoc]
    rw [hprod]
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        rw [(mul_liftSuccGL_apply h' _).1, (liftSuccGL_mul_apply P' _).1, hM₃_00]
        simp
      | succ j' =>
        rw [(mul_liftSuccGL_apply h' _).2]
        have hzero : ∑ k : Fin s, ((liftSuccGL P').1 * M₃) 0 k.succ * h'.1 k j' = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [(liftSuccGL_mul_apply P' _).1, hM₃_0succ, zero_mul]
        rw [hzero]
        simp
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        rw [(mul_liftSuccGL_apply h' _).1, (liftSuccGL_mul_apply P' _).2]
        have hzero : ∑ k : Fin r', P'.1 i' k * M₃ k.succ 0 = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hM₃_succ0, mul_zero]
        rw [hzero]
        simp
      | succ j' =>
        rw [(mul_liftSuccGL_apply h' _).2]
        have hsum : ∑ k : Fin s, ((liftSuccGL P').1 * M₃) i'.succ k.succ * h'.1 k j' =
            (P'.1 * M' * h'.1) i' j' := by
          simp only [(liftSuccGL_mul_apply P' _).2]
          rfl
        rw [hsum, hP'M', stdInclMatrix_apply, stdInclMatrix_apply]
        simp

end DVRFactorizations

end

end TauCeti.AlgebraicGeometry.CurveBundleLattice
