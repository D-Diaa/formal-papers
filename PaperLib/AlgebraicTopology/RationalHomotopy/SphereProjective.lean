module

public import PaperLib.AlgebraicTopology.RationalHomotopy.SullivanAlgebra
public import TauCeti.Algebra.Module.GradedModule.Finsupp

/-!
# Explicit Sullivan Algebras of Spheres and Complex Projective Spaces

This module constructs the canonical minimal and pure Sullivan differential graded algebras over an
arbitrary commutative ring `R` for odd-dimensional spheres `S^(2m+1)`, even-dimensional spheres
`S^(2m)`, finite complex projective spaces `ℂP^n`, and infinite complex projective space `ℂP^∞`,
establishing their differential graded algebra structures, minimality characterizations, and
non-vanishing generator cohomology classes over `[Nontrivial R]`.

## Main declarations

* `TauCeti.SignedSym.oddSphereGrading`, `TauCeti.SignedSym.oddSphereGenerator`,
  `TauCeti.SignedSym.isDGAlgebra_oddSphere`, `TauCeti.SignedSym.isMinimalDifferential_oddSphere`,
  `TauCeti.SignedSym.oddSphereGenerator_sq_eq_zero`,
  `TauCeti.SignedSym.oddSphereGenerator_cohomology_ne_zero`: minimal Sullivan algebra of
  `S^(2m+1)`.
* `TauCeti.SignedSym.evenSphereEvenGrading`, `TauCeti.SignedSym.evenSphereOddGrading`,
  `TauCeti.SignedSym.evenSphereDifferential`,
  `TauCeti.SignedSym.isDGAlgebra_evenSphereDifferential`,
  `TauCeti.SignedSym.isMinimalDifferential_evenSphereDifferential`,
  `TauCeti.SignedSym.evenSphereEvenGenerator_cohomology_ne_zero`: minimal Sullivan algebra of
  `S^(2m)`.
* `TauCeti.SignedSym.complexProjEvenGrading`, `TauCeti.SignedSym.complexProjOddGrading`,
  `TauCeti.SignedSym.complexProjDifferential`,
  `TauCeti.SignedSym.isDGAlgebra_complexProjDifferential`,
  `TauCeti.SignedSym.isMinimalDifferential_complexProjDifferential_iff`,
  `TauCeti.SignedSym.complexProjEvenGenerator_cohomology_ne_zero`: pure Sullivan algebra of `ℂP^n`
  (minimal if and only if `1 ≤ n` over `[Nontrivial R]`).
* `TauCeti.SignedSym.infiniteComplexProjGrading`,
  `TauCeti.SignedSym.infiniteComplexProjGenerator`,
  `TauCeti.SignedSym.isDGAlgebra_infiniteComplexProj`,
  `TauCeti.SignedSym.isMinimalDifferential_infiniteComplexProj`,
  `TauCeti.SignedSym.infiniteComplexProjGenerator_cohomology_ne_zero`: minimal Sullivan algebra of
  `ℂP^∞`.
-/

@[expose] public section

namespace TauCeti.SignedSym

/-! ### Explicit standard Sullivan algebras of spheres and complex projective spaces -/

section StandardModels

variable {R : Type*} [CommRing R]

private theorem finsupp_unit_piece_eq_bot_of_pos {d : ℤ} (hd : 0 < d) {p : ℤ} (hp : p ≤ 0) :
    (InternalGrading.finsupp R (fun _ : Unit ↦ d)).piece p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro c hc
  rw [Finsupp.unique_single c]
  by_cases hc0 : c () = 0
  · simp [hc0]
  · have hdeg := (InternalGrading.mem_finsupp_piece_iff.1 hc) () hc0
    omega

variable (R) in
/-- **1. Odd-dimensional sphere `S^(2m+1)`**: internal grading placing a single generator on `Unit`
in odd degree `2 * m + 1`. -/
noncomputable def oddSphereGrading (m : ℕ) : InternalGrading R (Unit →₀ R) ℤ :=
  InternalGrading.finsupp R (fun _ : Unit ↦ (2 * (m : ℤ) + 1))

variable (R) in
/-- Explicit definition of `TauCeti.SignedSym.oddSphereGrading`. -/
theorem oddSphereGrading_def (m : ℕ) :
    oddSphereGrading R m = InternalGrading.finsupp R (fun _ : Unit ↦ (2 * (m : ℤ) + 1)) := (rfl)

variable (R) in
/-- The canonical odd-degree generator `u_{2m+1}` of `SignedSym (oddSphereGrading R m)`. -/
noncomputable def oddSphereGenerator (m : ℕ) : SignedSym (oddSphereGrading R m) :=
  generator (oddSphereGrading R m) (Finsupp.single () 1)

/-- The odd-sphere generator has cohomological degree `2 * m + 1`. -/
theorem oddSphereGenerator_mem_signedSymPiece (m : ℕ) :
    oddSphereGenerator R m ∈ signedSymPiece (oddSphereGrading R m) (2 * (m : ℤ) + 1) :=
  generator_mem_signedSymPiece _ (InternalGrading.single_mem_finsupp_piece () 1)

/-- `oddSphereGrading R m` is concentrated in positive degrees. -/
theorem oddSphereGrading_piece_eq_bot_of_nonpos (m : ℕ) {p : ℤ} (hp : p ≤ 0) :
    (oddSphereGrading R m).piece p = ⊥ := finsupp_unit_piece_eq_bot_of_pos (by omega) hp

/-- The odd-sphere signed symmetric algebra with zero differential is a differential graded
algebra. -/
theorem isDGAlgebra_oddSphere (m : ℕ) :
    IsDGAlgebra (signedSymPiece (oddSphereGrading R m))
      (0 : SignedSym (oddSphereGrading R m) →ₗ[R] SignedSym (oddSphereGrading R m)) :=
  isDGAlgebra_zero _

/-- The zero differential on `oddSphereGrading R m` is minimal. -/
theorem isMinimalDifferential_oddSphere (m : ℕ) :
    IsMinimalDifferential (oddSphereGrading R m)
      (0 : (Unit →₀ R) →ₗ[R] SignedSym (oddSphereGrading R m)) :=
  isMinimalDifferential_zero _

/-- When `2` is invertible in `R`, the odd-sphere generator squares to zero: `u_{2m+1}^2 = 0`. -/
theorem oddSphereGenerator_sq_eq_zero [Invertible (2 : R)] (m : ℕ) :
    oddSphereGenerator R m ^ 2 = 0 :=
  sq_eq_zero (oddSphereGrading R m) (oddSphereGenerator_mem_signedSymPiece m)
    (by rw [← Int.negOnePow_def]; exact Int.negOnePow_two_mul_add_one m)

/-- Over any nontrivial commutative ring `R`, the odd-sphere generator defines a nonzero cohomology
class. -/
theorem oddSphereGenerator_cohomology_ne_zero [Nontrivial R] (m : ℕ) :
    Ideal.Quotient.mk (isDGAlgebra_oddSphere (R := R) m).boundaries.asIdeal
      ⟨oddSphereGenerator R m, (isDGAlgebra_oddSphere m).mem_cycles.mpr rfl⟩ ≠ 0 := by
  rw [oddSphereGenerator, Ne, quotientMk_generator_zeroDifferential_eq_zero_iff]
  exact Finsupp.single_ne_zero.mpr one_ne_zero

variable (R) in
/-- **2. Even-dimensional sphere `S^(2m)`**: internal grading of the even generator `x_{2m}` in
degree `2 * m`. -/
noncomputable def evenSphereEvenGrading (m : ℕ) : InternalGrading R (Unit →₀ R) ℤ :=
  InternalGrading.finsupp R (fun _ : Unit ↦ (2 * (m : ℤ)))

variable (R) in
/-- Internal grading of the odd generator `y_{4m-1}` of the even-sphere Sullivan algebra in degree
`4 * m - 1`. -/
noncomputable def evenSphereOddGrading (m : ℕ) : InternalGrading R (Unit →₀ R) ℤ :=
  InternalGrading.finsupp R (fun _ : Unit ↦ (4 * (m : ℤ) - 1))

variable (R) in
/-- The odd-generator map sending `y_{4m-1}` to `x_{2m}^2`. -/
noncomputable def evenSphereOddMap (m : ℕ) :
    (Unit →₀ R) →ₗ[R] SignedSym (evenSphereEvenGrading R m) :=
  Finsupp.linearCombination R
    (fun _ : Unit ↦ generator (evenSphereEvenGrading R m) (Finsupp.single () 1) ^ 2)

/-- Evaluation of `evenSphereOddMap R m` on `Finsupp.single () r`. -/
@[simp]
theorem evenSphereOddMap_single (m : ℕ) (r : R) :
    evenSphereOddMap R m (Finsupp.single () r) =
      r • generator (evenSphereEvenGrading R m) (Finsupp.single () 1) ^ 2 := by
  simp [evenSphereOddMap]

/-- `evenSphereOddMap R m` is homogeneous of degree `+1` (`2m + 2m = (4m - 1) + 1`). -/
theorem isHomogeneous_evenSphereOddMap (m : ℕ) :
    LinearMap.IsHomogeneous (evenSphereOddMap R m)
      (evenSphereOddGrading R m).piece (signedSymPiece (evenSphereEvenGrading R m)) 1 := by
  refine LinearMap.isHomogeneous_def.2 fun p c hc ↦ ?_
  rw [Finsupp.unique_single c, evenSphereOddMap_single]
  by_cases hc0 : c () = 0
  · simp [hc0]
  · have hp : 4 * (m : ℤ) - 1 = p := (InternalGrading.mem_finsupp_piece_iff.1 hc) () hc0
    subst hp
    refine Submodule.smul_mem _ _ ?_
    have hgen : generator (evenSphereEvenGrading R m) (Finsupp.single () 1) ∈
        signedSymPiece (evenSphereEvenGrading R m) (2 * (m : ℤ)) :=
      generator_mem_signedSymPiece _ (InternalGrading.single_mem_finsupp_piece () 1)
    have hsq : generator (evenSphereEvenGrading R m) (Finsupp.single () 1) ^ 2 ∈
        signedSymPiece (evenSphereEvenGrading R m) (2 * (m : ℤ) + 2 * (m : ℤ)) := by
      rw [pow_two]; exact SetLike.mul_mem_graded hgen hgen
    have hdeg : 2 * (m : ℤ) + 2 * (m : ℤ) = 4 * (m : ℤ) - 1 + 1 := by ring
    rwa [← hdeg]

variable (R) in
/-- The two-stage generator assignment of the even-sphere Sullivan algebra sending
`(x_{2m}, 0) ↦ 0` and `(0, y_{4m-1}) ↦ x_{2m}^2`. -/
noncomputable def evenSphereDifferential (m : ℕ) :
    (Unit →₀ R) × (Unit →₀ R) →ₗ[R]
      SignedSym ((evenSphereEvenGrading R m).prod (evenSphereOddGrading R m)) :=
  twoStageDifferential (evenSphereEvenGrading R m) (evenSphereOddGrading R m)
    (evenSphereOddMap R m)

variable (R) in
/-- Explicit definition of `TauCeti.SignedSym.evenSphereDifferential`. -/
theorem evenSphereDifferential_def (m : ℕ) :
    evenSphereDifferential R m =
      twoStageDifferential (evenSphereEvenGrading R m) (evenSphereOddGrading R m)
        (evenSphereOddMap R m) := (rfl)

/-- Evaluation of `evenSphereDifferential R m` on a generator pair `z`. -/
@[simp]
theorem evenSphereDifferential_apply (m : ℕ) (z : (Unit →₀ R) × (Unit →₀ R)) :
    evenSphereDifferential R m z =
      inl (evenSphereEvenGrading R m) (evenSphereOddGrading R m) (evenSphereOddMap R m z.2) := (rfl)

/-- `evenSphereDifferential R m` is homogeneous of cohomological degree `+1`. -/
theorem isHomogeneous_evenSphereDifferential (m : ℕ) :
    LinearMap.IsHomogeneous (evenSphereDifferential R m)
      ((evenSphereEvenGrading R m).prod (evenSphereOddGrading R m)).piece
      (signedSymPiece ((evenSphereEvenGrading R m).prod (evenSphereOddGrading R m))) 1 :=
  isHomogeneous_twoStageDifferential (isHomogeneous_evenSphereOddMap m)

/-- For `1 ≤ m`, the even-sphere generating grading is concentrated in positive degrees. -/
theorem evenSphereGrading_piece_eq_bot_of_nonpos {m : ℕ} (hm : 1 ≤ m) {p : ℤ} (hp : p ≤ 0) :
    ((evenSphereEvenGrading R m).prod (evenSphereOddGrading R m)).piece p = ⊥ := by
  rw [InternalGrading.prod_piece, evenSphereEvenGrading, evenSphereOddGrading,
    finsupp_unit_piece_eq_bot_of_pos (d := 2 * (m : ℤ)) (by omega) hp,
    finsupp_unit_piece_eq_bot_of_pos (d := 4 * (m : ℤ) - 1) (by omega) hp,
    Submodule.prod_bot]

/-- The even-sphere differential induces an `IsDGAlgebra` structure. -/
theorem isDGAlgebra_evenSphereDifferential (m : ℕ) :
    IsDGAlgebra
      (signedSymPiece ((evenSphereEvenGrading R m).prod (evenSphereOddGrading R m)))
      (liftDerivation (evenSphereDifferential R m) (isHomogeneous_evenSphereDifferential m)
        (uzpow_one (-1))) :=
  isDGAlgebra_twoStageDifferential (isHomogeneous_evenSphereOddMap m)

/-- The even-sphere differential `d(y_{4m-1}) = x_{2m}^2` is minimal. -/
theorem isMinimalDifferential_evenSphereDifferential (m : ℕ) :
    IsMinimalDifferential ((evenSphereEvenGrading R m).prod (evenSphereOddGrading R m))
      (evenSphereDifferential R m) := by
  rw [evenSphereDifferential_def, isMinimalDifferential_twoStageDifferential_iff]
  intro y
  rw [← mem_decomposableSubmodule_iff_decompose, Finsupp.unique_single y, evenSphereOddMap_single]
  exact Submodule.smul_mem _ _
    (pow_mem_decomposableSubmodule_of_augmentation_eq_zero _
      (augmentation_generator _ _) (le_refl 2))

/-- Over any nontrivial commutative ring `R`, the even generator `(x_{2m}, 0)` defines a nonzero
cohomology class in the even-sphere Sullivan algebra. -/
theorem evenSphereEvenGenerator_cohomology_ne_zero [Nontrivial R] (m : ℕ) :
    Ideal.Quotient.mk (isDGAlgebra_evenSphereDifferential (R := R) m).boundaries.asIdeal
      ⟨generator _ (Finsupp.single () 1, 0),
        (isDGAlgebra_evenSphereDifferential m).mem_cycles.mpr (by simp)⟩ ≠ 0 := by
  rw [Ne, quotientMk_generator_eq_zero_iff (isDGAlgebra_evenSphereDifferential m)
    (isMinimalDifferential_evenSphereDifferential m) (by simp), Prod.mk_eq_zero, not_and]
  exact fun h _ ↦ Finsupp.single_ne_zero.mpr one_ne_zero h

variable (R) in
/-- **3. Complex projective space `ℂP^n`**: internal grading of the degree-`2` generator `x_2`. -/
noncomputable def complexProjEvenGrading : InternalGrading R (Unit →₀ R) ℤ :=
  InternalGrading.finsupp R (fun _ : Unit ↦ (2 : ℤ))

variable (R) in
/-- Internal grading of the odd generator `y_{2n+1}` of `ℂP^n` in degree `2 * n + 1`. -/
noncomputable def complexProjOddGrading (n : ℕ) : InternalGrading R (Unit →₀ R) ℤ :=
  InternalGrading.finsupp R (fun _ : Unit ↦ (2 * (n : ℤ) + 1))

variable (R) in
/-- The odd-generator map sending `y_{2n+1}` to `x_2 ^ (n + 1)`. -/
noncomputable def complexProjOddMap (n : ℕ) :
    (Unit →₀ R) →ₗ[R] SignedSym (complexProjEvenGrading R) :=
  Finsupp.linearCombination R
    (fun _ : Unit ↦ generator (complexProjEvenGrading R) (Finsupp.single () 1) ^ (n + 1))

/-- Evaluation of `complexProjOddMap R n` on `Finsupp.single () r`. -/
@[simp]
theorem complexProjOddMap_single (n : ℕ) (r : R) :
    complexProjOddMap R n (Finsupp.single () r) =
      r • generator (complexProjEvenGrading R) (Finsupp.single () 1) ^ (n + 1) := by
  simp [complexProjOddMap]

private theorem generator_pow_mem_complexProjEvenGrading (k : ℕ) :
    generator (complexProjEvenGrading R) (Finsupp.single () 1) ^ k ∈
      signedSymPiece (complexProjEvenGrading R) (2 * (k : ℤ)) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact SetLike.one_mem_graded (signedSymPiece (complexProjEvenGrading R))
  | succ k ih =>
    rw [pow_succ]
    have hgen : generator (complexProjEvenGrading R) (Finsupp.single () 1) ∈
        signedSymPiece (complexProjEvenGrading R) 2 :=
      generator_mem_signedSymPiece _ (InternalGrading.single_mem_finsupp_piece () 1)
    have hdeg : 2 * (k : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    exact hdeg ▸ SetLike.mul_mem_graded ih hgen

/-- `complexProjOddMap R n` is homogeneous of degree `+1` (`2(n + 1) = (2n + 1) + 1`). -/
theorem isHomogeneous_complexProjOddMap (n : ℕ) :
    LinearMap.IsHomogeneous (complexProjOddMap R n)
      (complexProjOddGrading R n).piece (signedSymPiece (complexProjEvenGrading R)) 1 := by
  refine LinearMap.isHomogeneous_def.2 fun p c hc ↦ ?_
  rw [Finsupp.unique_single c, complexProjOddMap_single]
  by_cases hc0 : c () = 0
  · simp [hc0]
  · have hp : 2 * (n : ℤ) + 1 = p := (InternalGrading.mem_finsupp_piece_iff.1 hc) () hc0
    subst hp
    refine Submodule.smul_mem _ _ ?_
    have hpow := generator_pow_mem_complexProjEvenGrading (R := R) (n + 1)
    have hdeg : 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 + 1 := by push_cast; ring
    rwa [← hdeg]

variable (R) in
/-- The pure Sullivan generator assignment of `ℂP^n` sending `(x_2, 0) ↦ 0` and
`(0, y_{2n+1}) ↦ x_2 ^ (n + 1)`. -/
noncomputable def complexProjDifferential (n : ℕ) :
    (Unit →₀ R) × (Unit →₀ R) →ₗ[R]
      SignedSym ((complexProjEvenGrading R).prod (complexProjOddGrading R n)) :=
  twoStageDifferential (complexProjEvenGrading R) (complexProjOddGrading R n)
    (complexProjOddMap R n)

variable (R) in
/-- Explicit definition of `TauCeti.SignedSym.complexProjDifferential`. -/
theorem complexProjDifferential_def (n : ℕ) :
    complexProjDifferential R n =
      twoStageDifferential (complexProjEvenGrading R) (complexProjOddGrading R n)
        (complexProjOddMap R n) := (rfl)

/-- Evaluation of `complexProjDifferential R n` on a generator pair `z`. -/
@[simp]
theorem complexProjDifferential_apply (n : ℕ) (z : (Unit →₀ R) × (Unit →₀ R)) :
    complexProjDifferential R n z =
      inl (complexProjEvenGrading R) (complexProjOddGrading R n) (complexProjOddMap R n z.2) :=
  (rfl)

/-- `complexProjDifferential R n` is homogeneous of cohomological degree `+1`. -/
theorem isHomogeneous_complexProjDifferential (n : ℕ) :
    LinearMap.IsHomogeneous (complexProjDifferential R n)
      ((complexProjEvenGrading R).prod (complexProjOddGrading R n)).piece
      (signedSymPiece ((complexProjEvenGrading R).prod (complexProjOddGrading R n))) 1 :=
  isHomogeneous_twoStageDifferential (isHomogeneous_complexProjOddMap n)

/-- The `ℂP^n` generating grading is concentrated in positive degrees. -/
theorem complexProjGrading_piece_eq_bot_of_nonpos (n : ℕ) {p : ℤ} (hp : p ≤ 0) :
    ((complexProjEvenGrading R).prod (complexProjOddGrading R n)).piece p = ⊥ := by
  rw [InternalGrading.prod_piece, complexProjEvenGrading, complexProjOddGrading,
    finsupp_unit_piece_eq_bot_of_pos (d := 2) (by omega) hp,
    finsupp_unit_piece_eq_bot_of_pos (d := 2 * (n : ℤ) + 1) (by omega) hp,
    Submodule.prod_bot]

/-- For every `n : ℕ`, `complexProjDifferential R n` induces an `IsDGAlgebra` structure. -/
theorem isDGAlgebra_complexProjDifferential (n : ℕ) :
    IsDGAlgebra
      (signedSymPiece ((complexProjEvenGrading R).prod (complexProjOddGrading R n)))
      (liftDerivation (complexProjDifferential R n) (isHomogeneous_complexProjDifferential n)
        (uzpow_one (-1))) :=
  isDGAlgebra_twoStageDifferential (isHomogeneous_complexProjOddMap n)

/-- For every `1 ≤ n`, `complexProjDifferential R n` is minimal. -/
theorem isMinimalDifferential_complexProjDifferential_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    IsMinimalDifferential ((complexProjEvenGrading R).prod (complexProjOddGrading R n))
      (complexProjDifferential R n) := by
  rw [complexProjDifferential_def, isMinimalDifferential_twoStageDifferential_iff]
  intro y
  rw [← mem_decomposableSubmodule_iff_decompose, Finsupp.unique_single y, complexProjOddMap_single]
  exact Submodule.smul_mem _ _
    (pow_mem_decomposableSubmodule_of_augmentation_eq_zero _
      (augmentation_generator _ _) (by omega))

/-- For `n = 0` over `[Nontrivial R]`, `complexProjDifferential R 0` is NOT minimal because
`d(y_1) = x_2` has nonzero linear term `(Finsupp.single () 1, 0)`. -/
theorem not_isMinimalDifferential_complexProjDifferential_zero [Nontrivial R] :
    ¬ IsMinimalDifferential ((complexProjEvenGrading R).prod (complexProjOddGrading R 0))
      (complexProjDifferential R 0) := by
  rw [complexProjDifferential_def, isMinimalDifferential_twoStageDifferential_iff]
  intro h
  have h0 := (h (Finsupp.single () 1)).2
  simp only [complexProjOddMap_single, zero_add, pow_one, one_smul,
    decompose_lengthPiece_one, linearRetract_generator, generator_eq_zero_iff] at h0
  exact Finsupp.single_ne_zero.mpr one_ne_zero h0

/-- Over `[Nontrivial R]`, `complexProjDifferential R n` is minimal if and only if `1 ≤ n`. -/
theorem isMinimalDifferential_complexProjDifferential_iff [Nontrivial R] (n : ℕ) :
    IsMinimalDifferential ((complexProjEvenGrading R).prod (complexProjOddGrading R n))
      (complexProjDifferential R n) ↔ 1 ≤ n := by
  refine ⟨fun h ↦ ?_, isMinimalDifferential_complexProjDifferential_of_one_le⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact (not_isMinimalDifferential_complexProjDifferential_zero h).elim
  · omega

/-- For `1 ≤ n` over `[Nontrivial R]`, the degree-`2` generator `(x_2, 0)` defines a nonzero
cohomology class in the `ℂP^n` Sullivan algebra. -/
theorem complexProjEvenGenerator_cohomology_ne_zero [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    Ideal.Quotient.mk (isDGAlgebra_complexProjDifferential (R := R) n).boundaries.asIdeal
      ⟨generator _ (Finsupp.single () 1, 0),
        (isDGAlgebra_complexProjDifferential n).mem_cycles.mpr (by simp)⟩ ≠ 0 := by
  rw [Ne, quotientMk_generator_eq_zero_iff (isDGAlgebra_complexProjDifferential n)
    (isMinimalDifferential_complexProjDifferential_of_one_le hn) (by simp),
    Prod.mk_eq_zero, not_and]
  exact fun h _ ↦ Finsupp.single_ne_zero.mpr one_ne_zero h

variable (R) in
/-- **4. Infinite complex projective space `ℂP^∞`**: internal grading placing a single polynomial
generator `x_2` on `Unit` in even degree `2`. -/
noncomputable def infiniteComplexProjGrading : InternalGrading R (Unit →₀ R) ℤ :=
  InternalGrading.finsupp R (fun _ : Unit ↦ (2 : ℤ))

variable (R) in
/-- Explicit definition of `TauCeti.SignedSym.infiniteComplexProjGrading`. -/
theorem infiniteComplexProjGrading_def :
    infiniteComplexProjGrading R = InternalGrading.finsupp R (fun _ : Unit ↦ (2 : ℤ)) := (rfl)

variable (R) in
/-- The canonical degree-`2` generator `x_2` of `SignedSym (infiniteComplexProjGrading R)`. -/
noncomputable def infiniteComplexProjGenerator : SignedSym (infiniteComplexProjGrading R) :=
  generator (infiniteComplexProjGrading R) (Finsupp.single () 1)

/-- `infiniteComplexProjGrading R` is concentrated in positive degrees. -/
theorem infiniteComplexProjGrading_piece_eq_bot_of_nonpos {p : ℤ} (hp : p ≤ 0) :
    (infiniteComplexProjGrading R).piece p = ⊥ := finsupp_unit_piece_eq_bot_of_pos (by omega) hp

/-- The `ℂP^∞` signed symmetric algebra with zero differential is a differential graded algebra. -/
theorem isDGAlgebra_infiniteComplexProj :
    IsDGAlgebra (signedSymPiece (infiniteComplexProjGrading R))
      (0 : SignedSym (infiniteComplexProjGrading R) →ₗ[R]
        SignedSym (infiniteComplexProjGrading R)) :=
  isDGAlgebra_zero _

/-- The zero differential on `infiniteComplexProjGrading R` is minimal. -/
theorem isMinimalDifferential_infiniteComplexProj :
    IsMinimalDifferential (infiniteComplexProjGrading R)
      (0 : (Unit →₀ R) →ₗ[R] SignedSym (infiniteComplexProjGrading R)) :=
  isMinimalDifferential_zero _

/-- Over any nontrivial commutative ring `R`, the degree-`2` generator `x_2` defines a nonzero
cohomology class in the `ℂP^∞` Sullivan algebra. -/
theorem infiniteComplexProjGenerator_cohomology_ne_zero [Nontrivial R] :
    Ideal.Quotient.mk (isDGAlgebra_infiniteComplexProj (R := R)).boundaries.asIdeal
      ⟨infiniteComplexProjGenerator R,
        (isDGAlgebra_infiniteComplexProj (R := R)).mem_cycles.mpr rfl⟩ ≠ 0 := by
  rw [infiniteComplexProjGenerator, Ne, quotientMk_generator_zeroDifferential_eq_zero_iff]
  exact Finsupp.single_ne_zero.mpr one_ne_zero
end StandardModels

end TauCeti.SignedSym
