module

public import PaperLib.Algebra.ArithmeticGroups.SiegelReductionDomain.SiegelReductionSynthesis
public import PaperLib.Algebra.ArithmeticGroups.WellRoundedRetract.MinimalVectors
public import PaperLib.Algebra.ArithmeticGroups.WellRoundedRetract.VoronoiRetract
public import PaperLib.Algebra.ArithmeticGroups.WellRoundedRetract.WellRoundedSpine
public import PaperLib.Algebra.ArithmeticGroups.WellRoundedRetract.SteinbergTransvections
public import PaperLib.Algebra.ArithmeticGroups.WellRoundedRetract.EquivariantSpineHomology
public import PaperLib.Algebra.ArithmeticGroups.WellRoundedRetract.ArithmeticGroupHomology

/-!
# The Ash–Voronoi Well-Rounded Retract, Equivariant Spine, and Homology of `SL(n, ℤ)`

Synthesis unifying the geometry of positive-definite quadratic forms and minimal integer
vectors (`MinimalVectors`), the Soulé–Voronoi rank-increasing scaling retraction (`VoronoiRetract`)
onto the cocompact Ash–Voronoi well-rounded spine (`WellRoundedSpine`), the metric projection
from Borel–Siegel reduction domains (`SiegelReductionDomain`), Steinberg transvection
generation and perfectness (`SteinbergTransvections`), Shapiro–Borel–Serre equivariant spine
homology (`EquivariantSpineHomology`), and explicit `SL(2, ℤ)` spine homology, Wall–Serre rational
Euler characteristic `-1 / 12`, and sharpness counterexamples (`ArithmeticGroupHomology`).

## Main declarations

* Unification of minimal-vector invariants and two-sided Hadamard–Hermite bounds:
  `intQuadVal_eq_spineQuadVal`, `arithMin_eq_spineArithMin`,
  `minimalIntVectors_eq_spineMinVectors`, `finite_spineMinVectors_of_posDef`,
  `wellRoundedSpine_subset_unitDetPosDefCone`, `quadCongrSLZ_mem_wellRoundedSpine_iff`,
  `spineArithMin_sandwich_on_wellRoundedSpine`, `finite_stabilizer_of_mem_wellRoundedSpine`,
  `hexForm2_eq_hexSpine2`.
* Metric projection `SL(n, ℝ) → unitDetPosDefCone n` and Siegel–Voronoi bridge:
  `gramFormSL`, `gramFormSL_surjective`, `gramFormSL_mul_left_of_mem_specialOrthogonalSubgroup`,
  `gramFormSL_mul_slIntToReal`, `spineQuadVal_gramFormSL_eq_norm_sq`,
  `spineArithMin_gramFormSL_eq_latticeSystoleSL_sq`,
  `mem_unimodularSystoleLocus_one_of_gramFormSL_mem_wellRoundedSpine`,
  `exists_canonicalSiegelDomain_lift_of_mem_wellRoundedSpine`.
* Set-theoretic `SL(n, ℤ)`-equivariant retraction predicate and `SL(n, ℤ)` homological dichotomy:
  `IsWellRoundedRetraction`, `isWellRoundedRetraction_souleAshRetract`,
  `isWellRoundedRetraction_souleAshRetract_zero`, `isWellRoundedRetraction_souleAshRetract_one`,
  `isWellRoundedRetraction_souleAshRetract_two`, `not_isWellRoundedRetraction_const_one_two`,
  `slInt_finitelyGenerated_and_lowDegree_homology_finite`,
  `slInt_allDegree_homology_and_cohomology_finite_le_two`,
  `slInt_abelianization_dichotomy`.
* Rank-`2` spine vertices, Wall–Serre Euler characteristic `-1 / 12`, and cusp/cocompactness
  sharpness counterexamples:
  `sl2_wellRoundedSpine_vertices`, `sl2_spine_stabilizers_and_orbifold_euler_char`,
  `hyperbolicCuspSL2_gramForm_notMem_wellRoundedSpine`,
  `stretchedDiagonal_retract_eq_one`,
  `positiveDefiniteness_and_cocompactness_indispensable`.
-/

open scoped BigOperators Matrix MatrixGroups
open scoped Algebra.ArithmeticGroups.SpecialIwasawa
open scoped Algebra.ArithmeticGroups.ClassicalSiegelSet
open scoped Algebra.ArithmeticGroups.SiegelFiniteness
open scoped Algebra.ArithmeticGroups.SiegelReductionDomain
open scoped Algebra.ArithmeticGroups.MinimalVectors
open scoped Algebra.ArithmeticGroups.VoronoiRetract
open scoped Algebra.ArithmeticGroups.WellRoundedSpine
open scoped Algebra.ArithmeticGroups.SteinbergTransvections
open scoped Algebra.ArithmeticGroups.EquivariantSpineHomology
open scoped Algebra.ArithmeticGroups.ArithmeticGroupHomology

namespace Algebra.ArithmeticGroups.WellRoundedRetract

/-! ### 1. Unification of minimal-vector invariants and Hadamard–Hermite sandwich bounds -/

section FormBridge

/-- Definitional agreement of `MinimalVectors.intQuadVal` and `VoronoiRetract.spineQuadVal`. -/
public theorem intQuadVal_eq_spineQuadVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℤ) :
    MinimalVectors.intQuadVal Q v = VoronoiRetract.spineQuadVal Q v :=
  rfl

/-- Agreement of the arithmetic minima `MinimalVectors.arithMin` and
`VoronoiRetract.spineArithMin` for every real `n × n` matrix `Q`. -/
public theorem arithMin_eq_spineArithMin {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    MinimalVectors.arithMin Q = VoronoiRetract.spineArithMin Q := by
  change sInf {r : ℝ | ∃ v : Fin n → ℤ, v ≠ 0 ∧ r = MinimalVectors.intQuadVal Q v} =
    sInf (VoronoiRetract.spineQuadVal Q '' {v : Fin n → ℤ | v ≠ 0})
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩

/-- For positive-definite `Q` in dimension `n ≥ 1`, `MinimalVectors.minimalIntVectors Q` coincides
with `VoronoiRetract.spineMinVectors Q`. -/
public theorem minimalIntVectors_eq_spineMinVectors {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    MinimalVectors.minimalIntVectors Q = VoronoiRetract.spineMinVectors Q := by
  rw [VoronoiRetract.spineMinVectors_eq_setOf_eq_spineArithMin hQ]
  ext v
  rw [MinimalVectors.mem_minimalIntVectors_iff, intQuadVal_eq_spineQuadVal,
    arithMin_eq_spineArithMin]
  rfl

/-- For every positive-definite `n × n` matrix `Q`, `VoronoiRetract.spineMinVectors Q` is finite. -/
public theorem finite_spineMinVectors_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    (VoronoiRetract.spineMinVectors Q).Finite := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Set.toFinite _
  · have _hne : NeZero n := ⟨hn.ne'⟩
    rw [← minimalIntVectors_eq_spineMinVectors hQ]
    exact MinimalVectors.minimalIntVectors_finite hQ

/-- The Ash–Voronoi well-rounded spine sits inside the unit-determinant positive-definite cone. -/
public theorem wellRoundedSpine_subset_unitDetPosDefCone (n : ℕ) :
    WellRoundedSpine.wellRoundedSpine n ⊆ MinimalVectors.unitDetPosDefCone n :=
  fun _ hQ ↦ ⟨hQ.1.1, hQ.2⟩

/-- Right congruence `quadCongrSLZ γ` preserves and reflects membership in
`WellRoundedSpine.wellRoundedSpine n`. -/
public theorem quadCongrSLZ_mem_wellRoundedSpine_iff {n : ℕ} (γ : SL(n, ℤ))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    MinimalVectors.quadCongrSLZ γ Q ∈ WellRoundedSpine.wellRoundedSpine n ↔
      Q ∈ WellRoundedSpine.wellRoundedSpine n := by
  have heq : MinimalVectors.quadCongrSLZ γ Q =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1ᵀ * Q *
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1 :=
    rfl
  rw [heq]
  exact WellRoundedSpine.mem_wellRoundedSpine_conj_sl_iff Q γ

/-- **Two-Sided Hadamard–Hermite Sandwich on the Well-Rounded Spine**: every well-rounded form
`Q ∈ WellRoundedSpine.wellRoundedSpine n` (`n ≥ 1`) satisfies `1 ≤ spineArithMin Q` and
`(spineArithMin Q) ^ 2 ≤ (4 / 3) ^ (n - 1)`. -/
public theorem spineArithMin_sandwich_on_wellRoundedSpine {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ WellRoundedSpine.wellRoundedSpine n) :
    1 ≤ VoronoiRetract.spineArithMin Q ∧
      (VoronoiRetract.spineArithMin Q) ^ 2 ≤ (4 / 3 : ℝ) ^ (n - 1) := by
  refine ⟨WellRoundedSpine.one_le_spineArithMin_of_mem_wellRoundedSpine hQ, ?_⟩
  rw [← arithMin_eq_spineArithMin]
  exact MinimalVectors.arithMin_sq_le_of_mem_unitDetPosDefCone
    (wellRoundedSpine_subset_unitDetPosDefCone n hQ)

/-- Every form `Q ∈ WellRoundedSpine.wellRoundedSpine n` has finite `SL(n, ℤ)`-stabilizer. -/
public theorem finite_stabilizer_of_mem_wellRoundedSpine {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ WellRoundedSpine.wellRoundedSpine n) :
    {γ : SL(n, ℤ) | MinimalVectors.quadCongrSLZ γ Q = Q}.Finite :=
  MinimalVectors.finite_stabilizer_quadCongrSLZ hQ.1.1

/-- Agreement of the rank-`2` hexagonal Eisenstein forms `MinimalVectors.hexForm2` and
`WellRoundedSpine.hexSpine2`. -/
public theorem hexForm2_eq_hexSpine2 :
    MinimalVectors.hexForm2 = WellRoundedSpine.hexSpine2 := by
  ext i j
  fin_cases i
  · fin_cases j
    · change (2 / Real.sqrt 3) * 1 = if (0 : Fin 2) = 0 then 2 / Real.sqrt 3 else 1 / Real.sqrt 3
      simp only [↓reduceIte, mul_one]
    · change (2 / Real.sqrt 3) * (1 / 2 : ℝ) =
        if (0 : Fin 2) = 1 then 2 / Real.sqrt 3 else 1 / Real.sqrt 3
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [h01, ↓reduceIte]
      ring
  · fin_cases j
    · change (2 / Real.sqrt 3) * (1 / 2 : ℝ) =
        if (1 : Fin 2) = 0 then 2 / Real.sqrt 3 else 1 / Real.sqrt 3
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte]
      ring
    · change (2 / Real.sqrt 3) * 1 = if (1 : Fin 2) = 1 then 2 / Real.sqrt 3 else 1 / Real.sqrt 3
      simp only [↓reduceIte, mul_one]

end FormBridge

/-! ### 2. Metric projection `SL(n, ℝ) → unitDetPosDefCone n` and the Siegel–Voronoi bridge -/

section SiegelVoronoiBridge

/-- The canonical `SO(n)`-invariant Gram form `g.1ᵀ * g.1` associated to `g ∈ SL(n, ℝ)`. -/
def gramFormSL {n : ℕ} (g : SL(n, ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  MinimalVectors.quadCongrSL g 1

/-- Explicit matrix formula `gramFormSL g = g.1ᵀ * g.1`. -/
theorem gramFormSL_apply {n : ℕ} (g : SL(n, ℝ)) :
    gramFormSL g = g.1ᵀ * g.1 := by
  change g.1ᵀ * 1 * g.1 = g.1ᵀ * g.1
  rw [Matrix.mul_one]

/-- `gramFormSL` sends `1 : SL(n, ℝ)` to `1 : Matrix (Fin n) (Fin n) ℝ`. -/
@[scoped simp]
theorem gramFormSL_one (n : ℕ) :
    gramFormSL (1 : SL(n, ℝ)) = 1 :=
  MinimalVectors.quadCongrSL_one 1

/-- `gramFormSL g` lies in `MinimalVectors.unitDetPosDefCone n` for every `g : SL(n, ℝ)`. -/
theorem gramFormSL_mem_unitDetPosDefCone {n : ℕ} (g : SL(n, ℝ)) :
    gramFormSL g ∈ MinimalVectors.unitDetPosDefCone n :=
  MinimalVectors.quadCongrSL_mem_unitDetPosDefCone g (MinimalVectors.one_mem_unitDetPosDefCone n)

/-- Every form `Q ∈ MinimalVectors.unitDetPosDefCone n` equals `gramFormSL g` for some
`g ∈ SL(n, ℝ)`. -/
theorem gramFormSL_surjective {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ MinimalVectors.unitDetPosDefCone n) :
    ∃ g : SL(n, ℝ), gramFormSL g = Q := by
  obtain ⟨g, hg⟩ := MinimalVectors.mem_unitDetPosDefCone_iff_exists_sl.mp hQ
  refine ⟨g, ?_⟩
  rw [gramFormSL_apply, hg]

/-- Left `SO(n)`-invariance: `gramFormSL (k * g) = gramFormSL g` for every
`k ∈ SpecialIwasawa.specialOrthogonalSubgroup n`. -/
theorem gramFormSL_mul_left_of_mem_specialOrthogonalSubgroup {n : ℕ} {k : SL(n, ℝ)}
    (hk : k ∈ SpecialIwasawa.specialOrthogonalSubgroup n) (g : SL(n, ℝ)) :
    gramFormSL (k * g) = gramFormSL g := by
  have hk_orth : k.1ᵀ * k.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp
      (SpecialIwasawa.mem_specialOrthogonalSubgroup_iff.mp hk)
  rw [gramFormSL_apply, gramFormSL_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
  calc
    g.1ᵀ * k.1ᵀ * (k.1 * g.1) = g.1ᵀ * (k.1ᵀ * k.1) * g.1 := by
      simp only [Matrix.mul_assoc]
    _ = g.1ᵀ * g.1 := by
      rw [hk_orth, Matrix.mul_one]

/-- Right `SL(n, ℤ)`-equivariance:
`gramFormSL (g * slIntToReal n γ) = quadCongrSLZ γ (gramFormSL g)`. -/
theorem gramFormSL_mul_slIntToReal {n : ℕ} (g : SL(n, ℝ)) (γ : SL(n, ℤ)) :
    gramFormSL (g * ClassicalSiegelSet.slIntToReal n γ) =
      MinimalVectors.quadCongrSLZ γ (gramFormSL g) := by
  unfold gramFormSL
  rw [MinimalVectors.quadCongrSLZ_eq_quadCongrSL, ← MinimalVectors.quadCongrSL_mul]
  rfl

/-- Evaluating `gramFormSL g` on `v : Fin n → ℤ` gives the squared Euclidean norm of `g v`. -/
theorem spineQuadVal_gramFormSL_eq_norm_sq {n : ℕ} (g : SL(n, ℝ)) (v : Fin n → ℤ) :
    VoronoiRetract.spineQuadVal (gramFormSL g) v =
      ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v))‖ ^ 2 := by
  let w : Fin n → ℝ := g.1.mulVec (Int.cast ∘ v)
  have hquad : VoronoiRetract.spineQuadVal (gramFormSL g) v = dotProduct w w := by
    rw [VoronoiRetract.spineQuadVal_def, gramFormSL_apply, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hnorm : ‖WithLp.toLp 2 w‖ ^ 2 = dotProduct w w := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
    simp [dotProduct, sq]
  exact hquad.trans hnorm.symm

/-- **Systole–Arithmetic-Minimum Identity**: for every `g : SL(n, ℝ)` in dimension `n ≥ 1`,
`spineArithMin (gramFormSL g) = (latticeSystoleSL g) ^ 2`. -/
theorem spineArithMin_gramFormSL_eq_latticeSystoleSL_sq {n : ℕ} [NeZero n] (g : SL(n, ℝ)) :
    VoronoiRetract.spineArithMin (gramFormSL g) = (SiegelFiniteness.latticeSystoleSL g) ^ 2 := by
  have hpos : (gramFormSL g).PosDef := (gramFormSL_mem_unitDetPosDefCone g).1
  have hsys_pos : 0 ≤ SiegelFiniteness.latticeSystoleSL g :=
    (SiegelFiniteness.latticeSystoleSL_pos g).le
  obtain ⟨v₀, hv₀⟩ := VoronoiRetract.nonempty_spineMinVectors_of_posDef hpos
  rw [← VoronoiRetract.spineQuadVal_eq_spineArithMin_of_mem hv₀]
  refine le_antisymm ?_ ?_
  · have hle_all : ∀ w : Fin n → ℤ, w ≠ 0 →
        ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v₀))‖ ≤
          ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ w))‖ := by
      intro w hw
      have hsq_le : ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v₀))‖ ^ 2 ≤
          ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ w))‖ ^ 2 := by
        rw [← spineQuadVal_gramFormSL_eq_norm_sq, ← spineQuadVal_gramFormSL_eq_norm_sq]
        exact hv₀.2 w hw
      nlinarith [norm_nonneg (WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v₀))),
        norm_nonneg (WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ w)))]
    have hle_sys : ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v₀))‖ ≤
        SiegelFiniteness.latticeSystoleSL g := by
      rw [SiegelFiniteness.latticeSystoleSL_def]
      refine le_csInf ⟨‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v₀))‖, v₀, hv₀.1, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hle_all w hw
    rw [spineQuadVal_gramFormSL_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hle_sys 2
  · have hsys_le : SiegelFiniteness.latticeSystoleSL g ≤
        ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v₀))‖ :=
      SiegelFiniteness.latticeSystoleSL_le_norm_mulVec g hv₀.1
    rw [spineQuadVal_gramFormSL_eq_norm_sq]
    exact pow_le_pow_left₀ hsys_pos hsys_le 2

/-- Whenever `gramFormSL g ∈ WellRoundedSpine.wellRoundedSpine n` (`n ≥ 1`), `g` belongs to the
Mahler systole-`1` locus `SiegelReductionDomain.unimodularSystoleLocus n 1`. -/
theorem mem_unimodularSystoleLocus_one_of_gramFormSL_mem_wellRoundedSpine {n : ℕ} [NeZero n]
    {g : SL(n, ℝ)} (hg : gramFormSL g ∈ WellRoundedSpine.wellRoundedSpine n) :
    g ∈ SiegelReductionDomain.unimodularSystoleLocus n 1 := by
  rw [SiegelReductionDomain.mem_unimodularSystoleLocus_iff]
  have h1 : (1 : ℝ) ≤ (SiegelFiniteness.latticeSystoleSL g) ^ 2 := by
    rw [← spineArithMin_gramFormSL_eq_latticeSystoleSL_sq]
    exact WellRoundedSpine.one_le_spineArithMin_of_mem_wellRoundedSpine hg
  have hpos : 0 < SiegelFiniteness.latticeSystoleSL g := SiegelFiniteness.latticeSystoleSL_pos g
  nlinarith

/-- **Cross-Chapter Siegel–Voronoi Lift Theorem**: every well-rounded form
`Q ∈ WellRoundedSpine.wellRoundedSpine n` (`n ≥ 1`) is `SL(n, ℤ)`-equivalent to `gramFormSL g` for
an element `g` lying in the compact Mahler–Siegel core
`canonicalSiegelDomain n ∩ unimodularSystoleLocus n 1`. -/
theorem exists_canonicalSiegelDomain_lift_of_mem_wellRoundedSpine {n : ℕ} [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ WellRoundedSpine.wellRoundedSpine n) :
    ∃ (g : SL(n, ℝ)) (γ : SL(n, ℤ)),
      g ∈ SiegelReductionDomain.canonicalSiegelDomain n ∩
          SiegelReductionDomain.unimodularSystoleLocus n 1 ∧
        gramFormSL g = MinimalVectors.quadCongrSLZ γ Q := by
  obtain ⟨g₀, hg₀⟩ := gramFormSL_surjective (wellRoundedSpine_subset_unitDetPosDefCone n hQ)
  obtain ⟨γ, hγ⟩ :=
    (SiegelReductionDomain.isSiegelReductionDomain_canonicalSiegelDomain n).right_slInt_surjective
      g₀
  let g : SL(n, ℝ) := g₀ * ClassicalSiegelSet.slIntToReal n γ
  have hgram : gramFormSL g = MinimalVectors.quadCongrSLZ γ Q := by
    rw [gramFormSL_mul_slIntToReal, hg₀]
  have hg_sp : gramFormSL g ∈ WellRoundedSpine.wellRoundedSpine n := by
    rw [hgram]
    exact (quadCongrSLZ_mem_wellRoundedSpine_iff γ Q).mpr hQ
  exact ⟨g, γ, ⟨hγ, mem_unimodularSystoleLocus_one_of_gramFormSL_mem_wellRoundedSpine hg_sp⟩,
    hgram⟩

end SiegelVoronoiBridge

/-! ### 3. Abstract Ash–Voronoi–Soulé equivariant retraction and homological dichotomy -/

section EquivariantRetraction

/-- A map `R : unitDetPosDefCone n → wellRoundedSpine n` is an **Ash–Voronoi–Soulé well-rounded
retraction** for `SL(n, ℤ)` if it fixes `wellRoundedSpine n` pointwise, commutes with right
`SL(n, ℤ)`-congruence `quadCongrSLZ`, and lands on an `SL(n, ℤ)`-cocompact locus with finite
arithmetic congruence stabilizers. -/
structure IsWellRoundedRetraction (n : ℕ)
    (R : MinimalVectors.unitDetPosDefCone n → WellRoundedSpine.wellRoundedSpine n) : Prop where
  /-- Points already in `wellRoundedSpine n` are fixed pointwise by `R`. -/
  eq_self_of_mem :
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q ∈ MinimalVectors.unitDetPosDefCone n),
      Q ∈ WellRoundedSpine.wellRoundedSpine n → (R ⟨Q, hQ⟩).1 = Q
  /-- Strict `SL(n, ℤ)`-equivariance under right congruence `quadCongrSLZ`. -/
  equivariant :
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q ∈ MinimalVectors.unitDetPosDefCone n)
      (γ : SL(n, ℤ)),
      (R ⟨MinimalVectors.quadCongrSLZ γ Q,
        MinimalVectors.quadCongrSLZ_mem_unitDetPosDefCone γ hQ⟩).1 =
        MinimalVectors.quadCongrSLZ γ (R ⟨Q, hQ⟩).1
  /-- Existence of a compact fundamental set inside `wellRoundedSpine n`. -/
  cocompact_target :
    ∃ K : Set (Matrix (Fin n) (Fin n) ℝ),
      IsCompact K ∧ K ⊆ WellRoundedSpine.wellRoundedSpine n ∧
        ∀ Q ∈ WellRoundedSpine.wellRoundedSpine n,
          ∃ γ : SL(n, ℤ), MinimalVectors.quadCongrSLZ γ Q ∈ K
  /-- Every point of `wellRoundedSpine n` has finite congruence stabilizer in `SL(n, ℤ)`. -/
  finite_stabilizer :
    ∀ Q ∈ WellRoundedSpine.wellRoundedSpine n,
      {γ : SL(n, ℤ) | MinimalVectors.quadCongrSLZ γ Q = Q}.Finite

/-- **Canonical Ash–Voronoi–Soulé Retraction Theorem**: `WellRoundedSpine.souleAshRetract n`
satisfies `IsWellRoundedRetraction n` in every dimension `n : ℕ`. -/
theorem isWellRoundedRetraction_souleAshRetract (n : ℕ) :
    IsWellRoundedRetraction n (WellRoundedSpine.souleAshRetract n) where
  eq_self_of_mem _ hQ hmem := WellRoundedSpine.souleAshRetract_eq_self_of_mem n hQ hmem
  equivariant _ hQ γ := WellRoundedSpine.souleAshRetract_conj_sl n hQ γ
  cocompact_target := WellRoundedSpine.exists_compact_fundamental_set_wellRoundedSpine n
  finite_stabilizer _ hQ := finite_stabilizer_of_mem_wellRoundedSpine hQ

/-- Explicit dimension-`0` witness for `IsWellRoundedRetraction 0`. -/
theorem isWellRoundedRetraction_souleAshRetract_zero :
    IsWellRoundedRetraction 0 (WellRoundedSpine.souleAshRetract 0) :=
  isWellRoundedRetraction_souleAshRetract 0

/-- Explicit dimension-`1` witness for `IsWellRoundedRetraction 1`. -/
theorem isWellRoundedRetraction_souleAshRetract_one :
    IsWellRoundedRetraction 1 (WellRoundedSpine.souleAshRetract 1) :=
  isWellRoundedRetraction_souleAshRetract 1

/-- Explicit dimension-`2` witness for `IsWellRoundedRetraction 2`. -/
theorem isWellRoundedRetraction_souleAshRetract_two :
    IsWellRoundedRetraction 2 (WellRoundedSpine.souleAshRetract 2) :=
  isWellRoundedRetraction_souleAshRetract 2

/-- Non-vacuity of `IsWellRoundedRetraction 2`: the constant map collapsing `unitDetPosDefCone 2`
to `1` fails `IsWellRoundedRetraction 2` because `hexSpine2 ∈ wellRoundedSpine 2` satisfies
`hexSpine2 ≠ 1`. -/
theorem not_isWellRoundedRetraction_const_one_two :
    ¬ IsWellRoundedRetraction 2
      (fun _ ↦ ⟨1, WellRoundedSpine.one_mem_wellRoundedSpine 2⟩) := by
  intro hR
  have hmem : WellRoundedSpine.hexSpine2 ∈ WellRoundedSpine.wellRoundedSpine 2 :=
    WellRoundedSpine.hexSpine2_mem_wellRoundedSpine.1
  have hcone : WellRoundedSpine.hexSpine2 ∈ MinimalVectors.unitDetPosDefCone 2 :=
    wellRoundedSpine_subset_unitDetPosDefCone 2 hmem
  have heq := hR.eq_self_of_mem WellRoundedSpine.hexSpine2 hcone hmem
  exact WellRoundedSpine.hexSpine2_mem_wellRoundedSpine.2 heq.symm

/-- **Global Finite Generation and Low-Degree Integral Homology/Cohomology Finiteness**: for every
`n : ℕ` and `q ≤ 1`, `SL(n, ℤ)` is finitely generated and both `H_q(SL(n, ℤ); ℤ)` and
`H^q(SL(n, ℤ); ℤ)` are finitely generated `ℤ`-modules. -/
theorem slInt_finitelyGenerated_and_lowDegree_homology_finite (n : ℕ) {q : ℕ} (hq : q ≤ 1) :
    Group.FG SL(n, ℤ) ∧
      Module.Finite ℤ (groupHomology (Rep.trivial ℤ SL(n, ℤ) ℤ) q) ∧
      Module.Finite ℤ (groupCohomology (Rep.trivial ℤ SL(n, ℤ) ℤ) q) :=
  ⟨SteinbergTransvections.fg_specialLinearGroup_int n,
    SteinbergTransvections.module_finite_groupHomology_sl_low_degree n hq,
    SteinbergTransvections.module_finite_groupCohomology_sl_low_degree n hq⟩

/-- **All-Degree Integral Homology and Cohomology Finiteness (`n ≤ 2`)**: for every `n ≤ 2` and
every degree `q : ℕ`, both `H_q(SL(n, ℤ); ℤ)` and `H^q(SL(n, ℤ); ℤ)` are finitely generated
`ℤ`-modules via the equivariant well-rounded spine resolution. -/
theorem slInt_allDegree_homology_and_cohomology_finite_le_two {n : ℕ} (hn : n ≤ 2) (q : ℕ) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ SL(n, ℤ) ℤ) q) ∧
      Module.Finite ℤ (groupCohomology (Rep.trivial ℤ SL(n, ℤ) ℤ) q) :=
  ⟨ArithmeticGroupHomology.module_finite_groupHomology_sl_le_two hn q,
    ArithmeticGroupHomology.module_finite_groupCohomology_sl_le_two hn q⟩

/-- **Rank Dichotomy for `H_1(SL(n, ℤ); ℤ)` and `SL(n, ℤ)ᵃᵇ`**: in rank `n = 2`,
`SL(2, ℤ)ᵃᵇ` and `H_1(SL(2, ℤ); ℤ)` are finite of order `12`, whereas for every `n ≥ 3`
Steinberg's commutator relation forces `[SL(n, ℤ), SL(n, ℤ)] = ⊤` and vanishing `H_1` and `H^1`. -/
theorem slInt_abelianization_dichotomy :
    (Nat.card (Group.Abelianization SL(2, ℤ)) = 12 ∧
      Nat.card (groupHomology (Rep.trivial ℤ SL(2, ℤ) ℤ) 1) = 12) ∧
    ∀ ⦃n : ℕ⦄, 3 ≤ n →
      commutator SL(n, ℤ) = ⊤ ∧
        Subsingleton (Group.Abelianization SL(n, ℤ)) ∧
        Subsingleton (groupHomology (Rep.trivial ℤ SL(n, ℤ) ℤ) 1) ∧
        Subsingleton (groupCohomology (Rep.trivial ℤ SL(n, ℤ) ℤ) 1) :=
  ⟨⟨ArithmeticGroupHomology.card_abelianization_sl2,
      ArithmeticGroupHomology.card_groupHomology_one_sl2⟩,
    fun _ hn ↦
      ⟨SteinbergTransvections.commutator_sl_eq_top hn,
        SteinbergTransvections.subsingleton_abelianization_sl hn,
        SteinbergTransvections.subsingleton_groupHomology_one_sl hn,
        SteinbergTransvections.subsingleton_groupCohomology_one_sl hn⟩⟩

/-- **Serre / Borel–Serre Spine Finiteness and Cohomological Dimension Principle**: any
torsion-free group `G` admitting a `d`-dimensional `EquivariantFiniteSpine G d` has finitely
generated integral homology and cohomology in all degrees `q : ℕ`, and vanishing integral homology
and cohomology in all degrees `q > d`. -/
theorem torsionFree_spine_cohomological_dimension_bound {G : Type} [Group G] [IsMulTorsionFree G]
    {d : ℕ} (S : EquivariantSpineHomology.EquivariantFiniteSpine G d) :
    (∀ q : ℕ, Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) q) ∧
      Module.Finite ℤ (groupCohomology (Rep.trivial ℤ G ℤ) q)) ∧
    (∀ ⦃q : ℕ⦄, d < q →
      Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) q) ∧
        Subsingleton (groupCohomology (Rep.trivial ℤ G ℤ) q)) :=
  ⟨fun q ↦
      ⟨EquivariantSpineHomology.module_finite_groupHomology_of_finiteSpine S q,
        EquivariantSpineHomology.module_finite_groupCohomology_of_finiteSpine S q⟩,
    fun _ hq ↦
      ⟨EquivariantSpineHomology.subsingleton_groupHomology_of_finiteSpine_of_isMulTorsionFree S hq,
        EquivariantSpineHomology.subsingleton_groupCohomology_of_finiteSpine_of_isMulTorsionFree
          S hq⟩⟩

end EquivariantRetraction

/-! ### 4. Rank-`2` spine witnesses, Wall–Serre Euler characteristic, and sharpness -/

section WitnessesAndSharpness

/-- **Rank-`2` Well-Rounded Spine Vertex Witnesses**: `(1 : Matrix (Fin 2) (Fin 2) ℝ)` and
`WellRoundedSpine.hexSpine2` are distinct points of `wellRoundedSpine 2` with arithmetic minima `1`
and `2 / √3`. -/
theorem sl2_wellRoundedSpine_vertices :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ WellRoundedSpine.wellRoundedSpine 2 ∧
      WellRoundedSpine.hexSpine2 ∈ WellRoundedSpine.wellRoundedSpine 2 ∧
      WellRoundedSpine.hexSpine2 ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      VoronoiRetract.spineArithMin (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      VoronoiRetract.spineArithMin WellRoundedSpine.hexSpine2 = 2 / Real.sqrt 3 :=
  ⟨WellRoundedSpine.one_mem_wellRoundedSpine 2,
    WellRoundedSpine.hexSpine2_mem_wellRoundedSpine.1,
    WellRoundedSpine.hexSpine2_mem_wellRoundedSpine.2,
    VoronoiRetract.spineArithMin_one 2,
    WellRoundedSpine.spineArithMin_hexSpine2⟩

/-- **Wall–Serre Rational Orbifold Euler Characteristic `-1 / 12` for `SL(2, ℤ)`**: the
equivariant `1`-dimensional spine `sl2WellRoundedSpine` has vertex stabilizer orders `4` and `6`,
edge stabilizer order `2`, and rational orbifold Euler characteristic `-1 / 12`. -/
theorem sl2_spine_stabilizers_and_orbifold_euler_char :
    Nat.card ArithmeticGroupHomology.sl2C4 = 4 ∧
      Nat.card ArithmeticGroupHomology.sl2C6 = 6 ∧
      Nat.card ArithmeticGroupHomology.sl2C2 = 2 ∧
      EquivariantSpineHomology.orbifoldEulerChar
        ArithmeticGroupHomology.sl2WellRoundedSpine = -1 / 12 :=
  ⟨ArithmeticGroupHomology.card_sl2C4,
    ArithmeticGroupHomology.card_sl2C6,
    ArithmeticGroupHomology.card_sl2C2,
    ArithmeticGroupHomology.orbifoldEulerChar_sl2WellRoundedSpine⟩

/-- **Siegel Cusp vs. Well-Rounded Spine Separation**: for every `x > 1`, the hyperbolic cusp
element `hyperbolicCuspSL2 x` lies inside `canonicalSiegelDomain 2` with
`spineArithMin (gramFormSL (hyperbolicCuspSL2 x)) = (x⁻¹) ^ 2 < 1`, so its Gram form lies outside
the cocompact spine `WellRoundedSpine.wellRoundedSpine 2`. -/
theorem hyperbolicCuspSL2_gramForm_notMem_wellRoundedSpine {x : ℝ} (hx : 1 < x) :
    let g := SiegelFiniteness.hyperbolicCuspSL2 x (by linarith)
    g ∈ SiegelReductionDomain.canonicalSiegelDomain 2 ∧
      VoronoiRetract.spineArithMin (gramFormSL g) = (x⁻¹) ^ 2 ∧
      gramFormSL g ∉ WellRoundedSpine.wellRoundedSpine 2 := by
  intro g
  have hx1 : 1 ≤ x := hx.le
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have ht : (1 : ℝ) ≤ 2 / Real.sqrt 3 := by
    have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [one_le_div hsqrt_pos, h4]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hmem : g ∈ SiegelReductionDomain.canonicalSiegelDomain 2 :=
    SiegelFiniteness.hyperbolicCuspSL2_mem_siegelDomain ht (by norm_num) hx1
  have hmin : VoronoiRetract.spineArithMin (gramFormSL g) = (x⁻¹) ^ 2 := by
    rw [spineArithMin_gramFormSL_eq_latticeSystoleSL_sq,
      SiegelFiniteness.latticeSystoleSL_hyperbolicCuspSL2 hx1]
  refine ⟨hmem, hmin, fun hsp ↦ ?_⟩
  have hge := WellRoundedSpine.one_le_spineArithMin_of_mem_wellRoundedSpine hsp
  rw [hmin] at hge
  have hlt1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hinv_nn : 0 ≤ x⁻¹ := inv_nonneg.mpr (by linarith)
  have hsq_lt : (x⁻¹) ^ 2 < 1 := pow_lt_one₀ hinv_nn hlt1 two_ne_zero
  linarith

/-- For every `a > 1`, the stretched unit-determinant form `Matrix.diagonal ![a, a⁻¹]` lies outside
`wellRoundedSpine 2` and is retracted by `souleAshRetract 2` onto `1`. -/
theorem stretchedDiagonal_retract_eq_one {a : ℝ} (ha : 1 < a) :
    Matrix.diagonal ![a, a⁻¹] ∉ WellRoundedSpine.wellRoundedSpine 2 ∧
      (WellRoundedSpine.souleAshRetract 2
        ⟨Matrix.diagonal ![a, a⁻¹], WellRoundedSpine.posDef_and_det_diagonal_pair ha⟩).1 =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨(WellRoundedSpine.notMem_wellRoundedSpine_diagonal_pair ha).2,
    WellRoundedSpine.souleAshRetract_diagonal_pair ha⟩

/-- **Joint Sharpness of Positive-Definiteness and Cocompactness**:
(1) dropping positive-definiteness allows the positive-semidefinite form `degSemidefForm2` to have
an infinite `SL(2, ℤ)`-stabilizer;
(2) dropping finite cell-orbit count (cocompactness) allows the torsion group
`Multiplicative (ℕ →₀ ZMod 2)` to fail finite generation of `H_1(-; ℤ)`. -/
theorem positiveDefiniteness_and_cocompactness_indispensable :
    {γ : SL(2, ℤ) |
      MinimalVectors.quadCongrSLZ γ MinimalVectors.degSemidefForm2 =
        MinimalVectors.degSemidefForm2}.Infinite ∧
      ¬ Module.Finite ℤ
        (groupHomology (Rep.trivial ℤ (Multiplicative (ℕ →₀ ZMod 2)) ℤ) 1) :=
  ⟨MinimalVectors.infinite_stabilizer_degSemidefForm2,
    ArithmeticGroupHomology.not_module_finite_groupHomology_one_infElemTwoGroup⟩

end WitnessesAndSharpness

end Algebra.ArithmeticGroups.WellRoundedRetract
