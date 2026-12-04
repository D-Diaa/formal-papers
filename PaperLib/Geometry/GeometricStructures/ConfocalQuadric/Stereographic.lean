module

public import PaperLib.Geometry.GeometricStructures.ConfocalQuadric.Basic
public import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Complexified Stereographic Projection, Cayley Absolute, and Reflections

This module constructs the complexified stereographic compactification onto the complex projective
unit sphere, characterizes its boundary at infinity via the Cayley absolute, develops complex
Householder reflections via `TauCeti.oneSubVecMulVecGL`, shows equivariance under orthogonal
transformations and complex unit-sphere inversion, and provides non-vacuity and sharpness
witnesses:

1. **Stereographic compactification and Cayley absolute**: homogeneous and affine stereographic
   maps (`Geometry.stereoSphereHomog`, `Geometry.stereoSphere`, `Geometry.stereoSphereProj`),
   bijection onto `(ComplexQuadric.unitSphere (n + 1)).projLocus ∩ Geometry.stereoChart n`
   (`Geometry.range_stereoSphereProj`), and identification of the boundary at infinity as the cone
   with vertex `Geometry.northPoleProj n` over `Geometry.cayleyAbsolute n`
   (`Geometry.mem_projLocus_unitSphere_compl_stereoChart_iff`).
2. **Conformal reflections and equivariance**: complex Householder reflections
   (`Geometry.householderGL`) built from `TauCeti.oneSubVecMulVecGL`, orthogonal extensions
   `Geometry.liftOrthogonal` preserving the projective unit sphere, and complex unit-sphere
   inversion `Geometry.sphereInversion` lifting to the projective orthogonal reflection
   `Geometry.sphereInvMatrix` (`Geometry.stereoSphereProj_sphereInversion`).
3. **Non-vacuity and sharpness witnesses**: concrete confocal conic intersection and Ivory witness
   on `ℂ²`, stereographic witness, classification of `cayleyAbsolute 2` as `{[1 : i], [1 : -i]}`,
   and a singular quadric witness showing sharpness of the nonsingularity determinant hypothesis.

## Main declarations

* `Geometry.stereoSphereHomog`, `Geometry.stereoSphere`, `Geometry.stereoSphereProj`,
  `Geometry.stereoChart`, `Geometry.stereoSphereInv`, `Geometry.northPoleProj`,
  `Geometry.cayleyAbsolute`, `Geometry.householderGL`, `Geometry.liftOrthogonal`,
  `Geometry.sphereInversion`, `Geometry.sphereInvMatrix`
* `Geometry.stereoSphereProj_mem_unitSphere`, `Geometry.stereoSphereProj_mem_stereoChart`,
  `Geometry.stereoSphere_mem_unitSphere_affine`, `Geometry.stereoSphereInv_stereoSphereHomog`,
  `Geometry.stereoSphereProj_injective`, `Geometry.range_stereoSphereProj`,
  `Geometry.mem_projLocus_unitSphere_compl_stereoChart_iff`
* `Geometry.householderGL_mem_orthogonalGroup`, `Geometry.householderGL_det`,
  `Geometry.householderGL_sq`, `Geometry.householderGL_mulVec`,
  `Geometry.liftOrthogonal_mem_orthogonalGroup`,
  `Geometry.liftOrthogonal_mulVec_stereoSphereHomog`,
  `Geometry.liftOrthogonal_preserves_unitSphere`, `Geometry.stereoSphereProj_sphereInversion`,
  `Geometry.sphereInvMatrix_mem_orthogonalGroup`, `Geometry.sphereInvMatrix_eq_householder`
* `Geometry.exists_confocal_intersection_and_ivory_witness`,
  `Geometry.exists_stereoSphere_witness`, `Geometry.cayleyAbsolute_fin_two`,
  `Geometry.exists_mem_cayleyAbsolute_fin_two`, `Geometry.exists_singular_quadric_witness`
-/

@[expose] public section

open scoped Matrix LinearAlgebra.Projectivization

namespace Geometry

/-! ### 4. Stereographic projection, Cayley absolute, and conformal reflections -/

section Stereographic

/-- Homogeneous complexified stereographic lift `x ↦ (2 x, x ⬝ᵥ x - 1, x ⬝ᵥ x + 1)` into
`ℂ^{n + 2}`. -/
def stereoSphereHomog {n : ℕ} (x : Fin n → ℂ) : Fin (n + 2) → ℂ :=
  Fin.snoc (Fin.snoc ((2 : ℂ) • x) (x ⬝ᵥ x - 1)) (x ⬝ᵥ x + 1)

/-- Definitional equation for `Geometry.stereoSphereHomog`. -/
theorem stereoSphereHomog_def {n : ℕ} (x : Fin n → ℂ) :
    stereoSphereHomog x = Fin.snoc (Fin.snoc ((2 : ℂ) • x) (x ⬝ᵥ x - 1)) (x ⬝ᵥ x + 1) := rfl

@[simp]
theorem stereoSphereHomog_castSucc_castSucc {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    stereoSphereHomog x i.castSucc.castSucc = 2 * x i := by
  simp [stereoSphereHomog_def]

@[simp]
theorem stereoSphereHomog_castSucc_last {n : ℕ} (x : Fin n → ℂ) :
    stereoSphereHomog x (Fin.last n).castSucc = x ⬝ᵥ x - 1 := by
  simp [stereoSphereHomog_def]

@[simp]
theorem stereoSphereHomog_last {n : ℕ} (x : Fin n → ℂ) :
    stereoSphereHomog x (Fin.last (n + 1)) = x ⬝ᵥ x + 1 := by
  simp [stereoSphereHomog_def]

/-- `stereoSphereHomog x` never vanishes, since its last two coordinates differ by `2`. -/
theorem stereoSphereHomog_ne_zero {n : ℕ} (x : Fin n → ℂ) : stereoSphereHomog x ≠ 0 := by
  intro h
  have h1 := congrFun h (Fin.last (n + 1))
  have h2 := congrFun h (Fin.last n).castSucc
  rw [stereoSphereHomog_last, Pi.zero_apply] at h1
  rw [stereoSphereHomog_castSucc_last, Pi.zero_apply] at h2
  have htwo : (2 : ℂ) = 0 := by linear_combination h1 - h2
  exact two_ne_zero htwo

/-- Affine complexified stereographic map `x ↦ (x ⬝ᵥ x + 1)⁻¹ • (2 x, x ⬝ᵥ x - 1)` on the
complement of the null sphere `x ⬝ᵥ x + 1 = 0`. -/
noncomputable def stereoSphere {n : ℕ} (x : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  (x ⬝ᵥ x + 1)⁻¹ • Fin.snoc ((2 : ℂ) • x) (x ⬝ᵥ x - 1)

/-- Definitional equation for `Geometry.stereoSphere`. -/
theorem stereoSphere_def {n : ℕ} (x : Fin n → ℂ) :
    stereoSphere x = (x ⬝ᵥ x + 1)⁻¹ • Fin.snoc ((2 : ℂ) • x) (x ⬝ᵥ x - 1) := rfl

/-- Projective complexified stereographic map `x ↦ [stereoSphereHomog x] ∈ ℙ^{n + 1}(ℂ)`,
globally defined on all of `ℂ^n`. -/
noncomputable def stereoSphereProj {n : ℕ} (x : Fin n → ℂ) : ℙ ℂ (Fin (n + 2) → ℂ) :=
  Projectivization.mk ℂ (stereoSphereHomog x) (stereoSphereHomog_ne_zero x)

/-- Definitional equation for `Geometry.stereoSphereProj`. -/
theorem stereoSphereProj_def {n : ℕ} (x : Fin n → ℂ) :
    stereoSphereProj x =
      Projectivization.mk ℂ (stereoSphereHomog x) (stereoSphereHomog_ne_zero x) := rfl

/-- The stereographic chart `{[y] ∈ ℙ^{n + 1}(ℂ) | y_{n + 1} - y_n ≠ 0}` away from the north-pole
tangent hyperplane. -/
noncomputable def stereoChart (n : ℕ) : Set (ℙ ℂ (Fin (n + 2) → ℂ)) :=
  {L | L.rep (Fin.last (n + 1)) - L.rep (Fin.last n).castSucc ≠ 0}

/-- Definitional unfolding of `Geometry.stereoChart`. -/
theorem stereoChart_def (n : ℕ) :
    stereoChart n = {L | L.rep (Fin.last (n + 1)) - L.rep (Fin.last n).castSucc ≠ 0} := rfl

/-- Membership in `stereoChart n` tested on any homogeneous representative. -/
@[simp]
theorem mk_mem_stereoChart_iff {n : ℕ} (y : Fin (n + 2) → ℂ) (hy : y ≠ 0) :
    Projectivization.mk ℂ y hy ∈ stereoChart n ↔
      y (Fin.last (n + 1)) - y (Fin.last n).castSucc ≠ 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ y hy
  rw [stereoChart_def, Set.mem_ofPred_eq, ← hc, Units.smul_def, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_sub, mul_ne_zero_iff, and_iff_right c.ne_zero]

/-- Rational inverse of stereographic projection `y ↦ (y_i / (y_{n+1} - y_n))_{i < n}`. -/
noncomputable def stereoSphereInv {n : ℕ} (y : Fin (n + 2) → ℂ) : Fin n → ℂ :=
  fun i ↦ y i.castSucc.castSucc / (y (Fin.last (n + 1)) - y (Fin.last n).castSucc)

/-- Definitional equation for `Geometry.stereoSphereInv`. -/
theorem stereoSphereInv_def {n : ℕ} (y : Fin (n + 2) → ℂ) :
    stereoSphereInv y =
      fun i ↦ y i.castSucc.castSucc / (y (Fin.last (n + 1)) - y (Fin.last n).castSucc) := rfl

/-- The north pole `[0 : ... : 0 : 1 : 1]` in `ℙ^{n + 1}(ℂ)`. -/
noncomputable def northPoleProj (n : ℕ) : ℙ ℂ (Fin (n + 2) → ℂ) :=
  Projectivization.mk ℂ (Fin.snoc (Fin.snoc (0 : Fin n → ℂ) (1 : ℂ)) (1 : ℂ))
    (Function.ne_iff.mpr ⟨Fin.last (n + 1), by simp⟩)

/-- Definitional equation for `Geometry.northPoleProj`. -/
theorem northPoleProj_def (n : ℕ) :
    northPoleProj n = Projectivization.mk ℂ
      (Fin.snoc (Fin.snoc (0 : Fin n → ℂ) (1 : ℂ)) (1 : ℂ))
      (Function.ne_iff.mpr ⟨Fin.last (n + 1), by simp⟩) := rfl

/-- The Cayley absolute `Ω_n = {[u] ∈ ℙ^{n - 1}(ℂ) | ∑ i, u_i^2 = 0}`. -/
noncomputable def cayleyAbsolute (n : ℕ) : Set (ℙ ℂ (Fin n → ℂ)) :=
  TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ ∑ i : Fin n, MvPolynomial.X i ^ 2)

/-- Definitional equation for `Geometry.cayleyAbsolute`. -/
theorem cayleyAbsolute_def (n : ℕ) :
    cayleyAbsolute n =
      TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ ∑ i : Fin n, MvPolynomial.X i ^ 2) := rfl

/-- Membership in `cayleyAbsolute n` for a projective point `[u]`. -/
@[simp]
theorem mem_cayleyAbsolute_mk_iff {n : ℕ} (u : Fin n → ℂ) (hu : u ≠ 0) :
    Projectivization.mk ℂ u hu ∈ cayleyAbsolute n ↔ u ⬝ᵥ u = 0 := by
  have hhom : (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ 2).IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow 2
  rw [cayleyAbsolute_def, TauCeti.complexProjectiveZeroLocus_mk_iff (d := fun _ ↦ 2) (fun _ ↦ hhom)]
  simp [dotProduct, sq]

private theorem eval_unitSphere_homogPoly_eq {n : ℕ} (y : Fin (n + 2) → ℂ) :
    MvPolynomial.eval y (ComplexQuadric.unitSphere (n + 1)).homogPoly =
      (∑ i : Fin n, y i.castSucc.castSucc ^ 2) + y (Fin.last n).castSucc ^ 2 -
        y (Fin.last (n + 1)) ^ 2 := by
  rw [ComplexQuadric.eval_homogPoly, ComplexQuadric.unitSphere_quadPart,
    ComplexQuadric.unitSphere_linPart, ComplexQuadric.unitSphere_constPart, Matrix.one_mulVec,
    zero_dotProduct, mul_zero, add_zero, dotProduct, Fin.sum_univ_castSucc]
  simp only [Function.comp_apply, Fin.castSucc, mul_neg, mul_one, ← sq]
  ring

private theorem eval_unitSphere_snoc_snoc {n : ℕ} (w : Fin n → ℂ) (a b : ℂ) :
    MvPolynomial.eval (Fin.snoc (Fin.snoc w a) b) (ComplexQuadric.unitSphere (n + 1)).homogPoly =
      w ⬝ᵥ w + a ^ 2 - b ^ 2 := by
  rw [eval_unitSphere_homogPoly_eq]
  simp [dotProduct, sq]

/-- `stereoSphereProj x` lies on the projective unit sphere for every `x : Fin n → ℂ`. -/
theorem stereoSphereProj_mem_unitSphere {n : ℕ} (x : Fin n → ℂ) :
    stereoSphereProj x ∈ (ComplexQuadric.unitSphere (n + 1)).projLocus := by
  rw [stereoSphereProj_def, ComplexQuadric.mem_projLocus_mk_iff, stereoSphereHomog_def,
    eval_unitSphere_snoc_snoc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- `stereoSphereProj x` lies in `stereoChart n` for every `x : Fin n → ℂ`. -/
theorem stereoSphereProj_mem_stereoChart {n : ℕ} (x : Fin n → ℂ) :
    stereoSphereProj x ∈ stereoChart n := by
  rw [stereoSphereProj_def, mk_mem_stereoChart_iff, stereoSphereHomog_last,
    stereoSphereHomog_castSucc_last]
  have hdiff : x ⬝ᵥ x + 1 - (x ⬝ᵥ x - 1) = 2 := by ring
  rw [hdiff]
  exact two_ne_zero

/-- Where `x ⬝ᵥ x + 1 ≠ 0`, `stereoSphere x` lies on the affine unit sphere. -/
theorem stereoSphere_mem_unitSphere_affine {n : ℕ} {x : Fin n → ℂ} (hx : x ⬝ᵥ x + 1 ≠ 0) :
    stereoSphere x ∈ (ComplexQuadric.unitSphere (n + 1)).affineLocus := by
  rw [ComplexQuadric.mem_affineLocus_iff, ComplexQuadric.eval_unitSphere, stereoSphere_def,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hdot : Fin.snoc ((2 : ℂ) • x) (x ⬝ᵥ x - 1) ⬝ᵥ Fin.snoc ((2 : ℂ) • x) (x ⬝ᵥ x - 1) =
      (x ⬝ᵥ x + 1) ^ 2 := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ i : Fin n, 2 * x i * (2 * x i)) = 4 * (x ⬝ᵥ x) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring
  rw [hdot]
  field_simp [hx]
  ring

/-- `stereoSphereInv` is a left inverse to `stereoSphereHomog`. -/
@[simp]
theorem stereoSphereInv_stereoSphereHomog {n : ℕ} (x : Fin n → ℂ) :
    stereoSphereInv (stereoSphereHomog x) = x := by
  ext i
  dsimp only [stereoSphereInv]
  rw [stereoSphereHomog_castSucc_castSucc, stereoSphereHomog_last,
    stereoSphereHomog_castSucc_last]
  have hdiff : x ⬝ᵥ x + 1 - (x ⬝ᵥ x - 1) = 2 := by ring
  rw [hdiff]
  ring

/-- The projective stereographic projection `stereoSphereProj` is injective on `Fin n → ℂ`. -/
theorem stereoSphereProj_injective {n : ℕ} :
    Function.Injective (stereoSphereProj (n := n)) := by
  intro x₁ x₂ h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
  have h1 := congrFun hc (Fin.last (n + 1))
  have h2 := congrFun hc (Fin.last n).castSucc
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, stereoSphereHomog_last,
    stereoSphereHomog_castSucc_last] at h1 h2
  have hc1 : (c : ℂ) = 1 := by
    have hdiff : (c : ℂ) * 2 = 2 := by linear_combination h1 - h2
    exact mul_left_cancel₀ two_ne_zero (by simpa using hdiff)
  ext i
  have hi := congrFun hc i.castSucc.castSucc
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hc1, one_mul,
    stereoSphereHomog_castSucc_castSucc] at hi
  exact mul_left_cancel₀ two_ne_zero hi.symm

/-- **Stereographic compactification theorem**: `stereoSphereProj` maps `ℂ^n` bijectively onto
`(ComplexQuadric.unitSphere (n + 1)).projLocus ∩ stereoChart n`. -/
theorem range_stereoSphereProj {n : ℕ} :
    Set.range (stereoSphereProj (n := n)) =
      (ComplexQuadric.unitSphere (n + 1)).projLocus ∩ stereoChart n := by
  ext L
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨stereoSphereProj_mem_unitSphere x, stereoSphereProj_mem_stereoChart x⟩
  · rintro ⟨hmem, hchart⟩
    induction L using Projectivization.ind with | h y hy =>
    rw [ComplexQuadric.mem_projLocus_mk_iff, eval_unitSphere_homogPoly_eq] at hmem
    rw [mk_mem_stereoChart_iff] at hchart
    set d : ℂ := y (Fin.last (n + 1)) - y (Fin.last n).castSucc
    set x : Fin n → ℂ := stereoSphereInv y
    refine ⟨x, ?_⟩
    rw [stereoSphereProj_def, eq_comm, Projectivization.mk_eq_mk_iff']
    refine ⟨d / 2, ?_⟩
    have hxdot : x ⬝ᵥ x = (y (Fin.last (n + 1)) + y (Fin.last n).castSucc) / d := by
      have hsum : (∑ i : Fin n, y i.castSucc.castSucc ^ 2) =
          d * (y (Fin.last (n + 1)) + y (Fin.last n).castSucc) := by
        linear_combination hmem
      simp only [x, stereoSphereInv_def, dotProduct]
      calc
        ∑ i : Fin n, (y i.castSucc.castSucc / d) * (y i.castSucc.castSucc / d) =
            ∑ i : Fin n, (y i.castSucc.castSucc ^ 2) / d ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [div_mul_div_comm, ← sq, ← sq]
        _ = (∑ i : Fin n, y i.castSucc.castSucc ^ 2) / d ^ 2 := by
          rw [Finset.sum_div]
        _ = (y (Fin.last (n + 1)) + y (Fin.last n).castSucc) / d := by
          rw [hsum]
          field_simp [hchart]
    have hdx : d * (x ⬝ᵥ x) = y (Fin.last (n + 1)) + y (Fin.last n).castSucc := by
      rw [hxdot, mul_div_cancel₀ _ hchart]
    ext k
    refine Fin.lastCases ?_ (fun k' ↦ Fin.lastCases ?_ (fun i ↦ ?_) k') k
    · simp only [Pi.smul_apply, smul_eq_mul, stereoSphereHomog_last]
      calc
        d / 2 * (x ⬝ᵥ x + 1) = (d * (x ⬝ᵥ x) + d) / 2 := by ring
        _ = y (Fin.last (n + 1)) := by rw [hdx]; simp only [d]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, stereoSphereHomog_castSucc_last]
      calc
        d / 2 * (x ⬝ᵥ x - 1) = (d * (x ⬝ᵥ x) - d) / 2 := by ring
        _ = y (Fin.last n).castSucc := by rw [hdx]; simp only [d]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, stereoSphereHomog_castSucc_castSucc, x,
        stereoSphereInv_def]
      calc
        d / 2 * (2 * (y i.castSucc.castSucc / d)) =
            (d * (y i.castSucc.castSucc / d)) := by ring
        _ = y i.castSucc.castSucc := mul_div_cancel₀ _ hchart

/-- **Boundary at infinity of stereographic projection**: points of the projective unit sphere
outside `stereoChart n` are precisely points `[u : c : c]` with `u ⬝ᵥ u = 0`, forming the cone
with vertex `northPoleProj n` over `cayleyAbsolute n`. -/
theorem mem_projLocus_unitSphere_compl_stereoChart_iff {n : ℕ} (L : ℙ ℂ (Fin (n + 2) → ℂ)) :
    (L ∈ (ComplexQuadric.unitSphere (n + 1)).projLocus ∧ L ∉ stereoChart n) ↔
      ∃ (u : Fin n → ℂ) (c : ℂ), (u ≠ 0 ∨ c ≠ 0) ∧ u ⬝ᵥ u = 0 ∧
        ∃ hne : (Fin.snoc (Fin.snoc u c) c : Fin (n + 2) → ℂ) ≠ 0,
          L = Projectivization.mk ℂ (Fin.snoc (Fin.snoc u c) c : Fin (n + 2) → ℂ) hne := by
  constructor
  · rintro ⟨hmem, hchart⟩
    induction L using Projectivization.ind with | h y hy =>
    rw [ComplexQuadric.mem_projLocus_mk_iff, eval_unitSphere_homogPoly_eq] at hmem
    rw [mk_mem_stereoChart_iff, not_not, sub_eq_zero] at hchart
    let u : Fin n → ℂ := fun i ↦ y i.castSucc.castSucc
    let c : ℂ := y (Fin.last n).castSucc
    have heq : y = Fin.snoc (Fin.snoc u c) c := by
      ext k
      refine Fin.lastCases ?_ (fun k' ↦ Fin.lastCases ?_ (fun i ↦ ?_) k') k
      · simp [c, hchart]
      · simp [c]
      · simp [u]
    have hne : (Fin.snoc (Fin.snoc u c) c : Fin (n + 2) → ℂ) ≠ 0 := heq ▸ hy
    have huc : u ≠ 0 ∨ c ≠ 0 := by
      by_contra! hzero
      apply hne
      rw [hzero.1, hzero.2]
      ext k
      refine Fin.lastCases (by simp) (fun k' ↦ Fin.lastCases (by simp) (fun i ↦ by simp) k') k
    have hudot : u ⬝ᵥ u = 0 := by
      have hsq : (∑ i : Fin n, y i.castSucc.castSucc ^ 2) = 0 := by
        linear_combination hmem + (y (Fin.last (n + 1)) + y (Fin.last n).castSucc) * hchart
      simpa [u, dotProduct, sq] using hsq
    refine ⟨u, c, huc, hudot, hne, ?_⟩
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ hy hne).2 ⟨1, by simp [heq]⟩
  · rintro ⟨u, c, _, hudot, hne, rfl⟩
    rw [ComplexQuadric.mem_projLocus_mk_iff, eval_unitSphere_snoc_snoc, mk_mem_stereoChart_iff,
      not_not]
    simp [hudot]

/-- Complex Householder reflection `1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v` as a `GL (Fin n) ℂ`
element, constructed via `TauCeti.oneSubVecMulVecGL`. -/
noncomputable def householderGL {n : ℕ} (v : Fin n → ℂ) (hv : v ⬝ᵥ v ≠ 0) : GL (Fin n) ℂ :=
  TauCeti.oneSubVecMulVecGL (1 : ℂˣ) ((2 / (v ⬝ᵥ v)) • v) v (by
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    norm_num)

/-- Underlying matrix of `Geometry.householderGL`. -/
@[simp]
theorem coe_householderGL {n : ℕ} (v : Fin n → ℂ) (hv : v ⬝ᵥ v ≠ 0) :
    (householderGL v hv : Matrix (Fin n) (Fin n) ℂ) =
      1 - Matrix.vecMulVec ((2 / (v ⬝ᵥ v)) • v) v :=
  TauCeti.coe_oneSubVecMulVecGL _ _ _ _

/-- Every complex Householder reflection is symmetric and involutive, hence lies in
`Matrix.orthogonalGroup (Fin n) ℂ`. -/
theorem householderGL_mem_orthogonalGroup {n : ℕ} (v : Fin n → ℂ) (hv : v ⬝ᵥ v ≠ 0) :
    (householderGL v hv : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.orthogonalGroup (Fin n) ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff, coe_householderGL]
  have hsymm : (1 - Matrix.vecMulVec ((2 / (v ⬝ᵥ v)) • v) v)ᵀ =
      1 - Matrix.vecMulVec ((2 / (v ⬝ᵥ v)) • v) v := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_vecMulVec,
      Matrix.vecMulVec_smul, Matrix.smul_vecMulVec]
  rw [hsymm]
  have hdot : v ⬝ᵥ ((2 / (v ⬝ᵥ v)) • v) = 1 + (1 : ℂ) := by
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    norm_num
  simpa using TauCeti.one_sub_vecMulVec_mul_self (1 : ℂ) hdot

/-- Determinant of a complex Householder reflection is `-1`. -/
theorem householderGL_det {n : ℕ} (v : Fin n → ℂ) (hv : v ⬝ᵥ v ≠ 0) :
    (householderGL v hv : Matrix (Fin n) (Fin n) ℂ).det = -1 := by
  rw [coe_householderGL, TauCeti.det_one_sub_vecMulVec, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ hv]
  norm_num

/-- Every complex Householder reflection is an involution in `GL (Fin n) ℂ`. -/
@[simp]
theorem householderGL_sq {n : ℕ} (v : Fin n → ℂ) (hv : v ⬝ᵥ v ≠ 0) :
    householderGL v hv ^ 2 = 1 := by
  apply Units.ext
  rw [pow_two, Units.val_mul, Units.val_one, coe_householderGL]
  have hdot : v ⬝ᵥ ((2 / (v ⬝ᵥ v)) • v) = 1 + (1 : ℂ) := by
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    norm_num
  simpa using TauCeti.one_sub_vecMulVec_mul_self (1 : ℂ) hdot

/-- Action of a complex Householder reflection on a vector `x : Fin n → ℂ`. -/
theorem householderGL_mulVec {n : ℕ} (v : Fin n → ℂ) (hv : v ⬝ᵥ v ≠ 0) (x : Fin n → ℂ) :
    (householderGL v hv : Matrix (Fin n) (Fin n) ℂ) *ᵥ x =
      x - ((2 * (v ⬝ᵥ x)) / (v ⬝ᵥ v)) • v := by
  rw [coe_householderGL, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul]
  congr 2
  ring

/-- Block-diagonal extension of `U : Matrix (Fin n) (Fin n) ℂ` to `Fin (n + 2)` acting as the
identity on the last two coordinates. -/
def liftOrthogonal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
  Matrix.of fun (i j : Fin (n + 2)) ↦
    if hi : (i : ℕ) < n then
      if hj : (j : ℕ) < n then U ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if i = j then 1 else 0

/-- Definitional equation for `Geometry.liftOrthogonal`. -/
theorem liftOrthogonal_def {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    liftOrthogonal U = Matrix.of fun (i j : Fin (n + 2)) ↦
      if hi : (i : ℕ) < n then
        if hj : (j : ℕ) < n then U ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if i = j then 1 else 0 := rfl

@[simp]
theorem liftOrthogonal_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (i j : Fin (n + 2)) :
    liftOrthogonal U i j =
      if hi : (i : ℕ) < n then
        if hj : (j : ℕ) < n then U ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if i = j then 1 else 0 := rfl

@[simp]
theorem liftOrthogonal_transpose {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    (liftOrthogonal U)ᵀ = liftOrthogonal Uᵀ := by
  ext i j
  rw [Matrix.transpose_apply, liftOrthogonal_apply, liftOrthogonal_apply]
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n
  · simp only [hi, hj, ↓reduceDIte, Matrix.transpose_apply]
  · simp only [hi, hj, ↓reduceDIte]
    split_ifs with hij
    · exact absurd (hij ▸ hi) hj
    · rfl
  · simp only [hi, hj, ↓reduceDIte]
    split_ifs with hij
    · exact absurd (hij ▸ hj) hi
    · rfl
  · simp only [hi, hj, ↓reduceDIte, eq_comm]

@[simp]
theorem liftOrthogonal_one (n : ℕ) :
    liftOrthogonal (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  rw [liftOrthogonal_apply, Matrix.one_apply]
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n
  · simp only [hi, hj, ↓reduceDIte, Matrix.one_apply, Fin.ext_iff]
  · simp only [hi, hj, ↓reduceDIte]
    split_ifs with hij
    · exact absurd (hij ▸ hi) hj
    · rfl
  · simp only [hi, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]

@[simp]
theorem liftOrthogonal_mulVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ)
    (a b : ℂ) :
    liftOrthogonal U *ᵥ Fin.snoc (Fin.snoc x a) b =
      Fin.snoc (Fin.snoc (U *ᵥ x) a) b := by
  ext k
  refine Fin.lastCases ?_ (fun k' ↦ Fin.lastCases ?_ (fun i ↦ ?_) k') k
  · simp only [Matrix.mulVec, dotProduct, Fin.snoc_last]
    rw [Finset.sum_eq_single (Fin.last (n + 1))]
    · simp
    · intro j _ hj
      simp [liftOrthogonal_apply, hj.symm]
    · simp
  · simp only [Matrix.mulVec, dotProduct, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Finset.sum_eq_single (Fin.last n).castSucc]
    · simp
    · intro j _ hj
      have hne : (Fin.last n).castSucc ≠ j := hj.symm
      simp [liftOrthogonal_apply, hne]
    · simp
  · simp only [Matrix.mulVec, dotProduct, Fin.snoc_castSucc]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp [liftOrthogonal_apply]

@[simp]
theorem liftOrthogonal_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    liftOrthogonal U * liftOrthogonal V = liftOrthogonal (U * V) := by
  ext i j
  let y : Fin (n + 2) → ℂ := Pi.single j 1
  have hy : y = Fin.snoc (Fin.snoc (fun k : Fin n ↦ y k.castSucc.castSucc)
      (y (Fin.last n).castSucc)) (y (Fin.last (n + 1))) := by
    ext k
    refine Fin.lastCases (by simp) (fun k' ↦ Fin.lastCases (by simp) (fun l ↦ by simp) k') k
  have hmv : (liftOrthogonal U * liftOrthogonal V) *ᵥ y = liftOrthogonal (U * V) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec]
    conv_lhs => rw [hy]
    conv_rhs => rw [hy]
    simp [Matrix.mulVec_mulVec]
  simpa [y] using congrFun hmv i

/-- Extension of `U ∈ Matrix.orthogonalGroup (Fin n) ℂ` lies in
`Matrix.orthogonalGroup (Fin (n + 2)) ℂ`. -/
theorem liftOrthogonal_mem_orthogonalGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℂ) :
    liftOrthogonal U ∈ Matrix.orthogonalGroup (Fin (n + 2)) ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff, liftOrthogonal_transpose, liftOrthogonal_mul,
    (Matrix.mem_orthogonalGroup_iff _ _).1 hU, liftOrthogonal_one]

/-- `liftOrthogonal U` acts equivariantly on `stereoSphereHomog` for any
`U ∈ Matrix.orthogonalGroup (Fin n) ℂ`. -/
theorem liftOrthogonal_mulVec_stereoSphereHomog {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℂ) (x : Fin n → ℂ) :
    liftOrthogonal U *ᵥ stereoSphereHomog x = stereoSphereHomog (U *ᵥ x) := by
  have hdot := Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hU x x
  rw [stereoSphereHomog_def, liftOrthogonal_mulVec, stereoSphereHomog_def, hdot]
  congr 1
  congr 1
  rw [Matrix.mulVec_smul]

/-- `liftOrthogonal U` preserves the projective unit sphere `(unitSphere (n + 1)).projLocus` for
every `U ∈ Matrix.orthogonalGroup (Fin n) ℂ`. -/
theorem liftOrthogonal_preserves_unitSphere {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℂ) (y : Fin (n + 2) → ℂ) (hy : y ≠ 0)
    (hy' : liftOrthogonal U *ᵥ y ≠ 0) :
    Projectivization.mk ℂ (liftOrthogonal U *ᵥ y) hy' ∈
        (ComplexQuadric.unitSphere (n + 1)).projLocus ↔
      Projectivization.mk ℂ y hy ∈ (ComplexQuadric.unitSphere (n + 1)).projLocus := by
  let x : Fin n → ℂ := fun i ↦ y i.castSucc.castSucc
  have hdecomp : y = Fin.snoc (Fin.snoc x (y (Fin.last n).castSucc)) (y (Fin.last (n + 1))) := by
    ext k
    refine Fin.lastCases (by simp) (fun k' ↦ Fin.lastCases (by simp) (fun i ↦ by simp [x]) k') k
  have hmv : liftOrthogonal U *ᵥ y =
      Fin.snoc (Fin.snoc (U *ᵥ x) (y (Fin.last n).castSucc)) (y (Fin.last (n + 1))) := by
    conv_lhs => rw [hdecomp]
    exact liftOrthogonal_mulVec U x _ _
  have hdot : (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x :=
    Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hU x x
  rw [ComplexQuadric.mem_projLocus_mk_iff, ComplexQuadric.mem_projLocus_mk_iff, hmv]
  conv_rhs => rw [hdecomp]
  rw [eval_unitSphere_snoc_snoc, eval_unitSphere_snoc_snoc, hdot]

/-- Complex unit-sphere inversion `x ↦ (x ⬝ᵥ x)⁻¹ • x`. -/
noncomputable def sphereInversion {n : ℕ} (x : Fin n → ℂ) : Fin n → ℂ :=
  (x ⬝ᵥ x)⁻¹ • x

/-- Definitional equation for `Geometry.sphereInversion`. -/
theorem sphereInversion_def {n : ℕ} (x : Fin n → ℂ) :
    sphereInversion x = (x ⬝ᵥ x)⁻¹ • x := rfl

/-- Projective sign-flip matrix `diag(1, ..., 1, -1, 1)` on `ℂ^{n + 2}` representing complex
unit-sphere inversion on the projective unit sphere. -/
def sphereInvMatrix (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
  Matrix.diagonal (Fin.snoc (Fin.snoc (1 : Fin n → ℂ) (-1)) 1)

/-- Definitional equation for `Geometry.sphereInvMatrix`. -/
theorem sphereInvMatrix_def (n : ℕ) :
    sphereInvMatrix n = Matrix.diagonal (Fin.snoc (Fin.snoc (1 : Fin n → ℂ) (-1)) 1) := rfl

/-- `sphereInvMatrix n` belongs to `Matrix.orthogonalGroup (Fin (n + 2)) ℂ`. -/
theorem sphereInvMatrix_mem_orthogonalGroup (n : ℕ) :
    sphereInvMatrix n ∈ Matrix.orthogonalGroup (Fin (n + 2)) ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff, sphereInvMatrix_def, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext k
  refine Fin.lastCases (by simp) (fun k' ↦ Fin.lastCases (by simp) (fun i ↦ by simp) k') k

/-- `sphereInvMatrix n` coincides with the Householder reflection along the `n`-th coordinate
vector `e_n`. -/
theorem sphereInvMatrix_eq_householder (n : ℕ) :
    sphereInvMatrix n =
      (householderGL (Pi.single (Fin.last n).castSucc (1 : ℂ)) (by simp) :
        Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) := by
  let e : Fin (n + 2) := (Fin.last n).castSucc
  have hv (k : Fin (n + 2)) :
      (Fin.snoc (Fin.snoc (1 : Fin n → ℂ) (-1)) 1 : Fin (n + 2) → ℂ) k =
        if k = e then -1 else 1 := by
    refine Fin.lastCases (by simp [e, Fin.ext_iff])
      (fun k' ↦ Fin.lastCases (by simp [e]) (fun i ↦ ?_) k') k
    simp [e, Fin.ext_iff, Nat.ne_of_lt i.isLt]
  have hdot : (Pi.single e (1 : ℂ) : Fin (n + 2) → ℂ) ⬝ᵥ Pi.single e (1 : ℂ) = 1 := by simp
  rw [sphereInvMatrix_def, coe_householderGL]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, hv i,
    hdot, div_one, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.single_apply]
  by_cases hi : i = e
  · subst hi
    by_cases hj : j = e
    · simp [e, hj]
      norm_num
    · have hje : (Fin.last n).castSucc ≠ j := fun h ↦ hj h.symm
      simp [e, hj, hje]
  · by_cases hj : j = e
    · simp [e, hi, hj]
    · simp [e, hi, hj]

/-- Complex unit-sphere inversion lifts under `stereoSphereProj` to the projective orthogonal
reflection `sphereInvMatrix n`. -/
theorem stereoSphereProj_sphereInversion {n : ℕ} {x : Fin n → ℂ} (hx : x ⬝ᵥ x ≠ 0)
    (hy : sphereInvMatrix n *ᵥ stereoSphereHomog x ≠ 0) :
    Projectivization.mk ℂ (sphereInvMatrix n *ᵥ stereoSphereHomog x) hy =
      stereoSphereProj (sphereInversion x) := by
  rw [stereoSphereProj_def, Projectivization.mk_eq_mk_iff']
  refine ⟨x ⬝ᵥ x, ?_⟩
  have hinv_dot : sphereInversion x ⬝ᵥ sphereInversion x = (x ⬝ᵥ x)⁻¹ := by
    rw [sphereInversion_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp [hx]
  ext k
  rw [sphereInvMatrix_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  refine Fin.lastCases ?_ (fun k' ↦ Fin.lastCases ?_ (fun i ↦ ?_) k') k
  · simp only [Fin.snoc_last, one_mul, stereoSphereHomog_last, hinv_dot]
    field_simp [hx]
    ring
  · simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_one_mul, stereoSphereHomog_castSucc_last,
      hinv_dot]
    field_simp [hx]
    ring
  · simp only [Fin.snoc_castSucc, Pi.one_apply, one_mul, stereoSphereHomog_castSucc_castSucc,
      sphereInversion_def, Pi.smul_apply, smul_eq_mul]
    field_simp [hx]

end Stereographic

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete confocal ellipse/hyperbola intersection, tangent orthogonality, and Ivory
squared-distance invariance witness on `ℂ²`. -/
theorem exists_confocal_intersection_and_ivory_witness :
    ∃ (a d₁ d₂ u v : Fin 2 → ℂ) (t₁ t₂ : ℂ),
      t₁ ≠ t₂ ∧
      (∀ i, d₁ i ^ 2 = a i - t₁) ∧
      (∀ i, d₂ i ^ 2 = a i - t₂) ∧
      (∀ i, d₁ i ≠ 0) ∧
      (∀ i, d₂ i ≠ 0) ∧
      u ∈ (ComplexQuadric.diagConfocal a t₁).affineLocus ∧
      u ∈ (ComplexQuadric.diagConfocal a t₂).affineLocus ∧
      v ∈ (ComplexQuadric.diagConfocal a t₂).affineLocus ∧
      (ComplexQuadric.diagConfocal a t₁).polarLinear u ⬝ᵥ
        (ComplexQuadric.diagConfocal a t₂).polarLinear u = 0 ∧
      (u - v) ⬝ᵥ (u - v) =
        (diagIvoryMap d₁ d₂ u - diagIvoryMap d₂ d₁ v) ⬝ᵥ
          (diagIvoryMap d₁ d₂ u - diagIvoryMap d₂ d₁ v) := by
  let a : Fin 2 → ℂ := ![144, 169]
  let d₁ : Fin 2 → ℂ := ![12, 13]
  let d₂ : Fin 2 → ℂ := ![3 * Complex.I, 4]
  let u : Fin 2 → ℂ := ![36 / 5, 52 / 5]
  let v : Fin 2 → ℂ := ![0, 4]
  let t₁ : ℂ := 0
  let t₂ : ℂ := 153
  have ht : t₁ ≠ t₂ := by norm_num [t₁, t₂]
  have hd₁ : ∀ i, d₁ i ^ 2 = a i - t₁ := fun i ↦ by
    fin_cases i <;> simp [a, d₁, t₁] <;> norm_num
  have hd₂ : ∀ i, d₂ i ^ 2 = a i - t₂ := fun i ↦ by
    fin_cases i
    · simp only [a, d₂, t₂]
      calc
        (3 * Complex.I) ^ 2 = 9 * Complex.I ^ 2 := by ring
        _ = 144 - 153 := by rw [Complex.I_sq]; norm_num
    · simp [a, d₂, t₂]; norm_num
  have hnz₁ : ∀ i, d₁ i ≠ 0 := fun i ↦ by fin_cases i <;> simp [d₁]
  have hnz₂ : ∀ i, d₂ i ≠ 0 := fun i ↦ by
    fin_cases i
    · simp [d₂, Complex.I_ne_zero]
    · simp [d₂]
  have ha₁ : ∀ i, a i - t₁ ≠ 0 := fun i h ↦ hnz₁ i (by
    have hs := hd₁ i
    rw [h] at hs
    exact sq_eq_zero_iff.mp hs)
  have ha₂ : ∀ i, a i - t₂ ≠ 0 := fun i h ↦ hnz₂ i (by
    have hs := hd₂ i
    rw [h] at hs
    exact sq_eq_zero_iff.mp hs)
  have hu₁ : u ∈ (ComplexQuadric.diagConfocal a t₁).affineLocus := by
    rw [ComplexQuadric.mem_affineLocus_iff, ComplexQuadric.eval_diagConfocal a t₁ ha₁ u,
      Fin.sum_univ_two]
    norm_num [a, u, t₁]
  have hu₂ : u ∈ (ComplexQuadric.diagConfocal a t₂).affineLocus := by
    rw [ComplexQuadric.mem_affineLocus_iff, ComplexQuadric.eval_diagConfocal a t₂ ha₂ u,
      Fin.sum_univ_two]
    norm_num [a, u, t₂]
  have hv₂ : v ∈ (ComplexQuadric.diagConfocal a t₂).affineLocus := by
    rw [ComplexQuadric.mem_affineLocus_iff, ComplexQuadric.eval_diagConfocal a t₂ ha₂ v,
      Fin.sum_univ_two]
    norm_num [a, v, t₂]
  have hdet₁ : (Matrix.diagonal a - t₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.det_diagonal,
      Fin.prod_univ_two]
    simpa [smul_eq_mul] using mul_ne_zero (ha₁ 0) (ha₁ 1)
  have hdet₂ : (Matrix.diagonal a - t₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.det_diagonal,
      Fin.prod_univ_two]
    simpa [smul_eq_mul] using mul_ne_zero (ha₂ 0) (ha₂ 1)
  refine ⟨a, d₁, d₂, u, v, t₁, t₂, ht, hd₁, hd₂, hnz₁, hnz₂, hu₁, hu₂, hv₂, ?_, ?_⟩
  · exact confocal_orthogonal_of_mem_inter (Matrix.isSymm_diagonal a) ht hdet₁ hdet₂ hu₁ hu₂
  · exact diagIvory_theorem hd₁ hd₂ hnz₁ hnz₂ hu₁ hv₂

/-- Concrete stereographic compactification witness at `x = ![1, 2] : Fin 2 → ℂ`. -/
theorem exists_stereoSphere_witness :
    ∃ x : Fin 2 → ℂ,
      stereoSphereProj x ∈ (ComplexQuadric.unitSphere 3).projLocus ∩ stereoChart 2 ∧
      stereoSphere x ∈ (ComplexQuadric.unitSphere 3).affineLocus ∧
      stereoSphere x = ![1 / 3, 2 / 3, 2 / 3] ∧
      stereoSphereInv (stereoSphereHomog x) = x := by
  let x : Fin 2 → ℂ := ![1, 2]
  have hx : x ⬝ᵥ x + 1 ≠ 0 := by
    simp only [x, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨x, ⟨stereoSphereProj_mem_unitSphere x, stereoSphereProj_mem_stereoChart x⟩,
    stereoSphere_mem_unitSphere_affine hx, ?_, stereoSphereInv_stereoSphereHomog x⟩
  ext i
  fin_cases i <;> simp [x, stereoSphere_def, dotProduct] <;> norm_num

/-- In dimension `2`, the Cayley absolute `cayleyAbsolute 2` consists precisely of the two
circular points `[1 : i]` and `[1 : -i]`. -/
theorem cayleyAbsolute_fin_two (L : ℙ ℂ (Fin 2 → ℂ)) :
    L ∈ cayleyAbsolute 2 ↔
      L = Projectivization.mk ℂ ![1, Complex.I] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩) ∨
      L = Projectivization.mk ℂ ![1, -Complex.I] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩) := by
  induction L using Projectivization.ind with | h v hv =>
  rw [mem_cayleyAbsolute_mk_iff]
  have hfac : v ⬝ᵥ v = (v 1 - Complex.I * v 0) * (v 1 + Complex.I * v 0) := by
    rw [dotProduct, Fin.sum_univ_two]
    calc
      v 0 * v 0 + v 1 * v 1 = v 1 ^ 2 - Complex.I ^ 2 * v 0 ^ 2 := by
        rw [Complex.I_sq]; ring
      _ = (v 1 - Complex.I * v 0) * (v 1 + Complex.I * v 0) := by ring
  constructor
  · intro hdot
    rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hdot
    have hv0 : v 0 ≠ 0 := by
      intro h0
      rcases hdot with h | h <;> apply hv <;> ext i <;> fin_cases i <;> simp_all
    rcases hdot with h | h
    · left
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i <;> simp [h]
      ring
    · right
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i <;> simp [h]
      ring
  · rintro (h | h)
    · rw [Projectivization.mk_eq_mk_iff'] at h
      obtain ⟨c, hc⟩ := h
      have hv0 : v 0 = c := by simpa using (congrFun hc 0).symm
      have hv1 : v 1 = c * Complex.I := by simpa using (congrFun hc 1).symm
      rw [dotProduct, Fin.sum_univ_two, hv0, hv1]
      calc
        c * c + c * Complex.I * (c * Complex.I) = c ^ 2 * (1 + Complex.I ^ 2) := by ring
        _ = 0 := by rw [Complex.I_sq]; ring
    · rw [Projectivization.mk_eq_mk_iff'] at h
      obtain ⟨c, hc⟩ := h
      have hv0 : v 0 = c := by simpa using (congrFun hc 0).symm
      have hv1 : v 1 = -(c * Complex.I) := by simpa using (congrFun hc 1).symm
      rw [dotProduct, Fin.sum_univ_two, hv0, hv1]
      calc
        c * c + -(c * Complex.I) * -(c * Complex.I) = c ^ 2 * (1 + Complex.I ^ 2) := by ring
        _ = 0 := by rw [Complex.I_sq]; ring

/-- The two circular points in `cayleyAbsolute 2` are distinct, showing non-vacuity and exact
two-point cardinality. -/
theorem exists_mem_cayleyAbsolute_fin_two :
    ∃ p q : ℙ ℂ (Fin 2 → ℂ), p ≠ q ∧ p ∈ cayleyAbsolute 2 ∧ q ∈ cayleyAbsolute 2 := by
  refine ⟨Projectivization.mk ℂ ![1, Complex.I] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩),
    Projectivization.mk ℂ ![1, -Complex.I] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩), ?_,
    (cayleyAbsolute_fin_two _).mpr (Or.inl rfl),
    (cayleyAbsolute_fin_two _).mpr (Or.inr rfl)⟩
  intro h
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have hc0 : (c : ℂ) = 1 := by simpa using congrFun hc 0
  have hc1 := congrFun hc 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, hc0,
    one_mul] at hc1
  have htwoI : 2 * Complex.I = 0 := by
    calc
      2 * Complex.I = Complex.I - (-Complex.I) := by ring
      _ = 0 := by rw [hc1]; ring
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero htwoI

/-- **Sharpness witness for the nonsingularity criterion**: for a singular quadric cone
(`Q.homogMatrix.det = 0`), a zero `p` of `Q` can have vanishing polar normal `Q.polarLinear p = 0`.
-/
theorem exists_singular_quadric_witness :
    ∃ (Q : ComplexQuadric 2) (p : Fin 2 → ℂ),
      Q.homogMatrix.det = 0 ∧ Q.eval p = 0 ∧ Q.polarLinear p = 0 := by
  let Q : ComplexQuadric 2 := ⟨Matrix.diagonal ![1, -1], 0, 0, Matrix.isSymm_diagonal _⟩
  have hdet : IsUnit Q.quadPart.det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num [Q]
  refine ⟨Q, 0, ?_, by simp [Q], by simp [Q]⟩
  rw [Q.homogMatrix_det_of_linPart_zero rfl hdet]
  simp [Q]

end Witnesses

end Geometry
