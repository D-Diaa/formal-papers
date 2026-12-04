module

public import PaperLib.Algebra.VectorLattice.Archimedean
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Geometric and Square Means in Vector Lattices

Geometric-mean and square-mean closedness in ordered real vector spaces and real vector lattices
(`VectorLattice`), following Zaanen's first-quadrant and modulus reductions:

1. **Geometric mean closedness**: `VectorLattice.geomMeanSet`, `VectorLattice.IsGeomMeanClosed`,
   `VectorLattice.geomMean`, symmetry, monotonicity, AM-GM inequality, idempotence, positive and
   separate homogeneity, subadditivity, real specialization, and `Prod`/`Pi` instances.
2. **Square mean closedness**: `VectorLattice.sqMeanSet`, `VectorLattice.sqMeanPosSet`,
   `VectorLattice.IsSqMeanClosed`, `VectorLattice.sqMean`, Zaanen's first-quadrant and modulus
   reductions (`isLUB_sqMeanSet_iff_isLUB_sqMeanPosSet`, `isLUB_sqMeanSet_abs_iff`), lattice
   properties, real specialization, and `Prod`/`Pi` instances.

Azouzi–Boulabiar–Buskes Theorem 4.4 (`IsGeomMeanClosed.toIsSqMeanClosed`), geometric mean
biadditivity, and nontrivial separation witnesses live in
`PaperLib.Algebra.VectorLattice.MeanClosure`.

## Main declarations

- `VectorLattice.geomMeanSet`, `VectorLattice.IsGeomMeanClosed`, `VectorLattice.geomMean`,
  `VectorLattice.geomMean_comm`, `VectorLattice.geomMean_smul_left`,
  `VectorLattice.geomMean_add_left_le`, `VectorLattice.geomMean_real`
- `VectorLattice.sqMeanSet`, `VectorLattice.sqMeanPosSet`, `VectorLattice.IsSqMeanClosed`,
  `VectorLattice.sqMean`, `VectorLattice.isLUB_sqMeanSet_iff_isLUB_sqMeanPosSet`,
  `VectorLattice.isLUB_sqMeanSet_abs_iff`, `VectorLattice.sqMean_abs`,
  `VectorLattice.sqMean_real`
-/

@[expose] public section

namespace VectorLattice

private lemma smul_le_smul_right_of_nonneg {F : Type*} [AddCommGroup F] [PartialOrder F]
    [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F] {r s : ℝ} {u : F}
    (hrs : r ≤ s) (hu : 0 ≤ u) : r • u ≤ s • u :=
  sub_nonneg.mp (by rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hrs) hu)

/-! ### Geometric Mean Closed Vector Lattices -/

section GeometricMean

/-- The set `{θ • u + θ⁻¹ • v | θ > 0}` whose half-infimum is the geometric mean. -/
def geomMeanSet {F : Type*} [Add F] [SMul ℝ F] (u v : F) : Set F :=
  {x : F | ∃ θ : ℝ, 0 < θ ∧ x = θ • u + θ⁻¹ • v}

/-- Membership in `VectorLattice.geomMeanSet`. -/
@[simp, grind =]
lemma mem_geomMeanSet_iff {F : Type*} [Add F] [SMul ℝ F] {u v x : F} :
    x ∈ geomMeanSet u v ↔ ∃ θ : ℝ, 0 < θ ∧ x = θ • u + θ⁻¹ • v := Iff.rfl

/-- An ordered real vector space is *geometric mean closed* if `geomMeanSet u v` admits a
greatest lower bound for all `u, v ≥ 0`. -/
class IsGeomMeanClosed (F : Type*) [AddCommGroup F] [PartialOrder F] [Module ℝ F] : Prop where
  /-- Existence of `inf {θ • u + θ⁻¹ • v | θ > 0}` for `0 ≤ u, v`. -/
  exists_isGLB : ∀ ⦃u v : F⦄, 0 ≤ u → 0 ≤ v → ∃ a : F, IsGLB (geomMeanSet u v) a

/-- Unfolding characterization of `VectorLattice.IsGeomMeanClosed`. -/
@[simp, grind =]
theorem isGeomMeanClosed_iff (F : Type*) [AddCommGroup F] [PartialOrder F] [Module ℝ F] :
    IsGeomMeanClosed F ↔ ∀ ⦃u v : F⦄, 0 ≤ u → 0 ≤ v → ∃ a : F, IsGLB (geomMeanSet u v) a :=
  ⟨fun h ↦ h.exists_isGLB, fun h ↦ ⟨h⟩⟩

/-- Existence-guarded lattice geometric mean `u ⊠ v = (2⁻¹) • inf (geomMeanSet u v)`. -/
noncomputable def geomMean {F : Type*} [Add F] [PartialOrder F] [Zero F] [SMul ℝ F]
    (u v : F) : F :=
  ((2 : ℝ)⁻¹) • latticeInf (geomMeanSet u v)

/-- Definitional unfolding of `VectorLattice.geomMean`. -/
lemma geomMean_def {F : Type*} [Add F] [PartialOrder F] [Zero F] [SMul ℝ F] (u v : F) :
    geomMean u v = ((2 : ℝ)⁻¹) • latticeInf (geomMeanSet u v) := rfl

section BasicGeomMean

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

private lemma geomMeanSet_comm (u v : F) : geomMeanSet u v = geomMeanSet v u := by
  ext x
  refine ⟨fun ⟨θ, hθ, hx⟩ ↦ ⟨θ⁻¹, inv_pos.mpr hθ, ?_⟩,
    fun ⟨θ, hθ, hx⟩ ↦ ⟨θ⁻¹, inv_pos.mpr hθ, ?_⟩⟩ <;>
  · rw [inv_inv, hx, add_comm]

variable [PartialOrder F]

/-- Symmetry of the geometric mean: `geomMean u v = geomMean v u`. -/
theorem geomMean_comm (u v : F) : geomMean u v = geomMean v u := by
  rw [geomMean_def, geomMean_def, geomMeanSet_comm]

/-- If `a` is the greatest lower bound of `geomMeanSet u v`, then `geomMean u v = 2⁻¹ • a`. -/
theorem geomMean_eq_of_isGLB {u v a : F} (ha : IsGLB (geomMeanSet u v) a) :
    geomMean u v = ((2 : ℝ)⁻¹) • a := by
  rw [geomMean_def, latticeInf_eq_of_isGLB ha]

/-- In a geometric mean closed space, `2 • geomMean u v` is the GLB of `geomMeanSet u v`. -/
theorem isGLB_geomMeanSet_two_smul_geomMean [IsGeomMeanClosed F] {u v : F}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : IsGLB (geomMeanSet u v) ((2 : ℝ) • geomMean u v) := by
  rw [geomMean_def, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  exact isGLB_latticeInf (IsGeomMeanClosed.exists_isGLB hu hv)

/-- Upper bound `geomMean u v ≤ 2⁻¹ • (θ • u + θ⁻¹ • v)` for every `θ > 0`. -/
theorem geomMean_le_half_smul_add [PosSMulMono ℝ F] [IsGeomMeanClosed F] {u v : F}
    (hu : 0 ≤ u) (hv : 0 ≤ v) {θ : ℝ} (hθ : 0 < θ) :
    geomMean u v ≤ ((2 : ℝ)⁻¹) • (θ • u + θ⁻¹ • v) := by
  rw [geomMean_def]
  exact smul_le_smul_of_nonneg_left
    (latticeInf_le (IsGeomMeanClosed.exists_isGLB hu hv) ⟨θ, hθ, rfl⟩) (by norm_num)

/-- Arithmetic-geometric mean inequality `geomMean u v ≤ 2⁻¹ • (u + v)`. -/
theorem geomMean_le_avg [PosSMulMono ℝ F] [IsGeomMeanClosed F] {u v : F}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : geomMean u v ≤ ((2 : ℝ)⁻¹) • (u + v) := by
  simpa using geomMean_le_half_smul_add hu hv zero_lt_one

end BasicGeomMean

section OrderedGeomMean

variable {F : Type*} [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

/-- Nonnegativity of the geometric mean on the positive cone. -/
theorem geomMean_nonneg [IsGeomMeanClosed F] {u v : F} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ geomMean u v := by
  rw [geomMean_def]
  refine smul_nonneg (by norm_num) (latticeInf_nonneg (IsGeomMeanClosed.exists_isGLB hu hv) ?_)
  rintro _ ⟨θ, hθ, rfl⟩
  exact add_nonneg (smul_nonneg hθ.le hu) (smul_nonneg (inv_nonneg.mpr hθ.le) hv)

/-- Idempotence of the geometric mean on the positive cone: `geomMean u u = u`. -/
theorem geomMean_self {u : F} (hu : 0 ≤ u) : geomMean u u = u := by
  have hglb : IsGLB (geomMeanSet u u) ((2 : ℝ) • u) := by
    refine ⟨?_, fun b hb ↦ hb ⟨1, zero_lt_one, by rw [one_smul, inv_one, one_smul, ← two_smul ℝ]⟩⟩
    rintro _ ⟨θ, hθ, rfl⟩
    rw [← add_smul]
    have htwo : (2 : ℝ) ≤ θ + θ⁻¹ := by
      have h1 : 2 * θ ≤ θ ^ 2 + 1 := by nlinarith [sq_nonneg (θ - 1)]
      have h2 : (2 * θ) / θ ≤ (θ ^ 2 + 1) / θ := div_le_div_of_nonneg_right h1 hθ.le
      have hL : (2 * θ) / θ = 2 := mul_div_cancel_right₀ 2 hθ.ne'
      have hR : (θ ^ 2 + 1) / θ = θ + θ⁻¹ := by field_simp
      linarith
    exact smul_le_smul_right_of_nonneg htwo hu
  rw [geomMean_eq_of_isGLB hglb, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Monotonicity of the geometric mean on the positive cone. -/
theorem geomMean_mono [IsGeomMeanClosed F] {u₁ u₂ v₁ v₂ : F} (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) : geomMean u₁ v₁ ≤ geomMean u₂ v₂ := by
  have hu₂ := hu₁.trans hu
  have hv₂ := hv₁.trans hv
  have h2 : (2 : ℝ) • geomMean u₁ v₁ ≤ (2 : ℝ) • geomMean u₂ v₂ := by
    refine (isGLB_geomMeanSet_two_smul_geomMean hu₂ hv₂).2 ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact ((isGLB_geomMeanSet_two_smul_geomMean hu₁ hv₁).1 ⟨θ, hθ, rfl⟩).trans
      (add_le_add (smul_le_smul_of_nonneg_left hu hθ.le)
        (smul_le_smul_of_nonneg_left hv (inv_nonneg.mpr hθ.le)))
  exact (OrderIso.smulRight (by norm_num : (0 : ℝ) < 2)).le_iff_le.mp h2

/-- Subadditivity of `geomMean · c` on the positive cone. -/
theorem geomMean_add_left_le [IsGeomMeanClosed F] {a b c : F} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : geomMean (a + b) c ≤ geomMean a c + geomMean b c := by
  have hab : 0 ≤ a + b := add_nonneg ha hb
  have hpair : ∀ {α β : ℝ}, 0 < α → 0 < β →
      (2 : ℝ) • geomMean (a + b) c ≤ (α • a + α⁻¹ • c) + (β • b + β⁻¹ • c) := by
    intro α β hα hβ
    set γ : ℝ := min α β
    have hγ : 0 < γ := lt_min hα hβ
    have hγ_inv : γ⁻¹ ≤ α⁻¹ + β⁻¹ := by
      rcases min_choice α β with hmin | hmin
      · rw [show γ = α from hmin]; exact le_add_of_nonneg_right (inv_pos.mpr hβ).le
      · rw [show γ = β from hmin]; exact le_add_of_nonneg_left (inv_pos.mpr hα).le
    refine ((isGLB_geomMeanSet_two_smul_geomMean hab hc).1 ⟨γ, hγ, rfl⟩).trans ?_
    calc γ • (a + b) + γ⁻¹ • c
        = γ • a + γ • b + γ⁻¹ • c := by rw [smul_add]
      _ ≤ α • a + β • b + (α⁻¹ + β⁻¹) • c :=
          add_le_add
            (add_le_add (smul_le_smul_right_of_nonneg (min_le_left _ _) ha)
              (smul_le_smul_right_of_nonneg (min_le_right _ _) hb))
            (smul_le_smul_right_of_nonneg hγ_inv hc)
      _ = (α • a + α⁻¹ • c) + (β • b + β⁻¹ • c) := by rw [add_smul]; abel
  have h1 : ∀ {β : ℝ}, 0 < β →
      (2 : ℝ) • geomMean (a + b) c - (β • b + β⁻¹ • c) ≤ (2 : ℝ) • geomMean a c := by
    intro β hβ
    refine (isGLB_geomMeanSet_two_smul_geomMean ha hc).2 ?_
    rintro _ ⟨α, hα, rfl⟩
    exact sub_le_iff_le_add.mpr (hpair hα hβ)
  have h2 : (2 : ℝ) • geomMean (a + b) c - (2 : ℝ) • geomMean a c ≤ (2 : ℝ) • geomMean b c := by
    refine (isGLB_geomMeanSet_two_smul_geomMean hb hc).2 ?_
    rintro _ ⟨β, hβ, rfl⟩
    exact sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp (h1 hβ))
  have hsum : (2 : ℝ) • geomMean (a + b) c ≤ (2 : ℝ) • (geomMean a c + geomMean b c) := by
    rw [smul_add]
    exact sub_le_iff_le_add'.mp h2
  exact (OrderIso.smulRight (by norm_num : (0 : ℝ) < 2)).le_iff_le.mp hsum

/-- Positive homogeneity in both arguments simultaneously:
`geomMean (c • u) (c • v) = c • geomMean u v`. -/
theorem geomMean_smul [IsGeomMeanClosed F] {c : ℝ} (hc : 0 ≤ c) {u v : F}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : geomMean (c • u) (c • v) = c • geomMean u v := by
  rcases hc.eq_or_lt with rfl | hpos
  · simpa using geomMean_self (le_refl (0 : F))
  · have hset : geomMeanSet (c • u) (c • v) = (c • ·) '' geomMeanSet u v := by
      ext x
      simp only [mem_geomMeanSet_iff, Set.mem_image]
      constructor
      · rintro ⟨θ, hθ, rfl⟩
        exact ⟨θ • u + θ⁻¹ • v, ⟨θ, hθ, rfl⟩, by rw [smul_add, smul_comm, smul_comm c]⟩
      · rintro ⟨y, ⟨θ, hθ, rfl⟩, rfl⟩
        exact ⟨θ, hθ, by rw [smul_add, smul_comm, smul_comm c]⟩
    have hglb : IsGLB (geomMeanSet (c • u) (c • v)) (c • ((2 : ℝ) • geomMean u v)) := by
      rw [hset]
      exact isGLB_image_smul_of_pos hpos (isGLB_geomMeanSet_two_smul_geomMean hu hv)
    rw [geomMean_eq_of_isGLB hglb, smul_smul, smul_smul,
      show (2 : ℝ)⁻¹ * c * 2 = c by ring]

omit [IsOrderedAddMonoid F] in
private theorem geomMean_smul_left_of_pos [IsGeomMeanClosed F] {c : ℝ} (hc : 0 < c) {u v : F}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : geomMean (c • u) v = Real.sqrt c • geomMean u v := by
  set s : ℝ := Real.sqrt c
  have hs : 0 < s := Real.sqrt_pos.mpr hc
  have hss : s * s = c := Real.mul_self_sqrt hc.le
  have hset : geomMeanSet (c • u) v = (s • ·) '' geomMeanSet u v := by
    ext x
    simp only [mem_geomMeanSet_iff, Set.mem_image]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨(θ * s) • u + (θ * s)⁻¹ • v, ⟨θ * s, mul_pos hθ hs, rfl⟩, ?_⟩
      rw [smul_add, smul_smul, smul_smul, smul_smul]
      congr 1
      · congr 1; rw [← hss]; ring
      · congr 1; field_simp
    · rintro ⟨y, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t / s, div_pos ht hs, ?_⟩
      rw [smul_add, smul_smul, smul_smul, smul_smul]
      congr 1
      · congr 1; rw [← hss]; field_simp
      · congr 1; field_simp
  have hglb : IsGLB (geomMeanSet (c • u) v) (s • ((2 : ℝ) • geomMean u v)) := by
    rw [hset]
    exact isGLB_image_smul_of_pos hs (isGLB_geomMeanSet_two_smul_geomMean hu hv)
  rw [geomMean_eq_of_isGLB hglb, smul_smul, smul_smul,
    show (2 : ℝ)⁻¹ * s * 2 = s by ring]

end OrderedGeomMean

section ArchimedeanGeomMean

variable {F : Type*} [AddCommGroup F] [Lattice F] [Module ℝ F] [PosSMulMono ℝ F]

/-- In an Archimedean vector lattice, `geomMean 0 v = 0` for `0 ≤ v`. -/
theorem geomMean_zero_left [IsArchimedeanLatticeGroup F] {v : F} (hv : 0 ≤ v) :
    geomMean 0 v = 0 := by
  have hglb : IsGLB (geomMeanSet 0 v) 0 := by
    refine ⟨?_, fun b hb ↦ IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul hv fun ε hε ↦ ?_⟩
    · rintro _ ⟨θ, hθ, rfl⟩
      simpa using smul_nonneg (inv_nonneg.mpr hθ.le) hv
    · simpa [inv_inv] using hb ⟨ε⁻¹, inv_pos.mpr hε, rfl⟩
  rw [geomMean_eq_of_isGLB hglb, smul_zero]

/-- In an Archimedean vector lattice, `geomMean u 0 = 0` for `0 ≤ u`. -/
theorem geomMean_zero_right [IsArchimedeanLatticeGroup F] {u : F} (hu : 0 ≤ u) :
    geomMean u 0 = 0 := by
  rw [geomMean_comm, geomMean_zero_left hu]

/-- Separate positive homogeneity in the first argument:
`geomMean (c • u) v = √c • geomMean u v`. -/
theorem geomMean_smul_left [IsArchimedeanLatticeGroup F]
    [IsGeomMeanClosed F] {c : ℝ} (hc : 0 ≤ c) {u v : F} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    geomMean (c • u) v = Real.sqrt c • geomMean u v := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp [geomMean_zero_left hv]
  · exact geomMean_smul_left_of_pos hpos hu hv

/-- Separate positive homogeneity in the second argument:
`geomMean u (c • v) = √c • geomMean u v`. -/
theorem geomMean_smul_right [IsArchimedeanLatticeGroup F]
    [IsGeomMeanClosed F] {c : ℝ} (hc : 0 ≤ c) {u v : F} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    geomMean u (c • v) = Real.sqrt c • geomMean u v := by
  rw [geomMean_comm, geomMean_smul_left hc hv hu, geomMean_comm]

end ArchimedeanGeomMean

private lemma isGLB_geomMeanSet_real {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsGLB (geomMeanSet u v) (2 * Real.sqrt (u * v)) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    simp only [smul_eq_mul]
    have hsq : 0 ≤ (Real.sqrt (θ * u) - Real.sqrt (θ⁻¹ * v)) ^ 2 := sq_nonneg _
    have hprod : Real.sqrt (θ * u) * Real.sqrt (θ⁻¹ * v) = Real.sqrt (u * v) := by
      rw [← Real.sqrt_mul (mul_nonneg hθ.le hu), mul_mul_mul_comm, mul_inv_cancel₀ hθ.ne',
        one_mul]
    have ha : Real.sqrt (θ * u) ^ 2 = θ * u := Real.sq_sqrt (mul_nonneg hθ.le hu)
    have hbv : Real.sqrt (θ⁻¹ * v) ^ 2 = θ⁻¹ * v :=
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hθ.le) hv)
    nlinarith
  · rcases hu.eq_or_lt with rfl | hu_pos
    · rw [zero_mul, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      have h := hb ⟨(v + 1) / b, div_pos (by linarith) hlt, rfl⟩
      simp only [smul_eq_mul, mul_zero, zero_add, inv_div] at h
      have h1 : b * (v + 1) ≤ b * v := by
        calc b * (v + 1) = (v + 1) * b := mul_comm _ _
          _ ≤ (v + 1) * (b / (v + 1) * v) := mul_le_mul_of_nonneg_left h (by linarith)
          _ = b * v := by field_simp
      nlinarith
    · rcases hv.eq_or_lt with rfl | hv_pos
      · rw [mul_zero, Real.sqrt_zero, mul_zero]
        by_contra hlt
        push Not at hlt
        have h := hb ⟨b / (2 * u), div_pos hlt (by linarith), rfl⟩
        simp only [smul_eq_mul, mul_zero, add_zero] at h
        have h1 : b ≤ b / 2 := by
          calc b ≤ b / (2 * u) * u := h
            _ = b / 2 := by field_simp
        linarith
      · set θ : ℝ := Real.sqrt (v / u)
        have hθ : 0 < θ := Real.sqrt_pos.mpr (div_pos hv_pos hu_pos)
        have hmem : 2 * Real.sqrt (u * v) ∈ geomMeanSet u v := by
          refine ⟨θ, hθ, ?_⟩
          simp only [smul_eq_mul, θ]
          have h1 : Real.sqrt (v / u) * u = Real.sqrt (u * v) := by
            rw [Real.sqrt_div hv_pos.le, div_mul_eq_mul_div,
              show Real.sqrt v * u = Real.sqrt v * (Real.sqrt u * Real.sqrt u) by
                rw [Real.mul_self_sqrt hu_pos.le],
              mul_div_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hu_pos).ne',
              ← Real.sqrt_mul hv_pos.le, mul_comm v u]
          have h2 : (Real.sqrt (v / u))⁻¹ * v = Real.sqrt (u * v) := by
            rw [Real.sqrt_div hv_pos.le, inv_div, div_mul_eq_mul_div,
              show Real.sqrt u * v = Real.sqrt u * (Real.sqrt v * Real.sqrt v) by
                rw [Real.mul_self_sqrt hv_pos.le],
              mul_div_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hv_pos).ne',
              ← Real.sqrt_mul hu_pos.le]
          rw [h1, h2]
          ring
        exact hb hmem

/-- `ℝ` is geometric mean closed. -/
instance instIsGeomMeanClosedReal : IsGeomMeanClosed ℝ where
  exists_isGLB _ _ hu hv := ⟨_, isGLB_geomMeanSet_real hu hv⟩

/-- On `ℝ`, `geomMean u v = √(u * v)` for `u, v ≥ 0`. -/
theorem geomMean_real {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    geomMean u v = Real.sqrt (u * v) := by
  rw [geomMean_eq_of_isGLB (isGLB_geomMeanSet_real hu hv), smul_eq_mul]
  ring

namespace Prod

variable {G H : Type*} [AddCommGroup G] [PartialOrder G] [Module ℝ G] [IsGeomMeanClosed G]
  [AddCommGroup H] [PartialOrder H] [Module ℝ H] [IsGeomMeanClosed H]

/-- Binary products preserve `IsGeomMeanClosed`. -/
instance instIsGeomMeanClosed : IsGeomMeanClosed (G × H) where
  exists_isGLB u v hu hv := by
    refine ⟨((2 : ℝ) • geomMean u.1 v.1, (2 : ℝ) • geomMean u.2 v.2), ?_, ?_⟩
    · rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨(isGLB_geomMeanSet_two_smul_geomMean hu.1 hv.1).1 ⟨θ, hθ, rfl⟩,
        (isGLB_geomMeanSet_two_smul_geomMean hu.2 hv.2).1 ⟨θ, hθ, rfl⟩⟩
    · rintro b hb
      refine ⟨(isGLB_geomMeanSet_two_smul_geomMean hu.1 hv.1).2 ?_,
        (isGLB_geomMeanSet_two_smul_geomMean hu.2 hv.2).2 ?_⟩
      · rintro _ ⟨θ, hθ, rfl⟩; exact (hb ⟨θ, hθ, rfl⟩).1
      · rintro _ ⟨θ, hθ, rfl⟩; exact (hb ⟨θ, hθ, rfl⟩).2

/-- Coordinate formula for `geomMean` on a product `G × H` for `0 ≤ u, v`. -/
theorem geomMean_prod {u v : G × H} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    geomMean u v = (geomMean u.1 v.1, geomMean u.2 v.2) := by
  have h1 := isGLB_geomMeanSet_two_smul_geomMean hu.1 hv.1
  have h2 := isGLB_geomMeanSet_two_smul_geomMean hu.2 hv.2
  have hglb : IsGLB (geomMeanSet u v) ((2 : ℝ) • (geomMean u.1 v.1, geomMean u.2 v.2)) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨h1.1 ⟨θ, hθ, rfl⟩, h2.1 ⟨θ, hθ, rfl⟩⟩
    · rintro b hb
      exact ⟨h1.2 fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ (hb ⟨θ, hθ, rfl⟩).1,
        h2.2 fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ (hb ⟨θ, hθ, rfl⟩).2⟩
  rw [geomMean_eq_of_isGLB hglb, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

end Prod

namespace Pi

variable {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, PartialOrder (G i)]
  [∀ i, Module ℝ (G i)] [∀ i, IsGeomMeanClosed (G i)]

/-- Arbitrary direct products preserve `IsGeomMeanClosed`. -/
instance instIsGeomMeanClosed : IsGeomMeanClosed (∀ i, G i) where
  exists_isGLB u v hu hv := by
    refine ⟨fun i ↦ (2 : ℝ) • geomMean (u i) (v i), ?_, ?_⟩
    · rintro _ ⟨θ, hθ, rfl⟩ i
      exact (isGLB_geomMeanSet_two_smul_geomMean (hu i) (hv i)).1 ⟨θ, hθ, rfl⟩
    · rintro b hb i
      exact (isGLB_geomMeanSet_two_smul_geomMean (hu i) (hv i)).2
        fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ hb ⟨θ, hθ, rfl⟩ i

/-- Pointwise evaluation of `geomMean` on function spaces for `0 ≤ u, v`. -/
theorem geomMean_pi_apply {u v : ∀ i, G i} (hu : 0 ≤ u) (hv : 0 ≤ v) (i : ι) :
    geomMean u v i = geomMean (u i) (v i) := by
  have hglb : IsGLB (geomMeanSet u v) ((2 : ℝ) • fun j ↦ geomMean (u j) (v j)) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨θ, hθ, rfl⟩ j
      exact (isGLB_geomMeanSet_two_smul_geomMean (hu j) (hv j)).1 ⟨θ, hθ, rfl⟩
    · rintro b hb j
      exact (isGLB_geomMeanSet_two_smul_geomMean (hu j) (hv j)).2
        fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ hb ⟨θ, hθ, rfl⟩ j
  rw [geomMean_eq_of_isGLB hglb, Pi.smul_apply, Pi.smul_apply, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

end Pi

end GeometricMean

/-! ### Square Mean Closed Vector Lattices and Zaanen Theorem 91.4(ii) -/

section SquareMean

/-- The full-circle set `{cos θ • u + sin θ • v | θ ∈ [0, 2π]}` defining the square mean. -/
def sqMeanSet {F : Type*} [Add F] [SMul ℝ F] (u v : F) : Set F :=
  {x : F | ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), x = Real.cos θ • u + Real.sin θ • v}

/-- The first-quadrant set `{cos θ • u + sin θ • v | θ ∈ [0, π/2]}`. -/
def sqMeanPosSet {F : Type*} [Add F] [SMul ℝ F] (u v : F) : Set F :=
  {x : F | ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), x = Real.cos θ • u + Real.sin θ • v}

/-- Membership in `VectorLattice.sqMeanSet`. -/
@[simp, grind =]
lemma mem_sqMeanSet_iff {F : Type*} [Add F] [SMul ℝ F] {u v x : F} :
    x ∈ sqMeanSet u v ↔
      ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), x = Real.cos θ • u + Real.sin θ • v := Iff.rfl

/-- Membership in `VectorLattice.sqMeanPosSet`. -/
@[simp, grind =]
lemma mem_sqMeanPosSet_iff {F : Type*} [Add F] [SMul ℝ F] {u v x : F} :
    x ∈ sqMeanPosSet u v ↔
      ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), x = Real.cos θ • u + Real.sin θ • v := Iff.rfl

/-- An ordered real vector space is *square mean closed* if `sqMeanSet u v` admits a
least upper bound for all `u, v : F`. -/
class IsSqMeanClosed (F : Type*) [AddCommGroup F] [PartialOrder F] [Module ℝ F] : Prop where
  /-- Existence of `sup {cos θ • u + sin θ • v | θ ∈ [0, 2π]}` for all `u, v`. -/
  exists_isLUB : ∀ u v : F, ∃ a : F, IsLUB (sqMeanSet u v) a

/-- Unfolding characterization of `VectorLattice.IsSqMeanClosed`. -/
@[simp, grind =]
theorem isSqMeanClosed_iff (F : Type*) [AddCommGroup F] [PartialOrder F] [Module ℝ F] :
    IsSqMeanClosed F ↔ ∀ u v : F, ∃ a : F, IsLUB (sqMeanSet u v) a :=
  ⟨fun h ↦ h.exists_isLUB, fun h ↦ ⟨h⟩⟩

/-- Existence-guarded lattice square mean `u ⊞ v = sup (sqMeanSet u v)`. -/
noncomputable def sqMean {F : Type*} [Add F] [PartialOrder F] [Zero F] [SMul ℝ F]
    (u v : F) : F :=
  latticeSup (sqMeanSet u v)

/-- Definitional unfolding of `VectorLattice.sqMean`. -/
lemma sqMean_def {F : Type*} [Add F] [PartialOrder F] [Zero F] [SMul ℝ F] (u v : F) :
    sqMean u v = latticeSup (sqMeanSet u v) := rfl

section BasicSqMean

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

private lemma sqMeanSet_comm (u v : F) : sqMeanSet u v = sqMeanSet v u := by
  have hsub : ∀ x y : F, sqMeanSet x y ⊆ sqMeanSet y x := by
    rintro x y _ ⟨θ, ⟨h0, h2pi⟩, rfl⟩
    by_cases hq : θ ≤ Real.pi / 2
    · refine ⟨Real.pi / 2 - θ, ⟨sub_nonneg.mpr hq, by linarith [Real.pi_pos]⟩, ?_⟩
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm]
    · push Not at hq
      refine ⟨5 * Real.pi / 2 - θ, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_⟩
      have hEq : 5 * Real.pi / 2 - θ = (Real.pi / 2 - θ) + 2 * Real.pi := by ring
      rw [hEq, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi_div_two_sub,
        Real.sin_pi_div_two_sub, add_comm]
  exact Set.Subset.antisymm (hsub u v) (hsub v u)

variable [PartialOrder F]

/-- In a square mean closed space, `sqMean u v` is the LUB of `sqMeanSet u v`. -/
theorem isLUB_sqMeanSet [IsSqMeanClosed F] (u v : F) :
    IsLUB (sqMeanSet u v) (sqMean u v) :=
  isLUB_latticeSup (IsSqMeanClosed.exists_isLUB u v)

/-- If `a` is the least upper bound of `sqMeanSet u v`, then `sqMean u v = a`. -/
theorem sqMean_eq_of_isLUB {u v a : F} (ha : IsLUB (sqMeanSet u v) a) :
    sqMean u v = a :=
  latticeSup_eq_of_isLUB ha

/-- Symmetry of the square mean: `sqMean u v = sqMean v u`. -/
theorem sqMean_comm (u v : F) : sqMean u v = sqMean v u := by
  rw [sqMean_def, sqMean_def, sqMeanSet_comm]

end BasicSqMean

private lemma exists_mem_Icc_pi_div_two_abs_cos_sin (θ : ℝ) :
    ∃ φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      |Real.cos θ| = Real.cos φ ∧ |Real.sin θ| = Real.sin φ := by
  refine ⟨Real.arccos |Real.cos θ|,
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (abs_nonneg _)⟩, ?_, ?_⟩
  · rw [Real.cos_arccos (by linarith [abs_nonneg (Real.cos θ)]) (Real.abs_cos_le_one θ)]
  · rw [Real.sin_arccos, sq_abs, Real.abs_sin_eq_sqrt_one_sub_cos_sq]

section ZaanenReduction

variable {F : Type*} [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

/-- First-quadrant reduction for the square mean: for `0 ≤ u, v`, the full-circle set
`sqMeanSet u v` and the first-quadrant set `sqMeanPosSet u v` have identical least upper bounds. -/
theorem isLUB_sqMeanSet_iff_isLUB_sqMeanPosSet {u v a : F} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsLUB (sqMeanSet u v) a ↔ IsLUB (sqMeanPosSet u v) a := by
  have hub : upperBounds (sqMeanSet u v) = upperBounds (sqMeanPosSet u v) := by
    ext b
    constructor
    · rintro hb _ ⟨φ, hφ, rfl⟩
      exact hb ⟨φ, ⟨hφ.1, hφ.2.trans (by linarith [Real.pi_pos])⟩, rfl⟩
    · rintro hb _ ⟨θ, _, rfl⟩
      obtain ⟨φ, hφ, hcos, hsin⟩ := exists_mem_Icc_pi_div_two_abs_cos_sin θ
      refine (add_le_add (smul_le_smul_right_of_nonneg (le_abs_self _) hu)
        (smul_le_smul_right_of_nonneg (le_abs_self _) hv)).trans ?_
      rw [hcos, hsin]
      exact hb ⟨φ, hφ, rfl⟩
  simp only [IsLUB, IsLeast, hub]

/-- On the positive cone of a square mean closed space, `sqMean u v` is the LUB of
`sqMeanPosSet u v`. -/
theorem isLUB_sqMeanPosSet [IsSqMeanClosed F] {u v : F} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsLUB (sqMeanPosSet u v) (sqMean u v) :=
  (isLUB_sqMeanSet_iff_isLUB_sqMeanPosSet hu hv).mp (isLUB_sqMeanSet u v)

end ZaanenReduction

section LatticeSqMean

variable {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

/-- Modulus reduction: for any `u, v` in a real vector lattice,
`IsLUB (sqMeanSet u v) a ↔ IsLUB (sqMeanPosSet |u| |v|) a`. -/
theorem isLUB_sqMeanSet_abs_iff (u v a : F) :
    IsLUB (sqMeanSet u v) a ↔ IsLUB (sqMeanPosSet |u| |v|) a := by
  have hub : upperBounds (sqMeanSet u v) = upperBounds (sqMeanPosSet |u| |v|) := by
    ext b
    constructor
    · rintro hb _ ⟨φ, hφ, rfl⟩
      have hc0 : 0 ≤ Real.cos φ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
      have hs0 : 0 ≤ Real.sin φ :=
        Real.sin_nonneg_of_mem_Icc ⟨hφ.1, hφ.2.trans (by linarith [Real.pi_pos])⟩
      have h1 : Real.cos φ • u + Real.sin φ • v ≤ b :=
        hb ⟨φ, ⟨hφ.1, hφ.2.trans (by linarith [Real.pi_pos])⟩, rfl⟩
      have h2 : Real.cos φ • u + -(Real.sin φ • v) ≤ b := by
        have hmem : Real.cos (2 * Real.pi - φ) • u + Real.sin (2 * Real.pi - φ) • v ∈
            sqMeanSet u v :=
          ⟨2 * Real.pi - φ, ⟨by linarith [hφ.2, Real.pi_pos], by linarith [hφ.1]⟩, rfl⟩
        simpa [Real.cos_two_pi_sub, Real.sin_two_pi_sub, neg_smul] using hb hmem
      have h3 : -(Real.cos φ • u) + Real.sin φ • v ≤ b := by
        have hmem : Real.cos (Real.pi - φ) • u + Real.sin (Real.pi - φ) • v ∈ sqMeanSet u v :=
          ⟨Real.pi - φ, ⟨by linarith [hφ.2, Real.pi_pos], by linarith [hφ.1, Real.pi_pos]⟩, rfl⟩
        simpa [Real.cos_pi_sub, Real.sin_pi_sub, neg_smul] using hb hmem
      have h4 : -(Real.cos φ • u) + -(Real.sin φ • v) ≤ b := by
        have hmem : Real.cos (φ + Real.pi) • u + Real.sin (φ + Real.pi) • v ∈ sqMeanSet u v :=
          ⟨φ + Real.pi, ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩, rfl⟩
        have h := hb hmem
        rwa [Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_smul] at h
      have hcu : Real.cos φ • |u| = (Real.cos φ • u) ⊔ -(Real.cos φ • u) := by
        rw [abs, smul_sup_of_nonneg hc0, smul_neg]
      have hsv : Real.sin φ • |v| = (Real.sin φ • v) ⊔ -(Real.sin φ • v) := by
        rw [abs, smul_sup_of_nonneg hs0, smul_neg]
      rw [hcu, hsv, sup_add, add_sup, add_sup]
      exact sup_le (sup_le h1 h2) (sup_le h3 h4)
    · rintro hb _ ⟨θ, _, rfl⟩
      obtain ⟨φ, hφ, hcos, hsin⟩ := exists_mem_Icc_pi_div_two_abs_cos_sin θ
      have hle : Real.cos θ • u + Real.sin θ • v ≤ Real.cos φ • |u| + Real.sin φ • |v| := by
        rw [← hcos, ← hsin, ← abs_smul, ← abs_smul]
        exact add_le_add (le_abs_self _) (le_abs_self _)
      exact hle.trans (hb ⟨φ, hφ, rfl⟩)
  simp only [IsLUB, IsLeast, hub]

/-- Modulus invariance of the square mean: `sqMean |u| |v| = sqMean u v`. -/
theorem sqMean_abs [IsSqMeanClosed F] (u v : F) : sqMean |u| |v| = sqMean u v := by
  have hlub : IsLUB (sqMeanSet |u| |v|) (sqMean u v) :=
    (isLUB_sqMeanSet_iff_isLUB_sqMeanPosSet (abs_nonneg u) (abs_nonneg v)).mpr
      ((isLUB_sqMeanSet_abs_iff u v (sqMean u v)).mp (isLUB_sqMeanSet u v))
  exact sqMean_eq_of_isLUB hlub

/-- Nonnegativity of the square mean: `0 ≤ sqMean u v`. -/
theorem sqMean_nonneg [IsSqMeanClosed F] (u v : F) : 0 ≤ sqMean u v := by
  have hmem : |u| ∈ sqMeanPosSet |u| |v| := ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩
  exact (abs_nonneg u).trans (((isLUB_sqMeanSet_abs_iff u v _).mp (isLUB_sqMeanSet u v)).1 hmem)

/-- `sqMean 0 v = |v|`. -/
theorem sqMean_zero_left (v : F) : sqMean 0 v = |v| := by
  have hlubPos : IsLUB (sqMeanPosSet |(0 : F)| |v|) |v| := by
    refine ⟨?_, fun b hb ↦ hb ⟨Real.pi / 2, ⟨by positivity, le_rfl⟩, by simp⟩⟩
    rintro _ ⟨φ, hφ, rfl⟩
    rw [abs_zero, smul_zero, zero_add]
    exact (smul_le_smul_right_of_nonneg (Real.sin_le_one φ) (abs_nonneg v)).trans_eq (one_smul _ _)
  exact sqMean_eq_of_isLUB ((isLUB_sqMeanSet_abs_iff 0 v |v|).mpr hlubPos)

/-- `sqMean u 0 = |u|`. -/
theorem sqMean_zero_right (u : F) : sqMean u 0 = |u| := by
  rw [sqMean_comm, sqMean_zero_left]

/-- `sqMean u u = √2 • |u|`. -/
theorem sqMean_self (u : F) : sqMean u u = Real.sqrt 2 • |u| := by
  have hlubPos : IsLUB (sqMeanPosSet |u| |u|) (Real.sqrt 2 • |u|) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      rw [← add_smul]
      have hsq : (Real.cos φ + Real.sin φ) ^ 2 ≤ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.cos φ - Real.sin φ)]
      exact smul_le_smul_right_of_nonneg (Real.le_sqrt_of_sq_le hsq) (abs_nonneg u)
    · intro b hb
      have hmem : Real.sqrt 2 • |u| ∈ sqMeanPosSet |u| |u| := by
        refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
        rw [Real.cos_pi_div_four, Real.sin_pi_div_four, ← add_smul]
        congr 1; ring
      exact hb hmem
  exact sqMean_eq_of_isLUB ((isLUB_sqMeanSet_abs_iff u u _).mpr hlubPos)

/-- Absolute positive homogeneity of the square mean:
`sqMean (c • u) (c • v) = |c| • sqMean u v`. -/
theorem sqMean_smul [IsSqMeanClosed F] (c : ℝ) (u v : F) :
    sqMean (c • u) (c • v) = |c| • sqMean u v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [sqMean_zero_left]
  · have hpos : 0 < |c| := abs_pos.mpr hc
    have hlub_abs : IsLUB (sqMeanSet |u| |v|) (sqMean u v) := by
      rw [← sqMean_abs]
      exact isLUB_sqMeanSet |u| |v|
    have himg : (|c| • ·) '' sqMeanSet |u| |v| = sqMeanSet |c • u| |c • v| := by
      ext x
      simp only [Set.mem_image, mem_sqMeanSet_iff, abs_smul]
      constructor
      · rintro ⟨y, ⟨θ, hθ, rfl⟩, rfl⟩
        exact ⟨θ, hθ, by rw [smul_add, smul_comm, smul_comm |c|]⟩
      · rintro ⟨θ, hθ, rfl⟩
        exact ⟨Real.cos θ • |u| + Real.sin θ • |v|, ⟨θ, hθ, rfl⟩,
          by rw [smul_add, smul_comm, smul_comm |c|]⟩
    have hlub_sc : IsLUB (sqMeanSet |c • u| |c • v|) (|c| • sqMean u v) := by
      rw [← himg]
      exact isLUB_image_smul_of_pos hpos hlub_abs
    rw [← sqMean_abs (c • u) (c • v)]
    exact sqMean_eq_of_isLUB hlub_sc

/-- Monotonicity of the square mean on the positive cone. -/
theorem sqMean_mono [IsSqMeanClosed F] {u₁ u₂ v₁ v₂ : F} (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) : sqMean u₁ v₁ ≤ sqMean u₂ v₂ := by
  have hu₂ := hu₁.trans hu
  have hv₂ := hv₁.trans hv
  refine (isLUB_sqMeanPosSet hu₁ hv₁).2 ?_
  rintro _ ⟨θ, hθ, rfl⟩
  have hc0 : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hs0 : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
  exact (add_le_add (smul_le_smul_of_nonneg_left hu hc0)
    (smul_le_smul_of_nonneg_left hv hs0)).trans ((isLUB_sqMeanPosSet hu₂ hv₂).1 ⟨θ, hθ, rfl⟩)

end LatticeSqMean

private lemma isLUB_sqMeanSet_real (u v : ℝ) :
    IsLUB (sqMeanSet u v) (Real.sqrt (u ^ 2 + v ^ 2)) := by
  refine (isLUB_sqMeanSet_abs_iff u v _).mpr ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨φ, _, rfl⟩
    apply Real.le_sqrt_of_sq_le
    simp only [smul_eq_mul]
    nlinarith [Real.sin_sq_add_cos_sq φ,
      sq_nonneg (Real.cos φ * |v| - Real.sin φ * |u|), sq_abs u, sq_abs v]
  · set r : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · have hsq : u ^ 2 + v ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hr0
      have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      rw [hr0]
      exact hb ⟨0, ⟨le_rfl, by positivity⟩, by simp [hu0, hv0]⟩
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr_ne)
      have hr_sq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
      have hdiv_le : |u| / r ≤ 1 := (div_le_one hr_pos).mpr <|
        Real.abs_le_sqrt (by linarith [sq_nonneg v])
      set φ : ℝ := Real.arccos (|u| / r)
      have hφ : φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (by positivity)⟩
      have hcos : Real.cos φ = |u| / r :=
        Real.cos_arccos (by linarith [div_nonneg (abs_nonneg u) hr_pos.le]) hdiv_le
      have hsin : Real.sin φ = |v| / r := by
        rw [Real.sin_arccos, div_pow, sq_abs, one_sub_div (sq_pos_of_pos hr_pos).ne',
          show r ^ 2 - u ^ 2 = |v| ^ 2 by rw [hr_sq, sq_abs]; ring, ← div_pow,
          Real.sqrt_sq (by positivity)]
      have hmem : r ∈ sqMeanPosSet |u| |v| := by
        refine ⟨φ, hφ, ?_⟩
        simp only [smul_eq_mul, hcos, hsin]
        symm
        calc (|u| / r) * |u| + (|v| / r) * |v|
            = (u ^ 2 + v ^ 2) / r := by
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
                ← sq, ← sq, sq_abs, sq_abs]
          _ = r := by rw [← hr_sq, sq, mul_div_cancel_right₀ _ hr_pos.ne']
      exact hb hmem

/-- `ℝ` is square mean closed. -/
instance instIsSqMeanClosedReal : IsSqMeanClosed ℝ where
  exists_isLUB u v := ⟨_, isLUB_sqMeanSet_real u v⟩

/-- On `ℝ`, `sqMean u v = √(u ^ 2 + v ^ 2)`. -/
theorem sqMean_real (u v : ℝ) : sqMean u v = Real.sqrt (u ^ 2 + v ^ 2) :=
  sqMean_eq_of_isLUB (isLUB_sqMeanSet_real u v)

namespace Prod

variable {G H : Type*} [AddCommGroup G] [PartialOrder G] [Module ℝ G] [IsSqMeanClosed G]
  [AddCommGroup H] [PartialOrder H] [Module ℝ H] [IsSqMeanClosed H]

/-- Binary products preserve `IsSqMeanClosed`. -/
instance instIsSqMeanClosed : IsSqMeanClosed (G × H) where
  exists_isLUB u v := by
    refine ⟨(sqMean u.1 v.1, sqMean u.2 v.2), ?_, ?_⟩
    · rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨(isLUB_sqMeanSet u.1 v.1).1 ⟨θ, hθ, rfl⟩,
        (isLUB_sqMeanSet u.2 v.2).1 ⟨θ, hθ, rfl⟩⟩
    · rintro b hb
      refine ⟨(isLUB_sqMeanSet u.1 v.1).2 ?_, (isLUB_sqMeanSet u.2 v.2).2 ?_⟩
      · rintro _ ⟨θ, hθ, rfl⟩; exact (hb ⟨θ, hθ, rfl⟩).1
      · rintro _ ⟨θ, hθ, rfl⟩; exact (hb ⟨θ, hθ, rfl⟩).2

/-- Coordinate formula for `sqMean` on a product `G × H`. -/
theorem sqMean_prod (u v : G × H) : sqMean u v = (sqMean u.1 v.1, sqMean u.2 v.2) := by
  refine sqMean_eq_of_isLUB ⟨?_, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨(isLUB_sqMeanSet u.1 v.1).1 ⟨θ, hθ, rfl⟩,
      (isLUB_sqMeanSet u.2 v.2).1 ⟨θ, hθ, rfl⟩⟩
  · rintro b hb
    exact ⟨(isLUB_sqMeanSet u.1 v.1).2 fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ (hb ⟨θ, hθ, rfl⟩).1,
      (isLUB_sqMeanSet u.2 v.2).2 fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ (hb ⟨θ, hθ, rfl⟩).2⟩

end Prod

namespace Pi

variable {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, PartialOrder (G i)]
  [∀ i, Module ℝ (G i)] [∀ i, IsSqMeanClosed (G i)]

/-- Arbitrary direct products preserve `IsSqMeanClosed`. -/
instance instIsSqMeanClosed : IsSqMeanClosed (∀ i, G i) where
  exists_isLUB u v := by
    refine ⟨fun i ↦ sqMean (u i) (v i), ?_, ?_⟩
    · rintro _ ⟨θ, hθ, rfl⟩ i
      exact (isLUB_sqMeanSet (u i) (v i)).1 ⟨θ, hθ, rfl⟩
    · rintro b hb i
      exact (isLUB_sqMeanSet (u i) (v i)).2 fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ hb ⟨θ, hθ, rfl⟩ i

/-- Pointwise evaluation of `sqMean` on function spaces. -/
theorem sqMean_pi_apply (u v : ∀ i, G i) (i : ι) : sqMean u v i = sqMean (u i) (v i) := by
  have hlub : IsLUB (sqMeanSet u v) (fun j ↦ sqMean (u j) (v j)) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨θ, hθ, rfl⟩ j
      exact (isLUB_sqMeanSet (u j) (v j)).1 ⟨θ, hθ, rfl⟩
    · rintro b hb j
      exact (isLUB_sqMeanSet (u j) (v j)).2 fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ hb ⟨θ, hθ, rfl⟩ j
  exact congrFun (sqMean_eq_of_isLUB hlub) i

end Pi

end SquareMean

end VectorLattice
