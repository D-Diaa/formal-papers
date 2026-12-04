module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Level-Set Tangency and Coordinate Geometric Mean Criticality on Orthonormal Subspaces

Develops coordinate quadratic forms, coordinate geometric means, Fréchet derivatives,
level-set tangent-hyperplane coincidence, and constrained critical-point / smooth-curve
criticality transfer on finite orthonormal subspaces of real inner product spaces:

1. **Orthonormal subspace span and coordinate functionals**:
   `PaperLib.InnerProductSpace.activeSpan`, `PaperLib.InnerProductSpace.weightedCoordQuad`,
   `PaperLib.InnerProductSpace.weightedQuadLevelSet`, `PaperLib.InnerProductSpace.coordAbsProd`,
   `PaperLib.InnerProductSpace.coordAbsProdLevelSet`,
   `PaperLib.InnerProductSpace.coordGeomMean`, and `PaperLib.InnerProductSpace.invCoordVec`.
2. **Fréchet derivatives, level-set tangency, and criticality transfer**: exact Fréchet
   derivatives of `weightedCoordQuad`, `coordAbsProd`, and `coordGeomMean`, proportionality of
   their derivatives and coincidence of their tangent hyperplanes at non-vanishing points,
   constrained critical-point transfer along subspaces `S ≤ activeSpan v I` from level-set
   potentials proportional to `⟪invCoordVec v I p, ·⟫_ℝ`, vanishing first derivative of
   `coordGeomMean ∘ γ` along smooth curves lying on constant level sets, and a non-degenerate
   two-dimensional Euclidean witness.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace PaperLib.InnerProductSpace

section OrthonormalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- The linear span of the finite indexed family `{v i | i ∈ I}` inside `E`. -/
noncomputable def activeSpan (v : ι → E) (I : Finset ι) : Submodule ℝ E :=
  Submodule.span ℝ (v '' (I : Set ι))

/-- Defining formula for `activeSpan`. -/
theorem activeSpan_def (v : ι → E) (I : Finset ι) :
    activeSpan v I = Submodule.span ℝ (v '' (I : Set ι)) := by rfl

@[simp]
theorem activeSpan_empty (v : ι → E) : activeSpan v ∅ = ⊥ := by simp [activeSpan]

/-- Every indexed vector `v i` with `i ∈ I` belongs to `activeSpan v I`. -/
theorem v_mem_activeSpan {v : ι → E} {I : Finset ι} {i : ι} (hi : i ∈ I) :
    v i ∈ activeSpan v I := by
  exact Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩

/-- Any finite linear combination `∑ i ∈ I, c i • v i` belongs to `activeSpan v I`. -/
theorem sum_smul_mem_activeSpan (v : ι → E) (I : Finset ι) (c : ι → ℝ) :
    ∑ i ∈ I, c i • v i ∈ activeSpan v I :=
  Submodule.sum_mem _ fun _ hi ↦ Submodule.smul_mem _ _ (v_mem_activeSpan hi)

/-- For an orthonormal family `v`, any vector in `activeSpan v I` is orthogonal to `v i`
whenever `i ∉ I`. -/
theorem inner_eq_zero_of_mem_activeSpan {v : ι → E} (hv : Orthonormal ℝ v)
    {I : Finset ι} {i : ι} (hi : i ∉ I) {z : E} (hz : z ∈ activeSpan v I) :
    ⟪v i, z⟫_ℝ = 0 := by
  rw [activeSpan_def] at hz
  refine Submodule.span_induction ?_ (inner_zero_right _) ?_ ?_ hz
  · rintro _ ⟨j, hj, rfl⟩
    exact hv.2 fun h ↦ hi (h ▸ Finset.mem_coe.mp hj)
  · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
  · intro a x _ hx; rw [inner_smul_right, hx, mul_zero]

/-- Orthogonal expansion of any element of `activeSpan v I` along an orthonormal family `v`. -/
theorem eq_sum_inner_smul_of_mem_activeSpan {v : ι → E} (hv : Orthonormal ℝ v)
    {I : Finset ι} {z : E} (hz : z ∈ activeSpan v I) :
    z = ∑ i ∈ I, ⟪v i, z⟫_ℝ • v i := by
  classical
  rw [activeSpan_def] at hz
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hz
  · rintro _ ⟨j, hj, rfl⟩
    have hsum : ∑ i ∈ I, ⟪v i, v j⟫_ℝ • v i = ∑ i ∈ I, (if i = j then (1 : ℝ) else 0) • v i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hij
      · subst hij; rw [real_inner_self_eq_norm_sq, hv.1 i, one_pow]
      · rw [hv.2 hij]
    rw [hsum]; simp [Finset.mem_coe.mp hj]
  · intro x y _ _ hx hy
    calc x + y = (∑ i ∈ I, ⟪v i, x⟫_ℝ • v i) + ∑ i ∈ I, ⟪v i, y⟫_ℝ • v i := by
          conv_lhs => rw [hx, hy]
      _ = ∑ i ∈ I, (⟪v i, x⟫_ℝ • v i + ⟪v i, y⟫_ℝ • v i) := Finset.sum_add_distrib.symm
      _ = ∑ i ∈ I, ⟪v i, x + y⟫_ℝ • v i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [inner_add_right, add_smul]
  · intro a x _ hx
    calc a • x = a • ∑ i ∈ I, ⟪v i, x⟫_ℝ • v i := by conv_lhs => rw [hx]
      _ = ∑ i ∈ I, a • (⟪v i, x⟫_ℝ • v i) := Finset.smul_sum
      _ = ∑ i ∈ I, ⟪v i, a • x⟫_ℝ • v i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, smul_smul]

/-- `z ∈ activeSpan v I` iff `z` equals its orthogonal coordinate expansion along `v`. -/
theorem mem_activeSpan_iff_eq_sum {v : ι → E} (hv : Orthonormal ℝ v)
    {I : Finset ι} {z : E} :
    z ∈ activeSpan v I ↔ z = ∑ i ∈ I, ⟪v i, z⟫_ℝ • v i :=
  ⟨eq_sum_inner_smul_of_mem_activeSpan hv, fun h ↦ h ▸ sum_smul_mem_activeSpan v I _⟩

/-- `z ∈ activeSpan v I` iff `z` is a linear combination of `{v i | i ∈ I}`. -/
theorem mem_activeSpan_iff {v : ι → E} (hv : Orthonormal ℝ v)
    {I : Finset ι} {z : E} :
    z ∈ activeSpan v I ↔ ∃ c : ι → ℝ, z = ∑ i ∈ I, c i • v i :=
  ⟨fun hz ↦ ⟨fun i ↦ ⟪v i, z⟫_ℝ, eq_sum_inner_smul_of_mem_activeSpan hv hz⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ sum_smul_mem_activeSpan v I c⟩

/-- The weighted coordinate quadratic form `∑ i ∈ I, ⟪v i, z⟫_ℝ ^ 2 / ⟪v i, p⟫_ℝ ^ 2`. -/
noncomputable def weightedCoordQuad (v : ι → E) (I : Finset ι) (p z : E) : ℝ :=
  ∑ i ∈ I, ⟪v i, z⟫_ℝ ^ 2 / ⟪v i, p⟫_ℝ ^ 2

/-- Defining formula for `weightedCoordQuad`. -/
theorem weightedCoordQuad_def (v : ι → E) (I : Finset ι) (p z : E) :
    weightedCoordQuad v I p z = ∑ i ∈ I, ⟪v i, z⟫_ℝ ^ 2 / ⟪v i, p⟫_ℝ ^ 2 := by rfl

@[simp]
theorem weightedCoordQuad_empty (v : ι → E) (p z : E) :
    weightedCoordQuad v ∅ p z = 0 := by simp [weightedCoordQuad]

@[simp]
theorem weightedCoordQuad_zero_right (v : ι → E) (I : Finset ι) (p : E) :
    weightedCoordQuad v I p 0 = 0 := by simp [weightedCoordQuad]

/-- The weighted coordinate quadratic form is always non-negative. -/
theorem weightedCoordQuad_nonneg (v : ι → E) (I : Finset ι) (p z : E) :
    0 ≤ weightedCoordQuad v I p z := by
  exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Evaluating `weightedCoordQuad v I p` at `p` yields `I.card` when all `I`-coordinates
of `p` are nonzero. -/
theorem weightedCoordQuad_self {v : ι → E} {I : Finset ι} {p : E}
    (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) :
    weightedCoordQuad v I p p = (I.card : ℝ) := by
  rw [weightedCoordQuad_def,
    Finset.sum_congr rfl fun i hi ↦ div_self (pow_ne_zero 2 (hp i hi))]
  simp

/-- The level set `{z ∈ activeSpan v I | weightedCoordQuad v I p z = I.card}` through `p`. -/
def weightedQuadLevelSet (v : ι → E) (I : Finset ι) (p : E) : Set E :=
  {z ∈ (activeSpan v I : Set E) | weightedCoordQuad v I p z = (I.card : ℝ)}

/-- Defining formula for `weightedQuadLevelSet`. -/
theorem weightedQuadLevelSet_def (v : ι → E) (I : Finset ι) (p : E) :
    weightedQuadLevelSet v I p =
      {z ∈ (activeSpan v I : Set E) | weightedCoordQuad v I p z = (I.card : ℝ)} := by rfl

@[simp]
theorem mem_weightedQuadLevelSet_iff {v : ι → E} {I : Finset ι} {p z : E} :
    z ∈ weightedQuadLevelSet v I p ↔
      z ∈ activeSpan v I ∧ weightedCoordQuad v I p z = (I.card : ℝ) := by exact Iff.rfl

/-- `p` belongs to `weightedQuadLevelSet v I p` whenever `p ∈ activeSpan v I` and all
`I`-coordinates of `p` are nonzero. -/
theorem self_mem_weightedQuadLevelSet {v : ι → E} {I : Finset ι} {p : E}
    (hp_span : p ∈ activeSpan v I) (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) :
    p ∈ weightedQuadLevelSet v I p := by
  exact ⟨hp_span, weightedCoordQuad_self hp⟩

/-- The product of absolute coordinates `∏ i ∈ I, |⟪v i, z⟫_ℝ|`. -/
noncomputable def coordAbsProd (v : ι → E) (I : Finset ι) (z : E) : ℝ :=
  ∏ i ∈ I, |⟪v i, z⟫_ℝ|

/-- Defining formula for `coordAbsProd`. -/
theorem coordAbsProd_def (v : ι → E) (I : Finset ι) (z : E) :
    coordAbsProd v I z = ∏ i ∈ I, |⟪v i, z⟫_ℝ| := by rfl

@[simp]
theorem coordAbsProd_empty (v : ι → E) (z : E) :
    coordAbsProd v ∅ z = 1 := by simp [coordAbsProd]

/-- The product of absolute coordinates is always non-negative. -/
theorem coordAbsProd_nonneg (v : ι → E) (I : Finset ι) (z : E) :
    0 ≤ coordAbsProd v I z := by
  exact Finset.prod_nonneg fun _ _ ↦ abs_nonneg _

/-- Non-vanishing of `coordAbsProd v I z` is equivalent to non-vanishing of all `I`-coordinates. -/
theorem coordAbsProd_ne_zero_iff {v : ι → E} {I : Finset ι} {z : E} :
    coordAbsProd v I z ≠ 0 ↔ ∀ i ∈ I, ⟪v i, z⟫_ℝ ≠ 0 := by
  rw [coordAbsProd_def, Finset.prod_ne_zero_iff]; simp

/-- Positivity of `coordAbsProd v I z` is equivalent to non-vanishing of all `I`-coordinates. -/
theorem coordAbsProd_pos_iff {v : ι → E} {I : Finset ι} {z : E} :
    0 < coordAbsProd v I z ↔ ∀ i ∈ I, ⟪v i, z⟫_ℝ ≠ 0 :=
  (coordAbsProd_nonneg v I z).lt_iff_ne'.trans coordAbsProd_ne_zero_iff

/-- The level set `{z ∈ activeSpan v I | coordAbsProd v I z = coordAbsProd v I p}` through `p`. -/
def coordAbsProdLevelSet (v : ι → E) (I : Finset ι) (p : E) : Set E :=
  {z ∈ (activeSpan v I : Set E) | coordAbsProd v I z = coordAbsProd v I p}

/-- Defining formula for `coordAbsProdLevelSet`. -/
theorem coordAbsProdLevelSet_def (v : ι → E) (I : Finset ι) (p : E) :
    coordAbsProdLevelSet v I p =
      {z ∈ (activeSpan v I : Set E) | coordAbsProd v I z = coordAbsProd v I p} := by rfl

@[simp]
theorem mem_coordAbsProdLevelSet_iff {v : ι → E} {I : Finset ι} {p z : E} :
    z ∈ coordAbsProdLevelSet v I p ↔
      z ∈ activeSpan v I ∧ coordAbsProd v I z = coordAbsProd v I p := by exact Iff.rfl

/-- `p` belongs to `coordAbsProdLevelSet v I p` whenever `p ∈ activeSpan v I`. -/
theorem self_mem_coordAbsProdLevelSet {v : ι → E} {I : Finset ι} {p : E}
    (hp_span : p ∈ activeSpan v I) :
    p ∈ coordAbsProdLevelSet v I p := by
  exact ⟨hp_span, rfl⟩

/-- Every point on `coordAbsProdLevelSet v I p` has nonzero `I`-coordinates whenever `p` does. -/
theorem inner_ne_zero_of_mem_coordAbsProdLevelSet {v : ι → E} {I : Finset ι} {p z : E}
    (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) (hz : z ∈ coordAbsProdLevelSet v I p)
    {i : ι} (hi : i ∈ I) :
    ⟪v i, z⟫_ℝ ≠ 0 := by
  have hz_ne : coordAbsProd v I z ≠ 0 := by
    rw [(mem_coordAbsProdLevelSet_iff.mp hz).2]
    exact coordAbsProd_ne_zero_iff.mpr hp
  exact coordAbsProd_ne_zero_iff.mp hz_ne i hi

/-- The coordinate geometric mean `(∏ i ∈ I, |⟪v i, z⟫_ℝ|) ^ (I.card : ℝ)⁻¹`. -/
noncomputable def coordGeomMean (v : ι → E) (I : Finset ι) (z : E) : ℝ :=
  (coordAbsProd v I z) ^ ((I.card : ℝ)⁻¹)

/-- Defining formula for `coordGeomMean`. -/
theorem coordGeomMean_def (v : ι → E) (I : Finset ι) (z : E) :
    coordGeomMean v I z = (coordAbsProd v I z) ^ ((I.card : ℝ)⁻¹) := by rfl

@[simp]
theorem coordGeomMean_empty (v : ι → E) (z : E) :
    coordGeomMean v ∅ z = 1 := by simp [coordGeomMean]

/-- The coordinate geometric mean is always non-negative. -/
theorem coordGeomMean_nonneg (v : ι → E) (I : Finset ι) (z : E) :
    0 ≤ coordGeomMean v I z := by
  exact Real.rpow_nonneg (coordAbsProd_nonneg v I z) _

/-- The coordinate geometric mean is strictly positive when all `I`-coordinates of `z`
are nonzero. -/
theorem coordGeomMean_pos {v : ι → E} {I : Finset ι} {z : E}
    (hz : ∀ i ∈ I, ⟪v i, z⟫_ℝ ≠ 0) :
    0 < coordGeomMean v I z := by
  exact Real.rpow_pos_of_pos (coordAbsProd_pos_iff.mpr hz) _

/-- Positive-homogeneous scaling of `coordGeomMean` for nonempty `I`. -/
theorem coordGeomMean_smul (v : ι → E) {I : Finset ι} (hI : I.Nonempty) (t : ℝ) (z : E) :
    coordGeomMean v I (t • z) = |t| * coordGeomMean v I z := by
  have hprod : coordAbsProd v I (t • z) = |t| ^ I.card * coordAbsProd v I z := by
    rw [coordAbsProd_def, coordAbsProd_def,
      Finset.prod_congr rfl fun i _ ↦ by rw [inner_smul_right, abs_mul],
      Finset.prod_mul_distrib, Finset.prod_const]
  rw [coordGeomMean_def, coordGeomMean_def, hprod,
    Real.mul_rpow (pow_nonneg (abs_nonneg t) _) (coordAbsProd_nonneg v I z),
    ← Real.rpow_natCast |t| I.card, ← Real.rpow_mul (abs_nonneg t),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hI.card_ne_zero), Real.rpow_one]

/-- The inverse-coordinate vector `∑ i ∈ I, (⟪v i, z⟫_ℝ)⁻¹ • v i` normal to the coordinate
level sets through `z`. -/
noncomputable def invCoordVec (v : ι → E) (I : Finset ι) (z : E) : E :=
  ∑ i ∈ I, (⟪v i, z⟫_ℝ)⁻¹ • v i

/-- Defining formula for `invCoordVec`. -/
theorem invCoordVec_def (v : ι → E) (I : Finset ι) (z : E) :
    invCoordVec v I z = ∑ i ∈ I, (⟪v i, z⟫_ℝ)⁻¹ • v i := by rfl

@[simp]
theorem invCoordVec_empty (v : ι → E) (z : E) :
    invCoordVec v ∅ z = 0 := by simp [invCoordVec]

/-- The inverse-coordinate vector always lies in `activeSpan v I`. -/
theorem invCoordVec_mem_activeSpan (v : ι → E) (I : Finset ι) (z : E) :
    invCoordVec v I z ∈ activeSpan v I := by
  exact sum_smul_mem_activeSpan v I _

/-- Inner product of `invCoordVec v I z` with `v i` (`i ∈ I`) for an orthonormal family `v`. -/
theorem inner_invCoordVec_of_mem {v : ι → E} (hv : Orthonormal ℝ v)
    {I : Finset ι} {z : E} {i : ι} (hi : i ∈ I) :
    ⟪invCoordVec v I z, v i⟫_ℝ = (⟪v i, z⟫_ℝ)⁻¹ := by
  classical
  rw [invCoordVec_def, sum_inner]
  have hterm : ∀ j ∈ I, ⟪(⟪v j, z⟫_ℝ)⁻¹ • v j, v i⟫_ℝ =
      if j = i then (⟪v i, z⟫_ℝ)⁻¹ else 0 := fun j _ ↦ by
    rw [inner_smul_left, starRingEnd_apply, star_trivial]
    split_ifs with hji
    · subst hji; rw [real_inner_self_eq_norm_sq, hv.1 j, one_pow, mul_one]
    · rw [hv.2 hji, mul_zero]
  rw [Finset.sum_congr rfl hterm]; simp [hi]

/-- Pairing `invCoordVec v I z` against `z` yields `I.card` when all `I`-coordinates of `z`
are nonzero. -/
theorem inner_invCoordVec_self {v : ι → E} {I : Finset ι} {z : E}
    (hz : ∀ i ∈ I, ⟪v i, z⟫_ℝ ≠ 0) :
    ⟪invCoordVec v I z, z⟫_ℝ = (I.card : ℝ) := by
  rw [invCoordVec_def, sum_inner,
    Finset.sum_congr rfl fun i hi ↦ by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, inv_mul_cancel₀ (hz i hi)]]
  simp

/-- When `I` is nonempty and all `I`-coordinates of `z` are nonzero, `invCoordVec v I z ≠ 0`. -/
theorem invCoordVec_ne_zero {v : ι → E} {I : Finset ι} (hI : I.Nonempty)
    {z : E} (hz : ∀ i ∈ I, ⟪v i, z⟫_ℝ ≠ 0) :
    invCoordVec v I z ≠ 0 := by
  intro h0
  have hcard : (I.card : ℝ) = 0 := by rw [← inner_invCoordVec_self hz, h0, inner_zero_left]
  exact Nat.cast_ne_zero.mpr hI.card_ne_zero hcard

end OrthonormalCoordinates

section TangencyAndCriticality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

private theorem hasFDerivAt_abs_inner (y p : E) (hp : ⟪y, p⟫_ℝ ≠ 0) :
    HasFDerivAt (fun z ↦ |⟪y, z⟫_ℝ|) ((|⟪y, p⟫_ℝ| / ⟪y, p⟫_ℝ) • innerSL ℝ y) p := by
  have hlin : HasFDerivAt (fun z ↦ ⟪y, z⟫_ℝ) (innerSL ℝ y) p := (innerSL ℝ y).hasFDerivAt
  rcases hp.lt_or_gt with hneg | hpos
  · have hev : (fun z ↦ |⟪y, z⟫_ℝ|) =ᶠ[nhds p] fun z ↦ -⟪y, z⟫_ℝ := by
      filter_upwards [(isOpen_lt (innerSL ℝ y).continuous continuous_const).mem_nhds hneg] with z hz
      exact abs_of_neg hz
    rw [show |⟪y, p⟫_ℝ| / ⟪y, p⟫_ℝ = -1 by
      rw [abs_of_neg hneg, neg_div, div_self (ne_of_lt hneg)], neg_one_smul]
    exact hlin.neg.congr_of_eventuallyEq hev
  · have hev : (fun z ↦ |⟪y, z⟫_ℝ|) =ᶠ[nhds p] fun z ↦ ⟪y, z⟫_ℝ := by
      filter_upwards [(isOpen_lt continuous_const (innerSL ℝ y).continuous).mem_nhds hpos] with z hz
      exact abs_of_pos hz
    rw [show |⟪y, p⟫_ℝ| / ⟪y, p⟫_ℝ = 1 by
      rw [abs_of_pos hpos, div_self (ne_of_gt hpos)], one_smul]
    exact hlin.congr_of_eventuallyEq hev

/-- Fréchet derivative of `weightedCoordQuad v I p` at any point `z : E`. -/
theorem hasFDerivAt_weightedCoordQuad (v : ι → E) (I : Finset ι) (p z : E) :
    HasFDerivAt (weightedCoordQuad v I p)
      (∑ i ∈ I, ((2 * ⟪v i, z⟫_ℝ) / ⟪v i, p⟫_ℝ ^ 2) • innerSL ℝ (v i)) z := by
  have hsum : HasFDerivAt
      (∑ i ∈ I, fun x : E ↦ ⟪v i, x⟫_ℝ ^ 2 / ⟪v i, p⟫_ℝ ^ 2)
      (∑ i ∈ I, ((2 * ⟪v i, z⟫_ℝ) / ⟪v i, p⟫_ℝ ^ 2) • innerSL ℝ (v i)) z := by
    refine HasFDerivAt.sum fun i _ ↦ ?_
    have hsq : HasFDerivAt (fun x : E ↦ ⟪v i, x⟫_ℝ ^ 2)
        ((2 * ⟪v i, z⟫_ℝ) • innerSL ℝ (v i)) z := by
      simpa [Nat.cast_ofNat, pow_one] using ((innerSL ℝ (v i)).hasFDerivAt).pow 2
    have hmul := hsq.mul_const (⟪v i, p⟫_ℝ ^ 2)⁻¹
    have hfn : (fun y : E ↦ ⟪v i, y⟫_ℝ ^ 2 * (⟪v i, p⟫_ℝ ^ 2)⁻¹) =
        fun x : E ↦ ⟪v i, x⟫_ℝ ^ 2 / ⟪v i, p⟫_ℝ ^ 2 := by
      ext x; exact (div_eq_mul_inv _ _).symm
    have hsc : (⟪v i, p⟫_ℝ ^ 2)⁻¹ • ((2 * ⟪v i, z⟫_ℝ) • innerSL ℝ (v i)) =
        ((2 * ⟪v i, z⟫_ℝ) / ⟪v i, p⟫_ℝ ^ 2) • innerSL ℝ (v i) := by
      rw [smul_smul]; congr 1; ring
    rwa [hfn, hsc] at hmul
  have hfun : (∑ i ∈ I, fun x : E ↦ ⟪v i, x⟫_ℝ ^ 2 / ⟪v i, p⟫_ℝ ^ 2) =
      weightedCoordQuad v I p := by
    ext x; simp [weightedCoordQuad_def]
  rwa [hfun] at hsum

/-- Fréchet derivative of `weightedCoordQuad v I p` at the reference point `p` itself. -/
theorem hasFDerivAt_weightedCoordQuad_self {v : ι → E} {I : Finset ι} {p : E}
    (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) :
    HasFDerivAt (weightedCoordQuad v I p) ((2 : ℝ) • innerSL ℝ (invCoordVec v I p)) p := by
  have h := hasFDerivAt_weightedCoordQuad v I p p
  have heq : (∑ i ∈ I, ((2 * ⟪v i, p⟫_ℝ) / ⟪v i, p⟫_ℝ ^ 2) • innerSL ℝ (v i)) =
      (2 : ℝ) • innerSL ℝ (invCoordVec v I p) := by
    ext w
    simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      invCoordVec_def, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpi : ⟪v i, p⟫_ℝ ≠ 0 := hp i hi
    field_simp [hpi]
  rwa [heq] at h

/-- Factorization of `coordAbsProd v I z` isolating a single coordinate `i ∈ I`. -/
theorem coordAbsProd_partial_factor (v : ι → E) {I : Finset ι} [DecidableEq ι]
    {i : ι} (hi : i ∈ I) (z : E) :
    coordAbsProd v I z = |⟪v i, z⟫_ℝ| * coordAbsProd v (I.erase i) z := by
  rw [coordAbsProd_def, coordAbsProd_def, ← Finset.mul_prod_erase I _ hi]

/-- On `coordAbsProdLevelSet v I p`, isolating coordinate `i ∈ I` recovers `coordAbsProd v I p`. -/
theorem coordAbsProd_partial_factor_of_mem_levelSet {v : ι → E} {I : Finset ι} [DecidableEq ι]
    {p z : E} (hz : z ∈ coordAbsProdLevelSet v I p) {i : ι} (hi : i ∈ I) :
    |⟪v i, z⟫_ℝ| * coordAbsProd v (I.erase i) z = coordAbsProd v I p := by
  rw [← coordAbsProd_partial_factor v hi z, (mem_coordAbsProdLevelSet_iff.mp hz).2]

/-- Fréchet derivative of `coordAbsProd v I` at a point `p` with nonzero `I`-coordinates. -/
theorem hasFDerivAt_coordAbsProd {v : ι → E} {I : Finset ι} {p : E}
    (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) :
    HasFDerivAt (coordAbsProd v I)
      ((coordAbsProd v I p) • innerSL ℝ (invCoordVec v I p)) p := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hzero : (coordAbsProd v ∅ p) • innerSL ℝ (invCoordVec v ∅ p) = 0 := by simp
    have hconst : HasFDerivAt (fun _ : E ↦ (1 : ℝ)) (0 : E →L[ℝ] ℝ) p :=
      hasFDerivAt_const (1 : ℝ) p
    rw [hzero]
    convert hconst using 1
    ext z; exact coordAbsProd_empty v z
  | @insert a s ha ih =>
    have hpa : ⟪v a, p⟫_ℝ ≠ 0 := hp a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, ⟪v i, p⟫_ℝ ≠ 0 := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hmul := (hasFDerivAt_abs_inner (v a) p hpa).mul (ih hps)
    have hfun : ((fun z : E ↦ |⟪v a, z⟫_ℝ|) * coordAbsProd v s) = coordAbsProd v (insert a s) := by
      ext z; simp [coordAbsProd_def, Finset.prod_insert ha]
    have hprod_p : coordAbsProd v (insert a s) p = |⟪v a, p⟫_ℝ| * coordAbsProd v s p := by
      simp [coordAbsProd_def, Finset.prod_insert ha]
    have hderiv :
        |⟪v a, p⟫_ℝ| • ((coordAbsProd v s p) • innerSL ℝ (invCoordVec v s p)) +
          (coordAbsProd v s p) • ((|⟪v a, p⟫_ℝ| / ⟪v a, p⟫_ℝ) • innerSL ℝ (v a)) =
        (coordAbsProd v (insert a s) p) • innerSL ℝ (invCoordVec v (insert a s) p) := by
      ext w
      simp [invCoordVec_def, Finset.sum_insert ha, hprod_p, div_eq_mul_inv]
      ring
    rw [hfun, hderiv] at hmul
    exact hmul

/-- Directional derivative of `coordAbsProd v I` along `v i` (`i ∈ I`) for an orthonormal
family `v`. -/
theorem fderiv_coordAbsProd_basis {v : ι → E} (hv : Orthonormal ℝ v)
    {I : Finset ι} {p : E} (hp : ∀ j ∈ I, ⟪v j, p⟫_ℝ ≠ 0) {i : ι} (hi : i ∈ I) :
    fderiv ℝ (coordAbsProd v I) p (v i) = coordAbsProd v I p / ⟪v i, p⟫_ℝ := by
  rw [(hasFDerivAt_coordAbsProd hp).fderiv]
  simp [inner_invCoordVec_of_mem hv hi, div_eq_mul_inv]

/-- Fréchet derivative of `coordGeomMean v I` at a point `p` with nonzero `I`-coordinates. -/
theorem hasFDerivAt_coordGeomMean {v : ι → E} {I : Finset ι} {p : E}
    (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) :
    HasFDerivAt (coordGeomMean v I)
      (((I.card : ℝ)⁻¹ * coordGeomMean v I p) • innerSL ℝ (invCoordVec v I p)) p := by
  have hp_ne : coordAbsProd v I p ≠ 0 := coordAbsProd_ne_zero_iff.mpr hp
  have hp_pos : 0 < coordAbsProd v I p := coordAbsProd_pos_iff.mpr hp
  have hrpow := (hasFDerivAt_coordAbsProd hp).rpow_const (p := (I.card : ℝ)⁻¹) (Or.inl hp_ne)
  have hfun : (fun x : E ↦ coordAbsProd v I x ^ (I.card : ℝ)⁻¹) = coordGeomMean v I := rfl
  have hcoeff :
      ((I.card : ℝ)⁻¹ * coordAbsProd v I p ^ ((I.card : ℝ)⁻¹ - 1)) •
        ((coordAbsProd v I p) • innerSL ℝ (invCoordVec v I p)) =
      ((I.card : ℝ)⁻¹ * coordGeomMean v I p) • innerSL ℝ (invCoordVec v I p) := by
    rw [smul_smul]; congr 1
    calc (I.card : ℝ)⁻¹ * coordAbsProd v I p ^ ((I.card : ℝ)⁻¹ - 1) * coordAbsProd v I p
        = (I.card : ℝ)⁻¹ *
            (coordAbsProd v I p ^ ((I.card : ℝ)⁻¹ - 1) * coordAbsProd v I p ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = (I.card : ℝ)⁻¹ * coordAbsProd v I p ^ ((I.card : ℝ)⁻¹ - 1 + 1) := by
          rw [← Real.rpow_add hp_pos]
      _ = (I.card : ℝ)⁻¹ * coordGeomMean v I p := by rw [sub_add_cancel, coordGeomMean_def]
  rw [hfun, hcoeff] at hrpow
  exact hrpow

/-- When `I = ∅`, `coordGeomMean v ∅` is identically `1` and has Fréchet derivative `0`. -/
theorem hasFDerivAt_coordGeomMean_empty (v : ι → E) (p : E) :
    HasFDerivAt (coordGeomMean v ∅) (0 : StrongDual ℝ E) p := by
  have hfun : coordGeomMean v ∅ = fun _ : E ↦ (1 : ℝ) := by
    ext z; exact coordGeomMean_empty v z
  rw [hfun]
  exact hasFDerivAt_const (1 : ℝ) p

/-- `coordGeomMean v I` is differentiable at every point `p` with nonzero `I`-coordinates. -/
theorem differentiableAt_coordGeomMean {v : ι → E} {I : Finset ι} {p : E}
    (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) :
    DifferentiableAt ℝ (coordGeomMean v I) p := by
  exact (hasFDerivAt_coordGeomMean hp).differentiableAt

/-- Proportionality between the Fréchet derivatives of `coordAbsProd v I` and
`weightedCoordQuad v I p` at `p`. -/
theorem fderiv_coordAbsProd_eq_smul_fderiv_weightedCoordQuad {v : ι → E} {I : Finset ι} {p : E}
    (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) :
    fderiv ℝ (coordAbsProd v I) p =
      (coordAbsProd v I p / 2) • fderiv ℝ (weightedCoordQuad v I p) p := by
  rw [(hasFDerivAt_coordAbsProd hp).fderiv, (hasFDerivAt_weightedCoordQuad_self hp).fderiv,
    smul_smul, div_mul_cancel₀ _ two_ne_zero]

/-- Proportionality between the Fréchet derivatives of `coordGeomMean v I` and
`weightedCoordQuad v I p` at `p`. -/
theorem fderiv_coordGeomMean_eq_smul_fderiv_weightedCoordQuad {v : ι → E} {I : Finset ι} {p : E}
    (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) :
    fderiv ℝ (coordGeomMean v I) p =
      ((I.card : ℝ)⁻¹ * coordGeomMean v I p / 2) • fderiv ℝ (weightedCoordQuad v I p) p := by
  rw [(hasFDerivAt_coordGeomMean hp).fderiv, (hasFDerivAt_weightedCoordQuad_self hp).fderiv,
    smul_smul, div_mul_cancel₀ _ two_ne_zero]

/-- The tangent hyperplane `ker (fderiv ℝ (weightedCoordQuad v I p) p)` coincides with
`ker (innerSL ℝ (invCoordVec v I p))`. -/
theorem ker_fderiv_weightedCoordQuad_eq_ker_innerSL {v : ι → E} {I : Finset ι} {p : E}
    (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) :
    LinearMap.ker (fderiv ℝ (weightedCoordQuad v I p) p : E →ₗ[ℝ] ℝ) =
      LinearMap.ker (innerSL ℝ (invCoordVec v I p) : E →ₗ[ℝ] ℝ) := by
  rw [(hasFDerivAt_weightedCoordQuad_self hp).fderiv]
  exact LinearMap.ker_smul (innerSL ℝ (invCoordVec v I p) : E →ₗ[ℝ] ℝ) (2 : ℝ) two_ne_zero

/-- The tangent hyperplanes of `coordAbsProd v I` and `weightedCoordQuad v I p` coincide at `p`. -/
theorem ker_fderiv_coordAbsProd_eq_ker_fderiv_weightedCoordQuad {v : ι → E} {I : Finset ι} {p : E}
    (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) :
    LinearMap.ker (fderiv ℝ (coordAbsProd v I) p : E →ₗ[ℝ] ℝ) =
      LinearMap.ker (fderiv ℝ (weightedCoordQuad v I p) p : E →ₗ[ℝ] ℝ) := by
  rw [fderiv_coordAbsProd_eq_smul_fderiv_weightedCoordQuad hp]
  exact LinearMap.ker_smul (fderiv ℝ (weightedCoordQuad v I p) p : E →ₗ[ℝ] ℝ) _
    (div_ne_zero (coordAbsProd_ne_zero_iff.mpr hp) two_ne_zero)

/-- The tangent hyperplanes of `coordGeomMean v I` and `weightedCoordQuad v I p` coincide
at `p`. -/
theorem ker_fderiv_coordGeomMean_eq_ker_fderiv_weightedCoordQuad {v : ι → E} {I : Finset ι}
    {p : E} (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) :
    LinearMap.ker (fderiv ℝ (coordGeomMean v I) p : E →ₗ[ℝ] ℝ) =
      LinearMap.ker (fderiv ℝ (weightedCoordQuad v I p) p : E →ₗ[ℝ] ℝ) := by
  rw [fderiv_coordGeomMean_eq_smul_fderiv_weightedCoordQuad hp]
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp [(hasFDerivAt_weightedCoordQuad_self hp).fderiv]
  · exact LinearMap.ker_smul (fderiv ℝ (weightedCoordQuad v I p) p : E →ₗ[ℝ] ℝ) _
      (div_ne_zero (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hI.card_ne_zero))
        (ne_of_gt (coordGeomMean_pos hp))) two_ne_zero)

/-- When `I` is nonempty and all `I`-coordinates of `p` are nonzero, `coordGeomMean v I` has
non-vanishing directional derivative along `invCoordVec v I p ∈ activeSpan v I`. -/
theorem exists_mem_activeSpan_fderiv_coordGeomMean_ne_zero {v : ι → E} {I : Finset ι}
    (hI : I.Nonempty) {p : E} (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) :
    ∃ w ∈ activeSpan v I, fderiv ℝ (coordGeomMean v I) p w ≠ 0 := by
  refine ⟨invCoordVec v I p, invCoordVec_mem_activeSpan v I p, ?_⟩
  rw [(hasFDerivAt_coordGeomMean hp).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hI.card_ne_zero))
    (ne_of_gt (coordGeomMean_pos hp))) (inner_self_ne_zero.mpr (invCoordVec_ne_zero hI hp))

/-- If `fderiv ℝ Φ p w = c * ⟪invCoordVec v I p, w⟫_ℝ` (`c ≠ 0`) for `w ∈ activeSpan v I`, then
vanishing of `fderiv ℝ Φ p w` forces vanishing of `fderiv ℝ (coordGeomMean v I) p w`. -/
theorem fderiv_coordGeomMean_eq_zero_of_fderiv_eq_inner_invCoordVec {v : ι → E} {I : Finset ι}
    {p : E} (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) {Φ : E → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hΦ : ∀ w ∈ activeSpan v I, fderiv ℝ Φ p w = c * ⟪invCoordVec v I p, w⟫_ℝ)
    {w : E} (hw_span : w ∈ activeSpan v I) (hw : fderiv ℝ Φ p w = 0) :
    fderiv ℝ (coordGeomMean v I) p w = 0 := by
  have hinner : ⟪invCoordVec v I p, w⟫_ℝ = 0 :=
    (mul_eq_zero.mp (by rw [← hΦ w hw_span, hw])).resolve_left hc
  rw [(hasFDerivAt_coordGeomMean hp).fderiv]; simp [hinner]

/-- Constrained critical-point transfer along a subspace `S ≤ activeSpan v I` from any potential
whose Fréchet derivative on `activeSpan v I` is a nonzero multiple of
`⟪invCoordVec v I p, ·⟫_ℝ`. -/
theorem criticalPoint_coordGeomMean_of_fderiv_eq_inner_invCoordVec {v : ι → E} {I : Finset ι}
    {p : E} (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) {Φ : E → ℝ} {c : ℝ} (hc : c ≠ 0)
    {S : Submodule ℝ E} (hS : S ≤ activeSpan v I)
    (hΦ : ∀ w ∈ activeSpan v I, fderiv ℝ Φ p w = c * ⟪invCoordVec v I p, w⟫_ℝ)
    (hcrit : ∀ w ∈ S, fderiv ℝ Φ p w = 0) :
    ∀ w ∈ S, fderiv ℝ (coordGeomMean v I) p w = 0 :=
  fun w hw ↦
    fderiv_coordGeomMean_eq_zero_of_fderiv_eq_inner_invCoordVec hp hc hΦ (hS hw) (hcrit w hw)

/-- Constrained critical-point transfer along a subspace `S ≤ activeSpan v I`, formulated directly
in terms of `HasFDerivAt Φ Φ' p`. -/
theorem criticalPoint_coordGeomMean_of_hasFDerivAt {v : ι → E} {I : Finset ι}
    {p : E} (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) {Φ : E → ℝ} {Φ' : E →L[ℝ] ℝ}
    (hΦ_deriv : HasFDerivAt Φ Φ' p) {c : ℝ} (hc : c ≠ 0)
    {S : Submodule ℝ E} (hS : S ≤ activeSpan v I)
    (hΦ' : ∀ w ∈ activeSpan v I, Φ' w = c * ⟪invCoordVec v I p, w⟫_ℝ)
    (hcrit : ∀ w ∈ S, Φ' w = 0) :
    ∀ w ∈ S, fderiv ℝ (coordGeomMean v I) p w = 0 := by
  rw [← hΦ_deriv.fderiv] at hΦ' hcrit
  exact criticalPoint_coordGeomMean_of_fderiv_eq_inner_invCoordVec hp hc hS hΦ' hcrit

/-- Any curve `γ : ℝ → E` remaining in `activeSpan v I` and differentiable at `0` has
`deriv γ 0 ∈ activeSpan v I`. -/
theorem deriv_mem_activeSpan_of_mem_activeSpan {v : ι → E} {I : Finset ι} {γ : ℝ → E}
    (hγ_diff : DifferentiableAt ℝ γ 0) (hγ_span : ∀ t : ℝ, γ t ∈ activeSpan v I) :
    deriv γ 0 ∈ activeSpan v I := by
  have : FiniteDimensional ℝ (activeSpan v I) :=
    FiniteDimensional.span_of_finite ℝ (I.finite_toSet.image v)
  refine (Submodule.isClosed_of_finiteDimensional (activeSpan v I)).mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp hγ_diff.hasDerivAt) ?_
  refine Filter.Eventually.of_forall fun t ↦ ?_
  rw [slope_def_module]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hγ_span t) (hγ_span 0))

/-- If `Φ : E → ℝ` is differentiable at `γ 0`, `γ : ℝ → E` is differentiable at `0`, and
`Φ ∘ γ` is constant, then `fderiv ℝ Φ (γ 0) (deriv γ 0) = 0`. -/
theorem fderiv_comp_deriv_eq_zero_of_const {Φ : E → ℝ} {γ : ℝ → E}
    (hΦ_diff : DifferentiableAt ℝ Φ (γ 0)) (hγ_diff : DifferentiableAt ℝ γ 0)
    (hconst : ∀ t : ℝ, Φ (γ t) = Φ (γ 0)) :
    fderiv ℝ Φ (γ 0) (deriv γ 0) = 0 :=
  (hΦ_diff.hasFDerivAt.comp_hasDerivAt 0 hγ_diff.hasDerivAt).unique
    ((hasDerivAt_const (0 : ℝ)
      (Φ (γ 0))).congr_of_eventuallyEq (Filter.Eventually.of_forall hconst))

/-- Along any smooth curve `γ : ℝ → E` in `activeSpan v I` with `γ 0 = p` on which a potential
`Φ` with `fderiv ℝ Φ p w = c * ⟪invCoordVec v I p, w⟫_ℝ` (`c ≠ 0`) is constant, the coordinate
geometric mean `t ↦ coordGeomMean v I (γ t)` has zero first derivative at `0`. -/
theorem hasDerivAt_coordGeomMean_comp_eq_zero_of_const_levelSet {v : ι → E} {I : Finset ι}
    {p : E} (hp : ∀ i ∈ I, ⟪v i, p⟫_ℝ ≠ 0) {Φ : E → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hΦ_diff : DifferentiableAt ℝ Φ p)
    (hΦ : ∀ w ∈ activeSpan v I, fderiv ℝ Φ p w = c * ⟪invCoordVec v I p, w⟫_ℝ)
    {γ : ℝ → E} (hγ0 : γ 0 = p) (hγ_diff : DifferentiableAt ℝ γ 0)
    (hγ_span : ∀ t : ℝ, γ t ∈ activeSpan v I) (hγ_const : ∀ t : ℝ, Φ (γ t) = Φ p) :
    HasDerivAt (fun t ↦ coordGeomMean v I (γ t)) 0 0 := by
  have hΦ_tan : fderiv ℝ Φ p (deriv γ 0) = 0 := by
    simpa [hγ0] using fderiv_comp_deriv_eq_zero_of_const (hγ0 ▸ hΦ_diff) hγ_diff
      fun t ↦ by rw [hγ_const t, hγ0]
  have hmean_tan : fderiv ℝ (coordGeomMean v I) p (deriv γ 0) = 0 :=
    fderiv_coordGeomMean_eq_zero_of_fderiv_eq_inner_invCoordVec hp hc hΦ
      (deriv_mem_activeSpan_of_mem_activeSpan hγ_diff hγ_span) hΦ_tan
  have hcomp : HasDerivAt (coordGeomMean v I ∘ γ)
      (fderiv ℝ (coordGeomMean v I) (γ 0) (deriv γ 0)) 0 :=
    (differentiableAt_coordGeomMean (hγ0.symm ▸ hp)).hasFDerivAt.comp_hasDerivAt 0
      hγ_diff.hasDerivAt
  have hzero : fderiv ℝ (coordGeomMean v I) (γ 0) (deriv γ 0) = 0 := by simpa [hγ0] using hmean_tan
  rwa [hzero] at hcomp

/-- Non-degenerate two-dimensional Euclidean witness on `EuclideanSpace ℝ (Fin 2)` exhibiting a
non-diagonal point `p` with distinct nonzero coordinates and a smooth curve `γ` with nonzero
velocity `deriv γ 0 ≠ 0` remaining on `weightedQuadLevelSet v Finset.univ p` along which
`coordGeomMean v Finset.univ (γ t)` has vanishing first derivative at `0`. -/
theorem exists_levelSetTangency_witness_finTwo :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ v ∧ p ∈ weightedQuadLevelSet v Finset.univ p ∧
      (∀ i : Fin 2, ⟪v i, p⟫_ℝ ≠ 0) ∧ ⟪v 0, p⟫_ℝ ≠ ⟪v 1, p⟫_ℝ ∧
      Differentiable ℝ γ ∧ γ 0 = p ∧
      (∀ t : ℝ, γ t ∈ weightedQuadLevelSet v Finset.univ p) ∧
      deriv γ 0 ≠ 0 ∧ HasDerivAt (fun t : ℝ ↦ coordGeomMean v Finset.univ (γ t)) 0 0 := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hv : Orthonormal ℝ v := EuclideanSpace.orthonormal_single
  let p : EuclideanSpace ℝ (Fin 2) := (1 : ℝ) • v 0 + (2 : ℝ) • v 1
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (Real.cos t - Real.sin t) • v 0 + (2 * (Real.cos t + Real.sin t)) • v 1
  have hv01 : ⟪v 0, v 1⟫_ℝ = 0 := hv.2 (by decide)
  have hv10 : ⟪v 1, v 0⟫_ℝ = 0 := hv.2 (by decide)
  have hp0 : ⟪v 0, p⟫_ℝ = 1 := by simp [p, inner_add_right, inner_smul_right, hv.1 0, hv01]
  have hp1 : ⟪v 1, p⟫_ℝ = 2 := by simp [p, inner_add_right, inner_smul_right, hv.1 1, hv10]
  have hp_ne : ∀ i : Fin 2, ⟪v i, p⟫_ℝ ≠ 0 := fun i ↦ by fin_cases i <;> simp [hp0, hp1]
  have hspan : ∀ a b : ℝ, a • v 0 + b • v 1 ∈ activeSpan v Finset.univ := fun a b ↦
    Submodule.add_mem _ (Submodule.smul_mem _ _ (v_mem_activeSpan (Finset.mem_univ 0)))
      (Submodule.smul_mem _ _ (v_mem_activeSpan (Finset.mem_univ 1)))
  have hγ_quad : ∀ t : ℝ, weightedCoordQuad v Finset.univ p (γ t) =
      ((Finset.univ : Finset (Fin 2)).card : ℝ) := fun t ↦ by
    have h0 : ⟪v 0, γ t⟫_ℝ = Real.cos t - Real.sin t := by
      simp [γ, inner_add_right, inner_smul_right, hv.1 0, hv01]
    have h1 : ⟪v 1, γ t⟫_ℝ = 2 * (Real.cos t + Real.sin t) := by
      simp [γ, inner_add_right, inner_smul_right, hv.1 1, hv10]
    rw [weightedCoordQuad_def, Fin.sum_univ_two, h0, h1, hp0, hp1]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    have htrig := Real.sin_sq_add_cos_sq t
    linarith [show (Real.cos t - Real.sin t) ^ 2 / (1 : ℝ) ^ 2 +
        (2 * (Real.cos t + Real.sin t)) ^ 2 / (2 : ℝ) ^ 2 =
        2 * (Real.sin t ^ 2 + Real.cos t ^ 2) by ring]
  have hγ_deriv_at : ∀ t : ℝ, HasDerivAt γ ((-Real.sin t - Real.cos t) • v 0 +
      (2 * (-Real.sin t + Real.cos t)) • v 1) t := fun t ↦
    (((Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t)).smul_const (v 0)).add
      ((((Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)).const_mul 2).smul_const (v 1))
  have hγ_diff : Differentiable ℝ γ := fun t ↦ (hγ_deriv_at t).differentiableAt
  have hγ0 : γ 0 = p := by simp [γ, p]
  have hderiv0 : deriv γ 0 = (-1 : ℝ) • v 0 + (2 : ℝ) • v 1 := by simpa using (hγ_deriv_at 0).deriv
  have hderiv0_ne : deriv γ 0 ≠ 0 := by
    intro h0
    have hinner : ⟪v 0, deriv γ 0⟫_ℝ = 0 := by rw [h0, inner_zero_right]
    rw [hderiv0] at hinner
    simp [inner_add_right, inner_smul_right, hv.1 0, hv01] at hinner
  have hp_all : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ⟪v i, p⟫_ℝ ≠ 0 := fun i _ ↦ hp_ne i
  refine ⟨v, p, γ, hv, self_mem_weightedQuadLevelSet (hspan 1 2) hp_all, hp_ne,
    by rw [hp0, hp1]; norm_num, hγ_diff, hγ0, fun t ↦ ⟨hspan _ _, hγ_quad t⟩, hderiv0_ne, ?_⟩
  exact hasDerivAt_coordGeomMean_comp_eq_zero_of_const_levelSet hp_all two_ne_zero
    (hasFDerivAt_weightedCoordQuad_self hp_all).differentiableAt
    (fun w _ ↦ by rw [(hasFDerivAt_weightedCoordQuad_self hp_all).fderiv]; simp)
    hγ0 (hγ_diff 0) (fun t ↦ hspan _ _) (fun t ↦ by rw [hγ_quad t, weightedCoordQuad_self hp_all])

-- Non-vacuity witness for `criticalPoint_coordGeomMean_of_fderiv_eq_inner_invCoordVec` and
-- `criticalPoint_coordGeomMean_of_hasFDerivAt` on a nontrivial tangent subspace `S ≠ ⊥`.
example :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      S ≠ ⊥ ∧ S ≤ activeSpan v Finset.univ ∧
      (∀ w ∈ S, fderiv ℝ (coordGeomMean v Finset.univ) p w = 0) := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hv : Orthonormal ℝ v := EuclideanSpace.orthonormal_single
  have hv01 : ⟪v 0, v 1⟫_ℝ = 0 := hv.2 (by decide)
  have hv10 : ⟪v 1, v 0⟫_ℝ = 0 := hv.2 (by decide)
  let p : EuclideanSpace ℝ (Fin 2) := (1 : ℝ) • v 0 + (2 : ℝ) • v 1
  let d : EuclideanSpace ℝ (Fin 2) := (-1 : ℝ) • v 0 + (2 : ℝ) • v 1
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {d}
  have hp0 : ⟪v 0, p⟫_ℝ = 1 := by simp [p, inner_add_right, inner_smul_right, hv.1 0, hv01]
  have hp1 : ⟪v 1, p⟫_ℝ = 2 := by simp [p, inner_add_right, inner_smul_right, hv.1 1, hv10]
  have hp_all : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ⟪v i, p⟫_ℝ ≠ 0 := fun i _ ↦ by
    fin_cases i <;> simp [hp0, hp1]
  have hd_ne : d ≠ 0 := by
    intro h0
    have hinner : ⟪v 0, d⟫_ℝ = 0 := by rw [h0, inner_zero_right]
    simp [d, inner_add_right, inner_smul_right, hv.1 0, hv01] at hinner
  have hS_ne : S ≠ ⊥ := by
    intro hbot
    have hd_mem : d ∈ S := Submodule.subset_span (Set.mem_singleton d)
    rw [hbot, Submodule.mem_bot] at hd_mem
    exact hd_ne hd_mem
  have hd_span : d ∈ activeSpan v Finset.univ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (v_mem_activeSpan (Finset.mem_univ 0)))
      (Submodule.smul_mem _ _ (v_mem_activeSpan (Finset.mem_univ 1)))
  have hS_le : S ≤ activeSpan v Finset.univ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd_span)
  have hΦ_deriv := hasFDerivAt_weightedCoordQuad_self hp_all
  have hd_crit : ((2 : ℝ) • innerSL ℝ (invCoordVec v Finset.univ p)) d = 0 := by
    simp [invCoordVec_def, Fin.sum_univ_two, hp0, hp1, d, inner_add_right, inner_smul_right,
      hv.1 0, hv.1 1, hv01, hv10]
  have hcrit : ∀ w ∈ S, ((2 : ℝ) • innerSL ℝ (invCoordVec v Finset.univ p)) w = 0 := by
    intro w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [map_smul, hd_crit]
  exact ⟨v, p, S, hS_ne, hS_le,
    criticalPoint_coordGeomMean_of_hasFDerivAt hp_all hΦ_deriv two_ne_zero hS_le
      (fun w _ ↦ by simp) hcrit⟩

end TangencyAndCriticality

end PaperLib.InnerProductSpace
