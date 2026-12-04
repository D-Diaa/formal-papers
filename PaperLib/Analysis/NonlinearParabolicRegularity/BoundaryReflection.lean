module

public import PaperLib.Analysis.NonlinearParabolicRegularity.DivergenceC1Regularity

/-!
# Coordinate Reflection Geometry, Half-Space Cutoffs, and Even Neumann Reflection Regularity

Under standard Lean axioms, coordinate reflection geometry, smooth one-sided half-space cutoffs,
and even Neumann reflection upgrading interior `C^{1,1/2}` divergence-form regularity
(`PaperLib.exists_contDiffOn_one_and_holder_gradient_of_raw`) to flat Neumann boundaries. Odd
Dirichlet reflection and orthogonal 90°-corner mixed Dirichlet–Neumann double reflection are
developed in `DirichletReflection` and `CornerReflection`, respectively.

## Main declarations

* `TauCeti.PDE.coordReflectLin`, `TauCeti.PDE.coordReflect`, `TauCeti.PDE.coordReflectHomeo`:
  linear and affine coordinate reflections across `{x k = c}` with isometry, volume-preservation,
  and block-diagonal coefficient reflection lemmas (`uniformlyEllipticOn_evenReflect`,
  `holderOnWith_matrixBilinearForm_evenReflect`).
* `TauCeti.PDE.halfSpaceCutoff`: smooth one-sided cutoff vanishing on `{x k ≤ c + ε}` and equal
  to `1` on `{c + 2ε ≤ x k}`, with derivative and support bounds.
* `TauCeti.PDE.hasWeakFDerivOn_evenReflect_open`, `TauCeti.PDE.weak_pde_evenReflect_open`:
  preservation of `W^{1,2}` weak derivatives and Neumann divergence-form weak equations under
  even reflection across `{x k = c}` with zero trace hypothesis.
* `TauCeti.PDE.exists_even_c1_holder_of_halfBall_neumann`: flat Neumann boundary regularity on a
  half-ball, yielding a `C¹` representative with `1/2`-Hölder gradient and `∂_k g = 0` on
  `{x k = c}`.
-/

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace TauCeti.PDE

noncomputable section

/-! ### Part 1: Coordinate reflection geometry and smooth half-space cutoffs -/

section CoordinateReflection

variable {m : ℕ}

/-- Linear reflection across the coordinate hyperplane `{v k = 0}` as a linear isometry equivalence
on `EuclideanSpace ℝ (Fin (m + 1))`. -/
public def coordReflectLin (k : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := by
  let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single k (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    LinearMap.id - (2 : ℝ) • ((innerSL ℝ e).toLinearMap.smulRight e)
  have hf_apply : ∀ v, f v = v - (2 * v k) • e := fun v => by
    simp [f, e, EuclideanSpace.inner_single_left, mul_smul]
  have hf_invol : ∀ v, f (f v) = v := fun v => by
    rw [hf_apply, hf_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.ofLp_single,
      Pi.single_eq_same, mul_one]
    have h1 : 2 * (v k - 2 * v k) = -(2 * v k) := by ring
    rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hf_norm : ∀ v, ‖f v‖ = ‖v‖ := fun v => by
    have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single, norm_one, mul_one, sq_abs,
        inner_smul_right, EuclideanSpace.inner_single_right]
      simp only [starRingEnd_apply, star_trivial, one_mul]
      ring
    nlinarith [norm_nonneg (f v), norm_nonneg v]
  exact { LinearEquiv.ofInvolutive f hf_invol with norm_map' := hf_norm }

/-- Explicit formula for the linear coordinate reflection across `{v k = 0}`. -/
public theorem coordReflectLin_apply (k : Fin (m + 1)) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    coordReflectLin k v = v - (2 * v k) • EuclideanSpace.single k (1 : ℝ) := by
  change ((LinearMap.id : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) -
    (2 : ℝ) • ((innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).toLinearMap.smulRight
      (EuclideanSpace.single k (1 : ℝ)))) v = _
  simp [EuclideanSpace.inner_single_left, mul_smul]

/-- Coordinate evaluation of `coordReflectLin k`: negates coordinate `k` and fixes all others. -/
@[simp] public theorem coordReflectLin_apply_coord (k i : Fin (m + 1))
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    coordReflectLin k v i = if i = k then -v i else v i := by
  rw [coordReflectLin_apply]
  by_cases hik : i = k
  · subst hik
    simp
    ring
  · simp [hik]

/-- Linear coordinate reflection `coordReflectLin k` is an involution. -/
@[simp] public theorem coordReflectLin_invol (k : Fin (m + 1))
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    coordReflectLin k (coordReflectLin k v) = v := by
  ext i
  rw [coordReflectLin_apply_coord, coordReflectLin_apply_coord]
  split_ifs <;> ring

/-- Linear coordinate reflection `coordReflectLin k` is self-inverse. -/
@[simp] public theorem coordReflectLin_symm_eq (k : Fin (m + 1)) :
    (coordReflectLin k).symm = coordReflectLin k := by
  refine LinearIsometryEquiv.ext fun v => (coordReflectLin k).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, coordReflectLin_invol]

/-- Action of `coordReflectLin k` on standard basis vectors `EuclideanSpace.single i 1`. -/
public theorem coordReflectLin_single (k i : Fin (m + 1)) :
    coordReflectLin k (EuclideanSpace.single i (1 : ℝ)) =
      (if i = k then (-1 : ℝ) else 1) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [coordReflectLin_apply_coord, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single]
  by_cases hji : j = i
  · subst hji
    by_cases hik : j = k <;> simp [hik]
  · simp [Pi.single_eq_of_ne hji]

/-- Self-adjointness of `coordReflectLin k` with respect to the Euclidean inner product. -/
public theorem coordReflectLin_inner_left (k : Fin (m + 1))
    (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪coordReflectLin k u, v⟫_ℝ = ⟪u, coordReflectLin k v⟫_ℝ := by
  conv_rhs => rw [← coordReflectLin_invol k u]
  exact ((coordReflectLin k).inner_map_map (coordReflectLin k u) v).symm

/-- Affine reflection across the hyperplane `{x k = c}`: sends `x k ↦ 2c - x k` and fixes all
other coordinates. -/
public def coordReflect (k : Fin (m + 1)) (c : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  coordReflectLin k x + (2 * c) • EuclideanSpace.single k (1 : ℝ)

/-- Coordinate evaluation of `coordReflect k c`: sends `x k` to `2 * c - x k` and fixes all other
coordinates. -/
@[simp] public theorem coordReflect_apply_coord (k i : Fin (m + 1)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    coordReflect k c x i = if i = k then 2 * c - x k else x i := by
  rw [coordReflect, PiLp.add_apply, coordReflectLin_apply_coord, PiLp.smul_apply, smul_eq_mul,
    PiLp.ofLp_single]
  by_cases hik : i = k
  · subst hik
    simp
    ring
  · simp [hik]

/-- Affine coordinate reflection `coordReflect k c` is an involution. -/
@[simp] public theorem coordReflect_invol (k : Fin (m + 1)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    coordReflect k c (coordReflect k c x) = x := by
  ext i
  rw [coordReflect_apply_coord, coordReflect_apply_coord]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- Affine reflections across distinct coordinate hyperplanes commute. -/
public theorem coordReflect_comm {k₁ k₂ : Fin (m + 1)} (hne : k₁ ≠ k₂) (c₁ c₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    coordReflect k₁ c₁ (coordReflect k₂ c₂ x) = coordReflect k₂ c₂ (coordReflect k₁ c₁ x) := by
  ext i
  rw [coordReflect_apply_coord, coordReflect_apply_coord, coordReflect_apply_coord,
    coordReflect_apply_coord]
  by_cases h1 : i = k₁
  · subst h1
    simp [hne]
  · by_cases h2 : i = k₂
    · subst h2
      simp [hne.symm]
    · simp [h1, h2]

/-- Points on the hyperplane `{x k = c}` are fixed by `coordReflect k c`. -/
public theorem coordReflect_self_of_eq (k : Fin (m + 1)) {c : ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x k = c) :
    coordReflect k c x = x := by
  ext i
  rw [coordReflect_apply_coord]
  split_ifs with hik
  · subst hik; linarith
  · rfl

/-- Affine coordinate reflection `coordReflect k c` is an isometry. -/
public theorem coordReflect_isometry (k : Fin (m + 1)) (c : ℝ) :
    Isometry (coordReflect k c) :=
  (isometry_add_right ((2 * c) • EuclideanSpace.single k (1 : ℝ))).comp
    (coordReflectLin k).isometry

/-- Affine coordinate reflection `coordReflect k c` preserves Euclidean distance. -/
public theorem coordReflect_dist (k : Fin (m + 1)) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    dist (coordReflect k c x) (coordReflect k c y) = dist x y :=
  (coordReflect_isometry k c).dist_eq x y

/-- Affine coordinate reflection `coordReflect k c` preserves extended distance. -/
public theorem coordReflect_edist (k : Fin (m + 1)) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    edist (coordReflect k c x) (coordReflect k c y) = edist x y :=
  (coordReflect_isometry k c).edist_eq x y

/-- A ball centered on `{x k = c}` is invariant under `coordReflect k c`. -/
public theorem coordReflect_mem_ball_iff {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c : ℝ}
    {k : Fin (m + 1)} (hx₀ : x₀ k = c) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    coordReflect k c x ∈ ball x₀ R ↔ x ∈ ball x₀ R := by
  rw [mem_ball, mem_ball]
  conv_lhs => rw [← coordReflect_self_of_eq k hx₀]
  rw [coordReflect_dist]

/-- The Fréchet derivative of `coordReflect k c` at any point is `coordReflectLin k`. -/
public theorem coordReflect_hasFDerivAt (k : Fin (m + 1)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt (coordReflect k c) (coordReflectLin k).toContinuousLinearMap x :=
  ((coordReflectLin k).toContinuousLinearMap.hasFDerivAt (x := x)).add_const
    ((2 * c) • EuclideanSpace.single k (1 : ℝ))

/-- Affine coordinate reflection `coordReflect k c` is smooth (`C^∞`). -/
public theorem coordReflect_contDiff (k : Fin (m + 1)) (c : ℝ) :
    ContDiff ℝ ∞ (coordReflect k c) :=
  (coordReflectLin k).toContinuousLinearMap.contDiff.add contDiff_const

/-- Affine coordinate reflection `coordReflect k c` is continuous. -/
public theorem coordReflect_continuous (k : Fin (m + 1)) (c : ℝ) :
    Continuous (coordReflect k c) :=
  (coordReflect_isometry k c).continuous

/-- Homeomorphism implementing coordinate reflection across `{x k = c}`. -/
public def coordReflectHomeo (k : Fin (m + 1)) (c : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₜ EuclideanSpace ℝ (Fin (m + 1)) where
  toFun := coordReflect k c
  invFun := coordReflect k c
  left_inv := coordReflect_invol k c
  right_inv := coordReflect_invol k c
  continuous_toFun := coordReflect_continuous k c
  continuous_invFun := coordReflect_continuous k c

/-- Evaluating `coordReflectHomeo k c` agrees with `coordReflect k c`. -/
@[simp] public theorem coordReflectHomeo_apply (k : Fin (m + 1)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    coordReflectHomeo k c x = coordReflect k c x := by
  rw [coordReflectHomeo]; rfl

/-- Evaluating the inverse `(coordReflectHomeo k c).symm` agrees with `coordReflect k c`. -/
@[simp] public theorem coordReflectHomeo_symm_apply (k : Fin (m + 1)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (coordReflectHomeo k c).symm x = coordReflect k c x := by
  rw [coordReflectHomeo]; rfl

/-- Affine coordinate reflection `coordReflect k c` is a measurable embedding. -/
public theorem coordReflect_measurableEmbedding (k : Fin (m + 1)) (c : ℝ) :
    MeasurableEmbedding (coordReflect k c) :=
  (coordReflectHomeo k c).toMeasurableEquiv.measurableEmbedding

/-- Affine coordinate reflection `coordReflect k c` preserves Lebesgue measure. -/
public theorem coordReflect_measurePreserving (k : Fin (m + 1)) (c : ℝ) :
    MeasurePreserving (coordReflect k c) volume volume :=
  (measurePreserving_add_right volume ((2 * c) • EuclideanSpace.single k (1 : ℝ))).comp
    (coordReflectLin k).measurePreserving

/-- Reflecting a point across `{x k = c}` moves it closer to any point on the opposite side. -/
public theorem coordReflect_dist_le_of_opp_side (k : Fin (m + 1)) {c : ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : c ≤ x k) (hy : y k ≤ c) :
    dist x (coordReflect k c y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  by_cases hik : i = k
  · subst hik
    simp only [PiLp.sub_apply, coordReflect_apply_coord, ite_true,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  · simp [PiLp.sub_apply, coordReflect_apply_coord, hik]

/-- Reflecting a point across `{x k = c}` does not increase extended distance to any point on the
opposite side. -/
public theorem coordReflect_edist_le_of_opp_side (k : Fin (m + 1)) {c : ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hx : c ≤ x k) (hy : y k ≤ c) :
    edist x (coordReflect k c y) ≤ edist x y := by
  rw [edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal (coordReflect_dist_le_of_opp_side k hx hy)

/-- A `k`-block-diagonal matrix is invariant under conjugation by `coordReflectLin k`. -/
public theorem matrixBilinearForm_coordReflectLin
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {k : Fin (m + 1)}
    (hbd : ∀ j : Fin (m + 1), j ≠ k → A k j = 0 ∧ A j k = 0)
    (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    matrixBilinearForm A (coordReflectLin k u) (coordReflectLin k v) =
      matrixBilinearForm A u v := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coordReflectLin_apply_coord, coordReflectLin_apply_coord]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst hik; subst hjk; simp
  · subst hik; simp [(hbd j hjk).1]
  · subst hjk; simp [(hbd i hik).2]
  · simp [hik, hjk]

/-- Uniform ellipticity is preserved by even reflection across `{x k = c}`. -/
public theorem uniformlyEllipticOn_evenReflect
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c lam Lam : ℝ} {k : Fin (m + 1)}
    (hx₀ : x₀ k = c)
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : UniformlyEllipticOn (ball x₀ R) A lam Lam) :
    UniformlyEllipticOn (ball x₀ R)
      (fun x => if c ≤ x k then A x else A (coordReflect k c x)) lam Lam := by
  obtain ⟨hlo, hle, _⟩ := uniformlyEllipticOn_iff.1 hA
  refine uniformlyEllipticOn_iff.2 ⟨hlo, hle, fun x hx => ?_⟩
  by_cases hxk : c ≤ x k
  · simp only [ite_eq_left hxk]
    exact ⟨hA.lower_bound hx, hA.upper_bound hx⟩
  · simp only [ite_eq_right hxk]
    have hx' : coordReflect k c x ∈ ball x₀ R := (coordReflect_mem_ball_iff hx₀ x).2 hx
    exact ⟨hA.lower_bound hx', hA.upper_bound hx'⟩

/-- `1/2`-Hölder continuity of `x ↦ matrixBilinearForm (A x)` is preserved with the exact same
constant under even reflection across `{x k = c}`. -/
public theorem holderOnWith_matrixBilinearForm_evenReflect
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c : ℝ} {Ka : ℝ≥0} {k : Fin (m + 1)}
    (hx₀ : x₀ k = c)
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : HolderOnWith Ka ((1 / 2 : ℝ).toNNReal) (fun x => matrixBilinearForm (A x)) (ball x₀ R)) :
    HolderOnWith Ka ((1 / 2 : ℝ).toNNReal)
      (fun x => matrixBilinearForm (if c ≤ x k then A x else A (coordReflect k c x)))
      (ball x₀ R) := by
  intro x hx y hy
  by_cases hxk : c ≤ x k <;> by_cases hyk : c ≤ y k
  · simp only [ite_eq_left hxk, ite_eq_left hyk]
    exact hA x hx y hy
  · simp only [ite_eq_left hxk, ite_eq_right hyk]
    have hy' : coordReflect k c y ∈ ball x₀ R := (coordReflect_mem_ball_iff hx₀ y).2 hy
    refine (hA x hx (coordReflect k c y) hy').trans ?_
    gcongr
    exact coordReflect_edist_le_of_opp_side k hxk (le_of_not_ge hyk)
  · simp only [ite_eq_right hxk, ite_eq_left hyk]
    have hx' : coordReflect k c x ∈ ball x₀ R := (coordReflect_mem_ball_iff hx₀ x).2 hx
    refine (hA (coordReflect k c x) hx' y hy).trans ?_
    gcongr
    rw [edist_comm, edist_comm x y]
    exact coordReflect_edist_le_of_opp_side k hyk (le_of_not_ge hxk)
  · simp only [ite_eq_right hxk, ite_eq_right hyk]
    have hx' : coordReflect k c x ∈ ball x₀ R := (coordReflect_mem_ball_iff hx₀ x).2 hx
    have hy' : coordReflect k c y ∈ ball x₀ R := (coordReflect_mem_ball_iff hx₀ y).2 hy
    simpa only [coordReflect_edist] using hA (coordReflect k c x) hx' (coordReflect k c y) hy'

/-- Upper bound on the Lebesgue measure of a coordinate slab inside a ball. -/
private theorem volume_ball_inter_coord_Icc_le
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ} (hR : 0 < R)
    (k : Fin (m + 1)) {a b : ℝ} (hab : a ≤ b) :
    volume {x ∈ ball x₀ R | a ≤ x k ∧ x k ≤ b} ≤
      ENNReal.ofReal ((b - a) * (2 * R) ^ m) := by
  let s : Fin (m + 1) → Set ℝ := fun i =>
    if i = k then Icc a b else Icc (x₀ i - R) (x₀ i + R)
  have hsub : {x ∈ ball x₀ R | a ≤ x k ∧ x k ≤ b} ⊆
      (@WithLp.ofLp 2 (Fin (m + 1) → ℝ)) ⁻¹' (Set.univ.pi s) := by
    intro x hx i _
    by_cases hi : i = k
    · subst hi
      simpa [s] using hx.2
    · simp only [s, ite_eq_right hi, mem_Icc]
      have hdist : |x i - x₀ i| ≤ R := by
        calc |x i - x₀ i| = ‖(x - x₀) i‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) i
          _ ≤ R := by simpa [mem_ball, dist_eq_norm] using hx.1.le
      constructor <;> linarith [(abs_le.1 hdist).1, (abs_le.1 hdist).2]
  have hs_meas : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi fun i => by by_cases hi : i = k <;> simp [s, hi]
  calc volume {x ∈ ball x₀ R | a ≤ x k ∧ x k ≤ b}
      ≤ volume ((@WithLp.ofLp 2 (Fin (m + 1) → ℝ)) ⁻¹' (Set.univ.pi s)) := measure_mono hsub
    _ = volume (Set.univ.pi s) :=
        (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage hs_meas.nullMeasurableSet
    _ = ∏ i : Fin (m + 1), volume (s i) := volume_pi_pi s
    _ = volume (s k) * ∏ i ∈ Finset.univ.erase k, volume (s i) :=
        (Finset.mul_prod_erase Finset.univ (fun i => volume (s i)) (Finset.mem_univ k)).symm
    _ = ENNReal.ofReal (b - a) * ∏ _i ∈ Finset.univ.erase k, ENNReal.ofReal (2 * R) := by
        congr 1
        · simp [s, Real.volume_Icc]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ k := (Finset.mem_erase.1 hi).1
          simp only [s, ite_eq_right hne, Real.volume_Icc]
          congr 1
          ring
    _ = ENNReal.ofReal (b - a) * ENNReal.ofReal (2 * R) ^ m := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_fin, Nat.add_sub_cancel]
    _ = ENNReal.ofReal ((b - a) * (2 * R) ^ m) := by
        rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (sub_nonneg.2 hab)]

/-- The intersection of a ball of positive radius with the coordinate hyperplane `{x k = c}` has
zero Lebesgue measure. -/
public theorem volume_ball_inter_coord_eq_zero
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ} (hR : 0 < R)
    (k : Fin (m + 1)) (c : ℝ) :
    volume {x ∈ ball x₀ R | x k = c} = 0 := by
  refine le_antisymm ?_ bot_le
  calc volume {x ∈ ball x₀ R | x k = c}
      ≤ volume {x ∈ ball x₀ R | c ≤ x k ∧ x k ≤ c} :=
        measure_mono fun x hx => ⟨hx.1, hx.2.ge, hx.2.le⟩
    _ ≤ ENNReal.ofReal ((c - c) * (2 * R) ^ m) :=
        volume_ball_inter_coord_Icc_le hR k le_rfl
    _ = 0 := by simp

/-- Upper bound `δ * (2 * R) ^ m` on the real Lebesgue measure of a thin coordinate slab
`{c < x k ∧ x k < c + δ}` inside `ball x₀ R`. -/
public theorem volume_real_strip_le
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ} (hR : 0 < R)
    (k : Fin (m + 1)) (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real {x ∈ ball x₀ R | c < x k ∧ x k < c + δ} ≤ δ * (2 * R) ^ m := by
  have hle : volume {x ∈ ball x₀ R | c < x k ∧ x k < c + δ} ≤
      ENNReal.ofReal (δ * (2 * R) ^ m) := by
    calc volume {x ∈ ball x₀ R | c < x k ∧ x k < c + δ}
        ≤ volume {x ∈ ball x₀ R | c ≤ x k ∧ x k ≤ c + δ} :=
          measure_mono fun x hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
      _ ≤ ENNReal.ofReal ((c + δ - c) * (2 * R) ^ m) :=
          volume_ball_inter_coord_Icc_le hR k (by linarith)
      _ = ENNReal.ofReal (δ * (2 * R) ^ m) := by ring_nf
  rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ δ * (2 * R) ^ m)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- If `s ⊆ t` and `t \ s` has measure zero, then `s =ᵐ[μ] t`. -/
public theorem ae_eq_set_of_subset_sdiff_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}
    (hsub : s ⊆ t) (hdiff : μ (t \ s) = 0) :
    s =ᵐ[μ] t := by
  have h1 : ∀ᵐ x ∂μ, x ∉ t \ s := by
    rw [ae_iff]
    convert hdiff using 2
    ext x
    simp
  filter_upwards [h1] with x hx
  simp only [Set.mem_sdiff, not_and, not_not] at hx
  exact ⟨fun hs => hsub hs, hx⟩

/-- The hyperplane slice `{x ∈ V | x k = c}` has zero Lebesgue measure, so `V` and its two
open half-spaces `{x ∈ V | c < x k}` and `{x ∈ V | x k < c}` agree up to a null set. -/
public theorem volume_open_sdiff_halves_eq_zero
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c : ℝ} (hR : 0 < R) (k : Fin (m + 1))
    {V : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hV_sub : V ⊆ ball x₀ R) :
    volume (V \ ({x ∈ V | c < x k} ∪ {x ∈ V | x k < c})) = 0 := by
  refine measure_mono_null (fun x hx => ?_) (volume_ball_inter_coord_eq_zero (x₀ := x₀) hR k c)
  refine ⟨hV_sub hx.1, ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hx.2 (Or.inr ⟨hx.1, hlt⟩)
  · exact hx.2 (Or.inl ⟨hx.1, hgt⟩)

/-- Splitting an integral over a `coordReflect k c`-invariant open subset `V ⊆ ball x₀ R` into
the half `V⁺ = {x ∈ V | c < x k}` plus its reflection. -/
public theorem setIntegral_open_eq_half_add_reflect
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c : ℝ} (hR : 0 < R) (k : Fin (m + 1))
    {V : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hV_open : IsOpen V) (hV_sub : V ⊆ ball x₀ R)
    (hV_inv : ∀ x, coordReflect k c x ∈ V ↔ x ∈ V)
    {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hF : IntegrableOn F V volume) :
    ∫ x in V, F x = ∫ x in {x ∈ V | c < x k}, (F x + F (coordReflect k c x)) := by
  let Vp : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ V | c < x k}
  let Vm : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ V | x k < c}
  have hVp_open : IsOpen Vp :=
    hV_open.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
  have hVm_open : IsOpen Vm :=
    hV_open.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
      continuous_const)
  have hpre : coordReflect k c ⁻¹' Vm = Vp := by
    ext x
    simp only [mem_preimage, Vm, Vp, mem_ofPred_eq, hV_inv x, coordReflect_apply_coord,
      ite_true]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hdiff0 : volume (V \ (Vp ∪ Vm)) = 0 := volume_open_sdiff_halves_eq_zero hR k hV_sub
  have hsub_u : Vp ∪ Vm ⊆ V := union_subset (fun _ h => h.1) (fun _ h => h.1)
  have hdisj : Disjoint Vp Vm := Set.disjoint_left.2 fun _ h1 h2 => lt_asymm h1.2 h2.2
  have hF_p : IntegrableOn F Vp volume := hF.mono_set (fun _ h => h.1)
  have hF_m : IntegrableOn F Vm volume := hF.mono_set (fun _ h => h.1)
  have hF_comp : IntegrableOn (fun x => F (coordReflect k c x)) Vp volume := by
    have hmp := (coordReflect_measurePreserving k c).restrict_preimage_emb
      (coordReflect_measurableEmbedding k c) Vm
    rw [hpre] at hmp
    exact (hmp.integrable_comp_emb (coordReflect_measurableEmbedding k c)).2 hF_m
  have h_eq_u : ∫ x in V, F x = ∫ x in Vp ∪ Vm, F x :=
    setIntegral_congr_set (ae_eq_set_of_subset_sdiff_zero hsub_u hdiff0).symm
  have h_ref : ∫ x in Vm, F x = ∫ x in Vp, F (coordReflect k c x) := by
    have := (coordReflect_measurePreserving k c).setIntegral_preimage_emb
      (coordReflect_measurableEmbedding k c) F Vm
    rw [hpre] at this
    exact this.symm
  rw [h_eq_u, setIntegral_union hdisj hVm_open.measurableSet hF_p hF_m, h_ref,
    ← integral_add hF_p hF_comp]

/-- Transfer `MemLp · 2` from the positive half `V⁺` to an invariant open subset `V ⊆ ball x₀ R`
under piecewise linear reflection. -/
public theorem memLp_piecewise_reflect
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c : ℝ} (hR : 0 < R) (k : Fin (m + 1))
    {V : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hV_open : IsOpen V) (hV_sub : V ⊆ ball x₀ R)
    (hV_inv : ∀ x, coordReflect k c x ∈ V ↔ x ∈ V)
    (T : F →L[ℝ] F) {f : EuclideanSpace ℝ (Fin (m + 1)) → F}
    (hf : MemLp f 2 (volume.restrict {x ∈ V | c < x k})) :
    MemLp (fun x => if c ≤ x k then f x else T (f (coordReflect k c x))) 2
      (volume.restrict V) := by
  let Vp : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ V | c < x k}
  let Vm : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ V | x k < c}
  let f_ext : EuclideanSpace ℝ (Fin (m + 1)) → F :=
    fun x => if c ≤ x k then f x else T (f (coordReflect k c x))
  have hVp_open : IsOpen Vp :=
    hV_open.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
  have hVm_open : IsOpen Vm :=
    hV_open.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const)
  have hpre : coordReflect k c ⁻¹' Vp = Vm := by
    ext x
    simp only [mem_preimage, Vp, Vm, mem_ofPred_eq, hV_inv x, coordReflect_apply_coord,
      ite_true]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hdiff0 : volume (V \ (Vp ∪ Vm)) = 0 := volume_open_sdiff_halves_eq_zero hR k hV_sub
  have hsub_u : Vp ∪ Vm ⊆ V := union_subset (fun _ h => h.1) (fun _ h => h.1)
  have hres_eq : volume.restrict V = volume.restrict (Vp ∪ Vm) :=
    Measure.restrict_congr_set (ae_eq_set_of_subset_sdiff_zero hsub_u hdiff0).symm
  have hfp : MemLp f_ext 2 (volume.restrict Vp) := by
    refine hf.ae_eq ?_
    filter_upwards [ae_restrict_mem hVp_open.measurableSet] with x hx
    simp only [f_ext, ite_eq_left hx.2.le]
  have hfm : MemLp f_ext 2 (volume.restrict Vm) := by
    have hmp := (coordReflect_measurePreserving k c).restrict_preimage_emb
      (coordReflect_measurableEmbedding k c) Vp
    rw [hpre] at hmp
    have hcomp : MemLp (fun x => T (f (coordReflect k c x))) 2 (volume.restrict Vm) :=
      T.comp_memLp' (hf.comp_measurePreserving hmp)
    refine hcomp.ae_eq ?_
    filter_upwards [ae_restrict_mem hVm_open.measurableSet] with x hx
    simp only [f_ext, ite_eq_right (not_le.2 hx.2)]
  have hdisj : Disjoint Vp Vm := Set.disjoint_left.2 fun _ h1 h2 => lt_asymm h1.2 h2.2
  rw [hres_eq, Measure.restrict_union hdisj hVm_open.measurableSet]
  exact hfp.add_measure hfm

/-- Transfer `AEStronglyMeasurable` and a.e. `|h x| ≤ M` from `V⁺` to `V` under scalar sign
reflection `s • h (ρ x)`. -/
public theorem ae_meas_and_bdd_piecewise_reflect
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c M s : ℝ} (hR : 0 < R) (k : Fin (m + 1))
    (hs : |s| = 1)
    {V : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hV_open : IsOpen V) (hV_sub : V ⊆ ball x₀ R)
    (hV_inv : ∀ x, coordReflect k c x ∈ V ↔ x ∈ V)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict {x ∈ V | c < x k}))
    (hh_bdd : ∀ᵐ x ∂volume.restrict {x ∈ V | c < x k}, |h x| ≤ M) :
    AEStronglyMeasurable (fun x => if c ≤ x k then h x else s * h (coordReflect k c x))
        (volume.restrict V) ∧
      ∀ᵐ x ∂volume.restrict V,
        |(if c ≤ x k then h x else s * h (coordReflect k c x))| ≤ M := by
  let Vp : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ V | c < x k}
  let Vm : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ V | x k < c}
  let h_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x => if c ≤ x k then h x else s * h (coordReflect k c x)
  have hVp_open : IsOpen Vp :=
    hV_open.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
  have hVm_open : IsOpen Vm :=
    hV_open.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const)
  have hpre : coordReflect k c ⁻¹' Vp = Vm := by
    ext x
    simp only [mem_preimage, Vp, Vm, mem_ofPred_eq, hV_inv x, coordReflect_apply_coord,
      ite_true]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hdiff0 : volume (V \ (Vp ∪ Vm)) = 0 := volume_open_sdiff_halves_eq_zero hR k hV_sub
  have hsub_u : Vp ∪ Vm ⊆ V := union_subset (fun _ h => h.1) (fun _ h => h.1)
  have hres_eq : volume.restrict V = volume.restrict (Vp ∪ Vm) :=
    Measure.restrict_congr_set (ae_eq_set_of_subset_sdiff_zero hsub_u hdiff0).symm
  have hdisj : Disjoint Vp Vm := Set.disjoint_left.2 fun _ h1 h2 => lt_asymm h1.2 h2.2
  have hmp := (coordReflect_measurePreserving k c).restrict_preimage_emb
    (coordReflect_measurableEmbedding k c) Vp
  rw [hpre] at hmp
  have hmeas_p : AEStronglyMeasurable h_ext (volume.restrict Vp) := by
    refine hh_meas.congr ?_
    filter_upwards [ae_restrict_mem hVp_open.measurableSet] with x hx
    simp only [h_ext, ite_eq_left hx.2.le]
  have hmeas_m : AEStronglyMeasurable h_ext (volume.restrict Vm) := by
    have h1 : AEStronglyMeasurable (fun x => s * h (coordReflect k c x)) (volume.restrict Vm) :=
      (hh_meas.comp_measurePreserving hmp).const_mul s
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem hVm_open.measurableSet] with x hx
    simp only [h_ext, ite_eq_right (not_le.2 hx.2)]
  have hbdd_p : ∀ᵐ x ∂volume.restrict Vp, |h_ext x| ≤ M := by
    filter_upwards [hh_bdd, ae_restrict_mem hVp_open.measurableSet] with x hxb hx
    simpa only [h_ext, ite_eq_left hx.2.le] using hxb
  have hbdd_m : ∀ᵐ x ∂volume.restrict Vm, |h_ext x| ≤ M := by
    have hcomp_bdd : ∀ᵐ x ∂volume.restrict Vm, |h (coordReflect k c x)| ≤ M :=
      hmp.quasiMeasurePreserving.ae hh_bdd
    filter_upwards [hcomp_bdd, ae_restrict_mem hVm_open.measurableSet] with x hxb hx
    simp only [h_ext, ite_eq_right (not_le.2 hx.2), abs_mul, hs, one_mul]
    exact hxb
  rw [hres_eq, Measure.restrict_union hdisj hVm_open.measurableSet]
  exact ⟨hmeas_p.add_measure hmeas_m, ae_add_measure_iff.2 ⟨hbdd_p, hbdd_m⟩⟩

/-- Two continuous functions on an open set `U` that agree a.e. on `U` agree everywhere on `U`. -/
public theorem eqOn_of_ae_eq_of_continuousOn_open
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hae : f =ᵐ[volume.restrict U] g) : EqOn f g U := by
  intro x hx
  by_contra hne
  have hopen : IsOpen (U ∩ {y | f y ≠ g y}) := by
    have heq : U ∩ {y | f y ≠ g y} = U ∩ (fun y => f y - g y) ⁻¹' {t : ℝ | t ≠ 0} := by
      ext y; simp [sub_ne_zero]
    rw [heq]
    exact (hf.sub hg).isOpen_inter_preimage hU isOpen_ne
  have hpos : 0 < volume (U ∩ {y | f y ≠ g y}) :=
    hopen.measure_pos volume ⟨x, hx, hne⟩
  have hzero : volume (U ∩ {y | f y ≠ g y}) = 0 := by
    have hsub : U ∩ {y | f y ≠ g y} ⊆ {y | y ∈ U ∧ f y ≠ g y} := Subset.rfl
    have hae' : ∀ᵐ y ∂volume, y ∈ U → f y = g y := (ae_restrict_iff' hU.measurableSet).1 hae
    exact measure_mono_null (fun y hy => fun h => hy.2 (h hy.1)) hae'
  exact hpos.ne' hzero

/-- Extract coordinate-wise weak derivative identities from `HasWeakFDerivOn`. -/
public theorem coord_weak_deriv_of_hasWeakFDerivOn
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hweak : HasWeakFDerivOn volume ⟨U, hU⟩ w (fun x => innerSL ℝ (G x)))
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hts : tsupport φ ⊆ U)
    (i : Fin (m + 1)) :
    ∫ x in U, w x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x in U, G x i * φ x := by
  have hline := (hasWeakFDerivOn_iff.1 hweak) (EuclideanSpace.single i (1 : ℝ))
  have hid := hline.integral_lineDeriv_smul_eq_neg_integral_smul ⟨φ, hφ, hφc, hts⟩
  have hL : ∫ x, lineDeriv ℝ φ x (EuclideanSpace.single i 1) • w x =
      ∫ x in U, w x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change lineDeriv ℝ φ x (EuclideanSpace.single i 1) • w x =
        w x * fderiv ℝ φ x (EuclideanSpace.single i 1)
      rw [smul_eq_mul, (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv, mul_comm]
    · intro x hx
      have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm => hx (hts hm)
      rw [hev.fderiv_eq]; simp
  have hR : ∫ x, φ x • (innerSL ℝ (G x)) (EuclideanSpace.single i 1) =
      ∫ x in U, G x i * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [smul_eq_mul, EuclideanSpace.inner_single_right, mul_comm]
    · intro x hx
      have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hts hm)
      simp [h0]
  change ∫ x, lineDeriv ℝ φ x (EuclideanSpace.single i 1) • w x =
    -∫ x, φ x • (innerSL ℝ (G x)) (EuclideanSpace.single i 1) at hid
  rw [hL, hR] at hid
  exact hid

/-- Chain rule for `gradient (φ ∘ coordReflect k c)`. -/
public theorem gradient_comp_coordReflect (k : Fin (m + 1)) (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hφ : DifferentiableAt ℝ φ (coordReflect k c x)) :
    gradient (fun y => φ (coordReflect k c y)) x =
      coordReflectLin k (gradient φ (coordReflect k c x)) := by
  have hfd_φ : HasFDerivAt φ
      (innerSL ℝ (gradient φ (coordReflect k c x))) (coordReflect k c x) := by
    refine hφ.hasFDerivAt.congr_fderiv ?_
    ext v; rw [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply]
  have hcomp := hfd_φ.comp x (coordReflect_hasFDerivAt k c x)
  refine ext_inner_right ℝ fun v => ?_
  have h1 : ⟪gradient (fun y => φ (coordReflect k c y)) x, v⟫_ℝ =
      fderiv ℝ (φ ∘ coordReflect k c) x v := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]; rfl
  rw [h1, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  exact (coordReflectLin_inner_left k _ _).symm

/-- Chain rule for coordinate directional derivatives of `φ ∘ coordReflect k c`. -/
public theorem fderiv_comp_coordReflect_single (k i : Fin (m + 1)) (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hφ : DifferentiableAt ℝ φ (coordReflect k c x)) :
    fderiv ℝ (fun y => φ (coordReflect k c y)) x (EuclideanSpace.single i 1) =
      (if i = k then (-1 : ℝ) else 1) *
        fderiv ℝ φ (coordReflect k c x) (EuclideanSpace.single i 1) := by
  have hcomp := hφ.hasFDerivAt.comp x (coordReflect_hasFDerivAt k c x)
  change fderiv ℝ (φ ∘ coordReflect k c) x (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (coordReflect k c x) (coordReflectLin k (EuclideanSpace.single i 1)) = _
  rw [coordReflectLin_single, map_smul, smul_eq_mul]

/-- Global uniform bound on `|deriv Real.smoothTransition t|`. -/
public theorem exists_deriv_smoothTransition_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    Real.smoothTransition.contDiff.continuous_deriv le_rfl
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C0 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have h := hC0 t ht
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · have hzero : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.1 ht with hlt | hgt
      · push Not at hlt
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs =>
            Real.smoothTransition.zero_of_nonpos hs.le
        rw [hev.deriv_eq, deriv_const]
      · push Not at hgt
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs =>
            Real.smoothTransition.one_of_one_le hs.le
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact le_max_right _ _

/-- Smooth one-sided cutoff vanishing on `{x k ≤ c + ε}` and equal to `1` on `{c + 2ε ≤ x k}`. -/
public def halfSpaceCutoff (k : Fin (m + 1)) (c ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  Real.smoothTransition ((x k - c - ε) / ε)

/-- The one-sided half-space cutoff `halfSpaceCutoff k c ε` is smooth (`C^∞`). -/
public theorem halfSpaceCutoff_contDiff (k : Fin (m + 1)) (c ε : ℝ) :
    ContDiff ℝ ∞ (halfSpaceCutoff k c ε) :=
  Real.smoothTransition.contDiff.comp
    ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.sub contDiff_const).sub contDiff_const).div_const
      ε)

/-- The half-space cutoff `halfSpaceCutoff k c ε` is nonnegative everywhere. -/
public theorem halfSpaceCutoff_nonneg (k : Fin (m + 1)) (c ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : 0 ≤ halfSpaceCutoff k c ε x :=
  Real.smoothTransition.nonneg _

/-- The half-space cutoff `halfSpaceCutoff k c ε` is bounded above by `1` everywhere. -/
public theorem halfSpaceCutoff_le_one (k : Fin (m + 1)) (c ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : halfSpaceCutoff k c ε x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- For `0 < ε`, `halfSpaceCutoff k c ε` vanishes on the closed half-space `{x k ≤ c + ε}`. -/
public theorem halfSpaceCutoff_eq_zero {k : Fin (m + 1)} {c ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x k ≤ c + ε) :
    halfSpaceCutoff k c ε x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

/-- For `0 < ε`, `halfSpaceCutoff k c ε` equals `1` on the closed half-space `{c + 2 * ε ≤ x k}`. -/
public theorem halfSpaceCutoff_eq_one {k : Fin (m + 1)} {c ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : c + 2 * ε ≤ x k) :
    halfSpaceCutoff k c ε x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith))

/-- Explicit Fréchet derivative of `halfSpaceCutoff k c ε` at any point `x`. -/
public theorem halfSpaceCutoff_hasFDerivAt (k : Fin (m + 1)) (c ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt (halfSpaceCutoff k c ε)
      ((deriv Real.smoothTransition ((x k - c - ε) / ε) * ε⁻¹) •
        EuclideanSpace.proj (𝕜 := ℝ) k) x := by
  let p : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  have haff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) => (y k - c - ε) / ε)
      (ε⁻¹ • p) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) => (p y - c - ε) * ε⁻¹)
        (ε⁻¹ • p) x := by
      have hp : HasFDerivAt (fun y => p y - c - ε) p x :=
        (p.hasFDerivAt (x := x)).sub_const c |>.sub_const ε
      exact (hp.mul_const ε⁻¹).congr_fderiv (by
        ext v; simp)
    have heq : (fun y : EuclideanSpace ℝ (Fin (m + 1)) => (p y - c - ε) * ε⁻¹) =
        fun y => (y k - c - ε) / ε := by
      funext y; simp [p, div_eq_mul_inv]
    rwa [heq] at h1
  have hst : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((x k - c - ε) / ε)) ((x k - c - ε) / ε) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  exact (hst.comp_hasFDerivAt x haff).congr_fderiv (by rw [smul_smul])

/-- Coordinate partial derivatives of `halfSpaceCutoff k c ε`: vanishes off coordinate `k`. -/
public theorem halfSpaceCutoff_fderiv_single (k i : Fin (m + 1)) (c ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) =
      if i = k then deriv Real.smoothTransition ((x k - c - ε) / ε) * ε⁻¹ else 0 := by
  rw [(halfSpaceCutoff_hasFDerivAt k c ε x).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change _ * (EuclideanSpace.single i (1 : ℝ)).ofLp k = _
  rw [PiLp.ofLp_single]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- Explicit gradient of `halfSpaceCutoff k c ε`, directed along the `k`-th standard basis
vector. -/
public theorem halfSpaceCutoff_gradient (k : Fin (m + 1)) (c ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    gradient (halfSpaceCutoff k c ε) x =
      (deriv Real.smoothTransition ((x k - c - ε) / ε) * ε⁻¹) •
        EuclideanSpace.single k (1 : ℝ) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, (halfSpaceCutoff_hasFDerivAt k c ε x).fderiv,
    inner_smul_left, conj_trivial, EuclideanSpace.inner_single_left]
  simp [smul_eq_mul]

/-- For `0 < ε`, the Fréchet derivative of `halfSpaceCutoff k c ε` vanishes on
`{c + 2 * ε < x k}`. -/
public theorem halfSpaceCutoff_fderiv_eq_zero_of_ge {k : Fin (m + 1)} {c ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : c + 2 * ε < x k) :
    fderiv ℝ (halfSpaceCutoff k c ε) x = 0 := by
  have hev : halfSpaceCutoff k c ε =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).mem_nhds hx)
      fun y hy => halfSpaceCutoff_eq_one hε hy.le
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- For `0 < ε`, the Fréchet derivative of `halfSpaceCutoff k c ε` vanishes on
`{x k < c + ε}`. -/
public theorem halfSpaceCutoff_fderiv_eq_zero_of_le {k : Fin (m + 1)} {c ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x k < c + ε) :
    fderiv ℝ (halfSpaceCutoff k c ε) x = 0 := by
  have hev : halfSpaceCutoff k c ε =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const).mem_nhds hx)
      fun y hy => halfSpaceCutoff_eq_zero hε hy.le
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- Multiplying a function supported in `V` by `halfSpaceCutoff k c ε` (`0 < ε`) confines its
topological support to `{x ∈ V | c < x k}`. -/
public theorem tsupport_halfSpaceCutoff_mul_subset {k : Fin (m + 1)} {c ε : ℝ} (hε : 0 < ε)
    {V : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hts : tsupport ψ ⊆ V) :
    tsupport (fun x => halfSpaceCutoff k c ε x * ψ x) ⊆ {x ∈ V | c < x k} := by
  intro x hx
  have hxV : x ∈ V := hts (tsupport_mul_subset_right hx)
  refine ⟨hxV, ?_⟩
  by_contra hle
  push Not at hle
  have hlt : x k < c + ε := by linarith
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (m + 1)) | y k < c + ε} :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const
  have hev : (fun y => halfSpaceCutoff k c ε y * ψ y) =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds hlt) fun y hy => by
      simp [halfSpaceCutoff_eq_zero hε hy.le]
  exact (notMem_tsupport_iff_eventuallyEq.2 hev) hx

/-- The gradient of a smooth (`C^∞`) real-valued function on `EuclideanSpace ℝ (Fin (m + 1))` is
continuous. -/
public theorem contDiff_gradient_of_smooth {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp
    (hφ.continuous_fderiv (by simp))

end CoordinateReflection

/-! ### Part 2: Even reflection across a flat Neumann hyperplane -/

section EvenReflection

variable {m : ℕ}

/-- Even reflection of `(w, G)` across `{x k = c}` preserves `HasWeakFDerivOn` on any
`coordReflect k c`-invariant open subset `V ⊆ ball x₀ R`, with zero trace hypothesis. -/
public theorem hasWeakFDerivOn_evenReflect_open
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c : ℝ} (hR : 0 < R) (k : Fin (m + 1))
    {V : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hV_open : IsOpen V) (hV_sub : V ⊆ ball x₀ R)
    (hV_inv : ∀ x, coordReflect k c x ∈ V ↔ x ∈ V)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hw_lp : MemLp w 2 (volume.restrict {x ∈ V | c < x k}))
    (hG_lp : MemLp G 2 (volume.restrict {x ∈ V | c < x k}))
    (hweak : HasWeakFDerivOn volume
      ⟨{x ∈ V | c < x k}, hV_open.inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)⟩
      w (fun x => innerSL ℝ (G x))) :
    HasWeakFDerivOn volume ⟨V, hV_open⟩
      (fun x => if c ≤ x k then w x else w (coordReflect k c x))
      (fun x => innerSL ℝ (if c ≤ x k then G x else
        coordReflectLin k (G (coordReflect k c x)))) := by
  let Vp : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ V | c < x k}
  have hVp_open : IsOpen Vp :=
    hV_open.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
  let w_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x => if c ≤ x k then w x else w (coordReflect k c x)
  let G_ext : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x => if c ≤ x k then G x else coordReflectLin k (G (coordReflect k c x))
  have hw_ext_lp : MemLp w_ext 2 (volume.restrict V) :=
    memLp_piecewise_reflect hR k hV_open hV_sub hV_inv (ContinuousLinearMap.id ℝ ℝ) hw_lp
  have hG_ext_lp : MemLp G_ext 2 (volume.restrict V) :=
    memLp_piecewise_reflect hR k hV_open hV_sub hV_inv
      (coordReflectLin k).toContinuousLinearMap hG_lp
  have hvol_V : volume V < ⊤ := (measure_mono hV_sub).trans_lt measure_ball_lt_top
  have hvol_Vp : volume Vp < ⊤ :=
    (measure_mono (show Vp ⊆ V from fun _ h => h.1)).trans_lt hvol_V
  have : IsFiniteMeasure (volume.restrict V) := ⟨by simpa using hvol_V⟩
  have : IsFiniteMeasure (volume.restrict Vp) := ⟨by simpa using hvol_Vp⟩
  refine PaperLib.hasWeakFDerivOn_of_coord_weak_deriv hV_open
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hw_ext_lp.locallyIntegrable one_le_two))
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hG_ext_lp.locallyIntegrable one_le_two))
    ?_
  intro φ hφ hφc hts i
  let s : ℝ := if i = k then -1 else 1
  have hs_sq : s * s = 1 := by by_cases hik : i = k <;> simp [s, hik]
  let ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => φ x + s * φ (coordReflect k c x)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    hφ.add (contDiff_const.mul (hφ.comp (coordReflect_contDiff k c)))
  have hψ_cs : HasCompactSupport ψ :=
    hφc.add ((hφc.comp_homeomorph (coordReflectHomeo k c)).mul_left)
  have hψ_ts : tsupport ψ ⊆ V := by
    refine (tsupport_add (f := φ) (g := fun x => s * φ (coordReflect k c x))).trans
      (union_subset hts ?_)
    refine tsupport_mul_subset_right.trans ?_
    intro x hx
    have hmem : coordReflect k c x ∈ tsupport φ :=
      closure_minimal (s := Function.support (fun y => φ (coordReflect k c y)))
        (t := coordReflect k c ⁻¹' tsupport φ)
        (fun y hy => subset_tsupport φ hy)
        ((isClosed_tsupport φ).preimage (coordReflect_continuous k c)) hx
    exact (hV_inv x).1 (hts hmem)
  have hψ_fderiv : ∀ x, fderiv ℝ ψ x (EuclideanSpace.single i 1) =
      fderiv ℝ φ x (EuclideanSpace.single i 1) +
        fderiv ℝ φ (coordReflect k c x) (EuclideanSpace.single i 1) := fun x => by
    have hd1 := (hφ.differentiable (by simp) x).hasFDerivAt
    have hd2 := ((hφ.comp (coordReflect_contDiff k c)).differentiable (by simp) x).hasFDerivAt
    have hsum : fderiv ℝ ψ x =
        fderiv ℝ φ x + s • fderiv ℝ (fun y => φ (coordReflect k c y)) x :=
      (hd1.add (hd2.const_mul s)).fderiv
    rw [hsum, add_apply, smul_apply, smul_eq_mul,
      fderiv_comp_coordReflect_single k i c (hφ.differentiable (by simp) _),
      ← mul_assoc, show s * (if i = k then (-1 : ℝ) else 1) = 1 from hs_sq, one_mul]
  -- Reduce the full-set integrals on `V` to `Vp`.
  have hL_split : ∫ x in V, w_ext x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      ∫ x in Vp, w x * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    have hfd_cont : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hfd_cs : HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      (hφc.fderiv (𝕜 := ℝ)).comp_left
        (g := fun A : _ →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) (by simp)
    obtain ⟨Mfd, hMfd⟩ := hfd_cont.bounded_above_of_compact_support hfd_cs
    have hint : IntegrableOn (fun x => w_ext x * fderiv ℝ φ x (EuclideanSpace.single i 1)) V := by
      refine ((hw_ext_lp.integrable one_le_two).norm.const_mul (max Mfd 0)).mono'
        (hw_ext_lp.aestronglyMeasurable.mul hfd_cont.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, mul_comm (max Mfd 0)]
      exact mul_le_mul_of_nonneg_left ((hMfd x).trans (le_max_left _ _)) (norm_nonneg _)
    rw [setIntegral_open_eq_half_add_reflect hR k hV_open hV_sub hV_inv hint]
    refine setIntegral_congr_fun hVp_open.measurableSet fun x hx => ?_
    have hrx : ¬ c ≤ coordReflect k c x k := by
      rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith [hx.2]
    simp only [w_ext, ite_eq_left hx.2.le, ite_eq_right hrx, coordReflect_invol, hψ_fderiv x]
    ring
  have hR_split : ∫ x in V, G_ext x i * φ x = ∫ x in Vp, G x i * ψ x := by
    obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have hGi_lp : MemLp (fun x => G_ext x i) 2 (volume.restrict V) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hG_ext_lp
    have hint : IntegrableOn (fun x => G_ext x i * φ x) V := by
      refine ((hGi_lp.integrable one_le_two).norm.const_mul (max Mφ 0)).mono'
        (hGi_lp.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, mul_comm (max Mφ 0)]
      exact mul_le_mul_of_nonneg_left ((hMφ x).trans (le_max_left _ _)) (norm_nonneg _)
    rw [setIntegral_open_eq_half_add_reflect hR k hV_open hV_sub hV_inv hint]
    refine setIntegral_congr_fun hVp_open.measurableSet fun x hx => ?_
    have hrx : ¬ c ≤ coordReflect k c x k := by
      rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith [hx.2]
    simp only [G_ext, ite_eq_left hx.2.le, ite_eq_right hrx, coordReflect_invol,
      coordReflectLin_apply_coord, ψ, s]
    by_cases hik : i = k <;> simp [hik] <;> ring
  rw [hL_split, hR_split]
  -- Test `hweak` with `halfSpaceCutoff k c ε * ψ` and pass `ε → 0⁺` via DCT.
  have hε_eq : ∀ ε : ℝ, 0 < ε →
      (∫ x in Vp, w x * (halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) +
      (∫ x in Vp, w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x)) =
      -∫ x in Vp, G x i * (halfSpaceCutoff k c ε x * ψ x) := by
    intro ε hε
    let η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => halfSpaceCutoff k c ε x * ψ x
    have hη_cd : ContDiff ℝ ∞ η := (halfSpaceCutoff_contDiff k c ε).mul hψ_cd
    have hη_cs : HasCompactSupport η := hψ_cs.mul_left
    have hη_ts : tsupport η ⊆ Vp := tsupport_halfSpaceCutoff_mul_subset hε hψ_ts
    have hid := coord_weak_deriv_of_hasWeakFDerivOn hVp_open hweak hη_cd hη_cs hη_ts i
    have hprod : ∀ x, fderiv ℝ η x (EuclideanSpace.single i 1) =
        halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1) +
        fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x := fun x => by
      have hd1 := ((halfSpaceCutoff_contDiff k c ε).differentiable (by simp) x).hasFDerivAt
      have hd2 := (hψ_cd.differentiable (by simp) x).hasFDerivAt
      have hm : fderiv ℝ η x = halfSpaceCutoff k c ε x • fderiv ℝ ψ x +
          ψ x • fderiv ℝ (halfSpaceCutoff k c ε) x := (hd1.mul hd2).fderiv
      rw [hm, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have hcont1 : Continuous fun x =>
        halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
      (halfSpaceCutoff_contDiff k c ε).continuous.mul
        ((hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hcs1 : HasCompactSupport fun x =>
        halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
      ((hψ_cs.fderiv (𝕜 := ℝ)).comp_left
        (g := fun A : _ →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) (by simp)).mul_left
    obtain ⟨M1, hM1⟩ := hcont1.bounded_above_of_compact_support hcs1
    have hint1 : IntegrableOn (fun x =>
        w x * (halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) Vp := by
      refine ((hw_lp.integrable one_le_two).norm.const_mul (max M1 0)).mono'
        (hw_lp.aestronglyMeasurable.mul hcont1.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, mul_comm (max M1 0)]
      exact mul_le_mul_of_nonneg_left ((hM1 x).trans (le_max_left _ _)) (norm_nonneg _)
    have hcont2 : Continuous fun x =>
        fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x :=
      (((halfSpaceCutoff_contDiff k c ε).continuous_fderiv (by simp)).clm_apply
        continuous_const).mul hψ_cd.continuous
    obtain ⟨M2, hM2⟩ := hcont2.bounded_above_of_compact_support hψ_cs.mul_left
    have hint2 : IntegrableOn (fun x =>
        w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x)) Vp := by
      refine ((hw_lp.integrable one_le_two).norm.const_mul (max M2 0)).mono'
        (hw_lp.aestronglyMeasurable.mul hcont2.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, mul_comm (max M2 0)]
      exact mul_le_mul_of_nonneg_left ((hM2 x).trans (le_max_left _ _)) (norm_nonneg _)
    rw [← integral_add hint1 hint2]
    have hlhs : ∫ x in Vp,
        (w x * (halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) +
        w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x)) =
        ∫ x in Vp, w x * fderiv ℝ η x (EuclideanSpace.single i 1) :=
      setIntegral_congr_fun hVp_open.measurableSet fun x _ => by rw [hprod x]; ring
    rw [hlhs, hid]
  -- Limit 1: bulk term converges to `∫ Vp, w * ∂_i ψ`.
  have hlim1 : Tendsto (fun ε : ℝ =>
      ∫ x in Vp, w x * (halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1)))
      (𝓝[>] 0) (𝓝 (∫ x in Vp, w x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) := by
    have hfd_cont : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
      (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hfd_cs : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
      (hψ_cs.fderiv (𝕜 := ℝ)).comp_left
        (g := fun A : _ →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) (by simp)
    obtain ⟨Mfd, hMfd⟩ := hfd_cont.bounded_above_of_compact_support hfd_cs
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => max Mfd 0 * ‖w x‖) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun ε =>
        hw_lp.aestronglyMeasurable.mul
          ((halfSpaceCutoff_contDiff k c ε).continuous.mul hfd_cont).aestronglyMeasurable
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ =>
        Eventually.of_forall fun x => ?_
      rw [norm_mul, norm_mul, mul_comm (max Mfd 0)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖halfSpaceCutoff k c ε x‖ * ‖fderiv ℝ ψ x (EuclideanSpace.single i 1)‖
          ≤ 1 * max Mfd 0 := mul_le_mul
              (by rw [Real.norm_eq_abs, abs_of_nonneg (halfSpaceCutoff_nonneg k c ε x)]
                  exact halfSpaceCutoff_le_one k c ε x)
              ((hMfd x).trans (le_max_left _ _))
              (norm_nonneg _) zero_le_one
        _ = max Mfd 0 := one_mul _
    · exact (hw_lp.integrable one_le_two).norm.const_mul (max Mfd 0)
    · filter_upwards [ae_restrict_mem hVp_open.measurableSet] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hx.2))] with ε hε
      rw [halfSpaceCutoff_eq_one hε.1 (by linarith [hε.2]), one_mul]
  -- Limit 2: RHS converges to `-∫ Vp, G_i * ψ`.
  have hlimR : Tendsto (fun ε : ℝ =>
      -∫ x in Vp, G x i * (halfSpaceCutoff k c ε x * ψ x))
      (𝓝[>] 0) (𝓝 (-∫ x in Vp, G x i * ψ x)) := by
    refine Tendsto.neg ?_
    obtain ⟨Mψ, hMψ⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cs
    have hGi_lp : MemLp (fun x => G x i) 2 (volume.restrict Vp) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hG_lp
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => max Mψ 0 * ‖G x i‖) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun ε =>
        hGi_lp.aestronglyMeasurable.mul
          ((halfSpaceCutoff_contDiff k c ε).continuous.mul hψ_cd.continuous).aestronglyMeasurable
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ =>
        Eventually.of_forall fun x => ?_
      rw [norm_mul, norm_mul, mul_comm (max Mψ 0)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖halfSpaceCutoff k c ε x‖ * ‖ψ x‖
          ≤ 1 * max Mψ 0 := mul_le_mul
              (by rw [Real.norm_eq_abs, abs_of_nonneg (halfSpaceCutoff_nonneg k c ε x)]
                  exact halfSpaceCutoff_le_one k c ε x)
              ((hMψ x).trans (le_max_left _ _))
              (norm_nonneg _) zero_le_one
        _ = max Mψ 0 := one_mul _
    · exact (hGi_lp.integrable one_le_two).norm.const_mul (max Mψ 0)
    · filter_upwards [ae_restrict_mem hVp_open.measurableSet] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hx.2))] with ε hε
      rw [halfSpaceCutoff_eq_one hε.1 (by linarith [hε.2]), one_mul]
  -- Limit 3: boundary cutoff term vanishes as `ε → 0⁺`.
  have hlim2 : Tendsto (fun ε : ℝ =>
      ∫ x in Vp, w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x))
      (𝓝[>] 0) (𝓝 0) := by
    by_cases hik : i = k
    · subst hik
      obtain ⟨Cst, hCst_nn, hCst⟩ := exists_deriv_smoothTransition_bound
      obtain ⟨Lφ0, hLφ0⟩ := (hφ.continuous_fderiv (by simp)).norm.bounded_above_of_compact_support
        ((hφc.fderiv (𝕜 := ℝ)).comp_left norm_zero)
      let Lφ : ℝ := max Lφ0 0
      have hLφ_nn : 0 ≤ Lφ := le_max_right _ _
      have hφ_lip : LipschitzWith Lφ.toNNReal φ :=
        lipschitzWith_of_nnNorm_fderiv_le (hφ.differentiable (by simp)) fun z => by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hLφ_nn]
          have h := hLφ0 z
          rw [norm_norm] at h
          exact h.trans (le_max_left _ _)
      have hψ_bdd : ∀ x ∈ Vp, |ψ x| ≤ 2 * Lφ * (x i - c) := fun x hx => by
        have hψ_eq : ψ x = φ x - φ (coordReflect i c x) := by simp [ψ, s]; ring
        rw [hψ_eq, ← Real.dist_eq]
        have h1 := hφ_lip.dist_le_mul x (coordReflect i c x)
        rw [Real.coe_toNNReal _ hLφ_nn] at h1
        have hdist : dist x (coordReflect i c x) = 2 * (x i - c) := by
          rw [dist_eq_norm]
          have hvec : x - coordReflect i c x =
              (2 * (x i - c)) • EuclideanSpace.single i (1 : ℝ) := by
            ext j
            rw [PiLp.sub_apply, coordReflect_apply_coord, PiLp.smul_apply, smul_eq_mul,
              PiLp.ofLp_single]
            by_cases hji : j = i
            · subst hji; simp; ring
            · simp [hji]
          rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2]),
            PiLp.norm_single, norm_one, mul_one]
        rw [hdist] at h1
        linarith
      have hlim2_0 : Tendsto (fun ε : ℝ =>
          ∫ x in Vp, w x * (fderiv ℝ (halfSpaceCutoff i c ε) x (EuclideanSpace.single i 1) * ψ x))
          (𝓝[>] 0) (𝓝 (∫ _x in Vp, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x => (4 * Cst * Lφ) * ‖w x‖) ?_ ?_ ?_ ?_
        · refine Filter.Eventually.of_forall fun ε =>
            hw_lp.aestronglyMeasurable.mul
              ((((halfSpaceCutoff_contDiff i c ε).continuous_fderiv (by simp)).clm_apply
                continuous_const).mul hψ_cd.continuous).aestronglyMeasurable
        · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => ?_
          filter_upwards [ae_restrict_mem hVp_open.measurableSet] with x hx
          by_cases hgt : c + 2 * ε < x i
          · rw [halfSpaceCutoff_fderiv_eq_zero_of_ge hε hgt]
            simp only [zero_apply, zero_mul, mul_zero, norm_zero]
            positivity
          · push Not at hgt
            rw [norm_mul, norm_mul, halfSpaceCutoff_fderiv_single, ite_eq_left rfl,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hε]
            have hbound : |deriv Real.smoothTransition ((x i - c - ε) / ε)| * ε⁻¹ * |ψ x| ≤
                4 * Cst * Lφ := by
              have h1 : |ψ x| ≤ 4 * Lφ * ε := by
                calc |ψ x| ≤ 2 * Lφ * (x i - c) := hψ_bdd x hx
                  _ ≤ 2 * Lφ * (2 * ε) := by nlinarith
                  _ = 4 * Lφ * ε := by ring
              calc |deriv Real.smoothTransition ((x i - c - ε) / ε)| * ε⁻¹ * |ψ x|
                  ≤ Cst * ε⁻¹ * (4 * Lφ * ε) := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_right (hCst _) (inv_nonneg.2 hε.le))
                      h1 (abs_nonneg _) (mul_nonneg hCst_nn (inv_nonneg.2 hε.le))
                _ = 4 * Cst * Lφ := by field_simp [hε.ne']
            calc ‖w x‖ * (|deriv Real.smoothTransition ((x i - c - ε) / ε)| * ε⁻¹ * |ψ x|)
                ≤ ‖w x‖ * (4 * Cst * Lφ) := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
              _ = 4 * Cst * Lφ * ‖w x‖ := mul_comm _ _
        · exact (hw_lp.integrable one_le_two).norm.const_mul (4 * Cst * Lφ)
        · filter_upwards [ae_restrict_mem hVp_open.measurableSet] with x hx
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hx.2))] with ε hε
          rw [halfSpaceCutoff_fderiv_eq_zero_of_ge hε.1 (by linarith [hε.2])]
          simp
      simpa only [integral_zero] using hlim2_0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      symm
      refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
      rw [halfSpaceCutoff_fderiv_single, ite_eq_right hik, zero_mul, mul_zero]
  have hsum_lim : Tendsto (fun ε : ℝ =>
      (∫ x in Vp, w x * (halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) +
      (∫ x in Vp, w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x)))
      (𝓝[>] 0) (𝓝 (∫ x in Vp, w x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) := by
    have hadd := hlim1.add hlim2
    rw [add_zero] at hadd
    exact hadd
  have hsum_lim' : Tendsto (fun ε : ℝ =>
      (∫ x in Vp, w x * (halfSpaceCutoff k c ε x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) +
      (∫ x in Vp, w x * (fderiv ℝ (halfSpaceCutoff k c ε) x (EuclideanSpace.single i 1) * ψ x)))
      (𝓝[>] 0) (𝓝 (-∫ x in Vp, G x i * ψ x)) :=
    hlimR.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => (hε_eq ε hε).symm)
  exact tendsto_nhds_unique hsum_lim hsum_lim'

/-- Even reflection of a Neumann divergence-form weak PDE across `{x k = c}` on any
`coordReflect k c`-invariant open subset `V ⊆ ball x₀ R`. -/
public theorem weak_pde_evenReflect_open
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c M lam Lam : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (k : Fin (m + 1)) (hx₀ : x₀ k = c)
    {V : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hV_open : IsOpen V) (hV_sub : V ⊆ ball x₀ R)
    (hV_inv : ∀ x, coordReflect k c x ∈ V ↔ x ∈ V)
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA_ell : UniformlyEllipticOn (ball x₀ R) A lam Lam)
    (hA_meas : AEStronglyMeasurable
      (fun x => matrixBilinearForm (if c ≤ x k then A x else A (coordReflect k c x)))
      (volume.restrict V))
    (hA_bd : ∀ x ∈ ball x₀ R, ∀ j : Fin (m + 1), j ≠ k → A x k j = 0 ∧ A x j k = 0)
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hG_lp : MemLp G 2 (volume.restrict {x ∈ V | c < x k}))
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict {x ∈ V | c < x k}))
    (hh_bdd : ∀ᵐ x ∂volume.restrict {x ∈ V | c < x k}, |h x| ≤ M)
    (hweak_pde : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ x in {x ∈ V | c < x k}, matrixBilinearForm (A x) (gradient φ x) (G x) =
        ∫ x in {x ∈ V | c < x k}, h x * φ x) :
    ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ x in V, matrixBilinearForm (if c ≤ x k then A x else A (coordReflect k c x))
          (gradient φ x)
          (if c ≤ x k then G x else coordReflectLin k (G (coordReflect k c x))) =
        ∫ x in V, (if c ≤ x k then h x else h (coordReflect k c x)) * φ x := by
  let Vp : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x ∈ V | c < x k}
  have hVp_open : IsOpen Vp :=
    hV_open.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
  let A_ext : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun x => if c ≤ x k then A x else A (coordReflect k c x)
  let G_ext : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x => if c ≤ x k then G x else coordReflectLin k (G (coordReflect k c x))
  let h_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x => if c ≤ x k then h x else h (coordReflect k c x)
  have hA_ext_ell : UniformlyEllipticOn (ball x₀ R) A_ext lam Lam :=
    uniformlyEllipticOn_evenReflect hx₀ hA_ell
  have hG_ext_lp : MemLp G_ext 2 (volume.restrict V) :=
    memLp_piecewise_reflect hR k hV_open hV_sub hV_inv
      (coordReflectLin k).toContinuousLinearMap hG_lp
  obtain ⟨hh_ext_meas, hh_ext_bdd⟩ :=
    ae_meas_and_bdd_piecewise_reflect hR k (by norm_num : |(1 : ℝ)| = 1) hV_open hV_sub hV_inv
      hh_meas hh_bdd
  have hh_ext_meas' : AEStronglyMeasurable h_ext (volume.restrict V) := by
    simpa [h_ext] using hh_ext_meas
  have hh_ext_bdd' : ∀ᵐ x ∂volume.restrict V, |h_ext x| ≤ M := by
    simpa [h_ext] using hh_ext_bdd
  have hvol_V : volume V < ⊤ := (measure_mono hV_sub).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict V) := ⟨by simpa using hvol_V⟩
  intro φ hφ hφc hts
  let ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => φ x + φ (coordReflect k c x)
  have hψ_cd : ContDiff ℝ ∞ ψ := hφ.add (hφ.comp (coordReflect_contDiff k c))
  have hψ_cs : HasCompactSupport ψ := hφc.add (hφc.comp_homeomorph (coordReflectHomeo k c))
  have hψ_ts : tsupport ψ ⊆ V := by
    refine (tsupport_add (f := φ) (g := fun x => φ (coordReflect k c x))).trans
      (union_subset hts fun x hx => ?_)
    have hmem : coordReflect k c x ∈ tsupport φ :=
      closure_minimal (s := Function.support (fun y => φ (coordReflect k c y)))
        (t := coordReflect k c ⁻¹' tsupport φ)
        (fun y hy => subset_tsupport φ hy)
        ((isClosed_tsupport φ).preimage (coordReflect_continuous k c)) hx
    exact (hV_inv x).1 (hts hmem)
  have hgrad_ψ : ∀ x, gradient ψ x =
      gradient φ x + coordReflectLin k (gradient φ (coordReflect k c x)) := fun x => by
    have hd1 := (hφ.differentiable (by simp) x).hasFDerivAt
    have hd2 := ((hφ.comp (coordReflect_contDiff k c)).differentiable (by simp) x).hasFDerivAt
    have hsum : fderiv ℝ ψ x =
        fderiv ℝ φ x + fderiv ℝ (fun y => φ (coordReflect k c y)) x := (hd1.add hd2).fderiv
    refine ext_inner_right ℝ fun v => ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, hsum, add_apply,
      inner_add_left,
      ← gradient_comp_coordReflect k c (hφ.differentiable (by simp) _),
      gradient, gradient, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  have hint_L : IntegrableOn
      (fun x => matrixBilinearForm (A_ext x) (gradient φ x) (G_ext x)) V := by
    have hgrad_cont : Continuous (gradient φ) := contDiff_gradient_of_smooth hφ
    have hgrad_cs : HasCompactSupport (gradient φ) :=
      (hφc.fderiv (𝕜 := ℝ)).comp_left
        (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm)
    obtain ⟨Mg, hMg⟩ := hgrad_cont.norm.bounded_above_of_compact_support
      (hgrad_cs.comp_left norm_zero)
    refine ((hG_ext_lp.integrable one_le_two).norm.const_mul (|Lam| * max Mg 0)).mono'
      (aestronglyMeasurable_matrixBilinearForm_apply hA_meas hgrad_cont.aestronglyMeasurable
        hG_ext_lp.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hV_open.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    have h1 := hA_ext_ell.upper_bound (hV_sub hx) (gradient φ x) (G_ext x)
    rw [← matrixBilinearForm_apply] at h1
    have h2 : ‖gradient φ x‖ ≤ max Mg 0 := by
      have h := hMg x
      rw [norm_norm] at h
      exact h.trans (le_max_left _ _)
    calc |matrixBilinearForm (A_ext x) (gradient φ x) (G_ext x)|
        ≤ Lam * ‖gradient φ x‖ * ‖G_ext x‖ := h1
      _ ≤ |Lam| * max Mg 0 * ‖G_ext x‖ := by
          gcongr
          exact le_abs_self _
  have hint_R : IntegrableOn (fun x => h_ext x * φ x) V := by
    obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    refine (integrable_const (M * max Mφ 0)).mono'
      (hh_ext_meas'.mul hφ.continuous.aestronglyMeasurable) ?_
    filter_upwards [hh_ext_bdd'] with x hxh
    rw [Real.norm_eq_abs, abs_mul]
    have hφx : |φ x| ≤ max Mφ 0 := by
      rw [← Real.norm_eq_abs]
      exact (hMφ x).trans (le_max_left _ _)
    exact mul_le_mul hxh hφx (abs_nonneg _) hM
  rw [setIntegral_open_eq_half_add_reflect hR k hV_open hV_sub hV_inv hint_L,
    setIntegral_open_eq_half_add_reflect hR k hV_open hV_sub hV_inv hint_R]
  have hL_eq : ∫ x in Vp, (matrixBilinearForm (A_ext x) (gradient φ x) (G_ext x) +
      matrixBilinearForm (A_ext (coordReflect k c x)) (gradient φ (coordReflect k c x))
        (G_ext (coordReflect k c x))) =
      ∫ x in Vp, matrixBilinearForm (A x) (gradient ψ x) (G x) := by
    refine setIntegral_congr_fun hVp_open.measurableSet fun x hx => ?_
    have hrx : ¬ c ≤ coordReflect k c x k := by
      rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith [hx.2]
    simp only [A_ext, G_ext, ite_eq_left hx.2.le, ite_eq_right hrx, coordReflect_invol]
    have hconj : matrixBilinearForm (A x) (gradient φ (coordReflect k c x))
        (coordReflectLin k (G x)) =
        matrixBilinearForm (A x) (coordReflectLin k (gradient φ (coordReflect k c x))) (G x) := by
      conv_lhs => rw [← coordReflectLin_invol k (gradient φ (coordReflect k c x))]
      exact matrixBilinearForm_coordReflectLin (hA_bd x (hV_sub hx.1)) _ _
    rw [hconj, hgrad_ψ x, map_add, add_apply]
  have hR_eq : ∫ x in Vp, (h_ext x * φ x + h_ext (coordReflect k c x) * φ (coordReflect k c x)) =
      ∫ x in Vp, h x * ψ x := by
    refine setIntegral_congr_fun hVp_open.measurableSet fun x hx => ?_
    have hrx : ¬ c ≤ coordReflect k c x k := by
      rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith [hx.2]
    simp only [h_ext, ite_eq_left hx.2.le, ite_eq_right hrx, coordReflect_invol, ψ]
    ring
  rw [hL_eq, hR_eq]
  exact hweak_pde ψ hψ_cd hψ_cs hψ_ts

/-- **Even reflection regularity** across a flat Neumann hyperplane `{x k = c}`:
a `W^{1,2}` weak solution of `-div(A ∇w) = h` on the half-ball `B⁺ = {x ∈ ball x₀ R | c < x k}`
with `k`-block-diagonal `1/2`-Hölder elliptic matrix `A`, bounded forcing `h`, and natural
Neumann test identity (for all `φ ∈ C_c^∞(ball x₀ R)`) admits a `C¹` representative `g` on
`ball x₀ (R / 4)` with `1/2`-Hölder gradient satisfying `g ∘ ρ = g` and `gradient g x k = 0` on
`{x k = c}`. -/
public theorem exists_even_c1_holder_of_halfBall_neumann
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R c M lam Lam : ℝ} {Ka : ℝ≥0}
    (hR : 0 < R) (hM : 0 ≤ M) (k : Fin (m + 1)) (hx₀ : x₀ k = c)
    {A : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA_ell : UniformlyEllipticOn (ball x₀ R) A lam Lam)
    (hA_hol : HolderOnWith Ka ((1 / 2 : ℝ).toNNReal)
      (fun x => matrixBilinearForm (A x)) (ball x₀ R))
    (hA_bd : ∀ x ∈ ball x₀ R, ∀ j : Fin (m + 1), j ≠ k → A x k j = 0 ∧ A x j k = 0)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict {x ∈ ball x₀ R | c < x k}))
    (hh_bdd : ∀ᵐ x ∂volume.restrict {x ∈ ball x₀ R | c < x k}, |h x| ≤ M)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hw_lp : MemLp w 2 (volume.restrict {x ∈ ball x₀ R | c < x k}))
    (hG_lp : MemLp G 2 (volume.restrict {x ∈ ball x₀ R | c < x k}))
    (hweak : HasWeakFDerivOn volume
      ⟨{x ∈ ball x₀ R | c < x k}, isOpen_ball.inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)⟩
      w (fun x => innerSL ℝ (G x)))
    (hweak_pde : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball x₀ R →
      ∫ x in {x ∈ ball x₀ R | c < x k}, matrixBilinearForm (A x) (gradient φ x) (G x) =
        ∫ x in {x ∈ ball x₀ R | c < x k}, h x * φ x) :
    ∃ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (K : ℝ≥0),
      ContDiffOn ℝ 1 g (ball x₀ (R / 4)) ∧
      w =ᵐ[volume.restrict ({x ∈ ball x₀ (R / 4) | c < x k})] g ∧
      G =ᵐ[volume.restrict ({x ∈ ball x₀ (R / 4) | c < x k})] gradient g ∧
      HolderOnWith K ((1 / 2 : ℝ).toNNReal) (gradient g) (ball x₀ (R / 4)) ∧
      (∀ x ∈ ball x₀ (R / 4), g (coordReflect k c x) = g x) ∧
      (∀ x ∈ ball x₀ (R / 4), x k = c → gradient g x k = 0) := by
  let A_ext : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun x => if c ≤ x k then A x else A (coordReflect k c x)
  let w_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x => if c ≤ x k then w x else w (coordReflect k c x)
  let G_ext : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x => if c ≤ x k then G x else coordReflectLin k (G (coordReflect k c x))
  let h_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x => if c ≤ x k then h x else h (coordReflect k c x)
  have hA_ext_ell := uniformlyEllipticOn_evenReflect hx₀ hA_ell
  have hA_ext_hol := holderOnWith_matrixBilinearForm_evenReflect hx₀ hA_hol
  have hA_ext_meas : AEStronglyMeasurable (fun x => matrixBilinearForm (A_ext x))
      (volume.restrict (ball x₀ R)) :=
    (hA_ext_hol.continuousOn (by rw [Real.toNNReal_pos]; norm_num)).aestronglyMeasurable
      measurableSet_ball
  have hw_ext_lp : MemLp w_ext 2 (volume.restrict (ball x₀ R)) :=
    memLp_piecewise_reflect hR k isOpen_ball Subset.rfl (coordReflect_mem_ball_iff hx₀)
      (ContinuousLinearMap.id ℝ ℝ) hw_lp
  have hG_ext_lp : MemLp G_ext 2 (volume.restrict (ball x₀ R)) :=
    memLp_piecewise_reflect hR k isOpen_ball Subset.rfl (coordReflect_mem_ball_iff hx₀)
      (coordReflectLin k).toContinuousLinearMap hG_lp
  obtain ⟨hh_ext_meas, hh_ext_bdd⟩ :=
    ae_meas_and_bdd_piecewise_reflect hR k (by norm_num : |(1 : ℝ)| = 1) isOpen_ball Subset.rfl
      (coordReflect_mem_ball_iff hx₀) hh_meas hh_bdd
  have hh_ext_meas' : AEStronglyMeasurable h_ext (volume.restrict (ball x₀ R)) := by
    simpa [h_ext] using hh_ext_meas
  have hh_ext_bdd' : ∀ᵐ x ∂volume.restrict (ball x₀ R), |h_ext x| ≤ M := by
    simpa [h_ext] using hh_ext_bdd
  have hweak_ext := hasWeakFDerivOn_evenReflect_open hR k isOpen_ball Subset.rfl
    (coordReflect_mem_ball_iff hx₀) hw_lp hG_lp hweak
  have hpde_ext := weak_pde_evenReflect_open hR hM k hx₀ isOpen_ball Subset.rfl
    (coordReflect_mem_ball_iff hx₀) hA_ell hA_ext_meas hA_bd hG_lp hh_meas hh_bdd hweak_pde
  obtain ⟨g, K, hg_c1, hwg, hGg, hK⟩ :=
    PaperLib.exists_contDiffOn_one_and_holder_gradient_of_raw isOpen_ball hR hM
      (show (0 : ℝ≥0) < (1 / 2 : ℝ).toNNReal by norm_num)
      (show (1 / 2 : ℝ).toNNReal < 1 by norm_num) Subset.rfl
      hA_ext_ell hA_ext_hol hh_ext_meas' hh_ext_bdd' hw_ext_lp hG_ext_lp hweak_ext hpde_ext
  have hBp4_open : IsOpen {x ∈ ball x₀ (R / 4) | c < x k} :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
  have hBp4_sub : {x ∈ ball x₀ (R / 4) | c < x k} ⊆ ball x₀ (R / 4) := fun _ h => h.1
  have hwg_p : w =ᵐ[volume.restrict {x ∈ ball x₀ (R / 4) | c < x k}] g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBp4_sub hwg,
      ae_restrict_mem hBp4_open.measurableSet] with x h1 hx
    simpa only [w_ext, ite_eq_left hx.2.le] using h1
  have hGg_p : G =ᵐ[volume.restrict {x ∈ ball x₀ (R / 4) | c < x k}] gradient g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBp4_sub hGg,
      ae_restrict_mem hBp4_open.measurableSet] with x h1 hx
    simpa only [G_ext, ite_eq_left hx.2.le] using h1
  have hg_even : ∀ x ∈ ball x₀ (R / 4), g (coordReflect k c x) = g x := by
    have hpre : coordReflect k c ⁻¹' ball x₀ (R / 4) = ball x₀ (R / 4) := by
      ext x; exact coordReflect_mem_ball_iff hx₀ x
    have hmp := (coordReflect_measurePreserving k c).restrict_preimage_emb
      (coordReflect_measurableEmbedding k c) (ball x₀ (R / 4))
    rw [hpre] at hmp
    have hcomp_ae : (fun x => w_ext (coordReflect k c x)) =ᵐ[volume.restrict (ball x₀ (R / 4))]
        fun x => g (coordReflect k c x) := hmp.quasiMeasurePreserving.ae_eq_comp hwg
    have hw_symm : (fun x => w_ext (coordReflect k c x)) =ᵐ[volume.restrict (ball x₀ (R / 4))]
        w_ext := by
      have h0 : volume {x ∈ ball x₀ (R / 4) | x k = c} = 0 :=
        volume_ball_inter_coord_eq_zero (by linarith) k c
      have hae_ne : ∀ᵐ x ∂volume.restrict (ball x₀ (R / 4)), x k ≠ c := by
        rw [ae_restrict_iff' measurableSet_ball, ae_iff]
        exact measure_mono_null (fun x hx => by
          push Not at hx; exact hx) h0
      filter_upwards [hae_ne] with x hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hrx : c ≤ coordReflect k c x k := by
          rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith
        simp only [w_ext, ite_eq_left hrx, ite_eq_right (not_le.2 hlt)]
      · have hrx : ¬ c ≤ coordReflect k c x k := by
          rw [coordReflect_apply_coord, ite_eq_left rfl]; linarith
        simp only [w_ext, ite_eq_right hrx, ite_eq_left hgt.le, coordReflect_invol]
    have hg_ae : (fun x => g (coordReflect k c x)) =ᵐ[volume.restrict (ball x₀ (R / 4))] g :=
      (hcomp_ae.symm.trans hw_symm).trans hwg
    have hcont_comp : ContinuousOn (fun x => g (coordReflect k c x)) (ball x₀ (R / 4)) :=
      hg_c1.continuousOn.comp (coordReflect_continuous k c).continuousOn
        fun x hx => (coordReflect_mem_ball_iff hx₀ x).2 hx
    exact eqOn_of_ae_eq_of_continuousOn_open isOpen_ball hcont_comp hg_c1.continuousOn hg_ae
  have hg_neumann : ∀ x ∈ ball x₀ (R / 4), x k = c → gradient g x k = 0 := by
    intro x hx hxk
    have hev : (fun y => g (coordReflect k c y)) =ᶠ[𝓝 x] g :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hg_even
    have hdiff : DifferentiableAt ℝ g x :=
      (hg_c1.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
    have hrx : coordReflect k c x = x := coordReflect_self_of_eq k hxk
    have h1 := gradient_comp_coordReflect k c (hrx.symm ▸ hdiff)
    rw [hrx] at h1
    have h2 : gradient (fun y => g (coordReflect k c y)) x = gradient g x := by
      rw [gradient, hev.fderiv_eq]; rfl
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v k) (h2.symm.trans h1)
    rw [coordReflectLin_apply_coord, ite_eq_left rfl] at h3
    linarith
  exact ⟨g, K, hg_c1, hwg_p, hGg_p, hK, hg_even, hg_neumann⟩

end EvenReflection

end

end TauCeti.PDE
