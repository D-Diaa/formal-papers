module

public import PaperLib.Geometry.Sphere.SphericalDesign

/-!
# Polyhedral Spherical `t`-Design Witnesses and Sharpness on `S²`

Constructs the unit-sphere vertex configurations of the five Platonic solids and the
icosidodecahedron in `S² ⊆ EuclideanSpace ℝ (Fin 3)` and proves their exact spherical `t`-design
degrees using the monomial quadrature criterion of
`PaperLib.Geometry.Sphere.SphericalDesign`:

1. **Signed-cyclic symmetry lemma** (`isSphericalDesign_of_signed_cyclic_fin3`): reduces degree-`t`
   monomial quadrature (`t ≤ 5`) for configurations invariant under coordinate reflection
   `x₀ ↦ -x₀` and cyclic coordinate permutation `(x₀, x₁, x₂) ↦ (x₁, x₂, x₀)` to the single fourth
   moment `|ι|⁻¹ ∑ i, y_{i,0}^4 = 1 / 5` (when `4 ≤ t`).
2. **Platonic and icosidodecahedral `t`-designs**:
   * Regular tetrahedron (`tetrahedronPoints`, `4` vertices): tight spherical `2`-design
     (`isSphericalDesign_tetrahedron`, `not_isSphericalDesign_tetrahedron_three`).
   * Regular octahedron (`octahedronPoints`, `6` vertices): spherical `3`-design, not a `4`-design
     (`isSphericalDesign_octahedron`, `not_isSphericalDesign_octahedron_four`).
   * Regular hexahedron/cube (`hexahedronPoints`, `8` vertices): spherical `3`-design, not a
     `4`-design (`isSphericalDesign_hexahedron`, `not_isSphericalDesign_hexahedron_four`).
   * Regular icosahedron (`icosahedronPoints`, `12` vertices), regular dodecahedron
     (`dodecahedronPoints`, `20` vertices), and icosidodecahedron (`icosidodecahedronPoints`,
     `30` vertices): spherical `5`-designs (`isSphericalDesign_icosahedron`,
     `isSphericalDesign_dodecahedron`, `isSphericalDesign_icosidodecahedron`).

## Main declarations

* `InnerProductGeometry.tetrahedronPoints`, `InnerProductGeometry.tetrahedronPoints_apply`,
  `InnerProductGeometry.isSphericalDesign_tetrahedron`,
  `InnerProductGeometry.not_isSphericalDesign_tetrahedron_three`.
* `InnerProductGeometry.octahedronPoints`, `InnerProductGeometry.octahedronPoints_apply`,
  `InnerProductGeometry.isSphericalDesign_octahedron`,
  `InnerProductGeometry.not_isSphericalDesign_octahedron_four`.
* `InnerProductGeometry.hexahedronPoints`, `InnerProductGeometry.hexahedronPoints_apply`,
  `InnerProductGeometry.isSphericalDesign_hexahedron`,
  `InnerProductGeometry.not_isSphericalDesign_hexahedron_four`.
* `InnerProductGeometry.icosahedronPoints`, `InnerProductGeometry.icosahedronPoints_apply`,
  `InnerProductGeometry.isSphericalDesign_icosahedron`.
* `InnerProductGeometry.dodecahedronPoints`, `InnerProductGeometry.dodecahedronPoints_apply`,
  `InnerProductGeometry.isSphericalDesign_dodecahedron`.
* `InnerProductGeometry.icosidodecahedronPoints`,
  `InnerProductGeometry.icosidodecahedronPoints_apply`,
  `InnerProductGeometry.isSphericalDesign_icosidodecahedron`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped BigOperators InnerProductSpace

namespace InnerProductGeometry

section PolyhedralWitnessesS2

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := Metric.sphere (0 : E3) 1

private noncomputable def fin3EquivFinrank : Fin 3 ≃ Fin (Module.finrank ℝ E3) :=
  finCongr finrank_euclideanSpace_fin.symm

private noncomputable def stdBasisFin3 :
    OrthonormalBasis (Fin (Module.finrank ℝ E3)) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).reindex fin3EquivFinrank

private lemma stdBasisFin3_repr_apply (v : E3) (k : Fin 3) :
    (stdBasisFin3.repr v) (fin3EquivFinrank k) = v k := by
  rw [stdBasisFin3, OrthonormalBasis.repr_reindex, Equiv.symm_apply_apply,
    EuclideanSpace.basisFun_repr]

private lemma sphere_fin3_norm_sq_eq (x : S2) :
    (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 = 1 := by
  have h := congrArg (· ^ 2) (norm_eq_of_mem_sphere x)
  rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma isSphericalDesign_of_signed_cyclic_fin3 {ι : Type*} [Fintype ι] [Nonempty ι]
    {y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (σ_neg0 : ι ≃ ι) (σ_cyc : ι ≃ ι)
    (h_neg0 : ∀ i, (y (σ_neg0 i) : E3) 0 = -(y i : E3) 0 ∧
      (y (σ_neg0 i) : E3) 1 = (y i : E3) 1 ∧ (y (σ_neg0 i) : E3) 2 = (y i : E3) 2)
    (h_cyc : ∀ i, (y (σ_cyc i) : E3) 0 = (y i : E3) 1 ∧
      (y (σ_cyc i) : E3) 1 = (y i : E3) 2 ∧ (y (σ_cyc i) : E3) 2 = (y i : E3) 0)
    {t : ℕ} (ht : t ≤ 5)
    (h4 : 4 ≤ t → ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (y i : E3) 0 ^ 4) = 1 / 5) :
    IsSphericalDesign y t := by
  let M : ℕ → ℕ → ℕ → ℝ := fun a b c ↦
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (y i : E3) 0 ^ a * (y i : E3) 1 ^ b * (y i : E3) 2 ^ c
  have hcyc : ∀ a b c : ℕ, M a b c = M b c a := fun a b c ↦ by
    dsimp only [M]; congr 1; refine Fintype.sum_equiv σ_cyc _ _ fun i ↦ ?_
    obtain ⟨h0, h1, h2⟩ := h_cyc i; rw [h0, h1, h2]; ring
  have hodd0 : ∀ {a : ℕ}, Odd a → ∀ b c : ℕ, M a b c = 0 := fun {a} ha b c ↦ by
    have heq : M a b c = -M a b c := by
      dsimp only [M]; rw [← mul_neg]; congr 1; rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv σ_neg0 _ _ fun i ↦ ?_
      obtain ⟨h0, h1, h2⟩ := h_neg0 i; rw [h0, h1, h2, ha.neg_pow]; ring
    linarith
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hM000 : M 0 0 0 = 1 := by dsimp only [M]; simp [hcard]
  have hM200 : M 2 0 0 = 1 / 3 := by
    have h020 : M 0 2 0 = M 2 0 0 := hcyc 0 2 0
    have h002 : M 0 0 2 = M 2 0 0 := (hcyc 0 0 2).trans h020
    have hsum : M 2 0 0 + M 0 2 0 + M 0 0 2 = 1 := by
      dsimp only [M]
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hid : ∑ i : ι, ((y i : E3) 0 ^ 2 * (y i : E3) 1 ^ 0 * (y i : E3) 2 ^ 0 +
          (y i : E3) 0 ^ 0 * (y i : E3) 1 ^ 2 * (y i : E3) 2 ^ 0 +
          (y i : E3) 0 ^ 0 * (y i : E3) 1 ^ 0 * (y i : E3) 2 ^ 2) = (Fintype.card ι : ℝ) := by
        simp_rw [pow_zero, mul_one, one_mul, sphere_fin3_norm_sq_eq, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [hid, inv_mul_cancel₀ hcard]
    linarith
  have h020 : M 0 2 0 = 1 / 3 := (hcyc 0 2 0).trans hM200
  have h002 : M 0 0 2 = 1 / 3 := (hcyc 0 0 2).trans h020
  refine isSphericalDesign_of_monomial_fin3 ht fun a b c habc ↦ ?_
  change M a b c = sphereFin3MonomialIntegral a b c
  by_cases ha : Odd a
  · rw [hodd0 ha b c, sphereFin3MonomialIntegral_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ha) h]
  by_cases hb : Odd b
  · rw [hcyc, hodd0 hb c a, sphereFin3MonomialIntegral_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inl hb)) h]
  by_cases hc : Odd c
  · rw [hcyc, hcyc, hodd0 hc a b, sphereFin3MonomialIntegral_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inr hc)) h]
  have habc5 : a + b + c ≤ 5 := habc.trans ht
  obtain ⟨p, rfl⟩ := Nat.not_odd_iff_even.mp ha
  obtain ⟨q, rfl⟩ := Nat.not_odd_iff_even.mp hb
  obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hc
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 := by omega
  have hr : r ≤ 2 := by omega
  by_cases h4t : 4 ≤ t
  · have hM400 : M 4 0 0 = 1 / 5 := by simpa [M] using h4 h4t
    have h040 : M 0 4 0 = 1 / 5 := (hcyc 0 4 0).trans hM400
    have h004 : M 0 0 4 = 1 / 5 := (hcyc 0 0 4).trans h040
    have hM220 : M 2 2 0 = 1 / 15 := by
      have h022 : M 0 2 2 = M 2 2 0 := hcyc 0 2 2
      have h202 : M 2 0 2 = M 2 2 0 := (hcyc 2 0 2).trans h022
      have hsum :
          (M 4 0 0 + M 0 4 0 + M 0 0 4) + (2 * M 2 2 0 + 2 * M 2 0 2 + 2 * M 0 2 2) = 1 := by
        dsimp only [M]
        simp_rw [pow_zero, mul_one, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hpt : ∀ i : ι,
            ((Fintype.card ι : ℝ)⁻¹ * (y i : E3) 0 ^ 4 +
             (Fintype.card ι : ℝ)⁻¹ * (y i : E3) 1 ^ 4 +
             (Fintype.card ι : ℝ)⁻¹ * (y i : E3) 2 ^ 4) +
            (2 * ((Fintype.card ι : ℝ)⁻¹ * ((y i : E3) 0 ^ 2 * (y i : E3) 1 ^ 2)) +
             2 * ((Fintype.card ι : ℝ)⁻¹ * ((y i : E3) 0 ^ 2 * (y i : E3) 2 ^ 2)) +
             2 * ((Fintype.card ι : ℝ)⁻¹ * ((y i : E3) 1 ^ 2 * (y i : E3) 2 ^ 2))) =
            (Fintype.card ι : ℝ)⁻¹ := fun i ↦ by
          have hsq := congrArg (· ^ 2) (sphere_fin3_norm_sq_eq (y i))
          linear_combination (Fintype.card ι : ℝ)⁻¹ * hsq
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]
      linarith
    have h022 : M 0 2 2 = 1 / 15 := (hcyc 0 2 2).trans hM220
    have h202 : M 2 0 2 = 1 / 15 := (hcyc 2 0 2).trans h022
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first
      | omega
      | (rw [sphereFin3MonomialIntegral_of_even_le_five habc5 (by decide) (by decide) (by decide)];
          norm_num [hM000, hM200, h020, h002, hM400, h040, h004, hM220, h202, h022])
  · have hdeg2 : (p + p) + (q + q) + (r + r) ≤ 2 := by omega
    interval_cases p <;> interval_cases q <;> interval_cases r <;> first
      | omega
      | (rw [sphereFin3MonomialIntegral_of_even_le_five habc5 (by decide) (by decide) (by decide)];
          norm_num [hM000, hM200, h020, h002])

private lemma mem_sphere_fin3 (v : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    WithLp.toLp 2 v ∈ S2 := by
  rw [mem_sphere_zero_iff_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simpa [Real.norm_eq_abs, sq_abs] using hv

private def mkSphereFin3 (v : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) : S2 :=
  ⟨WithLp.toLp 2 v, mem_sphere_fin3 v hv⟩

private lemma unit_cube_coord_sq (s₀ s₁ s₂ : ℝ) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1)
    (hs₂ : s₂ ^ 2 = 1) :
    (s₀ / Real.sqrt 3) ^ 2 + (s₁ / Real.sqrt 3) ^ 2 + (s₂ / Real.sqrt 3) ^ 2 = 1 := by
  rw [div_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), hs₀, hs₁, hs₂]; norm_num

private lemma unit_icosa_coord_sq (s₁ s₂ : ℝ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    let φ := (1 + Real.sqrt 5) / 2
    let r := Real.sqrt (1 + φ ^ 2)
    (0 : ℝ) ^ 2 + (s₁ / r) ^ 2 + (s₂ * φ / r) ^ 2 = 1 := by
  intro φ r
  have hr : r ^ 2 = 1 + φ ^ 2 := Real.sq_sqrt (by positivity)
  have hr_ne : 1 + φ ^ 2 ≠ 0 := by positivity
  rw [zero_pow (by norm_num), zero_add, div_pow, div_pow, mul_pow, hs₁, hs₂, one_mul, hr,
    ← add_div, div_self hr_ne]

private lemma unit_dodeca_coord_sq (s₁ s₂ : ℝ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    let φ := (1 + Real.sqrt 5) / 2
    (0 : ℝ) ^ 2 + (s₁ * φ / Real.sqrt 3) ^ 2 + (s₂ * φ⁻¹ / Real.sqrt 3) ^ 2 = 1 := by
  intro φ
  have hφ2 : φ ^ 2 = φ + 1 := by
    dsimp [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hφ_inv : φ⁻¹ = φ - 1 := by
    refine inv_eq_of_mul_eq_one_right ?_; linear_combination hφ2
  rw [zero_pow (by norm_num), zero_add, div_pow, div_pow, mul_pow, mul_pow,
    hs₁, hs₂, one_mul, one_mul, hφ_inv, Real.sq_sqrt (by norm_num)]
  linear_combination (2 / 3 : ℝ) * hφ2

private lemma unit_icosidodeca_coord_sq (s₀ s₁ s₂ : ℝ)
    (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    let φ := (1 + Real.sqrt 5) / 2
    (s₀ * (1 / 2)) ^ 2 + (s₁ * (φ⁻¹ / 2)) ^ 2 + (s₂ * (φ / 2)) ^ 2 = 1 := by
  intro φ
  have hφ2 : φ ^ 2 = φ + 1 := by
    dsimp [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hφ_inv : φ⁻¹ = φ - 1 := by
    refine inv_eq_of_mul_eq_one_right ?_; linear_combination hφ2
  rw [mul_pow, mul_pow, mul_pow, hs₀, hs₁, hs₂, one_mul, one_mul, one_mul, hφ_inv]
  linear_combination (1 / 2 : ℝ) * hφ2

private def signBit (b : ℕ) : ℝ := if b = 0 then 1 else -1

private lemma signBit_sq (b : ℕ) : signBit b ^ 2 = 1 := by
  dsimp [signBit]; split_ifs <;> norm_num

private def tetraSign : Fin 4 → Fin 3 → ℝ :=
  ![ ![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1] ]

private lemma tetraSign_sq (j : Fin 4) (k : Fin 3) : tetraSign j k ^ 2 = 1 := by
  fin_cases j <;> fin_cases k <;> norm_num [tetraSign]

/-- The 4 vertices of a regular tetrahedron inscribed in `S² ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def tetrahedronPoints : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  fun i ↦ mkSphereFin3 (fun k ↦ tetraSign i k / Real.sqrt 3)
    (unit_cube_coord_sq _ _ _ (tetraSign_sq i 0) (tetraSign_sq i 1) (tetraSign_sq i 2))

/-- Coordinate formula for `tetrahedronPoints`. -/
@[simp] theorem tetrahedronPoints_apply (i : Fin 4) (k : Fin 3) :
    (tetrahedronPoints i : EuclideanSpace ℝ (Fin 3)) k =
      (![ ![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1] ] i) k / Real.sqrt 3 := by
  simp only [tetrahedronPoints, mkSphereFin3, tetraSign]

/-- The regular tetrahedron `tetrahedronPoints` is a spherical `2`-design on `S²`. -/
theorem isSphericalDesign_tetrahedron : IsSphericalDesign tetrahedronPoints 2 := by
  refine isSphericalDesign_of_monomial_fin3 (by omega) fun a b c habc ↦ ?_
  have habc5 : a + b + c ≤ 5 := by omega
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  have hc : c ≤ 2 := by omega
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, hsq, one_div]
  have h2 : (-1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, neg_one_sq, hsq]
  have hodd_val : ∀ x y z : ℕ, Odd x ∨ Odd y ∨ Odd z →
      sphereFin3MonomialIntegral x y z = 0 := fun x y z h ↦ by
    rw [sphereFin3MonomialIntegral_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first
    | omega
    | (rw [sphereFin3MonomialIntegral_of_even_le_five habc5 (by decide) (by decide) (by decide)];
        dsimp [tetrahedronPoints, mkSphereFin3, tetraSign];
        rw [Fintype.card_fin, Fin.sum_univ_four]; norm_num [h1, h2])
    | (rw [hodd_val _ _ _ (by decide)];
        dsimp [tetrahedronPoints, mkSphereFin3, tetraSign];
        rw [Fintype.card_fin, Fin.sum_univ_four]; norm_num [h1, h2]; ring)

/-- Sharpness witness: `tetrahedronPoints` is not a spherical `3`-design on `S²`. -/
theorem not_isSphericalDesign_tetrahedron_three : ¬ IsSphericalDesign tetrahedronPoints 3 := by
  intro h
  let P : MvPolynomial (Fin (Module.finrank ℝ E3)) ℝ :=
    MvPolynomial.X (fin3EquivFinrank 0) *
      MvPolynomial.X (fin3EquivFinrank 1) * MvPolynomial.X (fin3EquivFinrank 2)
  have hP : P.totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_mul _ _).trans <|
      Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (by simp : _ ≤ 2))
        (by simp : _ ≤ 1)
  have hq := h stdBasisFin3 P hP
  have heval : ∀ v : E3,
      MvPolynomial.eval (fun a ↦ (stdBasisFin3.repr v) a) P = v 0 * v 1 * v 2 := fun v ↦ by
    simp [P, stdBasisFin3_repr_apply]
  simp_rw [heval] at hq
  have hL : ((Fintype.card (Fin 4) : ℝ)⁻¹ *
      ∑ i : Fin 4, (tetrahedronPoints i : E3) 0 *
        (tetrahedronPoints i : E3) 1 * (tetrahedronPoints i : E3) 2) =
      (Real.sqrt 3)⁻¹ ^ 3 := by
    rw [Fintype.card_fin, Fin.sum_univ_four]
    dsimp [tetrahedronPoints, mkSphereFin3, tetraSign]; norm_num; ring
  have hR : (∫ x : S2, (x : E3) 0 * (x : E3) 1 * (x : E3) 2
      ∂TauCeti.Probability.uniformSphereMeasure E3) = 0 := by
    have hpow : (fun x : S2 ↦ (x : E3) 0 * (x : E3) 1 * (x : E3) 2) =
        fun x : S2 ↦ (x : E3) 0 ^ 1 * (x : E3) 1 ^ 1 * (x : E3) 2 ^ 1 := by ext x; ring
    rw [hpow, integral_sphere_fin3_monomial (by omega : 1 + 1 + 1 ≤ 5),
      sphereFin3MonomialIntegral_def, ite_eq_left_iff.mpr (by decide)]
  rw [hL, hR] at hq
  exact absurd hq (by positivity)

private def octaVec : Fin 6 → Fin 3 → ℝ :=
  ![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1] ]

private lemma octaVec_norm_sq (j : Fin 6) :
    octaVec j 0 ^ 2 + octaVec j 1 ^ 2 + octaVec j 2 ^ 2 = 1 := by
  fin_cases j <;> norm_num [octaVec]

/-- The 6 vertices `(±1, 0, 0), (0, ±1, 0), (0, 0, ±1)` of a regular octahedron on `S²`. -/
def octahedronPoints : Fin 6 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  fun i ↦ mkSphereFin3 (octaVec i) (octaVec_norm_sq i)

/-- Coordinate formula for `octahedronPoints`. -/
@[simp] theorem octahedronPoints_apply (i : Fin 6) (k : Fin 3) :
    (octahedronPoints i : EuclideanSpace ℝ (Fin 3)) k =
      (![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1] ] i) k := by
  dsimp only [octahedronPoints, mkSphereFin3, octaVec]

/-- The regular octahedron `octahedronPoints` is a spherical `3`-design on `S²`. -/
theorem isSphericalDesign_octahedron : IsSphericalDesign octahedronPoints 3 := by
  let fneg : Fin 6 → Fin 6 := ![3, 1, 2, 0, 4, 5]
  let fcyc : Fin 6 → Fin 6 := ![2, 0, 1, 5, 3, 4]
  let finv : Fin 6 → Fin 6 := ![1, 2, 0, 4, 5, 3]
  let σ_neg0 : Fin 6 ≃ Fin 6 := ⟨fneg, fneg, by decide, by decide⟩
  let σ_cyc : Fin 6 ≃ Fin 6 := ⟨fcyc, finv, by decide, by decide⟩
  refine isSphericalDesign_of_signed_cyclic_fin3 σ_neg0 σ_cyc
    (fun i ↦ by fin_cases i <;> dsimp [σ_neg0, fneg, octahedronPoints, mkSphereFin3, octaVec] <;>
      norm_num)
    (fun i ↦ by fin_cases i <;> dsimp [σ_cyc, fcyc, octahedronPoints, mkSphereFin3, octaVec] <;>
      norm_num)
    (by omega) (fun h ↦ by omega)

/-- Sharpness witness: `octahedronPoints` is not a spherical `4`-design on `S²`. -/
theorem not_isSphericalDesign_octahedron_four : ¬ IsSphericalDesign octahedronPoints 4 := by
  intro h
  let P : MvPolynomial (Fin (Module.finrank ℝ E3)) ℝ :=
    MvPolynomial.X (fin3EquivFinrank 0) ^ 4
  have hP : P.totalDegree ≤ 4 := (MvPolynomial.totalDegree_pow _ 4).trans (by simp)
  have hq := h stdBasisFin3 P hP
  have heval : ∀ v : E3,
      MvPolynomial.eval (fun a ↦ (stdBasisFin3.repr v) a) P = v 0 ^ 4 := fun v ↦ by
    simp [P, stdBasisFin3_repr_apply]
  simp_rw [heval] at hq
  have hL : ((Fintype.card (Fin 6) : ℝ)⁻¹ *
      ∑ i : Fin 6, (octahedronPoints i : E3) 0 ^ 4) = 1 / 3 := by
    rw [Fintype.card_fin, Fin.sum_univ_six]
    dsimp [octahedronPoints, mkSphereFin3, octaVec]; norm_num
  have hR : (∫ x : S2, (x : E3) 0 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 5 := by
    have hpow : (fun x : S2 ↦ (x : E3) 0 ^ 4) =
        fun x : S2 ↦ (x : E3) 0 ^ 4 * (x : E3) 1 ^ 0 * (x : E3) 2 ^ 0 := by ext x; ring
    rw [hpow, integral_sphere_fin3_monomial (by omega : 4 + 0 + 0 ≤ 5),
      sphereFin3MonomialIntegral_of_even_le_five (by omega) (by decide) (by decide) (by decide)]
    norm_num
  rw [hL, hR] at hq; norm_num at hq

private def hexaSign : Fin 8 → Fin 3 → ℝ :=
  ![ ![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1],
     ![-1, -1, -1], ![-1, 1, 1], ![1, -1, 1], ![1, 1, -1] ]

private lemma hexaSign_sq (j : Fin 8) (k : Fin 3) : hexaSign j k ^ 2 = 1 := by
  fin_cases j <;> fin_cases k <;> norm_num [hexaSign]

/-- The 8 vertices `(±1/√3, ±1/√3, ±1/√3)` of a regular hexahedron (cube) on `S²`. -/
def hexahedronPoints : Fin 8 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  fun i ↦ mkSphereFin3 (fun k ↦ hexaSign i k / Real.sqrt 3)
    (unit_cube_coord_sq _ _ _ (hexaSign_sq i 0) (hexaSign_sq i 1) (hexaSign_sq i 2))

/-- Coordinate formula for `hexahedronPoints`. -/
@[simp] theorem hexahedronPoints_apply (i : Fin 8) (k : Fin 3) :
    (hexahedronPoints i : EuclideanSpace ℝ (Fin 3)) k =
      (![ ![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1],
          ![-1, -1, -1], ![-1, 1, 1], ![1, -1, 1], ![1, 1, -1] ] i) k / Real.sqrt 3 := by
  dsimp only [hexahedronPoints, mkSphereFin3, hexaSign]

/-- The regular hexahedron `hexahedronPoints` is a spherical `3`-design on `S²`. -/
theorem isSphericalDesign_hexahedron : IsSphericalDesign hexahedronPoints 3 := by
  let fneg : Fin 8 → Fin 8 := ![5, 4, 7, 6, 1, 0, 3, 2]
  let fcyc : Fin 8 → Fin 8 := ![0, 3, 1, 2, 4, 7, 5, 6]
  let finv : Fin 8 → Fin 8 := ![0, 2, 3, 1, 4, 6, 7, 5]
  let σ_neg0 : Fin 8 ≃ Fin 8 := ⟨fneg, fneg, by decide, by decide⟩
  let σ_cyc : Fin 8 ≃ Fin 8 := ⟨fcyc, finv, by decide, by decide⟩
  refine isSphericalDesign_of_signed_cyclic_fin3 σ_neg0 σ_cyc
    (fun i ↦ by fin_cases i <;> dsimp [σ_neg0, fneg, hexahedronPoints, mkSphereFin3, hexaSign] <;>
      simp <;> ring)
    (fun i ↦ by fin_cases i <;> dsimp [σ_cyc, fcyc, hexahedronPoints, mkSphereFin3, hexaSign] <;>
      simp)
    (by omega) (fun h ↦ by omega)

/-- Sharpness witness: `hexahedronPoints` is not a spherical `4`-design on `S²`. -/
theorem not_isSphericalDesign_hexahedron_four : ¬ IsSphericalDesign hexahedronPoints 4 := by
  intro h
  let P : MvPolynomial (Fin (Module.finrank ℝ E3)) ℝ :=
    MvPolynomial.X (fin3EquivFinrank 0) ^ 4
  have hP : P.totalDegree ≤ 4 := (MvPolynomial.totalDegree_pow _ 4).trans (by simp)
  have hq := h stdBasisFin3 P hP
  have heval : ∀ v : E3,
      MvPolynomial.eval (fun a ↦ (stdBasisFin3.repr v) a) P = v 0 ^ 4 := fun v ↦ by
    simp [P, stdBasisFin3_repr_apply]
  simp_rw [heval] at hq
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hL : ((Fintype.card (Fin 8) : ℝ)⁻¹ *
      ∑ i : Fin 8, (hexahedronPoints i : E3) 0 ^ 4) = 1 / 9 := by
    rw [Fintype.card_fin, Fin.sum_univ_eight]
    dsimp [hexahedronPoints, mkSphereFin3, hexaSign]
    have h4 : (Real.sqrt 3) ^ 4 = 9 := by
      calc (Real.sqrt 3) ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hsq]; norm_num
    simp only [div_pow, h4]; norm_num
  have hR : (∫ x : S2, (x : E3) 0 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 5 := by
    have hpow : (fun x : S2 ↦ (x : E3) 0 ^ 4) =
        fun x : S2 ↦ (x : E3) 0 ^ 4 * (x : E3) 1 ^ 0 * (x : E3) 2 ^ 0 := by ext x; ring
    rw [hpow, integral_sphere_fin3_monomial (by omega : 4 + 0 + 0 ≤ 5),
      sphereFin3MonomialIntegral_of_even_le_five (by omega) (by decide) (by decide) (by decide)]
    norm_num
  rw [hL, hR] at hq; norm_num at hq

private def icosaCoord (i : Fin 12) : Fin 3 → ℝ :=
  let φ := (1 + Real.sqrt 5) / 2
  let r := Real.sqrt (1 + φ ^ 2)
  let c := i.1 / 4; let q := i.1 % 4
  let u₁ : ℝ := signBit (q / 2) / r
  let u₂ : ℝ := signBit (q % 2) * φ / r
  if c = 0 then ![0, u₁, u₂] else if c = 1 then ![u₂, 0, u₁] else ![u₁, u₂, 0]

private lemma icosaCoord_norm_sq (i : Fin 12) :
    icosaCoord i 0 ^ 2 + icosaCoord i 1 ^ 2 + icosaCoord i 2 ^ 2 = 1 := by
  dsimp only [icosaCoord]
  have hbase := unit_icosa_coord_sq (signBit (i.1 % 4 / 2)) (signBit (i.1 % 4 % 2))
    (signBit_sq _) (signBit_sq _)
  split_ifs
  · simpa using hbase
  · simpa [add_comm, add_left_comm, add_assoc] using hbase
  · simpa [add_comm, add_left_comm, add_assoc] using hbase

/-- The 12 vertices of a regular icosahedron inscribed in `S²`, given by cyclic permutations of
`(0, ±1 / √(1 + φ²), ±φ / √(1 + φ²))` where `φ = (1 + √5) / 2`. -/
def icosahedronPoints : Fin 12 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  fun i ↦ mkSphereFin3 (icosaCoord i) (icosaCoord_norm_sq i)

/-- Coordinate formula for `icosahedronPoints`. -/
@[simp] theorem icosahedronPoints_apply (i : Fin 12) (k : Fin 3) :
    (icosahedronPoints i : EuclideanSpace ℝ (Fin 3)) k =
      let φ := (1 + Real.sqrt 5) / 2; let r := Real.sqrt (1 + φ ^ 2)
      let c := i.1 / 4; let q := i.1 % 4
      let u₁ : ℝ := (if q / 2 = 0 then 1 else -1) / r
      let u₂ : ℝ := (if q % 2 = 0 then 1 else -1) * φ / r
      (if c = 0 then ![0, u₁, u₂] else if c = 1 then ![u₂, 0, u₁] else ![u₁, u₂, 0]) k := by
  dsimp only [icosahedronPoints, mkSphereFin3, icosaCoord, signBit]

/-- The regular icosahedron `icosahedronPoints` is a spherical `5`-design on `S²`. -/
theorem isSphericalDesign_icosahedron : IsSphericalDesign icosahedronPoints 5 := by
  let fneg : Fin 12 → Fin 12 := ![0, 1, 2, 3, 5, 4, 7, 6, 10, 11, 8, 9]
  let fcyc : Fin 12 → Fin 12 := ![8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7]
  let finv : Fin 12 → Fin 12 := ![4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3]
  let σ_neg0 : Fin 12 ≃ Fin 12 := ⟨fneg, fneg, by decide, by decide⟩
  let σ_cyc : Fin 12 ≃ Fin 12 := ⟨fcyc, finv, by decide, by decide⟩
  refine isSphericalDesign_of_signed_cyclic_fin3 σ_neg0 σ_cyc
    (fun i ↦ by fin_cases i <;>
      dsimp [σ_neg0, fneg, icosahedronPoints, mkSphereFin3, icosaCoord, signBit] <;> simp <;> ring)
    (fun i ↦ by fin_cases i <;>
      dsimp [σ_cyc, fcyc, icosahedronPoints, mkSphereFin3, icosaCoord, signBit] <;> simp)
    (by omega) (fun _ ↦ ?_)
  let φ := (1 + Real.sqrt 5) / 2; let r := Real.sqrt (1 + φ ^ 2)
  have hφ2 : φ ^ 2 = φ + 1 := by
    dsimp [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hr2 : r ^ 2 = 1 + φ ^ 2 := Real.sq_sqrt (by positivity)
  have hr4_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 (by positivity)
  have hsum : ∑ i : Fin 12, (icosahedronPoints i : E3) 0 ^ 4 = (4 * φ ^ 4 + 4) / r ^ 4 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    dsimp [icosahedronPoints, mkSphereFin3, icosaCoord, signBit]
    change _ = (4 * φ ^ 4 + 4) / r ^ 4; ring
  have hr4 : r ^ 4 = (1 + φ ^ 2) ^ 2 := by rw [← hr2]; ring
  have hnum : 4 * φ ^ 4 + 4 = (12 / 5 : ℝ) * r ^ 4 := by
    rw [hr4]; linear_combination (8 / 5 : ℝ) * (φ ^ 2 + φ - 1) * hφ2
  rw [Fintype.card_fin, hsum, hnum, mul_div_cancel_right₀ _ hr4_ne]; norm_num

private def dodecaCoord (i : Fin 20) : Fin 3 → ℝ :=
  if i.1 < 8 then
    fun k ↦ hexaSign ⟨i.1 % 8, Nat.mod_lt _ (by omega)⟩ k / Real.sqrt 3
  else
    let φ := (1 + Real.sqrt 5) / 2
    let j := i.1 - 8; let c := j / 4; let q := j % 4
    let u₁ : ℝ := signBit (q / 2) * φ / Real.sqrt 3
    let u₂ : ℝ := signBit (q % 2) * φ⁻¹ / Real.sqrt 3
    if c = 0 then ![0, u₁, u₂] else if c = 1 then ![u₂, 0, u₁] else ![u₁, u₂, 0]

private lemma dodecaCoord_norm_sq (i : Fin 20) :
    dodecaCoord i 0 ^ 2 + dodecaCoord i 1 ^ 2 + dodecaCoord i 2 ^ 2 = 1 := by
  dsimp only [dodecaCoord]
  by_cases h : i.1 < 8
  · simp only [h, ↓reduceIte]
    exact unit_cube_coord_sq _ _ _
      (hexaSign_sq ⟨i.1 % 8, _⟩ 0) (hexaSign_sq ⟨i.1 % 8, _⟩ 1) (hexaSign_sq ⟨i.1 % 8, _⟩ 2)
  · simp only [h, ↓reduceIte]
    have hbase := unit_dodeca_coord_sq
      (signBit ((i.1 - 8) % 4 / 2)) (signBit ((i.1 - 8) % 4 % 2))
      (signBit_sq _) (signBit_sq _)
    by_cases hc0 : (i.1 - 8) / 4 = 0
    · simpa [hc0] using hbase
    · by_cases hc1 : (i.1 - 8) / 4 = 1
      · simpa [hc0, hc1, add_comm, add_left_comm, add_assoc] using hbase
      · simpa [hc0, hc1, add_comm, add_left_comm, add_assoc] using hbase

/-- The 20 vertices of a regular dodecahedron inscribed in `S²`, combining `(±1/√3, ±1/√3, ±1/√3)`
with cyclic permutations of `(0, ±φ / √3, ±φ⁻¹ / √3)` where `φ = (1 + √5) / 2`. -/
def dodecahedronPoints : Fin 20 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  fun i ↦ mkSphereFin3 (dodecaCoord i) (dodecaCoord_norm_sq i)

/-- Coordinate formula for `dodecahedronPoints`. -/
@[simp] theorem dodecahedronPoints_apply (i : Fin 20) (k : Fin 3) :
    (dodecahedronPoints i : EuclideanSpace ℝ (Fin 3)) k =
      if i.1 < 8 then
        (![ ![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1],
            ![-1, -1, -1], ![-1, 1, 1], ![1, -1, 1], ![1, 1, -1] ]
          ⟨i.1 % 8, Nat.mod_lt _ (by omega)⟩) k / Real.sqrt 3
      else
        let φ := (1 + Real.sqrt 5) / 2
        let j := i.1 - 8; let c := j / 4; let q := j % 4
        let u₁ : ℝ := (if q / 2 = 0 then 1 else -1) * φ / Real.sqrt 3
        let u₂ : ℝ := (if q % 2 = 0 then 1 else -1) * φ⁻¹ / Real.sqrt 3
        (if c = 0 then ![0, u₁, u₂]
          else if c = 1 then ![u₂, 0, u₁] else ![u₁, u₂, 0]) k := by
  dsimp only [dodecahedronPoints, mkSphereFin3, dodecaCoord, hexaSign, signBit]
  split_ifs <;> rfl

/-- The regular dodecahedron `dodecahedronPoints` is a spherical `5`-design on `S²`. -/
theorem isSphericalDesign_dodecahedron : IsSphericalDesign dodecahedronPoints 5 := by
  let fneg : Fin 20 → Fin 20 :=
    ![5, 4, 7, 6, 1, 0, 3, 2, 8, 9, 10, 11, 13, 12, 15, 14, 18, 19, 16, 17]
  let fcyc : Fin 20 → Fin 20 :=
    ![0, 3, 1, 2, 4, 7, 5, 6, 16, 17, 18, 19, 8, 9, 10, 11, 12, 13, 14, 15]
  let finv : Fin 20 → Fin 20 :=
    ![0, 2, 3, 1, 4, 6, 7, 5, 12, 13, 14, 15, 16, 17, 18, 19, 8, 9, 10, 11]
  let σ_neg0 : Fin 20 ≃ Fin 20 := ⟨fneg, fneg, by decide, by decide⟩
  let σ_cyc : Fin 20 ≃ Fin 20 := ⟨fcyc, finv, by decide, by decide⟩
  refine isSphericalDesign_of_signed_cyclic_fin3 σ_neg0 σ_cyc
    (fun i ↦ by fin_cases i <;>
      dsimp [σ_neg0, fneg, dodecahedronPoints, mkSphereFin3, dodecaCoord, hexaSign, signBit] <;>
      simp <;> ring)
    (fun i ↦ by fin_cases i <;>
      dsimp [σ_cyc, fcyc, dodecahedronPoints, mkSphereFin3, dodecaCoord, hexaSign, signBit] <;>
      simp)
    (by omega) (fun _ ↦ ?_)
  let φ := (1 + Real.sqrt 5) / 2
  have hφ2 : φ ^ 2 = φ + 1 := by
    dsimp [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hφ_inv : φ⁻¹ = φ - 1 := by
    refine inv_eq_of_mul_eq_one_right ?_; linear_combination hφ2
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : (Real.sqrt 3) ^ 4 = 9 := by
    calc (Real.sqrt 3) ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq]; norm_num
  have hsum : ∑ i : Fin 20, (dodecahedronPoints i : E3) 0 ^ 4 =
      8 / 9 + 4 * (φ - 1) ^ 4 / 9 + 4 * φ ^ 4 / 9 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    dsimp [dodecahedronPoints, mkSphereFin3, dodecaCoord, hexaSign, signBit]
    change _ = 8 / 9 + 4 * (φ - 1) ^ 4 / 9 + 4 * φ ^ 4 / 9
    rw [hφ_inv]; simp only [div_pow, mul_pow, one_pow, h4]; ring
  rw [Fintype.card_fin, hsum]
  have hnum : 8 / 9 + 4 * (φ - 1) ^ 4 / 9 + 4 * φ ^ 4 / 9 = 4 := by
    linear_combination (8 / 9 : ℝ) * (φ ^ 2 - φ + 3) * hφ2
  rw [hnum]; norm_num

private def icosidodecaCoord (i : Fin 30) : Fin 3 → ℝ :=
  if i.1 < 6 then octaVec ⟨i.1 % 6, Nat.mod_lt _ (by omega)⟩
  else
    let φ := (1 + Real.sqrt 5) / 2
    let j := i.1 - 6; let c := j / 8; let q := j % 8
    let u₀ : ℝ := signBit (q / 4) * (1 / 2)
    let u₁ : ℝ := signBit ((q / 2) % 2) * (φ⁻¹ / 2)
    let u₂ : ℝ := signBit (q % 2) * (φ / 2)
    if c = 0 then ![u₀, u₁, u₂] else if c = 1 then ![u₂, u₀, u₁] else ![u₁, u₂, u₀]

private lemma icosidodecaCoord_norm_sq (i : Fin 30) :
    icosidodecaCoord i 0 ^ 2 + icosidodecaCoord i 1 ^ 2 + icosidodecaCoord i 2 ^ 2 = 1 := by
  dsimp only [icosidodecaCoord]
  by_cases h : i.1 < 6
  · simp only [h, ↓reduceIte]; exact octaVec_norm_sq ⟨i.1 % 6, _⟩
  · simp only [h, ↓reduceIte]
    have hbase := unit_icosidodeca_coord_sq
      (signBit ((i.1 - 6) % 8 / 4)) (signBit ((i.1 - 6) % 8 / 2 % 2))
      (signBit ((i.1 - 6) % 8 % 2)) (signBit_sq _) (signBit_sq _) (signBit_sq _)
    by_cases hc0 : (i.1 - 6) / 8 = 0
    · simpa [hc0] using hbase
    · by_cases hc1 : (i.1 - 6) / 8 = 1
      · simpa [hc0, hc1, add_comm, add_left_comm, add_assoc] using hbase
      · simpa [hc0, hc1, add_comm, add_left_comm, add_assoc] using hbase

/-- The 30 vertices of an icosidodecahedron inscribed in `S²`, combining `(±1, 0, 0)`,
`(0, ±1, 0)`, `(0, 0, ±1)` with cyclic permutations of `(±1/2, ±φ⁻¹/2, ±φ/2)` where
`φ = (1 + √5) / 2`. -/
def icosidodecahedronPoints : Fin 30 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  fun i ↦ mkSphereFin3 (icosidodecaCoord i) (icosidodecaCoord_norm_sq i)

/-- Coordinate formula for `icosidodecahedronPoints`. -/
@[simp] theorem icosidodecahedronPoints_apply (i : Fin 30) (k : Fin 3) :
    (icosidodecahedronPoints i : EuclideanSpace ℝ (Fin 3)) k =
      if i.1 < 6 then
        (![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1] ]
          ⟨i.1 % 6, Nat.mod_lt _ (by omega)⟩) k
      else
        let φ := (1 + Real.sqrt 5) / 2
        let j := i.1 - 6; let c := j / 8; let q := j % 8
        let u₀ : ℝ := (if q / 4 = 0 then 1 else -1) * (1 / 2)
        let u₁ : ℝ := (if (q / 2) % 2 = 0 then 1 else -1) * (φ⁻¹ / 2)
        let u₂ : ℝ := (if q % 2 = 0 then 1 else -1) * (φ / 2)
        (if c = 0 then ![u₀, u₁, u₂] else if c = 1 then ![u₂, u₀, u₁] else ![u₁, u₂, u₀]) k := by
  dsimp only [icosidodecahedronPoints, mkSphereFin3, icosidodecaCoord, octaVec, signBit]
  split_ifs <;> rfl

/-- The icosidodecahedron `icosidodecahedronPoints` is a spherical `5`-design on `S²`. -/
theorem isSphericalDesign_icosidodecahedron : IsSphericalDesign icosidodecahedronPoints 5 := by
  let fneg : Fin 30 → Fin 30 :=
    ![3, 1, 2, 0, 4, 5,
      10, 11, 12, 13, 6, 7, 8, 9,
      15, 14, 17, 16, 19, 18, 21, 20,
      24, 25, 22, 23, 28, 29, 26, 27]
  let fcyc : Fin 30 → Fin 30 :=
    ![2, 0, 1, 5, 3, 4,
      22, 23, 24, 25, 26, 27, 28, 29,
      6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21]
  let finv : Fin 30 → Fin 30 :=
    ![1, 2, 0, 4, 5, 3,
      14, 15, 16, 17, 18, 19, 20, 21,
      22, 23, 24, 25, 26, 27, 28, 29,
      6, 7, 8, 9, 10, 11, 12, 13]
  let σ_neg0 : Fin 30 ≃ Fin 30 :=
    { toFun := fneg, invFun := fneg, left_inv := by decide, right_inv := by decide }
  let σ_cyc : Fin 30 ≃ Fin 30 :=
    { toFun := fcyc, invFun := finv, left_inv := by decide, right_inv := by decide }
  refine isSphericalDesign_of_signed_cyclic_fin3 σ_neg0 σ_cyc
    (fun i ↦ by fin_cases i <;>
      dsimp [σ_neg0, fneg, icosidodecahedronPoints, mkSphereFin3, icosidodecaCoord, octaVec,
        signBit] <;>
      simp)
    (fun i ↦ by fin_cases i <;>
      dsimp [σ_cyc, fcyc, icosidodecahedronPoints, mkSphereFin3, icosidodecaCoord, octaVec,
        signBit] <;>
      simp)
    (by omega) (fun _ ↦ ?_)
  let φ := (1 + Real.sqrt 5) / 2
  have hφ2 : φ ^ 2 = φ + 1 := by
    dsimp [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hφ_inv : φ⁻¹ = φ - 1 := by
    refine inv_eq_of_mul_eq_one_right ?_; linear_combination hφ2
  have hsum : ∑ i : Fin 30, (icosidodecahedronPoints i : E3) 0 ^ 4 =
      2 + 1 / 2 + φ ^ 4 / 2 + (φ - 1) ^ 4 / 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    dsimp [icosidodecahedronPoints, mkSphereFin3, icosidodecaCoord, octaVec, signBit]
    change _ = 2 + 1 / 2 + φ ^ 4 / 2 + (φ - 1) ^ 4 / 2
    rw [hφ_inv]
    ring
  rw [Fintype.card_fin, hsum]
  have hnum : 2 + 1 / 2 + φ ^ 4 / 2 + (φ - 1) ^ 4 / 2 = 6 := by
    linear_combination (φ ^ 2 - φ + 3) * hφ2
  rw [hnum]
  norm_num

end PolyhedralWitnessesS2

end InnerProductGeometry
