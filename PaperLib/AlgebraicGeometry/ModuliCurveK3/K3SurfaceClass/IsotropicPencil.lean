module

public import PaperLib.AlgebraicGeometry.K3Surface.Lattice

/-!
# Isotropic-Pencil Rank-2 K3 Picard Lattices

Under standard Lean axioms, lattice-theoretic foundations for the isotropic-pencil rank-$2$ K3
Picard lattice
$(\mathbb{Z}^2, B_k)$ ($k \ge 2$) on canonical `Mathlib` and `TauCeti` carriers:

* `isotropicPencilForm`, symmetry, evenness, $(-2)$-freeness for $k \ge 2$ (and sharpness at
  $k = 1$).
* Explicit primitive isometric embeddings `isotropicPencilToHyperbolicTwo` into
  `hyperbolicPlaneTwo` and `isotropicPencilToK3` into `k3Lattice`.
* Effective and nef cones `isotropicPencilEffCone`, `isotropicPencilNefCone` with null-coordinate
  characterization, Saint-Donat very-ampleness arithmetic for $L - E = (1, -1)$ ($k \ge 5$),
  pencil-sum indecomposability, and $(L - 2E)^2 = -4$.

## Main declarations

* `AlgebraicGeometry.isotropicPencilForm`, `AlgebraicGeometry.isSymm_isotropicPencilForm`,
  `AlgebraicGeometry.even_isotropicPencilForm_self`,
  `AlgebraicGeometry.isotropicPencilForm_ne_neg_two`,
  `AlgebraicGeometry.isotropicPencilToHyperbolicTwo`, `AlgebraicGeometry.isotropicPencilToK3`,
  `AlgebraicGeometry.isotropicPencilEffCone`, `AlgebraicGeometry.isotropicPencilNefCone`,
  `AlgebraicGeometry.three_le_isotropicPencilForm_residual_of_isotropic`,
  `AlgebraicGeometry.residual_ne_two_smul`,
  `AlgebraicGeometry.not_exists_isotropicPencil_eff_sum_residual`,
  `AlgebraicGeometry.isotropicPencilForm_sub_two_self`.
-/

@[expose] public section

open Module TauCeti TauCeti.IntegralLattice

namespace AlgebraicGeometry

/-! ### 4. Isotropic-pencil rank-$2$ K3 lattice $(\mathbb{Z}^2, B_k)$ ($k \ge 2$) -/

section IsotropicPencilLattice

/-- The **isotropic-pencil rank-$2$ K3 Picard bilinear form** `B_k` on `ℤ × ℤ` with Gram matrix
`[[4k - 4, k], [k, 0]]` in the basis `L = (1, 0)`, `E = (0, 1)`. -/
def isotropicPencilForm (k : ℤ) : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ
    (fun u v ↦ (4 * k - 4) * u.1 * v.1 + k * (u.1 * v.2 + u.2 * v.1))
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Definitional unfolding of `isotropicPencilForm k` on `u` and `v`. -/
theorem isotropicPencilForm_def (k : ℤ) (u v : ℤ × ℤ) :
    isotropicPencilForm k u v = (4 * k - 4) * u.1 * v.1 + k * (u.1 * v.2 + u.2 * v.1) := rfl

/-- Evaluation formula for `isotropicPencilForm k u v` in coordinates. -/
@[simp, grind =] theorem isotropicPencilForm_apply (k : ℤ) (u v : ℤ × ℤ) :
    isotropicPencilForm k u v = (4 * k - 4) * u.1 * v.1 + k * (u.1 * v.2 + u.2 * v.1) := rfl

/-- Self-pairing formula `B_k((x, y), (x, y)) = 2 x ((2k - 2) x + k y)`. -/
theorem isotropicPencilForm_self (k : ℤ) (u : ℤ × ℤ) :
    isotropicPencilForm k u u = 2 * u.1 * ((2 * k - 2) * u.1 + k * u.2) := by
  simp only [isotropicPencilForm_apply]; ring

/-- Symmetry of `isotropicPencilForm k` for every `k : ℤ`. -/
theorem isSymm_isotropicPencilForm (k : ℤ) : (isotropicPencilForm k).IsSymm :=
  ⟨fun _ _ ↦ by simp only [isotropicPencilForm_apply]; ring⟩

/-- Evenness of `isotropicPencilForm k` for every `k : ℤ`. -/
theorem even_isotropicPencilForm_self (k : ℤ) (u : ℤ × ℤ) : Even (isotropicPencilForm k u u) :=
  ⟨u.1 * ((2 * k - 2) * u.1 + k * u.2), by rw [isotropicPencilForm_self]; ring⟩

/-- **$(-2)$-freeness of $(\mathbb{Z}^2, B_k)$**: for every `k ≥ 2`, `B_k` represents no
`(-2)`-vectors. -/
theorem isotropicPencilForm_ne_neg_two {k : ℤ} (hk : 2 ≤ k) (u : ℤ × ℤ) :
    isotropicPencilForm k u u ≠ -2 := by
  intro h; rw [isotropicPencilForm_self] at h
  have hprod : u.1 * ((2 * k - 2) * u.1 + k * u.2) = -1 := by linarith
  have hu1 : u.1 = 1 ∨ u.1 = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (by linarith : u.1 * (-((2 * k - 2) * u.1 + k * u.2)) = 1)
  rcases hu1 with h1 | hm1
  · rw [h1] at hprod
    have hk1 := Int.eq_one_or_neg_one_of_mul_eq_one (by linarith : k * (u.2 + 2) = 1); omega
  · rw [hm1] at hprod
    have hk1 := Int.eq_one_or_neg_one_of_mul_eq_one (by linarith : k * (2 - u.2) = 1); omega

/-- **Sharpness at `k = 1`**: for `k = 1`, `B_1((1, -1), (1, -1)) = -2`. -/
theorem isotropicPencilForm_one_residual_eq_neg_two :
    isotropicPencilForm 1 (1, -1) (1, -1) = -2 := by simp

private lemma integralForm_hyperbolicPlaneBasis_aux (i j : Fin 2) :
    hyperbolicPlane.integralForm (hyperbolicPlaneBasis i) (hyperbolicPlaneBasis j) =
      if i.val = j.val then 0 else 1 := by
  rw [← hyperbolicPlane.gramMatrix_apply hyperbolicPlaneBasis, gramMatrix_hyperbolicPlaneBasis]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `ℤ`-linear primitive isometric embedding `(ℤ × ℤ, B_k) ↪ U⊕U = hyperbolicPlaneTwo`
sending `(1, 0) ↦ (e₀ + (2k - 2) f₀, k e₁)` and `(0, 1) ↦ (0, f₁)`. -/
noncomputable def isotropicPencilToHyperbolicTwo (k : ℤ) : (ℤ × ℤ) →ₗ[ℤ] hyperbolicPlaneTwo :=
  (LinearMap.fst ℤ ℤ ℤ).smulRight
    (orthogonalSumInl hyperbolicPlane hyperbolicPlane
      (hyperbolicPlaneBasis 0 + (2 * k - 2) • hyperbolicPlaneBasis 1) +
      orthogonalSumInr hyperbolicPlane hyperbolicPlane (k • hyperbolicPlaneBasis 0)) +
  (LinearMap.snd ℤ ℤ ℤ).smulRight
    (orthogonalSumInr hyperbolicPlane hyperbolicPlane (hyperbolicPlaneBasis 1))

/-- Explicit `ℤ`-linear left inverse `U⊕U →ₗ[ℤ] ℤ × ℤ` reading the `(e₀, f₁)` coordinates. -/
noncomputable def hyperbolicTwoToIsotropicPencil : hyperbolicPlaneTwo →ₗ[ℤ] (ℤ × ℤ) :=
  LinearMap.prod
    ((hyperbolicPlaneBasis.coord 0).comp (orthogonalSumFst hyperbolicPlane hyperbolicPlane))
    ((hyperbolicPlaneBasis.coord 1).comp (orthogonalSumSnd hyperbolicPlane hyperbolicPlane))

private lemma orthogonalSumFst_isotropicPencilToHyperbolicTwo (k : ℤ) (u : ℤ × ℤ) :
    orthogonalSumFst hyperbolicPlane hyperbolicPlane (isotropicPencilToHyperbolicTwo k u) =
      u.1 • (hyperbolicPlaneBasis 0 + (2 * k - 2) • hyperbolicPlaneBasis 1) := by
  change orthogonalSumFst hyperbolicPlane hyperbolicPlane
    (u.1 • (orthogonalSumInl hyperbolicPlane hyperbolicPlane
      (hyperbolicPlaneBasis 0 + (2 * k - 2) • hyperbolicPlaneBasis 1) +
      orthogonalSumInr hyperbolicPlane hyperbolicPlane (k • hyperbolicPlaneBasis 0)) +
      u.2 • orthogonalSumInr hyperbolicPlane hyperbolicPlane (hyperbolicPlaneBasis 1)) = _
  simp only [map_add, map_zsmul, orthogonalSumFst_inl, orthogonalSumFst_inr, smul_zero, add_zero]

private lemma orthogonalSumSnd_isotropicPencilToHyperbolicTwo (k : ℤ) (u : ℤ × ℤ) :
    orthogonalSumSnd hyperbolicPlane hyperbolicPlane (isotropicPencilToHyperbolicTwo k u) =
      (u.1 * k) • hyperbolicPlaneBasis 0 + u.2 • hyperbolicPlaneBasis 1 := by
  change orthogonalSumSnd hyperbolicPlane hyperbolicPlane
    (u.1 • (orthogonalSumInl hyperbolicPlane hyperbolicPlane
      (hyperbolicPlaneBasis 0 + (2 * k - 2) • hyperbolicPlaneBasis 1) +
      orthogonalSumInr hyperbolicPlane hyperbolicPlane (k • hyperbolicPlaneBasis 0)) +
      u.2 • orthogonalSumInr hyperbolicPlane hyperbolicPlane (hyperbolicPlaneBasis 1)) = _
  simp only [map_add, map_zsmul, orthogonalSumSnd_inl, orthogonalSumSnd_inr, smul_zero, zero_add,
    smul_smul]

/-- Left-inverse identity: `hyperbolicTwoToIsotropicPencil` cancels
`isotropicPencilToHyperbolicTwo k`. -/
@[simp, grind =] theorem hyperbolicTwoToIsotropicPencil_comp (k : ℤ) (u : ℤ × ℤ) :
    hyperbolicTwoToIsotropicPencil (isotropicPencilToHyperbolicTwo k u) = u := by
  apply Prod.ext
  · change hyperbolicPlaneBasis.coord 0
      (orthogonalSumFst hyperbolicPlane hyperbolicPlane (isotropicPencilToHyperbolicTwo k u)) = u.1
    rw [orthogonalSumFst_isotropicPencilToHyperbolicTwo]
    simp
  · change hyperbolicPlaneBasis.coord 1
      (orthogonalSumSnd hyperbolicPlane hyperbolicPlane (isotropicPencilToHyperbolicTwo k u)) = u.2
    rw [orthogonalSumSnd_isotropicPencilToHyperbolicTwo]
    simp

/-- Injectivity of `isotropicPencilToHyperbolicTwo k`. -/
theorem isotropicPencilToHyperbolicTwo_injective (k : ℤ) :
    Function.Injective (isotropicPencilToHyperbolicTwo k) :=
  Function.LeftInverse.injective (hyperbolicTwoToIsotropicPencil_comp k)

/-- **Primitivity in `U⊕U`**: if `c • w ∈ range (isotropicPencilToHyperbolicTwo k)` (`c ≠ 0`),
then `w ∈ range (isotropicPencilToHyperbolicTwo k)`. -/
theorem mem_range_isotropicPencilToHyperbolicTwo_of_zsmul {k c : ℤ} (hc : c ≠ 0)
    {w : hyperbolicPlaneTwo} (hw : c • w ∈ LinearMap.range (isotropicPencilToHyperbolicTwo k)) :
    w ∈ LinearMap.range (isotropicPencilToHyperbolicTwo k) := by
  obtain ⟨u, hu⟩ := hw
  have hgu : c • hyperbolicTwoToIsotropicPencil w = u := by
    rw [← map_zsmul, ← hu, hyperbolicTwoToIsotropicPencil_comp]
  refine ⟨hyperbolicTwoToIsotropicPencil w, smul_right_injective hyperbolicPlaneTwo hc ?_⟩
  dsimp only
  rw [← map_zsmul, hgu, hu]

/-- **Isometricity into `U⊕U`**: `isotropicPencilToHyperbolicTwo k` preserves
`isotropicPencilForm k`. -/
@[simp, grind =] theorem integralForm_isotropicPencilToHyperbolicTwo (k : ℤ) (u v : ℤ × ℤ) :
    hyperbolicPlaneTwo.integralForm (isotropicPencilToHyperbolicTwo k u)
      (isotropicPencilToHyperbolicTwo k v) = isotropicPencilForm k u v := by
  refine (integralForm_orthogonalSum hyperbolicPlane hyperbolicPlane
    (isotropicPencilToHyperbolicTwo k u) (isotropicPencilToHyperbolicTwo k v)).trans ?_
  rw [orthogonalSumFst_isotropicPencilToHyperbolicTwo,
    orthogonalSumFst_isotropicPencilToHyperbolicTwo,
    orthogonalSumSnd_isotropicPencilToHyperbolicTwo,
    orthogonalSumSnd_isotropicPencilToHyperbolicTwo]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    integralForm_hyperbolicPlaneBasis_aux, Fin.val_zero, Fin.val_one, ↓reduceIte, zero_ne_one,
    one_ne_zero, isotropicPencilForm_apply]
  ring

/-- Canonical primitive isometric inclusion `U⊕U ↪ Λ_K3`. -/
noncomputable def hyperbolicPlaneTwoToK3 : hyperbolicPlaneTwo →ₗ[ℤ] k3Lattice :=
  (orthogonalSumInl hyperbolicPlaneThree negativeE₈PairLattice).comp
    (orthogonalSumInr hyperbolicPlane hyperbolicPlaneTwo)

/-- Canonical `ℤ`-linear projection `Λ_K3 →ₗ[ℤ] U⊕U` left-inverse to `hyperbolicPlaneTwoToK3`. -/
noncomputable def k3ToHyperbolicPlaneTwo : k3Lattice →ₗ[ℤ] hyperbolicPlaneTwo :=
  (orthogonalSumSnd hyperbolicPlane hyperbolicPlaneTwo).comp
    (orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice)

/-- Left-inverse identity: `k3ToHyperbolicPlaneTwo` cancels `hyperbolicPlaneTwoToK3`. -/
@[simp, grind =] theorem k3ToHyperbolicPlaneTwo_comp (w : hyperbolicPlaneTwo) :
    k3ToHyperbolicPlaneTwo (hyperbolicPlaneTwoToK3 w) = w :=
  (congrArg (orthogonalSumSnd hyperbolicPlane hyperbolicPlaneTwo)
    (orthogonalSumFst_inl hyperbolicPlaneThree negativeE₈PairLattice
      (orthogonalSumInr hyperbolicPlane hyperbolicPlaneTwo w))).trans
    (orthogonalSumSnd_inr hyperbolicPlane hyperbolicPlaneTwo w)

/-- Isometricity of `hyperbolicPlaneTwoToK3` with respect to `integralForm`. -/
@[simp, grind =] theorem integralForm_hyperbolicPlaneTwoToK3 (w₁ w₂ : hyperbolicPlaneTwo) :
    k3Lattice.integralForm (hyperbolicPlaneTwoToK3 w₁) (hyperbolicPlaneTwoToK3 w₂) =
      hyperbolicPlaneTwo.integralForm w₁ w₂ := by
  let i (w : hyperbolicPlaneTwo) : hyperbolicPlaneThree :=
    orthogonalSumInr hyperbolicPlane hyperbolicPlaneTwo w
  have hfst (w : hyperbolicPlaneTwo) :
      orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice (hyperbolicPlaneTwoToK3 w) =
        i w :=
    orthogonalSumFst_inl _ _ _
  have hsnd (w : hyperbolicPlaneTwo) :
      orthogonalSumSnd hyperbolicPlaneThree negativeE₈PairLattice (hyperbolicPlaneTwoToK3 w) = 0 :=
    orthogonalSumSnd_inl _ _ _
  refine (integralForm_orthogonalSum hyperbolicPlaneThree negativeE₈PairLattice
    (hyperbolicPlaneTwoToK3 w₁) (hyperbolicPlaneTwoToK3 w₂)).trans ?_
  rw [hfst, hfst, hsnd, hsnd, map_zero, add_zero]
  refine (integralForm_orthogonalSum hyperbolicPlane hyperbolicPlaneTwo
    (orthogonalSumInr hyperbolicPlane hyperbolicPlaneTwo w₁)
    (orthogonalSumInr hyperbolicPlane hyperbolicPlaneTwo w₂)).trans ?_
  rw [orthogonalSumFst_inr, orthogonalSumFst_inr, orthogonalSumSnd_inr, orthogonalSumSnd_inr,
    map_zero, zero_add]

/-- Explicit `ℤ`-linear primitive isometric embedding `(ℤ × ℤ, B_k) ↪ Λ_K3`. -/
noncomputable def isotropicPencilToK3 (k : ℤ) : (ℤ × ℤ) →ₗ[ℤ] k3Lattice :=
  hyperbolicPlaneTwoToK3.comp (isotropicPencilToHyperbolicTwo k)

/-- Definitional unfolding of `isotropicPencilToK3 k` as the composition through
`hyperbolicPlaneTwo`. -/
theorem isotropicPencilToK3_def (k : ℤ) :
    isotropicPencilToK3 k = hyperbolicPlaneTwoToK3.comp (isotropicPencilToHyperbolicTwo k) := rfl

/-- Left-inverse identity: projecting from `Λ_K3` via `k3ToHyperbolicPlaneTwo` and
`hyperbolicTwoToIsotropicPencil` cancels `isotropicPencilToK3 k`. -/
@[simp, grind =] theorem k3ToIsotropicPencil_comp (k : ℤ) (u : ℤ × ℤ) :
    hyperbolicTwoToIsotropicPencil (k3ToHyperbolicPlaneTwo (isotropicPencilToK3 k u)) = u := by
  rw [isotropicPencilToK3_def, LinearMap.comp_apply, k3ToHyperbolicPlaneTwo_comp,
    hyperbolicTwoToIsotropicPencil_comp]

/-- Injectivity of `isotropicPencilToK3 k`. -/
theorem isotropicPencilToK3_injective (k : ℤ) : Function.Injective (isotropicPencilToK3 k) :=
  Function.LeftInverse.injective
    (g := fun w ↦ hyperbolicTwoToIsotropicPencil (k3ToHyperbolicPlaneTwo w))
    (k3ToIsotropicPencil_comp k)

/-- **Primitivity in `Λ_K3`**: if `c • w ∈ range (isotropicPencilToK3 k)` (`c ≠ 0`), then
`w ∈ range (isotropicPencilToK3 k)`. -/
theorem mem_range_isotropicPencilToK3_of_zsmul {k c : ℤ} (hc : c ≠ 0) {w : k3Lattice}
    (hw : c • w ∈ LinearMap.range (isotropicPencilToK3 k)) :
    w ∈ LinearMap.range (isotropicPencilToK3 k) := by
  obtain ⟨u, hu⟩ := hw
  let v := hyperbolicTwoToIsotropicPencil (k3ToHyperbolicPlaneTwo w)
  have hgu : c • v = u := by simp only [v, ← map_zsmul, ← hu, k3ToIsotropicPencil_comp]
  refine ⟨v, smul_right_injective k3Lattice hc ?_⟩
  dsimp only
  rw [← map_zsmul, hgu, hu]

/-- **Isometricity into `Λ_K3`**: `isotropicPencilToK3 k` preserves `isotropicPencilForm k`. -/
@[simp, grind =] theorem integralForm_isotropicPencilToK3 (k : ℤ) (u v : ℤ × ℤ) :
    k3Lattice.integralForm (isotropicPencilToK3 k u) (isotropicPencilToK3 k v) =
      isotropicPencilForm k u v := by
  rw [isotropicPencilToK3_def, LinearMap.comp_apply, LinearMap.comp_apply,
    integralForm_hyperbolicPlaneTwoToK3, integralForm_isotropicPencilToHyperbolicTwo]

/-- Positive effective cone of $(\mathbb{Z}^2, B_k)$ polarized by `L = (1, 0)`. -/
def isotropicPencilEffCone (k : ℤ) : Set (ℤ × ℤ) :=
  {D : ℤ × ℤ | D ≠ 0 ∧ 0 ≤ isotropicPencilForm k D D ∧ 0 < isotropicPencilForm k D (1, 0)}

/-- Membership characterization for `isotropicPencilEffCone k`. -/
@[simp, grind =] theorem mem_isotropicPencilEffCone_iff (k : ℤ) (D : ℤ × ℤ) :
    D ∈ isotropicPencilEffCone k ↔
      D ≠ 0 ∧ 0 ≤ isotropicPencilForm k D D ∧ 0 < isotropicPencilForm k D (1, 0) := Iff.rfl

/-- Nef cone `{D ∈ ℤ² | ∀ C ∈ effCone k, 0 ≤ B_k(D, C)}` of $(\mathbb{Z}^2, B_k)$. -/
def isotropicPencilNefCone (k : ℤ) : Set (ℤ × ℤ) :=
  {D : ℤ × ℤ | ∀ C ∈ isotropicPencilEffCone k, 0 ≤ isotropicPencilForm k D C}

/-- Membership characterization for `isotropicPencilNefCone k` by nonnegativity against all
classes in `isotropicPencilEffCone k`. -/
@[grind =] theorem mem_isotropicPencilNefCone_iff_forall (k : ℤ) (D : ℤ × ℤ) :
    D ∈ isotropicPencilNefCone k ↔
      ∀ C ∈ isotropicPencilEffCone k, 0 ≤ isotropicPencilForm k D C := Iff.rfl

private lemma isotropicPencil_null_coords_nonneg {k : ℤ} (hk : 2 ≤ k) {D : ℤ × ℤ}
    (hsq : 0 ≤ isotropicPencilForm k D D) (hpol : 0 < isotropicPencilForm k D (1, 0)) :
    0 ≤ D.1 ∧ 0 ≤ (2 * k - 2) * D.1 + k * D.2 := by
  rw [isotropicPencilForm_self] at hsq
  simp only [isotropicPencilForm_apply, mul_one, mul_zero, zero_add] at hpol
  refine ⟨?_, ?_⟩
  · by_contra hx; push Not at hx
    have hb : (2 * k - 2) * D.1 + k * D.2 ≤ 0 := by nlinarith
    nlinarith
  · by_contra hb; push Not at hb
    have hx : D.1 ≤ 0 := by nlinarith
    nlinarith

/-- First null-coordinate nonnegativity on `isotropicPencilEffCone k` for `k ≥ 2`. -/
theorem isotropicPencil_fst_nonneg {k : ℤ} (hk : 2 ≤ k) {D : ℤ × ℤ}
    (hD : D ∈ isotropicPencilEffCone k) : 0 ≤ D.1 :=
  (isotropicPencil_null_coords_nonneg hk hD.2.1 hD.2.2).1

/-- Second null-coordinate nonnegativity on `isotropicPencilEffCone k` for `k ≥ 2`. -/
theorem isotropicPencil_null_coord_nonneg {k : ℤ} (hk : 2 ≤ k) {D : ℤ × ℤ}
    (hD : D ∈ isotropicPencilEffCone k) : 0 ≤ (2 * k - 2) * D.1 + k * D.2 :=
  (isotropicPencil_null_coords_nonneg hk hD.2.1 hD.2.2).2

/-- Explicit null-coordinate characterization of `isotropicPencilNefCone k` for `k ≥ 2`. -/
theorem mem_isotropicPencilNefCone_iff {k : ℤ} (hk : 2 ≤ k) (D : ℤ × ℤ) :
    D ∈ isotropicPencilNefCone k ↔ 0 ≤ D.1 ∧ 0 ≤ (2 * k - 2) * D.1 + k * D.2 := by
  constructor
  · intro hD
    have hE1 : (0, 1) ∈ isotropicPencilEffCone k :=
      ⟨by decide, by simp, by simp only [isotropicPencilForm_apply]; omega⟩
    have hE2 : (k, -(2 * k - 2)) ∈ isotropicPencilEffCone k :=
      ⟨fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
        by rw [isotropicPencilForm_self]; dsimp; ring_nf; exact le_rfl,
        by simp only [isotropicPencilForm_apply]; nlinarith⟩
    have h1 := hD (0, 1) hE1; have h2 := hD (k, -(2 * k - 2)) hE2
    simp only [isotropicPencilForm_apply] at h1 h2
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨ha, hb⟩ C hC
    obtain ⟨hc, hd⟩ := isotropicPencil_null_coords_nonneg hk hC.2.1 hC.2.2
    have hpair : isotropicPencilForm k D C =
        D.1 * ((2 * k - 2) * C.1 + k * C.2) + C.1 * ((2 * k - 2) * D.1 + k * D.2) := by
      simp only [isotropicPencilForm_apply]; ring
    rw [hpair]; positivity

/-- The residual class `L - E = (1, -1)` has self-pairing `2k - 4`. -/
@[grind =] theorem isotropicPencilForm_residual_self (k : ℤ) :
    isotropicPencilForm k (1, -1) (1, -1) = 2 * k - 4 := by
  simp only [isotropicPencilForm_apply]; ring

/-- For `k ≥ 5`, `(L - E)² ≥ 4` (in fact `≥ 6`). -/
theorem four_le_isotropicPencilForm_residual_self {k : ℤ} (hk : 5 ≤ k) :
    4 ≤ isotropicPencilForm k (1, -1) (1, -1) := by
  rw [isotropicPencilForm_residual_self]; omega

/-- Pairing of `L - E = (1, -1)` with the isotropic pencil `E = (0, 1)` equals `k`. -/
@[grind =] theorem isotropicPencilForm_residual_pencil (k : ℤ) :
    isotropicPencilForm k (1, -1) (0, 1) = k := by
  simp only [isotropicPencilForm_apply]; ring

/-- For `k ≥ 5`, `(L - E) · E ≥ 3` (in fact `≥ 5`). -/
theorem three_le_isotropicPencilForm_residual_pencil {k : ℤ} (hk : 5 ≤ k) :
    3 ≤ isotropicPencilForm k (1, -1) (0, 1) := by
  rw [isotropicPencilForm_residual_pencil]; omega

/-- For `k ≥ 2`, `L - E = (1, -1)` lies in `isotropicPencilNefCone k`. -/
theorem residual_mem_isotropicPencilNefCone {k : ℤ} (hk : 2 ≤ k) :
    ((1, -1) : ℤ × ℤ) ∈ isotropicPencilNefCone k := by
  rw [mem_isotropicPencilNefCone_iff hk]; dsimp; omega

/-- **Saint-Donat isotropic-pairing bound**: for `k ≥ 5`, every nonzero isotropic nef class `F`
satisfies `3 ≤ B_k(L - E, F)` (excluding both Mayer and hyperelliptic pairings `1, 2`). -/
theorem three_le_isotropicPencilForm_residual_of_isotropic {k : ℤ} (hk : 5 ≤ k) {F : ℤ × ℤ}
    (hF : F ∈ isotropicPencilNefCone k) (hne : F ≠ 0) (hiso : isotropicPencilForm k F F = 0) :
    3 ≤ isotropicPencilForm k (1, -1) F := by
  obtain ⟨ha, hb⟩ := (mem_isotropicPencilNefCone_iff (by omega) F).mp hF
  rw [isotropicPencilForm_self] at hiso
  have hprod : F.1 * ((2 * k - 2) * F.1 + k * F.2) = 0 := by linarith
  have hval : isotropicPencilForm k (1, -1) F =
      ((2 * k - 2) * F.1 + k * F.2) + (k - 2) * F.1 := by
    simp only [isotropicPencilForm_apply]; ring
  rcases mul_eq_zero.mp hprod with hx0 | hb0
  · have hy_pos : 1 ≤ F.2 := by
      by_contra hy
      have hyne : F.2 ≠ 0 := fun hy0 ↦ hne (Prod.ext hx0 hy0)
      have hyle : F.2 ≤ -1 := by omega
      rw [hx0] at hb; nlinarith
    rw [hval, hx0]; nlinarith
  · have hx_pos : 1 ≤ F.1 := by
      by_contra hx; have hx0 : F.1 = 0 := by omega
      rw [hx0] at hb0
      have hkf : k * F.2 = 0 := by linarith
      exact hne (Prod.ext hx0 ((mul_eq_zero.mp hkf).resolve_left (by omega)))
    rw [hval, hb0]; nlinarith

/-- **Saint-Donat non-double criterion**: `L - E = (1, -1)` is never `2 • B₀` for any `B₀`. -/
theorem residual_ne_two_smul (B₀ : ℤ × ℤ) : ((1, -1) : ℤ × ℤ) ≠ (2 : ℤ) • B₀ := fun heq ↦ by
  have hfst : (1 : ℤ) = 2 * B₀.1 := by simpa using congrArg Prod.fst heq
  omega

/-- **Pencil-sum indecomposability**: for `k ≥ 2`, `L - E = (1, -1)` admits no decomposition
`D₁ + D₂ = (1, -1)` with `D₁, D₂ ∈ isotropicPencilEffCone k`. -/
theorem not_exists_isotropicPencil_eff_sum_residual {k : ℤ} (hk : 2 ≤ k) :
    ¬ ∃ D₁ D₂ : ℤ × ℤ, D₁ + D₂ = (1, -1) ∧
      D₁ ∈ isotropicPencilEffCone k ∧ D₂ ∈ isotropicPencilEffCone k := by
  rintro ⟨D₁, D₂, hsum, h1, h2⟩
  have hno : ∀ u v : ℤ × ℤ, u ∈ isotropicPencilEffCone k → v ∈ isotropicPencilEffCone k →
      u.2 + v.2 = -1 → u.1 = 0 → v.1 = 1 → False := by
    intro u v hu hv hsnd hux hvx
    have hub := isotropicPencil_null_coord_nonneg hk hu
    have hvb := isotropicPencil_null_coord_nonneg hk hv
    have huy : 1 ≤ u.2 := by
      by_contra hy
      have hyne : u.2 ≠ 0 := fun hy0 ↦ hu.1 (Prod.ext hux hy0)
      have hyle : u.2 ≤ -1 := by omega
      rw [hux] at hub; nlinarith
    rw [hvx] at hvb; nlinarith
  have ha1 := isotropicPencil_fst_nonneg hk h1; have ha2 := isotropicPencil_fst_nonneg hk h2
  have hfst : D₁.1 + D₂.1 = 1 := congrArg Prod.fst hsum
  have hsnd : D₁.2 + D₂.2 = -1 := congrArg Prod.snd hsum
  rcases (by omega : (D₁.1 = 0 ∧ D₂.1 = 1) ∨ (D₁.1 = 1 ∧ D₂.1 = 0)) with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · exact hno D₁ D₂ h1 h2 hsnd hx1 hx2
  · exact hno D₂ D₁ h2 h1 (by omega) hx2 hx1

/-- **Acyclic `(-4)`-class arithmetic**: for every `k : ℤ`, `B_k(L - 2E, L - 2E) = -4`. -/
@[grind =] theorem isotropicPencilForm_sub_two_self (k : ℤ) :
    isotropicPencilForm k (1, -2) (1, -2) = -4 := by
  simp only [isotropicPencilForm_apply]; ring

end IsotropicPencilLattice

end AlgebraicGeometry
