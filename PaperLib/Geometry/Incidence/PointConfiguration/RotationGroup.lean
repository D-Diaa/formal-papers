module

public import PaperLib.LinearAlgebra.Projectivization.Plane
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.CoordinateRotation
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

/-!
# Real Projective Collineation Groups, Weyl Averaging, and $\mathrm{SO}(3)$ Rotation Orbits

Reusable group-theoretic and real linear-algebraic foundations for finite projective collineation
groups in `PGL(Fin 3, ℝ)` and finite rotation subgroups of `Matrix.specialOrthogonalGroup (Fin 3) ℝ`
acting on the real projective plane `ℙ ℝ (Fin 3 → ℝ)`:

1. **Canonical homomorphisms**: `sl3MulEquivPGL : SL(3, ℝ) ≃* PGL(3, ℝ)` induced by `sl3ToPGL`,
   the faithful embedding `so3ToPGL : SO(3) →* PGL(3, ℝ)` via `so3ToSL3`, fixedness under
   `Matrix.ProjGenLinGroup.inverseTranspose`, and equivariance of `dualLine` and `orthogonal`.
2. **Weyl averaging**: every finite subgroup of `SL(3, ℝ)` or `PGL(3, ℝ)` is conjugate to a finite
   subgroup of `SO(3)` (`exists_sl3_conj_le_so3`, `exists_pgl_conj_le_so3`) via three-step
   Gram–Schmidt orthonormalization of the group-averaged Euclidean form.
3. **Euler's rotation axis, $\mathrm{SO}(2)$ frame reduction, finite $\mathrm{SO}(3)$ dichotomy,
   and projective rotation orbits**: unit `1`-eigenvectors in `SO(3)`, orthonormal frame reduction
   via `TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame`, `rotationAxisPoint`, the explicit half-turn
   formula, the finite subgroup dichotomy (`3 ≤ orderOf r`, trivial, `C₂`, or `C₂ × C₂`), exact
   projective orbit cardinalities, and the latitude-conic intersection bound `≤ 2`.
4. **Witnesses**: `coordinateRotation 0 1` of order `4` and `kleinFourSO3` in `SO(3)`.

## Main declarations

* `Projectivization.sl3ToPGL`, `Projectivization.sl3MulEquivPGL`, `Projectivization.so3ToSL3`,
  `Projectivization.so3ToPGL`, `Projectivization.so3ToPGL_injective`,
  `Projectivization.inverseTranspose_so3ToPGL`, `Projectivization.so3ToPGL_smul_dualLine`
* `Projectivization.exists_sl3_conj_le_so3`, `Projectivization.exists_pgl_conj_le_so3`
* `Projectivization.so3_det_sub_one_eq_zero`, `Projectivization.exists_unit_mulVec_eq_self_so3`,
  `Projectivization.exists_so2_frame_params_of_mulVec_eq_self`,
  `Projectivization.so3_mulVec_eq_self_iff_exists_smul`, `Projectivization.rotationAxisPoint`,
  `Projectivization.so3_mulVec_eq_two_dotProduct_smul_sub`,
  `Projectivization.finite_so3_dichotomy`, `Projectivization.finite_pgl_dichotomy`
* `Projectivization.so3ToPGL_smul_eq_self_iff`,
  `Projectivization.orbit_zpowers_so3ToPGL_rotationAxisPoint`,
  `Projectivization.ncard_orbit_zpowers_so3ToPGL_of_orthogonal`,
  `Projectivization.ncard_orbit_zpowers_so3ToPGL_of_not_orthogonal`,
  `Projectivization.ncard_orbit_zpowers_so3ToPGL_orthogonal_le_two`
* `Projectivization.orderOf_coordinateRotation_zero_one`, `Projectivization.kleinFourSO3`,
  `Projectivization.kleinFourSO3MulEquiv`
-/

public section

open scoped LinearAlgebra.Projectivization Matrix MatrixGroups

namespace Projectivization

/-! ### 1. Canonical Homomorphisms `SL(3, ℝ) ≃* PGL(3, ℝ)` and `SO(3) →* PGL(3, ℝ)` -/

section Homomorphisms

private lemma exists_cube_eq_real (d : ℝ) : ∃ s : ℝ, s ^ 3 = d := by
  by_cases hd : 0 ≤ d
  · exact ⟨d ^ ((1 : ℝ) / 3), by rw [← Real.rpow_natCast, ← Real.rpow_mul hd]; norm_num⟩
  · push Not at hd
    have h3 : ((-d) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = -d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ -d)]; norm_num
    exact ⟨-((-d) ^ ((1 : ℝ) / 3)), by linear_combination -h3⟩

/-- Canonical group homomorphism `SL(3, ℝ) →* PGL(3, ℝ)` sending `g` to `mk g.toGL`. -/
def sl3ToPGL : Matrix.SpecialLinearGroup (Fin 3) ℝ →* PGL(Fin 3, ℝ) :=
  Matrix.ProjGenLinGroup.mk.comp Matrix.SpecialLinearGroup.toGL

theorem sl3ToPGL_def :
    sl3ToPGL = Matrix.ProjGenLinGroup.mk.comp Matrix.SpecialLinearGroup.toGL := by rfl

/-- Evaluation of `sl3ToPGL` as `Matrix.ProjGenLinGroup.mk g.toGL`. -/
@[grind =] theorem sl3ToPGL_apply (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
    sl3ToPGL g = Matrix.ProjGenLinGroup.mk g.toGL := by rfl

/-- Nonzero vectors in `Fin 3 → ℝ` remain nonzero under multiplication by `g ∈ SL(3, ℝ)`. -/
theorem mulVec_ne_zero_of_sl3 (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) {v : Fin 3 → ℝ}
    (hv : v ≠ 0) : g.1 *ᵥ v ≠ 0 := (smul_ne_zero_iff_ne g.toGL).mpr hv

@[simp, grind =] theorem sl3ToPGL_smul_mk (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) {v : Fin 3 → ℝ}
    (hv : v ≠ 0) : sl3ToPGL g • mk ℝ v hv = mk ℝ (g.1 *ᵥ v) (mulVec_ne_zero_of_sl3 g hv) := by
  rw [sl3ToPGL_apply, PGL.mk_smul_mk]; rfl

/-- `sl3ToPGL` is injective because `1` is the unique real cube root of `1`. -/
theorem sl3ToPGL_injective : Function.Injective sl3ToPGL := by
  refine (injective_iff_map_eq_one sl3ToPGL).mpr fun g hg ↦ ?_
  rw [sl3ToPGL_apply, ← Matrix.ProjGenLinGroup.mk_one, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hg
  obtain ⟨u, hu⟩ := hg
  have hmat : g.1 * Matrix.diagonal (fun _ : Fin 3 ↦ (u : ℝ)) = 1 := by
    simpa [Matrix.GeneralLinearGroup.coe_scalar] using congrArg Units.val hu
  let c : ℝ := ((u⁻¹ : ℝˣ) : ℝ)
  have hg_diag : g.1 = Matrix.diagonal (fun _ : Fin 3 ↦ c) := by
    calc g.1 = g.1 * (Matrix.diagonal (fun _ : Fin 3 ↦ (u : ℝ)) *
          Matrix.diagonal (fun _ : Fin 3 ↦ c)) := by rw [Matrix.diagonal_mul_diagonal]; simp [c]
      _ = (g.1 * Matrix.diagonal (fun _ : Fin 3 ↦ (u : ℝ))) *
          Matrix.diagonal (fun _ : Fin 3 ↦ c) := (Matrix.mul_assoc _ _ _).symm
      _ = Matrix.diagonal (fun _ : Fin 3 ↦ c) := by rw [hmat, Matrix.one_mul]
  have hc3 : c ^ 3 = 1 := by
    have hdet := g.2
    rwa [hg_diag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      at hdet
  have hc1 : c = 1 := by nlinarith [sq_nonneg (c + 1 / 2)]
  apply Subtype.ext; rw [hg_diag, hc1, Matrix.diagonal_one]; rfl

/-- `sl3ToPGL` is surjective because every nonzero real determinant admits a real cube root. -/
theorem sl3ToPGL_surjective : Function.Surjective sl3ToPGL := by
  intro γ; induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  let d : ℝ := g.1.det
  have hd : d ≠ 0 := by have hdet : (g.det : ℝ) = d := rfl; exact hdet ▸ g.det.ne_zero
  obtain ⟨s, hs⟩ := exists_cube_eq_real d
  have hs0 : s ≠ 0 := fun h0 ↦ hd (by rw [← hs, h0]; norm_num)
  let g₀ : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
    ⟨s⁻¹ • g.1, by rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hs, inv_mul_cancel₀ hd]⟩
  refine ⟨g₀, ?_⟩; rw [sl3ToPGL_apply, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨Units.mk0 s hs0, Units.ext ?_⟩
  change (s⁻¹ • g.1) * (Matrix.GeneralLinearGroup.scalar (Fin 3) (Units.mk0 s hs0) :
    Matrix (Fin 3) (Fin 3) ℝ) = g.1
  have hdiag : (Matrix.diagonal fun _ : Fin 3 ↦ s) = s • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [Matrix.GeneralLinearGroup.coe_scalar, Units.val_mk0, Matrix.scalar_apply, hdiag,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hs0, one_smul]

/-- `sl3ToPGL : SL(3, ℝ) →* PGL(3, ℝ)` is bijective. -/
theorem sl3ToPGL_bijective : Function.Bijective sl3ToPGL :=
  ⟨sl3ToPGL_injective, sl3ToPGL_surjective⟩

/-- Canonical group isomorphism `SL(3, ℝ) ≃* PGL(3, ℝ)`. -/
noncomputable def sl3MulEquivPGL : Matrix.SpecialLinearGroup (Fin 3) ℝ ≃* PGL(Fin 3, ℝ) :=
  MulEquiv.ofBijective sl3ToPGL sl3ToPGL_bijective

theorem sl3MulEquivPGL_def :
    sl3MulEquivPGL = MulEquiv.ofBijective sl3ToPGL sl3ToPGL_bijective := by rfl

@[simp, grind =] theorem sl3MulEquivPGL_apply (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
    sl3MulEquivPGL g = sl3ToPGL g := by rfl

@[simp, grind =] theorem sl3ToPGL_sl3MulEquivPGL_symm (γ : PGL(Fin 3, ℝ)) :
    sl3ToPGL (sl3MulEquivPGL.symm γ) = γ := sl3MulEquivPGL.apply_symm_apply γ

@[simp, grind =] theorem sl3MulEquivPGL_symm_sl3ToPGL (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
    sl3MulEquivPGL.symm (sl3ToPGL g) = g := sl3MulEquivPGL.symm_apply_apply g

/-- Canonical inclusion homomorphism `SO(3) →* SL(3, ℝ)`. -/
def so3ToSL3 : Matrix.specialOrthogonalGroup (Fin 3) ℝ →* Matrix.SpecialLinearGroup (Fin 3) ℝ where
  toFun r := ⟨r.1, r.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem so3ToSL3_def (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3ToSL3 r = ⟨r.1, r.2.2⟩ := by rfl

@[simp, grind =] theorem val_so3ToSL3 (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (so3ToSL3 r : Matrix (Fin 3) (Fin 3) ℝ) = r.1 := by rfl

/-- `so3ToSL3` is injective. -/
theorem so3ToSL3_injective : Function.Injective so3ToSL3 := fun _ _ h ↦
  Subtype.ext <| by simpa using congrArg (fun x : Matrix.SpecialLinearGroup (Fin 3) ℝ ↦
    (x : Matrix (Fin 3) (Fin 3) ℝ)) h

/-- Canonical group homomorphism `SO(3) →* PGL(3, ℝ)` (`sl3ToPGL.comp so3ToSL3`). -/
def so3ToPGL : Matrix.specialOrthogonalGroup (Fin 3) ℝ →* PGL(Fin 3, ℝ) := sl3ToPGL.comp so3ToSL3

theorem so3ToPGL_def : so3ToPGL = sl3ToPGL.comp so3ToSL3 := by rfl

@[simp, grind =] theorem sl3ToPGL_so3ToSL3 (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    sl3ToPGL (so3ToSL3 r) = so3ToPGL r := by rfl

/-- Nonzero vectors in `Fin 3 → ℝ` remain nonzero under multiplication by `r ∈ SO(3)`. -/
theorem mulVec_ne_zero_of_so3 (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {v : Fin 3 → ℝ}
    (hv : v ≠ 0) : r.1 *ᵥ v ≠ 0 := mulVec_ne_zero_of_sl3 (so3ToSL3 r) hv

@[simp, grind =] theorem so3ToPGL_smul_mk (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    so3ToPGL r • mk ℝ v hv = mk ℝ (r.1 *ᵥ v) (mulVec_ne_zero_of_so3 r hv) :=
  sl3ToPGL_smul_mk (so3ToSL3 r) hv

/-- `so3ToPGL : SO(3) →* PGL(3, ℝ)` is injective. -/
theorem so3ToPGL_injective : Function.Injective so3ToPGL :=
  sl3ToPGL_injective.comp so3ToSL3_injective

/-- Every element of `so3ToPGL` is fixed by `Matrix.ProjGenLinGroup.inverseTranspose`. -/
@[simp, grind =] theorem inverseTranspose_so3ToPGL (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.ProjGenLinGroup.inverseTranspose (so3ToPGL r) = so3ToPGL r := by
  rw [← sl3ToPGL_so3ToSL3, sl3ToPGL_apply, Matrix.ProjGenLinGroup.inverseTranspose_mk]
  congr 1; apply Units.ext; rw [Matrix.GeneralLinearGroup.coe_inverseTranspose]
  let g : GL (Fin 3) ℝ := (so3ToSL3 r).toGL
  have hg : (g : Matrix (Fin 3) (Fin 3) ℝ) = r.1 := rfl
  have horth : r.1ᵀ * r.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp r.2.1
  have hinv : ((g⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = r.1ᵀ := by
    calc ((g⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
      _ = (r.1ᵀ * g.1) * (g⁻¹ : GL (Fin 3) ℝ).1 := by rw [hg, horth, Matrix.one_mul]
      _ = r.1ᵀ * (g.1 * (g⁻¹ : GL (Fin 3) ℝ).1) := Matrix.mul_assoc _ _ _
      _ = r.1ᵀ := by simp
  change ((g⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = g.1
  rw [hinv, Matrix.transpose_transpose, hg]

/-- `so3ToPGL r` commutes with projective polarity `dualLine` on `ℙ ℝ (Fin 3 → ℝ)`. -/
@[simp, grind =] theorem so3ToPGL_smul_dualLine (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (a : ℙ ℝ (Fin 3 → ℝ)) : so3ToPGL r • dualLine a = dualLine (so3ToPGL r • a) := by
  rw [pgl_smul_dualLine', inverseTranspose_so3ToPGL]

/-- `so3ToPGL r` preserves the projective orthogonality relation `Projectivization.orthogonal`. -/
@[simp, grind =] theorem so3ToPGL_smul_orthogonal_iff (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p q : ℙ ℝ (Fin 3 → ℝ)) : (so3ToPGL r • p).orthogonal (so3ToPGL r • q) ↔ p.orthogonal q := by
  rw [← mem_dualLine_iff, ← so3ToPGL_smul_dualLine, smul_mem_projGenLinGroup_smul_subspace_iff,
    mem_dualLine_iff]

end Homomorphisms

/-! ### 2. Weyl Averaging and Conjugacy into `SO(3)` -/

section WeylAveraging

private lemma dotProduct_self_pos_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact (mul_self_pos.mpr hi).trans_le
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))

private lemma dotProduct_self_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x j)

/-- **Weyl averaging in `SL(3, ℝ)`**: for every finite subgroup `H ≤ SL(3, ℝ)`, there exists
`S : SL(3, ℝ)` such that conjugation `h ↦ S * h * S⁻¹` sends every `h ∈ H` into `SO(3)`. -/
theorem exists_sl3_conj_le_so3 (H : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℝ)) [Finite H] :
    ∃ S : Matrix.SpecialLinearGroup (Fin 3) ℝ,
      ∀ h ∈ H, (S * h * S⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ).1 ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let B : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun x y ↦ ∑ k : H, (k.1.1 *ᵥ x) ⬝ᵥ (k.1.1 *ᵥ y)
  have hB_symm : ∀ x y, B x y = B y x := fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ dotProduct_comm _ _
  have hB_add_l : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun _ _ _ ↦ by
    simp only [B, Matrix.mulVec_add, add_dotProduct, Finset.sum_add_distrib]
  have hB_smul_l : ∀ (c : ℝ) x y, B (c • x) y = c * B x y := fun _ _ _ ↦ by
    simp only [B, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
  have hB_sub_l : ∀ x₁ x₂ y, B (x₁ - x₂) y = B x₁ y - B x₂ y := fun x₁ x₂ y ↦ by
    rw [sub_eq_add_neg, hB_add_l, show -x₂ = (-1 : ℝ) • x₂ by simp, hB_smul_l]; ring
  have hB_add_r : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂ := fun x y₁ y₂ ↦ by
    rw [hB_symm, hB_add_l, hB_symm y₁, hB_symm y₂]
  have hB_smul_r : ∀ x (c : ℝ) y, B x (c • y) = c * B x y := fun x c y ↦ by
    rw [hB_symm, hB_smul_l, hB_symm]
  have hB_pos : ∀ x, x ≠ 0 → 0 < B x x := fun x hx ↦
    Finset.sum_pos' (fun _ _ ↦ dotProduct_self_nonneg _)
      ⟨(1 : H), Finset.mem_univ (1 : H), by simpa using dotProduct_self_pos_of_ne_zero hx⟩
  have hB_inv : ∀ g ∈ H, ∀ x y, B (g.1 *ᵥ x) (g.1 *ᵥ y) = B x y := fun g hg x y ↦
    (Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mulVec_mulVec]).trans <|
      Equiv.sum_comp (Equiv.mulRight (⟨g, hg⟩ : H)) (fun k : H ↦ (k.1.1 *ᵥ x) ⬝ᵥ (k.1.1 *ᵥ y))
  have hnorm_unit : ∀ {v : Fin 3 → ℝ} (hv : 0 < B v v),
      B ((Real.sqrt (B v v))⁻¹ • v) ((Real.sqrt (B v v))⁻¹ • v) = 1 := fun {v} hv ↦ by
    rw [hB_smul_l, hB_smul_r, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hv.le,
      inv_mul_cancel₀ hv.ne']
  let e : Fin 3 → (Fin 3 → ℝ) := fun i ↦ Pi.single i 1
  have hBe0 : 0 < B (e 0) (e 0) := hB_pos (e 0) fun h ↦ by have h0 := congrFun h 0; simp [e] at h0
  let d₀ : ℝ := (Real.sqrt (B (e 0) (e 0)))⁻¹; let w₀ : Fin 3 → ℝ := d₀ • e 0
  have hw₀_norm : B w₀ w₀ = 1 := hnorm_unit hBe0
  have hw₀1 : w₀ 1 = 0 := by simp [w₀, e]
  have hw₀2 : w₀ 2 = 0 := by simp [w₀, e]
  let u₁ : Fin 3 → ℝ := e 1 - B w₀ (e 1) • w₀
  have hu₁1 : u₁ 1 = 1 := by simp [u₁, e, hw₀1]
  have hu₁2 : u₁ 2 = 0 := by simp [u₁, e, hw₀2]
  have hBu₁ : 0 < B u₁ u₁ :=
    hB_pos u₁ fun h ↦ one_ne_zero (hu₁1.symm.trans (congrFun h (1 : Fin 3)))
  let d₁ : ℝ := (Real.sqrt (B u₁ u₁))⁻¹; let w₁ : Fin 3 → ℝ := d₁ • u₁
  have hw₀₁ : B w₀ w₁ = 0 := by
    rw [hB_smul_r, hB_symm w₀ u₁, hB_sub_l, hB_smul_l, hB_symm (e 1) w₀, hw₀_norm]; ring
  have hw₁_norm : B w₁ w₁ = 1 := hnorm_unit hBu₁
  have hw₁2 : w₁ 2 = 0 := by simp [w₁, hu₁2]
  let u₂ : Fin 3 → ℝ := e 2 - B w₀ (e 2) • w₀ - B w₁ (e 2) • w₁
  have hu₂2 : u₂ 2 = 1 := by simp [u₂, e, hw₀2, hw₁2]
  have hBu₂ : 0 < B u₂ u₂ :=
    hB_pos u₂ fun h ↦ one_ne_zero (hu₂2.symm.trans (congrFun h (2 : Fin 3)))
  let d₂ : ℝ := (Real.sqrt (B u₂ u₂))⁻¹; let w₂ : Fin 3 → ℝ := d₂ • u₂
  have hw₀₂ : B w₀ w₂ = 0 := by
    rw [hB_smul_r, hB_symm w₀ u₂, hB_sub_l, hB_sub_l, hB_smul_l (B w₀ (e 2)),
      hB_smul_l (B w₁ (e 2)), hB_symm (e 2) w₀, hw₀_norm, hB_symm w₁ w₀, hw₀₁]; ring
  have hw₁₂ : B w₁ w₂ = 0 := by
    rw [hB_smul_r, hB_symm w₁ u₂, hB_sub_l, hB_sub_l, hB_smul_l (B w₀ (e 2)),
      hB_smul_l (B w₁ (e 2)), hB_symm (e 2) w₁, hw₀₁, hw₁_norm]; ring
  have hw₂_norm : B w₂ w₂ = 1 := hnorm_unit hBu₂
  let P : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![w₀, w₁, w₂])ᵀ
  have hP_det : P.det = d₀ * d₁ * d₂ := by
    rw [Matrix.det_fin_three, show P 0 0 = d₀ by simp [P, w₀, e], show P 1 0 = 0 from hw₀1,
      show P 2 0 = 0 from hw₀2, show P 1 1 = d₁ by simp [P, w₁, hu₁1], show P 2 1 = 0 from hw₁2,
      show P 2 2 = d₂ by simp [P, w₂, hu₂2]]; ring
  have hP_pos : 0 < P.det := hP_det ▸ mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hBe0))
    (inv_pos.mpr (Real.sqrt_pos.mpr hBu₁))) (inv_pos.mpr (Real.sqrt_pos.mpr hBu₂))
  have hP_vec : ∀ x : Fin 3 → ℝ, P *ᵥ x = x 0 • w₀ + x 1 • w₁ + x 2 • w₂ := fun x ↦ by
    ext i; simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hBP : ∀ x y : Fin 3 → ℝ, B (P *ᵥ x) (P *ᵥ y) = x ⬝ᵥ y := fun x y ↦ by
    rw [hP_vec x, hP_vec y, hB_add_l, hB_add_l]
    simp only [hB_add_r, hB_smul_l, hB_smul_r, hw₀_norm, hw₁_norm, hw₂_norm,
      hw₀₁, hw₀₂, hw₁₂, hB_symm w₁ w₀, hB_symm w₂ w₀, hB_symm w₂ w₁,
      dotProduct, Fin.sum_univ_three]; ring
  obtain ⟨s, hs⟩ := exists_cube_eq_real P.det
  have hs0 : s ≠ 0 := fun h0 ↦ hP_pos.ne' (by rw [← hs, h0]; norm_num)
  let P_sl : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
    ⟨s⁻¹ • P, by rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hs, inv_mul_cancel₀ hP_pos.ne']⟩
  refine ⟨P_sl⁻¹, fun h hh ↦ ?_⟩; rw [inv_inv]
  let Q : Matrix.SpecialLinearGroup (Fin 3) ℝ := P_sl⁻¹ * h * P_sl
  have hQ_eq : P * Q.1 = h.1 * P := (smul_right_injective _ (inv_ne_zero hs0)) <| by
    have hmul : P_sl.1 * Q.1 = h.1 * P_sl.1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
      exact congrArg Subtype.val (by simp only [Q]; group : P_sl * Q = h * P_sl)
    simpa [P_sl, Matrix.smul_mul, Matrix.mul_smul] using hmul
  change Q.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mpr fun x y ↦ ?_, Q.2⟩
  calc (Q.1 *ᵥ x) ⬝ᵥ (Q.1 *ᵥ y) = B (P *ᵥ (Q.1 *ᵥ x)) (P *ᵥ (Q.1 *ᵥ y)) := (hBP _ _).symm
    _ = B (h.1 *ᵥ (P *ᵥ x)) (h.1 *ᵥ (P *ᵥ y)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ_eq,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ y := (hB_inv h hh _ _).trans (hBP x y)

/-- **Weyl averaging in `PGL(3, ℝ)`**: every finite subgroup `G ≤ PGL(3, ℝ)` is conjugate in
`PGL(3, ℝ)` to the `so3ToPGL`-image of an isomorphic finite subgroup `K ≤ SO(3)`. -/
theorem exists_pgl_conj_le_so3 (G : Subgroup PGL(Fin 3, ℝ)) [Finite G] :
    ∃ (γ : PGL(Fin 3, ℝ)) (K : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ)),
      Finite K ∧ Subgroup.map (MulAut.conj γ).toMonoidHom G = Subgroup.map so3ToPGL K ∧
        Nonempty (G ≃* K) := by
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℝ) := G.comap sl3ToPGL
  have _ : Finite H := Finite.of_injective (fun h : H ↦ (⟨sl3ToPGL h.1, h.2⟩ : G))
    fun _ _ h ↦ Subtype.ext (sl3ToPGL_injective (congrArg Subtype.val h))
  obtain ⟨S, hS⟩ := exists_sl3_conj_le_so3 H; let γ : PGL(Fin 3, ℝ) := sl3ToPGL S
  let G' : Subgroup PGL(Fin 3, ℝ) := Subgroup.map (MulAut.conj γ).toMonoidHom G
  let K : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := G'.comap so3ToPGL
  have hsub : G' ≤ so3ToPGL.range := by
    rintro _ ⟨x, hxG, rfl⟩; obtain ⟨h, rfl⟩ := sl3ToPGL_surjective x
    refine ⟨⟨(S * h * S⁻¹).1, hS h hxG⟩, ?_⟩
    change so3ToPGL ⟨(S * h * S⁻¹).1, hS h hxG⟩ = γ * sl3ToPGL h * γ⁻¹
    rw [← sl3ToPGL_so3ToSL3, show so3ToSL3 ⟨(S * h * S⁻¹).1, hS h hxG⟩ = S * h * S⁻¹ from
      Subtype.ext rfl, map_mul, map_mul, map_inv]
  have hmap : G' = Subgroup.map so3ToPGL K := by
    ext z; simp only [K, Subgroup.mem_map, Subgroup.mem_comap]
    exact ⟨fun hz ↦ let ⟨k, hk⟩ := hsub hz; ⟨k, hk ▸ hz, hk⟩, fun ⟨_, hk, hkz⟩ ↦ hkz ▸ hk⟩
  let e : G ≃* K := (G.equivMapOfInjective (MulAut.conj γ).toMonoidHom (MulAut.conj γ).injective
    ).trans ((MulEquiv.subgroupCongr hmap).trans
      (K.equivMapOfInjective so3ToPGL so3ToPGL_injective).symm)
  have _ : Finite K := Finite.of_equiv G e; exact ⟨γ, K, inferInstance, hmap, ⟨e⟩⟩

end WeylAveraging

/-! ### 3. Euler's Rotation Axis, `SO(2)` Frame Reduction, and Finite `SO(3)` Dichotomy -/

section EulerAndDichotomy

/-- **Euler's characteristic root at `1`**: for every `r ∈ SO(3)`, `(r - 1).det = 0`. -/
theorem so3_det_sub_one_eq_zero (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (r.1 - 1).det = 0 := by
  have horth : r.1 * r.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp r.2.1
  have hr_det : r.1.det = 1 := r.2.2
  have hdet1 : (r.1 - 1).det = (1 - r.1).det := by
    calc (r.1 - 1).det = (r.1 * (1 - r.1ᵀ)).det := by rw [Matrix.mul_sub, Matrix.mul_one, horth]
      _ = r.1.det * (1 - r.1ᵀ).det := Matrix.det_mul _ _
      _ = (1 - r.1).det := by
        rw [hr_det, one_mul, ← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one,
          Matrix.transpose_transpose]
  have hdet2 : (1 - r.1).det = -(r.1 - 1).det := by
    rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) - r.1 = -(r.1 - 1) by abel,
      Matrix.det_neg, Fintype.card_fin]; ring
  linarith

/-- **Euler's rotation axis theorem**: every `r ∈ SO(3)` admits a unit `1`-eigenvector `u`. -/
theorem exists_unit_mulVec_eq_self_so3 (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ r.1 *ᵥ u = u := by
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (so3_det_sub_one_eq_zero r)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
  have hw_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw0
  refine ⟨(Real.sqrt (w ⬝ᵥ w))⁻¹ • w, ?_, by rw [Matrix.mulVec_smul, hw]⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    inv_pow, Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']

/-- Every `u : Fin 3 → ℝ` admits a unit orthogonal vector `v` (`v ⬝ᵥ v = 1`, `u ⬝ᵥ v = 0`). -/
theorem exists_unit_orthogonal_fin_three (u : Fin 3 → ℝ) :
    ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 := by
  by_cases h01 : u 0 ≠ 0 ∨ u 1 ≠ 0
  · let v₀ : Fin 3 → ℝ := ![-u 1, u 0, 0]
    have hv₀_pos : 0 < v₀ ⬝ᵥ v₀ := by
      have hd : v₀ ⬝ᵥ v₀ = u 1 * u 1 + u 0 * u 0 := by simp [v₀, dotProduct, Fin.sum_univ_three]
      rcases h01 with h0 | h1 <;>
        [linarith [hd, mul_self_pos.mpr h0, mul_self_nonneg (u 1)];
          linarith [hd, mul_self_pos.mpr h1, mul_self_nonneg (u 0)]]
    have huv₀ : u ⬝ᵥ v₀ = 0 := by simp [v₀, dotProduct, Fin.sum_univ_three]; ring
    refine ⟨(Real.sqrt (v₀ ⬝ᵥ v₀))⁻¹ • v₀, ?_, by simp [dotProduct_smul, huv₀]⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      inv_pow, Real.sq_sqrt hv₀_pos.le, inv_mul_cancel₀ hv₀_pos.ne']
  · push Not at h01
    exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three],
      by simp [dotProduct, Fin.sum_univ_three, h01.1]⟩

private lemma ofFrame_decomp {u v : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) (x : Fin 3 → ℝ) :
    x = (u ⬝ᵥ x) • u + (v ⬝ᵥ x) • v + ((u ⨯₃ v) ⬝ᵥ x) • (u ⨯₃ v) := by
  let F := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u v
  have hF := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨hu, hv, huv⟩
  have hx : x = F *ᵥ (Fᵀ *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hF.1, Matrix.one_mulVec]
  have hFT : Fᵀ *ᵥ x = ![u ⬝ᵥ x, v ⬝ᵥ x, (u ⨯₃ v) ⬝ᵥ x] := by
    ext i; fin_cases i <;> simp [F, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  conv_lhs => rw [hx, hFT]
  ext i; simp [F, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]; ring

private lemma ofFrame_dotProduct {u v : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) (x y : Fin 3 → ℝ) :
    x ⬝ᵥ y = (u ⬝ᵥ x) * (u ⬝ᵥ y) + (v ⬝ᵥ x) * (v ⬝ᵥ y) + ((u ⨯₃ v) ⬝ᵥ x) * ((u ⨯₃ v) ⬝ᵥ y) := by
  nth_rw 1 [ofFrame_decomp hu hv huv x]; simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

private lemma so3_eq_of_forall_mulVec {r₁ r₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (h : ∀ x : Fin 3 → ℝ, r₁.1 *ᵥ x = r₂.1 *ᵥ x) : r₁ = r₂ :=
  Subtype.ext (Matrix.ext_of_mulVec_single fun i ↦ h (Pi.single i 1))

private lemma plane_comb_eq_zero {u v : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) {a b x₁ x₂ : ℝ}
    (h : (a * x₁ - b * x₂) • v + (b * x₁ + a * x₂) • (u ⨯₃ v) = 0) :
    (a ^ 2 + b ^ 2) * (x₁ ^ 2 + x₂ ^ 2) = 0 := by
  let w : Fin 3 → ℝ := u ⨯₃ v; have hvw : v ⬝ᵥ w = 0 := dot_cross_self u v
  have hww : w ⬝ᵥ w = 1 := by rw [cross_dot_cross, hu, hv, dotProduct_comm v u, huv]; ring
  have eq1 : a * x₁ - b * x₂ = 0 := by
    simpa [w, dotProduct_add, dotProduct_smul, hv, hvw] using congrArg (v ⬝ᵥ ·) h
  have eq2 : b * x₁ + a * x₂ = 0 := by
    simpa [w, dotProduct_add, dotProduct_smul, dotProduct_comm w v, hvw, hww] using
      congrArg (w ⬝ᵥ ·) h
  calc (a ^ 2 + b ^ 2) * (x₁ ^ 2 + x₂ ^ 2)
      = (a * x₁ - b * x₂) ^ 2 + (b * x₁ + a * x₂) ^ 2 := by ring
    _ = 0 := by rw [eq1, eq2]; norm_num

/-- **Orthonormal frame `SO(2)` reduction**: if `r ∈ SO(3)` fixes `u` in an orthonormal pair
`(u, v)`, then there exist `c, s : ℝ` with `c ^ 2 + s ^ 2 = 1` describing `r` in `(u, v, u ⨯₃ v)`,
with `r = 1 ↔ c = 1 ∧ s = 0`. -/
theorem exists_so2_frame_params_of_mulVec_eq_self {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {u v : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (hru : r.1 *ᵥ u = u) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ r.1 *ᵥ v = c • v + s • (u ⨯₃ v) ∧
      r.1 *ᵥ (u ⨯₃ v) = -s • v + c • (u ⨯₃ v) ∧
      (∀ x : Fin 3 → ℝ, r.1 *ᵥ x = (u ⬝ᵥ x) • u +
        (c * (v ⬝ᵥ x) - s * ((u ⨯₃ v) ⬝ᵥ x)) • v +
        (s * (v ⬝ᵥ x) + c * ((u ⨯₃ v) ⬝ᵥ x)) • (u ⨯₃ v)) ∧ (r = 1 ↔ c = 1 ∧ s = 0) := by
  have hdot := Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp r.2.1
  let w : Fin 3 → ℝ := u ⨯₃ v; let c : ℝ := v ⬝ᵥ (r.1 *ᵥ v); let s : ℝ := w ⬝ᵥ (r.1 *ᵥ v)
  have hurv : u ⬝ᵥ (r.1 *ᵥ v) = 0 := by rw [← hru, hdot, huv]
  have hrv : r.1 *ᵥ v = c • v + s • w := by
    simpa [c, s, w, hurv] using ofFrame_decomp hu hv huv (r.1 *ᵥ v)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hnorm : (r.1 *ᵥ v) ⬝ᵥ (r.1 *ᵥ v) = 1 := by rw [hdot, hv]
    rw [ofFrame_dotProduct hu hv huv (r.1 *ᵥ v) (r.1 *ᵥ v), hurv] at hnorm
    dsimp only [c, s, w]; nlinarith
  have hrw : r.1 *ᵥ w = -s • v + c • w := by
    change r.1 *ᵥ (u ⨯₃ v) = -s • v + c • w
    rw [(Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup r.2 u v).symm, hru, hrv,
      map_add, map_smul, map_smul]
    have hbac : u ⨯₃ w = -v := by
      change u ⨯₃ (u ⨯₃ v) = -v
      rw [cross_cross_eq_smul_sub_smul', huv, hu, zero_smul, one_smul, zero_sub]
    rw [hbac, smul_neg, ← neg_smul]; exact add_comm _ _
  have hrx : ∀ x : Fin 3 → ℝ, r.1 *ᵥ x = (u ⬝ᵥ x) • u +
      (c * (v ⬝ᵥ x) - s * (w ⬝ᵥ x)) • v + (s * (v ⬝ᵥ x) + c * (w ⬝ᵥ x)) • w := fun x ↦ by
    conv_lhs => rw [ofFrame_decomp hu hv huv x]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hru, hrv, hrw]; ext i; simp; ring
  refine ⟨c, s, hcs, hrv, hrw, hrx, ⟨fun hr1 ↦ ?_, fun ⟨hc1, hs0⟩ ↦ ?_⟩⟩
  · subst hr1; exact ⟨by simp [c, hv], by simp [s, w, dotProduct_comm, dot_cross_self]⟩
  · exact so3_eq_of_forall_mulVec fun x ↦ by
      rw [hrx x, hc1, hs0]; simpa [w] using (ofFrame_decomp hu hv huv x).symm

/-- For any `r ∈ SO(3)` with `r ≠ 1` fixing a unit vector `u`, `{x | r *ᵥ x = x} = ℝ ∙ u`. -/
theorem so3_mulVec_eq_self_iff_exists_smul {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hr : r ≠ 1) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hru : r.1 *ᵥ u = u) (x : Fin 3 → ℝ) :
    r.1 *ᵥ x = x ↔ ∃ t : ℝ, x = t • u := by
  refine ⟨fun hrx ↦ ?_, fun ⟨t, ht⟩ ↦ by rw [ht, Matrix.mulVec_smul, hru]⟩
  obtain ⟨v, hv, huv⟩ := exists_unit_orthogonal_fin_three u
  obtain ⟨c, s, _, -, -, hact, hr1_iff⟩ := exists_so2_frame_params_of_mulVec_eq_self hu hv huv hru
  have hcs_ne : (c - 1) ^ 2 + s ^ 2 ≠ 0 := fun h0 ↦ hr <| hr1_iff.mpr
    ⟨by nlinarith [sq_nonneg (c - 1), sq_nonneg s], by nlinarith [sq_nonneg (c - 1), sq_nonneg s]⟩
  have hprod := plane_comb_eq_zero hu hv huv (a := c - 1) (b := s) (x₁ := v ⬝ᵥ x)
    (x₂ := (u ⨯₃ v) ⬝ᵥ x) <| by
      have h1 := hrx ▸ hact x; have h2 := ofFrame_decomp hu hv huv x
      ext i; have hi1 := congrFun h1 i; have hi2 := congrFun h2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢; linarith
  have hsq0 := (mul_eq_zero.mp hprod).resolve_left hcs_ne
  have hvx : v ⬝ᵥ x = 0 := by nlinarith [sq_nonneg (v ⬝ᵥ x), sq_nonneg ((u ⨯₃ v) ⬝ᵥ x)]
  have hwx : (u ⨯₃ v) ⬝ᵥ x = 0 := by nlinarith [sq_nonneg (v ⬝ᵥ x), sq_nonneg ((u ⨯₃ v) ⬝ᵥ x)]
  exact ⟨u ⬝ᵥ x, by simpa [hvx, hwx] using ofFrame_decomp hu hv huv x⟩

private lemma unit_ne_zero {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) : u ≠ 0 :=
  fun h0 ↦ zero_ne_one ((by simp [h0] : u ⬝ᵥ u = 0).symm.trans hu)

/-- Every `r ∈ SO(3)` with `r ≠ 1` has a unique projective point of nonzero `1`-eigenvectors. -/
theorem existsUnique_rotationAxisPoint {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hr : r ≠ 1) :
    ∃! p : ℙ ℝ (Fin 3 → ℝ), ∃ x : Fin 3 → ℝ, ∃ hx : x ≠ 0, r.1 *ᵥ x = x ∧ p = mk ℝ x hx := by
  obtain ⟨u, hu, hru⟩ := exists_unit_mulVec_eq_self_so3 r
  refine ⟨mk ℝ u (unit_ne_zero hu), ⟨u, unit_ne_zero hu, hru, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, hrx, rfl⟩
  obtain ⟨t, rfl⟩ := (so3_mulVec_eq_self_iff_exists_smul hr hu hru x).mp hrx
  exact (mk_eq_mk_iff' ℝ (t • u) u hx (unit_ne_zero hu)).mpr ⟨t, rfl⟩

/-- The canonical rotation-axis point in `ℙ ℝ (Fin 3 → ℝ)` of a nontrivial rotation `r ∈ SO(3)`. -/
noncomputable def rotationAxisPoint (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hr : r ≠ 1) :
    ℙ ℝ (Fin 3 → ℝ) := (existsUnique_rotationAxisPoint hr).choose

theorem rotationAxisPoint_def (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hr : r ≠ 1) :
    rotationAxisPoint r hr = (existsUnique_rotationAxisPoint hr).choose := by rfl

/-- `rotationAxisPoint r hr` equals `mk ℝ x hx` for every nonzero `1`-eigenvector `x` of `r`. -/
theorem rotationAxisPoint_eq_mk {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hr : r ≠ 1)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) (hrx : r.1 *ᵥ x = x) : rotationAxisPoint r hr = mk ℝ x hx :=
  ((existsUnique_rotationAxisPoint hr).choose_spec.2 (mk ℝ x hx) ⟨x, hx, hrx, rfl⟩).symm

@[simp, grind =] theorem so3ToPGL_smul_rotationAxisPoint
    (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hr : r ≠ 1) :
    so3ToPGL r • rotationAxisPoint r hr = rotationAxisPoint r hr := by
  obtain ⟨u, hu, hru⟩ := exists_unit_mulVec_eq_self_so3 r
  rw [rotationAxisPoint_eq_mk hr (unit_ne_zero hu) hru, so3ToPGL_smul_mk]
  exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by rw [one_smul, hru]⟩

/-- `so3ToPGL r` fixes the equatorial line `dualLine (rotationAxisPoint r hr)`. -/
@[grind =] theorem so3ToPGL_smul_dualLine_rotationAxisPoint
    (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hr : r ≠ 1) :
    so3ToPGL r • dualLine (rotationAxisPoint r hr) = dualLine (rotationAxisPoint r hr) := by
  rw [so3ToPGL_smul_dualLine, so3ToPGL_smul_rotationAxisPoint]

/-- A rotation `r ∈ SO(3)` satisfies `r ^ 2 = 1` if and only if its matrix `r.1` is symmetric. -/
theorem so3_sq_eq_one_iff_isSymm (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    r ^ 2 = 1 ↔ r.1.IsSymm := by
  have horth1 : r.1 * r.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp r.2.1
  have horth2 : r.1ᵀ * r.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp r.2.1
  refine ⟨fun hr2 ↦ ?_, fun hsym ↦ Subtype.ext ?_⟩
  · have hmul : r.1 * r.1 = 1 := by
      simpa [pow_two, Submonoid.coe_mul] using congrArg Subtype.val hr2
    calc r.1ᵀ = r.1ᵀ * (r.1 * r.1) := by rw [hmul, Matrix.mul_one]
      _ = (r.1ᵀ * r.1) * r.1 := (Matrix.mul_assoc _ _ _).symm
      _ = r.1 := by rw [horth2, Matrix.one_mul]
  · calc (r ^ 2).1 = r.1 * r.1 := by rw [pow_two, Submonoid.coe_mul]
      _ = r.1 * r.1ᵀ := by rw [hsym.eq]
      _ = (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 := horth1

/-- **Explicit half-turn formula in `SO(3)`**: if `r ∈ SO(3)` satisfies `r ≠ 1` and `r ^ 2 = 1`,
and `u` is a unit `1`-eigenvector of `r`, then `r *ᵥ x = (2 * (u ⬝ᵥ x)) • u - x` for all `x`. -/
theorem so3_mulVec_eq_two_dotProduct_smul_sub {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hr : r ≠ 1) (hr2 : r ^ 2 = 1) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hru : r.1 *ᵥ u = u)
    (x : Fin 3 → ℝ) : r.1 *ᵥ x = (2 * (u ⬝ᵥ x)) • u - x := by
  obtain ⟨v, hv, huv⟩ := exists_unit_orthogonal_fin_three u
  obtain ⟨c, s, hcs, hrv, hrw, hact, hr1_iff⟩ :=
    exists_so2_frame_params_of_mulVec_eq_self hu hv huv hru
  have hr2v : v = (c ^ 2 - s ^ 2) • v + (2 * c * s) • (u ⨯₃ v) := by
    have hsq : (r ^ 2).1 *ᵥ v = v := by rw [hr2]; simp
    rw [pow_two, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hrv,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hrv, hrw] at hsq
    ext i; have hi := congrFun hsq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
  have hcs_diff : c ^ 2 - s ^ 2 = 1 := by
    simpa [dotProduct_add, dotProduct_smul, hv, dot_cross_self u v] using
      (congrArg (v ⬝ᵥ ·) hr2v).symm
  have hs0 : s = 0 := by nlinarith [sq_nonneg s]
  have hc_m1 : c = -1 := (sq_eq_one_iff.mp (by linarith : c ^ 2 = 1)).resolve_left fun hc1 ↦
    hr (hr1_iff.mpr ⟨hc1, hs0⟩)
  rw [hact x, hc_m1, hs0]; have hd := ofFrame_decomp hu hv huv x; ext i; have hi := congrFun hd i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith

/-- Any element `r ∈ SO(3)` admitting a nonzero `-1`-eigenvector satisfies `r ^ 2 = 1`. -/
theorem so3_sq_eq_one_of_mulVec_eq_neg {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (hx : x ≠ 0) (hrx : r.1 *ᵥ x = -x) : r ^ 2 = 1 := by
  obtain ⟨u, hu, hru⟩ := exists_unit_mulVec_eq_self_so3 r
  obtain ⟨v, hv, huv⟩ := exists_unit_orthogonal_fin_three u
  obtain ⟨c, s, _, hrv, hrw, hact, _⟩ := exists_so2_frame_params_of_mulVec_eq_self hu hv huv hru
  have hdot := Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp r.2.1
  have hux : u ⬝ᵥ x = 0 := by
    have h1 : u ⬝ᵥ x = u ⬝ᵥ (-x) := by rw [← hdot, hru, hrx]
    rw [dotProduct_neg] at h1; linarith
  have hpos : 0 < (v ⬝ᵥ x) ^ 2 + ((u ⨯₃ v) ⬝ᵥ x) ^ 2 := by
    have hx_pos := dotProduct_self_pos_of_ne_zero hx
    rw [ofFrame_dotProduct hu hv huv x x, hux] at hx_pos; nlinarith
  have hprod := plane_comb_eq_zero hu hv huv (a := c + 1) (b := s) (x₁ := v ⬝ᵥ x)
    (x₂ := (u ⨯₃ v) ⬝ᵥ x) <| by
      have h1 := hrx ▸ hact x; rw [hux, zero_smul, zero_add] at h1
      have h2 := ofFrame_decomp hu hv huv x; rw [hux, zero_smul, zero_add] at h2
      ext i; have hi1 := congrFun h1 i; have hi2 := congrFun h2 i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi1 hi2 ⊢; linarith
  have hcs0 := (mul_eq_zero.mp hprod).resolve_right hpos.ne'
  have hc_m1 : c = -1 := by nlinarith [sq_nonneg (c + 1), sq_nonneg s]
  have hs0 : s = 0 := by nlinarith [sq_nonneg (c + 1), sq_nonneg s]
  refine so3_eq_of_forall_mulVec fun z ↦ ?_
  rw [pow_two, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hact z, hc_m1, hs0]
  simp only [neg_one_mul, zero_mul, sub_zero, zero_add, neg_smul, Matrix.mulVec_add,
    Matrix.mulVec_neg, Matrix.mulVec_smul, hru, hrv, hrw, hc_m1, hs0]
  have hd := ofFrame_decomp hu hv huv z
  have h1z : ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 *ᵥ z) = z := Matrix.one_mulVec z
  rw [h1z]; ext i; have hi := congrFun hd i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private def kleinFourHomOfInv {G : Type*} [Group G] (a b : G) (ha2 : a * a = 1) (hb2 : b * b = 1)
    (hcomm : a * b = b * a) : Multiplicative (ZMod 2 × ZMod 2) →* G where
  toFun z := (if (Multiplicative.toAdd z).1 = 0 then 1 else a) *
    (if (Multiplicative.toAdd z).2 = 0 then 1 else b)
  map_one' := by simp
  map_mul' z w := by
    obtain ⟨⟨z₁, z₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective z
    obtain ⟨⟨w₁, w₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective w
    rw [← ofAdd_add]; simp only [toAdd_ofAdd, Prod.fst_add, Prod.snd_add]
    rcases zmod_two_eq_zero_or_one z₁ with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one z₂ with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one w₁ with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one w₂ with rfl | rfl <;>
      simp only [zero_add, add_zero, zmod_two_one_add_one, one_ne_zero, ↓reduceIte,
        ha2, hb2, one_mul, mul_one, mul_assoc]
    · exact hcomm
    · rw [hcomm, ← mul_assoc, hb2, one_mul]
    · rw [← mul_assoc, ha2, one_mul]
    · rw [← hcomm, ← mul_assoc, ha2, one_mul]
    · rw [hcomm, ← mul_assoc b b a, hb2, one_mul, ha2]

private lemma kleinFourHomOfInv_apply {G : Type*} [Group G] (a b : G) (ha2 : a * a = 1)
    (hb2 : b * b = 1) (hcomm : a * b = b * a) (z : Multiplicative (ZMod 2 × ZMod 2)) :
    kleinFourHomOfInv a b ha2 hb2 hcomm z =
      (if (Multiplicative.toAdd z).1 = 0 then 1 else a) *
        (if (Multiplicative.toAdd z).2 = 0 then 1 else b) := rfl

private lemma kleinFourHomOfInv_injective {G : Type*} [Group G] {a b : G} (ha2 : a * a = 1)
    (hb2 : b * b = 1) (hcomm : a * b = b * a) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab1 : a * b ≠ 1) :
    Function.Injective (kleinFourHomOfInv a b ha2 hb2 hcomm) :=
  (injective_iff_map_eq_one _).mpr fun z hz ↦ by
    obtain ⟨⟨z₁, z₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective z
    rw [kleinFourHomOfInv_apply, toAdd_ofAdd] at hz
    rcases zmod_two_eq_zero_or_one z₁ with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one z₂ with rfl | rfl
    · rfl
    · exact False.elim (hb1 (by simpa using hz))
    · exact False.elim (ha1 (by simpa using hz))
    · exact False.elim (hab1 (by simpa using hz))

private lemma mulEquiv_zmod_two_of_card_two {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 2) (hsq : ∀ g : G, g ^ 2 = 1) :
    Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  have _ : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha⟩ := exists_ne (1 : G); have ha2 : a * a = 1 := by simpa [sq] using hsq a
  let φ : Multiplicative (ZMod 2) →* G :=
    { toFun := fun x ↦ if Multiplicative.toAdd x = 0 then 1 else a, map_one' := rfl
      map_mul' := fun x y ↦ by
        obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
        obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective y
        rw [← ofAdd_add]; simp only [toAdd_ofAdd]
        rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> simp [zmod_two_one_add_one, ha2] }
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun x hx ↦ by
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
      [rfl; exact False.elim (ha (by simpa [φ] using hx))]
  exact ⟨(MulEquiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by rw [hcard]; decide⟩)).symm⟩

private lemma mulEquiv_klein_four_of_card_four {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 4) (hsq : ∀ g : G, g ^ 2 = 1) :
    Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  classical
  have hinv : ∀ z : G, z⁻¹ = z := fun z ↦ inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq z)
  have _ : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha1⟩ := exists_ne (1 : G)
  obtain ⟨b, _, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({1, a} : Finset G)) (t := Finset.univ)
    (by have := Finset.card_le_two (a := (1 : G)) (b := a); rw [Finset.card_univ, hcard]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_not
  have ha2 : a * a = 1 := by simpa [sq] using hsq a
  have hb2 : b * b = 1 := by simpa [sq] using hsq b
  have hcomm : a * b = b * a := by rw [← hinv (a * b), mul_inv_rev, hinv, hinv]
  have hab1 : a * b ≠ 1 := fun h ↦ hb_not.2 (by rw [← one_mul b, ← ha2, mul_assoc, h, mul_one])
  have hinj := kleinFourHomOfInv_injective ha2 hb2 hcomm ha1 hb_not.1 hab1
  exact ⟨(MulEquiv.ofBijective (kleinFourHomOfInv a b ha2 hb2 hcomm)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [hcard]; decide⟩)).symm⟩

/-- **Finite `SO(3)` subgroup dichotomy**: every finite subgroup `K ≤ SO(3)` either contains a
rotation of order at least `3`, is trivial, is cyclic of order `2`, or is isomorphic to the Klein
four-group `Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem finite_so3_dichotomy (K : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    [Finite K] :
    (∃ r ∈ K, 3 ≤ orderOf r) ∨ Subsingleton K ∨ Nonempty (K ≃* Multiplicative (ZMod 2)) ∨
      Nonempty (K ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  by_cases h3 : ∃ r ∈ K, 3 ≤ orderOf r
  · exact Or.inl h3
  · right; push Not at h3
    have hord_le : ∀ k : K, orderOf k ≤ 2 := fun k ↦
      Nat.lt_succ_iff.mp (Subgroup.orderOf_coe k ▸ h3 k.1 k.2)
    have hsq : ∀ k : K, k ^ 2 = 1 := fun k ↦ by
      have hpos : 0 < orderOf k := orderOf_pos_iff.mpr (isOfFinOrder_of_finite k)
      have hle := hord_le k; interval_cases hok : orderOf k
      · rw [orderOf_eq_one_iff.mp hok, one_pow]
      · rw [← hok, pow_orderOf_eq_one]
    have hinv : ∀ z : K, z⁻¹ = z := fun z ↦ inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq z)
    have hcomm : ∀ a b : K, a * b = b * a := fun a b ↦ by
      rw [← hinv (a * b), mul_inv_rev, hinv, hinv]
    let S := {k : K // k ≠ 1}
    choose u hu_unit hu_fix using fun x : S ↦ exists_unit_mulVec_eq_self_so3 x.1.1
    have horth : ∀ x y : S, x ≠ y → u x ⬝ᵥ u y = 0 := fun x y hxy ↦ by
      have hx1 : x.1.1 ≠ 1 := fun h ↦ x.2 (Subtype.ext h)
      have hy1 : y.1.1 ≠ 1 := fun h ↦ y.2 (Subtype.ext h)
      have hx2 : x.1.1 ^ 2 = 1 := congrArg Subtype.val (hsq x.1)
      have hy2 : y.1.1 ^ 2 = 1 := congrArg Subtype.val (hsq y.1)
      have hxy_mat : x.1.1.1 * y.1.1.1 = y.1.1.1 * x.1.1.1 :=
        congrArg (fun z : K ↦ z.1.1) (hcomm x.1 y.1)
      have hy_eig : y.1.1.1 *ᵥ (x.1.1.1 *ᵥ u y) = x.1.1.1 *ᵥ u y := by
        rw [Matrix.mulVec_mulVec, ← hxy_mat, ← Matrix.mulVec_mulVec, hu_fix y]
      obtain ⟨t, ht⟩ := (so3_mulVec_eq_self_iff_exists_smul hy1 (hu_unit y) (hu_fix y) _).mp hy_eig
      have ht2 : t ^ 2 = 1 := by
        have h1 : (x.1.1.1 *ᵥ u y) ⬝ᵥ (x.1.1.1 *ᵥ u y) = 1 := by
          rw [Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp x.1.1.2.1, hu_unit y]
        rw [ht, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu_unit y] at h1
        nlinarith
      rcases sq_eq_one_iff.mp ht2 with rfl | rfl
      · rw [one_smul] at ht
        obtain ⟨s, hs⟩ := (so3_mulVec_eq_self_iff_exists_smul hx1 (hu_unit x) (hu_fix x) _).mp ht
        have hs2 : s ^ 2 = 1 := by
          have h1 := hu_unit y
          rw [hs, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu_unit x] at h1
          nlinarith
        have heq_so3 : x.1.1 = y.1.1 := so3_eq_of_forall_mulVec fun z ↦ by
          rw [so3_mulVec_eq_two_dotProduct_smul_sub hx1 hx2 (hu_unit x) (hu_fix x) z,
            so3_mulVec_eq_two_dotProduct_smul_sub hy1 hy2 (hu_unit y) (hu_fix y) z, hs,
            smul_dotProduct, smul_smul, smul_eq_mul,
            show (2 * (s * (u x ⬝ᵥ z))) * s = 2 * s ^ 2 * (u x ⬝ᵥ z) by ring, hs2, mul_one]
        exact False.elim (hxy (Subtype.ext (Subtype.ext heq_so3)))
      · rw [neg_one_smul] at ht
        have hrefl :=
          ht ▸ so3_mulVec_eq_two_dotProduct_smul_sub hx1 hx2 (hu_unit x) (hu_fix x) (u y)
        have hsmul0 : (2 * (u x ⬝ᵥ u y)) • u x = 0 := by
          ext i; have hi := congrFun hrefl i
          simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply] at hi ⊢; linarith
        exact (smul_eq_zero.mp hsmul0).elim (fun h20 ↦ by linarith)
          (fun hu0 ↦ False.elim (unit_ne_zero (hu_unit x) hu0))
    have hli : LinearIndependent ℝ u := Fintype.linearIndependent_iff.mpr fun c hc x ↦ by
      have hsum_dot : ∀ s : Finset S, (∑ y ∈ s, c y • u y) ⬝ᵥ u x = ∑ y ∈ s, (c y • u y) ⬝ᵥ u x :=
        fun s ↦ Finset.induction_on s (by simp) fun _ _ hni ih ↦ by
          rw [Finset.sum_insert hni, Finset.sum_insert hni, add_dotProduct, ih]
      have hd : (∑ y : S, c y • u y) ⬝ᵥ u x = 0 := by rw [hc, zero_dotProduct]
      rw [hsum_dot Finset.univ, Finset.sum_eq_single x
        (fun y _ hyx ↦ by simp [smul_dotProduct, horth y x hyx])
        (fun hx_abs ↦ False.elim (hx_abs (Finset.mem_univ x)))] at hd
      simpa [smul_dotProduct, hu_unit x] using hd
    have hcard_S : Fintype.card S ≤ 3 := by
      simpa [Module.finrank_fin_fun] using hli.fintype_card_le_finrank
    have hpos_K : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨1⟩
    have hcard_K : Fintype.card K ≤ 4 := by
      have hcompl := Fintype.card_subtype_compl (fun k : K ↦ k = 1)
      have h1 : Fintype.card {k : K // k = 1} = 1 := Fintype.card_unique
      change Fintype.card S = Fintype.card K - Fintype.card {k : K // k = 1} at hcompl; omega
    interval_cases hk : Fintype.card K
    · exact Or.inl (Fintype.card_le_one_iff_subsingleton.mp hk.le)
    · exact Or.inr (Or.inl (mulEquiv_zmod_two_of_card_two hk hsq))
    · have _ : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, ha⟩ := exists_ne (1 : K)
      have hdvd : orderOf a ∣ Fintype.card K := orderOf_dvd_card; rw [hk] at hdvd
      have hpos : 0 < orderOf a := orderOf_pos_iff.mpr (isOfFinOrder_of_finite a)
      have hne1 : orderOf a ≠ 1 := fun h1 ↦ ha (orderOf_eq_one_iff.mp h1)
      have hle2 := hord_le a
      interval_cases hok : orderOf a <;> [contradiction; norm_num at hdvd]
    · exact Or.inr (Or.inr (mulEquiv_klein_four_of_card_four hk hsq))

/-- **Finite `PGL(3, ℝ)` subgroup dichotomy**: every finite subgroup `G ≤ PGL(3, ℝ)` either
contains an element of order at least `3`, is trivial, is cyclic of order `2`, or is isomorphic to
`Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem finite_pgl_dichotomy (G : Subgroup PGL(Fin 3, ℝ)) [Finite G] :
    (∃ g ∈ G, 3 ≤ orderOf g) ∨ Subsingleton G ∨ Nonempty (G ≃* Multiplicative (ZMod 2)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  obtain ⟨_, K, _, _, ⟨e⟩⟩ := exists_pgl_conj_le_so3 G
  rcases finite_so3_dichotomy K with ⟨r, hrK, hr3⟩ | _ | h2_ne | h4_ne
  · left; let g : G := e.symm ⟨r, hrK⟩; refine ⟨g.1, g.2, ?_⟩
    have h1 : orderOf g.1 = orderOf g := Subgroup.orderOf_coe g
    have h2 : orderOf (e g) = orderOf g := orderOf_injective e.toMonoidHom e.injective g
    have h3 : orderOf r = orderOf (⟨r, hrK⟩ : K) := Subgroup.orderOf_coe ⟨r, hrK⟩
    rw [e.apply_symm_apply ⟨r, hrK⟩] at h2; omega
  · exact Or.inr (Or.inl e.toEquiv.subsingleton)
  · obtain ⟨e2⟩ := h2_ne; exact Or.inr (Or.inr (Or.inl ⟨e.trans e2⟩))
  · obtain ⟨e4⟩ := h4_ne; exact Or.inr (Or.inr (Or.inr ⟨e.trans e4⟩))

end EulerAndDichotomy

/-! ### 4. Projective Rotation Orbits and Latitude Conic Intersection Bound -/

section RotationOrbits

@[simp] theorem orderOf_so3ToPGL (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    orderOf (so3ToPGL r) = orderOf r := orderOf_injective so3ToPGL so3ToPGL_injective r

/-- Cardinality of `Subgroup.zpowers (so3ToPGL r)` equals `orderOf r`. -/
theorem natCard_zpowers_so3ToPGL (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Nat.card (Subgroup.zpowers (so3ToPGL r)) = orderOf r := by
  rw [Nat.card_zpowers, orderOf_so3ToPGL]

/-- Any `r ∈ SO(3)` of order at least `3` is distinct from `1`. -/
theorem ne_one_of_three_le_orderOf_so3 {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hm : 3 ≤ orderOf r) : r ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hm; omega

private lemma sq_ne_one_of_three_le_orderOf {G : Type*} [Group G] {g : G} (hm : 3 ≤ orderOf g) :
    g ^ 2 ≠ 1 := fun h2 ↦ by
  have := Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr h2); omega

private lemma so3_zpow_mulVec_eq_self {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {u : Fin 3 → ℝ} (hru : r.1 *ᵥ u = u) (j : ℤ) : (r ^ j).1 *ᵥ u = u := by
  let fixSub : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
    { carrier := {g | g.1 *ᵥ u = u}, one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b).1 *ᵥ u = u; rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hb, ha]
      inv_mem' := fun {g} hg ↦ by
        simpa [Matrix.mulVec_mulVec, ← Submonoid.coe_mul] using (congrArg ((g⁻¹).1 *ᵥ ·) hg).symm }
  exact fixSub.zpow_mem hru j

private lemma so3ToPGL_mk_eq_self_iff_eig {g : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    so3ToPGL g • mk ℝ x hx = mk ℝ x hx ↔ g.1 *ᵥ x = x ∨ g.1 *ᵥ x = -x := by
  rw [so3ToPGL_smul_mk, mk_eq_mk_iff']
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦
    h.elim (fun h1 ↦ ⟨1, by rw [one_smul, h1]⟩) (fun hm1 ↦ ⟨-1, by rw [neg_one_smul, hm1]⟩)⟩
  have ht2 : t ^ 2 = 1 := by
    have h1 := (Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp g.2.1) x x
    rw [← ht, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    nlinarith [dotProduct_self_pos_of_ne_zero hx]
  exact (sq_eq_one_iff.mp ht2).imp (fun h1 ↦ by simpa [h1] using ht.symm)
    (fun hm1 ↦ by simpa [hm1] using ht.symm)

/-- When `3 ≤ orderOf r`, `rotationAxisPoint r hr` is the unique fixed point of `so3ToPGL r`. -/
@[simp] theorem so3ToPGL_smul_eq_self_iff {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hm : 3 ≤ orderOf r) (p : ℙ ℝ (Fin 3 → ℝ))
    (hr : r ≠ 1 := ne_one_of_three_le_orderOf_so3 hm) :
    so3ToPGL r • p = p ↔ p = rotationAxisPoint r hr := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ so3ToPGL_smul_rotationAxisPoint r hr⟩
  induction p using ind with | h x hx =>
  exact ((so3ToPGL_mk_eq_self_iff_eig hx).mp hp).elim
    (fun h1 ↦ (rotationAxisPoint_eq_mk hr hx h1).symm)
    (fun hm1 ↦ False.elim
      (sq_ne_one_of_three_le_orderOf hm (so3_sq_eq_one_of_mulVec_eq_neg hx hm1)))

/-- When `3 ≤ orderOf r`, `dualLine a` is fixed by `so3ToPGL r` iff `a = rotationAxisPoint r hr`. -/
theorem so3ToPGL_smul_dualLine_eq_self_iff {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hm : 3 ≤ orderOf r) (a : ℙ ℝ (Fin 3 → ℝ))
    (hr : r ≠ 1 := ne_one_of_three_le_orderOf_so3 hm) :
    so3ToPGL r • dualLine a = dualLine a ↔ a = rotationAxisPoint r hr := by
  rw [so3ToPGL_smul_dualLine, dualLine_injective.eq_iff, so3ToPGL_smul_eq_self_iff hm a hr]

/-- The `zpowers (so3ToPGL r)`-orbit of `rotationAxisPoint r hr` is `{rotationAxisPoint r hr}`. -/
@[simp] theorem orbit_zpowers_so3ToPGL_rotationAxisPoint
    (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hr : r ≠ 1) :
    MulAction.orbit (Subgroup.zpowers (so3ToPGL r)) (rotationAxisPoint r hr) =
      {rotationAxisPoint r hr} := by
  have hmem : so3ToPGL r ∈ MulAction.stabilizer PGL(Fin 3, ℝ) (rotationAxisPoint r hr) :=
    so3ToPGL_smul_rotationAxisPoint r hr
  ext q; simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff, Subtype.exists]
  refine ⟨fun ⟨_, hg, hgq⟩ ↦ ?_, fun hq ↦ ⟨1, Subgroup.one_mem _, by simp [hq]⟩⟩
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  exact hgq.symm.trans (Subgroup.zpow_mem (MulAction.stabilizer _ _) hmem j)

/-- The `zpowers (so3ToPGL r)`-orbit of `rotationAxisPoint r hr` has cardinality `1`. -/
theorem ncard_orbit_zpowers_so3ToPGL_rotationAxisPoint
    (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hr : r ≠ 1) :
    Set.ncard (MulAction.orbit (Subgroup.zpowers (so3ToPGL r)) (rotationAxisPoint r hr)) = 1 := by
  rw [orbit_zpowers_so3ToPGL_rotationAxisPoint, Set.ncard_singleton]

private lemma orbit_zpowers_ncard_of_stabilizer_iff {α G : Type*} [Group G] [MulAction G α]
    {g : G} {p : α} {s : ℕ} (hs : 0 < s) (hstab : ∀ j : ℤ, (g ^ j) • p = p ↔ (s : ℤ) ∣ j) :
    (MulAction.orbit (Subgroup.zpowers g) p).Finite ∧
      Set.ncard (MulAction.orbit (Subgroup.zpowers g) p) = s := by
  let f : Fin s → α := fun i ↦ (g ^ (i : ℕ)) • p
  have hrange : Set.range f = MulAction.orbit (Subgroup.zpowers g) p := by
    ext q; simp only [Set.mem_range, MulAction.mem_orbit_iff, Subtype.exists]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨g ^ (i : ℕ), (Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers g) i,
      hi⟩, fun ⟨_, hx, hxq⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hsZ : (0 : ℤ) < (s : ℤ) := Nat.cast_pos.mpr hs
    let r₀ : ℕ := (j % (s : ℤ)).toNat
    have hr_cast : (r₀ : ℤ) = j % (s : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j hsZ.ne')
    have hr_lt : r₀ < s := by exact_mod_cast hr_cast.trans_lt (Int.emod_lt_of_pos j hsZ)
    have hdvd : (s : ℤ) ∣ j - (r₀ : ℤ) :=
      ⟨j / (s : ℤ), by rw [hr_cast]; linarith [Int.emod_add_mul_ediv j (s : ℤ)]⟩
    refine ⟨⟨r₀, hr_lt⟩, ?_⟩; rw [← hxq]; change (g ^ (r₀ : ℕ)) • p = (g ^ j) • p
    conv_rhs => rw [show j = (r₀ : ℤ) + (j - (r₀ : ℤ)) by ring, zpow_add, mul_smul,
      (hstab _).mpr hdvd, zpow_natCast]
  have hinj : Function.Injective f := fun i₁ i₂ h ↦ by
    have h2 : (g ^ (-(i₂ : ℤ))) • ((g ^ (i₁ : ℕ)) • p) =
        (g ^ (-(i₂ : ℤ))) • ((g ^ (i₂ : ℕ)) • p) := congrArg _ h
    rw [← mul_smul, ← mul_smul, ← zpow_natCast g i₁, ← zpow_natCast g i₂,
      ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, one_smul] at h2
    obtain ⟨k, hk⟩ := (hstab _).mp h2
    have hk0 : k = 0 := by
      nlinarith [Nat.cast_lt (α := ℤ).mpr i₁.2, Nat.cast_lt (α := ℤ).mpr i₂.2,
        Nat.cast_nonneg (α := ℤ) i₁, Nat.cast_nonneg (α := ℤ) i₂, Nat.cast_pos (α := ℤ).mpr hs]
    rw [hk0, mul_zero] at hk; exact Fin.ext (by omega)
  rw [← hrange]; exact ⟨Set.finite_range f, by rw [Set.ncard_range_of_injective hinj, Nat.card_fin]⟩

/-- **Equator stabilizer**: for `p.orthogonal (rotationAxisPoint r hr)`,
`(so3ToPGL r ^ j) • p = p ↔ (orderOf r : ℤ) ∣ 2 * j`. -/
theorem so3ToPGL_zpow_smul_eq_self_iff_of_orthogonal
    {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {hr : r ≠ 1} {p : ℙ ℝ (Fin 3 → ℝ)}
    (hp : p.orthogonal (rotationAxisPoint r hr)) (j : ℤ) :
    (so3ToPGL r ^ j) • p = p ↔ (orderOf r : ℤ) ∣ 2 * j := by
  obtain ⟨u, hu, hru⟩ := exists_unit_mulVec_eq_self_so3 r
  induction p using ind with | h x hx =>
  have hux : u ⬝ᵥ x = 0 := by
    rwa [rotationAxisPoint_eq_mk hr (unit_ne_zero hu) hru, orthogonal_mk hx (unit_ne_zero hu),
      dotProduct_comm] at hp
  rw [← map_zpow, so3ToPGL_mk_eq_self_iff_eig hx]
  have hgu : (r ^ j).1 *ᵥ u = u := so3_zpow_mulVec_eq_self hru j
  have hiff_sq : ((r ^ j).1 *ᵥ x = x ∨ (r ^ j).1 *ᵥ x = -x) ↔ (r ^ j) ^ 2 = 1 := by
    refine ⟨fun h ↦ h.elim (fun hpos ↦ ?_) (so3_sq_eq_one_of_mulVec_eq_neg hx), fun hsq ↦ ?_⟩
    · by_cases hgj : r ^ j = 1
      · rw [hgj, one_pow]
      · obtain ⟨t, ht⟩ := (so3_mulVec_eq_self_iff_exists_smul hgj hu hgu x).mp hpos
        have ht0 : t = 0 := by simpa [ht, dotProduct_smul, hu] using hux
        exact False.elim (hx (by rw [ht, ht0, zero_smul]))
    · by_cases hgj : r ^ j = 1
      · exact Or.inl (by rw [hgj]; simp)
      · exact Or.inr (by rw [so3_mulVec_eq_two_dotProduct_smul_sub hgj hsq hu hgu x, hux,
          mul_zero, zero_smul, zero_sub])
  rw [hiff_sq, sq, ← zpow_add, show j + j = 2 * j by ring, orderOf_dvd_iff_zpow_eq_one]

/-- **Equator orbit size**: when `3 ≤ orderOf r`, every `p` orthogonal to `rotationAxisPoint r hr`
has finite orbit of size `orderOf r` if `Odd (orderOf r)` and `orderOf r / 2` otherwise. -/
theorem ncard_orbit_zpowers_so3ToPGL_of_orthogonal
    {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {hr : r ≠ 1} (hm : 3 ≤ orderOf r)
    {p : ℙ ℝ (Fin 3 → ℝ)} (hp : p.orthogonal (rotationAxisPoint r hr)) :
    (MulAction.orbit (Subgroup.zpowers (so3ToPGL r)) p).Finite ∧
      Set.ncard (MulAction.orbit (Subgroup.zpowers (so3ToPGL r)) p) =
        if Odd (orderOf r) then orderOf r else orderOf r / 2 := by
  have hs_pos : 0 < (if Odd (orderOf r) then orderOf r else orderOf r / 2) := by
    split_ifs with hodd <;> [omega; (obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd; omega)]
  refine orbit_zpowers_ncard_of_stabilizer_iff hs_pos fun j ↦ ?_
  rw [so3ToPGL_zpow_smul_eq_self_iff_of_orthogonal hp j]; split_ifs with hodd
  · have hcop : IsCoprime (orderOf r : ℤ) 2 :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr hodd)
    exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h 2⟩
  · have h2 : orderOf r = 2 * (orderOf r / 2) :=
      (Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd))).symm
    conv_lhs => rw [h2, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)

/-- **Off-equator stabilizer**: `(so3ToPGL r ^ j) • p = p ↔ (orderOf r : ℤ) ∣ j`. -/
theorem so3ToPGL_zpow_smul_eq_self_iff_of_not_orthogonal
    {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {hr : r ≠ 1} {p : ℙ ℝ (Fin 3 → ℝ)}
    (hpO : p ≠ rotationAxisPoint r hr) (hp_orth : ¬ p.orthogonal (rotationAxisPoint r hr))
    (j : ℤ) : (so3ToPGL r ^ j) • p = p ↔ (orderOf r : ℤ) ∣ j := by
  obtain ⟨u, hu, hru⟩ := exists_unit_mulVec_eq_self_so3 r
  induction p using ind with | h x hx =>
  have hux : u ⬝ᵥ x ≠ 0 := by
    rwa [rotationAxisPoint_eq_mk hr (unit_ne_zero hu) hru, orthogonal_mk hx (unit_ne_zero hu),
      dotProduct_comm] at hp_orth
  rw [← map_zpow, so3ToPGL_mk_eq_self_iff_eig hx, orderOf_dvd_iff_zpow_eq_one]
  have hgu : (r ^ j).1 *ᵥ u = u := so3_zpow_mulVec_eq_self hru j
  refine ⟨fun h ↦ h.elim (fun hpos ↦ ?_) (fun hneg ↦ ?_), fun hj1 ↦ Or.inl (by rw [hj1]; simp)⟩
  · by_contra hgj
    obtain ⟨t, ht⟩ := (so3_mulVec_eq_self_iff_exists_smul hgj hu hgu x).mp hpos
    exact hpO ((mk_eq_mk_iff' ℝ x u hx (unit_ne_zero hu)).mpr ⟨t, ht.symm⟩ |>.trans
      (rotationAxisPoint_eq_mk hr (unit_ne_zero hu) hru).symm)
  · exfalso
    have h1 : u ⬝ᵥ x = u ⬝ᵥ (-x) := by
      rw [← Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp (r ^ j).2.1, hgu, hneg]
    rw [dotProduct_neg] at h1; exact hux (by linarith)

/-- **Off-equator orbit size**: when `3 ≤ orderOf r`, every `p ≠ rotationAxisPoint r hr` with
`¬ p.orthogonal (rotationAxisPoint r hr)` has finite orbit of cardinality `orderOf r`. -/
theorem ncard_orbit_zpowers_so3ToPGL_of_not_orthogonal
    {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {hr : r ≠ 1} (hm : 3 ≤ orderOf r)
    {p : ℙ ℝ (Fin 3 → ℝ)} (hpO : p ≠ rotationAxisPoint r hr)
    (hp_orth : ¬ p.orthogonal (rotationAxisPoint r hr)) :
    (MulAction.orbit (Subgroup.zpowers (so3ToPGL r)) p).Finite ∧
      Set.ncard (MulAction.orbit (Subgroup.zpowers (so3ToPGL r)) p) = orderOf r :=
  orbit_zpowers_ncard_of_stabilizer_iff (by omega)
    (so3ToPGL_zpow_smul_eq_self_iff_of_not_orthogonal hpO hp_orth)

/-- Every `p : ℙ ℝ (Fin 3 → ℝ)` has finite `zpowers (so3ToPGL r)`-orbit when `3 ≤ orderOf r`. -/
theorem finite_orbit_zpowers_so3ToPGL_of_three_le_orderOf
    {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hm : 3 ≤ orderOf r) (p : ℙ ℝ (Fin 3 → ℝ)) :
    (MulAction.orbit (Subgroup.zpowers (so3ToPGL r)) p).Finite := by
  have hr := ne_one_of_three_le_orderOf_so3 hm
  by_cases hpO : p = rotationAxisPoint r hr
  · subst hpO; rw [orbit_zpowers_so3ToPGL_rotationAxisPoint]; exact Set.finite_singleton _
  · by_cases hp_orth : p.orthogonal (rotationAxisPoint r hr)
    · exact (ncard_orbit_zpowers_so3ToPGL_of_orthogonal hm hp_orth).1
    · exact (ncard_orbit_zpowers_so3ToPGL_of_not_orthogonal hm hpO hp_orth).1

/-- **Latitude conic intersection bound**: when `3 ≤ orderOf r`, for any `p` satisfying
`¬ p.orthogonal (rotationAxisPoint r hr)` and any `g ≠ rotationAxisPoint r hr`, the set
`{q ∈ MulAction.orbit C p | q.orthogonal g}` is finite of cardinality at most `2` (in particular,
whenever `p ≠ O`, `¬ p.orthogonal O`, `g ≠ O`, and `¬ O.orthogonal g`). -/
theorem ncard_orbit_zpowers_so3ToPGL_orthogonal_le_two
    {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {hr : r ≠ 1} (hm : 3 ≤ orderOf r)
    {p g : ℙ ℝ (Fin 3 → ℝ)} (hp_orth : ¬ p.orthogonal (rotationAxisPoint r hr))
    (hgO : g ≠ rotationAxisPoint r hr) :
    {q ∈ MulAction.orbit (Subgroup.zpowers (so3ToPGL r)) p | q.orthogonal g}.Finite ∧
      Set.ncard {q ∈ MulAction.orbit (Subgroup.zpowers (so3ToPGL r)) p | q.orthogonal g} ≤ 2 := by
  classical
  let C := Subgroup.zpowers (so3ToPGL r)
  let S : Set (ℙ ℝ (Fin 3 → ℝ)) := {q ∈ MulAction.orbit C p | q.orthogonal g}
  refine ⟨(finite_orbit_zpowers_so3ToPGL_of_three_le_orderOf hm p).subset fun _ hq ↦ hq.1, ?_⟩
  obtain ⟨u, hu, hru⟩ := exists_unit_mulVec_eq_self_so3 r
  obtain ⟨v, hv, huv⟩ := exists_unit_orthogonal_fin_three u; let w : Fin 3 → ℝ := u ⨯₃ v
  have hO : rotationAxisPoint r hr = mk ℝ u (unit_ne_zero hu) :=
    rotationAxisPoint_eq_mk hr (unit_ne_zero hu) hru
  have hup_ne : u ⬝ᵥ p.rep ≠ 0 := fun h0 ↦ hp_orth <| by
    rw [← p.mk_rep, hO, orthogonal_mk p.rep_ne_zero (unit_ne_zero hu), dotProduct_comm]; exact h0
  let x : Fin 3 → ℝ := (u ⬝ᵥ p.rep)⁻¹ • p.rep
  have hx_ne : x ≠ 0 := smul_ne_zero (inv_ne_zero hup_ne) p.rep_ne_zero
  have hp_mk : p = mk ℝ x hx_ne := p.mk_rep.symm.trans
    ((mk_eq_mk_iff' ℝ p.rep x p.rep_ne_zero hx_ne).mpr ⟨u ⬝ᵥ p.rep, smul_inv_smul₀ hup_ne p.rep⟩)
  have hux : u ⬝ᵥ x = 1 := by simp [x, dotProduct_smul, inv_mul_cancel₀ hup_ne]
  let R : ℝ := (v ⬝ᵥ x) ^ 2 + (w ⬝ᵥ x) ^ 2; let a : Fin 3 → ℝ := g.rep
  let a₀ : ℝ := u ⬝ᵥ a; let a₁ : ℝ := v ⬝ᵥ a; let a₂ : ℝ := w ⬝ᵥ a
  have ha_pos : 0 < a₁ ^ 2 + a₂ ^ 2 := by
    by_contra hle; push Not at hle
    have ha1 : a₁ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
    have ha2 : a₂ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
    have ha_eq : a = a₀ • u := by simpa [a₀, a₁, a₂, w, ha1, ha2] using ofFrame_decomp hu hv huv a
    exact hgO <| g.mk_rep.symm.trans
      (((mk_eq_mk_iff' ℝ a u g.rep_ne_zero (unit_ne_zero hu)).mpr ⟨a₀, ha_eq.symm⟩).trans hO.symm)
  let y : ℙ ℝ (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun q ↦ (u ⬝ᵥ q.rep)⁻¹ • q.rep
  have hy_props : ∀ q ∈ S, u ⬝ᵥ q.rep ≠ 0 ∧ u ⬝ᵥ y q = 1 ∧
      (v ⬝ᵥ y q) ^ 2 + (w ⬝ᵥ y q) ^ 2 = R ∧ a₁ * (v ⬝ᵥ y q) + a₂ * (w ⬝ᵥ y q) = -a₀ := by
    intro q ⟨hq_orb, hqg⟩; obtain ⟨⟨_, hγ⟩, rfl⟩ := hq_orb
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
    let z : Fin 3 → ℝ := (r ^ j).1 *ᵥ x
    have hz_ne : z ≠ 0 := mulVec_ne_zero_of_so3 (r ^ j) hx_ne
    have hq_mk : (⟨so3ToPGL r ^ j, hγ⟩ : C) • p = mk ℝ z hz_ne := by
      change (so3ToPGL r ^ j) • p = mk ℝ z hz_ne; rw [hp_mk, ← map_zpow, so3ToPGL_smul_mk]
    set q := (⟨so3ToPGL r ^ j, hγ⟩ : C) • p
    have huz : u ⬝ᵥ z = 1 := by
      rw [← so3_zpow_mulVec_eq_self hru j,
        Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp (r ^ j).2.1, hux]
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ q.rep z q.rep_ne_zero hz_ne).mp (q.mk_rep.trans hq_mk)
    have huq : u ⬝ᵥ q.rep ≠ 0 := fun h0 ↦ by
      have hc0 : c = 0 := by
        simpa [dotProduct_smul, smul_eq_mul, huz, h0] using congrArg (u ⬝ᵥ ·) hc
      exact q.rep_ne_zero (by rw [← hc, hc0, zero_smul])
    have huy : u ⬝ᵥ y q = 1 := by simp [y, dotProduct_smul, inv_mul_cancel₀ huq]
    have hyz : y q = z := by
      have hc_eq : c = u ⬝ᵥ q.rep := by
        simpa [dotProduct_smul, smul_eq_mul, huz] using congrArg (u ⬝ᵥ ·) hc
      change (u ⬝ᵥ q.rep)⁻¹ • q.rep = z; rw [← hc_eq, ← hc, inv_smul_smul₀ (hc_eq ▸ huq)]
    have hcirc : (v ⬝ᵥ y q) ^ 2 + (w ⬝ᵥ y q) ^ 2 = R := by
      have hnorm : y q ⬝ᵥ y q = x ⬝ᵥ x := by
        rw [hyz, Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp (r ^ j).2.1]
      rw [ofFrame_dotProduct hu hv huv (y q) (y q), ofFrame_dotProduct hu hv huv x x,
        huy, hux] at hnorm; dsimp only [R, w] at hnorm ⊢; linarith
    have hline : a₁ * (v ⬝ᵥ y q) + a₂ * (w ⬝ᵥ y q) = -a₀ := by
      change q.orthogonal g at hqg
      rw [hq_mk, ← g.mk_rep, orthogonal_mk hz_ne g.rep_ne_zero, ← hyz,
        ofFrame_dotProduct hu hv huv (y q) a, huy] at hqg
      dsimp only [a₀, a₁, a₂, w] at hqg ⊢; linarith
    exact ⟨huq, huy, hcirc, hline⟩
  let τ : ℙ ℝ (Fin 3 → ℝ) → ℝ := fun q ↦ -a₂ * (v ⬝ᵥ y q) + a₁ * (w ⬝ᵥ y q)
  let D : ℝ := (a₁ ^ 2 + a₂ ^ 2) * R - (-a₀) ^ 2
  have hτ_sq : ∀ q ∈ S, τ q ^ 2 = D := fun q hq ↦ by
    obtain ⟨_, _, hcirc, hline⟩ := hy_props q hq
    calc τ q ^ 2 = (a₁ ^ 2 + a₂ ^ 2) * ((v ⬝ᵥ y q) ^ 2 + (w ⬝ᵥ y q) ^ 2) -
          (a₁ * (v ⬝ᵥ y q) + a₂ * (w ⬝ᵥ y q)) ^ 2 := by dsimp only [τ]; ring
      _ = D := by rw [hcirc, hline]
  have hτ_inj : Set.InjOn τ S := fun q₁ hq₁ q₂ hq₂ hτeq ↦ by
    obtain ⟨huq₁, hu₁, _, hl₁⟩ := hy_props q₁ hq₁; obtain ⟨_, hu₂, _, hl₂⟩ := hy_props q₂ hq₂
    have hv_z : (a₁ ^ 2 + a₂ ^ 2) * (v ⬝ᵥ y q₁ - v ⬝ᵥ y q₂) = 0 := by
      dsimp only [τ] at hτeq; linear_combination a₁ * (hl₁.trans hl₂.symm) - a₂ * hτeq
    have hw_z : (a₁ ^ 2 + a₂ ^ 2) * (w ⬝ᵥ y q₁ - w ⬝ᵥ y q₂) = 0 := by
      dsimp only [τ] at hτeq; linear_combination a₂ * (hl₁.trans hl₂.symm) + a₁ * hτeq
    have hv12 := sub_eq_zero.mp ((mul_eq_zero.mp hv_z).resolve_left ha_pos.ne')
    have hw12 := sub_eq_zero.mp ((mul_eq_zero.mp hw_z).resolve_left ha_pos.ne')
    have hy12 : y q₁ = y q₂ := by
      rw [ofFrame_decomp hu hv huv (y q₁), ofFrame_decomp hu hv huv (y q₂), hu₁, hu₂, hv12, hw12]
    rw [← q₁.mk_rep, ← q₂.mk_rep]
    exact (mk_eq_mk_iff' ℝ q₁.rep q₂.rep q₁.rep_ne_zero q₂.rep_ne_zero).mpr
      ⟨u ⬝ᵥ q₁.rep * (u ⬝ᵥ q₂.rep)⁻¹, by
        rw [← smul_smul]; change (u ⬝ᵥ q₁.rep) • y q₂ = q₁.rep
        rw [← hy12]; exact smul_inv_smul₀ huq₁ q₁.rep⟩
  change Set.ncard S ≤ 2; rcases S.eq_empty_or_nonempty with hS0 | ⟨q₀, hq₀⟩
  · rw [hS0, Set.ncard_empty]; decide
  · have hsub : τ '' S ⊆ (({τ q₀, -τ q₀} : Finset ℝ) : Set ℝ) := by
      rintro _ ⟨q, hq, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp ((hτ_sq q hq).trans (hτ_sq q₀ hq₀).symm)
    calc Set.ncard S = Set.ncard (τ '' S) := hτ_inj.ncard_image.symm
      _ ≤ Set.ncard (({τ q₀, -τ q₀} : Finset ℝ) : Set ℝ) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ({τ q₀, -τ q₀} : Finset ℝ).card := Set.ncard_coe_finset _
      _ ≤ 2 := Finset.card_le_two

end RotationOrbits

/-! ### 5. Concrete Witnesses (under standard Lean axioms) in `SO(3)` -/

section Witnesses

private lemma coordinateRotation_sq_eq_halfTurn (i j : Fin 3) (hij : i ≠ j) :
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℝ) i j hij ^ 2 =
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) i j hij := by
  refine so3_eq_of_forall_mulVec fun w ↦ ?_
  ext a; rw [pow_two, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  simp only [TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation_mulVec,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec]
  by_cases hai : a = i <;> by_cases haj : a = j <;> simp [hai, haj, hij, hij.symm]

private lemma coordinateHalfTurn_sq_eq_one (i j : Fin 3) (hij : i ≠ j) :
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) i j hij ^ 2 = 1 := by
  refine so3_eq_of_forall_mulVec fun w ↦ ?_; ext a
  rw [pow_two, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec]
  have h1 : ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 *ᵥ w) a = w a :=
    congrFun (Matrix.one_mulVec w) a
  rw [h1]; split_ifs <;> ring

private lemma coordinateHalfTurn_ne_one (i j : Fin 3) (hij : i ≠ j) :
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) i j hij ≠ 1 := fun h1 ↦ by
  have h := congrFun (congrArg (fun r : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
    r.1 *ᵥ (1 : Fin 3 → ℝ)) h1) i
  have h_rhs : ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 *ᵥ (1 : Fin 3 → ℝ)) i = 1 := by
    change ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (1 : Fin 3 → ℝ)) i = 1; simp
  rw [TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec, h_rhs] at h
  simp only [true_or, ↓reduceIte, Pi.one_apply] at h; norm_num at h

/-- The elementary coordinate rotation `coordinateRotation 0 1` in `SO(3, ℝ)` has exact order `4`.
-/
theorem orderOf_coordinateRotation_zero_one :
    orderOf (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation
      (R := ℝ) (0 : Fin 3) 1 (by decide)) = 4 := by
  let rot := TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation
    (R := ℝ) (0 : Fin 3) 1 (by decide)
  have hsq := coordinateRotation_sq_eq_halfTurn 0 1 (by decide)
  have h4 : rot ^ 4 = 1 := by
    calc rot ^ 4 = (rot ^ 2) ^ 2 := by group
      _ = 1 := by rw [hsq, coordinateHalfTurn_sq_eq_one]
  have hdvd : orderOf rot ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr h4
  have hpos : 0 < orderOf rot :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, h4⟩)
  have hle : orderOf rot ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne2 : rot ^ 2 ≠ 1 := hsq ▸ coordinateHalfTurn_ne_one 0 1 (by decide)
  interval_cases hord : orderOf rot
  · exact False.elim (hne2 (by rw [orderOf_eq_one_iff.mp hord, one_pow]))
  · exact False.elim (hne2 (by rw [← hord, pow_orderOf_eq_one]))
  · exfalso; omega
  · rfl

private lemma halfTurn_zero_one_mul_one_two :
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) (0 : Fin 3) 1 (by decide) *
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) (1 : Fin 3) 2 (by decide) =
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn
        (R := ℝ) (0 : Fin 3) 2 (by decide) := by
  refine so3_eq_of_forall_mulVec fun w ↦ ?_; ext x; fin_cases x <;>
    simp [Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec]

private lemma halfTurn_one_two_mul_zero_one :
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) (1 : Fin 3) 2 (by decide) *
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) (0 : Fin 3) 1 (by decide) =
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn
        (R := ℝ) (0 : Fin 3) 2 (by decide) := by
  refine so3_eq_of_forall_mulVec fun w ↦ ?_; ext x; fin_cases x <;>
    simp [Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec]

private def kleinFourSO3Hom :
    Multiplicative (ZMod 2 × ZMod 2) →* Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  kleinFourHomOfInv
    (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) 0 1 (by decide))
    (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) 1 2 (by decide))
    (by simpa [sq] using coordinateHalfTurn_sq_eq_one 0 1 (by decide))
    (by simpa [sq] using coordinateHalfTurn_sq_eq_one 1 2 (by decide))
    (halfTurn_zero_one_mul_one_two.trans halfTurn_one_two_mul_zero_one.symm)

private lemma kleinFourSO3Hom_injective : Function.Injective kleinFourSO3Hom :=
  kleinFourHomOfInv_injective _ _ _ (coordinateHalfTurn_ne_one 0 1 (by decide))
    (coordinateHalfTurn_ne_one 1 2 (by decide))
    (halfTurn_zero_one_mul_one_two.symm ▸ coordinateHalfTurn_ne_one 0 2 (by decide))

/-- The concrete Klein four-subgroup `{1, coordinateHalfTurn 0 1, coordinateHalfTurn 1 2,
coordinateHalfTurn 0 2}` in `SO(3, ℝ)`. -/
def kleinFourSO3 : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := kleinFourSO3Hom.range

theorem kleinFourSO3_def :
    (kleinFourSO3 : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) =
      {1, TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) 0 1 (by decide),
        TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) 1 2 (by decide),
        TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) 0 2 (by decide)} := by
  ext r; change (∃ z : Multiplicative (ZMod 2 × ZMod 2), kleinFourSO3Hom z = r) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨z, rfl⟩; obtain ⟨⟨z₁, z₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective z
    dsimp only [kleinFourSO3Hom]; rw [kleinFourHomOfInv_apply, toAdd_ofAdd]
    rcases zmod_two_eq_zero_or_one z₁ with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one z₂ with rfl | rfl <;> simp [halfTurn_zero_one_mul_one_two]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Multiplicative.ofAdd (0, 0), by simp [kleinFourSO3Hom, kleinFourHomOfInv_apply]⟩
    · exact ⟨Multiplicative.ofAdd (1, 0), by simp [kleinFourSO3Hom, kleinFourHomOfInv_apply]⟩
    · exact ⟨Multiplicative.ofAdd (0, 1), by simp [kleinFourSO3Hom, kleinFourHomOfInv_apply]⟩
    · exact ⟨Multiplicative.ofAdd (1, 1),
        by simp [kleinFourSO3Hom, kleinFourHomOfInv_apply, halfTurn_zero_one_mul_one_two]⟩

/-- Four-element enumeration of `kleinFourSO3`. -/
@[grind =] theorem mem_kleinFourSO3_iff {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ} :
    r ∈ kleinFourSO3 ↔ r = 1 ∨
      r = TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) 0 1 (by decide) ∨
      r = TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) 1 2 (by decide) ∨
      r = TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) 0 2 (by decide) := by
  change r ∈ (kleinFourSO3 : Set _) ↔ _; rw [kleinFourSO3_def]; simp

/-- Explicit group isomorphism `kleinFourSO3 ≃* Multiplicative (ZMod 2 × ZMod 2)`. -/
noncomputable def kleinFourSO3MulEquiv : kleinFourSO3 ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  (MulEquiv.ofBijective kleinFourSO3Hom.rangeRestrict
    ⟨fun _ _ h ↦ kleinFourSO3Hom_injective (congrArg Subtype.val h),
      kleinFourSO3Hom.rangeRestrict_surjective⟩).symm

/-- Finiteness of `kleinFourSO3`. -/
instance instFiniteKleinFourSO3 : Finite kleinFourSO3 :=
  Finite.of_equiv _ kleinFourSO3MulEquiv.toEquiv.symm

@[simp] theorem natCard_kleinFourSO3 : Nat.card kleinFourSO3 = 4 := by
  rw [Nat.card_congr kleinFourSO3MulEquiv.toEquiv, Nat.card_eq_fintype_card]; decide

/-- Every element of `kleinFourSO3` has order at most `2`. -/
theorem orderOf_le_two_of_mem_kleinFourSO3 {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hr : r ∈ kleinFourSO3) : orderOf r ≤ 2 := by
  have hsq : r ^ 2 = 1 := by
    rcases mem_kleinFourSO3_iff.mp hr with rfl | rfl | rfl | rfl
    · simp
    · exact coordinateHalfTurn_sq_eq_one 0 1 (by decide)
    · exact coordinateHalfTurn_sq_eq_one 1 2 (by decide)
    · exact coordinateHalfTurn_sq_eq_one 0 2 (by decide)
  exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr hsq)

end Witnesses

end Projectivization
