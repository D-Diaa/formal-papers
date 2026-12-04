module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Planar Basis Determinants and Lattice Holonomy Configurations

For a planar basis $v_1, v_2 \in \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), this module develops
the signed area determinant `Dynamics.planarBasisDet`, Lagrange–Cramer planar geometry, the integer
lattice parametrization `Dynamics.planarLatticeVec`, the full lattice `Dynamics.planarLatticeSet`
bridged to `Submodule.span ℤ {v₁, v₂}`, and the nonzero and primitive holonomy configurations
`Dynamics.planarLatticeAll` ($\mathcal{S}_{\mathrm{all}}(\Lambda) = \Lambda \setminus \{0\}$) and
`Dynamics.planarLatticePrim` ($\mathcal{S}_{\mathrm{prim}}(\Lambda)$), together with their linear /
$\mathrm{SL}_2(\mathbb{R})$ equivariance and unimodular $\mathrm{GL}_2(\mathbb{Z})$ basis-change
invariance.

## Main declarations

- `Dynamics.planarBasisDet`, `Dynamics.planarBasisDet_eq_det`,
  `Dynamics.sq_planarBasisDet_add_sq_inner`, `Dynamics.abs_planarBasisDet_le_mul_norm`,
  `Dynamics.eq_planarBasisDet_div_smul_add`,
  `Dynamics.planarBasisDet_ne_zero_iff_linearIndependent`:
  signed area determinant $v_{1,0} v_{2,1} - v_{1,1} v_{2,0}$, Lagrange's identity, Hadamard's
  bound, Cramer's rule, $\mathrm{SL}_2(\mathbb{R})$ invariance, and linear independence criterion.
- `Dynamics.planarLatticeVec`, `Dynamics.planarLatticeSet`, `Dynamics.planarLatticeSet_eq_coe_span`,
  `Dynamics.planarLatticeAll`, `Dynamics.planarLatticePrim`: integer coordinate parametrization and
  planar lattice holonomy configurations, with antipodal symmetry, countability, and linear /
  $\mathrm{SL}_2(\mathbb{R})$ equivariance.
- `Dynamics.planarBasisDet_intMatrix_basisChange`,
  `Dynamics.planarBasisDet_gl2_basisChange_eq_or_neg`,
  `Dynamics.abs_planarBasisDet_gl2_basisChange`,
  `Dynamics.planarLatticeSet_gl2_basisChange`, `Dynamics.planarLatticeAll_gl2_basisChange`,
  `Dynamics.planarLatticePrim_gl2_basisChange`: unimodular $\mathrm{GL}_2(\mathbb{Z})$
  basis-change sign law and invariance of lattice holonomy configurations.
-/

public section

open Module
open scoped MatrixGroups Pointwise RealInnerProductSpace

namespace Dynamics

/-! ### 1. Planar basis determinant, linear action, and Lagrange–Cramer geometry -/

section PlanarBasisDet

/-- Signed area determinant $v_{1,0} v_{2,1} - v_{1,1} v_{2,0}$ of two planar vectors
$v_1, v_2 \in \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
def planarBasisDet (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0

/-- Definitional coordinate formula for `Dynamics.planarBasisDet`. -/
theorem planarBasisDet_def (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v₁ v₂ = v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0 := by
  rw [planarBasisDet]

/-- `planarBasisDet v₁ v₂` equals the determinant of the $2 \times 2$ row matrix with rows `v₁` and
`v₂`. -/
theorem planarBasisDet_eq_det (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v₁ v₂ = (Matrix.of ![v₁.ofLp, v₂.ofLp]).det := by
  simp [planarBasisDet, Matrix.det_fin_two]

/-- The planar basis determinant vanishes when the first vector is `0`. -/
@[simp, grind =] theorem planarBasisDet_zero_left (v : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet 0 v = 0 := by simp [planarBasisDet]

/-- The planar basis determinant vanishes when the second vector is `0`. -/
@[simp, grind =] theorem planarBasisDet_zero_right (v : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v 0 = 0 := by simp [planarBasisDet]

/-- The planar basis determinant of a vector with itself is `0`. -/
@[simp, grind =] theorem planarBasisDet_self (v : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v v = 0 := by simp only [planarBasisDet]; ring

/-- Negating the first vector negates `planarBasisDet`. -/
@[simp, grind =] theorem planarBasisDet_neg_left (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet (-v₁) v₂ = -planarBasisDet v₁ v₂ := by
  simp only [planarBasisDet, WithLp.ofLp_neg, Pi.neg_apply]; ring

/-- Negating the second vector negates `planarBasisDet`. -/
@[simp, grind =] theorem planarBasisDet_neg_right (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v₁ (-v₂) = -planarBasisDet v₁ v₂ := by
  simp only [planarBasisDet, WithLp.ofLp_neg, Pi.neg_apply]; ring

/-- Real scalar homogeneity of `planarBasisDet` in its first argument. -/
@[simp, grind =] theorem planarBasisDet_smul_left (c : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet (c • v₁) v₂ = c * planarBasisDet v₁ v₂ := by
  simp only [planarBasisDet, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Real scalar homogeneity of `planarBasisDet` in its second argument. -/
@[simp, grind =] theorem planarBasisDet_smul_right (c : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v₁ (c • v₂) = c * planarBasisDet v₁ v₂ := by
  simp only [planarBasisDet, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Integer scalar homogeneity of `planarBasisDet` in its first argument. -/
@[simp, grind =] theorem planarBasisDet_zsmul_left (m : ℤ) (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet (m • v₁) v₂ = (m : ℝ) * planarBasisDet v₁ v₂ := by
  rw [← Int.cast_smul_eq_zsmul ℝ, planarBasisDet_smul_left]

/-- Integer scalar homogeneity of `planarBasisDet` in its second argument. -/
@[simp, grind =] theorem planarBasisDet_zsmul_right (n : ℤ) (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v₁ (n • v₂) = (n : ℝ) * planarBasisDet v₁ v₂ := by
  rw [← Int.cast_smul_eq_zsmul ℝ, planarBasisDet_smul_right]

/-- Natural-number scalar homogeneity of `planarBasisDet` in its first argument. -/
@[simp, grind =] theorem planarBasisDet_natCast_smul_left (k : ℕ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet (k • v₁) v₂ = (k : ℝ) * planarBasisDet v₁ v₂ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, planarBasisDet_smul_left]

/-- Natural-number scalar homogeneity of `planarBasisDet` in its second argument. -/
@[simp, grind =] theorem planarBasisDet_natCast_smul_right (k : ℕ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v₁ (k • v₂) = (k : ℝ) * planarBasisDet v₁ v₂ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, planarBasisDet_smul_right]

/-- Additivity of `planarBasisDet` in its first argument. -/
@[simp, grind =] theorem planarBasisDet_add_left (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet (u + v₁) v₂ = planarBasisDet u v₂ + planarBasisDet v₁ v₂ := by
  simp only [planarBasisDet, WithLp.ofLp_add, Pi.add_apply]; ring

/-- Additivity of `planarBasisDet` in its second argument. -/
@[simp, grind =] theorem planarBasisDet_add_right (v₁ u v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v₁ (u + v₂) = planarBasisDet v₁ u + planarBasisDet v₁ v₂ := by
  simp only [planarBasisDet, WithLp.ofLp_add, Pi.add_apply]; ring

/-- Subtractivity of `planarBasisDet` in its first argument. -/
@[simp, grind =] theorem planarBasisDet_sub_left (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet (u - v₁) v₂ = planarBasisDet u v₂ - planarBasisDet v₁ v₂ := by
  simp only [planarBasisDet, WithLp.ofLp_sub, Pi.sub_apply]; ring

/-- Subtractivity of `planarBasisDet` in its second argument. -/
@[simp, grind =] theorem planarBasisDet_sub_right (v₁ u v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v₁ (u - v₂) = planarBasisDet v₁ u - planarBasisDet v₁ v₂ := by
  simp only [planarBasisDet, WithLp.ofLp_sub, Pi.sub_apply]; ring

/-- Swapping the two planar vectors negates `planarBasisDet`. -/
theorem planarBasisDet_swap (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v₂ v₁ = -planarBasisDet v₁ v₂ := by
  simp only [planarBasisDet]; ring

/-- The unsigned area `|planarBasisDet v₁ v₂|` is symmetric in `v₁` and `v₂`. -/
theorem abs_planarBasisDet_comm (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    |planarBasisDet v₁ v₂| = |planarBasisDet v₂ v₁| := by
  rw [planarBasisDet_swap, abs_neg]

/-- Linear post-multiplication by a $2 \times 2$ real matrix `A` scales `planarBasisDet` by
`A.det`. -/
@[simp, grind =]
theorem planarBasisDet_matrix_smul (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet (A • v₁) (A • v₂) = A.det * planarBasisDet v₁ v₂ := by
  simp only [planarBasisDet, Matrix.det_fin_two, WithLp.ofLp_smul, Matrix.smul_eq_mulVec,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
  ring

/-- Applying `Matrix.toEuclideanLin A` scales `planarBasisDet` by `A.det`. -/
theorem planarBasisDet_toEuclideanLin (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet (Matrix.toEuclideanLin A v₁) (Matrix.toEuclideanLin A v₂) =
      A.det * planarBasisDet v₁ v₂ := by
  have heq : ∀ v : EuclideanSpace ℝ (Fin 2), Matrix.toEuclideanLin A v = A • v := fun v ↦ by
    ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec]
  rw [heq, heq, planarBasisDet_matrix_smul]

/-- The linear action of $\mathrm{SL}_2(\mathbb{R})$ on $\mathbb{R}^2$ preserves
`planarBasisDet`. -/
@[simp, grind =]
theorem planarBasisDet_sl2_smul (g : SL(2, ℝ)) (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet (g • v₁) (g • v₂) = planarBasisDet v₁ v₂ := by
  have hg : planarBasisDet ((g : Matrix (Fin 2) (Fin 2) ℝ) • v₁)
      ((g : Matrix (Fin 2) (Fin 2) ℝ) • v₂) = planarBasisDet v₁ v₂ := by
    rw [planarBasisDet_matrix_smul, g.prop, one_mul]
  exact hg

/-- Planar Lagrange identity: the squared signed area plus the squared Euclidean inner product
equals the product of squared Euclidean norms. -/
theorem sq_planarBasisDet_add_sq_inner (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v₁ v₂ ^ 2 + ⟪v₁, v₂⟫ ^ 2 = ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq v₁, ← real_inner_self_eq_norm_sq v₂]
  simp only [planarBasisDet, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Fin.isValue]
  ring

/-- Hadamard's inequality for planar vectors: `|planarBasisDet v₁ v₂| ≤ ‖v₁‖ * ‖v₂‖`. -/
theorem abs_planarBasisDet_le_mul_norm (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    |planarBasisDet v₁ v₂| ≤ ‖v₁‖ * ‖v₂‖ := by
  have hsq : planarBasisDet v₁ v₂ ^ 2 ≤ (‖v₁‖ * ‖v₂‖) ^ 2 := by
    rw [mul_pow, ← sq_planarBasisDet_add_sq_inner]
    linarith [sq_nonneg ⟪v₁, v₂⟫]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg v₁) (norm_nonneg v₂)))

/-- Nonvanishing of `planarBasisDet v₁ v₂` implies `v₁ ≠ 0`. -/
theorem ne_zero_left_of_planarBasisDet_ne_zero {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarBasisDet v₁ v₂ ≠ 0) : v₁ ≠ 0 := by
  rintro rfl; exact hdet (planarBasisDet_zero_left v₂)

/-- Nonvanishing of `planarBasisDet v₁ v₂` implies `v₂ ≠ 0`. -/
theorem ne_zero_right_of_planarBasisDet_ne_zero {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarBasisDet v₁ v₂ ≠ 0) : v₂ ≠ 0 := by
  rintro rfl; exact hdet (planarBasisDet_zero_right v₁)

/-- Cramer's rule on `EuclideanSpace ℝ (Fin 2)`: when `planarBasisDet v₁ v₂ ≠ 0`, every planar
vector `u` decomposes uniquely in `(v₁, v₂)` with coordinates given by determinant ratios. -/
theorem eq_planarBasisDet_div_smul_add {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarBasisDet v₁ v₂ ≠ 0) (u : EuclideanSpace ℝ (Fin 2)) :
    u = (planarBasisDet u v₂ / planarBasisDet v₁ v₂) • v₁ +
      (planarBasisDet v₁ u / planarBasisDet v₁ v₂) • v₂ := by
  ext i
  fin_cases i
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      div_mul_eq_mul_div, ← add_div, Fin.zero_eta, Fin.isValue]
    rw [eq_div_iff hdet]; simp only [planarBasisDet, Fin.isValue]; ring
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      div_mul_eq_mul_div, ← add_div, Fin.mk_one, Fin.isValue]
    rw [eq_div_iff hdet]; simp only [planarBasisDet, Fin.isValue]; ring

/-- Coordinate uniqueness for real linear combinations of `(v₁, v₂)` when
`planarBasisDet v₁ v₂ ≠ 0`. -/
theorem smul_add_smul_eq_iff_of_planarBasisDet_ne_zero {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarBasisDet v₁ v₂ ≠ 0) {x₁ x₂ y₁ y₂ : ℝ} :
    x₁ • v₁ + x₂ • v₂ = y₁ • v₁ + y₂ • v₂ ↔ x₁ = y₁ ∧ x₂ = y₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have h1 := congrArg (fun u ↦ planarBasisDet u v₂) h
  have h2 := congrArg (fun u ↦ planarBasisDet v₁ u) h
  simp only [planarBasisDet_add_left, planarBasisDet_smul_left, planarBasisDet_self, mul_zero,
    add_zero, planarBasisDet_add_right, planarBasisDet_smul_right, zero_add] at h1 h2
  exact ⟨mul_right_cancel₀ hdet h1, mul_right_cancel₀ hdet h2⟩

/-- Two planar vectors `v₁, v₂` are `ℝ`-linearly independent if and only if
`planarBasisDet v₁ v₂ ≠ 0`. -/
theorem planarBasisDet_ne_zero_iff_linearIndependent (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet v₁ v₂ ≠ 0 ↔ LinearIndependent ℝ ![v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hdet g hg i ↦ ?_, fun hlin hdet ↦ ?_⟩
  · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hzero : (0 : ℝ) • v₁ + (0 : ℝ) • v₂ = 0 := by simp
    have h0 := (smul_add_smul_eq_iff_of_planarBasisDet_ne_zero hdet).mp (hg.trans hzero.symm)
    fin_cases i
    · exact h0.1
    · exact h0.2
  · by_cases hv₂ : v₂ = 0
    · have h1 : (![(0 : ℝ), 1] : Fin 2 → ℝ) 1 = 0 :=
        hlin ![(0 : ℝ), 1] (by simp [Fin.sum_univ_two, hv₂]) 1
      norm_num at h1
    · have hrel : v₂.ofLp 0 • v₁ + (-v₁.ofLp 0) • v₂ = 0 := by
        ext j
        fin_cases j
        · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply,
            Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
          ring
        · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply,
            Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
          rw [planarBasisDet_def] at hdet; linarith
      have hcoeff0 : v₂.ofLp 0 = 0 := by
        simpa using hlin ![v₂.ofLp 0, -v₁.ofLp 0] (by simpa [Fin.sum_univ_two] using hrel) 0
      have hv₁0 : v₁.ofLp 0 = 0 := by
        have hneg : -v₁.ofLp 0 = 0 := by
          simpa using hlin ![v₂.ofLp 0, -v₁.ofLp 0] (by simpa [Fin.sum_univ_two] using hrel) 1
        linarith
      have hv₂1 : v₂.ofLp 1 ≠ 0 := fun h21 ↦ hv₂ <| by
        ext j; fin_cases j
        · exact hcoeff0
        · exact h21
      have hrel' : v₂.ofLp 1 • v₁ + (-v₁.ofLp 1) • v₂ = 0 := by
        ext j; fin_cases j
        · simp [hv₁0, hcoeff0]
        · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply,
            Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
          ring
      have hcoeff21 : v₂.ofLp 1 = 0 := by
        simpa using hlin ![v₂.ofLp 1, -v₁.ofLp 1] (by simpa [Fin.sum_univ_two] using hrel') 0
      exact hv₂1 hcoeff21

end PlanarBasisDet

/-! ### 2. Planar lattice parametrization, holonomy sets, and
$\mathrm{GL}_2(\mathbb{Z})$ invariance -/

section PlanarLatticeSets

/-- Integer linear combination `p.1 • v₁ + p.2 • v₂` parametrizing the planar lattice spanned by
`v₁` and `v₂`. -/
def planarLatticeVec (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (p : ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂

/-- Definitional formula for `Dynamics.planarLatticeVec`. -/
theorem planarLatticeVec_def (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (p : ℤ × ℤ) :
    planarLatticeVec v₁ v₂ p = (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂ := by
  rw [planarLatticeVec]

/-- Evaluating `planarLatticeVec` at `0` gives the zero vector. -/
@[simp, grind =] theorem planarLatticeVec_zero (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticeVec v₁ v₂ 0 = 0 := by simp [planarLatticeVec]

/-- Evaluating `planarLatticeVec` at `(0, 0)` gives the zero vector. -/
@[simp, grind =] theorem planarLatticeVec_zero_zero (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticeVec v₁ v₂ (0, 0) = 0 := by simp [planarLatticeVec]

/-- Evaluating `planarLatticeVec` at `(1, 0)` recovers the first basis vector `v₁`. -/
@[simp, grind =] theorem planarLatticeVec_one_zero (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticeVec v₁ v₂ (1, 0) = v₁ := by simp [planarLatticeVec]

/-- Evaluating `planarLatticeVec` at `(0, 1)` recovers the second basis vector `v₂`. -/
@[simp, grind =] theorem planarLatticeVec_zero_one (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticeVec v₁ v₂ (0, 1) = v₂ := by simp [planarLatticeVec]

/-- Additivity of `planarLatticeVec v₁ v₂` in integer coordinates. -/
@[simp, grind =] theorem planarLatticeVec_add (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (p q : ℤ × ℤ) :
    planarLatticeVec v₁ v₂ (p + q) = planarLatticeVec v₁ v₂ p + planarLatticeVec v₁ v₂ q := by
  simp only [planarLatticeVec, Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul]; abel

/-- Negation compatibility of `planarLatticeVec v₁ v₂`. -/
@[simp, grind =] theorem planarLatticeVec_neg (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (p : ℤ × ℤ) :
    planarLatticeVec v₁ v₂ (-p) = -planarLatticeVec v₁ v₂ p := by
  simp only [planarLatticeVec, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_smul]; abel

/-- Subtraction compatibility of `planarLatticeVec v₁ v₂`. -/
@[simp, grind =] theorem planarLatticeVec_sub (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (p q : ℤ × ℤ) :
    planarLatticeVec v₁ v₂ (p - q) = planarLatticeVec v₁ v₂ p - planarLatticeVec v₁ v₂ q := by
  rw [sub_eq_add_neg, planarLatticeVec_add, planarLatticeVec_neg, sub_eq_add_neg]

/-- Integer scalar homogeneity of `planarLatticeVec v₁ v₂`. -/
theorem planarLatticeVec_zsmul (v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (k : ℤ) (p : ℤ × ℤ) :
    planarLatticeVec v₁ v₂ (k • p) = (k : ℝ) • planarLatticeVec v₁ v₂ p := by
  simp [planarLatticeVec, smul_add, smul_smul]

/-- Natural-number scalar homogeneity of `planarLatticeVec v₁ v₂`. -/
theorem planarLatticeVec_natCast_smul (v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) (p : ℤ × ℤ) :
    planarLatticeVec v₁ v₂ ((k : ℤ) • p) = (k : ℝ) • planarLatticeVec v₁ v₂ p := by
  simpa using planarLatticeVec_zsmul v₁ v₂ (k : ℤ) p

/-- Equivariance of `planarLatticeVec` under left multiplication by a $2 \times 2$ real matrix. -/
@[simp, grind =] theorem planarLatticeVec_matrix_smul (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (p : ℤ × ℤ) :
    A • planarLatticeVec v₁ v₂ p = planarLatticeVec (A • v₁) (A • v₂) p := by
  simp [planarLatticeVec, smul_add, smul_comm A]

/-- Equivariance of `planarLatticeVec` under the action of $\mathrm{SL}_2(\mathbb{R})$. -/
@[simp, grind =] theorem planarLatticeVec_sl2_smul (g : SL(2, ℝ))
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (p : ℤ × ℤ) :
    g • planarLatticeVec v₁ v₂ p = planarLatticeVec (g • v₁) (g • v₂) p :=
  planarLatticeVec_matrix_smul (g : Matrix (Fin 2) (Fin 2) ℝ) v₁ v₂ p

/-- Determinant of two integer lattice combinations: `planarBasisDet` scales by the integer
determinant `p.1 * q.2 - p.2 * q.1`. -/
theorem planarBasisDet_planarLatticeVec (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (p q : ℤ × ℤ) :
    planarBasisDet (planarLatticeVec v₁ v₂ p) (planarLatticeVec v₁ v₂ q) =
      ((p.1 * q.2 - p.2 * q.1 : ℤ) : ℝ) * planarBasisDet v₁ v₂ := by
  simp only [planarLatticeVec, planarBasisDet_add_left, planarBasisDet_add_right,
    planarBasisDet_smul_left, planarBasisDet_smul_right, planarBasisDet_self,
    planarBasisDet_swap v₂ v₁, mul_zero, add_zero, zero_add, mul_neg, Int.cast_sub, Int.cast_mul]
  ring

/-- Full planar lattice $\Lambda = \mathbb{Z} v_1 + \mathbb{Z} v_2 \subseteq \mathbb{R}^2$ as a
set of vectors. -/
def planarLatticeSet (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (planarLatticeVec v₁ v₂)

/-- Definitional range characterization of `Dynamics.planarLatticeSet`. -/
theorem planarLatticeSet_def (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticeSet v₁ v₂ = Set.range (planarLatticeVec v₁ v₂) := by
  rw [planarLatticeSet]

/-- Membership characterization for `planarLatticeSet v₁ v₂`. -/
theorem mem_planarLatticeSet_iff {v₁ v₂ w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ planarLatticeSet v₁ v₂ ↔ ∃ p : ℤ × ℤ, planarLatticeVec v₁ v₂ p = w := by
  rw [planarLatticeSet_def, Set.mem_range]

/-- `planarLatticeSet v₁ v₂` coincides with the carrier of `Submodule.span ℤ {v₁, v₂}`. -/
theorem planarLatticeSet_eq_coe_span (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticeSet v₁ v₂ =
      ((Submodule.span ℤ ({v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2)))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  ext w
  rw [mem_planarLatticeSet_iff, SetLike.mem_coe, Submodule.mem_span_pair]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, by simpa [planarLatticeVec, Int.cast_smul_eq_zsmul] using hp⟩,
    fun ⟨a, b, hab⟩ ↦ ⟨(a, b), by simpa [planarLatticeVec, Int.cast_smul_eq_zsmul] using hab⟩⟩

/-- The origin belongs to `planarLatticeSet v₁ v₂`. -/
@[simp] theorem zero_mem_planarLatticeSet (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarLatticeSet v₁ v₂ :=
  mem_planarLatticeSet_iff.mpr ⟨0, planarLatticeVec_zero v₁ v₂⟩

/-- The first generator `v₁` belongs to `planarLatticeSet v₁ v₂`. -/
theorem fst_mem_planarLatticeSet (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    v₁ ∈ planarLatticeSet v₁ v₂ :=
  mem_planarLatticeSet_iff.mpr ⟨(1, 0), planarLatticeVec_one_zero v₁ v₂⟩

/-- The second generator `v₂` belongs to `planarLatticeSet v₁ v₂`. -/
theorem snd_mem_planarLatticeSet (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    v₂ ∈ planarLatticeSet v₁ v₂ :=
  mem_planarLatticeSet_iff.mpr ⟨(0, 1), planarLatticeVec_zero_one v₁ v₂⟩

/-- Membership in `planarLatticeSet v₁ v₂` is invariant under negation. -/
@[simp, grind =] theorem neg_mem_planarLatticeSet_iff {v₁ v₂ w : EuclideanSpace ℝ (Fin 2)} :
    -w ∈ planarLatticeSet v₁ v₂ ↔ w ∈ planarLatticeSet v₁ v₂ := by
  simp only [mem_planarLatticeSet_iff]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨-p, by rw [planarLatticeVec_neg, hp, neg_neg]⟩,
    fun ⟨p, hp⟩ ↦ ⟨-p, by rw [planarLatticeVec_neg, hp]⟩⟩

/-- `planarLatticeSet v₁ v₂` is closed under vector addition. -/
theorem add_mem_planarLatticeSet {v₁ v₂ u w : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ planarLatticeSet v₁ v₂) (hw : w ∈ planarLatticeSet v₁ v₂) :
    u + w ∈ planarLatticeSet v₁ v₂ := by
  obtain ⟨p, rfl⟩ := mem_planarLatticeSet_iff.mp hu
  obtain ⟨q, rfl⟩ := mem_planarLatticeSet_iff.mp hw
  exact mem_planarLatticeSet_iff.mpr ⟨p + q, planarLatticeVec_add v₁ v₂ p q⟩

/-- `planarLatticeSet v₁ v₂` is closed under vector subtraction. -/
theorem sub_mem_planarLatticeSet {v₁ v₂ u w : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ planarLatticeSet v₁ v₂) (hw : w ∈ planarLatticeSet v₁ v₂) :
    u - w ∈ planarLatticeSet v₁ v₂ := by
  obtain ⟨p, rfl⟩ := mem_planarLatticeSet_iff.mp hu
  obtain ⟨q, rfl⟩ := mem_planarLatticeSet_iff.mp hw
  exact mem_planarLatticeSet_iff.mpr ⟨p - q, planarLatticeVec_sub v₁ v₂ p q⟩

/-- Every planar lattice `planarLatticeSet v₁ v₂` is countable. -/
theorem countable_planarLatticeSet (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    (planarLatticeSet v₁ v₂).Countable := by
  rw [planarLatticeSet_def]; exact Set.countable_range (planarLatticeVec v₁ v₂)

/-- Linear equivariance of `planarLatticeSet` under a $2 \times 2$ real matrix `A`. -/
@[simp, grind =] theorem matrix_smul_planarLatticeSet (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    A • planarLatticeSet v₁ v₂ = planarLatticeSet (A • v₁) (A • v₂) := by
  ext w
  simp only [Set.mem_smul_set, mem_planarLatticeSet_iff]
  exact ⟨fun ⟨u, ⟨p, hp⟩, huw⟩ ↦ ⟨p, by rw [← planarLatticeVec_matrix_smul, hp, huw]⟩,
    fun ⟨p, hp⟩ ↦ ⟨planarLatticeVec v₁ v₂ p, ⟨p, rfl⟩, by rw [planarLatticeVec_matrix_smul, hp]⟩⟩

/-- $\mathrm{SL}_2(\mathbb{R})$ equivariance of `planarLatticeSet`. -/
@[simp, grind =] theorem sl2_smul_planarLatticeSet (g : SL(2, ℝ))
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    g • planarLatticeSet v₁ v₂ = planarLatticeSet (g • v₁) (g • v₂) :=
  matrix_smul_planarLatticeSet (g : Matrix (Fin 2) (Fin 2) ℝ) v₁ v₂

/-- Full nonzero planar lattice configuration
$\mathcal{S}_{\mathrm{all}}(\Lambda) \coloneqq \Lambda \setminus \{0\}$. -/
def planarLatticeAll (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  planarLatticeSet v₁ v₂ \ {0}

/-- Definitional formula for `Dynamics.planarLatticeAll`. -/
theorem planarLatticeAll_def (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticeAll v₁ v₂ = planarLatticeSet v₁ v₂ \ {0} := by
  rw [planarLatticeAll]

/-- Membership characterization for `planarLatticeAll v₁ v₂`. -/
theorem mem_planarLatticeAll_iff {v₁ v₂ w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ planarLatticeAll v₁ v₂ ↔ w ∈ planarLatticeSet v₁ v₂ ∧ w ≠ 0 := by
  simp [planarLatticeAll]

/-- Every nonzero lattice vector belongs to `planarLatticeSet v₁ v₂`. -/
theorem planarLatticeAll_subset_planarLatticeSet (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticeAll v₁ v₂ ⊆ planarLatticeSet v₁ v₂ := by
  rw [planarLatticeAll_def]; exact Set.sdiff_subset

/-- The origin does not belong to `planarLatticeAll v₁ v₂`. -/
@[simp] theorem zero_notMem_planarLatticeAll (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ planarLatticeAll v₁ v₂ := by
  simp [mem_planarLatticeAll_iff]

/-- Membership in `planarLatticeAll v₁ v₂` is invariant under negation. -/
@[simp, grind =] theorem neg_mem_planarLatticeAll_iff {v₁ v₂ w : EuclideanSpace ℝ (Fin 2)} :
    -w ∈ planarLatticeAll v₁ v₂ ↔ w ∈ planarLatticeAll v₁ v₂ := by
  rw [mem_planarLatticeAll_iff, mem_planarLatticeAll_iff, neg_mem_planarLatticeSet_iff, neg_ne_zero]

/-- `planarLatticeAll v₁ v₂` is antipodally symmetric. -/
theorem neg_planarLatticeAll (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    -planarLatticeAll v₁ v₂ = planarLatticeAll v₁ v₂ := by
  ext w; rw [Set.mem_neg, neg_mem_planarLatticeAll_iff]

/-- `planarLatticeAll v₁ v₂` is countable. -/
theorem countable_planarLatticeAll (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    (planarLatticeAll v₁ v₂).Countable :=
  (countable_planarLatticeSet v₁ v₂).mono (planarLatticeAll_subset_planarLatticeSet v₁ v₂)

/-- Invertible $2 \times 2$ real matrices act equivariantly on `planarLatticeAll`. -/
theorem matrix_smul_planarLatticeAll_of_det_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    A • planarLatticeAll v₁ v₂ = planarLatticeAll (A • v₁) (A • v₂) := by
  have hinj : Function.Injective (fun v : EuclideanSpace ℝ (Fin 2) ↦ A • v) := by
    let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
      (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA) |>.unit
    intro x y hxy
    have hxy' : (u : Matrix (Fin 2) (Fin 2) ℝ) • x = (u : Matrix (Fin 2) (Fin 2) ℝ) • y := hxy
    simpa [← mul_smul] using congrArg (fun z ↦ (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) • z) hxy'
  have hzero : ∀ v : EuclideanSpace ℝ (Fin 2), A • v = 0 ↔ v = 0 := fun v ↦
    ⟨fun hv ↦ hinj (by simpa using hv), fun hv ↦ by simp [hv]⟩
  ext w
  simp only [Set.mem_smul_set, mem_planarLatticeAll_iff, mem_planarLatticeSet_iff]
  refine ⟨fun ⟨u, ⟨⟨p, hp⟩, hu0⟩, huw⟩ ↦ ⟨⟨p, ?_⟩, ?_⟩,
    fun ⟨⟨p, hp⟩, hw0⟩ ↦ ⟨planarLatticeVec v₁ v₂ p, ⟨⟨p, rfl⟩, ?_⟩, ?_⟩⟩
  · rw [← planarLatticeVec_matrix_smul, hp, huw]
  · rw [← huw]; exact (hzero u).not.mpr hu0
  · intro hp0; exact hw0 (by rw [← hp, ← planarLatticeVec_matrix_smul, hp0, smul_zero])
  · rw [planarLatticeVec_matrix_smul, hp]

/-- $\mathrm{SL}_2(\mathbb{R})$ equivariance of `planarLatticeAll`. -/
@[simp, grind =] theorem sl2_smul_planarLatticeAll (g : SL(2, ℝ))
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    g • planarLatticeAll v₁ v₂ = planarLatticeAll (g • v₁) (g • v₂) :=
  matrix_smul_planarLatticeAll_of_det_ne_zero (by rw [g.prop]; exact one_ne_zero) v₁ v₂

/-- Primitive planar lattice holonomy configuration
$\mathcal{S}_{\mathrm{prim}}(\Lambda) \coloneqq \{m v_1 + n v_2 \mid (m, n) \in \mathbb{Z}^2,\;
\gcd(|m|, |n|) = 1\}$. -/
def planarLatticePrim (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | ∃ p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 ∧ planarLatticeVec v₁ v₂ p = w}

/-- Definitional formula for `Dynamics.planarLatticePrim`. -/
theorem planarLatticePrim_def (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticePrim v₁ v₂ =
      {w | ∃ p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 ∧ planarLatticeVec v₁ v₂ p = w} := by
  rw [planarLatticePrim]

/-- Membership characterization for `planarLatticePrim v₁ v₂`. -/
theorem mem_planarLatticePrim_iff {v₁ v₂ w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ planarLatticePrim v₁ v₂ ↔
      ∃ p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 ∧ planarLatticeVec v₁ v₂ p = w := by
  rw [planarLatticePrim_def, Set.mem_ofPred_eq]

/-- Every primitive lattice vector belongs to `planarLatticeSet v₁ v₂`. -/
theorem planarLatticePrim_subset_planarLatticeSet (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticePrim v₁ v₂ ⊆ planarLatticeSet v₁ v₂ :=
  fun _ hw ↦ let ⟨p, _, hp⟩ := mem_planarLatticePrim_iff.mp hw; mem_planarLatticeSet_iff.mpr ⟨p, hp⟩

/-- The first generator `v₁` belongs to `planarLatticePrim v₁ v₂`. -/
theorem fst_mem_planarLatticePrim (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    v₁ ∈ planarLatticePrim v₁ v₂ :=
  mem_planarLatticePrim_iff.mpr ⟨(1, 0), by simp, planarLatticeVec_one_zero v₁ v₂⟩

/-- The second generator `v₂` belongs to `planarLatticePrim v₁ v₂`. -/
theorem snd_mem_planarLatticePrim (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    v₂ ∈ planarLatticePrim v₁ v₂ :=
  mem_planarLatticePrim_iff.mpr ⟨(0, 1), by simp, planarLatticeVec_zero_one v₁ v₂⟩

/-- Membership in `planarLatticePrim v₁ v₂` is invariant under negation. -/
@[simp, grind =] theorem neg_mem_planarLatticePrim_iff {v₁ v₂ w : EuclideanSpace ℝ (Fin 2)} :
    -w ∈ planarLatticePrim v₁ v₂ ↔ w ∈ planarLatticePrim v₁ v₂ := by
  rw [mem_planarLatticePrim_iff, mem_planarLatticePrim_iff]
  exact ⟨fun ⟨p, hcop, hp⟩ ↦ ⟨-p, by simpa using hcop, by rw [planarLatticeVec_neg, hp, neg_neg]⟩,
    fun ⟨p, hcop, hp⟩ ↦ ⟨-p, by simpa using hcop, by rw [planarLatticeVec_neg, hp]⟩⟩

/-- `planarLatticePrim v₁ v₂` is antipodally symmetric. -/
theorem neg_planarLatticePrim (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    -planarLatticePrim v₁ v₂ = planarLatticePrim v₁ v₂ := by
  ext w; rw [Set.mem_neg, neg_mem_planarLatticePrim_iff]

/-- `planarLatticePrim v₁ v₂` is countable. -/
theorem countable_planarLatticePrim (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    (planarLatticePrim v₁ v₂).Countable :=
  (countable_planarLatticeSet v₁ v₂).mono (planarLatticePrim_subset_planarLatticeSet v₁ v₂)

/-- Linear equivariance of `planarLatticePrim` under a $2 \times 2$ real matrix `A`. -/
@[simp, grind =] theorem matrix_smul_planarLatticePrim (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    A • planarLatticePrim v₁ v₂ = planarLatticePrim (A • v₁) (A • v₂) := by
  ext w
  simp only [Set.mem_smul_set, mem_planarLatticePrim_iff]
  exact ⟨fun ⟨u, ⟨p, hcop, hp⟩, huw⟩ ↦ ⟨p, hcop, by rw [← planarLatticeVec_matrix_smul, hp, huw]⟩,
    fun ⟨p, hcop, hp⟩ ↦
      ⟨planarLatticeVec v₁ v₂ p, ⟨p, hcop, rfl⟩, by rw [planarLatticeVec_matrix_smul, hp]⟩⟩

/-- $\mathrm{SL}_2(\mathbb{R})$ equivariance of `planarLatticePrim`. -/
@[simp, grind =] theorem sl2_smul_planarLatticePrim (g : SL(2, ℝ))
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    g • planarLatticePrim v₁ v₂ = planarLatticePrim (g • v₁) (g • v₂) :=
  matrix_smul_planarLatticePrim (g : Matrix (Fin 2) (Fin 2) ℝ) v₁ v₂

/-! #### $\mathrm{GL}_2(\mathbb{Z})$ basis-change invariance -/

private def intRowMul (P : Matrix (Fin 2) (Fin 2) ℤ) (q : ℤ × ℤ) : ℤ × ℤ :=
  (q.1 * P 0 0 + q.2 * P 1 0, q.1 * P 0 1 + q.2 * P 1 1)

private theorem intRowMul_one (q : ℤ × ℤ) : intRowMul 1 q = q := by
  ext
  · simp [intRowMul]
  · simp [intRowMul]

private theorem intRowMul_mul (P Q : Matrix (Fin 2) (Fin 2) ℤ) (q : ℤ × ℤ) :
    intRowMul (P * Q) q = intRowMul Q (intRowMul P q) := by
  ext
  · simp only [intRowMul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; ring
  · simp only [intRowMul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; ring

private theorem gcd_dvd_gcd_intRowMul (P : Matrix (Fin 2) (Fin 2) ℤ) (q : ℤ × ℤ) :
    Int.gcd q.1 q.2 ∣ Int.gcd (intRowMul P q).1 (intRowMul P q).2 := by
  have hd1 : (Int.gcd q.1 q.2 : ℤ) ∣ (intRowMul P q).1 :=
    dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left q.1 q.2) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right q.1 q.2) _)
  have hd2 : (Int.gcd q.1 q.2 : ℤ) ∣ (intRowMul P q).2 :=
    dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left q.1 q.2) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right q.1 q.2) _)
  exact Int.dvd_gcd hd1 hd2

private theorem planarLatticeVec_intBasisChange (P : Matrix (Fin 2) (Fin 2) ℤ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (q : ℤ × ℤ) :
    planarLatticeVec (planarLatticeVec v₁ v₂ (P 0 0, P 0 1))
        (planarLatticeVec v₁ v₂ (P 1 0, P 1 1)) q =
      planarLatticeVec v₁ v₂ (intRowMul P q) := by
  simp only [planarLatticeVec, intRowMul, Int.cast_add, Int.cast_mul, add_smul, smul_add,
    smul_smul]
  abel

/-- Changing a planar basis `(v₁, v₂)` by a $2 \times 2$ integer matrix `P` scales
`planarBasisDet` by `P.det`. -/
theorem planarBasisDet_intMatrix_basisChange (P : Matrix (Fin 2) (Fin 2) ℤ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet (planarLatticeVec v₁ v₂ (P 0 0, P 0 1))
        (planarLatticeVec v₁ v₂ (P 1 0, P 1 1)) =
      (P.det : ℝ) * planarBasisDet v₁ v₂ := by
  rw [planarBasisDet_planarLatticeVec]; simp [Matrix.det_fin_two]

/-- Changing a planar basis `(v₁, v₂)` by `P : GL (Fin 2) ℤ` multiplies `planarBasisDet` by
`±1`. -/
theorem planarBasisDet_gl2_basisChange_eq_or_neg (P : GL (Fin 2) ℤ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet
        (planarLatticeVec v₁ v₂ ((P : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
          (P : Matrix (Fin 2) (Fin 2) ℤ) 0 1))
        (planarLatticeVec v₁ v₂ ((P : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
          (P : Matrix (Fin 2) (Fin 2) ℤ) 1 1)) = planarBasisDet v₁ v₂ ∨
      planarBasisDet
        (planarLatticeVec v₁ v₂ ((P : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
          (P : Matrix (Fin 2) (Fin 2) ℤ) 0 1))
        (planarLatticeVec v₁ v₂ ((P : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
          (P : Matrix (Fin 2) (Fin 2) ℤ) 1 1)) = -planarBasisDet v₁ v₂ := by
  rw [planarBasisDet_intMatrix_basisChange]
  rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit) with h1 | hneg1
  · exact Or.inl (by simp [h1])
  · exact Or.inr (by simp [hneg1])

/-- Changing a planar basis `(v₁, v₂)` by `P : GL (Fin 2) ℤ` preserves the unsigned covolume
`|planarBasisDet v₁ v₂|`. -/
@[simp, grind =]
theorem abs_planarBasisDet_gl2_basisChange (P : GL (Fin 2) ℤ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    |planarBasisDet
        (planarLatticeVec v₁ v₂ ((P : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
          (P : Matrix (Fin 2) (Fin 2) ℤ) 0 1))
        (planarLatticeVec v₁ v₂ ((P : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
          (P : Matrix (Fin 2) (Fin 2) ℤ) 1 1))| = |planarBasisDet v₁ v₂| := by
  rcases planarBasisDet_gl2_basisChange_eq_or_neg P v₁ v₂ with h | h
  · simp [h]
  · simp [h]

/-- Unimodular integer basis-change invariance of `planarLatticeSet` for any matrix `P` with
`IsUnit P.det`. -/
theorem planarLatticeSet_intMatrix_basisChange {P : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : IsUnit P.det) (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticeSet (planarLatticeVec v₁ v₂ (P 0 0, P 0 1))
        (planarLatticeVec v₁ v₂ (P 1 0, P 1 1)) = planarLatticeSet v₁ v₂ := by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
  ext w
  simp only [mem_planarLatticeSet_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨intRowMul (u : Matrix (Fin 2) (Fin 2) ℤ) q, ?_⟩,
    fun ⟨p, hp⟩ ↦ ⟨intRowMul (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) p, ?_⟩⟩
  · rwa [← planarLatticeVec_intBasisChange]
  · rw [planarLatticeVec_intBasisChange, ← intRowMul_mul, Units.inv_mul, intRowMul_one, hp]

/-- $\mathrm{GL}_2(\mathbb{Z})$ basis-change invariance of `planarLatticeSet`. -/
@[simp, grind =]
theorem planarLatticeSet_gl2_basisChange (P : GL (Fin 2) ℤ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticeSet
        (planarLatticeVec v₁ v₂ ((P : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
          (P : Matrix (Fin 2) (Fin 2) ℤ) 0 1))
        (planarLatticeVec v₁ v₂ ((P : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
          (P : Matrix (Fin 2) (Fin 2) ℤ) 1 1)) = planarLatticeSet v₁ v₂ :=
  planarLatticeSet_intMatrix_basisChange ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit) v₁ v₂

/-- $\mathrm{GL}_2(\mathbb{Z})$ basis-change invariance of `planarLatticeAll`. -/
@[simp, grind =]
theorem planarLatticeAll_gl2_basisChange (P : GL (Fin 2) ℤ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticeAll
        (planarLatticeVec v₁ v₂ ((P : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
          (P : Matrix (Fin 2) (Fin 2) ℤ) 0 1))
        (planarLatticeVec v₁ v₂ ((P : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
          (P : Matrix (Fin 2) (Fin 2) ℤ) 1 1)) = planarLatticeAll v₁ v₂ := by
  rw [planarLatticeAll_def, planarLatticeSet_gl2_basisChange, planarLatticeAll_def]

/-- Unimodular integer basis-change invariance of `planarLatticePrim` for any matrix `P` with
`IsUnit P.det`. -/
theorem planarLatticePrim_intMatrix_basisChange {P : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : IsUnit P.det) (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticePrim (planarLatticeVec v₁ v₂ (P 0 0, P 0 1))
        (planarLatticeVec v₁ v₂ (P 1 0, P 1 1)) = planarLatticePrim v₁ v₂ := by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
  have hgcd : ∀ (v : GL (Fin 2) ℤ) (q : ℤ × ℤ),
      Int.gcd (intRowMul (v : Matrix (Fin 2) (Fin 2) ℤ) q).1
        (intRowMul (v : Matrix (Fin 2) (Fin 2) ℤ) q).2 = Int.gcd q.1 q.2 := fun v q ↦ by
    refine Nat.dvd_antisymm ?_ (gcd_dvd_gcd_intRowMul _ q)
    have hinv := gcd_dvd_gcd_intRowMul (↑v⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)
      (intRowMul (v : Matrix (Fin 2) (Fin 2) ℤ) q)
    rwa [← intRowMul_mul, Units.mul_inv, intRowMul_one] at hinv
  ext w
  simp only [mem_planarLatticePrim_iff]
  refine ⟨fun ⟨q, hcop, hq⟩ ↦ ⟨intRowMul (u : Matrix (Fin 2) (Fin 2) ℤ) q, ?_, ?_⟩,
    fun ⟨p, hcop, hp⟩ ↦ ⟨intRowMul (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) p, ?_, ?_⟩⟩
  · rwa [hgcd u q]
  · rwa [← planarLatticeVec_intBasisChange]
  · rwa [hgcd u⁻¹ p]
  · rw [planarLatticeVec_intBasisChange, ← intRowMul_mul, Units.inv_mul, intRowMul_one, hp]

/-- $\mathrm{GL}_2(\mathbb{Z})$ basis-change invariance of `planarLatticePrim`. -/
@[simp, grind =]
theorem planarLatticePrim_gl2_basisChange (P : GL (Fin 2) ℤ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarLatticePrim
        (planarLatticeVec v₁ v₂ ((P : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
          (P : Matrix (Fin 2) (Fin 2) ℤ) 0 1))
        (planarLatticeVec v₁ v₂ ((P : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
          (P : Matrix (Fin 2) (Fin 2) ℤ) 1 1)) = planarLatticePrim v₁ v₂ :=
  planarLatticePrim_intMatrix_basisChange ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit) v₁ v₂

end PlanarLatticeSets

end Dynamics
