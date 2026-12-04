module

public import TauCeti.Topology.QuaternionicProjectiveSpace.Charts
public import TauCeti.Topology.QuaternionicProjectiveSpace.Homogeneous

/-!
# Quaternionic Hermitian Inner Product and Rank-One Projectors

This module develops the quaternionic Hermitian inner product on
$\mathbb{H}^\iota = \mathrm{PiLp}\;2\;(\iota \to \mathbb{H})$, the Hilbert–Schmidt projector
identity and sharp quaternionic Cauchy–Schwarz inequality, and the $\mathrm{Sp}(n+1)$-equivariant
rank-one Hermitian projector closed embedding of quaternionic projective space $\mathbb{HP}^n$
onto the compact trace-one star-projection locus $\mathcal{L}_n \subseteq M_{n+1}(\mathbb{H})$.

## Main declarations

- `TauCeti.quatInner`: the quaternionic Hermitian inner product
  $\langle x, y \rangle_{\mathbb{H}} = \sum_i \overline{x_i} y_i$ on `PiLp 2 (fun _ : ι ↦ ℍ)`,
  with sesquilinearity, joint continuity, `Sp(ι)`-invariance, Hilbert–Schmidt identity
  (`TauCeti.sum_norm_sq_mul_star_sub_of_norm_eq_one`), and sharp Cauchy–Schwarz inequality
  (`TauCeti.norm_quatInner_le`, `TauCeti.QuaternionicProjectiveSpace.norm_quatInner_eq_one_iff`).
- `TauCeti.quaternionicProjectorLocus`: the closed, compact locus of trace-one star projections in
  `Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ` (`TauCeti.isClosed_quaternionicProjectorLocus`,
  `TauCeti.isCompact_quaternionicProjectorLocus`).
- `TauCeti.QuaternionicProjectiveSpace.hermitianProjector`: the rank-one Hermitian projector
  $[v] \mapsto v v^*$ sending $\mathbb{HP}^n$ into $M_{n+1}(\mathbb{H})$, proved to be an
  $\mathrm{Sp}(n+1)$-equivariant closed topological embedding onto `quaternionicProjectorLocus n`
  (`isClosedEmbedding_hermitianProjector`, `range_hermitianProjector`).
- `TauCeti.QuaternionicProjectiveSpace.projectorHomeomorphLocus`: the explicit homeomorphism
  `QuaternionicProjectiveSpace n ≃ₜ quaternionicProjectorLocus n`.
-/

public section

open Metric Matrix MulOpposite Set Topology Quaternion
open scoped RightActions Quaternion RealInnerProductSpace

namespace TauCeti

noncomputable section

section QuatInner

variable {ι : Type*} [Fintype ι]

/-- The quaternionic Hermitian inner product
$\langle x, y \rangle_{\mathbb{H}} = \sum_i \overline{x_i} y_i$ on `PiLp 2 (fun _ : ι ↦ ℍ)`,
sesquilinear with conjugate-linear first argument and right $\mathbb{H}$-linear second argument. -/
def quatInner (x y : PiLp 2 fun _ : ι ↦ ℍ) : ℍ :=
  ∑ i, star (x i) * y i

/-- Unfolding formula for `quatInner`. -/
theorem quatInner_def (x y : PiLp 2 fun _ : ι ↦ ℍ) :
    quatInner x y = ∑ i, star (x i) * y i := by
  rfl

/-- `quatInner` vanishes when its first argument is zero. -/
@[simp, grind =]
theorem quatInner_zero_left (y : PiLp 2 fun _ : ι ↦ ℍ) :
    quatInner 0 y = 0 := by simp [quatInner]

/-- `quatInner` vanishes when its second argument is zero. -/
@[simp, grind =]
theorem quatInner_zero_right (x : PiLp 2 fun _ : ι ↦ ℍ) :
    quatInner x 0 = 0 := by simp [quatInner]

/-- Additivity of `quatInner` in its first argument. -/
theorem quatInner_add_left (x₁ x₂ y : PiLp 2 fun _ : ι ↦ ℍ) :
    quatInner (x₁ + x₂) y = quatInner x₁ y + quatInner x₂ y := by
  simp [quatInner, add_mul, Finset.sum_add_distrib]

/-- Additivity of `quatInner` in its second argument. -/
theorem quatInner_add_right (x y₁ y₂ : PiLp 2 fun _ : ι ↦ ℍ) :
    quatInner x (y₁ + y₂) = quatInner x y₁ + quatInner x y₂ := by
  simp [quatInner, mul_add, Finset.sum_add_distrib]

/-- Conjugate symmetry of `quatInner`: `star (quatInner x y) = quatInner y x`. -/
@[simp, grind =]
theorem star_quatInner (x y : PiLp 2 fun _ : ι ↦ ℍ) :
    star (quatInner x y) = quatInner y x := by simp [quatInner, star_sum, star_mul]

/-- Right `ℍ`-linearity of `quatInner` in its second argument. -/
@[simp, grind =]
theorem quatInner_op_smul_right (x y : PiLp 2 fun _ : ι ↦ ℍ) (q : ℍ) :
    quatInner x (y <• q) = quatInner x y * q := by simp [quatInner, Finset.sum_mul, mul_assoc]

/-- Right conjugate-`ℍ`-linearity of `quatInner` in its first argument. -/
@[simp, grind =]
theorem quatInner_op_smul_left (x y : PiLp 2 fun _ : ι ↦ ℍ) (p : ℍ) :
    quatInner (x <• p) y = star p * quatInner x y := by simp [quatInner, Finset.mul_sum, mul_assoc]

/-- Evaluating `quatInner` on `(x, x)` recovers `‖x‖ ^ 2` as a real quaternion. -/
@[simp, grind =]
theorem quatInner_self (x : PiLp 2 fun _ : ι ↦ ℍ) :
    quatInner x x = ((‖x‖ ^ 2 : ℝ) : ℍ) := by
  simpa [quatInner, dotProduct] using star_dotProduct_self_ofLp x

/-- The norm of `quatInner x x` equals `‖x‖ ^ 2`. -/
@[grind =]
theorem norm_quatInner_self (x : PiLp 2 fun _ : ι ↦ ℍ) :
    ‖quatInner x x‖ = ‖x‖ ^ 2 := by
  rw [quatInner_self, Quaternion.norm_coe, Real.norm_of_nonneg (sq_nonneg ‖x‖)]

/-- The real part of `quatInner x y` equals the Euclidean real inner product `⟪x, y⟫`. -/
@[simp, grind =]
theorem re_quatInner (x y : PiLp 2 fun _ : ι ↦ ℍ) :
    (quatInner x y).re = ⟪x, y⟫ := by
  have hsum : (quatInner x y).re = ∑ i : ι, (star (x i) * y i).re :=
    map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ)) _ _
  rw [hsum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Quaternion.inner_def]

/-- The quaternionic Hermitian inner product is jointly continuous. -/
@[fun_prop]
theorem continuous_quatInner :
    Continuous fun p : (PiLp 2 fun _ : ι ↦ ℍ) × (PiLp 2 fun _ : ι ↦ ℍ) ↦
      quatInner p.1 p.2 := by
  have hdot : (fun p : (PiLp 2 fun _ : ι ↦ ℍ) × (PiLp 2 fun _ : ι ↦ ℍ) ↦ quatInner p.1 p.2) =
      fun p ↦ star (WithLp.ofLp p.1) ⬝ᵥ WithLp.ofLp p.2 := rfl
  rw [hdot]
  exact (((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℍ)).comp continuous_fst).star).dotProduct
    ((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℍ)).comp continuous_snd)

/-- `Sp(ι)`-invariance of `quatInner` under `quaternionUnitaryIsometry`. -/
@[grind =]
theorem quatInner_quaternionUnitaryIsometry [DecidableEq ι]
    (A : unitary (Matrix ι ι ℍ)) (x y : PiLp 2 fun _ : ι ↦ ℍ) :
    quatInner (quaternionUnitaryIsometry ι A x) (quaternionUnitaryIsometry ι A y) =
      quatInner x y := by
  have hdot : ∀ u v : PiLp 2 fun _ : ι ↦ ℍ,
      quatInner u v = star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp v := fun _ _ ↦ rfl
  rw [hdot, hdot, quaternionUnitaryIsometry_apply, quaternionUnitaryIsometry_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose, A.2.1, Matrix.vecMul_one]

private lemma re_mul_star_assoc (a b c d : ℍ) :
    ((a * star b) * star (c * star d)).re = ((star c * a) * (star b * d)).re := by
  have hcyc : ∀ x y : ℍ, (x * y).re = (y * x).re := fun x y ↦ by
    simpa [Quaternion.inner_def, star_star] using (real_inner_comm (star y) x)
  calc
    ((a * star b) * star (c * star d)).re
        = (a * (star b * (d * star c))).re := by simp [star_mul, mul_assoc]
    _ = ((star b * (d * star c)) * a).re := hcyc a _
    _ = ((star b * d) * (star c * a)).re := by simp [mul_assoc]
    _ = ((star c * a) * (star b * d)).re := hcyc _ _

/-- **Hilbert–Schmidt identity on unit quaternionic vectors**: for unit vectors `u` and `v` in
`PiLp 2 (fun _ : ι ↦ ℍ)`, the squared Frobenius distance between the rank-one matrices
`u u*` and `v v*` equals `2 * (1 - ‖quatInner u v‖ ^ 2)`. -/
theorem sum_norm_sq_mul_star_sub_of_norm_eq_one {u v : PiLp 2 fun _ : ι ↦ ℍ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∑ i : ι, ∑ j : ι, ‖u i * star (u j) - v i * star (v j)‖ ^ 2 =
      2 * (1 - ‖quatInner u v‖ ^ 2) := by
  have hdiag : ∀ w : PiLp 2 fun _ : ι ↦ ℍ, ‖w‖ = 1 →
      ∑ i : ι, ∑ j : ι, ‖w i * star (w j)‖ ^ 2 = 1 := fun w hw ↦ by
    have hsum : ∑ i : ι, ‖w i‖ ^ 2 = 1 := by
      simpa [hw] using (PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ ℍ) w).symm
    simp_rw [norm_mul, Quaternion.norm_star, mul_pow, ← Finset.sum_mul_sum, hsum, mul_one]
  have hcross : ∑ i : ι, ∑ j : ι, ⟪u i * star (u j), v i * star (v j)⟫ = ‖quatInner u v‖ ^ 2 := by
    calc
      ∑ i : ι, ∑ j : ι, ⟪u i * star (u j), v i * star (v j)⟫
          = ∑ i : ι, ∑ j : ι, ((star (v i) * u i) * (star (u j) * v j)).re :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [Quaternion.inner_def, re_mul_star_assoc]
      _ = ((∑ i : ι, star (v i) * u i) * ∑ j : ι, star (u j) * v j).re := by
            simp_rw [Finset.sum_mul, Finset.mul_sum,
              ← QuaternionAlgebra.reₗ_apply (-1 : ℝ) (0 : ℝ) (-1 : ℝ), map_sum]
      _ = (star (quatInner u v) * quatInner u v).re := by
            rw [star_quatInner, quatInner_def, quatInner_def]
      _ = ‖quatInner u v‖ ^ 2 := by
            rw [Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq]
  simp_rw [norm_sub_sq_real, sub_add_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hdiag u hu, hdiag v hv, hcross]
  ring

/-- **Quaternionic Cauchy–Schwarz on unit vectors**: if `‖u‖ = 1` and `‖v‖ = 1`, then
`‖quatInner u v‖ ≤ 1`. -/
theorem norm_quatInner_le_one_of_norm_eq_one {u v : PiLp 2 fun _ : ι ↦ ℍ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖quatInner u v‖ ≤ 1 := by
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι, ‖u i * star (u j) - v i * star (v j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sum_norm_sq_mul_star_sub_of_norm_eq_one hu hv] at hnonneg
  nlinarith [norm_nonneg (quatInner u v)]

/-- **Quaternionic Cauchy–Schwarz inequality**: for all `x y : PiLp 2 (fun _ : ι ↦ ℍ)`,
`‖quatInner x y‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_quatInner_le (x y : PiLp 2 fun _ : ι ↦ ℍ) :
    ‖quatInner x y‖ ≤ ‖x‖ * ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hu : ‖x <• ((‖x‖⁻¹ : ℝ) : ℍ)‖ = 1 := by
    rw [norm_smul, norm_op, Quaternion.norm_coe, Real.norm_of_nonneg (inv_nonneg.2 hnx.le),
      inv_mul_cancel₀ hnx.ne']
  have hv : ‖y <• ((‖y‖⁻¹ : ℝ) : ℍ)‖ = 1 := by
    rw [norm_smul, norm_op, Quaternion.norm_coe, Real.norm_of_nonneg (inv_nonneg.2 hny.le),
      inv_mul_cancel₀ hny.ne']
  have huv := norm_quatInner_le_one_of_norm_eq_one hu hv
  rw [quatInner_op_smul_left, quatInner_op_smul_right, Quaternion.star_coe, norm_mul, norm_mul,
    Quaternion.norm_coe, Quaternion.norm_coe, Real.norm_of_nonneg (inv_nonneg.2 hnx.le),
    Real.norm_of_nonneg (inv_nonneg.2 hny.le)] at huv
  calc
    ‖quatInner x y‖ = ‖x‖ * (‖x‖⁻¹ * (‖quatInner x y‖ * ‖y‖⁻¹)) * ‖y‖ := by
      field_simp [hnx.ne', hny.ne']
    _ ≤ ‖x‖ * 1 * ‖y‖ := by gcongr
    _ = ‖x‖ * ‖y‖ := by ring

end QuatInner

/-- The **quaternionic Hermitian projector locus** in `Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ`:
the set of self-adjoint idempotent quaternionic matrices of trace one. -/
def quaternionicProjectorLocus (n : ℕ) : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) :=
  { A | IsStarProjection A ∧ A.trace = 1 }

/-- Membership in `quaternionicProjectorLocus n` is equivalent to being a trace-one star
projection. -/
@[simp, grind =]
theorem mem_quaternionicProjectorLocus_iff {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ} :
    A ∈ quaternionicProjectorLocus n ↔ IsStarProjection A ∧ A.trace = 1 :=
  Iff.rfl

/-- The quaternionic Hermitian projector locus is closed in
`Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ`. -/
theorem isClosed_quaternionicProjectorLocus (n : ℕ) :
    IsClosed (quaternionicProjectorLocus n) := by
  have h : quaternionicProjectorLocus n =
      {A | A * A = A} ∩ {A | star A = A} ∩ {A | A.trace = 1} := by
    ext A : 1
    simp [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint, and_assoc]
  rw [h]
  exact ((isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id).inter
    (isClosed_eq continuous_star continuous_id)).inter
    (isClosed_eq continuous_id.matrix_trace continuous_const)

/-- The zero matrix does not belong to `quaternionicProjectorLocus n` because its trace vanishes. -/
theorem zero_notMem_quaternionicProjectorLocus (n : ℕ) :
    (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) ∉ quaternionicProjectorLocus n := by
  simp [mem_quaternionicProjectorLocus_iff]

/-- For `n + 1 ≥ 1`, the `(n + 2) × (n + 2)` identity matrix does not belong to
`quaternionicProjectorLocus (n + 1)` because its trace is `n + 2 ≠ 1`. -/
theorem one_notMem_quaternionicProjectorLocus_succ (n : ℕ) :
    (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℍ) ∉ quaternionicProjectorLocus (n + 1) := by
  rw [mem_quaternionicProjectorLocus_iff, not_and]
  intro _ htr
  have h1 : ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℍ)).trace = ((n + 2 : ℕ) : ℍ) := by
    simp [Matrix.trace]
  have hre := congrArg QuaternionAlgebra.re (h1.symm.trans htr)
  simp only [Quaternion.re_natCast, Quaternion.re_one] at hre
  norm_cast at hre
  omega

namespace QuaternionicProjectiveSpace

variable {n : ℕ}

/-- **Sharp equality in quaternionic Cauchy–Schwarz on `S⁴ⁿ⁺³`**: two unit vectors `u` and `v` in
`PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ)` satisfy `‖quatInner u.1 v.1‖ = 1` if and only if they define
the same point of `QuaternionicProjectiveSpace n`. -/
theorem norm_quatInner_eq_one_iff
    (u v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    ‖quatInner u.1 v.1‖ = 1 ↔ mk n u = mk n v := by
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  constructor
  · intro hnorm
    have hsum : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ‖u.1 i * star (u.1 j) - v.1 i * star (v.1 j)‖ ^ 2 = 0 := by
      rw [sum_norm_sq_mul_star_sub_of_norm_eq_one hu hv, hnorm]; ring
    have hentry : ∀ i j : Fin (n + 1), u.1 i * star (u.1 j) = v.1 i * star (v.1 j) := fun i j ↦ by
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).1 hsum i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hrow j
        (Finset.mem_univ j)
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hij))
    have hq_norm : ‖quatInner v.1 u.1‖ = 1 := by
      rw [← Quaternion.norm_star, star_quatInner]; exact hnorm
    refine (mk_eq_mk_iff n u v).2
      ⟨⟨quatInner v.1 u.1, mem_sphere_zero_iff_norm.2 hq_norm⟩, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
    simp only [Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul, unop_op, quatInner_def]
    have hself : (∑ j : Fin (n + 1), star (u.1 j) * u.1 j) = 1 := by
      rw [← quatInner_def, quatInner_self, hu, one_pow, Quaternion.coe_one]
    calc
      v.1 i * ∑ j : Fin (n + 1), star (v.1 j) * u.1 j
          = ∑ j : Fin (n + 1), (v.1 i * star (v.1 j)) * u.1 j := by simp [Finset.mul_sum, mul_assoc]
      _ = ∑ j : Fin (n + 1), (u.1 i * star (u.1 j)) * u.1 j := by simp_rw [hentry]
      _ = u.1 i * ∑ j : Fin (n + 1), star (u.1 j) * u.1 j := by simp [Finset.mul_sum, mul_assoc]
      _ = u.1 i := by rw [hself, mul_one]
  · rw [mk_eq_mk_iff]
    rintro ⟨q, rfl⟩
    have hcoe : (v <• q).1 = v.1 <• (q : ℍ) := rfl
    rw [hcoe, quatInner_op_smul_left, norm_mul, Quaternion.norm_star,
      mem_sphere_zero_iff_norm.1 q.2, one_mul, norm_quatInner_self, hv, one_pow]

/-- Right-multiplying a unit vector on `S⁴ⁿ⁺³` by a unit quaternion leaves its rank-one
Hermitian matrix `v v*` invariant. -/
theorem matrix_mul_star_op_smul (q : sphere (0 : ℍ) 1)
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    (Matrix.of fun i j ↦ (v <• q).1 i * star ((v <• q).1 j)) =
      Matrix.of fun i j ↦ v.1 i * star (v.1 j) := by
  have hq : (q : ℍ) * star (q : ℍ) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      mem_sphere_zero_iff_norm.1 q.2, mul_one, Quaternion.coe_one]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.of_apply, Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul,
    unop_op, star_mul]
  calc
    v.1 i * (q : ℍ) * (star (q : ℍ) * star (v.1 j))
        = v.1 i * ((q : ℍ) * star (q : ℍ)) * star (v.1 j) := by noncomm_ring
    _ = v.1 i * star (v.1 j) := by rw [hq, mul_one]

/-- The **rank-one quaternionic Hermitian projector** `P([v]) = v v*` sending a projective point
`p : QuaternionicProjectiveSpace n` to the `(n + 1) × (n + 1)` matrix with `(i, j)`-entry
`vᵢ * star vⱼ` for any unit representative `v` of `p`. -/
def hermitianProjector :
    QuaternionicProjectiveSpace n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ :=
  QuaternionicProjectiveSpace.lift n (fun v ↦ Matrix.of fun i j ↦ v.1 i * star (v.1 j))
    matrix_mul_star_op_smul

/-- Unfolding formula for `hermitianProjector` via `QuaternionicProjectiveSpace.lift`. -/
theorem hermitianProjector_def (p : QuaternionicProjectiveSpace n) :
    hermitianProjector p =
      QuaternionicProjectiveSpace.lift n (fun v ↦ Matrix.of fun i j ↦ v.1 i * star (v.1 j))
        matrix_mul_star_op_smul p := by
  rfl

/-- On a unit representative `v`, `hermitianProjector (mk n v)` has `(i, j)`-entry
`v.1 i * star (v.1 j)`. -/
@[simp, grind =]
theorem hermitianProjector_mk (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    hermitianProjector (mk n v) = Matrix.of fun i j ↦ v.1 i * star (v.1 j) :=
  QuaternionicProjectiveSpace.lift_mk n _ _ v

/-- Every rank-one quaternionic Hermitian projector is self-adjoint. -/
theorem isSelfAdjoint_hermitianProjector (p : QuaternionicProjectiveSpace n) :
    IsSelfAdjoint (hermitianProjector p) := by
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h v =>
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    exact Matrix.ext fun i j ↦ by simp [star_mul]

/-- Every rank-one quaternionic Hermitian projector is idempotent. -/
theorem isIdempotentElem_hermitianProjector (p : QuaternionicProjectiveSpace n) :
    IsIdempotentElem (hermitianProjector p) := by
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h v =>
    have hself : (∑ k : Fin (n + 1), star (v.1 k) * v.1 k) = 1 := by
      rw [← quatInner_def, quatInner_self, mem_sphere_zero_iff_norm.1 v.2, one_pow,
        Quaternion.coe_one]
    rw [IsIdempotentElem]
    refine Matrix.ext fun i j ↦ ?_
    simp only [hermitianProjector_mk, Matrix.mul_apply, Matrix.of_apply]
    calc
      ∑ k : Fin (n + 1), (v.1 i * star (v.1 k)) * (v.1 k * star (v.1 j))
          = v.1 i * (∑ k : Fin (n + 1), star (v.1 k) * v.1 k) * star (v.1 j) := by
            simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = v.1 i * star (v.1 j) := by rw [hself, mul_one]

/-- Every rank-one quaternionic Hermitian projector is a star projection. -/
theorem isStarProjection_hermitianProjector (p : QuaternionicProjectiveSpace n) :
    IsStarProjection (hermitianProjector p) :=
  ⟨isIdempotentElem_hermitianProjector p, isSelfAdjoint_hermitianProjector p⟩

/-- Every rank-one quaternionic Hermitian projector has trace `1`. -/
@[simp, grind =]
theorem trace_hermitianProjector (p : QuaternionicProjectiveSpace n) :
    (hermitianProjector p).trace = 1 := by
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h v =>
    have hsq : ∑ i : Fin (n + 1), ‖v.1 i‖ ^ 2 = 1 := by
      simpa [mem_sphere_zero_iff_norm.1 v.2] using
        (PiLp.norm_sq_eq_of_L2 (fun _ : Fin (n + 1) ↦ ℍ) v.1).symm
    simp only [hermitianProjector_mk, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
      Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
    rw [← Quaternion.algebraMap_def, ← map_sum, Quaternion.algebraMap_def, hsq, Quaternion.coe_one]

/-- Every rank-one quaternionic Hermitian projector has unit Frobenius norm. -/
theorem sum_norm_sq_hermitianProjector (p : QuaternionicProjectiveSpace n) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖hermitianProjector p i j‖ ^ 2 = 1 := by
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h v =>
    have hsq : ∑ i : Fin (n + 1), ‖v.1 i‖ ^ 2 = 1 := by
      simpa [mem_sphere_zero_iff_norm.1 v.2] using
        (PiLp.norm_sq_eq_of_L2 (fun _ : Fin (n + 1) ↦ ℍ) v.1).symm
    simp_rw [hermitianProjector_mk, Matrix.of_apply, norm_mul, Quaternion.norm_star, mul_pow,
      ← Finset.sum_mul_sum, hsq, mul_one]

/-- The Hermitian projector of `[v]` fixes its representative `v`. -/
@[grind =]
theorem hermitianProjector_mulVec_mk_self
    (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    (hermitianProjector (mk n v)).mulVec (WithLp.ofLp v.1) = WithLp.ofLp v.1 := by
  have hself : (∑ j : Fin (n + 1), star (v.1 j) * v.1 j) = 1 := by
    rw [← quatInner_def, quatInner_self, mem_sphere_zero_iff_norm.1 v.2, one_pow,
      Quaternion.coe_one]
  funext i
  simp only [hermitianProjector_mk, Matrix.mulVec, dotProduct, Matrix.of_apply]
  calc
    ∑ j : Fin (n + 1), v.1 i * star (v.1 j) * v.1 j
        = v.1 i * ∑ j : Fin (n + 1), star (v.1 j) * v.1 j := by simp [Finset.mul_sum, mul_assoc]
    _ = v.1 i := by rw [hself, mul_one]

/-- **`Sp(n + 1)`-equivariance of the Hermitian projector**: acting by a quaternionic unitary matrix
`A` on `HPⁿ` conjugates its Hermitian projector by `A.1`. -/
@[simp, grind =]
theorem hermitianProjector_smul
    (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)) (p : QuaternionicProjectiveSpace n) :
    hermitianProjector (A • p) = A.1 * hermitianProjector p * star A.1 := by
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h v =>
    refine Matrix.ext fun i j ↦ ?_
    simp only [smul_mk, hermitianProjector_mk, coe_quaternionUnitary_smul_sphere,
      quaternionUnitaryIsometry_apply, WithLp.ofLp_toLp, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]

/-- The `k`-th diagonal entry of `hermitianProjector (mk n v)` is the nonnegative real quaternion
`‖v.1 k‖ ^ 2`. -/
theorem hermitianProjector_mk_diag (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)
    (k : Fin (n + 1)) :
    hermitianProjector (mk n v) k k = ((‖v.1 k‖ ^ 2 : ℝ) : ℍ) := by
  rw [hermitianProjector_mk, Matrix.of_apply, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self, sq]

/-- Membership in `affineOpen k` is characterized by nonvanishing of the `k`-th diagonal entry of
`hermitianProjector`. -/
theorem mem_affineOpen_iff_hermitianProjector_ne_zero (k : Fin (n + 1))
    (p : QuaternionicProjectiveSpace n) :
    p ∈ affineOpen k ↔ hermitianProjector p k k ≠ 0 := by
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h v =>
    rw [mk_mem_affineOpen_iff, hermitianProjector_mk_diag]
    refine not_congr ?_
    conv_rhs => rw [← Quaternion.coe_zero, Quaternion.coe_inj, sq_eq_zero_iff, norm_eq_zero]

/-- **Inhomogeneous ratio recovery**: the right homogeneous ratio `ratio k j p` is read directly
off the `k`-th column of `hermitianProjector p` as `P j k * (P k k)⁻¹`, including outside the chart
domain where both sides vanish. -/
theorem ratio_eq_hermitianProjector_mul_inv (k j : Fin (n + 1))
    (p : QuaternionicProjectiveSpace n) :
    ratio k j p = hermitianProjector p j k * (hermitianProjector p k k)⁻¹ := by
  induction p using QuaternionicProjectiveSpace.inductionOn with
  | h v =>
    simp only [ratio_mk, hermitianProjector_mk, Matrix.of_apply]
    rcases eq_or_ne (v.1 k) 0 with hk | hk
    · simp [hk]
    · rw [_root_.mul_inv_rev]
      calc
        v.1 j * (v.1 k)⁻¹ = v.1 j * (star (v.1 k) * (star (v.1 k))⁻¹) * (v.1 k)⁻¹ := by
          rw [mul_inv_cancel₀ (star_ne_zero.2 hk), mul_one]
        _ = v.1 j * star (v.1 k) * ((star (v.1 k))⁻¹ * (v.1 k)⁻¹) := by simp [mul_assoc]

/-- **Standard affine chart recovery**: the `k`-th affine chart evaluates at `p` by dividing the
off-diagonal entries of column `k` of `hermitianProjector p` on the right by `P k k`. -/
theorem affineChart_eq_hermitianProjector_mul_inv (k : Fin (n + 1))
    (p : QuaternionicProjectiveSpace n) :
    affineChart k p =
      fun j ↦ hermitianProjector p (k.succAbove j) k * (hermitianProjector p k k)⁻¹ :=
  funext fun j ↦ (affineChart_apply k p j).trans (ratio_eq_hermitianProjector_mul_inv k _ p)

/-- Every Hermitian projector lies in `quaternionicProjectorLocus n`. -/
theorem hermitianProjector_mem_quaternionicProjectorLocus (p : QuaternionicProjectiveSpace n) :
    hermitianProjector p ∈ quaternionicProjectorLocus n :=
  ⟨isStarProjection_hermitianProjector p, trace_hermitianProjector p⟩

/-- `quaternionicProjectorLocus n` is nonempty (witnessed by `hermitianProjector (basePoint n)`). -/
theorem quaternionicProjectorLocus_nonempty (n : ℕ) :
    (quaternionicProjectorLocus n).Nonempty :=
  ⟨hermitianProjector (basePoint n), hermitianProjector_mem_quaternionicProjectorLocus _⟩

/-- The Hermitian projector map is continuous on `QuaternionicProjectiveSpace n`. -/
@[fun_prop]
theorem continuous_hermitianProjector :
    Continuous (hermitianProjector (n := n)) := by
  rw [(isOpenQuotientMap_mk n).isQuotientMap.continuous_iff]
  have hcomp : hermitianProjector (n := n) ∘ mk n =
      fun v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ↦
        Matrix.of fun i j ↦ v.1 i * star (v.1 j) := funext hermitianProjector_mk
  rw [hcomp]
  exact continuous_matrix fun i j ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℍ) i).comp continuous_subtype_val).mul
      (((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℍ) j).comp continuous_subtype_val).star)

/-- The Hermitian projector map is injective on `QuaternionicProjectiveSpace n`. -/
theorem hermitianProjector_injective :
    Function.Injective (hermitianProjector (n := n)) := by
  intro x y hxy
  induction x using QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using QuaternionicProjectiveSpace.inductionOn with | h v =>
  have hdiff : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ‖u.1 i * star (u.1 j) - v.1 i * star (v.1 j)‖ ^ 2 = 0 := by
    have hentry : ∀ i j, u.1 i * star (u.1 j) = v.1 i * star (v.1 j) := fun i j ↦ by
      simpa using congrFun (congrFun hxy i) j
    simp [hentry]
  rw [sum_norm_sq_mul_star_sub_of_norm_eq_one (mem_sphere_zero_iff_norm.1 u.2)
    (mem_sphere_zero_iff_norm.1 v.2)] at hdiff
  exact (norm_quatInner_eq_one_iff u v).1 (by nlinarith [norm_nonneg (quatInner u.1 v.1)])

/-- **Closed embedding of `HPⁿ`**: `hermitianProjector` is a topological closed embedding of
`QuaternionicProjectiveSpace n` into `Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ`. -/
theorem isClosedEmbedding_hermitianProjector :
    IsClosedEmbedding (hermitianProjector (n := n)) :=
  continuous_hermitianProjector.isClosedEmbedding hermitianProjector_injective

private lemma eq_zero_of_isStarProjection_of_trace_re_eq_zero
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ} (hA : IsStarProjection A)
    (htr : A.trace.re = 0) : A = 0 := by
  have hdiag : ∀ i : Fin (n + 1), (A i i).re = ∑ k : Fin (n + 1), ‖A i k‖ ^ 2 := fun i ↦ by
    have hmul : A i i = ∑ k : Fin (n + 1), A i k * star (A i k) := by
      conv_lhs => rw [← hA.isIdempotentElem.eq]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (A i k * ·) (Eq.symm ?_)
      simpa [Matrix.star_eq_conjTranspose] using congrFun (congrFun hA.isSelfAdjoint.star_eq k) i
    rw [hmul, ← QuaternionAlgebra.reₗ_apply (-1 : ℝ) (0 : ℝ) (-1 : ℝ), map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [QuaternionAlgebra.reₗ_apply, Quaternion.self_mul_star, Quaternion.re_coe,
        Quaternion.normSq_eq_norm_mul_self, sq]
  have hsum : ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), ‖A i k‖ ^ 2 = 0 := by
    have hre : A.trace.re = ∑ i : Fin (n + 1), (A i i).re := by
      rw [Matrix.trace, ← QuaternionAlgebra.reₗ_apply (-1 : ℝ) (0 : ℝ) (-1 : ℝ), map_sum]
      simp [Matrix.diag]
    rw [hre] at htr
    simpa [hdiag] using htr
  refine Matrix.ext fun i k ↦ norm_eq_zero.1 (sq_eq_zero_iff.1 ?_)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).1 hsum i (Finset.mem_univ i)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hi k (Finset.mem_univ k)

/-- **Surjectivity onto the projector locus**: the range of `hermitianProjector` is precisely the
trace-one star-projection locus `quaternionicProjectorLocus n`. -/
theorem range_hermitianProjector :
    Set.range (hermitianProjector (n := n)) = quaternionicProjectorLocus n := by
  refine Set.Subset.antisymm
    (Set.range_subset_iff.2 hermitianProjector_mem_quaternionicProjectorLocus) fun A hA ↦ ?_
  obtain ⟨hP, htr⟩ := hA
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (htr ▸ one_ne_zero : A.trace ≠ 0)
  have hkk_eq : A k k = ∑ j : Fin (n + 1), star (A j k) * A j k := by
    conv_lhs => rw [← hP.isIdempotentElem.eq]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * A j k) (Eq.symm ?_)
    simpa [Matrix.star_eq_conjTranspose] using congrFun (congrFun hP.isSelfAdjoint.star_eq k) j
  let w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ := WithLp.toLp 2 fun j ↦ A j k
  have hkk_norm : A k k = ((‖w‖ ^ 2 : ℝ) : ℍ) := by
    rw [hkk_eq, ← quatInner_def w w, quatInner_self]
  have hw_pos : 0 < ‖w‖ := by
    by_contra! hw0
    exact hk (by simp [hkk_norm, le_antisymm hw0 (norm_nonneg w)])
  let u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 :=
    ⟨w <• ((‖w‖⁻¹ : ℝ) : ℍ), mem_sphere_zero_iff_norm.2 <| by
      rw [norm_smul, norm_op, Quaternion.norm_coe, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le),
        inv_mul_cancel₀ hw_pos.ne']⟩
  have hu_apply : ∀ j : Fin (n + 1), u.1 j = (‖w‖⁻¹ : ℝ) • A j k := fun j ↦ by
    change A j k * ((‖w‖⁻¹ : ℝ) : ℍ) = (‖w‖⁻¹ : ℝ) • A j k
    rw [← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]
  let P := hermitianProjector (mk n u)
  have hAP : A * P = P := Matrix.ext fun i j ↦ by
    simp only [P, hermitianProjector_mk, Matrix.mul_apply, Matrix.of_apply, hu_apply,
      QuaternionAlgebra.star_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      ← Finset.smul_sum]
    have hcol : ∑ r : Fin (n + 1), A i r * A r k = A i k := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hP.isIdempotentElem.eq i) k
    have hsum_assoc : ∑ r : Fin (n + 1), A i r * (A r k * star (A j k)) =
        (∑ r : Fin (n + 1), A i r * A r k) * star (A j k) := by simp [Finset.sum_mul, mul_assoc]
    rw [hsum_assoc, hcol]
  have hsub_proj : IsStarProjection (A - P) :=
    (isStarProjection_hermitianProjector (mk n u)).sub_of_mul_eq_right hP hAP
  have hsub_tr : (A - P).trace.re = 0 := by
    rw [Matrix.trace_sub, htr, trace_hermitianProjector, sub_self, Quaternion.re_zero]
  exact ⟨mk n u, (sub_eq_zero.1
    (eq_zero_of_isStarProjection_of_trace_re_eq_zero hsub_proj hsub_tr)).symm⟩

variable (n) in
/-- **Projector homeomorphism**: `hermitianProjector` restricts in codomain to a homeomorphism from
`QuaternionicProjectiveSpace n` onto `quaternionicProjectorLocus n`. -/
def projectorHomeomorphLocus :
    QuaternionicProjectiveSpace n ≃ₜ quaternionicProjectorLocus n :=
  isClosedEmbedding_hermitianProjector.toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_hermitianProjector)

/-- Coercing `projectorHomeomorphLocus n p` to `Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ` yields
`hermitianProjector p`. -/
@[simp, grind =]
theorem projectorHomeomorphLocus_apply (p : QuaternionicProjectiveSpace n) :
    (projectorHomeomorphLocus n p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) =
      hermitianProjector p := by
  rfl

/-- Applying `hermitianProjector` to `(projectorHomeomorphLocus n).symm A` recovers `A.1`. -/
@[simp, grind =]
theorem hermitianProjector_projectorHomeomorphLocus_symm
    (A : quaternionicProjectorLocus n) :
    hermitianProjector ((projectorHomeomorphLocus n).symm A) = A.1 := by
  have h := congrArg Subtype.val ((projectorHomeomorphLocus n).apply_symm_apply A)
  rwa [projectorHomeomorphLocus_apply] at h

/-- Applying `(projectorHomeomorphLocus n).symm` to the projector of `p` recovers `p`. -/
@[simp, grind =]
theorem projectorHomeomorphLocus_symm_hermitianProjector (p : QuaternionicProjectiveSpace n) :
    (projectorHomeomorphLocus n).symm
      ⟨hermitianProjector p, hermitianProjector_mem_quaternionicProjectorLocus p⟩ = p :=
  (projectorHomeomorphLocus n).symm_apply_apply p

end QuaternionicProjectiveSpace

/-- The quaternionic Hermitian projector locus is compact, as the continuous image of compact
`QuaternionicProjectiveSpace n`. -/
theorem isCompact_quaternionicProjectorLocus (n : ℕ) :
    IsCompact (quaternionicProjectorLocus n) :=
  QuaternionicProjectiveSpace.range_hermitianProjector (n := n) ▸
    isCompact_range QuaternionicProjectiveSpace.continuous_hermitianProjector

end
end TauCeti
