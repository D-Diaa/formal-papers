module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positive Hermitian Jordan Triples, Tripotent Frames, and Classical Instances

This module formalizes positive Hermitian Jordan triples `Complex.HermitianJordanTriple` on complex
inner product spaces, together with their box operators `boxOp`, quadratic representations `quadOp`,
Bergman operators `bergmanOp`, unit tripotents `IsUnitTripotent`, and box-orthogonality
`IsBoxOrthogonal`. We establish Hermitian self-adjointness, the positive-semidefinite Cauchy-Schwarz
inequality, kernel and diagonal anisotropy equivalences, Hilbert orthonormality and mixed-triple
vanishing for pairwise box-orthogonal unit tripotent frames, and instantiate the theory on complex
Hilbert balls `Complex.unitBallJordanTriple`, positively weighted `L²` products
`Complex.piLpJordanTriple`, and `2 × 2` complex matrices `Complex.matrixTwoJordanTriple`.

## Main declarations

* `Complex.HermitianJordanTriple`: positive Hermitian Jordan triple on `E` with `triple`,
  `triple_symm`, `jordan_triple_id`, `inner_triple_left`, `re_inner_triple_self_nonneg`, and
  `triple_self_eq_zero`.
* `Complex.HermitianJordanTriple.boxOp`, `Complex.HermitianJordanTriple.quadOp`,
  `Complex.HermitianJordanTriple.bergmanOp`, `Complex.HermitianJordanTriple.IsUnitTripotent`,
  `Complex.HermitianJordanTriple.IsBoxOrthogonal`: fundamental operators and tripotent predicates.
* `Complex.HermitianJordanTriple.norm_inner_triple_self_sq_le`,
  `Complex.HermitianJordanTriple.inner_triple_self_eq_zero_iff`,
  `Complex.HermitianJordanTriple.orthonormal_of_isUnitTripotent`,
  `Complex.HermitianJordanTriple.triple_unitTripotent_eq_zero_of_not_all_eq`,
  `Complex.HermitianJordanTriple.triple_sum_of_isUnitTripotent`: positivity and frame structure.
* `Complex.unitBallJordanTriple`, `Complex.piLpJordanTriple`, `Complex.matrixTwoJordanTriple`,
  `Complex.matrixTwoTripotent₀`, `Complex.matrixTwoTripotent₁`: classical Jordan triples and
  explicit tripotent witnesses.
-/

public section

open scoped Matrix

namespace Complex

/-! ### Positive Hermitian Jordan triples and fundamental operators -/

/-- A positive Hermitian Jordan triple on a complex inner product space `E`: a sesquilinear triple
product `{u, v, w}` (`triple`), complex-linear in `u` and `w` and conjugate-linear in `v`,
satisfying outer symmetry, the Jordan triple identity, Hermitian adjointness, nonnegativity of
diagonal box operators, and anisotropy. -/
@[ext]
structure HermitianJordanTriple (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- The Jordan triple product `{u, v, w}`, `ℂ`-linear in `u`, `w` and conjugate-linear in `v`. -/
  triple : E →ₗ[ℂ] E →ₗ⋆[ℂ] E →ₗ[ℂ] E
  /-- Outer symmetry `{u, v, w} = {w, v, u}`. -/
  triple_symm : ∀ u v w : E, triple u v w = triple w v u
  /-- The fundamental Jordan triple identity
  `[D(u, v), D(x, y)] = D({u, v, x}, y) - D(x, {v, u, y})`. -/
  jordan_triple_id : ∀ u v x y z : E,
    triple u v (triple x y z) =
      triple (triple u v x) y z - triple x (triple v u y) z + triple x y (triple u v z)
  /-- Hermitian adjointness `⟨{u, v, x}, y⟩ = ⟨x, {v, u, y}⟩` with respect to `inner ℂ`. -/
  inner_triple_left : ∀ u v x y : E, inner ℂ (triple u v x) y = inner ℂ x (triple v u y)
  /-- Nonnegativity of the diagonal box operator `0 ≤ Re ⟨x, {u, u, x}⟩`. -/
  re_inner_triple_self_nonneg : ∀ u x : E, 0 ≤ (inner ℂ x (triple u u x)).re
  /-- Anisotropy: `{u, u, u} = 0` implies `u = 0`. -/
  triple_self_eq_zero : ∀ u : E, triple u u u = 0 → u = 0

private def mkTripleMap {E : Type*} [AddCommMonoid E] [Module ℂ E] (f : E → E → E → E)
    (ha₁ : ∀ u₁ u₂ v w, f (u₁ + u₂) v w = f u₁ v w + f u₂ v w)
    (hs₁ : ∀ (c : ℂ) u v w, f (c • u) v w = c • f u v w)
    (ha₂ : ∀ u v₁ v₂ w, f u (v₁ + v₂) w = f u v₁ w + f u v₂ w)
    (hs₂ : ∀ (c : ℂ) u v w, f u (c • v) w = starRingEnd ℂ c • f u v w)
    (ha₃ : ∀ u v w₁ w₂, f u v (w₁ + w₂) = f u v w₁ + f u v w₂)
    (hs₃ : ∀ (c : ℂ) u v w, f u v (c • w) = c • f u v w) : E →ₗ[ℂ] E →ₗ⋆[ℂ] E →ₗ[ℂ] E where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ f u v w, map_add' := ha₃ u v, map_smul' := fun c w ↦ hs₃ c u v w }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ ha₂ u v₁ v₂ w
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ hs₂ c u v w }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ha₁ u₁ u₂ v w
  map_smul' c u := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ hs₁ c u v w

@[simp] private lemma mkTripleMap_apply {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (f : E → E → E → E) (ha₁ : ∀ u₁ u₂ v w, f (u₁ + u₂) v w = f u₁ v w + f u₂ v w)
    (hs₁ : ∀ (c : ℂ) u v w, f (c • u) v w = c • f u v w)
    (ha₂ : ∀ u v₁ v₂ w, f u (v₁ + v₂) w = f u v₁ w + f u v₂ w)
    (hs₂ : ∀ (c : ℂ) u v w, f u (c • v) w = starRingEnd ℂ c • f u v w)
    (ha₃ : ∀ u v w₁ w₂, f u v (w₁ + w₂) = f u v w₁ + f u v w₂)
    (hs₃ : ∀ (c : ℂ) u v w, f u v (c • w) = c • f u v w) (u v w : E) :
    mkTripleMap f ha₁ hs₁ ha₂ hs₂ ha₃ hs₃ u v w = f u v w := rfl

namespace HermitianJordanTriple

section OperatorsAndPredicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (J : HermitianJordanTriple E)

/-- Anisotropy characterization: `{u, u, u} = 0` if and only if `u = 0`. -/
@[simp] theorem triple_self_eq_zero_iff (u : E) : J.triple u u u = 0 ↔ u = 0 :=
  ⟨J.triple_self_eq_zero u, by rintro rfl; simp⟩

private lemma triple_sum_left {ι : Type*} (s : Finset ι) (f : ι → E) (v w : E) :
    J.triple (∑ i ∈ s, f i) v w = ∑ i ∈ s, J.triple (f i) v w := by
  simp only [map_sum, LinearMap.sum_apply]

private lemma triple_sum_mid {ι : Type*} (u : E) (s : Finset ι) (f : ι → E) (w : E) :
    J.triple u (∑ i ∈ s, f i) w = ∑ i ∈ s, J.triple u (f i) w := by
  simp only [map_sum, LinearMap.sum_apply]

/-- The complex-linear box operator `D(u, v) : E →ₗ[ℂ] E` sending `w ↦ {u, v, w}`. -/
def boxOp (u v : E) : E →ₗ[ℂ] E := J.triple u v

lemma boxOp_def (u v : E) : J.boxOp u v = J.triple u v := by rfl

@[simp, grind =] lemma boxOp_apply (u v w : E) : J.boxOp u v w = J.triple u v w := by rfl

@[simp] lemma boxOp_zero_left (v : E) : J.boxOp 0 v = 0 := by ext w; simp

@[simp] lemma boxOp_zero_right (u : E) : J.boxOp u 0 = 0 := by ext w; simp

/-- Operator form of the Jordan triple identity for box operators. -/
theorem commutator_boxOp (u v x y : E) :
    (J.boxOp u v).comp (J.boxOp x y) - (J.boxOp x y).comp (J.boxOp u v) =
      J.boxOp (J.triple u v x) y - J.boxOp x (J.triple v u y) := by
  ext z
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, boxOp_apply, J.jordan_triple_id u v x y z]
  abel

/-- The conjugate-linear quadratic representation `Q(u) : E →ₗ⋆[ℂ] E` sending
`v ↦ (2 : ℂ)⁻¹ • {u, v, u}`. -/
noncomputable def quadOp (u : E) : E →ₗ⋆[ℂ] E where
  toFun v := (2 : ℂ)⁻¹ • J.triple u v u
  map_add' v₁ v₂ := by rw [map_add, LinearMap.add_apply, smul_add]
  map_smul' c v := by rw [map_smulₛₗ, LinearMap.smul_apply, smul_comm]

lemma quadOp_def (u : E) : ⇑(J.quadOp u) = fun v ↦ (2 : ℂ)⁻¹ • J.triple u v u := by rfl

@[simp, grind =] lemma quadOp_apply (u v : E) : J.quadOp u v = (2 : ℂ)⁻¹ • J.triple u v u := by rfl

@[simp] lemma quadOp_zero : J.quadOp 0 = 0 := by ext v; simp

/-- Antilinear symmetry of the quadratic operator: `⟨Q(u) x, y⟩ = ⟨Q(u) y, x⟩`. -/
theorem inner_quadOp_left (u x y : E) : inner ℂ (J.quadOp u x) y = inner ℂ (J.quadOp u y) x := by
  have htriple : inner ℂ (J.triple u x u) y = inner ℂ (J.triple u y u) x := by
    calc inner ℂ (J.triple u x u) y = inner ℂ u (J.triple x u y) := J.inner_triple_left u x u y
      _ = inner ℂ u (J.triple y u x) := by rw [J.triple_symm x u y]
      _ = starRingEnd ℂ (inner ℂ (J.triple y u x) u) := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ (inner ℂ x (J.triple u y u)) := by rw [J.inner_triple_left y u x u]
      _ = inner ℂ (J.triple u y u) x := inner_conj_symm _ _
  simp only [quadOp_apply, inner_smul_left, htriple]

/-- The complex-linear Bergman operator `B(u, v) : E →ₗ[ℂ] E` sending
`z ↦ z - D(u, v) z + Q(u) (Q(v) z)`. -/
noncomputable def bergmanOp (u v : E) : E →ₗ[ℂ] E :=
  LinearMap.id - J.boxOp u v + (J.quadOp u).comp (J.quadOp v)

lemma bergmanOp_def (u v : E) :
    J.bergmanOp u v = LinearMap.id - J.boxOp u v + (J.quadOp u).comp (J.quadOp v) := by rfl

@[simp, grind =] lemma bergmanOp_apply (u v z : E) :
    J.bergmanOp u v z = z - J.boxOp u v z + J.quadOp u (J.quadOp v z) := by rfl

@[simp] lemma bergmanOp_zero_left (v : E) : J.bergmanOp 0 v = LinearMap.id := by ext z; simp

@[simp] lemma bergmanOp_zero_right (u : E) : J.bergmanOp u 0 = LinearMap.id := by ext z; simp

/-- Hermitian adjointness of the Bergman operator: `⟨B(u, v) x, y⟩ = ⟨x, B(v, u) y⟩`. -/
theorem inner_bergmanOp_left (u v x y : E) :
    inner ℂ (J.bergmanOp u v x) y = inner ℂ x (J.bergmanOp v u y) := by
  have hquad : inner ℂ (J.quadOp u (J.quadOp v x)) y = inner ℂ x (J.quadOp v (J.quadOp u y)) := by
    calc inner ℂ (J.quadOp u (J.quadOp v x)) y
        = inner ℂ (J.quadOp u y) (J.quadOp v x) := J.inner_quadOp_left u (J.quadOp v x) y
      _ = starRingEnd ℂ (inner ℂ (J.quadOp v x) (J.quadOp u y)) := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ (inner ℂ (J.quadOp v (J.quadOp u y)) x) := by
            rw [J.inner_quadOp_left v x (J.quadOp u y)]
      _ = inner ℂ x (J.quadOp v (J.quadOp u y)) := inner_conj_symm _ _
  have hexp (a b w : E) : J.bergmanOp a b w = w - J.triple a b w + J.quadOp a (J.quadOp b w) := by
    rw [bergmanOp_apply, boxOp_apply]
  simp only [hexp, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    J.inner_triple_left u v x y, hquad]

/-- An element `e : E` is a unit tripotent of `J` if `‖e‖ = 1` and `{e, e, e} = 2 • e`. -/
def IsUnitTripotent (e : E) : Prop := ‖e‖ = 1 ∧ J.triple e e e = (2 : ℂ) • e

lemma isUnitTripotent_def (e : E) :
    J.IsUnitTripotent e = (‖e‖ = 1 ∧ J.triple e e e = (2 : ℂ) • e) := by rfl

@[simp, grind =] lemma isUnitTripotent_iff {e : E} :
    J.IsUnitTripotent e ↔ ‖e‖ = 1 ∧ J.triple e e e = (2 : ℂ) • e := by rfl

/-- Every unit tripotent has unit norm. -/
theorem IsUnitTripotent.norm_eq_one {J : HermitianJordanTriple E} {e : E}
    (he : J.IsUnitTripotent e) : ‖e‖ = 1 := he.1

/-- Every unit tripotent satisfies `{e, e, e} = 2 • e`. -/
theorem IsUnitTripotent.triple_self {J : HermitianJordanTriple E} {e : E}
    (he : J.IsUnitTripotent e) : J.triple e e e = (2 : ℂ) • e := he.2

/-- Every unit tripotent is nonzero. -/
theorem IsUnitTripotent.ne_zero {J : HermitianJordanTriple E} {e : E}
    (he : J.IsUnitTripotent e) : e ≠ 0 := by rintro rfl; simpa using he.1

/-- A unit tripotent is fixed by its own quadratic operator: `Q(e) e = e`. -/
theorem IsUnitTripotent.quadOp_self {J : HermitianJordanTriple E} {e : E}
    (he : J.IsUnitTripotent e) : J.quadOp e e = e := by
  rw [quadOp_apply, he.triple_self, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Unit tripotents are closed under multiplication by unit-modulus complex scalars. -/
theorem IsUnitTripotent.smul_of_norm_eq_one {J : HermitianJordanTriple E} {e : E}
    (he : J.IsUnitTripotent e) {c : ℂ} (hc : ‖c‖ = 1) : J.IsUnitTripotent (c • e) := by
  refine ⟨by rw [norm_smul, hc, he.norm_eq_one, mul_one], ?_⟩
  have hconj : c * starRingEnd ℂ c = 1 := by rw [Complex.mul_conj', hc, Complex.ofReal_one, one_pow]
  simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, he.triple_self, smul_smul]; congr 1
  calc c * (starRingEnd ℂ c * c * 2) = 2 * (c * starRingEnd ℂ c) * c := by ring
    _ = 2 * c := by rw [hconj, mul_one]

/-- Ordered box-orthogonality `D(u, u) v = 0`, i.e., `{u, u, v} = 0`. -/
def IsBoxOrthogonal (u v : E) : Prop := J.triple u u v = 0

lemma isBoxOrthogonal_def (u v : E) : J.IsBoxOrthogonal u v = (J.triple u u v = 0) := by rfl

@[simp, grind =] lemma isBoxOrthogonal_iff {u v : E} :
    J.IsBoxOrthogonal u v ↔ J.triple u u v = 0 := by rfl

end OperatorsAndPredicates

/-! ### Positivity, Cauchy-Schwarz, kernel equivalence, and tripotent frames -/

section PositivityAndFrames

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (J : HermitianJordanTriple E)

/-- Every diagonal box operator `x ↦ {u, u, x}` is Hermitian self-adjoint. -/
theorem inner_triple_self_left (u x y : E) :
    inner ℂ (J.triple u u x) y = inner ℂ x (J.triple u u y) := J.inner_triple_left u u x y

/-- For all `u, x : E`, the diagonal inner product `⟨x, {u, u, x}⟩` has zero imaginary part. -/
@[simp] theorem im_inner_triple_self (u x : E) : (inner ℂ x (J.triple u u x)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm, J.inner_triple_self_left])

/-- Coercing `Re ⟨x, {u, u, x}⟩` back to `ℂ` recovers `⟨x, {u, u, x}⟩`. -/
theorem ofReal_re_inner_triple_self (u x : E) :
    ((inner ℂ x (J.triple u u x)).re : ℂ) = inner ℂ x (J.triple u u x) :=
  Complex.ext rfl (by simp)

private lemma quad_re_inner_triple_self_nonneg (u x y : E) (r s : ℝ) :
    0 ≤ r ^ 2 * (inner ℂ x (J.triple u u x)).re -
      2 * r * s * ‖inner ℂ y (J.triple u u x)‖ ^ 2 +
      s ^ 2 * ‖inner ℂ y (J.triple u u x)‖ ^ 2 * (inner ℂ y (J.triple u u y)).re := by
  let a : ℝ := (inner ℂ x (J.triple u u x)).re
  let b : ℝ := (inner ℂ y (J.triple u u y)).re
  let z : ℂ := inner ℂ y (J.triple u u x)
  let c : ℂ := (s : ℂ) * z
  have hxx : inner ℂ x (J.triple u u x) = (a : ℂ) := (J.ofReal_re_inner_triple_self u x).symm
  have hyy : inner ℂ y (J.triple u u y) = (b : ℂ) := (J.ofReal_re_inner_triple_self u y).symm
  have hxy : inner ℂ x (J.triple u u y) = starRingEnd ℂ z := by
    rw [← J.inner_triple_self_left, inner_conj_symm]
  have hexp : inner ℂ ((r : ℂ) • x - c • y) (J.triple u u ((r : ℂ) • x - c • y)) =
      ((r ^ 2 * a - 2 * r * s * ‖z‖ ^ 2 + s ^ 2 * ‖z‖ ^ 2 * b : ℝ) : ℂ) := by
    simp only [c, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, map_mul, Complex.conj_ofReal, hxy, hxx, hyy]
    calc _ = (r : ℂ) ^ 2 * (a : ℂ) - 2 * (r : ℂ) * (s : ℂ) * (z * starRingEnd ℂ z) +
            (s : ℂ) ^ 2 * (z * starRingEnd ℂ z) * (b : ℂ) := by ring
      _ = _ := by rw [Complex.mul_conj']; push_cast; ring
  have hpos := J.re_inner_triple_self_nonneg u ((r : ℂ) • x - c • y)
  rwa [hexp, Complex.ofReal_re] at hpos

/-- **Positive-semidefinite Cauchy-Schwarz inequality** for `(x, y) ↦ ⟨y, {u, u, x}⟩`:
`‖⟨y, {u, u, x}⟩‖ ^ 2 ≤ Re ⟨x, {u, u, x}⟩ * Re ⟨y, {u, u, y}⟩`. -/
theorem norm_inner_triple_self_sq_le (u x y : E) :
    ‖inner ℂ y (J.triple u u x)‖ ^ 2 ≤
      (inner ℂ x (J.triple u u x)).re * (inner ℂ y (J.triple u u y)).re := by
  let a : ℝ := (inner ℂ x (J.triple u u x)).re
  let b : ℝ := (inner ℂ y (J.triple u u y)).re
  let q : ℝ := ‖inner ℂ y (J.triple u u x)‖ ^ 2
  have ha : 0 ≤ a := J.re_inner_triple_self_nonneg u x
  have hb : 0 ≤ b := J.re_inner_triple_self_nonneg u y
  have hq : 0 ≤ q := sq_nonneg _
  change q ≤ a * b
  rcases hb.eq_or_lt with hbz | hb_pos
  · have hquad : 0 ≤ q ^ 2 * a - 2 * q * (a + 1) * q + (a + 1) ^ 2 * q * b :=
      J.quad_re_inner_triple_self_nonneg u x y q (a + 1)
    rw [← hbz] at hquad ⊢; nlinarith
  · have hquad : 0 ≤ b ^ 2 * a - 2 * b * 1 * q + 1 ^ 2 * q * b :=
      J.quad_re_inner_triple_self_nonneg u x y b 1
    nlinarith

/-- Kernel characterization via real part: `Re ⟨v, {u, u, v}⟩ = 0` iff `{u, u, v} = 0`. -/
@[simp] theorem re_inner_triple_self_eq_zero_iff (u v : E) :
    (inner ℂ v (J.triple u u v)).re = 0 ↔ J.triple u u v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hcs := J.norm_inner_triple_self_sq_le u v (J.triple u u v)
  rw [hv, zero_mul] at hcs
  have hnorm_zero : ‖inner ℂ (J.triple u u v) (J.triple u u v)‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  exact inner_self_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- Kernel characterization: `⟨v, {u, u, v}⟩ = 0` iff `{u, u, v} = 0`. -/
@[simp] theorem inner_triple_self_eq_zero_iff (u v : E) :
    inner ℂ v (J.triple u u v) = 0 ↔ J.triple u u v = 0 := by
  rw [← J.ofReal_re_inner_triple_self u v, Complex.ofReal_eq_zero,
    J.re_inner_triple_self_eq_zero_iff]

/-- Anisotropy of the diagonal inner product: `⟨u, {u, u, u}⟩ = 0` iff `u = 0`. -/
theorem inner_triple_diag_eq_zero_iff (u : E) : inner ℂ u (J.triple u u u) = 0 ↔ u = 0 := by
  rw [J.inner_triple_self_eq_zero_iff, J.triple_self_eq_zero_iff]

/-- Real-part diagonal anisotropy: `Re ⟨u, {u, u, u}⟩ = 0` iff `u = 0`. -/
theorem re_inner_triple_diag_eq_zero_iff (u : E) :
    (inner ℂ u (J.triple u u u)).re = 0 ↔ u = 0 := by
  rw [J.re_inner_triple_self_eq_zero_iff, J.triple_self_eq_zero_iff]

/-- Strict positivity of the diagonal inner product on nonzero vectors `u ≠ 0`. -/
theorem re_inner_triple_diag_pos {u : E} (hu : u ≠ 0) : 0 < (inner ℂ u (J.triple u u u)).re :=
  (J.re_inner_triple_self_nonneg u u).lt_of_ne' ((J.re_inner_triple_diag_eq_zero_iff u).not.mpr hu)

/-- Characterization of strict diagonal positivity: `0 < Re ⟨u, {u, u, u}⟩` iff `u ≠ 0`. -/
theorem re_inner_triple_diag_pos_iff (u : E) : 0 < (inner ℂ u (J.triple u u u)).re ↔ u ≠ 0 :=
  ⟨fun h hu ↦ by simp [hu] at h, J.re_inner_triple_diag_pos⟩

/-- **Tripotent Hilbert orthogonality**: if `{e, e, e} = 2 • e` and `J.IsBoxOrthogonal e v`, then
`⟨e, v⟩ = 0`. -/
theorem inner_eq_zero_of_triple_self_eq_two_smul {e v : E}
    (he : J.triple e e e = (2 : ℂ) • e) (horth : J.IsBoxOrthogonal e v) : inner ℂ e v = 0 := by
  have h2 : (2 : ℂ) * inner ℂ e v = 0 := by
    calc (2 : ℂ) * inner ℂ e v = starRingEnd ℂ (2 : ℂ) * inner ℂ e v := by rw [Complex.conj_ofNat]
      _ = inner ℂ ((2 : ℂ) • e) v := (inner_smul_left _ _ _).symm
      _ = inner ℂ (J.triple e e e) v := by rw [he]
      _ = inner ℂ e (J.triple e e v) := J.inner_triple_left e e e v
      _ = 0 := by rw [J.isBoxOrthogonal_iff.mp horth, inner_zero_right]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- If `e` is a unit tripotent of `J` and `J.IsBoxOrthogonal e v`, then `⟨e, v⟩ = 0`. -/
theorem IsUnitTripotent.inner_eq_zero_of_isBoxOrthogonal {J : HermitianJordanTriple E} {e v : E}
    (he : J.IsUnitTripotent e) (horth : J.IsBoxOrthogonal e v) : inner ℂ e v = 0 :=
  J.inner_eq_zero_of_triple_self_eq_two_smul he.triple_self horth

/-- Any family `e : ι → E` of pairwise box-orthogonal unit tripotents is Hilbert-orthonormal. -/
theorem orthonormal_of_isUnitTripotent {ι : Type*} {e : ι → E} (he : ∀ i, J.IsUnitTripotent (e i))
    (horth : Pairwise fun i j ↦ J.IsBoxOrthogonal (e i) (e j)) : Orthonormal ℂ e :=
  ⟨fun i ↦ (he i).norm_eq_one, fun _ _ hij ↦ (he _).inner_eq_zero_of_isBoxOrthogonal (horth hij)⟩

/-- Any family `e : ι → E` of pairwise box-orthogonal unit tripotents is `ℂ`-linearly
independent. -/
theorem linearIndependent_of_isUnitTripotent {ι : Type*} {e : ι → E}
    (he : ∀ i, J.IsUnitTripotent (e i))
    (horth : Pairwise fun i j ↦ J.IsBoxOrthogonal (e i) (e j)) : LinearIndependent ℂ e :=
  (J.orthonormal_of_isUnitTripotent he horth).linearIndependent

/-- **Finite-rank bound on tripotent frames**: in a finite-dimensional complex inner product space
`E`, any `Fintype` family of pairwise box-orthogonal unit tripotents has card `≤ finrank ℂ E`. -/
theorem card_le_finrank_of_isUnitTripotent {ι : Type*} [Fintype ι] [FiniteDimensional ℂ E]
    {e : ι → E} (he : ∀ i, J.IsUnitTripotent (e i))
    (horth : Pairwise fun i j ↦ J.IsBoxOrthogonal (e i) (e j)) :
    Fintype.card ι ≤ Module.finrank ℂ E :=
  (J.linearIndependent_of_isUnitTripotent he horth).fintype_card_le_finrank

/-- **Automatic vanishing of mixed triple products**: for any pairwise box-orthogonal family
`e : ι → E` of unit tripotents, `{e i, e j, e k} = 0` whenever `¬ (i = j ∧ j = k)`. -/
theorem triple_unitTripotent_eq_zero_of_not_all_eq {ι : Type*} {e : ι → E}
    (he : ∀ i, J.IsUnitTripotent (e i))
    (horth : Pairwise fun i j ↦ J.IsBoxOrthogonal (e i) (e j))
    {i j k : ι} (h : ¬ (i = j ∧ j = k)) : J.triple (e i) (e j) (e k) = 0 := by
  by_cases hij : i = j
  · subst hij; exact J.isBoxOrthogonal_iff.mp (horth fun hjk ↦ h ⟨rfl, hjk⟩)
  · by_cases hjk : j = k
    · subst hjk; rw [J.triple_symm]; exact J.isBoxOrthogonal_iff.mp (horth (Ne.symm hij))
    · let w : E := J.triple (e i) (e j) (e k)
      have hji : J.triple (e j) (e j) (e i) = 0 := J.isBoxOrthogonal_iff.mp (horth (Ne.symm hij))
      have hjk' : J.triple (e j) (e j) (e k) = 0 := J.isBoxOrthogonal_iff.mp (horth hjk)
      have hid := J.jordan_triple_id (e j) (e j) (e i) (e j) (e k)
      rw [hji, hjk', (he j).triple_self] at hid
      have hw : J.triple (e j) (e j) w = -((2 : ℂ) • w) := by
        simpa only [w, map_zero, LinearMap.zero_apply, map_smulₛₗ, LinearMap.smul_apply,
          Complex.conj_ofNat, zero_sub, add_zero] using hid
      have hnonneg : 0 ≤ (inner ℂ w (J.triple (e j) (e j) w)).re :=
        J.re_inner_triple_self_nonneg (e j) w
      have hww : (inner ℂ w w).re = ‖w‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
      have hre : (inner ℂ w (J.triple (e j) (e j) w)).re = -2 * ‖w‖ ^ 2 := by
        rw [hw, inner_neg_right, inner_smul_right, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.neg_re, Complex.re_ofReal_mul, hww]; ring
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖w‖]))

/-- Kronecker-delta evaluation of `{e i, e j, e k}` on pairwise box-orthogonal unit tripotents. -/
theorem triple_unitTripotent_apply {ι : Type*} [DecidableEq ι] {e : ι → E}
    (he : ∀ i, J.IsUnitTripotent (e i))
    (horth : Pairwise fun i j ↦ J.IsBoxOrthogonal (e i) (e j)) (i j k : ι) :
    J.triple (e i) (e j) (e k) = if i = j ∧ j = k then (2 : ℂ) • e i else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact (he i).triple_self
  · exact J.triple_unitTripotent_eq_zero_of_not_all_eq he horth h

/-- **Coordinatewise triple product on the span of a box-orthogonal tripotent frame**:
`{∑ i, c i • e i, ∑ i, d i • e i, ∑ i, f i • e i} = ∑ i, (2 * c i * star (d i) * f i) • e i`. -/
theorem triple_sum_of_isUnitTripotent {ι : Type*} [Fintype ι] {e : ι → E}
    (he : ∀ i, J.IsUnitTripotent (e i))
    (horth : Pairwise fun i j ↦ J.IsBoxOrthogonal (e i) (e j)) (c d f : ι → ℂ) :
    J.triple (∑ i, c i • e i) (∑ i, d i • e i) (∑ i, f i • e i) =
      ∑ i, ((2 : ℂ) * c i * star (d i) * f i) • e i := by
  classical
  rw [J.triple_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, J.triple_sum_mid, Finset.smul_sum]
  have hmid : ∑ j, c i • J.triple (e i) (d j • e j) (∑ k, f k • e k) =
      c i • J.triple (e i) (d i • e i) (∑ k, f k • e k) := by
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
    rw [map_smulₛₗ, LinearMap.smul_apply, map_sum]
    have hz : ∑ k, J.triple (e i) (e j) (f k • e k) = 0 := Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul,
        J.triple_unitTripotent_eq_zero_of_not_all_eq he horth (fun h ↦ hji h.1.symm), smul_zero]
    rw [hz, smul_zero, smul_zero]
  rw [hmid, map_smulₛₗ, LinearMap.smul_apply, map_sum, Finset.smul_sum, Finset.smul_sum,
    Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  · rw [map_smul, (he i).triple_self, Complex.star_def, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  · rw [map_smul, J.triple_unitTripotent_eq_zero_of_not_all_eq he horth (fun h ↦ hki h.2.symm),
      smul_zero, smul_zero, smul_zero]

/-- **Diagonal energy formula on the span of a box-orthogonal tripotent frame**:
`Re ⟨∑ i, d i • e i, {∑ i, c i • e i, ∑ i, c i • e i, ∑ i, d i • e i}⟩` equals
`∑ i, 2 * ‖c i‖ ^ 2 * ‖d i‖ ^ 2`. -/
theorem re_inner_triple_sum_self_of_isUnitTripotent {ι : Type*} [Fintype ι] {e : ι → E}
    (he : ∀ i, J.IsUnitTripotent (e i))
    (horth : Pairwise fun i j ↦ J.IsBoxOrthogonal (e i) (e j)) (c d : ι → ℂ) :
    (inner ℂ (∑ i, d i • e i)
      (J.triple (∑ i, c i • e i) (∑ i, c i • e i) (∑ i, d i • e i))).re =
      ∑ i, 2 * ‖c i‖ ^ 2 * ‖d i‖ ^ 2 := by
  classical
  have hortho : Orthonormal ℂ e := J.orthonormal_of_isUnitTripotent he horth
  rw [J.triple_sum_of_isUnitTripotent he horth c c d, sum_inner]
  have hinner : (∑ i, inner ℂ (d i • e i) (∑ j, ((2 : ℂ) * c j * star (c j) * d j) • e j)) =
      ∑ i, ((2 * ‖c i‖ ^ 2 * ‖d i‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, (he i).norm_eq_one]
      simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.star_def]
      calc starRingEnd ℂ (d i) * (2 * c i * starRingEnd ℂ (c i) * d i)
          = 2 * (c i * starRingEnd ℂ (c i)) * (d i * starRingEnd ℂ (d i)) := by ring
        _ = ((2 * ‖c i‖ ^ 2 * ‖d i‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj', Complex.mul_conj']; push_cast; ring
    · rw [inner_smul_left, inner_smul_right, hortho.inner_eq_zero hji.symm, mul_zero, mul_zero]
  rw [hinner, Complex.re_sum]; simp only [Complex.ofReal_re]

end PositivityAndFrames

end HermitianJordanTriple

/-! ### Classical instances and non-vacuity witnesses -/

section UnitBall

/-- The classical rank-1 positive Hermitian Jordan triple on a complex inner product space `E`
(whose open unit ball is the complex Hilbert ball), with `{u, v, w} = ⟨v, u⟩ • w + ⟨v, w⟩ • u`. -/
def unitBallJordanTriple (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    HermitianJordanTriple E where
  triple := mkTripleMap (fun u v w ↦ inner ℂ v u • w + inner ℂ v w • u)
    (fun u₁ u₂ v w ↦ by simp only [inner_add_right, add_smul, smul_add]; abel)
    (fun c u v w ↦ by
      simp only [inner_smul_right, mul_smul, smul_add]; rw [smul_comm (inner ℂ v w) c u])
    (fun u v₁ v₂ w ↦ by simp only [inner_add_left, add_smul]; abel)
    (fun c u v w ↦ by simp only [inner_smul_left, mul_smul, smul_add])
    (fun u v w₁ w₂ ↦ by simp only [inner_add_right, smul_add, add_smul]; abel)
    (fun c u v w ↦ by simp only [inner_smul_right, smul_add, mul_smul]; rw [smul_comm])
  triple_symm u v w := add_comm _ _
  jordan_triple_id u v x y z := by
    simp only [mkTripleMap_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_conj_symm]; module
  inner_triple_left u v x y := by
    simp only [mkTripleMap_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_conj_symm]; ring
  re_inner_triple_self_nonneg u x := by
    simp only [mkTripleMap_apply, inner_add_right, inner_smul_right]
    have h1 : (inner ℂ u u * inner ℂ x x).re = ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; norm_cast
    have h2 : (inner ℂ u x * inner ℂ x u).re = ‖inner ℂ u x‖ ^ 2 := by
      rw [← inner_conj_symm x u, Complex.mul_conj']; norm_cast
    rw [Complex.add_re, h1, h2]; positivity
  triple_self_eq_zero u hu := by
    simp only [mkTripleMap_apply, inner_self_eq_norm_sq_to_K] at hu
    rw [← two_smul ℂ, smul_smul] at hu
    rcases smul_eq_zero.mp hu with hnorm | rfl
    · have hsq : (‖u‖ : ℂ) = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hnorm).resolve_left two_ne_zero)
      exact norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp hsq)
    · rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

@[simp, grind =] lemma unitBallJordanTriple_triple_apply (u v w : E) :
    (unitBallJordanTriple E).triple u v w = inner ℂ v u • w + inner ℂ v w • u := by rfl

/-- Explicit diagonal quadratic form of `unitBallJordanTriple E`:
`Re ⟨x, {u, u, x}⟩ = ‖u‖ ^ 2 * ‖x‖ ^ 2 + ‖⟨u, x⟩‖ ^ 2`. -/
theorem unitBallJordanTriple_re_inner_triple_self (u x : E) :
    (inner ℂ x ((unitBallJordanTriple E).triple u u x)).re =
      ‖u‖ ^ 2 * ‖x‖ ^ 2 + ‖inner ℂ u x‖ ^ 2 := by
  simp only [unitBallJordanTriple_triple_apply, inner_add_right, inner_smul_right]
  have h1 : (inner ℂ u u * inner ℂ x x).re = ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : (inner ℂ u x * inner ℂ x u).re = ‖inner ℂ u x‖ ^ 2 := by
    rw [← inner_conj_symm x u, Complex.mul_conj']; norm_cast
  rw [Complex.add_re, h1, h2]

/-- In `unitBallJordanTriple E`, unit tripotents are precisely the unit vectors `‖e‖ = 1`. -/
theorem unitBallJordanTriple_isUnitTripotent_iff (e : E) :
    (unitBallJordanTriple E).IsUnitTripotent e ↔ ‖e‖ = 1 := by
  rw [HermitianJordanTriple.isUnitTripotent_iff, unitBallJordanTriple_triple_apply]
  refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
  rw [inner_self_eq_norm_sq_to_K, he]; simp [two_smul]

/-- **Rank-1 obstruction for the Hilbert ball**: `unitBallJordanTriple E` admits no pair of
box-orthogonal unit tripotents. -/
theorem unitBallJordanTriple_not_isBoxOrthogonal_of_isUnitTripotent {e₁ e₂ : E}
    (he₁ : (unitBallJordanTriple E).IsUnitTripotent e₁)
    (he₂ : (unitBallJordanTriple E).IsUnitTripotent e₂)
    (horth : (unitBallJordanTriple E).IsBoxOrthogonal e₁ e₂) : False := by
  have hinner : inner ℂ e₁ e₂ = 0 := he₁.inner_eq_zero_of_isBoxOrthogonal horth
  have hbox : inner ℂ e₁ e₁ • e₂ + inner ℂ e₁ e₂ • e₁ = 0 := by
    simpa only [HermitianJordanTriple.isBoxOrthogonal_iff,
      unitBallJordanTriple_triple_apply] using horth
  rw [hinner, zero_smul, add_zero, inner_self_eq_norm_sq_to_K, he₁.norm_eq_one,
    RCLike.ofReal_one, one_pow, one_smul] at hbox
  exact he₂.ne_zero hbox

/-- Any pairwise box-orthogonal family `e : ι → E` of unit tripotents in `unitBallJordanTriple E`
is indexed by a `Subsingleton` type `ι`. -/
theorem unitBallJordanTriple_subsingleton_of_isUnitTripotent {ι : Type*} {e : ι → E}
    (he : ∀ i, (unitBallJordanTriple E).IsUnitTripotent (e i))
    (horth : Pairwise fun i j ↦ (unitBallJordanTriple E).IsBoxOrthogonal (e i) (e j)) :
    Subsingleton ι :=
  Subsingleton.intro fun i j ↦ by_contra fun hij ↦
    unitBallJordanTriple_not_isBoxOrthogonal_of_isUnitTripotent (he i) (he j) (horth hij)

/-- Any finite pairwise box-orthogonal family `e : ι → E` of unit tripotents in
`unitBallJordanTriple E` has cardinality at most `1`. -/
theorem unitBallJordanTriple_card_le_one_of_isUnitTripotent {ι : Type*} [Fintype ι] {e : ι → E}
    (he : ∀ i, (unitBallJordanTriple E).IsUnitTripotent (e i))
    (horth : Pairwise fun i j ↦ (unitBallJordanTriple E).IsBoxOrthogonal (e i) (e j)) :
    Fintype.card ι ≤ 1 :=
  Fintype.card_le_one_iff_subsingleton.mpr
    (unitBallJordanTriple_subsingleton_of_isUnitTripotent he horth)

/-- Non-vacuity positive witness: every nontrivial complex inner product space `E` admits a unit
tripotent for `unitBallJordanTriple E`. -/
theorem exists_isUnitTripotent_witness [Nontrivial E] :
    ∃ e : E, (unitBallJordanTriple E).IsUnitTripotent e := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_⟩
  rw [unitBallJordanTriple_isUnitTripotent_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']

/-- Non-tautology negative witness: on any nontrivial complex inner product space `E` and any
positive Hermitian Jordan triple `J`, there exists a nonzero vector that is not a unit tripotent. -/
theorem exists_not_isUnitTripotent_witness [Nontrivial E] (J : HermitianJordanTriple E) :
    ∃ e : E, e ≠ 0 ∧ ¬ J.IsUnitTripotent e := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : E := ((2 * ‖v‖⁻¹ : ℝ) : ℂ) • v
  have hnorm : ‖e‖ = 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc,
      inv_mul_cancel₀ hv_pos.ne', mul_one]
  exact ⟨e, fun he0 ↦ by rw [he0, norm_zero] at hnorm; norm_num at hnorm,
    fun he ↦ by linarith [he.norm_eq_one]⟩

end UnitBall

section PiLpProduct

variable {ι : Type*} [Fintype ι] (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] (J : ∀ i, HermitianJordanTriple (E i))

/-- Positively weighted `L²` direct product of positive Hermitian Jordan triples `J i` on `E i`
with weights `c i > 0`, where coordinate `i` of `{u, v, w}` is
`(c i : ℂ) • (J i).triple (u i) (v i) (w i)`. -/
noncomputable def piLpJordanTriple (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    HermitianJordanTriple (PiLp 2 E) where
  triple := mkTripleMap
    (fun u v w ↦ WithLp.toLp 2 fun i ↦ (c i : ℂ) • (J i).triple (u i) (v i) (w i))
    (fun u₁ u₂ v w ↦ PiLp.ext fun i ↦ by simp [smul_add])
    (fun a u v w ↦ PiLp.ext fun i ↦ by
      simp only [PiLp.smul_apply, map_smul, LinearMap.smul_apply]; rw [smul_comm])
    (fun u v₁ v₂ w ↦ PiLp.ext fun i ↦ by simp [smul_add])
    (fun a u v w ↦ PiLp.ext fun i ↦ by
      simp only [PiLp.smul_apply, map_smulₛₗ, LinearMap.smul_apply]; rw [smul_comm])
    (fun u v w₁ w₂ ↦ PiLp.ext fun i ↦ by simp [smul_add])
    (fun a u v w ↦ PiLp.ext fun i ↦ by simp only [PiLp.smul_apply, map_smul]; rw [smul_comm])
  triple_symm u v w := PiLp.ext fun i ↦ by simp [(J i).triple_symm]
  jordan_triple_id u v x y z := PiLp.ext fun i ↦ by
    simp only [mkTripleMap_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply, map_smul,
      map_smulₛₗ, LinearMap.smul_apply, Complex.conj_ofReal, smul_smul]
    rw [← smul_sub, ← smul_add, (J i).jordan_triple_id]
  inner_triple_left u v x y := by
    simp only [mkTripleMap_apply, PiLp.inner_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(J i).inner_triple_left]
  re_inner_triple_self_nonneg u x := by
    simp only [mkTripleMap_apply, PiLp.inner_apply, inner_smul_right, Complex.re_sum,
      Complex.re_ofReal_mul]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hc i).le ((J i).re_inner_triple_self_nonneg (u i) (x i))
  triple_self_eq_zero u hu := PiLp.ext fun i ↦ by
    have hi : (c i : ℂ) • (J i).triple (u i) (u i) (u i) = 0 := by
      simpa only [mkTripleMap_apply, PiLp.toLp_apply, PiLp.zero_apply] using
        congr_arg (fun f : PiLp 2 E ↦ f i) hu
    have hci : (c i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc i).ne'
    exact (J i).triple_self_eq_zero (u i) ((smul_eq_zero.mp hi).resolve_left hci)

@[simp, grind =]
lemma piLpJordanTriple_triple_apply (c : ι → ℝ) (hc : ∀ i, 0 < c i) (u v w : PiLp 2 E) (i : ι) :
    (piLpJordanTriple E J c hc).triple u v w i = (c i : ℂ) • (J i).triple (u i) (v i) (w i) := by
  rfl

/-- Coordinatewise evaluation of `quadOp` on `piLpJordanTriple E J c hc`. -/
theorem piLpJordanTriple_quadOp_apply (c : ι → ℝ) (hc : ∀ i, 0 < c i) (u v : PiLp 2 E) (i : ι) :
    (piLpJordanTriple E J c hc).quadOp u v i = (c i : ℂ) • (J i).quadOp (u i) (v i) := by
  simp only [HermitianJordanTriple.quadOp_apply, PiLp.smul_apply, piLpJordanTriple_triple_apply]
  rw [smul_comm]

/-- Box-orthogonality in `piLpJordanTriple E J c hc` holds coordinatewise. -/
theorem piLpJordanTriple_isBoxOrthogonal_iff (c : ι → ℝ) (hc : ∀ i, 0 < c i) (u v : PiLp 2 E) :
    (piLpJordanTriple E J c hc).IsBoxOrthogonal u v ↔ ∀ i, (J i).IsBoxOrthogonal (u i) (v i) := by
  rw [HermitianJordanTriple.isBoxOrthogonal_iff, PiLp.ext_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i
    rw [piLpJordanTriple_triple_apply, PiLp.zero_apply] at hi
    exact (HermitianJordanTriple.isBoxOrthogonal_iff _).mpr
      ((smul_eq_zero.mp hi).resolve_left (Complex.ofReal_ne_zero.mpr (hc i).ne'))
  · simp [(HermitianJordanTriple.isBoxOrthogonal_iff _).mp (h i)]

end PiLpProduct

/-! ### Classical `2 × 2` matrix Jordan triple and rank-2 tripotent frame -/

section MatrixTwo

private noncomputable def matTwoEquiv :
    EuclideanSpace ℂ (Fin 2 × Fin 2) ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := Matrix.of fun i j ↦ A (i, j)
  invFun M := WithLp.toLp 2 fun p ↦ M p.1 p.2
  left_inv _ := PiLp.ext fun ⟨_, _⟩ ↦ rfl
  right_inv _ := Matrix.ext fun _ _ ↦ rfl
  map_add' _ _ := Matrix.ext fun _ _ ↦ rfl
  map_smul' _ _ := Matrix.ext fun _ _ ↦ rfl

private lemma inner_eq_trace_matTwo (A B : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    inner ℂ A B = ((matTwoEquiv A)ᴴ * matTwoEquiv B).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, matTwoEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, Complex.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma re_trace_conjTranspose_mul_self (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (Mᴴ * M).trace.re = ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2 := by
  have htr : (Mᴴ * M).trace = ∑ i : Fin 2, ∑ j : Fin 2, (‖M j i‖ : ℂ) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mul_comm, Complex.mul_conj']
  rw [htr, Finset.sum_comm]; norm_cast

/-- The classical type-`I_{2, 2}` positive Hermitian Jordan triple on
`EuclideanSpace ℂ (Fin 2 × Fin 2)` (identified with `2 × 2` complex matrices under the Frobenius
inner product), with triple product `{A, B, C} = A * Bᴴ * C + C * Bᴴ * A`. -/
noncomputable def matrixTwoJordanTriple :
    HermitianJordanTriple (EuclideanSpace ℂ (Fin 2 × Fin 2)) where
  triple := mkTripleMap
    (fun A B C ↦ matTwoEquiv.symm
      (matTwoEquiv A * (matTwoEquiv B)ᴴ * matTwoEquiv C +
        matTwoEquiv C * (matTwoEquiv B)ᴴ * matTwoEquiv A))
    (fun A₁ A₂ B C ↦ by
      rw [matTwoEquiv.map_add, ← matTwoEquiv.symm.map_add]; congr 1; noncomm_ring)
    (fun c A B C ↦ by
      rw [matTwoEquiv.map_smul, ← matTwoEquiv.symm.map_smul]; congr 1
      rw [smul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul])
    (fun A B₁ B₂ C ↦ by
      rw [matTwoEquiv.map_add, Matrix.conjTranspose_add, ← matTwoEquiv.symm.map_add]
      congr 1; noncomm_ring)
    (fun c A B C ↦ by
      rw [matTwoEquiv.map_smul, Matrix.conjTranspose_smul, Complex.star_def,
        ← matTwoEquiv.symm.map_smul]
      congr 1; rw [smul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul])
    (fun A B C₁ C₂ ↦ by
      rw [matTwoEquiv.map_add, ← matTwoEquiv.symm.map_add]; congr 1; noncomm_ring)
    (fun c A B C ↦ by
      rw [matTwoEquiv.map_smul, ← matTwoEquiv.symm.map_smul]; congr 1
      rw [smul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul])
  triple_symm A B C := by simp only [mkTripleMap_apply, add_comm]
  jordan_triple_id U V X Y Z := by
    simp only [mkTripleMap_apply, LinearEquiv.apply_symm_apply, ← map_sub, ← map_add]; congr 1
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]; noncomm_ring
  inner_triple_left U V X Y := by
    simp only [mkTripleMap_apply, inner_eq_trace_matTwo, LinearEquiv.apply_symm_apply,
      Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.mul_assoc]
    congr 1
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm ((matTwoEquiv U)ᴴ * matTwoEquiv V) ((matTwoEquiv X)ᴴ * matTwoEquiv Y)
  re_inner_triple_self_nonneg U X := by
    simp only [mkTripleMap_apply, inner_eq_trace_matTwo, LinearEquiv.apply_symm_apply,
      Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have h1 : ((matTwoEquiv X)ᴴ * (matTwoEquiv U * (matTwoEquiv U)ᴴ * matTwoEquiv X)).trace =
        (((matTwoEquiv U)ᴴ * matTwoEquiv X)ᴴ * ((matTwoEquiv U)ᴴ * matTwoEquiv X)).trace := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h2 : ((matTwoEquiv X)ᴴ * (matTwoEquiv X * (matTwoEquiv U)ᴴ * matTwoEquiv U)).trace =
        ((matTwoEquiv X * (matTwoEquiv U)ᴴ)ᴴ * (matTwoEquiv X * (matTwoEquiv U)ᴴ)).trace := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] using
        Matrix.trace_mul_comm ((matTwoEquiv X)ᴴ * matTwoEquiv X * (matTwoEquiv U)ᴴ) (matTwoEquiv U)
    rw [h1, h2, re_trace_conjTranspose_mul_self, re_trace_conjTranspose_mul_self]
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  triple_self_eq_zero U hU := by
    let M : Matrix (Fin 2) (Fin 2) ℂ := (matTwoEquiv U)ᴴ * matTwoEquiv U
    have hmat : matTwoEquiv U * (matTwoEquiv U)ᴴ * matTwoEquiv U +
        matTwoEquiv U * (matTwoEquiv U)ᴴ * matTwoEquiv U = 0 := by
      simpa only [mkTripleMap_apply, LinearEquiv.apply_symm_apply, map_zero] using
        congr_arg matTwoEquiv hU
    have htr : (Mᴴ * M).trace.re = 0 := by
      have heq : Mᴴ * M + Mᴴ * M = (matTwoEquiv U)ᴴ *
          (matTwoEquiv U * (matTwoEquiv U)ᴴ * matTwoEquiv U +
            matTwoEquiv U * (matTwoEquiv U)ᴴ * matTwoEquiv U) := by
        simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_add,
          Matrix.mul_assoc]
      have htwo : (Mᴴ * M + Mᴴ * M).trace.re = 0 := by
        rw [heq, hmat, mul_zero, Matrix.trace_zero, Complex.zero_re]
      rw [Matrix.trace_add, Complex.add_re] at htwo; linarith
    rw [re_trace_conjTranspose_mul_self] at htr
    have hUU : M = 0 := Matrix.ext fun i j ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp htr i (Finset.mem_univ i))
        j (Finset.mem_univ j)
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    rw [inner_eq_trace_matTwo]; change M.trace = 0; rw [hUU, Matrix.trace_zero]

/-- Matrix-level formula for `matrixTwoJordanTriple.triple A B C`:
`M({A, B, C}) = M(A) * M(B)ᴴ * M(C) + M(C) * M(B)ᴴ * M(A)`. -/
theorem matrixTwoJordanTriple_triple_matrix (A B C : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    Matrix.of (fun i j ↦ matrixTwoJordanTriple.triple A B C (i, j)) =
      Matrix.of (fun i j ↦ A (i, j)) * (Matrix.of (fun i j ↦ B (i, j)))ᴴ *
        Matrix.of (fun i j ↦ C (i, j)) +
      Matrix.of (fun i j ↦ C (i, j)) * (Matrix.of (fun i j ↦ B (i, j)))ᴴ *
        Matrix.of (fun i j ↦ A (i, j)) := by rfl

@[simp, grind =] lemma matrixTwoJordanTriple_triple_apply
    (A B C : EuclideanSpace ℂ (Fin 2 × Fin 2)) (p : Fin 2 × Fin 2) :
    matrixTwoJordanTriple.triple A B C p =
      ∑ k : Fin 2, ∑ l : Fin 2,
        (A (p.1, l) * star (B (k, l)) * C (k, p.2) +
          C (p.1, l) * star (B (k, l)) * A (k, p.2)) := by
  change (matTwoEquiv.symm _ : EuclideanSpace ℂ _) p = _
  simp only [matTwoEquiv, LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.toLp_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib ..).symm

/-- First standard diagonal matrix unit `E₀₀` in `EuclideanSpace ℂ (Fin 2 × Fin 2)`. -/
noncomputable def matrixTwoTripotent₀ : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  EuclideanSpace.single (0, 0) 1

lemma matrixTwoTripotent₀_def : matrixTwoTripotent₀ = EuclideanSpace.single (0, 0) 1 := by rfl

@[simp, grind =] lemma matrixTwoTripotent₀_apply (p : Fin 2 × Fin 2) :
    matrixTwoTripotent₀ p = if p = (0, 0) then 1 else 0 := by
  simp [matrixTwoTripotent₀, PiLp.single_apply]

/-- Second standard diagonal matrix unit `E₁₁` in `EuclideanSpace ℂ (Fin 2 × Fin 2)`. -/
noncomputable def matrixTwoTripotent₁ : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  EuclideanSpace.single (1, 1) 1

lemma matrixTwoTripotent₁_def : matrixTwoTripotent₁ = EuclideanSpace.single (1, 1) 1 := by rfl

@[simp, grind =] lemma matrixTwoTripotent₁_apply (p : Fin 2 × Fin 2) :
    matrixTwoTripotent₁ p = if p = (1, 1) then 1 else 0 := by
  simp [matrixTwoTripotent₁, PiLp.single_apply]

private lemma matTwoEquiv_single_diag (i : Fin 2) (c : ℂ) :
    matTwoEquiv (EuclideanSpace.single (i, i) c) = Matrix.single i i c := by
  ext r s; by_cases hr : r = i <;> by_cases hs : s = i <;>
    simp [matTwoEquiv, PiLp.single_apply, Matrix.single, hr, hs, eq_comm]

private lemma single_diag_mul_of_ne {i j : Fin 2} (hij : i ≠ j) :
    Matrix.single i i (1 : ℂ) * Matrix.single j j 1 = 0 := by
  ext r s; simp only [Matrix.mul_apply, Matrix.single, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : i = k
  · subst hki; simp [hij.symm]
  · simp [hki]

private lemma isUnitTripotent_single_diag (i : Fin 2) :
    matrixTwoJordanTriple.IsUnitTripotent (EuclideanSpace.single (i, i) 1) := by
  rw [HermitianJordanTriple.isUnitTripotent_iff]
  refine ⟨by simp, matTwoEquiv.injective ?_⟩
  simp only [matrixTwoJordanTriple, mkTripleMap_apply, LinearEquiv.apply_symm_apply, map_smul,
    matTwoEquiv_single_diag, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same,
    mul_one, ← Matrix.single_add, Matrix.smul_single, smul_eq_mul]; norm_num

private lemma isBoxOrthogonal_single_diag {i j : Fin 2} (hij : i ≠ j) :
    matrixTwoJordanTriple.IsBoxOrthogonal
      (EuclideanSpace.single (i, i) 1) (EuclideanSpace.single (j, j) 1) := by
  rw [HermitianJordanTriple.isBoxOrthogonal_iff]; apply matTwoEquiv.injective
  simp only [matrixTwoJordanTriple, mkTripleMap_apply, map_zero, matTwoEquiv_single_diag,
    Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one,
    single_diag_mul_of_ne hij, single_diag_mul_of_ne hij.symm, Matrix.zero_mul, add_zero]

/-- `E₀₀` (`matrixTwoTripotent₀`) is a unit tripotent of `matrixTwoJordanTriple`. -/
theorem isUnitTripotent_matrixTwoTripotent₀ :
    matrixTwoJordanTriple.IsUnitTripotent matrixTwoTripotent₀ := isUnitTripotent_single_diag 0

/-- `E₁₁` (`matrixTwoTripotent₁`) is a unit tripotent of `matrixTwoJordanTriple`. -/
theorem isUnitTripotent_matrixTwoTripotent₁ :
    matrixTwoJordanTriple.IsUnitTripotent matrixTwoTripotent₁ := isUnitTripotent_single_diag 1

/-- `E₀₀` and `E₁₁` are box-orthogonal in `matrixTwoJordanTriple`. -/
theorem isBoxOrthogonal_matrixTwoTripotent₀_matrixTwoTripotent₁ :
    matrixTwoJordanTriple.IsBoxOrthogonal matrixTwoTripotent₀ matrixTwoTripotent₁ :=
  isBoxOrthogonal_single_diag (by decide : (0 : Fin 2) ≠ 1)

/-- `E₁₁` and `E₀₀` are box-orthogonal in `matrixTwoJordanTriple` in the reverse order as well. -/
theorem isBoxOrthogonal_matrixTwoTripotent₁_matrixTwoTripotent₀ :
    matrixTwoJordanTriple.IsBoxOrthogonal matrixTwoTripotent₁ matrixTwoTripotent₀ :=
  isBoxOrthogonal_single_diag (by decide : (1 : Fin 2) ≠ 0)

/-- `E₀₀` and `E₁₁` are Hilbert-orthogonal in `EuclideanSpace ℂ (Fin 2 × Fin 2)`. -/
theorem inner_matrixTwoTripotent₀_matrixTwoTripotent₁ :
    inner ℂ matrixTwoTripotent₀ matrixTwoTripotent₁ = 0 :=
  isUnitTripotent_matrixTwoTripotent₀.inner_eq_zero_of_isBoxOrthogonal
    isBoxOrthogonal_matrixTwoTripotent₀_matrixTwoTripotent₁

end MatrixTwo

end Complex

end
