module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.Algebra.NonAssoc.LeftSymmetric

/-!
# Symplectic Left-Symmetric and Symplectic Associative Algebras

Coordinate-free algebraic theory of `R`-bilinear multiplications `mul : U →ₗ[R] U →ₗ[R] U`
equipped with a nondegenerate left-invariant bilinear form `ω : LinearMap.BilinForm R U` over a
commutative ring `R`, together with canonical product, commutator, symmetrized, and cube
submodules, two-sided ideals, abelian left-symmetric vanishing, symplectic associative structure
theorems, and characteristic-free separation witnesses.

## Main declarations

- `LinearMap.mulSpan`, `LinearMap.commSpan`, `LinearMap.symmSpan`, `LinearMap.mulCubeSpan`,
  `LinearMap.IsTwoSidedIdeal`: product submodule `U · U`, commutator submodule `D(U · U)`,
  symmetrized submodule `S(U · U)`, triple-product submodule `U^3`, and two-sided ideal predicate
  for an `R`-bilinear multiplication `mul : U →ₗ[R] U →ₗ[R] U`.
- `LinearMap.commSpan_le_mulSpan`, `LinearMap.symmSpan_le_mulSpan`,
  `LinearMap.mulCubeSpan_le_mulSpan`, `LinearMap.commSpan_sup_symmSpan_eq_mulSpan`,
  `LinearMap.isTwoSidedIdeal_mulSpan`: inclusion hierarchy and polarization decomposition
  `D(U · U) ⊔ S(U · U) = U · U` when `[Invertible (2 : R)]`.
- `LinearMap.apply_mul_comm_right`, `LinearMap.apply_commBracket_cyclicSum_eq_zero`,
  `LinearMap.mem_orthogonal_mulSpan_iff`: two-cocycle identity for alternating left-invariant
  forms and orthogonal complement characterization
  `u ∈ ω.orthogonal (mulSpan mul) ↔ rightMul mul u = 0`.
- `LinearMap.IsLeftSymmetric.two_nsmul_rightMul_mul_eq_zero_of_commBracket_eq_zero`,
  `LinearMap.IsLeftSymmetric.mul_mul_eq_zero_of_commBracket_eq_zero`,
  `LinearMap.IsLeftSymmetric.mulCubeSpan_eq_bot_of_commBracket_eq_zero`,
  `LinearMap.IsLeftSymmetric.isIsotropic_mulSpan_of_commBracket_eq_zero`,
  `LinearMap.IsLeftSymmetric.isLagrangian_mulSpan_iff_isCoisotropic`: abelian symplectic
  left-symmetric algebras satisfy `2 • R_{u · v} = 0`, hence `U^3 = ⊥` and isotropy of `U · U`
  under `2`-cancellativity.
- `LinearMap.IsAssociative.leftMul_mul`,
  `LinearMap.IsAssociative.leftMul_mul_eq_neg_swap_of_symplectic`,
  `LinearMap.IsAssociative.two_nsmul_leftMul_mul_mul_eq_zero_of_symplectic`,
  `LinearMap.IsAssociative.mul_mul_mul_eq_zero_of_symplectic`,
  `LinearMap.IsAssociative.leftMul_and_rightMul_eq_zero_of_mem_mulCubeSpan`,
  `LinearMap.IsAssociative.mulCubeSpan_le_mulSpan_inf_orthogonal`,
  `LinearMap.IsAssociative.mul_eq_zero_of_mem_orthogonal_mulSpan_of_mem_mulSpan`,
  `LinearMap.IsAssociative.mul_mem_orthogonal_mulSpan`,
  `LinearMap.isCoisotropic_mulSpan_sup_orthogonal`,
  `LinearMap.IsAssociative.isTwoSidedIdeal_mulSpan_sup_orthogonal`,
  `LinearMap.IsAssociative.mul_eq_zero_of_mem_mulSpan_sup_orthogonal`: symplectic associative
  algebras satisfy `L_{u · v} = L_u ∘ L_v = -L_{v · u}`, `2 • L_{(u · v) · w} = 0`, four-fold
  nilpotency `((u · v) · w) · x = 0`, `U^3 ≤ (U · U) ⊓ (U · U)^⊥`, and
  `J = (U · U) ⊔ (U · U)^⊥` is a coisotropic two-sided ideal with `J · J = 0` under
  `2`-cancellativity.
- `LinearMap.stdSympFormProd`, `LinearMap.abelianSympAssocMul`, `LinearMap.nonAbelianSympLSAMul`,
  `LinearMap.isLagrangian_mulSpan_abelianSympAssocMul`,
  `LinearMap.abelianSympAssocMul_witness_properties`,
  `LinearMap.not_isIsotropic_mulSpan_nonAbelianSympLSAMul`,
  `LinearMap.nonAbelianSympLSAMul_witness_properties`: two-dimensional witnesses on `R × R`.
-/

@[expose] public section

namespace LinearMap

private lemma isSMulRegular_two_of_invertible {R U : Type*} [CommRing R] [AddCommGroup U]
    [Module R U] [Invertible (2 : R)] : IsSMulRegular U (2 : ℕ) := fun a b hab ↦ by
  have hab' : (2 : R) • a = (2 : R) • b := by simpa [two_smul, two_nsmul] using hab
  simpa [invOf_smul_smul] using congrArg (⅟(2 : R) • ·) hab'

/-! ### 1. Product, Commutator, Symmetrized, and Cube Submodules and Two-Sided Ideals -/

section SubmodulesSemiring

variable {R U : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U]
variable (mul : U →ₗ[R] U →ₗ[R] U)

/-- Product submodule `U · U` spanned over `R` by all binary products `mul u v`. -/
def mulSpan : Submodule R U :=
  Submodule.span R {z : U | ∃ u v : U, mul u v = z}

/-- Definitional unfolding of `LinearMap.mulSpan`. -/
theorem mulSpan_def : mulSpan mul = Submodule.span R {z : U | ∃ u v : U, mul u v = z} := rfl

/-- Every binary product `mul u v` lies in `mulSpan mul`. -/
@[simp] theorem mul_mem_mulSpan (u v : U) : mul u v ∈ mulSpan mul :=
  Submodule.subset_span ⟨u, v, rfl⟩

/-- Universal property of `mulSpan mul`: `mulSpan mul ≤ I` iff `mul u v ∈ I` for all `u, v`. -/
theorem mulSpan_le_iff {I : Submodule R U} :
    mulSpan mul ≤ I ↔ ∀ u v : U, mul u v ∈ I := by
  rw [mulSpan_def, Submodule.span_le]
  refine ⟨fun h u v ↦ h ⟨u, v, rfl⟩, fun h z hz ↦ ?_⟩
  rcases hz with ⟨u, v, rfl⟩
  exact h u v

/-- Symmetrized product submodule `S(U · U)` spanned over `R` by all `mul u v + mul v u`. -/
def symmSpan : Submodule R U :=
  Submodule.span R {z : U | ∃ u v : U, mul u v + mul v u = z}

/-- Definitional unfolding of `LinearMap.symmSpan`. -/
theorem symmSpan_def :
    symmSpan mul = Submodule.span R {z : U | ∃ u v : U, mul u v + mul v u = z} := rfl

/-- Every symmetrized product `mul u v + mul v u` lies in `symmSpan mul`. -/
@[simp] theorem add_mul_swap_mem_symmSpan (u v : U) : mul u v + mul v u ∈ symmSpan mul :=
  Submodule.subset_span ⟨u, v, rfl⟩

/-- Universal property of `symmSpan mul`: `symmSpan mul ≤ I` iff `mul u v + mul v u ∈ I` for
all `u, v`. -/
theorem symmSpan_le_iff {I : Submodule R U} :
    symmSpan mul ≤ I ↔ ∀ u v : U, mul u v + mul v u ∈ I := by
  rw [symmSpan_def, Submodule.span_le]
  refine ⟨fun h u v ↦ h ⟨u, v, rfl⟩, fun h z hz ↦ ?_⟩
  rcases hz with ⟨u, v, rfl⟩
  exact h u v

/-- Triple-product submodule `U^3 = (U · U) · U` spanned over `R` by all `mul (mul u v) w`. -/
def mulCubeSpan : Submodule R U :=
  Submodule.span R {z : U | ∃ u v w : U, mul (mul u v) w = z}

/-- Definitional unfolding of `LinearMap.mulCubeSpan`. -/
theorem mulCubeSpan_def :
    mulCubeSpan mul = Submodule.span R {z : U | ∃ u v w : U, mul (mul u v) w = z} := rfl

/-- Every left-associated triple product `mul (mul u v) w` lies in `mulCubeSpan mul`. -/
@[simp] theorem mul_mul_mem_mulCubeSpan (u v w : U) : mul (mul u v) w ∈ mulCubeSpan mul :=
  Submodule.subset_span ⟨u, v, w, rfl⟩

/-- Universal property of `mulCubeSpan mul`: `mulCubeSpan mul ≤ I` iff `mul (mul u v) w ∈ I` for
all `u, v, w`. -/
theorem mulCubeSpan_le_iff {I : Submodule R U} :
    mulCubeSpan mul ≤ I ↔ ∀ u v w : U, mul (mul u v) w ∈ I := by
  rw [mulCubeSpan_def, Submodule.span_le]
  refine ⟨fun h u v w ↦ h ⟨u, v, w, rfl⟩, fun h z hz ↦ ?_⟩
  rcases hz with ⟨u, v, w, rfl⟩
  exact h u v w

/-- `mulCubeSpan mul = ⊥` if and only if every triple product `mul (mul u v) w` vanishes. -/
theorem mulCubeSpan_eq_bot_iff :
    mulCubeSpan mul = ⊥ ↔ ∀ u v w : U, mul (mul u v) w = 0 := by
  rw [eq_bot_iff, mulCubeSpan_le_iff]
  simp only [Submodule.mem_bot]

/-- A submodule `I ≤ U` is a *two-sided ideal* for `mul` if it is closed under left and right
multiplication by arbitrary elements of `U`. -/
def IsTwoSidedIdeal (I : Submodule R U) : Prop :=
  ∀ u : U, ∀ x ∈ I, mul u x ∈ I ∧ mul x u ∈ I

/-- Definitional unfolding of `LinearMap.IsTwoSidedIdeal`. -/
theorem isTwoSidedIdeal_def (I : Submodule R U) :
    IsTwoSidedIdeal mul I ↔ ∀ u : U, ∀ x ∈ I, mul u x ∈ I ∧ mul x u ∈ I := Iff.rfl

/-- Pointwise characterization of `LinearMap.IsTwoSidedIdeal`. -/
@[simp, grind =] theorem isTwoSidedIdeal_iff {I : Submodule R U} :
    IsTwoSidedIdeal mul I ↔ ∀ u : U, ∀ x ∈ I, mul u x ∈ I ∧ mul x u ∈ I := Iff.rfl

/-- Every symmetrized product lies in the product submodule: `symmSpan mul ≤ mulSpan mul`. -/
theorem symmSpan_le_mulSpan : symmSpan mul ≤ mulSpan mul :=
  (symmSpan_le_iff mul).mpr fun u v ↦
    (mulSpan mul).add_mem (mul_mem_mulSpan mul u v) (mul_mem_mulSpan mul v u)

/-- Every triple product lies in the product submodule: `mulCubeSpan mul ≤ mulSpan mul`. -/
theorem mulCubeSpan_le_mulSpan : mulCubeSpan mul ≤ mulSpan mul :=
  (mulCubeSpan_le_iff mul).mpr fun u v w ↦ mul_mem_mulSpan mul (mul u v) w

/-- The product submodule `mulSpan mul` is unconditionally a two-sided ideal for `mul`. -/
theorem isTwoSidedIdeal_mulSpan : IsTwoSidedIdeal mul (mulSpan mul) :=
  fun u x _ ↦ ⟨mul_mem_mulSpan mul u x, mul_mem_mulSpan mul x u⟩

/-- The zero submodule `⊥` is a two-sided ideal for every bilinear multiplication. -/
theorem isTwoSidedIdeal_bot : IsTwoSidedIdeal mul ⊥ := fun u x hx ↦ by
  rw [Submodule.mem_bot] at hx ⊢
  simp [hx]

/-- The ambient module `⊤` is a two-sided ideal for every bilinear multiplication. -/
theorem isTwoSidedIdeal_top : IsTwoSidedIdeal mul ⊤ :=
  fun _ _ _ ↦ ⟨Submodule.mem_top, Submodule.mem_top⟩

/-- The supremum of two two-sided ideals is a two-sided ideal. -/
theorem IsTwoSidedIdeal.sup {mul : U →ₗ[R] U →ₗ[R] U} {I J : Submodule R U}
    (hI : IsTwoSidedIdeal mul I) (hJ : IsTwoSidedIdeal mul J) :
    IsTwoSidedIdeal mul (I ⊔ J) := by
  intro u z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  exact ⟨by rw [map_add]; exact Submodule.add_mem_sup (hI u x hx).1 (hJ u y hy).1,
    by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem_sup (hI u x hx).2 (hJ u y hy).2⟩

/-- The infimum of two two-sided ideals is a two-sided ideal. -/
theorem IsTwoSidedIdeal.inf {mul : U →ₗ[R] U →ₗ[R] U} {I J : Submodule R U}
    (hI : IsTwoSidedIdeal mul I) (hJ : IsTwoSidedIdeal mul J) :
    IsTwoSidedIdeal mul (I ⊓ J) :=
  fun u x hx ↦ ⟨⟨(hI u x hx.1).1, (hJ u x hx.2).1⟩, ⟨(hI u x hx.1).2, (hJ u x hx.2).2⟩⟩

/-- For any bilinear form `ω`, `J = mulSpan mul ⊔ ω.orthogonal (mulSpan mul)` is coisotropic:
`ω.IsCoisotropic (mulSpan mul ⊔ ω.orthogonal (mulSpan mul))`. -/
theorem isCoisotropic_mulSpan_sup_orthogonal (ω : LinearMap.BilinForm R U) :
    PaperLib.LinearMap.BilinForm.IsCoisotropic ω (mulSpan mul ⊔ ω.orthogonal (mulSpan mul)) :=
  (ω.orthogonal_le le_sup_left).trans le_sup_right

end SubmodulesSemiring

section SubmodulesRing

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
variable (mul : U →ₗ[R] U →ₗ[R] U)

/-- Commutator submodule `D(U · U)` spanned over `R` by all brackets `commBracket mul u v`. -/
def commSpan : Submodule R U :=
  Submodule.span R {z : U | ∃ u v : U, commBracket mul u v = z}

/-- Definitional unfolding of `LinearMap.commSpan`. -/
theorem commSpan_def :
    commSpan mul = Submodule.span R {z : U | ∃ u v : U, commBracket mul u v = z} := rfl

/-- Every commutator `commBracket mul u v` lies in `commSpan mul`. -/
@[simp] theorem commBracket_mem_commSpan (u v : U) : commBracket mul u v ∈ commSpan mul :=
  Submodule.subset_span ⟨u, v, rfl⟩

/-- Universal property of `commSpan mul`: `commSpan mul ≤ I` iff `commBracket mul u v ∈ I` for
all `u, v`. -/
theorem commSpan_le_iff {I : Submodule R U} :
    commSpan mul ≤ I ↔ ∀ u v : U, commBracket mul u v ∈ I := by
  rw [commSpan_def, Submodule.span_le]
  refine ⟨fun h u v ↦ h ⟨u, v, rfl⟩, fun h z hz ↦ ?_⟩
  rcases hz with ⟨u, v, rfl⟩
  exact h u v

/-- Every commutator lies in the product submodule: `commSpan mul ≤ mulSpan mul`. -/
theorem commSpan_le_mulSpan : commSpan mul ≤ mulSpan mul :=
  (commSpan_le_iff mul).mpr fun u v ↦
    (mulSpan mul).sub_mem (mul_mem_mulSpan mul u v) (mul_mem_mulSpan mul v u)

/-- Polarization identity `2 • mul u v = commBracket mul u v + (mul u v + mul v u)`. -/
theorem two_nsmul_mul_eq_commBracket_add_symm (u v : U) :
    (2 : ℕ) • mul u v = commBracket mul u v + (mul u v + mul v u) := by
  rw [two_nsmul, commBracket_apply]; abel

/-- When `2` is invertible in `R`, the product submodule splits as the sum of the commutator and
symmetrized submodules: `commSpan mul ⊔ symmSpan mul = mulSpan mul`. -/
theorem commSpan_sup_symmSpan_eq_mulSpan [Invertible (2 : R)] :
    commSpan mul ⊔ symmSpan mul = mulSpan mul := by
  refine le_antisymm (sup_le (commSpan_le_mulSpan mul) (symmSpan_le_mulSpan mul)) ?_
  rw [mulSpan_le_iff]
  intro u v
  have hmem : (2 : R) • mul u v ∈ commSpan mul ⊔ symmSpan mul := by
    have h2 : (2 : R) • mul u v = commBracket mul u v + (mul u v + mul v u) := by
      rw [two_smul, commBracket_apply]; abel
    rw [h2]
    exact Submodule.add_mem_sup (commBracket_mem_commSpan mul u v)
      (add_mul_swap_mem_symmSpan mul u v)
  have hscaled := (commSpan mul ⊔ symmSpan mul).smul_mem (⅟(2 : R)) hmem
  rwa [invOf_smul_smul] at hscaled

end SubmodulesRing

/-! ### 2. Orthogonal Complement Characterization and Left-Invariant Forms -/

section OrthogonalMulSpan

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
variable {mul : U →ₗ[R] U →ₗ[R] U} {ω : LinearMap.BilinForm R U}

/-- Left-invariance expressed as skew-adjointness of every left multiplication operator `L_u`:
`ω (mul u v) w = -ω v (mul u w)`. -/
theorem apply_mul_left_eq_neg_apply_mul_right
    (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0) (u v w : U) :
    ω (mul u v) w = -ω v (mul u w) :=
  eq_neg_of_add_eq_zero_left (hinv u v w)

/-- For an alternating left-invariant form `ω`, `(v, w) ↦ ω (mul u v) w` is symmetric:
`ω (mul u v) w = ω (mul u w) v`. -/
theorem apply_mul_comm_right (halt : ω.IsAlt)
    (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0) (u v w : U) :
    ω (mul u v) w = ω (mul u w) v := by
  rw [apply_mul_left_eq_neg_apply_mul_right hinv u v w, halt.neg_eq]

/-- **Two-cocycle identity**: for an alternating left-invariant form `ω`, the cyclic sum of
`ω (commBracket mul u v) w` vanishes identically. -/
theorem apply_commBracket_cyclicSum_eq_zero (halt : ω.IsAlt)
    (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0) (x y z : U) :
    cyclicSum (fun u v w ↦ ω (commBracket mul u v) w) x y z = 0 := by
  simp only [cyclicSum_apply, commBracket_apply, map_sub, LinearMap.sub_apply]
  rw [apply_mul_comm_right halt hinv x y z, apply_mul_comm_right halt hinv y z x,
    apply_mul_comm_right halt hinv z x y]
  abel

/-- **Orthogonal complement of `U · U`**: for a nondegenerate left-invariant bilinear form `ω`
(`ω (mul u v) w + ω v (mul u w) = 0`), an element `u` belongs to `ω.orthogonal (mulSpan mul)` if
and only if its right multiplication operator `rightMul mul u` vanishes identically. -/
theorem mem_orthogonal_mulSpan_iff (hnd : ω.Nondegenerate)
    (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0) (u : U) :
    u ∈ ω.orthogonal (mulSpan mul) ↔ rightMul mul u = 0 := by
  constructor
  · intro hu
    ext v
    simp only [rightMul_apply, LinearMap.zero_apply]
    refine hnd.2 (mul v u) fun w ↦ ?_
    have hvw : ω (mul v w) u = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hu) (mul v w) (mul_mem_mulSpan mul v w)
    have hstep := hinv v w u
    rwa [hvw, zero_add] at hstep
  · intro hru
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro z hz
    have hle : mulSpan mul ≤ LinearMap.ker (ω.flip u) := by
      rw [mulSpan_le_iff]
      intro v w
      rw [LinearMap.mem_ker]
      change ω (mul v w) u = 0
      have hru_v : mul v u = 0 := by
        simpa [rightMul_apply] using LinearMap.congr_fun hru v
      have hstep := hinv v w u
      rwa [hru_v, map_zero, add_zero] at hstep
    exact LinearMap.mem_ker.mp (hle hz)

end OrthogonalMulSpan

/-! ### 3. Abelian Symplectic Left-Symmetric Algebras -/

section AbelianSymplecticLSA

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
variable {mul : U →ₗ[R] U →ₗ[R] U} {ω : LinearMap.BilinForm R U}

/-- In an abelian left-symmetric algebra equipped with a nondegenerate left-invariant bilinear
form `ω`, twice every right multiplication by a product vanishes:
`2 • rightMul mul (mul u v) = 0`, in arbitrary characteristic. -/
theorem IsLeftSymmetric.two_nsmul_rightMul_mul_eq_zero_of_commBracket_eq_zero
    (hls : IsLeftSymmetric mul) (hcomm : ∀ u v : U, commBracket mul u v = 0)
    (hnd : ω.Nondegenerate) (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    (u v : U) :
    (2 : ℕ) • rightMul mul (mul u v) = 0 := by
  have hassoc : IsAssociative mul := hls.isAssociative_of_commBracket_eq_zero hcomm
  have hcm : ∀ x y : U, mul x y = mul y x := fun x y ↦ sub_eq_zero.mp (hcomm x y)
  ext w
  simp only [LinearMap.smul_apply, rightMul_apply, LinearMap.zero_apply]
  refine hnd.1 ((2 : ℕ) • mul w (mul u v)) fun x ↦ ?_
  rw [map_nsmul, LinearMap.smul_apply, two_nsmul]
  have hdouble : ω (mul w (mul u v)) x = -ω (mul w (mul u v)) x := by
    calc
      ω (mul w (mul u v)) x = -ω (mul u v) (mul w x) :=
        apply_mul_left_eq_neg_apply_mul_right hinv w (mul u v) x
      _ = ω v (mul u (mul w x)) := by
        rw [apply_mul_left_eq_neg_apply_mul_right hinv u v (mul w x), neg_neg]
      _ = ω v (mul (mul w u) x) := by rw [← hassoc u w x, hcm u w]
      _ = -ω (mul (mul w u) v) x := eq_neg_of_add_eq_zero_right (hinv (mul w u) v x)
      _ = -ω (mul w (mul u v)) x := by rw [hassoc w u v]
  conv_lhs => rhs; rw [hdouble]
  exact add_neg_cancel _

/-- Under `2`-cancellativity on `U`, every triple product vanishes in an abelian left-symmetric
algebra with a nondegenerate left-invariant bilinear form: `mul (mul u v) w = 0`. -/
theorem IsLeftSymmetric.mul_mul_eq_zero_of_commBracket_eq_zero
    (hls : IsLeftSymmetric mul) (hcomm : ∀ u v : U, commBracket mul u v = 0)
    (hnd : ω.Nondegenerate) (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    (h2 : IsSMulRegular U (2 : ℕ)) (u v w : U) :
    mul (mul u v) w = 0 := by
  have hcm : ∀ x y : U, mul x y = mul y x := fun x y ↦ sub_eq_zero.mp (hcomm x y)
  have hzero := LinearMap.congr_fun
    (hls.two_nsmul_rightMul_mul_eq_zero_of_commBracket_eq_zero hcomm hnd hinv u v) w
  simp only [LinearMap.smul_apply, rightMul_apply, LinearMap.zero_apply] at hzero
  have hw : mul w (mul u v) = 0 := h2 (by simpa only [smul_zero] using hzero)
  rwa [hcm w (mul u v)] at hw

/-- Under `2`-cancellativity on `U`, the triple-product submodule `mulCubeSpan mul` vanishes in
an abelian left-symmetric algebra with a nondegenerate left-invariant form `ω`. -/
theorem IsLeftSymmetric.mulCubeSpan_eq_bot_of_commBracket_eq_zero
    (hls : IsLeftSymmetric mul) (hcomm : ∀ u v : U, commBracket mul u v = 0)
    (hnd : ω.Nondegenerate) (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    (h2 : IsSMulRegular U (2 : ℕ)) :
    mulCubeSpan mul = ⊥ :=
  (mulCubeSpan_eq_bot_iff mul).mpr fun u v w ↦
    hls.mul_mul_eq_zero_of_commBracket_eq_zero hcomm hnd hinv h2 u v w

/-- Under `2`-cancellativity on `U`, the product submodule `mulSpan mul` of an abelian
left-symmetric algebra with nondegenerate left-invariant form `ω` is isotropic for `ω`. -/
theorem IsLeftSymmetric.isIsotropic_mulSpan_of_commBracket_eq_zero
    (hls : IsLeftSymmetric mul) (hcomm : ∀ u v : U, commBracket mul u v = 0)
    (hnd : ω.Nondegenerate) (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    (h2 : IsSMulRegular U (2 : ℕ)) :
    PaperLib.LinearMap.BilinForm.IsIsotropic ω (mulSpan mul) := by
  have hcm : ∀ x y : U, mul x y = mul y x := fun x y ↦ sub_eq_zero.mp (hcomm x y)
  rw [PaperLib.LinearMap.BilinForm.isIsotropic_iff_le, mulSpan_le_iff]
  intro u v
  rw [mem_orthogonal_mulSpan_iff hnd hinv]
  ext w
  simp only [rightMul_apply, LinearMap.zero_apply]
  rw [hcm w (mul u v)]
  exact hls.mul_mul_eq_zero_of_commBracket_eq_zero hcomm hnd hinv h2 u v w

/-- For an abelian `2`-cancellative left-symmetric algebra with nondegenerate left-invariant form
`ω`, `mulSpan mul` is Lagrangian if and only if it is coisotropic. -/
theorem IsLeftSymmetric.isLagrangian_mulSpan_iff_isCoisotropic
    (hls : IsLeftSymmetric mul) (hcomm : ∀ u v : U, commBracket mul u v = 0)
    (hnd : ω.Nondegenerate) (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    (h2 : IsSMulRegular U (2 : ℕ)) :
    PaperLib.LinearMap.BilinForm.IsLagrangian ω (mulSpan mul) ↔
      PaperLib.LinearMap.BilinForm.IsCoisotropic ω (mulSpan mul) := by
  rw [PaperLib.LinearMap.BilinForm.isLagrangian_iff_isIsotropic_and_isCoisotropic]
  exact and_iff_right (hls.isIsotropic_mulSpan_of_commBracket_eq_zero hcomm hnd hinv h2)

/-- Variant of `IsLeftSymmetric.mulCubeSpan_eq_bot_of_commBracket_eq_zero` when `2` is invertible
in the base ring `R`. -/
theorem IsLeftSymmetric.mulCubeSpan_eq_bot_of_commBracket_eq_zero_of_invertible_two
    [Invertible (2 : R)]
    (hls : IsLeftSymmetric mul) (hcomm : ∀ u v : U, commBracket mul u v = 0)
    (hnd : ω.Nondegenerate) (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0) :
    mulCubeSpan mul = ⊥ :=
  hls.mulCubeSpan_eq_bot_of_commBracket_eq_zero hcomm hnd hinv
    (isSMulRegular_two_of_invertible (R := R) (U := U))

/-- Variant of `IsLeftSymmetric.isIsotropic_mulSpan_of_commBracket_eq_zero` when `2` is
invertible in the base ring `R`. -/
theorem IsLeftSymmetric.isIsotropic_mulSpan_of_commBracket_eq_zero_of_invertible_two
    [Invertible (2 : R)]
    (hls : IsLeftSymmetric mul) (hcomm : ∀ u v : U, commBracket mul u v = 0)
    (hnd : ω.Nondegenerate) (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0) :
    PaperLib.LinearMap.BilinForm.IsIsotropic ω (mulSpan mul) :=
  hls.isIsotropic_mulSpan_of_commBracket_eq_zero hcomm hnd hinv
    (isSMulRegular_two_of_invertible (R := R) (U := U))

end AbelianSymplecticLSA

/-! ### 4. Symplectic Associative Algebras -/

section SymplecticAssociative

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
variable {mul : U →ₗ[R] U →ₗ[R] U} {ω : LinearMap.BilinForm R U}

/-- In any associative `R`-bilinear algebra, left multiplication is multiplicative:
`leftMul mul (mul u v) = leftMul mul u ∘ₗ leftMul mul v`. -/
theorem IsAssociative.leftMul_mul (hassoc : IsAssociative mul) (u v : U) :
    leftMul mul (mul u v) = leftMul mul u ∘ₗ leftMul mul v := by
  ext w
  exact hassoc u v w

/-- In an associative algebra with nondegenerate left-invariant bilinear form `ω`, left
multiplication on products is skew-symmetric: `leftMul mul (mul u v) = -leftMul mul (mul v u)`. -/
theorem IsAssociative.leftMul_mul_eq_neg_swap_of_symplectic (hassoc : IsAssociative mul)
    (hnd : ω.Nondegenerate) (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    (u v : U) :
    leftMul mul (mul u v) = -leftMul mul (mul v u) := by
  ext w
  simp only [leftMul_apply, LinearMap.neg_apply]
  have hsum (x : U) : ω (mul (mul u v) w) x + ω (mul (mul v u) w) x = 0 := by
    have h1 : ω (mul (mul u v) w) x = ω w (mul (mul v u) x) := by
      rw [hassoc u v w, apply_mul_left_eq_neg_apply_mul_right hinv u (mul v w) x,
        apply_mul_left_eq_neg_apply_mul_right hinv v w (mul u x), neg_neg, hassoc v u x]
    rw [h1, apply_mul_left_eq_neg_apply_mul_right hinv (mul v u) w x, add_neg_cancel]
  have hmem : mul (mul u v) w + mul (mul v u) w = 0 :=
    hnd.1 (mul (mul u v) w + mul (mul v u) w) fun x ↦ by
      rw [map_add, LinearMap.add_apply]; exact hsum x
  exact eq_neg_of_add_eq_zero_left hmem

/-- In an associative algebra with nondegenerate left-invariant form `ω`, twice every left
multiplication by a triple product vanishes: `2 • leftMul mul (mul (mul u v) w) = 0`. -/
theorem IsAssociative.two_nsmul_leftMul_mul_mul_eq_zero_of_symplectic
    (hassoc : IsAssociative mul) (hnd : ω.Nondegenerate)
    (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0) (u v w : U) :
    (2 : ℕ) • leftMul mul (mul (mul u v) w) = 0 := by
  have hskew := hassoc.leftMul_mul_eq_neg_swap_of_symplectic hnd hinv
  have hdouble : leftMul mul (mul (mul u v) w) = -leftMul mul (mul (mul u v) w) := by
    calc
      leftMul mul (mul (mul u v) w) = -leftMul mul (mul w (mul u v)) := hskew (mul u v) w
      _ = -leftMul mul (mul (mul w u) v) := by rw [hassoc w u v]
      _ = leftMul mul (mul (mul v w) u) := by rw [hskew (mul w u) v, neg_neg, hassoc v w u]
      _ = -leftMul mul (mul u (mul v w)) := hskew (mul v w) u
      _ = -leftMul mul (mul (mul u v) w) := by rw [hassoc u v w]
  rw [two_nsmul]
  conv_lhs => rhs; rw [hdouble]
  exact add_neg_cancel _

/-- Under `2`-cancellativity on `U`, every four-fold product vanishes in an associative algebra
with nondegenerate left-invariant form `ω`: `mul (mul (mul u v) w) x = 0`. -/
theorem IsAssociative.mul_mul_mul_eq_zero_of_symplectic (hassoc : IsAssociative mul)
    (hnd : ω.Nondegenerate) (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    (h2 : IsSMulRegular U (2 : ℕ)) (u v w x : U) :
    mul (mul (mul u v) w) x = 0 := by
  have hzero := LinearMap.congr_fun
    (hassoc.two_nsmul_leftMul_mul_mul_eq_zero_of_symplectic hnd hinv u v w) x
  simp only [LinearMap.smul_apply, leftMul_apply, LinearMap.zero_apply] at hzero
  exact h2 (by simpa only [smul_zero] using hzero)

/-- Under `2`-cancellativity on `U`, every element `z ∈ mulCubeSpan mul` annihilates `U` on
both the left and the right: `leftMul mul z = 0 ∧ rightMul mul z = 0`. -/
theorem IsAssociative.leftMul_and_rightMul_eq_zero_of_mem_mulCubeSpan
    (hassoc : IsAssociative mul) (hnd : ω.Nondegenerate)
    (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    (h2 : IsSMulRegular U (2 : ℕ)) {z : U} (hz : z ∈ mulCubeSpan mul) :
    leftMul mul z = 0 ∧ rightMul mul z = 0 := by
  have hfour := hassoc.mul_mul_mul_eq_zero_of_symplectic hnd hinv h2
  have hleft_sub : mulCubeSpan mul ≤ LinearMap.ker (mul : U →ₗ[R] Module.End R U) := by
    rw [mulCubeSpan_le_iff]
    intro u v w
    rw [LinearMap.mem_ker]
    ext x
    exact hfour u v w x
  have hright_sub : mulCubeSpan mul ≤ LinearMap.ker (mul.flip : U →ₗ[R] Module.End R U) := by
    rw [mulCubeSpan_le_iff]
    intro u v w
    rw [LinearMap.mem_ker]
    ext x
    simp only [LinearMap.flip_apply, LinearMap.zero_apply]
    calc
      mul x (mul (mul u v) w) = mul (mul x (mul u v)) w := (hassoc x (mul u v) w).symm
      _ = mul (mul (mul x u) v) w := by rw [← hassoc x u v]
      _ = 0 := hfour x u v w
  exact ⟨LinearMap.mem_ker.mp (hleft_sub hz), LinearMap.mem_ker.mp (hright_sub hz)⟩

/-- Under `2`-cancellativity on `U`, the cube submodule satisfies
`mulCubeSpan mul ≤ mulSpan mul ⊓ ω.orthogonal (mulSpan mul)`. -/
theorem IsAssociative.mulCubeSpan_le_mulSpan_inf_orthogonal (hassoc : IsAssociative mul)
    (hnd : ω.Nondegenerate) (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    (h2 : IsSMulRegular U (2 : ℕ)) :
    mulCubeSpan mul ≤ mulSpan mul ⊓ ω.orthogonal (mulSpan mul) := by
  refine le_inf (mulCubeSpan_le_mulSpan mul) fun z hz ↦ ?_
  rw [mem_orthogonal_mulSpan_iff hnd hinv]
  exact (hassoc.leftMul_and_rightMul_eq_zero_of_mem_mulCubeSpan hnd hinv h2 hz).2

/-- In an associative algebra with nondegenerate left-invariant form `ω` (without any
characteristic restriction), `(U · U)^⊥` annihilates `U · U` on the left. -/
theorem IsAssociative.mul_eq_zero_of_mem_orthogonal_mulSpan_of_mem_mulSpan
    (hassoc : IsAssociative mul) (hnd : ω.Nondegenerate)
    (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    {x y : U} (hx : x ∈ ω.orthogonal (mulSpan mul)) (hy : y ∈ mulSpan mul) :
    mul x y = 0 := by
  have hrx : rightMul mul x = 0 := (mem_orthogonal_mulSpan_iff hnd hinv x).mp hx
  have hspan : mulSpan mul ≤ LinearMap.ker (leftMul mul x) := by
    rw [mulSpan_le_iff]
    intro u v
    rw [LinearMap.mem_ker, leftMul_apply]
    refine hnd.1 (mul x (mul u v)) fun w ↦ ?_
    have hux : mul u x = 0 := by simpa [rightMul_apply] using LinearMap.congr_fun hrx u
    rw [apply_mul_left_eq_neg_apply_mul_right hinv x (mul u v) w,
      apply_mul_left_eq_neg_apply_mul_right hinv u v (mul x w), neg_neg,
      ← hassoc u x w, hux, map_zero, LinearMap.zero_apply, map_zero]
  exact LinearMap.mem_ker.mp (hspan hy)

/-- In an associative algebra with nondegenerate left-invariant form `ω`,
`ω.orthogonal (mulSpan mul)` is closed under right multiplication by arbitrary elements of `U`. -/
theorem IsAssociative.mul_mem_orthogonal_mulSpan
    (hassoc : IsAssociative mul) (hnd : ω.Nondegenerate)
    (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    (u : U) {x : U} (hx : x ∈ ω.orthogonal (mulSpan mul)) :
    mul x u ∈ ω.orthogonal (mulSpan mul) := by
  have hrx : rightMul mul x = 0 := (mem_orthogonal_mulSpan_iff hnd hinv x).mp hx
  rw [mem_orthogonal_mulSpan_iff hnd hinv]
  ext v
  simp only [rightMul_apply, LinearMap.zero_apply, ← hassoc v x u]
  have hvx : mul v x = 0 := by simpa [rightMul_apply] using LinearMap.congr_fun hrx v
  rw [hvx, map_zero, LinearMap.zero_apply]

/-- In an associative algebra with nondegenerate left-invariant form `ω`,
`J = mulSpan mul ⊔ ω.orthogonal (mulSpan mul)` is a two-sided ideal for `mul`. -/
theorem IsAssociative.isTwoSidedIdeal_mulSpan_sup_orthogonal
    (hassoc : IsAssociative mul) (hnd : ω.Nondegenerate)
    (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0) :
    IsTwoSidedIdeal mul (mulSpan mul ⊔ ω.orthogonal (mulSpan mul)) := by
  intro u z hz
  obtain ⟨a, _, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
  refine ⟨Submodule.mem_sup_left (mul_mem_mulSpan mul u (a + b)), ?_⟩
  rw [map_add, LinearMap.add_apply]
  exact Submodule.add_mem_sup (mul_mem_mulSpan mul a u)
    (hassoc.mul_mem_orthogonal_mulSpan hnd hinv u hb)

/-- Under `2`-cancellativity on `U`, `(U · U) · (U · U) = 0` in an associative algebra with
nondegenerate left-invariant form `ω`. -/
theorem IsAssociative.mul_eq_zero_of_mem_mulSpan (hassoc : IsAssociative mul)
    (hnd : ω.Nondegenerate) (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    (h2 : IsSMulRegular U (2 : ℕ)) {x y : U} (hx : x ∈ mulSpan mul) (hy : y ∈ mulSpan mul) :
    mul x y = 0 := by
  have hfour := hassoc.mul_mul_mul_eq_zero_of_symplectic hnd hinv h2
  have hsub_right : mulSpan mul ≤ LinearMap.ker (leftMul mul x) := by
    rw [mulSpan_le_iff]
    intro u v
    rw [LinearMap.mem_ker, leftMul_apply]
    have hsub_left : mulSpan mul ≤ LinearMap.ker (rightMul mul (mul u v)) := by
      rw [mulSpan_le_iff]
      intro a b
      rw [LinearMap.mem_ker, rightMul_apply, ← hassoc (mul a b) u v]
      exact hfour a b u v
    simpa [rightMul_apply] using LinearMap.mem_ker.mp (hsub_left hx)
  exact LinearMap.mem_ker.mp (hsub_right hy)

/-- Under `2`-cancellativity on `U`, the coisotropic two-sided ideal
`J = mulSpan mul ⊔ ω.orthogonal (mulSpan mul)` has identically zero multiplication: `mul x y = 0`
for all `x, y ∈ J`. -/
theorem IsAssociative.mul_eq_zero_of_mem_mulSpan_sup_orthogonal
    (hassoc : IsAssociative mul) (hnd : ω.Nondegenerate)
    (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    (h2 : IsSMulRegular U (2 : ℕ))
    {x y : U} (hx : x ∈ mulSpan mul ⊔ ω.orthogonal (mulSpan mul))
    (hy : y ∈ mulSpan mul ⊔ ω.orthogonal (mulSpan mul)) :
    mul x y = 0 := by
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
  have h11 : mul x₁ y₁ = 0 := hassoc.mul_eq_zero_of_mem_mulSpan hnd hinv h2 hx₁ hy₁
  have hry₂ : rightMul mul y₂ = 0 := (mem_orthogonal_mulSpan_iff hnd hinv y₂).mp hy₂
  have h12 : mul x₁ y₂ = 0 := by simpa [rightMul_apply] using LinearMap.congr_fun hry₂ x₁
  have h21 : mul x₂ y₁ = 0 :=
    hassoc.mul_eq_zero_of_mem_orthogonal_mulSpan_of_mem_mulSpan hnd hinv hx₂ hy₁
  have h22 : mul x₂ y₂ = 0 := by simpa [rightMul_apply] using LinearMap.congr_fun hry₂ x₂
  simp only [map_add, LinearMap.add_apply, h11, h12, h21, h22, add_zero]

/-- Variant of `IsAssociative.mul_eq_zero_of_mem_mulSpan_sup_orthogonal` when `2` is invertible
in the base ring `R`. -/
theorem IsAssociative.mul_eq_zero_of_mem_mulSpan_sup_orthogonal_of_invertible_two
    [Invertible (2 : R)]
    (hassoc : IsAssociative mul) (hnd : ω.Nondegenerate)
    (hinv : ∀ u v w : U, ω (mul u v) w + ω v (mul u w) = 0)
    {x y : U} (hx : x ∈ mulSpan mul ⊔ ω.orthogonal (mulSpan mul))
    (hy : y ∈ mulSpan mul ⊔ ω.orthogonal (mulSpan mul)) :
    mul x y = 0 :=
  hassoc.mul_eq_zero_of_mem_mulSpan_sup_orthogonal hnd hinv
    (isSMulRegular_two_of_invertible (R := R) (U := U)) hx hy

end SymplecticAssociative

/-! ### 5. Characteristic-Free Two-Dimensional Symplectic Witnesses -/

section Witnesses

variable (R : Type*) [CommRing R]

/-- Standard symplectic alternating bilinear form `ω((x₁, x₂), (y₁, y₂)) = x₁ * y₂ - x₂ * y₁` on
`R × R`. -/
def stdSympFormProd : LinearMap.BilinForm R (R × R) :=
  (LinearMap.mul R R).compl₁₂ (LinearMap.fst R R R) (LinearMap.snd R R R) -
    (LinearMap.mul R R).compl₁₂ (LinearMap.snd R R R) (LinearMap.fst R R R)

/-- Definitional unfolding of `LinearMap.stdSympFormProd`. -/
theorem stdSympFormProd_def :
    stdSympFormProd R =
      (LinearMap.mul R R).compl₁₂ (LinearMap.fst R R R) (LinearMap.snd R R R) -
        (LinearMap.mul R R).compl₁₂ (LinearMap.snd R R R) (LinearMap.fst R R R) := rfl

/-- Evaluation formula for `LinearMap.stdSympFormProd`. -/
@[simp, grind =] theorem stdSympFormProd_apply (x y : R × R) :
    stdSympFormProd R x y = x.1 * y.2 - x.2 * y.1 := rfl

/-- `stdSympFormProd R` is alternating over every commutative ring `R`. -/
theorem isAlt_stdSympFormProd : (stdSympFormProd R).IsAlt := fun x ↦ by
  simp only [stdSympFormProd_apply, mul_comm, sub_self]

/-- `stdSympFormProd R` is nondegenerate over every commutative ring `R`. -/
theorem nondegenerate_stdSympFormProd : (stdSympFormProd R).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 := hx (0, 1)
    have h2 := hx (1, 0)
    simp only [stdSympFormProd_apply, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    exact Prod.ext h1 h2
  · have h1 := hy (0, 1)
    have h2 := hy (1, 0)
    simp only [stdSympFormProd_apply, zero_mul, one_mul, zero_sub, neg_eq_zero, sub_zero] at h1 h2
    exact Prod.ext h1 h2

/-- Two-dimensional abelian symplectic associative multiplication `(x₁, x₂) · (y₁, y₂) =
(x₂ * y₂, 0)` on `R × R` (`e₂ · e₂ = e₁`). -/
def abelianSympAssocMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun x :=
    { toFun := fun y ↦ (x.2 * y.2, 0)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp [mul_add]
      map_smul' := fun r y ↦ by ext <;> simp [mul_left_comm] }
  map_add' x₁ x₂ := by apply LinearMap.ext; intro y; ext <;> simp [add_mul]
  map_smul' r x := by apply LinearMap.ext; intro y; ext <;> simp [mul_assoc]

/-- Evaluation formula for `LinearMap.abelianSympAssocMul`. -/
@[simp, grind =] theorem abelianSympAssocMul_apply (x y : R × R) :
    abelianSympAssocMul R x y = (x.2 * y.2, 0) := rfl

/-- `abelianSympAssocMul R` is associative over every commutative ring `R`. -/
theorem isAssociative_abelianSympAssocMul : IsAssociative (abelianSympAssocMul R) :=
  fun _ _ _ ↦ by ext <;> simp

/-- `abelianSympAssocMul R` is left-symmetric over every commutative ring `R`. -/
theorem isLeftSymmetric_abelianSympAssocMul : IsLeftSymmetric (abelianSympAssocMul R) :=
  isLeftSymmetric_of_isAssociative (isAssociative_abelianSympAssocMul R)

/-- `abelianSympAssocMul R` has identically zero commutator bracket over every commutative ring
`R`. -/
theorem commBracket_abelianSympAssocMul (u v : R × R) :
    commBracket (abelianSympAssocMul R) u v = 0 := by
  ext <;> simp [commBracket_apply, mul_comm]

/-- `stdSympFormProd R` is left-invariant for `abelianSympAssocMul R`. -/
theorem leftInvariant_stdSympFormProd_abelianSympAssocMul (u v w : R × R) :
    stdSympFormProd R (abelianSympAssocMul R u v) w +
      stdSympFormProd R v (abelianSympAssocMul R u w) = 0 := by
  simp only [stdSympFormProd_apply, abelianSympAssocMul_apply]
  ring

/-- Over every commutative ring `R`, `mulSpan (abelianSympAssocMul R)` is Lagrangian for
`stdSympFormProd R`. -/
theorem isLagrangian_mulSpan_abelianSympAssocMul :
    PaperLib.LinearMap.BilinForm.IsLagrangian (stdSympFormProd R)
      (mulSpan (abelianSympAssocMul R)) := by
  rw [PaperLib.LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq]
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff]
  have hker : mulSpan (abelianSympAssocMul R) ≤ LinearMap.ker (LinearMap.snd R R R) :=
    (mulSpan_le_iff _).mpr fun a b ↦ by simp
  refine ⟨fun hx ↦ ?_, fun hx z hz ↦ ?_⟩
  · have hx2 : x.2 = 0 := by
      simpa using hx (abelianSympAssocMul R (0, 1) (0, 1))
        (mul_mem_mulSpan (abelianSympAssocMul R) (0, 1) (0, 1))
    have hmem : (x.1, (0 : R)) ∈ mulSpan (abelianSympAssocMul R) := by
      simpa using mul_mem_mulSpan (abelianSympAssocMul R) (0, x.1) (0, 1)
    rwa [show x = (x.1, (0 : R)) from Prod.ext rfl hx2]
  · have hx2 : x.2 = 0 := LinearMap.mem_ker.mp (hker hx)
    have hz2 : z.2 = 0 := LinearMap.mem_ker.mp (hker hz)
    simp [hx2, hz2]

/-- Over any nontrivial commutative ring `R`, `abelianSympAssocMul R` satisfies
`mulSpan ≠ ⊥`, `mulCubeSpan = ⊥`, and `IsIsotropic (mulSpan)` for `stdSympFormProd R`. -/
theorem abelianSympAssocMul_witness_properties [Nontrivial R] :
    mulSpan (abelianSympAssocMul R) ≠ ⊥ ∧
      mulCubeSpan (abelianSympAssocMul R) = ⊥ ∧
      PaperLib.LinearMap.BilinForm.IsIsotropic (stdSympFormProd R)
        (mulSpan (abelianSympAssocMul R)) := by
  refine ⟨fun hbot ↦ ?_, (mulCubeSpan_eq_bot_iff _).mpr fun _ _ _ ↦ by ext <;> simp,
    (isLagrangian_mulSpan_abelianSympAssocMul R).isIsotropic⟩
  have hmem : ((1 : R), (0 : R)) ∈ mulSpan (abelianSympAssocMul R) := by
    simpa using mul_mem_mulSpan (abelianSympAssocMul R) (0, 1) (0, 1)
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

/-- Two-dimensional non-abelian symplectic left-symmetric multiplication
`(x₁, x₂) · (y₁, y₂) = (x₁ * y₂ - x₂ * y₁, x₂ * y₂)` on `R × R` (`e₁ · e₂ = e₁`,
`e₂ · e₁ = -e₁`, `e₂ · e₂ = e₂`). -/
def nonAbelianSympLSAMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun x :=
    { toFun := fun y ↦ (x.1 * y.2 - x.2 * y.1, x.2 * y.2)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp <;> ring
      map_smul' := fun r y ↦ by ext <;> simp <;> ring }
  map_add' x₁ x₂ := by apply LinearMap.ext; intro y; ext <;> simp <;> ring
  map_smul' r x := by apply LinearMap.ext; intro y; ext <;> simp <;> ring

/-- Evaluation formula for `LinearMap.nonAbelianSympLSAMul`. -/
@[simp, grind =] theorem nonAbelianSympLSAMul_apply (x y : R × R) :
    nonAbelianSympLSAMul R x y = (x.1 * y.2 - x.2 * y.1, x.2 * y.2) := rfl

/-- `nonAbelianSympLSAMul R` is left-symmetric over every commutative ring `R`. -/
theorem isLeftSymmetric_nonAbelianSympLSAMul : IsLeftSymmetric (nonAbelianSympLSAMul R) :=
  fun _ _ _ ↦ by ext <;> simp [mulAssociator_apply] <;> ring

/-- `stdSympFormProd R` is left-invariant for `nonAbelianSympLSAMul R`. -/
theorem leftInvariant_stdSympFormProd_nonAbelianSympLSAMul (u v w : R × R) :
    stdSympFormProd R (nonAbelianSympLSAMul R u v) w +
      stdSympFormProd R v (nonAbelianSympLSAMul R u w) = 0 := by
  simp only [stdSympFormProd_apply, nonAbelianSympLSAMul_apply]
  ring

/-- Over any nontrivial commutative ring `R`, `mulSpan (nonAbelianSympLSAMul R)` is not
isotropic for `stdSympFormProd R`. -/
theorem not_isIsotropic_mulSpan_nonAbelianSympLSAMul [Nontrivial R] :
    ¬ PaperLib.LinearMap.BilinForm.IsIsotropic (stdSympFormProd R)
        (mulSpan (nonAbelianSympLSAMul R)) := by
  intro hiso
  rw [PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall] at hiso
  have h1 : ((1 : R), (0 : R)) ∈ mulSpan (nonAbelianSympLSAMul R) := by
    simpa using mul_mem_mulSpan (nonAbelianSympLSAMul R) (1, 0) (0, 1)
  have h2 : ((0 : R), (1 : R)) ∈ mulSpan (nonAbelianSympLSAMul R) := by
    simpa using mul_mem_mulSpan (nonAbelianSympLSAMul R) (0, 1) (0, 1)
  have h0 := hiso (1, 0) h1 (0, 1) h2
  simp only [stdSympFormProd_apply, mul_one, mul_zero, sub_zero] at h0
  exact one_ne_zero h0

private lemma one_eq_zero_of_one_add_one_eq_zero [Invertible (2 : R)]
    (h : (1 : R) + 1 = 0) : (1 : R) = 0 := by
  have h2 : (2 : R) * 1 = 0 := by rw [← one_add_one_eq_two, add_mul, one_mul]; exact h
  simpa using congrArg (⅟(2 : R) * ·) h2

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`, `nonAbelianSympLSAMul R`
is non-abelian, non-associative, and its product submodule `mulSpan` is not isotropic for
`stdSympFormProd R`. -/
theorem nonAbelianSympLSAMul_witness_properties [Nontrivial R] [Invertible (2 : R)] :
    ¬ IsAssociative (nonAbelianSympLSAMul R) ∧
      (∃ u v : R × R, commBracket (nonAbelianSympLSAMul R) u v ≠ 0) ∧
      ¬ PaperLib.LinearMap.BilinForm.IsIsotropic (stdSympFormProd R)
          (mulSpan (nonAbelianSympLSAMul R)) := by
  refine ⟨fun hassoc ↦ ?_, ⟨(1, 0), (0, 1), fun hcomm ↦ ?_⟩,
    not_isIsotropic_mulSpan_nonAbelianSympLSAMul R⟩
  · have h := congrArg Prod.fst (hassoc (0, 1) (0, 1) (1, 0))
    simp only [nonAbelianSympLSAMul_apply, mul_one, mul_zero, sub_self, zero_sub, mul_neg,
      neg_neg] at h
    have h11 : (1 : R) + 1 = 0 := (congrArg (· + 1) h.symm).trans (neg_add_cancel 1)
    exact one_ne_zero (one_eq_zero_of_one_add_one_eq_zero R h11)
  · have h := congrArg Prod.fst hcomm
    simp only [commBracket_apply, nonAbelianSympLSAMul_apply, Prod.fst_sub, one_mul, zero_mul,
      sub_zero, zero_sub, sub_neg_eq_add, Prod.fst_zero] at h
    exact one_ne_zero (one_eq_zero_of_one_add_one_eq_zero R h)

end Witnesses

end LinearMap
