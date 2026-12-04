module

public import PaperLib.Algebra.NonAssociative.MockPoisson.PowerSeries
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssociative.Variety

/-!
# Mock-Lie (Jacobi–Jordan) Algebras, Representations, Engel Theorem, and Nilpotency

Coordinate-free theory of mock-Lie (Jacobi–Jordan) brackets `B : A →ₗ[R] A →ₗ[R] A` over
commutative rings `R`, left-multiplication operator identities, mock-Lie representations, the
mock-Lie Engel theorem, the Burde–Fialowski nilpotency theorem, and characteristic sharpness
witnesses.

## Main definitions

- `PaperLib.LinearMap.IsMockLieBracket`: mock-Lie (Jacobi–Jordan) bracket predicate.
- `PaperLib.LinearMap.IsMockLieRep`: mock-Lie representation predicate.
- `PaperLib.LinearMap.quotientLeftMul`: quotient left-multiplication action on `A ⧸ S`.
- `PaperLib.LinearMap.nilMockLieRat`: positive 3-dimensional nilpotent mock-Lie algebra over `ℚ`.
- `PaperLib.LinearMap.charTwoMockLie`: 2-dimensional non-nilpotent mock-Lie algebra over `ZMod 2`.

## Main results

- `PaperLib.LinearMap.IsMockLieBracket.restrict`, `PaperLib.LinearMap.IsMockLieBracket.quotient`,
  `PaperLib.LinearMap.isMockLieBracket_iff_satisfiesIdentities_jacobiJordan`:
  subalgebra restriction, ideal quotient, and variety bridge.
- `PaperLib.LinearMap.IsMockLieBracket.three_nsmul_apply_apply_self`,
  `PaperLib.LinearMap.IsMockLieBracket.apply_apply_self_eq_zero`,
  `PaperLib.LinearMap.IsMockLieBracket.leftMul_apply_eq`,
  `PaperLib.LinearMap.IsMockLieBracket.leftMul_apply_self`,
  `PaperLib.LinearMap.IsMockLieBracket.leftMul_cube_eq_zero`,
  `PaperLib.LinearMap.IsMockLieBracket.isNilpotent_leftMul`,
  `PaperLib.LinearMap.IsMockLieBracket.apply_self_self`:
  left-multiplication and cubic identities.
- `PaperLib.LinearMap.IsMockLieBracket.isMockLieRep_leftMul`,
  `PaperLib.LinearMap.IsMockLieRep.restrict`, `PaperLib.LinearMap.IsMockLieRep.quotientLeftMul`:
  adjoint, restricted, and quotient mock-Lie representations.
- `PaperLib.LinearMap.IsMockLieBracket.exists_forall_apply_eq_zero`:
  Mock-Lie Engel theorem over fields with `2 ≠ 0` and `3 ≠ 0`.
- `PaperLib.LinearMap.IsMockLieBracket.exists_powerSeries_eq_bot`,
  `PaperLib.LinearMap.IsMockLieBracket.exists_powerSeries_eq_bot_of_charZero`:
  Burde–Fialowski nilpotency theorem for finite-dimensional mock-Lie algebras.
- `PaperLib.LinearMap.nilMockLieRat_isMockLieBracket_and_powerSeries`,
  `PaperLib.LinearMap.charTwoMockLie_isMockLieBracket_and_powerSeries_ne_bot`,
  `PaperLib.LinearMap.isMockLieBracket_mul_zmodThree_and_powerSeries_ne_bot`:
  positive 3-dimensional nilpotent witness over `ℚ` and characteristic-`2`/`3` sharpness examples.

## References

- D. Burde and A. Fialowski, *Jacobi–Jordan algebras*, Linear Algebra Appl. 459 (2014), 586–594,
  DOI `10.1016/j.laa.2014.07.034`.
- P. Zusmanovich, *Special and exceptional mock-Lie algebras*, Linear Algebra Appl. 518 (2017),
  79–96, DOI `10.1016/j.laa.2016.12.029`.
-/

public section

namespace PaperLib.LinearMap

/-! ### 1. Mock-Lie Brackets, Subalgebra Restrictions, Quotients, and Variety Bridge -/

section MockLieSemiring

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- An `R`-bilinear map `B : A →ₗ[R] A →ₗ[R] A` is a *mock-Lie (Jacobi–Jordan) bracket* if it is
symmetric and satisfies the cyclic Jacobi identity `B (B x y) z + B (B y z) x + B (B z x) y = 0`.
-/
def IsMockLieBracket (B : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y : A, B x y = B y x) ∧
    (∀ x y z : A, LinearMap.cyclicSum (fun a b c ↦ B (B a b) c) x y z = 0)

/-- Definitional unfolding of `PaperLib.LinearMap.IsMockLieBracket`. -/
theorem isMockLieBracket_def (B : A →ₗ[R] A →ₗ[R] A) :
    IsMockLieBracket B =
      ((∀ x y : A, B x y = B y x) ∧
        (∀ x y z : A, LinearMap.cyclicSum (fun a b c ↦ B (B a b) c) x y z = 0)) := by
  rfl

/-- Characterization of `PaperLib.LinearMap.IsMockLieBracket`. -/
@[grind =] theorem isMockLieBracket_iff {B : A →ₗ[R] A →ₗ[R] A} :
    IsMockLieBracket B ↔
      (∀ x y : A, B x y = B y x) ∧
        (∀ x y z : A, LinearMap.cyclicSum (fun a b c ↦ B (B a b) c) x y z = 0) := by
  rfl

/-- Symmetry `B x y = B y x` of a mock-Lie bracket. -/
theorem IsMockLieBracket.comm {B : A →ₗ[R] A →ₗ[R] A} (hB : IsMockLieBracket B) (x y : A) :
    B x y = B y x := hB.1 x y

/-- Cyclic Jacobi identity `B (B x y) z + B (B y z) x + B (B z x) y = 0` for a mock-Lie
bracket. -/
theorem IsMockLieBracket.jacobi {B : A →ₗ[R] A →ₗ[R] A} (hB : IsMockLieBracket B) (x y z : A) :
    B (B x y) z + B (B y z) x + B (B z x) y = 0 := hB.2 x y z

/-- The zero bilinear map is a mock-Lie bracket. -/
theorem isMockLieBracket_zero : IsMockLieBracket (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp [LinearMap.cyclicSum_apply]⟩

/-- Scalar relation `(3 : ℕ) • B x (B x x) = 0` in any mock-Lie algebra. -/
theorem IsMockLieBracket.three_nsmul_apply_apply_self {B : A →ₗ[R] A →ₗ[R] A}
    (hB : IsMockLieBracket B) (x : A) : (3 : ℕ) • B x (B x x) = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul, hB.comm x (B x x)]
  exact hB.jacobi x x x

/-- Cubic annihilation `B x (B x x) = 0` when `3` is invertible in `R`. -/
theorem IsMockLieBracket.apply_apply_self_eq_zero {B : A →ₗ[R] A →ₗ[R] A}
    (hB : IsMockLieBracket B) [Invertible (3 : R)] (x : A) : B x (B x x) = 0 := by
  have h3 : (3 : R) • B x (B x x) = 0 := by
    rw [← Nat.cast_ofNat (n := 3) (R := R), Nat.cast_smul_eq_nsmul]
    exact hB.three_nsmul_apply_apply_self x
  calc
    B x (B x x) = ⅟(3 : R) • ((3 : R) • B x (B x x)) := (invOf_smul_smul (3 : R) _).symm
    _ = 0 := by rw [h3, smul_zero]

/-- Fourth-power diagonal identity `B (B x x) (B x x) = 0` when `3` is invertible in `R`. -/
theorem IsMockLieBracket.apply_self_self {B : A →ₗ[R] A →ₗ[R] A} (hB : IsMockLieBracket B)
    [Invertible (3 : R)] (x : A) : B (B x x) (B x x) = 0 := by
  have hj := hB.jacobi x x (B x x)
  rw [hB.apply_apply_self_eq_zero x, hB.comm (B x x) x, hB.apply_apply_self_eq_zero x,
    map_zero, LinearMap.zero_apply, add_zero, add_zero] at hj
  exact hj

end MockLieSemiring

section MockLieRing

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Restriction of a mock-Lie bracket `B` to a bilinear subalgebra `S` is a mock-Lie bracket. -/
theorem IsMockLieBracket.restrict {B : A →ₗ[R] A →ₗ[R] A} (hB : IsMockLieBracket B)
    {S : Submodule R A} (hS : IsBilSubalg B S) : IsMockLieBracket (restrictBil B hS) := by
  refine ⟨fun x y ↦ Subtype.ext (by simp only [restrictBil_apply]; exact hB.comm x.1 y.1),
    fun x y z ↦ Subtype.ext ?_⟩
  simp only [LinearMap.cyclicSum_apply, Submodule.coe_add, restrictBil_apply, Submodule.coe_zero]
  exact hB.jacobi x.1 y.1 z.1

/-- Quotient of a mock-Lie bracket `B` by a bilinear ideal `I` is a mock-Lie bracket. -/
theorem IsMockLieBracket.quotient {B : A →ₗ[R] A →ₗ[R] A} (hB : IsMockLieBracket B)
    {I : Submodule R A} (hI : IsBilIdeal B I) : IsMockLieBracket (quotientBil B hI) := by
  refine ⟨fun q₁ q₂ ↦ ?_, fun q₁ q₂ q₃ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁
    obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    rw [quotientBil_mk_mk, quotientBil_mk_mk, hB.comm x y]
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁
    obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    simp only [LinearMap.cyclicSum_apply, quotientBil_mk_mk, ← map_add, hB.jacobi x y z, map_zero]

/-- Bridge to polynomial varieties: `B` is a mock-Lie bracket if and only if
`LinearMap.BilinAlg B` satisfies `FreeNonUnitalNonAssocAlgebra.jacobiJordanIdentities R`. -/
theorem isMockLieBracket_iff_satisfiesIdentities_jacobiJordan (B : A →ₗ[R] A →ₗ[R] A) :
    IsMockLieBracket B ↔
      FreeNonUnitalNonAssocAlgebra.SatisfiesIdentities
        (FreeNonUnitalNonAssocAlgebra.jacobiJordanIdentities R) (LinearMap.BilinAlg B) := by
  rw [FreeNonUnitalNonAssocAlgebra.satisfiesIdentities_jacobiJordanIdentities_iff,
    isMockLieBracket_iff]
  constructor
  · rintro ⟨hcomm, hjac⟩
    refine ⟨fun x y ↦ LinearMap.BilinAlg.ext (hcomm x.val y.val),
      fun x y z ↦ LinearMap.BilinAlg.ext ?_⟩
    simp only [LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val,
      LinearMap.BilinAlg.zero_val]
    rw [hcomm x.val (B y.val z.val), hcomm y.val (B z.val x.val), hcomm z.val (B x.val y.val)]
    have hcyc := (LinearMap.cyclicSum_cycle (fun a b c ↦ B (B a b) c) x.val y.val z.val).symm.trans
      (hjac x.val y.val z.val)
    simpa [LinearMap.cyclicSum_apply] using hcyc
  · rintro ⟨hcomm, hjac⟩
    have hc : ∀ u v : A, B u v = B v u := fun u v ↦ by
      have h := congr_arg LinearMap.BilinAlg.val (hcomm ⟨u⟩ ⟨v⟩)
      simpa only [LinearMap.BilinAlg.mul_val] using h
    refine ⟨hc, fun x y z ↦ ?_⟩
    have h := congr_arg LinearMap.BilinAlg.val (hjac ⟨x⟩ ⟨y⟩ ⟨z⟩)
    simp only [LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val,
      LinearMap.BilinAlg.zero_val] at h
    rw [hc x (B y z), hc y (B z x), hc z (B x y)] at h
    exact (LinearMap.cyclicSum_cycle (fun a b c ↦ B (B a b) c) x y z).trans h

/-! ### 2. Left-Multiplication Identities and Nilpotency -/

/-- Left multiplication of a mock-Lie bracket satisfies the anti-homomorphism law
`LinearMap.leftMul B (B x y) = -(LinearMap.leftMul B x * LinearMap.leftMul B y +`
`LinearMap.leftMul B y * LinearMap.leftMul B x)`. -/
theorem IsMockLieBracket.leftMul_apply_eq {B : A →ₗ[R] A →ₗ[R] A} (hB : IsMockLieBracket B)
    (x y : A) :
    LinearMap.leftMul B (B x y) =
      -(LinearMap.leftMul B x * LinearMap.leftMul B y +
        LinearMap.leftMul B y * LinearMap.leftMul B x) := by
  ext z
  have hj := hB.jacobi x y z
  rw [hB.comm (B y z) x, hB.comm z x, hB.comm (B x z) y] at hj
  simp only [LinearMap.neg_apply, LinearMap.add_apply, mul_apply_eq_comp,
    LinearMap.leftMul_apply]
  exact eq_neg_of_add_eq_zero_left (by rw [← hj]; abel)

/-- Self-product left-multiplication identity
`LinearMap.leftMul B (B x x) = -(2 : R) • (LinearMap.leftMul B x * LinearMap.leftMul B x)`. -/
theorem IsMockLieBracket.leftMul_apply_self {B : A →ₗ[R] A →ₗ[R] A} (hB : IsMockLieBracket B)
    (x : A) :
    LinearMap.leftMul B (B x x) = -(2 : R) • (LinearMap.leftMul B x * LinearMap.leftMul B x) := by
  rw [hB.leftMul_apply_eq x x,
    ← two_smul R (LinearMap.leftMul B x * LinearMap.leftMul B x), neg_smul]

/-- Cubic nilpotency `(LinearMap.leftMul B x) ^ 3 = 0` in any mock-Lie algebra over a ring where
`2` and `3` are invertible. -/
theorem IsMockLieBracket.leftMul_cube_eq_zero {B : A →ₗ[R] A →ₗ[R] A} (hB : IsMockLieBracket B)
    [Invertible (2 : R)] [Invertible (3 : R)] (x : A) : (LinearMap.leftMul B x) ^ 3 = 0 := by
  have h1 : LinearMap.leftMul B x * LinearMap.leftMul B (B x x) +
      LinearMap.leftMul B (B x x) * LinearMap.leftMul B x = 0 := by
    have h2 := hB.leftMul_apply_eq x (B x x)
    rw [hB.apply_apply_self_eq_zero x, LinearMap.leftMul_zero] at h2
    exact neg_eq_zero.mp h2.symm
  rw [hB.leftMul_apply_self x] at h1
  have hpow1 : LinearMap.leftMul B x * (LinearMap.leftMul B x * LinearMap.leftMul B x) =
      (LinearMap.leftMul B x) ^ 3 := by
    rw [pow_succ', pow_two]
  have hpow2 : (LinearMap.leftMul B x * LinearMap.leftMul B x) * LinearMap.leftMul B x =
      (LinearMap.leftMul B x) ^ 3 := by
    rw [pow_succ, pow_two]
  rw [mul_smul_comm, smul_mul_assoc, hpow1, hpow2, neg_smul, ← neg_add, neg_eq_zero,
    ← two_smul R, smul_smul] at h1
  have h2 : (2 : R) • ((LinearMap.leftMul B x) ^ 3) = 0 := by
    calc (2 : R) • ((LinearMap.leftMul B x) ^ 3)
        = ⅟(2 : R) • ((2 : R) * (2 : R)) • ((LinearMap.leftMul B x) ^ 3) := by
          rw [← smul_smul, smul_smul (⅟(2 : R)), invOf_mul_self, one_smul]
      _ = 0 := by rw [h1, smul_zero]
  calc
    (LinearMap.leftMul B x) ^ 3 = ⅟(2 : R) • ((2 : R) • ((LinearMap.leftMul B x) ^ 3)) :=
      (invOf_smul_smul (2 : R) _).symm
    _ = 0 := by rw [h2, smul_zero]

/-- Every left-multiplication operator `LinearMap.leftMul B x` is nilpotent when `2` and `3` are
invertible in `R`. -/
theorem IsMockLieBracket.isNilpotent_leftMul {B : A →ₗ[R] A →ₗ[R] A} (hB : IsMockLieBracket B)
    [Invertible (2 : R)] [Invertible (3 : R)] (x : A) :
    IsNilpotent (LinearMap.leftMul B x) :=
  ⟨3, hB.leftMul_cube_eq_zero x⟩

end MockLieRing

/-! ### 3. Mock-Lie Representations and Quotient Left-Multiplication Actions -/

section MockLieRep

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- A linear map `ρ : A →ₗ[R] Module.End R V` is a *mock-Lie representation* for
`B : A →ₗ[R] A →ₗ[R] A` if `ρ (B x y) = -(ρ x * ρ y + ρ y * ρ x)` for all `x, y : A`. -/
def IsMockLieRep (B : A →ₗ[R] A →ₗ[R] A) (ρ : A →ₗ[R] Module.End R V) : Prop :=
  ∀ x y : A, ρ (B x y) = -(ρ x * ρ y + ρ y * ρ x)

/-- Definitional unfolding of `PaperLib.LinearMap.IsMockLieRep`. -/
theorem isMockLieRep_def (B : A →ₗ[R] A →ₗ[R] A) (ρ : A →ₗ[R] Module.End R V) :
    IsMockLieRep B ρ = ∀ x y : A, ρ (B x y) = -(ρ x * ρ y + ρ y * ρ x) := by
  rfl

/-- Characterization of `PaperLib.LinearMap.IsMockLieRep`. -/
@[grind =] theorem isMockLieRep_iff {B : A →ₗ[R] A →ₗ[R] A}
    {ρ : A →ₗ[R] Module.End R V} :
    IsMockLieRep B ρ ↔ ∀ x y : A, ρ (B x y) = -(ρ x * ρ y + ρ y * ρ x) := by
  rfl

/-- The left-multiplication map `x ↦ LinearMap.leftMul B x` (given by
`B : A →ₗ[R] Module.End R A`) is a mock-Lie representation of a mock-Lie bracket `B` on `A`. -/
theorem IsMockLieBracket.isMockLieRep_leftMul {B : A →ₗ[R] A →ₗ[R] A} (hB : IsMockLieBracket B) :
    IsMockLieRep B (B : A →ₗ[R] Module.End R A) := fun x y ↦ by
  simpa [← LinearMap.leftMul_def] using hB.leftMul_apply_eq x y

/-- Restricting a mock-Lie representation `ρ` of `B` to a bilinear subalgebra `S` gives a mock-Lie
representation of `restrictBil B hS`. -/
theorem IsMockLieRep.restrict {B : A →ₗ[R] A →ₗ[R] A} {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsMockLieRep B ρ) {S : Submodule R A} (hS : IsBilSubalg B S) :
    IsMockLieRep (restrictBil B hS) (ρ.comp S.subtype) := fun x y ↦ by
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, restrictBil_apply]
  exact hρ x.1 y.1

/-- Quotient left-multiplication action `S →ₗ[R] Module.End R (A ⧸ S)` induced by a bilinear
subalgebra `S` for `B` via `S.mapQ S (LinearMap.leftMul B s.1)`. -/
def quotientLeftMul (B : A →ₗ[R] A →ₗ[R] A) {S : Submodule R A} (hS : IsBilSubalg B S) :
    S →ₗ[R] Module.End R (A ⧸ S) where
  toFun s := S.mapQ S (LinearMap.leftMul B s.1) fun x hx ↦ by
    change LinearMap.leftMul B s.1 x ∈ S
    rw [LinearMap.leftMul_apply]
    exact isBilSubalg_iff.mp hS s.1 s.2 x hx
  map_add' s₁ s₂ := by
    ext x
    simp only [Submodule.coe_add, LinearMap.leftMul_add, LinearMap.comp_apply, LinearMap.add_apply,
      Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_add]
  map_smul' r s := by
    ext x
    simp only [SetLike.val_smul, LinearMap.leftMul_smul, RingHom.id_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_smul]

/-- Definitional `Submodule.mapQ` formula for `PaperLib.LinearMap.quotientLeftMul`. -/
theorem quotientLeftMul_def (B : A →ₗ[R] A →ₗ[R] A) {S : Submodule R A} (hS : IsBilSubalg B S)
    (s : S) :
    quotientLeftMul B hS s = S.mapQ S (LinearMap.leftMul B s.1) (fun x hx ↦ by
      change LinearMap.leftMul B s.1 x ∈ S
      rw [LinearMap.leftMul_apply]
      exact isBilSubalg_iff.mp hS s.1 s.2 x hx) := by
  rfl

/-- Evaluation of `PaperLib.LinearMap.quotientLeftMul` on `Submodule.Quotient.mk` cosets. -/
@[simp, grind =] theorem quotientLeftMul_apply_mk (B : A →ₗ[R] A →ₗ[R] A) {S : Submodule R A}
    (hS : IsBilSubalg B S) (s : S) (x : A) :
    quotientLeftMul B hS s (Submodule.Quotient.mk x) = Submodule.Quotient.mk (B s.1 x) := by
  rfl

/-- Evaluation of `PaperLib.LinearMap.quotientLeftMul` on `S.mkQ` quotient cosets. -/
@[grind =] theorem quotientLeftMul_apply_mkQ (B : A →ₗ[R] A →ₗ[R] A) {S : Submodule R A}
    (hS : IsBilSubalg B S) (s : S) (x : A) :
    quotientLeftMul B hS s (S.mkQ x) = S.mkQ (B s.1 x) := by
  rfl

/-- When `LinearMap.leftMul B` satisfies the mock-Lie representation identity on `A`, the induced
quotient action `quotientLeftMul B hS` is a mock-Lie representation of `restrictBil B hS` on
`A ⧸ S`. -/
theorem IsMockLieRep.quotientLeftMul {B : A →ₗ[R] A →ₗ[R] A}
    (hrep : IsMockLieRep B (B : A →ₗ[R] Module.End R A))
    {S : Submodule R A} (hS : IsBilSubalg B S) :
    IsMockLieRep (restrictBil B hS) (quotientLeftMul B hS) := by
  intro s₁ s₂
  ext x
  have hx := congr_arg (fun f : Module.End R A ↦ f x) (hrep s₁.1 s₂.1)
  simp only [LinearMap.neg_apply, LinearMap.add_apply, mul_apply_eq_comp] at hx
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, quotientLeftMul_apply_mk,
    restrictBil_apply, LinearMap.neg_apply, LinearMap.add_apply, mul_apply_eq_comp]
  rw [hx, Submodule.Quotient.mk_neg, Submodule.Quotient.mk_add]

end MockLieRep

/-! ### 4. Mock-Lie Engel Theorem -/

section MockLieEngel

private lemma exists_apply_eq_zero_of_isNilpotent {R W : Type*} [Semiring R] [AddCommMonoid W]
    [Module R W] [Nontrivial W] {f : Module.End R W} (hf : IsNilpotent f) :
    ∃ v : W, v ≠ 0 ∧ f v = 0 := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hpow : ∀ n : ℕ, ∀ u : W, u ≠ 0 → (f ^ n) u = 0 → ∃ v : W, v ≠ 0 ∧ f v = 0 := by
    intro n
    induction n with
    | zero => intro u hu h0; exact absurd (by simpa using h0) hu
    | succ n ih =>
      intro u hu h0
      by_cases hfu : f u = 0
      · exact ⟨u, hu, hfu⟩
      · refine ih (f u) hfu ?_
        rw [← mul_apply_eq_comp, ← pow_succ]
        exact h0
  exact hpow k w hw (by rw [hk, LinearMap.zero_apply])

private lemma isBilSubalg_sup_span_singleton {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {B : A →ₗ[K] A →ₗ[K] A} (hB : IsMockLieBracket B) {S : Submodule K A}
    (hS : IsBilSubalg B S) {x : A} (hxS : ∀ b ∈ S, B b x ∈ S)
    (hxx : B x x ∈ S ⊔ Submodule.span K {x}) :
    IsBilSubalg B (S ⊔ Submodule.span K {x}) := by
  rw [isBilSubalg_iff]
  intro u hu v hv
  rw [Submodule.mem_sup] at hu hv
  obtain ⟨s₁, hs₁, y₁, hy₁, rfl⟩ := hu
  obtain ⟨s₂, hs₂, y₂, hy₂, rfl⟩ := hv
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
  obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
  have hsplit : B (s₁ + r₁ • x) (s₂ + r₂ • x) =
      B s₁ s₂ + r₂ • B s₁ x + r₁ • B x s₂ + (r₁ * r₂) • B x x := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
      mul_comm r₂ r₁]
    abel
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.mem_sup_left (isBilSubalg_iff.mp hS s₁ hs₁ s₂ hs₂)
  · exact Submodule.smul_mem _ r₂ (Submodule.mem_sup_left (hxS s₁ hs₁))
  · rw [hB.comm x s₂]
    exact Submodule.smul_mem _ r₁ (Submodule.mem_sup_left (hxS s₂ hs₂))
  · exact Submodule.smul_mem _ (r₁ * r₂) hxx

private lemma exists_forall_apply_eq_zero_sameUniv.{u, v} {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∀ (n : ℕ) {A V : Type v} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
      [AddCommGroup V] [Module K V] [Nontrivial V],
      Module.finrank K A = n →
      ∀ {B : A →ₗ[K] A →ₗ[K] A}, IsMockLieBracket B →
      ∀ {ρ : A →ₗ[K] Module.End K V}, IsMockLieRep B ρ →
      (∀ x : A, IsNilpotent (ρ x)) →
      ∃ v : V, v ≠ 0 ∧ ∀ x : A, ρ x v = 0 := by
  have _h2inv : Invertible (2 : K) := invertibleOfNonzero h2
  have _h3inv : Invertible (3 : K) := invertibleOfNonzero h3
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A V _ _ _ _ _ _ hn B hB ρ hρ hnil
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hsub : Subsingleton A := Module.finrank_zero_iff.mp hn
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv, fun x ↦ by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]⟩
    · classical
      have hbot_lt : (⊥ : Submodule K A) < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ by
        have h0 : (0 : ℕ) = n := by rw [← finrank_bot K A, h, finrank_top, hn]
        omega
      let M : Set ℕ :=
        {k : ℕ | ∃ S : Submodule K A, S < ⊤ ∧ IsBilSubalg B S ∧ Module.finrank K S = k}
      have hM_ne : M.Nonempty :=
        ⟨0, ⊥, hbot_lt, isBilSubalg_iff.mpr fun _ hx _ _ ↦ by
            rw [Submodule.mem_bot] at hx; subst hx; simp,
          finrank_bot K A⟩
      have hM_bdd : BddAbove M := ⟨n, by rintro k ⟨S, -, -, rfl⟩; exact hn ▸ Submodule.finrank_le S⟩
      obtain ⟨S, hSlt, hS, hS_eq⟩ := Nat.sSup_mem hM_ne hM_bdd
      have hSmax : ∀ T : Submodule K A, T < ⊤ → IsBilSubalg B T →
          Module.finrank K T ≤ Module.finrank K S :=
        fun T hTlt hT ↦ hS_eq ▸ le_csSup hM_bdd ⟨T, hTlt, hT, rfl⟩
      have hS_fin : Module.finrank K S < n := hn ▸ Submodule.finrank_lt hSlt.ne
      have _hQ_nt : Nontrivial (A ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hSlt.ne
      have hS_nil : ∀ s : S, IsNilpotent (quotientLeftMul B hS s) := fun s ↦ by
        rw [quotientLeftMul_def]
        exact Module.End.IsNilpotent.mapQ _ (hB.isNilpotent_leftMul s.1)
      obtain ⟨q, hq_ne, hq_ann⟩ :=
        ih (Module.finrank K S) hS_fin rfl (hB.restrict hS)
          (hB.isMockLieRep_leftMul.quotientLeftMul hS) hS_nil
      obtain ⟨a, rfl⟩ := S.mkQ_surjective q
      have ha_notMem : a ∉ S := fun ha ↦ hq_ne ((Submodule.Quotient.mk_eq_zero S).mpr ha)
      have ha_stab : ∀ b ∈ S, B b a ∈ S := fun b hb ↦ by
        have h0 := hq_ann ⟨b, hb⟩
        rw [quotientLeftMul_apply_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
        exact h0
      have hmax_top : ∀ y : A, y ∉ S → (∀ b ∈ S, B b y ∈ S) →
          B y y ∈ S ⊔ Submodule.span K {y} → S ⊔ Submodule.span K {y} = ⊤ := by
        intro y hy_notMem hy_stab hyy
        have hS_lt_T : S < S ⊔ Submodule.span K {y} := lt_of_le_of_ne le_sup_left fun heq ↦
          hy_notMem (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
        have hT_alg := isBilSubalg_sup_span_singleton hB hS hy_stab hyy
        by_contra hne
        have hle := hSmax (S ⊔ Submodule.span K {y}) (lt_top_iff_ne_top.mpr hne) hT_alg
        exact absurd (Submodule.finrank_lt_finrank_of_lt hS_lt_T) (not_lt.mpr hle)
      have hx_ex : ∃ x : A, S ⊔ Submodule.span K {x} = ⊤ ∧ ∀ b ∈ S, B b x ∈ S := by
        by_cases haa : B a a ∈ S ⊔ Submodule.span K {a}
        · exact ⟨a, hmax_top a ha_notMem ha_stab haa, ha_stab⟩
        · let c := B a a
          have hc_notMem : c ∉ S := fun hc ↦ haa (Submodule.mem_sup_left hc)
          have hc_stab : ∀ b ∈ S, B b c ∈ S := fun b hb ↦ by
            have hj := hB.jacobi b a a
            rw [hB.comm (B a a) b, hB.comm a b] at hj
            have hbc : B b (B a a) = -(B (B b a) a + B (B b a) a) :=
              eq_neg_of_add_eq_zero_left (by rw [← hj]; abel)
            have hbba : B (B b a) a ∈ S := ha_stab (B b a) (ha_stab b hb)
            change B b (B a a) ∈ S
            rw [hbc]
            exact S.neg_mem (S.add_mem hbba hbba)
          have hcc : B c c ∈ S ⊔ Submodule.span K {c} := by
            change B (B a a) (B a a) ∈ _
            rw [hB.apply_self_self a]
            exact Submodule.zero_mem _
          exact ⟨c, hmax_top c hc_notMem hc_stab hcc, hc_stab⟩
      obtain ⟨x, hx_top, hx_stab⟩ := hx_ex
      let V₀ : Submodule K V :=
        { carrier := {v : V | ∀ b ∈ S, ρ b v = 0}
          zero_mem' := fun b _ ↦ by simp
          add_mem' := fun {u w} hu hw b hb ↦ by simp [hu b hb, hw b hb]
          smul_mem' := fun r v hv b hb ↦ by simp [hv b hb] }
      obtain ⟨v₀, hv₀_ne, hv₀_ann⟩ :=
        ih (Module.finrank K S) hS_fin rfl (hB.restrict hS) (hρ.restrict hS)
          (fun s ↦ hnil s.1)
      have hv₀_mem : v₀ ∈ V₀ := fun b hb ↦ hv₀_ann ⟨b, hb⟩
      have _hV₀_nt : Nontrivial V₀ :=
        ⟨⟨⟨v₀, hv₀_mem⟩, 0, fun h ↦ hv₀_ne (congr_arg Subtype.val h)⟩⟩
      have hV₀_inv : Set.MapsTo (ρ x) V₀ V₀ := fun v hv b hb ↦ by
        have hrep := congr_arg (fun f : Module.End K V ↦ f v) (hρ b x)
        simp only [LinearMap.neg_apply, LinearMap.add_apply, mul_apply_eq_comp] at hrep
        have hbx : ρ (B b x) v = 0 := hv (B b x) (hx_stab b hb)
        have hbv : ρ b v = 0 := hv b hb
        rw [hbv, map_zero, add_zero, hbx] at hrep
        exact neg_eq_zero.mp hrep.symm
      have hTx_nil : IsNilpotent ((ρ x).restrict hV₀_inv) :=
        Module.End.isNilpotent.restrict hV₀_inv (hnil x)
      obtain ⟨v₁, hv₁_ne, hv₁_zero⟩ := exists_apply_eq_zero_of_isNilpotent hTx_nil
      refine ⟨v₁.1, fun h ↦ hv₁_ne (Subtype.ext h), fun y ↦ ?_⟩
      have hy : y ∈ S ⊔ Submodule.span K {x} := hx_top ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hy
      obtain ⟨b, hb, z, hz, rfl⟩ := hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hv_S : ρ b v₁.1 = 0 := v₁.2 b hb
      have hv_x : ρ x v₁.1 = 0 := congr_arg Subtype.val hv₁_zero
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hv_S, hv_x,
        smul_zero, add_zero]

private lemma exists_forall_apply_eq_zero_of_ulift.{u, v₁, v₂} {K : Type u} {A : Type v₁}
    {V : Type v₂} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup V] [Module K V] [Nontrivial V]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {B : A →ₗ[K] A →ₗ[K] A} (hB : IsMockLieBracket B)
    {ρ : A →ₗ[K] Module.End K V} (hρ : IsMockLieRep B ρ) (hnil : ∀ x : A, IsNilpotent (ρ x)) :
    ∃ v : V, v ≠ 0 ∧ ∀ x : A, ρ x v = 0 := by
  let eA : ULift.{v₂, v₁} A ≃ₗ[K] A := ULift.moduleEquiv
  let eV : ULift.{v₁, v₂} V ≃ₗ[K] V := ULift.moduleEquiv
  have _hfin' : FiniteDimensional K (ULift.{v₂, v₁} A) := eA.symm.finiteDimensional
  have _hnt' : Nontrivial (ULift.{v₁, v₂} V) := eV.symm.injective.nontrivial
  let B' : ULift.{v₂, v₁} A →ₗ[K] ULift.{v₂, v₁} A →ₗ[K] ULift.{v₂, v₁} A :=
    LinearMap.mk₂ K (fun x y ↦ eA.symm (B (eA x) (eA y)))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hB' : IsMockLieBracket B' := by
    refine ⟨fun x y ↦ eA.injective ?_, fun x y z ↦ eA.injective ?_⟩
    · simp only [B', LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply]
      exact hB.comm (eA x) (eA y)
    · simp only [LinearMap.cyclicSum_apply, B', LinearMap.mk₂_apply, map_add,
        LinearEquiv.apply_symm_apply]
      exact hB.jacobi (eA x) (eA y) (eA z)
  let ρ' : ULift.{v₂, v₁} A →ₗ[K] Module.End K (ULift.{v₁, v₂} V) :=
    (LinearEquiv.conj eV.symm).toLinearMap.comp (ρ.comp eA.toLinearMap)
  have hρ' : IsMockLieRep B' ρ' := by
    intro x y
    ext v
    have hxy := congr_arg (fun f : Module.End K V ↦ f (eV v)) (hρ (eA x) (eA y))
    simp only [LinearMap.neg_apply, LinearMap.add_apply, mul_apply_eq_comp] at hxy
    simp only [ρ', B', LinearMap.comp_apply, LinearMap.mk₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      LinearMap.neg_apply, LinearMap.add_apply, mul_apply_eq_comp]
    rw [hxy, map_neg, map_add]
  have hnil' : ∀ x : ULift.{v₂, v₁} A, IsNilpotent (ρ' x) := by
    intro x
    obtain ⟨k, hk⟩ := hnil (eA x)
    refine ⟨k, ?_⟩
    have hpow : ∀ m : ℕ, (ρ' x) ^ m = eV.symm.conj ((ρ (eA x)) ^ m) := by
      intro m
      induction m with
      | zero => simp [Module.End.one_eq_id]
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        change (eV.symm.conj (ρ (eA x) ^ m)) ∘ₗ (eV.symm.conj (ρ (eA x))) =
          eV.symm.conj ((ρ (eA x) ^ m) ∘ₗ ρ (eA x))
        rw [← LinearEquiv.conj_comp]
    rw [hpow k, hk]
    ext v
    simp
  obtain ⟨v', hv'_ne, hv'_ann⟩ :=
    exists_forall_apply_eq_zero_sameUniv h2 h3
      (Module.finrank K (ULift.{v₂, v₁} A)) rfl hB' hρ' hnil'
  refine ⟨eV v', fun h ↦ hv'_ne (eV.injective (h.trans (map_zero eV).symm)), fun x ↦ ?_⟩
  have hx := congr_arg eV (hv'_ann (eA.symm x))
  simp only [ρ', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, map_zero] at hx
  exact hx

/-- **Mock-Lie Engel theorem**: if `A` is a finite-dimensional mock-Lie algebra over a field `K`
with `2 ≠ 0` and `3 ≠ 0`, and `ρ : A →ₗ[K] Module.End K V` is a mock-Lie representation on a
nontrivial `K`-vector space `V` such that every `ρ x` is nilpotent, then `A` has a nonzero common
annihilated vector in `V`. -/
theorem IsMockLieBracket.exists_forall_apply_eq_zero {K A V : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup V] [Module K V] [Nontrivial V]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {B : A →ₗ[K] A →ₗ[K] A} (hB : IsMockLieBracket B)
    {ρ : A →ₗ[K] Module.End K V} (hρ : IsMockLieRep B ρ) (hnil : ∀ x : A, IsNilpotent (ρ x)) :
    ∃ v : V, v ≠ 0 ∧ ∀ x : A, ρ x v = 0 :=
  exists_forall_apply_eq_zero_of_ulift h2 h3 hB hρ hnil

end MockLieEngel

/-! ### 5. Burde–Fialowski Nilpotency Theorem -/

section BurdeFialowski

private lemma map_mkQ_powerSeries_le {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {B : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A} (hI : IsBilIdeal B I) (k : ℕ) :
    Submodule.map I.mkQ (powerSeries B k) ≤ powerSeries (quotientBil B hI) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | m
    · rw [powerSeries_zero, powerSeries_zero]; exact le_top
    · rw [powerSeries_one, powerSeries_one]; exact le_top
    · rw [powerSeries_add_two B m, Submodule.map_iSup, powerSeries_add_two (quotientBil B hI) m]
      refine iSup_le fun i ↦ le_trans ?_ (le_iSup (fun j : Fin (m + 1) ↦
        Submodule.map₂ (quotientBil B hI) (powerSeries (quotientBil B hI) (j.1 + 1))
          (powerSeries (quotientBil B hI) (m + 1 - j.1))) i)
      rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
      intro x hx y hy
      change I.mkQ (B x y) ∈ Submodule.map₂ (quotientBil B hI) _ _
      rw [← quotientBil_mk_mk B hI x y]
      exact Submodule.apply_mem_map₂ (quotientBil B hI)
        (ih (i.1 + 1) (by omega) (Submodule.mem_map_of_mem hx))
        (ih (m + 1 - i.1) (by omega) (Submodule.mem_map_of_mem hy))

private lemma exists_powerSeries_eq_bot_aux.{u, v} {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∀ (n : ℕ) {A : Type v} [AddCommGroup A] [Module K A] [FiniteDimensional K A],
      Module.finrank K A = n →
      ∀ {B : A →ₗ[K] A →ₗ[K] A}, IsMockLieBracket B →
      ∃ N : ℕ, 1 ≤ N ∧ powerSeries B N = ⊥ := by
  have _h2inv : Invertible (2 : K) := invertibleOfNonzero h2
  have _h3inv : Invertible (3 : K) := invertibleOfNonzero h3
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A _ _ _ hn B hB
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hsub : Subsingleton A := Module.finrank_zero_iff.mp hn
      refine ⟨1, le_rfl, eq_bot_iff.mpr fun x _ ↦ ?_⟩
      rw [Submodule.mem_bot]
      exact Subsingleton.elim x 0
    · have _hnt : Nontrivial A := Module.finrank_pos_iff.mp (hn ▸ hn_pos)
      obtain ⟨z, hz_ne, hz_ann⟩ :=
        hB.exists_forall_apply_eq_zero h2 h3 hB.isMockLieRep_leftMul
          (fun x ↦ by simpa [← LinearMap.leftMul_def] using hB.isNilpotent_leftMul x)
      let Z : Submodule K A := twoOpAnnihilator B B
      have hZ_ideal : IsBilIdeal B Z := (twoOpAnnihilator_isTwoOpIdeal B B).isBilIdeal_left
      have hz_mem : z ∈ Z := mem_twoOpAnnihilator_iff.mpr fun x ↦
        ⟨hz_ann x, (hB.comm x z).symm.trans (hz_ann x),
          hz_ann x, (hB.comm x z).symm.trans (hz_ann x)⟩
      have hZ_ne : Z ≠ ⊥ := fun h ↦ by
        rw [h, Submodule.mem_bot] at hz_mem
        exact hz_ne hz_mem
      have hZ_pos : 0 < Module.finrank K Z := Submodule.one_le_finrank_iff.mpr hZ_ne
      have hQ_lt : Module.finrank K (A ⧸ Z) < n := by
        have hsum := Submodule.finrank_quotient_add_finrank Z
        omega
      obtain ⟨M, hM1, hM_bot⟩ :=
        ih (Module.finrank K (A ⧸ Z)) hQ_lt rfl (hB.quotient hZ_ideal)
      have hBM_le : powerSeries B M ≤ Z := by
        intro x hx
        have hmap := map_mkQ_powerSeries_le hZ_ideal M (Submodule.mem_map_of_mem hx)
        rw [hM_bot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmap
        exact hmap
      refine ⟨2 * M, by omega, ?_⟩
      rw [powerSeries_eq_iSup B (by omega : 2 ≤ 2 * M), eq_bot_iff]
      refine iSup₂_le fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [Submodule.map₂_le]
      intro x hx y hy
      rw [Submodule.mem_bot]
      rcases le_or_gt M i with hMi | hiM
      · have hxZ : x ∈ Z := hBM_le (powerSeries_antitone B hMi hx)
        exact (mem_twoOpAnnihilator_iff.mp hxZ y).2.1
      · have hyZ : y ∈ Z := hBM_le (powerSeries_antitone B (by omega) hy)
        exact (mem_twoOpAnnihilator_iff.mp hyZ x).1

/-- **Burde–Fialowski nilpotency theorem**: every finite-dimensional mock-Lie algebra over a field
`K` with `2 ≠ 0` and `3 ≠ 0` is nilpotent, i.e., `powerSeries B N = ⊥` for some `N ≥ 1`. -/
theorem IsMockLieBracket.exists_powerSeries_eq_bot {K A : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {B : A →ₗ[K] A →ₗ[K] A} (hB : IsMockLieBracket B) :
    ∃ N : ℕ, 1 ≤ N ∧ powerSeries B N = ⊥ :=
  exists_powerSeries_eq_bot_aux h2 h3 (Module.finrank K A) rfl hB

/-- **Burde–Fialowski nilpotency theorem (characteristic zero)**: every finite-dimensional
mock-Lie algebra over a characteristic-zero field is nilpotent. -/
theorem IsMockLieBracket.exists_powerSeries_eq_bot_of_charZero {K A : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A] [CharZero K]
    {B : A →ₗ[K] A →ₗ[K] A} (hB : IsMockLieBracket B) :
    ∃ N : ℕ, 1 ≤ N ∧ powerSeries B N = ⊥ :=
  hB.exists_powerSeries_eq_bot (by norm_num) (by norm_num)

end BurdeFialowski

/-! ### 6. Positive and Characteristic-Sharpness Witnesses -/

section Witnesses

/-- Three-dimensional nilpotent mock-Lie algebra over `ℚ` given on `Fin 3 → ℚ` by
`B x y i = if i = 1 then x 0 * y 0 else 0`. -/
def nilMockLieRat : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y i ↦ if i = 1 then x 0 * y 0 else 0)
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun r x y ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun r x y ↦ by ext i; fin_cases i <;> simp [mul_left_comm])

/-- Definitional formula for `PaperLib.LinearMap.nilMockLieRat`. -/
theorem nilMockLieRat_def (x y : Fin 3 → ℚ) :
    nilMockLieRat x y = fun i ↦ if i = 1 then x 0 * y 0 else 0 := by rfl

/-- Coordinate evaluation of `PaperLib.LinearMap.nilMockLieRat`. -/
@[simp, grind =] theorem nilMockLieRat_apply (x y : Fin 3 → ℚ) (i : Fin 3) :
    nilMockLieRat x y i = if i = 1 then x 0 * y 0 else 0 := by rfl

/-- `nilMockLieRat` is a nontrivial 3-dimensional nilpotent mock-Lie algebra over `ℚ` with
`powerSeries nilMockLieRat 2 ≠ ⊥` and `powerSeries nilMockLieRat 3 = ⊥`. -/
theorem nilMockLieRat_isMockLieBracket_and_powerSeries :
    IsMockLieBracket nilMockLieRat ∧
      powerSeries nilMockLieRat 2 ≠ ⊥ ∧ powerSeries nilMockLieRat 3 = ⊥ := by
  refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [mul_comm]
  · ext i; fin_cases i <;> simp [LinearMap.cyclicSum_apply]
  · intro hbot
    let e₀ : Fin 3 → ℚ := fun i ↦ if i = 0 then 1 else 0
    have he : nilMockLieRat e₀ e₀ ∈ powerSeries nilMockLieRat 2 := by
      rw [powerSeries_two]
      exact Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top
    rw [hbot, Submodule.mem_bot] at he
    have h1 : nilMockLieRat e₀ e₀ 1 = 0 := congrFun he 1
    simp [e₀] at h1
  · have h2le : powerSeries nilMockLieRat 2 ≤ LinearMap.ker (LinearMap.proj (0 : Fin 3)) := by
      rw [powerSeries_two, Submodule.map₂_le]
      intro x _ y _
      simp [LinearMap.mem_ker]
    rw [powerSeries_three_eq_sup, eq_bot_iff]
    refine sup_le ?_ ?_
    · rw [Submodule.map₂_le]; intro x _ y hy
      have hy0 : y 0 = 0 := by simpa [LinearMap.mem_ker] using h2le hy
      rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp [hy0]
    · rw [Submodule.map₂_le]; intro x hx y _
      have hx0 : x 0 = 0 := by simpa [LinearMap.mem_ker] using h2le hx
      rw [Submodule.mem_bot]; ext i; fin_cases i <;> simp [hx0]

/-- Two-dimensional non-nilpotent mock-Lie algebra over `ZMod 2` with `[e₀, e₁] = [e₁, e₀] = e₁`
and `[e₀, e₀] = [e₁, e₁] = 0`. -/
def charTwoMockLie :
    (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x y i ↦ if i = 1 then x 0 * y 1 + x 1 * y 0 else 0)
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)

/-- Definitional formula for `PaperLib.LinearMap.charTwoMockLie`. -/
theorem charTwoMockLie_def (x y : Fin 2 → ZMod 2) :
    charTwoMockLie x y = fun i ↦ if i = 1 then x 0 * y 1 + x 1 * y 0 else 0 := by rfl

/-- Coordinate evaluation of `PaperLib.LinearMap.charTwoMockLie`. -/
@[simp, grind =] theorem charTwoMockLie_apply (x y : Fin 2 → ZMod 2) (i : Fin 2) :
    charTwoMockLie x y i = if i = 1 then x 0 * y 1 + x 1 * y 0 else 0 := by rfl

/-- Characteristic-`2` sharpness witness: `charTwoMockLie` is a mock-Lie bracket over `ZMod 2`,
yet `powerSeries charTwoMockLie n ≠ ⊥` for every `n : ℕ`. -/
theorem charTwoMockLie_isMockLieBracket_and_powerSeries_ne_bot :
    IsMockLieBracket charTwoMockLie ∧ ∀ n : ℕ, powerSeries charTwoMockLie n ≠ ⊥ := by
  refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp [add_comm, mul_comm]
  · ext i; fin_cases i
    · simp [LinearMap.cyclicSum_apply]
    · simp only [LinearMap.cyclicSum_apply, Pi.add_apply, charTwoMockLie_apply, ↓reduceIte,
        Fin.isValue, Fin.reduceEq, zero_mul, zero_add, Pi.zero_apply]
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc (x 0 * y 1 + x 1 * y 0) * z 0 + (y 0 * z 1 + y 1 * z 0) * x 0 +
            (z 0 * x 1 + z 1 * x 0) * y 0
          = 2 * (x 0 * y 1 * z 0 + x 1 * y 0 * z 0 + y 0 * z 1 * x 0) := by ring
        _ = 0 := by rw [h2, zero_mul]
  · let e₀ : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
    have he1 : ∀ n : ℕ, e₁ ∈ powerSeries charTwoMockLie n := by
      intro n
      induction n with
      | zero => rw [powerSeries_zero]; exact Submodule.mem_top
      | succ k ih =>
        rcases k with _ | k
        · rw [powerSeries_one]; exact Submodule.mem_top
        · have he0 : e₀ ∈ powerSeries charTwoMockLie 1 := by
            rw [powerSeries_one]; exact Submodule.mem_top
          have hprod := apply_mem_powerSeries_add (M := charTwoMockLie)
            (le_rfl : 1 ≤ 1) (by omega : 1 ≤ k + 1) he0 ih
          have hbe : charTwoMockLie e₀ e₁ = e₁ := by
            ext i; fin_cases i <;> simp [e₀, e₁]
          rwa [hbe, add_comm 1 (k + 1)] at hprod
    intro n hbot
    have hmem := he1 n
    rw [hbot, Submodule.mem_bot] at hmem
    have hval := congrFun hmem 1
    simp [e₁] at hval

/-- Characteristic-`3` sharpness witness: `LinearMap.mul (ZMod 3) (ZMod 3)` is a mock-Lie bracket
over `ZMod 3`, yet `powerSeries (LinearMap.mul (ZMod 3) (ZMod 3)) n ≠ ⊥` for every `n : ℕ`. -/
theorem isMockLieBracket_mul_zmodThree_and_powerSeries_ne_bot :
    IsMockLieBracket (LinearMap.mul (ZMod 3) (ZMod 3)) ∧
      ∀ n : ℕ, powerSeries (LinearMap.mul (ZMod 3) (ZMod 3)) n ≠ ⊥ := by
  refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, powerSeries_mul_ne_bot (ZMod 3)⟩
  · simp only [LinearMap.mul_apply', mul_comm]
  · simp only [LinearMap.cyclicSum_apply, LinearMap.mul_apply']
    have h3 : (3 : ZMod 3) = 0 := by decide
    calc (x * y) * z + (y * z) * x + (z * x) * y = 3 * (x * y * z) := by ring
      _ = 0 := by rw [h3, zero_mul]

end Witnesses

end PaperLib.LinearMap
