module

public import Mathlib.Algebra.NonAssoc.PreLie.Basic
public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.Lie.WittAlgebra.Basic

/-!
# Right-Symmetric Witt Algebras of Polynomial Vector Fields

This module develops the right-symmetric (right pre-Lie) Witt algebra `RightSymmetricWitt R σ`
of formal polynomial vector fields `∑_{i ∈ σ} u_i ∂_i` over an arbitrary commutative ring `R`
and index type `σ`.

## Main results

1. **Carrier and algebraic structure** (`MvPolynomial.RightSymmetricWitt`):
   - Elements are coordinate families `u : σ → MvPolynomial σ R` representing `∑_i u_i ∂_i`,
     with `AddCommGroup` and `Module R` structures for arbitrary `σ`, and for `[Fintype σ]` the
     bilinear right-symmetric product `(u * v)_i = ∑_j v_j * ∂_j(u_i)` extending
     `(u ∂_i) · (v ∂_j) = (v ∂_j(u)) ∂_i`.
   - Associator formula (`RightSymmetricWitt.associator_coeff`), right-symmetry identity
     (`RightSymmetricWitt.right_symm`), and canonical `RightPreLieRing` and `RightPreLieAlgebra R`
     instances.
2. **Elementary polynomial vector fields** (`RightSymmetricWitt.term`):
   - Generators `u ∂_i` with multiplication law `term_mul_term` and finite coordinate expansion
     `eq_sum_term`.
3. **Rank-one Novikov structure and exact characterization**:
   - `RightNovikovRing` and `RightNovikovAlgebra R` instances whenever `[Subsingleton σ]`.
   - Explicit counterexample `not_rightNovikov_of_two_le_card` whenever `2 ≤ Fintype.card σ` over
     a nontrivial commutative ring `R`, yielding the exact characterization
     `mul_left_comm_iff_card_eq_one` for nonempty finite `σ`.
4. **Lie algebra isomorphism with polynomial derivations**:
   - Coordinate `R`-linear equivalence `RightSymmetricWitt.coordLinearEquiv` and canonical
     `R`-Lie algebra isomorphism `RightSymmetricWitt.lieEquivDerivation` from the commutator Lie
     algebra of `RightSymmetricWitt R σ` to `Derivation R (MvPolynomial σ R) (MvPolynomial σ R)`,
     sending `∑_i u_i ∂_i` to `-∑_i u_i ∂_i`, together with its action on elementary and monomial
     vector fields and its composition with `MvPolynomial.derivationEvalEquiv`.

## Main declarations

- `MvPolynomial.RightSymmetricWitt`, `MvPolynomial.RightSymmetricWitt.ext`
- `MvPolynomial.RightSymmetricWitt.associator_coeff`, `MvPolynomial.RightSymmetricWitt.right_symm`
- `MvPolynomial.RightSymmetricWitt.instRightPreLieRing`,
  `MvPolynomial.RightSymmetricWitt.instRightPreLieAlgebra`
- `MvPolynomial.RightSymmetricWitt.term`, `MvPolynomial.RightSymmetricWitt.term_mul_term`,
  `MvPolynomial.RightSymmetricWitt.eq_sum_term`
- `MvPolynomial.RightSymmetricWitt.instRightNovikovRingOfSubsingleton`,
  `MvPolynomial.RightSymmetricWitt.instRightNovikovAlgebraOfSubsingleton`,
  `MvPolynomial.RightSymmetricWitt.not_rightNovikov_of_two_le_card`,
  `MvPolynomial.RightSymmetricWitt.mul_left_comm_iff_card_eq_one`
- `MvPolynomial.RightSymmetricWitt.coordLinearEquiv`,
  `MvPolynomial.RightSymmetricWitt.lieEquivDerivation`,
  `MvPolynomial.RightSymmetricWitt.lieEquivDerivation_term`,
  `MvPolynomial.RightSymmetricWitt.lieEquivDerivation_term_monomial`,
  `MvPolynomial.RightSymmetricWitt.derivationEvalEquiv_lieEquivDerivation`
-/

public section

universe u v w

namespace MvPolynomial

/-- The right-symmetric Witt algebra `W_σ` over a commutative ring `R` indexed by `σ`, modeled as
formal polynomial vector fields `∑_{i ∈ σ} u_i ∂_i` with `u_i ∈ MvPolynomial σ R` and bilinear
multiplication `(u ∂_i) · (v ∂_j) = (v ∂_j(u)) ∂_i`. -/
structure RightSymmetricWitt (R : Type u) (σ : Type v) [CommRing R] where
  /-- Coordinate polynomial `u_i` multiplying `∂_i` in `∑_{i ∈ σ} u_i ∂_i`. -/
  coeff : σ → MvPolynomial σ R

namespace RightSymmetricWitt

section Additive

variable {R : Type u} {σ : Type v} [CommRing R]

/-- Two elements of `RightSymmetricWitt R σ` are equal if and only if all of their coordinate
polynomials coincide. -/
@[ext]
theorem ext {a b : RightSymmetricWitt R σ} (h : ∀ i : σ, a.coeff i = b.coeff i) : a = b := by
  cases a; cases b; congr; exact funext h

/-- Zero vector field in `RightSymmetricWitt R σ`. -/
noncomputable instance instZero : Zero (RightSymmetricWitt R σ) := ⟨⟨0⟩⟩

/-- Default inhabitant `0` of `RightSymmetricWitt R σ`. -/
noncomputable instance instInhabited : Inhabited (RightSymmetricWitt R σ) := ⟨0⟩

/-- Addition of polynomial vector fields in `RightSymmetricWitt R σ`. -/
noncomputable instance instAdd : Add (RightSymmetricWitt R σ) := ⟨fun a b ↦ ⟨a.coeff + b.coeff⟩⟩

/-- Negation of polynomial vector fields in `RightSymmetricWitt R σ`. -/
noncomputable instance instNeg : Neg (RightSymmetricWitt R σ) := ⟨fun a ↦ ⟨-a.coeff⟩⟩

/-- Subtraction of polynomial vector fields in `RightSymmetricWitt R σ`. -/
noncomputable instance instSub : Sub (RightSymmetricWitt R σ) := ⟨fun a b ↦ ⟨a.coeff - b.coeff⟩⟩

/-- Coordinatewise scalar multiplication on `RightSymmetricWitt R σ`. -/
noncomputable instance instSMul {S : Type w} [SMul S (MvPolynomial σ R)] :
    SMul S (RightSymmetricWitt R σ) := ⟨fun s a ↦ ⟨s • a.coeff⟩⟩

@[simp, grind =]
theorem zero_coeff (i : σ) : (0 : RightSymmetricWitt R σ).coeff i = 0 := rfl

@[simp, grind =]
theorem add_coeff (a b : RightSymmetricWitt R σ) (i : σ) :
    (a + b).coeff i = a.coeff i + b.coeff i := rfl

@[simp, grind =]
theorem neg_coeff (a : RightSymmetricWitt R σ) (i : σ) : (-a).coeff i = -a.coeff i := rfl

@[simp, grind =]
theorem sub_coeff (a b : RightSymmetricWitt R σ) (i : σ) :
    (a - b).coeff i = a.coeff i - b.coeff i := rfl

@[simp, grind =]
theorem smul_coeff {S : Type w} [SMul S (MvPolynomial σ R)] (s : S)
    (a : RightSymmetricWitt R σ) (i : σ) : (s • a).coeff i = s • a.coeff i := rfl

/-- Additive commutative group structure on `RightSymmetricWitt R σ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (RightSymmetricWitt R σ) where
  add_assoc a b c := ext fun i ↦ add_assoc (a.coeff i) (b.coeff i) (c.coeff i)
  zero_add a := ext fun i ↦ zero_add (a.coeff i)
  add_zero a := ext fun i ↦ add_zero (a.coeff i)
  nsmul k a := k • a
  nsmul_zero a := ext fun i ↦ zero_smul ℕ (a.coeff i)
  nsmul_succ k a := ext fun i ↦ succ_nsmul (a.coeff i) k
  zsmul z a := z • a
  zsmul_zero' a := ext fun i ↦ zero_smul ℤ (a.coeff i)
  zsmul_succ' k a := ext fun i ↦ SubNegMonoid.zsmul_succ' k (a.coeff i)
  zsmul_neg' k a := ext fun i ↦ SubNegMonoid.zsmul_neg' k (a.coeff i)
  neg_add_cancel a := ext fun i ↦ neg_add_cancel (a.coeff i)
  add_comm a b := ext fun i ↦ add_comm (a.coeff i) (b.coeff i)
  sub_eq_add_neg a b := ext fun i ↦ sub_eq_add_neg (a.coeff i) (b.coeff i)

@[simp]
theorem sum_coeff {α : Type w} (s : Finset α) (f : α → RightSymmetricWitt R σ) (i : σ) :
    (∑ a ∈ s, f a).coeff i = ∑ a ∈ s, (f a).coeff i :=
  map_sum
    ({ toFun := fun a ↦ a.coeff i
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } : RightSymmetricWitt R σ →+ MvPolynomial σ R) f s

/-- `R`-module structure on `RightSymmetricWitt R σ`. -/
noncomputable instance instModule : Module R (RightSymmetricWitt R σ) where
  one_smul a := ext fun i ↦ one_smul R (a.coeff i)
  mul_smul r s a := ext fun i ↦ mul_smul r s (a.coeff i)
  smul_zero r := ext fun _ ↦ smul_zero r
  smul_add r a b := ext fun i ↦ smul_add r (a.coeff i) (b.coeff i)
  add_smul r s a := ext fun i ↦ add_smul r s (a.coeff i)
  zero_smul a := ext fun i ↦ zero_smul R (a.coeff i)

end Additive

section PreLie

variable {R : Type u} {σ : Type v} [CommRing R] [Fintype σ]

/-- Right-symmetric Witt multiplication `(a * b)_i = ∑_j b_j * ∂_j(a_i)`, extending
`(u ∂_i) · (v ∂_j) = (v ∂_j(u)) ∂_i` bilinearly. -/
noncomputable instance instMul : Mul (RightSymmetricWitt R σ) :=
  ⟨fun a b ↦ ⟨fun i ↦ ∑ j : σ, b.coeff j * MvPolynomial.pderiv j (a.coeff i)⟩⟩

@[simp, grind =]
theorem mul_coeff (a b : RightSymmetricWitt R σ) (i : σ) :
    (a * b).coeff i = ∑ j : σ, b.coeff j * MvPolynomial.pderiv j (a.coeff i) := rfl

/-- Non-unital, non-associative ring structure on `RightSymmetricWitt R σ`. -/
noncomputable instance instNonUnitalNonAssocRing :
    NonUnitalNonAssocRing (RightSymmetricWitt R σ) where
  left_distrib a b c := ext fun i ↦ by
    simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  right_distrib a b c := ext fun i ↦ by
    simp only [mul_coeff, add_coeff, map_add, mul_add, Finset.sum_add_distrib]
  zero_mul a := ext fun i ↦ by simp
  mul_zero a := ext fun i ↦ by simp

/-- Scalar multiplication commutes with left multiplication in `RightSymmetricWitt R σ`. -/
instance instIsScalarTower :
    IsScalarTower R (RightSymmetricWitt R σ) (RightSymmetricWitt R σ) where
  smul_assoc r a b := ext fun i ↦ by
    simp only [smul_eq_mul, smul_coeff, mul_coeff, Derivation.map_smul, mul_smul_comm,
      Finset.smul_sum]

/-- Scalar multiplication commutes with right multiplication in `RightSymmetricWitt R σ`. -/
instance instSMulCommClass :
    SMulCommClass R (RightSymmetricWitt R σ) (RightSymmetricWitt R σ) where
  smul_comm r a b := ext fun i ↦ by
    simp only [smul_eq_mul, smul_coeff, mul_coeff, smul_mul_assoc, Finset.smul_sum]

/-- Coordinate formula for the associator `(a * b) * c - a * (b * c)` in `RightSymmetricWitt R σ`:
all first-order cross terms cancel, leaving the symmetric second-derivative sum
`∑_{j, k} b_j * c_k * ∂_k(∂_j(a_i))`. -/
theorem associator_coeff (a b c : RightSymmetricWitt R σ) (i : σ) :
    ((a * b) * c - a * (b * c)).coeff i =
      ∑ j : σ, ∑ k : σ,
        b.coeff j * c.coeff k * MvPolynomial.pderiv k (MvPolynomial.pderiv j (a.coeff i)) := by
  rw [sub_coeff, mul_coeff, mul_coeff]
  have expand_lhs :
      (∑ k : σ, c.coeff k *
          MvPolynomial.pderiv k (∑ j : σ, b.coeff j * MvPolynomial.pderiv j (a.coeff i))) =
        (∑ j : σ, (∑ k : σ, c.coeff k * MvPolynomial.pderiv k (b.coeff j)) *
            MvPolynomial.pderiv j (a.coeff i)) +
          ∑ j : σ, ∑ k : σ,
            b.coeff j * c.coeff k * MvPolynomial.pderiv k (MvPolynomial.pderiv j (a.coeff i)) := by
    simp_rw [map_sum, MvPolynomial.pderiv_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [expand_lhs]
  simp only [mul_coeff, add_sub_cancel_left]

/-- Every right-symmetric Witt algebra `W_σ` satisfies the right-symmetric (right pre-Lie) identity
`(a * b) * c - a * (b * c) = (a * c) * b - a * (c * b)`. -/
theorem right_symm (a b c : RightSymmetricWitt R σ) :
    (a * b) * c - a * (b * c) = (a * c) * b - a * (c * b) := by
  apply ext
  intro i
  rw [associator_coeff, associator_coeff, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.pderiv_comm k j (a.coeff i)]
  ring

/-- `RightSymmetricWitt R σ` is a right-symmetric (right pre-Lie) ring for every finite `σ`. -/
noncomputable instance instRightPreLieRing : RightPreLieRing (RightSymmetricWitt R σ) where
  assoc_symm' a b c := by
    rw [associator_apply, associator_apply]
    exact right_symm a b c

/-- `RightSymmetricWitt R σ` is a right-symmetric (right pre-Lie) `R`-algebra for every
finite `σ`. -/
noncomputable instance instRightPreLieAlgebra : RightPreLieAlgebra R (RightSymmetricWitt R σ) where

end PreLie

section Elementary

variable {R : Type u} {σ : Type v} [CommRing R] [DecidableEq σ]

/-- Elementary polynomial vector field `u ∂_i` inside `RightSymmetricWitt R σ`. -/
@[expose]
noncomputable def term (i : σ) (u : MvPolynomial σ R) : RightSymmetricWitt R σ :=
  ⟨Pi.single (M := fun _ ↦ MvPolynomial σ R) i u⟩

/-- Definitional unfolding of `RightSymmetricWitt.term`. -/
theorem term_def (i : σ) (u : MvPolynomial σ R) :
    term i u = ⟨Pi.single (M := fun _ ↦ MvPolynomial σ R) i u⟩ := rfl

@[simp, grind =]
theorem term_coeff (i j : σ) (u : MvPolynomial σ R) :
    (term i u).coeff j = Pi.single (M := fun _ ↦ MvPolynomial σ R) i u j := rfl

@[simp]
theorem term_zero (i : σ) : term i (0 : MvPolynomial σ R) = 0 :=
  ext fun j ↦ by simp

/-- Multiplication of elementary polynomial vector fields in `RightSymmetricWitt R σ` realizes
the defining formula `(u ∂_i) · (v ∂_j) = (v ∂_j(u)) ∂_i`. -/
@[simp]
theorem term_mul_term [Fintype σ] (i j : σ) (u v : MvPolynomial σ R) :
    term i u * term j v = term i (v * MvPolynomial.pderiv j u) := by
  apply ext
  intro k
  rw [mul_coeff, term_coeff, Finset.sum_eq_single j
    (fun l _ hlj ↦ by rw [term_coeff, Pi.single_eq_of_ne hlj, zero_mul])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  rw [term_coeff, Pi.single_eq_same]
  by_cases hki : k = i
  · subst hki; simp
  · simp [Pi.single_eq_of_ne hki]

/-- Every element of `RightSymmetricWitt R σ` decomposes as `∑_{i ∈ σ} u_i ∂_i`. -/
theorem eq_sum_term [Fintype σ] (a : RightSymmetricWitt R σ) :
    a = ∑ i : σ, term i (a.coeff i) := by
  apply ext
  intro j
  rw [sum_coeff, Finset.sum_eq_single j
    (fun i _ hij ↦ by rw [term_coeff, Pi.single_eq_of_ne hij.symm])
    (fun hj ↦ absurd (Finset.mem_univ j) hj), term_coeff, Pi.single_eq_same]

end Elementary

section Novikov

variable {R : Type u} {σ : Type v} [CommRing R]

/-- When `σ` is a subsingleton (in particular of cardinality `1`), `RightSymmetricWitt R σ` is a
right Novikov ring (the rank-one Novikov–Witt algebra). -/
noncomputable instance instRightNovikovRingOfSubsingleton [Fintype σ] [Subsingleton σ] :
    RightNovikovRing (RightSymmetricWitt R σ) where
  mul_left_comm' a b c := ext fun i ↦ by
    simp only [mul_coeff, Fintype.sum_subsingleton _ i]
    ring

/-- When `σ` is a subsingleton, `RightSymmetricWitt R σ` is a right Novikov `R`-algebra. -/
noncomputable instance instRightNovikovAlgebraOfSubsingleton [Fintype σ] [Subsingleton σ] :
    RightNovikovAlgebra R (RightSymmetricWitt R σ) where

/-- Over any nontrivial commutative ring `R`, `RightSymmetricWitt R σ` fails the left-commutativity
Novikov identity `a * (b * c) = b * (a * c)` whenever `2 ≤ Fintype.card σ`, witnessed explicitly
by `a = x_{i₁} ∂_{i₀}`, `b = x_{i₀} ∂_{i₁}`, and `c = ∂_{i₀}` for distinct `i₀ ≠ i₁`. -/
theorem not_rightNovikov_of_two_le_card [Nontrivial R] [Fintype σ]
    (hcard : 2 ≤ Fintype.card σ) :
    ∃ a b c : RightSymmetricWitt R σ, a * (b * c) ≠ b * (a * c) := by
  classical
  obtain ⟨i₀, i₁, h01⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card σ)
  refine ⟨term i₀ (X i₁), term i₁ (X i₀), term i₀ 1, ?_⟩
  rw [term_mul_term, MvPolynomial.pderiv_X_self, mul_one,
    term_mul_term, MvPolynomial.pderiv_X_self, mul_one,
    term_mul_term, MvPolynomial.pderiv_X_of_ne h01.symm, mul_zero, term_zero, mul_zero]
  intro hcontra
  have hc := congrArg (fun w : RightSymmetricWitt R σ ↦ w.coeff i₀) hcontra
  rw [term_coeff, Pi.single_eq_same, zero_coeff] at hc
  exact one_ne_zero hc

/-- Over any nontrivial commutative ring `R` and nonempty finite index type `σ`, the
right-symmetric Witt algebra `W_σ` satisfies the Novikov identity `a * (b * c) = b * (a * c)` if
and only if `Fintype.card σ = 1`. -/
theorem mul_left_comm_iff_card_eq_one [Nontrivial R] [Fintype σ] [Nonempty σ] :
    (∀ a b c : RightSymmetricWitt R σ, a * (b * c) = b * (a * c)) ↔ Fintype.card σ = 1 := by
  refine ⟨fun hall ↦ ?_, fun hcard ↦ ?_⟩
  · have hpos : 0 < Fintype.card σ := Fintype.card_pos
    by_contra hne
    obtain ⟨a, b, c, habc⟩ := not_rightNovikov_of_two_le_card (R := R) (σ := σ) (by omega)
    exact habc (hall a b c)
  · have : Subsingleton σ := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    intro a b c
    exact RightNovikovRing.mul_left_comm a b c

end Novikov

section DerivationEquiv

variable {R : Type u} {σ : Type v} [CommRing R]

private theorem mkDerivation_apply_eq_sum_pderiv [Fintype σ] (f : σ → MvPolynomial σ R)
    (p : MvPolynomial σ R) :
    MvPolynomial.mkDerivation R f p = ∑ j : σ, f j * MvPolynomial.pderiv j p := by
  have hD := MvPolynomial.derivation_eq_sum_pderiv R σ (MvPolynomial.mkDerivation R f)
  have hp := congrArg (fun D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) ↦ D p) hD
  refine hp.trans ?_
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [MvPolynomial.mkDerivation_X]

variable (R σ) in
/-- Canonical `R`-linear equivalence between `RightSymmetricWitt R σ` and
`σ → MvPolynomial σ R`. -/
@[expose]
noncomputable def coordLinearEquiv :
    RightSymmetricWitt R σ ≃ₗ[R] (σ → MvPolynomial σ R) where
  toFun := coeff
  invFun u := ⟨u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coordLinearEquiv_apply (a : RightSymmetricWitt R σ) :
    coordLinearEquiv R σ a = a.coeff := rfl

@[simp]
theorem coordLinearEquiv_symm_apply (u : σ → MvPolynomial σ R) :
    (coordLinearEquiv R σ).symm u = ⟨u⟩ := rfl

variable (R σ) in
/-- Canonical `R`-Lie algebra isomorphism between `(RightSymmetricWitt R σ, [·, ·])` (equipped
with its Lie-admissible commutator `⁅a, b⁆ = a * b - b * a`) and the Lie algebra of
`R`-derivations of `MvPolynomial σ R`, sending `∑_i u_i ∂_i` to `-∑_i u_i ∂_i`. -/
@[expose]
noncomputable def lieEquivDerivation [Fintype σ] :
    RightSymmetricWitt R σ ≃ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R) where
  toFun a := -MvPolynomial.mkDerivation R a.coeff
  invFun D := ⟨fun i ↦ -D (X i)⟩
  map_add' a b := by
    apply MvPolynomial.derivation_ext
    intro i
    simp [MvPolynomial.mkDerivation_X, add_comm]
  map_smul' r a := by
    apply MvPolynomial.derivation_ext
    intro i
    simp [MvPolynomial.mkDerivation_X]
  map_lie' {a b} := by
    apply MvPolynomial.derivation_ext
    intro i
    simp only [neg_apply, Derivation.commutator_apply, map_neg, neg_sub_neg,
      MvPolynomial.mkDerivation_X, Ring.lie_def, sub_coeff, mul_coeff]
    rw [mkDerivation_apply_eq_sum_pderiv, mkDerivation_apply_eq_sum_pderiv]
    ring
  left_inv a := ext fun i ↦ by simp [MvPolynomial.mkDerivation_X]
  right_inv D := MvPolynomial.derivation_ext fun i ↦ by simp [MvPolynomial.mkDerivation_X]

@[simp]
theorem lieEquivDerivation_apply [Fintype σ] (a : RightSymmetricWitt R σ) :
    lieEquivDerivation R σ a = -MvPolynomial.mkDerivation R a.coeff := rfl

@[simp]
theorem lieEquivDerivation_symm_apply [Fintype σ]
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) :
    (lieEquivDerivation R σ).symm D = ⟨fun i ↦ -D (X i)⟩ := rfl

/-- Under `lieEquivDerivation R σ`, an elementary vector field `u ∂_i` maps to the negated
polynomial derivation `-(u • ∂_i)`. -/
theorem lieEquivDerivation_term [Fintype σ] [DecidableEq σ] (i : σ) (u : MvPolynomial σ R) :
    lieEquivDerivation R σ (term i u) = -(u • MvPolynomial.pderiv i) := by
  apply MvPolynomial.derivation_ext
  intro j
  change -MvPolynomial.mkDerivation R (term i u).coeff (X j) =
    -(u * MvPolynomial.pderiv i (X j))
  rw [MvPolynomial.mkDerivation_X, term_coeff]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Pi.single_eq_of_ne (Ne.symm hij), MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]

/-- Under `lieEquivDerivation R σ`, a monomial vector field `x^α ∂_i` maps to the negated monomial
derivation `-MvPolynomial.derivationMonomial R α i`. -/
theorem lieEquivDerivation_term_monomial [Fintype σ] [DecidableEq σ] (α : σ →₀ ℕ) (i : σ) :
    lieEquivDerivation R σ (term i (monomial α 1)) = -MvPolynomial.derivationMonomial R α i := by
  rw [lieEquivDerivation_term, MvPolynomial.derivationMonomial_def]

/-- Evaluating the coordinate equivalence `MvPolynomial.derivationEvalEquiv` on
`lieEquivDerivation R σ a` recovers the negated coordinate family `-a.coeff`. -/
theorem derivationEvalEquiv_lieEquivDerivation [Fintype σ] (a : RightSymmetricWitt R σ) :
    MvPolynomial.derivationEvalEquiv R σ (lieEquivDerivation R σ a) = -a.coeff := by
  funext i
  rw [MvPolynomial.derivationEvalEquiv_apply]
  change -MvPolynomial.mkDerivation R a.coeff (X i) = -a.coeff i
  rw [MvPolynomial.mkDerivation_X]

end DerivationEquiv

end RightSymmetricWitt

end MvPolynomial
