module

public import PaperLib.RingTheory.Frobenius.TestIdeal
public import PaperLib.RingTheory.Frobenius.Purity
public import PaperLib.RingTheory.FrobeniusSplitting.CartierTrace
public import Mathlib.Data.ZMod.Basic

import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Cartier Operators, Cartier Frames, Cartier Subalgebras, and Polynomial Trace Duality

This module develops the general algebraic theory of graded $p^{-e}$-linear Cartier operators
`Ring.CartierOperator`, finite dual Cartier frames `Ring.CartierFrame`, Cartier subalgebras
`Ring.CartierSubalgebra`, localization and projective lifting of Cartier operators, and iterated
multivariate polynomial Frobenius traces `MvPolynomial.iteratedFrobeniusTrace`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Ring.CartierOperator`: additive endomorphisms $\varphi : R \to R$ satisfying
  $\varphi(r^{p^e} x) = r \varphi(x)$, equipped with graded composition, right multiplication,
  left $R$-module structure, and ideal images `Ring.CartierOperator.imageIdeal`.
- `Ring.CartierFrame`, `Ring.exists_cartierFrame`, `Ideal.frobeniusRoot_eq_iSup_imageIdeal`:
  finite dual Cartier frames characterizing bracket powers and Frobenius roots, and existence
  over Noetherian rings of prime characteristic $p$ with flat and finite Frobenius.
- `Ring.CartierOperator.localize`, `Ring.CartierOperator.localize_unique`,
  `Ring.CartierFrame.localize`, `Ideal.map_frobeniusRoot_localization`,
  `Ideal.map_testIdeal_localization`, `Ideal.fJumpingNumbers_localization_subset`,
  `Ring.CartierOperator.liftOfSurjective`:
  arbitrary localization of Cartier operators, frames, Frobenius roots, test ideals, and
  $F$-jumping numbers, together with projective lifting across surjective ring homomorphisms.
- `Ring.CartierSubalgebra`, `Ring.CartierSubalgebra.IsCompatible`,
  `Ring.CartierSubalgebra.full`, `Ring.CartierSubalgebra.exists_stabilize_ascending`:
  graded Cartier subalgebras, compatible ideals, and Noetherian stabilization.
- `MvPolynomial.iteratedFrobeniusTrace`, `MvPolynomial.coeff_iteratedFrobeniusTrace`,
  `MvPolynomial.existsUnique_eq_iteratedFrobeniusTrace_mul`: iterated polynomial Frobenius trace,
  coefficient formula, rank-1 trace duality, and concrete witnesses over `MvPolynomial (Fin 2)
  (ZMod p)`.
-/

public section

namespace PaperLib

namespace Ring

/-! ### 1. Graded `p⁻ᵉ`-linear Cartier operators -/

/-- A graded `p⁻ᵉ`-linear *Cartier operator* on a commutative semiring `R`: an additive
endomorphism `φ : R →+ R` satisfying `φ (r ^ p ^ e * x) = r * φ x` for all `r, x : R`. -/
structure CartierOperator (R : Type*) [CommSemiring R] (p e : ℕ) extends R →+ R where
  /-- `p⁻ᵉ`-linearity with respect to multiplication by `p ^ e`-th powers. -/
  map_pow_mul' : ∀ r x : R, toFun (r ^ p ^ e * x) = r * toFun x

namespace CartierOperator

section SemiringBasic

variable {R : Type*} [CommSemiring R] {p e : ℕ}

/-- Coercion from `CartierOperator R p e` to functions `R → R`. -/
instance instFunLike : FunLike (CartierOperator R p e) R R where
  coe φ := φ.toAddMonoidHom
  coe_injective φ ψ h := by
    cases φ; cases ψ; congr; exact DFunLike.coe_injective h

/-- Additive homomorphism class instance for `CartierOperator R p e`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (CartierOperator R p e) R R where
  map_zero φ := φ.toAddMonoidHom.map_zero
  map_add φ := φ.toAddMonoidHom.map_add

/-- Coercion of `φ.toAddMonoidHom` to a function agrees with coercing `φ` directly. -/
@[simp, grind =]
theorem coe_toAddMonoidHom (φ : CartierOperator R p e) : ⇑φ.toAddMonoidHom = φ := rfl

/-- Extensionality for `CartierOperator R p e`: two Cartier operators agree iff they agree
pointwise. -/
@[ext]
theorem ext {φ ψ : CartierOperator R p e} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- A Cartier operator maps `0` to `0`. -/
theorem map_zero (φ : CartierOperator R p e) : φ 0 = 0 := _root_.map_zero φ

/-- A Cartier operator preserves addition. -/
theorem map_add (φ : CartierOperator R p e) (x y : R) : φ (x + y) = φ x + φ y :=
  _root_.map_add φ x y

/-- `p⁻ᵉ`-linearity of `φ : CartierOperator R p e`: `φ (r ^ p ^ e * x) = r * φ x`. -/
@[simp, grind =]
theorem map_pow_mul (φ : CartierOperator R p e) (r x : R) : φ (r ^ p ^ e * x) = r * φ x :=
  φ.map_pow_mul' r x

/-- Zero Cartier operator of level `e`. -/
instance instZero : Zero (CartierOperator R p e) where
  zero := ⟨0, fun _ _ ↦ by simp⟩

/-- Evaluation of the zero Cartier operator at `x : R`. -/
@[simp, grind =]
theorem zero_apply (x : R) : (0 : CartierOperator R p e) x = 0 := rfl

/-- Pointwise addition of Cartier operators of level `e`. -/
instance instAdd : Add (CartierOperator R p e) where
  add φ ψ :=
    { toAddMonoidHom := φ.toAddMonoidHom + ψ.toAddMonoidHom
      map_pow_mul' := fun r x ↦ by
        change φ (r ^ p ^ e * x) + ψ (r ^ p ^ e * x) = r * (φ x + ψ x)
        rw [φ.map_pow_mul, ψ.map_pow_mul, mul_add] }

/-- Evaluation of `φ + ψ` at `x : R`. -/
@[simp, grind =]
theorem add_apply (φ ψ : CartierOperator R p e) (x : R) : (φ + ψ) x = φ x + ψ x := rfl

/-- Natural-number scalar multiplication on `CartierOperator R p e`. -/
instance instSMulNat : SMul ℕ (CartierOperator R p e) where
  smul n φ :=
    { toAddMonoidHom := n • φ.toAddMonoidHom
      map_pow_mul' := fun r x ↦ by
        change n • φ (r ^ p ^ e * x) = r * (n • φ x)
        rw [φ.map_pow_mul, mul_smul_comm] }

/-- Commutative additive monoid structure on `CartierOperator R p e`. -/
instance instAddCommMonoid : AddCommMonoid (CartierOperator R p e) :=
  (show Function.Injective (toAddMonoidHom : CartierOperator R p e → (R →+ R)) from
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl).addCommMonoid _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The identity Cartier operator of level `0`. -/
def id : CartierOperator R p 0 where
  toAddMonoidHom := AddMonoidHom.id R
  map_pow_mul' r x := by simp

/-- Evaluation of `CartierOperator.id` at `x : R`. -/
@[simp, grind =]
theorem id_apply (x : R) : (CartierOperator.id (R := R) (p := p)) x = x := by rfl

/-- Graded composition of Cartier operators: composing a level-`e₁` operator with a level-`e₂`
operator produces a level-`(e₁ + e₂)` operator. -/
def comp {e₁ e₂ : ℕ} (φ : CartierOperator R p e₁) (ψ : CartierOperator R p e₂) :
    CartierOperator R p (e₁ + e₂) where
  toAddMonoidHom := φ.toAddMonoidHom.comp ψ.toAddMonoidHom
  map_pow_mul' r x := by
    change φ (ψ (r ^ p ^ (e₁ + e₂) * x)) = r * φ (ψ x)
    rw [pow_add, pow_mul, ψ.map_pow_mul, φ.map_pow_mul]

/-- Evaluation of `φ.comp ψ` at `x : R`. -/
@[simp, grind =]
theorem comp_apply {e₁ e₂ : ℕ} (φ : CartierOperator R p e₁) (ψ : CartierOperator R p e₂) (x : R) :
    (φ.comp ψ) x = φ (ψ x) := by rfl

/-- Right premultiplication of a Cartier operator `φ` by `a : R`: `x ↦ φ (a * x)`. -/
def mulRight (φ : CartierOperator R p e) (a : R) : CartierOperator R p e where
  toAddMonoidHom := φ.toAddMonoidHom.comp (AddMonoidHom.mulLeft a)
  map_pow_mul' r x := by
    change φ (a * (r ^ p ^ e * x)) = r * φ (a * x)
    rw [mul_left_comm, φ.map_pow_mul]

/-- Evaluation of `φ.mulRight a` at `x : R`. -/
@[simp, grind =]
theorem mulRight_apply (φ : CartierOperator R p e) (a x : R) :
    φ.mulRight a x = φ (a * x) := by rfl

/-- Premultiplication by `1` leaves a Cartier operator unchanged. -/
@[simp, grind =]
theorem mulRight_one (φ : CartierOperator R p e) : φ.mulRight 1 = φ :=
  ext fun x ↦ by rw [mulRight_apply, one_mul]

/-- Associativity of right premultiplication: `(φ.mulRight a).mulRight b = φ.mulRight (a * b)`. -/
theorem mulRight_mul (φ : CartierOperator R p e) (a b : R) :
    (φ.mulRight a).mulRight b = φ.mulRight (a * b) :=
  ext fun x ↦ by rw [mulRight_apply, mulRight_apply, mulRight_apply, mul_assoc]

/-- Right premultiplication associates with composition:
`(φ.comp ψ).mulRight a = φ.comp (ψ.mulRight a)`. -/
theorem comp_mulRight {e₁ e₂ : ℕ} (φ : CartierOperator R p e₁) (ψ : CartierOperator R p e₂)
    (a : R) :
    (φ.comp ψ).mulRight a = φ.comp (ψ.mulRight a) :=
  ext fun _ ↦ by rfl

/-- Cartier commutation relation: `(φ.mulRight a).comp ψ = (φ.comp ψ).mulRight (a ^ p ^ e₂)`. -/
theorem mulRight_comp {e₁ e₂ : ℕ} (φ : CartierOperator R p e₁) (ψ : CartierOperator R p e₂)
    (a : R) :
    (φ.mulRight a).comp ψ = (φ.comp ψ).mulRight (a ^ p ^ e₂) :=
  ext fun x ↦ by rw [comp_apply, mulRight_apply, mulRight_apply, comp_apply, ψ.map_pow_mul]

/-- Every Cartier operator of level `e` maps `J.bracketPow (p ^ e)` into `J`. -/
theorem map_mem_of_mem_bracketPow (φ : CartierOperator R p e) {J : Ideal R} {x : R}
    (hx : x ∈ J.bracketPow (p ^ e)) :
    φ x ∈ J := by
  have hmul : ∀ s : R, φ (s * x) ∈ J := by
    rw [Ideal.bracketPow_def] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro s
      obtain ⟨r, hr, rfl⟩ := hy
      rw [mul_comm s, φ.map_pow_mul]
      exact J.mul_mem_right _ hr
    | zero =>
      intro s
      rw [mul_zero, φ.map_zero]
      exact J.zero_mem
    | add u v _ _ ihu ihv =>
      intro s
      rw [mul_add, φ.map_add]
      exact J.add_mem (ihu s) (ihv s)
    | smul t u _ ihu =>
      intro s
      change φ (s * (t * u)) ∈ J
      rw [← mul_assoc]
      exact ihu (s * t)
  simpa only [one_mul] using hmul 1

/-- The ideal image `φ(I)` of an ideal `I : Ideal R` under a Cartier operator `φ`. Because
`r * φ x = φ (r ^ p ^ e * x)`, the set-theoretic image `φ '' I` is already an ideal. -/
def imageIdeal (φ : CartierOperator R p e) (I : Ideal R) : Ideal R where
  carrier := φ '' (I : Set R)
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I.add_mem hx hy, φ.map_add x y⟩
  zero_mem' := ⟨0, I.zero_mem, φ.map_zero⟩
  smul_mem' := by
    rintro r _ ⟨x, hx, rfl⟩
    exact ⟨r ^ p ^ e * x, I.mul_mem_left _ hx, φ.map_pow_mul r x⟩

/-- Membership characterization for `CartierOperator.imageIdeal`. -/
@[grind =]
theorem mem_imageIdeal_iff (φ : CartierOperator R p e) (I : Ideal R) (y : R) :
    y ∈ φ.imageIdeal I ↔ ∃ x ∈ I, φ x = y := by rfl

/-- `CartierOperator.imageIdeal` is monotone in the ideal argument. -/
theorem imageIdeal_mono (φ : CartierOperator R p e) {I J : Ideal R} (h : I ≤ J) :
    φ.imageIdeal I ≤ φ.imageIdeal J := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

/-- The image of the zero ideal under any Cartier operator is `⊥`. -/
@[simp, grind =]
theorem imageIdeal_bot (φ : CartierOperator R p e) : φ.imageIdeal ⊥ = ⊥ := by
  ext y
  simp [mem_imageIdeal_iff, Submodule.mem_bot, eq_comm]

/-- The image of an ideal under the identity Cartier operator is the ideal itself. -/
@[simp, grind =]
theorem imageIdeal_id (I : Ideal R) :
    (CartierOperator.id (R := R) (p := p)).imageIdeal I = I := by
  ext y
  simp [mem_imageIdeal_iff]

/-- Functoriality of `imageIdeal` with respect to composition:
`(φ.comp ψ).imageIdeal I = φ.imageIdeal (ψ.imageIdeal I)`. -/
theorem imageIdeal_comp {e₁ e₂ : ℕ} (φ : CartierOperator R p e₁) (ψ : CartierOperator R p e₂)
    (I : Ideal R) :
    (φ.comp ψ).imageIdeal I = φ.imageIdeal (ψ.imageIdeal I) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨ψ x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- `CartierOperator.imageIdeal` commutes with arbitrary suprema of ideals. -/
theorem imageIdeal_iSup {ι : Sort*} (φ : CartierOperator R p e) (I : ι → Ideal R) :
    φ.imageIdeal (⨆ i, I i) = ⨆ i, φ.imageIdeal (I i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ φ.imageIdeal_mono (le_iSup I i))
  rintro _ ⟨x, hx, rfl⟩
  induction hx using Submodule.iSup_induction' with
  | mem i y hy => exact le_iSup (fun j ↦ φ.imageIdeal (I j)) i ⟨y, hy, rfl⟩
  | zero => rw [φ.map_zero]; exact Submodule.zero_mem _
  | add u v _ _ ihu ihv => rw [φ.map_add]; exact add_mem ihu ihv

/-- For every commutative semiring `R` and Cartier operator `φ : CartierOperator R p e`,
`φ.imageIdeal I ≤ I.frobeniusRoot p e`. -/
theorem imageIdeal_le_frobeniusRoot (φ : CartierOperator R p e) (I : Ideal R) :
    φ.imageIdeal I ≤ I.frobeniusRoot p e := by
  rw [Ideal.frobeniusRoot_def]
  refine le_sInf fun J hJ ↦ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact φ.map_mem_of_mem_bracketPow (hJ hx)

/-- Projection inequality for Cartier operators:
`φ.imageIdeal (K.bracketPow (p ^ e) * I) ≤ K * φ.imageIdeal I`. -/
theorem imageIdeal_bracketPow_mul_le (φ : CartierOperator R p e) (K I : Ideal R) :
    φ.imageIdeal (K.bracketPow (p ^ e) * I) ≤ K * φ.imageIdeal I := by
  rintro _ ⟨z, hz, rfl⟩
  refine Submodule.mul_induction_on hz (fun u hu x hx ↦ ?_) (fun u v hu hv ↦ ?_)
  · have hmul : ∀ s : R, φ ((s * u) * x) ∈ K * φ.imageIdeal I := by
      rw [Ideal.bracketPow_def] at hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        intro s
        obtain ⟨r, hr, rfl⟩ := hy
        have hassoc : (s * r ^ p ^ e) * x = r ^ p ^ e * (s * x) := by ring
        rw [hassoc, φ.map_pow_mul]
        exact Ideal.mul_mem_mul hr ⟨s * x, I.mul_mem_left s hx, rfl⟩
      | zero =>
        intro s
        rw [mul_zero, zero_mul, φ.map_zero]
        exact (K * φ.imageIdeal I).zero_mem
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        intro s
        rw [mul_add, add_mul, φ.map_add]
        exact (K * φ.imageIdeal I).add_mem (ih₁ s) (ih₂ s)
      | smul t u₁ _ ih₁ =>
        intro s
        change φ ((s * (t * u₁)) * x) ∈ K * φ.imageIdeal I
        rw [← mul_assoc s t u₁]
        exact ih₁ (s * t)
    simpa only [one_mul] using hmul 1
  · rw [φ.map_add]
    exact (K * φ.imageIdeal I).add_mem hu hv

end SemiringBasic

section RingAlgebra

variable {R : Type*} [CommRing R] {p e : ℕ}

/-- Pointwise negation on `CartierOperator R p e`. -/
instance instNeg : Neg (CartierOperator R p e) where
  neg φ :=
    { toAddMonoidHom := -φ.toAddMonoidHom
      map_pow_mul' := fun r x ↦ by
        change -φ (r ^ p ^ e * x) = r * (-φ x)
        rw [φ.map_pow_mul, mul_neg] }

/-- Evaluation of `-φ` at `x : R`. -/
@[simp, grind =]
theorem neg_apply (φ : CartierOperator R p e) (x : R) : (-φ) x = -φ x := rfl

/-- Pointwise subtraction on `CartierOperator R p e`. -/
instance instSub : Sub (CartierOperator R p e) where
  sub φ ψ :=
    { toAddMonoidHom := φ.toAddMonoidHom - ψ.toAddMonoidHom
      map_pow_mul' := fun r x ↦ by
        change φ (r ^ p ^ e * x) - ψ (r ^ p ^ e * x) = r * (φ x - ψ x)
        rw [φ.map_pow_mul, ψ.map_pow_mul, mul_sub] }

/-- Evaluation of `φ - ψ` at `x : R`. -/
@[simp, grind =]
theorem sub_apply (φ ψ : CartierOperator R p e) (x : R) : (φ - ψ) x = φ x - ψ x := rfl

/-- Integer scalar multiplication on `CartierOperator R p e`. -/
instance instSMulInt : SMul ℤ (CartierOperator R p e) where
  smul n φ :=
    { toAddMonoidHom := n • φ.toAddMonoidHom
      map_pow_mul' := fun r x ↦ by
        change n • φ (r ^ p ^ e * x) = r * (n • φ x)
        rw [φ.map_pow_mul, mul_smul_comm] }

/-- Abelian group structure on `CartierOperator R p e`. -/
instance instAddCommGroup : AddCommGroup (CartierOperator R p e) :=
  (show Function.Injective (toAddMonoidHom : CartierOperator R p e → (R →+ R)) from
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl).addCommGroup _ rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Left `R`-scalar action on `CartierOperator R p e`: `(a • φ) x = a * φ x`. -/
instance instSMul : SMul R (CartierOperator R p e) where
  smul a φ :=
    { toAddMonoidHom := (AddMonoidHom.mulLeft a).comp φ.toAddMonoidHom
      map_pow_mul' := fun r x ↦ by
        change a * φ (r ^ p ^ e * x) = r * (a * φ x)
        rw [φ.map_pow_mul, mul_left_comm] }

/-- Evaluation of the left scalar action `(a • φ) x = a * φ x`. -/
@[simp, grind =]
theorem smul_apply (a : R) (φ : CartierOperator R p e) (x : R) : (a • φ) x = a * φ x := by rfl

/-- Left `R`-module structure on `CartierOperator R p e`. -/
instance instModule : Module R (CartierOperator R p e) where
  one_smul φ := ext fun x ↦ by simp
  mul_smul a b φ := ext fun x ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp [mul_add]
  add_smul _ _ _ := ext fun _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ ↦ by simp

/-- Right premultiplication by `a ^ p ^ e` coincides with left scalar multiplication by `a`:
`φ.mulRight (a ^ p ^ e) = a • φ`. -/
theorem mulRight_pow_eq_smul (φ : CartierOperator R p e) (a : R) :
    φ.mulRight (a ^ p ^ e) = a • φ :=
  ext fun x ↦ by rw [mulRight_apply, smul_apply, φ.map_pow_mul]

end RingAlgebra

end CartierOperator

/-! ### 2. Finite dual Cartier frames and Frobenius-root characterization -/

/-- A finite dual *Cartier frame* of level `e` on a commutative semiring `R`: a finite tuple of
generators `basis : Fin n → R` and dual Cartier operators `ops : Fin n → CartierOperator R p e`
reconstructing every element `x : R` as `∑ i, (ops i x) ^ p ^ e * basis i = x`. -/
structure CartierFrame (R : Type*) [CommSemiring R] (p e : ℕ) where
  /-- Number of frame generators. -/
  n : ℕ
  /-- Dual frame generators in `R`. -/
  basis : Fin n → R
  /-- Coordinate Cartier operators of level `e`. -/
  ops : Fin n → CartierOperator R p e
  /-- Reconstruction identity `∑ i, (ops i x) ^ p ^ e * basis i = x`. -/
  sum_pow_mul : ∀ x : R, ∑ i : Fin n, (ops i x) ^ p ^ e * basis i = x

namespace CartierFrame

variable {R : Type*} [CommSemiring R] {p e : ℕ}

/-- Membership in the `p ^ e`-th bracket power is detected coordinatewise by a Cartier frame:
`x ∈ J.bracketPow (p ^ e) ↔ ∀ i, F.ops i x ∈ J`. -/
theorem mem_bracketPow_iff (F : CartierFrame R p e) {J : Ideal R} {x : R} :
    x ∈ J.bracketPow (p ^ e) ↔ ∀ i : Fin F.n, F.ops i x ∈ J := by
  refine ⟨fun hx i ↦ (F.ops i).map_mem_of_mem_bracketPow hx, fun hall ↦ ?_⟩
  rw [← F.sum_pow_mul x]
  exact Submodule.sum_mem _ fun i _ ↦
    (J.bracketPow (p ^ e)).mul_mem_right (F.basis i) (Ideal.pow_mem_bracketPow (hall i) (p ^ e))

/-- A Cartier frame computes every Frobenius root as the finite supremum of its operator images:
`I.frobeniusRoot p e = ⨆ i, (F.ops i).imageIdeal I`. -/
theorem frobeniusRoot_eq_iSup (F : CartierFrame R p e) (I : Ideal R) :
    I.frobeniusRoot p e = ⨆ i : Fin F.n, (F.ops i).imageIdeal I := by
  refine le_antisymm (Ideal.frobeniusRoot_le_of_le_bracketPow fun x hx ↦ ?_)
    (iSup_le fun i ↦ (F.ops i).imageIdeal_le_frobeniusRoot I)
  exact F.mem_bracketPow_iff.mpr fun i ↦
    le_iSup (fun j ↦ (F.ops j).imageIdeal I) i ⟨x, hx, rfl⟩

/-- Explicit generating set for the Frobenius root of `Ideal.span S` in terms of a Cartier frame:
`(Ideal.span S).frobeniusRoot p e = Ideal.span {y | ∃ s ∈ S, ∃ i j, F.ops i (F.basis j * s) = y}`.
-/
theorem frobeniusRoot_eq_span_mulRight (F : CartierFrame R p e) (S : Set R) :
    (Ideal.span S).frobeniusRoot p e =
      Ideal.span {y : R | ∃ s ∈ S, ∃ i j : Fin F.n, F.ops i (F.basis j * s) = y} := by
  let K := Ideal.span {y : R | ∃ s ∈ S, ∃ i j : Fin F.n, F.ops i (F.basis j * s) = y}
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · rw [F.frobeniusRoot_eq_iSup]
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hmul : ∀ r : R, F.ops i (r * x) ∈ K := by
      induction hx using Submodule.span_induction with
      | mem s hs =>
        intro r
        have hr : r * s = ∑ j : Fin F.n, (F.ops j r) ^ p ^ e * (F.basis j * s) := by
          conv_lhs => rw [← F.sum_pow_mul r]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hr, map_sum]
        refine Submodule.sum_mem K fun j _ ↦ ?_
        rw [(F.ops i).map_pow_mul]
        exact K.mul_mem_left (F.ops j r) (Ideal.subset_span ⟨s, hs, i, j, rfl⟩)
      | zero =>
        intro r
        rw [mul_zero, (F.ops i).map_zero]
        exact K.zero_mem
      | add u v _ _ ihu ihv =>
        intro r
        rw [mul_add, (F.ops i).map_add]
        exact K.add_mem (ihu r) (ihv r)
      | smul t u _ ihu =>
        intro r
        change F.ops i (r * (t * u)) ∈ K
        rw [← mul_assoc]
        exact ihu (r * t)
    simpa only [one_mul] using hmul 1
  · rintro _ ⟨s, hs, i, j, rfl⟩
    exact (F.ops i).imageIdeal_le_frobeniusRoot (Ideal.span S)
      ⟨F.basis j * s, (Ideal.span S).mul_mem_left (F.basis j) (Ideal.subset_span hs), rfl⟩

end CartierFrame

/-! ### Private Frobenius-pushforward module machinery for existence and lifting -/

section FrobModulePrivate

private lemma iterateFrobenius_finite {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (hfin : (frobenius R p).Finite) : ∀ e : ℕ, (iterateFrobenius R p e).Finite
  | 0 => by rw [iterateFrobenius_zero]; exact RingHom.Finite.id R
  | e + 1 => by
    have hstep : iterateFrobenius R p (e + 1) =
        (frobenius R p).comp (iterateFrobenius R p e) := by
      rw [add_comm e 1, iterateFrobenius_add, iterateFrobenius_one]
    rw [hstep]
    exact RingHom.Finite.comp hfin (iterateFrobenius_finite p hfin e)

private lemma iterateFrobenius_flat {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (hflat : (frobenius R p).Flat) : ∀ e : ℕ, (iterateFrobenius R p e).Flat
  | 0 => by rw [iterateFrobenius_zero]; exact RingHom.Flat.id R
  | e + 1 => by
    have hstep : iterateFrobenius R p (e + 1) =
        (frobenius R p).comp (iterateFrobenius R p e) := by
      rw [add_comm e 1, iterateFrobenius_add, iterateFrobenius_one]
    rw [hstep]
    exact RingHom.Flat.comp (iterateFrobenius_flat p hflat e) hflat

private structure FrobModule (R : Type*) (p e : ℕ) where
  val : R

private instance instCommRingFrobModule {R : Type*} [CommRing R] (p e : ℕ) :
    CommRing (FrobModule R p e) where
  add x y := ⟨x.val + y.val⟩
  add_assoc _ _ _ := congrArg FrobModule.mk (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := congrArg FrobModule.mk (zero_add _)
  add_zero _ := congrArg FrobModule.mk (add_zero _)
  nsmul k x := ⟨k • x.val⟩
  nsmul_zero _ := congrArg FrobModule.mk (zero_smul ℕ _)
  nsmul_succ k _ := congrArg FrobModule.mk (succ_nsmul _ k)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg _ _ := congrArg FrobModule.mk (sub_eq_add_neg _ _)
  zsmul k x := ⟨k • x.val⟩
  zsmul_zero' _ := congrArg FrobModule.mk (zero_smul ℤ _)
  zsmul_succ' k _ := congrArg FrobModule.mk (SubNegMonoid.zsmul_succ' k _)
  zsmul_neg' k _ := congrArg FrobModule.mk (SubNegMonoid.zsmul_neg' k _)
  neg_add_cancel _ := congrArg FrobModule.mk (neg_add_cancel _)
  add_comm _ _ := congrArg FrobModule.mk (add_comm _ _)
  mul x y := ⟨x.val * y.val⟩
  left_distrib _ _ _ := congrArg FrobModule.mk (mul_add _ _ _)
  right_distrib _ _ _ := congrArg FrobModule.mk (add_mul _ _ _)
  zero_mul _ := congrArg FrobModule.mk (zero_mul _)
  mul_zero _ := congrArg FrobModule.mk (mul_zero _)
  mul_assoc _ _ _ := congrArg FrobModule.mk (mul_assoc _ _ _)
  one := ⟨1⟩
  one_mul _ := congrArg FrobModule.mk (one_mul _)
  mul_one _ := congrArg FrobModule.mk (mul_one _)
  natCast n := ⟨n⟩
  natCast_zero := congrArg FrobModule.mk Nat.cast_zero
  natCast_succ n := congrArg FrobModule.mk (Nat.cast_succ n)
  intCast n := ⟨n⟩
  intCast_ofNat n := congrArg FrobModule.mk (Int.cast_natCast n)
  intCast_negSucc n := congrArg FrobModule.mk (Int.cast_negSucc n)
  npow k x := ⟨x.val ^ k⟩
  npow_zero _ := congrArg FrobModule.mk (pow_zero _)
  npow_succ k _ := congrArg FrobModule.mk (pow_succ _ k)
  mul_comm _ _ := congrArg FrobModule.mk (mul_comm _ _)

private def FrobModule.ringEquiv {R : Type*} [CommRing R] (p e : ℕ) :
    FrobModule R p e ≃+* R where
  toFun := FrobModule.val
  invFun := FrobModule.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private instance instAlgebraFrobModule {R : Type*} [CommRing R] (p e : ℕ) [ExpChar R p] :
    Algebra R (FrobModule R p e) :=
  ((FrobModule.ringEquiv (R := R) p e).symm.toRingHom.comp (iterateFrobenius R p e)).toAlgebra

private lemma frobModule_finite_and_projective {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [ExpChar R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (e : ℕ) :
    Module.Finite R (FrobModule R p e) ∧ Module.Projective R (FrobModule R p e) := by
  have hfin_hom : (algebraMap R (FrobModule R p e)).Finite :=
    RingHom.Finite.comp
      (RingHom.Finite.of_surjective _ (FrobModule.ringEquiv (R := R) p e).symm.surjective)
      (iterateFrobenius_finite p hfin e)
  have hflat_hom : (algebraMap R (FrobModule R p e)).Flat :=
    RingHom.Flat.comp (iterateFrobenius_flat p hflat e)
      (RingHom.Flat.of_bijective (FrobModule.ringEquiv (R := R) p e).symm.bijective)
  have _ : Module.Finite R (FrobModule R p e) := RingHom.finite_algebraMap.mp hfin_hom
  have _ : Module.Flat R (FrobModule R p e) := RingHom.flat_algebraMap_iff.mp hflat_hom
  have _ : Module.FinitePresentation R (FrobModule R p e) :=
    Module.finitePresentation_of_finite R (FrobModule R p e)
  have hproj : Module.Projective R (FrobModule R p e) :=
    (Module.freeLocus_eq_univ_iff (R := R) (M := FrobModule R p e)).mp
      (Module.freeLocus_eq_univ (R := R) (M := FrobModule R p e))
  exact ⟨inferInstance, hproj⟩

end FrobModulePrivate

/-- Over any Noetherian commutative ring `R` of prime characteristic `p` with flat and finite
Frobenius, a finite dual `CartierFrame R p e` exists at every level `e : ℕ`. -/
theorem exists_cartierFrame {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (e : ℕ) :
    Nonempty (CartierFrame R p e) := by
  classical
  have _ : ExpChar R p := .prime Fact.out
  obtain ⟨_, _⟩ := frobModule_finite_and_projective p hflat hfin e
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := FrobModule R p e)
  let π : (s →₀ R) →ₗ[R] FrobModule R p e := Finsupp.linearCombination R Subtype.val
  have hsurj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe_subtype]
    exact hs
  obtain ⟨σ₀, hσ₀⟩ := Module.projective_lifting_property π LinearMap.id hsurj
  let eqv := s.equivFin
  refine ⟨{
    n := s.card
    basis := fun i ↦ (eqv.symm i).1.val
    ops := fun i ↦
      { toFun := fun x ↦ σ₀ ⟨x⟩ (eqv.symm i)
        map_zero' := by
          change σ₀ (0 : FrobModule R p e) (eqv.symm i) = 0
          rw [map_zero, Finsupp.zero_apply]
        map_add' := fun x y ↦ by
          change σ₀ (⟨x⟩ + ⟨y⟩) (eqv.symm i) = _
          rw [map_add, Finsupp.add_apply]
        map_pow_mul' := fun r x ↦ by
          change σ₀ (r • ⟨x⟩) (eqv.symm i) = r * σ₀ ⟨x⟩ (eqv.symm i)
          rw [σ₀.map_smul, Finsupp.smul_apply, smul_eq_mul] }
    sum_pow_mul := fun x ↦ by
      have hx : (π (σ₀ ⟨x⟩)).val = x := congrArg FrobModule.val (LinearMap.congr_fun hσ₀ ⟨x⟩)
      have hπ : π (σ₀ ⟨x⟩) = ∑ a : s, (σ₀ ⟨x⟩ a) • a.1 := by
        dsimp only [π]
        rw [Finsupp.linearCombination_apply,
          Finsupp.sum_fintype (σ₀ ⟨x⟩) (fun i a ↦ a • i.1) (fun _ ↦ zero_smul R _)]
      have hval : ∀ t : Finset s, (∑ a ∈ t, (σ₀ ⟨x⟩ a) • a.1).val =
          ∑ a ∈ t, (σ₀ ⟨x⟩ a) ^ p ^ e * a.1.val := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => rfl
        | insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat]
          exact congrArg ((σ₀ ⟨x⟩ a) ^ p ^ e * a.1.val + ·) ih
      exact (Equiv.sum_comp eqv.symm fun a : s ↦ (σ₀ ⟨x⟩ a) ^ p ^ e * a.1.val).trans
        ((hval Finset.univ).symm.trans (by rw [← hπ, hx])) }⟩

end Ring

namespace Ideal

/-- Over a Noetherian ring `R` of prime characteristic `p` with flat and finite Frobenius, the
`e`-th Frobenius root `I.frobeniusRoot p e` equals the supremum of `φ.imageIdeal I` over all
Cartier operators `φ : Ring.CartierOperator R p e`. -/
theorem frobeniusRoot_eq_iSup_imageIdeal {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (e : ℕ) (I : Ideal R) :
    I.frobeniusRoot p e = ⨆ φ : Ring.CartierOperator R p e, φ.imageIdeal I := by
  refine le_antisymm ?_ (iSup_le fun φ ↦ φ.imageIdeal_le_frobeniusRoot I)
  obtain ⟨F⟩ := Ring.exists_cartierFrame p hflat hfin e
  rw [F.frobeniusRoot_eq_iSup I]
  exact iSup_le fun i ↦ le_iSup (fun φ : Ring.CartierOperator R p e ↦ φ.imageIdeal I) (F.ops i)

end Ideal

/-! ### 3. Localization and projective lifting of Cartier operators -/

namespace Ring

namespace CartierOperator

section Localization

variable {R : Type*} [CommRing R] {p e : ℕ}

private lemma localize_mk'_well_defined (hp : p ≠ 0) (W : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization W S]
    (φ : CartierOperator R p e) (x : R) (s : W) :
    let p_z := IsLocalization.sec W (IsLocalization.mk' S x s)
    IsLocalization.mk' S (φ (p_z.1 * (p_z.2 : R) ^ (p ^ e - 1))) p_z.2 =
      IsLocalization.mk' S (φ (x * (s : R) ^ (p ^ e - 1))) s := by
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (Nat.pos_of_ne_zero hp)
  have hpow_pe : ∀ z : R, z ^ p ^ e = z ^ (p ^ e - 1) * z := fun z ↦ by
    conv_lhs => rw [← Nat.sub_add_cancel hpe_pos, pow_succ]
  set p_z := IsLocalization.sec W (IsLocalization.mk' S x s)
  have hsec : IsLocalization.mk' S p_z.1 p_z.2 = IsLocalization.mk' S x s :=
    IsLocalization.mk'_sec (M := W) S (IsLocalization.mk' S x s)
  have heq_alg : algebraMap R S ((s : R) * p_z.1) = algebraMap R S ((p_z.2 : R) * x) :=
    (IsLocalization.mk'_eq_iff_eq (M := W) (S := S)).mp hsec
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists W S).mp heq_alg
  refine (IsLocalization.mk'_eq_iff_eq (M := W) (S := S)).mpr ?_
  refine (IsLocalization.eq_iff_exists W S).mpr ⟨t, ?_⟩
  have hpow_eq : ((t : R) * (s : R)) ^ p ^ e * (p_z.1 * (p_z.2 : R) ^ (p ^ e - 1)) =
      ((t : R) * (p_z.2 : R)) ^ p ^ e * (x * (s : R) ^ (p ^ e - 1)) := by
    calc ((t : R) * (s : R)) ^ p ^ e * (p_z.1 * (p_z.2 : R) ^ (p ^ e - 1))
        = ((t : R) * (s : R)) ^ (p ^ e - 1) * (p_z.2 : R) ^ (p ^ e - 1) *
            ((t : R) * ((s : R) * p_z.1)) := by rw [hpow_pe ((t : R) * (s : R))]; ring
      _ = ((t : R) * (s : R)) ^ (p ^ e - 1) * (p_z.2 : R) ^ (p ^ e - 1) *
            ((t : R) * ((p_z.2 : R) * x)) := by rw [ht]
      _ = ((t : R) * (p_z.2 : R)) ^ p ^ e * (x * (s : R) ^ (p ^ e - 1)) := by
          rw [hpow_pe ((t : R) * (p_z.2 : R)), mul_pow, mul_pow]; ring
  have hφ := congrArg φ hpow_eq
  rw [φ.map_pow_mul, φ.map_pow_mul] at hφ
  change (t : R) * ((s : R) * φ (p_z.1 * (p_z.2 : R) ^ (p ^ e - 1))) =
    (t : R) * ((p_z.2 : R) * φ (x * (s : R) ^ (p ^ e - 1)))
  linear_combination hφ

/-- Localization of a Cartier operator `φ : CartierOperator R p e` (`p ≠ 0`) to any localization
`S` of `R` at `W : Submonoid R`, characterized by
`φ.localize hp W S (mk' S x s) = mk' S (φ (x * s ^ (p ^ e - 1))) s`. -/
noncomputable def localize (φ : CartierOperator R p e) (hp : p ≠ 0) (W : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization W S] : CartierOperator S p e :=
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (Nat.pos_of_ne_zero hp)
  have hpow_pe : ∀ z : R, z ^ p ^ e = z ^ (p ^ e - 1) * z := fun z ↦ by
    conv_lhs => rw [← Nat.sub_add_cancel hpe_pos, pow_succ]
  let f (z : S) : S :=
    let p_z := IsLocalization.sec W z
    IsLocalization.mk' S (φ (p_z.1 * (p_z.2 : R) ^ (p ^ e - 1))) p_z.2
  have hf_mk : ∀ (x : R) (s : W),
      f (IsLocalization.mk' S x s) = IsLocalization.mk' S (φ (x * (s : R) ^ (p ^ e - 1))) s :=
    localize_mk'_well_defined hp W S φ
  { toFun := f
    map_zero' := by
      have h0 : (0 : S) = IsLocalization.mk' S 0 (1 : W) :=
        (IsLocalization.mk'_zero (M := W) 1).symm
      rw [h0, hf_mk, zero_mul, φ.map_zero, IsLocalization.mk'_zero]
    map_add' := fun z₁ z₂ ↦ by
      obtain ⟨⟨x₁, s₁⟩, hz₁⟩ := IsLocalization.mk'_surjective W z₁
      obtain ⟨⟨x₂, s₂⟩, hz₂⟩ := IsLocalization.mk'_surjective W z₂
      dsimp only at hz₁ hz₂
      rw [← hz₁, ← hz₂, ← IsLocalization.mk'_add, hf_mk, hf_mk, hf_mk, ← IsLocalization.mk'_add]
      congr 1
      have hsum : (x₁ * (s₂ : R) + x₂ * (s₁ : R)) * ((s₁ * s₂ : W) : R) ^ (p ^ e - 1) =
          (s₂ : R) ^ p ^ e * (x₁ * (s₁ : R) ^ (p ^ e - 1)) +
            (s₁ : R) ^ p ^ e * (x₂ * (s₂ : R) ^ (p ^ e - 1)) := by
        rw [Submonoid.coe_mul, mul_pow, hpow_pe (s₁ : R), hpow_pe (s₂ : R)]
        ring
      rw [hsum, φ.map_add, φ.map_pow_mul, φ.map_pow_mul]
      ring
    map_pow_mul' := fun z w ↦ by
      obtain ⟨⟨x, s⟩, hz⟩ := IsLocalization.mk'_surjective W z
      obtain ⟨⟨y, t⟩, hw⟩ := IsLocalization.mk'_surjective W w
      dsimp only at hz hw
      rw [← hz, ← hw, ← IsLocalization.mk'_pow, ← IsLocalization.mk'_mul, hf_mk, hf_mk,
        ← IsLocalization.mk'_mul]
      refine (IsLocalization.mk'_eq_iff_eq (M := W) (S := S)).mpr ?_
      congr 1
      have hmul : (x ^ p ^ e * y) * ((s ^ p ^ e * t : W) : R) ^ (p ^ e - 1) =
          (x * (s : R) ^ (p ^ e - 1)) ^ p ^ e * (y * (t : R) ^ (p ^ e - 1)) := by
        simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm (p ^ e) (p ^ e - 1), pow_mul]
        ring
      rw [hmul, φ.map_pow_mul]
      simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
      rw [hpow_pe (s : R)]
      ring }

/-- Evaluation of `φ.localize hp W S` on a fraction `IsLocalization.mk' S x s`. -/
@[simp, grind =]
theorem localize_mk' (φ : CartierOperator R p e) (hp : p ≠ 0) (W : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization W S] (x : R) (s : W) :
    φ.localize hp W S (IsLocalization.mk' S x s) =
      IsLocalization.mk' S (φ (x * (s : R) ^ (p ^ e - 1))) s :=
  localize_mk'_well_defined hp W S φ x s

/-- `φ.localize hp W S` commutes with `algebraMap R S`. -/
@[simp, grind =]
theorem localize_algebraMap (φ : CartierOperator R p e) (hp : p ≠ 0) (W : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization W S] (x : R) :
    φ.localize hp W S (algebraMap R S x) = algebraMap R S (φ x) := by
  rw [← IsLocalization.mk'_one (M := W) S x, localize_mk']
  simp [IsLocalization.mk'_one]

/-- **Uniqueness of the localization of a Cartier operator**: any level-`e` Cartier operator `ψ`
on `S` extending `φ` along `algebraMap R S` equals `φ.localize hp W S`. -/
theorem localize_unique (φ : CartierOperator R p e) (hp : p ≠ 0) (W : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization W S]
    (ψ : CartierOperator S p e)
    (hψ : ∀ x : R, ψ (algebraMap R S x) = algebraMap R S (φ x)) :
    ψ = φ.localize hp W S := by
  ext z
  obtain ⟨⟨x, s⟩, hz⟩ := IsLocalization.mk'_surjective W z
  dsimp only at hz
  rw [← hz]
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (Nat.pos_of_ne_zero hp)
  have hpow_pe : (s : R) ^ p ^ e = (s : R) ^ (p ^ e - 1) * (s : R) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpe_pos, pow_succ]
  have hmul : IsLocalization.mk' S x s =
      (IsLocalization.mk' S (1 : R) s) ^ p ^ e *
        algebraMap R S (x * (s : R) ^ (p ^ e - 1)) := by
    rw [← IsLocalization.mk'_pow, ← IsLocalization.mk'_one (M := W) S, ← IsLocalization.mk'_mul,
      one_pow, one_mul, mul_one]
    refine (IsLocalization.mk'_eq_iff_eq (M := W) (S := S)).mpr ?_
    congr 1
    simp only [SubmonoidClass.coe_pow]
    rw [hpow_pe]
    ring
  calc ψ (IsLocalization.mk' S x s)
      = ψ ((IsLocalization.mk' S (1 : R) s) ^ p ^ e *
          algebraMap R S (x * (s : R) ^ (p ^ e - 1))) := congrArg ψ hmul
    _ = IsLocalization.mk' S (1 : R) s *
          ψ (algebraMap R S (x * (s : R) ^ (p ^ e - 1))) := ψ.map_pow_mul _ _
    _ = IsLocalization.mk' S (1 : R) s *
          algebraMap R S (φ (x * (s : R) ^ (p ^ e - 1))) := by rw [hψ]
    _ = IsLocalization.mk' S (φ (x * (s : R) ^ (p ^ e - 1))) s := by
          rw [← IsLocalization.mk'_one (M := W) S, ← IsLocalization.mk'_mul, one_mul, mul_one]
    _ = φ.localize hp W S (IsLocalization.mk' S x s) := (localize_mk' φ hp W S x s).symm

/-- Ideal images of a Cartier operator commute with arbitrary localization. -/
theorem map_imageIdeal_localize (φ : CartierOperator R p e) (hp : p ≠ 0) (W : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization W S] (I : Ideal R) :
    (φ.imageIdeal I).map (algebraMap R S) =
      (φ.localize hp W S).imageIdeal (I.map (algebraMap R S)) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨algebraMap R S x, Ideal.mem_map_of_mem _ hx, localize_algebraMap φ hp W S x⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨x, s⟩, hzs⟩ := (IsLocalization.mem_map_algebraMap_iff W S).mp hz
    dsimp only at hzs
    have hz_eq : z = IsLocalization.mk' S x.1 s :=
      (IsLocalization.eq_mk'_iff_mul_eq (M := W) (S := S)).mpr hzs
    rw [hz_eq, localize_mk', IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
    refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ?_)
    exact ⟨x.1 * (s : R) ^ (p ^ e - 1), I.mul_mem_right _ x.2, rfl⟩

end Localization

/-- **Projective lifting of Cartier operators across surjections**: if `π : S →+* R` is surjective
and `S` is Noetherian of prime characteristic `p` with flat and finite Frobenius, then every
`φ : CartierOperator R p e` lifts to some `ψ : CartierOperator S p e` with `π ∘ ψ = φ ∘ π`. -/
theorem liftOfSurjective {S R : Type*} [CommRing S] [IsNoetherianRing S] (p : ℕ) [Fact p.Prime]
    [CharP S p] (hflat : (frobenius S p).Flat) (hfin : (frobenius S p).Finite) [CommRing R]
    (π : S →+* R) (hπ : Function.Surjective π) {e : ℕ} (φ : CartierOperator R p e) :
    ∃ ψ : CartierOperator S p e, ∀ s : S, π (ψ s) = φ (π s) := by
  have _ : ExpChar S p := .prime Fact.out
  obtain ⟨_, _⟩ := frobModule_finite_and_projective (R := S) p hflat hfin e
  let _ : Algebra S R := π.toAlgebra
  let f : FrobModule S p e →ₗ[S] R :=
    { toFun := fun x ↦ φ (π x.val)
      map_add' := fun x y ↦ by
        change φ (π (x.val + y.val)) = φ (π x.val) + φ (π y.val)
        rw [_root_.map_add, φ.map_add]
      map_smul' := fun r x ↦ by
        change φ (π (r ^ p ^ e * x.val)) = π r * φ (π x.val)
        rw [map_mul, map_pow, φ.map_pow_mul] }
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (Algebra.linearMap S R) f hπ
  refine ⟨{
    toFun := fun s ↦ g ⟨s⟩
    map_zero' := by
      change g (0 : FrobModule S p e) = 0
      exact _root_.map_zero g
    map_add' := fun x y ↦ by
      change g (⟨x⟩ + ⟨y⟩) = g ⟨x⟩ + g ⟨y⟩
      exact _root_.map_add g ⟨x⟩ ⟨y⟩
    map_pow_mul' := fun r x ↦ by
      change g (r • ⟨x⟩) = r * g ⟨x⟩
      rw [g.map_smul, smul_eq_mul] }, fun s ↦ ?_⟩
  exact LinearMap.congr_fun hg ⟨s⟩

end CartierOperator

namespace CartierFrame

/-- Localization of a `CartierFrame R p e` (`p ≠ 0`) to any localization `S` of `R` at `W`. -/
noncomputable def localize {R : Type*} [CommRing R] {p e : ℕ} (hp : p ≠ 0) (W : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization W S] (F : CartierFrame R p e) :
    CartierFrame S p e where
  n := F.n
  basis := fun i ↦ algebraMap R S (F.basis i)
  ops := fun i ↦ (F.ops i).localize hp W S
  sum_pow_mul := fun z ↦ by
    have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (Nat.pos_of_ne_zero hp)
    have hpow_pe : ∀ a : R, a ^ p ^ e = a ^ (p ^ e - 1) * a := fun a ↦ by
      conv_lhs => rw [← Nat.sub_add_cancel hpe_pos, pow_succ]
    obtain ⟨⟨x, s⟩, hz⟩ := IsLocalization.mk'_surjective W z
    dsimp only at hz
    rw [← hz]
    have hterm : ∀ i : Fin F.n,
        ((F.ops i).localize hp W S (IsLocalization.mk' S x s)) ^ p ^ e *
            algebraMap R S (F.basis i) =
          IsLocalization.mk' S
            ((F.ops i (x * (s : R) ^ (p ^ e - 1))) ^ p ^ e * F.basis i) (s ^ p ^ e) :=
      fun i ↦ by
        rw [CartierOperator.localize_mk', ← IsLocalization.mk'_pow,
          ← IsLocalization.mk'_one (M := W) S (F.basis i), ← IsLocalization.mk'_mul, mul_one]
    refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
    have hsum_mk : ∀ (t : Finset (Fin F.n)) (g : Fin F.n → R),
        (∑ i ∈ t, IsLocalization.mk' S (g i) (s ^ p ^ e)) =
          IsLocalization.mk' S (∑ i ∈ t, g i) (s ^ p ^ e) := fun t g ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, IsLocalization.mk'_zero]
      | insert i t hit ih =>
        rw [Finset.sum_insert hit, Finset.sum_insert hit, ih, ← IsLocalization.mk'_add]
        refine (IsLocalization.mk'_eq_iff_eq (M := W) (S := S)).mpr ?_
        congr 1
        simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow]
        ring
    rw [hsum_mk, F.sum_pow_mul]
    refine (IsLocalization.mk'_eq_iff_eq (M := W) (S := S)).mpr ?_
    congr 1
    simp only [SubmonoidClass.coe_pow]
    rw [hpow_pe (s : R)]
    ring

end CartierFrame

end Ring

namespace Ideal

/-- **Arbitrary localization compatibility of Frobenius roots**: over a Noetherian ring `R` of
prime characteristic `p` with flat and finite Frobenius, extending an ideal `I` to any
localization `S` at `W : Submonoid R` commutes with `Ideal.frobeniusRoot`. -/
theorem map_frobeniusRoot_localization {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (e : ℕ) (W : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization W S]
    (I : Ideal R) :
    (I.frobeniusRoot p e).map (algebraMap R S) =
      (I.map (algebraMap R S)).frobeniusRoot p e := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨F⟩ := Ring.exists_cartierFrame p hflat hfin e
  let FS := F.localize hp W S
  rw [F.frobeniusRoot_eq_iSup, FS.frobeniusRoot_eq_iSup, Ideal.map_iSup]
  refine iSup_congr fun i ↦ ?_
  exact (F.ops i).map_imageIdeal_localize hp W S I

/-- **Arbitrary localization compatibility of generalized test ideals**: extending an ideal `I` to
any localization `S` at `W : Submonoid R` commutes with `Ideal.testIdeal`. -/
theorem map_testIdeal_localization {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (W : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization W S]
    (I : Ideal R) (c : ℝ) :
    (I.testIdeal p c).map (algebraMap R S) =
      (I.map (algebraMap R S)).testIdeal p c := by
  rw [_root_.Ideal.testIdeal_def, _root_.Ideal.testIdeal_def, Ideal.map_iSup]
  refine iSup_congr fun e ↦ ?_
  rw [map_frobeniusRoot_localization p hflat hfin (e : ℕ) W S, Ideal.map_pow]

/-- **$F$-jumping numbers under arbitrary localization**: every $F$-jumping number of the localized
ideal `I.map (algebraMap R S)` is an $F$-jumping number of `I`. -/
theorem fJumpingNumbers_localization_subset {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (W : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization W S]
    (I : Ideal R) :
    (I.map (algebraMap R S)).fJumpingNumbers p ⊆ I.fJumpingNumbers p := by
  intro c hc
  refine ⟨hc.1, fun c' hc'_nonneg hc'_lt hEq ↦ hc.2 c' hc'_nonneg hc'_lt ?_⟩
  rw [← map_testIdeal_localization p hflat hfin W S I c',
    ← map_testIdeal_localization p hflat hfin W S I c, hEq]

end Ideal

/-! ### 4. Cartier subalgebras, compatible ideals, and Noetherian stabilization -/

namespace Ring

/-- A graded *Cartier subalgebra* on a commutative ring `R` at base `p`: a family of left
`R`-submodules `ops e ≤ CartierOperator R p e` containing `id` in degree `0` and closed under
graded composition and right premultiplication. -/
structure CartierSubalgebra (R : Type*) [CommRing R] (p : ℕ) where
  /-- Graded piece of level-`e` Cartier operators. -/
  ops : ∀ e : ℕ, Submodule R (CartierOperator R p e)
  /-- The identity operator lies in degree `0`. -/
  id_mem : CartierOperator.id ∈ ops 0
  /-- Closure under graded composition. -/
  comp_mem : ∀ {e₁ e₂ : ℕ} {φ : CartierOperator R p e₁} {ψ : CartierOperator R p e₂},
    φ ∈ ops e₁ → ψ ∈ ops e₂ → φ.comp ψ ∈ ops (e₁ + e₂)
  /-- Closure under right premultiplication by elements of `R`. -/
  mulRight_mem : ∀ {e : ℕ} {φ : CartierOperator R p e} (a : R), φ ∈ ops e → φ.mulRight a ∈ ops e

namespace CartierSubalgebra

section Basic

variable {R : Type*} [CommRing R] {p : ℕ}

/-- The degree-`e` image ideal `𝒞_e(I) = ⨆ φ ∈ 𝒞_e, φ(I)` of an ideal `I` under a Cartier
subalgebra `𝒞`. -/
def imageIdeal (𝒞 : CartierSubalgebra R p) (e : ℕ) (I : Ideal R) : Ideal R :=
  ⨆ φ : 𝒞.ops e, φ.1.imageIdeal I

/-- Definitional unfolding of `CartierSubalgebra.imageIdeal`. -/
theorem imageIdeal_def (𝒞 : CartierSubalgebra R p) (e : ℕ) (I : Ideal R) :
    𝒞.imageIdeal e I = ⨆ φ : 𝒞.ops e, φ.1.imageIdeal I := by rfl

/-- `CartierSubalgebra.imageIdeal` is monotone in the ideal argument. -/
theorem imageIdeal_mono (𝒞 : CartierSubalgebra R p) (e : ℕ) {I J : Ideal R} (h : I ≤ J) :
    𝒞.imageIdeal e I ≤ 𝒞.imageIdeal e J :=
  iSup_mono fun φ ↦ φ.1.imageIdeal_mono h

/-- `CartierSubalgebra.imageIdeal` commutes with arbitrary suprema of ideals. -/
theorem imageIdeal_iSup {ι : Sort*} (𝒞 : CartierSubalgebra R p) (e : ℕ) (I : ι → Ideal R) :
    𝒞.imageIdeal e (⨆ i, I i) = ⨆ i, 𝒞.imageIdeal e (I i) := by
  simp only [imageIdeal_def, CartierOperator.imageIdeal_iSup]
  exact iSup_comm

/-- Every degree-`e` Cartier subalgebra image lies inside the `e`-th Frobenius root. -/
theorem imageIdeal_le_frobeniusRoot (𝒞 : CartierSubalgebra R p) (e : ℕ) (I : Ideal R) :
    𝒞.imageIdeal e I ≤ I.frobeniusRoot p e :=
  iSup_le fun φ ↦ φ.1.imageIdeal_le_frobeniusRoot I

/-- Because `id ∈ 𝒞.ops 0`, every ideal satisfies `I ≤ 𝒞.imageIdeal 0 I`. -/
theorem le_imageIdeal_zero (𝒞 : CartierSubalgebra R p) (I : Ideal R) :
    I ≤ 𝒞.imageIdeal 0 I := by
  rw [imageIdeal_def]
  simpa only [CartierOperator.imageIdeal_id] using
    le_iSup (fun φ : 𝒞.ops 0 ↦ φ.1.imageIdeal I) ⟨CartierOperator.id, 𝒞.id_mem⟩

/-- Submultiplicativity of Cartier subalgebra images:
`𝒞.imageIdeal e₁ (𝒞.imageIdeal e₂ I) ≤ 𝒞.imageIdeal (e₁ + e₂) I`. -/
theorem imageIdeal_comp_le (𝒞 : CartierSubalgebra R p) (e₁ e₂ : ℕ) (I : Ideal R) :
    𝒞.imageIdeal e₁ (𝒞.imageIdeal e₂ I) ≤ 𝒞.imageIdeal (e₁ + e₂) I := by
  rw [imageIdeal_def, imageIdeal_def]
  refine iSup_le fun φ ↦ ?_
  rw [φ.1.imageIdeal_iSup]
  refine iSup_le fun ψ ↦ ?_
  rw [← CartierOperator.imageIdeal_comp]
  exact le_iSup (fun η : 𝒞.ops (e₁ + e₂) ↦ η.1.imageIdeal I)
    ⟨φ.1.comp ψ.1, 𝒞.comp_mem φ.2 ψ.2⟩

/-- An ideal `J` is *`𝒞`-compatible* if `𝒞.imageIdeal e J ≤ J` for all `e : ℕ`. -/
def IsCompatible (𝒞 : CartierSubalgebra R p) (J : Ideal R) : Prop :=
  ∀ e : ℕ, 𝒞.imageIdeal e J ≤ J

/-- Definitional unfolding of `CartierSubalgebra.IsCompatible`. -/
theorem isCompatible_def (𝒞 : CartierSubalgebra R p) (J : Ideal R) :
    𝒞.IsCompatible J = ∀ e : ℕ, 𝒞.imageIdeal e J ≤ J := by rfl

/-- Characterization of `CartierSubalgebra.IsCompatible`. -/
theorem isCompatible_iff (𝒞 : CartierSubalgebra R p) (J : Ideal R) :
    𝒞.IsCompatible J ↔ ∀ e : ℕ, 𝒞.imageIdeal e J ≤ J := by rfl

/-- Operatorwise characterization of `CartierSubalgebra.IsCompatible`. -/
theorem isCompatible_iff_forall_op (𝒞 : CartierSubalgebra R p) (J : Ideal R) :
    𝒞.IsCompatible J ↔ ∀ (e : ℕ) (φ : CartierOperator R p e), φ ∈ 𝒞.ops e → φ.imageIdeal J ≤ J := by
  simp only [isCompatible_iff, imageIdeal_def, iSup_le_iff, Subtype.forall]

end Basic

/-- The full Cartier algebra consisting of all Cartier operators in every degree. -/
def full (R : Type*) [CommRing R] (p : ℕ) : CartierSubalgebra R p where
  ops _ := ⊤
  id_mem := trivial
  comp_mem _ _ := trivial
  mulRight_mem _ _ := trivial

section Stabilization

variable {R : Type*} [CommRing R] {p : ℕ}

/-- Over a Noetherian ring of prime characteristic `p` with flat and finite Frobenius, the full
Cartier algebra computes Frobenius roots in every degree. -/
theorem full_imageIdeal_eq_frobeniusRoot [IsNoetherianRing R] [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (e : ℕ) (I : Ideal R) :
    (full R p).imageIdeal e I = I.frobeniusRoot p e := by
  rw [Ideal.frobeniusRoot_eq_iSup_imageIdeal p hflat hfin e I, imageIdeal_def]
  refine le_antisymm (iSup_le fun φ ↦ le_iSup (fun ψ : CartierOperator R p e ↦ ψ.imageIdeal I) φ.1)
    (iSup_le fun φ ↦ le_iSup (fun ψ : (full R p).ops e ↦ ψ.1.imageIdeal I) ⟨φ, trivial⟩)

/-- The supremum `⨆ e, 𝒞.imageIdeal e J` is the smallest `𝒞`-compatible ideal containing `J`. -/
theorem isCompatible_iSup_imageIdeal (𝒞 : CartierSubalgebra R p) (J : Ideal R) :
    𝒞.IsCompatible (⨆ e : ℕ, 𝒞.imageIdeal e J) := by
  intro e₁
  rw [𝒞.imageIdeal_iSup]
  refine iSup_le fun e₂ ↦ (𝒞.imageIdeal_comp_le e₁ e₂ J).trans ?_
  exact le_iSup (fun k ↦ 𝒞.imageIdeal k J) (e₁ + e₂)

/-- **Noetherian stabilization of ascending Cartier-image chains**: for any sequence `f : ℕ →
Ideal R` such that `e ↦ 𝒞.imageIdeal e (f e)` is monotone increasing over a Noetherian ring `R`,
the chain stabilizes to its supremum at a finite index `e₀`. -/
theorem exists_stabilize_ascending [IsNoetherianRing R] (𝒞 : CartierSubalgebra R p)
    (f : ℕ → Ideal R) (hmono : Monotone fun e ↦ 𝒞.imageIdeal e (f e)) :
    ∃ e₀ : ℕ, ∀ e ≥ e₀, 𝒞.imageIdeal e (f e) = ⨆ k : ℕ, 𝒞.imageIdeal k (f k) := by
  let seq : ℕ →o Ideal R := ⟨fun e ↦ 𝒞.imageIdeal e (f e), hmono⟩
  obtain ⟨e₀, he₀⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance seq
  refine ⟨e₀, fun e he ↦ le_antisymm (le_iSup (fun k ↦ 𝒞.imageIdeal k (f k)) e)
    (iSup_le fun k ↦ ?_)⟩
  rcases le_total k e with hke | hek
  · exact hmono hke
  · have h1 : seq e₀ = 𝒞.imageIdeal k (f k) := he₀ k (he.trans hek)
    have h2 : seq e₀ = 𝒞.imageIdeal e (f e) := he₀ e he
    exact (h1.symm.trans h2).le

/-- **Noetherian stabilization of cumulative Cartier images**: over a Noetherian ring `R`, the
ascending chain `e ↦ ⨆ k ≤ e, 𝒞.imageIdeal k J` stabilizes at a finite index `e₀` to
`⨆ k, 𝒞.imageIdeal k J`. -/
theorem exists_stabilize_iSup [IsNoetherianRing R] (𝒞 : CartierSubalgebra R p) (J : Ideal R) :
    ∃ e₀ : ℕ, ∀ e ≥ e₀, (⨆ k ≤ e, 𝒞.imageIdeal k J) = ⨆ k : ℕ, 𝒞.imageIdeal k J := by
  let seq : ℕ →o Ideal R :=
    ⟨fun e ↦ ⨆ k ≤ e, 𝒞.imageIdeal k J, fun a b hab ↦
      iSup_le fun k ↦ iSup_le fun hka ↦ le_iSup_of_le k (le_iSup_of_le (hka.trans hab) le_rfl)⟩
  obtain ⟨e₀, he₀⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance seq
  refine ⟨e₀, fun e he ↦ le_antisymm (iSup_le fun k ↦ iSup_le fun _ ↦
      le_iSup (fun m ↦ 𝒞.imageIdeal m J) k) (iSup_le fun k ↦ ?_)⟩
  have hle_max : 𝒞.imageIdeal k J ≤ seq (max e k) :=
    le_iSup_of_le k (le_iSup_of_le (le_max_right e k) le_rfl)
  have hstab : seq (max e k) = seq e :=
    (he₀ (max e k) (he.trans (le_max_left e k))).symm.trans (he₀ e he)
  exact hle_max.trans hstab.le

end Stabilization

end CartierSubalgebra

end Ring

/-! ### 5. Iterated polynomial Frobenius traces, trace duality, and concrete witnesses -/

namespace MvPolynomial

section IteratedFrobeniusTrace

variable (σ k : Type*) [CommSemiring k] (p : ℕ) [ExpChar k p] [PerfectRing k p] [Finite σ]

/-- The level-`1` Cartier operator on `MvPolynomial σ k` given by `MvPolynomial.frobeniusTrace`. -/
noncomputable def frobeniusTraceCartier : Ring.CartierOperator (MvPolynomial σ k) p 1 where
  toAddMonoidHom := MvPolynomial.frobeniusTrace σ k p
  map_pow_mul' g f := by
    change MvPolynomial.frobeniusTrace σ k p (g ^ p ^ 1 * f) =
      g * MvPolynomial.frobeniusTrace σ k p f
    rw [pow_one]
    simpa only [one_mul] using
      MvPolynomial.frobeniusTrace_mul_pow_mul (σ := σ) (R := k) (p := p) 1 g f

/-- Evaluation of `MvPolynomial.frobeniusTraceCartier`. -/
@[simp, grind =]
theorem frobeniusTraceCartier_apply (f : MvPolynomial σ k) :
    frobeniusTraceCartier σ k p f = MvPolynomial.frobeniusTrace σ k p f := by rfl

/-- The `e`-fold iterated polynomial Frobenius trace `MvPolynomial.iteratedFrobeniusTrace σ k p e`,
constructed as a level-`e` Cartier operator on `MvPolynomial σ k`. -/
noncomputable def iteratedFrobeniusTrace :
    (e : ℕ) → Ring.CartierOperator (MvPolynomial σ k) p e
  | 0 => Ring.CartierOperator.id
  | e + 1 => (iteratedFrobeniusTrace e).comp (frobeniusTraceCartier σ k p)

/-- At `e = 0`, `iteratedFrobeniusTrace` is the identity Cartier operator. -/
@[simp, grind =]
theorem iteratedFrobeniusTrace_zero :
    iteratedFrobeniusTrace σ k p 0 = Ring.CartierOperator.id := by rfl

/-- Recursive composition formula for `iteratedFrobeniusTrace` at `e + 1`. -/
@[simp, grind =]
theorem iteratedFrobeniusTrace_succ (e : ℕ) :
    iteratedFrobeniusTrace σ k p (e + 1) =
      (iteratedFrobeniusTrace σ k p e).comp (frobeniusTraceCartier σ k p) := by rfl

private lemma frobeniusEquiv_symm_iterate_one :
    ∀ e : ℕ, ((frobeniusEquiv k p).symm^[e]) (1 : k) = 1
  | 0 => rfl
  | e + 1 => by rw [Function.iterate_succ_apply', frobeniusEquiv_symm_iterate_one e, map_one]

private lemma frobeniusEquiv_symm_iterate_zero :
    ∀ e : ℕ, ((frobeniusEquiv k p).symm^[e]) (0 : k) = 0
  | 0 => rfl
  | e + 1 => by rw [Function.iterate_succ_apply', frobeniusEquiv_symm_iterate_zero e, map_zero]

/-- **Coefficient formula for `MvPolynomial.iteratedFrobeniusTrace`**: for every `e : ℕ`,
`f : MvPolynomial σ k`, and `d : σ →₀ ℕ`, `(iteratedFrobeniusTrace σ k p e f).coeff d` equals
`((frobeniusEquiv k p).symm^[e]) (f.coeff (p ^ e • d + equivFunOnFinite.symm fun _ ↦ p ^ e - 1))`.
-/
theorem coeff_iteratedFrobeniusTrace [NeZero p] :
    ∀ (e : ℕ) (f : MvPolynomial σ k) (d : σ →₀ ℕ),
      (iteratedFrobeniusTrace σ k p e f).coeff d =
        ((frobeniusEquiv k p).symm^[e])
          (f.coeff (p ^ e • d + Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1))
  | 0, f, d => by
    have hzero : (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ (0 : ℕ)) = 0 := by
      ext i; simp
    simp [hzero]
  | e + 1, f, d => by
    rw [iteratedFrobeniusTrace_succ, Ring.CartierOperator.comp_apply,
      frobeniusTraceCartier_apply, coeff_iteratedFrobeniusTrace e,
      MvPolynomial.coeff_frobeniusTrace,
      ← Function.iterate_succ_apply (frobeniusEquiv k p).symm e]
    congr 2
    ext i
    have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp_pos
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_equivFunOnFinite_symm]
    rw [pow_succ']
    zify [hp_pos, hpe_pos, Nat.one_le_pow (e + 1) p hp_pos,
      show 1 ≤ p * p ^ e from Nat.mul_pos hp_pos hpe_pos]
    ring

private lemma coeff_iteratedFrobeniusTrace_mul_monomial [NeZero p] (e : ℕ) (f : MvPolynomial σ k)
    (γ : σ →₀ Fin (p ^ e)) (d : σ →₀ ℕ) :
    (iteratedFrobeniusTrace σ k p e
        (MvPolynomial.monomial
          ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
            γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 * f)).coeff d =
      ((frobeniusEquiv k p).symm^[e])
        (f.coeff (p ^ e • d + γ.mapRange Fin.val (Fin.val_zero (p ^ e)))) := by
  rw [coeff_iteratedFrobeniusTrace]
  have hsub : p ^ e • d + (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ p ^ e - 1) =
      ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
        γ.mapRange Fin.val (Fin.val_zero (p ^ e))) +
        (p ^ e • d + γ.mapRange Fin.val (Fin.val_zero (p ^ e))) := by
    ext i
    have hlt : (γ i).val < p ^ e := (γ i).isLt
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Finsupp.coe_equivFunOnFinite_symm, Finsupp.mapRange_apply]
    omega
  rw [hsub, MvPolynomial.coeff_monomial_mul, one_mul]

private lemma iteratedFrobeniusTrace_monomial_tsub_mul_monomial [NeZero p] [DecidableEq σ]
    (e : ℕ) (γ η : σ →₀ Fin (p ^ e)) :
    iteratedFrobeniusTrace σ k p e
      (MvPolynomial.monomial
        ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
          γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 *
        MvPolynomial.monomial (η.mapRange Fin.val (Fin.val_zero (p ^ e))) 1) =
      if η = γ then 1 else 0 := by
  ext d
  rw [coeff_iteratedFrobeniusTrace_mul_monomial]
  have hq_pos : 0 < p ^ e := Nat.pos_of_ne_zero (pow_ne_zero e (NeZero.ne p))
  by_cases hη : η = γ
  · rcases hη with rfl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, MvPolynomial.coeff_one]
    by_cases hd : d = 0
    · rcases hd with rfl
      simp
    · have hne : η.mapRange Fin.val (Fin.val_zero (p ^ e)) ≠
          p ^ e • d + η.mapRange Fin.val (Fin.val_zero (p ^ e)) := by
        intro heq
        apply hd
        ext i
        have hi := congrArg (fun u : σ →₀ ℕ ↦ u i) heq
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hi
        have hdi : p ^ e * d i = 0 := by omega
        exact (mul_eq_zero.mp hdi).resolve_left (Nat.ne_of_gt hq_pos)
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        frobeniusEquiv_symm_iterate_zero, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hη]
    have hne : η.mapRange Fin.val (Fin.val_zero (p ^ e)) ≠
        p ^ e • d + γ.mapRange Fin.val (Fin.val_zero (p ^ e)) := by
      intro heq
      apply hη
      ext i
      have hi := congrArg (fun u : σ →₀ ℕ ↦ u i) heq
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.mapRange_apply] at hi
      have hγ : (γ i).val < p ^ e := (γ i).isLt
      have hηi : (η i).val < p ^ e := (η i).isLt
      have hd0 : d i = 0 := by
        by_contra hd_ne
        have : p ^ e ≤ p ^ e * d i := Nat.le_mul_of_pos_right (p ^ e) (Nat.pos_of_ne_zero hd_ne)
        omega
      rw [hd0, mul_zero, zero_add] at hi
      exact hi
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      frobeniusEquiv_symm_iterate_zero]
    simp

private lemma frobeniusEquiv_iterate_pow (e : ℕ) (a : k) :
    ((frobeniusEquiv k p)^[e]) a = a ^ p ^ e := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, frobeniusEquiv_apply, frobenius_def, pow_succ, pow_mul]

private lemma frobeniusEquiv_symm_iterate_pow (e : ℕ) (a : k) :
    (((frobeniusEquiv k p).symm^[e]) a) ^ p ^ e = a := by
  rw [← frobeniusEquiv_iterate_pow]
  exact Function.LeftInverse.iterate (frobeniusEquiv k p).apply_symm_apply e a

end IteratedFrobeniusTrace

section FintypeExpansion

variable (σ k : Type*) [CommSemiring k] (p : ℕ) [ExpChar k p] [PerfectRing k p]
  [Fintype σ] [DecidableEq σ]

private lemma sum_pow_iteratedFrobeniusTrace_mul [NeZero p] (e : ℕ) (f : MvPolynomial σ k) :
    ∑ γ : σ →₀ Fin (p ^ e),
        (iteratedFrobeniusTrace σ k p e
          (MvPolynomial.monomial
            ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
              γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 * f)) ^ p ^ e *
        MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 = f := by
  have hq_pos : 0 < p ^ e := Nat.pos_of_ne_zero (pow_ne_zero e (NeZero.ne p))
  have _ : ExpChar (MvPolynomial σ k) p := MvPolynomial.instExpChar σ k p
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    let d : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ m i / p ^ e
    let γ₀ : σ →₀ Fin (p ^ e) :=
      Finsupp.equivFunOnFinite.symm fun i ↦ ⟨m i % p ^ e, Nat.mod_lt _ hq_pos⟩
    let c : k := ((frobeniusEquiv k p).symm^[e]) a
    have hm : m = p ^ e • d + γ₀.mapRange Fin.val (Fin.val_zero (p ^ e)) := by
      ext i
      simp only [d, γ₀, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.coe_equivFunOnFinite_symm, Finsupp.mapRange_apply]
      exact (Nat.div_add_mod (m i) (p ^ e)).symm
    have hmon : MvPolynomial.monomial m a =
        (MvPolynomial.monomial d c) ^ p ^ e *
          MvPolynomial.monomial (γ₀.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 := by
      rw [MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, mul_one,
        frobeniusEquiv_symm_iterate_pow, ← hm]
    rw [hmon]
    have hterm (γ : σ →₀ Fin (p ^ e)) :
        iteratedFrobeniusTrace σ k p e
          (MvPolynomial.monomial
            ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
              γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 *
            ((MvPolynomial.monomial d c) ^ p ^ e *
              MvPolynomial.monomial (γ₀.mapRange Fin.val (Fin.val_zero (p ^ e))) 1)) =
          if γ₀ = γ then MvPolynomial.monomial d c else 0 := by
      have hassoc :
          MvPolynomial.monomial
            ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
              γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 *
            ((MvPolynomial.monomial d c) ^ p ^ e *
              MvPolynomial.monomial (γ₀.mapRange Fin.val (Fin.val_zero (p ^ e))) 1) =
          (MvPolynomial.monomial d c) ^ p ^ e *
            (MvPolynomial.monomial
              ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
                γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 *
              MvPolynomial.monomial (γ₀.mapRange Fin.val (Fin.val_zero (p ^ e))) 1) := by ring
      rw [hassoc, (iteratedFrobeniusTrace σ k p e).map_pow_mul,
        iteratedFrobeniusTrace_monomial_tsub_mul_monomial]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_eq_single γ₀]
    · simp
    · intro γ _ hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, zero_pow (Nat.ne_of_gt hq_pos), zero_mul]
    · intro h; exact absurd (Finset.mem_univ γ₀) h
  | add f g ihf ihg =>
    have hstep (γ : σ →₀ Fin (p ^ e)) :
        (iteratedFrobeniusTrace σ k p e
          (MvPolynomial.monomial
            ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
              γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 * (f + g))) ^ p ^ e *
          MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 =
        (iteratedFrobeniusTrace σ k p e
          (MvPolynomial.monomial
            ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
              γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 * f)) ^ p ^ e *
          MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 +
        (iteratedFrobeniusTrace σ k p e
          (MvPolynomial.monomial
            ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
              γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 * g)) ^ p ^ e *
          MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 := by
      rw [mul_add, map_add, add_pow_expChar_pow, add_mul]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ihf, ihg]

end FintypeExpansion

section TraceDuality

variable (σ k : Type*) [CommSemiring k] (p : ℕ) [ExpChar k p] [PerfectRing k p] [Finite σ]

/-- Explicit level-`e` `CartierFrame` on `MvPolynomial σ k` over a `p`-perfect commutative
semiring `k` of nonzero exponential characteristic `p` and finite variable type `σ`. -/
noncomputable def iteratedCartierFrame [NeZero p] (e : ℕ) :
    Ring.CartierFrame (MvPolynomial σ k) p e := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let eqv := Fintype.equivFin (σ →₀ Fin (p ^ e))
  refine
    { n := Fintype.card (σ →₀ Fin (p ^ e))
      basis := fun i ↦
        MvPolynomial.monomial ((eqv.symm i).mapRange Fin.val (Fin.val_zero (p ^ e))) 1
      ops := fun i ↦
        (iteratedFrobeniusTrace σ k p e).mulRight
          (MvPolynomial.monomial
            ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
              (eqv.symm i).mapRange Fin.val (Fin.val_zero (p ^ e))) 1)
      sum_pow_mul := fun f ↦ by
        exact (Equiv.sum_comp eqv.symm fun γ : σ →₀ Fin (p ^ e) ↦
          (iteratedFrobeniusTrace σ k p e
            (MvPolynomial.monomial
              ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
                γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1 * f)) ^ p ^ e *
            MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1).trans
          (sum_pow_iteratedFrobeniusTrace_mul σ k p e f) }

/-- **Rank-1 trace duality for iterated polynomial Cartier operators**: over a `p`-perfect
commutative semiring `k` of nonzero exponential characteristic `p` and finite variable type `σ`,
every level-`e` Cartier operator `φ : Ring.CartierOperator (MvPolynomial σ k) p e` is uniquely of
the form `(iteratedFrobeniusTrace σ k p e).mulRight h` for a polynomial `h : MvPolynomial σ k`. -/
theorem existsUnique_eq_iteratedFrobeniusTrace_mul [NeZero p] (e : ℕ)
    (φ : Ring.CartierOperator (MvPolynomial σ k) p e) :
    ∃! h : MvPolynomial σ k, φ = (iteratedFrobeniusTrace σ k p e).mulRight h := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let b (γ : σ →₀ Fin (p ^ e)) : MvPolynomial σ k :=
    MvPolynomial.monomial (γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1
  let d (γ : σ →₀ Fin (p ^ e)) : MvPolynomial σ k :=
    MvPolynomial.monomial
      ((Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1) -
        γ.mapRange Fin.val (Fin.val_zero (p ^ e))) 1
  let h : MvPolynomial σ k := ∑ γ : σ →₀ Fin (p ^ e), (φ (b γ)) ^ p ^ e * d γ
  have hφ : φ = (iteratedFrobeniusTrace σ k p e).mulRight h := by
    refine Ring.CartierOperator.ext fun f ↦ ?_
    have hbasis (η : σ →₀ Fin (p ^ e)) :
        φ (b η) = iteratedFrobeniusTrace σ k p e (h * b η) := by
      dsimp only [h]
      rw [Finset.sum_mul, map_sum]
      have hterm (γ : σ →₀ Fin (p ^ e)) :
          iteratedFrobeniusTrace σ k p e ((φ (b γ)) ^ p ^ e * d γ * b η) =
            if η = γ then φ (b γ) else 0 := by
        rw [mul_assoc, (iteratedFrobeniusTrace σ k p e).map_pow_mul]
        dsimp only [d, b]
        rw [iteratedFrobeniusTrace_monomial_tsub_mul_monomial]
        split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single η]
      · simp
      · intro γ _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
      · intro hmem; exact absurd (Finset.mem_univ η) hmem
    conv_lhs => rw [← sum_pow_iteratedFrobeniusTrace_mul σ k p e f]
    conv_rhs =>
      rw [Ring.CartierOperator.mulRight_apply, ← sum_pow_iteratedFrobeniusTrace_mul σ k p e f]
    rw [Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [φ.map_pow_mul, mul_left_comm, (iteratedFrobeniusTrace σ k p e).map_pow_mul, hbasis η]
  refine ⟨h, hφ, fun h' hh' ↦ ?_⟩
  have heq : ∀ γ : σ →₀ Fin (p ^ e),
      iteratedFrobeniusTrace σ k p e (d γ * h') = iteratedFrobeniusTrace σ k p e (d γ * h) := by
    intro γ
    have h1 : iteratedFrobeniusTrace σ k p e (h' * d γ) =
        iteratedFrobeniusTrace σ k p e (h * d γ) := by
      simpa only [Ring.CartierOperator.mulRight_apply] using
        DFunLike.congr_fun (hh'.symm.trans hφ) (d γ)
    simpa only [mul_comm (d γ)] using h1
  rw [← sum_pow_iteratedFrobeniusTrace_mul σ k p e h',
    ← sum_pow_iteratedFrobeniusTrace_mul σ k p e h]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  dsimp only [d] at heq
  rw [heq γ]

end TraceDuality

section Witnesses

/-- Non-degeneracy witness: the `e`-th iterated Frobenius trace on `MvPolynomial (Fin 2) (ZMod p)`
is nonzero for every prime `p` and every `e : ℕ`. -/
theorem iteratedFrobeniusTrace_zmod_ne_zero (p : ℕ) [Fact p.Prime] (e : ℕ) :
    iteratedFrobeniusTrace (Fin 2) (ZMod p) p e ≠ 0 := by
  have _ : ExpChar (ZMod p) p := .prime Fact.out
  intro h0
  let δ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ p ^ e - 1
  have hval : (iteratedFrobeniusTrace (Fin 2) (ZMod p) p e (MvPolynomial.monomial δ 1)).coeff 0 =
      0 := by
    rw [h0, Ring.CartierOperator.zero_apply]
    simp
  rw [coeff_iteratedFrobeniusTrace] at hval
  simp only [smul_zero, zero_add, δ, MvPolynomial.coeff_monomial, ↓reduceIte,
    frobeniusEquiv_symm_iterate_one (k := ZMod p) (p := p) e] at hval
  exact one_ne_zero hval

/-- Non-degeneracy witness: `MvPolynomial (Fin 2) (ZMod p)` admits an explicit level-`e`
`Ring.CartierFrame` for every prime `p` and every `e : ℕ`. -/
theorem exists_cartierFrame_fin_two_zmod (p : ℕ) [Fact p.Prime] (e : ℕ) :
    Nonempty (Ring.CartierFrame (MvPolynomial (Fin 2) (ZMod p)) p e) := by
  have _ : ExpChar (ZMod p) p := .prime Fact.out
  exact ⟨iteratedCartierFrame (Fin 2) (ZMod p) p e⟩

end Witnesses

end MvPolynomial

end PaperLib

end
