module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Level-`(2, 2)` Heisenberg Group, Invariant Quartics, Segre–Kummer Cubic, and Quadric Nets

Reusable (under standard Lean axioms) theory for `H_{2, 2}`-invariant quartics in `ℙ³`, the
Hudson–Segre cubic
threefold parametrizing nodal Kummer quartics, tangent-plane residual intersections, and nets of
diagonal quadrics in `ℙ^{n-1}`:

1. **Level-`(2, 2)` Heisenberg group `HeisenbergGroup22`** (order `64`), center (order `4`),
   projective quotient `(ℤ/2ℤ)² × (ℤ/2ℤ)²` (order `16`), involutive generators `σ₁, σ₂, τ₁, τ₂`,
   and degree-`4` `MulAction`.
2. **`5`-dimensional space `heisenbergInvariantQuartics K`**: canonical basis
   `heisenbergQuarticBasis`, `finrank = 5` when `(2 : K) ≠ 0`, and `kummerParamQuartic`.
3. **Hudson–Segre cubic threefold & residual intersection**: `segreKummerCubic`,
   `segreKummerCubicDeriv`, exact cubic Taylor identity, `IsGenericKummerPoint`,
   `singularKummerCoords`, existence & projective uniqueness of the singular Kummer quartic at `p`,
   vanishing on the Segre cubic, tangent-hyperplane gradient identity, multiplicity-`2`
   factorization, unique nonzero residual intersection, and tangent-plane preservation.
4. **Joint characteristic polynomial of a diagonal quadric net**: `jointCharPoly`, degree-`n`
   homogeneity, diagonal splitting, diagonal sign-flip group preserving diagonal quadrics,
   order-`32` projective quotient, and order-`16` even-parity symplectic subgroup.
5. **Concrete `[Nontrivial]` witnesses over `ℚ`**.

## Main declarations

- `HeisenbergGroup22`, `HeisenbergGroup22.card`, `HeisenbergGroup22.quotientCenterEquiv`,
  `heisenbergAction`, `heisenbergQuarticBasis`, `heisenbergInvariantQuartics`,
  `mem_heisenbergInvariantQuartics_iff_forall_smul`, `finrank_heisenbergInvariantQuartics`.
- `segreKummerCubic`, `segreKummerCubicDeriv`, `IsGenericKummerPoint`, `singularKummerCoords`,
  `pderiv_kummerParamQuartic_singularKummerCoords`, `segreKummerCubic_singularKummerCoords`,
  `existsUnique_nonzero_segreKummerCubic_add_smul_eq_zero`.
- `jointCharPoly`, `isHomogeneous_jointCharPoly`, `jointCharPoly_diagonal`, `diagSignFlipAct`,
  `card_diagSignFlipProjective`, `card_diagSignFlipSymplecticQuotient`.
-/

@[expose] public section

namespace AlgebraicGeometry

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

/-! ### 1. The Finite Level-`(2, 2)` Heisenberg Group `H_{2, 2}` -/

section HeisenbergGroup

/-- The finite level-`(2, 2)` Heisenberg group `H_{2, 2}` of order `64`, realized as a central
extension of `(ℤ/2ℤ)² × (ℤ/2ℤ)²` by `ℤ/4ℤ` with cocycle
`2 (a₁(0) b₂(0) + a₁(1) b₂(1)) mod 4`. -/
@[ext]
structure HeisenbergGroup22 where
  /-- Central coordinate in `ℤ/4ℤ`. -/
  c : ZMod 4
  /-- Translation coordinate in `(ℤ/2ℤ)²`. -/
  a : Fin 2 → ZMod 2
  /-- Character coordinate in `(ℤ/2ℤ)²`. -/
  b : Fin 2 → ZMod 2
  deriving DecidableEq

namespace HeisenbergGroup22

/-- The central cocycle `2 * (a₁(0) b₂(0) + a₁(1) b₂(1))` in `ZMod 4`. -/
def cocycle (a₁ b₂ : Fin 2 → ZMod 2) : ZMod 4 :=
  2 * (((a₁ 0).val * (b₂ 0).val + (a₁ 1).val * (b₂ 1).val : ℕ) : ZMod 4)

theorem cocycle_def (a₁ b₂ : Fin 2 → ZMod 2) : cocycle a₁ b₂ =
    2 * (((a₁ 0).val * (b₂ 0).val + (a₁ 1).val * (b₂ 1).val : ℕ) : ZMod 4) := rfl

private theorem two_mul_val_add_left (x₁ x₂ y : ZMod 2) :
    (2 : ZMod 4) * (((x₁ + x₂).val * y.val : ℕ) : ZMod 4) =
      2 * ((x₁.val * y.val : ℕ) : ZMod 4) + 2 * ((x₂.val * y.val : ℕ) : ZMod 4) := by
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y <;> decide

private theorem two_mul_val_add_right (x y₁ y₂ : ZMod 2) :
    (2 : ZMod 4) * ((x.val * (y₁ + y₂).val : ℕ) : ZMod 4) =
      2 * ((x.val * y₁.val : ℕ) : ZMod 4) + 2 * ((x.val * y₂.val : ℕ) : ZMod 4) := by
  fin_cases x <;> fin_cases y₁ <;> fin_cases y₂ <;> decide

private theorem zmod2_eq_zero_of_two_mul {x : ZMod 2}
    (h : (2 : ZMod 4) * (x.val : ZMod 4) = 0) : x = 0 := by
  rcases zmod2_cases x with rfl | rfl
  · rfl
  · exact absurd h (by decide)

@[simp, grind =] theorem cocycle_zero_left (b : Fin 2 → ZMod 2) : cocycle 0 b = 0 := by
  simp [cocycle_def]
@[simp, grind =] theorem cocycle_zero_right (a : Fin 2 → ZMod 2) : cocycle a 0 = 0 := by
  simp [cocycle_def]

theorem cocycle_add_left (a₁ a₂ b : Fin 2 → ZMod 2) :
    cocycle (a₁ + a₂) b = cocycle a₁ b + cocycle a₂ b := by
  simp only [cocycle_def, Pi.add_apply, Nat.cast_add, mul_add]
  rw [two_mul_val_add_left, two_mul_val_add_left]; ring

theorem cocycle_add_right (a b₁ b₂ : Fin 2 → ZMod 2) :
    cocycle a (b₁ + b₂) = cocycle a b₁ + cocycle a b₂ := by
  simp only [cocycle_def, Pi.add_apply, Nat.cast_add, mul_add]
  rw [two_mul_val_add_right, two_mul_val_add_right]; ring

theorem cocycle_add_self (a b : Fin 2 → ZMod 2) : cocycle a b + cocycle a b = 0 := by
  rw [← cocycle_add_left, show a + a = 0 from funext fun i ↦ CharTwo.add_self_eq_zero (a i),
    cocycle_zero_left]

/-- Equivalence `HeisenbergGroup22 ≃ ZMod 4 × (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)`. -/
def equivProd : HeisenbergGroup22 ≃ ZMod 4 × (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) :=
  ⟨fun g ↦ (g.c, g.a, g.b), fun x ↦ ⟨x.1, x.2.1, x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivProd_apply (g : HeisenbergGroup22) :
    equivProd g = (g.c, g.a, g.b) := rfl

instance instFintype : Fintype HeisenbergGroup22 := Fintype.ofEquiv _ equivProd.symm

/-- `HeisenbergGroup22` has cardinality `64`. -/
@[simp, grind =] theorem card : Fintype.card HeisenbergGroup22 = 64 := by
  rw [Fintype.card_congr equivProd]; simp [Fintype.card_prod, Fintype.card_pi, ZMod.card]

instance instGroup : Group HeisenbergGroup22 where
  mul g₁ g₂ := ⟨g₁.c + g₂.c + cocycle g₁.a g₂.b, g₁.a + g₂.a, g₁.b + g₂.b⟩
  one := ⟨0, 0, 0⟩
  inv g := ⟨-g.c + cocycle g.a g.b, g.a, g.b⟩
  mul_assoc g₁ g₂ g₃ := by
    refine HeisenbergGroup22.ext ?_ (add_assoc g₁.a g₂.a g₃.a) (add_assoc g₁.b g₂.b g₃.b)
    change g₁.c + g₂.c + cocycle g₁.a g₂.b + g₃.c + cocycle (g₁.a + g₂.a) g₃.b =
      g₁.c + (g₂.c + g₃.c + cocycle g₂.a g₃.b) + cocycle g₁.a (g₂.b + g₃.b)
    rw [cocycle_add_left, cocycle_add_right]; ring
  one_mul g := HeisenbergGroup22.ext (by change 0 + g.c + cocycle 0 g.b = g.c; simp)
    (zero_add g.a) (zero_add g.b)
  mul_one g := HeisenbergGroup22.ext (by change g.c + 0 + cocycle g.a 0 = g.c; simp)
    (add_zero g.a) (add_zero g.b)
  inv_mul_cancel g := HeisenbergGroup22.ext
    (by change -g.c + cocycle g.a g.b + g.c + cocycle g.a g.b = 0
        linear_combination cocycle_add_self g.a g.b)
    (funext fun i ↦ CharTwo.add_self_eq_zero (g.a i))
    (funext fun i ↦ CharTwo.add_self_eq_zero (g.b i))

@[simp, grind =] theorem one_c : (1 : HeisenbergGroup22).c = 0 := rfl
@[simp, grind =] theorem one_a : (1 : HeisenbergGroup22).a = 0 := rfl
@[simp, grind =] theorem one_b : (1 : HeisenbergGroup22).b = 0 := rfl
@[simp, grind =] theorem mul_c (g₁ g₂ : HeisenbergGroup22) :
    (g₁ * g₂).c = g₁.c + g₂.c + cocycle g₁.a g₂.b := rfl
@[simp, grind =] theorem mul_a (g₁ g₂ : HeisenbergGroup22) : (g₁ * g₂).a = g₁.a + g₂.a := rfl
@[simp, grind =] theorem mul_b (g₁ g₂ : HeisenbergGroup22) : (g₁ * g₂).b = g₁.b + g₂.b := rfl
@[simp, grind =] theorem inv_c (g : HeisenbergGroup22) : g⁻¹.c = -g.c + cocycle g.a g.b := rfl
@[simp, grind =] theorem inv_a (g : HeisenbergGroup22) : g⁻¹.a = g.a := rfl
@[simp, grind =] theorem inv_b (g : HeisenbergGroup22) : g⁻¹.b = g.b := rfl

/-- Projection `H_{2, 2} →* Multiplicative ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))`. -/
def toProjective :
    HeisenbergGroup22 →* Multiplicative ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) where
  toFun g := Multiplicative.ofAdd (g.a, g.b)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem toProjective_apply (g : HeisenbergGroup22) :
    toProjective g = Multiplicative.ofAdd (g.a, g.b) := rfl

theorem toProjective_surjective : Function.Surjective toProjective := fun x ↦
  ⟨⟨0, (Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2⟩, by simp⟩

/-- Exact characterization of `Subgroup.center HeisenbergGroup22`. -/
@[simp, grind =] theorem mem_center_iff (g : HeisenbergGroup22) :
    g ∈ Subgroup.center HeisenbergGroup22 ↔ g.a = 0 ∧ g.b = 0 := by
  rw [Subgroup.mem_center_iff]; have h1 : (1 : ZMod 2).val = 1 := rfl
  refine ⟨fun hg ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩,
    fun ⟨ha, hb⟩ h ↦ by ext <;> simp [ha, hb, add_comm]⟩
  · have hc := congrArg HeisenbergGroup22.c (hg ⟨0, 0, Pi.single i 1⟩)
    simp only [mul_c, zero_add, add_zero, cocycle_zero_left] at hc
    have hc0 : cocycle g.a (Pi.single i 1) = 0 :=
      add_left_cancel (a := g.c) (by simpa using hc.symm)
    apply zmod2_eq_zero_of_two_mul; match i with | 0 | 1 => simpa [cocycle_def, h1] using hc0
  · have hc := congrArg HeisenbergGroup22.c (hg ⟨0, Pi.single i 1, 0⟩)
    simp only [mul_c, zero_add, add_zero, cocycle_zero_right] at hc
    have hc0 : cocycle (Pi.single i 1) g.b = 0 := add_left_cancel (a := g.c) (by simpa using hc)
    apply zmod2_eq_zero_of_two_mul; match i with | 0 | 1 => simpa [cocycle_def, h1] using hc0

theorem ker_toProjective_eq_center : toProjective.ker = Subgroup.center HeisenbergGroup22 := by
  ext g; simp only [MonoidHom.mem_ker, toProjective_apply, mem_center_iff]
  change Multiplicative.ofAdd (g.a, g.b) = Multiplicative.ofAdd (0, 0) ↔ g.a = 0 ∧ g.b = 0
  rw [Multiplicative.ofAdd.injective.eq_iff, Prod.mk.injEq]

/-- Isomorphism `Subgroup.center HeisenbergGroup22 ≃* Multiplicative (ZMod 4)`. -/
def centerEquivZMod4 : Subgroup.center HeisenbergGroup22 ≃* Multiplicative (ZMod 4) where
  toFun g := Multiplicative.ofAdd g.1.c
  invFun c := ⟨⟨Multiplicative.toAdd c, 0, 0⟩, (mem_center_iff _).2 ⟨rfl, rfl⟩⟩
  left_inv := fun ⟨⟨_, _, _⟩, hg⟩ ↦ by rcases (mem_center_iff _).1 hg with ⟨rfl, rfl⟩; rfl
  right_inv _ := rfl
  map_mul' := fun ⟨⟨_, _, _⟩, hg₁⟩ ⟨⟨_, _, _⟩, hg₂⟩ ↦ by
    rcases (mem_center_iff _).1 hg₁ with ⟨rfl, rfl⟩; rcases (mem_center_iff _).1 hg₂ with ⟨rfl, rfl⟩
    simp only [Subgroup.coe_mul, mul_c, cocycle_zero_left, add_zero]; rfl

/-- `Subgroup.center HeisenbergGroup22` has order `4`. -/
@[grind =] theorem card_center : Fintype.card (Subgroup.center HeisenbergGroup22) = 4 := by
  classical
  rw [Fintype.card_congr centerEquivZMod4.toEquiv]; simp [ZMod.card]

/-- Canonical isomorphism
`H_{2, 2} / Z(H_{2, 2}) ≃* Multiplicative ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))`. -/
noncomputable def quotientCenterEquiv :
    HeisenbergGroup22 ⧸ Subgroup.center HeisenbergGroup22 ≃*
      Multiplicative ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :=
  (QuotientGroup.quotientMulEquivOfEq ker_toProjective_eq_center.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective toProjective toProjective_surjective)

@[simp, grind =] theorem quotientCenterEquiv_mk (g : HeisenbergGroup22) :
    quotientCenterEquiv (QuotientGroup.mk g) = Multiplicative.ofAdd (g.a, g.b) := rfl

/-- `H_{2, 2} / Z(H_{2, 2})` has order `16`. -/
@[simp, grind =] theorem card_quotientCenter :
    Fintype.card (HeisenbergGroup22 ⧸ Subgroup.center HeisenbergGroup22) = 16 := by
  classical
  rw [Fintype.card_congr quotientCenterEquiv.toEquiv]
  simp [Fintype.card_prod, Fintype.card_pi, ZMod.card]

end HeisenbergGroup22

end HeisenbergGroup

/-! ### 2. The Heisenberg Action on `R[X₀, X₁, X₂, X₃]` and Invariant Quartics -/

section HeisenbergActionAndQuartics

variable (R : Type*) [CommRing R]

/-- The permutation `(0 1)(2 3)` on `Fin 4` underlying `heisenbergSigma₁`. -/
def heisenbergPerm₁ : Equiv.Perm (Fin 4) :=
  ⟨![1, 0, 3, 2], ![1, 0, 3, 2], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

/-- The permutation `(0 2)(1 3)` on `Fin 4` underlying `heisenbergSigma₂`. -/
def heisenbergPerm₂ : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

/-- Sign function `![1, -1, 1, -1]` for `heisenbergTau₁`. -/
def heisenbergSign₁ (i : Fin 4) : R := if i = 1 ∨ i = 3 then -1 else 1

/-- Sign function `![1, 1, -1, -1]` for `heisenbergTau₂`. -/
def heisenbergSign₂ (i : Fin 4) : R := if i = 2 ∨ i = 3 then -1 else 1

/-- First translation involution `σ₁ : (X₀, X₁, X₂, X₃) ↦ (X₁, X₀, X₃, X₂)`. -/
noncomputable def heisenbergSigma₁ : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R :=
  MvPolynomial.renameEquiv R heisenbergPerm₁

/-- Second translation involution `σ₂ : (X₀, X₁, X₂, X₃) ↦ (X₂, X₃, X₀, X₁)`. -/
noncomputable def heisenbergSigma₂ : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R :=
  MvPolynomial.renameEquiv R heisenbergPerm₂

/-- Sign-scaling `R`-algebra endomorphism `Xᵢ ↦ sᵢ Xᵢ` on `MvPolynomial (Fin 4) R`. -/
noncomputable def heisenbergScaleEnd (s : Fin 4 → R) :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.C (s i) * MvPolynomial.X i

theorem heisenbergScaleEnd_comp_self {s : Fin 4 → R} (hs : ∀ i, s i * s i = 1) :
    (heisenbergScaleEnd R s).comp (heisenbergScaleEnd R s) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply, heisenbergScaleEnd, MvPolynomial.aeval_X,
    map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [← mul_assoc, ← map_mul, hs i, map_one, one_mul]

/-- First diagonal sign involution `τ₁ : (X₀, X₁, X₂, X₃) ↦ (X₀, -X₁, X₂, -X₃)`. -/
noncomputable def heisenbergTau₁ : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R :=
  AlgEquiv.ofAlgHom (heisenbergScaleEnd R (heisenbergSign₁ R))
    (heisenbergScaleEnd R (heisenbergSign₁ R))
    (heisenbergScaleEnd_comp_self R fun i ↦ by fin_cases i <;> simp [heisenbergSign₁])
    (heisenbergScaleEnd_comp_self R fun i ↦ by fin_cases i <;> simp [heisenbergSign₁])

/-- Second diagonal sign involution `τ₂ : (X₀, X₁, X₂, X₃) ↦ (X₀, X₁, -X₂, -X₃)`. -/
noncomputable def heisenbergTau₂ : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R :=
  AlgEquiv.ofAlgHom (heisenbergScaleEnd R (heisenbergSign₂ R))
    (heisenbergScaleEnd R (heisenbergSign₂ R))
    (heisenbergScaleEnd_comp_self R fun i ↦ by fin_cases i <;> simp [heisenbergSign₂])
    (heisenbergScaleEnd_comp_self R fun i ↦ by fin_cases i <;> simp [heisenbergSign₂])

@[simp, grind =] theorem heisenbergSigma₁_X (i : Fin 4) :
    heisenbergSigma₁ R (MvPolynomial.X i) = MvPolynomial.X (heisenbergPerm₁ i) := by
  simp [heisenbergSigma₁]
@[simp, grind =] theorem heisenbergSigma₂_X (i : Fin 4) :
    heisenbergSigma₂ R (MvPolynomial.X i) = MvPolynomial.X (heisenbergPerm₂ i) := by
  simp [heisenbergSigma₂]
@[simp, grind =] theorem heisenbergTau₁_X (i : Fin 4) :
    heisenbergTau₁ R (MvPolynomial.X i) =
      MvPolynomial.C (heisenbergSign₁ R i) * MvPolynomial.X i := by
  simp [heisenbergTau₁, heisenbergScaleEnd]
@[simp, grind =] theorem heisenbergTau₂_X (i : Fin 4) :
    heisenbergTau₂ R (MvPolynomial.X i) =
      MvPolynomial.C (heisenbergSign₂ R i) * MvPolynomial.X i := by
  simp [heisenbergTau₂, heisenbergScaleEnd]

@[simp, grind =] theorem heisenbergSigma₁_involutive (f : MvPolynomial (Fin 4) R) :
    heisenbergSigma₁ R (heisenbergSigma₁ R f) = f := by
  change ((heisenbergSigma₁ R).toAlgHom.comp (heisenbergSigma₁ R).toAlgHom) f = (AlgHom.id R _) f
  congr 1; apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [heisenbergPerm₁]
@[simp, grind =] theorem heisenbergSigma₂_involutive (f : MvPolynomial (Fin 4) R) :
    heisenbergSigma₂ R (heisenbergSigma₂ R f) = f := by
  change ((heisenbergSigma₂ R).toAlgHom.comp (heisenbergSigma₂ R).toAlgHom) f = (AlgHom.id R _) f
  congr 1; apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [heisenbergPerm₂]
@[simp, grind =] theorem heisenbergTau₁_involutive (f : MvPolynomial (Fin 4) R) :
    heisenbergTau₁ R (heisenbergTau₁ R f) = f := (heisenbergTau₁ R).left_inv f
@[simp, grind =] theorem heisenbergTau₂_involutive (f : MvPolynomial (Fin 4) R) :
    heisenbergTau₂ R (heisenbergTau₂ R f) = f := (heisenbergTau₂ R).left_inv f

private theorem coeff_heisenbergScaleEnd (s : Fin 4 → R) (f : MvPolynomial (Fin 4) R)
    (d : Fin 4 →₀ ℕ) :
    (heisenbergScaleEnd R s f).coeff d = f.coeff d * ∏ i : Fin 4, s i ^ d i := by
  induction f using MvPolynomial.induction_on' with
  | monomial e r =>
    classical
    have hterm (x : Fin 4) : heisenbergScaleEnd R s (MvPolynomial.X x ^ e x) =
        MvPolynomial.C (s x ^ e x) * MvPolynomial.X x ^ e x := by
      simp [heisenbergScaleEnd, mul_pow]
    have hm : heisenbergScaleEnd R s (MvPolynomial.monomial e r) =
        MvPolynomial.monomial e (r * ∏ i : Fin 4, s i ^ e i) := by
      rw [MvPolynomial.monomial_eq, map_mul,
        show heisenbergScaleEnd R s (MvPolynomial.C r) = MvPolynomial.C r by
          simp [heisenbergScaleEnd],
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), map_prod]
      simp_rw [hterm, Finset.prod_mul_distrib]
      rw [← map_prod, ← mul_assoc, ← map_mul, MvPolynomial.monomial_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rw [hm, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add p q hp hq => simp [map_add, hp, hq, add_mul]

private theorem coeff_rename_perm (π : Equiv.Perm (Fin 4)) (f : MvPolynomial (Fin 4) R)
    (d : Fin 4 →₀ ℕ) :
    (MvPolynomial.renameEquiv R π f).coeff d = f.coeff (d.comapDomain π π.injective.injOn) := by
  have hmap : Finsupp.mapDomain π (d.comapDomain π π.injective.injOn) = d := by
    ext i; rw [Finsupp.mapDomain_equiv_apply, Finsupp.comapDomain_apply, π.apply_symm_apply]
  change (MvPolynomial.rename π f).coeff d = _
  conv_lhs => rw [← hmap]
  exact MvPolynomial.coeff_rename_mapDomain π π.injective f _

@[simp, grind =] theorem coeff_heisenbergSigma₁ (f : MvPolynomial (Fin 4) R) (d : Fin 4 →₀ ℕ) :
    (heisenbergSigma₁ R f).coeff d =
      f.coeff (d.comapDomain heisenbergPerm₁ heisenbergPerm₁.injective.injOn) :=
  coeff_rename_perm R heisenbergPerm₁ f d
@[simp, grind =] theorem coeff_heisenbergSigma₂ (f : MvPolynomial (Fin 4) R) (d : Fin 4 →₀ ℕ) :
    (heisenbergSigma₂ R f).coeff d =
      f.coeff (d.comapDomain heisenbergPerm₂ heisenbergPerm₂.injective.injOn) :=
  coeff_rename_perm R heisenbergPerm₂ f d
@[simp, grind =] theorem coeff_heisenbergTau₁ (f : MvPolynomial (Fin 4) R) (d : Fin 4 →₀ ℕ) :
    (heisenbergTau₁ R f).coeff d = f.coeff d * (-1 : R) ^ (d 1 + d 3) := by
  change (heisenbergScaleEnd R (heisenbergSign₁ R) f).coeff d = _
  rw [coeff_heisenbergScaleEnd, Fin.prod_univ_four]; simp [heisenbergSign₁, pow_add]
@[simp, grind =] theorem coeff_heisenbergTau₂ (f : MvPolynomial (Fin 4) R) (d : Fin 4 →₀ ℕ) :
    (heisenbergTau₂ R f).coeff d = f.coeff d * (-1 : R) ^ (d 2 + d 3) := by
  change (heisenbergScaleEnd R (heisenbergSign₂ R) f).coeff d = _
  rw [coeff_heisenbergScaleEnd, Fin.prod_univ_four]; simp [heisenbergSign₂, pow_add]

theorem isHomogeneous_heisenbergSigma₁ {n : ℕ} {f : MvPolynomial (Fin 4) R}
    (hf : f.IsHomogeneous n) : (heisenbergSigma₁ R f).IsHomogeneous n := hf.rename_isHomogeneous
theorem isHomogeneous_heisenbergSigma₂ {n : ℕ} {f : MvPolynomial (Fin 4) R}
    (hf : f.IsHomogeneous n) : (heisenbergSigma₂ R f).IsHomogeneous n := hf.rename_isHomogeneous
theorem isHomogeneous_heisenbergTau₁ {n : ℕ} {f : MvPolynomial (Fin 4) R}
    (hf : f.IsHomogeneous n) : (heisenbergTau₁ R f).IsHomogeneous n := fun d hd ↦ by
  rw [coeff_heisenbergTau₁] at hd; exact hf (left_ne_zero_of_mul hd)
theorem isHomogeneous_heisenbergTau₂ {n : ℕ} {f : MvPolynomial (Fin 4) R}
    (hf : f.IsHomogeneous n) : (heisenbergTau₂ R f).IsHomogeneous n := fun d hd ↦ by
  rw [coeff_heisenbergTau₂] at hd; exact hf (left_ne_zero_of_mul hd)

private theorem sum_fin4_of_weight_one {d : Fin 4 →₀ ℕ} (hd : Finsupp.weight 1 d = 4) :
    d 0 + d 1 + d 2 + d 3 = 4 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four] at hd
  simpa using hd

private theorem neg_one_pow_eq_of_add_four {a b : ℕ} (hab : a + b = 4) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  have hmul : (-1 : R) ^ a * (-1 : R) ^ b = 1 := by rw [← pow_add, hab]; norm_num
  have hsq : (-1 : R) ^ b * (-1 : R) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : R) ^ a = (-1 : R) ^ a * ((-1 : R) ^ b * (-1 : R) ^ b) := by rw [hsq, mul_one]
    _ = ((-1 : R) ^ a * (-1 : R) ^ b) * (-1 : R) ^ b := by ring
    _ = (-1 : R) ^ b := by rw [hmul, one_mul]

/-- Apply an `R`-algebra involution `φ` when `b = 1` in `ZMod 2`, and the identity when `b = 0`. -/
noncomputable def heisenbergBitAct (φ : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R)
    (b : ZMod 2) (f : MvPolynomial (Fin 4) R) : MvPolynomial (Fin 4) R :=
  if b = 0 then f else φ f

@[simp, grind =] theorem heisenbergBitAct_zero
    (φ : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R) (f : MvPolynomial (Fin 4) R) :
    heisenbergBitAct R φ 0 f = f := by simp [heisenbergBitAct]
@[simp, grind =] theorem heisenbergBitAct_one
    (φ : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R) (f : MvPolynomial (Fin 4) R) :
    heisenbergBitAct R φ 1 f = φ f := by simp [heisenbergBitAct]
private theorem heisenbergBitAct_add {φ : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R}
    (hφ : ∀ f, φ (φ f) = f) (b₁ b₂ : ZMod 2) (f : MvPolynomial (Fin 4) R) :
    heisenbergBitAct R φ b₁ (heisenbergBitAct R φ b₂ f) = heisenbergBitAct R φ (b₁ + b₂) f := by
  rcases zmod2_cases b₁ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl
    <;> [simp; simp; simp; (rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp [hφ])]
private theorem heisenbergBitAct_comm {φ ψ : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R}
    {P : MvPolynomial (Fin 4) R → Prop} (hcomm : ∀ {f}, P f → φ (ψ f) = ψ (φ f))
    (b₁ b₂ : ZMod 2) {f : MvPolynomial (Fin 4) R} (hf : P f) :
    heisenbergBitAct R φ b₁ (heisenbergBitAct R ψ b₂ f) =
      heisenbergBitAct R ψ b₂ (heisenbergBitAct R φ b₁ f) := by
  rcases zmod2_cases b₁ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl <;> simp [hcomm hf]
private theorem heisenbergBitAct_homog {φ : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R}
    (hφ : ∀ {f : MvPolynomial (Fin 4) R}, f.IsHomogeneous 4 → (φ f).IsHomogeneous 4)
    (b : ZMod 2) {f : MvPolynomial (Fin 4) R} (hf : f.IsHomogeneous 4) :
    (heisenbergBitAct R φ b f).IsHomogeneous 4 := by
  rcases zmod2_cases b with rfl | rfl <;> [simpa using hf; simpa using hφ hf]

/-- Explicit action `σ₁^{a₀} ∘ σ₂^{a₁} ∘ τ₁^{b₀} ∘ τ₂^{b₁}` on `MvPolynomial (Fin 4) R`. -/
noncomputable def heisenbergActPoly (a b : Fin 2 → ZMod 2) (f : MvPolynomial (Fin 4) R) :
    MvPolynomial (Fin 4) R :=
  heisenbergBitAct R (heisenbergSigma₁ R) (a 0)
    (heisenbergBitAct R (heisenbergSigma₂ R) (a 1)
      (heisenbergBitAct R (heisenbergTau₁ R) (b 0)
        (heisenbergBitAct R (heisenbergTau₂ R) (b 1) f)))

theorem heisenbergActPoly_def (a b : Fin 2 → ZMod 2) (f : MvPolynomial (Fin 4) R) :
    heisenbergActPoly R a b f =
      heisenbergBitAct R (heisenbergSigma₁ R) (a 0)
        (heisenbergBitAct R (heisenbergSigma₂ R) (a 1)
          (heisenbergBitAct R (heisenbergTau₁ R) (b 0)
            (heisenbergBitAct R (heisenbergTau₂ R) (b 1) f))) := rfl

theorem isHomogeneous_heisenbergActPoly (a b : Fin 2 → ZMod 2) {f : MvPolynomial (Fin 4) R}
    (hf : f.IsHomogeneous 4) : (heisenbergActPoly R a b f).IsHomogeneous 4 :=
  heisenbergBitAct_homog R (fun hg ↦ isHomogeneous_heisenbergSigma₁ R hg) _
    (heisenbergBitAct_homog R (fun hg ↦ isHomogeneous_heisenbergSigma₂ R hg) _
      (heisenbergBitAct_homog R (fun hg ↦ isHomogeneous_heisenbergTau₁ R hg) _
        (heisenbergBitAct_homog R (fun hg ↦ isHomogeneous_heisenbergTau₂ R hg) _ hf)))

theorem heisenbergActPoly_comp (a₁ b₁ a₂ b₂ : Fin 2 → ZMod 2) {f : MvPolynomial (Fin 4) R}
    (hf : f.IsHomogeneous 4) :
    heisenbergActPoly R a₁ b₁ (heisenbergActPoly R a₂ b₂ f) =
      heisenbergActPoly R (a₁ + a₂) (b₁ + b₂) f := by
  have hcomm_ext (φ ψ : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R)
      (hX : ∀ i : Fin 4, φ (ψ (MvPolynomial.X i)) = ψ (φ (MvPolynomial.X i)))
      {g : MvPolynomial (Fin 4) R} (_ : True) : φ (ψ g) = ψ (φ g) := by
    change (φ.toAlgHom.comp ψ.toAlgHom) g = (ψ.toAlgHom.comp φ.toAlgHom) g
    congr 1; exact MvPolynomial.algHom_ext hX
  have hS2S1 {g : MvPolynomial (Fin 4) R} (ht : True) :=
    hcomm_ext (heisenbergSigma₂ R) (heisenbergSigma₁ R)
      (fun i ↦ by fin_cases i <;> simp [heisenbergPerm₁, heisenbergPerm₂]) (g := g) ht
  have hT2T1 : ∀ {g : MvPolynomial (Fin 4) R}, True →
      heisenbergTau₂ R (heisenbergTau₁ R g) = heisenbergTau₁ R (heisenbergTau₂ R g) := fun _ ↦ by
    ext d; simp only [coeff_heisenbergTau₁, coeff_heisenbergTau₂]; ring
  have hT2S1 {g : MvPolynomial (Fin 4) R} (ht : True) :=
    hcomm_ext (heisenbergTau₂ R) (heisenbergSigma₁ R)
      (fun i ↦ by fin_cases i <;> simp [heisenbergPerm₁, heisenbergSign₂]) (g := g) ht
  have hT1S2 {g : MvPolynomial (Fin 4) R} (ht : True) :=
    hcomm_ext (heisenbergTau₁ R) (heisenbergSigma₂ R)
      (fun i ↦ by fin_cases i <;> simp [heisenbergPerm₂, heisenbergSign₁]) (g := g) ht
  have hT1S1 : ∀ {g : MvPolynomial (Fin 4) R}, g.IsHomogeneous 4 →
      heisenbergTau₁ R (heisenbergSigma₁ R g) = heisenbergSigma₁ R (heisenbergTau₁ R g) := by
    intro g hg; ext d; simp only [coeff_heisenbergSigma₁, coeff_heisenbergTau₁]
    set e := d.comapDomain heisenbergPerm₁ heisenbergPerm₁.injective.injOn
    by_cases hge : g.coeff e = 0
    · simp [hge]
    · have := sum_fin4_of_weight_one (hg hge)
      have : e 0 = d 1 ∧ e 1 = d 0 ∧ e 2 = d 3 ∧ e 3 = d 2 := by simp [e, heisenbergPerm₁]
      rw [neg_one_pow_eq_of_add_four R (by omega : (d 1 + d 3) + (e 1 + e 3) = 4)]
  have hT2S2 : ∀ {g : MvPolynomial (Fin 4) R}, g.IsHomogeneous 4 →
      heisenbergTau₂ R (heisenbergSigma₂ R g) = heisenbergSigma₂ R (heisenbergTau₂ R g) := by
    intro g hg; ext d; simp only [coeff_heisenbergSigma₂, coeff_heisenbergTau₂]
    set e := d.comapDomain heisenbergPerm₂ heisenbergPerm₂.injective.injOn
    by_cases hge : g.coeff e = 0
    · simp [hge]
    · have := sum_fin4_of_weight_one (hg hge)
      have : e 0 = d 2 ∧ e 1 = d 3 ∧ e 2 = d 0 ∧ e 3 = d 1 := by simp [e, heisenbergPerm₂]
      rw [neg_one_pow_eq_of_add_four R (by omega : (d 2 + d 3) + (e 2 + e 3) = 4)]
  simp only [heisenbergActPoly_def, Pi.add_apply]
  have hfT2 := heisenbergBitAct_homog R (fun hg ↦ isHomogeneous_heisenbergTau₂ R hg) (b₂ 1) hf
  have hfT12 := heisenbergBitAct_homog R (fun hg ↦ isHomogeneous_heisenbergTau₁ R hg) (b₂ 0) hfT2
  rw [heisenbergBitAct_comm R hT2S1 (b₁ 1) (a₂ 0) trivial,
    heisenbergBitAct_comm R hT2S2 (b₁ 1) (a₂ 1) hfT12,
    heisenbergBitAct_comm R hT2T1 (b₁ 1) (b₂ 0) trivial,
    heisenbergBitAct_add R (heisenbergTau₂_involutive R) (b₁ 1) (b₂ 1) f]
  have hfT2' :=
    heisenbergBitAct_homog R (fun hg ↦ isHomogeneous_heisenbergTau₂ R hg) (b₁ 1 + b₂ 1) hf
  have hfT12' := heisenbergBitAct_homog R (fun hg ↦ isHomogeneous_heisenbergTau₁ R hg) (b₂ 0) hfT2'
  have hfS2T12' :=
    heisenbergBitAct_homog R (fun hg ↦ isHomogeneous_heisenbergSigma₂ R hg) (a₂ 1) hfT12'
  rw [heisenbergBitAct_comm R hT1S1 (b₁ 0) (a₂ 0) hfS2T12',
    heisenbergBitAct_comm R hT1S2 (b₁ 0) (a₂ 1) trivial,
    heisenbergBitAct_add R (heisenbergTau₁_involutive R) (b₁ 0) (b₂ 0),
    heisenbergBitAct_comm R hS2S1 (a₁ 1) (a₂ 0) trivial,
    heisenbergBitAct_add R (heisenbergSigma₂_involutive R) (a₁ 1) (a₂ 1),
    heisenbergBitAct_add R (heisenbergSigma₁_involutive R) (a₁ 0) (a₂ 0)]

/-- Action of the projective Heisenberg group on degree-`4` homogeneous polynomials. -/
@[instance_reducible]
noncomputable def heisenbergProjectiveAction :
    MulAction (Multiplicative ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)))
      (MvPolynomial.homogeneousSubmodule (Fin 4) R 4) where
  smul g f := ⟨heisenbergActPoly R (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2 f.1,
    isHomogeneous_heisenbergActPoly R _ _ f.2⟩
  one_smul f := Subtype.ext (by
    change heisenbergActPoly R 0 0 f.1 = f.1; simp [heisenbergActPoly_def])
  mul_smul _ _ f := Subtype.ext (heisenbergActPoly_comp R _ _ _ _ f.2).symm

/-- Action of `HeisenbergGroup22` on degree-`4` homogeneous polynomials (central phase acts
trivially in degree `4`). -/
@[instance_reducible]
noncomputable def heisenbergAction :
    MulAction HeisenbergGroup22 (MvPolynomial.homogeneousSubmodule (Fin 4) R 4) where
  smul g f := ⟨heisenbergActPoly R g.a g.b f.1, isHomogeneous_heisenbergActPoly R _ _ f.2⟩
  one_smul f := Subtype.ext (by
    change heisenbergActPoly R 0 0 f.1 = f.1; simp [heisenbergActPoly_def])
  mul_smul g₁ g₂ f := Subtype.ext (heisenbergActPoly_comp R g₁.a g₁.b g₂.a g₂.b f.2).symm

@[simp, grind =] theorem heisenbergAction_smul_val (g : HeisenbergGroup22)
    (f : MvPolynomial.homogeneousSubmodule (Fin 4) R 4) :
    ((heisenbergAction R).smul g f : MvPolynomial (Fin 4) R) =
      heisenbergActPoly R g.a g.b f.1 := rfl

/-- The five canonical `H_{2, 2}`-invariant basis quartics in `R[X₀, X₁, X₂, X₃]`. -/
noncomputable def heisenbergQuarticBasis : Fin 5 → MvPolynomial (Fin 4) R
  | ⟨0, _⟩ => MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 +
      MvPolynomial.X 3 ^ 4
  | ⟨1, _⟩ => MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2
  | ⟨2, _⟩ => MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 ^ 2
  | ⟨3, _⟩ => MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 ^ 2 +
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2
  | ⟨4, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3

@[simp, grind =] theorem heisenbergQuarticBasis_zero : heisenbergQuarticBasis R 0 =
    MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 + MvPolynomial.X 3 ^ 4 := rfl
@[simp, grind =] theorem heisenbergQuarticBasis_one : heisenbergQuarticBasis R 1 =
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 := rfl
@[simp, grind =] theorem heisenbergQuarticBasis_two : heisenbergQuarticBasis R 2 =
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 ^ 2 := rfl
@[simp, grind =] theorem heisenbergQuarticBasis_three : heisenbergQuarticBasis R 3 =
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 ^ 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 := rfl
@[simp, grind =] theorem heisenbergQuarticBasis_four : heisenbergQuarticBasis R 4 =
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 := rfl

/-- The `R`-submodule of `H_{2, 2}`-invariant homogeneous quartics in `R[X₀, X₁, X₂, X₃]`. -/
noncomputable def heisenbergInvariantQuartics : Submodule R (MvPolynomial (Fin 4) R) where
  carrier := {f | f.IsHomogeneous 4 ∧
    heisenbergSigma₁ R f = f ∧ heisenbergSigma₂ R f = f ∧
    heisenbergTau₁ R f = f ∧ heisenbergTau₂ R f = f}
  add_mem' {f g} hf hg :=
    ⟨hf.1.add hg.1, by simp [map_add, hf.2.1, hg.2.1], by simp [map_add, hf.2.2.1, hg.2.2.1],
      by simp [map_add, hf.2.2.2.1, hg.2.2.2.1], by simp [map_add, hf.2.2.2.2, hg.2.2.2.2]⟩
  zero_mem' := ⟨MvPolynomial.isHomogeneous_zero _ _ 4, by simp, by simp, by simp, by simp⟩
  smul_mem' c {f} hf := by
    refine ⟨?_, by simp [map_smul, hf.2.1], by simp [map_smul, hf.2.2.1],
      by simp [map_smul, hf.2.2.2.1], by simp [map_smul, hf.2.2.2.2]⟩
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simpa using (MvPolynomial.isHomogeneous_C (Fin 4) c).mul hf.1

@[simp, grind =] theorem mem_heisenbergInvariantQuartics {f : MvPolynomial (Fin 4) R} :
    f ∈ heisenbergInvariantQuartics R ↔
      f.IsHomogeneous 4 ∧ heisenbergSigma₁ R f = f ∧ heisenbergSigma₂ R f = f ∧
      heisenbergTau₁ R f = f ∧ heisenbergTau₂ R f = f := Iff.rfl

/-- `heisenbergInvariantQuartics R` is the fixed-point subspace of `heisenbergAction R`
on degree-`4` homogeneous polynomials. -/
theorem mem_heisenbergInvariantQuartics_iff_forall_smul {f : MvPolynomial (Fin 4) R} :
    f ∈ heisenbergInvariantQuartics R ↔
      ∃ hf : f.IsHomogeneous 4,
        ∀ g : HeisenbergGroup22, (heisenbergAction R).smul g ⟨f, hf⟩ = ⟨f, hf⟩ := by
  refine ⟨fun ⟨hf, hs1, hs2, ht1, ht2⟩ ↦ ⟨hf, fun g ↦ Subtype.ext ?_⟩, fun ⟨hf, hall⟩ ↦ ?_⟩
  · have hbit (T : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R) (hT : T f = f)
        (e : ZMod 2) : heisenbergBitAct R T e f = f := by
      rcases zmod2_cases e with rfl | rfl <;> [simp; simp [hT]]
    change heisenbergActPoly R g.a g.b f = f
    simp only [heisenbergActPoly_def, hbit _ ht2, hbit _ ht1, hbit _ hs2, hbit _ hs1]
  · have happ (a b : Fin 2 → ZMod 2) : heisenbergActPoly R a b f = f :=
      congrArg Subtype.val (hall ⟨0, a, b⟩)
    exact ⟨hf, by simpa [heisenbergActPoly_def] using happ ![1, 0] 0,
      by simpa [heisenbergActPoly_def] using happ ![0, 1] 0,
      by simpa [heisenbergActPoly_def] using happ 0 ![1, 0],
      by simpa [heisenbergActPoly_def] using happ 0 ![0, 1]⟩

theorem heisenbergQuarticBasis_mem (i : Fin 5) :
    heisenbergQuarticBasis R i ∈ heisenbergInvariantQuartics R := by
  have hX (j : Fin 4) : (MvPolynomial.X j : MvPolynomial (Fin 4) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R j
  have h4 (j : Fin 4) : ((MvPolynomial.X j : MvPolynomial (Fin 4) R) ^ 4).IsHomogeneous 4 := by
    simpa using (hX j).pow 4
  have h2 (j k : Fin 4) : ((MvPolynomial.X j : MvPolynomial (Fin 4) R) ^ 2 *
      (MvPolynomial.X k) ^ 2).IsHomogeneous 4 := by simpa using ((hX j).pow 2).mul ((hX k).pow 2)
  have hdeg : (heisenbergQuarticBasis R i).IsHomogeneous 4 := by
    match i with
    | 0 => exact (((h4 0).add (h4 1)).add (h4 2)).add (h4 3)
    | 1 => exact (h2 0 1).add (h2 2 3)
    | 2 => exact (h2 0 2).add (h2 1 3)
    | 3 => exact (h2 0 3).add (h2 1 2)
    | 4 => simpa using (((hX 0).mul (hX 1)).mul (hX 2)).mul (hX 3)
  refine ⟨hdeg, ?_, ?_, ?_, ?_⟩
  · match i with | 0 | 1 | 2 | 3 | 4 => simp [heisenbergQuarticBasis, heisenbergPerm₁]; ring
  · match i with | 0 | 1 | 2 | 3 | 4 => simp [heisenbergQuarticBasis, heisenbergPerm₂]; ring
  · match i with
    | 0 => simp [heisenbergQuarticBasis, heisenbergSign₁]; ring
    | 1 | 2 | 3 | 4 => simp [heisenbergQuarticBasis, heisenbergSign₁]
  · match i with
    | 0 => simp [heisenbergQuarticBasis, heisenbergSign₂]; ring
    | 1 | 2 | 3 | 4 => simp [heisenbergQuarticBasis, heisenbergSign₂]

/-- Representative exponent multi-indices for the five `H_{2, 2}`-invariant quartic orbits. -/
noncomputable def heisenbergOrbitRep : Fin 5 → (Fin 4 →₀ ℕ)
  | ⟨0, _⟩ => Finsupp.single 0 4
  | ⟨1, _⟩ => Finsupp.single 0 2 + Finsupp.single 1 2
  | ⟨2, _⟩ => Finsupp.single 0 2 + Finsupp.single 2 2
  | ⟨3, _⟩ => Finsupp.single 0 2 + Finsupp.single 3 2
  | ⟨4, _⟩ => Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1

private noncomputable def exp4 (a b c e : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 e

private theorem exp4_eq_iff (d : Fin 4 →₀ ℕ) (a b c e : ℕ) :
    exp4 a b c e = d ↔ d 0 = a ∧ d 1 = b ∧ d 2 = c ∧ d 3 = e := by
  refine ⟨fun h ↦ by subst h; simp [exp4],
    fun ⟨h0, h1, h2, h3⟩ ↦ by ext i; fin_cases i <;> simp [exp4, h0, h1, h2, h3]⟩

private theorem X_pow_eq_monomial (k : Fin 4) (n : ℕ) :
    (MvPolynomial.X k : MvPolynomial (Fin 4) R) ^ n =
      MvPolynomial.monomial (Finsupp.single k n) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem coeff_heisenbergQuarticBasis_apply (j : Fin 5) (d : Fin 4 →₀ ℕ) :
    (heisenbergQuarticBasis R j).coeff d =
      match j with
      | ⟨0, _⟩ => (if d 0 = 4 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 0 then 1 else 0) +
          (if d 0 = 0 ∧ d 1 = 4 ∧ d 2 = 0 ∧ d 3 = 0 then 1 else 0) +
          (if d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 4 ∧ d 3 = 0 then 1 else 0) +
          (if d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 4 then 1 else 0)
      | ⟨1, _⟩ => (if d 0 = 2 ∧ d 1 = 2 ∧ d 2 = 0 ∧ d 3 = 0 then 1 else 0) +
          (if d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 2 ∧ d 3 = 2 then 1 else 0)
      | ⟨2, _⟩ => (if d 0 = 2 ∧ d 1 = 0 ∧ d 2 = 2 ∧ d 3 = 0 then 1 else 0) +
          (if d 0 = 0 ∧ d 1 = 2 ∧ d 2 = 0 ∧ d 3 = 2 then 1 else 0)
      | ⟨3, _⟩ => (if d 0 = 2 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 2 then 1 else 0) +
          (if d 0 = 0 ∧ d 1 = 2 ∧ d 2 = 2 ∧ d 3 = 0 then 1 else 0)
      | ⟨4, _⟩ => if d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 1 ∧ d 3 = 1 then 1 else 0 := by
  have hcm (a b c e : ℕ) : (MvPolynomial.monomial (exp4 a b c e) (1 : R)).coeff d =
      if d 0 = a ∧ d 1 = b ∧ d 2 = c ∧ d 3 = e then 1 else 0 := by
    rw [MvPolynomial.coeff_monomial]; simp only [exp4_eq_iff]
  have hp4 (k : Fin 4) : (MvPolynomial.X k ^ 4 : MvPolynomial (Fin 4) R) =
      MvPolynomial.monomial (Finsupp.single k 4) 1 := X_pow_eq_monomial R k 4
  have hp2 (k l : Fin 4) : (MvPolynomial.X k ^ 2 * MvPolynomial.X l ^ 2 : MvPolynomial (Fin 4) R) =
      MvPolynomial.monomial (Finsupp.single k 2 + Finsupp.single l 2) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  match j with
  | 0 => rw [heisenbergQuarticBasis_zero, hp4, hp4, hp4, hp4]; simp [
      show Finsupp.single (0 : Fin 4) 4 = exp4 4 0 0 0 by simp [exp4],
      show Finsupp.single (1 : Fin 4) 4 = exp4 0 4 0 0 by simp [exp4],
      show Finsupp.single (2 : Fin 4) 4 = exp4 0 0 4 0 by simp [exp4],
      show Finsupp.single (3 : Fin 4) 4 = exp4 0 0 0 4 by simp [exp4], hcm]
  | 1 => rw [heisenbergQuarticBasis_one, hp2, hp2]; simp [
      show Finsupp.single (0 : Fin 4) 2 + Finsupp.single 1 2 = exp4 2 2 0 0 by simp [exp4],
      show Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 2 = exp4 0 0 2 2 by simp [exp4], hcm]
  | 2 => rw [heisenbergQuarticBasis_two, hp2, hp2]; simp [
      show Finsupp.single (0 : Fin 4) 2 + Finsupp.single 2 2 = exp4 2 0 2 0 by simp [exp4],
      show Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 2 = exp4 0 2 0 2 by simp [exp4], hcm]
  | 3 => rw [heisenbergQuarticBasis_three, hp2, hp2]; simp [
      show Finsupp.single (0 : Fin 4) 2 + Finsupp.single 3 2 = exp4 2 0 0 2 by simp [exp4],
      show Finsupp.single (1 : Fin 4) 2 + Finsupp.single 2 2 = exp4 0 2 2 0 by simp [exp4], hcm]
  | 4 =>
    rw [heisenbergQuarticBasis_four, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, mul_one, mul_one]
    exact hcm 1 1 1 1

private theorem coeff_heisenbergQuarticBasis_orbitRep (i j : Fin 5) :
    (heisenbergQuarticBasis R j).coeff (heisenbergOrbitRep i) = if i = j then 1 else 0 := by
  rw [coeff_heisenbergQuarticBasis_apply]
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 1 | 2, 2
  | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 =>
    simp [heisenbergOrbitRep]

private theorem quartic_even_cases_fin : ∀ (b c e : Fin 5), b.1 + c.1 + e.1 ≤ 4 →
    (b.1 + e.1) % 2 = 0 → (c.1 + e.1) % 2 = 0 →
    let a := 4 - (b.1 + c.1 + e.1)
    (a = 4 ∧ b.1 = 0 ∧ c.1 = 0 ∧ e.1 = 0) ∨ (a = 0 ∧ b.1 = 4 ∧ c.1 = 0 ∧ e.1 = 0) ∨
    (a = 0 ∧ b.1 = 0 ∧ c.1 = 4 ∧ e.1 = 0) ∨ (a = 0 ∧ b.1 = 0 ∧ c.1 = 0 ∧ e.1 = 4) ∨
    (a = 2 ∧ b.1 = 2 ∧ c.1 = 0 ∧ e.1 = 0) ∨ (a = 0 ∧ b.1 = 0 ∧ c.1 = 2 ∧ e.1 = 2) ∨
    (a = 2 ∧ b.1 = 0 ∧ c.1 = 2 ∧ e.1 = 0) ∨ (a = 0 ∧ b.1 = 2 ∧ c.1 = 0 ∧ e.1 = 2) ∨
    (a = 2 ∧ b.1 = 0 ∧ c.1 = 0 ∧ e.1 = 2) ∨ (a = 0 ∧ b.1 = 2 ∧ c.1 = 2 ∧ e.1 = 0) ∨
    (a = 1 ∧ b.1 = 1 ∧ c.1 = 1 ∧ e.1 = 1) := by decide

private theorem quartic_even_cases {a b c e : ℕ} (hsum : a + b + c + e = 4)
    (h1 : Even (b + e)) (h2 : Even (c + e)) :
    (a = 4 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∨ (a = 0 ∧ b = 4 ∧ c = 0 ∧ e = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 4 ∧ e = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 4) ∨
    (a = 2 ∧ b = 2 ∧ c = 0 ∧ e = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 2 ∧ e = 2) ∨
    (a = 2 ∧ b = 0 ∧ c = 2 ∧ e = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ e = 2) ∨
    (a = 2 ∧ b = 0 ∧ c = 0 ∧ e = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 2 ∧ e = 0) ∨
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ e = 1) := by
  have hle : b + c + e ≤ 4 := by omega
  have ha : a = 4 - (b + c + e) := by omega
  rw [ha]
  exact quartic_even_cases_fin ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨e, by omega⟩ hle
    (Nat.even_iff.mp h1) (Nat.even_iff.mp h2)

/-- Over any field `K` with `(2 : K) ≠ 0`, every `H_{2, 2}`-invariant quartic equals its expansion
in `heisenbergQuarticBasis K`. -/
theorem eq_sum_heisenbergQuarticBasis {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {f : MvPolynomial (Fin 4) K} (hf : f ∈ heisenbergInvariantQuartics K) :
    f = ∑ i : Fin 5, f.coeff (heisenbergOrbitRep i) • heisenbergQuarticBasis K i := by
  rcases hf with ⟨hdeg, hS1, hS2, hT1, hT2⟩
  ext d; rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hfd : Finsupp.weight 1 d = 4
  · have hsum4 := sum_fin4_of_weight_one hfd
    have hodd_zero : ∀ {g : MvPolynomial (Fin 4) K} {m : ℕ}, Odd m →
        g.coeff d * (-1 : K) ^ m = g.coeff d → g.coeff d = 0 := by
      intro g m hm heq; rw [hm.neg_one_pow, mul_neg_one] at heq
      exact (mul_eq_zero.mp (show (2 : K) * g.coeff d = 0 by
        linear_combination -heq)).resolve_left h2
    have hT1d : f.coeff d * (-1 : K) ^ (d 1 + d 3) = f.coeff d := by
      simpa [coeff_heisenbergTau₁] using congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff d) hT1
    have hT2d : f.coeff d * (-1 : K) ^ (d 2 + d 3) = f.coeff d := by
      simpa [coeff_heisenbergTau₂] using congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff d) hT2
    by_cases h1 : Even (d 1 + d 3)
    · by_cases h2e : Even (d 2 + d 3)
      · have hS1_d : f.coeff d = f.coeff (exp4 (d 1) (d 0) (d 3) (d 2)) := by
          have h := congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff d) hS1
          rw [coeff_heisenbergSigma₁, show d.comapDomain heisenbergPerm₁
            heisenbergPerm₁.injective.injOn = exp4 (d 1) (d 0) (d 3) (d 2) by
              ext i; fin_cases i <;> simp [exp4, heisenbergPerm₁]] at h; exact h.symm
        have hS2_d : f.coeff d = f.coeff (exp4 (d 2) (d 3) (d 0) (d 1)) := by
          have h := congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff d) hS2
          rw [coeff_heisenbergSigma₂, show d.comapDomain heisenbergPerm₂
            heisenbergPerm₂.injective.injOn = exp4 (d 2) (d 3) (d 0) (d 1) by
              ext i; fin_cases i <;> simp [exp4, heisenbergPerm₂]] at h; exact h.symm
        have hS12_d : f.coeff d = f.coeff (exp4 (d 3) (d 2) (d 1) (d 0)) := by
          rw [hS1_d]
          have h := congrArg (fun p : MvPolynomial (Fin 4) K ↦
            p.coeff (exp4 (d 1) (d 0) (d 3) (d 2))) hS2
          rw [coeff_heisenbergSigma₂, show (exp4 (d 1) (d 0) (d 3) (d 2)).comapDomain
            heisenbergPerm₂ heisenbergPerm₂.injective.injOn = exp4 (d 3) (d 2) (d 1) (d 0) by
              ext i; fin_cases i <;> simp [exp4, heisenbergPerm₂]] at h; exact h.symm
        have hr0 : heisenbergOrbitRep 0 = exp4 4 0 0 0 := by simp [heisenbergOrbitRep, exp4]
        have hr1 : heisenbergOrbitRep 1 = exp4 2 2 0 0 := by simp [heisenbergOrbitRep, exp4]
        have hr2 : heisenbergOrbitRep 2 = exp4 2 0 2 0 := by simp [heisenbergOrbitRep, exp4]
        have hr3 : heisenbergOrbitRep 3 = exp4 2 0 0 2 := by simp [heisenbergOrbitRep, exp4]
        have hr4 : heisenbergOrbitRep 4 = exp4 1 1 1 1 := by simp [heisenbergOrbitRep, exp4]
        rcases quartic_even_cases hsum4 h1 h2e with
          ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ |
          ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ |
          ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩
        all_goals
          rw [Fin.sum_univ_five]
          simp only [coeff_heisenbergQuarticBasis_apply, c0, c1, c2, c3, Nat.reduceEqDiff,
            and_false, and_true, and_self, ↓reduceIte, add_zero, zero_add, mul_one, mul_zero,
            hr0, hr1, hr2, hr3, hr4]
          solve
          | exact congrArg f.coeff ((exp4_eq_iff d _ _ _ _).2 ⟨c0, c1, c2, c3⟩).symm
          | rw [hS1_d, c0, c1, c2, c3]
          | rw [hS2_d, c0, c1, c2, c3]
          | rw [hS12_d, c0, c1, c2, c3]
      · have hodd := Nat.not_even_iff_odd.mp h2e
        rw [hodd_zero hodd hT2d]; symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hbi := congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff d)
          (heisenbergQuarticBasis_mem K i).2.2.2.2
        rw [coeff_heisenbergTau₂] at hbi; rw [hodd_zero hodd hbi, mul_zero]
    · have hodd := Nat.not_even_iff_odd.mp h1
      rw [hodd_zero hodd hT1d]; symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hbi := congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff d)
        (heisenbergQuarticBasis_mem K i).2.2.2.1
      rw [coeff_heisenbergTau₁] at hbi; rw [hodd_zero hodd hbi, mul_zero]
  · rw [hdeg.coeff_eq_zero (by rwa [Finsupp.degree_eq_weight_one])]
    symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [(heisenbergQuarticBasis_mem K i).1.coeff_eq_zero (by rwa [Finsupp.degree_eq_weight_one]),
      mul_zero]

/-- Linear equivalence `heisenbergInvariantQuartics K ≃ₗ[K] (Fin 5 → K)` whenever `(2 : K) ≠ 0`. -/
noncomputable def heisenbergInvariantQuarticsEquivFun {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    heisenbergInvariantQuartics K ≃ₗ[K] (Fin 5 → K) where
  toFun f i := f.1.coeff (heisenbergOrbitRep i)
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ by simp
  invFun c := ⟨∑ i : Fin 5, c i • heisenbergQuarticBasis K i,
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (heisenbergQuarticBasis_mem K i)⟩
  left_inv f := Subtype.ext (eq_sum_heisenbergQuarticBasis h2 f.2).symm
  right_inv c := funext fun i ↦ by simp [coeff_heisenbergQuarticBasis_orbitRep]

/-- Canonical `K`-basis of `heisenbergInvariantQuartics K` whenever `(2 : K) ≠ 0`. -/
noncomputable def heisenbergInvariantQuarticsBasis {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Module.Basis (Fin 5) K (heisenbergInvariantQuartics K) :=
  Module.Basis.ofEquivFun (heisenbergInvariantQuarticsEquivFun h2)

@[simp, grind =] theorem heisenbergInvariantQuarticsBasis_apply {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (i : Fin 5) :
    (heisenbergInvariantQuarticsBasis h2 i : MvPolynomial (Fin 4) K) =
      heisenbergQuarticBasis K i := by
  simp [heisenbergInvariantQuarticsBasis, heisenbergInvariantQuarticsEquivFun]

/-- The space of `H_{2, 2}`-invariant quartics has dimension `5` whenever `(2 : K) ≠ 0`. -/
theorem finrank_heisenbergInvariantQuartics {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (heisenbergInvariantQuartics K) = 5 := by
  rw [Module.finrank_eq_card_basis (heisenbergInvariantQuarticsBasis h2), Fintype.card_fin]

end HeisenbergActionAndQuartics

section KummerParamQuartic

variable {R : Type*} [CommRing R]

/-- Parameterized `H_{2, 2}`-invariant Kummer quartic
`A q₀ + 2 B q₁ + 2 C q₂ + 2 D q₃ + 2 E q₄ ∈ R[X₀, X₁, X₂, X₃]`. -/
noncomputable def kummerParamQuartic (A B C D E : R) : MvPolynomial (Fin 4) R :=
  MvPolynomial.C A * heisenbergQuarticBasis R 0 +
    MvPolynomial.C (2 * B) * heisenbergQuarticBasis R 1 +
    MvPolynomial.C (2 * C) * heisenbergQuarticBasis R 2 +
    MvPolynomial.C (2 * D) * heisenbergQuarticBasis R 3 +
    MvPolynomial.C (2 * E) * heisenbergQuarticBasis R 4

theorem kummerParamQuartic_def (A B C D E : R) : kummerParamQuartic A B C D E =
    MvPolynomial.C A * heisenbergQuarticBasis R 0 +
      MvPolynomial.C (2 * B) * heisenbergQuarticBasis R 1 +
      MvPolynomial.C (2 * C) * heisenbergQuarticBasis R 2 +
      MvPolynomial.C (2 * D) * heisenbergQuarticBasis R 3 +
      MvPolynomial.C (2 * E) * heisenbergQuarticBasis R 4 := rfl

theorem kummerParamQuartic_mem (A B C D E : R) :
    kummerParamQuartic A B C D E ∈ heisenbergInvariantQuartics R := by
  rw [kummerParamQuartic_def]
  have hs (c : R) (i : Fin 5) : MvPolynomial.C c * heisenbergQuarticBasis R i ∈
      heisenbergInvariantQuartics R := by
    rw [← MvPolynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ c (heisenbergQuarticBasis_mem R i)
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (hs A 0) (hs (2 * B) 1)) (hs (2 * C) 2)) (hs (2 * D) 3)) (hs (2 * E) 4)

@[simp, grind =] theorem eval_kummerParamQuartic (A B C D E : R) (p : Fin 4 → R) :
    MvPolynomial.eval p (kummerParamQuartic A B C D E) =
      A * (p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4 + p 3 ^ 4) +
        2 * B * (p 0 ^ 2 * p 1 ^ 2 + p 2 ^ 2 * p 3 ^ 2) +
        2 * C * (p 0 ^ 2 * p 2 ^ 2 + p 1 ^ 2 * p 3 ^ 2) +
        2 * D * (p 0 ^ 2 * p 3 ^ 2 + p 1 ^ 2 * p 2 ^ 2) + 2 * E * (p 0 * p 1 * p 2 * p 3) := by
  simp [kummerParamQuartic_def, heisenbergQuarticBasis]

theorem eval_pderiv_kummerParamQuartic_zero (A B C D E : R) (p : Fin 4 → R) :
    MvPolynomial.eval p (MvPolynomial.pderiv 0 (kummerParamQuartic A B C D E)) =
      4 * A * p 0 ^ 3 + 4 * B * p 0 * p 1 ^ 2 + 4 * C * p 0 * p 2 ^ 2 +
        4 * D * p 0 * p 3 ^ 2 + 2 * E * p 1 * p 2 * p 3 := by
  simp [kummerParamQuartic_def, heisenbergQuarticBasis]; ring

theorem eval_pderiv_kummerParamQuartic_one (A B C D E : R) (p : Fin 4 → R) :
    MvPolynomial.eval p (MvPolynomial.pderiv 1 (kummerParamQuartic A B C D E)) =
      4 * A * p 1 ^ 3 + 4 * B * p 0 ^ 2 * p 1 + 4 * C * p 1 * p 3 ^ 2 +
        4 * D * p 1 * p 2 ^ 2 + 2 * E * p 0 * p 2 * p 3 := by
  simp [kummerParamQuartic_def, heisenbergQuarticBasis]; ring

theorem eval_pderiv_kummerParamQuartic_two (A B C D E : R) (p : Fin 4 → R) :
    MvPolynomial.eval p (MvPolynomial.pderiv 2 (kummerParamQuartic A B C D E)) =
      4 * A * p 2 ^ 3 + 4 * B * p 2 * p 3 ^ 2 + 4 * C * p 0 ^ 2 * p 2 +
        4 * D * p 1 ^ 2 * p 2 + 2 * E * p 0 * p 1 * p 3 := by
  simp [kummerParamQuartic_def, heisenbergQuarticBasis]; ring

theorem eval_pderiv_kummerParamQuartic_three (A B C D E : R) (p : Fin 4 → R) :
    MvPolynomial.eval p (MvPolynomial.pderiv 3 (kummerParamQuartic A B C D E)) =
      4 * A * p 3 ^ 3 + 4 * B * p 2 ^ 2 * p 3 + 4 * C * p 1 ^ 2 * p 3 +
        4 * D * p 0 ^ 2 * p 3 + 2 * E * p 0 * p 1 * p 2 := by
  simp [kummerParamQuartic_def, heisenbergQuarticBasis]; ring

theorem kummerParamQuartic_add_smul (c v : Fin 5 → R) (t : R) :
    kummerParamQuartic (c 0 + t * v 0) (c 1 + t * v 1) (c 2 + t * v 2)
      (c 3 + t * v 3) (c 4 + t * v 4) =
      kummerParamQuartic (c 0) (c 1) (c 2) (c 3) (c 4) +
        MvPolynomial.C t * kummerParamQuartic (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp only [kummerParamQuartic_def, mul_add, map_add, map_mul]; ring

end KummerParamQuartic

/-! ### 3. The Hudson–Segre Cubic Threefold and Tangent-Plane Residual Intersection -/

section SegreKummerCubic

section SegreCubicRing

variable {R : Type*} [CommRing R]

/-- The Hudson–Segre cubic form
`S(A, B, C, D, E) = A (4 B² + 4 C² + 4 D² - 4 A² - E²) - 8 B C D`. -/
def segreKummerCubic (A B C D E : R) : R :=
  A * (4 * B ^ 2 + 4 * C ^ 2 + 4 * D ^ 2 - 4 * A ^ 2 - E ^ 2) - 8 * B * C * D

theorem segreKummerCubic_def (A B C D E : R) : segreKummerCubic A B C D E =
    A * (4 * B ^ 2 + 4 * C ^ 2 + 4 * D ^ 2 - 4 * A ^ 2 - E ^ 2) - 8 * B * C * D := rfl

theorem segreKummerCubic_smul (t A B C D E : R) :
    segreKummerCubic (t * A) (t * B) (t * C) (t * D) (t * E) =
      t ^ 3 * segreKummerCubic A B C D E := by simp only [segreKummerCubic_def]; ring

/-- Directional derivative `D_c S(v) = ∇S(c) · v` of `segreKummerCubic` at `c` in direction `v`. -/
def segreKummerCubicDeriv (c v : Fin 5 → R) : R :=
  v 0 * (4 * c 1 ^ 2 + 4 * c 2 ^ 2 + 4 * c 3 ^ 2 - 12 * c 0 ^ 2 - c 4 ^ 2) +
    v 1 * (8 * c 0 * c 1 - 8 * c 2 * c 3) + v 2 * (8 * c 0 * c 2 - 8 * c 1 * c 3) +
    v 3 * (8 * c 0 * c 3 - 8 * c 1 * c 2) + v 4 * (-2 * c 0 * c 4)

theorem segreKummerCubicDeriv_def (c v : Fin 5 → R) : segreKummerCubicDeriv c v =
    v 0 * (4 * c 1 ^ 2 + 4 * c 2 ^ 2 + 4 * c 3 ^ 2 - 12 * c 0 ^ 2 - c 4 ^ 2) +
      v 1 * (8 * c 0 * c 1 - 8 * c 2 * c 3) + v 2 * (8 * c 0 * c 2 - 8 * c 1 * c 3) +
      v 3 * (8 * c 0 * c 3 - 8 * c 1 * c 2) + v 4 * (-2 * c 0 * c 4) := rfl

/-- Exact cubic Taylor expansion of `segreKummerCubic` along any line `c + t • v`. -/
theorem segreKummerCubic_add_smul (c v : Fin 5 → R) (t : R) :
    segreKummerCubic (c 0 + t * v 0) (c 1 + t * v 1) (c 2 + t * v 2)
      (c 3 + t * v 3) (c 4 + t * v 4) =
      segreKummerCubic (c 0) (c 1) (c 2) (c 3) (c 4) + t * segreKummerCubicDeriv c v +
        t ^ 2 * segreKummerCubicDeriv v c +
        t ^ 3 * segreKummerCubic (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp only [segreKummerCubic_def, segreKummerCubicDeriv_def]; ring

theorem segreKummerCubicDeriv_self (c : Fin 5 → R) :
    segreKummerCubicDeriv c c = 3 * segreKummerCubic (c 0) (c 1) (c 2) (c 3) (c 4) := by
  simp only [segreKummerCubic_def, segreKummerCubicDeriv_def]; ring

/-- Genericity condition on `p : Fin 4 → R` ensuring a unique nodal `H_{2, 2}`-invariant Kummer
quartic singular at `p`. -/
def IsGenericKummerPoint (p : Fin 4 → R) : Prop :=
  p 0 * p 1 * p 2 * p 3 ≠ 0 ∧ p 0 ^ 2 * p 1 ^ 2 - p 2 ^ 2 * p 3 ^ 2 ≠ 0 ∧
    p 0 ^ 2 * p 2 ^ 2 - p 1 ^ 2 * p 3 ^ 2 ≠ 0 ∧ p 0 ^ 2 * p 3 ^ 2 - p 1 ^ 2 * p 2 ^ 2 ≠ 0

@[simp, grind =] theorem isGenericKummerPoint_iff (p : Fin 4 → R) : IsGenericKummerPoint p ↔
    p 0 * p 1 * p 2 * p 3 ≠ 0 ∧ p 0 ^ 2 * p 1 ^ 2 - p 2 ^ 2 * p 3 ^ 2 ≠ 0 ∧
      p 0 ^ 2 * p 2 ^ 2 - p 1 ^ 2 * p 3 ^ 2 ≠ 0 ∧
      p 0 ^ 2 * p 3 ^ 2 - p 1 ^ 2 * p 2 ^ 2 ≠ 0 := Iff.rfl

end SegreCubicRing

/-- Explicit coordinates `(1, B, C, D, E) ∈ K⁵` of the unique `H_{2, 2}`-invariant Kummer quartic
singular at a generic point `p : Fin 4 → K`. -/
def singularKummerCoords {K : Type*} [Field K] (p : Fin 4 → K) : Fin 5 → K :=
  let u0 := p 0 ^ 2; let u1 := p 1 ^ 2; let u2 := p 2 ^ 2; let u3 := p 3 ^ 2
  let B := -(u0 ^ 2 + u1 ^ 2 - u2 ^ 2 - u3 ^ 2) / (2 * (u0 * u1 - u2 * u3))
  let C := -(u0 ^ 2 - u1 ^ 2 + u2 ^ 2 - u3 ^ 2) / (2 * (u0 * u2 - u1 * u3))
  let D := -(u0 ^ 2 - u1 ^ 2 - u2 ^ 2 + u3 ^ 2) / (2 * (u0 * u3 - u1 * u2))
  let E := -(2 * u0 ^ 2 + 2 * B * u0 * u1 + 2 * C * u0 * u2 + 2 * D * u0 * u3) /
    (p 0 * p 1 * p 2 * p 3)
  ![1, B, C, D, E]

@[simp, grind =] theorem singularKummerCoords_zero {K : Type*} [Field K] (p : Fin 4 → K) :
    singularKummerCoords p 0 = 1 := rfl
@[simp, grind =] theorem singularKummerCoords_one {K : Type*} [Field K] (p : Fin 4 → K) :
    singularKummerCoords p 1 = -((p 0 ^ 2) ^ 2 + (p 1 ^ 2) ^ 2 - (p 2 ^ 2) ^ 2 - (p 3 ^ 2) ^ 2) /
      (2 * (p 0 ^ 2 * p 1 ^ 2 - p 2 ^ 2 * p 3 ^ 2)) := rfl
@[simp, grind =] theorem singularKummerCoords_two {K : Type*} [Field K] (p : Fin 4 → K) :
    singularKummerCoords p 2 = -((p 0 ^ 2) ^ 2 - (p 1 ^ 2) ^ 2 + (p 2 ^ 2) ^ 2 - (p 3 ^ 2) ^ 2) /
      (2 * (p 0 ^ 2 * p 2 ^ 2 - p 1 ^ 2 * p 3 ^ 2)) := rfl
@[simp, grind =] theorem singularKummerCoords_three {K : Type*} [Field K] (p : Fin 4 → K) :
    singularKummerCoords p 3 = -((p 0 ^ 2) ^ 2 - (p 1 ^ 2) ^ 2 - (p 2 ^ 2) ^ 2 + (p 3 ^ 2) ^ 2) /
      (2 * (p 0 ^ 2 * p 3 ^ 2 - p 1 ^ 2 * p 2 ^ 2)) := rfl
@[simp, grind =] theorem singularKummerCoords_four {K : Type*} [Field K] (p : Fin 4 → K) :
    singularKummerCoords p 4 = -(2 * (p 0 ^ 2) ^ 2 +
      2 * singularKummerCoords p 1 * p 0 ^ 2 * p 1 ^ 2 +
      2 * singularKummerCoords p 2 * p 0 ^ 2 * p 2 ^ 2 +
      2 * singularKummerCoords p 3 * p 0 ^ 2 * p 3 ^ 2) / (p 0 * p 1 * p 2 * p 3) := rfl

section GenericKummerTheory

variable {K : Type*} [Field K]

private theorem four_ne_zero_of_two_ne_zero (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := fun h ↦
  h2 ((mul_eq_zero.mp (show (2 : K) * 2 = 0 by linear_combination h)).elim id id)

private theorem p_coord_ne_zero {p : Fin 4 → K} (hp : IsGenericKummerPoint p) :
    p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 2 ≠ 0 ∧ p 3 ≠ 0 := by
  have hP := hp.1
  exact ⟨fun h ↦ by simp [h] at hP, fun h ↦ by simp [h] at hP,
    fun h ↦ by simp [h] at hP, fun h ↦ by simp [h] at hP⟩

/-- **Existence of the singular `H_{2, 2}`-invariant Kummer quartic at a generic point `p`**. -/
theorem pderiv_kummerParamQuartic_singularKummerCoords (h2 : (2 : K) ≠ 0) {p : Fin 4 → K}
    (hp : IsGenericKummerPoint p) (k : Fin 4) :
    MvPolynomial.eval p (MvPolynomial.pderiv k
      (kummerParamQuartic (singularKummerCoords p 0) (singularKummerCoords p 1)
        (singularKummerCoords p 2) (singularKummerCoords p 3) (singularKummerCoords p 4))) = 0 := by
  rcases hp with ⟨hP, hd1, hd2, hd3⟩
  rcases p_coord_ne_zero ⟨hP, hd1, hd2, hd3⟩ with ⟨hp0, hp1, hp2, hp3⟩
  set B := singularKummerCoords p 1; set C := singularKummerCoords p 2
  set D := singularKummerCoords p 3; set E := singularKummerCoords p 4
  have hB : 2 * B * (p 0 ^ 2 * p 1 ^ 2 - p 2 ^ 2 * p 3 ^ 2) =
      -((p 0 ^ 2) ^ 2 + (p 1 ^ 2) ^ 2 - (p 2 ^ 2) ^ 2 - (p 3 ^ 2) ^ 2) := by
    simp only [B, singularKummerCoords_one]; field_simp [h2, hd1]
  have hC : 2 * C * (p 0 ^ 2 * p 2 ^ 2 - p 1 ^ 2 * p 3 ^ 2) =
      -((p 0 ^ 2) ^ 2 - (p 1 ^ 2) ^ 2 + (p 2 ^ 2) ^ 2 - (p 3 ^ 2) ^ 2) := by
    simp only [C, singularKummerCoords_two]; field_simp [h2, hd2]
  have hD : 2 * D * (p 0 ^ 2 * p 3 ^ 2 - p 1 ^ 2 * p 2 ^ 2) =
      -((p 0 ^ 2) ^ 2 - (p 1 ^ 2) ^ 2 - (p 2 ^ 2) ^ 2 + (p 3 ^ 2) ^ 2) := by
    simp only [D, singularKummerCoords_three]; field_simp [h2, hd3]
  have hE : E * (p 0 * p 1 * p 2 * p 3) =
      -(2 * (p 0 ^ 2) ^ 2 + 2 * B * p 0 ^ 2 * p 1 ^ 2 + 2 * C * p 0 ^ 2 * p 2 ^ 2 +
        2 * D * p 0 ^ 2 * p 3 ^ 2) := by
    simp only [E, B, C, D, singularKummerCoords_four]; exact div_mul_cancel₀ _ hP
  match k with
  | 0 => exact (mul_eq_zero.mp (by
      rw [singularKummerCoords_zero, eval_pderiv_kummerParamQuartic_zero]
      linear_combination 2 * hE)).resolve_left hp0
  | 1 => exact (mul_eq_zero.mp (by
      rw [singularKummerCoords_zero, eval_pderiv_kummerParamQuartic_one]
      linear_combination 2 * hE - 2 * hC - 2 * hD)).resolve_left hp1
  | 2 => exact (mul_eq_zero.mp (by
      rw [singularKummerCoords_zero, eval_pderiv_kummerParamQuartic_two]
      linear_combination 2 * hE - 2 * hB - 2 * hD)).resolve_left hp2
  | 3 => exact (mul_eq_zero.mp (by
      rw [singularKummerCoords_zero, eval_pderiv_kummerParamQuartic_three]
      linear_combination 2 * hE - 2 * hB - 2 * hC)).resolve_left hp3

theorem eval_kummerParamQuartic_singularKummerCoords (h2 : (2 : K) ≠ 0) {p : Fin 4 → K}
    (hp : IsGenericKummerPoint p) :
    MvPolynomial.eval p (kummerParamQuartic (singularKummerCoords p 0) (singularKummerCoords p 1)
      (singularKummerCoords p 2) (singularKummerCoords p 3) (singularKummerCoords p 4)) = 0 := by
  have h0 := pderiv_kummerParamQuartic_singularKummerCoords h2 hp 0
  have h1 := pderiv_kummerParamQuartic_singularKummerCoords h2 hp 1
  have h2' := pderiv_kummerParamQuartic_singularKummerCoords h2 hp 2
  have h3 := pderiv_kummerParamQuartic_singularKummerCoords h2 hp 3
  rw [eval_pderiv_kummerParamQuartic_zero] at h0; rw [eval_pderiv_kummerParamQuartic_one] at h1
  rw [eval_pderiv_kummerParamQuartic_two] at h2'; rw [eval_pderiv_kummerParamQuartic_three] at h3
  exact (mul_eq_zero.mp (by
    rw [eval_kummerParamQuartic]
    linear_combination p 0 * h0 + p 1 * h1 + p 2 * h2' + p 3 * h3)).resolve_left
    (four_ne_zero_of_two_ne_zero h2)

/-- **Projective uniqueness of the singular `H_{2, 2}`-invariant Kummer quartic**. -/
theorem eq_smul_singularKummerCoords_of_pderiv_eq_zero (h2 : (2 : K) ≠ 0) {p : Fin 4 → K}
    (hp : IsGenericKummerPoint p) {v : Fin 5 → K}
    (hv : ∀ k : Fin 4, MvPolynomial.eval p (MvPolynomial.pderiv k
      (kummerParamQuartic (v 0) (v 1) (v 2) (v 3) (v 4))) = 0) :
    v = v 0 • singularKummerCoords p := by
  rcases hp with ⟨hP, hd1, hd2, hd3⟩
  have h0 := hv 0; have h1 := hv 1; have h2' := hv 2; have h3 := hv 3
  rw [eval_pderiv_kummerParamQuartic_zero] at h0; rw [eval_pderiv_kummerParamQuartic_one] at h1
  rw [eval_pderiv_kummerParamQuartic_two] at h2'; rw [eval_pderiv_kummerParamQuartic_three] at h3
  have h4 := four_ne_zero_of_two_ne_zero h2
  have hv1 : v 1 = v 0 * singularKummerCoords p 1 := by
    have hlin := (mul_eq_zero.mp (show 4 * (2 * v 1 * (p 0 ^ 2 * p 1 ^ 2 - p 2 ^ 2 * p 3 ^ 2) +
        v 0 * ((p 0 ^ 2) ^ 2 + (p 1 ^ 2) ^ 2 - (p 2 ^ 2) ^ 2 - (p 3 ^ 2) ^ 2)) = 0 by
      linear_combination p 0 * h0 + p 1 * h1 - p 2 * h2' - p 3 * h3)).resolve_left h4
    rw [singularKummerCoords_one, ← mul_div_assoc, eq_div_iff (mul_ne_zero h2 hd1)]
    linear_combination hlin
  have hv2 : v 2 = v 0 * singularKummerCoords p 2 := by
    have hlin := (mul_eq_zero.mp (show 4 * (2 * v 2 * (p 0 ^ 2 * p 2 ^ 2 - p 1 ^ 2 * p 3 ^ 2) +
        v 0 * ((p 0 ^ 2) ^ 2 - (p 1 ^ 2) ^ 2 + (p 2 ^ 2) ^ 2 - (p 3 ^ 2) ^ 2)) = 0 by
      linear_combination p 0 * h0 - p 1 * h1 + p 2 * h2' - p 3 * h3)).resolve_left h4
    rw [singularKummerCoords_two, ← mul_div_assoc, eq_div_iff (mul_ne_zero h2 hd2)]
    linear_combination hlin
  have hv3 : v 3 = v 0 * singularKummerCoords p 3 := by
    have hlin := (mul_eq_zero.mp (show 4 * (2 * v 3 * (p 0 ^ 2 * p 3 ^ 2 - p 1 ^ 2 * p 2 ^ 2) +
        v 0 * ((p 0 ^ 2) ^ 2 - (p 1 ^ 2) ^ 2 - (p 2 ^ 2) ^ 2 + (p 3 ^ 2) ^ 2)) = 0 by
      linear_combination p 0 * h0 - p 1 * h1 - p 2 * h2' + p 3 * h3)).resolve_left h4
    rw [singularKummerCoords_three, ← mul_div_assoc, eq_div_iff (mul_ne_zero h2 hd3)]
    linear_combination hlin
  have hv4 : v 4 = v 0 * singularKummerCoords p 4 := by
    rw [hv1, hv2, hv3] at h0
    have hlin := (mul_eq_zero.mp (show 2 * (v 4 * (p 0 * p 1 * p 2 * p 3) +
        v 0 * (2 * (p 0 ^ 2) ^ 2 + 2 * singularKummerCoords p 1 * p 0 ^ 2 * p 1 ^ 2 +
          2 * singularKummerCoords p 2 * p 0 ^ 2 * p 2 ^ 2 +
          2 * singularKummerCoords p 3 * p 0 ^ 2 * p 3 ^ 2)) = 0 by
      linear_combination p 0 * h0)).resolve_left h2
    rw [singularKummerCoords_four, ← mul_div_assoc, eq_div_iff hP]; linear_combination hlin
  ext i
  match i with | 0 => simp | 1 => exact hv1 | 2 => exact hv2 | 3 => exact hv3 | 4 => exact hv4

private theorem singularKummerCoords_four_factored (h2 : (2 : K) ≠ 0) {p : Fin 4 → K}
    (hp : IsGenericKummerPoint p) :
    singularKummerCoords p 4 =
      p 0 * p 1 * p 2 * p 3 *
        ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (p 0 ^ 2 + p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2) *
          (p 0 ^ 2 - p 1 ^ 2 + p 2 ^ 2 - p 3 ^ 2) * (p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 + p 3 ^ 2)) /
        ((p 0 ^ 2 * p 1 ^ 2 - p 2 ^ 2 * p 3 ^ 2) * (p 0 ^ 2 * p 2 ^ 2 - p 1 ^ 2 * p 3 ^ 2) *
          (p 0 ^ 2 * p 3 ^ 2 - p 1 ^ 2 * p 2 ^ 2)) := by
  rcases hp with ⟨hP, hd1, hd2, hd3⟩
  rcases p_coord_ne_zero ⟨hP, hd1, hd2, hd3⟩ with ⟨hp0, hp1, hp2, hp3⟩
  simp only [singularKummerCoords_four, singularKummerCoords_one, singularKummerCoords_two,
    singularKummerCoords_three]
  field_simp [h2, hP, hp0, hp1, hp2, hp3, hd1, hd2, hd3]; ring

private theorem singularKummerCoords_grad_core (h2 : (2 : K) ≠ 0) {p : Fin 4 → K}
    (hp : IsGenericKummerPoint p) :
    let lam := -singularKummerCoords p 4 / (p 0 * p 1 * p 2 * p 3)
    4 * (singularKummerCoords p 1 - singularKummerCoords p 2 * singularKummerCoords p 3) =
        lam * (p 0 ^ 2 * p 1 ^ 2 + p 2 ^ 2 * p 3 ^ 2) ∧
      4 * (singularKummerCoords p 2 - singularKummerCoords p 1 * singularKummerCoords p 3) =
        lam * (p 0 ^ 2 * p 2 ^ 2 + p 1 ^ 2 * p 3 ^ 2) ∧
      4 * (singularKummerCoords p 3 - singularKummerCoords p 1 * singularKummerCoords p 2) =
        lam * (p 0 ^ 2 * p 3 ^ 2 + p 1 ^ 2 * p 2 ^ 2) := by
  rcases hp with ⟨hP, hd1, hd2, hd3⟩
  rcases p_coord_ne_zero ⟨hP, hd1, hd2, hd3⟩ with ⟨hp0, hp1, hp2, hp3⟩
  have hE := singularKummerCoords_four_factored h2 ⟨hP, hd1, hd2, hd3⟩
  dsimp only; rw [hE]
  simp only [singularKummerCoords_one, singularKummerCoords_two, singularKummerCoords_three]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h2, hP, hp0, hp1, hp2, hp3, hd1, hd2, hd3]; ring
  · field_simp [h2, hP, hp0, hp1, hp2, hp3, hd1, hd2, hd3]; ring
  · field_simp [h2, hP, hp0, hp1, hp2, hp3, hd1, hd2, hd3]; ring

/-- **The singular Kummer quartic at a generic point `p` lies on the Hudson–Segre cubic**. -/
theorem segreKummerCubic_singularKummerCoords (h2 : (2 : K) ≠ 0) {p : Fin 4 → K}
    (hp : IsGenericKummerPoint p) :
    segreKummerCubic (singularKummerCoords p 0) (singularKummerCoords p 1)
      (singularKummerCoords p 2) (singularKummerCoords p 3) (singularKummerCoords p 4) = 0 := by
  rcases hp with ⟨hP, hd1, hd2, hd3⟩
  have h4 := four_ne_zero_of_two_ne_zero h2
  set u0 := p 0 ^ 2; set u1 := p 1 ^ 2; set u2 := p 2 ^ 2; set u3 := p 3 ^ 2
  set d1 := u0 * u1 - u2 * u3; set d2 := u0 * u2 - u1 * u3; set d3 := u0 * u3 - u1 * u2
  set S := (u0 + u1 + u2 + u3) * (u0 + u1 - u2 - u3) *
    (u0 - u1 + u2 - u3) * (u0 - u1 - u2 + u3)
  set B := singularKummerCoords p 1; set C := singularKummerCoords p 2
  set D := singularKummerCoords p 3; set E := singularKummerCoords p 4
  have hC_lin : 2 * d2 * C = -(u0 ^ 2 - u1 ^ 2 + u2 ^ 2 - u3 ^ 2) := by
    simp only [C, d2, u0, u1, u2, u3, singularKummerCoords_two]
    exact mul_div_cancel₀ _ (mul_ne_zero h2 hd2)
  have hD_lin : 2 * d3 * D = -(u0 ^ 2 - u1 ^ 2 - u2 ^ 2 + u3 ^ 2) := by
    simp only [D, d3, u0, u1, u2, u3, singularKummerCoords_three]
    exact mul_div_cancel₀ _ (mul_ne_zero h2 hd3)
  have hCsq : 4 * d2 ^ 2 * (C ^ 2 - 1) = S := by
    linear_combination (2 * d2 * C - (u0 ^ 2 - u1 ^ 2 + u2 ^ 2 - u3 ^ 2)) * hC_lin
  have hDsq : 4 * d3 ^ 2 * (D ^ 2 - 1) = S := by
    linear_combination (2 * d3 * D - (u0 ^ 2 - u1 ^ 2 - u2 ^ 2 + u3 ^ 2)) * hD_lin
  have hd123 : d1 * d2 * d3 ≠ 0 := mul_ne_zero (mul_ne_zero hd1 hd2) hd3
  have hE_lin : d1 * d2 * d3 * E = p 0 * p 1 * p 2 * p 3 * S := by
    have hE := singularKummerCoords_four_factored h2 ⟨hP, hd1, hd2, hd3⟩
    change E = p 0 * p 1 * p 2 * p 3 * S / (d1 * d2 * d3) at hE
    rw [hE, mul_div_cancel₀ _ hd123]
  have hBCD_lin : 4 * d1 * d2 * d3 * (B - C * D) = -(S * (u0 * u1 + u2 * u3)) := by
    have hgB : 4 * (B - C * D) = (-E / (p 0 * p 1 * p 2 * p 3)) * (u0 * u1 + u2 * u3) :=
      (singularKummerCoords_grad_core h2 ⟨hP, hd1, hd2, hd3⟩).1
    have hE' : -E / (p 0 * p 1 * p 2 * p 3) * (d1 * d2 * d3) = -S := by
      rw [div_mul_eq_mul_div, neg_mul, mul_comm E, hE_lin, neg_div, mul_div_cancel_left₀ _ hP]
    calc 4 * d1 * d2 * d3 * (B - C * D)
        = (d1 * d2 * d3) * (4 * (B - C * D)) := by ring
      _ = (-E / (p 0 * p 1 * p 2 * p 3) * (d1 * d2 * d3)) * (u0 * u1 + u2 * u3) := by
            rw [hgB]; ring
      _ = -(S * (u0 * u1 + u2 * u3)) := by rw [hE']; ring
  have hfactor : segreKummerCubic 1 B C D E =
      4 * ((B - C * D) ^ 2 - (C ^ 2 - 1) * (D ^ 2 - 1)) - E ^ 2 := by
    simp only [segreKummerCubic_def]; ring
  have hden : 4 * d1 ^ 2 * d2 ^ 2 * d3 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hd1)) (pow_ne_zero 2 hd2))
      (pow_ne_zero 2 hd3)
  change segreKummerCubic 1 B C D E = 0
  apply (mul_eq_zero.mp _).resolve_left hden
  rw [hfactor]
  have halg : 4 * d1 ^ 2 * d2 ^ 2 * d3 ^ 2 *
        (4 * ((B - C * D) ^ 2 - (C ^ 2 - 1) * (D ^ 2 - 1)) - E ^ 2) =
      (4 * d1 * d2 * d3 * (B - C * D)) ^ 2 -
        d1 ^ 2 * (4 * d2 ^ 2 * (C ^ 2 - 1)) * (4 * d3 ^ 2 * (D ^ 2 - 1)) -
        4 * (d1 * d2 * d3 * E) ^ 2 := by ring
  rw [halg, hBCD_lin, hCsq, hDsq, hE_lin]
  simp only [d1, u0, u1, u2, u3]; ring

/-- **Tangent-hyperplane gradient identity**: the directional derivative of `segreKummerCubic`
at `singularKummerCoords p` in any direction `v : Fin 5 → K` equals
`(-E_p / (p₀ p₁ p₂ p₃)) * eval p (kummerParamQuartic v)`. -/
theorem segreKummerCubicDeriv_singularKummerCoords (h2 : (2 : K) ≠ 0) {p : Fin 4 → K}
    (hp : IsGenericKummerPoint p) (v : Fin 5 → K) :
    segreKummerCubicDeriv (singularKummerCoords p) v =
      (-singularKummerCoords p 4 / (p 0 * p 1 * p 2 * p 3)) *
        MvPolynomial.eval p (kummerParamQuartic (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have hP := hp.1
  rcases singularKummerCoords_grad_core h2 hp with ⟨hB, hC, hD⟩
  set c := singularKummerCoords p; set lam := -c 4 / (p 0 * p 1 * p 2 * p 3)
  have hc0 : c 0 = 1 := rfl
  have hgB : 8 * c 0 * c 1 - 8 * c 2 * c 3 =
      lam * (2 * (p 0 ^ 2 * p 1 ^ 2 + p 2 ^ 2 * p 3 ^ 2)) := by
    rw [hc0]; linear_combination 2 * hB
  have hgC : 8 * c 0 * c 2 - 8 * c 1 * c 3 =
      lam * (2 * (p 0 ^ 2 * p 2 ^ 2 + p 1 ^ 2 * p 3 ^ 2)) := by
    rw [hc0]; linear_combination 2 * hC
  have hgD : 8 * c 0 * c 3 - 8 * c 1 * c 2 =
      lam * (2 * (p 0 ^ 2 * p 3 ^ 2 + p 1 ^ 2 * p 2 ^ 2)) := by
    rw [hc0]; linear_combination 2 * hD
  have hgE : -2 * c 0 * c 4 = lam * (2 * (p 0 * p 1 * p 2 * p 3)) := by
    rw [hc0]; simp only [lam]; rw [mul_left_comm, div_mul_cancel₀ _ hP]; ring
  have hgA : 4 * c 1 ^ 2 + 4 * c 2 ^ 2 + 4 * c 3 ^ 2 - 12 * c 0 ^ 2 - c 4 ^ 2 =
      lam * (p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4 + p 3 ^ 4) := by
    have heuler := segreKummerCubicDeriv_self c
    rw [segreKummerCubic_singularKummerCoords h2 hp, mul_zero, segreKummerCubicDeriv_def,
      hgB, hgC, hgD, hgE, hc0] at heuler
    have hq0 := eval_kummerParamQuartic_singularKummerCoords h2 hp
    rw [eval_kummerParamQuartic] at hq0
    change 1 * (p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4 + p 3 ^ 4) +
      2 * c 1 * (p 0 ^ 2 * p 1 ^ 2 + p 2 ^ 2 * p 3 ^ 2) +
      2 * c 2 * (p 0 ^ 2 * p 2 ^ 2 + p 1 ^ 2 * p 3 ^ 2) +
      2 * c 3 * (p 0 ^ 2 * p 3 ^ 2 + p 1 ^ 2 * p 2 ^ 2) +
      2 * c 4 * (p 0 * p 1 * p 2 * p 3) = 0 at hq0
    rw [hc0]; linear_combination heuler - lam * hq0
  rw [segreKummerCubicDeriv_def, eval_kummerParamQuartic, hgA, hgB, hgC, hgD, hgE]; ring

/-- **Multiplicity-`2` factorization along any line passing through `p`**. -/
theorem segreKummerCubic_singularKummerCoords_add_smul (h2 : (2 : K) ≠ 0) {p : Fin 4 → K}
    (hp : IsGenericKummerPoint p) {v : Fin 5 → K}
    (hvp : MvPolynomial.eval p (kummerParamQuartic (v 0) (v 1) (v 2) (v 3) (v 4)) = 0) (t : K) :
    segreKummerCubic
      (singularKummerCoords p 0 + t * v 0) (singularKummerCoords p 1 + t * v 1)
      (singularKummerCoords p 2 + t * v 2) (singularKummerCoords p 3 + t * v 3)
      (singularKummerCoords p 4 + t * v 4) =
      t ^ 2 * (segreKummerCubicDeriv v (singularKummerCoords p) +
        t * segreKummerCubic (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  rw [segreKummerCubic_add_smul, segreKummerCubic_singularKummerCoords h2 hp,
    segreKummerCubicDeriv_singularKummerCoords h2 hp, hvp]; ring

/-- **Unique residual intersection theorem**. -/
theorem existsUnique_nonzero_segreKummerCubic_add_smul_eq_zero (h2 : (2 : K) ≠ 0) {p : Fin 4 → K}
    (hp : IsGenericKummerPoint p) {v : Fin 5 → K}
    (hvp : MvPolynomial.eval p (kummerParamQuartic (v 0) (v 1) (v 2) (v 3) (v 4)) = 0)
    (hSv : segreKummerCubic (v 0) (v 1) (v 2) (v 3) (v 4) ≠ 0)
    (hQv : segreKummerCubicDeriv v (singularKummerCoords p) ≠ 0) :
    ∃! t : K, t ≠ 0 ∧
      segreKummerCubic
        (singularKummerCoords p 0 + t * v 0) (singularKummerCoords p 1 + t * v 1)
        (singularKummerCoords p 2 + t * v 2) (singularKummerCoords p 3 + t * v 3)
        (singularKummerCoords p 4 + t * v 4) = 0 := by
  refine ⟨-segreKummerCubicDeriv v (singularKummerCoords p) /
      segreKummerCubic (v 0) (v 1) (v 2) (v 3) (v 4),
    ⟨div_ne_zero (neg_ne_zero.mpr hQv) hSv, ?_⟩, ?_⟩
  · rw [segreKummerCubic_singularKummerCoords_add_smul h2 hp hvp]; field_simp [hSv]; ring
  · rintro t ⟨ht0, hSt⟩
    rw [segreKummerCubic_singularKummerCoords_add_smul h2 hp hvp] at hSt
    have hlin := (mul_eq_zero.mp hSt).resolve_left (pow_ne_zero 2 ht0)
    rw [eq_div_iff hSv]; linear_combination hlin

/-- **Tangent-plane preservation along the residual pencil**: `∇(c_p + t • v)(p) = t • ∇v(p)`. -/
theorem pderiv_kummerParamQuartic_singularKummerCoords_add_smul (h2 : (2 : K) ≠ 0) {p : Fin 4 → K}
    (hp : IsGenericKummerPoint p) (v : Fin 5 → K) (t : K) (k : Fin 4) :
    MvPolynomial.eval p (MvPolynomial.pderiv k
      (kummerParamQuartic
        (singularKummerCoords p 0 + t * v 0) (singularKummerCoords p 1 + t * v 1)
        (singularKummerCoords p 2 + t * v 2) (singularKummerCoords p 3 + t * v 3)
        (singularKummerCoords p 4 + t * v 4))) =
      t * MvPolynomial.eval p (MvPolynomial.pderiv k
        (kummerParamQuartic (v 0) (v 1) (v 2) (v 3) (v 4))) := by
  rw [kummerParamQuartic_add_smul, map_add, MvPolynomial.pderiv_C_mul, map_add, map_mul,
    MvPolynomial.eval_C, pderiv_kummerParamQuartic_singularKummerCoords h2 hp k, zero_add]

end GenericKummerTheory

end SegreKummerCubic

/-! ### 4. Joint Characteristic Polynomial of a Net of Diagonal Quadrics -/

section DiagonalQuadricNet

/-- The joint characteristic polynomial `det (∑ᵢ Xᵢ Qᵢ) ∈ R[X₀, ..., X_{m-1}]` of a family
`Q : Fin m → Matrix (Fin n) (Fin n) R`. -/
noncomputable def jointCharPoly {R : Type*} [CommRing R] {m n : ℕ}
    (Q : Fin m → Matrix (Fin n) (Fin n) R) : MvPolynomial (Fin m) R :=
  (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) R) •
    (Q i).map (MvPolynomial.C : R → MvPolynomial (Fin m) R)).det

theorem jointCharPoly_def {R : Type*} [CommRing R] {m n : ℕ}
    (Q : Fin m → Matrix (Fin n) (Fin n) R) :
    jointCharPoly Q = (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) R) •
      (Q i).map (MvPolynomial.C : R → MvPolynomial (Fin m) R)).det := rfl

theorem isHomogeneous_jointCharPoly {R : Type*} [CommRing R] {m n : ℕ}
    (Q : Fin m → Matrix (Fin n) (Fin n) R) : (jointCharPoly Q).IsHomogeneous n := by
  rw [jointCharPoly_def, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) R) :=
    ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) R) •
      (Q i).map (MvPolynomial.C : R → MvPolynomial (Fin m) R)
  have hentry (j : Fin n) : (M (σ j) j).IsHomogeneous 1 := by
    simp only [M, Matrix.sum_apply]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    simpa using (MvPolynomial.isHomogeneous_X R i).mul
      (MvPolynomial.isHomogeneous_C (Fin m) (Q i (σ j) j))
  have hprod : (∏ j : Fin n, M (σ j) j).IsHomogeneous n := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun j ↦ M (σ j) j)
      (fun _ ↦ 1) (fun j _ ↦ hentry j)
  rw [Units.smul_def, zsmul_eq_mul, show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) R) =
    MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : R) by simp]
  simpa only [zero_add] using
    (MvPolynomial.isHomogeneous_C (Fin m) ((Equiv.Perm.sign σ : ℤ) : R)).mul hprod

/-- **Diagonal splitting** of `jointCharPoly`. -/
theorem jointCharPoly_diagonal {R : Type*} [CommRing R] {m n : ℕ} (d : Fin m → Fin n → R) :
    jointCharPoly (fun i ↦ Matrix.diagonal (d i)) =
      ∏ j : Fin n, ∑ i : Fin m, MvPolynomial.C (d i j) * MvPolynomial.X i := by
  rw [jointCharPoly_def]
  have hmat : (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) R) •
        (Matrix.diagonal (d i)).map (MvPolynomial.C : R → MvPolynomial (Fin m) R)) =
      Matrix.diagonal (fun j ↦ ∑ i : Fin m, MvPolynomial.C (d i j) * MvPolynomial.X i) := by
    apply Matrix.ext; intro r c; rw [Matrix.sum_apply, Matrix.diagonal_apply]
    split_ifs with hrc
    · subst hrc; exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.smul_apply, mul_comm]
    · exact Finset.sum_eq_zero fun i _ ↦ by simp [Matrix.smul_apply, hrc]
  rw [hmat, Matrix.det_diagonal]

/-- Sign-flip action of `Fin 6 → ZMod 2` on `Fin 6 → R`. -/
def diagSignFlipAct {R : Type*} [Ring R] (g : Fin 6 → ZMod 2) (x : Fin 6 → R) : Fin 6 → R :=
  fun j ↦ if g j = 0 then x j else -x j
@[simp, grind =] theorem diagSignFlipAct_apply {R : Type*} [Ring R] (g : Fin 6 → ZMod 2)
    (x : Fin 6 → R) (j : Fin 6) : diagSignFlipAct g x j = if g j = 0 then x j else -x j := rfl

/-- Evaluation of the diagonal quadric `∑ j, d j * x j ^ 2` on `Fin 6 → R`. -/
def diagQuadricEval {R : Type*} [CommRing R] (d x : Fin 6 → R) : R := ∑ j : Fin 6, d j * x j ^ 2
theorem diagQuadricEval_def {R : Type*} [CommRing R] (d x : Fin 6 → R) :
    diagQuadricEval d x = ∑ j : Fin 6, d j * x j ^ 2 := rfl

@[simp, grind =] theorem diagQuadricEval_diagSignFlipAct {R : Type*} [CommRing R] (d : Fin 6 → R)
    (g : Fin 6 → ZMod 2) (x : Fin 6 → R) :
    diagQuadricEval d (diagSignFlipAct g x) = diagQuadricEval d x := by
  simp only [diagQuadricEval_def, diagSignFlipAct_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp

/-- Global sign-negation subgroup `{0, (1, 1, 1, 1, 1, 1)}` of `Fin 6 → ZMod 2`. -/
def diagSignFlipNegSubgroup : AddSubgroup (Fin 6 → ZMod 2) where
  carrier := {g | ∀ j : Fin 6, g j = g 0}
  add_mem' h₁ h₂ j := by simp [h₁ j, h₂ j]
  zero_mem' _ := rfl
  neg_mem' h j := by simp [h j]
@[simp, grind =] theorem mem_diagSignFlipNegSubgroup {g : Fin 6 → ZMod 2} :
    g ∈ diagSignFlipNegSubgroup ↔ ∀ j : Fin 6, g j = g 0 := Iff.rfl

/-- Surjective homomorphism `(Fin 6 → ZMod 2) →+ (Fin 5 → ZMod 2)` with kernel `±1`. -/
def diagSignFlipProjectiveHom : (Fin 6 → ZMod 2) →+ (Fin 5 → ZMod 2) where
  toFun g i := g i.succ + g 0
  map_zero' := rfl
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; ring
@[simp, grind =] theorem diagSignFlipProjectiveHom_apply (g : Fin 6 → ZMod 2) (i : Fin 5) :
    diagSignFlipProjectiveHom g i = g i.succ + g 0 := rfl

theorem diagSignFlipProjectiveHom_ker :
    diagSignFlipProjectiveHom.ker = diagSignFlipNegSubgroup := by
  ext g; simp only [AddMonoidHom.mem_ker, mem_diagSignFlipNegSubgroup, funext_iff,
    diagSignFlipProjectiveHom_apply, Pi.zero_apply]
  refine ⟨fun h j ↦ Fin.cases rfl (fun i ↦ ?_) j,
    fun h i ↦ by rw [h i.succ, CharTwo.add_self_eq_zero]⟩
  have hadd := congrArg (· + g 0) (h i)
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at hadd; exact hadd

theorem diagSignFlipProjectiveHom_surjective : Function.Surjective diagSignFlipProjectiveHom :=
  fun y ↦ ⟨Fin.cons 0 y, funext fun i ↦ by simp⟩

/-- Canonical isomorphism `((Fin 6 → ZMod 2) ⧸ ±1) ≃+ (Fin 5 → ZMod 2)`. -/
noncomputable def diagSignFlipProjectiveEquiv :
    ((Fin 6 → ZMod 2) ⧸ diagSignFlipNegSubgroup) ≃+ (Fin 5 → ZMod 2) :=
  (QuotientAddGroup.quotientAddEquivOfEq diagSignFlipProjectiveHom_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective diagSignFlipProjectiveHom
      diagSignFlipProjectiveHom_surjective)
@[simp, grind =] theorem diagSignFlipProjectiveEquiv_mk (g : Fin 6 → ZMod 2) (i : Fin 5) :
    diagSignFlipProjectiveEquiv (QuotientAddGroup.mk g) i = g i.succ + g 0 := rfl
@[simp, grind =] theorem card_diagSignFlipProjective :
    Nat.card ((Fin 6 → ZMod 2) ⧸ diagSignFlipNegSubgroup) = 32 := by
  rw [Nat.card_congr diagSignFlipProjectiveEquiv.toEquiv, Nat.card_eq_fintype_card]
  simp [Fintype.card_pi, ZMod.card]

/-- Parity homomorphism `(Fin 6 → ZMod 2) →+ ZMod 2`. -/
def diagSignFlipParity : (Fin 6 → ZMod 2) →+ ZMod 2 where
  toFun g := ∑ j : Fin 6, g j
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]
@[simp, grind =] theorem diagSignFlipParity_apply (g : Fin 6 → ZMod 2) :
    diagSignFlipParity g = ∑ j : Fin 6, g j := rfl

/-- The even-parity (symplectic) subgroup `{g | ∑ j, g j = 0}` of `Fin 6 → ZMod 2`. -/
def diagSignFlipEvenSubgroup : AddSubgroup (Fin 6 → ZMod 2) := diagSignFlipParity.ker
@[simp, grind =] theorem mem_diagSignFlipEvenSubgroup {g : Fin 6 → ZMod 2} :
    g ∈ diagSignFlipEvenSubgroup ↔ ∑ j : Fin 6, g j = 0 := Iff.rfl

/-- The even-parity (symplectic) subgroup inside the projective quotient modulo `±1`. -/
def diagSignFlipSymplecticQuotient : AddSubgroup ((Fin 6 → ZMod 2) ⧸ diagSignFlipNegSubgroup) :=
  diagSignFlipEvenSubgroup.map (QuotientAddGroup.mk' diagSignFlipNegSubgroup)

@[simp, grind =] theorem mem_diagSignFlipSymplecticQuotient_iff
    (q : (Fin 6 → ZMod 2) ⧸ diagSignFlipNegSubgroup) :
    q ∈ diagSignFlipSymplecticQuotient ↔ ∑ i : Fin 5, diagSignFlipProjectiveEquiv q i = 0 := by
  refine QuotientAddGroup.induction_on q fun g ↦ ?_
  have hsum (x : Fin 6 → ZMod 2) : (∑ i : Fin 5, (x i.succ + x 0)) = ∑ j : Fin 6, x j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show ((5 : ℕ) : ZMod 2) = 1 by decide, one_mul, add_comm, ← Fin.sum_univ_succ]
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨h, hh, hEq⟩; rw [congrArg diagSignFlipProjectiveEquiv hEq.symm]
    simp only [QuotientAddGroup.mk'_apply, diagSignFlipProjectiveEquiv_mk, hsum]; exact hh
  · rw [show (∑ i : Fin 5, diagSignFlipProjectiveEquiv (QuotientAddGroup.mk g) i) =
      ∑ j : Fin 6, g j from hsum g] at hg; exact ⟨g, hg, rfl⟩

/-- Explicit isomorphism `diagSignFlipSymplecticQuotient ≃+ (Fin 4 → ZMod 2)`. -/
noncomputable def diagSignFlipSymplecticQuotientEquiv :
    diagSignFlipSymplecticQuotient ≃+ (Fin 4 → ZMod 2) where
  toFun q i := diagSignFlipProjectiveEquiv q.1 i.castSucc
  map_add' _ _ := funext fun _ ↦ by simp
  invFun z := ⟨diagSignFlipProjectiveEquiv.symm (Fin.snoc z (∑ i : Fin 4, z i)), by
    rw [mem_diagSignFlipSymplecticQuotient_iff, AddEquiv.apply_symm_apply, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact CharTwo.add_self_eq_zero _⟩
  left_inv q := by
    apply Subtype.ext; apply diagSignFlipProjectiveEquiv.injective
    rw [AddEquiv.apply_symm_apply]; ext j; refine Fin.lastCases ?_ (fun i ↦ by simp) j
    simp only [Fin.snoc_last]; have hq := (mem_diagSignFlipSymplecticQuotient_iff q.1).1 q.2
    rw [Fin.sum_univ_castSucc] at hq
    have hadd := congrArg (· + diagSignFlipProjectiveEquiv q.1 (Fin.last 4)) hq
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at hadd; exact hadd
  right_inv _ := funext fun _ ↦ by simp

@[grind =] theorem card_diagSignFlipSymplecticQuotient :
    Nat.card diagSignFlipSymplecticQuotient = 16 := by
  rw [Nat.card_congr diagSignFlipSymplecticQuotientEquiv.toEquiv, Nat.card_eq_fintype_card]
  simp [Fintype.card_pi, ZMod.card]

end DiagonalQuadricNet

/-! ### 5. Concrete `[Nontrivial]` Witnesses over `ℚ` -/

section ConcreteWitnesses

theorem heisenbergGroup22_nonabelian_witness :
    ({ c := 0, a := ![1, 0], b := 0 } : HeisenbergGroup22) * ⟨0, 0, ![1, 0]⟩ ≠
      ⟨0, 0, ![1, 0]⟩ * ⟨0, ![1, 0], 0⟩ :=
  fun h ↦ absurd (congrArg HeisenbergGroup22.c h) (by decide)

theorem finrank_heisenbergInvariantQuartics_rat :
    Module.finrank ℚ (heisenbergInvariantQuartics ℚ) = 5 :=
  finrank_heisenbergInvariantQuartics (by norm_num)

theorem notMem_heisenbergInvariantQuartics_rat :
    (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 : MvPolynomial (Fin 4) ℚ) ∉
      heisenbergInvariantQuartics ℚ := by
  intro h; have hT1 := congrArg (MvPolynomial.eval ![1, 1, 1, 1]) h.2.2.2.1
  simp only [map_mul, map_pow, heisenbergTau₁_X, heisenbergSign₁, map_one, map_neg, one_mul,
    neg_one_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    Fin.reduceEq, or_self, or_false, ↓reduceIte] at hT1; norm_num at hT1

/-- Concrete generic point `p = ![1, 2, 3, 4] : Fin 4 → ℚ`. -/
def kummerWitnessPoint : Fin 4 → ℚ := ![1, 2, 3, 4]
/-- Concrete tangent-plane direction `v = ![0, 1, -8, 1, 16] : Fin 5 → ℚ`. -/
def kummerWitnessDir : Fin 5 → ℚ := ![0, 1, -8, 1, 16]
theorem isGenericKummerPoint_kummerWitnessPoint : IsGenericKummerPoint kummerWitnessPoint := by
  simp [IsGenericKummerPoint, kummerWitnessPoint]; norm_num
theorem segreKummerCubic_kummerWitnessPoint :
    segreKummerCubic (singularKummerCoords kummerWitnessPoint 0)
      (singularKummerCoords kummerWitnessPoint 1) (singularKummerCoords kummerWitnessPoint 2)
      (singularKummerCoords kummerWitnessPoint 3) (singularKummerCoords kummerWitnessPoint 4) = 0 :=
  segreKummerCubic_singularKummerCoords (by norm_num) isGenericKummerPoint_kummerWitnessPoint

/-- Smooth residual Kummer quartic witness at `![1, 2, 3, 4]` with `t = -985 / 308`. -/
theorem kummerWitness_residual_smooth :
    let t : ℚ := -985 / 308
    let c := singularKummerCoords kummerWitnessPoint
    let v := kummerWitnessDir
    segreKummerCubic (c 0 + t * v 0) (c 1 + t * v 1) (c 2 + t * v 2)
      (c 3 + t * v 3) (c 4 + t * v 4) = 0 ∧
    MvPolynomial.eval kummerWitnessPoint (MvPolynomial.pderiv 0
      (kummerParamQuartic (c 0 + t * v 0) (c 1 + t * v 1) (c 2 + t * v 2)
        (c 3 + t * v 3) (c 4 + t * v 4))) ≠ 0 := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hp := isGenericKummerPoint_kummerWitnessPoint
  have hvp : MvPolynomial.eval kummerWitnessPoint (kummerParamQuartic (kummerWitnessDir 0)
      (kummerWitnessDir 1) (kummerWitnessDir 2) (kummerWitnessDir 3) (kummerWitnessDir 4)) = 0 := by
    rw [eval_kummerParamQuartic]; simp only [kummerWitnessPoint, kummerWitnessDir,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four]; norm_num
  refine ⟨?_, ?_⟩
  · rw [segreKummerCubic_singularKummerCoords_add_smul h2 hp hvp]
    simp only [segreKummerCubicDeriv_def, segreKummerCubic_def, singularKummerCoords_zero,
      singularKummerCoords_one, singularKummerCoords_two, singularKummerCoords_three,
      singularKummerCoords_four, kummerWitnessPoint, kummerWitnessDir, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    norm_num
  · rw [pderiv_kummerParamQuartic_singularKummerCoords_add_smul h2 hp,
      eval_pderiv_kummerParamQuartic_zero]; simp only [kummerWitnessPoint, kummerWitnessDir,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four]; norm_num

theorem jointCharPoly_diagonal_witness_rat :
    let d : Fin 3 → Fin 6 → ℚ :=
      ![![1, 2, 3, 4, 5, 6], ![1, -1, 2, -2, 3, -3], ![1, 1, 1, 1, 1, 1]]
    (jointCharPoly (fun i ↦ Matrix.diagonal (d i))).IsHomogeneous 6 ∧
      jointCharPoly (fun i ↦ Matrix.diagonal (d i)) =
        ∏ j : Fin 6, ∑ i : Fin 3, MvPolynomial.C (d i j) * MvPolynomial.X i :=
  ⟨isHomogeneous_jointCharPoly _, jointCharPoly_diagonal _⟩

end ConcreteWitnesses

end AlgebraicGeometry
