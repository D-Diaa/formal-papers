module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.Algebra.CharP.Two

/-!
# Lie Superalgebras and Derivations in Characteristic Two

Foundational formalization of Lie superalgebraic structures over commutative rings `R` of
characteristic `2`:

1. **Dual superspace grading**: canonical internal `ZMod 2`-decomposition `Superalgebra.dualGrading`
   on `Module.Dual R M` for any internally `ZMod 2`-graded `R`-module `(M, ℳ)`.
2. **Characteristic-two Lie superalgebras and desuperization**: `LieSuperalgebraTwo` equipping
   `LieSuperalgebra` with alternating even bracket `[x, x] = 0` (`x ∈ ℒ 0`) and squaring
   `s : ↥(ℒ 1) → ↥(ℒ 0)` satisfying quadratic scaling, polarization, and `[s(x), y] = [x, [x, y]]`;
   consequences including `[x, x] = 0` on all elements, ungraded symmetry and Jacobi identity,
   component-wise constructor `LieSuperalgebraTwo.mkOfDecomp`, desuperization `LieRing`/`LieAlgebra`
   (`F(g)`), morphisms `IsLieSuperalgebraHomTwo`, subalgebras `subalgebraTwo`, derived series
   `derivedSeriesTwo`, special center `specialCenterSubmodule`, and null-squaring cone `coneSet`.
3. **Derivations in characteristic two**: ungraded derivations `IsLieDerivationTwo` (even-argument
   Leibniz rule and squaring derivation rule), proof that the squaring derivation rule implies
   the Leibniz rule on odd arguments and hence ungraded Leibniz everywhere, closure under inner
   brackets and commutators, and graded superderivations `IsLieSuperderivationTwo`.
4. **Non-vacuity and sharpness witnesses**: concrete `[CharP R 2]` `[Nontrivial R]` Heisenberg-type
   superalgebra `heiLieSuperalgebraTwo R` and shift endomorphism `heiShiftEnd R` separating
   `IsLieSuperderivation` from `IsLieDerivationTwo`.

## Main declarations

- `Superalgebra.dualGrading`, `Superalgebra.dualProj`, `Superalgebra.instDecompositionDualGrading`,
  `Superalgebra.proj_dualGrading_apply`, `Superalgebra.dualEval_eq_zero_of_mem_ne`.
- `LieSuperalgebraTwo`, `LieSuperalgebraTwo.mkOfDecomp`, `LieSuperalgebraTwo.coe_squaring_smul`,
  `LieSuperalgebraTwo.coe_squaring_add`, `LieSuperalgebraTwo.squaring_zero`,
  `LieSuperalgebraTwo.bracket_self_od`, `LieSuperalgebraTwo.bracket_self`,
  `LieSuperalgebraTwo.bracket_symm`, `LieSuperalgebraTwo.bracket_jacobi_cyclic`,
  `LieSuperalgebraTwo.bracket_jacobi_ungraded`, `LieSuperalgebraTwo.desuperizeLieRing`,
  `LieSuperalgebraTwo.desuperizeLieAlgebra`, `LieSuperalgebraTwo.bilinLieRing`,
  `LieSuperalgebraTwo.bilinLieAlgebra`, `LieSuperalgebraTwo.subalgebraTwo`,
  `LieSuperalgebraTwo.coe_subalgebraTwo_squaring`, `LieSuperalgebraTwo.derivedStep`,
  `LieSuperalgebraTwo.derivedSeriesTwo`, `LieSuperalgebraTwo.isGradedSubmodule_derivedSeriesTwo`,
  `LieSuperalgebraTwo.specialCenterSubmodule`,
  `LieSuperalgebraTwo.isGradedSubmodule_specialCenterSubmodule`,
  `LieSuperalgebraTwo.coneSet`, `LieSuperalgebraTwo.smul_mem_coneSet`,
  `LieSuperalgebraTwo.IsLieSuperalgebraHomTwo`, `LieSuperalgebraTwo.isLieSuperalgebraHomTwo_id`,
  `LieSuperalgebraTwo.IsLieSuperalgebraHomTwo.comp`.
- `LieSuperalgebraTwo.IsLieDerivationTwo`, `LieSuperalgebraTwo.IsLieDerivationTwo.leibniz`,
  `LieSuperalgebraTwo.isLieDerivationTwo_iff_leibniz`,
  `LieSuperalgebraTwo.IsLieDerivationTwo.commutator`,
  `LieSuperalgebraTwo.isLieDerivationTwo_bracket`, `LieSuperalgebraTwo.IsLieSuperderivationTwo`,
  `LieSuperalgebraTwo.IsLieSuperderivationTwo.isLieSuperderivation`,
  `LieSuperalgebraTwo.lieDerivationTwoSubmodule`,
  `LieSuperalgebraTwo.homogLieDerivationTwoSubmodule`.
- `LieSuperalgebraTwo.heiBracket`, `LieSuperalgebraTwo.heiBracket_apply`,
  `LieSuperalgebraTwo.heiLieSuperalgebraTwo`, `LieSuperalgebraTwo.heiLieSuperalgebraTwo_bracket`,
  `LieSuperalgebraTwo.coe_heiLieSuperalgebraTwo_squaring`,
  `LieSuperalgebraTwo.heiLieSuperalgebraTwo_nontrivial`, `LieSuperalgebraTwo.heiShiftEnd`,
  `LieSuperalgebraTwo.isLieSuperderivation_and_not_isLieDerivationTwo`.
-/

@[expose] public section

open Superalgebra

private lemma neg_eq_self_charTwo (R : Type*) {M : Type*} [Semiring R] [CharP R 2]
    [AddCommGroup M] [Module R M] (x : M) : -x = x :=
  neg_eq_of_add_eq_zero_right (TauCeti.add_self_eq_zero_of_charTwo R x)

private lemma sub_eq_add_charTwo (R : Type*) {M : Type*} [Semiring R] [CharP R 2]
    [AddCommGroup M] [Module R M] (x y : M) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_charTwo R y]

private lemma units_smul_charTwo (R : Type*) {M : Type*} [Semiring R] [CharP R 2]
    [AddCommGroup M] [Module R M] (u : ℤˣ) (x : M) : u • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, neg_eq_self_charTwo R x]

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

/-! ### 1. Dual superspace grading on `Module.Dual R M` -/

namespace Superalgebra

section DualGrading

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- The parity-`d` homogeneous piece of `Module.Dual R M` consists of linear functionals vanishing
on `ℳ (d + 1)`. -/
def dualGrading (d : ZMod 2) : Submodule R (Module.Dual R M) where
  carrier := {f | ∀ x ∈ ℳ (d + 1), f x = 0}
  zero_mem' _ _ := by simp
  add_mem' hf₁ hf₂ x hx := by simp [hf₁ x hx, hf₂ x hx]
  smul_mem' r _ hf x hx := by simp [hf x hx]

@[simp, grind =] theorem mem_dualGrading_iff {d : ZMod 2} {f : Module.Dual R M} :
    f ∈ dualGrading ℳ d ↔ ∀ x ∈ ℳ (d + 1), f x = 0 := Iff.rfl

/-- Evaluation of `f ∈ dualGrading ℳ d` on any homogeneous element of distinct parity vanishes. -/
theorem dualEval_eq_zero_of_mem_ne {i j : ZMod 2} {f : Module.Dual R M} {x : M}
    (hf : f ∈ dualGrading ℳ i) (hx : x ∈ ℳ j) (hij : i ≠ j) : f x = 0 := by
  have hji : j = i + 1 := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · exact absurd rfl hij
    · decide
    · decide
    · exact absurd rfl hij
  exact (mem_dualGrading_iff ℳ).mp hf x (hji ▸ hx)

variable [DirectSum.Decomposition ℳ]

/-- Canonical parity-`d` dual projection `f ↦ f ∘ₗ proj ℳ d` on `Module.Dual R M`. -/
def dualProj (d : ZMod 2) : Module.Dual R M →ₗ[R] Module.Dual R M where
  toFun f := f.comp (proj ℳ d)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp, grind =] theorem dualProj_apply (d : ZMod 2) (f : Module.Dual R M) (x : M) :
    dualProj ℳ d f x = f (proj ℳ d x) := rfl

/-- Every projected functional `dualProj ℳ d f` belongs to `dualGrading ℳ d`. -/
theorem dualProj_mem (d : ZMod 2) (f : Module.Dual R M) : dualProj ℳ d f ∈ dualGrading ℳ d :=
  fun x hx ↦ by rw [dualProj_apply, proj_of_mem_ne ℳ hx (zmod2_ne_add_one d).symm, map_zero]

@[simp, grind =] theorem dualProj_zero_add_dualProj_one (f : Module.Dual R M) :
    dualProj ℳ 0 f + dualProj ℳ 1 f = f := by
  ext x
  rw [LinearMap.add_apply, dualProj_apply, dualProj_apply, ← map_add, proj_zero_add_proj_one]

/-- `dualProj ℳ d` acts as the identity on functionals of parity `d`. -/
theorem dualProj_of_mem_same {d : ZMod 2} {f : Module.Dual R M} (hf : f ∈ dualGrading ℳ d) :
    dualProj ℳ d f = f := by
  ext x
  rw [dualProj_apply]
  conv_rhs => rw [← proj_zero_add_proj_one ℳ x]
  rw [map_add]
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [hf (proj ℳ 1 x) ((by decide : (0 : ZMod 2) + 1 = 1) ▸ proj_mem ℳ 1 x), add_zero]
  · rw [hf (proj ℳ 0 x) ((by decide : (1 : ZMod 2) + 1 = 0) ▸ proj_mem ℳ 0 x), zero_add]

/-- `dualProj ℳ j` annihilates functionals of distinct parity `i`. -/
theorem dualProj_of_mem_ne {i j : ZMod 2} {f : Module.Dual R M} (hf : f ∈ dualGrading ℳ i)
    (hij : i ≠ j) : dualProj ℳ j f = 0 := by
  ext x
  have hji : j = i + 1 := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · exact absurd rfl hij
    · decide
    · decide
    · exact absurd rfl hij
  rw [dualProj_apply, LinearMap.zero_apply, hf (proj ℳ j x) (hji ▸ proj_mem ℳ j x)]

/-- Internal direct-sum decomposition `Module.Dual R M = (ℳ*)₀ ⊕ (ℳ*)₁`. -/
@[instance_reducible] def instDecompositionDualGrading :
    DirectSum.Decomposition (dualGrading ℳ) :=
  let p (i : ZMod 2) : Module.Dual R M →ₗ[R] ↥(dualGrading ℳ i) :=
    (dualProj ℳ i).codRestrict (dualGrading ℳ i) (dualProj_mem ℳ i)
  DirectSum.Decomposition.ofLinearMap (dualGrading ℳ)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(dualGrading ℳ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(dualGrading ℳ i)) 1).comp (p 1))
    (LinearMap.ext fun f ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply]
      exact dualProj_zero_add_dualProj_one ℳ f)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun f ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [show p 0 f = f from Subtype.ext (dualProj_of_mem_same ℳ f.2),
          show p 1 f = 0 from Subtype.ext (dualProj_of_mem_ne ℳ f.2 (by decide)),
          map_zero, add_zero]
      · rw [show p 0 f = 0 from Subtype.ext (dualProj_of_mem_ne ℳ f.2 (by decide)),
          show p 1 f = f from Subtype.ext (dualProj_of_mem_same ℳ f.2),
          map_zero, zero_add])

/-- Homogeneous projections on `dualGrading ℳ` restrict on `M` via `proj ℳ d`. -/
@[simp, grind =] theorem proj_dualGrading_apply [DirectSum.Decomposition (dualGrading ℳ)]
    (d : ZMod 2) (f : Module.Dual R M) (x : M) :
    proj (dualGrading ℳ) d f x = f (proj ℳ d x) := by
  have h0 : dualProj ℳ 0 f ∈ dualGrading ℳ 0 := dualProj_mem ℳ 0 f
  have h1 : dualProj ℳ 1 f ∈ dualGrading ℳ 1 := dualProj_mem ℳ 1 f
  conv_lhs => rw [← dualProj_zero_add_dualProj_one ℳ f, map_add]
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [proj_of_mem_same (dualGrading ℳ) h0, proj_of_mem_ne (dualGrading ℳ) h1 (by decide),
      add_zero, dualProj_apply]
  · rw [proj_of_mem_ne (dualGrading ℳ) h0 (by decide), proj_of_mem_same (dualGrading ℳ) h1,
      zero_add, dualProj_apply]

end DualGrading

end Superalgebra

/-! ### 2. Characteristic-two Lie superalgebras and desuperization -/

/-- A Lie superalgebra in characteristic `2` over `(R, [CharP R 2])` consists of an underlying
`LieSuperalgebra R ℒ` together with an alternating even bracket `[x, x] = 0` (`x ∈ ℒ 0`) and a
quadratic squaring map `squaring : ↥(ℒ 1) → ↥(ℒ 0)` polarizing the odd-odd bracket and satisfying
`[s(x), y] = [x, [x, y]]`. -/
class LieSuperalgebraTwo (R : Type*) {L : Type*} [CommRing R] [CharP R 2]
    [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    extends LieSuperalgebra R ℒ where
  /-- Alternating bracket on even elements: `[x, x] = 0` for `x ∈ ℒ 0`. -/
  bracket_self_ev : ∀ ⦃x : L⦄, x ∈ ℒ 0 → bracket x x = 0
  /-- The squaring operation `s : ℒ 1 → ℒ 0`. -/
  squaring : ↥(ℒ 1) → ↥(ℒ 0)
  /-- Quadratic scaling law `s(r • x) = r ^ 2 • s(x)`. -/
  squaring_smul : ∀ (r : R) (x : ↥(ℒ 1)), squaring (r • x) = (r ^ 2) • squaring x
  /-- Polarization law `(s(x + y) : L) = s(x) + s(y) + [x, y]`. -/
  squaring_add : ∀ (x y : ↥(ℒ 1)),
    (squaring (x + y) : L) = (squaring x : L) + (squaring y : L) + bracket (x : L) (y : L)
  /-- Squaring Jacobi identity `[s(x), y] = [x, [x, y]]` for all `x ∈ ℒ 1` and `y : L`. -/
  squaring_jacobi : ∀ (x : ↥(ℒ 1)) (y : L),
    bracket (squaring x : L) y = bracket (x : L) (bracket (x : L) y)

namespace LieSuperalgebraTwo

section Core

variable {R L : Type*} [CommRing R] [CharP R 2] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebraTwo R ℒ]

@[simp, grind =] theorem coe_squaring_smul (r : R) (x : ↥(ℒ 1)) :
    ((squaring (ℒ := ℒ) (r • x) : ↥(ℒ 0)) : L) =
      (r ^ 2) • (squaring (ℒ := ℒ) x : L) := by
  rw [squaring_smul, Submodule.coe_smul]

@[simp, grind =] theorem coe_squaring_add (x y : ↥(ℒ 1)) :
    ((squaring (ℒ := ℒ) (x + y) : ↥(ℒ 0)) : L) =
      (squaring (ℒ := ℒ) x : L) + (squaring (ℒ := ℒ) y : L) +
        LieSuperalgebra.bracket ℒ (x : L) (y : L) :=
  squaring_add x y

/-- Squaring maps `0` to `0`. -/
@[simp, grind =] theorem squaring_zero : squaring (ℒ := ℒ) 0 = 0 := by
  simpa using squaring_smul (R := R) (ℒ := ℒ) 0 0

/-- Every odd element satisfies `[x, x] = 0` by polarizing `s(x + x) = s(0) = 0`. -/
@[simp, grind =] theorem bracket_self_od {x : L} (hx : x ∈ ℒ 1) :
    LieSuperalgebra.bracket ℒ x x = 0 := by
  have h0 : (⟨x, hx⟩ + ⟨x, hx⟩ : ↥(ℒ 1)) = 0 :=
    Subtype.ext (TauCeti.add_self_eq_zero_of_charTwo R x)
  have hs := coe_squaring_add ℒ ⟨x, hx⟩ ⟨x, hx⟩
  rw [h0, squaring_zero, Submodule.coe_zero, TauCeti.add_self_eq_zero_of_charTwo R, zero_add] at hs
  exact hs.symm

/-- In characteristic `2`, the superbracket is symmetric on homogeneous elements. -/
theorem bracket_symm_of_mem {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    LieSuperalgebra.bracket ℒ x y = LieSuperalgebra.bracket ℒ y x := by
  have hs := LieSuperalgebra.bracket_skew (ℒ := ℒ) hx hy
  rwa [units_smul_charTwo R, neg_eq_self_charTwo R] at hs

/-- In characteristic `2`, the superbracket `[x, y]` is symmetric for all `x, y : L`. -/
theorem bracket_symm (x y : L) :
    LieSuperalgebra.bracket ℒ x y = LieSuperalgebra.bracket ℒ y x := by
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  rw [bracket_symm_of_mem ℒ (proj_mem ℒ 0 x) (proj_mem ℒ 0 y),
    bracket_symm_of_mem ℒ (proj_mem ℒ 0 x) (proj_mem ℒ 1 y),
    bracket_symm_of_mem ℒ (proj_mem ℒ 1 x) (proj_mem ℒ 0 y),
    bracket_symm_of_mem ℒ (proj_mem ℒ 1 x) (proj_mem ℒ 1 y)]
  abel

/-- Every element `x : L` (homogeneous or mixed) satisfies `[x, x] = 0`. -/
@[simp, grind =] theorem bracket_self (x : L) : LieSuperalgebra.bracket ℒ x x = 0 := by
  rw [← proj_zero_add_proj_one ℒ x]
  simp only [map_add, LinearMap.add_apply]
  rw [bracket_self_ev (ℒ := ℒ) (proj_mem ℒ 0 x), bracket_self_od ℒ (proj_mem ℒ 1 x),
    zero_add, add_zero, bracket_symm ℒ (proj ℒ 1 x) (proj ℒ 0 x),
    TauCeti.add_self_eq_zero_of_charTwo R]

private lemma bracket_jacobi_cyclic_of_mem {i j : ZMod 2} {a b : L} (c : L)
    (ha : a ∈ ℒ i) (hb : b ∈ ℒ j) :
    LieSuperalgebra.bracket ℒ a (LieSuperalgebra.bracket ℒ b c) +
      LieSuperalgebra.bracket ℒ b (LieSuperalgebra.bracket ℒ c a) +
      LieSuperalgebra.bracket ℒ c (LieSuperalgebra.bracket ℒ a b) = 0 := by
  have hj := LieSuperalgebra.bracket_jacobi (ℒ := ℒ) c ha hb
  rw [units_smul_charTwo R] at hj
  rw [hj, bracket_symm ℒ c (LieSuperalgebra.bracket ℒ a b), bracket_symm ℒ c a]
  have h1 : LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ a b) c +
      LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ a b) c = 0 :=
    TauCeti.add_self_eq_zero_of_charTwo R _
  have h2 : LieSuperalgebra.bracket ℒ b (LieSuperalgebra.bracket ℒ a c) +
      LieSuperalgebra.bracket ℒ b (LieSuperalgebra.bracket ℒ a c) = 0 :=
    TauCeti.add_self_eq_zero_of_charTwo R _
  calc _ = (LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ a b) c +
          LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ a b) c) +
        (LieSuperalgebra.bracket ℒ b (LieSuperalgebra.bracket ℒ a c) +
          LieSuperalgebra.bracket ℒ b (LieSuperalgebra.bracket ℒ a c)) := by abel
    _ = 0 := by rw [h1, h2, add_zero]

/-- Ungraded cyclic Jacobi identity `[x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0` for all
`x, y, z : L`. -/
theorem bracket_jacobi_cyclic (x y z : L) :
    LieSuperalgebra.bracket ℒ x (LieSuperalgebra.bracket ℒ y z) +
      LieSuperalgebra.bracket ℒ y (LieSuperalgebra.bracket ℒ z x) +
      LieSuperalgebra.bracket ℒ z (LieSuperalgebra.bracket ℒ x y) = 0 := by
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  have step (a b : ZMod 2) :=
    bracket_jacobi_cyclic_of_mem ℒ z (proj_mem ℒ a x) (proj_mem ℒ b y)
  have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) (step 0 0) (step 0 1))
    (congrArg₂ (· + ·) (step 1 0) (step 1 1))
  simp only [add_zero] at hsum
  rw [← hsum]; abel

/-- Ungraded Leibniz form of the Jacobi identity `[x, [y, z]] = [[x, y], z] + [y, [x, z]]` for
all `x, y, z : L`. -/
theorem bracket_jacobi_ungraded (x y z : L) :
    LieSuperalgebra.bracket ℒ x (LieSuperalgebra.bracket ℒ y z) =
      LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ x y) z +
        LieSuperalgebra.bracket ℒ y (LieSuperalgebra.bracket ℒ x z) :=
  LinearMap.bracket_leibniz_of_jacobi (bracket_self ℒ) (bracket_jacobi_cyclic ℒ) x y z

/-- Desuperization functor `F(g)`: underlying `LieRing` on `L` forgetting the squaring. -/
@[instance_reducible] def desuperizeLieRing : LieRing L :=
  LinearMap.lieRingOfBracket (LieSuperalgebra.bracket ℒ) (bracket_self ℒ)
    (bracket_jacobi_cyclic ℒ)

/-- Desuperization functor `F(g)`: underlying `LieAlgebra R L` on `L`. -/
@[instance_reducible] def desuperizeLieAlgebra :
    let _ := desuperizeLieRing ℒ; LieAlgebra R L :=
  let _ := desuperizeLieRing ℒ
  LinearMap.lieAlgebraOfBracket (LieSuperalgebra.bracket ℒ) (bracket_self ℒ)
    (bracket_jacobi_cyclic ℒ)

/-- Diamond-free desuperization `LieRing` on `LinearMap.BilinLie (LieSuperalgebra.bracket ℒ)`. -/
@[instance_reducible] def bilinLieRing :
    LieRing (LinearMap.BilinLie (LieSuperalgebra.bracket ℒ)) :=
  LinearMap.BilinLie.lieRing (bracket_self ℒ) (bracket_jacobi_cyclic ℒ)

/-- Diamond-free desuperization `LieAlgebra` on `LinearMap.BilinLie (LieSuperalgebra.bracket ℒ)`. -/
@[instance_reducible] def bilinLieAlgebra :
    let _ := bilinLieRing ℒ; LieAlgebra R (LinearMap.BilinLie (LieSuperalgebra.bracket ℒ)) :=
  let _ := bilinLieRing ℒ
  LinearMap.BilinLie.lieAlgebra (bracket_self ℒ) (bracket_jacobi_cyclic ℒ)

end Core

section Constructor

private theorem mkOfDecomp_symm {R L : Type*} [CommRing R] [CharP R 2] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) (br : L →ₗ[R] L →ₗ[R] L)
    (hevs : ∀ ⦃x : L⦄, x ∈ ℒ 0 → br x x = 0)
    (hsym01 : ∀ ⦃x y : L⦄, x ∈ ℒ 0 → y ∈ ℒ 1 → br x y = br y x)
    (sq : ↥(ℒ 1) → ↥(ℒ 0))
    (hsq_add : ∀ x y : ↥(ℒ 1), (sq (x + y) : L) = (sq x : L) + (sq y : L) + br x.1 y.1)
    {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) : br x y = br y x := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · have hxy := hevs (add_mem hx hy)
    simp only [map_add, LinearMap.add_apply, hevs hx, hevs hy, zero_add, add_zero] at hxy
    exact ((TauCeti.add_eq_zero_iff_eq_of_charTwo R).mp hxy).symm
  · exact hsym01 hx hy
  · exact (hsym01 hy hx).symm
  · let hx1 : ↥(ℒ 1) := ⟨x, hx⟩
    let hy1 : ↥(ℒ 1) := ⟨y, hy⟩
    have h1 := hsq_add hx1 hy1
    have h2 := hsq_add hy1 hx1
    rw [add_comm hy1 hx1, h1, add_comm (sq hx1 : L) (sq hy1 : L)] at h2
    exact add_left_cancel h2

private theorem mkOfDecomp_jacobi_one_one {R L : Type*} [CommRing R] [CharP R 2] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) (br : L →ₗ[R] L →ₗ[R] L)
    (sq : ↥(ℒ 1) → ↥(ℒ 0))
    (hsq_add : ∀ x y : ↥(ℒ 1), (sq (x + y) : L) = (sq x : L) + (sq y : L) + br x.1 y.1)
    (hsq_jac : ∀ (x : ↥(ℒ 1)) (y : L), br (sq x : L) y = br (x : L) (br (x : L) y))
    {x y : L} (z : L) (hx : x ∈ ℒ 1) (hy : y ∈ ℒ 1) :
    br x (br y z) = br (br x y) z + br y (br x z) := by
  have hxy := hsq_jac (⟨x, hx⟩ + ⟨y, hy⟩) z
  rw [hsq_add ⟨x, hx⟩ ⟨y, hy⟩] at hxy
  simp only [Submodule.coe_add, map_add, LinearMap.add_apply, hsq_jac ⟨x, hx⟩ z,
    hsq_jac ⟨y, hy⟩ z] at hxy
  have hdiag : (br x (br x z) + br y (br y z)) + (br x (br x z) + br y (br y z)) = 0 :=
    TauCeti.add_self_eq_zero_of_charTwo R _
  have hyx_diag : br y (br x z) + br y (br x z) = 0 := TauCeti.add_self_eq_zero_of_charTwo R _
  calc br x (br y z)
      = ((br x (br x z) + br y (br x z) + (br x (br y z) + br y (br y z))) +
          (br x (br x z) + br y (br y z))) + br y (br x z) := by
        calc br x (br y z)
            = ((br x (br x z) + br y (br y z)) + (br x (br x z) + br y (br y z))) +
                (br y (br x z) + br y (br x z)) + br x (br y z) := by
              rw [hdiag, hyx_diag, add_zero, zero_add]
          _ = _ := by abel
    _ = ((br x (br x z) + br y (br y z) + br (br x y) z) +
          (br x (br x z) + br y (br y z))) + br y (br x z) := by rw [← hxy]
    _ = br (br x y) z + br y (br x z) := by
        calc _ = ((br x (br x z) + br y (br y z)) + (br x (br x z) + br y (br y z))) +
              (br (br x y) z + br y (br x z)) := by abel
          _ = br (br x y) z + br y (br x z) := by rw [hdiag, zero_add]

/-- Construct a `LieSuperalgebraTwo` on `(L, ℒ)` from its even bracket, `ℒ 0`-module action on
`ℒ 1`, and squaring `s : ↥(ℒ 1) → ↥(ℒ 0)` satisfying `s(r•x) = r²•s(x)`, polarization, and
`[s(x), y] = [x, [x, y]]`. -/
@[instance_reducible] def mkOfDecomp {R L : Type*} [CommRing R] [CharP R 2]
    [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    (br : L →ₗ[R] L →ₗ[R] L)
    (hmem : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → br x y ∈ ℒ (i + j))
    (hevs : ∀ ⦃x : L⦄, x ∈ ℒ 0 → br x x = 0)
    (hsym01 : ∀ ⦃x y : L⦄, x ∈ ℒ 0 → y ∈ ℒ 1 → br x y = br y x)
    (hjac000 : ∀ ⦃x y z : L⦄, x ∈ ℒ 0 → y ∈ ℒ 0 → z ∈ ℒ 0 →
      br x (br y z) = br (br x y) z + br y (br x z))
    (hmod : ∀ ⦃x y z : L⦄, x ∈ ℒ 0 → y ∈ ℒ 0 → z ∈ ℒ 1 →
      br x (br y z) = br (br x y) z + br y (br x z))
    (sq : ↥(ℒ 1) → ↥(ℒ 0))
    (hsq_smul : ∀ (r : R) (x : ↥(ℒ 1)), sq (r • x) = (r ^ 2) • sq x)
    (hsq_add : ∀ x y : ↥(ℒ 1), (sq (x + y) : L) = (sq x : L) + (sq y : L) + br x.1 y.1)
    (hsq_jac : ∀ (x : ↥(ℒ 1)) (y : L), br (sq x : L) y = br (x : L) (br (x : L) y)) :
    LieSuperalgebraTwo R ℒ where
  bracket := br
  bracket_mem_grading := hmem
  bracket_skew := by
    intro i j x y hx hy
    rw [units_smul_charTwo R, neg_eq_self_charTwo R]
    exact mkOfDecomp_symm ℒ br hevs hsym01 sq hsq_add hx hy
  bracket_jacobi := by
    intro i j x y z hx hy
    have hsym {p q : ZMod 2} {a b : L} (ha : a ∈ ℒ p) (hb : b ∈ ℒ q) : br a b = br b a :=
      mkOfDecomp_symm ℒ br hevs hsym01 sq hsq_add ha hb
    have hjac11 {a b : L} (w : L) (ha : a ∈ ℒ 1) (hb : b ∈ ℒ 1) :
        br a (br b w) = br (br a b) w + br b (br a w) :=
      mkOfDecomp_jacobi_one_one ℒ br sq hsq_add hsq_jac w ha hb
    have hjac010 {a b c : L} (ha : a ∈ ℒ 0) (hb : b ∈ ℒ 1) (hc : c ∈ ℒ 0) :
        br a (br b c) = br (br a b) c + br b (br a c) := by
      have hm := hmod ha hc hb
      rw [hsym hc hb, hsym (hmem ha hc) hb, ← hsym (hmem ha hb) hc, add_comm] at hm
      exact hm
    have hjac100 {a b c : L} (ha : a ∈ ℒ 1) (hb : b ∈ ℒ 0) (hc : c ∈ ℒ 0) :
        br a (br b c) = br (br a b) c + br b (br a c) := by
      have hm := hmod hb hc ha
      rw [hsym hc ha, hsym (hmem hb hc) ha, hsym hb ha, ← hsym (hmem ha hb) hc] at hm
      have hd1 : br (br a b) c + br (br a b) c = 0 := TauCeti.add_self_eq_zero_of_charTwo R _
      calc br a (br b c) = br a (br b c) + (br (br a b) c + br (br a b) c) := by rw [hd1, add_zero]
        _ = (br a (br b c) + br (br a b) c) + br (br a b) c := by abel
        _ = br (br a b) c + br b (br a c) := by rw [← hm, add_comm]
    rw [units_smul_charTwo R]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [← proj_zero_add_proj_one ℒ z]; simp only [map_add]
      rw [hjac000 hx hy (proj_mem ℒ 0 z), hmod hx hy (proj_mem ℒ 1 z)]; abel
    · rw [← proj_zero_add_proj_one ℒ z]; simp only [map_add]
      have hz1 := proj_mem ℒ 1 z
      have h011 : br x (br y (proj ℒ 1 z)) =
          br (br x y) (proj ℒ 1 z) + br y (br x (proj ℒ 1 z)) := by
        have h11' := hjac11 x hy hz1
        rw [hsym hz1 hx, hsym (hmem hy hz1) hx, hsym hy hx, ← hsym (hmem hx hy) hz1] at h11'
        have hd : br (br x y) (proj ℒ 1 z) + br (br x y) (proj ℒ 1 z) = 0 :=
          TauCeti.add_self_eq_zero_of_charTwo R _
        calc br x (br y (proj ℒ 1 z))
            = br x (br y (proj ℒ 1 z)) +
                (br (br x y) (proj ℒ 1 z) + br (br x y) (proj ℒ 1 z)) := by rw [hd, add_zero]
          _ = (br x (br y (proj ℒ 1 z)) + br (br x y) (proj ℒ 1 z)) +
                br (br x y) (proj ℒ 1 z) := by abel
          _ = br y (br x (proj ℒ 1 z)) + br (br x y) (proj ℒ 1 z) := by rw [← h11']
          _ = br (br x y) (proj ℒ 1 z) + br y (br x (proj ℒ 1 z)) := add_comm _ _
      rw [hjac010 hx hy (proj_mem ℒ 0 z), h011]; abel
    · rw [← proj_zero_add_proj_one ℒ z]; simp only [map_add]
      have hz1 := proj_mem ℒ 1 z
      have h101 : br x (br y (proj ℒ 1 z)) =
          br (br x y) (proj ℒ 1 z) + br y (br x (proj ℒ 1 z)) := by
        have h11' := hjac11 y hx hz1
        rw [hsym hz1 hy, hsym (hmem hx hz1) hy, ← hsym (hmem hx hy) hz1, add_comm] at h11'
        exact h11'
      rw [hjac100 hx hy (proj_mem ℒ 0 z), h101]; abel
    · exact hjac11 z hx hy
  bracket_self_ev := hevs
  squaring := sq
  squaring_smul := hsq_smul
  squaring_add := hsq_add
  squaring_jacobi := hsq_jac

end Constructor

section HomAndSubstructures

variable {R L₁ L₂ : Type*} [CommRing R] [CharP R 2] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₂] [Module R L₂]
variable (ℒ₁ : ZMod 2 → Submodule R L₁) [DirectSum.Decomposition ℒ₁] [LieSuperalgebraTwo R ℒ₁]
variable (ℒ₂ : ZMod 2 → Submodule R L₂) [DirectSum.Decomposition ℒ₂] [LieSuperalgebraTwo R ℒ₂]

/-- An `R`-linear map `f : L₁ →ₗ[R] L₂` is a homomorphism of characteristic-`2` Lie superalgebras
if it preserves parity, bracket, and squaring. -/
def IsLieSuperalgebraHomTwo (f : L₁ →ₗ[R] L₂) : Prop :=
  (∀ (i : ZMod 2) (x : L₁), x ∈ ℒ₁ i → f x ∈ ℒ₂ i) ∧
    (∀ x y : L₁, f (LieSuperalgebra.bracket ℒ₁ x y) = LieSuperalgebra.bracket ℒ₂ (f x) (f y)) ∧
    (∀ x : ↥(ℒ₁ 1), ∀ (hx : f (x : L₁) ∈ ℒ₂ 1),
      f (squaring (ℒ := ℒ₁) x : L₁) = (squaring (ℒ := ℒ₂) ⟨f (x : L₁), hx⟩ : L₂))

@[simp, grind =] theorem isLieSuperalgebraHomTwo_iff {f : L₁ →ₗ[R] L₂} :
    IsLieSuperalgebraHomTwo ℒ₁ ℒ₂ f ↔
      (∀ (i : ZMod 2) (x : L₁), x ∈ ℒ₁ i → f x ∈ ℒ₂ i) ∧
        (∀ x y : L₁,
          f (LieSuperalgebra.bracket ℒ₁ x y) = LieSuperalgebra.bracket ℒ₂ (f x) (f y)) ∧
        (∀ x : ↥(ℒ₁ 1), ∀ (hx : f (x : L₁) ∈ ℒ₂ 1),
          f (squaring (ℒ := ℒ₁) x : L₁) = (squaring (ℒ := ℒ₂) ⟨f (x : L₁), hx⟩ : L₂)) :=
  Iff.rfl

/-- Identity linear map as a characteristic-`2` Lie superalgebra homomorphism. -/
theorem isLieSuperalgebraHomTwo_id : IsLieSuperalgebraHomTwo ℒ₁ ℒ₁ LinearMap.id :=
  ⟨fun _ _ hx ↦ hx, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

variable {L₃ : Type*} [AddCommGroup L₃] [Module R L₃]
variable (ℒ₃ : ZMod 2 → Submodule R L₃) [DirectSum.Decomposition ℒ₃] [LieSuperalgebraTwo R ℒ₃]

/-- Composition of characteristic-`2` Lie superalgebra homomorphisms. -/
theorem IsLieSuperalgebraHomTwo.comp {g : L₂ →ₗ[R] L₃} {f : L₁ →ₗ[R] L₂}
    (hg : IsLieSuperalgebraHomTwo ℒ₂ ℒ₃ g) (hf : IsLieSuperalgebraHomTwo ℒ₁ ℒ₂ f) :
    IsLieSuperalgebraHomTwo ℒ₁ ℒ₃ (g.comp f) :=
  ⟨fun i x hx ↦ hg.1 i _ (hf.1 i x hx),
   fun x y ↦ by simp only [LinearMap.comp_apply, hf.2.1 x y, hg.2.1],
   fun x hx ↦ by
     have hfx : f (x : L₁) ∈ ℒ₂ 1 := hf.1 1 x x.2
     simp only [LinearMap.comp_apply, hf.2.2 x hfx, hg.2.2 ⟨f (x : L₁), hfx⟩ hx]⟩

end HomAndSubstructures

section SubalgebraAndSeries

variable {R L : Type*} [CommRing R] [CharP R 2] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebraTwo R ℒ]

/-- A graded submodule `S ≤ L` closed under the superbracket and squaring inherits a
characteristic-`2` Lie superalgebra structure on `subGrading ℒ S`. -/
@[instance_reducible] def subalgebraTwo {S : Submodule R L} (hS : IsGradedSubmodule ℒ S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, LieSuperalgebra.bracket ℒ x y ∈ S)
    (hsq : ∀ x : ↥(ℒ 1), (x : L) ∈ S → (squaring (ℒ := ℒ) x : L) ∈ S) :
    let _ := decompositionSubGrading ℒ hS
    let _ := LieSuperalgebra.subalgebra ℒ hS hbr
    LieSuperalgebraTwo R (subGrading ℒ S) :=
  let _ := decompositionSubGrading ℒ hS
  let _ := LieSuperalgebra.subalgebra ℒ hS hbr
  { bracket_self_ev := fun {x} hx ↦ Subtype.ext (bracket_self_ev (ℒ := ℒ) hx)
    squaring := fun x ↦ ⟨⟨(squaring (ℒ := ℒ) ⟨(x : ↥S), x.2⟩ : L),
      hsq ⟨(x : ↥S), x.2⟩ x.1.2⟩, (squaring (ℒ := ℒ) ⟨(x : ↥S), x.2⟩).2⟩
    squaring_smul := fun r x ↦ Subtype.ext <| Subtype.ext <| by
      change (squaring (ℒ := ℒ) (r • ⟨(x : ↥S), x.2⟩) : L) =
        (r ^ 2) • (squaring (ℒ := ℒ) ⟨(x : ↥S), x.2⟩ : L)
      rw [coe_squaring_smul]
    squaring_add := fun x y ↦ Subtype.ext <| by
      change (squaring (ℒ := ℒ) (⟨(x : ↥S), x.2⟩ + ⟨(y : ↥S), y.2⟩) : L) =
        (squaring (ℒ := ℒ) ⟨(x : ↥S), x.2⟩ : L) + (squaring (ℒ := ℒ) ⟨(y : ↥S), y.2⟩ : L) +
          LieSuperalgebra.bracket ℒ ((x : ↥S) : L) ((y : ↥S) : L)
      exact coe_squaring_add ℒ _ _
    squaring_jacobi := fun x y ↦ Subtype.ext <|
      squaring_jacobi (R := R) (ℒ := ℒ) ⟨(x : ↥S), x.2⟩ (y : L) }

@[simp, grind =] theorem coe_subalgebraTwo_squaring {S : Submodule R L}
    (hS : IsGradedSubmodule ℒ S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, LieSuperalgebra.bracket ℒ x y ∈ S)
    (hsq : ∀ x : ↥(ℒ 1), (x : L) ∈ S → (squaring (ℒ := ℒ) x : L) ∈ S)
    (x : ↥(subGrading ℒ S 1)) :
    (((subalgebraTwo ℒ hS hbr hsq).squaring x : ↥(subGrading ℒ S 0)) : L) =
      (squaring (ℒ := ℒ) ⟨(x : ↥S), x.2⟩ : L) := rfl

/-- One-step characteristic-`2` derived submodule `[S, S] + span {s(x) | x ∈ S ∩ ℒ 1}`. -/
def derivedStep (S : Submodule R L) : Submodule R L :=
  Submodule.span R {z | ∃ x ∈ S, ∃ y ∈ S, LieSuperalgebra.bracket ℒ x y = z} ⊔
    Submodule.span R {z | ∃ (x : ↥(ℒ 1)), (x : L) ∈ S ∧ (squaring (ℒ := ℒ) x : L) = z}

/-- The derived series `ℒ^(0) = ⊤`, `ℒ^(i+1) = [ℒ^(i), ℒ^(i)] + span (s(ℒ^(i) ∩ ℒ 1))` of a
characteristic-`2` Lie superalgebra. -/
def derivedSeriesTwo : ℕ → Submodule R L
  | 0 => ⊤
  | n + 1 => derivedStep ℒ (derivedSeriesTwo n)

@[simp, grind =] theorem derivedSeriesTwo_zero : derivedSeriesTwo ℒ 0 = ⊤ := rfl

@[simp, grind =] theorem derivedSeriesTwo_succ (n : ℕ) :
    derivedSeriesTwo ℒ (n + 1) = derivedStep ℒ (derivedSeriesTwo ℒ n) := rfl

/-- Applying `derivedStep` to a graded submodule yields a graded submodule. -/
theorem isGradedSubmodule_derivedStep {S : Submodule R L} (hS : IsGradedSubmodule ℒ S) :
    IsGradedSubmodule ℒ (derivedStep ℒ S) := by
  intro i
  change derivedStep ℒ S ≤ (derivedStep ℒ S).comap (proj ℒ i)
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro w ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have hhom {p q : ZMod 2} {a b : L} (haS : a ∈ S) (hbS : b ∈ S) (ha : a ∈ ℒ p) (hb : b ∈ ℒ q) :
        proj ℒ i (LieSuperalgebra.bracket ℒ a b) ∈ derivedStep ℒ S := by
      by_cases h : p + q = i
      · rw [proj_of_mem_same ℒ (h ▸ LieSuperalgebra.bracket_mem_grading ha hb)]
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, haS, b, hbS, rfl⟩)
      · rw [proj_of_mem_ne ℒ (LieSuperalgebra.bracket_mem_grading ha hb) h]; exact zero_mem _
    change proj ℒ i (LieSuperalgebra.bracket ℒ x y) ∈ derivedStep ℒ S
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_) <;>
      exact hhom (hS _ x hx) (hS _ y hy) (proj_mem ℒ _ _) (proj_mem ℒ _ _)
  · rintro w ⟨x, hxS, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_of_mem_same ℒ (squaring (ℒ := ℒ) x).2]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, hxS, rfl⟩)
    · rw [proj_of_mem_ne ℒ (squaring (ℒ := ℒ) x).2 (by decide)]; exact zero_mem _

/-- Every term `derivedSeriesTwo ℒ n` in the derived series is a graded submodule. -/
theorem isGradedSubmodule_derivedSeriesTwo (n : ℕ) :
    IsGradedSubmodule ℒ (derivedSeriesTwo ℒ n) := by
  induction n with
  | zero => intro _ _ _; trivial
  | succ n ih => exact isGradedSubmodule_derivedStep ℒ ih

/-- The special center `z_s(ℒ, B) := z(ℒ) ∩ s(ℒ 1)⊥` of a Lie superalgebra equipped with a
bilinear form `B`. -/
def specialCenterSubmodule (B : LinearMap.BilinForm R L) : Submodule R L :=
  LieSuperalgebra.centerSubmodule ℒ ⊓
    { carrier := {x : L | ∀ y : ↥(ℒ 1), B x (squaring (ℒ := ℒ) y : L) = 0}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun hx₁ hx₂ y ↦ by simp [hx₁ y, hx₂ y]
      smul_mem' := fun r _ hx y ↦ by simp [hx y] }

@[simp, grind =] theorem mem_specialCenterSubmodule_iff {B : LinearMap.BilinForm R L} {x : L} :
    x ∈ specialCenterSubmodule ℒ B ↔
      (∀ y : L, LieSuperalgebra.bracket ℒ x y = 0) ∧
        (∀ y : ↥(ℒ 1), B x (squaring (ℒ := ℒ) y : L) = 0) :=
  ⟨fun ⟨hc, hs⟩ ↦ ⟨(LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hc, hs⟩,
   fun ⟨hc, hs⟩ ↦ ⟨(LieSuperalgebra.mem_centerSubmodule_iff ℒ).mpr hc, hs⟩⟩

/-- The special center is a graded submodule of `(L, ℒ)` when `B` pairs `ℒ 1` and `ℒ 0` to `0`
(in particular for any even form `B`). -/
theorem isGradedSubmodule_specialCenterSubmodule (B : LinearMap.BilinForm R L)
    (hB : ∀ x ∈ ℒ 1, ∀ y ∈ ℒ 0, B x y = 0) :
    IsGradedSubmodule ℒ (specialCenterSubmodule ℒ B) := by
  intro i x hx
  refine ⟨LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ i x hx.1, fun y ↦ ?_⟩
  rcases eq_zero_or_eq_one i with rfl | rfl
  · have hsum : B (proj ℒ 0 x) (squaring (ℒ := ℒ) y : L) +
        B (proj ℒ 1 x) (squaring (ℒ := ℒ) y : L) = 0 := by
      rw [← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one]; exact hx.2 y
    rwa [hB (proj ℒ 1 x) (proj_mem ℒ 1 x) _ (squaring (ℒ := ℒ) y).2, add_zero] at hsum
  · exact hB (proj ℒ 1 x) (proj_mem ℒ 1 x) _ (squaring (ℒ := ℒ) y).2

/-- The null-squaring cone `C(ℒ, B) = {x ∈ ℒ 1 | ∀ y ∈ ℒ 1, B (s x) (s y) = 0}`. -/
def coneSet (B : LinearMap.BilinForm R L) : Set L :=
  {x : L | ∃ hx : x ∈ ℒ 1,
    ∀ (y : ↥(ℒ 1)), B (squaring (ℒ := ℒ) ⟨x, hx⟩ : L) (squaring (ℒ := ℒ) y : L) = 0}

@[simp, grind =] theorem mem_coneSet_iff {B : LinearMap.BilinForm R L} {x : L} :
    x ∈ coneSet ℒ B ↔ ∃ hx : x ∈ ℒ 1,
      ∀ (y : ↥(ℒ 1)), B (squaring (ℒ := ℒ) ⟨x, hx⟩ : L) (squaring (ℒ := ℒ) y : L) = 0 :=
  Iff.rfl

/-- The null-squaring cone is invariant under scalar multiplication (`R • C ⊆ C`). -/
theorem smul_mem_coneSet {B : LinearMap.BilinForm R L} {x : L} (r : R)
    (hx : x ∈ coneSet ℒ B) : r • x ∈ coneSet ℒ B := by
  rcases hx with ⟨hx1, hxorth⟩
  refine ⟨Submodule.smul_mem _ r hx1, fun y ↦ ?_⟩
  have hr : (⟨r • x, Submodule.smul_mem _ r hx1⟩ : ↥(ℒ 1)) = r • ⟨x, hx1⟩ := rfl
  rw [hr, coe_squaring_smul, map_smul, LinearMap.smul_apply, hxorth y, smul_zero]

end SubalgebraAndSeries

/-! ### 3. Derivations and superderivations in characteristic two -/

section Derivations

variable {R L : Type*} [CommRing R] [CharP R 2] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebraTwo R ℒ]

/-- An (arbitrary, not necessarily homogeneous) `R`-linear endomorphism `D : L →ₗ[R] L` is a
derivation of a characteristic-`2` Lie superalgebra `(L, ℒ)` if it satisfies the Leibniz rule on
`ℒ 0 × L` and `D (s(x)) = [D x, x]` on `ℒ 1`. -/
def IsLieDerivationTwo (D : L →ₗ[R] L) : Prop :=
  (∀ ⦃x : L⦄, x ∈ ℒ 0 → ∀ y : L,
    D (LieSuperalgebra.bracket ℒ x y) =
      LieSuperalgebra.bracket ℒ (D x) y + LieSuperalgebra.bracket ℒ x (D y)) ∧
    (∀ x : ↥(ℒ 1), D (squaring (ℒ := ℒ) x : L) = LieSuperalgebra.bracket ℒ (D (x : L)) (x : L))

@[simp, grind =] theorem isLieDerivationTwo_iff {D : L →ₗ[R] L} :
    IsLieDerivationTwo ℒ D ↔
      (∀ (x : L), x ∈ ℒ 0 → ∀ y : L,
        D (LieSuperalgebra.bracket ℒ x y) =
          LieSuperalgebra.bracket ℒ (D x) y + LieSuperalgebra.bracket ℒ x (D y)) ∧
        (∀ x : ↥(ℒ 1),
          D (squaring (ℒ := ℒ) x : L) = LieSuperalgebra.bracket ℒ (D (x : L)) (x : L)) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨fun _ hx ↦ h1 hx, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun _ hx ↦ h1 _ hx, h2⟩⟩

/-- Polarizing the squaring derivation identity `D(s(x)) = [D x, x]` yields the bracket Leibniz
rule on `ℒ 1 × ℒ 1`. -/
theorem IsLieDerivationTwo.leibniz_mem_one {D : L →ₗ[R] L} (hD : IsLieDerivationTwo ℒ D)
    {x y : L} (hx : x ∈ ℒ 1) (hy : y ∈ ℒ 1) :
    D (LieSuperalgebra.bracket ℒ x y) =
      LieSuperalgebra.bracket ℒ (D x) y + LieSuperalgebra.bracket ℒ x (D y) := by
  have hxy := hD.2 (⟨x, hx⟩ + ⟨y, hy⟩)
  rw [Submodule.coe_add, coe_squaring_add, map_add, map_add, hD.2 ⟨x, hx⟩, hD.2 ⟨y, hy⟩] at hxy
  simp only [map_add, LinearMap.add_apply] at hxy
  have hdiag : (LieSuperalgebra.bracket ℒ (D x) x + LieSuperalgebra.bracket ℒ (D y) y) +
      (LieSuperalgebra.bracket ℒ (D x) x + LieSuperalgebra.bracket ℒ (D y) y) = 0 :=
    TauCeti.add_self_eq_zero_of_charTwo R _
  rw [bracket_symm ℒ (D y) x] at hxy
  calc D (LieSuperalgebra.bracket ℒ x y)
      = ((LieSuperalgebra.bracket ℒ (D x) x + LieSuperalgebra.bracket ℒ (D y) y +
            D (LieSuperalgebra.bracket ℒ x y)) +
          (LieSuperalgebra.bracket ℒ (D x) x + LieSuperalgebra.bracket ℒ (D y) y)) := by
        calc D (LieSuperalgebra.bracket ℒ x y)
            = ((LieSuperalgebra.bracket ℒ (D x) x + LieSuperalgebra.bracket ℒ (D y) y) +
                (LieSuperalgebra.bracket ℒ (D x) x + LieSuperalgebra.bracket ℒ (D y) y)) +
                D (LieSuperalgebra.bracket ℒ x y) := by rw [hdiag, zero_add]
          _ = _ := by abel
    _ = (LieSuperalgebra.bracket ℒ (D x) x + LieSuperalgebra.bracket ℒ x (D y) +
          (LieSuperalgebra.bracket ℒ (D x) y + LieSuperalgebra.bracket ℒ (D y) y)) +
        (LieSuperalgebra.bracket ℒ (D x) x + LieSuperalgebra.bracket ℒ (D y) y) := by rw [hxy]
    _ = LieSuperalgebra.bracket ℒ (D x) y + LieSuperalgebra.bracket ℒ x (D y) := by
        calc _ = ((LieSuperalgebra.bracket ℒ (D x) x + LieSuperalgebra.bracket ℒ (D y) y) +
                (LieSuperalgebra.bracket ℒ (D x) x + LieSuperalgebra.bracket ℒ (D y) y)) +
                (LieSuperalgebra.bracket ℒ (D x) y + LieSuperalgebra.bracket ℒ x (D y)) := by abel
          _ = _ := by rw [hdiag, zero_add]

/-- A derivation of a characteristic-`2` Lie superalgebra satisfies the Leibniz rule on all
elements `x, y : L` (including mixed/non-homogeneous ones). -/
theorem IsLieDerivationTwo.leibniz {D : L →ₗ[R] L} (hD : IsLieDerivationTwo ℒ D) (x y : L) :
    D (LieSuperalgebra.bracket ℒ x y) =
      LieSuperalgebra.bracket ℒ (D x) y + LieSuperalgebra.bracket ℒ x (D y) := by
  have hhom {z w : L} (hz : z ∈ ℒ 1) (hw : w ∈ ℒ 0) :
      D (LieSuperalgebra.bracket ℒ z w) =
        LieSuperalgebra.bracket ℒ (D z) w + LieSuperalgebra.bracket ℒ z (D w) := by
    rw [bracket_symm ℒ z w, hD.1 hw z, bracket_symm ℒ (D w) z, bracket_symm ℒ w (D z), add_comm]
  rw [← proj_zero_add_proj_one ℒ x]
  simp only [map_add, LinearMap.add_apply]
  rw [hD.1 (proj_mem ℒ 0 x) y, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add]
  rw [hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y),
    hD.leibniz_mem_one ℒ (proj_mem ℒ 1 x) (proj_mem ℒ 1 y)]
  abel

/-- Equivalence between `IsLieDerivationTwo` and global Leibniz + squaring derivation. -/
theorem isLieDerivationTwo_iff_leibniz {D : L →ₗ[R] L} :
    IsLieDerivationTwo ℒ D ↔
      (∀ x y : L, D (LieSuperalgebra.bracket ℒ x y) =
        LieSuperalgebra.bracket ℒ (D x) y + LieSuperalgebra.bracket ℒ x (D y)) ∧
      (∀ x : ↥(ℒ 1), D (squaring (ℒ := ℒ) x : L) = LieSuperalgebra.bracket ℒ (D (x : L)) (x : L)) :=
  ⟨fun h ↦ ⟨h.leibniz ℒ, h.2⟩, fun h ↦ ⟨fun _ _ ↦ h.1 _, h.2⟩⟩

/-- The zero endomorphism is a characteristic-`2` Lie derivation. -/
theorem isLieDerivationTwo_zero : IsLieDerivationTwo ℒ (0 : L →ₗ[R] L) :=
  ⟨fun _ _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- Sum of two characteristic-`2` Lie derivations. -/
theorem IsLieDerivationTwo.add {D₁ D₂ : L →ₗ[R] L} (h₁ : IsLieDerivationTwo ℒ D₁)
    (h₂ : IsLieDerivationTwo ℒ D₂) : IsLieDerivationTwo ℒ (D₁ + D₂) :=
  ⟨fun _ hx y ↦ by simp only [LinearMap.add_apply, h₁.1 hx y, h₂.1 hx y, map_add]; abel,
   fun x ↦ by simp only [LinearMap.add_apply, h₁.2 x, h₂.2 x, map_add]⟩

/-- Scalar multiple of a characteristic-`2` Lie derivation. -/
theorem IsLieDerivationTwo.smul {D : L →ₗ[R] L} (h : IsLieDerivationTwo ℒ D) (r : R) :
    IsLieDerivationTwo ℒ (r • D) :=
  ⟨fun _ hx y ↦ by simp only [LinearMap.smul_apply, h.1 hx y, map_smul, smul_add],
   fun x ↦ by simp only [LinearMap.smul_apply, h.2 x, map_smul]⟩

/-- Commutator `D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁` (in char 2, `D₁ ∘ₗ D₂ + D₂ ∘ₗ D₁`) of two derivations is a
derivation. -/
theorem IsLieDerivationTwo.commutator {D₁ D₂ : L →ₗ[R] L}
    (h₁ : IsLieDerivationTwo ℒ D₁) (h₂ : IsLieDerivationTwo ℒ D₂) :
    IsLieDerivationTwo ℒ (D₁.comp D₂ - D₂.comp D₁) := by
  rw [isLieDerivationTwo_iff_leibniz]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    rw [sub_eq_add_charTwo R, sub_eq_add_charTwo R, sub_eq_add_charTwo R, h₂.leibniz ℒ x y,
      map_add, h₁.leibniz ℒ (D₂ x) y, h₁.leibniz ℒ x (D₂ y), h₁.leibniz ℒ x y, map_add,
      h₂.leibniz ℒ (D₁ x) y, h₂.leibniz ℒ x (D₁ y)]
    simp only [map_add, LinearMap.add_apply]
    have hd1 := TauCeti.add_self_eq_zero_of_charTwo R (LieSuperalgebra.bracket ℒ (D₁ x) (D₂ y))
    have hd2 := TauCeti.add_self_eq_zero_of_charTwo R (LieSuperalgebra.bracket ℒ (D₂ x) (D₁ y))
    calc _ = (LieSuperalgebra.bracket ℒ (D₁ x) (D₂ y) +
            LieSuperalgebra.bracket ℒ (D₁ x) (D₂ y)) +
          (LieSuperalgebra.bracket ℒ (D₂ x) (D₁ y) +
            LieSuperalgebra.bracket ℒ (D₂ x) (D₁ y)) +
          ((LieSuperalgebra.bracket ℒ (D₁ (D₂ x)) y + LieSuperalgebra.bracket ℒ (D₂ (D₁ x)) y) +
            (LieSuperalgebra.bracket ℒ x (D₁ (D₂ y)) +
              LieSuperalgebra.bracket ℒ x (D₂ (D₁ y)))) := by abel
      _ = _ := by rw [hd1, hd2, zero_add, zero_add]
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    rw [sub_eq_add_charTwo R, sub_eq_add_charTwo R, h₂.2 x, h₁.leibniz ℒ (D₂ (x : L)) (x : L),
      h₁.2 x, h₂.leibniz ℒ (D₁ (x : L)) (x : L)]
    simp only [map_add, LinearMap.add_apply]
    have hd : LieSuperalgebra.bracket ℒ (D₂ (x : L)) (D₁ (x : L)) +
        LieSuperalgebra.bracket ℒ (D₁ (x : L)) (D₂ (x : L)) = 0 := by
      rw [bracket_symm ℒ (D₁ (x : L)) (D₂ (x : L))]; exact TauCeti.add_self_eq_zero_of_charTwo R _
    calc _ = (LieSuperalgebra.bracket ℒ (D₂ (x : L)) (D₁ (x : L)) +
            LieSuperalgebra.bracket ℒ (D₁ (x : L)) (D₂ (x : L))) +
          (LieSuperalgebra.bracket ℒ (D₁ (D₂ (x : L))) (x : L) +
            LieSuperalgebra.bracket ℒ (D₂ (D₁ (x : L))) (x : L)) := by abel
      _ = _ := by rw [hd, zero_add]

/-- For every `x : L` (even or odd!), `ad_x = bracket ℒ x` is an `IsLieDerivationTwo`. -/
theorem isLieDerivationTwo_bracket (x : L) :
    IsLieDerivationTwo ℒ (LieSuperalgebra.bracket ℒ x) := by
  refine ⟨fun _ _ y ↦ bracket_jacobi_ungraded ℒ x _ y, fun z ↦ ?_⟩
  rw [bracket_symm ℒ x (squaring (ℒ := ℒ) z : L), squaring_jacobi (R := R) (ℒ := ℒ) z x,
    bracket_symm ℒ x (z : L), bracket_symm ℒ (z : L)]

/-- Homogeneous Lie superderivations of degree `d` in characteristic `2`. -/
def IsLieSuperderivationTwo (d : ZMod 2) (D : L →ₗ[R] L) : Prop :=
  TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ IsLieDerivationTwo ℒ D

@[simp, grind =] theorem isLieSuperderivationTwo_iff {d : ZMod 2} {D : L →ₗ[R] L} :
    IsLieSuperderivationTwo ℒ d D ↔
      TauCeti.LinearMap.IsHomogeneous D ℒ ℒ d ∧ IsLieDerivationTwo ℒ D := Iff.rfl

/-- Every homogeneous characteristic-`2` superderivation is a graded bracket superderivation. -/
theorem IsLieSuperderivationTwo.isLieSuperderivation {d : ZMod 2} {D : L →ₗ[R] L}
    (hD : IsLieSuperderivationTwo ℒ d D) : LieSuperalgebra.IsLieSuperderivation ℒ d D :=
  ⟨hD.1, fun _ _ _ y ↦ by rw [units_smul_charTwo R]; exact hD.2.leibniz ℒ _ y⟩

/-- The `R`-submodule `Der(ℒ)` of all derivations of `(L, ℒ)`. -/
def lieDerivationTwoSubmodule : Submodule R (L →ₗ[R] L) where
  carrier := {D | IsLieDerivationTwo ℒ D}
  zero_mem' := isLieDerivationTwo_zero ℒ
  add_mem' h₁ h₂ := h₁.add ℒ h₂
  smul_mem' r _ h := h.smul ℒ r

@[simp, grind =] theorem mem_lieDerivationTwoSubmodule_iff {D : L →ₗ[R] L} :
    D ∈ lieDerivationTwoSubmodule ℒ ↔ IsLieDerivationTwo ℒ D := Iff.rfl

/-- The `R`-submodule `Der(ℒ)_d` of degree-`d` derivations of `(L, ℒ)`. -/
def homogLieDerivationTwoSubmodule (d : ZMod 2) : Submodule R (L →ₗ[R] L) where
  carrier := {D | IsLieSuperderivationTwo ℒ d D}
  zero_mem' := ⟨TauCeti.LinearMap.isHomogeneous_zero ℒ ℒ d, isLieDerivationTwo_zero ℒ⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, h₁.2.add ℒ h₂.2⟩
  smul_mem' r _ h := ⟨h.1.smul r, h.2.smul ℒ r⟩

@[simp, grind =] theorem mem_homogLieDerivationTwoSubmodule_iff {d : ZMod 2} {D : L →ₗ[R] L} :
    D ∈ homogLieDerivationTwoSubmodule ℒ d ↔ IsLieSuperderivationTwo ℒ d D := Iff.rfl

end Derivations

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

variable (R : Type*) [CommRing R]

/-- The Heisenberg-type superbracket on `R × (R × R)` (`(0 | 2)`-graded). -/
def heiBracket : (R × R × R) →ₗ[R] (R × R × R) →ₗ[R] (R × R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.2.1 * y.2.2 + x.2.2 * y.2.1, (0, 0)))
    (fun _ _ _ ↦ Prod.ext (by simp; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_eq_mul]; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_eq_mul]; ring) (by simp))

@[simp, grind =] theorem heiBracket_apply (x y : R × R × R) :
    heiBracket R x y = (x.2.1 * y.2.2 + x.2.2 * y.2.1, (0, 0)) := rfl

/-- Positive non-degenerate `LieSuperalgebraTwo` on `R × (R × R)` over any `[CharP R 2]` ring. -/
@[instance_reducible] def heiLieSuperalgebraTwo [CharP R 2] :
    LieSuperalgebraTwo R (prodGrading R R (R × R)) :=
  mkOfDecomp (prodGrading R R (R × R)) (heiBracket R)
    (fun {i j x y} hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · simp [(mem_prodGrading_zero_iff R R (R × R)).mp hx]
      · simp [(mem_prodGrading_zero_iff R R (R × R)).mp hx]
      · simp [(mem_prodGrading_zero_iff R R (R × R)).mp hy]
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]; rfl)
    (fun {x} hx ↦ by simp [(mem_prodGrading_zero_iff R R (R × R)).mp hx])
    (fun {x y} hx _ ↦ by simp [(mem_prodGrading_zero_iff R R (R × R)).mp hx])
    (fun {x _ _} hx _ _ ↦ by simp [(mem_prodGrading_zero_iff R R (R × R)).mp hx])
    (fun {x _ _} hx _ _ ↦ by simp [(mem_prodGrading_zero_iff R R (R × R)).mp hx])
    (fun x ↦ ⟨(x.1.2.1 * x.1.2.2, (0, 0)), (mem_prodGrading_zero_iff R R (R × R)).mpr rfl⟩)
    (fun r x ↦ Subtype.ext <| Prod.ext (by simp [sq]; ring) (by simp))
    (fun x y ↦ Prod.ext (by simp; ring) (by simp))
    (fun _ y ↦ Prod.ext (by simp) (by simp))

@[simp, grind =] theorem heiLieSuperalgebraTwo_bracket [CharP R 2] (x y : R × R × R) :
    (heiLieSuperalgebraTwo R).toLieSuperalgebra.bracket x y = heiBracket R x y := rfl

@[simp, grind =] theorem coe_heiLieSuperalgebraTwo_squaring [CharP R 2]
    (x : ↥(prodGrading R R (R × R) 1)) :
    ((heiLieSuperalgebraTwo R).squaring x : R × R × R) =
      (x.1.2.1 * x.1.2.2, (0, 0)) := rfl

/-- Over a nontrivial characteristic-`2` ring, `heiLieSuperalgebraTwo R` has nonzero bracket and
nonzero squaring. -/
theorem heiLieSuperalgebraTwo_nontrivial [CharP R 2] [Nontrivial R] :
    let _ := heiLieSuperalgebraTwo R
    LieSuperalgebra.bracket (prodGrading R R (R × R)) (0, (1, 0)) (0, (0, 1)) ≠ 0 ∧
      (squaring (ℒ := prodGrading R R (R × R))
        ⟨(0, (1, 1)), (mem_prodGrading_one_iff R R (R × R)).mpr rfl⟩ : R × R × R) ≠ 0 := by
  let _ := heiLieSuperalgebraTwo R
  refine ⟨fun h ↦ (one_ne_zero : (1 : R) ≠ 0) (by simpa using congrArg Prod.fst h),
    fun h ↦ (one_ne_zero : (1 : R) ≠ 0) (by simpa using congrArg Prod.fst h)⟩

/-- Endomorphism `(z, (a, b)) ↦ (0, (0, a))` separating graded bracket derivations from
`IsLieDerivationTwo`. -/
def heiShiftEnd : (R × R × R) →ₗ[R] (R × R × R) where
  toFun x := (0, (0, x.2.1))
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem heiShiftEnd_apply (x : R × R × R) : heiShiftEnd R x = (0, (0, x.2.1)) :=
  rfl

/-- Over a nontrivial characteristic-`2` ring, `heiShiftEnd R` is an even `IsLieSuperderivation`
of `heiLieSuperalgebraTwo R` that fails the squaring derivation identity and hence is not an
`IsLieDerivationTwo`. -/
theorem isLieSuperderivation_and_not_isLieDerivationTwo [CharP R 2] [Nontrivial R] :
    let _ := heiLieSuperalgebraTwo R
    LieSuperalgebra.IsLieSuperderivation (prodGrading R R (R × R)) 0 (heiShiftEnd R) ∧
      ¬ IsLieDerivationTwo (prodGrading R R (R × R)) (heiShiftEnd R) := by
  let _ := heiLieSuperalgebraTwo R
  refine ⟨⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_, fun _ x _ y ↦ ?_⟩, fun h ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [mem_prodGrading_zero_iff] at hx
      rw [add_zero, heiShiftEnd_apply, mem_prodGrading_zero_iff, Prod.ext_iff]
      simp [congrArg Prod.fst hx]
    · rw [add_zero, heiShiftEnd_apply, mem_prodGrading_one_iff]
  · rw [units_smul_charTwo R]
    change heiShiftEnd R ((heiLieSuperalgebraTwo R).toLieSuperalgebra.bracket x y) =
      (heiLieSuperalgebraTwo R).toLieSuperalgebra.bracket (heiShiftEnd R x) y +
        (heiLieSuperalgebraTwo R).toLieSuperalgebra.bracket x (heiShiftEnd R y)
    rw [heiLieSuperalgebraTwo_bracket, heiLieSuperalgebraTwo_bracket, heiLieSuperalgebraTwo_bracket]
    apply Prod.ext
    · simp only [heiShiftEnd_apply, heiBracket_apply, Prod.fst_add, mul_zero, zero_mul, zero_add,
        add_zero]
      exact (TauCeti.add_self_eq_zero_of_charTwo R (x.2.1 * y.2.1)).symm
    · simp
  · have h2 := h.2 ⟨(0, (1, 0)), (mem_prodGrading_one_iff R R (R × R)).mpr rfl⟩
    change heiShiftEnd R ((heiLieSuperalgebraTwo R).squaring
        ⟨(0, (1, 0)), (mem_prodGrading_one_iff R R (R × R)).mpr rfl⟩ : R × R × R) =
      (heiLieSuperalgebraTwo R).toLieSuperalgebra.bracket
        (heiShiftEnd R (0, (1, 0))) (0, (1, 0)) at h2
    have hfst := congrArg Prod.fst h2
    simp only [coe_heiLieSuperalgebraTwo_squaring, mul_zero, heiShiftEnd_apply,
      heiLieSuperalgebraTwo_bracket, heiBracket_apply, mul_one, zero_add] at hfst
    exact (one_ne_zero : (1 : R) ≠ 0) hfst.symm

end Witnesses

end LieSuperalgebraTwo
