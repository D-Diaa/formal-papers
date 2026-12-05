module

public import PaperLib.Algebra.NonAssociative.BiHomAlgebra.LieLeibnizPoisson
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Multiplicative BiHom-Lie Algebras

Foundational theory of multiplicative BiHom-Lie algebras over an arbitrary commutative ring `R`,
built directly on the canonical `PaperLib.BiHomModule`, `PaperLib.BiHomAlgebra`,
`PaperLib.BiHomAlgebra.IsMultiplicative`, `PaperLib.BiHomAlgebra.IsRegular`,
`PaperLib.BiHomAlgebraHom`, and `PaperLib.BiHomAlgebraEquiv` carriers from
`PaperLib.Algebra.NonAssociative.BiHomAlgebra.Basic`, with canonical bridges to
`PaperLib.BiHomLieAlgebra` from `PaperLib.Algebra.NonAssociative.BiHomAlgebra.LieLeibnizPoisson`:

1. **Multiplicative BiHom-Lie algebras (`PaperLib.BiHomAlgebra.IsBiHomLieAlgebra`)**:
   the `Prop` mixin extending `PaperLib.BiHomAlgebra.IsMultiplicative` with BiHom-skew-symmetry
   $[\beta x, \alpha y] = -[\beta y, \alpha x]$ and the BiHom-Jacobi identity
   $\sum_{\mathrm{cyc}} [\beta^2 x, [\beta y, \alpha z]] = 0$, together with canonical bridges
   `PaperLib.BiHomAlgebra.toBiHomLieAlgebra` and `PaperLib.BiHomLieAlgebra.toBiHomAlgebra`.
2. **Regularity, BiHom-ideals, and simplicity**:
   `PaperLib.BiHomAlgebra.equivLeft` and `PaperLib.BiHomAlgebra.equivRight` for regular
   BiHom-algebras, `PaperLib.BiHomAlgebra.BiHomIdeal`, `PaperLib.BiHomAlgebra.IsSimple`
   (nontrivial, non-abelian, no proper nonzero BiHom-ideals), and
   `PaperLib.BiHomAlgebra.kerLeftIdeal` / `PaperLib.BiHomAlgebra.kerRightIdeal`.
3. **Isomorphism invariants**:
   transport of `IsBiHomLieAlgebra`, `IsRegular`, and `IsSimple` along `PaperLib.BiHomAlgebraEquiv`,
   and invariance of the joint fixed-point subspace $\ker(\alpha - \mathrm{id}) \cap
   \ker(\beta - \mathrm{id})$.
4. **Yau twisting and untwisting**:
   `PaperLib.BiHomAlgebra.ofLieAlgebra` (untwisted Lie algebra),
   `PaperLib.BiHomAlgebra.yauTwistLie` (Yau twist of an ordinary Lie algebra along commuting Lie
   endomorphisms $\alpha, \beta$ via $[x, y]_{\alpha,\beta} = \llbracket \alpha x, \beta y
   \rrbracket$), and the untwisted Lie algebra `PaperLib.BiHomAlgebra.toLieRing` /
   `PaperLib.BiHomAlgebra.toLieAlgebra` of a regular BiHom-Lie algebra defined by
   $\llbracket u, v \rrbracket = [\alpha^{-1} u, \beta^{-1} v]$, with equivalence of simplicity
   under perfection.

## Main declarations

- `PaperLib.BiHomAlgebra.zero`, `PaperLib.BiHomAlgebra.jacobi`,
  `PaperLib.BiHomAlgebra.IsBiHomLieAlgebra`, `PaperLib.BiHomAlgebra.isBiHomLieAlgebra_iff`: zero
  BiHom-algebra, BiHom-Jacobiator, and BiHom-Lie mixin.
- `PaperLib.BiHomAlgebra.toBiHomLieAlgebra`, `PaperLib.BiHomLieAlgebra.toBiHomAlgebra`: canonical
  bridges between `PaperLib.BiHomAlgebra` + `IsBiHomLieAlgebra` and `PaperLib.BiHomLieAlgebra`.
- `PaperLib.BiHomAlgebra.equivLeft`, `PaperLib.BiHomAlgebra.equivRight`,
  `PaperLib.BiHomAlgebra.BiHomIdeal`, `PaperLib.BiHomAlgebra.IsSimple`,
  `PaperLib.BiHomAlgebra.isSimple_iff`, `PaperLib.BiHomAlgebra.IsSimple.isRegular_of_ne_zero`:
  regularity equivalences, BiHom-ideals, and simplicity.
- `PaperLib.BiHomAlgebra.ofLieAlgebra`, `PaperLib.BiHomAlgebra.yauTwistLie`,
  `PaperLib.BiHomAlgebra.isBiHomLieAlgebra_yauTwistLie`, `PaperLib.BiHomAlgebra.toLieAlgebra`,
  `PaperLib.BiHomAlgebra.IsSimple.liePerfect_toLieAlgebra`: Yau twisting and untwisting between
  ordinary Lie algebras and regular multiplicative BiHom-Lie algebras.
- `PaperLib.BiHomAlgebra.fixedSubmodule`, `PaperLib.BiHomAlgebraEquiv.map_fixedSubmodule`:
  isomorphism invariance of $\ker(\alpha - \mathrm{id}) \cap \ker(\beta - \mathrm{id})$.
-/

@[expose] public section

namespace PaperLib

universe u v w

/-! ### 1. Zero BiHom-Algebra, BiHom-Jacobiator, and Multiplicative BiHom-Lie Mixin -/

namespace BiHomAlgebra

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

variable (R L) in
/-- The zero BiHom-algebra on `L` with identity twists and zero multiplication. -/
def zero : BiHomAlgebra R L where
  leftTwist := LinearMap.id
  rightTwist := LinearMap.id
  comm_twist' _ := rfl
  mul := 0

/-- Definitional unfolding of `BiHomAlgebra.zero`. -/
theorem zero_def :
    BiHomAlgebra.zero R L = ⟨⟨LinearMap.id, LinearMap.id, fun _ ↦ rfl⟩, 0⟩ := rfl

@[simp, grind =]
theorem zero_mul_apply (x y : L) : (BiHomAlgebra.zero R L).mul x y = 0 := rfl

/-- The *BiHom-Jacobi expression* of a BiHom-algebra `B`:
`[β²(x), [β(y), α(z)]] + [β²(y), [β(z), α(x)]] + [β²(z), [β(x), α(y)]]`. -/
def jacobi (B : BiHomAlgebra R L) (x y z : L) : L :=
  B.mul (B.rightTwist (B.rightTwist x))
    (B.mul (B.rightTwist y) (B.leftTwist z)) +
    B.mul (B.rightTwist (B.rightTwist y))
      (B.mul (B.rightTwist z) (B.leftTwist x)) +
    B.mul (B.rightTwist (B.rightTwist z))
      (B.mul (B.rightTwist x) (B.leftTwist y))

/-- Definitional unfolding of `BiHomAlgebra.jacobi`. -/
theorem jacobi_def (B : BiHomAlgebra R L) (x y z : L) :
    B.jacobi x y z =
      B.mul (B.rightTwist (B.rightTwist x))
        (B.mul (B.rightTwist y) (B.leftTwist z)) +
        B.mul (B.rightTwist (B.rightTwist y))
          (B.mul (B.rightTwist z) (B.leftTwist x)) +
        B.mul (B.rightTwist (B.rightTwist z))
          (B.mul (B.rightTwist x) (B.leftTwist y)) :=
  rfl

theorem jacobi_zero (x y z : L) : (BiHomAlgebra.zero R L).jacobi x y z = 0 := by
  simp [jacobi_def]

theorem jacobi_cycle (B : BiHomAlgebra R L) (x y z : L) :
    B.jacobi x y z = B.jacobi y z x := by
  simp only [jacobi_def]
  ac_rfl

/-! ### 2. Multiplicative BiHom-Lie Algebras and Regularity -/

/-- Typeclass asserting that `(B : BiHomAlgebra R L)` is a *multiplicative BiHom-Lie algebra*:
`α` and `β` preserve the bracket (`IsMultiplicative`), `[β x, α y] = -[β y, α x]`, and the
BiHom-Jacobi identity `jacobi x y z = 0` holds for all `x, y, z`. Commutativity `α ∘ β = β ∘ α`
is already built into `BiHomAlgebra`. -/
class IsBiHomLieAlgebra (B : BiHomAlgebra R L) : Prop extends B.IsMultiplicative where
  /-- BiHom-skew-symmetry: `[β(x), α(y)] = -[β(y), α(x)]`. -/
  bihom_skew : ∀ x y : L,
    B.mul (B.rightTwist x) (B.leftTwist y) = -B.mul (B.rightTwist y) (B.leftTwist x)
  /-- BiHom-Jacobi identity. -/
  bihom_jacobi : ∀ x y z : L, B.jacobi x y z = 0

/-- Characterization of `IsBiHomLieAlgebra`. -/
@[simp, grind =]
theorem isBiHomLieAlgebra_iff (B : BiHomAlgebra R L) :
    B.IsBiHomLieAlgebra ↔
      (∀ x y : L, B.leftTwist (B.mul x y) = B.mul (B.leftTwist x) (B.leftTwist y)) ∧
      (∀ x y : L, B.rightTwist (B.mul x y) = B.mul (B.rightTwist x) (B.rightTwist y)) ∧
      (∀ x y : L,
        B.mul (B.rightTwist x) (B.leftTwist y) =
          -B.mul (B.rightTwist y) (B.leftTwist x)) ∧
      (∀ x y z : L, B.jacobi x y z = 0) :=
  ⟨fun h ↦ ⟨h.map_mul_left, h.map_mul_right, h.bihom_skew, h.bihom_jacobi⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦
      { map_mul_left := h1, map_mul_right := h2, bihom_skew := h3, bihom_jacobi := h4 }⟩

section BasicProps

variable (B : BiHomAlgebra R L) [B.IsBiHomLieAlgebra]

theorem mul_rightTwist_leftTwist (x y : L) :
    B.mul (B.rightTwist x) (B.leftTwist y) = -B.mul (B.rightTwist y) (B.leftTwist x) :=
  IsBiHomLieAlgebra.bihom_skew x y

theorem rightTwist_leftTwist_add_swap (x y : L) :
    B.mul (B.rightTwist x) (B.leftTwist y) +
      B.mul (B.rightTwist y) (B.leftTwist x) = 0 := by
  rw [mul_rightTwist_leftTwist, neg_add_cancel]

@[simp]
theorem jacobi_eq_zero (x y z : L) : B.jacobi x y z = 0 :=
  IsBiHomLieAlgebra.bihom_jacobi x y z

theorem jacobi_eq_zero_expanded (x y z : L) :
    B.mul (B.rightTwist (B.rightTwist x))
      (B.mul (B.rightTwist y) (B.leftTwist z)) +
      B.mul (B.rightTwist (B.rightTwist y))
        (B.mul (B.rightTwist z) (B.leftTwist x)) +
      B.mul (B.rightTwist (B.rightTwist z))
        (B.mul (B.rightTwist x) (B.leftTwist y)) = 0 :=
  B.jacobi_eq_zero x y z

/-- Canonical conversion from a `BiHomAlgebra` satisfying `IsBiHomLieAlgebra` to the bundled
`BiHomLieAlgebra` carrier from `PaperLib.Algebra.NonAssociative.BiHomAlgebra.LieLeibnizPoisson`. -/
def toBiHomLieAlgebra : BiHomLieAlgebra R L where
  toBiHomModule := B.toBiHomModule
  bracket := B.mul
  map_bracket_left' := IsMultiplicative.map_mul_left
  map_bracket_right' := IsMultiplicative.map_mul_right
  skew' := IsBiHomLieAlgebra.bihom_skew
  jacobi' x y z := by
    simpa only [BiHomModule.rightTwistPow_succ_apply, BiHomModule.rightTwistPow_zero,
      LinearMap.id_apply] using B.jacobi_eq_zero_expanded x y z

@[simp, grind =]
theorem toBiHomLieAlgebra_leftTwist (x : L) :
    B.toBiHomLieAlgebra.leftTwist x = B.leftTwist x := rfl

@[simp, grind =]
theorem toBiHomLieAlgebra_rightTwist (x : L) :
    B.toBiHomLieAlgebra.rightTwist x = B.rightTwist x := rfl

@[simp, grind =]
theorem toBiHomLieAlgebra_bracket (x y : L) :
    B.toBiHomLieAlgebra.bracket x y = B.mul x y := rfl

end BasicProps

instance instIsBiHomLieAlgebraZero : (BiHomAlgebra.zero R L).IsBiHomLieAlgebra where
  map_mul_left _ _ := by simp
  map_mul_right _ _ := by simp
  bihom_skew _ _ := by simp
  bihom_jacobi _ _ _ := jacobi_zero _ _ _

instance instIsRegularZero : (BiHomAlgebra.zero R L).IsRegular where
  map_mul_left _ _ := by simp
  map_mul_right _ _ := by simp
  bijective_leftTwist := Function.bijective_id
  bijective_rightTwist := Function.bijective_id

section Regular

variable (B : BiHomAlgebra R L) [hReg : B.IsRegular]

/-- Linear equivalence $\alpha : L \simeq_R L$ of a regular BiHom-algebra. -/
noncomputable def equivLeft : L ≃ₗ[R] L :=
  LinearEquiv.ofBijective B.leftTwist hReg.bijective_leftTwist

/-- Linear equivalence $\beta : L \simeq_R L$ of a regular BiHom-algebra. -/
noncomputable def equivRight : L ≃ₗ[R] L :=
  LinearEquiv.ofBijective B.rightTwist hReg.bijective_rightTwist

@[simp, grind =]
theorem equivLeft_apply (x : L) : B.equivLeft x = B.leftTwist x := rfl

@[simp, grind =]
theorem equivRight_apply (x : L) : B.equivRight x = B.rightTwist x := rfl

@[simp, grind =]
theorem leftTwist_equivLeft_symm (x : L) : B.leftTwist (B.equivLeft.symm x) = x :=
  B.equivLeft.apply_symm_apply x

@[simp, grind =]
theorem equivLeft_symm_leftTwist (x : L) : B.equivLeft.symm (B.leftTwist x) = x :=
  B.equivLeft.symm_apply_apply x

@[simp, grind =]
theorem rightTwist_equivRight_symm (x : L) : B.rightTwist (B.equivRight.symm x) = x :=
  B.equivRight.apply_symm_apply x

@[simp, grind =]
theorem equivRight_symm_rightTwist (x : L) : B.equivRight.symm (B.rightTwist x) = x :=
  B.equivRight.symm_apply_apply x

theorem equivLeft_symm_comp_equivRight_symm (x : L) :
    B.equivLeft.symm (B.equivRight.symm x) = B.equivRight.symm (B.equivLeft.symm x) := by
  apply B.equivLeft.injective
  apply B.equivRight.injective
  calc
    B.equivRight (B.equivLeft (B.equivLeft.symm (B.equivRight.symm x)))
      = B.equivRight (B.equivRight.symm x) := by rw [B.equivLeft.apply_symm_apply]
    _ = x := B.equivRight.apply_symm_apply x
    _ = B.leftTwist (B.equivLeft.symm x) := (B.leftTwist_equivLeft_symm _).symm
    _ = B.leftTwist (B.rightTwist (B.equivRight.symm (B.equivLeft.symm x))) := by
        rw [B.rightTwist_equivRight_symm]
    _ = B.rightTwist (B.leftTwist (B.equivRight.symm (B.equivLeft.symm x))) :=
        B.comm_twist _

theorem equivLeft_symm_mul (x y : L) :
    B.equivLeft.symm (B.mul x y) = B.mul (B.equivLeft.symm x) (B.equivLeft.symm y) := by
  apply B.equivLeft.injective
  simp only [equivLeft_apply, leftTwist_equivLeft_symm, IsMultiplicative.leftTwist_mul]

theorem equivRight_symm_mul (x y : L) :
    B.equivRight.symm (B.mul x y) = B.mul (B.equivRight.symm x) (B.equivRight.symm y) := by
  apply B.equivRight.injective
  simp only [equivRight_apply, rightTwist_equivRight_symm, IsMultiplicative.rightTwist_mul]

theorem equivLeft_symm_rightTwist (x : L) :
    B.equivLeft.symm (B.rightTwist x) = B.rightTwist (B.equivLeft.symm x) := by
  apply B.equivLeft.injective
  simp only [equivLeft_apply, leftTwist_equivLeft_symm, B.comm_twist]

theorem equivRight_symm_leftTwist (x : L) :
    B.equivRight.symm (B.leftTwist x) = B.leftTwist (B.equivRight.symm x) := by
  apply B.equivRight.injective
  simp only [equivRight_apply, rightTwist_equivRight_symm, ← B.comm_twist]

end Regular

/-! ### 3. BiHom-Ideals and Simplicity -/

/-- A *BiHom-ideal* of a BiHom-algebra `B` is an `R`-submodule `I ≤ L` invariant under both
twists `leftTwist` ($\alpha$) and `rightTwist` ($\beta$) and closed under two-sided bracketing
`[I, L] ⊆ I` and `[L, I] ⊆ I`. -/
structure BiHomIdeal (B : BiHomAlgebra R L) where
  /-- The underlying `R`-submodule. -/
  toSubmodule : Submodule R L
  /-- Closure under $\alpha$. -/
  leftTwist_mem' : ∀ ⦃x⦄, x ∈ toSubmodule → B.leftTwist x ∈ toSubmodule
  /-- Closure under $\beta$. -/
  rightTwist_mem' : ∀ ⦃x⦄, x ∈ toSubmodule → B.rightTwist x ∈ toSubmodule
  /-- Left bracket closure `[L, I] ⊆ I`. -/
  mul_mem_left' : ∀ ⦃x y⦄, y ∈ toSubmodule → B.mul x y ∈ toSubmodule
  /-- Right bracket closure `[I, L] ⊆ I`. -/
  mul_mem_right' : ∀ ⦃x y⦄, x ∈ toSubmodule → B.mul x y ∈ toSubmodule

namespace BiHomIdeal

variable {B : BiHomAlgebra R L}

instance : SetLike (BiHomIdeal B) L where
  coe I := I.toSubmodule
  coe_injective I J h := by
    cases I; cases J
    congr
    exact SetLike.coe_injective h

@[ext]
theorem ext {I J : BiHomIdeal B} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

@[simp, grind =]
theorem mem_toSubmodule {I : BiHomIdeal B} {x : L} : x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

theorem zero_mem (I : BiHomIdeal B) : (0 : L) ∈ I := I.toSubmodule.zero_mem

theorem add_mem (I : BiHomIdeal B) {x y : L} (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I :=
  I.toSubmodule.add_mem hx hy

theorem smul_mem (I : BiHomIdeal B) (c : R) {x : L} (hx : x ∈ I) : c • x ∈ I :=
  I.toSubmodule.smul_mem c hx

theorem leftTwist_mem (I : BiHomIdeal B) {x : L} (hx : x ∈ I) : B.leftTwist x ∈ I :=
  I.leftTwist_mem' hx

theorem rightTwist_mem (I : BiHomIdeal B) {x : L} (hx : x ∈ I) : B.rightTwist x ∈ I :=
  I.rightTwist_mem' hx

theorem mul_mem_left (I : BiHomIdeal B) (x : L) {y : L} (hy : y ∈ I) : B.mul x y ∈ I :=
  I.mul_mem_left' hy

theorem mul_mem_right (I : BiHomIdeal B) {x : L} (hx : x ∈ I) (y : L) : B.mul x y ∈ I :=
  I.mul_mem_right' hx

instance : Bot (BiHomIdeal B) where
  bot :=
    { toSubmodule := ⊥
      leftTwist_mem' := fun x hx ↦ by
        rw [(Submodule.mem_bot R).mp hx, map_zero]
        exact Submodule.zero_mem _
      rightTwist_mem' := fun x hx ↦ by
        rw [(Submodule.mem_bot R).mp hx, map_zero]
        exact Submodule.zero_mem _
      mul_mem_left' := fun x y hy ↦ by
        rw [(Submodule.mem_bot R).mp hy, map_zero]
        exact Submodule.zero_mem _
      mul_mem_right' := fun x y hx ↦ by
        rw [(Submodule.mem_bot R).mp hx, map_zero, LinearMap.zero_apply]
        exact Submodule.zero_mem _ }

instance : Top (BiHomIdeal B) where
  top :=
    { toSubmodule := ⊤
      leftTwist_mem' := fun _ _ ↦ trivial
      rightTwist_mem' := fun _ _ ↦ trivial
      mul_mem_left' := fun _ _ _ ↦ trivial
      mul_mem_right' := fun _ _ _ ↦ trivial }

@[simp, grind =]
theorem mem_bot {x : L} : x ∈ (⊥ : BiHomIdeal B) ↔ x = 0 := Submodule.mem_bot R

@[simp]
theorem mem_top {x : L} : x ∈ (⊤ : BiHomIdeal B) := trivial

end BiHomIdeal

/-- In any multiplicative BiHom-algebra `B`, `ker α` is a BiHom-ideal. -/
def kerLeftIdeal (B : BiHomAlgebra R L) [B.IsMultiplicative] : BiHomIdeal B where
  toSubmodule := LinearMap.ker B.leftTwist
  leftTwist_mem' x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hx, map_zero]
  rightTwist_mem' x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [B.comm_twist, hx, map_zero]
  mul_mem_left' x y hy := by
    rw [LinearMap.mem_ker] at hy ⊢
    rw [IsMultiplicative.leftTwist_mul, hy, map_zero]
  mul_mem_right' x y hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [IsMultiplicative.leftTwist_mul, hx, map_zero, LinearMap.zero_apply]

@[simp, grind =]
theorem mem_kerLeftIdeal {B : BiHomAlgebra R L} [B.IsMultiplicative] (x : L) :
    x ∈ kerLeftIdeal B ↔ B.leftTwist x = 0 := Iff.rfl

/-- In any multiplicative BiHom-algebra `B`, `ker β` is a BiHom-ideal. -/
def kerRightIdeal (B : BiHomAlgebra R L) [B.IsMultiplicative] : BiHomIdeal B where
  toSubmodule := LinearMap.ker B.rightTwist
  leftTwist_mem' x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← B.comm_twist, hx, map_zero]
  rightTwist_mem' x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hx, map_zero]
  mul_mem_left' x y hy := by
    rw [LinearMap.mem_ker] at hy ⊢
    rw [IsMultiplicative.rightTwist_mul, hy, map_zero]
  mul_mem_right' x y hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [IsMultiplicative.rightTwist_mul, hx, map_zero, LinearMap.zero_apply]

@[simp, grind =]
theorem mem_kerRightIdeal {B : BiHomAlgebra R L} [B.IsMultiplicative] (x : L) :
    x ∈ kerRightIdeal B ↔ B.rightTwist x = 0 := Iff.rfl

/-- A BiHom-algebra `B` is *simple* if it is nontrivial, non-abelian (`∃ x y, [x, y] ≠ 0`), and
every BiHom-ideal of `B` is either `⊥` or `⊤`. -/
class IsSimple (B : BiHomAlgebra R L) : Prop where
  /-- Non-abelianness: some bracket is nonzero (which also implies `Nontrivial L`). -/
  exists_mul_ne_zero : ∃ x y : L, B.mul x y ≠ 0
  /-- Simplicity: no proper nonzero BiHom-ideals. -/
  eq_bot_or_eq_top : ∀ I : BiHomIdeal B, I = ⊥ ∨ I = ⊤

/-- Characterization of `IsSimple`. -/
@[simp, grind =]
theorem isSimple_iff (B : BiHomAlgebra R L) :
    B.IsSimple ↔ (∃ x y : L, B.mul x y ≠ 0) ∧ ∀ I : BiHomIdeal B, I = ⊥ ∨ I = ⊤ :=
  ⟨fun h ↦ ⟨h.exists_mul_ne_zero, h.eq_bot_or_eq_top⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Any simple BiHom-algebra has a nontrivial underlying module. -/
theorem IsSimple.nontrivial (B : BiHomAlgebra R L) [B.IsSimple] : Nontrivial L := by
  obtain ⟨x, y, hxy⟩ := IsSimple.exists_mul_ne_zero (B := B)
  exact ⟨⟨B.mul x y, 0, hxy⟩⟩

/-- In any simple multiplicative BiHom-Lie algebra `B` over a field `K` of finite dimension with
nonzero twisting maps `α ≠ 0` and `β ≠ 0`, `B` is automatically regular (`α` and `β` bijective). -/
theorem IsSimple.isRegular_of_ne_zero {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (B : BiHomAlgebra K V) [B.IsBiHomLieAlgebra] [B.IsSimple]
    (hα : B.leftTwist ≠ 0) (hβ : B.rightTwist ≠ 0) : B.IsRegular := by
  have hkerα : LinearMap.ker B.leftTwist = ⊥ := by
    rcases IsSimple.eq_bot_or_eq_top (B.kerLeftIdeal) with h | h
    · rw [Submodule.eq_bot_iff]
      intro x hx
      have hx' : x ∈ (⊥ : BiHomIdeal B) := h ▸ hx
      exact BiHomIdeal.mem_bot.mp hx'
    · exfalso
      apply hα
      ext x
      have hx : x ∈ B.kerLeftIdeal := by rw [h]; trivial
      exact hx
  have hkerβ : LinearMap.ker B.rightTwist = ⊥ := by
    rcases IsSimple.eq_bot_or_eq_top (B.kerRightIdeal) with h | h
    · rw [Submodule.eq_bot_iff]
      intro x hx
      have hx' : x ∈ (⊥ : BiHomIdeal B) := h ▸ hx
      exact BiHomIdeal.mem_bot.mp hx'
    · exfalso
      apply hβ
      ext x
      have hx : x ∈ B.kerRightIdeal := by rw [h]; trivial
      exact hx
  refine { toIsMultiplicative := inferInstance,
           bijective_leftTwist := ?_, bijective_rightTwist := ?_ }
  · have hinj : Function.Injective B.leftTwist := LinearMap.ker_eq_bot.mp hkerα
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  · have hinj : Function.Injective B.rightTwist := LinearMap.ker_eq_bot.mp hkerβ
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- The joint fixed-point subspace $\ker(\alpha - \mathrm{id}) \cap \ker(\beta - \mathrm{id})$ of a
BiHom-algebra `B`. -/
def fixedSubmodule (B : BiHomAlgebra R L) : Submodule R L :=
  LinearMap.ker (B.leftTwist - LinearMap.id) ⊓ LinearMap.ker (B.rightTwist - LinearMap.id)

theorem mem_fixedSubmodule_iff (B : BiHomAlgebra R L) (x : L) :
    x ∈ B.fixedSubmodule ↔ B.leftTwist x = x ∧ B.rightTwist x = x := by
  simp only [fixedSubmodule, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]

end BiHomAlgebra

namespace BiHomLieAlgebra

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- Canonical conversion from a `BiHomLieAlgebra` to a `BiHomAlgebra`. -/
def toBiHomAlgebra (A : BiHomLieAlgebra R L) : BiHomAlgebra R L where
  toBiHomModule := A.toBiHomModule
  mul := A.bracket

@[simp, grind =]
theorem toBiHomAlgebra_leftTwist (A : BiHomLieAlgebra R L) (x : L) :
    A.toBiHomAlgebra.leftTwist x = A.leftTwist x := rfl

@[simp, grind =]
theorem toBiHomAlgebra_rightTwist (A : BiHomLieAlgebra R L) (x : L) :
    A.toBiHomAlgebra.rightTwist x = A.rightTwist x := rfl

@[simp, grind =]
theorem toBiHomAlgebra_mul (A : BiHomLieAlgebra R L) (x y : L) :
    A.toBiHomAlgebra.mul x y = A.bracket x y := rfl

instance instIsBiHomLieAlgebraToBiHomAlgebra (A : BiHomLieAlgebra R L) :
    A.toBiHomAlgebra.IsBiHomLieAlgebra where
  map_mul_left := A.map_bracket_left'
  map_mul_right := A.map_bracket_right'
  bihom_skew := A.skew'
  bihom_jacobi x y z := by
    simpa only [BiHomAlgebra.jacobi_def, toBiHomAlgebra_leftTwist, toBiHomAlgebra_rightTwist,
      toBiHomAlgebra_mul, BiHomModule.rightTwistPow_succ_apply, BiHomModule.rightTwistPow_zero,
      LinearMap.id_apply] using A.jacobi x y z

end BiHomLieAlgebra

/-! ### 4. Morphism and Equivalence Extensions -/

namespace BiHomAlgebraHom

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
variable {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
variable {L₃ : Type*} [AddCommGroup L₃] [Module R L₃]
variable {B₁ : BiHomAlgebra R L₁} {B₂ : BiHomAlgebra R L₂} {B₃ : BiHomAlgebra R L₃}

@[simp, grind =]
theorem coe_toLinearMap (f : BiHomAlgebraHom B₁ B₂) (x : L₁) : f.toLinearMap x = f x := rfl

@[simp]
theorem map_zero (f : BiHomAlgebraHom B₁ B₂) : f 0 = 0 := f.toLinearMap.map_zero

@[simp]
theorem map_neg (f : BiHomAlgebraHom B₁ B₂) (x : L₁) : f (-x) = -f x :=
  f.toLinearMap.map_neg x

@[simp]
theorem map_sub (f : BiHomAlgebraHom B₁ B₂) (x y : L₁) : f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y

@[simp, grind =]
theorem id_apply (B : BiHomAlgebra R L₁) (x : L₁) : BiHomAlgebraHom.id B x = x := rfl

@[simp, grind =]
theorem comp_apply (g : BiHomAlgebraHom B₂ B₃) (f : BiHomAlgebraHom B₁ B₂) (x : L₁) :
    (g.comp f) x = g (f x) := rfl

end BiHomAlgebraHom

namespace BiHomAlgebraEquiv

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
variable {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
variable {L₃ : Type*} [AddCommGroup L₃] [Module R L₃]
variable {B₁ : BiHomAlgebra R L₁} {B₂ : BiHomAlgebra R L₂} {B₃ : BiHomAlgebra R L₃}

@[simp, grind =]
theorem coe_toLinearEquiv (e : BiHomAlgebraEquiv B₁ B₂) (x : L₁) : e.toLinearEquiv x = e x := rfl

@[simp]
theorem map_add (e : BiHomAlgebraEquiv B₁ B₂) (x y : L₁) : e (x + y) = e x + e y :=
  e.toLinearEquiv.map_add x y

@[simp]
theorem map_zero (e : BiHomAlgebraEquiv B₁ B₂) : e 0 = 0 := e.toLinearEquiv.map_zero

@[simp]
theorem map_neg (e : BiHomAlgebraEquiv B₁ B₂) (x : L₁) : e (-x) = -e x :=
  e.toLinearEquiv.map_neg x

@[simp]
theorem map_sub (e : BiHomAlgebraEquiv B₁ B₂) (x y : L₁) : e (x - y) = e x - e y :=
  e.toLinearEquiv.map_sub x y

@[simp]
theorem map_smul (e : BiHomAlgebraEquiv B₁ B₂) (c : R) (x : L₁) : e (c • x) = c • e x :=
  e.toLinearEquiv.map_smul c x

/-- The identity equivalence of a BiHom-algebra. -/
def refl (B : BiHomAlgebra R L₁) : BiHomAlgebraEquiv B B where
  toLinearEquiv := LinearEquiv.refl R L₁
  map_leftTwist' _ := rfl
  map_rightTwist' _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem refl_apply (B : BiHomAlgebra R L₁) (x : L₁) : BiHomAlgebraEquiv.refl B x = x := rfl

/-- Composition of BiHom-algebra equivalences. -/
def trans (e₁ : BiHomAlgebraEquiv B₁ B₂) (e₂ : BiHomAlgebraEquiv B₂ B₃) :
    BiHomAlgebraEquiv B₁ B₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_leftTwist' x := by
    change e₂ (e₁ (B₁.leftTwist x)) = B₃.leftTwist (e₂ (e₁ x))
    simp
  map_rightTwist' x := by
    change e₂ (e₁ (B₁.rightTwist x)) = B₃.rightTwist (e₂ (e₁ x))
    simp
  map_mul' x y := by
    change e₂ (e₁ (B₁.mul x y)) = B₃.mul (e₂ (e₁ x)) (e₂ (e₁ y))
    simp

@[simp, grind =]
theorem trans_apply (e₁ : BiHomAlgebraEquiv B₁ B₂) (e₂ : BiHomAlgebraEquiv B₂ B₃) (x : L₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- A BiHom-algebra equivalence maps the joint fixed-point subspace of `B₁` onto that of `B₂`. -/
theorem map_fixedSubmodule (e : BiHomAlgebraEquiv B₁ B₂) :
    B₁.fixedSubmodule.map e.toLinearEquiv.toLinearMap = B₂.fixedSubmodule := by
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, BiHomAlgebra.mem_fixedSubmodule_iff]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · calc
        B₂.leftTwist (e.toLinearEquiv x) = B₂.leftTwist (e x) := rfl
        _ = e (B₁.leftTwist x) := (e.map_leftTwist x).symm
        _ = e.toLinearEquiv x := by rw [hx1]; rfl
    · calc
        B₂.rightTwist (e.toLinearEquiv x) = B₂.rightTwist (e x) := rfl
        _ = e (B₁.rightTwist x) := (e.map_rightTwist x).symm
        _ = e.toLinearEquiv x := by rw [hx2]; rfl
  · rintro ⟨hy1, hy2⟩
    refine ⟨e.symm y, ⟨?_, ?_⟩, e.apply_symm_apply y⟩
    · apply e.toLinearEquiv.injective
      change e (B₁.leftTwist (e.symm y)) = e (e.symm y)
      rw [e.map_leftTwist, e.apply_symm_apply, hy1]
    · apply e.toLinearEquiv.injective
      change e (B₁.rightTwist (e.symm y)) = e (e.symm y)
      rw [e.map_rightTwist, e.apply_symm_apply, hy2]

/-- If `B₁` is isomorphic to `B₂` and `B₁.fixedSubmodule ≠ ⊥`, then `B₂.fixedSubmodule ≠ ⊥`. -/
theorem fixedSubmodule_ne_bot (e : BiHomAlgebraEquiv B₁ B₂) (h : B₁.fixedSubmodule ≠ ⊥) :
    B₂.fixedSubmodule ≠ ⊥ := by
  rw [← e.map_fixedSubmodule]
  intro hbot
  apply h
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx0 : e x = 0 := by
    have hmem : e x ∈ (⊥ : Submodule R L₂) :=
      hbot ▸ Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    exact (Submodule.mem_bot R).mp hmem
  exact e.toLinearEquiv.injective (hx0.trans e.toLinearEquiv.map_zero.symm)

private lemma isMultiplicative_of_equiv {A₁ : BiHomAlgebra R L₁} {A₂ : BiHomAlgebra R L₂}
    (e : BiHomAlgebraEquiv A₁ A₂) [A₁.IsMultiplicative] : A₂.IsMultiplicative where
  map_mul_left x y := by
    apply e.toLinearEquiv.symm.injective
    change e.symm (A₂.leftTwist (A₂.mul x y)) =
      e.symm (A₂.mul (A₂.leftTwist x) (A₂.leftTwist y))
    rw [e.symm.map_leftTwist, e.symm.map_mul, e.symm.map_mul,
      e.symm.map_leftTwist, e.symm.map_leftTwist, BiHomAlgebra.IsMultiplicative.leftTwist_mul]
  map_mul_right x y := by
    apply e.toLinearEquiv.symm.injective
    change e.symm (A₂.rightTwist (A₂.mul x y)) =
      e.symm (A₂.mul (A₂.rightTwist x) (A₂.rightTwist y))
    rw [e.symm.map_rightTwist, e.symm.map_mul, e.symm.map_mul,
      e.symm.map_rightTwist, e.symm.map_rightTwist, BiHomAlgebra.IsMultiplicative.rightTwist_mul]

private lemma isBiHomLieAlgebra_of_equiv {B₁ : BiHomAlgebra R L₁} {B₂ : BiHomAlgebra R L₂}
    (e : BiHomAlgebraEquiv B₁ B₂) [B₁.IsBiHomLieAlgebra] : B₂.IsBiHomLieAlgebra :=
  { isMultiplicative_of_equiv e with
    bihom_skew := fun x y ↦ by
      apply e.toLinearEquiv.symm.injective
      change e.symm (B₂.mul (B₂.rightTwist x) (B₂.leftTwist y)) =
        e.symm (-B₂.mul (B₂.rightTwist y) (B₂.leftTwist x))
      rw [e.symm.map_mul, e.symm.map_neg, e.symm.map_mul,
        e.symm.map_rightTwist, e.symm.map_leftTwist, e.symm.map_rightTwist, e.symm.map_leftTwist]
      exact B₁.mul_rightTwist_leftTwist _ _
    bihom_jacobi := fun x y z ↦ by
      apply e.toLinearEquiv.symm.injective
      change e.symm (B₂.jacobi x y z) = e.symm 0
      rw [e.symm.map_zero]
      simp only [BiHomAlgebra.jacobi_def, e.symm.map_add, e.symm.map_mul,
        e.symm.map_rightTwist, e.symm.map_leftTwist]
      exact B₁.jacobi_eq_zero _ _ _ }

theorem isBiHomLieAlgebra_iff (e : BiHomAlgebraEquiv B₁ B₂) :
    B₁.IsBiHomLieAlgebra ↔ B₂.IsBiHomLieAlgebra :=
  ⟨fun _ ↦ isBiHomLieAlgebra_of_equiv e, fun _ ↦ isBiHomLieAlgebra_of_equiv e.symm⟩

private lemma isRegular_of_equiv {A₁ : BiHomAlgebra R L₁} {A₂ : BiHomAlgebra R L₂}
    (f : BiHomAlgebraEquiv A₁ A₂) (hA : A₁.IsRegular) : A₂.IsRegular := by
  have heqL : A₂.leftTwist = f.toLinearEquiv.toLinearMap ∘ₗ A₁.leftTwist ∘ₗ
      f.toLinearEquiv.symm.toLinearMap := by
    ext y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have h1 := f.map_leftTwist (f.symm y)
    rw [f.apply_symm_apply] at h1
    exact h1.symm
  have heqR : A₂.rightTwist = f.toLinearEquiv.toLinearMap ∘ₗ A₁.rightTwist ∘ₗ
      f.toLinearEquiv.symm.toLinearMap := by
    ext y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have h1 := f.map_rightTwist (f.symm y)
    rw [f.apply_symm_apply] at h1
    exact h1.symm
  have _ : A₁.IsMultiplicative := hA.toIsMultiplicative
  refine { isMultiplicative_of_equiv f with
           bijective_leftTwist := ?_, bijective_rightTwist := ?_ }
  · rw [heqL]
    exact f.toLinearEquiv.bijective.comp
      (hA.bijective_leftTwist.comp f.toLinearEquiv.symm.bijective)
  · rw [heqR]
    exact f.toLinearEquiv.bijective.comp
      (hA.bijective_rightTwist.comp f.toLinearEquiv.symm.bijective)

theorem isRegular_iff (e : BiHomAlgebraEquiv B₁ B₂) :
    B₁.IsRegular ↔ B₂.IsRegular :=
  ⟨isRegular_of_equiv e, isRegular_of_equiv e.symm⟩

private lemma isSimple_of_equiv {A₁ : BiHomAlgebra R L₁} {A₂ : BiHomAlgebra R L₂}
    (f : BiHomAlgebraEquiv A₁ A₂) (hA : A₁.IsSimple) : A₂.IsSimple := by
  refine ⟨?_, fun J ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := hA.exists_mul_ne_zero
    refine ⟨f x, f y, fun h0 ↦ hxy (f.toLinearEquiv.injective ?_)⟩
    change f (A₁.mul x y) = f 0
    rw [f.map_mul, h0, f.map_zero]
  · let I : BiHomAlgebra.BiHomIdeal A₁ :=
      { toSubmodule := J.toSubmodule.comap f.toLinearEquiv.toLinearMap
        leftTwist_mem' := fun x hx ↦ by
          change f (A₁.leftTwist x) ∈ J
          rw [f.map_leftTwist]
          exact J.leftTwist_mem hx
        rightTwist_mem' := fun x hx ↦ by
          change f (A₁.rightTwist x) ∈ J
          rw [f.map_rightTwist]
          exact J.rightTwist_mem hx
        mul_mem_left' := fun x y hy ↦ by
          change f (A₁.mul x y) ∈ J
          rw [f.map_mul]
          exact J.mul_mem_left (f x) hy
        mul_mem_right' := fun x y hx ↦ by
          change f (A₁.mul x y) ∈ J
          rw [f.map_mul]
          exact J.mul_mem_right hx (f y) }
    rcases hA.eq_bot_or_eq_top I with hbot | htop
    · left
      ext y
      simp only [BiHomAlgebra.BiHomIdeal.mem_bot]
      refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ J.zero_mem⟩
      have hmem : f.symm y ∈ I := by
        change f (f.symm y) ∈ J
        simpa [f.apply_symm_apply] using hy
      rw [hbot, BiHomAlgebra.BiHomIdeal.mem_bot] at hmem
      simpa [f.apply_symm_apply] using congrArg f hmem
    · right
      ext y
      simp only [BiHomAlgebra.BiHomIdeal.mem_top, iff_true]
      have hmem : f.symm y ∈ I := by rw [htop]; trivial
      change f (f.symm y) ∈ J at hmem
      simpa [f.apply_symm_apply] using hmem

theorem isSimple_iff (e : BiHomAlgebraEquiv B₁ B₂) :
    B₁.IsSimple ↔ B₂.IsSimple :=
  ⟨isSimple_of_equiv e, isSimple_of_equiv e.symm⟩

end BiHomAlgebraEquiv

/-! ### 5. Yau Twisting and Regular Untwisting to Ordinary Lie Algebras -/

namespace BiHomAlgebra

section YauTwist

variable (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L]

/-- Any ordinary `R`-Lie algebra viewed as an untwisted BiHom-algebra `(L, [·, ·], id, id)`. -/
def ofLieAlgebra : BiHomAlgebra R L where
  leftTwist := LinearMap.id
  rightTwist := LinearMap.id
  comm_twist' _ := rfl
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⁅x, y⁆
          map_add' := fun y₁ y₂ ↦ lie_add x y₁ y₂
          map_smul' := fun r y ↦ lie_smul r x y }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ add_lie x₁ x₂ y
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ smul_lie r x y }

@[simp, grind =]
theorem ofLieAlgebra_leftTwist (x : L) : (ofLieAlgebra R L).leftTwist x = x := rfl

@[simp, grind =]
theorem ofLieAlgebra_rightTwist (x : L) : (ofLieAlgebra R L).rightTwist x = x := rfl

@[simp, grind =]
theorem ofLieAlgebra_mul (x y : L) : (ofLieAlgebra R L).mul x y = ⁅x, y⁆ := rfl

instance isBiHomLieAlgebra_ofLieAlgebra : (ofLieAlgebra R L).IsBiHomLieAlgebra where
  map_mul_left _ _ := rfl
  map_mul_right _ _ := rfl
  bihom_skew x y := by
    simp only [ofLieAlgebra_rightTwist, ofLieAlgebra_leftTwist, ofLieAlgebra_mul, lie_skew]
  bihom_jacobi x y z := by
    simp only [jacobi_def, ofLieAlgebra_rightTwist, ofLieAlgebra_leftTwist, ofLieAlgebra_mul]
    exact lie_jacobi x y z

instance isRegular_ofLieAlgebra : (ofLieAlgebra R L).IsRegular where
  map_mul_left _ _ := rfl
  map_mul_right _ _ := rfl
  bijective_leftTwist := Function.bijective_id
  bijective_rightTwist := Function.bijective_id

variable {R L}

/-- **Yau twist** of an ordinary `R`-Lie algebra `L` by two commuting Lie algebra endomorphisms
`α, β : L →ₗ⁅R⁆ L`: equips `L` with bracket `[x, y] = ⁅α x, β y⁆` and twists `α, β`. -/
def yauTwistLie (α β : L →ₗ⁅R⁆ L) (hcomm : ∀ x : L, α (β x) = β (α x)) : BiHomAlgebra R L where
  leftTwist := α.toLinearMap
  rightTwist := β.toLinearMap
  comm_twist' := hcomm
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⁅α x, β y⁆
          map_add' := fun y₁ y₂ ↦ by simp only [map_add, lie_add]
          map_smul' := fun r y ↦ by simp only [map_smul, lie_smul]; rfl }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [map_add, add_lie, LinearMap.coe_mk, AddHom.coe_mk]
        rfl
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        simp only [map_smul, smul_lie, LinearMap.coe_mk, AddHom.coe_mk]
        rfl }

@[simp, grind =]
theorem yauTwistLie_leftTwist (α β : L →ₗ⁅R⁆ L) (hcomm : ∀ x : L, α (β x) = β (α x)) (x : L) :
    (yauTwistLie α β hcomm).leftTwist x = α x := rfl

@[simp, grind =]
theorem yauTwistLie_rightTwist (α β : L →ₗ⁅R⁆ L) (hcomm : ∀ x : L, α (β x) = β (α x)) (x : L) :
    (yauTwistLie α β hcomm).rightTwist x = β x := rfl

@[simp, grind =]
theorem yauTwistLie_mul (α β : L →ₗ⁅R⁆ L) (hcomm : ∀ x : L, α (β x) = β (α x)) (x y : L) :
    (yauTwistLie α β hcomm).mul x y = ⁅α x, β y⁆ := rfl

/-- The Yau twist of a Lie algebra by commuting Lie endomorphisms `α, β` is a multiplicative
BiHom-Lie algebra. -/
theorem isBiHomLieAlgebra_yauTwistLie (α β : L →ₗ⁅R⁆ L) (hcomm : ∀ x : L, α (β x) = β (α x)) :
    (yauTwistLie α β hcomm).IsBiHomLieAlgebra where
  map_mul_left x y := by
    simp only [yauTwistLie_leftTwist, yauTwistLie_mul, LieHom.map_lie, hcomm]
  map_mul_right x y := by
    simp only [yauTwistLie_rightTwist, yauTwistLie_mul, LieHom.map_lie, hcomm]
  bihom_skew x y := by
    simp only [yauTwistLie_rightTwist, yauTwistLie_leftTwist, yauTwistLie_mul]
    rw [hcomm, ← lie_skew (α (β y)) (β (α x)), hcomm, neg_neg]
  bihom_jacobi x y z := by
    simp only [jacobi_def, yauTwistLie_rightTwist, yauTwistLie_leftTwist, yauTwistLie_mul]
    calc
      ⁅α (β (β x)), β ⁅α (β y), β (α z)⁆⁆ +
        ⁅α (β (β y)), β ⁅α (β z), β (α x)⁆⁆ +
        ⁅α (β (β z)), β ⁅α (β x), β (α y)⁆⁆
        = ⁅α (β (β x)), ⁅β (α (β y)), β (β (α z))⁆⁆ +
          ⁅α (β (β y)), ⁅β (α (β z)), β (β (α x))⁆⁆ +
          ⁅α (β (β z)), ⁅β (α (β x)), β (β (α y))⁆⁆ := by
            simp only [LieHom.map_lie]
      _ = ⁅β (β (α x)), ⁅β (β (α y)), β (β (α z))⁆⁆ +
          ⁅β (β (α y)), ⁅β (β (α z)), β (β (α x))⁆⁆ +
          ⁅β (β (α z)), ⁅β (β (α x)), β (β (α y))⁆⁆ := by
            simp only [hcomm]
      _ = 0 := lie_jacobi _ _ _

/-- Yau twist along bijective commuting Lie endomorphisms is regular. -/
theorem isRegular_yauTwistLie (α β : L →ₗ⁅R⁆ L) (hcomm : ∀ x : L, α (β x) = β (α x))
    (hα : Function.Bijective α) (hβ : Function.Bijective β) :
    (yauTwistLie α β hcomm).IsRegular :=
  { (isBiHomLieAlgebra_yauTwistLie α β hcomm).toIsMultiplicative with
    bijective_leftTwist := hα
    bijective_rightTwist := hβ }

end YauTwist

section Untwist

/-- For a regular BiHom-algebra `B`, the untwisted bracket `{x, y} = [α⁻¹ x, β⁻¹ y]`. -/
noncomputable def untwistBracket {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L]
    [Module R L] (B : BiHomAlgebra R L) [B.IsRegular] :
    L →ₗ[R] L →ₗ[R] L :=
  { toFun := fun x ↦
      { toFun := fun y ↦ B.mul (B.equivLeft.symm x) (B.equivRight.symm y)
        map_add' := fun y₁ y₂ ↦ by simp only [map_add]
        map_smul' := fun r y ↦ by simp only [map_smul]; rfl }
    map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]; rfl }

@[simp, grind =]
theorem untwistBracket_apply {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
    (B : BiHomAlgebra R L) [B.IsRegular] (x y : L) :
    B.untwistBracket x y = B.mul (B.equivLeft.symm x) (B.equivRight.symm y) := rfl

theorem untwistBracket_leftTwist_rightTwist {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L]
    [Module R L] (B : BiHomAlgebra R L) [B.IsRegular] (x y : L) :
    B.untwistBracket (B.leftTwist x) (B.rightTwist y) = B.mul x y := by
  simp only [untwistBracket_apply, equivLeft_symm_leftTwist, equivRight_symm_rightTwist]

/-- Wrapper type equipping a regular multiplicative BiHom-Lie algebra `B` with its untwisted Lie
algebra structure `{x, y} = [α⁻¹ x, β⁻¹ y]`. -/
structure UntwistedLie (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L] [Module R L]
    (B : BiHomAlgebra R L) where
  /-- Underlying vector of `L`. -/
  val : L

namespace UntwistedLie

section Instances

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {B : BiHomAlgebra R L}

/-- Equivalence between `UntwistedLie R L B` and `L`. -/
def equiv (B : BiHomAlgebra R L) : UntwistedLie R L B ≃ L where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

@[ext]
theorem ext {x y : UntwistedLie R L B} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl

instance : Zero (UntwistedLie R L B) := ⟨⟨0⟩⟩

instance : Add (UntwistedLie R L B) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg (UntwistedLie R L B) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub (UntwistedLie R L B) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance {S : Type*} [SMul S L] : SMul S (UntwistedLie R L B) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

@[simp] theorem val_zero : (0 : UntwistedLie R L B).val = 0 := rfl

@[simp] theorem val_add (x y : UntwistedLie R L B) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : UntwistedLie R L B) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : UntwistedLie R L B) : (x - y).val = x.val - y.val := rfl

@[simp] theorem val_smul {S : Type*} [SMul S L] (s : S) (x : UntwistedLie R L B) :
    (s • x).val = s • x.val := rfl

instance : AddCommGroup (UntwistedLie R L B) :=
  Function.Injective.addCommGroup val (fun _ _ h ↦ ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module R (UntwistedLie R L B) where
  one_smul x := by ext; simp
  mul_smul r s x := by ext; simp [mul_smul]
  smul_zero r := by ext; simp
  smul_add r x y := by ext; simp [smul_add]
  add_smul r s x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

/-- `R`-linear equivalence between `UntwistedLie R L B` and `L`. -/
def linearEquiv (B : BiHomAlgebra R L) : UntwistedLie R L B ≃ₗ[R] L where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearEquiv_apply (x : UntwistedLie R L B) : linearEquiv B x = x.val := rfl

@[simp] theorem linearEquiv_symm_apply (x : L) : (linearEquiv B).symm x = ⟨x⟩ := rfl

end Instances

end UntwistedLie

section UntwistLieRing

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable (B : BiHomAlgebra R L) [B.IsRegular] [B.IsBiHomLieAlgebra]

theorem untwistBracket_skew (x y : L) :
    B.untwistBracket x y = -B.untwistBracket y x := by
  let u := B.equivRight.symm (B.equivLeft.symm x)
  let v := B.equivRight.symm (B.equivLeft.symm y)
  have hx : B.equivLeft.symm x = B.rightTwist u := (B.rightTwist_equivRight_symm _).symm
  have hy : B.equivLeft.symm y = B.rightTwist v := (B.rightTwist_equivRight_symm _).symm
  have hxr : B.equivRight.symm x = B.leftTwist u := by
    change B.equivRight.symm x = B.leftTwist (B.equivRight.symm (B.equivLeft.symm x))
    rw [← B.equivRight_symm_leftTwist, B.leftTwist_equivLeft_symm]
  have hyr : B.equivRight.symm y = B.leftTwist v := by
    change B.equivRight.symm y = B.leftTwist (B.equivRight.symm (B.equivLeft.symm y))
    rw [← B.equivRight_symm_leftTwist, B.leftTwist_equivLeft_symm]
  simp only [untwistBracket_apply, hx, hy, hxr, hyr]
  exact B.mul_rightTwist_leftTwist u v

theorem untwistBracket_self_of_isRegular_two [Invertible (2 : R)] (x : L) :
    B.untwistBracket x x = 0 := by
  have h2 : (2 : R) • B.untwistBracket x x = 0 := by
    rw [two_smul]
    calc
      B.untwistBracket x x + B.untwistBracket x x
        = B.untwistBracket x x + -B.untwistBracket x x := by rw [← untwistBracket_skew B x x]
      _ = 0 := add_neg_cancel _
  simpa [smul_smul] using congrArg (⅟(2 : R) • ·) h2

theorem untwistBracket_jacobi (x y z : L) :
    B.untwistBracket x (B.untwistBracket y z) +
      B.untwistBracket y (B.untwistBracket z x) +
      B.untwistBracket z (B.untwistBracket x y) = 0 := by
  have hstep : ∀ p q r : L,
      let ap := B.equivRight.symm (B.equivRight.symm (B.equivLeft.symm p))
      let bp := B.equivRight.symm (B.equivRight.symm (B.equivLeft.symm q))
      let cp := B.equivRight.symm (B.equivRight.symm (B.equivLeft.symm r))
      B.untwistBracket p (B.untwistBracket q r) =
        B.mul (B.rightTwist (B.rightTwist ap))
          (B.mul (B.rightTwist bp) (B.leftTwist cp)) := by
    intro p q r ap bp cp
    have hL : B.equivLeft.symm p = B.rightTwist (B.rightTwist ap) := by
      simp [ap, rightTwist_equivRight_symm]
    have hR1 : B.equivLeft.symm q = B.rightTwist (B.rightTwist bp) := by
      simp [bp, rightTwist_equivRight_symm]
    have hR2 : B.equivRight.symm r = B.rightTwist (B.leftTwist cp) := by
      have hc : B.equivRight.symm r =
          B.rightTwist (B.equivRight.symm (B.equivRight.symm r)) := by
        rw [rightTwist_equivRight_symm]
      have hc2 : B.equivRight.symm (B.equivRight.symm r) =
          B.leftTwist (B.equivRight.symm (B.equivRight.symm (B.equivLeft.symm r))) := by
        rw [← equivRight_symm_leftTwist, ← equivRight_symm_leftTwist, leftTwist_equivLeft_symm]
      rw [hc, hc2]
    have hinner : B.equivRight.symm (B.untwistBracket q r) =
        B.mul (B.rightTwist bp) (B.leftTwist cp) := by
      simp only [untwistBracket_apply, hR1, hR2]
      rw [equivRight_symm_mul, equivRight_symm_rightTwist, equivRight_symm_rightTwist]
    change B.mul (B.equivLeft.symm p) (B.equivRight.symm (B.untwistBracket q r)) = _
    rw [hL, hinner]
  rw [hstep x y z, hstep y z x, hstep z x y]
  exact B.jacobi_eq_zero _ _ _

/-- Bracket on `UntwistedLie R L B`. -/
noncomputable instance instBracketUntwistedLie (B : BiHomAlgebra R L) [B.IsRegular] :
    Bracket (UntwistedLie R L B) (UntwistedLie R L B) where
  bracket x y := ⟨B.untwistBracket x.val y.val⟩

omit [B.IsBiHomLieAlgebra] in
@[simp]
theorem UntwistedLie.bracket_val (x y : UntwistedLie R L B) :
    ⁅x, y⁆.val = B.untwistBracket x.val y.val := rfl

/-- When `2` is invertible in `R`, `UntwistedLie R L B` is a `LieRing`. -/
@[instance_reducible]
noncomputable def toLieRing [Invertible (2 : R)] : LieRing (UntwistedLie R L B) :=
  { (inferInstance : AddCommGroup (UntwistedLie R L B)), instBracketUntwistedLie B with
    add_lie := fun x y z ↦ by
      cases x; cases y; cases z; apply UntwistedLie.ext
      simp only [UntwistedLie.bracket_val, UntwistedLie.val_add, map_add, LinearMap.add_apply]
    lie_add := fun x y z ↦ by
      cases x; cases y; cases z; apply UntwistedLie.ext
      simp only [UntwistedLie.bracket_val, UntwistedLie.val_add, map_add]
    lie_self := fun x ↦ by
      cases x; apply UntwistedLie.ext; exact untwistBracket_self_of_isRegular_two B _
    leibniz_lie := fun x y z ↦ by
      cases x with | mk xv =>
      cases y with | mk yv =>
      cases z with | mk zv =>
      apply UntwistedLie.ext
      apply eq_of_sub_eq_zero
      calc
        B.untwistBracket xv (B.untwistBracket yv zv) -
            (B.untwistBracket (B.untwistBracket xv yv) zv +
              B.untwistBracket yv (B.untwistBracket xv zv))
          = B.untwistBracket xv (B.untwistBracket yv zv) +
              (-B.untwistBracket (B.untwistBracket xv yv) zv) +
              (-B.untwistBracket yv (B.untwistBracket xv zv)) := by abel
        _ = B.untwistBracket xv (B.untwistBracket yv zv) +
              B.untwistBracket yv (B.untwistBracket zv xv) +
              B.untwistBracket zv (B.untwistBracket xv yv) := by
            rw [untwistBracket_skew B zv (B.untwistBracket xv yv),
              untwistBracket_skew B zv xv, map_neg]
            abel
        _ = 0 := untwistBracket_jacobi B xv yv zv }

/-- When `2` is invertible in `R`, `UntwistedLie R L B` is a `LieAlgebra R`. -/
@[instance_reducible]
noncomputable def toLieAlgebra [Invertible (2 : R)] :
    @LieAlgebra R (UntwistedLie R L B) _ (toLieRing B) :=
  let _ : LieRing (UntwistedLie R L B) := toLieRing B
  { (inferInstance : Module R (UntwistedLie R L B)) with
    lie_smul := fun r x y ↦ by
      cases x; cases y
      apply UntwistedLie.ext
      change B.untwistBracket _ (r • _) = r • B.untwistBracket _ _
      simp only [map_smul] }

theorem untwistBracket_leftTwist (x y : L) :
    B.untwistBracket (B.leftTwist x) (B.leftTwist y) = B.leftTwist (B.untwistBracket x y) := by
  have hl : B.equivLeft.symm (B.leftTwist x) = x := B.equivLeft_symm_leftTwist x
  have hr : B.equivRight.symm (B.leftTwist y) = B.leftTwist (B.equivRight.symm y) :=
    B.equivRight_symm_leftTwist y
  have hx : x = B.leftTwist (B.equivLeft.symm x) := (B.leftTwist_equivLeft_symm x).symm
  calc
    B.untwistBracket (B.leftTwist x) (B.leftTwist y)
      = B.mul x (B.leftTwist (B.equivRight.symm y)) := by
          simp only [untwistBracket_apply, hl, hr]
    _ = B.mul (B.leftTwist (B.equivLeft.symm x)) (B.leftTwist (B.equivRight.symm y)) := by
          conv_lhs => rw [hx]
    _ = B.leftTwist (B.untwistBracket x y) := (IsMultiplicative.leftTwist_mul _ _).symm

theorem untwistBracket_rightTwist (x y : L) :
    B.untwistBracket (B.rightTwist x) (B.rightTwist y) = B.rightTwist (B.untwistBracket x y) := by
  have hr : B.equivRight.symm (B.rightTwist y) = y := B.equivRight_symm_rightTwist y
  have hl : B.equivLeft.symm (B.rightTwist x) = B.rightTwist (B.equivLeft.symm x) :=
    B.equivLeft_symm_rightTwist x
  have hy : y = B.rightTwist (B.equivRight.symm y) := (B.rightTwist_equivRight_symm y).symm
  calc
    B.untwistBracket (B.rightTwist x) (B.rightTwist y)
      = B.mul (B.rightTwist (B.equivLeft.symm x)) y := by
          simp only [untwistBracket_apply, hr, hl]
    _ = B.mul (B.rightTwist (B.equivLeft.symm x)) (B.rightTwist (B.equivRight.symm y)) := by
          conv_lhs => rw [hy]
    _ = B.rightTwist (B.untwistBracket x y) := (IsMultiplicative.rightTwist_mul _ _).symm

/-- Left twist `α` as a Lie algebra automorphism of `UntwistedLie R L B`. -/
noncomputable def leftTwistLieEquiv [Invertible (2 : R)] :
    @LieEquiv R (UntwistedLie R L B) (UntwistedLie R L B) _ (toLieRing B) (toLieAlgebra B)
      (toLieRing B) (toLieAlgebra B) :=
  let _ : LieRing (UntwistedLie R L B) := toLieRing B
  let _ : LieAlgebra R (UntwistedLie R L B) := toLieAlgebra B
  let e : UntwistedLie R L B ≃ₗ[R] UntwistedLie R L B :=
    (UntwistedLie.linearEquiv B).trans (B.equivLeft.trans (UntwistedLie.linearEquiv B).symm)
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add, map_smul' := e.map_smul,
    map_lie' := fun {x y} ↦
      UntwistedLie.ext (B.untwistBracket_leftTwist x.val y.val).symm }

/-- Right twist `β` as a Lie algebra automorphism of `UntwistedLie R L B`. -/
noncomputable def rightTwistLieEquiv [Invertible (2 : R)] :
    @LieEquiv R (UntwistedLie R L B) (UntwistedLie R L B) _ (toLieRing B) (toLieAlgebra B)
      (toLieRing B) (toLieAlgebra B) :=
  let _ : LieRing (UntwistedLie R L B) := toLieRing B
  let _ : LieAlgebra R (UntwistedLie R L B) := toLieAlgebra B
  let e : UntwistedLie R L B ≃ₗ[R] UntwistedLie R L B :=
    (UntwistedLie.linearEquiv B).trans (B.equivRight.trans (UntwistedLie.linearEquiv B).symm)
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add, map_smul' := e.map_smul,
    map_lie' := fun {x y} ↦
      UntwistedLie.ext (B.untwistBracket_rightTwist x.val y.val).symm }

@[simp]
theorem leftTwistLieEquiv_apply [Invertible (2 : R)] (x : UntwistedLie R L B) :
    (leftTwistLieEquiv B x).val = B.leftTwist x.val := rfl

@[simp]
theorem rightTwistLieEquiv_apply [Invertible (2 : R)] (x : UntwistedLie R L B) :
    (rightTwistLieEquiv B x).val = B.rightTwist x.val := rfl

end UntwistLieRing

section SimplicityBridge

private lemma map_mem_derivedSeries_one {R : Type*} [CommRing R]
    {L : Type*} [LieRing L] [LieAlgebra R L] (f : L →ₗ⁅R⁆ L)
    {y : L} (hy : y ∈ LieAlgebra.derivedSeries R L 1) :
    f y ∈ LieAlgebra.derivedSeries R L 1 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero] at hy ⊢
  induction hy using LieSubmodule.lieSpan_induction with
  | mem w hw =>
    rcases hw with ⟨a, b, rfl⟩
    rw [LieHom.map_lie]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  | zero => rw [map_zero]; exact LieSubmodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  | lie a u _ hu =>
    rw [LieHom.map_lie]
    exact LieSubmodule.lie_mem _ hu

/-- Every simple regular multiplicative BiHom-Lie algebra over a commutative ring `R` with
`Invertible (2 : R)` has a perfect untwisted Lie algebra (`derivedSeries R _ 1 = ⊤`). -/
theorem IsSimple.liePerfect_toLieAlgebra {R : Type u} [CommRing R] [Invertible (2 : R)]
    {L : Type v} [AddCommGroup L] [Module R L]
    (B : BiHomAlgebra R L) [B.IsRegular] [B.IsBiHomLieAlgebra] [hS : B.IsSimple] :
    @LieAlgebra.derivedSeries R (UntwistedLie R L B) _ (toLieRing B) (toLieAlgebra B) 1 = ⊤ := by
  let _ : LieRing (UntwistedLie R L B) := toLieRing B
  let _ : LieAlgebra R (UntwistedLie R L B) := toLieAlgebra B
  let D : LieIdeal R (UntwistedLie R L B) := LieAlgebra.derivedSeries R (UntwistedLie R L B) 1
  have lie_mem_D : ∀ a b : UntwistedLie R L B, ⁅a, b⁆ ∈ D := fun a b ↦ by
    change ⁅a, b⁆ ∈ LieAlgebra.derivedSeries R (UntwistedLie R L B) 1
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  let fL : UntwistedLie R L B →ₗ⁅R⁆ UntwistedLie R L B := (leftTwistLieEquiv B).toLieHom
  let fR : UntwistedLie R L B →ₗ⁅R⁆ UntwistedLie R L B := (rightTwistLieEquiv B).toLieHom
  let I : BiHomIdeal B :=
    { toSubmodule := D.toSubmodule.map (UntwistedLie.linearEquiv B).toLinearMap
      leftTwist_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact Submodule.mem_map.mpr ⟨leftTwistLieEquiv B x, map_mem_derivedSeries_one fL hx, rfl⟩
      rightTwist_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact Submodule.mem_map.mpr ⟨rightTwistLieEquiv B x, map_mem_derivedSeries_one fR hx, rfl⟩
      mul_mem_left' := by
        rintro x _ ⟨y, hy, rfl⟩
        exact Submodule.mem_map.mpr ⟨⁅(⟨B.equivLeft x⟩ : UntwistedLie R L B),
            (⟨B.equivRight y.val⟩ : UntwistedLie R L B)⁆,
          lie_mem_D _ _, untwistBracket_leftTwist_rightTwist B x y.val⟩
      mul_mem_right' := by
        rintro _ y ⟨x, hx, rfl⟩
        exact Submodule.mem_map.mpr ⟨⁅(⟨B.equivLeft x.val⟩ : UntwistedLie R L B),
            (⟨B.equivRight y⟩ : UntwistedLie R L B)⁆,
          lie_mem_D _ _, untwistBracket_leftTwist_rightTwist B x.val y⟩ }
  have hIne : I ≠ ⊥ := by
    obtain ⟨x, y, hxy⟩ := hS.exists_mul_ne_zero
    intro hbot
    apply hxy
    have hmem : B.mul x y ∈ I := Submodule.mem_map.mpr
      ⟨⁅(⟨B.equivLeft x⟩ : UntwistedLie R L B), (⟨B.equivRight y⟩ : UntwistedLie R L B)⁆,
        lie_mem_D _ _, untwistBracket_leftTwist_rightTwist B x y⟩
    rw [hbot, BiHomIdeal.mem_bot] at hmem
    exact hmem
  have hItop : I = ⊤ := (hS.eq_bot_or_eq_top I).resolve_left hIne
  rw [eq_top_iff]
  intro x _
  have hxmem : x.val ∈ I := by rw [hItop]; trivial
  rcases Submodule.mem_map.mp hxmem with ⟨d, hd, hdx⟩
  have hxd : d = x := UntwistedLie.ext hdx
  subst hxd
  exact hd

end SimplicityBridge

end Untwist

end BiHomAlgebra

end PaperLib
