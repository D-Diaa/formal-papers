module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Isomorphisms

import TauCeti.Algebra.Ring.NegOnePow

/-!
# Quasi-Lie Algebras and Three-Term Ginzburg Differential Graded Lie Algebras

Characteristic-free quasi-Lie brackets and quotient Lie algebras, three-term differential graded
Lie algebras in degrees `-2, -1, 0` bridged to `TauCeti.IsDGLieAlgebra`, the
Ginzburg--Roytenberg--Weinstein correspondence over commutative rings with `2` invertible, and
polynomial loop and sharpness witnesses.

## Main declarations

- `LieAlgebra.jacobiator`, `LieAlgebra.IsQuasiLieBracket`, `LieAlgebra.quotientBracket`,
  `LieAlgebra.quotientLieRing`, `LieAlgebra.quotientLieAlgebra`,
  `LieAlgebra.isQuasiLieBracket_iff_descends`.
- `TauCeti.ThreeTermDGLA`, `TauCeti.threeTermGrading`, `TauCeti.threeTermDecomposition`,
  `TauCeti.ThreeTermDGLA.totalDiff`, `TauCeti.ThreeTermDGLA.totalBracket`,
  `TauCeti.ThreeTermDGLA.isGradedLieAlgebra`, `TauCeti.ThreeTermDGLA.isDGLieAlgebra`.
- `TauCeti.ThreeTermDGLA.quasiBracket`, `TauCeti.ThreeTermDGLA.b₁₁_quasiBracket_invariance`,
  `TauCeti.ThreeTermDGLA.jacobiator_quasiBracket`,
  `TauCeti.ThreeTermDGLA.isQuasiLieBracket_ker_d₁_iff`, `TauCeti.ThreeTermDGLA.ofQuasiLie`,
  `TauCeti.ThreeTermDGLA.quasiBracket_ofQuasiLie`, `TauCeti.ThreeTermDGLA.ofQuasiLie_quasiBracket`.
- `TauCeti.loopGinzburgDGLA`, `TauCeti.jacobiator_loopGinzburg_rat_ne_zero`,
  `TauCeti.nonLieSkewBracket`, `TauCeti.not_isQuasiLieBracket_nonLieSkewBracket_rat`,
  `TauCeti.exists_threeTermDGLA_not_isQuasiLieBracket_ker_d₁`.
-/

@[expose] public section

open Matrix
open scoped DirectSum Matrix Polynomial

/-! ### 1. Jacobiator, quasi-Lie brackets, and quotient Lie algebra descent -/

namespace LieAlgebra

section QuasiLie

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

private lemma skew_of_map_self_eq_zero {B : L →ₗ[R] L →ₗ[R] L} (hB : ∀ x : L, B x x = 0)
    (x y : L) : B y x = -B x y := by
  have h0 : B (x + y) (x + y) = 0 := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB] at h0
  exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h0)

/-- The **Jacobiator** `B x (B y z) + B y (B z x) + B z (B x y)` of an `R`-bilinear map `B`. -/
def jacobiator (B : L →ₗ[R] L →ₗ[R] L) (x y z : L) : L :=
  B x (B y z) + B y (B z x) + B z (B x y)

/-- Definitional formula for `LieAlgebra.jacobiator`. -/
theorem jacobiator_def (B : L →ₗ[R] L →ₗ[R] L) (x y z : L) :
    jacobiator B x y z = B x (B y z) + B y (B z x) + B z (B x y) := rfl

@[simp, grind =] theorem jacobiator_zero_bracket (x y z : L) :
    jacobiator (0 : L →ₗ[R] L →ₗ[R] L) x y z = 0 := by simp [jacobiator_def]

@[simp, grind =] theorem jacobiator_zero_left (B : L →ₗ[R] L →ₗ[R] L) (y z : L) :
    jacobiator B 0 y z = 0 := by simp [jacobiator_def]

@[simp, grind =] theorem jacobiator_zero_mid (B : L →ₗ[R] L →ₗ[R] L) (x z : L) :
    jacobiator B x 0 z = 0 := by simp [jacobiator_def]

@[simp, grind =] theorem jacobiator_zero_right (B : L →ₗ[R] L →ₗ[R] L) (x y : L) :
    jacobiator B x y 0 = 0 := by simp [jacobiator_def]

/-- Additivity of `jacobiator B` in its first argument. -/
theorem jacobiator_add_left (B : L →ₗ[R] L →ₗ[R] L) (x₁ x₂ y z : L) :
    jacobiator B (x₁ + x₂) y z = jacobiator B x₁ y z + jacobiator B x₂ y z := by
  simp only [jacobiator_def, map_add, LinearMap.add_apply]; abel

/-- Additivity of `jacobiator B` in its second argument. -/
theorem jacobiator_add_mid (B : L →ₗ[R] L →ₗ[R] L) (x y₁ y₂ z : L) :
    jacobiator B x (y₁ + y₂) z = jacobiator B x y₁ z + jacobiator B x y₂ z := by
  simp only [jacobiator_def, map_add, LinearMap.add_apply]; abel

/-- Additivity of `jacobiator B` in its third argument. -/
theorem jacobiator_add_right (B : L →ₗ[R] L →ₗ[R] L) (x y z₁ z₂ : L) :
    jacobiator B x y (z₁ + z₂) = jacobiator B x y z₁ + jacobiator B x y z₂ := by
  simp only [jacobiator_def, map_add, LinearMap.add_apply]; abel

/-- Scalar linearity of `jacobiator B` in its first argument. -/
theorem jacobiator_smul_left (B : L →ₗ[R] L →ₗ[R] L) (r : R) (x y z : L) :
    jacobiator B (r • x) y z = r • jacobiator B x y z := by
  simp only [jacobiator_def, map_smul, LinearMap.smul_apply, smul_add]

/-- Scalar linearity of `jacobiator B` in its second argument. -/
theorem jacobiator_smul_mid (B : L →ₗ[R] L →ₗ[R] L) (r : R) (x y z : L) :
    jacobiator B x (r • y) z = r • jacobiator B x y z := by
  simp only [jacobiator_def, map_smul, LinearMap.smul_apply, smul_add]

/-- Scalar linearity of `jacobiator B` in its third argument. -/
theorem jacobiator_smul_right (B : L →ₗ[R] L →ₗ[R] L) (r : R) (x y z : L) :
    jacobiator B x y (r • z) = r • jacobiator B x y z := by
  simp only [jacobiator_def, map_smul, LinearMap.smul_apply, smul_add]

/-- Cyclic invariance of `jacobiator B` under `(x, y, z) ↦ (y, z, x)`. -/
theorem jacobiator_rotate (B : L →ₗ[R] L →ₗ[R] L) (x y z : L) :
    jacobiator B y z x = jacobiator B x y z := by simp only [jacobiator_def]; abel

/-- Leibniz defect form `B x (B y z) - B (B x y) z - B y (B x z)` when `∀ x, B x x = 0`. -/
theorem jacobiator_eq_leibniz_sub {B : L →ₗ[R] L →ₗ[R] L} (hB : ∀ x : L, B x x = 0)
    (x y z : L) : jacobiator B x y z = B x (B y z) - B (B x y) z - B y (B x z) := by
  rw [jacobiator_def, skew_of_map_self_eq_zero hB x z, map_neg,
    skew_of_map_self_eq_zero hB (B x y) z]; abel

/-- For an alternating bilinear map `B`, `jacobiator B x x z = 0`. -/
theorem jacobiator_self_left_mid {B : L →ₗ[R] L →ₗ[R] L} (hB : ∀ x : L, B x x = 0) (x z : L) :
    jacobiator B x x z = 0 := by
  rw [jacobiator_eq_leibniz_sub hB, hB x, map_zero, LinearMap.zero_apply, sub_zero, sub_self]

/-- Transposing the first two arguments of `jacobiator B` negates it when `∀ x, B x x = 0`. -/
theorem jacobiator_swap_left_mid {B : L →ₗ[R] L →ₗ[R] L} (hB : ∀ x : L, B x x = 0) (x y z : L) :
    jacobiator B y x z = -jacobiator B x y z := by
  have h0 := jacobiator_self_left_mid hB (x + y) z
  rw [jacobiator_add_left, jacobiator_add_mid, jacobiator_add_mid,
    jacobiator_self_left_mid hB, jacobiator_self_left_mid hB, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h0)

/-- Transposing the last two arguments of `jacobiator B` negates it when `∀ x, B x x = 0`. -/
theorem jacobiator_swap_mid_right {B : L →ₗ[R] L →ₗ[R] L} (hB : ∀ x : L, B x x = 0) (x y z : L) :
    jacobiator B x z y = -jacobiator B x y z := by
  rw [← jacobiator_rotate B x z y, jacobiator_swap_left_mid hB, jacobiator_rotate]

/-- `B` is a **quasi-Lie bracket** relative to `Z` if `B` is alternating, `Z` is central, and
every `jacobiator B x y z` lies in `Z`. -/
def IsQuasiLieBracket (B : L →ₗ[R] L →ₗ[R] L) (Z : Submodule R L) : Prop :=
  (∀ x : L, B x x = 0) ∧ (∀ z ∈ Z, ∀ x : L, B z x = 0) ∧ ∀ x y z : L, jacobiator B x y z ∈ Z

/-- Definitional expansion of `LieAlgebra.IsQuasiLieBracket`. -/
theorem isQuasiLieBracket_def (B : L →ₗ[R] L →ₗ[R] L) (Z : Submodule R L) :
    IsQuasiLieBracket B Z ↔ (∀ x : L, B x x = 0) ∧ (∀ z ∈ Z, ∀ x : L, B z x = 0) ∧
      ∀ x y z : L, jacobiator B x y z ∈ Z := Iff.rfl

@[simp, grind =] theorem isQuasiLieBracket_iff {B : L →ₗ[R] L →ₗ[R] L} {Z : Submodule R L} :
    IsQuasiLieBracket B Z ↔ (∀ x : L, B x x = 0) ∧ (∀ z ∈ Z, ∀ x : L, B z x = 0) ∧
      ∀ x y z : L, jacobiator B x y z ∈ Z := Iff.rfl

/-- The zero bilinear bracket is a quasi-Lie bracket relative to any submodule `Z`. -/
theorem isQuasiLieBracket_zero (Z : Submodule R L) :
    IsQuasiLieBracket (0 : L →ₗ[R] L →ₗ[R] L) Z :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- A bilinear bracket is quasi-Lie relative to `⊥` iff it is alternating with zero Jacobiator. -/
@[grind =] theorem isQuasiLieBracket_bot_iff {B : L →ₗ[R] L →ₗ[R] L} :
    IsQuasiLieBracket B ⊥ ↔ (∀ x : L, B x x = 0) ∧ ∀ x y z : L, jacobiator B x y z = 0 := by
  simp [isQuasiLieBracket_iff]

namespace IsQuasiLieBracket

variable {B : L →ₗ[R] L →ₗ[R] L} {Z : Submodule R L}

/-- Diagonal vanishing `B x x = 0` of a quasi-Lie bracket. -/
theorem map_self (h : IsQuasiLieBracket B Z) (x : L) : B x x = 0 := h.1 x

/-- Skew-symmetry `B y x = -B x y` of a quasi-Lie bracket. -/
theorem skew (h : IsQuasiLieBracket B Z) (x y : L) : B y x = -B x y :=
  skew_of_map_self_eq_zero h.map_self x y

/-- Left centrality of `Z` for a quasi-Lie bracket. -/
theorem central_left (h : IsQuasiLieBracket B Z) {z : L} (hz : z ∈ Z) (x : L) : B z x = 0 :=
  h.2.1 z hz x

/-- Right centrality of `Z` for a quasi-Lie bracket. -/
theorem central_right (h : IsQuasiLieBracket B Z) (x : L) {z : L} (hz : z ∈ Z) : B x z = 0 := by
  rw [h.skew z x, h.central_left hz x, neg_zero]

/-- Membership of the Jacobiator in `Z` for a quasi-Lie bracket. -/
theorem jacobiator_mem (h : IsQuasiLieBracket B Z) (x y z : L) : jacobiator B x y z ∈ Z :=
  h.2.2 x y z

/-- Enlarging `Z` to a larger central submodule `Z'` preserves `IsQuasiLieBracket`. -/
theorem mono {Z' : Submodule R L} (h : IsQuasiLieBracket B Z) (hZZ' : Z ≤ Z')
    (hcent : ∀ z ∈ Z', ∀ x : L, B z x = 0) : IsQuasiLieBracket B Z' :=
  ⟨h.map_self, hcent, fun x y z ↦ hZZ' (h.jacobiator_mem x y z)⟩

end IsQuasiLieBracket

/-- The descended `R`-bilinear bracket on `L ⧸ Z` induced by `h : IsQuasiLieBracket B Z`. -/
def quotientBracket {B : L →ₗ[R] L →ₗ[R] L} {Z : Submodule R L}
    (h : IsQuasiLieBracket B Z) : (L ⧸ Z) →ₗ[R] (L ⧸ Z) →ₗ[R] (L ⧸ Z) :=
  Z.liftQ
    { toFun := fun x ↦ Z.liftQ (Z.mkQ ∘ₗ B x) fun z hz ↦ by
        simp [LinearMap.mem_ker, h.central_right x hz]
      map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp }
    fun z hz ↦ LinearMap.mem_ker.mpr <|
      Submodule.linearMap_qext _ <| LinearMap.ext fun y ↦ by simp [h.central_left hz y]

/-- Definitional formula for `LieAlgebra.quotientBracket` via `Submodule.liftQ`. -/
theorem quotientBracket_def {B : L →ₗ[R] L →ₗ[R] L} {Z : Submodule R L}
    (h : IsQuasiLieBracket B Z) :
    quotientBracket h = Z.liftQ
      { toFun := fun x ↦ Z.liftQ (Z.mkQ ∘ₗ B x) fun z hz ↦ by
          simp [LinearMap.mem_ker, h.central_right x hz]
        map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp }
      fun z hz ↦ LinearMap.mem_ker.mpr <|
        Submodule.linearMap_qext _ <| LinearMap.ext fun y ↦ by simp [h.central_left hz y] := rfl

@[simp, grind =] theorem quotientBracket_mk {B : L →ₗ[R] L →ₗ[R] L} {Z : Submodule R L}
    (h : IsQuasiLieBracket B Z) (x y : L) :
    quotientBracket h (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (B x y) := rfl

/-- The `LieRing` structure on `L ⧸ Z` descended from `h : IsQuasiLieBracket B Z`. -/
@[instance_reducible]
def quotientLieRing {B : L →ₗ[R] L →ₗ[R] L} {Z : Submodule R L}
    (h : IsQuasiLieBracket B Z) : LieRing (L ⧸ Z) where
  bracket u v := quotientBracket h u v
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self u := Submodule.Quotient.induction_on _ u fun x ↦ by simp [h.map_self x]
  leibniz_lie u v w :=
    Submodule.Quotient.induction_on _ u fun x ↦ Submodule.Quotient.induction_on _ v fun y ↦
    Submodule.Quotient.induction_on _ w fun z ↦ by
      change Submodule.Quotient.mk (B x (B y z)) = Submodule.Quotient.mk (B (B x y) z + B y (B x z))
      rw [Submodule.Quotient.eq]
      have hleib : B x (B y z) - (B (B x y) z + B y (B x z)) = jacobiator B x y z := by
        rw [jacobiator_eq_leibniz_sub h.map_self, sub_sub]
      simpa [hleib] using h.jacobiator_mem x y z

/-- The `LieAlgebra R (L ⧸ Z)` structure on `L ⧸ Z` descended from `h : IsQuasiLieBracket B Z`. -/
@[instance_reducible]
def quotientLieAlgebra {B : L →ₗ[R] L →ₗ[R] L} {Z : Submodule R L}
    (h : IsQuasiLieBracket B Z) : @LieAlgebra R (L ⧸ Z) _ (quotientLieRing h) :=
  let _ : LieRing (L ⧸ Z) := quotientLieRing h
  { Submodule.Quotient.module Z with lie_smul := fun t u v ↦ map_smul (quotientBracket h u) t v }

/-- **Canonical quotient descent characterization of quasi-Lie brackets**: `B` is a quasi-Lie
bracket relative to `Z` iff `B` is alternating, `Z` is central, and `B` descends to a `LieRing`
and `LieAlgebra R` structure extending the quotient additive group on `L ⧸ Z`. -/
theorem isQuasiLieBracket_iff_descends {B : L →ₗ[R] L →ₗ[R] L} {Z : Submodule R L} :
    IsQuasiLieBracket B Z ↔
      (∀ x : L, B x x = 0) ∧ (∀ z ∈ Z, ∀ x : L, B z x = 0) ∧
        ∃ (instR : LieRing (L ⧸ Z)) (_ : @LieAlgebra R (L ⧸ Z) _ instR),
          instR.toAddCommGroup = Submodule.Quotient.addCommGroup Z ∧
          ∀ x y : L, @Bracket.bracket _ _ instR.toBracket
            (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
            Submodule.Quotient.mk (B x y) := by
  refine ⟨fun h ↦ ⟨h.map_self, fun z hz ↦ h.central_left hz, quotientLieRing h,
    quotientLieAlgebra h, rfl, fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨hself, hcent, instR, _, hadd, hdesc⟩
  refine ⟨hself, hcent, fun x y z ↦ ?_⟩
  have hj := @lie_jacobi (L ⧸ Z) instR
    (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) (Submodule.Quotient.mk z)
  simp only [hdesc] at hj; rw [hadd] at hj
  rw [← Submodule.Quotient.mk_eq_zero, jacobiator_def, Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_add]
  exact hj

end QuasiLie

end LieAlgebra

/-! ### 2. Three-term differential graded Lie algebras in degrees `-2, -1, 0` -/

namespace TauCeti

open LieAlgebra

/-- A **three-term differential graded Lie algebra** over `R` concentrated in degrees `-2, -1, 0`
(`S₂ →[d₂] S₁ →[d₁] S₀`), with differentials `d₂, d₁` and brackets `b₀₀, b₀₁, b₀₂, b₁₁`. -/
@[ext] structure ThreeTermDGLA (R : Type*) [CommRing R] (S₂ S₁ S₀ : Type*)
    [AddCommGroup S₂] [Module R S₂] [AddCommGroup S₁] [Module R S₁]
    [AddCommGroup S₀] [Module R S₀] where
  /-- Differential `S⁻² → S⁻¹` of degree `+1`. -/
  d₂ : S₂ →ₗ[R] S₁
  /-- Differential `S⁻¹ → S⁰` of degree `+1`. -/
  d₁ : S₁ →ₗ[R] S₀
  /-- Degree-`(0, 0)` Lie bracket `S⁰ × S⁰ → S⁰`. -/
  b₀₀ : S₀ →ₗ[R] S₀ →ₗ[R] S₀
  /-- Degree-`(0, -1)` action bracket `S⁰ × S⁻¹ → S⁻¹`. -/
  b₀₁ : S₀ →ₗ[R] S₁ →ₗ[R] S₁
  /-- Degree-`(0, -2)` action bracket `S⁰ × S⁻² → S⁻²`. -/
  b₀₂ : S₀ →ₗ[R] S₂ →ₗ[R] S₂
  /-- Degree-`(-1, -1)` symmetric bracket `S⁻¹ × S⁻¹ → S⁻²`. -/
  b₁₁ : S₁ →ₗ[R] S₁ →ₗ[R] S₂
  /-- Cochain condition `d₁ ∘ d₂ = 0`. -/
  d₁_comp_d₂ : ∀ w : S₂, d₁ (d₂ w) = 0
  /-- Alternating axiom for the degree-`0` Lie bracket `b₀₀`. -/
  b₀₀_self : ∀ a : S₀, b₀₀ a a = 0
  /-- Jacobi identity for the degree-`0` Lie bracket `b₀₀`. -/
  b₀₀_jacobi : ∀ a b c : S₀, jacobiator b₀₀ a b c = 0
  /-- Lie representation law of `(S⁰, b₀₀)` on `S⁻¹` via `b₀₁`. -/
  b₀₁_lie : ∀ (a b : S₀) (x : S₁), b₀₁ (b₀₀ a b) x = b₀₁ a (b₀₁ b x) - b₀₁ b (b₀₁ a x)
  /-- Lie representation law of `(S⁰, b₀₀)` on `S⁻²` via `b₀₂`. -/
  b₀₂_lie : ∀ (a b : S₀) (w : S₂), b₀₂ (b₀₀ a b) w = b₀₂ a (b₀₂ b w) - b₀₂ b (b₀₂ a w)
  /-- Koszul symmetry of the odd-degree bracket `b₁₁ : S⁻¹ × S⁻¹ → S⁻²`. -/
  b₁₁_symm : ∀ x y : S₁, b₁₁ x y = b₁₁ y x
  /-- Derivation compatibility of the `S⁰`-actions `b₀₁, b₀₂` with `b₁₁`. -/
  b₁₁_leibniz_act : ∀ (a : S₀) (x y : S₁), b₀₂ a (b₁₁ x y) = b₁₁ (b₀₁ a x) y + b₁₁ x (b₀₁ a y)
  /-- Graded Leibniz rule in degrees `(0, -2)`. -/
  d₂_b₀₂ : ∀ (a : S₀) (w : S₂), d₂ (b₀₂ a w) = b₀₁ a (d₂ w)
  /-- Graded Leibniz rule in degrees `(0, -1)`. -/
  d₁_b₀₁ : ∀ (a : S₀) (x : S₁), d₁ (b₀₁ a x) = b₀₀ a (d₁ x)
  /-- Graded Leibniz rule in degrees `(-1, -1)`: `d₂{x, y} = {d₁ x, y} + {d₁ y, x}`. -/
  d₂_b₁₁ : ∀ x y : S₁, d₂ (b₁₁ x y) = b₀₁ (d₁ x) y + b₀₁ (d₁ y) x
  /-- Graded Leibniz rule in degrees `(-1, -2)`: `0 = d{x, w} = {d₁ x, w} - {x, d₂ w}`. -/
  b₀₂_d₁_eq_b₁₁_d₂ : ∀ (x : S₁) (w : S₂), b₀₂ (d₁ x) w = b₁₁ x (d₂ w)

section ThreeTermGrading

variable (R S₂ S₁ S₀ : Type*) [CommRing R]
  [AddCommGroup S₂] [Module R S₂] [AddCommGroup S₁] [Module R S₁] [AddCommGroup S₀] [Module R S₀]

/-- Canonical `ℤ`-grading on `S₂ × S₁ × S₀` in degrees `-2, -1, 0` (`⊥` elsewhere). -/
def threeTermGrading (p : ℤ) : Submodule R (S₂ × S₁ × S₀) :=
  if p = -2 then LinearMap.ker (LinearMap.snd R S₂ (S₁ × S₀))
  else if p = -1 then LinearMap.ker (LinearMap.fst R S₂ (S₁ × S₀)) ⊓
    LinearMap.ker ((LinearMap.snd R S₁ S₀).comp (LinearMap.snd R S₂ (S₁ × S₀)))
  else if p = 0 then LinearMap.ker (LinearMap.fst R S₂ (S₁ × S₀)) ⊓
    LinearMap.ker ((LinearMap.fst R S₁ S₀).comp (LinearMap.snd R S₂ (S₁ × S₀)))
  else ⊥

end ThreeTermGrading

section ThreeTermRealization

variable {R S₂ S₁ S₀ : Type*} [CommRing R]
  [AddCommGroup S₂] [Module R S₂] [AddCommGroup S₁] [Module R S₁] [AddCommGroup S₀] [Module R S₀]

/-- Definitional formula for `TauCeti.threeTermGrading`. -/
theorem threeTermGrading_def (p : ℤ) :
    threeTermGrading R S₂ S₁ S₀ p =
      if p = -2 then LinearMap.ker (LinearMap.snd R S₂ (S₁ × S₀))
      else if p = -1 then LinearMap.ker (LinearMap.fst R S₂ (S₁ × S₀)) ⊓
        LinearMap.ker ((LinearMap.snd R S₁ S₀).comp (LinearMap.snd R S₂ (S₁ × S₀)))
      else if p = 0 then LinearMap.ker (LinearMap.fst R S₂ (S₁ × S₀)) ⊓
        LinearMap.ker ((LinearMap.fst R S₁ S₀).comp (LinearMap.snd R S₂ (S₁ × S₀)))
      else ⊥ := rfl

@[simp, grind =] theorem mem_threeTermGrading_neg_two {u : S₂ × S₁ × S₀} :
    u ∈ threeTermGrading R S₂ S₁ S₀ (-2) ↔ u.2.1 = 0 ∧ u.2.2 = 0 := by
  simp [threeTermGrading_def, Prod.ext_iff]

@[simp, grind =] theorem mem_threeTermGrading_neg_one {u : S₂ × S₁ × S₀} :
    u ∈ threeTermGrading R S₂ S₁ S₀ (-1) ↔ u.1 = 0 ∧ u.2.2 = 0 := by simp [threeTermGrading_def]

@[simp, grind =] theorem mem_threeTermGrading_zero {u : S₂ × S₁ × S₀} :
    u ∈ threeTermGrading R S₂ S₁ S₀ 0 ↔ u.1 = 0 ∧ u.2.1 = 0 := by simp [threeTermGrading_def]

/-- Outside degrees `-2, -1, 0`, `threeTermGrading` is `⊥`. -/
theorem threeTermGrading_eq_bot {p : ℤ} (hp2 : p ≠ -2) (hp1 : p ≠ -1) (hp0 : p ≠ 0) :
    threeTermGrading R S₂ S₁ S₀ p = ⊥ := by simp [threeTermGrading_def, hp2, hp1, hp0]

variable (R S₂ S₁ S₀) in
/-- Direct-sum decomposition of `S₂ × S₁ × S₀` into `threeTermGrading R S₂ S₁ S₀`. -/
@[instance_reducible]
noncomputable def threeTermDecomposition :
    DirectSum.Decomposition (threeTermGrading R S₂ S₁ S₀) :=
  let G := threeTermGrading R S₂ S₁ S₀
  let proj₂ : (S₂ × S₁ × S₀) →ₗ[R] ↥(G (-2)) :=
    ⟨⟨fun u ↦ ⟨(u.1, 0, 0), by simp [G]⟩, fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩,
      fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩
  let proj₁ : (S₂ × S₁ × S₀) →ₗ[R] ↥(G (-1)) :=
    ⟨⟨fun u ↦ ⟨(0, u.2.1, 0), by simp [G]⟩, fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩,
      fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩
  let proj₀ : (S₂ × S₁ × S₀) →ₗ[R] ↥(G 0) :=
    ⟨⟨fun u ↦ ⟨(0, 0, u.2.2), by simp [G]⟩, fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩,
      fun _ _ ↦ Subtype.ext (by ext <;> simp)⟩
  let dec : (S₂ × S₁ × S₀) →ₗ[R] ⨁ p : ℤ, ↥(G p) :=
    (DirectSum.lof R ℤ (fun p ↦ ↥(G p)) (-2)).comp proj₂ +
      (DirectSum.lof R ℤ (fun p ↦ ↥(G p)) (-1)).comp proj₁ +
      (DirectSum.lof R ℤ (fun p ↦ ↥(G p)) 0).comp proj₀
  DirectSum.Decomposition.ofLinearMap G dec
    (LinearMap.ext fun _ ↦ by ext <;> simp [dec, proj₂, proj₁, proj₀])
    (DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun u ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      rcases eq_or_ne p (-2) with rfl | hp2
      · obtain ⟨h1, h0⟩ := mem_threeTermGrading_neg_two.mp u.2
        simp [dec, show proj₂ u.1 = u from Subtype.ext (by ext <;> simp [proj₂, h1, h0]),
          show proj₁ u.1 = 0 from Subtype.ext (by ext <;> simp [proj₁, h1]),
          show proj₀ u.1 = 0 from Subtype.ext (by ext <;> simp [proj₀, h0])]
      · rcases eq_or_ne p (-1) with rfl | hp1
        · obtain ⟨h2, h0⟩ := mem_threeTermGrading_neg_one.mp u.2
          simp [dec, show proj₂ u.1 = 0 from Subtype.ext (by ext <;> simp [proj₂, h2]),
            show proj₁ u.1 = u from Subtype.ext (by ext <;> simp [proj₁, h2, h0]),
            show proj₀ u.1 = 0 from Subtype.ext (by ext <;> simp [proj₀, h0])]
        · rcases eq_or_ne p 0 with rfl | hp0
          · obtain ⟨h2, h1⟩ := mem_threeTermGrading_zero.mp u.2
            simp [dec, show proj₂ u.1 = 0 from Subtype.ext (by ext <;> simp [proj₂, h2]),
              show proj₁ u.1 = 0 from Subtype.ext (by ext <;> simp [proj₁, h1]),
              show proj₀ u.1 = u from Subtype.ext (by ext <;> simp [proj₀, h2, h1])]
          · have hu : u = 0 := Subtype.ext
              ((Submodule.eq_bot_iff _).mp (threeTermGrading_eq_bot hp2 hp1 hp0) u.1 u.2)
            subst hu; simp)

namespace ThreeTermDGLA

private lemma b₀₀_skew (D : ThreeTermDGLA R S₂ S₁ S₀) (a b : S₀) : D.b₀₀ b a = -D.b₀₀ a b := by
  have h0 : D.b₀₀ (a + b) (a + b) = 0 := D.b₀₀_self (a + b)
  simp only [map_add, LinearMap.add_apply, D.b₀₀_self] at h0
  exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h0)

private lemma b₀₀_leibniz (D : ThreeTermDGLA R S₂ S₁ S₀) (a b c : S₀) :
    D.b₀₀ a (D.b₀₀ b c) = D.b₀₀ (D.b₀₀ a b) c + D.b₀₀ b (D.b₀₀ a c) := by
  have hj := D.b₀₀_jacobi a b c
  rw [jacobiator_eq_leibniz_sub D.b₀₀_self, sub_sub, sub_eq_zero] at hj; exact hj

/-- The image of `D.d₂` is contained in the kernel of `D.d₁`. -/
theorem range_d₂_le_ker_d₁ (D : ThreeTermDGLA R S₂ S₁ S₀) :
    LinearMap.range D.d₂ ≤ LinearMap.ker D.d₁ := by rintro _ ⟨w, rfl⟩; exact D.d₁_comp_d₂ w

/-- The total degree-`+1` differential `(w, x, a) ↦ (0, D.d₂ w, D.d₁ x)` on `S₂ × S₁ × S₀`. -/
def totalDiff (D : ThreeTermDGLA R S₂ S₁ S₀) : (S₂ × S₁ × S₀) →ₗ[R] (S₂ × S₁ × S₀) where
  toFun u := (0, D.d₂ u.1, D.d₁ u.2.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Definitional formula for `ThreeTermDGLA.totalDiff`. -/
theorem totalDiff_def (D : ThreeTermDGLA R S₂ S₁ S₀) (u : S₂ × S₁ × S₀) :
    D.totalDiff u = (0, D.d₂ u.1, D.d₁ u.2.1) := rfl

@[simp, grind =] theorem totalDiff_apply (D : ThreeTermDGLA R S₂ S₁ S₀) (w : S₂) (x : S₁) (a : S₀) :
    D.totalDiff (w, x, a) = (0, D.d₂ w, D.d₁ x) := rfl

/-- The total graded Lie bracket on `S₂ × S₁ × S₀` assembled from `b₀₀, b₀₁, b₀₂, b₁₁`. -/
def totalBracket (D : ThreeTermDGLA R S₂ S₁ S₀) :
    (S₂ × S₁ × S₀) →ₗ[R] (S₂ × S₁ × S₀) →ₗ[R] (S₂ × S₁ × S₀) :=
  LinearMap.mk₂ R
    (fun u v ↦ (D.b₀₂ u.2.2 v.1 - D.b₀₂ v.2.2 u.1 + D.b₁₁ u.2.1 v.2.1,
      D.b₀₁ u.2.2 v.2.1 - D.b₀₁ v.2.2 u.2.1, D.b₀₀ u.2.2 v.2.2))
    (fun _ _ _ ↦ by ext <;> simp <;> abel) (fun _ _ _ ↦ by ext <;> simp [smul_sub, smul_add])
    (fun _ _ _ ↦ by ext <;> simp <;> abel) (fun _ _ _ ↦ by ext <;> simp [smul_sub, smul_add])

/-- Definitional formula for `ThreeTermDGLA.totalBracket`. -/
theorem totalBracket_def (D : ThreeTermDGLA R S₂ S₁ S₀) (u v : S₂ × S₁ × S₀) :
    D.totalBracket u v = (D.b₀₂ u.2.2 v.1 - D.b₀₂ v.2.2 u.1 + D.b₁₁ u.2.1 v.2.1,
      D.b₀₁ u.2.2 v.2.1 - D.b₀₁ v.2.2 u.2.1, D.b₀₀ u.2.2 v.2.2) := rfl

@[simp, grind =] theorem totalBracket_apply (D : ThreeTermDGLA R S₂ S₁ S₀)
    (w₁ : S₂) (x₁ : S₁) (a₁ : S₀) (w₂ : S₂) (x₂ : S₁) (a₂ : S₀) :
    D.totalBracket (w₁, x₁, a₁) (w₂, x₂, a₂) =
      (D.b₀₂ a₁ w₂ - D.b₀₂ a₂ w₁ + D.b₁₁ x₁ x₂, D.b₀₁ a₁ x₂ - D.b₀₁ a₂ x₁, D.b₀₀ a₁ a₂) := rfl

private lemma decomp_hom {p : ℤ} {u : S₂ × S₁ × S₀} (hu : u ∈ threeTermGrading R S₂ S₁ S₀ p) :
    (p = -2 ∧ ∃ w : S₂, u = (w, 0, 0)) ∨ (p = -1 ∧ ∃ x : S₁, u = (0, x, 0)) ∨
    (p = 0 ∧ ∃ a : S₀, u = (0, 0, a)) ∨ u = 0 := by
  rcases eq_or_ne p (-2) with rfl | hp2
  · obtain ⟨h1, h0⟩ := mem_threeTermGrading_neg_two.mp hu
    exact Or.inl ⟨rfl, u.1, by ext <;> simp [h1, h0]⟩
  · rcases eq_or_ne p (-1) with rfl | hp1
    · obtain ⟨h2, h0⟩ := mem_threeTermGrading_neg_one.mp hu
      exact Or.inr <| Or.inl ⟨rfl, u.2.1, by ext <;> simp [h2, h0]⟩
    · rcases eq_or_ne p 0 with rfl | hp0
      · obtain ⟨h2, h1⟩ := mem_threeTermGrading_zero.mp hu
        exact Or.inr <| Or.inr <| Or.inl ⟨rfl, u.2.2, by ext <;> simp [h2, h1]⟩
      · exact Or.inr <| Or.inr <| Or.inr
          ((Submodule.eq_bot_iff _).mp (threeTermGrading_eq_bot hp2 hp1 hp0) u hu)

private lemma negOnePow_two : (2 : ℤ).negOnePow = 1 := by decide

/-- Every `D : ThreeTermDGLA R S₂ S₁ S₀` equips `S₂ × S₁ × S₀` with `TauCeti.IsGradedLieAlgebra`. -/
theorem isGradedLieAlgebra (D : ThreeTermDGLA R S₂ S₁ S₀) :
    IsGradedLieAlgebra (threeTermGrading R S₂ S₁ S₀) 0 D.totalBracket where
  bracket_mem {p q u v} hu hv := by
    rcases decomp_hom hu with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | rfl <;>
      rcases decomp_hom hv with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | rfl <;>
      simp [threeTermGrading_def]
  skew {p q u v} hu hv := by
    rcases decomp_hom hu with ⟨rfl, w₁, rfl⟩ | ⟨rfl, x₁, rfl⟩ | ⟨rfl, a₁, rfl⟩ | rfl <;>
      rcases decomp_hom hv with ⟨rfl, w₂, rfl⟩ | ⟨rfl, x₂, rfl⟩ | ⟨rfl, a₂, rfl⟩ | rfl <;>
      try (simp; done)
    · simp [D.b₁₁_symm x₂ x₁]
    · simp [D.b₀₀_skew a₂ a₁]
  jacobi {p q r u v t} hu hv ht := by
    rcases decomp_hom hu with ⟨rfl, w₁, rfl⟩ | ⟨rfl, x₁, rfl⟩ | ⟨rfl, a₁, rfl⟩ | rfl <;>
      rcases decomp_hom hv with ⟨rfl, w₂, rfl⟩ | ⟨rfl, x₂, rfl⟩ | ⟨rfl, a₂, rfl⟩ | rfl <;>
      rcases decomp_hom ht with ⟨rfl, w₃, rfl⟩ | ⟨rfl, x₃, rfl⟩ | ⟨rfl, a₃, rfl⟩ | rfl <;>
      try (simp; done)
    · ext <;> simp [D.b₀₂_lie a₂ a₃ w₁]; abel
    · ext <;> simp [D.b₁₁_leibniz_act a₃ x₁ x₂, D.b₁₁_symm x₂]
    · ext <;> simp [D.b₁₁_leibniz_act a₂ x₁ x₃]
    · ext <;> simp [D.b₀₁_lie a₂ a₃ x₁]; abel
    · ext <;> simp [D.b₀₂_lie a₁ a₃ w₂]; abel
    · ext <;> simp [D.b₁₁_leibniz_act a₁ x₂ x₃]
    · ext <;> simp [D.b₀₁_lie a₁ a₃ x₂]; abel
    · ext <;> simp [D.b₀₂_lie a₁ a₂ w₃]
    · ext <;> simp [D.b₀₁_lie a₁ a₂ x₃]
    · ext <;> simp [D.b₀₀_leibniz a₁ a₂ a₃]

/-- **Bridge to `TauCeti.IsDGLieAlgebra`**: every `D` equips `S₂ × S₁ × S₀` with a degree-`0`
differential graded Lie algebra structure. -/
theorem isDGLieAlgebra (D : ThreeTermDGLA R S₂ S₁ S₀) :
    IsDGLieAlgebra (threeTermGrading R S₂ S₁ S₀) 0 D.totalBracket D.totalDiff where
  __ := D.isGradedLieAlgebra
  map_mem {p u} hu := by
    rcases decomp_hom hu with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | rfl <;>
      simp [threeTermGrading_def]
  sq_zero u := by rcases u with ⟨w, x, a⟩; simp [D.d₁_comp_d₂]
  leibniz {p u} hu v := by
    rcases v with ⟨w₂, x₂, a₂⟩
    rcases decomp_hom hu with ⟨rfl, w₁, rfl⟩ | ⟨rfl, x₁, rfl⟩ | ⟨rfl, a₁, rfl⟩ | rfl
    · ext <;> simp [negOnePow_two, D.d₂_b₀₂, D.b₁₁_symm (D.d₂ w₁) x₂, D.b₀₂_d₁_eq_b₁₁_d₂]
    · refine Prod.ext (by simp [D.b₀₂_d₁_eq_b₁₁_d₂])
        (Prod.ext (by simp [D.d₂_b₁₁]) (by simp [D.d₁_b₀₁, D.b₀₀_skew a₂ (D.d₁ x₁)]))
    · ext <;> simp [D.d₂_b₀₂, D.d₁_b₀₁]
    · simp

end ThreeTermDGLA

end ThreeTermRealization

/-! ### 3. Ginzburg--Roytenberg--Weinstein correspondence -/

section GinzburgCorrespondence

namespace ThreeTermDGLA

section Converse

variable {R S₂ S₁ S₀ : Type*} [CommRing R]
  [AddCommGroup S₂] [Module R S₂] [AddCommGroup S₁] [Module R S₁] [AddCommGroup S₀] [Module R S₀]

/-- Skew-symmetrized bracket `D.quasiBracket x y = ⅟2 • (D.b₀₁ (D.d₁ x) y - D.b₀₁ (D.d₁ y) x)`. -/
def quasiBracket (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)] : S₁ →ₗ[R] S₁ →ₗ[R] S₁ :=
  (⅟(2 : R)) • (D.b₀₁.comp D.d₁ - (D.b₀₁.comp D.d₁).flip)

/-- Definitional formula for `ThreeTermDGLA.quasiBracket`. -/
theorem quasiBracket_def (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)] :
    D.quasiBracket = (⅟(2 : R)) • (D.b₀₁.comp D.d₁ - (D.b₀₁.comp D.d₁).flip) := rfl

@[simp, grind =] theorem quasiBracket_apply (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)]
    (x y : S₁) : D.quasiBracket x y = ⅟(2 : R) • (D.b₀₁ (D.d₁ x) y - D.b₀₁ (D.d₁ y) x) := rfl

/-- Diagonal vanishing of `D.quasiBracket`. -/
@[grind =] theorem quasiBracket_self (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)]
    (x : S₁) : D.quasiBracket x x = 0 := by simp

/-- Skew-symmetry of `D.quasiBracket`. -/
theorem quasiBracket_skew (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)] (x y : S₁) :
    D.quasiBracket y x = -D.quasiBracket x y := by
  simp only [quasiBracket_apply, ← smul_neg, neg_sub]

/-- Decomposition `D.b₀₁ (D.d₁ x) y = D.quasiBracket x y + ⅟(2 : R) • D.d₂ (D.b₁₁ x y)`. -/
theorem b₀₁_d₁_eq_quasiBracket_add (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)] (x y : S₁) :
    D.b₀₁ (D.d₁ x) y = D.quasiBracket x y + ⅟(2 : R) • D.d₂ (D.b₁₁ x y) := by
  rw [quasiBracket_apply, D.d₂_b₁₁, ← smul_add, sub_add_add_cancel, ← two_smul R, smul_smul,
    invOf_mul_self, one_smul]

/-- `D.d₁` intertwines `D.quasiBracket` on `S₁` with `D.b₀₀` on `S₀`. -/
theorem d₁_quasiBracket (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)] (x y : S₁) :
    D.d₁ (D.quasiBracket x y) = D.b₀₀ (D.d₁ x) (D.d₁ y) := by
  simpa [D.d₁_b₀₁, D.d₁_comp_d₂] using (congrArg D.d₁ (D.b₀₁_d₁_eq_quasiBracket_add x y)).symm

/-- When `S₂` is central, `D.b₁₁` vanishes on `LinearMap.range D.d₂` on the right. -/
theorem b₁₁_d₂_right (D : ThreeTermDGLA R S₂ S₁ S₀) (hcent : ∀ (a : S₀) (w : S₂), D.b₀₂ a w = 0)
    (x : S₁) (w : S₂) : D.b₁₁ x (D.d₂ w) = 0 := by rw [← D.b₀₂_d₁_eq_b₁₁_d₂, hcent]

private lemma b₁₁_d₂_left (D : ThreeTermDGLA R S₂ S₁ S₀)
    (hcent : ∀ (a : S₀) (w : S₂), D.b₀₂ a w = 0) (w : S₂) (x : S₁) : D.b₁₁ (D.d₂ w) x = 0 := by
  rw [D.b₁₁_symm, D.b₁₁_d₂_right hcent]

private lemma b₀₁_d₂_of_b₀₂_eq_zero (D : ThreeTermDGLA R S₂ S₁ S₀)
    (hcent : ∀ (a : S₀) (w : S₂), D.b₀₂ a w = 0) (a : S₀) (w : S₂) : D.b₀₁ a (D.d₂ w) = 0 := by
  rw [← D.d₂_b₀₂, hcent, map_zero]

/-- **Adjoint invariance of `D.b₁₁` under `D.quasiBracket`** when `∀ a w, D.b₀₂ a w = 0`. -/
theorem b₁₁_quasiBracket_invariance (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)]
    (hcent : ∀ (a : S₀) (w : S₂), D.b₀₂ a w = 0) (x y z : S₁) :
    D.b₁₁ (D.quasiBracket x y) z + D.b₁₁ y (D.quasiBracket x z) = 0 := by
  rw [eq_sub_of_add_eq (D.b₀₁_d₁_eq_quasiBracket_add x y).symm,
    eq_sub_of_add_eq (D.b₀₁_d₁_eq_quasiBracket_add x z).symm]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    D.b₁₁_d₂_left hcent, D.b₁₁_d₂_right hcent, smul_zero, sub_zero]
  rw [← D.b₁₁_leibniz_act, hcent]

private lemma b₁₁_quasiBracket_rotate (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)]
    (hcent : ∀ (a : S₀) (w : S₂), D.b₀₂ a w = 0) (x y z : S₁) :
    D.b₁₁ x (D.quasiBracket y z) = D.b₁₁ (D.quasiBracket x y) z := by
  have h1 := D.b₁₁_quasiBracket_invariance hcent y z x
  rw [D.b₁₁_symm (D.quasiBracket y z) x, D.quasiBracket_skew x y, map_neg, add_neg_eq_zero] at h1
  rw [h1, D.b₁₁_symm]

/-- **Exact Ginzburg Jacobi defect formula**: for `D` with `[Invertible (2 : R)]` and central `S₂`,
`jacobiator D.quasiBracket x y z = -(⅟(2 : R)) • D.d₂ (D.b₁₁ (D.quasiBracket x y) z)`. -/
theorem jacobiator_quasiBracket (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)]
    (hcent : ∀ (a : S₀) (w : S₂), D.b₀₂ a w = 0) (x y z : S₁) :
    jacobiator D.quasiBracket x y z = -(⅟(2 : R)) • D.d₂ (D.b₁₁ (D.quasiBracket x y) z) := by
  have hstep : ∀ u v t : S₁, D.quasiBracket u (D.quasiBracket v t) =
      D.b₀₁ (D.d₁ u) (D.b₀₁ (D.d₁ v) t) - ⅟(2 : R) • D.d₂ (D.b₁₁ u (D.quasiBracket v t)) :=
    fun u v t ↦ by
      rw [eq_sub_of_add_eq (D.b₀₁_d₁_eq_quasiBracket_add u (D.quasiBracket v t)).symm,
        eq_sub_of_add_eq (D.b₀₁_d₁_eq_quasiBracket_add v t).symm, map_sub, map_smul,
        D.b₀₁_d₂_of_b₀₂_eq_zero hcent, smul_zero, sub_zero]
  have hzx : D.b₀₁ (D.d₁ z) (D.b₀₁ (D.d₁ x) y) = -D.b₀₁ (D.d₁ z) (D.b₀₁ (D.d₁ y) x) := by
    rw [eq_sub_of_add_eq (D.d₂_b₁₁ x y).symm, map_sub, D.b₀₁_d₂_of_b₀₂_eq_zero hcent, zero_sub]
  have hsum_b01 : D.b₀₁ (D.d₁ x) (D.b₀₁ (D.d₁ y) z) + D.b₀₁ (D.d₁ y) (D.b₀₁ (D.d₁ z) x) +
      D.b₀₁ (D.d₁ z) (D.b₀₁ (D.d₁ x) y) = D.d₂ (D.b₁₁ (D.quasiBracket x y) z) := by
    have hxy : D.b₀₁ (D.d₁ x) (D.b₀₁ (D.d₁ y) z) = D.b₀₁ (D.d₁ x) (D.quasiBracket y z) := by
      rw [D.b₀₁_d₁_eq_quasiBracket_add y z, map_add, map_smul,
        D.b₀₁_d₂_of_b₀₂_eq_zero hcent, smul_zero, add_zero]
    have hyz : D.b₀₁ (D.d₁ y) (D.b₀₁ (D.d₁ z) x) + D.b₀₁ (D.d₁ z) (D.b₀₁ (D.d₁ x) y) =
        D.b₀₁ (D.d₁ (D.quasiBracket y z)) x := by
      rw [hzx, ← sub_eq_add_neg, ← D.b₀₁_lie, ← D.d₁_quasiBracket]
    rw [add_assoc, hyz, hxy, ← D.d₂_b₁₁, D.b₁₁_quasiBracket_rotate hcent]
  have hr1 := D.b₁₁_quasiBracket_rotate hcent x y z
  have hr2 : D.b₁₁ y (D.quasiBracket z x) = D.b₁₁ (D.quasiBracket x y) z := by
    rw [D.b₁₁_quasiBracket_rotate hcent y z x, D.b₁₁_symm, hr1]
  rw [jacobiator_def, hstep x y z, hstep y z x, hstep z x y, hr1, hr2,
    D.b₁₁_symm z (D.quasiBracket x y)]
  have hsub : ∀ a b d c : S₁, (a - c) + (b - c) + (d - c) = (a + b + d) - (c + c) - c :=
    fun _ _ _ _ ↦ by abel
  have htwo : ⅟(2 : R) • D.d₂ (D.b₁₁ (D.quasiBracket x y) z) +
      ⅟(2 : R) • D.d₂ (D.b₁₁ (D.quasiBracket x y) z) = D.d₂ (D.b₁₁ (D.quasiBracket x y) z) := by
    rw [← two_smul R, smul_smul, mul_invOf_self, one_smul]
  rw [hsub, hsum_b01, htwo, sub_self, zero_sub, neg_smul]

/-- Under `hcent`, `D.quasiBracket` is a quasi-Lie bracket relative to `LinearMap.range D.d₂`. -/
theorem isQuasiLieBracket_range_d₂ (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)]
    (hcent : ∀ (a : S₀) (w : S₂), D.b₀₂ a w = 0) :
    IsQuasiLieBracket D.quasiBracket (LinearMap.range D.d₂) := by
  refine ⟨D.quasiBracket_self, ?_, fun x y z ↦ ?_⟩
  · rintro _ ⟨w, rfl⟩ x
    rw [quasiBracket_apply, D.d₁_comp_d₂, map_zero, LinearMap.zero_apply,
      D.b₀₁_d₂_of_b₀₂_eq_zero hcent, sub_self, smul_zero]
  · rw [D.jacobiator_quasiBracket hcent]
    exact ⟨-(⅟(2 : R)) • D.b₁₁ (D.quasiBracket x y) z, by simp⟩

/-- **Sharp criterion** for `IsQuasiLieBracket D.quasiBracket (ker D.d₁)` under `hcent`. -/
theorem isQuasiLieBracket_ker_d₁_iff (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)]
    (hcent : ∀ (a : S₀) (w : S₂), D.b₀₂ a w = 0) :
    IsQuasiLieBracket D.quasiBracket (LinearMap.ker D.d₁) ↔
      ∀ z ∈ LinearMap.ker D.d₁, ∀ x : S₁, D.d₂ (D.b₁₁ z x) = 0 := by
  constructor
  · intro h z hz x
    have hcz := h.central_left hz x
    rw [quasiBracket_apply, LinearMap.mem_ker.mp hz, map_zero, LinearMap.zero_apply, zero_sub,
      smul_neg, neg_eq_zero] at hcz
    have hb : D.b₀₁ (D.d₁ x) z = 0 := by simpa [smul_smul] using congrArg ((2 : R) • ·) hcz
    rw [D.d₂_b₁₁, LinearMap.mem_ker.mp hz, map_zero, LinearMap.zero_apply, zero_add, hb]
  · intro hker
    refine (D.isQuasiLieBracket_range_d₂ hcent).mono D.range_d₂_le_ker_d₁ fun z hz x ↦ ?_
    have hd := D.d₂_b₁₁ z x
    rw [hker z hz x, LinearMap.mem_ker.mp hz, map_zero, LinearMap.zero_apply, zero_add] at hd
    rw [quasiBracket_apply, LinearMap.mem_ker.mp hz, map_zero, LinearMap.zero_apply, ← hd,
      sub_self, smul_zero]

/-- If `D.b₁₁` vanishes on `LinearMap.ker D.d₁`, `D.quasiBracket` is quasi-Lie for `ker D.d₁`. -/
theorem isQuasiLieBracket_ker_d₁_of_b₁₁_ker (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)]
    (hcent : ∀ (a : S₀) (w : S₂), D.b₀₂ a w = 0)
    (hker : ∀ z ∈ LinearMap.ker D.d₁, ∀ x : S₁, D.b₁₁ z x = 0) :
    IsQuasiLieBracket D.quasiBracket (LinearMap.ker D.d₁) :=
  (D.isQuasiLieBracket_ker_d₁_iff hcent).mpr fun z hz x ↦ by simp [hker z hz x]

/-- If `D` is exact in degree `-1`, `D.quasiBracket` is quasi-Lie for `LinearMap.ker D.d₁`. -/
theorem isQuasiLieBracket_ker_d₁_of_exact (D : ThreeTermDGLA R S₂ S₁ S₀) [Invertible (2 : R)]
    (hcent : ∀ (a : S₀) (w : S₂), D.b₀₂ a w = 0)
    (hexact : LinearMap.ker D.d₁ ≤ LinearMap.range D.d₂) :
    IsQuasiLieBracket D.quasiBracket (LinearMap.ker D.d₁) :=
  D.isQuasiLieBracket_ker_d₁_of_b₁₁_ker hcent fun _ hz x ↦ by
    obtain ⟨w, rfl⟩ := hexact hz; exact D.b₁₁_d₂_left hcent w x

end Converse

section Forward

variable {R W L G : Type*} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup W] [Module R W] [AddCommGroup L] [Module R L] [AddCommGroup G] [Module R G]

/-- **Forward Ginzburg--Roytenberg--Weinstein construction**: builds `ThreeTermDGLA R W L G` from
`d₂, d₁`, `IsQuasiLieBracket B (ker d₁)`, and an invariant form `pair` vanishing on `ker d₁`. -/
noncomputable def ofQuasiLie (d₂ : W →ₗ[R] L) (d₁ : L →ₗ[R] G) (hd₁ : Function.Surjective d₁)
    (hd₁₂ : ∀ w : W, d₁ (d₂ w) = 0) (B : L →ₗ[R] L →ₗ[R] L)
    (hB : IsQuasiLieBracket B (LinearMap.ker d₁)) (pair : L →ₗ[R] L →ₗ[R] W)
    (hpair_symm : ∀ x y : L, pair x y = pair y x)
    (hpair_ker : ∀ z ∈ LinearMap.ker d₁, ∀ x : L, pair z x = 0)
    (hpair_inv : ∀ x y z : L, pair (B x y) z + pair y (B x z) = 0)
    (hjac : ∀ x y z : L, jacobiator B x y z = -(⅟(2 : R)) • d₂ (pair (B x y) z)) :
    ThreeTermDGLA R W L G :=
  let e : (L ⧸ LinearMap.ker d₁) ≃ₗ[R] G := LinearMap.quotKerEquivOfSurjective d₁ hd₁
  have he_mk : ∀ x : L, e (Submodule.Quotient.mk x) = d₁ x := fun x ↦ by simp [e]
  have he_symm : ∀ x : L, e.symm (d₁ x) = Submodule.Quotient.mk x :=
    fun x ↦ e.symm_apply_eq.mpr (he_mk x).symm
  let rawAct : L →ₗ[R] L →ₗ[R] L := B + (⅟(2 : R)) • (LinearMap.llcomp R L W L d₂ ∘ₗ pair)
  have hraw_ker : LinearMap.ker d₁ ≤ LinearMap.ker rawAct := fun z hz ↦
    LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦ by
      simp [rawAct, hB.central_left hz y, hpair_ker z hz y]
  let b₀₁ : G →ₗ[R] L →ₗ[R] L := ((LinearMap.ker d₁).liftQ rawAct hraw_ker) ∘ₗ e.symm.toLinearMap
  have hb₀₁_d₁ : ∀ x y : L, b₀₁ (d₁ x) y = B x y + ⅟(2 : R) • d₂ (pair x y) :=
    fun x y ↦ by simp [b₀₁, he_symm, rawAct]
  let b₀₀ : G →ₗ[R] G →ₗ[R] G :=
    (LinearMap.llcomp R (L ⧸ LinearMap.ker d₁) (L ⧸ LinearMap.ker d₁) G e.toLinearMap ∘ₗ
      quotientBracket hB ∘ₗ e.symm.toLinearMap).compl₂ e.symm.toLinearMap
  have hb₀₀_d₁ : ∀ x y : L, b₀₀ (d₁ x) (d₁ y) = d₁ (B x y) :=
    fun x y ↦ by simp [b₀₀, he_symm, he_mk]
  have hb₀₁_d₂ : ∀ (x : L) (w : W), b₀₁ (d₁ x) (d₂ w) = 0 := fun x w ↦ by
    have hm : d₂ w ∈ LinearMap.ker d₁ := hd₁₂ w
    rw [hb₀₁_d₁, hB.central_right x hm, hpair_symm x, hpair_ker _ hm x, map_zero, smul_zero,
      add_zero]
  { d₂ := d₂
    d₁ := d₁
    b₀₀ := b₀₀
    b₀₁ := b₀₁
    b₀₂ := 0
    b₁₁ := pair
    d₁_comp_d₂ := hd₁₂
    b₀₀_self := fun a ↦ by obtain ⟨x, rfl⟩ := hd₁ a; rw [hb₀₀_d₁, hB.map_self, map_zero]
    b₀₀_jacobi := fun a b c ↦ by
      obtain ⟨x, rfl⟩ := hd₁ a; obtain ⟨y, rfl⟩ := hd₁ b; obtain ⟨z, rfl⟩ := hd₁ c
      rw [jacobiator_def]; simp only [hb₀₀_d₁, ← map_add]
      exact LinearMap.mem_ker.mp (hB.jacobiator_mem x y z)
    b₀₁_lie := fun a b z ↦ by
      obtain ⟨x, rfl⟩ := hd₁ a; obtain ⟨y, rfl⟩ := hd₁ b
      rw [hb₀₀_d₁, hb₀₁_d₁ (B x y) z, hb₀₁_d₁ y z, map_add, map_smul, hb₀₁_d₂ x (pair y z),
        smul_zero, add_zero, hb₀₁_d₁ x (B y z), hb₀₁_d₁ x z, map_add, map_smul,
        hb₀₁_d₂ y (pair x z), smul_zero, add_zero, hb₀₁_d₁ y (B x z)]
      have hrot : pair x (B y z) = pair (B x y) z := by
        have h1 := hpair_inv y z x
        rw [hpair_symm (B y z) x, hB.skew x y, map_neg, add_neg_eq_zero] at h1; rw [h1, hpair_symm]
      have hneg : -pair y (B x z) = pair (B x y) z :=
        (eq_neg_of_add_eq_zero_left (hpair_inv x y z)).symm
      have hleib : B x (B y z) - B y (B x z) - B (B x y) z = jacobiator B x y z := by
        rw [jacobiator_eq_leibniz_sub hB.map_self]; abel
      have hsub : ∀ u₁ u₂ u₃ (w₁ w₂ w₃ : W),
          (u₁ + ⅟(2 : R) • d₂ w₁ - (u₂ + ⅟(2 : R) • d₂ w₂)) - (u₃ + ⅟(2 : R) • d₂ w₃) =
            (u₁ - u₂ - u₃) + ⅟(2 : R) • d₂ (w₁ + (-w₂) - w₃) := fun _ _ _ _ _ _ ↦ by
        simp only [map_add, map_sub, map_neg, smul_add, smul_sub, smul_neg]; abel
      symm; rw [← sub_eq_zero, hsub, hleib, hrot, hneg, add_sub_cancel_right, hjac x y z,
        neg_smul, neg_add_cancel]
    b₀₂_lie := fun _ _ _ ↦ by simp
    b₁₁_symm := hpair_symm
    b₁₁_leibniz_act := fun a x y ↦ by
      obtain ⟨u, rfl⟩ := hd₁ a
      have hm1 : d₂ (pair u x) ∈ LinearMap.ker d₁ := hd₁₂ (pair u x)
      have hm2 : d₂ (pair u y) ∈ LinearMap.ker d₁ := hd₁₂ (pair u y)
      rw [LinearMap.zero_apply, LinearMap.zero_apply, hb₀₁_d₁ u x, hb₀₁_d₁ u y, map_add,
        LinearMap.add_apply, map_smul, LinearMap.smul_apply, hpair_ker _ hm1 y, smul_zero, add_zero,
        map_add, map_smul, hpair_symm x (d₂ (pair u y)), hpair_ker _ hm2 x, smul_zero, add_zero,
        hpair_inv u x y]
    d₂_b₀₂ := fun a w ↦ by obtain ⟨x, rfl⟩ := hd₁ a; simpa using (hb₀₁_d₂ x w).symm
    d₁_b₀₁ := fun a y ↦ by
      obtain ⟨x, rfl⟩ := hd₁ a; rw [hb₀₁_d₁, hb₀₀_d₁, map_add, map_smul, hd₁₂, smul_zero, add_zero]
    d₂_b₁₁ := fun x y ↦ by
      have hadd : ∀ u c : L, (u + c) + (-u + c) = c + c := fun _ _ ↦ by abel
      rw [hb₀₁_d₁ x y, hb₀₁_d₁ y x, hB.skew x y, hpair_symm y x, hadd, ← two_smul R, smul_smul,
        mul_invOf_self, one_smul]
    b₀₂_d₁_eq_b₁₁_d₂ := fun x w ↦ by
      have hm : d₂ w ∈ LinearMap.ker d₁ := hd₁₂ w
      simpa [hpair_symm x] using (hpair_ker _ hm x).symm }

section OfQuasiLieAPI

variable (d₂ : W →ₗ[R] L) (d₁ : L →ₗ[R] G) (hd₁ : Function.Surjective d₁)
  (hd₁₂ : ∀ w : W, d₁ (d₂ w) = 0) (B : L →ₗ[R] L →ₗ[R] L)
  (hB : IsQuasiLieBracket B (LinearMap.ker d₁)) (pair : L →ₗ[R] L →ₗ[R] W)
  (hpair_symm : ∀ x y : L, pair x y = pair y x)
  (hpair_ker : ∀ z ∈ LinearMap.ker d₁, ∀ x : L, pair z x = 0)
  (hpair_inv : ∀ x y z : L, pair (B x y) z + pair y (B x z) = 0)
  (hjac : ∀ x y z : L, jacobiator B x y z = -(⅟(2 : R)) • d₂ (pair (B x y) z))

@[simp, grind =] theorem ofQuasiLie_d₂ :
    (ofQuasiLie d₂ d₁ hd₁ hd₁₂ B hB pair hpair_symm hpair_ker hpair_inv hjac).d₂ = d₂ := by
  unfold ofQuasiLie; rfl

@[simp, grind =] theorem ofQuasiLie_d₁ :
    (ofQuasiLie d₂ d₁ hd₁ hd₁₂ B hB pair hpair_symm hpair_ker hpair_inv hjac).d₁ = d₁ := by
  unfold ofQuasiLie; rfl

@[simp, grind =] theorem ofQuasiLie_b₁₁ :
    (ofQuasiLie d₂ d₁ hd₁ hd₁₂ B hB pair hpair_symm hpair_ker hpair_inv hjac).b₁₁ = pair := by
  unfold ofQuasiLie; rfl

@[simp, grind =] theorem ofQuasiLie_b₀₂ :
    (ofQuasiLie d₂ d₁ hd₁ hd₁₂ B hB pair hpair_symm hpair_ker hpair_inv hjac).b₀₂ = 0 := by
  unfold ofQuasiLie; rfl

@[simp, grind =] theorem ofQuasiLie_b₀₁_d₁ (x y : L) :
    (ofQuasiLie d₂ d₁ hd₁ hd₁₂ B hB pair hpair_symm hpair_ker hpair_inv hjac).b₀₁ (d₁ x) y =
      B x y + ⅟(2 : R) • d₂ (pair x y) := by
  have he : (LinearMap.quotKerEquivOfSurjective d₁ hd₁).symm (d₁ x) = Submodule.Quotient.mk x :=
    (LinearMap.quotKerEquivOfSurjective d₁ hd₁).symm_apply_eq.mpr (by simp)
  unfold ofQuasiLie; dsimp only; simp [he]

@[simp, grind =] theorem ofQuasiLie_b₀₀_d₁ (x y : L) :
    (ofQuasiLie d₂ d₁ hd₁ hd₁₂ B hB pair hpair_symm hpair_ker hpair_inv hjac).b₀₀ (d₁ x) (d₁ y) =
      d₁ (B x y) := by
  have hx : (LinearMap.quotKerEquivOfSurjective d₁ hd₁).symm (d₁ x) = Submodule.Quotient.mk x :=
    (LinearMap.quotKerEquivOfSurjective d₁ hd₁).symm_apply_eq.mpr (by simp)
  have hy : (LinearMap.quotKerEquivOfSurjective d₁ hd₁).symm (d₁ y) = Submodule.Quotient.mk y :=
    (LinearMap.quotKerEquivOfSurjective d₁ hd₁).symm_apply_eq.mpr (by simp)
  unfold ofQuasiLie; dsimp only; simp [hx, hy]

/-- **First round-trip identity**: the induced `quasiBracket` of `ofQuasiLie` recovers `B`. -/
@[simp, grind =] theorem quasiBracket_ofQuasiLie :
    (ofQuasiLie d₂ d₁ hd₁ hd₁₂ B hB pair hpair_symm hpair_ker hpair_inv hjac).quasiBracket = B := by
  ext x y
  rw [quasiBracket_apply, ofQuasiLie_d₁, ofQuasiLie_b₀₁_d₁, ofQuasiLie_b₀₁_d₁, hB.skew x y,
    hpair_symm y x, add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_smul R, smul_smul,
    invOf_mul_self, one_smul]

end OfQuasiLieAPI

/-- **Second round-trip identity**: `ofQuasiLie` recovers `D` when `D.d₁` is surjective, `W` is
central, and `D.b₁₁` vanishes on `LinearMap.ker D.d₁`. -/
theorem ofQuasiLie_quasiBracket (D : ThreeTermDGLA R W L G) (hd₁ : Function.Surjective D.d₁)
    (hcent : ∀ (a : G) (w : W), D.b₀₂ a w = 0)
    (hker : ∀ z ∈ LinearMap.ker D.d₁, ∀ x : L, D.b₁₁ z x = 0) :
    ofQuasiLie D.d₂ D.d₁ hd₁ D.d₁_comp_d₂ D.quasiBracket
      (D.isQuasiLieBracket_ker_d₁_of_b₁₁_ker hcent hker) D.b₁₁ D.b₁₁_symm hker
      (D.b₁₁_quasiBracket_invariance hcent) (D.jacobiator_quasiBracket hcent) = D := by
  ext
  · simp
  · simp
  · rename_i a b; obtain ⟨x, rfl⟩ := hd₁ a; obtain ⟨y, rfl⟩ := hd₁ b
    rw [ofQuasiLie_b₀₀_d₁, D.d₁_quasiBracket]
  · rename_i a y; obtain ⟨x, rfl⟩ := hd₁ a
    rw [ofQuasiLie_b₀₁_d₁, D.b₀₁_d₁_eq_quasiBracket_add]
  · rename_i a w; simpa using (hcent a w).symm
  · simp

end Forward

end ThreeTermDGLA

end GinzburgCorrespondence

/-! ### 4. Polynomial loop Ginzburg complex and nontrivial separation witnesses -/

section Witnesses

/-- The **polynomial loop Ginzburg three-term differential graded Lie algebra** on
`(R[X], R[X] × (Fin 3 → R[X]), Fin 3 → R[X])` with cross-product `b₀₀` and dot-product `b₁₁`. -/
noncomputable def loopGinzburgDGLA (R : Type*) [CommRing R] :
    ThreeTermDGLA R R[X] (R[X] × (Fin 3 → R[X])) (Fin 3 → R[X]) where
  d₂ := (LinearMap.inl R R[X] (Fin 3 → R[X])).comp Polynomial.derivative
  d₁ := LinearMap.snd R R[X] (Fin 3 → R[X])
  b₀₀ := { toFun := fun η ↦ (crossProduct η).restrictScalars R
           map_add' := fun _ _ ↦ by ext _ _; simp
           map_smul' := fun _ _ ↦ by ext _ _; simp }
  b₀₁ := LinearMap.mk₂ R (fun η p ↦ ((fun i ↦ Polynomial.derivative (η i)) ⬝ᵥ p.2, η ⨯₃ p.2))
    (fun _ _ _ ↦ Prod.ext (by simp [vec3_dotProduct]; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp [vec3_dotProduct, smul_add])
      (by rw [Prod.smul_snd, cross_apply, cross_apply, smul_vec3]
          apply vec3_eq <;> simp [smul_sub]))
    (fun _ _ _ ↦ Prod.ext (by simp [dotProduct_add]) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp [dotProduct_smul]) (by simp))
  b₀₂ := 0
  b₁₁ := LinearMap.mk₂ R (fun p₁ p₂ ↦ p₁.2 ⬝ᵥ p₂.2)
    (fun p₁ p₂ q ↦ add_dotProduct p₁.2 p₂.2 q.2) (fun r p q ↦ smul_dotProduct r p.2 q.2)
    (fun p q₁ q₂ ↦ dotProduct_add p.2 q₁.2 q₂.2) (fun r p q ↦ dotProduct_smul r p.2 q.2)
  d₁_comp_d₂ _ := rfl
  b₀₀_self η := cross_self η
  b₀₀_jacobi a b c := jacobi_cross a b c
  b₀₁_lie a b p := by
    refine Prod.ext ?_ (cross_cross a b p.2)
    change (fun i ↦ Polynomial.derivative ((a ⨯₃ b) i)) ⬝ᵥ p.2 =
      (fun i ↦ Polynomial.derivative (a i)) ⬝ᵥ (b ⨯₃ p.2) -
        (fun i ↦ Polynomial.derivative (b i)) ⬝ᵥ (a ⨯₃ p.2)
    simp_rw [cross_apply, vec3_dotProduct]; dsimp only [Matrix.cons_val]
    simp only [map_sub, Polynomial.derivative_mul]; ring
  b₀₂_lie _ _ _ := by simp
  b₁₁_symm p₁ p₂ := dotProduct_comm p₁.2 p₂.2
  b₁₁_leibniz_act a p₁ p₂ := by
    change (0 : R[X]) = (a ⨯₃ p₁.2) ⬝ᵥ p₂.2 + p₁.2 ⬝ᵥ (a ⨯₃ p₂.2)
    simp_rw [cross_apply, vec3_dotProduct]; dsimp only [Matrix.cons_val]; ring
  d₂_b₀₂ _ _ := Prod.ext (by simp) (by simp)
  d₁_b₀₁ _ _ := rfl
  d₂_b₁₁ p₁ p₂ := by
    refine Prod.ext ?_ (cross_anticomm' p₁.2 p₂.2).symm
    change Polynomial.derivative (p₁.2 ⬝ᵥ p₂.2) =
      (fun i ↦ Polynomial.derivative (p₁.2 i)) ⬝ᵥ p₂.2 +
        (fun i ↦ Polynomial.derivative (p₂.2 i)) ⬝ᵥ p₁.2
    simp only [vec3_dotProduct, map_add, Polynomial.derivative_mul]; ring
  b₀₂_d₁_eq_b₁₁_d₂ p _ := (dotProduct_zero p.2).symm

@[simp, grind =] theorem loopGinzburgDGLA_d₂_apply (R : Type*) [CommRing R] (f : R[X]) :
    (loopGinzburgDGLA R).d₂ f = (Polynomial.derivative f, 0) := by unfold loopGinzburgDGLA; rfl

@[simp, grind =] theorem loopGinzburgDGLA_d₁_apply (R : Type*) [CommRing R]
    (p : R[X] × (Fin 3 → R[X])) : (loopGinzburgDGLA R).d₁ p = p.2 := by unfold loopGinzburgDGLA; rfl

@[simp, grind =] theorem loopGinzburgDGLA_b₀₀_apply (R : Type*) [CommRing R]
    (η ξ : Fin 3 → R[X]) : (loopGinzburgDGLA R).b₀₀ η ξ = η ⨯₃ ξ := by unfold loopGinzburgDGLA; rfl

@[simp, grind =] theorem loopGinzburgDGLA_b₀₁_apply (R : Type*) [CommRing R]
    (η : Fin 3 → R[X]) (p : R[X] × (Fin 3 → R[X])) :
    (loopGinzburgDGLA R).b₀₁ η p = ((fun i ↦ Polynomial.derivative (η i)) ⬝ᵥ p.2, η ⨯₃ p.2) := by
  unfold loopGinzburgDGLA; rfl

@[simp, grind =] theorem loopGinzburgDGLA_b₀₂ (R : Type*) [CommRing R] :
    (loopGinzburgDGLA R).b₀₂ = 0 := by unfold loopGinzburgDGLA; rfl

@[simp, grind =] theorem loopGinzburgDGLA_b₁₁_apply (R : Type*) [CommRing R]
    (p₁ p₂ : R[X] × (Fin 3 → R[X])) : (loopGinzburgDGLA R).b₁₁ p₁ p₂ = p₁.2 ⬝ᵥ p₂.2 := by
  unfold loopGinzburgDGLA; rfl

/-- Over `ℚ`, `loopGinzburgDGLA ℚ` induces a quasi-Lie bracket relative to `ker d₁`. -/
theorem isQuasiLieBracket_loopGinzburg_rat :
    IsQuasiLieBracket (loopGinzburgDGLA ℚ).quasiBracket
      (LinearMap.ker (loopGinzburgDGLA ℚ).d₁) :=
  (loopGinzburgDGLA ℚ).isQuasiLieBracket_ker_d₁_of_b₁₁_ker (fun _ _ ↦ by simp) fun z hz _ ↦ by
    have hz2 : z.2 = 0 := by simpa using LinearMap.mem_ker.mp hz
    simp [hz2]

/-- **Genuine non-Lie quasi-Lie witness**: on `loopGinzburgDGLA ℚ`, `(0, ![X, 0, 0])`,
`(0, ![0, 1, 0])`, `(0, ![0, 0, 1])` satisfy `⟨[x, y], z⟩ = X`, `d₂ ⟨[x, y], z⟩ = (1, 0)`, and
`jacobiator ≠ 0` (`¬ IsQuasiLieBracket _ ⊥`). -/
theorem jacobiator_loopGinzburg_rat_ne_zero :
    let D := loopGinzburgDGLA ℚ; let x : ℚ[X] × (Fin 3 → ℚ[X]) := (0, ![Polynomial.X, 0, 0])
    let y : ℚ[X] × (Fin 3 → ℚ[X]) := (0, ![0, 1, 0])
    let z : ℚ[X] × (Fin 3 → ℚ[X]) := (0, ![0, 0, 1])
    D.b₁₁ (D.quasiBracket x y) z = Polynomial.X ∧ D.d₂ (D.b₁₁ (D.quasiBracket x y) z) = (1, 0) ∧
      jacobiator D.quasiBracket x y z ≠ 0 ∧ ¬ IsQuasiLieBracket D.quasiBracket ⊥ := by
  intro D x y z
  have hpair : D.b₁₁ (D.quasiBracket x y) z = Polynomial.X := by
    simp only [D, x, y, z, ThreeTermDGLA.quasiBracket_apply, loopGinzburgDGLA_d₁_apply,
      loopGinzburgDGLA_b₀₁_apply, loopGinzburgDGLA_b₁₁_apply, Prod.snd_sub, Prod.smul_snd,
      cross_apply, vec3_dotProduct, Pi.sub_apply, Pi.smul_apply, cons_val_zero, cons_val_one,
      cons_val_two, head_cons, tail_cons, mul_zero, zero_mul, mul_one, one_mul, sub_zero,
      zero_sub, zero_add, sub_neg_eq_add]
    rw [← two_smul ℚ, smul_smul, invOf_mul_self, one_smul]
  have hd₂ : D.d₂ (D.b₁₁ (D.quasiBracket x y) z) = (1, 0) := by
    rw [hpair, loopGinzburgDGLA_d₂_apply, Polynomial.derivative_X]
  have hjac_ne : jacobiator D.quasiBracket x y z ≠ 0 := by
    rw [D.jacobiator_quasiBracket (fun a w ↦ by change (loopGinzburgDGLA ℚ).b₀₂ a w = 0; simp), hd₂]
    intro h0; have hfst := congrArg (fun p ↦ (p.1).coeff 0) h0; simp [invOf_eq_inv] at hfst
  exact ⟨hpair, hd₂, hjac_ne, fun hbot ↦ hjac_ne ((isQuasiLieBracket_bot_iff.mp hbot).2 x y z)⟩

/-- Explicit alternating bracket on `Fin 3 → R` whose Jacobiator on `(e₀, e₁, e₂)` is `-e₂`. -/
def nonLieSkewBracket (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R (fun u v ↦ ![u 2 * v 0 - u 0 * v 2, 0, u 0 * v 1 - u 1 * v 0])
    (fun _ _ _ ↦ by simp_rw [vec3_add, Pi.add_apply]; apply vec3_eq <;> ring)
    (fun _ _ _ ↦ by simp_rw [smul_vec3, Pi.smul_apply, smul_sub, smul_mul_assoc, smul_zero])
    (fun _ _ _ ↦ by simp_rw [vec3_add, Pi.add_apply]; apply vec3_eq <;> ring)
    (fun _ _ _ ↦ by simp_rw [smul_vec3, Pi.smul_apply, smul_sub, mul_smul_comm, smul_zero])

/-- Definitional formula for `TauCeti.nonLieSkewBracket`. -/
theorem nonLieSkewBracket_def (R : Type*) [CommRing R] (u v : Fin 3 → R) :
    nonLieSkewBracket R u v = ![u 2 * v 0 - u 0 * v 2, 0, u 0 * v 1 - u 1 * v 0] := rfl

@[simp, grind =] theorem nonLieSkewBracket_apply (R : Type*) [CommRing R] (u v : Fin 3 → R) :
    nonLieSkewBracket R u v = ![u 2 * v 0 - u 0 * v 2, 0, u 0 * v 1 - u 1 * v 0] := rfl

/-- Diagonal vanishing of `TauCeti.nonLieSkewBracket`. -/
@[grind =] theorem nonLieSkewBracket_self (R : Type*) [CommRing R] (u : Fin 3 → R) :
    nonLieSkewBracket R u u = 0 := by
  ext i; rcases i with ⟨_ | _ | _ | i, hi⟩ <;> simp [mul_comm]

/-- **Negative witness on `ℚ³`**: `nonLieSkewBracket ℚ` is alternating, not quasi-Lie on `⊥`. -/
theorem not_isQuasiLieBracket_nonLieSkewBracket_rat :
    (∀ u : Fin 3 → ℚ, nonLieSkewBracket ℚ u u = 0) ∧
      jacobiator (nonLieSkewBracket ℚ) ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] ≠ 0 ∧
      ¬ IsQuasiLieBracket (nonLieSkewBracket ℚ) ⊥ := by
  have hj : jacobiator (nonLieSkewBracket ℚ) ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] ≠ 0 := by
    intro h0; have h2 := congrFun h0 2; simp [jacobiator_def] at h2
  exact ⟨nonLieSkewBracket_self ℚ, hj, fun hbot ↦ hj ((isQuasiLieBracket_bot_iff.mp hbot).2 _ _ _)⟩

/-- **Hypothesis-sharpness witness for `ThreeTermDGLA.isQuasiLieBracket_ker_d₁_iff`** on `ℚ³`. -/
theorem exists_threeTermDGLA_not_isQuasiLieBracket_ker_d₁ :
    ∃ D : ThreeTermDGLA ℚ ℚ (ℚ × ℚ × ℚ) ℚ,
      (∀ a w, D.b₀₂ a w = 0) ∧ IsQuasiLieBracket D.quasiBracket (LinearMap.range D.d₂) ∧
      ¬ IsQuasiLieBracket D.quasiBracket (LinearMap.ker D.d₁) := by
  let D : ThreeTermDGLA ℚ ℚ (ℚ × ℚ × ℚ) ℚ :=
    { d₂ := LinearMap.inl ℚ ℚ (ℚ × ℚ)
      d₁ := (LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))
      b₀₀ := 0
      b₀₁ := LinearMap.mk₂ ℚ (fun a x ↦ (a * x.2.1, 0, 0))
        (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
        (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])
      b₀₂ := 0
      b₁₁ := LinearMap.mk₂ ℚ (fun x y ↦ x.2.2 * y.2.1 + x.2.1 * y.2.2)
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      d₁_comp_d₂ := fun _ ↦ rfl
      b₀₀_self := fun _ ↦ rfl
      b₀₀_jacobi := fun _ _ _ ↦ by simp
      b₀₁_lie := fun _ _ _ ↦ by ext <;> simp
      b₀₂_lie := fun _ _ _ ↦ by simp
      b₁₁_symm := fun _ _ ↦ by simp; ring
      b₁₁_leibniz_act := fun _ _ _ ↦ by simp
      d₂_b₀₂ := fun _ _ ↦ by ext <;> simp
      d₁_b₀₁ := fun _ _ ↦ rfl
      d₂_b₁₁ := fun _ _ ↦ by ext <;> simp; ring
      b₀₂_d₁_eq_b₁₁_d₂ := fun _ _ ↦ by simp }
  refine ⟨D, fun _ _ ↦ rfl, D.isQuasiLieBracket_range_d₂ fun _ _ ↦ rfl, ?_⟩
  rw [D.isQuasiLieBracket_ker_d₁_iff fun _ _ ↦ rfl]
  intro hker; have hval := congrArg Prod.fst (hker (0, 1, 0) rfl (0, 0, 1)); simp [D] at hval

end Witnesses

end TauCeti
