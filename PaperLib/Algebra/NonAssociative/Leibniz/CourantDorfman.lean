module

public import PaperLib.Algebra.DifferentialGraded.LInfinityAlgebra
public import PaperLib.Algebra.NonAssociative.Leibniz.Basic

import Mathlib.Algebra.CharP.Invertible
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Embedding Tensors, Courant–Dorfman Algebras, and the Roytenberg–Weinstein Theorem

This module develops two general algebraic constructions connecting Lie representations, left
Leibniz algebras, and semistrict `2`-term $L_\infty$-algebras (`DifferentialGraded.LieTwoAlgebra`):

1. **Embedding tensors and quadratic constraints**: given a Lie algebra `L` over a commutative ring
   `R` acting linearly on an `L`-module `V`, any `R`-linear map `Θ : V →ₗ[R] L` induces a bilinear
   product `embeddingBracket Θ x y = ⁅Θ x, y⁆` on `V`. Its left Leibniz defect equals
   `⁅⁅Θ x, Θ y⁆ - Θ ⁅Θ x, y⁆, z⁆`, so `Θ` defines a left Leibniz algebra on `V` whenever `Θ`
   satisfies the quadratic constraint `⁅Θ x, Θ y⁆ = Θ ⁅Θ x, y⁆` (`IsQuadraticConstraint Θ`), and
   conversely whenever the `L`-action on `V` is faithful.
2. **Courant–Dorfman extensions and the Roytenberg–Weinstein theorem**: given a left Leibniz
   `R`-algebra `L₀`, a coefficient `R`-module `L₁`, a differential lift `diffLift : L₁ →ₗ[R] L₀`,
   and a symmetric bilinear pairing `pairing : L₀ →ₗ[R] L₀ →ₗ[R] L₁` satisfying
   `⁅x, y⁆ + ⁅y, x⁆ = diffLift (pairing x y)`, `⁅diffLift f, x⁆ = 0`, isotropy
   `pairing (diffLift f) (diffLift g) = 0`, and metric invariance
   `pairing x (diffLift (pairing y z)) = pairing ⁅x, y⁆ z + pairing y ⁅x, z⁆`, we construct (when
   `2, 3 ∈ Rˣ`) the skew-symmetrized bracket `skewBracket`, the derived anchor action `anchorAct`,
   and the alternating ternary Jacobiator `jacobiatorThree`, and prove all five homotopy identities
   assembling `(L₀, L₁)` into a `DifferentialGraded.LieTwoAlgebra` (`toLieTwoAlgebra`).

## Main declarations

* `LeftLeibnizAlgebra.embeddingBracket`, `LeftLeibnizAlgebra.IsQuadraticConstraint`,
  `LeftLeibnizAlgebra.embeddingBracket_leibniz_defect`,
  `LeftLeibnizAlgebra.embeddingBracket_leibniz_iff_quadraticConstraint`,
  `LeftLeibnizAlgebra.EmbeddingTensor`, `LeftLeibnizAlgebra.EmbeddedCarrier`.
* `LeftLeibnizAlgebra.skewBracket`, `LeftLeibnizAlgebra.lie_skewBracket`,
  `LeftLeibnizAlgebra.CourantDorfmanExtension`,
  `LeftLeibnizAlgebra.CourantDorfmanExtension.lie_diffLift_right`,
  `LeftLeibnizAlgebra.CourantDorfmanExtension.anchorAct`,
  `LeftLeibnizAlgebra.CourantDorfmanExtension.lie_eq_skewBracket_add`,
  `LeftLeibnizAlgebra.CourantDorfmanExtension.anchorAct_skewBracket`,
  `LeftLeibnizAlgebra.CourantDorfmanExtension.jacobiatorThree`,
  `LeftLeibnizAlgebra.CourantDorfmanExtension.skewBracket_jacobi_eq_diffLift`,
  `LeftLeibnizAlgebra.CourantDorfmanExtension.toLieTwoAlgebra`.

## Literature references

* D. Roytenberg and A. Weinstein, *Courant algebroids and strongly homotopy Lie algebras*, Lett.
  Math. Phys. 46 (1998), 81–93.
* B. de Wit, H. Samtleben, and M. Trigiante, *The maximal $D = 5$ supergravities*, Nucl. Phys. B
  716 (2005), 215–247.
* R. Bonezzi and O. Hohm, *Leibniz gauge theories and infinity structures*, Commun. Math. Phys.
  377 (2020), 2027–2077.
-/

public section

universe u v w

namespace LeftLeibnizAlgebra

/-! ### 1. Embedding Tensors and Induced Left Leibniz Algebras -/

section QuadraticConstraint

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- The *quadratic constraint* `⁅Θ x, Θ y⁆ = Θ ⁅Θ x, y⁆` on a linear map `Θ : V →ₗ[R] L`. -/
def IsQuadraticConstraint (Θ : V →ₗ[R] L) : Prop :=
  ∀ x y : V, ⁅Θ x, Θ y⁆ = Θ ⁅Θ x, y⁆

@[simp, grind =]
theorem isQuadraticConstraint_iff (Θ : V →ₗ[R] L) :
    IsQuadraticConstraint Θ ↔ ∀ x y : V, ⁅Θ x, Θ y⁆ = Θ ⁅Θ x, y⁆ := Iff.rfl

end QuadraticConstraint

section EmbeddingTensor

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
  [LieRingModule L V] [LieModule R L V]

/-- Bilinear product `(x, y) ↦ ⁅Θ x, y⁆` on a Lie module `V` induced by a linear map
`Θ : V →ₗ[R] L`. -/
def embeddingBracket (Θ : V →ₗ[R] L) : V →ₗ[R] V →ₗ[R] V where
  toFun x :=
    { toFun y := ⁅Θ x, y⁆
      map_add' y₁ y₂ := lie_add (Θ x) y₁ y₂
      map_smul' c y := by simp [lie_smul] }
  map_add' x₁ x₂ := by ext y; simp [map_add, add_lie]
  map_smul' c x := by ext y; simp [map_smul, smul_lie]

@[simp, grind =]
theorem embeddingBracket_apply (Θ : V →ₗ[R] L) (x y : V) :
    embeddingBracket Θ x y = ⁅Θ x, y⁆ := by rfl

/-- Exact left Leibniz defect of `embeddingBracket Θ`:
`x ∘ (y ∘ z) - (x ∘ y) ∘ z - y ∘ (x ∘ z) = ⁅⁅Θ x, Θ y⁆ - Θ ⁅Θ x, y⁆, z⁆`. -/
theorem embeddingBracket_leibniz_defect (Θ : V →ₗ[R] L) (x y z : V) :
    embeddingBracket Θ x (embeddingBracket Θ y z) -
        embeddingBracket Θ (embeddingBracket Θ x y) z -
        embeddingBracket Θ y (embeddingBracket Θ x z) =
      ⁅⁅Θ x, Θ y⁆ - Θ ⁅Θ x, y⁆, z⁆ := by
  simp only [embeddingBracket_apply, sub_lie]
  rw [leibniz_lie (Θ x) (Θ y) z]
  abel

/-- Every linear map `Θ : V →ₗ[R] L` satisfying `IsQuadraticConstraint Θ` induces the left Leibniz
identity on `embeddingBracket Θ`. -/
theorem embeddingBracket_leibniz_of_quadraticConstraint {Θ : V →ₗ[R] L}
    (hΘ : IsQuadraticConstraint Θ) (x y z : V) :
    embeddingBracket Θ x (embeddingBracket Θ y z) =
      embeddingBracket Θ (embeddingBracket Θ x y) z +
        embeddingBracket Θ y (embeddingBracket Θ x z) := by
  have h0 : embeddingBracket Θ x (embeddingBracket Θ y z) -
      (embeddingBracket Θ (embeddingBracket Θ x y) z +
        embeddingBracket Θ y (embeddingBracket Θ x z)) = 0 := by
    calc
      embeddingBracket Θ x (embeddingBracket Θ y z) -
          (embeddingBracket Θ (embeddingBracket Θ x y) z +
            embeddingBracket Θ y (embeddingBracket Θ x z))
        = embeddingBracket Θ x (embeddingBracket Θ y z) -
            embeddingBracket Θ (embeddingBracket Θ x y) z -
            embeddingBracket Θ y (embeddingBracket Θ x z) := by abel
      _ = ⁅⁅Θ x, Θ y⁆ - Θ ⁅Θ x, y⁆, z⁆ := embeddingBracket_leibniz_defect Θ x y z
      _ = 0 := by rw [(isQuadraticConstraint_iff Θ).mp hΘ x y, sub_self, zero_lie]
  exact sub_eq_zero.mp h0

/-- When the `L`-action on `V` is faithful (`∀ g : L, (∀ z : V, ⁅g, z⁆ = 0) → g = 0`),
`embeddingBracket Θ` satisfies the left Leibniz identity if and only if `IsQuadraticConstraint Θ`
holds. -/
theorem embeddingBracket_leibniz_iff_quadraticConstraint {Θ : V →ₗ[R] L}
    (hfaith : ∀ g : L, (∀ z : V, ⁅g, z⁆ = 0) → g = 0) :
    (∀ x y z : V,
      embeddingBracket Θ x (embeddingBracket Θ y z) =
        embeddingBracket Θ (embeddingBracket Θ x y) z +
          embeddingBracket Θ y (embeddingBracket Θ x z)) ↔
      IsQuadraticConstraint Θ := by
  refine ⟨fun hleib ↦ (isQuadraticConstraint_iff Θ).mpr fun x y ↦ ?_,
    fun hΘ ↦ embeddingBracket_leibniz_of_quadraticConstraint hΘ⟩
  refine sub_eq_zero.mp (hfaith (⁅Θ x, Θ y⁆ - Θ ⁅Θ x, y⁆) fun z ↦ ?_)
  rw [← embeddingBracket_leibniz_defect Θ x y z, hleib x y z]
  abel

end EmbeddingTensor

/-- An *embedding tensor* for a Lie algebra `L` acting on an `L`-module `V` is an `R`-linear map
`Θ : V →ₗ[R] L` satisfying the quadratic constraint `⁅Θ x, Θ y⁆ = Θ ⁅Θ x, y⁆`. -/
structure EmbeddingTensor (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
    [LieRingModule L V] [LieModule R L V] extends V →ₗ[R] L where
  /-- Quadratic closure constraint `⁅Θ x, Θ y⁆ = Θ ⁅Θ x, y⁆`. -/
  quadratic_constraint' (x y : V) : ⁅toFun x, toFun y⁆ = toFun ⁅toFun x, y⁆

/-- Wrapper equipping `V` with the `LeftLeibnizAlgebra` structure induced by an
`EmbeddingTensor Θ`. -/
@[ext]
structure EmbeddedCarrier {R : Type u} {L : Type v} {V : Type w} [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
    [LieRingModule L V] [LieModule R L V] (_Θ : EmbeddingTensor R L V) where
  /-- Underlying vector in `V`. -/
  val : V

section EmbeddingTensorAPI

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
  [LieRingModule L V] [LieModule R L V]

namespace EmbeddedCarrier

variable (Θ : EmbeddingTensor R L V)

/-- Constructor `V → EmbeddedCarrier Θ`. -/
def ofVal (x : V) : EmbeddedCarrier Θ := ⟨x⟩

@[simp] theorem val_ofVal (x : V) : (ofVal Θ x).val = x := by rfl

@[simp] theorem ofVal_val (x : EmbeddedCarrier Θ) : ofVal Θ x.val = x := by rfl

instance instLeftLeibnizRing : LeftLeibnizRing (EmbeddedCarrier Θ) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg EmbeddedCarrier.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg EmbeddedCarrier.mk (zero_add x.val)
  add_zero x := congrArg EmbeddedCarrier.mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg EmbeddedCarrier.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg EmbeddedCarrier.mk (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := congrArg EmbeddedCarrier.mk (sub_eq_add_neg x.val y.val)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg EmbeddedCarrier.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg EmbeddedCarrier.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg EmbeddedCarrier.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg EmbeddedCarrier.mk (neg_add_cancel x.val)
  add_comm x y := congrArg EmbeddedCarrier.mk (add_comm x.val y.val)
  bracket x y := ⟨⁅Θ.toLinearMap x.val, y.val⁆⟩
  add_lie x y z := by
    apply EmbeddedCarrier.ext
    change ⁅Θ.toLinearMap (x.val + y.val), z.val⁆ = ⁅Θ.toLinearMap x.val, z.val⁆ +
      ⁅Θ.toLinearMap y.val, z.val⁆
    rw [map_add, add_lie]
  lie_add x y z := by
    apply EmbeddedCarrier.ext
    exact lie_add (Θ.toLinearMap x.val) y.val z.val
  leibniz_lie x y z := by
    apply EmbeddedCarrier.ext
    exact embeddingBracket_leibniz_of_quadraticConstraint
      ((isQuadraticConstraint_iff Θ.toLinearMap).mpr Θ.quadratic_constraint') x.val y.val z.val

instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (EmbeddedCarrier Θ) where
  smul r x := ⟨r • x.val⟩
  one_smul x := congrArg EmbeddedCarrier.mk (one_smul R x.val)
  mul_smul r s x := congrArg EmbeddedCarrier.mk (mul_smul r s x.val)
  smul_zero r := congrArg EmbeddedCarrier.mk (smul_zero r)
  smul_add r x y := congrArg EmbeddedCarrier.mk (smul_add r x.val y.val)
  add_smul r s x := congrArg EmbeddedCarrier.mk (add_smul r s x.val)
  zero_smul x := congrArg EmbeddedCarrier.mk (zero_smul R x.val)
  smul_lie r x y := by
    apply EmbeddedCarrier.ext
    change ⁅Θ.toLinearMap (r • x.val), y.val⁆ = r • ⁅Θ.toLinearMap x.val, y.val⁆
    rw [map_smul, smul_lie]
  lie_smul r x y := by
    apply EmbeddedCarrier.ext
    exact lie_smul r (Θ.toLinearMap x.val) y.val

@[simp]
theorem bracket_ofVal (x y : V) :
    ⁅ofVal Θ x, ofVal Θ y⁆ = ofVal Θ ⁅Θ.toLinearMap x, y⁆ := by rfl

end EmbeddedCarrier

/-- Every `EmbeddingTensor Θ` defines a left Leibniz algebra homomorphism from `EmbeddedCarrier Θ`
into the ambient Lie algebra `L`. -/
def EmbeddingTensor.toLeibnizHom (Θ : EmbeddingTensor R L V) :
    LeibnizHom R (EmbeddedCarrier Θ) L where
  toFun x := Θ.toLinearMap x.val
  map_add' x y := Θ.toLinearMap.map_add x.val y.val
  map_smul' r x := Θ.toLinearMap.map_smul r x.val
  map_lie' x y := (Θ.quadratic_constraint' x.val y.val).symm

@[simp, grind =]
theorem EmbeddingTensor.toLeibnizHom_apply (Θ : EmbeddingTensor R L V) (x : V) :
    Θ.toLeibnizHom (EmbeddedCarrier.ofVal Θ x) = Θ.toLinearMap x := by rfl

end EmbeddingTensorAPI

/-! ### 2. Skew-Symmetrized Brackets on Left Leibniz Algebras -/

section SkewBracket

/-- Skew-symmetrized Courant / C-bracket `⟦x, y⟧ := ⅟2 • (⁅x, y⁆ - ⁅y, x⁆)` on any left Leibniz
`R`-algebra `L₀` with `2 ∈ Rˣ`, bundled as an alternating bilinear map `L₀ [⋀^Fin 2]→ₗ[R] L₀`. -/
def skewBracket (R : Type u) (L₀ : Type v) [CommRing R] [Invertible (2 : R)]
    [LeftLeibnizRing L₀] [LeftLeibnizAlgebra R L₀] : L₀ [⋀^Fin 2]→ₗ[R] L₀ :=
  AlternatingMap.mk
    (MultilinearMap.mk' (fun v ↦ ⅟(2 : R) • (⁅v 0, v 1⁆ - ⁅v 1, v 0⁆))
      (fun v i p q ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
            LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, smul_sub, smul_add]
          abel
        · simp only [Fin.mk_one, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
            LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie, smul_sub, smul_add]
          abel)
      (fun v i r p ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self, RingHom.id_apply,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
            LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, ← smul_sub]
          rw [smul_comm]
        · simp only [Fin.mk_one, Function.update_self, RingHom.id_apply,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
            LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.smul_lie, ← smul_sub]
          rw [smul_comm]))
    (fun v i j hv hij ↦ by
      change ⅟(2 : R) • (⁅v 0, v 1⁆ - ⁅v 1, v 0⁆) = 0
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · dsimp at hv; rw [hv, sub_self, smul_zero]
      · dsimp at hv; rw [hv, sub_self, smul_zero]
      · exact absurd rfl hij)

variable {R : Type u} {L₀ : Type v} [CommRing R] [Invertible (2 : R)]
  [LeftLeibnizRing L₀] [LeftLeibnizAlgebra R L₀]

@[simp, grind =]
theorem skewBracket_apply (x y : L₀) :
    skewBracket R L₀ ![x, y] = ⅟(2 : R) • (⁅x, y⁆ - ⁅y, x⁆) := by rfl

theorem skewBracket_swap (x y : L₀) :
    skewBracket R L₀ ![y, x] = -skewBracket R L₀ ![x, y] := by
  simp only [skewBracket_apply, ← smul_neg, neg_sub]

theorem skewBracket_self (x : L₀) :
    skewBracket R L₀ ![x, x] = 0 := by
  simp [skewBracket_apply]

theorem skewBracket_add_left (p q y : L₀) :
    skewBracket R L₀ ![p + q, y] = skewBracket R L₀ ![p, y] + skewBracket R L₀ ![q, y] := by
  simp only [skewBracket_apply, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, smul_sub,
    smul_add]
  abel

theorem skewBracket_add_right (x p q : L₀) :
    skewBracket R L₀ ![x, p + q] = skewBracket R L₀ ![x, p] + skewBracket R L₀ ![x, q] := by
  simp only [skewBracket_apply, LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie, smul_sub,
    smul_add]
  abel

theorem skewBracket_smul_left (r : R) (p y : L₀) :
    skewBracket R L₀ ![r • p, y] = r • skewBracket R L₀ ![p, y] := by
  simp only [skewBracket_apply, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul,
    ← smul_sub]
  rw [smul_comm]

theorem skewBracket_smul_right (r : R) (x p : L₀) :
    skewBracket R L₀ ![x, r • p] = r • skewBracket R L₀ ![x, p] := by
  simp only [skewBracket_apply, LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.smul_lie,
    ← smul_sub]
  rw [smul_comm]

theorem skewBracket_neg_left (x y : L₀) :
    skewBracket R L₀ ![-x, y] = -skewBracket R L₀ ![x, y] := by
  simp only [skewBracket_apply, LeftLeibnizRing.neg_lie, LeftLeibnizRing.lie_neg, ← smul_neg]
  congr 1
  abel

theorem skewBracket_neg_right (x y : L₀) :
    skewBracket R L₀ ![x, -y] = -skewBracket R L₀ ![x, y] := by
  simp only [skewBracket_apply, LeftLeibnizRing.lie_neg, LeftLeibnizRing.neg_lie, ← smul_neg]
  congr 1
  abel

/-- Left Leibniz multiplication by any `w : L₀` is a derivation of `skewBracket`:
`⁅w, ⟦x, y⟧⁆ = ⟦⁅w, x⁆, y⟧ + ⟦x, ⁅w, y⟧`. -/
theorem lie_skewBracket (w x y : L₀) :
    ⁅w, skewBracket R L₀ ![x, y]⁆ =
      skewBracket R L₀ ![⁅w, x⁆, y] + skewBracket R L₀ ![x, ⁅w, y⁆] := by
  simp only [skewBracket_apply, LeftLeibnizAlgebra.lie_smul, LeftLeibnizRing.lie_sub, ← smul_add]
  congr 1
  rw [LeftLeibnizRing.leibniz_lie w x y, LeftLeibnizRing.leibniz_lie w y x]
  abel

end SkewBracket

/-! ### 3. Courant–Dorfman Extensions and the Algebraic Roytenberg–Weinstein Theorem -/

section RoytenbergWeinstein

/-- A *Courant–Dorfman extension* `(diffLift, pairing)` of a left Leibniz `R`-algebra `L₀` by an
`R`-module `L₁` consists of a differential lift `diffLift : L₁ →ₗ[R] L₀` and a symmetric bilinear
pairing `pairing : L₀ →ₗ[R] L₀ →ₗ[R] L₁` controlling the symmetric part of the Leibniz bracket,
annihilating `L₀` on the left, vanishing on `im diffLift`, and satisfying the Leibniz derivation
law on pairings. -/
structure CourantDorfmanExtension (R : Type u) (L₀ : Type v) (L₁ : Type w) [CommRing R]
    [LeftLeibnizRing L₀] [LeftLeibnizAlgebra R L₀] [AddCommGroup L₁] [Module R L₁] where
  /-- Differential lift `𝓓 : L₁ →ₗ[R] L₀`. -/
  diffLift : L₁ →ₗ[R] L₀
  /-- Symmetric bilinear pairing `⟨·, ·⟩ : L₀ →ₗ[R] L₀ →ₗ[R] L₁`. -/
  pairing : L₀ →ₗ[R] L₀ →ₗ[R] L₁
  /-- Symmetry `⟨x, y⟩ = ⟨y, x⟩`. -/
  pairing_symm (x y : L₀) : pairing x y = pairing y x
  /-- Symmetric part of the Leibniz bracket: `⁅x, y⁆ + ⁅y, x⁆ = 𝓓 ⟨x, y⟩`. -/
  symm_part (x y : L₀) : ⁅x, y⁆ + ⁅y, x⁆ = diffLift (pairing x y)
  /-- Left annihilation of `im 𝓓`: `⁅𝓓 f, x⁆ = 0`. -/
  diffLift_lie_left (f : L₁) (x : L₀) : ⁅diffLift f, x⁆ = 0
  /-- Isotropy of `im 𝓓`: `⟨𝓓 f, 𝓓 g⟩ = 0`. -/
  isotropic_diffLift (f g : L₁) : pairing (diffLift f) (diffLift g) = 0
  /-- Metric invariance under left multiplication:
  `⟨x, 𝓓 ⟨y, z⟩⟩ = ⟨⁅x, y⁆, z⟩ + ⟨y, ⁅x, z⁆⟩`. -/
  leibniz_pairing (x y z : L₀) :
    pairing x (diffLift (pairing y z)) = pairing ⁅x, y⁆ z + pairing y ⁅x, z⁆

namespace CourantDorfmanExtension

section GeneralRing

variable {R : Type u} {L₀ : Type v} {L₁ : Type w} [CommRing R]
  [LeftLeibnizRing L₀] [LeftLeibnizAlgebra R L₀] [AddCommGroup L₁] [Module R L₁]
  (C : CourantDorfmanExtension R L₀ L₁)

/-- Automatic right differential-lift bracket law `⁅x, 𝓓 f⁆ = 𝓓 ⟨x, 𝓓 f⟩`. -/
@[simp, grind =]
theorem lie_diffLift_right (x : L₀) (f : L₁) :
    ⁅x, C.diffLift f⁆ = C.diffLift (C.pairing x (C.diffLift f)) := by
  have h := C.symm_part x (C.diffLift f)
  rw [C.diffLift_lie_left f x, add_zero] at h
  exact h

/-- Derived anchor action `ρ(x)(f) := ⟨x, 𝓓 f⟩` of `L₀` on `L₁`. -/
def anchorAct : L₀ →ₗ[R] L₁ →ₗ[R] L₁ where
  toFun x := C.pairing x ∘ₗ C.diffLift
  map_add' x y := by ext f; simp
  map_smul' r x := by ext f; simp

@[simp, grind =]
theorem anchorAct_apply (x : L₀) (f : L₁) :
    C.anchorAct x f = C.pairing x (C.diffLift f) := by rfl

/-- `anchorAct` vanishes on `im diffLift`: `ρ(𝓓 f)(g) = 0`. -/
@[grind =]
theorem anchorAct_diffLift_left (f g : L₁) :
    C.anchorAct (C.diffLift f) g = 0 :=
  C.isotropic_diffLift f g

/-- Rewriting `leibniz_pairing` via `anchorAct`:
`ρ(x) ⟨y, z⟩ = ⟨⁅x, y⁆, z⟩ + ⟨y, ⁅x, z⁆⟩`. -/
theorem anchorAct_pairing (x y z : L₀) :
    C.anchorAct x (C.pairing y z) = C.pairing ⁅x, y⁆ z + C.pairing y ⁅x, z⁆ :=
  C.leibniz_pairing x y z

/-- Anchor homomorphism law for the Leibniz bracket:
`ρ(⁅x, y⁆) f = ρ(x)(ρ(y) f) - ρ(y)(ρ(x) f)`. -/
theorem anchorAct_lie (x y : L₀) (f : L₁) :
    C.anchorAct ⁅x, y⁆ f = C.anchorAct x (C.anchorAct y f) - C.anchorAct y (C.anchorAct x f) := by
  have h := C.leibniz_pairing x y (C.diffLift f)
  rw [C.lie_diffLift_right x f] at h
  simp only [anchorAct_apply]
  exact eq_sub_of_add_eq h.symm

end GeneralRing

section InvertibleTwo

variable {R : Type u} {L₀ : Type v} {L₁ : Type w} [CommRing R] [Invertible (2 : R)]
  [LeftLeibnizRing L₀] [LeftLeibnizAlgebra R L₀] [AddCommGroup L₁] [Module R L₁]
  (C : CourantDorfmanExtension R L₀ L₁)

/-- **Courant–Dorfman magic formula**:
`⁅x, y⁆ = ⟦x, y⟧ + ⅟2 • 𝓓 ⟨x, y⟩`. -/
theorem lie_eq_skewBracket_add (x y : L₀) :
    ⁅x, y⁆ = skewBracket R L₀ ![x, y] + ⅟(2 : R) • C.diffLift (C.pairing x y) := by
  rw [skewBracket_apply, ← C.symm_part x y, ← smul_add]
  have hsum : ⁅x, y⁆ - ⁅y, x⁆ + (⁅x, y⁆ + ⁅y, x⁆) = (2 : R) • ⁅x, y⁆ := by
    rw [two_smul]
    abel
  rw [hsum, invOf_smul_smul]

/-- Left Leibniz multiplication by `⟦x, y⟧` equals left multiplication by `⁅x, y⁆`:
`⁅⟦x, y⟧, z⁆ = ⁅⁅x, y⁆, z⁆`. -/
theorem skewBracket_lie_left (C : CourantDorfmanExtension R L₀ L₁) (x y z : L₀) :
    ⁅skewBracket R L₀ ![x, y], z⁆ = ⁅⁅x, y⁆, z⁆ := by
  have hsub : skewBracket R L₀ ![x, y] = ⁅x, y⁆ - ⅟(2 : R) • C.diffLift (C.pairing x y) :=
    eq_sub_of_add_eq (C.lie_eq_skewBracket_add x y).symm
  rw [hsub, LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, C.diffLift_lie_left, smul_zero,
    sub_zero]

/-- Right evaluation of `skewBracket` on `diffLift f`:
`⟦x, 𝓓 f⟧ = 𝓓 (⅟2 • ρ(x) f)`. -/
@[grind =]
theorem skewBracket_diffLift_right (x : L₀) (f : L₁) :
    skewBracket R L₀ ![x, C.diffLift f] = C.diffLift (⅟(2 : R) • C.anchorAct x f) := by
  rw [skewBracket_apply, C.lie_diffLift_right, C.diffLift_lie_left, sub_zero, map_smul,
    anchorAct_apply]

/-- Left evaluation of `skewBracket` on `diffLift f`:
`⟦𝓓 f, x⟧ = -𝓓 (⅟2 • ρ(x) f)`. -/
@[grind =]
theorem skewBracket_diffLift_left (f : L₁) (x : L₀) :
    skewBracket R L₀ ![C.diffLift f, x] = -C.diffLift (⅟(2 : R) • C.anchorAct x f) := by
  rw [skewBracket_swap x (C.diffLift f), C.skewBracket_diffLift_right]

/-- Anchor commutator identity for `skewBracket`:
`ρ(⟦x, y⟧) f = ρ(x)(ρ(y) f) - ρ(y)(ρ(x) f)`. -/
theorem anchorAct_skewBracket (x y : L₀) (f : L₁) :
    C.anchorAct (skewBracket R L₀ ![x, y]) f =
      C.anchorAct x (C.anchorAct y f) - C.anchorAct y (C.anchorAct x f) := by
  have hsub : skewBracket R L₀ ![x, y] = ⁅x, y⁆ - ⅟(2 : R) • C.diffLift (C.pairing x y) :=
    eq_sub_of_add_eq (C.lie_eq_skewBracket_add x y).symm
  rw [hsub, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    C.anchorAct_diffLift_left, smul_zero, sub_zero, C.anchorAct_lie]

/-- Unscaled cyclic pairing sum
`T(x, y, z) := ⟨⟦x, y⟧, z⟩ + ⟨⟦y, z⟧, x⟩ + ⟨⟦z, x⟧, y⟩`. -/
def cyclicTriplePairing (x y z : L₀) : L₁ :=
  C.pairing (skewBracket R L₀ ![x, y]) z +
    C.pairing (skewBracket R L₀ ![y, z]) x +
    C.pairing (skewBracket R L₀ ![z, x]) y

theorem cyclicTriplePairing_def (x y z : L₀) :
    C.cyclicTriplePairing x y z =
      C.pairing (skewBracket R L₀ ![x, y]) z +
        C.pairing (skewBracket R L₀ ![y, z]) x +
        C.pairing (skewBracket R L₀ ![z, x]) y := by rfl

private lemma anchorAct_pairing_skewBracket (w x y z : L₀) :
    C.anchorAct w (C.pairing (skewBracket R L₀ ![x, y]) z) =
      C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, x], y]) z -
        C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, y], x]) z +
        C.pairing (skewBracket R L₀ ![x, y]) (skewBracket R L₀ ![w, z]) +
        (⅟(2 : R) * ⅟(2 : R)) •
          (C.anchorAct z (C.anchorAct x (C.pairing w y)) -
            C.anchorAct z (C.anchorAct y (C.pairing w x))) +
        ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![x, y]) (C.pairing w z) := by
  rw [C.anchorAct_pairing w (skewBracket R L₀ ![x, y]) z, lie_skewBracket w x y]
  have h1 : skewBracket R L₀ ![⁅w, x⁆, y] =
      skewBracket R L₀ ![skewBracket R L₀ ![w, x], y] -
        (⅟(2 : R) * ⅟(2 : R)) • C.diffLift (C.anchorAct y (C.pairing w x)) := by
    rw [C.lie_eq_skewBracket_add w x, skewBracket_add_left, skewBracket_smul_left,
      C.skewBracket_diffLift_left, smul_neg, map_smul, smul_smul, sub_eq_add_neg]
  have h2 : skewBracket R L₀ ![x, ⁅w, y⁆] =
      -skewBracket R L₀ ![skewBracket R L₀ ![w, y], x] +
        (⅟(2 : R) * ⅟(2 : R)) • C.diffLift (C.anchorAct x (C.pairing w y)) := by
    rw [C.lie_eq_skewBracket_add w y, skewBracket_add_right, skewBracket_smul_right,
      skewBracket_swap (skewBracket R L₀ ![w, y]) x, C.skewBracket_diffLift_right,
      map_smul, smul_smul]
  have h3 : C.pairing (skewBracket R L₀ ![x, y]) ⁅w, z⁆ =
      C.pairing (skewBracket R L₀ ![x, y]) (skewBracket R L₀ ![w, z]) +
        ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![x, y]) (C.pairing w z) := by
    rw [C.lie_eq_skewBracket_add w z, map_add, map_smul, anchorAct_apply]
  rw [h1, h2, h3]
  simp only [map_add, map_sub, map_neg, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, LinearMap.smul_apply]
  rw [C.pairing_symm (C.diffLift _) z, C.pairing_symm (C.diffLift _) z,
    ← C.anchorAct_apply z (C.anchorAct y (C.pairing w x)),
    ← C.anchorAct_apply z (C.anchorAct x (C.pairing w y)), smul_sub]
  abel

private lemma anchorAct_cyclicTriplePairing (w x y z : L₀) :
    C.anchorAct w (C.cyclicTriplePairing x y z) =
      C.cyclicTriplePairing (skewBracket R L₀ ![w, x]) y z -
        C.cyclicTriplePairing (skewBracket R L₀ ![w, y]) x z +
        C.cyclicTriplePairing (skewBracket R L₀ ![w, z]) x y +
        (3 : R) • (⅟(2 : R) * ⅟(2 : R)) •
          (C.anchorAct (skewBracket R L₀ ![x, y]) (C.pairing w z) +
            C.anchorAct (skewBracket R L₀ ![y, z]) (C.pairing w x) +
            C.anchorAct (skewBracket R L₀ ![z, x]) (C.pairing w y)) := by
  have expand_T : ∀ u b c : L₀,
      C.pairing (skewBracket R L₀ ![u, b]) c - C.pairing (skewBracket R L₀ ![u, c]) b =
        C.cyclicTriplePairing u b c - C.pairing u (skewBracket R L₀ ![b, c]) := by
    intro u b c
    rw [cyclicTriplePairing_def, skewBracket_swap c u, map_neg, LinearMap.neg_apply,
      C.pairing_symm (skewBracket R L₀ ![b, c]) u]
    abel
  rw [cyclicTriplePairing_def, map_add, map_add,
    C.anchorAct_pairing_skewBracket w x y z,
    C.anchorAct_pairing_skewBracket w y z x,
    C.anchorAct_pairing_skewBracket w z x y]
  have hcomm_z : C.anchorAct x (C.anchorAct y (C.pairing w z)) -
      C.anchorAct y (C.anchorAct x (C.pairing w z)) =
      C.anchorAct (skewBracket R L₀ ![x, y]) (C.pairing w z) :=
    (C.anchorAct_skewBracket x y (C.pairing w z)).symm
  have hcomm_x : C.anchorAct y (C.anchorAct z (C.pairing w x)) -
      C.anchorAct z (C.anchorAct y (C.pairing w x)) =
      C.anchorAct (skewBracket R L₀ ![y, z]) (C.pairing w x) :=
    (C.anchorAct_skewBracket y z (C.pairing w x)).symm
  have hcomm_y : C.anchorAct z (C.anchorAct x (C.pairing w y)) -
      C.anchorAct x (C.anchorAct z (C.pairing w y)) =
      C.anchorAct (skewBracket R L₀ ![z, x]) (C.pairing w y) :=
    (C.anchorAct_skewBracket z x (C.pairing w y)).symm
  have hB :
      (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, x], y]) z -
          C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, y], x]) z) +
        (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, y], z]) x -
          C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, z], y]) x) +
        (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, z], x]) y -
          C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, x], z]) y) +
        (C.pairing (skewBracket R L₀ ![x, y]) (skewBracket R L₀ ![w, z]) +
          C.pairing (skewBracket R L₀ ![y, z]) (skewBracket R L₀ ![w, x]) +
          C.pairing (skewBracket R L₀ ![z, x]) (skewBracket R L₀ ![w, y])) =
      C.cyclicTriplePairing (skewBracket R L₀ ![w, x]) y z -
        C.cyclicTriplePairing (skewBracket R L₀ ![w, y]) x z +
        C.cyclicTriplePairing (skewBracket R L₀ ![w, z]) x y := by
    have e1 := expand_T (skewBracket R L₀ ![w, x]) y z
    have e2 := expand_T (skewBracket R L₀ ![w, y]) x z
    have e3 := expand_T (skewBracket R L₀ ![w, z]) x y
    rw [C.pairing_symm (skewBracket R L₀ ![x, y]) (skewBracket R L₀ ![w, z]),
      C.pairing_symm (skewBracket R L₀ ![y, z]) (skewBracket R L₀ ![w, x]),
      skewBracket_swap x z, map_neg, LinearMap.neg_apply,
      C.pairing_symm (skewBracket R L₀ ![x, z]) (skewBracket R L₀ ![w, y])]
    calc
      (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, x], y]) z -
          C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, y], x]) z) +
        (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, y], z]) x -
          C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, z], y]) x) +
        (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, z], x]) y -
          C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, x], z]) y) +
        (C.pairing (skewBracket R L₀ ![w, z]) (skewBracket R L₀ ![x, y]) +
          C.pairing (skewBracket R L₀ ![w, x]) (skewBracket R L₀ ![y, z]) +
          -C.pairing (skewBracket R L₀ ![w, y]) (skewBracket R L₀ ![x, z]))
        = (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, x], y]) z -
            C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, x], z]) y +
            C.pairing (skewBracket R L₀ ![w, x]) (skewBracket R L₀ ![y, z])) -
          (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, y], x]) z -
            C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, y], z]) x +
            C.pairing (skewBracket R L₀ ![w, y]) (skewBracket R L₀ ![x, z])) +
          (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, z], x]) y -
            C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, z], y]) x +
            C.pairing (skewBracket R L₀ ![w, z]) (skewBracket R L₀ ![x, y])) := by abel
      _ = C.cyclicTriplePairing (skewBracket R L₀ ![w, x]) y z -
          C.cyclicTriplePairing (skewBracket R L₀ ![w, y]) x z +
          C.cyclicTriplePairing (skewBracket R L₀ ![w, z]) x y := by
        rw [e1, e2, e3]
        abel
  have hC :
      (⅟(2 : R) * ⅟(2 : R)) •
          (C.anchorAct z (C.anchorAct x (C.pairing w y)) -
            C.anchorAct z (C.anchorAct y (C.pairing w x))) +
        ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![x, y]) (C.pairing w z) +
        ((⅟(2 : R) * ⅟(2 : R)) •
          (C.anchorAct x (C.anchorAct y (C.pairing w z)) -
            C.anchorAct x (C.anchorAct z (C.pairing w y))) +
          ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![y, z]) (C.pairing w x)) +
        ((⅟(2 : R) * ⅟(2 : R)) •
          (C.anchorAct y (C.anchorAct z (C.pairing w x)) -
            C.anchorAct y (C.anchorAct x (C.pairing w z))) +
          ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![z, x]) (C.pairing w y)) =
      (3 : R) • (⅟(2 : R) * ⅟(2 : R)) •
          (C.anchorAct (skewBracket R L₀ ![x, y]) (C.pairing w z) +
            C.anchorAct (skewBracket R L₀ ![y, z]) (C.pairing w x) +
            C.anchorAct (skewBracket R L₀ ![z, x]) (C.pairing w y)) := by
    have hq :
        (C.anchorAct z (C.anchorAct x (C.pairing w y)) -
            C.anchorAct z (C.anchorAct y (C.pairing w x))) +
          (C.anchorAct x (C.anchorAct y (C.pairing w z)) -
            C.anchorAct x (C.anchorAct z (C.pairing w y))) +
          (C.anchorAct y (C.anchorAct z (C.pairing w x)) -
            C.anchorAct y (C.anchorAct x (C.pairing w z))) =
        C.anchorAct (skewBracket R L₀ ![x, y]) (C.pairing w z) +
          C.anchorAct (skewBracket R L₀ ![y, z]) (C.pairing w x) +
          C.anchorAct (skewBracket R L₀ ![z, x]) (C.pairing w y) := by
      rw [← hcomm_z, ← hcomm_x, ← hcomm_y]
      abel
    set S := C.anchorAct (skewBracket R L₀ ![x, y]) (C.pairing w z) +
      C.anchorAct (skewBracket R L₀ ![y, z]) (C.pairing w x) +
      C.anchorAct (skewBracket R L₀ ![z, x]) (C.pairing w y)
    have hLHS :
        (⅟(2 : R) * ⅟(2 : R)) •
            (C.anchorAct z (C.anchorAct x (C.pairing w y)) -
              C.anchorAct z (C.anchorAct y (C.pairing w x))) +
          ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![x, y]) (C.pairing w z) +
          ((⅟(2 : R) * ⅟(2 : R)) •
            (C.anchorAct x (C.anchorAct y (C.pairing w z)) -
              C.anchorAct x (C.anchorAct z (C.pairing w y))) +
            ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![y, z]) (C.pairing w x)) +
          ((⅟(2 : R) * ⅟(2 : R)) •
            (C.anchorAct y (C.anchorAct z (C.pairing w x)) -
              C.anchorAct y (C.anchorAct x (C.pairing w z))) +
            ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![z, x]) (C.pairing w y)) =
        (⅟(2 : R) * ⅟(2 : R)) •
            ((C.anchorAct z (C.anchorAct x (C.pairing w y)) -
              C.anchorAct z (C.anchorAct y (C.pairing w x))) +
            (C.anchorAct x (C.anchorAct y (C.pairing w z)) -
              C.anchorAct x (C.anchorAct z (C.pairing w y))) +
            (C.anchorAct y (C.anchorAct z (C.pairing w x)) -
              C.anchorAct y (C.anchorAct x (C.pairing w z)))) +
          ⅟(2 : R) • S := by
      simp only [S, smul_add]
      abel
    have hsum : ⅟(2 : R) * ⅟(2 : R) + ⅟(2 : R) = (3 : R) * (⅟(2 : R) * ⅟(2 : R)) := by
      calc
        ⅟(2 : R) * ⅟(2 : R) + ⅟(2 : R)
          = ⅟(2 : R) * ⅟(2 : R) + ((2 : R) * ⅟(2 : R)) * ⅟(2 : R) := by
            rw [mul_invOf_self, one_mul]
        _ = (3 : R) * (⅟(2 : R) * ⅟(2 : R)) := by ring
    rw [hLHS, hq, ← add_smul, hsum, mul_smul]
  calc
    C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, x], y]) z -
        C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, y], x]) z +
        C.pairing (skewBracket R L₀ ![x, y]) (skewBracket R L₀ ![w, z]) +
        (⅟(2 : R) * ⅟(2 : R)) •
          (C.anchorAct z (C.anchorAct x (C.pairing w y)) -
            C.anchorAct z (C.anchorAct y (C.pairing w x))) +
        ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![x, y]) (C.pairing w z) +
      (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, y], z]) x -
        C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, z], y]) x +
        C.pairing (skewBracket R L₀ ![y, z]) (skewBracket R L₀ ![w, x]) +
        (⅟(2 : R) * ⅟(2 : R)) •
          (C.anchorAct x (C.anchorAct y (C.pairing w z)) -
            C.anchorAct x (C.anchorAct z (C.pairing w y))) +
        ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![y, z]) (C.pairing w x)) +
      (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, z], x]) y -
        C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, x], z]) y +
        C.pairing (skewBracket R L₀ ![z, x]) (skewBracket R L₀ ![w, y]) +
        (⅟(2 : R) * ⅟(2 : R)) •
          (C.anchorAct y (C.anchorAct z (C.pairing w x)) -
            C.anchorAct y (C.anchorAct x (C.pairing w z))) +
        ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![z, x]) (C.pairing w y))
      = ((C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, x], y]) z -
            C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, y], x]) z) +
          (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, y], z]) x -
            C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, z], y]) x) +
          (C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, z], x]) y -
            C.pairing (skewBracket R L₀ ![skewBracket R L₀ ![w, x], z]) y) +
          (C.pairing (skewBracket R L₀ ![x, y]) (skewBracket R L₀ ![w, z]) +
            C.pairing (skewBracket R L₀ ![y, z]) (skewBracket R L₀ ![w, x]) +
            C.pairing (skewBracket R L₀ ![z, x]) (skewBracket R L₀ ![w, y]))) +
        ((⅟(2 : R) * ⅟(2 : R)) •
            (C.anchorAct z (C.anchorAct x (C.pairing w y)) -
              C.anchorAct z (C.anchorAct y (C.pairing w x))) +
          ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![x, y]) (C.pairing w z) +
          ((⅟(2 : R) * ⅟(2 : R)) •
            (C.anchorAct x (C.anchorAct y (C.pairing w z)) -
              C.anchorAct x (C.anchorAct z (C.pairing w y))) +
            ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![y, z]) (C.pairing w x)) +
          ((⅟(2 : R) * ⅟(2 : R)) •
            (C.anchorAct y (C.anchorAct z (C.pairing w x)) -
              C.anchorAct y (C.anchorAct x (C.pairing w z))) +
            ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![z, x]) (C.pairing w y))) := by abel
    _ = _ := by rw [hB, hC]

end InvertibleTwo

section InvertibleTwoThree

variable {R : Type u} {L₀ : Type v} {L₁ : Type w} [CommRing R]
  [Invertible (2 : R)] [Invertible (3 : R)]
  [LeftLeibnizRing L₀] [LeftLeibnizAlgebra R L₀] [AddCommGroup L₁] [Module R L₁]
  (C : CourantDorfmanExtension R L₀ L₁)

/-- Alternating Roytenberg–Weinstein ternary Jacobiator
`l₃(x, y, z) := (1 / 6) (⟨⟦x, y⟧, z⟩ + ⟨⟦y, z⟧, x⟩ + ⟨⟦z, x⟧, y⟩)`. -/
def jacobiatorThree : L₀ [⋀^Fin 3]→ₗ[R] L₁ :=
  AlternatingMap.mk
    (MultilinearMap.mk'
      (fun v ↦ (⅟(2 : R) * ⅟(3 : R)) • C.cyclicTriplePairing (v 0) (v 1) (v 2))
      (fun v i p q ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
            Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
            cyclicTriplePairing_def, skewBracket_add_left, skewBracket_add_right,
            map_add, LinearMap.add_apply, smul_add]
          abel
        · simp only [Fin.mk_one, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
            Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
            cyclicTriplePairing_def, skewBracket_add_left, skewBracket_add_right,
            map_add, LinearMap.add_apply, smul_add]
          abel
        · simp only [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
            cyclicTriplePairing_def, skewBracket_add_left, skewBracket_add_right,
            map_add, LinearMap.add_apply, smul_add]
          abel)
      (fun v i r p ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self, RingHom.id_apply,
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
            Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
            cyclicTriplePairing_def, skewBracket_smul_left, skewBracket_smul_right,
            map_smul, LinearMap.smul_apply, ← smul_add]
          rw [smul_comm]
        · simp only [Fin.mk_one, Function.update_self, RingHom.id_apply,
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
            Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
            cyclicTriplePairing_def, skewBracket_smul_left, skewBracket_smul_right,
            map_smul, LinearMap.smul_apply, ← smul_add]
          rw [smul_comm]
        · simp only [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, Function.update_self,
            RingHom.id_apply,
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
            cyclicTriplePairing_def, skewBracket_smul_left, skewBracket_smul_right,
            map_smul, LinearMap.smul_apply, ← smul_add]
          rw [smul_comm]))
    (fun v i j hv hij ↦ by
      change (⅟(2 : R) * ⅟(3 : R)) • C.cyclicTriplePairing (v 0) (v 1) (v 2) = 0
      have hzero : C.cyclicTriplePairing (v 0) (v 1) (v 2) = 0 := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · change v 0 = v 1 at hv
          rw [hv, cyclicTriplePairing_def, skewBracket_self, skewBracket_swap (v 1) (v 2),
            map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply]
          abel
        · change v 0 = v 2 at hv
          rw [hv, cyclicTriplePairing_def, skewBracket_self, skewBracket_swap (v 1) (v 2),
            map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply]
          abel
        · change v 1 = v 0 at hv
          rw [hv, cyclicTriplePairing_def, skewBracket_self, skewBracket_swap (v 0) (v 2),
            map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply]
          abel
        · exact absurd rfl hij
        · change v 1 = v 2 at hv
          rw [hv, cyclicTriplePairing_def, skewBracket_self, skewBracket_swap (v 0) (v 2),
            map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply]
          abel
        · change v 2 = v 0 at hv
          rw [hv, cyclicTriplePairing_def, skewBracket_self, skewBracket_swap (v 0) (v 1),
            map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply]
          abel
        · change v 2 = v 1 at hv
          rw [hv, cyclicTriplePairing_def, skewBracket_self, skewBracket_swap (v 0) (v 1),
            map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply]
          abel
        · exact absurd rfl hij
      rw [hzero, smul_zero])

@[simp, grind =]
theorem jacobiatorThree_apply (x y z : L₀) :
    C.jacobiatorThree ![x, y, z] =
      (⅟(2 : R) * ⅟(3 : R)) •
        (C.pairing (skewBracket R L₀ ![x, y]) z +
          C.pairing (skewBracket R L₀ ![y, z]) x +
          C.pairing (skewBracket R L₀ ![z, x]) y) := by rfl

/-- **Homotopy Jacobi identity for `skewBracket`**:
`⟦⟦x, y⟧, z⟧ + ⟦⟦y, z⟧, x⟧ + ⟦⟦z, x⟧, y⟧ = 𝓓 (l₃(x, y, z))`. -/
theorem skewBracket_jacobi_eq_diffLift (x y z : L₀) :
    skewBracket R L₀ ![skewBracket R L₀ ![x, y], z] +
        skewBracket R L₀ ![skewBracket R L₀ ![y, z], x] +
        skewBracket R L₀ ![skewBracket R L₀ ![z, x], y] =
      C.diffLift (C.jacobiatorThree ![x, y, z]) := by
  let J := skewBracket R L₀ ![skewBracket R L₀ ![x, y], z] +
    skewBracket R L₀ ![skewBracket R L₀ ![y, z], x] +
    skewBracket R L₀ ![skewBracket R L₀ ![z, x], y]
  have step1 : ∀ a b c : L₀,
      skewBracket R L₀ ![skewBracket R L₀ ![a, b], c] =
        ⁅⁅a, b⁆, c⁆ - ⅟(2 : R) • C.diffLift (C.pairing (skewBracket R L₀ ![a, b]) c) := by
    intro a b c
    have hm := C.lie_eq_skewBracket_add (skewBracket R L₀ ![a, b]) c
    rw [C.skewBracket_lie_left a b c] at hm
    exact eq_sub_of_add_eq hm.symm
  have hJ1 : J = (⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆) -
      ⅟(2 : R) • C.diffLift (C.cyclicTriplePairing x y z) := by
    dsimp [J]
    rw [step1 x y z, step1 y z x, step1 z x y, cyclicTriplePairing_def, map_add, map_add,
      smul_add, smul_add]
    abel
  have hleib_sum :
      ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ =
        (2 : R) • (⁅x, skewBracket R L₀ ![y, z]⁆ + ⁅y, skewBracket R L₀ ![z, x]⁆ +
          ⁅z, skewBracket R L₀ ![x, y]⁆) := by
    have h2 : ∀ a b c : L₀,
        (2 : R) • ⁅a, skewBracket R L₀ ![b, c]⁆ = ⁅a, ⁅b, c⁆⁆ - ⁅a, ⁅c, b⁆⁆ := by
      intro a b c
      rw [skewBracket_apply, LeftLeibnizAlgebra.lie_smul, smul_invOf_smul,
        LeftLeibnizRing.lie_sub]
    rw [smul_add, smul_add, h2 x y z, h2 y z x, h2 z x y,
      LeftLeibnizRing.leibniz_lie x y z, LeftLeibnizRing.leibniz_lie y z x,
      LeftLeibnizRing.leibniz_lie z x y]
    abel
  have hrhs_term : ∀ a u : L₀,
      (2 : R) • ⁅a, u⁆ = -(2 : R) • skewBracket R L₀ ![u, a] + C.diffLift (C.pairing u a) := by
    intro a u
    rw [C.lie_eq_skewBracket_add a u, skewBracket_swap u a, C.pairing_symm a u, smul_add,
      smul_neg, neg_smul, smul_invOf_smul]
  have hleib_eval :
      ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ =
        -(2 : R) • J + C.diffLift (C.cyclicTriplePairing x y z) := by
    rw [hleib_sum, smul_add, smul_add, hrhs_term x (skewBracket R L₀ ![y, z]),
      hrhs_term y (skewBracket R L₀ ![z, x]), hrhs_term z (skewBracket R L₀ ![x, y]),
      cyclicTriplePairing_def, map_add, map_add]
    dsimp [J]
    simp only [neg_smul, smul_add]
    abel
  rw [hleib_eval] at hJ1
  have h3J : (3 : R) • J = ⅟(2 : R) • C.diffLift (C.cyclicTriplePairing x y z) := by
    have h3 : (3 : R) • J = J + (2 : R) • J := by
      rw [show (3 : R) = 1 + 2 by norm_num, add_smul, one_smul]
    have h12 : (1 : R) - ⅟(2 : R) = ⅟(2 : R) := by
      calc
        (1 : R) - ⅟(2 : R) = (2 : R) * ⅟(2 : R) - ⅟(2 : R) := by rw [mul_invOf_self]
        _ = ⅟(2 : R) := by ring
    have hhalf : C.diffLift (C.cyclicTriplePairing x y z) -
        ⅟(2 : R) • C.diffLift (C.cyclicTriplePairing x y z) =
        ⅟(2 : R) • C.diffLift (C.cyclicTriplePairing x y z) := by
      set v := C.diffLift (C.cyclicTriplePairing x y z)
      calc
        v - ⅟(2 : R) • v = (1 : R) • v - ⅟(2 : R) • v := by rw [one_smul]
        _ = ((1 : R) - ⅟(2 : R)) • v := (sub_smul 1 ⅟(2 : R) v).symm
        _ = ⅟(2 : R) • v := by rw [h12]
    rw [h3]
    calc
      J + (2 : R) • J
        = (-(2 : R) • J + C.diffLift (C.cyclicTriplePairing x y z) -
            ⅟(2 : R) • C.diffLift (C.cyclicTriplePairing x y z)) + (2 : R) • J := by
          rw [← hJ1]
      _ = C.diffLift (C.cyclicTriplePairing x y z) -
            ⅟(2 : R) • C.diffLift (C.cyclicTriplePairing x y z) := by
          rw [neg_smul]
          abel
      _ = ⅟(2 : R) • C.diffLift (C.cyclicTriplePairing x y z) := hhalf
  have hJ_final : J = (⅟(2 : R) * ⅟(3 : R)) • C.diffLift (C.cyclicTriplePairing x y z) := by
    calc
      J = ⅟(3 : R) • ((3 : R) • J) := (invOf_smul_smul (3 : R) J).symm
      _ = ⅟(3 : R) • (⅟(2 : R) • C.diffLift (C.cyclicTriplePairing x y z)) := by rw [h3J]
      _ = (⅟(2 : R) * ⅟(3 : R)) • C.diffLift (C.cyclicTriplePairing x y z) := by
        rw [smul_smul, mul_comm]
  rw [jacobiatorThree_apply, ← cyclicTriplePairing_def, map_smul]
  exact hJ_final

/-- Homotopy module compatibility for `⅟2 • anchorAct` and `jacobiatorThree`:
`l₂Mixed ⟦x, y⟧ f - l₂Mixed x (l₂Mixed y f) + l₂Mixed y (l₂Mixed x f) = l₃(x, y, 𝓓 f)`. -/
theorem half_anchorAct_jacobi_mixed (x y : L₀) (f : L₁) :
    ⅟(2 : R) • C.anchorAct (skewBracket R L₀ ![x, y]) f -
        ⅟(2 : R) • C.anchorAct x (⅟(2 : R) • C.anchorAct y f) +
        ⅟(2 : R) • C.anchorAct y (⅟(2 : R) • C.anchorAct x f) =
      C.jacobiatorThree ![x, y, C.diffLift f] := by
  rw [jacobiatorThree_apply, C.skewBracket_diffLift_right y f, C.skewBracket_diffLift_left f x,
    map_neg, LinearMap.neg_apply, C.pairing_symm (C.diffLift _) x,
    C.pairing_symm (C.diffLift _) y, ← C.anchorAct_apply (skewBracket R L₀ ![x, y]) f,
    ← C.anchorAct_apply x (⅟(2 : R) • C.anchorAct y f),
    ← C.anchorAct_apply y (⅟(2 : R) • C.anchorAct x f),
    map_smul, map_smul, C.anchorAct_skewBracket x y f, smul_sub, smul_smul, smul_smul]
  set A := C.anchorAct x (C.anchorAct y f)
  set B := C.anchorAct y (C.anchorAct x f)
  have h1_sub : (1 : R) - ⅟(2 : R) = ⅟(2 : R) := by
    calc
      (1 : R) - ⅟(2 : R) = (2 : R) * ⅟(2 : R) - ⅟(2 : R) := by rw [mul_invOf_self]
      _ = ⅟(2 : R) := by ring
  have h1_add : (1 : R) + ⅟(2 : R) = (3 : R) * ⅟(2 : R) := by
    calc
      (1 : R) + ⅟(2 : R) = (2 : R) * ⅟(2 : R) + ⅟(2 : R) := by rw [mul_invOf_self]
      _ = (3 : R) * ⅟(2 : R) := by ring
  have hcoef : ⅟(2 : R) - ⅟(2 : R) * ⅟(2 : R) =
      (⅟(2 : R) * ⅟(3 : R)) * (1 + ⅟(2 : R)) := by
    calc
      ⅟(2 : R) - ⅟(2 : R) * ⅟(2 : R)
        = ⅟(2 : R) * ((1 : R) - ⅟(2 : R)) := by ring
      _ = ⅟(2 : R) * ⅟(2 : R) := by rw [h1_sub]
      _ = ⅟(2 : R) * (⅟(3 : R) * (3 : R)) * ⅟(2 : R) := by
        rw [invOf_mul_self, mul_one]
      _ = (⅟(2 : R) * ⅟(3 : R)) * ((3 : R) * ⅟(2 : R)) := by ring
      _ = (⅟(2 : R) * ⅟(3 : R)) * (1 + ⅟(2 : R)) := by rw [← h1_add]
  have hlhs :
      (⅟(2 : R) • A - ⅟(2 : R) • B) - (⅟(2 : R) * ⅟(2 : R)) • A + (⅟(2 : R) * ⅟(2 : R)) • B =
        (⅟(2 : R) - ⅟(2 : R) * ⅟(2 : R)) • (A - B) := by
    rw [sub_smul, smul_sub, smul_sub]
    abel
  have hrhs :
      (⅟(2 : R) * ⅟(3 : R)) • ((A - B) + ⅟(2 : R) • A + -(⅟(2 : R) • B)) =
        ((⅟(2 : R) * ⅟(3 : R)) * (1 + ⅟(2 : R))) • (A - B) := by
    rw [mul_smul (⅟(2 : R) * ⅟(3 : R)) (1 + ⅟(2 : R))]
    congr 1
    rw [add_smul, one_smul, smul_sub]
    abel
  rw [hlhs, hrhs, hcoef]

private lemma jacobiator_four_proof (w x y z : L₀) :
    ⅟(2 : R) • C.anchorAct w (C.jacobiatorThree ![x, y, z]) -
      ⅟(2 : R) • C.anchorAct x (C.jacobiatorThree ![w, y, z]) +
      ⅟(2 : R) • C.anchorAct y (C.jacobiatorThree ![w, x, z]) -
      ⅟(2 : R) • C.anchorAct z (C.jacobiatorThree ![w, x, y]) -
      C.jacobiatorThree ![skewBracket R L₀ ![w, x], y, z] +
      C.jacobiatorThree ![skewBracket R L₀ ![w, y], x, z] -
      C.jacobiatorThree ![skewBracket R L₀ ![w, z], x, y] -
      C.jacobiatorThree ![skewBracket R L₀ ![x, y], w, z] +
      C.jacobiatorThree ![skewBracket R L₀ ![x, z], w, y] -
      C.jacobiatorThree ![skewBracket R L₀ ![y, z], w, x] = 0 := by
  have hT_lin : ∀ u a b : L₀,
      C.cyclicTriplePairing (-u) a b = -C.cyclicTriplePairing u a b := fun u a b ↦ by
    rw [cyclicTriplePairing_def, cyclicTriplePairing_def, skewBracket_neg_left,
      skewBracket_neg_right, map_neg, LinearMap.neg_apply, map_neg, map_neg, LinearMap.neg_apply]
    abel
  have h_alt_sum :
      C.anchorAct w (C.cyclicTriplePairing x y z) -
        C.anchorAct x (C.cyclicTriplePairing w y z) +
        C.anchorAct y (C.cyclicTriplePairing w x z) -
        C.anchorAct z (C.cyclicTriplePairing w x y) =
      (2 : R) •
        (C.cyclicTriplePairing (skewBracket R L₀ ![w, x]) y z -
          C.cyclicTriplePairing (skewBracket R L₀ ![w, y]) x z +
          C.cyclicTriplePairing (skewBracket R L₀ ![w, z]) x y +
          C.cyclicTriplePairing (skewBracket R L₀ ![x, y]) w z -
          C.cyclicTriplePairing (skewBracket R L₀ ![x, z]) w y +
          C.cyclicTriplePairing (skewBracket R L₀ ![y, z]) w x) := by
    rw [C.anchorAct_cyclicTriplePairing w x y z,
      C.anchorAct_cyclicTriplePairing x w y z,
      C.anchorAct_cyclicTriplePairing y w x z,
      C.anchorAct_cyclicTriplePairing z w x y]
    simp only [skewBracket_swap x w, skewBracket_swap y w, skewBracket_swap y x,
      skewBracket_swap z w, skewBracket_swap z x, skewBracket_swap z y, hT_lin,
      map_neg, LinearMap.neg_apply, C.pairing_symm z w, C.pairing_symm y w, C.pairing_symm x w,
      C.pairing_symm z x, C.pairing_symm y x, C.pairing_symm z y,
      smul_add, smul_sub, smul_neg, two_smul]
    abel
  simp only [jacobiatorThree_apply, ← cyclicTriplePairing_def, map_smul, smul_smul]
  have hcollect :
      (⅟(2 : R) * (⅟(2 : R) * ⅟(3 : R))) • C.anchorAct w (C.cyclicTriplePairing x y z) -
        (⅟(2 : R) * (⅟(2 : R) * ⅟(3 : R))) • C.anchorAct x (C.cyclicTriplePairing w y z) +
        (⅟(2 : R) * (⅟(2 : R) * ⅟(3 : R))) • C.anchorAct y (C.cyclicTriplePairing w x z) -
        (⅟(2 : R) * (⅟(2 : R) * ⅟(3 : R))) • C.anchorAct z (C.cyclicTriplePairing w x y) -
        (⅟(2 : R) * ⅟(3 : R)) • C.cyclicTriplePairing (skewBracket R L₀ ![w, x]) y z +
        (⅟(2 : R) * ⅟(3 : R)) • C.cyclicTriplePairing (skewBracket R L₀ ![w, y]) x z -
        (⅟(2 : R) * ⅟(3 : R)) • C.cyclicTriplePairing (skewBracket R L₀ ![w, z]) x y -
        (⅟(2 : R) * ⅟(3 : R)) • C.cyclicTriplePairing (skewBracket R L₀ ![x, y]) w z +
        (⅟(2 : R) * ⅟(3 : R)) • C.cyclicTriplePairing (skewBracket R L₀ ![x, z]) w y -
        (⅟(2 : R) * ⅟(3 : R)) • C.cyclicTriplePairing (skewBracket R L₀ ![y, z]) w x =
      (⅟(2 : R) * (⅟(2 : R) * ⅟(3 : R))) •
          (C.anchorAct w (C.cyclicTriplePairing x y z) -
            C.anchorAct x (C.cyclicTriplePairing w y z) +
            C.anchorAct y (C.cyclicTriplePairing w x z) -
            C.anchorAct z (C.cyclicTriplePairing w x y)) -
        (⅟(2 : R) * ⅟(3 : R)) •
          (C.cyclicTriplePairing (skewBracket R L₀ ![w, x]) y z -
            C.cyclicTriplePairing (skewBracket R L₀ ![w, y]) x z +
            C.cyclicTriplePairing (skewBracket R L₀ ![w, z]) x y +
            C.cyclicTriplePairing (skewBracket R L₀ ![x, y]) w z -
            C.cyclicTriplePairing (skewBracket R L₀ ![x, z]) w y +
            C.cyclicTriplePairing (skewBracket R L₀ ![y, z]) w x) := by
    simp only [smul_add, smul_sub]
    abel
  rw [hcollect, h_alt_sum, smul_smul]
  have hmul2 : (⅟(2 : R) * (⅟(2 : R) * ⅟(3 : R))) * (2 : R) = ⅟(2 : R) * ⅟(3 : R) := by
    calc
      (⅟(2 : R) * (⅟(2 : R) * ⅟(3 : R))) * (2 : R)
        = (⅟(2 : R) * (2 : R)) * (⅟(2 : R) * ⅟(3 : R)) := by ring
      _ = ⅟(2 : R) * ⅟(3 : R) := by rw [invOf_mul_self, one_mul]
  rw [hmul2, sub_self]

/-- **Algebraic Roytenberg–Weinstein Theorem**: every `CourantDorfmanExtension R L₀ L₁` over a
commutative ring `R` with `2, 3 ∈ Rˣ` canonically defines a semistrict `2`-term $L_\infty$-algebra
`DifferentialGraded.LieTwoAlgebra R L₀ L₁` with unary differential `diffLift`, binary bracket
`skewBracket`, mixed bracket `⅟2 • anchorAct`, and ternary Jacobiator `jacobiatorThree`. -/
def toLieTwoAlgebra : DifferentialGraded.LieTwoAlgebra R L₀ L₁ where
  d₁ := C.diffLift
  l₂ := skewBracket R L₀
  l₂Mixed := ⅟(2 : R) • C.anchorAct
  l₃ := C.jacobiatorThree
  d₁_mixed x f := by
    simp only [LinearMap.smul_apply, C.skewBracket_diffLift_right]
  mixed_d₁ f g := by
    simp only [LinearMap.smul_apply, C.anchorAct_diffLift_left, smul_zero, add_zero]
  jacobi_l₀ := C.skewBracket_jacobi_eq_diffLift
  jacobi_mixed x y f := by
    simp only [LinearMap.smul_apply]
    exact C.half_anchorAct_jacobi_mixed x y f
  jacobiator_four w x y z := by
    simp only [LinearMap.smul_apply]
    exact C.jacobiator_four_proof w x y z

@[simp, grind =]
theorem toLieTwoAlgebra_d₁ : C.toLieTwoAlgebra.d₁ = C.diffLift := by rfl

@[simp, grind =]
theorem toLieTwoAlgebra_l₂ : C.toLieTwoAlgebra.l₂ = skewBracket R L₀ := by rfl

@[simp, grind =]
theorem toLieTwoAlgebra_l₂Mixed : C.toLieTwoAlgebra.l₂Mixed = ⅟(2 : R) • C.anchorAct := by rfl

@[simp, grind =]
theorem toLieTwoAlgebra_l₃ : C.toLieTwoAlgebra.l₃ = C.jacobiatorThree := by rfl

end InvertibleTwoThree

end CourantDorfmanExtension

end RoytenbergWeinstein

end LeftLeibnizAlgebra
