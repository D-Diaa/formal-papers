/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.KupershmidtOperator.TensorCYBE
public import PaperLib.Algebra.Lie.OuterAction
public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra

/-!
# Sklyanin Biderivations, Schouten–Jacobiator Identities, and Classical $r$-Matrix Poisson Brackets

Given an `R`-Lie algebra `L`, a commutative `R`-algebra `A`, and `R`-linear maps
`X_R, X_L : L →ₗ[R] Derivation R A A` (modeling right-invariant and left-invariant vector fields on
a Lie group), any tensor `r : L ⊗[R] L` induces the algebraic **Sklyanin bracket**
`{f, g} = r^{αβ} (X_R α f * X_R β g - X_L α f * X_L β g)` (`LieAlgebra.sklyaninBracket`).
All definitions and results are proved over arbitrary commutative rings under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Building on `PaperLib.Algebra.Lie.KupershmidtOperator.TensorCYBE` (`IsSkewSymmRMatrix`,
`cybeTensor`, `SatisfiesCYBE`, `SatisfiesModifiedCYBE`) and
`PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra` (`LinearMap.IsPoissonBracket`), we
establish:

1. **Bilinear and trilinear derivation evaluations**: `LieAlgebra.derivationTensorEval` and
   `LieAlgebra.derivationTensorEval3`, contracting `L ⊗[R] L` and `L ⊗[R] (L ⊗[R] L)` against
   derivations of `A`, together with right Leibniz rules and swap identities.
2. **Commuting-pair CYBE criterion**: `LieAlgebra.satisfiesCYBE_sub_rTensorSwap_of_commute` showing
   that `u ⊗ₜ[R] v - v ⊗ₜ[R] u` has vanishing individual leg brackets `cybeBracket1213`,
   `cybeBracket1223`, `cybeBracket1323` and satisfies `SatisfiesCYBE` whenever `⁅u, v⁆ = 0`.
3. **Sklyanin bracket and Drinfeld–Sklyanin Jacobiator theorem**: for `r = t - rTensorSwap R L t`
   (and hence for every `IsSkewSymmRMatrix r` when `Invertible (2 : R)`), if `X_L` is a Lie
   homomorphism (`⁅X_L u, X_L v⁆ = X_L ⁅u, v⁆`), `X_R` is a Lie anti-homomorphism
   (`⁅X_R u, X_R v⁆ = -X_R ⁅u, v⁆`), and `X_R`, `X_L` commute (`⁅X_R u, X_L v⁆ = 0`), the cyclic
   Jacobiator of `sklyaninBracket X_R X_L r` equals
   `derivationTensorEval3 X_L (cybeTensor r) - derivationTensorEval3 X_R (cybeTensor r)`. In
   particular, `sklyaninBracket X_R X_L r` is a Poisson bracket (`LinearMap.IsPoissonBracket`)
   whenever `SatisfiesCYBE r`, or more generally whenever the left and right trilinear evaluations
   of `cybeTensor r` coincide.

## Main definitions

* `LieAlgebra.derivationTensorEval`: contraction of `L ⊗[R] L` against
  `X : L →ₗ[R] Derivation R A A`.
* `LieAlgebra.derivationTensorEval3`: trilinear contraction of `L ⊗[R] (L ⊗[R] L)` against `X`.
* `LieAlgebra.sklyaninBracket`: algebraic Sklyanin bracket associated with `(X_R, X_L)` and `r`.

## Main results

* `LieAlgebra.cybeBracket1213_sub_rTensorSwap_of_commute`,
  `LieAlgebra.cybeBracket1223_sub_rTensorSwap_of_commute`,
  `LieAlgebra.cybeBracket1323_sub_rTensorSwap_of_commute`,
  `LieAlgebra.satisfiesCYBE_sub_rTensorSwap_of_commute`: CYBE for commuting wedge pairs.
* `LieAlgebra.IsSkewSymmRMatrix.sklyaninBracket_self`,
  `LieAlgebra.IsSkewSymmRMatrix.sklyaninBracket_skew`,
  `LieAlgebra.sklyaninBracket_leibniz_right`: skew-symmetry and right Leibniz rule.
* `LieAlgebra.jacobi_derivationTensorEval_sub_rTensorSwap_of_hom`,
  `LieAlgebra.jacobi_derivationTensorEval_sub_rTensorSwap_of_antiHom`,
  `LieAlgebra.jacobi_sklyaninBracket_sub_rTensorSwap`: Drinfeld–Sklyanin Schouten–Jacobiator
  identities.
* `LieAlgebra.isPoissonBracket_sklyaninBracket_sub_rTensorSwap_iff`,
  `LieAlgebra.isPoissonBracket_sklyaninBracket_sub_rTensorSwap_of_satisfiesCYBE`,
  `LieAlgebra.IsSkewSymmRMatrix.isPoissonBracket_sklyaninBracket_iff`,
  `LieAlgebra.IsSkewSymmRMatrix.isPoissonBracket_sklyaninBracket_of_satisfiesCYBE`: exact Poisson
  bracket criteria for Sklyanin brackets.
* `LieAlgebra.exists_nontrivial_sklyanin_poissonBracket_polynomial`: positive and negative
  separation witness on two-variable polynomials over any nontrivial commutative ring.

## References

* A. A. Belavin and V. G. Drinfeld, *Solutions of the classical Yang-Baxter equation for simple
  Lie algebras*, Funct. Anal. Appl. 16 (1982), no. 3, 159–180. `doi:10.1007/bf01081585`
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics, Vol. 6,
  American Mathematical Society, Providence, RI, 1995. `doi:10.1090/gsm/006`
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics, Vol. 155, Springer-Verlag,
  New York, 1995. `doi:10.1007/978-1-4612-0783-2`
* P. P. Kulish, N. Yu. Reshetikhin, and E. K. Sklyanin, *Yang-Baxter equation and representation
  theory: I*, Lett. Math. Phys. 5 (1981), no. 5, 393–403. `doi:10.1007/bf02285311`
* C. Laurent-Gengoux, A. Pichereau, and P. Vanhaecke, *Poisson Structures*, Grundlehren der
  mathematischen Wissenschaften, Vol. 347, Springer, Berlin, 2012.
  `doi:10.1007/978-3-642-31090-4`
* M. A. Semenov-Tyan-Shanskii, *What is a classical r-matrix?*, Funct. Anal. Appl. 17 (1983),
  no. 4, 259–272. `doi:10.1007/bf01076717`

## Tags

Lie algebra, Sklyanin bracket, classical r-matrix, classical Yang-Baxter equation, Poisson bracket
-/

public section

open scoped TensorProduct

namespace LieAlgebra

open PaperLib.LieAlgebra

section CommutingWedgeCYBE

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- If `⁅u, v⁆ = 0`, the `(12, 13)` leg bracket of `u ⊗ₜ v - v ⊗ₜ u` with itself vanishes. -/
theorem cybeBracket1213_sub_rTensorSwap_of_commute {u v : L} (huv : ⁅u, v⁆ = 0) :
    cybeBracket1213 (u ⊗ₜ[R] v - rTensorSwap R L (u ⊗ₜ[R] v))
      (u ⊗ₜ[R] v - rTensorSwap R L (u ⊗ₜ[R] v)) = 0 := by
  have hvu : ⁅v, u⁆ = 0 := by rw [← lie_skew, huv, neg_zero]
  simp [rTensorSwap_tmul, map_sub, LinearMap.sub_apply, cybeBracket1213_tmul, huv, hvu]

/-- If `⁅u, v⁆ = 0`, the `(12, 23)` leg bracket of `u ⊗ₜ v - v ⊗ₜ u` with itself vanishes. -/
theorem cybeBracket1223_sub_rTensorSwap_of_commute {u v : L} (huv : ⁅u, v⁆ = 0) :
    cybeBracket1223 (u ⊗ₜ[R] v - rTensorSwap R L (u ⊗ₜ[R] v))
      (u ⊗ₜ[R] v - rTensorSwap R L (u ⊗ₜ[R] v)) = 0 := by
  have hvu : ⁅v, u⁆ = 0 := by rw [← lie_skew, huv, neg_zero]
  simp [rTensorSwap_tmul, map_sub, LinearMap.sub_apply, cybeBracket1223_tmul, huv, hvu]

/-- If `⁅u, v⁆ = 0`, the `(13, 23)` leg bracket of `u ⊗ₜ v - v ⊗ₜ u` with itself vanishes. -/
theorem cybeBracket1323_sub_rTensorSwap_of_commute {u v : L} (huv : ⁅u, v⁆ = 0) :
    cybeBracket1323 (u ⊗ₜ[R] v - rTensorSwap R L (u ⊗ₜ[R] v))
      (u ⊗ₜ[R] v - rTensorSwap R L (u ⊗ₜ[R] v)) = 0 := by
  have hvu : ⁅v, u⁆ = 0 := by rw [← lie_skew, huv, neg_zero]
  simp [rTensorSwap_tmul, map_sub, LinearMap.sub_apply, cybeBracket1323_tmul, huv, hvu]

/-- Any skew-symmetrized pure tensor `u ⊗ₜ v - v ⊗ₜ u` built from commuting elements `⁅u, v⁆ = 0`
satisfies the classical Yang–Baxter equation. -/
theorem satisfiesCYBE_sub_rTensorSwap_of_commute {u v : L} (huv : ⁅u, v⁆ = 0) :
    SatisfiesCYBE (u ⊗ₜ[R] v - rTensorSwap R L (u ⊗ₜ[R] v)) := by
  rw [satisfiesCYBE_iff, cybeTensor_def, cybeBracket1213_sub_rTensorSwap_of_commute huv,
    cybeBracket1223_sub_rTensorSwap_of_commute huv,
    cybeBracket1323_sub_rTensorSwap_of_commute huv, add_zero, add_zero]

end CommutingWedgeCYBE

section SklyaninCalculus

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [CommRing A] [Algebra R A]

private def mulDerivPair (D₁ D₂ : Derivation R A A) : A →ₗ[R] A →ₗ[R] A where
  toFun f := D₁ f • D₂.toLinearMap
  map_add' f₁ f₂ := by
    ext g
    simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, Derivation.coeFn_coe,
      smul_eq_mul, add_mul]
  map_smul' c f := by
    ext g
    simp only [RingHom.id_apply, LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul]
    rw [D₁.map_smul, smul_mul_assoc]

@[simp]
private lemma mulDerivPair_apply (D₁ D₂ : Derivation R A A) (f g : A) :
    mulDerivPair D₁ D₂ f g = D₁ f * D₂ g := rfl

private def mulDerivPairBilin (X : L →ₗ[R] Derivation R A A) :
    L →ₗ[R] L →ₗ[R] (A →ₗ[R] A →ₗ[R] A) where
  toFun u :=
    { toFun := fun v ↦ mulDerivPair (X u) (X v)
      map_add' := fun v₁ v₂ ↦ by
        ext f g; simp [mul_add]
      map_smul' := fun c v ↦ by
        ext f g; simp }
  map_add' u₁ u₂ := by
    ext v f g; simp [add_mul]
  map_smul' c u := by
    ext v f g; simp

/-- Contraction of a 2-tensor `r : L ⊗[R] L` with an `R`-linear family of derivations
`X : L →ₗ[R] Derivation R A A`, sending `u ⊗ₜ v` to `(f, g) ↦ X u f * X v g`. -/
def derivationTensorEval (X : L →ₗ[R] Derivation R A A) :
    (L ⊗[R] L) →ₗ[R] (A →ₗ[R] A →ₗ[R] A) :=
  TensorProduct.lift (mulDerivPairBilin X)

/-- Definitional unfolding of `LieAlgebra.derivationTensorEval` on pure tensors. -/
theorem derivationTensorEval_def (X : L →ₗ[R] Derivation R A A) (u v : L) (f g : A) :
    derivationTensorEval X (u ⊗ₜ[R] v) f g = X u f * X v g := by
  simp [derivationTensorEval, mulDerivPairBilin, mulDerivPair]

/-- Evaluation of `LieAlgebra.derivationTensorEval` on `u ⊗ₜ[R] v`. -/
@[simp, grind =]
theorem derivationTensorEval_tmul (X : L →ₗ[R] Derivation R A A) (u v : L) (f g : A) :
    derivationTensorEval X (u ⊗ₜ[R] v) f g = X u f * X v g :=
  derivationTensorEval_def X u v f g

/-- Swapping the tensor factors of `r` swaps the two function arguments of
`derivationTensorEval`. -/
theorem derivationTensorEval_rTensorSwap (X : L →ₗ[R] Derivation R A A) (r : L ⊗[R] L) (f g : A) :
    derivationTensorEval X (rTensorSwap R L r) f g = derivationTensorEval X r g f := by
  induction r using TensorProduct.inductionOn with
  | tmul u v => simp [rTensorSwap_tmul, mul_comm]
  | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]

/-- Right Leibniz rule for `derivationTensorEval X r` in its second function argument. -/
theorem derivationTensorEval_leibniz_right (X : L →ₗ[R] Derivation R A A) (r : L ⊗[R] L)
    (f g h : A) :
    derivationTensorEval X r f (g * h) =
      derivationTensorEval X r f g * h + g * derivationTensorEval X r f h := by
  induction r using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [derivationTensorEval_tmul, Derivation.leibniz, smul_eq_mul]
    ring
  | add r₁ r₂ hr₁ hr₂ =>
    simp only [map_add, LinearMap.add_apply, hr₁, hr₂]
    ring

private def mulDerivTripleBilin (X : L →ₗ[R] Derivation R A A) :
    L →ₗ[R] (L ⊗[R] L) →ₗ[R] (A →ₗ[R] A →ₗ[R] A →ₗ[R] A) where
  toFun u :=
    { toFun := fun s ↦
        { toFun := fun f ↦ X u f • derivationTensorEval X s
          map_add' := fun f₁ f₂ ↦ by
            ext g h
            simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, add_mul]
          map_smul' := fun c f ↦ by
            ext g h
            simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
            rw [(X u).map_smul, smul_mul_assoc] }
      map_add' := fun s₁ s₂ ↦ by
        ext f g h; simp
      map_smul' := fun c s ↦ by
        ext f g h; simp }
  map_add' u₁ u₂ := by
    ext s f g h; simp [add_mul]
  map_smul' c u := by
    ext s f g h; simp

/-- Contraction of a 3-tensor `w : L ⊗[R] (L ⊗[R] L)` with `X : L →ₗ[R] Derivation R A A`,
sending `u ⊗ₜ (v ⊗ₜ z)` to `(f, g, h) ↦ X u f * (X v g * X z h)`. -/
def derivationTensorEval3 (X : L →ₗ[R] Derivation R A A) :
    (L ⊗[R] (L ⊗[R] L)) →ₗ[R] (A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :=
  TensorProduct.lift (mulDerivTripleBilin X)

/-- Definitional unfolding of `LieAlgebra.derivationTensorEval3` on pure tensors. -/
theorem derivationTensorEval3_def (X : L →ₗ[R] Derivation R A A) (u v z : L) (f g h : A) :
    derivationTensorEval3 X (u ⊗ₜ[R] (v ⊗ₜ[R] z)) f g h = X u f * (X v g * X z h) := by
  simp [derivationTensorEval3, mulDerivTripleBilin]

/-- Evaluation of `LieAlgebra.derivationTensorEval3` on `u ⊗ₜ (v ⊗ₜ z)`. -/
@[simp, grind =]
theorem derivationTensorEval3_tmul (X : L →ₗ[R] Derivation R A A) (u v z : L) (f g h : A) :
    derivationTensorEval3 X (u ⊗ₜ[R] (v ⊗ₜ[R] z)) f g h = X u f * (X v g * X z h) :=
  derivationTensorEval3_def X u v z f g h

/-- The algebraic **Sklyanin bracket** `{f, g} = r^{αβ} (X_R α f * X_R β g - X_L α f * X_L β g)`
associated with two `R`-linear families of derivations `X_R, X_L : L →ₗ[R] Derivation R A A` and
a tensor `r : L ⊗[R] L`. -/
def sklyaninBracket (X_R X_L : L →ₗ[R] Derivation R A A) :
    (L ⊗[R] L) →ₗ[R] (A →ₗ[R] A →ₗ[R] A) :=
  derivationTensorEval X_R - derivationTensorEval X_L

/-- Definitional unfolding of `LieAlgebra.sklyaninBracket`. -/
theorem sklyaninBracket_def (X_R X_L : L →ₗ[R] Derivation R A A) (r : L ⊗[R] L) :
    sklyaninBracket X_R X_L r = derivationTensorEval X_R r - derivationTensorEval X_L r := by
  simp [sklyaninBracket]

/-- Pointwise evaluation of `LieAlgebra.sklyaninBracket`. -/
theorem sklyaninBracket_apply (X_R X_L : L →ₗ[R] Derivation R A A) (r : L ⊗[R] L) (f g : A) :
    sklyaninBracket X_R X_L r f g =
      derivationTensorEval X_R r f g - derivationTensorEval X_L r f g := by
  simp [sklyaninBracket]

/-- Evaluation of `LieAlgebra.sklyaninBracket` on a pure tensor `u ⊗ₜ[R] v`. -/
@[simp, grind =]
theorem sklyaninBracket_tmul (X_R X_L : L →ₗ[R] Derivation R A A) (u v : L) (f g : A) :
    sklyaninBracket X_R X_L (u ⊗ₜ[R] v) f g = X_R u f * X_R v g - X_L u f * X_L v g := by
  simp [sklyaninBracket_apply]

/-- Evaluation of `LieAlgebra.sklyaninBracket` on a skew-symmetrized pure tensor
`u ⊗ₜ v - v ⊗ₜ u`. -/
theorem sklyaninBracket_sub_rTensorSwap_tmul (X_R X_L : L →ₗ[R] Derivation R A A) (u v : L)
    (f g : A) :
    sklyaninBracket X_R X_L (u ⊗ₜ[R] v - rTensorSwap R L (u ⊗ₜ[R] v)) f g =
      (X_R u f * X_R v g - X_R v f * X_R u g) - (X_L u f * X_L v g - X_L v f * X_L u g) := by
  simp only [map_sub, LinearMap.sub_apply, rTensorSwap_tmul, sklyaninBracket_tmul]
  ring

/-- Right Leibniz rule for `sklyaninBracket X_R X_L r` in its second argument. -/
theorem sklyaninBracket_leibniz_right (X_R X_L : L →ₗ[R] Derivation R A A) (r : L ⊗[R] L)
    (f g h : A) :
    sklyaninBracket X_R X_L r f (g * h) =
      sklyaninBracket X_R X_L r f g * h + g * sklyaninBracket X_R X_L r f h := by
  simp only [sklyaninBracket_apply, derivationTensorEval_leibniz_right]
  ring

/-- Swapping `r` swaps the arguments of `sklyaninBracket`. -/
theorem sklyaninBracket_rTensorSwap (X_R X_L : L →ₗ[R] Derivation R A A) (r : L ⊗[R] L) (f g : A) :
    sklyaninBracket X_R X_L (rTensorSwap R L r) f g = sklyaninBracket X_R X_L r g f := by
  simp only [sklyaninBracket_apply, derivationTensorEval_rTensorSwap]

/-- Skew-symmetry `sklyaninBracket X_R X_L r f g = -sklyaninBracket X_R X_L r g f` for any
skew-symmetric `r`-matrix. -/
theorem IsSkewSymmRMatrix.sklyaninBracket_skew {r : L ⊗[R] L} (hr : IsSkewSymmRMatrix r)
    (X_R X_L : L →ₗ[R] Derivation R A A) (f g : A) :
    sklyaninBracket X_R X_L r f g = -sklyaninBracket X_R X_L r g f := by
  rw [← sklyaninBracket_rTensorSwap, isSkewSymmRMatrix_iff.mp hr, map_neg,
    LinearMap.neg_apply, LinearMap.neg_apply]

/-- Diagonal vanishing `sklyaninBracket X_R X_L r f f = 0` for `r = t - rTensorSwap R L t`. -/
theorem sklyaninBracket_sub_rTensorSwap_self (X_R X_L : L →ₗ[R] Derivation R A A) (t : L ⊗[R] L)
    (f : A) :
    sklyaninBracket X_R X_L (t - rTensorSwap R L t) f f = 0 := by
  rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sklyaninBracket_rTensorSwap, sub_self]

/-- Diagonal vanishing `sklyaninBracket X_R X_L r f f = 0` for any `IsSkewSymmRMatrix r` when
`2` is invertible in `R`. -/
theorem IsSkewSymmRMatrix.sklyaninBracket_self [Invertible (2 : R)] {r : L ⊗[R] L}
    (hr : IsSkewSymmRMatrix r) (X_R X_L : L →ₗ[R] Derivation R A A) (f : A) :
    sklyaninBracket X_R X_L r f f = 0 := by
  rcases (isSkewSymmRMatrix_iff_exists_sub_rTensorSwap r).mp hr with ⟨t, rfl⟩
  exact sklyaninBracket_sub_rTensorSwap_self X_R X_L t f

private lemma sub_rTensorSwap_add (x₁ x₂ : L ⊗[R] L) :
    (x₁ + x₂) - rTensorSwap R L (x₁ + x₂) =
      (x₁ - rTensorSwap R L x₁) + (x₂ - rTensorSwap R L x₂) := by
  rw [map_add, sub_add_sub_comm]

private lemma derivationTensorEval3_zero (X : L →ₗ[R] Derivation R A A) (f g h : A) :
    derivationTensorEval3 X 0 f g h = 0 := by
  rw [(derivationTensorEval3 X).map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply]

private lemma derivationTensorEval3_add (X : L →ₗ[R] Derivation R A A)
    (w₁ w₂ : L ⊗[R] (L ⊗[R] L)) (f g h : A) :
    derivationTensorEval3 X (w₁ + w₂) f g h =
      derivationTensorEval3 X w₁ f g h + derivationTensorEval3 X w₂ f g h := by
  rw [(derivationTensorEval3 X).map_add, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.add_apply]

private lemma derivationTensorEval3_sub (X : L →ₗ[R] Derivation R A A)
    (w₁ w₂ : L ⊗[R] (L ⊗[R] L)) (f g h : A) :
    derivationTensorEval3 X (w₁ - w₂) f g h =
      derivationTensorEval3 X w₁ f g h - derivationTensorEval3 X w₂ f g h := by
  rw [(derivationTensorEval3 X).map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.sub_apply]

private lemma derivationTensorEval3_neg_left (X : L →ₗ[R] Derivation R A A)
    (w : L ⊗[R] (L ⊗[R] L)) (f g h : A) :
    derivationTensorEval3 (-X) w f g h = -derivationTensorEval3 X w f g h := by
  induction w using TensorProduct.inductionOn with
  | tmul u s =>
    induction s using TensorProduct.inductionOn with
    | tmul v z => simp [derivationTensorEval3_tmul]
    | add s₁ s₂ hs₁ hs₂ =>
      simp only [TensorProduct.tmul_add, derivationTensorEval3_add, hs₁, hs₂, neg_add]
  | add w₁ w₂ hw₁ hw₂ =>
    simp only [derivationTensorEval3_add, hw₁, hw₂, neg_add]

private lemma jacobi_pair_hom (X : L →ₗ[R] Derivation R A A)
    (hX : ∀ u v : L, ∀ a : A, X u (X v a) - X v (X u a) = X ⁅u, v⁆ a)
    (t₁ t₂ : L ⊗[R] L) (f g h : A) :
    (let B₁ := derivationTensorEval X (t₁ - rTensorSwap R L t₁)
     let B₂ := derivationTensorEval X (t₂ - rTensorSwap R L t₂)
     B₁ f (B₂ g h) + B₂ f (B₁ g h) + B₁ g (B₂ h f) + B₂ g (B₁ h f) +
       B₁ h (B₂ f g) + B₂ h (B₁ f g)) =
      derivationTensorEval3 X
        (cybeBracket1213 (t₁ - rTensorSwap R L t₁) (t₂ - rTensorSwap R L t₂) +
          cybeBracket1213 (t₂ - rTensorSwap R L t₂) (t₁ - rTensorSwap R L t₁) +
          cybeBracket1223 (t₁ - rTensorSwap R L t₁) (t₂ - rTensorSwap R L t₂) +
          cybeBracket1223 (t₂ - rTensorSwap R L t₂) (t₁ - rTensorSwap R L t₁) +
          cybeBracket1323 (t₁ - rTensorSwap R L t₁) (t₂ - rTensorSwap R L t₂) +
          cybeBracket1323 (t₂ - rTensorSwap R L t₂) (t₁ - rTensorSwap R L t₁)) f g h := by
  induction t₁ using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
    rw [sub_rTensorSwap_add]
    simp only [map_add, LinearMap.add_apply] at hx₁ hx₂ ⊢
    linear_combination hx₁ + hx₂
  | tmul a b =>
    induction t₂ using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      rw [sub_rTensorSwap_add]
      simp only [map_add, LinearMap.add_apply] at hy₁ hy₂ ⊢
      linear_combination hy₁ + hy₂
    | tmul c d =>
      simp only [rTensorSwap_tmul, map_sub, LinearMap.sub_apply, derivationTensorEval_tmul,
        cybeBracket1213_tmul, cybeBracket1223_tmul, cybeBracket1323_tmul, Derivation.leibniz,
        smul_eq_mul]
      simp only [derivationTensorEval3_add, derivationTensorEval3_sub,
        derivationTensorEval3_tmul, ← hX]
      ring

/-- Cyclic Jacobiator identity for `derivationTensorEval X (t - rTensorSwap R L t)` when `X` is a
Lie algebra homomorphism into `Derivation R A A`: the cyclic Jacobiator equals
`derivationTensorEval3 X (cybeTensor (t - rTensorSwap R L t))`. -/
theorem jacobi_derivationTensorEval_sub_rTensorSwap_of_hom (X : L →ₗ[R] Derivation R A A)
    (hX : ∀ u v : L, ∀ a : A, X u (X v a) - X v (X u a) = X ⁅u, v⁆ a)
    (t : L ⊗[R] L) (f g h : A) :
    (let B := derivationTensorEval X (t - rTensorSwap R L t)
     B f (B g h) + B g (B h f) + B h (B f g)) =
      derivationTensorEval3 X (cybeTensor (t - rTensorSwap R L t)) f g h := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ ht₁ ht₂ =>
    have hpair := jacobi_pair_hom X hX t₁ t₂ f g h
    rw [sub_rTensorSwap_add, cybeTensor_add, derivationTensorEval3_add, derivationTensorEval3_add]
    simp only [map_add, LinearMap.add_apply] at ht₁ ht₂ hpair ⊢
    linear_combination ht₁ + ht₂ + hpair
  | tmul a b =>
    simp only [rTensorSwap_tmul, cybeTensor_def, map_sub, LinearMap.sub_apply,
      derivationTensorEval_tmul, cybeBracket1213_tmul, cybeBracket1223_tmul, cybeBracket1323_tmul,
      Derivation.leibniz, smul_eq_mul, lie_self, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    simp only [derivationTensorEval3_add, derivationTensorEval3_sub, derivationTensorEval3_tmul,
      derivationTensorEval3_zero, ← hX]
    ring

/-- Cyclic Jacobiator identity for `derivationTensorEval X (t - rTensorSwap R L t)` when `X` is a
Lie algebra anti-homomorphism into `Derivation R A A`: the cyclic Jacobiator equals
`-derivationTensorEval3 X (cybeTensor (t - rTensorSwap R L t))`. -/
theorem jacobi_derivationTensorEval_sub_rTensorSwap_of_antiHom (X : L →ₗ[R] Derivation R A A)
    (hX : ∀ u v : L, ∀ a : A, X u (X v a) - X v (X u a) = -(X ⁅u, v⁆ a))
    (t : L ⊗[R] L) (f g h : A) :
    (let B := derivationTensorEval X (t - rTensorSwap R L t)
     B f (B g h) + B g (B h f) + B h (B f g)) =
      -derivationTensorEval3 X (cybeTensor (t - rTensorSwap R L t)) f g h := by
  have hneg : ∀ u v : L, ∀ a : A, (-X) u ((-X) v a) - (-X) v ((-X) u a) = (-X) ⁅u, v⁆ a := by
    intro u v a
    simp only [LinearMap.neg_apply, neg_apply, map_neg, neg_neg]
    exact hX u v a
  have hB : derivationTensorEval (-X) = derivationTensorEval X := by
    ext u v x y
    simp
  simpa only [hB, derivationTensorEval3_neg_left] using
    jacobi_derivationTensorEval_sub_rTensorSwap_of_hom (-X) hneg t f g h

private lemma jacobi_cross_commuting (X_R X_L : L →ₗ[R] Derivation R A A)
    (hcomm : ∀ u v : L, ∀ a : A, X_R u (X_L v a) = X_L v (X_R u a))
    (t₁ t₂ : L ⊗[R] L) (f g h : A) :
    (let BR := derivationTensorEval X_R (t₁ - rTensorSwap R L t₁)
     let BL := derivationTensorEval X_L (t₂ - rTensorSwap R L t₂)
     BR f (BL g h) + BL f (BR g h) + BR g (BL h f) + BL g (BR h f) +
       BR h (BL f g) + BL h (BR f g)) = 0 := by
  induction t₁ using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
    rw [sub_rTensorSwap_add]
    simp only [map_add, LinearMap.add_apply] at hx₁ hx₂ ⊢
    linear_combination hx₁ + hx₂
  | tmul a b =>
    induction t₂ using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      rw [sub_rTensorSwap_add]
      simp only [map_add, LinearMap.add_apply] at hy₁ hy₂ ⊢
      linear_combination hy₁ + hy₂
    | tmul c d =>
      simp only [rTensorSwap_tmul, map_sub, LinearMap.sub_apply, derivationTensorEval_tmul,
        Derivation.leibniz, smul_eq_mul, hcomm]
      ring

/-- **Drinfeld–Sklyanin Schouten–Jacobiator theorem** for `r = t - rTensorSwap R L t`: when `X_R`
is a Lie anti-homomorphism, `X_L` is a Lie homomorphism, and `X_R`, `X_L` commute pointwise, the
cyclic Jacobiator of `sklyaninBracket X_R X_L r` equals
`derivationTensorEval3 X_L (cybeTensor r) - derivationTensorEval3 X_R (cybeTensor r)`. -/
theorem jacobi_sklyaninBracket_sub_rTensorSwap (X_R X_L : L →ₗ[R] Derivation R A A)
    (hR : ∀ u v : L, ∀ a : A, X_R u (X_R v a) - X_R v (X_R u a) = -(X_R ⁅u, v⁆ a))
    (hL : ∀ u v : L, ∀ a : A, X_L u (X_L v a) - X_L v (X_L u a) = X_L ⁅u, v⁆ a)
    (hcomm : ∀ u v : L, ∀ a : A, X_R u (X_L v a) = X_L v (X_R u a))
    (t : L ⊗[R] L) (f g h : A) :
    (let B := sklyaninBracket X_R X_L (t - rTensorSwap R L t)
     B f (B g h) + B g (B h f) + B h (B f g)) =
      derivationTensorEval3 X_L (cybeTensor (t - rTensorSwap R L t)) f g h -
        derivationTensorEval3 X_R (cybeTensor (t - rTensorSwap R L t)) f g h := by
  have jR := jacobi_derivationTensorEval_sub_rTensorSwap_of_antiHom X_R hR t f g h
  have jL := jacobi_derivationTensorEval_sub_rTensorSwap_of_hom X_L hL t f g h
  have jC := jacobi_cross_commuting X_R X_L hcomm t t f g h
  simp only [sklyaninBracket_apply, map_sub, LinearMap.sub_apply] at jR jL jC ⊢
  linear_combination jR + jL - jC

/-- Exact characterization of when `sklyaninBracket X_R X_L (t - rTensorSwap R L t)` is an
algebraic Poisson bracket: iff the left and right trilinear evaluations of `cybeTensor` agree. -/
theorem isPoissonBracket_sklyaninBracket_sub_rTensorSwap_iff (X_R X_L : L →ₗ[R] Derivation R A A)
    (hR : ∀ u v : L, ∀ a : A, X_R u (X_R v a) - X_R v (X_R u a) = -(X_R ⁅u, v⁆ a))
    (hL : ∀ u v : L, ∀ a : A, X_L u (X_L v a) - X_L v (X_L u a) = X_L ⁅u, v⁆ a)
    (hcomm : ∀ u v : L, ∀ a : A, X_R u (X_L v a) = X_L v (X_R u a))
    (t : L ⊗[R] L) :
    (sklyaninBracket X_R X_L (t - rTensorSwap R L t)).IsPoissonBracket ↔
      derivationTensorEval3 X_L (cybeTensor (t - rTensorSwap R L t)) =
        derivationTensorEval3 X_R (cybeTensor (t - rTensorSwap R L t)) := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun ⟨_, hjac, _⟩ ↦ ?_, fun heq ↦ ?_⟩
  · ext f g h
    have hj := jacobi_sklyaninBracket_sub_rTensorSwap X_R X_L hR hL hcomm t f g h
    rw [hjac f g h] at hj
    exact sub_eq_zero.mp hj.symm
  · refine ⟨sklyaninBracket_sub_rTensorSwap_self X_R X_L t, fun f g h ↦ ?_,
      sklyaninBracket_leibniz_right X_R X_L (t - rTensorSwap R L t)⟩
    rw [jacobi_sklyaninBracket_sub_rTensorSwap X_R X_L hR hL hcomm t f g h, heq, sub_self]

/-- Any solution `r = t - rTensorSwap R L t` of the classical Yang–Baxter equation (`SatisfiesCYBE`)
induces an algebraic Poisson bracket via `sklyaninBracket X_R X_L r`. -/
theorem isPoissonBracket_sklyaninBracket_sub_rTensorSwap_of_satisfiesCYBE
    (X_R X_L : L →ₗ[R] Derivation R A A)
    (hR : ∀ u v : L, ∀ a : A, X_R u (X_R v a) - X_R v (X_R u a) = -(X_R ⁅u, v⁆ a))
    (hL : ∀ u v : L, ∀ a : A, X_L u (X_L v a) - X_L v (X_L u a) = X_L ⁅u, v⁆ a)
    (hcomm : ∀ u v : L, ∀ a : A, X_R u (X_L v a) = X_L v (X_R u a))
    {t : L ⊗[R] L} (hcybe : SatisfiesCYBE (t - rTensorSwap R L t)) :
    (sklyaninBracket X_R X_L (t - rTensorSwap R L t)).IsPoissonBracket := by
  rw [isPoissonBracket_sklyaninBracket_sub_rTensorSwap_iff X_R X_L hR hL hcomm]
  rw [satisfiesCYBE_iff.mp hcybe, map_zero, map_zero]

/-- Over a ring where `2` is invertible, any `IsSkewSymmRMatrix r` gives a Poisson Sklyanin bracket
iff the left and right trilinear evaluations of `cybeTensor r` coincide. -/
theorem IsSkewSymmRMatrix.isPoissonBracket_sklyaninBracket_iff [Invertible (2 : R)]
    {r : L ⊗[R] L} (hr : IsSkewSymmRMatrix r) (X_R X_L : L →ₗ[R] Derivation R A A)
    (hR : ∀ u v : L, ∀ a : A, X_R u (X_R v a) - X_R v (X_R u a) = -(X_R ⁅u, v⁆ a))
    (hL : ∀ u v : L, ∀ a : A, X_L u (X_L v a) - X_L v (X_L u a) = X_L ⁅u, v⁆ a)
    (hcomm : ∀ u v : L, ∀ a : A, X_R u (X_L v a) = X_L v (X_R u a)) :
    (sklyaninBracket X_R X_L r).IsPoissonBracket ↔
      derivationTensorEval3 X_L (cybeTensor r) = derivationTensorEval3 X_R (cybeTensor r) := by
  rcases (isSkewSymmRMatrix_iff_exists_sub_rTensorSwap r).mp hr with ⟨t, rfl⟩
  exact isPoissonBracket_sklyaninBracket_sub_rTensorSwap_iff X_R X_L hR hL hcomm t

/-- Over a ring where `2` is invertible, any skew-symmetric classical `r`-matrix satisfying
`SatisfiesCYBE` induces an algebraic Poisson bracket via `sklyaninBracket`. -/
theorem IsSkewSymmRMatrix.isPoissonBracket_sklyaninBracket_of_satisfiesCYBE [Invertible (2 : R)]
    {r : L ⊗[R] L} (hr : IsSkewSymmRMatrix r) (hcybe : SatisfiesCYBE r)
    (X_R X_L : L →ₗ[R] Derivation R A A)
    (hR : ∀ u v : L, ∀ a : A, X_R u (X_R v a) - X_R v (X_R u a) = -(X_R ⁅u, v⁆ a))
    (hL : ∀ u v : L, ∀ a : A, X_L u (X_L v a) - X_L v (X_L u a) = X_L ⁅u, v⁆ a)
    (hcomm : ∀ u v : L, ∀ a : A, X_R u (X_L v a) = X_L v (X_R u a)) :
    (sklyaninBracket X_R X_L r).IsPoissonBracket := by
  rcases (isSkewSymmRMatrix_iff_exists_sub_rTensorSwap r).mp hr with ⟨t, rfl⟩
  exact isPoissonBracket_sklyaninBracket_sub_rTensorSwap_of_satisfiesCYBE X_R X_L hR hL hcomm hcybe

end SklyaninCalculus

section Witness

/-- Concrete non-vacuity and separation witness: over any nontrivial commutative ring `R`, the
abelian Lie algebra `AbelianLie (Fin 2 → R)` acting on `MvPolynomial (Fin 2) R` via coordinate
partial derivations `X_R` (with `X_L = 0`) produces a non-zero Poisson Sklyanin bracket for the
skew tensor `e₀ ⊗ₜ e₁ - e₁ ⊗ₜ e₀`, whereas the non-skew pure tensor `e₀ ⊗ₜ e₀` does not produce
a Poisson bracket. -/
theorem exists_nontrivial_sklyanin_poissonBracket_polynomial (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ (X_R X_L : AbelianLie (Fin 2 → R) →ₗ[R]
        Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R))
      (rPos rNeg : AbelianLie (Fin 2 → R) ⊗[R] AbelianLie (Fin 2 → R)),
      IsSkewSymmRMatrix rPos ∧ SatisfiesCYBE rPos ∧
      (sklyaninBracket X_R X_L rPos).IsPoissonBracket ∧
      sklyaninBracket X_R X_L rPos ≠ 0 ∧
      ¬ (sklyaninBracket X_R X_L rNeg).IsPoissonBracket := by
  let X_R : AbelianLie (Fin 2 → R) →ₗ[R]
      Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) :=
    { toFun := fun u ↦ u.val 0 • MvPolynomial.pderiv 0 + u.val 1 • MvPolynomial.pderiv 1
      map_add' := fun u v ↦ by
        ext p
        simp only [AbelianLie.val_add, Pi.add_apply, add_smul, add_apply, smul_apply]
        ring_nf
      map_smul' := fun c u ↦ by
        ext p
        simp only [AbelianLie.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, add_apply,
          smul_apply]
        rw [smul_add, mul_smul, mul_smul] }
  let X_L : AbelianLie (Fin 2 → R) →ₗ[R]
      Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) := 0
  let e₀ : AbelianLie (Fin 2 → R) := ⟨Pi.single 0 1⟩
  let e₁ : AbelianLie (Fin 2 → R) := ⟨Pi.single 1 1⟩
  let rPos : AbelianLie (Fin 2 → R) ⊗[R] AbelianLie (Fin 2 → R) :=
    e₀ ⊗ₜ[R] e₁ - rTensorSwap R (AbelianLie (Fin 2 → R)) (e₀ ⊗ₜ[R] e₁)
  let rNeg : AbelianLie (Fin 2 → R) ⊗[R] AbelianLie (Fin 2 → R) := e₀ ⊗ₜ[R] e₀
  have hcybe : SatisfiesCYBE rPos := satisfiesCYBE_of_isLieAbelian rPos
  have hskew : IsSkewSymmRMatrix rPos := isSkewSymmRMatrix_sub_rTensorSwap (e₀ ⊗ₜ[R] e₁)
  have hR : ∀ u v : AbelianLie (Fin 2 → R), ∀ a : MvPolynomial (Fin 2) R,
      X_R u (X_R v a) - X_R v (X_R u a) = -(X_R ⁅u, v⁆ a) := by
    intro u v a
    rw [AbelianLie.lie_eq_zero, map_zero, zero_apply, neg_zero, sub_eq_zero]
    simp only [X_R, LinearMap.coe_mk, AddHom.coe_mk, add_apply, smul_apply,
      map_add, Derivation.map_smul, MvPolynomial.pderiv_comm (R := R) (0 : Fin 2) 1 a]
    simp only [smul_smul, mul_comm (v.val _)]
    module
  have hL : ∀ u v : AbelianLie (Fin 2 → R), ∀ a : MvPolynomial (Fin 2) R,
      X_L u (X_L v a) - X_L v (X_L u a) = X_L ⁅u, v⁆ a := by
    intro u v a; simp [X_L]
  have hcomm : ∀ u v : AbelianLie (Fin 2 → R), ∀ a : MvPolynomial (Fin 2) R,
      X_R u (X_L v a) = X_L v (X_R u a) := by
    intro u v a; simp [X_L]
  have hPois : (sklyaninBracket X_R X_L rPos).IsPoissonBracket :=
    isPoissonBracket_sklyaninBracket_sub_rTensorSwap_of_satisfiesCYBE X_R X_L hR hL hcomm hcybe
  have hX0 : X_R e₀ = MvPolynomial.pderiv 0 := by
    ext p; simp [X_R, e₀]
  have hX1 : X_R e₁ = MvPolynomial.pderiv 1 := by
    ext p; simp [X_R, e₁]
  have hne : sklyaninBracket X_R X_L rPos ≠ 0 := by
    intro h0
    have hval := LinearMap.congr_fun
      (LinearMap.congr_fun h0 (MvPolynomial.X 0)) (MvPolynomial.X 1)
    simp only [rPos, sklyaninBracket_sub_rTensorSwap_tmul, hX0, hX1, X_L, LinearMap.zero_apply,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      zero_apply] at hval
    norm_num at hval
  have hnot : ¬ (sklyaninBracket X_R X_L rNeg).IsPoissonBracket := by
    intro hP
    have hval := hP.apply_self (MvPolynomial.X 0)
    simp only [rNeg, sklyaninBracket_tmul, hX0, X_L, MvPolynomial.pderiv_X_self,
      LinearMap.zero_apply, zero_apply] at hval
    norm_num at hval
  exact ⟨X_R, X_L, rPos, rNeg, hskew, hcybe, hPois, hne, hnot⟩

end Witness

end LieAlgebra
