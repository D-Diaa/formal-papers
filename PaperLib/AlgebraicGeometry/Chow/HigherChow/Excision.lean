module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.Localization
public import PaperLib.AlgebraicGeometry.Chow.HigherChow.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic

/-!
# Higher Chow Localization Sequences, Connecting Homomorphisms, and Scheme Excision

This module develops exactness, tensor product compatibility, base-action vanishing, restriction
naturality, and the rationalized scheme-level Chow localization sequence:

1. **Exact localization predicate (`IsExactLocalization`)**: bundles `Function.Surjective j^*`,
   `Function.Exact i_* j^*`, and `Function.Exact ∂ i_*` for a localization sequence
   $C_{U,1} \xrightarrow{\partial} C_{Z,0} \xrightarrow{i_*} C_{X,0} \xrightarrow{j^*}
   C_{U,0} \to 0$, together with preservation under tensoring (`rTensor`, `lTensor`).
2. **Connecting homomorphism tensor and product compatibility**:
   - `connectingHom_tensor_wellDefined`: well-definedness of $z_1 \otimes \beta \mapsto
     i_{12,*}(\partial_1 \alpha \otimes \beta)$ on `C0_U2` when $i_{1,*}(\partial_1 \alpha) = 0$.
   - `connectingHom_product_compat`: compatibility of the product connecting homomorphism with
     $(\partial_1 \otimes \mathrm{id}) \oplus (\mathrm{id} \otimes \partial_2)$.
3. **Base-action vanishing & indecomposable descent**:
   - `connectingHom_eq_zero_of_subsingleton`, `connectingHom_baseAction_eq_zero`,
     `connectingHomLiftIndecomposable`: $\partial$ vanishes on base scalar products and factors
     through `IndecomposableHigherChow`.
4. **Restriction naturality**:
   - `connectingHom_restriction_comm`: kernel and image consequences of
     $\partial \circ i^* = j'_* \circ \partial'$.
5. **Rationalized scheme-level Chow localization**:
   - `rationalChowGroup`, `rationalPushforward`, `rationalOpenPullback`,
     `rationalOpenPullback_surjective`, `exact_rationalPushforward_rationalOpenPullback`
     lifted directly from `TauCeti.AlgebraicGeometry.Chow.ChowGroup`.

## Main definitions

- `PaperLib.AlgebraicGeometry.HigherChow.IsExactLocalization`: exactness predicate for a
  four-term rational Chow localization sequence.
- `PaperLib.AlgebraicGeometry.HigherChow.connectingHomLiftIndecomposable`: induced connecting
  homomorphism out of the indecomposable quotient.
- `PaperLib.AlgebraicGeometry.HigherChow.rationalChowGroup`,
  `PaperLib.AlgebraicGeometry.HigherChow.rationalPushforward`,
  `PaperLib.AlgebraicGeometry.HigherChow.rationalOpenPullback`: rationalized scheme-level Chow
  groups and localization maps.

## Main results

- `PaperLib.AlgebraicGeometry.HigherChow.IsExactLocalization.rTensor`,
  `PaperLib.AlgebraicGeometry.HigherChow.IsExactLocalization.lTensor`: flatness preservation of
  exact localization sequences under tensoring over $\mathbb{Q}$.
- `PaperLib.AlgebraicGeometry.HigherChow.connectingHom_tensor_wellDefined`,
  `PaperLib.AlgebraicGeometry.HigherChow.connectingHom_product_compat`,
  `PaperLib.AlgebraicGeometry.HigherChow.connectingHom_product_compat_lhs`: tensor and product
  compatibility of connecting homomorphisms.
- `PaperLib.AlgebraicGeometry.HigherChow.connectingHom_eq_zero_of_subsingleton`,
  `PaperLib.AlgebraicGeometry.HigherChow.connectingHom_baseAction_eq_zero`,
  `PaperLib.AlgebraicGeometry.HigherChow.connectingHom_restriction_comm`: base-action vanishing
  and restriction naturality.
- `PaperLib.AlgebraicGeometry.HigherChow.rationalOpenPullback_surjective`,
  `PaperLib.AlgebraicGeometry.HigherChow.exact_rationalPushforward_rationalOpenPullback`:
  surjectivity and exactness of the rationalized scheme-level Chow localization sequence.

## References

- S. Bloch, "Algebraic cycles and higher K-theory", *Adv. Math.* 61 (1986), 267–304,
  `doi:10.1016/0001-8708(86)90081-2`.
- W. Fulton, *Intersection Theory*, 2nd ed., Springer, New York, 1998,
  `doi:10.1007/978-1-4612-1700-8`.
- C. Voisin, *Hodge Theory and Complex Algebraic Geometry II*, Cambridge University Press, 2003,
  `doi:10.1017/cbo9780511615177`.
- C. Vial, "Chow–Künneth decomposition for 3- and 4-folds fibred by varieties with trivial Chow
  group of zero-cycles", *J. Algebraic Geom.* 24 (2014), 51–80,
  `doi:10.1090/s1056-3911-2014-00616-0`.
-/

public section

namespace PaperLib.AlgebraicGeometry.HigherChow

open scoped TensorProduct Polynomial

/-! ### 1. Exact localization predicate and tensor preservation -/

section ExactLocalization

variable {C1_U C0_Z C0_X C0_U : Type*}
  [AddCommGroup C1_U] [Module ℚ C1_U] [AddCommGroup C0_Z] [Module ℚ C0_Z]
  [AddCommGroup C0_X] [Module ℚ C0_X] [AddCommGroup C0_U] [Module ℚ C0_U]

/-- Exactness predicate for a Chow localization sequence
$C_{U,1} \xrightarrow{\partial} C_{Z,0} \xrightarrow{i_*} C_{X,0} \xrightarrow{j^*}
C_{U,0} \to 0$. -/
@[expose] def IsExactLocalization (bdry : C1_U →ₗ[ℚ] C0_Z) (iPush : C0_Z →ₗ[ℚ] C0_X)
    (jStar : C0_X →ₗ[ℚ] C0_U) : Prop :=
  Function.Surjective jStar ∧ Function.Exact iPush jStar ∧ Function.Exact bdry iPush

/-- Unfolding lemma for `IsExactLocalization`. -/
lemma isExactLocalization_def (bdry : C1_U →ₗ[ℚ] C0_Z) (iPush : C0_Z →ₗ[ℚ] C0_X)
    (jStar : C0_X →ₗ[ℚ] C0_U) :
    IsExactLocalization bdry iPush jStar =
      (Function.Surjective jStar ∧ Function.Exact iPush jStar ∧ Function.Exact bdry iPush) := by
  rfl

/-- Characterization of `IsExactLocalization`. -/
@[grind =]
theorem isExactLocalization_iff {bdry : C1_U →ₗ[ℚ] C0_Z} {iPush : C0_Z →ₗ[ℚ] C0_X}
    {jStar : C0_X →ₗ[ℚ] C0_U} :
    IsExactLocalization bdry iPush jStar ↔
      Function.Surjective jStar ∧ Function.Exact iPush jStar ∧
        Function.Exact bdry iPush := Iff.rfl

/-- Surjectivity of $j^*$ extracted from `IsExactLocalization`. -/
theorem IsExactLocalization.surjective {bdry : C1_U →ₗ[ℚ] C0_Z}
    {iPush : C0_Z →ₗ[ℚ] C0_X} {jStar : C0_X →ₗ[ℚ] C0_U}
    (h : IsExactLocalization bdry iPush jStar) : Function.Surjective jStar := h.1

/-- Exactness at $C_{X,0}$ extracted from `IsExactLocalization`. -/
theorem IsExactLocalization.exact_push_pull {bdry : C1_U →ₗ[ℚ] C0_Z}
    {iPush : C0_Z →ₗ[ℚ] C0_X} {jStar : C0_X →ₗ[ℚ] C0_U}
    (h : IsExactLocalization bdry iPush jStar) : Function.Exact iPush jStar := h.2.1

/-- Exactness at $C_{Z,0}$ extracted from `IsExactLocalization`. -/
theorem IsExactLocalization.exact_bdry_push {bdry : C1_U →ₗ[ℚ] C0_Z}
    {iPush : C0_Z →ₗ[ℚ] C0_X} {jStar : C0_X →ₗ[ℚ] C0_U}
    (h : IsExactLocalization bdry iPush jStar) : Function.Exact bdry iPush := h.2.2

/-- Right-tensoring an exact localization sequence with any $\mathbb{Q}$-module $N$ preserves
exactness (`IsExactLocalization`). -/
theorem IsExactLocalization.rTensor {bdry : C1_U →ₗ[ℚ] C0_Z} {iPush : C0_Z →ₗ[ℚ] C0_X}
    {jStar : C0_X →ₗ[ℚ] C0_U} (h : IsExactLocalization bdry iPush jStar)
    (N : Type*) [AddCommGroup N] [Module ℚ N] :
    IsExactLocalization (bdry.rTensor N) (iPush.rTensor N) (jStar.rTensor N) :=
  ⟨LinearMap.rTensor_surjective N h.surjective,
    Module.Flat.rTensor_exact N h.exact_push_pull,
    Module.Flat.rTensor_exact N h.exact_bdry_push⟩

/-- Left-tensoring an exact localization sequence with any $\mathbb{Q}$-module $N$ preserves
exactness (`IsExactLocalization`). -/
theorem IsExactLocalization.lTensor {bdry : C1_U →ₗ[ℚ] C0_Z} {iPush : C0_Z →ₗ[ℚ] C0_X}
    {jStar : C0_X →ₗ[ℚ] C0_U} (h : IsExactLocalization bdry iPush jStar)
    (N : Type*) [AddCommGroup N] [Module ℚ N] :
    IsExactLocalization (bdry.lTensor N) (iPush.lTensor N) (jStar.lTensor N) :=
  ⟨LinearMap.lTensor_surjective N h.surjective,
    Module.Flat.lTensor_exact N h.exact_push_pull,
    Module.Flat.lTensor_exact N h.exact_bdry_push⟩

end ExactLocalization

/-! ### 2. Connecting homomorphism tensor well-definedness and product compatibility -/

section ProductConnectingHom

variable {C1_U1 C0_Z1 C0_X1 C0_U1 C1_U2 C0_Z2 C0_X2 C0_U2 C0_Z12 : Type*}
  [AddCommGroup C1_U1] [Module ℚ C1_U1] [AddCommGroup C0_Z1] [Module ℚ C0_Z1]
  [AddCommGroup C0_X1] [Module ℚ C0_X1] [AddCommGroup C0_U1] [Module ℚ C0_U1]
  [AddCommGroup C1_U2] [Module ℚ C1_U2] [AddCommGroup C0_Z2] [Module ℚ C0_Z2]
  [AddCommGroup C0_X2] [Module ℚ C0_X2] [AddCommGroup C0_U2] [Module ℚ C0_U2]
  [AddCommGroup C0_Z12] [Module ℚ C0_Z12]

/-- **Well-definedness of tensor boundary pairings**: if $\beta_1, \beta_2 \in C_{X_2,0}$ have
the same open restriction $j_2^* \beta_1 = j_2^* \beta_2$ and $i_{1,*}(\partial_1 \alpha) = 0$,
then pushing $\partial_1 \alpha \otimes \beta_1$ and $\partial_1 \alpha \otimes \beta_2$ into
$C_{Z_{12},0}$ agrees along the square $Z_1 \times Z_2 \to X_1 \times Z_2 \to Z_{12}$. -/
theorem connectingHom_tensor_wellDefined
    (bdry1 : C1_U1 →ₗ[ℚ] C0_Z1) (i1 : C0_Z1 →ₗ[ℚ] C0_X1)
    (i2 : C0_Z2 →ₗ[ℚ] C0_X2) (j2 : C0_X2 →ₗ[ℚ] C0_U2)
    (pushZ12 : (C0_Z1 ⊗[ℚ] C0_X2) →ₗ[ℚ] C0_Z12)
    (pushX1Z2 : (C0_X1 ⊗[ℚ] C0_Z2) →ₗ[ℚ] C0_Z12)
    (hex2 : Function.Exact i2 j2)
    (hcompat : ∀ (z₁ : C0_Z1) (z₂ : C0_Z2),
      pushZ12 (z₁ ⊗ₜ[ℚ] (i2 z₂)) = pushX1Z2 ((i1 z₁) ⊗ₜ[ℚ] z₂))
    {α : C1_U1} (hi1 : i1 (bdry1 α) = 0) {β₁ β₂ : C0_X2} (hβ : j2 β₁ = j2 β₂) :
    pushZ12 ((bdry1 α) ⊗ₜ[ℚ] β₁) = pushZ12 ((bdry1 α) ⊗ₜ[ℚ] β₂) := by
  have hker : j2 (β₁ - β₂) = 0 := by rw [map_sub, hβ, sub_self]
  obtain ⟨z₂, hz₂⟩ := (hex2 (β₁ - β₂)).mp hker
  rw [← sub_eq_zero, ← map_sub, ← TensorProduct.tmul_sub, ← hz₂, hcompat (bdry1 α) z₂,
    hi1, TensorProduct.zero_tmul, map_zero]

/-- **Product compatibility of the connecting homomorphism**: when the product boundary map
$\partial_{12} : C_{U_1 \times U_2, 1} \to C_{Z_{12}, 0}$ restricts on the two exterior-product
summands to $(i_{Z_1 X_2, *} \circ (\partial_1 \otimes \mathrm{id}))$ and
$(i_{X_1 Z_2, *} \circ (\mathrm{id} \otimes \partial_2))$, the composite
$\partial_{12} \circ \kappa_U \circ \mathrm{mk} \circ ((\mathrm{id} \otimes j_2^*) \times
(j_1^* \otimes \mathrm{id}))$ equals the copairing of the two boundary pushforwards. -/
theorem connectingHom_product_compat
    {K1 C1_U1U2 : Type*} [AddCommGroup K1] [Module ℚ K1]
    [AddCommGroup C1_U1U2] [Module ℚ C1_U1U2]
    {actU1 : K1 →ₗ[ℚ] C0_U1 →ₗ[ℚ] C1_U1}
    {actU2 : K1 →ₗ[ℚ] C0_U2 →ₗ[ℚ] C1_U2}
    (bdry1 : C1_U1 →ₗ[ℚ] C0_Z1) (bdry2 : C1_U2 →ₗ[ℚ] C0_Z2)
    (j1 : C0_X1 →ₗ[ℚ] C0_U1) (j2 : C0_X2 →ₗ[ℚ] C0_U2)
    (pushZ1X2 : (C0_Z1 ⊗[ℚ] C0_X2) →ₗ[ℚ] C0_Z12)
    (pushX1Z2 : (C0_X1 ⊗[ℚ] C0_Z2) →ₗ[ℚ] C0_Z12)
    (κU : higherKunnethLHS actU1 actU2 →ₗ[ℚ] C1_U1U2)
    (bdry12 : C1_U1U2 →ₗ[ℚ] C0_Z12)
    (h1 : ∀ (α₁ : C1_U1) (β₂ : C0_X2),
      bdry12 (κU (higherKunnethLHS.inl actU1 actU2 (α₁ ⊗ₜ[ℚ] j2 β₂))) =
        pushZ1X2 ((bdry1 α₁) ⊗ₜ[ℚ] β₂))
    (h2 : ∀ (β₁ : C0_X1) (α₂ : C1_U2),
      bdry12 (κU (higherKunnethLHS.inr actU1 actU2 (j1 β₁ ⊗ₜ[ℚ] α₂))) =
        pushX1Z2 (β₁ ⊗ₜ[ℚ] (bdry2 α₂))) :
    (bdry12.comp (κU.comp (higherKunnethLHS.mk actU1 actU2))).comp
      ((j2.lTensor C1_U1).prodMap (j1.rTensor C1_U2)) =
        (pushZ1X2.comp (bdry1.rTensor C0_X2)).coprod
          (pushX1Z2.comp (bdry2.lTensor C0_X1)) := by
  let lhs := (bdry12.comp (κU.comp (higherKunnethLHS.mk actU1 actU2))).comp
    ((j2.lTensor C1_U1).prodMap (j1.rTensor C1_U2))
  let rhs := (pushZ1X2.comp (bdry1.rTensor C0_X2)).coprod
    (pushX1Z2.comp (bdry2.lTensor C0_X1))
  have hl : ∀ x : C1_U1 ⊗[ℚ] C0_X2, lhs (x, 0) = rhs (x, 0) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul α₁ β₂ =>
      simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.prodMap_apply,
        LinearMap.lTensor_tmul, map_zero, higherKunnethLHS.mk_eq_inl_add_inr,
        higherKunnethLHS.inr_def, LinearMap.coprod_apply, LinearMap.rTensor_tmul]
      simpa only [higherKunnethLHS.inl_def, LinearMap.comp_apply, LinearMap.inl_apply,
        add_zero] using h1 α₁ β₂
    | add x₁ x₂ hx₁ hx₂ =>
      have hsum : (x₁ + x₂, (0 : C0_X1 ⊗[ℚ] C1_U2)) = (x₁, 0) + (x₂, 0) :=
        Prod.ext rfl (add_zero 0).symm
      rw [hsum, map_add, map_add, hx₁, hx₂]
  have hr : ∀ y : C0_X1 ⊗[ℚ] C1_U2, lhs (0, y) = rhs (0, y) := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul β₁ α₂ =>
      simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.prodMap_apply, map_zero,
        LinearMap.rTensor_tmul, higherKunnethLHS.mk_eq_inl_add_inr, LinearMap.coprod_apply,
        LinearMap.lTensor_tmul, zero_add]
      simpa only [higherKunnethLHS.inr_def, LinearMap.comp_apply, LinearMap.inr_apply]
        using h2 β₁ α₂
    | add y₁ y₂ hy₁ hy₂ =>
      have hsum : ((0 : C1_U1 ⊗[ℚ] C0_X2), y₁ + y₂) = (0, y₁) + (0, y₂) :=
        Prod.ext (add_zero 0).symm rfl
      rw [hsum, map_add, map_add, hy₁, hy₂]
  apply LinearMap.ext
  rintro ⟨x, y⟩
  have hxy : (x, y) = (x, (0 : C0_X1 ⊗[ℚ] C1_U2)) + ((0 : C1_U1 ⊗[ℚ] C0_X2), y) :=
    Prod.ext (add_zero x).symm (zero_add y).symm
  change lhs (x, y) = rhs (x, y)
  rw [hxy, map_add, map_add, hl x, hr y]

/-- Factoring the product boundary map through `higherKunnethLHS` when the base actions
intertwine with the connecting homomorphisms. -/
theorem connectingHom_product_compat_lhs
    {K1 C1_U1U2 : Type*} [AddCommGroup K1] [Module ℚ K1]
    [AddCommGroup C1_U1U2] [Module ℚ C1_U1U2]
    {actU1 : K1 →ₗ[ℚ] C0_U1 →ₗ[ℚ] C1_U1}
    {actU2 : K1 →ₗ[ℚ] C0_U2 →ₗ[ℚ] C1_U2}
    {actX1 : K1 →ₗ[ℚ] C0_X1 →ₗ[ℚ] C1_U1}
    {actX2 : K1 →ₗ[ℚ] C0_X2 →ₗ[ℚ] C1_U2}
    (bdry1 : C1_U1 →ₗ[ℚ] C0_Z1) (bdry2 : C1_U2 →ₗ[ℚ] C0_Z2)
    (j1 : C0_X1 →ₗ[ℚ] C0_U1) (j2 : C0_X2 →ₗ[ℚ] C0_U2)
    (pushZ1X2 : (C0_Z1 ⊗[ℚ] C0_X2) →ₗ[ℚ] C0_Z12)
    (pushX1Z2 : (C0_X1 ⊗[ℚ] C0_Z2) →ₗ[ℚ] C0_Z12)
    (κU : higherKunnethLHS actU1 actU2 →ₗ[ℚ] C1_U1U2)
    (bdry12 : C1_U1U2 →ₗ[ℚ] C0_Z12)
    (hact1 : ∀ (α : K1) (β₁ : C0_X1), actU1 α (j1 β₁) = actX1 α β₁)
    (hact2 : ∀ (α : K1) (β₂ : C0_X2), actU2 α (j2 β₂) = actX2 α β₂)
    (hcompat : ∀ (α : K1) (β₁ : C0_X1) (β₂ : C0_X2),
      pushZ1X2 ((bdry1 (actX1 α β₁)) ⊗ₜ[ℚ] β₂) =
        pushX1Z2 (β₁ ⊗ₜ[ℚ] (bdry2 (actX2 α β₂))))
    (h1 : ∀ (α₁ : C1_U1) (β₂ : C0_X2),
      bdry12 (κU (higherKunnethLHS.inl actU1 actU2 (α₁ ⊗ₜ[ℚ] j2 β₂))) =
        pushZ1X2 ((bdry1 α₁) ⊗ₜ[ℚ] β₂))
    (h2 : ∀ (β₁ : C0_X1) (α₂ : C1_U2),
      bdry12 (κU (higherKunnethLHS.inr actU1 actU2 (j1 β₁ ⊗ₜ[ℚ] α₂))) =
        pushX1Z2 (β₁ ⊗ₜ[ℚ] (bdry2 α₂))) :
    (bdry12.comp κU).comp
      (higherKunnethLHS.map j1 LinearMap.id j2 LinearMap.id
        (fun α β₁ ↦ (hact1 α β₁).symm) (fun α β₂ ↦ (hact2 α β₂).symm)) =
      higherKunnethLHS.lift (pushZ1X2.comp (bdry1.rTensor C0_X2))
        (pushX1Z2.comp (bdry2.lTensor C0_X1))
        (fun α β₁ β₂ ↦ by simpa [LinearMap.comp_apply] using hcompat α β₁ β₂) := by
  apply higherKunnethLHS.hom_ext
  · apply TensorProduct.ext'
    intro α₁ β₂
    simp only [LinearMap.comp_apply, higherKunnethLHS.map_inl, TensorProduct.map_tmul,
      LinearMap.id_apply, higherKunnethLHS.lift_inl, LinearMap.rTensor_tmul]
    exact h1 α₁ β₂
  · apply TensorProduct.ext'
    intro β₁ α₂
    simp only [LinearMap.comp_apply, higherKunnethLHS.map_inr, TensorProduct.map_tmul,
      LinearMap.id_apply, higherKunnethLHS.lift_inr, LinearMap.lTensor_tmul]
    exact h2 β₁ α₂

end ProductConnectingHom

/-! ### 3. Base-action vanishing and descent to indecomposable higher Chow groups -/

section IndecomposableDescent

variable {K1 C0_X C1_X C0_U C1_U C0_Z : Type*}
  [AddCommGroup K1] [Module ℚ K1]
  [AddCommGroup C0_X] [Module ℚ C0_X] [AddCommGroup C1_X] [Module ℚ C1_X]
  [AddCommGroup C0_U] [Module ℚ C0_U] [AddCommGroup C1_U] [Module ℚ C1_U]
  [AddCommGroup C0_Z] [Module ℚ C0_Z]

/-- If the target Chow group $C_{Z,0}$ is trivial (`Subsingleton`), then the connecting
homomorphism $\partial : C_{U,1} \to C_{Z,0}$ vanishes identically. -/
theorem connectingHom_eq_zero_of_subsingleton [Subsingleton C0_Z]
    (bdry : C1_U →ₗ[ℚ] C0_Z) : bdry = 0 :=
  LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- **Base-action vanishing of the connecting homomorphism**: if $j_0^* : C_{X,0} \to C_{U,0}$
is surjective, the base action commutes with restriction ($a_U(\alpha, j_0^* \beta) =
j_1^*(a_X(\alpha, \beta))$), and $\mathrm{im}(j_1^*) = \ker(\partial)$, then $\partial$
vanishes on every base scalar product $\alpha \cdot \gamma$ for $\alpha \in K_1$ and
$\gamma \in C_{U,0}$. -/
theorem connectingHom_baseAction_eq_zero
    (actX : K1 →ₗ[ℚ] C0_X →ₗ[ℚ] C1_X) (actU : K1 →ₗ[ℚ] C0_U →ₗ[ℚ] C1_U)
    (j0 : C0_X →ₗ[ℚ] C0_U) (j1 : C1_X →ₗ[ℚ] C1_U) (bdry : C1_U →ₗ[ℚ] C0_Z)
    (hj0 : Function.Surjective j0) (hex : Function.Exact j1 bdry)
    (hcomm : ∀ (α : K1) (β : C0_X), actU α (j0 β) = j1 (actX α β))
    (α : K1) (γ : C0_U) : bdry (actU α γ) = 0 := by
  obtain ⟨β, rfl⟩ := hj0 γ
  rw [hcomm α β]
  exact (hex (j1 (actX α β))).mpr ⟨actX α β, rfl⟩

/-- Induced connecting homomorphism out of the indecomposable quotient
$\overline{\mathrm{CH}}^*(U, 1) \to_{\mathbb{Q}} C_{Z,0}$. -/
@[expose] def connectingHomLiftIndecomposable
    (actX : K1 →ₗ[ℚ] C0_X →ₗ[ℚ] C1_X) (actU : K1 →ₗ[ℚ] C0_U →ₗ[ℚ] C1_U)
    (j0 : C0_X →ₗ[ℚ] C0_U) (j1 : C1_X →ₗ[ℚ] C1_U) (bdry : C1_U →ₗ[ℚ] C0_Z)
    (hj0 : Function.Surjective j0) (hex : Function.Exact j1 bdry)
    (hcomm : ∀ (α : K1) (β : C0_X), actU α (j0 β) = j1 (actX α β)) :
    IndecomposableHigherChow actU →ₗ[ℚ] C0_Z :=
  IndecomposableHigherChow.lift bdry
    (connectingHom_baseAction_eq_zero actX actU j0 j1 bdry hj0 hex hcomm)

/-- Evaluation of `connectingHomLiftIndecomposable` on quotient classes. -/
@[simp, grind =]
theorem connectingHomLiftIndecomposable_mk
    (actX : K1 →ₗ[ℚ] C0_X →ₗ[ℚ] C1_X) (actU : K1 →ₗ[ℚ] C0_U →ₗ[ℚ] C1_U)
    (j0 : C0_X →ₗ[ℚ] C0_U) (j1 : C1_X →ₗ[ℚ] C1_U) (bdry : C1_U →ₗ[ℚ] C0_Z)
    (hj0 : Function.Surjective j0) (hex : Function.Exact j1 bdry)
    (hcomm : ∀ (α : K1) (β : C0_X), actU α (j0 β) = j1 (actX α β)) (x : C1_U) :
    connectingHomLiftIndecomposable actX actU j0 j1 bdry hj0 hex hcomm
      (IndecomposableHigherChow.mk actU x) = bdry x := rfl

/-- Factorization identity `connectingHomLiftIndecomposable ∘ mk = bdry`. -/
theorem connectingHomLiftIndecomposable_comp_mk
    (actX : K1 →ₗ[ℚ] C0_X →ₗ[ℚ] C1_X) (actU : K1 →ₗ[ℚ] C0_U →ₗ[ℚ] C1_U)
    (j0 : C0_X →ₗ[ℚ] C0_U) (j1 : C1_X →ₗ[ℚ] C1_U) (bdry : C1_U →ₗ[ℚ] C0_Z)
    (hj0 : Function.Surjective j0) (hex : Function.Exact j1 bdry)
    (hcomm : ∀ (α : K1) (β : C0_X), actU α (j0 β) = j1 (actX α β)) :
    (connectingHomLiftIndecomposable actX actU j0 j1 bdry hj0 hex hcomm).comp
      (IndecomposableHigherChow.mk actU) = bdry := rfl

/-- When $C_{Z_1,0}$ is trivial (`Subsingleton`), $\partial_1 = 0$, so the product connecting
homomorphism vanishes on the first summand `inl (α₁ ⊗ j2 β₂)` and kills base scalar actions
from $K_1$ on the first factor. -/
theorem connectingHom_product_baseAction_eq_zero
    {C0_U1 C1_U1 C0_Z1 C0_X2 C0_U2 C1_U2 C0_Z12 C1_U1U2 : Type*}
    [AddCommGroup C0_U1] [Module ℚ C0_U1] [AddCommGroup C1_U1] [Module ℚ C1_U1]
    [AddCommGroup C0_Z1] [Module ℚ C0_Z1] [Subsingleton C0_Z1]
    [AddCommGroup C0_X2] [Module ℚ C0_X2] [AddCommGroup C0_U2] [Module ℚ C0_U2]
    [AddCommGroup C1_U2] [Module ℚ C1_U2] [AddCommGroup C0_Z12] [Module ℚ C0_Z12]
    [AddCommGroup C1_U1U2] [Module ℚ C1_U1U2]
    {actU1 : K1 →ₗ[ℚ] C0_U1 →ₗ[ℚ] C1_U1}
    {actU2 : K1 →ₗ[ℚ] C0_U2 →ₗ[ℚ] C1_U2}
    (bdry1 : C1_U1 →ₗ[ℚ] C0_Z1) (j2 : C0_X2 →ₗ[ℚ] C0_U2)
    (pushZ1X2 : (C0_Z1 ⊗[ℚ] C0_X2) →ₗ[ℚ] C0_Z12)
    (κU : higherKunnethLHS actU1 actU2 →ₗ[ℚ] C1_U1U2)
    (bdry12 : C1_U1U2 →ₗ[ℚ] C0_Z12)
    (h1 : ∀ (α₁ : C1_U1) (β₂ : C0_X2),
      bdry12 (κU (higherKunnethLHS.inl actU1 actU2 (α₁ ⊗ₜ[ℚ] j2 β₂))) =
        pushZ1X2 ((bdry1 α₁) ⊗ₜ[ℚ] β₂))
    (α₁ : C1_U1) (β₂ : C0_X2) :
    bdry12 (κU (higherKunnethLHS.inl actU1 actU2 (α₁ ⊗ₜ[ℚ] j2 β₂))) = 0 := by
  rw [h1 α₁ β₂, connectingHom_eq_zero_of_subsingleton bdry1, LinearMap.zero_apply,
    TensorProduct.zero_tmul, map_zero]

end IndecomposableDescent

/-! ### 4. Restriction naturality of connecting homomorphisms -/

section RestrictionNaturality

variable {C1_U' C1_U C0_Z' C0_Z C0_X : Type*}
  [AddCommGroup C1_U'] [Module ℚ C1_U'] [AddCommGroup C1_U] [Module ℚ C1_U]
  [AddCommGroup C0_Z'] [Module ℚ C0_Z'] [AddCommGroup C0_Z] [Module ℚ C0_Z]
  [AddCommGroup C0_X] [Module ℚ C0_X]

/-- **Naturality of the connecting homomorphism under restriction**: for $Z' \hookrightarrow Z
\hookrightarrow X$ and $U \hookrightarrow U'$, given the commutative square
$\partial \circ i^* = j'_* \circ \partial'$, restriction preserves kernels of connecting
homomorphisms, maps $\mathrm{im}(\partial \circ i^*)$ into $\mathrm{im}(j'_*)$, and kills
$i_{X,*} \circ j'_* \circ \partial'$ whenever $\mathrm{im}(\partial) = \ker(i_{X,*})$. -/
theorem connectingHom_restriction_comm
    (restU : C1_U' →ₗ[ℚ] C1_U) (pushZ : C0_Z' →ₗ[ℚ] C0_Z)
    (bdry : C1_U →ₗ[ℚ] C0_Z) (bdry' : C1_U' →ₗ[ℚ] C0_Z') (iX : C0_Z →ₗ[ℚ] C0_X)
    (hcomm : bdry.comp restU = pushZ.comp bdry') (hex : Function.Exact bdry iX) :
    (∀ α : C1_U', bdry' α = 0 → bdry (restU α) = 0) ∧
      LinearMap.range (bdry.comp restU) ≤ LinearMap.range pushZ ∧
      iX.comp (pushZ.comp bdry') = 0 := by
  refine ⟨fun α hα ↦ ?_, ?_, ?_⟩
  · have h := LinearMap.congr_fun hcomm α
    simpa [LinearMap.comp_apply, hα] using h
  · rw [hcomm]
    exact LinearMap.range_comp_le_range _ _
  · ext α
    calc iX ((pushZ.comp bdry') α)
        = iX (bdry (restU α)) := by rw [← hcomm]; rfl
      _ = 0 := (hex (bdry (restU α))).mpr ⟨restU α, rfl⟩

end RestrictionNaturality

/-! ### 5. Rationalized scheme-level Chow localization sequence -/

section SchemeBridge

open _root_.AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Chow

universe u

/-- Rationalized Chow group $\mathrm{CH}_n(X)_{\mathbb{Q}} := \mathbb{Q} \otimes_{\mathbb{Z}}
\mathrm{CH}_n(X)$. -/
@[expose]
noncomputable def rationalChowGroup (X : Scheme.{u}) [IsLocallyNoetherian X] (n : ℤ) : Type u :=
  ℚ ⊗[ℤ] ChowGroup X n

/-- Unfolding lemma for `rationalChowGroup`. -/
lemma rationalChowGroup_def (X : Scheme.{u}) [IsLocallyNoetherian X] (n : ℤ) :
    rationalChowGroup X n = (ℚ ⊗[ℤ] ChowGroup X n) := by rfl

/-- Additive commutative group structure on `rationalChowGroup X n`. -/
noncomputable instance instAddCommGroupRationalChowGroup (X : Scheme.{u})
    [IsLocallyNoetherian X] (n : ℤ) : AddCommGroup (rationalChowGroup X n) :=
  inferInstanceAs (AddCommGroup (ℚ ⊗[ℤ] ChowGroup X n))

/-- Rational vector space structure on `rationalChowGroup X n`. -/
noncomputable instance instModuleRationalChowGroup (X : Scheme.{u})
    [IsLocallyNoetherian X] (n : ℤ) : Module ℚ (rationalChowGroup X n) :=
  inferInstanceAs (Module ℚ (ℚ ⊗[ℤ] ChowGroup X n))

/-- Rationalized proper closed-immersion pushforward
$i_* : \mathrm{CH}_n(Z)_{\mathbb{Q}} \to_{\mathbb{Q}} \mathrm{CH}_n(X)_{\mathbb{Q}}$. -/
@[expose]
noncomputable def rationalPushforward {Z X : Scheme.{u}} [IsLocallyNoetherian Z]
    [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i] (n : ℤ) :
    rationalChowGroup Z n →ₗ[ℚ] rationalChowGroup X n :=
  (ChowGroup.pushforward i (k := n)).toIntLinearMap.baseChange ℚ

/-- Unfolding lemma for `rationalPushforward`. -/
lemma rationalPushforward_def {Z X : Scheme.{u}} [IsLocallyNoetherian Z]
    [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i] (n : ℤ) :
    rationalPushforward i n = (ChowGroup.pushforward i (k := n)).toIntLinearMap.baseChange ℚ := by
  rfl

/-- Evaluation of `rationalPushforward` on $1 \otimes c$. -/
@[simp, grind =]
theorem rationalPushforward_one_tmul {Z X : Scheme.{u}} [IsLocallyNoetherian Z]
    [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i] (n : ℤ)
    (c : ChowGroup Z n) :
    rationalPushforward i n (1 ⊗ₜ[ℤ] c) = 1 ⊗ₜ[ℤ] ChowGroup.pushforward i c := rfl

section OverField

variable (κ : Type u) [Field κ] {U X : Scheme.{u}}
  [Scheme.Over U (Spec (.of κ))] [Scheme.Over X (Spec (.of κ))]
  [LocallyOfFiniteType (U ↘ Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
  [IsLocallyNoetherian U]

/-- Rationalized open-immersion restriction
$j^* : \mathrm{CH}_n(X)_{\mathbb{Q}} \to_{\mathbb{Q}} \mathrm{CH}_n(U)_{\mathbb{Q}}$. -/
@[expose]
noncomputable def rationalOpenPullback [IsLocallyNoetherian X] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] (n : ℤ) :
    rationalChowGroup X n →ₗ[ℚ] rationalChowGroup U n :=
  (ChowGroup.openPullback κ j (n := n)).toIntLinearMap.baseChange ℚ

/-- Unfolding lemma for `rationalOpenPullback`. -/
lemma rationalOpenPullback_def [IsLocallyNoetherian X] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] (n : ℤ) :
    rationalOpenPullback κ j n =
      (ChowGroup.openPullback κ j (n := n)).toIntLinearMap.baseChange ℚ := by rfl

/-- Evaluation of `rationalOpenPullback` on $1 \otimes c$. -/
@[simp, grind =]
theorem rationalOpenPullback_one_tmul [IsLocallyNoetherian X] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] (n : ℤ) (c : ChowGroup X n) :
    rationalOpenPullback κ j n (1 ⊗ₜ[ℤ] c) =
      1 ⊗ₜ[ℤ] ChowGroup.openPullback κ j c := rfl

/-- Over a field $\kappa$, the rationalized open restriction
$j^* : \mathrm{CH}_n(X)_{\mathbb{Q}} \to_{\mathbb{Q}} \mathrm{CH}_n(U)_{\mathbb{Q}}$ is
surjective whenever $X$ is Noetherian. -/
theorem rationalOpenPullback_surjective [_root_.AlgebraicGeometry.IsNoetherian X] (j : U ⟶ X)
    [j.IsOver (Spec (.of κ))] [IsOpenImmersion j] (n : ℤ) :
    Function.Surjective (rationalOpenPullback κ j n) :=
  LinearMap.baseChange_surjective ℚ (ChowGroup.openPullback_surjective κ j)

/-- **Rationalized Chow localization exactness**: for a Noetherian scheme $X$ over
$\mathrm{Spec}\,\kappa$ with complementary closed immersion $i : Z \hookrightarrow X$ and
open immersion $j : U \hookrightarrow X$, flatness of $\mathbb{Q}$ over $\mathbb{Z}$ yields
exactness of $\mathrm{CH}_n(Z)_{\mathbb{Q}} \xrightarrow{i_*} \mathrm{CH}_n(X)_{\mathbb{Q}}
\xrightarrow{j^*} \mathrm{CH}_n(U)_{\mathbb{Q}}$. -/
theorem exact_rationalPushforward_rationalOpenPullback [_root_.AlgebraicGeometry.IsNoetherian X]
    {Z : Scheme.{u}} [IsLocallyNoetherian Z] (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [j.IsOver (Spec (.of κ))] [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) (n : ℤ) :
    Function.Exact (rationalPushforward i n) (rationalOpenPullback κ j n) := by
  have hex : Function.Exact (ChowGroup.pushforward i (k := n)).toIntLinearMap
      (ChowGroup.openPullback κ j (n := n)).toIntLinearMap :=
    ChowGroup.exact_pushforward_openPullback κ i j hij
  have hflat : Function.Exact
      ((ChowGroup.pushforward i (k := n)).toIntLinearMap.lTensor ℚ)
      ((ChowGroup.openPullback κ j (n := n)).toIntLinearMap.lTensor ℚ) :=
    Module.Flat.lTensor_exact ℚ hex
  intro x
  change ((ChowGroup.openPullback κ j (n := n)).toIntLinearMap.lTensor ℚ) x = 0 ↔
    x ∈ Set.range ⇑((ChowGroup.pushforward i (k := n)).toIntLinearMap.lTensor ℚ)
  exact hflat x

end OverField
end SchemeBridge

/-! ### 6. Concrete `[Nontrivial]` witnesses -/

section Witnesses

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

/-- Positive abstract `[Nontrivial]` witness for `IsExactLocalization`: the split sequence
$\mathbb{Q} \xrightarrow{0} \mathbb{Q} \xrightarrow{\mathrm{inl}} \mathbb{Q} \times \mathbb{Q}
\xrightarrow{\mathrm{snd}} \mathbb{Q} \to 0$. -/
theorem isExactLocalization_rat :
    IsExactLocalization (0 : ℚ →ₗ[ℚ] ℚ)
      (LinearMap.inl ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) := by
  refine ⟨Prod.snd_surjective, fun ⟨a, b⟩ ↦ ?_, fun x ↦ ?_⟩
  · refine ⟨fun hb ↦ ⟨a, Prod.ext rfl hb.symm⟩, ?_⟩
    rintro ⟨c, hc⟩
    exact congrArg Prod.snd hc.symm
  · refine ⟨fun hx ↦ ⟨0, (congrArg Prod.fst hx).symm⟩, fun ⟨_, hy⟩ ↦ ?_⟩
    rw [← hy, LinearMap.zero_apply, map_zero]

/-- Concrete scheme-level positive `[Nontrivial]` witness:
$\mathrm{CH}_1(\mathbb{A}^1_{\mathbb{Q}})_{\mathbb{Q}} \simeq_{\mathbb{Q}} \mathbb{Q}$ is
nontrivial. -/
theorem nontrivial_rationalChowGroup_spec_polynomial_one :
    Nontrivial (rationalChowGroup (Spec (.of ℚ[X])) 1) := by
  let _ := isLocallyNoetherian_of_locallyOfFiniteType_over ℚ (Spec (.of ℚ[X]))
  let eInt : ChowGroup (Spec (.of ℚ[X])) 1 ≃ₗ[ℤ] ℤ :=
    (chowGroupSpecPolynomialOneEquivInt ℚ).toIntLinearEquiv
  let e : rationalChowGroup (Spec (.of ℚ[X])) 1 ≃ ℚ :=
    (LinearEquiv.baseChange ℤ ℚ _ _ eInt).toEquiv.trans (TensorProduct.rid ℤ ℚ).toEquiv
  exact e.symm.injective.nontrivial

/-- Concrete scheme-level positive `[Nontrivial]` witness:
$\mathrm{CH}_0(\mathrm{Spec}\,\mathbb{Q})_{\mathbb{Q}} \simeq_{\mathbb{Q}} \mathbb{Q}$ is
nontrivial. -/
theorem nontrivial_rationalChowGroup_spec_field_zero :
    Nontrivial (rationalChowGroup (Spec (.of ℚ)) 0) := by
  let eInt : ChowGroup (Spec (.of ℚ)) 0 ≃ₗ[ℤ] ℤ :=
    (ChowGroup.equivIntOfUnique (Spec (.of ℚ))).toIntLinearEquiv
  let e : rationalChowGroup (Spec (.of ℚ)) 0 ≃ ℚ :=
    (LinearEquiv.baseChange ℤ ℚ _ _ eInt).toEquiv.trans (TensorProduct.rid ℤ ℚ).toEquiv
  exact e.symm.injective.nontrivial

/-- Concrete scheme-level localization witness on $\mathbb{A}^1_{\mathbb{Q}}$ with origin
$0 : \mathrm{Spec}(\mathbb{Q}[X]/(X)) \hookrightarrow \mathbb{A}^1_{\mathbb{Q}}$ and punctured
line $\mathbb{G}_{m,\mathbb{Q}} \hookrightarrow \mathbb{A}^1_{\mathbb{Q}}$. -/
theorem exact_rationalPushforward_rationalOpenPullback_affineLine (n : ℤ) :
    Function.Surjective (rationalOpenPullback ℚ (puncturedAffineLineι ℚ) n) ∧
      Function.Exact (rationalPushforward (affineLineOriginι ℚ) n)
        (rationalOpenPullback ℚ (puncturedAffineLineι ℚ) n) := by
  let _ := isLocallyNoetherian_of_locallyOfFiniteType_over ℚ (Spec (.of ℚ[X]))
  let _ := isNoetherian_of_isClosedImmersion (affineLineOriginι ℚ)
  exact ⟨rationalOpenPullback_surjective ℚ (puncturedAffineLineι ℚ) n,
    exact_rationalPushforward_rationalOpenPullback ℚ (affineLineOriginι ℚ)
      (puncturedAffineLineι ℚ)
      (isCompl_range_puncturedAffineLineι_affineLineOriginι ℚ).symm n⟩

/-- Concrete scheme-level negative `[Nontrivial]` witness: on $0$-cycles of
$\mathbb{A}^1_{\mathbb{Q}}$, the rationalized closed pushforward `(affineLineOriginι ℚ)_*` is
not injective because $\mathrm{CH}_0(\mathrm{Spec}(\mathbb{Q}[X]/(X)))_{\mathbb{Q}}$ is
nontrivial while $\mathrm{CH}_0(\mathbb{A}^1_{\mathbb{Q}})_{\mathbb{Q}} = 0$. -/
theorem not_injective_rationalPushforward_affineLineOriginι_zero :
    ¬ Function.Injective (rationalPushforward (affineLineOriginι ℚ) 0) := by
  let A : Scheme.{0} := Spec (.of ℚ[X])
  let _ := isLocallyNoetherian_of_locallyOfFiniteType_over ℚ A
  let Z : Scheme.{0} := Spec (.of (ℚ[X] ⧸ Ideal.span ({Polynomial.X} : Set ℚ[X])))
  let _ := isNoetherian_of_isClosedImmersion (affineLineOriginι ℚ)
  have _ : Unique Z := inferInstance
  let eInt : ChowGroup Z 0 ≃ₗ[ℤ] ℤ := (ChowGroup.equivIntOfUnique Z).toIntLinearEquiv
  let e : rationalChowGroup Z 0 ≃ ℚ :=
    (LinearEquiv.baseChange ℤ ℚ _ _ eInt).toEquiv.trans (TensorProduct.rid ℤ ℚ).toEquiv
  have _ : Nontrivial (rationalChowGroup Z 0) := e.symm.injective.nontrivial
  have hsub : Subsingleton (rationalChowGroup A 0) := by
    refine ⟨fun x y ↦ ?_⟩
    have h0 : ∀ z : ℚ ⊗[ℤ] ChowGroup A 0, z = 0 := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul q c => rw [Subsingleton.elim c 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [h0 x, h0 y]
  obtain ⟨a, b, hab⟩ := exists_pair_ne (rationalChowGroup Z 0)
  exact fun hinj ↦ hab (hinj (Subsingleton.elim _ _))

end Witnesses
end PaperLib.AlgebraicGeometry.HigherChow
