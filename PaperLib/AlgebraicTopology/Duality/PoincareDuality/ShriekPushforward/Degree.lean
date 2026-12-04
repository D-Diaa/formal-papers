/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PoincareDuality.ShriekPushforward.Umkehr
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic

import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# Cohomological Orientations, Künneth Mapping Degree, Mayer–Vietoris Bounds, and Sphere Witnesses

This module develops three reusable components of Poincaré duality degree and rank theory on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Cohomological orientations and Künneth mapping degree factorization**
   (`PaperLib.LinearEquiv.orientationClass`, `PaperLib.LinearEquiv.reverseOrientation`,
   `PaperLib.LinearEquiv.mappingDegree`, `PaperLib.LinearEquiv.kunnethOrientation`): orientation
   equivalences $\varphi : H \simeq_R R$, scalar mapping degree, unit-degree rigidity, Künneth
   tensor orientations, multiplicative degree factorization, and cylinder cross-section degree-$1$
   descent.
2. **Mayer–Vietoris vanishing-intersection and pair-sequence complement rank bounds**: injectivity
   and finite-free `Module.finrank` bounds
   (`PaperLib.LinearMap.injective_of_ker_le_range_of_eq_zero`,
   `PaperLib.LinearMap.finrank_add_le_of_ker_le_range_of_eq_zero`,
   `PaperLib.LinearMap.sum_finrank_le_of_ker_le_range_of_eq_zero`), and four-term exact
   pair-sequence rank bounds over division rings
   (`PaperLib.LinearMap.finrank_range_add_one_eq_of_exact_pair_top`,
   `PaperLib.LinearMap.one_le_of_exact_pair_top`,
   `PaperLib.LinearMap.add_one_le_add_finrank_of_exact_four`).
3. **Non-vacuity and non-tautology witnesses on `TopCat.sphere (m + 1)`**: `[Nontrivial R]`
   positive and negative witnesses for `TopologicalSpace.poincareShriek`,
   `TopologicalSpace.poincareDualClass`, and `PaperLib.LinearEquiv.mappingDegree`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.LinearEquiv.orientationClass`, `PaperLib.LinearEquiv.reverseOrientation`,
  `PaperLib.LinearEquiv.mappingDegree`, `PaperLib.LinearEquiv.kunnethOrientation`:
  cohomological orientations, orientation reversal, scalar mapping degree, and Künneth tensor
  orientations.

## Main results

- `PaperLib.LinearEquiv.mappingDegree_comp`,
  `PaperLib.LinearEquiv.isUnit_mappingDegree_of_linearEquiv`,
  `PaperLib.LinearEquiv.mappingDegree_kunneth`, `PaperLib.LinearEquiv.mappingDegree_cylinder`,
  `PaperLib.LinearEquiv.mappingDegree_eq_one_of_cylinder`: functoriality, unit rigidity,
  multiplicative Künneth degree factorization, and cylinder degree-$1$ descent.
- `PaperLib.LinearMap.injective_of_ker_le_range_of_eq_zero`,
  `PaperLib.LinearMap.finrank_add_le_of_ker_le_range_of_eq_zero`,
  `PaperLib.LinearMap.sum_finrank_le_of_ker_le_range_of_eq_zero`,
  `PaperLib.LinearMap.finrank_range_add_one_eq_of_exact_pair_top`,
  `PaperLib.LinearMap.one_le_of_exact_pair_top`,
  `PaperLib.LinearMap.add_one_le_add_finrank_of_exact_four`: Mayer–Vietoris vanishing-intersection
  and exact pair-sequence complement rank bounds.
- `PaperLib.TopologicalSpace.bijective_poincareShriek_id_sphere`,
  `PaperLib.TopologicalSpace.poincareDualClass_id_sphere_ne_zero`,
  `PaperLib.TopologicalSpace.poincareShriek_id_sphere_ne_zero`,
  `PaperLib.TopologicalSpace.poincareShriek_const_sphere_top_eq_zero`,
  `PaperLib.TopologicalSpace.not_injective_poincareShriek_const_sphere_zero`,
  `PaperLib.TopologicalSpace.poincareDualClass_const_sphere_eq_zero`,
  `PaperLib.LinearEquiv.exists_mappingDegree_eq_one_and_neg_one`: positive and negative sphere
  shriek and mapping-degree witnesses on `TopCat.sphere (m + 1)`.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, Ch.
  2, §§2.1–2.2; Ch. 3, §§3.2–3.3, ISBN 0-521-79540-0, Zbl 1044.55001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. III, §§1–4; Ch. VI,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

cohomological orientation, mapping degree, Künneth theorem, Mayer–Vietoris, Poincaré duality,
shriek pushforward, sphere cohomology
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped TensorProduct

universe w

namespace PaperLib

/-! ### 1. Cohomological orientations and Künneth mapping degree factorization -/

namespace LinearEquiv

section OrientationAndDegree

variable {R H H₀ H₁ H₂ : Type*} [CommRing R]
  [AddCommGroup H] [Module R H] [AddCommGroup H₀] [Module R H₀]
  [AddCommGroup H₁] [Module R H₁] [AddCommGroup H₂] [Module R H₂]

/-- **Orientation generator** $\mu_\varphi := \varphi^{-1}(1) \in H$ of $\varphi : H \simeq_R R$. -/
@[expose]
def orientationClass (φ : H ≃ₗ[R] R) : H := φ.symm 1

/-- Definitional unfolding of `PaperLib.LinearEquiv.orientationClass`. -/
theorem orientationClass_def (φ : H ≃ₗ[R] R) : orientationClass φ = φ.symm 1 := rfl

/-- Evaluating an orientation $\varphi$ on its orientation class yields $1$. -/
@[simp, grind =]
theorem apply_orientationClass (φ : H ≃ₗ[R] R) : φ (orientationClass φ) = 1 :=
  φ.apply_symm_apply 1

/-- Evaluating $\varphi$ on $r \cdot \mu_\varphi$ recovers $r$. -/
@[grind =]
theorem apply_smul_orientationClass (φ : H ≃ₗ[R] R) (r : R) :
    φ (r • orientationClass φ) = r := by
  rw [map_smul, apply_orientationClass, smul_eq_mul, mul_one]

/-- Every $x \in H$ expands uniquely as $\varphi(x) \cdot \mu_\varphi$. -/
@[simp, grind =]
theorem smul_orientationClass_eq (φ : H ≃ₗ[R] R) (x : H) : φ x • orientationClass φ = x :=
  φ.injective (apply_smul_orientationClass φ (φ x))

/-- Scalar multiples of $\mu_\varphi$ are equal iff their coefficients agree. -/
@[simp, grind =]
theorem smul_orientationClass_eq_iff (φ : H ≃ₗ[R] R) (r₁ r₂ : R) :
    r₁ • orientationClass φ = r₂ • orientationClass φ ↔ r₁ = r₂ :=
  ⟨fun h ↦ by simpa using congrArg φ h, fun h ↦ h ▸ rfl⟩

/-- An element $x \in H$ equals $\mu_\varphi$ iff $\varphi(x) = 1$. -/
theorem eq_orientationClass_iff (φ : H ≃ₗ[R] R) (x : H) :
    x = orientationClass φ ↔ φ x = 1 :=
  ⟨fun h ↦ h ▸ apply_orientationClass φ,
    fun h ↦ by rw [← smul_orientationClass_eq φ x, h, one_smul]⟩

/-- **Reversed orientation** $-\varphi : H \simeq_R R$ via `LinearEquiv.neg R`. -/
@[expose]
def reverseOrientation (φ : H ≃ₗ[R] R) : H ≃ₗ[R] R := φ.trans (LinearEquiv.neg R)

/-- Definitional unfolding of `PaperLib.LinearEquiv.reverseOrientation`. -/
theorem reverseOrientation_def (φ : H ≃ₗ[R] R) :
    reverseOrientation φ = φ.trans (LinearEquiv.neg R) := rfl

/-- Forward evaluation of `PaperLib.LinearEquiv.reverseOrientation`. -/
@[simp, grind =]
theorem reverseOrientation_apply (φ : H ≃ₗ[R] R) (x : H) : reverseOrientation φ x = -φ x := rfl

/-- Inverse evaluation of `PaperLib.LinearEquiv.reverseOrientation`. -/
@[simp, grind =]
theorem reverseOrientation_symm_apply (φ : H ≃ₗ[R] R) (r : R) :
    (reverseOrientation φ).symm r = -φ.symm r := map_neg φ.symm r

/-- Reversing an orientation negates its orientation class. -/
@[simp, grind =]
theorem orientationClass_reverseOrientation (φ : H ≃ₗ[R] R) :
    orientationClass (reverseOrientation φ) = -orientationClass φ :=
  reverseOrientation_symm_apply φ 1

/-- `PaperLib.LinearEquiv.reverseOrientation` is an involution. -/
@[simp, grind =]
theorem reverseOrientation_reverseOrientation (φ : H ≃ₗ[R] R) :
    reverseOrientation (reverseOrientation φ) = φ := by ext x; simp

/-- **Mapping degree** $\deg_{\varphi_0, \varphi_1}(h) := \varphi_0(h(\mu_{\varphi_1})) \in R$ of
$h : H_1 \to_R H_0$ relative to $\varphi_0 : H_0 \simeq_R R$ and $\varphi_1 : H_1 \simeq_R R$. -/
@[expose]
def mappingDegree (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R) (h : H₁ →ₗ[R] H₀) : R :=
  φ₀ (h (orientationClass φ₁))

/-- Definitional unfolding of `PaperLib.LinearEquiv.mappingDegree`. -/
theorem mappingDegree_def (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R) (h : H₁ →ₗ[R] H₀) :
    mappingDegree φ₀ φ₁ h = φ₀ (h (orientationClass φ₁)) := rfl

/-- Characterizing equation $h(\mu_{\varphi_1}) =
\deg_{\varphi_0, \varphi_1}(h) \cdot \mu_{\varphi_0}$. -/
theorem map_orientationClass_eq_mappingDegree_smul (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R)
    (h : H₁ →ₗ[R] H₀) : h (orientationClass φ₁) = mappingDegree φ₀ φ₁ h • orientationClass φ₀ :=
  (smul_orientationClass_eq φ₀ (h (orientationClass φ₁))).symm

/-- Scalar evaluation formula $\varphi_0(h(x)) = \deg_{\varphi_0, \varphi_1}(h) \cdot \varphi_1(x)$.
-/
theorem apply_map_eq_mappingDegree_mul (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R)
    (h : H₁ →ₗ[R] H₀) (x : H₁) : φ₀ (h x) = mappingDegree φ₀ φ₁ h * φ₁ x := by
  conv_lhs => rw [← smul_orientationClass_eq φ₁ x]
  rw [h.map_smul, φ₀.map_smul, map_orientationClass_eq_mappingDegree_smul φ₀ φ₁ h,
    apply_smul_orientationClass, smul_eq_mul, mul_comm]

/-- `mappingDegree φ₀ φ₁ h = d` iff $h(\mu_{\varphi_1}) = d \cdot \mu_{\varphi_0}$. -/
theorem mappingDegree_eq_iff (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R) (h : H₁ →ₗ[R] H₀) (d : R) :
    mappingDegree φ₀ φ₁ h = d ↔ h (orientationClass φ₁) = d • orientationClass φ₀ := by
  rw [map_orientationClass_eq_mappingDegree_smul φ₀ φ₁ h, smul_orientationClass_eq_iff]

/-- The identity linear map has mapping degree $1$ with respect to equal orientations. -/
@[simp, grind =]
theorem mappingDegree_id (φ : H ≃ₗ[R] R) : mappingDegree φ φ LinearMap.id = 1 := by
  simp [mappingDegree]

/-- The zero linear map has mapping degree $0$. -/
@[simp, grind =]
theorem mappingDegree_zero (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R) : mappingDegree φ₀ φ₁ 0 = 0 := by
  simp [mappingDegree]

/-- `mappingDegree` is additive in the linear map. -/
@[simp, grind =]
theorem mappingDegree_add (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R) (g h : H₁ →ₗ[R] H₀) :
    mappingDegree φ₀ φ₁ (g + h) = mappingDegree φ₀ φ₁ g + mappingDegree φ₀ φ₁ h := by
  simp [mappingDegree]

/-- Negating the linear map negates its `mappingDegree`. -/
@[simp, grind =]
theorem mappingDegree_neg (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R) (h : H₁ →ₗ[R] H₀) :
    mappingDegree φ₀ φ₁ (-h) = -mappingDegree φ₀ φ₁ h := by simp [mappingDegree]

/-- Scaling the linear map by $r \in R$ scales its `mappingDegree` by $r$. -/
@[simp, grind =]
theorem mappingDegree_smul (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R) (r : R) (h : H₁ →ₗ[R] H₀) :
    mappingDegree φ₀ φ₁ (r • h) = r * mappingDegree φ₀ φ₁ h := by simp [mappingDegree]

/-- **Multiplicativity of `mappingDegree` under composition**:
$\deg(g \circ h) = \deg(g) \cdot \deg(h)$. -/
theorem mappingDegree_comp (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R) (φ₂ : H₂ ≃ₗ[R] R)
    (g : H₁ →ₗ[R] H₀) (h : H₂ →ₗ[R] H₁) :
    mappingDegree φ₀ φ₂ (g.comp h) = mappingDegree φ₀ φ₁ g * mappingDegree φ₁ φ₂ h := by
  rw [mappingDegree_def, LinearMap.comp_apply, apply_map_eq_mappingDegree_mul φ₀ φ₁ g]; rfl

/-- Reversing the codomain orientation negates `mappingDegree`. -/
@[simp, grind =]
theorem mappingDegree_reverseOrientation_left (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R)
    (h : H₁ →ₗ[R] H₀) :
    mappingDegree (reverseOrientation φ₀) φ₁ h = -mappingDegree φ₀ φ₁ h := rfl

/-- Reversing the domain orientation negates `mappingDegree`. -/
@[simp, grind =]
theorem mappingDegree_reverseOrientation_right (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R)
    (h : H₁ →ₗ[R] H₀) :
    mappingDegree φ₀ (reverseOrientation φ₁) h = -mappingDegree φ₀ φ₁ h := by simp [mappingDegree]

/-- Reversing both domain and codomain orientations preserves `mappingDegree`. -/
@[grind =]
theorem mappingDegree_reverseOrientation_both (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R)
    (h : H₁ →ₗ[R] H₀) :
    mappingDegree (reverseOrientation φ₀) (reverseOrientation φ₁) h =
      mappingDegree φ₀ φ₁ h := by simp

/-- If $g \circ h = \mathrm{id}_{H_0}$, then $\deg(g) \cdot \deg(h) = 1$. -/
theorem mappingDegree_mul_eq_one_of_comp_eq_id (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R)
    (g : H₁ →ₗ[R] H₀) (h : H₀ →ₗ[R] H₁) (hcomp : g.comp h = LinearMap.id) :
    mappingDegree φ₀ φ₁ g * mappingDegree φ₁ φ₀ h = 1 := by
  rw [← mappingDegree_comp, hcomp, mappingDegree_id]

/-- **Unit-degree rigidity**: any linear equivalence $e : H_1 \simeq_R H_0$ has unit degree. -/
theorem isUnit_mappingDegree_of_linearEquiv (φ₀ : H₀ ≃ₗ[R] R) (φ₁ : H₁ ≃ₗ[R] R)
    (e : H₁ ≃ₗ[R] H₀) : IsUnit (mappingDegree φ₀ φ₁ e.toLinearMap) :=
  IsUnit.of_mul_eq_one _
    (mappingDegree_mul_eq_one_of_comp_eq_id φ₀ φ₁ e.toLinearMap e.symm.toLinearMap e.comp_symm)

end OrientationAndDegree

section KunnethOrientation

variable {R HL HF HM HL₀ HF₀ HM₀ HL₁ HF₁ HM₁ : Type*} [CommRing R]
  [AddCommGroup HL] [Module R HL] [AddCommGroup HF] [Module R HF] [AddCommGroup HM] [Module R HM]
  [AddCommGroup HL₀] [Module R HL₀] [AddCommGroup HF₀] [Module R HF₀]
  [AddCommGroup HM₀] [Module R HM₀] [AddCommGroup HL₁] [Module R HL₁]
  [AddCommGroup HF₁] [Module R HF₁] [AddCommGroup HM₁] [Module R HM₁]

/-- **Künneth tensor orientation** $\varphi_M : H_M \simeq_R R$ induced by
$\varphi_L : H_L \simeq_R R$, $\varphi_F : H_F \simeq_R R$, and
$\kappa : H_M \simeq_R H_L \otimes_R H_F$. -/
@[expose]
def kunnethOrientation (φL : HL ≃ₗ[R] R) (φF : HF ≃ₗ[R] R) (κ : HM ≃ₗ[R] (HL ⊗[R] HF)) :
    HM ≃ₗ[R] R := (κ.trans (TensorProduct.congr φL φF)).trans (TensorProduct.lid R R)

/-- Definitional unfolding of `PaperLib.LinearEquiv.kunnethOrientation`. -/
theorem kunnethOrientation_def (φL : HL ≃ₗ[R] R) (φF : HF ≃ₗ[R] R) (κ : HM ≃ₗ[R] (HL ⊗[R] HF)) :
    kunnethOrientation φL φF κ =
      (κ.trans (TensorProduct.congr φL φF)).trans (TensorProduct.lid R R) := rfl

/-- Evaluation of `kunnethOrientation` on the preimage of a pure tensor $x \otimes y$. -/
@[simp, grind =]
theorem kunnethOrientation_symm_tmul (φL : HL ≃ₗ[R] R) (φF : HF ≃ₗ[R] R)
    (κ : HM ≃ₗ[R] (HL ⊗[R] HF)) (x : HL) (y : HF) :
    kunnethOrientation φL φF κ (κ.symm (x ⊗ₜ[R] y)) = φL x * φF y := by simp [kunnethOrientation]

/-- The orientation class of `kunnethOrientation φL φF κ` is
$\kappa^{-1}(\mu_{\varphi_L} \otimes \mu_{\varphi_F})$. -/
@[simp, grind =]
theorem orientationClass_kunnethOrientation (φL : HL ≃ₗ[R] R) (φF : HF ≃ₗ[R] R)
    (κ : HM ≃ₗ[R] (HL ⊗[R] HF)) :
    orientationClass (kunnethOrientation φL φF κ) =
      κ.symm (orientationClass φL ⊗ₜ[R] orientationClass φF) :=
  ((eq_orientationClass_iff _ _).mpr <| by simp).symm

/-- Reversing the left factor orientation reverses `kunnethOrientation`. -/
theorem kunnethOrientation_reverseOrientation_left (φL : HL ≃ₗ[R] R) (φF : HF ≃ₗ[R] R)
    (κ : HM ≃ₗ[R] (HL ⊗[R] HF)) :
    kunnethOrientation (reverseOrientation φL) φF κ =
      reverseOrientation (kunnethOrientation φL φF κ) := by
  ext m; obtain ⟨t, rfl⟩ := κ.symm.surjective m
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add u v ihu ihv =>
    rw [map_add, map_add, reverseOrientation_apply, map_add, ihu, ihv, reverseOrientation_apply,
      reverseOrientation_apply, neg_add]

/-- Reversing the right factor orientation reverses `kunnethOrientation`. -/
theorem kunnethOrientation_reverseOrientation_right (φL : HL ≃ₗ[R] R) (φF : HF ≃ₗ[R] R)
    (κ : HM ≃ₗ[R] (HL ⊗[R] HF)) :
    kunnethOrientation φL (reverseOrientation φF) κ =
      reverseOrientation (kunnethOrientation φL φF κ) := by
  ext m; obtain ⟨t, rfl⟩ := κ.symm.surjective m
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add u v ihu ihv =>
    rw [map_add, map_add, reverseOrientation_apply, map_add, ihu, ihv, reverseOrientation_apply,
      reverseOrientation_apply, neg_add]

/-- **Multiplicative Künneth mapping degree factorization**:
$\deg(\kappa_0^{-1} \circ (g_L \otimes g_F) \circ \kappa_1) = \deg(g_L) \cdot \deg(g_F)$. -/
@[simp, grind =]
theorem mappingDegree_kunneth
    (φL₀ : HL₀ ≃ₗ[R] R) (φF₀ : HF₀ ≃ₗ[R] R) (κ₀ : HM₀ ≃ₗ[R] (HL₀ ⊗[R] HF₀))
    (φL₁ : HL₁ ≃ₗ[R] R) (φF₁ : HF₁ ≃ₗ[R] R) (κ₁ : HM₁ ≃ₗ[R] (HL₁ ⊗[R] HF₁))
    (gL : HL₁ →ₗ[R] HL₀) (gF : HF₁ →ₗ[R] HF₀) :
    mappingDegree (kunnethOrientation φL₀ φF₀ κ₀) (kunnethOrientation φL₁ φF₁ κ₁)
        (κ₀.symm.toLinearMap.comp ((TensorProduct.map gL gF).comp κ₁.toLinearMap)) =
      mappingDegree φL₀ φL₁ gL * mappingDegree φF₀ φF₁ gF := by
  rw [mappingDegree_def, orientationClass_kunnethOrientation, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, κ₁.apply_symm_apply,
    TensorProduct.map_tmul, kunnethOrientation_symm_tmul]
  rfl

/-- Cylinder specialization of `PaperLib.LinearEquiv.mappingDegree_kunneth` over
$(H_L, \varphi_L)$. -/
@[grind =]
theorem mappingDegree_cylinder
    (φL : HL ≃ₗ[R] R) (φF₀ : HF₀ ≃ₗ[R] R) (κ₀ : HM₀ ≃ₗ[R] (HL ⊗[R] HF₀))
    (φF₁ : HF₁ ≃ₗ[R] R) (κ₁ : HM₁ ≃ₗ[R] (HL ⊗[R] HF₁)) (hF : HF₁ →ₗ[R] HF₀) :
    mappingDegree (kunnethOrientation φL φF₀ κ₀) (kunnethOrientation φL φF₁ κ₁)
        (κ₀.symm.toLinearMap.comp ((TensorProduct.map LinearMap.id hF).comp κ₁.toLinearMap)) =
      mappingDegree φF₀ φF₁ hF := by rw [mappingDegree_kunneth, mappingDegree_id, one_mul]

/-- **Cylinder cross-section degree-$1$ descent**: if $F : H_{M_1} \to_R H_{M_0}$ preserves the
Künneth orientation class and agrees on $\mu_1$ with $\kappa_0^{-1} \circ (\mathrm{id}_{H_L} \otimes
h_F) \circ \kappa_1$ over a shared line orientation $\varphi_L$, then $\deg(h_F) = 1$. -/
theorem mappingDegree_eq_one_of_cylinder
    (φL : HL ≃ₗ[R] R) (φF₀ : HF₀ ≃ₗ[R] R) (κ₀ : HM₀ ≃ₗ[R] (HL ⊗[R] HF₀))
    (φF₁ : HF₁ ≃ₗ[R] R) (κ₁ : HM₁ ≃ₗ[R] (HL ⊗[R] HF₁))
    (F : HM₁ →ₗ[R] HM₀) (hF : HF₁ →ₗ[R] HF₀)
    (hFOrient : F (orientationClass (kunnethOrientation φL φF₁ κ₁)) =
      orientationClass (kunnethOrientation φL φF₀ κ₀))
    (hAgree : κ₀.symm ((TensorProduct.map LinearMap.id hF)
        (κ₁ (orientationClass (kunnethOrientation φL φF₁ κ₁)))) =
      F (orientationClass (kunnethOrientation φL φF₁ κ₁))) :
    mappingDegree φF₀ φF₁ hF = 1 := by
  rw [← mappingDegree_cylinder φL φF₀ κ₀ φF₁ κ₁ hF, mappingDegree_def, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, hAgree, hFOrient,
    apply_orientationClass]

end KunnethOrientation

end LinearEquiv

/-! ### 2. Mayer–Vietoris vanishing-intersection and pair-sequence complement bounds -/

namespace LinearMap

section MayerVietorisRankBound

/-- If $\ker(\psi) \le \mathrm{im}(\iota)$ and $\iota = 0$, then $\psi$ is injective. -/
theorem injective_of_ker_le_range_of_eq_zero {R HInter HA HB HUnion : Type*} [Ring R]
    [AddCommGroup HInter] [Module R HInter] [AddCommGroup HA] [Module R HA]
    [AddCommGroup HB] [Module R HB] [AddCommGroup HUnion] [Module R HUnion]
    (ι : HInter →ₗ[R] HA × HB) (ψ : HA × HB →ₗ[R] HUnion)
    (hExact : LinearMap.ker ψ ≤ LinearMap.range ι) (hZero : ι = 0) : Function.Injective ψ := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; exact hExact.trans (by rw [hZero, LinearMap.range_zero])

/-- **Single-step Mayer–Vietoris vanishing-intersection rank bound** for finite free $R$-modules
$H_A, H_B$ and a finitely generated $R$-module $H_{\cup}$ under `StrongRankCondition R`:
$\mathrm{finrank}_R(H_A) + \mathrm{finrank}_R(H_B) \le \mathrm{finrank}_R(H_{\cup})$. -/
theorem finrank_add_le_of_ker_le_range_of_eq_zero {R HInter HA HB HUnion : Type*}
    [Ring R] [StrongRankCondition R] [AddCommGroup HInter] [Module R HInter]
    [AddCommGroup HA] [Module R HA] [Module.Free R HA] [Module.Finite R HA]
    [AddCommGroup HB] [Module R HB] [Module.Free R HB] [Module.Finite R HB]
    [AddCommGroup HUnion] [Module R HUnion] [Module.Finite R HUnion]
    (ι : HInter →ₗ[R] HA × HB) (ψ : HA × HB →ₗ[R] HUnion)
    (hExact : LinearMap.ker ψ ≤ LinearMap.range ι) (hZero : ι = 0) :
    Module.finrank R HA + Module.finrank R HB ≤ Module.finrank R HUnion := by
  rw [← Module.finrank_prod]
  exact LinearMap.finrank_le_finrank_of_injective
    (injective_of_ker_le_range_of_eq_zero ι ψ hExact hZero)

/-- **Inductive Mayer–Vietoris union rank bound** along $k$ exact vanishing-intersection steps:
$\sum_{i \in \mathrm{range}(k)} \mathrm{finrank}_R(H_{\mathrm{sub}, i}) \le
\mathrm{finrank}_R(H_{\cup, k})$. -/
theorem sum_finrank_le_of_ker_le_range_of_eq_zero {R : Type*} [Ring R] [StrongRankCondition R]
    {HInter HSub HUnion : ℕ → Type*}
    [∀ i, AddCommGroup (HInter i)] [∀ i, Module R (HInter i)]
    [∀ i, AddCommGroup (HSub i)] [∀ i, Module R (HSub i)]
    [∀ i, Module.Free R (HSub i)] [∀ i, Module.Finite R (HSub i)]
    [∀ m, AddCommGroup (HUnion m)] [∀ m, Module R (HUnion m)]
    [∀ m, Module.Free R (HUnion m)] [∀ m, Module.Finite R (HUnion m)]
    (ι : ∀ i, HInter i →ₗ[R] HUnion i × HSub i) (ψ : ∀ i, HUnion i × HSub i →ₗ[R] HUnion (i + 1))
    (k : ℕ) (hExact : ∀ i < k, LinearMap.ker (ψ i) ≤ LinearMap.range (ι i))
    (hZero : ∀ i < k, ι i = 0) :
    ∑ i ∈ Finset.range k, Module.finrank R (HSub i) ≤ Module.finrank R (HUnion k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (Nat.add_le_add_right (ih (fun i hi ↦ hExact i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hZero i (Nat.lt_succ_of_lt hi))) _).trans
      (finrank_add_le_of_ker_le_range_of_eq_zero (ι k) (ψ k)
        (hExact k (Nat.lt_succ_self k)) (hZero k (Nat.lt_succ_self k)))

end MayerVietorisRankBound

section PairSequenceComplementBound

variable {K H_n_U H_n_M H_n_rel H_n1_U H_n1_M : Type*} [DivisionRing K]
  [AddCommGroup H_n_U] [Module K H_n_U] [AddCommGroup H_n_M] [Module K H_n_M]
  [AddCommGroup H_n_rel] [Module K H_n_rel] [Module.Finite K H_n_rel]
  [AddCommGroup H_n1_U] [Module K H_n1_U] [AddCommGroup H_n1_M] [Module K H_n1_M]

/-- **Pair-sequence connecting-range identity**: for an exact segment
$H_n(U) \xrightarrow{i_n} H_n(M) \xrightarrow{j} H_n(M, U) \xrightarrow{\partial} H_{n-1}(U)$ over a
division ring $K$ with $i_n = 0$, $\mathrm{finrank}_K(H_n(M)) = 1$, and
$\mathrm{finrank}_K(H_n(M, U)) = f$, $\mathrm{finrank}_K(\mathrm{im}\,\partial) + 1 = f$. -/
theorem finrank_range_add_one_eq_of_exact_pair_top
    (i_n : H_n_U →ₗ[K] H_n_M) (j : H_n_M →ₗ[K] H_n_rel) (bdry : H_n_rel →ₗ[K] H_n1_U)
    (hj : Function.Exact i_n j) (hbdry : Function.Exact j bdry) (hi0 : i_n = 0)
    (hM : Module.finrank K H_n_M = 1) {f : ℕ} (hrel : Module.finrank K H_n_rel = f) :
    Module.finrank K (LinearMap.range bdry) + 1 = f := by
  have hinj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot, LinearMap.exact_iff.mp hj, hi0, LinearMap.range_zero]
  have hrj : Module.finrank K (LinearMap.range j) = 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, hM]
  have hRN := bdry.finrank_range_add_finrank_ker
  rwa [LinearMap.exact_iff.mp hbdry, hrj, hrel] at hRN

/-- Under the hypotheses of `PaperLib.LinearMap.finrank_range_add_one_eq_of_exact_pair_top`,
$1 \le f$. -/
theorem one_le_of_exact_pair_top
    (i_n : H_n_U →ₗ[K] H_n_M) (j : H_n_M →ₗ[K] H_n_rel) (bdry : H_n_rel →ₗ[K] H_n1_U)
    (hj : Function.Exact i_n j) (hbdry : Function.Exact j bdry) (hi0 : i_n = 0)
    (hM : Module.finrank K H_n_M = 1) {f : ℕ} (hrel : Module.finrank K H_n_rel = f) :
    1 ≤ f := by
  have h := finrank_range_add_one_eq_of_exact_pair_top i_n j bdry hj hbdry hi0 hM hrel; omega

/-- **Four-term exact homological pair complement lower bound**: if $H_{n-1}(U)$ and $H_{n-1}(M)$
are finite-dimensional over $K$ and $k \le \mathrm{finrank}_K(H_{n-1}(U))$, then
$k + 1 \le f + \mathrm{finrank}_K(H_{n-1}(M))$. -/
theorem add_one_le_add_finrank_of_exact_four [Module.Finite K H_n1_U] [Module.Finite K H_n1_M]
    (i_n : H_n_U →ₗ[K] H_n_M) (j : H_n_M →ₗ[K] H_n_rel)
    (bdry : H_n_rel →ₗ[K] H_n1_U) (i_n1 : H_n1_U →ₗ[K] H_n1_M)
    (hj : Function.Exact i_n j) (hbdry : Function.Exact j bdry) (hi1 : Function.Exact bdry i_n1)
    (hi0 : i_n = 0) (hM : Module.finrank K H_n_M = 1)
    {f k : ℕ} (hrel : Module.finrank K H_n_rel = f) (hk : k ≤ Module.finrank K H_n1_U) :
    k + 1 ≤ f + Module.finrank K H_n1_M := by
  have h1 := finrank_range_add_one_eq_of_exact_pair_top i_n j bdry hj hbdry hi0 hM hrel
  have hRN := i_n1.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp hi1] at hRN
  have hsub : Module.finrank K (LinearMap.range i_n1) ≤ Module.finrank K H_n1_M :=
    Submodule.finrank_le (LinearMap.range i_n1)
  omega

end PairSequenceComplementBound

end LinearMap

/-! ### 3. Non-vacuity and non-tautology witnesses on `TopCat.sphere (m + 1)` -/

namespace TopologicalSpace

open _root_.TopologicalSpace (poincareDualClass poincareDualClass_def poincareDualClass_id
  poincareShriek poincareShriek_apply poincareShriek_id)

section SphereWitnesses

variable (R : Type w) [CommRing R]

/-- Positive bijectivity witness on `TopCat.sphere (m + 1)` for `TopologicalSpace.poincareShriek`
along $\mathrm{id}$. -/
theorem bijective_poincareShriek_id_sphere (m : ℕ) {k q : ℕ} (hkq : k + q = m + 1) :
    Function.Bijective
      (poincareShriek R (m + 1) (m + 1)
        (ContinuousMap.id (TopCat.sphere.{w} (m + 1))) hkq hkq) := by
  rw [poincareShriek_id]; exact Function.bijective_id

/-- Positive `[Nontrivial R]` witness on `TopCat.sphere (m + 1)`:
`TopologicalSpace.poincareDualClass` of $\mathrm{id}_{S^{m+1}}$ is nonzero. -/
theorem poincareDualClass_id_sphere_ne_zero [Nontrivial R] (m : ℕ) :
    poincareDualClass R (m + 1) (m + 1) (ContinuousMap.id (TopCat.sphere.{w} (m + 1)))
        (Nat.zero_add (m + 1)) (Nat.zero_add (m + 1)) ≠ 0 := by
  rw [poincareDualClass_id]; intro h0
  obtain ⟨x₀, -⟩ := exists_pair_ne (TopCat.sphere.{w} (m + 1))
  let ι : TopCat.of PUnit.{w + 1} ⟶ TopCat.sphere.{w} (m + 1) :=
    TopCat.ofHom (ContinuousMap.const PUnit.{w + 1} x₀)
  have hpt := congrArg (TopCat.singularCohomologyMap ι 0) h0
  rw [map_zero, TopCat.singularCohomologyMap_homologyπ_constSingularCocycle] at hpt
  have hid := congrArg (TauCeti.singularCohomologyPointZeroIso
      (ModuleCat.of R R) R (ModuleCat.of R R) (TopCat.of PUnit.{w + 1})).hom hpt
  rw [map_zero, TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle] at hid
  have h10 : (1 : R) = 0 := by simpa using ConcreteCategory.congr_hom hid (1 : R)
  exact one_ne_zero h10

/-- Positive `[Nontrivial R]` witness on `TopCat.sphere (m + 1)`: `TopologicalSpace.poincareShriek`
along $\mathrm{id}_{S^{m+1}}$ in degree $0$ is nonzero. -/
theorem poincareShriek_id_sphere_ne_zero [Nontrivial R] (m : ℕ) :
    poincareShriek R (m + 1) (m + 1) (ContinuousMap.id (TopCat.sphere.{w} (m + 1)))
        (Nat.zero_add (m + 1)) (Nat.zero_add (m + 1)) ≠ 0 := fun h0 ↦
  poincareDualClass_id_sphere_ne_zero R m (by rw [poincareDualClass_def, h0, LinearMap.zero_apply])

/-- Negative witness on `TopCat.sphere (m + 1)`: for any constant self-map of $S^{m+1}$,
`TopologicalSpace.poincareShriek` in degree $0$ vanishes identically. -/
theorem poincareShriek_const_sphere_top_eq_zero (m : ℕ) (p₀ : TopCat.sphere.{w} (m + 1)) :
    poincareShriek R (m + 1) (m + 1) (ContinuousMap.const (TopCat.sphere.{w} (m + 1)) p₀)
        (Nat.zero_add (m + 1)) (Nat.zero_add (m + 1)) = 0 := by
  ext α; rw [poincareShriek_apply, LinearMap.zero_apply]
  let qMap : TopCat.sphere.{w} (m + 1) ⟶ TopCat.of PUnit.{w + 1} :=
    TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let iMap : TopCat.of PUnit.{w + 1} ⟶ TopCat.sphere.{w} (m + 1) :=
    TopCat.ofHom (ContinuousMap.const PUnit.{w + 1} p₀)
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{w} R) (m + 1)).obj
      (ModuleCat.of R R)).obj (TopCat.of PUnit.{w + 1})) :=
    ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of R R) (TopCat.of PUnit.{w + 1}) (Nat.succ_ne_zero m))
  rw [show TopCat.ofHom (ContinuousMap.const (TopCat.sphere.{w} (m + 1)) p₀) = qMap ≫ iMap from rfl,
    CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
  rw [Subsingleton.elim (((singularHomologyFunctor (ModuleCat.{w} R) (m + 1)).obj
      (ModuleCat.of R R)).map qMap _) 0, map_zero, map_zero]

/-- Negative `[Nontrivial R]` witness on `TopCat.sphere (m + 1)`:
`TopologicalSpace.poincareShriek` in degree $0$ along a constant self-map of $S^{m+1}$ is not
injective. -/
theorem not_injective_poincareShriek_const_sphere_zero [Nontrivial R] (m : ℕ)
    (p₀ : TopCat.sphere.{w} (m + 1)) :
    ¬ Function.Injective
        (poincareShriek R (m + 1) (m + 1) (ContinuousMap.const (TopCat.sphere.{w} (m + 1)) p₀)
          (Nat.zero_add (m + 1)) (Nat.zero_add (m + 1))) := by
  rw [poincareShriek_const_sphere_top_eq_zero]
  exact fun hinj ↦ poincareDualClass_id_sphere_ne_zero R m
    ((poincareDualClass_id R (m + 1) (Nat.zero_add (m + 1))).trans (hinj (by simp)))

/-- Negative witness on `TopCat.sphere (m + 1)`: `TopologicalSpace.poincareDualClass` of a
constant self-map of $S^{m+1}$ vanishes identically. -/
@[simp, grind =]
theorem poincareDualClass_const_sphere_eq_zero (m : ℕ) (p₀ : TopCat.sphere.{w} (m + 1)) :
    poincareDualClass R (m + 1) (m + 1) (ContinuousMap.const (TopCat.sphere.{w} (m + 1)) p₀)
        (Nat.zero_add (m + 1)) (Nat.zero_add (m + 1)) = 0 := by
  rw [poincareDualClass_def, poincareShriek_const_sphere_top_eq_zero, LinearMap.zero_apply]

end SphereWitnesses

end TopologicalSpace

namespace LinearEquiv

/-- Orientation degree witness on `TopCat.sphere (m + 1)` over any `[Nontrivial R]`: under
`TauCeti.singularCohomologyTopCatSphereEquiv`, $\mathrm{id}$ has `mappingDegree = 1 ≠ 0` whereas
$-\mathrm{id}$ has `mappingDegree = -1`. -/
theorem exists_mappingDegree_eq_one_and_neg_one (R : Type w) [CommRing R] [Nontrivial R] (m : ℕ) :
    let φ : ((TopCat.sphere.{w} (m + 1)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) (m + 1) : Type w) ≃ₗ[R] R :=
      TauCeti.singularCohomologyTopCatSphereEquiv R (ModuleCat.of R R) m
    (∃ h : ((TopCat.sphere.{w} (m + 1)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) (m + 1) : Type w) →ₗ[R]
        ((TopCat.sphere.{w} (m + 1)).singularCohomology
          (ModuleCat.of R R) R (ModuleCat.of R R) (m + 1) : Type w),
      mappingDegree φ φ h = 1 ∧ mappingDegree φ φ h ≠ 0) ∧
    (∃ h' : ((TopCat.sphere.{w} (m + 1)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) (m + 1) : Type w) →ₗ[R]
        ((TopCat.sphere.{w} (m + 1)).singularCohomology
          (ModuleCat.of R R) R (ModuleCat.of R R) (m + 1) : Type w),
      mappingDegree φ φ h' = -1) := by
  let φ : ((TopCat.sphere.{w} (m + 1)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) (m + 1) : Type w) ≃ₗ[R] R :=
    TauCeti.singularCohomologyTopCatSphereEquiv R (ModuleCat.of R R) m
  refine ⟨⟨LinearMap.id, mappingDegree_id φ, ?_⟩, ⟨-LinearMap.id, ?_⟩⟩
  · rw [mappingDegree_id]; exact one_ne_zero
  · rw [mappingDegree_neg, mappingDegree_id]

end LinearEquiv

end PaperLib

end

end
