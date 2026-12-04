module

public import PaperLib.KnotTheory.Slice.ConcordanceComplement
public import PaperLib.KnotTheory.Slice.RibbonConcordance
public import PaperLib.Meta.Megatheorem
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import TauCeti.KnotTheory.KnotGroup
public import TauCeti.KnotTheory.TorusKnot

import PaperLib.KnotTheory.Alexander.KnotComplement.Basic
import PaperLib.KnotTheory.FloerHomology.PropertyP.TrefoilGroup
import PaperLib.KnotTheory.Slice.RibbonSurjectivity
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Gordon's Fundamental-Group Lemma for Ribbon Concordances

This module formalizes **Gordon's fundamental-group theorem for ribbon concordances** (C. McA.
Gordon, *Ribbon concordance of knots in the 3-sphere*, Math. Ann. 257 (1981), 157–170, Lemma 3.1),
together with its combined `@[megatheorem_corollary]` and unconditional base-case and
hypothesis-sharpness witnesses proved under standard Lean axioms:

1. **Injectivity from the bottom knot** (`gordon_ribbonConcordance_pi1_injective`): for any smooth
   ribbon concordance `F : Concordance K₀ K₁` between knots in `S³`, the bottom boundary inclusion
   `F.complInclBottom : (S³ \ K₀) ↪ F.compl` induces an injective homomorphism on `π₁` (registered
   as a published external megatheorem pillar).
2. **Surjectivity from the top knot** (`gordon_ribbonConcordance_pi1_surjective`): for any smooth
   ribbon concordance `F : Concordance K₀ K₁` between knots in `S³`, the top boundary inclusion
   `F.complInclTop : (S³ \ K₁) ↪ F.compl` induces a surjective homomorphism on `π₁`, proved
   unconditionally under standard Lean axioms via `PaperLib.KnotTheory.Slice.RibbonSurjectivity`.
3. **Combined statement** (`gordon_ribbonConcordance_pi1`): packages both maps together as a
   `@[megatheorem_corollary]`.
4. **Base cases and sharpness under standard Lean axioms**:
   - Unconditional `π₁`-bijectivity for `Concordance.refl rightHandedTrefoil` (both bottom and top)
     and for any ambient diffeotopy concordance `Concordance.ofDiffeotopy` in `S³`.
   - Sharpness of the concordance-complement surjectivity direction: there is no surjective group
     homomorphism from `unknot.KnotGroup x₀` to `rightHandedTrefoil.KnotGroup x₁` (for any
     basepoints `x₀`, `x₁`), showing that a ribbon concordance cannot exist from
     `rightHandedTrefoil` to `unknot` unless the ambient complement is nontrivial, and separating
     abelian from non-abelian knot groups.
   - Sharpness of the concordance-complement injectivity hypothesis: dropping the knot-tube
     removal (mapping `S³ \ rightHandedTrefoil` into `S³` itself) destroys `π₁`-injectivity.

## Main declarations

In `PaperLib.KnotTheory.Slice`:
* `gordon_ribbonConcordance_pi1_injective` (`public megatheorem`).
* `gordon_ribbonConcordance_pi1_surjective` (`theorem`, proved unconditionally under standard Lean
  axioms).
* `gordon_ribbonConcordance_pi1` (`@[megatheorem_corollary]`).
* Unmarked base-case and sharpness theorems (proved under standard Lean axioms):
  `bijective_fundamentalGroup_map_complInclBottom_refl_rightHandedTrefoil`,
  `bijective_fundamentalGroup_map_complInclTop_refl_rightHandedTrefoil`,
  `bijective_fundamentalGroup_map_complInclBottom_ofDiffeotopy_sphere3`,
  `not_surjective_hom_knotGroup_unknot_to_rightHandedTrefoil`,
  `not_injective_fundamentalGroup_map_rightHandedTrefoil_incl_sphere`.
-/

public section

noncomputable section

open Metric Set Topology TauCeti TauCeti.SmoothEmbedding
open scoped ContDiff Manifold

namespace PaperLib.KnotTheory.Slice

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Gordon's Fundamental-Group Theorems (1981, Lemma 3.1) -/

/-- **Gordon's Ribbon Concordance Injectivity Theorem** (C. McA. Gordon, *Ribbon concordance of
knots in the 3-sphere*, Math. Ann. 257 (1981), 157–170, Lemma 3.1, together with residual
finiteness of classical knot groups, J. Hempel, 1987, and the Gerstenhaber–Rothaus theorem,
M. Gerstenhaber and O. S. Rothaus, Proc. Nat. Acad. Sci. USA 48 (1962), 1531–1533): for any
smooth ribbon concordance `F : Concordance K₀ K₁` between knots in `S³` and any basepoint
`z₀ ∈ S³ \ K₀(S¹)`, the bottom boundary inclusion `F.complInclBottom : S³ \ K₀(S¹) ↪ F.compl`
induces an injective homomorphism on fundamental groups. -/
public megatheorem gordon_ribbonConcordance_pi1_injective
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (F : Concordance K₀ K₁) (hF : F.IsRibbonConcordance)
    (z₀ : ↥((Set.range K₀)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    Function.Injective (FundamentalGroup.map F.complInclBottom z₀)

/-- **Gordon's Ribbon Concordance Surjectivity Theorem** (C. McA. Gordon, *Ribbon concordance of
knots in the 3-sphere*, Math. Ann. 257 (1981), 157–170, Lemma 3.1), proved unconditionally under
standard Lean axioms: for any smooth ribbon concordance `F : Concordance K₀ K₁` between knots in
`S³` and any basepoint `z₁ ∈ S³ \ K₁(S¹)`, the top boundary inclusion
`F.complInclTop : S³ \ K₁(S¹) ↪ F.compl` induces a surjective homomorphism on fundamental groups. -/
theorem gordon_ribbonConcordance_pi1_surjective
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (F : Concordance K₀ K₁) (hF : F.IsRibbonConcordance)
    (z₁ : ↥((Set.range K₁)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    Function.Surjective (FundamentalGroup.map F.complInclTop z₁) :=
  KnotTheory.Slice.surjective_fundamentalGroup_map_complInclTop_of_isRibbonConcordance F hF z₁

/-- Combined statement of Gordon's fundamental-group lemma for a smooth ribbon concordance in
`S³`: the bottom inclusion induces an injection on `π₁` and the top inclusion induces a
surjection on `π₁`. -/
@[megatheorem_corollary]
theorem gordon_ribbonConcordance_pi1
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (F : Concordance K₀ K₁) (hF : F.IsRibbonConcordance)
    (z₀ : ↥((Set.range K₀)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (z₁ : ↥((Set.range K₁)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    Function.Injective (FundamentalGroup.map F.complInclBottom z₀) ∧
      Function.Surjective (FundamentalGroup.map F.complInclTop z₁) :=
  ⟨gordon_ribbonConcordance_pi1_injective F hF z₀,
    gordon_ribbonConcordance_pi1_surjective F hF z₁⟩

/-! ### 2. Unconditional Base Cases and Sharpness Witnesses (Standard Lean Axioms) -/

/-- Unconditional base case: for the product ribbon concordance `Concordance.refl` on the
right-handed trefoil, the bottom boundary inclusion induces a bijection on `π₁`. -/
theorem bijective_fundamentalGroup_map_complInclBottom_refl_rightHandedTrefoil
    (z₀ : ↥((Set.range rightHandedTrefoil)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    Function.Bijective
      (FundamentalGroup.map (Concordance.refl rightHandedTrefoil).complInclBottom z₀) :=
  KnotTheory.Slice.bijective_fundamentalGroup_map_complInclBottom_refl rightHandedTrefoil z₀

/-- Unconditional base case: for the product ribbon concordance `Concordance.refl` on the
right-handed trefoil, the top boundary inclusion induces a bijection on `π₁`. -/
theorem bijective_fundamentalGroup_map_complInclTop_refl_rightHandedTrefoil
    (z₁ : ↥((Set.range rightHandedTrefoil)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    Function.Bijective
      (FundamentalGroup.map (Concordance.refl rightHandedTrefoil).complInclTop z₁) :=
  KnotTheory.Slice.bijective_fundamentalGroup_map_complInclTop_refl rightHandedTrefoil z₁

/-- Unconditional base case: for any ambient diffeotopy concordance in `S³`, the bottom boundary
inclusion induces a bijection on `π₁`. -/
theorem bijective_fundamentalGroup_map_complInclBottom_ofDiffeotopy_sphere3
    (Φ : Diffeotopy (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (z₀ : ↥((Set.range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    Function.Bijective
      (FundamentalGroup.map
        (Concordance.ofDiffeotopy (le_rfl : (∞ : ℕ∞ω) ≤ ∞) Φ K).complInclBottom z₀) :=
  KnotTheory.Slice.bijective_fundamentalGroup_map_complInclBottom_ofDiffeotopy le_rfl Φ K z₀

private theorem not_isMulCommutative_knotGroup_rightHandedTrefoil
    (x₁ : ↥((Set.range rightHandedTrefoil)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    ¬ IsMulCommutative (rightHandedTrefoil.KnotGroup x₁) := by
  intro hcomm1
  obtain ⟨x, hx⟩ := exists_not_isMulCommutative_knotGroup_rightHandedTrefoil
  have : PathConnectedSpace
      ↥((Set.range rightHandedTrefoil)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    open PaperLib.KnotTheory.Alexander.KnotComplement in
    SmoothCircleEmbedding.pathConnectedSpace_compl_range rightHandedTrefoil
  obtain ⟨γ⟩ := PathConnectedSpace.joined x x₁
  let e : rightHandedTrefoil.KnotGroup x ≃* rightHandedTrefoil.KnotGroup x₁ :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath γ
  exact hx ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, hcomm1.is_comm.comm])⟩⟩

/-- Sharpness witness: there is no surjective group homomorphism from the knot group of `unknot`
to the knot group of `rightHandedTrefoil` (for any basepoints), because the unknot group is
abelian while the trefoil knot group is non-abelian. -/
theorem not_surjective_hom_knotGroup_unknot_to_rightHandedTrefoil
    (x₀ : ↥((Set.range unknot)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (x₁ : ↥((Set.range rightHandedTrefoil)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (φ : unknot.KnotGroup x₀ →* rightHandedTrefoil.KnotGroup x₁) :
    ¬ Function.Surjective φ := by
  intro hsurj
  have hcomm0 : IsMulCommutative (unknot.KnotGroup x₀) := by
    suffices ∀ (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        K = SmoothCircleEmbedding.greatCircle complexToEuclideanFour →
        ∀ y : ↥((Set.range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
          IsMulCommutative (K.KnotGroup y) from
      this unknot unknot_eq_greatCircle x₀
    rintro K rfl y
    exact SmoothCircleEmbedding.isMulCommutative_knotGroup_greatCircle complexToEuclideanFour y
  exact not_isMulCommutative_knotGroup_rightHandedTrefoil x₁ hsurj.isMulCommutative

/-- Sharpness witness: dropping the concordance-complement hypothesis (mapping the trefoil
complement into the ambient `S³` itself) destroys `π₁`-injectivity, because `S³` is simply
connected while the trefoil knot group is non-abelian. -/
theorem not_injective_fundamentalGroup_map_rightHandedTrefoil_incl_sphere
    (x₁ : ↥((Set.range rightHandedTrefoil)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    ¬ Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥((Set.range rightHandedTrefoil)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x₁) := by
  intro hinj
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by decide)
  have hcomm1 : IsMulCommutative (rightHandedTrefoil.KnotGroup x₁) :=
    ⟨⟨fun a b ↦ hinj (Subsingleton.elim _ _)⟩⟩
  exact not_isMulCommutative_knotGroup_rightHandedTrefoil x₁ hcomm1

end PaperLib.KnotTheory.Slice

end
