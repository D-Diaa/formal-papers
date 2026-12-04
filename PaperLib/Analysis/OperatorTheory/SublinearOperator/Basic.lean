module

public import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity
public import PaperLib.Analysis.Subadditive.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

/-!
# Sublinear Operators, Operator Norms, and Automatic Lipschitz Continuity on Banach Lattices

This module develops the algebraic, order-theoretic, and metric theory of vector-valued positively
homogeneous maps and sublinear operators between real vector spaces, lattice-ordered abelian
groups, normed Riesz spaces, and Banach lattices:

1. **Solid supremum norm on `C(X, β)`**: for a compact topological space `X` and a normed
   topological lattice `β` with `HasSolidNorm β`, `C(X, β)` inherits `HasSolidNorm C(X, β)`.
2. **Positively homogeneous and sublinear operator calculus**:
   `PaperLib.Subadditive.IsPosHomogeneousMap` and `PaperLib.Subadditive.IsSublinearMap`, bridging
   scalar functionals to `Subadditive.IsSublinear`, origin vanishing, symmetric lower bounds, sign
   preservation under monotonicity, equivalence of monotonicity and positivity for `ℝ`-linear maps,
   convex-cone and vector-lattice closure laws, the two-sided difference sandwich, and the Riesz
   modulus inequality `|T x - T y| ≤ T |x - y|`.
3. **Sublinear operator norm and `2 ‖T‖`-Lipschitz regularity**: unit-ball operator norm
   `PaperLib.Subadditive.opNorm`, boundedness from continuity at `0`, homogeneous linear bounds,
   the infimum–supremum norm duality identity, and global `2 * opNorm T`-Lipschitz continuity for
   continuous sublinear operators into normed Riesz spaces.
4. **Krein–Abramovich–Aliprantis automatic Lipschitz continuity**: every sublinear monotone
   operator from a real Banach lattice into a real normed Riesz space (without completeness of the
   codomain or any a priori continuity assumption) is automatically bounded on the closed unit ball
   and globally `opNorm T`-Lipschitz continuous.
5. **Separation and completeness-sharpness benchmarks**: planar coordinate maximum (sublinear and
   monotone yet nonlinear), planar supremum norm (continuous and sublinear yet non-monotone), and
   `Finsupp.coordWeightPositiveLinearMap` on the incomplete normed Riesz space
   `WithLp ⊤ (ℕ →₀ ℝ)` (sublinear and monotone yet unbounded on the unit ball and non-Lipschitz).

## Main declarations

- `PaperLib.ContinuousMap.instHasSolidNorm`: solid supremum norm on `C(X, β)` for compact `X`.
- `PaperLib.Subadditive.IsPosHomogeneousMap`, `PaperLib.Subadditive.IsSublinearMap`,
  `PaperLib.Subadditive.isSublinearMap_real_iff`,
  `PaperLib.Subadditive.linearMap_monotone_iff_apply_nonneg`:
  positively homogeneous and sublinear operator predicates and scalar/linear bridges.
- `PaperLib.Subadditive.sup`, `PaperLib.Subadditive.IsPosHomogeneousMap.sup`,
  `PaperLib.Subadditive.IsSublinearMap.sup`,
  `PaperLib.Subadditive.IsSublinearMap.comp_of_monotone`: vector-lattice join and monotone
  composition closure.
- `PaperLib.Subadditive.sub_le_apply_sub`, `PaperLib.Subadditive.neg_apply_sub_le_sub`,
  `PaperLib.Subadditive.abs_sub_le_apply_abs_sub`,
  `PaperLib.Subadditive.IsSublinearMap.abs_sub_le_apply_abs_sub`,
  `PaperLib.Subadditive.IsSublinearMap.abs_apply_le_apply_abs`: difference sandwich and Riesz
  modulus inequalities.
- `PaperLib.Subadditive.opNorm`,
  `PaperLib.Subadditive.IsPosHomogeneousMap.bddAbove_image_closedBall_of_continuousAt_zero`,
  `PaperLib.Subadditive.IsPosHomogeneousMap.norm_apply_le_opNorm_mul_norm`,
  `PaperLib.Subadditive.IsPosHomogeneousMap.sInf_pos_bound_eq_opNorm`,
  `PaperLib.Subadditive.IsSublinearMap.norm_sub_le_two_mul_opNorm_mul_norm_sub`,
  `PaperLib.Subadditive.IsSublinearMap.lipschitzWith_two_mul_opNorm`: sublinear operator norm,
  duality, and `2 * opNorm T`-Lipschitz regularity.
- `PaperLib.Subadditive.IsSublinearMap.bddAbove_image_closedBall_of_monotone`,
  `PaperLib.Subadditive.IsSublinearMap.norm_sub_le_opNorm_mul_norm_sub`,
  `PaperLib.Subadditive.IsSublinearMap.lipschitzWith_opNorm_of_monotone`,
  `PaperLib.Subadditive.IsSublinearMap.continuous_of_monotone`: Krein–Abramovich–Aliprantis
  automatic boundedness and sharp `opNorm T`-Lipschitz continuity on Banach lattices.
- `PaperLib.Subadditive.isSublinearMap_planar_max`,
  `PaperLib.Subadditive.not_exists_linearMap_planar_max`,
  `PaperLib.Subadditive.not_monotone_planar_norm`,
  `PaperLib.Subadditive.not_bddAbove_image_closedBall_coordWeightPositiveLinearMap`,
  `PaperLib.Subadditive.not_lipschitzWith_coordWeightPositiveLinearMap`: planar and `c_{00}(ℕ, ℝ)`
  separation and sharpness witnesses.
-/

public section

open Filter Set
open scoped ENNReal Finsupp NNReal Topology

namespace PaperLib

/-! ### 1. Solid supremum norm on `C(X, β)` -/

namespace ContinuousMap
open _root_.ContinuousMap

/-- On a compact topological space `X`, the supremum norm on `C(X, β)` is solid whenever `β` is a
normed topological lattice with a solid norm. -/
instance instHasSolidNorm {X β : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup β] [Lattice β] [TopologicalLattice β] [HasSolidNorm β] :
    HasSolidNorm C(X, β) where
  solid {f g} hfg :=
    (norm_le f (norm_nonneg g)).mpr fun x ↦
      (HasSolidNorm.solid (by simpa only [abs_apply] using le_def.mp hfg x)).trans
        (norm_coe_le_norm g x)

end ContinuousMap

namespace Subadditive
open _root_.Subadditive (IsSublinear isSublinear_iff isSublinear_norm)

/-! ### 2. Positively homogeneous maps and sublinear operators -/

section Defs

/-- A map `T : E → F` between types with real scalar actions is positively homogeneous (of degree
`1`) if `T (c • x) = c • T x` for all `0 ≤ c` and `x : E`. -/
@[expose] def IsPosHomogeneousMap {E F : Type*} [SMul ℝ E] [SMul ℝ F] (T : E → F) : Prop :=
  ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ x : E, T (c • x) = c • T x

/-- Definitional equality expanding `PaperLib.Subadditive.IsPosHomogeneousMap`. -/
theorem isPosHomogeneousMap_def {E F : Type*} [SMul ℝ E] [SMul ℝ F] (T : E → F) :
    IsPosHomogeneousMap T = (∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ x : E, T (c • x) = c • T x) := rfl

/-- Unfolding equivalence for `PaperLib.Subadditive.IsPosHomogeneousMap`. -/
@[grind =]
theorem isPosHomogeneousMap_iff {E F : Type*} [SMul ℝ E] [SMul ℝ F] {T : E → F} :
    IsPosHomogeneousMap T ↔ ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ x : E, T (c • x) = c • T x := Iff.rfl

/-- Positive homogeneity evaluation `T (c • x) = c • T x` for `0 ≤ c`. -/
theorem IsPosHomogeneousMap.map_smul_of_nonneg {E F : Type*} [SMul ℝ E] [SMul ℝ F] {T : E → F}
    (hT : IsPosHomogeneousMap T) {c : ℝ} (hc : 0 ≤ c) (x : E) : T (c • x) = c • T x :=
  hT hc x

/-- A map `T : E → F` is a sublinear operator if it is subadditive (`T (x + y) ≤ T x + T y`) and
positively homogeneous (`T (c • x) = c • T x` for `0 ≤ c`). -/
@[expose] def IsSublinearMap {E F : Type*} [Add E] [SMul ℝ E] [Add F] [LE F] [SMul ℝ F]
    (T : E → F) : Prop :=
  Subadditive T ∧ IsPosHomogeneousMap T

/-- Definitional equality expanding `PaperLib.Subadditive.IsSublinearMap`. -/
theorem isSublinearMap_def {E F : Type*} [Add E] [SMul ℝ E] [Add F] [LE F] [SMul ℝ F]
    (T : E → F) : IsSublinearMap T = (Subadditive T ∧ IsPosHomogeneousMap T) := rfl

/-- Unfolding equivalence for `PaperLib.Subadditive.IsSublinearMap`. -/
@[simp, grind =]
theorem isSublinearMap_iff {E F : Type*} [Add E] [SMul ℝ E] [Add F] [LE F] [SMul ℝ F]
    {T : E → F} : IsSublinearMap T ↔ Subadditive T ∧ IsPosHomogeneousMap T := Iff.rfl

/-- Subadditivity projection for `PaperLib.Subadditive.IsSublinearMap`. -/
theorem IsSublinearMap.subadditive {E F : Type*} [Add E] [SMul ℝ E] [Add F] [LE F] [SMul ℝ F]
    {T : E → F} (hT : IsSublinearMap T) : Subadditive T := hT.1

/-- Positive-homogeneity projection for `PaperLib.Subadditive.IsSublinearMap`. -/
theorem IsSublinearMap.isPosHomogeneousMap {E F : Type*} [Add E] [SMul ℝ E] [Add F] [LE F]
    [SMul ℝ F] {T : E → F} (hT : IsSublinearMap T) : IsPosHomogeneousMap T := hT.2

/-- Nonnegative scalar homogeneity `T (c • x) = c • T x` for a sublinear operator `T`. -/
theorem IsSublinearMap.map_smul_of_nonneg {E F : Type*} [Add E] [SMul ℝ E] [Add F] [LE F]
    [SMul ℝ F] {T : E → F} (hT : IsSublinearMap T) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    T (c • x) = c • T x := hT.2 hc x

/-- For real-valued functionals on an `ℝ`-module `E`, `PaperLib.Subadditive.IsSublinearMap` is
equivalent to `Subadditive.IsSublinear`. -/
theorem isSublinearMap_real_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {g : E → ℝ} :
    IsSublinearMap g ↔ IsSublinear g := by
  simp only [isSublinearMap_iff, isPosHomogeneousMap_iff, isSublinear_iff, smul_eq_mul]
  exact and_congr_right' ⟨fun h c x hc ↦ h hc x, fun h _ hc x ↦ h _ x hc⟩

end Defs

/-! ### 3. Origin vanishing, monotonicity, closure, and Riesz modulus inequalities -/

section OrderCalculus

/-- Every positively homogeneous map between spaces with `SMulWithZero ℝ` maps `0` to `0`. -/
theorem IsPosHomogeneousMap.map_zero {E F : Type*} [Zero E] [SMulWithZero ℝ E] [Zero F]
    [SMulWithZero ℝ F] {T : E → F} (hT : IsPosHomogeneousMap T) : T 0 = 0 := by
  simpa only [zero_smul] using hT le_rfl (0 : E)

/-- Every sublinear operator between real modules (or `SMulWithZero ℝ` additive spaces) maps `0` to
`0`. -/
theorem IsSublinearMap.map_zero {E F : Type*} [AddZeroClass E] [SMulWithZero ℝ E]
    [AddZeroClass F] [LE F] [SMulWithZero ℝ F] {T : E → F} (hT : IsSublinearMap T) : T 0 = 0 :=
  hT.isPosHomogeneousMap.map_zero

/-- Every sublinear operator `T : E → F` into a preordered additive commutative group satisfies
`-T (-x) ≤ T x`. -/
theorem IsSublinearMap.neg_apply_neg_le {E F : Type*} [AddGroup E] [SMulWithZero ℝ E]
    [AddCommGroup F] [Preorder F] [IsOrderedAddMonoid F] [SMulWithZero ℝ F] {T : E → F}
    (hT : IsSublinearMap T) (x : E) : -T (-x) ≤ T x := by
  refine neg_le_iff_add_nonneg'.mpr ?_
  calc (0 : F) = T 0 := hT.map_zero.symm
    _ = T (-x + x) := by rw [neg_add_cancel]
    _ ≤ T (-x) + T x := hT.subadditive (-x) x

/-- A positively homogeneous monotone map sends nonnegative elements to nonnegative elements. -/
theorem IsPosHomogeneousMap.apply_nonneg {E F : Type*} [Zero E] [Preorder E] [SMulWithZero ℝ E]
    [Zero F] [Preorder F] [SMulWithZero ℝ F] {T : E → F} (hT : IsPosHomogeneousMap T)
    (hm : Monotone T) {x : E} (hx : 0 ≤ x) : 0 ≤ T x :=
  hT.map_zero ▸ hm hx

/-- A positively homogeneous monotone map sends nonpositive elements to nonpositive elements. -/
theorem IsPosHomogeneousMap.apply_nonpos {E F : Type*} [Zero E] [Preorder E] [SMulWithZero ℝ E]
    [Zero F] [Preorder F] [SMulWithZero ℝ F] {T : E → F} (hT : IsPosHomogeneousMap T)
    (hm : Monotone T) {x : E} (hx : x ≤ 0) : T x ≤ 0 :=
  hT.map_zero ▸ hm hx

/-- A sublinear monotone operator sends nonnegative elements to nonnegative elements. -/
theorem IsSublinearMap.apply_nonneg {E F : Type*} [AddZeroClass E] [Preorder E] [SMulWithZero ℝ E]
    [AddZeroClass F] [Preorder F] [SMulWithZero ℝ F] {T : E → F} (hT : IsSublinearMap T)
    (hm : Monotone T) {x : E} (hx : 0 ≤ x) : 0 ≤ T x :=
  hT.isPosHomogeneousMap.apply_nonneg hm hx

/-- A sublinear monotone operator sends nonpositive elements to nonpositive elements. -/
theorem IsSublinearMap.apply_nonpos {E F : Type*} [AddZeroClass E] [Preorder E] [SMulWithZero ℝ E]
    [AddZeroClass F] [Preorder F] [SMulWithZero ℝ F] {T : E → F} (hT : IsSublinearMap T)
    (hm : Monotone T) {x : E} (hx : x ≤ 0) : T x ≤ 0 :=
  hT.isPosHomogeneousMap.apply_nonpos hm hx

/-- For an `ℝ`-linear map `L : E →ₗ[ℝ] F` between partially ordered real modules, monotonicity is
equivalent to positivity (`0 ≤ x → 0 ≤ L x`). -/
theorem linearMap_monotone_iff_apply_nonneg {E F : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F]
    [Module ℝ F] (L : E →ₗ[ℝ] F) : Monotone L ↔ ∀ x : E, 0 ≤ x → 0 ≤ L x :=
  ⟨fun hm _ hx ↦ L.map_zero ▸ hm hx,
    fun hpos x y hxy ↦ sub_nonneg.mp (L.map_sub y x ▸ hpos (y - x) (sub_nonneg.mpr hxy))⟩

end OrderCalculus

section Closure

private lemma smul_sup_of_nonneg {F : Type*} [AddCommMonoid F] [Lattice F] [Module ℝ F]
    [PosSMulMono ℝ F] {c : ℝ} (hc : 0 ≤ c) (u v : F) : c • (u ⊔ v) = (c • u) ⊔ (c • v) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · have hge : ∀ {a : ℝ}, 0 ≤ a → ∀ x y : F, (a • x) ⊔ (a • y) ≤ a • (x ⊔ y) :=
      fun ha x y ↦ sup_le (smul_le_smul_of_nonneg_left le_sup_left ha)
        (smul_le_smul_of_nonneg_left le_sup_right ha)
    refine le_antisymm ?_ (hge hc u v)
    have hinv := hge (inv_nonneg.mpr hc) (c • u) (c • v)
    rw [inv_smul_smul₀ hcpos.ne', inv_smul_smul₀ hcpos.ne'] at hinv
    simpa only [smul_inv_smul₀ hcpos.ne'] using smul_le_smul_of_nonneg_left hinv hc

/-- Pointwise binary supremum of two subadditive maps into a lattice-ordered commutative semigroup
with monotone addition is subadditive. -/
protected theorem sup {α β : Type*} [Add α] [AddCommSemigroup β] [SemilatticeSup β]
    [AddLeftMono β] {u v : α → β} (hu : Subadditive u) (hv : Subadditive v) :
    Subadditive (u ⊔ v) := fun m n ↦
  sup_le ((hu m n).trans (add_le_add le_sup_left le_sup_left))
    ((hv m n).trans (add_le_add le_sup_right le_sup_right))

/-- The identity map on a type with a real scalar action is positively homogeneous. -/
theorem IsPosHomogeneousMap.id {E : Type*} [SMul ℝ E] : IsPosHomogeneousMap (id : E → E) :=
  fun _ _ _ ↦ rfl

/-- The identically zero map is positively homogeneous. -/
theorem IsPosHomogeneousMap.zero {E F : Type*} [SMul ℝ E] [Zero F] [SMulZeroClass ℝ F] :
    IsPosHomogeneousMap (0 : E → F) :=
  fun _ _ _ ↦ (smul_zero _).symm

/-- Pointwise sum of two positively homogeneous maps is positively homogeneous. -/
theorem IsPosHomogeneousMap.add {E F : Type*} [SMul ℝ E] [AddZeroClass F] [DistribSMul ℝ F]
    {T₁ T₂ : E → F} (h₁ : IsPosHomogeneousMap T₁) (h₂ : IsPosHomogeneousMap T₂) :
    IsPosHomogeneousMap (T₁ + T₂) := fun c hc x ↦ by
  simp only [Pi.add_apply, h₁ hc x, h₂ hc x, smul_add]

/-- Any real scalar multiple of a positively homogeneous map into a real `MulAction` is positively
homogeneous. -/
theorem IsPosHomogeneousMap.smul {E F : Type*} [SMul ℝ E] [MulAction ℝ F] {T : E → F}
    (hT : IsPosHomogeneousMap T) (a : ℝ) : IsPosHomogeneousMap (a • T) := fun c hc x ↦ by
  simp only [Pi.smul_apply, hT hc x, smul_comm a c]

/-- Nonnegative scalar multiple of a positively homogeneous map on a real `MulAction` is positively
homogeneous. -/
theorem IsPosHomogeneousMap.smul_of_nonneg {E F : Type*} [MulAction ℝ E] [SMul ℝ F] {T : E → F}
    (hT : IsPosHomogeneousMap T) {a : ℝ} (ha : 0 ≤ a) : IsPosHomogeneousMap (a • T) :=
  fun c hc x ↦ by
    dsimp only [Pi.smul_apply]
    rw [← hT ha (c • x), smul_comm a c x, hT hc (a • x), hT ha x]

/-- Composition of positively homogeneous maps is positively homogeneous. -/
theorem IsPosHomogeneousMap.comp {E F G : Type*} [SMul ℝ E] [SMul ℝ F] [SMul ℝ G]
    {S : F → G} {T : E → F} (hS : IsPosHomogeneousMap S) (hT : IsPosHomogeneousMap T) :
    IsPosHomogeneousMap (S ∘ T) := fun c hc x ↦ by
  dsimp only [Function.comp_apply]
  rw [hT hc x, hS hc (T x)]

/-- Pointwise binary supremum of two positively homogeneous maps into a real vector lattice is
positively homogeneous. -/
theorem IsPosHomogeneousMap.sup {E F : Type*} [SMul ℝ E] [AddCommMonoid F] [Lattice F]
    [Module ℝ F] [PosSMulMono ℝ F] {T₁ T₂ : E → F} (h₁ : IsPosHomogeneousMap T₁)
    (h₂ : IsPosHomogeneousMap T₂) : IsPosHomogeneousMap (T₁ ⊔ T₂) := fun c hc x ↦ by
  simp only [Pi.sup_apply, h₁ hc x, h₂ hc x, smul_sup_of_nonneg hc]

/-- Every `ℝ`-linear map is positively homogeneous. -/
theorem IsPosHomogeneousMap.of_linearMap {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (L : E →ₗ[ℝ] F) : IsPosHomogeneousMap L :=
  fun c _ x ↦ L.map_smul c x

/-- The identity map on a preordered space with a real scalar action is sublinear. -/
theorem IsSublinearMap.id {E : Type*} [Add E] [Preorder E] [SMul ℝ E] :
    IsSublinearMap (id : E → E) :=
  ⟨fun _ _ ↦ le_rfl, IsPosHomogeneousMap.id⟩

/-- The identically zero map is sublinear. -/
theorem IsSublinearMap.zero {E F : Type*} [Add E] [SMul ℝ E] [AddZeroClass F] [Preorder F]
    [SMulZeroClass ℝ F] : IsSublinearMap (0 : E → F) :=
  ⟨_root_.Subadditive.zero, IsPosHomogeneousMap.zero⟩

/-- Pointwise sum of two sublinear operators is sublinear. -/
theorem IsSublinearMap.add {E F : Type*} [Add E] [SMul ℝ E] [AddCommMonoid F] [Preorder F]
    [AddLeftMono F] [DistribSMul ℝ F] {T₁ T₂ : E → F} (h₁ : IsSublinearMap T₁)
    (h₂ : IsSublinearMap T₂) : IsSublinearMap (T₁ + T₂) :=
  ⟨h₁.subadditive.add h₂.subadditive, h₁.isPosHomogeneousMap.add h₂.isPosHomogeneousMap⟩

/-- Nonnegative real scalar multiple of a sublinear operator is sublinear. -/
theorem IsSublinearMap.smul_of_nonneg {E F : Type*} [Add E] [SMul ℝ E] [AddCommMonoid F]
    [Preorder F] [Module ℝ F] [PosSMulMono ℝ F] {T : E → F} (hT : IsSublinearMap T) {a : ℝ}
    (ha : 0 ≤ a) : IsSublinearMap (a • T) :=
  ⟨hT.subadditive.smul_of_nonneg ha, hT.isPosHomogeneousMap.smul a⟩

/-- Composition `S ∘ T` of sublinear operators is sublinear whenever the outer operator `S` is
monotone. -/
theorem IsSublinearMap.comp_of_monotone {E F G : Type*} [Add E] [SMul ℝ E] [Add F] [Preorder F]
    [SMul ℝ F] [Add G] [Preorder G] [SMul ℝ G] {S : F → G} {T : E → F} (hS : IsSublinearMap S)
    (hm : Monotone S) (hT : IsSublinearMap T) : IsSublinearMap (S ∘ T) :=
  ⟨fun x y ↦ (hm (hT.subadditive x y)).trans (hS.subadditive (T x) (T y)),
    hS.isPosHomogeneousMap.comp hT.isPosHomogeneousMap⟩

/-- Pointwise binary supremum of two sublinear operators into a real vector lattice is sublinear. -/
theorem IsSublinearMap.sup {E F : Type*} [Add E] [SMul ℝ E] [AddCommMonoid F] [Lattice F]
    [AddLeftMono F] [Module ℝ F] [PosSMulMono ℝ F] {T₁ T₂ : E → F} (h₁ : IsSublinearMap T₁)
    (h₂ : IsSublinearMap T₂) : IsSublinearMap (T₁ ⊔ T₂) :=
  ⟨Subadditive.sup h₁.subadditive h₂.subadditive,
    h₁.isPosHomogeneousMap.sup h₂.isPosHomogeneousMap⟩

/-- Every `ℝ`-linear map into a preordered real module is sublinear. -/
theorem IsSublinearMap.of_linearMap {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Preorder F] [Module ℝ F] (L : E →ₗ[ℝ] F) : IsSublinearMap L :=
  ⟨fun x y ↦ (L.map_add x y).le, IsPosHomogeneousMap.of_linearMap L⟩

end Closure

section DifferenceAndModulus

/-- Upper difference inequality `T x - T y ≤ T (x - y)` for a subadditive map between additive
commutative groups (with `F` ordered). -/
theorem sub_le_apply_sub {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Preorder F]
    [IsOrderedAddMonoid F] {T : E → F} (hT : Subadditive T) (x y : E) :
    T x - T y ≤ T (x - y) :=
  sub_le_iff_le_add.mpr (by simpa only [sub_add_cancel] using hT (x - y) y)

/-- Lower difference inequality `-T (y - x) ≤ T x - T y` for a subadditive map between additive
commutative groups (with `F` ordered). -/
theorem neg_apply_sub_le_sub {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Preorder F]
    [IsOrderedAddMonoid F] {T : E → F} (hT : Subadditive T) (x y : E) :
    -T (y - x) ≤ T x - T y := by
  calc -T (y - x) = -T (y - x) + (T y - T x) + (T x - T y) := by abel
    _ ≤ -T (y - x) + T (y - x) + (T x - T y) :=
        add_le_add_left (add_le_add_right (sub_le_apply_sub hT y x) _) _
    _ = T x - T y := by abel

/-- **Riesz modulus inequality**: for a subadditive monotone map `T : E → F` between
lattice-ordered abelian groups, `|T x - T y| ≤ T |x - y|`. -/
theorem abs_sub_le_apply_abs_sub {E F : Type*} [AddCommGroup E] [Lattice E] [AddCommGroup F]
    [Lattice F] [IsOrderedAddMonoid F] {T : E → F} (hT : Subadditive T) (hm : Monotone T)
    (x y : E) : |T x - T y| ≤ T |x - y| := by
  refine sup_le ((sub_le_apply_sub hT x y).trans (hm (le_abs_self (x - y)))) ?_
  rw [neg_sub]
  exact (sub_le_apply_sub hT y x).trans (hm (neg_sub x y ▸ neg_le_abs (x - y)))

/-- Pointwise modulus bound `|T x| ≤ T |x|` for a subadditive monotone map satisfying `T 0 = 0`. -/
theorem abs_apply_le_apply_abs_of_map_zero {E F : Type*} [AddCommGroup E] [Lattice E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] {T : E → F} (hT : Subadditive T)
    (hm : Monotone T) (h0 : T 0 = 0) (x : E) : |T x| ≤ T |x| := by
  simpa only [h0, sub_zero] using abs_sub_le_apply_abs_sub hT hm x 0

/-- **Riesz modulus inequality** for sublinear monotone operators: `|T x - T y| ≤ T |x - y|`. -/
theorem IsSublinearMap.abs_sub_le_apply_abs_sub {E F : Type*} [AddCommGroup E] [Lattice E]
    [SMul ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [SMul ℝ F] {T : E → F}
    (hT : IsSublinearMap T) (hm : Monotone T) (x y : E) : |T x - T y| ≤ T |x - y| :=
  Subadditive.abs_sub_le_apply_abs_sub hT.subadditive hm x y

/-- Pointwise modulus bound `|T x| ≤ T |x|` for a sublinear monotone operator. -/
theorem IsSublinearMap.abs_apply_le_apply_abs {E F : Type*} [AddCommGroup E] [Lattice E]
    [SMulWithZero ℝ E] [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [SMulWithZero ℝ F]
    {T : E → F} (hT : IsSublinearMap T) (hm : Monotone T) (x : E) : |T x| ≤ T |x| :=
  abs_apply_le_apply_abs_of_map_zero hT.subadditive hm hT.map_zero x

end DifferenceAndModulus

/-! ### 4. Sublinear operator norm, norm duality, and `2 ‖T‖`-Lipschitz continuity -/

section OpNormBasic

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- The sublinear operator norm `sup {‖T x‖ : ‖x‖ ≤ 1}` on the closed unit ball of `E`. -/
@[expose] noncomputable def opNorm (T : E → F) : ℝ :=
  sSup ((fun x : E ↦ ‖T x‖) '' Metric.closedBall 0 1)

/-- Definitional unfolding of `PaperLib.Subadditive.opNorm`. -/
theorem opNorm_def (T : E → F) :
    opNorm T = sSup ((fun x : E ↦ ‖T x‖) '' Metric.closedBall 0 1) := rfl

/-- The image of the closed unit ball under `x ↦ ‖T x‖` is nonempty. -/
theorem nonempty_image_closedBall_norm (T : E → F) :
    ((fun x : E ↦ ‖T x‖) '' Metric.closedBall 0 1).Nonempty :=
  ⟨‖T 0‖, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩

/-- The sublinear operator norm `opNorm T` is always nonnegative. -/
theorem opNorm_nonneg (T : E → F) : 0 ≤ opNorm T :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg (T x))

/-- The sublinear operator norm of the zero map is `0`. -/
@[simp, grind =]
theorem opNorm_zero : opNorm (0 : E → F) = 0 := by
  have hset : ((fun x : E ↦ ‖(0 : E → F) x‖) '' Metric.closedBall 0 1) = {0} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, -, rfl⟩; simp
    · rintro _ rfl; exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
  rw [opNorm_def, hset, csSup_singleton]

/-- Upper bound criterion for `opNorm T`: if `‖T x‖ ≤ C` for all `x : E` with `‖x‖ ≤ 1`, then
`opNorm T ≤ C`. -/
theorem opNorm_le_of_forall_norm_le {T : E → F} {C : ℝ}
    (h : ∀ x : E, ‖x‖ ≤ 1 → ‖T x‖ ≤ C) : opNorm T ≤ C :=
  csSup_le (nonempty_image_closedBall_norm T)
    (by rintro _ ⟨x, hx, rfl⟩; exact h x (mem_closedBall_zero_iff.mp hx))

/-- For any `x` with `‖x‖ ≤ 1`, `‖T x‖ ≤ opNorm T` provided `x ↦ ‖T x‖` is bounded above on the
closed unit ball. -/
theorem le_opNorm_of_norm_le_one {T : E → F}
    (hb : BddAbove ((fun x : E ↦ ‖T x‖) '' Metric.closedBall 0 1)) {x : E} (hx : ‖x‖ ≤ 1) :
    ‖T x‖ ≤ opNorm T :=
  le_csSup hb ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩

end OpNormBasic

section PosHomogeneousOpNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- If a positively homogeneous map `T : E → F` from a real normed space into a real seminormed
space is continuous at `0`, then `x ↦ ‖T x‖` is bounded above on the closed unit ball. -/
theorem IsPosHomogeneousMap.bddAbove_image_closedBall_of_continuousAt_zero {T : E → F}
    (hT : IsPosHomogeneousMap T) (hc : ContinuousAt T 0) :
    BddAbove ((fun x : E ↦ ‖T x‖) '' Metric.closedBall 0 1) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  have hr : 0 < δ / 2 := half_pos hδ
  refine ⟨(δ / 2)⁻¹, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hrx_lt : dist ((δ / 2) • x) 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    calc (δ / 2) * ‖x‖ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left hx1 hr.le
      _ < δ := by linarith
  have hTrx : ‖T ((δ / 2) • x)‖ < 1 := by
    simpa only [hT.map_zero, dist_zero_right] using hball hrx_lt
  rw [hT hr.le x, norm_smul, Real.norm_of_nonneg hr.le] at hTrx
  calc ‖T x‖ = (δ / 2)⁻¹ * (δ / 2 * ‖T x‖) := by rw [inv_mul_cancel_left₀ hr.ne']
    _ ≤ (δ / 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hTrx.le (inv_nonneg.mpr hr.le)
    _ = (δ / 2)⁻¹ := mul_one _

/-- Every continuous positively homogeneous map from a real normed space into a real seminormed
space is bounded in norm on the closed unit ball. -/
theorem IsPosHomogeneousMap.bddAbove_image_closedBall_of_continuous {T : E → F}
    (hT : IsPosHomogeneousMap T) (hc : Continuous T) :
    BddAbove ((fun x : E ↦ ‖T x‖) '' Metric.closedBall 0 1) :=
  hT.bddAbove_image_closedBall_of_continuousAt_zero hc.continuousAt

/-- Homogeneous operator-norm bound `‖T x‖ ≤ opNorm T * ‖x‖` for a positively homogeneous map
bounded on the closed unit ball. -/
theorem IsPosHomogeneousMap.norm_apply_le_opNorm_mul_norm {T : E → F}
    (hT : IsPosHomogeneousMap T)
    (hb : BddAbove ((fun x : E ↦ ‖T x‖) '' Metric.closedBall 0 1)) (x : E) :
    ‖T x‖ ≤ opNorm T * ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, hT.map_zero, norm_zero, mul_zero, le_rfl]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu1 : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
    have hTu : ‖T (‖x‖⁻¹ • x)‖ ≤ opNorm T := le_opNorm_of_norm_le_one hb hu1
    rw [hT (inv_nonneg.mpr hxpos.le) x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
      inv_mul_le_iff₀ hxpos, mul_comm] at hTu
    exact hTu

/-- Homogeneous operator-norm bound `‖T x‖ ≤ opNorm T * ‖x‖` for a positively homogeneous map
continuous at `0`. -/
theorem IsPosHomogeneousMap.norm_apply_le_opNorm_mul_norm_of_continuousAt_zero {T : E → F}
    (hT : IsPosHomogeneousMap T) (hc : ContinuousAt T 0) (x : E) :
    ‖T x‖ ≤ opNorm T * ‖x‖ :=
  hT.norm_apply_le_opNorm_mul_norm (hT.bddAbove_image_closedBall_of_continuousAt_zero hc) x

/-- Homogeneous operator-norm bound `‖T x‖ ≤ opNorm T * ‖x‖` for a continuous positively
homogeneous map. -/
theorem IsPosHomogeneousMap.norm_apply_le_opNorm_mul_norm_of_continuous {T : E → F}
    (hT : IsPosHomogeneousMap T) (hc : Continuous T) (x : E) :
    ‖T x‖ ≤ opNorm T * ‖x‖ :=
  hT.norm_apply_le_opNorm_mul_norm (hT.bddAbove_image_closedBall_of_continuous hc) x

/-- **Infimum–supremum norm duality** for positively homogeneous operators: when `x ↦ ‖T x‖` is
bounded above on the closed unit ball, the infimum of all positive linear bounds `c > 0` equals
`opNorm T`. -/
theorem IsPosHomogeneousMap.sInf_pos_bound_eq_opNorm {T : E → F}
    (hT : IsPosHomogeneousMap T)
    (hb : BddAbove ((fun x : E ↦ ‖T x‖) '' Metric.closedBall 0 1)) :
    sInf {c : ℝ | 0 < c ∧ ∀ x : E, ‖T x‖ ≤ c * ‖x‖} = opNorm T := by
  let S : Set ℝ := {c : ℝ | 0 < c ∧ ∀ x : E, ‖T x‖ ≤ c * ‖x‖}
  have hmem_add : ∀ {ε : ℝ}, 0 < ε → opNorm T + ε ∈ S := fun {ε} hε ↦
    ⟨add_pos_of_nonneg_of_pos (opNorm_nonneg T) hε, fun x ↦
      (hT.norm_apply_le_opNorm_mul_norm hb x).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (norm_nonneg x))⟩
  have hlow : ∀ c ∈ S, opNorm T ≤ c := fun c hc ↦
    opNorm_le_of_forall_norm_le fun x hx ↦
      (hc.2 x).trans (mul_le_of_le_one_right hc.1.le hx)
  refine le_antisymm ?_ (le_csInf ⟨opNorm T + 1, hmem_add zero_lt_one⟩ hlow)
  exact le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨opNorm T, hlow⟩ (hmem_add hε)

/-- **Infimum–supremum norm duality** for continuous positively homogeneous operators. -/
theorem IsPosHomogeneousMap.sInf_pos_bound_eq_opNorm_of_continuous {T : E → F}
    (hT : IsPosHomogeneousMap T) (hc : Continuous T) :
    sInf {c : ℝ | 0 < c ∧ ∀ x : E, ‖T x‖ ≤ c * ‖x‖} = opNorm T :=
  hT.sInf_pos_bound_eq_opNorm (hT.bddAbove_image_closedBall_of_continuous hc)

end PosHomogeneousOpNorm

section SublinearTwoMulLipschitz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]

/-- Every sublinear operator `T : E → F` into a normed Riesz space that is bounded on the closed
unit ball satisfies `‖T x - T y‖ ≤ 2 * opNorm T * ‖x - y‖`. -/
theorem IsSublinearMap.norm_sub_le_two_mul_opNorm_mul_norm_sub_of_bddAbove {T : E → F}
    (hT : IsSublinearMap T)
    (hb : BddAbove ((fun x : E ↦ ‖T x‖) '' Metric.closedBall 0 1)) (x y : E) :
    ‖T x - T y‖ ≤ 2 * opNorm T * ‖x - y‖ := by
  have habs : |T x - T y| ≤ |T (x - y)| + |T (y - x)| := by
    refine sup_le ?_ ?_
    · exact (sub_le_apply_sub hT.subadditive x y).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    · rw [neg_sub]
      exact (sub_le_apply_sub hT.subadditive y x).trans
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  have hsum_nonneg : 0 ≤ |T (x - y)| + |T (y - x)| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsolid : ‖T x - T y‖ ≤ ‖|T (x - y)| + |T (y - x)|‖ :=
    HasSolidNorm.solid (habs.trans_eq (abs_of_nonneg hsum_nonneg).symm)
  calc ‖T x - T y‖ ≤ ‖|T (x - y)| + |T (y - x)|‖ := hsolid
    _ ≤ ‖|T (x - y)|‖ + ‖|T (y - x)|‖ := norm_add_le _ _
    _ = ‖T (x - y)‖ + ‖T (y - x)‖ := by rw [norm_abs_eq_norm, norm_abs_eq_norm]
    _ ≤ opNorm T * ‖x - y‖ + opNorm T * ‖y - x‖ :=
        add_le_add (hT.isPosHomogeneousMap.norm_apply_le_opNorm_mul_norm hb (x - y))
          (hT.isPosHomogeneousMap.norm_apply_le_opNorm_mul_norm hb (y - x))
    _ = 2 * opNorm T * ‖x - y‖ := by rw [norm_sub_rev y x]; ring

/-- Every continuous sublinear operator `T : E → F` from a real normed space into a normed Riesz
space satisfies `‖T x - T y‖ ≤ 2 * opNorm T * ‖x - y‖`. -/
theorem IsSublinearMap.norm_sub_le_two_mul_opNorm_mul_norm_sub {T : E → F}
    (hT : IsSublinearMap T) (hc : Continuous T) (x y : E) :
    ‖T x - T y‖ ≤ 2 * opNorm T * ‖x - y‖ :=
  hT.norm_sub_le_two_mul_opNorm_mul_norm_sub_of_bddAbove
    (hT.isPosHomogeneousMap.bddAbove_image_closedBall_of_continuous hc) x y

/-- Every continuous sublinear operator `T : E → F` from a real normed space into a normed Riesz
space is globally `(2 * opNorm T)`-Lipschitz continuous. -/
theorem IsSublinearMap.lipschitzWith_two_mul_opNorm {T : E → F} (hT : IsSublinearMap T)
    (hc : Continuous T) :
    LipschitzWith ⟨2 * opNorm T, mul_nonneg zero_le_two (opNorm_nonneg T)⟩ T :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hT.norm_sub_le_two_mul_opNorm_mul_norm_sub hc x y

end SublinearTwoMulLipschitz

/-! ### 5. Krein–Abramovich–Aliprantis automatic Lipschitz continuity on Banach lattices -/

section NormedLatticeMonotoneLipschitz

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]

/-- For a sublinear monotone operator `T : E → F` between normed Riesz spaces that is bounded on
the closed unit ball, the Riesz modulus inequality sharpens the Lipschitz bound to
`‖T x - T y‖ ≤ opNorm T * ‖x - y‖`. -/
theorem IsSublinearMap.norm_sub_le_opNorm_mul_norm_sub_of_bddAbove {T : E → F}
    (hT : IsSublinearMap T) (hm : Monotone T)
    (hb : BddAbove ((fun x : E ↦ ‖T x‖) '' Metric.closedBall 0 1)) (x y : E) :
    ‖T x - T y‖ ≤ opNorm T * ‖x - y‖ := by
  have hnonneg : 0 ≤ T |x - y| := hT.apply_nonneg hm (abs_nonneg (x - y))
  have hsolid : ‖T x - T y‖ ≤ ‖T |x - y|‖ :=
    HasSolidNorm.solid ((hT.abs_sub_le_apply_abs_sub hm x y).trans_eq (abs_of_nonneg hnonneg).symm)
  calc ‖T x - T y‖ ≤ ‖T |x - y|‖ := hsolid
    _ ≤ opNorm T * ‖|x - y|‖ := hT.isPosHomogeneousMap.norm_apply_le_opNorm_mul_norm hb |x - y|
    _ = opNorm T * ‖x - y‖ := by rw [norm_abs_eq_norm]

end NormedLatticeMonotoneLipschitz

section AutomaticLipschitz

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]

/-- **Krein–Abramovich–Aliprantis automatic boundedness**: every sublinear monotone operator
`T : E → F` from a real Banach lattice `E` into a normed Riesz space `F` is automatically bounded
in norm on the closed unit ball of `E`. -/
theorem IsSublinearMap.bddAbove_image_closedBall_of_monotone {T : E → F}
    (hT : IsSublinearMap T) (hm : Monotone T) :
    BddAbove ((fun x : E ↦ ‖T x‖) '' Metric.closedBall 0 1) := by
  suffices hpos_ball : ∃ C : ℝ, ∀ x : E, 0 ≤ x → ‖x‖ ≤ 1 → ‖T x‖ ≤ C by
    obtain ⟨C, hC⟩ := hpos_ball
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖|x|‖ ≤ 1 := (norm_abs_eq_norm x).trans_le (mem_closedBall_zero_iff.mp hx)
    have hnonneg : 0 ≤ T |x| := hT.apply_nonneg hm (abs_nonneg x)
    have hsolid : ‖T x‖ ≤ ‖T |x|‖ :=
      HasSolidNorm.solid ((hT.abs_apply_le_apply_abs hm x).trans_eq (abs_of_nonneg hnonneg).symm)
    exact hsolid.trans (hC |x| (abs_nonneg x) hx1)
  by_contra! h_unb
  choose x hx0 hxnorm hxT using fun n : ℕ ↦ h_unb (((n : ℝ) + 1) * (2 : ℝ) ^ n)
  let term : ℕ → E := fun n ↦ ((2 : ℝ)⁻¹) ^ n • x n
  have hinv_nonneg : ∀ n : ℕ, 0 ≤ ((2 : ℝ)⁻¹) ^ n := fun n ↦ pow_nonneg (by norm_num) n
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ term n := fun n ↦ smul_nonneg (hinv_nonneg n) (hx0 n)
  have hsummable : Summable term := by
    refine Summable.of_norm_bounded summable_geometric_two fun n ↦ ?_
    dsimp only [term]
    rw [norm_smul, Real.norm_of_nonneg (hinv_nonneg n)]
    simpa only [one_div] using mul_le_of_le_one_right (hinv_nonneg n) (hxnorm n)
  let s : E := ∑' n, term n
  have hle_s : ∀ n : ℕ, term n ≤ s := fun n ↦ by
    have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + n + 1), term k - term n)
        atTop (𝓝 (s - term n)) :=
      (hsummable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (n + 1))).sub
        tendsto_const_nhds
    have hnonneg_mem : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + n + 1), term k - term n ∈ {z : E | 0 ≤ z} := fun N ↦ by
      change 0 ≤ _
      have hmem : n ∈ Finset.range (N + n + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem, add_sub_cancel_left]
      exact Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
    exact sub_nonneg.mp (isClosed_nonneg.mem_of_tendsto hlim (Eventually.of_forall hnonneg_mem))
  obtain ⟨N, hN⟩ := exists_nat_gt ‖T s‖
  have hle_Ts : ‖T (term N)‖ ≤ ‖T s‖ :=
    norm_le_norm_of_nonneg_of_le (hT.apply_nonneg hm (hterm_nonneg N)) (hm (hle_s N))
  have hgt : (N : ℝ) + 1 < ‖T (term N)‖ := by
    dsimp only [term]
    rw [hT.map_smul_of_nonneg (hinv_nonneg N) (x N), norm_smul,
      Real.norm_of_nonneg (hinv_nonneg N), inv_pow]
    exact (lt_inv_mul_iff₀' (by positivity)).mpr (hxT N)
  linarith

/-- **Krein–Abramovich–Aliprantis automatic Lipschitz inequality**: every sublinear monotone
operator `T : E → F` from a real Banach lattice `E` into a normed Riesz space `F` satisfies
`‖T x - T y‖ ≤ opNorm T * ‖x - y‖` for all `x, y : E`. -/
theorem IsSublinearMap.norm_sub_le_opNorm_mul_norm_sub {T : E → F}
    (hT : IsSublinearMap T) (hm : Monotone T) (x y : E) :
    ‖T x - T y‖ ≤ opNorm T * ‖x - y‖ :=
  hT.norm_sub_le_opNorm_mul_norm_sub_of_bddAbove hm
    (hT.bddAbove_image_closedBall_of_monotone hm) x y

/-- **Krein–Abramovich–Aliprantis automatic Lipschitz continuity**: every sublinear monotone
operator `T : E → F` from a real Banach lattice `E` into a normed Riesz space `F` is globally
`opNorm T`-Lipschitz continuous. -/
theorem IsSublinearMap.lipschitzWith_opNorm_of_monotone {T : E → F}
    (hT : IsSublinearMap T) (hm : Monotone T) :
    LipschitzWith ⟨opNorm T, opNorm_nonneg T⟩ T :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hT.norm_sub_le_opNorm_mul_norm_sub hm x y

/-- Every sublinear monotone operator from a real Banach lattice into a normed Riesz space is
automatically continuous. -/
theorem IsSublinearMap.continuous_of_monotone {T : E → F}
    (hT : IsSublinearMap T) (hm : Monotone T) : Continuous T :=
  (hT.lipschitzWith_opNorm_of_monotone hm).continuous

end AutomaticLipschitz

/-! ### 6. Separation witnesses and completeness sharpness -/

section Benchmarks

/-- The planar coordinate-maximum functional `x ↦ max (x 0) (x 1)` on `Fin 2 → ℝ` is sublinear. -/
theorem isSublinearMap_planar_max :
    IsSublinearMap (fun x : Fin 2 → ℝ ↦ max (x 0) (x 1)) := by
  have h := (IsSublinearMap.of_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)).sup
    (IsSublinearMap.of_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))
  simpa only [Pi.sup_def, LinearMap.coe_proj, Function.eval] using h

/-- The planar coordinate-maximum functional `x ↦ max (x 0) (x 1)` on `Fin 2 → ℝ` is monotone. -/
theorem monotone_planar_max : Monotone (fun x : Fin 2 → ℝ ↦ max (x 0) (x 1)) :=
  fun _ _ hxy ↦ max_le_max (hxy 0) (hxy 1)

/-- The operator norm of `x ↦ max (x 0) (x 1)` on `Fin 2 → ℝ` (under the `ℓ^∞` norm) equals `1`. -/
theorem opNorm_planar_max : opNorm (fun x : Fin 2 → ℝ ↦ max (x 0) (x 1)) = 1 := by
  have hle : opNorm (fun x : Fin 2 → ℝ ↦ max (x 0) (x 1)) ≤ 1 := by
    refine opNorm_le_of_forall_norm_le fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have h0 : |x 0| ≤ 1 := (Real.norm_eq_abs _ ▸ norm_le_pi_norm x 0).trans hx
    have h1 : |x 1| ≤ 1 := (Real.norm_eq_abs _ ▸ norm_le_pi_norm x 1).trans hx
    exact ⟨(neg_le_of_abs_le h0).trans (le_max_left _ _),
      max_le (le_of_abs_le h0) (le_of_abs_le h1)⟩
  have hbdd : BddAbove ((fun x : Fin 2 → ℝ ↦ ‖max (x 0) (x 1)‖) '' Metric.closedBall 0 1) :=
    isSublinearMap_planar_max.bddAbove_image_closedBall_of_monotone monotone_planar_max
  have hge : 1 ≤ opNorm (fun x : Fin 2 → ℝ ↦ max (x 0) (x 1)) := by
    have hone : ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
    simpa using le_opNorm_of_norm_le_one hbdd hone
  exact le_antisymm hle hge

/-- The planar coordinate-maximum functional `x ↦ max (x 0) (x 1)` is not additive. -/
theorem not_map_add_planar_max :
    ¬ ∀ x y : Fin 2 → ℝ,
      max ((x + y) 0) ((x + y) 1) = max (x 0) (x 1) + max (y 0) (y 1) := by
  intro hadd
  have h := hadd ![1, 0] ![0, 1]
  norm_num at h

/-- No `ℝ`-linear map on `Fin 2 → ℝ` agrees pointwise with `x ↦ max (x 0) (x 1)`. -/
theorem not_exists_linearMap_planar_max :
    ¬ ∃ L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, ∀ x : Fin 2 → ℝ, L x = max (x 0) (x 1) := by
  rintro ⟨L, hL⟩
  exact not_map_add_planar_max fun x y ↦ by rw [← hL, ← hL, ← hL, L.map_add]

/-- On any real seminormed space `E`, the norm map `x ↦ ‖x‖` is a sublinear operator into `ℝ`. -/
theorem isSublinearMap_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSublinearMap (fun x : E ↦ ‖x‖) :=
  isSublinearMap_real_iff.mpr isSublinear_norm

/-- On `Fin 2 → ℝ`, the supremum norm `x ↦ ‖x‖` is not monotone with respect to the coordinatewise
order. -/
theorem not_monotone_planar_norm : ¬ Monotone (fun x : Fin 2 → ℝ ↦ ‖x‖) := by
  intro hm
  have hle : (fun _ : Fin 2 ↦ (-1 : ℝ)) ≤ 0 := fun _ ↦ by norm_num
  have hnorm : ‖(fun _ : Fin 2 ↦ (-1 : ℝ))‖ ≤ ‖(0 : Fin 2 → ℝ)‖ := hm hle
  have hone : (1 : ℝ) ≤ ‖(fun _ : Fin 2 ↦ (-1 : ℝ))‖ := by
    simpa only [norm_neg, norm_one] using norm_le_pi_norm (fun _ : Fin 2 ↦ (-1 : ℝ)) 0
  rw [norm_zero] at hnorm
  linarith

/-- On the incomplete normed Riesz space `WithLp ⊤ (ℕ →₀ ℝ)`, the positive linear functional
`Finsupp.coordWeightPositiveLinearMap` is a sublinear operator. -/
theorem isSublinearMap_coordWeightPositiveLinearMap :
    IsSublinearMap (Finsupp.coordWeightPositiveLinearMap : WithLp ⊤ (ℕ →₀ ℝ) → ℝ) :=
  IsSublinearMap.of_linearMap Finsupp.coordWeightPositiveLinearMap.toLinearMap

/-- On `WithLp ⊤ (ℕ →₀ ℝ)`, `Finsupp.coordWeightPositiveLinearMap` is monotone. -/
theorem monotone_coordWeightPositiveLinearMap :
    Monotone (Finsupp.coordWeightPositiveLinearMap : WithLp ⊤ (ℕ →₀ ℝ) → ℝ) :=
  OrderHomClass.mono Finsupp.coordWeightPositiveLinearMap

/-- Completeness of `E` in Krein–Abramovich–Aliprantis automatic boundedness cannot be omitted:
on the incomplete normed Riesz space `WithLp ⊤ (ℕ →₀ ℝ)`, `Finsupp.coordWeightPositiveLinearMap` is
sublinear and monotone yet unbounded on the closed unit ball. -/
theorem not_bddAbove_image_closedBall_coordWeightPositiveLinearMap :
    ¬ BddAbove ((fun u : WithLp ⊤ (ℕ →₀ ℝ) ↦ ‖Finsupp.coordWeightPositiveLinearMap u‖) ''
      Metric.closedBall 0 1) := by
  rintro ⟨C, hC⟩
  obtain ⟨u, -, hu1, hgt⟩ := Finsupp.unbounded_coordWeightPositiveLinearMap C
  have hmem : ‖Finsupp.coordWeightPositiveLinearMap u‖ ∈
      (fun v : WithLp ⊤ (ℕ →₀ ℝ) ↦ ‖Finsupp.coordWeightPositiveLinearMap v‖) ''
        Metric.closedBall 0 1 :=
    ⟨u, mem_closedBall_zero_iff.mpr hu1, rfl⟩
  linarith [hC hmem, Real.le_norm_self (Finsupp.coordWeightPositiveLinearMap u)]

/-- Completeness of `E` in Krein–Abramovich–Aliprantis automatic Lipschitz continuity cannot be
omitted: `Finsupp.coordWeightPositiveLinearMap` fails to be `K`-Lipschitz for every `K : ℝ≥0`. -/
theorem not_lipschitzWith_coordWeightPositiveLinearMap (K : ℝ≥0) :
    ¬ LipschitzWith K (Finsupp.coordWeightPositiveLinearMap : WithLp ⊤ (ℕ →₀ ℝ) → ℝ) :=
  fun hL ↦ Finsupp.not_continuous_coordWeightPositiveLinearMap hL.continuous

end Benchmarks

end Subadditive

end PaperLib
