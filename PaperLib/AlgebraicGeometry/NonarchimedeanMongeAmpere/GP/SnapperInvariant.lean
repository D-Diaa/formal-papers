module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Envelope
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.MeasureFamily
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Orthogonality
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Semipositive
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProperCoherence
public import PaperLib.AlgebraicGeometry.WeilDivisor.FinitePushforward
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Topology.NoetherianSpace
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Morphisms.Finite.FlatDegree
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.CategoryTheory.Abelian.RightDerived
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FlasqueLeray

/-!
# Derived Projection Formula, `snapperSheaf`, and Generic Rank (under standard Lean axioms)

This module supplies the algebraic and cohomological infrastructure for the (Lean with standard
axioms) Snapper–Kleiman projection formula proved in `SnapperProjection`:

1. **Derived projection formula** (`higherDirectImageTensorPullbackIso`): for any scheme morphism
   `g : W ⟶ V` and finite locally free sheaf `E` on `V`, `E ⊗ R^q g_* M ≅ R^q g_* (g^* E ⊗ M)`.
2. **Generalized Snapper–Kleiman invariant** (`eulerCharTensorClass`, `snapperSheaf`):
   `∑_{S ⊆ Fin n} (-1)^{|S|} χ_{≤ m}(X, (∏_{i ∈ S} [L_i]^{-1}) ⊗ F)`,
   with isomorphism invariance, cutoff independence, short-exact additivity, closed-immersion
   pushforward invariance, Leray formula along proper morphisms, and difference recursion
   `snapperSheaf_succ`.
3. **Generic rank and localization** (`genericRank`):
   - `genericRank_congr_iso`, `genericRank_unit`, `genericRank_add_of_shortExact`;
   - `genericRank_restrict_eq`, `genericRank_tensor_invertible`,
     `genericRank_pullback_eq_of_isIso_restrict`;
   - `mono_of_invertible_nonzero_germ`: any morphism `L ⟶ M` from an invertible sheaf with nonzero
     germ at the generic point of an integral scheme is a monomorphism (no torsion-free hypothesis);
   - `exists_open_isZero_restrict_of_subsingleton_stalk`: vanishing of stalk extends to an open;
   - `exists_open_isFinite_restrict_of_equal_dim`: a dominant proper morphism between integral
     varieties of equal dimension is finite over a nonempty open containing the generic point;
   - `genericRank_pushforward_unit_eq_functionFieldDegree`: the generic rank of `g_* 𝒪_W` equals
     `SchemeWeilDivisor.functionFieldDegree g`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped ZeroObject

namespace AlgebraicGeometry

universe u

/-! ### Section 1 — Derived Projection Formula -/

section DerivedProjectionFormula

private lemma tensorLeft_additive {X : Scheme.{u}} (E : X.Modules) :
    (MonoidalCategory.tensorLeft E).Additive := by
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  exact ⟨fun {_ _ f g} ↦ MonoidalPreadditive.whiskerLeft_add (X := E) f g⟩

private lemma tensorLeft_preservesLimits_of_finiteLocallyFree {X : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X) :
    PreservesLimits (MonoidalCategory.tensorLeft E.obj) := by
  have _ : E.obj.IsLocallyFree := E.property.1
  have _ : E.obj.IsFinitePresentation := E.property.2
  let _ : ExactPairing ((ihom E.obj).obj (𝟙_ X.Modules)) E.obj :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := E.obj)
  let _ : ExactPairing E.obj ((ihom E.obj).obj (𝟙_ X.Modules)) :=
    BraidedCategory.exactPairing_swap _ _
  exact (tensorLeftAdjunction E.obj
    ((ihom E.obj).obj (𝟙_ X.Modules))).rightAdjoint_preservesLimits

private lemma tensorLeft_preservesColimits_of_finiteLocallyFree {X : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X) :
    PreservesColimits (MonoidalCategory.tensorLeft E.obj) := by
  have _ : E.obj.IsLocallyFree := E.property.1
  have _ : E.obj.IsFinitePresentation := E.property.2
  let _ : ExactPairing ((ihom E.obj).obj (𝟙_ X.Modules)) E.obj :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := E.obj)
  exact (tensorLeftAdjunction ((ihom E.obj).obj (𝟙_ X.Modules))
    E.obj).leftAdjoint_preservesColimits

private lemma tensorLeft_preservesHomology_of_finiteLocallyFree {X : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X) :
    (MonoidalCategory.tensorLeft E.obj).PreservesHomology := by
  have _ : PreservesLimits (MonoidalCategory.tensorLeft E.obj) :=
    tensorLeft_preservesLimits_of_finiteLocallyFree E
  have _ : PreservesColimits (MonoidalCategory.tensorLeft E.obj) :=
    tensorLeft_preservesColimits_of_finiteLocallyFree E
  have _ : (MonoidalCategory.tensorLeft E.obj).Additive := tensorLeft_additive E.obj
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

private lemma tensorLeft_preservesInjectiveObjects_of_finiteLocallyFree {X : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X) :
    (MonoidalCategory.tensorLeft E.obj).PreservesInjectiveObjects := by
  have _ : E.obj.IsLocallyFree := E.property.1
  have _ : E.obj.IsFinitePresentation := E.property.2
  let D : X.Modules := (ihom E.obj).obj (𝟙_ X.Modules)
  let _ : ExactPairing D E.obj := TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := E.obj)
  let _ : ExactPairing E.obj D := BraidedCategory.exactPairing_swap _ _
  have _ : PreservesLimits (MonoidalCategory.tensorLeft D) :=
    (tensorLeftAdjunction D E.obj).rightAdjoint_preservesLimits
  have _ : (MonoidalCategory.tensorLeft D).PreservesMonomorphisms := inferInstance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (tensorLeftAdjunction E.obj D)

/-- **Derived projection formula**: for any scheme morphism `g : W ⟶ V`, finite locally free
sheaf `E` on `V`, and `q : ℕ`, there is a natural isomorphism
`E ⊗ R^q g_* M ≅ R^q g_* (g^* E ⊗ M)`. -/
noncomputable def higherDirectImageTensorPullbackIso {W V : Scheme.{u}} (g : W ⟶ V)
    (E : FiniteLocallyFreeSheaf V) (q : ℕ) :
    g.higherDirectImage q ⋙ MonoidalCategory.tensorLeft E.obj ≅
      MonoidalCategory.tensorLeft ((FiniteLocallyFreeSheaf.pullback g).obj E).obj ⋙
        g.higherDirectImage q := by
  have _ : (Scheme.Modules.pushforward g).Additive :=
    (Scheme.Modules.pushforward g).additive_of_preserves_binary_products
  have _ : (MonoidalCategory.tensorLeft E.obj).Additive := tensorLeft_additive E.obj
  have _ : (MonoidalCategory.tensorLeft E.obj).PreservesHomology :=
    tensorLeft_preservesHomology_of_finiteLocallyFree E
  let E' := (FiniteLocallyFreeSheaf.pullback g).obj E
  have _ : (MonoidalCategory.tensorLeft E'.obj).Additive := tensorLeft_additive E'.obj
  have _ : (MonoidalCategory.tensorLeft E'.obj).PreservesHomology :=
    tensorLeft_preservesHomology_of_finiteLocallyFree E'
  have _ : (MonoidalCategory.tensorLeft E'.obj).PreservesInjectiveObjects :=
    tensorLeft_preservesInjectiveObjects_of_finiteLocallyFree E'
  exact Functor.rightDerivedCompIso (Scheme.Modules.pushforward g)
    (MonoidalCategory.tensorLeft E.obj) (MonoidalCategory.tensorLeft E'.obj)
    (Scheme.Modules.pushforward g) (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso g E) q

end DerivedProjectionFormula

/-! ### Section 2 — Generalized Snapper–Kleiman Invariant `snapperSheaf` -/

section SnapperSheaf

/-- Truncated Euler characteristic `χ_{≤ m}(X, L ⊗ F)` descended to `LineBundleClass X`. -/
noncomputable def eulerCharTensorClass (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (m : ℕ) (F : X.Modules) : LineBundleClass X → ℤ :=
  LineBundleClass.lift
    (fun L ↦ Scheme.Modules.eulerCharBelow k X (L.obj ⊗ F) (m + 1))
    (fun _ _ h ↦ by
      obtain ⟨e⟩ := h
      exact Scheme.Modules.eulerCharBelow_congr k (whiskerRightIso e F) (m + 1))

/-- Evaluating `eulerCharTensorClass` on the class of an invertible sheaf `L`. -/
@[simp]
theorem eulerCharTensorClass_mk (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (m : ℕ) (F : X.Modules) (L : InvertibleSheaf X) :
    eulerCharTensorClass k m F (LineBundleClass.mk L) =
      Scheme.Modules.eulerCharBelow k X (L.obj ⊗ F) (m + 1) :=
  LineBundleClass.lift_mk L

/-- The generalized Snapper–Kleiman alternating Euler-characteristic invariant of a sheaf `F`
against `n` invertible sheaves `Ls`, truncated at cohomological degree `m`:
`∑_{S ⊆ Fin n} (-1)^{|S|} χ_{≤ m}(X, (∏_{i ∈ S} [L_i]^{-1}) ⊗ F)`. -/
noncomputable def snapperSheaf (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (m n : ℕ) (F : X.Modules)
    (Ls : Fin n → InvertibleSheaf X) : ℤ :=
  ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card *
    eulerCharTensorClass k m F (∏ i ∈ S, (LineBundleClass.mk (Ls i))⁻¹)

/-- Definitional unfolding of `snapperSheaf`. -/
theorem snapperSheaf_def (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (m n : ℕ) (F : X.Modules) (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m n F Ls =
      ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card *
        eulerCharTensorClass k m F (∏ i ∈ S, (LineBundleClass.mk (Ls i))⁻¹) := by rfl

/-- `snapperSheaf` is invariant under isomorphism of the sheaf `F`. -/
theorem snapperSheaf_congr_iso (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (m n : ℕ) {F F' : X.Modules} (e : F ≅ F') (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m n F Ls = snapperSheaf k m n F' Ls := by
  rw [snapperSheaf_def, snapperSheaf_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (∏ i ∈ S, (LineBundleClass.mk (Ls i))⁻¹)
  rw [← hL, eulerCharTensorClass_mk, eulerCharTensorClass_mk,
    Scheme.Modules.eulerCharBelow_congr k (whiskerLeftIso L.obj e) (m + 1)]

private lemma eulerCharBelow_eq_sum (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (M : X.Modules) (n : ℕ) :
    Scheme.Modules.eulerCharBelow k X M n =
      ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q *
        (Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M q) : ℤ) := by
  induction n with
  | zero => simp [Scheme.Modules.eulerCharBelow_zero]
  | succ n ih =>
    rw [Scheme.Modules.eulerCharBelow_succ, Finset.sum_range_succ, ih]

/-- `snapperSheaf` vanishes on zero sheaves. -/
theorem snapperSheaf_isZero (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (m n : ℕ) {F : X.Modules} (hF : IsZero F) (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m n F Ls = 0 := by
  rw [snapperSheaf_def]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (∏ i ∈ S, (LineBundleClass.mk (Ls i))⁻¹)
  rw [← hL, eulerCharTensorClass_mk, eulerCharBelow_eq_sum]
  have hz_sum : (∑ q ∈ Finset.range (m + 1), (-1 : ℤ) ^ q *
      (Module.finrank k
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (L.obj ⊗ F) q) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have _ : (MonoidalCategory.tensorLeft L.obj).Additive := tensorLeft_additive L.obj
    have hLF : IsZero (L.obj ⊗ F) := (MonoidalCategory.tensorLeft L.obj).map_isZero hF
    have _ : Subsingleton
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (L.obj ⊗ F) q) :=
      AddCommGrpCat.subsingleton_of_isZero
        ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor X q).map_isZero hLF)
    simp [Module.finrank_zero_of_subsingleton]
  rw [hz_sum, mul_zero]

/-- On `𝟙_ X.Modules` with cutoff `n`, `snapperSheaf` equals `snapperIntersection`. -/
@[simp]
theorem snapperSheaf_unit_eq_snapperIntersection (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (n : ℕ) (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k n n (𝟙_ X.Modules) Ls = snapperIntersection k n Ls := by
  rw [snapperSheaf_def, snapperIntersection_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (∏ i ∈ S, (LineBundleClass.mk (Ls i))⁻¹)
  rw [← hL, eulerCharTensorClass_mk, LineBundleClass.eulerCharThrough_mk]
  congr 1
  exact Scheme.Modules.eulerCharBelow_congr k (ρ_ L.obj) (n + 1)

/-- `snapperSheaf` is independent of the cutoff `m` once `topologicalKrullDim X ≤ m`. -/
theorem snapperSheaf_cutoff_eq (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [NoetherianSpace X] {m₁ m₂ : ℕ} (hm₁ : topologicalKrullDim X ≤ m₁)
    (hm₂ : topologicalKrullDim X ≤ m₂) (n : ℕ) (F : X.Modules) (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m₁ n F Ls = snapperSheaf k m₂ n F Ls := by
  have hcut : ∀ (M : X.Modules) (a b : ℕ), topologicalKrullDim X ≤ a → a ≤ b →
      Scheme.Modules.eulerCharBelow k X M (a + 1) =
        Scheme.Modules.eulerCharBelow k X M (b + 1) := by
    intro M a b ha hab
    rw [eulerCharBelow_eq_sum, eulerCharBelow_eq_sum]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun q hq hqnot ↦ ?_
    simp only [Finset.mem_range] at hq hqnot
    have _ : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M q) :=
      subsingleton_cohomology_of_topologicalKrullDim_le ha M (by omega : a < q)
    simp [Module.finrank_zero_of_subsingleton]
  rw [snapperSheaf_def, snapperSheaf_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (∏ i ∈ S, (LineBundleClass.mk (Ls i))⁻¹)
  rw [← hL, eulerCharTensorClass_mk, eulerCharTensorClass_mk]
  congr 1
  exact (hcut (L.obj ⊗ F) m₁ (max m₁ m₂) hm₁ (le_max_left _ _)).trans
    (hcut (L.obj ⊗ F) m₂ (max m₁ m₂) hm₂ (le_max_right _ _)).symm

private lemma isFinitePresentation_of_invertible {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFinitePresentation :=
  ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property.2

private lemma isCoherent_tensor_invertible {X : Scheme.{u}} (L : InvertibleSheaf X)
    (F : X.Modules) [F.IsCoherent] : (L.obj ⊗ F).IsCoherent := by
  have _ : L.obj.IsFinitePresentation := isFinitePresentation_of_invertible L
  exact inferInstance

private lemma prod_pullback_inv_eq {W V : Scheme.{u}} (g : W ⟶ V) {n : ℕ}
    (Ls : Fin n → InvertibleSheaf V) (S : Finset (Fin n)) (L : InvertibleSheaf V)
    (hL : LineBundleClass.mk L = ∏ j ∈ S, (LineBundleClass.mk (Ls j))⁻¹) :
    (∏ j ∈ S, (LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (Ls j)))⁻¹) =
      LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L) := by
  have h1 : LineBundleClass.pullbackHom g (LineBundleClass.mk L) =
      LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L) := by
    rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk]
  rw [← h1, hL, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_inv, LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk]

/-- `snapperSheaf` is additive on short exact sequences of coherent sheaves on a proper
`k`-scheme. -/
theorem snapperSheaf_eq_add_of_shortExact (k : Type u) [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {m : ℕ} (hm : topologicalKrullDim X ≤ m) (n : ℕ)
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent]
    (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m n S.X₂ Ls =
      snapperSheaf k m n S.X₁ Ls + snapperSheaf k m n S.X₃ Ls := by
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  rw [snapperSheaf_def, snapperSheaf_def, snapperSheaf_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (∏ i ∈ T, (LineBundleClass.mk (Ls i))⁻¹)
  rw [← hL, eulerCharTensorClass_mk, eulerCharTensorClass_mk, eulerCharTensorClass_mk,
    ← mul_add]
  congr 1
  have _ : L.obj.IsLocallyFree :=
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property.1
  have _ : L.obj.IsFinitePresentation :=
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property.2
  have hST : (S.map (MonoidalCategory.tensorLeft L.obj)).ShortExact :=
    Scheme.Modules.shortExact_map_tensorLeft L.obj hS
  have _ : (L.obj ⊗ S.X₁).IsCoherent := isCoherent_tensor_invertible L S.X₁
  have _ : (L.obj ⊗ S.X₂).IsCoherent := isCoherent_tensor_invertible L S.X₂
  have _ : (L.obj ⊗ S.X₃).IsCoherent := isCoherent_tensor_invertible L S.X₃
  have h1 : ∀ q < m + 1, 0 < q → FiniteDimensional k
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (L.obj ⊗ S.X₁) q) := fun q _ _ ↦
    finiteDimensional_cohomology_of_isProper k (L.obj ⊗ S.X₁) q
  have h2 : ∀ q < m + 1, FiniteDimensional k
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (L.obj ⊗ S.X₂) q) := fun q _ ↦
    finiteDimensional_cohomology_of_isProper k (L.obj ⊗ S.X₂) q
  have hvan : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (L.obj ⊗ S.X₁) (m + 1)) :=
    subsingleton_cohomology_of_topologicalKrullDim_le hm (L.obj ⊗ S.X₁) (Nat.lt_succ_self m)
  exact Scheme.Modules.eulerCharBelow_eq_add k hST (m + 1) h1 h2 hvan

/-- `snapperSheaf` is preserved under pushforward along a closed immersion. -/
theorem snapperSheaf_pushforward_of_isClosedImmersion (k : Type u) [Field k]
    {Z X : Scheme.{u}} [Scheme.Over Z (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    (i : Z ⟶ X) [i.IsOver (Spec (.of k))] [IsClosedImmersion i]
    (m n : ℕ) (F : Z.Modules) (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m n ((Scheme.Modules.pushforward i).obj F) Ls =
      snapperSheaf k m n F (fun j ↦ (InvertibleSheaf.pullback i).obj (Ls j)) := by
  rw [snapperSheaf_def, snapperSheaf_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (∏ j ∈ S, (LineBundleClass.mk (Ls j))⁻¹)
  have hLpb := prod_pullback_inv_eq i Ls S L hL
  rw [← hL, hLpb, eulerCharTensorClass_mk, eulerCharTensorClass_mk]
  congr 1
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hobj : ((FiniteLocallyFreeSheaf.pullback i).obj E).obj =
      ((InvertibleSheaf.pullback i).obj L).obj :=
    (FiniteLocallyFreeSheaf.pullback_obj_obj i E).trans
      (InvertibleSheaf.pullback_obj_obj i L).symm
  have eproj : L.obj ⊗ (Scheme.Modules.pushforward i).obj F ≅
      (Scheme.Modules.pushforward i).obj (((InvertibleSheaf.pullback i).obj L).obj ⊗ F) :=
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i E).app F ≪≫
      (Scheme.Modules.pushforward i).mapIso (whiskerRightIso (eqToIso hobj) F)
  rw [Scheme.Modules.eulerCharBelow_congr k eproj (m + 1), eulerCharBelow_eq_sum,
    eulerCharBelow_eq_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 2
  exact (i.cohomologyPushforwardBaseLinearEquiv k
    (((InvertibleSheaf.pullback i).obj L).obj ⊗ F) q).finrank_eq

/-- Leray formula for `snapperSheaf` along a proper `k`-morphism `g : W ⟶ V`. -/
theorem snapperSheaf_pullback_eq_sum_higherDirectImage (k : Type u) [Field k]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsProper (W ↘ Spec (.of k))] [IsProper (V ↘ Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))]
    {m : ℕ} (hW : topologicalKrullDim W ≤ m) (hV : topologicalKrullDim V ≤ m)
    (n : ℕ) (F : W.Modules) [F.IsCoherent] (Ls : Fin n → InvertibleSheaf V) :
    snapperSheaf k m n F (fun j ↦ (InvertibleSheaf.pullback g).obj (Ls j)) =
      ∑ q ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ q * snapperSheaf k m n ((g.higherDirectImage q).obj F) Ls := by
  have _ : IsNoetherian W := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (W ↘ Spec (.of k))
  have _ : IsNoetherian V := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (V ↘ Spec (.of k))
  have _ : NoetherianSpace W := inferInstance
  have _ : NoetherianSpace V := inferInstance
  have _ : IsSeparated (V ↘ Spec (.of k)) := inferInstance
  have _ : IsProper g := by
    have hg : g ≫ (V ↘ Spec (.of k)) = W ↘ Spec (.of k) :=
      HomIsOver.comp_over (f := g) (S := Spec (.of k))
    have _ : IsProper (g ≫ (V ↘ Spec (.of k))) := by rw [hg]; infer_instance
    exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) g
      (V ↘ Spec (.of k)) ‹_› ‹_›
  rw [snapperSheaf_def]
  have hterm (S : Finset (Fin n)) :
      eulerCharTensorClass k m F
        (∏ j ∈ S, (LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (Ls j)))⁻¹) =
      ∑ q ∈ Finset.range (m + 1), (-1 : ℤ) ^ q *
        eulerCharTensorClass k m ((g.higherDirectImage q).obj F)
          (∏ j ∈ S, (LineBundleClass.mk (Ls j))⁻¹) := by
    obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (∏ j ∈ S, (LineBundleClass.mk (Ls j))⁻¹)
    have hLpb := prod_pullback_inv_eq g Ls S L hL
    rw [hLpb, ← hL, eulerCharTensorClass_mk]
    let E : FiniteLocallyFreeSheaf V := (InvertibleSheaf.toFiniteLocallyFree V).obj L
    have _ : (((InvertibleSheaf.pullback g).obj L).obj ⊗ F).IsCoherent :=
      isCoherent_tensor_invertible ((InvertibleSheaf.pullback g).obj L) F
    have hfin : ∀ q ≤ m, ∀ p ≤ m, FiniteDimensional k
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          ((g.higherDirectImage q).obj (((InvertibleSheaf.pullback g).obj L).obj ⊗ F)) p) := by
      intro q _ p _
      have _ : ((g.higherDirectImage q).obj
          (((InvertibleSheaf.pullback g).obj L).obj ⊗ F)).IsCoherent :=
        isCoherent_higherDirectImage_of_isProper g _ q
      exact finiteDimensional_cohomology_of_isProper k _ p
    rw [eulerCharBelow_eq_sum_higherDirectImage k g hW hV
      (((InvertibleSheaf.pullback g).obj L).obj ⊗ F) hfin]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [eulerCharTensorClass_mk]
    congr 1
    have hobj : ((FiniteLocallyFreeSheaf.pullback g).obj E).obj =
        ((InvertibleSheaf.pullback g).obj L).obj :=
      (FiniteLocallyFreeSheaf.pullback_obj_obj g E).trans
        (InvertibleSheaf.pullback_obj_obj g L).symm
    have eproj : L.obj ⊗ (g.higherDirectImage q).obj F ≅
        (g.higherDirectImage q).obj (((InvertibleSheaf.pullback g).obj L).obj ⊗ F) :=
      (higherDirectImageTensorPullbackIso g E q).app F ≪≫
        (g.higherDirectImage q).mapIso (whiskerRightIso (eqToIso hobj) F)
    exact Scheme.Modules.eulerCharBelow_congr k eproj.symm (m + 1)
  calc ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card *
        eulerCharTensorClass k m F
          (∏ j ∈ S, (LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (Ls j)))⁻¹)
      = ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card *
          ∑ q ∈ Finset.range (m + 1), (-1 : ℤ) ^ q *
            eulerCharTensorClass k m ((g.higherDirectImage q).obj F)
              (∏ j ∈ S, (LineBundleClass.mk (Ls j))⁻¹) :=
        Finset.sum_congr rfl fun S _ ↦ by rw [hterm S]
    _ = ∑ S : Finset (Fin n), ∑ q ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ S.card * ((-1 : ℤ) ^ q *
            eulerCharTensorClass k m ((g.higherDirectImage q).obj F)
              (∏ j ∈ S, (LineBundleClass.mk (Ls j))⁻¹)) :=
        Finset.sum_congr rfl fun S _ ↦ Finset.mul_sum _ _ _
    _ = ∑ q ∈ Finset.range (m + 1), ∑ S : Finset (Fin n),
          (-1 : ℤ) ^ q * ((-1 : ℤ) ^ S.card *
            eulerCharTensorClass k m ((g.higherDirectImage q).obj F)
              (∏ j ∈ S, (LineBundleClass.mk (Ls j))⁻¹)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun S _ ↦ by ring
    _ = ∑ q ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ q * snapperSheaf k m n ((g.higherDirectImage q).obj F) Ls := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Finset.mul_sum, snapperSheaf_def]

/-- First-difference recursion splitting off `Ls 0` from `snapperSheaf`. -/
theorem snapperSheaf_succ (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (m n : ℕ) (F : X.Modules) (Ls : Fin (n + 1) → InvertibleSheaf X) :
    snapperSheaf k m (n + 1) F Ls =
      snapperSheaf k m n F (Ls ∘ Fin.succ) -
        snapperSheaf k m n ((InvertibleSheaf.dual (Ls 0)).obj ⊗ F) (Ls ∘ Fin.succ) := by
  classical
  rw [snapperSheaf_def, snapperSheaf_def, snapperSheaf_def]
  let f : Finset (Fin (n + 1)) → ℤ := fun S ↦
    (-1 : ℤ) ^ S.card * eulerCharTensorClass k m F (∏ i ∈ S, (LineBundleClass.mk (Ls i))⁻¹)
  have hsplit : ∑ S : Finset (Fin (n + 1)), f S =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∉ S), f S) +
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∈ S), f S) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∈ S) f).symm.trans (add_comm _ _)
  change ∑ S : Finset (Fin (n + 1)), f S = _
  rw [hsplit, sub_eq_add_neg]
  congr 1
  · refine (Finset.sum_bij (fun S _ ↦ S.map (Fin.succEmb n))
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun S₁ _ S₂ _ h ↦ Finset.map_injective (Fin.succEmb n) h)
      (fun T hT ↦ ?_) (fun S _ ↦ ?_)).symm
    · have h0 : (0 : Fin (n + 1)) ∉ T := (Finset.mem_filter.mp hT).2
      refine ⟨Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ T), Finset.mem_univ _, ?_⟩
      ext j
      refine Fin.cases ?_ (fun i ↦ by simp) j
      simp [h0]
    · dsimp only [f]
      rw [Finset.card_map, Finset.prod_map]
      rfl
  · rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun S _ ↦ insert 0 (S.map (Fin.succEmb n)))
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
      (fun S₁ _ S₂ _ h ↦ ?_)
      (fun T hT ↦ ?_) (fun S _ ↦ ?_)).symm
    · apply Finset.map_injective (Fin.succEmb n)
      have h1 : (0 : Fin (n + 1)) ∉ S₁.map (Fin.succEmb n) := by simp
      have h2 : (0 : Fin (n + 1)) ∉ S₂.map (Fin.succEmb n) := by simp
      have heq := congrArg (fun U ↦ U.erase 0) h
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using heq
    · have h0 : (0 : Fin (n + 1)) ∈ T := (Finset.mem_filter.mp hT).2
      refine ⟨Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ T), Finset.mem_univ _, ?_⟩
      ext j
      refine Fin.cases ?_ (fun i ↦ by simp) j
      simp [h0]
    · dsimp only [f]
      have h0not : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp
      rw [Finset.card_insert_of_notMem h0not, Finset.card_map, pow_succ,
        Finset.prod_insert h0not, Finset.prod_map]
      have heul : eulerCharTensorClass k m F
          ((LineBundleClass.mk (Ls 0))⁻¹ *
            ∏ i ∈ S, (LineBundleClass.mk ((Ls ∘ Fin.succ) i))⁻¹) =
          eulerCharTensorClass k m ((InvertibleSheaf.dual (Ls 0)).obj ⊗ F)
            (∏ i ∈ S, (LineBundleClass.mk ((Ls ∘ Fin.succ) i))⁻¹) := by
        obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective
          (∏ i ∈ S, (LineBundleClass.mk ((Ls ∘ Fin.succ) i))⁻¹)
        rw [← hL, eulerCharTensorClass_mk]
        have hmul : (LineBundleClass.mk (Ls 0))⁻¹ * LineBundleClass.mk L =
            LineBundleClass.mk (L.tensorProduct (InvertibleSheaf.dual (Ls 0))) := by
          rw [mul_comm, LineBundleClass.mk_tensorProduct, LineBundleClass.inv_mk]
        rw [hmul, eulerCharTensorClass_mk]
        have e : (L.tensorProduct (InvertibleSheaf.dual (Ls 0))).obj ⊗ F ≅
            L.obj ⊗ ((InvertibleSheaf.dual (Ls 0)).obj ⊗ F) :=
          whiskerRightIso
            (InvertibleSheaf.tensorProductObjIso L (InvertibleSheaf.dual (Ls 0))) F ≪≫
            α_ L.obj (InvertibleSheaf.dual (Ls 0)).obj F
        exact Scheme.Modules.eulerCharBelow_congr k e (m + 1)
      change -((-1 : ℤ) ^ S.card * eulerCharTensorClass k m ((Ls 0).dual.obj ⊗ F) _) =
        (-1 : ℤ) ^ S.card * -1 * eulerCharTensorClass k m F
          ((LineBundleClass.mk (Ls 0))⁻¹ * ∏ i ∈ S, (LineBundleClass.mk ((Ls ∘ Fin.succ) i))⁻¹)
      rw [heul]
      ring

end SnapperSheaf

/-! ### Section 3 — Generic Rank, Monomorphism Lemma, and Function Field Degree -/

section GenericRank

/-- The generic rank `dim_{K(X)} F_{η_X}` of an `𝒪_X`-module `F` on an integral scheme `X`. -/
noncomputable def genericRank {X : Scheme.{u}} [IsIntegral X] (F : X.Modules) : ℕ :=
  Module.finrank X.functionField (F.presheaf.stalk (genericPoint X))

/-- Definitional unfolding of `genericRank`. -/
theorem genericRank_def {X : Scheme.{u}} [IsIntegral X] (F : X.Modules) :
    genericRank F = Module.finrank X.functionField (F.presheaf.stalk (genericPoint X)) := by rfl

/-- The linear map on stalks induced by a morphism of `𝒪_X`-modules. -/
private noncomputable def stalkMapLinear {X : Scheme.{u}} (x : X) {M N : X.Modules}
    (f : M ⟶ N) : M.presheaf.stalk x →ₗ[X.presheaf.stalk x] N.presheaf.stalk x where
  toFun := (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((Scheme.Modules.toPresheaf X).map f)
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨U, hxU, r₀, rfl⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨V, hxV, m₀, rfl⟩ := M.presheaf.exists_germ_eq m
    let W : X.Opens := U ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    let iU : W ⟶ U := homOfLE inf_le_left
    let iV : W ⟶ V := homOfLE inf_le_right
    rw [← X.presheaf.germ_res_apply iU x hxW r₀, ← M.presheaf.germ_res_apply iV x hxW m₀,
      ← M.germ_smul x W hxW]
    simp only [RingHom.id_apply]
    have hnat (s : Γ(M, W)) :
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((Scheme.Modules.toPresheaf X).map f)
          (M.presheaf.germ W x hxW s) =
        N.presheaf.germ W x hxW (f.app W s) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW
        ((Scheme.Modules.toPresheaf X).map f) s
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((Scheme.Modules.toPresheaf X).map f) _ = _
    rw [hnat, hnat, Scheme.Modules.Hom.app_smul f, N.germ_smul x W hxW]

private lemma stalkMapLinear_germ {X : Scheme.{u}} (x : X) {M N : X.Modules} (f : M ⟶ N)
    (U : X.Opens) (hxU : x ∈ U) (s : Γ(M, U)) :
    stalkMapLinear x f (M.presheaf.germ U x hxU s) = N.presheaf.germ U x hxU (f.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
    ((Scheme.Modules.toPresheaf X).map f) s

private lemma stalkMapLinear_comp {X : Scheme.{u}} (x : X) {M N P : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) :
    (stalkMapLinear x g).comp (stalkMapLinear x f) = stalkMapLinear x (f ≫ g) := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  change stalkMapLinear x g (stalkMapLinear x f _) = _
  rw [stalkMapLinear_germ, stalkMapLinear_germ, stalkMapLinear_germ]
  rfl

private lemma stalkMapLinear_id {X : Scheme.{u}} (x : X) (M : X.Modules) :
    stalkMapLinear x (𝟙 M) = LinearMap.id := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  exact stalkMapLinear_germ x (𝟙 M) U hxU s

private noncomputable def stalkLinearEquivOfIso {X : Scheme.{u}} (x : X) {M N : X.Modules}
    (e : M ≅ N) : M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
  LinearEquiv.ofLinearMap (stalkMapLinear x e.hom) (stalkMapLinear x e.inv)
    (by rw [stalkMapLinear_comp, e.inv_hom_id, stalkMapLinear_id])
    (by rw [stalkMapLinear_comp, e.hom_inv_id, stalkMapLinear_id])

/-- `genericRank` is invariant under isomorphism of modules. -/
theorem genericRank_congr_iso {X : Scheme.{u}} [IsIntegral X] {F F' : X.Modules}
    (e : F ≅ F') : genericRank F = genericRank F' :=
  (stalkLinearEquivOfIso (genericPoint X) e).finrank_eq

private lemma exists_mem_affineOpen_genericPoint (X : Scheme.{u}) [IrreducibleSpace X] :
    ∃ U : X.Opens, IsAffineOpen U ∧ genericPoint X ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hη, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  exact ⟨U, hU, hη⟩

private lemma finiteDimensional_stalk_genericPoint {X : Scheme.{u}} [IsIntegral X]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    FiniteDimensional X.functionField (F.presheaf.stalk (genericPoint X)) := by
  obtain ⟨U, hU, hη⟩ := exists_mem_affineOpen_genericPoint X
  let η : U := ⟨genericPoint X, hη⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf η
  let _ := F.moduleSectionStalk η
  have _ := F.isScalarTower_sectionStalk η
  have _ := F.finite_sections_of_isAffineOpen U hU
  have _ := hU.isLocalization_stalk η
  have _ := F.isLocalizedModule_germₗ η hU
  exact Module.Finite.of_isLocalizedModule (hU.primeIdealOf η).asIdeal.primeCompl (F.germₗ η)

/-- The structure sheaf `𝟙_ X.Modules` on an integral scheme has generic rank `1`. -/
@[simp]
theorem genericRank_unit (X : Scheme.{u}) [IsIntegral X] :
    genericRank (𝟙_ X.Modules) = 1 := by
  obtain ⟨U, hU, hη⟩ := exists_mem_affineOpen_genericPoint X
  have _ : Nonempty U := ⟨⟨genericPoint X, hη⟩⟩
  let η : U := ⟨genericPoint X, hη⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf η
  let _ := (𝟙_ X.Modules).moduleSectionStalk η
  have _ := (𝟙_ X.Modules).isScalarTower_sectionStalk η
  have _ := hU.isLocalization_stalk η
  have _ := (𝟙_ X.Modules).isLocalizedModule_germₗ η hU
  have hp : (hU.primeIdealOf η).asIdeal.primeCompl ≤ nonZeroDivisors Γ(X, U) := fun r hr ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hr (h0 ▸ (hU.primeIdealOf η).asIdeal.zero_mem)
  rw [genericRank_def,
    IsLocalization.finrank_eq X.functionField (hU.primeIdealOf η).asIdeal.primeCompl hp,
    IsLocalizedModule.finrank_eq (hU.primeIdealOf η).asIdeal.primeCompl
      ((𝟙_ X.Modules).germₗ η) hp]
  exact Module.finrank_self Γ(X, U)

private lemma shortExact_sections_of_isQuasicoherent {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) :
    let fU : Γ(S.X₁, U) →ₗ[Γ(X, U)] Γ(S.X₂, U) := ((Scheme.Modules.sectionsFunctor U).map S.f).hom
    let gU : Γ(S.X₂, U) →ₗ[Γ(X, U)] Γ(S.X₃, U) := ((Scheme.Modules.sectionsFunctor U).map S.g).hom
    Function.Injective fU ∧ Function.Surjective gU ∧ Function.Exact fU gU := by
  let E := Scheme.Modules.sectionsFunctor U
  have _ : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.forget X.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op U)))
  have _ : E.Additive := E.additive_of_preserves_binary_products
  have hleft :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp inferInstance S hS
  have _ : Epi S.g := hS.epi_g
  have hsurj : Function.Surjective (E.map S.g).hom :=
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen S.g U hU
  exact ⟨(ModuleCat.mono_iff_injective (E.map S.f)).mp hleft.2, hsurj,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map E)).mp hleft.1⟩

/-- `genericRank` is additive on short exact sequences of quasi-coherent finite-type sheaves. -/
theorem genericRank_add_of_shortExact {X : Scheme.{u}} [IsIntegral X]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    [S.X₁.IsFiniteType] [S.X₂.IsFiniteType] [S.X₃.IsFiniteType] :
    genericRank S.X₂ = genericRank S.X₁ + genericRank S.X₃ := by
  obtain ⟨U, hU, hη⟩ := exists_mem_affineOpen_genericPoint X
  obtain ⟨hinjU, hsurjU, hexU⟩ := shortExact_sections_of_isQuasicoherent hS U hU
  let η : U := ⟨genericPoint X, hη⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf η
  let _ := S.X₁.moduleSectionStalk η
  let _ := S.X₂.moduleSectionStalk η
  let _ := S.X₃.moduleSectionStalk η
  have _ := S.X₁.isScalarTower_sectionStalk η
  have _ := S.X₂.isScalarTower_sectionStalk η
  have _ := S.X₃.isScalarTower_sectionStalk η
  have _ := hU.isLocalization_stalk η
  have hloc₁ := S.X₁.isLocalizedModule_germₗ η hU
  have hloc₂ := S.X₂.isLocalizedModule_germₗ η hU
  have hloc₃ := S.X₃.isLocalizedModule_germₗ η hU
  let f := stalkMapLinear (genericPoint X) S.f
  let g := stalkMapLinear (genericPoint X) S.g
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨⟨m, s⟩, hms⟩ := hloc₁.surj a
    have hm_zero : S.X₂.germₗ η (S.f.app U m) = 0 := by
      have h1 : f (S.X₁.germₗ η m) = S.X₂.germₗ η (S.f.app U m) := by
        rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
        exact stalkMapLinear_germ (genericPoint X) S.f U hη m
      rw [← h1, ← hms]
      change f (algebraMap Γ(X, U) X.functionField s.1 • a) = 0
      rw [map_smul, ha, smul_zero]
    obtain ⟨c, hc⟩ := hloc₂.exists_of_eq (x₁ := S.f.app U m) (x₂ := 0) (by
      simpa [map_zero] using hm_zero)
    have hcm : c.1 • m = 0 := hinjU (by
      change S.f.app U (c.1 • m) = S.f.app U 0
      rw [Scheme.Modules.Hom.app_smul, map_zero]
      simpa [Submonoid.smul_def] using hc)
    have hmg : S.X₁.germₗ η m = 0 := by
      have h0 : S.X₁.germₗ η (c.1 • m) = 0 := by rw [hcm, map_zero]
      rw [map_smul] at h0
      exact ((Module.End.isUnit_iff _).mp (hloc₁.map_units c)).1 (by
        simpa [Submonoid.smul_def] using h0)
    rw [hmg] at hms
    exact ((Module.End.isUnit_iff _).mp (hloc₁.map_units s)).1 (by
      simpa [Submonoid.smul_def] using hms)
  have hg_surj : Function.Surjective g := by
    intro b
    obtain ⟨⟨m₃, s⟩, hms⟩ := hloc₃.surj b
    obtain ⟨m₂, hm₂⟩ := hsurjU m₃
    have hs_u : IsUnit (X.presheaf.germ U (genericPoint X) hη s.1) :=
      IsLocalization.map_units X.functionField s
    let r : X.functionField := X.presheaf.germ U (genericPoint X) hη s.1
    have hr_ne : r ≠ 0 := hs_u.ne_zero
    refine ⟨r⁻¹ • S.X₂.germₗ η m₂, ?_⟩
    rw [map_smul]
    have hgm : g (S.X₂.germₗ η m₂) = S.X₃.germₗ η m₃ := by
      rw [← hm₂, Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
      exact stalkMapLinear_germ (genericPoint X) S.g U hη m₂
    have hms' : r • b = S.X₃.germₗ η m₃ := hms
    change r⁻¹ • g (S.X₂.germₗ η m₂) = b
    rw [hgm, ← hms', smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
  have hker : LinearMap.ker g = LinearMap.range f := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨m₂, s⟩, hms⟩ := hloc₂.surj y
      have hgm : S.X₃.germₗ η (S.g.app U m₂) = 0 := by
        have h1 : g (S.X₂.germₗ η m₂) = S.X₃.germₗ η (S.g.app U m₂) := by
          rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
          exact stalkMapLinear_germ (genericPoint X) S.g U hη m₂
        rw [← h1, ← hms]
        change g (algebraMap Γ(X, U) X.functionField s.1 • y) = 0
        rw [map_smul, hy, smul_zero]
      obtain ⟨c, hc⟩ := hloc₃.exists_of_eq (x₁ := S.g.app U m₂) (x₂ := 0) (by
        simpa [map_zero] using hgm)
      have hcg : ((Scheme.Modules.sectionsFunctor U).map S.g).hom (c.1 • m₂) = 0 := by
        change S.g.app U (c.1 • m₂) = 0
        rw [Scheme.Modules.Hom.app_smul]
        simpa [Submonoid.smul_def] using hc
      obtain ⟨m₁, hm₁⟩ := (hexU (c.1 • m₂)).mp hcg
      have hcs_u : IsUnit (X.presheaf.germ U (genericPoint X) hη (c.1 * s.1)) :=
        IsLocalization.map_units X.functionField (c * s)
      let rcs : X.functionField := X.presheaf.germ U (genericPoint X) hη (c.1 * s.1)
      have hrcs_ne : rcs ≠ 0 := hcs_u.ne_zero
      refine ⟨rcs⁻¹ • S.X₁.germₗ η m₁, ?_⟩
      rw [map_smul]
      have hfm : f (S.X₁.germₗ η m₁) = S.X₂.germₗ η (c.1 • m₂) := by
        rw [← hm₁, Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
        exact stalkMapLinear_germ (genericPoint X) S.f U hη m₁
      have hms' : (X.presheaf.germ U (genericPoint X) hη s.1 : X.functionField) • y =
          S.X₂.germₗ η m₂ := hms
      change rcs⁻¹ • f (S.X₁.germₗ η m₁) = y
      rw [hfm, map_smul]
      change rcs⁻¹ • ((X.presheaf.germ U (genericPoint X) hη c.1 : X.functionField) •
        S.X₂.germₗ η m₂) = y
      rw [← hms', smul_smul, smul_smul, mul_assoc, ← map_mul, inv_mul_cancel₀ hrcs_ne, one_smul]
    · rintro ⟨x, rfl⟩
      change (g.comp f) x = 0
      rw [stalkMapLinear_comp, S.zero]
      obtain ⟨V, hηV, m₁, rfl⟩ := S.X₁.presheaf.exists_germ_eq x
      rw [stalkMapLinear_germ]
      simp [map_zero]
  have _ : FiniteDimensional X.functionField (S.X₁.presheaf.stalk (genericPoint X)) :=
    finiteDimensional_stalk_genericPoint S.X₁
  have _ : FiniteDimensional X.functionField (S.X₂.presheaf.stalk (genericPoint X)) :=
    finiteDimensional_stalk_genericPoint S.X₂
  have _ : FiniteDimensional X.functionField (S.X₃.presheaf.stalk (genericPoint X)) :=
    finiteDimensional_stalk_genericPoint S.X₃
  have hdim : Module.finrank X.functionField (LinearMap.range g) +
      Module.finrank X.functionField (LinearMap.ker g) =
      Module.finrank X.functionField (S.X₂.presheaf.stalk (genericPoint X)) :=
    LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, hker,
    LinearMap.finrank_range_of_inj hf_inj] at hdim
  change genericRank S.X₃ + genericRank S.X₁ = genericRank S.X₂ at hdim
  omega

private lemma finrank_eq_of_ringEquiv_addEquiv {K L M N : Type u} [Field K] [Field L]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module L N]
    (σ : K ≃+* L) (e : M ≃+ N)
    (hsmul : ∀ (r : K) (m : M), e (r • m) = σ r • e m) :
    Module.finrank K M = Module.finrank L N := by
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  let _ : Module K N := Module.compHom N σ.toRingHom
  have _ : IsScalarTower K L N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let eqKL : K ≃ₗ[K] L :=
    { toEquiv := σ.toEquiv, map_add' := σ.map_add, map_smul' := fun _ _ ↦ σ.map_mul _ _ }
  have hKL : Module.rank K L = 1 := eqKL.symm.rank_eq.trans (Module.rank_self K)
  let eqMN : M ≃ₗ[K] N :=
    { toEquiv := e.toEquiv, map_add' := e.map_add, map_smul' := hsmul }
  have hrank : Module.rank K M = Module.rank L N := by
    rw [eqMN.rank_eq, ← rank_mul_rank K L N, hKL, one_mul]
  rw [Module.finrank, Module.finrank, hrank]

private lemma stalkCongr_smul {X : Scheme.{u}} (M : X.Modules) {x y : X} (h : x = y)
    (c : X.presheaf.stalk x) (z : M.presheaf.stalk x) :
    (M.presheaf.stalkCongr (.of_eq h)).hom (c • z) =
      (X.presheaf.stalkCongr (.of_eq h)).hom c •
        (M.presheaf.stalkCongr (.of_eq h)).hom z := by
  subst h
  simp

/-- Restriction along an open immersion preserves `genericRank`. -/
theorem genericRank_restrict_eq {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsOpenImmersion f] (M : X.Modules) :
    genericRank (M.restrict f) = genericRank M := by
  have hη : f (genericPoint Y) = genericPoint X := genericPoint_eq_of_isOpenImmersion f
  have _ : IsIso (f.stalkMap (genericPoint Y)) := inferInstance
  let eRing₀ : X.presheaf.stalk (f (genericPoint Y)) ≃+* Y.functionField :=
    (asIso (f.stalkMap (genericPoint Y))).commRingCatIsoToRingEquiv
  let eRing₁ : X.presheaf.stalk (f (genericPoint Y)) ≃+* X.functionField :=
    (X.presheaf.stalkCongr (.of_eq hη)).commRingCatIsoToRingEquiv
  let σ : Y.functionField ≃+* X.functionField := eRing₀.symm.trans eRing₁
  let eModIso : (M.restrict f).presheaf.stalk (genericPoint Y) ≅
      M.presheaf.stalk (genericPoint X) :=
    (Scheme.Modules.restrictStalkNatIso f (genericPoint Y)).app M ≪≫
      M.presheaf.stalkCongr (.of_eq hη)
  let eMod : (M.restrict f).presheaf.stalk (genericPoint Y) ≃+
      M.presheaf.stalk (genericPoint X) :=
    eModIso.addCommGroupIsoToAddEquiv
  have hRing_germ : ∀ (W : Y.Opens) (hW : genericPoint Y ∈ W) (r : Γ(Y, W)),
      σ (Y.presheaf.germ W (genericPoint Y) hW r) =
        (X.presheaf.stalkCongr (.of_eq hη)).hom
          (X.presheaf.germ (f ''ᵁ W) (f (genericPoint Y)) ⟨_, hW, rfl⟩
            ((f.appIso W).inv r)) := by
    intro W hW r
    have hst : f.stalkMap (genericPoint Y)
        (X.presheaf.germ (f ''ᵁ W) (f (genericPoint Y)) ⟨_, hW, rfl⟩ ((f.appIso W).inv r)) =
        Y.presheaf.germ W (genericPoint Y) hW r := by
      have h1 : f.stalkMap (genericPoint Y)
          (X.presheaf.germ (f ''ᵁ W) (f (genericPoint Y)) ⟨_, hW, rfl⟩ ((f.appIso W).inv r)) =
          Y.presheaf.germ (f ⁻¹ᵁ (f ''ᵁ W)) (genericPoint Y)
            (by simpa [f.preimage_image_eq W] using hW)
            (f.app (f ''ᵁ W) ((f.appIso W).inv r)) :=
        Scheme.Hom.germ_stalkMap_apply f (f ''ᵁ W) (genericPoint Y)
          ⟨_, hW, rfl⟩ ((f.appIso W).inv r)
      rw [h1]
      have h2 := ConcreteCategory.congr_hom (f.appIso_inv_app_presheafMap W) r
      rw [← Y.presheaf.germ_res_apply (eqToHom (f.preimage_image_eq W).symm)
        (genericPoint Y) hW (f.app (f ''ᵁ W) ((f.appIso W).inv r))]
      exact congrArg (Y.presheaf.germ W (genericPoint Y) hW) h2
    have hinv : eRing₀.symm (Y.presheaf.germ W (genericPoint Y) hW r) =
        X.presheaf.germ (f ''ᵁ W) (f (genericPoint Y)) ⟨_, hW, rfl⟩ ((f.appIso W).inv r) := by
      apply eRing₀.injective
      rw [RingEquiv.apply_symm_apply]
      exact hst.symm
    change eRing₁ (eRing₀.symm (Y.presheaf.germ W (genericPoint Y) hW r)) = _
    rw [hinv]
    rfl
  have hMod_germ : ∀ (W : Y.Opens) (hW : genericPoint Y ∈ W) (m : Γ(M.restrict f, W)),
      eMod ((M.restrict f).presheaf.germ W (genericPoint Y) hW m) =
        (M.presheaf.stalkCongr (.of_eq hη)).hom
          (M.presheaf.germ (f ''ᵁ W) (f (genericPoint Y)) ⟨_, hW, rfl⟩ m) := by
    intro W hW m
    have h1 := ConcreteCategory.congr_hom
      (Scheme.Modules.germ_restrictStalkNatIso_hom_app f (genericPoint Y) M hW) m
    exact congrArg (M.presheaf.stalkCongr (.of_eq hη)).hom h1
  have hsmul : ∀ (r : Y.functionField) (m : (M.restrict f).presheaf.stalk (genericPoint Y)),
      eMod (r • m) = σ r • eMod m := by
    intro r m
    obtain ⟨U, hU, r₀, rfl⟩ := Y.presheaf.exists_germ_eq r
    obtain ⟨V, hV, m₀, rfl⟩ := (M.restrict f).presheaf.exists_germ_eq m
    let W : Y.Opens := U ⊓ V
    have hW : genericPoint Y ∈ W := ⟨hU, hV⟩
    let iU : W ⟶ U := homOfLE inf_le_left
    let iV : W ⟶ V := homOfLE inf_le_right
    rw [← Y.presheaf.germ_res_apply iU (genericPoint Y) hW r₀,
      ← (M.restrict f).presheaf.germ_res_apply iV (genericPoint Y) hW m₀,
      ← (M.restrict f).germ_smul (genericPoint Y) W hW]
    rw [hMod_germ, hRing_germ, hMod_germ]
    let rw_sec : Γ(X, f ''ᵁ W) := (f.appIso W).inv (Y.presheaf.map iU.op r₀)
    let mw_sec : Γ(M, f ''ᵁ W) := (M.restrict f).presheaf.map iV.op m₀
    have hact : (Y.presheaf.map iU.op r₀ • (M.restrict f).presheaf.map iV.op m₀ :
        Γ(M.restrict f, W)) = rw_sec • mw_sec := rfl
    rw [hact, M.germ_smul (f (genericPoint Y)) (f ''ᵁ W) ⟨_, hW, rfl⟩]
    exact stalkCongr_smul M hη _ _
  rw [genericRank_def, genericRank_def]
  exact finrank_eq_of_ringEquiv_addEquiv σ eMod hsmul

/-- Tensoring with an invertible sheaf preserves `genericRank`. -/
theorem genericRank_tensor_invertible {X : Scheme.{u}} [IsIntegral X]
    (L : InvertibleSheaf X) (F : X.Modules) :
    genericRank (L.obj ⊗ F) = genericRank F := by
  have _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
  obtain ⟨V, t, hηV⟩ := Scheme.Modules.exists_mem_trivialization L.obj (genericPoint X)
  have _ : Nonempty V := ⟨⟨genericPoint X, hηV⟩⟩
  have _ : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  let eL : L.obj.restrict V.ι ≅ 𝟙_ V.toScheme.Modules :=
    Scheme.Modules.restrictIsoFreeOfOverIsoFree L.obj V t.symm ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit V.toScheme.ringCatSheaf
  let eLF : (L.obj ⊗ F).restrict V.ι ≅ F.restrict V.ι :=
    (Scheme.Modules.restrictFunctorIsoPullback V.ι).app (L.obj ⊗ F) ≪≫
      (Scheme.Modules.pullbackTensorLeftIso V.ι L.obj).app F ≪≫
      tensorIso
        ((Scheme.Modules.restrictFunctorIsoPullback V.ι).symm.app L.obj ≪≫ eL)
        ((Scheme.Modules.restrictFunctorIsoPullback V.ι).symm.app F) ≪≫
      λ_ (F.restrict V.ι)
  rw [← genericRank_restrict_eq V.ι (L.obj ⊗ F), genericRank_congr_iso eLF,
    genericRank_restrict_eq V.ι F]

/-- If `g : Y ⟶ X` is an isomorphism over a nonempty open `U₀`, then `g^* F` has the same generic
rank as `F`. -/
theorem genericRank_pullback_eq_of_isIso_restrict {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : Y ⟶ X) (U₀ : X.Opens) (hU₀ : (U₀ : Set X).Nonempty) (hiso : IsIso (g ∣_ U₀))
    (F : X.Modules) :
    genericRank ((Scheme.Modules.pullback g).obj F) = genericRank F := by
  have _ : Nonempty U₀ := hU₀.to_subtype
  have hne_pre : (g ⁻¹ᵁ U₀ : Set Y).Nonempty := by
    obtain ⟨x, hx⟩ := hU₀
    exact ⟨((inv (g ∣_ U₀)) ⟨x, hx⟩).1, ((inv (g ∣_ U₀)) ⟨x, hx⟩).2⟩
  have _ : Nonempty (g ⁻¹ᵁ U₀) := hne_pre.to_subtype
  have _ : IsIntegral U₀.toScheme := isIntegral_of_isOpenImmersion U₀.ι
  have _ : IsIntegral (g ⁻¹ᵁ U₀).toScheme := isIntegral_of_isOpenImmersion (g ⁻¹ᵁ U₀).ι
  have _ : IsOpenImmersion (g ∣_ U₀) := inferInstance
  let e1 : ((Scheme.Modules.pullback g).obj F).restrict (g ⁻¹ᵁ U₀).ι ≅
      (Scheme.Modules.pullback (g ∣_ U₀)).obj (F.restrict U₀.ι) :=
    (Scheme.Modules.restrictPullbackIso g U₀ (g ⁻¹ᵁ U₀) le_rfl).app F ≪≫
      (Scheme.Modules.pullbackCongr (g.resLE_eq_morphismRestrict)).app (F.restrict U₀.ι)
  let e2 : (Scheme.Modules.pullback (g ∣_ U₀)).obj (F.restrict U₀.ι) ≅
      (F.restrict U₀.ι).restrict (g ∣_ U₀) :=
    (Scheme.Modules.restrictFunctorIsoPullback (g ∣_ U₀)).symm.app (F.restrict U₀.ι)
  rw [← genericRank_restrict_eq (g ⁻¹ᵁ U₀).ι ((Scheme.Modules.pullback g).obj F),
    genericRank_congr_iso (e1 ≪≫ e2),
    genericRank_restrict_eq (g ∣_ U₀) (F.restrict U₀.ι),
    genericRank_restrict_eq U₀.ι F]

/-- On an integral scheme `X`, any morphism `φ : L.obj ⟶ M` from an invertible sheaf that sends
some local section around the generic point to a nonzero germ at `η_X` is a monomorphism.
Notice no torsion-free or coherence hypothesis on `M` is needed. -/
theorem mono_of_invertible_nonzero_germ {X : Scheme.{u}} [IsIntegral X]
    (L : InvertibleSheaf X) (M : X.Modules) (φ : L.obj ⟶ M)
    (U₀ : X.Opens) (hηU₀ : genericPoint X ∈ U₀) (s₀ : Γ(L.obj, U₀))
    (hs₀ : M.presheaf.germ U₀ (genericPoint X) hηU₀ (φ.app U₀ s₀) ≠ 0) :
    Mono φ := by
  have _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L.obj := L.property
  have hzero_on_triv : ∀ (U V : X.Opens)
      (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
      (a : Γ(L.obj, U)), φ.app U a = 0 → ((U ⊓ V : X.Opens) : Set X).Nonempty →
      L.obj.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a = 0 := by
    intro U V t a ha hWne
    let W : X.Opens := U ⊓ V
    have _ : Nonempty W := hWne.to_subtype
    have hηW : genericPoint X ∈ W :=
      ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by rw [Set.univ_inter]; exact hWne)
    have hηV : genericPoint X ∈ V := hηW.2
    let e := Scheme.Modules.trivializationGenerator L.obj t
    have hφe_ne : M.presheaf.germ V (genericPoint X) hηV (φ.app V e) ≠ 0 := by
      intro hzero
      let W' : X.Opens := U₀ ⊓ V
      have hηW' : genericPoint X ∈ W' := ⟨hηU₀, hηV⟩
      let i₁ : W' ⟶ U₀ := homOfLE inf_le_left
      let i₂ : W' ⟶ V := homOfLE inf_le_right
      let c := Scheme.Modules.trivializationCoordinate L.obj t i₂ (L.obj.presheaf.map i₁.op s₀)
      have hdecomp : L.obj.presheaf.map i₁.op s₀ = c • L.obj.presheaf.map i₂.op e :=
        Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
          L.obj t i₂ (L.obj.presheaf.map i₁.op s₀)
      apply hs₀
      rw [← M.presheaf.germ_res_apply i₁ (genericPoint X) hηW' (φ.app U₀ s₀)]
      have hnat₁ : M.presheaf.map i₁.op (φ.app U₀ s₀) =
          φ.app W' (L.obj.presheaf.map i₁.op s₀) :=
        (ConcreteCategory.congr_hom (φ.val.naturality i₁.op) s₀).symm
      rw [hnat₁, hdecomp, Scheme.Modules.Hom.app_smul, M.germ_smul (genericPoint X) W' hηW']
      have hnat₂ : φ.app W' (L.obj.presheaf.map i₂.op e) = M.presheaf.map i₂.op (φ.app V e) :=
        ConcreteCategory.congr_hom (φ.val.naturality i₂.op) e
      rw [hnat₂, M.presheaf.germ_res_apply i₂ (genericPoint X) hηW' (φ.app V e), hzero,
        smul_zero]
    let jU : W ⟶ U := homOfLE inf_le_left
    let jV : W ⟶ V := homOfLE inf_le_right
    let r := Scheme.Modules.trivializationCoordinate L.obj t jV (L.obj.presheaf.map jU.op a)
    have ha_decomp : L.obj.presheaf.map jU.op a = r • L.obj.presheaf.map jV.op e :=
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        L.obj t jV (L.obj.presheaf.map jU.op a)
    have hφaW : φ.app W (L.obj.presheaf.map jU.op a) = 0 := by
      have hnat := ConcreteCategory.congr_hom (φ.val.naturality jU.op) a
      change φ.app W (L.obj.presheaf.map jU.op a) = M.presheaf.map jU.op (φ.app U a) at hnat
      rw [hnat, ha, map_zero]
    have hgerm_r : X.germToFunctionField W r = 0 := by
      have hsmul0 : X.presheaf.germ W (genericPoint X) hηW r •
          M.presheaf.germ V (genericPoint X) hηV (φ.app V e) = 0 := by
        have h1 : M.presheaf.germ W (genericPoint X) hηW
            (φ.app W (L.obj.presheaf.map jU.op a)) = 0 := by rw [hφaW, map_zero]
        rw [ha_decomp, Scheme.Modules.Hom.app_smul, M.germ_smul (genericPoint X) W hηW] at h1
        have hnat₂ : φ.app W (L.obj.presheaf.map jV.op e) = M.presheaf.map jV.op (φ.app V e) :=
          ConcreteCategory.congr_hom (φ.val.naturality jV.op) e
        rw [hnat₂, M.presheaf.germ_res_apply jV (genericPoint X) hηW (φ.app V e)] at h1
        exact h1
      exact (smul_eq_zero.mp hsmul0).resolve_right hφe_ne
    have hr0 : r = 0 := X.germToFunctionField_injective W (hgerm_r.trans (map_zero _).symm)
    rw [ha_decomp, hr0, zero_smul]
  have happ_inj : ∀ (U : X.Opens), Function.Injective (φ.app U) := by
    intro U
    rw [injective_iff_map_eq_zero]
    intro a ha
    choose V t hxV using fun x : U ↦ Scheme.Modules.exists_mem_trivialization L.obj x.1
    refine TopCat.Sheaf.eq_of_locally_eq'
      (⟨L.obj.presheaf, L.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
      (fun x : U ↦ U ⊓ V x) U (fun x ↦ homOfLE inf_le_left) ?_ a 0 ?_
    · intro x hx
      exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hx, hxV ⟨x, hx⟩⟩
    · intro x
      rw [map_zero]
      exact hzero_on_triv U (V x) (t x) a ha ⟨x.1, x.2, hxV x⟩
  refine ⟨fun {P} f₁ f₂ h ↦ ?_⟩
  ext U p
  exact happ_inj U (by
    change (f₁ ≫ φ).app U p = (f₂ ≫ φ).app U p
    rw [h])

/-- On any scheme `X`, if a quasi-coherent finite-type sheaf `M` has subsingleton stalk at `x`,
then `M` restricts to a zero object on some open neighborhood `U` of `x`. -/
theorem exists_open_isZero_restrict_of_subsingleton_stalk {X : Scheme.{u}}
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (x : X)
    (hsub : Subsingleton (M.presheaf.stalk x)) :
    ∃ U : X.Opens, x ∈ U ∧ IsZero (M.restrict U.ι) := by
  let V : X.Opens := (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hAff : IsAffineOpen V := isAffineOpen_opensRange _
  let vx : V := ⟨x, X.affineCover.covers x⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf vx
  let _ := M.moduleSectionStalk vx
  have hloc := M.isLocalizedModule_germₗ vx hAff
  have _ := M.finite_sections_of_isAffineOpen V hAff
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' Γ(X, V) Γ(M, V)
  let eBasis : Fin n → (Fin n → Γ(X, V)) := fun i ↦ Pi.single i 1
  have hzero : ∀ i : Fin n,
      ∃ c : (hAff.primeIdealOf vx).asIdeal.primeCompl, c • s (eBasis i) = 0 := fun i ↦ by
    obtain ⟨c, hc⟩ := hloc.exists_of_eq (Subsingleton.elim (M.germₗ vx (s (eBasis i)))
      (M.germₗ vx 0))
    exact ⟨c, by simpa using hc⟩
  choose c hc using hzero
  let g : (hAff.primeIdealOf vx).asIdeal.primeCompl := ∏ i : Fin n, c i
  have hgs : ∀ m : Γ(M, V), (g : Γ(X, V)) • m = 0 := by
    intro m
    obtain ⟨a, rfl⟩ := hs m
    have ha : a = ∑ i : Fin n, a i • eBasis i := funext fun j ↦ by simp [eBasis, Pi.single_apply]
    rw [ha, map_sum, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [LinearMap.map_smul, smul_comm]
    obtain ⟨q, hq⟩ : (c i : Γ(X, V)) ∣ (g : Γ(X, V)) := by
      rw [show (g : Γ(X, V)) = ∏ j : Fin n, (c j : Γ(X, V)) from
        map_prod (Submonoid.subtype _) _ _]
      exact Finset.dvd_prod_of_mem (fun j ↦ (c j : Γ(X, V))) (Finset.mem_univ i)
    rw [hq, mul_comm, mul_smul, show (c i : Γ(X, V)) • s (eBasis i) = 0 from hc i,
      smul_zero, smul_zero]
  let U : X.Opens := X.basicOpen (g : Γ(X, V))
  have hxU : x ∈ U := (hAff.mem_basicOpen_iff_notMem_primeIdealOf vx (g : Γ(X, V))).mpr g.2
  have hAffU : IsAffineOpen U := hAff.basicOpen (g : Γ(X, V))
  have _ : IsAffine U.toScheme := hAffU
  have hlocU := M.isLocalizedModule_basicOpenRestrict hAff (g : Γ(X, V))
  have hsubU : Subsingleton Γ(M.restrict U.ι, ⊤) := by
    refine subsingleton_iff_forall_eq 0 |>.mpr fun t ↦ ?_
    let tU : Γ(M, U) := M.presheaf.map (eqToHom U.ι_image_top.symm).op t
    obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hmk⟩ :=
      IsLocalizedModule.surj (Submonoid.powers (g : Γ(X, V)))
        (M.basicOpenRestrict (g : Γ(X, V))) tU
    have hu := hlocU.map_units ⟨(g : Γ(X, V)), ⟨1, pow_one _⟩⟩
    have htU : tU = 0 := by
      apply (Module.End.isUnit_iff _).mp (hu.pow (k + 1)) |>.injective
      rw [← map_pow]
      change ((g : Γ(X, V)) ^ (k + 1)) • tU = ((g : Γ(X, V)) ^ (k + 1)) • 0
      rw [smul_zero, pow_succ', mul_smul]
      have hkt : ((g : Γ(X, V)) ^ k) • tU = M.basicOpenRestrict (g : Γ(X, V)) m := hmk
      rw [hkt, ← LinearMap.map_smul, hgs m, map_zero]
    have ht : t = M.presheaf.map (eqToHom U.ι_image_top).op tU := by
      change t = (M.presheaf.map (eqToHom U.ι_image_top.symm).op ≫
        M.presheaf.map (eqToHom U.ι_image_top).op) t
      rw [← Functor.map_comp, eqToHom_op, eqToHom_op, eqToHom_trans, eqToHom_refl,
        M.presheaf.map_id]; rfl
    rw [ht, htU]; exact map_zero _
  refine ⟨U, hxU, ?_⟩
  have hiso0 : IsIso (0 : M.restrict U.ι ⟶ M.restrict U.ι) :=
    Scheme.Modules.isIso_of_bijective_sectionsFunctor_map_top (0 : M.restrict U.ι ⟶ M.restrict U.ι)
      ⟨fun a b _ ↦ @Subsingleton.elim Γ(M.restrict U.ι, ⊤) hsubU a b,
       fun b ↦ ⟨0, @Subsingleton.elim Γ(M.restrict U.ι, ⊤) hsubU _ b⟩⟩
  rw [IsZero.iff_id_eq_zero, ← @IsIso.hom_inv_id _ _ _ _ (0 : M.restrict U.ι ⟶ M.restrict U.ι)
    hiso0, zero_comp]

private lemma residueFieldCongr_algebraMap (k : Type u) [Field k] {V : Scheme.{u}}
    [Scheme.Over V (Spec (.of k))] {x y : V} (h : x = y) (c : k) :
    (V.residueFieldCongr h).hom (algebraMap k (V.residueField x) c) =
      algebraMap k (V.residueField y) c := by
  subst h
  simp

/-- Along a dominant `k`-morphism `g : W ⟶ V` between integral locally-of-finite-type `k`-schemes
of equal dimension, the fiber over `genericPoint V` is the singleton `{genericPoint W}`. -/
theorem preimage_genericPoint_eq_singleton (k : Type u) [Field k] {W V : Scheme.{u}}
    [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsIntegral W] [IsIntegral V]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] [IsDominant g]
    (hdim : W.varietyDim k = V.varietyDim k) :
    g ⁻¹' {genericPoint V} = {genericPoint W} := by
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro hw
    have _ : IsIso (V.residue (genericPoint V)) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨(V.residue (genericPoint V)).hom.injective, Ideal.Quotient.mk_surjective⟩
    let φRing : V.functionField ⟶ W.residueField w :=
      V.residue (genericPoint V) ≫ (V.residueFieldCongr hw.symm).hom ≫ g.residueFieldMap w
    have hφ_k : ∀ c : k, φRing (algebraMap k V.functionField c) =
        algebraMap k (W.residueField w) c := by
      intro c
      have h1 : V.residue (genericPoint V) (algebraMap k V.functionField c) =
          algebraMap k (V.residueField (genericPoint V)) c := by
        rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
          Scheme.baseRingToFunctionField_apply,
          Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
          RingHom.comp_apply, Scheme.residue_baseRingToStalk]
        rfl
      have hcongr : (V.residueFieldCongr hw.symm).hom
          (algebraMap k (V.residueField (genericPoint V)) c) =
          algebraMap k (V.residueField (g w)) c :=
        residueFieldCongr_algebraMap k hw.symm c
      have hspec : g.residueFieldMap w (algebraMap k (V.residueField (g w)) c) =
          algebraMap k (W.residueField w) c :=
        g.residueFieldMap_algebraMap k w c
      change g.residueFieldMap w
        ((V.residueFieldCongr hw.symm).hom (V.residue (genericPoint V) _)) = _
      rw [h1, hcongr, hspec]
    let φ : V.functionField →ₐ[k] W.residueField w :=
      { toRingHom := φRing.hom, commutes' := hφ_k }
    have htr : (W.varietyDim k : Cardinal) ≤ Algebra.trdeg k (W.residueField w) := by
      rw [hdim, Scheme.cast_varietyDim_eq_trdeg_functionField k]
      exact trdeg_le_of_injective φ φ.injective
    exact point_eq_genericPoint_of_trdeg_ge_varietyDim k htr
  · rintro rfl
    exact g.genericPoint_eq_of_isDominant

/-- A dominant proper `k`-morphism between integral locally-of-finite-type `k`-schemes of equal
dimension is finite over some open neighborhood `U₀` of `genericPoint V`. -/
theorem exists_open_isFinite_restrict_of_equal_dim (k : Type u) [Field k] {W V : Scheme.{u}}
    [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsIntegral W] [IsIntegral V]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] [IsProper g] [IsDominant g]
    (hdim : W.varietyDim k = V.varietyDim k) :
    ∃ U₀ : V.Opens, genericPoint V ∈ U₀ ∧ IsFinite (g ∣_ U₀) := by
  have hfin : (g ⁻¹' {genericPoint V}).Finite := by
    rw [preimage_genericPoint_eq_singleton k g hdim]
    exact Set.finite_singleton _
  exact exists_isFinite_morphismRestrict_of_finite_preimage_singleton (f := g) (genericPoint V) hfin

/-- For a dominant proper `k`-morphism `g : W ⟶ V` between integral locally-of-finite-type
`k`-schemes of equal dimension, the generic rank of `g_* 𝒪_W` equals
`SchemeWeilDivisor.functionFieldDegree g`. -/
theorem genericRank_pushforward_unit_eq_functionFieldDegree (k : Type u) [Field k]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsIntegral W] [IsIntegral V]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] [IsProper g] [IsDominant g]
    (hdim : W.varietyDim k = V.varietyDim k) :
    genericRank ((Scheme.Modules.pushforward g).obj (𝟙_ W.Modules)) =
      SchemeWeilDivisor.functionFieldDegree g := by
  obtain ⟨U₀, hηU₀, hfin₀⟩ := exists_open_isFinite_restrict_of_equal_dim k g hdim
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, hUU₀⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open hηU₀ U₀.isOpen
  have _ : Nonempty U := ⟨⟨genericPoint V, hηU⟩⟩
  have hW_ne : Nonempty (g ⁻¹ᵁ U) := ⟨⟨genericPoint W, by
    change g (genericPoint W) ∈ U
    rw [g.genericPoint_eq_of_isDominant]
    exact hηU⟩⟩
  have hU_pre : IsAffineOpen (g ⁻¹ᵁ U) := by
    have _ : IsAffineHom (g ∣_ U₀) := inferInstance
    let W₀ : U₀.toScheme.Opens := U₀.ι ⁻¹ᵁ U
    have hW₀_eq : U₀.ι ''ᵁ W₀ = U := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hUU₀ hx⟩, hx, rfl⟩
    have hW₀_aff : IsAffineOpen W₀ := by
      rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion U₀.ι, hW₀_eq]
      exact hU
    have hpre_aff : IsAffineOpen ((g ∣_ U₀) ⁻¹ᵁ W₀) := hW₀_aff.preimage (g ∣_ U₀)
    have hEq : (g ⁻¹ᵁ U₀).ι ''ᵁ ((g ∣_ U₀) ⁻¹ᵁ W₀) = g ⁻¹ᵁ U := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hcomp : ((g ∣_ U₀) ≫ U₀.ι) z = ((g ⁻¹ᵁ U₀).ι ≫ g) z :=
          congrArg (fun φ : (g ⁻¹ᵁ U₀).toScheme ⟶ V ↦ φ z) (morphismRestrict_ι g U₀)
        have hz' : U₀.ι ((g ∣_ U₀) z) ∈ U := hz
        simpa [Scheme.Hom.comp_apply] using hcomp ▸ hz'
      · intro hy
        have hgy : g y ∈ (U : Set V) := hy
        have hgy₀ : y ∈ g ⁻¹ᵁ U₀ := hUU₀ hgy
        refine ⟨⟨y, hgy₀⟩, ?_, rfl⟩
        have hcomp : ((g ∣_ U₀) ≫ U₀.ι) ⟨y, hgy₀⟩ = ((g ⁻¹ᵁ U₀).ι ≫ g) ⟨y, hgy₀⟩ :=
          congrArg (fun φ : (g ⁻¹ᵁ U₀).toScheme ⟶ V ↦ φ ⟨y, hgy₀⟩) (morphismRestrict_ι g U₀)
        have hleft : U₀.ι ((g ∣_ U₀) ⟨y, hgy₀⟩) = ((g ∣_ U₀) ≫ U₀.ι) ⟨y, hgy₀⟩ := rfl
        have hright : ((g ⁻¹ᵁ U₀).ι ≫ g) ⟨y, hgy₀⟩ = g y := rfl
        change U₀.ι ((g ∣_ U₀) ⟨y, hgy₀⟩) ∈ U
        rw [hleft, hcomp, hright]
        exact hgy
    rw [← hEq]
    exact hpre_aff.image_of_isOpenImmersion (g ⁻¹ᵁ U₀).ι
  have _ : IsDomain Γ(V, U) := inferInstance
  have _ : IsDomain Γ(W, g ⁻¹ᵁ U) := inferInstance
  have _ : IsFractionRing Γ(V, U) V.functionField :=
    functionField_isFractionRing_of_isAffineOpen V U hU
  have _ : IsFractionRing Γ(W, g ⁻¹ᵁ U) W.functionField :=
    functionField_isFractionRing_of_isAffineOpen W (g ⁻¹ᵁ U) hU_pre
  let M : V.Modules := (Scheme.Modules.pushforward g).obj (𝟙_ W.Modules)
  have _ : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward (𝟙_ W.Modules) g
  let η : U := ⟨genericPoint V, hηU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk V.presheaf η
  let _ := M.moduleSectionStalk η
  have _ := M.isScalarTower_sectionStalk η
  have _ := hU.isLocalization_stalk η
  have _ := M.isLocalizedModule_germₗ η hU
  have hp : (hU.primeIdealOf η).asIdeal.primeCompl ≤ nonZeroDivisors Γ(V, U) := fun r hr ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hr (h0 ▸ (hU.primeIdealOf η).asIdeal.zero_mem)
  have hstep1 : genericRank M = Module.finrank Γ(V, U) Γ(M, U) := by
    rw [genericRank_def,
      IsLocalization.finrank_eq V.functionField (hU.primeIdealOf η).asIdeal.primeCompl hp,
      IsLocalizedModule.finrank_eq (hU.primeIdealOf η).asIdeal.primeCompl (M.germₗ η) hp]
  rw [hstep1]
  let _ : Algebra Γ(V, U) Γ(W, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  let _ : Algebra V.functionField W.functionField := g.functionFieldMap.hom.toAlgebra
  let _ : Algebra Γ(V, U) W.functionField :=
    ((W.germToFunctionField (g ⁻¹ᵁ U)).hom.comp (g.app U).hom).toAlgebra
  have _ : IsScalarTower Γ(V, U) Γ(W, g ⁻¹ᵁ U) W.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Γ(V, U) V.functionField W.functionField := .of_algebraMap_eq fun a ↦ by
    have hcomm := congr($(g.germToFunctionField_functionFieldMap U).hom a)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hcomm
    exact hcomm.symm
  have hGamma : Module.finrank Γ(V, U) Γ(M, U) = Module.finrank Γ(V, U) Γ(W, g ⁻¹ᵁ U) := rfl
  rw [hGamma, ← IsFractionRing.finrank_eq Γ(V, U) V.functionField Γ(W, g ⁻¹ᵁ U) W.functionField,
    SchemeWeilDivisor.functionFieldDegree_def]
  exact Algebra.finrank_eq_of_equiv_equiv g.functionFieldMap.hom.rangeRestrictFieldEquiv
    (.refl _) (by ext; simp [Subfield.algebraMap_ofSubfield, RingHom.algebraMap_toAlgebra])

end GenericRank

end AlgebraicGeometry
