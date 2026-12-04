module

public import PaperLib.AlgebraicTopology.Operad.Configuration
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Projectivization.Independence
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Homotopy.Path

import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linear and Projective Configuration Spaces, Orthant Chambers, and Wall-Crossing Homotopy

Given a division ring `K`, a left `K`-module `W`, and an indexing type `I`, an ordered projective
configuration `L : OrderedConfigurationSpace (ℙ K W) I` lifts to vector tuples in `I → W` whose
coordinates are nonzero and pairwise `K`-linearly independent (`LinearConfigurationSpace K W I`).
In projective dimension two (`Module.finrank K W = 3`), higher incidences are governed by triples of
distinct indices whose coordinates become linearly dependent.

This module develops the standard Lean axioms algebraic, geometric, and path-homotopical foundations
of
projective and linear configuration spaces:
- pairwise `K`-linearly independent configurations `LinearConfigurationSpace K W I`, their subspace
  topology, and the continuous projection `toProjectiveConfig` to
  `OrderedConfigurationSpace (ℙ K W) I`;
- `K`-generic vector configurations (`IsGenericLinearConfig`) and generic projective configurations
  (`IsGenericProjectiveConfig`), with exact equivalence under `toProjectiveConfig`;
- dual strict orthant chambers `orthantSet α ⊆ (I → Bool)` over `ℝ` and open neighborhood
  persistence of finite orthant chambers on finite-dimensional real normed spaces;
- generic path segments (`IsGenericSegment`), elementary transverse triple-incidence crossings
  (`IsElementaryTripleCrossing`), formal piecewise-elementary `WallCrossingPath`s, transverse
  double-crossing squares (`IsDoubleCrossingSquare`), quadruple-incidence bigons
  (`IsQuadrupleCrossing`), the elementary `WallCrossingHomotopic` relation, and standard Lean axioms
  topological soundness (`WallCrossingHomotopic.toPath_homotopic`).

## Main declarations

- `Topology.IsPairwiseLinearIndependent`, `Topology.LinearConfigurationSpace`,
  `Topology.LinearConfigurationSpace.toProjectiveConfig`: pairwise linearly independent vector
  configurations and projection to `OrderedConfigurationSpace (ℙ K W) I`.
- `Topology.IsGenericLinearConfig`, `Topology.IsGenericProjectiveConfig`,
  `Topology.LinearConfigurationSpace.isGenericProjectiveConfig_toProjectiveConfig_iff`:
  triple-free generic configurations and lift equivalence.
- `Topology.orthantSet`, `Topology.isOpen_setOf_mem_orthantSet`,
  `Topology.exists_isOpen_orthantSet_subset`: strict dual orthant chambers and open persistence.
- `Topology.IsGenericSegment`, `Topology.IsElementaryTripleCrossing`,
  `Topology.WallCrossingPath`, `Topology.WallCrossingPath.toPath`: elementary wall-crossing paths
  and their underlying continuous paths.
- `Topology.IsDoubleCrossingSquare`, `Topology.IsQuadrupleCrossing`,
  `Topology.WallCrossingHomotopic`, `Topology.WallCrossingHomotopic.toPath_homotopic`:
  codimension-two wall-crossing moves and standard Lean axioms relative path-homotopy soundness.
-/

public section

namespace Topology

open Set PaperLib.Topology
open scoped LinearAlgebra.Projectivization

universe u v w

/-! ### 1. Pairwise Linearly Independent Configurations and Projective Projection -/

section LinearCarriers

variable (K : Type u) [DivisionRing K] {W : Type v} [AddCommGroup W] [Module K W] {I : Type w}

/-- An `I`-indexed family of vectors in `W` is pairwise `K`-linearly independent if every coordinate
is nonzero and every pair of distinct indices spans a `2`-dimensional `K`-subspace. -/
def IsPairwiseLinearIndependent (α : I → W) : Prop :=
  (∀ i, α i ≠ 0) ∧ ∀ ⦃i j : I⦄, i ≠ j → LinearIndependent K ![α i, α j]

/-- Definitional expansion of `IsPairwiseLinearIndependent`. -/
theorem isPairwiseLinearIndependent_def (α : I → W) :
    IsPairwiseLinearIndependent K α ↔
      (∀ i, α i ≠ 0) ∧ ∀ ⦃i j : I⦄, i ≠ j → LinearIndependent K ![α i, α j] := by
  rfl

end LinearCarriers

/-- Space of `I`-indexed tuples of nonzero vectors in `W` whose distinct coordinates are pairwise
`K`-linearly independent. -/
structure LinearConfigurationSpace (K : Type u) (W : Type v) (I : Type w)
    [DivisionRing K] [AddCommGroup W] [Module K W] : Type (max v w) where
  /-- Underlying `I`-indexed family of vectors in `W`. -/
  toFun : I → W
  /-- Nonvanishing of every coordinate vector. -/
  ne_zero' : ∀ i, toFun i ≠ 0
  /-- Pairwise `K`-linear independence of distinct coordinates. -/
  pairwiseLinearIndependent' : ∀ ⦃i j : I⦄, i ≠ j → LinearIndependent K ![toFun i, toFun j]

namespace LinearConfigurationSpace

section Algebraic

variable {K : Type u} [DivisionRing K] {W : Type v} [AddCommGroup W] [Module K W] {I : Type w}

/-- Function-like coercion evaluating a linear configuration at an index `i : I`. -/
instance instFunLike : FunLike (LinearConfigurationSpace K W I) I W :=
  ⟨toFun, fun α β h ↦ by cases α; cases β; congr⟩

/-- Two linear configurations coincide if and only if they agree at every index. -/
@[ext]
theorem ext {α β : LinearConfigurationSpace K W I} (h : ∀ i, α i = β i) : α = β :=
  DFunLike.ext α β h

@[simp, grind =]
lemma mk_apply (f : I → W) (h0 : ∀ i, f i ≠ 0)
    (h2 : ∀ ⦃i j : I⦄, i ≠ j → LinearIndependent K ![f i, f j]) (i : I) :
    (⟨f, h0, h2⟩ : LinearConfigurationSpace K W I) i = f i :=
  rfl

/-- Every coordinate of `α : LinearConfigurationSpace K W I` is nonzero. -/
theorem ne_zero (α : LinearConfigurationSpace K W I) (i : I) : α i ≠ 0 :=
  α.ne_zero' i

/-- Distinct indices of `α : LinearConfigurationSpace K W I` yield `K`-linearly independent
vectors. -/
theorem linearIndependent_pair (α : LinearConfigurationSpace K W I) {i j : I} (hij : i ≠ j) :
    LinearIndependent K ![α i, α j] :=
  α.pairwiseLinearIndependent' hij

/-- Underlying tuple of `α : LinearConfigurationSpace K W I` satisfies
`IsPairwiseLinearIndependent`. -/
theorem isPairwiseLinearIndependent (α : LinearConfigurationSpace K W I) :
    IsPairwiseLinearIndependent K (α : I → W) :=
  ⟨α.ne_zero, fun _ _ hij ↦ α.linearIndependent_pair hij⟩

/-- Projectivizing each coordinate of `α : LinearConfigurationSpace K W I` produces an injective
map `I → ℙ K W`. -/
theorem projectiveMk_injective (α : LinearConfigurationSpace K W I) :
    Function.Injective (fun i ↦ Projectivization.mk K (α i) (α.ne_zero i)) := by
  intro i j hij
  by_contra hne
  have hli := α.linearIndependent_pair hne
  have hind : Projectivization.Independent
      ![Projectivization.mk K (α i) (α.ne_zero i), Projectivization.mk K (α j) (α.ne_zero j)] :=
    (Projectivization.independent_mk_iff_LinearIndependent (α.ne_zero i) (α.ne_zero j)).mpr hli
  exact (Projectivization.independent_pair_iff_ne _ _).mp hind hij

/-- Canonical projection from `LinearConfigurationSpace K W I` to
`OrderedConfigurationSpace (ℙ K W) I` sending each coordinate vector to its spanned projective
point. -/
def toProjectiveConfig (α : LinearConfigurationSpace K W I) :
    OrderedConfigurationSpace (ℙ K W) I :=
  ⟨fun i ↦ Projectivization.mk K (α i) (α.ne_zero i), α.projectiveMk_injective⟩

/-- Definitional formula for `toProjectiveConfig`. -/
theorem toProjectiveConfig_def (α : LinearConfigurationSpace K W I) :
    α.toProjectiveConfig =
      ⟨fun i ↦ Projectivization.mk K (α i) (α.ne_zero i), α.projectiveMk_injective⟩ := by
  rfl

@[simp, grind =]
theorem toProjectiveConfig_apply (α : LinearConfigurationSpace K W I) (i : I) :
    α.toProjectiveConfig i = Projectivization.mk K (α i) (α.ne_zero i) := by
  rfl

end Algebraic

section Topological

variable {K : Type u} [DivisionRing K] {W : Type v} [AddCommGroup W] [Module K W]
  [TopologicalSpace W] {I : Type w}

/-- Subspace topology on `LinearConfigurationSpace K W I` induced from `I → W`. -/
instance instTopologicalSpace : TopologicalSpace (LinearConfigurationSpace K W I) :=
  TopologicalSpace.induced (⇑·) inferInstance

/-- Coercion `LinearConfigurationSpace K W I → (I → W)` is a topological inducing map. -/
theorem isInducing_coe :
    IsInducing (fun α : LinearConfigurationSpace K W I ↦ (α : I → W)) :=
  ⟨rfl⟩

/-- Coercion `LinearConfigurationSpace K W I → (I → W)` is a topological embedding. -/
theorem isEmbedding_coe :
    IsEmbedding (fun α : LinearConfigurationSpace K W I ↦ (α : I → W)) :=
  ⟨isInducing_coe, DFunLike.coe_injective⟩

/-- `LinearConfigurationSpace K W I` inherits `T2Space` from `W`. -/
instance instT2Space [T2Space W] : T2Space (LinearConfigurationSpace K W I) :=
  isEmbedding_coe.t2Space

/-- Coercion `LinearConfigurationSpace K W I → (I → W)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_coe :
    Continuous (fun α : LinearConfigurationSpace K W I ↦ (α : I → W)) :=
  isInducing_coe.continuous

/-- Coordinate evaluation `α ↦ α i` on `LinearConfigurationSpace K W I` is continuous. -/
@[continuity, fun_prop]
theorem continuous_eval (i : I) :
    Continuous (fun α : LinearConfigurationSpace K W I ↦ α i) :=
  (continuous_apply i).comp continuous_coe

/-- A map into `LinearConfigurationSpace K W I` is continuous iff each coordinate map is
continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X]
    {f : X → LinearConfigurationSpace K W I} :
    Continuous f ↔ ∀ i, Continuous (fun x ↦ f x i) := by
  rw [isInducing_coe.continuous_iff, continuous_pi_iff]
  rfl

/-- Canonical projection `toProjectiveConfig : LinearConfigurationSpace K W I →
OrderedConfigurationSpace (ℙ K W) I` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toProjectiveConfig :
    Continuous (toProjectiveConfig :
      LinearConfigurationSpace K W I → OrderedConfigurationSpace (ℙ K W) I) := by
  rw [OrderedConfigurationSpace.isInducing_coe.continuous_iff, continuous_pi_iff]
  intro i
  exact Projectivization.continuous_mk (continuous_eval i) (fun α ↦ α.ne_zero i)

end Topological

end LinearConfigurationSpace

/-! ### 2. Generic Configurations and Strict Dual Orthant Sets -/

section GenericAndOrthants

variable {K : Type u} [DivisionRing K] {W : Type v} [AddCommGroup W] [Module K W] {I : Type w}

variable (K) in
/-- An `I`-indexed vector tuple `α : I → W` is `K`-generic if it is pairwise `K`-linearly
independent and every triple of pairwise distinct indices is `K`-linearly independent. -/
def IsGenericLinearConfig (α : I → W) : Prop :=
  IsPairwiseLinearIndependent K α ∧
    ∀ ⦃i j k : I⦄, i ≠ j → j ≠ k → i ≠ k → LinearIndependent K ![α i, α j, α k]

variable (K) in
/-- Definitional expansion of `IsGenericLinearConfig`. -/
theorem isGenericLinearConfig_def (α : I → W) :
    IsGenericLinearConfig K α ↔
      IsPairwiseLinearIndependent K α ∧
        ∀ ⦃i j k : I⦄, i ≠ j → j ≠ k → i ≠ k → LinearIndependent K ![α i, α j, α k] := by
  rfl

/-- An ordered projective configuration `L : OrderedConfigurationSpace (ℙ K W) I` is generic if
every triple of pairwise distinct indices is projectively independent in `ℙ K W`. -/
def IsGenericProjectiveConfig (L : OrderedConfigurationSpace (ℙ K W) I) : Prop :=
  ∀ ⦃i j k : I⦄, i ≠ j → j ≠ k → i ≠ k → Projectivization.Independent ![L i, L j, L k]

/-- Definitional expansion of `IsGenericProjectiveConfig`. -/
theorem isGenericProjectiveConfig_def (L : OrderedConfigurationSpace (ℙ K W) I) :
    IsGenericProjectiveConfig L ↔
      ∀ ⦃i j k : I⦄, i ≠ j → j ≠ k → i ≠ k → Projectivization.Independent ![L i, L j, L k] := by
  rfl

/-- For `α : LinearConfigurationSpace K W I`, its projective image `α.toProjectiveConfig` is
generic in `OrderedConfigurationSpace (ℙ K W) I` if and only if `α` is `K`-generic in `I → W`. -/
@[simp, grind =]
theorem LinearConfigurationSpace.isGenericProjectiveConfig_toProjectiveConfig_iff
    (α : LinearConfigurationSpace K W I) :
    IsGenericProjectiveConfig α.toProjectiveConfig ↔ IsGenericLinearConfig K (α : I → W) := by
  constructor
  · intro h
    refine ⟨α.isPairwiseLinearIndependent, fun i j k hij hjk hik ↦ ?_⟩
    have hind := h hij hjk hik
    rw [Projectivization.independent_iff] at hind
    have hne : ∀ m : Fin 3, (![α i, α j, α k] m : W) ≠ 0 := by
      intro m; fin_cases m <;> exact α.ne_zero _
    choose u hu using fun m : Fin 3 ↦ Projectivization.exists_smul_eq_mk_rep K
      (![α i, α j, α k] m) (hne m)
    have hcomp : (Projectivization.rep ∘ ![α.toProjectiveConfig i, α.toProjectiveConfig j,
        α.toProjectiveConfig k]) = fun m ↦ u m • ![α i, α j, α k] m := by
      ext m
      fin_cases m
      · exact (hu 0).symm
      · exact (hu 1).symm
      · exact (hu 2).symm
    rw [hcomp] at hind
    have hli := hind.units_smul u⁻¹
    convert hli using 1
    ext m
    exact (inv_smul_smul (u m) _).symm
  · intro h i j k hij hjk hik
    have hli := h.2 hij hjk hik
    have hne : ∀ m : Fin 3, (![α i, α j, α k] m : W) ≠ 0 := by
      intro m; fin_cases m <;> exact α.ne_zero _
    have hmk : Projectivization.Independent (fun m : Fin 3 ↦
        Projectivization.mk K (![α i, α j, α k] m) (hne m)) :=
      Projectivization.Independent.mk _ _ hli
    convert hmk using 1
    ext m
    fin_cases m <;> rfl

end GenericAndOrthants

section RealOrthants

variable {W : Type v} [AddCommGroup W] [Module ℝ W] {I : Type w}

/-- Strict dual orthant set `orthantSet α ⊆ Set (I → Bool)` cut out by a family `α : I → W`:
a sign assignment `σ : I → Bool` belongs to `orthantSet α` iff some linear functional
`φ : Module.Dual ℝ W` takes strictly positive values where `σ i = true` and strictly negative
values where `σ i = false`. -/
def orthantSet (α : I → W) : Set (I → Bool) :=
  { σ | ∃ φ : Module.Dual ℝ W, ∀ i, if σ i then 0 < φ (α i) else φ (α i) < 0 }

/-- Definitional expansion of `orthantSet`. -/
theorem orthantSet_def (α : I → W) :
    orthantSet α =
      { σ | ∃ φ : Module.Dual ℝ W, ∀ i, if σ i then 0 < φ (α i) else φ (α i) < 0 } := by
  rfl

@[simp, grind =]
theorem mem_orthantSet_iff {α : I → W} {σ : I → Bool} :
    σ ∈ orthantSet α ↔
      ∃ φ : Module.Dual ℝ W, ∀ i, if σ i then 0 < φ (α i) else φ (α i) < 0 := by
  rfl

/-- Strict negativity of the endpoint determinant product is invariant under change of `3`-element
`ℝ`-basis of `W`. -/
theorem basis_det_mul_neg_iff (b b' : Module.Basis (Fin 3) ℝ W) (u₀ u₁ : Fin 3 → W) :
    b.det u₀ * b.det u₁ < 0 ↔ b'.det u₀ * b'.det u₁ < 0 := by
  let c : ℝ := b'.det b
  have hc : c ≠ 0 := (b'.isUnit_det b).ne_zero
  have hdet (u : Fin 3 → W) : b'.det u = c * b.det u := by
    simpa [c] using DFunLike.congr_fun (b'.det.eq_smul_basis_det b) u
  rw [hdet u₀, hdet u₁, show c * b.det u₀ * (c * b.det u₁) = c ^ 2 * (b.det u₀ * b.det u₁) by ring]
  exact ⟨fun h ↦ mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) h,
    fun h ↦ neg_of_mul_neg_right h (sq_nonneg c)⟩

end RealOrthants

section NormedOrthants

variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {I : Type w} [Finite I]

/-- On a finite-dimensional real normed space `W` and finite index set `I`, for each fixed sign
pattern `σ : I → Bool`, the set `{α : I → W | σ ∈ orthantSet α}` is open in `I → W`. -/
theorem isOpen_setOf_mem_orthantSet (σ : I → Bool) :
    IsOpen { α : I → W | σ ∈ orthantSet α } := by
  have hEq : { α : I → W | σ ∈ orthantSet α } =
      ⋃ φ : Module.Dual ℝ W, ⋂ i : I,
        { α : I → W | if σ i then 0 < φ (α i) else φ (α i) < 0 } := by
    ext α
    simp [mem_orthantSet_iff]
  rw [hEq]
  refine isOpen_iUnion fun φ ↦ isOpen_iInter_of_finite fun i ↦ ?_
  have hcont : Continuous (fun α : I → W ↦ φ (α i)) :=
    φ.continuous_of_finiteDimensional.comp (continuous_apply i)
  by_cases hσ : σ i
  · simp only [hσ, ↓reduceIte]
    exact isOpen_lt continuous_const hcont
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte]
    exact isOpen_lt hcont continuous_const

/-- For any continuous family `F : X → (I → W)` into a finite-dimensional real normed space with
finite `I` and any base point `x₀ : X`, there is an open neighborhood `U` of `x₀` on which
`orthantSet (F x₀) ⊆ orthantSet (F x)`. -/
theorem exists_isOpen_orthantSet_subset {X : Type*} [TopologicalSpace X]
    (F : X → (I → W)) (hF : Continuous F) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, orthantSet (F x₀) ⊆ orthantSet (F x) := by
  refine ⟨⋂ (σ : I → Bool) (_ : σ ∈ orthantSet (F x₀)),
      F ⁻¹' { α : I → W | σ ∈ orthantSet α }, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun σ ↦
      isOpen_iInter_of_finite fun _ ↦ (isOpen_setOf_mem_orthantSet σ).preimage hF
  · exact mem_iInter₂.mpr fun σ hσ ↦ hσ
  · intro x hx σ hσ
    exact (mem_iInter₂.mp hx σ hσ : σ ∈ orthantSet (F x))

end NormedOrthants

/-! ### 3. Elementary Triple Crossings, Wall-Crossing Paths, and Soundness -/

section WallCrossing

variable {W : Type v} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] {I : Type w}

/-- A continuous path `γ : Path α₀ α₁` in `LinearConfigurationSpace ℝ W I` is a generic segment if
every configuration along `γ` is `ℝ`-generic. -/
def IsGenericSegment {α₀ α₁ : LinearConfigurationSpace ℝ W I} (γ : Path α₀ α₁) : Prop :=
  ∀ t : unitInterval, IsGenericLinearConfig ℝ (γ t : I → W)

/-- Definitional expansion of `IsGenericSegment`. -/
theorem isGenericSegment_def {α₀ α₁ : LinearConfigurationSpace ℝ W I} (γ : Path α₀ α₁) :
    IsGenericSegment γ ↔ ∀ t : unitInterval, IsGenericLinearConfig ℝ (γ t : I → W) := by
  rfl

/-- A continuous path `γ : Path α₀ α₁` in `LinearConfigurationSpace ℝ W I` is an elementary triple
crossing of `(i, j, k)` if `i, j, k` are pairwise distinct, `α₀` and `α₁` are `ℝ`-generic, there
exists an interior parameter `t₀ ∈ (0, 1)` where `{i, j, k}` is the unique `ℝ`-linearly dependent
`3`-element subset while `γ t` is `ℝ`-generic for all `t ≠ t₀`, and some `3`-element `ℝ`-basis of
`W` witnesses opposite determinant signs on `(i, j, k)` at the endpoints `α₀` and `α₁`. -/
def IsElementaryTripleCrossing (i j k : I)
    {α₀ α₁ : LinearConfigurationSpace ℝ W I} (γ : Path α₀ α₁) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    IsGenericLinearConfig ℝ (α₀ : I → W) ∧
    IsGenericLinearConfig ℝ (α₁ : I → W) ∧
    (∃ t₀ : unitInterval, (0 : ℝ) < (t₀ : ℝ) ∧ (t₀ : ℝ) < 1 ∧
      (∀ t : unitInterval, t ≠ t₀ → IsGenericLinearConfig ℝ (γ t : I → W)) ∧
      ¬ LinearIndependent ℝ ![γ t₀ i, γ t₀ j, γ t₀ k] ∧
      ∀ ⦃a b c : I⦄, a ≠ b → b ≠ c → a ≠ c →
        ({a, b, c} : Set I) ≠ {i, j, k} →
        LinearIndependent ℝ ![γ t₀ a, γ t₀ b, γ t₀ c]) ∧
    ∃ b : Module.Basis (Fin 3) ℝ W,
      b.det ![α₀ i, α₀ j, α₀ k] * b.det ![α₁ i, α₁ j, α₁ k] < 0

/-- Definitional expansion of `IsElementaryTripleCrossing`. -/
theorem isElementaryTripleCrossing_def (i j k : I)
    {α₀ α₁ : LinearConfigurationSpace ℝ W I} (γ : Path α₀ α₁) :
    IsElementaryTripleCrossing i j k γ ↔
      i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        IsGenericLinearConfig ℝ (α₀ : I → W) ∧
        IsGenericLinearConfig ℝ (α₁ : I → W) ∧
        (∃ t₀ : unitInterval, (0 : ℝ) < (t₀ : ℝ) ∧ (t₀ : ℝ) < 1 ∧
          (∀ t : unitInterval, t ≠ t₀ → IsGenericLinearConfig ℝ (γ t : I → W)) ∧
          ¬ LinearIndependent ℝ ![γ t₀ i, γ t₀ j, γ t₀ k] ∧
          ∀ ⦃a b c : I⦄, a ≠ b → b ≠ c → a ≠ c →
            ({a, b, c} : Set I) ≠ {i, j, k} →
            LinearIndependent ℝ ![γ t₀ a, γ t₀ b, γ t₀ c]) ∧
        ∃ b : Module.Basis (Fin 3) ℝ W,
          b.det ![α₀ i, α₀ j, α₀ k] * b.det ![α₁ i, α₁ j, α₁ k] < 0 := by
  rfl

/-- Formal piecewise-elementary wall-crossing path in `LinearConfigurationSpace ℝ W I`, built from
generic segments, elementary triple crossings, and formal concatenation. -/
inductive WallCrossingPath :
    LinearConfigurationSpace ℝ W I → LinearConfigurationSpace ℝ W I → Type (max v w)
  /-- Single generic segment free of triple linear dependencies. -/
  | generic {α₀ α₁ : LinearConfigurationSpace ℝ W I} (γ : Path α₀ α₁)
      (hγ : IsGenericSegment γ) : WallCrossingPath α₀ α₁
  /-- Single elementary transverse crossing of the triple wall `(i, j, k)`. -/
  | crossing {α₀ α₁ : LinearConfigurationSpace ℝ W I} (γ : Path α₀ α₁) (i j k : I)
      (hγ : IsElementaryTripleCrossing i j k γ) : WallCrossingPath α₀ α₁
  /-- Formal concatenation of two wall-crossing paths. -/
  | trans {α₀ α₁ α₂ : LinearConfigurationSpace ℝ W I}
      (p : WallCrossingPath α₀ α₁) (q : WallCrossingPath α₁ α₂) : WallCrossingPath α₀ α₂

/-- Underlying continuous path `Path α₀ α₁` of a formal `WallCrossingPath`. -/
noncomputable def WallCrossingPath.toPath :
    ∀ {α₀ α₁ : LinearConfigurationSpace ℝ W I}, WallCrossingPath α₀ α₁ → Path α₀ α₁
  | _, _, .generic γ _ => γ
  | _, _, .crossing γ _ _ _ _ => γ
  | _, _, .trans p q => p.toPath.trans q.toPath

@[simp, grind =]
theorem WallCrossingPath.toPath_generic {α₀ α₁ : LinearConfigurationSpace ℝ W I}
    (γ : Path α₀ α₁) (hγ : IsGenericSegment γ) :
    (WallCrossingPath.generic γ hγ).toPath = γ := by
  rfl

@[simp, grind =]
theorem WallCrossingPath.toPath_crossing {α₀ α₁ : LinearConfigurationSpace ℝ W I}
    (γ : Path α₀ α₁) (i j k : I) (hγ : IsElementaryTripleCrossing i j k γ) :
    (WallCrossingPath.crossing γ i j k hγ).toPath = γ := by
  rfl

@[simp, grind =]
theorem WallCrossingPath.toPath_trans {α₀ α₁ α₂ : LinearConfigurationSpace ℝ W I}
    (p : WallCrossingPath α₀ α₁) (q : WallCrossingPath α₁ α₂) :
    (WallCrossingPath.trans p q).toPath = p.toPath.trans q.toPath := by
  rfl

/-- Every `WallCrossingPath` starts at an `ℝ`-generic configuration. -/
theorem WallCrossingPath.isGenericLinearConfig_left
    {α₀ α₁ : LinearConfigurationSpace ℝ W I} (p : WallCrossingPath α₀ α₁) :
    IsGenericLinearConfig ℝ (α₀ : I → W) := by
  induction p with
  | generic γ hγ => simpa using hγ 0
  | crossing _ _ _ _ hγ => exact hγ.2.2.2.1
  | trans p _ ih => exact ih

/-- Every `WallCrossingPath` ends at an `ℝ`-generic configuration. -/
theorem WallCrossingPath.isGenericLinearConfig_right
    {α₀ α₁ : LinearConfigurationSpace ℝ W I} (p : WallCrossingPath α₀ α₁) :
    IsGenericLinearConfig ℝ (α₁ : I → W) := by
  induction p with
  | generic γ hγ => simpa using hγ 1
  | crossing _ _ _ _ hγ => exact hγ.2.2.2.2.1
  | trans _ q _ ih => exact ih

/-- Bottom edge `t ↦ Q (t, 0)` of a continuous square `Q : C(I × I, X)`. -/
def squareBotEdge {X : Type*} [TopologicalSpace X] (Q : C(unitInterval × unitInterval, X)) :
    Path (Q (0, 0)) (Q (1, 0)) where
  toFun t := Q (t, 0)
  continuous_toFun := Q.continuous.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

/-- Right edge `s ↦ Q (1, s)` of a continuous square `Q : C(I × I, X)`. -/
def squareRightEdge {X : Type*} [TopologicalSpace X] (Q : C(unitInterval × unitInterval, X)) :
    Path (Q (1, 0)) (Q (1, 1)) where
  toFun s := Q (1, s)
  continuous_toFun := Q.continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := rfl

/-- Left edge `s ↦ Q (0, s)` of a continuous square `Q : C(I × I, X)`. -/
def squareLeftEdge {X : Type*} [TopologicalSpace X] (Q : C(unitInterval × unitInterval, X)) :
    Path (Q (0, 0)) (Q (0, 1)) where
  toFun s := Q (0, s)
  continuous_toFun := Q.continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := rfl

/-- Top edge `t ↦ Q (t, 1)` of a continuous square `Q : C(I × I, X)`. -/
def squareTopEdge {X : Type*} [TopologicalSpace X] (Q : C(unitInterval × unitInterval, X)) :
    Path (Q (0, 1)) (Q (1, 1)) where
  toFun t := Q (t, 1)
  continuous_toFun := Q.continuous.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

@[simp, grind =]
theorem squareBotEdge_apply {X : Type*} [TopologicalSpace X]
    (Q : C(unitInterval × unitInterval, X)) (t : unitInterval) :
    squareBotEdge Q t = Q (t, 0) := by
  rfl

@[simp, grind =]
theorem squareRightEdge_apply {X : Type*} [TopologicalSpace X]
    (Q : C(unitInterval × unitInterval, X)) (s : unitInterval) :
    squareRightEdge Q s = Q (1, s) := by
  rfl

@[simp, grind =]
theorem squareLeftEdge_apply {X : Type*} [TopologicalSpace X]
    (Q : C(unitInterval × unitInterval, X)) (s : unitInterval) :
    squareLeftEdge Q s = Q (0, s) := by
  rfl

@[simp, grind =]
theorem squareTopEdge_apply {X : Type*} [TopologicalSpace X]
    (Q : C(unitInterval × unitInterval, X)) (t : unitInterval) :
    squareTopEdge Q t = Q (t, 1) := by
  rfl

/-- Transverse double-crossing square for triples `(i₁, j₁, k₁)` and `(i₂, j₂, k₂)` sharing at
most one index, with elementary boundary crossings and interior locus `(t_*, s_*)` where both
triples are linearly dependent, no third `3`-subset is linearly dependent, and strict orthants at
`(t_*, s_*)` persist across the square. -/
def IsDoubleCrossingSquare (i₁ j₁ k₁ i₂ j₂ k₂ : I)
    (Q : C(unitInterval × unitInterval, LinearConfigurationSpace ℝ W I)) : Prop :=
  (∀ x y : I, x ∈ ({i₁, j₁, k₁} : Set I) → x ∈ ({i₂, j₂, k₂} : Set I) →
      y ∈ ({i₁, j₁, k₁} : Set I) → y ∈ ({i₂, j₂, k₂} : Set I) → x = y) ∧
    IsElementaryTripleCrossing i₁ j₁ k₁ (squareBotEdge Q) ∧
    IsElementaryTripleCrossing i₂ j₂ k₂ (squareRightEdge Q) ∧
    IsElementaryTripleCrossing i₂ j₂ k₂ (squareLeftEdge Q) ∧
    IsElementaryTripleCrossing i₁ j₁ k₁ (squareTopEdge Q) ∧
    ∃ t₀ s₀ : unitInterval, (0 : ℝ) < (t₀ : ℝ) ∧ (t₀ : ℝ) < 1 ∧
      (0 : ℝ) < (s₀ : ℝ) ∧ (s₀ : ℝ) < 1 ∧
      (∀ s : unitInterval,
        ¬ LinearIndependent ℝ ![Q (t₀, s) i₁, Q (t₀, s) j₁, Q (t₀, s) k₁]) ∧
      (∀ t : unitInterval,
        ¬ LinearIndependent ℝ ![Q (t, s₀) i₂, Q (t, s₀) j₂, Q (t, s₀) k₂]) ∧
      (∀ ⦃a b c : I⦄, a ≠ b → b ≠ c → a ≠ c →
        ({a, b, c} : Set I) ≠ {i₁, j₁, k₁} → ({a, b, c} : Set I) ≠ {i₂, j₂, k₂} →
        LinearIndependent ℝ ![Q (t₀, s₀) a, Q (t₀, s₀) b, Q (t₀, s₀) c]) ∧
      ∀ p : unitInterval × unitInterval,
        orthantSet (Q (t₀, s₀) : I → W) ⊆ orthantSet (Q p : I → W)

/-- Definitional expansion of `IsDoubleCrossingSquare`. -/
theorem isDoubleCrossingSquare_def (i₁ j₁ k₁ i₂ j₂ k₂ : I)
    (Q : C(unitInterval × unitInterval, LinearConfigurationSpace ℝ W I)) :
    IsDoubleCrossingSquare i₁ j₁ k₁ i₂ j₂ k₂ Q ↔
      (∀ x y : I, x ∈ ({i₁, j₁, k₁} : Set I) → x ∈ ({i₂, j₂, k₂} : Set I) →
          y ∈ ({i₁, j₁, k₁} : Set I) → y ∈ ({i₂, j₂, k₂} : Set I) → x = y) ∧
        IsElementaryTripleCrossing i₁ j₁ k₁ (squareBotEdge Q) ∧
        IsElementaryTripleCrossing i₂ j₂ k₂ (squareRightEdge Q) ∧
        IsElementaryTripleCrossing i₂ j₂ k₂ (squareLeftEdge Q) ∧
        IsElementaryTripleCrossing i₁ j₁ k₁ (squareTopEdge Q) ∧
        ∃ t₀ s₀ : unitInterval, (0 : ℝ) < (t₀ : ℝ) ∧ (t₀ : ℝ) < 1 ∧
          (0 : ℝ) < (s₀ : ℝ) ∧ (s₀ : ℝ) < 1 ∧
          (∀ s : unitInterval,
            ¬ LinearIndependent ℝ ![Q (t₀, s) i₁, Q (t₀, s) j₁, Q (t₀, s) k₁]) ∧
          (∀ t : unitInterval,
            ¬ LinearIndependent ℝ ![Q (t, s₀) i₂, Q (t, s₀) j₂, Q (t, s₀) k₂]) ∧
          (∀ ⦃a b c : I⦄, a ≠ b → b ≠ c → a ≠ c →
            ({a, b, c} : Set I) ≠ {i₁, j₁, k₁} → ({a, b, c} : Set I) ≠ {i₂, j₂, k₂} →
            LinearIndependent ℝ ![Q (t₀, s₀) a, Q (t₀, s₀) b, Q (t₀, s₀) c]) ∧
          ∀ p : unitInterval × unitInterval,
            orthantSet (Q (t₀, s₀) : I → W) ⊆ orthantSet (Q p : I → W) := by
  rfl

theorem IsDoubleCrossingSquare.bot {i₁ j₁ k₁ i₂ j₂ k₂ : I}
    {Q : C(unitInterval × unitInterval, LinearConfigurationSpace ℝ W I)}
    (hQ : IsDoubleCrossingSquare i₁ j₁ k₁ i₂ j₂ k₂ Q) :
    IsElementaryTripleCrossing i₁ j₁ k₁ (squareBotEdge Q) :=
  hQ.2.1

theorem IsDoubleCrossingSquare.right {i₁ j₁ k₁ i₂ j₂ k₂ : I}
    {Q : C(unitInterval × unitInterval, LinearConfigurationSpace ℝ W I)}
    (hQ : IsDoubleCrossingSquare i₁ j₁ k₁ i₂ j₂ k₂ Q) :
    IsElementaryTripleCrossing i₂ j₂ k₂ (squareRightEdge Q) :=
  hQ.2.2.1

theorem IsDoubleCrossingSquare.left {i₁ j₁ k₁ i₂ j₂ k₂ : I}
    {Q : C(unitInterval × unitInterval, LinearConfigurationSpace ℝ W I)}
    (hQ : IsDoubleCrossingSquare i₁ j₁ k₁ i₂ j₂ k₂ Q) :
    IsElementaryTripleCrossing i₂ j₂ k₂ (squareLeftEdge Q) :=
  hQ.2.2.2.1

theorem IsDoubleCrossingSquare.top {i₁ j₁ k₁ i₂ j₂ k₂ : I}
    {Q : C(unitInterval × unitInterval, LinearConfigurationSpace ℝ W I)}
    (hQ : IsDoubleCrossingSquare i₁ j₁ k₁ i₂ j₂ k₂ Q) :
    IsElementaryTripleCrossing i₁ j₁ k₁ (squareTopEdge Q) :=
  hQ.2.2.2.2.1

/-- Quadruple-incidence bigon for four pairwise distinct indices `i, j, k, l`, relating the two
opposite `4`-step elementary crossing sequences around a parameter `p_*` where `{i, j, k, l}` span
a `2`-dimensional plane, no triple outside `{i, j, k, l}` is linearly dependent, and
`orthantSet (H p_*) ⊆ orthantSet α₀`. -/
def IsQuadrupleCrossing (i j k l : I)
    {α₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ : LinearConfigurationSpace ℝ W I}
    (γ₁ : Path α₀ α₁) (γ₂ : Path α₁ α₂) (γ₃ : Path α₂ α₃) (γ₄ : Path α₃ α₄)
    (δ₁ : Path α₀ β₁) (δ₂ : Path β₁ β₂) (δ₃ : Path β₂ β₃) (δ₄ : Path β₃ α₄) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    IsElementaryTripleCrossing i j k γ₁ ∧
    IsElementaryTripleCrossing i j l γ₂ ∧
    IsElementaryTripleCrossing i k l γ₃ ∧
    IsElementaryTripleCrossing j k l γ₄ ∧
    IsElementaryTripleCrossing j k l δ₁ ∧
    IsElementaryTripleCrossing i k l δ₂ ∧
    IsElementaryTripleCrossing i j l δ₃ ∧
    IsElementaryTripleCrossing i j k δ₄ ∧
    ∃ H : ((γ₁.trans γ₂).trans (γ₃.trans γ₄)).Homotopy ((δ₁.trans δ₂).trans (δ₃.trans δ₄)),
      ∃ p₀ : unitInterval × unitInterval,
        ¬ LinearIndependent ℝ ![H p₀ i, H p₀ j, H p₀ k] ∧
        ¬ LinearIndependent ℝ ![H p₀ i, H p₀ j, H p₀ l] ∧
        (∀ ⦃a b c : I⦄, a ≠ b → b ≠ c → a ≠ c →
          ¬ (({a, b, c} : Set I) ⊆ {i, j, k, l}) →
          LinearIndependent ℝ ![H p₀ a, H p₀ b, H p₀ c]) ∧
        orthantSet (H p₀ : I → W) ⊆ orthantSet (α₀ : I → W)

/-- Definitional expansion of `IsQuadrupleCrossing`. -/
theorem isQuadrupleCrossing_def (i j k l : I)
    {α₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ : LinearConfigurationSpace ℝ W I}
    (γ₁ : Path α₀ α₁) (γ₂ : Path α₁ α₂) (γ₃ : Path α₂ α₃) (γ₄ : Path α₃ α₄)
    (δ₁ : Path α₀ β₁) (δ₂ : Path β₁ β₂) (δ₃ : Path β₂ β₃) (δ₄ : Path β₃ α₄) :
    IsQuadrupleCrossing i j k l γ₁ γ₂ γ₃ γ₄ δ₁ δ₂ δ₃ δ₄ ↔
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        IsElementaryTripleCrossing i j k γ₁ ∧
        IsElementaryTripleCrossing i j l γ₂ ∧
        IsElementaryTripleCrossing i k l γ₃ ∧
        IsElementaryTripleCrossing j k l γ₄ ∧
        IsElementaryTripleCrossing j k l δ₁ ∧
        IsElementaryTripleCrossing i k l δ₂ ∧
        IsElementaryTripleCrossing i j l δ₃ ∧
        IsElementaryTripleCrossing i j k δ₄ ∧
        ∃ H : ((γ₁.trans γ₂).trans (γ₃.trans γ₄)).Homotopy ((δ₁.trans δ₂).trans (δ₃.trans δ₄)),
          ∃ p₀ : unitInterval × unitInterval,
            ¬ LinearIndependent ℝ ![H p₀ i, H p₀ j, H p₀ k] ∧
            ¬ LinearIndependent ℝ ![H p₀ i, H p₀ j, H p₀ l] ∧
            (∀ ⦃a b c : I⦄, a ≠ b → b ≠ c → a ≠ c →
              ¬ (({a, b, c} : Set I) ⊆ {i, j, k, l}) →
              LinearIndependent ℝ ![H p₀ a, H p₀ b, H p₀ c]) ∧
            orthantSet (H p₀ : I → W) ⊆ orthantSet (α₀ : I → W) := by
  rfl

theorem IsQuadrupleCrossing.first_a {i j k l : I}
    {α₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ : LinearConfigurationSpace ℝ W I}
    {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂} {γ₃ : Path α₂ α₃} {γ₄ : Path α₃ α₄}
    {δ₁ : Path α₀ β₁} {δ₂ : Path β₁ β₂} {δ₃ : Path β₂ β₃} {δ₄ : Path β₃ α₄}
    (h : IsQuadrupleCrossing i j k l γ₁ γ₂ γ₃ γ₄ δ₁ δ₂ δ₃ δ₄) :
    IsElementaryTripleCrossing i j k γ₁ :=
  h.2.2.2.2.2.2.1

theorem IsQuadrupleCrossing.second_a {i j k l : I}
    {α₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ : LinearConfigurationSpace ℝ W I}
    {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂} {γ₃ : Path α₂ α₃} {γ₄ : Path α₃ α₄}
    {δ₁ : Path α₀ β₁} {δ₂ : Path β₁ β₂} {δ₃ : Path β₂ β₃} {δ₄ : Path β₃ α₄}
    (h : IsQuadrupleCrossing i j k l γ₁ γ₂ γ₃ γ₄ δ₁ δ₂ δ₃ δ₄) :
    IsElementaryTripleCrossing i j l γ₂ :=
  h.2.2.2.2.2.2.2.1

theorem IsQuadrupleCrossing.third_a {i j k l : I}
    {α₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ : LinearConfigurationSpace ℝ W I}
    {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂} {γ₃ : Path α₂ α₃} {γ₄ : Path α₃ α₄}
    {δ₁ : Path α₀ β₁} {δ₂ : Path β₁ β₂} {δ₃ : Path β₂ β₃} {δ₄ : Path β₃ α₄}
    (h : IsQuadrupleCrossing i j k l γ₁ γ₂ γ₃ γ₄ δ₁ δ₂ δ₃ δ₄) :
    IsElementaryTripleCrossing i k l γ₃ :=
  h.2.2.2.2.2.2.2.2.1

theorem IsQuadrupleCrossing.fourth_a {i j k l : I}
    {α₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ : LinearConfigurationSpace ℝ W I}
    {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂} {γ₃ : Path α₂ α₃} {γ₄ : Path α₃ α₄}
    {δ₁ : Path α₀ β₁} {δ₂ : Path β₁ β₂} {δ₃ : Path β₂ β₃} {δ₄ : Path β₃ α₄}
    (h : IsQuadrupleCrossing i j k l γ₁ γ₂ γ₃ γ₄ δ₁ δ₂ δ₃ δ₄) :
    IsElementaryTripleCrossing j k l γ₄ :=
  h.2.2.2.2.2.2.2.2.2.1

theorem IsQuadrupleCrossing.first_b {i j k l : I}
    {α₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ : LinearConfigurationSpace ℝ W I}
    {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂} {γ₃ : Path α₂ α₃} {γ₄ : Path α₃ α₄}
    {δ₁ : Path α₀ β₁} {δ₂ : Path β₁ β₂} {δ₃ : Path β₂ β₃} {δ₄ : Path β₃ α₄}
    (h : IsQuadrupleCrossing i j k l γ₁ γ₂ γ₃ γ₄ δ₁ δ₂ δ₃ δ₄) :
    IsElementaryTripleCrossing j k l δ₁ :=
  h.2.2.2.2.2.2.2.2.2.2.1

theorem IsQuadrupleCrossing.second_b {i j k l : I}
    {α₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ : LinearConfigurationSpace ℝ W I}
    {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂} {γ₃ : Path α₂ α₃} {γ₄ : Path α₃ α₄}
    {δ₁ : Path α₀ β₁} {δ₂ : Path β₁ β₂} {δ₃ : Path β₂ β₃} {δ₄ : Path β₃ α₄}
    (h : IsQuadrupleCrossing i j k l γ₁ γ₂ γ₃ γ₄ δ₁ δ₂ δ₃ δ₄) :
    IsElementaryTripleCrossing i k l δ₂ :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

theorem IsQuadrupleCrossing.third_b {i j k l : I}
    {α₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ : LinearConfigurationSpace ℝ W I}
    {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂} {γ₃ : Path α₂ α₃} {γ₄ : Path α₃ α₄}
    {δ₁ : Path α₀ β₁} {δ₂ : Path β₁ β₂} {δ₃ : Path β₂ β₃} {δ₄ : Path β₃ α₄}
    (h : IsQuadrupleCrossing i j k l γ₁ γ₂ γ₃ γ₄ δ₁ δ₂ δ₃ δ₄) :
    IsElementaryTripleCrossing i j l δ₃ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem IsQuadrupleCrossing.fourth_b {i j k l : I}
    {α₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ : LinearConfigurationSpace ℝ W I}
    {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂} {γ₃ : Path α₂ α₃} {γ₄ : Path α₃ α₄}
    {δ₁ : Path α₀ β₁} {δ₂ : Path β₁ β₂} {δ₃ : Path β₂ β₃} {δ₄ : Path β₃ α₄}
    (h : IsQuadrupleCrossing i j k l γ₁ γ₂ γ₃ γ₄ δ₁ δ₂ δ₃ δ₄) :
    IsElementaryTripleCrossing i j k δ₄ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem IsQuadrupleCrossing.homotopic {i j k l : I}
    {α₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ : LinearConfigurationSpace ℝ W I}
    {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂} {γ₃ : Path α₂ α₃} {γ₄ : Path α₃ α₄}
    {δ₁ : Path α₀ β₁} {δ₂ : Path β₁ β₂} {δ₃ : Path β₂ β₃} {δ₄ : Path β₃ α₄}
    (h : IsQuadrupleCrossing i j k l γ₁ γ₂ γ₃ γ₄ δ₁ δ₂ δ₃ δ₄) :
    ((γ₁.trans γ₂).trans (γ₃.trans γ₄)).Homotopic ((δ₁.trans δ₂).trans (δ₃.trans δ₄)) :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.choose⟩

/-- Elementary wall-crossing homotopy equivalence relation on `WallCrossingPath α₀ α₁`, generated
by reparametrization/collar moves, index permutations, fold cancellation, transverse
double-crossing commutation, and quadruple-incidence bigons. -/
inductive WallCrossingHomotopic :
    ∀ {α₀ α₁ : LinearConfigurationSpace ℝ W I},
      WallCrossingPath α₀ α₁ → WallCrossingPath α₀ α₁ → Prop
  /-- Reflexivity of wall-crossing homotopy. -/
  | refl {α₀ α₁ : LinearConfigurationSpace ℝ W I} (p : WallCrossingPath α₀ α₁) :
      WallCrossingHomotopic p p
  /-- Symmetry of wall-crossing homotopy. -/
  | symm {α₀ α₁ : LinearConfigurationSpace ℝ W I} {p q : WallCrossingPath α₀ α₁} :
      WallCrossingHomotopic p q → WallCrossingHomotopic q p
  /-- Transitivity of wall-crossing homotopy. -/
  | trans {α₀ α₁ : LinearConfigurationSpace ℝ W I} {p q r : WallCrossingPath α₀ α₁} :
      WallCrossingHomotopic p q → WallCrossingHomotopic q r → WallCrossingHomotopic p r
  /-- Congruence of formal concatenation. -/
  | congr_trans {α₀ α₁ α₂ : LinearConfigurationSpace ℝ W I}
      {p₁ p₂ : WallCrossingPath α₀ α₁} {q₁ q₂ : WallCrossingPath α₁ α₂} :
      WallCrossingHomotopic p₁ p₂ → WallCrossingHomotopic q₁ q₂ →
      WallCrossingHomotopic (p₁.trans q₁) (p₂.trans q₂)
  /-- Associativity of formal concatenation. -/
  | trans_assoc {α₀ α₁ α₂ α₃ : LinearConfigurationSpace ℝ W I}
      (p : WallCrossingPath α₀ α₁) (q : WallCrossingPath α₁ α₂) (r : WallCrossingPath α₂ α₃) :
      WallCrossingHomotopic ((p.trans q).trans r) (p.trans (q.trans r))
  /-- Left unit law for concatenating a constant generic segment. -/
  | refl_trans {α₀ α₁ : LinearConfigurationSpace ℝ W I}
      (h₀ : IsGenericSegment (Path.refl α₀)) (p : WallCrossingPath α₀ α₁) :
      WallCrossingHomotopic ((WallCrossingPath.generic (Path.refl α₀) h₀).trans p) p
  /-- Right unit law for concatenating a constant generic segment. -/
  | trans_refl {α₀ α₁ : LinearConfigurationSpace ℝ W I}
      (p : WallCrossingPath α₀ α₁) (h₁ : IsGenericSegment (Path.refl α₁)) :
      WallCrossingHomotopic (p.trans (WallCrossingPath.generic (Path.refl α₁) h₁)) p
  /-- Relative path homotopy between two generic segments. -/
  | generic_homotopic {α₀ α₁ : LinearConfigurationSpace ℝ W I}
      {γ₁ γ₂ : Path α₀ α₁} (h₁ : IsGenericSegment γ₁) (h₂ : IsGenericSegment γ₂) :
      γ₁.Homotopic γ₂ →
      WallCrossingHomotopic (.generic γ₁ h₁) (.generic γ₂ h₂)
  /-- Fusion of two consecutive generic segments into one concatenated generic segment. -/
  | generic_trans {α₀ α₁ α₂ : LinearConfigurationSpace ℝ W I}
      {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂}
      (h₁ : IsGenericSegment γ₁) (h₂ : IsGenericSegment γ₂)
      (h₁₂ : IsGenericSegment (γ₁.trans γ₂)) :
      WallCrossingHomotopic ((WallCrossingPath.generic γ₁ h₁).trans (.generic γ₂ h₂))
        (.generic (γ₁.trans γ₂) h₁₂)
  /-- Relative path homotopy between two elementary crossings of the same index triple. -/
  | crossing_homotopic {α₀ α₁ : LinearConfigurationSpace ℝ W I}
      {γ₁ γ₂ : Path α₀ α₁} {i j k : I}
      (h₁ : IsElementaryTripleCrossing i j k γ₁) (h₂ : IsElementaryTripleCrossing i j k γ₂) :
      γ₁.Homotopic γ₂ →
      WallCrossingHomotopic (.crossing γ₁ i j k h₁) (.crossing γ₂ i j k h₂)
  /-- Absorption of a left generic collar into an elementary crossing. -/
  | generic_trans_crossing {α₀ α₁ α₂ : LinearConfigurationSpace ℝ W I}
      {γ₀ : Path α₀ α₁} {γ₁ : Path α₁ α₂} {i j k : I}
      (h₀ : IsGenericSegment γ₀) (h₁ : IsElementaryTripleCrossing i j k γ₁)
      (h₀₁ : IsElementaryTripleCrossing i j k (γ₀.trans γ₁)) :
      WallCrossingHomotopic ((WallCrossingPath.generic γ₀ h₀).trans (.crossing γ₁ i j k h₁))
        (.crossing (γ₀.trans γ₁) i j k h₀₁)
  /-- Absorption of a right generic collar into an elementary crossing. -/
  | crossing_trans_generic {α₀ α₁ α₂ : LinearConfigurationSpace ℝ W I}
      {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂} {i j k : I}
      (h₁ : IsElementaryTripleCrossing i j k γ₁) (h₂ : IsGenericSegment γ₂)
      (h₁₂ : IsElementaryTripleCrossing i j k (γ₁.trans γ₂)) :
      WallCrossingHomotopic ((WallCrossingPath.crossing γ₁ i j k h₁).trans (.generic γ₂ h₂))
        (.crossing (γ₁.trans γ₂) i j k h₁₂)
  /-- Transposition of the first two indices in an elementary triple crossing. -/
  | crossing_perm_12 {α₀ α₁ : LinearConfigurationSpace ℝ W I}
      {γ : Path α₀ α₁} {i j k : I}
      (h₁ : IsElementaryTripleCrossing i j k γ) (h₂ : IsElementaryTripleCrossing j i k γ) :
      WallCrossingHomotopic (.crossing γ i j k h₁) (.crossing γ j i k h₂)
  /-- Transposition of the last two indices in an elementary triple crossing. -/
  | crossing_perm_23 {α₀ α₁ : LinearConfigurationSpace ℝ W I}
      {γ : Path α₀ α₁} {i j k : I}
      (h₁ : IsElementaryTripleCrossing i j k γ) (h₂ : IsElementaryTripleCrossing i k j γ) :
      WallCrossingHomotopic (.crossing γ i j k h₁) (.crossing γ i k j h₂)
  /-- Fold / back-and-forth cancellation of two consecutive crossings of `(i, j, k)` whose
  concatenation is relative-path-homotopic to a generic segment. -/
  | fold_cancel {α₀ α₁ α₂ : LinearConfigurationSpace ℝ W I}
      {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂} {η : Path α₀ α₂} {i j k : I}
      (h₁ : IsElementaryTripleCrossing i j k γ₁) (h₂ : IsElementaryTripleCrossing i j k γ₂)
      (hη : IsGenericSegment η) :
      (γ₁.trans γ₂).Homotopic η →
      WallCrossingHomotopic
        ((WallCrossingPath.crossing γ₁ i j k h₁).trans (.crossing γ₂ i j k h₂))
        (.generic η hη)
  /-- Commutation of two elementary crossings across a transverse double-crossing square. -/
  | comm_double_crossing {i₁ j₁ k₁ i₂ j₂ k₂ : I}
      (Q : C(unitInterval × unitInterval, LinearConfigurationSpace ℝ W I))
      (hQ : IsDoubleCrossingSquare i₁ j₁ k₁ i₂ j₂ k₂ Q) :
      WallCrossingHomotopic
        ((WallCrossingPath.crossing (squareBotEdge Q) i₁ j₁ k₁ hQ.bot).trans
          (.crossing (squareRightEdge Q) i₂ j₂ k₂ hQ.right))
        ((WallCrossingPath.crossing (squareLeftEdge Q) i₂ j₂ k₂ hQ.left).trans
          (.crossing (squareTopEdge Q) i₁ j₁ k₁ hQ.top))
  /-- Octagonal / `4`-move relation around a quadruple-incidence bigon. -/
  | quadruple_crossing {i j k l : I}
      {α₀ α₁ α₂ α₃ α₄ β₁ β₂ β₃ : LinearConfigurationSpace ℝ W I}
      {γ₁ : Path α₀ α₁} {γ₂ : Path α₁ α₂} {γ₃ : Path α₂ α₃} {γ₄ : Path α₃ α₄}
      {δ₁ : Path α₀ β₁} {δ₂ : Path β₁ β₂} {δ₃ : Path β₂ β₃} {δ₄ : Path β₃ α₄}
      (h : IsQuadrupleCrossing i j k l γ₁ γ₂ γ₃ γ₄ δ₁ δ₂ δ₃ δ₄) :
      WallCrossingHomotopic
        (((WallCrossingPath.crossing γ₁ i j k h.first_a).trans
            (.crossing γ₂ i j l h.second_a)).trans
          ((WallCrossingPath.crossing γ₃ i k l h.third_a).trans
            (.crossing γ₄ j k l h.fourth_a)))
        (((WallCrossingPath.crossing δ₁ j k l h.first_b).trans
            (.crossing δ₂ i k l h.second_b)).trans
          ((WallCrossingPath.crossing δ₃ i j l h.third_b).trans
            (.crossing δ₄ i j k h.fourth_b)))

private def unitIntervalConvexCombo (u a b : unitInterval) : unitInterval :=
  ⟨(1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (b : ℝ), by
    constructor
    · nlinarith [u.2.1, u.2.2, a.2.1, b.2.1]
    · have h1 : (1 - (u : ℝ)) * (a : ℝ) ≤ 1 - (u : ℝ) :=
        mul_le_of_le_one_right (sub_nonneg.mpr u.2.2) a.2.2
      have h2 : (u : ℝ) * (b : ℝ) ≤ (u : ℝ) := mul_le_of_le_one_right u.2.1 b.2.2
      linarith⟩

private lemma continuous_unitIntervalConvexCombo :
    Continuous (fun p : unitInterval × unitInterval × unitInterval ↦
      unitIntervalConvexCombo p.1 p.2.1 p.2.2) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- For any continuous square `Q : C(I × I, X)`, the lower-right boundary concatenation
`(squareBotEdge Q).trans (squareRightEdge Q)` is path-homotopic relative to `{0, 1}` to the
upper-left boundary concatenation `(squareLeftEdge Q).trans (squareTopEdge Q)`. -/
theorem squareBoundary_homotopic {X : Type*} [TopologicalSpace X]
    (Q : C(unitInterval × unitInterval, X)) :
    ((squareBotEdge Q).trans (squareRightEdge Q)).Homotopic
      ((squareLeftEdge Q).trans (squareTopEdge Q)) := by
  let p₁ : Path ((0 : unitInterval), (0 : unitInterval)) (1, 1) :=
    (squareBotEdge (.id _)).trans (squareRightEdge (.id _))
  let p₂ : Path ((0 : unitInterval), (0 : unitInterval)) (1, 1) :=
    (squareLeftEdge (.id _)).trans (squareTopEdge (.id _))
  have hp : p₁.Homotopic p₂ := by
    refine ⟨{
      toFun := fun ut ↦
        (unitIntervalConvexCombo ut.1 (p₁ ut.2).1 (p₂ ut.2).1,
         unitIntervalConvexCombo ut.1 (p₁ ut.2).2 (p₂ ut.2).2)
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact continuous_unitIntervalConvexCombo.comp
            (continuous_fst.prodMk
              (((continuous_fst.comp p₁.continuous).comp continuous_snd).prodMk
                ((continuous_fst.comp p₂.continuous).comp continuous_snd)))
        · exact continuous_unitIntervalConvexCombo.comp
            (continuous_fst.prodMk
              (((continuous_snd.comp p₁.continuous).comp continuous_snd).prodMk
                ((continuous_snd.comp p₂.continuous).comp continuous_snd)))
      map_zero_left := fun t ↦ by
        ext <;> simp [unitIntervalConvexCombo]
      map_one_left := fun t ↦ by
        ext <;> simp [unitIntervalConvexCombo]
      prop' := fun u t ht ↦ by
        rcases ht with rfl | rfl
        · change (unitIntervalConvexCombo u (p₁ 0).1 (p₂ 0).1,
              unitIntervalConvexCombo u (p₁ 0).2 (p₂ 0).2) = p₁ 0
          rw [p₁.source, p₂.source]
          ext <;> simp [unitIntervalConvexCombo]
        · change (unitIntervalConvexCombo u (p₁ 1).1 (p₂ 1).1,
              unitIntervalConvexCombo u (p₁ 1).2 (p₂ 1).2) = p₁ 1
          rw [p₁.target, p₂.target]
          ext <;> simp [unitIntervalConvexCombo] }⟩
  have hmap₁ : p₁.map Q.continuous = (squareBotEdge Q).trans (squareRightEdge Q) := by
    ext t
    have ht : p₁ t = ((squareBotEdge (.id _)).trans (squareRightEdge (.id _))) t := rfl
    change Q (p₁ t) = ((squareBotEdge Q).trans (squareRightEdge Q)) t
    rw [ht, Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  have hmap₂ : p₂.map Q.continuous = (squareLeftEdge Q).trans (squareTopEdge Q) := by
    ext t
    have ht : p₂ t = ((squareLeftEdge (.id _)).trans (squareTopEdge (.id _))) t := rfl
    change Q (p₂ t) = ((squareLeftEdge Q).trans (squareTopEdge Q)) t
    rw [ht, Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  rw [← hmap₁, ← hmap₂]
  exact hp.map Q

/-- **Topological soundness of wall-crossing homotopy**: whenever `WallCrossingHomotopic p q`
holds, the underlying continuous paths `p.toPath` and `q.toPath` are path-homotopic relative to
`{0, 1}` in `LinearConfigurationSpace ℝ W I`. -/
theorem WallCrossingHomotopic.toPath_homotopic
    {α₀ α₁ : LinearConfigurationSpace ℝ W I} {p q : WallCrossingPath α₀ α₁}
    (h : WallCrossingHomotopic p q) :
    p.toPath.Homotopic q.toPath := by
  induction h with
  | refl p => exact Path.Homotopic.refl p.toPath
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr_trans _ _ ih₁ ih₂ => exact ih₁.hcomp ih₂
  | trans_assoc p q r => exact ⟨Path.Homotopy.transAssoc p.toPath q.toPath r.toPath⟩
  | refl_trans _ p => exact ⟨Path.Homotopy.reflTrans p.toPath⟩
  | trans_refl p _ => exact ⟨Path.Homotopy.transRefl p.toPath⟩
  | generic_homotopic _ _ hhom => exact hhom
  | generic_trans _ _ _ => exact Path.Homotopic.refl _
  | crossing_homotopic _ _ hhom => exact hhom
  | generic_trans_crossing _ _ _ => exact Path.Homotopic.refl _
  | crossing_trans_generic _ _ _ => exact Path.Homotopic.refl _
  | crossing_perm_12 _ _ => exact Path.Homotopic.refl _
  | crossing_perm_23 _ _ => exact Path.Homotopic.refl _
  | fold_cancel _ _ _ hhom => exact hhom
  | comm_double_crossing Q _ => exact squareBoundary_homotopic Q
  | quadruple_crossing hQ => exact hQ.homotopic

end WallCrossing

end Topology
