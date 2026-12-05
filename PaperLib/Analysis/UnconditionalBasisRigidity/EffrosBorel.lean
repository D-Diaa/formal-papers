module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import TauCeti.SetTheory.Descriptive.EZero

import PaperLib.Analysis.UnconditionalBasisRigidity.Tightness

/-!
# Effros Borel Space, Dimension Measurability, and Ergodic Banach Spaces

This module develops the Effros Borel space $SB(X)$ of closed linear subspaces of a normed vector
space, Borel measurability of finite- and infinite-dimensional subspaces, the Borel isomorphism
relation on separable Hilbert spaces $\ell^2(\mathbb{N}, \mathbb{K})$, ergodic Banach spaces in
the sense of Ferenczi–Rosendal (`E₀ ≤_B ≃_{SB(X)}`), obstructions to ergodicity, and the
Ferenczi–Rosendal ergodicity conjecture:

1. **Effros Borel space $SB(X)$**: `PaperLib.NormedSpace.ClosedSubspace 𝕜 X`, its `SetLike` and
   `Submodule 𝕜 X` coercions, `bot`/`top`, generating sets `effrosBasicSet U`, the Effros Borel
   `MeasurableSpace` instance, functoriality `mapCLE` under continuous linear equivalences, the
   isomorphism relation `isRel` and setoid `isSetoid`, and Borelness predicate
   `IsBorelIsomorphismRelation` with one-dimensional and subsingleton witnesses.
2. **Dimension measurability**: over a complete nontrivially normed field `𝕜` and separable normed
   space `X`, `n`-dimensional independence (`measurableSet_exists_linearIndependent`), exact finite
   dimension (`measurableSet_finrank_eq`), and infinite dimensionality
   (`measurableSet_not_finiteDimensional`) are Effros-Borel measurable.
3. **Separable Hilbert space $\ell^2(\mathbb{N}, \mathbb{K})$**: every closed
   infinite-dimensional subspace of `ℓ^2(ℕ, 𝕜)` is continuously `𝕜`-linearly isomorphic to
   `ℓ^2(ℕ, 𝕜)` (`nonempty_continuousLinearEquiv_lp_two_of_isClosed`), so linear isomorphism on
   $SB(\ell^2(\mathbb{N}, \mathbb{K}))$ is Borel measurable (`isBorelIsomorphismRelation_lp_two`).
4. **Ergodic Banach spaces and obstructions**: `PaperLib.NormedSpace.IsErgodicBanachSpace 𝕜 X`,
   `PaperLib.NormedSpace.HasContinuumNonIsomorphicSubspaces 𝕜 X`, isomorphism invariance,
   non-smoothness (`IsErgodicBanachSpace.not_isSmooth`), continuum-of-subspaces extraction, and
   obstructions for subsingleton spaces, finite-dimensional spaces, and `ℓ^2(ℕ, 𝕜)`.
5. **Ferenczi–Rosendal ergodicity conjecture**: `PaperLib.NormedSpace.ErgodicityConjecture 𝕜`
   together with standard Lean axioms conditional consequences for infinite-dimensional separable
   Banach spaces not isomorphic to `ℓ^2(ℕ, 𝕜)` and the concrete non-Hilbert witness `ℓ^1(ℕ, 𝕜)`.

## Main declarations

- `PaperLib.NormedSpace.ClosedSubspace`, `PaperLib.NormedSpace.ClosedSubspace.bot`,
  `PaperLib.NormedSpace.ClosedSubspace.top`, `PaperLib.NormedSpace.ClosedSubspace.bot_ne_top`,
  `PaperLib.NormedSpace.ClosedSubspace.effrosBasicSet`,
  `PaperLib.NormedSpace.ClosedSubspace.instMeasurableSpace`,
  `PaperLib.NormedSpace.ClosedSubspace.measurableSet_effrosBasicSet`,
  `PaperLib.NormedSpace.ClosedSubspace.mapCLE`
- `PaperLib.NormedSpace.ClosedSubspace.isRel`, `PaperLib.NormedSpace.ClosedSubspace.isSetoid`,
  `PaperLib.NormedSpace.ClosedSubspace.IsBorelIsomorphismRelation`,
  `PaperLib.NormedSpace.ClosedSubspace.isBorelIsomorphismRelation_congr`,
  `PaperLib.NormedSpace.ClosedSubspace.isBorelIsomorphismRelation_of_subsingleton`,
  `PaperLib.NormedSpace.ClosedSubspace.isBorelIsomorphismRelation_self`
- `PaperLib.NormedSpace.ClosedSubspace.measurableSet_exists_linearIndependent`,
  `PaperLib.NormedSpace.ClosedSubspace.measurableSet_finrank_eq`,
  `PaperLib.NormedSpace.ClosedSubspace.measurableSet_not_finiteDimensional`
- `PaperLib.NormedSpace.ClosedSubspace.nonempty_continuousLinearEquiv_lp_two_of_isClosed`,
  `PaperLib.NormedSpace.ClosedSubspace.isBorelIsomorphismRelation_lp_two`
- `PaperLib.NormedSpace.IsErgodicBanachSpace`,
  `PaperLib.NormedSpace.isErgodicBanachSpace_iff_borelReducible`,
  `PaperLib.NormedSpace.HasContinuumNonIsomorphicSubspaces`,
  `PaperLib.NormedSpace.IsErgodicBanachSpace.hasContinuumNonIsomorphicSubspaces`,
  `PaperLib.NormedSpace.IsErgodicBanachSpace.exists_not_continuousLinearEquiv`,
  `PaperLib.NormedSpace.IsErgodicBanachSpace.not_isSmooth`,
  `PaperLib.NormedSpace.not_isErgodicBanachSpace_of_subsingleton`,
  `PaperLib.NormedSpace.not_hasContinuumNonIsomorphicSubspaces_of_moduleFinite`,
  `PaperLib.NormedSpace.not_isErgodicBanachSpace_of_moduleFinite`,
  `PaperLib.NormedSpace.not_hasContinuumNonIsomorphicSubspaces_lp_two`,
  `PaperLib.NormedSpace.not_isErgodicBanachSpace_lp_two`
- `PaperLib.NormedSpace.ErgodicityConjecture`, `PaperLib.NormedSpace.ergodicityConjecture_def`,
  `PaperLib.NormedSpace.hasContinuumNonIsomorphicSubspaces_of_ergodicityConjecture`,
  `PaperLib.NormedSpace.isEmpty_continuousLinearEquiv_lp_one_two`,
  `PaperLib.NormedSpace.hasContinuumNonIsomorphicSubspaces_lp_one_of_ergodicityConjecture`

## References

- A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995 (Effros Borel space and Borel
  reducibility).
- B. Bossard, "A coding of separable Banach spaces. Analytic and coanalytic families of Banach
  spaces", *Fundamenta Mathematicae* **172** (2002), 117–152.
- V. Ferenczi, A. Louveau, and C. Rosendal, "The complexity of classifying separable Banach spaces
  up to isomorphism", *Journal of the London Mathematical Society* **79** (2009), 323–345.
-/

public section

noncomputable section

open Set TopologicalSpace Topology
open scoped ENNReal lp

namespace PaperLib.NormedSpace

private lemma nonempty_continuousLinearEquiv_of_finrank_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Module.Finite 𝕜 E] [Module.Finite 𝕜 F]
    (h : Module.finrank 𝕜 E = Module.finrank 𝕜 F) : Nonempty (E ≃L[𝕜] F) :=
  ⟨(LinearEquiv.ofFinrankEq E F h).toContinuousLinearEquiv⟩

/-- The Effros Borel space $SB(X)$ of closed linear subspaces of a normed `𝕜`-vector space `X`. -/
structure ClosedSubspace (𝕜 : Type*) (X : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  /-- The underlying `𝕜`-submodule of `X`. -/
  toSubmodule : Submodule 𝕜 X
  /-- Closedness of the underlying carrier set in `X`. -/
  isClosed' : IsClosed (toSubmodule : Set X)

namespace ClosedSubspace

section BasicEffros

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- `ClosedSubspace 𝕜 X` is a `SetLike` of elements of `X`. -/
instance instSetLike : SetLike (ClosedSubspace 𝕜 X) X where
  coe W := W.toSubmodule
  coe_injective W₁ W₂ h := by cases W₁; cases W₂; congr; exact SetLike.coe_injective h

/-- Coercion from `ClosedSubspace 𝕜 X` to `Submodule 𝕜 X`. -/
instance instCoeOutSubmodule : CoeOut (ClosedSubspace 𝕜 X) (Submodule 𝕜 X) where
  coe := toSubmodule

/-- Injectivity of `ClosedSubspace.toSubmodule`. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : ClosedSubspace 𝕜 X → Submodule 𝕜 X) :=
  fun _ _ h ↦ by cases ‹ClosedSubspace 𝕜 X›; cases ‹ClosedSubspace 𝕜 X›; congr

/-- Two closed subspaces of `X` are equal if and only if they have the same elements. -/
@[ext]
theorem ext {W₁ W₂ : ClosedSubspace 𝕜 X} (h : ∀ x : X, x ∈ W₁ ↔ x ∈ W₂) : W₁ = W₂ :=
  SetLike.ext h

@[simp]
theorem mem_toSubmodule {W : ClosedSubspace 𝕜 X} {x : X} : x ∈ W.toSubmodule ↔ x ∈ W := Iff.rfl

@[simp]
theorem coe_toSubmodule (W : ClosedSubspace 𝕜 X) : (W.toSubmodule : Set X) = (W : Set X) := by rfl

/-- Every `W : ClosedSubspace 𝕜 X` is a closed subset of `X`. -/
theorem isClosed (W : ClosedSubspace 𝕜 X) : IsClosed (W : Set X) := W.isClosed'

/-- The zero closed subspace `{0}` of `X`. -/
def bot : ClosedSubspace 𝕜 X := ⟨⊥, by simp⟩

@[simp] theorem toSubmodule_bot : (bot : ClosedSubspace 𝕜 X).toSubmodule = ⊥ := by rfl

@[simp] theorem mem_bot {x : X} : x ∈ (bot : ClosedSubspace 𝕜 X) ↔ x = 0 := Submodule.mem_bot 𝕜

@[simp] theorem coe_bot : ((bot : ClosedSubspace 𝕜 X) : Set X) = {0} := Submodule.bot_coe

/-- The ambient space `X` as a closed subspace of `X`. -/
def top : ClosedSubspace 𝕜 X := ⟨⊤, isClosed_univ⟩

@[simp] theorem toSubmodule_top : (top : ClosedSubspace 𝕜 X).toSubmodule = ⊤ := by rfl

@[simp] theorem mem_top (x : X) : x ∈ (top : ClosedSubspace 𝕜 X) := Submodule.mem_top

@[simp] theorem coe_top : ((top : ClosedSubspace 𝕜 X) : Set X) = Set.univ := Submodule.top_coe

/-- Canonical `Inhabited` instance on `ClosedSubspace 𝕜 X` given by `bot`. -/
instance instInhabited : Inhabited (ClosedSubspace 𝕜 X) := ⟨bot⟩

/-- In a nontrivial normed space `X`, `bot` and `top` are distinct. -/
theorem bot_ne_top [Nontrivial X] : (bot : ClosedSubspace 𝕜 X) ≠ top := fun h ↦
  let ⟨x, hx⟩ := exists_ne (0 : X); hx (mem_bot.mp (h ▸ mem_top x))

/-- Over any nontrivial normed space `X`, `ClosedSubspace 𝕜 X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (ClosedSubspace 𝕜 X) := ⟨⟨bot, top, bot_ne_top⟩⟩

variable (𝕜) in
/-- Basic Effros generating set `{W : ClosedSubspace 𝕜 X | ((W : Set X) ∩ U).Nonempty}`
associated to `U : Set X`. -/
def effrosBasicSet (U : Set X) : Set (ClosedSubspace 𝕜 X) :=
  {W : ClosedSubspace 𝕜 X | ((W : Set X) ∩ U).Nonempty}

/-- Characterization of `ClosedSubspace.effrosBasicSet`. -/
theorem effrosBasicSet_def (U : Set X) :
    effrosBasicSet 𝕜 U = {W : ClosedSubspace 𝕜 X | ((W : Set X) ∩ U).Nonempty} := by rfl

@[simp]
theorem mem_effrosBasicSet_iff {U : Set X} {W : ClosedSubspace 𝕜 X} :
    W ∈ effrosBasicSet 𝕜 U ↔ ((W : Set X) ∩ U).Nonempty := Iff.rfl

@[simp]
theorem effrosBasicSet_empty : effrosBasicSet 𝕜 (∅ : Set X) = ∅ := by ext; simp

@[simp]
theorem effrosBasicSet_univ : effrosBasicSet 𝕜 (Set.univ : Set X) = Set.univ :=
  eq_univ_of_forall fun W ↦ ⟨0, W.toSubmodule.zero_mem, trivial⟩

/-- The Effros Borel `MeasurableSpace` on `ClosedSubspace 𝕜 X`, generated by `effrosBasicSet 𝕜 U`
as `U` ranges over open subsets of `X`. -/
instance instMeasurableSpace : MeasurableSpace (ClosedSubspace 𝕜 X) :=
  MeasurableSpace.generateFrom
    {S : Set (ClosedSubspace 𝕜 X) | ∃ U : Set X, IsOpen U ∧ S = effrosBasicSet 𝕜 U}

/-- Characterization of `ClosedSubspace.instMeasurableSpace`. -/
theorem instMeasurableSpace_def :
    (instMeasurableSpace : MeasurableSpace (ClosedSubspace 𝕜 X)) =
      MeasurableSpace.generateFrom
        {S : Set (ClosedSubspace 𝕜 X) | ∃ U : Set X, IsOpen U ∧ S = effrosBasicSet 𝕜 U} := by
  rfl

/-- For every open set `U ⊆ X`, `ClosedSubspace.effrosBasicSet 𝕜 U` is measurable in the Effros
Borel structure on `ClosedSubspace 𝕜 X`. -/
theorem measurableSet_effrosBasicSet {U : Set X} (hU : IsOpen U) :
    MeasurableSet (effrosBasicSet 𝕜 U : Set (ClosedSubspace 𝕜 X)) :=
  MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩

/-- Mapping a closed subspace along a continuous linear equivalence preserves closedness. -/
theorem isClosed_map_toSubmodule (e : X ≃L[𝕜] Y) (W : ClosedSubspace 𝕜 X) :
    IsClosed ((W.toSubmodule.map (e : X →ₗ[𝕜] Y) : Submodule 𝕜 Y) : Set Y) := by
  have hEq : ((W.toSubmodule.map (e : X →ₗ[𝕜] Y) : Submodule 𝕜 Y) : Set Y) =
      e.symm ⁻¹' (W : Set X) := by
    ext y; simp only [SetLike.mem_coe, Submodule.mem_map, mem_preimage, mem_toSubmodule]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  exact hEq ▸ W.isClosed.preimage e.symm.continuous

/-- A continuous linear equivalence `e : X ≃L[𝕜] Y` induces a Borel isomorphism
`ClosedSubspace 𝕜 X ≃ᵐ ClosedSubspace 𝕜 Y` for the Effros Borel structure. -/
def mapCLE (e : X ≃L[𝕜] Y) : ClosedSubspace 𝕜 X ≃ᵐ ClosedSubspace 𝕜 Y where
  toFun W := ⟨W.toSubmodule.map (e : X →ₗ[𝕜] Y), isClosed_map_toSubmodule e W⟩
  invFun W := ⟨W.toSubmodule.map (e.symm : Y →ₗ[𝕜] X), isClosed_map_toSubmodule e.symm W⟩
  left_inv W := by
    ext x; change x ∈ (W.toSubmodule.map (e : X →ₗ[𝕜] Y)).map (e.symm : Y →ₗ[𝕜] X) ↔ x ∈ W
    simp only [Submodule.mem_map, mem_toSubmodule]
    exact ⟨by rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩; simpa using hx',
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  right_inv W := by
    ext y; change y ∈ (W.toSubmodule.map (e.symm : Y →ₗ[𝕜] X)).map (e : X →ₗ[𝕜] Y) ↔ y ∈ W
    simp only [Submodule.mem_map, mem_toSubmodule]
    exact ⟨by rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; simpa using hy',
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  measurable_toFun := measurable_generateFrom fun _ ⟨U, hU, hS⟩ ↦ by
    subst hS; convert measurableSet_effrosBasicSet (𝕜 := 𝕜) (hU.preimage e.continuous) using 1
    ext W; simp only [mem_preimage, mem_effrosBasicSet_iff, Set.Nonempty, mem_inter_iff]
    exact ⟨fun ⟨_, ⟨x, hxW, rfl⟩, hyU⟩ ↦ ⟨x, hxW, hyU⟩,
      fun ⟨x, hxW, hxU⟩ ↦ ⟨e x, ⟨x, hxW, rfl⟩, hxU⟩⟩
  measurable_invFun := measurable_generateFrom fun _ ⟨U, hU, hS⟩ ↦ by
    subst hS; convert measurableSet_effrosBasicSet (𝕜 := 𝕜) (hU.preimage e.symm.continuous) using 1
    ext W; simp only [mem_preimage, mem_effrosBasicSet_iff, Set.Nonempty, mem_inter_iff]
    exact ⟨fun ⟨_, ⟨y, hyW, rfl⟩, hxU⟩ ↦ ⟨y, hyW, hxU⟩,
      fun ⟨y, hyW, hyU⟩ ↦ ⟨e.symm y, ⟨y, hyW, rfl⟩, hyU⟩⟩

@[simp]
theorem toSubmodule_mapCLE (e : X ≃L[𝕜] Y) (W : ClosedSubspace 𝕜 X) :
    (mapCLE e W).toSubmodule = W.toSubmodule.map (e : X →ₗ[𝕜] Y) := by rfl

@[simp]
theorem mem_mapCLE_iff (e : X ≃L[𝕜] Y) {W : ClosedSubspace 𝕜 X} {y : Y} :
    y ∈ mapCLE e W ↔ e.symm y ∈ W := by
  change y ∈ (W.toSubmodule.map (e : X →ₗ[𝕜] Y)) ↔ e.symm y ∈ W.toSubmodule
  exact Submodule.mem_map_equiv (e := e.toLinearEquiv) W.toSubmodule

@[simp]
theorem mapCLE_symm (e : X ≃L[𝕜] Y) : (mapCLE e).symm = mapCLE e.symm := by rfl

@[simp]
theorem mapCLE_refl :
    mapCLE (ContinuousLinearEquiv.refl 𝕜 X) = MeasurableEquiv.refl (ClosedSubspace 𝕜 X) := by
  ext W x; simp

@[simp]
theorem mapCLE_trans {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (e₁ : X ≃L[𝕜] Y) (e₂ : Y ≃L[𝕜] Z) :
    (mapCLE e₁).trans (mapCLE e₂) = mapCLE (e₁.trans e₂) := by
  ext W z; simp

@[simp]
theorem mapCLE_bot (e : X ≃L[𝕜] Y) :
    mapCLE e (bot : ClosedSubspace 𝕜 X) = bot := by
  ext y; simp

@[simp]
theorem mapCLE_top (e : X ≃L[𝕜] Y) :
    mapCLE e (top : ClosedSubspace 𝕜 X) = top := by
  ext y; simp

private def submoduleMapCLE (e : X ≃L[𝕜] Y) (W : ClosedSubspace 𝕜 X) :
    W.toSubmodule ≃L[𝕜] (mapCLE e W).toSubmodule where
  toLinearEquiv := e.toLinearEquiv.submoduleMap W.toSubmodule
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Mapping a closed subspace `W` by `e : X ≃L[𝕜] Y` produces a continuously `𝕜`-linearly
isomorphic subspace. -/
theorem nonempty_continuousLinearEquiv_mapCLE (e : X ≃L[𝕜] Y) (W : ClosedSubspace 𝕜 X) :
    Nonempty (W.toSubmodule ≃L[𝕜] (mapCLE e W).toSubmodule) :=
  ⟨submoduleMapCLE e W⟩

/-- The topological `𝕜`-linear isomorphism relation on `ClosedSubspace 𝕜 X × ClosedSubspace 𝕜 X`:
`ClosedSubspace.isRel = {(W₁, W₂) | Nonempty (W₁.toSubmodule ≃L[𝕜] W₂.toSubmodule)}`. -/
def isRel : Set (ClosedSubspace 𝕜 X × ClosedSubspace 𝕜 X) :=
  {p | Nonempty (p.1.toSubmodule ≃L[𝕜] p.2.toSubmodule)}

/-- Characterization of `ClosedSubspace.isRel`. -/
theorem isRel_def :
    (isRel : Set (ClosedSubspace 𝕜 X × ClosedSubspace 𝕜 X)) =
      {p | Nonempty (p.1.toSubmodule ≃L[𝕜] p.2.toSubmodule)} := by rfl

@[simp]
theorem mem_isRel_iff {p : ClosedSubspace 𝕜 X × ClosedSubspace 𝕜 X} :
    p ∈ isRel ↔ Nonempty (p.1.toSubmodule ≃L[𝕜] p.2.toSubmodule) := Iff.rfl

/-- Reflexivity of `ClosedSubspace.isRel`. -/
theorem isRel_refl (W : ClosedSubspace 𝕜 X) : (W, W) ∈ isRel :=
  ⟨ContinuousLinearEquiv.refl 𝕜 W.toSubmodule⟩

/-- Symmetry of `ClosedSubspace.isRel`. -/
theorem isRel_symm {W₁ W₂ : ClosedSubspace 𝕜 X} (h : (W₁, W₂) ∈ isRel) : (W₂, W₁) ∈ isRel :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `ClosedSubspace.isRel`. -/
theorem isRel_trans {W₁ W₂ W₃ : ClosedSubspace 𝕜 X} (h₁₂ : (W₁, W₂) ∈ isRel)
    (h₂₃ : (W₂, W₃) ∈ isRel) : (W₁, W₃) ∈ isRel :=
  let ⟨e₁₂⟩ := h₁₂; let ⟨e₂₃⟩ := h₂₃; ⟨e₁₂.trans e₂₃⟩

variable (𝕜 X) in
/-- On a subsingleton normed space `X`, all closed subspaces are linearly isomorphic, so
`ClosedSubspace.isRel` equals `Set.univ`. -/
theorem isRel_eq_univ_of_subsingleton [Subsingleton X] :
    (isRel : Set (ClosedSubspace 𝕜 X × ClosedSubspace 𝕜 X)) = Set.univ := by
  ext ⟨W₁, W₂⟩; simp only [mem_isRel_iff, mem_univ, iff_true]
  exact ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton W₁.toSubmodule W₂.toSubmodule
           continuous_toFun := continuous_of_discreteTopology
           continuous_invFun := continuous_of_discreteTopology }⟩

variable (𝕜 X) in
/-- The equivalence relation (`Setoid`) of topological `𝕜`-linear isomorphism on
`ClosedSubspace 𝕜 X`. -/
def isSetoid : Setoid (ClosedSubspace 𝕜 X) where
  r W₁ W₂ := (W₁, W₂) ∈ isRel
  iseqv := ⟨isRel_refl, isRel_symm, isRel_trans⟩

/-- Characterization of `ClosedSubspace.isSetoid`. -/
theorem isSetoid_def :
    isSetoid 𝕜 X =
      ⟨fun W₁ W₂ ↦ (W₁, W₂) ∈ isRel, ⟨isRel_refl, isRel_symm, isRel_trans⟩⟩ := by rfl

@[simp]
theorem isSetoid_iff {W₁ W₂ : ClosedSubspace 𝕜 X} :
    isSetoid 𝕜 X W₁ W₂ ↔ Nonempty (W₁.toSubmodule ≃L[𝕜] W₂.toSubmodule) := Iff.rfl

variable (𝕜 X) in
/-- The property that `ClosedSubspace.isRel` is Borel measurable in the product Effros Borel
structure on `ClosedSubspace 𝕜 X × ClosedSubspace 𝕜 X`. -/
def IsBorelIsomorphismRelation : Prop := MeasurableSet (isRel (𝕜 := 𝕜) (X := X))

variable (𝕜 X) in
theorem isBorelIsomorphismRelation_iff :
    IsBorelIsomorphismRelation 𝕜 X ↔ MeasurableSet (isRel (𝕜 := 𝕜) (X := X)) := Iff.rfl

/-- Transfer of `ClosedSubspace.IsBorelIsomorphismRelation` along `e : X ≃L[𝕜] Y`. -/
theorem IsBorelIsomorphismRelation.of_continuousLinearEquiv
    (hX : IsBorelIsomorphismRelation 𝕜 X) (e : X ≃L[𝕜] Y) :
    IsBorelIsomorphismRelation 𝕜 Y := by
  have hpre : (isRel : Set (ClosedSubspace 𝕜 Y × ClosedSubspace 𝕜 Y)) =
      (fun p : ClosedSubspace 𝕜 Y × ClosedSubspace 𝕜 Y ↦ (mapCLE e.symm p.1, mapCLE e.symm p.2)) ⁻¹'
        (isRel : Set (ClosedSubspace 𝕜 X × ClosedSubspace 𝕜 X)) := by
    ext ⟨W₁, W₂⟩; simp only [mem_preimage, mem_isRel_iff]
    obtain ⟨f₁⟩ := nonempty_continuousLinearEquiv_mapCLE e.symm W₁
    obtain ⟨f₂⟩ := nonempty_continuousLinearEquiv_mapCLE e.symm W₂
    exact ⟨fun ⟨hW⟩ ↦ ⟨f₁.symm.trans (hW.trans f₂)⟩,
      fun ⟨hW⟩ ↦ ⟨f₁.trans (hW.trans f₂.symm)⟩⟩
  rw [isBorelIsomorphismRelation_iff, hpre]
  exact hX.preimage ((mapCLE e.symm).measurable.prodMap (mapCLE e.symm).measurable)

/-- Invariance of `ClosedSubspace.IsBorelIsomorphismRelation` under `e : X ≃L[𝕜] Y`. -/
theorem isBorelIsomorphismRelation_congr (e : X ≃L[𝕜] Y) :
    IsBorelIsomorphismRelation 𝕜 X ↔ IsBorelIsomorphismRelation 𝕜 Y :=
  ⟨fun hX ↦ hX.of_continuousLinearEquiv e, fun hY ↦ hY.of_continuousLinearEquiv e.symm⟩

variable (𝕜 X) in
/-- On a subsingleton normed space `X`, `ClosedSubspace.isRel = Set.univ` is Borel measurable. -/
theorem isBorelIsomorphismRelation_of_subsingleton [Subsingleton X] :
    IsBorelIsomorphismRelation 𝕜 X := by
  rw [isBorelIsomorphismRelation_iff, isRel_eq_univ_of_subsingleton]; exact MeasurableSet.univ

private lemma eq_bot_or_top_self (W : ClosedSubspace 𝕜 𝕜) : W = bot ∨ W = top := by
  by_cases h : ∃ x ∈ W, x ≠ 0
  · right; obtain ⟨x, hxW, hx0⟩ := h; ext y; simp only [mem_top, iff_true]
    simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0] using W.toSubmodule.smul_mem (y * x⁻¹) hxW
  · left; push Not at h; ext y
    exact ⟨fun hy ↦ mem_bot.mpr (h y hy), fun hy ↦ mem_bot.mp hy ▸ W.toSubmodule.zero_mem⟩

variable (𝕜) in
/-- Nontrivial witness for `IsBorelIsomorphismRelation`: on the one-dimensional space `𝕜`, the only
closed subspaces are `bot` and `top`, both singletons are Effros-measurable, and
`ClosedSubspace.isRel` is Borel measurable. -/
theorem isBorelIsomorphismRelation_self : IsBorelIsomorphismRelation 𝕜 𝕜 := by
  have htop_meas : MeasurableSet ({top} : Set (ClosedSubspace 𝕜 𝕜)) := by
    have htop_eq : ({top} : Set (ClosedSubspace 𝕜 𝕜)) = effrosBasicSet 𝕜 ({0}ᶜ : Set 𝕜) := by
      ext W; simp only [mem_singleton_iff, mem_effrosBasicSet_iff, Set.Nonempty, mem_inter_iff,
        SetLike.mem_coe, mem_compl_iff]
      rcases eq_bot_or_top_self W with rfl | rfl
      · exact ⟨fun h ↦ False.elim (bot_ne_top h),
          fun ⟨_, hx0, hne⟩ ↦ False.elim (hne (mem_bot.mp hx0))⟩
      · exact ⟨fun _ ↦ ⟨1, mem_top 1, one_ne_zero⟩, fun _ ↦ rfl⟩
    exact htop_eq ▸ measurableSet_effrosBasicSet isClosed_singleton.isOpen_compl
  have hbot_meas : MeasurableSet ({bot} : Set (ClosedSubspace 𝕜 𝕜)) := by
    have hbot_eq : ({bot} : Set (ClosedSubspace 𝕜 𝕜)) = ({top} : Set (ClosedSubspace 𝕜 𝕜))ᶜ := by
      ext W; rcases eq_bot_or_top_self W with rfl | rfl <;> simp [bot_ne_top, bot_ne_top.symm]
    exact hbot_eq ▸ htop_meas.compl
  have hrel_eq : (isRel : Set (ClosedSubspace 𝕜 𝕜 × ClosedSubspace 𝕜 𝕜)) =
      ({bot} ×ˢ {bot}) ∪ ({top} ×ˢ {top}) := by
    have hnot : ¬ Nonempty ((top : ClosedSubspace 𝕜 𝕜).toSubmodule ≃L[𝕜]
        (bot : ClosedSubspace 𝕜 𝕜).toSubmodule) := by
      rintro ⟨e⟩
      have h0 : e ⟨1, mem_top 1⟩ = 0 :=
        Subtype.ext (mem_bot.mp (e ⟨1, mem_top 1⟩).2)
      have h1 : (⟨1, mem_top 1⟩ : (top : ClosedSubspace 𝕜 𝕜).toSubmodule) = 0 := by
        rw [← e.symm_apply_apply ⟨1, mem_top 1⟩, h0, map_zero]
      exact one_ne_zero (congrArg Subtype.val h1)
    ext ⟨W₁, W₂⟩; simp only [mem_isRel_iff, mem_union, mem_prod, mem_singleton_iff]
    rcases eq_bot_or_top_self W₁ with rfl | rfl <;> rcases eq_bot_or_top_self W₂ with rfl | rfl
    · exact iff_of_true ⟨ContinuousLinearEquiv.refl _ _⟩ (Or.inl ⟨rfl, rfl⟩)
    · exact iff_of_false (fun ⟨e⟩ ↦ hnot ⟨e.symm⟩)
        (fun h ↦ h.elim (fun ⟨_, heq⟩ ↦ bot_ne_top heq.symm) (fun ⟨heq, _⟩ ↦ bot_ne_top heq))
    · exact iff_of_false hnot
        (fun h ↦ h.elim (fun ⟨heq, _⟩ ↦ bot_ne_top heq.symm) (fun ⟨_, heq⟩ ↦ bot_ne_top heq))
    · exact iff_of_true ⟨ContinuousLinearEquiv.refl _ _⟩ (Or.inr ⟨rfl, rfl⟩)
  rw [isBorelIsomorphismRelation_iff, hrel_eq]
  exact (hbot_meas.prod hbot_meas).union (htop_meas.prod htop_meas)

end BasicEffros

section DimensionMeasurability

private lemma exists_linearIndependent_of_not_moduleFinite {𝕜 : Type*} [DivisionRing 𝕜]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] (hinf : ¬ Module.Finite 𝕜 E) :
    ∀ n : ℕ, ∃ v : Fin n → E, LinearIndependent 𝕜 v
  | 0 => ⟨Fin.elim0, linearIndependent_empty_type⟩
  | n + 1 => by
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_not_moduleFinite hinf n
    have hne : Submodule.span 𝕜 (Set.range v) ≠ ⊤ := fun htop ↦ by
      have : Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range v)) :=
        FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
      exact hinf (LinearEquiv.ofTop _ htop).finiteDimensional
    obtain ⟨x, hx⟩ : ∃ x : E, x ∉ Submodule.span 𝕜 (Set.range v) := by
      by_contra! hall; exact hne (Submodule.eq_top_iff'.mpr hall)
    refine ⟨Fin.cons x v, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero] at hg
    have hg0 : g 0 = 0 := by
      by_contra h0; apply hx
      have hmem : (-(g 0)⁻¹) • (∑ i : Fin n, g i.succ • v i) ∈ Submodule.span 𝕜 (Set.range v) :=
        Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      have h1 : g 0 • x = -(∑ i : Fin n, g i.succ • v i) :=
        eq_neg_of_add_eq_zero_left (by simpa using hg)
      rwa [neg_smul, ← smul_neg, ← h1, inv_smul_smul₀ h0] at hmem
    exact Fin.cases hg0 (Fintype.linearIndependent_iff.mp hv (fun i ↦ g i.succ)
      (by simpa [hg0] using hg))

private lemma exists_linearIndependent_fin_iff {𝕜 : Type*} [DivisionRing 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] (n : ℕ) :
    (∃ v : Fin n → E, LinearIndependent 𝕜 v) ↔
      ¬ Module.Finite 𝕜 E ∨ n ≤ Module.finrank 𝕜 E := by
  constructor
  · rintro ⟨v, hv⟩
    by_cases hfin : Module.Finite 𝕜 E
    · exact Or.inr (by simpa using hv.fintype_card_le_finrank)
    · exact Or.inl hfin
  · rintro (hinf | hle)
    · exact exists_linearIndependent_of_not_moduleFinite hinf n
    · by_cases hfin : Module.Finite 𝕜 E
      · exact ⟨fun i ↦ Module.finBasis 𝕜 E (Fin.castLE hle i),
          (Module.finBasis 𝕜 E).linearIndependent.comp _ (Fin.castLE_injective hle)⟩
      · exact exists_linearIndependent_of_not_moduleFinite hfin n

private lemma exists_ball_linearIndependent {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : ℕ}
    {v : Fin n → X} (hv : LinearIndependent 𝕜 v) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : Fin n → X, (∀ i, dist (u i) (v i) < r) → LinearIndependent 𝕜 u := by
  let T : (Fin n → 𝕜) →ₗ[𝕜] X := Fintype.linearCombination 𝕜 v
  have hTinj : Function.Injective T := fun a b hab ↦ by
    have hsub : ∑ i, (a - b) i • v i = 0 := by
      have h0 : T (a - b) = 0 := by rw [map_sub, hab, sub_self]
      rwa [Fintype.linearCombination_apply] at h0
    ext i; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv (a - b) hsub i)
  let e : (Fin n → 𝕜) ≃L[𝕜] LinearMap.range T :=
    (LinearEquiv.ofInjective T hTinj).toContinuousLinearEquiv
  let c : ℝ := max ‖(e.symm : LinearMap.range T →L[𝕜] (Fin n → 𝕜))‖ 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlower (a : Fin n → 𝕜) : ‖a‖ ≤ c * ‖∑ i, a i • v i‖ := by
    calc ‖a‖ = ‖e.symm (e a)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖(e.symm : LinearMap.range T →L[𝕜] (Fin n → 𝕜))‖ * ‖e a‖ :=
          (e.symm : LinearMap.range T →L[𝕜] (Fin n → 𝕜)).le_opNorm (e a)
      _ ≤ c * ‖∑ i, a i • v i‖ := by
          rw [show ‖e a‖ = ‖T a‖ from rfl, Fintype.linearCombination_apply]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  refine ⟨1 / (2 * c * (n + 1 : ℝ)), by positivity, fun u hu ↦
    Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_⟩
  by_contra hne
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr fun h0 ↦ hne fun i ↦ congrFun h0 i
  have hsum : ∑ i, a i • v i = ∑ i, a i • (v i - u i) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ha, sub_zero]
  have hbound : ‖∑ i, a i • v i‖ ≤ (n : ℝ) * ‖a‖ * (1 / (2 * c * (n + 1 : ℝ))) := by
    rw [hsum]
    calc ‖∑ i, a i • (v i - u i)‖ ≤ ∑ i : Fin n, ‖a i • (v i - u i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ‖a‖ * (1 / (2 * c * (n + 1 : ℝ))) := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, ← dist_eq_norm, dist_comm]
          exact mul_le_mul (norm_le_pi_norm a i) (hu i).le dist_nonneg (norm_nonneg a)
      _ = (n : ℝ) * ‖a‖ * (1 / (2 * c * (n + 1 : ℝ))) := by simp [mul_assoc]
  have hlt : ‖a‖ < ‖a‖ := calc
    ‖a‖ ≤ c * ‖∑ i, a i • v i‖ := hlower a
    _ ≤ c * ((n : ℝ) * ‖a‖ * (1 / (2 * c * (n + 1 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hbound hc_pos.le
    _ = ((n : ℝ) / (2 * (n + 1 : ℝ))) * ‖a‖ := by field_simp
    _ < 1 * ‖a‖ := mul_lt_mul_of_pos_right (by rw [div_lt_one (by positivity)]; linarith) ha_pos
    _ = ‖a‖ := one_mul _
  exact lt_irrefl _ hlt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeparableSpace X]

variable (𝕜 X) in
/-- In a separable normed space `X` over a complete nontrivially normed field `𝕜`, the set of
closed subspaces containing `n` linearly independent vectors is Effros-Borel measurable. -/
theorem measurableSet_exists_linearIndependent (n : ℕ) :
    MeasurableSet
      {W : ClosedSubspace 𝕜 X | ∃ v : Fin n → W.toSubmodule, LinearIndependent 𝕜 v} := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  have : Countable D := hDc.to_subtype
  let P (x : Fin n → D) (k : ℕ) : Prop :=
    ∀ u : Fin n → X, (∀ i, dist (u i) (x i).1 < 1 / (k + 1 : ℝ)) → LinearIndependent 𝕜 u
  have hEq : {W : ClosedSubspace 𝕜 X | ∃ v : Fin n → W.toSubmodule, LinearIndependent 𝕜 v} =
      ⋃ (x : Fin n → D) (k : ℕ) (_ : P x k),
        ⋂ i : Fin n, effrosBasicSet 𝕜 (Metric.ball (x i).1 (1 / (k + 1 : ℝ))) := by
    ext W; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_effrosBasicSet_iff, Set.Nonempty,
      mem_inter_iff, SetLike.mem_coe, Metric.mem_ball]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨r, hr_pos, hr⟩ := exists_ball_linearIndependent
        (hv.map' W.toSubmodule.subtype (by simp))
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / r)
      have hk_rad : 1 / (k + 1 : ℝ) < r / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
        have h1 : 2 < (k : ℝ) * r := (div_lt_iff₀ hr_pos).mp hk; nlinarith
      have hpick (i : Fin n) : ∃ d : D, dist (v i : X) d.1 < 1 / (k + 1 : ℝ) := by
        obtain ⟨d, hdist, hd⟩ := Metric.dense_iff.mp hDd (v i : X) (1 / (k + 1 : ℝ)) (by positivity)
        exact ⟨⟨d, hd⟩, by simpa [Metric.mem_ball, dist_comm] using hdist⟩
      choose x hx using hpick
      refine ⟨x, k, fun u hu ↦ hr u fun i ↦ ?_, fun i ↦ ⟨(v i : X), (v i).2, hx i⟩⟩
      calc dist (u i) (v i : X)
          ≤ dist (u i) (x i).1 + dist (x i).1 (v i : X) := dist_triangle _ _ _
        _ = dist (u i) (x i).1 + dist (v i : X) (x i).1 := by rw [dist_comm (x i).1]
        _ < 1 / (k + 1 : ℝ) + 1 / (k + 1 : ℝ) := add_lt_add (hu i) (hx i)
        _ < r / 2 + r / 2 := add_lt_add hk_rad hk_rad
        _ = r := add_halves r
    · rintro ⟨x, k, hPxk, hmem⟩
      choose u huW hudist using hmem
      exact ⟨fun i ↦ ⟨u i, huW i⟩, LinearIndependent.of_comp W.toSubmodule.subtype (hPxk u hudist)⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_effrosBasicSet Metric.isOpen_ball

variable (𝕜 X) in
/-- In a separable normed space `X` over a complete nontrivially normed field `𝕜`, the set of
closed subspaces of exact finite dimension `n` is Effros-Borel measurable. -/
theorem measurableSet_finrank_eq (n : ℕ) :
    MeasurableSet {W : ClosedSubspace 𝕜 X |
      Module.Finite 𝕜 W.toSubmodule ∧ Module.finrank 𝕜 W.toSubmodule = n} := by
  have hEq : {W : ClosedSubspace 𝕜 X |
      Module.Finite 𝕜 W.toSubmodule ∧ Module.finrank 𝕜 W.toSubmodule = n} =
      {W : ClosedSubspace 𝕜 X | ∃ v : Fin n → W.toSubmodule, LinearIndependent 𝕜 v} \
      {W : ClosedSubspace 𝕜 X | ∃ v : Fin (n + 1) → W.toSubmodule, LinearIndependent 𝕜 v} := by
    ext W; simp only [mem_ofPred_eq, mem_sdiff, exists_linearIndependent_fin_iff]
    exact ⟨fun ⟨hfin, hrank⟩ ↦ ⟨Or.inr hrank.ge, by push Not; exact ⟨hfin, by omega⟩⟩,
      fun ⟨hge, hlt⟩ ↦ by
        push Not at hlt; rcases hlt with ⟨hfin, hlt⟩
        exact hge.elim (fun hinf ↦ False.elim (hinf hfin)) fun hge ↦ ⟨hfin, by omega⟩⟩
  rw [hEq]
  exact (measurableSet_exists_linearIndependent 𝕜 X n).diff
    (measurableSet_exists_linearIndependent 𝕜 X (n + 1))

variable (𝕜 X) in
/-- In a separable normed space `X` over a complete nontrivially normed field `𝕜`, the set of
infinite-dimensional closed subspaces is Effros-Borel measurable. -/
theorem measurableSet_not_finiteDimensional :
    MeasurableSet {W : ClosedSubspace 𝕜 X | ¬ Module.Finite 𝕜 W.toSubmodule} := by
  have hEq : {W : ClosedSubspace 𝕜 X | ¬ Module.Finite 𝕜 W.toSubmodule} =
      ⋂ n : ℕ, {W : ClosedSubspace 𝕜 X | ∃ v : Fin n → W.toSubmodule, LinearIndependent 𝕜 v} := by
    ext W; simp only [mem_ofPred_eq, mem_iInter, exists_linearIndependent_fin_iff]
    exact ⟨fun hinf _ ↦ Or.inl hinf, fun h hfin ↦
      (h (Module.finrank 𝕜 W.toSubmodule + 1)).elim (fun hinf ↦ hinf hfin) fun hle ↦ by omega⟩
  rw [hEq]
  exact MeasurableSet.iInter fun n ↦ measurableSet_exists_linearIndependent 𝕜 X n

end DimensionMeasurability

section HilbertL2Borel

private lemma countable_of_orthonormal_of_hilbertBasis {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (b₀ : HilbertBasis ℕ 𝕜 E) {v : ι → E}
    (hv : Orthonormal 𝕜 v) : Countable ι := by
  have hsub : (Set.univ : Set ι) ⊆
      ⋃ n : ℕ, Function.support (fun i : ι ↦ ‖inner 𝕜 (v i) (b₀ n)‖ ^ 2) := by
    intro i _; rw [Set.mem_iUnion]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, inner 𝕜 (v i) (b₀ n) ≠ 0 := by
      by_contra! h0
      have hrepr (n : ℕ) : b₀.repr (v i) n = 0 := by
        rw [b₀.repr_apply_apply, inner_eq_zero_symm]; exact h0 n
      have hsum := b₀.hasSum_repr (v i)
      simp only [hrepr, zero_smul] at hsum
      exact hv.ne_zero i (hsum.unique hasSum_zero)
    exact ⟨n, by rw [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero]; exact hn⟩
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion fun n ↦
    (hv.inner_products_summable (b₀ n)).countable_support).mono hsub)

/-- Every closed infinite-dimensional subspace of `ℓ^2(ℕ, 𝕜)` is continuously `𝕜`-linearly
isomorphic to `ℓ^2(ℕ, 𝕜)`. -/
theorem nonempty_continuousLinearEquiv_lp_two_of_isClosed {𝕜 : Type*} [RCLike 𝕜]
    {W : Submodule 𝕜 ℓ^2(ℕ, 𝕜)} (hW_closed : IsClosed (W : Set ℓ^2(ℕ, 𝕜)))
    (hW_inf : ¬ Module.Finite 𝕜 W) : Nonempty (W ≃L[𝕜] ℓ^2(ℕ, 𝕜)) := by
  have : CompleteSpace W := hW_closed.completeSpace_coe
  obtain ⟨w, b, _⟩ := exists_hilbertBasis 𝕜 W
  have : Countable w :=
    countable_of_orthonormal_of_hilbertBasis (default : HilbertBasis ℕ 𝕜 ℓ^2(ℕ, 𝕜))
      (b.orthonormal.comp_linearIsometry W.subtypeₗᵢ)
  have : Infinite w := by
    rw [← not_finite_iff_infinite]; intro hfin; cases nonempty_fintype w
    exact hW_inf b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := w)
  have hdense : ⊤ ≤ (Submodule.span 𝕜 (Set.range (b ∘ e))).topologicalClosure := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, b.dense_span]
  exact ⟨(HilbertBasis.mk (b.orthonormal.comp e e.injective) hdense).repr.toContinuousLinearEquiv⟩

/-- On the separable Hilbert space `ℓ^2(ℕ, 𝕜)`, the linear isomorphism relation
`ClosedSubspace.isRel` is Borel measurable in the product Effros Borel structure. -/
theorem isBorelIsomorphismRelation_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    IsBorelIsomorphismRelation 𝕜 ℓ^2(ℕ, 𝕜) := by
  have : SeparableSpace ℓ^2(ℕ, 𝕜) := lp.separableSpace ENNReal.ofNat_ne_top
  let A (n : ℕ) : Set (ClosedSubspace 𝕜 ℓ^2(ℕ, 𝕜)) :=
    {W | Module.Finite 𝕜 W.toSubmodule ∧ Module.finrank 𝕜 W.toSubmodule = n}
  let Ainf : Set (ClosedSubspace 𝕜 ℓ^2(ℕ, 𝕜)) :=
    {W | ¬ Module.Finite 𝕜 W.toSubmodule}
  have hEq : (isRel : Set (ClosedSubspace 𝕜 ℓ^2(ℕ, 𝕜) × ClosedSubspace 𝕜 ℓ^2(ℕ, 𝕜))) =
      (⋃ n : ℕ, A n ×ˢ A n) ∪ (Ainf ×ˢ Ainf) := by
    ext ⟨W₁, W₂⟩
    simp only [mem_isRel_iff, mem_union, mem_iUnion, mem_prod, A, Ainf, mem_ofPred_eq]
    constructor
    · rintro ⟨e⟩
      by_cases h1 : Module.Finite 𝕜 W₁.toSubmodule
      · exact Or.inl ⟨Module.finrank 𝕜 W₁.toSubmodule, ⟨h1, rfl⟩,
          ⟨e.toLinearEquiv.finiteDimensional, e.toLinearEquiv.finrank_eq.symm⟩⟩
      · exact Or.inr ⟨h1, fun _ ↦ h1 e.symm.toLinearEquiv.finiteDimensional⟩
    · rintro (⟨_, ⟨_, hr1⟩, ⟨_, hr2⟩⟩ | ⟨h1, h2⟩)
      · exact nonempty_continuousLinearEquiv_of_finrank_eq (hr1.trans hr2.symm)
      · obtain ⟨e₁⟩ := nonempty_continuousLinearEquiv_lp_two_of_isClosed W₁.isClosed h1
        obtain ⟨e₂⟩ := nonempty_continuousLinearEquiv_lp_two_of_isClosed W₂.isClosed h2
        exact ⟨e₁.trans e₂.symm⟩
  rw [isBorelIsomorphismRelation_iff, hEq]
  exact (MeasurableSet.iUnion fun n ↦ (measurableSet_finrank_eq 𝕜 _ n).prod
    (measurableSet_finrank_eq 𝕜 _ n)).union
    ((measurableSet_not_finiteDimensional 𝕜 _).prod (measurableSet_not_finiteDimensional 𝕜 _))

end HilbertL2Borel

end ClosedSubspace

section Ergodicity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

variable (𝕜 X) in
/-- Following Ferenczi–Rosendal, a Banach space `X` over `𝕜` is **ergodic** if `TauCeti.eZero`
Borel reduces to linear isomorphism on $SB(X)$ (`ClosedSubspace.isRel`). -/
def IsErgodicBanachSpace : Prop :=
  ∃ f : (ℕ → Bool) → ClosedSubspace 𝕜 X, Measurable f ∧
    ∀ u v : ℕ → Bool, TauCeti.eZero u v ↔ (f u, f v) ∈ ClosedSubspace.isRel

variable (𝕜 X) in
/-- Characterization of `PaperLib.NormedSpace.IsErgodicBanachSpace`. -/
theorem isErgodicBanachSpace_def :
    IsErgodicBanachSpace 𝕜 X ↔
      ∃ f : (ℕ → Bool) → ClosedSubspace 𝕜 X, Measurable f ∧
        ∀ u v : ℕ → Bool, TauCeti.eZero u v ↔ (f u, f v) ∈ ClosedSubspace.isRel := Iff.rfl

variable (𝕜 X) in
@[simp]
theorem isErgodicBanachSpace_iff_borelReducible :
    IsErgodicBanachSpace 𝕜 X ↔
      TauCeti.eZero.BorelReducible (ClosedSubspace.isSetoid 𝕜 X) := by
  rw [isErgodicBanachSpace_def, Setoid.borelReducible_iff]
  rfl

variable (𝕜 X) in
/-- A normed space `X` over `𝕜` contains a continuum of pairwise non-isomorphic closed subspaces
if there exists `φ : (ℕ → Bool) → ClosedSubspace 𝕜 X` with `(φ u).toSubmodule` not continuously
`𝕜`-linearly isomorphic to `(φ v).toSubmodule` for all `u ≠ v`. -/
def HasContinuumNonIsomorphicSubspaces : Prop :=
  ∃ φ : (ℕ → Bool) → ClosedSubspace 𝕜 X,
    ∀ u v : ℕ → Bool, u ≠ v → ¬ Nonempty ((φ u).toSubmodule ≃L[𝕜] (φ v).toSubmodule)

variable (𝕜 X) in
/-- Characterization of `PaperLib.NormedSpace.HasContinuumNonIsomorphicSubspaces`. -/
theorem hasContinuumNonIsomorphicSubspaces_def :
    HasContinuumNonIsomorphicSubspaces 𝕜 X ↔
      ∃ φ : (ℕ → Bool) → ClosedSubspace 𝕜 X,
        ∀ u v : ℕ → Bool, u ≠ v → ¬ Nonempty ((φ u).toSubmodule ≃L[𝕜] (φ v).toSubmodule) :=
  Iff.rfl

/-- Transfer of `IsErgodicBanachSpace` along `e : X ≃L[𝕜] Y`. -/
theorem IsErgodicBanachSpace.of_continuousLinearEquiv (hX : IsErgodicBanachSpace 𝕜 X)
    (e : X ≃L[𝕜] Y) : IsErgodicBanachSpace 𝕜 Y := by
  obtain ⟨f, hf_meas, hf⟩ := hX
  refine ⟨ClosedSubspace.mapCLE e ∘ f, (ClosedSubspace.mapCLE e).measurable.comp hf_meas,
    fun u v ↦ ?_⟩
  rw [hf u v, ClosedSubspace.mem_isRel_iff, ClosedSubspace.mem_isRel_iff]
  obtain ⟨eu⟩ := ClosedSubspace.nonempty_continuousLinearEquiv_mapCLE e (f u)
  obtain ⟨ev⟩ := ClosedSubspace.nonempty_continuousLinearEquiv_mapCLE e (f v)
  exact ⟨fun ⟨hW⟩ ↦ ⟨eu.symm.trans (hW.trans ev)⟩, fun ⟨hW⟩ ↦ ⟨eu.trans (hW.trans ev.symm)⟩⟩

/-- Invariance of `IsErgodicBanachSpace` under `e : X ≃L[𝕜] Y`. -/
theorem isErgodicBanachSpace_congr (e : X ≃L[𝕜] Y) :
    IsErgodicBanachSpace 𝕜 X ↔ IsErgodicBanachSpace 𝕜 Y :=
  ⟨fun hX ↦ hX.of_continuousLinearEquiv e, fun hY ↦ hY.of_continuousLinearEquiv e.symm⟩

/-- Transfer of `HasContinuumNonIsomorphicSubspaces` along `e : X ≃L[𝕜] Y`. -/
theorem HasContinuumNonIsomorphicSubspaces.of_continuousLinearEquiv
    (hX : HasContinuumNonIsomorphicSubspaces 𝕜 X) (e : X ≃L[𝕜] Y) :
    HasContinuumNonIsomorphicSubspaces 𝕜 Y := by
  obtain ⟨φ, hφ⟩ := hX
  refine ⟨ClosedSubspace.mapCLE e ∘ φ, fun u v huv ⟨hiso⟩ ↦ hφ u v huv ?_⟩
  obtain ⟨eu⟩ := ClosedSubspace.nonempty_continuousLinearEquiv_mapCLE e (φ u)
  obtain ⟨ev⟩ := ClosedSubspace.nonempty_continuousLinearEquiv_mapCLE e (φ v)
  exact ⟨eu.trans (hiso.trans ev.symm)⟩

/-- Invariance of `HasContinuumNonIsomorphicSubspaces` under `e : X ≃L[𝕜] Y`. -/
theorem hasContinuumNonIsomorphicSubspaces_congr (e : X ≃L[𝕜] Y) :
    HasContinuumNonIsomorphicSubspaces 𝕜 X ↔ HasContinuumNonIsomorphicSubspaces 𝕜 Y :=
  ⟨fun hX ↦ hX.of_continuousLinearEquiv e, fun hY ↦ hY.of_continuousLinearEquiv e.symm⟩

/-- Every ergodic Banach space contains a continuum of pairwise non-isomorphic closed subspaces
(pulling back a Borel `E₀`-reduction along `u ↦ (fun k ↦ u (Nat.unpair k).1)`). -/
theorem IsErgodicBanachSpace.hasContinuumNonIsomorphicSubspaces (h : IsErgodicBanachSpace 𝕜 X) :
    HasContinuumNonIsomorphicSubspaces 𝕜 X := by
  obtain ⟨f, _, hf⟩ := h
  let g : (ℕ → Bool) → (ℕ → Bool) := fun u k ↦ u (Nat.unpair k).1
  refine ⟨f ∘ g, fun u v huv hiso ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (TauCeti.eZero_iff.mp ((hf (g u) (g v)).mpr hiso))
  obtain ⟨i, hi⟩ : ∃ i : ℕ, u i ≠ v i := by by_contra! hall; exact huv (funext hall)
  have hpair := hN (Nat.pair i N) (Nat.right_le_pair i N)
  simp only [g, Nat.unpair_pair] at hpair
  exact hi hpair

/-- Every ergodic Banach space contains at least two non-isomorphic closed subspaces. -/
theorem IsErgodicBanachSpace.exists_not_continuousLinearEquiv (h : IsErgodicBanachSpace 𝕜 X) :
    ∃ W₁ W₂ : ClosedSubspace 𝕜 X, ¬ Nonempty (W₁.toSubmodule ≃L[𝕜] W₂.toSubmodule) := by
  obtain ⟨f, _, hf⟩ := h
  refine ⟨f (fun _ ↦ false), f (fun _ ↦ true), fun hiso ↦ ?_⟩
  have hfin : ({n : ℕ | (false : Bool) ≠ true}).Finite :=
    TauCeti.eZero_iff_finite.mp ((hf _ _).mpr hiso)
  have huniv : ({n : ℕ | (false : Bool) ≠ true}) = Set.univ := by ext; simp
  exact Set.infinite_univ (huniv ▸ hfin)

/-- The isomorphism relation on `ClosedSubspace 𝕜 X` of an ergodic Banach space is not smooth. -/
theorem IsErgodicBanachSpace.not_isSmooth (h : IsErgodicBanachSpace 𝕜 X) :
    ¬ (ClosedSubspace.isSetoid 𝕜 X).IsSmooth :=
  TauCeti.not_isSmooth_of_borelReducible_eZero
    ((isErgodicBanachSpace_iff_borelReducible 𝕜 X).mp h)

private lemma not_countable_cantor : ¬ Countable (ℕ → Bool) := by
  intro h; obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := he (fun n ↦ !(e n n))
  have hkk := congrFun hk k; cases hval : e k k <;> simp [hval] at hkk

variable (𝕜 X) in
/-- A subsingleton normed space is not ergodic, since all of its closed subspaces are isomorphic. -/
theorem not_isErgodicBanachSpace_of_subsingleton [Subsingleton X] : ¬ IsErgodicBanachSpace 𝕜 X := by
  intro h; obtain ⟨W₁, W₂, hnot⟩ := h.exists_not_continuousLinearEquiv
  have hmem : (W₁, W₂) ∈ ClosedSubspace.isRel := by
    rw [ClosedSubspace.isRel_eq_univ_of_subsingleton]; trivial
  exact hnot hmem

variable (𝕜 X) in
/-- A finite-dimensional normed space over a complete nontrivially normed field `𝕜` cannot contain
a continuum of pairwise non-isomorphic closed subspaces. -/
theorem not_hasContinuumNonIsomorphicSubspaces_of_moduleFinite [CompleteSpace 𝕜]
    [Module.Finite 𝕜 X] : ¬ HasContinuumNonIsomorphicSubspaces 𝕜 X := by
  rintro ⟨φ, hφ⟩
  have hfinj : Function.Injective (fun u : ℕ → Bool ↦ Module.finrank 𝕜 (φ u).toSubmodule) :=
    fun u v huv ↦ by
      by_contra hne; exact hφ u v hne (nonempty_continuousLinearEquiv_of_finrank_eq huv)
  exact not_countable_cantor hfinj.countable

variable (𝕜 X) in
/-- No finite-dimensional normed space over a complete nontrivially normed field `𝕜` is ergodic. -/
theorem not_isErgodicBanachSpace_of_moduleFinite [CompleteSpace 𝕜] [Module.Finite 𝕜 X] :
    ¬ IsErgodicBanachSpace 𝕜 X := fun h ↦
  not_hasContinuumNonIsomorphicSubspaces_of_moduleFinite 𝕜 X h.hasContinuumNonIsomorphicSubspaces

end Ergodicity

section OpenConjecture

/-- The separable Hilbert space `ℓ^2(ℕ, 𝕜)` does not contain a continuum of pairwise
non-isomorphic closed subspaces. -/
theorem not_hasContinuumNonIsomorphicSubspaces_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ HasContinuumNonIsomorphicSubspaces 𝕜 ℓ^2(ℕ, 𝕜) := by
  classical
  rintro ⟨φ, hφ⟩
  let classOf : ClosedSubspace 𝕜 ℓ^2(ℕ, 𝕜) → Option ℕ := fun W ↦
    if Module.Finite 𝕜 W.toSubmodule then some (Module.finrank 𝕜 W.toSubmodule) else none
  have hinj : Function.Injective (classOf ∘ φ) := fun u v huv ↦ by
    by_contra hne; dsimp only [Function.comp_apply, classOf] at huv
    by_cases hu : Module.Finite 𝕜 (φ u).toSubmodule <;>
      by_cases hv : Module.Finite 𝕜 (φ v).toSubmodule
    · simp only [hu, hv, ↓reduceIte, Option.some.injEq] at huv
      exact hφ u v hne (nonempty_continuousLinearEquiv_of_finrank_eq huv)
    · simp [hu, hv] at huv
    · simp [hu, hv] at huv
    · obtain ⟨eu⟩ := ClosedSubspace.nonempty_continuousLinearEquiv_lp_two_of_isClosed
        (φ u).isClosed hu
      obtain ⟨ev⟩ := ClosedSubspace.nonempty_continuousLinearEquiv_lp_two_of_isClosed
        (φ v).isClosed hv
      exact hφ u v hne ⟨eu.trans ev.symm⟩
  exact not_countable_cantor hinj.countable

/-- The separable Hilbert space `ℓ^2(ℕ, 𝕜)` is not ergodic (showing why `IsEmpty (X ≃L[𝕜]
ℓ^2(ℕ, 𝕜))` is necessary in `ErgodicityConjecture`). -/
theorem not_isErgodicBanachSpace_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsErgodicBanachSpace 𝕜 ℓ^2(ℕ, 𝕜) := fun h ↦
  not_hasContinuumNonIsomorphicSubspaces_lp_two 𝕜 h.hasContinuumNonIsomorphicSubspaces

/-- The **Ferenczi–Rosendal ergodicity conjecture**: every infinite-dimensional separable Banach
space `X : Type` over `𝕜` (`ℝ` or `ℂ`) not continuously `𝕜`-linearly isomorphic to `ℓ^2(ℕ, 𝕜)` is
ergodic (`IsErgodicBanachSpace 𝕜 X`). -/
def ErgodicityConjecture (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [SeparableSpace X],
    ¬ Module.Finite 𝕜 X → IsEmpty (X ≃L[𝕜] ℓ^2(ℕ, 𝕜)) → IsErgodicBanachSpace 𝕜 X

variable (𝕜 : Type) [RCLike 𝕜] in
/-- Characterization of `PaperLib.NormedSpace.ErgodicityConjecture`. -/
theorem ergodicityConjecture_def :
    ErgodicityConjecture 𝕜 ↔
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [SeparableSpace X],
        ¬ Module.Finite 𝕜 X → IsEmpty (X ≃L[𝕜] ℓ^2(ℕ, 𝕜)) → IsErgodicBanachSpace 𝕜 X :=
  Iff.rfl

/-- Under `ErgodicityConjecture 𝕜`, every infinite-dimensional separable Banach space `X : Type`
over `𝕜` not isomorphic to `ℓ^2(ℕ, 𝕜)` contains a continuum of pairwise non-isomorphic closed
subspaces. -/
theorem hasContinuumNonIsomorphicSubspaces_of_ergodicityConjecture {𝕜 : Type} [RCLike 𝕜]
    (hEC : ErgodicityConjecture 𝕜) (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [SeparableSpace X] (hinf : ¬ Module.Finite 𝕜 X)
    (hnotl2 : IsEmpty (X ≃L[𝕜] ℓ^2(ℕ, 𝕜))) :
    HasContinuumNonIsomorphicSubspaces 𝕜 X :=
  (hEC X hinf hnotl2).hasContinuumNonIsomorphicSubspaces

/-- Non-Hilbert witness: `ℓ^1(ℕ, 𝕜)` is not continuously `𝕜`-linearly isomorphic to `ℓ^2(ℕ, 𝕜)`
by Pitt's compactness theorem (`lp.isCompactOperator_of_lt`). -/
theorem isEmpty_continuousLinearEquiv_lp_one_two (𝕜 : Type*) [RCLike 𝕜] :
    IsEmpty (ℓ^1(ℕ, 𝕜) ≃L[𝕜] ℓ^2(ℕ, 𝕜)) := by
  refine ⟨fun e ↦ lp.not_isCompactOperator_id_two 𝕜 ?_⟩
  have hcomp : IsCompactOperator (e.symm : ℓ^2(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)) :=
    lp.isCompactOperator_of_lt (p := 1) (q := 2) (by norm_num) ENNReal.ofNat_ne_top _
  have hid : (ContinuousLinearMap.id 𝕜 ℓ^2(ℕ, 𝕜)) =
      (e : ℓ^1(ℕ, 𝕜) →L[𝕜] ℓ^2(ℕ, 𝕜)).comp (e.symm : ℓ^2(ℕ, 𝕜) →L[𝕜] ℓ^1(ℕ, 𝕜)) := by
    ext x; simp
  rw [hid]
  exact hcomp.clm_comp (e : ℓ^1(ℕ, 𝕜) →L[𝕜] ℓ^2(ℕ, 𝕜))

/-- Intended-domain joint non-vacuity witness for `ErgodicityConjecture`: assuming
`ErgodicityConjecture 𝕜`, `ℓ^1(ℕ, 𝕜)` contains a continuum of pairwise non-isomorphic closed
subspaces. -/
theorem hasContinuumNonIsomorphicSubspaces_lp_one_of_ergodicityConjecture {𝕜 : Type} [RCLike 𝕜]
    (hEC : ErgodicityConjecture 𝕜) :
    HasContinuumNonIsomorphicSubspaces 𝕜 ℓ^1(ℕ, 𝕜) := by
  have : SeparableSpace ℓ^1(ℕ, 𝕜) := lp.separableSpace ENNReal.one_ne_top
  have hinf : ¬ Module.Finite 𝕜 ℓ^1(ℕ, 𝕜) :=
    (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := 1) ENNReal.one_ne_top).not_moduleFinite
  exact hasContinuumNonIsomorphicSubspaces_of_ergodicityConjecture hEC ℓ^1(ℕ, 𝕜) hinf
    (isEmpty_continuousLinearEquiv_lp_one_two 𝕜)

end OpenConjecture

end PaperLib.NormedSpace
