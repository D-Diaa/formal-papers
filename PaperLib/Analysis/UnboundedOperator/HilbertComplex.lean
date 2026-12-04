module

public import PaperLib.Analysis.UnboundedOperator.ClosedRange
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint

/-!
# Hilbert Complexes, Closure Propagation, and Reduced $L^2$ Cohomology

Reusable theory of graded Hilbert complexes over `RCLike 𝕜` (`ℝ` or `ℂ`):
1. **Closure propagation of bounded perturbed intertwining** (`closure_intertwine_of_isClosed`,
   `closure_intertwine_of_isClosable`, `hasCore_intertwine_of_isClosed`): if continuous linear maps
   `B₀, B₁, K` satisfy `S (B₀ x) = B₁ (T x) + K x` on `T.domain` (or a core of `T`), then `B₀` maps
   `T.closure.domain` into `S.closure.domain` with `S.closure (B₀ x) = B₁ (T.closure x) + K x`.
2. **Graded Hilbert complexes and Banach reduced cohomology** (`LinearPMap.HilbertComplex`,
   `UnreducedCohomology`, `ReducedCohomology`): cocycle Hilbert subspaces, coboundary and reduced
   coboundary submodules, and canonical Banach space instances on `ReducedCohomology`.
3. **Bounded morphisms, core extension, functoriality, and homotopy invariance**
   (`BoundedMorphism`, `BoundedHomotopy`, `BoundedMorphism.ofCore`, `BoundedHomotopy.ofCore`,
   `mapUnreduced`, `mapReducedCLM`, `mapUnreduced_eq`, `mapReducedCLM_eq`), plus a concrete
   nontrivial witness `singleScalarComplex`.

## Main declarations

- `LinearPMap.closure_intertwine_of_isClosed`, `LinearPMap.closure_intertwine_of_isClosable`,
  `LinearPMap.hasCore_intertwine_of_isClosed`
- `LinearPMap.HilbertComplex`, `LinearPMap.HilbertComplex.cocycleSubmodule`,
  `LinearPMap.HilbertComplex.coboundaryInAmbient`,
  `LinearPMap.HilbertComplex.reducedCoboundaryInAmbient`,
  `LinearPMap.HilbertComplex.coboundarySubmodule`,
  `LinearPMap.HilbertComplex.reducedCoboundarySubmodule`,
  `LinearPMap.HilbertComplex.UnreducedCohomology`, `LinearPMap.HilbertComplex.ReducedCohomology`
- `LinearPMap.HilbertComplex.BoundedMorphism`, `.id`, `.comp`, `.ofCore`, `.mapUnreduced`,
  `.mapReducedCLM`
- `LinearPMap.HilbertComplex.BoundedHomotopy`, `.ofCore`, `.mapUnreduced_eq`, `.mapReducedCLM_eq`
- `LinearPMap.HilbertComplex.singleScalarComplex`,
  `LinearPMap.HilbertComplex.nontrivial_reducedCohomology_singleScalarComplex`
-/

public section

noncomputable section

open scoped InnerProductSpace LinearPMap

namespace LinearPMap

/-! ### 1. Graph-closure propagation for bounded perturbed intertwining operators -/

section ClosurePropagation

variable {R E₀ E₁ F₀ F₁ : Type*} [CommRing R]
  [AddCommGroup E₀] [Module R E₀] [TopologicalSpace E₀] [ContinuousAdd E₀]
  [AddCommGroup E₁] [Module R E₁] [TopologicalSpace E₁] [ContinuousAdd E₁]
  [AddCommGroup F₀] [Module R F₀] [TopologicalSpace F₀]
  [AddCommGroup F₁] [Module R F₁] [TopologicalSpace F₁] [ContinuousAdd F₁]
  [TopologicalSpace R] [ContinuousSMul R E₀] [ContinuousSMul R E₁]

private theorem graph_closure_subset_closure_graph' (f : E₀ →ₗ.[R] E₁) :
    (f.closure.graph : Set (E₀ × E₁)) ⊆ _root_.closure (f.graph : Set (E₀ × E₁)) := by
  by_cases hf : f.IsClosable
  · rw [← hf.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
  · rw [closure_def' hf]; exact subset_closure

/-- **Graph-closure propagation (closed target)**: if `S` is closed and continuous `R`-linear maps
`B₀, B₁, K` satisfy `B₀ x ∈ S.domain` and `S (B₀ x) = B₁ (T x) + K x` for all `x : T.domain`, then
for every `x : T.closure.domain` we have `B₀ x ∈ S.domain` and
`S (B₀ x) = B₁ (T.closure x) + K x`. -/
theorem closure_intertwine_of_isClosed {T : E₀ →ₗ.[R] E₁} {S : F₀ →ₗ.[R] F₁}
    (hS : S.IsClosed) (B₀ : E₀ →L[R] F₀) (B₁ : E₁ →L[R] F₁) (K : E₀ →L[R] F₁)
    (hinter : ∀ x : T.domain, ∃ hx : B₀ x.1 ∈ S.domain, S ⟨B₀ x.1, hx⟩ = B₁ (T x) + K x.1)
    (x : T.closure.domain) :
    ∃ hx : B₀ x.1 ∈ S.domain, S ⟨B₀ x.1, hx⟩ = B₁ (T.closure x) + K x.1 := by
  let Φ : E₀ × E₁ → F₀ × F₁ := fun p ↦ (B₀ p.1, B₁ p.2 + K p.1)
  have hΦ : Continuous Φ :=
    (B₀.continuous.comp continuous_fst).prodMk
      ((B₁.continuous.comp continuous_snd).add (K.continuous.comp continuous_fst))
  have hsub : (T.graph : Set (E₀ × E₁)) ⊆ Φ ⁻¹' (S.graph : Set (F₀ × F₁)) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨u, rfl, rfl⟩ := T.mem_graph_iff.mp hab
    rcases hinter u with ⟨hu, hSu⟩
    exact S.mem_graph_iff.mpr ⟨⟨B₀ u.1, hu⟩, rfl, hSu⟩
  have hcl : _root_.closure (T.graph : Set (E₀ × E₁)) ⊆ Φ ⁻¹' (S.graph : Set (F₀ × F₁)) :=
    closure_minimal hsub (hS.preimage hΦ)
  have hxgraph : (x.1, T.closure x) ∈ _root_.closure (T.graph : Set (E₀ × E₁)) :=
    graph_closure_subset_closure_graph' T (T.closure.mem_graph x)
  obtain ⟨v, hv1, hv2⟩ := S.mem_graph_iff.mp (hcl hxgraph)
  have hv1' : (v : F₀) = B₀ x.1 := hv1
  have hmem : B₀ x.1 ∈ S.domain := by rw [← hv1']; exact v.2
  refine ⟨hmem, ?_⟩
  have hveq : (⟨B₀ x.1, hmem⟩ : S.domain) = v := Subtype.ext hv1'.symm
  rw [hveq, hv2]

/-- **Core-to-domain propagation**: if `W` is an operator core for `T` (`T.HasCore W`), `S` is
closed, and `S (B₀ x) = B₁ (T x) + K x` holds for all `x ∈ W`, then it holds on all of
`T.domain`. -/
theorem hasCore_intertwine_of_isClosed {T : E₀ →ₗ.[R] E₁} {W : Submodule R E₀}
    (hcore : T.HasCore W) {S : F₀ →ₗ.[R] F₁} (hS : S.IsClosed)
    (B₀ : E₀ →L[R] F₀) (B₁ : E₁ →L[R] F₁) (K : E₀ →L[R] F₁)
    (hinter : ∀ x : W,
      ∃ hx : B₀ x.1 ∈ S.domain, S ⟨B₀ x.1, hx⟩ = B₁ (T ⟨x.1, hcore.le_domain x.2⟩) + K x.1)
    (x : T.domain) :
    ∃ hx : B₀ x.1 ∈ S.domain, S ⟨B₀ x.1, hx⟩ = B₁ (T x) + K x.1 := by
  have hinter' : ∀ u : (T.domRestrict W).domain,
      ∃ hu : B₀ u.1 ∈ S.domain, S ⟨B₀ u.1, hu⟩ = B₁ ((T.domRestrict W) u) + K u.1 := by
    intro u
    have huW : u.1 ∈ W := u.2.1
    rcases hinter ⟨u.1, huW⟩ with ⟨hBu, hSu⟩
    refine ⟨hBu, ?_⟩
    have hdom : (T.domRestrict W) u = T ⟨u.1, hcore.le_domain huW⟩ := domRestrict_apply rfl
    rw [hdom, hSu]
  have hxcl : x.1 ∈ (T.domRestrict W).closure.domain := by
    rw [hcore.closure_eq]; exact x.2
  rcases closure_intertwine_of_isClosed hS B₀ B₁ K hinter' ⟨x.1, hxcl⟩ with ⟨hxB, hSx⟩
  refine ⟨hxB, ?_⟩
  have hTeq : (T.domRestrict W).closure ⟨x.1, hxcl⟩ = T x := by
    have hle : (T.domRestrict W).closure ≤ T := hcore.closure_eq.le
    exact hle.2 rfl
  rwa [hTeq] at hSx

/-- **Graph-closure propagation (closable target)**: if `S` is closable and `B₀, B₁, K` satisfy
`B₀ x ∈ S.domain` and `S (B₀ x) = B₁ (T x) + K x` on `T.domain`, then `B₀` maps `T.closure.domain`
into `S.closure.domain` with `S.closure (B₀ x) = B₁ (T.closure x) + K x`. -/
theorem closure_intertwine_of_isClosable [ContinuousAdd F₀] [ContinuousSMul R F₀]
    [ContinuousSMul R F₁] {T : E₀ →ₗ.[R] E₁} {S : F₀ →ₗ.[R] F₁}
    (hS : S.IsClosable) (B₀ : E₀ →L[R] F₀) (B₁ : E₁ →L[R] F₁) (K : E₀ →L[R] F₁)
    (hinter : ∀ x : T.domain, ∃ hx : B₀ x.1 ∈ S.domain, S ⟨B₀ x.1, hx⟩ = B₁ (T x) + K x.1)
    (x : T.closure.domain) :
    ∃ hx : B₀ x.1 ∈ S.closure.domain,
      S.closure ⟨B₀ x.1, hx⟩ = B₁ (T.closure x) + K x.1 := by
  refine closure_intertwine_of_isClosed hS.closure_isClosed B₀ B₁ K (fun u ↦ ?_) x
  rcases hinter u with ⟨hu, hSu⟩
  refine ⟨S.le_closure.1 hu, ?_⟩
  rw [← S.le_closure.2 (x := ⟨B₀ u.1, hu⟩) (y := ⟨B₀ u.1, S.le_closure.1 hu⟩) rfl, hSu]

end ClosurePropagation

/-! ### 2. Graded Hilbert complexes, cocycles, coboundaries, and (un)reduced cohomology -/

/-- A **graded Hilbert complex** over `𝕜` (`ℝ` or `ℂ`): a cochain sequence of Hilbert spaces
`space k` (`k : ℕ`) and densely defined closed unbounded operators
`d k : space k →ₗ.[𝕜] space (k + 1)` satisfying `(d k).range ≤ (d (k + 1)).ker`. -/
structure HilbertComplex (𝕜 : Type*) [RCLike 𝕜] where
  /-- Underlying sequence of Hilbert spaces indexed by cohomological degree `k : ℕ`. -/
  space : ℕ → Type*
  [normedAddCommGroup : ∀ k, NormedAddCommGroup (space k)]
  [innerProductSpace : ∀ k, InnerProductSpace 𝕜 (space k)]
  [completeSpace : ∀ k, CompleteSpace (space k)]
  /-- Closed unbounded differential `d_k : H_k →ₗ.[𝕜] H_{k+1}`. -/
  d : ∀ k : ℕ, space k →ₗ.[𝕜] space (k + 1)
  /-- Each differential `d k` is densely defined. -/
  dense_domain : ∀ k : ℕ, Dense ((d k).domain : Set (space k))
  /-- Each differential `d k` is a closed operator. -/
  isClosed_d : ∀ k : ℕ, (d k).IsClosed
  /-- Cochain condition `im(d_k) ⊆ ker(d_{k+1})`. -/
  range_le_ker : ∀ k : ℕ, PaperLib.LinearPMap.range (d k) ≤ (d (k + 1)).ker

attribute [instance] HilbertComplex.normedAddCommGroup
attribute [instance] HilbertComplex.innerProductSpace
attribute [instance] HilbertComplex.completeSpace

namespace HilbertComplex

section CochainAndMorphisms

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Applying `d (k + 1)` to `d k x` vanishes for every `x : (C.d k).domain`. -/
theorem d_d_eq_zero (C : HilbertComplex 𝕜) (k : ℕ) (x : (C.d k).domain) :
    ∃ hx : C.d k x ∈ (C.d (k + 1)).domain, C.d (k + 1) ⟨C.d k x, hx⟩ = 0 := by
  have hmem : C.d k x ∈ (C.d (k + 1)).ker :=
    C.range_le_ker k (PaperLib.LinearPMap.apply_mem_range (C.d k) x)
  rcases mem_ker_iff.mp hmem with ⟨y, hy, hdy⟩
  exact ⟨hy ▸ y.2, by convert hdy⟩

/-- The **cocycle subspace** `Z^k(C) := ker(d_k)` as a submodule of `C.space k`. -/
def cocycleSubmodule (C : HilbertComplex 𝕜) (k : ℕ) : Submodule 𝕜 (C.space k) :=
  (C.d k).ker

theorem cocycleSubmodule_def (C : HilbertComplex 𝕜) (k : ℕ) :
    C.cocycleSubmodule k = (C.d k).ker := by rfl

@[simp]
theorem mem_cocycleSubmodule_iff (C : HilbertComplex 𝕜) (k : ℕ) {x : C.space k} :
    x ∈ C.cocycleSubmodule k ↔ ∃ hx : x ∈ (C.d k).domain, C.d k ⟨x, hx⟩ = 0 := by
  rw [cocycleSubmodule_def, mem_ker_iff]
  exact ⟨fun ⟨y, hy, hdy⟩ ↦ ⟨hy ▸ y.2, by convert hdy⟩, fun ⟨hx, hdx⟩ ↦ ⟨⟨x, hx⟩, rfl, hdx⟩⟩

/-- Every cocycle submodule `C.cocycleSubmodule k` is closed in `C.space k`. -/
theorem isClosed_cocycleSubmodule (C : HilbertComplex 𝕜) (k : ℕ) :
    _root_.IsClosed (C.cocycleSubmodule k : Set (C.space k)) := by
  rw [cocycleSubmodule_def]
  exact isClosed_ker (C.isClosed_d k)

/-- Closedness instance for `C.cocycleSubmodule k`. -/
instance instIsClosedCocycleSubmodule (C : HilbertComplex 𝕜) (k : ℕ) :
    _root_.IsClosed (C.cocycleSubmodule k : Set (C.space k)) :=
  C.isClosed_cocycleSubmodule k

/-- Completeness instance for the Hilbert subspace `C.cocycleSubmodule k`. -/
instance instCompleteSpaceCocycleSubmodule (C : HilbertComplex 𝕜) (k : ℕ) :
    CompleteSpace (C.cocycleSubmodule k) :=
  (C.isClosed_cocycleSubmodule k).completeSpace_coe

/-- The **ambient coboundary submodule** `B^k(C) ⊆ C.space k` (`⊥` in degree `0` and `(C.d k).range`
in degree `k + 1`). -/
def coboundaryInAmbient (C : HilbertComplex 𝕜) : ∀ k : ℕ, Submodule 𝕜 (C.space k)
  | 0 => ⊥
  | k + 1 => PaperLib.LinearPMap.range (C.d k)

@[simp]
theorem coboundaryInAmbient_zero (C : HilbertComplex 𝕜) :
    C.coboundaryInAmbient 0 = ⊥ := by rfl

@[simp]
theorem coboundaryInAmbient_succ (C : HilbertComplex 𝕜) (k : ℕ) :
    C.coboundaryInAmbient (k + 1) = PaperLib.LinearPMap.range (C.d k) := by rfl

/-- Every coboundary is a cocycle: `B^k(C) ≤ Z^k(C)`. -/
theorem coboundaryInAmbient_le_cocycleSubmodule (C : HilbertComplex 𝕜) :
    ∀ k : ℕ, C.coboundaryInAmbient k ≤ C.cocycleSubmodule k
  | 0 => bot_le
  | k + 1 => C.range_le_ker k

/-- The **ambient reduced coboundary submodule** `B̄^k(C) := closure(B^k(C)) ⊆ C.space k`. -/
def reducedCoboundaryInAmbient (C : HilbertComplex 𝕜) (k : ℕ) : Submodule 𝕜 (C.space k) :=
  (C.coboundaryInAmbient k).topologicalClosure

theorem reducedCoboundaryInAmbient_def (C : HilbertComplex 𝕜) (k : ℕ) :
    C.reducedCoboundaryInAmbient k = (C.coboundaryInAmbient k).topologicalClosure := by rfl

/-- Because `Z^k(C)` is closed, `B̄^k(C) ≤ Z^k(C)` holds in every degree `k`. -/
theorem reducedCoboundaryInAmbient_le_cocycleSubmodule (C : HilbertComplex 𝕜) (k : ℕ) :
    C.reducedCoboundaryInAmbient k ≤ C.cocycleSubmodule k := by
  intro x hx
  rw [reducedCoboundaryInAmbient_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
  exact closure_minimal (C.coboundaryInAmbient_le_cocycleSubmodule k)
    (C.isClosed_cocycleSubmodule k) hx

/-- Unreduced coboundary submodule inside `Z^k(C)`. -/
def coboundarySubmodule (C : HilbertComplex 𝕜) (k : ℕ) : Submodule 𝕜 (C.cocycleSubmodule k) :=
  (C.coboundaryInAmbient k).comap (C.cocycleSubmodule k).subtype

@[simp]
theorem mem_coboundarySubmodule_iff (C : HilbertComplex 𝕜) (k : ℕ)
    {z : C.cocycleSubmodule k} :
    z ∈ C.coboundarySubmodule k ↔ z.1 ∈ C.coboundaryInAmbient k := by rfl

/-- Closed reduced coboundary submodule inside `Z^k(C)`. -/
def reducedCoboundarySubmodule (C : HilbertComplex 𝕜) (k : ℕ) :
    Submodule 𝕜 (C.cocycleSubmodule k) :=
  (C.reducedCoboundaryInAmbient k).comap (C.cocycleSubmodule k).subtype

@[simp]
theorem mem_reducedCoboundarySubmodule_iff (C : HilbertComplex 𝕜) (k : ℕ)
    {z : C.cocycleSubmodule k} :
    z ∈ C.reducedCoboundarySubmodule k ↔ z.1 ∈ C.reducedCoboundaryInAmbient k := by rfl

theorem coboundarySubmodule_le_reduced (C : HilbertComplex 𝕜) (k : ℕ) :
    C.coboundarySubmodule k ≤ C.reducedCoboundarySubmodule k := fun _ hz ↦
  (C.coboundaryInAmbient k).le_topologicalClosure hz

/-- Closedness instance for `C.reducedCoboundarySubmodule k` inside `C.cocycleSubmodule k`. -/
instance instIsClosedReducedCoboundarySubmodule (C : HilbertComplex 𝕜) (k : ℕ) :
    _root_.IsClosed (C.reducedCoboundarySubmodule k : Set (C.cocycleSubmodule k)) :=
  (C.coboundaryInAmbient k).isClosed_topologicalClosure.preimage continuous_subtype_val

/-- The **$k$-th unreduced cohomology** `H^k(C) := Z^k(C) ⧸ B^k(C)` as a `𝕜`-vector space. -/
abbrev UnreducedCohomology (C : HilbertComplex 𝕜) (k : ℕ) : Type _ :=
  (C.cocycleSubmodule k) ⧸ (C.coboundarySubmodule k)

/-- The **$k$-th reduced cohomology** `H̄^k(C) := Z^k(C) ⧸ B̄^k(C)`, canonically a Banach space over
`𝕜` via `instIsClosedReducedCoboundarySubmodule` and `instCompleteSpaceCocycleSubmodule`. -/
abbrev ReducedCohomology (C : HilbertComplex 𝕜) (k : ℕ) : Type _ :=
  (C.cocycleSubmodule k) ⧸ (C.reducedCoboundarySubmodule k)

/-- Canonical quotient map `H^k(C) →ₗ[𝕜] H̄^k(C)` from unreduced to reduced cohomology. -/
def unreducedToReduced (C : HilbertComplex 𝕜) (k : ℕ) :
    C.UnreducedCohomology k →ₗ[𝕜] C.ReducedCohomology k :=
  Submodule.mapQ (C.coboundarySubmodule k) (C.reducedCoboundarySubmodule k) LinearMap.id
    (by simpa using C.coboundarySubmodule_le_reduced k)

/-! ### 3. Bounded cochain morphisms, core extensions, and functoriality -/

/-- A **bounded cochain morphism** `φ : C₁ → C₂` between Hilbert complexes consists of degreewise
continuous linear maps `f k : C₁.space k →L[𝕜] C₂.space k` preserving domains and commuting with
`d`. -/
structure BoundedMorphism (C₁ C₂ : HilbertComplex 𝕜) where
  /-- Degreewise bounded linear operator `C₁.space k →L[𝕜] C₂.space k`. -/
  f : ∀ k : ℕ, C₁.space k →L[𝕜] C₂.space k
  /-- `f k` maps `D(d_{1,k})` into `D(d_{2,k})`. -/
  maps_domain : ∀ (k : ℕ) (x : (C₁.d k).domain), f k x.1 ∈ (C₂.d k).domain
  /-- Cochain commutation `d_{2,k} (f_k x) = f_{k+1} (d_{1,k} x)` on `D(d_{1,k})`. -/
  comm_d : ∀ (k : ℕ) (x : (C₁.d k).domain),
    C₂.d k ⟨f k x.1, maps_domain k x⟩ = f (k + 1) (C₁.d k x)

namespace BoundedMorphism

@[ext]
theorem ext {C₁ C₂ : HilbertComplex 𝕜} {φ ψ : BoundedMorphism C₁ C₂}
    (h : ∀ k, φ.f k = ψ.f k) : φ = ψ := by
  cases φ; cases ψ; simp only [mk.injEq]; funext k; exact h k

/-- Identity bounded morphism on a Hilbert complex `C`. -/
def id (C : HilbertComplex 𝕜) : BoundedMorphism C C where
  f _ := ContinuousLinearMap.id 𝕜 _
  maps_domain _ x := x.2
  comm_d _ _ := rfl

@[simp]
theorem id_f (C : HilbertComplex 𝕜) (k : ℕ) :
    (BoundedMorphism.id C).f k = ContinuousLinearMap.id 𝕜 (C.space k) := by rfl

/-- Composition of bounded cochain morphisms. -/
def comp {C₁ C₂ C₃ : HilbertComplex 𝕜} (ψ : BoundedMorphism C₂ C₃)
    (φ : BoundedMorphism C₁ C₂) : BoundedMorphism C₁ C₃ where
  f k := (ψ.f k).comp (φ.f k)
  maps_domain k x := ψ.maps_domain k ⟨φ.f k x.1, φ.maps_domain k x⟩
  comm_d k x := by
    change C₃.d k ⟨ψ.f k (φ.f k x.1), _⟩ = ψ.f (k + 1) (φ.f (k + 1) (C₁.d k x))
    rw [ψ.comm_d k ⟨φ.f k x.1, φ.maps_domain k x⟩, φ.comm_d k x]

@[simp]
theorem comp_f {C₁ C₂ C₃ : HilbertComplex 𝕜} (ψ : BoundedMorphism C₂ C₃)
    (φ : BoundedMorphism C₁ C₂) (k : ℕ) :
    (ψ.comp φ).f k = (ψ.f k).comp (φ.f k) := by rfl

/-- **Core-to-complex morphism extension**: any degreewise bounded family `f` intertwining `d` on
operator cores `W k` of `C₁.d k` extends automatically to a `BoundedMorphism C₁ C₂`. -/
def ofCore {C₁ C₂ : HilbertComplex 𝕜} (W : ∀ k, Submodule 𝕜 (C₁.space k))
    (hcore : ∀ k, (C₁.d k).HasCore (W k))
    (f : ∀ k : ℕ, C₁.space k →L[𝕜] C₂.space k)
    (hinter : ∀ (k : ℕ) (x : W k), ∃ hx : f k x.1 ∈ (C₂.d k).domain,
      C₂.d k ⟨f k x.1, hx⟩ = f (k + 1) (C₁.d k ⟨x.1, (hcore k).le_domain x.2⟩)) :
    BoundedMorphism C₁ C₂ where
  f := f
  maps_domain k x :=
    (hasCore_intertwine_of_isClosed (hcore k) (C₂.isClosed_d k) (f k) (f (k + 1)) 0
      (fun u ↦ by simpa using hinter k u) x).choose
  comm_d k x := by
    simpa using (hasCore_intertwine_of_isClosed (hcore k) (C₂.isClosed_d k) (f k) (f (k + 1)) 0
      (fun u ↦ by simpa using hinter k u) x).choose_spec

@[simp]
theorem ofCore_f {C₁ C₂ : HilbertComplex 𝕜} (W : ∀ k, Submodule 𝕜 (C₁.space k))
    (hcore : ∀ k, (C₁.d k).HasCore (W k))
    (f : ∀ k : ℕ, C₁.space k →L[𝕜] C₂.space k) (hinter) (k : ℕ) :
    (ofCore W hcore f hinter).f k = f k := by rfl

/-- A bounded cochain morphism maps cocycles into cocycles. -/
theorem maps_cocycle {C₁ C₂ : HilbertComplex 𝕜} (φ : BoundedMorphism C₁ C₂) (k : ℕ)
    {z : C₁.space k} (hz : z ∈ C₁.cocycleSubmodule k) :
    φ.f k z ∈ C₂.cocycleSubmodule k := by
  rcases (C₁.mem_cocycleSubmodule_iff k).mp hz with ⟨hzd, hdz0⟩
  refine (C₂.mem_cocycleSubmodule_iff k).mpr ⟨φ.maps_domain k ⟨z, hzd⟩, ?_⟩
  rw [φ.comm_d k ⟨z, hzd⟩, hdz0, _root_.map_zero]

/-- Continuous linear map induced on cocycle Hilbert subspaces. -/
def mapCocycleCLM {C₁ C₂ : HilbertComplex 𝕜} (φ : BoundedMorphism C₁ C₂) (k : ℕ) :
    C₁.cocycleSubmodule k →L[𝕜] C₂.cocycleSubmodule k :=
  ((φ.f k).comp (C₁.cocycleSubmodule k).subtypeL).codRestrict (C₂.cocycleSubmodule k)
    fun z ↦ φ.maps_cocycle k z.2

@[simp]
theorem mapCocycleCLM_coe {C₁ C₂ : HilbertComplex 𝕜} (φ : BoundedMorphism C₁ C₂) (k : ℕ)
    (z : C₁.cocycleSubmodule k) :
    (φ.mapCocycleCLM k z : C₂.space k) = φ.f k z.1 := by rfl

/-- A bounded cochain morphism maps ambient coboundaries into ambient coboundaries. -/
theorem maps_coboundaryInAmbient {C₁ C₂ : HilbertComplex 𝕜} (φ : BoundedMorphism C₁ C₂) :
    ∀ (k : ℕ) {b : C₁.space k}, b ∈ C₁.coboundaryInAmbient k → φ.f k b ∈ C₂.coboundaryInAmbient k
  | 0, _, hb => by
    rw [coboundaryInAmbient_zero, Submodule.mem_bot] at hb ⊢
    rw [hb, _root_.map_zero]
  | k + 1, _, hb => by
    rcases PaperLib.LinearPMap.mem_range.mp hb with ⟨u, rfl⟩
    exact PaperLib.LinearPMap.mem_range.mpr ⟨⟨φ.f k u.1, φ.maps_domain k u⟩, φ.comm_d k u⟩

/-- By continuity of `φ.f k`, a bounded cochain morphism maps reduced coboundaries into reduced
coboundaries. -/
theorem maps_reducedCoboundaryInAmbient {C₁ C₂ : HilbertComplex 𝕜}
    (φ : BoundedMorphism C₁ C₂) (k : ℕ) {b : C₁.space k}
    (hb : b ∈ C₁.reducedCoboundaryInAmbient k) :
    φ.f k b ∈ C₂.reducedCoboundaryInAmbient k := by
  rw [reducedCoboundaryInAmbient_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hb ⊢
  have hsub : (C₁.coboundaryInAmbient k : Set (C₁.space k)) ⊆
      (φ.f k) ⁻¹' _root_.closure (C₂.coboundaryInAmbient k : Set (C₂.space k)) :=
    fun x hx ↦ subset_closure (φ.maps_coboundaryInAmbient k hx)
  exact closure_minimal hsub (isClosed_closure.preimage (φ.f k).continuous) hb

theorem coboundarySubmodule_le_comap {C₁ C₂ : HilbertComplex 𝕜}
    (φ : BoundedMorphism C₁ C₂) (k : ℕ) :
    C₁.coboundarySubmodule k ≤
      (C₂.coboundarySubmodule k).comap (φ.mapCocycleCLM k).toLinearMap :=
  fun _ hz ↦ φ.maps_coboundaryInAmbient k hz

theorem reducedCoboundarySubmodule_le_ker {C₁ C₂ : HilbertComplex 𝕜}
    (φ : BoundedMorphism C₁ C₂) (k : ℕ) :
    C₁.reducedCoboundarySubmodule k ≤
      LinearMap.ker
        (((C₂.reducedCoboundarySubmodule k).mkQL.comp (φ.mapCocycleCLM k)).toLinearMap) :=
  fun z hz ↦ by
    change (C₂.reducedCoboundarySubmodule k).mkQ (φ.mapCocycleCLM k z) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact φ.maps_reducedCoboundaryInAmbient k hz

/-- Induced `𝕜`-linear map on unreduced cohomology `H^k(C₁) →ₗ[𝕜] H^k(C₂)`. -/
def mapUnreduced {C₁ C₂ : HilbertComplex 𝕜} (φ : BoundedMorphism C₁ C₂) (k : ℕ) :
    C₁.UnreducedCohomology k →ₗ[𝕜] C₂.UnreducedCohomology k :=
  Submodule.mapQ (C₁.coboundarySubmodule k) (C₂.coboundarySubmodule k)
    (φ.mapCocycleCLM k).toLinearMap (φ.coboundarySubmodule_le_comap k)

@[simp]
theorem mapUnreduced_mk {C₁ C₂ : HilbertComplex 𝕜} (φ : BoundedMorphism C₁ C₂) (k : ℕ)
    (z : C₁.cocycleSubmodule k) :
    φ.mapUnreduced k (Submodule.Quotient.mk z) = Submodule.Quotient.mk (φ.mapCocycleCLM k z) := by
  rfl

/-- Induced continuous `𝕜`-linear map on Banach reduced cohomology `H̄^k(C₁) →L[𝕜] H̄^k(C₂)`. -/
def mapReducedCLM {C₁ C₂ : HilbertComplex 𝕜} (φ : BoundedMorphism C₁ C₂) (k : ℕ) :
    C₁.ReducedCohomology k →L[𝕜] C₂.ReducedCohomology k :=
  (C₁.reducedCoboundarySubmodule k).liftQL
    ((C₂.reducedCoboundarySubmodule k).mkQL.comp (φ.mapCocycleCLM k))
    (φ.reducedCoboundarySubmodule_le_ker k)

@[simp]
theorem mapReducedCLM_mk {C₁ C₂ : HilbertComplex 𝕜} (φ : BoundedMorphism C₁ C₂) (k : ℕ)
    (z : C₁.cocycleSubmodule k) :
    φ.mapReducedCLM k (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (φ.mapCocycleCLM k z) := by
  rfl

@[simp]
theorem mapUnreduced_id (C : HilbertComplex 𝕜) (k : ℕ) :
    (BoundedMorphism.id C).mapUnreduced k = LinearMap.id := by
  ext ⟨z, hz⟩; rfl

theorem mapUnreduced_comp {C₁ C₂ C₃ : HilbertComplex 𝕜} (ψ : BoundedMorphism C₂ C₃)
    (φ : BoundedMorphism C₁ C₂) (k : ℕ) :
    (ψ.comp φ).mapUnreduced k = (ψ.mapUnreduced k).comp (φ.mapUnreduced k) := by
  ext ⟨z, hz⟩; rfl

@[simp]
theorem mapReducedCLM_id (C : HilbertComplex 𝕜) (k : ℕ) :
    (BoundedMorphism.id C).mapReducedCLM k = ContinuousLinearMap.id 𝕜 (C.ReducedCohomology k) := by
  ext ⟨z, hz⟩
  exact Quot.inductionOn (motive := fun q ↦
    (BoundedMorphism.id C).mapReducedCLM k q = q) _ (fun _ ↦ rfl)

theorem mapReducedCLM_comp {C₁ C₂ C₃ : HilbertComplex 𝕜} (ψ : BoundedMorphism C₂ C₃)
    (φ : BoundedMorphism C₁ C₂) (k : ℕ) :
    (ψ.comp φ).mapReducedCLM k = (ψ.mapReducedCLM k).comp (φ.mapReducedCLM k) := by
  refine ContinuousLinearMap.ext fun q ↦ Quot.inductionOn q fun _ ↦ rfl

end BoundedMorphism

/-! ### 4. Bounded cochain homotopies, core extension, and homotopy invariance -/

/-- A **bounded cochain homotopy** between `φ, ψ : BoundedMorphism C₁ C₂` consists of continuous
linear operators `h k : C₁.space (k + 1) →L[𝕜] C₂.space k` satisfying `φ₀ - ψ₀ = h₀ d₀` on `D(d₀)`
and `φ_{k+1} - ψ_{k+1} = d_k h_k + h_{k+1} d_{k+1}` on `D(d_{k+1})`. -/
structure BoundedHomotopy {C₁ C₂ : HilbertComplex 𝕜} (φ ψ : BoundedMorphism C₁ C₂) where
  /-- Degree-`(-1)` bounded homotopy operator `C₁.space (k + 1) →L[𝕜] C₂.space k`. -/
  h : ∀ k : ℕ, C₁.space (k + 1) →L[𝕜] C₂.space k
  /-- Degree-`0` chain homotopy relation on `D(C₁.d 0)`. -/
  homotopy_zero : ∀ x : (C₁.d 0).domain, φ.f 0 x.1 - ψ.f 0 x.1 = h 0 (C₁.d 0 x)
  /-- `h k` maps `D(C₁.d (k + 1))` into `D(C₂.d k)`. -/
  maps_domain_succ : ∀ (k : ℕ) (x : (C₁.d (k + 1)).domain), h k x.1 ∈ (C₂.d k).domain
  /-- Degree-`(k + 1)` chain homotopy relation on `D(C₁.d (k + 1))`. -/
  homotopy_succ : ∀ (k : ℕ) (x : (C₁.d (k + 1)).domain),
    φ.f (k + 1) x.1 - ψ.f (k + 1) x.1 =
      C₂.d k ⟨h k x.1, maps_domain_succ k x⟩ + h (k + 1) (C₁.d (k + 1) x)

namespace BoundedHomotopy

/-- **Core-to-complex homotopy extension**: if bounded operators `h k` satisfy the chain homotopy
identities on operator cores `W k` of `C₁.d k`, they extend to a full `BoundedHomotopy φ ψ`. -/
def ofCore {C₁ C₂ : HilbertComplex 𝕜} {φ ψ : BoundedMorphism C₁ C₂}
    (W : ∀ k, Submodule 𝕜 (C₁.space k)) (hcore : ∀ k, (C₁.d k).HasCore (W k))
    (h : ∀ k : ℕ, C₁.space (k + 1) →L[𝕜] C₂.space k)
    (hzero : ∀ x : W 0,
      φ.f 0 x.1 - ψ.f 0 x.1 = h 0 (C₁.d 0 ⟨x.1, (hcore 0).le_domain x.2⟩))
    (hsucc : ∀ (k : ℕ) (x : W (k + 1)), ∃ hx : h k x.1 ∈ (C₂.d k).domain,
      φ.f (k + 1) x.1 - ψ.f (k + 1) x.1 =
        C₂.d k ⟨h k x.1, hx⟩ +
          h (k + 1) (C₁.d (k + 1) ⟨x.1, (hcore (k + 1)).le_domain x.2⟩)) :
    BoundedHomotopy φ ψ where
  h := h
  homotopy_zero x := by
    let Φ : C₁.space 0 × C₁.space 1 → C₂.space 0 :=
      fun p ↦ (φ.f 0 p.1 - ψ.f 0 p.1) - h 0 p.2
    have hΦ : Continuous Φ :=
      (((φ.f 0).continuous.comp continuous_fst).sub
        ((ψ.f 0).continuous.comp continuous_fst)).sub
        ((h 0).continuous.comp continuous_snd)
    have hsub : (((C₁.d 0).domRestrict (W 0)).graph : Set (C₁.space 0 × C₁.space 1)) ⊆
        Φ ⁻¹' {0} := by
      rintro ⟨a, b⟩ hab
      obtain ⟨u, rfl, rfl⟩ := ((C₁.d 0).domRestrict (W 0)).mem_graph_iff.mp hab
      have hdom : ((C₁.d 0).domRestrict (W 0)) u =
          C₁.d 0 ⟨u.1, (hcore 0).le_domain u.2.1⟩ := domRestrict_apply rfl
      change (φ.f 0 u.1 - ψ.f 0 u.1) - h 0 (((C₁.d 0).domRestrict (W 0)) u) = 0
      rw [hdom, hzero ⟨u.1, u.2.1⟩, sub_self]
    have hcl : _root_.closure
        (((C₁.d 0).domRestrict (W 0)).graph : Set (C₁.space 0 × C₁.space 1)) ⊆ Φ ⁻¹' {0} :=
      closure_minimal hsub (isClosed_singleton.preimage hΦ)
    have hxcl : x.1 ∈ ((C₁.d 0).domRestrict (W 0)).closure.domain := by
      rw [(hcore 0).closure_eq]; exact x.2
    have hTeq : ((C₁.d 0).domRestrict (W 0)).closure ⟨x.1, hxcl⟩ = C₁.d 0 x :=
      (hcore 0).closure_eq.le.2 rfl
    have hxgraph : (x.1, C₁.d 0 x) ∈ _root_.closure
        (((C₁.d 0).domRestrict (W 0)).graph : Set (C₁.space 0 × C₁.space 1)) := by
      rw [← hTeq]
      exact graph_closure_subset_closure_graph' _
        (((C₁.d 0).domRestrict (W 0)).closure.mem_graph ⟨x.1, hxcl⟩)
    exact sub_eq_zero.mp (hcl hxgraph)
  maps_domain_succ k x :=
    (hasCore_intertwine_of_isClosed (hcore (k + 1)) (C₂.isClosed_d k)
      (h k) (-h (k + 1)) (φ.f (k + 1) - ψ.f (k + 1))
      (fun u ↦ by
        rcases hsucc k u with ⟨hu, heq⟩
        refine ⟨hu, ?_⟩
        simp only [_root_.neg_apply, _root_.sub_apply]
        rw [heq]; abel) x).choose
  homotopy_succ k x := by
    have hsp := (hasCore_intertwine_of_isClosed (hcore (k + 1)) (C₂.isClosed_d k)
      (h k) (-h (k + 1)) (φ.f (k + 1) - ψ.f (k + 1))
      (fun u ↦ by
        rcases hsucc k u with ⟨hu, heq⟩
        refine ⟨hu, ?_⟩
        simp only [_root_.neg_apply, _root_.sub_apply]
        rw [heq]; abel) x).choose_spec
    simp only [_root_.neg_apply, _root_.sub_apply] at hsp
    rw [hsp]; abel

/-- Difference of cocycle images under chain-homotopic morphisms lies in `coboundaryInAmbient`. -/
theorem sub_mem_coboundaryInAmbient {C₁ C₂ : HilbertComplex 𝕜} {φ ψ : BoundedMorphism C₁ C₂}
    (H : BoundedHomotopy φ ψ) :
    ∀ (k : ℕ) (z : C₁.cocycleSubmodule k),
      φ.f k z.1 - ψ.f k z.1 ∈ C₂.coboundaryInAmbient k
  | 0, z => by
    rcases (C₁.mem_cocycleSubmodule_iff 0).mp z.2 with ⟨hzd, hdz0⟩
    rw [coboundaryInAmbient_zero, Submodule.mem_bot, H.homotopy_zero ⟨z.1, hzd⟩, hdz0,
      _root_.map_zero]
  | k + 1, z => by
    rcases (C₁.mem_cocycleSubmodule_iff (k + 1)).mp z.2 with ⟨hzd, hdz0⟩
    rw [coboundaryInAmbient_succ, H.homotopy_succ k ⟨z.1, hzd⟩, hdz0, _root_.map_zero, add_zero]
    exact PaperLib.LinearPMap.apply_mem_range (C₂.d k) _

/-- **Homotopy invariance of unreduced cohomology**: chain-homotopic bounded morphisms induce
identical linear maps on `UnreducedCohomology` in every degree. -/
theorem mapUnreduced_eq {C₁ C₂ : HilbertComplex 𝕜} {φ ψ : BoundedMorphism C₁ C₂}
    (H : BoundedHomotopy φ ψ) (k : ℕ) :
    φ.mapUnreduced k = ψ.mapUnreduced k := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [BoundedMorphism.mapUnreduced_mk, BoundedMorphism.mapUnreduced_mk,
    Submodule.Quotient.eq, mem_coboundarySubmodule_iff]
  exact H.sub_mem_coboundaryInAmbient k z

/-- **Homotopy invariance of reduced Banach cohomology**: chain-homotopic bounded morphisms induce
identical continuous linear maps on `ReducedCohomology` in every degree. -/
theorem mapReducedCLM_eq {C₁ C₂ : HilbertComplex 𝕜} {φ ψ : BoundedMorphism C₁ C₂}
    (H : BoundedHomotopy φ ψ) (k : ℕ) :
    φ.mapReducedCLM k = ψ.mapReducedCLM k := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [BoundedMorphism.mapReducedCLM_mk, BoundedMorphism.mapReducedCLM_mk,
    Submodule.Quotient.eq]
  exact C₂.coboundarySubmodule_le_reduced k (H.sub_mem_coboundaryInAmbient k z)

end BoundedHomotopy

end CochainAndMorphisms

/-! ### 5. Concrete nontrivial Hilbert complex witness -/

section Witness

/-- The constant-rank-`1` graded Hilbert complex over `𝕜` with `space k = 𝕜` and zero differentials,
modeling the de Rham / $L^2$ complex of a point (replicated across degrees) with `H̄^0 ≅ 𝕜`. -/
def singleScalarComplex (𝕜 : Type*) [RCLike 𝕜] : HilbertComplex 𝕜 where
  space _ := 𝕜
  d _ := (0 : 𝕜 →ₗ[𝕜] 𝕜).toPMap ⊤
  dense_domain _ := by rw [LinearMap.toPMap_domain, Submodule.top_coe]; exact dense_univ
  isClosed_d _ := by
    have hgraph : (((0 : 𝕜 →ₗ[𝕜] 𝕜).toPMap ⊤).graph : Set (𝕜 × 𝕜)) = {p | 0 = p.2} := by
      ext ⟨a, b⟩
      simp [mem_graph_iff]
    rw [IsClosed, hgraph]
    exact isClosed_eq continuous_const continuous_snd
  range_le_ker _ := by
    intro y hy
    rcases PaperLib.LinearPMap.mem_range.mp hy with ⟨x, rfl⟩
    exact mem_ker_iff.mpr ⟨⟨0, trivial⟩, rfl, rfl⟩

/-- Concrete nontriviality witness: `(singleScalarComplex 𝕜).ReducedCohomology 0` is nontrivial
(`H̄^0 ≅ 𝕜 ≠ 0`). -/
theorem nontrivial_reducedCohomology_singleScalarComplex (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial ((singleScalarComplex 𝕜).ReducedCohomology 0) := by
  let v : (singleScalarComplex 𝕜).space 0 := (1 : 𝕜)
  have h1 : v ∈ (singleScalarComplex 𝕜).cocycleSubmodule 0 :=
    ((singleScalarComplex 𝕜).mem_cocycleSubmodule_iff 0).mpr ⟨trivial, rfl⟩
  refine ⟨⟨Submodule.Quotient.mk ⟨v, h1⟩, 0, ?_⟩⟩
  intro heq
  rw [Submodule.Quotient.mk_eq_zero, mem_reducedCoboundarySubmodule_iff,
    reducedCoboundaryInAmbient_def, coboundaryInAmbient_zero] at heq
  have hcl : (⊥ : Submodule 𝕜 ((singleScalarComplex 𝕜).space 0)).topologicalClosure = ⊥ := by
    refine _root_.IsClosed.submodule_topologicalClosure_eq ?_
    change _root_.IsClosed ({(0 : 𝕜)} : Set 𝕜)
    exact isClosed_singleton
  rw [hcl, Submodule.mem_bot] at heq
  have hv0 : (1 : 𝕜) = 0 := heq
  exact one_ne_zero hv0

end Witness

end HilbertComplex

end LinearPMap
