/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Partially Defined Operators, Accretivity, $m$-Accretivity, and Closability

Core definitions and algebraic API for partially defined linear or nonlinear operators
$T : \mathrm{dom}(T) \subseteq E \to F$ on real normed spaces, including restriction,
operator inclusion, shifted resolvent operators $S_\lambda = \mathrm{id} + \lambda T$,
accretivity, $m$-accretivity, graph closedness, closability, graph closure, and the canonical
embedding from `LinearPMap ℝ E F`.

## Main declarations

- `Analysis.PartialOperator`: partially defined operator `domain : Set E` and `toFun : domain → F`,
  with `PartialOperator.apply`, `@[ext] PartialOperator.ext`, `PartialOrder`, and
  `PartialOperator.restrict`.
- `Analysis.PartialOperator.shifted`: shifted operator `S_λ = id + λ • T`.
- `Analysis.IsAccretive`, `Analysis.IsMAccretive`: accretivity and $m$-accretivity predicates.
- `Analysis.IsClosedOperator`, `Analysis.IsClosableOperator`, `Analysis.PartialOperator.closure`:
  graph closedness, nonlinear closability, and graph closure.
- `Analysis.LinearPMap.toPartialOperator`: canonical embedding of `LinearPMap ℝ E F`.
-/

@[expose] public section

open Filter Set Topology

namespace Analysis

/-- A partially defined operator $T : \mathrm{dom}(T) \subseteq E \to F$ between types,
packaged as a domain subset `domain : Set E` and a map `toFun : domain → F`. -/
structure PartialOperator (E F : Type*) where
  /-- The domain $\mathrm{dom}(T) \subseteq E$ on which the operator is defined. -/
  domain : Set E
  /-- The action of the operator on elements of `domain`. -/
  toFun : domain → F

namespace PartialOperator

section Basic

variable {E F : Type*}

/-- Evaluation of a partially defined operator `T` at a point `x` with proof `hx : x ∈ T.domain`. -/
def apply (T : PartialOperator E F) (x : E) (hx : x ∈ T.domain) : F :=
  T.toFun ⟨x, hx⟩

@[simp]
theorem apply_mk (D : Set E) (f : D → F) (x : E) (hx : x ∈ D) :
    (PartialOperator.mk D f).apply x hx = f ⟨x, hx⟩ := rfl

/-- Extensionality for partially defined operators: equality of domains and pointwise values on the
common domain implies equality of operators. -/
@[ext]
theorem ext {T₁ T₂ : PartialOperator E F} (hdom : T₁.domain = T₂.domain)
    (happ : ∀ x (hx₁ : x ∈ T₁.domain) (hx₂ : x ∈ T₂.domain),
      T₁.apply x hx₁ = T₂.apply x hx₂) :
    T₁ = T₂ := by
  cases T₁ with
  | mk D₁ f₁ =>
    cases T₂ with
    | mk D₂ f₂ =>
      simp only at hdom
      subst hdom
      congr
      ext ⟨x, hx⟩
      exact happ x hx hx

/-- Partial order on `PartialOperator E F` given by graph inclusion ($T_1 \subseteq T_2$). -/
instance instPartialOrder : PartialOrder (PartialOperator E F) where
  le T₁ T₂ := ∃ hdom : T₁.domain ⊆ T₂.domain,
    ∀ x (hx : x ∈ T₁.domain), T₂.apply x (hdom hx) = T₁.apply x hx
  le_refl T := ⟨Subset.rfl, fun _ _ ↦ rfl⟩
  le_trans T₁ T₂ T₃ h₁₂ h₂₃ := by
    rcases h₁₂ with ⟨d₁₂, f₁₂⟩
    rcases h₂₃ with ⟨d₂₃, f₂₃⟩
    exact ⟨d₁₂.trans d₂₃, fun x hx ↦ (f₂₃ x (d₁₂ hx)).trans (f₁₂ x hx)⟩
  le_antisymm T₁ T₂ h₁₂ h₂₁ := by
    rcases h₁₂ with ⟨d₁₂, f₁₂⟩
    rcases h₂₁ with ⟨d₂₁, _⟩
    exact PartialOperator.ext (Subset.antisymm d₁₂ d₂₁)
      fun x hx₁ hx₂ ↦ (f₁₂ x hx₁).symm

/-- Characterization of operator inclusion `T₁ ≤ T₂`. -/
theorem le_def {T₁ T₂ : PartialOperator E F} :
    T₁ ≤ T₂ ↔ ∃ hdom : T₁.domain ⊆ T₂.domain,
      ∀ x (hx : x ∈ T₁.domain), T₂.apply x (hdom hx) = T₁.apply x hx :=
  Iff.rfl

/-- Domain inclusion extracted from `T₁ ≤ T₂`. -/
theorem domain_subset_of_le {T₁ T₂ : PartialOperator E F} (h : T₁ ≤ T₂) :
    T₁.domain ⊆ T₂.domain :=
  h.1

/-- Value agreement extracted from `T₁ ≤ T₂`. -/
theorem apply_eq_of_le {T₁ T₂ : PartialOperator E F} (h : T₁ ≤ T₂)
    {x : E} (hx : x ∈ T₁.domain) :
    T₂.apply x (h.1 hx) = T₁.apply x hx :=
  h.2 x hx

/-- Restriction $T_{|S}$ of `T` to `T.domain ∩ S`. -/
def restrict (T : PartialOperator E F) (S : Set E) : PartialOperator E F where
  domain := T.domain ∩ S
  toFun x := T.apply x.1 x.2.1

@[simp]
theorem restrict_domain (T : PartialOperator E F) (S : Set E) :
    (T.restrict S).domain = T.domain ∩ S := rfl

@[simp]
theorem restrict_apply (T : PartialOperator E F) (S : Set E) (x : E)
    (hx : x ∈ (T.restrict S).domain) :
    (T.restrict S).apply x hx = T.apply x hx.1 := rfl

/-- When `S ⊆ T.domain`, the domain of `T.restrict S` is `S`. -/
theorem restrict_domain_of_subset {T : PartialOperator E F} {S : Set E} (hS : S ⊆ T.domain) :
    (T.restrict S).domain = S :=
  inter_eq_right.mpr hS

/-- A restriction is always below the ambient operator: `T.restrict S ≤ T`. -/
theorem restrict_le (T : PartialOperator E F) (S : Set E) :
    T.restrict S ≤ T :=
  ⟨inter_subset_left, fun _ _ ↦ rfl⟩

/-- The graph $\mathcal{G}(T) = \{(x, T x) \mid x \in \mathrm{dom}(T)\} \subseteq E \times F$. -/
def graph (T : PartialOperator E F) : Set (E × F) :=
  {p : E × F | ∃ hp : p.1 ∈ T.domain, T.apply p.1 hp = p.2}

@[simp]
theorem mem_graph_iff (T : PartialOperator E F) (p : E × F) :
    p ∈ T.graph ↔ ∃ hp : p.1 ∈ T.domain, T.apply p.1 hp = p.2 := Iff.rfl

theorem apply_mem_graph (T : PartialOperator E F) {x : E} (hx : x ∈ T.domain) :
    (x, T.apply x hx) ∈ T.graph :=
  ⟨hx, rfl⟩

theorem graph_mono {T₁ T₂ : PartialOperator E F} (h : T₁ ≤ T₂) :
    T₁.graph ⊆ T₂.graph := by
  rintro ⟨x, y⟩ ⟨hx, hxy⟩
  exact ⟨h.1 hx, (h.2 x hx).trans hxy⟩

end Basic

section Shifted

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The shifted operator $S_\lambda = \mathrm{id} + \lambda T$ acting on `T.domain`. -/
def shifted (T : PartialOperator E E) (lam : ℝ) : PartialOperator E E where
  domain := T.domain
  toFun x := x.1 + lam • T.toFun x

@[simp]
theorem shifted_domain (T : PartialOperator E E) (lam : ℝ) :
    (T.shifted lam).domain = T.domain := rfl

@[simp]
theorem shifted_apply (T : PartialOperator E E) (lam : ℝ) (x : E) (hx : x ∈ T.domain) :
    (T.shifted lam).apply x hx = x + lam • T.apply x hx := rfl

/-- Surjectivity of $S_\lambda = \mathrm{id} + \lambda T$ onto `E`. -/
def IsShiftedSurjective (T : PartialOperator E E) (lam : ℝ) : Prop :=
  ∀ y : E, ∃ x : E, ∃ hx : x ∈ T.domain, x + lam • T.apply x hx = y

/-- Injectivity of $S_\lambda = \mathrm{id} + \lambda T$ on `T.domain`. -/
def IsShiftedInjective (T : PartialOperator E E) (lam : ℝ) : Prop :=
  ∀ ⦃u⦄ (hu : u ∈ T.domain) ⦃v⦄ (hv : v ∈ T.domain),
    u + lam • T.apply u hu = v + lam • T.apply v hv → u = v

theorem isShiftedInjective_mono {T₁ T₂ : PartialOperator E E} (h : T₁ ≤ T₂) {lam : ℝ}
    (hinj : T₂.IsShiftedInjective lam) :
    T₁.IsShiftedInjective lam := by
  intro u hu v hv heq
  apply hinj (h.1 hu) (h.1 hv)
  simpa [h.2 u hu, h.2 v hv] using heq

end Shifted

end PartialOperator

section Accretivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A partially defined operator $T : \mathrm{dom}(T) \subseteq E \to E$ is **accretive** if
$\|u - v\| \le \|(u + \lambda T u) - (v + \lambda T v)\|$ for all $\lambda > 0$ and all
$u, v \in \mathrm{dom}(T)$. -/
def IsAccretive (T : PartialOperator E E) : Prop :=
  ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃u⦄ (hu : u ∈ T.domain) ⦃v⦄ (hv : v ∈ T.domain),
    ‖u - v‖ ≤ ‖(u + lam • T.apply u hu) - (v + lam • T.apply v hv)‖

theorem isAccretive_iff (T : PartialOperator E E) :
    IsAccretive T ↔
      ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃u⦄ (hu : u ∈ T.domain) ⦃v⦄ (hv : v ∈ T.domain),
        ‖u - v‖ ≤ ‖(u + lam • T.apply u hu) - (v + lam • T.apply v hv)‖ :=
  Iff.rfl

/-- Accretivity passes downward to smaller operators ($T_1 \subseteq T_2$). -/
theorem IsAccretive.of_le {T₁ T₂ : PartialOperator E E} (hT₂ : IsAccretive T₂)
    (h : T₁ ≤ T₂) : IsAccretive T₁ := by
  intro lam hlam u hu v hv
  have hle := hT₂ hlam (h.1 hu) (h.1 hv)
  simpa [h.2 u hu, h.2 v hv] using hle

/-- A partially defined operator $T : \mathrm{dom}(T) \subseteq E \to E$ is **$m$-accretive** if
$T$ is accretive and $\mathrm{id} + \lambda T : \mathrm{dom}(T) \to E$ is surjective for every
$\lambda > 0$. -/
def IsMAccretive (T : PartialOperator E E) : Prop :=
  IsAccretive T ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → T.IsShiftedSurjective lam

theorem isMAccretive_iff (T : PartialOperator E E) :
    IsMAccretive T ↔
      IsAccretive T ∧ ∀ ⦃lam : ℝ⦄, 0 < lam → T.IsShiftedSurjective lam :=
  Iff.rfl

end Accretivity

section ClosedAndClosable

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- A partially defined operator `T` is **closed** if its graph $\mathcal{G}(T)$ is closed in
$E \times F$. -/
def IsClosedOperator (T : PartialOperator E F) : Prop :=
  IsClosed T.graph

theorem isClosedOperator_iff (T : PartialOperator E F) :
    IsClosedOperator T ↔ IsClosed T.graph := Iff.rfl

/-- A partially defined operator `T` is **closable** if the topological closure
$\overline{\mathcal{G}(T)} \subseteq E \times F$ is the graph of a single-valued operator. -/
def IsClosableOperator (T : PartialOperator E F) : Prop :=
  ∀ ⦃x : E⦄ ⦃y₁ y₂ : F⦄, (x, y₁) ∈ closure T.graph → (x, y₂) ∈ closure T.graph → y₁ = y₂

theorem isClosableOperator_iff (T : PartialOperator E F) :
    IsClosableOperator T ↔
      ∀ ⦃x : E⦄ ⦃y₁ y₂ : F⦄,
        (x, y₁) ∈ closure T.graph → (x, y₂) ∈ closure T.graph → y₁ = y₂ :=
  Iff.rfl

/-- The graph closure $\overline{T}$ of a partially defined operator `T`, defined on
$\{x \in E \mid \exists y \in F,\; (x, y) \in \overline{\mathcal{G}(T)}\}$. -/
noncomputable def PartialOperator.closure (T : PartialOperator E F) : PartialOperator E F where
  domain := {x : E | ∃ y : F, (x, y) ∈ _root_.closure T.graph}
  toFun x := Classical.choose x.2

@[simp]
theorem PartialOperator.closure_domain (T : PartialOperator E F) :
    T.closure.domain = {x : E | ∃ y : F, (x, y) ∈ _root_.closure T.graph} := rfl

theorem PartialOperator.closure_apply_mem_closure (T : PartialOperator E F)
    {x : E} (hx : x ∈ T.closure.domain) :
    (x, T.closure.apply x hx) ∈ _root_.closure T.graph :=
  Classical.choose_spec hx

theorem PartialOperator.closure_apply_eq {T : PartialOperator E F}
    (hT : IsClosableOperator T) {x : E} (hx : x ∈ T.closure.domain) {y : F}
    (hy : (x, y) ∈ _root_.closure T.graph) :
    T.closure.apply x hx = y :=
  hT (T.closure_apply_mem_closure hx) hy

/-- A closable operator is bounded above by its closure: `T ≤ T.closure`. -/
theorem PartialOperator.le_closure {T : PartialOperator E F} (hT : IsClosableOperator T) :
    T ≤ T.closure := by
  refine ⟨fun x hx ↦ ⟨T.apply x hx, subset_closure (T.apply_mem_graph hx)⟩, fun x hx ↦ ?_⟩
  exact T.closure_apply_eq hT _ (subset_closure (T.apply_mem_graph hx))

/-- For a closable operator `T`, the graph of `T.closure` equals `_root_.closure T.graph`. -/
theorem PartialOperator.closure_graph_eq {T : PartialOperator E F} (hT : IsClosableOperator T) :
    T.closure.graph = _root_.closure T.graph := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hxy⟩
    have h1 := T.closure_apply_mem_closure hx
    dsimp only at h1 hxy
    rwa [← hxy]
  · intro hxy
    exact ⟨⟨y, hxy⟩, T.closure_apply_eq hT ⟨y, hxy⟩ hxy⟩

/-- The closure of a closable operator is closed. -/
theorem isClosedOperator_closure {T : PartialOperator E F} (hT : IsClosableOperator T) :
    IsClosedOperator T.closure := by
  rw [isClosedOperator_iff, T.closure_graph_eq hT]
  exact isClosed_closure

end ClosedAndClosable

section LinearBridge

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Canonical coercion of a partial linear map `A : E →ₗ.[ℝ] F` to `PartialOperator E F`. -/
def toPartialOperator (A : E →ₗ.[ℝ] F) : PartialOperator E F where
  domain := (A.domain : Set E)
  toFun x := A x

@[simp]
theorem toPartialOperator_domain (A : E →ₗ.[ℝ] F) :
    (toPartialOperator A).domain = (A.domain : Set E) := rfl

@[simp]
theorem toPartialOperator_apply (A : E →ₗ.[ℝ] F) (x : E) (hx : x ∈ A.domain) :
    (toPartialOperator A).apply x hx = A ⟨x, hx⟩ := rfl

theorem toPartialOperator_le_iff {A B : E →ₗ.[ℝ] F} :
    toPartialOperator A ≤ toPartialOperator B ↔ A ≤ B := by
  constructor
  · rintro ⟨hdom, happ⟩
    refine ⟨hdom, fun x y hxy ↦ ?_⟩
    have h1 := (happ x.1 x.2).symm
    have h2 : A x = (toPartialOperator A).apply x.1 x.2 := rfl
    have h3 : (toPartialOperator B).apply x.1 (hdom x.2) = B ⟨x.1, hdom x.2⟩ := rfl
    have h4 : B ⟨x.1, hdom x.2⟩ = B y := by
      congr 1
      exact Subtype.ext hxy
    exact h2.trans (h1.trans (h3.trans h4))
  · rintro ⟨hdom, happ⟩
    exact ⟨hdom, fun x hx ↦ (happ (x := ⟨x, hx⟩) (y := ⟨x, hdom hx⟩) rfl).symm⟩

end LinearBridge

end Analysis
