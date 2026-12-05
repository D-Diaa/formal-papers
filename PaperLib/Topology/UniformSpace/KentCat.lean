module

public import PaperLib.Topology.UniformSpace.LimitModification
public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.FinitelyWellComplete
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.Topology.Category.TopCat.Basic

import Mathlib.Topology.Algebra.Ring.Real

/-!
# The Topological Category of Kent Convergence Spaces

This module bundles functional Kent convergence structures (`FilterConvergence.IsKentSpace`) into
`FilterConvergence.KentConvergence` and the concrete category `CategoryTheory.KentCat`. On
`KentConvergence X`, `ξ ≤ τ` means `ξ` is finer than `τ` (`∀ F, ξ.limit F ⊆ τ.limit F`), matching
`TopologicalSpace` and `FilterConvergence.IsFiner`: `⊥` is discrete `{x | F ≤ pure x}`, `⊤` is
antidiscrete `Set.univ`, `sInf` intersects limits, and `sSup` takes unions with `{x | F ≤ pure x}`.
We develop initial/final lifts (`initialKent`, `finalKent`), isolated and prime convergences
(`IsIsolatedPoint`, `IsPrimeConvergence`, `primeConvergence`), `TopologicalOver` and
`FinitelyWellComplete` on `KentCat`, embeddings from `TopCat` and `ConvCat`, initial density
(`isInitiallyDense`), and witnesses on `Bool`, `Fin 3`, and `ℝ`.

## Main declarations

- `FilterConvergence.KentConvergence`, `FilterConvergence.KentConvergence.instCompleteLattice`,
  `FilterConvergence.initialKent`, `FilterConvergence.finalKent`,
  `FilterConvergence.IsIsolatedPoint`, `FilterConvergence.IsPrimeConvergence`,
  `FilterConvergence.primeConvergence`.
- `CategoryTheory.KentCat`, `CategoryTheory.KentCat.forgetFunctor`,
  `CategoryTheory.KentCat.instTopologicalOverForgetFunctor`,
  `CategoryTheory.KentCat.instFinitelyWellComplete`, `CategoryTheory.KentCat.fromTopCat`,
  `CategoryTheory.KentCat.fromConvCat`, `CategoryTheory.KentCat.isInitiallyDense`.
-/

public section

section KentConvergenceLattice
namespace FilterConvergence
open Filter
universe u v w

/-- Bundled Kent convergence structure pairing a limit operator with `IsKentSpace`. -/
structure KentConvergence (X : Type u) where
  /-- The underlying filter limit operator assigning limit points to each filter. -/
  limit : Filter X → Set X
  /-- Proof that `limit` is a centered preconvergence. -/
  isKent : IsKentSpace limit

namespace KentConvergence
variable {X : Type u}

/-- Two `KentConvergence` structures on `X` are equal iff their limit operators agree. -/
@[ext] lemma ext {ξ τ : KentConvergence X} (h : ∀ F : Filter X, ξ.limit F = τ.limit F) :
    ξ = τ := by cases ξ; cases τ; congr; exact funext h

lemma ext_mem {ξ τ : KentConvergence X}
    (h : ∀ F x, x ∈ ξ.limit F ↔ x ∈ τ.limit F) : ξ = τ := ext fun F ↦ Set.ext (h F)

@[simp] lemma mk_limit (L : Filter X → Set X) (hL : IsKentSpace L) :
    ({ limit := L, isKent := hL } : KentConvergence X).limit = L := by rfl

lemma mem_of_le (ξ : KentConvergence X) {F G : Filter X} {x : X} (hx : x ∈ ξ.limit G)
    (hFG : F ≤ G) : x ∈ ξ.limit F := ξ.isKent.1 hFG hx

lemma mem_pure (ξ : KentConvergence X) (x : X) : x ∈ ξ.limit (pure x) := ξ.isKent.2 x

@[simp, grind .] lemma mem_limit_bot (ξ : KentConvergence X) (x : X) : x ∈ ξ.limit ⊥ := by
  rw [ξ.isKent.apply_bot]; trivial

/-- Complete lattice on `KentConvergence X` (`ξ ≤ τ` means `ξ` is finer than `τ`: `⊥` is
discrete `{x | F ≤ pure x}`, `⊤` is antidiscrete `Set.univ`, `sInf` intersects limits, and `sSup`
takes unions with `{x | F ≤ pure x}`). -/
instance instCompleteLattice : CompleteLattice (KentConvergence X) where
  le ξ τ := IsFiner ξ.limit τ.limit
  le_refl _ := IsFiner.refl _; le_trans _ _ _ := IsFiner.trans
  le_antisymm _ _ h₁ h₂ := ext fun F ↦ Set.Subset.antisymm (h₁ F) (h₂ F)
  bot := ⟨fun F ↦ {x : X | F ≤ pure x},
    ⟨fun _ _ hFG _ hx ↦ hFG.trans hx, fun _ ↦ Set.mem_ofPred_eq.mpr le_rfl⟩⟩
  bot_le ξ _ _ hx := ξ.mem_of_le (ξ.mem_pure _) hx
  top := ⟨fun _ ↦ Set.univ, ⟨fun _ _ _ ↦ Set.Subset.rfl, fun _ ↦ Set.mem_univ _⟩⟩
  le_top _ _ _ _ := Set.mem_univ _
  inf ξ τ := ⟨fun F ↦ ξ.limit F ∩ τ.limit F, ⟨fun _ _ hFG _ ⟨h₁, h₂⟩ ↦
    ⟨ξ.mem_of_le h₁ hFG, τ.mem_of_le h₂ hFG⟩, fun x ↦ ⟨ξ.mem_pure x, τ.mem_pure x⟩⟩⟩
  inf_le_left _ _ _ := Set.inter_subset_left; inf_le_right _ _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ F := Set.subset_inter (h₁ F) (h₂ F)
  sup ξ τ := ⟨fun F ↦ ξ.limit F ∪ τ.limit F, ⟨fun _ _ hFG _ h ↦ h.elim
    (fun h₁ ↦ Or.inl (ξ.mem_of_le h₁ hFG)) (fun h₂ ↦ Or.inr (τ.mem_of_le h₂ hFG)),
    fun x ↦ Or.inl (ξ.mem_pure x)⟩⟩
  le_sup_left _ _ _ := Set.subset_union_left; le_sup_right _ _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ F := Set.union_subset (h₁ F) (h₂ F)
  sInf Ξ := ⟨fun F ↦ ⋂ ξ ∈ Ξ, ξ.limit F, ⟨fun _ _ hFG _ hx ↦ Set.mem_iInter₂.mpr
    fun ξ hξ ↦ ξ.mem_of_le (Set.mem_iInter₂.mp hx ξ hξ) hFG,
    fun x ↦ Set.mem_iInter₂.mpr fun ξ _ ↦ ξ.mem_pure x⟩⟩
  isGLB_sInf _ := ⟨fun _ hξ _ ↦ Set.biInter_subset_of_mem hξ,
    fun _ hσ _ _ hx ↦ Set.mem_iInter₂.mpr fun ξ hξ ↦ hσ hξ _ hx⟩
  sSup Ξ := ⟨fun F ↦ (⋃ ξ ∈ Ξ, ξ.limit F) ∪ {x : X | F ≤ pure x}, ⟨fun _ _ hFG _ hx ↦ hx.elim
    (fun hu ↦ Or.inl (by rcases Set.mem_iUnion₂.mp hu with ⟨ξ, hξ, hm⟩; exact
      Set.mem_iUnion₂.mpr ⟨ξ, hξ, ξ.mem_of_le hm hFG⟩)) (fun hp ↦ Or.inr (hFG.trans hp)),
    fun _ ↦ Or.inr (Set.mem_ofPred_eq.mpr le_rfl)⟩⟩
  isLUB_sSup _ := ⟨fun ξ hξ _ _ hx ↦ Or.inl (Set.mem_iUnion₂.mpr ⟨ξ, hξ, hx⟩), fun σ hσ _ _ hx ↦
    hx.elim (fun hu ↦ by rcases Set.mem_iUnion₂.mp hu with ⟨ξ, hξ, hm⟩; exact hσ hξ _ hm)
      (fun hp ↦ σ.mem_of_le (σ.mem_pure _) hp)⟩

/-- `ξ ≤ τ` in `KentConvergence X` iff `ξ.limit F ⊆ τ.limit F` for every filter `F`. -/
lemma le_iff {ξ τ : KentConvergence X} : ξ ≤ τ ↔ ∀ F : Filter X, ξ.limit F ⊆ τ.limit F := by rfl

/-- Membership in discrete `⊥ : KentConvergence X` characterizes filters finer than `pure x`. -/
@[simp, grind =] lemma mem_bot_limit_iff {F : Filter X} {x : X} :
    x ∈ (⊥ : KentConvergence X).limit F ↔ F ≤ pure x := by rfl

/-- Every filter converges to every point in antidiscrete `⊤ : KentConvergence X`. -/
@[simp, grind .] lemma mem_top_limit (F : Filter X) (x : X) :
    x ∈ (⊤ : KentConvergence X).limit F := by trivial

@[simp, grind =] lemma mem_inf_limit_iff {ξ τ : KentConvergence X} {F : Filter X} {x : X} :
    x ∈ (ξ ⊓ τ).limit F ↔ x ∈ ξ.limit F ∧ x ∈ τ.limit F := by rfl

@[simp, grind =] lemma mem_sup_limit_iff {ξ τ : KentConvergence X} {F : Filter X} {x : X} :
    x ∈ (ξ ⊔ τ).limit F ↔ x ∈ ξ.limit F ∨ x ∈ τ.limit F := by rfl

/-- Membership in `sInf Ξ` of Kent convergences. -/
@[simp, grind =] lemma mem_sInf_limit_iff {Ξ : Set (KentConvergence X)} {F : Filter X} {x : X} :
    x ∈ (sInf Ξ).limit F ↔ ∀ ξ ∈ Ξ, x ∈ ξ.limit F := by exact Set.mem_iInter₂

/-- Membership in `⨅ i, ξ i` of Kent convergences. -/
@[simp, grind =] lemma mem_iInf_limit_iff {ι : Sort*} {ξ : ι → KentConvergence X} {F : Filter X}
    {x : X} : x ∈ (⨅ i, ξ i).limit F ↔ ∀ i, x ∈ (ξ i).limit F := by simp [iInf]

@[simp, grind =] lemma mem_sSup_limit_iff {Ξ : Set (KentConvergence X)} {F : Filter X} {x : X} :
    x ∈ (sSup Ξ).limit F ↔ (∃ ξ ∈ Ξ, x ∈ ξ.limit F) ∨ F ≤ pure x := by
  change x ∈ (⋃ ξ ∈ Ξ, ξ.limit F) ∪ {x : X | F ≤ pure x} ↔ _; simp

/-- On a nonempty family `Ξ`, `sSup Ξ` limits are the union of member limits. -/
lemma mem_sSup_limit_iff_of_nonempty {Ξ : Set (KentConvergence X)} (hΞ : Ξ.Nonempty)
    {F : Filter X} {x : X} : x ∈ (sSup Ξ).limit F ↔ ∃ ξ ∈ Ξ, x ∈ ξ.limit F := by
  rcases hΞ with ⟨ξ₀, hξ₀⟩; rw [mem_sSup_limit_iff]
  exact ⟨fun h ↦ h.elim id fun hp ↦ ⟨ξ₀, hξ₀, ξ₀.mem_of_le (ξ₀.mem_pure x) hp⟩, Or.inl⟩

/-- Membership in `⨆ i, ξ i` of Kent convergences. -/
@[simp, grind =] lemma mem_iSup_limit_iff {ι : Sort*} {ξ : ι → KentConvergence X} {F : Filter X}
    {x : X} : x ∈ (⨆ i, ξ i).limit F ↔ (∃ i, x ∈ (ξ i).limit F) ∨ F ≤ pure x := by simp [iSup]

lemma mem_iSup_limit_iff_of_nonempty {ι : Sort*} [Nonempty ι] {ξ : ι → KentConvergence X}
    {F : Filter X} {x : X} : x ∈ (⨆ i, ξ i).limit F ↔ ∃ i, x ∈ (ξ i).limit F := by
  rw [mem_iSup_limit_iff]; exact ⟨fun h ↦ h.elim id
    fun hp ↦ ⟨Classical.arbitrary ι, (ξ _).mem_of_le ((ξ _).mem_pure x) hp⟩, Or.inl⟩

end KentConvergence
end FilterConvergence
end KentConvergenceLattice

section KentInitialFinalAndPrime
namespace FilterConvergence
open Filter Topology
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Initial (pullback) Kent convergence structure on `X` along `f : X → Y` from `τ`. -/
def initialKent (f : X → Y) (τ : KentConvergence Y) : KentConvergence X where
  limit F := {x : X | f x ∈ τ.limit (Filter.map f F)}
  isKent := ⟨fun _ _ hFG _ hx ↦ τ.mem_of_le hx (Filter.map_mono hFG),
    fun x ↦ Set.mem_ofPred_eq.mpr (by rw [Filter.map_pure]; exact τ.mem_pure (f x))⟩

lemma initialKent_def (f : X → Y) (τ : KentConvergence Y) (F : Filter X) :
    (initialKent f τ).limit F = {x : X | f x ∈ τ.limit (Filter.map f F)} := by rfl

@[simp, grind =] lemma mem_initialKent_limit_iff {f : X → Y} {τ : KentConvergence Y}
    {F : Filter X} {x : X} :
    x ∈ (initialKent f τ).limit F ↔ f x ∈ τ.limit (Filter.map f F) := by rfl

@[simp] lemma initialKent_id (ξ : KentConvergence X) : initialKent id ξ = ξ := by ext F x; simp

lemma initialKent_comp (g : Y → Z) (f : X → Y) (σ : KentConvergence Z) :
    initialKent (g ∘ f) σ = initialKent f (initialKent g σ) := by ext F x; simp [Filter.map_map]

/-- `f : X → Y` is continuous from `ξ` to `τ` iff `ξ ≤ initialKent f τ`. -/
lemma isContinuous_iff_le_initialKent {ξ : KentConvergence X} {τ : KentConvergence Y}
    {f : X → Y} : IsContinuous ξ.limit τ.limit f ↔ ξ ≤ initialKent f τ := by
  rw [KentConvergence.le_iff]; exact ⟨fun h _ _ hx ↦ h hx, fun h _ _ hx ↦ h _ hx⟩

/-- `f : X → Y` is initial from `ξ` to `τ` iff `ξ = initialKent f τ`. -/
lemma isInitial_iff_eq_initialKent {ξ : KentConvergence X} {τ : KentConvergence Y} {f : X → Y} :
    IsInitial ξ.limit τ.limit f ↔ ξ = initialKent f τ :=
  ⟨fun h ↦ KentConvergence.ext_mem h, fun h _ _ ↦ by rw [h, mem_initialKent_limit_iff]⟩

/-- Universal property of an initial family `⨅ i, initialKent (f i) (τ i)`. -/
lemma isContinuous_iInf_rng {ι : Sort*} {Z : Type w} {σ : KentConvergence Z} {Y : ι → Type v}
    {τ : ∀ i, KentConvergence (Y i)} {f : ∀ i, X → Y i} {g : Z → X} :
    IsContinuous σ.limit (⨅ i, initialKent (f i) (τ i)).limit g ↔
      ∀ i, IsContinuous σ.limit (τ i).limit (f i ∘ g) := by
  simp only [isContinuous_iff, KentConvergence.mem_iInf_limit_iff, mem_initialKent_limit_iff,
    Function.comp_apply, ← Filter.map_map]
  exact ⟨fun h i _ _ hz ↦ h hz i, fun h _ _ hz i ↦ h i hz⟩

/-- Final (pushforward) Kent convergence on `Y` along `f : X → Y` from `ξ`: `G` converges to `y`
iff `G ≤ pure y` or `G ≤ Filter.map f F` for some `x ∈ ξ.limit F` with `f x = y`. -/
def finalKent (f : X → Y) (ξ : KentConvergence X) : KentConvergence Y where
  limit G := {y : Y | G ≤ pure y} ∪
    {y : Y | ∃ (F : Filter X) (x : X), x ∈ ξ.limit F ∧ f x = y ∧ G ≤ Filter.map f F}
  isKent := ⟨fun _ _ hG _ hy ↦ hy.elim (fun hp ↦ Or.inl (hG.trans hp))
      fun ⟨F, x, hx, hfx, hle⟩ ↦ Or.inr ⟨F, x, hx, hfx, hG.trans hle⟩,
    fun _ ↦ Or.inl (Set.mem_ofPred_eq.mpr le_rfl)⟩

lemma finalKent_def (f : X → Y) (ξ : KentConvergence X) (G : Filter Y) :
    (finalKent f ξ).limit G = {y : Y | G ≤ pure y} ∪ {y : Y |
      ∃ (F : Filter X) (x : X), x ∈ ξ.limit F ∧ f x = y ∧ G ≤ Filter.map f F} := by rfl

@[simp, grind =] lemma mem_finalKent_limit_iff {f : X → Y} {ξ : KentConvergence X} {G : Filter Y}
    {y : Y} : y ∈ (finalKent f ξ).limit G ↔ G ≤ pure y ∨
      ∃ (F : Filter X) (x : X), x ∈ ξ.limit F ∧ f x = y ∧ G ≤ Filter.map f F := by rfl

@[simp] lemma finalKent_id (ξ : KentConvergence X) : finalKent id ξ = ξ := by
  ext G y; simp only [mem_finalKent_limit_iff, Filter.map_id, id_eq]
  exact ⟨fun h ↦ h.elim (fun hp ↦ ξ.mem_of_le (ξ.mem_pure y) hp)
    fun ⟨_, _, hx, hxy, hle⟩ ↦ ξ.mem_of_le (hxy ▸ hx) hle, fun hy ↦ Or.inr ⟨G, y, hy, rfl, le_rfl⟩⟩

lemma finalKent_comp (g : Y → Z) (f : X → Y) (ξ : KentConvergence X) :
    finalKent (g ∘ f) ξ = finalKent g (finalKent f ξ) := by
  ext G z; simp only [mem_finalKent_limit_iff]; constructor
  · rintro (hp | ⟨F, x, hx, rfl, hle⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨_, f x, Or.inr ⟨F, x, hx, rfl, le_rfl⟩, rfl, by rwa [Filter.map_map]⟩
  · rintro (hp | ⟨H, y, hy, rfl, hle⟩)
    · exact Or.inl hp
    · rcases hy with hp | ⟨F, x, hx, rfl, hHf⟩
      · exact Or.inl (hle.trans ((Filter.map_mono hp).trans (by rw [Filter.map_pure])))
      · exact Or.inr
          ⟨F, x, hx, rfl, hle.trans (by rw [← Filter.map_map]; exact Filter.map_mono hHf)⟩

/-- `finalKent f ξ ≤ τ` iff `f` is continuous from `ξ` to `τ`. -/
lemma finalKent_le_iff_isContinuous {f : X → Y} {ξ : KentConvergence X} {τ : KentConvergence Y} :
    finalKent f ξ ≤ τ ↔ IsContinuous ξ.limit τ.limit f := by
  rw [KentConvergence.le_iff]
  refine ⟨fun h F x hx ↦ h _ (mem_finalKent_limit_iff.mpr (Or.inr ⟨F, x, hx, rfl, le_rfl⟩)),
    fun hf G y hy ↦ (mem_finalKent_limit_iff.mp hy).elim (fun hp ↦ τ.mem_of_le (τ.mem_pure y) hp)
      fun ⟨_, _, hx, hfx, hle⟩ ↦ τ.mem_of_le (hfx ▸ hf hx) hle⟩

/-- `finalKent f` is left adjoint to `initialKent f` in the `KentConvergence` lattice. -/
lemma galoisConnection_finalKent_initialKent (f : X → Y) :
    GaloisConnection (finalKent f) (initialKent f) :=
  fun _ _ ↦ finalKent_le_iff_isContinuous.trans isContinuous_iff_le_initialKent

lemma isContinuous_finalKent_iff {ξ : KentConvergence X} {σ : KentConvergence Z}
    {f : X → Y} {g : Y → Z} :
    IsContinuous (finalKent f ξ).limit σ.limit g ↔ IsContinuous ξ.limit σ.limit (g ∘ f) := by
  rw [isContinuous_iff_le_initialKent, galoisConnection_finalKent_initialKent f _ _,
    ← initialKent_comp, ← isContinuous_iff_le_initialKent]

/-- Universal property of a final sink `⨆ i, finalKent (g i) (ξ i)`. -/
lemma isContinuous_iSup_dom {ι : Sort*} {Y : Type v} {Z : Type w} {X : ι → Type u}
    {ξ : ∀ i, KentConvergence (X i)} {g : ∀ i, X i → Y} {τ : KentConvergence Z} {h : Y → Z} :
    IsContinuous (⨆ i, finalKent (g i) (ξ i)).limit τ.limit h ↔
      ∀ i, IsContinuous (ξ i).limit τ.limit (h ∘ g i) := by
  rw [isContinuous_iff_le_initialKent, iSup_le_iff]
  simp only [← isContinuous_iff_le_initialKent, isContinuous_finalKent_iff]

variable (X) in
/-- Kent convergence structure induced by `[TopologicalSpace X]`. -/
@[expose] def topologicalKent [TopologicalSpace X] : KentConvergence X :=
  ⟨topologicalLimit X, isKentSpace_topologicalLimit⟩

lemma topologicalKent_limit (X : Type u) [TopologicalSpace X] :
    (topologicalKent X).limit = topologicalLimit X := rfl

@[simp, grind =] lemma mem_topologicalKent_limit_iff [TopologicalSpace X] {F : Filter X} {x : X} :
    x ∈ (topologicalKent X).limit F ↔ F ≤ 𝓝 x := Iff.rfl

/-- `x` is isolated in `ξ` if only filters finer than `pure x` converge to `x`. -/
def IsIsolatedPoint (ξ : KentConvergence X) (x : X) : Prop :=
  ∀ F : Filter X, x ∈ ξ.limit F → F ≤ pure x

@[grind =] lemma isIsolatedPoint_iff {ξ : KentConvergence X} {x : X} :
    IsIsolatedPoint ξ x ↔ ∀ F : Filter X, x ∈ ξ.limit F → F ≤ pure x := by rfl

/-- `x` is isolated in `ξ` iff every proper filter converging to `x` equals `pure x`. -/
lemma isIsolatedPoint_iff_neBot {ξ : KentConvergence X} {x : X} :
    IsIsolatedPoint ξ x ↔ ∀ F : Filter X, F.NeBot → x ∈ ξ.limit F → F = pure x := by
  refine ⟨fun h F hne hx ↦ le_antisymm (h F hx) fun s hs ↦ by_contra fun hxs ↦ ?_,
    fun h F hx ↦ ?_⟩
  · have hm : s ∩ {x} ∈ F := Filter.inter_mem hs ((h F hx) (Filter.mem_pure.mpr rfl))
    rw [Set.inter_singleton_eq_empty.mpr fun hmem ↦ hxs (Filter.mem_pure.mpr hmem)] at hm
    exact hne.ne (Filter.empty_mem_iff_bot.mp hm)
  · by_cases hb : F = ⊥ <;> [exact hb ▸ bot_le; exact (h F ⟨hb⟩ hx).le]

lemma isIsolatedPoint_bot (x : X) : IsIsolatedPoint (⊥ : KentConvergence X) x :=
  fun _ h ↦ KentConvergence.mem_bot_limit_iff.mp h

/-- In `topologicalKent X`, `x` is isolated iff `{x}` is open. -/
lemma isIsolatedPoint_topologicalKent_iff_isOpen_singleton [TopologicalSpace X] (x : X) :
    IsIsolatedPoint (topologicalKent X) x ↔ IsOpen ({x} : Set X) := by
  rw [isIsolatedPoint_iff, isOpen_singleton_iff_nhds_eq_pure]
  exact ⟨fun h ↦ le_antisymm (h (𝓝 x) (mem_topologicalKent_limit_iff.mpr le_rfl))
    (pure_le_nhds x), fun h _ hF ↦ (mem_topologicalKent_limit_iff.mp hF).trans h.le⟩

/-- A Kent convergence `ξ` is *prime* if it has at most one non-isolated point. -/
def IsPrimeConvergence (ξ : KentConvergence X) : Prop :=
  Set.Subsingleton {x : X | ¬ IsIsolatedPoint ξ x}

@[grind =] lemma isPrimeConvergence_iff {ξ : KentConvergence X} :
    IsPrimeConvergence ξ ↔ Set.Subsingleton {x : X | ¬ IsIsolatedPoint ξ x} := by rfl

lemma isPrimeConvergence_of_forall_ne {ξ : KentConvergence X} {x₀ : X}
    (h : ∀ x : X, x ≠ x₀ → IsIsolatedPoint ξ x) : IsPrimeConvergence ξ := by
  intro x hx y hy; by_contra hxy
  rcases eq_or_ne x x₀ with rfl | hnx <;> [exact hy (h y (Ne.symm hxy)); exact hx (h x hnx)]

/-- On a nonempty type `X`, `ξ` is prime iff all points except at most one `x₀` are isolated. -/
lemma isPrimeConvergence_iff_exists [Nonempty X] {ξ : KentConvergence X} :
    IsPrimeConvergence ξ ↔ ∃ x₀ : X, ∀ x : X, x ≠ x₀ → IsIsolatedPoint ξ x := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hx₀⟩ ↦ isPrimeConvergence_of_forall_ne hx₀⟩
  by_cases hex : ∃ x₀ : X, ¬ IsIsolatedPoint ξ x₀
  · rcases hex with ⟨x₀, hx₀⟩; exact ⟨x₀, fun x hne ↦ by_contra fun hx ↦ hne (h hx hx₀)⟩
  · push Not at hex; exact ⟨Classical.arbitrary X, fun x _ ↦ hex x⟩

/-- Prime Kent convergence on `X` concentrated at `x₀` with downward-closed filter predicate `P`
containing `pure x₀`: `x` is a limit of `F` iff `(x = x₀ ∧ P F) ∨ (x ≠ x₀ ∧ F ≤ pure x)`. -/
def primeConvergence (x₀ : X) (P : Filter X → Prop) (hpure : P (pure x₀))
    (hmono : ∀ ⦃F G : Filter X⦄, F ≤ G → P G → P F) : KentConvergence X where
  limit F := {x : X | (x = x₀ ∧ P F) ∨ (x ≠ x₀ ∧ F ≤ pure x)}
  isKent := ⟨fun _ _ hFG _ hx ↦ hx.elim (fun ⟨h, hP⟩ ↦ Or.inl ⟨h, hmono hFG hP⟩)
      (fun ⟨hne, hp⟩ ↦ Or.inr ⟨hne, hFG.trans hp⟩), fun x ↦ Set.mem_ofPred_eq.mpr
      (by by_cases hx : x = x₀ <;> [exact Or.inl ⟨hx, hx ▸ hpure⟩; exact Or.inr ⟨hx, le_rfl⟩])⟩

@[simp, grind =] lemma mem_primeConvergence_limit_iff {x₀ : X} {P : Filter X → Prop}
    {hpure : P (pure x₀)} {hmono : ∀ ⦃F G : Filter X⦄, F ≤ G → P G → P F} {F : Filter X} {x : X} :
    x ∈ (primeConvergence x₀ P hpure hmono).limit F ↔ (x = x₀ ∧ P F) ∨ (x ≠ x₀ ∧ F ≤ pure x) :=
  by rfl

lemma mem_primeConvergence_limit_self {x₀ : X} {P : Filter X → Prop} {hpure : P (pure x₀)}
    {hmono : ∀ ⦃F G : Filter X⦄, F ≤ G → P G → P F} {F : Filter X} :
    x₀ ∈ (primeConvergence x₀ P hpure hmono).limit F ↔ P F :=
  ⟨fun h ↦ h.elim And.right fun ⟨hne, _⟩ ↦ False.elim (hne rfl), fun hP ↦ Or.inl ⟨rfl, hP⟩⟩

lemma mem_primeConvergence_limit_of_ne {x₀ x : X} (hx : x ≠ x₀) {P : Filter X → Prop}
    {hpure : P (pure x₀)} {hmono : ∀ ⦃F G : Filter X⦄, F ≤ G → P G → P F} {F : Filter X} :
    x ∈ (primeConvergence x₀ P hpure hmono).limit F ↔ F ≤ pure x :=
  ⟨fun h ↦ h.elim (fun h' ↦ False.elim (hx h'.1)) And.right, fun hp ↦ Or.inr ⟨hx, hp⟩⟩

/-- Every `primeConvergence` is a prime Kent convergence. -/
lemma isPrimeConvergence_primeConvergence (x₀ : X) (P : Filter X → Prop) (hpure : P (pure x₀))
    (hmono : ∀ ⦃F G : Filter X⦄, F ≤ G → P G → P F) :
    IsPrimeConvergence (primeConvergence x₀ P hpure hmono) :=
  isPrimeConvergence_of_forall_ne fun _ hx _ hF ↦ (mem_primeConvergence_limit_of_ne hx).mp hF

/-- The Sierpiński Kent convergence on `Bool`, induced by `sierpinskiLimit`. -/
def sierpinskiKent : KentConvergence Bool := ⟨sierpinskiLimit, isKentSpace_sierpinskiLimit⟩

@[simp, grind =] lemma mem_sierpinskiKent_limit_iff {F : Filter Bool} {b : Bool} :
    b ∈ sierpinskiKent.limit F ↔ b = false ∨ ({true} : Set Bool) ∈ F := by rfl

/-- `sierpinskiKent` is a prime Kent convergence. -/
lemma isPrimeConvergence_sierpinskiKent : IsPrimeConvergence sierpinskiKent :=
  isPrimeConvergence_of_forall_ne fun b hb _ hF ↦ match b with
    | false => False.elim (hb rfl)
    | true => (mem_sierpinskiKent_limit_iff.mp hF).elim (fun h ↦ Bool.noConfusion h)
        fun h ↦ by simpa [Filter.le_pure_iff] using h

/-- The two-ray Kent convergence on `Fin 3`, induced by `twoRayLimit`. -/
def twoRayKent : KentConvergence (Fin 3) := ⟨twoRayLimit, isKentSpace_twoRayLimit⟩

@[simp, grind =] lemma mem_twoRayKent_limit_iff {F : Filter (Fin 3)} {x : Fin 3} :
    x ∈ twoRayKent.limit F ↔ F ≤ pure x ∨ (x = 0 ∧ (F ≤ pure 1 ∨ F ≤ pure 2)) := by rfl

/-- `twoRayKent` is a prime Kent convergence. -/
lemma isPrimeConvergence_twoRayKent : IsPrimeConvergence twoRayKent :=
  isPrimeConvergence_of_forall_ne fun _ hx _ hF ↦
    (mem_twoRayKent_limit_iff.mp hF).elim id fun ⟨hx0, _⟩ ↦ False.elim (hx hx0)

end FilterConvergence
end KentInitialFinalAndPrime

section KentCatCategory
namespace CategoryTheory
open Limits FilterConvergence PaperLib.CategoryTheory
universe w w' u

/-- Bundled category `CategoryTheory.KentCat` of Kent convergence spaces and continuous maps. -/
structure KentCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The Kent convergence structure on the carrier. -/
  str : FilterConvergence.KentConvergence carrier

namespace KentCat

/-- Coercion from an object of `CategoryTheory.KentCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort KentCat.{u} (Type u) := ⟨KentCat.carrier⟩

/-- Bundle a type `X : Type u` and a `KentConvergence X` into an object of `KentCat.{u}`. -/
abbrev of (X : Type u) (str : FilterConvergence.KentConvergence X) : KentCat.{u} := ⟨X, str⟩

/-- Bundled continuous map between objects of `CategoryTheory.KentCat`. -/
@[ext] structure Hom (X Y : KentCat.{u}) : Type u where
  /-- The underlying function between carrier types. -/
  toFun : X → Y
  /-- Continuity of `toFun` with respect to the Kent convergence structures. -/
  isContinuous_toFun : FilterConvergence.IsContinuous X.str.limit Y.str.limit toFun

/-- Category structure on `CategoryTheory.KentCat` with continuous maps as morphisms. -/
instance category : Category.{u} KentCat.{u} where
  Hom X Y := Hom X Y; id X := ⟨id, FilterConvergence.isContinuous_id X.str.limit⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isContinuous_toFun.comp f.isContinuous_toFun⟩

/-- Coercion of `KentCat.Hom X Y` to functions `X → Y`. -/
instance instFunLikeHom (X Y : KentCat.{u}) : FunLike (Hom X Y) X Y where
  coe := Hom.toFun; coe_injective f g h := by cases f; cases g; congr

/-- Coercion of morphisms `X ⟶ Y` in `CategoryTheory.KentCat` to functions `X → Y`. -/
instance instFunLike (X Y : KentCat.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (Hom X Y) X Y)

@[simp, defeq, grind =] lemma coe_id (X : KentCat.{u}) : ⇑(𝟙 X : X ⟶ X) = id := rfl

@[simp, defeq, grind =] lemma coe_comp {X Y Z : KentCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ⇑(f ≫ g) = ⇑g ∘ ⇑f := rfl

@[ext] lemma hom_ext {X Y : KentCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f.toFun x = g.toFun x) :
    f = g := Hom.ext (funext h)

@[simp, grind =] lemma toFun_eq_coe {X Y : KentCat.{u}} (f : X ⟶ Y) : f.toFun = ⇑f := rfl

@[simp, grind =] lemma coe_mk {X Y : KentCat.{u}} (f : X → Y)
    (hf : FilterConvergence.IsContinuous X.str.limit Y.str.limit f) : ⇑(⟨f, hf⟩ : X ⟶ Y) = f := rfl

/-- Forgetful functor from `CategoryTheory.KentCat` to `Type u`. -/
@[expose, simps] def forgetFunctor : KentCat.{u} ⥤ Type u where
  obj X := X; map f := ↾f.toFun

lemma forgetFunctor_def : forgetFunctor.{u} = { obj := fun X ↦ X, map := fun f ↦ ↾f.toFun } := rfl

/-- `CategoryTheory.KentCat.forgetFunctor` is faithful. -/
instance instFaithfulForgetFunctor : forgetFunctor.{u}.Faithful where
  map_injective {X Y} _ _ h := by ext x; exact ConcreteCategory.congr_hom h x

/-- Initial lift of any structured source `f : ∀ i : ι, X → Y i` into `KentCat.{u}` via
`⨅ i, initialKent (f i) (Y i).str`. -/
lemma isInitialLift_initialKent {ι : Type w} {X : Type u} {Y : ι → KentCat.{u}}
    (f : ∀ i : ι, X → Y i) : IsInitialLift forgetFunctor.{u} f
      (KentCat.of X (⨅ i : ι, initialKent (f i) (Y i).str)) rfl
      (fun i : ι ↦ ⟨f i, isContinuous_iff_le_initialKent.mpr (iInf_le _ i)⟩) := by
  refine (isInitialLift_iff forgetFunctor.{u} f _ _ _).mpr ⟨fun _ _ ↦ rfl, fun Z g ↦
    ⟨fun ⟨g₀, hg₀⟩ i ↦ ⟨g₀ ≫ ⟨f i, isContinuous_iff_le_initialKent.mpr (iInf_le _ i)⟩,
      fun z ↦ by rw [Functor.map_comp, types_comp_apply, hg₀ z]⟩, fun hh ↦ ⟨⟨g,
        isContinuous_iInf_rng.mpr fun i ↦ let ⟨h, hhz⟩ := hh i; (funext fun z ↦
          (hhz z).symm : f i ∘ g = h.toFun).symm ▸ h.isContinuous_toFun⟩, fun _ ↦ rfl⟩⟩⟩

/-- Map sending an object in the `forgetFunctor` fiber over `X` to its limit pairs. -/
def fiberToSet (X : Type u) (a : { A : KentCat.{u} // forgetFunctor.{u}.obj A = X }) :
    Set (Filter X × X) :=
  { p : Filter X × X | p.2 ∈ (a.2 ▸ a.1.str : KentConvergence X).limit p.1 }

lemma fiberToSet_def (X : Type u) (a : { A : KentCat.{u} // forgetFunctor.{u}.obj A = X }) :
    fiberToSet X a = { p : Filter X × X | p.2 ∈ (a.2 ▸ a.1.str : KentConvergence X).limit p.1 } :=
  by rfl

@[simp, grind =] lemma mem_fiberToSet (X : Type u)
    (a : { A : KentCat.{u} // forgetFunctor.{u}.obj A = X }) (p : Filter X × X) :
    p ∈ fiberToSet X a ↔ p.2 ∈ (a.2 ▸ a.1.str : KentConvergence X).limit p.1 := by rfl

/-- `CategoryTheory.KentCat.fiberToSet X` is injective, proving fiber smallness. -/
lemma fiberToSet_injective (X : Type u) : Function.Injective (fiberToSet X) := by
  rintro ⟨⟨C₁, str₁⟩, h₁⟩ ⟨⟨C₂, str₂⟩, h₂⟩ heq
  have hC₁ : C₁ = X := h₁; have hC₂ : C₂ = X := h₂; subst hC₁ hC₂
  exact Subtype.ext (congrArg (KentCat.of C₂)
    (KentConvergence.ext_mem fun F x ↦ by simpa using Set.ext_iff.mp heq (F, x)))

/-- For every `X : Type u`, the `forgetFunctor` fiber over `X` is `u`-small. -/
instance instSmallFiberForgetFunctor (X : Type u) :
    Small.{u} { A : KentCat.{u} // forgetFunctor.{u}.obj A = X } :=
  small_of_injective (fiberToSet_injective X)

/-- `CategoryTheory.KentCat` is topological over `Type u` via `forgetFunctor`. -/
instance instTopologicalOverForgetFunctor : TopologicalOver forgetFunctor.{u} where
  toFaithful := inferInstance; small_fiber := instSmallFiberForgetFunctor
  exists_initialLift _ _ _ f := ⟨_, rfl, _, isInitialLift_initialKent f⟩

/-- A morphism `m : A ⟶ B₀` in `KentCat` is `forgetFunctor`-initial iff `m.toFun` satisfies
`FilterConvergence.IsInitial`. -/
lemma isInitialMorphism_forgetFunctor_iff_isInitial {A B₀ : KentCat.{u}} (m : A ⟶ B₀) :
    IsInitialMorphism forgetFunctor.{u} m ↔ IsInitial A.str.limit B₀.str.limit m.toFun := by
  refine ⟨fun hm F a ↦ ⟨fun hl ↦ m.isContinuous_toFun hl, fun hl ↦ ?_⟩, fun hm ↦ ?_⟩
  · obtain ⟨g₀, hg₀⟩ := hm.exists_lift (Z := (⟨A, initialKent m.toFun B₀.str⟩ : KentCat.{u}))
      id ⟨m.toFun, isContinuous_iff_le_initialKent.mpr le_rfl⟩ (fun _ ↦ rfl)
    have ha := g₀.isContinuous_toFun (F := F) (x := a) (mem_initialKent_limit_iff.mpr hl)
    rwa [(funext fun z ↦ hg₀ z : (g₀.toFun : A → A) = id), Filter.map_id, id_eq] at ha
  · rw [isInitialMorphism_iff]; intro Z g
    refine ⟨fun ⟨g₀, hg₀⟩ ↦ ⟨g₀ ≫ m, fun z ↦ by rw [Functor.map_comp, types_comp_apply, hg₀ z]⟩,
      fun ⟨h, hh⟩ ↦ ?_⟩
    let g' : Z → A := g
    refine ⟨⟨g', fun F z hz ↦ (hm (F := Filter.map g' F) (x := g' z)).mpr ?_⟩, fun _ ↦ rfl⟩
    rw [Filter.map_map, ← Function.comp_apply (f := m.toFun),
      (funext fun z ↦ (hh z).symm : m.toFun ∘ g' = h.toFun)]
    exact h.isContinuous_toFun hz

lemma isInitialInjection_iff_isInitial_and_injective {A B₀ : KentCat.{u}} (m : A ⟶ B₀) :
    IsInitialInjection forgetFunctor.{u} m ↔
      IsInitial A.str.limit B₀.str.limit m.toFun ∧ Function.Injective m.toFun := by
  rw [isInitialInjection_iff, isInitialMorphism_forgetFunctor_iff_isInitial]; rfl

/-- Monomorphisms in `CategoryTheory.KentCat` are morphisms with injective underlying maps. -/
lemma mono_iff_injective {A B₀ : KentCat.{u}} (m : A ⟶ B₀) :
    Mono m ↔ Function.Injective m.toFun :=
  TopologicalOver.mono_iff_injective_map forgetFunctor.{u} m

/-- Epimorphisms in `CategoryTheory.KentCat` are morphisms with surjective underlying maps. -/
lemma epi_iff_surjective {X Y : KentCat.{u}} (e : X ⟶ Y) :
    Epi e ↔ Function.Surjective e.toFun :=
  TopologicalOver.epi_iff_surjective_map forgetFunctor.{u} e

theorem strongMono_iff_isInitialInjection {A B₀ : KentCat.{u}} (m : A ⟶ B₀) :
    StrongMono m ↔ IsInitialInjection forgetFunctor.{u} m :=
  TopologicalOver.strongMono_iff_isInitialInjection forgetFunctor.{u} m

/-- Strong monomorphisms in `CategoryTheory.KentCat` are initial injective maps. -/
theorem strongMono_iff_isInitial_and_injective {A B₀ : KentCat.{u}} (m : A ⟶ B₀) :
    StrongMono m ↔ IsInitial A.str.limit B₀.str.limit m.toFun ∧ Function.Injective m.toFun := by
  rw [strongMono_iff_isInitialInjection, isInitialInjection_iff_isInitial_and_injective]

/-- Order isomorphism between `StrongSubobject X` in `KentCat` and `Set X`. -/
noncomputable def strongSubobjectOrderIso (X : KentCat.{u}) : StrongSubobject X ≃o Set X :=
  TopologicalOver.strongSubobjectOrderIso forgetFunctor.{u} X

lemma strongSubobjectOrderIso_def (X : KentCat.{u}) : strongSubobjectOrderIso X =
    TopologicalOver.strongSubobjectOrderIso forgetFunctor.{u} X := by rfl

@[simp, grind =] lemma strongSubobjectOrderIso_apply (X : KentCat.{u}) (S : StrongSubobject X) :
    strongSubobjectOrderIso X S = Set.range ⇑S.1.arrow :=
  (TopologicalOver.strongSubobjectOrderIso_apply forgetFunctor.{u} X S).trans
    (TopologicalOver.strongSubobjectToSet_apply forgetFunctor.{u} X S)

@[simp, grind =] lemma range_strongSubobjectOrderIso_symm_apply (X : KentCat.{u}) (s : Set X) :
    Set.range ⇑((strongSubobjectOrderIso X).symm s).1.arrow = s :=
  TopologicalOver.range_map_strongSubobjectOrderIso_symm_apply forgetFunctor.{u} X s

@[simp, grind =] lemma strongSubobjectOrderIso_symm_range_arrow (X : KentCat.{u})
    (S : StrongSubobject X) : (strongSubobjectOrderIso X).symm (Set.range ⇑S.1.arrow) = S :=
  TopologicalOver.strongSubobjectOrderIso_symm_range_map_arrow forgetFunctor.{u} X S

/-- Strong subobjects of any `X : KentCat.{u}` form a `u`-small type. -/
instance instSmallStrongSubobject (X : KentCat.{u}) : Small.{u} (StrongSubobject X) :=
  TopologicalOver.small_strongSubobject forgetFunctor.{u} X

/-- `CategoryTheory.KentCat` is small-complete. -/
instance instHasLimitsOfSizeUniv : HasLimits KentCat.{u} :=
  TopologicalOver.hasLimits forgetFunctor.{u}

/-- `CategoryTheory.KentCat.forgetFunctor` preserves all small limits. -/
instance instPreservesLimitsForgetFunctor : PreservesLimits forgetFunctor.{u} :=
  TopologicalOver.preservesLimits forgetFunctor.{u}

/-- `CategoryTheory.KentCat` has all finite limits. -/
instance instHasFiniteLimits : HasFiniteLimits KentCat.{u} :=
  TopologicalOver.hasFiniteLimits forgetFunctor.{u}

/-- `CategoryTheory.KentCat.forgetFunctor` preserves all finite limits. -/
instance instPreservesFiniteLimitsForgetFunctor : PreservesFiniteLimits forgetFunctor.{u} :=
  TopologicalOver.preservesFiniteLimits forgetFunctor.{u}

/-- `CategoryTheory.KentCat` is small-cocomplete. -/
instance instHasColimits : HasColimits KentCat.{u} :=
  TopologicalOver.hasColimits forgetFunctor.{u}

/-- `CategoryTheory.KentCat.forgetFunctor` preserves all small colimits. -/
instance instPreservesColimitsForgetFunctor : PreservesColimits forgetFunctor.{u} :=
  TopologicalOver.preservesColimits forgetFunctor.{u}

/-- `CategoryTheory.KentCat` has all finite colimits. -/
instance instHasFiniteColimits : HasFiniteColimits KentCat.{u} :=
  TopologicalOver.hasFiniteColimits forgetFunctor.{u}

/-- `CategoryTheory.KentCat.forgetFunctor` preserves all finite colimits. -/
instance instPreservesFiniteColimitsForgetFunctor : PreservesFiniteColimits forgetFunctor.{u} :=
  TopologicalOver.preservesFiniteColimits forgetFunctor.{u}

/-- `CategoryTheory.KentCat` has wide pullbacks of arbitrary families of strong monomorphisms. -/
lemma hasWidePullbacksOfStrongMono : HasWidePullbacksOfStrongMono KentCat.{u} :=
  TopologicalOver.hasWidePullbacksOfStrongMono forgetFunctor.{u}

/-- `CategoryTheory.KentCat` is finitely well-complete. -/
instance instFinitelyWellComplete : FinitelyWellComplete KentCat.{u} :=
  TopologicalOver.finitelyWellComplete forgetFunctor.{u}

end KentCat
end CategoryTheory
end KentCatCategory

section KentCatEmbeddingsAndDensity
namespace CategoryTheory.KentCat
open FilterConvergence PaperLib.CategoryTheory
universe u

/-- Canonical embedding `TopCat.{u} ⥤ KentCat.{u}` via `FilterConvergence.topologicalKent`. -/
@[expose, simps] def fromTopCat : TopCat.{u} ⥤ KentCat.{u} where
  obj T := KentCat.of T (topologicalKent T); map {T₁ T₂} f :=
    ⟨f, (isContinuous_topologicalLimit_iff_continuous (X := T₁) (Y := T₂)).mpr f.hom.continuous⟩

lemma fromTopCat_def : fromTopCat.{u} =
    { obj := fun T ↦ KentCat.of T (topologicalKent T)
      map := fun {T₁ T₂} f ↦ ⟨f, (isContinuous_topologicalLimit_iff_continuous
        (X := T₁) (Y := T₂)).mpr f.hom.continuous⟩ } := rfl

@[simp, defeq, grind =] lemma fromTopCat_comp_forgetFunctor :
    fromTopCat.{u} ⋙ forgetFunctor.{u} = forget TopCat.{u} := rfl

/-- Witness that `CategoryTheory.KentCat.fromTopCat` is fully faithful. -/
def fromTopCatFullyFaithful : fromTopCat.{u}.FullyFaithful where
  preimage {T₁ T₂} f := TopCat.ofHom ⟨f.toFun, (isContinuous_topologicalLimit_iff_continuous
    (X := T₁) (Y := T₂)).mp f.isContinuous_toFun⟩

@[simp, grind =] lemma fromTopCatFullyFaithful_preimage_hom_apply {T₁ T₂ : TopCat.{u}}
    (f : fromTopCat.{u}.obj T₁ ⟶ fromTopCat.{u}.obj T₂) (x : T₁) :
    (fromTopCatFullyFaithful.{u}.preimage f).hom x = f x := by rfl

/-- `CategoryTheory.KentCat.fromTopCat` is full. -/
instance instFullFromTopCat : fromTopCat.{u}.Full := fromTopCatFullyFaithful.full

/-- `CategoryTheory.KentCat.fromTopCat` is faithful. -/
instance instFaithfulFromTopCat : fromTopCat.{u}.Faithful := fromTopCatFullyFaithful.faithful

/-- `CategoryTheory.KentCat.fromTopCat` preserves and reflects strong monomorphisms. -/
theorem strongMono_fromTopCat_map_iff {A B₀ : TopCat.{u}} (m : A ⟶ B₀) :
    StrongMono (fromTopCat.{u}.map m) ↔ StrongMono m := by
  rw [strongMono_iff_isInitial_and_injective, PaperLib.TopCat.strongMono_iff_isEmbedding,
    Topology.isEmbedding_iff]
  exact and_congr_left' (isInitial_topologicalLimit_iff_isInducing (X := A) (Y := B₀))

/-- Canonical embedding `PaperLib.CategoryTheory.ConvCat.{u} ⥤ KentCat.{u}` via
`ConvergenceSpace.limitOp`. -/
@[expose, simps] def fromConvCat : PaperLib.CategoryTheory.ConvCat.{u} ⥤ KentCat.{u} where
  obj X := KentCat.of X ⟨_root_.ConvergenceSpace.limitOp X, (isLimitSpace_limitOp X).isKentSpace⟩
  map {X Y} f := ⟨f.toFun,
    (@isContinuous_limitOp_iff X.carrier Y.carrier _ _ f.toFun).mpr f.isContinuous_toFun⟩

lemma fromConvCat_def : fromConvCat.{u} =
    { obj := fun X ↦ KentCat.of X
        ⟨_root_.ConvergenceSpace.limitOp X, (isLimitSpace_limitOp X).isKentSpace⟩
      map := fun {X Y} f ↦ ⟨f.toFun, (@isContinuous_limitOp_iff
        X.carrier Y.carrier _ _ f.toFun).mpr f.isContinuous_toFun⟩ } := rfl

@[simp, defeq, grind =] lemma fromConvCat_comp_forgetFunctor :
    fromConvCat.{u} ⋙ forgetFunctor.{u} = PaperLib.CategoryTheory.ConvCat.forgetFunctor.{u} := rfl

/-- Witness that `CategoryTheory.KentCat.fromConvCat` is fully faithful. -/
def fromConvCatFullyFaithful : fromConvCat.{u}.FullyFaithful where
  preimage {X Y} f :=
    ⟨f.toFun, (@isContinuous_limitOp_iff X.carrier Y.carrier _ _ f.toFun).mp f.isContinuous_toFun⟩

@[simp, grind =] lemma fromConvCatFullyFaithful_preimage_apply
    {X Y : PaperLib.CategoryTheory.ConvCat.{u}}
    (f : fromConvCat.{u}.obj X ⟶ fromConvCat.{u}.obj Y) (x : X) :
    (fromConvCatFullyFaithful.{u}.preimage f) x = f x := by rfl

/-- `CategoryTheory.KentCat.fromConvCat` is full. -/
instance instFullFromConvCat : fromConvCat.{u}.Full := fromConvCatFullyFaithful.full

/-- `CategoryTheory.KentCat.fromConvCat` is faithful. -/
instance instFaithfulFromConvCat : fromConvCat.{u}.Faithful := fromConvCatFullyFaithful.faithful

/-- `η : KentCat.{u}` is *initially dense* for `Φ : ObjectProperty KentCat.{u}` if every `ξ` in
`Φ` carries the initial Kent structure induced by some `Type u`-indexed family `ξ ⟶ η`. -/
def isInitiallyDense (η : KentCat.{u}) (Φ : ObjectProperty KentCat.{u}) : Prop :=
  ∀ ξ : KentCat.{u}, Φ ξ →
    ∃ (ι : Type u) (f : ι → (ξ ⟶ η)), ξ.str = ⨅ i : ι, initialKent (f i).toFun η.str

@[grind =] lemma isInitiallyDense_iff (η : KentCat.{u}) (Φ : ObjectProperty KentCat.{u}) :
    isInitiallyDense η Φ ↔ ∀ ξ : KentCat.{u}, Φ ξ →
      ∃ (ι : Type u) (f : ι → (ξ ⟶ η)), ξ.str = ⨅ i : ι, initialKent (f i).toFun η.str := by rfl

/-- Initial density of `η` for `Φ` holds iff every `ξ` in `Φ` carries the initial Kent structure
induced by all morphisms `ξ ⟶ η`. -/
theorem isInitiallyDense_iff_eq_iInf_hom (η : KentCat.{u}) (Φ : ObjectProperty KentCat.{u}) :
    isInitiallyDense η Φ ↔
      ∀ ξ : KentCat.{u}, Φ ξ → ξ.str = ⨅ f : (ξ ⟶ η), initialKent f.toFun η.str := by
  refine ⟨fun h ξ hξ ↦ ?_, fun h ξ hξ ↦ ⟨ξ ⟶ η, id, h ξ hξ⟩⟩
  rcases h ξ hξ with ⟨ι, f, hf⟩; exact le_antisymm
    (le_iInf fun g ↦ isContinuous_iff_le_initialKent.mp g.isContinuous_toFun)
    (hf ▸ le_iInf fun i ↦ iInf_le _ (f i))

/-- Initial density of `η` for `Φ` holds iff `(f.toFun)_{f : ξ ⟶ η}` is a `forgetFunctor`-initial
lift for every `ξ` in `Φ`. -/
theorem isInitiallyDense_iff_isInitialLift (η : KentCat.{u}) (Φ : ObjectProperty KentCat.{u}) :
    isInitiallyDense η Φ ↔ ∀ ξ : KentCat.{u}, Φ ξ →
      IsInitialLift forgetFunctor.{u} (fun f : (ξ ⟶ η) ↦ f.toFun) ξ rfl (fun f ↦ f) := by
  rw [isInitiallyDense_iff_eq_iInf_hom]; refine ⟨fun h ξ hξ ↦ ?_, fun h ξ hξ ↦ ?_⟩
  · refine (isInitialLift_iff forgetFunctor.{u} (fun f : (ξ ⟶ η) ↦ f.toFun) ξ rfl
      (fun f ↦ f)).mpr ⟨fun _ _ ↦ rfl, fun Z g ↦ ⟨fun ⟨g₀, hg₀⟩ f ↦ ⟨g₀ ≫ f,
      fun z ↦ by rw [Functor.map_comp, types_comp_apply, hg₀ z]⟩, fun hh ↦ ⟨⟨g, ?_⟩, fun _ ↦ rfl⟩⟩⟩
    rw [h ξ hξ]; refine isContinuous_iInf_rng.mpr fun f ↦ ?_; obtain ⟨k, hkz⟩ := hh f
    exact (funext fun z ↦ (hkz z).symm : f.toFun ∘ g = k.toFun).symm ▸ k.isContinuous_toFun
  · refine le_antisymm (le_iInf fun g ↦ isContinuous_iff_le_initialKent.mp g.isContinuous_toFun) ?_
    obtain ⟨g₀, hg₀⟩ := ((isInitialLift_iff _ _ _ _ _).mp (h ξ hξ)).2
      (Z := (⟨ξ, ⨅ f : (ξ ⟶ η), initialKent f.toFun η.str⟩ : KentCat.{u})) id |>.mpr
      fun f ↦ ⟨⟨f.toFun, isContinuous_iff_le_initialKent.mpr (iInf_le _ f)⟩, fun _ ↦ rfl⟩
    refine isContinuous_iff_le_initialKent.mp fun F x hx ↦ ?_
    have hres := g₀.isContinuous_toFun hx
    rwa [(funext fun z ↦ hg₀ z : (g₀.toFun : ξ → ξ) = id), Filter.map_id, id_eq] at hres

/-- The Sierpiński Kent space on `Bool` as an object of `KentCat.{0}`. -/
@[expose] def sierpinskiObj : KentCat.{0} := KentCat.of Bool sierpinskiKent

@[simp, grind =] lemma sierpinskiObj_str : sierpinskiObj.str = sierpinskiKent := rfl

/-- The two-ray Kent space on `Fin 3` as an object of `KentCat.{0}`. -/
@[expose] def twoRayObj : KentCat.{0} := KentCat.of (Fin 3) twoRayKent

@[simp, grind =] lemma twoRayObj_str : twoRayObj.str = twoRayKent := rfl

/-- Positive witness: `sierpinskiObj` is initially dense in topological spaces inside
`KentCat.{0}`. -/
theorem isInitiallyDense_sierpinskiObj_topological :
    isInitiallyDense sierpinskiObj
      (fun ξ : KentCat.{0} ↦ ∃ T : TopCat.{0}, ξ = fromTopCat.obj T) := by
  rw [isInitiallyDense_iff_eq_iInf_hom]; rintro _ ⟨T, rfl⟩
  refine le_antisymm
    (le_iInf fun g ↦ isContinuous_iff_le_initialKent.mp g.isContinuous_toFun) fun F x hx ↦ ?_
  rw [KentConvergence.mem_iInf_limit_iff] at hx
  let xT : T := x; let FT : Filter T := F
  change xT ∈ (topologicalKent T).limit FT
  rw [mem_topologicalKent_limit_iff, ← mem_topologicalLimit_iff, mem_topologicalLimit_iff_opens]
  intro U hU hxU; classical
  have hpre : (fun y : T ↦ decide (y ∈ U)) ⁻¹' ({true} : Set Bool) = U := by ext y; simp
  have hχ : IsContinuous (topologicalKent T).limit sierpinskiKent.limit
      (fun y : T ↦ decide (y ∈ U)) := fun G z hz ↦ by
    rw [mem_topologicalKent_limit_iff, ← mem_topologicalLimit_iff,
      mem_topologicalLimit_iff_opens] at hz
    by_cases hzU : z ∈ U
    · exact Or.inr (by rw [Filter.mem_map, hpre]; exact hz U hU hzU)
    · exact Or.inl (by simp [hzU])
  have hχx := mem_sierpinskiKent_limit_iff.mp
    (mem_initialKent_limit_iff.mp (hx ⟨fun y : T ↦ decide (y ∈ U), hχ⟩))
  change decide (xT ∈ U) = false ∨
    ({true} : Set Bool) ∈ Filter.map (fun y : T ↦ decide (y ∈ U)) FT at hχx
  rcases hχx with hf | ht
  · rw [decide_eq_true hxU] at hf; exact Bool.noConfusion hf
  · rwa [Filter.mem_map, hpre] at ht

private lemma isLimitSpace_sierpinskiLimit : IsLimitSpace sierpinskiLimit :=
  ⟨isKentSpace_sierpinskiLimit, fun _ _ b ⟨h₁, h₂⟩ ↦ match b with
    | false => Or.inl rfl | true => Or.inr (Filter.mem_sup.mpr
      ⟨h₁.elim (fun h ↦ Bool.noConfusion h) id, h₂.elim (fun h ↦ Bool.noConfusion h) id⟩)⟩

private lemma isLimitSpace_iInf_initialKent {ι : Type*} {X : Type u} {Y : ι → Type*}
    {f : ∀ i, X → Y i} {τ : ∀ i, KentConvergence (Y i)} (hτ : ∀ i, IsLimitSpace (τ i).limit) :
    IsLimitSpace (⨅ i, initialKent (f i) (τ i)).limit :=
  ⟨(⨅ i, initialKent (f i) (τ i)).isKent, fun _ _ _ ⟨hF, hG⟩ ↦
    KentConvergence.mem_iInf_limit_iff.mpr fun i ↦ by
      rw [mem_initialKent_limit_iff, Filter.map_sup]
      exact (hτ i).2 _ _ ⟨KentConvergence.mem_iInf_limit_iff.mp hF i,
        KentConvergence.mem_iInf_limit_iff.mp hG i⟩⟩

private lemma isLimitSpace_of_iso {A B : KentCat.{u}} (e : A ≅ B)
    (hA : IsLimitSpace A.str.limit) : IsLimitSpace B.str.limit := by
  refine ⟨B.str.isKent, fun F G y ⟨hF, hG⟩ ↦ ?_⟩
  have he : ∀ z : B, e.hom.toFun (e.inv.toFun z) = z := fun z ↦ by
    have hinv := congrArg (fun k : B ⟶ B ↦ k z) e.inv_hom_id
    rw [coe_comp, coe_id, Function.comp_apply, id_eq] at hinv; exact hinv
  have hmap : Filter.map e.hom.toFun (Filter.map e.inv.toFun (F ⊔ G)) = F ⊔ G := by
    rw [Filter.map_map]
    exact (Filter.map_congr (Filter.Eventually.of_forall he)).trans Filter.map_id
  have hlim := hA.2 _ _ ⟨e.inv.isContinuous_toFun hF, e.inv.isContinuous_toFun hG⟩
  rw [← Filter.map_sup] at hlim
  have hres := e.hom.isContinuous_toFun hlim; rwa [hmap, he y] at hres

/-- Negative witness: `sierpinskiObj` is not initially dense in all of `KentCat.{0}`, because
`twoRayObj` is not a limit space. -/
theorem not_isInitiallyDense_sierpinskiObj_top : ¬ isInitiallyDense sierpinskiObj ⊤ := fun h ↦
  not_isLimitSpace_twoRayLimit (by
    have htwo := (isInitiallyDense_iff_eq_iInf_hom sierpinskiObj ⊤).mp h twoRayObj trivial
    change IsLimitSpace twoRayObj.str.limit
    rw [htwo]; exact isLimitSpace_iInf_initialKent fun _ ↦ isLimitSpace_sierpinskiLimit)

/-- Strict extension witness: `twoRayObj` is not isomorphic to any convergence space in the image
of `CategoryTheory.KentCat.fromConvCat`. -/
theorem isEmpty_fromConvCat_iso_twoRayObj (X : PaperLib.CategoryTheory.ConvCat.{0}) :
    IsEmpty (fromConvCat.obj X ≅ twoRayObj) :=
  ⟨fun e ↦ not_isLimitSpace_twoRayLimit (isLimitSpace_of_iso e (isLimitSpace_limitOp X))⟩

/-- Negative prime-convergence witness: the antidiscrete Kent convergence `⊤` on `Bool` is not
prime. -/
theorem not_isPrimeConvergence_top_bool : ¬ IsPrimeConvergence (⊤ : KentConvergence Bool) := by
  intro h
  have hni : ∀ b : Bool, ¬ IsIsolatedPoint (⊤ : KentConvergence Bool) b := fun b hb ↦ by
    have hmem := hb (pure (!b)) (KentConvergence.mem_top_limit _ _)
      (Filter.mem_pure.mpr (Set.mem_singleton b))
    cases b <;> exact Bool.noConfusion (Set.mem_singleton_iff.mp hmem)
  exact Bool.noConfusion (h (hni false) (hni true) : (false : Bool) = true)

/-- Identity morphism on `ℝ` from discrete `⊥` to `fromTopCat.obj (TopCat.of ℝ)`. -/
def discreteToEuclideanRealHom :
    KentCat.of ℝ (⊥ : KentConvergence ℝ) ⟶ fromTopCat.obj (TopCat.of ℝ) :=
  ⟨id, isContinuous_iff_le_initialKent.mpr bot_le⟩

lemma discreteToEuclideanRealHom_def :
    discreteToEuclideanRealHom = ⟨id, isContinuous_iff_le_initialKent.mpr bot_le⟩ := by rfl

@[simp, grind =] lemma discreteToEuclideanRealHom_apply (x : ℝ) :
    discreteToEuclideanRealHom x = x := by rfl

/-- `discreteToEuclideanRealHom` is a monomorphism in `CategoryTheory.KentCat`. -/
theorem mono_discreteToEuclideanRealHom : Mono discreteToEuclideanRealHom := by
  rw [mono_iff_injective, discreteToEuclideanRealHom_def]; exact Function.injective_id

/-- `discreteToEuclideanRealHom` is an epimorphism in `CategoryTheory.KentCat`. -/
theorem epi_discreteToEuclideanRealHom : Epi discreteToEuclideanRealHom := by
  rw [epi_iff_surjective, discreteToEuclideanRealHom_def]; exact Function.surjective_id

/-- `discreteToEuclideanRealHom` is not a strong monomorphism in `CategoryTheory.KentCat`. -/
theorem not_strongMono_discreteToEuclideanRealHom : ¬ StrongMono discreteToEuclideanRealHom := by
  intro hs
  have hinit := ((strongMono_iff_isInitial_and_injective discreteToEuclideanRealHom).mp hs).1
  rw [discreteToEuclideanRealHom_def] at hinit
  change IsInitial (⊥ : KentConvergence ℝ).limit (topologicalKent ℝ).limit id at hinit
  rw [isInitial_iff_eq_initialKent, initialKent_id] at hinit
  exact not_isOpen_singleton (0 : ℝ) ((isIsolatedPoint_topologicalKent_iff_isOpen_singleton 0).mp
    (hinit ▸ isIsolatedPoint_bot (0 : ℝ)))

/-- `discreteToEuclideanRealHom` is not an isomorphism in `CategoryTheory.KentCat`. -/
theorem not_isIso_discreteToEuclideanRealHom : ¬ IsIso discreteToEuclideanRealHom :=
  fun _ ↦ not_strongMono_discreteToEuclideanRealHom inferInstance

end CategoryTheory.KentCat
end KentCatEmbeddingsAndDensity
