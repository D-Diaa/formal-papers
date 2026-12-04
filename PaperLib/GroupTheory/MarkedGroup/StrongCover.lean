/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.MarkedGroup.GeneralMarking
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import TauCeti.GroupTheory.GTree.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Factorization Property, Shortenable Limit Groups, and Strong Covers

This module develops the marked-group and Bass–Serre covering predicates used in the study of
limit groups over filtrations $\mathcal{F} = (\mathcal{F}_k)_{k \in \mathbb{N}}$ of groups:

1. **Factorization property** (`PaperLib.Group.MarkedBy.HasFactorizationProperty`): a marked group
   $M \in \mathfrak{G}(G)$ has the factorization property over a filtration $\mathcal{F}$ when
   some finite subset $W \subseteq M.\mathrm{ker}$ and threshold $K \in \mathbb{N}$ force every
   $N \in \mathcal{F}_k$ ($k \ge K$) containing $W$ in its kernel to be covered by $M$.
2. **Fully residually $\mathcal{F}$ groups** (`PaperLib.Group.IsFullyResidually`): every finite
   subset $W \subseteq L$ embeds under a homomorphism into a group in $\mathcal{F}_k$ for every
   $k$.
3. **Shortenable sequences and limit groups** (`PaperLib.Group.MarkedBy.IsShortenableSeq`,
   `PaperLib.Group.MarkedBy.IsShortenable`) relative to a subgroup
   $\mathrm{Mod} \le \mathrm{Aut}(G)$ of automorphisms preserving $M.\mathrm{ker}$, and
   **infinite descending sequences** (`PaperLib.Group.MarkedBy.IsInfiniteDescendingSeq`) of proper
   marked quotients.
4. **Strong covers of marked splittings** (`PaperLib.Group.StrongCover`) and **tail convergence of
   sequences of strong covers** (`PaperLib.Group.StrongCoverSeq.ConvergesTo`).

## Main declarations

- `PaperLib.Group.MarkedBy.filtrationOfClass`,
  `PaperLib.Group.MarkedBy.pullbackMarking_mem_filtrationOfClass`: marked-group filtration induced
  by a family of groups and its pullback invariance.
- `PaperLib.Group.MarkedBy.HasFactorizationProperty`,
  `PaperLib.Group.MarkedBy.hasFactorizationProperty_of_finite_normalClosure`: factorization property
  and finite-relation criterion.
- `PaperLib.Group.IsFullyResidually`, `PaperLib.Group.isFullyResidually_of_mem`: fully residually
  $\mathcal{F}$ predicate.
- `PaperLib.Group.MarkedBy.autStabilizer`, `PaperLib.Group.MarkedBy.IsShortenableSeq`,
  `PaperLib.Group.MarkedBy.IsShortenable`,
  `PaperLib.Group.MarkedBy.HasFactorizationProperty.isShortenable`: automorphism stabilizers,
  shortenable sequences via marking precomposition, and shortenability from factorization.
- `PaperLib.Group.MarkedBy.IsInfiniteDescendingSeq`: infinite strictly descending quotient chains.
- `PaperLib.Group.StrongCover`, `PaperLib.Group.StrongCover.refl`,
  `PaperLib.Group.StrongCover.markedBy_covers`, `PaperLib.Group.StrongCover.mapV_surjective`,
  `PaperLib.Group.StrongCover.mapE_surjective`, `PaperLib.Group.StrongCoverSeq.ConvergesTo`,
  `PaperLib.Group.StrongCoverSeq.convergesTo_shift_iff`,
  `PaperLib.Group.StrongCoverSeq.convergesTo_const_refl`: strong covers of marked $H$-trees and
  their tail convergence.

## References

* L. Louder and N. Touikan, *Strong accessibility for finitely presented groups*, Geom. Topol. 21
  (2017), 1805–1835, doi:10.2140/gt.2017.21.1805.
* C. Champetier and V. Guirardel, *Limit groups as limits of free groups*, Israel J. Math. 146
  (2005), 1–75, doi:10.1007/bf02773526.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer, 2001,
  doi:10.1007/978-3-642-61896-3.
* J. Meier, *Groups, Graphs and Trees*, Cambridge Univ. Press, 2008,
  doi:10.1017/cbo9781139167505.

## Axioms

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

universe u v uG uH uH' uS vS uS' vS'

open Filter Topology TauCeti

namespace PaperLib.Group

/-! ### 1. Factorization Property and Fully Residually $\mathcal{F}$ Groups -/

section Factorization

/-- The filtration of marked groups $\mathcal{F}_k(G) \subseteq \mathfrak{G}(G)$ induced by a
sequence of group classes $\mathcal{F} : \mathbb{N} \to \forall (H : \mathrm{Type}\, v)\,
[\mathrm{Group}\, H],\, \mathrm{Prop}$. -/
def MarkedBy.filtrationOfClass (G : Type u) [_root_.Group G]
    (ℱ : ℕ → ∀ (H : Type v) [_root_.Group H], Prop) (k : ℕ) :
    Set (_root_.Group.MarkedBy G) :=
  {M : _root_.Group.MarkedBy G |
    ∃ (H : Type v) (_ : _root_.Group H) (_ : ℱ k H) (φ : G →* H),
      M = _root_.Group.MarkedBy.ofHom φ}

/-- Membership characterization for `PaperLib.Group.MarkedBy.filtrationOfClass`. -/
theorem MarkedBy.mem_filtrationOfClass_iff {G : Type u} [_root_.Group G]
    {ℱ : ℕ → ∀ (H : Type v) [_root_.Group H], Prop} {k : ℕ} {M : _root_.Group.MarkedBy G} :
    M ∈ MarkedBy.filtrationOfClass G ℱ k ↔
      ∃ (H : Type v) (_ : _root_.Group H) (_ : ℱ k H) (φ : G →* H),
        M = _root_.Group.MarkedBy.ofHom φ :=
  Iff.rfl

/-- Pullback along an endomorphism `π : G →* G` preserves `MarkedBy.filtrationOfClass`. -/
theorem MarkedBy.pullbackMarking_mem_filtrationOfClass {G : Type u} [_root_.Group G]
    {ℱ : ℕ → ∀ (H : Type v) [_root_.Group H], Prop} {k : ℕ} {M : _root_.Group.MarkedBy G}
    (hM : M ∈ MarkedBy.filtrationOfClass G ℱ k) (π : G →* G) :
    M.pullbackMarking π ∈ MarkedBy.filtrationOfClass G ℱ k := by
  obtain ⟨H, instH, hH, φ, rfl⟩ := hM
  refine ⟨H, instH, hH, φ.comp π, ?_⟩
  ext g
  rw [_root_.Group.MarkedBy.mem_pullbackMarking_ker_iff,
    _root_.Group.MarkedBy.mem_ofHom_ker_iff,
    _root_.Group.MarkedBy.mem_ofHom_ker_iff, MonoidHom.comp_apply]

/-- A marked group $M \in \mathfrak{G}(G)$ has the *factorization property* over a filtration
$\mathcal{F} : \mathbb{N} \to \mathrm{Set}(\mathfrak{G}(G))$ if there exist a finite subset
$W \subseteq M.\mathrm{ker}$ and $K \in \mathbb{N}$ such that every $N \in \mathcal{F}_k$
with $k \ge K$ and $W \subseteq N.\mathrm{ker}$ satisfies $M.\mathrm{Covers}\, N$. -/
def MarkedBy.HasFactorizationProperty {G : Type u} [_root_.Group G]
    (ℱ : ℕ → Set (_root_.Group.MarkedBy G)) (M : _root_.Group.MarkedBy G) : Prop :=
  ∃ (W : Finset G) (K : ℕ), (∀ w ∈ W, w ∈ M.ker) ∧
    ∀ k ≥ K, ∀ N ∈ ℱ k, (∀ w ∈ W, w ∈ N.ker) → M.Covers N

/-- Characterization of `PaperLib.Group.MarkedBy.HasFactorizationProperty`. -/
theorem MarkedBy.hasFactorizationProperty_iff {G : Type u} [_root_.Group G]
    {ℱ : ℕ → Set (_root_.Group.MarkedBy G)} {M : _root_.Group.MarkedBy G} :
    MarkedBy.HasFactorizationProperty ℱ M ↔
      ∃ (W : Finset G) (K : ℕ), (∀ w ∈ W, w ∈ M.ker) ∧
        ∀ k ≥ K, ∀ N ∈ ℱ k, (∀ w ∈ W, w ∈ N.ker) → M.Covers N :=
  Iff.rfl

/-- If $M.\mathrm{ker}$ is the normal closure of a finite subset $W \subseteq G$, then $M$ has
the factorization property over every filtration $\mathcal{F}$. -/
theorem MarkedBy.hasFactorizationProperty_of_finite_normalClosure {G : Type u} [_root_.Group G]
    (ℱ : ℕ → Set (_root_.Group.MarkedBy G)) {M : _root_.Group.MarkedBy G} {W : Finset G}
    (hker : M.ker = Subgroup.normalClosure (W : Set G)) :
    MarkedBy.HasFactorizationProperty ℱ M := by
  refine ⟨W, 0, fun w hw ↦ hker ▸ Subgroup.subset_normalClosure hw, fun _ _ N _ hWN ↦ ?_⟩
  rw [_root_.Group.MarkedBy.covers_iff, hker]
  exact Subgroup.normalClosure_le_normal fun w hw ↦ hWN w hw

/-- The trivial-kernel marking `⊥ : MarkedBy G` always has the factorization property. -/
theorem MarkedBy.hasFactorizationProperty_bot {G : Type u} [_root_.Group G]
    (ℱ : ℕ → Set (_root_.Group.MarkedBy G)) :
    MarkedBy.HasFactorizationProperty ℱ (⊥ : _root_.Group.MarkedBy G) :=
  ⟨∅, 0, fun _ h ↦ (Finset.notMem_empty _ h).elim,
    fun _ _ N _ _ ↦ _root_.Group.MarkedBy.covers_bot_left N⟩

/-- A group $L$ is *fully residually $\mathcal{F}$* if for every finite subset $W \subseteq L$
and every $k \in \mathbb{N}$, there exist a group $H$ satisfying $\mathcal{F}_k(H)$ and a
homomorphism $\phi : L \to^* H$ injective on $W$. -/
def IsFullyResidually (ℱ : ℕ → ∀ (H : Type v) [_root_.Group H], Prop)
    (L : Type u) [_root_.Group L] : Prop :=
  ∀ (W : Finset L) (k : ℕ),
    ∃ (H : Type v) (_ : _root_.Group H) (_ : ℱ k H) (φ : L →* H), Set.InjOn φ (W : Set L)

/-- Characterization of `PaperLib.Group.IsFullyResidually`. -/
theorem isFullyResidually_iff {ℱ : ℕ → ∀ (H : Type v) [_root_.Group H], Prop}
    {L : Type u} [_root_.Group L] :
    IsFullyResidually ℱ L ↔
      ∀ (W : Finset L) (k : ℕ),
        ∃ (H : Type v) (_ : _root_.Group H) (_ : ℱ k H) (φ : L →* H), Set.InjOn φ (W : Set L) :=
  Iff.rfl

/-- If $L$ belongs to $\mathcal{F}_k$ for every $k \in \mathbb{N}$, then $L$ is fully residually
$\mathcal{F}$. -/
theorem isFullyResidually_of_mem {ℱ : ℕ → ∀ (H : Type u) [_root_.Group H], Prop}
    {L : Type u} [_root_.Group L] (hL : ∀ k, ℱ k L) :
    IsFullyResidually ℱ L :=
  fun _ k ↦ ⟨L, inferInstance, hL k, MonoidHom.id L, Function.injective_id.injOn⟩

end Factorization

/-! ### 2. Shortenable Sequences, Shortenable Limit Groups, and Descending Chains -/

section Shortenable

/-- The subgroup of automorphisms $\alpha \in \mathrm{Aut}(G)$ stabilizing a marked group
$M \in \mathfrak{G}(G)$ under pullback (equivalently, preserving $M.\mathrm{ker}$ setwise and
descending to automorphisms of $G / M.\mathrm{ker}$). -/
def MarkedBy.autStabilizer {G : Type u} [_root_.Group G]
    (M : _root_.Group.MarkedBy G) : Subgroup (MulAut G) where
  carrier := {α : MulAut G | M.pullbackMarking α.toMonoidHom = M}
  one_mem' := _root_.Group.MarkedBy.pullbackMarking_id M
  mul_mem' {α β} hα hβ := by
    change _root_.Group.MarkedBy.pullbackMarking (α * β).toMonoidHom M = M
    have hcomp : (α * β).toMonoidHom = α.toMonoidHom.comp β.toMonoidHom := rfl
    rw [hcomp, ← _root_.Group.MarkedBy.pullbackMarking_comp]
    have hα' : _root_.Group.MarkedBy.pullbackMarking α.toMonoidHom M = M := hα
    have hβ' : _root_.Group.MarkedBy.pullbackMarking β.toMonoidHom M = M := hβ
    rw [hα', hβ']
  inv_mem' {α} hα := by
    change _root_.Group.MarkedBy.pullbackMarking α⁻¹.toMonoidHom M = M
    have hcomp : M.pullbackMarking (α.toMonoidHom.comp α⁻¹.toMonoidHom) = M := by
      have hid : α.toMonoidHom.comp α⁻¹.toMonoidHom = MonoidHom.id G := by
        ext x
        simp
      rw [hid, _root_.Group.MarkedBy.pullbackMarking_id]
    rw [← _root_.Group.MarkedBy.pullbackMarking_comp] at hcomp
    have hα' : _root_.Group.MarkedBy.pullbackMarking α.toMonoidHom M = M := hα
    rw [hα'] at hcomp
    exact hcomp

/-- Membership characterization for `PaperLib.Group.MarkedBy.autStabilizer`. -/
@[simp]
theorem MarkedBy.mem_autStabilizer_iff {G : Type u} [_root_.Group G]
    {M : _root_.Group.MarkedBy G} {α : MulAut G} :
    α ∈ MarkedBy.autStabilizer M ↔ M.pullbackMarking α.toMonoidHom = M :=
  Iff.rfl

/-- Pulling back a marking $N$ by an automorphism $\alpha \in \mathrm{AutStab}(M)$ preserves the
property of being covered by $M$. -/
theorem MarkedBy.covers_pullbackMarking_iff_of_mem_autStabilizer {G : Type u} [_root_.Group G]
    {M N : _root_.Group.MarkedBy G} {α : MulAut G} (hα : α ∈ MarkedBy.autStabilizer M) :
    M.Covers (N.pullbackMarking α.toMonoidHom) ↔ M.Covers N := by
  have hker : ∀ g : G, α g ∈ M.ker ↔ g ∈ M.ker := fun g ↦ by
    have heq : g ∈ (M.pullbackMarking α.toMonoidHom).ker ↔ g ∈ M.ker := by
      rw [hα]
    simpa [_root_.Group.MarkedBy.mem_pullbackMarking_ker_iff] using heq
  rw [_root_.Group.MarkedBy.covers_iff, _root_.Group.MarkedBy.covers_iff]
  constructor
  · intro hcov g hg
    have h1 : α⁻¹ g ∈ M.ker := (hker (α⁻¹ g)).mp (by simpa using hg)
    have h2 : α⁻¹ g ∈ (N.pullbackMarking α.toMonoidHom).ker := hcov h1
    simpa [_root_.Group.MarkedBy.mem_pullbackMarking_ker_iff] using h2
  · intro hcov g hg
    rw [_root_.Group.MarkedBy.mem_pullbackMarking_ker_iff]
    exact hcov ((hker g).mpr hg)

/-- An $\mathcal{F}$-sequence $f : \mathbb{N} \to \mathfrak{G}(G)$ converging to $M$ is
*shortenable* relative to an automorphism subgroup $\mathrm{Mod} \le \mathrm{Aut}(G)$ if there
exist a strictly monotone subsequence $r$, a sequence of automorphisms
$\alpha_k \in \mathrm{Mod} \cap \mathrm{AutStab}(M)$, and a limit $M' \in \mathfrak{G}(G)$ such
that the shortened sequence $f'_k := f_{r(k)}.\mathrm{pullbackMarking}(\alpha_k)$ satisfies:
1. $f'_k \in \mathcal{F}_{r(k)}$ for every $k \in \mathbb{N}$ and $f'_k \to M'$;
2. $M.\mathrm{Covers}\, M'$;
3. either $M' \ne M$ ($M'$ is a proper quotient of $M$) or eventually
   $M.\mathrm{Covers}\, f_{r(k)}$.
-/
def MarkedBy.IsShortenableSeq {G : Type u} [_root_.Group G]
    (ℱ : ℕ → Set (_root_.Group.MarkedBy G)) (Mod : Subgroup (MulAut G))
    (f : ℕ → _root_.Group.MarkedBy G) (M : _root_.Group.MarkedBy G) : Prop :=
  ∃ (r : ℕ → ℕ) (α : ℕ → MulAut G) (M' : _root_.Group.MarkedBy G),
    StrictMono r ∧
    (∀ k, α k ∈ Mod) ∧
    (∀ k, α k ∈ MarkedBy.autStabilizer M) ∧
    (∀ k, (f (r k)).pullbackMarking (α k).toMonoidHom ∈ ℱ (r k)) ∧
    Tendsto (fun k ↦ (f (r k)).pullbackMarking (α k).toMonoidHom) atTop (𝓝 M') ∧
    M.Covers M' ∧
    (M' ≠ M ∨ ∀ᶠ k in atTop, M.Covers (f (r k)))

/-- Characterization of `PaperLib.Group.MarkedBy.IsShortenableSeq`. -/
theorem MarkedBy.isShortenableSeq_iff {G : Type u} [_root_.Group G]
    {ℱ : ℕ → Set (_root_.Group.MarkedBy G)} {Mod : Subgroup (MulAut G)}
    {f : ℕ → _root_.Group.MarkedBy G} {M : _root_.Group.MarkedBy G} :
    MarkedBy.IsShortenableSeq ℱ Mod f M ↔
      ∃ (r : ℕ → ℕ) (α : ℕ → MulAut G) (M' : _root_.Group.MarkedBy G),
        StrictMono r ∧
        (∀ k, α k ∈ Mod) ∧
        (∀ k, α k ∈ MarkedBy.autStabilizer M) ∧
        (∀ k, (f (r k)).pullbackMarking (α k).toMonoidHom ∈ ℱ (r k)) ∧
        Tendsto (fun k ↦ (f (r k)).pullbackMarking (α k).toMonoidHom) atTop (𝓝 M') ∧
        M.Covers M' ∧
        (M' ≠ M ∨ ∀ᶠ k in atTop, M.Covers (f (r k))) :=
  Iff.rfl

/-- A marked group $M \in \mathfrak{G}(G)$ is *shortenable* relative to
$(\mathcal{F}, \mathrm{Mod})$ if every $\mathcal{F}$-sequence converging to $M$ is shortenable
relative to $\mathrm{Mod}$. -/
def MarkedBy.IsShortenable {G : Type u} [_root_.Group G]
    (ℱ : ℕ → Set (_root_.Group.MarkedBy G)) (Mod : Subgroup (MulAut G))
    (M : _root_.Group.MarkedBy G) : Prop :=
  ∀ f : ℕ → _root_.Group.MarkedBy G, (∀ k, f k ∈ ℱ k) → Tendsto f atTop (𝓝 M) →
    MarkedBy.IsShortenableSeq ℱ Mod f M

/-- Characterization of `PaperLib.Group.MarkedBy.IsShortenable`. -/
theorem MarkedBy.isShortenable_iff {G : Type u} [_root_.Group G]
    {ℱ : ℕ → Set (_root_.Group.MarkedBy G)} {Mod : Subgroup (MulAut G)}
    {M : _root_.Group.MarkedBy G} :
    MarkedBy.IsShortenable ℱ Mod M ↔
      ∀ f : ℕ → _root_.Group.MarkedBy G, (∀ k, f k ∈ ℱ k) → Tendsto f atTop (𝓝 M) →
        MarkedBy.IsShortenableSeq ℱ Mod f M :=
  Iff.rfl

/-- Enlarging the subgroup `Mod` of shortening automorphisms preserves `IsShortenableSeq`. -/
theorem MarkedBy.IsShortenableSeq.mono_mod {G : Type u} [_root_.Group G]
    {ℱ : ℕ → Set (_root_.Group.MarkedBy G)} {Mod₁ Mod₂ : Subgroup (MulAut G)}
    {f : ℕ → _root_.Group.MarkedBy G} {M : _root_.Group.MarkedBy G}
    (hMod : Mod₁ ≤ Mod₂) (h : MarkedBy.IsShortenableSeq ℱ Mod₁ f M) :
    MarkedBy.IsShortenableSeq ℱ Mod₂ f M := by
  obtain ⟨r, α, M', hr, hαMod, hαStab, hf', htend, hcov, hdisj⟩ := h
  exact ⟨r, α, M', hr, fun k ↦ hMod (hαMod k), hαStab, hf', htend, hcov, hdisj⟩

/-- Enlarging the subgroup `Mod` of shortening automorphisms preserves `IsShortenable`. -/
theorem MarkedBy.IsShortenable.mono_mod {G : Type u} [_root_.Group G]
    {ℱ : ℕ → Set (_root_.Group.MarkedBy G)} {Mod₁ Mod₂ : Subgroup (MulAut G)}
    {M : _root_.Group.MarkedBy G} (hMod : Mod₁ ≤ Mod₂)
    (h : MarkedBy.IsShortenable ℱ Mod₁ M) :
    MarkedBy.IsShortenable ℱ Mod₂ M :=
  fun f hf htend ↦ (h f hf htend).mono_mod hMod

/-- Over an antitone filtration $\mathcal{F}$, any shortenable sequence yields a limit group
$M' \in \mathrm{LimitGroupsOver}(\mathcal{F})$ covered by $M$. -/
theorem MarkedBy.IsShortenableSeq.mem_limitGroupsOver {G : Type u} [_root_.Group G]
    {ℱ : ℕ → Set (_root_.Group.MarkedBy G)} (hℱ : _root_.Group.MarkedBy.IsFiltration ℱ)
    {Mod : Subgroup (MulAut G)} {f : ℕ → _root_.Group.MarkedBy G} {M : _root_.Group.MarkedBy G}
    (h : MarkedBy.IsShortenableSeq ℱ Mod f M) :
    ∃ M' ∈ _root_.Group.LimitGroupsOver ℱ,
      M.Covers M' ∧ (M' ≠ M ∨ ∀ᶠ k in atTop, ∃ m ≥ k, M.Covers (f m)) := by
  obtain ⟨r, α, M', hr, -, -, hf', htend, hcov, hdisj⟩ := h
  refine ⟨M', ?_, hcov, ?_⟩
  · rw [_root_.Group.mem_limitGroupsOver_iff]
    intro k
    refine mem_closure_of_tendsto htend ?_
    rw [eventually_atTop]
    refine ⟨k, fun j hj ↦ ?_⟩
    have hkj : k ≤ r j := hj.trans (hr.id_le j)
    exact (_root_.Group.MarkedBy.isFiltration_iff.mp hℱ) hkj (hf' j)
  · rcases hdisj with hne | hev
    · exact Or.inl hne
    · refine Or.inr ?_
      rw [eventually_atTop] at hev ⊢
      obtain ⟨K, hK⟩ := hev
      refine ⟨K, fun k hk ↦ ⟨r k, hr.id_le k, hK k hk⟩⟩

/-- A marked group satisfying the factorization property over $\mathcal{F}$ is shortenable
relative to $(\mathcal{F}, \mathrm{Mod})$ for every subgroup $\mathrm{Mod} \le \mathrm{Aut}(G)$. -/
theorem MarkedBy.HasFactorizationProperty.isShortenable {G : Type u} [_root_.Group G]
    {ℱ : ℕ → Set (_root_.Group.MarkedBy G)} {M : _root_.Group.MarkedBy G}
    (hfac : MarkedBy.HasFactorizationProperty ℱ M) (Mod : Subgroup (MulAut G)) :
    MarkedBy.IsShortenable ℱ Mod M := by
  intro f hf htend
  obtain ⟨W, K, hWM, hcov⟩ := hfac
  have hevW : ∀ᶠ k in atTop, ∀ w ∈ W, w ∈ (f k).ker := by
    have hnbhd : M.basicNbhd W ∈ 𝓝 M :=
      (_root_.Group.MarkedBy.isClopen_basicNbhd M W).isOpen.mem_nhds
        (_root_.Group.MarkedBy.mem_basicNbhd_self M W)
    filter_upwards [htend hnbhd] with k hk w hw
    exact (_root_.Group.MarkedBy.mem_basicNbhd_iff.mp hk w hw).mpr (hWM w hw)
  have hevCov : ∀ᶠ k in atTop, M.Covers (f k) := by
    filter_upwards [hevW, eventually_ge_atTop K] with k hkW hkK
    exact hcov k hkK (f k) (hf k) hkW
  have hid1 : (1 : MulAut G).toMonoidHom = MonoidHom.id G := by
    ext x
    rfl
  refine ⟨id, fun _ ↦ 1, M, strictMono_id, fun _ ↦ Mod.one_mem,
    fun _ ↦ (MarkedBy.autStabilizer M).one_mem, ?_, ?_,
    _root_.Group.MarkedBy.covers_refl M, Or.inr hevCov⟩
  · intro k
    rw [hid1, _root_.Group.MarkedBy.pullbackMarking_id]
    exact hf k
  · simp_rw [hid1, _root_.Group.MarkedBy.pullbackMarking_id]
    exact htend

/-- If $M.\mathrm{ker}$ is the normal closure of a finite subset $W \subseteq G$, then $M$ is
shortenable over every $(\mathcal{F}, \mathrm{Mod})$. -/
theorem MarkedBy.isShortenable_of_finite_normalClosure {G : Type u} [_root_.Group G]
    (ℱ : ℕ → Set (_root_.Group.MarkedBy G)) (Mod : Subgroup (MulAut G))
    {M : _root_.Group.MarkedBy G} {W : Finset G}
    (hker : M.ker = Subgroup.normalClosure (W : Set G)) :
    MarkedBy.IsShortenable ℱ Mod M :=
  (MarkedBy.hasFactorizationProperty_of_finite_normalClosure ℱ hker).isShortenable Mod

/-- An *infinite descending sequence* starting at $M \in \mathfrak{G}(G)$ is a sequence
$M = M_0 \succ M_1 \succ M_2 \succ \dots$ in which each $M_{i+1}$ is a proper quotient of $M_i$
($M_i.\mathrm{Covers}\, M_{i+1}$ and $M_i \ne M_{i+1}$). -/
def MarkedBy.IsInfiniteDescendingSeq {G : Type u} [_root_.Group G]
    (M : _root_.Group.MarkedBy G) (seq : ℕ → _root_.Group.MarkedBy G) : Prop :=
  seq 0 = M ∧ ∀ i : ℕ, (seq i).Covers (seq (i + 1)) ∧ seq i ≠ seq (i + 1)

/-- Characterization of `PaperLib.Group.MarkedBy.IsInfiniteDescendingSeq`. -/
theorem MarkedBy.isInfiniteDescendingSeq_iff {G : Type u} [_root_.Group G]
    {M : _root_.Group.MarkedBy G} {seq : ℕ → _root_.Group.MarkedBy G} :
    MarkedBy.IsInfiniteDescendingSeq M seq ↔
      seq 0 = M ∧ ∀ i : ℕ, (seq i).Covers (seq (i + 1)) ∧ seq i ≠ seq (i + 1) :=
  Iff.rfl

/-- In an infinite descending sequence, the kernels strictly ascend at every step. -/
theorem MarkedBy.IsInfiniteDescendingSeq.ker_lt_succ {G : Type u} [_root_.Group G]
    {M : _root_.Group.MarkedBy G} {seq : ℕ → _root_.Group.MarkedBy G}
    (h : MarkedBy.IsInfiniteDescendingSeq M seq) (i : ℕ) :
    (seq i).ker < (seq (i + 1)).ker := by
  refine lt_of_le_of_ne (_root_.Group.MarkedBy.covers_iff.mp (h.2 i).1) fun heq ↦ (h.2 i).2 ?_
  ext g
  simp [heq]

end Shortenable

/-! ### 3. Strong Covers of Marked Splittings and Convergence -/

section StrongCover

/-- A *strong cover* $(\hat H, \hat \phi, \hat S)$ of a marked splitting $(H, \phi, S)$ consists
of a surjective homomorphism $\zeta : \hat H \twoheadrightarrow H$ satisfying
$\zeta \circ \hat \phi = \phi$ together with a $\zeta$-equivariant morphism of trees
$f : \hat S \to S$ inducing a bijection on quotient vertex and dart orbits, injecting on every
edge stabilizer of $\hat S$, restricting to an isomorphism $\hat H_{\hat v} \xrightarrow{\sim}
H_{f(\hat v)}$ whenever $H_{f(\hat v)}$ is finitely presented, and injecting on $\hat H_{\hat v}$
whenever $H_{f(\hat v)}$ is abelian. -/
structure StrongCover {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    (φ : G →* H) (S : TauCeti.GTree.{uS, vS} H) where
  /-- Covering group $\hat H$. -/
  Hhat : Type uH'
  /-- Group instance on $\hat H$. -/
  [groupHhat : _root_.Group Hhat]
  /-- Marking homomorphism $\hat \phi : G \to^* \hat H$. -/
  φhat : G →* Hhat
  /-- Splitting tree $\hat S$ of $\hat H$. -/
  Shat : TauCeti.GTree.{uS', vS'} Hhat
  /-- Covering epimorphism $\zeta : \hat H \twoheadrightarrow H$. -/
  ζ : Hhat →* H
  /-- Surjectivity of $\zeta$. -/
  ζ_surjective : Function.Surjective ζ
  /-- Compatibility with the markings: $\zeta \circ \hat \phi = \phi$. -/
  ζ_comp_φhat : ζ.comp φhat = φ
  /-- Serre-graph morphism $f : \hat S \to S$. -/
  treeMap : Shat.toSerreGraph.Hom S.toSerreGraph
  /-- $\zeta$-equivariance of $f$ on vertices. -/
  treeMap_mapV_smul : ∀ (h : Hhat) (v : Shat.V),
    treeMap.mapV (h • v) = ζ h • treeMap.mapV v
  /-- $\zeta$-equivariance of $f$ on darts. -/
  treeMap_mapE_smul : ∀ (h : Hhat) (e : Shat.E),
    treeMap.mapE (h • e) = ζ h • treeMap.mapE e
  /-- Induced map on vertex orbits $\hat S / \hat H \to S / H$ is bijective. -/
  quotientMapV_bijective : Function.Bijective
    (Quotient.map' treeMap.mapV (fun _ _ ⟨h, hh⟩ ↦ ⟨ζ h, by rw [← hh, treeMap_mapV_smul]⟩) :
      MulAction.orbitRel.Quotient Hhat Shat.V → MulAction.orbitRel.Quotient H S.V)
  /-- Induced map on dart orbits $\hat S / \hat H \to S / H$ is bijective. -/
  quotientMapE_bijective : Function.Bijective
    (Quotient.map' treeMap.mapE (fun _ _ ⟨h, hh⟩ ↦ ⟨ζ h, by rw [← hh, treeMap_mapE_smul]⟩) :
      MulAction.orbitRel.Quotient Hhat Shat.E → MulAction.orbitRel.Quotient H S.E)
  /-- $\zeta$ is injective on every edge stabilizer of $\hat S$. -/
  ζ_inj_on_edgeStab : ∀ e : Shat.E,
    Function.Injective (ζ.comp (MulAction.stabilizer Hhat e).subtype)
  /-- Whenever $H_{f(\hat v)}$ is finitely presented, $\zeta$ induces an isomorphism
  $\hat H_{\hat v} \xrightarrow{\sim} H_{f(\hat v)}$. -/
  ζ_bij_on_fp_vertexStab : ∀ v : Shat.V,
    _root_.Group.IsFinitelyPresented (MulAction.stabilizer H (treeMap.mapV v)) →
    Function.Injective (ζ.comp (MulAction.stabilizer Hhat v).subtype) ∧
    (MulAction.stabilizer Hhat v).map ζ = MulAction.stabilizer H (treeMap.mapV v)
  /-- Whenever $H_{f(\hat v)}$ is abelian, $\zeta$ is injective on $\hat H_{\hat v}$. -/
  ζ_inj_on_abelian_vertexStab : ∀ v : Shat.V,
    IsMulCommutative (MulAction.stabilizer H (treeMap.mapV v)) →
    Function.Injective (ζ.comp (MulAction.stabilizer Hhat v).subtype)

namespace StrongCover

attribute [instance] groupHhat

/-- Every strong cover $(\hat H, \hat \phi, \hat S)$ of $(H, \phi, S)$ satisfies
`(MarkedBy.ofHom φhat).Covers (MarkedBy.ofHom φ)`. -/
theorem markedBy_covers {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    (C : StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S) :
    (_root_.Group.MarkedBy.ofHom C.φhat).Covers (_root_.Group.MarkedBy.ofHom φ) := by
  rw [_root_.Group.MarkedBy.covers_iff]
  intro g hg
  rw [_root_.Group.MarkedBy.mem_ofHom_ker_iff] at hg ⊢
  rw [← C.ζ_comp_φhat, MonoidHom.comp_apply, hg, map_one]

/-- The image of a vertex stabilizer $\hat H_{\hat v}$ under $\zeta$ is contained in
$H_{f(\hat v)}$. -/
theorem map_vertexStab_le {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    (C : StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S) (v : C.Shat.V) :
    (MulAction.stabilizer C.Hhat v).map C.ζ ≤ MulAction.stabilizer H (C.treeMap.mapV v) := by
  rintro _ ⟨h, hh, rfl⟩
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hh
  rw [MulAction.mem_stabilizer_iff, ← C.treeMap_mapV_smul, hh]

/-- The image of a dart stabilizer $\hat H_{\hat e}$ under $\zeta$ is contained in
$H_{f(\hat e)}$. -/
theorem map_edgeStab_le {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    (C : StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S) (e : C.Shat.E) :
    (MulAction.stabilizer C.Hhat e).map C.ζ ≤ MulAction.stabilizer H (C.treeMap.mapE e) := by
  rintro _ ⟨h, hh, rfl⟩
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hh
  rw [MulAction.mem_stabilizer_iff, ← C.treeMap_mapE_smul, hh]

/-- The tree map on vertices of any strong cover is surjective. -/
theorem mapV_surjective {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    (C : StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S) :
    Function.Surjective C.treeMap.mapV := by
  intro v
  obtain ⟨q, hq⟩ := C.quotientMapV_bijective.2 (Quotient.mk'' v)
  obtain ⟨v₀, rfl⟩ := Quotient.exists_rep q
  obtain ⟨h, hh⟩ := Quotient.exact' hq
  obtain ⟨hhat, rfl⟩ := C.ζ_surjective h
  refine ⟨hhat⁻¹ • v₀, ?_⟩
  rw [C.treeMap_mapV_smul, map_inv]
  exact inv_smul_eq_iff.mpr hh.symm

/-- The tree map on darts of any strong cover is surjective. -/
theorem mapE_surjective {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    (C : StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S) :
    Function.Surjective C.treeMap.mapE := by
  intro e
  obtain ⟨q, hq⟩ := C.quotientMapE_bijective.2 (Quotient.mk'' e)
  obtain ⟨e₀, rfl⟩ := Quotient.exists_rep q
  obtain ⟨h, hh⟩ := Quotient.exact' hq
  obtain ⟨hhat, rfl⟩ := C.ζ_surjective h
  refine ⟨hhat⁻¹ • e₀, ?_⟩
  rw [C.treeMap_mapE_smul, map_inv]
  exact inv_smul_eq_iff.mpr hh.symm

/-- The identity strong cover of $(H, \phi, S)$ by itself. -/
@[expose]
def refl {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    (φ : G →* H) (S : TauCeti.GTree.{uS, vS} H) :
    StrongCover.{uG, uH, uH, uS, vS, uS, vS} φ S where
  Hhat := H
  φhat := φ
  Shat := S
  ζ := MonoidHom.id H
  ζ_surjective := Function.surjective_id
  ζ_comp_φhat := MonoidHom.id_comp φ
  treeMap := SerreGraph.Hom.id S.toSerreGraph
  treeMap_mapV_smul _ _ := by simp
  treeMap_mapE_smul _ _ := by simp
  quotientMapV_bijective := by
    have hid : (Quotient.map' (SerreGraph.Hom.id S.toSerreGraph).mapV
        (fun _ _ ⟨h, hh⟩ ↦ ⟨h, by simpa using hh⟩) :
        MulAction.orbitRel.Quotient H S.V → MulAction.orbitRel.Quotient H S.V) = id := by
      funext q
      exact Quotient.inductionOn' q fun x ↦ by simp
    rw [hid]
    exact Function.bijective_id
  quotientMapE_bijective := by
    have hid : (Quotient.map' (SerreGraph.Hom.id S.toSerreGraph).mapE
        (fun _ _ ⟨h, hh⟩ ↦ ⟨h, by simpa using hh⟩) :
        MulAction.orbitRel.Quotient H S.E → MulAction.orbitRel.Quotient H S.E) = id := by
      funext q
      exact Quotient.inductionOn' q fun x ↦ by simp
    rw [hid]
    exact Function.bijective_id
  ζ_inj_on_edgeStab e := (MulAction.stabilizer H e).subtype_injective
  ζ_bij_on_fp_vertexStab v _ := by
    refine ⟨(MulAction.stabilizer H v).subtype_injective, ?_⟩
    simp
  ζ_inj_on_abelian_vertexStab v _ := (MulAction.stabilizer H v).subtype_injective

end StrongCover

namespace StrongCoverSeq

/-- A sequence of strong covers $(\hat H_i, \hat \phi_i, \hat S_i)$ of $(H, \phi, S)$
*converges to* $(H, \phi, S)$ if for every dart $e$ of $S$ there exist preimages $\hat e_i$ of $e$
such that every $g \in H_e$ eventually lies in $\zeta_i(\hat H_{i, \hat e_i})$ as $i \to \infty$,
and for every vertex $v$ of $S$ there exist preimages $\hat v_i$ of $v$ such that every
$g \in H_v$ eventually lies in $\zeta_i(\hat H_{i, \hat v_i})$ as $i \to \infty$. -/
def ConvergesTo {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    (seq : ℕ → StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S) : Prop :=
  (∀ e : S.E, ∃ ehat : ∀ i : ℕ, (seq i).Shat.E,
    (∀ i, (seq i).treeMap.mapE (ehat i) = e) ∧
    ∀ g ∈ MulAction.stabilizer H e,
      ∀ᶠ i in atTop, g ∈ (MulAction.stabilizer (seq i).Hhat (ehat i)).map (seq i).ζ) ∧
  (∀ v : S.V, ∃ vhat : ∀ i : ℕ, (seq i).Shat.V,
    (∀ i, (seq i).treeMap.mapV (vhat i) = v) ∧
    ∀ g ∈ MulAction.stabilizer H v,
      ∀ᶠ i in atTop, g ∈ (MulAction.stabilizer (seq i).Hhat (vhat i)).map (seq i).ζ)

/-- Characterization of `PaperLib.Group.StrongCoverSeq.ConvergesTo`. -/
theorem convergesTo_iff {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    {seq : ℕ → StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S} :
    ConvergesTo seq ↔
      (∀ e : S.E, ∃ ehat : ∀ i : ℕ, (seq i).Shat.E,
        (∀ i, (seq i).treeMap.mapE (ehat i) = e) ∧
        ∀ g ∈ MulAction.stabilizer H e,
          ∀ᶠ i in atTop, g ∈ (MulAction.stabilizer (seq i).Hhat (ehat i)).map (seq i).ζ) ∧
      (∀ v : S.V, ∃ vhat : ∀ i : ℕ, (seq i).Shat.V,
        (∀ i, (seq i).treeMap.mapV (vhat i) = v) ∧
        ∀ g ∈ MulAction.stabilizer H v,
          ∀ᶠ i in atTop, g ∈ (MulAction.stabilizer (seq i).Hhat (vhat i)).map (seq i).ζ) :=
  Iff.rfl

/-- If `ehat` is a preimage sequence for a dart `e` witnessing `ConvergesTo`, then membership in
`MulAction.stabilizer H e` is equivalent to eventual membership in the projected dart
stabilizers. -/
theorem ConvergesTo.mem_edgeStab_iff_eventually {G : Type uG} [_root_.Group G]
    {H : Type uH} [_root_.Group H] {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    {seq : ℕ → StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S}
    {e : S.E} {ehat : ∀ i : ℕ, (seq i).Shat.E}
    (hmap : ∀ i, (seq i).treeMap.mapE (ehat i) = e)
    (htail : ∀ g ∈ MulAction.stabilizer H e,
      ∀ᶠ i in atTop, g ∈ (MulAction.stabilizer (seq i).Hhat (ehat i)).map (seq i).ζ)
    (g : H) :
    g ∈ MulAction.stabilizer H e ↔
      ∀ᶠ i in atTop, g ∈ (MulAction.stabilizer (seq i).Hhat (ehat i)).map (seq i).ζ := by
  refine ⟨htail g, fun hev ↦ ?_⟩
  obtain ⟨i, hi⟩ := hev.exists
  have hle := (seq i).map_edgeStab_le (ehat i)
  rw [hmap i] at hle
  exact hle hi

/-- If `vhat` is a preimage sequence for a vertex `v` witnessing `ConvergesTo`, then membership in
`MulAction.stabilizer H v` is equivalent to eventual membership in the projected vertex
stabilizers. -/
theorem ConvergesTo.mem_vertexStab_iff_eventually {G : Type uG} [_root_.Group G]
    {H : Type uH} [_root_.Group H] {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    {seq : ℕ → StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S}
    {v : S.V} {vhat : ∀ i : ℕ, (seq i).Shat.V}
    (hmap : ∀ i, (seq i).treeMap.mapV (vhat i) = v)
    (htail : ∀ g ∈ MulAction.stabilizer H v,
      ∀ᶠ i in atTop, g ∈ (MulAction.stabilizer (seq i).Hhat (vhat i)).map (seq i).ζ)
    (g : H) :
    g ∈ MulAction.stabilizer H v ↔
      ∀ᶠ i in atTop, g ∈ (MulAction.stabilizer (seq i).Hhat (vhat i)).map (seq i).ζ := by
  refine ⟨htail g, fun hev ↦ ?_⟩
  obtain ⟨i, hi⟩ := hev.exists
  have hle := (seq i).map_vertexStab_le (vhat i)
  rw [hmap i] at hle
  exact hle hi

private theorem eq_rec_mapE {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    (seq : ℕ → StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S)
    {i j : ℕ} (hij : i = j) (e : (seq i).Shat.E) :
    (seq j).treeMap.mapE (hij ▸ e) = (seq i).treeMap.mapE e := by
  subst hij
  rfl

private theorem eq_rec_mapV {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    (seq : ℕ → StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S)
    {i j : ℕ} (hij : i = j) (v : (seq i).Shat.V) :
    (seq j).treeMap.mapV (hij ▸ v) = (seq i).treeMap.mapV v := by
  subst hij
  rfl

private theorem eq_rec_stabilizer_mapE {G : Type uG} [_root_.Group G]
    {H : Type uH} [_root_.Group H] {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    (seq : ℕ → StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S)
    {i j : ℕ} (hij : i = j) (e : (seq i).Shat.E) :
    (MulAction.stabilizer (seq j).Hhat (hij ▸ e)).map (seq j).ζ =
      (MulAction.stabilizer (seq i).Hhat e).map (seq i).ζ := by
  subst hij
  rfl

private theorem eq_rec_stabilizer_mapV {G : Type uG} [_root_.Group G]
    {H : Type uH} [_root_.Group H] {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    (seq : ℕ → StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S)
    {i j : ℕ} (hij : i = j) (v : (seq i).Shat.V) :
    (MulAction.stabilizer (seq j).Hhat (hij ▸ v)).map (seq j).ζ =
      (MulAction.stabilizer (seq i).Hhat v).map (seq i).ζ := by
  subst hij
  rfl

/-- Convergence of a sequence of strong covers is invariant under shifting indices by `N`. -/
theorem convergesTo_shift_iff {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    {φ : G →* H} {S : TauCeti.GTree.{uS, vS} H}
    (seq : ℕ → StrongCover.{uG, uH, uH', uS, vS, uS', vS'} φ S) (N : ℕ) :
    ConvergesTo (fun i ↦ seq (i + N)) ↔ ConvergesTo seq := by
  constructor
  · intro ⟨hE, hV⟩
    constructor
    · intro e
      obtain ⟨ehat, hmap, htail⟩ := hE e
      classical
      let ehat' : ∀ i : ℕ, (seq i).Shat.E := fun i ↦
        if h : N ≤ i then (Nat.sub_add_cancel h) ▸ ehat (i - N)
        else ((seq i).mapE_surjective e).choose
      refine ⟨ehat', fun i ↦ ?_, fun g hg ↦ ?_⟩
      · by_cases hi : N ≤ i
        · have hdef : ehat' i = (Nat.sub_add_cancel hi) ▸ ehat (i - N) := by
            simp only [ehat', hi, ↓reduceDIte]
          rw [hdef, eq_rec_mapE seq (Nat.sub_add_cancel hi) (ehat (i - N))]
          exact hmap (i - N)
        · have hdef : ehat' i = ((seq i).mapE_surjective e).choose := by
            simp only [ehat', hi, ↓reduceDIte]
          rw [hdef]
          exact ((seq i).mapE_surjective e).choose_spec
      · rw [eventually_atTop]
        obtain ⟨K, hK⟩ := eventually_atTop.mp (htail g hg)
        refine ⟨K + N, fun i hi ↦ ?_⟩
        have hNi : N ≤ i := Nat.le_trans (Nat.le_add_left N K) hi
        have hdef : ehat' i = (Nat.sub_add_cancel hNi) ▸ ehat (i - N) := by
          simp only [ehat', hNi, ↓reduceDIte]
        rw [hdef, eq_rec_stabilizer_mapE seq (Nat.sub_add_cancel hNi) (ehat (i - N))]
        exact hK (i - N) (Nat.le_sub_of_add_le hi)
    · intro v
      obtain ⟨vhat, hmap, htail⟩ := hV v
      classical
      let vhat' : ∀ i : ℕ, (seq i).Shat.V := fun i ↦
        if h : N ≤ i then (Nat.sub_add_cancel h) ▸ vhat (i - N)
        else ((seq i).mapV_surjective v).choose
      refine ⟨vhat', fun i ↦ ?_, fun g hg ↦ ?_⟩
      · by_cases hi : N ≤ i
        · have hdef : vhat' i = (Nat.sub_add_cancel hi) ▸ vhat (i - N) := by
            simp only [vhat', hi, ↓reduceDIte]
          rw [hdef, eq_rec_mapV seq (Nat.sub_add_cancel hi) (vhat (i - N))]
          exact hmap (i - N)
        · have hdef : vhat' i = ((seq i).mapV_surjective v).choose := by
            simp only [vhat', hi, ↓reduceDIte]
          rw [hdef]
          exact ((seq i).mapV_surjective v).choose_spec
      · rw [eventually_atTop]
        obtain ⟨K, hK⟩ := eventually_atTop.mp (htail g hg)
        refine ⟨K + N, fun i hi ↦ ?_⟩
        have hNi : N ≤ i := Nat.le_trans (Nat.le_add_left N K) hi
        have hdef : vhat' i = (Nat.sub_add_cancel hNi) ▸ vhat (i - N) := by
          simp only [vhat', hNi, ↓reduceDIte]
        rw [hdef, eq_rec_stabilizer_mapV seq (Nat.sub_add_cancel hNi) (vhat (i - N))]
        exact hK (i - N) (Nat.le_sub_of_add_le hi)
  · intro ⟨hE, hV⟩
    refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨ehat, hmap, htail⟩ := hE e
      refine ⟨fun i ↦ ehat (i + N), fun i ↦ hmap (i + N), fun g hg ↦ ?_⟩
      obtain ⟨K, hK⟩ := eventually_atTop.mp (htail g hg)
      exact eventually_atTop.mpr ⟨K, fun i hi ↦ hK (i + N) (hi.trans (Nat.le_add_right i N))⟩
    · obtain ⟨vhat, hmap, htail⟩ := hV v
      refine ⟨fun i ↦ vhat (i + N), fun i ↦ hmap (i + N), fun g hg ↦ ?_⟩
      obtain ⟨K, hK⟩ := eventually_atTop.mp (htail g hg)
      exact eventually_atTop.mpr ⟨K, fun i hi ↦ hK (i + N) (hi.trans (Nat.le_add_right i N))⟩

/-- The constant sequence of identity strong covers converges to $(H, \phi, S)$. -/
theorem convergesTo_const_refl {G : Type uG} [_root_.Group G] {H : Type uH} [_root_.Group H]
    (φ : G →* H) (S : TauCeti.GTree.{uS, vS} H) :
    ConvergesTo (fun _ : ℕ ↦ StrongCover.refl φ S) := by
  constructor
  · intro e
    refine ⟨fun _ ↦ e, fun _ ↦ by simp [StrongCover.refl], fun g hg ↦ ?_⟩
    exact Eventually.of_forall fun _ ↦ ⟨g, hg, rfl⟩
  · intro v
    refine ⟨fun _ ↦ v, fun _ ↦ by simp [StrongCover.refl], fun g hg ↦ ?_⟩
    exact Eventually.of_forall fun _ ↦ ⟨g, hg, rfl⟩

end StrongCoverSeq

end StrongCover

/-! ### 4. Examples and Obstructions -/

section Examples

private theorem not_surjective_nat_cantorZ2
    (f : ℕ → (ℕ → Multiplicative (ZMod 2))) : ¬ Function.Surjective f := by
  intro hsurj
  let g : ℕ → Multiplicative (ZMod 2) :=
    fun n ↦ if f n n = 1 then Multiplicative.ofAdd (1 : ZMod 2) else 1
  obtain ⟨k, hk⟩ := hsurj g
  have hkk : f k k = g k := congrFun hk k
  by_cases h1 : f k k = 1
  · simp only [g, h1, ↓reduceIte] at hkk
    have h01 : (0 : ZMod 2) = 1 := by
      have h := congrArg Multiplicative.toAdd hkk
      change (0 : ZMod 2) = (1 : ZMod 2) at h
      exact h
    exact absurd h01 (by decide)
  · simp only [g, h1, ↓reduceIte] at hkk

private theorem countable_freeGroup_fin (n : ℕ) : Countable (FreeGroup (Fin n)) := by
  have hsurj : Function.Surjective (FreeGroup.mk : List (Fin n × Bool) → FreeGroup (Fin n)) :=
    Quot.mk_surjective
  exact hsurj.countable

private theorem not_isFinitelyPresented_cantorZ2 :
    ¬ _root_.Group.IsFinitelyPresented (ℕ → Multiplicative (ZMod 2)) := by
  intro hfp
  obtain ⟨n, φ, hφsurj, -⟩ := hfp.out
  have _ : Countable (FreeGroup (Fin n)) := countable_freeGroup_fin n
  have _ : Countable (ℕ → Multiplicative (ZMod 2)) := hφsurj.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Multiplicative (ZMod 2))
  exact not_surjective_nat_cantorZ2 e he

private def tailSubgroup (i : ℕ) : Subgroup (ℕ → Multiplicative (ZMod 2)) where
  carrier := {f | ∀ n, i ≤ n → f n = 1}
  mul_mem' ha hb n hn := by simp [ha n hn, hb n hn]
  one_mem' _ _ := rfl
  inv_mem' ha n hn := by simp [ha n hn]

private instance tailSubgroup_normal (i : ℕ) : (tailSubgroup i).Normal where
  conj_mem a ha b n hn := by simp [ha n hn]

/-- `PaperLib.Group.MarkedBy.IsInfiniteDescendingSeq` is inhabited on the infinite product
$\mathbb{N} \to \mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$. -/
theorem exists_isInfiniteDescendingSeq_cantorZ2 :
    ∃ seq : ℕ → _root_.Group.MarkedBy (ℕ → Multiplicative (ZMod 2)),
      MarkedBy.IsInfiniteDescendingSeq ⊥ seq := by
  let seq : ℕ → _root_.Group.MarkedBy (ℕ → Multiplicative (ZMod 2)) := fun i ↦ ⟨tailSubgroup i⟩
  refine ⟨seq, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · ext f
    simp only [seq, _root_.Group.MarkedBy.ker_bot, Subgroup.mem_bot]
    exact ⟨fun hf ↦ funext fun n ↦ hf n (Nat.zero_le n), fun hf _ _ ↦ by simp [hf]⟩
  · rw [_root_.Group.MarkedBy.covers_iff]
    intro f hf n hn
    exact hf n (Nat.le_of_succ_le hn)
  · intro heq
    let g : ℕ → Multiplicative (ZMod 2) :=
      fun n ↦ if n = i then Multiplicative.ofAdd (1 : ZMod 2) else 1
    have hg1 : g ∈ (seq (i + 1)).ker := fun n hn ↦ by
      have hne : n ≠ i := by omega
      simp [g, hne]
    have hg0 : g ∈ (seq i).ker := heq ▸ hg1
    have hgi : g i = 1 := hg0 i le_rfl
    simp only [g, ↓reduceIte] at hgi
    have h10 : (1 : ZMod 2) = 0 := by simpa using congrArg Multiplicative.toAdd hgi
    exact absurd h10 (by decide)

/-- No infinite descending sequence starts at `⊤ : MarkedBy G`. -/
theorem not_exists_isInfiniteDescendingSeq_top (G : Type u) [_root_.Group G] :
    ¬ ∃ seq : ℕ → _root_.Group.MarkedBy G, MarkedBy.IsInfiniteDescendingSeq ⊤ seq := by
  rintro ⟨seq, h0, hstep⟩
  obtain ⟨hcov, hne⟩ := hstep 0
  rw [h0] at hcov hne
  exact hne (_root_.Group.MarkedBy.covers_antisymm hcov
    (_root_.Group.MarkedBy.covers_top_right (seq 1)))

/-- On the uncountable group $\mathbb{N} \to \mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$,
the full marking `⊤` fails the factorization property over the universal filtration. -/
theorem not_hasFactorizationProperty_top_cantorZ2 :
    ¬ MarkedBy.HasFactorizationProperty (fun _ ↦ Set.univ)
      (⊤ : _root_.Group.MarkedBy (ℕ → Multiplicative (ZMod 2))) := by
  rintro ⟨W, K, -, hcov⟩
  let N : Subgroup (ℕ → Multiplicative (ZMod 2)) := Subgroup.closure (W : Set _)
  have _ : N.Normal := ⟨fun a ha b ↦ by simpa [mul_comm, mul_assoc] using ha⟩
  have hWN : ∀ w ∈ W, w ∈ N := fun w hw ↦ Subgroup.subset_closure hw
  have htop : (⊤ : _root_.Group.MarkedBy (ℕ → Multiplicative (ZMod 2))).Covers ⟨N⟩ :=
    hcov K le_rfl ⟨N⟩ trivial hWN
  have hNeq : N = ⊤ := eq_top_iff.mpr (_root_.Group.MarkedBy.covers_iff.mp htop)
  let f : FreeGroup W →* (ℕ → Multiplicative (ZMod 2)) := FreeGroup.lift (fun s : W ↦ (s : _))
  have hsurj : Function.Surjective f := by
    intro x
    have hx : x ∈ N := hNeq.symm ▸ Subgroup.mem_top x
    have hle : N ≤ f.range :=
      (Subgroup.closure_le f.range).mpr fun w hw ↦ ⟨FreeGroup.of ⟨w, hw⟩, by simp [f]⟩
    exact hle hx
  have _ : Countable (FreeGroup W) :=
    (Quot.mk_surjective : Function.Surjective (FreeGroup.mk : List (W × Bool) → _)).countable
  have _ : Countable (ℕ → Multiplicative (ZMod 2)) := hsurj.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Multiplicative (ZMod 2))
  exact not_surjective_nat_cantorZ2 e he

/-- `Multiplicative ℤ` is not fully residually trivial. -/
theorem not_isFullyResidually_subsingleton_int :
    ¬ IsFullyResidually (fun _ (H : Type) [_root_.Group H] ↦ Subsingleton H)
      (Multiplicative ℤ) := by
  intro h
  obtain ⟨H, _, hsub, φ, hinj⟩ :=
    h ({1, Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)) 0
  have heq : φ 1 = φ (Multiplicative.ofAdd (1 : ℤ)) := Subsingleton.elim _ _
  have h1 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd (1 : ℤ) :=
    hinj (by simp) (by simp) heq
  have h01 : (0 : ℤ) = 1 := by simpa using congrArg Multiplicative.toAdd h1
  exact zero_ne_one h01

private def finsuppZ2Subgroup : Subgroup (ℕ → Multiplicative (ZMod 2)) where
  carrier := {f | Set.Finite {n | f n ≠ 1}}
  mul_mem' {a b} ha hb := (ha.union hb).subset fun n hn ↦ by
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, ne_eq] at hn
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hn (by simp [h.1, h.2])
  one_mem' := by simp
  inv_mem' {a} ha := ha.subset fun n hn ↦ by
    simp only [Set.mem_ofPred_eq, Pi.inv_apply, inv_ne_one] at hn ⊢
    exact hn

private def finsuppBasis (i : ℕ) : finsuppZ2Subgroup :=
  ⟨fun n ↦ if n = i then Multiplicative.ofAdd (1 : ZMod 2) else 1,
    ((Set.finite_singleton i).subset fun n hn ↦ by
      simp only [Set.mem_ofPred_eq, ne_eq, Set.mem_singleton_iff] at hn ⊢
      by_contra hne
      simp [hne] at hn)⟩

private theorem finsuppBasis_apply_self (i : ℕ) :
    (finsuppBasis i).1 i = Multiplicative.ofAdd (1 : ZMod 2) := by
  simp [finsuppBasis]

private theorem finsuppBasis_apply_of_ne {i j : ℕ} (h : j ≠ i) :
    (finsuppBasis i).1 j = 1 := by
  simp [finsuppBasis, h]

private theorem zmod2_mul_self_eq_one (x : Multiplicative (ZMod 2)) : x * x = 1 := by
  rcases Multiplicative.ofAdd.surjective x with ⟨a, rfl⟩
  fin_cases a <;> decide

private theorem finsuppZ2_eventually_eq_one (g : finsuppZ2Subgroup) :
    ∃ N : ℕ, ∀ n, N ≤ n → g.1 n = 1 := by
  obtain ⟨N, hN⟩ := g.2.bddAbove
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  by_contra hne
  have hle : n ≤ N := hN hne
  omega

private theorem exists_nat_ge_forall_eq_one (W : Finset finsuppZ2Subgroup) (K : ℕ) :
    ∃ N : ℕ, K ≤ N ∧ ∀ w ∈ W, ∀ n, N ≤ n → w.1 n = 1 := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨K, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert w W _ ih =>
    obtain ⟨N₁, hKN₁, hW₁⟩ := ih
    obtain ⟨N₂, hN₂⟩ := finsuppZ2_eventually_eq_one w
    refine ⟨max N₁ N₂, le_trans hKN₁ (le_max_left _ _), fun u hu n hn ↦ ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | huW
    · exact hN₂ n (le_trans (le_max_right _ _) hn)
    · exact hW₁ u huW n (le_trans (le_max_left _ _) hn)

private def transvectionZ2 (k : ℕ) : MulAut finsuppZ2Subgroup :=
  let toFun : finsuppZ2Subgroup → finsuppZ2Subgroup := fun g ↦
    ⟨fun i ↦ if i = k + 2 then g.1 1 * g.1 (k + 2) else g.1 i,
      ((g.2.union (Set.finite_singleton (k + 2))).subset fun i hi ↦ by
        simp only [Set.mem_ofPred_eq, ne_eq, Set.mem_union, Set.mem_singleton_iff] at hi ⊢
        by_cases hik : i = k + 2
        · exact Or.inr hik
        · simp only [hik, ↓reduceIte] at hi
          exact Or.inl hi)⟩
  have hinv : ∀ g : finsuppZ2Subgroup, toFun (toFun g) = g := fun g ↦ by
    ext i
    by_cases hik : i = k + 2
    · have h1ne : (1 : ℕ) ≠ k + 2 := by omega
      simp only [toFun, hik, ↓reduceIte, h1ne, ← mul_assoc, zmod2_mul_self_eq_one, one_mul]
    · simp only [toFun, hik, ↓reduceIte]
  { toFun := toFun
    invFun := toFun
    left_inv := hinv
    right_inv := hinv
    map_mul' := fun a b ↦ by
      ext i
      by_cases hik : i = k + 2
      · simp only [toFun, hik, ↓reduceIte, Subgroup.coe_mul, Pi.mul_apply]
        rw [mul_mul_mul_comm]
      · simp only [toFun, hik, ↓reduceIte, Subgroup.coe_mul, Pi.mul_apply] }

private theorem transvectionZ2_apply_zero (k : ℕ) (g : finsuppZ2Subgroup) :
    (transvectionZ2 k g).1 0 = g.1 0 := by
  simp [transvectionZ2]

private theorem transvectionZ2_apply_one (k : ℕ) (g : finsuppZ2Subgroup) :
    (transvectionZ2 k g).1 1 = g.1 1 := by
  simp [transvectionZ2]

private theorem transvectionZ2_apply_add_two (k : ℕ) (g : finsuppZ2Subgroup) :
    (transvectionZ2 k g).1 (k + 2) = g.1 1 * g.1 (k + 2) := by
  simp [transvectionZ2]

private def finsuppShortenMSubgroup : Subgroup finsuppZ2Subgroup where
  carrier := {g : finsuppZ2Subgroup | g.1 0 = 1 ∧ g.1 1 = 1}
  mul_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private instance finsuppShortenMSubgroup_normal : finsuppShortenMSubgroup.Normal where
  conj_mem a ha b := by simpa [mul_comm, mul_assoc] using ha

private def finsuppShortenM : _root_.Group.MarkedBy finsuppZ2Subgroup :=
  ⟨finsuppShortenMSubgroup⟩

private def finsuppShortenSeqSubgroup (k : ℕ) : Subgroup finsuppZ2Subgroup where
  carrier := {g : finsuppZ2Subgroup | g.1 0 = 1 ∧ g.1 1 = g.1 (k + 2)}
  mul_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private instance finsuppShortenSeqSubgroup_normal (k : ℕ) :
    (finsuppShortenSeqSubgroup k).Normal where
  conj_mem a ha b := by simpa [mul_comm, mul_assoc] using ha

private def finsuppShortenSeq (k : ℕ) : _root_.Group.MarkedBy finsuppZ2Subgroup :=
  ⟨finsuppShortenSeqSubgroup k⟩

private def finsuppShortenM'Subgroup : Subgroup finsuppZ2Subgroup where
  carrier := {g : finsuppZ2Subgroup | g.1 0 = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Pi.mul_apply] at ha hb ⊢
    simp [ha, hb]
  one_mem' := rfl
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_inv, Pi.inv_apply] at ha ⊢
    simp [ha]

private instance finsuppShortenM'Subgroup_normal : finsuppShortenM'Subgroup.Normal where
  conj_mem a ha b := by simpa [mul_comm, mul_assoc] using ha

private def finsuppShortenM' : _root_.Group.MarkedBy finsuppZ2Subgroup :=
  ⟨finsuppShortenM'Subgroup⟩

private def finsuppTailSubgroup (k : ℕ) : Subgroup finsuppZ2Subgroup where
  carrier := {g : finsuppZ2Subgroup | ∀ n, k ≤ n → g.1 n = 1}
  mul_mem' ha hb n hn := by simp [ha n hn, hb n hn]
  one_mem' _ _ := rfl
  inv_mem' ha n hn := by simp [ha n hn]

private instance finsuppTailSubgroup_normal (k : ℕ) : (finsuppTailSubgroup k).Normal where
  conj_mem a ha b n hn := by simp [ha n hn]

private def finsuppIndexTwoTailSubgroup (k : ℕ) : Subgroup finsuppZ2Subgroup where
  carrier := {g : finsuppZ2Subgroup | g.1 0 = 1 ∧ g.1 (k + 1) = 1}
  mul_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private instance finsuppIndexTwoTailSubgroup_normal (k : ℕ) :
    (finsuppIndexTwoTailSubgroup k).Normal where
  conj_mem a ha b := by simpa [mul_comm, mul_assoc] using ha

/-- On the finitely supported direct sum
$A_0 = \bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$, there exist an antitone filtration
$\mathcal{F}$ and a sequence $f_k \to M$ such that $M$ fails the factorization property (and fails
shortenability for $\mathrm{Mod} = \bot$), yet $f$ is shortenable relative to $\mathrm{Mod} = \top$
into a proper quotient of $M$. -/
theorem exists_isShortenableSeq_not_hasFactorizationProperty :
    ∃ (G : Type) (_ : _root_.Group G) (ℱ : ℕ → Set (_root_.Group.MarkedBy G))
      (f : ℕ → _root_.Group.MarkedBy G) (M : _root_.Group.MarkedBy G),
      _root_.Group.MarkedBy.IsFiltration ℱ ∧
      (∀ k, f k ∈ ℱ k) ∧
      Tendsto f atTop (𝓝 M) ∧
      ¬ MarkedBy.HasFactorizationProperty ℱ M ∧
      ¬ MarkedBy.IsShortenableSeq ℱ ⊥ f M ∧
      MarkedBy.IsShortenableSeq ℱ ⊤ f M := by
  let ℱ : ℕ → Set (_root_.Group.MarkedBy finsuppZ2Subgroup) := fun _ ↦ Set.univ
  have hℱ : _root_.Group.MarkedBy.IsFiltration ℱ :=
    _root_.Group.MarkedBy.isFiltration_iff.mpr fun _ _ _ _ h ↦ h
  have hf_mem : ∀ k, finsuppShortenSeq k ∈ ℱ k := fun _ ↦ trivial
  have htend : Tendsto finsuppShortenSeq atTop (𝓝 finsuppShortenM) := by
    rw [_root_.Group.MarkedBy.tendsto_nhds_iff]
    intro g
    obtain ⟨N, hN⟩ := finsuppZ2_eventually_eq_one g
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hgk : g.1 (k + 2) = 1 := hN (k + 2) (by omega)
    change (g.1 0 = 1 ∧ g.1 1 = g.1 (k + 2)) ↔ (g.1 0 = 1 ∧ g.1 1 = 1)
    rw [hgk]
  have hnotcov : ∀ k, ¬ finsuppShortenM.Covers (finsuppShortenSeq k) := by
    intro k hcov
    have hmem : finsuppBasis (k + 2) ∈ finsuppShortenM.ker :=
      ⟨finsuppBasis_apply_of_ne (by omega), finsuppBasis_apply_of_ne (by omega)⟩
    have h1 : (finsuppBasis (k + 2)).1 1 = (finsuppBasis (k + 2)).1 (k + 2) :=
      ((_root_.Group.MarkedBy.covers_iff.mp hcov) hmem).2
    rw [finsuppBasis_apply_of_ne (by omega), finsuppBasis_apply_self] at h1
    exact absurd (by simpa using congrArg Multiplicative.toAdd h1 : (0 : ZMod 2) = 1) (by decide)
  have hnotfac : ¬ MarkedBy.HasFactorizationProperty ℱ finsuppShortenM := by
    rintro ⟨W, K, hWM, hcov⟩
    obtain ⟨N, hKN, hWN⟩ := exists_nat_ge_forall_eq_one W K
    exact hnotcov N (hcov N hKN (finsuppShortenSeq N) trivial fun w hw ↦
      ⟨(hWM w hw).1, (hWM w hw).2.trans (hWN w hw (N + 2) (by omega)).symm⟩)
  have hnotbot : ¬ MarkedBy.IsShortenableSeq ℱ ⊥ finsuppShortenSeq finsuppShortenM := by
    rintro ⟨r, α, M', hr, hα, -, -, htend', -, hdisj⟩
    have hfun : (fun k ↦ (finsuppShortenSeq (r k)).pullbackMarking (α k).toMonoidHom) =
        fun k ↦ finsuppShortenSeq (r k) := funext fun k ↦ by
      have h1 : (α k).toMonoidHom = MonoidHom.id finsuppZ2Subgroup := by
        rw [Subgroup.mem_bot.mp (hα k)]; rfl
      rw [h1, _root_.Group.MarkedBy.pullbackMarking_id]
    rw [hfun] at htend'
    have hMeq : M' = finsuppShortenM :=
      tendsto_nhds_unique htend' (htend.comp hr.tendsto_atTop)
    rcases hdisj with hne | hev
    · exact hne hMeq
    · obtain ⟨k, hk⟩ := hev.exists
      exact hnotcov (r k) hk
  have hshort : MarkedBy.IsShortenableSeq ℱ ⊤ finsuppShortenSeq finsuppShortenM := by
    refine ⟨id, transvectionZ2, finsuppShortenM', strictMono_id, fun _ ↦ Subgroup.mem_top _,
      ?_, fun _ ↦ trivial, ?_, _root_.Group.MarkedBy.covers_iff.mpr fun g hg ↦ hg.1, Or.inl ?_⟩
    · intro k
      rw [MarkedBy.mem_autStabilizer_iff]
      ext g
      simp only [_root_.Group.MarkedBy.mem_pullbackMarking_ker_iff]
      change ((transvectionZ2 k g).1 0 = 1 ∧ (transvectionZ2 k g).1 1 = 1) ↔
        (g.1 0 = 1 ∧ g.1 1 = 1)
      rw [transvectionZ2_apply_zero, transvectionZ2_apply_one]
    · rw [_root_.Group.MarkedBy.tendsto_nhds_iff]
      intro g
      obtain ⟨N, hN⟩ := finsuppZ2_eventually_eq_one g
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      simp only [_root_.Group.MarkedBy.mem_pullbackMarking_ker_iff]
      change ((transvectionZ2 k g).1 0 = 1 ∧
          (transvectionZ2 k g).1 1 = (transvectionZ2 k g).1 (k + 2)) ↔ g.1 0 = 1
      rw [transvectionZ2_apply_zero, transvectionZ2_apply_one, transvectionZ2_apply_add_two,
        hN (k + 2) (by omega), mul_one]
      exact ⟨fun h ↦ h.1, fun h0 ↦ ⟨h0, rfl⟩⟩
    · intro heq
      have h1 : finsuppBasis 1 ∈ finsuppShortenM'.ker := finsuppBasis_apply_of_ne (by decide)
      have h1eq : (finsuppBasis 1).1 1 = 1 := (heq ▸ h1).2
      rw [finsuppBasis_apply_self] at h1eq
      exact absurd (by simpa using congrArg Multiplicative.toAdd h1eq : (1 : ZMod 2) = 0)
        (by decide)
  exact ⟨finsuppZ2Subgroup, inferInstance, ℱ, finsuppShortenSeq, finsuppShortenM,
    hℱ, hf_mem, htend, hnotfac, hnotbot, hshort⟩

/-- There exists a group $G$ whose full-kernel marking `⊤` is not shortenable over the universal
filtration for any subgroup `Mod ≤ MulAut G`. -/
theorem not_isShortenable_top_exists :
    ∃ (G : Type) (_ : _root_.Group G), ∀ Mod : Subgroup (MulAut G),
      ¬ MarkedBy.IsShortenable (fun _ ↦ Set.univ) Mod (⊤ : _root_.Group.MarkedBy G) := by
  refine ⟨finsuppZ2Subgroup, inferInstance, fun Mod h ↦ ?_⟩
  let f : ℕ → _root_.Group.MarkedBy finsuppZ2Subgroup := fun k ↦ ⟨finsuppTailSubgroup k⟩
  have htend : Tendsto f atTop (𝓝 (⊤ : _root_.Group.MarkedBy finsuppZ2Subgroup)) := by
    rw [_root_.Group.MarkedBy.tendsto_nhds_iff]
    intro g
    obtain ⟨N, hN⟩ := finsuppZ2_eventually_eq_one g
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    simp only [_root_.Group.MarkedBy.ker_top, Subgroup.mem_top, iff_true]
    exact fun n hn ↦ hN n (le_trans hk hn)
  obtain ⟨r, α, M', -, -, -, -, -, hcov, hdisj⟩ := h f (fun _ ↦ trivial) htend
  have hM' : M' = ⊤ :=
    (_root_.Group.MarkedBy.covers_antisymm hcov
      (_root_.Group.MarkedBy.covers_top_right M')).symm
  rcases hdisj with hne | hev
  · exact hne hM'
  · obtain ⟨k, hk⟩ := hev.exists
    have hmem : finsuppBasis (r k) ∈ (⊤ : _root_.Group.MarkedBy finsuppZ2Subgroup).ker := trivial
    have h1 : (finsuppBasis (r k)).1 (r k) = 1 :=
      ((_root_.Group.MarkedBy.covers_iff.mp hk) hmem) (r k) le_rfl
    rw [finsuppBasis_apply_self] at h1
    exact absurd (by simpa using congrArg Multiplicative.toAdd h1 : (1 : ZMod 2) = 0) (by decide)

/-- There exist a group $G$ and a proper, non-trivial marking $M \notin \{\bot, \top\}$ of $G$
that is not shortenable over the universal filtration for any $\mathrm{Mod} \le \mathrm{Aut}(G)$. -/
theorem not_isShortenable_proper_exists :
    ∃ (G : Type) (_ : _root_.Group G) (M : _root_.Group.MarkedBy G),
      M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ Mod : Subgroup (MulAut G),
        ¬ MarkedBy.IsShortenable (fun _ ↦ Set.univ) Mod M := by
  refine ⟨finsuppZ2Subgroup, inferInstance, finsuppShortenM', ?_, ?_, fun Mod h ↦ ?_⟩
  · intro heq
    have h1 : finsuppBasis 1 ∈ finsuppShortenM'.ker := finsuppBasis_apply_of_ne (by decide)
    rw [heq, _root_.Group.MarkedBy.ker_bot, Subgroup.mem_bot] at h1
    have h1eq : (finsuppBasis 1).1 1 = 1 := congrArg (fun x : finsuppZ2Subgroup ↦ x.1 1) h1
    rw [finsuppBasis_apply_self] at h1eq
    exact absurd (by simpa using congrArg Multiplicative.toAdd h1eq : (1 : ZMod 2) = 0) (by decide)
  · intro heq
    have h0 : finsuppBasis 0 ∈ (⊤ : _root_.Group.MarkedBy finsuppZ2Subgroup).ker := trivial
    rw [← heq] at h0
    have h0eq : (finsuppBasis 0).1 0 = 1 := h0
    rw [finsuppBasis_apply_self] at h0eq
    exact absurd (by simpa using congrArg Multiplicative.toAdd h0eq : (1 : ZMod 2) = 0) (by decide)
  let f : ℕ → _root_.Group.MarkedBy finsuppZ2Subgroup :=
    fun k ↦ ⟨finsuppIndexTwoTailSubgroup k⟩
  have htend : Tendsto f atTop (𝓝 finsuppShortenM') := by
    rw [_root_.Group.MarkedBy.tendsto_nhds_iff]
    intro g
    obtain ⟨N, hN⟩ := finsuppZ2_eventually_eq_one g
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hgk : g.1 (k + 1) = 1 := hN (k + 1) (by omega)
    change (g.1 0 = 1 ∧ g.1 (k + 1) = 1) ↔ g.1 0 = 1
    simp [hgk]
  obtain ⟨r, α, M', -, -, hαStab, -, htend', hcov, hdisj⟩ := h f (fun _ ↦ trivial) htend
  rcases hdisj with hne | hev
  · have he0_mem : finsuppBasis 0 ∈ M'.ker := by
      have hlt : finsuppShortenM'.ker < M'.ker := by
        refine lt_of_le_of_ne (_root_.Group.MarkedBy.covers_iff.mp hcov) fun heq ↦ hne ?_
        ext x
        simp [heq]
      obtain ⟨g, hgM', hgM⟩ := IsConcreteLE.exists_of_lt hlt
      have hg0 : g.1 0 ≠ 1 := hgM
      obtain ⟨z, hz⟩ := Multiplicative.ofAdd.surjective (g.1 0)
      have hgx : g.1 0 = Multiplicative.ofAdd (1 : ZMod 2) := by
        fin_cases z
        · exact absurd hz.symm hg0
        · exact hz.symm
      have hprod : g * finsuppBasis 0 ∈ finsuppShortenM'.ker := by
        change (g * finsuppBasis 0).1 0 = 1
        simp only [Subgroup.coe_mul, Pi.mul_apply, hgx, finsuppBasis_apply_self]
        decide
      have hprod' : g * finsuppBasis 0 ∈ M'.ker :=
        (_root_.Group.MarkedBy.covers_iff.mp hcov) hprod
      simpa using M'.ker.mul_mem (M'.ker.inv_mem hgM') hprod'
    have hnbhd : M'.basicNbhd {finsuppBasis 0} ∈ 𝓝 M' :=
      (_root_.Group.MarkedBy.isClopen_basicNbhd M' {finsuppBasis 0}).isOpen.mem_nhds
        (_root_.Group.MarkedBy.mem_basicNbhd_self M' {finsuppBasis 0})
    have hev0 : ∀ᶠ k in atTop,
        ((f (r k)).pullbackMarking (α k).toMonoidHom) ∈ M'.basicNbhd {finsuppBasis 0} :=
      htend' hnbhd
    obtain ⟨k, hk⟩ := hev0.exists
    have hmem' : finsuppBasis 0 ∈ ((f (r k)).pullbackMarking (α k).toMonoidHom).ker :=
      (_root_.Group.MarkedBy.mem_basicNbhd_iff.mp hk (finsuppBasis 0) (by simp)).mpr he0_mem
    rw [_root_.Group.MarkedBy.mem_pullbackMarking_ker_iff] at hmem'
    have h0_mem : finsuppBasis 0 ∈ finsuppShortenM'.ker := by
      have hstab : finsuppShortenM'.pullbackMarking (α k).toMonoidHom = finsuppShortenM' :=
        hαStab k
      rw [← hstab, _root_.Group.MarkedBy.mem_pullbackMarking_ker_iff]
      exact hmem'.1
    have h0_eq : (finsuppBasis 0).1 0 = 1 := h0_mem
    rw [finsuppBasis_apply_self] at h0_eq
    exact absurd (by simpa using congrArg Multiplicative.toAdd h0_eq : (1 : ZMod 2) = 0) (by decide)
  · obtain ⟨k, hk⟩ := hev.exists
    have hmem : finsuppBasis (r k + 1) ∈ finsuppShortenM'.ker :=
      finsuppBasis_apply_of_ne (by omega)
    have h1 : (finsuppBasis (r k + 1)).1 (r k + 1) = 1 :=
      ((_root_.Group.MarkedBy.covers_iff.mp hk) hmem).2
    rw [finsuppBasis_apply_self] at h1
    exact absurd (by simpa using congrArg Multiplicative.toAdd h1 : (1 : ZMod 2) = 0) (by decide)

private def segmentSerreGraph : SerreGraph.{0, 0} where
  V := Bool
  E := Bool
  src b := b
  rev b := !b
  rev_rev b := Bool.not_not b
  rev_ne b := Bool.not_ne_self b

private theorem segmentSerreGraph_isTree : segmentSerreGraph.IsTree := by
  rw [SerreGraph.isTree_iff]
  refine ⟨?_, ?_⟩
  · refine (SerreGraph.connected_iff _).mpr ⟨⟨false⟩,
      (SerreGraph.preconnected_iff _).mpr fun a b ↦ ?_⟩
    cases a <;> cases b
    · exact ⟨.nil⟩
    · exact ⟨Quiver.Hom.toPath ⟨false, rfl, rfl⟩⟩
    · exact ⟨Quiver.Hom.toPath ⟨true, rfl, rfl⟩⟩
    · exact ⟨.nil⟩
  · rw [SerreGraph.isAcyclic_iff]
    intro a p hp
    cases p with
    | nil => rfl
    | @cons b _ q e =>
        cases q with
        | nil =>
            have h1 : a = e.1 := e.2.1.symm
            have h2 : a = !e.1 := e.2.2.symm
            exact absurd (h1.symm.trans h2) (Bool.not_ne_self e.1).symm
        | @cons c _ r f =>
            rw [SerreGraph.Path.isReduced_cons_cons] at hp
            have hs : e.1 = b := e.2.1
            have ht : (!f.1) = b := f.2.2
            have hrev : e.1 = segmentSerreGraph.rev f.1 := hs.trans ht.symm
            exact (hp.2 hrev).elim

private def trivialSegmentGTree (H : Type u) [_root_.Group H] : TauCeti.GTree.{0, 0} H where
  toSerreGraph := segmentSerreGraph
  isTree := segmentSerreGraph_isTree
  action := 1
  action_smul_ne_rev _ e := (Bool.not_ne_self e).symm

private def starSerreGraph (H : Type u) : SerreGraph.{u, u} where
  V := Option H
  E := H × Bool
  src e := if e.2 then some e.1 else none
  rev e := (e.1, !e.2)
  rev_rev e := Prod.ext rfl (Bool.not_not e.2)
  rev_ne e h := Bool.not_ne_self e.2 (congrArg Prod.snd h)

private theorem starSerreGraph_isTree (H : Type u) : (starSerreGraph H).IsTree := by
  rw [SerreGraph.isTree_iff]
  refine ⟨?_, ?_⟩
  · refine (SerreGraph.connected_iff _).mpr ⟨⟨none⟩,
      (SerreGraph.preconnected_iff _).mpr fun a b ↦ ?_⟩
    have toNone : ∀ x : (starSerreGraph H).V, Nonempty ((starSerreGraph H).Path x none)
      | none => ⟨.nil⟩
      | some h => ⟨Quiver.Hom.toPath ⟨(h, true), rfl, rfl⟩⟩
    have fromNone : ∀ y : (starSerreGraph H).V, Nonempty ((starSerreGraph H).Path none y)
      | none => ⟨.nil⟩
      | some h => ⟨Quiver.Hom.toPath ⟨(h, false), rfl, rfl⟩⟩
    exact ⟨(toNone a).some.comp (fromNone b).some⟩
  · rw [SerreGraph.isAcyclic_iff]
    intro a p hp
    let V := (starSerreGraph H).V
    let outDart (h : H) : @Quiver.Hom V _ none (some h) := ⟨(h, false), rfl, rfl⟩
    let inDart (h : H) : @Quiver.Hom V _ (some h) none := ⟨(h, true), rfl, rfl⟩
    have aux : ∀ {u v : V} (q : (starSerreGraph H).Path u v),
        SerreGraph.Path.IsReduced (starSerreGraph H) q →
        (∃ huv : u = v, q = Quiver.Path.nil.cast rfl huv) ∨
        (∃ (h : H) (hu : u = (none : V)) (hv : v = (some h : V)),
          q = (Quiver.Hom.toPath (outDart h)).cast hu.symm hv.symm) ∨
        (∃ (h : H) (hu : u = (some h : V)) (hv : v = (none : V)),
          q = (Quiver.Hom.toPath (inDart h)).cast hu.symm hv.symm) ∨
        (∃ (h₁ h₂ : H) (hu : u = (some h₁ : V)) (hv : v = (some h₂ : V)), h₁ ≠ h₂ ∧
          q = ((Quiver.Hom.toPath (inDart h₁)).cons (outDart h₂)).cast hu.symm hv.symm) := by
      intro u v q hq
      induction q with
      | nil => exact Or.inl ⟨rfl, rfl⟩
      | @cons w z r e ih =>
          rcases ih (hq.of_cons) with ⟨huw, hr⟩ | ⟨h, hu, hw, hr⟩ | ⟨h, hu, hw, hr⟩ |
            ⟨h₁, h₂, hu, hw, _, hr⟩
          · subst huw; subst hr
            rcases e with ⟨⟨h, dir⟩, hs, ht⟩
            cases dir
            · right; left
              exact ⟨h, hs.symm, ht.symm, by subst hs; subst ht; rfl⟩
            · right; right; left
              exact ⟨h, hs.symm, ht.symm, by subst hs; subst ht; rfl⟩
          · subst hu; subst hw; subst hr
            rcases e with ⟨⟨h', dir⟩, hs, ht⟩
            cases dir
            · cases hs
            · have hh : h' = h := Option.some.inj hs
              subst hh
              have hq' := (SerreGraph.Path.isReduced_cons_cons (starSerreGraph H)
                Quiver.Path.nil (outDart h') ⟨(h', true), hs, ht⟩).mp hq
              exact absurd rfl hq'.2
          · subst hu; subst hw; subst hr
            rcases e with ⟨⟨h', dir⟩, hs, ht⟩
            cases dir
            · have hq' := (SerreGraph.Path.isReduced_cons_cons (starSerreGraph H)
                Quiver.Path.nil (inDart h) ⟨(h', false), hs, ht⟩).mp hq
              have hne : h ≠ h' := fun heq ↦ hq'.2 (by subst heq; rfl)
              right; right; right
              exact ⟨h, h', rfl, ht.symm, hne, by subst ht; rfl⟩
            · cases hs
          · subst hu; subst hw; subst hr
            rcases e with ⟨⟨h', dir⟩, hs, ht⟩
            cases dir
            · cases hs
            · have hh : h' = h₂ := Option.some.inj hs
              subst hh
              have hq' := (SerreGraph.Path.isReduced_cons_cons (starSerreGraph H)
                (Quiver.Path.nil.cons (inDart h₁)) (outDart h') ⟨(h', true), hs, ht⟩).mp hq
              exact absurd rfl hq'.2
    rcases aux p hp with ⟨_, hnil⟩ | ⟨h, h1, h2, _⟩ | ⟨h, h1, h2, _⟩ | ⟨h₁, h₂, h1, h2, hne, _⟩
    · exact hnil
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · exact absurd (Option.some.inj (h1.symm.trans h2)) hne

private def starGTree (H : Type u) [_root_.Group H] : TauCeti.GTree.{u, u} H where
  toSerreGraph := starSerreGraph H
  isTree := starSerreGraph_isTree H
  action :=
    { toFun := fun g ↦
        { equivV :=
            { toFun := Option.map (g * ·)
              invFun := Option.map (g⁻¹ * ·)
              left_inv := fun x ↦ by
                cases x with
                | none => rfl
                | some a => exact congrArg some (inv_mul_cancel_left g a)
              right_inv := fun x ↦ by
                cases x with
                | none => rfl
                | some a => exact congrArg some (mul_inv_cancel_left g a) }
          equivE :=
            { toFun := fun e ↦ (g * e.1, e.2)
              invFun := fun e ↦ (g⁻¹ * e.1, e.2)
              left_inv := fun ⟨a, b⟩ ↦ Prod.ext (inv_mul_cancel_left g a) rfl
              right_inv := fun ⟨a, b⟩ ↦ Prod.ext (mul_inv_cancel_left g a) rfl }
          map_src := fun ⟨h, b⟩ ↦ by cases b <;> rfl
          map_rev := fun ⟨h, b⟩ ↦ rfl }
      map_one' := by
        apply SerreGraph.Iso.ext
        · intro x
          have h1 : (1 : (starSerreGraph H).Aut).equivV x = x :=
            (SerreGraph.Aut.smul_vertex_def 1 x).symm.trans (one_smul _ x)
          rw [h1]
          cases x with
          | none => rfl
          | some a => exact congrArg some (one_mul a)
        · intro x
          have h1 : (1 : (starSerreGraph H).Aut).equivE x = x :=
            (SerreGraph.Aut.smul_dart_def 1 x).symm.trans (one_smul _ x)
          rw [h1]
          cases x
          exact Prod.ext (one_mul _) rfl
      map_mul' := fun g₁ g₂ ↦ by
        apply SerreGraph.Iso.ext
        · intro x
          change Option.map ((g₁ * g₂) * ·) x = _
          rw [← SerreGraph.Aut.smul_vertex_def, mul_smul, SerreGraph.Aut.smul_vertex_def,
            SerreGraph.Aut.smul_vertex_def]
          cases x with
          | none => rfl
          | some a => exact congrArg some (mul_assoc g₁ g₂ a)
        · intro x
          change ((g₁ * g₂) * x.1, x.2) = _
          rw [← SerreGraph.Aut.smul_dart_def, mul_smul, SerreGraph.Aut.smul_dart_def,
            SerreGraph.Aut.smul_dart_def]
          cases x
          exact Prod.ext (mul_assoc g₁ g₂ _) rfl }
  action_smul_ne_rev g e h := Bool.not_ne_self e.2 (congrArg Prod.snd h).symm

private def cantorZ2StarStrongCover :
    StrongCover.{0, 0, 0, 0, 0, 0, 0}
      (MonoidHom.id (ℕ → Multiplicative (ZMod 2)))
      (trivialSegmentGTree (ℕ → Multiplicative (ZMod 2))) :=
  let A := ℕ → Multiplicative (ZMod 2)
  let S := trivialSegmentGTree A
  let Shat := starGTree A
  let f : Shat.toSerreGraph.Hom S.toSerreGraph :=
    { mapV := fun v ↦ match v with | none => false | some _ => true
      mapE := fun e ↦ e.2
      map_src := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      map_rev := fun ⟨_, _⟩ ↦ rfl }
  have hfV : ∀ (h : A) (v : Shat.V), f.mapV (h • v) = h • f.mapV v := fun _ v ↦ by
    cases v <;> rfl
  have hfE : ∀ (h : A) (e : Shat.E), f.mapE (h • e) = h • f.mapE e := fun _ ⟨_, _⟩ ↦ rfl
  { Hhat := A
    φhat := MonoidHom.id A
    Shat := Shat
    ζ := MonoidHom.id A
    ζ_surjective := Function.surjective_id
    ζ_comp_φhat := MonoidHom.id_comp _
    treeMap := f
    treeMap_mapV_smul := hfV
    treeMap_mapE_smul := hfE
    quotientMapV_bijective := by
      constructor
      · intro q₁ q₂ hq
        refine Quotient.inductionOn₂' q₁ q₂ (fun v₁ v₂ hq ↦ ?_) hq
        obtain ⟨g, hg⟩ := Quotient.exact' hq
        have hEq : f.mapV v₂ = f.mapV v₁ := hg
        cases v₁ with
        | none =>
            cases v₂ with
            | none => rfl
            | some _ => cases hEq
        | some a₁ =>
            cases v₂ with
            | none => cases hEq
            | some a₂ =>
                exact Quotient.sound' ⟨a₁ * a₂⁻¹, by
                  change Option.map ((a₁ * a₂⁻¹) * ·) (some a₂) = some a₁
                  simp⟩
      · intro q
        refine Quotient.inductionOn' q fun b ↦ ?_
        cases b
        · exact ⟨Quotient.mk'' (none : Shat.V), rfl⟩
        · exact ⟨Quotient.mk'' (some (1 : A) : Shat.V), rfl⟩
    quotientMapE_bijective := by
      constructor
      · intro q₁ q₂ hq
        refine Quotient.inductionOn₂' q₁ q₂ (fun e₁ e₂ hq ↦ ?_) hq
        obtain ⟨g, hg⟩ := Quotient.exact' hq
        have hEq : e₂.2 = e₁.2 := hg
        exact Quotient.sound' ⟨e₁.1 * e₂.1⁻¹, by
          change (e₁.1 * e₂.1⁻¹ * e₂.1, e₂.2) = e₁
          exact Prod.ext (inv_mul_cancel_right e₁.1 e₂.1) hEq⟩
      · intro q
        refine Quotient.inductionOn' q fun b ↦ ?_
        exact ⟨Quotient.mk'' ((1 : A), b), rfl⟩
    ζ_inj_on_edgeStab := fun e ↦ (MulAction.stabilizer A e).subtype_injective
    ζ_bij_on_fp_vertexStab := fun v hfp ↦ by
      exfalso
      have htop : MulAction.stabilizer A (f.mapV v) = ⊤ :=
        eq_top_iff.mpr fun _ _ ↦ rfl
      have heq : MulAction.stabilizer A (f.mapV v) ≃* A :=
        (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
      exact not_isFinitelyPresented_cantorZ2 (_root_.Group.IsFinitelyPresented.equiv heq)
    ζ_inj_on_abelian_vertexStab := fun v _ ↦
      (MulAction.stabilizer A v).subtype_injective }

/-- There exist a group $H$, a splitting $S$ of $H$, and a non-identity strong cover $C$ of
$(H, \mathrm{id}_H, S)$ whose constant sequence fails to converge to $(H, \mathrm{id}_H, S)$. -/
theorem exists_strongCover_const_not_convergesTo :
    ∃ (H : Type) (_ : _root_.Group H) (S : TauCeti.GTree.{0, 0} H)
      (C : StrongCover.{0, 0, 0, 0, 0, 0, 0} (MonoidHom.id H) S),
      ¬ StrongCoverSeq.ConvergesTo (fun _ : ℕ ↦ C) := by
  let A := ℕ → Multiplicative (ZMod 2)
  let S := trivialSegmentGTree A
  let C := cantorZ2StarStrongCover
  refine ⟨A, inferInstance, S, C, ?_⟩
  intro hconv
  let vTrue : S.V := true
  obtain ⟨vhat, hvhat_map, hvhat_tail⟩ := hconv.2 vTrue
  let g₁ : A := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
  have hg₁_mem : g₁ ∈ MulAction.stabilizer A vTrue := rfl
  obtain ⟨i, hgi⟩ := (hvhat_tail g₁ hg₁_mem).exists
  have hvi : ∃ a : A, vhat i = some a := by
    have hmap := hvhat_map i
    cases hv : vhat i with
    | none =>
        rw [hv] at hmap
        change false = true at hmap
        exact (Bool.false_ne_true hmap).elim
    | some a => exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hvi
  obtain ⟨h, hh, hzh⟩ := Subgroup.mem_map.mp hgi
  rw [MulAction.mem_stabilizer_iff] at hh
  change Option.map ((h : A) * ·) (vhat i) = vhat i at hh
  rw [ha] at hh
  have hhg₁ : (h : A) = g₁ := hzh
  have hmul : g₁ * a = a := by
    rw [← hhg₁]
    exact Option.some.inj hh
  have hg1_eq : g₁ = 1 := mul_right_cancel (hmul.trans (one_mul a).symm)
  have h10 : (1 : ZMod 2) = 0 := by
    have h := congrArg (fun fn : A ↦ Multiplicative.toAdd (fn 0)) hg1_eq
    change (1 : ZMod 2) = (0 : ZMod 2) at h
    exact h
  exact absurd h10 (by decide)

/-- Prepending the identity strong cover at index `0` to the non-convergent cover
`cantorZ2StarStrongCover` does not produce a convergent sequence. -/
theorem exists_strongCover_prepend_refl_not_convergesTo :
    ∃ (H : Type) (_ : _root_.Group H) (S : TauCeti.GTree.{0, 0} H)
      (C : StrongCover.{0, 0, 0, 0, 0, 0, 0} (MonoidHom.id H) S),
      ¬ StrongCoverSeq.ConvergesTo
        (fun i : ℕ ↦ match i with | 0 => StrongCover.refl (MonoidHom.id H) S | _ + 1 => C) := by
  obtain ⟨H, instH, S, C, hnot⟩ := exists_strongCover_const_not_convergesTo
  refine ⟨H, instH, S, C, ?_⟩
  intro hconv
  have hshift := (StrongCoverSeq.convergesTo_shift_iff
    (fun i : ℕ ↦ match i with | 0 => StrongCover.refl (MonoidHom.id H) S | _ + 1 => C) 1).mpr
    hconv
  exact hnot hshift

end Examples

end PaperLib.Group
