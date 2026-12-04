module

public import PaperLib.Combinatorics.Matroid.Greedoid.Antimatroid
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Closure
public import Mathlib.Order.Irreducible
public import Mathlib.Order.LatticeIntervals

import Mathlib.Basic.Finite.Defs
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Cover
import Mathlib.Order.Disjoint
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Minimal
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases

/-!
# Convex Geometries, Meet-Distributive Lattices, Antimatroids, and Finite Krein–Milman

This module develops the unified order-theoretic and combinatorial theory of finite convex
geometries (anti-exchange closure operators) following Edelman–Jamison (1985) and
Korte–Lovász–Schrader (1991).

## Main declarations

1. **Anti-exchange closures & meet-distributive lattices**:
   - `PaperLib.Order.AntimatroidBekicSemimod.IsAntiExchangeClosure`: anti-exchange predicate on
     `ClosureOperator (Set α)`, together with equivalence transport (`mapEquiv`), restriction
     (`restrictClosure`), and finite accessibility (`isAntiExchangeClosure_iff_accessible`).
   - `PaperLib.Order.AntimatroidBekicSemimod.lowerCoverInf`,
     `PaperLib.Order.AntimatroidBekicSemimod.IsMeetDistributiveLattice`: meet of lower covers and
     the Boolean-interval meet-distributivity condition on complete lattices.
   - `PaperLib.Order.AntimatroidBekicSemimod.isAntiExchangeClosure_iff_meetDistributiveLat` and
     `PaperLib.Order.AntimatroidBekicSemimod
       .isMeetDistributiveLattice_iff_exists_antiExchangeClosure`:
     characterization of anti-exchange closures via meet-distributive closed-set lattices with
     subsingleton covering steps, and the full Edelman–Jamison representation of finite
     meet-distributive lattices over their join-irreducibles.
2. **Finite Krein–Milman reconstruction**:
   - `PaperLib.Order.AntimatroidBekicSemimod.extremePoints`,
     `PaperLib.Order.AntimatroidBekicSemimod.closure_extremePoints_eq`,
     `PaperLib.Order.AntimatroidBekicSemimod.closure_eq_iff_extremePoints_subset`,
     `PaperLib.Order.AntimatroidBekicSemimod.convexGeometry_finiteKreinMilman_extremeHull`: every
     closed set `A` in a finite anti-exchange closure is the closure of its extreme points, and a
     subset `B ⊆ A` generates `A` iff `extremePoints c A ⊆ B`.
3. **Dual antimatroids, greedoid shelling & Helly bound**:
   - `PaperLib.Order.AntimatroidBekicSemimod.dualAntimatroid`,
     `PaperLib.Order.AntimatroidBekicSemimod.maxExtremeCard`,
     `PaperLib.Order.AntimatroidBekicSemimod.antimatroidFeasible_greedoidShelling_hellyNum`:
     duality with `PaperLib.Greedoid.IsAntimatroid`, greedoid augmentation and shelling chains,
     and the Helly number bound `max 1 (maxExtremeCard c)`.
4. **Poset ideals, tree path convexity & non-vacuity witnesses**:
   - `PaperLib.Order.AntimatroidBekicSemimod.downsetClosureOp`,
     `PaperLib.Order.AntimatroidBekicSemimod.IsPathConvex`,
     `PaperLib.Order.AntimatroidBekicSemimod.treeConvexClosure`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Function Set

namespace PaperLib.Order.AntimatroidBekicSemimod

/-! ### Complete Lattice Structure on Closed Elements -/

section ClosedsLattice

/-- Complete lattice structure on `c.Closeds` lifted via `c.gi`, scoped to
`PaperLib.Order.AntimatroidBekicSemimod`. -/
scoped instance instCompleteLatticeCloseds {L : Type*} [CompleteLattice L]
    (c : ClosureOperator L) : CompleteLattice c.Closeds :=
  c.gi.liftCompleteLattice

@[scoped simp]
theorem coe_toCloseds {L : Type*} [PartialOrder L] (c : ClosureOperator L) (x : L) :
    ((c.toCloseds x : c.Closeds) : L) = c x :=
  rfl

@[scoped simp]
theorem coe_bot_closeds {L : Type*} [CompleteLattice L] (c : ClosureOperator L) :
    ((⊥ : c.Closeds) : L) = c ⊥ :=
  rfl

@[scoped simp]
theorem coe_top_closeds {L : Type*} [CompleteLattice L] (c : ClosureOperator L) :
    ((⊤ : c.Closeds) : L) = ⊤ :=
  rfl

@[scoped simp]
theorem coe_inf_closeds {L : Type*} [CompleteLattice L] (c : ClosureOperator L)
    (a b : c.Closeds) : ((a ⊓ b : c.Closeds) : L) = (a : L) ⊓ (b : L) :=
  rfl

@[scoped simp]
theorem coe_sup_closeds {L : Type*} [CompleteLattice L] (c : ClosureOperator L)
    (a b : c.Closeds) : ((a ⊔ b : c.Closeds) : L) = c ((a : L) ⊔ (b : L)) :=
  rfl

@[scoped simp]
theorem coe_sInf_closeds {L : Type*} [CompleteLattice L] (c : ClosureOperator L)
    (S : Set c.Closeds) : ((sInf S : c.Closeds) : L) = sInf (Subtype.val '' S) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact sInf_le (α := c.Closeds) ha
  · let m : c.Closeds :=
      ⟨sInf (Subtype.val '' S), c.sInf_isClosed fun _ ⟨a, _, ha_eq⟩ ↦ ha_eq ▸ a.2⟩
    change (m : L) ≤ ((sInf S : c.Closeds) : L)
    exact le_sInf (α := c.Closeds) fun a ha ↦ sInf_le (α := L) ⟨a, ha, rfl⟩

@[scoped simp]
theorem coe_iInf_closeds {L : Type*} {ι : Sort*} [CompleteLattice L] (c : ClosureOperator L)
    (f : ι → c.Closeds) : ((⨅ i, f i : c.Closeds) : L) = ⨅ i, (f i : L) := by
  rw [iInf, coe_sInf_closeds, ← Set.range_comp, sInf_range]; rfl

end ClosedsLattice

/-! ### Anti-Exchange Closure Operators, Transport, Extreme Points & Accessibility -/

section AntiExchange

variable {α β : Type*}

/-- A closure operator `c : ClosureOperator (Set α)` satisfies the *anti-exchange* property if for
every `A : Set α` and distinct `x, y ∉ c A`, `y ∈ c (insert x A)` implies `x ∉ c (insert y A)`. -/
def IsAntiExchangeClosure (c : ClosureOperator (Set α)) : Prop :=
  ∀ (A : Set α) (x y : α),
    x ∉ c A → y ∉ c A → y ∈ c (insert x A) → x ≠ y → x ∉ c (insert y A)

/-- Definitional equality for `IsAntiExchangeClosure`. -/
theorem isAntiExchangeClosure_def (c : ClosureOperator (Set α)) :
    IsAntiExchangeClosure c = (∀ (A : Set α) (x y : α),
      x ∉ c A → y ∉ c A → y ∈ c (insert x A) → x ≠ y → x ∉ c (insert y A)) := by
  rw [IsAntiExchangeClosure]

/-- Logical characterization of `IsAntiExchangeClosure`. -/
theorem isAntiExchangeClosure_iff {c : ClosureOperator (Set α)} :
    IsAntiExchangeClosure c ↔
      ∀ (A : Set α) (x y : α),
        x ∉ c A → y ∉ c A → y ∈ c (insert x A) → x ≠ y → x ∉ c (insert y A) :=
  Iff.rfl

/-- Applying anti-exchange on a closure operator. -/
theorem IsAntiExchangeClosure.notMem_insert {c : ClosureOperator (Set α)}
    (hc : IsAntiExchangeClosure c) {A : Set α} {x y : α}
    (hx : x ∉ c A) (hy : y ∉ c A) (hyx : y ∈ c (insert x A)) (hne : x ≠ y) :
    x ∉ c (insert y A) :=
  hc A x y hx hy hyx hne

private lemma closure_insert_closure {c : ClosureOperator (Set α)} (A : Set α) (x : α) :
    c (insert x (c A)) = c (insert x A) :=
  le_antisymm
    (c.closure_min (insert_subset (c.le_closure _ (mem_insert x A))
      (c.monotone (subset_insert x A))) (c.isClosed_closure _))
    (c.monotone (insert_subset_insert (c.le_closure A)))

/-- Anti-exchange on arbitrary sets is equivalent to anti-exchange on closed sets. -/
theorem isAntiExchangeClosure_iff_closed {c : ClosureOperator (Set α)} :
    IsAntiExchangeClosure c ↔
      ∀ ⦃A : Set α⦄, c.IsClosed A → ∀ ⦃x y : α⦄,
        x ∉ A → y ∉ A → y ∈ c (insert x A) → x ≠ y → x ∉ c (insert y A) := by
  refine ⟨fun hc A hA x y hx hy hyx hne ↦ ?_, fun h A x y hx hy hyx hne hxy ↦ ?_⟩
  · rw [← hA.closure_eq] at hx hy; exact hc A x y hx hy hyx hne
  · rw [← closure_insert_closure] at hyx hxy; exact h (c.isClosed_closure A) hx hy hyx hne hxy

/-- Transport of a closure operator `c : ClosureOperator (Set α)` along a bijection `e : α ≃ β`. -/
def mapEquiv (e : α ≃ β) (c : ClosureOperator (Set α)) : ClosureOperator (Set β) :=
  ClosureOperator.mk' (fun S ↦ e '' c (e ⁻¹' S))
    (fun _ _ hST ↦ image_mono (c.monotone (preimage_mono hST)))
    (fun S b hb ↦ ⟨e.symm b, c.le_closure (e ⁻¹' S) (by simpa using hb), e.apply_symm_apply b⟩)
    (fun S ↦ by rw [e.preimage_image, c.idempotent])

@[simp] theorem mapEquiv_apply (e : α ≃ β) (c : ClosureOperator (Set α)) (S : Set β) :
    mapEquiv e c S = e '' c (e ⁻¹' S) := by rw [mapEquiv]; rfl

theorem mapEquiv_empty (e : α ≃ β) (c : ClosureOperator (Set α)) (hc0 : c ∅ = ∅) :
    mapEquiv e c ∅ = ∅ := by simp [hc0]

/-- Transport of `IsAntiExchangeClosure` along a bijection `e : α ≃ β`. -/
theorem IsAntiExchangeClosure.mapEquiv {c : ClosureOperator (Set α)}
    (hc : IsAntiExchangeClosure c) (e : α ≃ β) :
    IsAntiExchangeClosure (mapEquiv e c) := by
  intro S u v hu hv huv hne hvu
  have hpre (x : β) : e ⁻¹' insert x S = insert (e.symm x) (e ⁻¹' S) := by
    ext z; simp [e.eq_symm_apply]
  rcases huv with ⟨y₁, hy₁, hy₁_eq⟩; rcases hvu with ⟨y₂, hy₂, hy₂_eq⟩
  rw [hpre u, (e.symm_apply_eq.mpr hy₁_eq.symm).symm] at hy₁
  rw [hpre v, (e.symm_apply_eq.mpr hy₂_eq.symm).symm] at hy₂
  exact hc (e ⁻¹' S) (e.symm u) (e.symm v)
    (fun h ↦ hu ⟨e.symm u, h, e.apply_symm_apply u⟩)
    (fun h ↦ hv ⟨e.symm v, h, e.apply_symm_apply v⟩)
    hy₁ (fun h ↦ hne (e.symm.injective h)) hy₂

/-- Restriction of a closure operator `c : ClosureOperator (Set α)` to a subset `T : Set α`. -/
def restrictClosure (c : ClosureOperator (Set α)) (T : Set α) : ClosureOperator (Set ↥T) :=
  ClosureOperator.mk' (fun S ↦ Subtype.val ⁻¹' c (Subtype.val '' S))
    (fun _ _ hST ↦ preimage_mono (c.monotone (image_mono hST)))
    (fun S x hx ↦ c.le_closure (Subtype.val '' S) ⟨x, hx, rfl⟩)
    (fun _ ↦ preimage_mono (c.closure_min (image_preimage_subset Subtype.val _)
      (c.isClosed_closure _)))

@[simp] theorem restrictClosure_apply (c : ClosureOperator (Set α)) (T : Set α) (S : Set ↥T) :
    restrictClosure c T S = Subtype.val ⁻¹' c (Subtype.val '' S) := by rw [restrictClosure]; rfl

/-- Restriction of an anti-exchange closure operator to any subset remains anti-exchange. -/
theorem IsAntiExchangeClosure.restrict {c : ClosureOperator (Set α)}
    (hc : IsAntiExchangeClosure c) (T : Set α) :
    IsAntiExchangeClosure (restrictClosure c T) := by
  intro A x y hx hy hyx hne hxy
  simp only [restrictClosure_apply, mem_preimage, image_insert_eq] at hx hy hyx hxy
  exact hc (Subtype.val '' A) x.1 y.1 hx hy hyx (fun h ↦ hne (Subtype.ext h)) hxy

/-- The set of *extreme points* of `A : Set α` with respect to `c : ClosureOperator (Set α)`:
elements `x ∈ A` with `x ∉ c (A \ {x})`. -/
def extremePoints (c : ClosureOperator (Set α)) (A : Set α) : Set α :=
  {x ∈ A | x ∉ c (A \ {x})}

/-- Definitional equality for `extremePoints`. -/
theorem extremePoints_def (c : ClosureOperator (Set α)) (A : Set α) :
    extremePoints c A = {x ∈ A | x ∉ c (A \ {x})} := by rw [extremePoints]

/-- Membership characterization for `extremePoints`. -/
@[simp, grind =]
theorem mem_extremePoints_iff {c : ClosureOperator (Set α)} {A : Set α} {x : α} :
    x ∈ extremePoints c A ↔ x ∈ A ∧ x ∉ c (A \ {x}) := Iff.rfl

/-- Extreme points of `A` belong to `A`. -/
theorem extremePoints_subset (c : ClosureOperator (Set α)) (A : Set α) :
    extremePoints c A ⊆ A := fun _ hx ↦ hx.1

@[simp]
theorem extremePoints_empty (c : ClosureOperator (Set α)) :
    extremePoints c ∅ = ∅ := by ext x; simp

/-- For a closed set `A`, `x ∈ extremePoints c A` iff `x ∈ A` and `A \ {x}` is closed. -/
theorem mem_extremePoints_iff_isClosed_sdiff {c : ClosureOperator (Set α)} {A : Set α}
    (hA : c.IsClosed A) {x : α} :
    x ∈ extremePoints c A ↔ x ∈ A ∧ c.IsClosed (A \ {x}) := by
  refine ⟨fun ⟨hxA, hxnot⟩ ↦ ⟨hxA, c.isClosed_iff_closure_le.mpr fun y hy ↦ ?_⟩,
    fun ⟨hxA, hcl⟩ ↦ ⟨hxA, fun hmem ↦ (hcl.closure_eq ▸ hmem).2 rfl⟩⟩
  exact ⟨(c.monotone sdiff_subset).trans_eq hA.closure_eq hy, fun hyx ↦ hxnot (hyx ▸ hy)⟩

/-- Unconditional inclusion `extremePoints c (c W) ⊆ W`. -/
theorem extremePoints_closure_subset (c : ClosureOperator (Set α)) (W : Set α) :
    extremePoints c (c W) ⊆ W := by
  intro x ⟨hxW, hxnot⟩
  by_contra hnx
  exact hxnot (c.monotone (subset_sdiff_singleton (c.le_closure W) hnx) hxW)

/-- Upward one-point extension for strict inclusions `G < F` in `c.Closeds`. -/
theorem IsAntiExchangeClosure.exists_insert_isClosed_of_ssubset [Finite α]
    {c : ClosureOperator (Set α)} (hc : IsAntiExchangeClosure c) {G F : c.Closeds}
    (hGF : G < F) :
    ∃ x ∈ (F : Set α) \ (G : Set α), c.IsClosed (insert x (G : Set α)) := by
  let T := {u : α // u ∈ (F : Set α) \ (G : Set α)}
  let po : PartialOrder T :=
    { le := fun u v ↦ u.1 ∈ c (insert v.1 (G : Set α))
      lt := fun u v ↦ u.1 ∈ c (insert v.1 (G : Set α)) ∧ v.1 ∉ c (insert u.1 (G : Set α))
      le_refl := fun u ↦ c.le_closure _ (mem_insert u.1 _)
      le_trans := fun _ v w huv hvw ↦
        c.closure_min (insert_subset hvw ((subset_insert w.1 _).trans (c.le_closure _)))
          (c.isClosed_closure _) huv
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_antisymm := fun u v huv hvu ↦ Subtype.ext <| by
        by_contra hne
        have huG : u.1 ∉ c (G : Set α) := by simpa [G.2.closure_eq] using u.2.2
        have hvG : v.1 ∉ c (G : Set α) := by simpa [G.2.closure_eq] using v.2.2
        exact hc (G : Set α) v.1 u.1 hvG huG huv (Ne.symm hne) hvu }
  let _ : PartialOrder T := po
  obtain ⟨x₀, hx₀⟩ := exists_of_ssubset (hGF : (G : Set α) ⊂ (F : Set α))
  obtain ⟨⟨x, hxFG⟩, hxmin⟩ :=
    exists_minimal_of_wellFoundedLT (fun _ : T ↦ True) ⟨⟨x₀, hx₀⟩, trivial⟩
  refine ⟨x, hxFG, c.isClosed_iff_closure_le.mpr fun y hy ↦ ?_⟩
  have hyF : y ∈ (F : Set α) := c.closure_min (insert_subset hxFG.1 hGF.le) F.2 hy
  by_cases hyG : y ∈ (G : Set α)
  · exact mem_insert_of_mem x hyG
  · have hyx : y = x := congrArg Subtype.val (hxmin.eq_of_le trivial (hy : (⟨y, hyF, hyG⟩ : T) ≤ _))
    rw [hyx]; exact mem_insert x (G : Set α)

/-- Accessibility at `⊤` implies anti-exchange on a finite ground type. -/
theorem isAntiExchangeClosure_iff_accessible_top [Finite α] (c : ClosureOperator (Set α)) :
    IsAntiExchangeClosure c ↔
      ∀ G : c.Closeds, G < ⊤ → ∃ x ∉ (G : Set α), c.IsClosed (insert x (G : Set α)) := by
  classical
  refine ⟨fun hc G hG ↦ ?_, fun hacc A x y hx hy hyx hne hxy ↦ ?_⟩
  · obtain ⟨x, hxFG, hxcl⟩ := hc.exists_insert_isClosed_of_ssubset hG; exact ⟨x, hxFG.2, hxcl⟩
  · let Z : c.Closeds := c.toCloseds A
    let V : Set c.Closeds := {W : c.Closeds | Z ≤ W ∧ x ∉ (W : Set α) ∧ y ∉ (W : Set α)}
    obtain ⟨W, ⟨hZW, hxW, hyW⟩, hWmax⟩ :=
      exists_maximal_of_wellFoundedGT (· ∈ V) ⟨Z, le_rfl, hx, hy⟩
    obtain ⟨a, haW, ha_cl⟩ := hacc W (lt_of_le_of_ne le_top fun hEq ↦ hxW (by simp [hEq]))
    let W' : c.Closeds := ⟨insert a (W : Set α), ha_cl⟩
    have hWW' : W ≤ W' := subset_insert a _
    have hW'notV : W' ∉ V := fun hmem ↦ haW ((hWmax hmem hWW') (mem_insert a _))
    have hxy_in : x ∈ (W' : Set α) ∨ y ∈ (W' : Set α) := by
      by_contra hnot; push Not at hnot; exact hW'notV ⟨hZW.trans hWW', hnot.1, hnot.2⟩
    have step : ∀ {u v : α}, u ∈ (W' : Set α) → u ∉ (W : Set α) → v ∉ (W : Set α) →
        v ∈ c (insert u A) → u ≠ v → False := by
      intro u v huW' huW hvW hvu huv
      obtain rfl : a = u := (mem_insert_iff.mp huW').resolve_right huW |>.symm
      have hsub : insert a A ⊆ (W' : Set α) :=
        insert_subset (mem_insert a _) ((c.le_closure A).trans (hZW.trans hWW'))
      rcases mem_insert_iff.mp (c.closure_min hsub ha_cl hvu) with hva | hvW'
      · exact huv hva.symm
      · exact hvW hvW'
    rcases hxy_in with hxW' | hyW'
    · exact step hxW' hxW hyW hyx hne
    · exact step hyW' hyW hxW hxy hne.symm

/-- On a finite ground type `α`, `IsAntiExchangeClosure c` is equivalent to full upward
accessibility for every strict pair `G < F` in `c.Closeds`. -/
theorem isAntiExchangeClosure_iff_accessible [Finite α] (c : ClosureOperator (Set α)) :
    IsAntiExchangeClosure c ↔
      ∀ G F : c.Closeds, G < F →
        ∃ x ∈ (F : Set α) \ (G : Set α), c.IsClosed (insert x (G : Set α)) := by
  refine ⟨fun hc G F hGF ↦ hc.exists_insert_isClosed_of_ssubset hGF, fun hacc ↦ ?_⟩
  rw [isAntiExchangeClosure_iff_accessible_top]
  intro G hG; obtain ⟨x, hx, hxcl⟩ := hacc G ⊤ hG; exact ⟨x, hx.2, hxcl⟩

/-- Every covering step `G ⋖ F` in `c.Closeds` for a finite anti-exchange closure inserts a
single element. -/
theorem IsAntiExchangeClosure.exists_insert_eq_of_covBy [Finite α]
    {c : ClosureOperator (Set α)} (hc : IsAntiExchangeClosure c) {G F : c.Closeds}
    (hGF : G ⋖ F) :
    ∃ x ∉ (G : Set α), x ∈ (F : Set α) ∧ (F : Set α) = insert x (G : Set α) := by
  obtain ⟨x, hxFG, hxcl⟩ := hc.exists_insert_isClosed_of_ssubset hGF.lt
  let H : c.Closeds := ⟨insert x (G : Set α), hxcl⟩
  have hGH : G < H := lt_of_le_not_ge (subset_insert x _) fun hle ↦ hxFG.2 (hle (mem_insert x _))
  have hHF : H ≤ F := insert_subset hxFG.1 hGF.le
  have hEq : H = F := hHF.eq_or_lt.resolve_right (hGF.2 hGH)
  exact ⟨x, hxFG.2, hxFG.1, (congrArg Subtype.val hEq).symm⟩

/-- Every covering step `G ⋖ F` in `c.Closeds` has subsingleton set difference. -/
theorem IsAntiExchangeClosure.subsingleton_sdiff_of_covBy [Finite α]
    {c : ClosureOperator (Set α)} (hc : IsAntiExchangeClosure c) {G F : c.Closeds}
    (hGF : G ⋖ F) : ((F : Set α) \ (G : Set α)).Subsingleton := by
  obtain ⟨x, _, _, hFG⟩ := hc.exists_insert_eq_of_covBy hGF
  intro y hy z hz; rw [hFG] at hy hz
  exact ((mem_insert_iff.mp hy.1).resolve_right hy.2).trans
    ((mem_insert_iff.mp hz.1).resolve_right hz.2).symm

end AntiExchange

/-! ### Finite Krein–Milman Reconstruction -/

section KreinMilman

/-- **Finite Krein–Milman Reconstruction**: every closed set `A` (`c A = A`) of a finite
anti-exchange closure operator `c` is the closure of its extreme points. -/
theorem closure_extremePoints_eq {α : Type*} [Finite α]
    {c : ClosureOperator (Set α)} (hc : IsAntiExchangeClosure c)
    {A : Set α} (hA : c A = A) :
    c (extremePoints c A) = A := by
  classical
  have hA_cl : c.IsClosed A := c.isClosed_iff.mpr hA
  obtain ⟨Y, ⟨hYA, hcY⟩, hYmin⟩ :=
    exists_minimal_of_wellFoundedLT (fun Y : Set α ↦ Y ⊆ A ∧ c Y = A) ⟨A, Subset.rfl, hA⟩
  have hY_sub : Y ⊆ extremePoints c A := by
    intro y hyY
    have hyA : y ∈ A := hYA hyY
    have hynotB : y ∉ c (Y \ {y}) := by
      intro hyB
      have hsub : Y ⊆ c (Y \ {y}) := fun z hz ↦
        if hzy : z = y then hzy ▸ hyB else c.le_closure _ ⟨hz, hzy⟩
      have hc_eq : c (Y \ {y}) = A := le_antisymm
        ((c.monotone (sdiff_subset.trans hYA)).trans_eq hA)
        (hcY ▸ c.closure_min hsub (c.isClosed_closure _))
      exact (hYmin ⟨sdiff_subset.trans hYA, hc_eq⟩ sdiff_subset hyY).2 rfl
    let B : c.Closeds := c.toCloseds (Y \ {y})
    let Fcl : c.Closeds := ⟨A, hA_cl⟩
    let ℱ : Set c.Closeds := {Z : c.Closeds | B ≤ Z ∧ Z ≤ Fcl ∧ y ∉ (Z : Set α)}
    obtain ⟨Z, ⟨hBZ, hZF, hyZ⟩, hZmax⟩ := exists_maximal_of_wellFoundedGT (· ∈ ℱ)
      ⟨B, le_rfl, (c.monotone (sdiff_subset.trans hYA)).trans_eq hA, hynotB⟩
    obtain ⟨x, hxFZ, hx_cl⟩ :=
      hc.exists_insert_isClosed_of_ssubset (lt_of_le_of_ne hZF fun heq ↦ hyZ (heq ▸ hyA))
    have hxy : x = y := by
      by_contra hne
      let Z' : c.Closeds := ⟨insert x (Z : Set α), hx_cl⟩
      have hx_mem : Z' ∈ ℱ := ⟨hBZ.trans (subset_insert x _), insert_subset hxFZ.1 hZF,
        fun hmem ↦ (mem_insert_iff.mp hmem).elim (fun hyx ↦ hne hyx.symm) hyZ⟩
      exact hxFZ.2 ((hZmax hx_mem (subset_insert x _)) (mem_insert x _))
    subst hxy
    have hY_ins : Y ⊆ insert x (Z : Set α) := fun z hz ↦
      if hzx : z = x then hzx ▸ mem_insert x (Z : Set α)
      else mem_insert_of_mem x (hBZ (c.le_closure _ ⟨hz, hzx⟩))
    have hins_eq : insert x (Z : Set α) = A :=
      le_antisymm (insert_subset hxFZ.1 hZF) (hcY ▸ c.closure_min hY_ins hx_cl)
    refine ⟨hyA, fun hmem ↦ ?_⟩
    rw [← hins_eq, insert_sdiff_self_of_notMem hyZ, Z.2.closure_eq] at hmem
    exact hyZ hmem
  exact le_antisymm
    ((c.monotone (extremePoints_subset c A)).trans_eq hA) (hcY.symm.trans_le (c.monotone hY_sub))

/-- A subset `B ⊆ A` of a closed set `A` (`c A = A`) in a finite anti-exchange closure operator
generates `A` (`c B = A`) if and only if it contains `extremePoints c A`. -/
theorem closure_eq_iff_extremePoints_subset {α : Type*} [Finite α]
    {c : ClosureOperator (Set α)} (hc : IsAntiExchangeClosure c)
    {A B : Set α} (hA : c A = A) (hBA : B ⊆ A) :
    c B = A ↔ extremePoints c A ⊆ B := by
  have hkm : c (extremePoints c A) = A := closure_extremePoints_eq hc hA
  refine ⟨fun hEq ↦ hEq ▸ extremePoints_closure_subset c B, fun hsub ↦ ?_⟩
  exact le_antisymm ((c.monotone hBA).trans_eq hA) (hkm ▸ c.monotone hsub)

/-- **Finite Krein–Milman Reconstruction**: for every closed set `A` (`c A = A`) of a finite
anti-exchange closure operator `c`, `A` is the closure of its extreme points, and any subset
`B ⊆ A` generates `A` (`c B = A`) if and only if `extremePoints c A ⊆ B`. -/
theorem convexGeometry_finiteKreinMilman_extremeHull {α : Type*} [Finite α]
    {c : ClosureOperator (Set α)} (hc : IsAntiExchangeClosure c)
    {A : Set α} (hA : c A = A) :
    c (extremePoints c A) = A ∧ ∀ B ⊆ A, (c B = A ↔ extremePoints c A ⊆ B) :=
  ⟨closure_extremePoints_eq hc hA, fun _ hBA ↦ closure_eq_iff_extremePoints_subset hc hA hBA⟩

end KreinMilman

/-! ### Meet-Distributive Lattices and Edelman–Jamison Representation -/

section MeetDistributive

/-- For an element `x` in a complete lattice `L`, `lowerCoverInf x` is `x ⊓ sInf {y : L | y ⋖ x}`,
which equals `sInf {y : L | y ⋖ x}` whenever `x` has at least one lower cover and equals `x`
otherwise (in particular `lowerCoverInf ⊥ = ⊥`). -/
def lowerCoverInf {L : Type*} [CompleteLattice L] (x : L) : L :=
  x ⊓ sInf {y : L | y ⋖ x}

/-- Definitional equality for `lowerCoverInf`. -/
theorem lowerCoverInf_def {L : Type*} [CompleteLattice L] (x : L) :
    lowerCoverInf x = x ⊓ sInf {y : L | y ⋖ x} := by
  rw [lowerCoverInf]

theorem lowerCoverInf_le {L : Type*} [CompleteLattice L] (x : L) :
    lowerCoverInf x ≤ x :=
  inf_le_left

theorem lowerCoverInf_le_of_covBy {L : Type*} [CompleteLattice L] {x y : L} (hy : y ⋖ x) :
    lowerCoverInf x ≤ y :=
  inf_le_right.trans (sInf_le hy)

theorem lowerCoverInf_eq_sInf_of_exists_covBy {L : Type*} [CompleteLattice L] {x : L}
    (h : ∃ y : L, y ⋖ x) :
    lowerCoverInf x = sInf {y : L | y ⋖ x} := by
  obtain ⟨y, hy⟩ := h; exact inf_of_le_right ((sInf_le hy).trans hy.le)

@[simp]
theorem lowerCoverInf_bot {L : Type*} [CompleteLattice L] :
    lowerCoverInf (⊥ : L) = ⊥ :=
  le_antisymm (lowerCoverInf_le ⊥) bot_le

/-- A complete lattice `L` is *meet-distributive* if for every `x : L`, the interval
`Set.Icc (lowerCoverInf x) x` is distributive and complemented (a Boolean lattice).
This lower-cover characterization is intended primarily for finite lattices, where every
non-bottom element has lower covers. -/
def IsMeetDistributiveLattice (L : Type*) [CompleteLattice L] : Prop :=
  ∀ x : L,
    (∀ a b c : Set.Icc (lowerCoverInf x) x, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
      ∀ a ∈ Set.Icc (lowerCoverInf x) x,
        ∃ b ∈ Set.Icc (lowerCoverInf x) x, a ⊓ b = lowerCoverInf x ∧ a ⊔ b = x

/-- Definitional equality for `IsMeetDistributiveLattice`. -/
theorem isMeetDistributiveLattice_def (L : Type*) [CompleteLattice L] :
    IsMeetDistributiveLattice L =
      (∀ x : L,
        (∀ a b c : Set.Icc (lowerCoverInf x) x, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
          ∀ a ∈ Set.Icc (lowerCoverInf x) x,
            ∃ b ∈ Set.Icc (lowerCoverInf x) x, a ⊓ b = lowerCoverInf x ∧ a ⊔ b = x) := by
  rw [IsMeetDistributiveLattice]

/-- Logical characterization of `IsMeetDistributiveLattice`. -/
theorem isMeetDistributiveLattice_iff {L : Type*} [CompleteLattice L] :
    IsMeetDistributiveLattice L ↔
      ∀ x : L,
        (∀ a b c : Set.Icc (lowerCoverInf x) x, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
          ∀ a ∈ Set.Icc (lowerCoverInf x) x,
            ∃ b ∈ Set.Icc (lowerCoverInf x) x, a ⊓ b = lowerCoverInf x ∧ a ⊔ b = x :=
  Iff.rfl

/-- Elementwise interval characterization of `IsMeetDistributiveLattice`. -/
theorem isMeetDistributiveLattice_iff_interval {L : Type*} [CompleteLattice L] :
    IsMeetDistributiveLattice L ↔
      ∀ x : L,
        (∀ a b c : Set.Icc (lowerCoverInf x) x, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
          ∀ a ∈ Set.Icc (lowerCoverInf x) x,
            ∃ b ∈ Set.Icc (lowerCoverInf x) x, a ⊓ b = lowerCoverInf x ∧ a ⊔ b = x :=
  Iff.rfl

private lemma map_lowerCoverInf_of_orderIso {L₁ L₂ : Type*} [CompleteLattice L₁]
    [CompleteLattice L₂] (e : L₁ ≃o L₂) (x : L₁) :
    e (lowerCoverInf x) = lowerCoverInf (e x) := by
  rw [lowerCoverInf_def, lowerCoverInf_def, e.map_inf, e.map_sInf, sInf_eq_iInf]
  refine congrArg (e x ⊓ ·) (le_antisymm (le_iInf₂ fun z hz ↦ ?_) (le_iInf₂ fun y hy ↦ ?_))
  · have hzy : e.symm z ⋖ x := by simpa using (apply_covBy_apply_iff e.symm).mpr hz
    exact (iInf_le_of_le (e.symm z) (iInf_le _ hzy)).trans_eq (e.apply_symm_apply z)
  · have hey : e y ⋖ e x := (apply_covBy_apply_iff e).mpr hy
    exact iInf_le_of_le (e y) (iInf_le _ hey)

/-- Meet-distributivity is invariant under order isomorphism. -/
theorem IsMeetDistributiveLattice.of_orderIso {L₁ L₂ : Type*} [CompleteLattice L₁]
    [CompleteLattice L₂] (e : L₁ ≃o L₂) (h : IsMeetDistributiveLattice L₁) :
    IsMeetDistributiveLattice L₂ := by
  rw [isMeetDistributiveLattice_iff_interval] at h ⊢
  intro y
  obtain ⟨hdist, hcomp⟩ := h (e.symm y)
  have hlow : e (lowerCoverInf (e.symm y)) = lowerCoverInf y := by
    rw [map_lowerCoverInf_of_orderIso e (e.symm y), e.apply_symm_apply]
  have hmem : ∀ z ∈ Set.Icc (lowerCoverInf y) y,
      e.symm z ∈ Set.Icc (lowerCoverInf (e.symm y)) (e.symm y) := fun z hz ↦
    ⟨by rw [← e.symm_apply_apply (lowerCoverInf (e.symm y)), hlow]; exact e.symm.monotone hz.1,
      e.symm.monotone hz.2⟩
  refine ⟨fun a b c ↦ ?_, fun a ha ↦ ?_⟩
  · have heq := congrArg (fun t : Set.Icc (lowerCoverInf (e.symm y)) (e.symm y) ↦ e t.1)
      (hdist ⟨e.symm a.1, hmem a.1 a.2⟩ ⟨e.symm b.1, hmem b.1 b.2⟩ ⟨e.symm c.1, hmem c.1 c.2⟩)
    apply Subtype.ext
    simpa [Set.Icc.coe_inf, Set.Icc.coe_sup, e.map_inf, e.map_sup] using heq
  · obtain ⟨b', hb', hinf, hsup⟩ := hcomp (e.symm a) (hmem a ha)
    refine ⟨e b', ⟨hlow ▸ e.monotone hb'.1, by simpa using e.monotone hb'.2⟩, ?_, ?_⟩
    · rw [← e.apply_symm_apply a, ← e.map_inf, hinf, hlow]
    · rw [← e.apply_symm_apply a, ← e.map_sup, hsup, e.apply_symm_apply]

/-- Order-isomorphism invariance of `IsMeetDistributiveLattice`. -/
theorem OrderIso.isMeetDistributiveLattice_iff {L₁ L₂ : Type*} [CompleteLattice L₁]
    [CompleteLattice L₂] (e : L₁ ≃o L₂) :
    IsMeetDistributiveLattice L₁ ↔ IsMeetDistributiveLattice L₂ :=
  ⟨fun h ↦ h.of_orderIso e, fun h ↦ h.of_orderIso e.symm⟩

private lemma covBy_closeds_iff_mem_extremePoints {α : Type*} [Finite α]
    {c : ClosureOperator (Set α)} (hc : IsAntiExchangeClosure c) {G F : c.Closeds} :
    G ⋖ F ↔ ∃ x ∈ extremePoints c (F : Set α), (G : Set α) = (F : Set α) \ {x} := by
  constructor
  · intro hGF
    obtain ⟨x, hxG, hxF, hFG⟩ := hc.exists_insert_eq_of_covBy hGF
    have hdiff : (G : Set α) = (F : Set α) \ {x} := by rw [hFG, insert_sdiff_self_of_notMem hxG]
    exact ⟨x, (mem_extremePoints_iff_isClosed_sdiff F.2).mpr ⟨hxF, hdiff ▸ G.2⟩, hdiff⟩
  · rintro ⟨x, hx, hGF⟩
    have hlt : G < F := lt_of_le_of_ne (show (G : Set α) ⊆ (F : Set α) from hGF ▸ sdiff_subset)
      fun hEq ↦ (hGF ▸ (hEq ▸ hx.1)).2 rfl
    refine ⟨hlt, fun H hGH hHF ↦ hHF.not_ge ?_⟩
    obtain ⟨y, hyH, hyG⟩ := exists_of_ssubset (hGH : (G : Set α) ⊂ (H : Set α))
    have hyx : y = x := by_contra fun hne ↦ hyG (hGF ▸ ⟨hHF.le hyH, hne⟩)
    intro z hzF
    by_cases hzx : z = x
    · exact hzx ▸ hyx ▸ hyH
    · exact hGH.le (hGF ▸ ⟨hzF, hzx⟩)

private lemma coe_lowerCoverInf_closeds {α : Type*} [Finite α]
    {c : ClosureOperator (Set α)} (hc : IsAntiExchangeClosure c) (F : c.Closeds) :
    ((lowerCoverInf F : c.Closeds) : Set α) = (F : Set α) \ extremePoints c (F : Set α) := by
  rw [lowerCoverInf_def, coe_inf_closeds, coe_sInf_closeds, sInf_eq_sInter]
  ext z
  simp only [mem_inter_iff, mem_sInter, mem_image, mem_sdiff]
  refine ⟨fun ⟨hzF, hz⟩ ↦ ⟨hzF, fun hz_ex ↦ ?_⟩, fun ⟨hzF, hz_not⟩ ↦ ⟨hzF, ?_⟩⟩
  · let G : c.Closeds :=
      ⟨(F : Set α) \ {z}, ((mem_extremePoints_iff_isClosed_sdiff F.2).mp hz_ex).2⟩
    exact (hz (G : Set α) ⟨G, (covBy_closeds_iff_mem_extremePoints hc).mpr ⟨z, hz_ex, rfl⟩,
      rfl⟩).2 rfl
  · rintro _ ⟨G, hGF, rfl⟩
    obtain ⟨x, hx_ex, hG⟩ := (covBy_closeds_iff_mem_extremePoints hc).mp hGF
    exact hG ▸ ⟨hzF, fun hzx ↦ hz_not (hzx ▸ hx_ex)⟩

private lemma isClosed_sdiff_subset_extremePoints {α : Type*}
    {c : ClosureOperator (Set α)} {F : c.Closeds} {E : Set α}
    (hEF : E ⊆ extremePoints c (F : Set α)) :
    c.IsClosed ((F : Set α) \ E) := by
  let ℱ : Set (Set α) := insert (F : Set α) ((fun x : α ↦ (F : Set α) \ {x}) '' E)
  have hEq : (F : Set α) \ E = sInf ℱ := by
    rw [sInf_eq_sInter, sInter_insert]
    ext z
    simp only [mem_sdiff, mem_inter_iff, mem_sInter, mem_image]
    refine ⟨fun ⟨hzF, hzE⟩ ↦ ⟨hzF, ?_⟩, fun ⟨hzF, hz⟩ ↦ ⟨hzF, fun hzE ↦ ?_⟩⟩
    · rintro _ ⟨x, hxE, rfl⟩; exact ⟨hzF, fun hzx ↦ hzE (hzx ▸ hxE)⟩
    · exact (hz ((F : Set α) \ {z}) ⟨z, hzE, rfl⟩).2 rfl
  rw [hEq]
  refine c.sInf_isClosed fun S hS ↦ ?_
  rcases hS with rfl | ⟨x, hxE, rfl⟩
  · exact F.2
  · exact ((mem_extremePoints_iff_isClosed_sdiff F.2).mp (hEF hxE)).2

/-- For a finite anti-exchange closure `c`, the lower-cover interval `[lowerCoverInf F, F]`
in `c.Closeds` is order-isomorphic to the Boolean lattice `Set (extremePoints c F)`. -/
def intervalLowerCoverOrderIsoExtreme {α : Type*} [Finite α]
    {c : ClosureOperator (Set α)} (hc : IsAntiExchangeClosure c) (F : c.Closeds) :
    Set.Icc (lowerCoverInf F) F ≃o Set ↥(extremePoints c (F : Set α)) where
  toFun H := Subtype.val ⁻¹' (H.1 : Set α)
  invFun S :=
    ⟨⟨((F : Set α) \ extremePoints c (F : Set α)) ∪ (Subtype.val '' S), by
        classical
        have hEq : ((F : Set α) \ extremePoints c (F : Set α)) ∪ (Subtype.val '' S) =
            (F : Set α) \ (extremePoints c (F : Set α) \ (Subtype.val '' S)) := by
          ext z
          refine ⟨fun hz ↦ hz.elim (fun h ↦ ⟨h.1, fun h1 ↦ h.2 h1.1⟩)
            (fun ⟨x, hxS, hxz⟩ ↦ hxz ▸ ⟨x.2.1, fun h ↦ h.2 ⟨x, hxS, rfl⟩⟩),
            fun ⟨hzF, hz⟩ ↦ ?_⟩
          by_cases hzE : z ∈ extremePoints c (F : Set α)
          · exact Or.inr (by_contra fun hnot ↦ hz ⟨hzE, hnot⟩)
          · exact Or.inl ⟨hzF, hzE⟩
        rw [hEq]
        exact isClosed_sdiff_subset_extremePoints sdiff_subset⟩,
      by
        change ((lowerCoverInf F : c.Closeds) : Set α) ⊆ _ ∧ _ ⊆ (F : Set α)
        rw [coe_lowerCoverInf_closeds hc F]
        exact ⟨subset_union_left, union_subset sdiff_subset fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2.1⟩⟩
  left_inv H := by
    classical
    apply Subtype.ext; apply Subtype.ext
    have hlow : (F : Set α) \ extremePoints c (F : Set α) ⊆ (H.1 : Set α) :=
      coe_lowerCoverInf_closeds hc F ▸ H.2.1
    ext z
    simp only [mem_union, mem_sdiff, mem_image, mem_preimage, Subtype.exists]
    exact ⟨fun h ↦ h.elim (fun hz ↦ hlow hz) fun ⟨_, _, hxH, rfl⟩ ↦ hxH, fun hzH ↦
      if hzE : z ∈ extremePoints c (F : Set α) then Or.inr ⟨z, hzE, hzH, rfl⟩
      else Or.inl ⟨H.2.2 hzH, hzE⟩⟩
  right_inv S := by
    ext x
    simp only [mem_preimage, mem_union, mem_sdiff, mem_image, Subtype.exists]
    exact ⟨fun h ↦ h.elim (fun hx ↦ (hx.2 x.2).elim) fun ⟨y, hyE, hyS, hyx⟩ ↦
      (Subtype.ext hyx : (⟨y, hyE⟩ : ↥(extremePoints c (F : Set α))) = x) ▸ hyS,
      fun hxS ↦ Or.inr ⟨x.1, x.2, hxS, rfl⟩⟩
  map_rel_iff' {H₁ H₂} := by
    classical
    change Subtype.val ⁻¹' (H₁.1 : Set α) ⊆ Subtype.val ⁻¹' (H₂.1 : Set α) ↔
      (H₁.1 : Set α) ⊆ (H₂.1 : Set α)
    have hlow₂ : (F : Set α) \ extremePoints c (F : Set α) ⊆ (H₂.1 : Set α) :=
      coe_lowerCoverInf_closeds hc F ▸ H₂.2.1
    refine ⟨fun hsub z hzH₁ ↦ ?_, fun hsub _ hx ↦ hsub hx⟩
    exact if hzE : z ∈ extremePoints c (F : Set α) then hsub (a := ⟨z, hzE⟩) hzH₁
      else hlow₂ ⟨H₁.2.2 hzH₁, hzE⟩

/-- For every finite anti-exchange closure operator `c`, the closed-set lattice `c.Closeds` is
meet-distributive. -/
theorem isMeetDistributiveLattice_closeds_of_isAntiExchangeClosure {α : Type*} [Finite α]
    {c : ClosureOperator (Set α)} (hc : IsAntiExchangeClosure c) :
    IsMeetDistributiveLattice c.Closeds := by
  intro F
  let e := intervalLowerCoverOrderIsoExtreme hc F
  let _ : Fact (lowerCoverInf F ≤ F) := ⟨lowerCoverInf_le F⟩
  refine ⟨fun a b c ↦ e.injective ?_, fun a ha ↦ ?_⟩
  · simp [e.map_inf, e.map_sup, inf_sup_left]
  · have hcompl : IsCompl (⟨a, ha⟩ : Set.Icc (lowerCoverInf F) F) (e.symm (e ⟨a, ha⟩)ᶜ) := by
      rw [_root_.isCompl_iff, _root_.disjoint_iff, _root_.codisjoint_iff]
      exact ⟨e.injective (by simp [e.map_bot]), e.injective (by simp [e.map_top])⟩
    rw [Set.Icc.isCompl_iff] at hcompl
    exact ⟨(e.symm (e ⟨a, ha⟩)ᶜ).1, (e.symm (e ⟨a, ha⟩)ᶜ).2, hcompl.1, hcompl.2⟩

/-! #### Edelman–Jamison Converse: Meet-Distributive Finite Lattices -/

private lemma eq_of_compl_Icc_of_md {L : Type*} [CompleteLattice L]
    (hMD : IsMeetDistributiveLattice L) {x a b₁ b₂ : L}
    (ha : a ∈ Set.Icc (lowerCoverInf x) x)
    (hb₁ : b₁ ∈ Set.Icc (lowerCoverInf x) x)
    (hb₂ : b₂ ∈ Set.Icc (lowerCoverInf x) x)
    (hinf₁ : a ⊓ b₁ = lowerCoverInf x) (hsup₁ : a ⊔ b₁ = x)
    (hinf₂ : a ⊓ b₂ = lowerCoverInf x) (hsup₂ : a ⊔ b₂ = x) :
    b₁ = b₂ := by
  have hdist := ((isMeetDistributiveLattice_iff_interval.mp hMD) x).1
  have step : ∀ u v : L, u ∈ Set.Icc (lowerCoverInf x) x → v ∈ Set.Icc (lowerCoverInf x) x →
      a ⊓ u = lowerCoverInf x → a ⊔ v = x → u ≤ v := by
    intro u v hu hv hinf_u hsup_v
    have heq := congrArg Subtype.val (hdist ⟨u, hu⟩ ⟨a, ha⟩ ⟨v, hv⟩)
    simp only [Set.Icc.coe_inf, Set.Icc.coe_sup] at heq
    rw [hsup_v, inf_eq_left.mpr hu.2, inf_comm u a, hinf_u,
      sup_eq_right.mpr (le_inf hu.1 hv.1)] at heq
    exact heq ▸ inf_le_right
  exact le_antisymm (step b₁ b₂ hb₁ hb₂ hinf₁ hsup₂) (step b₂ b₁ hb₂ hb₁ hinf₂ hsup₁)

private lemma exists_atom_compl_of_covBy {L : Type*} [CompleteLattice L]
    (hMD : IsMeetDistributiveLattice L) {x y : L} (hy : y ⋖ x) :
    ∃ a ∈ Set.Icc (lowerCoverInf x) x,
      y ⊓ a = lowerCoverInf x ∧ y ⊔ a = x ∧ ¬ a ≤ y ∧
        ∀ w : L, w ⋖ x → w ≠ y → a ≤ w := by
  have hyI : y ∈ Set.Icc (lowerCoverInf x) x := ⟨lowerCoverInf_le_of_covBy hy, hy.le⟩
  obtain ⟨a, haI, hinf_ya, hsup_ya⟩ := ((isMeetDistributiveLattice_iff_interval.mp hMD) x).2 y hyI
  have hnay : ¬ a ≤ y := fun hle ↦ hy.ne ((sup_of_le_left hle).symm.trans hsup_ya)
  have hatom : lowerCoverInf x ⋖ a := by
    refine ⟨lt_of_le_of_ne haI.1 fun hEq ↦ hnay (hEq ▸ hyI.1), fun u hlu hua ↦ hua.not_ge ?_⟩
    rcases hy.eq_or_eq le_sup_left (sup_le hy.le (hua.le.trans haI.2)) with h1 | h2
    · exact (hlu.not_ge (hinf_ya ▸ le_inf (le_sup_right.trans_eq h1) hua.le)).elim
    · have huI : u ∈ Set.Icc (lowerCoverInf x) x := ⟨hlu.le, hua.le.trans haI.2⟩
      have hinf_yu : y ⊓ u = lowerCoverInf x :=
        le_antisymm (hinf_ya ▸ inf_le_inf_left y hua.le) (le_inf hyI.1 huI.1)
      exact (eq_of_compl_Icc_of_md hMD hyI huI haI hinf_yu h2 hinf_ya hsup_ya).ge
  refine ⟨a, haI, hinf_ya, hsup_ya, hnay, fun w hw hwy ↦ ?_⟩
  by_contra hnaw
  have hsup_wa : w ⊔ a = x := (hw.eq_or_eq le_sup_left (sup_le hw.le haI.2)).resolve_left
    fun hEq ↦ hnaw (le_sup_right.trans_eq hEq)
  have hwa_lt : w ⊓ a < a := lt_of_le_of_ne inf_le_right fun hEq ↦ hnaw (hEq ▸ inf_le_left)
  have hwI : w ∈ Set.Icc (lowerCoverInf x) x := ⟨lowerCoverInf_le_of_covBy hw, hw.le⟩
  have hinf_wa : w ⊓ a = lowerCoverInf x :=
    ((le_inf hwI.1 haI.1).eq_or_lt.resolve_right fun hlt ↦ hatom.2 hlt hwa_lt).symm
  exact hwy (eq_of_compl_Icc_of_md hMD haI hwI hyI (by rw [inf_comm, hinf_wa])
    (by rw [sup_comm, hsup_wa]) (by rw [inf_comm, hinf_ya]) (by rw [sup_comm, hsup_ya]))

private lemma inf_covBy_of_covBy_covBy {L : Type*} [CompleteLattice L]
    (hMD : IsMeetDistributiveLattice L) {x y z : L} (hy : y ⋖ x) (hz : z ⋖ x)
    (hyz : y ≠ z) : y ⊓ z ⋖ z := by
  have hlt : y ⊓ z < z := lt_of_le_of_ne inf_le_right fun hEq ↦ by
    rcases hz.eq_or_eq (hEq ▸ inf_le_left) hy.le with rfl | rfl
    · exact hyz rfl
    · exact hy.ne rfl
  refine ⟨hlt, fun u hyzu huz ↦ huz.not_ge ?_⟩
  have hny : ¬ u ≤ y := fun huy ↦ hyzu.not_ge (le_inf huy huz.le)
  have hsup : y ⊔ u = x := (hy.eq_or_eq le_sup_left
    (sup_le hy.le (huz.le.trans hz.le))).resolve_left fun hEq ↦ hny (le_sup_right.trans_eq hEq)
  have hdist := ((isMeetDistributiveLattice_iff_interval.mp hMD) x).1
  have hyI : y ∈ Set.Icc (lowerCoverInf x) x := ⟨lowerCoverInf_le_of_covBy hy, hy.le⟩
  have hzI : z ∈ Set.Icc (lowerCoverInf x) x := ⟨lowerCoverInf_le_of_covBy hz, hz.le⟩
  have huI : u ∈ Set.Icc (lowerCoverInf x) x :=
    ⟨(le_inf hyI.1 hzI.1).trans hyzu.le, huz.le.trans hz.le⟩
  have heq := congrArg Subtype.val (hdist ⟨z, hzI⟩ ⟨y, hyI⟩ ⟨u, huI⟩)
  simp only [Set.Icc.coe_inf, Set.Icc.coe_sup] at heq
  rw [hsup, inf_eq_left.mpr hz.le, inf_comm z y, inf_eq_right.mpr huz.le,
    sup_eq_right.mpr hyzu.le] at heq
  exact heq.le

private lemma inf_ne_inf_of_three_covBy {L : Type*} [CompleteLattice L]
    (hMD : IsMeetDistributiveLattice L) {x y w z : L}
    (hy : y ⋖ x) (hw : w ⋖ x) (hz : z ⋖ x) (hyz : y ≠ z) (hyw : y ≠ w) :
    y ⊓ z ≠ w ⊓ z := by
  obtain ⟨a, _, _, _, hnay, ha_other⟩ := exists_atom_compl_of_covBy hMD hy
  intro hEq
  exact hnay ((hEq ▸ le_inf (ha_other w hw hyw.symm) (ha_other z hz hyz.symm)).trans inf_le_left)

private lemma exists_covBy_of_lt {L : Type*} [PartialOrder L] [Finite L] {j x : L}
    (hjx : j < x) : ∃ z : L, j ≤ z ∧ z ⋖ x := by
  obtain ⟨z, ⟨hjz, hzx⟩, hzmax⟩ :=
    exists_maximal_of_wellFoundedGT (fun z : L ↦ j ≤ z ∧ z < x) ⟨j, le_rfl, hjx⟩
  exact ⟨z, hjz, hzx, fun w hzw hwx ↦ hzw.not_ge (hzmax ⟨hjz.trans hzw.le, hwx⟩ hzw.le)⟩

private lemma exists_covBy_le_of_lt {L : Type*} [PartialOrder L] [Finite L] {a b : L}
    (hab : a < b) : ∃ c : L, a ⋖ c ∧ c ≤ b := by
  obtain ⟨c, ⟨hac, hcb⟩, hcmin⟩ :=
    exists_minimal_of_wellFoundedLT (fun c : L ↦ a < c ∧ c ≤ b) ⟨b, hab, le_rfl⟩
  exact ⟨c, ⟨hac, fun w haw hwc ↦ hwc.not_ge (hcmin ⟨haw, hwc.le.trans hcb⟩ hwc.le)⟩, hcb⟩

private lemma supIrred_unique_of_covBy {L : Type*} [CompleteLattice L] [Finite L]
    (hMD : IsMeetDistributiveLattice L) :
    ∀ x : L,
      (∀ y : L, y ⋖ x → ∀ j : L, SupIrred j → j ≤ x → ¬ j ≤ y →
        ∀ w : L, w ⋖ x → w ≠ y → j ≤ w) ∧
      (∀ y : L, y ⋖ x → ∃! j : {j : L // SupIrred j}, j.1 ≤ x ∧ ¬ j.1 ≤ y) := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have h1 : ∀ y : L, y ⋖ x → ∀ j : L, SupIrred j → j ≤ x → ¬ j ≤ y →
        ∀ w : L, w ⋖ x → w ≠ y → j ≤ w := by
      intro y hy j hj hjx hnjy w hw hwy
      rcases hjx.eq_or_lt with rfl | hjx_lt
      · have hsup : y ⊔ w = j := (hy.eq_or_eq le_sup_left (sup_le hy.le hw.le)).resolve_left
          fun hEq ↦ hwy ((hw.eq_or_eq (le_sup_right.trans_eq hEq) hy.le).resolve_right hy.ne).symm
        rcases hj.2 hsup with rfl | rfl
        · exact (hy.ne rfl).elim
        · exact (hw.ne rfl).elim
      · obtain ⟨z, hjz, hz⟩ := exists_covBy_of_lt hjx_lt
        by_cases hzw : z = w
        · exact hzw ▸ hjz
        · have hzy : z ≠ y := fun hEq ↦ hnjy (hEq ▸ hjz)
          have hyz_cov : y ⊓ z ⋖ z := inf_covBy_of_covBy_covBy hMD hy hz hzy.symm
          have hwz_cov : w ⊓ z ⋖ z := inf_covBy_of_covBy_covBy hMD hw hz (Ne.symm hzw)
          have hne_inf : w ⊓ z ≠ y ⊓ z :=
            (inf_ne_inf_of_three_covBy hMD hy hw hz hzy.symm hwy.symm).symm
          exact ((ih z hz.lt).1 (y ⊓ z) hyz_cov j hj hjz (fun hle ↦ hnjy (hle.trans inf_le_left))
            (w ⊓ z) hwz_cov hne_inf).trans inf_le_left
    refine ⟨h1, fun y hy ↦ ?_⟩
    obtain ⟨s, hsup, hs⟩ := exists_supIrred_decomposition x
    have hex : ∃ j ∈ s, ¬ j ≤ y := by
      by_contra hnot; push Not at hnot
      exact hy.ne (le_antisymm hy.le (hsup ▸ Finset.sup_le fun j hj ↦ hnot j hj))
    obtain ⟨j₀, hj₀s, hj₀y⟩ := hex
    refine ⟨⟨j₀, hs hj₀s⟩, ⟨hsup ▸ Finset.le_sup (f := id) hj₀s, hj₀y⟩, ?_⟩
    rintro ⟨j₁, hj₁_irr⟩ ⟨hj₁x, hj₁y⟩
    apply Subtype.ext
    by_cases hex_cov : ∃ z : L, z ⋖ x ∧ z ≠ y
    · obtain ⟨z, hz, hzy⟩ := hex_cov
      have hj₀z := h1 y hy j₀ (hs hj₀s) (hsup ▸ Finset.le_sup (f := id) hj₀s) hj₀y z hz hzy
      have hj₁z := h1 y hy j₁ hj₁_irr hj₁x hj₁y z hz hzy
      obtain ⟨_, _, hu_uniq⟩ := (ih z hz.lt).2 (y ⊓ z) (inf_covBy_of_covBy_covBy hMD hy hz hzy.symm)
      have h0 := hu_uniq ⟨j₀, hs hj₀s⟩ ⟨hj₀z, fun hle ↦ hj₀y (hle.trans inf_le_left)⟩
      have h1eq := hu_uniq ⟨j₁, hj₁_irr⟩ ⟨hj₁z, fun hle ↦ hj₁y (hle.trans inf_le_left)⟩
      exact congrArg Subtype.val (h1eq.trans h0.symm)
    · push Not at hex_cov
      have hlt_le_y : ∀ u : L, u < x → u ≤ y := fun u hux ↦
        let ⟨z, huz, hz⟩ := exists_covBy_of_lt hux
        (hex_cov z hz).symm ▸ huz
      have hj₀_eq : j₀ = x := (hsup ▸ Finset.le_sup (f := id) hj₀s).eq_or_lt.resolve_right
        fun hlt ↦ hj₀y (hlt_le_y j₀ hlt)
      have hj₁_eq : j₁ = x := hj₁x.eq_or_lt.resolve_right fun hlt ↦ hj₁y (hlt_le_y j₁ hlt)
      exact hj₁_eq.trans hj₀_eq.symm

private def joinIrredClosure (L : Type*) [CompleteLattice L] :
    ClosureOperator (Set {j : L // SupIrred j}) :=
  ClosureOperator.mk'
    (fun A ↦ {j : {j : L // SupIrred j} | j.1 ≤ sSup (Subtype.val '' A)})
    (fun _ _ hAB _ hj ↦ le_trans hj (sSup_le_sSup (image_mono hAB)))
    (fun _ j hj ↦ le_sSup ⟨j, hj, rfl⟩)
    (fun _ _ hj ↦ le_trans hj (sSup_le fun _ ⟨_k, hk, hEq⟩ ↦ hEq ▸ hk))

private lemma joinIrredClosure_empty (L : Type*) [CompleteLattice L] :
    joinIrredClosure L ∅ = ∅ := by
  ext j
  refine ⟨fun hle ↦ ?_, False.elim⟩
  change j.1 ≤ sSup (Subtype.val '' (∅ : Set {j : L // SupIrred j})) at hle
  rw [image_empty, sSup_empty] at hle
  exact j.2.ne_bot (le_bot_iff.mp hle)

private def joinIrredOrderIso (L : Type*) [CompleteLattice L] [Finite L] :
    L ≃o (joinIrredClosure L).Closeds where
  toFun x := ⟨{j : {j : L // SupIrred j} | j.1 ≤ x}, by
    rw [(joinIrredClosure L).isClosed_iff_closure_le]
    intro j hj
    change j.1 ≤ sSup (Subtype.val '' {k : {k : L // SupIrred k} | k.1 ≤ x}) at hj
    exact le_trans hj (sSup_le fun _ ⟨_k, hk, hEq⟩ ↦ hEq ▸ hk)⟩
  invFun F := sSup (Subtype.val '' (F : Set {j : L // SupIrred j}))
  left_inv x := by
    obtain ⟨s, hsup, hs⟩ := exists_supIrred_decomposition x
    refine le_antisymm (sSup_le fun _ ⟨_k, hk, hEq⟩ ↦ hEq ▸ hk) ?_
    rw [← hsup]
    exact Finset.sup_le fun j hj ↦ le_sSup ⟨⟨j, hs hj⟩, Finset.le_sup (f := id) hj, rfl⟩
  right_inv F := by
    apply Subtype.ext
    change {j : {j : L // SupIrred j} | j.1 ≤
      sSup (Subtype.val '' (F : Set {j : L // SupIrred j}))} =
      (F : Set _)
    exact F.2.closure_eq
  map_rel_iff' {x y} := by
    change ({j : {j : L // SupIrred j} | j.1 ≤ x} ⊆ {j | j.1 ≤ y}) ↔ x ≤ y
    refine ⟨fun hsub ↦ ?_, fun hxy _ hj ↦ hj.trans hxy⟩
    obtain ⟨s, hsup, hs⟩ := exists_supIrred_decomposition x
    rw [← hsup]
    exact Finset.sup_le fun j hj ↦ @hsub ⟨j, hs hj⟩ ((Finset.le_sup (f := id) hj).trans_eq hsup)

/-- **Edelman–Jamison Representation**: every finite meet-distributive complete lattice `L` is
order-isomorphic to the closed-set lattice `c.Closeds` of a grounded anti-exchange closure
operator `c` on the join-irreducibles `{j : L // SupIrred j}`. -/
theorem exists_antiExchangeClosure_of_isMeetDistributiveLattice {L : Type*} [CompleteLattice L]
    [Finite L] (hL : IsMeetDistributiveLattice L) :
    ∃ c : ClosureOperator (Set {j : L // SupIrred j}),
      IsAntiExchangeClosure c ∧ c ∅ = ∅ ∧ Nonempty (L ≃o c.Closeds) := by
  let c := joinIrredClosure L
  let e := joinIrredOrderIso L
  refine ⟨c, ?_, joinIrredClosure_empty L, ⟨e⟩⟩
  rw [isAntiExchangeClosure_iff_accessible]
  intro G F hGF
  obtain ⟨H, hcov_H, hHF⟩ := exists_covBy_le_of_lt hGF
  have hcov_L : e.symm G ⋖ e.symm H := (apply_covBy_apply_iff e.symm).mpr hcov_H
  obtain ⟨j, ⟨hjH, hjG⟩, hj_uniq⟩ := (supIrred_unique_of_covBy hL (e.symm H)).2 (e.symm G) hcov_L
  have hG_eq : (G : Set {j : L // SupIrred j}) = {k | k.1 ≤ e.symm G} :=
    (congrArg Subtype.val (e.apply_symm_apply G)).symm
  have hH_eq : (H : Set {j : L // SupIrred j}) = {k | k.1 ≤ e.symm H} :=
    (congrArg Subtype.val (e.apply_symm_apply H)).symm
  have hj_in_H : j ∈ (H : Set {j : L // SupIrred j}) := hH_eq ▸ hjH
  have hj_not_G : j ∉ (G : Set {j : L // SupIrred j}) := hG_eq ▸ hjG
  have hins_eq : insert j (G : Set {j : L // SupIrred j}) = (H : Set {j : L // SupIrred j}) := by
    ext k
    refine ⟨fun hk ↦ hk.elim (fun h ↦ h ▸ hj_in_H) fun hkG ↦ hcov_H.le hkG, fun hkH ↦ ?_⟩
    by_cases hkG : k ∈ (G : Set {j : L // SupIrred j})
    · exact Or.inr hkG
    · left
      have hkH' : k.1 ≤ e.symm H := by rw [hH_eq] at hkH; exact hkH
      have hkG' : ¬ k.1 ≤ e.symm G := fun hle ↦ hkG (by rw [hG_eq]; exact hle)
      exact hj_uniq k ⟨hkH', hkG'⟩
  exact ⟨j, ⟨hHF hj_in_H, hj_not_G⟩, hins_eq ▸ H.2⟩

/-- Standalone characterization of finite meet-distributive complete lattices as closed-set
lattices of grounded anti-exchange closure operators on their join-irreducibles. -/
theorem isMeetDistributiveLattice_iff_exists_antiExchangeClosure {L : Type*} [CompleteLattice L]
    [Finite L] :
    IsMeetDistributiveLattice L ↔
      ∃ c : ClosureOperator (Set {j : L // SupIrred j}),
        IsAntiExchangeClosure c ∧ c ∅ = ∅ ∧ Nonempty (L ≃o c.Closeds) := by
  refine ⟨exists_antiExchangeClosure_of_isMeetDistributiveLattice, ?_⟩
  rintro ⟨c, hc, _, ⟨e⟩⟩
  exact (OrderIso.isMeetDistributiveLattice_iff e).mpr
    (isMeetDistributiveLattice_closeds_of_isAntiExchangeClosure hc)

/-- **Main Lattice Characterization**: on a finite ground type `α`, a closure operator `c`
satisfies anti-exchange if and only if its closed-set lattice `c.Closeds` is meet-distributive
and every covering relation `G ⋖ F` in `c.Closeds` has subsingleton difference `F \ G`. -/
theorem isAntiExchangeClosure_iff_meetDistributiveLat {α : Type*} [Finite α]
    (c : ClosureOperator (Set α)) :
    IsAntiExchangeClosure c ↔
      IsMeetDistributiveLattice c.Closeds ∧
        ∀ G F : c.Closeds, G ⋖ F → ((F : Set α) \ (G : Set α)).Subsingleton := by
  refine ⟨fun hc ↦ ⟨isMeetDistributiveLattice_closeds_of_isAntiExchangeClosure hc,
      fun _ _ hGF ↦ hc.subsingleton_sdiff_of_covBy hGF⟩, fun ⟨_, hsub⟩ ↦ ?_⟩
  classical
  rw [isAntiExchangeClosure_iff_accessible]
  intro G F hGF
  obtain ⟨H, hcov, hHF⟩ := exists_covBy_le_of_lt hGF
  obtain ⟨x, hxH, hxG⟩ := exists_of_ssubset (hcov.lt : (G : Set α) ⊂ (H : Set α))
  have hins : insert x (G : Set α) = (H : Set α) := by
    ext y
    refine ⟨fun hy ↦ hy.elim (fun h ↦ h ▸ hxH) fun hyG ↦ hcov.le hyG, fun hyH ↦ ?_⟩
    exact if hyG : y ∈ (G : Set α) then Or.inr hyG
      else Or.inl (hsub G H hcov ⟨hyH, hyG⟩ ⟨hxH, hxG⟩)
  exact ⟨x, ⟨hHF hxH, hxG⟩, hins ▸ H.2⟩

end MeetDistributive

/-! ### Dual Antimatroids, Greedoid Shelling & Helly Number Bound -/

section AntimatroidHelly

/-- The *dual antimatroid* family of finite subsets `X : Finset α` whose complement
`Finset.univ \ X` is closed under `c : ClosureOperator (Set α)`. -/
def dualAntimatroid {α : Type*} [Fintype α] [DecidableEq α] (c : ClosureOperator (Set α)) :
    Set (Finset α) :=
  {X : Finset α | c ((Finset.univ \ X : Finset α) : Set α) = ((Finset.univ \ X : Finset α) : Set α)}

/-- Definitional equality for `dualAntimatroid`. -/
theorem dualAntimatroid_def {α : Type*} [Fintype α] [DecidableEq α]
    (c : ClosureOperator (Set α)) :
    dualAntimatroid c =
      {X : Finset α |
        c ((Finset.univ \ X : Finset α) : Set α) = ((Finset.univ \ X : Finset α) : Set α)} := by
  rw [dualAntimatroid]

/-- Membership characterization for `dualAntimatroid`. -/
@[simp, grind =]
theorem mem_dualAntimatroid_iff {α : Type*} [Fintype α] [DecidableEq α]
    {c : ClosureOperator (Set α)} {X : Finset α} :
    X ∈ dualAntimatroid c ↔ c.IsClosed ((Finset.univ \ X : Finset α) : Set α) :=
  c.isClosed_iff.symm

/-- Maximum cardinality of `extremePoints c F` over all closed sets `F : c.Closeds`. -/
noncomputable def maxExtremeCard {α : Type*} (c : ClosureOperator (Set α)) : ℕ :=
  sSup {n : ℕ | ∃ F : c.Closeds, (extremePoints c (F : Set α)).ncard = n}

/-- Definitional equality for `maxExtremeCard`. -/
theorem maxExtremeCard_def {α : Type*} (c : ClosureOperator (Set α)) :
    maxExtremeCard c =
      sSup {n : ℕ | ∃ F : c.Closeds, (extremePoints c (F : Set α)).ncard = n} := by
  rw [maxExtremeCard]

private lemma bddAbove_extremeCard_set {α : Type*} [Finite α]
    (c : ClosureOperator (Set α)) :
    BddAbove {n : ℕ | ∃ F : c.Closeds, (extremePoints c (F : Set α)).ncard = n} := by
  have := Fintype.ofFinite α
  refine ⟨Fintype.card α, ?_⟩
  rintro n ⟨F, rfl⟩
  exact (Set.ncard_le_ncard (subset_univ _)).trans_eq (by simp)

theorem ncard_extremePoints_le_maxExtremeCard {α : Type*} [Finite α]
    (c : ClosureOperator (Set α)) (F : c.Closeds) :
    (extremePoints c (F : Set α)).ncard ≤ maxExtremeCard c :=
  le_csSup (bddAbove_extremeCard_set c) ⟨F, rfl⟩

theorem exists_closed_ncard_extremePoints_eq_maxExtremeCard {α : Type*} [Finite α]
    (c : ClosureOperator (Set α)) :
    ∃ F : c.Closeds, (extremePoints c (F : Set α)).ncard = maxExtremeCard c := by
  have hne : {n : ℕ | ∃ F : c.Closeds, (extremePoints c (F : Set α)).ncard = n}.Nonempty :=
    ⟨_, ⟨⊤, rfl⟩⟩
  exact Nat.sSup_mem hne (bddAbove_extremeCard_set c)

private lemma coe_sdiff_erase {α : Type*} [Fintype α] [DecidableEq α]
    {X : Finset α} {e : α} (he : e ∈ X) :
    ((Finset.univ \ X.erase e : Finset α) : Set α) =
      insert e ((Finset.univ \ X : Finset α) : Set α) := by
  ext z
  simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and,
    mem_insert_iff]
  by_cases hze : z = e <;> simp [hze, he]

/-- A grounded closure operator `c` (`c ∅ = ∅`) on a finite type satisfies anti-exchange if and
only if `dualAntimatroid c` is an antimatroid on `Finset.univ`. -/
theorem isAntiExchangeClosure_iff_isAntimatroid_dualAntimatroid
    {α : Type*} [Fintype α] [DecidableEq α] (c : ClosureOperator (Set α))
    (hc0 : c ∅ = ∅) :
    IsAntiExchangeClosure c ↔ PaperLib.Greedoid.IsAntimatroid Finset.univ (dualAntimatroid c) := by
  rw [PaperLib.Greedoid.isAntimatroid_iff]
  constructor
  · intro hc
    refine ⟨fun X _ ↦ Finset.subset_univ X, ?_, ?_, ?_, ?_⟩
    · rw [mem_dualAntimatroid_iff]; simpa using c.isClosed_top
    · rw [mem_dualAntimatroid_iff, Finset.sdiff_self,
      Finset.coe_empty]; exact c.isClosed_iff.mpr hc0
    · intro X Y hX hY
      rw [mem_dualAntimatroid_iff] at hX hY ⊢
      have hEq : ((Finset.univ \ (X ∪ Y) : Finset α) : Set α) =
          ((Finset.univ \ X : Finset α) : Set α) ∩ ((Finset.univ \ Y : Finset α) : Set α) := by
        ext z; simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
          true_and, mem_inter_iff]; tauto
      have hle := c.closure_inf_le ((Finset.univ \ X : Finset α) : Set α)
        ((Finset.univ \ Y : Finset α) : Set α)
      rw [hX.closure_eq, hY.closure_eq] at hle
      exact hEq ▸ c.isClosed_iff_closure_le.mpr hle
    · intro X hX ⟨e0, he0⟩
      rw [mem_dualAntimatroid_iff] at hX
      let G : c.Closeds := ⟨((Finset.univ \ X : Finset α) : Set α), hX⟩
      have hGtop : G < ⊤ := lt_of_le_of_ne le_top fun hEq ↦ by
        have hmem : e0 ∈ (G : Set α) := by simp [hEq]
        simp [G, he0] at hmem
      obtain ⟨e, heG, hecl⟩ := (isAntiExchangeClosure_iff_accessible_top c).mp hc G hGtop
      have heX : e ∈ X := by_contra fun hnot ↦
        heG (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot⟩))
      exact ⟨e, heX, by rw [mem_dualAntimatroid_iff, coe_sdiff_erase heX]; exact hecl⟩
  · rintro ⟨_, _, _, _, hacc⟩
    classical
    rw [isAntiExchangeClosure_iff_accessible_top]
    intro G hG
    let X : Finset α := Finset.univ.filter (· ∉ (G : Set α))
    have hX_sdiff : ((Finset.univ \ X : Finset α) : Set α) = (G : Set α) := by ext z; simp [X]
    obtain ⟨z, _, hzG⟩ := exists_of_ssubset (hG : (G : Set α) ⊂ Set.univ)
    obtain ⟨e, heX, herase⟩ := hacc (by rw [mem_dualAntimatroid_iff, hX_sdiff]; exact G.2)
      ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzG⟩⟩
    rw [mem_dualAntimatroid_iff, coe_sdiff_erase heX, hX_sdiff] at herase
    exact ⟨e, (Finset.mem_filter.mp heX).2, herase⟩

/-- **Helly Number Bound**: for any finite family `ℱ : Finset (Set α)` of closed sets of a finite
anti-exchange closure operator `c` with empty intersection, there is a subfamily `𝒢 ⊆ ℱ` of
cardinality at most `max 1 (maxExtremeCard c)` with empty intersection. -/
theorem helly_bound_of_isAntiExchangeClosure {α : Type*} [Finite α]
    {c : ClosureOperator (Set α)} (hc : IsAntiExchangeClosure c)
    (ℱ : Finset (Set α)) (hℱcl : ∀ F ∈ ℱ, c F = F) (hℱempty : (⋂ F ∈ ℱ, F) = ∅) :
    ∃ 𝒢 ⊆ ℱ, 𝒢.card ≤ max 1 (maxExtremeCard c) ∧ (⋂ F ∈ 𝒢, F) = ∅ := by
  classical
  let candidates : Finset (Finset (Set α)) := ℱ.powerset.filter fun 𝒢 ↦ (⋂ F ∈ 𝒢, F) = ∅
  obtain ⟨𝒢, h𝒢mem, h𝒢min⟩ := Finset.exists_min_image candidates Finset.card
    ⟨ℱ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hℱempty⟩⟩
  rcases Finset.mem_filter.mp h𝒢mem with ⟨h𝒢pow, h𝒢empty⟩
  have h𝒢sub : 𝒢 ⊆ ℱ := Finset.mem_powerset.mp h𝒢pow
  by_cases h𝒢ne : 𝒢 = ∅
  · subst h𝒢ne; exact ⟨∅, Finset.empty_subset ℱ, by simp, h𝒢empty⟩
  · have hwitness : ∀ F ∈ 𝒢, ∃ x : α, x ∉ F ∧ ∀ H ∈ 𝒢, H ≠ F → x ∈ H := by
      intro F hF
      have hne_empty : (⋂ H ∈ 𝒢.erase F, H) ≠ ∅ := fun hEq ↦
        (Finset.card_erase_lt_of_mem hF).not_ge <| h𝒢min (𝒢.erase F) <| Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset F 𝒢).trans h𝒢sub), hEq⟩
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
      simp only [mem_iInter] at hx
      refine ⟨x, fun hxF ↦ ?_, fun H hH hHF ↦ hx H (Finset.mem_erase.mpr ⟨hHF, hH⟩)⟩
      exact (h𝒢empty ▸ mem_iInter₂.mpr fun H hH ↦
        if hHF : H = F then hHF ▸ hxF else hx H (Finset.mem_erase.mpr ⟨hHF, hH⟩) : x ∈ (∅ : Set α))
    choose x hx_not hx_other using hwitness
    let f : {F : Set α // F ∈ 𝒢} → α := fun F ↦ x F.1 F.2
    have hf_inj : Injective f := fun F₁ F₂ hEq ↦ by_contra fun hne ↦ by
      have hmem : f F₁ ∈ F₂.1 := hx_other F₁.1 F₁.2 F₂.1 F₂.2 (Ne.symm fun h ↦ hne (Subtype.ext h))
      rw [hEq] at hmem; exact hx_not F₂.1 F₂.2 hmem
    let X : Set α := Set.range f
    let A : Set α := c X
    have hX_sub_ext : X ⊆ extremePoints c A := by
      rintro _ ⟨⟨F, hF⟩, rfl⟩
      by_contra hnot
      have hsub_ext : extremePoints c A ⊆ X \ {x F hF} := fun z hz ↦
        ⟨extremePoints_closure_subset c X hz, fun hzx ↦
          hnot ((by have h := mem_singleton_iff.mp hzx; exact h : z = f ⟨F, hF⟩) ▸ hz)⟩
      have hX_diff_sub : X \ {x F hF} ⊆ F := by
        rintro _ ⟨⟨⟨H, hH⟩, rfl⟩, hne⟩; exact hx_other H hH F hF fun hEq ↦ hne (by subst hEq; rfl)
      have hxA : x F hF ∈ c (extremePoints c A) :=
        (convexGeometry_finiteKreinMilman_extremeHull hc (c.idempotent X)).1.symm ▸
          c.le_closure X ⟨⟨F, hF⟩, rfl⟩
      have hx_in_cF : x F hF ∈ c F := c.monotone (hsub_ext.trans hX_diff_sub) hxA
      rw [hℱcl F (h𝒢sub hF)] at hx_in_cF; exact hx_not F hF hx_in_cF
    have hcard_eq : 𝒢.card = X.ncard := by
      rw [← Fintype.card_coe 𝒢, ← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective hf_inj]
    have hcard_le : 𝒢.card ≤ maxExtremeCard c := hcard_eq ▸
      (Set.ncard_le_ncard hX_sub_ext).trans
        (ncard_extremePoints_le_maxExtremeCard c ⟨A, c.isClosed_closure X⟩)
    exact ⟨𝒢, h𝒢sub, hcard_le.trans (le_max_right 1 (maxExtremeCard c)), h𝒢empty⟩

/-- **Main Antimatroid, Shelling & Helly Theorem**: for a grounded closure operator `c`
(`c ∅ = ∅`) on a finite type `α`, (1) `IsAntiExchangeClosure c ↔ PaperLib.Greedoid.IsAntimatroid
Finset.univ (dualAntimatroid c)`, (2) under anti-exchange, `dualAntimatroid c` satisfies
greedoid augmentation and admits shelling chains from `∅` of length `X.card`, and (3) every
finite family of closed sets with empty intersection has a subfamily of size at most
`max 1 (maxExtremeCard c)` with empty intersection. -/
theorem antimatroidFeasible_greedoidShelling_hellyNum
    {α : Type*} [Fintype α] [DecidableEq α] (c : ClosureOperator (Set α))
    (hc0 : c ∅ = ∅) :
    (IsAntiExchangeClosure c ↔
      PaperLib.Greedoid.IsAntimatroid Finset.univ (dualAntimatroid c)) ∧
    (IsAntiExchangeClosure c →
      (∀ X ∈ dualAntimatroid c, ∀ Y ∈ dualAntimatroid c,
        X.card < Y.card → ∃ y ∈ Y \ X, insert y X ∈ dualAntimatroid c) ∧
      (∀ X ∈ dualAntimatroid c, ∃ chain : Fin (X.card + 1) → Finset α,
        chain 0 = ∅ ∧ chain (Fin.last X.card) = X ∧
        (∀ i : Fin (X.card + 1), chain i ∈ dualAntimatroid c) ∧
        (∀ i : Fin (X.card + 1), (chain i).card = i.1) ∧
        ∀ i : Fin X.card,
          ∃ x ∈ X \ chain i.castSucc, chain i.succ = insert x (chain i.castSucc)) ∧
      (∀ ℱ : Finset (Set α), (∀ F ∈ ℱ, c F = F) → (⋂ F ∈ ℱ, F) = ∅ →
        ∃ 𝒢 ⊆ ℱ, 𝒢.card ≤ max 1 (maxExtremeCard c) ∧ (⋂ F ∈ 𝒢, F) = ∅)) := by
  have hiff := isAntiExchangeClosure_iff_isAntimatroid_dualAntimatroid c hc0
  refine ⟨hiff, fun hc ↦ ?_⟩
  have hA : PaperLib.Greedoid.IsAntimatroid Finset.univ (dualAntimatroid c) := hiff.mp hc
  exact ⟨fun X hX Y hY hcard ↦ hA.isGreedoid.augment hX hY hcard,
    fun X hX ↦ hA.exists_chain hX, fun ℱ hℱcl hℱempty ↦
      helly_bound_of_isAntiExchangeClosure hc ℱ hℱcl hℱempty⟩

end AntimatroidHelly

/-! ### Poset Downsets, Tree Path Convexity & Non-Vacuity Witnesses -/

section PosetAndTree

/-- Downset closure operator on a partially ordered type `α`: `S ↦ {x | ∃ y ∈ S, x ≤ y}`. -/
def downsetClosureOp (α : Type*) [PartialOrder α] : ClosureOperator (Set α) :=
  ClosureOperator.mk' (fun S ↦ {x : α | ∃ y ∈ S, x ≤ y})
    (fun _ _ hST _ ⟨y, hy, hxy⟩ ↦ ⟨y, hST hy, hxy⟩)
    (fun _ x hx ↦ ⟨x, hx, le_rfl⟩)
    (fun _ _ ⟨_y, ⟨z, hz, hyz⟩, hxy⟩ ↦ ⟨z, hz, hxy.trans hyz⟩)

theorem downsetClosureOp_apply (α : Type*) [PartialOrder α] (S : Set α) :
    downsetClosureOp α S = {x : α | ∃ y ∈ S, x ≤ y} := by rw [downsetClosureOp]; rfl

@[grind =] theorem mem_downsetClosureOp_iff {α : Type*} [PartialOrder α] {S : Set α}
    {x : α} : x ∈ downsetClosureOp α S ↔ ∃ y ∈ S, x ≤ y := by rw [downsetClosureOp_apply]; rfl

@[simp] theorem downsetClosureOp_empty (α : Type*) [PartialOrder α] :
    downsetClosureOp α ∅ = ∅ := by ext x; simp [mem_downsetClosureOp_iff]

/-- The downset closure operator on any poset satisfies anti-exchange. -/
theorem isAntiExchangeClosure_downsetClosureOp (α : Type*) [PartialOrder α] :
    IsAntiExchangeClosure (downsetClosureOp α) := by
  intro A x y hx hy hyx hne hxy
  rw [mem_downsetClosureOp_iff] at hx hy hyx hxy
  rcases hyx with ⟨u, hu, hyu⟩
  rcases mem_insert_iff.mp hu with rfl | huA
  · rcases hxy with ⟨v, hv, hxv⟩
    rcases mem_insert_iff.mp hv with rfl | hvA
    · exact hne (le_antisymm hxv hyu)
    · exact hx ⟨v, hvA, hxv⟩
  · exact hy ⟨u, huA, hyu⟩

/-- A vertex subset `S : Set V` of a simple graph `T` is *path-convex* if for every `u, v ∈ S`
and every path `p : T.Walk u v`, all vertices of `p.support` lie in `S`. -/
def IsPathConvex {V : Type*} (T : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ p : T.Walk u v, p.IsPath → ∀ w ∈ p.support, w ∈ S

/-- Definitional equality for `IsPathConvex`. -/
theorem isPathConvex_def {V : Type*} (T : SimpleGraph V) (S : Set V) :
    IsPathConvex T S =
      (∀ u ∈ S, ∀ v ∈ S, ∀ p : T.Walk u v, p.IsPath → ∀ w ∈ p.support, w ∈ S) := by
  rw [IsPathConvex]

/-- Logical characterization of `IsPathConvex`. -/
@[grind =]
theorem isPathConvex_iff {V : Type*} {T : SimpleGraph V} {S : Set V} :
    IsPathConvex T S ↔ ∀ u ∈ S, ∀ v ∈ S, ∀ p : T.Walk u v, p.IsPath → ∀ w ∈ p.support, w ∈ S :=
  Iff.rfl

theorem isPathConvex_empty {V : Type*} (T : SimpleGraph V) : IsPathConvex T ∅ :=
  fun _ hu ↦ (notMem_empty _ hu).elim

theorem isPathConvex_univ {V : Type*} (T : SimpleGraph V) : IsPathConvex T Set.univ :=
  fun _ _ _ _ _ _ _ _ ↦ mem_univ _

theorem isPathConvex_sInter {V : Type*} (T : SimpleGraph V) {ℱ : Set (Set V)}
    (hℱ : ∀ C ∈ ℱ, IsPathConvex T C) : IsPathConvex T (⋂₀ ℱ) :=
  fun u hu v hv p hp w hw C hC ↦ hℱ C hC u (hu C hC) v (hv C hC) p hp w hw

theorem isPathConvex_singleton {V : Type*} (T : SimpleGraph V) (x : V) :
    IsPathConvex T {x} := by
  intro u hu v hv p hp w hw
  rcases mem_singleton_iff.mp hu with rfl
  rcases mem_singleton_iff.mp hv with rfl
  rcases SimpleGraph.Walk.isPath_iff_nil.mp hp with ⟨⟩; simpa using hw

/-- The *tree path-convex hull* closure operator on a simple graph `T`, sending `S : Set V` to
the intersection of all path-convex supersets of `S`. -/
def treeConvexClosure {V : Type*} (T : SimpleGraph V) : ClosureOperator (Set V) :=
  ClosureOperator.ofPred (fun S ↦ ⋂₀ {C : Set V | IsPathConvex T C ∧ S ⊆ C})
    (IsPathConvex T)
    (fun _ _ hx _ ⟨_, hSC⟩ ↦ hSC hx)
    (fun _ ↦ isPathConvex_sInter T fun _ h ↦ h.1)
    (fun _ _ hST hT ↦ sInter_subset_of_mem ⟨hT, hST⟩)

theorem treeConvexClosure_apply {V : Type*} (T : SimpleGraph V) (S : Set V) :
    treeConvexClosure T S = ⋂₀ {C : Set V | IsPathConvex T C ∧ S ⊆ C} := by
  rw [treeConvexClosure]; rfl

@[simp, grind =] theorem isClosed_treeConvexClosure_iff {V : Type*} {T : SimpleGraph V}
    {S : Set V} : (treeConvexClosure T).IsClosed S ↔ IsPathConvex T S := Iff.rfl

@[simp] theorem treeConvexClosure_empty {V : Type*} (T : SimpleGraph V) :
    treeConvexClosure T ∅ = ∅ :=
  (isClosed_treeConvexClosure_iff.mpr (isPathConvex_empty T)).closure_eq

/-- For every finite tree `T`, the path-convex closure operator `treeConvexClosure T` satisfies
anti-exchange. -/
theorem isAntiExchangeClosure_treeConvexClosure {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : IsAntiExchangeClosure (treeConvexClosure T) := by
  classical
  rw [isAntiExchangeClosure_iff_accessible_top]
  intro G hG
  have hGconv : IsPathConvex T (G : Set V) := isClosed_treeConvexClosure_iff.mp G.2
  have ⟨y₀, hy₀⟩ : ∃ y₀ : V, y₀ ∉ (G : Set V) := by_contra fun hnot ↦
    hG.ne (Subtype.ext (eq_univ_iff_forall.mpr fun v ↦ by_contra fun hv ↦ hnot ⟨v, hv⟩))
  rcases Set.eq_empty_or_nonempty (G : Set V) with hGempty | ⟨g₀, hg₀⟩
  · refine ⟨y₀, by simp [hGempty], ?_⟩
    rw [isClosed_treeConvexClosure_iff, hGempty, insert_empty_eq]
    exact isPathConvex_singleton T y₀
  · obtain ⟨d, _, hd_fst, hd_snd⟩ :=
      (hT.connected g₀ y₀).some.exists_boundary_dart (G : Set V) hg₀ hy₀
    refine ⟨d.snd, hd_snd, ?_⟩
    rw [isClosed_treeConvexClosure_iff]
    have step : ∀ {u : V}, u ∈ (G : Set V) → ∀ {q : T.Walk u d.snd}, q.IsPath →
        ∀ z ∈ q.support, z ∈ insert d.snd (G : Set V) := by
      intro u huG q hq z hz
      let p₀ := (hT.connected u d.fst).some.toPath
      have hp₀_supp : ∀ t ∈ p₀.1.support, t ∈ (G : Set V) :=
        fun t ht ↦ hGconv u huG d.fst hd_fst p₀.1 p₀.2 t ht
      have hconcat : (p₀.1.concat d.adj).IsPath :=
        p₀.2.concat (fun hmem ↦ hd_snd (hp₀_supp d.snd hmem)) d.adj
      have hq_eq : q = p₀.1.concat d.adj :=
        Subtype.mk.inj <| (hT.isAcyclic.subsingleton_path u d.snd).elim ⟨q, hq⟩ ⟨_, hconcat⟩
      rw [hq_eq, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz_p₀ | rfl
      · exact mem_insert_of_mem d.snd (hp₀_supp z hz_p₀)
      · exact mem_insert d.snd _
    intro a ha b hb p hp z hz
    rcases mem_insert_iff.mp ha with rfl | haG <;> rcases mem_insert_iff.mp hb with rfl | hbG
    · rcases SimpleGraph.Walk.isPath_iff_nil.mp hp with ⟨⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      rw [hz]; exact mem_insert d.snd (G : Set V)
    · exact step hbG hp.reverse z (by simpa using hz)
    · exact step haG hp z hz
    · exact mem_insert_of_mem d.snd (hGconv a haG b hbG p hp z hz)

/-- Uniform rank-2 closure operator on `Fin 3`, sending every nontrivial subset to `Set.univ`
and fixing `∅` and singletons. Serves as a concrete non-anti-exchange closure witness. -/
noncomputable def uniformPairClosureFin3 : ClosureOperator (Set (Fin 3)) :=
  ClosureOperator.mk' (fun S ↦ @ite _ S.Nontrivial (Classical.propDecidable _) Set.univ S)
    (fun S T hST ↦ by
      dsimp only; split_ifs with hS hT
      · exact Subset.rfl
      · exact (hT (hS.mono hST)).elim
      · exact subset_univ _
      · exact hST)
    (fun _ ↦ by split_ifs <;> [exact subset_univ _; exact Subset.rfl])
    (fun S ↦ by
      have huniv : (Set.univ : Set (Fin 3)).Nontrivial := ⟨0, mem_univ _, 1, mem_univ _, by decide⟩
      by_cases hS : S.Nontrivial
      · simp only [hS, ↓reduceIte, huniv]; exact Subset.rfl
      · simp only [hS, ↓reduceIte]; exact Subset.rfl)

theorem uniformPairClosureFin3_apply (S : Set (Fin 3)) [Decidable S.Nontrivial] :
    uniformPairClosureFin3 S = if S.Nontrivial then Set.univ else S := by
  have h : uniformPairClosureFin3 S =
      @ite _ S.Nontrivial (Classical.propDecidable _) Set.univ S := by
    rw [uniformPairClosureFin3]; rfl
  rw [h]; split_ifs <;> rfl

@[simp] theorem uniformPairClosureFin3_empty : uniformPairClosureFin3 ∅ = ∅ := by
  classical
  simp [uniformPairClosureFin3_apply]

theorem not_isAntiExchangeClosure_uniformPairClosureFin3 :
    ¬ IsAntiExchangeClosure uniformPairClosureFin3 := by
  classical
  intro hc
  have h0_not : ¬ ({0} : Set (Fin 3)).Nontrivial :=
    fun ⟨_, ha, _, hb, hab⟩ ↦ hab (ha.trans hb.symm)
  have hnt1 : (insert 1 ({0} : Set (Fin 3))).Nontrivial :=
    ⟨1, mem_insert 1 _, 0, mem_insert_of_mem _ rfl, by decide⟩
  have hnt2 : (insert 2 ({0} : Set (Fin 3))).Nontrivial :=
    ⟨2, mem_insert 2 _, 0, mem_insert_of_mem _ rfl, by decide⟩
  exact hc {0} 1 2 (by simp [uniformPairClosureFin3_apply, h0_not])
    (by simp [uniformPairClosureFin3_apply, h0_not])
    (by simp [uniformPairClosureFin3_apply, hnt1]) (by decide)
    (by simp [uniformPairClosureFin3_apply, hnt2])

private lemma pathGraph3_isPathConvex_sdiff_leaf {l : Fin 3} (hl : l = 0 ∨ l = 2) :
    IsPathConvex (SimpleGraph.pathGraph 3) (Set.univ \ {l}) := by
  intro u hu v hv p hp w hw
  by_contra hw_not
  have hwl : w = l := by simpa using hw_not
  rw [hwl] at hw
  obtain ⟨q, r, _, _, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hw
  subst hp_eq
  have hadj1 : ∀ {x : Fin 3} (s : (SimpleGraph.pathGraph 3).Walk l x),
      l ≠ x → (1 : Fin 3) ∈ s.support ∧ (1 : Fin 3) ∈ s.tail.support := by
    intro x s hlx
    cases s with
    | nil => exact (hlx rfl).elim
    | @cons _ a _ hadj s' =>
      have ha1 : a = 1 := by
        fin_cases a <;> rcases hl with rfl | rfl <;> simp_all [SimpleGraph.pathGraph_adj]
      subst ha1; simp [s'.start_mem_support]
  have hr_not_nil : ¬ r.Nil := by rintro ⟨⟩; exact hv.2 rfl
  exact (hp.disjoint_support_of_append hr_not_nil)
    (by simpa using (hadj1 q.reverse fun h ↦ hu.2 (mem_singleton_iff.mpr h.symm)).1)
    (hadj1 r fun h ↦ hv.2 (mem_singleton_iff.mpr h.symm)).2

private lemma pathGraph3_isPathConvex_zero_one :
    IsPathConvex (SimpleGraph.pathGraph 3) ({0, 1} : Set (Fin 3)) := by
  have hEq : ({0, 1} : Set (Fin 3)) = Set.univ \ {2} := by ext x; fin_cases x <;> simp
  exact hEq ▸ pathGraph3_isPathConvex_sdiff_leaf (Or.inr rfl)

/-- **Poset Downset, Tree Shelling & Separation Witness on `Fin 3`**:
(a) `downsetClosureOp (Fin 3)` is a grounded anti-exchange closure and its dual is an antimatroid;
(b) the 3-vertex path tree `SimpleGraph.pathGraph 3` (`0 - 1 - 2`) has grounded anti-exchange
`treeConvexClosure`, meet-distributive closed-set lattice, extreme-point hull `{0, 2}` of `univ`,
and fails distributivity via `{0, 1} ⊓ ({0} ⊔ {2}) ≠ ({0, 1} ⊓ {0}) ⊔ ({0, 1} ⊓ {2})`;
(c) `uniformPairClosureFin3` sends pairs to `Set.univ` and fails anti-exchange. -/
private theorem posetDownsets_treeShelling_antimatroid_witness :
    (IsAntiExchangeClosure (downsetClosureOp (Fin 3)) ∧
      downsetClosureOp (Fin 3) ∅ = ∅ ∧
      PaperLib.Greedoid.IsAntimatroid Finset.univ (dualAntimatroid (downsetClosureOp (Fin 3)))) ∧
    ((SimpleGraph.pathGraph 3).IsTree ∧
      IsAntiExchangeClosure (treeConvexClosure (SimpleGraph.pathGraph 3)) ∧
      treeConvexClosure (SimpleGraph.pathGraph 3) ∅ = ∅ ∧
      IsMeetDistributiveLattice (treeConvexClosure (SimpleGraph.pathGraph 3)).Closeds ∧
      extremePoints (treeConvexClosure (SimpleGraph.pathGraph 3)) Set.univ = {0, 2} ∧
      treeConvexClosure (SimpleGraph.pathGraph 3) {0, 2} = Set.univ ∧
      ∃ a b c : (treeConvexClosure (SimpleGraph.pathGraph 3)).Closeds,
        (a : Set (Fin 3)) = {0, 1} ∧
        (b : Set (Fin 3)) = {0} ∧
        (c : Set (Fin 3)) = {2} ∧
        a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c)) ∧
    (uniformPairClosureFin3 ∅ = ∅ ∧
      uniformPairClosureFin3 {0, 1} = Set.univ ∧
      uniformPairClosureFin3 {0, 2} = Set.univ ∧
      uniformPairClosureFin3 {1, 2} = Set.univ ∧
      ¬ IsAntiExchangeClosure uniformPairClosureFin3) := by
  let T := SimpleGraph.pathGraph 3
  let cT := treeConvexClosure T
  have hT : T.IsTree := SimpleGraph.isTree_pathGraph_add_one 2
  have hcT : IsAntiExchangeClosure cT := isAntiExchangeClosure_treeConvexClosure hT
  let p02 : T.Walk 0 2 :=
    SimpleGraph.Walk.cons (v := (1 : Fin 3)) (by decide) (SimpleGraph.Walk.cons (by decide) .nil)
  have hp02 : p02.IsPath := SimpleGraph.Walk.IsPath.mk' (by decide)
  have h1_p02 : (1 : Fin 3) ∈ p02.support := by simp [p02]
  have h02_univ : cT {0, 2} = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by
    fin_cases x
    · exact cT.le_closure _ (by simp)
    · rw [treeConvexClosure_apply]; rintro C ⟨hC, hSC⟩
      exact hC 0 (hSC (by simp)) 2 (hSC (by simp)) p02 hp02 1 h1_p02
    · exact cT.le_closure _ (by simp)
  have hext : extremePoints cT Set.univ = {0, 2} := by
    ext x
    have htop : cT.IsClosed (Set.univ : Set (Fin 3)) := cT.isClosed_top
    rw [mem_extremePoints_iff_isClosed_sdiff htop, isClosed_treeConvexClosure_iff]
    fin_cases x
    · simpa using pathGraph3_isPathConvex_sdiff_leaf (Or.inl rfl)
    · refine ⟨fun ⟨_, hcl⟩ ↦ ?_, by simp⟩
      have hsub : ({0, 2} : Set (Fin 3)) ⊆ Set.univ \ {1} := by intro y hy; fin_cases y <;> simp_all
      exact absurd rfl (hcl 0 (hsub (by simp)) 2 (hsub (by simp)) p02 hp02 1 h1_p02).2
    · simpa using pathGraph3_isPathConvex_sdiff_leaf (Or.inr rfl)
  let a : cT.Closeds := ⟨{0, 1}, pathGraph3_isPathConvex_zero_one⟩
  let b : cT.Closeds := ⟨{0}, isPathConvex_singleton T 0⟩
  let c' : cT.Closeds := ⟨{2}, isPathConvex_singleton T 2⟩
  have hnd : a ⊓ (b ⊔ c') ≠ (a ⊓ b) ⊔ (a ⊓ c') := fun hEq ↦ by
    have h1_lhs : (1 : Fin 3) ∈ ((a ⊓ (b ⊔ c') : cT.Closeds) : Set (Fin 3)) := by
      have hbcu : (b : Set (Fin 3)) ∪ (c' : Set (Fin 3)) = {0, 2} := by
        ext z; fin_cases z <;> simp [b, c']
      rw [coe_inf_closeds, coe_sup_closeds]
      exact ⟨by simp [a], by rw [hbcu, h02_univ]; trivial⟩
    rw [hEq, coe_sup_closeds, coe_inf_closeds, coe_inf_closeds] at h1_lhs
    have h_rhs : ((a : Set (Fin 3)) ∩ b) ∪ ((a : Set (Fin 3)) ∩ c') = {0} := by
      ext z; fin_cases z <;> simp [a, b, c']
    rw [h_rhs, b.2.closure_eq] at h1_lhs
    exact (by decide : (1 : Fin 3) ∉ ({0} : Set (Fin 3))) h1_lhs
  have hpair : ∀ {x y : Fin 3}, x ≠ y → uniformPairClosureFin3 {x, y} = Set.univ := by
    classical
    intro x y hxy
    simp [uniformPairClosureFin3_apply,
      show ({x, y} : Set (Fin 3)).Nontrivial from ⟨x, by simp, y, by simp, hxy⟩]
  exact ⟨⟨isAntiExchangeClosure_downsetClosureOp (Fin 3), downsetClosureOp_empty (Fin 3),
      (isAntiExchangeClosure_iff_isAntimatroid_dualAntimatroid _
        (downsetClosureOp_empty (Fin 3))).mp (isAntiExchangeClosure_downsetClosureOp (Fin 3))⟩,
    ⟨hT, hcT, treeConvexClosure_empty T,
      isMeetDistributiveLattice_closeds_of_isAntiExchangeClosure hcT,
      hext, h02_univ, a, b, c', rfl, rfl, rfl, hnd⟩,
    ⟨uniformPairClosureFin3_empty, hpair (by decide), hpair (by decide), hpair (by decide),
      not_isAntiExchangeClosure_uniformPairClosureFin3⟩⟩

end PosetAndTree

end PaperLib.Order.AntimatroidBekicSemimod
