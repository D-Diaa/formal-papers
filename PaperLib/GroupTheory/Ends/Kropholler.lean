module

public import PaperLib.GroupTheory.Ends.NestedCut
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Torsion
public import TauCeti.GroupTheory.GTree.Basic

import PaperLib.GroupTheory.Ends.DunwoodyTree
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.GroupTheory.GTree.FixedPoint

/-!
# Relative Almost-Invariant Subsets and the Kropholler Conjecture

This module develops Scott's relative calculus of right `H`-coset finite subsets and right
`H`-almost invariant subsets for a group pair `(G, H)` (`H ≤ G`), proves finite-order ellipticity
on Serre `G`-trees (`TauCeti.GTree.IsElliptic.of_pow_eq_one`), bridges the `H = ⊥` case to
directed Cayley edge boundaries (`Group.cutBoundary`, `Group.IsAlmostInvariant`,
`Group.IsProperAlmostInvariant`), formulates Kropholler's conjecture (1988) on `G`-trees
(`TauCeti.GTree`), and proves base cases together with explicit examples on `ℤ` and `ℤ × ℤ`:

1. **Right `H`-coset finiteness and subgroup index characterization**
   (`Subgroup.IsRightCosetFinite`, `Subgroup.isRightCosetFinite_univ_iff`,
   `Subgroup.isRightCosetFinite_coe_iff`): closure under subsets, finite unions, intersections,
   differences, symmetric differences, right translation, and finite right multiplication, together
   with the characterization that a subgroup `K ≤ G` is `H`-finite in `G` if and only if
   `((H ⊓ K).subgroupOf K).FiniteIndex`.
2. **Relative `H`-almost equality, right `H`-almost invariance, and relative finite generation**
   (`Subgroup.IsAlmostEqual`, `Subgroup.almostEqualSetoid`, `Subgroup.IsRightAlmostInvariant`,
   `Subgroup.IsProperRightAlmostInvariant`, `Subgroup.IsFinitelyGeneratedOver`): equivalence
   relation structure of `=ᵃ_H`, invariance under complementation and right translation, stability
   under `H`-almost equality, and vacuity of proper right `H`-almost invariant sets when
   `[H.FiniteIndex]`.
3. **Bridge at `H = ⊥` to Cayley cut boundaries**
   (`Group.isRightAlmostInvariant_bot_iff_isAlmostInvariant`,
   `Group.isProperRightAlmostInvariant_bot_iff_isProperAlmostInvariant`): for any finite symmetric
   generating set `S` of `G`, `(⊥ : Subgroup G).IsRightAlmostInvariant A` and
   `(⊥ : Subgroup G).IsProperRightAlmostInvariant A` agree with `Group.IsAlmostInvariant S A` and
   `Group.IsProperAlmostInvariant S A`.
4. **The Kropholler Conjecture and base cases**
   (`Group.KrophollerConjectureFor`, `Group.KrophollerConjectureUniv`,
   `Group.KrophollerConjecture`, `MulEquiv.krophollerConjectureFor_iff`,
   `Group.krophollerConjectureFor_of_finiteIndex`,
   `Group.krophollerConjectureFor_bot_of_fg_torsionFree`,
   `Group.isProperRightAlmostInvariant_bot_intNonnegRay`,
   `Group.krophollerConjectureFor_int_bot`,
   `Group.not_exists_isProperRightAlmostInvariant_bot_z2`): isomorphism invariance, the
   finite-index base case, Stallings' finitely generated torsion-free base case at `H = ⊥` via
   Dunwoody's structure tree `Group.dunwoodyGTree`, the example on `Multiplicative ℤ`, and the
   absence of proper `⊥`-almost invariant sets on `Multiplicative (ℤ × ℤ)`.

## Main declarations

* `TauCeti.GTree.IsElliptic.of_pow_eq_one`
* `Subgroup.IsRightCosetFinite`, `Subgroup.isRightCosetFinite_univ_iff`,
  `Subgroup.isRightCosetFinite_coe_iff`
* `Subgroup.IsAlmostEqual`, `Subgroup.almostEqualSetoid`
* `Subgroup.IsRightAlmostInvariant`, `Subgroup.IsProperRightAlmostInvariant`,
  `Subgroup.IsProperRightAlmostInvariant.isRightAlmostInvariant`,
  `Subgroup.not_isProperRightAlmostInvariant_of_finiteIndex`
* `Subgroup.IsFinitelyGeneratedOver`, `Subgroup.isFinitelyGeneratedOver_bot_iff_fg`
* `Group.isRightAlmostInvariant_bot_iff_isAlmostInvariant`,
  `Group.isProperRightAlmostInvariant_bot_iff_isProperAlmostInvariant`
* `Group.KrophollerConjectureFor`, `Group.KrophollerConjectureUniv`, `Group.KrophollerConjecture`
* `MulEquiv.krophollerConjectureFor_iff`, `Group.krophollerConjectureFor_of_finiteIndex`,
  `Group.krophollerConjectureFor_bot_of_fg_torsionFree`
* `Group.isProperRightAlmostInvariant_bot_intNonnegRay`, `Group.intNonnegRay_mul_bot`,
  `Group.krophollerConjectureFor_int_bot`, `Group.not_exists_isProperRightAlmostInvariant_bot_z2`
-/

public section

open scoped Pointwise

universe u v w

namespace TauCeti.GTree

open TauCeti.SerreGraph

variable {G : Type w} [Group G] (T : TauCeti.GTree.{u, v} G)

/-- Every finite-order element (`0 < n`, `g ^ n = 1`) of a group `G` acting on a Serre `G`-tree `T`
is elliptic (fixes at least one vertex of `T`). -/
theorem IsElliptic.of_pow_eq_one {g : G} {n : ℕ} (hn : 0 < n) (hgn : g ^ n = 1) :
    T.IsElliptic g := by
  obtain ⟨v, hv⟩ := T.exists_dist_eq_translationLength g
  by_cases hgv : g • v = v
  · exact T.isElliptic_iff.mpr ⟨v, hgv⟩
  exfalso
  have hpos : 0 < T.dist v (g • v) :=
    Nat.pos_of_ne_zero fun hd ↦ hgv ((dist_eq_zero_iff (T.nonempty_path v (g • v))).mp hd).symm
  obtain ⟨p, hp, -⟩ := T.isTree.existsUnique_isReduced v (g • v)
  by_cases hg : ∀ e ∈ (Path.darts T.toSerreGraph p).getLast?,
      ∀ f ∈ (Path.darts T.toSerreGraph p).head?, g • f ≠ T.rev e
  · have hpow := TauCeti.GTree.dist_pow_smul_eq_mul hp hg n
    rw [hgn, one_smul, dist_self] at hpow
    exact (Nat.mul_pos hn hpos).ne hpow
  · push Not at hg
    rcases hg with ⟨e, he, f, hf, hgf⟩
    generalize hv' : g • v = v' at p hp he hf
    cases p with
    | nil => simp at he
    | @cons w _ p₁ e_hom =>
      have he_eq : e = e_hom.1 := by
        simp only [Path.darts_cons, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.mem_def, Option.some.injEq] at he
        exact he.symm
      by_cases hd : Path.darts T.toSerreGraph p₁ = []
      · have hf_eq : f = e_hom.1 := by
          simp only [Path.darts_cons, hd, List.nil_append, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hf
          exact hf.symm
        rw [hf_eq, he_eq] at hgf
        exact T.smul_ne_rev g e_hom.1 hgf
      · have hf₁ : f ∈ (Path.darts T.toSerreGraph p₁).head? := by
          rwa [Path.darts_cons, List.head?_append_of_ne_nil _ hd] at hf
        obtain ⟨q, r, hp₁_eq⟩ :=
          Path.exists_eq_cons_comp_of_mem_darts T.toSerreGraph p₁ (List.mem_of_mem_head? hf₁)
        have hw : g • T.tgt f = w := by
          calc g • T.tgt f = T.tgt (g • f) := (T.tgt_smul g f).symm
            _ = T.tgt (T.rev e_hom.1) := by rw [hgf, he_eq]
            _ = T.src e_hom.1 := T.tgt_rev e_hom.1
            _ = w := e_hom.2.1
        have hlen_tl : T.translationLength g = q.length + 1 + r.length + 1 := by
          calc T.translationLength g = T.dist v v' := by rw [← hv', hv]
            _ = (p₁.cons e_hom).length := T.isTree.isAcyclic.dist_eq_length hp
            _ = p₁.length + 1 := by rw [Quiver.Path.length_cons]
            _ = q.length + 1 + r.length + 1 := by
              rw [hp₁_eq, Quiver.Path.length_comp, Quiver.Path.length_cons]
        have hle_min : T.translationLength g ≤ r.length := by
          calc T.translationLength g ≤ T.dist (T.tgt f) (g • T.tgt f) :=
                T.translationLength_le g (T.tgt f)
            _ = T.dist (T.tgt f) w := by rw [hw]
            _ ≤ r.length := dist_le_length r
        omega

end TauCeti.GTree

namespace Subgroup

section RelativeAlmostInvariant

variable {G : Type u} [Group G]

/-! ### Right `H`-coset finiteness -/

/-- A subset `S ⊆ G` is right `H`-coset finite (`H`-finite) if `S ⊆ H * F` for some finite subset
`F : Finset G`, i.e., `S` is covered by finitely many right cosets `H g` of `H` in `G`. -/
def IsRightCosetFinite (H : Subgroup G) (S : Set G) : Prop :=
  ∃ F : Finset G, S ⊆ (H : Set G) * (F : Set G)

/-- Definitional unfolding of `Subgroup.IsRightCosetFinite`. -/
theorem isRightCosetFinite_def (H : Subgroup G) (S : Set G) :
    H.IsRightCosetFinite S ↔ ∃ F : Finset G, S ⊆ (H : Set G) * (F : Set G) := Iff.rfl

/-- The empty subset is right `H`-coset finite. -/
@[simp, grind .] theorem isRightCosetFinite_empty (H : Subgroup G) :
    H.IsRightCosetFinite ∅ :=
  ⟨∅, Set.empty_subset _⟩

/-- `Subgroup.IsRightCosetFinite` is downward closed under subset inclusion. -/
theorem IsRightCosetFinite.mono {H : Subgroup G} {S T : Set G}
    (hT : H.IsRightCosetFinite T) (hST : S ⊆ T) : H.IsRightCosetFinite S :=
  let ⟨F, hF⟩ := hT
  ⟨F, hST.trans hF⟩

/-- `Subgroup.IsRightCosetFinite` is upward monotone in the subgroup `H ≤ K`. -/
theorem IsRightCosetFinite.of_le {H K : Subgroup G} {S : Set G}
    (hS : H.IsRightCosetFinite S) (hHK : H ≤ K) : K.IsRightCosetFinite S :=
  let ⟨F, hF⟩ := hS
  ⟨F, hF.trans (Set.mul_subset_mul_right hHK)⟩

/-- Binary union of right `H`-coset finite sets is right `H`-coset finite. -/
theorem IsRightCosetFinite.union {H : Subgroup G} {S T : Set G}
    (hS : H.IsRightCosetFinite S) (hT : H.IsRightCosetFinite T) :
    H.IsRightCosetFinite (S ∪ T) := by
  classical
  rcases hS with ⟨F₁, hF₁⟩
  rcases hT with ⟨F₂, hF₂⟩
  refine ⟨F₁ ∪ F₂, Set.union_subset (hF₁.trans ?_) (hF₂.trans ?_)⟩
  · exact Set.mul_subset_mul_left (by simp)
  · exact Set.mul_subset_mul_left (by simp)

/-- `S ∪ T` is right `H`-coset finite if and only if both `S` and `T` are. -/
@[simp, grind =] theorem isRightCosetFinite_union_iff {H : Subgroup G} {S T : Set G} :
    H.IsRightCosetFinite (S ∪ T) ↔ H.IsRightCosetFinite S ∧ H.IsRightCosetFinite T :=
  ⟨fun h ↦ ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩,
   fun ⟨hS, hT⟩ ↦ hS.union hT⟩

/-- Intersection with an arbitrary subset on the right preserves `IsRightCosetFinite`. -/
theorem IsRightCosetFinite.inter_of_left {H : Subgroup G} {S : Set G}
    (hS : H.IsRightCosetFinite S) (T : Set G) : H.IsRightCosetFinite (S ∩ T) :=
  hS.mono Set.inter_subset_left

/-- Intersection with an arbitrary subset on the left preserves `IsRightCosetFinite`. -/
theorem IsRightCosetFinite.inter_of_right {H : Subgroup G} {T : Set G}
    (hT : H.IsRightCosetFinite T) (S : Set G) : H.IsRightCosetFinite (S ∩ T) :=
  hT.mono Set.inter_subset_right

/-- Set difference preserves `IsRightCosetFinite` in the first argument. -/
theorem IsRightCosetFinite.diff {H : Subgroup G} {S : Set G}
    (hS : H.IsRightCosetFinite S) (T : Set G) : H.IsRightCosetFinite (S \ T) :=
  hS.mono Set.sdiff_subset

/-- Symmetric difference of two right `H`-coset finite sets is right `H`-coset finite. -/
theorem IsRightCosetFinite.symmDiff {H : Subgroup G} {S T : Set G}
    (hS : H.IsRightCosetFinite S) (hT : H.IsRightCosetFinite T) :
    H.IsRightCosetFinite (symmDiff S T) := by
  rw [Set.symmDiff_def]
  exact (hS.diff T).union (hT.diff S)

/-- Every subgroup `H` is right `H`-coset finite as a subset of `G`. -/
@[simp] theorem isRightCosetFinite_coe_self (H : Subgroup G) :
    H.IsRightCosetFinite (H : Set G) :=
  ⟨{1}, by simp⟩

/-- Every singleton `{g}` is right `H`-coset finite. -/
theorem IsRightCosetFinite.singleton (H : Subgroup G) (g : G) :
    H.IsRightCosetFinite {g} :=
  ⟨{g}, Set.singleton_subset_iff.mpr ⟨1, H.one_mem, g, by simp, one_mul g⟩⟩

/-- Every finite subset of `G` is right `H`-coset finite. -/
theorem IsRightCosetFinite.of_finite {H : Subgroup G} {S : Set G} (hS : S.Finite) :
    H.IsRightCosetFinite S := by
  obtain ⟨F, rfl⟩ := hS.exists_finset_coe
  exact ⟨F, fun x hx ↦ ⟨1, H.one_mem, x, hx, one_mul x⟩⟩

private theorem mem_mul_singleton_iff (S : Set G) (g x : G) :
    x ∈ S * {g} ↔ x * g⁻¹ ∈ S := by
  constructor
  · rintro ⟨a, ha, _, rfl, rfl⟩
    simpa [mul_assoc] using ha
  · intro hx
    exact ⟨x * g⁻¹, hx, g, rfl, inv_mul_cancel_right x g⟩

private theorem mul_singleton_mul_inv_singleton (S : Set G) (g : G) :
    S * {g} * {g⁻¹} = S := by
  rw [mul_assoc, Set.singleton_mul_singleton, mul_inv_cancel, Set.singleton_one, mul_one]

/-- Right translation by `{g}` preserves `Subgroup.IsRightCosetFinite`. -/
@[grind =] theorem isRightCosetFinite_mul_singleton_iff {H : Subgroup G} {S : Set G}
    {g : G} : H.IsRightCosetFinite (S * {g}) ↔ H.IsRightCosetFinite S := by
  have fwd : ∀ (X : Set G) (x : G), H.IsRightCosetFinite X → H.IsRightCosetFinite (X * {x}) := by
    classical
    rintro X x ⟨F, hF⟩
    refine ⟨F * {x}, (Set.mul_subset_mul_right hF).trans ?_⟩
    rw [Finset.coe_mul, Finset.coe_singleton, mul_assoc]
  exact ⟨fun h ↦ mul_singleton_mul_inv_singleton S g ▸ fwd (S * {g}) g⁻¹ h, fwd S g⟩

/-- Preimage under right multiplication by `g` preserves `Subgroup.IsRightCosetFinite` (`simp`
normal form of `isRightCosetFinite_mul_singleton_iff`). -/
@[simp] theorem isRightCosetFinite_preimage_mul_right_iff {H : Subgroup G} {S : Set G}
    {g : G} : H.IsRightCosetFinite ((fun x ↦ x * g) ⁻¹' S) ↔ H.IsRightCosetFinite S := by
  have heq : (fun x ↦ x * g) ⁻¹' S = S * {g⁻¹} := by ext x; simp
  rw [heq, isRightCosetFinite_mul_singleton_iff]

/-- Right multiplication by any finite set `K : Finset G` preserves `IsRightCosetFinite`. -/
theorem IsRightCosetFinite.mul_finset {H : Subgroup G} {S : Set G}
    (hS : H.IsRightCosetFinite S) (K : Finset G) :
    H.IsRightCosetFinite (S * (K : Set G)) := by
  classical
  rcases hS with ⟨F, hF⟩
  refine ⟨F * K, (Set.mul_subset_mul_right hF).trans ?_⟩
  rw [Finset.coe_mul, mul_assoc]

/-- Over the trivial subgroup `⊥`, right coset finiteness is ordinary finiteness. -/
@[simp, grind =] theorem isRightCosetFinite_bot_iff {S : Set G} :
    (⊥ : Subgroup G).IsRightCosetFinite S ↔ S.Finite := by
  constructor
  · rintro ⟨F, hF⟩
    refine F.finite_toSet.subset (hF.trans ?_)
    simp
  · exact IsRightCosetFinite.of_finite

/-- Over the improper subgroup `⊤`, every subset of `G` is right coset finite. -/
@[simp] theorem isRightCosetFinite_top (S : Set G) :
    (⊤ : Subgroup G).IsRightCosetFinite S :=
  ⟨{1}, fun x _ ↦ ⟨x, Subgroup.mem_top x, 1, by simp, mul_one x⟩⟩

/-- `Set.univ` is right `H`-coset finite in `G` if and only if `H` has finite index in `G`. -/
theorem isRightCosetFinite_univ_iff (H : Subgroup G) :
    H.IsRightCosetFinite Set.univ ↔ H.FiniteIndex := by
  classical
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  constructor
  · rintro ⟨F, hF⟩
    let φ : G → G ⧸ H := fun x ↦ QuotientGroup.mk x⁻¹
    refine Set.finite_univ_iff.mp ((F.finite_toSet.image φ).subset ?_)
    rintro q -
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h, hh, f, hf, hgf⟩ := hF (Set.mem_univ g⁻¹)
    refine ⟨f, hf, ?_⟩
    dsimp only [φ]
    rw [QuotientGroup.eq, inv_inv]
    have hfg : f * g = h⁻¹ := by
      dsimp only at hgf
      calc f * g = f * (h * f)⁻¹ := by rw [hgf, inv_inv]
        _ = f * (f⁻¹ * h⁻¹) := by rw [mul_inv_rev]
        _ = h⁻¹ := mul_inv_cancel_left f h⁻¹
    rw [hfg]
    exact H.inv_mem hh
  · intro hfin
    let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    refine ⟨Finset.univ.image (fun q : G ⧸ H ↦ (Quotient.out q)⁻¹), fun g _ ↦ ?_⟩
    let q : G ⧸ H := QuotientGroup.mk g⁻¹
    have hq : QuotientGroup.mk (Quotient.out q) = QuotientGroup.mk (s := H) g⁻¹ :=
      Quotient.out_eq q
    rw [QuotientGroup.eq] at hq
    have hgr : g * Quotient.out q ∈ H := by
      have hinv : (g * Quotient.out q)⁻¹ ∈ H := by rwa [mul_inv_rev]
      simpa only [inv_inv] using H.inv_mem hinv
    refine ⟨g * Quotient.out q, hgr, (Quotient.out q)⁻¹, ?_, mul_inv_cancel_right g _⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ q))

/-- Subgroup characterization of `H`-finiteness: a subgroup `K ≤ G` is right `H`-coset finite as a
subset of `G` if and only if `H ⊓ K` has finite index in `K`. -/
theorem isRightCosetFinite_coe_iff (H K : Subgroup G) :
    H.IsRightCosetFinite (K : Set G) ↔ ((H ⊓ K).subgroupOf K).FiniteIndex := by
  classical
  set L : Subgroup K := (H ⊓ K).subgroupOf K
  rw [← isRightCosetFinite_univ_iff L]
  constructor
  · rintro ⟨F, hF⟩
    let p : G → Prop := fun f ↦ ∃ k : K, (k : G) ∈ (H : Set G) * ({f} : Set G)
    let F₀ : Finset G := F.filter p
    let pick : {f // f ∈ F₀} → K := fun f ↦ ((Finset.mem_filter.mp f.2).2).choose
    have hpick : ∀ f : {f // f ∈ F₀}, (pick f : G) ∈ (H : Set G) * ({f.1} : Set G) :=
      fun f ↦ ((Finset.mem_filter.mp f.2).2).choose_spec
    refine ⟨F₀.attach.image pick, fun k _ ↦ ?_⟩
    obtain ⟨h, hh, f, hf, hkf⟩ := hF k.2
    have hf₀ : f ∈ F₀ := Finset.mem_filter.mpr ⟨hf, k, h, hh, f, rfl, hkf⟩
    let f' : {x // x ∈ F₀} := ⟨f, hf₀⟩
    obtain ⟨h₀, hh₀, _, rfl, hpick_eq⟩ := hpick f'
    have hquot_H : (k : G) * (pick f' : G)⁻¹ ∈ H := by
      have heq : (k : G) * (pick f' : G)⁻¹ = h * h₀⁻¹ := by
        rw [← hkf, ← hpick_eq, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      rw [heq]
      exact H.mul_mem hh (H.inv_mem hh₀)
    have hquot_L : k * (pick f')⁻¹ ∈ L := by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
      exact ⟨hquot_H, (k * (pick f')⁻¹).2⟩
    refine ⟨k * (pick f')⁻¹, hquot_L, pick f', ?_, inv_mul_cancel_right k (pick f')⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem pick (Finset.mem_attach F₀ f'))
  · rintro ⟨FK, hFK⟩
    refine ⟨FK.image Subtype.val, fun x hx ↦ ?_⟩
    obtain ⟨l, hl, f, hf, hlf⟩ := hFK (Set.mem_univ (⟨x, hx⟩ : K))
    have hlH : (l : G) ∈ H := ((Subgroup.mem_inf.mp (Subgroup.mem_subgroupOf.mp hl))).1
    refine ⟨(l : G), hlH, (f : G), ?_, congrArg Subtype.val hlf⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hf)

/-! ### Relative `H`-almost equality -/

/-- Two subsets `R, S ⊆ G` are `H`-almost equal (`R =ᵃ_H S`) if their symmetric difference is
right `H`-coset finite. -/
def IsAlmostEqual (H : Subgroup G) (R S : Set G) : Prop :=
  H.IsRightCosetFinite (symmDiff R S)

/-- Definitional unfolding of `Subgroup.IsAlmostEqual`. -/
theorem isAlmostEqual_def (H : Subgroup G) (R S : Set G) :
    H.IsAlmostEqual R S ↔ H.IsRightCosetFinite (symmDiff R S) := Iff.rfl

/-- `Subgroup.IsAlmostEqual` is reflexive. -/
@[refl, simp] theorem IsAlmostEqual.refl (H : Subgroup G) (S : Set G) :
    H.IsAlmostEqual S S := by
  simp [IsAlmostEqual]

/-- `Subgroup.IsAlmostEqual` is symmetric. -/
@[symm] theorem IsAlmostEqual.symm {H : Subgroup G} {R S : Set G}
    (h : H.IsAlmostEqual R S) : H.IsAlmostEqual S R := by
  rwa [IsAlmostEqual, symmDiff_comm]

/-- Symmetry equivalence for `Subgroup.IsAlmostEqual`. -/
theorem isAlmostEqual_comm {H : Subgroup G} {R S : Set G} :
    H.IsAlmostEqual R S ↔ H.IsAlmostEqual S R :=
  ⟨IsAlmostEqual.symm, IsAlmostEqual.symm⟩

/-- `Subgroup.IsAlmostEqual` is transitive. -/
@[trans] theorem IsAlmostEqual.trans {H : Subgroup G} {R S T : Set G}
    (hRS : H.IsAlmostEqual R S) (hST : H.IsAlmostEqual S T) :
    H.IsAlmostEqual R T :=
  (hRS.union hST).mono (symmDiff_triangle R S T)

/-- Equivalence relation (`Setoid`) on `Set G` given by `H`-almost equality. -/
@[expose] def almostEqualSetoid (H : Subgroup G) : Setoid (Set G) where
  r := H.IsAlmostEqual
  iseqv := ⟨IsAlmostEqual.refl H, IsAlmostEqual.symm, IsAlmostEqual.trans⟩

/-- Complementation on both sides preserves `Subgroup.IsAlmostEqual`. -/
@[simp, grind =] theorem isAlmostEqual_compl_iff {H : Subgroup G} {R S : Set G} :
    H.IsAlmostEqual Rᶜ Sᶜ ↔ H.IsAlmostEqual R S := by
  have hc : symmDiff Rᶜ Sᶜ = symmDiff R S := by
    ext x; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto
  rw [IsAlmostEqual, IsAlmostEqual, hc]

private theorem symmDiff_mul_singleton (R S : Set G) (g : G) :
    symmDiff (R * {g}) (S * {g}) = symmDiff R S * {g} := by
  ext x
  simp only [Set.mem_symmDiff, mem_mul_singleton_iff]

private theorem compl_mul_singleton (A : Set G) (g : G) :
    Aᶜ * {g} = (A * {g})ᶜ := by
  ext x
  simp only [Set.mem_compl_iff, mem_mul_singleton_iff]

/-- Simultaneous right translation by `{g}` preserves `Subgroup.IsAlmostEqual`. -/
@[grind =] theorem isAlmostEqual_mul_singleton_iff {H : Subgroup G} {R S : Set G}
    {g : G} : H.IsAlmostEqual (R * {g}) (S * {g}) ↔ H.IsAlmostEqual R S := by
  rw [IsAlmostEqual, IsAlmostEqual, symmDiff_mul_singleton, isRightCosetFinite_mul_singleton_iff]

/-- Simultaneous preimage under right multiplication by `g` preserves `Subgroup.IsAlmostEqual`
(`simp` normal form of `isAlmostEqual_mul_singleton_iff`). -/
@[simp] theorem isAlmostEqual_preimage_mul_right_iff {H : Subgroup G} {R S : Set G}
    {g : G} :
    H.IsAlmostEqual ((fun x ↦ x * g) ⁻¹' R) ((fun x ↦ x * g) ⁻¹' S) ↔ H.IsAlmostEqual R S := by
  have hR : (fun x ↦ x * g) ⁻¹' R = R * {g⁻¹} := by ext x; simp
  have hS : (fun x ↦ x * g) ⁻¹' S = S * {g⁻¹} := by ext x; simp
  rw [hR, hS, isAlmostEqual_mul_singleton_iff]

/-- A subset `R` is `H`-almost equal to `∅` if and only if `R` is right `H`-coset finite. -/
@[simp, grind =] theorem isAlmostEqual_empty_iff {H : Subgroup G} {R : Set G} :
    H.IsAlmostEqual R ∅ ↔ H.IsRightCosetFinite R := by
  have he : symmDiff R ∅ = R := by ext x; simp [Set.mem_symmDiff]
  rw [IsAlmostEqual, he]

/-- A subset `R` is `H`-almost equal to `Set.univ` if and only if `Rᶜ` is right `H`-coset
finite. -/
@[simp, grind =] theorem isAlmostEqual_univ_iff {H : Subgroup G} {R : Set G} :
    H.IsAlmostEqual R Set.univ ↔ H.IsRightCosetFinite Rᶜ := by
  have hu : symmDiff R Set.univ = Rᶜ := by ext x; simp [Set.mem_symmDiff]
  rw [IsAlmostEqual, hu]

/-! ### Right `H`-almost invariant and proper right `H`-almost invariant subsets -/

/-- A subset `A ⊆ G` is right `H`-almost invariant if `A =ᵃ_H A * {g}` for every `g ∈ G`. -/
def IsRightAlmostInvariant (H : Subgroup G) (A : Set G) : Prop :=
  ∀ g : G, H.IsAlmostEqual A (A * {g})

/-- Definitional unfolding of `Subgroup.IsRightAlmostInvariant`. -/
theorem isRightAlmostInvariant_def (H : Subgroup G) (A : Set G) :
    H.IsRightAlmostInvariant A ↔ ∀ g : G, H.IsAlmostEqual A (A * {g}) := Iff.rfl

/-- The empty set is right `H`-almost invariant. -/
@[simp] theorem isRightAlmostInvariant_empty (H : Subgroup G) :
    H.IsRightAlmostInvariant ∅ := fun g ↦ by
  simp

/-- `Set.univ` is right `H`-almost invariant. -/
@[simp] theorem isRightAlmostInvariant_univ (H : Subgroup G) :
    H.IsRightAlmostInvariant Set.univ := fun g ↦ by
  have huniv : (Set.univ : Set G) * {g} = Set.univ := by
    ext x
    exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ⟨x * g⁻¹, Set.mem_univ _, g, rfl,
      inv_mul_cancel_right x g⟩⟩
  rw [huniv]

/-- Complementation preserves `Subgroup.IsRightAlmostInvariant`. -/
@[simp, grind =] theorem isRightAlmostInvariant_compl_iff {H : Subgroup G} {A : Set G} :
    H.IsRightAlmostInvariant Aᶜ ↔ H.IsRightAlmostInvariant A := by
  refine forall_congr' fun g ↦ ?_
  rw [compl_mul_singleton, isAlmostEqual_compl_iff]

/-- `Subgroup.IsRightAlmostInvariant` is invariant under `H`-almost equality. -/
theorem IsRightAlmostInvariant.of_isAlmostEqual {H : Subgroup G} {A B : Set G}
    (hA : H.IsRightAlmostInvariant A) (hAB : H.IsAlmostEqual A B) :
    H.IsRightAlmostInvariant B := fun g ↦
  hAB.symm.trans ((hA g).trans (isAlmostEqual_mul_singleton_iff.mpr hAB))

/-- Right translation by `{g}` preserves `Subgroup.IsRightAlmostInvariant`. -/
@[grind =] theorem isRightAlmostInvariant_mul_singleton_iff {H : Subgroup G} {A : Set G}
    {g : G} : H.IsRightAlmostInvariant (A * {g}) ↔ H.IsRightAlmostInvariant A := by
  have fwd : ∀ (X : Set G) (x : G),
      H.IsRightAlmostInvariant X → H.IsRightAlmostInvariant (X * {x}) := fun X x hX y ↦ by
    have hmul : X * {x} * {y} = X * {x * y} := by rw [mul_assoc, Set.singleton_mul_singleton]
    rw [hmul]
    exact (hX x).symm.trans (hX (x * y))
  exact ⟨fun h ↦ mul_singleton_mul_inv_singleton A g ▸ fwd (A * {g}) g⁻¹ h, fwd A g⟩

/-- Preimage under right multiplication by `g` preserves `Subgroup.IsRightAlmostInvariant` (`simp`
normal form of `isRightAlmostInvariant_mul_singleton_iff`). -/
@[simp] theorem isRightAlmostInvariant_preimage_mul_right_iff {H : Subgroup G}
    {A : Set G} {g : G} :
    H.IsRightAlmostInvariant ((fun x ↦ x * g) ⁻¹' A) ↔ H.IsRightAlmostInvariant A := by
  have heq : (fun x ↦ x * g) ⁻¹' A = A * {g⁻¹} := by ext x; simp
  rw [heq, isRightAlmostInvariant_mul_singleton_iff]

/-- Every right `H`-coset finite subset is right `H`-almost invariant. -/
theorem IsRightAlmostInvariant.of_isRightCosetFinite {H : Subgroup G} {A : Set G}
    (hA : H.IsRightCosetFinite A) : H.IsRightAlmostInvariant A :=
  (isRightAlmostInvariant_empty H).of_isAlmostEqual (isAlmostEqual_empty_iff.mpr hA).symm

/-- Characterization of right `⊥`-almost invariance by finiteness of all right-translate symmetric
differences. -/
theorem isRightAlmostInvariant_bot_iff {A : Set G} :
    (⊥ : Subgroup G).IsRightAlmostInvariant A ↔ ∀ g : G, (symmDiff A (A * {g})).Finite :=
  forall_congr' fun _ ↦ isRightCosetFinite_bot_iff

/-- A subset `A ⊆ G` is a proper right `H`-almost invariant subset if it is right `H`-almost
invariant and neither `A` nor `Aᶜ` is right `H`-coset finite. -/
def IsProperRightAlmostInvariant (H : Subgroup G) (A : Set G) : Prop :=
  H.IsRightAlmostInvariant A ∧ ¬ H.IsRightCosetFinite A ∧ ¬ H.IsRightCosetFinite Aᶜ

/-- Definitional unfolding of `Subgroup.IsProperRightAlmostInvariant`. -/
theorem isProperRightAlmostInvariant_def (H : Subgroup G) (A : Set G) :
    H.IsProperRightAlmostInvariant A ↔
      H.IsRightAlmostInvariant A ∧ ¬ H.IsRightCosetFinite A ∧ ¬ H.IsRightCosetFinite Aᶜ :=
  Iff.rfl

/-- Every proper right `H`-almost invariant subset is right `H`-almost invariant. -/
theorem IsProperRightAlmostInvariant.isRightAlmostInvariant {H : Subgroup G} {A : Set G}
    (hA : H.IsProperRightAlmostInvariant A) : H.IsRightAlmostInvariant A :=
  hA.1

/-- Complementation preserves `Subgroup.IsProperRightAlmostInvariant`. -/
@[simp, grind =] theorem isProperRightAlmostInvariant_compl_iff {H : Subgroup G} {A : Set G} :
    H.IsProperRightAlmostInvariant Aᶜ ↔ H.IsProperRightAlmostInvariant A := by
  simp only [IsProperRightAlmostInvariant, isRightAlmostInvariant_compl_iff, compl_compl]
  tauto

/-- Every proper right `H`-almost invariant subset is nonempty. -/
theorem IsProperRightAlmostInvariant.nonempty {H : Subgroup G} {A : Set G}
    (hA : H.IsProperRightAlmostInvariant A) : A.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hA.2.1 (h0 ▸ H.isRightCosetFinite_empty)

/-- The complement of every proper right `H`-almost invariant subset is nonempty. -/
theorem IsProperRightAlmostInvariant.compl_nonempty {H : Subgroup G} {A : Set G}
    (hA : H.IsProperRightAlmostInvariant A) : Aᶜ.Nonempty :=
  (isProperRightAlmostInvariant_compl_iff.mpr hA).nonempty

/-- A proper right `H`-almost invariant subset is never empty. -/
theorem IsProperRightAlmostInvariant.ne_empty {H : Subgroup G} {A : Set G}
    (hA : H.IsProperRightAlmostInvariant A) : A ≠ ∅ :=
  hA.nonempty.ne_empty

/-- A proper right `H`-almost invariant subset is never `Set.univ`. -/
theorem IsProperRightAlmostInvariant.ne_univ {H : Subgroup G} {A : Set G}
    (hA : H.IsProperRightAlmostInvariant A) : A ≠ Set.univ := fun huniv ↦
  hA.2.2 (by simp [huniv])

/-- `Subgroup.IsProperRightAlmostInvariant` is preserved under `H`-almost equality. -/
theorem IsProperRightAlmostInvariant.of_isAlmostEqual {H : Subgroup G} {A B : Set G}
    (hA : H.IsProperRightAlmostInvariant A) (hAB : H.IsAlmostEqual A B) :
    H.IsProperRightAlmostInvariant B := by
  refine ⟨hA.1.of_isAlmostEqual hAB, fun hB ↦ hA.2.1 ?_, fun hBc ↦ hA.2.2 ?_⟩
  · refine (hB.union hAB).mono fun x hxA ↦ ?_
    by_cases hxB : x ∈ B
    · exact .inl hxB
    · exact .inr (.inl ⟨hxA, hxB⟩)
  · have hABc : H.IsAlmostEqual Aᶜ Bᶜ := isAlmostEqual_compl_iff.mpr hAB
    refine (hBc.union hABc).mono fun x hxAc ↦ ?_
    by_cases hxBc : x ∈ Bᶜ
    · exact .inl hxBc
    · exact .inr (.inl ⟨hxAc, hxBc⟩)

/-- Right translation by `{g}` preserves `Subgroup.IsProperRightAlmostInvariant`. -/
@[grind =] theorem isProperRightAlmostInvariant_mul_singleton_iff {H : Subgroup G}
    {A : Set G} {g : G} :
    H.IsProperRightAlmostInvariant (A * {g}) ↔ H.IsProperRightAlmostInvariant A := by
  rw [IsProperRightAlmostInvariant, IsProperRightAlmostInvariant,
    isRightAlmostInvariant_mul_singleton_iff, isRightCosetFinite_mul_singleton_iff,
    ← compl_mul_singleton, isRightCosetFinite_mul_singleton_iff]

/-- Preimage under right multiplication by `g` preserves `Subgroup.IsProperRightAlmostInvariant`
(`simp` normal form of `isProperRightAlmostInvariant_mul_singleton_iff`). -/
@[simp] theorem isProperRightAlmostInvariant_preimage_mul_right_iff {H : Subgroup G}
    {A : Set G} {g : G} :
    H.IsProperRightAlmostInvariant ((fun x ↦ x * g) ⁻¹' A) ↔
      H.IsProperRightAlmostInvariant A := by
  have heq : (fun x ↦ x * g) ⁻¹' A = A * {g⁻¹} := by ext x; simp
  rw [heq, isProperRightAlmostInvariant_mul_singleton_iff]

/-- When `H` has finite index in `G`, no subset of `G` is proper right `H`-almost invariant. -/
theorem not_isProperRightAlmostInvariant_of_finiteIndex (H : Subgroup G) [H.FiniteIndex]
    {A : Set G} : ¬ H.IsProperRightAlmostInvariant A := fun hA ↦
  hA.2.1 (((isRightCosetFinite_univ_iff H).mpr inferInstance).mono (Set.subset_univ A))

/-! ### Relative finite generation over a subgroup -/

/-- The group `G` is finitely generated over `H` if `G` is generated by `H ∪ S` for some finite
subset `S : Finset G`. -/
def IsFinitelyGeneratedOver (H : Subgroup G) : Prop :=
  ∃ S : Finset G, Subgroup.closure ((H : Set G) ∪ (S : Set G)) = ⊤

/-- Definitional unfolding of `Subgroup.IsFinitelyGeneratedOver`. -/
theorem isFinitelyGeneratedOver_def (H : Subgroup G) :
    H.IsFinitelyGeneratedOver ↔
      ∃ S : Finset G, Subgroup.closure ((H : Set G) ∪ (S : Set G)) = ⊤ := Iff.rfl

/-- `G` is finitely generated over `⊥` if and only if `G` is finitely generated (`Group.FG G`). -/
theorem isFinitelyGeneratedOver_bot_iff_fg :
    (⊥ : Subgroup G).IsFinitelyGeneratedOver ↔ Group.FG G := by
  rw [IsFinitelyGeneratedOver, Group.FG, Group.isMulFG_iff]
  refine exists_congr fun S ↦ ?_
  have hcl : Subgroup.closure (((⊥ : Subgroup G) : Set G) ∪ (S : Set G)) =
      Subgroup.closure (S : Set G) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x (hx | hx)
      · rw [SetLike.mem_coe, Subgroup.mem_bot] at hx
        exact hx ▸ (Subgroup.closure (S : Set G)).one_mem
      · exact Subgroup.subset_closure hx
    · exact Subgroup.closure_mono Set.subset_union_right
  rw [hcl]

/-- Every finitely generated group is finitely generated over every subgroup `H ≤ G`. -/
theorem isFinitelyGeneratedOver_of_fg (H : Subgroup G) [Group.FG G] :
    H.IsFinitelyGeneratedOver := by
  obtain ⟨S, hS⟩ := isFinitelyGeneratedOver_bot_iff_fg.mpr ‹_›
  have hsub : ((⊥ : Subgroup G) : Set G) ∪ (S : Set G) ⊆ (H : Set G) ∪ (S : Set G) :=
    Set.union_subset_union_left _ (SetLike.coe_subset_coe.mpr bot_le)
  exact ⟨S, eq_top_iff.mpr (hS ▸ Subgroup.closure_mono hsub)⟩

/-- Every group is finitely generated over `⊤`. -/
@[simp] theorem isFinitelyGeneratedOver_top : (⊤ : Subgroup G).IsFinitelyGeneratedOver :=
  ⟨∅, by simp⟩

/-- `Subgroup.IsFinitelyGeneratedOver` is upward monotone in the subgroup `H ≤ K`. -/
theorem IsFinitelyGeneratedOver.mono {H K : Subgroup G}
    (hH : H.IsFinitelyGeneratedOver) (hHK : H ≤ K) : K.IsFinitelyGeneratedOver :=
  let ⟨S, hS⟩ := hH
  ⟨S, eq_top_iff.mpr (hS ▸ Subgroup.closure_mono (Set.union_subset_union_left _ hHK))⟩

end RelativeAlmostInvariant

end Subgroup

namespace MulEquiv

section Transport

variable {G : Type u} {G' : Type v} [Group G] [Group G'] (e : G ≃* G')

private theorem image_mul_eq (R S : Set G) : e '' (R * S) = (e '' R) * (e '' S) := by
  ext y
  simp only [Set.mem_image, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨r, hr, s, hs, rfl⟩, rfl⟩
    exact ⟨e r, ⟨r, hr, rfl⟩, e s, ⟨s, hs, rfl⟩, (map_mul e r s).symm⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨r * s, ⟨r, hr, s, hs, rfl⟩, map_mul e r s⟩

private theorem image_symmDiff_eq (R S : Set G) :
    e '' symmDiff R S = symmDiff (e '' R) (e '' S) :=
  Set.image_symmDiff e.injective R S

private theorem isRightCosetFinite_map_of {H : Subgroup G} {S : Set G}
    (hS : H.IsRightCosetFinite S) :
    (H.map (e : G →* G')).IsRightCosetFinite (e '' S) := by
  classical
  rcases hS with ⟨F, hF⟩
  refine ⟨F.image e, (Set.image_mono hF).trans ?_⟩
  rw [image_mul_eq e, Subgroup.coe_map, Finset.coe_image]
  rfl

/-- Group isomorphisms transport `Subgroup.IsRightCosetFinite`. -/
@[simp, grind =] theorem isRightCosetFinite_map_iff {H : Subgroup G} {S : Set G} :
    (H.map (e : G →* G')).IsRightCosetFinite (e '' S) ↔ H.IsRightCosetFinite S := by
  refine ⟨fun h ↦ ?_, isRightCosetFinite_map_of e⟩
  have h' := isRightCosetFinite_map_of e.symm h
  have hH : (H.map (e : G →* G')).map (e.symm : G' →* G) = H := by
    ext x; simp
  have hS : e.symm '' (e '' S) = S := Set.image_image e.symm e S ▸ by simp
  rwa [hH, hS] at h'

/-- Group isomorphisms transport `Subgroup.IsAlmostEqual`. -/
@[simp, grind =] theorem isAlmostEqual_map_iff {H : Subgroup G} {R S : Set G} :
    (H.map (e : G →* G')).IsAlmostEqual (e '' R) (e '' S) ↔ H.IsAlmostEqual R S := by
  rw [Subgroup.isAlmostEqual_def, Subgroup.isAlmostEqual_def, ← image_symmDiff_eq,
    e.isRightCosetFinite_map_iff]

/-- Group isomorphisms transport `Subgroup.IsRightAlmostInvariant`. -/
@[simp, grind =] theorem isRightAlmostInvariant_map_iff {H : Subgroup G} {A : Set G} :
    (H.map (e : G →* G')).IsRightAlmostInvariant (e '' A) ↔ H.IsRightAlmostInvariant A := by
  rw [Subgroup.isRightAlmostInvariant_def, Subgroup.isRightAlmostInvariant_def]
  constructor
  · intro h g
    have hg := h (e g)
    have hmul : (e '' A) * {e g} = e '' (A * {g}) := by rw [image_mul_eq, Set.image_singleton]
    rwa [hmul, e.isAlmostEqual_map_iff] at hg
  · intro h g'
    have hg := h (e.symm g')
    have hmul : (e '' A) * {g'} = e '' (A * {e.symm g'}) := by
      rw [image_mul_eq, Set.image_singleton, e.apply_symm_apply]
    rw [hmul, e.isAlmostEqual_map_iff]
    exact hg

/-- Group isomorphisms transport `Subgroup.IsProperRightAlmostInvariant`. -/
@[simp, grind =] theorem isProperRightAlmostInvariant_map_iff {H : Subgroup G} {A : Set G} :
    (H.map (e : G →* G')).IsProperRightAlmostInvariant (e '' A) ↔
      H.IsProperRightAlmostInvariant A := by
  have hcompl : (e '' A)ᶜ = e '' Aᶜ := (Set.image_compl_eq e.bijective).symm
  rw [Subgroup.isProperRightAlmostInvariant_def, Subgroup.isProperRightAlmostInvariant_def,
    e.isRightAlmostInvariant_map_iff, e.isRightCosetFinite_map_iff, hcompl,
    e.isRightCosetFinite_map_iff]

end Transport

end MulEquiv

namespace Group

section CutBoundaryBridge

variable {G : Type u} [Group G]

private theorem mem_symmDiff_mul_inv_singleton_iff {S A : Set G} {g s : G} (hs : s ∈ S) :
    g ∈ symmDiff A (A * {s⁻¹}) ↔ (g, s) ∈ cutBoundary S A := by
  have hmul : g ∈ A * {s⁻¹} ↔ g * s ∈ A := by
    constructor
    · rintro ⟨a, ha, _, rfl, rfl⟩
      simpa [mul_assoc] using ha
    · intro hgs
      exact ⟨g * s, hgs, s⁻¹, rfl, mul_inv_cancel_right g s⟩
  rw [mem_cutBoundary_iff, Set.mem_symmDiff, hmul]
  exact ⟨fun h ↦ ⟨hs, h.elim .inl fun h' ↦ .inr ⟨h'.2, h'.1⟩⟩,
    fun ⟨_, h⟩ ↦ h.elim .inl fun h' ↦ .inr ⟨h'.2, h'.1⟩⟩

/-- Bridge between relative right `⊥`-almost invariance and Cayley `S`-almost invariance: on any
group `G` generated by a finite symmetric set `S`, a subset `A ⊆ G` is right `⊥`-almost invariant
if and only if `cutBoundary S A` is finite (`Group.IsAlmostInvariant S A`). -/
theorem isRightAlmostInvariant_bot_iff_isAlmostInvariant {S : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤) (A : Set G) :
    (⊥ : Subgroup G).IsRightAlmostInvariant A ↔ IsAlmostInvariant S A := by
  rw [isAlmostInvariant_iff]
  constructor
  · intro hA
    have hfin_s : ∀ s ∈ S, (symmDiff A (A * {s⁻¹}) ×ˢ ({s} : Set G)).Finite := fun s _ ↦
      ((Subgroup.isRightAlmostInvariant_bot_iff.mp hA s⁻¹).prod (Set.finite_singleton s))
    refine (hS_fin.biUnion hfin_s).subset ?_
    rintro ⟨g, s⟩ hp
    have hs : s ∈ S := (mem_cutBoundary_iff.mp hp).1
    exact Set.mem_biUnion hs ⟨(mem_symmDiff_mul_inv_singleton_iff hs).mpr hp, rfl⟩
  · intro hfin
    have hgen_mem : ∀ s ∈ S, (⊥ : Subgroup G).IsAlmostEqual A (A * {s}) := fun s hs ↦ by
      have hsinv : s⁻¹ ∈ S := hS_symm (Set.inv_mem_inv.mpr hs)
      rw [Subgroup.isAlmostEqual_def, Subgroup.isRightCosetFinite_bot_iff]
      have hsub : (fun g : G ↦ (g, s⁻¹)) '' symmDiff A (A * {s}) ⊆ cutBoundary S A := by
        rintro _ ⟨g, hg, rfl⟩
        exact (mem_symmDiff_mul_inv_singleton_iff hsinv).mp (by simpa using hg)
      exact (hfin.subset hsub).of_finite_image fun x _ y _ hxy ↦ (Prod.mk.inj hxy).1
    let M : Subgroup G :=
      { carrier := {g : G | (⊥ : Subgroup G).IsAlmostEqual A (A * {g})}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy ↦ by
          have hxy : A * {x * y} = A * {x} * {y} := by
            rw [mul_assoc, Set.singleton_mul_singleton]
          rw [Set.mem_ofPred_eq, hxy]
          exact hy.trans (Subgroup.isAlmostEqual_mul_singleton_iff.mpr hx)
        inv_mem' := fun {x} hx ↦ by
          have hx' : (⊥ : Subgroup G).IsAlmostEqual (A * {x⁻¹}) (A * {x} * {x⁻¹}) :=
            Subgroup.isAlmostEqual_mul_singleton_iff.mpr hx
          have hcancel : A * {x} * {x⁻¹} = A := by
            rw [mul_assoc, Set.singleton_mul_singleton, mul_inv_cancel, Set.singleton_one, mul_one]
          rw [hcancel] at hx'
          exact hx'.symm }
    have hle : (⊤ : Subgroup G) ≤ M := hS_gen ▸ (Subgroup.closure_le M).mpr hgen_mem
    exact fun g ↦ hle (Subgroup.mem_top g)

/-- Bridge between proper right `⊥`-almost invariant subsets and proper `S`-almost invariant cuts
on any group `G` generated by a finite symmetric set `S`. -/
theorem isProperRightAlmostInvariant_bot_iff_isProperAlmostInvariant {S : Set G}
    (hS_fin : S.Finite) (hS_symm : S⁻¹ ⊆ S) (hS_gen : Subgroup.closure S = ⊤) (A : Set G) :
    (⊥ : Subgroup G).IsProperRightAlmostInvariant A ↔ IsProperAlmostInvariant S A := by
  rw [Subgroup.isProperRightAlmostInvariant_def, isProperAlmostInvariant_iff, isProperCut_iff,
    isRightAlmostInvariant_bot_iff_isAlmostInvariant hS_fin hS_symm hS_gen A,
    Subgroup.isRightCosetFinite_bot_iff, Subgroup.isRightCosetFinite_bot_iff, Set.Infinite,
    Set.Infinite]

end CutBoundaryBridge

section KrophollerConjecture

/-! ### The Kropholler Conjecture and Base Cases -/

/-- **Kropholler's Conjecture for a pair `(G, H)`** (P. H. Kropholler, 1988): if `G` admits a
proper right `H`-almost invariant subset `A ⊆ G` satisfying `A * H = A`, then `G` admits an
inversion-free action on a Serre tree `T : TauCeti.GTree.{u, u} G` with no global `G`-fixed vertex
(`¬ T.IsEllipticSubgroup ⊤`) and a vertex `v : T.V` fixed by `H` (`H ≤ MulAction.stabilizer G v`)
such that every dart `e : T.E` with `T.src e = v` has right `H`-coset finite stabilizer in `G`. -/
def KrophollerConjectureFor (G : Type u) [Group G] (H : Subgroup G) : Prop :=
  (∃ A : Set G, H.IsProperRightAlmostInvariant A ∧ A * (H : Set G) = A) →
    ∃ T : TauCeti.GTree.{u, u} G, ¬ T.IsEllipticSubgroup ⊤ ∧
      ∃ v : T.V, H ≤ MulAction.stabilizer G v ∧
        ∀ e : T.E, T.src e = v → H.IsRightCosetFinite (MulAction.stabilizer G e : Set G)

/-- Definitional unfolding of `Group.KrophollerConjectureFor`. -/
theorem krophollerConjectureFor_def (G : Type u) [Group G] (H : Subgroup G) :
    KrophollerConjectureFor G H ↔
      ((∃ A : Set G, H.IsProperRightAlmostInvariant A ∧ A * (H : Set G) = A) →
        ∃ T : TauCeti.GTree.{u, u} G, ¬ T.IsEllipticSubgroup ⊤ ∧
          ∃ v : T.V, H ≤ MulAction.stabilizer G v ∧
            ∀ e : T.E, T.src e = v → H.IsRightCosetFinite (MulAction.stabilizer G e : Set G)) :=
  Iff.rfl

/-- Universe-polymorphic global Kropholler conjecture across all groups `G : Type u` and subgroups
`H ≤ G`. -/
def KrophollerConjectureUniv : Prop :=
  ∀ (G : Type u) [Group G] (H : Subgroup G), KrophollerConjectureFor G H

/-- Definitional unfolding of `Group.KrophollerConjectureUniv`. -/
theorem krophollerConjectureUniv_def :
    KrophollerConjectureUniv.{u} ↔
      ∀ (G : Type u) [Group G] (H : Subgroup G), KrophollerConjectureFor G H := Iff.rfl

/-- Canonical `Type 0` specialization of Kropholler's conjecture. -/
abbrev KrophollerConjecture : Prop := KrophollerConjectureUniv.{0}

private theorem krophollerConjectureFor_of_map {G G' : Type u} [Group G] [Group G']
    (e : G ≃* G') {H : Subgroup G}
    (h' : KrophollerConjectureFor G' (H.map e.toMonoidHom)) :
    KrophollerConjectureFor G H := by
  rintro ⟨A, hA_prop, hAH⟩
  set H' : Subgroup G' := H.map e.toMonoidHom
  have hA'_prop : H'.IsProperRightAlmostInvariant (e '' A) :=
    e.isProperRightAlmostInvariant_map_iff.mpr hA_prop
  have hA'H' : (e '' A) * (H' : Set G') = e '' A := by
    have hmul : (e '' A) * (H' : Set G') = e '' (A * (H : Set G)) := by
      rw [Subgroup.coe_map]; ext y; simp only [Set.mem_mul, Set.mem_image, MulEquiv.coe_toMonoidHom]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩
        exact ⟨a * h, ⟨a, ha, h, hh, rfl⟩, map_mul e a h⟩
      · rintro ⟨_, ⟨a, ha, h, hh, rfl⟩, rfl⟩
        exact ⟨e a, ⟨a, ha, rfl⟩, e h, ⟨h, hh, rfl⟩, (map_mul e a h).symm⟩
    rw [hmul, hAH]
  obtain ⟨T', hnot_ell', v, hv_fix', hv_dart'⟩ := h' ⟨e '' A, hA'_prop, hA'H'⟩
  let T : TauCeti.GTree.{u, u} G :=
    ⟨T'.toSerreGraph, T'.isTree, T'.action.comp e.toMonoidHom,
      fun g d ↦ T'.action_smul_ne_rev (e g) d⟩
  have hsmul_v : ∀ (g : G) (w : T.V), g • w = (e g • (w : T'.V) : T'.V) := fun _ _ ↦ rfl
  have hsmul_e : ∀ (g : G) (d : T.E), g • d = (e g • (d : T'.E) : T'.E) := fun _ _ ↦ rfl
  refine ⟨T, ?_, v, fun h hh ↦ ?_, fun d hd_src ↦ ?_⟩
  · rw [TauCeti.GTree.isEllipticSubgroup_iff_forall]; rintro ⟨w, hw⟩
    refine hnot_ell' (TauCeti.GTree.isEllipticSubgroup_iff_forall.mpr ⟨w, fun g' _ ↦ ?_⟩)
    simpa only [hsmul_v, e.apply_symm_apply] using hw (e.symm g') (Subgroup.mem_top _)
  · rw [MulAction.mem_stabilizer_iff, hsmul_v]
    exact MulAction.mem_stabilizer_iff.mp (hv_fix' ⟨h, hh, rfl⟩)
  · have himg : e '' (MulAction.stabilizer G d : Set G) =
        (MulAction.stabilizer G' (d : T'.E) : Set G') := by
      ext g'; simp only [Set.mem_image, SetLike.mem_coe, MulAction.mem_stabilizer_iff, hsmul_e]
      exact ⟨fun ⟨g, hg, hge⟩ ↦ hge ▸ hg,
        fun hg' ↦ ⟨e.symm g', by simpa only [e.apply_symm_apply] using hg', e.apply_symm_apply g'⟩⟩
    exact e.isRightCosetFinite_map_iff.mp (himg.symm ▸ hv_dart' d hd_src)

end KrophollerConjecture

end Group

namespace MulEquiv

/-- Group-isomorphism invariance of `Group.KrophollerConjectureFor`: for `e : G ≃* G'` and
`H ≤ G`, `KrophollerConjectureFor G H` holds if and only if
`KrophollerConjectureFor G' (H.map e.toMonoidHom)` holds. -/
theorem krophollerConjectureFor_iff {G G' : Type u} [Group G] [Group G']
    (e : G ≃* G') (H : Subgroup G) :
    Group.KrophollerConjectureFor G H ↔
      Group.KrophollerConjectureFor G' (H.map e.toMonoidHom) := by
  refine ⟨fun h ↦ ?_, Group.krophollerConjectureFor_of_map e⟩
  have hH : (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by ext x; simp
  exact Group.krophollerConjectureFor_of_map e.symm (hH.symm ▸ h)

end MulEquiv

namespace Group

section KrophollerConjecture

section SpecialCases

variable {G : Type u} [Group G]

/-- Finite-index base case of Kropholler's conjecture: when `[G : H] < ∞`, `G` admits no proper
right `H`-almost invariant subset, so `KrophollerConjectureFor G H` holds. -/
theorem krophollerConjectureFor_of_finiteIndex {H : Subgroup G} [H.FiniteIndex] :
    KrophollerConjectureFor G H :=
  fun ⟨_, hA, _⟩ ↦ absurd hA H.not_isProperRightAlmostInvariant_of_finiteIndex

/-- Stallings' torsion-free base case of Kropholler's conjecture at `H = ⊥`: every finitely
generated torsion-free group `G` satisfies `KrophollerConjectureFor G ⊥` via Dunwoody's nested
minimal cut theorem and structure tree `Group.dunwoodyGTree`. -/
theorem krophollerConjectureFor_bot_of_fg_torsionFree [Group.FG G] [IsMulTorsionFree G] :
    KrophollerConjectureFor G ⊥ := by
  rintro ⟨A₀, hA₀, -⟩
  obtain ⟨S₀, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp ‹Group.FG G›
  set S : Set G := S₀ ∪ S₀⁻¹
  have hS_fin : S.Finite := hS₀_fin.union hS₀_fin.inv
  have hS_symm : S⁻¹ ⊆ S := fun x hx ↦
    hx.elim .inr fun hx' ↦ .inl (inv_inv x ▸ Set.mem_inv.mp hx')
  have hS_gen : Subgroup.closure S = ⊤ :=
    eq_top_iff.mpr (hS₀_gen ▸ Subgroup.closure_mono Set.subset_union_left)
  have hA₀_cut : IsProperAlmostInvariant S A₀ :=
    (isProperRightAlmostInvariant_bot_iff_isProperAlmostInvariant hS_fin hS_symm hS_gen A₀).mp hA₀
  obtain ⟨A, hA_min, hnested, -⟩ :=
    exists_nested_minimalProperCut hS_fin hS_symm hS_gen ⟨A₀, hA₀_cut⟩
  refine ⟨dunwoodyGTree hS_fin hS_symm hS_gen hA_min hnested,
    not_isEllipticSubgroup_top_dunwoodyGTree hS_fin hS_symm hS_gen hA_min hnested,
    dunwoodyPrincipalOrientation hS_fin hS_symm hS_gen hA_min 1, bot_le, fun e _ ↦ ?_⟩
  rw [stabilizer_dunwoodyGTree_dart_eq_bot hS_fin hS_symm hS_gen hA_min hnested e]
  exact (⊥ : Subgroup G).isRightCosetFinite_coe_self

end SpecialCases

/-! ### Explicit Examples on `ℤ` and `ℤ × ℤ` -/

/-- The nonnegative ray `Group.intNonnegRay` is a proper right `⊥`-almost invariant subset of
`Multiplicative ℤ`. -/
theorem isProperRightAlmostInvariant_bot_intNonnegRay :
    (⊥ : Subgroup (Multiplicative ℤ)).IsProperRightAlmostInvariant intNonnegRay := by
  rcases intStdSymmGen_props with ⟨hS_fin, hS_symm, hS_gen⟩
  exact (isProperRightAlmostInvariant_bot_iff_isProperAlmostInvariant
    hS_fin hS_symm hS_gen intNonnegRay).mpr
      ((isMinimalProperCut_iff intStdSymmGen intNonnegRay).mp isMinimalProperCut_intNonnegRay.1).1

/-- Right invariance of `Group.intNonnegRay` under the trivial subgroup `⊥` of
`Multiplicative ℤ`. -/
theorem intNonnegRay_mul_bot :
    intNonnegRay * ((⊥ : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ)) = intNonnegRay := by
  simp

/-- `Multiplicative ℤ` with trivial subgroup `⊥` satisfies Kropholler's conjecture (with
non-vacuous hypothesis witnessed by `Group.intNonnegRay`). -/
theorem krophollerConjectureFor_int_bot :
    KrophollerConjectureFor (Multiplicative ℤ) ⊥ := by
  have htf : IsMulTorsionFree (Multiplicative ℤ) := ⟨fun n hn x y _ hxy ↦
    Multiplicative.toAdd.injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn)
      (by simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd hxy))⟩
  exact krophollerConjectureFor_bot_of_fg_torsionFree

private theorem z2_mem_iff_of_notMem_step {G : Type*} [Group G] {A : Set G} (f : ℤ → G) (s : G)
    (hstep_mul : ∀ t : ℤ, f (t + 1) * s = f t)
    (hno : ∀ t : ℤ, f t ∉ symmDiff A (A * {s})) (t₁ t₂ : ℤ) :
    f t₁ ∈ A ↔ f t₂ ∈ A := by
  suffices hnat : ∀ (t : ℤ) (n : ℕ), f t ∈ A ↔ f (t + n) ∈ A by
    rcases le_total t₁ t₂ with hle | hle
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t₂ = t₁ + n := ⟨(t₂ - t₁).toNat, by omega⟩; exact hnat t₁ n
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t₁ = t₂ + n := ⟨(t₁ - t₂).toNat, by omega⟩; exact (hnat t₂ n).symm
  intro t n; induction n with
  | zero => simp
  | succ k ih =>
    have heq : f (t + ↑(k + 1)) * s = f (t + ↑k) := by
      simpa [Int.natCast_succ, add_assoc] using hstep_mul (t + k)
    have hmul : f (t + ↑k) ∈ A * {s} ↔ f (t + ↑(k + 1)) ∈ A :=
      ⟨fun ⟨a, ha, _, rfl, ha_eq⟩ ↦ mul_right_cancel (ha_eq.trans heq.symm) ▸ ha,
       fun ha ↦ ⟨_, ha, s, rfl, heq⟩⟩
    have hb := hno (t + k); rw [Set.mem_symmDiff, hmul] at hb
    by_cases h1 : f (t + ↑k) ∈ A <;> by_cases h2 : f (t + ↑(k + 1)) ∈ A <;> tauto

private theorem z2_mem_iff_of_notMem_horiz {A : Set (Multiplicative (ℤ × ℤ))} {y : ℤ}
    (hno : ∀ x : ℤ, Multiplicative.ofAdd (x, y) ∉
      symmDiff A (A * {Multiplicative.ofAdd (-1, 0)})) (x₁ x₂ : ℤ) :
    Multiplicative.ofAdd (x₁, y) ∈ A ↔ Multiplicative.ofAdd (x₂, y) ∈ A :=
  z2_mem_iff_of_notMem_step (fun x ↦ Multiplicative.ofAdd (x, y)) (Multiplicative.ofAdd (-1, 0))
    (fun _ ↦ Multiplicative.toAdd.injective (by
      ext <;> simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add] <;> omega)) hno x₁ x₂

private theorem z2_mem_iff_of_notMem_vert {A : Set (Multiplicative (ℤ × ℤ))} {x : ℤ}
    (hno : ∀ y : ℤ, Multiplicative.ofAdd (x, y) ∉
      symmDiff A (A * {Multiplicative.ofAdd (0, -1)})) (y₁ y₂ : ℤ) :
    Multiplicative.ofAdd (x, y₁) ∈ A ↔ Multiplicative.ofAdd (x, y₂) ∈ A :=
  z2_mem_iff_of_notMem_step (fun y ↦ Multiplicative.ofAdd (x, y)) (Multiplicative.ofAdd (0, -1))
    (fun _ ↦ Multiplicative.toAdd.injective (by
      ext <;> simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add] <;> omega)) hno y₁ y₂

/-- No subset of `Multiplicative (ℤ × ℤ)` is proper right `⊥`-almost invariant (reflecting that
`ℤ × ℤ` is one-ended). -/
theorem not_exists_isProperRightAlmostInvariant_bot_z2 :
    ¬ ∃ A : Set (Multiplicative (ℤ × ℤ)),
      (⊥ : Subgroup (Multiplicative (ℤ × ℤ))).IsProperRightAlmostInvariant A := by
  rintro ⟨A, hA_inv, hA_nfin, hAc_nfin⟩
  classical
  have hD₁ : (symmDiff A (A * {Multiplicative.ofAdd (-1, 0)})).Finite :=
    Subgroup.isRightAlmostInvariant_bot_iff.mp hA_inv (Multiplicative.ofAdd (-1, 0))
  have hD₂ : (symmDiff A (A * {Multiplicative.ofAdd (0, -1)})).Finite :=
    Subgroup.isRightAlmostInvariant_bot_iff.mp hA_inv (Multiplicative.ofAdd (0, -1))
  obtain ⟨FD, hFD⟩ := (hD₁.union hD₂).exists_finset_coe
  set M : ℤ := (FD.sup fun p ↦ (p.toAdd.1.natAbs + p.toAdd.2.natAbs : ℕ)) + 1
  have hM_abs : M ≤ |M| := le_abs_self M
  have hout : ∀ x y : ℤ, (M ≤ |x| ∨ M ≤ |y|) →
      Multiplicative.ofAdd (x, y) ∉
        symmDiff A (A * {Multiplicative.ofAdd (-1, 0)}) ∪
          symmDiff A (A * {Multiplicative.ofAdd (0, -1)}) := by
    intro x y hxy hmem
    have hmem' : Multiplicative.ofAdd (x, y) ∈ FD := Finset.mem_coe.mp (hFD.symm ▸ hmem)
    have hle := Finset.le_sup
      (f := fun p : Multiplicative (ℤ × ℤ) ↦ (p.toAdd.1.natAbs + p.toAdd.2.natAbs : ℕ)) hmem'
    simp only [toAdd_ofAdd] at hle
    rcases hxy with hx | hy
    · have := Int.abs_eq_natAbs x; omega
    · have := Int.abs_eq_natAbs y; omega
  have hext_const : ∀ x y : ℤ, (M ≤ |x| ∨ M ≤ |y|) →
      (Multiplicative.ofAdd (x, y) ∈ A ↔ Multiplicative.ofAdd (M, M) ∈ A) := by
    intro x y hxy
    rcases hxy with hx | hy
    · rw [z2_mem_iff_of_notMem_vert (fun y' h ↦ hout x y' (.inl hx) (.inr h)) y M]
      exact z2_mem_iff_of_notMem_horiz (fun x' h ↦ hout x' M (.inr hM_abs) (.inl h)) x M
    · rw [z2_mem_iff_of_notMem_horiz (fun x' h ↦ hout x' y (.inr hy) (.inl h)) x M]
      exact z2_mem_iff_of_notMem_vert (fun y' h ↦ hout M y' (.inl hM_abs) (.inr h)) y M
  set N : ℕ := 2 * M.natAbs + 1
  set Box : Set (Multiplicative (ℤ × ℤ)) :=
    Set.range fun p : Fin N × Fin N ↦ Multiplicative.ofAdd ((p.1 : ℤ) - M, (p.2 : ℤ) - M)
  have hBox_fin : Box.Finite := Set.finite_range _
  have hout_box : ∀ g ∉ Box, M ≤ |g.toAdd.1| ∨ M ≤ |g.toAdd.2| := by
    intro g hnot
    by_contra hlt
    rw [not_or, not_le, not_le] at hlt
    rcases abs_lt.mp hlt.1 with ⟨hx1, hx2⟩
    rcases abs_lt.mp hlt.2 with ⟨hy1, hy2⟩
    refine hnot ⟨(⟨_, show (g.toAdd.1 + M).toNat < N by omega⟩,
      ⟨_, show (g.toAdd.2 + M).toNat < N by omega⟩), ?_⟩
    apply Multiplicative.toAdd.injective
    ext <;> simp only [toAdd_ofAdd, Int.ofNat_toNat] <;> omega
  rw [Subgroup.isRightCosetFinite_bot_iff] at hA_nfin hAc_nfin
  by_cases hMM : Multiplicative.ofAdd (M, M) ∈ A
  · refine hAc_nfin (hBox_fin.subset fun g hgAc ↦ by_contra fun hnot ↦ hgAc ?_)
    rw [← ofAdd_toAdd g]
    exact (hext_const g.toAdd.1 g.toAdd.2 (hout_box g hnot)).mpr hMM
  · refine hA_nfin (hBox_fin.subset fun g hgA ↦ by_contra fun hnot ↦ hMM ?_)
    exact (hext_const g.toAdd.1 g.toAdd.2 (hout_box g hnot)).mp (by simpa using hgA)

end KrophollerConjecture

end Group

end

