module

public import PaperLib.Order.Lattice.Nearlattice.Basic
public import Mathlib.Order.PrimeIdeal

import Mathlib.Order.Zorn

/-!
# Nearlattice Filters, Prime Ideals, and Halaš's Separation Theorem

This module develops the theory of filters, generated and principal filters, prime order ideals,
and prime-ideal separation on nearlattices and distributive nearlattices in their upper (join-top)
presentation.

In a general nearlattice `(A, ⊔, ⊤)`, two elements of a filter need not admit a common lower bound
in `A`, so filter closure (`PaperLib.NearlatticeFilter`) is formulated relative to *existing*
binary greatest lower bounds (`IsGLB {x, y} m`). Dualizing across set complementation yields the
partial-meet primality condition (`PaperLib.Order.Ideal.IsNearlatticePrime`) on proper
`Order.Ideal`s and Halaš's Prime Ideal Separation Theorem (2006) on distributive nearlattices.

## Main definitions

- `PaperLib.NearlatticeFilter`: bundled upward-closed subsets of `A` containing `⊤` and closed
  under all existing binary greatest lower bounds in `A`, equipped with `SetLike`, `PartialOrder`
  by inclusion, `CompleteLattice` (`⊤ = Set.univ`, `⊥ = {⊤}`, `⊓ = ∩`), and
  `PaperLib.NearlatticeFilter.toSubalgebra`.
- `PaperLib.NearlatticeFilter.generate`, `PaperLib.NearlatticeFilter.principal`: generated
  nearlattice filters $\mathrm{Fig}_A(X)$ and principal upsets $\uparrow a = \mathrm{Set.Ici}\ a$.
- `PaperLib.Order.Ideal.IsNearlatticePrime`, `PaperLib.Order.Ideal.IsNearlatticePrime.complFilter`:
  nearlattice prime ideals and their filter complements.
- `PaperLib.CoatomFour`, `PaperLib.CoatomFour.singletonIdealA`: the four-element counterexample
  $A_4$ separating nearlattice prime ideals from lattice prime ideals.

## Main results

- `PaperLib.NearlatticeFilter.principal_sup_eq_inf`,
  `PaperLib.NearlatticeFilter.principal_of_isGLB`: principal-filter identities.
- `PaperLib.NearlatticeFilter.mem_sup_iff`, `PaperLib.NearlatticeFilter.instDistribLattice`:
  binary join formula $F \sqcup G = \{z \mid \exists f \in F,\; \exists g \in G,\; z = f \sqcap g\}$
  and the `DistribLattice` structure on `PaperLib.NearlatticeFilter A` for a distributive
  nearlattice `A`.
- `PaperLib.NearlatticeFilter.generate_upperClosure`,
  `PaperLib.NearlatticeFilter.mem_generate_iff_exists_finite_upper`,
  `PaperLib.NearlatticeFilter.mem_generate_iff_exists_finite_isGLB_sup`,
  `PaperLib.NearlatticeFilter.mem_generate_of_isUpperSet`,
  `PaperLib.NearlatticeFilter.mem_generate_of_exists_isGLB`,
  `PaperLib.NearlatticeFilter.mem_generate_iff_of_distribLattice`,
  `PaperLib.NearlatticeFilter.exists_mem_generate_not_exists_isGLB_le`: generated-filter
  characterizations and concrete punctured-cube witness for the necessity of $\uparrow X$.
- `PaperLib.NearlatticeFilter.isPFilter`,
  `PaperLib.NearlatticeFilter.exists_coe_eq_iff_isPFilter`,
  `PaperLib.NearlatticeFilter.orderIsoPFilter`,
  `PaperLib.CoatomFan.not_directedOn_top_filter`,
  `PaperLib.CoatomFan.not_isPFilter_top_filter`: coincidence with `Order.IsPFilter` on lattices
  with `⊤` and non-downward-directedness on `PaperLib.CoatomFan`.
- `PaperLib.Order.Ideal.isNearlatticePrime_iff_exists_compl_filter`,
  `PaperLib.Order.Ideal.IsNearlatticePrime.exists_mem_of_isGLB_finite`,
  `PaperLib.Order.Ideal.isNearlatticePrime_iff_isPrime`: complement duality with filters,
  finite-meet primality, and lattice coincidence.
- `PaperLib.Order.Ideal.exists_isNearlatticePrime_disjoint`,
  `PaperLib.IsDistribNearlattice.exists_isNearlatticePrime_mem_notMem`: Halaš's Prime Ideal
  Separation Theorem (2006) and its point-separation corollary.

## References

- R. Halaš, *Subdirectly irreducible distributive nearlattices*, Miskolc Mathematical Notes (2006),
  DOI `10.18514/mmn.2006.140`.
- S. A. Celani and I. Calomino, *Stone style duality for distributive nearlattices*, Algebra
  Universalis (2014), DOI `10.1007/s00012-014-0269-0`.
- W. H. Cornish and R. C. Hickman, *Weakly distributive semilattices*, Acta Mathematica Academiae
  Scientiarum Hungaricae (1978), DOI `10.1007/bf01902195`.
-/

public section

namespace PaperLib

/-! ### Private helper lemmas for binary and finite greatest lower bounds -/

section GLBHelpers
variable {α : Type*} [Preorder α]

private lemma isGLB_pair_left {x y m : α} (hm : IsGLB {x, y} m) : m ≤ x :=
  hm.1 (Set.mem_insert x {y})

private lemma isGLB_pair_right {x y m : α} (hm : IsGLB {x, y} m) : m ≤ y :=
  hm.1 (Set.mem_insert_of_mem x rfl)

private lemma le_of_isGLB_pair {w x y m : α} (hm : IsGLB {x, y} m) (hwx : w ≤ x) (hwy : w ≤ y) :
    w ≤ m :=
  hm.2 fun _ hz ↦ hz.elim (fun h ↦ h ▸ hwx) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hwy)

private lemma isGLB_pair_iff_le {x y m : α} :
    IsGLB {x, y} m ↔ m ≤ x ∧ m ≤ y ∧ ∀ ⦃w : α⦄, w ≤ x → w ≤ y → w ≤ m :=
  ⟨fun hm ↦ ⟨isGLB_pair_left hm, isGLB_pair_right hm, fun _ ↦ le_of_isGLB_pair hm⟩,
   fun ⟨hmx, hmy, hglb⟩ ↦
     ⟨fun _ hz ↦ hz.elim (fun h ↦ h ▸ hmx) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hmy),
      fun _ hw ↦ hglb (hw (Set.mem_insert x {y})) (hw (Set.mem_insert_of_mem x rfl))⟩⟩

private lemma isGLB_insert_of_isGLB {x m₀ m : α} {s : Set α} (hs : IsGLB s m₀)
    (hm : IsGLB {x, m₀} m) : IsGLB (insert x s) m :=
  ⟨fun _ hy ↦ hy.elim (fun h ↦ h ▸ isGLB_pair_left hm)
     (fun h ↦ (isGLB_pair_right hm).trans (hs.1 h)),
   fun _ hw ↦ le_of_isGLB_pair hm (hw (Set.mem_insert x s))
     (hs.2 fun _ hy ↦ hw (Set.mem_insert_of_mem x hy))⟩

private lemma isGLB_top_right [OrderTop α] (x : α) :
    IsGLB {x, ⊤} x :=
  isGLB_pair_iff_le.mpr ⟨le_rfl, le_top, fun _ hwx _ ↦ hwx⟩

private lemma isGLB_top_left [OrderTop α] (x : α) :
    IsGLB {⊤, x} x :=
  isGLB_pair_iff_le.mpr ⟨le_top, le_rfl, fun _ _ hwx ↦ hwx⟩

end GLBHelpers

/-! ### `NearlatticeFilter`: filters, complete lattice structure, generated and principal filters -/

/-- A **nearlattice filter** of a join-semilattice `A` with greatest element $\top$ is an
upward-closed subset containing $\top$ and closed under all existing binary greatest lower bounds
in `A`. -/
@[ext]
structure NearlatticeFilter (A : Type*) [SemilatticeSup A] [OrderTop A] where
  /-- The underlying carrier set of the nearlattice filter. -/
  carrier : Set A
  /-- Every nearlattice filter contains the greatest element $\top$. -/
  top_mem' : ⊤ ∈ carrier
  /-- Every nearlattice filter is upward closed. -/
  upper' : IsUpperSet carrier
  /-- Every nearlattice filter is closed under existing binary greatest lower bounds in `A`. -/
  isGLB_mem' : ∀ ⦃x y m : A⦄, x ∈ carrier → y ∈ carrier → IsGLB {x, y} m → m ∈ carrier

namespace NearlatticeFilter

section Basic
variable {A : Type*} [SemilatticeSup A] [OrderTop A]

/-- `SetLike` instance for `NearlatticeFilter`. -/
instance instSetLike : SetLike (NearlatticeFilter A) A where
  coe F := F.carrier
  coe_injective F G h := by cases F; cases G; congr

/-- `PartialOrder` on `NearlatticeFilter A` ordered by set inclusion $\subseteq$. -/
instance instPartialOrder : PartialOrder (NearlatticeFilter A) :=
  PartialOrder.ofSetLike (NearlatticeFilter A)

@[simp] lemma mem_carrier {F : NearlatticeFilter A} {x : A} : x ∈ F.carrier ↔ x ∈ F := Iff.rfl

@[simp] lemma mem_mk (s : Set A) (ht hu hm) {x : A} : x ∈ mk s ht hu hm ↔ x ∈ s := Iff.rfl

@[simp, norm_cast] lemma coe_mk (s : Set A) (ht hu hm) : (mk s ht hu hm : Set A) = s := rfl

/-- Every nearlattice filter contains $\top$. -/
@[simp] theorem top_mem (F : NearlatticeFilter A) : (⊤ : A) ∈ F := F.top_mem'

/-- The carrier of any `NearlatticeFilter` is upward closed (`IsUpperSet`). -/
theorem upper (F : NearlatticeFilter A) : IsUpperSet (F : Set A) := F.upper'

/-- Upward closure of a `NearlatticeFilter`: if `x ≤ y` and `x ∈ F`, then `y ∈ F`. -/
theorem mem_of_le {F : NearlatticeFilter A} {x y : A} (hxy : x ≤ y) (hx : x ∈ F) : y ∈ F :=
  F.upper' hxy hx

/-- Closure of a `NearlatticeFilter` under existing ambient binary greatest lower bounds. -/
theorem isGLB_mem {F : NearlatticeFilter A} {x y m : A} (hx : x ∈ F) (hy : y ∈ F)
    (hm : IsGLB {x, y} m) : m ∈ F :=
  F.isGLB_mem' hx hy hm

/-- Every nearlattice filter is a `NearlatticeSubalgebra` (upward closure gives join closure). -/
@[expose] def toSubalgebra (F : NearlatticeFilter A) : NearlatticeSubalgebra A where
  carrier := F
  top_mem' := F.top_mem
  sup_mem' {_ _} hx _ := F.mem_of_le le_sup_left hx
  isGLB_mem' := F.isGLB_mem'

/-- Definitional characterization of `NearlatticeFilter.toSubalgebra`. -/
theorem toSubalgebra_def (F : NearlatticeFilter A) : (F.toSubalgebra : Set A) = F := rfl

@[simp] lemma coe_toSubalgebra (F : NearlatticeFilter A) :
    (F.toSubalgebra : Set A) = F := rfl

@[simp, grind =] lemma mem_toSubalgebra {F : NearlatticeFilter A} {x : A} :
    x ∈ F.toSubalgebra ↔ x ∈ F := Iff.rfl

/-- In a nearlattice `A`, every filter `F` is closed under existing finite greatest lower bounds
(including $S = \emptyset$, where $\inf \emptyset = \top \in F$). -/
theorem isGLB_finite_mem [IsNearlattice A] {F : NearlatticeFilter A} {S : Set A} {m : A}
    (hS : S.Finite) (hSF : S ⊆ F) (hm : IsGLB S m) : m ∈ F :=
  F.toSubalgebra.isGLB_finite_mem hS hSF hm

end Basic

/-! ### Complete lattice structure on `NearlatticeFilter A` -/

section CompleteLattice
variable {A : Type*} [SemilatticeSup A] [OrderTop A]

/-- The greatest nearlattice filter of `A`, with carrier `Set.univ`. -/
instance instTop : Top (NearlatticeFilter A) where
  top := ⟨Set.univ, Set.mem_univ _, isUpperSet_univ, fun {_ _ _} _ _ _ ↦ Set.mem_univ _⟩

/-- The least nearlattice filter of `A`, with singleton carrier `{⊤}`. -/
instance instBot : Bot (NearlatticeFilter A) where
  bot := ⟨{⊤}, rfl, fun _ _ hxy hx ↦ top_le_iff.mp (hx ▸ hxy),
    by rintro a b m rfl rfl hm; rw [Set.pair_eq_singleton] at hm; exact hm.unique isGLB_singleton⟩

/-- Binary intersection of nearlattice filters. -/
instance instInf : Min (NearlatticeFilter A) where
  min F G := ⟨(F : Set A) ∩ G, ⟨F.top_mem, G.top_mem⟩, F.upper.inter G.upper,
    fun {_ _ _} hx hy hm ↦ ⟨F.isGLB_mem hx.1 hy.1 hm, G.isGLB_mem hx.2 hy.2 hm⟩⟩

/-- Arbitrary intersection of nearlattice filters. -/
instance instInfSet : InfSet (NearlatticeFilter A) where
  sInf S := ⟨⋂ F ∈ S, (F : Set A), Set.mem_iInter₂.mpr fun F _ ↦ F.top_mem,
    fun _ _ hxy hx ↦ Set.mem_iInter₂.mpr fun F hF ↦
      F.mem_of_le hxy (Set.mem_iInter₂.mp hx F hF),
    fun {_ _ _} hx hy hm ↦ Set.mem_iInter₂.mpr fun F hF ↦
      F.isGLB_mem (Set.mem_iInter₂.mp hx F hF) (Set.mem_iInter₂.mp hy F hF) hm⟩

/-- `NearlatticeFilter A` is inhabited by the singleton filter `⊥ = {⊤}`. -/
instance instInhabited : Inhabited (NearlatticeFilter A) := ⟨⊥⟩

@[simp, norm_cast, grind =] theorem coe_set_top :
    ((⊤ : NearlatticeFilter A) : Set A) = Set.univ := rfl

@[simp, norm_cast, grind =] theorem coe_set_bot :
    ((⊥ : NearlatticeFilter A) : Set A) = {⊤} := rfl

@[simp, norm_cast, grind =] theorem coe_set_inf (F G : NearlatticeFilter A) :
    ((F ⊓ G : NearlatticeFilter A) : Set A) = (F : Set A) ∩ G := rfl

@[simp, norm_cast, grind =] theorem coe_set_sInf (S : Set (NearlatticeFilter A)) :
    ((sInf S : NearlatticeFilter A) : Set A) = ⋂ F ∈ S, (F : Set A) := rfl

@[simp] theorem mem_top (x : A) : x ∈ (⊤ : NearlatticeFilter A) := Set.mem_univ x

@[simp, grind =] theorem mem_bot {x : A} : x ∈ (⊥ : NearlatticeFilter A) ↔ x = ⊤ := Iff.rfl

@[simp, grind =] theorem mem_inf {F G : NearlatticeFilter A} {x : A} :
    x ∈ F ⊓ G ↔ x ∈ F ∧ x ∈ G := Iff.rfl

@[simp, grind =] theorem mem_sInf {S : Set (NearlatticeFilter A)} {x : A} :
    x ∈ sInf S ↔ ∀ F ∈ S, x ∈ F := Set.mem_iInter₂

/-- Nearlattice filters of `A` form a complete lattice ordered by inclusion, with `⊤ = Set.univ`,
`⊥ = {⊤}`, and infima given by set-theoretic intersection. -/
instance instCompleteLattice : CompleteLattice (NearlatticeFilter A) where
  bot := ⊥
  bot_le F _ hx := mem_bot.mp hx ▸ F.top_mem
  top := ⊤
  le_top _ x _ := mem_top x
  inf := (· ⊓ ·)
  le_inf _ _ _ hF hG _ hx := ⟨hF hx, hG hx⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (NearlatticeFilter A) fun _ ↦
    ⟨fun _ hF _ hx ↦ mem_sInf.mp hx _ hF, fun _ hG _ hx ↦ mem_sInf.mpr fun _ hF ↦ hG hF hx⟩

/-! ### Generated and principal nearlattice filters -/

/-- The **nearlattice filter generated by `X`** ($\mathrm{Fig}_A(X)$), defined as the infimum of
all nearlattice filters of `A` containing `X`. -/
@[expose] def generate (X : Set A) : NearlatticeFilter A :=
  sInf {F : NearlatticeFilter A | X ⊆ F}

/-- Definitional formula for `NearlatticeFilter.generate`. -/
theorem generate_def (X : Set A) :
    generate X = sInf {F : NearlatticeFilter A | X ⊆ F} := rfl

/-- An element belongs to `generate X` iff it belongs to every filter containing `X`. -/
theorem mem_generate_iff {X : Set A} {x : A} :
    x ∈ generate X ↔ ∀ F : NearlatticeFilter A, X ⊆ F → x ∈ F := mem_sInf

/-- Every generating set `X` is contained in `generate X`. -/
theorem subset_generate (X : Set A) : X ⊆ generate X :=
  fun _ hx ↦ mem_sInf.mpr fun _ hF ↦ hF hx

/-- Galois connection property of `NearlatticeFilter.generate`: `generate X ≤ F ↔ X ⊆ F`. -/
@[simp, grind =] theorem generate_le_iff {X : Set A} {F : NearlatticeFilter A} :
    generate X ≤ F ↔ X ⊆ F :=
  ⟨(subset_generate X).trans, fun h ↦ sInf_le h⟩

/-- `NearlatticeFilter.generate` is monotone with respect to set inclusion. -/
theorem generate_mono : Monotone (generate : Set A → NearlatticeFilter A) :=
  fun _ _ h ↦ generate_le_iff.mpr (h.trans (subset_generate _))

@[simp, grind =] theorem generate_coe (F : NearlatticeFilter A) :
    generate (F : Set A) = F :=
  le_antisymm (generate_le_iff.mpr Set.Subset.rfl) (subset_generate _)

@[simp, grind =] theorem generate_empty : generate (∅ : Set A) = ⊥ :=
  le_antisymm (generate_le_iff.mpr (Set.empty_subset _)) bot_le

@[simp] theorem generate_univ : generate (Set.univ : Set A) = ⊤ :=
  top_unique (subset_generate _)

/-- Generating a nearlattice filter from the upset $\uparrow X$ yields the same filter as `X`. -/
theorem generate_upperClosure (X : Set A) :
    generate {u : A | ∃ y ∈ X, y ≤ u} = generate X := by
  refine le_antisymm (generate_le_iff.mpr ?_) (generate_mono fun y hy ↦ ⟨y, hy, le_rfl⟩)
  rintro u ⟨y, hy, hyu⟩
  exact (generate X).mem_of_le hyu (subset_generate X hy)

/-- Binary join of filters equals the filter generated by the union of their carriers. -/
theorem sup_eq_generate_union (F G : NearlatticeFilter A) :
    F ⊔ G = generate ((F : Set A) ∪ G) :=
  le_antisymm
    (sup_le (Set.subset_union_left.trans (subset_generate _))
      (Set.subset_union_right.trans (subset_generate _)))
    (generate_le_iff.mpr (Set.union_subset
      (SetLike.coe_subset_coe.mpr le_sup_left) (SetLike.coe_subset_coe.mpr le_sup_right)))

/-- Arbitrary supremum of a set of filters equals the filter generated by their union. -/
theorem sSup_eq_generate_biUnion (S : Set (NearlatticeFilter A)) :
    sSup S = generate (⋃ F ∈ S, (F : Set A)) :=
  le_antisymm
    (sSup_le fun _ hF ↦ (Set.subset_biUnion_of_mem hF).trans (subset_generate _))
    (generate_le_iff.mpr (Set.iUnion₂_subset fun _ hF ↦ SetLike.coe_subset_coe.mpr (le_sSup hF)))

/-- Indexed supremum of filters equals the filter generated by the indexed union of carriers. -/
theorem iSup_eq_generate_iUnion {ι : Sort*} (f : ι → NearlatticeFilter A) :
    ⨆ i, f i = generate (⋃ i, (f i : Set A)) :=
  le_antisymm
    (iSup_le fun i ↦ (Set.subset_iUnion (fun j ↦ (f j : Set A)) i).trans (subset_generate _))
    (generate_le_iff.mpr (Set.iUnion_subset fun i ↦ SetLike.coe_subset_coe.mpr (le_iSup f i)))

/-- The **principal nearlattice filter** $\uparrow a = \mathrm{Set.Ici}\ a$ above `a : A`. -/
@[expose] def principal (a : A) : NearlatticeFilter A where
  carrier := Set.Ici a
  top_mem' := le_top
  upper' := IsUpperSet.Ici a
  isGLB_mem' {_ _ _} hx hy hm :=
    hm.2 fun _ hz ↦ hz.elim (fun h ↦ h ▸ hx) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hy)

/-- Definitional formula for `NearlatticeFilter.principal`. -/
theorem principal_def (a : A) : (principal a).carrier = Set.Ici a := rfl

@[simp, norm_cast, grind =] theorem coe_principal (a : A) :
    (principal a : Set A) = Set.Ici a := rfl

@[simp, grind =] theorem mem_principal {a x : A} : x ∈ principal a ↔ a ≤ x := Iff.rfl

@[simp, grind =] theorem principal_top : principal (⊤ : A) = ⊥ := by ext x; simp

@[simp, grind =] theorem principal_le_iff {a : A} {F : NearlatticeFilter A} :
    principal a ≤ F ↔ a ∈ F :=
  ⟨fun h ↦ h (mem_principal.mpr le_rfl), fun ha _ hx ↦ F.mem_of_le hx ha⟩

/-- Inclusion of principal nearlattice filters reverses the ambient partial order. -/
@[grind =] theorem principal_le_principal_iff {a b : A} :
    principal a ≤ principal b ↔ b ≤ a := by simp

/-- `NearlatticeFilter.principal` reverses the order (`a ≤ b → principal b ≤ principal a`). -/
theorem principal_anti {a b : A} (hab : a ≤ b) : principal b ≤ principal a :=
  principal_le_iff.mpr (mem_principal.mpr hab)

/-- `NearlatticeFilter.principal` is an `Antitone` map from `A` to `NearlatticeFilter A`. -/
theorem antitone_principal : Antitone (principal : A → NearlatticeFilter A) :=
  fun _ _ ↦ principal_anti

@[simp, grind =] theorem generate_singleton (a : A) :
    generate ({a} : Set A) = principal a :=
  le_antisymm
    (generate_le_iff.mpr (Set.singleton_subset_iff.mpr (mem_principal.mpr le_rfl)))
    (principal_le_iff.mpr (subset_generate _ (Set.mem_singleton a)))

/-- Principal filter of a binary join equals the intersection of the two principal filters:
$\uparrow(a \sqcup b) = \uparrow a \cap \uparrow b$. -/
@[simp, grind =] theorem principal_sup_eq_inf (a b : A) :
    principal (a ⊔ b) = principal a ⊓ principal b := by
  ext x; simp [sup_le_iff]

/-- Whenever `m` is the greatest lower bound of `{a, b}` in `A`, the principal filter above `m`
equals the binary join $\uparrow a \sqcup \uparrow b$ in `NearlatticeFilter A`. -/
theorem principal_of_isGLB {a b m : A} (hm : IsGLB {a, b} m) :
    principal m = principal a ⊔ principal b := by
  refine le_antisymm ?_ (sup_le (principal_anti (isGLB_pair_left hm))
    (principal_anti (isGLB_pair_right hm)))
  exact principal_le_iff.mpr ((principal a ⊔ principal b).isGLB_mem
    (principal_le_iff.mp le_sup_left) (principal_le_iff.mp le_sup_right) hm)

end CompleteLattice

/-! ### Distributive filter lattice and generated-filter characterizations -/

section DistribNearlattice
variable {A : Type*} [SemilatticeSup A] [OrderTop A] [IsDistribNearlattice A]

/-- Explicit filter realizing the binary join `F ⊔ G` on a distributive nearlattice. -/
private def supFilter (F G : NearlatticeFilter A) : NearlatticeFilter A where
  carrier := {z : A | ∃ f ∈ F, ∃ g ∈ G, IsGLB {f, g} z}
  top_mem' := ⟨⊤, F.top_mem, ⊤, G.top_mem, isGLB_top_right ⊤⟩
  upper' {z w} hzw := by
    rintro ⟨f, hf, g, hg, hfg⟩
    refine ⟨w ⊔ f, F.mem_of_le le_sup_right hf, w ⊔ g, G.mem_of_le le_sup_right hg, ?_⟩
    have hsup := IsDistribNearlattice.sup_isGLB hfg w
    rwa [sup_eq_left.mpr hzw] at hsup
  isGLB_mem' {z₁ z₂ z} := by
    rintro ⟨f₁, hf₁, g₁, hg₁, hz₁⟩ ⟨f₂, hf₂, g₂, hg₂, hz₂⟩ hz
    obtain ⟨f, hf⟩ := IsNearlattice.exists_isGLB_of_le
      ((isGLB_pair_left hz).trans (isGLB_pair_left hz₁))
      ((isGLB_pair_right hz).trans (isGLB_pair_left hz₂))
    obtain ⟨g, hg⟩ := IsNearlattice.exists_isGLB_of_le
      ((isGLB_pair_left hz).trans (isGLB_pair_right hz₁))
      ((isGLB_pair_right hz).trans (isGLB_pair_right hz₂))
    refine ⟨f, F.isGLB_mem hf₁ hf₂ hf, g, G.isGLB_mem hg₁ hg₂ hg, isGLB_pair_iff_le.mpr
      ⟨le_of_isGLB_pair hf ((isGLB_pair_left hz).trans (isGLB_pair_left hz₁))
        ((isGLB_pair_right hz).trans (isGLB_pair_left hz₂)),
       le_of_isGLB_pair hg ((isGLB_pair_left hz).trans (isGLB_pair_right hz₁))
        ((isGLB_pair_right hz).trans (isGLB_pair_right hz₂)),
       fun w hwf hwg ↦ le_of_isGLB_pair hz
        (le_of_isGLB_pair hz₁ (hwf.trans (isGLB_pair_left hf)) (hwg.trans (isGLB_pair_left hg)))
        (le_of_isGLB_pair hz₂ (hwf.trans (isGLB_pair_right hf)) (hwg.trans (isGLB_pair_right hg)))⟩⟩

private lemma sup_eq_supFilter (F G : NearlatticeFilter A) : F ⊔ G = supFilter F G := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · exact fun f hf ↦ ⟨f, hf, ⊤, G.top_mem, isGLB_top_right f⟩
  · exact fun g hg ↦ ⟨⊤, F.top_mem, g, hg, isGLB_top_left g⟩
  · rintro z ⟨f, hf, g, hg, hfg⟩
    exact (F ⊔ G).isGLB_mem (SetLike.coe_subset_coe.mpr le_sup_left hf)
      (SetLike.coe_subset_coe.mpr le_sup_right hg) hfg

/-- **Binary join characterization in `NearlatticeFilter A`**: on a distributive nearlattice `A`,
`z ∈ F ⊔ G` iff `z` is the greatest lower bound in `A` of some `f ∈ F` and `g ∈ G`. -/
theorem mem_sup_iff {F G : NearlatticeFilter A} {z : A} :
    z ∈ F ⊔ G ↔ ∃ f ∈ F, ∃ g ∈ G, IsGLB {f, g} z := by
  rw [sup_eq_supFilter]; rfl

/-- Carrier set of `F ⊔ G` on a distributive nearlattice `A`. -/
theorem coe_set_sup (F G : NearlatticeFilter A) :
    ((F ⊔ G : NearlatticeFilter A) : Set A) = {z : A | ∃ f ∈ F, ∃ g ∈ G, IsGLB {f, g} z} := by
  ext z; exact mem_sup_iff

/-- Binary meet of filters distributes over binary join on a distributive nearlattice `A`. -/
theorem inf_sup_le_sup_inf (F G H : NearlatticeFilter A) :
    F ⊓ (G ⊔ H) ≤ (F ⊓ G) ⊔ (F ⊓ H) := by
  intro x ⟨hxF, hxGH⟩
  obtain ⟨g, hg, h, hh, hgh⟩ := mem_sup_iff.mp hxGH
  refine mem_sup_iff.mpr ⟨x ⊔ g, ⟨F.mem_of_le le_sup_left hxF, G.mem_of_le le_sup_right hg⟩,
    x ⊔ h, ⟨F.mem_of_le le_sup_left hxF, H.mem_of_le le_sup_right hh⟩, ?_⟩
  have hsup := IsDistribNearlattice.sup_isGLB hgh x
  rwa [sup_idem] at hsup

/-- On a distributive nearlattice `A`, `NearlatticeFilter A` forms a distributive lattice (sharing
`instCompleteLattice.toLattice` definitionally). -/
instance instDistribLattice : DistribLattice (NearlatticeFilter A) where
  __ := instCompleteLattice.toLattice
  le_sup_inf F G H :=
    calc (F ⊔ G) ⊓ (F ⊔ H)
        ≤ ((F ⊔ G) ⊓ F) ⊔ ((F ⊔ G) ⊓ H) := inf_sup_le_sup_inf _ _ _
      _ = F ⊔ (H ⊓ (F ⊔ G)) := by rw [inf_comm (F ⊔ G) F, inf_sup_self, inf_comm]
      _ ≤ F ⊔ ((H ⊓ F) ⊔ (H ⊓ G)) := sup_le_sup_left (inf_sup_le_sup_inf _ _ _) _
      _ = (F ⊔ (F ⊓ H)) ⊔ (G ⊓ H) := by rw [sup_assoc, inf_comm H F, inf_comm H G]
      _ = F ⊔ (G ⊓ H) := by rw [sup_inf_self]

private lemma exists_finite_upper_iff_exists_finite_isGLB_sup {X : Set A} {x : A} :
    (∃ u : Set A, u.Finite ∧ u ⊆ {w : A | ∃ y ∈ X, y ≤ w} ∧ ∃ m : A, IsGLB u m ∧ m ≤ x) ↔
      (∃ s : Set A, s.Finite ∧ s ⊆ X ∧ IsGLB ((x ⊔ ·) '' s) x) := by
  refine ⟨?_, fun ⟨s, hs, hsX, hx⟩ ↦
    ⟨(x ⊔ ·) '' s, hs.image _, ?_, x, hx, le_rfl⟩⟩
  · rintro ⟨u, hu_fin, hu, m, hm, hmx⟩
    have : Finite u := hu_fin.to_subtype
    let g : u → A := fun v ↦ (hu v.2).choose
    have hsup_u : IsGLB ((x ⊔ ·) '' u) x := by
      have h := IsDistribNearlattice.sup_isGLB_finite hu_fin hm x
      rwa [sup_eq_left.mpr hmx] at h
    refine ⟨g '' Set.univ, Set.finite_univ.image g, ?_, ?_, ?_⟩
    · rintro _ ⟨v, _, rfl⟩; exact (hu v.2).choose_spec.1
    · rintro _ ⟨_, _, rfl⟩; exact le_sup_left
    · intro w hw
      refine hsup_u.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      have hgmem := Set.mem_image_of_mem g (Set.mem_univ (⟨v, hv⟩ : u))
      exact (hw (Set.mem_image_of_mem (x ⊔ ·) hgmem)).trans
        (sup_le_sup_left (hu hv).choose_spec.2 x)
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hsX hy, le_sup_right⟩

/-- Explicit generated-filter construction on a distributive nearlattice `A`. -/
private def genFilter (X : Set A) : NearlatticeFilter A where
  carrier := {x : A | ∃ s : Set A, s.Finite ∧ s ⊆ X ∧ IsGLB ((x ⊔ ·) '' s) x}
  top_mem' := ⟨∅, Set.finite_empty, Set.empty_subset _, by rw [Set.image_empty]; exact isGLB_empty⟩
  upper' {x x'} hxx' hx := by
    change ∃ s : Set A, s.Finite ∧ s ⊆ X ∧ IsGLB ((x ⊔ ·) '' s) x at hx
    change ∃ s : Set A, s.Finite ∧ s ⊆ X ∧ IsGLB ((x' ⊔ ·) '' s) x'
    rw [← exists_finite_upper_iff_exists_finite_isGLB_sup] at hx ⊢
    obtain ⟨u, hu_fin, hu, m, hm, hmx⟩ := hx
    exact ⟨u, hu_fin, hu, m, hm, hmx.trans hxx'⟩
  isGLB_mem' {x₁ x₂ z} := by
    rintro ⟨s₁, hs₁, hs₁X, hx₁⟩ ⟨s₂, hs₂, hs₂X, hx₂⟩ hz
    refine ⟨s₁ ∪ s₂, hs₁.union hs₂, Set.union_subset hs₁X hs₂X, ?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨_, _, rfl⟩; exact le_sup_left
    · refine le_of_isGLB_pair hz (hx₁.2 ?_) (hx₂.2 ?_)
      · rintro _ ⟨y, hy, rfl⟩
        exact (hw (Set.mem_image_of_mem (z ⊔ ·) (Set.mem_union_left s₂ hy))).trans
          (sup_le_sup_right (isGLB_pair_left hz) y)
      · rintro _ ⟨y, hy, rfl⟩
        exact (hw (Set.mem_image_of_mem (z ⊔ ·) (Set.mem_union_right s₁ hy))).trans
          (sup_le_sup_right (isGLB_pair_right hz) y)

private lemma generate_eq_genFilter (X : Set A) : generate X = genFilter X := by
  refine le_antisymm (generate_le_iff.mpr fun y hy ↦ ?_) fun x hx ↦
    mem_generate_iff.mpr fun F hXF ↦ ?_
  · refine exists_finite_upper_iff_exists_finite_isGLB_sup.mp
      ⟨{y}, Set.finite_singleton y, Set.singleton_subset_iff.mpr ⟨y, hy, le_rfl⟩,
        y, isGLB_singleton, le_rfl⟩
  · obtain ⟨u, hu_fin, hu, m, hm, hmx⟩ := exists_finite_upper_iff_exists_finite_isGLB_sup.mpr hx
    have huF : u ⊆ F := fun v hv ↦ by
      obtain ⟨y, hy, hyv⟩ := hu hv
      exact F.mem_of_le hyv (hXF hy)
    exact F.mem_of_le hmx (F.isGLB_finite_mem hu_fin huF hm)

/-- **Generated-filter characterization via finite meets in $\uparrow X$**: on a distributive
nearlattice `A`, `x ∈ generate X` iff `x` lies above the GLB in `A` of some finite subset of the
upset $\{w \in A \mid \exists y \in X,\; y \le w\}$. -/
theorem mem_generate_iff_exists_finite_upper {X : Set A} {x : A} :
    x ∈ generate X ↔
      ∃ u : Set A, u.Finite ∧ u ⊆ {w : A | ∃ y ∈ X, y ≤ w} ∧ ∃ m : A, IsGLB u m ∧ m ≤ x := by
  rw [generate_eq_genFilter, exists_finite_upper_iff_exists_finite_isGLB_sup]; rfl

/-- **Generated-filter join-absorption characterization**: on a distributive nearlattice `A`,
`x ∈ generate X` iff `x = inf {x ⊔ y | y ∈ s}` for some finite subset `s ⊆ X`. -/
theorem mem_generate_iff_exists_finite_isGLB_sup {X : Set A} {x : A} :
    x ∈ generate X ↔ ∃ s : Set A, s.Finite ∧ s ⊆ X ∧ IsGLB ((x ⊔ ·) '' s) x := by
  rw [generate_eq_genFilter]; rfl

/-- When `X` is upward closed (`IsUpperSet X`) in a distributive nearlattice `A`, `x ∈ generate X`
iff `x` lies above the GLB in `A` of some finite subset `s ⊆ X`. -/
theorem mem_generate_of_isUpperSet {X : Set A} (hX : IsUpperSet X) {x : A} :
    x ∈ generate X ↔ ∃ s : Set A, s.Finite ∧ s ⊆ X ∧ ∃ m : A, IsGLB s m ∧ m ≤ x := by
  have hup : {w : A | ∃ y ∈ X, y ≤ w} = X :=
    Set.ext fun w ↦ ⟨fun ⟨y, hy, hyw⟩ ↦ hX hyw hy, fun hw ↦ ⟨w, hw, le_rfl⟩⟩
  rw [mem_generate_iff_exists_finite_upper, hup]

/-- When every finite subset of `X` admits a GLB in a distributive nearlattice `A`, `x ∈ generate X`
iff `x` lies above the GLB of some finite subset `s ⊆ X`. -/
theorem mem_generate_of_exists_isGLB {X : Set A}
    (hglb : ∀ s : Set A, s.Finite → s ⊆ X → ∃ m : A, IsGLB s m) {x : A} :
    x ∈ generate X ↔ ∃ s : Set A, s.Finite ∧ s ⊆ X ∧ ∃ m : A, IsGLB s m ∧ m ≤ x := by
  refine ⟨fun hx ↦ ?_, fun ⟨s, hs, hsX, m, hm, hmx⟩ ↦ mem_generate_iff_exists_finite_upper.mpr
    ⟨s, hs, fun y hy ↦ ⟨y, hsX hy, le_rfl⟩, m, hm, hmx⟩⟩
  obtain ⟨s, hs, hsX, hx_glb⟩ := mem_generate_iff_exists_finite_isGLB_sup.mp hx
  obtain ⟨m, hm⟩ := hglb s hs hsX
  have hsup := IsDistribNearlattice.sup_isGLB_finite hs hm x
  exact ⟨s, hs, hsX, m, hm, sup_eq_left.mp (hsup.unique hx_glb)⟩

end DistribNearlattice

/-! ### Lattice comparison (`Order.IsPFilter`) and concrete sharpness witnesses -/

private lemma exists_isGLB_of_finite_lattice {L : Type*} [Lattice L] [OrderTop L] {s : Set L}
    (hs : s.Finite) : ∃ m : L, IsGLB s m := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊤, isGLB_empty⟩
  | @insert x t _ _ ih =>
    obtain ⟨m₀, hm₀⟩ := ih
    exact ⟨x ⊓ m₀, isGLB_insert_of_isGLB hm₀ isGLB_pair⟩

/-- On a distributive lattice `L` with greatest element `⊤`, `x ∈ generate X` iff `x` lies above
the GLB in `L` of some finite subset `s ⊆ X`. -/
theorem mem_generate_iff_of_distribLattice {L : Type*} [DistribLattice L] [OrderTop L]
    {X : Set L} {x : L} :
    x ∈ generate X ↔ ∃ s : Set L, s.Finite ∧ s ⊆ X ∧ ∃ m : L, IsGLB s m ∧ m ≤ x :=
  mem_generate_of_exists_isGLB fun _ hs _ ↦ exists_isGLB_of_finite_lattice hs

section Lattice
variable {L : Type*} [Lattice L] [OrderTop L]

/-- On a lattice `L` with `⊤`, every `NearlatticeFilter L` satisfies `Order.IsPFilter`. -/
theorem isPFilter (F : NearlatticeFilter L) : Order.IsPFilter (F : Set L) :=
  Order.IsPFilter.of_def ⟨⊤, F.top_mem⟩
    (fun x hx y hy ↦ ⟨x ⊓ y, F.isGLB_mem hx hy isGLB_pair, inf_le_left, inf_le_right⟩)
    (fun hxy hx ↦ F.mem_of_le hxy hx)

/-- Construct a `NearlatticeFilter L` on a lattice with `⊤` from `Order.IsPFilter S`. -/
@[expose] def ofIsPFilter {S : Set L} (hS : Order.IsPFilter S) : NearlatticeFilter L where
  carrier := S
  top_mem' := hS.toPFilter.top_mem
  upper' _ _ hxy hx := hS.toPFilter.mem_of_le hxy hx
  isGLB_mem' {_ _ _} hx hy hm := hm.unique isGLB_pair ▸ hS.toPFilter.inf_mem hx hy

@[simp, norm_cast] theorem coe_ofIsPFilter {S : Set L} (hS : Order.IsPFilter S) :
    (ofIsPFilter hS : Set L) = S := rfl

@[simp, grind =] theorem mem_ofIsPFilter {S : Set L} (hS : Order.IsPFilter S) {x : L} :
    x ∈ ofIsPFilter hS ↔ x ∈ S := Iff.rfl

/-- **Coincidence of nearlattice filters and downward-directed order filters on a lattice with
`⊤`**: a subset `S : Set L` is the carrier of a `NearlatticeFilter L` iff `Order.IsPFilter S`. -/
theorem exists_coe_eq_iff_isPFilter {S : Set L} :
    (∃ F : NearlatticeFilter L, (F : Set L) = S) ↔ Order.IsPFilter S :=
  ⟨fun ⟨F, hF⟩ ↦ hF ▸ F.isPFilter, fun hS ↦ ⟨ofIsPFilter hS, rfl⟩⟩

variable (L) in
/-- Canonical order isomorphism `NearlatticeFilter L ≃o Order.PFilter L` on a lattice with `⊤`. -/
@[expose] def orderIsoPFilter : NearlatticeFilter L ≃o Order.PFilter L where
  toFun F := F.isPFilter.toPFilter
  invFun G := ofIsPFilter G.isPFilter
  left_inv _ := SetLike.ext' rfl
  right_inv _ := SetLike.ext' rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem mem_orderIsoPFilter_apply (F : NearlatticeFilter L) (x : L) :
    x ∈ orderIsoPFilter L F ↔ x ∈ F := Iff.rfl

@[simp, grind =] theorem mem_orderIsoPFilter_symm_apply (G : Order.PFilter L) (x : L) :
    x ∈ (orderIsoPFilter L).symm G ↔ x ∈ G := Iff.rfl

end Lattice

/-- **Necessity of the upset $\uparrow X$ for non-upset generators**: on the punctured Boolean cube
$A = \mathcal{P}(\mathrm{Fin}\ 3) \setminus \{\emptyset\}$, there exist a non-upset $X \subseteq A$
and an element $z \in \mathrm{Fig}_A(X)$ such that no finite subset $s \subseteq X$ possesses a
greatest lower bound $m \in A$ satisfying $m \le z$. -/
theorem exists_mem_generate_not_exists_isGLB_le :
    ∃ (A : Type) (_ : SemilatticeSup A) (_ : OrderTop A) (_ : IsSemiBoolean A)
      (X : Set A) (z : A),
      z ∈ generate X ∧ ¬ ∃ s : Set A, s.Finite ∧ s ⊆ X ∧ ∃ m : A, IsGLB s m ∧ m ≤ z := by
  let A := {S : Set (Fin 3) // S.Nonempty}
  let _ : SemilatticeSup A :=
    Subtype.semilatticeSup fun _ _ hS _ ↦ hS.mono Set.subset_union_left
  let _ : OrderTop A :=
    { top := ⟨Set.univ, ⟨0, Set.mem_univ 0⟩⟩, le_top := fun _ ↦ Set.subset_univ _ }
  let impA : ImplicationAlgebra A :=
    { imp := fun x y ↦ ⟨x.1ᶜ ∪ y.1, y.2.mono Set.subset_union_right⟩
      imp_contraction := fun x y ↦ Subtype.ext <| by
        change (x.1ᶜ ⊔ y.1)ᶜ ⊔ x.1 = x.1
        rw [compl_sup, compl_compl, sup_comm, sup_inf_self]
      imp_quasi_comm := fun x y ↦ Subtype.ext <| by
        change (x.1ᶜ ⊔ y.1)ᶜ ⊔ y.1 = (y.1ᶜ ⊔ x.1)ᶜ ⊔ x.1
        have step (u v : Set (Fin 3)) : (uᶜ ⊔ v)ᶜ ⊔ v = u ⊔ v := by
          rw [compl_sup, compl_compl, sup_comm, sup_inf_left, sup_compl_eq_top,
            inf_top_eq, sup_comm]
        rw [step, step, sup_comm]
      imp_exchange := fun x y z ↦ Subtype.ext (sup_left_comm x.1ᶜ y.1ᶜ z.1) }
  have hSB : IsSemiBoolean A := by
    refine isSemiBoolean_iff_exists_semiBooleanAlgebra.mpr
      ⟨@ImplicationAlgebra.toSemiBooleanAlgebra A impA ⟨⊤⟩, fun x y ↦ ?_⟩
    rw [@ImplicationAlgebra.toSemiBooleanAlgebra_le_iff A impA,
      @ImplicationAlgebra.impLe_iff A impA]
    change (⟨x.1ᶜ ∪ y.1, _⟩ : A) = ⟨y.1ᶜ ∪ y.1, _⟩ ↔ x.1 ⊆ y.1
    rw [Subtype.ext_iff]
    change x.1ᶜ ⊔ y.1 = y.1ᶜ ⊔ y.1 ↔ x.1 ≤ y.1
    rw [compl_sup_eq_top, sup_comm, ← himp_eq, himp_eq_top_iff]
  let x₀ : A := ⟨{0}, ⟨0, rfl⟩⟩
  let x₁ : A := ⟨{1}, ⟨1, rfl⟩⟩
  let x₂ : A := ⟨{2}, ⟨2, rfl⟩⟩
  let u₀ : A := ⟨{0, 2}, ⟨0, Set.mem_insert 0 {2}⟩⟩
  let u₁ : A := ⟨{1, 2}, ⟨1, Set.mem_insert 1 {2}⟩⟩
  let X : Set A := {x₀, x₁}
  refine ⟨A, inferInstance, inferInstance, hSB, X, x₂, ?_, ?_⟩
  · have hu₀ : u₀ ∈ generate X :=
      (generate X).mem_of_le (Set.singleton_subset_iff.mpr (Set.mem_insert 0 {2}))
        (subset_generate X (Set.mem_insert x₀ {x₁}))
    have hu₁ : u₁ ∈ generate X :=
      (generate X).mem_of_le (Set.singleton_subset_iff.mpr (Set.mem_insert 1 {2}))
        (subset_generate X (Set.mem_insert_of_mem x₀ rfl))
    have hglb : IsGLB {u₀, u₁} x₂ := by
      refine isGLB_pair_iff_le.mpr
        ⟨Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem 0 rfl),
         Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem 1 rfl), fun w hw₀ hw₁ i hi ↦ ?_⟩
      have hi₀ : i ∈ ({0, 2} : Set (Fin 3)) := hw₀ hi
      have hi₁ : i ∈ ({1, 2} : Set (Fin 3)) := hw₁ hi
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · change (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) at hi₁; exact absurd hi₁ (by decide)
      · change (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) at hi₀; exact absurd hi₀ (by decide)
      · rfl
      · omega
    exact (generate X).isGLB_mem hu₀ hu₁ hglb
  · rintro ⟨s, _, hsX, m, hm, hmx₂⟩
    obtain ⟨k, hk⟩ := m.2
    have hk₂ : k = 2 := hmx₂ hk
    subst hk₂
    by_cases h₀ : x₀ ∈ s
    · exact absurd (Set.mem_singleton_iff.mp (hm.1 h₀ hk)) (by decide)
    · by_cases h₁ : x₁ ∈ s
      · exact absurd (Set.mem_singleton_iff.mp (hm.1 h₁ hk)) (by decide)
      · have hsemp : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
          (hsX hy).elim (fun h ↦ h₀ (h ▸ hy)) (fun h ↦ h₁ (Set.mem_singleton_iff.mp h ▸ hy))
        subst hsemp
        have hmtop : m = ⊤ := hm.unique isGLB_empty
        have h02 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hmx₂ (hmtop ▸ Set.mem_univ (0 : Fin 3))
        exact absurd (Set.mem_singleton_iff.mp h02) (by decide)

end NearlatticeFilter

namespace CoatomFan

/-- On the non-lattice semi-Boolean nearlattice `CoatomFan`, the improper filter `⊤` (`Set.univ`)
is **not** downward directed. -/
theorem not_directedOn_top_filter :
    ¬ DirectedOn (· ≥ ·) ((⊤ : NearlatticeFilter CoatomFan) : Set CoatomFan) := by
  intro h
  obtain ⟨z, _, hzl, hzr⟩ := h left (Set.mem_univ _) right (Set.mem_univ _)
  cases z <;> first | exact absurd hzl (by decide) | exact absurd hzr (by decide)

/-- On `CoatomFan`, the improper nearlattice filter `⊤` does **not** satisfy `Order.IsPFilter`. -/
theorem not_isPFilter_top_filter :
    ¬ Order.IsPFilter ((⊤ : NearlatticeFilter CoatomFan) : Set CoatomFan) :=
  fun h ↦ not_directedOn_top_filter h.toPFilter.directed

end CoatomFan

/-! ### Nearlattice prime ideals, complement duality, and Halaš's separation theorem -/

namespace Order.Ideal

/-- A **nearlattice prime ideal** of a join-semilattice `A` with greatest element $\top$ is a
proper order ideal `I` such that whenever `x` and `y` possess a greatest lower bound `m` in `A`
with `m ∈ I`, either `x ∈ I` or `y ∈ I`. -/
class IsNearlatticePrime {A : Type*} [SemilatticeSup A] [OrderTop A] (I : Order.Ideal A) :
    Prop where
  /-- A nearlattice prime ideal is proper. -/
  toIsProper : I.IsProper
  /-- Existing binary greatest lower bounds belonging to `I` force one of the factors into `I`. -/
  mem_or_mem' : ∀ ⦃x y m : A⦄, IsGLB {x, y} m → m ∈ I → x ∈ I ∨ y ∈ I

section NearlatticePrime
variable {A : Type*} [SemilatticeSup A] [OrderTop A]

/-- Unfolding characterization of `Order.Ideal.IsNearlatticePrime`. -/
theorem isNearlatticePrime_iff {I : Order.Ideal A} :
    IsNearlatticePrime I ↔
      I.IsProper ∧ ∀ ⦃x y m : A⦄, IsGLB {x, y} m → m ∈ I → x ∈ I ∨ y ∈ I :=
  ⟨fun h ↦ ⟨h.toIsProper, h.mem_or_mem'⟩,
   fun ⟨hp, hm⟩ ↦ { toIsProper := hp, mem_or_mem' := hm }⟩

/-- Binary-meet primality of a nearlattice prime ideal: if `IsGLB {x, y} m` and `m ∈ I`, then
`x ∈ I` or `y ∈ I`. -/
theorem IsNearlatticePrime.mem_or_mem {I : Order.Ideal A} (hI : IsNearlatticePrime I)
    {x y m : A} (hm : IsGLB {x, y} m) (hmI : m ∈ I) : x ∈ I ∨ y ∈ I :=
  hI.mem_or_mem' hm hmI

/-- A nearlattice prime ideal never contains the greatest element `⊤`. -/
theorem IsNearlatticePrime.top_notMem {I : Order.Ideal A} (hI : IsNearlatticePrime I) :
    (⊤ : A) ∉ I :=
  hI.toIsProper.top_notMem

/-- The complement `(I : Set A)ᶜ` of a nearlattice prime ideal `I`, bundled as a
`NearlatticeFilter A`. -/
@[expose] def IsNearlatticePrime.complFilter {I : Order.Ideal A} (hI : IsNearlatticePrime I) :
    NearlatticeFilter A where
  carrier := (I : Set A)ᶜ
  top_mem' := hI.top_notMem
  upper' _ _ hxy := I.mem_compl_of_ge hxy
  isGLB_mem' {_ _ _} hx hy hm hmI := (hI.mem_or_mem hm hmI).elim hx hy

@[simp, norm_cast, grind =] theorem IsNearlatticePrime.coe_complFilter {I : Order.Ideal A}
    (hI : IsNearlatticePrime I) : (hI.complFilter : Set A) = (I : Set A)ᶜ := rfl

@[simp, grind =] theorem IsNearlatticePrime.mem_complFilter {I : Order.Ideal A}
    (hI : IsNearlatticePrime I) {x : A} : x ∈ hI.complFilter ↔ x ∉ I := Iff.rfl

/-- **Filter–prime-ideal complement duality**: an order ideal `I` of `A` is a nearlattice prime
ideal if and only if its set-theoretic complement `(I : Set A)ᶜ` is a `NearlatticeFilter A`. -/
theorem isNearlatticePrime_iff_exists_compl_filter {I : Order.Ideal A} :
    IsNearlatticePrime I ↔ ∃ F : NearlatticeFilter A, (F : Set A) = (I : Set A)ᶜ := by
  refine ⟨fun hI ↦ ⟨hI.complFilter, rfl⟩, ?_⟩
  rintro ⟨F, hF⟩
  have htop : (⊤ : A) ∉ I := by
    have ht : (⊤ : A) ∈ (F : Set A) := F.top_mem
    rwa [hF] at ht
  refine { toIsProper := _root_.Order.Ideal.isProper_of_notMem htop
           mem_or_mem' := fun {x y m} hm hmI ↦ ?_ }
  by_contra! hxy
  have hxF : x ∈ F := by rw [← SetLike.mem_coe, hF]; exact hxy.1
  have hyF : y ∈ F := by rw [← SetLike.mem_coe, hF]; exact hxy.2
  have hmF : m ∈ (F : Set A) := F.isGLB_mem hxF hyF hm
  rw [hF] at hmF
  exact hmF hmI

/-- **Finite-meet primality**: in a nearlattice `A`, if a nearlattice prime ideal `I` contains the
greatest lower bound `m` of a finite subset `S ⊆ A`, then `I` contains an element of `S`. -/
theorem IsNearlatticePrime.exists_mem_of_isGLB_finite [IsNearlattice A] {I : Order.Ideal A}
    (hI : IsNearlatticePrime I) {S : Set A} {m : A} (hS : S.Finite) (hm : IsGLB S m)
    (hmI : m ∈ I) : ∃ x ∈ S, x ∈ I := by
  by_contra! h
  have hSF : S ⊆ hI.complFilter := fun x hxS ↦ hI.mem_complFilter.mpr (h x hxS)
  exact hI.mem_complFilter.mp (hI.complFilter.isGLB_finite_mem hS hSF hm) hmI

end NearlatticePrime

section Lattice
variable {L : Type*} [Lattice L] [OrderTop L]

/-- On a lattice `L` with greatest element `⊤`, `Order.Ideal.IsNearlatticePrime` coincides with
Mathlib's `Order.Ideal.IsPrime`. -/
theorem isNearlatticePrime_iff_isPrime {I : Order.Ideal L} :
    IsNearlatticePrime I ↔ I.IsPrime := by
  rw [isNearlatticePrime_iff_exists_compl_filter, NearlatticeFilter.exists_coe_eq_iff_isPFilter,
    _root_.Order.Ideal.isPrime_iff]
  exact ⟨fun hf ↦ ⟨_root_.Order.Ideal.isProper_of_notMem (p := ⊤) hf.toPFilter.top_mem, hf⟩,
    And.right⟩

end Lattice

section IdealSupElem
variable {A : Type*} [SemilatticeSup A]

/-- Auxiliary ideal generated by `P` and a single element `z` in any join-semilattice `A`. -/
private def idealSupElem (P : Order.Ideal A) (z : A) : Order.Ideal A where
  carrier := {w : A | ∃ p ∈ P, w ≤ p ⊔ z}
  lower' _ _ h₁₂ := fun ⟨p, hp, h₂⟩ ↦ ⟨p, hp, h₁₂.trans h₂⟩
  nonempty' := let ⟨p₀, hp₀⟩ := P.nonempty; ⟨p₀, p₀, hp₀, le_sup_left⟩
  directed' w₁ := by
    rintro ⟨p₁, hp₁, hw₁⟩ w₂ ⟨p₂, hp₂, hw₂⟩
    exact ⟨w₁ ⊔ w₂, ⟨p₁ ⊔ p₂, P.sup_mem hp₁ hp₂,
      sup_le (hw₁.trans (sup_le_sup_right le_sup_left z))
        (hw₂.trans (sup_le_sup_right le_sup_right z))⟩,
      le_sup_left, le_sup_right⟩

private lemma le_idealSupElem (P : Order.Ideal A) (z : A) : P ≤ idealSupElem P z :=
  fun p hp ↦ ⟨p, hp, le_sup_left⟩

private lemma mem_idealSupElem_self (P : Order.Ideal A) (z : A) : z ∈ idealSupElem P z :=
  let ⟨p₀, hp₀⟩ := P.nonempty; ⟨p₀, hp₀, le_sup_right⟩

end IdealSupElem

section HalasSeparation
variable {A : Type*} [SemilatticeSup A] [OrderTop A] [IsDistribNearlattice A]

/-- **Halaš's Prime Ideal Separation Theorem (2006)**: in a distributive nearlattice `A`, for
every order ideal `I` and nearlattice filter `F` with disjoint carriers, there exists a nearlattice
prime ideal `P` containing `I` and disjoint from `F`. -/
theorem exists_isNearlatticePrime_disjoint {I : Order.Ideal A} {F : NearlatticeFilter A}
    (hIF : Disjoint (I : Set A) (F : Set A)) :
    ∃ P : Order.Ideal A, IsNearlatticePrime P ∧ I ≤ P ∧ Disjoint (P : Set A) (F : Set A) := by
  let 𝒟 : Set (Order.Ideal A) := {J : Order.Ideal A | Disjoint (J : Set A) (F : Set A)}
  have hchain : ∀ c ⊆ 𝒟, IsChain (· ≤ ·) c → ∀ J₀ ∈ c, ∃ ub ∈ 𝒟, ∀ J ∈ c, J ≤ ub := by
    intro c hcD hc J₀ hJ₀
    let C : Set (Set A) := SetLike.coe '' c
    have hC_idl : ∀ s ∈ C, Order.IsIdeal s := by rintro _ ⟨J, _, rfl⟩; exact J.isIdeal
    have hC_chain : IsChain (· ⊆ ·) C := by
      rintro _ ⟨J₁, h₁, rfl⟩ _ ⟨J₂, h₂, rfl⟩ hne
      exact hc h₁ h₂ fun h ↦ hne (congrArg SetLike.coe h)
    have hCu : Order.IsIdeal C.sUnion :=
      Order.isIdeal_sUnion_of_isChain hC_idl hC_chain ⟨J₀, Set.mem_image_of_mem SetLike.coe hJ₀⟩
    refine ⟨hCu.toIdeal, Set.disjoint_left.mpr ?_,
      fun J hJc ↦ (_root_.Order.Ideal.le_toIdeal hCu).mpr ?_⟩
    · rintro x ⟨_, ⟨J, hJc, rfl⟩, hxJ⟩ hxF
      exact Set.disjoint_left.mp (hcD hJc) hxJ hxF
    · exact fun x hx ↦ ⟨J, Set.mem_image_of_mem SetLike.coe hJc, hx⟩
  obtain ⟨P, hIP, hPmax⟩ := zorn_le_nonempty₀ 𝒟 hchain I hIF
  have hPF : Disjoint (P : Set A) (F : Set A) := hPmax.1
  have hPprime : IsNearlatticePrime P := by
    refine { toIsProper := _root_.Order.Ideal.isProper_of_notMem (p := ⊤) fun ht ↦
               Set.disjoint_left.mp hPF ht F.top_mem
             mem_or_mem' := fun {x y m} hm hmP ↦ ?_ }
    by_contra! hxy
    have hnot_disj (z : A) (hz : z ∉ P) : ¬ Disjoint (idealSupElem P z : Set A) (F : Set A) :=
      fun hdisj ↦ hz (hPmax.2 hdisj (le_idealSupElem P z) (mem_idealSupElem_self P z))
    obtain ⟨f₁, ⟨p₁, hp₁, hf₁⟩, hf₁F⟩ := Set.not_disjoint_iff.mp (hnot_disj x hxy.1)
    obtain ⟨f₂, ⟨p₂, hp₂, hf₂⟩, hf₂F⟩ := Set.not_disjoint_iff.mp (hnot_disj y hxy.2)
    let p : A := p₁ ⊔ p₂
    have hpxF : p ⊔ x ∈ F :=
      F.mem_of_le (hf₁.trans (sup_le_sup_right le_sup_left x)) hf₁F
    have hpyF : p ⊔ y ∈ F :=
      F.mem_of_le (hf₂.trans (sup_le_sup_right le_sup_right y)) hf₂F
    have hpmF : p ⊔ m ∈ F :=
      F.isGLB_mem hpxF hpyF (IsDistribNearlattice.sup_isGLB hm p)
    have hpmP : p ⊔ m ∈ P := P.sup_mem (P.sup_mem hp₁ hp₂) hmP
    exact Set.disjoint_left.mp hPF hpmP hpmF
  exact ⟨P, hPprime, hIP, hPF⟩

end HalasSeparation

end Order.Ideal

namespace IsDistribNearlattice
variable {A : Type*} [SemilatticeSup A] [OrderTop A] [IsDistribNearlattice A]

/-- **Point-separation corollary of Halaš's theorem**: in a distributive nearlattice `A`, whenever
`¬ x ≤ y`, there exists a nearlattice prime ideal `P` of `A` containing `y` and excluding `x`. -/
theorem exists_isNearlatticePrime_mem_notMem {x y : A} (hxy : ¬ x ≤ y) :
    ∃ P : Order.Ideal A, Order.Ideal.IsNearlatticePrime P ∧ y ∈ P ∧ x ∉ P := by
  have hdisj : Disjoint (_root_.Order.Ideal.principal y : Set A) (NearlatticeFilter.principal x) :=
    Set.disjoint_left.mpr fun _ hzy hxz ↦
      hxy ((NearlatticeFilter.mem_principal.mp hxz).trans
        (_root_.Order.Ideal.mem_principal.mp hzy))
  obtain ⟨P, hP, hyP, hPF⟩ := Order.Ideal.exists_isNearlatticePrime_disjoint hdisj
  exact ⟨P, hP, _root_.Order.Ideal.principal_le_iff.mp hyP,
    fun hxP ↦ Set.disjoint_left.mp hPF hxP (NearlatticeFilter.mem_principal.mpr le_rfl)⟩

end IsDistribNearlattice

/-! ### Four-element counterexample `CoatomFour` ($A_4 = \{\top, a, b, c\}$) -/

/-- The four-element semi-Boolean distributive nearlattice $A_4 = \{\top, a, b, c\}$ with greatest
element `top` and three pairwise incomparable minimal coatoms `a`, `b`, `c` having no common lower
bounds between distinct coatoms. -/
inductive CoatomFour : Type
  /-- First minimal coatom. -/ | a : CoatomFour
  /-- Second minimal coatom. -/ | b : CoatomFour
  /-- Third minimal coatom. -/ | c : CoatomFour
  /-- Greatest element. -/ | top : CoatomFour
  deriving DecidableEq, Repr

namespace CoatomFour

/-- `CoatomFour` is nontrivial (`a ≠ b`). -/
instance instNontrivial : Nontrivial CoatomFour := ⟨⟨a, b, by decide⟩⟩

/-- `SemilatticeSup` on `CoatomFour`, with `a`, `b`, `c` pairwise incomparable below `top`. -/
instance instSemilatticeSup : SemilatticeSup CoatomFour where
  le x y := x = y ∨ y = top
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro (_ | _ | _ | _) (_ | _ | _ | _) (_ | _ | _ | _) (_ | _) (_ | _) <;> simp_all
  le_antisymm := by rintro (_ | _ | _ | _) (_ | _ | _ | _) (_ | _) (_ | _) <;> simp_all
  sup x y := if x = y then x else top
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hx hy := by cases x <;> cases y <;> cases z <;> simp_all

/-- Decidable partial order relation on `CoatomFour`. -/
instance instDecidableLE : DecidableRel ((· ≤ ·) : CoatomFour → CoatomFour → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ y = top))

/-- `OrderTop` structure on `CoatomFour` with greatest element `top`. -/
instance instOrderTop : OrderTop CoatomFour := { top := top, le_top := fun _ ↦ Or.inr rfl }

private def fourImp (x y : CoatomFour) : CoatomFour := if x = y ∨ y = top then top else y

@[instance_reducible]
private def fourImplicationAlgebra : ImplicationAlgebra CoatomFour where
  imp := fourImp
  imp_contraction x y := by cases x <;> cases y <;> rfl
  imp_quasi_comm x y := by cases x <;> cases y <;> rfl
  imp_exchange x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- `CoatomFour` satisfies `IsSemiBoolean` (hence `IsDistribNearlattice` and `IsNearlattice`). -/
instance instIsSemiBoolean : IsSemiBoolean CoatomFour := by
  refine isSemiBoolean_iff_exists_semiBooleanAlgebra.mpr
    ⟨@ImplicationAlgebra.toSemiBooleanAlgebra _ fourImplicationAlgebra ⟨top⟩, fun x y ↦ ?_⟩
  rw [@ImplicationAlgebra.toSemiBooleanAlgebra_le_iff _ fourImplicationAlgebra ⟨top⟩,
    @ImplicationAlgebra.impLe_iff _ fourImplicationAlgebra]
  change fourImp x y = fourImp y y ↔ x ≤ y
  cases x <;> cases y <;> decide

/-- The singleton order ideal `{a}` of `CoatomFour`. -/
@[expose] def singletonIdealA : Order.Ideal CoatomFour where
  carrier := {a}
  lower' x y hxy hx := by
    rw [Set.mem_singleton_iff] at hx ⊢
    subst hx
    cases y <;> cases hxy <;> simp_all
  nonempty' := ⟨a, rfl⟩
  directed' := by rintro _ rfl _ rfl; exact ⟨a, rfl, le_rfl, le_rfl⟩

@[simp, norm_cast, grind =] theorem coe_singletonIdealA :
    (singletonIdealA : Set CoatomFour) = {a} := rfl

@[simp, grind =] theorem mem_singletonIdealA {x : CoatomFour} :
    x ∈ singletonIdealA ↔ x = a := Iff.rfl

/-- On `CoatomFour`, the singleton ideal `{a}` is a nearlattice prime ideal. -/
theorem isNearlatticePrime_singletonIdealA : Order.Ideal.IsNearlatticePrime singletonIdealA where
  toIsProper := _root_.Order.Ideal.isProper_of_notMem (p := top)
    (by rw [mem_singletonIdealA]; decide)
  mem_or_mem' {x y m} hm hmI := by
    rw [mem_singletonIdealA] at hmI
    subst hmI
    rw [mem_singletonIdealA, mem_singletonIdealA]
    have hax : a ≤ x := isGLB_pair_left hm
    have hay : a ≤ y := isGLB_pair_right hm
    by_contra! hxy
    have hxtop : x = top := by
      cases x with
      | a => exact absurd rfl hxy.1
      | b => exact absurd hax (by decide)
      | c => exact absurd hax (by decide)
      | top => rfl
    have hytop : y = top := by
      cases y with
      | a => exact absurd rfl hxy.2
      | b => exact absurd hay (by decide)
      | c => exact absurd hay (by decide)
      | top => rfl
    subst hxtop hytop
    rw [Set.pair_eq_singleton] at hm
    exact absurd (hm.unique isGLB_singleton) (by decide)

/-- The complement `{top, b, c}` of `singletonIdealA` in `CoatomFour` is not downward directed. -/
theorem not_directedOn_compl_singletonIdealA :
    ¬ DirectedOn (· ≥ ·) (singletonIdealA : Set CoatomFour)ᶜ := by
  intro h
  have hb : b ∈ (singletonIdealA : Set CoatomFour)ᶜ := by
    rw [Set.mem_compl_iff, SetLike.mem_coe, mem_singletonIdealA]; decide
  have hc : c ∈ (singletonIdealA : Set CoatomFour)ᶜ := by
    rw [Set.mem_compl_iff, SetLike.mem_coe, mem_singletonIdealA]; decide
  obtain ⟨z, _, hzb, hzc⟩ := h b hb c hc
  cases z <;> first | exact absurd hzb (by decide) | exact absurd hzc (by decide)

/-- On `CoatomFour`, `singletonIdealA` is **not** an `Order.Ideal.IsPrime` (separating
`IsNearlatticePrime` from `Order.Ideal.IsPrime` outside lattices). -/
theorem not_isPrime_singletonIdealA : ¬ singletonIdealA.IsPrime :=
  fun h ↦ not_directedOn_compl_singletonIdealA h.compl_filter.toPFilter.directed

end CoatomFour

end PaperLib
