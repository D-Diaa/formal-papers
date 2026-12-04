module

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import PaperLib.GroupTheory.Finite.CommutingGraph.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import TauCeti.GroupTheory.ExponentPrime

/-!
# Element Centralizer Sets and AC-Group Centralizer Partitions

This module develops element centralizer sets, primitive `n`-centralizer groups, pairwise
non-commuting subsets, and centralizer partitions for groups with abelian centralizers (AC-groups),
all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Group.centralizers`: the set `{Subgroup.centralizer {x} | x : G}` of element
  centralizers of `G`.
- `PaperLib.MulEquiv.centralizersEquiv`: functorial equivalence `centralizers G ≃ centralizers H`
  induced by a group isomorphism `e : G ≃* H`.
- `PaperLib.Group.IsPrimitiveNCentralizer`: predicate asserting `0 < n` and that both `G` and
  `G ⧸ Subgroup.center G` have `n` element centralizers.
- `PaperLib.Group.IsPairwiseNonCommuting`: predicate asserting that no two distinct elements of a
  subset `S : Set G` commute.
- `PaperLib.Group.nonCommutingCliqueNumber`: the non-commuting clique number `ω(G)`, defined as
  the supremum of cardinalities of finite pairwise non-commuting subsets of `G \ Z(G)`.

## Main results

- **Element centralizer sets and primitive `n`-centralizer groups**:
  `PaperLib.Group.centralizers_def`, `PaperLib.Group.mem_centralizers_iff`,
  `PaperLib.Group.top_mem_centralizers`, `PaperLib.Group.centralizer_mem_centralizers`,
  `PaperLib.Group.centralizer_eq_top_iff_mem_center`,
  `PaperLib.Group.natCard_centralizers_eq_one_iff`,
  `PaperLib.Group.finite_centralizers_of_finite_quotient_center`,
  `PaperLib.MulEquiv.centralizersEquiv_apply`, `PaperLib.MulEquiv.centralizersEquiv_symm_apply`,
  `PaperLib.MulEquiv.natCard_centralizers_eq`, `PaperLib.Group.isPrimitiveNCentralizer_def`,
  `PaperLib.Group.isPrimitiveNCentralizer_iff`,
  `PaperLib.Group.not_isPrimitiveNCentralizer_zero`,
  `PaperLib.MulEquiv.isPrimitiveNCentralizer_iff`.
- **Pairwise non-commuting subsets and clique number**:
  `PaperLib.Group.isPairwiseNonCommuting_def`, `PaperLib.Group.isPairwiseNonCommuting_iff`,
  `PaperLib.Group.nonCommutingCliqueNumber_def`,
  `PaperLib.Group.nonCommutingCliqueNumber_eq_zero_of_isMulCommutative`,
  `PaperLib.Group.IsPairwiseNonCommuting.finite_and_ncard_le_of_finite_centralizers`,
  `PaperLib.Group.IsPairwiseNonCommuting.ncard_le_nonCommutingCliqueNumber`,
  `PaperLib.Group.exists_finset_isPairwiseNonCommuting_card_eq`,
  `PaperLib.MulEquiv.nonCommutingCliqueNumber_eq`.
- **AC-group centralizer partitions and central quotients**:
  `PaperLib.Group.IsACGroup.centralizer_eq_iff_commute`,
  `PaperLib.Group.IsACGroup.inf_centralizer_eq_center`,
  `PaperLib.Group.IsACGroup.isElementaryAbelianPGroup_quotient_center`,
  `PaperLib.Group.IsACGroup.isPrimePow_card_quotient_center_of_isMulCommutative`,
  `PaperLib.Group.IsACGroup.not_isMulCommutative_of_not_primePow_card_quotient_center`,
  `PaperLib.Group.IsACGroup.exists_prime_nonempty_quotient_center_mulEquiv_pi_zmod`,
  `PaperLib.Group.IsACGroup.natCard_centralizers_eq_nonCommutingCliqueNumber_add_one`,
  `PaperLib.Group.natCard_centralizers_eq_nonCommutingCliqueNumber_add_one_iff`.
- **Intended-domain witnesses (`Unit`, `S_3`, `D_8`, `ℤ × D_8`)**:
  `PaperLib.Group.nonCommutingCliqueNumber_unit`,
  `PaperLib.Group.natCard_centralizers_perm_fin_three`,
  `PaperLib.Group.isPrimitiveNCentralizer_perm_fin_three`,
  `PaperLib.Group.nonCommutingCliqueNumber_perm_fin_three`,
  `PaperLib.Group.natCard_centralizers_dihedralGroup_four`,
  `PaperLib.Group.nonCommutingCliqueNumber_dihedralGroup_four`,
  `PaperLib.Group.not_isPrimitiveNCentralizer_dihedralGroup_four`,
  `PaperLib.Group.isACGroup_multiplicative_int_prod_dihedralGroup_four`,
  `PaperLib.Group.natCard_centralizers_multiplicative_int_prod_dihedralGroup_four`,
  `PaperLib.Group.nonCommutingCliqueNumber_multiplicative_int_prod_dihedralGroup_four`.

## References

* A. Abdollahi, S. Akbari, and H. R. Maimani, *Non-commuting graph of a group*, J. Algebra
  (2006), `doi:10.1016/j.jalgebra.2006.02.015`.
* S.-M. Belcastro and G. J. Sherman, *Counting centralizers in finite groups*, Math. Mag.
  (1994), `doi:10.1080/0025570x.1994.11996252`.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society, 2008, `doi:10.1090/gsm/092`.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.

## Tags

centralizer set, primitive n-centralizer group, AC-group, non-commuting clique number,
centralizer partition
-/

public section

namespace PaperLib

open scoped commutatorElement

private lemma mem_centralizer_singleton_commute {G : Type*} [Group G] {x y : G} :
    y ∈ Subgroup.centralizer {x} ↔ Commute x y := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact eq_comm

/-! ### 1. Element Centralizer Sets and Primitive `n`-Centralizer Groups -/

namespace Group

section Centralizers

variable {G : Type*} [Group G]

variable (G) in
/-- The set of element centralizers `{Subgroup.centralizer {x} | x : G}` of a group `G`. -/
def centralizers : Set (Subgroup G) :=
  Set.range (fun x : G ↦ Subgroup.centralizer {x})

variable (G) in
/-- Definitional expansion of `PaperLib.Group.centralizers`. -/
theorem centralizers_def :
    centralizers G = Set.range (fun x : G ↦ Subgroup.centralizer {x}) := by
  rfl

@[grind =]
theorem mem_centralizers_iff {H : Subgroup G} :
    H ∈ centralizers G ↔ ∃ x : G, Subgroup.centralizer {x} = H :=
  Iff.rfl

variable (G) in
/-- The whole group `⊤` always belongs to `PaperLib.Group.centralizers G`. -/
theorem top_mem_centralizers : (⊤ : Subgroup G) ∈ centralizers G :=
  ⟨1, by ext y; simp [Subgroup.mem_centralizer_singleton_iff]⟩

/-- The centralizer `Subgroup.centralizer {x}` of any element `x : G` lies in
`PaperLib.Group.centralizers G`. -/
theorem centralizer_mem_centralizers (x : G) :
    Subgroup.centralizer {x} ∈ centralizers G :=
  ⟨x, rfl⟩

/-- The centralizer `Subgroup.centralizer {x}` equals `⊤` if and only if `x` lies in
`Subgroup.center G`. -/
theorem centralizer_eq_top_iff_mem_center (x : G) :
    Subgroup.centralizer {x} = ⊤ ↔ x ∈ Subgroup.center G := by
  rw [eq_top_iff, Subgroup.mem_center_iff]
  exact ⟨fun h g ↦ Subgroup.mem_centralizer_singleton_iff.mp (h (Subgroup.mem_top g)),
    fun h g _ ↦ Subgroup.mem_centralizer_singleton_iff.mpr (h g)⟩

variable (G) in
/-- A group `G` has a unique element centralizer (`Nat.card (centralizers G) = 1`) if and only
if `G` is commutative. -/
theorem natCard_centralizers_eq_one_iff :
    Nat.card (centralizers G) = 1 ↔ IsMulCommutative G := by
  have hne : Nonempty (centralizers G) := ⟨⟨⊤, top_mem_centralizers G⟩⟩
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨fun ⟨hsub, _⟩ ↦ ⟨⟨fun a b ↦ ?_⟩⟩, fun hcomm ↦ ⟨⟨fun H₁ H₂ ↦ Subtype.ext ?_⟩, hne⟩⟩
  · have htop : Subgroup.centralizer {b} = ⊤ :=
      congrArg Subtype.val (hsub.elim ⟨Subgroup.centralizer {b}, centralizer_mem_centralizers b⟩
        ⟨⊤, top_mem_centralizers G⟩)
    exact Subgroup.mem_center_iff.mp ((centralizer_eq_top_iff_mem_center b).mp htop) a
  · obtain ⟨x₁, hx₁⟩ := H₁.2
    obtain ⟨x₂, hx₂⟩ := H₂.2
    have h₁ : Subgroup.centralizer {x₁} = ⊤ :=
      (centralizer_eq_top_iff_mem_center x₁).mpr
        (Subgroup.mem_center_iff.mpr fun y ↦ hcomm.is_comm.comm y x₁)
    have h₂ : Subgroup.centralizer {x₂} = ⊤ :=
      (centralizer_eq_top_iff_mem_center x₂).mpr
        (Subgroup.mem_center_iff.mpr fun y ↦ hcomm.is_comm.comm y x₂)
    rw [← hx₁, ← hx₂]
    dsimp only
    rw [h₁, h₂]

variable (G) in
/-- A group `G` is a *primitive `n`-centralizer group* if `0 < n` and both `G` and its central
quotient `G ⧸ Subgroup.center G` have `Nat.card` of element centralizers equal to `n` (which in
particular implies both centralizer sets are finite). -/
def IsPrimitiveNCentralizer (n : ℕ) : Prop :=
  0 < n ∧ Nat.card (centralizers G) = n ∧ Nat.card (centralizers (G ⧸ Subgroup.center G)) = n

variable (G) in
/-- Definitional expansion of `PaperLib.Group.IsPrimitiveNCentralizer`. -/
theorem isPrimitiveNCentralizer_def (n : ℕ) :
    IsPrimitiveNCentralizer G n =
      (0 < n ∧ Nat.card (centralizers G) = n ∧
        Nat.card (centralizers (G ⧸ Subgroup.center G)) = n) := by
  rfl

@[grind =]
theorem isPrimitiveNCentralizer_iff {n : ℕ} :
    IsPrimitiveNCentralizer G n ↔
      0 < n ∧ Nat.card (centralizers G) = n ∧
        Nat.card (centralizers (G ⧸ Subgroup.center G)) = n := by
  rfl

variable (G) in
/-- No group is a primitive `0`-centralizer group. -/
theorem not_isPrimitiveNCentralizer_zero : ¬ IsPrimitiveNCentralizer G 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.1

end Centralizers

end Group

namespace MulEquiv

section CentralizerInvariance

variable {G H : Type*} [Group G] [Group H]

private lemma map_centralizer_singleton (e : G ≃* H) (x : G) :
    (Subgroup.centralizer {x}).map e.toMonoidHom = Subgroup.centralizer {e x} := by
  ext h
  simp only [Subgroup.mem_map, Subgroup.mem_centralizer_singleton_iff,
    _root_.MulEquiv.coe_toMonoidHom]
  refine ⟨fun ⟨g, hg, hgh⟩ ↦ ?_, fun hh ↦ ⟨e.symm h, ?_, e.apply_symm_apply h⟩⟩
  · subst hgh
    exact hg.map e
  · simpa using hh.map e.symm

/-- A group isomorphism `e : G ≃* H` induces a bijection between `PaperLib.Group.centralizers G`
and `PaperLib.Group.centralizers H`. -/
def centralizersEquiv (e : G ≃* H) : Group.centralizers G ≃ Group.centralizers H where
  toFun K := ⟨K.1.map e.toMonoidHom, by
    obtain ⟨x, hx⟩ := K.2
    exact ⟨e x, by rw [← hx, map_centralizer_singleton]⟩⟩
  invFun L := ⟨L.1.map e.symm.toMonoidHom, by
    obtain ⟨y, hy⟩ := L.2
    exact ⟨e.symm y, by rw [← hy, map_centralizer_singleton]⟩⟩
  left_inv K := Subtype.ext (by ext g; simp)
  right_inv L := Subtype.ext (by ext h; simp)

@[simp, grind =]
theorem centralizersEquiv_apply (e : G ≃* H) (K : Group.centralizers G) :
    (centralizersEquiv e K).1 = K.1.map e.toMonoidHom := by
  rfl

@[simp, grind =]
theorem centralizersEquiv_symm_apply (e : G ≃* H) (L : Group.centralizers H) :
    ((centralizersEquiv e).symm L).1 = L.1.map e.symm.toMonoidHom := by
  rfl

/-- Isomorphic groups have the same cardinality of element centralizers. -/
theorem natCard_centralizers_eq (e : G ≃* H) :
    Nat.card (Group.centralizers G) = Nat.card (Group.centralizers H) :=
  Nat.card_congr (centralizersEquiv e)

private lemma map_center_eq (e : G ≃* H) :
    (Subgroup.center G).map e.toMonoidHom = Subgroup.center H := by
  ext h
  simp only [Subgroup.mem_map, Subgroup.mem_center_iff, _root_.MulEquiv.coe_toMonoidHom]
  refine ⟨fun ⟨g, hg, hgh⟩ y ↦ ?_, fun hh ↦ ⟨e.symm h, fun g ↦ ?_, e.apply_symm_apply h⟩⟩
  · subst hgh
    simpa [map_mul] using congrArg e (hg (e.symm y))
  · exact e.injective (by simpa [map_mul] using hh (e g))

/-- Being a primitive `n`-centralizer group is invariant under group isomorphism. -/
theorem isPrimitiveNCentralizer_iff (e : G ≃* H) (n : ℕ) :
    Group.IsPrimitiveNCentralizer G n ↔ Group.IsPrimitiveNCentralizer H n := by
  let qEquiv : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H) :=
    QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) e (map_center_eq e)
  simp only [Group.isPrimitiveNCentralizer_iff, natCard_centralizers_eq e,
    natCard_centralizers_eq qEquiv]

end CentralizerInvariance

end MulEquiv

/-! ### 2. Pairwise Non-Commuting Subsets and Non-Commuting Clique Number -/

namespace Group

section PairwiseNonCommuting

variable {G : Type*} [Group G]

/-- A subset `S : Set G` is *pairwise non-commuting* if no two distinct elements of `S` commute. -/
def IsPairwiseNonCommuting (S : Set G) : Prop :=
  S.Pairwise (fun x y ↦ ¬ Commute x y)

variable (G) in
/-- Definitional expansion of `PaperLib.Group.IsPairwiseNonCommuting`. -/
theorem isPairwiseNonCommuting_def (S : Set G) :
    IsPairwiseNonCommuting S = S.Pairwise (fun x y ↦ ¬ Commute x y) := by
  rfl

@[grind =]
theorem isPairwiseNonCommuting_iff {S : Set G} :
    IsPairwiseNonCommuting S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Commute x y :=
  ⟨fun h _ hx _ hy hxy ↦ h hx hy hxy, fun h _ hx _ hy hxy ↦ h _ hx _ hy hxy⟩

variable (G) in
/-- The *non-commuting clique number* `ω(G)` of a group `G`, defined as the supremum of the
cardinalities of finite pairwise non-commuting subsets of non-central elements `G \ Z(G)`. -/
noncomputable def nonCommutingCliqueNumber : ℕ :=
  sSup { n : ℕ | ∃ S : Finset G,
    (∀ x ∈ S, x ∉ Subgroup.center G) ∧ IsPairwiseNonCommuting (S : Set G) ∧ S.card = n }

variable (G) in
/-- Definitional expansion of `PaperLib.Group.nonCommutingCliqueNumber`. -/
theorem nonCommutingCliqueNumber_def :
    nonCommutingCliqueNumber G =
      sSup { n : ℕ | ∃ S : Finset G,
        (∀ x ∈ S, x ∉ Subgroup.center G) ∧ IsPairwiseNonCommuting (S : Set G) ∧ S.card = n } := by
  rfl

variable (G) in
/-- Every commutative group has non-commuting clique number `0`. -/
theorem nonCommutingCliqueNumber_eq_zero_of_isMulCommutative [hcomm : IsMulCommutative G] :
    nonCommutingCliqueNumber G = 0 := by
  rw [nonCommutingCliqueNumber_def]
  have hsub : { n : ℕ | ∃ S : Finset G,
      (∀ x ∈ S, x ∉ Subgroup.center G) ∧ IsPairwiseNonCommuting (S : Set G) ∧ S.card = n } =
      {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨S, hnc, _, hcard⟩ ↦ ?_,
      fun hn ↦ ⟨∅, by simp, by simp [isPairwiseNonCommuting_iff], hn.symm⟩⟩
    have hS_empty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hnc x hx (Subgroup.center_eq_top (G := G) ▸ Subgroup.mem_top x)
    rw [← hcard, hS_empty, Finset.card_empty]
  rw [hsub, csSup_singleton]

/-- If `PaperLib.Group.centralizers G` is finite, then every pairwise non-commuting subset `S` of
`G` is finite and satisfies `S.ncard ≤ Nat.card (centralizers G)`. -/
theorem IsPairwiseNonCommuting.finite_and_ncard_le_of_finite_centralizers
    (hfin : Finite (centralizers G)) {S : Set G} (hS : IsPairwiseNonCommuting S) :
    S.Finite ∧ S.ncard ≤ Nat.card (centralizers G) := by
  let f : S → centralizers G :=
    fun x ↦ ⟨Subgroup.centralizer {x.1}, centralizer_mem_centralizers x.1⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hcent : Subgroup.centralizer {x.1} = Subgroup.centralizer {y.1} :=
      congrArg Subtype.val hxy
    have hcomm : Commute x.1 y.1 :=
      mem_centralizer_singleton_commute.mp
        (hcent ▸ mem_centralizer_singleton_commute.mpr (Commute.refl y.1))
    by_contra hne
    exact hS x.2 y.2 (fun h ↦ hne (Subtype.ext h)) hcomm
  have hSfin : Finite S := Finite.of_injective f hf
  refine ⟨hSfin, ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf

/-- If `PaperLib.Group.centralizers G` is finite, then every pairwise non-commuting subset `S` of
non-central elements of `G` has `S.ncard ≤ nonCommutingCliqueNumber G`. -/
theorem IsPairwiseNonCommuting.ncard_le_nonCommutingCliqueNumber
    (hfin : Finite (centralizers G)) {S : Set G} (hS_nc : ∀ x ∈ S, x ∉ Subgroup.center G)
    (hS : IsPairwiseNonCommuting S) :
    S.ncard ≤ nonCommutingCliqueNumber G := by
  obtain ⟨hSfin, _⟩ := hS.finite_and_ncard_le_of_finite_centralizers hfin
  have hbdd :
      BddAbove { n : ℕ | ∃ T : Finset G,
        (∀ x ∈ T, x ∉ Subgroup.center G) ∧ IsPairwiseNonCommuting (T : Set G) ∧ T.card = n } :=
    ⟨Nat.card (centralizers G), by
      rintro n ⟨T, _, hT, rfl⟩
      simpa [Set.ncard_coe_finset] using (hT.finite_and_ncard_le_of_finite_centralizers hfin).2⟩
  refine le_csSup hbdd ⟨hSfin.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    exact hS_nc x ((Set.Finite.mem_toFinset hSfin).mp hx)
  · simpa using hS
  · rw [Set.ncard_eq_toFinset_card S hSfin]

/-- If `PaperLib.Group.centralizers G` is finite, there exists a finite pairwise non-commuting
subset of non-central elements of `G` attaining `PaperLib.Group.nonCommutingCliqueNumber G`. -/
theorem exists_finset_isPairwiseNonCommuting_card_eq (hfin : Finite (centralizers G)) :
    ∃ S : Finset G, (∀ x ∈ S, x ∉ Subgroup.center G) ∧
      IsPairwiseNonCommuting (S : Set G) ∧ S.card = nonCommutingCliqueNumber G := by
  let A : Set ℕ := { n : ℕ | ∃ S : Finset G,
    (∀ x ∈ S, x ∉ Subgroup.center G) ∧ IsPairwiseNonCommuting (S : Set G) ∧ S.card = n }
  have hne : A.Nonempty := ⟨0, ∅, by simp, by simp [isPairwiseNonCommuting_iff], rfl⟩
  have hbdd : BddAbove A :=
    ⟨Nat.card (centralizers G), by
      rintro n ⟨T, _, hT, rfl⟩
      simpa [Set.ncard_coe_finset] using (hT.finite_and_ncard_le_of_finite_centralizers hfin).2⟩
  exact Nat.sSup_mem hne hbdd

end PairwiseNonCommuting

end Group

namespace MulEquiv

/-- Isomorphic groups have the same non-commuting clique number
`PaperLib.Group.nonCommutingCliqueNumber`. -/
theorem nonCommutingCliqueNumber_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.nonCommutingCliqueNumber G = Group.nonCommutingCliqueNumber H := by
  have hcent : ∀ x : G, e x ∈ Subgroup.center H ↔ x ∈ Subgroup.center G := fun x ↦ by
    simp only [Subgroup.mem_center_iff]
    refine ⟨fun h g ↦ e.injective (by simpa [map_mul] using h (e g)), fun h y ↦ ?_⟩
    obtain ⟨g, rfl⟩ := e.surjective y
    simpa [map_mul] using congrArg e (h g)
  simp only [Group.nonCommutingCliqueNumber_def]
  congr 1
  ext n
  refine ⟨fun ⟨S, hnc, hS, hcard⟩ ↦ ⟨S.map e.toEmbedding, ?_, ?_, ?_⟩,
    fun ⟨T, hnc, hT, hcard⟩ ↦ ⟨T.map e.symm.toEmbedding, ?_, ?_, ?_⟩⟩
  · intro y hy
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hcent x).not.mpr (hnc x hx)
  · intro x hx y hy hxy hcomm
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hS ha hb (fun h ↦ hxy (congrArg e h))
      (e.injective (by simpa [Commute, SemiconjBy, map_mul] using hcomm))
  · simp [hcard]
  · intro x hx
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact fun h ↦ hnc y hy (by simpa using (hcent (e.symm y)).mpr h)
  · intro x hx y hy hxy hcomm
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hT ha hb (fun h ↦ hxy (congrArg e.symm h))
      (e.symm.injective (by simpa [Commute, SemiconjBy, map_mul] using hcomm))
  · simp [hcard]

end MulEquiv

/-! ### 3. AC-Group Centralizer Partitions and Central Quotients -/

namespace Group

namespace IsACGroup

section PartitionAndQuotient

variable {G : Type*} [Group G]

/-- In an AC-group `G`, two non-central elements `x` and `y` have equal centralizers if and only
if they commute. -/
theorem centralizer_eq_iff_commute [IsACGroup G] {x y : G}
    (hx : x ∉ Subgroup.center G) (hy : y ∉ Subgroup.center G) :
    Subgroup.centralizer {x} = Subgroup.centralizer {y} ↔ Commute x y := by
  refine ⟨fun h ↦ mem_centralizer_singleton_commute.mp
    (h ▸ mem_centralizer_singleton_commute.mpr (Commute.refl y)), fun hcomm ↦ ?_⟩
  ext z
  simp only [mem_centralizer_singleton_commute]
  refine ⟨fun hxz ↦ ?_, fun hyz ↦ ?_⟩
  · have hc := IsACGroup.centralizer_isMulCommutative x hx
    exact congrArg Subtype.val (hc.is_comm.comm
      ⟨y, mem_centralizer_singleton_commute.mpr hcomm⟩
      ⟨z, mem_centralizer_singleton_commute.mpr hxz⟩)
  · have hc := IsACGroup.centralizer_isMulCommutative y hy
    exact congrArg Subtype.val (hc.is_comm.comm
      ⟨x, mem_centralizer_singleton_commute.mpr hcomm.symm⟩
      ⟨z, mem_centralizer_singleton_commute.mpr hyz⟩)

/-- In an AC-group `G`, any two distinct centralizers of non-central elements intersect
precisely in `Subgroup.center G`. -/
theorem inf_centralizer_eq_center [IsACGroup G] {x y : G}
    (hx : x ∉ Subgroup.center G) (hy : y ∉ Subgroup.center G)
    (hne : Subgroup.centralizer {x} ≠ Subgroup.centralizer {y}) :
    Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y} = Subgroup.center G := by
  apply le_antisymm
  · intro z ⟨hzx, hzy⟩
    by_contra hz
    have h1 := (centralizer_eq_iff_commute hx hz).mpr (mem_centralizer_singleton_commute.mp hzx)
    have h2 := (centralizer_eq_iff_commute hy hz).mpr (mem_centralizer_singleton_commute.mp hzy)
    exact hne (h1.trans h2.symm)
  · intro z hz
    exact ⟨mem_centralizer_singleton_commute.mpr (Subgroup.mem_center_iff.mp hz x),
      mem_centralizer_singleton_commute.mpr (Subgroup.mem_center_iff.mp hz y)⟩

private lemma commutatorElement_mem_center_of_isMulCommutative
    (hab : IsMulCommutative (G ⧸ Subgroup.center G)) (a b : G) :
    ⁅a, b⁆ ∈ Subgroup.center G := by
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' (Subgroup.center G) ⁅a, b⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact hab.is_comm.comm _ _

private lemma commutatorElement_pow_left_of_commute {x y : G} (hc : Commute x ⁅x, y⁆) (n : ℕ) :
    ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm_n : x * ⁅x ^ n, y⁆ = ⁅x ^ n, y⁆ * x := ih ▸ (hc.pow_right n).eq
    calc
      ⁅x ^ (n + 1), y⁆
          = x * x ^ n * y * (x ^ n)⁻¹ * x⁻¹ * y⁻¹ := by
            simp [commutatorElement_def, pow_succ', mul_assoc]
      _ = (x * (x ^ n * y * (x ^ n)⁻¹ * y⁻¹)) * y * x⁻¹ * y⁻¹ := by
            simp only [mul_assoc, inv_mul_cancel_left]
      _ = (x * ⁅x ^ n, y⁆) * y * x⁻¹ * y⁻¹ := by simp [commutatorElement_def, mul_assoc]
      _ = (⁅x ^ n, y⁆ * x) * y * x⁻¹ * y⁻¹ := by rw [hcomm_n]
      _ = ⁅x ^ n, y⁆ * (x * y * x⁻¹ * y⁻¹) := by simp only [mul_assoc]
      _ = ⁅x, y⁆ ^ (n + 1) := by rw [ih, commutatorElement_def, pow_succ]

private lemma commutatorElement_mul_self_of_commute {x y : G} (hc : Commute x ⁅y, x⁆) :
    ⁅x * y, x⁆ = ⁅y, x⁆ := by
  calc
    ⁅x * y, x⁆
        = x * (y * x * y⁻¹ * x⁻¹) * x⁻¹ := by simp [commutatorElement_def, mul_assoc]
    _ = (x * ⁅y, x⁆) * x⁻¹ := by simp [commutatorElement_def, mul_assoc]
    _ = (⁅y, x⁆ * x) * x⁻¹ := by rw [hc.eq]
    _ = ⁅y, x⁆ := by simp

private lemma orderOf_mk_eq_orderOf_commutator [IsACGroup G]
    (hab : IsMulCommutative (G ⧸ Subgroup.center G)) {x y : G} (hnc : ¬ Commute x y) :
    orderOf (QuotientGroup.mk' (Subgroup.center G) x) = orderOf ⁅x, y⁆ := by
  refine orderOf_eq_orderOf_iff.mpr fun n ↦ ?_
  change (QuotientGroup.mk (s := Subgroup.center G) x) ^ n = 1 ↔ ⁅x, y⁆ ^ n = 1
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  have hcomm_mem : ⁅x, y⁆ ∈ Subgroup.center G :=
    commutatorElement_mem_center_of_isMulCommutative hab x y
  have hpow_comm : ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n :=
    commutatorElement_pow_left_of_commute (Subgroup.mem_center_iff.mp hcomm_mem x) n
  rw [← hpow_comm]
  change x ^ n ∈ Subgroup.center G ↔ ⁅x ^ n, y⁆ = 1
  rw [commutatorElement_eq_one_iff_mul_comm]
  refine ⟨fun hzn ↦ (Subgroup.mem_center_iff.mp hzn y).symm, fun hcomm_n ↦ ?_⟩
  by_contra hxn
  have hAC := IsACGroup.centralizer_isMulCommutative (x ^ n) hxn
  exact hnc (congrArg Subtype.val (hAC.is_comm.comm
    ⟨x, mem_centralizer_singleton_commute.mpr (Commute.self_pow x n).symm⟩
    ⟨y, mem_centralizer_singleton_commute.mpr hcomm_n⟩))

private lemma prime_orderOf_mk_of_not_commute [Finite (G ⧸ Subgroup.center G)] [IsACGroup G]
    (hab : IsMulCommutative (G ⧸ Subgroup.center G)) {x y : G} (hnc : ¬ Commute x y) :
    Nat.Prime (orderOf (QuotientGroup.mk' (Subgroup.center G) x)) := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  set k := orderOf (π x)
  have hx_nc : x ∉ Subgroup.center G := fun hx ↦ hnc (Subgroup.mem_center_iff.mp hx y).symm
  have hπx_ne : π x ≠ 1 := fun h ↦ hx_nc ((QuotientGroup.eq_one_iff x).mp h)
  have hk_pos : 0 < k := orderOf_pos (π x)
  have hk_ne_one : k ≠ 1 := fun h ↦ hπx_ne (orderOf_eq_one_iff.mp h)
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime hk_ne_one
  obtain ⟨m, hm⟩ := Nat.minFac_dvd k
  have hm_ne : m ≠ 0 := fun h ↦ by rw [h, mul_zero] at hm; exact hk_pos.ne' hm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
  have hord_yx : orderOf ⁅y, x⁆ = k := by
    have h1 : orderOf ⁅x, y⁆ = k := (orderOf_mk_eq_orderOf_commutator hab hnc).symm
    have hinv : ⁅y, x⁆ = ⁅x, y⁆⁻¹ := by simp [commutatorElement_def, mul_assoc]
    rw [hinv, orderOf_inv, h1]
  have hm_lt : m < orderOf ⁅y, x⁆ := by
    rw [hord_yx, hm]
    exact lt_mul_of_one_lt_left hm_pos hp.one_lt
  have hyxm_ne : ⁅y, x⁆ ^ m ≠ 1 := pow_ne_one_of_lt_orderOf hm_ne hm_lt
  have hyx_mem : ⁅y, x⁆ ∈ Subgroup.center G :=
    commutatorElement_mem_center_of_isMulCommutative hab y x
  have hymx_eq : ⁅y ^ m, x⁆ = ⁅y, x⁆ ^ m :=
    commutatorElement_pow_left_of_commute (Subgroup.mem_center_iff.mp hyx_mem y) m
  have hzx_eq : ⁅x * y ^ m, x⁆ = ⁅y, x⁆ ^ m := by
    refine (commutatorElement_mul_self_of_commute ?_).trans hymx_eq
    rw [hymx_eq]
    exact Subgroup.mem_center_iff.mp (Subgroup.pow_mem (Subgroup.center G) hyx_mem m) x
  have hnc_zx : ¬ Commute (x * y ^ m) x := by
    have hce : ⁅x * y ^ m, x⁆ = 1 ↔ Commute (x * y ^ m) x := commutatorElement_eq_one_iff_mul_comm
    rw [← hce, hzx_eq]
    exact hyxm_ne
  have hord_z : orderOf (π (x * y ^ m)) = p := by
    rw [orderOf_mk_eq_orderOf_commutator hab hnc_zx, hzx_eq, orderOf_pow' _ hm_ne, hord_yx, hm]
    rw [Nat.gcd_eq_right ⟨p, mul_comm p m⟩, Nat.mul_div_cancel _ hm_pos]
  have hpow_z : (π (x * y ^ m)) ^ p = 1 := by rw [← hord_z, pow_orderOf_eq_one]
  have hord_y : orderOf (π y) = k := by
    rw [orderOf_mk_eq_orderOf_commutator hab (fun h ↦ hnc h.symm), hord_yx]
  have hpow_y : (π y) ^ (p * m) = 1 := by rw [← hm, ← hord_y, pow_orderOf_eq_one]
  have hpow_x : (π x) ^ p = 1 := by
    have hcomm_q : Commute (π x) ((π y) ^ m) := hab.is_comm.comm _ _
    rw [map_mul, map_pow, hcomm_q.mul_pow, ← pow_mul, mul_comm m p, hpow_y, mul_one] at hpow_z
    exact hpow_z
  rcases hp.eq_one_or_self_of_dvd k (orderOf_dvd_of_pow_eq_one hpow_x) with hk1 | hk_eq
  · exact absurd hk1 hk_ne_one
  · rw [hk_eq]
    exact hp

private lemma orderOf_mk_eq_of_not_mem_center [IsACGroup G]
    (hab : IsMulCommutative (G ⧸ Subgroup.center G))
    {x₁ x₂ : G} (hx₁ : x₁ ∉ Subgroup.center G) (hx₂ : x₂ ∉ Subgroup.center G) :
    orderOf (QuotientGroup.mk' (Subgroup.center G) x₁) =
      orderOf (QuotientGroup.mk' (Subgroup.center G) x₂) := by
  by_cases h12 : Commute x₁ x₂
  · rw [Subgroup.mem_center_iff] at hx₁
    push Not at hx₁
    obtain ⟨y₁, hy₁⟩ := hx₁
    have hnc₁ : ¬ Commute x₁ y₁ := fun h ↦ hy₁ h.symm
    have hy₁x₁_mem : ⁅y₁, x₁⁆ ∈ Subgroup.center G :=
      commutatorElement_mem_center_of_isMulCommutative hab y₁ x₁
    have hzx₁ : ⁅x₁ * y₁, x₁⁆ = ⁅y₁, x₁⁆ :=
      commutatorElement_mul_self_of_commute (Subgroup.mem_center_iff.mp hy₁x₁_mem x₁)
    have hnc_zx₁ : ¬ Commute (x₁ * y₁) x₁ := by
      have hce : ⁅x₁ * y₁, x₁⁆ = 1 ↔ Commute (x₁ * y₁) x₁ := commutatorElement_eq_one_iff_mul_comm
      rw [← hce, hzx₁, commutatorElement_eq_one_iff_mul_comm]
      exact fun h ↦ hnc₁ h.symm
    have hnc_zx₂ : ¬ Commute (x₁ * y₁) x₂ := by
      intro hcomm
      have hy₂ : Commute y₁ x₂ := by
        apply mul_left_cancel (a := x₁)
        calc
          x₁ * (y₁ * x₂) = (x₁ * y₁) * x₂ := by rw [mul_assoc]
          _ = x₂ * (x₁ * y₁) := hcomm.eq
          _ = (x₂ * x₁) * y₁ := by rw [mul_assoc]
          _ = (x₁ * x₂) * y₁ := by rw [h12.eq]
          _ = x₁ * (x₂ * y₁) := by rw [mul_assoc]
      have hAC := IsACGroup.centralizer_isMulCommutative x₂ hx₂
      exact hnc₁ (congrArg Subtype.val (hAC.is_comm.comm
        ⟨x₁, mem_centralizer_singleton_commute.mpr h12.symm⟩
        ⟨y₁, mem_centralizer_singleton_commute.mpr hy₂.symm⟩))
    have hinv : ⁅x₁ * y₁, x₁⁆ = ⁅x₁, x₁ * y₁⁆⁻¹ := by simp [commutatorElement_def, mul_assoc]
    have hinv2 : ⁅x₁ * y₁, x₂⁆ = ⁅x₂, x₁ * y₁⁆⁻¹ := by simp [commutatorElement_def, mul_assoc]
    calc
      orderOf (QuotientGroup.mk' (Subgroup.center G) x₁)
          = orderOf ⁅x₁, x₁ * y₁⁆ :=
            orderOf_mk_eq_orderOf_commutator hab (fun h ↦ hnc_zx₁ h.symm)
      _ = orderOf ⁅x₁ * y₁, x₁⁆ := by rw [hinv, orderOf_inv]
      _ = orderOf (QuotientGroup.mk' (Subgroup.center G) (x₁ * y₁)) :=
            (orderOf_mk_eq_orderOf_commutator hab hnc_zx₁).symm
      _ = orderOf ⁅x₁ * y₁, x₂⁆ :=
            orderOf_mk_eq_orderOf_commutator hab hnc_zx₂
      _ = orderOf ⁅x₂, x₁ * y₁⁆ := by rw [hinv2, orderOf_inv]
      _ = orderOf (QuotientGroup.mk' (Subgroup.center G) x₂) :=
            (orderOf_mk_eq_orderOf_commutator hab (fun h ↦ hnc_zx₂ h.symm)).symm
  · have hinv : ⁅x₁, x₂⁆ = ⁅x₂, x₁⁆⁻¹ := by simp [commutatorElement_def, mul_assoc]
    rw [orderOf_mk_eq_orderOf_commutator hab h12,
      orderOf_mk_eq_orderOf_commutator hab (fun h ↦ h12 h.symm), hinv, orderOf_inv]

/-- If `G` is a finite AC-group whose central quotient `G ⧸ Subgroup.center G` is commutative,
then `G ⧸ Subgroup.center G` is an elementary abelian `p`-group for some prime `p`. -/
theorem isElementaryAbelianPGroup_quotient_center [Finite G] [IsACGroup G]
    (hab : IsMulCommutative (G ⧸ Subgroup.center G)) :
    ∃ p : ℕ, p.Prime ∧ _root_.Group.IsElementaryAbelianPGroup p (G ⧸ Subgroup.center G) := by
  by_cases hcomm : IsMulCommutative G
  · refine ⟨2, Nat.prime_two, hab, fun q ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
    have hg : g ∈ Subgroup.center G :=
      Subgroup.mem_center_iff.mpr fun x ↦ hcomm.is_comm.comm x g
    have hq1 : QuotientGroup.mk' (Subgroup.center G) g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [hq1, one_pow]
  · obtain ⟨⟨x₀, hx₀⟩⟩ := (nonempty_nonCentral_iff G).mpr hcomm
    have hx₀' := hx₀
    rw [Subgroup.mem_center_iff] at hx₀'
    push Not at hx₀'
    obtain ⟨y₀, hy₀⟩ := hx₀'
    let p := orderOf (QuotientGroup.mk' (Subgroup.center G) x₀)
    have hp : p.Prime := prime_orderOf_mk_of_not_commute hab (fun h ↦ hy₀ h.symm)
    refine ⟨p, hp, hab, fun q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
    by_cases hx : x ∈ Subgroup.center G
    · have hq1 : QuotientGroup.mk' (Subgroup.center G) x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [hq1, one_pow]
    · have hord : orderOf (QuotientGroup.mk' (Subgroup.center G) x) = p :=
        orderOf_mk_eq_of_not_mem_center hab hx hx₀
      rw [← hord, pow_orderOf_eq_one]

/-- If `G` is a finite non-abelian AC-group whose central quotient `G ⧸ Subgroup.center G` is
commutative, then `Nat.card (G ⧸ Subgroup.center G)` is a prime power. -/
theorem isPrimePow_card_quotient_center_of_isMulCommutative [Finite G] [IsACGroup G]
    (hnc : ¬ IsMulCommutative G) (hab : IsMulCommutative (G ⧸ Subgroup.center G)) :
    IsPrimePow (Nat.card (G ⧸ Subgroup.center G)) := by
  obtain ⟨p, hp, hEA⟩ := isElementaryAbelianPGroup_quotient_center hab
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (G ⧸ Subgroup.center G) := by
    obtain ⟨⟨x, hx⟩⟩ := (nonempty_nonCentral_iff G).mpr hnc
    exact ⟨⟨1, QuotientGroup.mk' (Subgroup.center G) x,
      fun h ↦ hx ((QuotientGroup.eq_one_iff x).mp h.symm)⟩⟩
  have hpos : 0 < _root_.Group.rank (G ⧸ Subgroup.center G) := by
    by_contra h0
    have hr0 : _root_.Group.rank (G ⧸ Subgroup.center G) = 0 := Nat.eq_zero_of_not_pos h0
    have hcard1 : Nat.card (G ⧸ Subgroup.center G) = 1 := by
      rw [hEA.card_eq_pow_rank, hr0, pow_zero]
    exact (Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial (G ⧸ Subgroup.center G)›).ne' hcard1
  exact ⟨p, _root_.Group.rank (G ⧸ Subgroup.center G), Nat.prime_iff.mp hp, hpos,
    hEA.card_eq_pow_rank.symm⟩

/-- If `G` is a finite non-abelian AC-group and `Nat.card (G ⧸ Subgroup.center G)` is not a prime
power, then `G ⧸ Subgroup.center G` is not commutative. -/
theorem not_isMulCommutative_of_not_primePow_card_quotient_center [Finite G] [IsACGroup G]
    (hnc : ¬ IsMulCommutative G)
    (hnp : ¬ IsPrimePow (Nat.card (G ⧸ Subgroup.center G))) :
    ¬ IsMulCommutative (G ⧸ Subgroup.center G) :=
  fun hab ↦ hnp (isPrimePow_card_quotient_center_of_isMulCommutative hnc hab)

/-- If `G` is a finite AC-group whose central quotient `G ⧸ Subgroup.center G` is commutative,
then `G ⧸ Subgroup.center G` is isomorphic to `Fin r → Multiplicative (ZMod p)` for some prime
`p` and `r : ℕ`. -/
theorem exists_prime_nonempty_quotient_center_mulEquiv_pi_zmod [Finite G] [IsACGroup G]
    (hab : IsMulCommutative (G ⧸ Subgroup.center G)) :
    ∃ p r : ℕ, p.Prime ∧
      Nonempty ((G ⧸ Subgroup.center G) ≃* (Fin r → Multiplicative (ZMod p))) := by
  obtain ⟨p, hp, hEA⟩ := isElementaryAbelianPGroup_quotient_center hab
  have : Fact p.Prime := ⟨hp⟩
  have := hEA.1
  obtain ⟨e⟩ := TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow hp
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hEA.2) hEA.card_eq_pow_rank
  exact ⟨p, _root_.Group.rank (G ⧸ Subgroup.center G), hp,
    ⟨e.trans (_root_.MulEquiv.funMultiplicative
      (Fin (_root_.Group.rank (G ⧸ Subgroup.center G))) (ZMod p))⟩⟩

variable (G) in
private lemma natCard_centralizers_eq_card_proper_add_one
    (hfin : Finite (centralizers G)) :
    Nat.card (centralizers G) = Nat.card { H : centralizers G // H.1 ≠ ⊤ } + 1 := by
  classical
  have : Finite { H : centralizers G // H.1 ≠ ⊤ } := Subtype.finite
  let topElem : centralizers G := ⟨⊤, top_mem_centralizers G⟩
  let e : centralizers G ≃ Unit ⊕ { H : centralizers G // H.1 ≠ ⊤ } :=
    { toFun := fun H ↦
        if h : H = topElem then Sum.inl () else Sum.inr ⟨H, fun h1 ↦ h (Subtype.ext h1)⟩
      invFun := fun
        | Sum.inl () => topElem
        | Sum.inr K => K.1
      left_inv := fun H ↦ by by_cases h : H = topElem <;> simp [h]
      right_inv := by
        rintro (⟨⟩ | ⟨K, hK⟩)
        · simp
        · have hne : K ≠ topElem := fun h ↦ hK (congrArg Subtype.val h)
          simp [hne] }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_unique, add_comm]

/-- For any AC-group `G` (finite or infinite, abelian or non-abelian) with finitely many element
centralizers, `Nat.card (centralizers G) = nonCommutingCliqueNumber G + 1`. -/
theorem natCard_centralizers_eq_nonCommutingCliqueNumber_add_one
    [IsACGroup G] (hfin : Finite (centralizers G)) :
    Nat.card (centralizers G) = nonCommutingCliqueNumber G + 1 := by
  classical
  let C_prop := { H : centralizers G // H.1 ≠ ⊤ }
  have hcard_split := natCard_centralizers_eq_card_proper_add_one G hfin
  have hle : Nat.card C_prop ≤ nonCommutingCliqueNumber G := by
    let rep : C_prop → G := fun K ↦ Classical.choose K.1.2
    have hrep : ∀ K : C_prop, Subgroup.centralizer {rep K} = K.1.1 :=
      fun K ↦ Classical.choose_spec K.1.2
    have hrep_nc : ∀ K : C_prop, rep K ∉ Subgroup.center G := fun K hz ↦
      K.2 ((hrep K).symm.trans ((centralizer_eq_top_iff_mem_center (rep K)).mpr hz))
    have hrep_inj : Function.Injective rep := fun K₁ K₂ h ↦
      Subtype.ext (Subtype.ext ((hrep K₁).symm.trans (by rw [h, hrep K₂])))
    have : Fintype C_prop := Fintype.ofFinite C_prop
    let S : Finset G := Finset.univ.image rep
    have hS_nc : ∀ x ∈ (S : Set G), x ∉ Subgroup.center G := by
      intro x hx
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨K, rfl⟩ := hx
      exact hrep_nc K
    have hS_pair : IsPairwiseNonCommuting (S : Set G) := by
      intro x hx y hy hxy hcomm
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨K₁, rfl⟩ := hx
      obtain ⟨K₂, rfl⟩ := hy
      have hK_ne : K₁ ≠ K₂ := fun h ↦ hxy (congrArg rep h)
      have hcent_eq : Subgroup.centralizer {rep K₁} = Subgroup.centralizer {rep K₂} :=
        (centralizer_eq_iff_commute (hrep_nc K₁) (hrep_nc K₂)).mpr hcomm
      exact hK_ne (Subtype.ext (Subtype.ext ((hrep K₁).symm.trans (hcent_eq.trans (hrep K₂)))))
    have hS_card : S.card = Nat.card C_prop := by
      rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Nat.card_eq_fintype_card]
    simpa [Set.ncard_coe_finset, hS_card] using
      hS_pair.ncard_le_nonCommutingCliqueNumber hfin hS_nc
  have hge : nonCommutingCliqueNumber G ≤ Nat.card C_prop := by
    obtain ⟨S, hS_nc, hS_pair, hS_card⟩ := exists_finset_isPairwiseNonCommuting_card_eq hfin
    let g : S → C_prop := fun x ↦
      ⟨⟨Subgroup.centralizer {x.1}, centralizer_mem_centralizers x.1⟩,
        (centralizer_eq_top_iff_mem_center x.1).not.mpr (hS_nc x.1 x.2)⟩
    have hg_inj : Function.Injective g := by
      intro x y hxy
      have hcent : Subgroup.centralizer {x.1} = Subgroup.centralizer {y.1} :=
        congrArg (Subtype.val ∘ Subtype.val) hxy
      have hcomm : Commute x.1 y.1 :=
        mem_centralizer_singleton_commute.mp
          (hcent ▸ mem_centralizer_singleton_commute.mpr (Commute.refl y.1))
      by_contra hne
      exact hS_pair x.2 y.2 (fun h ↦ hne (Subtype.ext h)) hcomm
    have hcard_le := Nat.card_le_card_of_injective g hg_inj
    simpa [Nat.card_coe_set_eq, Set.ncard_coe_finset, hS_card] using hcard_le
  rw [hcard_split, le_antisymm hle hge]

end PartitionAndQuotient

end IsACGroup

/-- If the central quotient `G ⧸ Subgroup.center G` is finite, then `PaperLib.Group.centralizers G`
is finite (even if `G` itself is infinite). -/
theorem finite_centralizers_of_finite_quotient_center
    {G : Type*} [Group G] [Finite (G ⧸ Subgroup.center G)] :
    Finite (centralizers G) := by
  have hlift : ∀ x y : G,
      (QuotientGroup.leftRel (Subgroup.center G)).r x y →
        Subgroup.centralizer {x} = Subgroup.centralizer {y} := by
    intro x y hxy
    have hz : x⁻¹ * y ∈ Subgroup.center G := (QuotientGroup.leftRel_apply).mp hxy
    have hy_eq : x * (x⁻¹ * y) = y := by group
    ext g
    simp only [Subgroup.mem_centralizer_singleton_iff]
    have hzg : (x⁻¹ * y) * g = g * (x⁻¹ * y) := (Subgroup.mem_center_iff.mp hz g).symm
    refine ⟨fun hxg ↦ ?_, fun hyg ↦ mul_right_cancel (b := x⁻¹ * y) ?_⟩
    · calc
        g * y = g * (x * (x⁻¹ * y)) := by rw [hy_eq]
        _ = (g * x) * (x⁻¹ * y) := by rw [← mul_assoc]
        _ = (x * g) * (x⁻¹ * y) := by rw [hxg]
        _ = x * (g * (x⁻¹ * y)) := by rw [mul_assoc]
        _ = x * ((x⁻¹ * y) * g) := by rw [hzg]
        _ = (x * (x⁻¹ * y)) * g := by rw [← mul_assoc]
        _ = y * g := by rw [hy_eq]
    · calc
        (g * x) * (x⁻¹ * y) = g * (x * (x⁻¹ * y)) := by rw [mul_assoc]
        _ = (x * (x⁻¹ * y)) * g := by rw [hy_eq]; exact hyg
        _ = x * ((x⁻¹ * y) * g) := by rw [mul_assoc]
        _ = x * (g * (x⁻¹ * y)) := by rw [hzg]
        _ = (x * g) * (x⁻¹ * y) := by rw [← mul_assoc]
  let f : (G ⧸ Subgroup.center G) → Subgroup G :=
    Quotient.lift (fun x : G ↦ Subgroup.centralizer {x}) hlift
  have hrange : centralizers G = Set.range f := by
    ext H
    simp only [mem_centralizers_iff, Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨QuotientGroup.mk x, hx⟩, fun ⟨q, hq⟩ ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨x, hq⟩⟩
  rw [hrange]
  exact Set.finite_range f

/-- Any group `G` (finite or infinite, abelian or non-abelian) with finitely many element
centralizers satisfies `Nat.card (centralizers G) = nonCommutingCliqueNumber G + 1` if and only if
`G` is an AC-group. -/
theorem natCard_centralizers_eq_nonCommutingCliqueNumber_add_one_iff
    {G : Type*} [Group G] (hfin : Finite (centralizers G)) :
    Nat.card (centralizers G) = nonCommutingCliqueNumber G + 1 ↔ IsACGroup G := by
  refine ⟨fun heq ↦ ?_, fun _ ↦
    IsACGroup.natCard_centralizers_eq_nonCommutingCliqueNumber_add_one hfin⟩
  classical
  let C_prop := { H : centralizers G // H.1 ≠ ⊤ }
  have : Finite C_prop := Subtype.finite
  have : Fintype C_prop := Fintype.ofFinite C_prop
  have hC_card : Nat.card C_prop = nonCommutingCliqueNumber G := by
    have hsplit : Nat.card (centralizers G) = Nat.card C_prop + 1 :=
      IsACGroup.natCard_centralizers_eq_card_proper_add_one G hfin
    omega
  obtain ⟨S, hS_nc, hS_pair, hS_card⟩ := exists_finset_isPairwiseNonCommuting_card_eq hfin
  let g : S → C_prop := fun x ↦
    ⟨⟨Subgroup.centralizer {x.1}, centralizer_mem_centralizers x.1⟩,
      (centralizer_eq_top_iff_mem_center x.1).not.mpr (hS_nc x.1 x.2)⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hcent : Subgroup.centralizer {x.1} = Subgroup.centralizer {y.1} :=
      congrArg (Subtype.val ∘ Subtype.val) hxy
    have hcomm : Commute x.1 y.1 :=
      mem_centralizer_singleton_commute.mp
        (hcent ▸ mem_centralizer_singleton_commute.mpr (Commute.refl y.1))
    by_contra hne
    exact hS_pair x.2 y.2 (fun h ↦ hne (Subtype.ext h)) hcomm
  have hg_surj : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by
      rw [Fintype.card_coe, hS_card, ← hC_card, Nat.card_eq_fintype_card]⟩).2
  refine ⟨fun x hx ↦ ⟨⟨fun ⟨y, hy⟩ ⟨z, hz⟩ ↦ Subtype.ext ?_⟩⟩⟩
  change y * z = z * y
  by_cases hyC : y ∈ Subgroup.center G
  · exact (Subgroup.mem_center_iff.mp hyC z).symm
  · obtain ⟨x', hx'⟩ := hg_surj ⟨⟨Subgroup.centralizer {x}, centralizer_mem_centralizers x⟩,
      (centralizer_eq_top_iff_mem_center x).not.mpr hx⟩
    obtain ⟨y', hy'⟩ := hg_surj ⟨⟨Subgroup.centralizer {y}, centralizer_mem_centralizers y⟩,
      (centralizer_eq_top_iff_mem_center y).not.mpr hyC⟩
    have hx'_eq : Subgroup.centralizer {x'.1} = Subgroup.centralizer {x} :=
      congrArg (Subtype.val ∘ Subtype.val) hx'
    have hy'_eq : Subgroup.centralizer {y'.1} = Subgroup.centralizer {y} :=
      congrArg (Subtype.val ∘ Subtype.val) hy'
    have hcomm_x'y : Commute x'.1 y := mem_centralizer_singleton_commute.mp (hx'_eq.symm ▸ hy)
    have hcomm_x'y' : Commute x'.1 y'.1 :=
      (mem_centralizer_singleton_commute.mp
        (hy'_eq.symm ▸ mem_centralizer_singleton_commute.mpr hcomm_x'y.symm)).symm
    have hxy'_eq : x'.1 = y'.1 := by
      by_contra hne
      exact hS_pair x'.2 y'.2 hne hcomm_x'y'
    have hz_in_y : z ∈ Subgroup.centralizer {y} := by
      rw [← hy'_eq, ← hxy'_eq, hx'_eq]
      exact hz
    exact (mem_centralizer_singleton_commute.mp hz_in_y).eq

/-! ### 4. Intended-Domain Witnesses -/

section Witnesses

private lemma natCard_centralizers_eq_of_decidable {G : Type*} [Group G] {n : ℕ}
    (rep : Fin n → G)
    (hsurj : ∀ x : G, ∃ i : Fin n, ∀ g : G, g * rep i = rep i * g ↔ g * x = x * g)
    (hinj : ∀ i j : Fin n, i ≠ j →
      ¬ (∀ g : G, g * rep i = rep i * g ↔ g * rep j = rep j * g)) :
    Nat.card (centralizers G) = n := by
  have hsurj' : ∀ x : G, ∃ i : Fin n, Subgroup.centralizer {rep i} = Subgroup.centralizer {x} :=
    fun x ↦ let ⟨i, hi⟩ := hsurj x; ⟨i, Subgroup.ext fun g ↦ by
      simpa [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq] using hi g⟩
  have hinj' : Function.Injective (fun i : Fin n ↦ Subgroup.centralizer {rep i}) := by
    intro i j hij
    by_contra hne
    exact hinj i j hne fun g ↦ by
      simpa [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq] using SetLike.ext_iff.mp hij g
  let e : Fin n ≃ centralizers G :=
    { toFun := fun i ↦ ⟨Subgroup.centralizer {rep i}, centralizer_mem_centralizers (rep i)⟩
      invFun := fun H ↦ Classical.choose (hsurj' (Classical.choose H.2))
      left_inv := fun i ↦ hinj' (
        (Classical.choose_spec
          (hsurj' (Classical.choose (centralizer_mem_centralizers (rep i))))).trans
          (Classical.choose_spec (centralizer_mem_centralizers (rep i))))
      right_inv := fun H ↦ Subtype.ext (
        (Classical.choose_spec (hsurj' (Classical.choose H.2))).trans (Classical.choose_spec H.2)) }
  rw [← Nat.card_congr e, Nat.card_fin]

/-! #### Witness 0: Abelian boundary case `Unit` -/

/-- The trivial group `Unit` has non-commuting clique number `0`, illustrating the abelian boundary
case `Nat.card (centralizers Unit) = 1 = 0 + 1`. -/
theorem nonCommutingCliqueNumber_unit : nonCommutingCliqueNumber Unit = 0 :=
  nonCommutingCliqueNumber_eq_zero_of_isMulCommutative Unit

/-! #### Witness 1: Symmetric group `Equiv.Perm (Fin 3)` (`S_3`) -/

private def permFinThreeRep : Fin 5 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => c[(0 : Fin 3), 1, 2]
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 2
  | 4 => Equiv.swap 1 2

/-- The symmetric group `Equiv.Perm (Fin 3)` (`S_3`) has exactly `5` element centralizers. -/
theorem natCard_centralizers_perm_fin_three :
    Nat.card (centralizers (Equiv.Perm (Fin 3))) = 5 :=
  natCard_centralizers_eq_of_decidable permFinThreeRep (by decide) (by decide)

/-- The symmetric group `Equiv.Perm (Fin 3)` (`S_3`) is a primitive `5`-centralizer group. -/
theorem isPrimitiveNCentralizer_perm_fin_three :
    IsPrimitiveNCentralizer (Equiv.Perm (Fin 3)) 5 := by
  refine ⟨by decide, natCard_centralizers_perm_fin_three, ?_⟩
  have hcenter : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
    ext σ
    rw [Subgroup.mem_center_iff, Subgroup.mem_bot]
    refine ⟨fun hσ ↦ ?_, fun h x ↦ by simp [h]⟩
    have h1 : Equiv.swap (0 : Fin 3) 1 * σ = σ * Equiv.swap 0 1 := hσ _
    have h2 : Equiv.swap (1 : Fin 3) 2 * σ = σ * Equiv.swap 1 2 := hσ _
    revert σ
    decide
  let e : (Equiv.Perm (Fin 3) ⧸ Subgroup.center (Equiv.Perm (Fin 3))) ≃* Equiv.Perm (Fin 3) :=
    (QuotientGroup.quotientMulEquivOfEq hcenter).trans
      (QuotientGroup.quotientBot (G := Equiv.Perm (Fin 3)))
  rw [MulEquiv.natCard_centralizers_eq e, natCard_centralizers_perm_fin_three]

/-- The non-commuting clique number of `Equiv.Perm (Fin 3)` (`S_3`) is `4`. -/
theorem nonCommutingCliqueNumber_perm_fin_three :
    nonCommutingCliqueNumber (Equiv.Perm (Fin 3)) = 4 := by
  have : IsACGroup (Equiv.Perm (Fin 3)) := isACGroup_perm_fin_three
  have h5 := IsACGroup.natCard_centralizers_eq_nonCommutingCliqueNumber_add_one
    (G := Equiv.Perm (Fin 3)) inferInstance
  rw [natCard_centralizers_perm_fin_three] at h5
  omega

/-! #### Witness 2: Dihedral group `DihedralGroup 4` (`D_8`) -/

private def dihedralFourRep : Fin 4 → DihedralGroup 4
  | 0 => DihedralGroup.r 0
  | 1 => DihedralGroup.r 1
  | 2 => DihedralGroup.sr 0
  | 3 => DihedralGroup.sr 1

/-- The dihedral group `DihedralGroup 4` (`D_8`) has exactly `4` element centralizers. -/
theorem natCard_centralizers_dihedralGroup_four :
    Nat.card (centralizers (DihedralGroup 4)) = 4 :=
  natCard_centralizers_eq_of_decidable dihedralFourRep (by decide) (by decide)

/-- The non-commuting clique number of `DihedralGroup 4` (`D_8`) is `3`. -/
theorem nonCommutingCliqueNumber_dihedralGroup_four :
    nonCommutingCliqueNumber (DihedralGroup 4) = 3 := by
  have : IsACGroup (DihedralGroup 4) := isACGroup_dihedralGroup_four
  have h4 := IsACGroup.natCard_centralizers_eq_nonCommutingCliqueNumber_add_one
    (G := DihedralGroup 4) inferInstance
  rw [natCard_centralizers_dihedralGroup_four] at h4
  omega

/-- The dihedral group `DihedralGroup 4` (`D_8`) is not a primitive `n`-centralizer group for
any `n : ℕ`, because its central quotient `D_8 ⧸ Z(D_8)` is abelian and therefore has only `1`
element centralizer. -/
theorem not_isPrimitiveNCentralizer_dihedralGroup_four (n : ℕ) :
    ¬ IsPrimitiveNCentralizer (DihedralGroup 4) n := by
  have hab : IsMulCommutative (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_center_iff]
    have hdec : ∀ u v z : DihedralGroup 4,
        z * ((u * v)⁻¹ * (v * u)) = ((u * v)⁻¹ * (v * u)) * z := by
      decide
    exact hdec x y
  have h1 : Nat.card (centralizers (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4))) = 1 :=
    (natCard_centralizers_eq_one_iff _).mpr hab
  rintro ⟨_, hG, hQ⟩
  rw [natCard_centralizers_dihedralGroup_four] at hG
  rw [h1] at hQ
  omega

/-! #### Witness 3: Infinite AC-group `Multiplicative ℤ × DihedralGroup 4` (`ℤ × D_8`) -/

private lemma centralizer_prod_multiplicative_int
    (z : Multiplicative ℤ) (g : DihedralGroup 4) :
    Subgroup.centralizer {(z, g)} =
      (⊤ : Subgroup (Multiplicative ℤ)).prod (Subgroup.centralizer {g}) := by
  ext ⟨w, h⟩
  simp only [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_prod, Subgroup.mem_top,
    true_and, commute_iff_eq, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul]
  exact and_iff_right (mul_comm w z)

/-- The infinite group `Multiplicative ℤ × DihedralGroup 4` is an AC-group. -/
theorem isACGroup_multiplicative_int_prod_dihedralGroup_four :
    IsACGroup (Multiplicative ℤ × DihedralGroup 4) := by
  refine ⟨fun ⟨z, g⟩ hg ↦ ?_⟩
  have hg_nc : g ∉ Subgroup.center (DihedralGroup 4) := by
    intro hgc
    apply hg
    rw [Subgroup.mem_center_iff]
    rintro ⟨w, h⟩
    ext
    · exact mul_comm w z
    · exact Subgroup.mem_center_iff.mp hgc h
  have hAC_D8 := isACGroup_dihedralGroup_four.centralizer_isMulCommutative g hg_nc
  rw [centralizer_prod_multiplicative_int]
  refine ⟨⟨fun a b ↦ Subtype.ext (Prod.ext ?_ ?_)⟩⟩
  · exact mul_comm a.1.1 b.1.1
  · exact congrArg Subtype.val (hAC_D8.is_comm.comm ⟨a.1.2, a.2.2⟩ ⟨b.1.2, b.2.2⟩)

private lemma map_snd_prod_top {A B : Type*} [Group A] [Group B] (H : Subgroup B) :
    ((⊤ : Subgroup A).prod H).map (MonoidHom.snd A B) = H := by
  ext b
  simp only [Subgroup.mem_map, Subgroup.mem_prod, Subgroup.mem_top, true_and,
    MonoidHom.coe_snd, Prod.exists, exists_const]
  exact exists_eq_right

/-- The infinite AC-group `Multiplicative ℤ × DihedralGroup 4` has exactly `4` element
centralizers. -/
theorem natCard_centralizers_multiplicative_int_prod_dihedralGroup_four :
    Nat.card (centralizers (Multiplicative ℤ × DihedralGroup 4)) = 4 := by
  let e : centralizers (Multiplicative ℤ × DihedralGroup 4) ≃ centralizers (DihedralGroup 4) :=
    { toFun := fun K ↦ ⟨K.1.map (MonoidHom.snd (Multiplicative ℤ) (DihedralGroup 4)), by
        obtain ⟨⟨z, g⟩, hK⟩ := K.2
        have hK' : K.1 = Subgroup.centralizer {(z, g)} := hK.symm
        refine ⟨g, Eq.symm ?_⟩
        rw [hK', centralizer_prod_multiplicative_int, map_snd_prod_top]⟩
      invFun := fun L ↦ ⟨(⊤ : Subgroup (Multiplicative ℤ)).prod L.1, by
        obtain ⟨g, hL⟩ := L.2
        have hL' : L.1 = Subgroup.centralizer {g} := hL.symm
        refine ⟨(1, g), ?_⟩
        dsimp only
        rw [hL', centralizer_prod_multiplicative_int]⟩
      left_inv := fun K ↦ Subtype.ext (by
        dsimp only
        obtain ⟨⟨z, g⟩, hK⟩ := K.2
        have hK' : K.1 = Subgroup.centralizer {(z, g)} := hK.symm
        rw [hK', centralizer_prod_multiplicative_int, map_snd_prod_top])
      right_inv := fun L ↦ Subtype.ext (by
        dsimp only
        exact map_snd_prod_top L.1) }
  rw [Nat.card_congr e, natCard_centralizers_dihedralGroup_four]

/-- The direct product `Multiplicative ℤ × DihedralGroup 4` is infinite and has non-commuting
clique number `3`. -/
theorem nonCommutingCliqueNumber_multiplicative_int_prod_dihedralGroup_four :
    Infinite (Multiplicative ℤ × DihedralGroup 4) ∧
      nonCommutingCliqueNumber (Multiplicative ℤ × DihedralGroup 4) = 3 := by
  refine ⟨inferInstance, ?_⟩
  have : IsACGroup (Multiplicative ℤ × DihedralGroup 4) :=
    isACGroup_multiplicative_int_prod_dihedralGroup_four
  have hfin : Finite (centralizers (Multiplicative ℤ × DihedralGroup 4)) :=
    Nat.finite_of_card_ne_zero (by
      rw [natCard_centralizers_multiplicative_int_prod_dihedralGroup_four]
      decide)
  have h4 := IsACGroup.natCard_centralizers_eq_nonCommutingCliqueNumber_add_one hfin
  rw [natCard_centralizers_multiplicative_int_prod_dihedralGroup_four] at h4
  omega

end Witnesses

end Group

end PaperLib
