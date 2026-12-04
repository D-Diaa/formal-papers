module

public import PaperLib.Algebra.Group.MonoidIdeal.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Order.WellFounded

/-!
# Noetherian and Laskerian Pointed Commutative Monoids

This module develops Noetherianity and primary decomposition in pointed commutative monoids
(`[CommMonoidWithZero M]`):

- `PaperLib.MonoidIdeal.IsNoetherian`: ascending chain condition (`WellFounded ((· > ·))` on
  `MonoidIdeal M`), equivalent to every nonempty set of ideals having a maximal element.
- `PaperLib.MonoidIdeal.PrimaryDecomposition`: finite family `Fin n → MonoidIdeal M` of primary
  ideals whose infimum equals `I`, with `PrimaryDecomposition.IsMinimal` (irredundancy: no
  component contains the intersection of the others).
- `PaperLib.MonoidIdeal.IsLaskerian`: every ideal of `M` admits a primary decomposition.

## Main definitions

- `PaperLib.MonoidIdeal.IsNoetherian`, `PaperLib.MonoidIdeal.PrimaryDecomposition`,
  `PaperLib.MonoidIdeal.PrimaryDecomposition.IsMinimal`, `PaperLib.MonoidIdeal.IsLaskerian`.

## Main results

- `PaperLib.MonoidIdeal.isNoetherian_iff_forall_exists_maximal`,
  `PaperLib.MonoidIdeal.IsNoetherian.exists_finset_isIrreducible_sInf_eq`,
  `PaperLib.MonoidIdeal.IsNoetherian.isPrimary_of_isProper_of_isIrreducible`,
  `PaperLib.MonoidIdeal.IsNoetherian.exists_finset_isIrreducible_isPrimary_sInf_eq`,
  `PaperLib.MonoidIdeal.IsNoetherian.isLaskerian`,
  `PaperLib.MonoidIdeal.IsLaskerian.isPrimary_of_isProper_of_isIrreducible`,
  `PaperLib.MonoidIdeal.PrimaryDecomposition.IsMinimal.components_unique_of_isIrreducible`,
  `PaperLib.MonoidIdeal.PrimaryDecomposition.IsMinimal.components_unique`.

## References

* [F. Halter-Koch, *Ideal Systems: An Introduction to Multiplicative Ideal
  Theory*][halter_koch_1998] (1998), Marcel Dekker.
* [D. D. Anderson and E. W. Johnson, *Dilworth's principal elements*][anderson_johnson_1996]
  (1996), Algebra Universalis, doi:10.1007/bf01236764.
* [P. A. Grillet, *Commutative Semigroups*][grillet_2001] (2001), Kluwer Academic Publishers,
  doi:10.1007/978-1-4757-3389-1.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah_macdonald_1969]
  (1969), Addison-Wesley.
* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*][eisenbud_1995]
  (1995), Springer, doi:10.1007/978-1-4612-5350-1.
-/

public section

namespace PaperLib.MonoidIdeal

/-- A pointed commutative monoid `M` is *Noetherian* if its lattice of ideals satisfies the
ascending chain condition (`WellFounded ((· > ·))` on `MonoidIdeal M`). -/
def IsNoetherian (M : Type*) [CommMonoidWithZero M] : Prop :=
  WellFounded ((· > ·) : MonoidIdeal M → MonoidIdeal M → Prop)

lemma isNoetherian_def (M : Type*) [CommMonoidWithZero M] :
    IsNoetherian M = WellFounded ((· > ·) : MonoidIdeal M → MonoidIdeal M → Prop) := by rfl

section NoetherianAndLaskerian

variable {M : Type*} [CommMonoidWithZero M]

@[grind =]
lemma isNoetherian_iff :
    IsNoetherian M ↔ WellFounded ((· > ·) : MonoidIdeal M → MonoidIdeal M → Prop) := by rfl

/-- Characterization of Noetherianity via maximal elements of nonempty families of ideals. -/
lemma isNoetherian_iff_forall_exists_maximal :
    IsNoetherian M ↔
      ∀ S : Set (MonoidIdeal M), S.Nonempty → ∃ I ∈ S, ∀ J ∈ S, I ≤ J → I = J := by
  rw [isNoetherian_iff, WellFounded.wellFounded_iff_has_min]
  constructor
  · intro h S hne
    obtain ⟨I, hIS, hI⟩ := h S hne
    refine ⟨I, hIS, fun J hJS hIJ ↦ ?_⟩
    by_contra hne_eq
    exact hI J hJS (lt_of_le_of_ne hIJ hne_eq)
  · intro h S hne
    obtain ⟨I, hIS, hI⟩ := h S hne
    exact ⟨I, hIS, fun J hJS hlt ↦ hlt.ne (hI J hJS hlt.le)⟩

/-- Every ascending chain `f : ℕ → MonoidIdeal M` in a Noetherian monoid stabilizes. -/
lemma IsNoetherian.monotone_stabilizes (hM : IsNoetherian M) (f : ℕ → MonoidIdeal M)
    (hf : Monotone f) : ∃ n : ℕ, ∀ m : ℕ, n ≤ m → f n = f m := by
  obtain ⟨I, ⟨n, rfl⟩, hmax⟩ :=
    isNoetherian_iff_forall_exists_maximal.mp hM (Set.range f) ⟨f 0, 0, rfl⟩
  exact ⟨n, fun m hm ↦ hmax (f m) ⟨m, rfl⟩ (hf hm)⟩

/-- Every ideal of a Noetherian pointed commutative monoid is a finite intersection of irreducible
ideals. -/
theorem IsNoetherian.exists_finset_isIrreducible_sInf_eq (hM : IsNoetherian M)
    (I : MonoidIdeal M) :
    ∃ s : Finset (MonoidIdeal M),
      (∀ J ∈ s, J.IsIrreducible) ∧ sInf (s : Set (MonoidIdeal M)) = I := by
  let S : Set (MonoidIdeal M) :=
    {K : MonoidIdeal M | ¬ ∃ s : Finset (MonoidIdeal M),
      (∀ J ∈ s, J.IsIrreducible) ∧ sInf (s : Set (MonoidIdeal M)) = K}
  by_contra hnot
  have hS : S.Nonempty := ⟨I, hnot⟩
  obtain ⟨K, hKS, hKmax⟩ := isNoetherian_iff_forall_exists_maximal.mp hM S hS
  by_cases hKirr : K.IsIrreducible
  · refine hKS ⟨{K}, fun J hJ ↦ ?_, by simp⟩
    rw [Finset.mem_singleton.mp hJ]
    exact hKirr
  · have hnot' : ∃ A B : MonoidIdeal M, A ⊓ B = K ∧ K < A ∧ K < B := by
      rw [isIrreducible_iff] at hKirr
      push Not at hKirr
      obtain ⟨A, B, hAB, hKA, hKB⟩ := hKirr
      have hleA : K ≤ A := hAB ▸ inf_le_left
      have hleB : K ≤ B := hAB ▸ inf_le_right
      exact ⟨A, B, hAB, lt_of_le_of_ne hleA hKA, lt_of_le_of_ne hleB hKB⟩
    obtain ⟨A, B, hAB, hKA, hKB⟩ := hnot'
    have hA_notin : A ∉ S := fun hAS ↦ hKA.ne (hKmax A hAS hKA.le)
    have hB_notin : B ∉ S := fun hBS ↦ hKB.ne (hKmax B hBS hKB.le)
    rw [Set.mem_ofPred_eq, not_not] at hA_notin hB_notin
    obtain ⟨sA, hsA_irr, hsA_eq⟩ := hA_notin
    obtain ⟨sB, hsB_irr, hsB_eq⟩ := hB_notin
    classical
    refine hKS ⟨sA ∪ sB, fun J hJ ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hJ with h | h
      · exact hsA_irr J h
      · exact hsB_irr J h
    · simp only [Finset.coe_union, sInf_union, hsA_eq, hsB_eq, hAB]

/-- Every proper irreducible ideal of a Noetherian pointed commutative monoid is primary. -/
theorem IsNoetherian.isPrimary_of_isProper_of_isIrreducible (hM : IsNoetherian M)
    {I : MonoidIdeal M} (hproper : I.IsProper) (hirr : I.IsIrreducible) : I.IsPrimary := by
  refine ⟨hproper, fun x y hxy ↦ ?_⟩
  by_cases hx : x ∈ I
  · exact Or.inl hx
  · right
    let f : ℕ → MonoidIdeal M := fun n ↦ I.colon {y ^ (n + 1)}
    have hf_mono : Monotone f := by
      intro m n hmn a ha
      change a ∈ I.colon {y ^ (n + 1)}
      change a ∈ I.colon {y ^ (m + 1)} at ha
      rw [mem_colon_singleton] at ha ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have heq : a * y ^ (m + d + 1) = (a * y ^ (m + 1)) * y ^ d := by
        rw [show m + d + 1 = m + 1 + d by omega, pow_add, mul_assoc]
      exact heq ▸ I.mul_mem_right ha (y ^ d)
    obtain ⟨k, hk⟩ := hM.monotone_stabilizes f hf_mono
    refine ⟨k + 1, Nat.succ_pos k, ?_⟩
    have hmeet : (I ⊔ span {x}) ⊓ (I ⊔ span {y ^ (k + 1)}) ≤ I := by
      rintro m ⟨hm₁, hm₂⟩
      rcases mem_sup.mp hm₁ with hmI | hm_x
      · exact hmI
      · rcases mem_sup.mp hm₂ with hmI | hm_y
        · exact hmI
        · obtain ⟨a, ha⟩ := mem_span_singleton.mp hm_y
          obtain ⟨b, hb⟩ := mem_span_singleton.mp hm_x
          have hmy_mem : a * y ^ (k + 2) ∈ I := by
            have heq : a * y ^ (k + 2) = m * y := by
              rw [← ha, show k + 2 = (k + 1) + 1 by omega, pow_succ]
              ac_rfl
            have hmy : m * y = (x * y) * b := by
              rw [← hb]
              ac_rfl
            rw [heq, hmy]
            exact I.mul_mem_right hxy b
          have ha_col : a ∈ f (k + 1) := mem_colon_singleton.mpr hmy_mem
          have ha_col_k : a ∈ f k := (hk (k + 1) (Nat.le_succ k)) ▸ ha_col
          have hm_mem : y ^ (k + 1) * a ∈ I := by
            rw [mul_comm]
            exact mem_colon_singleton.mp ha_col_k
          exact ha ▸ hm_mem
    rcases (isIrreducible_iff_isStronglyIrreducible.mp hirr) _ _ hmeet with hIx | hIy
    · exact absurd (hIx (mem_sup.mpr (Or.inr (mem_span_singleton_self x)))) hx
    · exact hIy (mem_sup.mpr (Or.inr (mem_span_singleton_self _)))

/-- Every ideal of a Noetherian pointed commutative monoid is a finite intersection of irreducible
primary ideals (an empty intersection when `I = ⊤`). -/
theorem IsNoetherian.exists_finset_isIrreducible_isPrimary_sInf_eq (hM : IsNoetherian M)
    (I : MonoidIdeal M) :
    ∃ s : Finset (MonoidIdeal M),
      (∀ J ∈ s, J.IsIrreducible ∧ J.IsPrimary) ∧ sInf (s : Set (MonoidIdeal M)) = I := by
  obtain ⟨s, hs_irr, hs_eq⟩ := hM.exists_finset_isIrreducible_sInf_eq I
  classical
  let s' := s.filter IsProper
  refine ⟨s', fun J hJ ↦ ?_, ?_⟩
  · obtain ⟨hJs, hJp⟩ := Finset.mem_filter.mp hJ
    exact ⟨hs_irr J hJs, hM.isPrimary_of_isProper_of_isIrreducible hJp (hs_irr J hJs)⟩
  · refine le_antisymm ?_ (le_sInf fun J hJ ↦ hs_eq ▸ sInf_le (Finset.mem_filter.mp hJ).1)
    intro x hx
    rw [← hs_eq]
    refine mem_sInf.mpr fun J hJ ↦ ?_
    by_cases hJp : J.IsProper
    · exact mem_sInf.mp hx J (Finset.mem_filter.mpr ⟨hJ, hJp⟩)
    · rw [isProper_iff, not_not] at hJp
      rw [hJp]
      exact mem_top

/-- A finite primary decomposition of an ideal `I : MonoidIdeal M`. -/
structure PrimaryDecomposition (I : MonoidIdeal M) where
  /-- Number of primary components (`0` when `I = ⊤`). -/
  length : ℕ
  /-- The indexed family of primary ideals. -/
  components : Fin length → MonoidIdeal M
  /-- Every component is primary. -/
  isPrimary : ∀ i : Fin length, (components i).IsPrimary
  /-- The infimum of the components equals `I`. -/
  iInf_eq : (⨅ i : Fin length, components i) = I

/-- A primary decomposition is *minimal* (irredundant) if no component contains the infimum of the
remaining components. Unlike Atiyah–Macdonald's convention for rings, pairwise distinctness of the
component radicals is not assumed here. -/
def PrimaryDecomposition.IsMinimal {I : MonoidIdeal M} (d : PrimaryDecomposition I) : Prop :=
  ∀ j : Fin d.length, ¬ (⨅ i : {i : Fin d.length // i ≠ j}, d.components i.1) ≤ d.components j

lemma PrimaryDecomposition.isMinimal_def {I : MonoidIdeal M} (d : PrimaryDecomposition I) :
    d.IsMinimal =
      (∀ j : Fin d.length,
        ¬ (⨅ i : {i : Fin d.length // i ≠ j}, d.components i.1) ≤ d.components j) := by rfl

lemma PrimaryDecomposition.isMinimal_iff {I : MonoidIdeal M} {d : PrimaryDecomposition I} :
    d.IsMinimal ↔
      ∀ j : Fin d.length,
        ¬ (⨅ i : {i : Fin d.length // i ≠ j}, d.components i.1) ≤ d.components j := by rfl

lemma PrimaryDecomposition.IsMinimal.injective {I : MonoidIdeal M} {d : PrimaryDecomposition I}
    (hd : d.IsMinimal) : Function.Injective d.components := by
  intro i j hij
  by_contra hne
  apply hd j
  exact (iInf_le _ ⟨i, hne⟩).trans (le_of_eq hij)

private lemma PrimaryDecomposition.le_component
    {I : MonoidIdeal M} (d : PrimaryDecomposition I) (i : Fin d.length) :
    I ≤ d.components i := by
  calc I = ⨅ j : Fin d.length, d.components j := d.iInf_eq.symm
    _ ≤ d.components i := iInf_le d.components i

private lemma exists_le_of_iInf_le_isIrreducible
    {L : MonoidIdeal M} (hL : L.IsIrreducible) :
    ∀ (n : ℕ) (f : Fin n → MonoidIdeal M), 0 < n → (⨅ i, f i) ≤ L → ∃ i, f i ≤ L := by
  intro n
  induction n with
  | zero => intro _ hn _; exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    intro f _ hle
    rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hkpos
    · subst hk0
      refine ⟨0, fun x hx ↦ hle (mem_iInf.mpr fun i ↦ ?_)⟩
      have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
      exact hi0 ▸ hx
    · let A := ⨅ i : Fin k, f i.castSucc
      let B := f (Fin.last k)
      have hAB : A ⊓ B ≤ L := by
        intro x ⟨hxA, hxB⟩
        refine hle (mem_iInf.mpr fun i ↦ ?_)
        refine Fin.lastCases ?_ ?_ i
        · exact hxB
        · intro j
          exact mem_iInf.mp hxA j
      rcases (isIrreducible_iff_isStronglyIrreducible.mp hL) A B hAB with hA | hB
      · obtain ⟨j, hj⟩ := ih (fun j ↦ f j.castSucc) hkpos hA
        exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last k, hB⟩

end NoetherianAndLaskerian

/-- A pointed commutative monoid `M` is *Laskerian* if every ideal admits a finite primary
decomposition. -/
def IsLaskerian (M : Type*) [CommMonoidWithZero M] : Prop :=
  ∀ I : MonoidIdeal M, Nonempty (PrimaryDecomposition I)

lemma isLaskerian_def (M : Type*) [CommMonoidWithZero M] :
    IsLaskerian M = (∀ I : MonoidIdeal M, Nonempty (PrimaryDecomposition I)) := by rfl

lemma isLaskerian_iff {M : Type*} [CommMonoidWithZero M] :
    IsLaskerian M ↔ ∀ I : MonoidIdeal M, Nonempty (PrimaryDecomposition I) := by rfl

section NoetherianAndLaskerian

variable {M : Type*} [CommMonoidWithZero M]

/-- Every Noetherian pointed commutative monoid is Laskerian. -/
theorem IsNoetherian.isLaskerian (hM : IsNoetherian M) : IsLaskerian M := by
  classical
  intro I
  obtain ⟨s, hs, hs_eq⟩ := hM.exists_finset_isIrreducible_isPrimary_sInf_eq I
  let e := s.equivFin
  refine ⟨⟨s.card, fun i ↦ (e.symm i).1, fun i ↦ (hs _ (e.symm i).2).2, ?_⟩⟩
  rw [← hs_eq]
  refine le_antisymm (le_sInf fun J hJ ↦ ?_) (le_iInf fun i ↦ sInf_le (e.symm i).2)
  exact iInf_le_of_le (e ⟨J, hJ⟩) (le_of_eq (congrArg Subtype.val (e.symm_apply_apply ⟨J, hJ⟩)))

/-- In a Laskerian pointed commutative monoid, every proper irreducible ideal is primary. -/
theorem IsLaskerian.isPrimary_of_isProper_of_isIrreducible (hM : IsLaskerian M)
    {I : MonoidIdeal M} (hproper : I.IsProper) (hirr : I.IsIrreducible) : I.IsPrimary := by
  obtain ⟨d⟩ := hM I
  have hpos : 0 < d.length := by
    by_contra h0
    have htop : (⨅ i : Fin d.length, d.components i) = ⊤ :=
      top_unique fun x _ ↦ mem_iInf.mpr fun i ↦ absurd i.2 (by omega)
    rw [d.iInf_eq] at htop
    exact hproper htop
  obtain ⟨j, hj⟩ := exists_le_of_iInf_le_isIrreducible hirr d.length d.components hpos
    (le_of_eq d.iInf_eq)
  have heq : d.components j = I := le_antisymm hj (d.le_component j)
  exact heq ▸ d.isPrimary j

/-- Uniqueness of minimal primary decompositions: if every primary ideal of `M` is irreducible,
then any two minimal primary decompositions of an ideal `I` have the same length and equal
components up to permutation. -/
theorem PrimaryDecomposition.IsMinimal.components_unique
    (hirr : ∀ Q : MonoidIdeal M, Q.IsPrimary → Q.IsIrreducible)
    {I : MonoidIdeal M} {d₁ d₂ : PrimaryDecomposition I}
    (hd₁ : d₁.IsMinimal) (hd₂ : d₂.IsMinimal) :
    ∃ e : Fin d₁.length ≃ Fin d₂.length,
      ∀ i : Fin d₁.length, d₂.components (e i) = d₁.components i := by
  classical
  have hmap₁ : ∀ i : Fin d₁.length, ∃ j : Fin d₂.length, d₂.components j ≤ d₁.components i := by
    intro i
    have hpos : 0 < d₂.length := by
      by_contra h0
      have htop : I = ⊤ := by
        rw [← d₂.iInf_eq]
        exact top_unique fun x _ ↦ mem_iInf.mpr fun j ↦ absurd j.2 (by omega)
      have hle : ⊤ ≤ d₁.components i := htop.symm.le.trans (d₁.le_component i)
      exact (d₁.isPrimary i).1 (top_unique hle)
    have hle_d₁ : (⨅ j : Fin d₂.length, d₂.components j) ≤ d₁.components i :=
      d₂.iInf_eq.le.trans (d₁.le_component i)
    exact exists_le_of_iInf_le_isIrreducible (hirr _ (d₁.isPrimary i)) d₂.length d₂.components
      hpos hle_d₁
  have hmap₂ : ∀ j : Fin d₂.length, ∃ i : Fin d₁.length, d₁.components i ≤ d₂.components j := by
    intro j
    have hpos : 0 < d₁.length := by
      by_contra h0
      have htop : I = ⊤ := by
        rw [← d₁.iInf_eq]
        exact top_unique fun x _ ↦ mem_iInf.mpr fun i ↦ absurd i.2 (by omega)
      have hle : ⊤ ≤ d₂.components j := htop.symm.le.trans (d₂.le_component j)
      exact (d₂.isPrimary j).1 (top_unique hle)
    have hle_d₂ : (⨅ i : Fin d₁.length, d₁.components i) ≤ d₂.components j :=
      d₁.iInf_eq.le.trans (d₂.le_component j)
    exact exists_le_of_iInf_le_isIrreducible (hirr _ (d₂.isPrimary j)) d₁.length d₁.components
      hpos hle_d₂
  have hf : ∀ i : Fin d₁.length, ∃! j : Fin d₂.length, d₂.components j = d₁.components i := by
    intro i
    obtain ⟨j, hj⟩ := hmap₁ i
    obtain ⟨i', hi'⟩ := hmap₂ j
    have hii' : i' = i := by
      by_contra hne
      exact hd₁ i ((iInf_le _ ⟨i', hne⟩).trans (hi'.trans hj))
    subst hii'
    refine ⟨j, le_antisymm hj hi', fun j' hj' ↦ hd₂.injective (hj'.trans (le_antisymm hi' hj))⟩
  have hg : ∀ j : Fin d₂.length, ∃! i : Fin d₁.length, d₁.components i = d₂.components j := by
    intro j
    obtain ⟨i, hi⟩ := hmap₂ j
    obtain ⟨j', hj'⟩ := hmap₁ i
    have hjj' : j' = j := by
      by_contra hne
      exact hd₂ j ((iInf_le _ ⟨j', hne⟩).trans (hj'.trans hi))
    subst hjj'
    refine ⟨i, le_antisymm hi hj', fun i' hi' ↦ hd₁.injective (hi'.trans (le_antisymm hj' hi))⟩
  let toFun : Fin d₁.length → Fin d₂.length := fun i ↦ Classical.choose (hf i)
  let invFun : Fin d₂.length → Fin d₁.length := fun j ↦ Classical.choose (hg j)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, fun i ↦ (Classical.choose_spec (hf i)).1⟩
  · intro i
    have h1 : d₂.components (toFun i) = d₁.components i := (Classical.choose_spec (hf i)).1
    have h2 : d₁.components (invFun (toFun i)) = d₂.components (toFun i) :=
      (Classical.choose_spec (hg (toFun i))).1
    exact hd₁.injective (h2.trans h1)
  · intro j
    have h1 : d₁.components (invFun j) = d₂.components j := (Classical.choose_spec (hg j)).1
    have h2 : d₂.components (toFun (invFun j)) = d₁.components (invFun j) :=
      (Classical.choose_spec (hf (invFun j))).1
    exact hd₂.injective (h2.trans h1)

end NoetherianAndLaskerian

end PaperLib.MonoidIdeal
