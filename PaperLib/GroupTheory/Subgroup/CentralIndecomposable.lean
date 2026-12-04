/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.GroupTheory.PGroup

/-!
# N-ary Internal Central Products and Centrally Indecomposable Groups

A family of subgroups `A : Fin m → Subgroup G` forms an $m$-ary internal central product of `G`
(`PaperLib.Subgroup.IsNaryCentralProduct`) when `2 ≤ m`, elements from distinct factors commute,
and `⨆ r, A r = ⊤` (equivalently, every element of `G` factors as an ordered product of elements
of `A 0, ..., A (m - 1)`). A group `G` is centrally indecomposable
(`PaperLib.Group.IsCentrallyIndecomposable`) when it admits no $m$-ary internal central product
decomposition into proper subgroups `A r < ⊤`.

By minimizing `m ≥ 2`, any $m$-ary central product of proper subgroups collapses to a binary
decomposition `A ⊔ B = ⊤` with elementwise commutation of proper subgroups `A, B < ⊤`,
establishing `PaperLib.Group.isCentrallyIndecomposable_iff_not_exists_sup_eq_top_and_commute` and
its pointwise/commutator variants. We also prove isomorphism invariance, general structural
criteria (trivial, simple, prime-order, and noncommutative order-$p^3$ groups are centrally
indecomposable; nontrivial direct products and central squares
`(G × G) ⧸ ⟨(z, z⁻¹) : z ∈ Z⟩` for proper central `Z < ⊤` are not), and concrete witnesses on
`Multiplicative (ZMod 3)`, `QuaternionGroup 2`, `DihedralGroup 4`, `DihedralGroup 2`, and
products/central squares. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Subgroup.IsNaryCentralProduct`: predicate for an $m$-ary internal central product of
  subgroups `A : Fin m → Subgroup G`.
- `PaperLib.Group.IsCentrallyIndecomposable`: predicate that `G` admits no $m$-ary internal central
  product decomposition into proper subgroups.

## Main results

- `PaperLib.Subgroup.IsNaryCentralProduct.normal` and
  `PaperLib.Subgroup.IsNaryCentralProduct.inf_le_center`: factors are normal and pairwise
  intersections lie in `Subgroup.center G`.
- `PaperLib.Subgroup.isNaryCentralProduct_iff_list_prod`: equivalence with ordered product
  factorization `List.ofFn`.
- `PaperLib.Subgroup.exists_proper_isNaryCentralProduct_iff_exists_sup_eq_top_and_commute` and
  `PaperLib.Group.isCentrallyIndecomposable_iff_not_exists_sup_eq_top_and_commute`: binary
  reduction of central indecomposability.
- `PaperLib.Group.isCentrallyIndecomposable_congr`: invariance under `MulEquiv`.
- `PaperLib.Group.isCentrallyIndecomposable_of_isSimpleGroup`,
  `PaperLib.Group.isCentrallyIndecomposable_of_natCard_prime`, and
  `PaperLib.Group.isCentrallyIndecomposable_of_natCard_eq_prime_cube`: positive structural criteria.
- `PaperLib.Group.not_isCentrallyIndecomposable_prod` and
  `PaperLib.Group.not_isCentrallyIndecomposable_centralSquare`: negative criteria for direct
  products and central squares.

## References

- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer, 1996,
  doi:10.1007/978-1-4419-8594-1.
- J. J. Rotman, *An Introduction to the Theory of Groups*, 4th ed., Springer, 1995,
  doi:10.1007/978-1-4612-4176-8.
- D. Gorenstein, *Finite Groups*, 2nd ed., AMS Chelsea Publishing, 2007 (orig. 1968).
- M. Suzuki, *Group Theory II*, Springer, 1986, doi:10.1007/978-3-642-86885-6.
- B. Huppert, *Endliche Gruppen I*, Springer, 1967, doi:10.1007/978-3-642-64981-3.
- Y. Berkovich and Z. Janko, *Groups of Prime Power Order, Volume 1*, De Gruyter, 2008,
  doi:10.1515/9783110208221.
-/

public section

open scoped Pointwise commutatorElement

namespace PaperLib

namespace Subgroup

open _root_.Subgroup

/-! ### 1. N-ary Internal Central Products -/

section NaryDefs

variable {G : Type*} [Group G] {m : ℕ}

/-- A family of subgroups `A : Fin m → Subgroup G` forms an $m$-ary internal central product of
`G` if `2 ≤ m`, elements from distinct factors commute, and `⨆ r : Fin m, A r = ⊤`. -/
@[expose] def IsNaryCentralProduct (A : Fin m → Subgroup G) : Prop :=
  2 ≤ m ∧
    (∀ r s : Fin m, r ≠ s → ∀ a ∈ A r, ∀ b ∈ A s, Commute a b) ∧
    (⨆ r : Fin m, A r) = ⊤

/-- Definitional unfolding of `PaperLib.Subgroup.IsNaryCentralProduct`. -/
theorem isNaryCentralProduct_def (A : Fin m → Subgroup G) :
    IsNaryCentralProduct A =
      (2 ≤ m ∧
        (∀ r s : Fin m, r ≠ s → ∀ a ∈ A r, ∀ b ∈ A s, Commute a b) ∧
        (⨆ r : Fin m, A r) = ⊤) := rfl

/-- Characterization of `PaperLib.Subgroup.IsNaryCentralProduct`. -/
@[grind =]
theorem isNaryCentralProduct_iff {A : Fin m → Subgroup G} :
    IsNaryCentralProduct A ↔
      2 ≤ m ∧
        (∀ r s : Fin m, r ≠ s → ∀ a ∈ A r, ∀ b ∈ A s, Commute a b) ∧
        (⨆ r : Fin m, A r) = ⊤ := Iff.rfl

variable {A : Fin m → Subgroup G}

/-- An $m$-ary internal central product has at least two factors (`2 ≤ m`). -/
theorem IsNaryCentralProduct.two_le (hA : IsNaryCentralProduct A) : 2 ≤ m := hA.1

/-- Elements from distinct factors of an $m$-ary internal central product commute. -/
theorem IsNaryCentralProduct.commute (hA : IsNaryCentralProduct A) {r s : Fin m} (hrs : r ≠ s)
    {a b : G} (ha : a ∈ A r) (hb : b ∈ A s) : Commute a b :=
  hA.2.1 r s hrs a ha b hb

/-- The join of all factors in an $m$-ary internal central product is `⊤`. -/
theorem IsNaryCentralProduct.iSup_eq_top (hA : IsNaryCentralProduct A) :
    (⨆ r : Fin m, A r) = ⊤ :=
  hA.2.2

/-- Distinct factors of an $m$-ary internal central product lie in each other's centralizers. -/
theorem IsNaryCentralProduct.le_centralizer (hA : IsNaryCentralProduct A) {r s : Fin m}
    (hrs : r ≠ s) : A s ≤ centralizer (A r : Set G) :=
  fun _ hb ↦ mem_centralizer_iff.mpr fun _ ha ↦ (hA.commute hrs ha hb).eq

/-- Distinct factors of an $m$-ary internal central product have trivial commutator subgroup. -/
theorem IsNaryCentralProduct.commutator_eq_bot (hA : IsNaryCentralProduct A) {r s : Fin m}
    (hrs : r ≠ s) : ⁅A r, A s⁆ = ⊥ :=
  commutator_eq_bot_iff_le_centralizer.mpr <|
    le_centralizer_iff.mp (hA.le_centralizer hrs)

/-- Every factor of an $m$-ary internal central product is normal in `G`. -/
theorem IsNaryCentralProduct.normal (hA : IsNaryCentralProduct A) (r : Fin m) :
    (A r).Normal := by
  rw [← normalizer_eq_top_iff, eq_top_iff, ← hA.iSup_eq_top]
  refine iSup_le fun s ↦ ?_
  by_cases hsr : s = r
  · subst hsr
    exact le_normalizer
  · exact (hA.le_centralizer (Ne.symm hsr)).trans (centralizer_le_normalizer _)

/-- The intersection of any two distinct factors of an $m$-ary internal central product lies in the
center `center G`. -/
theorem IsNaryCentralProduct.inf_le_center (hA : IsNaryCentralProduct A) {r s : Fin m}
    (hrs : r ≠ s) : A r ⊓ A s ≤ center G := by
  intro x ⟨hx_r, hx_s⟩
  rw [mem_center_iff]
  intro g
  have hg : g ∈ ⨆ t : Fin m, A t := hA.iSup_eq_top.symm ▸ mem_top g
  refine iSup_induction (C := fun g ↦ g * x = x * g) A hg (fun t y hy ↦ ?_) (by simp)
    fun u v hu hv ↦ ?_
  · by_cases htr : t = r
    · subst htr
      exact (hA.commute hrs.symm hx_s hy).symm.eq
    · exact (hA.commute (Ne.symm htr) hx_r hy).symm.eq
  · calc u * v * x = u * (v * x) := mul_assoc u v x
      _ = u * (x * v) := by rw [hv]
      _ = (u * x) * v := (mul_assoc u x v).symm
      _ = (x * u) * v := by rw [hu]
      _ = x * (u * v) := mul_assoc x u v

/-- A family `A : Fin m → Subgroup G` is an $m$-ary internal central product if and only if
`2 ≤ m`, distinct factors satisfy `A s ≤ centralizer (A r : Set G)`, and `⨆ r, A r = ⊤`. -/
theorem isNaryCentralProduct_iff_iSup_eq_top_and_le_centralizer :
    IsNaryCentralProduct A ↔
      2 ≤ m ∧
        (∀ r s : Fin m, r ≠ s → A s ≤ centralizer (A r : Set G)) ∧
        (⨆ r : Fin m, A r) = ⊤ := by
  rw [isNaryCentralProduct_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h r s hrs ↦ ?_,
    fun h r s hrs a ha b hb ↦ ?_⟩
  · exact fun _ hb ↦ mem_centralizer_iff.mpr fun _ ha ↦ (h r s hrs _ ha _ hb).eq
  · exact mem_centralizer_iff.mp (h r s hrs hb) a ha

/-- A family `A : Fin m → Subgroup G` is an $m$-ary internal central product if and only if
`2 ≤ m`, distinct factors satisfy `⁅A r, A s⁆ = ⊥`, and `⨆ r, A r = ⊤`. -/
theorem isNaryCentralProduct_iff_iSup_eq_top_and_commutator_eq_bot :
    IsNaryCentralProduct A ↔
      2 ≤ m ∧ (∀ r s : Fin m, r ≠ s → ⁅A r, A s⁆ = ⊥) ∧ (⨆ r : Fin m, A r) = ⊤ := by
  rw [isNaryCentralProduct_iff_iSup_eq_top_and_le_centralizer]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h r s hrs ↦ commutator_eq_bot_iff_le_centralizer.mpr <| le_centralizer_iff.mp (h r s hrs),
      fun h r s hrs ↦ le_centralizer_iff.mpr <| commutator_eq_bot_iff_le_centralizer.mp (h r s hrs)⟩

end NaryDefs

section ListProd

variable {G : Type*} [Group G]

private lemma list_ofFn_prod_one {M : Type*} [Monoid M] (m : ℕ) :
    (List.ofFn (fun _ : Fin m ↦ (1 : M))).prod = 1 := by
  rw [List.ofFn_const, List.prod_replicate, one_pow]

private lemma list_ofFn_prod_single {M : Type*} [Monoid M] :
    ∀ {m : ℕ} (i : Fin m) (x : M),
      (List.ofFn fun r : Fin m ↦ if r = i then x else 1).prod = x
  | 0, i, _ => i.elim0
  | m + 1, i, x => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [List.ofFn_succ, List.prod_cons]
      simp only [ite_true]
      have htail : (fun r : Fin m ↦ if r.succ = (0 : Fin (m + 1)) then x else 1) = fun _ ↦ 1 := by
        ext r
        simp [Fin.succ_ne_zero]
      change x * (List.ofFn fun r : Fin m ↦
        if r.succ = (0 : Fin (m + 1)) then x else 1).prod = x
      rw [htail, list_ofFn_prod_one, mul_one]
    · rw [List.ofFn_succ, List.prod_cons,
        ite_eq_right_iff.mpr (fun h ↦ ((Fin.succ_ne_zero j).symm h).elim), one_mul]
      have htail : (fun r : Fin m ↦ if r.succ = j.succ then x else 1) =
          fun r : Fin m ↦ if r = j then x else 1 := by
        ext r
        simp [Fin.succ_inj]
      change (List.ofFn fun r : Fin m ↦ if r.succ = j.succ then x else 1).prod = x
      rw [htail]
      exact list_ofFn_prod_single j x

private lemma list_ofFn_prod_mul_of_commute :
    ∀ (m : ℕ) (a b : Fin m → G),
      (∀ r s : Fin m, r ≠ s → Commute (a r) (b s)) →
      (List.ofFn a).prod * (List.ofFn b).prod = (List.ofFn fun r ↦ a r * b r).prod
  | 0, _, _, _ => by simp
  | m + 1, a, b, hcomm => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, List.ofFn_succ,
      List.prod_cons]
    have hc : Commute (List.ofFn (a ∘ Fin.succ)).prod (b 0) := by
      refine Commute.list_prod_left _ _ fun y hy ↦ ?_
      rw [List.mem_ofFn] at hy
      obtain ⟨j, rfl⟩ := hy
      exact hcomm j.succ 0 (Fin.succ_ne_zero j)
    have ih := list_ofFn_prod_mul_of_commute m (a ∘ Fin.succ) (b ∘ Fin.succ)
      fun r s hrs ↦ hcomm r.succ s.succ (fun h ↦ hrs (Fin.succ_inj.mp h))
    calc (a 0 * (List.ofFn (a ∘ Fin.succ)).prod) * (b 0 * (List.ofFn (b ∘ Fin.succ)).prod)
        = a 0 * ((List.ofFn (a ∘ Fin.succ)).prod * b 0) * (List.ofFn (b ∘ Fin.succ)).prod := by
          simp only [mul_assoc]
      _ = a 0 * (b 0 * (List.ofFn (a ∘ Fin.succ)).prod) * (List.ofFn (b ∘ Fin.succ)).prod := by
          rw [hc.eq]
      _ = (a 0 * b 0) * ((List.ofFn (a ∘ Fin.succ)).prod * (List.ofFn (b ∘ Fin.succ)).prod) := by
          simp only [mul_assoc]
      _ = (a 0 * b 0) * (List.ofFn fun r : Fin m ↦ a r.succ * b r.succ).prod := by
          rw [ih]; rfl

private lemma iSup_eq_top_iff_list_prod {m : ℕ} (A : Fin m → Subgroup G)
    (hcomm : ∀ r s : Fin m, r ≠ s → ∀ a ∈ A r, ∀ b ∈ A s, Commute a b) :
    (⨆ r : Fin m, A r) = ⊤ ↔
      ∀ g : G, ∃ f : ∀ r : Fin m, A r, (List.ofFn fun r ↦ (f r : G)).prod = g := by
  constructor
  · intro htop g
    have hg : g ∈ ⨆ r : Fin m, A r := htop.symm ▸ mem_top g
    refine iSup_induction
      (C := fun g ↦ ∃ f : ∀ r : Fin m, A r, (List.ofFn fun r ↦ (f r : G)).prod = g)
      A hg (fun i x hx ↦ ?_) ?_ ?_
    · refine ⟨fun r ↦ if h : r = i then ⟨x, h ▸ hx⟩ else 1, ?_⟩
      have hfn : (fun r : Fin m ↦ ((if h : r = i then (⟨x, h ▸ hx⟩ : A r) else 1 : A r) : G)) =
          fun r : Fin m ↦ if r = i then x else 1 := by
        ext r
        split_ifs <;> rfl
      rw [hfn]
      exact list_ofFn_prod_single i x
    · exact ⟨fun _ ↦ 1, list_ofFn_prod_one m⟩
    · rintro x y ⟨fx, rfl⟩ ⟨fy, rfl⟩
      refine ⟨fun r ↦ fx r * fy r, ?_⟩
      have hmul := list_ofFn_prod_mul_of_commute m (fun r ↦ (fx r : G))
        (fun r ↦ (fy r : G)) fun r s hrs ↦ hcomm r s hrs _ (fx r).2 _ (fy s).2
      simpa only [coe_mul] using hmul.symm
  · intro hprod
    rw [eq_top_iff']
    intro g
    obtain ⟨f, rfl⟩ := hprod g
    refine (⨆ r : Fin m, A r).list_prod_mem fun x hx ↦ ?_
    rw [List.mem_ofFn] at hx
    obtain ⟨r, rfl⟩ := hx
    exact mem_iSup_of_mem r (f r).2

/-- Every element of an $m$-ary internal central product `IsNaryCentralProduct A` can be written as
an ordered product `(List.ofFn fun r ↦ (f r : G)).prod`. -/
theorem IsNaryCentralProduct.exists_list_prod {m : ℕ} {A : Fin m → Subgroup G}
    (hA : IsNaryCentralProduct A) (g : G) :
    ∃ f : ∀ r : Fin m, A r, (List.ofFn fun r ↦ (f r : G)).prod = g :=
  (iSup_eq_top_iff_list_prod A hA.2.1).mp hA.iSup_eq_top g

/-- A family `A : Fin m → Subgroup G` forms an $m$-ary internal central product if and only if
`2 ≤ m`, distinct factors commute elementwise, and every element of `G` is a product
`(List.ofFn fun r ↦ (f r : G)).prod` with `f r ∈ A r`. -/
theorem isNaryCentralProduct_iff_list_prod {m : ℕ} (A : Fin m → Subgroup G) :
    IsNaryCentralProduct A ↔
      2 ≤ m ∧
        (∀ r s : Fin m, r ≠ s → ∀ a ∈ A r, ∀ b ∈ A s, Commute a b) ∧
        ∀ g : G, ∃ f : ∀ r : Fin m, A r, (List.ofFn fun r ↦ (f r : G)).prod = g := by
  rw [isNaryCentralProduct_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hc, ht⟩ ↦ ⟨hc, (iSup_eq_top_iff_list_prod A hc).mp ht⟩,
    fun ⟨hc, hp⟩ ↦ ⟨hc, (iSup_eq_top_iff_list_prod A hc).mpr hp⟩⟩

end ListProd

section StructureAndBinary

variable {G H : Type*} [Group G] [Group H]

/-- Reindexing an $m$-ary internal central product by an equivalence `e : Fin m ≃ Fin m` yields
an $m$-ary internal central product. -/
theorem IsNaryCentralProduct.comp_equiv {m : ℕ} {A : Fin m → Subgroup G}
    (hA : IsNaryCentralProduct A) (e : Fin m ≃ Fin m) :
    IsNaryCentralProduct (A ∘ e) := by
  refine ⟨hA.two_le, fun r s hrs a ha b hb ↦ hA.commute (e.injective.ne hrs) ha hb, ?_⟩
  rw [← hA.iSup_eq_top]
  exact e.iSup_comp

/-- Group isomorphisms preserve `PaperLib.Subgroup.IsNaryCentralProduct`. -/
theorem IsNaryCentralProduct.map_mulEquiv {m : ℕ} {A : Fin m → Subgroup G}
    (hA : IsNaryCentralProduct A) (e : G ≃* H) :
    IsNaryCentralProduct (fun r ↦ (A r).map e.toMonoidHom) := by
  refine ⟨hA.two_le, ?_, ?_⟩
  · rintro r s hrs _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hA.commute hrs ha hb).map e.toMonoidHom
  · rw [← Subgroup.map_iSup, hA.iSup_eq_top, map_top_of_surjective _ e.surjective]

/-- Group isomorphisms preserve and reflect `PaperLib.Subgroup.IsNaryCentralProduct`. -/
theorem isNaryCentralProduct_map_mulEquiv_iff {m : ℕ} (A : Fin m → Subgroup G) (e : G ≃* H) :
    IsNaryCentralProduct (fun r ↦ (A r).map e.toMonoidHom) ↔ IsNaryCentralProduct A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have h' := h.map_mulEquiv e.symm
  have hcomp : (fun r ↦ ((A r).map e.toMonoidHom).map e.symm.toMonoidHom) = A := by
    ext r x
    simp
  rwa [hcomp] at h'

/-- Two subgroups `A, B ≤ G` form a $2$-ary internal central product `![A, B]` if and only if
`A ⊔ B = ⊤` and elements of `A` and `B` commute elementwise. -/
theorem isNaryCentralProduct_finTwo_iff {A B : Subgroup G} :
    IsNaryCentralProduct ![A, B] ↔ A ⊔ B = ⊤ ∧ ∀ a ∈ A, ∀ b ∈ B, Commute a b := by
  rw [isNaryCentralProduct_iff]
  have hsup : (⨆ r : Fin 2, ![A, B] r) = A ⊔ B := by
    apply le_antisymm
    · refine iSup_le fun r ↦ ?_
      fin_cases r
      · exact le_sup_left
      · exact le_sup_right
    · exact sup_le (le_iSup (fun r ↦ ![A, B] r) 0) (le_iSup (fun r ↦ ![A, B] r) 1)
  rw [hsup]
  constructor
  · rintro ⟨-, hcomm, hAB⟩
    exact ⟨hAB, fun a ha b hb ↦ hcomm 0 1 (by decide) a ha b hb⟩
  · rintro ⟨hAB, hcomm⟩
    refine ⟨le_rfl, fun r s hrs a ha b hb ↦ ?_, hAB⟩
    fin_cases r <;> fin_cases s
    · exact (hrs rfl).elim
    · exact hcomm a ha b hb
    · exact (hcomm b hb a ha).symm
    · exact (hrs rfl).elim

/-- Two subgroups `A, B ≤ G` form a $2$-ary internal central product `![A, B]` if and only if
`(A : Set G) * (B : Set G) = Set.univ` and elements of `A` and `B` commute elementwise. -/
theorem isNaryCentralProduct_finTwo_iff_coe_mul_eq_univ {A B : Subgroup G} :
    IsNaryCentralProduct ![A, B] ↔
      (A : Set G) * (B : Set G) = Set.univ ∧ ∀ a ∈ A, ∀ b ∈ B, Commute a b := by
  rw [isNaryCentralProduct_finTwo_iff]
  constructor
  · rintro ⟨hAB, hcomm⟩
    have h2 : IsNaryCentralProduct ![A, B] := isNaryCentralProduct_finTwo_iff.mpr ⟨hAB, hcomm⟩
    have hB_normal : B.Normal := h2.normal 1
    refine ⟨?_, hcomm⟩
    have hmul := Subgroup.mul_normal A B
    rw [hAB, Subgroup.coe_top] at hmul
    exact hmul.symm
  · rintro ⟨hmul, hcomm⟩
    refine ⟨?_, hcomm⟩
    rw [eq_top_iff']
    intro g
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp (hmul ▸ Set.mem_univ g)
    exact mul_mem_sup ha hb

/-- Splitting an $m$-ary internal central product `IsNaryCentralProduct A` at any factor `r₀`
yields `A r₀ ⊔ (⨆ (s : Fin m) (_ : s ≠ r₀), A s) = ⊤` with elementwise commutation. -/
theorem IsNaryCentralProduct.sup_eq_top_and_commute_at {m : ℕ} {A : Fin m → Subgroup G}
    (hA : IsNaryCentralProduct A) (r₀ : Fin m) :
    A r₀ ⊔ (⨆ (s : Fin m) (_ : s ≠ r₀), A s) = ⊤ ∧
      ∀ a ∈ A r₀, ∀ b ∈ ⨆ (s : Fin m) (_ : s ≠ r₀), A s, Commute a b := by
  refine ⟨?_, ?_⟩
  · rw [← hA.iSup_eq_top]
    apply le_antisymm
    · exact sup_le (le_iSup A r₀) (iSup₂_le fun s _ ↦ le_iSup A s)
    · refine iSup_le fun s ↦ ?_
      by_cases hs : s = r₀
      · subst hs; exact le_sup_left
      · exact le_trans (le_iSup₂ (f := fun s _ ↦ A s) s hs) le_sup_right
  · intro a ha b hb
    have hle : (⨆ (s : Fin m) (_ : s ≠ r₀), A s) ≤ centralizer (A r₀ : Set G) :=
      iSup₂_le fun s hs ↦ hA.le_centralizer hs.symm
    exact (commute_iff_eq a b).mpr (mem_centralizer_iff.mp (hle hb) a ha)

/-- Splitting an $m$-ary internal central product `IsNaryCentralProduct A` at any factor `r₀`
yields a $2$-ary internal central product between `A r₀` and `⨆ (s : Fin m) (_ : s ≠ r₀), A s`. -/
theorem IsNaryCentralProduct.binary_split_at {m : ℕ} {A : Fin m → Subgroup G}
    (hA : IsNaryCentralProduct A) (r₀ : Fin m) :
    IsNaryCentralProduct ![A r₀, ⨆ (s : Fin m) (_ : s ≠ r₀), A s] :=
  isNaryCentralProduct_finTwo_iff.mpr (hA.sup_eq_top_and_commute_at r₀)

/-- Any $m$-ary internal central product of proper subgroups reduces (by minimizing $m \ge 2$)
to a binary decomposition `A ⊔ B = ⊤` with `A < ⊤`, `B < ⊤`, and elementwise commutation. -/
theorem exists_proper_isNaryCentralProduct_iff_exists_sup_eq_top_and_commute :
    (∃ (m : ℕ) (A : Fin m → Subgroup G), (∀ r, A r < ⊤) ∧ IsNaryCentralProduct A) ↔
      ∃ A B : Subgroup G, A < ⊤ ∧ B < ⊤ ∧ A ⊔ B = ⊤ ∧ ∀ a ∈ A, ∀ b ∈ B, Commute a b := by
  constructor
  · rintro ⟨m, A, hproper, hA⟩
    suffices hmain : ∀ m : ℕ, ∀ A : Fin m → Subgroup G,
        (∀ r, A r < ⊤) → IsNaryCentralProduct A →
        ∃ A₀ B : Subgroup G, A₀ < ⊤ ∧ B < ⊤ ∧ A₀ ⊔ B = ⊤ ∧ ∀ a ∈ A₀, ∀ b ∈ B, Commute a b from
      hmain m A hproper hA
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro A hproper hA
      have hm2 : 2 ≤ m := hA.two_le
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      let B : Subgroup G := ⨆ (r : Fin (n + 1)) (_ : r ≠ 0), A r
      obtain ⟨hsup, hcomm⟩ := hA.sup_eq_top_and_commute_at 0
      rcases eq_or_lt_of_le hm2 with h2 | hgt
      · have hn : n = 1 := by omega
        subst hn
        have hB_le : B ≤ A 1 := iSup₂_le fun r hr ↦ by
          fin_cases r
          · exact (hr rfl).elim
          · exact le_rfl
        exact ⟨A 0, B, hproper 0, lt_of_le_of_lt hB_le (hproper 1), hsup, hcomm⟩
      · have hn2 : 2 ≤ n := by omega
        by_cases hB : B = ⊤
        · let A' : Fin n → Subgroup G := fun j ↦ A j.succ
          have hproper' : ∀ j, A' j < ⊤ := fun j ↦ hproper j.succ
          have hA' : IsNaryCentralProduct A' := by
            refine ⟨hn2, fun r s hrs a ha b hb ↦
              hA.commute (fun h ↦ hrs (Fin.succ_inj.mp h)) ha hb, ?_⟩
            rw [← hB]
            apply le_antisymm
            · exact iSup_le fun j ↦ le_iSup₂ (f := fun r _ ↦ A r) j.succ (Fin.succ_ne_zero j)
            · refine iSup₂_le fun r hr ↦ ?_
              obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hr
              exact le_iSup A' j
          exact ih n (Nat.lt_succ_self n) A' hproper' hA'
        · exact ⟨A 0, B, hproper 0, lt_top_iff_ne_top.mpr hB, hsup, hcomm⟩
  · rintro ⟨A, B, hA, hB, hsup, hcomm⟩
    refine ⟨2, ![A, B], fun r ↦ ?_, isNaryCentralProduct_finTwo_iff.mpr ⟨hsup, hcomm⟩⟩
    fin_cases r <;> assumption

end StructureAndBinary

end Subgroup

namespace Group

/-! ### 2. Centrally Indecomposable Groups and Binary Reduction -/

section Defs

/-- A group `G` is *centrally indecomposable* if it cannot be written as an $m$-ary internal central
product of proper subgroups for any `m ≥ 2`. -/
@[expose] def IsCentrallyIndecomposable (G : Type*) [Group G] : Prop :=
  ¬ ∃ (m : ℕ) (A : Fin m → Subgroup G), (∀ r, A r < ⊤) ∧ Subgroup.IsNaryCentralProduct A

/-- Definitional unfolding of `PaperLib.Group.IsCentrallyIndecomposable`. -/
theorem isCentrallyIndecomposable_def (G : Type*) [Group G] :
    IsCentrallyIndecomposable G =
      ¬ ∃ (m : ℕ) (A : Fin m → Subgroup G), (∀ r, A r < ⊤) ∧ Subgroup.IsNaryCentralProduct A :=
  rfl

/-- Characterization of `PaperLib.Group.IsCentrallyIndecomposable`. -/
@[grind =]
theorem isCentrallyIndecomposable_iff {G : Type*} [Group G] :
    IsCentrallyIndecomposable G ↔
      ¬ ∃ (m : ℕ) (A : Fin m → Subgroup G), (∀ r, A r < ⊤) ∧ Subgroup.IsNaryCentralProduct A :=
  Iff.rfl

/-- A group `G` is centrally indecomposable if and only if there do not exist proper subgroups
`A < ⊤` and `B < ⊤` with `A ⊔ B = ⊤` and elementwise commutation. -/
theorem isCentrallyIndecomposable_iff_not_exists_sup_eq_top_and_commute (G : Type*) [Group G] :
    IsCentrallyIndecomposable G ↔
      ¬ ∃ A B : Subgroup G, A < ⊤ ∧ B < ⊤ ∧ A ⊔ B = ⊤ ∧ ∀ a ∈ A, ∀ b ∈ B, Commute a b := by
  rw [isCentrallyIndecomposable_iff,
    Subgroup.exists_proper_isNaryCentralProduct_iff_exists_sup_eq_top_and_commute]

/-- A group `G` is centrally indecomposable if and only if there do not exist proper subgroups
`A < ⊤` and `B < ⊤` with `(A : Set G) * (B : Set G) = Set.univ` and elementwise commutation. -/
theorem isCentrallyIndecomposable_iff_not_exists_coe_mul_eq_univ_and_commute
    (G : Type*) [Group G] :
    IsCentrallyIndecomposable G ↔
      ¬ ∃ A B : Subgroup G, A < ⊤ ∧ B < ⊤ ∧
        (A : Set G) * (B : Set G) = Set.univ ∧ ∀ a ∈ A, ∀ b ∈ B, Commute a b := by
  rw [isCentrallyIndecomposable_iff_not_exists_sup_eq_top_and_commute]
  refine not_congr <| exists_congr fun A ↦ exists_congr fun B ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← Subgroup.isNaryCentralProduct_finTwo_iff,
    Subgroup.isNaryCentralProduct_finTwo_iff_coe_mul_eq_univ]

/-- A group `G` is centrally indecomposable if and only if there do not exist proper subgroups
`A < ⊤` and `B < ⊤` with `(A : Set G) * (B : Set G) = Set.univ` and `⁅A, B⁆ = ⊥`. -/
theorem isCentrallyIndecomposable_iff_not_exists_coe_mul_eq_univ_and_commutator_eq_bot
    (G : Type*) [Group G] :
    IsCentrallyIndecomposable G ↔
      ¬ ∃ A B : Subgroup G, A < ⊤ ∧ B < ⊤ ∧
        (A : Set G) * (B : Set G) = Set.univ ∧ ⁅A, B⁆ = ⊥ := by
  rw [isCentrallyIndecomposable_iff_not_exists_coe_mul_eq_univ_and_commute]
  refine not_congr <| exists_congr fun A ↦ exists_congr fun B ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  constructor
  · intro h a ha
    exact Subgroup.mem_centralizer_iff.mpr fun b hb ↦ (h a ha b hb).eq.symm
  · intro h a ha b hb
    exact (Subgroup.mem_centralizer_iff.mp (h ha) b hb).symm

/-- A commutative group `G` is centrally indecomposable if and only if `⊤` cannot be expressed as
the join `A ⊔ B = ⊤` of two proper subgroups `A, B < ⊤`. -/
theorem isCentrallyIndecomposable_iff_not_exists_sup_eq_top_of_isMulCommutative
    (G : Type*) [Group G] [IsMulCommutative G] :
    IsCentrallyIndecomposable G ↔
      ¬ ∃ A B : Subgroup G, A < ⊤ ∧ B < ⊤ ∧ A ⊔ B = ⊤ := by
  rw [isCentrallyIndecomposable_iff_not_exists_sup_eq_top_and_commute]
  refine not_congr <| exists_congr fun A ↦ exists_congr fun B ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨And.left, fun hsup ↦ ⟨hsup, fun a _ b _ ↦ mul_comm' a b⟩⟩

end Defs

/-! ### 3. Isomorphism Invariance and Structural Criteria -/

section Permanence

/-- Central indecomposability is preserved by group isomorphisms `e : G ≃* H`. -/
theorem IsCentrallyIndecomposable.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : IsCentrallyIndecomposable G) (e : G ≃* H) :
    IsCentrallyIndecomposable H := by
  rw [isCentrallyIndecomposable_iff] at hG ⊢
  rintro ⟨m, A, hproper, hA⟩
  exact hG ⟨m, fun r ↦ (A r).map e.symm.toMonoidHom,
    fun r ↦ (e.symm.mapSubgroup.lt_iff_lt.mpr (hproper r)).trans_eq e.symm.mapSubgroup.map_top,
    hA.map_mulEquiv e.symm⟩

/-- Central indecomposability is invariant under group isomorphism `G ≃* H`. -/
theorem isCentrallyIndecomposable_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsCentrallyIndecomposable G ↔ IsCentrallyIndecomposable H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every trivial (`Subsingleton`) group is vacuously centrally indecomposable. -/
theorem isCentrallyIndecomposable_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsCentrallyIndecomposable G := by
  rw [isCentrallyIndecomposable_iff_not_exists_sup_eq_top_and_commute]
  rintro ⟨A, -, hA, -⟩
  exact hA.ne (Subsingleton.elim A ⊤)

/-- Every simple group is centrally indecomposable. -/
theorem isCentrallyIndecomposable_of_isSimpleGroup (G : Type*) [Group G] [IsSimpleGroup G] :
    IsCentrallyIndecomposable G := by
  rw [isCentrallyIndecomposable_iff_not_exists_sup_eq_top_and_commute]
  rintro ⟨A, B, hA, hB, hsup, hcomm⟩
  have h2 : Subgroup.IsNaryCentralProduct ![A, B] :=
    Subgroup.isNaryCentralProduct_finTwo_iff.mpr ⟨hsup, hcomm⟩
  have : A.Normal := h2.normal 0
  have : B.Normal := h2.normal 1
  have hAbot : A = ⊥ := (Subgroup.Normal.eq_bot_or_eq_top A).resolve_right hA.ne
  have hBbot : B = ⊥ := (Subgroup.Normal.eq_bot_or_eq_top B).resolve_right hB.ne
  rw [hAbot, hBbot, sup_bot_eq] at hsup
  exact bot_ne_top hsup

private lemma natCard_lt_of_lt_top {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H < ⊤) : Nat.card ↥H < Nat.card G :=
  lt_of_le_of_ne (Nat.card_le_card_of_injective H.subtype H.subtype_injective) fun h ↦
    hH.ne (Subgroup.eq_top_of_card_eq H h)

/-- Every group of prime order is centrally indecomposable. -/
theorem isCentrallyIndecomposable_of_natCard_prime {G : Type*} [Group G]
    (hp : Nat.Prime (Nat.card G)) : IsCentrallyIndecomposable G := by
  have : Fact (Nat.Prime (Nat.card G)) := ⟨hp⟩
  have : IsSimpleGroup G := isSimpleGroup_of_prime_card (α := G) rfl
  exact isCentrallyIndecomposable_of_isSimpleGroup G

private lemma card_eq_prime_sq_or_le_prime_of_lt_top {p : ℕ} (hp : p.Prime) {G : Type*} [Group G]
    [Finite G] (hcard : Nat.card G = p ^ 3) {H : Subgroup G} (hH : H < ⊤) :
    Nat.card ↥H = p ^ 2 ∨ Nat.card ↥H ≤ p := by
  have hdvd : Nat.card ↥H ∣ p ^ 3 := hcard ▸ Subgroup.card_subgroup_dvd_card H
  have hlt : Nat.card ↥H < p ^ 3 := hcard ▸ natCard_lt_of_lt_top hH
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk_lt : k < 3 := by
    by_contra hk3
    have hge : 3 ≤ k := Nat.le_of_not_lt hk3
    have hle : p ^ 3 ≤ Nat.card ↥H := by
      rw [hk_eq]
      exact Nat.pow_le_pow_right hp.pos hge
    exact hlt.not_ge hle
  interval_cases k
  · right; rw [hk_eq, pow_zero]; exact hp.one_lt.le
  · right; rw [hk_eq, pow_one]
  · left; exact hk_eq

private lemma natCard_center_eq_of_natCard_eq_prime_cube {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hcard : Nat.card G = p ^ 3) (hnc : ¬ IsMulCommutative G) :
    Nat.card ↥(Subgroup.center G) = p := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  have : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact one_lt_pow₀ hp.one_lt (by decide))
  -- Step 1: nontrivial finite p-groups have 1 < |Z(G)| ∣ p^3, leaving |Z(G)| ∈ {p, p^2, p^3}.
  have hP : IsPGroup p G := IsPGroup.of_card hcard
  have hZ_nontriv : Nontrivial (Subgroup.center G) := hP.center_nontrivial
  have hZ_gt : 1 < Nat.card ↥(Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hZ_nontriv
  have hZ_dvd : Nat.card ↥(Subgroup.center G) ∣ p ^ 3 := hcard ▸ Subgroup.card_subgroup_dvd_card _
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hZ_dvd
  interval_cases k
  · rw [pow_zero] at hk_eq
    omega
  · simpa only [pow_one] using hk_eq
  · -- Step 2: |Z(G)| = p^2 makes G / Z(G) of prime order p, hence cyclic, forcing G abelian.
    exfalso
    have hmul := Subgroup.card_mul_index (Subgroup.center G)
    rw [Subgroup.index_eq_card, hk_eq, hcard] at hmul
    have hq_card : Nat.card (G ⧸ Subgroup.center G) = p :=
      Nat.mul_left_cancel (pow_pos hp.pos 2) (by simpa only [pow_succ] using hmul)
    have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hq_card
    exact hnc (isMulCommutative_of_isCyclic_quotient_center_self G)
  · -- Step 3: |Z(G)| = p^3 forces Z(G) = ⊤, contradicting noncommutativity.
    exfalso
    have hZ_top : Subgroup.center G = ⊤ := Subgroup.eq_top_of_card_eq _ (hk_eq.trans hcard.symm)
    exact hnc (Subgroup.center_eq_top_iff.mp hZ_top)

private lemma natCard_mul_inf_of_sup_eq_top_of_commute {G : Type*} [Group G]
    {A B : Subgroup G} (hsup : A ⊔ B = ⊤) (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    Nat.card G * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B := by
  have h2 : Subgroup.IsNaryCentralProduct ![A, B] :=
    Subgroup.isNaryCentralProduct_finTwo_iff.mpr ⟨hsup, hcomm⟩
  have : B.Normal := h2.normal 1
  have hrel : B.index = (A ⊓ B).relIndex A := by
    rw [← Subgroup.relIndex_top_right, ← hsup, Subgroup.relIndex_sup_right,
      ← Subgroup.inf_relIndex_left]
  have hcardA : (A ⊓ B).relIndex A * Nat.card ↥(A ⊓ B) = Nat.card ↥A := by
    have h := (A ⊓ B).relIndex_mul_card (K := A)
    simpa only [inf_comm, inf_left_idem] using h
  calc Nat.card G * Nat.card ↥(A ⊓ B)
      = (Nat.card ↥B * B.index) * Nat.card ↥(A ⊓ B) := by rw [Subgroup.card_mul_index]
    _ = ((A ⊓ B).relIndex A * Nat.card ↥(A ⊓ B)) * Nat.card ↥B := by
        rw [hrel]
        ring
    _ = Nat.card ↥A * Nat.card ↥B := by rw [hcardA]

private lemma not_sup_eq_top_and_commute_of_card_eq_prime_sq {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hcard : Nat.card G = p ^ 3) (hnc : ¬ IsMulCommutative G)
    {A B : Subgroup G} (hA_card : Nat.card ↥A = p ^ 2) (hsup : A ⊔ B = ⊤)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) : False := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  have hcommA : IsMulCommutative A := IsPGroup.isMulCommutative_of_card_eq_prime_sq hA_card
  have hA_le_cent : A ≤ Subgroup.centralizer (A : Set G) := by
    intro a ha
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    exact congrArg Subtype.val (@mul_comm' A _ hcommA ⟨x, hx⟩ ⟨a, ha⟩)
  have hB_le_cent : B ≤ Subgroup.centralizer (A : Set G) := fun _ hb ↦
    Subgroup.mem_centralizer_iff.mpr fun _ ha ↦ (hcomm _ ha _ hb).eq
  have htop_le : (⊤ : Subgroup G) ≤ Subgroup.centralizer (A : Set G) := by
    rw [← hsup]
    exact sup_le hA_le_cent hB_le_cent
  have hA_le_Z : A ≤ Subgroup.center G := fun a ha ↦ Subgroup.mem_center_iff.mpr fun g ↦
    (Subgroup.mem_centralizer_iff.mp (htop_le trivial) a ha).symm
  have hle_card : Nat.card ↥A ≤ Nat.card ↥(Subgroup.center G) :=
    Nat.card_le_card_of_injective (Subgroup.inclusion hA_le_Z)
      (Subgroup.inclusion_injective hA_le_Z)
  have hZcard : Nat.card ↥(Subgroup.center G) = p :=
    natCard_center_eq_of_natCard_eq_prime_cube hcard hnc
  rw [hA_card, hZcard] at hle_card
  have hlt : p < p ^ 2 := (pow_one p).symm.trans_lt (Nat.pow_lt_pow_right hp.one_lt (by decide))
  exact hlt.not_ge hle_card

/-- Every noncommutative group of order `p ^ 3` ($p$ prime) is centrally indecomposable. -/
theorem isCentrallyIndecomposable_of_natCard_eq_prime_cube {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] (hcard : Nat.card G = p ^ 3) (hnc : ¬ IsMulCommutative G) :
    IsCentrallyIndecomposable G := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  rw [isCentrallyIndecomposable_iff_not_exists_sup_eq_top_and_commute]
  rintro ⟨A, B, hA, hB, hsup, hcomm⟩
  -- Step 1: the index identity gives p^3 ≤ |A| * |B|.
  have hcard_mul := natCard_mul_inf_of_sup_eq_top_of_commute hsup hcomm
  have hinf_pos : 1 ≤ Nat.card ↥(A ⊓ B) := Nat.card_pos
  have hmul_ge : p ^ 3 ≤ Nat.card ↥A * Nat.card ↥B := by
    rw [← hcard]
    calc Nat.card G = Nat.card G * 1 := (mul_one _).symm
      _ ≤ Nat.card G * Nat.card ↥(A ⊓ B) := Nat.mul_le_mul_left _ hinf_pos
      _ = Nat.card ↥A * Nat.card ↥B := hcard_mul
  -- Step 2: neither factor can have order p^2 (else it is central), nor both ≤ p.
  rcases card_eq_prime_sq_or_le_prime_of_lt_top hp hcard hA with hA2 | hAle
  · exact not_sup_eq_top_and_commute_of_card_eq_prime_sq hcard hnc hA2 hsup hcomm
  · rcases card_eq_prime_sq_or_le_prime_of_lt_top hp hcard hB with hB2 | hBle
    · exact not_sup_eq_top_and_commute_of_card_eq_prime_sq hcard hnc hB2
        ((sup_comm (a := B) (b := A)).trans hsup) (fun b hb a ha ↦ (hcomm a ha b hb).symm)
    · have hle_sq : Nat.card ↥A * Nat.card ↥B ≤ p ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul hAle hBle
      have hsq_lt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide)
      exact hsq_lt.not_ge (hmul_ge.trans hle_sq)

/-- A group admitting two proper subgroups `A < ⊤` and `B < ⊤` with `A ⊔ B = ⊤` and elementwise
commutation is not centrally indecomposable. -/
theorem not_isCentrallyIndecomposable_of_sup_eq_top_and_commute {G : Type*} [Group G]
    {A B : Subgroup G} (hA : A < ⊤) (hB : B < ⊤) (hsup : A ⊔ B = ⊤)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    ¬ IsCentrallyIndecomposable G := by
  rw [isCentrallyIndecomposable_iff_not_exists_sup_eq_top_and_commute]
  exact fun h ↦ h ⟨A, B, hA, hB, hsup, hcomm⟩

/-- A group admitting two proper subgroups `A < ⊤` and `B < ⊤` with
`(A : Set G) * (B : Set G) = Set.univ` and elementwise commutation is not centrally
indecomposable. -/
theorem not_isCentrallyIndecomposable_of_coe_mul_eq_univ_and_commute {G : Type*} [Group G]
    {A B : Subgroup G} (hA : A < ⊤) (hB : B < ⊤)
    (hmul : (A : Set G) * (B : Set G) = Set.univ)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    ¬ IsCentrallyIndecomposable G := by
  rw [isCentrallyIndecomposable_iff_not_exists_coe_mul_eq_univ_and_commute]
  exact fun h ↦ h ⟨A, B, hA, hB, hmul, hcomm⟩

/-- The direct product `G₁ × G₂` of two nontrivial groups is never centrally indecomposable. -/
theorem not_isCentrallyIndecomposable_prod (G₁ G₂ : Type*) [Group G₁] [Group G₂]
    [Nontrivial G₁] [Nontrivial G₂] : ¬ IsCentrallyIndecomposable (G₁ × G₂) := by
  have hlt1 : (MonoidHom.inl G₁ G₂).range < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    obtain ⟨g₂, hg₂⟩ := exists_ne (1 : G₂)
    have hmem : ((1 : G₁), g₂) ∈ (MonoidHom.inl G₁ G₂).range := htop.symm ▸ trivial
    obtain ⟨a, ha⟩ := hmem
    exact hg₂ (congrArg Prod.snd ha).symm
  have hlt2 : (MonoidHom.inr G₁ G₂).range < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    obtain ⟨g₁, hg₁⟩ := exists_ne (1 : G₁)
    have hmem : (g₁, (1 : G₂)) ∈ (MonoidHom.inr G₁ G₂).range := htop.symm ▸ trivial
    obtain ⟨b, hb⟩ := hmem
    exact hg₁ (congrArg Prod.fst hb).symm
  refine not_isCentrallyIndecomposable_of_sup_eq_top_and_commute hlt1 hlt2 ?_ ?_
  · rw [Subgroup.eq_top_iff']
    rintro ⟨g₁, g₂⟩
    have hprod : (g₁, g₂) = (g₁, 1) * (1, g₂) := Prod.ext (mul_one g₁).symm (one_mul g₂).symm
    rw [hprod]
    exact Subgroup.mul_mem_sup ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change Commute (a, (1 : G₂)) ((1 : G₁), b)
    exact Prod.ext (by simp) (by simp)

/-- The central square `(G × G) ⧸ Subgroup.closure { p : G × G | ∃ z ∈ Z, p = (z, z⁻¹) }`
along any proper central subgroup `Z < ⊤` (`Z ≤ Subgroup.center G`) is never centrally
indecomposable. -/
theorem not_isCentrallyIndecomposable_centralSquare {G : Type*} [Group G]
    {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) (hZ_lt : Z < ⊤) :
    have : (Subgroup.closure { p : G × G | ∃ z ∈ Z, p = (z, z⁻¹) }).Normal :=
      Subgroup.normal_of_le_center <|
        (Subgroup.closure_le (Subgroup.center (G × G))).mpr fun _ ⟨_, hz, hp⟩ ↦
          hp ▸ (Subgroup.center_prod (G := G) (H := G)).symm ▸
            ⟨hZ hz, (Subgroup.center G).inv_mem (hZ hz)⟩
    ¬ IsCentrallyIndecomposable
      ((G × G) ⧸ Subgroup.closure { p : G × G | ∃ z ∈ Z, p = (z, z⁻¹) }) := by
  let N : Subgroup (G × G) := Subgroup.closure { p : G × G | ∃ z ∈ Z, p = (z, z⁻¹) }
  have : N.Normal := Subgroup.normal_of_le_center <|
    (Subgroup.closure_le (Subgroup.center (G × G))).mpr fun _ ⟨_, hz, hp⟩ ↦
      hp ▸ (Subgroup.center_prod (G := G) (H := G)).symm ▸
        ⟨hZ hz, (Subgroup.center G).inv_mem (hZ hz)⟩
  let q : G × G →* (G × G) ⧸ N := QuotientGroup.mk' N
  let inlQ : G →* (G × G) ⧸ N := q.comp (MonoidHom.inl G G)
  let inrQ : G →* (G × G) ⧸ N := q.comp (MonoidHom.inr G G)
  have hN_le : N ≤ Z.prod Z := (Subgroup.closure_le _).mpr fun _ ⟨_, hz, hp⟩ ↦
    hp ▸ ⟨hz, Z.inv_mem hz⟩
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ Z := by
    by_contra hall
    push Not at hall
    exact hZ_lt.ne ((Subgroup.eq_top_iff' Z).mpr hall)
  have hlt1 : inlQ.range < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    obtain ⟨a, ha⟩ : inrQ g ∈ inlQ.range := htop.symm ▸ trivial
    have hker : (a⁻¹, g) ∈ q.ker := by
      have hprod : (a⁻¹, g) = (a, 1)⁻¹ * (1, g) := by simp
      rw [MonoidHom.mem_ker, hprod, map_mul, map_inv]
      change (inlQ a)⁻¹ * inrQ g = 1
      rw [ha, inv_mul_cancel]
    rw [QuotientGroup.ker_mk'] at hker
    exact hg (hN_le hker).2
  have hlt2 : inrQ.range < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    obtain ⟨b, hb⟩ : inlQ g ∈ inrQ.range := htop.symm ▸ trivial
    have hker : (g, b⁻¹) ∈ q.ker := by
      have hprod : (g, b⁻¹) = (1, b)⁻¹ * (g, 1) := by simp
      rw [MonoidHom.mem_ker, hprod, map_mul, map_inv]
      change (inrQ b)⁻¹ * inlQ g = 1
      rw [hb, inv_mul_cancel]
    rw [QuotientGroup.ker_mk'] at hker
    exact hg (hN_le hker).1
  refine not_isCentrallyIndecomposable_of_sup_eq_top_and_commute hlt1 hlt2 ?_ ?_
  · rw [Subgroup.eq_top_iff']
    intro x
    obtain ⟨⟨g₁, g₂⟩, rfl⟩ := QuotientGroup.mk'_surjective N x
    have hprod : (g₁, g₂) = (g₁, 1) * (1, g₂) := Prod.ext (mul_one g₁).symm (one_mul g₂).symm
    change q (g₁, g₂) ∈ inlQ.range ⊔ inrQ.range
    rw [hprod, map_mul]
    exact Subgroup.mul_mem_sup ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change Commute (q (a, 1)) (q (1, b))
    exact (show Commute (a, (1 : G)) ((1 : G), b) from by ext <;> simp).map q

end Permanence

/-! ### 4. Concrete Witnesses -/

section Witnesses

private lemma not_isMulCommutative_quaternionGroup_two :
    ¬ IsMulCommutative (QuaternionGroup 2) := by
  intro h
  have hne : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by
    rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
    decide
  exact hne (@mul_comm' _ _ h _ _)

private lemma zpowers_lt_top_of_orderOf_lt {G : Type*} [Group G] {g : G}
    (h : orderOf g < Nat.card G) : Subgroup.zpowers g < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hcard := congrArg (fun S : Subgroup G ↦ Nat.card ↥S) htop
  rw [Nat.card_zpowers, Subgroup.card_top] at hcard
  omega

/-- Positive witness: the cyclic group of prime order `Multiplicative (ZMod 3)` is centrally
indecomposable. -/
theorem isCentrallyIndecomposable_multiplicative_zmod_three :
    IsCentrallyIndecomposable (Multiplicative (ZMod 3)) := by
  refine isCentrallyIndecomposable_of_natCard_prime ?_
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  decide

/-- Positive witness: the quaternion group `QuaternionGroup 2` of order $8$ is centrally
indecomposable. -/
theorem isCentrallyIndecomposable_quaternionGroup_two :
    IsCentrallyIndecomposable (QuaternionGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isCentrallyIndecomposable_of_natCard_eq_prime_cube (p := 2)
    (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; decide)
    not_isMulCommutative_quaternionGroup_two

/-- Positive witness: the dihedral group `DihedralGroup 4` of order $8$ is noncommutative of
order $2^3$, hence centrally indecomposable. -/
theorem isCentrallyIndecomposable_dihedralGroup_four :
    IsCentrallyIndecomposable (DihedralGroup 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine isCentrallyIndecomposable_of_natCard_eq_prime_cube (p := 2)
    (by rw [DihedralGroup.nat_card]; decide) ?_
  intro h
  have hne : (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1 := by
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
    decide
  exact hne (@mul_comm' _ _ h _ _)

/-- Negative witness: `Multiplicative (ZMod 3) × Multiplicative (ZMod 3)` is not centrally
indecomposable. -/
theorem not_isCentrallyIndecomposable_multiplicative_zmod_three_prod :
    ¬ IsCentrallyIndecomposable (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) :=
  not_isCentrallyIndecomposable_prod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))

/-- Negative witness: the dihedral group `DihedralGroup 2` ($V_4 \cong C_2 \times C_2$) of
order $4$ is not centrally indecomposable. -/
theorem not_isCentrallyIndecomposable_dihedralGroup_two :
    ¬ IsCentrallyIndecomposable (DihedralGroup 2) := by
  have hr_sq : (DihedralGroup.r (1 : ZMod 2) : DihedralGroup 2) ^ 2 = 1 := by decide
  have hr_ne : (DihedralGroup.r (1 : ZMod 2) : DihedralGroup 2) ≠ 1 := by decide
  have hsr_sq : (DihedralGroup.sr (0 : ZMod 2) : DihedralGroup 2) ^ 2 = 1 := by decide
  have hsr_ne : (DihedralGroup.sr (0 : ZMod 2) : DihedralGroup 2) ≠ 1 := by decide
  have hcomm_eq : (DihedralGroup.r (1 : ZMod 2) : DihedralGroup 2) * DihedralGroup.sr 0 =
      DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide
  have hprod : (DihedralGroup.sr (1 : ZMod 2) : DihedralGroup 2) =
      DihedralGroup.r 1 * DihedralGroup.sr 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let r1 : DihedralGroup 2 := DihedralGroup.r 1
  let sr0 : DihedralGroup 2 := DihedralGroup.sr 0
  let A : Subgroup (DihedralGroup 2) := Subgroup.zpowers r1
  let B : Subgroup (DihedralGroup 2) := Subgroup.zpowers sr0
  have hcardD : Nat.card (DihedralGroup 2) = 4 := by
    rw [DihedralGroup.nat_card]
  have hA_lt : A < ⊤ :=
    zpowers_lt_top_of_orderOf_lt (by rw [orderOf_eq_prime hr_sq hr_ne, hcardD]; omega)
  have hB_lt : B < ⊤ :=
    zpowers_lt_top_of_orderOf_lt (by rw [orderOf_eq_prime hsr_sq hsr_ne, hcardD]; omega)
  have hcomm : Commute r1 sr0 := (commute_iff_eq r1 sr0).mpr hcomm_eq
  have hsup : A ⊔ B = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    cases x with
    | r i =>
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      · exact (A ⊔ B).one_mem
      · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers r1)
    | sr i =>
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers sr0)
      · rw [hprod]
        exact Subgroup.mul_mem_sup (Subgroup.mem_zpowers r1) (Subgroup.mem_zpowers sr0)
  refine not_isCentrallyIndecomposable_of_sup_eq_top_and_commute hA_lt hB_lt hsup
      fun a ha b hb ↦ ?_
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  exact (hcomm.zpow_left m).zpow_right n

/-- Negative witness: the central square of `QuaternionGroup 2` along its center is not centrally
indecomposable. -/
theorem not_isCentrallyIndecomposable_centralSquare_quaternionGroup_two :
    have : (Subgroup.closure { p : QuaternionGroup 2 × QuaternionGroup 2 |
        ∃ z ∈ Subgroup.center (QuaternionGroup 2), p = (z, z⁻¹) }).Normal :=
      Subgroup.normal_of_le_center <|
        (Subgroup.closure_le (Subgroup.center (QuaternionGroup 2 × QuaternionGroup 2))).mpr
          fun _ ⟨_, hz, hp⟩ ↦
            hp ▸ (Subgroup.center_prod (G := QuaternionGroup 2) (H := QuaternionGroup 2)).symm ▸
              ⟨hz, (Subgroup.center (QuaternionGroup 2)).inv_mem hz⟩
    ¬ IsCentrallyIndecomposable
      ((QuaternionGroup 2 × QuaternionGroup 2) ⧸
        Subgroup.closure { p : QuaternionGroup 2 × QuaternionGroup 2 |
          ∃ z ∈ Subgroup.center (QuaternionGroup 2), p = (z, z⁻¹) }) := by
  refine not_isCentrallyIndecomposable_centralSquare (le_refl _) ?_
  rw [lt_top_iff_ne_top, ne_eq, Subgroup.center_eq_top_iff]
  exact not_isMulCommutative_quaternionGroup_two

end Witnesses

end Group

end PaperLib
