/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.LinearAlgebra.Dimension.Finite

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Steinitz Exchange, Dedekind Modular Quotients, Codimension, Flags, and Linear Matroids

This module develops foundational results on linear span, subspace lattices, quotient isomorphisms,
subspace codimension, strict submodule flags, and finitary exchange matroids over modules and
vector spaces, proved unconditionally under standard Lean axioms:

1. **Steinitz Exchange**: Span invariance under single-step exchange
   (`PaperLib.LinearAlgebra.Span.steinitzExchange_span_eq`,
   `PaperLib.LinearAlgebra.Span.steinitzExchange_finset_insert_eq`) and iterated finite Steinitz
   exchange (`PaperLib.LinearAlgebra.Span.steinitzExchange_finset_card_le`,
   `PaperLib.LinearAlgebra.Span.steinitzExchange_finset_replacement`,
   `PaperLib.LinearAlgebra.Span.steinitzExchange_finset_eq_of_card_eq`) for finite linearly
   independent subsets inside the span of finite generating subsets over a `DivisionRing`,
   together with a `ℤ`-module counterexample
   (`PaperLib.LinearAlgebra.Span.steinitzExchange_fails_int_module`) showing Steinitz exchange
   fails over non-division rings.
2. **Disjoint Grassmann Dimension & Dedekind Modular Quotients**: Disjoint subspace dimension
   additivity (`PaperLib.LinearAlgebra.Span.grassmann_finrank_sup_of_disjoint`) and the Second
   Isomorphism / Dedekind modular quotient linear equivalences over arbitrary rings
   (`PaperLib.LinearAlgebra.Span.submoduleSecondIsomorphismLinearEquiv`,
   `PaperLib.LinearAlgebra.Span.dedekindModularIso`,
   `PaperLib.LinearAlgebra.Span.dedekindModularChainIso`).
3. **Subspace Codimension & Subadditivity**: Codimension
   `PaperLib.LinearAlgebra.Span.submoduleCodim`, rank–codimension complementarity, antitonicity,
   Grassmann codimension identity, binary subadditivity
   (`PaperLib.LinearAlgebra.Span.submoduleCodim_inf_le_add`), and iterated finite intersection
   subadditivity (`PaperLib.LinearAlgebra.Span.submoduleCodim_finset_inf_le_sum`).
4. **Strict Subspace Flags**: Index lower bounds and length bounds on strictly increasing chains of
   subspaces (`PaperLib.LinearAlgebra.Span.strictMono_flag_finrank_ge`,
   `PaperLib.LinearAlgebra.Span.strictMono_flag_length_le_finrank`).
5. **Finitary Span Closure & Linear Matroids**: The algebraic closure operator
   `PaperLib.LinearAlgebra.Span.spanClosureOperator` over any `Semiring`, the canonical finitary
   linear matroid `PaperLib.LinearAlgebra.Span.spanMatroid` over any `DivisionRing` via
   `IndepMatroid.ofFinitaryCardAugment`, identification of matroid closure with
   `spanClosureOperator` and basis exchange
   (`PaperLib.LinearAlgebra.Span.spanClosure_finitaryExchangeMatroid`), and minimal spanning vs.
   maximal independent duality (`PaperLib.LinearAlgebra.Span.minimalSpanning_iff_isBase`,
   `PaperLib.LinearAlgebra.Span.maximalIndependent_iff_isBase`,
   `PaperLib.LinearAlgebra.Span.minimalSpanning_iff_maximalIndependent`).

## Main definitions

* `PaperLib.LinearAlgebra.Span.submoduleSecondIsomorphismLinearEquiv`: canonical `R`-linear
  equivalence `(U ⊔ V) ⧸ comap (U ⊔ V).subtype U ≃ₗ[R] V ⧸ comap V.subtype (U ⊓ V)`.
* `PaperLib.LinearAlgebra.Span.dedekindModularIso`: Dedekind modular quotient equivalence
  `(U ⊔ V) ⧸ comap (U ⊔ V).subtype U ≃ₗ[R] V ⧸ comap V.subtype U`.
* `PaperLib.LinearAlgebra.Span.dedekindModularChainIso`: chain modular equivalence
  `((U ⊔ V) ⊓ W) ⧸ comap _ U ≃ₗ[R] (V ⊓ W) ⧸ comap _ (U ⊓ V)` when `U ≤ W`.
* `PaperLib.LinearAlgebra.Span.submoduleCodim`: codimension `Module.finrank K (V ⧸ U)` of a
  subspace `U ≤ V`.
* `PaperLib.LinearAlgebra.Span.spanClosureOperator`: linear span `ClosureOperator (Set M)` over
  any `Semiring R`.
* `PaperLib.LinearAlgebra.Span.spanMatroid`: canonical finitary linear `Matroid V` over any
  `DivisionRing K`.

## Main results

* `PaperLib.LinearAlgebra.Span.steinitzExchange_span_eq`,
  `PaperLib.LinearAlgebra.Span.steinitzExchange_finset_insert_eq`: span invariance under
  single-step Steinitz exchange.
* `PaperLib.LinearAlgebra.Span.steinitzExchange_finset_card_le`,
  `PaperLib.LinearAlgebra.Span.steinitzExchange_finset_replacement`,
  `PaperLib.LinearAlgebra.Span.steinitzExchange_finset_eq_of_card_eq`: iterated finite Steinitz
  cardinality bound, basis-completion replacement, and equal-cardinality spanning criterion.
* `PaperLib.LinearAlgebra.Span.grassmann_finrank_sup_of_disjoint`,
  `PaperLib.LinearAlgebra.Span.submoduleSecondIsomorphismLinearEquiv_apply_inclusion`,
  `PaperLib.LinearAlgebra.Span.dedekindModularIso_apply_inclusion`: disjoint Grassmann additivity
  and inclusion evaluation formulas.
* `PaperLib.LinearAlgebra.Span.finrank_add_submoduleCodim`,
  `PaperLib.LinearAlgebra.Span.submoduleCodim_sup_add_inf`,
  `PaperLib.LinearAlgebra.Span.submoduleCodim_inf_le_add`,
  `PaperLib.LinearAlgebra.Span.submoduleCodim_finset_inf_le_sum`: codimension complementarity,
  Grassmann codimension identity, and binary and iterated subadditivity.
* `PaperLib.LinearAlgebra.Span.strictMono_flag_finrank_ge`,
  `PaperLib.LinearAlgebra.Span.strictMono_flag_length_le_finrank`: length bound `n ≤ finrank K V`
  on strictly increasing chains of `n + 1` subspaces.
* `PaperLib.LinearAlgebra.Span.spanClosureOperator_finitary`,
  `PaperLib.LinearAlgebra.Span.spanClosureOperator_exchange`,
  `PaperLib.LinearAlgebra.Span.spanMatroid_closure_eq`,
  `PaperLib.LinearAlgebra.Span.spanClosure_finitaryExchangeMatroid`,
  `PaperLib.LinearAlgebra.Span.minimalSpanning_iff_isBase`,
  `PaperLib.LinearAlgebra.Span.maximalIndependent_iff_isBase`,
  `PaperLib.LinearAlgebra.Span.minimalSpanning_iff_maximalIndependent`: finitary exchange closure
  operator and minimal-spanning / maximal-independent matroid duality.
* `PaperLib.LinearAlgebra.Span.steinitzExchange_fails_int_module`: failure of Steinitz exchange
  over the `ℤ`-module `ℤ`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. III, Sections
  1--2, 5, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [J. Oxley, *Matroid Theory*][oxley2011] (2011), Oxford University Press, Ch. 1--2,
  doi:10.1093/acprof:oso/9780198566946.001.0001, ISBN 978-0-19-856694-6.
* [S. Axler, *Linear Algebra Done Right*][axler2024] (2024), Undergraduate Texts in Mathematics, Ch.
  2--3, ISBN 978-3-031-41025-3.

## Tags

linear span, Steinitz exchange, Grassmann identity, Dedekind modularity, codimension, subspace
flag, linear matroid
-/

public section

namespace PaperLib.LinearAlgebra.Span

universe u v

/-! ### 1. Steinitz Exchange and Iterated Finite Replacement -/

section SteinitzExchange

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **Steinitz span invariance under exchange**: if `y ∈ span K (insert x s)` and
`y ∉ span K s`, then `insert y s` and `insert x s` span the exact same submodule. -/
theorem steinitzExchange_span_eq
    {s : Set V} {x y : V}
    (hy_mem : y ∈ Submodule.span K (insert x s))
    (hy_notMem : y ∉ Submodule.span K s) :
    Submodule.span K (insert y s) = Submodule.span K (insert x s) := by
  refine Submodule.span_eq_span ?_ ?_
  · exact Set.insert_subset hy_mem
      (Submodule.subset_span.trans (Submodule.span_mono (Set.subset_insert x s)))
  · exact Set.insert_subset (_root_.mem_span_insert_exchange hy_mem hy_notMem)
      (Submodule.subset_span.trans (Submodule.span_mono (Set.subset_insert y s)))

/-- Finite-set form of single-step Steinitz exchange. -/
theorem steinitzExchange_finset_insert_eq [DecidableEq V]
    {s : Finset V} {x y : V}
    (hy_mem : y ∈ Submodule.span K ((insert x s : Finset V) : Set V))
    (hy_notMem : y ∉ Submodule.span K (s : Set V)) :
    Submodule.span K ((insert y s : Finset V) : Set V) =
      Submodule.span K ((insert x s : Finset V) : Set V) := by
  rw [Finset.coe_insert, Finset.coe_insert]
  exact steinitzExchange_span_eq (by simpa only [Finset.coe_insert] using hy_mem) hy_notMem

private lemma linearIndependent_finset_erase_mem [DecidableEq V]
    {I : Finset V} {a : V} (ha : a ∉ I)
    (hIa : LinearIndependent K (fun x : ↥(insert a I) ↦ (x : V))) :
    LinearIndependent K (fun x : I ↦ (x : V)) ∧ a ∉ Submodule.span K (I : Set V) := by
  have hI : LinearIndependent K (fun x : I ↦ (x : V)) :=
    hIa.comp (fun x : I ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
      (fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy))
  have ha_notMem : a ∉ Submodule.span K (I : Set V) := by
    have hOn : LinearIndepOn K id (insert a (I : Set V)) := by
      refine hIa.comp (fun x : ↥(insert a (I : Set V)) ↦ ⟨x.1, ?_⟩)
        (fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy))
      rcases x.2 with hxa | hxI
      · rw [hxa]; exact Finset.mem_insert_self a I
      · exact Finset.mem_insert_of_mem hxI
    exact ((linearIndepOn_id_insert (K := K) (x := a) (s := (I : Set V)) ha).mp hOn).2
  exact ⟨hI, ha_notMem⟩

private lemma steinitzExchange_finset_step_notMem [DecidableEq V]
    {I T S : Finset V} {a : V}
    (ha : a ∉ I)
    (ha_notMem : a ∉ Submodule.span K (I : Set V))
    (hTS : T ⊆ S)
    (hdisj : Disjoint I T)
    (hTcard : T.card = S.card - I.card)
    (hspan : Submodule.span K ((I ∪ T : Finset V) : Set V) = Submodule.span K (S : Set V))
    (ha_mem_S : a ∈ Submodule.span K (S : Set V))
    (haT : a ∉ T) :
    (insert a I).card ≤ S.card ∧
      ∃ T' ⊆ S, Disjoint (insert a I) T' ∧ T'.card = S.card - (insert a I).card ∧
        Submodule.span K ((insert a I ∪ T' : Finset V) : Set V) =
          Submodule.span K (S : Set V) := by
  have ha_mem_IT : a ∈ Submodule.span K ((I ∪ T : Finset V) : Set V) := hspan ▸ ha_mem_S
  obtain ⟨f, _, hsum⟩ := Submodule.mem_span_finset.mp ha_mem_IT
  rw [Finset.sum_union hdisj] at hsum
  -- Step 1: Locate a pivot `b ∈ T` with nonzero coefficient `f b`.
  have hex_b : ∃ b ∈ T, f b ≠ 0 := by
    by_contra! hall
    have hzero : ∑ x ∈ T, f x • x = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by simp [hall b hb]
    rw [hzero, add_zero] at hsum
    refine ha_notMem (hsum ▸ ?_)
    exact Submodule.sum_mem (p := Submodule.span K (I : Set V)) fun x hx ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr hx))
  obtain ⟨b, hbT, hfb⟩ := hex_b
  have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨b, hbT⟩
  have hcard' : (insert a I).card ≤ S.card := by
    rw [Finset.card_insert_of_notMem ha]
    omega
  have hdisj' : Disjoint (insert a I) (T.erase b) := by
    rw [Finset.disjoint_insert_left]
    exact ⟨fun h ↦ haT (Finset.mem_of_mem_erase h),
      Finset.disjoint_of_subset_right (Finset.erase_subset b T) hdisj⟩
  have hTcard' : (T.erase b).card = S.card - (insert a I).card := by
    rw [Finset.card_erase_of_mem hbT, Finset.card_insert_of_notMem ha]
    omega
  refine ⟨hcard', T.erase b, (Finset.erase_subset b T).trans hTS, hdisj', hTcard', ?_⟩
  -- Step 2: Express `b` in `span K (insert a I ∪ T.erase b)` and prove span equality.
  let rest : V := ∑ x ∈ I, f x • x + ∑ y ∈ T.erase b, f y • y
  have ha_eq : a = f b • b + rest := by
    rw [← hsum, ← Finset.add_sum_erase T (fun y ↦ f y • y) hbT]
    simp only [rest]
    abel
  have hrest_mem :
      rest ∈ Submodule.span K ((insert a I ∪ T.erase b : Finset V) : Set V) := by
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.sum_mem
        (p := Submodule.span K ((insert a I ∪ T.erase b : Finset V) : Set V))
        fun x hx ↦ Submodule.smul_mem _ _ (Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_insert_of_mem hx))))
    · exact Submodule.sum_mem
        (p := Submodule.span K ((insert a I ∪ T.erase b : Finset V) : Set V))
        fun y hy ↦ Submodule.smul_mem _ _ (Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_union_right _ hy)))
  have hb_eq : b = (f b)⁻¹ • a + (-(f b)⁻¹) • rest := by
    rw [ha_eq, smul_add, smul_smul, inv_mul_cancel₀ hfb, one_smul, neg_smul]
    abel
  have hb_mem : b ∈ Submodule.span K ((insert a I ∪ T.erase b : Finset V) : Set V) := by
    have hcomb :
        (f b)⁻¹ • a + (-(f b)⁻¹) • rest ∈
          Submodule.span K ((insert a I ∪ T.erase b : Finset V) : Set V) := by
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
        (Submodule.smul_mem _ _ hrest_mem)
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_insert_self a I))
    rwa [← hb_eq] at hcomb
  rw [← hspan]
  refine Submodule.span_eq_span ?_ ?_
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_insert] at hv
    rcases hv with (rfl | hvI) | hvT
    · exact ha_mem_IT
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ hvI))
    · exact Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_of_mem_erase hvT)))
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_union] at hv
    rcases hv with hvI | hvT
    · exact Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_insert_of_mem hvI)))
    · by_cases hvb : v = b
      · exact hvb ▸ hb_mem
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvb, hvT⟩)))

private theorem steinitzExchange_finset_aux [DecidableEq V] (S : Finset V) :
    ∀ I : Finset V,
      LinearIndependent K (fun x : I ↦ (x : V)) →
      (I : Set V) ⊆ Submodule.span K (S : Set V) →
      I.card ≤ S.card ∧
        ∃ T ⊆ S, Disjoint I T ∧ T.card = S.card - I.card ∧
          Submodule.span K ((I ∪ T : Finset V) : Set V) = Submodule.span K (S : Set V) := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _ _
    refine ⟨Nat.zero_le _, S, Finset.Subset.refl S, Finset.disjoint_empty_left S,
      (Nat.sub_zero S.card).symm, ?_⟩
    rw [Finset.empty_union]
  | @insert a I ha ih =>
    intro hIa hIaS
    obtain ⟨hI, ha_notMem⟩ := linearIndependent_finset_erase_mem (K := K) ha hIa
    have hIS : (I : Set V) ⊆ Submodule.span K (S : Set V) :=
      (Finset.coe_subset.mpr (Finset.subset_insert a I)).trans hIaS
    obtain ⟨hcard, T, hTS, hdisj, hTcard, hspan⟩ := ih hI hIS
    have ha_mem_S : a ∈ Submodule.span K (S : Set V) :=
      hIaS (Finset.mem_coe.mpr (Finset.mem_insert_self a I))
    by_cases haT : a ∈ T
    · have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨a, haT⟩
      have hcard' : (insert a I).card ≤ S.card := by
        rw [Finset.card_insert_of_notMem ha]
        omega
      refine ⟨hcard', T.erase a, (Finset.erase_subset a T).trans hTS, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase a T, Finset.disjoint_of_subset_right
          (Finset.erase_subset a T) hdisj⟩
      · rw [Finset.card_erase_of_mem haT, Finset.card_insert_of_notMem ha]
        omega
      · have hunion : insert a I ∪ T.erase a = I ∪ T := by
          ext v
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ((rfl | hv) | ⟨_, hv⟩)
            · exact Or.inr haT
            · exact Or.inl hv
            · exact Or.inr hv
          · rintro (hv | hv)
            · exact Or.inl (Or.inr hv)
            · by_cases hva : v = a
              · exact Or.inl (Or.inl hva)
              · exact Or.inr ⟨hva, hv⟩
        rw [hunion, hspan]
    · exact steinitzExchange_finset_step_notMem ha ha_notMem hTS hdisj hTcard hspan ha_mem_S haT

/-- **Iterated finite Steinitz exchange (cardinality bound)**: if `I` is a finite linearly
independent subset contained in the span of a finite subset `S`, then `I.card ≤ S.card`. -/
theorem steinitzExchange_finset_card_le
    {I S : Finset V}
    (hI : LinearIndependent K (fun x : I ↦ (x : V)))
    (hIS : (I : Set V) ⊆ Submodule.span K (S : Set V)) :
    I.card ≤ S.card := by
  classical
  exact (steinitzExchange_finset_aux S I hI hIS).1

/-- **Iterated finite Steinitz exchange (replacement theorem)**: if `I` is a finite linearly
independent subset contained in the span of a finite subset `S`, then there exists `T ⊆ S`
disjoint from `I` of cardinality `S.card - I.card` such that `I ∪ T` spans the same submodule
as `S`. -/
theorem steinitzExchange_finset_replacement [DecidableEq V]
    {I S : Finset V}
    (hI : LinearIndependent K (fun x : I ↦ (x : V)))
    (hIS : (I : Set V) ⊆ Submodule.span K (S : Set V)) :
    ∃ T ⊆ S, Disjoint I T ∧ T.card = S.card - I.card ∧
      Submodule.span K ((I ∪ T : Finset V) : Set V) = Submodule.span K (S : Set V) :=
  (steinitzExchange_finset_aux S I hI hIS).2

/-- When a finite linearly independent set `I` contained in `span K S` has the same cardinality as
`S`, `I` already spans the same submodule as `S`. -/
theorem steinitzExchange_finset_eq_of_card_eq
    {I S : Finset V}
    (hI : LinearIndependent K (fun x : I ↦ (x : V)))
    (hIS : (I : Set V) ⊆ Submodule.span K (S : Set V))
    (hcard : I.card = S.card) :
    Submodule.span K (I : Set V) = Submodule.span K (S : Set V) := by
  classical
  obtain ⟨T, -, -, hTcard, hspan⟩ := steinitzExchange_finset_replacement hI hIS
  have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
  simpa [hT0] using hspan

end SteinitzExchange

/-! ### 2. Disjoint Grassmann Dimension and Dedekind Modular Quotients -/

section DisjointGrassmann

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- For disjoint finite-dimensional subspaces `U` and `W`, the dimension of `U ⊔ W` equals
`finrank K U + finrank K W`. -/
theorem grassmann_finrank_sup_of_disjoint
    {U W : Submodule K V} [Module.Finite K U] [Module.Finite K W]
    (hUW : Disjoint U W) :
    Module.finrank K ↥(U ⊔ W) = Module.finrank K U + Module.finrank K W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hUW.eq_bot, finrank_bot, add_zero] at h
  exact h

end DisjointGrassmann

section DedekindModularity

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private theorem comap_subtype_inf_right (U V : Submodule R M) :
    Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U =
      Submodule.comap V.subtype (U ⊓ V) := by
  ext x
  simp

private theorem comap_subtype_inf_eq (U V : Submodule R M) :
    Submodule.comap V.subtype (U ⊓ V) = Submodule.comap V.subtype U := by
  ext x
  simp

/-- **Second Isomorphism Theorem for submodules**: for any two submodules `U` and `V` of an
`R`-module `M`, `(U ⊔ V) ⧸ comap (U ⊔ V).subtype U ≃ₗ[R] V ⧸ comap V.subtype (U ⊓ V)`. -/
noncomputable def submoduleSecondIsomorphismLinearEquiv (U V : Submodule R M) :
    (↥(U ⊔ V) ⧸ Submodule.comap (U ⊔ V).subtype U) ≃ₗ[R]
      (↥V ⧸ Submodule.comap V.subtype (U ⊓ V)) := by
  refine (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq (U ⊔ V) (V ⊔ U) (sup_comm U V)) ?_).trans
    ((LinearMap.quotientInfEquivSupQuotient V U).symm.trans
      (Submodule.Quotient.equiv _ _ (LinearEquiv.refl R ↥V) ?_))
  · ext ⟨x, hx⟩
    simp [Submodule.mem_comap]
  · rw [comap_subtype_inf_right]
    exact Submodule.map_id _

/-- Evaluation of `submoduleSecondIsomorphismLinearEquiv` on an element `v ∈ V` viewed inside
`U ⊔ V`. -/
theorem submoduleSecondIsomorphismLinearEquiv_apply_inclusion
    (U V : Submodule R M) (v : V) :
    submoduleSecondIsomorphismLinearEquiv U V
        (Submodule.Quotient.mk (Submodule.inclusion (le_sup_right : V ≤ U ⊔ V) v)) =
      Submodule.Quotient.mk v := by
  dsimp only [submoduleSecondIsomorphismLinearEquiv, LinearEquiv.trans_apply,
    Submodule.Quotient.equiv_apply]
  rw [Submodule.mapQ_apply]
  have h1 :
      ((LinearEquiv.ofEq (U ⊔ V) (V ⊔ U) (sup_comm U V)).toLinearMap
        (Submodule.inclusion (le_sup_right : V ≤ U ⊔ V) v)) =
        Submodule.inclusion (le_sup_left : V ≤ V ⊔ U) v := rfl
  rw [h1, LinearMap.quotientInfEquivSupQuotient_symm_apply_left V U _ v.2, Submodule.mapQ_apply]
  rfl

/-- **Dedekind modular quotient isomorphism**: for any two submodules `U` and `V` of an
`R`-module `M`, `(U ⊔ V) ⧸ comap (U ⊔ V).subtype U ≃ₗ[R] V ⧸ comap V.subtype U`. -/
noncomputable def dedekindModularIso (U V : Submodule R M) :
    (↥(U ⊔ V) ⧸ Submodule.comap (U ⊔ V).subtype U) ≃ₗ[R]
      (↥V ⧸ Submodule.comap V.subtype U) :=
  (submoduleSecondIsomorphismLinearEquiv U V).trans
    (Submodule.Quotient.equiv _ _ (LinearEquiv.refl R ↥V)
      (by rw [comap_subtype_inf_eq]; exact Submodule.map_id _))

/-- Evaluation of `dedekindModularIso` on an element `v ∈ V` viewed inside `U ⊔ V`. -/
@[simp]
theorem dedekindModularIso_apply_inclusion (U V : Submodule R M) (v : V) :
    dedekindModularIso U V
        (Submodule.Quotient.mk (Submodule.inclusion (le_sup_right : V ≤ U ⊔ V) v)) =
      Submodule.Quotient.mk v := by
  dsimp only [dedekindModularIso, LinearEquiv.trans_apply, Submodule.Quotient.equiv_apply]
  rw [submoduleSecondIsomorphismLinearEquiv_apply_inclusion, Submodule.mapQ_apply]
  rfl

/-- Modular quotient isomorphism for a chain `U ≤ W`:
`((U ⊔ V) ⊓ W) ⧸ comap ((U ⊔ V) ⊓ W).subtype U ≃ₗ[R] (V ⊓ W) ⧸ comap (V ⊓ W).subtype (U ⊓ V)`. -/
noncomputable def dedekindModularChainIso
    {U V W : Submodule R M} (hUW : U ≤ W) :
    (↥((U ⊔ V) ⊓ W) ⧸ Submodule.comap ((U ⊔ V) ⊓ W).subtype U) ≃ₗ[R]
      (↥(V ⊓ W) ⧸ Submodule.comap (V ⊓ W).subtype (U ⊓ V)) := by
  have hmod : (U ⊔ V) ⊓ W = U ⊔ (V ⊓ W) := sup_inf_assoc_of_le V hUW
  refine (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq ((U ⊔ V) ⊓ W) (U ⊔ (V ⊓ W)) hmod)
    ?_).trans ((submoduleSecondIsomorphismLinearEquiv U (V ⊓ W)).trans
      (Submodule.Quotient.equiv _ _ (LinearEquiv.refl R ↥(V ⊓ W)) ?_))
  · ext ⟨x, hx⟩
    simp [Submodule.mem_comap]
  · change Submodule.map LinearMap.id _ = _
    rw [Submodule.map_id]
    ext ⟨x, hx⟩
    simp [Submodule.mem_comap]

end DedekindModularity

/-! ### 3. Subspace Codimension and Iterated Subadditivity -/

section SubspaceCodim

variable (K : Type u) {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Codimension of a subspace `U` in `V` over a division ring `K`, defined as the dimension of the
quotient vector space `V ⧸ U`. -/
@[expose] noncomputable def submoduleCodim (U : Submodule K V) : ℕ :=
  Module.finrank K (V ⧸ U)

/-- The full subspace `⊤` has codimension `0`. -/
@[simp]
theorem submoduleCodim_top :
    submoduleCodim K (⊤ : Submodule K V) = 0 :=
  Module.finrank_zero_of_subsingleton

/-- The zero subspace `⊥` has codimension equal to `finrank K V`. -/
@[simp]
theorem submoduleCodim_bot :
    submoduleCodim K (⊥ : Submodule K V) = Module.finrank K V :=
  (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq

variable {K}

/-- Rank–codimension complementarity: `finrank K U + submoduleCodim K U = finrank K V`. -/
theorem finrank_add_submoduleCodim [Module.Finite K V] (U : Submodule K V) :
    Module.finrank K U + submoduleCodim K U = Module.finrank K V := by
  rw [add_comm]
  exact Submodule.finrank_quotient_add_finrank U

/-- Symmetric form of rank–codimension complementarity:
`submoduleCodim K U + finrank K U = finrank K V`. -/
theorem submoduleCodim_add_finrank [Module.Finite K V] (U : Submodule K V) :
    submoduleCodim K U + Module.finrank K U = Module.finrank K V := by
  rw [add_comm]
  exact finrank_add_submoduleCodim U

/-- Codimension of any subspace is bounded by the dimension of the ambient finite-dimensional space.
-/
theorem submoduleCodim_le_finrank [Module.Finite K V] (U : Submodule K V) :
    submoduleCodim K U ≤ Module.finrank K V := by
  have h := finrank_add_submoduleCodim U
  omega

/-- Codimension is antitone with respect to subspace inclusion: if `U ≤ W`, then
`submoduleCodim K W ≤ submoduleCodim K U`. -/
@[gcongr]
theorem submoduleCodim_anti [Module.Finite K V] {U W : Submodule K V} (hUW : U ≤ W) :
    submoduleCodim K W ≤ submoduleCodim K U := by
  have h1 := finrank_add_submoduleCodim U
  have h2 := finrank_add_submoduleCodim W
  have hle : Module.finrank K U ≤ Module.finrank K W := Submodule.finrank_mono hUW
  omega

/-- **Grassmann identity for codimension**:
`submoduleCodim K (U ⊔ W) + submoduleCodim K (U ⊓ W) = submoduleCodim K U + submoduleCodim K W`. -/
theorem submoduleCodim_sup_add_inf [Module.Finite K V] (U W : Submodule K V) :
    submoduleCodim K (U ⊔ W) + submoduleCodim K (U ⊓ W) =
      submoduleCodim K U + submoduleCodim K W := by
  have hsup := finrank_add_submoduleCodim (U ⊔ W)
  have hinf := finrank_add_submoduleCodim (U ⊓ W)
  have hU := finrank_add_submoduleCodim U
  have hW := finrank_add_submoduleCodim W
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

/-- **Binary subadditivity of codimension**:
`submoduleCodim K (U ⊓ W) ≤ submoduleCodim K U + submoduleCodim K W`. -/
theorem submoduleCodim_inf_le_add [Module.Finite K V] (U W : Submodule K V) :
    submoduleCodim K (U ⊓ W) ≤ submoduleCodim K U + submoduleCodim K W := by
  have h := submoduleCodim_sup_add_inf U W
  omega

/-- **Iterated multi-subspace codimension subadditivity**: for any finite family of subspaces
`U : ι → Submodule K V`, `submoduleCodim K (s.inf U) ≤ ∑ i ∈ s, submoduleCodim K (U i)`. -/
theorem submoduleCodim_finset_inf_le_sum
    {ι : Type*} [Module.Finite K V] (s : Finset ι) (U : ι → Submodule K V) :
    submoduleCodim K (s.inf U) ≤ ∑ i ∈ s, submoduleCodim K (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    have hbin := submoduleCodim_inf_le_add (U a) (s.inf U)
    omega

end SubspaceCodim

/-! ### 4. Strict Subspace Flags -/

section StrictFlags

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Along any strictly increasing chain `f : Fin (n + 1) → Submodule K V` in a finite-dimensional
vector space, the `i`-th subspace has dimension at least `i`. -/
theorem strictMono_flag_finrank_ge [Module.Finite K V]
    {n : ℕ} (f : Fin (n + 1) → Submodule K V) (hf : StrictMono f) (i : Fin (n + 1)) :
    (i : ℕ) ≤ Module.finrank K (f i) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
    have hlt_fin : (⟨k, hk'⟩ : Fin (n + 1)) < ⟨k + 1, hk⟩ := Nat.lt_succ_self k
    have hlt_dim : Module.finrank K (f ⟨k, hk'⟩) < Module.finrank K (f ⟨k + 1, hk⟩) :=
      Submodule.finrank_lt_finrank_of_lt (hf hlt_fin)
    have hih := ih hk'
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hih hlt_dim)

/-- **Strict subspace flag length bound**: any strictly increasing chain
`f : Fin (n + 1) → Submodule K V` of subspaces in a finite-dimensional vector space `V` satisfies
`n ≤ Module.finrank K V`. -/
theorem strictMono_flag_length_le_finrank [Module.Finite K V]
    {n : ℕ} (f : Fin (n + 1) → Submodule K V) (hf : StrictMono f) :
    n ≤ Module.finrank K V := by
  have h1 := strictMono_flag_finrank_ge f hf ⟨n, Nat.lt_succ_self n⟩
  have h2 : Module.finrank K (f ⟨n, Nat.lt_succ_self n⟩) ≤ Module.finrank K V :=
    Submodule.finrank_le _
  exact h1.trans h2

end StrictFlags

/-! ### 5. Finitary Span Closure, Canonical Linear Matroid, and Duality -/

section SpanClosureOperator

variable (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] [Module R M]

/-- The linear span closure operator on `Set M` over an arbitrary semiring `R`. -/
@[expose] def spanClosureOperator : ClosureOperator (Set M) where
  toFun s := (Submodule.span R s : Set M)
  monotone' _ _ hst := Submodule.span_mono hst
  le_closure' _ := Submodule.subset_span
  idempotent' s := by
    rw [Submodule.span_eq]

/-- Evaluation of `spanClosureOperator R M`. -/
theorem spanClosureOperator_apply (s : Set M) :
    spanClosureOperator R M s = (Submodule.span R s : Set M) :=
  rfl

/-- Monotonicity of `spanClosureOperator R M`. -/
theorem spanClosureOperator_mono :
    Monotone (spanClosureOperator R M) :=
  (spanClosureOperator R M).monotone

/-- Extensivity of `spanClosureOperator R M`: `s ⊆ spanClosureOperator R M s`. -/
theorem spanClosureOperator_extensivity (s : Set M) :
    s ⊆ spanClosureOperator R M s :=
  (spanClosureOperator R M).le_closure s

/-- Idempotence of `spanClosureOperator R M`. -/
theorem spanClosureOperator_idempotent (s : Set M) :
    spanClosureOperator R M (spanClosureOperator R M s) = spanClosureOperator R M s :=
  (spanClosureOperator R M).idempotent s

/-- Closed sets of `spanClosureOperator R M` are subsets equal to their own linear span. -/
@[simp]
theorem spanClosureOperator_isClosed_iff (s : Set M) :
    (spanClosureOperator R M).IsClosed s ↔ (Submodule.span R s : Set M) = s :=
  Iff.rfl

end SpanClosureOperator

section SpanClosureFinitary

/-- **Finitary (algebraic) property of `spanClosureOperator`**: an element lies in
`spanClosureOperator R M s` if and only if it lies in `spanClosureOperator R M t` for some finite
subset `t : Finset M` of `s`. -/
theorem spanClosureOperator_finitary {R : Type u} {M : Type v}
    [Semiring R] [AddCommMonoid M] [Module R M] (s : Set M) (x : M) :
    x ∈ spanClosureOperator R M s ↔
      ∃ t : Finset M, (t : Set M) ⊆ s ∧ x ∈ spanClosureOperator R M (t : Set M) := by
  rw [spanClosureOperator_apply, SetLike.mem_coe]
  exact ⟨Submodule.mem_span_finite_of_mem_span,
    fun ⟨t, hts, hxt⟩ ↦ Submodule.span_mono hts hxt⟩

/-- Mac Lane–Steinitz exchange property for `spanClosureOperator K V` over a division ring `K`. -/
theorem spanClosureOperator_exchange {K : Type u} {V : Type v}
    [DivisionRing K] [AddCommGroup V] [Module K V] {s : Set V} {x y : V}
    (hy_mem : y ∈ spanClosureOperator K V (insert x s))
    (hy_notMem : y ∉ spanClosureOperator K V s) :
    x ∈ spanClosureOperator K V (insert y s) :=
  _root_.mem_span_insert_exchange hy_mem hy_notMem

end SpanClosureFinitary

section SpanMatroid

variable (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **Canonical linear matroid** on a vector space `V` over a division ring `K`, whose ground set
is `Set.univ` and whose independent sets are linearly independent subsets of `V`. -/
@[expose] noncomputable def spanMatroid : Matroid V :=
  (IndepMatroid.ofFinitaryCardAugment
    (E := Set.univ)
    (Indep := fun I : Set V ↦ LinearIndependent K (fun x : I ↦ (x : V)))
    (indep_empty := linearIndependent_empty_type)
    (indep_subset := fun _ _ hJ hIJ ↦
      hJ.comp (Set.inclusion hIJ) (Set.inclusion_injective hIJ))
    (indep_aug := by
      intro I J hI hIfin hJ hJfin hlt
      by_cases hJI : J ⊆ Submodule.span K I
      · exfalso
        have hJ₀ : LinearIndependent K (fun x : hJfin.toFinset ↦ (x : V)) :=
          hJ.comp (fun x : hJfin.toFinset ↦ ⟨x.1, hJfin.mem_toFinset.mp x.2⟩)
            (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        have hJI₀ : (hJfin.toFinset : Set V) ⊆ Submodule.span K (hIfin.toFinset : Set V) := by
          simpa using hJI
        have hcard := steinitzExchange_finset_card_le hJ₀ hJI₀
        rw [← Set.ncard_eq_toFinset_card J hJfin, ← Set.ncard_eq_toFinset_card I hIfin] at hcard
        exact absurd hlt (not_lt.mpr hcard)
      · obtain ⟨e, heJ, he_notMem⟩ := Set.not_subset.mp hJI
        have heI : e ∉ I := fun heI ↦ he_notMem (Submodule.subset_span heI)
        have hOn : LinearIndepOn K id I := by
          simpa only [LinearIndepOn, id_eq] using hI
        exact ⟨e, heJ, heI, hOn.id_insert he_notMem⟩)
    (indep_compact := by
      intro I hI
      rw [linearIndependent_iff_finset_linearIndependent]
      intro s
      have hJ : LinearIndependent K (fun x : (Subtype.val '' (s : Set I)) ↦ (x : V)) :=
        hI (Subtype.val '' (s : Set I)) (Subtype.coe_image_subset I s)
          (s.finite_toSet.image Subtype.val)
      refine hJ.comp (fun x : s ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩) ?_
      intro _ _ hxy
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj hxy)))
    (subset_ground := fun _ _ ↦ Set.subset_univ _)).matroid

/-- The ground set of `spanMatroid K V` is `Set.univ`. -/
@[simp]
theorem spanMatroid_ground :
    (spanMatroid K V).E = Set.univ :=
  rfl

/-- Independent sets of `spanMatroid K V` are precisely linearly independent subsets of `V`. -/
@[simp]
theorem spanMatroid_indep_iff (I : Set V) :
    (spanMatroid K V).Indep I ↔ LinearIndependent K (fun x : I ↦ (x : V)) :=
  Iff.rfl

/-- `spanMatroid K V` is a finitary matroid. -/
theorem spanMatroid_finitary :
    (spanMatroid K V).Finitary := by
  dsimp only [spanMatroid]
  infer_instance

variable {K V} in
private theorem spanMatroid_closure_eq_of_indep
    {I : Set V} (hI : (spanMatroid K V).Indep I) :
    (spanMatroid K V).closure I = (Submodule.span K I : Set V) := by
  ext x
  rw [hI.mem_closure_iff', spanMatroid_ground]
  simp only [Set.mem_univ, true_and, SetLike.mem_coe]
  by_cases hxI : x ∈ I
  · exact ⟨fun _ ↦ Submodule.subset_span hxI, fun _ _ ↦ hxI⟩
  · rw [spanMatroid_indep_iff] at hI ⊢
    have hins := linearIndepOn_id_insert (K := K) (x := x) (s := I) hxI
    simp only [LinearIndepOn, id_eq, hI, true_and] at hins
    rw [hins]
    tauto

/-- The matroid closure operator of `spanMatroid K V` coincides with linear span. -/
@[simp]
theorem spanMatroid_closure_eq (s : Set V) :
    (spanMatroid K V).closure s = (Submodule.span K s : Set V) := by
  obtain ⟨I, hI⟩ := (spanMatroid K V).exists_isBasis s
  have hclI : (spanMatroid K V).closure I = (Submodule.span K I : Set V) :=
    spanMatroid_closure_eq_of_indep hI.indep
  have hspan : Submodule.span K I = Submodule.span K s := by
    refine le_antisymm (Submodule.span_mono hI.subset) (Submodule.span_le.mpr ?_)
    intro x hx
    exact hclI ▸ hI.subset_closure hx
  rw [← hI.closure_eq_closure, hclI, hspan]

/-- The matroid closure of `spanMatroid K V` equals `spanClosureOperator K V`. -/
theorem spanMatroid_closure_eq_spanClosureOperator (s : Set V) :
    (spanMatroid K V).closure s = spanClosureOperator K V s :=
  spanMatroid_closure_eq K V s

/-- Bases of `spanMatroid K V` are precisely linearly independent spanning subsets of `V`. -/
theorem spanMatroid_isBase_iff (B : Set V) :
    (spanMatroid K V).IsBase B ↔
      LinearIndependent K (fun x : B ↦ (x : V)) ∧ Submodule.span K B = ⊤ := by
  rw [Matroid.isBase_iff_indep_closure_eq, spanMatroid_indep_iff, spanMatroid_closure_eq,
    spanMatroid_ground]
  simp only [Set.ext_iff, SetLike.mem_coe, Set.mem_univ, iff_true, Submodule.eq_top_iff']

/-- **Finitary Exchange Matroid Structure of Linear Span**: `spanMatroid K V` is finitary, its
independent sets are linearly independent subsets, its closure equals `spanClosureOperator K V`,
and its bases satisfy Steinitz basis exchange. -/
theorem spanClosure_finitaryExchangeMatroid :
    (spanMatroid K V).Finitary ∧
      (∀ I : Set V, (spanMatroid K V).Indep I ↔
        LinearIndependent K (fun x : I ↦ (x : V))) ∧
      (∀ s : Set V, (spanMatroid K V).closure s = spanClosureOperator K V s) ∧
      (∀ B₁ B₂ : Set V, ∀ e : V,
        (spanMatroid K V).IsBase B₁ → (spanMatroid K V).IsBase B₂ → e ∈ B₁ \ B₂ →
          ∃ y ∈ B₂ \ B₁, (spanMatroid K V).IsBase (insert y (B₁ \ {e}))) :=
  ⟨spanMatroid_finitary K V, spanMatroid_indep_iff K V,
    spanMatroid_closure_eq_spanClosureOperator K V,
    fun _ _ _ hB₁ hB₂ he ↦ hB₁.exchange hB₂ he⟩

variable {K V}

/-- **Minimal generating sets are matroid bases**: `B` is a minimal spanning subset of `V` if and
only if `B` is a base of `spanMatroid K V`. -/
theorem minimalSpanning_iff_isBase (B : Set V) :
    Minimal (fun S : Set V ↦ Submodule.span K S = ⊤) B ↔
      (spanMatroid K V).IsBase B := by
  constructor
  · rintro ⟨hBspan, hBmin⟩
    obtain ⟨I, hIB⟩ := (spanMatroid K V).exists_isBasis B
    have hIspan : Submodule.span K I = ⊤ := by
      have hcl : (spanMatroid K V).closure I = (spanMatroid K V).closure B := hIB.closure_eq_closure
      rw [spanMatroid_closure_eq, spanMatroid_closure_eq, hBspan] at hcl
      simpa [Set.ext_iff, Submodule.eq_top_iff'] using hcl
    have hBI : B ⊆ I := hBmin hIspan hIB.subset
    have heq : B = I := Set.Subset.antisymm hBI hIB.subset
    rw [spanMatroid_isBase_iff]
    exact ⟨heq ▸ (spanMatroid_indep_iff K V I).mp hIB.indep, hBspan⟩
  · intro hB
    rw [spanMatroid_isBase_iff] at hB
    refine ⟨hB.2, fun S hSspan hSB ↦ ?_⟩
    have hSbase : (spanMatroid K V).IsBase S := by
      rw [spanMatroid_isBase_iff]
      exact ⟨hB.1.comp (Set.inclusion hSB) (Set.inclusion_injective hSB), hSspan⟩
    have hBbase : (spanMatroid K V).IsBase B := (spanMatroid_isBase_iff K V B).mpr hB
    exact (hSbase.eq_of_subset_indep hBbase.indep hSB).ge

/-- **Maximal independent sets are matroid bases**: `B` is a maximal linearly independent subset
of `V` if and only if `B` is a base of `spanMatroid K V`. -/
theorem maximalIndependent_iff_isBase (B : Set V) :
    Maximal (fun I : Set V ↦ LinearIndependent K (fun x : I ↦ (x : V))) B ↔
      (spanMatroid K V).IsBase B :=
  Iff.rfl

/-- **Minimal generating set vs. maximal independent subset duality**: a subset `B ⊆ V` is a
minimal generating set of `V` if and only if it is a maximal linearly independent subset of `V`. -/
theorem minimalSpanning_iff_maximalIndependent (B : Set V) :
    Minimal (fun S : Set V ↦ Submodule.span K S = ⊤) B ↔
      Maximal (fun I : Set V ↦ LinearIndependent K (fun x : I ↦ (x : V))) B :=
  (minimalSpanning_iff_isBase B).trans (maximalIndependent_iff_isBase B).symm

end SpanMatroid

/-! ### 6. Counterexample and Sanity Examples -/

section CounterexamplesAndExamples

/-- **`ℤ`-module counterexample to Steinitz exchange over non-division rings**: in the `ℤ`-module
`ℤ`, `2 ∈ span ℤ {2}` while `1 ∉ span ℤ {2}`; hence taking `s = ∅`, `x = 1`, and `y = 2`, we have
`2 ∈ span ℤ (insert 1 ∅)` and `2 ∉ span ℤ ∅`, yet `1 ∉ span ℤ (insert 2 ∅)`. -/
theorem steinitzExchange_fails_int_module :
    (2 : ℤ) ∈ Submodule.span ℤ ({(2 : ℤ)} : Set ℤ) ∧
    (1 : ℤ) ∉ Submodule.span ℤ ({(2 : ℤ)} : Set ℤ) ∧
    (2 : ℤ) ∈ Submodule.span ℤ (insert (1 : ℤ) (∅ : Set ℤ)) ∧
    (2 : ℤ) ∉ Submodule.span ℤ (∅ : Set ℤ) ∧
    (1 : ℤ) ∉ Submodule.span ℤ (insert (2 : ℤ) (∅ : Set ℤ)) := by
  have h2_mem : (2 : ℤ) ∈ Submodule.span ℤ ({(2 : ℤ)} : Set ℤ) :=
    Submodule.subset_span (Set.mem_singleton (2 : ℤ))
  have h1_notMem : (1 : ℤ) ∉ Submodule.span ℤ ({(2 : ℤ)} : Set ℤ) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    change a * 2 = 1 at ha
    omega
  have h2_mem_ins : (2 : ℤ) ∈ Submodule.span ℤ (insert (1 : ℤ) (∅ : Set ℤ)) := by
    have h21 : (2 : ℤ) • (1 : ℤ) = 2 := rfl
    rw [← h21]
    exact Submodule.smul_mem _ (2 : ℤ) (Submodule.subset_span (Set.mem_insert (1 : ℤ) ∅))
  have h2_notMem_empty : (2 : ℤ) ∉ Submodule.span ℤ (∅ : Set ℤ) := by simp
  have h1_notMem_ins : (1 : ℤ) ∉ Submodule.span ℤ (insert (2 : ℤ) (∅ : Set ℤ)) := by
    rw [Submodule.mem_span_insert]
    rintro ⟨a, z, hz, ha⟩
    rw [Submodule.span_empty, Submodule.mem_bot] at hz
    subst hz
    change (1 : ℤ) = a * 2 + 0 at ha
    omega
  exact ⟨h2_mem, h1_notMem, h2_mem_ins, h2_notMem_empty, h1_notMem_ins⟩

private lemma disjoint_span_singleton_of_coord_eq_zero {ι : Type*}
    {u v : ι → ℚ} (i : ι) (hu : u i ≠ 0) (hv : v i = 0) :
    Disjoint (Submodule.span ℚ ({u} : Set (ι → ℚ)))
      (Submodule.span ℚ ({v} : Set (ι → ℚ))) := by
  rw [Submodule.disjoint_def]
  intro x hxu hxv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxu
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxv
  have hcoord : b * v i = a * u i := congr_fun hb i
  rw [hv, mul_zero] at hcoord
  have ha : a = 0 := (mul_eq_zero.mp hcoord.symm).resolve_right hu
  simp [ha]

-- Non-vacuity and sharpness sanity examples on `ℚ³` and `ℚ²`.
example :
    ∃ U W : Submodule ℚ (Fin 3 → ℚ),
      U ⊓ W ≠ ⊥ ∧
      Module.finrank ℚ U = 2 ∧
      Module.finrank ℚ W = 2 ∧
      Module.finrank ℚ ↥(U ⊓ W) = 1 ∧
      Module.finrank ℚ ↥(U ⊔ W) = 3 ∧
      Module.finrank ℚ ↥(U ⊔ W) + Module.finrank ℚ ↥(U ⊓ W) =
        Module.finrank ℚ U + Module.finrank ℚ W := by
  let e₀ : Fin 3 → ℚ := ![1, 0, 0]
  let e₁ : Fin 3 → ℚ := ![0, 1, 0]
  let e₂ : Fin 3 → ℚ := ![0, 0, 1]
  let U : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ ({e₀, e₁} : Set (Fin 3 → ℚ))
  let W : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ ({e₁, e₂} : Set (Fin 3 → ℚ))
  have he₀ : e₀ ≠ 0 := by decide
  have he₁ : e₁ ≠ 0 := by decide
  have he₂ : e₂ ≠ 0 := by decide
  have hU_eq : U = Submodule.span ℚ {e₀} ⊔ Submodule.span ℚ {e₁} :=
    Submodule.span_insert e₀ {e₁}
  have hW_eq : W = Submodule.span ℚ {e₁} ⊔ Submodule.span ℚ {e₂} :=
    Submodule.span_insert e₁ {e₂}
  have hdisj01 : Disjoint (Submodule.span ℚ {e₀}) (Submodule.span ℚ {e₁}) :=
    disjoint_span_singleton_of_coord_eq_zero 0 one_ne_zero rfl
  have hdisj12 : Disjoint (Submodule.span ℚ {e₁}) (Submodule.span ℚ {e₂}) :=
    disjoint_span_singleton_of_coord_eq_zero 1 one_ne_zero rfl
  have hdimU : Module.finrank ℚ U = 2 := by
    rw [hU_eq, grassmann_finrank_sup_of_disjoint hdisj01,
      finrank_span_singleton he₀, finrank_span_singleton he₁]
  have hdimW : Module.finrank ℚ W = 2 := by
    rw [hW_eq, grassmann_finrank_sup_of_disjoint hdisj12,
      finrank_span_singleton he₁, finrank_span_singleton he₂]
  have hinf_eq : U ⊓ W = Submodule.span ℚ {e₁} := by
    refine le_antisymm ?_
      (le_inf (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (Set.mem_insert_of_mem e₀ (Set.mem_singleton e₁)))))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.subset_span (Set.mem_insert e₁ {e₂})))))
    intro x ⟨hxU, hxW⟩
    change x ∈ U at hxU
    change x ∈ W at hxW
    rw [hU_eq, Submodule.mem_sup] at hxU
    obtain ⟨u, hu, v, hv, rfl⟩ := hxU
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [hW_eq, Submodule.mem_sup] at hxW
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := hxW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
    have ha : a = 0 := by
      have h0 := congr_fun hsum.symm 0
      simpa [e₀, e₁, e₂] using h0
    rw [ha, zero_smul, zero_add]
    exact Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_singleton e₁))
  have hdimInf : Module.finrank ℚ ↥(U ⊓ W) = 1 := by
    rw [hinf_eq, finrank_span_singleton he₁]
  have hneBot : U ⊓ W ≠ ⊥ := by
    rw [hinf_eq]
    exact Submodule.span_singleton_eq_bot.not.mpr he₁
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hdimSup : Module.finrank ℚ ↥(U ⊔ W) = 3 := by omega
  exact ⟨U, W, hneBot, hdimU, hdimW, hdimInf, hdimSup, hgr⟩

example :
    ∃ f : Fin 4 → Submodule ℚ (Fin 3 → ℚ),
      StrictMono f ∧ 3 = Module.finrank ℚ (Fin 3 → ℚ) := by
  let e₀ : Fin 3 → ℚ := ![1, 0, 0]
  let e₁ : Fin 3 → ℚ := ![0, 1, 0]
  let f : Fin 4 → Submodule ℚ (Fin 3 → ℚ)
    | ⟨0, _⟩ => ⊥
    | ⟨1, _⟩ => Submodule.span ℚ {e₀}
    | ⟨2, _⟩ => Submodule.span ℚ ({e₀, e₁} : Set (Fin 3 → ℚ))
    | ⟨3, _⟩ => ⊤
  have he₀ : e₀ ≠ 0 := by decide
  have h01 : f 0 < f 1 := by
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have := congrArg (fun S : Submodule ℚ (Fin 3 → ℚ) ↦ Module.finrank ℚ S) h
    simp only [f, finrank_bot, finrank_span_singleton he₀] at this
    omega
  have h12 : f 1 < f 2 := by
    refine lt_of_le_of_ne
      (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert e₀ {e₁}))) fun h ↦ ?_
    have he₁_mem : e₁ ∈ f 2 :=
      Submodule.subset_span (Set.mem_insert_of_mem e₀ (Set.mem_singleton e₁))
    rw [← h] at he₁_mem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he₁_mem
    have h1 := congr_fun ha 1
    simp [e₀, e₁] at h1
  have h23 : f 2 < f 3 := by
    refine lt_of_le_of_ne le_top fun h ↦ ?_
    have he₂_mem : (![0, 0, 1] : Fin 3 → ℚ) ∈ f 3 := Submodule.mem_top
    rw [← h] at he₂_mem
    rw [Submodule.mem_span_insert] at he₂_mem
    obtain ⟨a, z, hz, hz_eq⟩ := he₂_mem
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have h2 := congr_fun hz_eq 2
    dsimp only [e₀, e₁] at h2
    norm_num at h2
  have hf : StrictMono f := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact h01
    · exact h12
    · exact h23
  exact ⟨f, hf, (Module.finrank_fin_fun ℚ (n := 3)).symm⟩

example :
    (∃ U₁ U₂ : Submodule ℚ (Fin 2 → ℚ),
      submoduleCodim ℚ (U₁ ⊓ U₂) = submoduleCodim ℚ U₁ + submoduleCodim ℚ U₂) ∧
    (∃ W₁ W₂ : Submodule ℚ (Fin 2 → ℚ),
      submoduleCodim ℚ (W₁ ⊓ W₂) < submoduleCodim ℚ W₁ + submoduleCodim ℚ W₂) := by
  let e₀ : Fin 2 → ℚ := ![1, 0]
  let e₁ : Fin 2 → ℚ := ![0, 1]
  let U₁ : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {e₀}
  let U₂ : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {e₁}
  have he₀ : e₀ ≠ 0 := by decide
  have he₁ : e₁ ≠ 0 := by decide
  have hdimV : Module.finrank ℚ (Fin 2 → ℚ) = 2 := Module.finrank_fin_fun ℚ (n := 2)
  have hcodim1 : submoduleCodim ℚ U₁ = 1 := by
    have h := finrank_add_submoduleCodim U₁
    rw [finrank_span_singleton he₀, hdimV] at h
    omega
  have hcodim2 : submoduleCodim ℚ U₂ = 1 := by
    have h := finrank_add_submoduleCodim U₂
    rw [finrank_span_singleton he₁, hdimV] at h
    omega
  have hinf_bot : U₁ ⊓ U₂ = ⊥ :=
    (disjoint_span_singleton_of_coord_eq_zero (u := e₀) (v := e₁) 0 one_ne_zero rfl).eq_bot
  refine ⟨⟨U₁, U₂, ?_⟩, ⟨U₁, U₁, ?_⟩⟩
  · rw [hinf_bot, submoduleCodim_bot, hdimV, hcodim1, hcodim2]
  · rw [inf_idem, hcodim1]
    omega

example :
    ∃ I S T : Finset (Fin 2 → ℚ),
      LinearIndependent ℚ (fun x : I ↦ (x : Fin 2 → ℚ)) ∧
      (I : Set (Fin 2 → ℚ)) ⊆ Submodule.span ℚ (S : Set (Fin 2 → ℚ)) ∧
      T ⊆ S ∧ Disjoint I T ∧ T.card = S.card - I.card ∧
      Submodule.span ℚ ((I ∪ T : Finset (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) =
        Submodule.span ℚ (S : Set (Fin 2 → ℚ)) := by
  let v : Fin 2 → ℚ := ![1, 1]
  let e₀ : Fin 2 → ℚ := ![1, 0]
  let e₁ : Fin 2 → ℚ := ![0, 1]
  have hv_ne : v ≠ 0 := by decide
  let I : Finset (Fin 2 → ℚ) := {v}
  let S : Finset (Fin 2 → ℚ) := {e₀, e₁}
  have hI : LinearIndependent ℚ (fun x : I ↦ (x : Fin 2 → ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hsum : g x • (x : Fin 2 → ℚ) = 0 := by
      have hs : (∑ y : I, g y • (y : Fin 2 → ℚ)) = g x • (x : Fin 2 → ℚ) := by
        refine Finset.sum_eq_single x (fun y _ hy ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
        exfalso
        exact hy (Subtype.ext ((Finset.mem_singleton.mp y.2).trans
          (Finset.mem_singleton.mp x.2).symm))
      exact hs ▸ hg
    have hxv : (x : Fin 2 → ℚ) = v := Finset.mem_singleton.mp x.2
    exact (smul_eq_zero.mp (hxv ▸ hsum)).resolve_right hv_ne
  have hv_mem : v ∈ Submodule.span ℚ (S : Set (Fin 2 → ℚ)) := by
    have hv_eq : v = e₀ + e₁ := by ext i; fin_cases i <;> norm_num [v, e₀, e₁]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.subset_span (by simp [S]))
      (Submodule.subset_span (by simp [S]))
  have hIS : (I : Set (Fin 2 → ℚ)) ⊆ Submodule.span ℚ (S : Set (Fin 2 → ℚ)) := by
    simpa [I] using hv_mem
  obtain ⟨T, hTS, hdisj, hTcard, hspan⟩ := steinitzExchange_finset_replacement hI hIS
  exact ⟨I, S, T, hI, hIS, hTS, hdisj, hTcard, hspan⟩

end CounterexamplesAndExamples

end PaperLib.LinearAlgebra.Span
