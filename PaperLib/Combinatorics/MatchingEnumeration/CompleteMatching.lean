/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.CentralBinomial
public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.Data.Nat.Choose.Sum

/-!
# Perfect Matchings, Submatching Intersections, and Double-Factorial Ratios on Complete Graphs

This module develops exact enumeration, intersection-moment, Bonferroni inclusion-exclusion, and
double-factorial / Wallis central-binomial asymptotic ratio estimates for perfect matchings on
complete graphs `⊤ : SimpleGraph V`.

## Main declarations

* `SimpleGraph.IsEdgeMatching.mono_subset`, `SimpleGraph.IsEdgeMatching.biUnion_eq_univ`,
  `SimpleGraph.perfectMatchingEdgeFinset`, `SimpleGraph.perfectMatchingEdgeFinset_def`,
  `SimpleGraph.mem_perfectMatchingEdgeFinset_mk_iff`,
  `SimpleGraph.isEdgeMatching_perfectMatchingEdgeFinset`,
  `SimpleGraph.existsUnique_partner_of_edgeMatchings_top`,
  `SimpleGraph.perfectMatchingEquivEdgeMatchings`,
  `SimpleGraph.perfectMatchingEquivEdgeMatchings_apply_coe`,
  `SimpleGraph.mem_perfectMatchingEquivEdgeMatchings_mk_iff`,
  `SimpleGraph.perfectMatchingEquivEdgeMatchings_symm_val_eq_iff`: bundled equivalence between
  `TauCeti.PerfectMatching V` and
  `{M : Finset (Sym2 V) // M ∈ (⊤ : SimpleGraph V).edgeMatchings m}`
  when `Fintype.card V = 2 * m`.
* `SimpleGraph.card_edgeMatchings_top_of_card_eq`, `SimpleGraph.edgeMatchingCount_top_of_card_eq`,
  `SimpleGraph.perfectMatchingCount_top_of_even`, `SimpleGraph.perfectMatchingCount_top_eq_ite`,
  `SimpleGraph.card_edgeMatchings_top_fin`, `SimpleGraph.edgeMatchingCount_top_fin`,
  `SimpleGraph.perfectMatchingCount_top_fin`: exact `(2 * m - 1)‼` and parity formulas.
* `SimpleGraph.edgeMatchingExtensionEquiv`, `SimpleGraph.card_filter_subset_edgeMatchings_top`,
  `SimpleGraph.card_filter_subset_edgeMatchings_top_of_subset`: bijection and exact count
  `(2 * m - 2 * k - 1)‼` of perfect matchings extending a fixed `k`-edge matching `M₀`.
* `SimpleGraph.sum_choose_inter_edgeMatchings_top`,
  `SimpleGraph.sum_descFactorial_inter_edgeMatchings_top`,
  `SimpleGraph.card_filter_card_inter_eq_eq_alternating`,
  `SimpleGraph.card_filter_card_inter_eq_le_bonferroni`,
  `SimpleGraph.bonferroni_le_card_filter_card_inter_eq`,
  `SimpleGraph.card_filter_card_inter_eq_div_le_bonferroni`,
  `SimpleGraph.bonferroni_div_le_card_filter_card_inter_eq`,
  `SimpleGraph.card_filter_card_inter_eq_real_le`, `SimpleGraph.card_filter_card_inter_eq_le`,
  `SimpleGraph.card_filter_card_inter_eq_div_le`: intersection moments, inclusion-exclusion, and
  Bonferroni bounds for `#(M₁ ∩ M)`.
* `Nat.two_mul_factorial_eq_doubleFactorial_mul`, `Nat.two_mul_choose_mul_factorial`,
  `Nat.two_mul_choose_div_two_pow_eq`, `Nat.choose_mul_doubleFactorial_div_eq`,
  `Nat.descFactorial_mul_doubleFactorial_div_eq`, `Nat.strictAnti_two_mul_choose_div_two_pow`,
  `Nat.one_le_two_mul_choose_div_two_pow_ratio`,
  `Nat.inv_two_pow_mul_factorial_le_choose_mul_doubleFactorial_div`,
  `Nat.two_mul_choose_div_two_pow_ratio_lt_sqrt`,
  `Nat.sqrt_lt_two_mul_choose_div_two_pow_ratio`, `Nat.inv_two_mul_choose_div_two_pow_lt_sqrt`,
  `Nat.two_mul_choose_div_two_pow_ratio_lt_sqrt_pi`,
  `Nat.choose_mul_doubleFactorial_div_lt_sqrt_pi`, `Nat.choose_mul_doubleFactorial_div_lt_sqrt`,
  `Nat.two_mul_choose_div_two_pow_ratio_lt_one_add_half_div`,
  `Nat.two_mul_choose_div_two_pow_ratio_lt_one_add_div`,
  `Nat.two_mul_choose_div_two_pow_ratio_lt_one_add_of_two_mul_le`: double-factorial /
  central-binomial identities and Wallis ratio estimates.
* `SimpleGraph.sum_choose_inter_edgeMatchings_top_div_eq`,
  `SimpleGraph.sum_descFactorial_inter_edgeMatchings_top_div_eq`,
  `SimpleGraph.inv_two_pow_le_sum_descFactorial_inter_edgeMatchings_top_div`,
  `SimpleGraph.sum_descFactorial_inter_edgeMatchings_top_div_lt`,
  `SimpleGraph.card_filter_card_inter_eq_div_lt_sqrt_pi`,
  `SimpleGraph.card_filter_card_inter_eq_div_lt_sqrt`,
  `SimpleGraph.perfectMatchingCount_top_fin_four`,
  `SimpleGraph.perfectMatchingCount_top_fin_three`,
  `SimpleGraph.completeMatching_fin_four_inter_witnesses`,
  `SimpleGraph.doubleFactorial_ratio_witness_three_one`: normalized matching intersection bounds
  and concrete witnesses on `K_4`, `K_3`, and `m = 3`.
-/

public section

open scoped Finset Nat

namespace SimpleGraph

/-! ### 1. Equivalence with `TauCeti.PerfectMatching` and Exact Counts on `K_{2m}` -/

section PerfectMatchingEquiv

variable {V : Type*}

/-- Any subset of an `ℓ`-edge matching of `G` is a `#M₀`-edge matching of `G`. -/
theorem IsEdgeMatching.mono_subset {G : SimpleGraph V} {ℓ : ℕ} {M₀ M : Finset (Sym2 V)}
    (hM : G.IsEdgeMatching ℓ M) (hsub : M₀ ⊆ M) : G.IsEdgeMatching #M₀ M₀ :=
  ⟨hM.1.mono hsub, rfl⟩

/-- A `2 * m`-vertex edge matching of `G` covers every vertex of `V` when
`Fintype.card V = 2 * m`. -/
theorem IsEdgeMatching.biUnion_eq_univ [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {M : Finset (Sym2 V)} (hcard : Fintype.card V = 2 * m) (hM : G.IsEdgeMatching m M) :
    M.biUnion Sym2.toFinset = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [(isEdgeMatching_iff_isKMatching.mp hM).card_biUnion, hcard]

/-- The edge finset `{s(a, D.val a) | a : V}` induced by a `TauCeti.PerfectMatching V`. -/
def perfectMatchingEdgeFinset [Fintype V] [DecidableEq V]
    (D : TauCeti.PerfectMatching V) :
    Finset (Sym2 V) :=
  Finset.univ.image fun a ↦ s(a, D.val a)

/-- Definitional unfolding of `SimpleGraph.perfectMatchingEdgeFinset`. -/
theorem perfectMatchingEdgeFinset_def [Fintype V] [DecidableEq V]
    (D : TauCeti.PerfectMatching V) :
    perfectMatchingEdgeFinset D = Finset.univ.image fun a ↦ s(a, D.val a) := by rfl

/-- Membership of an unordered pair `s(a, b)` in `perfectMatchingEdgeFinset D` is
`D.val a = b`. -/
@[simp, grind =]
theorem mem_perfectMatchingEdgeFinset_mk_iff [Fintype V] [DecidableEq V]
    (D : TauCeti.PerfectMatching V) (a b : V) :
    s(a, b) ∈ perfectMatchingEdgeFinset D ↔ D.val a = b := by
  rw [perfectMatchingEdgeFinset_def, Finset.mem_image]
  refine ⟨?_, fun h ↦ ⟨a, Finset.mem_univ a, by rw [h]⟩⟩
  rintro ⟨x, _, hx⟩
  rcases Sym2.eq_iff.mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact D.apply_apply x

/-- The edge finset `perfectMatchingEdgeFinset D` induced by a `TauCeti.PerfectMatching V` is an
`m`-edge matching of `⊤ : SimpleGraph V` when `Fintype.card V = 2 * m`. -/
theorem isEdgeMatching_perfectMatchingEdgeFinset [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) (D : TauCeti.PerfectMatching V) :
    (⊤ : SimpleGraph V).IsEdgeMatching m (perfectMatchingEdgeFinset D) := by
  have hdisj :
      ∀ ⦃e₁⦄, e₁ ∈ perfectMatchingEdgeFinset D →
      ∀ ⦃e₂⦄, e₂ ∈ perfectMatchingEdgeFinset D →
      e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset := by
    intro e₁ h₁ e₂ h₂ hne
    rw [perfectMatchingEdgeFinset_def] at h₁ h₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp h₂
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    have e₁_eq : s(a₁, D.val a₁) = s(v, D.val v) := by
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv₁) with rfl | rfl
      · rfl
      · rw [D.apply_apply, Sym2.eq_swap]
    have e₂_eq : s(a₂, D.val a₂) = s(v, D.val v) := by
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv₂) with rfl | rfl
      · rfl
      · rw [D.apply_apply, Sym2.eq_swap]
    exact hne (e₁_eq.trans e₂_eq.symm)
  refine isEdgeMatching_iff_card.mpr ⟨fun e he ↦ ?_, hdisj, ?_⟩
  · rw [perfectMatchingEdgeFinset_def] at he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    simp [(D.apply_ne a).symm]
  · have hcov : (perfectMatchingEdgeFinset D).biUnion Sym2.toFinset = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun a ↦ Finset.mem_biUnion.mpr
        ⟨s(a, D.val a), by rw [perfectMatchingEdgeFinset_def]; exact
          Finset.mem_image_of_mem _ (Finset.mem_univ a),
          Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩
    have htwo : ∑ e ∈ perfectMatchingEdgeFinset D, #e.toFinset =
        2 * #(perfectMatchingEdgeFinset D) := by
      rw [Finset.sum_congr rfl fun e he ↦ ?_, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [perfectMatchingEdgeFinset_def] at he
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      exact Sym2.card_toFinset_of_not_isDiag _ (by simpa using (D.apply_ne a).symm)
    have hsum : ∑ e ∈ perfectMatchingEdgeFinset D, #e.toFinset = 2 * m := by
      rw [← Finset.card_biUnion hdisj, hcov, Finset.card_univ, hcard]
    omega

/-- In an `m`-edge matching `M` of `⊤ : SimpleGraph V` with `Fintype.card V = 2 * m`, every
vertex `a` has a unique partner `b` with `s(a, b) ∈ M`. -/
theorem existsUnique_partner_of_edgeMatchings_top [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M : Finset (Sym2 V)}
    (hM : M ∈ (⊤ : SimpleGraph V).edgeMatchings m) (a : V) :
    ∃! b : V, s(a, b) ∈ M := by
  have hMe := mem_edgeMatchings_iff.mp hM
  have hMc := isEdgeMatching_iff_card.mp hMe
  have ha : a ∈ M.biUnion Sym2.toFinset := by
    rw [hMe.biUnion_eq_univ hcard]; exact Finset.mem_univ a
  obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.mp ha
  induction e using Sym2.ind with
  | _ x y =>
    have hxy_ne : x ≠ y := (top_adj x y).mp (hMc.1 _ he)
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hae) with rfl | rfl
    · refine ⟨y, he, fun b hb ↦ ?_⟩
      by_contra hne
      have hene : s(a, b) ≠ s(a, y) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
        · exact hne h
        · exact hxy_ne h
      exact Finset.disjoint_left.mp (hMc.2.1 hb he hene)
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
    · have he' : s(a, x) ∈ M := by rwa [Sym2.eq_swap] at he
      refine ⟨x, he', fun b hb ↦ ?_⟩
      by_contra hne
      have hene : s(a, b) ≠ s(x, a) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
        · exact hxy_ne h.symm
        · exact hne h
      exact Finset.disjoint_left.mp (hMc.2.1 hb he hene)
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))

/-- Bundled equivalence between `TauCeti.PerfectMatching V` and
`{M : Finset (Sym2 V) // M ∈ (⊤ : SimpleGraph V).edgeMatchings m}`
when `Fintype.card V = 2 * m`. -/
noncomputable def perfectMatchingEquivEdgeMatchings [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) :
    TauCeti.PerfectMatching V ≃
      {M : Finset (Sym2 V) // M ∈ (⊤ : SimpleGraph V).edgeMatchings m} where
  toFun D := ⟨perfectMatchingEdgeFinset D,
    mem_edgeMatchings_iff.mpr (isEdgeMatching_perfectMatchingEdgeFinset hcard D)⟩
  invFun M :=
    let f : V → V := fun a ↦
      (existsUnique_partner_of_edgeMatchings_top hcard M.2 a).exists.choose
    have hf_mem : ∀ a, s(a, f a) ∈ M.1 := fun a ↦
      (existsUnique_partner_of_edgeMatchings_top hcard M.2 a).exists.choose_spec
    have hf_inv : Function.Involutive f := fun a ↦
      (existsUnique_partner_of_edgeMatchings_top hcard M.2 (f a)).unique
        (hf_mem (f a)) (by rw [Sym2.eq_swap]; exact hf_mem a)
    have hf_ne : ∀ a, f a ≠ a := fun a heq ↦ by
      have hadj := (isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp M.2)).1 _ (hf_mem a)
      rw [heq] at hadj
      exact (top_adj a a).mp hadj rfl
    TauCeti.PerfectMatching.mk ⟨f, f, hf_inv, hf_inv⟩ hf_inv hf_ne
  left_inv D := by
    refine Subtype.ext (Equiv.ext fun a ↦ ?_)
    dsimp only
    rw [TauCeti.PerfectMatching.val_mk]
    exact ((mem_perfectMatchingEdgeFinset_mk_iff D a _).mp
      (existsUnique_partner_of_edgeMatchings_top hcard
        (mem_edgeMatchings_iff.mpr
          (isEdgeMatching_perfectMatchingEdgeFinset hcard D)) a).exists.choose_spec).symm
  right_inv M := by
    refine Subtype.ext (Finset.ext fun e ↦ ?_)
    induction e using Sym2.ind with
    | _ x y =>
      dsimp only
      rw [mem_perfectMatchingEdgeFinset_mk_iff, TauCeti.PerfectMatching.val_mk]
      dsimp only [Equiv.coe_fn_mk]
      have hx := existsUnique_partner_of_edgeMatchings_top hcard M.2 x
      exact ⟨fun h ↦ h ▸ hx.exists.choose_spec, fun h ↦ hx.unique hx.exists.choose_spec h⟩

/-- Underlying finset of `SimpleGraph.perfectMatchingEquivEdgeMatchings`. -/
theorem perfectMatchingEquivEdgeMatchings_apply_coe [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) (D : TauCeti.PerfectMatching V) :
    (perfectMatchingEquivEdgeMatchings hcard D : Finset (Sym2 V)) =
      perfectMatchingEdgeFinset D := by rfl

/-- Membership characterization for `SimpleGraph.perfectMatchingEquivEdgeMatchings`. -/
@[simp, grind =]
theorem mem_perfectMatchingEquivEdgeMatchings_mk_iff [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) (D : TauCeti.PerfectMatching V) (a b : V) :
    s(a, b) ∈ (perfectMatchingEquivEdgeMatchings hcard D : Finset (Sym2 V)) ↔ D.val a = b := by
  rw [perfectMatchingEquivEdgeMatchings_apply_coe, mem_perfectMatchingEdgeFinset_mk_iff]

/-- Partner characterization for the inverse of
`SimpleGraph.perfectMatchingEquivEdgeMatchings`. -/
@[simp]
theorem perfectMatchingEquivEdgeMatchings_symm_val_eq_iff [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m)
    (M : {M : Finset (Sym2 V) // M ∈ (⊤ : SimpleGraph V).edgeMatchings m}) (a b : V) :
    ((perfectMatchingEquivEdgeMatchings hcard).symm M).val a = b ↔
      s(a, b) ∈ (M : Finset (Sym2 V)) := by
  rw [← mem_perfectMatchingEquivEdgeMatchings_mk_iff hcard _ a b,
    (perfectMatchingEquivEdgeMatchings hcard).apply_symm_apply M]

/-- Exact cardinality of `(⊤ : SimpleGraph V).edgeMatchings m` when `Fintype.card V = 2 * m`. -/
theorem card_edgeMatchings_top_of_card_eq [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) :
    #((⊤ : SimpleGraph V).edgeMatchings m) = (2 * m - 1)‼ := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (perfectMatchingEquivEdgeMatchings hcard),
    TauCeti.card_perfectMatching V hcard]

/-- Exact `m`-edge matching count of `⊤ : SimpleGraph V` when `Fintype.card V = 2 * m`. -/
theorem edgeMatchingCount_top_of_card_eq [Fintype V] {m : ℕ} (hcard : Fintype.card V = 2 * m) :
    (⊤ : SimpleGraph V).edgeMatchingCount m = (2 * m - 1)‼ := by
  classical
  rw [edgeMatchingCount_eq_card_edgeMatchings, card_edgeMatchings_top_of_card_eq hcard]

/-- Exact perfect-matching count of `⊤ : SimpleGraph V` when `Fintype.card V` is even. -/
theorem perfectMatchingCount_top_of_even [Fintype V] (heven : Even (Fintype.card V)) :
    (⊤ : SimpleGraph V).perfectMatchingCount = (Fintype.card V - 1)‼ := by
  obtain ⟨m, hm⟩ := id heven
  have hcard : Fintype.card V = 2 * m := by omega
  rw [perfectMatchingCount_of_even _ heven, show Fintype.card V / 2 = m by omega,
    edgeMatchingCount_top_of_card_eq hcard, hcard]

/-- Complete piecewise formula for `(⊤ : SimpleGraph V).perfectMatchingCount`. -/
theorem perfectMatchingCount_top_eq_ite [Fintype V] :
    (⊤ : SimpleGraph V).perfectMatchingCount =
      if Even (Fintype.card V) then (Fintype.card V - 1)‼ else 0 := by
  by_cases heven : Even (Fintype.card V)
  · rw [ite_eq_left heven, perfectMatchingCount_top_of_even heven]
  · rw [ite_eq_right heven, perfectMatchingCount_of_odd _ (Nat.not_even_iff_odd.mp heven)]

/-- Exact cardinality of `(⊤ : SimpleGraph (Fin (2 * m))).edgeMatchings m`. -/
theorem card_edgeMatchings_top_fin (m : ℕ) :
    #((⊤ : SimpleGraph (Fin (2 * m))).edgeMatchings m) = (2 * m - 1)‼ :=
  card_edgeMatchings_top_of_card_eq (Fintype.card_fin (2 * m))

/-- Exact `m`-edge matching count of `⊤ : SimpleGraph (Fin (2 * m))`. -/
theorem edgeMatchingCount_top_fin (m : ℕ) :
    (⊤ : SimpleGraph (Fin (2 * m))).edgeMatchingCount m = (2 * m - 1)‼ :=
  edgeMatchingCount_top_of_card_eq (Fintype.card_fin (2 * m))

/-- Exact perfect-matching count of `⊤ : SimpleGraph (Fin (2 * m))`. -/
theorem perfectMatchingCount_top_fin (m : ℕ) :
    (⊤ : SimpleGraph (Fin (2 * m))).perfectMatchingCount = (2 * m - 1)‼ := by
  rw [perfectMatchingCount_top_of_even ⟨m, by rw [Fintype.card_fin]; omega⟩, Fintype.card_fin]

end PerfectMatchingEquiv

/-! ### 2. Submatching Extensions, Intersection Moments, and Bonferroni Bounds -/

section SubmatchingAndBonferroni

variable {V : Type*}

private lemma disjoint_sym2_toFinset_biUnion_of_sub {G : SimpleGraph V} [DecidableEq V] {ℓ : ℕ}
    {M₀ M : Finset (Sym2 V)} (hM : G.IsEdgeMatching ℓ M) (hsub : M₀ ⊆ M)
    {e : Sym2 V} (he : e ∈ M \ M₀) :
    Disjoint e.toFinset (M₀.biUnion Sym2.toFinset) := by
  have hMc := isEdgeMatching_iff_card.mp hM
  obtain ⟨heM, heM₀⟩ := Finset.mem_sdiff.mp he
  refine Finset.disjoint_left.mpr fun v hv hbi ↦ ?_
  obtain ⟨e₀, he₀, hv₀⟩ := Finset.mem_biUnion.mp hbi
  exact Finset.disjoint_left.mp (hMc.2.1 heM (hsub he₀) fun h ↦ heM₀ (h ▸ he₀)) hv hv₀

/-- Equivalence between perfect matchings of `K_{2m}` containing a fixed `k`-edge matching `M₀`
and perfect matchings of the complement of the `2 * k` vertices covered by `M₀`. -/
noncomputable def edgeMatchingExtensionEquiv [Fintype V] [DecidableEq V] {m k : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₀ : Finset (Sym2 V)}
    (hM₀ : (⊤ : SimpleGraph V).IsEdgeMatching k M₀) :
    {M : Finset (Sym2 V) // M ∈ (⊤ : SimpleGraph V).edgeMatchings m ∧ M₀ ⊆ M} ≃
      {N : Finset (Sym2 {v : V // v ∉ M₀.biUnion Sym2.toFinset}) //
        N ∈ (⊤ : SimpleGraph {v : V // v ∉ M₀.biUnion Sym2.toFinset}).edgeMatchings (m - k)} :=
  let S₀ : Finset V := M₀.biUnion Sym2.toFinset
  let V' := {v : V // v ∉ S₀}
  let inc : V' ↪ V := Function.Embedding.subtype _
  have hS₀_card : #S₀ = 2 * k := (isEdgeMatching_iff_isKMatching.mp hM₀).card_biUnion
  have hkm : k ≤ m := by
    have hle := (isEdgeMatching_iff_isKMatching.mp hM₀).card_le
    omega
  have hM₀_c := isEdgeMatching_iff_card.mp hM₀
  { toFun := fun ⟨M, hM, hsub⟩ ↦
      have hMe := mem_edgeMatchings_iff.mp hM
      have hMc := isEdgeMatching_iff_card.mp hMe
      let N : Finset (Sym2 V') := (M \ M₀).preimage inc.sym2Map inc.sym2Map.injective.injOn
      have hN_map : N.map inc.sym2Map = M \ M₀ := by
        refine Finset.ext fun e ↦ ?_
        simp only [N, Finset.mem_map, Finset.mem_preimage]
        refine ⟨fun ⟨e', he', heq⟩ ↦ heq ▸ he', fun he ↦ ?_⟩
        have hdisj := disjoint_sym2_toFinset_biUnion_of_sub hMe hsub he
        induction e using Sym2.ind with
        | _ u v =>
          have hu : u ∉ S₀ := Finset.disjoint_left.mp hdisj
            (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
          have hv : v ∉ S₀ := Finset.disjoint_left.mp hdisj
            (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))
          exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he, rfl⟩
      ⟨N, mem_edgeMatchings_iff.mpr (isEdgeMatching_iff_card.mpr ⟨fun e' he' ↦ by
        have hmem : inc.sym2Map e' ∈ M \ M₀ := Finset.mem_preimage.mp he'
        have hadj := hMc.1 _ (Finset.mem_sdiff.mp hmem).1
        induction e' using Sym2.ind with
        | _ a b =>
          simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk] at hadj ⊢
          exact fun h ↦ hadj (congrArg Subtype.val h),
        fun e₁ h₁ e₂ h₂ hne ↦ by
          have hd := hMc.2.1 (Finset.mem_sdiff.mp (Finset.mem_preimage.mp h₁)).1
            (Finset.mem_sdiff.mp (Finset.mem_preimage.mp h₂)).1
            (fun h ↦ hne (inc.sym2Map.injective h))
          exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ Finset.disjoint_left.mp hd
            (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨v, Sym2.mem_toFinset.mp hv₁, rfl⟩))
            (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨v, Sym2.mem_toFinset.mp hv₂, rfl⟩)),
        by
          have hc : #N = #(M \ M₀) := by rw [← Finset.card_map inc.sym2Map, hN_map]
          rw [hc, Finset.card_sdiff_of_subset hsub, hMc.2.2, hM₀_c.2.2]⟩)⟩
    invFun := fun ⟨N, hN⟩ ↦
      have hNe := mem_edgeMatchings_iff.mp hN
      have hNc := isEdgeMatching_iff_card.mp hNe
      have hdisj_cross : ∀ ⦃e₀⦄, e₀ ∈ M₀ → ∀ ⦃e₁⦄, e₁ ∈ N.map inc.sym2Map →
          Disjoint e₀.toFinset e₁.toFinset := by
        intro e₀ he₀ e₁ he₁
        obtain ⟨e₁', _, rfl⟩ := Finset.mem_map.mp he₁
        refine Finset.disjoint_left.mpr fun v hv₀ hv₁ ↦ ?_
        obtain ⟨v', _, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hv₁)
        exact v'.2 (Finset.mem_biUnion.mpr ⟨e₀, he₀, hv₀⟩)
      have hdisj_edge : Disjoint M₀ (N.map inc.sym2Map) :=
        Finset.disjoint_left.mpr fun e h₀ h₁ ↦ by
          induction e using Sym2.ind with
          | _ a b =>
            exact Finset.disjoint_left.mp (hdisj_cross h₀ h₁)
              (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b))
              (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b))
      ⟨M₀ ∪ N.map inc.sym2Map, mem_edgeMatchings_iff.mpr (isEdgeMatching_iff_card.mpr
        ⟨fun e he ↦ (Finset.mem_union.mp he).elim (hM₀_c.1 e) fun h ↦ by
          obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp h
          have hadj := hNc.1 e' he'
          induction e' using Sym2.ind with
          | _ a b =>
            simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk] at hadj ⊢
            exact fun h ↦ hadj (Subtype.ext h),
        fun e₁ h₁ e₂ h₂ hne ↦ by
          rcases Finset.mem_union.mp h₁ with h₁ | h₁ <;>
            rcases Finset.mem_union.mp h₂ with h₂ | h₂
          · exact hM₀_c.2.1 h₁ h₂ hne
          · exact hdisj_cross h₁ h₂
          · exact (hdisj_cross h₂ h₁).symm
          · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp h₁
            obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp h₂
            have hd := hNc.2.1 ha₁ ha₂ fun h ↦ hne (congrArg _ h)
            refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
            obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hw₁)
            obtain ⟨u₂, hu₂, heq⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hw₂)
            exact Finset.disjoint_left.mp hd (Sym2.mem_toFinset.mpr hu₁)
              (Sym2.mem_toFinset.mpr (inc.injective heq ▸ hu₂)),
        by
          rw [Finset.card_union_of_disjoint hdisj_edge, Finset.card_map, hM₀_c.2.2, hNc.2.2,
            Nat.add_sub_cancel' hkm]⟩), Finset.subset_union_left⟩
    left_inv := fun ⟨M, hM, hsub⟩ ↦ Subtype.ext (Finset.ext fun e ↦ by
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun h ↦ h.elim (fun h₀ ↦ hsub h₀)
          (fun ⟨_, h', heq⟩ ↦ heq ▸ (Finset.mem_sdiff.mp h').1),
        fun he ↦ ?_⟩
      by_cases he₀ : e ∈ M₀
      · exact Or.inl he₀
      · refine Or.inr ?_
        have hMe := mem_edgeMatchings_iff.mp hM
        have hdisj :=
          disjoint_sym2_toFinset_biUnion_of_sub hMe hsub (Finset.mem_sdiff.mpr ⟨he, he₀⟩)
        induction e using Sym2.ind with
        | _ u v =>
          have hu : u ∉ S₀ := Finset.disjoint_left.mp hdisj
            (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
          have hv : v ∉ S₀ := Finset.disjoint_left.mp hdisj
            (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))
          exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), Finset.mem_sdiff.mpr ⟨he, he₀⟩, rfl⟩)
    right_inv := fun ⟨N, _⟩ ↦ Subtype.ext (Finset.ext fun e' ↦ by
      simp only [Finset.mem_preimage, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun he' ↦ ⟨Or.inr ⟨e', he', rfl⟩, fun h₀ ↦ ?_⟩⟩
      · rcases h1 with h₀ | ⟨e'', he'', heq⟩
        · exact (h2 h₀).elim
        · rwa [← inc.sym2Map.injective heq]
      · induction e' using Sym2.ind with
        | _ a b =>
          exact a.2 (Finset.mem_biUnion.mpr ⟨inc.sym2Map s(a, b), h₀,
            Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨a, Sym2.mem_mk_left a b, rfl⟩)⟩)) }

/-- Exact number of perfect matchings of `K_{2m}` containing a fixed `k`-edge matching `M₀`:
`#{M ∈ (⊤ : SimpleGraph V).edgeMatchings m | M₀ ⊆ M} = (2 * m - 2 * k - 1)‼`. -/
theorem card_filter_subset_edgeMatchings_top [Fintype V] [DecidableEq V] {m k : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₀ : Finset (Sym2 V)}
    (hM₀ : (⊤ : SimpleGraph V).IsEdgeMatching k M₀) :
    #((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ M₀ ⊆ M) = (2 * m - 2 * k - 1)‼ := by
  let S₀ : Finset V := M₀.biUnion Sym2.toFinset
  have hS₀_card : #S₀ = 2 * k := (isEdgeMatching_iff_isKMatching.mp hM₀).card_biUnion
  have hkm : k ≤ m := by
    have hle := (isEdgeMatching_iff_isKMatching.mp hM₀).card_le
    omega
  have hV'_card : Fintype.card {v : V // v ∉ S₀} = 2 * (m - k) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, hS₀_card]; omega
  have hsub_eq : 2 * (m - k) - 1 = 2 * m - 2 * k - 1 := by omega
  have hfilt_bij :
      Fintype.card {M : Finset (Sym2 V) // M ∈ (⊤ : SimpleGraph V).edgeMatchings m ∧ M₀ ⊆ M} =
        #((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ M₀ ⊆ M) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun M ↦ ⟨M.1, Finset.mem_filter.mpr M.2⟩,
      fun M ↦ ⟨M.1, Finset.mem_filter.mp M.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← hfilt_bij, Fintype.card_congr (edgeMatchingExtensionEquiv hcard hM₀), Fintype.card_coe,
    card_edgeMatchings_top_of_card_eq hV'_card, hsub_eq]

/-- Variant of `SimpleGraph.card_filter_subset_edgeMatchings_top` for `M₀ ⊆ M₁` inside a fixed
perfect matching `M₁`. -/
theorem card_filter_subset_edgeMatchings_top_of_subset [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₀ M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) (hsub : M₀ ⊆ M₁) :
    #((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ M₀ ⊆ M) =
      (2 * m - 2 * #M₀ - 1)‼ :=
  card_filter_subset_edgeMatchings_top hcard ((mem_edgeMatchings_iff.mp hM₁).mono_subset hsub)

/-- Exact `j`-th binomial intersection moment with a fixed perfect matching `M₁`:
`∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, (#(M₁ ∩ M)).choose j =`
`m.choose j * (2 * m - 2 * j - 1)‼`. -/
theorem sum_choose_inter_edgeMatchings_top [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) (j : ℕ) :
    ∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, (#(M₁ ∩ M)).choose j =
      m.choose j * (2 * m - 2 * j - 1)‼ := by
  have hM₁e := mem_edgeMatchings_iff.mp hM₁
  have hM₁_card : #M₁ = m := hM₁e.2
  have hchoose (M : Finset (Sym2 V)) :
      (#(M₁ ∩ M)).choose j = ∑ S ∈ M₁.powersetCard j, if S ⊆ M then 1 else 0 := by
    have hfilt : (M₁.powersetCard j).filter (fun S ↦ S ⊆ M) = (M₁ ∩ M).powersetCard j := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
      tauto
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hfilt,
      Finset.card_powersetCard]
  simp_rw [hchoose]
  rw [Finset.sum_comm]
  have hterm : ∀ S ∈ M₁.powersetCard j,
      (∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, if S ⊆ M then 1 else 0) =
        (2 * m - 2 * j - 1)‼ := by
    intro S hS
    obtain ⟨hSM₁, hScard⟩ := Finset.mem_powersetCard.mp hS
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact card_filter_subset_edgeMatchings_top hcard (hScard ▸ hM₁e.mono_subset hSM₁)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    hM₁_card]

/-- Exact `j`-th falling-factorial intersection moment with a fixed perfect matching `M₁`:
`∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, (#(M₁ ∩ M)).descFactorial j =`
`m.descFactorial j * (2 * m - 2 * j - 1)‼`. -/
theorem sum_descFactorial_inter_edgeMatchings_top [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) (j : ℕ) :
    ∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, (#(M₁ ∩ M)).descFactorial j =
      m.descFactorial j * (2 * m - 2 * j - 1)‼ := by
  simp_rw [Nat.descFactorial_eq_factorial_mul_choose]
  rw [← Finset.mul_sum, sum_choose_inter_edgeMatchings_top hcard hM₁ j, mul_assoc]

private lemma choose_mul_choose_sub_eq (z k ℓ : ℕ) :
    z.choose k * (z - k).choose ℓ = (k + ℓ).choose k * z.choose (k + ℓ) := by
  have h := Nat.choose_mul (n := z) (k := k + ℓ) (s := k) (Nat.le_add_right k ℓ)
  rw [Nat.add_sub_cancel_left] at h
  linarith

private lemma alternating_choose_sub_eval (z k N : ℕ) :
    (z.choose k : ℝ) * ∑ ℓ ∈ Finset.range (N + 1), (-1 : ℝ) ^ ℓ * ((z - k).choose ℓ : ℝ) =
      if z = k then 1 else if z < k then 0 else
        (-1 : ℝ) ^ N * (z.choose k : ℝ) * ((z - k - 1).choose N : ℝ) := by
  have hsum (n : ℕ) :
      ∑ ℓ ∈ Finset.range (N + 1), (-1 : ℝ) ^ ℓ * (n.choose ℓ : ℝ) =
        if n = 0 then 1 else (-1 : ℝ) ^ N * ((n - 1).choose N : ℝ) := by
    cases n with
    | zero => rw [ite_eq_left rfl, Finset.sum_range_succ']; simp [Nat.choose_zero_succ]
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
      exact_mod_cast Int.alternating_sum_range_choose_eq_choose (n := n) (m := N)
  rw [hsum (z - k)]
  by_cases hzk : z = k
  · subst hzk; simp
  · rw [ite_eq_right hzk]
    by_cases hlt : z < k
    · rw [ite_eq_left hlt, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    · rw [ite_eq_right hlt, ite_eq_right (by omega : z - k ≠ 0)]; ring

private lemma sum_alternating_choose_inter_edgeMatchings_top [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) (k N : ℕ) :
    (∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m,
      ((#(M₁ ∩ M)).choose k : ℝ) *
        ∑ ℓ ∈ Finset.range (N + 1), (-1 : ℝ) ^ ℓ * (((#(M₁ ∩ M)) - k).choose ℓ : ℝ)) =
      (m.choose k : ℝ) *
        ∑ ℓ ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ ℓ * ((m - k).choose ℓ : ℝ) * ((2 * m - 2 * k - 2 * ℓ - 1)‼ : ℝ) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hterm (M : Finset (Sym2 V)) :
      ((#(M₁ ∩ M)).choose k : ℝ) * ((-1 : ℝ) ^ ℓ * (((#(M₁ ∩ M)) - k).choose ℓ : ℝ)) =
        ((-1 : ℝ) ^ ℓ * ((k + ℓ).choose k : ℝ)) * ((#(M₁ ∩ M)).choose (k + ℓ) : ℝ) := by
    have hnat : ((#(M₁ ∩ M)).choose k * (#(M₁ ∩ M) - k).choose ℓ : ℝ) =
        ((k + ℓ).choose k * (#(M₁ ∩ M)).choose (k + ℓ) : ℝ) := by
      exact_mod_cast choose_mul_choose_sub_eq (#(M₁ ∩ M)) k ℓ
    calc ((#(M₁ ∩ M)).choose k : ℝ) * ((-1 : ℝ) ^ ℓ * (((#(M₁ ∩ M)) - k).choose ℓ : ℝ))
        = (-1 : ℝ) ^ ℓ * ((#(M₁ ∩ M)).choose k * (#(M₁ ∩ M) - k).choose ℓ : ℝ) := by ring
      _ = (-1 : ℝ) ^ ℓ * ((k + ℓ).choose k * (#(M₁ ∩ M)).choose (k + ℓ) : ℝ) := by rw [hnat]
      _ = ((-1 : ℝ) ^ ℓ * ((k + ℓ).choose k : ℝ)) * ((#(M₁ ∩ M)).choose (k + ℓ) : ℝ) := by ring
  rw [Finset.sum_congr rfl fun M _ ↦ hterm M, ← Finset.mul_sum]
  have hmom :
      (∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, ((#(M₁ ∩ M)).choose (k + ℓ) : ℝ)) =
        (m.choose (k + ℓ) : ℝ) * ((2 * m - 2 * (k + ℓ) - 1)‼ : ℝ) := by
    exact_mod_cast sum_choose_inter_edgeMatchings_top hcard hM₁ (k + ℓ)
  have hnat_m : ((k + ℓ).choose k * m.choose (k + ℓ) : ℝ) =
      (m.choose k * (m - k).choose ℓ : ℝ) := by
    exact_mod_cast (choose_mul_choose_sub_eq m k ℓ).symm
  rw [hmom, show 2 * m - 2 * (k + ℓ) - 1 = 2 * m - 2 * k - 2 * ℓ - 1 by omega]
  calc ((-1 : ℝ) ^ ℓ * ((k + ℓ).choose k : ℝ)) *
        ((m.choose (k + ℓ) : ℝ) * ((2 * m - 2 * k - 2 * ℓ - 1)‼ : ℝ))
      = (-1 : ℝ) ^ ℓ * ((k + ℓ).choose k * m.choose (k + ℓ) : ℝ) *
          ((2 * m - 2 * k - 2 * ℓ - 1)‼ : ℝ) := by ring
    _ = (-1 : ℝ) ^ ℓ * (m.choose k * (m - k).choose ℓ : ℝ) *
          ((2 * m - 2 * k - 2 * ℓ - 1)‼ : ℝ) := by rw [hnat_m]
    _ = (m.choose k : ℝ) *
          ((-1 : ℝ) ^ ℓ * ((m - k).choose ℓ : ℝ) * ((2 * m - 2 * k - 2 * ℓ - 1)‼ : ℝ)) := by ring

/-- Exact inclusion-exclusion formula for the number of perfect matchings of `K_{2m}` sharing
exactly `k` edges with a fixed perfect matching `M₁`. -/
theorem card_filter_card_inter_eq_eq_alternating [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) (k : ℕ) :
    (#((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) : ℝ) =
      (m.choose k : ℝ) *
        ∑ ℓ ∈ Finset.range (m - k + 1),
          (-1 : ℝ) ^ ℓ * ((m - k).choose ℓ : ℝ) * ((2 * m - 2 * k - 2 * ℓ - 1)‼ : ℝ) := by
  have hM₁_card : #M₁ = m := (mem_edgeMatchings_iff.mp hM₁).2
  have hcard_eq :
      (#((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) : ℝ) =
        ∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, if #(M₁ ∩ M) = k then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard_eq, ← sum_alternating_choose_inter_edgeMatchings_top hcard hM₁ k (m - k)]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [alternating_choose_sub_eval]
  have hle : #(M₁ ∩ M) ≤ m := hM₁_card ▸ Finset.card_le_card Finset.inter_subset_left
  by_cases hzk : #(M₁ ∩ M) = k
  · simp [hzk]
  · rw [ite_eq_right hzk, ite_eq_right hzk]
    by_cases hlt : #(M₁ ∩ M) < k
    · simp [hlt]
    · rw [ite_eq_right hlt, Nat.choose_eq_zero_of_lt (by omega : #(M₁ ∩ M) - k - 1 < m - k),
        Nat.cast_zero, mul_zero]

/-- Even-order **Bonferroni upper bound** for exact shared-edge count `k` on `K_{2m}`:
for any `r : ℕ`, `(#{M ∈ edgeMatchings m | #(M₁ ∩ M) = k} : ℝ)` is at most
`C(m, k) ∑_{ℓ ≤ 2r} (-1)^ℓ C(m - k, ℓ) (2m - 2k - 2ℓ - 1)‼`. -/
theorem card_filter_card_inter_eq_le_bonferroni [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) (k r : ℕ) :
    (#((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) : ℝ) ≤
      (m.choose k : ℝ) *
        ∑ ℓ ∈ Finset.range (2 * r + 1),
          (-1 : ℝ) ^ ℓ * ((m - k).choose ℓ : ℝ) * ((2 * m - 2 * k - 2 * ℓ - 1)‼ : ℝ) := by
  have hcard_eq :
      (#((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) : ℝ) =
        ∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, if #(M₁ ∩ M) = k then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard_eq, ← sum_alternating_choose_inter_edgeMatchings_top hcard hM₁ k (2 * r)]
  refine Finset.sum_le_sum fun M _ ↦ ?_
  rw [alternating_choose_sub_eval]
  by_cases hzk : #(M₁ ∩ M) = k
  · simp [hzk]
  · rw [ite_eq_right hzk, ite_eq_right hzk]
    split_ifs
    · exact le_rfl
    · rw [pow_mul, neg_one_sq, one_pow, one_mul]; positivity

/-- Odd-order **Bonferroni lower bound** for exact shared-edge count `k` on `K_{2m}`. -/
theorem bonferroni_le_card_filter_card_inter_eq [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) (k r : ℕ) :
    (m.choose k : ℝ) *
        ∑ ℓ ∈ Finset.range (2 * r + 2),
          (-1 : ℝ) ^ ℓ * ((m - k).choose ℓ : ℝ) * ((2 * m - 2 * k - 2 * ℓ - 1)‼ : ℝ) ≤
      (#((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) : ℝ) := by
  have hcard_eq :
      (#((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) : ℝ) =
        ∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, if #(M₁ ∩ M) = k then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard_eq, show 2 * r + 2 = (2 * r + 1) + 1 by omega,
    ← sum_alternating_choose_inter_edgeMatchings_top hcard hM₁ k (2 * r + 1)]
  refine Finset.sum_le_sum fun M _ ↦ ?_
  rw [alternating_choose_sub_eval]
  by_cases hzk : #(M₁ ∩ M) = k
  · simp [hzk]
  · rw [ite_eq_right hzk, ite_eq_right hzk]
    split_ifs
    · exact le_rfl
    · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
      have hnn : (0 : ℝ) ≤ ((#(M₁ ∩ M)).choose k : ℝ) *
          ((#(M₁ ∩ M) - k - 1).choose (2 * r + 1) : ℝ) := by positivity
      linarith

/-- Probability form of the even-order Bonferroni upper bound for exact shared-edge count `k`. -/
theorem card_filter_card_inter_eq_div_le_bonferroni [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) (k r : ℕ) :
    (#((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) : ℝ) /
        ((2 * m - 1)‼ : ℝ) ≤
      ((m.choose k : ℝ) *
        ∑ ℓ ∈ Finset.range (2 * r + 1),
          (-1 : ℝ) ^ ℓ * ((m - k).choose ℓ : ℝ) * ((2 * m - 2 * k - 2 * ℓ - 1)‼ : ℝ)) /
        ((2 * m - 1)‼ : ℝ) :=
  div_le_div_of_nonneg_right (card_filter_card_inter_eq_le_bonferroni hcard hM₁ k r)
    (by positivity)

/-- Probability form of the odd-order Bonferroni lower bound for exact shared-edge count `k`. -/
theorem bonferroni_div_le_card_filter_card_inter_eq [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) (k r : ℕ) :
    ((m.choose k : ℝ) *
        ∑ ℓ ∈ Finset.range (2 * r + 2),
          (-1 : ℝ) ^ ℓ * ((m - k).choose ℓ : ℝ) * ((2 * m - 2 * k - 2 * ℓ - 1)‼ : ℝ)) /
        ((2 * m - 1)‼ : ℝ) ≤
      (#((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) : ℝ) /
        ((2 * m - 1)‼ : ℝ) :=
  div_le_div_of_nonneg_right (bonferroni_le_card_filter_card_inter_eq hcard hM₁ k r)
    (by positivity)

/-- Crude `r = 0` upper bound in `ℝ` for the number of matchings sharing `k` edges with `M₁`. -/
theorem card_filter_card_inter_eq_real_le [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) (k : ℕ) :
    (#((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) : ℝ) ≤
      (m.choose k : ℝ) * ((2 * m - 2 * k - 1)‼ : ℝ) := by
  simpa using card_filter_card_inter_eq_le_bonferroni hcard hM₁ k 0

/-- Crude `r = 0` upper bound in `ℕ` for the number of matchings sharing `k` edges with `M₁`. -/
theorem card_filter_card_inter_eq_le [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) (k : ℕ) :
    #((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) ≤
      m.choose k * (2 * m - 2 * k - 1)‼ := by
  have hR := card_filter_card_inter_eq_real_le hcard hM₁ k
  exact_mod_cast hR

/-- Crude `r = 0` probability upper bound for exact shared-edge count `k` on `K_{2m}`. -/
theorem card_filter_card_inter_eq_div_le [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) (k : ℕ) :
    (#((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) : ℝ) /
        ((2 * m - 1)‼ : ℝ) ≤
      ((m.choose k : ℝ) * ((2 * m - 2 * k - 1)‼ : ℝ)) / ((2 * m - 1)‼ : ℝ) :=
  div_le_div_of_nonneg_right (card_filter_card_inter_eq_real_le hcard hM₁ k) (by positivity)

end SubmatchingAndBonferroni

end SimpleGraph

namespace Nat

/-! ### 3. Double-Factorial / Central-Binomial Ratio Identities and Wallis Bounds -/

section DoubleFactorialRatios

/-- For every `a : ℕ`, `(2 * a)! = (2 * a - 1)‼ * (2 ^ a * a !)`. -/
theorem two_mul_factorial_eq_doubleFactorial_mul (a : ℕ) :
    (2 * a)! = (2 * a - 1)‼ * (2 ^ a * a !) := by
  cases a with
  | zero => rfl
  | succ a =>
    have h1 : 2 * (a + 1) = (2 * a + 1) + 1 := by omega
    rw [h1, factorial_eq_mul_doubleFactorial, ← h1, doubleFactorial_two_mul,
      show 2 * (a + 1) - 1 = 2 * a + 1 by omega, mul_comm]

/-- For every `a : ℕ`, `(2 * a).choose a * a ! = (2 * a - 1)‼ * 2 ^ a`. -/
theorem two_mul_choose_mul_factorial (a : ℕ) :
    (2 * a).choose a * a ! = (2 * a - 1)‼ * 2 ^ a := by
  have hfac := choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left a zero_lt_two)
  rw [show 2 * a - a = a by omega, two_mul_factorial_eq_doubleFactorial_mul] at hfac
  have hmul : ((2 * a).choose a * a !) * a ! = ((2 * a - 1)‼ * 2 ^ a) * a ! := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right a.factorial_pos hmul

/-- Expressing the normalized central binomial `(2 * a).choose a / 2 ^ (2 * a)` in terms of
`(2 * a - 1)‼`: `((2 * a).choose a : ℝ) / 2 ^ (2 * a) = (2 * a - 1)‼ / (2 ^ a * a !)`. -/
theorem two_mul_choose_div_two_pow_eq (a : ℕ) :
    ((2 * a).choose a : ℝ) / (2 : ℝ) ^ (2 * a) =
      ((2 * a - 1)‼ : ℝ) / ((2 : ℝ) ^ a * (a ! : ℝ)) := by
  have hid : ((2 * a).choose a : ℝ) * (a ! : ℝ) = ((2 * a - 1)‼ : ℝ) * (2 : ℝ) ^ a := by
    exact_mod_cast two_mul_choose_mul_factorial a
  have h2a : (2 : ℝ) ^ (2 * a) = (2 : ℝ) ^ a * (2 : ℝ) ^ a := by
    rw [two_mul, pow_add]
  have hpow_ne : (2 : ℝ) ^ a ≠ 0 := by positivity
  have hfac_ne : (a ! : ℝ) ≠ 0 := by positivity
  rw [h2a, div_eq_div_iff (by positivity) (by positivity)]
  calc ((2 * a).choose a : ℝ) * ((2 : ℝ) ^ a * (a ! : ℝ))
      = (((2 * a).choose a : ℝ) * (a ! : ℝ)) * (2 : ℝ) ^ a := by ring
    _ = ((2 * a - 1)‼ : ℝ) * (2 : ℝ) ^ a * (2 : ℝ) ^ a := by rw [hid]
    _ = ((2 * a - 1)‼ : ℝ) * ((2 : ℝ) ^ a * (2 : ℝ) ^ a) := by ring

/-- Exact identity expressing the `j`-th matching-intersection ratio in terms of central
binomials: for `j ≤ m`,
`(m.choose j * (2 * m - 2 * j - 1)‼) / (2 * m - 1)‼ =
  (1 / (2 ^ j * j !)) * (C(2(m - j), m - j) / 2 ^ (2(m - j))) / (C(2m, m) / 2 ^ (2m))`. -/
theorem choose_mul_doubleFactorial_div_eq {m j : ℕ} (hjm : j ≤ m) :
    ((m.choose j : ℝ) * ((2 * m - 2 * j - 1)‼ : ℝ)) / ((2 * m - 1)‼ : ℝ) =
      (1 / ((2 : ℝ) ^ j * (j ! : ℝ))) *
        ((((2 * (m - j)).choose (m - j) : ℝ) / (2 : ℝ) ^ (2 * (m - j)))) /
          (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
  have hsub : 2 * m - 2 * j - 1 = 2 * (m - j) - 1 := by omega
  rw [hsub, two_mul_choose_div_two_pow_eq (m - j), two_mul_choose_div_two_pow_eq m]
  have hm_fac : (m.choose j : ℝ) * (j ! : ℝ) * ((m - j)! : ℝ) = (m ! : ℝ) := by
    exact_mod_cast choose_mul_factorial_mul_factorial hjm
  have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (m - j) = (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_cancel' hjm]
  have hne1 : (2 : ℝ) ^ j ≠ 0 := by positivity
  have hne2 : (2 : ℝ) ^ (m - j) ≠ 0 := by positivity
  have hne3 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hne4 : (j ! : ℝ) ≠ 0 := by positivity
  have hne5 : ((m - j)! : ℝ) ≠ 0 := by positivity
  have hne6 : (m ! : ℝ) ≠ 0 := by positivity
  have hne7 : ((2 * m - 1)‼ : ℝ) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7]
  calc (m.choose j : ℝ) * (2 : ℝ) ^ j * (j ! : ℝ) * (2 : ℝ) ^ (m - j) * ((m - j)! : ℝ)
      = ((m.choose j : ℝ) * (j ! : ℝ) * ((m - j)! : ℝ)) *
          ((2 : ℝ) ^ j * (2 : ℝ) ^ (m - j)) := by ring
    _ = (m ! : ℝ) * (2 : ℝ) ^ m := by rw [hm_fac, hpow]
    _ = (2 : ℝ) ^ m * (m ! : ℝ) := by ring

end DoubleFactorialRatios

end Nat

namespace Nat

section CentralBinomRatioBounds

/-- Exact identity for the `j`-th falling-factorial matching-intersection ratio (`j ≤ m`). -/
theorem descFactorial_mul_doubleFactorial_div_eq {m j : ℕ} (hjm : j ≤ m) :
    ((m.descFactorial j : ℝ) * ((2 * m - 2 * j - 1)‼ : ℝ)) / ((2 * m - 1)‼ : ℝ) =
      (1 / (2 : ℝ) ^ j) *
        ((((2 * (m - j)).choose (m - j) : ℝ) / (2 : ℝ) ^ (2 * (m - j)))) /
          (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
  rw [descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc, mul_div_assoc,
    choose_mul_doubleFactorial_div_eq hjm]
  have hjf : (j ! : ℝ) ≠ 0 := by positivity
  field_simp [hjf]

/-- The normalized central binomial `((2 * a).choose a : ℝ) / (2 : ℝ) ^ (2 * a)` is strictly
decreasing in `a`. -/
theorem strictAnti_two_mul_choose_div_two_pow :
    StrictAnti fun a : ℕ ↦ ((2 * a).choose a : ℝ) / (2 : ℝ) ^ (2 * a) := by
  refine strictAnti_nat_of_succ_lt fun a ↦ ?_
  have hrec : ((a + 1 : ℕ) : ℝ) * ((2 * (a + 1)).choose (a + 1) : ℝ) =
      (2 * (2 * (a : ℝ) + 1)) * ((2 * a).choose a : ℝ) := by
    exact_mod_cast succ_mul_centralBinom_succ a
  push_cast at hrec
  have hpow : (2 : ℝ) ^ (2 * (a + 1)) = 4 * (2 : ℝ) ^ (2 * a) := by
    rw [show 2 * (a + 1) = 2 * a + 2 by omega, pow_add]
    norm_num
    ring
  rw [hpow]
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have h2a : (0 : ℝ) < (2 : ℝ) ^ (2 * a) := by positivity
  have hcb_pos : (0 : ℝ) < ((2 * a).choose a : ℝ) := _root_.Nat.cast_pos.2 (centralBinom_pos a)
  have hlt_num : ((2 * (a + 1)).choose (a + 1) : ℝ) < 4 * ((2 * a).choose a : ℝ) := by
    nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hlt_num, h2a]

/-- For `a ≤ m`, the normalized central-binomial ratio is at least `1`. -/
theorem one_le_two_mul_choose_div_two_pow_ratio {a m : ℕ} (ham : a ≤ m) :
    1 ≤ (((2 * a).choose a : ℝ) / (2 : ℝ) ^ (2 * a)) /
        (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
  have hcb : 0 < (2 * m).choose m := centralBinom_pos m
  have hden_pos : 0 < ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) := by positivity
  rw [one_le_div hden_pos]
  exact strictAnti_two_mul_choose_div_two_pow.antitone ham

/-- Lower bound on the `j`-th binomial matching-intersection ratio: for `j ≤ m`,
`1 / (2 ^ j * j !) ≤ (m.choose j * (2 * m - 2 * j - 1)‼) / (2 * m - 1)‼`. -/
theorem inv_two_pow_mul_factorial_le_choose_mul_doubleFactorial_div {m j : ℕ} (hjm : j ≤ m) :
    1 / ((2 : ℝ) ^ j * (j ! : ℝ)) ≤
      ((m.choose j : ℝ) * ((2 * m - 2 * j - 1)‼ : ℝ)) / ((2 * m - 1)‼ : ℝ) := by
  rw [choose_mul_doubleFactorial_div_eq hjm, mul_div_assoc]
  exact le_mul_of_one_le_right (by positivity)
    (one_le_two_mul_choose_div_two_pow_ratio (Nat.sub_le m j))

private lemma four_pow_eq_two_pow_two_mul (a : ℕ) : (4 : ℝ) ^ a = (2 : ℝ) ^ (2 * a) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]

/-- Sharp Wallis upper bound on the central-binomial ratio for `1 ≤ a`:
`(C(2a, a) / 2^(2a)) / (C(2m, m) / 2^(2m)) < √((m + 1 / 2) / a)`. -/
theorem two_mul_choose_div_two_pow_ratio_lt_sqrt {a m : ℕ} (ha : 1 ≤ a) :
    (((2 * a).choose a : ℝ) / (2 : ℝ) ^ (2 * a)) /
        (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) <
      Real.sqrt (((m : ℝ) + 1 / 2) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := _root_.Nat.cast_pos.2 (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hup := two_mul_choose_lt_four_pow_div_sqrt_pi_mul ha
  have hlo := four_pow_div_sqrt_pi_mul_lt_two_mul_choose m
  rw [four_pow_eq_two_pow_two_mul] at hup hlo
  have hup' : ((2 * a).choose a : ℝ) / (2 : ℝ) ^ (2 * a) <
      1 / Real.sqrt (Real.pi * (a : ℝ)) := by
    rw [div_lt_iff₀ (by positivity), one_div_mul_eq_div]
    exact hup
  have hlo' : 1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) <
      ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) := by
    rw [lt_div_iff₀ (by positivity), one_div_mul_eq_div]
    exact hlo
  have hdiv :
      (((2 * a).choose a : ℝ) / (2 : ℝ) ^ (2 * a)) /
          (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) <
        (1 / Real.sqrt (Real.pi * (a : ℝ))) /
          (1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) :=
    div_lt_div₀ hup' hlo'.le (by positivity) (by positivity)
  have hsqrt :
      (1 / Real.sqrt (Real.pi * (a : ℝ))) /
          (1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) =
        Real.sqrt (((m : ℝ) + 1 / 2) / (a : ℝ)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hpi_pos.le, Real.sqrt_mul hpi_pos.le]
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    field_simp [hsqpi]
  exact hsqrt ▸ hdiv

/-- Sharp Wallis lower bound on the central-binomial ratio for `1 ≤ m`:
`√(m / (a + 1 / 2)) < (C(2a, a) / 2^(2a)) / (C(2m, m) / 2^(2m))`. -/
theorem sqrt_lt_two_mul_choose_div_two_pow_ratio {a m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt ((m : ℝ) / ((a : ℝ) + 1 / 2)) <
      (((2 * a).choose a : ℝ) / (2 : ℝ) ^ (2 * a)) /
        (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
  have hm_pos : (0 : ℝ) < m := _root_.Nat.cast_pos.2 (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcb_a : 0 < (2 * a).choose a := centralBinom_pos a
  have hcb_m : 0 < (2 * m).choose m := centralBinom_pos m
  have hup := two_mul_choose_lt_four_pow_div_sqrt_pi_mul hm
  have hlo := four_pow_div_sqrt_pi_mul_lt_two_mul_choose a
  rw [four_pow_eq_two_pow_two_mul] at hup hlo
  have hup' : ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) <
      1 / Real.sqrt (Real.pi * (m : ℝ)) := by
    rw [div_lt_iff₀ (by positivity), one_div_mul_eq_div]
    exact hup
  have hlo' : 1 / Real.sqrt (Real.pi * ((a : ℝ) + 1 / 2)) <
      ((2 * a).choose a : ℝ) / (2 : ℝ) ^ (2 * a) := by
    rw [lt_div_iff₀ (by positivity), one_div_mul_eq_div]
    exact hlo
  have hdiv :
      (1 / Real.sqrt (Real.pi * ((a : ℝ) + 1 / 2))) /
          (1 / Real.sqrt (Real.pi * (m : ℝ))) <
        (((2 * a).choose a : ℝ) / (2 : ℝ) ^ (2 * a)) /
          (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) :=
    div_lt_div₀ hlo' hup'.le (by positivity) (by positivity)
  have hsqrt :
      (1 / Real.sqrt (Real.pi * ((a : ℝ) + 1 / 2))) /
          (1 / Real.sqrt (Real.pi * (m : ℝ))) =
        Real.sqrt ((m : ℝ) / ((a : ℝ) + 1 / 2)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hpi_pos.le, Real.sqrt_mul hpi_pos.le]
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    field_simp [hsqpi]
  exact hsqrt ▸ hdiv

/-- Reciprocal Wallis upper bound at `a = 0`:
`1 / (C(2m, m) / 2^(2m)) < √(π * (m + 1 / 2))`. -/
theorem inv_two_mul_choose_div_two_pow_lt_sqrt (m : ℕ) :
    1 / (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) <
      Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcb_m : 0 < (2 * m).choose m := centralBinom_pos m
  have hlo := four_pow_div_sqrt_pi_mul_lt_two_mul_choose m
  rw [four_pow_eq_two_pow_two_mul] at hlo
  have hlo' : 1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) <
      ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m) := by
    rw [lt_div_iff₀ (by positivity), one_div_mul_eq_div]
    exact hlo
  rw [one_div_lt (by positivity) (by positivity)]
  exact hlo'

/-- Unified Wallis upper bound for all `a, m : ℕ`:
`(C(2a, a) / 2^(2a)) / (C(2m, m) / 2^(2m)) < √(π * (m + 1 / 2))`. -/
theorem two_mul_choose_div_two_pow_ratio_lt_sqrt_pi (a m : ℕ) :
    (((2 * a).choose a : ℝ) / (2 : ℝ) ^ (2 * a)) /
        (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) <
      Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using inv_two_mul_choose_div_two_pow_lt_sqrt m
  · refine (two_mul_choose_div_two_pow_ratio_lt_sqrt ha).trans_le ?_
    refine Real.sqrt_le_sqrt ?_
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hwallis0 := wallis_W_lt_pi_div_two 0
    rw [wallis_W_eq_four_pow_div_centralBinom_sq] at hwallis0
    norm_num [Nat.centralBinom_zero] at hwallis0
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith
    have hdiv : ((m : ℝ) + 1 / 2) / (a : ℝ) ≤ (m : ℝ) + 1 / 2 :=
      _root_.div_le_self (by positivity) ha1
    exact hdiv.trans (le_mul_of_one_le_left (by positivity) hpi)

/-- Unified Wallis upper bound on the `k`-th matching-intersection ratio for all `k ≤ m`:
`(m.choose k * (2 * m - 2 * k - 1)‼) / (2 * m - 1)‼ < √(π * (m + 1 / 2)) / (2 ^ k * k !)`. -/
theorem choose_mul_doubleFactorial_div_lt_sqrt_pi {m k : ℕ} (hkm : k ≤ m) :
    ((m.choose k : ℝ) * ((2 * m - 2 * k - 1)‼ : ℝ)) / ((2 * m - 1)‼ : ℝ) <
      Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) / ((2 : ℝ) ^ k * (k ! : ℝ)) := by
  rw [choose_mul_doubleFactorial_div_eq hkm, mul_div_assoc, one_div_mul_eq_div]
  rw [div_eq_mul_one_div (Real.sqrt _), mul_comm (Real.sqrt _), ← one_div_mul_eq_div]
  exact mul_lt_mul_of_pos_left (two_mul_choose_div_two_pow_ratio_lt_sqrt_pi (m - k) m)
    (by positivity)

/-- Refined Wallis upper bound on the `k`-th matching-intersection ratio for `k < m`:
`(m.choose k * (2 * m - 2 * k - 1)‼) / (2 * m - 1)‼ <`
`√((m + 1 / 2) / (m - k)) / (2 ^ k * k !)`. -/
theorem choose_mul_doubleFactorial_div_lt_sqrt {m k : ℕ} (hkm : k < m) :
    ((m.choose k : ℝ) * ((2 * m - 2 * k - 1)‼ : ℝ)) / ((2 * m - 1)‼ : ℝ) <
      Real.sqrt (((m : ℝ) + 1 / 2) / ((m - k : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (k ! : ℝ)) := by
  rw [choose_mul_doubleFactorial_div_eq hkm.le, mul_div_assoc, one_div_mul_eq_div]
  rw [div_eq_mul_one_div (Real.sqrt _), mul_comm (Real.sqrt _), ← one_div_mul_eq_div]
  exact mul_lt_mul_of_pos_left
    (two_mul_choose_div_two_pow_ratio_lt_sqrt (by omega : 1 ≤ m - k)) (by positivity)

private lemma sqrt_one_add_le_one_add_half {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg x]

/-- Explicit linear-in-`j / (m - j)` bound on the central-binomial ratio for `j < m`:
`(C(2(m - j), m - j) / 2^(2(m - j))) / (C(2m, m) / 2^(2m)) < 1 + (j + 1 / 2) / (2 * (m - j))`. -/
theorem two_mul_choose_div_two_pow_ratio_lt_one_add_half_div {m j : ℕ} (hjm : j < m) :
    (((2 * (m - j)).choose (m - j) : ℝ) / (2 : ℝ) ^ (2 * (m - j))) /
        (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) <
      1 + ((j : ℝ) + 1 / 2) / (2 * ((m - j : ℕ) : ℝ)) := by
  refine (two_mul_choose_div_two_pow_ratio_lt_sqrt (by omega : 1 ≤ m - j)).trans_le ?_
  have hsub_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := _root_.Nat.cast_pos.2 (by omega)
  have hcast : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by
    rw [Nat.cast_sub hjm.le]
  have hrew : ((m : ℝ) + 1 / 2) / ((m - j : ℕ) : ℝ) =
      1 + ((j : ℝ) + 1 / 2) / ((m - j : ℕ) : ℝ) := by
    rw [hcast]
    field_simp [hcast ▸ hsub_pos.ne']
    ring
  rw [hrew]
  refine (sqrt_one_add_le_one_add_half (by positivity)).trans_eq ?_
  ring

/-- Coarse linear-in-`(j + 1) / (m - j)` bound on the central-binomial ratio for `j < m`. -/
theorem two_mul_choose_div_two_pow_ratio_lt_one_add_div {m j : ℕ} (hjm : j < m) :
    (((2 * (m - j)).choose (m - j) : ℝ) / (2 : ℝ) ^ (2 * (m - j))) /
        (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) <
      1 + ((j : ℝ) + 1) / ((m - j : ℕ) : ℝ) := by
  refine (two_mul_choose_div_two_pow_ratio_lt_one_add_half_div hjm).trans_le ?_
  have hsub_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := _root_.Nat.cast_pos.2 (by omega)
  gcongr <;> linarith

/-- Explicit `1 + (j + 1 / 2) / m` bound on the central-binomial ratio when `2 * j ≤ m`
and `0 < m`. -/
theorem two_mul_choose_div_two_pow_ratio_lt_one_add_of_two_mul_le {m j : ℕ} (hm : 0 < m)
    (hjm : 2 * j ≤ m) :
    (((2 * (m - j)).choose (m - j) : ℝ) / (2 : ℝ) ^ (2 * (m - j))) /
        (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) <
      1 + ((j : ℝ) + 1 / 2) / (m : ℝ) := by
  have hj_lt : j < m := by omega
  refine (two_mul_choose_div_two_pow_ratio_lt_one_add_half_div hj_lt).trans_le ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hle : (m : ℝ) ≤ 2 * ((m - j : ℕ) : ℝ) := by
    have hnat : m ≤ 2 * (m - j) := by omega
    exact_mod_cast hnat
  gcongr

end CentralBinomRatioBounds

end Nat

namespace SimpleGraph

/-! ### 4. Normalized Intersection Bounds and Witnesses on Complete Graphs -/

section NormalizedBoundsAndWitnesses

variable {V : Type*}

/-- Exact identity for the normalized `j`-th binomial intersection moment on `K_{2m}`
(`j ≤ m`). -/
theorem sum_choose_inter_edgeMatchings_top_div_eq [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) {j : ℕ} (hjm : j ≤ m) :
    (∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, ((#(M₁ ∩ M)).choose j : ℝ)) /
        ((2 * m - 1)‼ : ℝ) =
      (1 / ((2 : ℝ) ^ j * (j ! : ℝ))) *
        ((((2 * (m - j)).choose (m - j) : ℝ) / (2 : ℝ) ^ (2 * (m - j)))) /
          (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
  have hmom :
      (∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, ((#(M₁ ∩ M)).choose j : ℝ)) =
        (m.choose j : ℝ) * ((2 * m - 2 * j - 1)‼ : ℝ) := by
    exact_mod_cast sum_choose_inter_edgeMatchings_top hcard hM₁ j
  rw [hmom, Nat.choose_mul_doubleFactorial_div_eq hjm]

/-- Exact identity for the normalized `j`-th falling-factorial intersection moment on `K_{2m}`
(`j ≤ m`). -/
theorem sum_descFactorial_inter_edgeMatchings_top_div_eq [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) {j : ℕ} (hjm : j ≤ m) :
    (∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, ((#(M₁ ∩ M)).descFactorial j : ℝ)) /
        ((2 * m - 1)‼ : ℝ) =
      (1 / (2 : ℝ) ^ j) *
        ((((2 * (m - j)).choose (m - j) : ℝ) / (2 : ℝ) ^ (2 * (m - j)))) /
          (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
  have hmom :
      (∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, ((#(M₁ ∩ M)).descFactorial j : ℝ)) =
        (m.descFactorial j : ℝ) * ((2 * m - 2 * j - 1)‼ : ℝ) := by
    exact_mod_cast sum_descFactorial_inter_edgeMatchings_top hcard hM₁ j
  rw [hmom, Nat.descFactorial_mul_doubleFactorial_div_eq hjm]

/-- Lower bound `2^{-j}` on the normalized `j`-th falling-factorial intersection moment
(`j ≤ m`). -/
theorem inv_two_pow_le_sum_descFactorial_inter_edgeMatchings_top_div [Fintype V] [DecidableEq V]
    {m : ℕ} (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) {j : ℕ} (hjm : j ≤ m) :
    1 / (2 : ℝ) ^ j ≤
      (∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, ((#(M₁ ∩ M)).descFactorial j : ℝ)) /
        ((2 * m - 1)‼ : ℝ) := by
  rw [sum_descFactorial_inter_edgeMatchings_top_div_eq hcard hM₁ hjm, mul_div_assoc]
  exact le_mul_of_one_le_right (by positivity)
    (Nat.one_le_two_mul_choose_div_two_pow_ratio (Nat.sub_le m j))

/-- Explicit upper bound `2^{-j} * (1 + (j + 1 / 2) / (2 * (m - j)))` on the normalized `j`-th
falling-factorial intersection moment (`j < m`). -/
theorem sum_descFactorial_inter_edgeMatchings_top_div_lt [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) {j : ℕ} (hjm : j < m) :
    (∑ M ∈ (⊤ : SimpleGraph V).edgeMatchings m, ((#(M₁ ∩ M)).descFactorial j : ℝ)) /
        ((2 * m - 1)‼ : ℝ) <
      (1 / (2 : ℝ) ^ j) * (1 + ((j : ℝ) + 1 / 2) / (2 * ((m - j : ℕ) : ℝ))) := by
  rw [sum_descFactorial_inter_edgeMatchings_top_div_eq hcard hM₁ hjm.le, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (Nat.two_mul_choose_div_two_pow_ratio_lt_one_add_half_div hjm)
    (by positivity)

/-- Unified Wallis probability upper bound for shared-edge count `k ≤ m` on `K_{2m}`:
`P(#(M₁ ∩ M) = k) < √(π * (m + 1 / 2)) / (2 ^ k * k !)`. -/
theorem card_filter_card_inter_eq_div_lt_sqrt_pi [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) {k : ℕ} (hkm : k ≤ m) :
    (#((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) : ℝ) /
        ((2 * m - 1)‼ : ℝ) <
      Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) / ((2 : ℝ) ^ k * (k ! : ℝ)) :=
  (card_filter_card_inter_eq_div_le hcard hM₁ k).trans_lt
    (Nat.choose_mul_doubleFactorial_div_lt_sqrt_pi hkm)

/-- Refined Wallis probability upper bound for shared-edge count `k < m` on `K_{2m}`:
`P(#(M₁ ∩ M) = k) < √((m + 1 / 2) / (m - k)) / (2 ^ k * k !)`. -/
theorem card_filter_card_inter_eq_div_lt_sqrt [Fintype V] [DecidableEq V] {m : ℕ}
    (hcard : Fintype.card V = 2 * m) {M₁ : Finset (Sym2 V)}
    (hM₁ : M₁ ∈ (⊤ : SimpleGraph V).edgeMatchings m) {k : ℕ} (hkm : k < m) :
    (#((⊤ : SimpleGraph V).edgeMatchings m |>.filter fun M ↦ #(M₁ ∩ M) = k) : ℝ) /
        ((2 * m - 1)‼ : ℝ) <
      Real.sqrt (((m : ℝ) + 1 / 2) / ((m - k : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (k ! : ℝ)) :=
  (card_filter_card_inter_eq_div_le hcard hM₁ k).trans_lt
    (Nat.choose_mul_doubleFactorial_div_lt_sqrt hkm)

/-- Positive witness: `K_4` has `3 = 3‼` perfect matchings. -/
theorem perfectMatchingCount_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).perfectMatchingCount = 3 := by
  simpa using perfectMatchingCount_top_fin 2

/-- Negative odd-order witness: `K_3` has `0` perfect matchings. -/
theorem perfectMatchingCount_top_fin_three : (⊤ : SimpleGraph (Fin 3)).perfectMatchingCount = 0 :=
  perfectMatchingCount_of_odd _ (by decide)

/-- Non-vacuity and Bonferroni-sharpness witness on `K_4` (`m = 2`) relative to the fixed perfect
matching `{s(0, 1), s(2, 3)}`: submatching extension count `1`, first moment `2`, and exact
intersection counts `2, 0, 1` for `k = 0, 1, 2`. -/
theorem completeMatching_fin_four_inter_witnesses :
    let M₁ : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
    let M₀ : Finset (Sym2 (Fin 4)) := {s(0, 1)}
    M₁ ∈ (⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 ∧
      (⊤ : SimpleGraph (Fin 4)).IsEdgeMatching 1 M₀ ∧
      #((⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 |>.filter fun M ↦ M₀ ⊆ M) = 1 ∧
      (∑ M ∈ (⊤ : SimpleGraph (Fin 4)).edgeMatchings 2, (#(M₁ ∩ M)).choose 1) = 2 ∧
      #((⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 |>.filter fun M ↦ #(M₁ ∩ M) = 0) = 2 ∧
      #((⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 |>.filter fun M ↦ #(M₁ ∩ M) = 1) = 0 ∧
      #((⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 |>.filter fun M ↦ #(M₁ ∩ M) = 2) = 1 := by
  intro M₁ M₀
  have hM₀ : (⊤ : SimpleGraph (Fin 4)).IsEdgeMatching 1 M₀ := by
    rw [isEdgeMatching_one_singleton_iff]
    simp
  have hM₁ : M₁ ∈ (⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 := by
    rw [mem_edgeMatchings_iff, isEdgeMatching_iff_card]
    refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_, by decide⟩
    · rcases Finset.mem_insert.mp he with rfl | he
      · simp
      · rw [Finset.mem_singleton.mp he]; simp
    · revert e₁ e₂; decide
  have hsub :
      #((⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 |>.filter fun M ↦ M₀ ⊆ M) = 1 := by
    rw [card_filter_subset_edgeMatchings_top (Fintype.card_fin 4) hM₀]
    norm_num [Nat.doubleFactorial]
  have hmom :
      (∑ M ∈ (⊤ : SimpleGraph (Fin 4)).edgeMatchings 2, (#(M₁ ∩ M)).choose 1) = 2 := by
    simpa using sum_choose_inter_edgeMatchings_top (Fintype.card_fin 4) hM₁ 1
  have hk2 :
      #((⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 |>.filter fun M ↦ #(M₁ ∩ M) = 2) = 1 := by
    have heq :
        ((⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 |>.filter fun M ↦ #(M₁ ∩ M) = 2) = {M₁} := by
      ext M
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hM, hc⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hM₁, by decide⟩⟩
      have hMcard : #M = 2 := (mem_edgeMatchings_iff.mp hM).2
      have hM₁card : #M₁ = 2 := by decide
      have hsub1 : M₁ ∩ M = M₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub2 : M₁ ∩ M = M :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hsub2.symm.trans hsub1
    rw [heq, Finset.card_singleton]
  have hk1 :
      #((⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 |>.filter fun M ↦ #(M₁ ∩ M) = 1) = 0 := by
    have hR := card_filter_card_inter_eq_le_bonferroni (Fintype.card_fin 4) hM₁ 1 1
    have hrhs :
        ((2 : ℕ).choose 1 : ℝ) * ∑ ℓ ∈ Finset.range (2 * 1 + 1),
          (-1 : ℝ) ^ ℓ * ((2 - 1 : ℕ).choose ℓ : ℝ) *
            ((2 * 2 - 2 * 1 - 2 * ℓ - 1)‼ : ℝ) = ((0 : ℕ) : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.doubleFactorial]
    rw [hrhs] at hR
    have hnat :
        #((⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 |>.filter fun M ↦ #(M₁ ∩ M) = 1) ≤ 0 := by
      exact_mod_cast hR
    omega
  have hk0 :
      #((⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 |>.filter fun M ↦ #(M₁ ∩ M) = 0) = 2 := by
    have hup := card_filter_card_inter_eq_le_bonferroni (Fintype.card_fin 4) hM₁ 0 1
    have hlo := bonferroni_le_card_filter_card_inter_eq (Fintype.card_fin 4) hM₁ 0 1
    have hrhs_up :
        ((2 : ℕ).choose 0 : ℝ) * ∑ ℓ ∈ Finset.range (2 * 1 + 1),
          (-1 : ℝ) ^ ℓ * ((2 - 0 : ℕ).choose ℓ : ℝ) *
            ((2 * 2 - 2 * 0 - 2 * ℓ - 1)‼ : ℝ) = ((2 : ℕ) : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.doubleFactorial]
    have hrhs_lo :
        ((2 : ℕ).choose 0 : ℝ) * ∑ ℓ ∈ Finset.range (2 * 1 + 2),
          (-1 : ℝ) ^ ℓ * ((2 - 0 : ℕ).choose ℓ : ℝ) *
            ((2 * 2 - 2 * 0 - 2 * ℓ - 1)‼ : ℝ) = ((2 : ℕ) : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.doubleFactorial]
    rw [hrhs_up] at hup
    rw [hrhs_lo] at hlo
    have hnat_up :
        #((⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 |>.filter fun M ↦ #(M₁ ∩ M) = 0) ≤ 2 := by
      exact_mod_cast hup
    have hnat_lo :
        2 ≤ #((⊤ : SimpleGraph (Fin 4)).edgeMatchings 2 |>.filter fun M ↦ #(M₁ ∩ M) = 0) := by
      exact_mod_cast hlo
    omega
  exact ⟨hM₁, hM₀, hsub, hmom, hk0, hk1, hk2⟩

/-- Explicit numerical witness for the `m = 3, j = 1` double-factorial / central-binomial ratio
identity and Wallis bounds: `3 * 3‼ / 5‼ = 3 / 5 ∈ (1 / 2, √(7 / 4) / 2)`. -/
theorem doubleFactorial_ratio_witness_three_one :
    ((3 : ℕ).choose 1 : ℝ) * ((2 * 3 - 2 * 1 - 1)‼ : ℝ) / ((2 * 3 - 1)‼ : ℝ) = 3 / 5 ∧
      (1 / 2 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < Real.sqrt (((3 : ℝ) + 1 / 2) / (2 : ℝ)) / 2 := by
  have heq :
      ((3 : ℕ).choose 1 : ℝ) * ((2 * 3 - 2 * 1 - 1)‼ : ℝ) / ((2 * 3 - 1)‼ : ℝ) = 3 / 5 := by
    norm_num [Nat.doubleFactorial]
  refine ⟨heq, by norm_num, ?_⟩
  have hlt := Nat.choose_mul_doubleFactorial_div_lt_sqrt (m := 3) (k := 1) (by decide)
  rw [heq] at hlt
  simpa [show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num] using hlt

end NormalizedBoundsAndWitnesses

end SimpleGraph
