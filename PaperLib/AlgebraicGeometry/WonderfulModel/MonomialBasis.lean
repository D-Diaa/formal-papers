module

public import PaperLib.AlgebraicGeometry.WonderfulModel.Basic
public import PaperLib.Combinatorics.Permutation.HookFactorization.Basic
public import PaperLib.Combinatorics.Permutation.HookFactorization.Permutations
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Gaiffi's Nested Monomial Basis and Hook-Factorization Bijection

This module formalizes the combinatorial cohomology basis of De Concini--Procesi and Gaiffi for
truncated coordinate wonderful models `wonderfulCoordModel R n k`, together with its bijection to
permutations indexed by rightmost hook length and Gessel's `lec` statistic, and the partial
permutation descent counts appearing in Lin's Betti-number formula:

1. **Gaiffi nested-chain monomials (`GaiffiMonomial n k`)**:
   Models monomials $\zeta_{I_0}^{\alpha_0} \cdots \zeta_{I_{r-1}}^{\alpha_{r-1}}$ in the
   cohomology basis of the wonderful model for `coordArrangement n k`: a strictly increasing chain
   $I_0 \subsetneq I_1 \subsetneq \dots \subsetneq I_{r-1} \subseteq \mathrm{Fin}\ n$ with
   `I₀ ∈ coordArrangement n k`, codimension-$> 1$ steps ($|I_0| \ge 2$ and
   $|I_{j+1}| - |I_j| \ge 2$), and exponent bounds $1 \le \alpha_0 < |I_0|$ and
   $1 \le \alpha_{j+1} < |I_{j+1}| - |I_j|$, together with unit monomial `1` (`factors = []`),
   degree `GaiffiMonomial.deg`, cumulative support `GaiffiMonomial.support`, and hook factor list
   `GaiffiMonomial.hookFactors`.
2. **Hook-factorization bijection (`GaiffiMonomial.hookPermEquiv`)**:
   Establishes an explicit equivalence for arbitrary `n, k : ℕ` between
   `GaiffiMonomial n k` and `{σ : Equiv.Perm (Fin n) // n - k ≤ σ.rightmostHook.length}`, sending
   `GaiffiMonomial.deg` to `σ.lec` (`GaiffiMonomial.lec_hookPermEquiv`) and admitting the exact
   one-line word formula `GaiffiMonomial.ofFn_hookPermEquiv`, yielding `Fintype` and exact fiber
   cardinality identities (`GaiffiMonomial.card_deg_eq`,
   `GaiffiMonomial.card_deg_eq_nontrivial`) as well as the `k = 0` evaluation for `0 < n`
   (`GaiffiMonomial.card_zero_deg_eq`).
3. **Partial permutation descent counts**:
   Defines `partialPermDescentCount f` on injective embeddings `f : Fin (k + 1) ↪ Fin n` and the
   counting function `partialPermDescentCard n k i` ($D(n, k, i)$), proving the `k = 0` evaluation
   `partialPermDescentCard_zero`.

## Main declarations

* `AlgebraicGeometry.GaiffiMonomial`, `AlgebraicGeometry.GaiffiMonomial.ValidTail`,
  `AlgebraicGeometry.GaiffiMonomial.ValidFactors`, `AlgebraicGeometry.GaiffiMonomial.deg`,
  `AlgebraicGeometry.GaiffiMonomial.support`, `AlgebraicGeometry.GaiffiMonomial.hookFactors`:
  Gaiffi nested-chain monomials, admissibility predicates, unit element `1`, degree, support, and
  canonical hook-factor list.
* `AlgebraicGeometry.GaiffiMonomial.hookPermEquiv`,
  `AlgebraicGeometry.GaiffiMonomial.ofFn_hookPermEquiv`,
  `AlgebraicGeometry.GaiffiMonomial.lec_hookPermEquiv`,
  `AlgebraicGeometry.GaiffiMonomial.deg_hookPermEquiv_symm`: bijection between Gaiffi monomials
  and permutations with rightmost hook of length at least `n - k`.
* `AlgebraicGeometry.GaiffiMonomial.card_deg_eq`,
  `AlgebraicGeometry.GaiffiMonomial.card_deg_eq_nontrivial`,
  `AlgebraicGeometry.GaiffiMonomial.card_zero_deg_eq`: degreewise Gaiffi monomial counts and
  `k = 0` specialization.
* `AlgebraicGeometry.partialPermDescentCount`, `AlgebraicGeometry.partialPermDescentCard`,
  `AlgebraicGeometry.partialPermDescentCard_zero`: partial permutation descent statistic and
  counts `D(n, k, i)`.
* `AlgebraicGeometry.gaiffiMonomial_witness_fin4`: concrete `Fin 4` nested-chain witness.
-/

@[expose] public section

namespace AlgebraicGeometry

section GaiffiMonomialDefs

/-- Tail-chain admissibility for a list of `(subset, exponent)` pairs following `prev`: each entry
`(I, α)` satisfies `prev ⊂ I`, `2 ≤ I.card - prev.card`, and `1 ≤ α < I.card - prev.card`. -/
def GaiffiMonomial.ValidTail {n : ℕ} (prev : Finset (Fin n)) :
    List (Finset (Fin n) × ℕ) → Prop
  | [] => True
  | (I, α) :: rest =>
    prev ⊂ I ∧ 2 ≤ I.card - prev.card ∧ 1 ≤ α ∧ α < I.card - prev.card ∧
      GaiffiMonomial.ValidTail I rest

/-- Admissibility condition for the nested chain `[(I₀, α₀), …, (I_{r-1}, α_{r-1})]` defining a
Gaiffi wonderful monomial in dimension `n` at truncation `k`: either empty (`[]`), or starting
with `I₀ ∈ coordArrangement n k`, `2 ≤ I₀.card`, `1 ≤ α₀ < I₀.card`, followed by a strictly
nested tail satisfying `GaiffiMonomial.ValidTail I₀`. -/
def GaiffiMonomial.ValidFactors (n k : ℕ) : List (Finset (Fin n) × ℕ) → Prop
  | [] => True
  | (I₀, α₀) :: rest =>
    I₀ ∈ coordArrangement n k ∧ 2 ≤ I₀.card ∧ 1 ≤ α₀ ∧ α₀ < I₀.card ∧
      GaiffiMonomial.ValidTail I₀ rest

@[simp, grind =]
theorem GaiffiMonomial.validTail_nil {n : ℕ} (prev : Finset (Fin n)) :
    GaiffiMonomial.ValidTail prev [] ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem GaiffiMonomial.validTail_cons {n : ℕ} (prev I : Finset (Fin n)) (α : ℕ)
    (rest : List (Finset (Fin n) × ℕ)) :
    GaiffiMonomial.ValidTail prev ((I, α) :: rest) ↔
      prev ⊂ I ∧ 2 ≤ I.card - prev.card ∧ 1 ≤ α ∧ α < I.card - prev.card ∧
        GaiffiMonomial.ValidTail I rest :=
  Iff.rfl

@[simp, grind =]
theorem GaiffiMonomial.validFactors_nil (n k : ℕ) :
    GaiffiMonomial.ValidFactors n k [] ↔ True :=
  Iff.rfl

@[simp, grind =]
theorem GaiffiMonomial.validFactors_cons (n k : ℕ) (I₀ : Finset (Fin n)) (α₀ : ℕ)
    (rest : List (Finset (Fin n) × ℕ)) :
    GaiffiMonomial.ValidFactors n k ((I₀, α₀) :: rest) ↔
      I₀ ∈ coordArrangement n k ∧ 2 ≤ I₀.card ∧ 1 ≤ α₀ ∧ α₀ < I₀.card ∧
        GaiffiMonomial.ValidTail I₀ rest :=
  Iff.rfl

/-- Decidable instance for `GaiffiMonomial.ValidTail`. -/
instance GaiffiMonomial.instDecidableValidTail {n : ℕ} (prev : Finset (Fin n)) :
    ∀ l : List (Finset (Fin n) × ℕ), Decidable (GaiffiMonomial.ValidTail prev l)
  | [] => isTrue trivial
  | (I, α) :: rest => by
    rw [GaiffiMonomial.validTail_cons]
    have hrest := GaiffiMonomial.instDecidableValidTail I rest
    exact inferInstance

/-- Decidable instance for `GaiffiMonomial.ValidFactors`. -/
instance GaiffiMonomial.instDecidableValidFactors (n k : ℕ) :
    ∀ l : List (Finset (Fin n) × ℕ), Decidable (GaiffiMonomial.ValidFactors n k l)
  | [] => isTrue trivial
  | (I₀, α₀) :: rest => by
    rw [GaiffiMonomial.validFactors_cons]
    infer_instance

/-- A **Gaiffi wonderful monomial** $\zeta_{I_0}^{\alpha_0} \cdots \zeta_{I_{r-1}}^{\alpha_{r-1}}$
for the truncated coordinate subspace arrangement `coordArrangement n k`, stored as the strictly
nested list `factors` of pairs `(I_j, α_j)` satisfying `GaiffiMonomial.ValidFactors n k`. -/
@[ext]
structure GaiffiMonomial (n k : ℕ) where
  /-- Strictly increasing chain of coordinate supports paired with positive exponents. -/
  factors : List (Finset (Fin n) × ℕ)
  /-- Proof of truncation admissibility, codimension-$> 1$ steps, and exponent bounds. -/
  valid : GaiffiMonomial.ValidFactors n k factors
  deriving DecidableEq

namespace GaiffiMonomial

section BasicAPI

variable {n k : ℕ}

/-- Two Gaiffi monomials with identical factor lists are equal. -/
theorem ext_factors {m₁ m₂ : GaiffiMonomial n k} (h : m₁.factors = m₂.factors) : m₁ = m₂ :=
  GaiffiMonomial.ext h

/-- Equality of Gaiffi monomials reduces to equality of their factor lists. -/
theorem ext_factors_iff {m₁ m₂ : GaiffiMonomial n k} : m₁ = m₂ ↔ m₁.factors = m₂.factors :=
  ⟨fun h ↦ h ▸ rfl, ext_factors⟩

/-- The empty-chain unit Gaiffi monomial `1`. -/
instance instOne (n k : ℕ) : One (GaiffiMonomial n k) where
  one := ⟨[], trivial⟩

/-- Canonical inhabited instance on `GaiffiMonomial n k` given by the unit monomial `1`. -/
instance instInhabited (n k : ℕ) : Inhabited (GaiffiMonomial n k) where
  default := 1

@[simp, grind =]
theorem one_factors (n k : ℕ) : (1 : GaiffiMonomial n k).factors = [] :=
  rfl

/-- The monomial degree $\sum_{j=0}^{r-1} \alpha_j$ of a Gaiffi monomial (half the topological
cohomological degree). -/
def deg (m : GaiffiMonomial n k) : ℕ :=
  (m.factors.map Prod.snd).sum

/-- Definitional expansion of `GaiffiMonomial.deg`. -/
theorem deg_def (m : GaiffiMonomial n k) : m.deg = (m.factors.map Prod.snd).sum :=
  rfl

@[simp, grind =]
theorem deg_one (n k : ℕ) : (1 : GaiffiMonomial n k).deg = 0 :=
  rfl

/-- Top cumulative support of a chain `(prev, l)` of coordinate subsets (`Finset.empty` when empty,
and `I_{r-1}` when nonempty). -/
def topSupport {n : ℕ} (prev : Finset (Fin n)) : List (Finset (Fin n) × ℕ) → Finset (Fin n)
  | [] => prev
  | (I, _) :: rest => topSupport I rest

@[simp, grind =]
theorem topSupport_nil {n : ℕ} (prev : Finset (Fin n)) : topSupport prev [] = prev :=
  rfl

@[simp, grind =]
theorem topSupport_cons {n : ℕ} (prev I : Finset (Fin n)) (α : ℕ)
    (rest : List (Finset (Fin n) × ℕ)) :
    topSupport prev ((I, α) :: rest) = topSupport I rest :=
  rfl

/-- Total coordinate support of a Gaiffi monomial `m` (the largest subset `I_{r-1}` appearing in
its chain, or `∅` for `1`). -/
def support (m : GaiffiMonomial n k) : Finset (Fin n) :=
  topSupport ∅ m.factors

/-- Definitional expansion of `GaiffiMonomial.support`. -/
theorem support_def (m : GaiffiMonomial n k) : m.support = topSupport ∅ m.factors :=
  rfl

@[simp, grind =]
theorem support_one (n k : ℕ) : (1 : GaiffiMonomial n k).support = ∅ :=
  rfl

/-- Canonical hook-factor list built recursively from `(prev, l)` by placing
`PaperLib.List.mkHookFinset (I \ prev) α` to the right of the hooks for `rest`. -/
def hookFactorsFrom {n : ℕ} (prev : Finset (Fin n)) :
    List (Finset (Fin n) × ℕ) → List (List (Fin n))
  | [] => []
  | (I, α) :: rest => hookFactorsFrom I rest ++ [PaperLib.List.mkHookFinset (I \ prev) α]

@[simp, grind =]
theorem hookFactorsFrom_nil {n : ℕ} (prev : Finset (Fin n)) : hookFactorsFrom prev [] = [] :=
  rfl

@[simp, grind =]
theorem hookFactorsFrom_cons {n : ℕ} (prev I : Finset (Fin n)) (α : ℕ)
    (rest : List (Finset (Fin n) × ℕ)) :
    hookFactorsFrom prev ((I, α) :: rest) =
      hookFactorsFrom I rest ++ [PaperLib.List.mkHookFinset (I \ prev) α] :=
  rfl

/-- The ordered list of canonical Gessel hooks `[η_{r-1}, …, η_0]` associated to `m`. -/
def hookFactors (m : GaiffiMonomial n k) : List (List (Fin n)) :=
  hookFactorsFrom ∅ m.factors

/-- Definitional expansion of `GaiffiMonomial.hookFactors`. -/
theorem hookFactors_def (m : GaiffiMonomial n k) : m.hookFactors = hookFactorsFrom ∅ m.factors :=
  rfl

@[simp, grind =]
theorem hookFactors_one (n k : ℕ) : (1 : GaiffiMonomial n k).hookFactors = [] :=
  rfl

end BasicAPI

end GaiffiMonomial

end GaiffiMonomialDefs

section HookPermBijectionHelpers

private lemma validTail_empty_of_validFactors {n k : ℕ} {l : List (Finset (Fin n) × ℕ)}
    (h : GaiffiMonomial.ValidFactors n k l) : GaiffiMonomial.ValidTail ∅ l := by
  cases l with
  | nil => trivial
  | cons hd rest =>
    rcases hd with ⟨I₀, α₀⟩
    obtain ⟨_, h2, h1, hlt, htail⟩ := h
    have hne : (∅ : Finset (Fin n)) ⊂ I₀ :=
      Finset.empty_ssubset.mpr (Finset.card_pos.mp (by omega))
    simpa only [GaiffiMonomial.validTail_cons, Finset.card_empty, Nat.sub_zero] using
      ⟨hne, h2, h1, hlt, htail⟩

private lemma subset_topSupport {n : ℕ} {prev : Finset (Fin n)} :
    ∀ {l : List (Finset (Fin n) × ℕ)},
      GaiffiMonomial.ValidTail prev l → prev ⊆ GaiffiMonomial.topSupport prev l
  | [], _ => Finset.Subset.rfl
  | (_, _) :: _, h =>
    h.1.subset.trans (subset_topSupport h.2.2.2.2)

private lemma hookFactorsFrom_spec {n : ℕ} :
    ∀ (prev : Finset (Fin n)) (l : List (Finset (Fin n) × ℕ)),
      GaiffiMonomial.ValidTail prev l →
      (∀ hk ∈ GaiffiMonomial.hookFactorsFrom prev l, PaperLib.List.IsHook hk) ∧
        (GaiffiMonomial.hookFactorsFrom prev l).flatten.Nodup ∧
        (GaiffiMonomial.hookFactorsFrom prev l).flatten.toFinset =
          GaiffiMonomial.topSupport prev l \ prev ∧
        ((GaiffiMonomial.hookFactorsFrom prev l).map List.wordInvCount).sum =
          (l.map Prod.snd).sum
  | prev, [], _ => by
    simp
  | prev, (I, α) :: rest, h => by
    obtain ⟨hsub, _, h1, hlt, htail⟩ := h
    obtain ⟨ih_hk, ih_nd, ih_tof, ih_sum⟩ := hookFactorsFrom_spec I rest htail
    have hcard_diff : (I \ prev).card = I.card - prev.card :=
      Finset.card_sdiff_of_subset hsub.subset
    have hα_lt : α < (I \ prev).card := hcard_diff ▸ hlt
    let hk := PaperLib.List.mkHookFinset (I \ prev) α
    have hhk : PaperLib.List.IsHook hk := PaperLib.List.isHook_mkHookFinset h1 hα_lt
    have hhk_nd : hk.Nodup := PaperLib.List.nodup_mkHookFinset (I \ prev) α
    have hhk_tof : hk.toFinset = I \ prev := PaperLib.List.toFinset_mkHookFinset (I \ prev) α
    have hhk_inv : hk.wordInvCount = α := PaperLib.List.wordInvCount_mkHookFinset hα_lt
    have hI_top : I ⊆ GaiffiMonomial.topSupport I rest := subset_topSupport htail
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [GaiffiMonomial.hookFactorsFrom_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih_hk x hx
      · exact hhk
    · rw [GaiffiMonomial.hookFactorsFrom_cons, List.flatten_append, List.flatten_singleton]
      refine List.nodup_append.mpr ⟨ih_nd, hhk_nd, fun x hx y hy e ↦ ?_⟩
      subst e
      have hx' : x ∈ GaiffiMonomial.topSupport I rest \ I := by
        rw [← ih_tof, List.mem_toFinset]
        exact hx
      have hy' : x ∈ I \ prev := by
        rw [← hhk_tof, List.mem_toFinset]
        exact hy
      exact (Finset.mem_sdiff.mp hx').2 (Finset.mem_sdiff.mp hy').1
    · rw [GaiffiMonomial.hookFactorsFrom_cons, List.flatten_append, List.flatten_singleton,
        List.toFinset_append, ih_tof, hhk_tof]
      change (GaiffiMonomial.topSupport I rest \ I) ∪ (I \ prev) =
        GaiffiMonomial.topSupport I rest \ prev
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨hxtop, hxI⟩ | ⟨hxI, hxprev⟩)
        · exact ⟨hxtop, fun hxprev ↦ hxI (hsub.subset hxprev)⟩
        · exact ⟨hI_top hxI, hxprev⟩
      · rintro ⟨hxtop, hxprev⟩
        by_cases hxI : x ∈ I
        · exact Or.inr ⟨hxI, hxprev⟩
        · exact Or.inl ⟨hxtop, hxI⟩
    · rw [GaiffiMonomial.hookFactorsFrom_cons, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, ih_sum, List.map_cons, List.sum_cons, hhk_inv,
        add_comm]

private lemma perm_flatten_reverse {α : Type*} :
    ∀ l : List (List α), l.flatten.Perm l.reverse.flatten
  | [] => List.Perm.refl []
  | x :: xs => by
    rw [List.flatten_cons, List.reverse_cons, List.flatten_append, List.flatten_singleton]
    exact (List.Perm.append_left x (perm_flatten_reverse xs)).trans List.perm_append_comm

private def factorsFromHooks {n : ℕ} (acc : Finset (Fin n)) :
    List (List (Fin n)) → List (Finset (Fin n) × ℕ)
  | [] => []
  | hk :: rest =>
    let acc' := acc ∪ hk.toFinset
    (acc', hk.wordInvCount) :: factorsFromHooks acc' rest

private lemma factorsFromHooks_spec {n : ℕ} :
    ∀ (acc : Finset (Fin n)) (l : List (List (Fin n))),
      l.flatten.Nodup →
      (∀ hk ∈ l, PaperLib.List.IsHook hk) →
      (∀ hk ∈ l, Disjoint acc hk.toFinset) →
      GaiffiMonomial.ValidTail acc (factorsFromHooks acc l) ∧
        GaiffiMonomial.hookFactorsFrom acc (factorsFromHooks acc l) = l.reverse ∧
        GaiffiMonomial.topSupport acc (factorsFromHooks acc l) = acc ∪ l.flatten.toFinset
  | acc, [], _, _, _ => by
    simp [factorsFromHooks]
  | acc, hk :: rest, hnd, hhk_all, hdisj => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    obtain ⟨hk_nd, rest_nd, hk_disj_rest⟩ := hnd
    have hhk : PaperLib.List.IsHook hk := hhk_all hk (by simp)
    have hrest_hk : ∀ x ∈ rest, PaperLib.List.IsHook x := fun x hx ↦ hhk_all x (by simp [hx])
    have hdisj_hk : Disjoint acc hk.toFinset := hdisj hk (by simp)
    have hrest_disj : ∀ x ∈ rest, Disjoint (acc ∪ hk.toFinset) x.toFinset := by
      intro x hx
      refine Finset.disjoint_union_left.mpr ⟨hdisj x (by simp [hx]), ?_⟩
      refine Finset.disjoint_left.mpr fun a ha_hk ha_x ↦ ?_
      rw [List.mem_toFinset] at ha_hk ha_x
      exact hk_disj_rest a ha_hk a (List.mem_flatten.mpr ⟨x, hx, ha_x⟩) rfl
    obtain ⟨ih_valid, ih_hooks, ih_top⟩ :=
      factorsFromHooks_spec (acc ∪ hk.toFinset) rest rest_nd hrest_hk hrest_disj
    have hcard_hk : hk.toFinset.card = hk.length := List.toFinset_card_of_nodup hk_nd
    have h2 : 2 ≤ hk.length := hhk.length_ge_two
    have h1 : 1 ≤ hk.wordInvCount := hhk.wordInvCount_pos
    have hlt : hk.wordInvCount < hk.length := hhk.wordInvCount_lt_length
    have hcard_union : (acc ∪ hk.toFinset).card = acc.card + hk.toFinset.card :=
      Finset.card_union_of_disjoint hdisj_hk
    have hsub : acc ⊂ acc ∪ hk.toFinset :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun heq ↦ by
          have hcard_eq := congrArg Finset.card heq
          omega⟩
    have hdiff_eq : (acc ∪ hk.toFinset).card - acc.card = hk.length := by omega
    have hcancel : (acc ∪ hk.toFinset) \ acc = hk.toFinset :=
      Finset.union_sdiff_cancel_left hdisj_hk
    have hmk_eq : PaperLib.List.mkHookFinset hk.toFinset hk.wordInvCount = hk :=
      (PaperLib.List.eq_mkHookFinset_of_isHook hk_nd rfl hhk rfl).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [factorsFromHooks, GaiffiMonomial.validTail_cons]
      refine ⟨hsub, ?_, h1, ?_, ih_valid⟩ <;> omega
    · rw [factorsFromHooks, GaiffiMonomial.hookFactorsFrom_cons, ih_hooks, hcancel, hmk_eq,
        List.reverse_cons]
    · rw [factorsFromHooks, GaiffiMonomial.topSupport_cons, ih_top, List.flatten_cons,
        List.toFinset_append, Finset.union_assoc]

private lemma factorsFromHooks_hookFactorsFrom_reverse {n : ℕ} :
    ∀ (prev : Finset (Fin n)) (l : List (Finset (Fin n) × ℕ)),
      GaiffiMonomial.ValidTail prev l →
      factorsFromHooks prev (GaiffiMonomial.hookFactorsFrom prev l).reverse = l
  | _, [], _ => rfl
  | prev, (I, α) :: rest, h => by
    obtain ⟨hsub, _, _, hlt, htail⟩ := h
    rw [GaiffiMonomial.hookFactorsFrom_cons, List.reverse_append, List.reverse_singleton,
      List.singleton_append, factorsFromHooks]
    have hcard_diff : (I \ prev).card = I.card - prev.card :=
      Finset.card_sdiff_of_subset hsub.subset
    have hα_lt : α < (I \ prev).card := hcard_diff ▸ hlt
    have hacc : prev ∪ (PaperLib.List.mkHookFinset (I \ prev) α).toFinset = I := by
      rw [PaperLib.List.toFinset_mkHookFinset, Finset.union_sdiff_of_subset hsub.subset]
    have hinv : (PaperLib.List.mkHookFinset (I \ prev) α).wordInvCount = α :=
      PaperLib.List.wordInvCount_mkHookFinset hα_lt
    rw [hacc, hinv, factorsFromHooks_hookFactorsFrom_reverse I rest htail]

private lemma gaiffiToWord_spec {n k : ℕ} (m : GaiffiMonomial n k) :
    let γ := (Finset.univ \ m.support).sort (· ≤ ·)
    let w := γ ++ m.hookFactors.flatten
    γ.Pairwise (· ≤ ·) ∧
      (∀ hk ∈ m.hookFactors, PaperLib.List.IsHook hk) ∧
      w.Nodup ∧
      w.length = n := by
  have ht := validTail_empty_of_validFactors m.valid
  obtain ⟨hhk, hnd_hks, htof_hks, _⟩ := hookFactorsFrom_spec ∅ m.factors ht
  let γ := (Finset.univ \ m.support).sort (· ≤ ·)
  have hγ_pair : γ.Pairwise (· ≤ ·) :=
    ((Finset.univ \ m.support).sortedLT_sort).pairwise.imp le_of_lt
  have hγ_nd : γ.Nodup := Finset.sort_nodup _ _
  have htof_sdiff : m.hookFactors.flatten.toFinset = m.support := by
    change (GaiffiMonomial.hookFactorsFrom ∅ m.factors).flatten.toFinset =
      GaiffiMonomial.topSupport ∅ m.factors
    simpa only [Finset.sdiff_empty] using htof_hks
  have hw_nd : (γ ++ m.hookFactors.flatten).Nodup := by
    refine List.nodup_append.mpr ⟨hγ_nd, hnd_hks, fun x hx y hy e ↦ ?_⟩
    subst e
    have hx' : x ∈ Finset.univ \ m.support := by
      simpa [γ] using (Finset.mem_sort (· ≤ ·)).mp hx
    have hy' : x ∈ m.support := by
      rw [← htof_sdiff, List.mem_toFinset]
      exact hy
    exact (Finset.mem_sdiff.mp hx').2 hy'
  have hw_tof : (γ ++ m.hookFactors.flatten).toFinset = Finset.univ := by
    rw [List.toFinset_append, htof_sdiff]
    ext x
    simp only [Finset.mem_union, List.mem_toFinset, γ, Finset.mem_sort, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    tauto
  have hw_len : (γ ++ m.hookFactors.flatten).length = n := by
    rw [← List.toFinset_card_of_nodup hw_nd, hw_tof, Finset.card_univ, Fintype.card_fin]
  exact ⟨hγ_pair, hhk, hw_nd, hw_len⟩

end HookPermBijectionHelpers

namespace GaiffiMonomial

section HookPermBijection

/-- **Hook-factorization bijection** (`\label{thm:wond-hook-factorization}`): for arbitrary
`n, k : ℕ`, Gaiffi monomials `GaiffiMonomial n k` are in computable bijection with permutations
`σ : Equiv.Perm (Fin n)` whose rightmost hook factor has length at least `n - k`. -/
@[no_expose]
def hookPermEquiv (n k : ℕ) :
    GaiffiMonomial n k ≃
      {σ : Equiv.Perm (Fin n) // n - k ≤ (PaperLib.Equiv.Perm.rightmostHook σ).length} where
  toFun m :=
    let sp := gaiffiToWord_spec m
    let w := (Finset.univ \ m.support).sort (· ≤ ·) ++ m.hookFactors.flatten
    let σ : Equiv.Perm (Fin n) :=
      (PaperLib.Equiv.Perm.permEquivNodupListFin n).symm ⟨w, sp.2.2.1, sp.2.2.2⟩
    ⟨σ, by
      have hof : List.ofFn σ = w := PaperLib.Equiv.Perm.ofFn_permEquivNodupListFin_symm n _
      rw [PaperLib.Equiv.Perm.rightmostHook_def, hof]
      dsimp only [w]
      cases hm : m.factors with
      | nil =>
        have hγ : ((Finset.univ \ (∅ : Finset (Fin n))).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
          ((Finset.univ \ (∅ : Finset (Fin n))).sortedLT_sort).pairwise.imp le_of_lt
        rw [support_def, hm, topSupport_nil, hookFactors_def, hm, hookFactorsFrom_nil,
          List.flatten_nil, List.append_nil, PaperLib.List.rightmostHookFactor_of_pairwise hγ,
          Finset.length_sort, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin]
        exact Nat.sub_le n k
      | cons hd rest =>
        rcases hd with ⟨I₀, α₀⟩
        have hvalid := m.valid
        rw [hm, validFactors_cons] at hvalid
        obtain ⟨hI₀_arr, _, h1, hlt, _⟩ := hvalid
        have hI₀_mem : n - k ≤ I₀.card := mem_coordArrangement_iff.mp hI₀_arr
        have hhk₀ : PaperLib.List.IsHook (PaperLib.List.mkHookFinset (I₀ \ ∅) α₀) := by
          simpa only [Finset.sdiff_empty] using PaperLib.List.isHook_mkHookFinset h1 hlt
        rw [hookFactors_def, hm, hookFactorsFrom_cons, List.flatten_append,
          List.flatten_singleton, ← List.append_assoc,
          PaperLib.List.rightmostHookFactor_append_isHook _ hhk₀,
          PaperLib.List.length_mkHookFinset, Finset.sdiff_empty]
        exact hI₀_mem⟩
  invFun σ :=
    let w := List.ofFn σ.1
    let hks := (PaperLib.List.hookFactorization w).2
    have hw_nd : w.Nodup := List.nodup_ofFn.mpr σ.1.injective
    have hcat : (PaperLib.List.hookFactorization w).1 ++ hks.flatten = w :=
      PaperLib.List.hookFactorization_flatten w
    have hhks_flat_nd : hks.flatten.Nodup :=
      (List.nodup_append.mp (hcat ▸ hw_nd)).2.1
    have hrev_nd : hks.reverse.flatten.Nodup :=
      (perm_flatten_reverse hks).nodup_iff.mp hhks_flat_nd
    have hrev_hk : ∀ hk ∈ hks.reverse, PaperLib.List.IsHook hk := fun hk hmem ↦
      PaperLib.List.hookFactorization_snd_isHook w hk (List.mem_reverse.mp hmem)
    have hspec := factorsFromHooks_spec (∅ : Finset (Fin n)) hks.reverse hrev_nd hrev_hk
      (fun _ _ ↦ Finset.disjoint_empty_left _)
    ⟨factorsFromHooks ∅ hks.reverse, by
      cases hrev : hks.reverse with
      | nil =>
        rw [factorsFromHooks, validFactors_nil]
        trivial
      | cons hk₀ rest =>
        have hvalid_tail := hspec.1
        rw [hrev, factorsFromHooks, validTail_cons] at hvalid_tail
        obtain ⟨_, h2, h1, hlt, htail⟩ := hvalid_tail
        have hhk₀_mem : hk₀ ∈ hks := List.mem_reverse.mp (by rw [hrev]; simp)
        have hhk₀_isHook : PaperLib.List.IsHook hk₀ :=
          PaperLib.List.hookFactorization_snd_isHook w hk₀ hhk₀_mem
        have hhks_eq : hks = rest.reverse ++ [hk₀] := by
          have := congrArg List.reverse hrev
          simpa [List.reverse_reverse] using this
        have hcat' : ((PaperLib.List.hookFactorization w).1 ++ rest.reverse.flatten) ++ hk₀ = w :=
          by
            simpa only [hhks_eq, List.flatten_append, List.flatten_singleton, List.append_assoc]
              using hcat
        have hrm_eq : PaperLib.Equiv.Perm.rightmostHook σ.1 = hk₀ := by
          rw [PaperLib.Equiv.Perm.rightmostHook_def,
            show List.ofFn σ.1 =
                ((PaperLib.List.hookFactorization w).1 ++ rest.reverse.flatten) ++ hk₀ from
              hcat'.symm,
            PaperLib.List.rightmostHookFactor_append_isHook _ hhk₀_isHook]
        have hk₀_nd : hk₀.Nodup :=
          (PaperLib.List.hookFactorization_nodup_pieces hw_nd).2 hk₀ hhk₀_mem
        have hcard_I₀ : (∅ ∪ hk₀.toFinset).card = hk₀.length := by
          rw [Finset.empty_union, List.toFinset_card_of_nodup hk₀_nd]
        have hI₀_arr : ∅ ∪ hk₀.toFinset ∈ coordArrangement n k := by
          rw [mem_coordArrangement_iff, hcard_I₀, ← hrm_eq]
          exact σ.2
        rw [factorsFromHooks, validFactors_cons]
        refine ⟨hI₀_arr, ?_, h1, ?_, htail⟩ <;> simpa using ‹_›⟩
  left_inv m := ext_factors <| by
    let sp := gaiffiToWord_spec m
    let w := (Finset.univ \ m.support).sort (· ≤ ·) ++ m.hookFactors.flatten
    have hof :
        List.ofFn ((PaperLib.Equiv.Perm.permEquivNodupListFin n).symm ⟨w, sp.2.2.1, sp.2.2.2⟩) =
          w :=
      PaperLib.Equiv.Perm.ofFn_permEquivNodupListFin_symm n _
    have hfact :
        PaperLib.List.hookFactorization w =
          ((Finset.univ \ m.support).sort (· ≤ ·), m.hookFactors) :=
      (PaperLib.List.eq_hookFactorization_of_spec sp.1 sp.2.1 rfl).symm
    change factorsFromHooks ∅
      (PaperLib.List.hookFactorization
        (List.ofFn ((PaperLib.Equiv.Perm.permEquivNodupListFin n).symm
          ⟨w, sp.2.2.1, sp.2.2.2⟩))).2.reverse =
      m.factors
    rw [hof, hfact]
    exact factorsFromHooks_hookFactorsFrom_reverse ∅ m.factors
      (validTail_empty_of_validFactors m.valid)
  right_inv σ := Subtype.ext <| by
    apply DFunLike.coe_injective
    apply List.ofFn_injective
    let w := List.ofFn σ.1
    let γ := (PaperLib.List.hookFactorization w).1
    let hks := (PaperLib.List.hookFactorization w).2
    have hw_nd : w.Nodup := List.nodup_ofFn.mpr σ.1.injective
    have hcat : γ ++ hks.flatten = w := PaperLib.List.hookFactorization_flatten w
    have hγ_pair : γ.Pairwise (· ≤ ·) := PaperLib.List.hookFactorization_fst_pairwise w
    obtain ⟨hγ_nd, _⟩ := PaperLib.List.hookFactorization_nodup_pieces hw_nd
    have hhks_flat_nd : hks.flatten.Nodup :=
      (List.nodup_append.mp (hcat ▸ hw_nd)).2.1
    have hrev_nd : hks.reverse.flatten.Nodup :=
      (perm_flatten_reverse hks).nodup_iff.mp hhks_flat_nd
    have hrev_hk : ∀ hk ∈ hks.reverse, PaperLib.List.IsHook hk := fun hk hmem ↦
      PaperLib.List.hookFactorization_snd_isHook w hk (List.mem_reverse.mp hmem)
    have hspec := factorsFromHooks_spec (∅ : Finset (Fin n)) hks.reverse hrev_nd hrev_hk
      (fun _ _ ↦ Finset.disjoint_empty_left _)
    have hhooks_eq : hookFactorsFrom ∅ (factorsFromHooks ∅ hks.reverse) = hks := by
      rw [hspec.2.1, List.reverse_reverse]
    have htop_eq : topSupport ∅ (factorsFromHooks ∅ hks.reverse) = hks.flatten.toFinset := by
      rw [hspec.2.2, Finset.empty_union]
      ext x
      simp only [List.mem_toFinset, (perm_flatten_reverse hks).mem_iff]
    have hw_tof : w.toFinset = Finset.univ := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true, w]
      obtain ⟨i, rfl⟩ := σ.1.surjective x
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    have hγ_tof : γ.toFinset = Finset.univ \ hks.flatten.toFinset := by
      have hdisj := (List.nodup_append.mp (hcat ▸ hw_nd)).2.2
      have hunion : γ.toFinset ∪ hks.flatten.toFinset = Finset.univ := by
        rw [← List.toFinset_append, hcat, hw_tof]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hx hx_flat
        exact hdisj x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hx_flat) rfl
      · intro hx_flat
        have hx_union : x ∈ γ.toFinset ∪ hks.flatten.toFinset := hunion ▸ Finset.mem_univ x
        exact (Finset.mem_union.mp hx_union).resolve_right hx_flat
    have hsort_perm : ((Finset.univ \ hks.flatten.toFinset).sort (· ≤ ·)).Perm γ := by
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hγ_nd).mpr fun x ↦ ?_
      rw [Finset.mem_sort, ← hγ_tof, List.mem_toFinset]
    have hsort_eq : (Finset.univ \ hks.flatten.toFinset).sort (· ≤ ·) = γ :=
      hsort_perm.eq_of_pairwise'
        (((Finset.univ \ hks.flatten.toFinset).sortedLT_sort).pairwise.imp le_of_lt) hγ_pair
    rw [PaperLib.Equiv.Perm.ofFn_permEquivNodupListFin_symm]
    change ((Finset.univ \ topSupport ∅ (factorsFromHooks ∅ hks.reverse)).sort (· ≤ ·) ++
        (hookFactorsFrom ∅ (factorsFromHooks ∅ hks.reverse)).flatten) = w
    rw [hhooks_eq, htop_eq, hsort_eq, hcat]

/-- Explicit one-line word formula for `(hookPermEquiv n k m).1`: the sorted complement
`(Finset.univ \ m.support).sort (· ≤ ·)` followed by `m.hookFactors.flatten`. -/
@[simp, grind =]
theorem ofFn_hookPermEquiv (n k : ℕ) (m : GaiffiMonomial n k) :
    List.ofFn (hookPermEquiv n k m).1 =
      (Finset.univ \ m.support).sort (· ≤ ·) ++ m.hookFactors.flatten := by
  exact PaperLib.Equiv.Perm.ofFn_permEquivNodupListFin_symm n _

/-- Computable `Fintype` instance on `GaiffiMonomial n k` via `hookPermEquiv n k`. -/
instance instFintype (n k : ℕ) : Fintype (GaiffiMonomial n k) :=
  Fintype.ofEquiv _ (hookPermEquiv n k).symm

@[simp, grind =]
theorem hookPermEquiv_one (n k : ℕ) :
    (hookPermEquiv n k 1).1 = 1 := by
  apply DFunLike.coe_injective
  apply List.ofFn_injective
  rw [ofFn_hookPermEquiv, support_one, hookFactors_one, List.flatten_nil, List.append_nil,
    Finset.sdiff_empty]
  have h1 : (List.ofFn (1 : Equiv.Perm (Fin n))).Pairwise (· ≤ ·) :=
    PaperLib.List.pairwise_le_ofFn_perm_iff.mpr rfl
  have h1_nd : (List.ofFn (1 : Equiv.Perm (Fin n))).Nodup :=
    List.nodup_ofFn.mpr (1 : Equiv.Perm (Fin n)).injective
  have hperm : (Finset.univ.sort (· ≤ · : Fin n → Fin n → Prop)).Perm
      (List.ofFn (1 : Equiv.Perm (Fin n))) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) h1_nd).mpr fun x ↦ ?_
    simp only [Finset.mem_sort, Finset.mem_univ, List.mem_ofFn, Equiv.Perm.coe_one, id_eq,
      exists_apply_eq_apply]
  exact hperm.eq_of_pairwise' ((Finset.univ.sortedLT_sort).pairwise.imp le_of_lt) h1

@[simp, grind =]
theorem hookPermEquiv_symm_one (n k : ℕ) :
    (hookPermEquiv n k).symm
        ⟨1, by rw [PaperLib.Equiv.Perm.length_rightmostHook_one]; exact Nat.sub_le n k⟩ = 1 :=
  (hookPermEquiv n k).injective (Subtype.ext (by simp))

/-- `hookPermEquiv` sends Gaiffi monomial degree `m.deg` to the Foata--Han statistic
`PaperLib.Equiv.Perm.lec (hookPermEquiv n k m).1`. -/
@[simp, grind =]
theorem lec_hookPermEquiv (n k : ℕ) (m : GaiffiMonomial n k) :
    PaperLib.Equiv.Perm.lec (hookPermEquiv n k m).1 = m.deg := by
  have sp := gaiffiToWord_spec m
  have hfact :
      PaperLib.List.hookFactorization
          ((Finset.univ \ m.support).sort (· ≤ ·) ++ m.hookFactors.flatten) =
        ((Finset.univ \ m.support).sort (· ≤ ·), m.hookFactors) :=
    (PaperLib.List.eq_hookFactorization_of_spec sp.1 sp.2.1 rfl).symm
  have hspec := hookFactorsFrom_spec ∅ m.factors (validTail_empty_of_validFactors m.valid)
  rw [PaperLib.Equiv.Perm.lec_def, ofFn_hookPermEquiv, PaperLib.List.lec_def, hfact]
  exact hspec.2.2.2

/-- The inverse equivalence `(hookPermEquiv n k).symm` sends `PaperLib.Equiv.Perm.lec σ.1` to
monomial degree `deg`. -/
@[simp, grind =]
theorem deg_hookPermEquiv_symm (n k : ℕ)
    (σ : {σ : Equiv.Perm (Fin n) // n - k ≤ (PaperLib.Equiv.Perm.rightmostHook σ).length}) :
    ((hookPermEquiv n k).symm σ).deg = PaperLib.Equiv.Perm.lec σ.1 := by
  rw [← lec_hookPermEquiv n k, Equiv.apply_symm_apply]

/-- For arbitrary `n, k, i : ℕ`, the number of Gaiffi monomials `m : GaiffiMonomial n k` of
degree `i` equals the number of permutations `σ : Equiv.Perm (Fin n)` with
`PaperLib.Equiv.Perm.lec σ = i` and `n - k ≤ (PaperLib.Equiv.Perm.rightmostHook σ).length`. -/
theorem card_deg_eq (n k i : ℕ) :
    (Finset.univ.filter fun m : GaiffiMonomial n k ↦ m.deg = i).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        PaperLib.Equiv.Perm.lec σ = i ∧
          n - k ≤ (PaperLib.Equiv.Perm.rightmostHook σ).length).card := by
  refine Finset.card_bij (fun m _ ↦ (hookPermEquiv n k m).1) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact ⟨(lec_hookPermEquiv n k m).trans hm, (hookPermEquiv n k m).2⟩
  · intro m₁ _ m₂ _ heq
    exact (hookPermEquiv n k).injective (Subtype.ext heq)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨(hookPermEquiv n k).symm ⟨σ, hσ.2⟩, ?_, ?_⟩
    · simp [hσ.1]
    · exact congrArg Subtype.val ((hookPermEquiv n k).apply_symm_apply ⟨σ, hσ.2⟩)

/-- For `0 < i`, the number of Gaiffi monomials `m : GaiffiMonomial n k` of degree `i` equals the
number of permutations `σ : Equiv.Perm (Fin n)` with `PaperLib.Equiv.Perm.lec σ = i` and
nontrivial rightmost hook `PaperLib.Equiv.Perm.rightmostHook? σ = some hk` of length at least
`n - k`. -/
theorem card_deg_eq_nontrivial (n k : ℕ) {i : ℕ} (hi : 0 < i) :
    (Finset.univ.filter fun m : GaiffiMonomial n k ↦ m.deg = i).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        PaperLib.Equiv.Perm.lec σ = i ∧
          ∃ hk, PaperLib.Equiv.Perm.rightmostHook? σ = some hk ∧ n - k ≤ hk.length).card := by
  rw [card_deg_eq n k i]
  refine congrArg Finset.card (Finset.filter_congr fun σ _ ↦ ?_)
  constructor
  · rintro ⟨hlec, hlen⟩
    have hne : σ ≠ 1 := PaperLib.Equiv.Perm.lec_pos_iff.mp (hlec ▸ hi)
    obtain ⟨hk, hrq⟩ :=
      Option.isSome_iff_exists.mp (PaperLib.Equiv.Perm.rightmostHook?_isSome_iff.mpr hne)
    exact ⟨hlec, hk, hrq, (PaperLib.Equiv.Perm.rightmostHook_eq_of_rightmostHook? hrq) ▸ hlen⟩
  · rintro ⟨hlec, hk, hrq, hlen⟩
    exact ⟨hlec, (PaperLib.Equiv.Perm.rightmostHook_eq_of_rightmostHook? hrq) ▸ hlen⟩

/-- Base-case count at `k = 0` (`\label{thm:wond-hook-factorization}`(ii)): whenever `0 < n`, the
number of Gaiffi monomials in `GaiffiMonomial n 0` of degree `i` is `1` if `i < n` and `0`
otherwise. -/
theorem card_zero_deg_eq {n : ℕ} (hn : 0 < n) (i : ℕ) :
    (Finset.univ.filter fun m : GaiffiMonomial n 0 ↦ m.deg = i).card =
      if i < n then 1 else 0 := by
  have hsingle (m : GaiffiMonomial n 0) :
      m.factors = [] ∨ ∃ α, 1 ≤ α ∧ α < n ∧ m.factors = [(Finset.univ, α)] := by
    cases hf : m.factors with
    | nil => exact Or.inl rfl
    | cons hd rest =>
      rcases hd with ⟨I₀, α₀⟩
      have hval := m.valid
      rw [hf, validFactors_cons] at hval
      obtain ⟨hI₀_arr, _, h1, hlt, htail⟩ := hval
      rw [coordArrangement_zero, Finset.mem_singleton] at hI₀_arr
      subst hI₀_arr
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons hd' rest' =>
          rcases hd' with ⟨I₁, α₁⟩
          rw [validTail_cons] at htail
          exact absurd htail.1 (not_ssubset_of_subset (Finset.subset_univ I₁))
      subst hrest
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      exact Or.inr ⟨α₀, h1, hlt, rfl⟩
  by_cases hi0 : i = 0
  · subst hi0
    have hfilt : (Finset.univ.filter fun m : GaiffiMonomial n 0 ↦ m.deg = 0) = {1} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hdeg
        rcases hsingle m with hnil | ⟨α, h1, _, hf⟩
        · exact ext_factors hnil
        · have : m.deg = α := by rw [deg_def, hf]; simp
          omega
      · rintro rfl
        exact deg_one n 0
    rw [hfilt, Finset.card_singleton, ite_eq_left (by omega)]
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    by_cases hin : i < n
    · have h2 : 2 ≤ (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hvalid₀ : ValidFactors n 0 [(Finset.univ, i)] := by
        rw [validFactors_cons, coordArrangement_zero]
        refine ⟨Finset.mem_singleton_self _, h2, hi_pos, ?_, trivial⟩
        rw [Finset.card_univ, Fintype.card_fin]
        exact hin
      let m₀ : GaiffiMonomial n 0 := ⟨[(Finset.univ, i)], hvalid₀⟩
      have hm₀_deg : m₀.deg = i := by simp [m₀, deg_def]
      have hfilt : (Finset.univ.filter fun m : GaiffiMonomial n 0 ↦ m.deg = i) = {m₀} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hdeg
          rcases hsingle m with hnil | ⟨α, _, _, hf⟩
          · have : m.deg = 0 := by rw [deg_def, hnil]; rfl
            omega
          · have hdeg' : m.deg = α := by rw [deg_def, hf]; simp
            have hαi : α = i := hdeg'.symm.trans hdeg
            subst hαi
            exact ext_factors hf
        · rintro rfl
          exact hm₀_deg
      rw [hfilt, Finset.card_singleton, ite_eq_left hin]
    · have hfilt : (Finset.univ.filter fun m : GaiffiMonomial n 0 ↦ m.deg = i) = ∅ := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hdeg
        rcases hsingle m with hnil | ⟨α, _, hαn, hf⟩
        · have : m.deg = 0 := by rw [deg_def, hnil]; rfl
          omega
        · have hdeg' : m.deg = α := by rw [deg_def, hf]; simp
          omega
      rw [hfilt, Finset.card_empty, ite_eq_right hin]

end HookPermBijection

end GaiffiMonomial

section PartialPermDescents

/-- The partial permutation descent count $\mathrm{des}_{\mathrm{inj}}(f)$ of an injective
map $f : \mathrm{Fin}\ (k + 1) \hookrightarrow \mathrm{Fin}\ n$, counting adjacent descents
$f(j + 1) < f(j)$ together with elements $a \in \mathrm{Fin}\ n \setminus \mathrm{im}(f)$
satisfying $f(0) < a$. -/
def partialPermDescentCount {n k : ℕ} (f : Fin (k + 1) ↪ Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ f j.succ < f j.castSucc).card +
    ((Finset.univ \ Finset.univ.image f).filter fun a : Fin n ↦ f 0 < a).card

/-- Definitional expansion of `partialPermDescentCount`. -/
theorem partialPermDescentCount_def {n k : ℕ} (f : Fin (k + 1) ↪ Fin n) :
    partialPermDescentCount f =
      (Finset.univ.filter fun j : Fin k ↦ f j.succ < f j.castSucc).card +
        ((Finset.univ \ Finset.univ.image f).filter fun a : Fin n ↦ f 0 < a).card :=
  rfl

/-- The count $D(n, k, i)$ of injective embeddings `f : Fin (k + 1) ↪ Fin n` with
`partialPermDescentCount f = i`. -/
noncomputable def partialPermDescentCard (n k i : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin (k + 1) ↪ Fin n ↦ partialPermDescentCount f = i).card

/-- Definitional expansion of `partialPermDescentCard`. -/
theorem partialPermDescentCard_def (n k i : ℕ) :
    partialPermDescentCard n k i =
      (Finset.univ.filter fun f : Fin (k + 1) ↪ Fin n ↦ partialPermDescentCount f = i).card :=
  rfl

/-- Base-case count $D(n, 0, i)$ (`\label{thm:wond-hook-factorization}`(ii)): for all `n, i : ℕ`,
`partialPermDescentCard n 0 i` equals `1` if `i < n` and `0` otherwise. -/
theorem partialPermDescentCard_zero (n i : ℕ) :
    partialPermDescentCard n 0 i = if i < n then 1 else 0 := by
  let e₀ : (Fin 1 ↪ Fin n) ≃ Fin n :=
    { toFun := fun f ↦ f 0
      invFun := fun x ↦ ⟨fun _ ↦ x, fun a b _ ↦ Subsingleton.elim a b⟩
      left_inv := fun f ↦ DFunLike.ext _ _ fun j ↦ by
        change f 0 = f j
        rw [Subsingleton.elim j 0]
      right_inv := fun _ ↦ rfl }
  let e : (Fin 1 ↪ Fin n) ≃ Fin n := e₀.trans Fin.revPerm
  have hcount (f : Fin 1 ↪ Fin n) : partialPermDescentCount f = (e f).val := by
    let x := f 0
    have h0 : (Finset.univ.filter fun j : Fin 0 ↦ f j.succ < f j.castSucc).card = 0 := by
      simp
    have himg : Finset.univ.image f = {x} := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨j, hj⟩ ↦ by rw [Subsingleton.elim j 0] at hj; exact hj.symm, fun h ↦ ⟨0, h.symm⟩⟩
    have hfilt :
        ((Finset.univ \ Finset.univ.image f).filter fun a : Fin n ↦ f 0 < a) =
          Finset.univ.filter fun a : Fin n ↦ x < a := by
      rw [himg]
      ext a
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
    have himg_val :
        (Finset.univ.filter fun a : Fin n ↦ x < a).image Fin.val =
          Finset.Ico (x.val + 1) n := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨a, hxa, hm⟩ ↦ hm ▸ ⟨hxa, a.isLt⟩, fun ⟨hxm, hmn⟩ ↦ ⟨⟨m, hmn⟩, hxm, rfl⟩⟩
    rw [partialPermDescentCount_def, h0, zero_add, hfilt,
      ← Finset.card_image_of_injective _ Fin.val_injective, himg_val, Nat.card_Ico]
    change n - (x.val + 1) = (Fin.revPerm (e₀ f)).val
    simp [e₀, x, Fin.val_rev]
  have hcard :
      partialPermDescentCard n 0 i =
        (Finset.univ.filter fun y : Fin n ↦ y.val = i).card := by
    rw [partialPermDescentCard_def]
    refine Finset.card_equiv e fun f ↦ ?_
    simp [hcount f]
  rw [hcard]
  split_ifs with hin
  · have hfilt : (Finset.univ.filter fun y : Fin n ↦ y.val = i) = {⟨i, hin⟩} := by
      ext y
      simp [Fin.ext_iff]
    rw [hfilt, Finset.card_singleton]
  · have hfilt : (Finset.univ.filter fun y : Fin n ↦ y.val = i) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hy
      exact hin (hy ▸ y.isLt)
    rw [hfilt, Finset.card_empty]

end PartialPermDescents

section ConcreteWitnesses

/-- Concrete witness on `Fin 4` (`n = 4, k = 2`): the nested chain `({0, 1}, 1), ({0, 1, 2, 3}, 1)`
forms a valid `GaiffiMonomial 4 2` of degree `2`, sent by `hookPermEquiv` to `[3, 2, 1, 0]` with
`lec = 2` and rightmost hook `[1, 0]`. -/
theorem gaiffiMonomial_witness_fin4 :
    let factors : List (Finset (Fin 4) × ℕ) := [({0, 1}, 1), (Finset.univ, 1)]
    have hv : GaiffiMonomial.ValidFactors 4 2 factors := by decide
    let m : GaiffiMonomial 4 2 := ⟨factors, hv⟩
    m.deg = 2 ∧
      List.ofFn (GaiffiMonomial.hookPermEquiv 4 2 m).1 = [3, 2, 1, 0] ∧
      PaperLib.Equiv.Perm.lec (GaiffiMonomial.hookPermEquiv 4 2 m).1 = 2 ∧
      PaperLib.Equiv.Perm.rightmostHook (GaiffiMonomial.hookPermEquiv 4 2 m).1 = [1, 0] := by
  intro factors hv m
  have hdeg : m.deg = 2 := by
    simp [m, factors, GaiffiMonomial.deg_def]
  have hword : List.ofFn (GaiffiMonomial.hookPermEquiv 4 2 m).1 = [3, 2, 1, 0] := by
    have hhk₂ : ([3, 2] : List (Fin 4)) =
        PaperLib.List.mkHookFinset (Finset.univ \ ({0, 1} : Finset (Fin 4))) 1 :=
      PaperLib.List.eq_mkHookFinset_of_isHook (by decide) (by ext x; fin_cases x <;> decide)
        ((PaperLib.List.isHook_cons_cons _ _ _).mpr ⟨by decide, by decide⟩)
        (by
          simp only [List.wordInvCount_cons, List.wordInvCount_nil, List.countP_cons,
            List.countP_nil]
          decide)
    have hhk₁ : ([1, 0] : List (Fin 4)) =
        PaperLib.List.mkHookFinset (({0, 1} : Finset (Fin 4)) \ ∅) 1 :=
      PaperLib.List.eq_mkHookFinset_of_isHook (by decide) (by ext x; fin_cases x <;> decide)
        ((PaperLib.List.isHook_cons_cons _ _ _).mpr ⟨by decide, by decide⟩)
        (by
          simp only [List.wordInvCount_cons, List.wordInvCount_nil, List.countP_cons,
            List.countP_nil]
          decide)
    have hsupp : m.support = Finset.univ := rfl
    have hhooks : m.hookFactors = [[3, 2], [1, 0]] := by
      simp only [m, factors, GaiffiMonomial.hookFactors_def, GaiffiMonomial.hookFactorsFrom_cons,
        GaiffiMonomial.hookFactorsFrom_nil, List.nil_append, ← hhk₂, ← hhk₁]
      rfl
    rw [GaiffiMonomial.ofFn_hookPermEquiv, hsupp, Finset.sdiff_self, Finset.sort_empty,
      List.nil_append, hhooks]
    rfl
  have hlec : PaperLib.Equiv.Perm.lec (GaiffiMonomial.hookPermEquiv 4 2 m).1 = 2 := by
    rw [GaiffiMonomial.lec_hookPermEquiv, hdeg]
  have hrm : PaperLib.Equiv.Perm.rightmostHook (GaiffiMonomial.hookPermEquiv 4 2 m).1 = [1, 0] := by
    rw [PaperLib.Equiv.Perm.rightmostHook_def, hword]
    have hhk : PaperLib.List.IsHook ([1, 0] : List (Fin 4)) :=
      (PaperLib.List.isHook_cons_cons _ _ _).mpr ⟨by decide, by decide⟩
    exact PaperLib.List.rightmostHookFactor_append_isHook [3, 2] hhk
  exact ⟨hdeg, hword, hlec, hrm⟩

end ConcreteWitnesses

end AlgebraicGeometry
