module

public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import Mathlib.Algebra.MvPolynomial.CommRing

import PaperLib.Combinatorics.Matroid.Rank
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Delete
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Division-Free Four-Parameter Tutte–Grothendieck Recipe

Develops the division-free four-parameter Tutte–Grothendieck recipe `tutteRecipe` on finite
matroids `Matroid α` under standard Lean axioms, together with supporting finite powerset,
inclusion–exclusion, and rank–nullity identities.

Note: `PaperLib.Combinatorics.Matroid.TutteUniversality` is unimportable on `HEAD` due to its
transitive dependency (`Matroid.TutteSlice` → `StructuralDecomposition.TutteExcludedMinor`) on
failing upstream modules `PaperLib.Combinatorics.Graph.Bipartite` and
`PaperLib.Combinatorics.Graph.Degree`.

## Main declarations
- `tutteRecipe`, `tutteRecipe_def`, `tutteRecipe_eq_finsum_powerset`: the division-free
  four-parameter recipe `R_M(a, b, x, y)`.
- `map_tutteRecipe`, `tutteRecipe_eq_mul_aeval`, `tutteRecipe_one_one`: ring-homomorphism invariance
  and factorization through `Matroid.tuttePoly`.
- `tutteRecipe_of_ground_empty`, `IsLoop.tutteRecipe_eq`, `IsColoop.tutteRecipe_eq`,
  `IsColoop.tutteRecipe_eq_deleteElem`, `tutteRecipe_eq_add_of_not_isLoop_of_not_isColoop`:
  Tutte–Grothendieck normalization and deletion–contraction recurrences.
- `disjointSum_tutteRecipe`, `dual_tutteRecipe`, `Iso.tutteRecipe_eq`: disjoint-sum
  multiplicativity, Whitney duality, and isomorphism invariance.
- `tutteRecipe_universal`, `tutteRecipe_universal_aeval`: Brylawski / Oxley–Welsh universality
  and uniqueness theorems.
-/

public section

open Set Function
open scoped Matroid

universe u v w

namespace Combinatorics.ZaslavskyWhitneyEdmonds

/-! ### 1. Powerset, Inclusion–Exclusion, and Rank–Nullity Helpers -/

private lemma finsum_mem_powerset_sdiff_elem {α R : Type*} [AddCommMonoid R]
    {s : Set α} (hs : s.Finite) {x : α} (hx : x ∈ s) (f : Set α → R) :
    ∑ᶠ A ∈ 𝒫 s, f A = ∑ᶠ A ∈ 𝒫 (s \ {x}), (f A + f (insert x A)) := by
  have hpow : 𝒫 s = 𝒫 (s \ {x}) ∪ insert x '' 𝒫 (s \ {x}) := by
    ext A; simp only [mem_powerset_iff, mem_union, mem_image]
    by_cases hxA : x ∈ A
    · refine ⟨fun hA ↦ Or.inr ⟨A \ {x}, fun y hy ↦ ⟨hA hy.1, hy.2⟩,
        by rw [insert_sdiff_singleton, insert_eq_of_mem hxA]⟩, ?_⟩
      rintro (h | ⟨B, hB, rfl⟩)
      · exact h.trans sdiff_subset
      · exact insert_subset hx (hB.trans sdiff_subset)
    · refine ⟨fun hA ↦ Or.inl fun y hy ↦ ⟨hA hy, fun h ↦ hxA (h ▸ hy)⟩, ?_⟩
      rintro (h | ⟨B, _, rfl⟩)
      · exact h.trans sdiff_subset
      · exact (hxA (mem_insert x B)).elim
  have hdisj : Disjoint (𝒫 (s \ {x})) (insert x '' 𝒫 (s \ {x})) := by
    rw [disjoint_left]; rintro A hA ⟨B, _, rfl⟩; exact (hA (mem_insert x B)).2 rfl
  have hinj : InjOn (insert x) (𝒫 (s \ {x})) := fun A hA B hB hEq ↦ by
    simpa [insert_sdiff_self_of_notMem (fun h ↦ (hA h).2 rfl),
      insert_sdiff_self_of_notMem (fun h ↦ (hB h).2 rfl)] using congrArg (· \ {x}) hEq
  rw [hpow, finsum_mem_union hdisj hs.sdiff.powerset (hs.sdiff.powerset.image _),
    finsum_mem_image hinj, ← finsum_mem_add_distrib hs.sdiff.powerset]

private lemma finsum_powerset_neg_one_pow_card {α : Type*} {s : Set α} (hs : s.Finite) :
    ∑ᶠ A ∈ 𝒫 s, (-1 : ℤ) ^ A.ncard = if s = ∅ then 1 else 0 := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert x t hxt ht _ =>
    rw [finsum_mem_powerset_sdiff_elem (ht.insert x) (mem_insert x t),
      insert_sdiff_self_of_notMem hxt]
    have hterm : ∀ A ∈ 𝒫 t, (-1 : ℤ) ^ A.ncard + (-1 : ℤ) ^ (insert x A).ncard = 0 :=
      fun A hA ↦ by
        rw [ncard_insert_of_notMem (fun h ↦ hxt (hA h)) (ht.subset hA), pow_succ']; ring
    rw [finsum_mem_congr rfl hterm, finsum_mem_zero,
      ite_eq_right_iff.mpr fun (h : insert x t = ∅) ↦ absurd (h ▸ mem_insert x t) (notMem_empty x)]

/-- Commutes an additive monoid homomorphism with a finite `finsum` over a set. -/
lemma map_finsum_mem_of_finite {γ R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (g : F) {s : Set γ} (hs : s.Finite) (f : γ → R) :
    g (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, g (f x) :=
  (AddMonoidHom.ofClass g).map_finsum_mem f hs

/-- Distributes left multiplication across a finite `finsum` over a set. -/
lemma mul_finsum_mem_of_finite {γ R : Type*} [NonUnitalNonAssocSemiring R]
    {s : Set γ} (hs : s.Finite) (c : R) (f : γ → R) :
    c * ∑ᶠ x ∈ s, f x = ∑ᶠ x ∈ s, c * f x :=
  map_finsum_mem_of_finite (AddMonoidHom.mulLeft c) hs f

/-- Inclusion–exclusion identity over powersets expressed via `finsum`. -/
lemma inclusion_exclusion_finsum {β F : Type*} [Finite F] {E : Set β} (hE : E.Finite)
    (bad : F → Set β) (hbad : ∀ f, bad f ⊆ E) :
    (∑ᶠ A ∈ 𝒫 E, (-1 : ℤ) ^ A.ncard * (Nat.card {f : F // A ⊆ bad f} : ℤ)) =
      (Nat.card {f : F // bad f = ∅} : ℤ) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hfinE : (𝒫 E).Finite := hE.powerset
  have hcard : ∀ A : Set β, (Nat.card {f : F // A ⊆ bad f} : ℤ) =
      ∑ f : F, if A ⊆ bad f then (1 : ℤ) else 0 := fun A ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  simp_rw [hcard, Finset.mul_sum]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfinE, Finset.sum_comm]
  have h2 : ∀ f : F, (∑ A ∈ hfinE.toFinset, (-1 : ℤ) ^ A.ncard *
      if A ⊆ bad f then (1 : ℤ) else 0) = if bad f = ∅ then (1 : ℤ) else 0 := fun f ↦ by
    have h1 : ∀ A, (-1 : ℤ) ^ A.ncard * (if A ⊆ bad f then (1 : ℤ) else 0) =
        if A ⊆ bad f then (-1 : ℤ) ^ A.ncard else 0 := fun A ↦ by split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_filter, ← finsum_powerset_neg_one_pow_card (hE.subset (hbad f)),
      finsum_mem_eq_finite_toFinset_sum _ (hE.subset (hbad f)).powerset]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext A
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_powerset_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans (hbad f), h⟩⟩
  simp_rw [h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

private lemma induction_ncard_ground {α : Type u} (P : ∀ M : Matroid α, [M.Finite] → Prop)
    (hbase : ∀ M : Matroid α, [M.Finite] → M.E = ∅ → P M)
    (hstep : ∀ M : Matroid α, [M.Finite] → M.E.Nonempty →
      (∀ N : Matroid α, [N.Finite] → N.E.ncard < M.E.ncard → P N) → P M)
    (M : Matroid α) [M.Finite] : P M := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard ≤ n → P M from
    this M.E.ncard M le_rfl
  intro n; induction n with
  | zero => intro M _ h0; exact hbase M ((ncard_eq_zero M.ground_finite).mp (by omega))
  | succ n ih =>
    intro M _ hle; rcases eq_or_lt_of_le hle with _ | hlt
    · exact hstep M (nonempty_of_ncard_ne_zero (by omega)) fun N _ _ ↦ ih N (by omega)
    · exact ih M (Nat.lt_succ_iff.mp hlt)

private lemma deleteElem_ncard_lt {α : Type u} {M : Matroid α} [M.Finite] {e : α}
    (he : e ∈ M.E) : (M ＼ {e}).E.ncard < M.E.ncard := by
  have h := ncard_sdiff_singleton_add_one he M.ground_finite; rw [Matroid.delete_ground]; omega

private lemma contractElem_ncard_lt {α : Type u} {M : Matroid α} [M.Finite] {e : α}
    (he : e ∈ M.E) : (M ／ {e}).E.ncard < M.E.ncard := by
  have h := ncard_sdiff_singleton_add_one he M.ground_finite; rw [Matroid.contract_ground]; omega

/-- Rank plus nullity equals cardinality for subsets of the ground set of a finite matroid. -/
lemma rk_add_nullity_of_subset {α : Type u} {M : Matroid α} [M.Finite]
    {A : Set α} (hA : A ⊆ M.E) : M.rk A + M.nullity A = A.ncard := by
  have hsub : A ∩ M.E = A := inter_eq_self_of_subset_left hA
  simpa [hsub] using M.rk_add_nullity (X := A) (hsub.symm ▸ M.set_finite A hA)

/-- Corank of `A` is bounded above by `(M.E \ A).ncard` in a finite matroid. -/
lemma corank_le_ncard_sdiff {α : Type u} (M : Matroid α) [M.Finite]
    (A : Set α) : M.corank A ≤ (M.E \ A).ncard := by
  have := M.rank_le_rk_add_rk_compl A; have := M.rk_le_ncard (M.ground_finite.sdiff (t := A))
  have := M.rk_add_corank A; omega

private lemma sdiff_ncard_sub_corank_add_nullity {α : Type u} (M : Matroid α) [M.Finite]
    {A : Set α} (hA : A ⊆ M.E) :
    ((M.E \ A).ncard - M.corank A) + M.nullity A = M.E.ncard - M.rank := by
  have := corank_le_ncard_sdiff M A; have := M.rk_add_corank A
  have := rk_add_nullity_of_subset hA; have := ncard_sdiff_add_ncard_of_subset hA M.ground_finite
  have : M.rank ≤ M.E.ncard := by rw [← M.rk_ground]; exact M.rk_le_ncard M.ground_finite
  omega

private lemma rk_insert_loop_eq {α : Type u} {M : Matroid α} [M.RankFinite]
    {e : α} (he : M.IsLoop e) (A : Set α) : M.rk (insert e A) = M.rk A :=
  (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set A) he.mem_ground).mp (he.mem_closure A)

private lemma rk_insert_coloop_eq {α : Type u} {M : Matroid α} [M.RankFinite]
    {e : α} (he : M.IsColoop e) {A : Set α} (heA : e ∉ A) : M.rk (insert e A) = M.rk A + 1 := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' A
  have hbasis : M.IsBasis' (insert e I) (insert e A) := by
    rw [Matroid.isBasis'_iff_isBasis_inter_ground, insert_inter_of_mem he.mem_ground]
    exact hI.isBasis_inter_ground.insert_isBasis_insert (he.insert_indep_of_indep hI.indep)
  rw [hbasis.rk_eq_ncard, hI.rk_eq_ncard,
    ncard_insert_of_notMem (fun h ↦ heA (hI.subset h)) hI.indep.finite]

private lemma corank_deleteElem_of_not_isColoop {α : Type u} {M : Matroid α} {e : α}
    (hc : ¬ M.IsColoop e) {A : Set α} (hA : A ⊆ M.E \ {e}) :
    (M ＼ {e}).corank A = M.corank A := by
  rw [Matroid.corank_def, Matroid.corank_def, Matroid.deleteElem_rank_eq_of_not_isColoop hc,
    Matroid.delete_rk_eq, sdiff_singleton_eq_self (fun h ↦ (hA h).2 rfl)]

private lemma nullity_deleteElem {α : Type u} {M : Matroid α} {e : α}
    {A : Set α} (hA : A ⊆ M.E \ {e}) : (M ＼ {e}).nullity A = M.nullity A := by
  rw [Matroid.nullity_def, Matroid.nullity_def, Matroid.delete_ground,
    inter_eq_self_of_subset_left hA, inter_eq_self_of_subset_left (hA.trans sdiff_subset),
    Matroid.delete_rk_eq, sdiff_singleton_eq_self (fun h ↦ (hA h).2 rfl)]

private lemma corank_insert_eq_contractElem_corank {α : Type u} {M : Matroid α} [M.RankFinite]
    {e : α} (hl : M.IsNonloop e) (A : Set α) : (M ／ {e}).corank A = M.corank (insert e A) := by
  have h1 := M.contract_rk_add_rk_eq {e} A
  rw [union_singleton, hl.indep.rk_eq_ncard, ncard_singleton] at h1
  have := hl.contractElem_rank_add_one_eq
  have := (M ／ {e}).rk_add_corank A; have := M.rk_add_corank (insert e A); omega

private lemma nullity_insert_eq_contractElem_nullity {α : Type u} {M : Matroid α} [M.Finite]
    {e : α} (hl : M.IsNonloop e) {A : Set α} (hA : A ⊆ M.E \ {e}) :
    (M ／ {e}).nullity A = M.nullity (insert e A) := by
  have h1 := M.contract_rk_add_rk_eq {e} A
  rw [union_singleton, hl.indep.rk_eq_ncard, ncard_singleton] at h1
  have := rk_add_nullity_of_subset (M := M ／ {e}) hA
  have h3 := rk_add_nullity_of_subset (M := M) (insert_subset hl.mem_ground (hA.trans sdiff_subset))
  rw [ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl) (M.set_finite A (hA.trans sdiff_subset))] at h3
  omega

private lemma iso_bijOn_powerset {α : Type u} {β : Type v} {M : Matroid α} {N : Matroid β}
    (f : M.Iso N) : BijOn f.image (𝒫 M.E) (𝒫 N.E) :=
  ⟨fun _ _ ↦ f.image_subset_ground _,
    fun _ hA _ hB h ↦ by rw [← f.symm_image_image hA, h, f.symm_image_image hB],
    fun B hB ↦ ⟨f.symm.image B, f.symm.image_subset_ground B, f.image_symm_image hB⟩⟩

/-! ### 2. Division-Free 4-Parameter Tutte–Grothendieck Recipe (`tutteRecipe`) -/

section TutteRecipe

/-- Division-free four-parameter Tutte–Grothendieck recipe `R_M(a, b, x, y)` on `Matroid α`. -/
noncomputable def tutteRecipe {α : Type u} {R : Type v} [CommRing R]
    (a b x y : R) (M : Matroid α) : R :=
  ∑ᶠ A : {A : Set α // A ⊆ M.E}, a ^ ((M.E \ A.1).ncard - M.corank A.1) * b ^ M.rk A.1 *
    (x - b) ^ M.corank A.1 * (y - a) ^ M.nullity A.1

/-- Unfolded definition of `tutteRecipe`. -/
theorem tutteRecipe_def {α : Type u} {R : Type v} [CommRing R]
    (a b x y : R) (M : Matroid α) :
    tutteRecipe a b x y M =
      ∑ᶠ A : {A : Set α // A ⊆ M.E}, a ^ ((M.E \ A.1).ncard - M.corank A.1) * b ^ M.rk A.1 *
        (x - b) ^ M.corank A.1 * (y - a) ^ M.nullity A.1 := by rfl

/-- Powerset `finsum` representation of `tutteRecipe`. -/
theorem tutteRecipe_eq_finsum_powerset {α : Type u} {R : Type v} [CommRing R]
    (a b x y : R) (M : Matroid α) :
    tutteRecipe a b x y M = ∑ᶠ A ∈ 𝒫 M.E, a ^ ((M.E \ A).ncard - M.corank A) * b ^ M.rk A *
      (x - b) ^ M.corank A * (y - a) ^ M.nullity A :=
  (tutteRecipe_def a b x y M).trans <| finsum_subtype_eq_finsum_cond (f := fun A ↦
    a ^ ((M.E \ A).ncard - M.corank A) * b ^ M.rk A * (x - b) ^ M.corank A *
      (y - a) ^ M.nullity A) (· ⊆ M.E)

/-- Ring-homomorphism invariance of `tutteRecipe` on finite matroids. -/
theorem map_tutteRecipe {α : Type u} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a b x y : R) (M : Matroid α) [M.Finite] :
    φ (tutteRecipe a b x y M) = tutteRecipe (φ a) (φ b) (φ x) (φ y) M := by
  rw [tutteRecipe_eq_finsum_powerset, tutteRecipe_eq_finsum_powerset,
    map_finsum_mem_of_finite φ M.ground_finite.powerset]
  exact finsum_mem_congr rfl fun _ _ ↦ by simp only [map_mul, map_pow, map_sub]

/-- Factorization of `tutteRecipe a b x y M` via `M.tuttePoly` when `b * u = x`, `a * v = y`. -/
theorem tutteRecipe_eq_mul_aeval {α : Type u} {R : Type v} [CommRing R]
    {a b x y u v : R} (M : Matroid α) [M.Finite] (hbu : b * u = x) (hav : a * v = y) :
    tutteRecipe a b x y M =
      a ^ (M.E.ncard - M.rank) * b ^ M.rank * MvPolynomial.aeval ![u, v] M.tuttePoly := by
  have htutte : M.tuttePoly = ∑ᶠ A ∈ 𝒫 M.E,
      (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A :=
    M.tuttePoly_def.trans <| finsum_subtype_eq_finsum_cond
      (f := fun A ↦ (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A)
      (· ⊆ M.E)
  rw [tutteRecipe_eq_finsum_powerset, htutte,
    map_finsum_mem_of_finite (MvPolynomial.aeval ![u, v]) M.ground_finite.powerset,
    mul_finsum_mem_of_finite M.ground_finite.powerset]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show x - b = b * (u - 1) by rw [← hbu]; ring,
    show y - a = a * (v - 1) by rw [← hav]; ring, mul_pow, mul_pow,
    ← sdiff_ncard_sub_corank_add_nullity M hA, ← M.rk_add_corank A, pow_add, pow_add]; ring

/-- At `(a, b) = (1, 1)`, `tutteRecipe` evaluates `M.tuttePoly` directly at `![x, y]`. -/
@[simp] theorem tutteRecipe_one_one {α : Type u} {R : Type v} [CommRing R]
    (x y : R) (M : Matroid α) [M.Finite] :
    tutteRecipe (1 : R) 1 x y M = MvPolynomial.aeval ![x, y] M.tuttePoly := by
  simpa using tutteRecipe_eq_mul_aeval (a := (1 : R)) (b := 1) M (one_mul x) (one_mul y)

/-- Empty-ground-set normalization: `tutteRecipe a b x y M = 1` when `M.E = ∅`. -/
theorem tutteRecipe_of_ground_empty {α : Type u} {R : Type v} [CommRing R]
    (a b x y : R) {M : Matroid α} (hE : M.E = ∅) : tutteRecipe a b x y M = 1 := by
  rw [tutteRecipe_eq_finsum_powerset, hE, powerset_empty, finsum_mem_singleton,
    ← hE, M.corank_ground, hE, sdiff_self, ncard_empty, Nat.zero_sub, M.rk_empty, M.nullity_empty]
  simp

private lemma tutteRecipe_del_term {α : Type u} {R : Type v} [CommRing R]
    (a b x y : R) {M : Matroid α} [M.Finite] {e : α} (he : e ∈ M.E) (hc : ¬ M.IsColoop e)
    {A : Set α} (hA : A ⊆ M.E \ {e}) :
    a ^ ((M.E \ A).ncard - M.corank A) * b ^ M.rk A * (x - b) ^ M.corank A * (y - a) ^ M.nullity A =
      a * (a ^ (((M ＼ {e}).E \ A).ncard - (M ＼ {e}).corank A) * b ^ (M ＼ {e}).rk A *
        (x - b) ^ (M ＼ {e}).corank A * (y - a) ^ (M ＼ {e}).nullity A) := by
  have hdel_rk : (M ＼ {e}).rk A = M.rk A := by
    rw [Matroid.delete_rk_eq, sdiff_singleton_eq_self (fun h ↦ (hA h).2 rfl)]
  have hdel_cr := corank_deleteElem_of_not_isColoop hc hA
  have hcard : ((M ＼ {e}).E \ A).ncard + 1 = (M.E \ A).ncard := by
    rw [Matroid.delete_ground, show (M.E \ {e}) \ A = (M.E \ A) \ {e} by
      ext z; simp only [mem_sdiff]; tauto]
    exact ncard_sdiff_singleton_add_one ⟨he, fun h ↦ (hA h).2 rfl⟩ M.ground_finite.sdiff
  have := corank_le_ncard_sdiff (M ＼ {e}) A
  rw [show (M.E \ A).ncard - M.corank A = ((M ＼ {e}).E \ A).ncard - (M ＼ {e}).corank A + 1 by
      rw [← hdel_cr]; omega, ← hdel_rk, ← hdel_cr, ← nullity_deleteElem hA, pow_succ]; ring

private lemma tutteRecipe_con_term {α : Type u} {R : Type v} [CommRing R]
    (a b x y : R) {M : Matroid α} [M.Finite] {e : α} (hl : M.IsNonloop e)
    {A : Set α} (hA : A ⊆ M.E \ {e}) :
    a ^ ((M.E \ insert e A).ncard - M.corank (insert e A)) * b ^ M.rk (insert e A) *
        (x - b) ^ M.corank (insert e A) * (y - a) ^ M.nullity (insert e A) =
      b * (a ^ (((M ／ {e}).E \ A).ncard - (M ／ {e}).corank A) * b ^ (M ／ {e}).rk A *
        (x - b) ^ (M ／ {e}).corank A * (y - a) ^ (M ／ {e}).nullity A) := by
  have hrk : M.rk (insert e A) = (M ／ {e}).rk A + 1 := by
    have h1 := M.contract_rk_add_rk_eq {e} A
    rw [union_singleton, hl.indep.rk_eq_ncard, ncard_singleton] at h1; omega
  have hsdiff : M.E \ insert e A = (M ／ {e}).E \ A := by
    rw [Matroid.contract_ground]; ext z; simp only [mem_sdiff, mem_insert_iff]; tauto
  rw [hsdiff, hrk, ← corank_insert_eq_contractElem_corank hl A,
    ← nullity_insert_eq_contractElem_nullity hl hA, pow_succ]; ring

/-- Loop recurrence for `tutteRecipe`: `R_M(a, b, x, y) = y * R_{M \ {e}}(a, b, x, y)`. -/
theorem IsLoop.tutteRecipe_eq {α : Type u} {R : Type v} [CommRing R]
    (a b x y : R) {M : Matroid α} [M.Finite] {e : α} (he : M.IsLoop e) :
    tutteRecipe a b x y M = y * tutteRecipe a b x y (M ＼ {e}) := by
  rw [tutteRecipe_eq_finsum_powerset, tutteRecipe_eq_finsum_powerset, Matroid.delete_ground,
    finsum_mem_powerset_sdiff_elem M.ground_finite he.mem_ground,
    mul_finsum_mem_of_finite M.ground_finite.sdiff.powerset]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  rw [tutteRecipe_del_term a b x y he.mem_ground he.not_isColoop hA]
  have hrk := rk_insert_loop_eq he A
  have hdel_rk : (M ＼ {e}).rk A = M.rk A := by
    rw [Matroid.delete_rk_eq, sdiff_singleton_eq_self (fun h ↦ (hA h).2 rfl)]
  have hn_ins : M.nullity (insert e A) = (M ＼ {e}).nullity A + 1 := by
    have := rk_add_nullity_of_subset (hA.trans sdiff_subset)
    have h2 := rk_add_nullity_of_subset (insert_subset he.mem_ground (hA.trans sdiff_subset))
    rw [ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl) (M.set_finite A (hA.trans sdiff_subset)),
      hrk] at h2; rw [nullity_deleteElem hA]; omega
  rw [show M.E \ insert e A =
    (M.E \ {e}) \ A by ext z; simp only [mem_sdiff, mem_insert_iff]; tauto,
    show M.corank (insert e A) = (M ＼ {e}).corank A by
      rw [Matroid.corank_def, hrk, ← Matroid.corank_def,
        corank_deleteElem_of_not_isColoop he.not_isColoop hA],
    hrk, ← hdel_rk, hn_ins, Matroid.delete_ground, pow_succ]; ring

/-- Coloop recurrence for `tutteRecipe`: `R_M(a, b, x, y) = x * R_{M / {e}}(a, b, x, y)`. -/
theorem IsColoop.tutteRecipe_eq {α : Type u} {R : Type v} [CommRing R]
    (a b x y : R) {M : Matroid α} [M.Finite] {e : α} (he : M.IsColoop e) :
    tutteRecipe a b x y M = x * tutteRecipe a b x y (M ／ {e}) := by
  rw [tutteRecipe_eq_finsum_powerset, tutteRecipe_eq_finsum_powerset, Matroid.contract_ground,
    finsum_mem_powerset_sdiff_elem M.ground_finite he.mem_ground,
    mul_finsum_mem_of_finite M.ground_finite.sdiff.powerset]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  rw [tutteRecipe_con_term a b x y he.isNonloop hA]
  have heA : e ∉ A := fun h ↦ (hA h).2 rfl
  have hrk := rk_insert_coloop_eq he heA
  have hcon_rk : (M ／ {e}).rk A = M.rk A := by
    have h1 := M.contract_rk_add_rk_eq {e} A
    rw [union_singleton, he.isNonloop.indep.rk_eq_ncard, ncard_singleton, hrk] at h1; omega
  have hc_base : M.corank A = (M ／ {e}).corank A + 1 := by
    have := M.rk_add_corank A; have h2 := M.rk_add_corank (insert e A)
    rw [← corank_insert_eq_contractElem_corank he.isNonloop A] at h2; omega
  have hn_base : M.nullity A = (M ／ {e}).nullity A := by
    have := rk_add_nullity_of_subset (hA.trans sdiff_subset)
    have h2 := rk_add_nullity_of_subset (insert_subset he.mem_ground (hA.trans sdiff_subset))
    rw [ncard_insert_of_notMem heA (M.set_finite A (hA.trans sdiff_subset)), hrk] at h2
    rw [nullity_insert_eq_contractElem_nullity he.isNonloop hA]; omega
  have hcard : ((M.E \ {e}) \ A).ncard + 1 = (M.E \ A).ncard := by
    rw [show (M.E \ {e}) \ A = (M.E \ A) \ {e} by ext z; simp only [mem_sdiff]; tauto]
    exact ncard_sdiff_singleton_add_one ⟨he.mem_ground, heA⟩ M.ground_finite.sdiff
  rw [show (M.E \ A).ncard - M.corank A = ((M.E \ {e}) \ A).ncard - (M ／ {e}).corank A by
      rw [hc_base]; omega, hc_base, hn_base, ← hcon_rk, Matroid.contract_ground, pow_succ]; ring

/-- Coloop deletion form for `tutteRecipe`: `R_M(a, b, x, y) = x * R_{M \ {e}}(a, b, x, y)`. -/
theorem IsColoop.tutteRecipe_eq_deleteElem {α : Type u} {R : Type v} [CommRing R]
    (a b x y : R) {M : Matroid α} [M.Finite] {e : α} (he : M.IsColoop e) :
    tutteRecipe a b x y M = x * tutteRecipe a b x y (M ＼ {e}) := by
  rw [IsColoop.tutteRecipe_eq a b x y he,
    Matroid.contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr he)]

/-- Deletion–contraction recurrence for `tutteRecipe` at an ordinary element `e ∈ M.E`. -/
theorem tutteRecipe_eq_add_of_not_isLoop_of_not_isColoop {α : Type u} {R : Type v} [CommRing R]
    (a b x y : R) {M : Matroid α} [M.Finite] {e : α}
    (he : e ∈ M.E) (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) :
    tutteRecipe a b x y M =
      a * tutteRecipe a b x y (M ＼ {e}) + b * tutteRecipe a b x y (M ／ {e}) := by
  have hnl : M.IsNonloop e := Matroid.isNonloop_of_not_isLoop he hl
  rw [tutteRecipe_eq_finsum_powerset, tutteRecipe_eq_finsum_powerset,
    tutteRecipe_eq_finsum_powerset, Matroid.delete_ground, Matroid.contract_ground,
    finsum_mem_powerset_sdiff_elem M.ground_finite he,
    finsum_mem_add_distrib M.ground_finite.sdiff.powerset,
    mul_finsum_mem_of_finite M.ground_finite.sdiff.powerset,
    mul_finsum_mem_of_finite M.ground_finite.sdiff.powerset]
  exact congr_arg₂ (· + ·) (finsum_mem_congr rfl fun _ hA ↦ tutteRecipe_del_term a b x y he hc hA)
    (finsum_mem_congr rfl fun _ hA ↦ tutteRecipe_con_term a b x y hnl hA)

private instance disjointSum_finite {α : Type u} {M N : Matroid α} [M.Finite] [N.Finite]
    (h : Disjoint M.E N.E) : (M.disjointSum N h).Finite :=
  ⟨M.disjointSum_ground_eq (N := N) (h := h) ▸ M.ground_finite.union N.ground_finite⟩

/-- Multiplicativity of `tutteRecipe` under disjoint sums of finite matroids. -/
@[simp] theorem disjointSum_tutteRecipe {α : Type u} {R : Type v} [CommRing R]
    (a b x y : R) {M N : Matroid α} [M.Finite] [N.Finite] (h : Disjoint M.E N.E) :
    tutteRecipe a b x y (M.disjointSum N h) = tutteRecipe a b x y M * tutteRecipe a b x y N := by
  rw [tutteRecipe_eq_finsum_powerset, tutteRecipe_eq_finsum_powerset,
    tutteRecipe_eq_finsum_powerset, Matroid.disjointSum_ground_eq]
  let φ : Set α × Set α → Set α := fun p ↦ p.1 ∪ p.2
  have hbij : BijOn φ (𝒫 M.E ×ˢ 𝒫 N.E) (𝒫 (M.E ∪ N.E)) := by
    refine ⟨fun ⟨A, B⟩ ⟨hA, hB⟩ ↦ union_subset_union hA hB, ?_, fun C hC ↦
      ⟨(C ∩ M.E, C ∩ N.E), ⟨inter_subset_right, inter_subset_right⟩,
        (inter_union_distrib_left C M.E N.E).symm.trans (inter_eq_self_of_subset_left hC)⟩⟩
    rintro ⟨A₁, B₁⟩ ⟨hA₁, hB₁⟩ ⟨A₂, B₂⟩ ⟨hA₂, hB₂⟩ (heq : A₁ ∪ B₁ = A₂ ∪ B₂)
    exact Prod.ext (by simpa [union_inter_distrib_right, inter_eq_self_of_subset_left hA₁,
        inter_eq_self_of_subset_left hA₂, (h.symm.mono_left hB₁).inter_eq,
        (h.symm.mono_left hB₂).inter_eq] using congr_arg (· ∩ M.E) heq)
      (by simpa [union_inter_distrib_right, inter_eq_self_of_subset_left hB₁,
        inter_eq_self_of_subset_left hB₂, (h.mono_left hA₁).inter_eq,
        (h.mono_left hA₂).inter_eq] using congr_arg (· ∩ N.E) heq)
  have hterm : ∀ p ∈ 𝒫 M.E ×ˢ 𝒫 N.E,
      (a ^ ((M.E \ p.1).ncard - M.corank p.1) * b ^ M.rk p.1 *
        (x - b) ^ M.corank p.1 * (y - a) ^ M.nullity p.1) *
      (a ^ ((N.E \ p.2).ncard - N.corank p.2) * b ^ N.rk p.2 *
        (x - b) ^ N.corank p.2 * (y - a) ^ N.nullity p.2) =
      a ^ (((M.E ∪ N.E) \ φ p).ncard - (M.disjointSum N h).corank (φ p)) *
        b ^ (M.disjointSum N h).rk (φ p) * (x - b) ^ (M.disjointSum N h).corank (φ p) *
        (y - a) ^ (M.disjointSum N h).nullity (φ p) := by
    rintro ⟨A, B⟩ ⟨hA : A ⊆ M.E, hB : B ⊆ N.E⟩
    have hrk : (M.disjointSum N h).rk (A ∪ B) = M.rk A + N.rk B := by
      rw [Matroid.disjointSum_rk h (M.isRkFinite_set _) (N.isRkFinite_set _),
        ← M.rk_inter_ground (A ∪ B), ← N.rk_inter_ground (A ∪ B), union_inter_distrib_right,
        inter_eq_self_of_subset_left hA, (h.symm.mono_left hB).inter_eq, union_empty,
        union_inter_distrib_right, (h.mono_left hA).inter_eq, inter_eq_self_of_subset_left hB,
        empty_union]
    have hcorank : (M.disjointSum N h).corank (A ∪ B) = M.corank A + N.corank B := by
      have := (M.disjointSum N h).rk_add_corank (A ∪ B); have := M.rk_add_corank A
      have := N.rk_add_corank B; have := Matroid.disjointSum_rank M N h; omega
    have hnull : (M.disjointSum N h).nullity (A ∪ B) = M.nullity A + N.nullity B := by
      have h1 := rk_add_nullity_of_subset (M := M.disjointSum N h)
        (M.disjointSum_ground_eq (N := N) (h := h) ▸ union_subset_union hA hB)
      rw [ncard_union_eq (h.mono hA hB) (M.set_finite A hA) (N.set_finite B hB)] at h1
      have := rk_add_nullity_of_subset hA; have := rk_add_nullity_of_subset hB; omega
    have hsdiff : (M.E ∪ N.E) \ (A ∪ B) = (M.E \ A) ∪ (N.E \ B) := by
      ext z; simp only [mem_sdiff, mem_union]; refine ⟨by tauto, ?_⟩
      rintro (⟨hzM, hzA⟩ | ⟨hzN, hzB⟩)
      · exact ⟨Or.inl hzM, fun hz ↦ hz.elim hzA fun hB' ↦ h.notMem_of_mem_left hzM (hB hB')⟩
      · exact ⟨Or.inr hzN, fun hz ↦ hz.elim (fun hA' ↦ h.notMem_of_mem_right hzN (hA hA')) hzB⟩
    have hcard_sdiff : ((M.E ∪ N.E) \ (A ∪ B)).ncard = (M.E \ A).ncard + (N.E \ B).ncard := by
      rw [hsdiff, ncard_union_eq (h.mono sdiff_subset sdiff_subset)
        M.ground_finite.sdiff N.ground_finite.sdiff]
    have := corank_le_ncard_sdiff M A; have := corank_le_ncard_sdiff N B
    change _ = a ^ (((M.E ∪ N.E) \ (A ∪ B)).ncard - (M.disjointSum N h).corank (A ∪ B)) *
      b ^ (M.disjointSum N h).rk (A ∪ B) * (x - b) ^ (M.disjointSum N h).corank (A ∪ B) *
      (y - a) ^ (M.disjointSum N h).nullity (A ∪ B)
    rw [show ((M.E ∪ N.E) \ (A ∪ B)).ncard - (M.disjointSum N h).corank (A ∪ B) =
        ((M.E \ A).ncard - M.corank A) + ((N.E \ B).ncard - N.corank B) by
        rw [hcard_sdiff, hcorank]; omega,
      hrk, hcorank, hnull, pow_add, pow_add, pow_add, pow_add]; ring
  rw [← finsum_mem_eq_of_bijOn φ hbij hterm,
    finsum_mem_eq_finite_toFinset_sum _ (M.ground_finite.powerset.prod N.ground_finite.powerset),
    show (M.ground_finite.powerset.prod N.ground_finite.powerset).toFinset =
      M.ground_finite.powerset.toFinset ×ˢ N.ground_finite.powerset.toFinset by ext p; simp,
    Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, ← finsum_mem_eq_finite_toFinset_sum _ M.ground_finite.powerset,
    ← finsum_mem_eq_finite_toFinset_sum _ N.ground_finite.powerset]

/-- Whitney duality for `tutteRecipe`: `R_{M^*}(b, a, y, x) = R_M(a, b, x, y)`. -/
theorem dual_tutteRecipe {α : Type u} {R : Type v} [CommRing R]
    (a b x y : R) (M : Matroid α) [M.Finite] :
    tutteRecipe b a y x M✶ = tutteRecipe a b x y M := by
  rw [tutteRecipe_eq_finsum_powerset, tutteRecipe_eq_finsum_powerset, Matroid.dual_ground]; symm
  refine finsum_mem_eq_of_bijOn (fun A ↦ M.E \ A) ⟨fun _ _ ↦ sdiff_subset,
    fun A hA B hB (h : M.E \ A = M.E \ B) ↦ by
      rw [← sdiff_sdiff_cancel_left hA, h, sdiff_sdiff_cancel_left hB],
    fun B hB ↦ ⟨M.E \ B, sdiff_subset, sdiff_sdiff_cancel_left hB⟩⟩ fun A hA ↦ ?_
  have hsdiff : M.E \ (M.E \ A) = A := sdiff_sdiff_cancel_left hA
  have hcr : M✶.corank (M.E \ A) = M.nullity A := by
    rw [M.dual_corank_eq_nullity_compl sdiff_subset, hsdiff]
  have hnu : M✶.nullity (M.E \ A) = M.corank A := by
    rw [M.dual_nullity_eq_corank_compl sdiff_subset, hsdiff]
  have hrk : M✶.rk (M.E \ A) = (M.E \ A).ncard - M.corank A := by
    have h1 := rk_add_nullity_of_subset (M := M✶) (A := M.E \ A)
      (Matroid.dual_ground.symm ▸ sdiff_subset)
    rw [hnu] at h1; omega
  have hcompl : (M.E \ (M.E \ A)).ncard - M✶.corank (M.E \ A) = M.rk A := by
    rw [hsdiff, hcr]; have := rk_add_nullity_of_subset hA; omega
  rw [hcompl, hrk, hcr, hnu]; ring

/-- Isomorphic matroids have identical `tutteRecipe` values. -/
theorem Iso.tutteRecipe_eq {α : Type u} {β : Type w} {R : Type v} [CommRing R]
    (a b x y : R) {M : Matroid α} {N : Matroid β} (f : M.Iso N) :
    tutteRecipe a b x y M = tutteRecipe a b x y N := by
  rw [tutteRecipe_eq_finsum_powerset, tutteRecipe_eq_finsum_powerset]
  refine finsum_mem_eq_of_bijOn f.image (iso_bijOn_powerset f) fun A hA ↦ ?_
  rw [show N.E \ f.image A = f.image (M.E \ A) by rw [f.image_sdiff, f.image_ground],
    f.ncard_image sdiff_subset, f.corank_image hA, f.rk_image hA, f.nullity_image hA]

/-- **Brylawski / Oxley–Welsh Universality & Uniqueness**: any invariant satisfying the
Tutte–Grothendieck axioms equals `c * tutteRecipe a b x y M`. -/
theorem tutteRecipe_universal {α : Type u} {R : Type v} [CommRing R]
    (f : Matroid α → R) (c a b x y : R)
    (hempty : ∀ (M : Matroid α) [M.Finite], M.E = ∅ → f M = c)
    (hloop : ∀ (M : Matroid α) [M.Finite] (e : α), M.IsLoop e → f M = y * f (M ＼ {e}))
    (hcoloop : ∀ (M : Matroid α) [M.Finite] (e : α), M.IsColoop e → f M = x * f (M ／ {e}))
    (hdc : ∀ (M : Matroid α) [M.Finite] (e : α),
      e ∈ M.E → ¬ M.IsLoop e → ¬ M.IsColoop e → f M = a * f (M ＼ {e}) + b * f (M ／ {e}))
    (M : Matroid α) [M.Finite] : f M = c * tutteRecipe a b x y M := by
  refine induction_ncard_ground (fun M _ ↦ f M = c * tutteRecipe a b x y M)
    (fun M _ hE ↦ by rw [hempty M hE, tutteRecipe_of_ground_empty a b x y hE, mul_one])
    (fun M _ ⟨e, he⟩ ih ↦ ?_) M
  by_cases hl : M.IsLoop e
  · rw [hloop M e hl, IsLoop.tutteRecipe_eq a b x y hl, ih (M ＼ {e}) (deleteElem_ncard_lt he)]; ring
  · by_cases hc : M.IsColoop e
    · rw [hcoloop M e hc, IsColoop.tutteRecipe_eq a b x y hc,
        ih (M ／ {e}) (contractElem_ncard_lt he)]; ring
    · rw [hdc M e he hl hc, tutteRecipe_eq_add_of_not_isLoop_of_not_isColoop a b x y he hl hc,
        ih (M ＼ {e}) (deleteElem_ncard_lt he), ih (M ／ {e}) (contractElem_ncard_lt he)]; ring

/-- Evaluation form of Brylawski universality whenever `b * u = x` and `a * v = y`. -/
theorem tutteRecipe_universal_aeval {α : Type u} {R : Type v} [CommRing R]
    (f : Matroid α → R) (c a b x y u v : R) (hbu : b * u = x) (hav : a * v = y)
    (hempty : ∀ (M : Matroid α) [M.Finite], M.E = ∅ → f M = c)
    (hloop : ∀ (M : Matroid α) [M.Finite] (e : α), M.IsLoop e → f M = y * f (M ＼ {e}))
    (hcoloop : ∀ (M : Matroid α) [M.Finite] (e : α), M.IsColoop e → f M = x * f (M ／ {e}))
    (hdc : ∀ (M : Matroid α) [M.Finite] (e : α),
      e ∈ M.E → ¬ M.IsLoop e → ¬ M.IsColoop e → f M = a * f (M ＼ {e}) + b * f (M ／ {e}))
    (M : Matroid α) [M.Finite] :
    f M = c * a ^ (M.E.ncard - M.rank) * b ^ M.rank * MvPolynomial.aeval ![u, v] M.tuttePoly := by
  rw [tutteRecipe_universal f c a b x y hempty hloop hcoloop hdc M,
    tutteRecipe_eq_mul_aeval M hbu hav]; ring

end TutteRecipe

end Combinatorics.ZaslavskyWhitneyEdmonds
