module

public import PaperLib.Algebra.PolynomialIdentity.NonUnital
public import Mathlib.Basic.Real.Basic

import PaperLib.Algebra.PolynomialIdentity.StandardIdentity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.DFinsupp.WellFounded

/-!
# Non-Unital Multilinearization and Regev's Exponential Codimension Theorem

This module proves the non-unital Kaplansky multilinearization theorem and Regev's exponential
codimension bound for non-unital and unital `PI`-algebras over arbitrary fields:

1. **Non-unital Kaplansky multilinearization**: via zero-substitution projections and difference
   linearizations `partialLinearizeNU`, every non-unital `PI`-algebra `A` over a field `F`
   satisfies a monic homogeneous multilinear polynomial of positive degree
   (`NonUnitalAlgebra.exists_monic_multilinear_satisfiesPoly_of_isPI`).
2. **Latyshev's decreasing-subsequence rewriting and Erdős--Szekeres coloring**: every permutation
   containing a decreasing subsequence of length `d` is reduced modulo the ordinary $T$-ideal to a
   linear combination of lexicographically smaller permutations, while permutations avoiding
   decreasing subsequences of length `d` are injectively colored into
   `(Fin n → Fin (d - 1)) × (Fin n → Fin (d - 1))`, giving at most `((d - 1) ^ 2) ^ n`
   generators.
3. **Regev's exponential codimension theorem and witnesses**:
   `NonUnitalAlgebra.codim_le_pow_of_satisfiesPoly_multilinear`,
   `NonUnitalAlgebra.exists_nat_codim_le_pow_of_isPI`,
   `NonUnitalAlgebra.exists_codim_le_pow_of_isPI`, the unital bridge
   `Algebra.exists_codim_le_pow_of_isPI`, and separating `[Nontrivial]` witnesses on
   `Matrix (Fin 2) (Fin 2) ℚ` and `NonUnitalFreeAlgebra ℚ ℕ`.

## Main declarations

- `NonUnitalAlgebra.exists_monic_multilinear_satisfiesPoly_of_isPI`: non-unital Kaplansky
  multilinearization over an arbitrary field `F`.
- `NonUnitalAlgebra.codim_le_pow_of_satisfiesPoly_multilinear`: explicit exponential codimension
  bound `codim F A n ≤ ((d - 1) ^ 2) ^ n` from a monic degree-`d` multilinear identity.
- `NonUnitalAlgebra.exists_nat_codim_le_pow_of_isPI`,
  `NonUnitalAlgebra.exists_codim_le_pow_of_isPI`: Regev's exponential codimension theorem over
  `ℕ` and `ℝ`.
- `Algebra.exists_codim_le_pow_of_isPI`: unital `PI`-algebra corollary via
  `NonUnitalAlgebra.isPI_of_algebra_isPI`.
- `NonUnitalAlgebra.codim_matrix_fin_two_rat_le`,
  `NonUnitalAlgebra.exists_codim_le_pow_matrix_fin_two_rat`,
  `NonUnitalAlgebra.not_exists_codim_le_pow_nonUnitalFreeAlgebra_rat`: separating `[Nontrivial]`
  positive and negative witnesses.
-/

@[expose] public section

namespace NonUnitalAlgebra

/-! ### 1. Non-unital Kaplansky multilinearization -/

section Multilinearization

private def wordList {X : Type*} (w : FreeSemigroup X) : List X := w.head :: w.tail

private lemma wordList_of {X : Type*} (x : X) : wordList (FreeSemigroup.of x) = [x] := rfl

private lemma wordList_mul {X : Type*} (u v : FreeSemigroup X) :
    wordList (u * v) = wordList u ++ wordList v := rfl

private lemma length_wordList {X : Type*} (w : FreeSemigroup X) :
    (wordList w).length = w.length := by simp [wordList, FreeSemigroup.length]

private lemma wordList_injective {X : Type*} : Function.Injective (wordList (X := X)) := by
  rintro ⟨a, as⟩ ⟨b, bs⟩ h; simp only [wordList, List.cons.injEq] at h
  exact FreeSemigroup.ext h.1 h.2

private lemma wordList_map {X Y : Type*} (e : X → Y) (w : FreeSemigroup X) :
    wordList (FreeSemigroup.map e w) = (wordList w).map e := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ih => simp [wordList_mul, ih, wordList_of]

private lemma wordList_ofFin {X : Type*} {n : ℕ} (hn : 0 < n) (u : Fin n → X) :
    wordList (FreeSemigroup.ofFin hn u) = List.ofFn u := by
  have h := congrArg FreeMonoid.toList (FreeSemigroup.toFreeMonoid_ofFin hn u)
  rw [FreeMonoid.toList_ofList] at h
  rcases hEq : FreeSemigroup.ofFin hn u with ⟨wh, wt⟩
  rw [hEq, FreeSemigroup.toFreeMonoid_mk_eq_cons] at h
  simpa [wordList] using h

private def firstXFlipList {X : Type*} [DecidableEq X] (x : X) (b₀ : Bool) :
    List X → List (X × Bool)
  | [] => []
  | a :: as =>
    if a = x then (x, b₀) :: as.map (fun z ↦ (z, false))
    else (a, false) :: firstXFlipList x b₀ as

private lemma firstXFlipList_spec {X : Type*} [DecidableEq X] (x : X) (b₀ : Bool) (l : List X) :
    (firstXFlipList x b₀ l).length = l.length ∧
      (firstXFlipList x b₀ l).map Prod.fst = l ∧
      (∀ p ∈ firstXFlipList x b₀ l, p.2 = true → p.1 = x) := by
  induction l with
  | nil => simp [firstXFlipList]
  | cons a as ih =>
    by_cases ha : a = x
    · subst ha; simp only [firstXFlipList, ↓reduceIte, List.length_cons, List.length_map,
        List.map_cons, List.map_map, List.forall_mem_cons, true_and]
      refine ⟨by simp [Function.comp_def], ⟨fun _ ↦ trivial, fun p hp hp2 ↦ ?_⟩⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact absurd hp2 Bool.false_ne_true
    · simp only [firstXFlipList, ha, ↓reduceIte, List.length_cons, List.map_cons,
        List.forall_mem_cons]
      exact ⟨congrArg Nat.succ ih.1, congrArg (a :: ·) ih.2.1,
        ⟨fun h ↦ absurd h Bool.false_ne_true, ih.2.2⟩⟩

private lemma firstXFlipList_true_card {X : Type*} [DecidableEq X] (x : X) (l : List X)
    (hcnt : 2 ≤ l.count x) :
    (x, true) ∈ firstXFlipList x true l ∧ (x, false) ∈ firstXFlipList x true l ∧
      (firstXFlipList x true l).toFinset.card = l.toFinset.card + 1 := by
  induction l with
  | nil => simp at hcnt
  | cons a as ih =>
    by_cases ha : a = x
    · subst ha; simp only [List.count_cons_self] at hcnt
      have hxin : a ∈ as := List.count_pos_iff.mp (by omega)
      let g : X → X × Bool := fun z ↦ (z, false)
      simp only [firstXFlipList, ↓reduceIte, List.mem_cons, true_or, true_and]
      refine ⟨Or.inr (List.mem_map.mpr ⟨a, hxin, rfl⟩), ?_⟩
      have hcard_g : (as.map g).toFinset.card = as.toFinset.card := by
        rw [show (as.map g).toFinset = as.toFinset.image g by ext y; simp [List.mem_toFinset]]
        exact Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h
      rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simp [List.mem_toFinset]),
        hcard_g, List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hxin)]
    · obtain ⟨ht, hf, hcard⟩ := ih (by
        rw [List.count_cons, beq_eq_false_iff_ne.mpr ha] at hcnt; simpa using hcnt)
      have hspec := firstXFlipList_spec x true as
      simp only [firstXFlipList, ha, ↓reduceIte]
      have hmem_iff : (a, false) ∈ (firstXFlipList x true as).toFinset ↔ a ∈ as.toFinset := by
        simp only [List.mem_toFinset]
        refine ⟨fun hm ↦ hspec.2.1 ▸ List.mem_map.mpr ⟨(a, false), hm, rfl⟩, fun hm ↦ ?_⟩
        obtain ⟨⟨b, bb⟩, hb, rfl⟩ := List.mem_map.mp (hspec.2.1 ▸ hm)
        cases bb <;> [exact hb; exact absurd (hspec.2.2 (b, true) hb rfl) ha]
      refine ⟨List.mem_cons_of_mem _ ht, List.mem_cons_of_mem _ hf, ?_⟩
      rw [List.toFinset_cons, List.toFinset_cons]
      by_cases has_in : a ∈ as.toFinset
      · rw [Finset.insert_eq_of_mem (hmem_iff.mpr has_in), Finset.insert_eq_of_mem has_in, hcard]
      · rw [Finset.card_insert_of_notMem (mt hmem_iff.mp has_in),
          Finset.card_insert_of_notMem has_in, hcard]

private noncomputable def filterPredHom {R X : Type*} [CommSemiring R]
    (p : X → Prop) [DecidablePred p] : NonUnitalFreeAlgebra R X →ₙₐ[R] NonUnitalFreeAlgebra R X :=
  NonUnitalFreeAlgebra.eval fun z ↦ if p z then NonUnitalFreeAlgebra.of z else 0

private lemma coeff_filterPredHom {R X : Type*} [CommSemiring R]
    (p : X → Prop) [DecidablePred p] (f : NonUnitalFreeAlgebra R X) (w : FreeSemigroup X) :
    (filterPredHom p f).coeff w = if ∀ z ∈ wordList w, p z then f.coeff w else 0 := by
  have hlift : ∀ u : FreeSemigroup X,
      FreeSemigroup.lift (fun z ↦ if p z then NonUnitalFreeAlgebra.of (R := R) z else 0) u =
        if ∀ z ∈ wordList u, p z then MonoidAlgebra.single u 1 else 0 := fun u ↦ by
    induction u using FreeSemigroup.recOnMul with
    | ih1 a => by_cases ha : p a <;> simp [ha, wordList_of, NonUnitalFreeAlgebra.of_def]
    | ih2 a v _ ih =>
      rw [map_mul, FreeSemigroup.lift_of, ih, wordList_mul, wordList_of]
      by_cases ha : p a <;> by_cases hv : ∀ z ∈ wordList v, p z <;>
        simp [ha, hv, NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single]
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hg hh =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hg, hh]; split_ifs <;> simp
  | single u r =>
    rw [filterPredHom, NonUnitalFreeAlgebra.eval_single, hlift]
    by_cases hu : ∀ z ∈ wordList u, p z
    · rw [ite_eq_left hu]
      by_cases huw : u = w
      · subst huw; rw [ite_eq_left hu]; simp
      · simp [MonoidAlgebra.coeff_single, huw]
    · rw [ite_eq_right hu, smul_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases huw : u = w
      · subst huw; rw [ite_eq_right hu]
      · simp [MonoidAlgebra.coeff_single, huw]

private def wordChoices {X Y : Type*} [DecidableEq Y] (c : X → Finset Y) :
    List X → X → Finset (FreeSemigroup Y)
  | [], a => (c a).image FreeSemigroup.of
  | b :: bs, a => ((c a) ×ˢ wordChoices c bs b).image fun pq ↦ FreeSemigroup.of pq.1 * pq.2

private lemma mem_wordChoices {X Y : Type*} [DecidableEq Y] (c : X → Finset Y)
    (ut : List X) (a : X) (v : FreeSemigroup Y) :
    v ∈ wordChoices c ut a ↔ (wordList v).Forall₂ (fun y z ↦ y ∈ c z) (a :: ut) := by
  induction ut generalizing a v with
  | nil => rcases v with ⟨vy, _ | ⟨b, bs⟩⟩ <;> simp [wordChoices, wordList, FreeSemigroup.of]
  | cons b₀ bs₀ ih =>
    rcases v with ⟨vy, _ | ⟨b, bs⟩⟩
    · simp only [wordChoices, Finset.mem_image, Finset.mem_product, wordList, List.forall₂_cons,
        List.forall₂_nil_left_iff, reduceCtorEq, and_false, iff_false]
      rintro ⟨⟨_, _, _⟩, _, hEq⟩; injection hEq with _ h2; cases h2
    · rw [show wordList ⟨vy, b :: bs⟩ = vy :: wordList ⟨b, bs⟩ from rfl, List.forall₂_cons]
      simp only [wordChoices, Finset.mem_image, Finset.mem_product]
      refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨(vy, ⟨b, bs⟩), ⟨h1, (ih b₀ ⟨b, bs⟩).mpr h2⟩, rfl⟩⟩
      rintro ⟨⟨py, qh, qt⟩, ⟨hp, hq⟩, hEq⟩
      injection hEq with ha1 ha2; injection ha2 with hqh hqt
      subst ha1 hqh hqt; exact ⟨hp, (ih b₀ ⟨qh, qt⟩).mp hq⟩

private lemma eval_single_eq_sum_wordChoices {R X Y : Type*} [CommSemiring R] [DecidableEq Y]
    (c : X → Finset Y) (u : FreeSemigroup X) :
    NonUnitalFreeAlgebra.eval (fun z ↦ ∑ y ∈ c z, NonUnitalFreeAlgebra.of (R := R) y)
      (MonoidAlgebra.single u (1 : R)) =
      ∑ v ∈ wordChoices c u.tail u.head, MonoidAlgebra.single v (1 : R) := by
  rcases u with ⟨a, ut⟩; induction ut generalizing a with
  | nil =>
    change NonUnitalFreeAlgebra.eval _ (NonUnitalFreeAlgebra.of a) = _
    rw [NonUnitalFreeAlgebra.eval_of, wordChoices,
      Finset.sum_image fun _ _ _ _ h ↦ by injection h]; rfl
  | cons b₀ bs₀ ih =>
    have hsplit : wordChoices c (b₀ :: bs₀) a =
        ((c a) ×ˢ wordChoices c bs₀ b₀).image fun pq ↦ FreeSemigroup.of pq.1 * pq.2 := rfl
    have hmul : MonoidAlgebra.single (⟨a, b₀ :: bs₀⟩ : FreeSemigroup X) (1 : R) =
        NonUnitalFreeAlgebra.of a * MonoidAlgebra.single ⟨b₀, bs₀⟩ 1 := by
      rw [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single, one_mul]; rfl
    change _ = ∑ v ∈ wordChoices c (b₀ :: bs₀) a, MonoidAlgebra.single v (1 : R)
    rw [hmul, map_mul, NonUnitalFreeAlgebra.eval_of, ih b₀, hsplit,
      Finset.sum_image (by
        rintro ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ hEq
        injection hEq with h1 h2; injection h2 with h3 h4; subst h1 h3 h4; rfl),
      Finset.sum_product]
    simp_rw [show ∀ (p : Y) (q : FreeSemigroup Y),
        MonoidAlgebra.single (FreeSemigroup.of p * q) (1 : R) =
          NonUnitalFreeAlgebra.of p * MonoidAlgebra.single q 1 from fun p q ↦ by
      rw [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single, one_mul],
      ← Finset.sum_mul_sum]

private noncomputable def substSplitHom {R X : Type*} [CommRing R] [DecidableEq X] (x : X) :
    NonUnitalFreeAlgebra R X →ₙₐ[R] NonUnitalFreeAlgebra R (X × Bool) :=
  NonUnitalFreeAlgebra.eval fun z ↦
    if z = x then NonUnitalFreeAlgebra.of (x, true) + NonUnitalFreeAlgebra.of (x, false)
    else NonUnitalFreeAlgebra.of (z, false)

private lemma coeff_substSplitHom {R X : Type*} [CommRing R] [DecidableEq X] (x : X)
    (f : NonUnitalFreeAlgebra R X) (w : FreeSemigroup (X × Bool)) :
    (substSplitHom x f).coeff w =
      if ∀ p ∈ wordList w, p.2 = true → p.1 = x then f.coeff (FreeSemigroup.map Prod.fst w)
      else 0 := by
  let c : X → Finset (X × Bool) := fun z ↦ if z = x then {(x, true), (x, false)} else {(z, false)}
  have hhom : ∀ u : FreeSemigroup X,
      substSplitHom (R := R) x (MonoidAlgebra.single u (1 : R)) =
        ∑ v ∈ wordChoices c u.tail u.head, MonoidAlgebra.single v (1 : R) := fun u ↦ by
    have heq : substSplitHom (R := R) x =
        NonUnitalFreeAlgebra.eval fun z ↦ ∑ y ∈ c z, NonUnitalFreeAlgebra.of y := by
      apply NonUnitalFreeAlgebra.hom_ext; intro z
      by_cases hz : z = x
      · subst hz; simp [substSplitHom, c, Finset.sum_pair (by simp : (z, true) ≠ (z, false))]
      · simp [substSplitHom, c, hz]
    exact (DFunLike.congr_fun heq _).trans (eval_single_eq_sum_wordChoices c u)
  have hiff : ∀ u : FreeSemigroup X, w ∈ wordChoices c u.tail u.head ↔
      (∀ p ∈ wordList w, p.2 = true → p.1 = x) ∧ FreeSemigroup.map Prod.fst w = u := fun u ↦ by
    rw [mem_wordChoices]
    have hf2 : ∀ (l₁ : List (X × Bool)) (l₂ : List X),
        l₁.Forall₂ (fun y z ↦ y ∈ c z) l₂ ↔
          (∀ p ∈ l₁, p.2 = true → p.1 = x) ∧ l₁.map Prod.fst = l₂ := fun l₁ ↦ by
      induction l₁ with
      | nil => intro l₂; cases l₂ <;> simp
      | cons p ps ih =>
        rcases p with ⟨py, pb⟩; intro l₂; cases l₂ with
        | nil => simp
        | cons z zs =>
          rw [List.forall₂_cons, ih zs, List.forall_mem_cons, List.map_cons, List.cons.injEq]
          have hhead : (py, pb) ∈ c z ↔ (pb = true → py = x) ∧ py = z := by
            by_cases hz : z = x
            · subst hz; cases pb <;> simp [c]
            · cases pb
              · simp [c, hz]
              · simp only [c, hz, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq,
                  reduceCtorEq, and_false, forall_const, false_iff]
                rintro ⟨rfl, rfl⟩; exact hz rfl
          rw [hhead]; tauto
    rw [hf2, ← wordList_map]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ wordList_injective h, congrArg wordList⟩
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hg hh =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hg, hh]; split_ifs <;> simp
  | single u r =>
    have hr : MonoidAlgebra.single u r = r • MonoidAlgebra.single u (1 : R) := by
      ext v; simp [MonoidAlgebra.coeff_single]
    rw [hr, map_smul, hhom u, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ← hr, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hmem : w ∈ wordChoices c u.tail u.head
    · obtain ⟨hv, hm⟩ := (hiff u).mp hmem; subst hm
      rw [Finset.sum_eq_single w (fun v _ hvw ↦ by simp [MonoidAlgebra.coeff_single, hvw])
        (fun hw ↦ absurd hmem hw), ite_eq_left hv, ite_eq_left rfl]; simp
    · rw [Finset.sum_eq_zero fun v hv ↦ by
        simp [MonoidAlgebra.coeff_single, show v ≠ w from fun h ↦ hmem (h ▸ hv)], smul_zero]
      rw [hiff u] at hmem
      by_cases hv : ∀ p ∈ wordList w, p.2 = true → p.1 = x
      · rw [ite_eq_left hv, ite_eq_right fun hm ↦ hmem ⟨hv, hm.symm⟩]
      · rw [ite_eq_right hv]

private lemma coeff_rename_splitBranch {R X : Type*} [CommRing R] [DecidableEq X] (x : X)
    (b₀ : Bool) (f : NonUnitalFreeAlgebra R X) (w : FreeSemigroup (X × Bool)) :
    (NonUnitalFreeAlgebra.rename (fun z : X ↦ (z, if z = x then b₀ else false)) f).coeff w =
      if (∀ p ∈ wordList w, p.2 = if p.1 = x then b₀ else false) then
        f.coeff (FreeSemigroup.map Prod.fst w) else 0 := by
  let e : X → X × Bool := fun z ↦ (z, if z = x then b₀ else false)
  have he_inj : Function.Injective e := fun a b h ↦ congrArg Prod.fst h
  by_cases hw : ∀ p ∈ wordList w, p.2 = if p.1 = x then b₀ else false
  · rw [ite_eq_left hw]
    have hmap : FreeSemigroup.map e (FreeSemigroup.map Prod.fst w) = w :=
      wordList_injective <| by
        rw [wordList_map, wordList_map, List.map_map]
        have hid : ∀ p ∈ wordList w, (e ∘ Prod.fst) p = id p := fun ⟨a, b⟩ hp ↦
          Prod.ext rfl (hw (a, b) hp).symm
        rw [List.map_congr_left hid, List.map_id]
    conv_lhs => rw [← hmap]
    exact NonUnitalFreeAlgebra.coeff_rename_of_injective he_inj f _
  · rw [ite_eq_right hw, NonUnitalFreeAlgebra.rename_eq_mapDomain, MonoidAlgebra.mapDomain,
      MonoidAlgebra.coeff_ofCoeff, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨u, rfl⟩; refine hw fun p hp ↦ ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (wordList_map e u ▸ hp); rfl

private noncomputable def partialLinearizeNU {R X : Type*} [CommRing R] [DecidableEq X] (x : X)
    (f : NonUnitalFreeAlgebra R X) : NonUnitalFreeAlgebra R (X × Bool) :=
  substSplitHom x f -
    NonUnitalFreeAlgebra.rename (fun z : X ↦ (z, if z = x then true else false)) f -
    NonUnitalFreeAlgebra.rename (fun z : X ↦ (z, false)) f

private lemma coeff_partialLinearizeNU {R X : Type*} [CommRing R] [DecidableEq X] (x : X)
    {f : NonUnitalFreeAlgebra R X} (hf0 : ∀ u : FreeSemigroup X, x ∉ wordList u → f.coeff u = 0)
    (w : FreeSemigroup (X × Bool)) :
    (partialLinearizeNU x f).coeff w =
      if (∀ p ∈ wordList w, p.2 = true → p.1 = x) ∧
          (x, true) ∈ wordList w ∧ (x, false) ∈ wordList w then
        f.coeff (FreeSemigroup.map Prod.fst w) else 0 := by
  have hfalse : (fun z : X ↦ (z, false)) = fun z : X ↦ (z, if z = x then false else false) := by
    funext z; simp
  rw [partialLinearizeNU, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, coeff_substSplitHom, coeff_rename_splitBranch x true,
    hfalse, coeff_rename_splitBranch x false]
  by_cases hv : ∀ p ∈ wordList w, p.2 = true → p.1 = x
  · by_cases ht : (x, true) ∈ wordList w <;> by_cases hf : (x, false) ∈ wordList w
    · rw [ite_eq_left hv, ite_eq_right fun h ↦ by simpa using h (x, false) hf,
        ite_eq_right fun h ↦ by simpa using h (x, true) ht, ite_eq_left ⟨hv, ht, hf⟩]; ring
    · have hallt : ∀ p ∈ wordList w, p.2 = if p.1 = x then true else false := fun ⟨a, b⟩ hp ↦ by
        by_cases ha : a = x
        · subst ha; cases b <;> [exact absurd hp hf; simp]
        · cases b <;> [simp [ha]; exact absurd (hv (a, true) hp rfl) ha]
      rw [ite_eq_left hv, ite_eq_left hallt, ite_eq_right fun h ↦ by simpa using h (x, true) ht,
        ite_eq_right fun hc ↦ hf hc.2.2]; ring
    · have hallf : ∀ p ∈ wordList w, p.2 = if p.1 = x then false else false := fun ⟨a, b⟩ hp ↦ by
        cases b <;> [simp; exact absurd (hv (a, true) hp rfl ▸ hp) ht]
      rw [ite_eq_left hv, ite_eq_right fun h ↦ by simpa using h (x, false) hf, ite_eq_left hallf,
        ite_eq_right fun hc ↦ ht hc.2.1]; ring
    · have hx_not : x ∉ wordList (FreeSemigroup.map Prod.fst w) := by
        rw [wordList_map, List.mem_map]
        rintro ⟨⟨a, b⟩, hp, rfl⟩; cases b <;> [exact hf hp; exact ht hp]
      rw [ite_eq_left hv, hf0 _ hx_not]; simp only [ite_self, sub_zero]
  · have hnt : ¬ ∀ p ∈ wordList w, p.2 = if p.1 = x then true else false := fun h ↦
      hv fun p hp hb ↦ by
        by_contra hax; have hp' := h p hp; rw [hb, ite_eq_right hax] at hp'; cases hp'
    have hnf : ¬ ∀ p ∈ wordList w, p.2 = if p.1 = x then false else false := fun h ↦
      hv fun p hp hb ↦ by have hp' := h p hp; rw [hb, ite_self] at hp'; cases hp'
    rw [ite_eq_right hv, ite_eq_right hnt, ite_eq_right hnf, ite_eq_right fun hc ↦ hv hc.1]; ring

private lemma nodup_of_toFinset_card_eq_length_nu {Z : Type*} [DecidableEq Z] {l : List Z}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  by_contra hnd; have hsub := List.dedup_sublist l
  have hlt := Nat.lt_of_le_of_ne hsub.length_le fun hle ↦
    hnd ((hsub.eq_of_length hle) ▸ List.nodup_dedup _)
  have : l.toFinset.card < l.length := by simpa [List.card_toFinset] using hlt
  omega

private noncomputable def filterVarsNU {R X : Type*} [CommRing R] [DecidableEq X] :
    List X → NonUnitalFreeAlgebra R X → NonUnitalFreeAlgebra R X
  | [], f => f
  | z :: zs, f => let g := filterVarsNU zs f; g - filterPredHom (fun y ↦ y ≠ z) g

private lemma coeff_filterVarsNU {R X : Type*} [CommRing R] [DecidableEq X] (L : List X)
    (f : NonUnitalFreeAlgebra R X) (w : FreeSemigroup X) :
    (filterVarsNU L f).coeff w = if ∀ z ∈ L, z ∈ wordList w then f.coeff w else 0 := by
  induction L with
  | nil => simp [filterVarsNU]
  | cons z zs ih =>
    rw [filterVarsNU, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_filterPredHom, ih]
    by_cases hz : z ∈ wordList w
    · have hnot : ¬ ∀ y ∈ wordList w, y ≠ z := fun h ↦ h z hz rfl
      rw [ite_eq_right hnot, sub_zero]
      by_cases hzs : ∀ a ∈ zs, a ∈ wordList w
      · rw [ite_eq_left hzs, ite_eq_left (List.forall_mem_cons.mpr ⟨hz, hzs⟩)]
      · rw [ite_eq_right hzs, ite_eq_right fun h ↦ hzs (List.forall_mem_cons.mp h).2]
    · have hall : ∀ y ∈ wordList w, y ≠ z := fun _ hy hyz ↦ hz (hyz ▸ hy)
      rw [ite_eq_left hall, sub_self, ite_eq_right fun h ↦ hz (List.forall_mem_cons.mp h).1]

private lemma satisfiesPoly_filterVarsNU {R X A : Type*} [CommRing R] [DecidableEq X]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (L : List X) {f : NonUnitalFreeAlgebra R X} (hf : SatisfiesPoly R A f) :
    SatisfiesPoly R A (filterVarsNU L f) := by
  induction L with
  | nil => exact hf
  | cons _ _ ih => exact ih.sub (ih.comp_nonUnitalAlgHom _)

private lemma multilinearization_nu_aux {R A : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] {d : ℕ} :
    ∀ k : ℕ, ∀ (Y : Type) (g : NonUnitalFreeAlgebra R Y) (u : FreeSemigroup Y),
      SatisfiesPoly R A g → (∀ w : FreeSemigroup Y, g.coeff w ≠ 0 → w.length ≤ d) →
      g.coeff u = 1 → u.length = d →
      (∀ s : Finset Y, (∀ x ∈ wordList u, x ∈ s) → d - s.card ≤ k) →
      ∃ (Z : Type) (h : NonUnitalFreeAlgebra R Z) (v : FreeSemigroup Z),
        SatisfiesPoly R A h ∧ (∀ w : FreeSemigroup Z, h.coeff w ≠ 0 → w.length ≤ d) ∧
        h.coeff v = 1 ∧ v.length = d ∧ (wordList v).Nodup := by
  intro k; induction k with
  | zero =>
    intro Y g u hsat hdeg hu hlen hbound; classical
    have hle := hbound (wordList u).toFinset (fun _ hx ↦ List.mem_toFinset.mpr hx)
    have hcard_le := (List.toFinset_card_le (wordList u)).trans_eq ((length_wordList u).trans hlen)
    exact ⟨Y, g, u, hsat, hdeg, hu, hlen, nodup_of_toFinset_card_eq_length_nu (by
      rw [length_wordList, hlen]; omega)⟩
  | succ k ih =>
    intro Y g u hsat hdeg hu hlen hbound; classical
    by_cases hnodup : (wordList u).Nodup
    · exact ⟨Y, g, u, hsat, hdeg, hu, hlen, hnodup⟩
    · obtain ⟨x, hx_mem, hxcnt⟩ : ∃ x ∈ wordList u, 2 ≤ (wordList u).count x := by
        by_contra h; push Not at h
        refine hnodup (List.nodup_iff_count_le_one.mpr fun x ↦ ?_)
        by_cases hx : x ∈ wordList u
        · exact Nat.lt_succ_iff.mp (h x hx)
        · rw [List.count_eq_zero.mpr hx]; omega
      let g₁ : NonUnitalFreeAlgebra R Y := g - filterPredHom (fun y ↦ y ≠ x) g
      have hsat₁ : SatisfiesPoly R A g₁ := hsat.sub (hsat.comp_nonUnitalAlgHom _)
      have hcoeff₁ : ∀ w : FreeSemigroup Y,
          g₁.coeff w = if x ∈ wordList w then g.coeff w else 0 := fun w ↦ by
        rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_filterPredHom]
        by_cases hx : x ∈ wordList w
        · have hnot : ¬ ∀ z ∈ wordList w, z ≠ x := fun h ↦ h x hx rfl
          rw [ite_eq_right hnot, ite_eq_left hx, sub_zero]
        · have hall : ∀ z ∈ wordList w, z ≠ x := fun _ hz hzx ↦ hx (hzx ▸ hz)
          rw [ite_eq_left hall, ite_eq_right hx, sub_self]
      have hg₁_zero : ∀ w : FreeSemigroup Y, x ∉ wordList w → g₁.coeff w = 0 := fun w hw ↦ by
        rw [hcoeff₁, ite_eq_right hw]
      let g₂ : NonUnitalFreeAlgebra R (Y × Bool) := partialLinearizeNU x g₁
      have hsat₂ : SatisfiesPoly R A g₂ :=
        ((hsat₁.comp_nonUnitalAlgHom _).sub (hsat₁.comp_nonUnitalAlgHom _)).sub
          (hsat₁.comp_nonUnitalAlgHom _)
      have hdeg₂ : ∀ w : FreeSemigroup (Y × Bool), g₂.coeff w ≠ 0 → w.length ≤ d := fun w hw ↦ by
        rw [coeff_partialLinearizeNU x hg₁_zero] at hw; split_ifs at hw
        · rw [hcoeff₁] at hw; split_ifs at hw
          · simpa [FreeSemigroup.length_map] using hdeg _ hw
          · exact absurd rfl hw
        · exact absurd rfl hw
      obtain ⟨hlen', hmap', hval'⟩ := firstXFlipList_spec x true (wordList u)
      obtain ⟨ht', hf', hcard'⟩ := firstXFlipList_true_card x (wordList u) hxcnt
      rcases hr : firstXFlipList x true (wordList u) with _ | ⟨a₀, as₀⟩
      · rw [hr, List.length_nil, length_wordList] at hlen'
        have : 1 ≤ u.length := by simp [FreeSemigroup.length]
        omega
      · let u' : FreeSemigroup (Y × Bool) := ⟨a₀, as₀⟩
        have hu'_list : wordList u' = firstXFlipList x true (wordList u) := hr.symm
        have hmap_u : FreeSemigroup.map Prod.fst u' = u :=
          wordList_injective (by rw [wordList_map, hu'_list, hmap'])
        have hu₂ : g₂.coeff u' = 1 := by
          rw [coeff_partialLinearizeNU x hg₁_zero,
            ite_eq_left ⟨hu'_list ▸ hval', hu'_list ▸ ht', hu'_list ▸ hf'⟩, hmap_u, hcoeff₁,
            ite_eq_left hx_mem, hu]
        refine ih (Y × Bool) g₂ u' hsat₂ hdeg₂ hu₂
          (by rw [← length_wordList, hu'_list, hlen', length_wordList, hlen]) fun s' hs' ↦ ?_
        have hle_u := hbound (wordList u).toFinset (fun _ hz ↦ List.mem_toFinset.mpr hz)
        have hs'_ge : (wordList u).toFinset.card + 1 ≤ s'.card :=
          hcard'.symm.trans_le (Finset.card_le_card fun z hz ↦
            hs' z (hu'_list ▸ List.mem_toFinset.mp hz))
        have hcard_lt : (wordList u).toFinset.card < d :=
          Nat.lt_of_le_of_ne
            ((List.toFinset_card_le (wordList u)).trans_eq ((length_wordList u).trans hlen))
            fun hEq ↦ hnodup (nodup_of_toFinset_card_eq_length_nu
              (by rw [length_wordList, hlen]; exact hEq))
        omega

/-- **Non-unital Kaplansky Multilinearization Theorem**: over any field `F`, every non-unital
`PI`-algebra `A` satisfies a monic homogeneous multilinear polynomial of positive degree `0 < d`,
i.e., an element `f ∈ NonUnitalFreeAlgebra.multilinearSubmodule F d` with
`f.coeff (permWord hd 1) = 1` and `NonUnitalAlgebra.SatisfiesPoly F A f`. -/
theorem exists_monic_multilinear_satisfiesPoly_of_isPI {F A : Type*} [Field F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hPI : IsPI F A) :
    ∃ (d : ℕ) (hd : 0 < d) (f : NonUnitalFreeAlgebra F (Fin d)),
      f ∈ NonUnitalFreeAlgebra.multilinearSubmodule F d ∧
      f.coeff (NonUnitalFreeAlgebra.permWord hd 1) = 1 ∧
      SatisfiesPoly F A f := by
  classical
  obtain ⟨k, g, hg_unit, hg_sat⟩ := hPI
  have hg_supp : g.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (by simpa using hg_unit.ne_zero)
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := Finset.exists_mem_eq_sup _ hg_supp FreeSemigroup.length
  set d := g.coeff.support.sup FreeSemigroup.length
  have hw₀_len : w₀.length = d := hw₀_max.symm
  have hd : 0 < d := by rw [← hw₀_len]; simp [FreeSemigroup.length]
  have hw₀_ne : g.coeff w₀ ≠ 0 := Finsupp.mem_support_iff.mp hw₀_mem
  let g_norm : NonUnitalFreeAlgebra F (Fin k) := (g.coeff w₀)⁻¹ • g
  let g₀ : NonUnitalFreeAlgebra F ℕ := NonUnitalFreeAlgebra.rename Fin.val g_norm
  let u₀ : FreeSemigroup ℕ := FreeSemigroup.map Fin.val w₀
  have hu₀_one : g₀.coeff u₀ = 1 := by
    rw [NonUnitalFreeAlgebra.coeff_rename_of_injective Fin.val_injective]
    simp [g_norm, MonoidAlgebra.coeff_smul, inv_mul_cancel₀ hw₀_ne]
  have hdeg₀ : ∀ w : FreeSemigroup ℕ, g₀.coeff w ≠ 0 → w.length ≤ d := fun w hw ↦ by
    rw [show g₀ = NonUnitalFreeAlgebra.rename Fin.val g_norm from rfl,
      NonUnitalFreeAlgebra.rename_eq_mapDomain, MonoidAlgebra.mapDomain,
      MonoidAlgebra.coeff_ofCoeff, Finsupp.mapDomain_apply, Finsupp.sum] at hw
    obtain ⟨v, hv_mem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hv_eq : FreeSemigroup.map Fin.val v = w := by
      by_contra hne; exact hterm (Finsupp.single_eq_of_ne (Ne.symm hne))
    rw [← hv_eq, FreeSemigroup.length_map]
    exact Finset.le_sup (f := FreeSemigroup.length) (Finsupp.mem_support_iff.mpr fun h0 ↦
      Finsupp.mem_support_iff.mp hv_mem (by simp [g_norm, MonoidAlgebra.coeff_smul, h0]))
  obtain ⟨Z, h₁, v, hsat₁, hdeg₁, hv_one, hv_len, hv_nodup⟩ :=
    multilinearization_nu_aux (d - (wordList u₀).toFinset.card) ℕ g₀ u₀
      ((hg_sat.smul _).rename Fin.val) hdeg₀ hu₀_one (by simp [u₀, hw₀_len]) (fun s hs ↦ by
        have := Finset.card_le_card (s := (wordList u₀).toFinset) (t := s)
          fun z hz ↦ hs z (List.mem_toFinset.mp hz)
        omega)
  let T : Finset Z := (wordList v).toFinset
  have hT_card : T.card = d := by
    rw [List.toFinset_card_of_nodup hv_nodup, length_wordList, hv_len]
  let h₂ := filterVarsNU (wordList v) (filterPredHom (fun z ↦ z ∈ T) h₁)
  have hv₂_one : h₂.coeff v = 1 := by
    rw [coeff_filterVarsNU, ite_eq_left fun z hz ↦ hz, coeff_filterPredHom,
      ite_eq_left fun z hz ↦ List.mem_toFinset.mpr hz, hv_one]
  have hsupp₂ : ∀ w : FreeSemigroup Z, h₂.coeff w ≠ 0 →
      (wordList w).length = d ∧ (wordList w).Nodup ∧ (∀ z ∈ wordList w, z ∈ T) := fun w hw ↦ by
    rw [coeff_filterVarsNU] at hw
    by_cases hsub : ∀ z ∈ wordList v, z ∈ wordList w
    · rw [ite_eq_left hsub, coeff_filterPredHom] at hw
      by_cases hwT : ∀ z ∈ wordList w, z ∈ T
      · rw [ite_eq_left hwT] at hw
        have hlen_le := hdeg₁ w hw
        have hfin_eq : (wordList w).toFinset = T := Finset.Subset.antisymm
          (fun z hz ↦ hwT z (List.mem_toFinset.mp hz))
          (fun z hz ↦ List.mem_toFinset.mpr (hsub z (List.mem_toFinset.mp hz)))
        have hcard_w : (wordList w).toFinset.card = d := by rw [hfin_eq, hT_card]
        have hcard_le_len : d ≤ (wordList w).length := hcard_w ▸ List.toFinset_card_le (wordList w)
        have hlen_w : (wordList w).length = d := by rw [length_wordList] at *; omega
        exact ⟨hlen_w, nodup_of_toFinset_card_eq_length_nu (hcard_w.trans hlen_w.symm), hwT⟩
      · rw [ite_eq_right hwT] at hw; exact absurd rfl hw
    · rw [ite_eq_right hsub] at hw; exact absurd rfl hw
  have hvl_len : (wordList v).length = d := by rw [length_wordList, hv_len]
  let idxFun : Fin d → T := fun i ↦
    ⟨(wordList v)[i.1]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
  let eBij : Fin d ≃ T := Equiv.ofBijective idxFun
    ((Fintype.bijective_iff_injective_and_card idxFun).mpr
      ⟨fun i j hij ↦ Fin.ext ((hv_nodup.getElem_inj_iff (hi := by omega) (hj := by omega)).mp
        (congrArg Subtype.val hij)), by simp [hT_card]⟩)
  let proj : Z → Fin d := fun z ↦ if hz : z ∈ T then eBij.symm ⟨z, hz⟩ else ⟨0, hd⟩
  let P : NonUnitalFreeAlgebra F (Fin d) := NonUnitalFreeAlgebra.rename proj h₂
  have hP_mem : P ∈ NonUnitalFreeAlgebra.multilinearSubmodule F d := by
    rw [NonUnitalFreeAlgebra.mem_multilinearSubmodule_iff hd]; ext w
    by_cases hex : ∃ σ : Equiv.Perm (Fin d), NonUnitalFreeAlgebra.permWord hd σ = w
    · obtain ⟨σ, rfl⟩ := hex; rw [NonUnitalFreeAlgebra.coeff_sum_permMonomial]
    · push Not at hex
      rw [show (∑ σ : Equiv.Perm (Fin d), P.coeff (NonUnitalFreeAlgebra.permWord hd σ) •
          NonUnitalFreeAlgebra.permMonomial (R := F) hd σ).coeff w = 0 by
        rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun σ _ ↦ by simp [MonoidAlgebra.coeff_smul, hex σ]]
      by_contra hw_ne
      rw [show P = NonUnitalFreeAlgebra.rename proj h₂ from rfl,
        NonUnitalFreeAlgebra.rename_eq_mapDomain, MonoidAlgebra.mapDomain,
        MonoidAlgebra.coeff_ofCoeff, Finsupp.mapDomain_apply, Finsupp.sum] at hw_ne
      obtain ⟨u, hu_mem, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw_ne
      have hu_map : FreeSemigroup.map proj u = w := by
        by_contra hne; exact hterm_ne (Finsupp.single_eq_of_ne (Ne.symm hne))
      obtain ⟨hu_len, hu_nodup, huT⟩ := hsupp₂ u (Finsupp.mem_support_iff.mp hu_mem)
      have hw_len : (wordList w).length = d := by
        rw [← hu_map, wordList_map, List.length_map, hu_len]
      have hw_nodup : (wordList w).Nodup := by
        rw [← hu_map, wordList_map]
        exact hu_nodup.map_on fun a ha b hb hab ↦ by
          have haT := huT a ha; have hbT := huT b hb
          simp only [proj, haT, hbT, ↓reduceDIte] at hab
          exact congrArg Subtype.val (eBij.symm.injective hab)
      let fw : Fin d → Fin d := fun i ↦ (wordList w)[i.1]'(by omega)
      let σ : Equiv.Perm (Fin d) := Equiv.ofBijective fw (Finite.injective_iff_bijective.mp
        fun i j hij ↦ Fin.ext ((hw_nodup.getElem_inj_iff (hi := by omega) (hj := by omega)).mp hij))
      refine hex σ (wordList_injective ?_)
      rw [NonUnitalFreeAlgebra.permWord_def, wordList_ofFin]
      exact List.ext_getElem (by simp [hw_len]) fun i _ _ ↦ by simp [σ, fw]
  have hv_map : FreeSemigroup.map proj v = NonUnitalFreeAlgebra.permWord hd 1 := by
    refine wordList_injective ?_
    rw [wordList_map, NonUnitalFreeAlgebra.permWord_def, wordList_ofFin]
    refine List.ext_getElem (by rw [List.length_map, hvl_len, List.length_ofFn]) fun i hi₁ hi₂ ↦ ?_
    have hi_lt : i < d := by rwa [List.length_ofFn] at hi₂
    have hvi_lt : i < (wordList v).length := by rwa [List.length_map] at hi₁
    have hmem_i : (wordList v)[i]'hvi_lt ∈ T := List.mem_toFinset.mpr (List.getElem_mem _)
    rw [List.getElem_map, List.getElem_ofFn, Equiv.Perm.one_apply]
    simp only [proj, hmem_i, ↓reduceDIte]; exact eBij.symm_apply_apply ⟨i, hi_lt⟩
  have hP_one : P.coeff (NonUnitalFreeAlgebra.permWord hd 1) = 1 := by
    rw [← hv_map, show P = NonUnitalFreeAlgebra.rename proj h₂ from rfl,
      NonUnitalFreeAlgebra.rename_eq_mapDomain, MonoidAlgebra.mapDomain,
      MonoidAlgebra.coeff_ofCoeff, Finsupp.mapDomain_apply, Finsupp.sum_eq_single v]
    · simp [hv₂_one]
    · intro u hu_ne huv
      refine Finsupp.single_eq_of_ne (Ne.symm fun hmap_eq ↦ huv (wordList_injective ?_))
      have hlist : (wordList u).map proj = (wordList v).map proj := by
        simpa [wordList_map] using congrArg wordList hmap_eq
      have huT := (hsupp₂ u hu_ne).2.2
      refine List.ext_getElem (by simpa using congrArg List.length hlist) fun i hi₁ hi₂ ↦ ?_
      have haT := huT _ (List.getElem_mem hi₁)
      have hbT : (wordList v)[i]'hi₂ ∈ T := List.mem_toFinset.mpr (List.getElem_mem hi₂)
      have hget : ((wordList u).map proj)[i]'(by simpa using hi₁) =
          ((wordList v).map proj)[i]'(by simpa using hi₂) := by simp_rw [hlist]
      rw [List.getElem_map, List.getElem_map] at hget
      simp only [proj, haT, hbT, ↓reduceDIte] at hget
      exact congrArg Subtype.val (eBij.symm.injective hget)
    · intro hv0; rw [hv₂_one] at hv0; exact absurd hv0 one_ne_zero
  exact ⟨d, hd, P, hP_mem, hP_one,
    (satisfiesPoly_filterVarsNU _ (hsat₁.comp_nonUnitalAlgHom _)).rename proj⟩

end Multilinearization

/-! ### 2. Latyshev's decreasing-subsequence method and Regev's theorem -/

section RegevCodimension

private def HasDecSubseq (d : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ g : Fin d → Fin n, StrictMono g ∧ StrictAnti (π ∘ g)

private def segStart {d n : ℕ} (g : Fin d → Fin n) (r : Fin d) : ℕ := (g r).1

private def segStop {d n : ℕ} (g : Fin d → Fin n) (r : Fin d) : ℕ :=
  if h : r.1 + 1 < d then (g ⟨r.1 + 1, h⟩).1 else n

private lemma segStart_lt_segStop {d n : ℕ} (g : Fin d → Fin n) (hg : StrictMono g) (r : Fin d) :
    segStart g r < segStop g r := by
  dsimp [segStart, segStop]
  split_ifs with h
  · exact hg (by simp [Fin.lt_def])
  · exact (g r).2

private lemma segStop_le {d n : ℕ} (g : Fin d → Fin n) (r : Fin d) : segStop g r ≤ n := by
  dsimp [segStop]
  split_ifs with h
  · exact (g ⟨r.1 + 1, h⟩).2.le
  · exact le_rfl

private def idxBlock {d n : ℕ} (g : Fin d → Fin n) (r : Fin d) : List (Fin n) :=
  List.ofFn fun j : Fin (segStop g r - segStart g r) ↦
    ⟨segStart g r + j.1, by have := segStop_le g r; omega⟩

private def prefIdx {d n : ℕ} (hd : 0 < d) (g : Fin d → Fin n) : List (Fin n) :=
  List.ofFn fun j : Fin (g ⟨0, hd⟩).1 ↦ ⟨j.1, j.2.trans (g ⟨0, hd⟩).2⟩

private def prefBound {d n : ℕ} (g : Fin d → Fin n) (m : ℕ) : ℕ :=
  if h : m < d then (g ⟨m, h⟩).1 else n

private lemma prefBound_le {d n : ℕ} (g : Fin d → Fin n) (m : ℕ) : prefBound g m ≤ n := by
  dsimp [prefBound]; split_ifs with h
  · exact (g ⟨m, h⟩).2.le
  · exact le_rfl

private lemma prefIdx_append_take_idxBlock {d n : ℕ} (hd : 0 < d) (g : Fin d → Fin n)
    (hg : StrictMono g) : ∀ (m : ℕ), m ≤ d →
    prefIdx hd g ++ (((List.finRange d).take m).flatMap (idxBlock g)) =
      List.ofFn fun j : Fin (prefBound g m) ↦ ⟨j.1, j.2.trans_le (prefBound_le g m)⟩
  | 0, _ => by
    simp only [List.take_zero, List.flatMap_nil, List.append_nil]
    refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
    · rw [prefIdx, List.length_ofFn, List.length_ofFn, prefBound, dite_eq_left hd]
    · simp only [prefIdx, List.getElem_ofFn]
  | m + 1, hm => by
    have hmd : m < d := hm
    have ih := prefIdx_append_take_idxBlock hd g hg m hmd.le
    have htake : (List.finRange d).take (m + 1) =
        (List.finRange d).take m ++ [⟨m, hmd⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hmd])]; simp
    rw [htake, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ih]
    have hlt : segStart g ⟨m, hmd⟩ < segStop g ⟨m, hmd⟩ := segStart_lt_segStop g hg ⟨m, hmd⟩
    have hm_bound : prefBound g m = (g ⟨m, hmd⟩).1 := by simp [prefBound, hmd]
    have hm1_bound : prefBound g (m + 1) = segStop g ⟨m, hmd⟩ := by
      simp [prefBound, segStop]
    have hlen_left : (List.ofFn fun j : Fin (prefBound g m) ↦
        (⟨j.1, j.2.trans_le (prefBound_le g m)⟩ : Fin n)).length = (g ⟨m, hmd⟩).1 := by
      rw [List.length_ofFn, hm_bound]
    have hlen_lhs :
        (List.ofFn (fun j : Fin (prefBound g m) ↦
          (⟨j.1, j.2.trans_le (prefBound_le g m)⟩ : Fin n)) ++
          idxBlock g ⟨m, hmd⟩).length = prefBound g (m + 1) := by
      rw [List.length_append, hlen_left, idxBlock, List.length_ofFn, hm1_bound]
      change segStart g ⟨m, hmd⟩ + (segStop g ⟨m, hmd⟩ - segStart g ⟨m, hmd⟩) = _
      omega
    refine List.ext_getElem (by rw [hlen_lhs, List.length_ofFn]) fun i hi₁ hi₂ ↦ ?_
    rw [List.length_ofFn] at hi₂
    have hsome :
        (some ((List.ofFn (fun j : Fin (prefBound g m) ↦
          (⟨j.1, j.2.trans_le (prefBound_le g m)⟩ : Fin n)) ++
          idxBlock g ⟨m, hmd⟩)[i]'hi₁) : Option (Fin n)) =
          some ((List.ofFn fun j : Fin (prefBound g (m + 1)) ↦
            (⟨j.1, j.2.trans_le (prefBound_le g (m + 1))⟩ : Fin n))[i]'(by
              simpa [List.length_ofFn] using hi₂)) := by
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, List.getElem?_ofFn,
        dite_eq_left hi₂]
      by_cases him : i < (g ⟨m, hmd⟩).1
      · rw [List.getElem?_append_left (hlen_left ▸ him), List.getElem?_ofFn,
          dite_eq_left (hm_bound ▸ him)]
      · have him_ge : (g ⟨m, hmd⟩).1 ≤ i := Nat.not_lt.mp him
        have hsub_lt : i - (g ⟨m, hmd⟩).1 < segStop g ⟨m, hmd⟩ - segStart g ⟨m, hmd⟩ := by
          dsimp [segStart]; rw [← hm1_bound]; omega
        rw [List.getElem?_append_right (hlen_left ▸ him_ge), hlen_left, idxBlock,
          List.getElem?_ofFn, dite_eq_left hsub_lt]
        congr 1; ext; dsimp [segStart]; omega
    exact Option.some.inj hsome

private lemma list_finRange_perm_map_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    ((List.finRange d).map σ).Perm (List.finRange d) :=
  (List.perm_ext_iff_of_nodup ((List.nodup_finRange d).map σ.injective)
    (List.nodup_finRange d)).mpr fun a ↦ by
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm a, σ.apply_symm_apply a⟩

private lemma wordList_of_perm_flatMap {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (π : Equiv.Perm (Fin n)) (g : Fin d → Fin n) (hg : StrictMono g)
    (σ : Equiv.Perm (Fin d)) :
    ∃ (πσ : Equiv.Perm (Fin n)),
      ((prefIdx hd g ++ (List.finRange d).flatMap fun r ↦ idxBlock g (σ r)).map π) =
        wordList (NonUnitalFreeAlgebra.permWord hn πσ) ∧
      (σ = 1 → πσ = π) ∧
      (∀ k : Fin d, (∀ r : Fin d, r < k → σ r = r) → k < σ k →
        (∀ i : Fin n, i < g k → πσ i = π i) ∧ πσ (g k) = π (g (σ k))) := by
  let L : List (Fin n) := prefIdx hd g ++ (List.finRange d).flatMap fun r ↦ idxBlock g (σ r)
  have hL_id : prefIdx hd g ++ (List.finRange d).flatMap (idxBlock g) = List.finRange n := by
    have h := prefIdx_append_take_idxBlock hd g hg d le_rfl
    rw [List.take_of_length_le (by simp)] at h
    rw [h]
    refine List.ext_getElem (by simp [prefBound]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_finRange]
    rfl
  have hL_perm : L.Perm (List.finRange n) := by
    have hfm : ((List.finRange d).flatMap fun r ↦ idxBlock g (σ r)).Perm
        ((List.finRange d).flatMap (idxBlock g)) := by
      rw [show (List.finRange d).flatMap (fun r ↦ idxBlock g (σ r)) =
          ((List.finRange d).map σ).flatMap (idxBlock g) by rw [List.flatMap_map]]
      exact (list_finRange_perm_map_perm σ).flatMap fun _ _ ↦ .refl _
    exact (List.Perm.append_left _ hfm).trans (hL_id ▸ .refl _)
  have hL_len : L.length = n := hL_perm.length_eq.trans List.length_finRange
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr (List.nodup_finRange n)
  let qFun : Fin n → Fin n := fun i ↦ L[i.1]'(i.2.trans_eq hL_len.symm)
  have hq_inj : Function.Injective qFun := fun i j hij ↦
    Fin.ext ((hL_nodup.getElem_inj_iff
      (hi := i.2.trans_eq hL_len.symm) (hj := j.2.trans_eq hL_len.symm)).mp hij)
  let q : Equiv.Perm (Fin n) := Equiv.ofBijective qFun (Finite.injective_iff_bijective.mp hq_inj)
  refine ⟨π * q, ?_, fun h1 ↦ ?_, fun k hk_lt hσk ↦ ?_⟩
  · rw [NonUnitalFreeAlgebra.permWord_def, wordList_ofFin]
    refine List.ext_getElem (by rw [List.length_map, hL_len, List.length_ofFn]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_map, List.getElem_ofFn]
    rfl
  · subst h1
    have hL1 : L = List.finRange n := hL_id
    ext i
    simp only [Equiv.Perm.mul_apply, q, Equiv.ofBijective_apply, qFun]
    congr 1
    exact Fin.ext (by simp [hL1])
  · have hk_eq : ((List.finRange d).take k.1).flatMap (fun r ↦ idxBlock g (σ r)) =
        ((List.finRange d).take k.1).flatMap (idxBlock g) := by
      refine List.flatMap_congr fun r hr ↦ ?_
      have hr_lt : r < k := by
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hr
        have hj_take : j < k.1 := lt_of_lt_of_le hj_lt (by simp)
        rw [List.getElem_take, List.getElem_finRange] at hj_eq
        exact hj_eq ▸ Fin.mk_lt_mk.mpr hj_take
      rw [hk_lt r hr_lt]
    have hsplit_fin : List.finRange d =
        (List.finRange d).take k.1 ++ [k] ++ (List.finRange d).drop (k.1 + 1) := by
      have h1 : (List.finRange d).take (k.1 + 1) = (List.finRange d).take k.1 ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by simp)]; simp
      rw [← h1, List.take_append_drop]
    have hpref_k := prefIdx_append_take_idxBlock hd g hg k.1 k.2.le
    have hpref_len : (prefIdx hd g ++ ((List.finRange d).take k.1).flatMap (idxBlock g)).length =
        (g k).1 := by
      rw [hpref_k, List.length_ofFn]
      simp [prefBound]
    have hL_split : L =
        (prefIdx hd g ++ ((List.finRange d).take k.1).flatMap (idxBlock g)) ++
          (idxBlock g (σ k) ++ ((List.finRange d).drop (k.1 + 1)).flatMap
            fun r ↦ idxBlock g (σ r)) := by
      dsimp [L]
      conv_lhs => rw [hsplit_fin, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        hk_eq]
      simp only [List.append_assoc]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi_val : i.1 < (g k).1 := hi
      have hsome : (some (L[i.1]'(i.2.trans_eq hL_len.symm)) : Option (Fin n)) = some i := by
        rw [← List.getElem?_eq_getElem, hL_split, List.getElem?_append_left (hpref_len ▸ hi_val),
          hpref_k, List.getElem?_ofFn, dite_eq_left (by simp [prefBound, hi_val])]
      exact congrArg π (Option.some.inj hsome)
    · have hpos_seg : 0 < segStop g (σ k) - segStart g (σ k) :=
        Nat.sub_pos_of_lt (segStart_lt_segStop g hg (σ k))
      have hpos_block : 0 < (idxBlock g (σ k)).length := by
        rw [idxBlock, List.length_ofFn]; exact hpos_seg
      have hsome : (some (L[(g k).1]'((g k).2.trans_eq hL_len.symm)) : Option (Fin n)) =
          some (g (σ k)) := by
        rw [← List.getElem?_eq_getElem, hL_split, List.getElem?_append_right hpref_len.le,
          hpref_len, Nat.sub_self, List.getElem?_append_left hpos_block, idxBlock,
          List.getElem?_ofFn, dite_eq_left hpos_seg]
        simp [segStart]
      exact congrArg π (Option.some.inj hsome)

private lemma lift_single_one_eq_single {R X Y : Type*} [CommSemiring R]
    (φ : X → FreeSemigroup Y) (w : FreeSemigroup X) :
    FreeSemigroup.lift (fun x ↦ MonoidAlgebra.single (φ x) (1 : R)) w =
      MonoidAlgebra.single (FreeSemigroup.lift φ w) 1 := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => simp
  | ih2 x u _ ih =>
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, ih,
      MonoidAlgebra.single_mul_single, one_mul]

private lemma wordList_lift {X Y : Type*} (φ : X → FreeSemigroup Y) (w : FreeSemigroup X) :
    wordList (FreeSemigroup.lift φ w) = (wordList w).flatMap (fun x ↦ wordList (φ x)) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => simp [wordList_of]
  | ih2 x u _ ih => simp [wordList_mul, wordList_of, ih]

private lemma permWord_eq_blocks_mul {F A : Type*} [Field F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (g : Fin d → Fin n) (hg : StrictMono g)
    (π : Equiv.Perm (Fin n)) :
    ∃ (u : Fin d → NonUnitalFreeAlgebra F (Fin n))
      (prefMul : NonUnitalFreeAlgebra F (Fin n) →ₗ[F] NonUnitalFreeAlgebra F (Fin n)),
      (∀ x, SatisfiesPoly F A x → SatisfiesPoly F A (prefMul x)) ∧
      (∀ σ : Equiv.Perm (Fin d), ∃ πσ : Equiv.Perm (Fin n),
        prefMul (NonUnitalFreeAlgebra.eval u
          (NonUnitalFreeAlgebra.permMonomial (R := F) hd σ)) =
          NonUnitalFreeAlgebra.permMonomial hn πσ ∧
        (σ = 1 → πσ = π) ∧
        (∀ k : Fin d, (∀ r : Fin d, r < k → σ r = r) → k < σ k →
          (∀ i : Fin n, i < g k → πσ i = π i) ∧ πσ (g k) = π (g (σ k)))) := by
  let uWord : Fin d → FreeSemigroup (Fin n) := fun r ↦
    FreeSemigroup.ofFin (Nat.sub_pos_of_lt (segStart_lt_segStop g hg r))
      fun j ↦ π ⟨segStart g r + j.1, by have := segStop_le g r; omega⟩
  have huWord_list : ∀ r : Fin d, wordList (uWord r) = (idxBlock g r).map π := fun r ↦ by
    rw [wordList_ofFin, idxBlock, List.map_ofFn]; rfl
  let u : Fin d → NonUnitalFreeAlgebra F (Fin n) := fun r ↦ MonoidAlgebra.single (uWord r) 1
  let prefMul : NonUnitalFreeAlgebra F (Fin n) →ₗ[F] NonUnitalFreeAlgebra F (Fin n) :=
    if hp : 0 < (g ⟨0, hd⟩).1 then
      LinearMap.mulLeft F
        (MonoidAlgebra.single (FreeSemigroup.ofFin hp
          fun j ↦ π ⟨j.1, j.2.trans (g ⟨0, hd⟩).2⟩) (1 : F))
    else LinearMap.id
  refine ⟨u, prefMul, fun x hx ↦ ?_, fun σ ↦ ?_⟩
  · dsimp [prefMul]
    split_ifs with hp
    · exact hx.mul_left _
    · exact hx
  · obtain ⟨πσ, hword, h1, hlex⟩ := wordList_of_perm_flatMap hn hd π g hg σ
    refine ⟨πσ, ?_, h1, hlex⟩
    have hev : NonUnitalFreeAlgebra.eval u (NonUnitalFreeAlgebra.permMonomial (R := F) hd σ) =
        MonoidAlgebra.single (FreeSemigroup.lift uWord (NonUnitalFreeAlgebra.permWord hd σ)) 1 := by
      rw [NonUnitalFreeAlgebra.eval_permMonomial]
      exact lift_single_one_eq_single uWord _
    have hflat_list : wordList (FreeSemigroup.lift uWord (NonUnitalFreeAlgebra.permWord hd σ)) =
        ((List.finRange d).flatMap fun r ↦ idxBlock g (σ r)).map π := by
      rw [wordList_lift, NonUnitalFreeAlgebra.permWord_def, wordList_ofFin,
        List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun r _ ↦ ?_
      exact huWord_list (σ r)
    rw [hev]
    dsimp [prefMul]
    split_ifs with hp
    · rw [LinearMap.mulLeft_apply, MonoidAlgebra.single_mul_single, one_mul]
      congr 1
      apply wordList_injective
      rw [wordList_mul, wordList_ofFin, hflat_list]
      have hpref_map : List.ofFn (fun j : Fin (g ⟨0, hd⟩).1 ↦
          π ⟨j.1, j.2.trans (g ⟨0, hd⟩).2⟩) = (prefIdx hd g).map π := by
        rw [prefIdx, List.map_ofFn]; rfl
      rw [hpref_map, ← List.map_append]
      exact hword
    · have h0 : (g ⟨0, hd⟩).1 = 0 := by omega
      have hpref_nil : prefIdx hd g = [] := by
        rw [prefIdx, List.eq_nil_iff_length_eq_zero, List.length_ofFn, h0]
      rw [hpref_nil, List.nil_append] at hword
      rw [LinearMap.id_apply]
      congr 1
      exact wordList_injective (hflat_list.trans hword)

private lemma perm_lex_lt_of_prefix {n : ℕ} {π πσ : Equiv.Perm (Fin n)} (i₀ : Fin n)
    (hpref : ∀ i : Fin n, i < i₀ → πσ i = π i) (hlt : πσ i₀ < π i₀) :
    toLex (⇑πσ : Fin n → Fin n) < toLex (⇑π : Fin n → Fin n) :=
  ⟨i₀, fun i hi ↦ hpref i hi, hlt⟩

private def decLen {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if hi : i < n then
    1 + ((Finset.range i).attach.sup fun x ↦
      if π ⟨i, hi⟩ < π ⟨x.1, (Finset.mem_range.mp x.2).trans hi⟩ then decLen π x.1 else 0)
  else 0
termination_by i
decreasing_by exact Finset.mem_range.mp x.2

private lemma one_le_decLen {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    1 ≤ decLen π i := by
  rw [decLen, dite_eq_left hi]; omega

private lemma decLen_lt_of_gt {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hji : j < i) (hgt : π i < π j) :
    decLen π j.1 + 1 ≤ decLen π i.1 := by
  have hi : i.1 < n := i.2
  have hdef : decLen π i.1 = 1 + ((Finset.range i.1).attach.sup fun x ↦
      if π ⟨i.1, hi⟩ < π ⟨x.1, (Finset.mem_range.mp x.2).trans hi⟩ then decLen π x.1 else 0) := by
    rw [decLen, dite_eq_left hi]
  have hj_mem : j.1 ∈ Finset.range i.1 := Finset.mem_range.mpr hji
  have hle : (if π i < π j then decLen π j.1 else 0) ≤
      ((Finset.range i.1).attach.sup fun x ↦
        if π ⟨i.1, hi⟩ < π ⟨x.1, (Finset.mem_range.mp x.2).trans hi⟩ then decLen π x.1 else 0) :=
    Finset.le_sup (f := fun x : {k // k ∈ Finset.range i.1} ↦
      if π ⟨i.1, hi⟩ < π ⟨x.1, (Finset.mem_range.mp x.2).trans hi⟩ then decLen π x.1 else 0)
      (Finset.mem_attach _ ⟨j.1, hj_mem⟩)
  rw [ite_eq_left hgt] at hle
  omega

private lemma exists_decSubseq_of_decLen {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∀ (m : ℕ) (i : ℕ) (hi : i < n), decLen π i = m + 1 →
      ∃ g : Fin (m + 1) → Fin n, StrictMono g ∧ StrictAnti (π ∘ g) ∧
        g ⟨m, Nat.lt_succ_self m⟩ = ⟨i, hi⟩
  | 0, i, hi, _ =>
    ⟨fun _ ↦ ⟨i, hi⟩, fun a b hab ↦ absurd (Fin.lt_def.mp hab) (by omega),
      fun a b hab ↦ absurd (Fin.lt_def.mp hab) (by omega), rfl⟩
  | m + 1, i, hi, heq => by
    have hdef : decLen π i = 1 + ((Finset.range i).attach.sup fun x ↦
        if π ⟨i, hi⟩ < π ⟨x.1, (Finset.mem_range.mp x.2).trans hi⟩ then decLen π x.1 else 0) := by
      rw [decLen, dite_eq_left hi]
    have hsup : ((Finset.range i).attach.sup fun x ↦
        if π ⟨i, hi⟩ < π ⟨x.1, (Finset.mem_range.mp x.2).trans hi⟩
        then decLen π x.1 else 0) = m + 1 := by
      omega
    have hne : (Finset.range i).attach.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sup_empty] at hsup
      simp at hsup
    obtain ⟨⟨j, hj⟩, _, hj_eq⟩ := Finset.exists_mem_eq_sup _ hne (fun x ↦
      if π ⟨i, hi⟩ < π ⟨x.1, (Finset.mem_range.mp x.2).trans hi⟩ then decLen π x.1 else 0)
    rw [hsup] at hj_eq
    have hj_lt : j < i := Finset.mem_range.mp hj
    have hjn : j < n := hj_lt.trans hi
    have hpi : π ⟨i, hi⟩ < π ⟨j, hjn⟩ := by
      by_contra hnot
      dsimp only at hj_eq
      rw [ite_eq_right hnot] at hj_eq
      omega
    have hj_len : decLen π j = m + 1 := by
      dsimp only at hj_eq
      rw [ite_eq_left hpi] at hj_eq
      exact hj_eq.symm
    obtain ⟨g', hg'_mono, hg'_anti, hg'_last⟩ := exists_decSubseq_of_decLen π m j hjn hj_len
    refine ⟨Fin.snoc g' ⟨i, hi⟩, ?_, ?_, Fin.snoc_last _ _⟩
    · intro a b hab
      by_cases hb : b = Fin.last (m + 1)
      · subst hb
        have ha_lt : a.1 < m + 1 := hab
        have ha_eq : a = (⟨a.1, ha_lt⟩ : Fin (m + 1)).castSucc := rfl
        rw [Fin.snoc_last, ha_eq, Fin.snoc_castSucc]
        have hle : g' ⟨a.1, ha_lt⟩ ≤ g' ⟨m, Nat.lt_succ_self m⟩ :=
          hg'_mono.monotone (by simp [Fin.le_def]; omega)
        change g' ⟨a.1, ha_lt⟩ < ⟨i, hi⟩
        have hj_fin : (⟨j, hjn⟩ : Fin n) < ⟨i, hi⟩ := Fin.mk_lt_mk.mpr hj_lt
        rw [← hg'_last] at hj_fin
        exact lt_of_le_of_lt hle hj_fin
      · have hb_lt : b.1 < m + 1 := lt_of_le_of_ne (Fin.is_le b) (Fin.val_ne_iff.mpr hb)
        have ha_lt : a.1 < m + 1 := (Fin.lt_def.mp hab).trans hb_lt
        have ha_eq : a = (⟨a.1, ha_lt⟩ : Fin (m + 1)).castSucc := rfl
        have hb_eq : b = (⟨b.1, hb_lt⟩ : Fin (m + 1)).castSucc := rfl
        rw [ha_eq, hb_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hg'_mono (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab))
    · intro a b hab
      by_cases hb : b = Fin.last (m + 1)
      · subst hb
        have ha_lt : a.1 < m + 1 := hab
        have ha_eq : a = (⟨a.1, ha_lt⟩ : Fin (m + 1)).castSucc := rfl
        dsimp [Function.comp]
        rw [Fin.snoc_last, ha_eq, Fin.snoc_castSucc]
        have hle : (π ∘ g') ⟨m, Nat.lt_succ_self m⟩ ≤ (π ∘ g') ⟨a.1, ha_lt⟩ :=
          hg'_anti.antitone (by simp [Fin.le_def]; omega)
        change π ⟨i, hi⟩ < π (g' ⟨a.1, ha_lt⟩)
        have hlt' : π ⟨i, hi⟩ < (π ∘ g') ⟨m, Nat.lt_succ_self m⟩ := by
          dsimp [Function.comp]; rw [hg'_last]; exact hpi
        exact lt_of_lt_of_le hlt' hle
      · have hb_lt : b.1 < m + 1 := lt_of_le_of_ne (Fin.is_le b) (Fin.val_ne_iff.mpr hb)
        have ha_lt : a.1 < m + 1 := (Fin.lt_def.mp hab).trans hb_lt
        have ha_eq : a = (⟨a.1, ha_lt⟩ : Fin (m + 1)).castSucc := rfl
        have hb_eq : b = (⟨b.1, hb_lt⟩ : Fin (m + 1)).castSucc := rfl
        dsimp [Function.comp]
        rw [ha_eq, hb_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hg'_anti (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab))

private lemma decLen_lt_of_not_hasDecSubseq {d n : ℕ} (_hd : 0 < d) {π : Equiv.Perm (Fin n)}
    (hno : ¬ HasDecSubseq d π) (i : Fin n) : decLen π i.1 < d := by
  by_contra hge
  have h1 : 1 ≤ decLen π i.1 := one_le_decLen π i.2
  have hex := exists_decSubseq_of_decLen π (decLen π i.1 - 1) i.1 i.2 (by omega)
  obtain ⟨g, hg_mono, hg_anti, _⟩ := hex
  let g' : Fin d → Fin n := fun r ↦ g ⟨r.1, by omega⟩
  refine hno ⟨g', ?_, ?_⟩
  · intro a b hab; exact hg_mono (Fin.mk_lt_mk.mpr hab)
  · intro a b hab; exact hg_anti (Fin.mk_lt_mk.mpr hab)

private lemma card_not_hasDecSubseq_le {d n : ℕ} (hd2 : 2 ≤ d) :
    Nat.card {π : Equiv.Perm (Fin n) // ¬ HasDecSubseq d π} ≤ ((d - 1) ^ 2) ^ n := by
  have hd : 0 < d := by omega
  let colorSafe : {π : Equiv.Perm (Fin n) // ¬ HasDecSubseq d π} → Fin n → Fin (d - 1) :=
    fun π i ↦ ⟨decLen π.1 i.1 - 1, by
      have hlt := decLen_lt_of_not_hasDecSubseq hd π.2 i
      omega⟩
  have hmono_on_color : ∀ (π : {π : Equiv.Perm (Fin n) // ¬ HasDecSubseq d π})
      {i j : Fin n}, i < j → colorSafe π i = colorSafe π j → π.1 i < π.1 j := by
    intro π i j hij hcol
    have h1i := one_le_decLen π.1 i.2
    have h1j := one_le_decLen π.1 j.2
    have hlen_eq : decLen π.1 i.1 = decLen π.1 j.1 := by
      have hval := congrArg Fin.val hcol
      dsimp [colorSafe] at hval
      omega
    have hne : π.1 i ≠ π.1 j := fun h ↦ hij.ne (π.1.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · have hlt1 := decLen_lt_of_gt π.1 hij hgt
      omega
  let encode : {π : Equiv.Perm (Fin n) // ¬ HasDecSubseq d π} →
      (Fin n → Fin (d - 1)) × (Fin n → Fin (d - 1)) :=
    fun π ↦ (colorSafe π, fun v ↦ colorSafe π (π.1.symm v))
  have hinj : Function.Injective encode := by
    rintro ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ heq
    ext1
    by_contra hne
    have hne_fun : ∃ x : Fin n, π₁ x ≠ π₂ x := by
      by_contra h; push Not at h; exact hne (Equiv.ext h)
    obtain ⟨x, hx⟩ := hne_fun
    have hc1 : colorSafe ⟨π₁, h₁⟩ = colorSafe ⟨π₂, h₂⟩ := congrArg Prod.fst heq
    have hc2 : (fun v ↦ colorSafe ⟨π₁, h₁⟩ (π₁.symm v)) =
        (fun v ↦ colorSafe ⟨π₂, h₂⟩ (π₂.symm v)) := congrArg Prod.snd heq
    let a : Fin (d - 1) := colorSafe ⟨π₁, h₁⟩ x
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ colorSafe ⟨π₁, h₁⟩ i = a
    let T : Finset (Fin n) := Finset.univ.filter fun v ↦ colorSafe ⟨π₁, h₁⟩ (π₁.symm v) = a
    have hmem_T₁ : ∀ i : Fin n, π₁ i ∈ T ↔ i ∈ S := fun i ↦ by simp [S, T]
    have hmem_T₂ : ∀ i : Fin n, π₂ i ∈ T ↔ i ∈ S := fun i ↦ by
      have h2 := congrFun hc2 (π₂ i)
      have h1 := congrFun hc1 i
      simp only [Equiv.symm_apply_apply] at h2
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h2, ← h1]
    let D : Finset (Fin n) := S.filter fun i ↦ π₁ i ≠ π₂ i
    have hD_ne : D.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rfl⟩, hx⟩⟩
    let i₀ : Fin n := D.min' hD_ne
    have hi₀_mem : i₀ ∈ D := D.min'_mem hD_ne
    have hi₀_S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_mem).1
    have hi₀_ne : π₁ i₀ ≠ π₂ i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hcol₁ : colorSafe ⟨π₁, h₁⟩ i₀ = a := (Finset.mem_filter.mp hi₀_S).2
    have hcol₂ : colorSafe ⟨π₂, h₂⟩ i₀ = a := (congrFun hc1 i₀).symm.trans hcol₁
    rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
    · have hj_mem : π₁ i₀ ∈ T := (hmem_T₁ i₀).mpr hi₀_S
      let j : Fin n := π₂.symm (π₁ i₀)
      have hj_S : j ∈ S := (hmem_T₂ j).mp (by simpa [j] using hj_mem)
      have hj_eq : π₂ j = π₁ i₀ := Equiv.apply_symm_apply π₂ _
      rcases lt_trichotomy j i₀ with hji | hjeq | hij
      · have hj_notD : j ∉ D := fun h ↦ absurd (D.min'_le j h) (not_le_of_gt hji)
        have hj_eq₁₂ : π₁ j = π₂ j := by
          by_contra hne_j; exact hj_notD (Finset.mem_filter.mpr ⟨hj_S, hne_j⟩)
        exact hji.ne (π₁.injective (hj_eq₁₂.trans hj_eq))
      · rw [hjeq] at hj_eq
        exact hi₀_ne hj_eq.symm
      · have hj_col₂ : colorSafe ⟨π₂, h₂⟩ j = a :=
          (congrFun hc1 j).symm.trans (Finset.mem_filter.mp hj_S).2
        have hlt2 := hmono_on_color ⟨π₂, h₂⟩ hij (hcol₂.trans hj_col₂.symm)
        rw [hj_eq] at hlt2
        exact absurd hlt2 (not_lt_of_gt hlt)
    · have hj_mem : π₂ i₀ ∈ T := (hmem_T₂ i₀).mpr hi₀_S
      let j : Fin n := π₁.symm (π₂ i₀)
      have hj_S : j ∈ S := (hmem_T₁ j).mp (by simpa [j] using hj_mem)
      have hj_eq : π₁ j = π₂ i₀ := Equiv.apply_symm_apply π₁ _
      rcases lt_trichotomy j i₀ with hji | hjeq | hij
      · have hj_notD : j ∉ D := fun h ↦ absurd (D.min'_le j h) (not_le_of_gt hji)
        have hj_eq₁₂ : π₁ j = π₂ j := by
          by_contra hne_j; exact hj_notD (Finset.mem_filter.mpr ⟨hj_S, hne_j⟩)
        exact hji.ne (π₂.injective (hj_eq₁₂.symm.trans hj_eq))
      · rw [hjeq] at hj_eq
        exact hi₀_ne hj_eq
      · have hj_col₁ : colorSafe ⟨π₁, h₁⟩ j = a := (Finset.mem_filter.mp hj_S).2
        have hlt1 := hmono_on_color ⟨π₁, h₁⟩ hij (hcol₁.trans hj_col₁.symm)
        rw [hj_eq] at hlt1
        exact absurd hlt1 (not_lt_of_gt hgt)
  refine (Nat.card_le_card_of_injective encode hinj).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ← mul_pow, ← sq]

/-- **Regev's Exponential Codimension Bound (Explicit Form)**: if a non-unital `F`-algebra `A`
over a field `F` satisfies a monic homogeneous multilinear polynomial `f` of positive degree
`0 < d`, then $c_n(A) \le \bigl((d - 1)^2\bigr)^n$ for every $n \in \mathbb{N}$. -/
theorem codim_le_pow_of_satisfiesPoly_multilinear {F A : Type*} [Field F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {d : ℕ} (hd : 0 < d) {f : NonUnitalFreeAlgebra F (Fin d)}
    (hf_mem : f ∈ NonUnitalFreeAlgebra.multilinearSubmodule F d)
    (hf_monic : f.coeff (NonUnitalFreeAlgebra.permWord hd 1) = 1)
    (hf_sat : SatisfiesPoly F A f) (n : ℕ) :
    codim F A n ≤ ((d - 1) ^ 2) ^ n := by
  classical
  by_cases hn : n = 0
  · subst hn; simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  by_cases hd1 : d = 1
  · subst hd1
    have hf_eq : f = NonUnitalFreeAlgebra.of (R := F) 0 := by
      rw [(NonUnitalFreeAlgebra.mem_multilinearSubmodule_iff hd).mp hf_mem]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))
        (fun σ _ hσ ↦ absurd (Subsingleton.elim σ 1) hσ)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [hf_monic, one_smul, NonUnitalFreeAlgebra.permMonomial_def,
        NonUnitalFreeAlgebra.permWord_def, FreeSemigroup.ofFin_one, Equiv.Perm.one_apply,
        NonUnitalFreeAlgebra.of_def]
    have hzero : ∀ a : A, a = 0 := fun a ↦ by
      have hev := hf_sat (fun _ ↦ a)
      simpa [hf_eq] using hev
    have hsub : Subsingleton A := ⟨fun a b ↦ by rw [hzero a, hzero b]⟩
    let M := NonUnitalFreeAlgebra.multilinearSubmodule F n
    let K := (ordinaryTIdeal F A (Fin n)).comap M.subtype
    have htop : K = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro m v
      exact Subsingleton.elim _ _
    have : Subsingleton (M ⧸ K) := Submodule.Quotient.subsingleton_iff.mpr htop
    have hbot : Module.finrank F (M ⧸ K) = 0 := Module.finrank_zero_of_subsingleton
    rw [codim_def, hbot]
    exact Nat.zero_le _
  have hd2 : 2 ≤ d := by omega
  let M := NonUnitalFreeAlgebra.multilinearSubmodule F n
  let K := (ordinaryTIdeal F A (Fin n)).comap M.subtype
  let gen : {π : Equiv.Perm (Fin n) // ¬ HasDecSubseq d π} → (M ⧸ K) := fun π ↦
    K.mkQ ⟨NonUnitalFreeAlgebra.permMonomial hn_pos π.1,
      NonUnitalFreeAlgebra.permMonomial_mem_multilinearSubmodule hn_pos π.1⟩
  let S : Submodule F (M ⧸ K) := Submodule.span F (Set.range gen)
  have hmem_S : ∀ l : Lex (Fin n → Fin n), ∀ π : Equiv.Perm (Fin n), toLex ⇑π = l →
      K.mkQ ⟨NonUnitalFreeAlgebra.permMonomial hn_pos π,
        NonUnitalFreeAlgebra.permMonomial_mem_multilinearSubmodule hn_pos π⟩ ∈ S := by
    intro l
    refine WellFounded.induction
      (C := fun l ↦ ∀ π : Equiv.Perm (Fin n), toLex ⇑π = l →
        K.mkQ ⟨NonUnitalFreeAlgebra.permMonomial hn_pos π,
          NonUnitalFreeAlgebra.permMonomial_mem_multilinearSubmodule hn_pos π⟩ ∈ S)
      (wellFounded_lt (α := Lex (Fin n → Fin n))) l (fun l ih π hl ↦ ?_)
    by_cases hdec : HasDecSubseq d π
    · obtain ⟨g, hg_mono, hg_anti⟩ := hdec
      obtain ⟨u, prefMul, hpref_sat, hblocks⟩ :=
        permWord_eq_blocks_mul (F := F) (A := A) hn_pos hd g hg_mono π
      choose πσ hπσ_eq hπσ_one hπσ_lex using hblocks
      let P : NonUnitalFreeAlgebra F (Fin n) := prefMul (NonUnitalFreeAlgebra.eval u f)
      have hP_sat : SatisfiesPoly F A P := hpref_sat _ (hf_sat.comp_nonUnitalAlgHom _)
      have hf_exp := (NonUnitalFreeAlgebra.mem_multilinearSubmodule_iff hd).mp hf_mem
      have hP_exp : P = ∑ σ : Equiv.Perm (Fin d),
          f.coeff (NonUnitalFreeAlgebra.permWord hd σ) •
            NonUnitalFreeAlgebra.permMonomial hn_pos (πσ σ) := by
        dsimp [P]
        conv_lhs => rw [hf_exp]
        simp only [map_sum, map_smul, hπσ_eq]
      have hP_mem_M : P ∈ M := by
        rw [hP_exp]
        exact Submodule.sum_mem _ fun σ _ ↦
          Submodule.smul_mem _ _ (NonUnitalFreeAlgebra.permMonomial_mem_multilinearSubmodule _ _)
      have hP_zero : K.mkQ ⟨P, hP_mem_M⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero K).mpr hP_sat
      have hsum_split : (⟨P, hP_mem_M⟩ : M) =
          ⟨NonUnitalFreeAlgebra.permMonomial hn_pos π,
            NonUnitalFreeAlgebra.permMonomial_mem_multilinearSubmodule hn_pos π⟩ +
          ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
            f.coeff (NonUnitalFreeAlgebra.permWord hd σ) •
              ⟨NonUnitalFreeAlgebra.permMonomial hn_pos (πσ σ),
                NonUnitalFreeAlgebra.permMonomial_mem_multilinearSubmodule hn_pos (πσ σ)⟩ := by
        apply Subtype.ext
        rw [Submodule.coe_add, Submodule.coe_sum]
        simp only [Submodule.coe_smul]
        rw [hP_exp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin d))),
          hf_monic, one_smul, hπσ_one 1 rfl]
      have hmk_eq : K.mkQ ⟨NonUnitalFreeAlgebra.permMonomial hn_pos π,
          NonUnitalFreeAlgebra.permMonomial_mem_multilinearSubmodule hn_pos π⟩ =
          - ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
            f.coeff (NonUnitalFreeAlgebra.permWord hd σ) •
              K.mkQ ⟨NonUnitalFreeAlgebra.permMonomial hn_pos (πσ σ),
                NonUnitalFreeAlgebra.permMonomial_mem_multilinearSubmodule hn_pos (πσ σ)⟩ := by
        have h0 := congrArg K.mkQ hsum_split
        rw [hP_zero, map_add, map_sum] at h0
        simp only [map_smul] at h0
        exact eq_neg_of_add_eq_zero_left h0.symm
      rw [hmk_eq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun σ hσ ↦ Submodule.smul_mem _ _ ?_)
      have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      have hdiff_ne : (Finset.univ.filter fun r : Fin d ↦ σ r ≠ r).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
        exact hσ1 (Equiv.ext fun r ↦ by simpa using hempty (Finset.mem_univ r))
      let k : Fin d := (Finset.univ.filter fun r : Fin d ↦ σ r ≠ r).min' hdiff_ne
      have hk_mem := Finset.min'_mem _ hdiff_ne
      have hk_ne : σ k ≠ k := (Finset.mem_filter.mp hk_mem).2
      have hk_min : ∀ r : Fin d, r < k → σ r = r := fun r hr ↦ by
        by_contra hne
        have hr_mem : r ∈ Finset.univ.filter (fun r : Fin d ↦ σ r ≠ r) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        exact not_le_of_gt hr (Finset.min'_le _ r hr_mem)
      have hk_lt : k < σ k := by
        rcases lt_or_gt_of_ne hk_ne with hgt | hlt
        · have heq_k := hk_min (σ k) hgt
          exact absurd (σ.injective heq_k) hk_ne
        · exact hlt
      obtain ⟨hpref, hdiff⟩ := hπσ_lex σ k hk_min hk_lt
      have hlex_lt : toLex ⇑(πσ σ) < l := by
        rw [← hl]
        refine perm_lex_lt_of_prefix (g k) hpref ?_
        rw [hdiff]
        exact hg_anti hk_lt
      exact ih (toLex ⇑(πσ σ)) hlex_lt (πσ σ) rfl
    · exact Submodule.subset_span ⟨⟨π, hdec⟩, rfl⟩
  have hS_top : S = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro q
    obtain ⟨m, rfl⟩ := K.mkQ_surjective q
    have hm_exp : (m : NonUnitalFreeAlgebra F (Fin n)) =
        ∑ π : Equiv.Perm (Fin n), (m : NonUnitalFreeAlgebra F (Fin n)).coeff
          (NonUnitalFreeAlgebra.permWord hn_pos π) •
            NonUnitalFreeAlgebra.permMonomial hn_pos π :=
      (NonUnitalFreeAlgebra.mem_multilinearSubmodule_iff hn_pos).mp m.2
    have hm_sub : m = ∑ π : Equiv.Perm (Fin n),
        (m : NonUnitalFreeAlgebra F (Fin n)).coeff (NonUnitalFreeAlgebra.permWord hn_pos π) •
          ⟨NonUnitalFreeAlgebra.permMonomial hn_pos π,
            NonUnitalFreeAlgebra.permMonomial_mem_multilinearSubmodule hn_pos π⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa [Submodule.coe_smul] using hm_exp
    rw [hm_sub, map_sum]
    refine Submodule.sum_mem _ fun π _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hmem_S (toLex ⇑π) π rfl)
  rw [codim_def]
  exact (finrank_le_of_span_eq_top hS_top).trans
    (by simpa [Nat.card_eq_fintype_card] using card_not_hasDecSubseq_le (n := n) hd2)

/-- **Regev's Exponential Codimension Theorem (`ℕ` bound)**: for every non-unital `PI`-algebra
`A` over a field `F`, there exists an integer base `C ≥ 1` such that `codim F A n ≤ C ^ n` for
all `n : ℕ`. -/
theorem exists_nat_codim_le_pow_of_isPI {F A : Type*} [Field F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hPI : IsPI F A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, codim F A n ≤ C ^ n := by
  obtain ⟨d, hd, f, hf_mem, hf_monic, hf_sat⟩ :=
    exists_monic_multilinear_satisfiesPoly_of_isPI hPI
  refine ⟨max 1 ((d - 1) ^ 2), le_max_left _ _, fun n ↦ ?_⟩
  exact (codim_le_pow_of_satisfiesPoly_multilinear hd hf_mem hf_monic hf_sat n).trans
    (Nat.pow_le_pow_left (le_max_right _ _) n)

/-- **Regev's Exponential Codimension Theorem**: for every non-unital `PI`-algebra `A` over a
field `F`, there exists `d ≥ 1` in `ℝ` such that `(codim F A n : ℝ) ≤ d ^ n` for all `n : ℕ`. -/
theorem exists_codim_le_pow_of_isPI {F A : Type*} [Field F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hPI : IsPI F A) :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ n : ℕ, (codim F A n : ℝ) ≤ d ^ n := by
  obtain ⟨C, hC1, hC⟩ := exists_nat_codim_le_pow_of_isPI hPI
  refine ⟨(C : ℝ), by exact_mod_cast hC1, fun n ↦ ?_⟩
  exact_mod_cast hC n

end RegevCodimension

end NonUnitalAlgebra

namespace Algebra

/-- **Regev's Exponential Codimension Theorem (Unital Case)**: every unital `PI`-algebra `U`
over a field `F` has exponentially bounded ordinary codimension sequence
`(NonUnitalAlgebra.codim F U n : ℝ) ≤ d ^ n` for some `d ≥ 1`. -/
theorem exists_codim_le_pow_of_isPI {F U : Type*} [Field F] [Ring U] [Algebra F U]
    [Algebra.IsPI F U] :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ n : ℕ, (NonUnitalAlgebra.codim F U n : ℝ) ≤ d ^ n :=
  NonUnitalAlgebra.exists_codim_le_pow_of_isPI NonUnitalAlgebra.isPI_of_algebra_isPI

end Algebra

namespace NonUnitalAlgebra

section RegevWitnesses

private lemma pow_le_factorial_shift (C : ℕ) : ∀ m : ℕ, (2 * C) ^ m ≤ (2 * C + m).factorial
  | 0 => Nat.factorial_pos (2 * C)
  | m + 1 => by
    calc
      (2 * C) ^ (m + 1) = (2 * C) ^ m * (2 * C) := pow_succ _ _
      _ ≤ (2 * C + m).factorial * (2 * C + m + 1) :=
        Nat.mul_le_mul (pow_le_factorial_shift C m) (by omega)
      _ = (2 * C + (m + 1)).factorial := by
        rw [← add_assoc, Nat.factorial_succ, mul_comm]

/-- Explicit exponential codimension bound `codim ℚ (Matrix (Fin 2) (Fin 2) ℚ) n ≤ 9 ^ n`
from the degree-four standard identity `S_4 = 0`. -/
theorem codim_matrix_fin_two_rat_le (n : ℕ) :
    codim ℚ (Matrix (Fin 2) (Fin 2) ℚ) n ≤ 9 ^ n := by
  have hd : 0 < (4 : ℕ) := by decide
  let s4 : NonUnitalFreeAlgebra ℚ (Fin 4) :=
    ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) • NonUnitalFreeAlgebra.permMonomial hd σ
  have hs4_mem : s4 ∈ NonUnitalFreeAlgebra.multilinearSubmodule ℚ 4 :=
    Submodule.sum_mem _ fun σ _ ↦
      Submodule.smul_mem _ _ (NonUnitalFreeAlgebra.permMonomial_mem_multilinearSubmodule hd σ)
  have hs4_monic : s4.coeff (NonUnitalFreeAlgebra.permWord hd 1) = 1 := by
    simp [s4]
  have hs4_sat : SatisfiesPoly ℚ (Matrix (Fin 2) (Fin 2) ℚ) s4 := fun v ↦ by
    have hst := Matrix.standardIdentity_four_fin_two v
    rw [Algebra.standardIdentity_def] at hst
    simp only [s4, map_sum, map_smul, NonUnitalFreeAlgebra.eval_permMonomial,
      NonUnitalFreeAlgebra.permWord_def, FreeSemigroup.lift_ofFin_eq_prod]
    convert hst using 2 with σ
  simpa using codim_le_pow_of_satisfiesPoly_multilinear hd hs4_mem hs4_monic hs4_sat n

/-- Positive `[Nontrivial]` witness for Regev's theorem: `Matrix (Fin 2) (Fin 2) ℚ` has
exponentially bounded ordinary codimensions over `ℚ`. -/
theorem exists_codim_le_pow_matrix_fin_two_rat :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ n : ℕ, (codim ℚ (Matrix (Fin 2) (Fin 2) ℚ) n : ℝ) ≤ d ^ n :=
  ⟨9, by norm_num, fun n ↦ by exact_mod_cast codim_matrix_fin_two_rat_le n⟩

/-- Negative `[Nontrivial]` witness for Regev's theorem: the non-PI free algebra
`NonUnitalFreeAlgebra ℚ ℕ` has superexponential codimensions `codim ℚ _ n = n!`, violating
`codim ≤ C ^ n` for every `C : ℕ` (and every `d : ℝ`). -/
theorem not_exists_codim_le_pow_nonUnitalFreeAlgebra_rat :
    ¬ ∃ d : ℝ, ∀ n : ℕ, (codim ℚ (NonUnitalFreeAlgebra ℚ ℕ) n : ℝ) ≤ d ^ n := by
  rintro ⟨d, hd⟩
  obtain ⟨C, hCd⟩ := exists_nat_gt |d|
  have hC1 : 1 ≤ C := by
    by_contra h0
    have hC0 : C = 0 := by omega
    subst hC0
    simp only [Nat.cast_zero] at hCd
    linarith [abs_nonneg d]
  let m : ℕ := C ^ (2 * C) + 1
  let n : ℕ := 2 * C + m
  have hn_pos : 0 < n := by omega
  have hpow_fac : (2 * C) ^ m ≤ n.factorial := pow_le_factorial_shift C m
  have h2m : C ^ (2 * C) < 2 ^ m :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.lt_two_pow_self).le
  have hC_lt_fac : C ^ n < n.factorial := by
    calc
      C ^ n = C ^ (2 * C) * C ^ m := by dsimp [n]; rw [pow_add]
      _ < 2 ^ m * C ^ m := Nat.mul_lt_mul_of_pos_right h2m (pow_pos hC1 m)
      _ = (2 * C) ^ m := (mul_pow 2 C m).symm
      _ ≤ n.factorial := hpow_fac
  have hle_d := hd n
  rw [codim_nonUnitalFreeAlgebra_eq_factorial ℚ hn_pos] at hle_d
  have hdn : d ^ n ≤ (C : ℝ) ^ n := by
    calc
      d ^ n ≤ |d ^ n| := le_abs_self _
      _ = |d| ^ n := abs_pow d n
      _ ≤ (C : ℝ) ^ n := pow_le_pow_left₀ (abs_nonneg d) hCd.le n
  have hC_real : (n.factorial : ℝ) ≤ (C : ℝ) ^ n := hle_d.trans hdn
  have hC_nat : n.factorial ≤ C ^ n := by exact_mod_cast hC_real
  omega

end RegevWitnesses

end NonUnitalAlgebra

