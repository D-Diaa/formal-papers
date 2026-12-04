module

public import PaperLib.Combinatorics.OrientedMatroid.Chirotope
public import PaperLib.Combinatorics.OrientedMatroid.CovectorAxioms

import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Chirotopes to Signed-Circuit Oriented Matroids

This module constructs the underlying unoriented matroid
`OrientedMatroid.Chirotope.underlyingMatroid` and the signed-circuit oriented matroid
`OrientedMatroid.Chirotope.toSignedMatroid` induced by any rank-`r` Grassmann–Plücker chirotope
`χ : OrientedMatroid.Chirotope E r`, together with sign reorientation
`OrientedMatroid.Chirotope.reorientSigns`.

## Main declarations

- `OrientedMatroid.Chirotope.underlyingMatroid`,
  `OrientedMatroid.Chirotope.underlyingMatroid_def`,
  `OrientedMatroid.Chirotope.underlyingMatroid_ground`,
  `OrientedMatroid.Chirotope.underlyingMatroid_isBase_iff`,
  `OrientedMatroid.Chirotope.instFiniteUnderlyingMatroid`,
  `OrientedMatroid.Chirotope.underlyingMatroid_rank`:
  the underlying rank-`r` unoriented matroid on `E` whose bases are ranges of `χ`-nonzero tuples.
- `OrientedMatroid.Chirotope.IsCircuitSignedSet`,
  `OrientedMatroid.Chirotope.isCircuitSignedSet_def`,
  `OrientedMatroid.Chirotope.IsCocircuitSignedSet`,
  `OrientedMatroid.Chirotope.isCocircuitSignedSet_def`:
  signed-circuit and signed-cocircuit sign-ratio predicates determined by a chirotope `χ`.
- `OrientedMatroid.Chirotope.toSignedMatroid`, `OrientedMatroid.Chirotope.toSignedMatroid_def`,
  `OrientedMatroid.Chirotope.toSignedMatroid_ground`,
  `OrientedMatroid.Chirotope.toSignedMatroid_isCircuit_iff`,
  `OrientedMatroid.Chirotope.toSignedMatroid_toMatroid_eq`,
  `OrientedMatroid.Chirotope.toSignedMatroid_rank`,
  `OrientedMatroid.Chirotope.toSignedMatroid_isCocircuit_iff`:
  the signed-circuit oriented matroid induced by `χ` and its circuit, cocircuit, and underlying
  matroid identifications.
- `OrientedMatroid.Chirotope.reorientSigns`, `OrientedMatroid.Chirotope.reorientSigns_def`,
  `OrientedMatroid.Chirotope.reorientSigns_apply`,
  `OrientedMatroid.Chirotope.reorientSigns_underlyingMatroid_eq`:
  reorientation of a chirotope by a nowhere-zero sign function `ε : E → SignType`.
-/

public section

namespace OrientedMatroid

open PaperLib (CovectorComplex)

section ChirotopeToSignedMatroid

private def toMatroidSignedSet {α : Type*} (S : SignedSet α) : Matroid.SignedSet α :=
  ⟨S.pos, S.neg, S.disjoint⟩

private def ofMatroidSignedSet {α : Type*} (S : Matroid.SignedSet α) : SignedSet α :=
  ⟨S.pos, S.neg, S.disjoint⟩

@[simp] private lemma ofMatroid_toMatroid {α : Type*} (S : SignedSet α) :
    ofMatroidSignedSet (toMatroidSignedSet S) = S := by cases S; rfl

@[simp] private lemma toMatroid_ofMatroid {α : Type*} (S : Matroid.SignedSet α) :
    toMatroidSignedSet (ofMatroidSignedSet S) = S := by cases S; rfl

@[simp] private lemma toMatroidSignedSet_supp {α : Type*} (S : SignedSet α) :
    (toMatroidSignedSet S).supp = S.support := rfl

@[simp] private lemma toMatroidSignedSet_neg {α : Type*} (S : SignedSet α) :
    toMatroidSignedSet (-S) = -toMatroidSignedSet S := rfl

@[simp] private lemma ofMatroidSignedSet_neg {α : Type*} (S : Matroid.SignedSet α) :
    ofMatroidSignedSet (-S) = -ofMatroidSignedSet S := rfl

private lemma toMatroid_ne_and_ne_neg {α : Type*} {A B : SignedSet α} {e : α}
    (hne : A ≠ -B) (heA : e ∈ A.pos) (heB : e ∈ B.neg) :
    toMatroidSignedSet B ≠ toMatroidSignedSet A ∧
      toMatroidSignedSet B ≠ -toMatroidSignedSet A :=
  ⟨fun h ↦ SignedSet.notMem_neg_of_mem_pos heA
    ((by simpa using congrArg ofMatroidSignedSet h : B = A) ▸ heB),
   fun h ↦ hne (neg_eq_iff_eq_neg.mp
     (by simpa [ofMatroidSignedSet_neg] using congrArg ofMatroidSignedSet h : B = -A).symm)⟩

private lemma toMatroidSignedSet_apply_eq_toSignFun {α : Type*} (S : SignedSet α) (e : α) :
    (toMatroidSignedSet S) e = (S.toSignFun e : ℤ) := by
  by_cases hp : e ∈ S.pos
  · rw [Matroid.SignedSet.apply_of_mem_pos (X := toMatroidSignedSet S) hp,
      S.toSignFun_apply_of_mem_pos hp]; rfl
  · by_cases hn : e ∈ S.neg
    · rw [Matroid.SignedSet.apply_of_mem_neg (X := toMatroidSignedSet S) hn,
        S.toSignFun_apply_of_mem_neg hn]; rfl
    · have hns : e ∉ S.support := fun h ↦ h.elim hp hn
      rw [Matroid.SignedSet.apply_of_notMem_supp (X := toMatroidSignedSet S) hns,
        S.toSignFun_apply_of_notMem_support hns]; rfl

private lemma isOrthogonal_iff_matroid_orthogonal {α : Type*} (X Y : SignedSet α) :
    X.IsOrthogonal Y ↔ (toMatroidSignedSet X).Orthogonal (toMatroidSignedSet Y) := by
  have heq : ∀ A B : SignedSet α, ∀ e, (e ∈ (toMatroidSignedSet A).supp ∩
      (toMatroidSignedSet B).supp ∧ (toMatroidSignedSet A) e = (toMatroidSignedSet B) e) ↔
      e ∈ A.pos ∩ B.pos ∪ A.neg ∩ B.neg := fun A B e ↦ by
    simp only [toMatroidSignedSet_apply_eq_toSignFun, toMatroidSignedSet_supp,
      Set.mem_inter_iff, Set.mem_union, ← A.support_toSignFun, ← B.support_toSignFun,
      CovectorComplex.mem_support, ← A.toSignFun_eq_one_iff, ← B.toSignFun_eq_one_iff,
      ← A.toSignFun_eq_neg_one_iff, ← B.toSignFun_eq_neg_one_iff]
    rcases SignType.trichotomy (A.toSignFun e) with h1 | h1 | h1 <;>
      rcases SignType.trichotomy (B.toSignFun e) with h2 | h2 | h2 <;> simp [h1, h2]
  have heq_opp : ∀ e, (e ∈ (toMatroidSignedSet X).supp ∩ (toMatroidSignedSet Y).supp ∧
      (toMatroidSignedSet X) e = -(toMatroidSignedSet Y) e) ↔
      e ∈ X.pos ∩ Y.neg ∪ X.neg ∩ Y.pos := fun e ↦ by
    simpa [toMatroidSignedSet_neg, Set.union_comm, Matroid.SignedSet.apply_neg] using
      heq X (-Y) e
  rw [Matroid.SignedSet.orthogonal_iff_exists_same_and_opp, exists_congr (heq X Y),
    exists_congr heq_opp]
  refine ⟨fun h ⟨e, hx, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hm : e ∈ X.pos ∩ Y.pos ∪ X.neg ∩ Y.neg ∨ e ∈ X.pos ∩ Y.neg ∪ X.neg ∩ Y.pos := by
      rcases hx with hp | hn <;> rcases hy with hp' | hn'
      exacts [Or.inl (Or.inl ⟨hp, hp'⟩), Or.inr (Or.inl ⟨hp, hn'⟩),
        Or.inr (Or.inr ⟨hn, hp'⟩), Or.inl (Or.inr ⟨hn, hn'⟩)]
    rw [SignedSet.isOrthogonal_def] at h
    exact hm.elim (fun h1 ↦ ⟨⟨e, h1⟩, h.mp ⟨e, h1⟩⟩) (fun h2 ↦ ⟨h.mpr ⟨e, h2⟩, ⟨e, h2⟩⟩)
  · by_cases hne : ((toMatroidSignedSet X).supp ∩ (toMatroidSignedSet Y).supp).Nonempty
    · rw [SignedSet.isOrthogonal_def]; exact iff_of_true (h hne).1 (h hne).2
    · exact SignedSet.isOrthogonal_of_disjoint
        (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))

private lemma signType_mul_self_of_ne_zero {s : SignType} (hs : s ≠ 0) : s * s = 1 := by
  revert s; decide

private lemma signType_cancel_left {a b c : SignType} (ha : a ≠ 0) :
    (a * b) * (a * c) = b * c := by
  rw [show (a * b) * (a * c) = (a * a) * (b * c) by ac_rfl, signType_mul_self_of_ne_zero ha,
    one_mul]

private lemma signType_perm_sign_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : SignType.sign (Equiv.Perm.sign σ : ℤ) ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma prod_mul_prod_update {α : Type*} [Fintype α] [DecidableEq α] {β : Type*}
    (ε : β → SignType) (hε : ∀ b, ε b ≠ 0) (z : α → β) (j : α) (w : β) :
    (∏ i : α, ε (z i)) * (∏ i : α, ε (Function.update z j w i)) = ε (z j) * ε w := by
  have hupd : ∏ i ∈ Finset.univ.erase j, ε (Function.update z j w i) =
      ∏ i ∈ Finset.univ.erase j, ε (z i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self, hupd,
    show (∏ i ∈ Finset.univ.erase j, ε (z i)) * ε (z j) *
        ((∏ i ∈ Finset.univ.erase j, ε (z i)) * ε w) =
      (∏ i ∈ Finset.univ.erase j, ε (z i) * ε (z i)) * (ε (z j) * ε w) by
        rw [Finset.prod_mul_distrib]; ac_rfl,
    Finset.prod_congr rfl fun i _ ↦ signType_mul_self_of_ne_zero (hε (z i)),
    Finset.prod_const_one, one_mul]

private lemma injective_update_of_notMem_range {α β : Type*} [DecidableEq α]
    {x : α → β} (hx : Function.Injective x) (i : α) {b : β} (hb : b ∉ Set.range x) :
    Function.Injective (Function.update x i b) := fun p q hpq ↦ by
  by_cases hpi : p = i <;> by_cases hqi : q = i
  · exact hpi.trans hqi.symm
  · subst hpi; simp only [Function.update_self, Function.update_of_ne hqi] at hpq
    exact (hb ⟨q, hpq.symm⟩).elim
  · subst hqi; simp only [Function.update_of_ne hpi, Function.update_self] at hpq
    exact (hb ⟨p, hpq⟩).elim
  · rw [Function.update_of_ne hpi, Function.update_of_ne hqi] at hpq; exact hx hpq

private lemma notMem_range_of_update_injective {α β : Type*} [DecidableEq α]
    {x : α → β} {i : α} {b : β} (hinj : Function.Injective (Function.update x i b))
    (hbi : b ≠ x i) : b ∉ Set.range x := by
  rintro ⟨m, hm⟩; by_cases hmi : m = i
  · exact hbi (hm.symm.trans (congrArg x hmi))
  · exact hmi (hinj (by simp [Function.update_of_ne hmi, hm]))

private lemma range_update_of_injective {α β : Type*} [DecidableEq α]
    {x : α → β} (hx : Function.Injective x) (i : α) (b : β) :
    Set.range (Function.update x i b) = insert b (Set.range x \ {x i}) := by
  ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩; by_cases hji : j = i
    · exact Or.inl (hji ▸ Function.update_self j b x)
    · exact Or.inr ⟨⟨j, (Function.update_of_ne hji b x).symm⟩,
        fun h ↦ hji (hx (by rw [← h, Function.update_of_ne hji]))⟩
  · rintro (hy | ⟨⟨j, rfl⟩, hj⟩)
    · exact ⟨i, (Function.update_self i b x).trans hy.symm⟩
    · exact ⟨j, Function.update_of_ne (fun h ↦ hj (congrArg x h)) b x⟩

private lemma exists_perm_eq_comp_of_range_eq {E : Type*} {r : ℕ} {x y : Fin r → E}
    (hx : Function.Injective x) (hy : Function.Injective y) (hrange : Set.range x = Set.range y) :
    ∃ σ : Equiv.Perm (Fin r), y = x ∘ σ := by
  let eqSet : Set.range y ≃ Set.range x :=
    ⟨fun a ↦ ⟨a.1, hrange.symm ▸ a.2⟩, fun a ↦ ⟨a.1, hrange ▸ a.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σ := (Equiv.ofInjective y hy).trans (eqSet.trans (Equiv.ofInjective x hx).symm)
  exact ⟨σ, funext fun i ↦ (congrArg Subtype.val (by simp [σ, eqSet] :
    (Equiv.ofInjective x hx) (σ i) = ⟨y i, hrange.symm ▸ Set.mem_range_self i⟩)).symm⟩

private lemma isBase_insert_sdiff_of_isCircuit {α : Type*} {M : Matroid α} {B S : Set α}
    {f a : α} (hB : M.IsBase B) (hS : M.IsCircuit S) (hSsub : S ⊆ insert f B)
    (haS : a ∈ S) (haB : a ∈ B) : M.IsBase (insert f (B \ {a})) := by
  have hfE : f ∈ M.E := hS.subset_ground (by_contra fun hf ↦
    hS.not_indep (hB.indep.subset ((Set.subset_insert_iff_of_notMem hf).mp hSsub)))
  have hfB : f ∉ B := fun h ↦
    hS.not_indep (hB.indep.subset (hSsub.trans (Set.insert_eq_of_mem h).subset))
  have hind : M.Indep (insert f (B \ {a})) := by
    rw [Matroid.indep_iff_not_dep,
      and_iff_left (Set.insert_subset hfE (Set.sdiff_subset.trans hB.subset_ground))]
    intro hdep; obtain ⟨S', hS'sub, hS'⟩ := hdep.exists_isCircuit_subset
    have hEq := (hS.eq_fundCircuit_of_subset hB.indep hSsub).trans (hS'.eq_fundCircuit_of_subset
      hB.indep (hS'sub.trans (Set.insert_subset_insert Set.sdiff_subset))).symm
    exact (hS'sub (hEq ▸ haS)).elim (fun h ↦ hfB (h ▸ haB)) (fun h ↦ h.2 rfl)
  refine Matroid.isBase_iff_indep_closure_eq.mpr ⟨hind, Set.Subset.antisymm
    (M.closure_subset_ground _) (hB.closure_eq ▸ M.closure_subset_closure_of_subset_closure
      fun x hxB ↦ ?_)⟩
  by_cases hxa : x = a
  · subst hxa; exact M.closure_subset_closure (show S \ {x} ⊆ insert f (B \ {x}) from fun y hy ↦
      (hSsub hy.1).elim (fun h ↦ h ▸ Set.mem_insert _ _) fun h ↦ Set.mem_insert_of_mem _ ⟨h, hy.2⟩)
      (hS.mem_closure_sdiff_singleton_of_mem haS)
  · exact M.subset_closure _ (Set.insert_subset hfE (Set.sdiff_subset.trans hB.subset_ground))
      (Set.mem_insert_of_mem _ ⟨hxB, hxa⟩)

private def permTwo {r : ℕ} (_hr : 2 ≤ r) {i j : Fin r} (_hij : i ≠ j) : Equiv.Perm (Fin r) :=
  Equiv.swap ⟨0, by omega⟩ i * Equiv.swap ⟨1, by omega⟩ ((Equiv.swap ⟨0, by omega⟩ i) j)

private lemma permTwo_zero {r : ℕ} (hr : 2 ≤ r) {i j : Fin r} (hij : i ≠ j) :
    permTwo hr hij ⟨0, by omega⟩ = i := by
  dsimp [permTwo]
  have h1 : (⟨1, by omega⟩ : Fin r) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have h2 : Equiv.swap (⟨0, by omega⟩ : Fin r) i j ≠ ⟨0, by omega⟩ := fun h ↦ hij <| by
    have := congrArg (Equiv.swap (⟨0, by omega⟩ : Fin r) i) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this; exact this.symm
  rw [Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm, Equiv.swap_apply_left]

private lemma permTwo_one {r : ℕ} (hr : 2 ≤ r) {i j : Fin r} (hij : i ≠ j) :
    permTwo hr hij ⟨1, by omega⟩ = j := by dsimp [permTwo]; simp

private lemma prependTwo_comp_swap01 {α : Type*} {r : ℕ} (hr : 2 ≤ r) (u v : α)
    (γ : Fin (r - 2) → α) :
    prependTwo v u γ ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ = prependTwo u v γ := by
  ext ⟨p, hp⟩
  rcases (by omega : p = 0 ∨ p = 1 ∨ 2 ≤ p) with rfl | rfl | hp2
  · simp [prependTwo_zero hr, prependTwo_one hr]
  · simp [prependTwo_zero hr, prependTwo_one hr]
  · rw [Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
    have hfin : (⟨p, hp⟩ : Fin r) = ⟨(p - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin, prependTwo_add_two hr _ _ _ ⟨p - 2, by omega⟩,
      prependTwo_add_two hr _ _ _ ⟨p - 2, by omega⟩]

private lemma mem_range_prependTwo_permTwo_iff {E : Type*} {r : ℕ} (hr : 2 ≤ r)
    {x : Fin r → E} {i l : Fin r} (hli : l ≠ i) (a b z : E) :
    z ∈ Set.range (prependTwo (r := r) a b fun m : Fin (r - 2) ↦
        x (permTwo hr hli.symm ⟨m.val + 2, by have := m.isLt; omega⟩)) ↔
      z = a ∨ z = b ∨ ∃ m : Fin r, m ≠ i ∧ m ≠ l ∧ x m = z := by
  let σ := permTwo hr hli.symm; constructor
  · rintro ⟨⟨qv, hqv⟩, rfl⟩; by_cases hq0 : qv = 0
    · left; rw [show (⟨qv, hqv⟩ : Fin r) = ⟨0, by omega⟩ from Fin.ext hq0, prependTwo_zero hr]
    · by_cases hq1 : qv = 1
      · right; left
        rw [show (⟨qv, hqv⟩ : Fin r) = ⟨1, by omega⟩ from Fin.ext hq1, prependTwo_one hr]
      · right; right; refine ⟨σ ⟨(qv - 2) + 2, by omega⟩, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
        · have := σ.injective (h.trans (permTwo_zero hr hli.symm).symm)
          simp [Fin.ext_iff] at this
        · have := σ.injective (h.trans (permTwo_one hr hli.symm).symm)
          simp [Fin.ext_iff] at this
        · have hfin : (⟨(qv - 2) + 2, by omega⟩ : Fin r) = ⟨qv, hqv⟩ :=
            Fin.ext (by dsimp; omega)
          rw [← hfin, prependTwo_add_two hr _ _ _ ⟨qv - 2, by omega⟩]
  · rintro (rfl | rfl | ⟨m, hmi, hml, rfl⟩)
    · exact ⟨⟨0, by omega⟩, prependTwo_zero hr _ _ _⟩
    · exact ⟨⟨1, by omega⟩, prependTwo_one hr _ _ _⟩
    · let q := σ.symm m
      have hσq : σ q = m := σ.apply_symm_apply m
      have hq0 : q.val ≠ 0 := fun h ↦ hmi <| by
        rw [← hσq, show q = ⟨0, by omega⟩ from Fin.ext h, permTwo_zero hr hli.symm]
      have hq1 : q.val ≠ 1 := fun h ↦ hml <| by
        rw [← hσq, show q = ⟨1, by omega⟩ from Fin.ext h, permTwo_one hr hli.symm]
      have hfin : (⟨(q.val - 2) + 2, by omega⟩ : Fin r) = q := Fin.ext (by dsimp; omega)
      exact ⟨⟨(q.val - 2) + 2, by omega⟩, by
        rw [prependTwo_add_two hr _ _ _ ⟨q.val - 2, by omega⟩, hfin, hσq]⟩

private lemma update_prependTwo_zero {α : Type*} {r : ℕ} (hr : 2 ≤ r) (a b c : α)
    (γ : Fin (r - 2) → α) :
    Function.update (prependTwo a b γ) ⟨0, by omega⟩ c = prependTwo c b γ := by
  ext ⟨p, hp⟩; by_cases hp0 : p = 0
  · subst hp0; rw [Function.update_self, prependTwo_zero hr]
  · rw [Function.update_of_ne (by simp [Fin.ext_iff, hp0]), prependTwo_def, prependTwo_def]
    simp [hp0]

private lemma update_prependTwo_one {α : Type*} {r : ℕ} (hr : 2 ≤ r) (a b c : α)
    (γ : Fin (r - 2) → α) :
    Function.update (prependTwo a b γ) ⟨1, by omega⟩ c = prependTwo a c γ := by
  ext ⟨p, hp⟩
  rcases (by omega : p = 0 ∨ p = 1 ∨ 2 ≤ p) with rfl | rfl | hp2
  · rw [Function.update_of_ne (by simp [Fin.ext_iff]), prependTwo_zero hr, prependTwo_zero hr]
  · rw [Function.update_self, prependTwo_one hr]
  · have hfin : (⟨p, hp⟩ : Fin r) = ⟨(p - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega), hfin,
      prependTwo_add_two hr _ _ _ ⟨p - 2, by omega⟩,
      prependTwo_add_two hr _ _ _ ⟨p - 2, by omega⟩]

private lemma grassmannPlucker_of_exchange {E : Type*} {r : ℕ} (χ_fun : (Fin r → E) → SignType)
    (halt : ∀ (σ : Equiv.Perm (Fin r)) (x : Fin r → E),
      χ_fun (x ∘ σ) = SignType.sign (Equiv.Perm.sign σ : ℤ) * χ_fun x)
    (huni : ∀ x, ¬ Function.Injective x → χ_fun x = 0)
    (hex : ∀ (x y : Fin r → E) (i₀ : Fin r), χ_fun x * χ_fun y ≠ 0 → ∃ k : Fin r,
      0 < χ_fun x * χ_fun y *
        χ_fun (Function.update x i₀ (y k)) * χ_fun (Function.update y k (x i₀)))
    (hr : 2 ≤ r) (a b c d : E) (γ : Fin (r - 2) → E)
    (h1 : 0 ≤ χ_fun (prependTwo a d γ) * χ_fun (prependTwo b c γ))
    (h2 : 0 ≤ χ_fun (prependTwo c d γ) * χ_fun (prependTwo a b γ)) :
    0 ≤ χ_fun (prependTwo a c γ) * χ_fun (prependTwo b d γ) := by
  by_contra hlt
  have hne0 : χ_fun (prependTwo a c γ) * χ_fun (prependTwo b d γ) ≠ 0 :=
    fun h0 ↦ hlt (by rw [h0])
  obtain ⟨⟨kv, hkv⟩, hk⟩ := hex (prependTwo a c γ) (prependTwo b d γ) ⟨0, by omega⟩ hne0
  have hswap : ∀ u v : E, χ_fun (prependTwo u v γ) = -χ_fun (prependTwo v u γ) := fun u v ↦ by
    have h := halt (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) (prependTwo v u γ)
    rw [prependTwo_comp_swap01 hr u v γ, Equiv.Perm.sign_swap (by simp [Fin.ext_iff] :
      (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩)] at h; simpa using h
  have hneg : χ_fun (prependTwo a c γ) * χ_fun (prependTwo b d γ) = -1 :=
    (by decide : ∀ s : SignType, ¬ (0 ≤ s) → s = -1) _ hlt
  have hcontra : ∀ s : SignType, 0 ≤ s → ¬ (0 < -1 * s) := by decide
  by_cases hk0 : kv = 0
  · subst hk0
    rw [prependTwo_zero hr, prependTwo_zero hr, update_prependTwo_zero hr,
      update_prependTwo_zero hr, mul_assoc, hneg] at hk
    exact hcontra _ (by simpa [mul_comm] using h1) hk
  · by_cases hk1 : kv = 1
    · subst hk1
      rw [prependTwo_one hr, prependTwo_zero hr, update_prependTwo_zero hr,
        update_prependTwo_one hr, hswap d c, hswap b a] at hk
      have hk' : 0 < (χ_fun (prependTwo a c γ) * χ_fun (prependTwo b d γ)) *
          (χ_fun (prependTwo c d γ) * χ_fun (prependTwo a b γ)) := by
        simpa [neg_mul_neg, mul_assoc] using hk
      rw [hneg] at hk'; exact hcontra _ h2 hk'
    · have h0ne : (⟨0, by omega⟩ : Fin r) ≠ ⟨kv, hkv⟩ :=
        fun h ↦ hk0 (Fin.ext_iff.mp h).symm
      have hrep : ¬ Function.Injective (Function.update (prependTwo a c γ) ⟨0, by omega⟩
          (prependTwo b d γ ⟨kv, hkv⟩)) := fun hinj ↦ h0ne (hinj (by
        have hfin : (⟨kv, hkv⟩ : Fin r) = ⟨(kv - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hL : Function.update (prependTwo a c γ) ⟨0, by omega⟩
            (prependTwo b d γ ⟨kv, hkv⟩) ⟨0, by omega⟩ = γ ⟨kv - 2, by omega⟩ := by
          rw [Function.update_self, hfin]; exact prependTwo_add_two hr _ _ _ ⟨kv - 2, by omega⟩
        have hR : Function.update (prependTwo a c γ) ⟨0, by omega⟩
            (prependTwo b d γ ⟨kv, hkv⟩) ⟨kv, hkv⟩ = γ ⟨kv - 2, by omega⟩ := by
          rw [Function.update_of_ne h0ne.symm, hfin]
          exact prependTwo_add_two hr _ _ _ ⟨kv - 2, by omega⟩
        exact hL.trans hR.symm))
      rw [huni _ hrep, mul_zero, zero_mul] at hk; exact (lt_irrefl 0) hk

namespace Chirotope

section ToSignedMatroid

variable {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}

private lemma injective_of_ne_zero (χ : Chirotope E r) {x : Fin r → E} (hx : χ x ≠ 0) :
    Function.Injective x := fun i j h ↦ by
  by_contra hij; exact hx (χ.toFun_eq_zero_of_not_injective fun hinj ↦ hij (hinj h))

private lemma swap_prependTwo (χ : Chirotope E r) (hr : 2 ≤ r) (a b : E) (γ : Fin (r - 2) → E) :
    χ (prependTwo b a γ) = -χ (prependTwo a b γ) := by
  have h := χ.apply_comp_swap (by simp [Fin.ext_iff] :
    (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩) (prependTwo a b γ)
  rwa [prependTwo_comp_swap01 hr b a γ] at h

private lemma chirotope_basis_exchange (χ : Chirotope E r) :
    ∀ X Y, (∃ x : Fin r → E, χ x ≠ 0 ∧ Set.range x = X) →
      (∃ y : Fin r → E, χ y ≠ 0 ∧ Set.range y = Y) → ∀ a ∈ X \ Y,
      ∃ b ∈ Y \ X, ∃ z : Fin r → E, χ z ≠ 0 ∧ Set.range z = insert b (X \ {a}) := by
  intro X Y ⟨x, hx, hX⟩ ⟨y, hy, hY⟩ a ha
  subst hX hY; obtain ⟨i₀, rfl⟩ := ha.1; obtain ⟨k, hxk, _⟩ := χ.hasBasisExchange hx hy i₀
  have hyk_not : y k ∉ Set.range x :=
    notMem_range_of_update_injective (χ.injective_of_ne_zero hxk) fun h ↦
      ha.2 (h ▸ Set.mem_range_self k)
  exact ⟨y k, ⟨Set.mem_range_self k, hyk_not⟩, Function.update x i₀ (y k), hxk,
    range_update_of_injective (χ.injective_of_ne_zero hx) i₀ (y k)⟩

/-- The underlying unoriented matroid `χ.underlyingMatroid : Matroid E` of a rank-`r` chirotope
`χ`, whose bases are the sets `Set.range x` with `χ x ≠ 0`. -/
def underlyingMatroid (χ : Chirotope E r) : Matroid E :=
  Matroid.ofIsBaseOfFinite Set.finite_univ
    (fun B ↦ ∃ x : Fin r → E, χ x ≠ 0 ∧ Set.range x = B)
    (let ⟨x, hx⟩ := χ.not_all_zero; ⟨Set.range x, x, hx, rfl⟩)
    χ.chirotope_basis_exchange (fun _ _ ↦ Set.subset_univ _)

/-- Definitional unfolding of `OrientedMatroid.Chirotope.underlyingMatroid`. -/
theorem underlyingMatroid_def (χ : Chirotope E r) : χ.underlyingMatroid.E = Set.univ ∧
    ∀ B, χ.underlyingMatroid.IsBase B ↔ ∃ x : Fin r → E, χ x ≠ 0 ∧ Set.range x = B := by
  rw [underlyingMatroid]
  refine ⟨Matroid.ofIsBaseOfFinite_E _ _ _ _ _, fun B ↦ Iff.of_eq (congrFun
    (Matroid.ofIsBaseOfFinite_isBase Set.finite_univ _ _ χ.chirotope_basis_exchange
      (fun _ _ ↦ Set.subset_univ _)) B)⟩

/-- Ground set of `OrientedMatroid.Chirotope.underlyingMatroid`. -/
@[simp, grind =]
theorem underlyingMatroid_ground (χ : Chirotope E r) : χ.underlyingMatroid.E = Set.univ :=
  (χ.underlyingMatroid_def).1

/-- Bases of `χ.underlyingMatroid` are the ranges of `χ`-nonzero `r`-tuples. -/
@[simp, grind =]
theorem underlyingMatroid_isBase_iff (χ : Chirotope E r) (B : Set E) :
    χ.underlyingMatroid.IsBase B ↔ ∃ x : Fin r → E, χ x ≠ 0 ∧ Set.range x = B :=
  (χ.underlyingMatroid_def).2 B

/-- Finiteness instance for `χ.underlyingMatroid`. -/
instance instFiniteUnderlyingMatroid (χ : Chirotope E r) : χ.underlyingMatroid.Finite :=
  ⟨χ.underlyingMatroid_ground ▸ Set.finite_univ⟩

/-- The rank of `χ.underlyingMatroid` equals `r`. -/
@[simp, grind =]
theorem underlyingMatroid_rank (χ : Chirotope E r) : χ.underlyingMatroid.rank = r := by
  obtain ⟨x, hx⟩ := χ.not_all_zero
  have hB : χ.underlyingMatroid.IsBase (Set.range x) :=
    (χ.underlyingMatroid_isBase_iff _).mpr ⟨x, hx, rfl⟩
  rw [← hB.ncard_eq_rank, ← Set.image_univ,
    Set.ncard_image_of_injective _ (χ.injective_of_ne_zero hx), Set.ncard_univ, Nat.card_fin]

private lemma ne_zero_of_isBase_range (χ : Chirotope E r) {y : Fin r → E}
    (hB : χ.underlyingMatroid.IsBase (Set.range y)) (hy : Function.Injective y) : χ y ≠ 0 := by
  obtain ⟨x, hx, hrange⟩ := (χ.underlyingMatroid_isBase_iff _).mp hB
  obtain ⟨σ, rfl⟩ := exists_perm_eq_comp_of_range_eq (χ.injective_of_ne_zero hx) hy hrange
  rw [χ.alternating σ x]; exact mul_ne_zero (signType_perm_sign_ne_zero σ) hx

private lemma mul_update_comp_perm (χ : Chirotope E r) (x : Fin r → E) (σ : Equiv.Perm (Fin r))
    (i : Fin r) (f : E) :
    χ (x ∘ σ) * χ (Function.update (x ∘ σ) i f) = χ x * χ (Function.update x (σ i) f) := by
  have hupd : Function.update (x ∘ σ) i f = Function.update x (σ i) f ∘ σ :=
    funext fun j ↦ by by_cases hji : j = i <;> simp [hji, Function.update_of_ne]
  rw [hupd, χ.alternating σ x, χ.alternating σ (Function.update x (σ i) f),
    signType_cancel_left (signType_perm_sign_ne_zero σ)]

private lemma signType_eq_of_gp (P Q : SignType) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h1 : 0 ≤ -P → 0 ≤ -Q) (h2 : 0 ≤ -Q → 0 ≤ -P) : P = Q := by revert P Q; decide

private lemma permTwo_comp_eq {α : Type*} {r : ℕ} (hr : 2 ≤ r) {i l : Fin r} (hli : l ≠ i)
    (y : Fin r → α) : y ∘ permTwo hr hli.symm =
      prependTwo (y i) (y l) (fun m ↦ y (permTwo hr hli.symm ⟨m.val + 2, by omega⟩)) := by
  funext ⟨p, hp⟩; by_cases h0 : p = 0 <;> [subst h0; by_cases h1 : p = 1]
  · rw [Function.comp_apply, permTwo_zero hr hli.symm, prependTwo_zero hr]
  · subst h1; rw [Function.comp_apply, permTwo_one hr hli.symm, prependTwo_one hr]
  · have h2 : (⟨p, hp⟩ : Fin r) = ⟨(p - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [Function.comp_apply, h2, prependTwo_add_two hr _ _ _ ⟨p - 2, by omega⟩]

private lemma mul_perm_sq_cancel {χ : Chirotope E r} (σ : Equiv.Perm (Fin r)) (u v : Fin r → E)
    {u' v' : Fin r → E} (hu : u ∘ σ = u') (hv : v ∘ σ = v') : χ u * χ v = χ u' * χ v' := by
  rw [← hu, ← hv, χ.alternating σ u, χ.alternating σ v,
    signType_cancel_left (signType_perm_sign_ne_zero σ)]

private lemma sign_prod_eq_of_gp_step (χ : Chirotope E r) {x : Fin r → E} {i l : Fin r}
    (hli : l ≠ i) {v f : E} (hx : χ x ≠ 0) (hx' : χ (Function.update x l v) ≠ 0)
    (hxif : χ (Function.update x i f) ≠ 0)
    (hx'if : χ (Function.update (Function.update x l v) i f) ≠ 0)
    (hzero : ∀ hr : 2 ≤ r,
      let γ : Fin (r - 2) → E := fun m ↦ x (permTwo hr hli.symm ⟨m.val + 2, by omega⟩)
      χ (prependTwo (x i) f γ) = 0 ∨ χ (prependTwo (x l) v γ) = 0) :
    χ x * χ (Function.update x i f) =
      χ (Function.update x l v) * χ (Function.update (Function.update x l v) i f) := by
  have hr : 2 ≤ r := by_contra fun h ↦ hli (Fin.ext (by have := i.isLt; have := l.isLt; omega))
  let σ := permTwo hr hli.symm
  let γ : Fin (r - 2) → E := fun m ↦ x (σ ⟨m.val + 2, by omega⟩)
  have hne_i : ∀ m : Fin (r - 2), σ ⟨m.val + 2, by omega⟩ ≠ i := fun m h ↦ by
    have := σ.injective (h.trans (permTwo_zero hr hli.symm).symm); simp [Fin.ext_iff] at this
  have hne_l : ∀ m : Fin (r - 2), σ ⟨m.val + 2, by omega⟩ ≠ l := fun m h ↦ by
    have := σ.injective (h.trans (permTwo_one hr hli.symm).symm); simp [Fin.ext_iff] at this
  let x' := Function.update x l v
  have hx_c : x ∘ σ = prependTwo (x i) (x l) γ := permTwo_comp_eq hr hli x
  have hxi_c : Function.update x i f ∘ σ = prependTwo f (x l) γ := by
    rw [permTwo_comp_eq hr hli _, Function.update_self, Function.update_of_ne hli]
    congr 1; funext m; exact Function.update_of_ne (hne_i m) f x
  have hx'_c : x' ∘ σ = prependTwo (x i) v γ := by
    dsimp only [x']; rw [permTwo_comp_eq hr hli _, Function.update_of_ne hli.symm,
      Function.update_self]; congr 1; funext m; exact Function.update_of_ne (hne_l m) v x
  have hx'i_c : Function.update x' i f ∘ σ = prependTwo f v γ := by
    dsimp only [x']; rw [permTwo_comp_eq hr hli _, Function.update_self,
      Function.update_of_ne hli, Function.update_self]
    congr 1; funext m; rw [Function.update_of_ne (hne_i m), Function.update_of_ne (hne_l m)]
  rw [mul_perm_sq_cancel σ x _ hx_c hxi_c, mul_perm_sq_cancel σ x' _ hx'_c hx'i_c]
  have hnz : ∀ {u z}, u ∘ σ = z → χ u ≠ 0 → χ z ≠ 0 := fun h hu ↦ by
    rw [← h, χ.alternating σ]; exact mul_ne_zero (signType_perm_sign_ne_zero σ) hu
  have hax := hnz hx_c hx; have hav := hnz hx'_c hx'
  have hfx := hnz hxi_c hxif; have hfv := hnz hx'i_c hx'if
  have hgp_step : ∀ u₁ u₂ : E, (χ (prependTwo (x i) f γ) = 0 ∨ χ (prependTwo u₁ u₂ γ) = 0) →
      0 ≤ -(χ (prependTwo (x i) u₁ γ) * χ (prependTwo f u₂ γ)) →
      0 ≤ -(χ (prependTwo (x i) u₂ γ) * χ (prependTwo f u₁ γ)) := fun u₁ u₂ hz h ↦ by
    have hgp := χ.grassmannPlucker hr (x i) u₁ u₂ f γ
    rcases hz with h0 | h0 <;> [rw [h0, zero_mul] at hgp; rw [h0, mul_zero] at hgp] <;>
      · rw [χ.swap_prependTwo hr f u₂ γ, neg_mul, χ.swap_prependTwo hr f u₁ γ, mul_neg] at hgp
        simpa [mul_comm] using hgp le_rfl (by simpa [mul_comm] using h)
  have hPQ := signType_eq_of_gp _ _ (mul_ne_zero hax hfv) (mul_ne_zero hav hfx)
    (hgp_step (x l) v (hzero hr)) (hgp_step v (x l) ((hzero hr).imp id fun h ↦ by
      rw [χ.swap_prependTwo hr (x l) v γ, show χ (prependTwo (x l) v γ) = 0 from h, neg_zero]))
  rw [show χ (prependTwo (x i) (x l) γ) * χ (prependTwo f (x l) γ) =
      (χ (prependTwo (x i) (x l) γ) * χ (prependTwo f v γ)) *
        (χ (prependTwo f v γ) * χ (prependTwo f (x l) γ)) by
      rw [mul_assoc, ← mul_assoc (χ (prependTwo f v γ)), signType_mul_self_of_ne_zero hfv, one_mul],
    hPQ, mul_assoc (χ (prependTwo (x i) v γ)),
    show χ (prependTwo f (x l) γ) * (χ (prependTwo f v γ) * χ (prependTwo f (x l) γ)) =
      χ (prependTwo f v γ) * (χ (prependTwo f (x l) γ) * χ (prependTwo f (x l) γ)) by ac_rfl,
    signType_mul_self_of_ne_zero hfx, mul_one]

private lemma same_anchor_sign_eq (χ : Chirotope E r) (P : (Fin r → E) → Fin r → Prop)
    (a f : E) (hP_step : ∀ (x y : Fin r → E) (i j : Fin r), χ x ≠ 0 → χ y ≠ 0 →
      P x i → P y j → x i = a → y j = a → ∀ l : Fin r, x l ∈ Set.range x \ Set.range y →
      ∃ hli : l ≠ i, ∃ k : Fin r, χ (Function.update x l (y k)) ≠ 0 ∧
        P (Function.update x l (y k)) i ∧ Function.update x l (y k) i = a ∧
        y k ∉ Set.range x ∧ χ (Function.update x i f) ≠ 0 ∧
        χ (Function.update (Function.update x l (y k)) i f) ≠ 0 ∧
        (∀ hr : 2 ≤ r,
          let γ : Fin (r - 2) → E :=
            fun m ↦ x (permTwo hr hli.symm ⟨m.val + 2, by have := m.isLt; omega⟩)
          χ (prependTwo a f γ) = 0 ∨ χ (prependTwo (x l) (y k) γ) = 0)) :
    ∀ n : ℕ, ∀ (x y : Fin r → E) (i j : Fin r), χ x ≠ 0 → χ y ≠ 0 → P x i → P y j →
      x i = a → y j = a → (Set.range x \ Set.range y).ncard = n →
      χ x * χ (Function.update x i f) = χ y * χ (Function.update y j f) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y i j hx hy hPx hPy hxi hyj hcard
    have hxin := χ.injective_of_ne_zero hx; have hyin := χ.injective_of_ne_zero hy
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hsub : Set.range x ⊆ Set.range y :=
        Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hcard)
      obtain ⟨σ, rfl⟩ := exists_perm_eq_comp_of_range_eq hxin hyin
        (((χ.underlyingMatroid_isBase_iff _).mpr ⟨x, hx, rfl⟩).eq_of_subset_indep
          ((χ.underlyingMatroid_isBase_iff _).mpr ⟨y, hy, rfl⟩).indep hsub)
      rw [χ.mul_update_comp_perm x σ j f, hxin (hxi.trans hyj.symm).symm]
    · obtain ⟨_, hu_sdiff⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hcard ▸ hn_pos)
      obtain ⟨l, rfl⟩ := hu_sdiff.1
      obtain ⟨hli, k, hxk, hPx', hx'i, hvk_not, hxif, hx'if, hzero⟩ :=
        hP_step x y i j hx hy hPx hPy hxi hyj l hu_sdiff
      set x' := Function.update x l (y k)
      have hcard' : (Set.range x' \ Set.range y).ncard < n := by
        refine hcard ▸ Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩) (Set.toFinite _)
        · intro z ⟨hzx', hzy⟩
          rw [range_update_of_injective hxin l (y k)] at hzx'
          rcases hzx' with rfl | ⟨hzx, _⟩
          · exact (hzy (Set.mem_range_self k)).elim
          · exact ⟨hzx, hzy⟩
        · intro hEq
          have hmem : x l ∈ Set.range x' \ Set.range y := hEq ▸ hu_sdiff
          have hmem' := hmem.1
          rw [range_update_of_injective hxin l (y k)] at hmem'
          rcases hmem' with h | h
          · exact hvk_not ⟨l, h⟩
          · exact h.2 rfl
      exact (χ.sign_prod_eq_of_gp_step hli hx hxk hxif hx'if (fun hr ↦ hxi ▸ hzero hr)).trans
        (ih _ hcard' x' y i j hxk hy hPx' hPy hx'i hyj rfl)

private lemma circuit_update_ne_zero (χ : Chirotope E r) {S : Set E}
    (hS : χ.underlyingMatroid.IsCircuit S) {x : Fin r → E} (hx : χ x ≠ 0) {i : Fin r} {f : E}
    (hsub : S ⊆ insert f (Set.range x)) (hxi : x i ∈ S) : χ (Function.update x i f) ≠ 0 := by
  have hxin := χ.injective_of_ne_zero hx
  have hf_not : f ∉ Set.range x := fun he ↦ hS.not_indep (((χ.underlyingMatroid_isBase_iff _).mpr
    ⟨x, hx, rfl⟩).indep.subset fun z hz ↦ (eq_or_ne z f).elim (fun h ↦ h ▸ he)
      fun h ↦ (Set.mem_insert_iff.mp (hsub hz)).resolve_left h)
  have hB' := isBase_insert_sdiff_of_isCircuit ((χ.underlyingMatroid_isBase_iff _).mpr
    ⟨x, hx, rfl⟩) hS hsub hxi ⟨i, rfl⟩
  rw [← range_update_of_injective hxin i f] at hB'
  exact χ.ne_zero_of_isBase_range hB' (injective_update_of_notMem_range hxin i hf_not)

private lemma circuit_sign_indep_of_same_target (χ : Chirotope E r) {S : Set E}
    (hS : χ.underlyingMatroid.IsCircuit S) {e₀ a : E} (_he₀ : e₀ ∈ S) (ha : a ∈ S \ {e₀})
    (x y : Fin r → E) (i j : Fin r) (hx : χ x ≠ 0) (hy : χ y ≠ 0)
    (hxS : S \ {e₀} ⊆ Set.range x) (hyS : S \ {e₀} ⊆ Set.range y) (hxi : x i = a) (hyj : y j = a) :
    χ x * χ (Function.update x i e₀) = χ y * χ (Function.update y j e₀) := by
  refine χ.same_anchor_sign_eq (fun z _ ↦ S \ {e₀} ⊆ Set.range z) a e₀
    (fun u v p _ hu hv huS hvS hup _ l hul ↦ ?_) _ x y i j hx hy hxS hyS hxi hyj rfl
  have hli : l ≠ p := fun h ↦ hul.2 (hvS (h ▸ hup ▸ ha))
  obtain ⟨k, huk, _⟩ := χ.hasBasisExchange hu hv l
  have huin := χ.injective_of_ne_zero hu
  have hv_not_u := notMem_range_of_update_injective (χ.injective_of_ne_zero huk)
    fun h ↦ hul.2 (h ▸ Set.mem_range_self k)
  have hu'S : S \ {e₀} ⊆ Set.range (Function.update u l (v k)) := fun z hz ↦ by
    rw [range_update_of_injective huin l (v k)]
    exact Or.inr ⟨huS hz, fun h ↦ hul.2 (hvS (h ▸ hz))⟩
  have hsub : ∀ z : Fin r → E, S \ {e₀} ⊆ Set.range z → S ⊆ insert e₀ (Set.range z) :=
    fun z hzS w hw ↦ (eq_or_ne w e₀).elim (fun h ↦ h ▸ Set.mem_insert _ _)
      fun h ↦ Set.mem_insert_of_mem _ (hzS ⟨hw, h⟩)
  have hu'p : Function.update u l (v k) p = a := by simp [Function.update_of_ne hli.symm, hup]
  refine ⟨hli, k, huk, hu'S, hu'p, hv_not_u, χ.circuit_update_ne_zero hS hu (hsub u huS)
    (hup ▸ ha.1), χ.circuit_update_ne_zero hS huk (hsub _ hu'S) (hu'p ▸ ha.1), fun hr ↦ Or.inl ?_⟩
  by_contra hnz
  have hB : χ.underlyingMatroid.IsBase _ := (χ.underlyingMatroid_isBase_iff _).mpr ⟨_, hnz, rfl⟩
  refine hS.not_indep (hB.indep.subset fun z hz ↦ (mem_range_prependTwo_permTwo_iff hr (hli := hli)
    (x := u) a e₀ z).mpr ?_)
  by_cases hze₀ : z = e₀
  · exact Or.inr (Or.inl hze₀)
  · obtain ⟨m, hm⟩ := huS ⟨hz, hze₀⟩
    exact if hmp : m = p then Or.inl (hm.symm.trans (hmp ▸ hup))
      else Or.inr (Or.inr ⟨m, hmp, fun hml ↦ hul.2 (hvS (hml ▸ hm ▸ ⟨hz, hze₀⟩)), hm⟩)

/-- Signed-circuit predicate induced by a chirotope `χ : Chirotope E r`. -/
def IsCircuitSignedSet (χ : Chirotope E r) (C : SignedSet E) : Prop :=
  χ.underlyingMatroid.IsCircuit C.support ∧
    ∀ (x : Fin r → E) (i : Fin r) (f : E), χ x ≠ 0 → f ∈ C.support →
      C.support ⊆ insert f (Set.range x) → x i ∈ C.support →
      C.toSignFun (x i) * C.toSignFun f = -(χ x * χ (Function.update x i f))

/-- Definitional unfolding of `OrientedMatroid.Chirotope.IsCircuitSignedSet`. -/
theorem isCircuitSignedSet_def (χ : Chirotope E r) (C : SignedSet E) :
    χ.IsCircuitSignedSet C ↔ χ.underlyingMatroid.IsCircuit C.support ∧
      ∀ (x : Fin r → E) (i : Fin r) (f : E), χ x ≠ 0 → f ∈ C.support →
        C.support ⊆ insert f (Set.range x) → x i ∈ C.support →
        C.toSignFun (x i) * C.toSignFun f = -(χ x * χ (Function.update x i f)) := by
  rw [IsCircuitSignedSet]

private lemma exists_isCircuitSignedSet (χ : Chirotope E r) {S : Set E}
    (hS : χ.underlyingMatroid.IsCircuit S) :
    ∃ C : SignedSet E, χ.IsCircuitSignedSet C ∧ C.support = S := by
  classical
  obtain ⟨f₀, hf₀⟩ := hS.nonempty
  obtain ⟨B₀, hB₀, hB₀_sub⟩ := (hS.sdiff_singleton_indep hf₀).exists_isBase_superset
  obtain ⟨x₀, hx₀, rfl⟩ := (χ.underlyingMatroid_isBase_iff _).mp hB₀
  let s : E → SignType := fun e ↦ if he : e ∈ S then if he0 : e = f₀ then 1
    else -(χ x₀ * χ (Function.update x₀ (Classical.choose (hB₀_sub ⟨he, he0⟩)) f₀)) else 0
  have hs_ne : ∀ e ∈ S, s e ≠ 0 := fun e he ↦ by
    by_cases he0 : e = f₀
    · simp [s, he0, hf₀]
    · have hs_e :
          s e = -(χ x₀ * χ (Function.update x₀ (Classical.choose (hB₀_sub ⟨he, he0⟩)) f₀)) := by
        dsimp only [s]; rw [dite_eq_left he, dite_eq_right he0]
      rw [hs_e]
      exact mt SignType.neg_eq_zero_iff.mp (mul_ne_zero hx₀ (χ.circuit_update_ne_zero hS hx₀
        (fun z hz ↦ (eq_or_ne z f₀).elim (fun h ↦ h ▸ Set.mem_insert _ _) fun h ↦
          Set.mem_insert_of_mem _ (hB₀_sub ⟨hz, h⟩))
        ((Classical.choose_spec (hB₀_sub ⟨he, he0⟩)).symm ▸ he)))
  let C := SignedSet.ofSignFun s
  have hCsupp : C.support = S := by
    dsimp only [C]; rw [SignedSet.ofSignFun_support]
    ext e; simp only [CovectorComplex.mem_support]
    exact ⟨fun h ↦ by_contra fun he ↦ h (by simp [s, he]), hs_ne e⟩
  refine ⟨C, ⟨hCsupp.symm ▸ hS, fun x i f hx hf hsub hxi ↦ ?_⟩, hCsupp⟩
  rw [hCsupp] at hf hsub hxi; dsimp only [C]; rw [SignedSet.toSignFun_ofSignFun]
  have hxf_ne : x i ≠ f := fun h ↦ hS.not_indep (((χ.underlyingMatroid_isBase_iff _).mpr
    ⟨x, hx, rfl⟩).indep.subset fun z hz ↦ (Set.mem_insert_iff.mp (hsub hz)).elim
      (fun hzf ↦ hzf ▸ h ▸ Set.mem_range_self i) id)
  have hsame : ∀ (y : Fin r → E) (j : Fin r), χ y ≠ 0 → S \ {f₀} ⊆ Set.range y →
      y j ∈ S \ {f₀} → s (y j) = -(χ y * χ (Function.update y j f₀)) := fun y j hy hyS hyj ↦ by
    dsimp only [s]; rw [dite_eq_left hyj.1, dite_eq_right (Set.mem_singleton_iff.not.mp hyj.2)]
    exact congrArg Neg.neg (χ.circuit_sign_indep_of_same_target hS hf₀ hyj x₀ y
      (Classical.choose (hB₀_sub hyj)) j hx₀ hy hB₀_sub hyS
      (Classical.choose_spec (hB₀_sub hyj)) rfl)
  by_cases hff₀ : f = f₀
  · subst hff₀; simp only [s, hf, ↓reduceDIte, mul_one]
    exact hsame x i hx (fun z hz ↦ (Set.mem_insert_iff.mp (hsub hz.1)).resolve_left hz.2)
      ⟨hxi, hxf_ne⟩
  · have hxin := χ.injective_of_ne_zero hx
    obtain ⟨j, hj⟩ := (Set.mem_insert_iff.mp (hsub hf₀)).resolve_left (Ne.symm hff₀)
    have hBx' := χ.circuit_update_ne_zero hS hx hsub (hj.symm ▸ hf₀)
    set x' := Function.update x j f
    have hx'S : S \ {f₀} ⊆ Set.range x' := fun z hz ↦ by
      rw [range_update_of_injective hxin j f]
      exact (eq_or_ne z f).elim Or.inl fun h ↦
        Or.inr ⟨(Set.mem_insert_iff.mp (hsub hz.1)).resolve_left h,
          fun h2 ↦ hz.2 (h2.trans hj)⟩
    have hx'j_upd : Function.update x' j f₀ = x := by
      ext k; by_cases hkj : k = j <;> simp [x', hkj, hj]
    have hsf : s f = -(χ x' * χ x) := by
      have hx'j : x' j = f := Function.update_self j f x
      simpa [hx'j, hx'j_upd] using hsame x' j hBx' hx'S ⟨hx'j ▸ hf, hx'j ▸ hff₀⟩
    by_cases hij : i = j
    · subst hij; have hsi : s (x i) = 1 := by simp [s, hj, hf₀]
      rw [hsi, one_mul, hsf, mul_comm]
    · have hx'i : x' i = x i := Function.update_of_ne hij f x
      have hsi : s (x i) = -(χ x' * χ (Function.update x' i f₀)) := by
        simpa [hx'i] using hsame x' i hBx' hx'S
          ⟨hx'i ▸ hxi, hx'i ▸ fun h ↦ hij (hxin (h.trans hj.symm))⟩
      have hupd : Function.update x' i f₀ = Function.update x i f ∘ Equiv.swap i j := by
        ext k; by_cases hki : k = i
        · subst hki
          rw [Function.update_self, Function.comp_apply, Equiv.swap_apply_left,
            Function.update_of_ne (Ne.symm hij), hj]
        · by_cases hkj : k = j
          · subst hkj; simp [x', hki]
          · simp [x', Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
      rw [hsi, hsf, hupd, χ.apply_comp_swap hij]
      simp only [mul_neg, neg_neg]; rw [signType_cancel_left hBx', mul_comm]

private lemma signedSet_eq_or_neg_of_mul_const {E : Type*} {A B : SignedSet E} {s : SignType}
    (hs : s ≠ 0) (h12 : ∀ e, A.toSignFun e = s * B.toSignFun e) : A = B ∨ A = -B := by
  rcases SignType.trichotomy s with h | h | h
  · exact Or.inr (SignedSet.toSignFun_injective (funext fun e ↦ by simp [h12 e, h]))
  · exact (hs h).elim
  · exact Or.inl (SignedSet.toSignFun_injective (funext fun e ↦ by simp [h12 e, h]))

private lemma eq_or_eq_neg_of_anchor_mul {E : Type*} {A B : SignedSet E} {e₀ : E}
    (hsupp : A.support = B.support) (he₀ : e₀ ∈ A.support)
    (hmul : ∀ e ∈ A.support, A.toSignFun e * A.toSignFun e₀ = B.toSignFun e * B.toSignFun e₀) :
    A = B ∨ A = -B := by
  have h1 : A.toSignFun e₀ ≠ 0 := mt SignedSet.toSignFun_eq_zero_iff.mp (not_not.mpr he₀)
  have h2 : B.toSignFun e₀ ≠ 0 := mt SignedSet.toSignFun_eq_zero_iff.mp (not_not.mpr (hsupp ▸ he₀))
  refine signedSet_eq_or_neg_of_mul_const (mul_ne_zero h1 h2) fun e ↦ ?_
  by_cases he : e ∈ A.support
  · rw [show A.toSignFun e = (A.toSignFun e * A.toSignFun e₀) * A.toSignFun e₀ by
      rw [mul_assoc, signType_mul_self_of_ne_zero h1, mul_one], hmul e he]; ac_rfl
  · rw [SignedSet.toSignFun_apply_of_notMem_support he,
      SignedSet.toSignFun_apply_of_notMem_support (e := e) (hsupp ▸ he), mul_zero]

private lemma eq_or_eq_neg_of_supp_eq_circuitSignedSet (χ : Chirotope E r) {C₁ C₂ : SignedSet E}
    (h₁ : χ.IsCircuitSignedSet C₁) (h₂ : χ.IsCircuitSignedSet C₂)
    (hsupp : C₁.support = C₂.support) : C₁ = C₂ ∨ C₁ = -C₂ := by
  obtain ⟨f₀, hf₀⟩ := h₁.1.nonempty
  obtain ⟨B₀, hB₀, hB₀_sub⟩ := (h₁.1.sdiff_singleton_indep hf₀).exists_isBase_superset
  obtain ⟨x₀, hx₀, rfl⟩ := (χ.underlyingMatroid_isBase_iff _).mp hB₀
  refine eq_or_eq_neg_of_anchor_mul hsupp hf₀ fun e he ↦ ?_
  by_cases hef₀ : e = f₀
  · subst hef₀
    have h1 : C₁.toSignFun e ≠ 0 := mt SignedSet.toSignFun_eq_zero_iff.mp (not_not.mpr hf₀)
    have h2 : C₂.toSignFun e ≠ 0 :=
      mt SignedSet.toSignFun_eq_zero_iff.mp (not_not.mpr (hsupp ▸ hf₀))
    rw [signType_mul_self_of_ne_zero h1, signType_mul_self_of_ne_zero h2]
  · obtain ⟨i, rfl⟩ := hB₀_sub ⟨he, hef₀⟩
    have hsub : C₁.support ⊆ insert f₀ (Set.range x₀) := fun z hz ↦ (eq_or_ne z f₀).elim
      (fun h ↦ h ▸ Set.mem_insert _ _) fun h ↦ Set.mem_insert_of_mem _ (hB₀_sub ⟨hz, h⟩)
    exact (h₁.2 x₀ i f₀ hx₀ hf₀ hsub he).trans
      (h₂.2 x₀ i f₀ hx₀ (hsupp ▸ hf₀) (hsupp ▸ hsub) (hsupp ▸ he)).symm

private lemma cocircuit_update_ne_zero (χ : Chirotope E r) {S : Set E}
    (hS : χ.underlyingMatroid.IsCocircuit S) {x : Fin r → E} (hx : χ x ≠ 0) {i : Fin r} {f : E}
    (hf : f ∈ S) (hinter : Set.range x ∩ S = {x i}) : χ (Function.update x i f) ≠ 0 := by
  by_cases hfx : f = x i
  · subst hfx; simpa using hx
  · have hxin := χ.injective_of_ne_zero hx
    have hf_not : f ∉ Set.range x := fun hr ↦ hfx (Set.mem_singleton_iff.mp (hinter ▸ ⟨hr, hf⟩))
    have hB := (χ.underlyingMatroid_isBase_iff _).mpr ⟨x, hx, rfl⟩
    have hS_sub : S ⊆ insert (x i) (Set.univ \ Set.range x) := fun z hz ↦
      (eq_or_ne z (x i)).elim (fun h ↦ h ▸ Set.mem_insert _ _) fun h ↦
        Set.mem_insert_of_mem _ ⟨Set.mem_univ z,
          fun hr ↦ h (Set.mem_singleton_iff.mp (hinter ▸ ⟨hr, hz⟩))⟩
    have hB'_dual := isBase_insert_sdiff_of_isCircuit (χ.underlyingMatroid_ground ▸
      hB.compl_isBase_dual) (Matroid.isCocircuit_def.mp hS) hS_sub hf ⟨Set.mem_univ f, hf_not⟩
    have hB' : χ.underlyingMatroid.IsBase (insert f (Set.range x \ {x i})) :=
      (by ext z; by_cases h1 : z = f <;> simp [h1, hfx, and_comm] :
        Set.univ \ insert (x i) ((Set.univ \ Set.range x) \ {f}) =
          insert f (Set.range x \ {x i})) ▸ (Matroid.dual_isBase_iff'.mp hB'_dual).1
    rw [← range_update_of_injective hxin i f] at hB'
    exact χ.ne_zero_of_isBase_range hB' (injective_update_of_notMem_range hxin i hf_not)

private lemma cocircuit_sign_indep_of_same_anchor (χ : Chirotope E r) {S : Set E}
    (hS : χ.underlyingMatroid.IsCocircuit S) {a f : E} (ha : a ∈ S) (hf : f ∈ S)
    (x y : Fin r → E) (i j : Fin r) (hx : χ x ≠ 0) (hy : χ y ≠ 0)
    (hxS : Set.range x ∩ S = {x i}) (hyS : Set.range y ∩ S = {y j}) (hxi : x i = a)
    (hyj : y j = a) : χ x * χ (Function.update x i f) = χ y * χ (Function.update y j f) := by
  refine χ.same_anchor_sign_eq (fun z p ↦ Set.range z ∩ S = {z p}) a f
    (fun u v p q hu hv huS hvS hup hvq l hul ↦ ?_) _ x y i j hx hy hxS hyS hxi hyj rfl
  have hli : l ≠ p := fun h ↦ hul.2 (by rw [h, hup, ← hvq]; exact Set.mem_range_self q)
  have huin := χ.injective_of_ne_zero hu; have hvin := χ.injective_of_ne_zero hv
  have hul_not_S : u l ∉ S := fun hlS ↦ hli (huin (Set.mem_singleton_iff.mp
    (huS ▸ ⟨Set.mem_range_self l, hlS⟩)))
  obtain ⟨k, huk, _⟩ := χ.hasBasisExchange hu hv l
  have huk_in := χ.injective_of_ne_zero huk
  have hkq : k ≠ q := fun h ↦ hli (huk_in (by
    rw [Function.update_of_ne hli.symm, Function.update_self, hup, h, hvq]))
  have hvk_not_S : v k ∉ S := fun hvS' ↦ hkq (hvin (Set.mem_singleton_iff.mp
    (hvS ▸ ⟨Set.mem_range_self k, hvS'⟩)))
  have hv_not_u := notMem_range_of_update_injective huk_in fun h ↦ hul.2 (h ▸ Set.mem_range_self k)
  have hu'p : Function.update u l (v k) p = a := by simp [Function.update_of_ne hli.symm, hup]
  have hu'S : Set.range (Function.update u l (v k)) ∩ S = {Function.update u l (v k) p} := by
    rw [range_update_of_injective huin l (v k), hu'p]; ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hzS⟩ ↦ hz.elim (fun h ↦ (hvk_not_S (h ▸ hzS)).elim)
      fun ⟨hzu, _⟩ ↦ hup ▸ Set.mem_singleton_iff.mp (huS ▸ ⟨hzu, hzS⟩),
      fun h ↦ h ▸ ⟨Or.inr ⟨⟨p, hup⟩, fun h' ↦ hul_not_S (h' ▸ ha)⟩, ha⟩⟩
  refine ⟨hli, k, huk, hu'S, hu'p, hv_not_u, χ.cocircuit_update_ne_zero hS hu hf huS,
    χ.cocircuit_update_ne_zero hS huk hf hu'S, fun hr ↦ Or.inr ?_⟩
  by_contra hnz
  refine (Matroid.isCocircuit_def.mp hS).not_indep ((χ.underlyingMatroid_ground ▸
    ((χ.underlyingMatroid_isBase_iff _).mpr ⟨_, hnz, rfl⟩).compl_isBase_dual).indep.subset
      fun z hz ↦ ⟨Set.mem_univ z, fun hr_mem ↦ ?_⟩)
  rcases (mem_range_prependTwo_permTwo_iff hr (hli := hli) (x := u) (u l) (v k) z).mp hr_mem with
    rfl | rfl | ⟨m, hmp, _, rfl⟩
  exacts [hul_not_S hz, hvk_not_S hz,
    hmp (huin (Set.mem_singleton_iff.mp (huS.subset ⟨Set.mem_range_self m, hz⟩)))]

/-- Signed-cocircuit predicate induced by a chirotope `χ : Chirotope E r`. -/
def IsCocircuitSignedSet (χ : Chirotope E r) (D : SignedSet E) : Prop :=
  χ.underlyingMatroid.IsCocircuit D.support ∧
    ∀ (x : Fin r → E) (i : Fin r) (f : E), χ x ≠ 0 → f ∈ D.support →
      Set.range x ∩ D.support = {x i} →
      D.toSignFun (x i) * D.toSignFun f = χ x * χ (Function.update x i f)

/-- Definitional unfolding of `OrientedMatroid.Chirotope.IsCocircuitSignedSet`. -/
theorem isCocircuitSignedSet_def (χ : Chirotope E r) (D : SignedSet E) :
    χ.IsCocircuitSignedSet D ↔ χ.underlyingMatroid.IsCocircuit D.support ∧
      ∀ (x : Fin r → E) (i : Fin r) (f : E), χ x ≠ 0 → f ∈ D.support →
        Set.range x ∩ D.support = {x i} →
        D.toSignFun (x i) * D.toSignFun f = χ x * χ (Function.update x i f) := by
  rw [IsCocircuitSignedSet]

private lemma exists_cocircuit_anchor_base (χ : Chirotope E r) {S : Set E}
    (hS : χ.underlyingMatroid.IsCocircuit S) {e₀ : E} (he₀ : e₀ ∈ S) :
    ∃ (x₀ : Fin r → E) (i₀ : Fin r), χ x₀ ≠ 0 ∧ x₀ i₀ = e₀ ∧ Set.range x₀ ∩ S = {e₀} := by
  have hS_circ : χ.underlyingMatroid✶.IsCircuit S := Matroid.isCocircuit_def.mp hS
  obtain ⟨B_d, hB_d, hB_sub⟩ := (hS_circ.sdiff_singleton_indep he₀).exists_isBase_superset
  have he₀_not : e₀ ∉ B_d := fun he ↦ hS_circ.not_indep (hB_d.indep.subset fun z hz ↦
    (eq_or_ne z e₀).elim (fun h ↦ h ▸ he) fun h ↦ hB_sub ⟨hz, h⟩)
  obtain ⟨x₀, hx₀, hx₀_eq⟩ :=
    (χ.underlyingMatroid_isBase_iff _).mp (Matroid.dual_isBase_iff'.mp hB_d).1
  have hinter : Set.range x₀ ∩ S = {e₀} := by
    rw [hx₀_eq]; ext z; exact ⟨fun ⟨⟨_, hzB⟩, hzS⟩ ↦ by_contra fun h ↦ hzB (hB_sub ⟨hzS, h⟩),
      fun h ↦ h ▸ ⟨⟨Set.mem_univ e₀, he₀_not⟩, he₀⟩⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, x₀ i₀ = e₀ := (hinter ▸ Set.mem_singleton e₀ : e₀ ∈ Set.range x₀ ∩ S).1
  exact ⟨x₀, i₀, hx₀, hi₀, hinter⟩

private lemma exists_isCocircuitSignedSet (χ : Chirotope E r) {S : Set E}
    (hS : χ.underlyingMatroid.IsCocircuit S) :
    ∃ D : SignedSet E, χ.IsCocircuitSignedSet D ∧ D.support = S := by
  classical
  obtain ⟨e₀, he₀⟩ := (Matroid.isCocircuit_def.mp hS).nonempty
  obtain ⟨x₀, i₀, hx₀, hi₀, hx₀_inter⟩ := χ.exists_cocircuit_anchor_base hS he₀
  let s : E → SignType :=
    fun e ↦ if _ : e ∈ S then χ x₀ * χ (Function.update x₀ i₀ e) else 0
  have hs_ne : ∀ e ∈ S, s e ≠ 0 := fun e he ↦ by
    simp only [s, he, ↓reduceDIte]
    exact mul_ne_zero hx₀ (χ.cocircuit_update_ne_zero hS hx₀ he (hi₀ ▸ hx₀_inter))
  let D := SignedSet.ofSignFun s
  have hDsupp : D.support = S := by
    dsimp only [D]; rw [SignedSet.ofSignFun_support]
    ext e; simp only [CovectorComplex.mem_support]
    exact ⟨fun h ↦ by_contra fun he ↦ h (by simp [s, he]), hs_ne e⟩
  refine ⟨D, ⟨hDsupp.symm ▸ hS, fun x i f hx hf hinter ↦ ?_⟩, hDsupp⟩
  rw [hDsupp] at hf hinter; dsimp only [D]; rw [SignedSet.toSignFun_ofSignFun]
  have hxiS : x i ∈ S := (hinter ▸ Set.mem_singleton (x i)).2
  have hx_eq : ∀ g ∈ S, ∀ (y : Fin r → E) (j : Fin r), χ y ≠ 0 →
      Set.range y ∩ S = {e₀} → y j = e₀ → s g = χ y * χ (Function.update y j g) :=
    fun g hg y j hy hyS hyj ↦ by
      simp only [s, hg, ↓reduceDIte]; exact χ.cocircuit_sign_indep_of_same_anchor hS he₀ hg
        x₀ y i₀ j hx₀ hy (hi₀ ▸ hx₀_inter) (hyj ▸ hyS) hi₀ hyj
  by_cases hxe₀ : x i = e₀
  · have hse₀ : s e₀ = 1 := by
      rw [show s e₀ = χ x₀ * χ (Function.update x₀ i₀ (x₀ i₀)) by simp [s, he₀, hi₀],
        Function.update_eq_self, signType_mul_self_of_ne_zero hx₀]
    rw [hxe₀, hse₀, one_mul]; exact hx_eq f hf x i hx (hxe₀ ▸ hinter) hxe₀
  · have hx'nz := χ.cocircuit_update_ne_zero hS hx he₀ hinter
    have hxin := χ.injective_of_ne_zero hx; set x' := Function.update x i e₀
    have hx'S : Set.range x' ∩ S = {e₀} := by
      rw [range_update_of_injective hxin i e₀]; ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hz, hzS⟩ ↦ hz.elim id fun ⟨hzx, hne⟩ ↦
        (hne (Set.mem_singleton_iff.mp (hinter ▸ ⟨hzx, hzS⟩))).elim,
        fun h ↦ by subst h; exact ⟨Or.inl rfl, he₀⟩⟩
    have hx'_upd : Function.update x' i (x i) = x := by
      ext k; by_cases hki : k = i <;> simp [x', hki]
    have hx'_upd_f : Function.update x' i f = Function.update x i f := by
      ext k; by_cases hki : k = i <;> simp [x', hki]
    rw [hx_eq (x i) hxiS x' i hx'nz hx'S (Function.update_self i e₀ x), hx'_upd,
      hx_eq f hf x' i hx'nz hx'S (Function.update_self i e₀ x), hx'_upd_f,
      signType_cancel_left hx'nz]

private lemma eq_or_eq_neg_of_supp_eq_cocircuitSignedSet (χ : Chirotope E r) {D₁ D₂ : SignedSet E}
    (h₁ : χ.IsCocircuitSignedSet D₁) (h₂ : χ.IsCocircuitSignedSet D₂)
    (hsupp : D₁.support = D₂.support) : D₁ = D₂ ∨ D₁ = -D₂ := by
  obtain ⟨e₀, he₀⟩ := (Matroid.isCocircuit_def.mp h₁.1).nonempty
  obtain ⟨x₀, i₀, hx₀, hi₀, hx₀_inter⟩ := χ.exists_cocircuit_anchor_base h₁.1 he₀
  refine eq_or_eq_neg_of_anchor_mul hsupp he₀ fun e he ↦ ?_
  rw [mul_comm (D₁.toSignFun e), mul_comm (D₂.toSignFun e)]
  simpa [hi₀] using (h₁.2 x₀ i₀ e hx₀ he (hi₀ ▸ hx₀_inter)).trans
    (h₂.2 x₀ i₀ e hx₀ (hsupp ▸ he) (hsupp ▸ hi₀ ▸ hx₀_inter)).symm

private lemma isCircuitSignedSet_isOrthogonal_isCocircuitSignedSet (χ : Chirotope E r)
    {C D : SignedSet E} (hC : χ.IsCircuitSignedSet C) (hD : χ.IsCocircuitSignedSet D) :
    C.IsOrthogonal D := by
  have hstep : ∀ e, C.toSignFun e * D.toSignFun e ≠ 0 →
      ∃ f, C.toSignFun f * D.toSignFun f = -(C.toSignFun e * D.toSignFun e) := fun e he_nz ↦ by
    have heC : e ∈ C.support := by
      rw [← SignedSet.support_toSignFun]; exact fun h0 ↦ he_nz (by simp [h0])
    have heD : e ∈ D.support := by
      rw [← SignedSet.support_toSignFun]; exact fun h0 ↦ he_nz (by simp [h0])
    obtain ⟨B₁, hB₁, hB₁_sub⟩ := (hC.1.sdiff_singleton_indep heC).exists_isBase_superset
    obtain ⟨x, hx, rfl⟩ := (χ.underlyingMatroid_isBase_iff _).mp hB₁
    have hCsub : C.support ⊆ insert e (Set.range x) := fun z hz ↦ (eq_or_ne z e).elim
      (fun h ↦ h ▸ Set.mem_insert _ _) fun h ↦ Set.mem_insert_of_mem _ (hB₁_sub ⟨hz, h⟩)
    obtain ⟨y, i₀, hy, hi₀, hy_inter⟩ := χ.exists_cocircuit_anchor_base hD.1 heD
    obtain ⟨k, hk⟩ := χ.grassmannPlucker_exchange y x i₀ (mul_ne_zero hy hx)
    have hky : χ (Function.update y i₀ (x k)) ≠ 0 := fun h0 ↦ by simp [h0] at hk
    have hkx : χ (Function.update x k (y i₀)) ≠ 0 := fun h0 ↦ by simp [h0] at hk
    have hfD : x k ∈ D.support := by_contra fun hnot ↦ by
      have hB' := (χ.underlyingMatroid_isBase_iff _).mpr ⟨_, hky, rfl⟩
      have hsub : Set.range (Function.update y i₀ (x k)) ⊆ Set.univ \ D.support := by
        rw [range_update_of_injective (χ.injective_of_ne_zero hy) i₀ (x k)]
        rintro z (rfl | ⟨hz, hne⟩)
        · exact ⟨Set.mem_univ _, hnot⟩
        · exact ⟨Set.mem_univ _,
            fun hzD ↦ hne (hi₀ ▸ Set.mem_singleton_iff.mp (hy_inter ▸ ⟨hz, hzD⟩))⟩
      exact (Matroid.isCocircuit_def.mp hD.1).not_indep ((χ.underlyingMatroid_ground ▸
        hB'.compl_isBase_dual).indep.subset fun z hz ↦ ⟨Set.mem_univ z, fun hr ↦ (hsub hr).2 hz⟩)
    have hfC : x k ∈ C.support := by_contra fun hnot ↦ hC.1.not_indep
      (((χ.underlyingMatroid_isBase_iff _).mpr ⟨_, hkx, rfl⟩).indep.subset fun z hz ↦ by
        rw [range_update_of_injective (χ.injective_of_ne_zero hx) k (y i₀), hi₀]
        exact (eq_or_ne z e).elim Or.inl
          fun h ↦ Or.inr ⟨hB₁_sub ⟨hz, h⟩, fun hzk ↦ hnot (hzk ▸ hz)⟩)
    have hCeq := hC.2 x k e hx heC hCsub hfC
    have hDeq := hD.2 y i₀ (x k) hy hfD (hi₀ ▸ hy_inter); rw [hi₀] at hDeq hk
    have h1 : χ y * χ x * χ (Function.update y i₀ (x k)) * χ (Function.update x k e) = 1 :=
      (by decide : ∀ a : SignType, 0 < a → a = 1) _ hk
    have hprod :
        (C.toSignFun (x k) * D.toSignFun (x k)) * (C.toSignFun e * D.toSignFun e) = -1 := by
      rw [show (C.toSignFun (x k) * D.toSignFun (x k)) * (C.toSignFun e * D.toSignFun e) =
          (C.toSignFun (x k) * C.toSignFun e) * (D.toSignFun e * D.toSignFun (x k)) by ac_rfl,
        hCeq, hDeq, neg_mul, show -((χ x * χ (Function.update x k e)) *
          (χ y * χ (Function.update y i₀ (x k)))) =
          -(χ y * χ x * χ (Function.update y i₀ (x k)) * χ (Function.update x k e)) by
            congr 1; ac_rfl, h1]
    exact ⟨x k, by rw [show C.toSignFun (x k) * D.toSignFun (x k) =
      ((C.toSignFun (x k) * D.toSignFun (x k)) * (C.toSignFun e * D.toSignFun e)) *
        (C.toSignFun e * D.toSignFun e) by
        rw [mul_assoc, signType_mul_self_of_ne_zero he_nz, mul_one], hprod, neg_one_mul]⟩
  rw [← SignedSet.ofSignFun_toSignFun C, ← SignedSet.isOrthogonalSign_def,
    SignedSet.isOrthogonalSign_iff_mul]
  exact ⟨fun ⟨e, he⟩ ↦ let ⟨f, hf⟩ := hstep e (fun h0 ↦ by rw [h0] at he; cases he)
      ⟨f, by rw [hf, he]⟩,
    fun ⟨e, he⟩ ↦ let ⟨f, hf⟩ := hstep e (fun h0 ↦ by rw [h0] at he; cases he)
      ⟨f, by rw [hf, he]; rfl⟩⟩

private lemma isCircuitSignedSet_neg {χ : Chirotope E r} {C : SignedSet E}
    (hC : χ.IsCircuitSignedSet C) : χ.IsCircuitSignedSet (-C) :=
  ⟨by simpa using hC.1, fun x i f hx hf hsub hxi ↦ by
    rw [SignedSet.support_neg] at hf hsub hxi
    simpa [SignedSet.toSignFun_neg, neg_mul_neg] using hC.2 x i f hx hf hsub hxi⟩

private lemma isCocircuitSignedSet_neg {χ : Chirotope E r} {D : SignedSet E}
    (hD : χ.IsCocircuitSignedSet D) : χ.IsCocircuitSignedSet (-D) :=
  ⟨by simpa using hD.1, fun x i f hx hf hinter ↦ by
    rw [SignedSet.support_neg] at hf hinter
    simpa [SignedSet.toSignFun_neg, neg_mul_neg] using hD.2 x i f hx hf hinter⟩

private def toMatroidOrientation (χ : Chirotope E r) : χ.underlyingMatroid.Orientation :=
  Matroid.Orientation.ofOrthogonalSignatures
    (𝒪 := toMatroidSignedSet '' {C | χ.IsCircuitSignedSet C})
    (𝒟 := toMatroidSignedSet '' {D | χ.IsCocircuitSignedSet D})
    (Matroid.SignedSet.isSignature_iff.mpr
      ⟨by rintro _ ⟨C, hC, rfl⟩; exact ⟨hC.1, ⟨-C, isCircuitSignedSet_neg hC, rfl⟩⟩,
       fun S hS ↦ let ⟨C, hC, hsupp⟩ := χ.exists_isCircuitSignedSet hS
         ⟨hS.nonempty, toMatroidSignedSet C, ⟨C, hC, rfl⟩, hsupp⟩,
       by rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hsupp
          rcases χ.eq_or_eq_neg_of_supp_eq_circuitSignedSet hC₂ hC₁ hsupp.symm with rfl | rfl
          exacts [Or.inl rfl, Or.inr rfl]⟩)
    (Matroid.SignedSet.isSignature_iff.mpr
      ⟨by rintro _ ⟨D, hD, rfl⟩; exact ⟨hD.1, ⟨-D, isCocircuitSignedSet_neg hD, rfl⟩⟩,
       fun S hS ↦ let ⟨D, hD, hsupp⟩ := χ.exists_isCocircuitSignedSet hS
         ⟨(Matroid.isCocircuit_def.mp hS).nonempty, toMatroidSignedSet D, ⟨D, hD, rfl⟩, hsupp⟩,
       by rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩ hsupp
          rcases χ.eq_or_eq_neg_of_supp_eq_cocircuitSignedSet hD₂ hD₁ hsupp.symm with rfl | rfl
          exacts [Or.inl rfl, Or.inr rfl]⟩)
    (by rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩
        exact (isOrthogonal_iff_matroid_orthogonal C D).mp
          (χ.isCircuitSignedSet_isOrthogonal_isCocircuitSignedSet hC hD))

/-- The **signed-circuit oriented matroid** `χ.toSignedMatroid : SignedMatroid E` induced by
a chirotope `χ : Chirotope E r` via its alternating basis ratios. -/
def toSignedMatroid (χ : Chirotope E r) : SignedMatroid E where
  E := Set.univ
  finite_ground := Set.finite_univ
  IsCircuit := χ.IsCircuitSignedSet
  subset_ground _ _ := Set.subset_univ _
  not_isCircuit_empty h := χ.underlyingMatroid.empty_not_isCircuit (SignedSet.empty_support ▸ h.1)
  isCircuit_neg _ hC := isCircuitSignedSet_neg hC
  eq_or_eq_neg_of_subset _ _ h₁ h₂ hsub :=
    χ.eq_or_eq_neg_of_supp_eq_circuitSignedSet h₁ h₂ (h₁.1.eq_of_subset_isCircuit h₂.1 hsub)
  circuit_elim C₁ C₂ e h₁ h₂ hne he₁ he₂ := by
    obtain ⟨hne1, hneg1⟩ := toMatroid_ne_and_ne_neg hne he₁ he₂
    obtain ⟨C₃, hC₃, hp, hn⟩ := χ.toMatroidOrientation.circuit_elim ⟨C₁, h₁, rfl⟩ ⟨C₂, h₂, rfl⟩
      hne1 hneg1 ⟨he₁, he₂⟩
    obtain ⟨C, hC, hEq⟩ := hC₃
    exact ⟨ofMatroidSignedSet C₃, by simpa [← hEq] using hC, hp, hn⟩

/-- Definitional unfolding of `OrientedMatroid.Chirotope.toSignedMatroid`. -/
theorem toSignedMatroid_def (χ : Chirotope E r) :
    χ.toSignedMatroid.E = Set.univ ∧ χ.toSignedMatroid.IsCircuit = χ.IsCircuitSignedSet := by
  rw [toSignedMatroid]; exact ⟨rfl, rfl⟩

/-- Ground set of `χ.toSignedMatroid`. -/
@[simp, grind =]
theorem toSignedMatroid_ground (χ : Chirotope E r) :
    χ.toSignedMatroid.E = Set.univ := (χ.toSignedMatroid_def).1

/-- Signed circuits of `χ.toSignedMatroid` are precisely the `χ.IsCircuitSignedSet` signed
sets. -/
@[simp, grind =]
theorem toSignedMatroid_isCircuit_iff (χ : Chirotope E r) (C : SignedSet E) :
    χ.toSignedMatroid.IsCircuit C ↔ χ.IsCircuitSignedSet C := by
  rw [(χ.toSignedMatroid_def).2]

/-- The underlying unoriented matroid of `χ.toSignedMatroid` equals `χ.underlyingMatroid`. -/
@[simp, grind =]
theorem toSignedMatroid_toMatroid_eq (χ : Chirotope E r) :
    χ.toSignedMatroid.toMatroid = χ.underlyingMatroid := by
  refine Matroid.ext_isCircuit (by simp) fun S _ ↦ ?_
  rw [SignedMatroid.toMatroid_isCircuit_iff]
  exact ⟨fun ⟨C, hC, h⟩ ↦ h ▸ ((χ.toSignedMatroid_isCircuit_iff C).mp hC).1, fun hS ↦
    let ⟨C, hC, h⟩ := χ.exists_isCircuitSignedSet hS
    ⟨C, (χ.toSignedMatroid_isCircuit_iff C).mpr hC, h⟩⟩

/-- The rank of `χ.toSignedMatroid` equals `r`. -/
@[grind =]
theorem toSignedMatroid_rank (χ : Chirotope E r) :
    χ.toSignedMatroid.toMatroid.rank = r := by
  rw [toSignedMatroid_toMatroid_eq, underlyingMatroid_rank]

/-- Signed cocircuits of `χ.toSignedMatroid` are precisely the `χ.IsCocircuitSignedSet` signed
sets. -/
@[simp, grind =]
theorem toSignedMatroid_isCocircuit_iff (χ : Chirotope E r) (D : SignedSet E) :
    χ.toSignedMatroid.IsCocircuit D ↔ χ.IsCocircuitSignedSet D := by
  rw [SignedMatroid.isCocircuit_iff, toSignedMatroid_toMatroid_eq]
  refine ⟨fun ⟨hDsupp, hDorth⟩ ↦ ?_, fun hD ↦ ⟨hD.1, fun C hC ↦
    χ.isCircuitSignedSet_isOrthogonal_isCocircuitSignedSet
      ((χ.toSignedMatroid_isCircuit_iff C).mp hC) hD⟩⟩
  obtain ⟨D₀, hD₀, hD₀supp⟩ := χ.exists_isCocircuitSignedSet hDsupp
  let hO := χ.toMatroidOrientation
  have horth_mat : ∀ C ∈ hO.circuits, C.Orthogonal (toMatroidSignedSet D) := fun C hC ↦ by
    change C ∈ (Matroid.Orientation.ofOrthogonalSignatures _ _ _).circuits at hC
    rw [Matroid.Orientation.ofOrthogonalSignatures_circuits] at hC
    obtain ⟨C', hC', rfl⟩ := hC
    exact (isOrthogonal_iff_matroid_orthogonal C' D).mp
      (hDorth C' ((χ.toSignedMatroid_isCircuit_iff C').mpr hC'))
  have hD₀_coc : toMatroidSignedSet D₀ ∈ hO.cocircuits := by
    change toMatroidSignedSet D₀ ∈ (Matroid.Orientation.ofOrthogonalSignatures _ _ _).cocircuits
    rw [Matroid.Orientation.ofOrthogonalSignatures_cocircuits]; exact ⟨D₀, hD₀, rfl⟩
  rcases Matroid.eq_or_eq_neg_of_forall_orthogonal_isSignature (M := χ.underlyingMatroid)
      hO.isSignature_circuits hDsupp (toMatroidSignedSet_supp D₀ ▸ hD₀supp) rfl
      (fun C hC ↦ hO.orthogonal_of_mem hC hD₀_coc) horth_mat with h | h
  · exact (by simpa using congrArg ofMatroidSignedSet h : D = D₀) ▸ hD₀
  · exact (by simpa [ofMatroidSignedSet_neg] using congrArg ofMatroidSignedSet h : D = -D₀) ▸
      isCocircuitSignedSet_neg hD₀

private lemma reorient_exchange (χ : Chirotope E r) (ε : E → SignType) (hε : ∀ e, ε e ≠ 0)
    (x y : Fin r → E) (i₀ : Fin r)
    (hxy : ((∏ i, ε (x i)) * χ x) * ((∏ i, ε (y i)) * χ y) ≠ 0) :
    ∃ k : Fin r, 0 < ((∏ i, ε (x i)) * χ x) * ((∏ i, ε (y i)) * χ y) *
      ((∏ i, ε (Function.update x i₀ (y k) i)) * χ (Function.update x i₀ (y k))) *
      ((∏ i, ε (Function.update y k (x i₀) i)) * χ (Function.update y k (x i₀))) := by
  have hxy' : χ x * χ y ≠ 0 := fun h0 ↦ hxy (by
    rw [show ((∏ i, ε (x i)) * χ x) * ((∏ i, ε (y i)) * χ y) =
      (∏ i, ε (x i)) * (∏ i, ε (y i)) * (χ x * χ y) by ac_rfl, h0, mul_zero])
  obtain ⟨k, hk⟩ := χ.grassmannPlucker_exchange x y i₀ hxy'
  refine ⟨k, ?_⟩
  rw [show ((∏ i, ε (x i)) * χ x) * ((∏ i, ε (y i)) * χ y) *
        ((∏ i, ε (Function.update x i₀ (y k) i)) * χ (Function.update x i₀ (y k))) *
        ((∏ i, ε (Function.update y k (x i₀) i)) * χ (Function.update y k (x i₀))) =
      (((∏ i, ε (x i)) * (∏ i, ε (Function.update x i₀ (y k) i))) *
        ((∏ i, ε (y i)) * (∏ i, ε (Function.update y k (x i₀) i)))) *
        (χ x * χ y * χ (Function.update x i₀ (y k)) * χ (Function.update y k (x i₀))) by ac_rfl,
    prod_mul_prod_update ε hε x i₀ (y k), prod_mul_prod_update ε hε y k (x i₀),
    show (ε (x i₀) * ε (y k)) * (ε (y k) * ε (x i₀)) =
      (ε (x i₀) * ε (x i₀)) * (ε (y k) * ε (y k)) by ac_rfl,
    signType_mul_self_of_ne_zero (hε _), signType_mul_self_of_ne_zero (hε _), one_mul, one_mul]
  exact hk

/-- Reorientation of a chirotope `χ : Chirotope E r` by signs `ε : E → SignType`
(`∀ e, ε e ≠ 0`). -/
def reorientSigns (χ : Chirotope E r) (ε : E → SignType) (hε : ∀ e, ε e ≠ 0) : Chirotope E r where
  toFun x := (∏ i : Fin r, ε (x i)) * χ x
  not_all_zero := let ⟨x, hx⟩ := χ.not_all_zero
    ⟨x, mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hε (x i)) hx⟩
  alternating σ x := by
    rw [χ.alternating σ x, Fintype.prod_equiv σ (fun i ↦ ε ((x ∘ σ) i)) (fun i ↦ ε (x i))
      fun _ ↦ rfl]; ac_rfl
  grassmannPlucker_exchange x y i₀ hxy := χ.reorient_exchange ε hε x y i₀ hxy
  grassmannPlucker hr a b c d γ h1 h2 :=
    grassmannPlucker_of_exchange (fun x ↦ (∏ i, ε (x i)) * χ x)
      (fun σ x ↦ by rw [χ.alternating σ x, Fintype.prod_equiv σ
        (fun i ↦ ε ((x ∘ σ) i)) (fun i ↦ ε (x i)) fun _ ↦ rfl]; ac_rfl)
      (fun x hx ↦ by rw [χ.toFun_eq_zero_of_not_injective hx, mul_zero])
      (χ.reorient_exchange ε hε) hr a b c d γ h1 h2

/-- Definitional unfolding of `OrientedMatroid.Chirotope.reorientSigns`. -/
theorem reorientSigns_def (χ : Chirotope E r) (ε : E → SignType) (hε : ∀ e, ε e ≠ 0)
    (x : Fin r → E) :
    χ.reorientSigns ε hε x = (∏ i : Fin r, ε (x i)) * χ x := by rw [reorientSigns]

/-- Evaluation formula for `OrientedMatroid.Chirotope.reorientSigns`. -/
@[simp, grind =]
theorem reorientSigns_apply (χ : Chirotope E r) (ε : E → SignType)
    (hε : ∀ e, ε e ≠ 0) (x : Fin r → E) :
    χ.reorientSigns ε hε x = (∏ i : Fin r, ε (x i)) * χ x := by rw [reorientSigns_def]

/-- Sign reorientation preserves the underlying unoriented matroid of a chirotope. -/
@[simp, grind =]
theorem reorientSigns_underlyingMatroid_eq (χ : Chirotope E r) (ε : E → SignType)
    (hε : ∀ e, ε e ≠ 0) :
    (χ.reorientSigns ε hε).underlyingMatroid = χ.underlyingMatroid := by
  refine Matroid.ext_isBase (by simp) fun B _ ↦ ?_
  simp only [underlyingMatroid_isBase_iff]
  refine exists_congr fun x ↦ and_congr_left fun _ ↦ ?_
  rw [reorientSigns_apply, mul_ne_zero_iff,
    and_iff_right (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hε (x i))]

end ToSignedMatroid

end Chirotope

end ChirotopeToSignedMatroid

end OrientedMatroid
