module

public import PaperLib.GroupTheory.Finite.SubsetFactorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Finite-Group Reductions, Closure Divisibility, and Normalization for Subset Factorizations

This module builds on `PaperLib.GroupTheory.Finite.SubsetFactorization.Basic` to establish the
finite-group reduction theorems, boundary closure divisibility and even-order pair constraints,
identity normalization, and concrete examples, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Reduction theorems**: reduction to `Ω(|G|)`
   (`PaperLib.Group.IsMultifoldFactorizable.of_isKFactorizable_cardFactors`), finite-index
   subgroup append and cons (`append_index`, `cons_index`), normal subgroup insertion at
   arbitrary position (`insertIdx_card_of_normal`), the sharp prime-index theorem
   (`of_subgroup_prime_index` and prime-entries specialization
   `of_subgroup_prime_index_of_primes`), and prime-order normal extension
   (`of_normal_prime_card`).
2. **Closure divisibility, even-order pairs, and normalization**:
   `PaperLib.Group.IsListFactorization.head_ncard_dvd_card_closure`,
   `PaperLib.Group.IsListFactorization.getLast_ncard_dvd_card_closure`,
   `PaperLib.Group.IsListFactorization.even_orderOf_head_pair`,
   `PaperLib.Group.IsListFactorization.even_orderOf_getLast_pair`,
   `PaperLib.Group.IsListFactorization.exists_one_mem`, and
   `PaperLib.Group.HasShapeFactorization.exists_one_mem`.
3. **Concrete examples**: finite cyclic groups (`PaperLib.IsCyclic.isMultifoldFactorizable`),
   `Equiv.Perm (Fin 3)` (`PaperLib.Equiv.Perm.isMultifoldFactorizable_fin_three`), and
   `DihedralGroup 4` (`PaperLib.DihedralGroup.isMultifoldFactorizable_four`).

## Main results

- `PaperLib.Group.IsMultifoldFactorizable.of_isKFactorizable_cardFactors`,
  `PaperLib.Group.HasShapeFactorization.append_index`,
  `PaperLib.Group.HasShapeFactorization.cons_index`,
  `PaperLib.Group.HasShapeFactorization.insertIdx_card_of_normal`,
  `PaperLib.Group.HasShapeFactorization.of_subgroup_prime_index`,
  `PaperLib.Group.HasShapeFactorization.of_subgroup_prime_index_of_primes`,
  `PaperLib.Group.IsMultifoldFactorizable.of_normal_prime_card`.
- `PaperLib.Group.IsListFactorization.head_ncard_dvd_card_closure`,
  `PaperLib.Group.IsListFactorization.getLast_ncard_dvd_card_closure`,
  `PaperLib.Group.IsListFactorization.even_orderOf_head_pair`,
  `PaperLib.Group.IsListFactorization.even_orderOf_getLast_pair`,
  `PaperLib.Group.IsListFactorization.exists_one_mem`,
  `PaperLib.Group.HasShapeFactorization.exists_one_mem`.
- `PaperLib.IsCyclic.isMultifoldFactorizable`,
  `PaperLib.Equiv.Perm.isMultifoldFactorizable_fin_three`,
  `PaperLib.DihedralGroup.isMultifoldFactorizable_four`.

## References

- S. Szabó and A. D. Sands, *Factoring Groups into Subsets*, Chapman and Hall/CRC, 2009,
  `doi:10.1201/9781420090475`.
- M. Kabenyuk, *Factorizations of simple groups of order 168 and 360*, `arXiv:2401.09306`, 2024.
-/

public section

open scoped Pointwise ArithmeticFunction.Omega

namespace PaperLib

namespace Group

section Reductions

variable {G : Type*} [Group G]

private lemma cardFactors_list_prod {m : List ℕ} (hm : ∀ x ∈ m, x ≠ 0) :
    Ω m.prod = (m.map (fun x ↦ Ω x)).sum := by
  induction m with
  | nil => simp
  | cons a m ih =>
    have ha := hm a List.mem_cons_self
    have hm' : ∀ x ∈ m, x ≠ 0 := fun x hx ↦ hm x (List.mem_cons_of_mem a hx)
    have hprod : m.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ hm' 0 h0 rfl
    simp only [List.prod_cons, List.map_cons, List.sum_cons,
      ArithmeticFunction.cardFactors_mul ha hprod, ih hm']

/-- To prove `IsMultifoldFactorizable G`, it suffices to prove `IsKFactorizable G (Ω (Nat.card G))`.
This holds for every finite group `G`, including trivial and prime-order groups. -/
theorem IsMultifoldFactorizable.of_isKFactorizable_cardFactors [Finite G]
    (hK : IsKFactorizable G (Ω (Nat.card G))) : IsMultifoldFactorizable G := by
  rw [isMultifoldFactorizable_iff]
  intro k _
  rw [isKFactorizable_iff]
  intro m _ hm_gt1 hm_prod
  let blocks : List (List ℕ) := m.map Nat.primeFactorsList
  have hblocks_prod : blocks.map List.prod = m := by
    simp only [blocks, List.map_map]
    conv_rhs => rw [← List.map_id m]
    exact List.map_congr_left fun x hx ↦
      Nat.prod_primeFactorsList (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hm_gt1 x hx)))
  have hflat_len : blocks.flatten.length = Ω (Nat.card G) := by
    rw [List.length_flatten, ← hm_prod, cardFactors_list_prod (fun x hx ↦
      Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hm_gt1 x hx)))]
    simp only [blocks, List.map_map, ArithmeticFunction.cardFactors_apply]
    rfl
  have hflat_gt1 : ∀ p ∈ blocks.flatten, 1 < p := fun p hp ↦ by
    rw [List.mem_flatten] at hp
    rcases hp with ⟨l, hl, hpl⟩
    rcases List.mem_map.mp hl with ⟨x, _, rfl⟩
    exact (Nat.prime_of_mem_primeFactorsList hpl).one_lt
  have hflat_prod : blocks.flatten.prod = Nat.card G := by
    rw [List.prod_flatten, hblocks_prod, hm_prod]
  rw [isKFactorizable_iff] at hK
  exact hblocks_prod ▸ (hK blocks.flatten hflat_len hflat_gt1 hflat_prod).coalesce

/-- Appending the index of a finite-index subgroup `H ≤ G` to any shape factorization of `H` gives
a shape factorization of `G`. -/
theorem HasShapeFactorization.append_index {H : Subgroup G} [H.FiniteIndex] {m : List ℕ}
    (hm : HasShapeFactorization H m) :
    HasShapeFactorization G (m ++ [H.index]) := by
  let T : H.RightTransversal := default
  have hcomp : IsListFactorization G [(H : Set G), T.1] := isListFactorization_pair_iff.mpr T.2
  obtain ⟨R, hR, hRrel⟩ := subgroup_hasShapeFactorization_iff_isSubsetFactorizationOn.mp hm
  have hRfin : ∀ A ∈ R, A.Finite := fun A hA ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
    exact ((List.forall₂_iff_get.mp hRrel).2 i hi (by
      have := (List.forall₂_iff_get.mp hRrel).1; omega)).1
  have hRmap : R.map _root_.Set.ncard = m := by
    clear hR hRfin hm; induction hRrel with | nil => rfl | cons h1 _ ih => simp [h1.2, ih]
  have href := HasShapeFactorization.refine_factor (L₁ := []) (L₂ := [T.1]) (A := (H : Set G))
    hcomp (fun _ h ↦ by simp at h) (fun B hB ↦ by
      simp only [List.mem_singleton] at hB; exact hB ▸ T.2.finite_right) hR hRfin
  simpa [hRmap, T.2.ncard_right] using href

/-- Prepending the index of a finite-index subgroup `H ≤ G` to any shape factorization of `H` gives
a shape factorization of `G`. -/
theorem HasShapeFactorization.cons_index {H : Subgroup G} [H.FiniteIndex] {m : List ℕ}
    (hm : HasShapeFactorization H m) :
    HasShapeFactorization G (H.index :: m) := by
  let T : H.LeftTransversal := default
  have hcomp : IsListFactorization G [T.1, (H : Set G)] := isListFactorization_pair_iff.mpr T.2
  obtain ⟨R, hR, hRrel⟩ := subgroup_hasShapeFactorization_iff_isSubsetFactorizationOn.mp hm
  have hRfin : ∀ A ∈ R, A.Finite := fun A hA ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
    exact ((List.forall₂_iff_get.mp hRrel).2 i hi (by
      have := (List.forall₂_iff_get.mp hRrel).1; omega)).1
  have hRmap : R.map _root_.Set.ncard = m := by
    clear hR hRfin hm; induction hRrel with | nil => rfl | cons h1 _ ih => simp [h1.2, ih]
  have href := HasShapeFactorization.refine_factor (L₁ := [T.1]) (L₂ := []) (A := (H : Set G))
    hcomp (fun B hB ↦ by
      simp only [List.mem_singleton] at hB; exact hB ▸ T.2.finite_left)
    (fun _ h ↦ by simp at h) hR hRfin
  simpa [hRmap, T.2.ncard_left] using href

private lemma isListFactorization_insert_normal {H : Subgroup G} [H.Normal]
    {L₁ L₂ : List (Set (G ⧸ H))} (hL : IsListFactorization (G ⧸ H) (L₁ ++ L₂)) :
    IsListFactorization G
      (L₁.map (fun Abar ↦ Quotient.out '' Abar) ++ (H : Set G) ::
        L₂.map (fun Abar ↦ Quotient.out '' Abar)) := by
  let π := QuotientGroup.mk' H
  have hπ_out : ∀ q : G ⧸ H, π q.out = q := QuotientGroup.out_eq'
  let liftFn : ∀ {M : List (Set (G ⧸ H))},
      ((j : Fin (M.map (fun Abar ↦ Quotient.out '' Abar)).length) →
        (M.map (fun Abar ↦ Quotient.out '' Abar))[j]) ≃ ((j : Fin M.length) → M[j]) := fun {M} ↦
    { toFun := fun f j ↦ ⟨π (f ⟨j.1, by simp⟩ : G), by
        have hm' := (f ⟨j.1, by simp⟩).2
        change _ ∈ (M.map (fun Abar ↦ Quotient.out '' Abar))[j.1]'(by simp) at hm'
        rw [List.getElem_map] at hm'
        rcases hm' with ⟨q, hq, hfq⟩; rw [← hfq, hπ_out]; exact hq⟩
      invFun := fun fbar j ↦ ⟨(fbar ⟨j.1, by simpa using j.2⟩ : G ⧸ H).out, by
        have hj : j.1 < M.length := by simpa using j.2
        change _ ∈ (M.map (fun Abar ↦ Quotient.out '' Abar))[j.1]
        rw [List.getElem_map]; exact ⟨_, (fbar ⟨j.1, hj⟩).2, rfl⟩⟩
      left_inv := fun f ↦ funext fun j ↦ Subtype.ext (by
        have hj : j.1 < M.length := by simpa using j.2
        have hm' := (f j).2
        change _ ∈ (M.map (fun Abar ↦ Quotient.out '' Abar))[j.1]'(by
          simp only [List.length_map]; exact hj) at hm'
        rw [List.getElem_map] at hm'
        rcases hm' with ⟨q, -, hfq⟩
        dsimp only; rw [← hfq, hπ_out])
      right_inv := fun fbar ↦ funext fun j ↦ Subtype.ext (hπ_out _) }
  have hπ_prod : ∀ (M : List (Set (G ⧸ H)))
      (f : (j : Fin (M.map (fun Abar ↦ Quotient.out '' Abar)).length) →
        (M.map (fun Abar ↦ Quotient.out '' Abar))[j]),
      π (listFactorProd (M.map (fun Abar ↦ Quotient.out '' Abar)) f) =
        listFactorProd M (liftFn f) := by
    intro M f
    rw [listFactorProd_def, listFactorProd_def, map_list_prod]
    congr 1
    apply List.ext_getElem (by simp)
    intro k hk1 _
    simp [liftFn]
  let M₁ := L₁.map (fun Abar ↦ Quotient.out '' Abar)
  let M₂ := L₂.map (fun Abar ↦ Quotient.out '' Abar)
  let eDom : ((i : Fin (M₁ ++ (H : Set G) :: M₂).length) → (M₁ ++ (H : Set G) :: M₂)[i]) ≃
      (((i : Fin M₁.length) → M₁[i]) × H × ((j : Fin M₂.length) → M₂[j])) :=
    (appendFactorEquiv M₁ ((H : Set G) :: M₂)).trans
      (Equiv.prodCongr (Equiv.refl _) ((appendFactorEquiv [(H : Set G)] M₂).trans
        (Equiv.prodCongr (singletonFactorEquiv (H : Set G)) (Equiv.refl _))))
  have heDom : ∀ p : ((i : Fin M₁.length) → M₁[i]) × H × ((j : Fin M₂.length) → M₂[j]),
      listFactorProd (M₁ ++ (H : Set G) :: M₂) (eDom.symm p) =
        listFactorProd M₁ p.1 * (p.2.1 : G) * listFactorProd M₂ p.2.2 := by
    intro ⟨f₁, h, f₂⟩
    change listFactorProd (M₁ ++ (H : Set G) :: M₂)
      ((appendFactorEquiv M₁ ((H : Set G) :: M₂)).symm
        (f₁, (appendFactorEquiv [(H : Set G)] M₂).symm
          ((singletonFactorEquiv (H : Set G)).symm h, f₂))) = _
    rw [listFactorProd_appendFactorEquiv_symm]
    dsimp only
    change listFactorProd M₁ f₁ * listFactorProd ([(H : Set G)] ++ M₂)
        ((appendFactorEquiv [(H : Set G)] M₂).symm
          ((singletonFactorEquiv (H : Set G)).symm h, f₂)) = _
    rw [listFactorProd_appendFactorEquiv_symm]
    dsimp only
    rw [listFactorProd_singletonFactorEquiv_symm, ← mul_assoc]
  rw [isListFactorization_iff] at hL ⊢
  rw [← Equiv.bijective_comp eDom.symm]
  refine ⟨?_, ?_⟩
  · rintro ⟨f₁, h₁, f₂⟩ ⟨f₁', h₁', f₂'⟩ heq
    rw [Function.comp_apply, Function.comp_apply, heDom, heDom] at heq
    have hπeq := congrArg π heq
    dsimp only at hπeq
    have hπ₁ : π (h₁ : G) = 1 := (QuotientGroup.eq_one_iff _).mpr h₁.2
    have hπ₁' : π (h₁' : G) = 1 := (QuotientGroup.eq_one_iff _).mpr h₁'.2
    rw [map_mul, map_mul, map_mul, map_mul, hπ₁, hπ₁', mul_one, mul_one,
      hπ_prod L₁ f₁, hπ_prod L₂ f₂, hπ_prod L₁ f₁', hπ_prod L₂ f₂'] at hπeq
    have hbar1 := listFactorProd_appendFactorEquiv_symm L₁ L₂ (liftFn f₁, liftFn f₂)
    have hbar2 := listFactorProd_appendFactorEquiv_symm L₁ L₂ (liftFn f₁', liftFn f₂')
    have hp := (appendFactorEquiv L₁ L₂).symm.injective
      (hL.1 (hbar1.trans (hπeq.trans hbar2.symm)))
    have hf1 := liftFn.injective (Prod.ext_iff.mp hp).1
    have hf2 := liftFn.injective (Prod.ext_iff.mp hp).2
    subst hf1 hf2
    dsimp only at heq
    exact Prod.ext rfl (Prod.ext (Subtype.ext (mul_left_cancel (mul_right_cancel heq))) rfl)
  · intro g
    obtain ⟨fbar, hfbar⟩ := hL.2 (π g)
    let p := appendFactorEquiv L₁ L₂ fbar
    let f₁ := liftFn.symm p.1; let f₂ := liftFn.symm p.2
    have hπprod : π (listFactorProd M₁ f₁ * listFactorProd M₂ f₂) = π g := by
      rw [map_mul, hπ_prod L₁ f₁, hπ_prod L₂ f₂, liftFn.apply_symm_apply, liftFn.apply_symm_apply]
      have : listFactorProd (L₁ ++ L₂) ((appendFactorEquiv L₁ L₂).symm p) = π g := by
        simpa [p] using hfbar
      rwa [listFactorProd_appendFactorEquiv_symm] at this
    have hmem : (listFactorProd M₁ f₁)⁻¹ * g * (listFactorProd M₂ f₂)⁻¹ ∈ H := by
      rw [← QuotientGroup.eq_one_iff]
      change π ((listFactorProd M₁ f₁)⁻¹ * g * (listFactorProd M₂ f₂)⁻¹) = 1
      rw [map_mul, map_mul, map_inv, map_inv, ← hπprod, map_mul]; group
    refine ⟨(f₁, ⟨_, hmem⟩, f₂), ?_⟩
    rw [Function.comp_apply, heDom]
    simp [mul_assoc]

private lemma list_insertIdx_eq_take_append_cons_drop {α : Type*} (l : List α) (a : α)
    (k : ℕ) (hk : k ≤ l.length) :
    l.insertIdx k a = l.take k ++ a :: l.drop k := by
  induction l generalizing k with
  | nil =>
    have hk0 : k = 0 := (by simpa using hk)
    subst hk0; simp
  | cons x l ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      congr 1; exact ih k' (by simpa using hk)

/-- Lifting a shape factorization of `G ⧸ H` along a finite normal subgroup `H ◁ G` inserts
`Nat.card H` at any position `i ≤ m.length`. -/
theorem HasShapeFactorization.insertIdx_card_of_normal {H : Subgroup G} [H.Normal] [Finite H]
    {m : List ℕ} (hm : HasShapeFactorization (G ⧸ H) m) {i : ℕ} (hi : i ≤ m.length) :
    HasShapeFactorization G (m.insertIdx i (Nat.card H)) := by
  rw [hasShapeFactorization_iff] at hm ⊢
  obtain ⟨Lbar, hLbar, hrel⟩ := hm
  let L : List (Set G) := Lbar.map (fun Abar ↦ Quotient.out '' Abar)
  have hlen : L.length = m.length := by simpa [L] using (List.forall₂_iff_get.mp hrel).1
  have hL_ins : L.insertIdx i (H : Set G) =
      (Lbar.take i).map (fun Abar ↦ Quotient.out '' Abar) ++ (H : Set G) ::
        (Lbar.drop i).map (fun Abar ↦ Quotient.out '' Abar) := by
    rw [list_insertIdx_eq_take_append_cons_drop L (H : Set G) i (hlen ▸ hi),
      List.map_take, List.map_drop]
  have hinj_out : Function.Injective (Quotient.out : G ⧸ H → G) := fun q₁ q₂ hq ↦ by
    simpa [QuotientGroup.out_eq'] using congrArg (QuotientGroup.mk' H) hq
  refine ⟨L.insertIdx i (H : Set G), hL_ins ▸ isListFactorization_insert_normal
    (by simpa [List.take_append_drop] using hLbar), ?_⟩
  have hL_rel : List.Forall₂ (fun A k ↦ A.Finite ∧ A.ncard = k) L m := by
    rw [List.forall₂_map_left_iff]
    exact hrel.imp fun Abar k ⟨hfin, hnc⟩ ↦
      ⟨hfin.image _, by rwa [_root_.Set.InjOn.ncard_image hinj_out.injOn]⟩
  rw [list_insertIdx_eq_take_append_cons_drop L (H : Set G) i (by omega),
    list_insertIdx_eq_take_append_cons_drop m (Nat.card H) i hi]
  exact List.rel_append (List.forall₂_take i hL_rel)
    (List.Forall₂.cons ⟨_root_.Set.toFinite (H : Set G), (Nat.card_coe_set_eq _).symm⟩
      (List.forall₂_drop i hL_rel))

private lemma hasShapeFactorization_of_subgroup_prime_index_head [Finite G] {H : Subgroup G}
    {p : ℕ} (hidx : H.index = p) (hp : p.Prime) (hH : IsMultifoldFactorizable H)
    {m : List ℕ} (hlen : 2 ≤ m.length) (hgt1 : ∀ x ∈ m, 1 < x) (hprod : m.prod = Nat.card G)
    (hdvd : p ∣ m.head!) :
    HasShapeFactorization G m := by
  rcases m with _ | ⟨a, m'⟩
  · simp at hlen
  simp only [List.head!_cons] at hdvd
  obtain ⟨q, rfl⟩ := hdvd
  have hm'_len : 1 ≤ m'.length := by simp at hlen; omega
  have hm'_gt1 : ∀ x ∈ m', 1 < x := fun x hx ↦ hgt1 x (List.mem_cons_of_mem _ hx)
  have hGcard : p * Nat.card H = p * q * m'.prod := by
    simpa [hidx, List.prod_cons] using H.index_mul_card.trans hprod.symm
  have hq_prod : q * m'.prod = Nat.card H :=
    (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [mul_assoc] using hGcard)).symm
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
    have := hgt1 (p * q) List.mem_cons_self; simp [hq0] at this
  rcases eq_or_lt_of_le (show 1 ≤ q from hq_pos) with hq_eq | hq1
  · rw [← hq_eq, one_mul] at hq_prod
    rw [← hq_eq, mul_one]
    have hHm' : HasShapeFactorization H m' := by
      rcases eq_or_lt_of_le hm'_len with h1 | h2
      · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp h1.symm
        simp only [List.prod_singleton] at hq_prod
        exact hq_prod ▸ hasShapeFactorization_singleton_card
      · exact (isMultifoldFactorizable_iff.mp hH) m'.length h2 m' rfl hm'_gt1 hq_prod
    exact hidx ▸ hHm'.cons_index
  · have hHm' : HasShapeFactorization H (q :: m') :=
      (isMultifoldFactorizable_iff.mp hH) (q :: m').length (by simp; omega) (q :: m') rfl
        (List.forall_mem_cons.mpr ⟨hq1, hm'_gt1⟩) hq_prod
    exact HasShapeFactorization.coalesce_pair (m₁ := []) (hidx ▸ hHm'.cons_index)

/-- **Sharp prime-index reduction theorem**: if `H ≤ G` has prime index `p` in a finite group `G`
and `H` is multifold-factorizable, then every shape `m` of length `≥ 2` with entries `> 1` and
product `Nat.card G` such that `p ∣ m.head!` or `p ∣ m.getLast!` is realized in `G`. (Sharp: `A_4`
has a normal subgroup `V_4` of prime index `3` yet no `(2, 3, 2)`-factorization.) -/
theorem HasShapeFactorization.of_subgroup_prime_index [Finite G] {H : Subgroup G} {p : ℕ}
    (hidx : H.index = p) (hp : p.Prime) (hH : IsMultifoldFactorizable H)
    {m : List ℕ} (hlen : 2 ≤ m.length) (hgt1 : ∀ x ∈ m, 1 < x) (hprod : m.prod = Nat.card G)
    (hbound : p ∣ m.head! ∨ p ∣ m.getLast!) :
    HasShapeFactorization G m := by
  rcases hbound with hhead | hlast
  · exact hasShapeFactorization_of_subgroup_prime_index_head hidx hp hH hlen hgt1 hprod hhead
  · have hhead_rev : p ∣ m.reverse.head! := by
      induction m using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton l x => simpa using hlast
    exact hasShapeFactorization_reverse_iff.mp
      (hasShapeFactorization_of_subgroup_prime_index_head hidx hp hH (by simpa using hlen)
        (fun x hx ↦ hgt1 x (List.mem_reverse.mp hx)) (by simpa [List.prod_reverse] using hprod)
        hhead_rev)

/-- Prime-entries specialization of
`PaperLib.Group.HasShapeFactorization.of_subgroup_prime_index`. -/
theorem HasShapeFactorization.of_subgroup_prime_index_of_primes [Finite G] {H : Subgroup G} {p : ℕ}
    (hidx : H.index = p) (hp : p.Prime) (hH : IsMultifoldFactorizable H)
    {m : List ℕ} (hlen : 2 ≤ m.length) (hprime : ∀ x ∈ m, x.Prime) (hprod : m.prod = Nat.card G)
    (hbound : m.head! = p ∨ m.getLast! = p) :
    HasShapeFactorization G m :=
  HasShapeFactorization.of_subgroup_prime_index hidx hp hH hlen
    (fun x hx ↦ (hprime x hx).one_lt) hprod
    (hbound.imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h]))

private lemma prime_of_mem_of_sum_cardFactors_eq_length {m : List ℕ}
    (hgt1 : ∀ x ∈ m, 1 < x) (hsum : (m.map (fun x ↦ Ω x)).sum = m.length) :
    ∀ x ∈ m, x.Prime := by
  induction m with
  | nil => intro _ hx; simp at hx
  | cons a l ih =>
    have ha1 : 1 ≤ Ω a :=
      ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (hgt1 a List.mem_cons_self)
    have hl_le : l.length ≤ (l.map (fun x ↦ Ω x)).sum := by
      have hl1 : ∀ x ∈ l, 1 ≤ Ω x := fun x hx ↦
        ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (hgt1 x (List.mem_cons_of_mem _ hx))
      clear ih hsum hgt1 ha1
      induction l with
      | nil => simp
      | cons b t iht =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := hl1 b List.mem_cons_self
        have := iht (fun x hx ↦ hl1 x (List.mem_cons_of_mem _ hx))
        omega
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have ha_eq : Ω a = 1 := by omega
    have hl_eq : (l.map (fun x ↦ Ω x)).sum = l.length := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxl
    · exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp ha_eq
    · exact ih (fun y hy ↦ hgt1 y (List.mem_cons_of_mem _ hy)) hl_eq x hxl

/-- **Prime-order normal extension**: if `N ◁ G` has prime order and `G ⧸ N` is
multifold-factorizable, then `G` is multifold-factorizable. -/
theorem IsMultifoldFactorizable.of_normal_prime_card [Finite G] (N : Subgroup G) [N.Normal]
    (hNp : (Nat.card N).Prime) (hQ : IsMultifoldFactorizable (G ⧸ N)) :
    IsMultifoldFactorizable G := by
  refine IsMultifoldFactorizable.of_isKFactorizable_cardFactors ?_
  rw [isKFactorizable_iff]
  intro m hm_len hm_gt1 hm_prod
  have hsum := cardFactors_list_prod fun y hy ↦
    Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hm_gt1 y hy))
  rw [hm_prod, ← hm_len] at hsum
  have hm_prime := prime_of_mem_of_sum_cardFactors_eq_length hm_gt1 hsum.symm
  have hdvd : Nat.card N ∣ m.prod := hm_prod ▸ Subgroup.card_subgroup_dvd_card N
  have hex_dvd : ∃ x ∈ m, Nat.card N ∣ x := by
    clear hm_len hm_gt1 hm_prod hm_prime hsum
    induction m with
    | nil =>
      simp only [List.prod_nil] at hdvd
      exact absurd (Nat.dvd_one.mp hdvd) hNp.ne_one
    | cons a l ih =>
      rw [List.prod_cons] at hdvd
      rcases hNp.dvd_mul.mp hdvd with h1 | h2
      · exact ⟨a, List.mem_cons_self, h1⟩
      · obtain ⟨x, hx, hdx⟩ := ih h2
        exact ⟨x, List.mem_cons_of_mem _ hx, hdx⟩
  obtain ⟨x, hx_mem, hx_dvd⟩ := hex_dvd
  obtain ⟨p_idx, hp_lt, rfl⟩ := List.mem_iff_getElem.mp hx_mem
  have hp_eq : m[p_idx] = Nat.card N :=
    ((Nat.dvd_prime (hm_prime _ (List.getElem_mem hp_lt))).mp hx_dvd).resolve_left
      hNp.ne_one |>.symm
  let m' := m.eraseIdx p_idx
  have hm_eq : m'.insertIdx p_idx (Nat.card N) = m :=
    hp_eq ▸ List.insertIdx_eraseIdx_getElem hp_lt
  have hm'_len : p_idx ≤ m'.length := by
    have hlen_m' : m'.length = m.length - 1 := List.length_eraseIdx_of_lt hp_lt
    dsimp only [m'] at hlen_m' ⊢; omega
  have hm'_gt1 : ∀ x ∈ m', 1 < x := fun x hx ↦ hm_gt1 x (List.eraseIdx_subset hx)
  have hm'_prod : m'.prod = Nat.card (G ⧸ N) := by
    have hmul : m[p_idx] * m'.prod = m.prod :=
      (List.getElem_cons_eraseIdx_perm hp_lt).prod_eq
    have hcardG := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [hp_eq, hm_prod] at hmul
    exact Nat.eq_of_mul_eq_mul_left hNp.pos (hmul.trans (by rw [mul_comm]; exact hcardG))
  have hm' : HasShapeFactorization (G ⧸ N) m' := by
    by_cases h0 : m'.length = 0
    · have hm'_nil : m' = [] := List.length_eq_zero_iff.mp h0
      have hsub : Subsingleton (G ⧸ N) :=
        Finite.card_le_one_iff_subsingleton.mp (by simpa [hm'_nil] using hm'_prod.symm.le)
      rw [hm'_nil]
      exact hasShapeFactorization_nil
    · by_cases h1 : m'.length = 1
      · obtain ⟨y, hm'_s⟩ := List.length_eq_one_iff.mp h1
        rw [hm'_s] at hm'_prod ⊢
        simp only [List.prod_singleton] at hm'_prod
        exact hm'_prod ▸ hasShapeFactorization_singleton_card
      · exact (isMultifoldFactorizable_iff.mp hQ) m'.length (by omega) m' rfl hm'_gt1 hm'_prod
  rw [← hm_eq]
  exact hm'.insertIdx_card_of_normal hm'_len

/-! ### 2. Closure Divisibility, Even-Order Pairs, and Normalization -/

/-- **Head closure divisibility**: if `A :: L` is a subset factorization of `G`, then `A.ncard`
divides `Nat.card (Subgroup.closure A)`. -/
theorem IsListFactorization.head_ncard_dvd_card_closure {A : Set G} {L : List (Set G)}
    (h : IsListFactorization G (A :: L)) :
    A.ncard ∣ Nat.card (Subgroup.closure A) := by
  rw [isListFactorization_iff, ← Equiv.bijective_comp (consFactorEquiv A L).symm] at h
  let H := Subgroup.closure A
  let F := {f : (i : Fin L.length) → L[i] // listFactorProd L f ∈ H}
  let φ : A × F → H := fun p ↦ ⟨(p.1 : G) * listFactorProd L p.2.1,
    H.mul_mem (Subgroup.subset_closure p.1.2) p.2.2⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun p₁ p₂ hp ↦ ?_, fun x ↦ ?_⟩
    · have hp' : (listFactorProd (A :: L) ∘ (consFactorEquiv A L).symm) (p₁.1, p₁.2.1) =
          (listFactorProd (A :: L) ∘ (consFactorEquiv A L).symm) (p₂.1, p₂.2.1) := by
        simp only [Function.comp_apply, listFactorProd_consFactorEquiv_symm]
        exact congrArg Subtype.val hp
      have heq := h.1 hp'
      exact Prod.ext (Prod.ext_iff.mp heq).1 (Subtype.ext (Prod.ext_iff.mp heq).2)
    · obtain ⟨⟨a, f⟩, hf⟩ := h.2 (x : G)
      simp only [Function.comp_apply, listFactorProd_consFactorEquiv_symm] at hf
      have hfH : listFactorProd L f ∈ H := by
        have heq : listFactorProd L f = (a : G)⁻¹ * (x : G) := eq_inv_mul_iff_mul_eq.mpr hf
        exact heq ▸ H.mul_mem (H.inv_mem (Subgroup.subset_closure a.2)) x.2
      exact ⟨(a, ⟨f, hfH⟩), Subtype.ext hf⟩
  have hcard := Nat.card_congr (Equiv.ofBijective φ hbij)
  rw [Nat.card_prod, Nat.card_coe_set_eq] at hcard
  exact ⟨Nat.card F, hcard.symm⟩

/-- **Tail closure divisibility**: if `L ++ [B]` is a subset factorization of `G`, then `B.ncard`
divides `Nat.card (Subgroup.closure B)`. -/
theorem IsListFactorization.getLast_ncard_dvd_card_closure {L : List (Set G)}
    {B : Set G} (h : IsListFactorization G (L ++ [B])) :
    B.ncard ∣ Nat.card (Subgroup.closure B) := by
  have hrev : (L ++ [B]).reverse.map (fun A ↦ A⁻¹) = B⁻¹ :: (L.reverse.map (fun A ↦ A⁻¹)) := by simp
  have h1 := (hrev ▸ h.reverse_inv).head_ncard_dvd_card_closure
  have hcl : Subgroup.closure (B⁻¹) = Subgroup.closure B := by
    apply le_antisymm <;> rw [Subgroup.closure_le] <;> intro x hx
    · have : x⁻¹ ∈ Subgroup.closure B := Subgroup.subset_closure (by simpa using hx)
      simpa using Subgroup.inv_mem _ this
    · have : x⁻¹ ∈ Subgroup.closure (B⁻¹) := Subgroup.subset_closure (by simpa using hx)
      simpa using Subgroup.inv_mem _ this
  have hnc : (B⁻¹).ncard = B.ncard := by
    rw [← _root_.Set.image_inv_eq_inv, _root_.Set.InjOn.ncard_image inv_injective.injOn]
  rwa [hcl, hnc] at h1

private lemma isListFactorization_cons_left_mul {a : G} {A : Set G} {L : List (Set G)}
    (h : IsListFactorization G (A :: L)) :
    IsListFactorization G (((fun x ↦ a * x) '' A) :: L) := by
  let A' := (fun x ↦ a * x) '' A
  let φA : A' ≃ A :=
    { toFun := fun x ↦ ⟨a⁻¹ * x.1, by rcases x.2 with ⟨y, hy, hxy⟩; simpa [← hxy] using hy⟩
      invFun := fun y ↦ ⟨a * y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  have hcomp : listFactorProd (A' :: L) ∘ (consFactorEquiv A' L).symm =
      Equiv.mulLeft a ∘ (listFactorProd (A :: L) ∘ (consFactorEquiv A L).symm) ∘
        (φA.prodCongr (Equiv.refl _)) := by
    ext ⟨x, f⟩
    change (listFactorProd (A' :: L) ((consFactorEquiv A' L).symm (x, f))) =
      a * listFactorProd (A :: L) ((consFactorEquiv A L).symm (φA x, f))
    rw [listFactorProd_consFactorEquiv_symm, listFactorProd_consFactorEquiv_symm]
    simp [φA, mul_assoc]
  rw [isListFactorization_iff] at h ⊢
  rw [← Equiv.bijective_comp (consFactorEquiv A' L).symm, hcomp]
  rw [← Equiv.bijective_comp (consFactorEquiv A L).symm] at h
  exact (Equiv.mulLeft a).bijective.comp (h.comp (φA.prodCongr (Equiv.refl _)).bijective)

/-- **Even-order head-pair constraint**: if `{a, b} :: L` is a subset factorization of a group `G`
with `a ≠ b`, then `orderOf (a⁻¹ * b)` is even (so in particular `0` if infinite order). -/
theorem IsListFactorization.even_orderOf_head_pair {a b : G} {L : List (Set G)}
    (h : IsListFactorization G ({a, b} :: L)) (hab : a ≠ b) :
    Even (orderOf (a⁻¹ * b)) := by
  have himg : (fun x ↦ a⁻¹ * x) '' ({a, b} : Set G) = {1, a⁻¹ * b} := by ext x; simp [or_comm]
  have h' : IsListFactorization G ({1, a⁻¹ * b} :: L) :=
    himg ▸ isListFactorization_cons_left_mul (a := a⁻¹) h
  have hdvd := h'.head_ncard_dvd_card_closure
  have hne : (1 : G) ≠ a⁻¹ * b := fun heq ↦ hab (by simpa using congrArg (a * ·) heq)
  have hnc : ({1, a⁻¹ * b} : Set G).ncard = 2 := _root_.Set.ncard_pair hne
  have hcl : Subgroup.closure ({1, a⁻¹ * b} : Set G) = Subgroup.zpowers (a⁻¹ * b) := by
    rw [_root_.Set.insert_eq, Subgroup.closure_union, Subgroup.closure_singleton_one, bot_sup_eq,
      Subgroup.zpowers_eq_closure]
  rw [hnc, hcl, Nat.card_zpowers] at hdvd
  exact even_iff_two_dvd.mpr hdvd

/-- **Even-order tail-pair constraint**: if `L ++ [{a, b}]` is a subset factorization of a group `G`
with `a ≠ b`, then `orderOf (a * b⁻¹)` is even. -/
theorem IsListFactorization.even_orderOf_getLast_pair {L : List (Set G)} {a b : G}
    (h : IsListFactorization G (L ++ [{a, b}])) (hab : a ≠ b) :
    Even (orderOf (a * b⁻¹)) := by
  have hrev : (L ++ [{a, b}]).reverse.map (fun A ↦ A⁻¹) =
      ({a⁻¹, b⁻¹} : Set G) :: (L.reverse.map (fun A ↦ A⁻¹)) := by simp
  have hev := (hrev ▸ h.reverse_inv).even_orderOf_head_pair (inv_injective.ne hab)
  simpa using hev

/-- **Identity normalization (subset form)**: any subset factorization `L` of `G` shifts to a
subset factorization `L'` of the same length with `1 ∈ A` for every `A ∈ L'`. -/
theorem IsListFactorization.exists_one_mem {L : List (Set G)} (hL : IsListFactorization G L) :
    ∃ L' : List (Set G),
      IsListFactorization G L' ∧
      (∀ A ∈ L', (1 : G) ∈ A) ∧
      List.Forall₂ (fun A B ↦ ∃ l r : G, B = (fun x ↦ l * x * r) '' A) L L' := by
  obtain ⟨L', hL', hsub, hshift⟩ :=
    (Set.isSubsetFactorizationOn_univ_iff.mpr hL).exists_subset_one_mem trivial
  exact ⟨L', Set.isSubsetFactorizationOn_univ_iff.mp hL', fun A hA ↦ (hsub A hA).2, hshift⟩

/-- **Identity normalization (shape form)**: any realized shape `m` of `G` is realized by a list of
finite subsets each containing `1`. -/
theorem HasShapeFactorization.exists_one_mem {m : List ℕ} (hm : HasShapeFactorization G m) :
    ∃ L : List (Set G),
      IsListFactorization G L ∧
      List.Forall₂ (fun A k ↦ A.Finite ∧ A.ncard = k) L m ∧
      ∀ A ∈ L, (1 : G) ∈ A := by
  rw [hasShapeFactorization_iff] at hm
  obtain ⟨L, hL, hrel⟩ := hm
  obtain ⟨L', hL', h1, hshift⟩ := hL.exists_one_mem
  refine ⟨L', hL', ?_, h1⟩
  rw [List.forall₂_iff_get]
  have hsg := List.forall₂_iff_get.mp hshift; have hrg := List.forall₂_iff_get.mp hrel
  simp only [List.get_eq_getElem] at hsg hrg ⊢
  refine ⟨hsg.1.symm.trans hrg.1, fun i hi1 hi2 ↦ ?_⟩
  obtain ⟨l, r, hB⟩ := hsg.2 i (by omega) hi1
  have hinj : Function.Injective (fun x : G ↦ l * x * r) := fun x y hxy ↦
    mul_left_cancel (mul_right_cancel hxy)
  obtain ⟨hAfin, hAnc⟩ := hrg.2 i (by omega) hi2
  rw [hB]
  exact ⟨hAfin.image _, by rw [← hAnc, _root_.Set.InjOn.ncard_image hinj.injOn]⟩

end Reductions

end Group

/-! ### 3. Domain-Authentic Witnesses -/

section Witnesses

/-- Every finite cyclic group is multifold-factorizable. -/
theorem IsCyclic.isMultifoldFactorizable {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    Group.IsMultifoldFactorizable G := by
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K] [IsCyclic K],
      Nat.card K = c → Group.IsMultifoldFactorizable K from
    this (Nat.card G) G rfl
  intro c; induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro K _ _ _ hc
    by_cases hsub : Subsingleton K
    · rw [Group.isMultifoldFactorizable_iff]; intro k hk
      rw [Group.isKFactorizable_iff]; intro m hm_len hm_gt1 hm_prod
      have hcard1 : Nat.card K = 1 := Nat.card_unique
      rcases m with _ | ⟨a, _ | ⟨b, m'⟩⟩ <;>
        simp only [List.length_nil, List.length_cons] at hm_len
      · omega
      · omega
      · have ha : 1 < a := hm_gt1 a List.mem_cons_self
        have hb : 1 < b := hm_gt1 b (List.mem_cons_of_mem _ List.mem_cons_self)
        have hm'_pos : 1 ≤ m'.prod := Nat.pos_of_ne_zero (List.prod_ne_zero fun h0 ↦ by
          have := hm_gt1 0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h0)); omega)
        have hbm : 2 ≤ b * m'.prod := by nlinarith
        simp only [List.prod_cons, hcard1] at hm_prod
        nlinarith
    have hnt : Nontrivial K := not_subsingleton_iff_nontrivial.mp hsub
    have h1lt : 1 < Nat.card K := Finite.one_lt_card
    let p := (Nat.card K).minFac
    have hp : p.Prime := Nat.minFac_prime h1lt.ne'
    have hdvd : p ∣ Nat.card K := Nat.minFac_dvd (Nat.card K)
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
    let N : Subgroup K := Subgroup.zpowers (g ^ (Nat.card K / p))
    have : N.Normal := Subgroup.normal_of_isMulCommutative N
    have hN_card : Nat.card N = p := by
      rw [Nat.card_zpowers, ← hg, orderOf_pow_orderOf_div (orderOf_pos g).ne' (hg ▸ hdvd)]
    have hlt_c : Nat.card (K ⧸ N) < c := by
      rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
      exact lt_mul_of_one_lt_right Nat.card_pos (hN_card ▸ hp.one_lt)
    have : IsCyclic (K ⧸ N) := isCyclic_of_surjective _ (QuotientGroup.mk'_surjective N)
    exact Group.IsMultifoldFactorizable.of_normal_prime_card N (hN_card ▸ hp)
      (ih _ hlt_c (K ⧸ N) rfl)

private theorem zmod_twelve_multifold_witness :
    let _ : Finite (Multiplicative (ZMod 12)) := Finite.of_equiv _ Multiplicative.toAdd.symm
    Nontrivial (Multiplicative (ZMod 12)) ∧
      Group.IsMultifoldFactorizable (Multiplicative (ZMod 12)) ∧
      Group.HasShapeFactorization (Multiplicative (ZMod 12)) [2, 3, 2] := by
  have : Finite (Multiplicative (ZMod 12)) := Finite.of_equiv _ Multiplicative.toAdd.symm
  have hntZ : Nontrivial (ZMod 12) := ⟨⟨1, 0, by decide⟩⟩
  have : Nontrivial (Multiplicative (ZMod 12)) :=
    Equiv.nontrivial (Multiplicative.toAdd : Multiplicative (ZMod 12) ≃ ZMod 12)
  have hm : Group.IsMultifoldFactorizable (Multiplicative (ZMod 12)) :=
    IsCyclic.isMultifoldFactorizable
  refine ⟨this, hm, hm 3 (by decide) [2, 3, 2] rfl (by decide) ?_⟩
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide

/-- Concrete non-abelian witness on `Equiv.Perm (Fin 3)` (`S_3` of order `6`):
multifold-factorizable via `alternatingGroup (Fin 3) ◁ S_3`, realizing shape `[2, 3]`. -/
theorem Equiv.Perm.isMultifoldFactorizable_fin_three :
    Nontrivial (_root_.Equiv.Perm (Fin 3)) ∧
      Group.IsMultifoldFactorizable (_root_.Equiv.Perm (Fin 3)) ∧
      Group.HasShapeFactorization (_root_.Equiv.Perm (Fin 3)) [2, 3] := by
  let N : Subgroup (_root_.Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  have hN_card : Nat.card N = 3 := by
    have := two_mul_nat_card_alternatingGroup (α := Fin 3)
    rw [Nat.card_perm, Nat.card_fin, show (3 : ℕ).factorial = 6 from rfl] at this
    dsimp only [N]
    omega
  have hQ_card : Nat.card (_root_.Equiv.Perm (Fin 3) ⧸ N) = 2 := by
    rw [← Subgroup.index_eq_card]; exact alternatingGroup.index_eq_two
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (_root_.Equiv.Perm (Fin 3) ⧸ N) := isCyclic_of_prime_card hQ_card
  have hm : Group.IsMultifoldFactorizable (_root_.Equiv.Perm (Fin 3)) :=
    Group.IsMultifoldFactorizable.of_normal_prime_card N (by rw [hN_card]; exact Nat.prime_three)
      IsCyclic.isMultifoldFactorizable
  refine ⟨inferInstance, hm, hm 2 (by decide) [2, 3] rfl (by decide) ?_⟩
  rw [Nat.card_perm, Nat.card_fin]; decide

/-- Concrete non-abelian witness on `DihedralGroup 4` (`D_8` of order `8`): multifold-factorizable
via its central involution `r 2`, realizing shape `[2, 2, 2]`. -/
theorem DihedralGroup.isMultifoldFactorizable_four :
    Nontrivial (_root_.DihedralGroup 4) ∧
      Group.IsMultifoldFactorizable (_root_.DihedralGroup 4) ∧
      Group.HasShapeFactorization (_root_.DihedralGroup 4) [2, 2, 2] := by
  let N : Subgroup (_root_.DihedralGroup 4) := Subgroup.zpowers (_root_.DihedralGroup.r 2)
  have hmemN : ∀ x : _root_.DihedralGroup 4, x ∈ N ↔ x = 1 ∨ x = _root_.DihedralGroup.r 2 :=
    fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hsq : (_root_.DihedralGroup.r 2 : _root_.DihedralGroup 4) ^ (2 : ℤ) = 1 := by decide
      rw [show k = 2 * (k / 2) + k % 2 by omega, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hr | hr <;> simp [hr]
    · rcases hx with rfl | rfl
      · exact N.one_mem
      · exact Subgroup.mem_zpowers _
  have hconjN : ∀ x y : _root_.DihedralGroup 4, (x = 1 ∨ x = _root_.DihedralGroup.r 2) →
      (y * x * y⁻¹ = 1 ∨ y * x * y⁻¹ = _root_.DihedralGroup.r 2) := by decide
  have hcommN : ∀ x y : _root_.DihedralGroup 4,
      x * y * x⁻¹ * y⁻¹ = 1 ∨ x * y * x⁻¹ * y⁻¹ = _root_.DihedralGroup.r 2 := by decide
  have hN_norm : N.Normal := ⟨fun x hx g ↦ (hmemN _).mpr (hconjN x g ((hmemN x).mp hx))⟩
  have hN_card : Nat.card N = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hQ_card : Nat.card (_root_.DihedralGroup 4 ⧸ N) = 4 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [hN_card, _root_.DihedralGroup.nat_card] at h; omega
  have hQ_comm : IsMulCommutative (_root_.DihedralGroup 4 ⧸ N) := ⟨⟨fun a b ↦ by
    induction a using QuotientGroup.induction_on with | H x =>
    induction b using QuotientGroup.induction_on with | H y =>
    apply QuotientGroup.eq.mpr
    exact (hmemN _).mpr (by simpa [mul_assoc] using hcommN y⁻¹ x⁻¹)⟩⟩
  let q : _root_.DihedralGroup 4 ⧸ N := (_root_.DihedralGroup.r 1 : _root_.DihedralGroup 4)
  have hq2 : q ^ 2 = 1 := by
    change QuotientGroup.mk ((_root_.DihedralGroup.r 1 : _root_.DihedralGroup 4) ^ 2) = 1
    rw [QuotientGroup.eq_one_iff, hmemN]; right; decide
  have hq1 : q ≠ 1 := fun h1 ↦ by
    have hmem := (QuotientGroup.eq_one_iff _).mp h1
    rcases (hmemN _).mp hmem with hr | hr <;> revert hr <;> decide
  let Mbar : Subgroup (_root_.DihedralGroup 4 ⧸ N) := Subgroup.zpowers q
  have hMbar_norm : Mbar.Normal := Subgroup.normal_of_isMulCommutative Mbar
  have hMbar_card : Nat.card Mbar = 2 := by rw [Nat.card_zpowers]; exact orderOf_eq_prime hq2 hq1
  have hQ2_card : Nat.card ((_root_.DihedralGroup 4 ⧸ N) ⧸ Mbar) = 2 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Mbar
    rw [hMbar_card, hQ_card] at h; omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic ((_root_.DihedralGroup 4 ⧸ N) ⧸ Mbar) := isCyclic_of_prime_card hQ2_card
  have hQ_mult : Group.IsMultifoldFactorizable (_root_.DihedralGroup 4 ⧸ N) :=
    Group.IsMultifoldFactorizable.of_normal_prime_card Mbar
      (hMbar_card ▸ Nat.prime_two) IsCyclic.isMultifoldFactorizable
  have hm : Group.IsMultifoldFactorizable (_root_.DihedralGroup 4) :=
    Group.IsMultifoldFactorizable.of_normal_prime_card N (hN_card ▸ Nat.prime_two) hQ_mult
  refine ⟨inferInstance, hm, hm 3 (by decide) [2, 2, 2] rfl (by decide) ?_⟩
  rw [_root_.DihedralGroup.nat_card]; decide

end Witnesses

end PaperLib
