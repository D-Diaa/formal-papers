module

public import PaperLib.GroupTheory.Finite.SubsetFactorization.Basic
public import PaperLib.GroupTheory.Nilpotent.FiniteSupersolvable

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import PaperLib.GroupTheory.Finite.SubsetFactorization.Reduction
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Supersolvable Families, Non-Supersolvable Landscapes (`A_4`, `S_4`, `A_5`, `S_5`), and Conjectures

This module develops the structural classification of multifold subset factorizations across group
classes, establishes the sharp dichotomy among alternating and symmetric groups of degrees `4` and
`5`, and formulates pure `Prop` definitions of open subset-factorization conjectures, all proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Supersolvable and nilpotent families**:
   - `PaperLib.Group.IsSupersolvable.isMultifoldFactorizable`: every finite supersolvable group is
     multifold-factorizable, with corollaries for finite nilpotent groups, `p`-groups, abelian
     groups, `Z`-groups, dihedral groups (`PaperLib.DihedralGroup.instIsSupersolvable`,
     `PaperLib.DihedralGroup.isMultifoldFactorizable`), and generalized quaternion groups
     (`PaperLib.QuaternionGroup.isMultifoldFactorizable`).
2. **Sharp `A_4` vs. `S_4` dichotomy**:
   - `PaperLib.alternatingGroup.not_hasShapeFactorization_fin_four_two_three_two`: `A_4` has no
     `[2, 3, 2]` factorization (hence is not `3`-factorizable or multifold-factorizable), yet IS
     `2`-factorizable (`PaperLib.alternatingGroup.isTwoFactorizable_fin_four`).
   - `PaperLib.Equiv.Perm.isMultifoldFactorizable_fin_four`: `S_4` (solvable, non-supersolvable,
     order `24`) IS multifold-factorizable, combining prime-index reduction from a Sylow
     `2`-subgroup of order `8` with an explicit `[2, 3, 2, 2]` coset factorization.
3. **Sharp `A_5` vs. `S_5` dichotomy**:
   - `PaperLib.alternatingGroup.not_hasShapeFactorization_fin_five_two_fifteen_two`: `A_5` (simple,
     order `60`) has no `[2, 15, 2]` factorization (nor `[2, 3, 5, 2]` or `[2, 5, 3, 2]`), proved
     via cycle-type characterization and conjugate-involution obstruction, yet `A_5` IS
     `2`-factorizable (`PaperLib.alternatingGroup.isTwoFactorizable_fin_five`) and realizes `10` of
     the `12` prime `4`-shapes (`[2, 2, 3, 5]`, `[2, 3, 2, 5]`, `[3, 2, 2, 5]`, `[2, 5, 2, 3]`,
     `[2, 2, 5, 3]` and their reversals).
   - `PaperLib.Equiv.Perm.isMultifoldFactorizable_fin_five`: `S_5` (unsolvable, order `120`) IS
     multifold-factorizable, lifting the `10` realized `4`-shapes of `A_5` (index `2`) together with
     `S_4 ≤ S_5` (index `5`) to realize all `20` prime `5`-shapes of `120`.
4. **Open conjectures (pure `Prop` definitions, zero `axiom`/`sorry`)**:
   - `PaperLib.Group.TwoFactorizationConjecture`,
     `PaperLib.Group.SimpleGroupTwoFactorizationConjecture`, and
     `PaperLib.Group.SymmetricGroupMultifoldConjecture` with `_def`, `@[grind =] _iff_perm`, and
     universe-polymorphic `_iff.{u}` characterizations, plus conditional implications and
     unconditional refutations of naive universal `3`-factorization
     (`PaperLib.Group.not_forall_isThreeFactorizable`) and simple-group `3`-factorization
     (`PaperLib.Group.not_forall_simple_isThreeFactorizable`).

## Main definitions

- `PaperLib.Group.TwoFactorizationConjecture`,
  `PaperLib.Group.SimpleGroupTwoFactorizationConjecture`,
  `PaperLib.Group.SymmetricGroupMultifoldConjecture`.

## Main results

- `PaperLib.Group.IsSupersolvable.isMultifoldFactorizable`,
  `PaperLib.Group.isMultifoldFactorizable_of_isNilpotent`,
  `PaperLib.IsPGroup.isMultifoldFactorizable`,
  `PaperLib.Group.isMultifoldFactorizable_of_isMulCommutative`,
  `PaperLib.IsZGroup.isMultifoldFactorizable`, `PaperLib.DihedralGroup.instIsSupersolvable`,
  `PaperLib.DihedralGroup.isMultifoldFactorizable`,
  `PaperLib.QuaternionGroup.isMultifoldFactorizable`.
- `PaperLib.alternatingGroup.not_hasShapeFactorization_fin_four_two_three_two`,
  `PaperLib.alternatingGroup.not_isThreeFactorizable_fin_four`,
  `PaperLib.alternatingGroup.not_isMultifoldFactorizable_fin_four`,
  `PaperLib.alternatingGroup.isTwoFactorizable_fin_four`,
  `PaperLib.Equiv.Perm.isMultifoldFactorizable_fin_four`.
- `PaperLib.alternatingGroup.not_hasShapeFactorization_fin_five_two_fifteen_two`,
  `PaperLib.alternatingGroup.not_isThreeFactorizable_fin_five`,
  `PaperLib.alternatingGroup.not_isMultifoldFactorizable_fin_five`,
  `PaperLib.alternatingGroup.isTwoFactorizable_fin_five`,
  `PaperLib.alternatingGroup.hasShapeFactorization_fin_five_four_shapes`,
  `PaperLib.Equiv.Perm.isMultifoldFactorizable_fin_five`.
- `PaperLib.Group.TwoFactorizationConjecture.simpleGroupTwoFactorizationConjecture`,
  `PaperLib.Group.SymmetricGroupMultifoldConjecture.isKFactorizable`,
  `PaperLib.Group.not_forall_isThreeFactorizable`,
  `PaperLib.Group.not_forall_simple_isThreeFactorizable`.

## References

- S. Szabó and A. D. Sands, *Factoring Groups into Subsets*, Chapman and Hall/CRC, 2009,
  `doi:10.1201/9781420090475`.
- M. Kabenyuk, *Factorizations of simple groups of order 168 and 360*, `arXiv:2401.09306`, 2024.
-/

public section

open scoped Pointwise

namespace PaperLib

/-! ### 1. Supersolvable, Nilpotent, Abelian, Dihedral, and Quaternion Families -/

/-- **Supersolvable multifold factorization theorem**: every finite supersolvable group is
multifold-factorizable. -/
theorem Group.IsSupersolvable.isMultifoldFactorizable {G : Type*} [Group G] [Finite G]
    [_root_.Group.IsSupersolvable G] : Group.IsMultifoldFactorizable G := by
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K] [_root_.Group.IsSupersolvable K],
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
    obtain ⟨N, hN_norm, -, hNp⟩ :=
      _root_.Group.IsSupersolvable.exists_normal_le_prime_card (N := (⊤ : Subgroup K)) top_ne_bot
    have hlt_c : Nat.card (K ⧸ N) < c := by
      rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
      exact lt_mul_of_one_lt_right Nat.card_pos hNp.one_lt
    exact Group.IsMultifoldFactorizable.of_normal_prime_card N hNp (ih _ hlt_c (K ⧸ N) rfl)

/-- Every finite nilpotent group is multifold-factorizable. -/
theorem Group.isMultifoldFactorizable_of_isNilpotent {G : Type*} [Group G] [Finite G]
    [_root_.Group.IsNilpotent G] : Group.IsMultifoldFactorizable G := by
  have := _root_.Group.IsSupersolvable.of_finite_of_isNilpotent (G := G)
  exact Group.IsSupersolvable.isMultifoldFactorizable

/-- Every finite `p`-group is multifold-factorizable. -/
theorem IsPGroup.isMultifoldFactorizable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) : Group.IsMultifoldFactorizable G := by
  have := hG.isNilpotent
  exact Group.isMultifoldFactorizable_of_isNilpotent

/-- Every finite commutative (`IsMulCommutative`) group is multifold-factorizable. -/
theorem Group.isMultifoldFactorizable_of_isMulCommutative {G : Type*} [Group G] [Finite G]
    [IsMulCommutative G] : Group.IsMultifoldFactorizable G :=
  Group.isMultifoldFactorizable_of_isNilpotent

/-- Every finite `Z`-group (all Sylow subgroups cyclic) is multifold-factorizable. -/
theorem IsZGroup.isMultifoldFactorizable {G : Type*} [Group G] [Finite G] [IsZGroup G] :
    Group.IsMultifoldFactorizable G :=
  Group.IsSupersolvable.isMultifoldFactorizable

/-- Every dihedral group `DihedralGroup n` (`n : ℕ`) is supersolvable via its cyclic rotation
subgroup of index `2`. -/
instance DihedralGroup.instIsSupersolvable (n : ℕ) :
    _root_.Group.IsSupersolvable (DihedralGroup n) :=
  _root_.Group.IsSupersolvable.of_isCyclic_of_index_eq_two (TauCeti.index_dihedralRotations n)

/-- Every finite dihedral group `DihedralGroup n` (`[NeZero n]`) is multifold-factorizable. -/
theorem DihedralGroup.isMultifoldFactorizable (n : ℕ) [NeZero n] :
    Group.IsMultifoldFactorizable (DihedralGroup n) :=
  Group.IsSupersolvable.isMultifoldFactorizable

/-- Every finite generalized quaternion group `QuaternionGroup n` (`[NeZero n]`) is
multifold-factorizable. -/
theorem QuaternionGroup.isMultifoldFactorizable (n : ℕ) [NeZero n] :
    Group.IsMultifoldFactorizable (QuaternionGroup n) :=
  Group.IsSupersolvable.isMultifoldFactorizable

/-! ### 2. Pairwise Coset-Disjointness & Prime-Factorization Helpers -/

section WitnessHelper

private def listProdLists {G : Type*} [Group G] : List (List G) → List G
  | [] => [1]
  | l :: ls => l.flatMap (fun a ↦ (listProdLists ls).map (fun b ↦ a * b))

private lemma listProdLists_length {G : Type*} [Group G] (ls : List (List G)) :
    (listProdLists ls).length = (ls.map List.length).prod := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [listProdLists, List.length_flatMap, List.map_const', ih]

private lemma mem_listProd_of_mem_listProdLists {G : Type*} [Group G]
    (ls : List (List G)) {g : G} (hg : g ∈ listProdLists ls) :
    g ∈ (ls.map (fun l ↦ {x : G | x ∈ l})).prod := by
  induction ls generalizing g with
  | nil => simp only [listProdLists, List.mem_singleton] at hg; subst hg; simp
  | cons l ls ih =>
    simp only [listProdLists, List.mem_flatMap, List.mem_map] at hg
    rcases hg with ⟨a, ha, b, hb, rfl⟩
    simp only [List.map_cons, List.prod_cons]
    exact _root_.Set.mul_mem_mul ha (ih hb)

private lemma hasShapeFactorization_of_pairwise_cosets {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (ls : List (List G)) (hnodup_each : ∀ l ∈ ls, l.Nodup)
    (hcard : Nat.card H * (ls.map List.length).prod = Nat.card G)
    (hpair : (listProdLists ls).Pairwise (fun x y ↦ x⁻¹ * y ∉ H)) :
    Group.HasShapeFactorization G ((ls.map List.length) ++ [Nat.card H]) := by
  classical
  let L : List (Set G) := ls.map (fun l ↦ {x : G | x ∈ l})
  have hL_nc : L.map _root_.Set.ncard = ls.map List.length := by
    simp only [L, List.map_map]
    refine List.map_congr_left fun l hl ↦ ?_
    dsimp only [Function.comp_apply]
    have heq : {x : G | x ∈ l} = (l.toFinset : Set G) := by ext x; simp
    rw [heq, _root_.Set.ncard_coe_finset, List.toFinset_card_of_nodup (hnodup_each l hl)]
  have hfin : ∀ i : Fin L.length, (L[i]).Finite := fun _ ↦ _root_.Set.toFinite _
  have hcard' : Nat.card H * (L.map _root_.Set.ncard).prod = Nat.card G := by rwa [hL_nc]
  let qmap : G → G ⧸ H := QuotientGroup.mk
  have hnodup_q : ((listProdLists ls).map qmap).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hpair.imp fun {x y} hxy hqeq ↦ hxy (QuotientGroup.eq.mp hqeq)
  have hdom_card : Nat.card ((i : Fin L.length) → L[i]) = (ls.map List.length).prod := by
    rw [Nat.card_pi, ← hL_nc, ← List.prod_ofFn]
    congr 1; apply List.ext_getElem (by simp); intro i _ _; simp [_root_.Set.ncard_def]
  let fQ : ((i : Fin L.length) → L[i]) → G ⧸ H := fun f ↦ qmap (Group.listFactorProd L f)
  have hcod_sub :
      (((listProdLists ls).map qmap).toFinset : Set (G ⧸ H)) ⊆ _root_.Set.range fQ := by
    intro q hq
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hq
    rcases hq with ⟨g, hg, rfl⟩
    have hgr : g ∈ _root_.Set.range (Group.listFactorProd L) := by
      rw [Group.range_listFactorProd]; exact mem_listProd_of_mem_listProdLists ls hg
    obtain ⟨f, rfl⟩ := hgr
    exact ⟨f, rfl⟩
  have hrange_ge : (ls.map List.length).prod ≤ (_root_.Set.range fQ).ncard := by
    have h1 := _root_.Set.ncard_le_ncard hcod_sub (_root_.Set.toFinite _)
    rwa [_root_.Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup_q, List.length_map,
      listProdLists_length] at h1
  have hinj_q : Function.Injective fQ := by
    let φ : ((i : Fin L.length) → L[i]) → _root_.Set.range fQ := fun f ↦ ⟨fQ f, f, rfl⟩
    have hsurj_φ : Function.Surjective φ := fun ⟨q, f, hf⟩ ↦ ⟨f, Subtype.ext hf⟩
    have hle_dom : (_root_.Set.range fQ).ncard ≤ Nat.card ((i : Fin L.length) → L[i]) := by
      rw [← Nat.card_coe_set_eq]; exact Nat.card_le_card_of_surjective φ hsurj_φ
    have heq_card : Nat.card ((i : Fin L.length) → L[i]) = Nat.card (_root_.Set.range fQ) := by
      rw [Nat.card_coe_set_eq]; omega
    have hbij_φ := (Nat.bijective_iff_surjective_and_card φ).mpr ⟨hsurj_φ, heq_card⟩
    exact fun f₁ f₂ heq ↦ hbij_φ.1 (Subtype.ext heq)
  have hfact :=
    Group.isListFactorization_append_subgroup_of_injective_quotient H hfin hcard' hinj_q
  refine ⟨L ++ [(H : Set G)], hfact, ?_⟩
  rw [← hL_nc]
  refine List.rel_append ?_
    (List.Forall₂.cons ⟨_root_.Set.toFinite _, (Nat.card_coe_set_eq _).symm⟩ List.Forall₂.nil)
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun _ _ ↦ ⟨_root_.Set.toFinite _, rfl⟩

private lemma cardFactors_eq_of_prime_prod {m : List ℕ} (hp : ∀ x ∈ m, x.Prime) :
    ArithmeticFunction.cardFactors m.prod = m.length := by
  induction m with
  | nil => simp
  | cons a l ih =>
    have ha := hp a List.mem_cons_self
    have hl_ne : l.prod ≠ 0 := List.prod_ne_zero fun h0 ↦
      (hp 0 (List.mem_cons_of_mem _ h0)).ne_zero rfl
    rw [List.prod_cons, ArithmeticFunction.cardFactors_mul ha.ne_zero hl_ne,
      ArithmeticFunction.cardFactors_apply_prime ha,
      ih (fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)), List.length_cons, add_comm]

private lemma cardFactors_list_prod_aux {m : List ℕ} (hpos : ∀ x ∈ m, x ≠ 0) :
    ArithmeticFunction.cardFactors m.prod = (m.map ArithmeticFunction.cardFactors).sum := by
  induction m with
  | nil => simp
  | cons a l ih =>
    have ha : a ≠ 0 := hpos a List.mem_cons_self
    have hl : l.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ hpos 0 (List.mem_cons_of_mem _ h0) rfl
    rw [List.prod_cons, List.map_cons, List.sum_cons,
      ArithmeticFunction.cardFactors_mul ha hl,
      ih (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))]

private lemma prime_of_cardFactors_list {m : List ℕ} (hgt1 : ∀ x ∈ m, 1 < x)
    (hlen : m.length = ArithmeticFunction.cardFactors m.prod) :
    ∀ x ∈ m, x.Prime := by
  have hsum := cardFactors_list_prod_aux
    (fun x hx ↦ Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hgt1 x hx)))
  rw [← hlen] at hsum; clear hlen
  induction m with
  | nil => intro _ hx; simp at hx
  | cons a l ih =>
    have ha1 : 1 ≤ ArithmeticFunction.cardFactors a :=
      ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (hgt1 a List.mem_cons_self)
    have hl_le : l.length ≤ (l.map ArithmeticFunction.cardFactors).sum := by
      have hl1 : ∀ x ∈ l, 1 ≤ ArithmeticFunction.cardFactors x := fun x hx ↦
        ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (hgt1 x (List.mem_cons_of_mem _ hx))
      clear ih hsum hgt1 ha1
      induction l with
      | nil => simp
      | cons b t iht =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := hl1 b List.mem_cons_self
        have := iht (fun x hx ↦ hl1 x (List.mem_cons_of_mem _ hx)); omega
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have ha_eq : ArithmeticFunction.cardFactors a = 1 := by omega
    have hl_eq : l.length = (l.map ArithmeticFunction.cardFactors).sum := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxl
    · exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp ha_eq
    · exact ih (fun y hy ↦ hgt1 y (List.mem_cons_of_mem _ hy)) hl_eq x hxl

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) :
    _root_.Equiv.Perm α ≃* _root_.Equiv.Perm β where
  toEquiv := _root_.Equiv.permCongr e
  map_mul' σ τ := by ext x; simp [_root_.Equiv.permCongr_apply]

/-- Common obstruction engine: if `G` is a finite group in which every element of even order is an
involution and all involutions are conjugate in `G`, then `G` admits no `[2, m, 2]` subset
factorization. -/
private lemma not_hasShapeFactorization_two_mid_two {G : Type*} [Group G] [Finite G] {m : ℕ}
    (heven_inv : ∀ x : G, Even (orderOf x) → x ^ 2 = 1 ∧ x ≠ 1)
    (hconj_inv : ∀ a c : G, a ^ 2 = 1 → a ≠ 1 → c ^ 2 = 1 → c ≠ 1 → ∃ g : G, g⁻¹ * a * g = c) :
    ¬ Group.HasShapeFactorization G [2, m, 2] := by
  intro hshape
  obtain ⟨L, hfact, hrel, h1⟩ := hshape.exists_one_mem
  have hlen : L.length = 3 := (List.forall₂_iff_get.mp hrel).1
  rcases L with _ | ⟨A, _ | ⟨B, _ | ⟨C, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hA_nc : A.ncard = 2 := by cases hrel with | cons hA _ => exact hA.2
    have hC_nc : C.ncard = 2 := by
      cases hrel with
      | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons hC _ => exact hC.2
    have h1A : (1 : G) ∈ A := h1 A List.mem_cons_self
    have h1C : (1 : G) ∈ C :=
      h1 C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨a, haA, ha1⟩ : ∃ a ∈ A, a ≠ 1 := by
      by_contra! hsub
      have := _root_.Set.ncard_le_ncard (show A ⊆ {1} from fun x hx ↦ hsub x hx)
        (_root_.Set.toFinite _)
      rw [hA_nc, _root_.Set.ncard_singleton] at this; omega
    obtain ⟨c, hcC, hc1⟩ : ∃ c ∈ C, c ≠ 1 := by
      by_contra! hsub
      have := _root_.Set.ncard_le_ncard (show C ⊆ {1} from fun x hx ↦ hsub x hx)
        (_root_.Set.toFinite _)
      rw [hC_nc, _root_.Set.ncard_singleton] at this; omega
    have hA_eq : A = {1, a} := (_root_.Set.eq_of_subset_of_ncard_le
      (fun x hx ↦ by rcases hx with rfl | rfl <;> assumption)
      (by rw [hA_nc, _root_.Set.ncard_pair ha1.symm]) (_root_.Set.toFinite _)).symm
    have hC_eq : C = {1, c} := (_root_.Set.eq_of_subset_of_ncard_le
      (fun x hx ↦ by rcases hx with rfl | rfl <;> assumption)
      (by rw [hC_nc, _root_.Set.ncard_pair hc1.symm]) (_root_.Set.toFinite _)).symm
    have ha_inv := heven_inv a (by
      have h' := (hA_eq ▸ hfact).even_orderOf_head_pair ha1.symm
      simpa using h')
    have hc_inv := heven_inv c (by
      have h' : Group.IsListFactorization G ([A, B] ++ [{c, 1}]) := by
        have hC' : C = {c, 1} := by rw [hC_eq, _root_.Set.pair_comm]
        simpa [hC'] using hfact
      simpa using h'.even_orderOf_getLast_pair hc1)
    obtain ⟨g, hg_ac⟩ := hconj_inv a c ha_inv.1 ha_inv.2 hc_inv.1 hc_inv.2
    have hg_univ : g ∈ A * B * C := by
      have huniv := hfact.listProd_eq_univ
      simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] at huniv
      exact huniv.symm ▸ trivial
    obtain ⟨ab, ⟨a', ha', b, hbB, rfl⟩, c', hc', habc⟩ := _root_.Set.mem_mul.mp hg_univ
    have ha'_comm : a' * a * a'⁻¹ = a := by
      rw [hA_eq] at ha'; rcases ha' with rfl | rfl <;> group
    have hc'_comm : c' * c * c'⁻¹ = c := by
      rw [hC_eq] at hc'; rcases hc' with rfl | rfl <;> group
    have hb_eq : b = a'⁻¹ * g * c'⁻¹ := by rw [← habc]; group
    have hbac : b⁻¹ * a * b = c := by
      calc b⁻¹ * a * b = (a'⁻¹ * g * c'⁻¹)⁻¹ * a * (a'⁻¹ * g * c'⁻¹) := by rw [hb_eq]
        _ = c' * (g⁻¹ * (a' * a * a'⁻¹) * g) * c'⁻¹ := by group
        _ = c' * c * c'⁻¹ := by rw [ha'_comm, hg_ac]
        _ = c := hc'_comm
    have hab_eq : (1 : G) * (b * c) = a * (b * 1) := by
      calc 1 * (b * c) = b * (b⁻¹ * a * b) := by rw [hbac, one_mul]
        _ = a * (b * 1) := by group
    rw [Group.isListFactorization_iff] at hfact
    let e := (Group.consFactorEquiv A [B, C]).trans
      (_root_.Equiv.prodCongr (_root_.Equiv.refl _) ((Group.consFactorEquiv B [C]).trans
        (_root_.Equiv.prodCongr (_root_.Equiv.refl _) (Group.singletonFactorEquiv C))))
    have hp12 : Group.listFactorProd [A, B, C] (e.symm (⟨1, h1A⟩, ⟨b, hbB⟩, ⟨c, hcC⟩)) =
        Group.listFactorProd [A, B, C] (e.symm (⟨a, haA⟩, ⟨b, hbB⟩, ⟨1, h1C⟩)) := by
      change Group.listFactorProd [A, B, C] ((Group.consFactorEquiv A [B, C]).symm
          (⟨1, h1A⟩, (Group.consFactorEquiv B [C]).symm
            (⟨b, hbB⟩, (Group.singletonFactorEquiv C).symm ⟨c, hcC⟩))) =
        Group.listFactorProd [A, B, C] ((Group.consFactorEquiv A [B, C]).symm
          (⟨a, haA⟩, (Group.consFactorEquiv B [C]).symm
            (⟨b, hbB⟩, (Group.singletonFactorEquiv C).symm ⟨1, h1C⟩)))
      rw [Group.listFactorProd_consFactorEquiv_symm, Group.listFactorProd_consFactorEquiv_symm,
        Group.listFactorProd_singletonFactorEquiv_symm, Group.listFactorProd_consFactorEquiv_symm,
        Group.listFactorProd_consFactorEquiv_symm, Group.listFactorProd_singletonFactorEquiv_symm]
      exact hab_eq
    exact ha1 (congrArg Subtype.val (Prod.ext_iff.mp (e.symm.injective (hfact.1 hp12))).1).symm
  · simp at hlen

end WitnessHelper

/-! ### 3. Sharp `A_4` vs. `S_4` Dichotomy -/

namespace alternatingGroup

/-- **`A_4` `[2, 3, 2]` obstruction**: `alternatingGroup (Fin 4)` (order `12`) admits no subset
factorization of shape `[2, 3, 2]`. -/
theorem not_hasShapeFactorization_fin_four_two_three_two :
    ¬ Group.HasShapeFactorization (alternatingGroup (Fin 4)) [2, 3, 2] := by
  refine not_hasShapeFactorization_two_mid_two ?_ ?_
  · intro x heven
    have hall : ∀ g : _root_.Equiv.Perm (Fin 4), _root_.Equiv.Perm.sign g = 1 →
        (g = 1 ∨ (g ^ 2 = 1 ∧ g ≠ 1) ∨ (g ^ 3 = 1 ∧ g ≠ 1)) := by decide
    rcases hall x.1 (_root_.Equiv.Perm.mem_alternatingGroup.mp x.2) with
        h1 | ⟨h2, hne⟩ | ⟨h3, _⟩
    · have hx1 : x = 1 := Subtype.ext h1; subst hx1; simp at heven
    · exact ⟨Subtype.ext h2, fun h ↦ hne (congrArg Subtype.val h)⟩
    · have hdvd : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one (Subtype.ext h3)
      obtain ⟨k, hk⟩ := heven; have : 2 ∣ 3 := dvd_trans ⟨k, by omega⟩ hdvd; omega
  · intro a c ha2 ha1 hc2 hc1
    let a₀ : _root_.Equiv.Perm (Fin 4) := _root_.Equiv.swap 0 1 * _root_.Equiv.swap 2 3
    have hconj_a₀ : ∀ u : _root_.Equiv.Perm (Fin 4),
        _root_.Equiv.Perm.sign u = 1 → u ^ 2 = 1 → u ≠ 1 →
        ∃ g : _root_.Equiv.Perm (Fin 4),
          _root_.Equiv.Perm.sign g = 1 ∧ g⁻¹ * a₀ * g = u := by decide
    obtain ⟨ga, hga_sgn, hga⟩ := hconj_a₀ a.1 (_root_.Equiv.Perm.mem_alternatingGroup.mp a.2)
      (congrArg Subtype.val ha2) (fun h ↦ ha1 (Subtype.ext h))
    obtain ⟨gc, hgc_sgn, hgc⟩ := hconj_a₀ c.1 (_root_.Equiv.Perm.mem_alternatingGroup.mp c.2)
      (congrArg Subtype.val hc2) (fun h ↦ hc1 (Subtype.ext h))
    refine ⟨⟨ga⁻¹ * gc,
      _root_.Equiv.Perm.mem_alternatingGroup.mpr (by simp [hga_sgn, hgc_sgn])⟩,
      Subtype.ext ?_⟩
    change (ga⁻¹ * gc)⁻¹ * a.1 * (ga⁻¹ * gc) = c.1; rw [← hga, ← hgc]; group

/-- `alternatingGroup (Fin 4)` is NOT `3`-factorizable. -/
theorem not_isThreeFactorizable_fin_four :
    ¬ Group.IsKFactorizable (alternatingGroup (Fin 4)) 3 := by
  intro h3
  have hcard : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have := two_mul_nat_card_alternatingGroup (α := Fin 4)
    rw [Nat.card_perm, Nat.card_fin, show (4 : ℕ).factorial = 24 from rfl] at this; omega
  exact not_hasShapeFactorization_fin_four_two_three_two
    ((Group.isKFactorizable_iff.mp h3) [2, 3, 2] rfl (by decide) (by rw [hcard]; decide))

/-- `alternatingGroup (Fin 4)` is NOT multifold-factorizable. -/
theorem not_isMultifoldFactorizable_fin_four :
    ¬ Group.IsMultifoldFactorizable (alternatingGroup (Fin 4)) := fun hm ↦
  not_isThreeFactorizable_fin_four (hm 3 (by decide))

/-- `alternatingGroup (Fin 4)` IS `2`-factorizable (`[2, 6]`, `[6, 2]`, `[3, 4]`, `[4, 3]`),
showing that `k = 3` is the sharp first failure of multifold factorizability on `A_4`. -/
theorem isTwoFactorizable_fin_four :
    Group.IsKFactorizable (alternatingGroup (Fin 4)) 2 := by
  have hcard : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have := two_mul_nat_card_alternatingGroup (α := Fin 4)
    rw [Nat.card_perm, Nat.card_fin, show (4 : ℕ).factorial = 24 from rfl] at this; omega
  let c₂ : alternatingGroup (Fin 4) :=
    ⟨_root_.Equiv.swap 0 1 * _root_.Equiv.swap 2 3,
      by rw [_root_.Equiv.Perm.mem_alternatingGroup]; decide⟩
  let c₃ : alternatingGroup (Fin 4) :=
    ⟨_root_.Equiv.swap 0 1 * _root_.Equiv.swap 1 2,
      by rw [_root_.Equiv.Perm.mem_alternatingGroup]; decide⟩
  let H₂ : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers c₂
  let H₃ : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers c₃
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hH₂_card : Nat.card H₂ = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hH₃_card : Nat.card H₃ = 3 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hH₂_idx : H₂.index = 6 := by have := H₂.index_mul_card; rw [hH₂_card, hcard] at this; omega
  have hH₃_idx : H₃.index = 4 := by have := H₃.index_mul_card; rw [hH₃_card, hcard] at this; omega
  have h26 : Group.HasShapeFactorization (alternatingGroup (Fin 4)) [2, 6] := by
    have h := (Group.hasShapeFactorization_singleton_card (G := H₂)).append_index
    rwa [hH₂_card, hH₂_idx] at h
  have h34 : Group.HasShapeFactorization (alternatingGroup (Fin 4)) [3, 4] := by
    have h := (Group.hasShapeFactorization_singleton_card (G := H₃)).append_index
    rwa [hH₃_card, hH₃_idx] at h
  rw [Group.isKFactorizable_iff, hcard]
  intro m hlen hgt1 hprod
  rcases m with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp only [List.length_nil, List.length_cons] at hlen
  · omega
  · omega
  · simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have ha : 1 < a := hgt1 a List.mem_cons_self
    have hb : 1 < b := hgt1 b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hab : (a = 2 ∧ b = 6) ∨ (a = 6 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
      have ha_le : a ≤ 6 := by nlinarith
      interval_cases a <;> omega
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h26
    · exact h26.reverse
    · exact h34
    · exact h34.reverse
  · omega

end alternatingGroup

/-- **`S_4` multifold factorization theorem**: `Equiv.Perm (Fin 4)` (solvable, non-supersolvable,
order `24`) IS multifold-factorizable, contrasting sharply with `A_4`. -/
theorem Equiv.Perm.isMultifoldFactorizable_fin_four :
    Group.IsMultifoldFactorizable (_root_.Equiv.Perm (Fin 4)) := by
  have hcard : Nat.card (_root_.Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let P : Sylow 2 (_root_.Equiv.Perm (Fin 4)) := default
  have hP_card : Nat.card P.toSubgroup = 8 := by
    rw [P.card_eq_multiplicity, hcard]
    have h24 : (24 : ℕ) = 2 ^ 3 * 3 := rfl
    rw [h24, Nat.factorization_mul (by decide) (by decide), Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide)]
    rfl
  have hP_idx : P.toSubgroup.index = 3 := by
    have := P.toSubgroup.index_mul_card; rw [hP_card, hcard] at this; omega
  have hP_mult : Group.IsMultifoldFactorizable P.toSubgroup :=
    IsPGroup.isMultifoldFactorizable P.isPGroup
  let u : _root_.Equiv.Perm (Fin 4) := _root_.Equiv.swap 0 1 * _root_.Equiv.swap 2 3
  let H : Subgroup (_root_.Equiv.Perm (Fin 4)) := Subgroup.zpowers u
  have hH_card : Nat.card H = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hmemH : ∀ x : _root_.Equiv.Perm (Fin 4), x ∈ H → (x = 1 ∨ x = u) := fun x hx ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hsq : u ^ (2 : ℤ) = 1 := by decide
    rw [show k = 2 * (k / 2) + k % 2 by omega, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hr | hr <;> simp [hr]
  let ls : List (List (_root_.Equiv.Perm (Fin 4))) :=
    [[1, _root_.Equiv.swap 2 3],
     [1, _root_.Equiv.swap 1 2, _root_.Equiv.swap 1 2 * _root_.Equiv.swap 2 3],
     [1, _root_.Equiv.swap 0 1 * _root_.Equiv.swap 1 2]]
  have hpair_dec : (listProdLists ls).Pairwise (fun x y ↦ x⁻¹ * y ≠ 1 ∧ x⁻¹ * y ≠ u) := by decide
  have h2322 : Group.HasShapeFactorization (_root_.Equiv.Perm (Fin 4)) [2, 3, 2, 2] := by
    have h := hasShapeFactorization_of_pairwise_cosets H ls (by decide)
      (by rw [hH_card, hcard]; decide)
      (hpair_dec.imp fun hxy hm ↦ by
        rcases hmemH _ hm with h1 | hu
        · exact hxy.1 h1
        · exact hxy.2 hu)
    rwa [show ls.map List.length = [2, 3, 2] from rfl, hH_card] at h
  refine Group.IsMultifoldFactorizable.of_isKFactorizable_cardFactors ?_
  have hΩ : ArithmeticFunction.cardFactors (Nat.card (_root_.Equiv.Perm (Fin 4))) = 4 := by
    rw [hcard, show (24 : ℕ) = [2, 2, 2, 3].prod from rfl]
    exact cardFactors_eq_of_prime_prod (by decide)
  rw [hΩ, Group.isKFactorizable_iff, hcard]
  intro m hlen hgt1 hprod
  have hpr : ∀ y ∈ m, y.Prime := prime_of_cardFactors_list hgt1 (by rw [hlen, hprod, ← hcard, hΩ])
  rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hprod' : [a, b, c, d].prod = 24 := hprod
    have h23 : ∀ y ∈ [a, b, c, d], y = 2 ∨ y = 3 := fun y hy ↦ by
      have hpy := hpr y hy
      have hdvd : y ∣ 24 := hprod' ▸ List.dvd_prod hy
      have hle : y ≤ 24 := Nat.le_of_dvd (by decide) hdvd
      interval_cases y <;> first | exact Or.inl rfl | exact Or.inr rfl |
        exact absurd hpy (by decide) | exact absurd hdvd (by decide)
    by_cases hbound : 3 ∣ a ∨ 3 ∣ d
    · exact Group.HasShapeFactorization.of_subgroup_prime_index hP_idx (by decide) hP_mult
        (by simp) hgt1 (hprod.trans hcard.symm) (by simpa using hbound)
    · have ha2 : a = 2 :=
        (h23 a (by simp)).resolve_right fun ha3 ↦ hbound (Or.inl (ha3 ▸ dvd_rfl))
      have hd2 : d = 2 :=
        (h23 d (by simp)).resolve_right fun hd3 ↦ hbound (Or.inr (hd3 ▸ dvd_rfl))
      subst ha2 hd2
      rcases h23 b (by simp) with rfl | rfl <;>
      rcases h23 c (by simp) with rfl | rfl <;>
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      · omega
      · exact h2322.reverse
      · exact h2322
      · omega
  · simp at hlen

/-! ### 4. Sharp `A_5` vs. `S_5` Dichotomy -/

namespace alternatingGroup

private def mkA5 (p : _root_.Equiv.Perm (Fin 5)) (hp : _root_.Equiv.Perm.sign p = 1) :
    alternatingGroup (Fin 5) :=
  ⟨p, _root_.Equiv.Perm.mem_alternatingGroup.mpr hp⟩

private lemma cycleType_fin_five_even_order {g : _root_.Equiv.Perm (Fin 5)}
    (hsgn : _root_.Equiv.Perm.sign g = 1) (heven : Even (orderOf g)) :
    g.cycleType = {2, 2} := by
  have hsum : g.cycleType.sum ≤ 5 := by
    have := g.sum_cycleType_le; rwa [Fintype.card_fin] at this
  have hge2 : ∀ n ∈ g.cycleType, 2 ≤ n :=
    fun _ hn ↦ _root_.Equiv.Perm.two_le_of_mem_cycleType hn
  have hev_mem : ∃ n ∈ g.cycleType, 2 ∣ n := by
    by_contra! hodd
    have hcop : ∀ n ∈ g.cycleType, Nat.Coprime 2 n := fun n hn ↦
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (hodd n hn)
    have hcop_lcm : ∀ (M : Multiset ℕ), (∀ n ∈ M, Nat.Coprime 2 n) → Nat.Coprime 2 M.lcm := by
      intro M
      induction M using Multiset.induction with
      | empty => intro _; simp
      | cons a s ih =>
        intro hM
        rw [Multiset.lcm_cons]
        exact (Nat.coprime_mul_iff_right.mpr ⟨hM a (Multiset.mem_cons_self a s),
          ih fun n hn ↦ hM n (Multiset.mem_cons_of_mem hn)⟩).coprime_dvd_right
            (Nat.lcm_dvd_mul a _)
    have hl := hcop_lcm g.cycleType hcop
    have h2dvd : 2 ∣ g.cycleType.lcm := by
      rw [_root_.Equiv.Perm.lcm_cycleType]; exact even_iff_two_dvd.mp heven
    exact Nat.prime_two.not_isUnit (Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one
      (Nat.dvd_gcd dvd_rfl h2dvd |>.trans (by rw [hl.gcd_eq_one]))))
  obtain ⟨k, hk_mem, hk_even⟩ := hev_mem
  have hk_le : k ≤ 5 := le_trans (Multiset.le_sum_of_mem hk_mem) hsum
  have hk_ge : 2 ≤ k := hge2 k hk_mem
  have hk24 : k = 2 ∨ k = 4 := by obtain ⟨t, rfl⟩ := hk_even; omega
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hk_mem
  have hs_sum : k + s.sum ≤ 5 := by rwa [hs, Multiset.sum_cons] at hsum
  have hs_ge2 : ∀ n ∈ s, 2 ≤ n := fun n hn ↦ hge2 n (hs ▸ Multiset.mem_cons_of_mem hn)
  rcases hk24 with rfl | rfl
  · by_cases hs0 : s = 0
    · rw [hs0] at hs
      have hsign : _root_.Equiv.Perm.sign g = -1 := by
        rw [_root_.Equiv.Perm.sign_of_cycleType', hs]; decide
      rw [hsign] at hsgn; exact absurd hsgn (by decide)
    · obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hs0
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hm
      have hmt : 2 + (m + t.sum) ≤ 5 := by rwa [ht, Multiset.sum_cons] at hs_sum
      have hm2 : 2 ≤ m := hs_ge2 m hm
      have ht0 : t = 0 := by
        by_contra htne
        obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero htne
        have hu2 : 2 ≤ u := hs_ge2 u (ht ▸ Multiset.mem_cons_of_mem hu)
        have hule : u ≤ t.sum := Multiset.le_sum_of_mem hu
        omega
      rw [ht0] at ht; rw [ht] at hs
      rcases (by omega : m = 2 ∨ m = 3) with rfl | rfl
      · exact hs
      · have hsign : _root_.Equiv.Perm.sign g = -1 := by
          rw [_root_.Equiv.Perm.sign_of_cycleType', hs]; decide
        rw [hsign] at hsgn; exact absurd hsgn (by decide)
  · have hs0 : s = 0 := by
      by_contra hsne
      obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hsne
      have := hs_ge2 u hu; have := Multiset.le_sum_of_mem hu; omega
    rw [hs0] at hs
    have hsign : _root_.Equiv.Perm.sign g = -1 := by
      rw [_root_.Equiv.Perm.sign_of_cycleType', hs]; decide
    rw [hsign] at hsgn; exact absurd hsgn (by decide)

/-- **`A_5` `[2, 15, 2]` obstruction**: `alternatingGroup (Fin 5)` (order `60`) admits no subset
factorization of shape `[2, 15, 2]` (because every `2`-element normalized boundary factor is an
involution subgroup and all involutions in `A_5` share cycle type `{2, 2}` and are conjugate in
`A_5`). -/
theorem not_hasShapeFactorization_fin_five_two_fifteen_two :
    ¬ Group.HasShapeFactorization (alternatingGroup (Fin 5)) [2, 15, 2] := by
  refine not_hasShapeFactorization_two_mid_two ?_ ?_
  · intro x heven
    have hx_ct : x.1.cycleType = {2, 2} :=
      cycleType_fin_five_even_order (_root_.Equiv.Perm.mem_alternatingGroup.mp x.2)
        (by rw [Subgroup.orderOf_coe]; exact heven)
    have hord : orderOf x.1 = 2 := by
      rw [← _root_.Equiv.Perm.lcm_cycleType, hx_ct]; decide
    refine ⟨Subtype.ext (by rw [← hord]; exact pow_orderOf_eq_one x.1), fun hx1 ↦ ?_⟩
    rw [hx1] at hord; simp at hord
  · intro a c ha2 ha1 hc2 hc1
    have ha_ct : a.1.cycleType = {2, 2} :=
      cycleType_fin_five_even_order (_root_.Equiv.Perm.mem_alternatingGroup.mp a.2)
        (by rw [Subgroup.orderOf_coe, orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) ha2 ha1]; decide)
    have hc_ct : c.1.cycleType = {2, 2} :=
      cycleType_fin_five_even_order (_root_.Equiv.Perm.mem_alternatingGroup.mp c.2)
        (by rw [Subgroup.orderOf_coe, orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) hc2 hc1]; decide)
    let a₀ : _root_.Equiv.Perm (Fin 5) := _root_.Equiv.swap 0 1 * _root_.Equiv.swap 2 3
    have ha₀_ct : a₀.cycleType = {2, 2} :=
      cycleType_fin_five_even_order (by decide) (by
        rw [orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) (by decide) (by decide)]; decide)
    have hconj_a₀ : ∀ u : _root_.Equiv.Perm (Fin 5), u.cycleType = {2, 2} →
        ∃ g : _root_.Equiv.Perm (Fin 5),
          _root_.Equiv.Perm.sign g = 1 ∧ g⁻¹ * a₀ * g = u := by
      intro u hu_ct
      have hconjS : IsConj a₀ u :=
        _root_.Equiv.Perm.isConj_iff_cycleType_eq.mpr (ha₀_ct.trans hu_ct.symm)
      obtain ⟨k, hk⟩ := hconjS
      let k₀ : _root_.Equiv.Perm (Fin 5) := (k : _root_.Equiv.Perm (Fin 5))
      have hk_eq : (k₀⁻¹)⁻¹ * a₀ * k₀⁻¹ = u := by
        rw [inv_inv]; exact SemiconjBy.eq hk |> fun h ↦ by
          calc k₀ * a₀ * k₀⁻¹ = (u * k₀) * k₀⁻¹ := by rw [← h]
            _ = u := mul_inv_cancel_right u k₀
      by_cases hs : _root_.Equiv.Perm.sign k₀⁻¹ = 1
      · exact ⟨k₀⁻¹, hs, hk_eq⟩
      · have hs' : _root_.Equiv.Perm.sign k₀⁻¹ = -1 :=
          (Int.units_eq_one_or (_root_.Equiv.Perm.sign k₀⁻¹)).resolve_left hs
        refine ⟨_root_.Equiv.swap 0 1 * k₀⁻¹, by simp [hs'], ?_⟩
        have hcomm01 :
            (_root_.Equiv.swap (0 : Fin 5) 1)⁻¹ * a₀ * _root_.Equiv.swap 0 1 = a₀ := by decide
        calc (_root_.Equiv.swap 0 1 * k₀⁻¹)⁻¹ * a₀ * (_root_.Equiv.swap 0 1 * k₀⁻¹)
            = (k₀⁻¹)⁻¹ *
                ((_root_.Equiv.swap 0 1)⁻¹ * a₀ * _root_.Equiv.swap 0 1) * k₀⁻¹ := by group
          _ = (k₀⁻¹)⁻¹ * a₀ * k₀⁻¹ := by rw [hcomm01]
          _ = u := hk_eq
    obtain ⟨ga, hga_sgn, hga⟩ := hconj_a₀ a.1 ha_ct
    obtain ⟨gc, hgc_sgn, hgc⟩ := hconj_a₀ c.1 hc_ct
    refine ⟨⟨ga⁻¹ * gc,
      _root_.Equiv.Perm.mem_alternatingGroup.mpr (by simp [hga_sgn, hgc_sgn])⟩,
      Subtype.ext ?_⟩
    change (ga⁻¹ * gc)⁻¹ * a.1 * (ga⁻¹ * gc) = c.1; rw [← hga, ← hgc]; group

/-- `alternatingGroup (Fin 5)` is NOT `3`-factorizable (nor `[2, 3, 5, 2]` / `[2, 5, 3, 2]`
factorizable, since coalescing the middle two factors yields `[2, 15, 2]`). -/
theorem not_isThreeFactorizable_fin_five :
    ¬ Group.IsKFactorizable (alternatingGroup (Fin 5)) 3 := by
  intro h3
  have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have := two_mul_nat_card_alternatingGroup (α := Fin 5)
    rw [Nat.card_perm, Nat.card_fin, show (5 : ℕ).factorial = 120 from rfl] at this; omega
  exact not_hasShapeFactorization_fin_five_two_fifteen_two
    ((Group.isKFactorizable_iff.mp h3) [2, 15, 2] rfl (by decide) (by rw [hcard]; decide))

/-- `alternatingGroup (Fin 5)` is NOT multifold-factorizable. -/
theorem not_isMultifoldFactorizable_fin_five :
    ¬ Group.IsMultifoldFactorizable (alternatingGroup (Fin 5)) := fun hm ↦
  not_isThreeFactorizable_fin_five (hm 3 (by decide))

/-- `alternatingGroup (Fin 5)` IS `2`-factorizable across all `10` nontrivial `2`-shapes of `60`. -/
theorem isTwoFactorizable_fin_five :
    Group.IsKFactorizable (alternatingGroup (Fin 5)) 2 := by
  have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have := two_mul_nat_card_alternatingGroup (α := Fin 5)
    rw [Nat.card_perm, Nat.card_fin, show (5 : ℕ).factorial = 120 from rfl] at this; omega
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let c₂ : alternatingGroup (Fin 5) :=
    mkA5 (_root_.Equiv.swap 0 1 * _root_.Equiv.swap 2 3) (by decide)
  let c₃ : alternatingGroup (Fin 5) :=
    mkA5 (_root_.Equiv.swap 0 1 * _root_.Equiv.swap 1 2) (by decide)
  let c₅ : alternatingGroup (Fin 5) :=
    mkA5 (_root_.Equiv.swap 0 1 * _root_.Equiv.swap 1 2 *
      _root_.Equiv.swap 2 3 * _root_.Equiv.swap 3 4) (by decide)
  let H₂ : Subgroup (alternatingGroup (Fin 5)) := Subgroup.zpowers c₂
  let H₃ : Subgroup (alternatingGroup (Fin 5)) := Subgroup.zpowers c₃
  let P₂ : Sylow 2 (alternatingGroup (Fin 5)) := default
  let H₅ : Subgroup (alternatingGroup (Fin 5)) := Subgroup.zpowers c₅
  let s₆ : alternatingGroup (Fin 5) :=
    mkA5 (_root_.Equiv.swap 0 1 * _root_.Equiv.swap 3 4) (by decide)
  let H₆ : Subgroup (alternatingGroup (Fin 5)) :=
    { carrier := {1, c₃, c₃ ^ 2, s₆, c₃ * s₆, c₃ ^ 2 * s₆}
      mul_mem' := by
        intro x y hx hy
        simp only [_root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      one_mem' := by simp
      inv_mem' := by
        intro x hx
        simp only [_root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
  have hH₂ : Nat.card H₂ = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hH₃ : Nat.card H₃ = 3 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hP₂ : Nat.card P₂.toSubgroup = 4 := by
    rw [P₂.card_eq_multiplicity, hcard]
    have h60 : (60 : ℕ) = 2 ^ 2 * 15 := rfl
    rw [h60, Nat.factorization_mul (by decide) (by decide), Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 15 by decide)]
    rfl
  have hH₅ : Nat.card H₅ = 5 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hH₆ : Nat.card H₆ = 6 := by
    have hlist : (H₆ : Set (alternatingGroup (Fin 5))) =
        (([1, c₃, c₃ ^ 2, s₆, c₃ * s₆, c₃ ^ 2 * s₆] : List _).toFinset : Set _) := by
      ext x; simp [H₆]
    rw [show Nat.card H₆ = (H₆ : Set (alternatingGroup (Fin 5))).ncard from
      (Nat.card_coe_set_eq _).symm, hlist, _root_.Set.ncard_coe_finset,
      List.toFinset_card_of_nodup (by decide)]
    rfl
  have mk_pair : ∀ (K : Subgroup (alternatingGroup (Fin 5))) (a b : ℕ),
      Nat.card K = a → a * b = 60 →
      Group.HasShapeFactorization (alternatingGroup (Fin 5)) [a, b] ∧
      Group.HasShapeFactorization (alternatingGroup (Fin 5)) [b, a] := by
    intro K a b hKa hab
    have hidx : K.index = b := by
      have := K.index_mul_card; rw [hKa, hcard] at this; nlinarith
    have h1 := (Group.hasShapeFactorization_singleton_card (G := K)).append_index
    rw [hKa, hidx] at h1; exact ⟨h1, h1.reverse⟩
  obtain ⟨h2_30, h30_2⟩ := mk_pair H₂ 2 30 hH₂ rfl
  obtain ⟨h3_20, h20_3⟩ := mk_pair H₃ 3 20 hH₃ rfl
  obtain ⟨h4_15, h15_4⟩ := mk_pair P₂.toSubgroup 4 15 hP₂ rfl
  obtain ⟨h5_12, h12_5⟩ := mk_pair H₅ 5 12 hH₅ rfl
  obtain ⟨h6_10, h10_6⟩ := mk_pair H₆ 6 10 hH₆ rfl
  rw [Group.isKFactorizable_iff, hcard]
  intro m hlen hgt1 hprod
  rcases m with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have ha : 1 < a := hgt1 a List.mem_cons_self
    have hb : 1 < b := hgt1 b (List.mem_cons_of_mem _ List.mem_cons_self)
    have ha_le : a ≤ 30 := by nlinarith
    interval_cases a <;> try omega
    · rw [show b = 30 by omega]; exact h2_30
    · rw [show b = 20 by omega]; exact h3_20
    · rw [show b = 15 by omega]; exact h4_15
    · rw [show b = 12 by omega]; exact h5_12
    · rw [show b = 10 by omega]; exact h6_10
    · rw [show b = 6 by omega]; exact h10_6
    · rw [show b = 5 by omega]; exact h12_5
    · rw [show b = 4 by omega]; exact h15_4
    · rw [show b = 3 by omega]; exact h20_3
    · rw [show b = 2 by omega]; exact h30_2
  · simp at hlen

/-- The `10` realized prime `4`-shapes of `alternatingGroup (Fin 5)` (`[2, 2, 3, 5]`,
`[2, 3, 2, 5]`, `[3, 2, 2, 5]`, `[2, 5, 2, 3]`, `[2, 2, 5, 3]` and their reversals). -/
theorem hasShapeFactorization_fin_five_four_shapes :
    Group.HasShapeFactorization (alternatingGroup (Fin 5)) [2, 2, 3, 5] ∧
    Group.HasShapeFactorization (alternatingGroup (Fin 5)) [2, 3, 2, 5] ∧
    Group.HasShapeFactorization (alternatingGroup (Fin 5)) [3, 2, 2, 5] ∧
    Group.HasShapeFactorization (alternatingGroup (Fin 5)) [2, 5, 2, 3] ∧
    Group.HasShapeFactorization (alternatingGroup (Fin 5)) [2, 2, 5, 3] := by
  have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have := two_mul_nat_card_alternatingGroup (α := Fin 5)
    rw [Nat.card_perm, Nat.card_fin, show (5 : ℕ).factorial = 120 from rfl] at this; omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let c₅ : alternatingGroup (Fin 5) :=
    mkA5 (_root_.Equiv.swap 0 1 * _root_.Equiv.swap 1 2 *
      _root_.Equiv.swap 2 3 * _root_.Equiv.swap 3 4) (by decide)
  let H₅ : Subgroup (alternatingGroup (Fin 5)) := Subgroup.zpowers c₅
  have hH₅_card : Nat.card H₅ = 5 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hmemH₅ : ∀ x : alternatingGroup (Fin 5), x ∈ H₅ →
      x ∈ ([1, c₅, c₅ ^ 2, c₅ ^ 3, c₅ ^ 4] : List (alternatingGroup (Fin 5))) := fun x hx ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hp5 : c₅ ^ (5 : ℤ) = 1 := by decide
    rw [show k = 5 * (k / 5) + k % 5 by omega, zpow_add, zpow_mul, hp5, one_zpow, one_mul]
    have hrem : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases hrem with hr | hr | hr | hr | hr <;> simp [hr]
  let d₁ : alternatingGroup (Fin 5) :=
    mkA5 (_root_.Equiv.swap 0 1 * _root_.Equiv.swap 1 2) (by decide)
  let H₃₁ : Subgroup (alternatingGroup (Fin 5)) := Subgroup.zpowers d₁
  have hH₃₁_card : Nat.card H₃₁ = 3 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hmemH₃₁ : ∀ x : alternatingGroup (Fin 5), x ∈ H₃₁ →
      x ∈ ([1, d₁, d₁ ^ 2] : List (alternatingGroup (Fin 5))) := fun x hx ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hp3 : d₁ ^ (3 : ℤ) = 1 := by decide
    rw [show k = 3 * (k / 3) + k % 3 by omega, zpow_add, zpow_mul, hp3, one_zpow, one_mul]
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hrem with hr | hr | hr <;> simp [hr]
  let d₂ : alternatingGroup (Fin 5) :=
    mkA5 (_root_.Equiv.swap 1 2 * _root_.Equiv.swap 2 3) (by decide)
  let H₃₂ : Subgroup (alternatingGroup (Fin 5)) := Subgroup.zpowers d₂
  have hH₃₂_card : Nat.card H₃₂ = 3 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hmemH₃₂ : ∀ x : alternatingGroup (Fin 5), x ∈ H₃₂ →
      x ∈ ([1, d₂, d₂ ^ 2] : List (alternatingGroup (Fin 5))) := fun x hx ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hp3 : d₂ ^ (3 : ℤ) = 1 := by decide
    rw [show k = 3 * (k / 3) + k % 3 by omega, zpow_add, zpow_mul, hp3, one_zpow, one_mul]
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hrem with hr | hr | hr <;> simp [hr]
  let c2235 : alternatingGroup (Fin 5) :=
    mkA5 (_root_.Equiv.swap 2 3 * _root_.Equiv.swap 3 4) (by decide)
  let ls1 : List (List (alternatingGroup (Fin 5))) :=
    [[1, mkA5 (_root_.Equiv.swap 1 2 * _root_.Equiv.swap 3 4) (by decide)],
     [1, mkA5 (_root_.Equiv.swap 1 3 * _root_.Equiv.swap 2 4) (by decide)],
     [1, c2235, c2235 ^ 2]]
  have h1 : Group.HasShapeFactorization (alternatingGroup (Fin 5)) [2, 2, 3, 5] := by
    have hp : (listProdLists ls1).Pairwise
        (fun x y ↦ x⁻¹ * y ∉ ([1, c₅, c₅ ^ 2, c₅ ^ 3, c₅ ^ 4] : List _)) := by decide
    have h := hasShapeFactorization_of_pairwise_cosets H₅ ls1 (by decide)
      (by rw [hH₅_card, hcard]; decide) (hp.imp fun hxy hm ↦ hxy (hmemH₅ _ hm))
    rwa [show ls1.map List.length = [2, 2, 3] from rfl, hH₅_card] at h
  let ls2 : List (List (alternatingGroup (Fin 5))) :=
    [[1, mkA5 (_root_.Equiv.swap 1 2 * _root_.Equiv.swap 3 4) (by decide)],
     [1, d₁, d₁ ^ 2],
     [1, mkA5 (_root_.Equiv.swap 2 3 * _root_.Equiv.swap 2 4) (by decide)]]
  have h2 : Group.HasShapeFactorization (alternatingGroup (Fin 5)) [2, 3, 2, 5] := by
    have hp : (listProdLists ls2).Pairwise
        (fun x y ↦ x⁻¹ * y ∉ ([1, c₅, c₅ ^ 2, c₅ ^ 3, c₅ ^ 4] : List _)) := by decide
    have h := hasShapeFactorization_of_pairwise_cosets H₅ ls2 (by decide)
      (by rw [hH₅_card, hcard]; decide) (hp.imp fun hxy hm ↦ hxy (hmemH₅ _ hm))
    rwa [show ls2.map List.length = [2, 3, 2] from rfl, hH₅_card] at h
  let ls3 : List (List (alternatingGroup (Fin 5))) :=
    [[1, c2235, c2235 ^ 2],
     [1, mkA5 (_root_.Equiv.swap 1 3 * _root_.Equiv.swap 2 4) (by decide)],
     [1, mkA5 (_root_.Equiv.swap 1 2 * _root_.Equiv.swap 3 4) (by decide)]]
  have h3 : Group.HasShapeFactorization (alternatingGroup (Fin 5)) [3, 2, 2, 5] := by
    have hp : (listProdLists ls3).Pairwise
        (fun x y ↦ x⁻¹ * y ∉ ([1, c₅, c₅ ^ 2, c₅ ^ 3, c₅ ^ 4] : List _)) := by decide
    have h := hasShapeFactorization_of_pairwise_cosets H₅ ls3 (by decide)
      (by rw [hH₅_card, hcard]; decide) (hp.imp fun hxy hm ↦ hxy (hmemH₅ _ hm))
    rwa [show ls3.map List.length = [3, 2, 2] from rfl, hH₅_card] at h
  let ls4 : List (List (alternatingGroup (Fin 5))) :=
    [[1, mkA5 (_root_.Equiv.swap 1 4 * _root_.Equiv.swap 2 3) (by decide)],
     [1, c₅, c₅ ^ 2, c₅ ^ 3, c₅ ^ 4],
     [1, mkA5 (_root_.Equiv.swap 0 1 * _root_.Equiv.swap 2 3) (by decide)]]
  -- `g ↦ (g 3, g 4)` is constant on right cosets of `H₃₁ = <(0 1 2)>`.
  have h4 : Group.HasShapeFactorization (alternatingGroup (Fin 5)) [2, 5, 2, 3] := by
    have hinv31 : ∀ (x : alternatingGroup (Fin 5)) (h : alternatingGroup (Fin 5)),
        h ∈ H₃₁ → ((x * h).1 3, (x * h).1 4) = (x.1 3, x.1 4) := fun x h hh ↦ by
      have h34 : h.1 3 = 3 ∧ h.1 4 = 4 := by
        have hm := hmemH₃₁ h hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> decide
      exact Prod.ext (by simp [h34.1]) (by simp [h34.2])
    have hnod : ((listProdLists ls4).map (fun x ↦ (x.1 3, x.1 4))).Nodup := by decide
    have hpair : (listProdLists ls4).Pairwise (fun x y ↦ x⁻¹ * y ∉ H₃₁) := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnod
      exact hnod.imp fun {x y} hne hm ↦ hne (by
        have := hinv31 x (x⁻¹ * y) hm
        simpa [mul_inv_cancel_left] using this.symm)
    have h := hasShapeFactorization_of_pairwise_cosets H₃₁ ls4 (by decide)
      (by rw [hH₃₁_card, hcard]; decide) hpair
    rwa [show ls4.map List.length = [2, 5, 2] from rfl, hH₃₁_card] at h
  let ls5 : List (List (alternatingGroup (Fin 5))) :=
    [[1, mkA5 (_root_.Equiv.swap 1 2 * _root_.Equiv.swap 3 4) (by decide)],
     [1, c2235],
     [1, mkA5 (_root_.Equiv.swap 0 1 * _root_.Equiv.swap 3 4) (by decide),
      mkA5 (_root_.Equiv.swap 0 1 * _root_.Equiv.swap 0 2 *
        _root_.Equiv.swap 2 3 * _root_.Equiv.swap 3 4) (by decide),
      mkA5 (_root_.Equiv.swap 0 2 * _root_.Equiv.swap 2 4) (by decide),
      mkA5 (_root_.Equiv.swap 0 1 * _root_.Equiv.swap 0 2 *
        _root_.Equiv.swap 0 3 * _root_.Equiv.swap 3 4) (by decide)]]
  -- `g ↦ (g 0, g 4)` is constant on right cosets of `H₃₂ = <(1 2 3)>`.
  have h5 : Group.HasShapeFactorization (alternatingGroup (Fin 5)) [2, 2, 5, 3] := by
    have hinv32 : ∀ (x : alternatingGroup (Fin 5)) (h : alternatingGroup (Fin 5)),
        h ∈ H₃₂ → ((x * h).1 0, (x * h).1 4) = (x.1 0, x.1 4) := fun x h hh ↦ by
      have h04 : h.1 0 = 0 ∧ h.1 4 = 4 := by
        have hm := hmemH₃₂ h hh
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> decide
      exact Prod.ext (by simp [h04.1]) (by simp [h04.2])
    have hnod : ((listProdLists ls5).map (fun x ↦ (x.1 0, x.1 4))).Nodup := by decide
    have hpair : (listProdLists ls5).Pairwise (fun x y ↦ x⁻¹ * y ∉ H₃₂) := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnod
      exact hnod.imp fun {x y} hne hm ↦ hne (by
        have := hinv32 x (x⁻¹ * y) hm
        simpa [mul_inv_cancel_left] using this.symm)
    have h := hasShapeFactorization_of_pairwise_cosets H₃₂ ls5 (by decide)
      (by rw [hH₃₂_card, hcard]; decide) hpair
    rwa [show ls5.map List.length = [2, 2, 5] from rfl, hH₃₂_card] at h
  exact ⟨h1, h2, h3, h4, h5⟩

end alternatingGroup

/-- **`S_5` multifold factorization theorem**: `Equiv.Perm (Fin 5)` (unsolvable, order `120`) IS
multifold-factorizable, lifting the `10` realized `4`-shapes of `A_5` (`index = 2`) together with
`S_4 ≤ S_5` (`index = 5`) to realize all `20` prime `5`-shapes of `120`. -/
theorem Equiv.Perm.isMultifoldFactorizable_fin_five :
    Group.IsMultifoldFactorizable (_root_.Equiv.Perm (Fin 5)) := by
  have hcard : Nat.card (_root_.Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  let A₅ : Subgroup (_root_.Equiv.Perm (Fin 5)) := alternatingGroup (Fin 5)
  have hA₅_idx : A₅.index = 2 := _root_.alternatingGroup.index_eq_two
  obtain ⟨h2235, h2325, h3225, h2523, h2253⟩ :=
    alternatingGroup.hasShapeFactorization_fin_five_four_shapes
  have c2 : ∀ {m : List ℕ}, Group.HasShapeFactorization A₅ m →
      Group.HasShapeFactorization (_root_.Equiv.Perm (Fin 5)) (2 :: m) := fun h ↦ by
    simpa [hA₅_idx] using h.cons_index
  have a2 : ∀ {m : List ℕ}, Group.HasShapeFactorization A₅ m →
      Group.HasShapeFactorization (_root_.Equiv.Perm (Fin 5)) (m ++ [2]) := fun h ↦ by
    simpa [hA₅_idx] using h.append_index
  let emb4 : Fin 4 ↪ Fin 5 := ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let embS4 : _root_.Equiv.Perm (Fin 4) →* _root_.Equiv.Perm (Fin 5) :=
    _root_.Equiv.Perm.viaEmbeddingHom emb4
  have hinjS4 : Function.Injective embS4 := _root_.Equiv.Perm.viaEmbeddingHom_injective emb4
  let H₄ : Subgroup (_root_.Equiv.Perm (Fin 5)) := embS4.range
  have hH₄_equiv : _root_.Equiv.Perm (Fin 4) ≃* H₄ := MonoidHom.ofInjective hinjS4
  have hH₄_mult : Group.IsMultifoldFactorizable H₄ :=
    (MulEquiv.isMultifoldFactorizable_iff hH₄_equiv).mp Equiv.Perm.isMultifoldFactorizable_fin_four
  have hH₄_idx : H₄.index = 5 := by
    have hH₄_card : Nat.card H₄ = 24 := by
      rw [← Nat.card_congr hH₄_equiv.toEquiv, Nat.card_perm, Nat.card_fin]; decide
    have := H₄.index_mul_card; rw [hH₄_card, hcard] at this; omega
  refine Group.IsMultifoldFactorizable.of_isKFactorizable_cardFactors ?_
  have hΩ : ArithmeticFunction.cardFactors (Nat.card (_root_.Equiv.Perm (Fin 5))) = 5 := by
    rw [hcard, show (120 : ℕ) = [2, 2, 2, 3, 5].prod from rfl]
    exact cardFactors_eq_of_prime_prod (by decide)
  rw [hΩ, Group.isKFactorizable_iff, hcard]
  intro m hlen hgt1 hprod
  have hpr : ∀ y ∈ m, y.Prime := prime_of_cardFactors_list hgt1 (by rw [hlen, hprod, ← hcard, hΩ])
  rcases m with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | _⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hprod' : [x₁, x₂, x₃, x₄, x₅].prod = 120 := hprod
    have hp235 : ∀ y ∈ [x₁, x₂, x₃, x₄, x₅], y = 2 ∨ y = 3 ∨ y = 5 := fun y hy ↦ by
      have hpy := hpr y hy
      have hdvd : y ∣ 120 := hprod' ▸ List.dvd_prod hy
      have hle : y ≤ 120 := Nat.le_of_dvd (by decide) hdvd
      have hle5 : y ≤ 5 := by
        by_contra! hgt
        have h120_pr : ¬ y.Prime ∨ ¬ y ∣ 120 := by interval_cases y <;> decide
        exact h120_pr.elim (fun h ↦ h hpy) (fun h ↦ h hdvd)
      interval_cases y <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr rfl) | exact absurd hpy (by decide)
    by_cases h5bound : 5 ∣ x₁ ∨ 5 ∣ x₅
    · exact Group.HasShapeFactorization.of_subgroup_prime_index hH₄_idx (by decide) hH₄_mult
        (by simp) hgt1 (hprod.trans hcard.symm) (by simpa using h5bound)
    · rcases hp235 x₁ (by simp) with rfl | rfl | rfl <;>
      rcases hp235 x₂ (by simp) with rfl | rfl | rfl <;>
      rcases hp235 x₃ (by simp) with rfl | rfl | rfl <;>
      rcases hp235 x₄ (by simp) with rfl | rfl | rfl <;>
      rcases hp235 x₅ (by simp) with rfl | rfl | rfl <;>
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      all_goals
        first
        | omega
        | exact c2 h2253
        | exact a2 h2235
        | exact c2 h2523
        | exact a2 h2253
        | exact a2 h2325
        | exact c2 h2253.reverse
        | exact c2 h3225.reverse
        | exact a2 h2523
        | exact c2 h2235.reverse
        | exact a2 h3225
        | exact a2 h2523.reverse
        | exact a2 h2253.reverse
  · simp at hlen

/-! ### 5. Open Conjectures -/

namespace Group

/-- **Two-Factorization Conjecture**: every finite group `G` is `2`-factorizable (`IsKFactorizable G
2`), i.e., for every factorization `|G| = a * b` (`a, b > 1`), `G` admits subsets `A, B` of sizes
`a, b` with `G = A * B`. Formulated canonically over subgroups of `Equiv.Perm (Fin n)` via Cayley's
theorem. -/
@[expose]
def TwoFactorizationConjecture : Prop :=
  ∀ (n : ℕ) (H : Subgroup (_root_.Equiv.Perm (Fin n))), IsKFactorizable H 2

/-- Definitional unfolding of `PaperLib.Group.TwoFactorizationConjecture`. -/
theorem twoFactorizationConjecture_def :
    TwoFactorizationConjecture =
      ∀ (n : ℕ) (H : Subgroup (_root_.Equiv.Perm (Fin n))), IsKFactorizable H 2 := rfl

/-- Permutation-subgroup characterization of `PaperLib.Group.TwoFactorizationConjecture`. -/
@[grind =]
theorem twoFactorizationConjecture_iff_perm :
    TwoFactorizationConjecture ↔
      ∀ (n : ℕ) (H : Subgroup (_root_.Equiv.Perm (Fin n))), IsKFactorizable H 2 := Iff.rfl

/-- Universe-polymorphic characterization of `PaperLib.Group.TwoFactorizationConjecture` via
Cayley's theorem (`Equiv.Perm.subgroupOfMulAction`). -/
theorem twoFactorizationConjecture_iff.{u} :
    TwoFactorizationConjecture ↔
      ∀ (G : Type u) [Group G] [Finite G], IsKFactorizable G 2 := by
  refine ⟨fun h G _ _ ↦ ?_, fun h n H ↦ ?_⟩
  · obtain ⟨_⟩ := nonempty_fintype G
    let eFin : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    let eCayley : G ≃* (MulAction.toPermHom G G).range :=
      _root_.Equiv.Perm.subgroupOfMulAction G G
    let ePerm : _root_.Equiv.Perm G ≃* _root_.Equiv.Perm (Fin (Fintype.card G)) :=
      permCongrMulEquiv eFin
    let H : Subgroup (_root_.Equiv.Perm (Fin (Fintype.card G))) :=
      (MulAction.toPermHom G G).range.map ePerm.toMonoidHom
    let eGH : G ≃* H := eCayley.trans (ePerm.subgroupMap (MulAction.toPermHom G G).range)
    exact (MulEquiv.isKFactorizable_iff eGH 2).mpr (h (Fintype.card G) H)
  · let eU : H ≃* ULift.{u} H := _root_.MulEquiv.ulift.symm
    exact (MulEquiv.isKFactorizable_iff eU 2).mpr (h (ULift.{u} H))

/-- **Simple Group Two-Factorization Conjecture**: every finite simple group is `2`-factorizable. -/
@[expose]
def SimpleGroupTwoFactorizationConjecture : Prop :=
  ∀ (n : ℕ) (H : Subgroup (_root_.Equiv.Perm (Fin n))) [IsSimpleGroup H], IsKFactorizable H 2

/-- Definitional unfolding of `PaperLib.Group.SimpleGroupTwoFactorizationConjecture`. -/
theorem simpleGroupTwoFactorizationConjecture_def :
    SimpleGroupTwoFactorizationConjecture =
      ∀ (n : ℕ) (H : Subgroup (_root_.Equiv.Perm (Fin n))) [IsSimpleGroup H],
        IsKFactorizable H 2 := rfl

/-- Permutation-subgroup characterization of `PaperLib.Group.SimpleGroupTwoFactorizationConjecture`.
-/
@[grind =]
theorem simpleGroupTwoFactorizationConjecture_iff_perm :
    SimpleGroupTwoFactorizationConjecture ↔
      ∀ (n : ℕ) (H : Subgroup (_root_.Equiv.Perm (Fin n))) [IsSimpleGroup H],
        IsKFactorizable H 2 :=
  Iff.rfl

private lemma isSimpleGroup_of_mulEquiv {G H : Type*} [Group G] [Group H] [IsSimpleGroup G]
    (e : G ≃* H) : IsSimpleGroup H := by
  have : Nontrivial H := e.toEquiv.symm.nontrivial
  refine ⟨fun K hK ↦ ?_⟩
  have : (K.comap e.toMonoidHom).Normal := inferInstance
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (K.comap e.toMonoidHom) with hbot | htop
  · left; ext y
    simp only [Subgroup.mem_bot]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ K.one_mem⟩
    have : e.symm y = 1 := Subgroup.mem_bot.mp
      (hbot ▸ (by simpa using hy : e.symm y ∈ K.comap e.toMonoidHom))
    simpa using congrArg e this
  · right; ext y
    simp only [Subgroup.mem_top, iff_true]
    have : e.symm y ∈ K.comap e.toMonoidHom := htop ▸ trivial
    simpa using this

/-- Universe-polymorphic characterization of `PaperLib.Group.SimpleGroupTwoFactorizationConjecture`.
-/
theorem simpleGroupTwoFactorizationConjecture_iff.{u} :
    SimpleGroupTwoFactorizationConjecture ↔
      ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G], IsKFactorizable G 2 := by
  refine ⟨fun h G _ _ _ ↦ ?_, fun h n H _ ↦ ?_⟩
  · obtain ⟨_⟩ := nonempty_fintype G
    let eFin : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    let eCayley : G ≃* (MulAction.toPermHom G G).range :=
      _root_.Equiv.Perm.subgroupOfMulAction G G
    let ePerm : _root_.Equiv.Perm G ≃* _root_.Equiv.Perm (Fin (Fintype.card G)) :=
      permCongrMulEquiv eFin
    let H : Subgroup (_root_.Equiv.Perm (Fin (Fintype.card G))) :=
      (MulAction.toPermHom G G).range.map ePerm.toMonoidHom
    let eGH : G ≃* H := eCayley.trans (ePerm.subgroupMap (MulAction.toPermHom G G).range)
    have : IsSimpleGroup H := isSimpleGroup_of_mulEquiv eGH
    exact (MulEquiv.isKFactorizable_iff eGH 2).mpr (h (Fintype.card G) H)
  · let eU : H ≃* ULift.{u} H := _root_.MulEquiv.ulift.symm
    have : IsSimpleGroup (ULift.{u} H) := isSimpleGroup_of_mulEquiv eU
    exact (MulEquiv.isKFactorizable_iff eU 2).mpr (h (ULift.{u} H))

/-- **Symmetric Group Multifold Factorization Conjecture**: every finite symmetric group
`Equiv.Perm (Fin n)` (`n : ℕ`, verified unconditionally for `n ≤ 5` in this module) is
multifold-factorizable. -/
@[expose]
def SymmetricGroupMultifoldConjecture : Prop :=
  ∀ n : ℕ, IsMultifoldFactorizable (_root_.Equiv.Perm (Fin n))

/-- Definitional unfolding of `PaperLib.Group.SymmetricGroupMultifoldConjecture`. -/
theorem symmetricGroupMultifoldConjecture_def :
    SymmetricGroupMultifoldConjecture =
      ∀ n : ℕ, IsMultifoldFactorizable (_root_.Equiv.Perm (Fin n)) := rfl

/-- Characterization of `PaperLib.Group.SymmetricGroupMultifoldConjecture`. -/
@[grind =]
theorem symmetricGroupMultifoldConjecture_iff :
    SymmetricGroupMultifoldConjecture ↔
      ∀ n : ℕ, IsMultifoldFactorizable (_root_.Equiv.Perm (Fin n)) := Iff.rfl

/-- `PaperLib.Group.TwoFactorizationConjecture` implies
`PaperLib.Group.SimpleGroupTwoFactorizationConjecture`. -/
theorem TwoFactorizationConjecture.simpleGroupTwoFactorizationConjecture
    (h : TwoFactorizationConjecture) : SimpleGroupTwoFactorizationConjecture :=
  fun n H _ ↦ h n H

/-- `PaperLib.Group.SymmetricGroupMultifoldConjecture` implies `IsKFactorizable (Equiv.Perm α) k`
for every `k ≥ 2` and every finite type `α`. -/
theorem SymmetricGroupMultifoldConjecture.isKFactorizable (h : SymmetricGroupMultifoldConjecture)
    (α : Type*) [Finite α] {k : ℕ} (hk : 2 ≤ k) :
    IsKFactorizable (_root_.Equiv.Perm α) k := by
  obtain ⟨_⟩ := nonempty_fintype α
  let e : _root_.Equiv.Perm α ≃* _root_.Equiv.Perm (Fin (Fintype.card α)) :=
    permCongrMulEquiv (Fintype.equivFin α)
  exact (MulEquiv.isKFactorizable_iff e k).mpr (h (Fintype.card α) k hk)

/-- Unconditional refutation of the naive universal `3`-factorization statement via `A_4`. -/
theorem not_forall_isThreeFactorizable :
    ¬ ∀ (n : ℕ) (H : Subgroup (_root_.Equiv.Perm (Fin n))), IsKFactorizable H 3 := fun h ↦
  alternatingGroup.not_isThreeFactorizable_fin_four (h 4 (alternatingGroup (Fin 4)))

/-- Unconditional refutation of the naive simple-group `3`-factorization statement via `A_5`. -/
theorem not_forall_simple_isThreeFactorizable :
    ¬ ∀ (n : ℕ) (H : Subgroup (_root_.Equiv.Perm (Fin n))) [IsSimpleGroup H],
      IsKFactorizable H 3 := by
  intro h
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    _root_.alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  exact alternatingGroup.not_isThreeFactorizable_fin_five (h 5 (alternatingGroup (Fin 5)))

end Group

end PaperLib
