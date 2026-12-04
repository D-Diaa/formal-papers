module

public import Mathlib.GroupTheory.DoubleCoset
public import PaperLib.GroupTheory.Finite.SubsetFactorization.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Set.PowersetCard
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Double-Coset Factorizations, Case 1–3 Bounds, and Conflict-Graph Criteria

This module develops double-coset criteria, normalization and binomial counting bounds, and the
independent-set conflict-graph criterion for multifold subset factorizations, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Double-coset factorization criterion**: for subgroups `A, B ≤ G` and a double-coset
   transversal `T` of `A \ G / B`, `IsListFactorization G [(A : Set G), T, (B : Set G)]` holds if
   and only if `∀ x : G, MulAut.conj x • A ⊓ B = ⊥`
   (`PaperLib.Group.isListFactorization_doubleCoset_iff`), with coprime-order specialization
   `PaperLib.Group.hasShapeFactorization_of_coprime_card`.
2. **Coset-transversal counting & General Cases 1–2**: exact `Nat.choose` formulas for normalized
   `(B.ncard - 1)`-subsets avoiding `A * D` inside a right transversal `W` of `A`
   (`PaperLib.Group.transversal_candidate_card`), normalization of 4-factorizations in Case 1
   (subgroups `A, D ≤ G` with `∀ x, MulAut.conj x • A ⊓ D = ⊥`) and Case 2 (`A ≤ G` and subset `D`
   with distinct right cosets, plus its left-coset dual for `D ≤ G` and `A`), and candidate counts
   in `V'` and `G \ (A * B * D)`.
3. **General Case 3 (conflict graph)**: `PaperLib.Group.factorConflictGraph A B D` on
   `V := {x : G | ((A : Set G) * B * {x} * D).ncard = m}` and the independent-set theorem
   `PaperLib.Group.isListFactorization_of_isIndepSet_factorConflictGraph`.

## Main definitions

- `PaperLib.DoubleCoset.IsSubsetTransversal`, `PaperLib.Group.factorConflictGraph`.

## Main results

- `PaperLib.DoubleCoset.exists_isSubsetTransversal`,
  `PaperLib.DoubleCoset.IsSubsetTransversal.ncard_eq_card_quotient`.
- `PaperLib.Group.isListFactorization_doubleCoset_iff`,
  `PaperLib.Group.hasShapeFactorization_of_coprime_card`.
- `PaperLib.Set.ncard_powersetCard_eq_choose`,
  `PaperLib.Group.transversal_candidate_card`.
- `PaperLib.Group.exists_normalized_caseOne`, `PaperLib.Group.caseOne_candidate_cards`,
  `PaperLib.Group.exists_normalized_caseTwo_left`, `PaperLib.Group.caseTwo_left_bounds`,
  `PaperLib.Group.exists_normalized_caseTwo_right`, `PaperLib.Group.caseTwo_right_bounds`.
- `PaperLib.Group.factorConflictGraph_adj`,
  `PaperLib.Group.isListFactorization_of_isIndepSet_factorConflictGraph`.

## References

- S. Szabó and A. D. Sands, *Factoring Groups into Subsets*, Chapman and Hall/CRC, 2009,
  `doi:10.1201/9781420090475`.
- M. Kabenyuk, *Factorizations of simple groups of order 168 and 360*, 2024, `arXiv:2401.09306`.
-/

public section

open scoped Pointwise

namespace PaperLib

/-! ### 1. Double-Coset Transversals and Factorization Criterion -/

namespace DoubleCoset

section Transversal

variable {G : Type*} [Group G]

/-- A subset `T : Set G` is a double-coset transversal for `(A, B)` if `t ↦ DoubleCoset.mk A B t`
maps `T` bijectively onto `DoubleCoset.Quotient (A : Set G) (B : Set G)`. -/
@[expose]
def IsSubsetTransversal (A B : Subgroup G) (T : Set G) : Prop :=
  Function.Bijective (fun t : T ↦ _root_.DoubleCoset.mk A B t.1)

/-- Definitional unfolding of `PaperLib.DoubleCoset.IsSubsetTransversal`. -/
theorem isSubsetTransversal_def (A B : Subgroup G) (T : Set G) :
    IsSubsetTransversal A B T =
      Function.Bijective (fun t : T ↦ _root_.DoubleCoset.mk A B t.1) := rfl

/-- Bijectivity characterization of `PaperLib.DoubleCoset.IsSubsetTransversal`. -/
@[simp, grind =]
theorem isSubsetTransversal_iff {A B : Subgroup G} {T : Set G} :
    IsSubsetTransversal A B T ↔
      Function.Bijective (fun t : T ↦ _root_.DoubleCoset.mk A B t.1) := Iff.rfl

/-- Every pair `(A, B)` of subgroups admits a canonical double-coset transversal via
`Quotient.out`. -/
theorem exists_isSubsetTransversal (A B : Subgroup G) :
    ∃ T : Set G, IsSubsetTransversal A B T := by
  let T : Set G :=
    _root_.Set.range (Quotient.out : _root_.DoubleCoset.Quotient (A : Set G) (B : Set G) → G)
  refine ⟨T, ?_, ?_⟩
  · rintro ⟨x, q₁, rfl⟩ ⟨y, q₂, rfl⟩ hxy
    have hq : q₁ = q₂ := (Quotient.out_eq' q₁).symm.trans (hxy.trans (Quotient.out_eq' q₂))
    subst hq; rfl
  · intro q
    exact ⟨⟨q.out, q, rfl⟩, Quotient.out_eq' q⟩

/-- Cardinality identity relating a double-coset transversal and the double-coset quotient. -/
theorem IsSubsetTransversal.ncard_eq_card_quotient {A B : Subgroup G} {T : Set G}
    (hT : IsSubsetTransversal A B T) :
    T.ncard = Nat.card (_root_.DoubleCoset.Quotient (A : Set G) (B : Set G)) := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective _ (isSubsetTransversal_iff.mp hT))

end Transversal

end DoubleCoset

namespace Group

section DoubleCosetCriterion

variable {G : Type*} [Group G]

private def tripleFactorEquiv (A B C : Set G) :
    ((i : Fin [A, B, C].length) → [A, B, C][i]) ≃ A × B × C :=
  (consFactorEquiv A [B, C]).trans
    (Equiv.prodCongr (Equiv.refl _) ((consFactorEquiv B [C]).trans
      (Equiv.prodCongr (Equiv.refl _) (singletonFactorEquiv C))))

private lemma listFactorProd_tripleFactorEquiv_symm (A B C : Set G) (p : A × B × C) :
    listFactorProd [A, B, C] ((tripleFactorEquiv A B C).symm p) =
      (p.1 : G) * (p.2.1 : G) * (p.2.2 : G) := by
  rcases p with ⟨a, b, c⟩
  change listFactorProd [A, B, C] ((consFactorEquiv A [B, C]).symm
    (a, (consFactorEquiv B [C]).symm (b, (singletonFactorEquiv C).symm c))) = _
  rw [listFactorProd_consFactorEquiv_symm, listFactorProd_consFactorEquiv_symm,
    listFactorProd_singletonFactorEquiv_symm, mul_assoc]

private def quadFactorEquiv (A B C D : Set G) :
    ((i : Fin [A, B, C, D].length) → [A, B, C, D][i]) ≃ A × B × C × D :=
  (consFactorEquiv A [B, C, D]).trans
    (Equiv.prodCongr (Equiv.refl _) (tripleFactorEquiv B C D))

private lemma listFactorProd_quadFactorEquiv_symm (A B C D : Set G) (p : A × B × C × D) :
    listFactorProd [A, B, C, D] ((quadFactorEquiv A B C D).symm p) =
      (p.1 : G) * (p.2.1 : G) * (p.2.2.1 : G) * (p.2.2.2 : G) := by
  rcases p with ⟨a, b, c, d⟩
  change listFactorProd [A, B, C, D] ((consFactorEquiv A [B, C, D]).symm
    (a, (tripleFactorEquiv B C D).symm (b, c, d))) = _
  rw [listFactorProd_consFactorEquiv_symm, listFactorProd_tripleFactorEquiv_symm]
  simp only [mul_assoc]

/-- **Double-coset factorization characterization**: for subgroups `A, B ≤ G` and a double-coset
transversal `T` of `A \ G / B`, `[A, T, B]` is a subset factorization of `G` if and only if
`∀ x : G, MulAut.conj x • A ⊓ B = ⊥`. -/
theorem isListFactorization_doubleCoset_iff {A B : Subgroup G} {T : Set G}
    (hT : DoubleCoset.IsSubsetTransversal A B T) :
    IsListFactorization G [(A : Set G), T, (B : Set G)] ↔
      ∀ x : G, MulAut.conj x • A ⊓ B = ⊥ := by
  rw [DoubleCoset.isSubsetTransversal_iff] at hT
  rw [isListFactorization_iff, ← Equiv.bijective_comp (tripleFactorEquiv (A : Set G) T B).symm]
  refine ⟨fun hbij x ↦ ?_, fun hconj ↦ ⟨?_, ?_⟩⟩
  · rw [eq_bot_iff]; intro y hy
    obtain ⟨hyA, hyB⟩ := Subgroup.mem_inf.mp hy
    obtain ⟨t, ht⟩ := hT.2 (_root_.DoubleCoset.mk A B x⁻¹)
    obtain ⟨a₀, ha₀, b₀, hb₀, hxinv⟩ := _root_.DoubleCoset.eq.mp (by simpa using ht :
      _root_.DoubleCoset.mk A B t.1 = _root_.DoubleCoset.mk A B x⁻¹)
    have hx : x = b₀⁻¹ * t.1⁻¹ * a₀⁻¹ := by
      have h1 := congrArg Inv.inv hxinv
      simpa [mul_assoc] using h1
    change y ∈ MulAut.conj x • A at hyA
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply] at hyA
    have ha_mem : a₀⁻¹ * (x⁻¹ * y * x) * a₀ ∈ A :=
      A.mul_mem (A.mul_mem (A.inv_mem ha₀) hyA) ha₀
    have hb_mem : b₀ * y * b₀⁻¹ ∈ B := B.mul_mem (B.mul_mem hb₀ hyB) (B.inv_mem hb₀)
    have heq_prod : (⟨a₀⁻¹ * (x⁻¹ * y * x) * a₀, ha_mem⟩ : A).1 * t.1 * (1 : B).1 =
        (1 : A).1 * t.1 * (⟨b₀ * y * b₀⁻¹, hb_mem⟩ : B).1 := by
      have hxt : t.1⁻¹ * (a₀⁻¹ * (x⁻¹ * y * x) * a₀) * t.1 = b₀ * y * b₀⁻¹ := by rw [hx]; group
      calc (a₀⁻¹ * (x⁻¹ * y * x) * a₀) * t.1 * 1
          = t.1 * (t.1⁻¹ * (a₀⁻¹ * (x⁻¹ * y * x) * a₀) * t.1) := by group
        _ = 1 * t.1 * (b₀ * y * b₀⁻¹) := by rw [hxt, one_mul]
    have hpair := @hbij.1 (⟨a₀⁻¹ * (x⁻¹ * y * x) * a₀, ha_mem⟩, t, 1)
      (1, t, ⟨b₀ * y * b₀⁻¹, hb_mem⟩) (by
        simpa only [Function.comp_apply, listFactorProd_tripleFactorEquiv_symm] using heq_prod)
    have hb_eq : (1 : B) = ⟨b₀ * y * b₀⁻¹, hb_mem⟩ :=
      (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).2
    have hy1 : b₀ * y * b₀⁻¹ = 1 := (congrArg Subtype.val hb_eq).symm
    exact Subgroup.mem_bot.mpr (by calc y = b₀⁻¹ * (b₀ * y * b₀⁻¹) * b₀ := by group
      _ = 1 := by rw [hy1]; group)
  · rintro ⟨a₁, t₁, b₁⟩ ⟨a₂, t₂, b₂⟩ heq
    simp only [Function.comp_apply, listFactorProd_tripleFactorEquiv_symm] at heq
    have ht_mk : _root_.DoubleCoset.mk A B t₁.1 = _root_.DoubleCoset.mk A B t₂.1 := by
      rw [_root_.DoubleCoset.eq]
      refine ⟨a₂⁻¹ * a₁, A.mul_mem (A.inv_mem a₂.2) a₁.2, b₁ * b₂⁻¹,
        B.mul_mem b₁.2 (B.inv_mem b₂.2), ?_⟩
      calc t₂.1 = a₂.1⁻¹ * (a₂.1 * t₂.1 * b₂.1) * b₂.1⁻¹ := by group
        _ = a₂.1⁻¹ * (a₁.1 * t₁.1 * b₁.1) * b₂.1⁻¹ := by rw [← heq]
        _ = a₂.1⁻¹ * a₁.1 * t₁.1 * (b₁.1 * b₂.1⁻¹) := by group
    have ht_eq : t₁ = t₂ := hT.1 ht_mk
    subst ht_eq
    have hcomm_mem : (b₂ : G) * (b₁ : G)⁻¹ ∈ MulAut.conj t₁.1⁻¹ • A ⊓ B := by
      refine Subgroup.mem_inf.mpr ⟨?_, B.mul_mem b₂.2 (B.inv_mem b₁.2)⟩
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply,
        inv_inv]
      have hconj_eq : t₁.1 * ((b₂ : G) * (b₁ : G)⁻¹) * t₁.1⁻¹ = (a₂ : G)⁻¹ * (a₁ : G) := by
        calc t₁.1 * ((b₂ : G) * (b₁ : G)⁻¹) * t₁.1⁻¹
            = (a₂ : G)⁻¹ * ((a₂ : G) * t₁.1 * (b₂ : G)) * (b₁ : G)⁻¹ * t₁.1⁻¹ := by
              simp [mul_assoc]
          _ = (a₂ : G)⁻¹ * ((a₁ : G) * t₁.1 * (b₁ : G)) * (b₁ : G)⁻¹ * t₁.1⁻¹ := by rw [← heq]
          _ = (a₂ : G)⁻¹ * (a₁ : G) := by simp [mul_assoc]
      exact hconj_eq ▸ A.mul_mem (A.inv_mem a₂.2) a₁.2
    have hb12 : (b₂ : G) * (b₁ : G)⁻¹ = 1 :=
      Subgroup.mem_bot.mp ((hconj t₁.1⁻¹) ▸ hcomm_mem)
    have hb_eq : b₁ = b₂ := Subtype.ext (eq_of_mul_inv_eq_one hb12).symm
    subst hb_eq
    have ha_eq : a₁ = a₂ := Subtype.ext (mul_right_cancel (mul_right_cancel heq))
    exact Prod.ext ha_eq (Prod.ext rfl rfl)
  · intro g
    obtain ⟨t, ht⟩ := hT.2 (_root_.DoubleCoset.mk A B g)
    obtain ⟨a, ha, b, hb, hab⟩ := _root_.DoubleCoset.eq.mp (by simpa using ht :
      _root_.DoubleCoset.mk A B t.1 = _root_.DoubleCoset.mk A B g)
    refine ⟨(⟨a, ha⟩, t, ⟨b, hb⟩), ?_⟩
    rw [Function.comp_apply, listFactorProd_tripleFactorEquiv_symm]; exact hab.symm

/-- **Coprime-order double-coset factorization**: in a finite group `G`, any two subgroups
`A, B ≤ G` of coprime orders yield a shape factorization `[Nat.card A, Nat.card G / (Nat.card A *
Nat.card B), Nat.card B]`. -/
theorem hasShapeFactorization_of_coprime_card [Finite G] {A B : Subgroup G}
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    HasShapeFactorization G [Nat.card A, Nat.card G / (Nat.card A * Nat.card B), Nat.card B] := by
  obtain ⟨T, hT⟩ := DoubleCoset.exists_isSubsetTransversal A B
  have hfact : IsListFactorization G [(A : Set G), T, (B : Set G)] := by
    rw [isListFactorization_doubleCoset_iff hT]
    intro x
    have hcard_conj : Nat.card ↥(MulAut.conj x • A) = Nat.card A := by
      let he : ↥(MulAut.conj x • A) ≃ A :=
        { toFun := fun y ↦ ⟨x⁻¹ * y.1 * x, by
            have hy : y.1 ∈ MulAut.conj x • A := y.2
            rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
              MulAut.conj_inv_apply] at hy⟩
          invFun := fun y ↦ ⟨x * y.1 * x⁻¹, by
            rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
              MulAut.conj_inv_apply]
            have hxy : x⁻¹ * (x * y.1 * x⁻¹) * x = y.1 := by group
            rw [hxy]; exact y.2⟩
          left_inv := fun y ↦ Subtype.ext (by group)
          right_inv := fun y ↦ Subtype.ext (by group) }
      exact Nat.card_congr he
    exact disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard (hcard_conj.symm ▸ hcop))
  obtain ⟨hfin, hprod⟩ := hfact.finite_and_prod_ncard
  have hTcard : T.ncard = Nat.card G / (Nat.card A * Nat.card B) := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
    have hA_eq : (A : Set G).ncard = Nat.card A := (Nat.card_coe_set_eq _).symm
    have hB_eq : (B : Set G).ncard = Nat.card B := (Nat.card_coe_set_eq _).symm
    rw [hA_eq, hB_eq] at hprod
    have hpos : 0 < Nat.card A * Nat.card B := mul_pos Nat.card_pos Nat.card_pos
    exact Nat.eq_div_of_mul_eq_left hpos.ne' (by rw [← hprod]; ring)
  exact ⟨[(A : Set G), T, (B : Set G)], hfact,
    List.Forall₂.cons ⟨_root_.Set.toFinite _, (Nat.card_coe_set_eq _).symm⟩
      (List.Forall₂.cons ⟨hfin T (by simp), hTcard⟩
        (List.Forall₂.cons ⟨_root_.Set.toFinite _, (Nat.card_coe_set_eq _).symm⟩
          List.Forall₂.nil))⟩

end DoubleCosetCriterion

end Group

/-! ### 2. Coset Counting, Binomial Formulas, and Normalization in Cases 1 and 2 -/

namespace Set

/-- Number of `k`-element subsets of a finite set `S : Set α` is `S.ncard.choose k`. -/
theorem ncard_powersetCard_eq_choose {α : Type*} {S : Set α} (hS : S.Finite) (k : ℕ) :
    Nat.card {T : Set α // T ⊆ S ∧ T.ncard = k} = S.ncard.choose k := by
  classical
  let F := hS.toFinset
  let e : {T : Set α // T ⊆ S ∧ T.ncard = k} ≃ F.powersetCard k :=
    { toFun := fun ⟨T, hTS, hTk⟩ ↦
        ⟨(hS.subset hTS).toFinset, Finset.mem_powersetCard.mpr ⟨fun x hx ↦
          hS.mem_toFinset.mpr (hTS ((hS.subset hTS).mem_toFinset.mp hx)), by
          rwa [← _root_.Set.ncard_coe_finset, _root_.Set.Finite.coe_toFinset]⟩⟩
      invFun := fun ⟨t, ht⟩ ↦
        ⟨(t : Set α), fun x hx ↦ hS.mem_toFinset.mp ((Finset.mem_powersetCard.mp ht).1 hx), by
          rw [_root_.Set.ncard_coe_finset]; exact (Finset.mem_powersetCard.mp ht).2⟩
      left_inv := fun ⟨T, hTS, hTk⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨t, ht⟩ ↦ Subtype.ext (by simp) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    ← _root_.Set.ncard_coe_finset, _root_.Set.Finite.coe_toFinset]

end Set

namespace Group

section CountingAndCases

variable {G : Type*} [Group G]

private lemma mem_mul_singleton_subgroup {A : Subgroup G} {d x : G} :
    x ∈ (A : Set G) * {d} ↔ x * d⁻¹ ∈ A := by
  simp only [_root_.Set.mem_mul, _root_.Set.mem_singleton_iff, SetLike.mem_coe]
  refine ⟨fun ⟨a, ha, y, hy, hxy⟩ ↦ ?_, fun h ↦ ⟨x * d⁻¹, h, d, rfl, by simp⟩⟩
  subst hy; rw [← hxy]; simpa using ha

private lemma mem_singleton_mul_subgroup {D : Subgroup G} {a x : G} :
    x ∈ {a} * (D : Set G) ↔ a⁻¹ * x ∈ D := by
  simp only [_root_.Set.mem_mul, _root_.Set.mem_singleton_iff, SetLike.mem_coe]
  refine ⟨fun ⟨y, hy, d, hd, hxy⟩ ↦ ?_, fun h ↦ ⟨a, rfl, a⁻¹ * x, h, by simp⟩⟩
  subst hy; rw [← hxy]; simpa using hd

private lemma transversal_avoid_right_ncard [Finite G] (A : Subgroup G) {W D : Set G}
    (hW : Subgroup.IsComplement (A : Set G) W)
    (hD : _root_.Set.InjOn (fun d : G ↦ (A : Set G) * {d}) D) :
    {w ∈ W | w ∉ (A : Set G) * D}.ncard = A.index - D.ncard := by
  let I : Set G := W ∩ ((A : Set G) * D)
  let W' : Set G := {w ∈ W | w ∉ (A : Set G) * D}
  let rep : G → A × W := fun g ↦ (hW.2 g).choose
  have hrep : ∀ g : G, (rep g).1.1 * (rep g).2.1 = g := fun g ↦ (hW.2 g).choose_spec
  let φ : D → I := fun d ↦ ⟨(rep d.1).2.1, (rep d.1).2.2, ⟨(rep d.1).1.1⁻¹,
    A.inv_mem (rep d.1).1.2, d.1, d.2, by
      calc (rep d.1).1.1⁻¹ * d.1 = (rep d.1).1.1⁻¹ * ((rep d.1).1.1 * (rep d.1).2.1) := by
            rw [hrep d.1]
        _ = (rep d.1).2.1 := by group⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun d₁ d₂ h12 ↦ ?_, fun w ↦ ?_⟩
    · have hw : (rep d₁.1).2.1 = (rep d₂.1).2.1 := congrArg (fun z : I ↦ z.1) h12
      have hd₁₂ : d₁.1 * d₂.1⁻¹ ∈ A := by
        have : d₁.1 * d₂.1⁻¹ = (rep d₁.1).1.1 * (rep d₂.1).1.1⁻¹ := by
          calc d₁.1 * d₂.1⁻¹ = ((rep d₁.1).1.1 * (rep d₁.1).2.1) *
                ((rep d₂.1).1.1 * (rep d₂.1).2.1)⁻¹ := by rw [hrep d₁.1, hrep d₂.1]
            _ = (rep d₁.1).1.1 * (rep d₂.1).1.1⁻¹ := by rw [hw]; group
        exact this ▸ A.mul_mem (rep d₁.1).1.2 (A.inv_mem (rep d₂.1).1.2)
      have hcos : (A : Set G) * {d₁.1} = (A : Set G) * {d₂.1} := by
        ext x; simp only [mem_mul_singleton_subgroup]
        exact ⟨fun hx ↦ (by group : x * d₂.1⁻¹ = (x * d₁.1⁻¹) * (d₁.1 * d₂.1⁻¹)) ▸
          A.mul_mem hx hd₁₂, fun hx ↦ (by group : x * d₁.1⁻¹ = (x * d₂.1⁻¹) * (d₁.1 * d₂.1⁻¹)⁻¹) ▸
          A.mul_mem hx (A.inv_mem hd₁₂)⟩
      exact Subtype.ext (hD d₁.2 d₂.2 hcos)
    · obtain ⟨a, ha, d, hd, had⟩ := _root_.Set.mem_mul.mp w.2.2
      have hd_eq : d = a⁻¹ * w.1 := by rw [← had]; group
      have heq := @hW.1 (rep d) (⟨a⁻¹, A.inv_mem ha⟩, ⟨w.1, w.2.1⟩) ((hrep d).trans hd_eq)
      exact ⟨⟨d, hd⟩, Subtype.ext (congrArg (fun z : W ↦ z.1) (Prod.ext_iff.mp heq).2)⟩
  have hI : I.ncard = D.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm
  have hunion : W' ∪ I = W := _root_.Set.sdiff_union_inter W ((A : Set G) * D)
  have hdisj : Disjoint W' I := disjoint_sdiff_self_left.mono_right _root_.Set.inter_subset_right
  have hadd := _root_.Set.ncard_union_eq hdisj (_root_.Set.toFinite W') (_root_.Set.toFinite I)
  rw [hunion, hI, hW.ncard_right] at hadd; change W'.ncard = A.index - D.ncard; omega

private lemma transversal_avoid_left_ncard [Finite G] (D : Subgroup G) {U A : Set G}
    (hU : Subgroup.IsComplement U (D : Set G))
    (hA : _root_.Set.InjOn (fun a : G ↦ {a} * (D : Set G)) A) :
    {u ∈ U | u ∉ A * (D : Set G)}.ncard = D.index - A.ncard := by
  let I : Set G := U ∩ (A * (D : Set G))
  let U' : Set G := {u ∈ U | u ∉ A * (D : Set G)}
  let rep : G → U × D := fun g ↦ (hU.2 g).choose
  have hrep : ∀ g : G, (rep g).1.1 * (rep g).2.1 = g := fun g ↦ (hU.2 g).choose_spec
  let φ : A → I := fun a ↦ ⟨(rep a.1).1.1, (rep a.1).1.2, ⟨a.1, a.2, (rep a.1).2.1⁻¹,
    D.inv_mem (rep a.1).2.2, by
      calc a.1 * (rep a.1).2.1⁻¹ = ((rep a.1).1.1 * (rep a.1).2.1) * (rep a.1).2.1⁻¹ := by
            rw [hrep a.1]
        _ = (rep a.1).1.1 := by group⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun a₁ a₂ h12 ↦ ?_, fun u ↦ ?_⟩
    · have hu : (rep a₁.1).1.1 = (rep a₂.1).1.1 := congrArg (fun z : I ↦ z.1) h12
      have ha₁₂ : a₁.1⁻¹ * a₂.1 ∈ D := by
        have : a₁.1⁻¹ * a₂.1 = (rep a₁.1).2.1⁻¹ * (rep a₂.1).2.1 := by
          calc a₁.1⁻¹ * a₂.1 = ((rep a₁.1).1.1 * (rep a₁.1).2.1)⁻¹ *
                ((rep a₂.1).1.1 * (rep a₂.1).2.1) := by rw [hrep a₁.1, hrep a₂.1]
            _ = (rep a₁.1).2.1⁻¹ * (rep a₂.1).2.1 := by rw [hu]; group
        exact this ▸ D.mul_mem (D.inv_mem (rep a₁.1).2.2) (rep a₂.1).2.2
      have hcos : {a₁.1} * (D : Set G) = {a₂.1} * (D : Set G) := by
        ext x; simp only [mem_singleton_mul_subgroup]
        exact ⟨fun hx ↦ (by group : a₂.1⁻¹ * x = (a₁.1⁻¹ * a₂.1)⁻¹ * (a₁.1⁻¹ * x)) ▸
          D.mul_mem (D.inv_mem ha₁₂) hx,
          fun hx ↦ (by group : a₁.1⁻¹ * x = (a₁.1⁻¹ * a₂.1) * (a₂.1⁻¹ * x)) ▸
          D.mul_mem ha₁₂ hx⟩
      exact Subtype.ext (hA a₁.2 a₂.2 hcos)
    · obtain ⟨a, ha, d, hd, had⟩ := _root_.Set.mem_mul.mp u.2.2
      have ha_eq : a = u.1 * d⁻¹ := by rw [← had]; group
      have heq := @hU.1 (rep a) (⟨u.1, u.2.1⟩, ⟨d⁻¹, D.inv_mem hd⟩) ((hrep a).trans ha_eq)
      exact ⟨⟨a, ha⟩, Subtype.ext (congrArg (fun z : U ↦ z.1) (Prod.ext_iff.mp heq).1)⟩
  have hI : I.ncard = A.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm
  have hunion : U' ∪ I = U := _root_.Set.sdiff_union_inter U (A * (D : Set G))
  have hdisj : Disjoint U' I := disjoint_sdiff_self_left.mono_right _root_.Set.inter_subset_right
  have hadd := _root_.Set.ncard_union_eq hdisj (_root_.Set.toFinite U') (_root_.Set.toFinite I)
  rw [hunion, hI, hU.ncard_left] at hadd; change U'.ncard = D.index - A.ncard; omega

/-- Candidate count for normalized `(b - 1)`-element transversal subsets avoiding `(A : Set G) * D`
when `D` occupies `D.ncard` distinct right cosets of `A`. -/
theorem transversal_candidate_card [Finite G] (A : Subgroup G) {W D : Set G}
    (hW : Subgroup.IsComplement (A : Set G) W)
    (hD : _root_.Set.InjOn (fun d : G ↦ (A : Set G) * {d}) D) (b : ℕ) :
    Nat.card {B' : Set G // B' ⊆ {w ∈ W | w ∉ (A : Set G) * D} ∧ B'.ncard = b - 1} =
      Nat.choose (A.index - D.ncard) (b - 1) := by
  rw [Set.ncard_powersetCard_eq_choose (_root_.Set.toFinite _),
    transversal_avoid_right_ncard A hW hD]

private lemma normalize_right_transversal_factor (A : Subgroup G) {W B C D : Set G}
    (hW : Subgroup.IsComplement (A : Set G) W) (h1W : (1 : G) ∈ W)
    (hfact : IsListFactorization G [(A : Set G), B, C, D]) (h1B : (1 : G) ∈ B) :
    ∃ B₁ : Set G,
      IsListFactorization G [(A : Set G), B₁, C, D] ∧
      B₁ ⊆ W ∧ (1 : G) ∈ B₁ ∧ B₁.ncard = B.ncard := by
  rw [isListFactorization_iff, ← Equiv.bijective_comp (quadFactorEquiv (A : Set G) B C D).symm]
    at hfact
  let rep : G → A × W := fun g ↦ (hW.2 g).choose
  have hrep : ∀ g : G, (rep g).1.1 * (rep g).2.1 = g := fun g ↦ (hW.2 g).choose_spec
  let B₁ : Set G := _root_.Set.range (fun b : B ↦ (rep b.1).2.1)
  have hinj_rep : Function.Injective (fun b : B ↦ (rep b.1).2.1) := by
    intro b₁ b₂ hbw
    dsimp only at hbw
    obtain ⟨c, _⟩ := hfact.surjective 1
    have h12 : ((rep b₁.1).1.1)⁻¹ * b₁.1 * c.2.2.1.1 * c.2.2.2.1 =
        ((rep b₂.1).1.1)⁻¹ * b₂.1 * c.2.2.1.1 * c.2.2.2.1 := by
      have hb₁ : ((rep b₁.1).1.1)⁻¹ * b₁.1 = (rep b₁.1).2.1 := by
        calc ((rep b₁.1).1.1)⁻¹ * b₁.1
            = ((rep b₁.1).1.1)⁻¹ * ((rep b₁.1).1.1 * (rep b₁.1).2.1) := by rw [hrep b₁.1]
          _ = (rep b₁.1).2.1 := by group
      have hb₂ : ((rep b₂.1).1.1)⁻¹ * b₂.1 = (rep b₂.1).2.1 := by
        calc ((rep b₂.1).1.1)⁻¹ * b₂.1
            = ((rep b₂.1).1.1)⁻¹ * ((rep b₂.1).1.1 * (rep b₂.1).2.1) := by rw [hrep b₂.1]
          _ = (rep b₂.1).2.1 := by group
      rw [hb₁, hb₂, hbw]
    have hpair := @hfact.1
      (⟨((rep b₁.1).1.1)⁻¹, A.inv_mem (rep b₁.1).1.2⟩, b₁, c.2.2.1, c.2.2.2)
      (⟨((rep b₂.1).1.1)⁻¹, A.inv_mem (rep b₂.1).1.2⟩, b₂, c.2.2.1, c.2.2.2) (by
        simpa only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm] using h12)
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).1
  let eB : B ≃ B₁ := Equiv.ofInjective _ hinj_rep
  let φ : A × B × C × D ≃ A × B₁ × C × D :=
    { toFun := fun ⟨a, b, c, d⟩ ↦ (⟨a.1 * (rep b.1).1.1, A.mul_mem a.2 (rep b.1).1.2⟩, eB b, c, d)
      invFun := fun ⟨a, w, c, d⟩ ↦ (⟨a.1 * ((rep (eB.symm w).1).1.1)⁻¹,
        A.mul_mem a.2 (A.inv_mem (rep (eB.symm w).1).1.2)⟩, eB.symm w, c, d)
      left_inv := fun ⟨a, b, c, d⟩ ↦ Prod.ext (Subtype.ext (by simp [eB]))
        (Prod.ext (eB.symm_apply_apply b) rfl)
      right_inv := fun ⟨a, w, c, d⟩ ↦ Prod.ext (Subtype.ext (by simp))
        (Prod.ext (eB.apply_symm_apply w) rfl) }
  have hcomp : (listFactorProd [(A : Set G), B₁, C, D] ∘
      (quadFactorEquiv (A : Set G) B₁ C D).symm) ∘ φ =
      listFactorProd [(A : Set G), B, C, D] ∘ (quadFactorEquiv (A : Set G) B C D).symm := by
    ext ⟨a, b, c, d⟩
    simp only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm, φ, eB]
    calc (a.1 * (rep b.1).1.1) * (rep b.1).2.1 * c.1 * d.1
        = a.1 * ((rep b.1).1.1 * (rep b.1).2.1) * c.1 * d.1 := by group
      _ = a.1 * b.1 * c.1 * d.1 := by rw [hrep b.1]
  have hbij₁ : Function.Bijective (listFactorProd [(A : Set G), B₁, C, D] ∘
      (quadFactorEquiv (A : Set G) B₁ C D).symm) := by
    rw [← Equiv.bijective_comp φ, hcomp]; exact hfact
  have h1_rep : (rep 1).2.1 = 1 := by
    have heq := @hW.1 (rep 1) (1, ⟨1, h1W⟩) ((hrep 1).trans (mul_one (1 : G)).symm)
    exact congrArg Subtype.val (Prod.ext_iff.mp heq).2
  refine ⟨B₁, ?_, ?_, ?_, ?_⟩
  · rwa [isListFactorization_iff,
      ← Equiv.bijective_comp (quadFactorEquiv (A : Set G) B₁ C D).symm]
  · rintro _ ⟨b, rfl⟩; exact (rep b.1).2.2
  · exact ⟨⟨1, h1B⟩, h1_rep⟩
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact (Nat.card_congr eB).symm

private lemma normalize_left_transversal_factor (D : Subgroup G) {U A B C : Set G}
    (hU : Subgroup.IsComplement U (D : Set G)) (h1U : (1 : G) ∈ U)
    (hfact : IsListFactorization G [A, B, C, (D : Set G)]) (h1C : (1 : G) ∈ C) :
    ∃ C₁ : Set G,
      IsListFactorization G [A, B, C₁, (D : Set G)] ∧
      C₁ ⊆ U ∧ (1 : G) ∈ C₁ ∧ C₁.ncard = C.ncard := by
  rw [isListFactorization_iff, ← Equiv.bijective_comp (quadFactorEquiv A B C (D : Set G)).symm]
    at hfact
  let rep : G → U × D := fun g ↦ (hU.2 g).choose
  have hrep : ∀ g : G, (rep g).1.1 * (rep g).2.1 = g := fun g ↦ (hU.2 g).choose_spec
  let C₁ : Set G := _root_.Set.range (fun c : C ↦ (rep c.1).1.1)
  have hinj_rep : Function.Injective (fun c : C ↦ (rep c.1).1.1) := by
    intro c₁ c₂ hcu
    dsimp only at hcu
    obtain ⟨a, _⟩ := hfact.surjective 1
    have h12 : a.1.1 * a.2.1.1 * c₁.1 * ((rep c₁.1).2.1)⁻¹ =
        a.1.1 * a.2.1.1 * c₂.1 * ((rep c₂.1).2.1)⁻¹ := by
      have hc₁ : c₁.1 * ((rep c₁.1).2.1)⁻¹ = (rep c₁.1).1.1 := by
        calc c₁.1 * ((rep c₁.1).2.1)⁻¹
            = ((rep c₁.1).1.1 * (rep c₁.1).2.1) * ((rep c₁.1).2.1)⁻¹ := by rw [hrep c₁.1]
          _ = (rep c₁.1).1.1 := by group
      have hc₂ : c₂.1 * ((rep c₂.1).2.1)⁻¹ = (rep c₂.1).1.1 := by
        calc c₂.1 * ((rep c₂.1).2.1)⁻¹
            = ((rep c₂.1).1.1 * (rep c₂.1).2.1) * ((rep c₂.1).2.1)⁻¹ := by rw [hrep c₂.1]
          _ = (rep c₂.1).1.1 := by group
      calc a.1.1 * a.2.1.1 * c₁.1 * ((rep c₁.1).2.1)⁻¹
          = a.1.1 * a.2.1.1 * (c₁.1 * ((rep c₁.1).2.1)⁻¹) := by group
        _ = a.1.1 * a.2.1.1 * (rep c₁.1).1.1 := by rw [hc₁]
        _ = a.1.1 * a.2.1.1 * (rep c₂.1).1.1 := by rw [hcu]
        _ = a.1.1 * a.2.1.1 * (c₂.1 * ((rep c₂.1).2.1)⁻¹) := by rw [hc₂]
        _ = a.1.1 * a.2.1.1 * c₂.1 * ((rep c₂.1).2.1)⁻¹ := by group
    have hpair := @hfact.1
      (a.1, a.2.1, c₁, ⟨((rep c₁.1).2.1)⁻¹, D.inv_mem (rep c₁.1).2.2⟩)
      (a.1, a.2.1, c₂, ⟨((rep c₂.1).2.1)⁻¹, D.inv_mem (rep c₂.1).2.2⟩) (by
        simpa only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm] using h12)
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).2).1
  let eC : C ≃ C₁ := Equiv.ofInjective _ hinj_rep
  let φ : A × B × C × D ≃ A × B × C₁ × D :=
    { toFun := fun ⟨a, b, c, d⟩ ↦ (a, b, eC c,
        ⟨(rep c.1).2.1 * d.1, D.mul_mem (rep c.1).2.2 d.2⟩)
      invFun := fun ⟨a, b, u, d⟩ ↦ (a, b, eC.symm u,
        ⟨((rep (eC.symm u).1).2.1)⁻¹ * d.1, D.mul_mem (D.inv_mem (rep (eC.symm u).1).2.2) d.2⟩)
      left_inv := fun ⟨a, b, c, d⟩ ↦ Prod.ext rfl (Prod.ext rfl
        (Prod.ext (eC.symm_apply_apply c) (Subtype.ext (by simp [eC]))))
      right_inv := fun ⟨a, b, u, d⟩ ↦ Prod.ext rfl (Prod.ext rfl
        (Prod.ext (eC.apply_symm_apply u) (Subtype.ext (by simp)))) }
  have hcomp : (listFactorProd [A, B, C₁, (D : Set G)] ∘
      (quadFactorEquiv A B C₁ (D : Set G)).symm) ∘ φ =
      listFactorProd [A, B, C, (D : Set G)] ∘ (quadFactorEquiv A B C (D : Set G)).symm := by
    ext ⟨a, b, c, d⟩
    simp only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm, φ, eC]
    calc a.1 * b.1 * (rep c.1).1.1 * ((rep c.1).2.1 * d.1)
        = a.1 * b.1 * ((rep c.1).1.1 * (rep c.1).2.1) * d.1 := by group
      _ = a.1 * b.1 * c.1 * d.1 := by rw [hrep c.1]
  have hbij₁ : Function.Bijective (listFactorProd [A, B, C₁, (D : Set G)] ∘
      (quadFactorEquiv A B C₁ (D : Set G)).symm) := by
    rw [← Equiv.bijective_comp φ, hcomp]; exact hfact
  have h1_rep : (rep 1).1.1 = 1 := by
    have heq := @hU.1 (rep 1) (⟨1, h1U⟩, 1) ((hrep 1).trans (mul_one (1 : G)).symm)
    exact congrArg Subtype.val (Prod.ext_iff.mp heq).1
  refine ⟨C₁, ?_, ?_, ?_, ?_⟩
  · rwa [isListFactorization_iff,
      ← Equiv.bijective_comp (quadFactorEquiv A B C₁ (D : Set G)).symm]
  · rintro _ ⟨c, rfl⟩; exact (rep c.1).1.2
  · exact ⟨⟨1, h1C⟩, h1_rep⟩
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact (Nat.card_congr eC).symm

private lemma shift_quad_middle_factors {A B C D : Set G}
    (hfact : IsListFactorization G [A, B, C, D]) (l r s t : G)
    (hA : ∀ a ∈ A, a * l⁻¹ ∈ A ∧ a * l ∈ A) (hD : ∀ d ∈ D, t⁻¹ * d ∈ D ∧ t * d ∈ D) :
    IsListFactorization G
      [A, (fun x ↦ l * x * r) '' B, (fun x ↦ r⁻¹ * x * t) '' C, D] ∧
      ((fun x ↦ l * x * r) '' B).ncard = B.ncard ∧
      ((fun x ↦ r⁻¹ * x * t) '' C).ncard = C.ncard := by
  let _ := s
  let B₀ : Set G := (fun x ↦ l * x * r) '' B
  let C₀ : Set G := (fun x ↦ r⁻¹ * x * t) '' C
  have hinjB : Function.Injective (fun x : G ↦ l * x * r) := fun x y hxy ↦
    mul_left_cancel (mul_right_cancel hxy)
  have hinjC : Function.Injective (fun x : G ↦ r⁻¹ * x * t) := fun x y hxy ↦
    mul_left_cancel (mul_right_cancel hxy)
  let eB : B ≃ B₀ :=
    { toFun := fun b ↦ ⟨l * b.1 * r, b.1, b.2, rfl⟩
      invFun := fun y ↦ ⟨l⁻¹ * y.1 * r⁻¹, by
        rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy]; simpa [mul_assoc] using hx⟩
      left_inv := fun b ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun y ↦ Subtype.ext (by simp [mul_assoc]) }
  let eC : C ≃ C₀ :=
    { toFun := fun c ↦ ⟨r⁻¹ * c.1 * t, c.1, c.2, rfl⟩
      invFun := fun y ↦ ⟨r * y.1 * t⁻¹, by
        rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy]; simpa [mul_assoc] using hx⟩
      left_inv := fun c ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun y ↦ Subtype.ext (by simp [mul_assoc]) }
  let φ : A × B × C × D ≃ A × B₀ × C₀ × D :=
    { toFun := fun ⟨a, b, c, d⟩ ↦
        (⟨a.1 * l⁻¹, (hA a.1 a.2).1⟩, eB b, eC c, ⟨t⁻¹ * d.1, (hD d.1 d.2).1⟩)
      invFun := fun ⟨a, b, c, d⟩ ↦
        (⟨a.1 * l, (hA a.1 a.2).2⟩, eB.symm b, eC.symm c, ⟨t * d.1, (hD d.1 d.2).2⟩)
      left_inv := fun ⟨_, b, c, _⟩ ↦ Prod.ext (Subtype.ext (by simp))
        (Prod.ext (eB.symm_apply_apply b)
          (Prod.ext (eC.symm_apply_apply c) (Subtype.ext (by simp))))
      right_inv := fun ⟨_, b, c, _⟩ ↦ Prod.ext (Subtype.ext (by simp))
        (Prod.ext (eB.apply_symm_apply b)
          (Prod.ext (eC.apply_symm_apply c) (Subtype.ext (by simp)))) }
  have hcomp : (listFactorProd [A, B₀, C₀, D] ∘ (quadFactorEquiv A B₀ C₀ D).symm) ∘ φ =
      listFactorProd [A, B, C, D] ∘ (quadFactorEquiv A B C D).symm := by
    ext ⟨a, b, c, d⟩
    change listFactorProd [A, B₀, C₀, D] ((quadFactorEquiv A B₀ C₀ D).symm (φ (a, b, c, d))) =
      listFactorProd [A, B, C, D] ((quadFactorEquiv A B C D).symm (a, b, c, d))
    rw [listFactorProd_quadFactorEquiv_symm, listFactorProd_quadFactorEquiv_symm]
    dsimp only [φ, eB, eC, Equiv.coe_fn_mk]
    group
  rw [isListFactorization_iff, ← Equiv.bijective_comp (quadFactorEquiv A B C D).symm] at hfact
  refine ⟨?_, _root_.Set.InjOn.ncard_image hinjB.injOn, _root_.Set.InjOn.ncard_image hinjC.injOn⟩
  rw [isListFactorization_iff, ← Equiv.bijective_comp (quadFactorEquiv A B₀ C₀ D).symm,
    ← Equiv.bijective_comp φ, hcomp]
  exact hfact

/-- **General Case 1 normalization**: for subgroups `A, D ≤ G` with right transversal `W` of `A`
(`1 ∈ W`) and left transversal `U` of `D` (`1 ∈ U`), any subset factorization `[A, B, C, D]`
normalizes without changing `A` or `D` into `[A, B₁, C₁, D]` with `1 ∈ B₁ ⊆ W` and `1 ∈ C₁ ⊆ U`. -/
theorem exists_normalized_caseOne (A D : Subgroup G) {W U B C : Set G}
    (hW : Subgroup.IsComplement (A : Set G) W) (h1W : (1 : G) ∈ W)
    (hU : Subgroup.IsComplement U (D : Set G)) (h1U : (1 : G) ∈ U)
    (hfact : IsListFactorization G [(A : Set G), B, C, (D : Set G)]) :
    ∃ B₁ C₁ : Set G,
      IsListFactorization G [(A : Set G), B₁, C₁, (D : Set G)] ∧
      B₁ ⊆ W ∧ C₁ ⊆ U ∧ (1 : G) ∈ B₁ ∧ (1 : G) ∈ C₁ ∧
      B₁.ncard = B.ncard ∧ C₁.ncard = C.ncard := by
  have hbij0 := hfact
  rw [isListFactorization_iff, ← Equiv.bijective_comp (quadFactorEquiv (A : Set G) B C D).symm]
    at hbij0
  obtain ⟨⟨a₀, b₀, c₀, d₀⟩, h1prod⟩ := hbij0.surjective 1
  simp only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm] at h1prod
  obtain ⟨hfact₀, hB₀_nc, hC₀_nc⟩ := shift_quad_middle_factors hfact a₀.1 (a₀.1 * b₀.1)⁻¹ 1 d₀.1
    (fun a ha ↦ ⟨A.mul_mem ha (A.inv_mem a₀.2), A.mul_mem ha a₀.2⟩)
    (fun d hd ↦ ⟨D.mul_mem (D.inv_mem d₀.2) hd, D.mul_mem d₀.2 hd⟩)
  have h1B₀ : (1 : G) ∈ (fun x ↦ a₀.1 * x * (a₀.1 * b₀.1)⁻¹) '' B :=
    ⟨b₀.1, b₀.2, by simp⟩
  have h1C₀ : (1 : G) ∈ (fun x ↦ ((a₀.1 * b₀.1)⁻¹)⁻¹ * x * d₀.1) '' C :=
    ⟨c₀.1, c₀.2, by simpa [mul_assoc] using h1prod⟩
  obtain ⟨B₁, hfact₁, hB₁W, h1B₁, hB₁_nc⟩ :=
    normalize_right_transversal_factor A hW h1W hfact₀ h1B₀
  obtain ⟨C₁, hfact₂, hC₁U, h1C₁, hC₁_nc⟩ :=
    normalize_left_transversal_factor D hU h1U hfact₁ h1C₀
  exact ⟨B₁, C₁, hfact₂, hB₁W, hC₁U, h1B₁, h1C₁, hB₁_nc.trans hB₀_nc, hC₁_nc.trans hC₀_nc⟩

/-- **General Case 2 normalization (left)**: for `A ≤ G`, right transversal `W` of `A` (`1 ∈ W`),
and any subset factorization `[A, B, C, D]`, there exist `B₁ ⊆ W` (`1 ∈ B₁`, `B₁.ncard = B.ncard`)
and `C₁` (`C₁.ncard = C.ncard`) realizing `[A, B₁, C₁, D]` with `D` unchanged. -/
theorem exists_normalized_caseTwo_left (A : Subgroup G) {W B C D : Set G}
    (hW : Subgroup.IsComplement (A : Set G) W) (h1W : (1 : G) ∈ W)
    (hfact : IsListFactorization G [(A : Set G), B, C, D]) :
    ∃ B₁ C₁ : Set G,
      IsListFactorization G [(A : Set G), B₁, C₁, D] ∧
      B₁ ⊆ W ∧ (1 : G) ∈ B₁ ∧ B₁.ncard = B.ncard ∧ C₁.ncard = C.ncard := by
  obtain ⟨b₀, hb₀⟩ := hfact.nonempty_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hfact₀, hB₀_nc, hC₀_nc⟩ := shift_quad_middle_factors hfact 1 b₀⁻¹ 1 1
    (fun a ha ↦ by simpa using ha) (fun d hd ↦ by simpa using hd)
  have h1B₀ : (1 : G) ∈ (fun x ↦ 1 * x * b₀⁻¹) '' B := ⟨b₀, hb₀, by simp⟩
  obtain ⟨B₁, hfact₁, hB₁W, h1B₁, hB₁_nc⟩ :=
    normalize_right_transversal_factor A hW h1W hfact₀ h1B₀
  exact ⟨B₁, (fun x ↦ (b₀⁻¹)⁻¹ * x * 1) '' C, hfact₁, hB₁W, h1B₁, hB₁_nc.trans hB₀_nc, hC₀_nc⟩

/-- **General Case 2 normalization (right dual)**: for `D ≤ G`, left transversal `U` of `D`
(`1 ∈ U`), and any subset factorization `[A, B, C, D]`, there exist `B₁` (`B₁.ncard = B.ncard`)
and `C₁ ⊆ U` (`1 ∈ C₁`, `C₁.ncard = C.ncard`) realizing `[A, B₁, C₁, D]` with `A` unchanged. -/
theorem exists_normalized_caseTwo_right (D : Subgroup G) {U A B C : Set G}
    (hU : Subgroup.IsComplement U (D : Set G)) (h1U : (1 : G) ∈ U)
    (hfact : IsListFactorization G [A, B, C, (D : Set G)]) :
    ∃ B₁ C₁ : Set G,
      IsListFactorization G [A, B₁, C₁, (D : Set G)] ∧
      C₁ ⊆ U ∧ (1 : G) ∈ C₁ ∧ B₁.ncard = B.ncard ∧ C₁.ncard = C.ncard := by
  obtain ⟨c₀, hc₀⟩ :=
    hfact.nonempty_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨hfact₀, hB₀_nc, hC₀_nc⟩ := shift_quad_middle_factors hfact 1 c₀ 1 1
    (fun a ha ↦ by simpa using ha) (fun d hd ↦ by simpa using hd)
  have h1C₀ : (1 : G) ∈ (fun x ↦ c₀⁻¹ * x * 1) '' C := ⟨c₀, hc₀, by simp⟩
  obtain ⟨C₁, hfact₁, hC₁U, h1C₁, hC₁_nc⟩ :=
    normalize_left_transversal_factor D hU h1U hfact₀ h1C₀
  exact ⟨(fun x ↦ 1 * x * c₀) '' B, C₁, hfact₁, hC₁U, h1C₁, hB₀_nc, hC₁_nc.trans hC₀_nc⟩

/-- **General Case 2 counting bounds (left)**: when `IsListFactorization G [(A : Set G), B, C, D]`
has `1 ∈ B ⊆ W`, `1 ∈ C`, `1 ∈ D` and `D` occupies distinct right cosets of `A`, then
`B \ {1} ⊆ {w ∈ W | w ∉ (A : Set G) * D}`, `C \ {1} ⊆ V' ⊆ ((A : Set G) * B * D)ᶜ`, and the
candidate subset counts satisfy the exact binomial formula and `(Nat.card G - m).choose (|C| - 1)`
upper bound. -/
theorem caseTwo_left_bounds [Finite G] (A : Subgroup G) {W B C D : Set G}
    (hW : Subgroup.IsComplement (A : Set G) W)
    (hD : _root_.Set.InjOn (fun d : G ↦ (A : Set G) * {d}) D)
    (hfact : IsListFactorization G [(A : Set G), B, C, D])
    (hBW : B ⊆ W) (h1B : (1 : G) ∈ B) (h1C : (1 : G) ∈ C) (h1D : (1 : G) ∈ D) :
    let W' := {w ∈ W | w ∉ (A : Set G) * D}
    let m := Nat.card A * B.ncard * D.ncard
    let V' := {x : G | ((A : Set G) * B * {x} * D).ncard = m ∧
      Disjoint ((A : Set G) * B * {x} * D) ((A : Set G) * B * D)}
    B \ {1} ⊆ W' ∧
      W'.ncard = A.index - D.ncard ∧
      Nat.card {B' : Set G // B' ⊆ W' ∧ B'.ncard = B.ncard - 1} =
        Nat.choose (A.index - D.ncard) (B.ncard - 1) ∧
      C \ {1} ⊆ V' ∧
      V' ⊆ ((A : Set G) * B * D)ᶜ ∧
      ((A : Set G) * B * D).ncard = m ∧
      Nat.card {C' : Set G // C' ⊆ V' ∧ C'.ncard = C.ncard - 1} =
        Nat.choose V'.ncard (C.ncard - 1) ∧
      Nat.choose V'.ncard (C.ncard - 1) ≤
        Nat.choose (Nat.card G - m) (C.ncard - 1) := by
  intro W' m V'
  rw [isListFactorization_iff, ← Equiv.bijective_comp (quadFactorEquiv (A : Set G) B C D).symm]
    at hfact
  have hBW' : B \ {1} ⊆ W' := by
    rintro b ⟨hbB, hb1⟩
    refine ⟨hBW hbB, fun hAD ↦ ?_⟩
    obtain ⟨a, ha, d, hd, had⟩ := _root_.Set.mem_mul.mp hAD
    have heq : (1 : G) * b * 1 * 1 = a * 1 * 1 * d := by simpa using had.symm
    have hpair := @hfact.1 (⟨1, A.one_mem⟩, ⟨b, hbB⟩, ⟨1, h1C⟩, ⟨1, h1D⟩)
      (⟨a, ha⟩, ⟨1, h1B⟩, ⟨1, h1C⟩, ⟨d, hd⟩)
      (by simpa only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm] using heq)
    have hb_eq : (⟨b, hbB⟩ : B) = ⟨1, h1B⟩ := (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).1
    exact hb1 (congrArg Subtype.val hb_eq)
  have hABD_card : ((A : Set G) * B * D).ncard = m := by
    let φ : A × B × D → ((A : Set G) * B * D : Set G) := fun ⟨a, b, d⟩ ↦
      ⟨a.1 * b.1 * d.1, _root_.Set.mul_mem_mul (_root_.Set.mul_mem_mul a.2 b.2) d.2⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun ⟨a₁, b₁, d₁⟩ ⟨a₂, b₂, d₂⟩ heq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have h1 : a₁.1 * b₁.1 * d₁.1 = a₂.1 * b₂.1 * d₂.1 := congrArg Subtype.val heq
        have h1' : a₁.1 * b₁.1 * 1 * d₁.1 = a₂.1 * b₂.1 * 1 * d₂.1 := by simpa [mul_assoc] using h1
        have hpair := @hfact.1 (a₁, b₁, ⟨1, h1C⟩, d₁) (a₂, b₂, ⟨1, h1C⟩, d₂) (by
          simpa only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm] using h1')
        exact Prod.ext (Prod.ext_iff.mp hpair).1 (Prod.ext
          (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).1
          (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).2).2)
      · obtain ⟨ab, hab, d, hd, rfl⟩ := _root_.Set.mem_mul.mp hx
        obtain ⟨a, ha, b, hb, rfl⟩ := _root_.Set.mem_mul.mp hab
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩), rfl⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod,
      Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq]; dsimp only [m]; rw [← mul_assoc]
  have hCV' : C \ {1} ⊆ V' := by
    rintro c ⟨hcC, hc1⟩
    refine ⟨?_, ?_⟩
    · let φc : A × B × D → ((A : Set G) * B * {c} * D : Set G) := fun ⟨a, b, d⟩ ↦
        ⟨a.1 * b.1 * c * d.1,
          _root_.Set.mul_mem_mul (_root_.Set.mul_mem_mul (_root_.Set.mul_mem_mul a.2 b.2) rfl) d.2⟩
      have hbij : Function.Bijective φc := by
        refine ⟨fun ⟨a₁, b₁, d₁⟩ ⟨a₂, b₂, d₂⟩ heq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
        · have hpair := @hfact.1 (a₁, b₁, ⟨c, hcC⟩, d₁) (a₂, b₂, ⟨c, hcC⟩, d₂) (by
            simpa only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm, φc] using
              congrArg Subtype.val heq)
          exact Prod.ext (Prod.ext_iff.mp hpair).1 (Prod.ext
            (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).1
            (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).2).2)
        · obtain ⟨abc, habc, d, hd, hxd⟩ := _root_.Set.mem_mul.mp hx
          obtain ⟨ab, hab, c', hc', rfl⟩ := _root_.Set.mem_mul.mp habc
          obtain ⟨a, ha, b, hb, rfl⟩ := _root_.Set.mem_mul.mp hab
          have hc'_eq : c' = c := hc'
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩), Subtype.ext (by dsimp [φc]; rw [← hc'_eq, hxd])⟩
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φc hbij), Nat.card_prod,
        Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq]; dsimp only [m]; rw [← mul_assoc]
    · rw [_root_.Set.disjoint_left]; intro x hx1 hx2
      obtain ⟨abc, habc, d₁, hd₁, rfl⟩ := _root_.Set.mem_mul.mp hx1
      obtain ⟨ab, hab, c', hc', rfl⟩ := _root_.Set.mem_mul.mp habc
      obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := _root_.Set.mem_mul.mp hab
      have hc'_eq : c' = c := hc'
      obtain ⟨ab', hab', d₂, hd₂, h12⟩ := _root_.Set.mem_mul.mp hx2
      obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := _root_.Set.mem_mul.mp hab'
      have h1 : a₁ * b₁ * c * d₁ = a₂ * b₂ * 1 * d₂ := by
        calc a₁ * b₁ * c * d₁ = a₁ * b₁ * c' * d₁ := by rw [hc'_eq]
          _ = a₂ * b₂ * d₂ := h12.symm
          _ = a₂ * b₂ * 1 * d₂ := by group
      have hpair := @hfact.1 (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, ⟨c, hcC⟩, ⟨d₁, hd₁⟩)
        (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩, ⟨1, h1C⟩, ⟨d₂, hd₂⟩) (by
          simpa only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm] using h1)
      have hc_eq : (⟨c, hcC⟩ : C) = ⟨1, h1C⟩ :=
        (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).2).1
      exact hc1 (congrArg Subtype.val hc_eq)
  have hV'_sub : V' ⊆ ((A : Set G) * B * D)ᶜ := by
    intro x hxV hxABD
    have hx_mem : x ∈ (A : Set G) * B * {x} * D :=
      ⟨1 * 1 * x, ⟨1 * 1, ⟨1, A.one_mem, 1, h1B, rfl⟩, x, rfl, rfl⟩, 1, h1D, by group⟩
    exact _root_.Set.disjoint_left.mp hxV.2 hx_mem hxABD
  have hV'_le : V'.ncard ≤ Nat.card G - m := by
    have h1 := _root_.Set.ncard_le_ncard hV'_sub (_root_.Set.toFinite _)
    rwa [_root_.Set.ncard_compl, hABD_card] at h1
  refine ⟨hBW', transversal_avoid_right_ncard A hW hD,
    transversal_candidate_card A hW hD B.ncard, hCV', hV'_sub, hABD_card,
    Set.ncard_powersetCard_eq_choose (_root_.Set.toFinite _) _, Nat.choose_le_choose _ hV'_le⟩

/-- **General Case 1 counting bounds**: specialization of `PaperLib.Group.caseTwo_left_bounds` when
both `A, D ≤ G` are subgroups with `∀ x : G, MulAut.conj x • A ⊓ D = ⊥`. -/
theorem caseOne_candidate_cards [Finite G] (A D : Subgroup G)
    (hAD : ∀ x : G, MulAut.conj x • A ⊓ D = ⊥)
    {W B C : Set G} (hW : Subgroup.IsComplement (A : Set G) W)
    (hfact : IsListFactorization G [(A : Set G), B, C, (D : Set G)])
    (hBW : B ⊆ W) (h1B : (1 : G) ∈ B) (h1C : (1 : G) ∈ C) :
    let W' := {w ∈ W | w ∉ (A : Set G) * (D : Set G)}
    let m := Nat.card A * B.ncard * Nat.card D
    let V' := {x : G | ((A : Set G) * B * {x} * (D : Set G)).ncard = m ∧
      Disjoint ((A : Set G) * B * {x} * (D : Set G)) ((A : Set G) * B * (D : Set G))}
    B \ {1} ⊆ W' ∧ W'.ncard = A.index - Nat.card D ∧
      Nat.card {B' : Set G // B' ⊆ W' ∧ B'.ncard = B.ncard - 1} =
        Nat.choose (A.index - Nat.card D) (B.ncard - 1) ∧
      C \ {1} ⊆ V' ∧
      Nat.choose V'.ncard (C.ncard - 1) ≤ Nat.choose (Nat.card G - m) (C.ncard - 1) := by
  have hD_inj : _root_.Set.InjOn (fun d : G ↦ (A : Set G) * {d}) (D : Set G) := by
    intro d₁ hd₁ d₂ hd₂ hcos
    have h1 : d₁ ∈ (A : Set G) * {d₁} := ⟨1, A.one_mem, d₁, rfl, one_mul _⟩
    dsimp only at hcos; rw [hcos] at h1
    have hmem : d₁ * d₂⁻¹ ∈ A ⊓ D := Subgroup.mem_inf.mpr
      ⟨mem_mul_singleton_subgroup.mp h1, D.mul_mem hd₁ (D.inv_mem hd₂)⟩
    have hbot : A ⊓ D = ⊥ := by simpa using hAD 1
    exact eq_of_mul_inv_eq_one (Subgroup.mem_bot.mp (hbot ▸ hmem))
  have hres := caseTwo_left_bounds A hW hD_inj hfact hBW h1B h1C D.one_mem
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.2.2.2⟩

/-- **General Case 2 counting bounds (right dual)**: when
`IsListFactorization G [A, B, C, (D : Set G)]` has `1 ∈ C ⊆ U`, `1 ∈ A`, `1 ∈ B` and `A` occupies
distinct left cosets of `D`, then `C \ {1} ⊆ {u ∈ U | u ∉ A * (D : Set G)}` of `ncard = D.index -
A.ncard`, giving `Nat.choose (D.index - A.ncard) (C.ncard - 1)` normalized candidates for `C` and
the `Nat.choose (Nat.card G - A.ncard * C.ncard * Nat.card D) (B.ncard - 1)` upper bound for `B`. -/
theorem caseTwo_right_bounds [Finite G] (D : Subgroup G) {U A B C : Set G}
    (hU : Subgroup.IsComplement U (D : Set G))
      (hA : _root_.Set.InjOn (fun a : G ↦ {a} * (D : Set G)) A)
    (hfact : IsListFactorization G [A, B, C, (D : Set G)])
    (hCU : C ⊆ U) (h1A : (1 : G) ∈ A) (h1B : (1 : G) ∈ B) (h1C : (1 : G) ∈ C) :
    let U' := {u ∈ U | u ∉ A * (D : Set G)}
    let m := A.ncard * C.ncard * Nat.card D
    let V' := {x : G | (A * {x} * C * (D : Set G)).ncard = m ∧
      Disjoint (A * {x} * C * (D : Set G)) (A * C * (D : Set G))}
    C \ {1} ⊆ U' ∧ U'.ncard = D.index - A.ncard ∧
      Nat.card {C' : Set G // C' ⊆ U' ∧ C'.ncard = C.ncard - 1} =
        Nat.choose (D.index - A.ncard) (C.ncard - 1) ∧
      B \ {1} ⊆ V' ∧ V' ⊆ (A * C * (D : Set G))ᶜ ∧ (A * C * (D : Set G)).ncard = m ∧
      Nat.choose V'.ncard (B.ncard - 1) ≤ Nat.choose (Nat.card G - m) (B.ncard - 1) := by
  intro U' m V'
  rw [isListFactorization_iff, ← Equiv.bijective_comp (quadFactorEquiv A B C (D : Set G)).symm]
    at hfact
  have hCU' : C \ {1} ⊆ U' := by
    rintro c ⟨hcC, hc1⟩
    refine ⟨hCU hcC, fun hAD ↦ ?_⟩
    obtain ⟨a, ha, d, hd, had⟩ := _root_.Set.mem_mul.mp hAD
    have heq : (1 : G) * 1 * c * 1 = a * 1 * 1 * d := by simpa using had.symm
    have hpair := @hfact.1 (⟨1, h1A⟩, ⟨1, h1B⟩, ⟨c, hcC⟩, ⟨1, D.one_mem⟩)
      (⟨a, ha⟩, ⟨1, h1B⟩, ⟨1, h1C⟩, ⟨d, hd⟩)
      (by simpa only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm] using heq)
    have hc_eq : (⟨c, hcC⟩ : C) = ⟨1, h1C⟩ :=
      (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).2).1
    exact hc1 (congrArg Subtype.val hc_eq)
  have hACD_card : (A * C * (D : Set G)).ncard = m := by
    let φ : A × C × D → (A * C * (D : Set G) : Set G) := fun ⟨a, c, d⟩ ↦
      ⟨a.1 * c.1 * d.1, _root_.Set.mul_mem_mul (_root_.Set.mul_mem_mul a.2 c.2) d.2⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun ⟨a₁, c₁, d₁⟩ ⟨a₂, c₂, d₂⟩ heq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have h0 : a₁.1 * c₁.1 * d₁.1 = a₂.1 * c₂.1 * d₂.1 := congrArg Subtype.val heq
        have h1 : a₁.1 * 1 * c₁.1 * d₁.1 = a₂.1 * 1 * c₂.1 * d₂.1 := by simpa using h0
        have hpair := @hfact.1 (a₁, ⟨1, h1B⟩, c₁, d₁) (a₂, ⟨1, h1B⟩, c₂, d₂) (by
          simpa only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm] using h1)
        exact Prod.ext (Prod.ext_iff.mp hpair).1 (Prod.ext
          (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).2).1
          (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).2).2)
      · obtain ⟨ac, hac, d, hd, rfl⟩ := _root_.Set.mem_mul.mp hx
        obtain ⟨a, ha, c, hc, rfl⟩ := _root_.Set.mem_mul.mp hac
        exact ⟨(⟨a, ha⟩, ⟨c, hc⟩, ⟨d, hd⟩), rfl⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod,
      Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq]; dsimp only [m]; rw [← mul_assoc]
  have hBV' : B \ {1} ⊆ V' := by
    rintro b ⟨hbB, hb1⟩
    refine ⟨?_, ?_⟩
    · let φb : A × C × D → (A * {b} * C * (D : Set G) : Set G) := fun ⟨a, c, d⟩ ↦
        ⟨a.1 * b * c.1 * d.1,
          _root_.Set.mul_mem_mul (_root_.Set.mul_mem_mul (_root_.Set.mul_mem_mul a.2 rfl) c.2) d.2⟩
      have hbij : Function.Bijective φb := by
        refine ⟨fun ⟨a₁, c₁, d₁⟩ ⟨a₂, c₂, d₂⟩ heq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
        · have hpair := @hfact.1 (a₁, ⟨b, hbB⟩, c₁, d₁) (a₂, ⟨b, hbB⟩, c₂, d₂) (by
            simpa only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm, φb] using
              congrArg Subtype.val heq)
          exact Prod.ext (Prod.ext_iff.mp hpair).1 (Prod.ext
            (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).2).1
            (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).2).2)
        · obtain ⟨abc, habc, d, hd, hxd⟩ := _root_.Set.mem_mul.mp hx
          obtain ⟨ab, hab, c, hc, rfl⟩ := _root_.Set.mem_mul.mp habc
          obtain ⟨a, ha, b', hb', rfl⟩ := _root_.Set.mem_mul.mp hab
          have hb'_eq : b' = b := hb'
          exact ⟨(⟨a, ha⟩, ⟨c, hc⟩, ⟨d, hd⟩), Subtype.ext (by dsimp [φb]; rw [← hb'_eq, hxd])⟩
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φb hbij), Nat.card_prod,
        Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq]; dsimp only [m]; rw [← mul_assoc]
    · rw [_root_.Set.disjoint_left]; intro x hx1 hx2
      obtain ⟨abc, habc, d₁, hd₁, rfl⟩ := _root_.Set.mem_mul.mp hx1
      obtain ⟨ab, hab, c₁, hc₁, rfl⟩ := _root_.Set.mem_mul.mp habc
      obtain ⟨a₁, ha₁, b', hb', rfl⟩ := _root_.Set.mem_mul.mp hab
      have hb'_eq : b' = b := hb'
      obtain ⟨ac, hac, d₂, hd₂, h12⟩ := _root_.Set.mem_mul.mp hx2
      obtain ⟨a₂, ha₂, c₂, hc₂, rfl⟩ := _root_.Set.mem_mul.mp hac
      have h1 : a₁ * b * c₁ * d₁ = a₂ * 1 * c₂ * d₂ := by
        calc a₁ * b * c₁ * d₁ = a₁ * b' * c₁ * d₁ := by rw [hb'_eq]
          _ = a₂ * c₂ * d₂ := h12.symm
          _ = a₂ * 1 * c₂ * d₂ := by group
      have hpair := @hfact.1 (⟨a₁, ha₁⟩, ⟨b, hbB⟩, ⟨c₁, hc₁⟩, ⟨d₁, hd₁⟩)
        (⟨a₂, ha₂⟩, ⟨1, h1B⟩, ⟨c₂, hc₂⟩, ⟨d₂, hd₂⟩) (by
          simpa only [Function.comp_apply, listFactorProd_quadFactorEquiv_symm] using h1)
      have hb_eq : (⟨b, hbB⟩ : B) = ⟨1, h1B⟩ := (Prod.ext_iff.mp (Prod.ext_iff.mp hpair).2).1
      exact hb1 (congrArg Subtype.val hb_eq)
  have hV'_sub : V' ⊆ (A * C * (D : Set G))ᶜ := by
    intro x hxV hxACD
    have hx_mem : x ∈ A * {x} * C * (D : Set G) :=
      ⟨1 * x * 1, ⟨1 * x, ⟨1, h1A, x, rfl, rfl⟩, 1, h1C, rfl⟩, 1, D.one_mem, by group⟩
    exact _root_.Set.disjoint_left.mp hxV.2 hx_mem hxACD
  have hV'_le : V'.ncard ≤ Nat.card G - m := by
    have h1 := _root_.Set.ncard_le_ncard hV'_sub (_root_.Set.toFinite _)
    rwa [_root_.Set.ncard_compl, hACD_card] at h1
  refine ⟨hCU', transversal_avoid_left_ncard D hU hA, ?_, hBV', hV'_sub, hACD_card,
    Nat.choose_le_choose _ hV'_le⟩
  rw [Set.ncard_powersetCard_eq_choose (_root_.Set.toFinite _),
    transversal_avoid_left_ncard D hU hA]

end CountingAndCases

/-! ### 3. Conflict-Graph Independent-Set Criterion (General Case 3) -/

section ConflictGraph

variable {G : Type*} [Group G]

/-- Conflict graph on `V := {x : G | ((A : Set G) * B * {x} * D).ncard = |A| * |B| * |D|}`:
two distinct vertices `x ≠ y` are adjacent if and only if `(A : Set G) * B * {x.1} * D` and
`(A : Set G) * B * {y.1} * D` intersect. -/
@[expose]
def factorConflictGraph (A : Subgroup G) (B D : Set G) :
    SimpleGraph {x : G // ((A : Set G) * B * {x} * D).ncard = Nat.card A * B.ncard * D.ncard} where
  Adj x y := x ≠ y ∧ ¬ Disjoint ((A : Set G) * B * {x.1} * D) ((A : Set G) * B * {y.1} * D)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `PaperLib.Group.factorConflictGraph`. -/
@[simp, grind =]
theorem factorConflictGraph_adj (A : Subgroup G) (B D : Set G)
    (x y : {x : G // ((A : Set G) * B * {x} * D).ncard = Nat.card A * B.ncard * D.ncard}) :
    (factorConflictGraph A B D).Adj x y ↔
      x ≠ y ∧ ¬ Disjoint ((A : Set G) * B * {x.1} * D) ((A : Set G) * B * {y.1} * D) :=
  Iff.rfl

/-- **General Case 3 (conflict-graph independent-set criterion)**: if `m := Nat.card A * B.ncard *
D.ncard > 0`, `m ∣ Nat.card G`, and `C` is an independent set in `factorConflictGraph A B D` of
cardinality `Nat.card G / m`, then `[(A : Set G), B, Subtype.val '' C, D]` is a subset
factorization of `G`. -/
theorem isListFactorization_of_isIndepSet_factorConflictGraph [Finite G]
    (A : Subgroup G) (B D : Set G) (_hm_pos : 0 < Nat.card A * B.ncard * D.ncard)
    (hdvd : Nat.card A * B.ncard * D.ncard ∣ Nat.card G)
    {C : Set {x : G // ((A : Set G) * B * {x} * D).ncard = Nat.card A * B.ncard * D.ncard}}
    (hC_indep : (factorConflictGraph A B D).IsIndepSet C)
    (hC_card : C.ncard = Nat.card G / (Nat.card A * B.ncard * D.ncard)) :
    IsListFactorization G [(A : Set G), B, Subtype.val '' C, D] := by
  classical
  let m := Nat.card A * B.ncard * D.ncard
  let Cfin := (_root_.Set.toFinite C).toFinset
  let f : {x : G // ((A : Set G) * B * {x} * D).ncard = m} → Finset G :=
    fun x ↦ (_root_.Set.toFinite ((A : Set G) * B * {x.1} * D)).toFinset
  have hdisj : _root_.Set.Pairwise (Cfin : Set _) (fun x y ↦ Disjoint (f x) (f y)) := by
    intro x hx y hy hxy
    have hna : ¬ (factorConflictGraph A B D).Adj x y :=
      hC_indep ((_root_.Set.Finite.mem_toFinset _).mp hx)
        ((_root_.Set.Finite.mem_toFinset _).mp hy) hxy
    rw [factorConflictGraph_adj] at hna
    have hds : Disjoint ((A : Set G) * B * {x.1} * D) ((A : Set G) * B * {y.1} * D) :=
      not_not.mp fun hnd ↦ hna ⟨hxy, hnd⟩
    simpa only [f, _root_.Set.Finite.disjoint_toFinset] using hds
  have hunion_eq : (Cfin.biUnion f : Set G) = (A : Set G) * B * (Subtype.val '' C) * D := by
    ext g
    simp only [Finset.coe_biUnion, _root_.Set.mem_iUnion, Finset.mem_coe, Cfin,
      _root_.Set.Finite.mem_toFinset, f, _root_.Set.mem_mul, _root_.Set.mem_image,
      _root_.Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, ⟨abc, ⟨ab, ⟨a, ha, b, hb, rfl⟩, x', rfl, rfl⟩, d, hd, rfl⟩⟩
      exact ⟨a * b * x.1, ⟨a * b, ⟨a, ha, b, hb, rfl⟩, x.1, ⟨x, hx, rfl⟩, rfl⟩, d, hd, rfl⟩
    · rintro ⟨abc, ⟨ab, ⟨a, ha, b, hb, rfl⟩, c, ⟨x, hx, rfl⟩, rfl⟩, d, hd, rfl⟩
      exact ⟨x, hx, ⟨a * b * x.1, ⟨a * b, ⟨a, ha, b, hb, rfl⟩, x.1, rfl, rfl⟩, d, hd, rfl⟩⟩
  have hcard_union : (Cfin.biUnion f).card = Nat.card G := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∑ x ∈ Cfin, (f x).card = ∑ _ ∈ Cfin, m := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← _root_.Set.ncard_coe_finset, _root_.Set.Finite.coe_toFinset]; exact x.2
    rw [hsum, Finset.sum_const, smul_eq_mul]
    have hCfin : Cfin.card = C.ncard := by
      rw [← _root_.Set.ncard_coe_finset, _root_.Set.Finite.coe_toFinset]
    rw [hCfin, hC_card]; exact Nat.div_mul_cancel hdvd
  have huniv : ((A : Set G) * B * (Subtype.val '' C) * D) = _root_.Set.univ := by
    rw [← hunion_eq]
    exact _root_.Set.eq_of_subset_of_ncard_le (_root_.Set.subset_univ _)
      (by rw [_root_.Set.ncard_univ, _root_.Set.ncard_coe_finset, hcard_union])
      (_root_.Set.toFinite _)
  let φ := listFactorProd [(A : Set G), B, Subtype.val '' C, D] ∘
    (quadFactorEquiv (A : Set G) B (Subtype.val '' C) D).symm
  have hsurj : Function.Surjective φ := fun g ↦ by
    have hg : g ∈ (A : Set G) * B * (Subtype.val '' C) * D := huniv ▸ trivial
    obtain ⟨abc, ⟨ab, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩, d, hd, rfl⟩ := _root_.Set.mem_mul.mp hg
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩), ?_⟩
    dsimp only [φ]; rw [Function.comp_apply, listFactorProd_quadFactorEquiv_symm]
  have hdom : Nat.card (A × B × (Subtype.val '' C : Set G) × D) = Nat.card G := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_coe_set_eq B,
      Nat.card_coe_set_eq (Subtype.val '' C), Nat.card_coe_set_eq D,
      _root_.Set.InjOn.ncard_image Subtype.val_injective.injOn]
    calc Nat.card A * (B.ncard * (C.ncard * D.ncard))
        = C.ncard * m := by dsimp only [m]; ring
      _ = (Nat.card G / m) * m := by rw [hC_card]
      _ = Nat.card G := Nat.div_mul_cancel hdvd
  have hbij := (Nat.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hdom⟩
  rwa [isListFactorization_iff, ← Equiv.bijective_comp
    (quadFactorEquiv (A : Set G) B (Subtype.val '' C) D).symm]

end ConflictGraph

/-! ### 4. Domain-Authentic Double-Coset Witnesses -/

section Witnesses

private lemma mem_zpowers_of_sq_eq_one {G : Type*} [Group G] {g : G} (hg : g ^ (2 : ℤ) = 1)
    (x : G) : x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [show k = 2 * (k / 2) + k % 2 by omega, zpow_add, zpow_mul, hg, one_zpow, one_mul]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hr | hr <;> simp [hr]
  · rcases hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/- Non-coprime `(2, 2, 2)` double-coset factorization on `DihedralGroup 4`:
`A = zpowers (sr 0)` and `B = zpowers (sr 1)` satisfy `¬ Nat.Coprime |A| |B|` yet
`∀ x, MulAut.conj x • A ⊓ B = ⊥` and `T = {1, r 2}` is a double-coset transversal. -/
private theorem dihedralGroup_four_doubleCoset_factorization :
    let A : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.sr 0)
    let B : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.sr 1)
    let T : Set (DihedralGroup 4) := {1, DihedralGroup.r 2}
    ¬ Nat.Coprime (Nat.card A) (Nat.card B) ∧ DoubleCoset.IsSubsetTransversal A B T ∧
      IsListFactorization (DihedralGroup 4) [(A : Set (DihedralGroup 4)), T, B] ∧
      HasShapeFactorization (DihedralGroup 4) [2, 2, 2] := by
  let A : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.sr 0)
  let B : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.sr 1)
  let T : Set (DihedralGroup 4) := {1, DihedralGroup.r 2}
  have hmemA := mem_zpowers_of_sq_eq_one (g := (DihedralGroup.sr 0 : DihedralGroup 4)) (by decide)
  have hmemB := mem_zpowers_of_sq_eq_one (g := (DihedralGroup.sr 1 : DihedralGroup 4)) (by decide)
  have hA_card : Nat.card A = 2 := by rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hB_card : Nat.card B = 2 := by rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hncop : ¬ Nat.Coprime (Nat.card A) (Nat.card B) := by rw [hA_card, hB_card]; decide
  have hdisj1 : ∀ a ∈ ({1, DihedralGroup.sr 0} : Set (DihedralGroup 4)),
      ∀ b ∈ ({1, DihedralGroup.sr 1} : Set (DihedralGroup 4)),
        a * (1 : DihedralGroup 4) * b ≠ DihedralGroup.r 2 := by decide
  have hdisj2 : ∀ a ∈ ({1, DihedralGroup.sr 0} : Set (DihedralGroup 4)),
      ∀ b ∈ ({1, DihedralGroup.sr 1} : Set (DihedralGroup 4)),
        a * DihedralGroup.r 2 * b ≠ 1 := by decide
  have hsurj_T : ∀ g : DihedralGroup 4,
      ∃ a ∈ ({1, DihedralGroup.sr 0} : Set (DihedralGroup 4)),
      ∃ b ∈ ({1, DihedralGroup.sr 1} : Set (DihedralGroup 4)),
        g = a * 1 * b ∨ g = a * DihedralGroup.r 2 * b := by decide
  have hT : DoubleCoset.IsSubsetTransversal A B T := by
    rw [DoubleCoset.isSubsetTransversal_iff]
    refine ⟨fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := _root_.DoubleCoset.eq.mp heq
      have ha' := (hmemA a).mp ha; have hb' := (hmemB b).mp hb
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
      · rfl
      · exact absurd hab.symm (hdisj1 a ha' b hb')
      · exact absurd hab.symm (hdisj2 a ha' b hb')
      · rfl
    · induction q using Quotient.inductionOn' with | h g =>
      change ∃ t : T, _root_.DoubleCoset.mk A B t.1 = _root_.DoubleCoset.mk A B g
      obtain ⟨a, ha, b, hb, hg⟩ := hsurj_T g
      have haA : a ∈ A := (hmemA a).mpr ha; have hbB : b ∈ B := (hmemB b).mpr hb
      rcases hg with rfl | rfl
      · exact ⟨⟨1, Or.inl rfl⟩, _root_.DoubleCoset.eq.mpr ⟨a, haA, b, hbB, rfl⟩⟩
      · exact ⟨⟨DihedralGroup.r 2, Or.inr rfl⟩, _root_.DoubleCoset.eq.mpr ⟨a, haA, b, hbB, rfl⟩⟩
  have hconj : ∀ x y : DihedralGroup 4,
      (x⁻¹ * y * x = 1 ∨ x⁻¹ * y * x = DihedralGroup.sr 0) →
      (y = 1 ∨ y = DihedralGroup.sr 1) → y = 1 := by decide
  have hfact : IsListFactorization (DihedralGroup 4) [(A : Set _), T, B] := by
    rw [isListFactorization_doubleCoset_iff hT]
    intro x; rw [eq_bot_iff]; intro y hy
    obtain ⟨hyA, hyB⟩ := Subgroup.mem_inf.mp hy
    change y ∈ MulAut.conj x • A at hyA
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply] at hyA
    exact Subgroup.mem_bot.mpr (hconj x y ((hmemA _).mp hyA) ((hmemB _).mp hyB))
  have hshape : HasShapeFactorization (DihedralGroup 4) [2, 2, 2] := by
    have hT_nc : T.ncard = 2 := _root_.Set.ncard_pair (by decide)
    have hA_nc : (A : Set (DihedralGroup 4)).ncard = 2 := by
      rw [← Nat.card_coe_set_eq]; exact hA_card
    have hB_nc : (B : Set (DihedralGroup 4)).ncard = 2 := by
      rw [← Nat.card_coe_set_eq]; exact hB_card
    exact ⟨[(A : Set _), T, B], hfact,
      List.Forall₂.cons ⟨_root_.Set.toFinite _, hA_nc⟩
        (List.Forall₂.cons ⟨_root_.Set.toFinite _, hT_nc⟩
          (List.Forall₂.cons ⟨_root_.Set.toFinite _, hB_nc⟩ List.Forall₂.nil))⟩
  exact ⟨hncop, hT, hfact, hshape⟩

/- Coprime `(3, 4, 5)` double-coset factorization on `alternatingGroup (Fin 5)` (order `60`) via
a `3`-cycle subgroup and a `5`-cycle subgroup. -/
private theorem alternatingGroup_fin_five_doubleCoset_factorization :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      HasShapeFactorization (alternatingGroup (Fin 5)) [3, 4, 5] := by
  let c₃ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let c₅ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4,
      by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let A : Subgroup (alternatingGroup (Fin 5)) := Subgroup.zpowers c₃
  let B : Subgroup (alternatingGroup (Fin 5)) := Subgroup.zpowers c₅
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hA : Nat.card A = 3 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hB : Nat.card B = 5 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have hG : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have := two_mul_nat_card_alternatingGroup (α := Fin 5)
    rw [Nat.card_perm, Nat.card_fin, show (5 : ℕ).factorial = 120 from rfl] at this
    omega
  have hshape := hasShapeFactorization_of_coprime_card (A := A) (B := B)
    (by rw [hA, hB]; decide)
  rw [hA, hB, hG] at hshape
  exact ⟨⟨⟨c₃, 1, by decide⟩⟩, by norm_num at hshape; exact hshape⟩

end Witnesses

end Group

end PaperLib
