module

public import Mathlib.GroupTheory.Index

/-!
# Jordan Groups and Jordan Constants

This module formalizes the Jordan property and exact Jordan constant of an arbitrary group,
following C. Jordan (1878) and V. L. Popov (2014, *Jordan Groups and Automorphism Groups of
Algebraic Varieties*), under standard Lean axioms:

1. **Core predicate and invariant**: `PaperLib.Group.IsJordanGroup G` asserts the existence of a
   positive integer bound `d > 0` such that every finite subgroup `H : Subgroup G` contains a
   normal multiplicatively commutative subgroup `A : Subgroup H` of index `A.index ≤ d`. The Jordan
   constant `PaperLib.Group.jordanConstant G : ℕ` is defined via `sInf` on the set of positive
   Jordan bounds (totalizing cleanly to `0` if and only if `¬ PaperLib.Group.IsJordanGroup G`),
   with minimum attainment (`PaperLib.Group.IsJordanGroup.jordanConstant_pos`,
   `PaperLib.Group.IsJordanGroup.exists_normal_commutative_index_le`) and exact upper/lower
   threshold equivalences (`PaperLib.Group.IsJordanGroup.jordanConstant_le_iff`,
   `PaperLib.Group.IsJordanGroup.le_jordanConstant_iff`).
2. **Injective monotonicity, subgroup heredity, and isomorphism invariance**: pulling back normal
   commutative subgroups along `Subgroup.equivMapOfInjective` establishes that
   `PaperLib.Group.IsJordanGroup` descends along injective group homomorphisms with non-increasing
   Jordan constant (`PaperLib.Group.IsJordanGroup.of_injective`,
   `PaperLib.Group.jordanConstant_le_of_injective`), passes to all subgroups
   (`PaperLib.Group.IsJordanGroup.subgroup`, `PaperLib.Group.jordanConstant_subgroup_le`), and is
   invariant under multiplicative equivalence (`PaperLib.MulEquiv.isJordanGroup_iff`,
   `PaperLib.MulEquiv.jordanConstant_eq`).
3. **Finite groups, commutative groups, and binary direct products**: finite groups satisfy
   `PaperLib.Group.jordanConstant G ≤ Nat.card G` (`PaperLib.Group.isJordanGroup_of_finite`,
   `PaperLib.Group.jordanConstant_le_natCard_of_finite`); commutative groups satisfy
   `PaperLib.Group.jordanConstant G = 1` (`PaperLib.Group.isJordanGroup_of_comm`,
   `PaperLib.Group.jordanConstant_eq_one_of_comm`), with exact characterizations of
   `jordanConstant G = 1` both in general
   (`PaperLib.Group.isJordanGroup_and_jordanConstant_eq_one_iff`) and for finite groups
   (`PaperLib.Group.jordanConstant_eq_one_iff_isMulCommutative`); and direct products of Jordan
   groups are Jordan groups satisfying
   `PaperLib.Group.jordanConstant (G₁ × G₂) ≤ PaperLib.Group.jordanConstant G₁ *
   PaperLib.Group.jordanConstant G₂` (`PaperLib.Group.IsJordanGroup.prod`,
   `PaperLib.Group.jordanConstant_prod_le`).

## Main definitions

- `PaperLib.Group.IsJordanGroup`: predicate for Jordan groups in the sense of Popov.
- `PaperLib.Group.jordanConstant`: the Jordan constant `J(G) : ℕ`, totalized to `0` for non-Jordan
  groups.

## Main results

- `PaperLib.Group.isJordanGroup_def`, `PaperLib.Group.isJordanGroup_iff`,
  `PaperLib.Group.jordanConstant_def`,
  `PaperLib.Group.IsJordanGroup.jordanConstant_pos`,
  `PaperLib.Group.IsJordanGroup.exists_normal_commutative_index_le`,
  `PaperLib.Group.IsJordanGroup.jordanConstant_le_iff`,
  `PaperLib.Group.IsJordanGroup.le_jordanConstant_iff`,
  `PaperLib.Group.jordanConstant_eq_zero_iff_not_isJordanGroup`,
  `PaperLib.Group.pos_jordanConstant_iff_isJordanGroup`.
- `PaperLib.Group.IsJordanGroup.of_injective`, `PaperLib.Group.jordanConstant_le_of_injective`,
  `PaperLib.Group.IsJordanGroup.subgroup`, `PaperLib.Group.jordanConstant_subgroup_le`,
  `PaperLib.MulEquiv.isJordanGroup_iff`, `PaperLib.MulEquiv.jordanConstant_eq`.
- `PaperLib.Group.isJordanGroup_of_finite`, `PaperLib.Group.jordanConstant_le_natCard_of_finite`,
  `PaperLib.Group.isJordanGroup_of_comm`, `PaperLib.Group.jordanConstant_eq_one_of_comm`,
  `PaperLib.Group.isJordanGroup_and_jordanConstant_eq_one_iff`,
  `PaperLib.Group.jordanConstant_eq_one_iff_isMulCommutative`,
  `PaperLib.Group.IsJordanGroup.prod`, `PaperLib.Group.jordanConstant_prod_le`.

## References

- C. Jordan, *Mémoire sur les équations différentielles linéaires à intégrale algébrique*,
  J. Reine Angew. Math. 84 (1878), 89–215, `doi:10.1515/crll.1878.84.89`.
- V. L. Popov, *Jordan Groups and Automorphism Groups of Algebraic Varieties*, in *Automorphisms
  in Birational and Affine Geometry*, Springer Proc. Math. Stat. 79, Springer, Cham, 2014,
  173–213, `doi:10.1007/978-3-319-05681-4_11`.
- J.-P. Serre, *A Minkowski-style bound for the orders of the finite subgroups of the Cremona group
  of rank 2 over an arbitrary field*, Mosc. Math. J. 9 (2009), 183–198,
  `doi:10.17323/1609-4514-2009-9-1-183-198`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics
  80, Springer, New York, 1996, `doi:10.1007/978-1-4419-8594-1`.
- D. Gorenstein, *Finite Groups*, 2nd ed., AMS Chelsea Publishing, 2007, ISBN 978-0-8218-4342-0.
-/

public section

namespace PaperLib

namespace Group

/-! ### Core predicate, Jordan constant, and attainment API -/

section Defs

/-- A group `G` is a Jordan group (in the sense of Popov) if there exists a positive integer
`d > 0` such that every finite subgroup `H : Subgroup G` contains a normal commutative subgroup
`A : Subgroup H` satisfying `A.index ≤ d`. -/
@[expose]
def IsJordanGroup (G : Type*) [Group G] : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ (H : Subgroup G) [Finite H],
    ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ d

/-- Definitional unfolding of `PaperLib.Group.IsJordanGroup`. -/
lemma isJordanGroup_def (G : Type*) [Group G] :
    IsJordanGroup G =
      (∃ d : ℕ, 0 < d ∧ ∀ (H : Subgroup G) [Finite H],
        ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ d) :=
  rfl

/-- Characterization of `PaperLib.Group.IsJordanGroup G` by existence of a uniform positive index
bound for normal commutative subgroups of finite subgroups of `G`. -/
@[grind =]
theorem isJordanGroup_iff {G : Type*} [Group G] :
    IsJordanGroup G ↔
      ∃ d : ℕ, 0 < d ∧ ∀ (H : Subgroup G) [Finite H],
        ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ d :=
  Iff.rfl

/-- The Jordan constant `J(G) : ℕ` of a group `G`, defined as the least positive integer `d` such
that every finite subgroup `H : Subgroup G` admits a normal commutative subgroup `A : Subgroup H`
with `A.index ≤ d`, or `0` if `G` is not a Jordan group. -/
@[expose]
noncomputable def jordanConstant (G : Type*) [Group G] : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∀ (H : Subgroup G) [Finite H],
    ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ d}

/-- Definitional unfolding of `PaperLib.Group.jordanConstant`. -/
lemma jordanConstant_def (G : Type*) [Group G] :
    jordanConstant G =
      sInf {d : ℕ | 0 < d ∧ ∀ (H : Subgroup G) [Finite H],
        ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ d} :=
  rfl

private lemma jordanBoundSet_nonempty_iff {G : Type*} [Group G] :
    {d : ℕ | 0 < d ∧ ∀ (H : Subgroup G) [Finite H],
      ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ d}.Nonempty ↔
      IsJordanGroup G :=
  Iff.rfl

private lemma jordanConstant_mem_of_isJordanGroup {G : Type*} [Group G] (hG : IsJordanGroup G) :
    0 < jordanConstant G ∧ ∀ (H : Subgroup G) [Finite H],
      ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ jordanConstant G := by
  have hne : {d : ℕ | 0 < d ∧ ∀ (H : Subgroup G) [Finite H],
      ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ d}.Nonempty := hG
  simpa only [jordanConstant_def, Set.mem_ofPred_eq] using Nat.sInf_mem hne

/-- The Jordan constant of a Jordan group is strictly positive (`0 < jordanConstant G`). -/
theorem IsJordanGroup.jordanConstant_pos {G : Type*} [Group G] (hG : IsJordanGroup G) :
    0 < jordanConstant G :=
  (jordanConstant_mem_of_isJordanGroup hG).1

/-- Minimum attainment for the Jordan constant: every finite subgroup `H` of a Jordan group `G`
contains a normal commutative subgroup `A` of index at most `jordanConstant G`. -/
theorem IsJordanGroup.exists_normal_commutative_index_le {G : Type*} [Group G]
    (hG : IsJordanGroup G) (H : Subgroup G) [Finite H] :
    ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ jordanConstant G :=
  (jordanConstant_mem_of_isJordanGroup hG).2 H

/-- For a Jordan group `G`, `jordanConstant G ≤ d` holds if and only if `d` is itself a valid
positive Jordan bound for `G`. -/
theorem IsJordanGroup.jordanConstant_le_iff {G : Type*} [Group G] (hG : IsJordanGroup G)
    {d : ℕ} :
    jordanConstant G ≤ d ↔
      0 < d ∧ ∀ (H : Subgroup G) [Finite H],
        ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ d := by
  constructor
  · intro hd
    refine ⟨lt_of_lt_of_le hG.jordanConstant_pos hd, fun H _ ↦ ?_⟩
    obtain ⟨A, hAnorm, hAcomm, hAidx⟩ := hG.exists_normal_commutative_index_le H
    exact ⟨A, hAnorm, hAcomm, hAidx.trans hd⟩
  · intro hd
    rw [jordanConstant_def]
    exact Nat.sInf_le hd

/-- For a Jordan group `G`, `d ≤ jordanConstant G` holds if and only if `d` is a lower bound for
every positive Jordan bound `m` of `G`. -/
theorem IsJordanGroup.le_jordanConstant_iff {G : Type*} [Group G] (hG : IsJordanGroup G)
    {d : ℕ} :
    d ≤ jordanConstant G ↔
      ∀ m : ℕ,
        (0 < m ∧ ∀ (H : Subgroup G) [Finite H],
          ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ m) →
          d ≤ m := by
  rw [jordanConstant_def]
  exact le_csInf_iff' hG

/-- The Jordan constant of `G` vanishes if and only if `G` is not a Jordan group. -/
@[simp]
theorem jordanConstant_eq_zero_iff_not_isJordanGroup {G : Type*} [Group G] :
    jordanConstant G = 0 ↔ ¬ IsJordanGroup G := by
  rw [jordanConstant_def, Nat.sInf_eq_zero]
  simp only [Set.mem_ofPred_eq, lt_irrefl, false_and, false_or, Set.eq_empty_iff_forall_notMem]
  simp only [IsJordanGroup, not_exists, not_and]

/-- The Jordan constant of `G` is strictly positive if and only if `G` is a Jordan group. -/
theorem pos_jordanConstant_iff_isJordanGroup {G : Type*} [Group G] :
    0 < jordanConstant G ↔ IsJordanGroup G := by
  rw [Nat.pos_iff_ne_zero, ne_eq, jordanConstant_eq_zero_iff_not_isJordanGroup, not_not]

end Defs

/-! ### Monotonicity under injective homomorphisms, subgroups, and equivalences -/

section Monotonicity

private lemma pullback_normal_commutative_of_mulEquiv {K L : Type*} [Group K] [Group L]
    (e : K ≃* L) {B : Subgroup L} (hBnorm : B.Normal) (hBcomm : IsMulCommutative B) :
    (B.comap (e : K →* L)).Normal ∧
      IsMulCommutative (B.comap (e : K →* L)) ∧
      (B.comap (e : K →* L)).index = B.index := by
  have : B.Normal := hBnorm
  have : IsMulCommutative B := hBcomm
  refine ⟨inferInstance, B.comap_injective_isMulCommutative e.injective, ?_⟩
  exact B.index_comap_of_surjective e.surjective

private lemma exists_normal_commutative_of_injective {G H : Type*} [Group G] [Group H]
    {f : H →* G} (hf : Function.Injective f) (hG : IsJordanGroup G)
    (K : Subgroup H) [Finite K] :
    ∃ A : Subgroup K, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ jordanConstant G := by
  let e : K ≃* K.map f := K.equivMapOfInjective f hf
  have : Finite (K.map f) := Finite.of_equiv K e.toEquiv
  obtain ⟨B, hBnorm, hBcomm, hBidx⟩ := hG.exists_normal_commutative_index_le (K.map f)
  obtain ⟨hAnorm, hAcomm, hAidx⟩ := pullback_normal_commutative_of_mulEquiv e hBnorm hBcomm
  exact ⟨B.comap (e : K →* K.map f), hAnorm, hAcomm, hAidx.trans_le hBidx⟩

/-- If `f : H →* G` is an injective group homomorphism into a Jordan group `G`, then `H` is also a
Jordan group (Popov 2014, Theorem 3). -/
theorem IsJordanGroup.of_injective {G H : Type*} [Group G] [Group H] {f : H →* G}
    (hf : Function.Injective f) (hG : IsJordanGroup G) :
    IsJordanGroup H :=
  ⟨jordanConstant G, hG.jordanConstant_pos, fun K _ ↦
    exists_normal_commutative_of_injective hf hG K⟩

/-- Monotonicity of the Jordan constant along an injective group homomorphism `f : H →* G` into a
Jordan group `G`: `jordanConstant H ≤ jordanConstant G` (Popov 2014, Theorem 3). -/
theorem jordanConstant_le_of_injective {G H : Type*} [Group G] [Group H] {f : H →* G}
    (hf : Function.Injective f) (hG : IsJordanGroup G) :
    jordanConstant H ≤ jordanConstant G :=
  ((hG.of_injective hf).jordanConstant_le_iff).mpr
    ⟨hG.jordanConstant_pos, fun K _ ↦ exists_normal_commutative_of_injective hf hG K⟩

/-- Every subgroup `H : Subgroup G` of a Jordan group `G` is a Jordan group. -/
theorem IsJordanGroup.subgroup {G : Type*} [Group G] (hG : IsJordanGroup G) (H : Subgroup G) :
    IsJordanGroup H :=
  hG.of_injective H.subtype_injective

/-- Every subgroup `H : Subgroup G` of a Jordan group `G` satisfies
`jordanConstant H ≤ jordanConstant G`. -/
theorem jordanConstant_subgroup_le {G : Type*} [Group G] (hG : IsJordanGroup G)
    (H : Subgroup G) :
    jordanConstant H ≤ jordanConstant G :=
  jordanConstant_le_of_injective H.subtype_injective hG

end Monotonicity

end Group

namespace MulEquiv

/-- Multiplicative equivalence preserves `PaperLib.Group.IsJordanGroup`. -/
theorem isJordanGroup_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsJordanGroup G ↔ Group.IsJordanGroup H :=
  ⟨fun hG ↦ hG.of_injective (f := (e.symm : H →* G)) e.symm.injective,
    fun hH ↦ hH.of_injective (f := (e : G →* H)) e.injective⟩

/-- Multiplicative equivalence preserves `PaperLib.Group.jordanConstant` unconditionally (for both
Jordan and non-Jordan groups). -/
theorem jordanConstant_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.jordanConstant G = Group.jordanConstant H := by
  by_cases hG : Group.IsJordanGroup G
  · have hH : Group.IsJordanGroup H := (isJordanGroup_iff e).mp hG
    exact le_antisymm
      (Group.jordanConstant_le_of_injective (f := (e : G →* H)) e.injective hH)
      (Group.jordanConstant_le_of_injective (f := (e.symm : H →* G)) e.symm.injective hG)
  · have hH : ¬ Group.IsJordanGroup H := fun hH ↦ hG ((isJordanGroup_iff e).mpr hH)
    rw [Group.jordanConstant_eq_zero_iff_not_isJordanGroup.mpr hG,
      Group.jordanConstant_eq_zero_iff_not_isJordanGroup.mpr hH]

end MulEquiv

namespace Group

/-! ### Finite groups, commutative groups, and binary direct products -/

section FiniteAndCommutative

private lemma isMulCommutative_bot {G : Type*} [Group G] : IsMulCommutative (⊥ : Subgroup G) :=
  IsMulCommutative.of_comm fun a b ↦ Subsingleton.elim (a * b) (b * a)

/-- Every finite group `G` is a Jordan group, witnessed by taking the trivial normal subgroup in
every subgroup of `G`. -/
theorem isJordanGroup_of_finite (G : Type*) [Group G] [Finite G] : IsJordanGroup G := by
  refine ⟨Nat.card G, Nat.card_pos, fun H _ ↦ ⟨⊥, inferInstance, isMulCommutative_bot, ?_⟩⟩
  rw [Subgroup.index_bot]
  exact Nat.card_le_card_of_injective H.subtype H.subtype_injective

/-- The Jordan constant of any finite group `G` is bounded above by `Nat.card G`. -/
theorem jordanConstant_le_natCard_of_finite (G : Type*) [Group G] [Finite G] :
    jordanConstant G ≤ Nat.card G := by
  rw [(isJordanGroup_of_finite G).jordanConstant_le_iff]
  refine ⟨Nat.card_pos, fun H _ ↦ ⟨⊥, inferInstance, isMulCommutative_bot, ?_⟩⟩
  rw [Subgroup.index_bot]
  exact Nat.card_le_card_of_injective H.subtype H.subtype_injective

/-- Every multiplicatively commutative group `G` is a Jordan group. -/
theorem isJordanGroup_of_comm (G : Type*) [Group G] [IsMulCommutative G] : IsJordanGroup G := by
  refine ⟨1, Nat.one_pos, fun H _ ↦ ⟨⊤, inferInstance, inferInstance, ?_⟩⟩
  rw [Subgroup.index_top]

/-- Every multiplicatively commutative group `G` has Jordan constant `1`. -/
@[simp]
theorem jordanConstant_eq_one_of_comm (G : Type*) [Group G] [IsMulCommutative G] :
    jordanConstant G = 1 := by
  have hG : IsJordanGroup G := isJordanGroup_of_comm G
  refine le_antisymm ?_ hG.jordanConstant_pos
  rw [hG.jordanConstant_le_iff]
  refine ⟨Nat.one_pos, fun H _ ↦ ⟨⊤, inferInstance, inferInstance, ?_⟩⟩
  rw [Subgroup.index_top]

/-- A group `G` is a Jordan group with `jordanConstant G = 1` if and only if every finite subgroup
of `G` is multiplicatively commutative. -/
theorem isJordanGroup_and_jordanConstant_eq_one_iff {G : Type*} [Group G] :
    (IsJordanGroup G ∧ jordanConstant G = 1) ↔
      ∀ (H : Subgroup G) [Finite H], IsMulCommutative H := by
  constructor
  · rintro ⟨hG, hJ⟩ H _
    obtain ⟨A, _, hAcomm, hAidx⟩ := hG.exists_normal_commutative_index_le H
    rw [hJ] at hAidx
    have hApos : 0 < A.index := Nat.pos_of_ne_zero A.index_ne_zero_of_finite
    have hAtop : A = ⊤ := Subgroup.index_eq_one.mp (le_antisymm hAidx hApos)
    have : IsMulCommutative (⊤ : Subgroup H) := hAtop ▸ hAcomm
    exact (Subgroup.topEquiv (G := H)).surjective.isMulCommutative
  · intro hcomm
    have hbound : 0 < (1 : ℕ) ∧ ∀ (H : Subgroup G) [Finite H],
        ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ 1 := by
      refine ⟨Nat.one_pos, fun H _ ↦ ?_⟩
      have : IsMulCommutative H := hcomm H
      exact ⟨⊤, inferInstance, inferInstance, Subgroup.index_top.le⟩
    have hG : IsJordanGroup G := ⟨1, hbound⟩
    refine ⟨hG, le_antisymm ((hG.jordanConstant_le_iff).mpr hbound) hG.jordanConstant_pos⟩

/-- A finite group `G` has Jordan constant `1` if and only if `G` is multiplicatively
commutative. -/
theorem jordanConstant_eq_one_iff_isMulCommutative {G : Type*} [Group G] [Finite G] :
    jordanConstant G = 1 ↔ IsMulCommutative G := by
  constructor
  · intro hJ
    have hall :=
      (isJordanGroup_and_jordanConstant_eq_one_iff (G := G)).mp ⟨isJordanGroup_of_finite G, hJ⟩
    have : IsMulCommutative (⊤ : Subgroup G) := hall ⊤
    exact (Subgroup.topEquiv (G := G)).surjective.isMulCommutative
  · intro hcomm
    exact jordanConstant_eq_one_of_comm G

end FiniteAndCommutative

section DirectProducts

private lemma exists_normal_commutative_prod_le {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h₁ : IsJordanGroup G₁) (h₂ : IsJordanGroup G₂)
    (H : Subgroup (G₁ × G₂)) [Finite H] :
    ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧
      A.index ≤ jordanConstant G₁ * jordanConstant G₂ := by
  let π₁ : G₁ × G₂ →* G₁ := MonoidHom.fst G₁ G₂
  let π₂ : G₁ × G₂ →* G₂ := MonoidHom.snd G₁ G₂
  let H₁ : Subgroup G₁ := H.map π₁
  let H₂ : Subgroup G₂ := H.map π₂
  have : Finite H₁ := Finite.Set.finite_image (H : Set (G₁ × G₂)) π₁
  have : Finite H₂ := Finite.Set.finite_image (H : Set (G₁ × G₂)) π₂
  obtain ⟨A₁, hA₁norm, hA₁comm, hA₁idx⟩ := h₁.exists_normal_commutative_index_le H₁
  obtain ⟨A₂, hA₂norm, hA₂comm, hA₂idx⟩ := h₂.exists_normal_commutative_index_le H₂
  have : A₁.Normal := hA₁norm
  have : A₂.Normal := hA₂norm
  have : IsMulCommutative A₁ := hA₁comm
  have : IsMulCommutative A₂ := hA₂comm
  let φ₁ : H →* H₁ := (π₁.comp H.subtype).codRestrict H₁ fun x ↦ Subgroup.mem_map_of_mem π₁ x.2
  let φ₂ : H →* H₂ := (π₂.comp H.subtype).codRestrict H₂ fun x ↦ Subgroup.mem_map_of_mem π₂ x.2
  let ρ : H →* H₁ × H₂ := φ₁.prod φ₂
  have hρ_inj : Function.Injective ρ := by
    intro x y hxy
    have h1 : (x : G₁ × G₂).1 = (y : G₁ × G₂).1 := congrArg (Subtype.val ∘ Prod.fst) hxy
    have h2 : (x : G₁ × G₂).2 = (y : G₁ × G₂).2 := congrArg (Subtype.val ∘ Prod.snd) hxy
    exact Subtype.ext (Prod.ext h1 h2)
  let B : Subgroup (H₁ × H₂) := A₁.prod A₂
  have hBcomm : IsMulCommutative B :=
    IsMulCommutative.of_comm fun x y ↦ Subtype.ext <| Prod.ext
      (Subtype.ext_iff.mp (mul_comm' (⟨x.1.1, x.2.1⟩ : A₁) ⟨y.1.1, y.2.1⟩))
      (Subtype.ext_iff.mp (mul_comm' (⟨x.1.2, x.2.2⟩ : A₂) ⟨y.1.2, y.2.2⟩))
  let A : Subgroup H := B.comap ρ
  have : IsMulCommutative B := hBcomm
  have hAnorm : A.Normal := inferInstance
  have hAcomm : IsMulCommutative A := B.comap_injective_isMulCommutative hρ_inj
  have hAidx_dvd : A.index ∣ B.index := by
    rw [Subgroup.index_comap]
    exact Subgroup.relIndex_dvd_index_of_normal B ρ.range
  have hBpos : 0 < B.index := Nat.pos_of_ne_zero B.index_ne_zero_of_finite
  have hAB : A.index ≤ B.index := Nat.le_of_dvd hBpos hAidx_dvd
  have hB_eq : B.index = A₁.index * A₂.index := Subgroup.index_prod A₁ A₂
  exact ⟨A, hAnorm, hAcomm, hAB.trans (hB_eq.le.trans (Nat.mul_le_mul hA₁idx hA₂idx))⟩

/-- The direct product `G₁ × G₂` of two Jordan groups is a Jordan group (Popov 2014,
Theorem 3). -/
theorem IsJordanGroup.prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h₁ : IsJordanGroup G₁) (h₂ : IsJordanGroup G₂) :
    IsJordanGroup (G₁ × G₂) :=
  ⟨jordanConstant G₁ * jordanConstant G₂,
    Nat.mul_pos h₁.jordanConstant_pos h₂.jordanConstant_pos,
    fun H _ ↦ exists_normal_commutative_prod_le h₁ h₂ H⟩

/-- Submultiplicativity of the Jordan constant under binary direct products: if `G₁` and `G₂` are
Jordan groups, then `jordanConstant (G₁ × G₂) ≤ jordanConstant G₁ * jordanConstant G₂`
(Popov 2014, Theorem 3). -/
theorem jordanConstant_prod_le {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h₁ : IsJordanGroup G₁) (h₂ : IsJordanGroup G₂) :
    jordanConstant (G₁ × G₂) ≤ jordanConstant G₁ * jordanConstant G₂ :=
  ((h₁.prod h₂).jordanConstant_le_iff).mpr
    ⟨Nat.mul_pos h₁.jordanConstant_pos h₂.jordanConstant_pos,
      fun H _ ↦ exists_normal_commutative_prod_le h₁ h₂ H⟩

end DirectProducts

end Group

end PaperLib
