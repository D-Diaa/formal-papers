module

public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
public import PaperLib.GroupTheory.LatticeNormalReflection.Quasihamiltonian

/-!
# Relative Subgroup Commutativity Degree and Two-Degree Criteria

This module develops Tărnăuceanu's relative subgroup commutativity degree
`Group.relSubgroupCommutativityDegree` $sd(H, G)$ of a subgroup $H \le G$ in a finite group $G$,
its image `Group.relSubgroupCommutativityDegreeRange`
$\mathrm{Im}(sd(\cdot, G)) \subseteq \mathbb{Q}$, coprime-product multiplicativity, the two-value
lower bound on $sd(G)$, and concrete witnesses on `QuaternionGroup 2` and `DihedralGroup 3`.

## Main declarations

- **Relative subgroup commutativity degree**: `Group.relSubgroupCommutativityDegree`,
  `Group.relSubgroupCommutativityDegree_def`,
  `Group.relSubgroupCommutativityDegree_eq_sum_natCard_permutableSubgroupSet`,
  `Group.relSubgroupCommutativityDegree_pos`, `Group.relSubgroupCommutativityDegree_nonneg`,
  `Group.relSubgroupCommutativityDegree_le_one`, `Group.relSubgroupCommutativityDegree_bot`,
  `Group.relSubgroupCommutativityDegree_top`, `Group.relSubgroupCommutativityDegree_eq_one_iff`,
  `Group.relSubgroupCommutativityDegree_lt_one_iff`,
  `Group.relSubgroupCommutativityDegree_eq_one_of_le`,
  `Group.relSubgroupCommutativityDegree_eq_one_of_isQuasihamiltonian`,
  `Group.relSubgroupCommutativityDegree_eq_one_of_isDedekind`,
  `Group.relSubgroupCommutativityDegree_map_mulEquiv`,
  `Group.relSubgroupCommutativityDegree_conj`,
  `Group.relSubgroupCommutativityDegree_prod_of_areCoprimeMulTorsion`,
  `Group.relSubgroupCommutativityDegree_prod_subgroup_of_areCoprimeMulTorsion`.
- **Range of relative subgroup commutativity degrees**:
  `Group.relSubgroupCommutativityDegreeRange`, `Group.relSubgroupCommutativityDegreeRange_def`,
  `Group.mem_relSubgroupCommutativityDegreeRange_iff`,
  `Group.relSubgroupCommutativityDegree_mem_range`,
  `Group.one_mem_relSubgroupCommutativityDegreeRange`,
  `Group.subgroupCommutativityDegree_mem_relSubgroupCommutativityDegreeRange`,
  `Group.relSubgroupCommutativityDegreeRange_finite`,
  `Group.instFiniteRelSubgroupCommutativityDegreeRange`,
  `Group.relSubgroupCommutativityDegreeRange_congr`,
  `Group.natCard_relSubgroupCommutativityDegreeRange_pos`,
  `Group.relSubgroupCommutativityDegreeRange_eq_singleton_one_iff`,
  `Group.natCard_relSubgroupCommutativityDegreeRange_eq_one_iff`,
  `Group.two_le_natCard_relSubgroupCommutativityDegreeRange_of_not_isQuasihamiltonian`,
  `Group.relSubgroupCommutativityDegreeRange_prod_of_areCoprimeMulTorsion`,
  `Group.relSubgroupCommutativityDegreeRange_prod_of_isQuasihamiltonian_right`,
  `Group.relSubgroupCommutativityDegreeRange_prod_of_isQuasihamiltonian_left`.
- **Two-degree lower bound and strict-inequality criteria**:
  `Group.le_subgroupCommutativityDegree_of_natCard_relRange_eq_two`,
  `Group.natCard_relSubgroupCommutativityDegreeRange_ne_two_of_lt`,
  `Group.two_lt_natCard_relSubgroupCommutativityDegreeRange_of_lt`,
  `Group.two_lt_natCard_relSubgroupCommutativityDegreeRange_of_not_isDedekind`,
  `Group.subgroupCommutativityDegree_lt_criterion_of_isDedekind`.
- **Witnesses**: `Group.natCard_relSubgroupCommutativityDegreeRange_quaternionGroup_two`,
  `Group.two_le_natCard_relSubgroupCommutativityDegreeRange_dihedralGroup_three`,
  `Group.quaternionGroup_two_lt_criterion_and_natCard_relRange_eq_one`.
-/

public section

open scoped Pointwise

namespace Group

/-! ### 1. Relative Subgroup Commutativity Degree -/

/-- The *relative subgroup commutativity degree* of a subgroup $H \le G$ in a finite group $G$:
$$sd(H, G) = \frac{|\{(K, L) \in \mathcal{L}(H) \times \mathcal{L}(G) \mid KL = LK\}|}
  {|\mathcal{L}(H)| \cdot |\mathcal{L}(G)|},$$
the probability that a uniformly chosen subgroup $K \le H$ permutes with a uniformly chosen
subgroup $L \le G$. -/
@[expose, nolint unusedArguments]
noncomputable def relSubgroupCommutativityDegree {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) : ℚ :=
  (Nat.card {p : Set.Iic H × Subgroup G // Subgroup.ArePermutable p.1.1 p.2} : ℚ) /
    ((Nat.card (Subgroup H) : ℚ) * (Nat.card (Subgroup G) : ℚ))

section RelSubgroupCommutativityDegree

variable {G G' : Type*} [Group G] [Group G']

private lemma natCard_Iic_eq_natCard_subgroup (H : Subgroup G) :
    Nat.card (Set.Iic H) = Nat.card (Subgroup H) :=
  (Nat.card_congr (Subgroup.MapSubtype.orderIso H).toEquiv).symm

/-- Definitional formula for `Group.relSubgroupCommutativityDegree`. -/
theorem relSubgroupCommutativityDegree_def [Finite G] (H : Subgroup G) :
    relSubgroupCommutativityDegree H =
      (Nat.card {p : Set.Iic H × Subgroup G // Subgroup.ArePermutable p.1.1 p.2} : ℚ) /
        ((Nat.card (Subgroup H) : ℚ) * (Nat.card (Subgroup G) : ℚ)) := rfl

/-- Fiberwise sum formula for `Group.relSubgroupCommutativityDegree`:
$sd(H, G) = \frac{1}{|\mathcal{L}(H)| \cdot |\mathcal{L}(G)|} \sum_{K \le H} |\mathcal{C}(K)|$. -/
theorem relSubgroupCommutativityDegree_eq_sum_natCard_permutableSubgroupSet [Finite G]
    (H : Subgroup G) :
    relSubgroupCommutativityDegree H =
      (∑ᶠ K : Set.Iic H, (Nat.card (permutableSubgroupSet G K.1) : ℚ)) /
        ((Nat.card (Subgroup H) : ℚ) * (Nat.card (Subgroup G) : ℚ)) := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let _ : Fintype (Set.Iic H) := Fintype.ofFinite (Set.Iic H)
  rw [relSubgroupCommutativityDegree_def]
  congr 1
  have heq : {p : Set.Iic H × Subgroup G // Subgroup.ArePermutable p.1.1 p.2} ≃
      Σ K : Set.Iic H, permutableSubgroupSet G K.1 :=
    ⟨fun ⟨⟨K, L⟩, h⟩ ↦ ⟨K, ⟨L, h⟩⟩, fun ⟨K, ⟨L, h⟩⟩ ↦ ⟨⟨K, L⟩, h⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  have hcard : Nat.card {p : Set.Iic H × Subgroup G // Subgroup.ArePermutable p.1.1 p.2} =
      ∑ K : Set.Iic H, Nat.card (permutableSubgroupSet G K.1) := by
    rw [Nat.card_congr heq]
    let _ : ∀ K : Set.Iic H, Fintype (permutableSubgroupSet G K.1) :=
      fun K ↦ Fintype.ofFinite (permutableSubgroupSet G K.1)
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun K _ ↦ (Nat.card_eq_fintype_card).symm
  rw [hcard, finsum_eq_sum_of_fintype, Nat.cast_sum]

/-- The relative subgroup commutativity degree of any subgroup of a finite group is strictly
positive. -/
theorem relSubgroupCommutativityDegree_pos [Finite G] (H : Subgroup G) :
    0 < relSubgroupCommutativityDegree H := by
  rw [relSubgroupCommutativityDegree_def]
  have hnum : 0 < Nat.card {p : Set.Iic H × Subgroup G // Subgroup.ArePermutable p.1.1 p.2} :=
    have : Nonempty {p : Set.Iic H × Subgroup G // Subgroup.ArePermutable p.1.1 p.2} :=
      ⟨⟨(⟨⊥, Set.mem_Iic.mpr bot_le⟩, ⊥), Subgroup.arePermutable_bot_left ⊥⟩⟩
    Nat.card_pos
  have hH : 0 < Nat.card (Subgroup H) := Nat.card_pos
  have hG : 0 < Nat.card (Subgroup G) := Nat.card_pos
  positivity

/-- The relative subgroup commutativity degree of any subgroup of a finite group is nonnegative. -/
theorem relSubgroupCommutativityDegree_nonneg [Finite G] (H : Subgroup G) :
    0 ≤ relSubgroupCommutativityDegree H :=
  (relSubgroupCommutativityDegree_pos H).le

/-- The relative subgroup commutativity degree of any subgroup of a finite group is at most `1`. -/
theorem relSubgroupCommutativityDegree_le_one [Finite G] (H : Subgroup G) :
    relSubgroupCommutativityDegree H ≤ 1 := by
  rw [relSubgroupCommutativityDegree_def]
  have hH : 0 < Nat.card (Subgroup H) := Nat.card_pos
  have hG : 0 < Nat.card (Subgroup G) := Nat.card_pos
  have hden_pos : (0 : ℚ) < (Nat.card (Subgroup H) : ℚ) * (Nat.card (Subgroup G) : ℚ) := by
    positivity
  rw [div_le_one hden_pos]
  have hle : Nat.card {p : Set.Iic H × Subgroup G // Subgroup.ArePermutable p.1.1 p.2} ≤
      Nat.card (Subgroup H) * Nat.card (Subgroup G) := by
    calc Nat.card {p : Set.Iic H × Subgroup G // Subgroup.ArePermutable p.1.1 p.2}
        ≤ Nat.card (Set.Iic H × Subgroup G) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Nat.card (Set.Iic H) * Nat.card (Subgroup G) := Nat.card_prod _ _
      _ = Nat.card (Subgroup H) * Nat.card (Subgroup G) := by
          rw [natCard_Iic_eq_natCard_subgroup H]
  exact_mod_cast hle

/-- A subgroup `H ≤ G` of a finite group `G` satisfies `relSubgroupCommutativityDegree H = 1` if
and only if every subgroup `K ≤ H` is permutable in `G`. -/
theorem relSubgroupCommutativityDegree_eq_one_iff [Finite G] (H : Subgroup G) :
    relSubgroupCommutativityDegree H = 1 ↔ ∀ K : Subgroup G, K ≤ H → K.IsPermutable := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let _ : Fintype (Set.Iic H) := Fintype.ofFinite (Set.Iic H)
  rw [relSubgroupCommutativityDegree_def]
  have hH : 0 < Nat.card (Subgroup H) := Nat.card_pos
  have hG : 0 < Nat.card (Subgroup G) := Nat.card_pos
  have hden_pos : (0 : ℚ) < (Nat.card (Subgroup H) : ℚ) * (Nat.card (Subgroup G) : ℚ) := by
    positivity
  rw [div_eq_one_iff_eq hden_pos.ne']
  have hprod : (Nat.card (Subgroup H) : ℚ) * (Nat.card (Subgroup G) : ℚ) =
      (Nat.card (Set.Iic H × Subgroup G) : ℚ) := by
    rw [Nat.card_prod, natCard_Iic_eq_natCard_subgroup H, Nat.cast_mul]
  rw [hprod, Nat.cast_inj]
  let _ : Fintype {p : Set.Iic H × Subgroup G // Subgroup.ArePermutable p.1.1 p.2} :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun h K hKH ↦ Subgroup.isPermutable_iff_forall_arePermutable.mpr fun L ↦ ?_, fun h ↦ ?_⟩
  · have hfilt :
        (Finset.univ.filter fun p : Set.Iic H × Subgroup G ↦ Subgroup.ArePermutable p.1.1 p.2) =
          Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
    have hmem : ((⟨K, Set.mem_Iic.mpr hKH⟩ : Set.Iic H), L) ∈ Finset.univ.filter
        fun p : Set.Iic H × Subgroup G ↦ Subgroup.ArePermutable p.1.1 p.2 :=
      hfilt.symm ▸ Finset.mem_univ ((⟨K, Set.mem_Iic.mpr hKH⟩ : Set.Iic H), L)
    exact (Finset.mem_filter.mp hmem).2
  · rw [Finset.filter_true_of_mem fun p _ ↦
        Subgroup.isPermutable_iff_forall_arePermutable.mp (h p.1.1 p.1.2) p.2, Finset.card_univ]

/-- A subgroup `H ≤ G` of a finite group `G` satisfies `relSubgroupCommutativityDegree H < 1` if
and only if `H` contains a non-permutable subgroup of `G`. -/
theorem relSubgroupCommutativityDegree_lt_one_iff [Finite G] (H : Subgroup G) :
    relSubgroupCommutativityDegree H < 1 ↔ ∃ K : Subgroup G, K ≤ H ∧ ¬ K.IsPermutable := by
  rw [lt_iff_le_and_ne, and_iff_right (relSubgroupCommutativityDegree_le_one H),
    ne_eq, relSubgroupCommutativityDegree_eq_one_iff]
  push Not
  rfl

/-- Having relative subgroup commutativity degree `1` is downward-closed under subgroup
inclusion. -/
theorem relSubgroupCommutativityDegree_eq_one_of_le [Finite G] {K H : Subgroup G} (hKH : K ≤ H)
    (hH : relSubgroupCommutativityDegree H = 1) : relSubgroupCommutativityDegree K = 1 :=
  (relSubgroupCommutativityDegree_eq_one_iff K).mpr fun L hLK ↦
    (relSubgroupCommutativityDegree_eq_one_iff H).mp hH L (hLK.trans hKH)

/-- The trivial subgroup `⊥` has relative subgroup commutativity degree `1`. -/
@[simp] theorem relSubgroupCommutativityDegree_bot [Finite G] :
    relSubgroupCommutativityDegree (⊥ : Subgroup G) = 1 :=
  (relSubgroupCommutativityDegree_eq_one_iff ⊥).mpr fun K hK ↦ by
    rw [le_bot_iff.mp hK]
    exact Subgroup.isPermutable_iff_forall_arePermutable.mpr Subgroup.arePermutable_bot_left

/-- The whole group `⊤` has relative subgroup commutativity degree equal to
`Group.subgroupCommutativityDegree G`. -/
@[simp] theorem relSubgroupCommutativityDegree_top [Finite G] :
    relSubgroupCommutativityDegree (⊤ : Subgroup G) = subgroupCommutativityDegree G := by
  rw [relSubgroupCommutativityDegree_def, subgroupCommutativityDegree_def]
  have eTop : Set.Iic (⊤ : Subgroup G) ≃ Subgroup G :=
    ⟨Subtype.val, fun K ↦ ⟨K, Set.mem_Iic.mpr le_top⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hden : Nat.card (Subgroup (⊤ : Subgroup G)) = Nat.card (Subgroup G) := by
    rw [← natCard_Iic_eq_natCard_subgroup ⊤, Nat.card_congr eTop]
  have hnum : Nat.card {p : Set.Iic (⊤ : Subgroup G) × Subgroup G //
        Subgroup.ArePermutable p.1.1 p.2} =
      Nat.card {p : Subgroup G × Subgroup G // Subgroup.ArePermutable p.1 p.2} :=
    Nat.card_congr
      ⟨fun ⟨⟨K, L⟩, h⟩ ↦ ⟨(K.1, L), h⟩, fun ⟨⟨K, L⟩, h⟩ ↦ ⟨(⟨K, Set.mem_Iic.mpr le_top⟩, L), h⟩,
        fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  rw [hnum, hden, sq]

/-- Every subgroup of a finite quasihamiltonian group has relative subgroup commutativity degree
`1`. -/
theorem relSubgroupCommutativityDegree_eq_one_of_isQuasihamiltonian [Finite G]
    (hG : IsQuasihamiltonian G) (H : Subgroup G) : relSubgroupCommutativityDegree H = 1 :=
  (relSubgroupCommutativityDegree_eq_one_iff H).mpr fun K _ ↦
    isQuasihamiltonian_iff_forall_isPermutable.mp hG K

/-- Every subgroup of a finite Dedekind group has relative subgroup commutativity degree `1`. -/
theorem relSubgroupCommutativityDegree_eq_one_of_isDedekind [Finite G] [IsDedekind G]
    (H : Subgroup G) : relSubgroupCommutativityDegree H = 1 :=
  relSubgroupCommutativityDegree_eq_one_of_isQuasihamiltonian IsQuasihamiltonian.of_isDedekind H

/-- Relative subgroup commutativity degree is invariant under group isomorphisms. -/
theorem relSubgroupCommutativityDegree_map_mulEquiv [Finite G] [Finite G'] (e : G ≃* G')
    (H : Subgroup G) :
    relSubgroupCommutativityDegree (H.map (e : G →* G')) = relSubgroupCommutativityDegree H := by
  rw [relSubgroupCommutativityDegree_def, relSubgroupCommutativityDegree_def]
  let eSub : Subgroup G ≃ Subgroup G' :=
    ⟨Subgroup.map (e : G →* G'), Subgroup.map (e.symm : G' →* G),
      fun K ↦ by simp [Subgroup.map_map], fun K' ↦ by simp [Subgroup.map_map]⟩
  let eIic : Set.Iic H ≃ Set.Iic (H.map (e : G →* G')) :=
    { toFun := fun K ↦ ⟨K.1.map (e : G →* G'), Subgroup.map_mono K.2⟩
      invFun := fun K' ↦ ⟨K'.1.map (e.symm : G' →* G), by
        simpa [Subgroup.map_map] using Subgroup.map_mono (f := (e.symm : G' →* G)) K'.2⟩
      left_inv := fun K ↦ Subtype.ext (eSub.left_inv K.1)
      right_inv := fun K' ↦ Subtype.ext (eSub.right_inv K'.1) }
  have hdenG : Nat.card (Subgroup G') = Nat.card (Subgroup G) := (Nat.card_congr eSub).symm
  have hdenH : Nat.card (Subgroup (H.map (e : G →* G'))) = Nat.card (Subgroup H) := by
    rw [← natCard_Iic_eq_natCard_subgroup, ← natCard_Iic_eq_natCard_subgroup,
      ← Nat.card_congr eIic]
  have hnum : Nat.card {p : Set.Iic (H.map (e : G →* G')) × Subgroup G' //
        Subgroup.ArePermutable p.1.1 p.2} =
      Nat.card {p : Set.Iic H × Subgroup G // Subgroup.ArePermutable p.1.1 p.2} :=
    (Nat.card_congr
      { toFun := fun ⟨⟨K, L⟩, h⟩ ↦
          ⟨(eIic K, eSub L), (Subgroup.arePermutable_map_mulEquiv_iff e K.1 L).mpr h⟩
        invFun := fun ⟨⟨K', L'⟩, h'⟩ ↦
          ⟨(eIic.symm K', eSub.symm L'),
            (Subgroup.arePermutable_map_mulEquiv_iff e.symm K'.1 L').mpr h'⟩
        left_inv := fun ⟨⟨K, L⟩, _⟩ ↦
          Subtype.ext (Prod.ext (eIic.left_inv K) (eSub.left_inv L))
        right_inv := fun ⟨⟨K', L'⟩, _⟩ ↦
          Subtype.ext (Prod.ext (eIic.right_inv K') (eSub.right_inv L')) }).symm
  rw [hnum, hdenH, hdenG]

/-- Conjugate subgroups of a finite group have the same relative subgroup commutativity degree. -/
theorem relSubgroupCommutativityDegree_conj [Finite G] (g : G) (H : Subgroup G) :
    relSubgroupCommutativityDegree (MulAut.conj g • H) = relSubgroupCommutativityDegree H := by
  have heq : MulAut.conj g • H = H.map (MulAut.conj g : G →* G) := rfl
  rw [heq]
  exact relSubgroupCommutativityDegree_map_mulEquiv (MulAut.conj g) H

/-- Multiplicativity of `Group.relSubgroupCommutativityDegree` across a coprime periodic direct
product `G₁ × G₂`: for any `H ≤ G₁ × G₂`,
`sd(H, G₁ × G₂) = sd(H.map fst, G₁) * sd(H.map snd, G₂)`. -/
theorem relSubgroupCommutativityDegree_prod_of_areCoprimeMulTorsion {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (hcop : AreCoprimeMulTorsion G₁ G₂) (H : Subgroup (G₁ × G₂)) :
    relSubgroupCommutativityDegree H =
      relSubgroupCommutativityDegree (H.map (MonoidHom.fst G₁ G₂)) *
        relSubgroupCommutativityDegree (H.map (MonoidHom.snd G₁ G₂)) := by
  rw [relSubgroupCommutativityDegree_def, relSubgroupCommutativityDegree_def,
    relSubgroupCommutativityDegree_def]
  set H₁ : Subgroup G₁ := H.map (MonoidHom.fst G₁ G₂)
  set H₂ : Subgroup G₂ := H.map (MonoidHom.snd G₁ G₂)
  have hdenG : Nat.card (Subgroup (G₁ × G₂)) =
      Nat.card (Subgroup G₁) * Nat.card (Subgroup G₂) := by
    rw [Nat.card_congr hcop.subgroupOrderIso.toEquiv, Nat.card_prod]
  let eIic : Set.Iic H ≃ Set.Iic H₁ × Set.Iic H₂ :=
    { toFun := fun K ↦
        (⟨K.1.map (MonoidHom.fst G₁ G₂), Subgroup.map_mono K.2⟩,
          ⟨K.1.map (MonoidHom.snd G₁ G₂), Subgroup.map_mono K.2⟩)
      invFun := fun P ↦
        ⟨P.1.1.prod P.2.1, (Subgroup.prod_mono P.1.2 P.2.2).trans_eq (hcop.eq_prod_map H).symm⟩
      left_inv := fun K ↦ Subtype.ext (hcop.eq_prod_map K.1).symm
      right_inv := fun ⟨⟨A, _⟩, ⟨B, _⟩⟩ ↦ by
        have h := hcop.subgroupOrderIso.apply_symm_apply (A, B)
        simp only [AreCoprimeMulTorsion.subgroupOrderIso_apply,
          AreCoprimeMulTorsion.subgroupOrderIso_symm_apply, Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2) }
  have hdenH : Nat.card (Subgroup H) = Nat.card (Subgroup H₁) * Nat.card (Subgroup H₂) := by
    rw [← natCard_Iic_eq_natCard_subgroup H, ← natCard_Iic_eq_natCard_subgroup H₁,
      ← natCard_Iic_eq_natCard_subgroup H₂, Nat.card_congr eIic, Nat.card_prod]
  let ePairs :
      {p : Set.Iic H × Subgroup (G₁ × G₂) // Subgroup.ArePermutable p.1.1 p.2} ≃
        {p : Set.Iic H₁ × Subgroup G₁ // Subgroup.ArePermutable p.1.1 p.2} ×
          {p : Set.Iic H₂ × Subgroup G₂ // Subgroup.ArePermutable p.1.1 p.2} :=
    { toFun := fun ⟨⟨K, L⟩, hKL⟩ ↦
        have hP := (hcop.prod_arePermutable_iff K.1 L).mp hKL
        (⟨((eIic K).1, L.map (MonoidHom.fst G₁ G₂)), hP.1⟩,
          ⟨((eIic K).2, L.map (MonoidHom.snd G₁ G₂)), hP.2⟩)
      invFun := fun ⟨⟨⟨K₁, L₁⟩, h₁⟩, ⟨⟨K₂, L₂⟩, h₂⟩⟩ ↦
        ⟨(eIic.symm (K₁, K₂), L₁.prod L₂),
          (Subgroup.prod_arePermutable_iff K₁.1 L₁ K₂.1 L₂).mpr ⟨h₁, h₂⟩⟩
      left_inv := fun ⟨⟨K, L⟩, _⟩ ↦
        Subtype.ext (Prod.ext (eIic.left_inv K) (hcop.eq_prod_map L).symm)
      right_inv := fun ⟨⟨⟨K₁, L₁⟩, _⟩, ⟨⟨K₂, L₂⟩, _⟩⟩ ↦ by
        dsimp only
        have hK := eIic.apply_symm_apply (K₁, K₂)
        have hK1 : (eIic (eIic.symm (K₁, K₂))).1 = K₁ := congrArg Prod.fst hK
        have hK2 : (eIic (eIic.symm (K₁, K₂))).2 = K₂ := congrArg Prod.snd hK
        have hL := hcop.subgroupOrderIso.apply_symm_apply (L₁, L₂)
        simp only [AreCoprimeMulTorsion.subgroupOrderIso_apply,
          AreCoprimeMulTorsion.subgroupOrderIso_symm_apply, Prod.mk.injEq] at hL
        exact Prod.ext (Subtype.ext (Prod.ext hK1 hL.1)) (Subtype.ext (Prod.ext hK2 hL.2)) }
  have hnum : Nat.card {p : Set.Iic H × Subgroup (G₁ × G₂) // Subgroup.ArePermutable p.1.1 p.2} =
      Nat.card {p : Set.Iic H₁ × Subgroup G₁ // Subgroup.ArePermutable p.1.1 p.2} *
        Nat.card {p : Set.Iic H₂ × Subgroup G₂ // Subgroup.ArePermutable p.1.1 p.2} := by
    rw [Nat.card_congr ePairs, Nat.card_prod]
  rw [hnum, hdenH, hdenG, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]
  congr 1
  ring

/-- Multiplicativity of `Group.relSubgroupCommutativityDegree` on product subgroups `H₁.prod H₂`
under `AreCoprimeMulTorsion G₁ G₂`. -/
theorem relSubgroupCommutativityDegree_prod_subgroup_of_areCoprimeMulTorsion {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (hcop : AreCoprimeMulTorsion G₁ G₂) (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    relSubgroupCommutativityDegree (H₁.prod H₂) =
      relSubgroupCommutativityDegree H₁ * relSubgroupCommutativityDegree H₂ := by
  have h := hcop.subgroupOrderIso.apply_symm_apply (H₁, H₂)
  simp only [AreCoprimeMulTorsion.subgroupOrderIso_apply,
    AreCoprimeMulTorsion.subgroupOrderIso_symm_apply, Prod.mk.injEq] at h
  rw [relSubgroupCommutativityDegree_prod_of_areCoprimeMulTorsion hcop (H₁.prod H₂), h.1, h.2]

end RelSubgroupCommutativityDegree

/-! ### 2. Range of Relative Subgroup Commutativity Degrees -/

/-- The set of all relative subgroup commutativity degrees attained by subgroups of a finite group
$G$: $\mathrm{Im}(sd(\cdot, G)) = \{sd(H, G) \mid H \le G\} \subseteq \mathbb{Q}$. -/
@[expose]
noncomputable def relSubgroupCommutativityDegreeRange (G : Type*) [Group G] [Finite G] : Set ℚ :=
  Set.range (relSubgroupCommutativityDegree (G := G))

section RelSubgroupCommutativityDegreeRange

variable {G G' : Type*} [Group G] [Group G']

/-- Definitional equation for `Group.relSubgroupCommutativityDegreeRange`. -/
theorem relSubgroupCommutativityDegreeRange_def [Finite G] :
    relSubgroupCommutativityDegreeRange G =
      Set.range (relSubgroupCommutativityDegree (G := G)) := rfl

/-- Membership characterization for `Group.relSubgroupCommutativityDegreeRange`. -/
theorem mem_relSubgroupCommutativityDegreeRange_iff [Finite G] {q : ℚ} :
    q ∈ relSubgroupCommutativityDegreeRange G ↔
      ∃ H : Subgroup G, relSubgroupCommutativityDegree H = q := Iff.rfl

/-- Every subgroup's relative subgroup commutativity degree lies in
`Group.relSubgroupCommutativityDegreeRange G`. -/
theorem relSubgroupCommutativityDegree_mem_range [Finite G] (H : Subgroup G) :
    relSubgroupCommutativityDegree H ∈ relSubgroupCommutativityDegreeRange G :=
  ⟨H, rfl⟩

/-- `1` always belongs to `Group.relSubgroupCommutativityDegreeRange G` (attained at `⊥`). -/
theorem one_mem_relSubgroupCommutativityDegreeRange [Finite G] :
    (1 : ℚ) ∈ relSubgroupCommutativityDegreeRange G :=
  ⟨⊥, relSubgroupCommutativityDegree_bot⟩

/-- `Group.subgroupCommutativityDegree G` always belongs to
`Group.relSubgroupCommutativityDegreeRange G` (attained at `⊤`). -/
theorem subgroupCommutativityDegree_mem_relSubgroupCommutativityDegreeRange [Finite G] :
    subgroupCommutativityDegree G ∈ relSubgroupCommutativityDegreeRange G :=
  ⟨⊤, relSubgroupCommutativityDegree_top⟩

/-- The range of relative subgroup commutativity degrees of a finite group is finite. -/
theorem relSubgroupCommutativityDegreeRange_finite [Finite G] :
    (relSubgroupCommutativityDegreeRange G).Finite :=
  Set.finite_range _

/-- `Finiteness` instance on the subtype `Group.relSubgroupCommutativityDegreeRange G`. -/
instance instFiniteRelSubgroupCommutativityDegreeRange [Finite G] :
    Finite (relSubgroupCommutativityDegreeRange G) :=
  relSubgroupCommutativityDegreeRange_finite.to_subtype

/-- Isomorphic finite groups have the same range of relative subgroup commutativity degrees. -/
theorem relSubgroupCommutativityDegreeRange_congr [Finite G] [Finite G'] (e : G ≃* G') :
    relSubgroupCommutativityDegreeRange G = relSubgroupCommutativityDegreeRange G' := by
  ext q
  simp only [mem_relSubgroupCommutativityDegreeRange_iff]
  exact ⟨fun ⟨H, hH⟩ ↦
      ⟨H.map (e : G →* G'), (relSubgroupCommutativityDegree_map_mulEquiv e H).trans hH⟩,
    fun ⟨H', hH'⟩ ↦
      ⟨H'.map (e.symm : G' →* G),
        (relSubgroupCommutativityDegree_map_mulEquiv e.symm H').trans hH'⟩⟩

/-- Every finite group attains at least one relative subgroup commutativity degree. -/
theorem natCard_relSubgroupCommutativityDegreeRange_pos [Finite G] :
    1 ≤ Nat.card (relSubgroupCommutativityDegreeRange G) :=
  have : Nonempty (relSubgroupCommutativityDegreeRange G) :=
    ⟨⟨1, one_mem_relSubgroupCommutativityDegreeRange⟩⟩
  Nat.card_pos

/-- A finite group `G` has `relSubgroupCommutativityDegreeRange G = {1}` if and only if `G` is
quasihamiltonian. -/
theorem relSubgroupCommutativityDegreeRange_eq_singleton_one_iff [Finite G] :
    relSubgroupCommutativityDegreeRange G = {1} ↔ IsQuasihamiltonian G := by
  refine ⟨fun h ↦ subgroupCommutativityDegree_eq_one_iff.mp ?_, fun h ↦ ?_⟩
  · have hmem : subgroupCommutativityDegree G ∈ ({1} : Set ℚ) :=
      h ▸ subgroupCommutativityDegree_mem_relSubgroupCommutativityDegreeRange
    exact Set.mem_singleton_iff.mp hmem
  · ext q
    simp only [mem_relSubgroupCommutativityDegreeRange_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨H, hH⟩ ↦
        hH.symm.trans (relSubgroupCommutativityDegree_eq_one_of_isQuasihamiltonian h H),
      fun hq ↦ ⟨⊥, relSubgroupCommutativityDegree_bot.trans hq.symm⟩⟩

/-- A finite group `G` attains a unique relative subgroup commutativity degree if and only if `G`
is quasihamiltonian. -/
theorem natCard_relSubgroupCommutativityDegreeRange_eq_one_iff [Finite G] :
    Nat.card (relSubgroupCommutativityDegreeRange G) = 1 ↔ IsQuasihamiltonian G := by
  rw [← relSubgroupCommutativityDegreeRange_eq_singleton_one_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact Nat.card_unique⟩
  have ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp h
  ext q
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hq ↦ congrArg Subtype.val
      (hsub.elim ⟨q, hq⟩ ⟨1, one_mem_relSubgroupCommutativityDegreeRange⟩),
    fun hq ↦ hq ▸ one_mem_relSubgroupCommutativityDegreeRange⟩

/-- Every finite non-quasihamiltonian group attains at least two distinct relative subgroup
commutativity degrees. -/
theorem two_le_natCard_relSubgroupCommutativityDegreeRange_of_not_isQuasihamiltonian [Finite G]
    (hG : ¬ IsQuasihamiltonian G) :
    2 ≤ Nat.card (relSubgroupCommutativityDegreeRange G) := by
  have hpos := natCard_relSubgroupCommutativityDegreeRange_pos (G := G)
  have hne : Nat.card (relSubgroupCommutativityDegreeRange G) ≠ 1 :=
    mt natCard_relSubgroupCommutativityDegreeRange_eq_one_iff.mp hG
  omega

/-- For a coprime periodic direct product `G₁ × G₂`, the range of relative subgroup commutativity
degrees equals the pointwise product of the factor ranges. -/
theorem relSubgroupCommutativityDegreeRange_prod_of_areCoprimeMulTorsion {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] (hcop : AreCoprimeMulTorsion G₁ G₂) :
    relSubgroupCommutativityDegreeRange (G₁ × G₂) =
      relSubgroupCommutativityDegreeRange G₁ * relSubgroupCommutativityDegreeRange G₂ := by
  ext q
  simp only [mem_relSubgroupCommutativityDegreeRange_iff, Set.mem_mul]
  refine ⟨fun ⟨H, hH⟩ ↦ ?_, fun ⟨q₁, ⟨H₁, h₁⟩, q₂, ⟨H₂, h₂⟩, hmul⟩ ↦ ?_⟩
  · refine ⟨relSubgroupCommutativityDegree (H.map (MonoidHom.fst G₁ G₂)), ⟨_, rfl⟩,
      relSubgroupCommutativityDegree (H.map (MonoidHom.snd G₁ G₂)), ⟨_, rfl⟩, ?_⟩
    rw [← relSubgroupCommutativityDegree_prod_of_areCoprimeMulTorsion hcop H, hH]
  · refine ⟨H₁.prod H₂, ?_⟩
    rw [relSubgroupCommutativityDegree_prod_subgroup_of_areCoprimeMulTorsion hcop H₁ H₂,
      h₁, h₂, hmul]

/-- Taking a coprime direct product with a finite quasihamiltonian group on the right preserves the
range of relative subgroup commutativity degrees. -/
theorem relSubgroupCommutativityDegreeRange_prod_of_isQuasihamiltonian_right {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (hcop : AreCoprimeMulTorsion G₁ G₂) (hG₂ : IsQuasihamiltonian G₂) :
    relSubgroupCommutativityDegreeRange (G₁ × G₂) = relSubgroupCommutativityDegreeRange G₁ := by
  rw [relSubgroupCommutativityDegreeRange_prod_of_areCoprimeMulTorsion hcop,
    relSubgroupCommutativityDegreeRange_eq_singleton_one_iff.mpr hG₂]
  ext q
  simp

/-- Taking a coprime direct product with a finite quasihamiltonian group on the left preserves the
range of relative subgroup commutativity degrees. -/
theorem relSubgroupCommutativityDegreeRange_prod_of_isQuasihamiltonian_left {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (hcop : AreCoprimeMulTorsion G₁ G₂) (hG₁ : IsQuasihamiltonian G₁) :
    relSubgroupCommutativityDegreeRange (G₁ × G₂) = relSubgroupCommutativityDegreeRange G₂ := by
  rw [relSubgroupCommutativityDegreeRange_prod_of_areCoprimeMulTorsion hcop,
    relSubgroupCommutativityDegreeRange_eq_singleton_one_iff.mpr hG₁]
  ext q
  simp

end RelSubgroupCommutativityDegreeRange

/-! ### 3. Two-Degree Lower Bound and Lazorec–Tărnăuceanu Criterion -/

section TwoDegreeCriterion

variable {G : Type*} [Group G]

private lemma natCard_permutableSubgroupSet_eq_of_isPermutable {K : Subgroup G}
    (hK : K.IsPermutable) :
    Nat.card (permutableSubgroupSet G K) = Nat.card (Subgroup G) := by
  have huniv : permutableSubgroupSet G K = Set.univ := by
    ext L
    simp [Subgroup.isPermutable_iff_forall_arePermutable.mp hK L]
  rw [huniv, Nat.card_congr (Equiv.Set.univ (Subgroup G))]

private lemma natCard_normalSublattice_add_one_le_permutableSubgroupSet [Finite G]
    {H : Subgroup G} (hHn : ¬ H.Normal) :
    Nat.card (Subgroup.normalSublattice G) + 1 ≤ Nat.card (permutableSubgroupSet G H) := by
  let f : Option (Subgroup.normalSublattice G) → permutableSubgroupSet G H :=
    Option.elim' ⟨H, Subgroup.ArePermutable.refl H⟩
      fun N ↦ ⟨(N : Subgroup G), Subgroup.ArePermutable.of_normal_right H⟩
  have hf : Function.Injective f := by
    rintro (_ | N₁) (_ | N₂) heq
    · rfl
    · exfalso
      have hH : H = (N₂ : Subgroup G) := congrArg Subtype.val heq
      exact hHn (hH ▸ Subgroup.mem_normalSublattice_iff.mp N₂.2)
    · exfalso
      have hH : (N₁ : Subgroup G) = H := congrArg Subtype.val heq
      exact hHn (hH ▸ Subgroup.mem_normalSublattice_iff.mp N₁.2)
    · have hval : (N₁ : Subgroup G) = (N₂ : Subgroup G) :=
        congrArg (Subtype.val : permutableSubgroupSet G H → Subgroup G) heq
      exact congrArg some (Subtype.ext hval)
  have hle := Nat.card_le_card_of_injective f hf
  classical
  let _ : Fintype (Subgroup.normalSublattice G) := Fintype.ofFinite _
  rwa [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hle

private lemma natCard_normalSublattice_add_one_le_subgroup [Finite G]
    {H : Subgroup G} (hHn : ¬ H.Normal) :
    Nat.card (Subgroup.normalSublattice G) + 1 ≤ Nat.card (Subgroup G) :=
  (natCard_normalSublattice_add_one_le_permutableSubgroupSet hHn).trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

private lemma natCard_normalSublattice_eq_subgroup_of_isDedekind [IsDedekind G] :
    Nat.card (Subgroup.normalSublattice G) = Nat.card (Subgroup G) :=
  Nat.card_congr
    ⟨Subtype.val, fun K ↦ ⟨K, Subgroup.mem_normalSublattice_iff.mpr (IsDedekind.normal K)⟩,
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- **Lazorec–Tărnăuceanu two-degree lower bound**: if a finite group $G$ has exactly two distinct
relative subgroup commutativity degrees, then
$$\frac{1}{2} + \frac{|\mathcal{N}(G)| + 1}{2 |\mathcal{L}(G)|} \le sd(G).$$
This holds unconditionally without any non-Dedekind hypothesis. -/
theorem le_subgroupCommutativityDegree_of_natCard_relRange_eq_two [Finite G]
    (h2 : Nat.card (relSubgroupCommutativityDegreeRange G) = 2) :
    (1 : ℚ) / 2 + ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1) /
        (2 * (Nat.card (Subgroup G) : ℚ)) ≤
      subgroupCommutativityDegree G := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  have hnotqh : ¬ IsQuasihamiltonian G := by
    intro hqh
    have h1 := natCard_relSubgroupCommutativityDegreeRange_eq_one_iff.mpr hqh
    omega
  have hsd_ne_one : subgroupCommutativityDegree G ≠ 1 :=
    mt subgroupCommutativityDegree_eq_one_iff.mp hnotqh
  have hrange_eq : relSubgroupCommutativityDegreeRange G = {1, subgroupCommutativityDegree G} := by
    let s : Finset ℚ := (relSubgroupCommutativityDegreeRange_finite (G := G)).toFinset
    have hsub : ({1, subgroupCommutativityDegree G} : Finset ℚ) ⊆ s := by
      intro q hq
      rw [Set.Finite.mem_toFinset]
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact one_mem_relSubgroupCommutativityDegreeRange
      · rw [Finset.mem_singleton.mp hq]
        exact subgroupCommutativityDegree_mem_relSubgroupCommutativityDegreeRange
    have hscard : s.card = 2 := by
      let _ : Fintype (relSubgroupCommutativityDegreeRange G) :=
        (relSubgroupCommutativityDegreeRange_finite (G := G)).fintype
      have hcard_eq : s.card = Nat.card (relSubgroupCommutativityDegreeRange G) := by
        rw [Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset]
      omega
    have hpcard : ({1, subgroupCommutativityDegree G} : Finset ℚ).card = 2 :=
      Finset.card_pair hsd_ne_one.symm
    have hfeq : s = {1, subgroupCommutativityDegree G} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    ext q
    simpa [s, Set.Finite.mem_toFinset] using congrArg (q ∈ ·) hfeq
  let S : Finset (Subgroup G) := Finset.univ.filter fun K ↦ relSubgroupCommutativityDegree K ≠ 1
  have hS_ne : S.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rwa [relSubgroupCommutativityDegree_top]⟩⟩
  obtain ⟨H, hHS, hHmin⟩ := S.exists_minimal hS_ne
  have hH_ne_one : relSubgroupCommutativityDegree H ≠ 1 := (Finset.mem_filter.mp hHS).2
  have hH_eq_sd : relSubgroupCommutativityDegree H = subgroupCommutativityDegree G := by
    have hmem : relSubgroupCommutativityDegree H ∈ ({1, subgroupCommutativityDegree G} : Set ℚ) :=
      hrange_eq ▸ relSubgroupCommutativityDegree_mem_range H
    rcases hmem with h1 | hsd
    · exact absurd h1 hH_ne_one
    · exact hsd
  have hlt_perm : ∀ K : Subgroup G, K < H → K.IsPermutable := by
    intro K hKH
    have hK1 : relSubgroupCommutativityDegree K = 1 := by
      by_contra hKne
      have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKne⟩
      exact not_le_of_gt hKH (hHmin hKS hKH.le)
    exact (relSubgroupCommutativityDegree_eq_one_iff K).mp hK1 K le_rfl
  have hH_not_perm : ¬ H.IsPermutable := by
    intro hHp
    refine hH_ne_one ((relSubgroupCommutativityDegree_eq_one_iff H).mpr fun K hKH ↦ ?_)
    rcases eq_or_lt_of_le hKH with rfl | hlt
    · exact hHp
    · exact hlt_perm K hlt
  have hH_not_normal : ¬ H.Normal := fun hN ↦
    hH_not_perm (Subgroup.isPermutable_iff_forall_arePermutable.mpr
      (Subgroup.ArePermutable.of_normal_left (H := H)))
  have hH_ne_bot : H ≠ ⊥ := fun hbot ↦
    hH_ne_one (hbot ▸ relSubgroupCommutativityDegree_bot)
  have hCH : Nat.card (Subgroup.normalSublattice G) + 1 ≤
      Nat.card (permutableSubgroupSet G H) :=
    natCard_normalSublattice_add_one_le_permutableSubgroupSet hH_not_normal
  have hNG_le : Nat.card (Subgroup.normalSublattice G) + 1 ≤ Nat.card (Subgroup G) :=
    natCard_normalSublattice_add_one_le_subgroup hH_not_normal
  let _ : Fintype (Set.Iic H) := Fintype.ofFinite (Set.Iic H)
  let botH : Set.Iic H := ⟨⊥, Set.mem_Iic.mpr bot_le⟩
  let topH : Set.Iic H := ⟨H, Set.mem_Iic.mpr le_rfl⟩
  have hLH_ge_two : 2 ≤ Nat.card (Subgroup H) := by
    rw [← natCard_Iic_eq_natCard_subgroup H, Nat.card_eq_fintype_card]
    have hsub : ({botH, topH} : Finset (Set.Iic H)) ⊆ Finset.univ := Finset.subset_univ _
    have hne : botH ≠ topH := fun h ↦ hH_ne_bot (congrArg Subtype.val h).symm
    calc 2 = ({botH, topH} : Finset (Set.Iic H)).card := (Finset.card_pair hne).symm
      _ ≤ Fintype.card (Set.Iic H) := Finset.card_le_card hsub
  have hsum :
      ((Nat.card (Subgroup H) : ℚ) - 1) * (Nat.card (Subgroup G) : ℚ) +
          ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1) ≤
        ∑ᶠ K : Set.Iic H, (Nat.card (permutableSubgroupSet G K.1) : ℚ) := by
    rw [finsum_eq_sum_of_fintype]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ topH)]
    have herase :
        ∑ K ∈ Finset.univ.erase topH, (Nat.card (permutableSubgroupSet G K.1) : ℚ) =
          ((Finset.univ.erase topH).card : ℚ) * (Nat.card (Subgroup G) : ℚ) := by
      rw [Finset.sum_congr rfl fun K hK ↦ ?_, Finset.sum_const, nsmul_eq_mul]
      have hne : K.1 ≠ H := fun heq ↦ (Finset.mem_erase.mp hK).1 (Subtype.ext heq)
      have hlt : K.1 < H := lt_of_le_of_ne K.2 hne
      rw [natCard_permutableSubgroupSet_eq_of_isPermutable (hlt_perm K.1 hlt)]
    have hcard_erase : ((Finset.univ.erase topH).card : ℚ) = (Nat.card (Subgroup H) : ℚ) - 1 := by
      have hpos : 1 ≤ Fintype.card (Set.Iic H) := by
        rw [← Nat.card_eq_fintype_card, natCard_Iic_eq_natCard_subgroup H]; omega
      rw [Finset.card_erase_of_mem (Finset.mem_univ topH), Finset.card_univ,
        Nat.cast_sub hpos, Nat.cast_one, ← Nat.card_eq_fintype_card,
        natCard_Iic_eq_natCard_subgroup H]
    rw [herase, hcard_erase]
    have hCH_q : (Nat.card (Subgroup.normalSublattice G) : ℚ) + 1 ≤
        (Nat.card (permutableSubgroupSet G H) : ℚ) := by exact_mod_cast hCH
    linarith
  rw [← hH_eq_sd, relSubgroupCommutativityDegree_eq_sum_natCard_permutableSubgroupSet]
  have hm_ge : (2 : ℚ) ≤ (Nat.card (Subgroup H) : ℚ) := by exact_mod_cast hLH_ge_two
  have hℓ_pos : (0 : ℚ) < (Nat.card (Subgroup G) : ℚ) := by
    have : 0 < Nat.card (Subgroup G) := Nat.card_pos; positivity
  have hn_le : (Nat.card (Subgroup.normalSublattice G) : ℚ) + 1 ≤ (Nat.card (Subgroup G) : ℚ) := by
    exact_mod_cast hNG_le
  have hden_pos : (0 : ℚ) < (Nat.card (Subgroup H) : ℚ) * (Nat.card (Subgroup G) : ℚ) := by
    positivity
  have hstep :
      (1 : ℚ) / 2 + ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1) /
          (2 * (Nat.card (Subgroup G) : ℚ)) ≤
        (((Nat.card (Subgroup H) : ℚ) - 1) * (Nat.card (Subgroup G) : ℚ) +
          ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1)) /
          ((Nat.card (Subgroup H) : ℚ) * (Nat.card (Subgroup G) : ℚ)) := by
    have hmul_pos : (0 : ℚ) < 2 * (Nat.card (Subgroup H) : ℚ) * (Nat.card (Subgroup G) : ℚ) := by
      positivity
    rw [← sub_nonneg]
    have hident :
        (((Nat.card (Subgroup H) : ℚ) - 1) * (Nat.card (Subgroup G) : ℚ) +
            ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1)) /
            ((Nat.card (Subgroup H) : ℚ) * (Nat.card (Subgroup G) : ℚ)) -
          ((1 : ℚ) / 2 + ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1) /
            (2 * (Nat.card (Subgroup G) : ℚ))) =
        ((Nat.card (Subgroup H) : ℚ) - 2) *
          ((Nat.card (Subgroup G) : ℚ) - ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1)) /
          (2 * (Nat.card (Subgroup H) : ℚ) * (Nat.card (Subgroup G) : ℚ)) := by
      field_simp [hℓ_pos.ne', (by linarith : (Nat.card (Subgroup H) : ℚ) ≠ 0)]
      ring
    rw [hident]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hmul_pos.le
  exact hstep.trans (div_le_div_of_nonneg_right hsum hden_pos.le)

/-- **Unconditional exclusion of range size `2`**: for any finite group $G$, if
$$sd(G) < \frac{1}{2} + \frac{|\mathcal{N}(G)| + 1}{2 |\mathcal{L}(G)|},$$
then $|\mathrm{Im}(sd(\cdot, G))| \ne 2$. -/
theorem natCard_relSubgroupCommutativityDegreeRange_ne_two_of_lt [Finite G]
    (hlt : subgroupCommutativityDegree G <
      (1 : ℚ) / 2 + ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1) /
        (2 * (Nat.card (Subgroup G) : ℚ))) :
    Nat.card (relSubgroupCommutativityDegreeRange G) ≠ 2 :=
  fun h2 ↦ not_le_of_gt hlt (le_subgroupCommutativityDegree_of_natCard_relRange_eq_two h2)

/-- **Lazorec–Tărnăuceanu criterion (non-quasihamiltonian form)**: for any finite
non-quasihamiltonian group $G$, if
$$sd(G) < \frac{1}{2} + \frac{|\mathcal{N}(G)| + 1}{2 |\mathcal{L}(G)|},$$
then $|\mathrm{Im}(sd(\cdot, G))| > 2$. -/
theorem two_lt_natCard_relSubgroupCommutativityDegreeRange_of_lt [Finite G]
    (hG : ¬ IsQuasihamiltonian G)
    (hlt : subgroupCommutativityDegree G <
      (1 : ℚ) / 2 + ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1) /
        (2 * (Nat.card (Subgroup G) : ℚ))) :
    2 < Nat.card (relSubgroupCommutativityDegreeRange G) := by
  have hge := two_le_natCard_relSubgroupCommutativityDegreeRange_of_not_isQuasihamiltonian hG
  have hne := natCard_relSubgroupCommutativityDegreeRange_ne_two_of_lt hlt
  omega

/-- **Lazorec–Tărnăuceanu criterion (sharp non-Dedekind form)**: for any finite non-Dedekind
group $G$, if
$$sd(G) < \frac{1}{2} + \frac{|\mathcal{N}(G)| + 1}{2 |\mathcal{L}(G)|},$$
then $|\mathrm{Im}(sd(\cdot, G))| > 2$. -/
theorem two_lt_natCard_relSubgroupCommutativityDegreeRange_of_not_isDedekind [Finite G]
    (hG : ¬ IsDedekind G)
    (hlt : subgroupCommutativityDegree G <
      (1 : ℚ) / 2 + ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1) /
        (2 * (Nat.card (Subgroup G) : ℚ))) :
    2 < Nat.card (relSubgroupCommutativityDegreeRange G) := by
  have hnotqh : ¬ IsQuasihamiltonian G := by
    intro hqh
    have hex : ∃ H : Subgroup G, ¬ H.Normal := by
      by_contra hall
      push Not at hall
      exact hG ⟨hall⟩
    obtain ⟨H, hHn⟩ := hex
    have hNG_le : (Nat.card (Subgroup.normalSublattice G) : ℚ) + 1 ≤
        (Nat.card (Subgroup G) : ℚ) := by
      exact_mod_cast natCard_normalSublattice_add_one_le_subgroup hHn
    have hℓ_pos : (0 : ℚ) < (Nat.card (Subgroup G) : ℚ) := by
      have : 0 < Nat.card (Subgroup G) := Nat.card_pos; positivity
    have hrhs_le_one :
        (1 : ℚ) / 2 + ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1) /
            (2 * (Nat.card (Subgroup G) : ℚ)) ≤ 1 := by
      have hdiv : ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1) /
          (2 * (Nat.card (Subgroup G) : ℚ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 2)]
        linarith
      linarith
    rw [subgroupCommutativityDegree_eq_one_iff.mpr hqh] at hlt
    exact not_le_of_gt hlt hrhs_le_one
  exact two_lt_natCard_relSubgroupCommutativityDegreeRange_of_lt hnotqh hlt

/-- Every finite Dedekind group satisfies the strict inequality
$sd(G) < \frac{1}{2} + \frac{|\mathcal{N}(G)| + 1}{2 |\mathcal{L}(G)|}$, showing that the
non-Dedekind (or non-quasihamiltonian) hypothesis is strictly necessary to conclude
$|\mathrm{Im}(sd(\cdot, G))| > 2$. -/
theorem subgroupCommutativityDegree_lt_criterion_of_isDedekind [Finite G] [IsDedekind G] :
    subgroupCommutativityDegree G <
      (1 : ℚ) / 2 + ((Nat.card (Subgroup.normalSublattice G) : ℚ) + 1) /
        (2 * (Nat.card (Subgroup G) : ℚ)) := by
  rw [subgroupCommutativityDegree_eq_one_of_isDedekind,
    natCard_normalSublattice_eq_subgroup_of_isDedekind]
  have hℓ_pos : (0 : ℚ) < (Nat.card (Subgroup G) : ℚ) := by
    have : 0 < Nat.card (Subgroup G) := Nat.card_pos; positivity
  have heq : (1 : ℚ) / 2 + ((Nat.card (Subgroup G) : ℚ) + 1) /
      (2 * (Nat.card (Subgroup G) : ℚ)) =
      1 + 1 / (2 * (Nat.card (Subgroup G) : ℚ)) := by
    field_simp [hℓ_pos.ne']
    ring
  rw [heq]
  have hpos : (0 : ℚ) < 1 / (2 * (Nat.card (Subgroup G) : ℚ)) := by positivity
  linarith

end TwoDegreeCriterion

/-! ### 4. Concrete Witnesses and Sharpness Counterexample -/

section Witnesses

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) has a single relative subgroup commutativity
degree (`1`). -/
theorem natCard_relSubgroupCommutativityDegreeRange_quaternionGroup_two :
    Nat.card (relSubgroupCommutativityDegreeRange (QuaternionGroup 2)) = 1 :=
  natCard_relSubgroupCommutativityDegreeRange_eq_one_iff.mpr
    isQuasihamiltonian_quaternionGroup_two

/-- The dihedral group $D_3$ (`DihedralGroup 3`, order `6`) has at least two distinct relative
subgroup commutativity degrees. -/
theorem two_le_natCard_relSubgroupCommutativityDegreeRange_dihedralGroup_three :
    2 ≤ Nat.card (relSubgroupCommutativityDegreeRange (DihedralGroup 3)) :=
  two_le_natCard_relSubgroupCommutativityDegreeRange_of_not_isQuasihamiltonian
    not_isQuasihamiltonian_dihedralGroup_three

/-- Concrete counterexample to the unguarded strict-inequality criterion on the nontrivial
Hamiltonian group `QuaternionGroup 2`: it satisfies
$sd(Q_8) < \frac{1}{2} + \frac{|\mathcal{N}(Q_8)| + 1}{2|\mathcal{L}(Q_8)|}$, yet
$|\mathrm{Im}(sd(\cdot, Q_8))| = 1$. -/
theorem quaternionGroup_two_lt_criterion_and_natCard_relRange_eq_one :
    subgroupCommutativityDegree (QuaternionGroup 2) <
        (1 : ℚ) / 2 + ((Nat.card (Subgroup.normalSublattice (QuaternionGroup 2)) : ℚ) + 1) /
          (2 * (Nat.card (Subgroup (QuaternionGroup 2)) : ℚ)) ∧
      Nat.card (relSubgroupCommutativityDegreeRange (QuaternionGroup 2)) = 1 :=
  ⟨subgroupCommutativityDegree_lt_criterion_of_isDedekind,
    natCard_relSubgroupCommutativityDegreeRange_quaternionGroup_two⟩

end Witnesses

end Group
