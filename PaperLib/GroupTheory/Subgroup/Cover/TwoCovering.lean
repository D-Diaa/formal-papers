module

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import PaperLib.GroupTheory.Subgroup.Cover.Defs
public import Mathlib.GroupTheory.Solvable

import PaperLib.GroupTheory.Finite.GeneratingGraph
import PaperLib.GroupTheory.Finite.Gaschutz.EulerianFunction

/-!
# 2-Coverings of Groups, 2-Covering Numbers, and the Gagola–Kirtland Conjecture

Foundational theory of $2$-coverings of groups (sets of proper subgroups whose union contains all
ordered pairs of elements), the $2$-covering number $\sigma_2(G) \in \mathbb{N} \cup \{\infty\}$,
existence criteria in terms of $2$-generation and group rank, maximal-subgroup (coatom) reduction
and forced membership of $2$-generated maximal subgroups, isomorphism invariance, and the
Gagola–Kirtland conjecture on finite solvable groups.

## Main definitions

- `PaperLib.Group.IsTwoSubgroupCover`, `PaperLib.Group.twoSubgroupCoveringNumber`,
  `PaperLib.Group.GagolaKirtlandConjecture`.

## Main results

- `PaperLib.Group.isTwoSubgroupCover_def`, `PaperLib.Group.isTwoSubgroupCover_iff`,
  `PaperLib.Group.IsTwoSubgroupCover.isSubgroupCover`,
  `PaperLib.Group.not_isTwoSubgroupCover_empty`,
  `PaperLib.Group.not_isTwoSubgroupCover_singleton`, `PaperLib.Group.not_isTwoSubgroupCover_pair`,
  `PaperLib.Group.three_le_encard_of_isTwoSubgroupCover`,
  `PaperLib.Group.three_le_ncard_of_isTwoSubgroupCover`.
- `PaperLib.Group.twoSubgroupCoveringNumber_def`,
  `PaperLib.Group.three_le_twoSubgroupCoveringNumber`,
  `PaperLib.Group.subgroupCoveringNumber_le_twoSubgroupCoveringNumber`,
  `PaperLib.Group.not_exists_isTwoSubgroupCover_iff_isDGenerated`,
  `PaperLib.Group.twoSubgroupCoveringNumber_eq_top_iff_not_exists_finite`,
  `PaperLib.Group.twoSubgroupCoveringNumber_eq_top_iff`,
  `PaperLib.Group.twoSubgroupCoveringNumber_eq_top_iff_isDGenerated`,
  `PaperLib.Group.twoSubgroupCoveringNumber_ne_top_iff_not_isDGenerated`,
  `PaperLib.Group.twoSubgroupCoveringNumber_eq_top_iff_rank_le_two`,
  `PaperLib.Group.twoSubgroupCoveringNumber_ne_top_iff_three_le_rank`.
- `PaperLib.Group.twoSubgroupCoveringNumber_le_ncard_of_isTwoSubgroupCover`,
  `PaperLib.Group.le_twoSubgroupCoveringNumber_of_forall_isCoatom_cover`,
  `PaperLib.Group.exists_isTwoSubgroupCover_isCoatom_ncard_le`,
  `PaperLib.Group.exists_isTwoSubgroupCover_isCoatom_ncard_eq`,
  `PaperLib.Group.mem_of_isTwoSubgroupCover_of_isCoatom_of_isDGenerated`,
  `PaperLib.Group.twoSubgroupCoveringNumber_le_natCard_isCoatom`,
  `PaperLib.Group.twoSubgroupCoveringNumber_eq_natCard_of_isCoatom_cover`,
  `PaperLib.MulEquiv.twoSubgroupCoveringNumber_eq`.
- `PaperLib.Group.gagolaKirtlandConjecture_def`,
  `PaperLib.Group.gagolaKirtlandConjecture_iff`,
  `PaperLib.Group.gagolaKirtlandConjecture_iff_isDGenerated`.
- `PaperLib.Group.twoSubgroupCoveringNumber_dihedralGroup_three`,
  `PaperLib.Group.twoSubgroupCoveringNumber_multiplicative_fin_three_zmod_two`.

## References

- M. J. Tomkinson, *Groups as the union of proper subgroups*, Math. Scand. 81 (1997), 191–198,
  doi:10.7146/math.scand.a-12873.
- E. Crestani and A. Lucchini, *Normal coverings of solvable groups*, Arch. Math. (Basel) 97
  (2011), 297–303, doi:10.1007/s00013-011-0341-3.
- A. Lucchini, *2-covering numbers of some finite solvable groups*, arXiv:2601.23144 (2026),
  doi:10.48550/arxiv.2601.23144.
-/

public section

namespace PaperLib.Group

open _root_.Group (IsDGenerated isDGenerated_two_of_closure_pair
  isDGenerated_iff_exists_fin_range isDGenerated_iff_rank_le)

section TwoCoverDefs

variable {G : Type*} [Group G]

/-- A set `𝒞` of subgroups of `G` is a *2-covering* if every `H ∈ 𝒞` is a proper subgroup
(`H < ⊤`) and every pair `(a, b)` of elements of `G` belongs to some `H ∈ 𝒞`. -/
@[expose] def IsTwoSubgroupCover (𝒞 : Set (Subgroup G)) : Prop :=
  (∀ H ∈ 𝒞, H < ⊤) ∧ ∀ a b : G, ∃ H ∈ 𝒞, a ∈ H ∧ b ∈ H

theorem isTwoSubgroupCover_def (𝒞 : Set (Subgroup G)) :
    IsTwoSubgroupCover 𝒞 = ((∀ H ∈ 𝒞, H < ⊤) ∧ ∀ a b : G, ∃ H ∈ 𝒞, a ∈ H ∧ b ∈ H) := rfl

@[grind =]
theorem isTwoSubgroupCover_iff {𝒞 : Set (Subgroup G)} :
    IsTwoSubgroupCover 𝒞 ↔ (∀ H ∈ 𝒞, H < ⊤) ∧ ∀ a b : G, ∃ H ∈ 𝒞, a ∈ H ∧ b ∈ H := Iff.rfl

/-- Every $2$-covering of `G` is in particular a proper subgroup cover of `G`. -/
theorem IsTwoSubgroupCover.isSubgroupCover {𝒞 : Set (Subgroup G)}
    (h𝒞 : IsTwoSubgroupCover 𝒞) : IsSubgroupCover 𝒞 :=
  ⟨h𝒞.1, fun g ↦ let ⟨H, hH, hg, _⟩ := h𝒞.2 g g; ⟨H, hH, hg⟩⟩

/-- The empty collection of subgroups is never a $2$-covering. -/
theorem not_isTwoSubgroupCover_empty : ¬ IsTwoSubgroupCover (∅ : Set (Subgroup G)) :=
  fun h ↦ not_isSubgroupCover_empty h.isSubgroupCover

/-- A singleton `{H}` is never a $2$-covering of `G`. -/
theorem not_isTwoSubgroupCover_singleton (H : Subgroup G) :
    ¬ IsTwoSubgroupCover ({H} : Set (Subgroup G)) :=
  fun h ↦ not_isSubgroupCover_singleton H h.isSubgroupCover

/-- No pair `{H, K}` of subgroups is a $2$-covering of `G`. -/
theorem not_isTwoSubgroupCover_pair (H K : Subgroup G) :
    ¬ IsTwoSubgroupCover ({H, K} : Set (Subgroup G)) :=
  fun h ↦ not_isSubgroupCover_pair H K h.isSubgroupCover

/-- Every $2$-covering of `G` has extended cardinality at least `3`. -/
theorem three_le_encard_of_isTwoSubgroupCover {𝒞 : Set (Subgroup G)}
    (h𝒞 : IsTwoSubgroupCover 𝒞) : 3 ≤ 𝒞.encard :=
  three_le_encard_of_isSubgroupCover h𝒞.isSubgroupCover

/-- Every finite $2$-covering of `G` has cardinality at least `3`. -/
theorem three_le_ncard_of_isTwoSubgroupCover {𝒞 : Set (Subgroup G)}
    (h𝒞 : IsTwoSubgroupCover 𝒞) (hfin : 𝒞.Finite) : 3 ≤ 𝒞.ncard :=
  PaperLib.Group.three_le_ncard_of_isSubgroupCover h𝒞.isSubgroupCover hfin

variable (G) in
/-- The *$2$-covering number* $\sigma_2(G) \in \mathbb{N} \cup \{\infty\}$ is the minimum extended
cardinality of a $2$-covering of `G` (or `⊤` if none is finite). -/
@[expose] noncomputable def twoSubgroupCoveringNumber : ℕ∞ :=
  ⨅ (𝒞 : Set (Subgroup G)) (_ : IsTwoSubgroupCover 𝒞), 𝒞.encard

variable (G) in
theorem twoSubgroupCoveringNumber_def :
    twoSubgroupCoveringNumber G =
      ⨅ (𝒞 : Set (Subgroup G)) (_ : IsTwoSubgroupCover 𝒞), 𝒞.encard := rfl

variable (G) in
/-- For every group `G`, `3 ≤ twoSubgroupCoveringNumber G`. -/
theorem three_le_twoSubgroupCoveringNumber : 3 ≤ twoSubgroupCoveringNumber G :=
  le_iInf₂ fun _ h𝒞 ↦ three_le_encard_of_isTwoSubgroupCover h𝒞

variable (G) in
/-- For every group `G`, $\sigma(G) \le \sigma_2(G)$. -/
theorem subgroupCoveringNumber_le_twoSubgroupCoveringNumber :
    subgroupCoveringNumber G ≤ twoSubgroupCoveringNumber G :=
  le_iInf₂ fun 𝒞 h𝒞 ↦ iInf₂_le 𝒞 h𝒞.isSubgroupCover

/-- A group `G` admits no $2$-covering at all if and only if `G` is $2$-generated. -/
theorem not_exists_isTwoSubgroupCover_iff_isDGenerated :
    (¬ ∃ 𝒞 : Set (Subgroup G), IsTwoSubgroupCover 𝒞) ↔ IsDGenerated G 2 := by
  refine ⟨fun hno ↦ ?_, fun h2 ⟨𝒞, hproper, hcov⟩ ↦ ?_⟩
  · by_contra hnot
    refine hno ⟨Set.range fun p : G × G ↦ Subgroup.closure {p.1, p.2}, ⟨?_, fun a b ↦
      ⟨_, ⟨(a, b), rfl⟩, Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)⟩⟩⟩
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine lt_top_iff_ne_top.mpr fun htop ↦ hnot (isDGenerated_two_of_closure_pair htop)
  · obtain ⟨s, hs⟩ := isDGenerated_iff_exists_fin_range.mp h2
    obtain ⟨H, hH, ha, hb⟩ := hcov (s 0) (s 1)
    have htop : Subgroup.closure (Set.range s) ≤ H := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ha
      · exact hb
    exact (hproper H hH).ne (top_unique (hs ▸ htop))

/-- A group `G` has `twoSubgroupCoveringNumber G = ⊤` iff `G` admits no finite $2$-covering. -/
theorem twoSubgroupCoveringNumber_eq_top_iff_not_exists_finite :
    twoSubgroupCoveringNumber G = ⊤ ↔
      ¬ ∃ 𝒞 : Set (Subgroup G), IsTwoSubgroupCover 𝒞 ∧ 𝒞.Finite := by
  rw [twoSubgroupCoveringNumber]
  simp only [iInf_eq_top, Set.encard_eq_top_iff, not_exists, not_and]
  rfl

private lemma finite_subgroup_of_finite [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective _ SetLike.coe_injective

/-- For a finite group `G`, `twoSubgroupCoveringNumber G = ⊤` iff `G` admits no $2$-covering. -/
@[grind =]
theorem twoSubgroupCoveringNumber_eq_top_iff [Finite G] :
    twoSubgroupCoveringNumber G = ⊤ ↔ ¬ ∃ 𝒞 : Set (Subgroup G), IsTwoSubgroupCover 𝒞 := by
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  rw [twoSubgroupCoveringNumber_eq_top_iff_not_exists_finite]
  simp [Set.toFinite]

/-- For a finite group `G`, `twoSubgroupCoveringNumber G = ⊤` iff `G` is $2$-generated. -/
theorem twoSubgroupCoveringNumber_eq_top_iff_isDGenerated [Finite G] :
    twoSubgroupCoveringNumber G = ⊤ ↔ IsDGenerated G 2 :=
  twoSubgroupCoveringNumber_eq_top_iff.trans not_exists_isTwoSubgroupCover_iff_isDGenerated

/-- For a finite group `G`, `twoSubgroupCoveringNumber G ≠ ⊤` iff `G` is not $2$-generated. -/
theorem twoSubgroupCoveringNumber_ne_top_iff_not_isDGenerated [Finite G] :
    twoSubgroupCoveringNumber G ≠ ⊤ ↔ ¬ IsDGenerated G 2 :=
  not_congr twoSubgroupCoveringNumber_eq_top_iff_isDGenerated

/-- For a finite group `G`, `twoSubgroupCoveringNumber G = ⊤` iff `_root_.Group.rank G ≤ 2`. -/
theorem twoSubgroupCoveringNumber_eq_top_iff_rank_le_two [Finite G] :
    twoSubgroupCoveringNumber G = ⊤ ↔ _root_.Group.rank G ≤ 2 :=
  twoSubgroupCoveringNumber_eq_top_iff_isDGenerated.trans isDGenerated_iff_rank_le

/-- For a finite group `G`, `twoSubgroupCoveringNumber G ≠ ⊤` iff `3 ≤ _root_.Group.rank G`. -/
theorem twoSubgroupCoveringNumber_ne_top_iff_three_le_rank [Finite G] :
    twoSubgroupCoveringNumber G ≠ ⊤ ↔ 3 ≤ _root_.Group.rank G :=
  (not_congr twoSubgroupCoveringNumber_eq_top_iff_rank_le_two).trans Nat.not_le

end TwoCoverDefs

section CoatomReduction

variable {G : Type*} [Group G]

/-- Any finite $2$-covering gives an upper bound `twoSubgroupCoveringNumber G ≤ 𝒞.ncard`. -/
theorem twoSubgroupCoveringNumber_le_ncard_of_isTwoSubgroupCover {𝒞 : Set (Subgroup G)}
    (h𝒞 : IsTwoSubgroupCover 𝒞) (hfin : 𝒞.Finite) :
    twoSubgroupCoveringNumber G ≤ 𝒞.ncard := by
  rw [twoSubgroupCoveringNumber]
  exact le_trans (iInf₂_le 𝒞 h𝒞) (by rw [← hfin.cast_ncard_eq])

/-- If `Subgroup G` is coatomic (in particular, for every finite or finitely generated group),
any finite $2$-covering can be replaced by a $2$-covering of maximal subgroups (`IsCoatom`) of
no larger cardinality. -/
theorem exists_isTwoSubgroupCover_isCoatom_ncard_le [IsCoatomic (Subgroup G)]
    {𝒞 : Set (Subgroup G)} (h𝒞 : IsTwoSubgroupCover 𝒞) (hfin : 𝒞.Finite) :
    ∃ ℳ : Set (Subgroup G),
      IsTwoSubgroupCover ℳ ∧ (∀ M ∈ ℳ, IsCoatom M) ∧ ℳ.Finite ∧ ℳ.ncard ≤ 𝒞.ncard := by
  classical
  have hM : ∀ H ∈ 𝒞, ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M := fun H hH ↦
    (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left (h𝒞.1 H hH).ne
  choose f hf using hM
  let g : {H : Subgroup G // H ∈ 𝒞} → Subgroup G := fun H ↦ f H.1 H.2
  let ℳ : Set (Subgroup G) := Set.range g
  have : Finite {H : Subgroup G // H ∈ 𝒞} := hfin.to_subtype
  have hℳfin : ℳ.Finite := Set.finite_range g
  refine ⟨ℳ, ⟨?_, fun a b ↦ ?_⟩, ?_, hℳfin, ?_⟩
  · rintro _ ⟨H, rfl⟩
    exact (hf H.1 H.2).1.lt_top
  · obtain ⟨H, hH, ha, hb⟩ := h𝒞.2 a b
    exact ⟨g ⟨H, hH⟩, ⟨⟨H, hH⟩, rfl⟩, (hf H hH).2 ha, (hf H hH).2 hb⟩
  · rintro _ ⟨H, rfl⟩
    exact (hf H.1 H.2).1
  · let : Fintype {H : Subgroup G // H ∈ 𝒞} := Fintype.ofFinite _
    have hℳ_eq : ℳ = ((Finset.univ.image g : Finset (Subgroup G)) : Set (Subgroup G)) := by
      ext M
      simp [ℳ]
    rw [hℳ_eq, Set.ncard_coe_finset]
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- For a finite non-$2$-generated group `G`, `twoSubgroupCoveringNumber G` is attained by a
$2$-covering consisting strictly of maximal subgroups (`IsCoatom`). -/
theorem exists_isTwoSubgroupCover_isCoatom_ncard_eq [Finite G] (hG : ¬ IsDGenerated G 2) :
    ∃ ℳ : Set (Subgroup G),
      IsTwoSubgroupCover ℳ ∧ (∀ M ∈ ℳ, IsCoatom M) ∧
        twoSubgroupCoveringNumber G = ℳ.ncard := by
  classical
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  have hne : ∃ 𝒞 : Set (Subgroup G), IsTwoSubgroupCover 𝒞 := by
    by_contra hno
    exact hG (not_exists_isTwoSubgroupCover_iff_isDGenerated.mp hno)
  let S : Set (Set (Subgroup G)) := {𝒞 : Set (Subgroup G) | IsTwoSubgroupCover 𝒞}
  have hSfin : S.Finite := Set.toFinite S
  have hSne : hSfin.toFinset.Nonempty := by
    obtain ⟨𝒞, h𝒞⟩ := hne
    exact ⟨𝒞, hSfin.mem_toFinset.mpr h𝒞⟩
  obtain ⟨𝒞₀, h𝒞₀_mem, h𝒞₀_min⟩ := Finset.exists_min_image hSfin.toFinset
    (fun 𝒞 : Set (Subgroup G) ↦ 𝒞.ncard) hSne
  have h𝒞₀ : IsTwoSubgroupCover 𝒞₀ := hSfin.mem_toFinset.mp h𝒞₀_mem
  have h𝒞₀fin : 𝒞₀.Finite := Set.toFinite 𝒞₀
  obtain ⟨ℳ, hℳcov, hℳcoat, hℳfin, hℳle⟩ :=
    exists_isTwoSubgroupCover_isCoatom_ncard_le h𝒞₀ h𝒞₀fin
  have hℳeq : ℳ.ncard = 𝒞₀.ncard :=
    le_antisymm hℳle (h𝒞₀_min ℳ (hSfin.mem_toFinset.mpr hℳcov))
  refine ⟨ℳ, hℳcov, hℳcoat,
    le_antisymm (twoSubgroupCoveringNumber_le_ncard_of_isTwoSubgroupCover hℳcov hℳfin) ?_⟩
  rw [hℳeq, twoSubgroupCoveringNumber_def]
  refine le_iInf₂ fun 𝒞 h𝒞 ↦ ?_
  have h𝒞fin : 𝒞.Finite := Set.toFinite 𝒞
  rw [← h𝒞fin.cast_ncard_eq]
  exact Nat.cast_le.mpr (h𝒞₀_min 𝒞 (hSfin.mem_toFinset.mpr h𝒞))

/-- Any $2$-generated maximal subgroup (`IsCoatom M` and `IsDGenerated M 2`) belongs to every
$2$-covering of `G`. -/
theorem mem_of_isTwoSubgroupCover_of_isCoatom_of_isDGenerated {M : Subgroup G}
    (hM : IsCoatom M) (hM2 : IsDGenerated M 2) {𝒞 : Set (Subgroup G)}
    (h𝒞 : IsTwoSubgroupCover 𝒞) : M ∈ 𝒞 := by
  obtain ⟨s, hs⟩ := isDGenerated_iff_exists_fin_range.mp hM2
  obtain ⟨K, hK𝒞, ha, hb⟩ := h𝒞.2 (s 0 : G) (s 1 : G)
  have hMleK : M ≤ K := by
    intro m hm
    have hm' : (⟨m, hm⟩ : M) ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top _
    have hmap : M.subtype ⟨m, hm⟩ ∈ (Subgroup.closure (Set.range s)).map M.subtype :=
      Subgroup.mem_map_of_mem M.subtype hm'
    rw [MonoidHom.map_closure] at hmap
    have hle : Subgroup.closure (M.subtype '' Set.range s) ≤ K := by
      rw [Subgroup.closure_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · exact ha
      · exact hb
    exact hle hmap
  exact (hM.le_iff.mp hMleK).elim (fun htop ↦ ((h𝒞.1 K hK𝒞).ne htop).elim) (· ▸ hK𝒞)

/-- Lower bound from maximal-subgroup $2$-coverings: if `G` is finite and every $2$-covering
consisting of coatoms has at least `n` elements, then `n ≤ twoSubgroupCoveringNumber G`. -/
theorem le_twoSubgroupCoveringNumber_of_forall_isCoatom_cover [Finite G]
    (hG : ¬ IsDGenerated G 2) {n : ℕ}
    (h : ∀ 𝒞 : Set (Subgroup G), IsTwoSubgroupCover 𝒞 → (∀ M ∈ 𝒞, IsCoatom M) → n ≤ 𝒞.ncard) :
    (n : ℕ∞) ≤ twoSubgroupCoveringNumber G := by
  obtain ⟨ℳ, hℳcov, hℳcoat, hℳeq⟩ := exists_isTwoSubgroupCover_isCoatom_ncard_eq hG
  rw [hℳeq]
  exact Nat.cast_le.mpr (h ℳ hℳcov hℳcoat)

/-- For a finite non-$2$-generated group `G`, $\sigma_2(G)$ is bounded above by the number of
maximal subgroups of `G`. -/
theorem twoSubgroupCoveringNumber_le_natCard_isCoatom [Finite G] (hG : ¬ IsDGenerated G 2) :
    twoSubgroupCoveringNumber G ≤ Nat.card {M : Subgroup G // IsCoatom M} := by
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  obtain ⟨ℳ, _, hℳcoat, hℳeq⟩ := exists_isTwoSubgroupCover_isCoatom_ncard_eq hG
  rw [hℳeq]
  have hsub : ℳ ⊆ {M : Subgroup G | IsCoatom M} := hℳcoat
  have hle : ℳ.ncard ≤ ({M : Subgroup G | IsCoatom M}).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  exact Nat.cast_le.mpr (hle.trans_eq (Nat.card_coe_set_eq {M : Subgroup G | IsCoatom M}).symm)

/-- Exact evaluation criterion: if `ℳ` is a $2$-covering of finite `G` and every coatom
$2$-covering contains `ℳ`, then $\sigma_2(G) = |\mathcal{M}|$. -/
theorem twoSubgroupCoveringNumber_eq_natCard_of_isCoatom_cover [Finite G]
    {ℳ : Set (Subgroup G)} (hℳcov : IsTwoSubgroupCover ℳ)
    (huniq : ∀ 𝒞 : Set (Subgroup G), IsTwoSubgroupCover 𝒞 → (∀ M ∈ 𝒞, IsCoatom M) → ℳ ⊆ 𝒞) :
    twoSubgroupCoveringNumber G = Nat.card ℳ := by
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  have hG : ¬ IsDGenerated G 2 := fun h2 ↦
    not_exists_isTwoSubgroupCover_iff_isDGenerated.mpr h2 ⟨ℳ, hℳcov⟩
  have hℳfin : ℳ.Finite := Set.toFinite ℳ
  rw [Nat.card_coe_set_eq ℳ]
  refine le_antisymm (twoSubgroupCoveringNumber_le_ncard_of_isTwoSubgroupCover hℳcov hℳfin) ?_
  exact le_twoSubgroupCoveringNumber_of_forall_isCoatom_cover hG fun 𝒞 h𝒞 h𝒞coat ↦
    Set.ncard_le_ncard (huniq 𝒞 h𝒞 h𝒞coat) (Set.toFinite 𝒞)

end CoatomReduction

end PaperLib.Group

namespace PaperLib.MulEquiv

section Transport

variable {G H : Type*} [Group G] [Group H]

private lemma map_isTwoSubgroupCover_iff (e : G ≃* H) {𝒞 : Set (Subgroup G)} :
    PaperLib.Group.IsTwoSubgroupCover ((Subgroup.map e.toMonoidHom) '' 𝒞) ↔
      PaperLib.Group.IsTwoSubgroupCover 𝒞 := by
  constructor
  · rintro ⟨hproper, hcov⟩
    refine ⟨fun K hK ↦ lt_top_iff_ne_top.mpr fun htop ↦ (hproper _ ⟨K, hK, rfl⟩).ne
      (htop ▸ Subgroup.map_top_of_surjective e.toMonoidHom e.surjective), fun a b ↦ ?_⟩
    obtain ⟨_, ⟨K, hK, rfl⟩, ⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩ := hcov (e a) (e b)
    exact ⟨K, hK, e.injective hxe ▸ hx, e.injective hye ▸ hy⟩
  · rintro ⟨hproper, hcov⟩
    refine ⟨?_, fun a b ↦ ?_⟩
    · rintro _ ⟨K, hK, rfl⟩
      refine lt_top_iff_ne_top.mpr fun htop ↦ (hproper K hK).ne (top_unique fun g _ ↦ ?_)
      obtain ⟨x, hx, hxe⟩ := (htop ▸ Subgroup.mem_top (e g) : e g ∈ K.map e.toMonoidHom)
      exact e.injective hxe ▸ hx
    · obtain ⟨K, hK, ha, hb⟩ := hcov (e.symm a) (e.symm b)
      exact ⟨K.map e.toMonoidHom, ⟨K, hK, rfl⟩,
        ⟨e.symm a, ha, e.apply_symm_apply a⟩, ⟨e.symm b, hb, e.apply_symm_apply b⟩⟩

private def subgroupEquiv (e : G ≃* H) : Subgroup G ≃ Subgroup H where
  toFun K := K.map e.toMonoidHom
  invFun L := L.map e.symm.toMonoidHom
  left_inv K := by ext; simp
  right_inv L := by ext; simp

private def subgroupSetEquiv (e : G ≃* H) : Set (Subgroup G) ≃ Set (Subgroup H) where
  toFun 𝒞 := (subgroupEquiv e) '' 𝒞
  invFun 𝒟 := (subgroupEquiv e).symm '' 𝒟
  left_inv 𝒞 := by ext K; simp [Equiv.image_symm_eq_preimage]
  right_inv 𝒟 := by ext L; simp [Equiv.image_symm_eq_preimage]

/-- Group isomorphisms preserve the $2$-covering number $\sigma_2(G)$. -/
theorem twoSubgroupCoveringNumber_eq (e : G ≃* H) :
    PaperLib.Group.twoSubgroupCoveringNumber G = PaperLib.Group.twoSubgroupCoveringNumber H := by
  rw [PaperLib.Group.twoSubgroupCoveringNumber_def, PaperLib.Group.twoSubgroupCoveringNumber_def]
  exact Equiv.iInf_congr (subgroupSetEquiv e) fun 𝒞 ↦
    iInf_congr_Prop (map_isTwoSubgroupCover_iff e) fun _ ↦
      (subgroupEquiv e).injective.encard_image 𝒞

end Transport

end PaperLib.MulEquiv

namespace PaperLib.Group

open _root_.Group (IsDGenerated isDGenerated_two_of_closure_pair
  isDGenerated_iff_exists_fin_range isDGenerated_iff_rank_le)

section Conjecture

universe u

/-- **Gagola–Kirtland conjecture**: every finite solvable group `G` with
`3 ≤ _root_.Group.rank G` satisfies $\sigma_2(G) = p^{2t} + p^t + 1$ for some prime $p \mid |G|$
and $t > 0$. -/
@[expose] def GagolaKirtlandConjecture : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [_root_.Group.IsSolvable G],
    3 ≤ _root_.Group.rank G →
      ∃ p t : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ 0 < t ∧
        twoSubgroupCoveringNumber G = ↑(p ^ (2 * t) + p ^ t + 1)

theorem gagolaKirtlandConjecture_def :
    GagolaKirtlandConjecture.{u} =
      ∀ (G : Type u) [Group G] [Finite G] [_root_.Group.IsSolvable G],
        3 ≤ _root_.Group.rank G →
          ∃ p t : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ 0 < t ∧
            twoSubgroupCoveringNumber G = ↑(p ^ (2 * t) + p ^ t + 1) := rfl

@[grind =]
theorem gagolaKirtlandConjecture_iff :
    GagolaKirtlandConjecture.{u} ↔
      ∀ (G : Type u) [Group G] [Finite G] [_root_.Group.IsSolvable G],
        3 ≤ _root_.Group.rank G →
          ∃ p t : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ 0 < t ∧
            twoSubgroupCoveringNumber G = ↑(p ^ (2 * t) + p ^ t + 1) := Iff.rfl

/-- Equivalent formulation of `PaperLib.Group.GagolaKirtlandConjecture` in terms of
`¬ IsDGenerated G 2`. -/
theorem gagolaKirtlandConjecture_iff_isDGenerated :
    GagolaKirtlandConjecture.{u} ↔
      ∀ (G : Type u) [Group G] [Finite G] [_root_.Group.IsSolvable G],
        ¬ IsDGenerated G 2 →
          ∃ p t : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ 0 < t ∧
            twoSubgroupCoveringNumber G = ↑(p ^ (2 * t) + p ^ t + 1) := by
  constructor <;> intro h G _ _ _ hG
  · have : _root_.Group.FG G := inferInstance
    exact h G (Nat.succ_le_of_lt (lt_of_not_ge (fun hle ↦ hG (isDGenerated_iff_rank_le.mpr hle))))
  · have : _root_.Group.FG G := inferInstance
    exact h G (fun h2 ↦ absurd (isDGenerated_iff_rank_le.mp h2) (Nat.not_le.mpr hG))

end Conjecture

section Witnesses

private lemma fin_three_zmod_two_pair_cov :
    ∀ a b : Fin 3 → ZMod 2, ∃ c : Fin 3 → ZMod 2,
      c ≠ 0 ∧ (∑ i : Fin 3, c i * a i = 0) ∧ (∑ i : Fin 3, c i * b i = 0) := by
  decide

private lemma fin_three_zmod_two_ker_span :
    ∀ c : Fin 3 → ZMod 2, c ≠ 0 →
      ∃ v₁ v₂ : Fin 3 → ZMod 2,
        (∑ i : Fin 3, c i * v₁ i = 0) ∧ (∑ i : Fin 3, c i * v₂ i = 0) ∧
        ∀ x : Fin 3 → ZMod 2, (∑ i : Fin 3, c i * x i = 0) →
          x = 0 ∨ x = v₁ ∨ x = v₂ ∨ x = v₁ + v₂ := by
  decide

private lemma fin_three_zmod_two_ker_inj :
    ∀ c₁ c₂ : Fin 3 → ZMod 2, c₁ ≠ 0 → c₂ ≠ 0 →
      (∀ x : Fin 3 → ZMod 2, (∑ i : Fin 3, c₁ i * x i = 0) ↔ (∑ i : Fin 3, c₂ i * x i = 0)) →
      c₁ = c₂ := by
  decide

private lemma card_fin_three_zmod_two_ne_zero :
    Nat.card {c : Fin 3 → ZMod 2 // c ≠ 0} = 7 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- Base witness: `DihedralGroup 3` ($D_6 \cong S_3$) is $2$-generated, hence
`twoSubgroupCoveringNumber (DihedralGroup 3) = ⊤`. -/
theorem twoSubgroupCoveringNumber_dihedralGroup_three :
    twoSubgroupCoveringNumber (DihedralGroup 3) = ⊤ := by
  refine twoSubgroupCoveringNumber_eq_top_iff_isDGenerated.mpr ?_
  refine isDGenerated_two_of_closure_pair (a := DihedralGroup.r 1) (b := DihedralGroup.sr 0) ?_
  rw [eq_top_iff]
  rintro (i | i) _
  · have hpow : (DihedralGroup.r (1 : ZMod 3)) ^ i.val = DihedralGroup.r i := by
      fin_cases i <;> decide
    rw [← hpow]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _
  · have hmul : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r i = DihedralGroup.sr i := by
      simp
    have hpow : (DihedralGroup.r (1 : ZMod 3)) ^ i.val = DihedralGroup.r i := by
      fin_cases i <;> decide
    rw [← hmul, ← hpow]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)

/-- Benchmark finite witness: the elementary abelian $2$-group
`Multiplicative (Fin 3 → ZMod 2)` has $2$-covering number $7 = 1 + 2 + 2^2$. -/
theorem twoSubgroupCoveringNumber_multiplicative_fin_three_zmod_two :
    twoSubgroupCoveringNumber (Multiplicative (Fin 3 → ZMod 2)) = 7 := by
  let G := Multiplicative (Fin 3 → ZMod 2)
  have : Finite G := Finite.of_equiv _ Multiplicative.ofAdd
  let kerFun (c : Fin 3 → ZMod 2) : Subgroup G :=
    { carrier := {x : G | ∑ i : Fin 3, c i * x.toAdd i = 0}
      mul_mem' := fun {a b} ha hb ↦ by
        change ∑ i : Fin 3, c i * (a.toAdd i + b.toAdd i) = 0
        simp only [mul_add, Finset.sum_add_distrib]
        rw [ha, hb, add_zero]
      one_mem' := by simp
      inv_mem' := fun {a} ha ↦ by
        change ∑ i : Fin 3, c i * (-a.toAdd i) = 0
        simp only [mul_neg, Finset.sum_neg_distrib]
        rw [ha, neg_zero] }
  let ℳ : Set (Subgroup G) := {kerFun c | c ≠ (0 : Fin 3 → ZMod 2)}
  have hker_coatom : ∀ c : Fin 3 → ZMod 2, c ≠ 0 → IsCoatom (kerFun c) := by
    intro c hc
    let φ : G →* Multiplicative (ZMod 2) :=
      { toFun := fun x ↦ Multiplicative.ofAdd (∑ i : Fin 3, c i * x.toAdd i)
        map_one' := by simp
        map_mul' := fun a b ↦ by
          apply Multiplicative.toAdd.injective
          rw [toAdd_ofAdd, toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] }
    have hker : φ.ker = kerFun c := by
      ext x
      rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd (∑ i : Fin 3, c i * x.toAdd i) = 1 ↔ _
      rw [ofAdd_eq_one]
      rfl
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, c i₀ = 1 := by
      by_contra hall
      push Not at hall
      apply hc
      ext i
      exact (hz2 (c i)).resolve_right (hall i)
    have hsurj : Function.Surjective φ := fun y ↦ by
      fin_cases y
      · exact ⟨1, map_one φ⟩
      · refine ⟨Multiplicative.ofAdd (Pi.single i₀ 1), ?_⟩
        apply Multiplicative.toAdd.injective
        change ∑ x : Fin 3, c x * (Pi.single i₀ (1 : ZMod 2) : Fin 3 → ZMod 2) x = 1
        simp [Pi.single_apply, hi₀]
    rw [← hker]
    refine Subgroup.isCoatom_comap_of_surjective hsurj ⟨bot_ne_top, fun K hK ↦ ?_⟩
    rw [eq_top_iff]
    intro y _
    fin_cases y
    · exact K.one_mem
    · by_contra hnot
      apply hK.ne
      symm
      rw [eq_bot_iff]
      intro z hz
      fin_cases z
      · exact Subgroup.mem_bot.mpr rfl
      · exact (hnot hz).elim
  have hℳcov : IsTwoSubgroupCover ℳ := by
    refine ⟨?_, fun a b ↦ ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact (hker_coatom c hc).lt_top
    · obtain ⟨c, hc, ha, hb⟩ := fin_three_zmod_two_pair_cov a.toAdd b.toAdd
      exact ⟨kerFun c, ⟨c, hc, rfl⟩, ha, hb⟩
  have hℳcoat : ∀ M ∈ ℳ, IsCoatom M := by
    rintro _ ⟨c, hc, rfl⟩
    exact hker_coatom c hc
  have hmem_two : ∀ M ∈ ℳ, IsDGenerated M 2 := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨v₁, v₂, hv₁, hv₂, hspan⟩ := fin_three_zmod_two_ker_span c hc
    let x₁ : kerFun c := ⟨Multiplicative.ofAdd v₁, hv₁⟩
    let x₂ : kerFun c := ⟨Multiplicative.ofAdd v₂, hv₂⟩
    refine isDGenerated_iff_exists_fin_range.mpr ⟨![x₁, x₂], eq_top_iff.mpr fun y _ ↦ ?_⟩
    have hx₁ : x₁ ∈ Subgroup.closure (Set.range ![x₁, x₂]) :=
      Subgroup.subset_closure ⟨0, rfl⟩
    have hx₂ : x₂ ∈ Subgroup.closure (Set.range ![x₁, x₂]) :=
      Subgroup.subset_closure ⟨1, rfl⟩
    rcases hspan y.1.toAdd y.2 with hy | hy | hy | hy
    · have hy1 : y = 1 := Subtype.ext (Multiplicative.toAdd.injective hy)
      exact hy1 ▸ Subgroup.one_mem _
    · have hy1 : y = x₁ := Subtype.ext (Multiplicative.toAdd.injective hy)
      exact hy1 ▸ hx₁
    · have hy2 : y = x₂ := Subtype.ext (Multiplicative.toAdd.injective hy)
      exact hy2 ▸ hx₂
    · have hy12 : y = x₁ * x₂ := Subtype.ext (Multiplicative.toAdd.injective hy)
      exact hy12 ▸ Subgroup.mul_mem _ hx₁ hx₂
  have huniq : ∀ 𝒞 : Set (Subgroup G), IsTwoSubgroupCover 𝒞 →
      (∀ M ∈ 𝒞, IsCoatom M) → ℳ ⊆ 𝒞 := fun 𝒞 h𝒞 _ M hM ↦
    mem_of_isTwoSubgroupCover_of_isCoatom_of_isDGenerated (hℳcoat M hM) (hmem_two M hM) h𝒞
  have hinj : ∀ c₁ c₂ : Fin 3 → ZMod 2, c₁ ≠ 0 → c₂ ≠ 0 →
      kerFun c₁ = kerFun c₂ → c₁ = c₂ := fun c₁ c₂ hc₁ hc₂ heq ↦
    fin_three_zmod_two_ker_inj c₁ c₂ hc₁ hc₂ fun x ↦ SetLike.ext_iff.mp heq (Multiplicative.ofAdd x)
  have hcardℳ : Nat.card ℳ = 7 := by
    classical
    let S := {c : Fin 3 → ZMod 2 // c ≠ 0}
    let e : S ≃ ℳ :=
      { toFun := fun c ↦ ⟨kerFun c.1, ⟨c.1, c.2, rfl⟩⟩
        invFun := fun M ↦ ⟨M.2.choose, M.2.choose_spec.1⟩
        left_inv := fun c ↦ by
          have hmem : kerFun c.1 ∈ ℳ := ⟨c.1, c.2, rfl⟩
          exact Subtype.ext (hinj hmem.choose c.1 hmem.choose_spec.1 c.2 hmem.choose_spec.2)
        right_inv := fun M ↦ Subtype.ext M.2.choose_spec.2 }
    rw [← Nat.card_congr e]
    exact card_fin_three_zmod_two_ne_zero
  rw [twoSubgroupCoveringNumber_eq_natCard_of_isCoatom_cover hℳcov huniq, hcardℳ]
  norm_num

end Witnesses

end PaperLib.Group
