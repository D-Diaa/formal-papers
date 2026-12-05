module

public import PaperLib.Combinatorics.BlockDesign.ResolvableTriple
public import Mathlib.Data.ZMod.Basic

/-!
# Set-Theoretic Group Divisible Designs of Types $2^u$ and $2^u m^1$

Set-theoretic group divisible designs (`BlockDesign.IsSetGDD`), $K$-GDDs (`BlockDesign.IsKSetGDD`),
uniform $k$-GDDs (`BlockDesign.IsUniformSetGDD`), group-type multisets (`BlockDesign.groupType`),
uniform exponential group types $2^u$ (`BlockDesign.HasGroupTypeTwoPow`), mixed exponential group
types $2^u m^1$ (`BlockDesign.HasGroupTypeTwoPowOne`), and admissible Ge–Ling $4$-GDD parameter
pairs (`BlockDesign.IsAdmissibleFourGDDParam`) without `[DecidableEq]` binders in `Prop`
definitions.

We establish bijection invariance along `X ≃ Y`, unconditional point-pencil, block-count, and
`3 ∣ u` divisibility laws for $4$-GDDs of type $2^u m^1$, congruence `m % 3 = 2`, upper bound
`m ≤ u - 1`, nonexistence of type $2^4$, lower bound `6 ≤ u` whenever `1 ≤ u` (with sharpness at
`u = 0`), an explicit `14`-block $4$-GDD of type $2^7 = 2^6 2^1$ on `ZMod 7 × ZMod 2`, and infinite
admissible parameter families for `m = 2` and `m = 17`.

## Main declarations

- `BlockDesign.IsSetGDD`, `BlockDesign.isSetGDD_iff_forall_pair`, `BlockDesign.IsKSetGDD`,
  `BlockDesign.IsUniformSetGDD`, `BlockDesign.isUniformSetGDD_iff_isKSetGDD_singleton`: GDDs.
- `BlockDesign.groupType`, `BlockDesign.HasGroupTypeTwoPow`, `BlockDesign.HasGroupTypeTwoPowOne`,
  `BlockDesign.hasGroupTypeTwoPowOne_two_iff`, `BlockDesign.IsAdmissibleFourGDDParam`: group types.
- `BlockDesign.IsUniformSetGDD.three_mul_card_filter_mem`,
  `BlockDesign.IsUniformSetGDD.three_dvd_of_hasGroupTypeTwoPowOne`,
  `BlockDesign.IsUniformSetGDD.six_mul_card_blocks_of_hasGroupTypeTwoPowOne`,
  `BlockDesign.IsUniformSetGDD.mod_three_eq_two_of_hasGroupTypeTwoPowOne`,
  `BlockDesign.IsUniformSetGDD.le_sub_one_of_hasGroupTypeTwoPowOne`,
  `BlockDesign.not_exists_isUniformSetGDD_four_two_pow_four`,
  `BlockDesign.IsUniformSetGDD.six_le_of_hasGroupTypeTwoPowOne`: necessary conditions.
- `BlockDesign.gddTwoPowSevenGroups`, `BlockDesign.gddTwoPowSevenBlocks`,
  `BlockDesign.isUniformSetGDD_gddTwoPowSeven`, `BlockDesign.isAdmissibleFourGDDParam_two_of_odd`,
  `BlockDesign.isAdmissibleFourGDDParam_seventeen_of_even`: $2^7$ realization and families.
-/

@[expose] public section

open Finset

namespace BlockDesign

/-! ### Section 1: Set-Theoretic GDDs, Group Types $2^u$ and $2^u m^1$, and Bijection Invariance -/

section DefsAndMap

variable {X Y : Type*}

/-- A pair `(groups, blocks)` of finite subset families on `X` is a *set-theoretic group divisible
design* (`BlockDesign.IsSetGDD`) if `groups` is a parallel class on `X`, every block meets every
group in at most one point, and every `2`-subset transverse to `groups` lies in a unique block. -/
def IsSetGDD (groups blocks : Finset (Finset X)) : Prop :=
  IsParallelClass groups ∧
    (∀ A ∈ blocks, ∀ G ∈ groups, (by classical exact #(A ∩ G)) ≤ 1) ∧
    ∀ S : Finset X, #S = 2 → (∀ G ∈ groups, ¬ S ⊆ G) →
      (by classical exact #(blocks.filter (S ⊆ ·))) = 1

lemma isSetGDD_def (groups blocks : Finset (Finset X)) :
    IsSetGDD groups blocks ↔ IsParallelClass groups ∧
      (∀ A ∈ blocks, ∀ G ∈ groups, (by classical exact #(A ∩ G)) ≤ 1) ∧
      ∀ S : Finset X, #S = 2 → (∀ G ∈ groups, ¬ S ⊆ G) →
        (by classical exact #(blocks.filter (S ⊆ ·))) = 1 := Iff.rfl

@[simp, grind =] lemma isSetGDD_iff [DecidableEq X] {groups blocks : Finset (Finset X)} :
    IsSetGDD groups blocks ↔ IsParallelClass groups ∧ (∀ A ∈ blocks, ∀ G ∈ groups, #(A ∩ G) ≤ 1) ∧
      ∀ S : Finset X, #S = 2 → (∀ G ∈ groups, ¬ S ⊆ G) → #(blocks.filter (S ⊆ ·)) = 1 := by
  rw [isSetGDD_def]; congr!

/-- Pairwise point characterization of `BlockDesign.IsSetGDD` over distinct points `x ≠ y`. -/
theorem isSetGDD_iff_forall_pair [DecidableEq X] {groups blocks : Finset (Finset X)} :
    IsSetGDD groups blocks ↔ IsParallelClass groups ∧ (∀ A ∈ blocks, ∀ G ∈ groups, #(A ∩ G) ≤ 1) ∧
      ∀ x y : X, x ≠ y → (∀ G ∈ groups, ¬ (x ∈ G ∧ y ∈ G)) →
        #(blocks.filter (fun A ↦ x ∈ A ∧ y ∈ A)) = 1 := by
  rw [isSetGDD_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x y hxy hG ↦ ?_, fun h S hS hG ↦ ?_⟩
  · have hsub : blocks.filter (fun A ↦ x ∈ A ∧ y ∈ A) = blocks.filter ({x, y} ⊆ ·) := by
      ext A; simp [insert_subset_iff]
    rw [hsub]; exact h {x, y} (card_pair hxy) fun G hGm hs ↦
      hG G hGm ⟨hs (mem_insert_self x {y}), hs (mem_insert_of_mem (mem_singleton_self y))⟩
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS
    have hsub : blocks.filter ({x, y} ⊆ ·) = blocks.filter (fun A ↦ x ∈ A ∧ y ∈ A) := by
      ext A; simp [insert_subset_iff]
    rw [hsub]; exact h x y hxy fun G hGm hxyG ↦
      hG G hGm (insert_subset hxyG.1 (singleton_subset_iff.mpr hxyG.2))

/-- A set-theoretic GDD `(groups, blocks)` is a *$K$-GDD* (`BlockDesign.IsKSetGDD`) if `#A ∈ K`
for every block `A ∈ blocks`. -/
def IsKSetGDD (K : Set ℕ) (groups blocks : Finset (Finset X)) : Prop :=
  IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A ∈ K

lemma isKSetGDD_def (K : Set ℕ) (groups blocks : Finset (Finset X)) :
    IsKSetGDD K groups blocks ↔ IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A ∈ K := Iff.rfl

@[simp, grind =] lemma isKSetGDD_iff {K : Set ℕ} {groups blocks : Finset (Finset X)} :
    IsKSetGDD K groups blocks ↔ IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A ∈ K := Iff.rfl

/-- A set-theoretic GDD `(groups, blocks)` is a *uniform $k$-GDD* (`BlockDesign.IsUniformSetGDD`)
if `#A = k` for every block `A ∈ blocks`. -/
def IsUniformSetGDD (k : ℕ) (groups blocks : Finset (Finset X)) : Prop :=
  IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A = k

lemma isUniformSetGDD_def (k : ℕ) (groups blocks : Finset (Finset X)) :
    IsUniformSetGDD k groups blocks ↔ IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A = k := Iff.rfl

@[simp, grind =] lemma isUniformSetGDD_iff {k : ℕ} {groups blocks : Finset (Finset X)} :
    IsUniformSetGDD k groups blocks ↔ IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A = k := Iff.rfl

/-- A uniform $k$-GDD is equivalently a `{k}`-GDD (`BlockDesign.IsKSetGDD {k}`). -/
theorem isUniformSetGDD_iff_isKSetGDD_singleton {k : ℕ} {groups blocks : Finset (Finset X)} :
    IsUniformSetGDD k groups blocks ↔ IsKSetGDD {k} groups blocks := by simp

/-- The *group-type multiset* (`BlockDesign.groupType`) of `groups : Finset (Finset X)`. -/
def groupType (groups : Finset (Finset X)) : Multiset ℕ := groups.val.map Finset.card

lemma groupType_def (groups : Finset (Finset X)) : groupType groups = groups.val.map Finset.card :=
  rfl

@[simp, grind =] lemma card_groupType (groups : Finset (Finset X)) :
    (groupType groups).card = #groups := by simp [groupType]

@[simp, grind =] lemma sum_groupType (groups : Finset (Finset X)) :
    (groupType groups).sum = ∑ G ∈ groups, #G := rfl

/-- When `groups` is a parallel class on `X`, `(groupType groups).sum = Fintype.card X`. -/
theorem IsParallelClass.sum_groupType_eq_card [Fintype X] {groups : Finset (Finset X)}
    (h : IsParallelClass groups) : (groupType groups).sum = Fintype.card X :=
  (sum_groupType groups).trans h.sum_card_eq

/-- A group family `groups` has *uniform exponential type $2^u$* (`BlockDesign.HasGroupTypeTwoPow`)
if `#groups = u` and every `G ∈ groups` has `#G = 2`. -/
def HasGroupTypeTwoPow (u : ℕ) (groups : Finset (Finset X)) : Prop :=
  #groups = u ∧ ∀ G ∈ groups, #G = 2

lemma hasGroupTypeTwoPow_def (u : ℕ) (groups : Finset (Finset X)) :
    HasGroupTypeTwoPow u groups ↔ #groups = u ∧ ∀ G ∈ groups, #G = 2 := Iff.rfl

@[simp, grind =] lemma hasGroupTypeTwoPow_iff {u : ℕ} {groups : Finset (Finset X)} :
    HasGroupTypeTwoPow u groups ↔ #groups = u ∧ ∀ G ∈ groups, #G = 2 := Iff.rfl

/-- `BlockDesign.HasGroupTypeTwoPow u groups` holds iff `groupType groups = Multiset.replicate u 2`.
-/
theorem hasGroupTypeTwoPow_iff_groupType_eq {u : ℕ} {groups : Finset (Finset X)} :
    HasGroupTypeTwoPow u groups ↔ groupType groups = Multiset.replicate u 2 := by
  rw [hasGroupTypeTwoPow_def, Multiset.eq_replicate, card_groupType]
  refine and_congr_right fun _ ↦ ⟨fun h n hn ↦ ?_, fun h G hG ↦
    h #G (Multiset.mem_map_of_mem Finset.card (mem_val.mpr hG))⟩
  rcases Multiset.mem_map.mp hn with ⟨G, hG, rfl⟩; exact h G (mem_val.mp hG)

/-- If `groups` is a parallel class on `X` of type $2^u$, then `Fintype.card X = 2 * u`. -/
theorem IsParallelClass.card_eq_of_hasGroupTypeTwoPow [Fintype X] {u : ℕ}
    {groups : Finset (Finset X)} (hp : IsParallelClass groups) (ht : HasGroupTypeTwoPow u groups) :
    Fintype.card X = 2 * u := (hp.card_ground_eq_mul ht.2).trans (ht.1 ▸ rfl)

/-- A group family `groups` has *mixed exponential type $2^u m^1$*
(`BlockDesign.HasGroupTypeTwoPowOne`) if there exists `G₀ ∈ groups` with `#G₀ = m` such that
`groups.erase G₀` has uniform exponential type $2^u$. -/
def HasGroupTypeTwoPowOne (u m : ℕ) (groups : Finset (Finset X)) : Prop :=
  ∃ G₀ ∈ groups, #G₀ = m ∧ @HasGroupTypeTwoPow X u (by classical exact groups.erase G₀)

lemma hasGroupTypeTwoPowOne_def (u m : ℕ) (groups : Finset (Finset X)) :
    HasGroupTypeTwoPowOne u m groups ↔
      ∃ G₀ ∈ groups, #G₀ = m ∧ @HasGroupTypeTwoPow X u (by classical exact groups.erase G₀) :=
  Iff.rfl

@[simp, grind =] lemma hasGroupTypeTwoPowOne_iff [DecidableEq X] {u m : ℕ}
    {groups : Finset (Finset X)} : HasGroupTypeTwoPowOne u m groups ↔
      ∃ G₀ ∈ groups, #G₀ = m ∧ HasGroupTypeTwoPow u (groups.erase G₀) := by
  rw [hasGroupTypeTwoPowOne_def]; congr!

/-- `BlockDesign.HasGroupTypeTwoPowOne u m groups` holds iff
`groupType groups = m ::ₘ Multiset.replicate u 2`. -/
theorem hasGroupTypeTwoPowOne_iff_groupType_eq {u m : ℕ} {groups : Finset (Finset X)} :
    HasGroupTypeTwoPowOne u m groups ↔ groupType groups = m ::ₘ Multiset.replicate u 2 := by
  classical
  rw [hasGroupTypeTwoPowOne_iff]; refine ⟨fun ⟨G₀, hG₀, hm, hu⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [← hm, groupType_def, ← Multiset.cons_erase (mem_val.mpr hG₀), ← erase_val,
      Multiset.map_cons, ← groupType_def, hasGroupTypeTwoPow_iff_groupType_eq.mp hu]
  · rcases Multiset.mem_map.mp (h ▸ Multiset.mem_cons_self m _) with ⟨G₀, hG₀v, rfl⟩
    refine ⟨G₀, mem_val.mp hG₀v, rfl, hasGroupTypeTwoPow_iff_groupType_eq.mpr ?_⟩
    rw [groupType_def, ← Multiset.cons_erase hG₀v, ← erase_val, Multiset.map_cons,
      ← groupType_def] at h
    exact (Multiset.cons_inj_right _).mp h

/-- Exponential type $2^u 2^1$ is equivalent to uniform exponential type $2^{u + 1}$. -/
@[simp, grind =] theorem hasGroupTypeTwoPowOne_two_iff {u : ℕ} {groups : Finset (Finset X)} :
    HasGroupTypeTwoPowOne u 2 groups ↔ HasGroupTypeTwoPow (u + 1) groups := by
  rw [hasGroupTypeTwoPowOne_iff_groupType_eq, hasGroupTypeTwoPow_iff_groupType_eq,
    Multiset.replicate_succ]

/-- If `groups` is a parallel class on `X` of type $2^u m^1$, then `Fintype.card X = 2 * u + m`. -/
theorem IsParallelClass.card_eq_of_hasGroupTypeTwoPowOne [Fintype X] {u m : ℕ}
    {groups : Finset (Finset X)} (hp : IsParallelClass groups)
    (ht : HasGroupTypeTwoPowOne u m groups) : Fintype.card X = 2 * u + m := by
  rw [← hp.sum_groupType_eq_card, hasGroupTypeTwoPowOne_iff_groupType_eq.mp ht, Multiset.sum_cons,
    Multiset.sum_replicate, smul_eq_mul]; omega

/-- If `groups` is a parallel class of type $2^u m^1$, then `1 ≤ m`. -/
theorem IsParallelClass.one_le_of_hasGroupTypeTwoPowOne {u m : ℕ} {groups : Finset (Finset X)}
    (hp : IsParallelClass groups) (ht : HasGroupTypeTwoPowOne u m groups) : 1 ≤ m := by
  obtain ⟨G₀, hG₀, rfl, -⟩ := ht; exact card_pos.mpr (hp.1 G₀ hG₀)

/-- Any ground type admitting a parallel class of finite subsets is finite. -/
theorem IsParallelClass.nonempty_fintype {P : Finset (Finset X)} (hP : IsParallelClass P) :
    Nonempty (Fintype X) := by
  classical exact ⟨⟨P.biUnion id, fun x ↦ mem_biUnion.mpr (hP.2.2 x)⟩⟩

/-- Admissible Ge–Ling parameter pairs `(u, m)` for $4$-GDDs of exponential type $2^u m^1$. -/
def IsAdmissibleFourGDDParam (u m : ℕ) : Prop :=
  6 ≤ u ∧ u % 3 = 0 ∧ m % 3 = 2 ∧ 2 ≤ m ∧ m ≤ u - 1 ∧
    (u, m) ≠ (6, 5) ∧ (u, m) ≠ (21, 17) ∧ (u, m) ≠ (33, 23) ∧
    (u, m) ≠ (33, 29) ∧ (u, m) ≠ (39, 35) ∧ (u, m) ≠ (57, 44)

lemma isAdmissibleFourGDDParam_def (u m : ℕ) :
    IsAdmissibleFourGDDParam u m ↔ 6 ≤ u ∧ u % 3 = 0 ∧ m % 3 = 2 ∧ 2 ≤ m ∧ m ≤ u - 1 ∧
      (u, m) ≠ (6, 5) ∧ (u, m) ≠ (21, 17) ∧ (u, m) ≠ (33, 23) ∧
      (u, m) ≠ (33, 29) ∧ (u, m) ≠ (39, 35) ∧ (u, m) ≠ (57, 44) := Iff.rfl

@[simp, grind =] lemma isAdmissibleFourGDDParam_iff {u m : ℕ} :
    IsAdmissibleFourGDDParam u m ↔ 6 ≤ u ∧ u % 3 = 0 ∧ m % 3 = 2 ∧ 2 ≤ m ∧ m ≤ u - 1 ∧
      (u, m) ≠ (6, 5) ∧ (u, m) ≠ (21, 17) ∧ (u, m) ≠ (33, 23) ∧
      (u, m) ≠ (33, 29) ∧ (u, m) ≠ (39, 35) ∧ (u, m) ≠ (57, 44) := Iff.rfl

private lemma map_finsetCongr_symm_map' (e : X ≃ Y) (P : Finset (Finset X)) :
    (P.map e.finsetCongr.toEmbedding).map e.symm.finsetCongr.toEmbedding = P := by
  ext B; simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  refine ⟨?_, fun hB ↦ ⟨B.map e.toEmbedding, ⟨B, hB, rfl⟩, e.finsetCongr.symm_apply_apply B⟩⟩
  rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
  simpa only [← Equiv.finsetCongr_apply, ← Equiv.finsetCongr_symm,
    e.finsetCongr.symm_apply_apply] using hB₀

/-- Transporting a set-theoretic GDD along `e : X ≃ Y` yields a set-theoretic GDD on `Y`. -/
theorem IsSetGDD.map (e : X ≃ Y) {groups blocks : Finset (Finset X)} (h : IsSetGDD groups blocks) :
    IsSetGDD (groups.map e.finsetCongr.toEmbedding) (blocks.map e.finsetCongr.toEmbedding) := by
  classical
  rw [isSetGDD_iff] at h ⊢
  refine ⟨h.1.map e, fun _ hA _ hG ↦ ?_, fun S hS hG ↦ ?_⟩
  · rcases mem_map.mp hA with ⟨A₀, hA₀, rfl⟩; rcases mem_map.mp hG with ⟨G₀, hG₀, rfl⟩
    change #(A₀.map e.toEmbedding ∩ G₀.map e.toEmbedding) ≤ 1
    rw [← map_inter, card_map]; exact h.2.1 A₀ hA₀ G₀ hG₀
  · have hG₀ (G₀ : Finset X) (hG₀ : G₀ ∈ groups) : ¬ e.symm.finsetCongr S ⊆ G₀ := fun hsub ↦
      hG (e.finsetCongr G₀) (mem_map_of_mem e.finsetCongr.toEmbedding hG₀) fun y hy ↦ by
        simpa using mem_map_of_mem e.toEmbedding (hsub (mem_map.mpr ⟨y, hy, rfl⟩))
    have hbij : #(blocks.map e.finsetCongr.toEmbedding |>.filter (S ⊆ ·)) =
        #(blocks.filter (e.symm.finsetCongr S ⊆ ·)) := by
      rw [filter_map, card_map]; congr 1; ext A; rw [mem_filter, mem_filter]
      simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
      refine and_congr_right fun _ ↦ ⟨fun hs x hx ↦ ?_, fun hs y hy ↦ ?_⟩
      · rcases mem_map.mp hx with ⟨y, hy, rfl⟩; rcases mem_map.mp (hs hy) with ⟨z, hz, rfl⟩
        simpa using hz
      · simpa using mem_map_of_mem e.toEmbedding (hs (mem_map_of_mem e.symm.toEmbedding hy))
    rw [hbij]; exact h.2.2 _ (by simpa using hS) hG₀

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsSetGDD`. -/
@[simp, grind =] theorem isSetGDD_map_iff (e : X ≃ Y) {groups blocks : Finset (Finset X)} :
    IsSetGDD (groups.map e.finsetCongr.toEmbedding) (blocks.map e.finsetCongr.toEmbedding) ↔
      IsSetGDD groups blocks :=
  ⟨fun h ↦ by simpa [map_finsetCongr_symm_map'] using h.map e.symm, fun h ↦ h.map e⟩

/-- Transporting a $K$-GDD along `e : X ≃ Y` yields a $K$-GDD on `Y`. -/
theorem IsKSetGDD.map (e : X ≃ Y) {K : Set ℕ} {groups blocks : Finset (Finset X)}
    (h : IsKSetGDD K groups blocks) :
    IsKSetGDD K (groups.map e.finsetCongr.toEmbedding) (blocks.map e.finsetCongr.toEmbedding) :=
  ⟨h.1.map e, fun _ hA ↦ by rcases mem_map.mp hA with ⟨A₀, hA₀, rfl⟩; simpa using h.2 A₀ hA₀⟩

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsKSetGDD`. -/
@[grind =] theorem isKSetGDD_map_iff (e : X ≃ Y) {K : Set ℕ} {groups blocks : Finset (Finset X)} :
    IsKSetGDD K (groups.map e.finsetCongr.toEmbedding) (blocks.map e.finsetCongr.toEmbedding) ↔
      IsKSetGDD K groups blocks :=
  ⟨fun h ↦ by simpa [map_finsetCongr_symm_map'] using h.map e.symm, fun h ↦ h.map e⟩

/-- Transporting a uniform $k$-GDD along `e : X ≃ Y` yields a uniform $k$-GDD on `Y`. -/
theorem IsUniformSetGDD.map (e : X ≃ Y) {k : ℕ} {groups blocks : Finset (Finset X)}
    (h : IsUniformSetGDD k groups blocks) :
    IsUniformSetGDD k (groups.map e.finsetCongr.toEmbedding)
      (blocks.map e.finsetCongr.toEmbedding) :=
  ⟨h.1.map e, fun _ hA ↦ by rcases mem_map.mp hA with ⟨A₀, hA₀, rfl⟩; simpa using h.2 A₀ hA₀⟩

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.IsUniformSetGDD`. -/
@[grind =] theorem isUniformSetGDD_map_iff (e : X ≃ Y) {k : ℕ}
    {groups blocks : Finset (Finset X)} :
    IsUniformSetGDD k (groups.map e.finsetCongr.toEmbedding)
      (blocks.map e.finsetCongr.toEmbedding) ↔ IsUniformSetGDD k groups blocks :=
  ⟨fun h ↦ by simpa [map_finsetCongr_symm_map'] using h.map e.symm, fun h ↦ h.map e⟩

/-- Transport along `e : X ≃ Y` preserves `BlockDesign.groupType`. -/
@[simp, grind =] theorem groupType_map (e : X ≃ Y) (groups : Finset (Finset X)) :
    groupType (groups.map e.finsetCongr.toEmbedding) = groupType groups := by
  rw [groupType_def, groupType_def, map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ ↦ by simp

/-- Transporting a group family of type $2^u$ along `e : X ≃ Y` preserves type $2^u$. -/
theorem HasGroupTypeTwoPow.map (e : X ≃ Y) {u : ℕ} {groups : Finset (Finset X)}
    (h : HasGroupTypeTwoPow u groups) :
    HasGroupTypeTwoPow u (groups.map e.finsetCongr.toEmbedding) := by
  rwa [hasGroupTypeTwoPow_iff_groupType_eq, groupType_map, ← hasGroupTypeTwoPow_iff_groupType_eq]

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.HasGroupTypeTwoPow`. -/
@[grind =] theorem hasGroupTypeTwoPow_map_iff (e : X ≃ Y) {u : ℕ} {groups : Finset (Finset X)} :
    HasGroupTypeTwoPow u (groups.map e.finsetCongr.toEmbedding) ↔ HasGroupTypeTwoPow u groups := by
  rw [hasGroupTypeTwoPow_iff_groupType_eq, groupType_map, ← hasGroupTypeTwoPow_iff_groupType_eq]

/-- Transporting a group family of type $2^u m^1$ along `e : X ≃ Y` preserves type $2^u m^1$. -/
theorem HasGroupTypeTwoPowOne.map (e : X ≃ Y) {u m : ℕ} {groups : Finset (Finset X)}
    (h : HasGroupTypeTwoPowOne u m groups) :
    HasGroupTypeTwoPowOne u m (groups.map e.finsetCongr.toEmbedding) := by
  rwa [hasGroupTypeTwoPowOne_iff_groupType_eq, groupType_map,
    ← hasGroupTypeTwoPowOne_iff_groupType_eq]

/-- Transport along `e : X ≃ Y` preserves and reflects `BlockDesign.HasGroupTypeTwoPowOne`. -/
@[simp, grind =] theorem hasGroupTypeTwoPowOne_map_iff (e : X ≃ Y) {u m : ℕ}
    {groups : Finset (Finset X)} :
    HasGroupTypeTwoPowOne u m (groups.map e.finsetCongr.toEmbedding) ↔
      HasGroupTypeTwoPowOne u m groups := by
  rw [hasGroupTypeTwoPowOne_iff_groupType_eq, groupType_map,
    ← hasGroupTypeTwoPowOne_iff_groupType_eq]

end DefsAndMap

/-! ### Section 2: Necessary Conditions and Sharpness at `u = 0` -/

section NecessaryConditions

variable {X : Type*} {u m : ℕ} {groups blocks : Finset (Finset X)}

/-- Point-pencil identity for a uniform $4$-GDD: for `G ∈ groups` and `x ∈ G`,
`3 * #{A ∈ blocks | x ∈ A} = Fintype.card X - #G`. -/
theorem IsUniformSetGDD.three_mul_card_filter_mem [Fintype X] [DecidableEq X]
    (h : IsUniformSetGDD 4 groups blocks) {G : Finset X} (hG : G ∈ groups) {x : X} (hx : x ∈ G) :
    3 * #{A ∈ blocks | x ∈ A} = Fintype.card X - #G := by
  have hgdd := isSetGDD_iff.mp h.1
  let P := blocks.filter (x ∈ ·); let U := (univ : Finset X) \ G
  have hA_cnt (A : Finset X) (hA : A ∈ P) : ∑ y ∈ U, (if y ∈ A then 1 else 0) = 3 := by
    obtain ⟨hAb, hxA⟩ := mem_filter.mp hA
    have hAG : A ∩ G = {x} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxA, hx⟩))
      (by simpa using hgdd.2.1 A hAb G hG)).symm
    have hfeq : U.filter (· ∈ A) = A.erase x := by
      ext y; simp only [U, mem_filter, mem_sdiff, mem_univ, true_and, mem_erase]
      exact ⟨fun ⟨hyG, hyA⟩ ↦ ⟨fun hyx ↦ hyG (hyx ▸ hx), hyA⟩,
        fun ⟨hyx, hyA⟩ ↦ ⟨fun hyG ↦ hyx (mem_singleton.mp (hAG ▸ mem_inter.mpr ⟨hyA, hyG⟩)), hyA⟩⟩
    rw [← card_filter, hfeq, card_erase_of_mem hxA, h.2 A hAb]
  have hy_cnt (y : X) (hy : y ∈ U) : ∑ A ∈ P, (if y ∈ A then 1 else 0) = 1 := by
    have hyG : y ∉ G := (mem_sdiff.mp hy).2
    have hfeq : P.filter (y ∈ ·) = blocks.filter ({x, y} ⊆ ·) := by
      ext A; simp [P, insert_subset_iff, and_assoc]
    rw [← card_filter, hfeq]
    refine hgdd.2.2 {x, y} (card_pair fun hxy ↦ hyG (hxy ▸ hx)) fun G' hG' hsub ↦ hyG ?_
    rw [hgdd.1.eq_of_mem hG hG' hx (hsub (mem_insert_self x {y}))]
    exact hsub (mem_insert_of_mem (mem_singleton_self y))
  have hlhs : ∑ A ∈ P, ∑ y ∈ U, (if y ∈ A then 1 else 0) = 3 * #P := by
    rw [sum_const_nat hA_cnt, Nat.mul_comm]
  have hrhs : ∑ y ∈ U, ∑ A ∈ P, (if y ∈ A then 1 else 0) = Fintype.card X - #G := by
    rw [sum_const_nat hy_cnt, mul_one, card_sdiff_of_subset (subset_univ G), card_univ]
  exact hlhs.symm.trans (sum_comm.trans hrhs)

/-- For `x ∈ G₀` in the distinguished `m`-element group of a $4$-GDD of type $2^u m^1$,
`3 * #{A ∈ blocks | x ∈ A} = 2 * u`. -/
theorem IsUniformSetGDD.three_mul_card_filter_mem_eq_two_mul [DecidableEq X]
    (h : IsUniformSetGDD 4 groups blocks) {G₀ : Finset X} (hG₀ : G₀ ∈ groups) (hm : #G₀ = m)
    (hu : HasGroupTypeTwoPow u (groups.erase G₀)) {x : X} (hx : x ∈ G₀) :
    3 * #{A ∈ blocks | x ∈ A} = 2 * u := by
  obtain ⟨_⟩ := h.1.1.nonempty_fintype
  have ht : HasGroupTypeTwoPowOne u m groups := hasGroupTypeTwoPowOne_iff.mpr ⟨G₀, hG₀, hm, hu⟩
  rw [h.three_mul_card_filter_mem hG₀ hx, h.1.1.card_eq_of_hasGroupTypeTwoPowOne ht, hm]; omega

/-- For `G₁ ∈ groups.erase G₀` and `x ∈ G₁` in a $4$-GDD of type $2^u m^1$,
`3 * #{A ∈ blocks | x ∈ A} = 2 * u + m - 2`. -/
theorem IsUniformSetGDD.three_mul_card_filter_mem_eq_sub_two [DecidableEq X]
    (h : IsUniformSetGDD 4 groups blocks) {G₀ G₁ : Finset X} (hG₀ : G₀ ∈ groups) (hm : #G₀ = m)
    (hu : HasGroupTypeTwoPow u (groups.erase G₀)) (hG₁ : G₁ ∈ groups.erase G₀) {x : X}
    (hx : x ∈ G₁) : 3 * #{A ∈ blocks | x ∈ A} = 2 * u + m - 2 := by
  obtain ⟨_⟩ := h.1.1.nonempty_fintype
  have ht : HasGroupTypeTwoPowOne u m groups := hasGroupTypeTwoPowOne_iff.mpr ⟨G₀, hG₀, hm, hu⟩
  rw [h.three_mul_card_filter_mem (mem_of_mem_erase hG₁) hx,
    h.1.1.card_eq_of_hasGroupTypeTwoPowOne ht, hu.2 G₁ hG₁]

/-- Unconditional group-count divisibility `3 ∣ u` for any uniform $4$-GDD of type $2^u m^1$. -/
theorem IsUniformSetGDD.three_dvd_of_hasGroupTypeTwoPowOne (h : IsUniformSetGDD 4 groups blocks)
    (ht : HasGroupTypeTwoPowOne u m groups) : 3 ∣ u := by
  classical
  obtain ⟨G₀, hG₀, hm, hu⟩ := hasGroupTypeTwoPowOne_iff.mp ht
  obtain ⟨x, hx⟩ := h.1.1.1 G₀ hG₀
  have hp := h.three_mul_card_filter_mem_eq_two_mul hG₀ hm hu hx; omega

/-- Unconditional block-count identity `6 * #blocks = 2 * u * (u - 1) + 2 * u * m`. -/
theorem IsUniformSetGDD.six_mul_card_blocks_of_hasGroupTypeTwoPowOne
    (h : IsUniformSetGDD 4 groups blocks) (ht : HasGroupTypeTwoPowOne u m groups) :
    6 * #blocks = 2 * u * (u - 1) + 2 * u * m := by
  classical
  obtain ⟨_⟩ := h.1.1.nonempty_fintype
  obtain ⟨G₀, hG₀, hm, htwo⟩ := hasGroupTypeTwoPowOne_iff.mp ht
  have hbi : groups.biUnion id = (univ : Finset X) := by
    ext x; simp only [mem_biUnion, id_eq, mem_univ, iff_true]; exact h.1.1.2.2 x
  have hsum_pts : ∑ x : X, #{A ∈ blocks | x ∈ A} = 4 * #blocks := by
    have h1 : ∑ x : X, #{A ∈ blocks | x ∈ A} = ∑ A ∈ blocks, #A := by
      simp_rw [card_filter]; rw [sum_comm]
      exact sum_congr rfl fun A _ ↦ by rw [← card_filter, filter_univ_mem]
    rw [h1, sum_const_nat h.2, Nat.mul_comm]
  have h12 : 12 * #blocks = ∑ G ∈ groups, ∑ x ∈ G, 3 * #{A ∈ blocks | x ∈ A} := by
    calc 12 * #blocks = 3 * ∑ x : X, #{A ∈ blocks | x ∈ A} := by rw [hsum_pts]; ring
      _ = ∑ G ∈ groups, ∑ x ∈ G, 3 * #{A ∈ blocks | x ∈ A} := by
        rw [mul_sum, ← hbi, sum_biUnion h.1.1.2.1]; rfl
  rw [← insert_erase hG₀, sum_insert (notMem_erase G₀ groups)] at h12
  have hG₀_sum : ∑ x ∈ G₀, 3 * #{A ∈ blocks | x ∈ A} = m * (2 * u) := by
    rw [sum_const_nat fun x hx ↦ h.three_mul_card_filter_mem_eq_two_mul hG₀ hm htwo hx, hm]
  have hrem_sum : ∑ G ∈ groups.erase G₀, ∑ x ∈ G, 3 * #{A ∈ blocks | x ∈ A} =
      u * (2 * (2 * u + m - 2)) := by
    have hG1 (G : Finset X) (hG : G ∈ groups.erase G₀) :
        ∑ x ∈ G, 3 * #{A ∈ blocks | x ∈ A} = 2 * (2 * u + m - 2) := by
      rw [sum_const_nat fun x hx ↦ h.three_mul_card_filter_mem_eq_sub_two hG₀ hm htwo hG hx,
        htwo.2 G hG]
    rw [sum_const_nat hG1, htwo.1]
  rw [hG₀_sum, hrem_sum] at h12
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [mul_zero, zero_mul, add_zero] at h12; omega
  · obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    have hsub1 : 2 * (u' + 1) + m - 2 = 2 * u' + m := by omega
    have hsub2 : u' + 1 - 1 = u' := by omega
    rw [hsub1] at h12; rw [hsub2]
    have hring : m * (2 * (u' + 1)) + (u' + 1) * (2 * (2 * u' + m)) =
        2 * (2 * (u' + 1) * u' + 2 * (u' + 1) * m) := by ring
    rw [hring] at h12; omega

/-- Unconditional block-count identity `3 * #blocks = u * (u - 1 + m)`. -/
theorem IsUniformSetGDD.three_mul_card_blocks_of_hasGroupTypeTwoPowOne
    (h : IsUniformSetGDD 4 groups blocks) (ht : HasGroupTypeTwoPowOne u m groups) :
    3 * #blocks = u * (u - 1 + m) := by
  have h6 := h.six_mul_card_blocks_of_hasGroupTypeTwoPowOne ht
  have hring : 2 * u * (u - 1) + 2 * u * m = 2 * (u * (u - 1 + m)) := by ring
  rw [hring] at h6; omega

/-- Congruence condition `m % 3 = 2` for any uniform $4$-GDD of type $2^u m^1$ with `1 ≤ u`. -/
theorem IsUniformSetGDD.mod_three_eq_two_of_hasGroupTypeTwoPowOne
    (h : IsUniformSetGDD 4 groups blocks) (ht : HasGroupTypeTwoPowOne u m groups) (hu : 1 ≤ u) :
    m % 3 = 2 := by
  classical
  obtain ⟨G₀, hG₀, hm, htwo⟩ := hasGroupTypeTwoPowOne_iff.mp ht
  obtain ⟨G₁, hG₁⟩ := card_pos.mp (by rw [htwo.1]; omega : 0 < #(groups.erase G₀))
  obtain ⟨x, hx⟩ := h.1.1.1 G₁ (mem_of_mem_erase hG₁)
  have hp := h.three_mul_card_filter_mem_eq_sub_two hG₀ hm htwo hG₁ hx
  have hdvd := h.three_dvd_of_hasGroupTypeTwoPowOne ht; omega

/-- Lower bound `2 ≤ m` for any uniform $4$-GDD of type $2^u m^1$ with `1 ≤ u`. -/
theorem IsUniformSetGDD.two_le_of_hasGroupTypeTwoPowOne (h : IsUniformSetGDD 4 groups blocks)
    (ht : HasGroupTypeTwoPowOne u m groups) (hu : 1 ≤ u) : 2 ≤ m := by
  have hmod := h.mod_three_eq_two_of_hasGroupTypeTwoPowOne ht hu; omega

/-- Exact count `3 * #{A ∈ blocks | (A ∩ G₀).Nonempty} = 2 * u * m` of blocks meeting `G₀`. -/
theorem IsUniformSetGDD.three_mul_card_filter_inter_nonempty [DecidableEq X]
    (h : IsUniformSetGDD 4 groups blocks) {G₀ : Finset X} (hG₀ : G₀ ∈ groups) (hm : #G₀ = m)
    (hu : HasGroupTypeTwoPow u (groups.erase G₀)) :
    3 * #{A ∈ blocks | (A ∩ G₀).Nonempty} = 2 * u * m := by
  have hgdd := isSetGDD_iff.mp h.1
  have hsum_inter : #{A ∈ blocks | (A ∩ G₀).Nonempty} = ∑ A ∈ blocks, #(A ∩ G₀) := by
    rw [card_filter]; refine sum_congr rfl fun A hA ↦ ?_
    have hle := hgdd.2.1 A hA G₀ hG₀
    split_ifs with hne
    · have hpos := card_pos.mpr hne; omega
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
  have hswap : ∑ A ∈ blocks, #(A ∩ G₀) = ∑ x ∈ G₀, #{A ∈ blocks | x ∈ A} := by
    have hA (A : Finset X) (_ : A ∈ blocks) :
        #(A ∩ G₀) = ∑ x ∈ G₀, (if x ∈ A then 1 else 0) := by
      rw [← card_filter, inter_comm, filter_mem_eq_inter]
    rw [sum_congr rfl hA, sum_comm]
    exact sum_congr rfl fun x _ ↦ (card_filter (x ∈ ·) blocks).symm
  rw [hsum_inter, hswap, mul_sum,
    sum_const_nat fun x hx ↦ h.three_mul_card_filter_mem_eq_two_mul hG₀ hm hu hx, hm, Nat.mul_comm]

/-- Upper bound `m ≤ u - 1` for any uniform $4$-GDD of type $2^u m^1$ with `1 ≤ u`. -/
theorem IsUniformSetGDD.le_sub_one_of_hasGroupTypeTwoPowOne (h : IsUniformSetGDD 4 groups blocks)
    (ht : HasGroupTypeTwoPowOne u m groups) (hu : 1 ≤ u) : m ≤ u - 1 := by
  classical
  obtain ⟨G₀, hG₀, hm, htwo⟩ := hasGroupTypeTwoPowOne_iff.mp ht
  have hmeet := h.three_mul_card_filter_inter_nonempty hG₀ hm htwo
  have htot := h.six_mul_card_blocks_of_hasGroupTypeTwoPowOne ht
  have hle : #{A ∈ blocks | (A ∩ G₀).Nonempty} ≤ #blocks := card_filter_le _ _
  exact Nat.le_of_mul_le_mul_left (c := 2 * u) (by linarith) (by omega)

/-- Nonexistence of a uniform $4$-GDD of exponential type $2^4$ (equivalently $2^3 2^1$). -/
theorem not_exists_isUniformSetGDD_four_two_pow_four :
    ¬ ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPow 4 groups := by
  classical
  rintro ⟨groups, blocks, h, ht4⟩
  obtain ⟨_⟩ := h.1.1.nonempty_fintype
  have hgdd := isSetGDD_iff.mp h.1
  have h6 := h.six_mul_card_blocks_of_hasGroupTypeTwoPowOne (hasGroupTypeTwoPowOne_two_iff.mpr ht4)
  have hb4 : #blocks = 4 := by omega
  obtain ⟨A₀, hA₀⟩ := card_pos.mp (by omega : 0 < #blocks)
  have hcardX : Fintype.card X = 8 := h.1.1.card_eq_of_hasGroupTypeTwoPow ht4
  have hx_er (x : X) (hx : x ∈ A₀) : #{B ∈ blocks.erase A₀ | x ∈ B} = 1 := by
    obtain ⟨G, hG, hxG⟩ := h.1.1.2.2 x
    have hp := h.three_mul_card_filter_mem hG hxG
    rw [hcardX, ht4.2 G hG] at hp
    have hfeq : (blocks.erase A₀).filter (x ∈ ·) = (blocks.filter (x ∈ ·)).erase A₀ := by
      ext B; simp [mem_erase, and_assoc]
    rw [hfeq, card_erase_of_mem (mem_filter.mpr ⟨hA₀, hx⟩)]; omega
  have hB_le (B : Finset X) (hB : B ∈ blocks.erase A₀) : #(B ∩ A₀) ≤ 1 := by
    by_contra! hgt
    obtain ⟨hBA₀, hB_mem⟩ := mem_erase.mp hB
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hgt
    obtain ⟨hxB, hxA₀⟩ := mem_inter.mp hx; obtain ⟨hyB, hyA₀⟩ := mem_inter.mp hy
    have hnotG (G : Finset X) (hG : G ∈ groups) : ¬ ({x, y} : Finset X) ⊆ G := fun hsub ↦ by
      have h2 : 2 ≤ #(A₀ ∩ G) := by
        simpa [card_pair hxy] using card_le_card
          (subset_inter (insert_subset hxA₀ (singleton_subset_iff.mpr hyA₀)) hsub)
      have h1 := hgdd.2.1 A₀ hA₀ G hG; omega
    have huniq := hgdd.2.2 {x, y} (card_pair hxy) hnotG
    have hpair_sub : ({B, A₀} : Finset (Finset X)) ⊆ blocks.filter ({x, y} ⊆ ·) := fun C hC ↦ by
      rcases mem_insert.mp hC with rfl | hCA₀
      · exact mem_filter.mpr ⟨hB_mem, insert_subset hxB (singleton_subset_iff.mpr hyB)⟩
      · rw [mem_singleton.mp hCA₀]
        exact mem_filter.mpr ⟨hA₀, insert_subset hxA₀ (singleton_subset_iff.mpr hyA₀)⟩
    have h2 : 2 ≤ #(blocks.filter ({x, y} ⊆ ·)) := by
      simpa [card_pair hBA₀] using card_le_card hpair_sub
    omega
  have hlhs : ∑ x ∈ A₀, #{B ∈ blocks.erase A₀ | x ∈ B} = 4 := by
    rw [sum_const_nat hx_er, h.2 A₀ hA₀, mul_one]
  have hswap : ∑ x ∈ A₀, #{B ∈ blocks.erase A₀ | x ∈ B} = ∑ B ∈ blocks.erase A₀, #(B ∩ A₀) := by
    simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun B _ ↦ by rw [← card_filter, inter_comm, filter_mem_eq_inter]
  have hrhs : ∑ B ∈ blocks.erase A₀, #(B ∩ A₀) ≤ 3 :=
    (sum_le_sum hB_le).trans (by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hA₀, hb4])
  omega

/-- Minimum group-count bound `6 ≤ u` for any uniform $4$-GDD of type $2^u m^1$ with `1 ≤ u`. -/
theorem IsUniformSetGDD.six_le_of_hasGroupTypeTwoPowOne (h : IsUniformSetGDD 4 groups blocks)
    (ht : HasGroupTypeTwoPowOne u m groups) (hu : 1 ≤ u) : 6 ≤ u := by
  have hdvd := h.three_dvd_of_hasGroupTypeTwoPowOne ht
  have hm2 := h.two_le_of_hasGroupTypeTwoPowOne ht hu
  have hmle := h.le_sub_one_of_hasGroupTypeTwoPowOne ht hu
  by_contra! hlt
  have hu3 : u = 3 := by omega
  have hm_eq : m = 2 := by omega
  subst hu3 hm_eq
  exact not_exists_isUniformSetGDD_four_two_pow_four
    ⟨groups, blocks, h, hasGroupTypeTwoPowOne_two_iff.mp ht⟩

/-- Sharpness at `u = 0`: for `1 ≤ m` and `Fintype.card X = m`, `({univ}, ∅)` is a $4$-GDD of type
$2^0 m^1$. -/
theorem exists_isUniformSetGDD_four_zero_one [Fintype X] (hm : 1 ≤ m) (hX : Fintype.card X = m) :
    ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPowOne 0 m groups := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  exact ⟨{univ}, ∅, ⟨isSetGDD_iff.mpr ⟨isParallelClass_singleton_univ, by simp,
    fun S _ hG ↦ False.elim (hG univ (mem_singleton_self _) (subset_univ S))⟩, by simp⟩,
    hasGroupTypeTwoPowOne_iff.mpr ⟨univ, mem_singleton_self _, by simpa using hX, by simp⟩⟩

/-- Empty realization at `u = 0`: when `Fintype.card X = 0`, `(∅, ∅)` is a $4$-GDD of type $2^0$. -/
theorem exists_isUniformSetGDD_four_two_pow_zero [Fintype X] (hX : Fintype.card X = 0) :
    ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPow 0 groups := by
  classical
  have : IsEmpty X := Fintype.card_eq_zero_iff.mp hX
  refine ⟨∅, ∅, ⟨isSetGDD_iff.mpr ⟨isParallelClass_empty_of_isEmpty, by simp, fun S hS _ ↦ ?_⟩,
    by simp⟩, by simp⟩
  have hle : #S ≤ Fintype.card X := card_le_univ S; omega

end NecessaryConditions

/-! ### Section 3: Explicit $2^7 = 2^6 2^1$ Realization and Admissible Parameter Families -/

section RealizationAndFamilies

/-- The `7` size-`2` vertical fiber groups `{(i, 0), (i, 1)}` (`i : ZMod 7`) on `ZMod 7 × ZMod 2`.
-/
def gddTwoPowSevenGroups : Finset (Finset (ZMod 7 × ZMod 2)) :=
  univ.image fun i : ZMod 7 ↦ {(i, 0), (i, 1)}

lemma gddTwoPowSevenGroups_def :
    gddTwoPowSevenGroups = univ.image fun i : ZMod 7 ↦ {(i, 0), (i, 1)} := rfl

@[simp, grind =] lemma card_gddTwoPowSevenGroups : #gddTwoPowSevenGroups = 7 := by decide

private def gddBlockA (s : ZMod 7) : Finset (ZMod 7 × ZMod 2) :=
  {(s + 1, 0), (s + 2, 0), (s + 4, 0), (s, 1)}

private def gddBlockB (s : ZMod 7) : Finset (ZMod 7 × ZMod 2) :=
  {(s, 0), (s + 1, 1), (s + 2, 1), (s + 4, 1)}

/-- The `14` size-`4` difference-set blocks on `ZMod 7 × ZMod 2` generated by `{1, 2, 4} ⊆ ZMod 7`.
-/
def gddTwoPowSevenBlocks : Finset (Finset (ZMod 7 × ZMod 2)) :=
  (univ.image fun s : ZMod 7 ↦ {(s + 1, 0), (s + 2, 0), (s + 4, 0), (s, 1)}) ∪
    univ.image fun s : ZMod 7 ↦ {(s, 0), (s + 1, 1), (s + 2, 1), (s + 4, 1)}

lemma gddTwoPowSevenBlocks_def :
    gddTwoPowSevenBlocks =
      (univ.image fun s : ZMod 7 ↦ {(s + 1, 0), (s + 2, 0), (s + 4, 0), (s, 1)}) ∪
        univ.image fun s : ZMod 7 ↦ {(s, 0), (s + 1, 1), (s + 2, 1), (s + 4, 1)} := rfl

/-- `BlockDesign.gddTwoPowSevenGroups` has uniform exponential type $2^7$. -/
theorem hasGroupTypeTwoPow_gddTwoPowSeven : HasGroupTypeTwoPow 7 gddTwoPowSevenGroups := by
  refine ⟨card_gddTwoPowSevenGroups, fun G hG ↦ ?_⟩
  rcases mem_image.mp hG with ⟨i, -, rfl⟩; revert i; decide

/-- `BlockDesign.gddTwoPowSevenGroups` has mixed exponential type $2^6 2^1$. -/
theorem hasGroupTypeTwoPowOne_gddTwoPowSeven : HasGroupTypeTwoPowOne 6 2 gddTwoPowSevenGroups :=
  hasGroupTypeTwoPowOne_two_iff.mpr hasGroupTypeTwoPow_gddTwoPowSeven

private def predA (s : ZMod 7) (p : ZMod 7 × ZMod 2) : Bool :=
  p == (s + 1, 0) || p == (s + 2, 0) || p == (s + 4, 0) || p == (s, 1)

private def predB (s : ZMod 7) (p : ZMod 7 × ZMod 2) : Bool :=
  p == (s, 0) || p == (s + 1, 1) || p == (s + 2, 1) || p == (s + 4, 1)

private lemma mem_gddBlockA_iff (s : ZMod 7) (p : ZMod 7 × ZMod 2) :
    p ∈ gddBlockA s ↔ predA s p = true := by
  simp only [gddBlockA, predA, mem_insert, mem_singleton, Bool.or_eq_true, beq_iff_eq]; tauto

private lemma mem_gddBlockB_iff (s : ZMod 7) (p : ZMod 7 × ZMod 2) :
    p ∈ gddBlockB s ↔ predB s p = true := by
  simp only [gddBlockB, predB, mem_insert, mem_singleton, Bool.or_eq_true, beq_iff_eq]; tauto

private lemma gddBlockA_inj : Function.Injective gddBlockA := fun s t hst ↦ by
  have hp := (mem_gddBlockA_iff t (s, 1)).mp (hst ▸ by simp [gddBlockA]); revert s t hp; decide

private lemma gddBlockB_inj : Function.Injective gddBlockB := fun s t hst ↦ by
  have hp := (mem_gddBlockB_iff t (s, 0)).mp (hst ▸ by simp [gddBlockB]); revert s t hp; decide

private lemma disjoint_image_gddBlock : Disjoint (univ.image gddBlockA) (univ.image gddBlockB) := by
  rw [disjoint_left]; rintro _ hA₁ hA₂
  rcases mem_image.mp hA₁ with ⟨s, -, rfl⟩; rcases mem_image.mp hA₂ with ⟨t, -, hst⟩
  have h1 := (mem_gddBlockB_iff t (s + 1, 0)).mp (hst ▸ by simp [gddBlockA])
  have h2 := (mem_gddBlockB_iff t (s + 2, 0)).mp (hst ▸ by simp [gddBlockA])
  revert s t h1 h2; decide

@[simp, grind =] lemma card_gddTwoPowSevenBlocks : #gddTwoPowSevenBlocks = 14 := by
  change #(univ.image gddBlockA ∪ univ.image gddBlockB) = 14
  rw [card_union_of_disjoint disjoint_image_gddBlock,
    card_image_of_injective _ gddBlockA_inj, card_image_of_injective _ gddBlockB_inj]; decide

private lemma mem_fiber_pair (p : ZMod 7 × ZMod 2) :
    p ∈ ({(p.1, 0), (p.1, 1)} : Finset (ZMod 7 × ZMod 2)) := by revert p; decide

/-- `(gddTwoPowSevenGroups, gddTwoPowSevenBlocks)` is a uniform $4$-GDD on `ZMod 7 × ZMod 2`. -/
theorem isUniformSetGDD_gddTwoPowSeven :
    IsUniformSetGDD 4 gddTwoPowSevenGroups gddTwoPowSevenBlocks := by
  rw [isUniformSetGDD_iff, isSetGDD_iff_forall_pair, isParallelClass_iff_forall]
  refine ⟨⟨⟨?_, ?_, fun p ↦ ⟨_, mem_image_of_mem _ (mem_univ p.1), mem_fiber_pair p⟩⟩,
    ?_, fun x y _ hG ↦ ?_⟩, ?_⟩
  · intro G hG; rcases mem_image.mp hG with ⟨i, -, rfl⟩; exact ⟨(i, 0), by simp⟩
  · intro G₁ hG₁ G₂ hG₂ hne
    rcases mem_image.mp hG₁ with ⟨i₁, -, rfl⟩; rcases mem_image.mp hG₂ with ⟨i₂, -, rfl⟩
    refine disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    have hi₁ : p.1 = i₁ := by
      simp only [mem_insert, mem_singleton] at hp₁; rcases hp₁ with rfl | rfl <;> rfl
    have hi₂ : p.1 = i₂ := by
      simp only [mem_insert, mem_singleton] at hp₂; rcases hp₂ with rfl | rfl <;> rfl
    rw [← hi₁, ← hi₂]
  · intro A hA G hG; rcases mem_image.mp hG with ⟨i, -, rfl⟩
    rcases mem_union.mp hA with hA₁ | hA₂ <;> rcases mem_image.mp ‹_› with ⟨s, -, rfl⟩
    · change #(gddBlockA s ∩ {(i, 0), (i, 1)}) ≤ 1; revert s i; decide
    · change #(gddBlockB s ∩ {(i, 0), (i, 1)}) ≤ 1; revert s i; decide
  · have hx1y1 : x.1 ≠ y.1 := fun heq ↦ hG {(x.1, 0), (x.1, 1)}
      (mem_image_of_mem _ (mem_univ x.1)) ⟨mem_fiber_pair x, heq ▸ mem_fiber_pair y⟩
    change #((univ.image gddBlockA ∪ univ.image gddBlockB).filter (fun A ↦ x ∈ A ∧ y ∈ A)) = 1
    rw [filter_union, card_union_of_disjoint
      (disjoint_image_gddBlock.mono (filter_subset _ _) (filter_subset _ _)),
      filter_image, filter_image, card_image_of_injective _ gddBlockA_inj,
      card_image_of_injective _ gddBlockB_inj]
    simp_rw [mem_gddBlockA_iff, mem_gddBlockB_iff, ← Bool.and_eq_true]
    clear * - hx1y1; revert x y hx1y1; decide
  · intro A hA
    rcases mem_union.mp hA with hA₁ | hA₂ <;> rcases mem_image.mp ‹_› with ⟨s, -, rfl⟩
    · change #(gddBlockA s) = 4; revert s; decide
    · change #(gddBlockB s) = 4; revert s; decide

/-- Standard Lean axioms existence of a uniform $4$-GDD of type $2^7$ on any `14`-element type `X`.
-/
theorem exists_isUniformSetGDD_four_two_pow_seven {X : Type*} [Fintype X]
    (hX : Fintype.card X = 14) :
    ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPow 7 groups := by
  let e : ZMod 7 × ZMod 2 ≃ X := Fintype.equivOfCardEq (by rw [hX]; decide)
  exact ⟨gddTwoPowSevenGroups.map e.finsetCongr.toEmbedding,
    gddTwoPowSevenBlocks.map e.finsetCongr.toEmbedding,
    isUniformSetGDD_gddTwoPowSeven.map e, hasGroupTypeTwoPow_gddTwoPowSeven.map e⟩

/-- Standard Lean axioms existence of a uniform $4$-GDD of type $2^6 2^1$ on any `14`-element type
  `X`. -/
theorem exists_isUniformSetGDD_four_six_two {X : Type*} [Fintype X] (hX : Fintype.card X = 14) :
    ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPowOne 6 2 groups := by
  obtain ⟨groups, blocks, h, ht⟩ := exists_isUniformSetGDD_four_two_pow_seven hX
  exact ⟨groups, blocks, h, hasGroupTypeTwoPowOne_two_iff.mpr ht⟩

/-- `[Nontrivial]` witness of a uniform $4$-GDD of type $2^7$ on `ZMod 7 × ZMod 2`. -/
theorem exists_nontrivial_isUniformSetGDD_four_two_pow_seven :
    ∃ (X : Type) (_ : Nontrivial X) (_ : Fintype X) (groups blocks : Finset (Finset X)),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPow 7 groups :=
  ⟨ZMod 7 × ZMod 2, inferInstance, inferInstance, gddTwoPowSevenGroups, gddTwoPowSevenBlocks,
    isUniformSetGDD_gddTwoPowSeven, hasGroupTypeTwoPow_gddTwoPowSeven⟩

/-- For every odd integer `5 ≤ q`, `((3 * q - 1) / 2 - 1, 2)` is an admissible Ge–Ling $4$-GDD
parameter pair. -/
theorem isAdmissibleFourGDDParam_two_of_odd {q : ℕ} (hq : 5 ≤ q) (hodd : Odd q) :
    IsAdmissibleFourGDDParam ((3 * q - 1) / 2 - 1) 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : (3 * (2 * k + 1) - 1) / 2 - 1 = 3 * k := by omega
  rw [hk, isAdmissibleFourGDDParam_iff]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- For every even integer `18 ≤ q` with `q ≠ 20`, `((3 * q - 18) / 2, 17)` is an admissible
Ge–Ling $4$-GDD parameter pair. -/
theorem isAdmissibleFourGDDParam_seventeen_of_even {q : ℕ} (hq : 18 ≤ q) (heven : Even q)
    (hne : q ≠ 20) : IsAdmissibleFourGDDParam ((3 * q - 18) / 2) 17 := by
  obtain ⟨k, rfl⟩ := heven
  have hk : (3 * (k + k) - 18) / 2 = 3 * k - 9 := by omega
  rw [hk, isAdmissibleFourGDDParam_iff]
  refine ⟨by omega, by omega, by omega, by omega, by omega,
    by simp, ?_, by simp, by simp, by simp, by simp⟩
  rw [ne_eq, Prod.mk.injEq]; omega

/-- The parameter pair `(6, 2)` (type $2^6 2^1 = 2^7$) is admissible. -/
theorem isAdmissibleFourGDDParam_six_two : IsAdmissibleFourGDDParam 6 2 := by
  rw [isAdmissibleFourGDDParam_iff]; simp

/-- The parameter pair `(6, 5)` (type $2^6 5^1$) is excluded from admissible Ge–Ling parameters. -/
theorem not_isAdmissibleFourGDDParam_six_five : ¬ IsAdmissibleFourGDDParam 6 5 := by
  simp [isAdmissibleFourGDDParam_iff]

end RealizationAndFamilies


end BlockDesign
