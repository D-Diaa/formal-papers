module

public import PaperLib.GroupTheory.Subgroup.FuzzySubgroup.Relative
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fintype.Order

/-!
# Wu Relative Normality and Normalizers of $L$-Subgroups in an Ambient $L$-Group

This module develops the relative normality and normalizer theory of $L$-subgroups inside an
arbitrary parent $L$-group `μ : LFuzzySet L G` over a multiplicative group `G` under standard Lean
axioms, following Wu (1981), Mordeson and Malik (1998), Mordeson, Bhutani, and Rosenfeld (2005),
and Ajmal and Jahan (2014):

1. **Wu relative normal $L$-subgroups `IsWuNormalIn η μ`**: predicate asserting that `η` is a
   relative $L$-subgroup of `μ` (`IsSubgroupIn η μ`) satisfying the graded conjugation inequality
   `η x ⊓ μ y ≤ η (y * x * y⁻¹)` for all `x, y : G`. Includes extraction API, inheritance from
   global normal $L$-subgroups `IsWuNormalIn.of_isNormalSubgroup`, the weak-cut characterization
   `isWuNormalIn_iff_weakCut` together with subgroup normality
   `IsWuNormalIn.weakCutSubgroup_normal` of cut subgroups inside ambient cut subgroups, nonempty
   intersection closure `isWuNormalIn_sInf` / `isWuNormalIn_iInf`, and the crisp subgroup bridge
   `isWuNormalIn_charFun_iff`.
2. **Fuzzy-point coset commutation and the normalizer `normalizer μ η`**: equivalence
   `setProd_point_comm_iff` characterizing commutation
   `setProd (point a x) η = setProd η (point a x)` by coset-shift identities, definition of the
   relative normalizer `normalizer μ η` as the supremum of all fuzzy points `point a x ≤ μ`
   commuting with `η`, pointwise evaluation `normalizer_apply`, universal property
   `point_le_normalizer_iff`, closure of `normalizer μ η` as an $L$-subgroup of `μ` over
   completely distributive lattices (`normalizer_isSubgroupIn`), relative normality
   `isWuNormalIn_normalizer` of `η` in `normalizer μ η`, universal maximality
   `le_normalizer_of_isWuNormalIn`, characterization `isWuNormalIn_iff_normalizer_eq`, and the
   crisp normalizer bridge `normalizer_charFun_top`.
3. **Non-trivial strict normalizer chain on `DihedralGroup 4`**: concrete Boolean witness
   `exists_strict_normalizer_chain` exhibiting `η < normalizer ⊤ η` and `normalizer ⊤ η < ⊤` on
   the dihedral group of order $8$.

## Main definitions

- `PaperLib.FuzzySet.LFuzzySet.IsWuNormalIn`: Wu's relative normal $L$-subgroup predicate inside
  an ambient $L$-fuzzy set `μ`.
- `PaperLib.FuzzySet.LFuzzySet.normalizer`: the relative normalizer $N_\mu(\eta)$ of `η` in `μ`,
  defined as the supremum of fuzzy points `point a x ≤ μ` commuting with `η`.

## Main results

- `PaperLib.FuzzySet.LFuzzySet.IsWuNormalIn.weakCutSubgroup_normal`,
  `PaperLib.FuzzySet.LFuzzySet.isWuNormalIn_iff_weakCut`,
  `PaperLib.FuzzySet.LFuzzySet.isWuNormalIn_sInf`,
  `PaperLib.FuzzySet.LFuzzySet.isWuNormalIn_iInf`,
  `PaperLib.FuzzySet.LFuzzySet.isWuNormalIn_charFun_iff`: weak-cut, intersection-closure, and
  crisp-bridge results for Wu relative normality.
- `PaperLib.FuzzySet.LFuzzySet.setProd_point_comm_iff`,
  `PaperLib.FuzzySet.LFuzzySet.normalizer_apply`,
  `PaperLib.FuzzySet.LFuzzySet.point_le_normalizer_iff`,
  `PaperLib.FuzzySet.LFuzzySet.normalizer_isSubgroupIn`,
  `PaperLib.FuzzySet.LFuzzySet.isWuNormalIn_normalizer`,
  `PaperLib.FuzzySet.LFuzzySet.le_normalizer_of_isWuNormalIn`,
  `PaperLib.FuzzySet.LFuzzySet.isWuNormalIn_iff_le_normalizer`,
  `PaperLib.FuzzySet.LFuzzySet.isWuNormalIn_iff_normalizer_eq`,
  `PaperLib.FuzzySet.LFuzzySet.normalizer_charFun_top`: fuzzy-point coset commutation, pointwise
  normalizer evaluation, subgroup closure, universal maximality, and crisp normalizer bridge.
- `PaperLib.FuzzySet.LFuzzySet.exists_strict_normalizer_chain`: strict normalizer chain witness
  on `DihedralGroup 4` over `Bool`.

## References

- J. N. Mordeson and D. S. Malik, *Fuzzy Commutative Algebra*, World Scientific, Singapore, 1998,
  DOI: `10.1142/3929`, ISBN `981-02-3628-X`.
- J. N. Mordeson, K. R. Bhutani, and A. Rosenfeld, *Fuzzy Group Theory*, Studies in Fuzziness and
  Soft Computing **182**, Springer-Verlag, Berlin, 2005, DOI: `10.1007/b12359`,
  ISBN `978-3-540-25072-2`.
- N. Ajmal and I. Jahan, *An $L$-Point Characterization of Normality and Normalizer of an
  $L$-Subgroup of an $L$-Group*, Fuzzy Information and Engineering **6** (2014), 147–166,
  DOI: `10.1016/j.fiae.2014.08.002`.

## Tags

fuzzy subgroup, L-subgroup, relative normalizer, Wu normal subgroup, completely distributive lattice
-/

public section

namespace PaperLib.FuzzySet.LFuzzySet

open _root_.FuzzySet _root_.FuzzySet.LFuzzySet

/-! ### 1. Wu relative normal $L$-subgroups of an ambient $L$-group -/

section IsWuNormalIn

variable {L G : Type*}

/-- Wu's relative normal $L$-subgroup predicate: `η` is normal in `μ` if `η` is a relative
$L$-subgroup of `μ` (`IsSubgroupIn η μ`) and `η x ⊓ μ y ≤ η (y * x * y⁻¹)` for all `x, y : G`. -/
@[expose]
def IsWuNormalIn [CompleteLattice L] [Group G] (η μ : LFuzzySet L G) : Prop :=
  IsSubgroupIn η μ ∧ ∀ x y : G, η x ⊓ μ y ≤ η (y * x * y⁻¹)

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.IsWuNormalIn`. -/
lemma isWuNormalIn_def [CompleteLattice L] [Group G] (η μ : LFuzzySet L G) :
    IsWuNormalIn η μ = (IsSubgroupIn η μ ∧ ∀ x y : G, η x ⊓ μ y ≤ η (y * x * y⁻¹)) := rfl

/-- Implicit-argument characterization of `PaperLib.FuzzySet.LFuzzySet.IsWuNormalIn` (kept
untagged so `simp` preserves `IsWuNormalIn η μ`). -/
lemma isWuNormalIn_iff [CompleteLattice L] [Group G] {μ η : LFuzzySet L G} :
    IsWuNormalIn η μ ↔ IsSubgroupIn η μ ∧ ∀ x y : G, η x ⊓ μ y ≤ η (y * x * y⁻¹) := Iff.rfl

namespace IsWuNormalIn

/-- Extracting the relative $L$-subgroup relation `IsSubgroupIn η μ` from
`IsWuNormalIn η μ`. -/
theorem isSubgroupIn [CompleteLattice L] [Group G] {μ η : LFuzzySet L G}
    (h : IsWuNormalIn η μ) : IsSubgroupIn η μ := h.1

/-- Extracting the ambient $L$-subgroup structure `IsSubgroup η` from `IsWuNormalIn η μ`. -/
theorem isSubgroup [CompleteLattice L] [Group G] {μ η : LFuzzySet L G}
    (h : IsWuNormalIn η μ) : IsSubgroup η := h.1.isSubgroup

/-- Extracting the pointwise inclusion `η ≤ μ` from `IsWuNormalIn η μ`. -/
theorem le [CompleteLattice L] [Group G] {μ η : LFuzzySet L G}
    (h : IsWuNormalIn η μ) : η ≤ μ := h.1.le

/-- Extracting the graded conjugation inequality `η x ⊓ μ y ≤ η (y * x * y⁻¹)` from
`IsWuNormalIn η μ`. -/
theorem conj_ge [CompleteLattice L] [Group G] {μ η : LFuzzySet L G}
    (h : IsWuNormalIn η μ) (x y : G) : η x ⊓ μ y ≤ η (y * x * y⁻¹) := h.2 x y

/-- Every globally normal $L$-subgroup `η` of `G` contained in `μ` is Wu-normal in `μ`. -/
theorem of_isNormalSubgroup [CompleteLattice L] [Group G] {μ η : LFuzzySet L G}
    (hη : IsNormalSubgroup η) (hle : η ≤ μ) : IsWuNormalIn η μ :=
  ⟨isSubgroupIn_iff.mpr ⟨hη.toIsSubgroup, hle⟩,
    fun x y ↦ inf_le_left.trans (hη.conj_eq y x).ge⟩

/-- For any nonempty level `a : L` where both `η.weakCut a` and `μ.weakCut a` are nonempty, the
weak-cut subgroup of `η` is a normal subgroup of the weak-cut subgroup of `μ` whenever
`IsWuNormalIn η μ` and `IsSubgroup μ`. -/
theorem weakCutSubgroup_normal [CompleteLattice L] [Group G] {μ η : LFuzzySet L G}
    (h : IsWuNormalIn η μ) (hμ : IsSubgroup μ) (a : L)
    (hne : (η.weakCut a).Nonempty) (hμ_ne : (μ.weakCut a).Nonempty) :
    ((h.isSubgroup.weakCutSubgroup a hne).subgroupOf
      (hμ.weakCutSubgroup a hμ_ne)).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf, IsSubgroup.mem_weakCutSubgroup_iff] at hn ⊢
    exact (le_inf hn g.2).trans (h.conj_ge n g)

end IsWuNormalIn

/-- Relative Wu normality in the top $L$-fuzzy set `⊤` coincides with global normality
`IsNormalSubgroup η`. -/
theorem isWuNormalIn_top_iff [CompleteLattice L] [Group G] {η : LFuzzySet L G} :
    IsWuNormalIn η ⊤ ↔ IsNormalSubgroup η := by
  refine ⟨fun h ↦ isNormalSubgroup_iff_conj_eq.mpr ⟨h.isSubgroup, fun y x ↦ ?_⟩,
    fun h ↦ IsWuNormalIn.of_isNormalSubgroup h le_top⟩
  refine le_antisymm ?_ (by simpa only [top_apply, inf_top_eq] using h.conj_ge x y)
  have hback := h.conj_ge (y * x * y⁻¹) y⁻¹
  have hrhs : y⁻¹ * (y * x * y⁻¹) * y⁻¹⁻¹ = x := by
    rw [inv_inv, mul_assoc y x y⁻¹, inv_mul_cancel_left, inv_mul_cancel_right]
  simpa only [top_apply, inf_top_eq, hrhs] using hback

/-- Level-cut characterization of Wu relative normality: `η` is Wu-normal in `μ` if and only if
`IsSubgroupIn η μ` and every nonempty weak `a`-cut `η.weakCut a` is invariant under conjugation by
elements of `μ.weakCut a`. -/
theorem isWuNormalIn_iff_weakCut [CompleteLattice L] [Group G] {μ η : LFuzzySet L G} :
    IsWuNormalIn η μ ↔
      IsSubgroupIn η μ ∧
        ∀ a : L, (η.weakCut a).Nonempty →
          ∀ x ∈ η.weakCut a, ∀ y ∈ μ.weakCut a, y * x * y⁻¹ ∈ η.weakCut a := by
  refine ⟨fun h ↦ ⟨h.isSubgroupIn, fun a _ x hx y hy ↦ mem_weakCut_iff.mpr <|
    (le_inf (mem_weakCut_iff.mp hx) (mem_weakCut_iff.mp hy)).trans (h.conj_ge x y)⟩,
    fun ⟨hsub, hcut⟩ ↦ ⟨hsub, fun x y ↦ ?_⟩⟩
  have hx : x ∈ η.weakCut (η x ⊓ μ y) := mem_weakCut_iff.mpr inf_le_left
  have hy : y ∈ μ.weakCut (η x ⊓ μ y) := mem_weakCut_iff.mpr inf_le_right
  exact mem_weakCut_iff.mp (hcut (η x ⊓ μ y) ⟨x, hx⟩ x hx y hy)

/-- Nonempty `sInf` intersection closure for Wu relative normal $L$-subgroups of `μ`. -/
theorem isWuNormalIn_sInf [CompleteLattice L] [Group G] {μ : LFuzzySet L G}
    {S : Set (LFuzzySet L G)} (hne : S.Nonempty) (hS : ∀ η ∈ S, IsWuNormalIn η μ) :
    IsWuNormalIn (sInf S) μ := by
  refine ⟨isSubgroupIn_sInf hne fun η hη ↦ (hS η hη).isSubgroupIn, fun x y ↦ ?_⟩
  rw [LFuzzySet.sInf_apply, LFuzzySet.sInf_apply]
  refine le_sInf ?_
  rintro _ ⟨η, hηS, rfl⟩
  have hmem : η x ∈ (fun ν : LFuzzySet L G ↦ ν x) '' S := ⟨η, hηS, rfl⟩
  exact (inf_le_inf_right (μ y) (sInf_le hmem)).trans ((hS η hηS).conj_ge x y)

/-- Nonempty indexed `iInf` intersection closure for Wu relative normal $L$-subgroups of `μ`. -/
theorem isWuNormalIn_iInf {ι : Sort*} [Nonempty ι] [CompleteLattice L] [Group G]
    {μ : LFuzzySet L G} {η : ι → LFuzzySet L G} (hη : ∀ i, IsWuNormalIn (η i) μ) :
    IsWuNormalIn (⨅ i, η i) μ :=
  isWuNormalIn_sInf (Set.range_nonempty η) <| by rintro _ ⟨i, rfl⟩; exact hη i

/-- Over a nontrivial complete lattice `L`, `charFun (K : Set G)` is Wu-normal in
`charFun (H : Set G)` if and only if `K ≤ H` and `K` is closed under conjugation by `H`. -/
theorem isWuNormalIn_charFun_iff [CompleteLattice L] [Nontrivial L] [Group G] (H K : Subgroup G) :
    IsWuNormalIn (charFun (L := L) (K : Set G)) (charFun (L := L) (H : Set G)) ↔
      K ≤ H ∧ ∀ k ∈ K, ∀ h ∈ H, h * k * h⁻¹ ∈ K := by
  refine ⟨fun h ↦ ⟨(isSubgroupIn_charFun_iff H K).mp h.isSubgroupIn, fun k hk g hg ↦ ?_⟩,
    fun ⟨hKH, hconj⟩ ↦ ⟨(isSubgroupIn_charFun_iff H K).mpr hKH, fun x y ↦ ?_⟩⟩
  · by_contra hnot
    have hle := h.conj_ge k g
    rw [charFun_apply_of_mem hk, charFun_apply_of_mem hg, charFun_apply_of_notMem hnot,
      top_inf_eq] at hle
    exact bot_ne_top (top_unique hle)
  · by_cases hx : x ∈ K
    · by_cases hy : y ∈ H
      · rw [charFun_apply_of_mem (hconj x hx y hy)]; exact le_top
      · rw [charFun_apply_of_notMem hy, inf_bot_eq]; exact bot_le
    · rw [charFun_apply_of_notMem hx, bot_inf_eq]; exact bot_le

end IsWuNormalIn

/-! ### 2. Fuzzy-point coset commutation and the relative normalizer -/

section Normalizer

variable {L G : Type*}

/-- Left and right multiplication of an $L$-fuzzy set `η` by a fuzzy point `point a x` commute
if and only if `a ⊓ η (x⁻¹ * z) = a ⊓ η (z * x⁻¹)` for all `z : G`. -/
theorem setProd_point_comm_iff [CompleteLattice L] [Group G] (a : L) (x : G) (η : LFuzzySet L G) :
    setProd (point a x) η = setProd η (point a x) ↔
      ∀ z : G, a ⊓ η (x⁻¹ * z) = a ⊓ η (z * x⁻¹) := by
  refine ⟨fun h z ↦ ?_, fun h ↦ ?_⟩
  · have hz := congrArg (fun ν : LFuzzySet L G ↦ ν z) h
    rwa [setProd_point_left, setProd_point_right] at hz
  · ext z
    rw [setProd_point_left, setProd_point_right]
    exact h z

/-- Conjugation characterization of fuzzy-point commutation: `setProd (point a x) η =
setProd η (point a x)` if and only if `a ⊓ η g = a ⊓ η (x * g * x⁻¹)` for all `g : G`. -/
theorem setProd_point_comm_iff_conj [CompleteLattice L] [Group G] (a : L) (x : G)
    (η : LFuzzySet L G) :
    setProd (point a x) η = setProd η (point a x) ↔
      ∀ g : G, a ⊓ η g = a ⊓ η (x * g * x⁻¹) := by
  rw [setProd_point_comm_iff]
  refine ⟨fun h g ↦ ?_, fun h z ↦ ?_⟩
  · simpa only [inv_mul_cancel_left, mul_assoc] using h (x * g)
  · have hg := h (x⁻¹ * z)
    rwa [← mul_assoc x x⁻¹ z, mul_inv_cancel, one_mul] at hg

/-- The relative normalizer `normalizer μ η` ($N_\mu(\eta)$) of `η` in `μ`, defined as the
supremum of all fuzzy points `point a x ≤ μ` whose left and right set products with `η`
commute. -/
@[expose]
def normalizer [CompleteLattice L] [Group G] (μ η : LFuzzySet L G) : LFuzzySet L G :=
  ⨆ (a : L) (x : G) (_ : point a x ≤ μ ∧ setProd (point a x) η = setProd η (point a x)),
    point a x

/-- Definitional unfolding of `PaperLib.FuzzySet.LFuzzySet.normalizer`. -/
lemma normalizer_def [CompleteLattice L] [Group G] (μ η : LFuzzySet L G) :
    normalizer μ η =
      ⨆ (a : L) (x : G) (_ : point a x ≤ μ ∧ setProd (point a x) η = setProd η (point a x)),
        point a x := rfl

/-- Pointwise evaluation of the relative normalizer `normalizer μ η` at `g : G`. -/
theorem normalizer_apply [CompleteLattice L] [Group G] (μ η : LFuzzySet L G) (g : G) :
    normalizer μ η g =
      ⨆ (a : L) (_ : a ≤ μ g ∧ setProd (point a g) η = setProd η (point a g)), a := by
  rw [normalizer_def, LFuzzySet.iSup_apply]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a ↦ ?_
    rw [LFuzzySet.iSup_apply]
    refine iSup_le fun x ↦ ?_
    rw [LFuzzySet.iSup_apply]
    refine iSup_le fun ⟨hμ, hcomm⟩ ↦ ?_
    by_cases hxg : x = g
    · subst hxg
      rw [point_apply_self]
      exact le_iSup₂_of_le a ⟨point_le_iff.mp hμ, hcomm⟩ le_rfl
    · rw [point_apply_of_ne a (Ne.symm hxg)]
      exact bot_le
  · refine iSup_le fun a ↦ iSup_le fun ⟨ha, hcomm⟩ ↦ ?_
    have hle : a ≤ (⨆ (x : G)
        (_ : point a x ≤ μ ∧ setProd (point a x) η = setProd η (point a x)), point a x) g := by
      rw [LFuzzySet.iSup_apply]
      refine le_iSup_of_le g ?_
      rw [LFuzzySet.iSup_apply]
      exact le_iSup_of_le ⟨point_le_iff.mpr ha, hcomm⟩ (point_apply_self a g).ge
    exact hle.trans (le_iSup (fun b : L ↦ (⨆ (x : G)
      (_ : point b x ≤ μ ∧ setProd (point b x) η = setProd η (point b x)), point b x) g) a)

/-- Universal property of fuzzy-point membership in `normalizer μ η` over a completely
distributive lattice `L`: `point a x ≤ normalizer μ η` if and only if `a ≤ μ x` and
`setProd (point a x) η = setProd η (point a x)`. -/
theorem point_le_normalizer_iff [CompletelyDistribLattice L] [Group G] {μ η : LFuzzySet L G}
    {a : L} {x : G} :
    point a x ≤ normalizer μ η ↔
      a ≤ μ x ∧ setProd (point a x) η = setProd η (point a x) := by
  rw [point_le_iff, normalizer_apply]
  refine ⟨fun h ↦ ?_, fun ⟨ha, hcomm⟩ ↦ le_iSup₂_of_le a ⟨ha, hcomm⟩ le_rfl⟩
  refine ⟨h.trans (iSup₂_le fun b ⟨hb, _⟩ ↦ hb), ?_⟩
  rw [setProd_point_comm_iff]
  intro z
  have hainf :
      a = a ⊓ ⨆ (b : L) (_ : b ≤ μ x ∧ setProd (point b x) η = setProd η (point b x)), b :=
    (inf_of_le_left h).symm
  calc
    a ⊓ η (x⁻¹ * z)
        = (a ⊓ ⨆ (b : L)
            (_ : b ≤ μ x ∧ setProd (point b x) η = setProd η (point b x)), b) ⊓ η (x⁻¹ * z) := by
          rw [← hainf]
    _ = a ⊓ ((⨆ (b : L)
          (_ : b ≤ μ x ∧ setProd (point b x) η = setProd η (point b x)), b) ⊓ η (x⁻¹ * z)) :=
          inf_assoc _ _ _
    _ = a ⊓ ⨆ (b : L) (_ : b ≤ μ x ∧ setProd (point b x) η = setProd η (point b x)),
          (b ⊓ η (x⁻¹ * z)) := by
          simp only [iSup_inf_eq]
    _ = a ⊓ ⨆ (b : L) (_ : b ≤ μ x ∧ setProd (point b x) η = setProd η (point b x)),
          (b ⊓ η (z * x⁻¹)) := by
          congr 1
          refine iSup_congr fun b ↦ iSup_congr fun ⟨_, hcomm⟩ ↦ ?_
          exact (setProd_point_comm_iff b x η).mp hcomm z
    _ = a ⊓ ((⨆ (b : L)
          (_ : b ≤ μ x ∧ setProd (point b x) η = setProd η (point b x)), b) ⊓ η (z * x⁻¹)) := by
          simp only [iSup_inf_eq]
    _ = (a ⊓ ⨆ (b : L)
          (_ : b ≤ μ x ∧ setProd (point b x) η = setProd η (point b x)), b) ⊓ η (z * x⁻¹) :=
          (inf_assoc _ _ _).symm
    _ = a ⊓ η (z * x⁻¹) := by rw [← hainf]

/-- The relative normalizer `normalizer μ η` is always bounded pointwise by `μ`. -/
theorem normalizer_le [CompleteLattice L] [Group G] (μ η : LFuzzySet L G) :
    normalizer μ η ≤ μ := fun x ↦ by
  rw [normalizer_apply]
  exact iSup₂_le fun a ⟨ha, _⟩ ↦ ha

/-- Every relative $L$-subgroup `η` of `μ` is contained in its relative normalizer
`normalizer μ η`. -/
theorem le_normalizer [CompleteLattice L] [Group G] {μ η : LFuzzySet L G}
    (hη : IsSubgroupIn η μ) : η ≤ normalizer μ η := by
  intro x
  rw [normalizer_apply]
  refine le_iSup₂_of_le (η x)
    ⟨hη.le x, (setProd_point_comm_iff (η x) x η).mpr fun z ↦ ?_⟩ le_rfl
  have h1 : η x ⊓ η (x⁻¹ * z) = η x ⊓ η z := by
    refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
    · simpa only [mul_inv_cancel_left] using hη.isSubgroup.inf_le_mul x (x⁻¹ * z)
    · rw [← hη.isSubgroup.inv_eq x]
      exact hη.isSubgroup.inf_le_mul x⁻¹ z
  have h2 : η x ⊓ η (z * x⁻¹) = η x ⊓ η z := by
    refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
    · rw [inf_comm]
      simpa only [inv_mul_cancel_right] using hη.isSubgroup.inf_le_mul (z * x⁻¹) x
    · rw [inf_comm]
      exact hη.isSubgroup.mul_inv_le z x
  exact h1.trans h2.symm

/-- Over a completely distributive lattice `L`, whenever `μ` is an $L$-subgroup of `G` and `η` is a
relative $L$-subgroup of `μ`, the relative normalizer `normalizer μ η` is an $L$-subgroup of
`μ`. -/
theorem normalizer_isSubgroupIn [CompletelyDistribLattice L] [Group G] {μ η : LFuzzySet L G}
    (hμ : IsSubgroup μ) : IsSubgroupIn (normalizer μ η) μ := by
  refine isSubgroupIn_iff.mpr ⟨isSubgroup_iff.mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩, normalizer_le μ η⟩
  · rw [normalizer_apply, normalizer_apply, iSup_inf_eq]
    refine iSup_le fun a ↦ ?_
    rw [iSup_inf_eq]
    refine iSup_le fun ⟨ha, hcomm_a⟩ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun b ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun ⟨hb, hcomm_b⟩ ↦ ?_
    rw [← point_le_iff]
    refine point_le_normalizer_iff.mpr ⟨(inf_le_inf ha hb).trans (hμ.inf_le_mul x y), ?_⟩
    calc
      setProd (point (a ⊓ b) (x * y)) η
          = setProd (setProd (point a x) (point b y)) η := by rw [setProd_point_point]
      _ = setProd (point a x) (setProd (point b y) η) := setProd_assoc _ _ _
      _ = setProd (point a x) (setProd η (point b y)) := by rw [hcomm_b]
      _ = setProd (setProd (point a x) η) (point b y) := (setProd_assoc _ _ _).symm
      _ = setProd (setProd η (point a x)) (point b y) := by rw [hcomm_a]
      _ = setProd η (setProd (point a x) (point b y)) := setProd_assoc _ _ _
      _ = setProd η (point (a ⊓ b) (x * y)) := by rw [setProd_point_point]
  · have hinv : ∀ u : G, normalizer μ η u ≤ normalizer μ η u⁻¹ := fun u ↦ by
      rw [normalizer_apply]
      refine iSup₂_le fun a ⟨ha, hcomm⟩ ↦ ?_
      rw [← point_le_iff]
      refine point_le_normalizer_iff.mpr ⟨hμ.inv_eq u ▸ ha, ?_⟩
      rw [setProd_point_comm_iff]
      intro z
      have hw := (setProd_point_comm_iff a u η).mp hcomm (u * z * u)
      have hl : u⁻¹ * (u * z * u) = z * u := by
        rw [← mul_assoc u⁻¹ (u * z) u, ← mul_assoc u⁻¹ u z, inv_mul_cancel, one_mul]
      have hr : u * z * u * u⁻¹ = u * z := mul_inv_cancel_right (u * z) u
      rw [hl, hr] at hw
      simpa only [inv_inv] using hw.symm
    exact le_antisymm (by simpa only [inv_inv] using hinv x⁻¹) (hinv x)

/-- Over a completely distributive lattice `L`, any relative $L$-subgroup `η` of an $L$-subgroup `μ`
is Wu-normal in its relative normalizer `normalizer μ η`. -/
theorem isWuNormalIn_normalizer [CompletelyDistribLattice L] [Group G] {μ η : LFuzzySet L G}
    (hη : IsSubgroupIn η μ) : IsWuNormalIn η (normalizer μ η) := by
  refine ⟨isSubgroupIn_iff.mpr ⟨hη.isSubgroup, le_normalizer hη⟩, fun x y ↦ ?_⟩
  rw [normalizer_apply, inf_iSup_eq]
  refine iSup_le fun a ↦ ?_
  rw [inf_iSup_eq]
  refine iSup_le fun ⟨_, hcomm⟩ ↦ ?_
  have hw := (setProd_point_comm_iff a y η).mp hcomm (y * x)
  rw [inv_mul_cancel_left] at hw
  calc
    η x ⊓ a = a ⊓ η x := inf_comm _ _
    _ = a ⊓ η (y * x * y⁻¹) := hw
    _ ≤ η (y * x * y⁻¹) := inf_le_right

/-- Universal maximality of `normalizer μ η`: among all relative $L$-subgroups `ν` of `μ` in which
`η` is Wu-normal, `normalizer μ η` is the largest. -/
theorem le_normalizer_of_isWuNormalIn [CompleteLattice L] [Group G] {μ η ν : LFuzzySet L G}
    (hνμ : IsSubgroupIn ν μ) (hη_norm : IsWuNormalIn η ν) :
    ν ≤ normalizer μ η := by
  intro x
  rw [normalizer_apply]
  refine le_iSup₂_of_le (ν x) ⟨hνμ.le x, ?_⟩ le_rfl
  rw [setProd_point_comm_iff_conj]
  intro g
  refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
  · rw [inf_comm]
    exact hη_norm.conj_ge g x
  · have hback := hη_norm.conj_ge (x * g * x⁻¹) x⁻¹
    have hrhs : x⁻¹ * (x * g * x⁻¹) * x⁻¹⁻¹ = g := by
      rw [inv_inv, mul_assoc x g x⁻¹, inv_mul_cancel_left, inv_mul_cancel_right]
    rw [hνμ.isSubgroup.inv_eq x, hrhs, inf_comm] at hback
    exact hback

/-- Characterization of Wu relative normality via the relative normalizer: for `IsSubgroupIn η ν`
and `IsSubgroupIn ν μ`, `η` is Wu-normal in `ν` if and only if `ν ≤ normalizer μ η`. -/
theorem isWuNormalIn_iff_le_normalizer [CompletelyDistribLattice L] [Group G]
    {μ η ν : LFuzzySet L G} (hη : IsSubgroupIn η ν) (hν : IsSubgroupIn ν μ) :
    IsWuNormalIn η ν ↔ ν ≤ normalizer μ η := by
  refine ⟨le_normalizer_of_isWuNormalIn hν, fun hle ↦ ⟨hη, fun x y ↦ ?_⟩⟩
  have hnorm := isWuNormalIn_normalizer (hη.trans hν.le)
  exact (inf_le_inf_left (η x) (hle y)).trans (hnorm.conj_ge x y)

/-- An $L$-subgroup `η` of an $L$-subgroup `μ` is Wu-normal in `μ` if and only if
`normalizer μ η = μ`. -/
theorem isWuNormalIn_iff_normalizer_eq [CompletelyDistribLattice L] [Group G]
    {μ η : LFuzzySet L G} (hμ : IsSubgroup μ) (hη : IsSubgroupIn η μ) :
    IsWuNormalIn η μ ↔ normalizer μ η = μ := by
  refine ⟨fun h ↦ le_antisymm (normalizer_le μ η)
    (le_normalizer_of_isWuNormalIn (IsSubgroupIn.refl hμ) h), fun heq ↦ ?_⟩
  have hnorm := isWuNormalIn_normalizer hη
  rwa [heq] at hnorm

/-- Over a nontrivial completely distributive lattice `L`, the relative normalizer in `⊤` of the
characteristic $L$-fuzzy set of a subgroup `H : Subgroup G` is the characteristic $L$-fuzzy set of
the classical subgroup normalizer `Subgroup.normalizer H`. -/
theorem normalizer_charFun_top [CompletelyDistribLattice L] [Nontrivial L] [Group G]
    (H : Subgroup G) :
    normalizer (L := L) ⊤ (charFun (L := L) (H : Set G)) =
      charFun (L := L) ((Subgroup.normalizer H : Subgroup G) : Set G) := by
  let N : Subgroup G := Subgroup.normalizer H
  let η : LFuzzySet L G := charFun (L := L) (H : Set G)
  have hwu : IsWuNormalIn η (charFun (L := L) (N : Set G)) :=
    (isWuNormalIn_charFun_iff N H).mpr
      ⟨Subgroup.le_normalizer, fun k hk g hg ↦ (Subgroup.mem_normalizer_iff.mp hg k).mp hk⟩
  refine le_antisymm (fun g ↦ ?_)
    (le_normalizer_of_isWuNormalIn (isSubgroupIn_iff.mpr ⟨isSubgroup_charFun N, le_top⟩) hwu)
  by_cases hg : g ∈ N
  · rw [charFun_apply_of_mem hg]; exact le_top
  · rw [charFun_apply_of_notMem hg, normalizer_apply]
    refine iSup₂_le fun a ⟨_, hcomm⟩ ↦ ?_
    have hnot : ¬ ∀ k : G, k ∈ H ↔ g * k * g⁻¹ ∈ H := fun hall ↦
      hg (Subgroup.mem_normalizer_iff.mpr hall)
    push Not at hnot
    obtain ⟨k, hiff⟩ := hnot
    have heq := (setProd_point_comm_iff_conj a g η).mp hcomm k
    rcases hiff with ⟨hk, hgk⟩ | ⟨hk, hgk⟩
    · rw [charFun_apply_of_mem hk, charFun_apply_of_notMem hgk, inf_top_eq, inf_bot_eq] at heq
      exact heq.le
    · rw [charFun_apply_of_notMem hk, charFun_apply_of_mem hgk, inf_bot_eq, inf_top_eq] at heq
      exact heq.symm.le

end Normalizer

/-! ### 3. Concrete strict normalizer chain on `DihedralGroup 4` over `Bool` -/

section Witness

/-- Concrete strict normalizer chain on `DihedralGroup 4` over `Bool`: taking `η` to be the
`Bool`-characteristic function of the two-element reflection subgroup `{1, sr 0}`, its normalizer
in `⊤` is the `Bool`-characteristic function of the four-element Klein subgroup
`{1, r 2, sr 0, sr 2}`, giving `η < normalizer ⊤ η` and `normalizer ⊤ η < ⊤`. -/
theorem exists_strict_normalizer_chain :
    ∃ η : LFuzzySet Bool (DihedralGroup 4),
      IsSubgroupIn η ⊤ ∧ η < normalizer ⊤ η ∧ normalizer ⊤ η < ⊤ := by
  let s : DihedralGroup 4 := DihedralGroup.sr 0
  let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers s
  let η : LFuzzySet Bool (DihedralGroup 4) := charFun (L := Bool) (H : Set (DihedralGroup 4))
  have hη_in : IsSubgroupIn η ⊤ := isSubgroupIn_iff.mpr ⟨isSubgroup_charFun H, le_top⟩
  have hnorm_eq : normalizer ⊤ η =
      charFun (L := Bool) ((Subgroup.normalizer H : Subgroup (DihedralGroup 4)) :
        Set (DihedralGroup 4)) :=
    normalizer_charFun_top H
  have hs_sq : s * s = 1 := by decide
  have hH_mem : ∀ x : DihedralGroup 4, x ∈ H ↔ x = 1 ∨ x = s := by
    intro x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      suffices ∀ m : ℤ, s ^ m = 1 ∨ s ^ m = s from this n
      intro m
      induction m using Int.induction_on with
      | zero => exact Or.inl (zpow_zero s)
      | succ k ih =>
        rw [zpow_add_one]
        rcases ih with h1 | hs
        · right; rw [h1, one_mul]
        · left; rw [hs]; exact hs_sq
      | pred k ih =>
        rw [zpow_sub_one]
        have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs_sq
        rcases ih with h1 | hs
        · right; rw [h1, one_mul, hsinv]
        · left; rw [hs, hsinv]; exact hs_sq
    · rintro (rfl | rfl)
      · exact H.one_mem
      · exact Subgroup.mem_zpowers s
  have hr2_not_H : DihedralGroup.r (2 : ZMod 4) ∉ H := by
    rw [hH_mem]; decide
  have hr2_norm : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.normalizer H := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    rw [hH_mem, hH_mem]
    rcases x with (i | i) <;> fin_cases i <;> decide
  have hr1_not_norm : DihedralGroup.r (1 : ZMod 4) ∉ Subgroup.normalizer H := by
    intro hmem
    have hconj := (Subgroup.mem_normalizer_iff.mp hmem s).mp (Subgroup.mem_zpowers s)
    rw [hH_mem] at hconj
    revert hconj
    decide
  refine ⟨η, hη_in, lt_of_le_of_ne (le_normalizer hη_in) fun heq ↦ ?_,
    lt_of_le_of_ne (normalizer_le ⊤ η) fun heq ↦ ?_⟩
  · have hval : η (DihedralGroup.r 2) = normalizer ⊤ η (DihedralGroup.r 2) :=
      congrArg (fun ν : LFuzzySet Bool (DihedralGroup 4) ↦ ν (DihedralGroup.r 2)) heq
    rw [hnorm_eq, charFun_apply_of_notMem hr2_not_H, charFun_apply_of_mem hr2_norm] at hval
    exact Bool.noConfusion hval
  · have hval : normalizer ⊤ η (DihedralGroup.r 1) =
        (⊤ : LFuzzySet Bool (DihedralGroup 4)) (DihedralGroup.r 1) :=
      congrArg (fun ν : LFuzzySet Bool (DihedralGroup 4) ↦ ν (DihedralGroup.r 1)) heq
    rw [hnorm_eq, charFun_apply_of_notMem hr1_not_norm, top_apply] at hval
    exact Bool.noConfusion hval

end Witness

end PaperLib.FuzzySet.LFuzzySet
