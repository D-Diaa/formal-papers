module

public import TauCeti.Combinatorics.Additive.Expansion
public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import PaperLib.Combinatorics.Additive.AdditiveBasis
public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.NumberTheory.Additive.AdditiveBasis.Basic
public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.Combinatorics.Additive.Schnirelmann
public import Mathlib.Combinatorics.Additive.DoublingConst
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Rify

/-!
# Ruzsa Expansion, Følner Density, and Additive Basis Bridge

This module unifies additive expansion inequalities, Ruzsa triangle and covering bounds,
Følner and upper Banach densities in abelian groups, difference-set syndeticity,
Schnirelmann density and additive basis orders, and Kneser full-group coverage.

## Main Results

1. **Additive expansion and Følner non-expansion**:
   - `Combinatorics.AdditiveExpansionInterop.HasAddExpansion`, iterated expansion
     `pow_mul_card_le_card_nsmul_add`, and Hall-type injective additive shifts
     `exists_injective_addShift_of_expansion`.
   - `folnerSeq_add_finset_card_div_tendsto_one` and `not_hasAddExpansion_of_isFolnerSeq`:
     no nonempty finite subset of an abelian group admitting a Følner sequence can expand
     every finite set by a factor strictly greater than `1`.
2. **Ruzsa triangle and covering bounds**:
   - `ruzsaTriangle_diffSet_sumSet_bridge`, `ruzsaTriangle_diffSet_le_of_doubling`,
     `ruzsaTriangle_addConst_subConst_bridge`, `ruzsaCovering_of_addConst_le`,
     `ruzsaCovering_bounded_doubling`, and `ruzsaCovering_add_self_bounded_doubling`.
3. **Translation invariance**:
   - `folnerUpperDensity_vadd`, `folnerUpperDensity_singleton_add`,
     `folnerUpperDensity_translation_invariant`, `upperBanachDensity_vadd`,
     and `upperBanachDensity_singleton_add`.
4. **Difference-set syndeticity and finite additive basis order**:
   - `exists_pairwiseDisjoint_card_le_inv_folnerUpperDensity`,
     `positiveFolnerDensity_diffSet_syndetic`, `positiveUpperBanachDensity_diffSet_syndetic`,
     `isAddBasis_of_isAddSyndeticSet_of_closure_eq_top`,
     `schnirelmann_basis_of_folnerSumset`, `schnirelmannDensity_le_folnerUpperDensity_natCast`,
     `isAddBasis_of_additive_isAdditiveBasis`, and `addBasisOrder_le_alm_of_basis_family`.
5. **Kneser and pigeonhole full-group coverage**:
   - `add_eq_univ_of_finset_card_sum_gt`, `kneser_stabilizer_dichotomy_of_fintype`,
     `add_eq_univ_of_fintype_folnerDensity_sum_gt_one`,
     `sub_eq_univ_of_folnerUpperDensity_gt_half`, and
     `sub_eq_univ_of_folnerDensity_sum_gt_one`.
6. **Non-vacuity and sharpness witnesses**:
   - Concrete witnesses in `ℤ` and `ZMod 4` establishing joint satisfiability and
     sharpness of the spanning, expansion, and density thresholds.

All results are proved under standard Lean axioms.
-/

public section

namespace Combinatorics.AdditiveExpansionInterop

open Filter Finset
open scoped Pointwise Topology Combinatorics.Additive

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using hfa.add hfs

/-! ### 1. Additive Expansion and Følner Non-Expansion Bridge -/

/-- A finite subset `D` of an additive monoid `G` has additive expansion factor `c` if
`c * #F ≤ #(D + F)` for every finite subset `F ⊆ G`. -/
def HasAddExpansion {G : Type*} [AddMonoid G] [DecidableEq G] (D : Finset G) (c : ℝ) : Prop :=
  ∀ F : Finset G, c * (#F : ℝ) ≤ (#(D + F) : ℝ)

/-- Definitional unfolding of `HasAddExpansion`. -/
theorem hasAddExpansion_def {G : Type*} [AddMonoid G] [DecidableEq G] (D : Finset G) (c : ℝ) :
    HasAddExpansion D c = ∀ F : Finset G, c * (#F : ℝ) ≤ (#(D + F) : ℝ) := by
  rfl

/-- Characterization of `HasAddExpansion`. -/
@[simp, grind =]
theorem hasAddExpansion_iff {G : Type*} [AddMonoid G] [DecidableEq G]
    {D : Finset G} {c : ℝ} :
    HasAddExpansion D c ↔ ∀ F : Finset G, c * (#F : ℝ) ≤ (#(D + F) : ℝ) := by
  rfl

/-- Monotonicity of additive expansion in the expanding set. -/
theorem HasAddExpansion.mono_set {G : Type*} [AddMonoid G] [DecidableEq G]
    {D₁ D₂ : Finset G} {c : ℝ} (h : HasAddExpansion D₁ c) (hD : D₁ ⊆ D₂) :
    HasAddExpansion D₂ c := by
  intro F
  refine le_trans (h F) ?_
  exact_mod_cast Finset.card_le_card (Finset.add_subset_add_right hD)

/-- Antitonicity of additive expansion in the expansion constant. -/
theorem HasAddExpansion.anti_factor {G : Type*} [AddMonoid G] [DecidableEq G]
    {D : Finset G} {c₁ c₂ : ℝ} (h : HasAddExpansion D c₂) (hc : c₁ ≤ c₂) :
    HasAddExpansion D c₁ := by
  intro F
  refine le_trans ?_ (h F)
  exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

private lemma map_ofAdd_smul {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) :
    A.map Multiplicative.ofAdd.toEmbedding • B.map Multiplicative.ofAdd.toEmbedding =
      (A + B).map Multiplicative.ofAdd.toEmbedding := by
  ext x
  simp only [Finset.mem_smul, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_add]
  constructor
  · rintro ⟨a', ⟨a, ha, rfl⟩, b', ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨Multiplicative.ofAdd a, ⟨a, ha, rfl⟩,
      Multiplicative.ofAdd b, ⟨b, hb, rfl⟩, rfl⟩

private lemma map_ofAdd_pow {G : Type*} [AddMonoid G] [DecidableEq G]
    (D : Finset G) :
    ∀ n : ℕ, (D.map Multiplicative.ofAdd.toEmbedding) ^ n =
      (n • D).map Multiplicative.ofAdd.toEmbedding
  | 0 => by
    ext x
    simp [Finset.mem_one]
  | n + 1 => by
    rw [pow_succ, map_ofAdd_pow D n, succ_nsmul]
    exact map_ofAdd_smul (n • D) D

/-- Iterated additive expansion: if `D` expands every finite set by `c ≥ 0`, then `n • D`
expands every finite set by `c ^ n`. -/
theorem pow_mul_card_le_card_nsmul_add {G : Type*} [AddMonoid G] [DecidableEq G]
    {D : Finset G} {c : ℝ} (hc : 0 ≤ c) (hD : HasAddExpansion D c) (n : ℕ) (F : Finset G) :
    c ^ n * (#F : ℝ) ≤ (#(n • D + F) : ℝ) := by
  let D' : Finset (Multiplicative G) := D.map Multiplicative.ofAdd.toEmbedding
  have hD' : ∀ F' : Finset (Multiplicative G), c * (#F' : ℝ) ≤ (#(D' • F') : ℝ) := by
    intro F'
    let F₀ : Finset G := F'.map Multiplicative.toAdd.toEmbedding
    have hF'eq : F' = F₀.map Multiplicative.ofAdd.toEmbedding := by
      ext x
      simp [F₀]
    have hcardF : #F' = #F₀ := by
      rw [hF'eq, Finset.card_map]
    have hcardDF : #(D' • F') = #(D + F₀) := by
      rw [hF'eq, map_ofAdd_smul, Finset.card_map]
    rw [hcardF, hcardDF]
    exact hD F₀
  have hpow := Finset.pow_mul_card_le_card_pow_smul hc hD' n
    (F.map Multiplicative.ofAdd.toEmbedding)
  rw [map_ofAdd_pow D n, map_ofAdd_smul, Finset.card_map, Finset.card_map] at hpow
  exact hpow

/-- Hall-type injective additive shift: if `k * #F ≤ #(D + F)` for every finite set `F`,
then there is an injection `j : G × Fin k → G` sending each `(g, i)` to `d + g` for some
`d ∈ D`. -/
theorem exists_injective_addShift_of_expansion {G : Type*} [AddMonoid G] [DecidableEq G]
    {D : Finset G} {k : ℕ} (hD : ∀ F : Finset G, k * #F ≤ #(D + F)) :
    ∃ j : G × Fin k → G, Function.Injective j ∧ ∀ p, ∃ d ∈ D, d + p.1 = j p := by
  let D' : Finset (Multiplicative G) := D.map Multiplicative.ofAdd.toEmbedding
  have hD' : ∀ F' : Finset (Multiplicative G), k * #F' ≤ #(D' • F') := by
    intro F'
    let F₀ : Finset G := F'.map Multiplicative.toAdd.toEmbedding
    have hF'eq : F' = F₀.map Multiplicative.ofAdd.toEmbedding := by
      ext x
      simp [F₀]
    have hcardF : #F' = #F₀ := by
      rw [hF'eq, Finset.card_map]
    have hcardDF : #(D' • F') = #(D + F₀) := by
      rw [hF'eq, map_ofAdd_smul, Finset.card_map]
    rw [hcardF, hcardDF]
    exact hD F₀
  obtain ⟨j', hj'inj, hj'mem⟩ :=
    Finset.exists_injective_of_mul_card_le_card_smul hD'
  refine ⟨fun p ↦ Multiplicative.toAdd (j' (Multiplicative.ofAdd p.1, p.2)), ?_, ?_⟩
  · intro p₁ p₂ h
    have h' := hj'inj (Multiplicative.toAdd.injective h)
    cases p₁
    cases p₂
    simp only [Prod.mk.injEq] at h' ⊢
    exact ⟨Multiplicative.ofAdd.injective h'.1, h'.2⟩
  · intro p
    obtain ⟨d', hd', hdp⟩ := hj'mem (Multiplicative.ofAdd p.1, p.2)
    simp only [D', Finset.mem_map, Equiv.toEmbedding_apply] at hd'
    obtain ⟨d, hd, rfl⟩ := hd'
    refine ⟨d, hd, ?_⟩
    have hadd := congrArg Multiplicative.toAdd hdp
    simpa using hadd

/-- An additive expansion factor of `D` is bounded above by the additive doubling constant
`σ[A, D]` for every nonempty finite set `A`. -/
theorem addExpansion_le_addConst {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A D : Finset G} {c : ℝ} (hD : HasAddExpansion D c) (hA : A.Nonempty) :
    c ≤ (σ[A, D] : ℝ) := by
  have hApos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
  rw [Finset.cast_addConst, le_div_iff₀ hApos]
  simpa [add_comm] using hD A

private lemma card_sdiff_image_add_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (d d₀ : G) :
    #(F.image (d + ·) \ F.image (d₀ + ·)) =
      #F - #(F ∩ F.image ((d - d₀) + ·)) := by
  have hbij : #(F.image (d + ·) \ F.image (d₀ + ·)) =
      #(F.image ((d - d₀) + ·) \ F) := by
    refine Finset.card_bij (fun x _ ↦ x - d₀) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_image] at hx ⊢
      rcases hx with ⟨⟨y, hy, rfl⟩, hnot⟩
      refine ⟨⟨y, hy, by abel⟩, ?_⟩
      intro hmem
      exact hnot ⟨d + y - d₀, hmem, by abel⟩
    · intro x₁ _ x₂ _ h
      exact sub_left_injective h
    · intro y hy
      simp only [Finset.mem_sdiff, Finset.mem_image] at hy ⊢
      rcases hy with ⟨⟨z, hz, rfl⟩, hnot⟩
      refine ⟨d₀ + (d - d₀ + z), ⟨⟨z, hz, by abel⟩, ?_⟩, by abel⟩
      rintro ⟨w, hw, hwEq⟩
      have hzw : w = d - d₀ + z := add_left_cancel hwEq
      exact hnot (hzw ▸ hw)
  rw [hbij]
  have hcard_img : #(F.image ((d - d₀) + ·)) = #F :=
    Finset.card_image_of_injective F (add_right_injective (d - d₀))
  have hsdiff := Finset.card_sdiff_add_card_inter (F.image ((d - d₀) + ·)) F
  rw [hcard_img, Finset.inter_comm] at hsdiff
  omega

/-- Along any Følner sequence `Φ` in an abelian group, adding a nonempty finite set `D`
leaves cardinalities asymptotically unchanged: `#(D + Φ N) / #(Φ N) → 1`. -/
theorem folnerSeq_add_finset_card_div_tendsto_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Φ : ℕ → Finset G} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    {D : Finset G} (hD : D.Nonempty) :
    Tendsto (fun N ↦ (#(D + Φ N) : ℝ) / (#(Φ N) : ℝ)) atTop (𝓝 1) := by
  obtain ⟨d₀, hd₀⟩ := hD
  have hΦcard := (AddCommGroup.isFolnerSeq_iff_card_inter_image.mp hΦ).2
  have hlow : ∀ N : ℕ, (1 : ℝ) ≤ (#(D + Φ N) : ℝ) / (#(Φ N) : ℝ) := by
    intro N
    have hpos : (0 : ℝ) < (#(Φ N) : ℝ) := by exact_mod_cast (hΦ.nonempty N).card_pos
    rw [le_div_iff₀ hpos, one_mul]
    have hsub : (Φ N).image (d₀ + ·) ⊆ D + Φ N := by
      intro x hx
      simp only [Finset.mem_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact Finset.add_mem_add hd₀ hy
    have hle : #((Φ N).image (d₀ + ·)) ≤ #(D + Φ N) := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (add_right_injective d₀)] at hle
    exact_mod_cast hle
  have hup : ∀ N : ℕ, (#(D + Φ N) : ℝ) / (#(Φ N) : ℝ) ≤
      1 + ∑ d ∈ D,
        (1 - (#(Φ N ∩ (Φ N).image ((d - d₀) + ·)) : ℝ) / (#(Φ N) : ℝ)) := by
    intro N
    have hpos : (0 : ℝ) < (#(Φ N) : ℝ) := by exact_mod_cast (hΦ.nonempty N).card_pos
    have hsub : D + Φ N ⊆ (Φ N).image (d₀ + ·) ∪
        D.biUnion (fun d ↦ (Φ N).image (d + ·) \ (Φ N).image (d₀ + ·)) := by
      intro x hx
      rw [Finset.mem_add] at hx
      rcases hx with ⟨d, hd, y, hy, rfl⟩
      by_cases hmem : d + y ∈ (Φ N).image (d₀ + ·)
      · exact Finset.mem_union_left _ hmem
      · refine Finset.mem_union_right _ ?_
        refine Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_sdiff.mpr ⟨?_, hmem⟩⟩
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hcard_le : #(D + Φ N) ≤ #(Φ N) +
        ∑ d ∈ D, (#(Φ N) - #(Φ N ∩ (Φ N).image ((d - d₀) + ·))) := by
      calc #(D + Φ N)
          ≤ #((Φ N).image (d₀ + ·) ∪
              D.biUnion (fun d ↦ (Φ N).image (d + ·) \ (Φ N).image (d₀ + ·))) :=
            Finset.card_le_card hsub
        _ ≤ #((Φ N).image (d₀ + ·)) +
              #(D.biUnion (fun d ↦ (Φ N).image (d + ·) \ (Φ N).image (d₀ + ·))) :=
            Finset.card_union_le _ _
        _ ≤ #(Φ N) + ∑ d ∈ D, #((Φ N).image (d + ·) \ (Φ N).image (d₀ + ·)) := by
            rw [Finset.card_image_of_injective _ (add_right_injective d₀)]
            exact Nat.add_le_add_left Finset.card_biUnion_le _
        _ = #(Φ N) + ∑ d ∈ D, (#(Φ N) - #(Φ N ∩ (Φ N).image ((d - d₀) + ·))) := by
            congr 1
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            exact card_sdiff_image_add_eq (Φ N) d d₀
    have hcast : (#(D + Φ N) : ℝ) ≤ (#(Φ N) : ℝ) +
        ∑ d ∈ D, ((#(Φ N) : ℝ) - (#(Φ N ∩ (Φ N).image ((d - d₀) + ·)) : ℝ)) := by
      have hcast0 : (#(D + Φ N) : ℝ) ≤ (#(Φ N) : ℝ) +
          ∑ d ∈ D, ((#(Φ N) - #(Φ N ∩ (Φ N).image ((d - d₀) + ·)) : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      refine le_trans hcast0 (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)]
    rw [div_le_iff₀ hpos]
    have hmul : (1 + ∑ d ∈ D,
          (1 - (#(Φ N ∩ (Φ N).image ((d - d₀) + ·)) : ℝ) / (#(Φ N) : ℝ))) * (#(Φ N) : ℝ) =
        (#(Φ N) : ℝ) +
          ∑ d ∈ D, ((#(Φ N) : ℝ) - (#(Φ N ∩ (Φ N).image ((d - d₀) + ·)) : ℝ)) := by
      rw [add_mul, one_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    linarith
  have htend_up : Tendsto
      (fun N ↦ 1 + ∑ d ∈ D,
        (1 - (#(Φ N ∩ (Φ N).image ((d - d₀) + ·)) : ℝ) / (#(Φ N) : ℝ)))
      atTop (𝓝 1) := by
    have hsum : Tendsto
        (fun N ↦ ∑ d ∈ D,
          (1 - (#(Φ N ∩ (Φ N).image ((d - d₀) + ·)) : ℝ) / (#(Φ N) : ℝ)))
        atTop (𝓝 (∑ _d ∈ D, (0 : ℝ))) := by
      refine tendsto_finset_sum_real D fun d _ ↦ ?_
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hΦcard (d - d₀))
      simpa using hsub
    simp only [Finset.sum_const_zero] at hsum
    simpa using tendsto_const_nhds.add hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_up hlow hup

/-- No nonempty finite subset of an abelian group admitting a Følner sequence can expand
every finite subset by a factor strictly exceeding `1`. -/
theorem not_hasAddExpansion_of_isFolnerSeq {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Φ : ℕ → Finset G} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    {D : Finset G} (hD : D.Nonempty) {c : ℝ} (hc : 1 < c) :
    ¬ HasAddExpansion D c := by
  intro hExp
  have hle : ∀ N : ℕ, c ≤ (#(D + Φ N) : ℝ) / (#(Φ N) : ℝ) := by
    intro N
    have hpos : (0 : ℝ) < (#(Φ N) : ℝ) := by exact_mod_cast (hΦ.nonempty N).card_pos
    rw [le_div_iff₀ hpos]
    exact hExp (Φ N)
  have hc1 : c ≤ 1 :=
    ge_of_tendsto (folnerSeq_add_finset_card_div_tendsto_one hΦ hD)
      (Filter.Eventually.of_forall hle)
  linarith

/-! ### 2. Ruzsa Triangle and Covering Inequalities from Small Doubling -/

/-- Combined Ruzsa triangle inequalities relating difference sets and sumsets in an abelian
group. -/
theorem ruzsaTriangle_diffSet_sumSet_bridge {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) :
    #(A - C) * #B ≤ #(A + B) * #(B + C) ∧
      #(A + C) * #B ≤ #(A - B) * #(B - C) := by
  constructor
  · simpa [add_comm B C] using Finset.ruzsa_triangle_inequality_sub_add_add A B C
  · exact Finset.ruzsa_triangle_inequality_add_sub_sub A B C

/-- Real-valued difference-set bound from two additive doubling bounds sharing a nonempty
anchor `B`. -/
theorem ruzsaTriangle_diffSet_le_of_doubling {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B C : Finset G} {K₁ K₂ : ℝ} (hB : B.Nonempty)
    (h₁ : (#(A + B) : ℝ) ≤ K₁ * (#B : ℝ))
    (h₂ : (#(B + C) : ℝ) ≤ K₂ * (#B : ℝ)) :
    (#(A - C) : ℝ) ≤ K₁ * K₂ * (#B : ℝ) := by
  have hBpos : (0 : ℝ) < (#B : ℝ) := by exact_mod_cast hB.card_pos
  have htri : (#(A - C) : ℝ) * (#B : ℝ) ≤ (#(A + B) : ℝ) * (#(B + C) : ℝ) := by
    exact_mod_cast (ruzsaTriangle_diffSet_sumSet_bridge A B C).1
  have hK₁ : 0 ≤ K₁ := by
    have hnn : (0 : ℝ) ≤ K₁ * (#B : ℝ) := le_trans (Nat.cast_nonneg _) h₁
    exact nonneg_of_mul_nonneg_left hnn hBpos
  have hprod : (#(A + B) : ℝ) * (#(B + C) : ℝ) ≤ (K₁ * (#B : ℝ)) * (K₂ * (#B : ℝ)) :=
    mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (mul_nonneg hK₁ hBpos.le)
  have hmul : (#(A - C) : ℝ) * (#B : ℝ) ≤ (K₁ * K₂ * (#B : ℝ)) * (#B : ℝ) := by
    calc (#(A - C) : ℝ) * (#B : ℝ)
        ≤ (#(A + B) : ℝ) * (#(B + C) : ℝ) := htri
      _ ≤ (K₁ * (#B : ℝ)) * (K₂ * (#B : ℝ)) := hprod
      _ = (K₁ * K₂ * (#B : ℝ)) * (#B : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hBpos

/-- Symmetric quadratic comparison between the additive doubling constant `σ[A]` and
difference constant `δ[A]`. -/
theorem ruzsaTriangle_addConst_subConst_bridge {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) :
    (δ[A] : ℝ) ≤ (σ[A] : ℝ) ^ 2 ∧ (σ[A] : ℝ) ≤ (δ[A] : ℝ) ^ 2 := by
  constructor
  · exact_mod_cast Finset.subConst_le_addConst_sq (A := A)
  · exact_mod_cast Finset.addConst_le_subConst_sq (A := A)

/-- Ruzsa covering lemma stated via the additive doubling constant `σ[A, B]`. -/
theorem ruzsaCovering_of_addConst_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {K : ℝ} (hA : A.Nonempty) (hK : (σ[A, B] : ℝ) ≤ K) :
    ∃ F ⊆ B, (#F : ℝ) ≤ K ∧ B ⊆ F + (A - A) := by
  have hcard : (#(B + A) : ℝ) ≤ K * (#A : ℝ) := by
    rw [add_comm B A, ← Finset.cast_addConst_mul_card (𝕜 := ℝ) A B]
    exact mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
  exact Finset.ruzsa_covering_add hA hcard

private lemma nsmul_sub_nsmul_add_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (m n : ℕ) :
    (m • A - n • A) + A = (m + 1) • A - n • A := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm, ← succ_nsmul]

/-- Plünnecke–Ruzsa covering bound for iterated sum-difference sets `m • A - n • A` of a
set with bounded doubling. -/
theorem ruzsaCovering_bounded_doubling {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) (m n : ℕ) :
    ∃ F ⊆ m • A - n • A, (#F : ℝ) ≤ K ^ (m + n + 1) ∧ m • A - n • A ⊆ F + (A - A) := by
  have hApos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
  have hratio : (#(A + A) : ℝ) / (#A : ℝ) ≤ K := (div_le_iff₀ hApos).2 hK
  have hprQ := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A (m + 1) n
  have hprR : (#((m + 1) • A - n • A) : ℝ) ≤
      ((#(A + A) : ℝ) / (#A : ℝ)) ^ (m + 1 + n) * (#A : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hprQ
    simpa [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using hcast
  have hpow : ((#(A + A) : ℝ) / (#A : ℝ)) ^ (m + n + 1) ≤ K ^ (m + n + 1) :=
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hratio (m + n + 1)
  have hbound : (#((m • A - n • A) + A) : ℝ) ≤ K ^ (m + n + 1) * (#A : ℝ) := by
    rw [nsmul_sub_nsmul_add_eq]
    have hexp : m + 1 + n = m + n + 1 := by omega
    rw [hexp] at hprR
    exact le_trans hprR (mul_le_mul_of_nonneg_right hpow hApos.le)
  exact Finset.ruzsa_covering_add hA hbound

/-- Cubic Ruzsa covering bound for `A + A` under a doubling constant `K`. -/
theorem ruzsaCovering_add_self_bounded_doubling {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) :
    ∃ F ⊆ A + A, (#F : ℝ) ≤ K ^ 3 ∧ A + A ⊆ F + (A - A) := by
  have h := ruzsaCovering_bounded_doubling hA hK 2 0
  simpa [two_nsmul, zero_nsmul] using h

/-! ### 3. Translation Invariance of Følner and Upper Banach Densities -/

private lemma vadd_eq_image_add_left {G : Type*} [AddCommGroup G] (g : G) (A : Set G) :
    g +ᵥ A = (g + ·) '' A := by
  ext x
  simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]

private lemma singleton_add_eq_image_add_left {G : Type*} [AddCommGroup G] (g : G) (A : Set G) :
    ({g} : Set G) + A = (g + ·) '' A := by
  ext x
  simp

/-- Left pointwise translation `g +ᵥ A` preserves Følner upper density. -/
theorem folnerUpperDensity_vadd {G : Type*} [AddCommGroup G]
    {Φ : ℕ → Finset G} (hΦ : AddCommGroup.IsFolnerSeq Φ) (g : G) (A : Set G) :
    AddCommGroup.folnerUpperDensity Φ (g +ᵥ A) = AddCommGroup.folnerUpperDensity Φ A := by
  rw [vadd_eq_image_add_left]
  exact hΦ.folnerUpperDensity_image_add_left g A

/-- Singleton sumset translation `{g} + A` preserves Følner upper density. -/
theorem folnerUpperDensity_singleton_add {G : Type*} [AddCommGroup G]
    {Φ : ℕ → Finset G} (hΦ : AddCommGroup.IsFolnerSeq Φ) (g : G) (A : Set G) :
    AddCommGroup.folnerUpperDensity Φ ({g} + A) = AddCommGroup.folnerUpperDensity Φ A := by
  rw [singleton_add_eq_image_add_left]
  exact hΦ.folnerUpperDensity_image_add_left g A

/-- Combined translation invariance of Følner upper density under `g +ᵥ A`, `(· + g) '' A`,
and `{g} + A`. -/
theorem folnerUpperDensity_translation_invariant {G : Type*} [AddCommGroup G]
    {Φ : ℕ → Finset G} (hΦ : AddCommGroup.IsFolnerSeq Φ) (g : G) (A : Set G) :
    AddCommGroup.folnerUpperDensity Φ (g +ᵥ A) = AddCommGroup.folnerUpperDensity Φ A ∧
      AddCommGroup.folnerUpperDensity Φ ((· + g) '' A) = AddCommGroup.folnerUpperDensity Φ A ∧
      AddCommGroup.folnerUpperDensity Φ ({g} + A) = AddCommGroup.folnerUpperDensity Φ A := by
  refine ⟨folnerUpperDensity_vadd hΦ g A, ?_, folnerUpperDensity_singleton_add hΦ g A⟩
  have hcomm : (· + g) '' A = (g + ·) '' A := by
    ext x
    simp [add_comm]
  rw [hcomm]
  exact hΦ.folnerUpperDensity_image_add_left g A

/-- Left pointwise translation `g +ᵥ A` preserves upper Banach density. -/
theorem upperBanachDensity_vadd {G : Type*} [AddCommGroup G] (g : G) (A : Set G) :
    AddCommGroup.upperBanachDensity (g +ᵥ A) = AddCommGroup.upperBanachDensity A := by
  rw [vadd_eq_image_add_left]
  exact AddCommGroup.upperBanachDensity_image_add_left g A

/-- Singleton sumset translation `{g} + A` preserves upper Banach density. -/
theorem upperBanachDensity_singleton_add {G : Type*} [AddCommGroup G] (g : G) (A : Set G) :
    AddCommGroup.upperBanachDensity ({g} + A) = AddCommGroup.upperBanachDensity A := by
  rw [singleton_add_eq_image_add_left]
  exact AddCommGroup.upperBanachDensity_image_add_left g A

/-! ### 4. Følner–Jin Difference-Set Syndeticity and Finite Additive Basis Order -/

private lemma folnerRelDensity_biUnion_eq_sum {α : Type*} {ι : Type*}
    (F : Finset α) (s : Finset ι) (f : ι → Set α)
    (hpd : (s : Set ι).PairwiseDisjoint f) :
    AddCommGroup.folnerRelDensity F (⋃ i ∈ s, f i) =
      ∑ i ∈ s, AddCommGroup.folnerRelDensity F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [AddCommGroup.folnerRelDensity_empty]
  | @insert a s ha ih =>
    have hpd' : (s : Set ι).PairwiseDisjoint f :=
      hpd.subset (by simp)
    have hdisj : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hpd (by simp) (by simp [hi]) (fun h ↦ ha (h ▸ hi))
    have hcard : (((f a ∪ ⋃ i ∈ s, f i) ∩ (F : Set α)).ncard : ℝ) =
        ((f a ∩ (F : Set α)).ncard : ℝ) +
          (((⋃ i ∈ s, f i) ∩ (F : Set α)).ncard : ℝ) := by
      have hset : (f a ∪ ⋃ i ∈ s, f i) ∩ (F : Set α) =
          (f a ∩ (F : Set α)) ∪ ((⋃ i ∈ s, f i) ∩ (F : Set α)) :=
        Set.union_inter_distrib_right _ _ _
      rw [hset, Set.ncard_union_eq (hdisj.mono Set.inter_subset_left Set.inter_subset_left)
        (F.finite_toSet.subset Set.inter_subset_right)
        (F.finite_toSet.subset Set.inter_subset_right)]
      exact Nat.cast_add _ _
    have hstep : AddCommGroup.folnerRelDensity F (f a ∪ ⋃ i ∈ s, f i) =
        AddCommGroup.folnerRelDensity F (f a) +
          AddCommGroup.folnerRelDensity F (⋃ i ∈ s, f i) := by
      simp only [AddCommGroup.folnerRelDensity_def, hcard, add_div]
    rw [Finset.sum_insert ha, ← ih hpd']
    have hunion : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x
      simp
    rw [hunion, hstep]

private lemma folnerRelDensity_union_eq_of_disjoint {α : Type*}
    (F : Finset α) {A B : Set α} (hAB : Disjoint A B) :
    AddCommGroup.folnerRelDensity F (A ∪ B) =
      AddCommGroup.folnerRelDensity F A + AddCommGroup.folnerRelDensity F B := by
  have hset : (A ∪ B) ∩ (F : Set α) = (A ∩ (F : Set α)) ∪ (B ∩ (F : Set α)) :=
    Set.union_inter_distrib_right _ _ _
  simp only [AddCommGroup.folnerRelDensity_def, hset]
  rw [Set.ncard_union_eq (hAB.mono Set.inter_subset_left Set.inter_subset_left)
    (F.finite_toSet.subset Set.inter_subset_right)
    (F.finite_toSet.subset Set.inter_subset_right), Nat.cast_add, add_div]

/-- A finite family `F` of pairwise disjoint left translates of `A` satisfies
`#F * d̄_Φ(A) ≤ 1` along any Følner sequence `Φ`. -/
theorem exists_pairwiseDisjoint_card_le_inv_folnerUpperDensity {G : Type*} [AddCommGroup G]
    {Φ : ℕ → Finset G} (hΦ : AddCommGroup.IsFolnerSeq Φ) {A : Set G}
    (F : Finset G) (hpd : (F : Set G).PairwiseDisjoint (fun f ↦ (f + ·) '' A)) :
    (#F : ℝ) * AddCommGroup.folnerUpperDensity Φ A ≤ 1 := by
  by_cases hF : F = ∅
  · subst hF
    simp
  have hFpos : (0 : ℝ) < (#F : ℝ) := by
    exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr hF).card_pos
  have htend : Tendsto
      (fun N ↦ ∑ f ∈ F,
        (AddCommGroup.folnerRelDensity (Φ N) ((f + ·) '' A) -
          AddCommGroup.folnerRelDensity (Φ N) A))
      atTop (𝓝 0) := by
    have hsum := tendsto_finset_sum_real F fun f _ ↦
      hΦ.tendsto_folnerRelDensity_image_add_left_sub A f
    simpa using hsum
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hev : ∀ᶠ N in atTop,
      -δ ≤ ∑ f ∈ F,
        (AddCommGroup.folnerRelDensity (Φ N) ((f + ·) '' A) -
          AddCommGroup.folnerRelDensity (Φ N) A) := by
    have hball := (Metric.tendsto_atTop.mp htend) δ hδ
    rw [Filter.eventually_atTop]
    rcases hball with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hdist := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    exact hdist.1.le
  have hev_le : ∀ᶠ N in atTop,
      AddCommGroup.folnerRelDensity (Φ N) A ≤ (1 + δ) / (#F : ℝ) := by
    filter_upwards [hev] with N hN
    have hsum_le : ∑ f ∈ F, AddCommGroup.folnerRelDensity (Φ N) ((f + ·) '' A) ≤ 1 := by
      rw [← folnerRelDensity_biUnion_eq_sum (Φ N) F (fun f ↦ (f + ·) '' A) hpd]
      exact AddCommGroup.folnerRelDensity_le_one (Φ N) _
    have hsplit : ∑ f ∈ F, AddCommGroup.folnerRelDensity (Φ N) ((f + ·) '' A) =
        (#F : ℝ) * AddCommGroup.folnerRelDensity (Φ N) A +
          ∑ f ∈ F,
            (AddCommGroup.folnerRelDensity (Φ N) ((f + ·) '' A) -
              AddCommGroup.folnerRelDensity (Φ N) A) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [le_div_iff₀ hFpos]
    linarith
  have hup := AddCommGroup.folnerUpperDensity_le_of_eventually hev_le
  rw [le_div_iff₀ hFpos] at hup
  linarith

/-- Positive Følner upper density implies that the difference set `A - A` is syndetic,
with a finite shift set of size at most `1 / d̄_Φ(A)`. -/
theorem positiveFolnerDensity_diffSet_syndetic {G : Type*} [AddCommGroup G]
    {Φ : ℕ → Finset G} (hΦ : AddCommGroup.IsFolnerSeq Φ) {A : Set G}
    (hA : 0 < AddCommGroup.folnerUpperDensity Φ A) :
    Set.IsAddSyndeticSet (A - A) ∧
      ∃ F : Finset G, (#F : ℝ) ≤ 1 / AddCommGroup.folnerUpperDensity Φ A ∧
        ∀ s : G, ∃ t ∈ F, t + s ∈ A - A := by
  classical
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, AddCommGroup.folnerUpperDensity_empty] at hA
    exact lt_irrefl _ hA
  let d : ℝ := AddCommGroup.folnerUpperDensity Φ A
  let M : ℕ := Nat.floor (1 / d)
  let P : ℕ → Prop := fun n ↦
    ∃ F : Finset G, #F = n ∧ (F : Set G).PairwiseDisjoint (fun f ↦ (f + ·) '' A)
  have hbound : ∀ n, P n → n ≤ M := by
    rintro n ⟨F, rfl, hpd⟩
    have hmul := exists_pairwiseDisjoint_card_le_inv_folnerUpperDensity hΦ F hpd
    have hdiv : (#F : ℝ) ≤ 1 / d := (le_div_iff₀ hA).2 hmul
    exact Nat.le_floor hdiv
  have hP0 : P 0 := ⟨∅, rfl, by simp⟩
  let m : ℕ := Nat.findGreatest P M
  have hPm : P m := Nat.findGreatest_spec (Nat.zero_le M) hP0
  obtain ⟨F₀, hF₀card, hF₀pd⟩ := hPm
  have hF₀size : (#F₀ : ℝ) ≤ 1 / d :=
    (le_div_iff₀ hA).2 (exists_pairwiseDisjoint_card_le_inv_folnerUpperDensity hΦ F₀ hF₀pd)
  have hcov : ∀ s : G, ∃ t ∈ F₀, t + s ∈ A - A := by
    intro s
    by_contra hno
    push Not at hno
    have hdisj : ∀ t ∈ F₀, Disjoint ((t + ·) '' A) (((-s) + ·) '' A) := by
      intro t ht
      rw [Set.disjoint_left]
      rintro x ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, hEq⟩
      have hts : t + s = a₂ - a₁ := by
        have h1 : t + a₁ = -s + a₂ := hEq.symm
        calc t + s = (t + a₁) - a₁ + s := by abel
          _ = (-s + a₂) - a₁ + s := by rw [h1]
          _ = a₂ - a₁ := by abel
      exact hno t ht (hts ▸ Set.sub_mem_sub ha₂ ha₁)
    have hnotmem : -s ∉ F₀ := by
      intro hmem
      have hdself := hdisj (-s) hmem
      obtain ⟨a, ha⟩ := hAne
      exact Set.disjoint_left.mp hdself ⟨a, ha, rfl⟩ ⟨a, ha, rfl⟩
    let F₁ : Finset G := insert (-s) F₀
    have hF₁card : #F₁ = m + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem, hF₀card]
    have hF₁pd : (F₁ : Set G).PairwiseDisjoint (fun f ↦ (f + ·) '' A) := by
      rw [Finset.coe_insert]
      refine hF₀pd.insert fun t ht _ ↦ (hdisj t ht).symm
    have hPsucc : P (m + 1) := ⟨F₁, hF₁card, hF₁pd⟩
    have hleM : m + 1 ≤ M := hbound (m + 1) hPsucc
    have hnotP := Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hleM
    exact hnotP hPsucc
  exact ⟨Set.isAddSyndeticSet_iff.mpr ⟨F₀, hcov⟩, ⟨F₀, hF₀size, hcov⟩⟩

/-- Positive upper Banach density implies that the difference set `A - A` is syndetic. -/
theorem positiveUpperBanachDensity_diffSet_syndetic {G : Type*} [AddCommGroup G]
    {A : Set G} (hA : 0 < AddCommGroup.upperBanachDensity A) :
    Set.IsAddSyndeticSet (A - A) := by
  obtain ⟨Φ, hΦ, hpos⟩ := (AddCommGroup.upperBanachDensity_pos_iff A).mp hA
  exact (positiveFolnerDensity_diffSet_syndetic hΦ hpos).1

private lemma mem_exists_nsmul_of_mem_closure {G : Type*} [AddCommGroup G]
    {S : Set G} {x : G} (hx : x ∈ AddSubmonoid.closure S) :
    ∃ k : ℕ, x ∈ k • S := by
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hx
  · intro s hs
    exact ⟨1, by simpa using hs⟩
  · exact ⟨0, by simp [Set.mem_zero]⟩
  · rintro y z _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    rw [add_nsmul]
    exact Set.add_mem_add hk₁ hk₂

/-- Any syndetic subset `S` of an abelian group containing `0` and generating the group as
an additive submonoid is a finite-order additive basis. -/
theorem isAddBasis_of_isAddSyndeticSet_of_closure_eq_top {G : Type*} [AddCommGroup G]
    {S : Set G} (h0 : (0 : G) ∈ S) (hsyn : Set.IsAddSyndeticSet S)
    (hspan : AddSubmonoid.closure S = ⊤) :
    PaperLib.Set.IsAddBasis S := by
  obtain ⟨F, hF⟩ := Set.isAddSyndeticSet_iff.mp hsyn
  have hrep : ∀ t : G, ∃ k : ℕ, -t ∈ k • S := fun t ↦
    mem_exists_nsmul_of_mem_closure (hspan.symm ▸ AddSubmonoid.mem_top (-t))
  choose k hk using hrep
  let K : ℕ := F.sup k
  rw [PaperLib.Set.isAddBasis_iff]
  refine ⟨K + 1, Nat.succ_pos K, fun x ↦ ?_⟩
  obtain ⟨t, htF, hts⟩ := hF x
  have hkt : k t ≤ K := Finset.le_sup (f := k) htF
  have hneg : -t ∈ K • S := PaperLib.Set.nsmul_subset_nsmul_of_zero_mem h0 hkt (hk t)
  have hx : x = -t + (t + x) := by abel
  rw [hx, succ_nsmul]
  exact Set.add_mem_add hneg hts

private lemma addSubmonoid_closure_diffSet_eq_top {G : Type*} [AddCommGroup G]
    {A : Set G} (hspan : AddSubgroup.closure (A - A) = ⊤) :
    AddSubmonoid.closure (A - A) = ⊤ := by
  have hneg : ∀ x ∈ AddSubmonoid.closure (A - A), -x ∈ AddSubmonoid.closure (A - A) := by
    intro x hx
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hx
    · intro y hy
      rcases Set.mem_sub.mp hy with ⟨a, ha, b, hb, rfl⟩
      have hsym : -(a - b) = b - a := by abel
      rw [hsym]
      exact AddSubmonoid.subset_closure (Set.sub_mem_sub hb ha)
    · simp
    · intro y z _ _ hy hz
      rw [neg_add]
      exact AddSubmonoid.add_mem _ hy hz
  let H : AddSubgroup G :=
    { toAddSubmonoid := AddSubmonoid.closure (A - A)
      neg_mem' := fun hx ↦ hneg _ hx }
  have hsub : AddSubgroup.closure (A - A) ≤ H := by
    rw [AddSubgroup.closure_le]
    intro x hx
    exact AddSubmonoid.subset_closure hx
  rw [hspan] at hsub
  rw [eq_top_iff]
  intro x _
  exact hsub (AddSubgroup.mem_top x)

/-- If `A` has positive Følner upper density and `A - A` generates `G` as an additive
subgroup, then `A - A` is an additive basis of finite order. -/
theorem schnirelmann_basis_of_folnerSumset {G : Type*} [AddCommGroup G]
    {Φ : ℕ → Finset G} (hΦ : AddCommGroup.IsFolnerSeq Φ) {A : Set G}
    (hA : 0 < AddCommGroup.folnerUpperDensity Φ A)
    (hspan : AddSubgroup.closure (A - A) = ⊤) :
    PaperLib.Set.IsAddBasis (A - A) := by
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, AddCommGroup.folnerUpperDensity_empty] at hA
    exact lt_irrefl _ hA
  obtain ⟨a, ha⟩ := hAne
  have h0 : (0 : G) ∈ A - A := by
    simpa [sub_self] using Set.sub_mem_sub ha ha
  have hsyn : Set.IsAddSyndeticSet (A - A) :=
    (positiveFolnerDensity_diffSet_syndetic hΦ hA).1
  have hmon : AddSubmonoid.closure (A - A) = ⊤ :=
    addSubmonoid_closure_diffSet_eq_top hspan
  exact isAddBasis_of_isAddSyndeticSet_of_closure_eq_top h0 hsyn hmon

/-- The standard Følner sequence `{1, …, N + 1} ⊆ ℤ` obtained by embedding `Finset.Ioc 0 (N + 1)`
into `ℤ`. -/
def natIocFolnerSeq (N : ℕ) : Finset ℤ :=
  (Finset.Ioc 0 (N + 1)).image Int.ofNat

/-- Definitional unfolding of `natIocFolnerSeq`. -/
theorem natIocFolnerSeq_def :
    natIocFolnerSeq = fun N ↦ (Finset.Ioc 0 (N + 1)).image Int.ofNat := by
  rfl

/-- Evaluation of `natIocFolnerSeq` at `N`. -/
@[simp, grind =]
theorem natIocFolnerSeq_apply (N : ℕ) :
    natIocFolnerSeq N = (Finset.Ioc 0 (N + 1)).image Int.ofNat := by
  rfl

private lemma card_natIocFolnerSeq (N : ℕ) : #(natIocFolnerSeq N) = N + 1 := by
  rw [natIocFolnerSeq_apply, Finset.card_image_of_injective _ Int.ofNat_injective,
    Nat.card_Ioc, Nat.sub_zero]

/-- `natIocFolnerSeq` is a Følner sequence in `ℤ`. -/
theorem isFolnerSeq_natIocFolnerSeq : AddCommGroup.IsFolnerSeq natIocFolnerSeq := by
  rw [AddCommGroup.isFolnerSeq_iff_card_inter_image]
  refine ⟨fun N ↦ ?_, fun g ↦ ?_⟩
  · refine ⟨(1 : ℤ), ?_⟩
    rw [natIocFolnerSeq_apply, Finset.mem_image]
    exact ⟨1, Finset.mem_Ioc.mpr ⟨Nat.zero_lt_one, Nat.succ_le_succ (Nat.zero_le N)⟩, rfl⟩
  · let k : ℕ := g.natAbs
    have hlow : ∀ᶠ N in atTop,
        1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤
          (#(natIocFolnerSeq N ∩ (natIocFolnerSeq N).image (g + ·)) : ℝ) /
            (#(natIocFolnerSeq N) : ℝ) := by
      rw [Filter.eventually_atTop]
      refine ⟨k, fun N hNk ↦ ?_⟩
      have hcard_le : N + 1 - k ≤ #(natIocFolnerSeq N ∩ (natIocFolnerSeq N).image (g + ·)) := by
        rcases Int.natAbs_eq g with hg | hg
        · have hsub : (Finset.Ioc 0 (N + 1 - k)).image (fun m : ℕ ↦ (m : ℤ) + (k : ℤ)) ⊆
              natIocFolnerSeq N ∩ (natIocFolnerSeq N).image (g + ·) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
            rcases Finset.mem_Ioc.mp hm with ⟨hm0, hmle⟩
            refine Finset.mem_inter.mpr ⟨?_, ?_⟩
            · rw [natIocFolnerSeq_apply, Finset.mem_image]
              refine ⟨m + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
              simp [Int.ofNat_eq_natCast]
            · rw [Finset.mem_image]
              refine ⟨Int.ofNat m, ?_, ?_⟩
              · rw [natIocFolnerSeq_apply, Finset.mem_image]
                exact ⟨m, Finset.mem_Ioc.mpr ⟨hm0, by omega⟩, rfl⟩
              · change g + (m : ℤ) = (m : ℤ) + (k : ℤ)
                have hgk : g = (k : ℤ) := hg
                rw [hgk, add_comm]
          have hinj : Function.Injective (fun m : ℕ ↦ (m : ℤ) + (k : ℤ)) := by
            intro a b h
            exact Int.ofNat.inj (add_right_cancel h)
          calc N + 1 - k
              = #(Finset.Ioc 0 (N + 1 - k)) := by rw [Nat.card_Ioc, Nat.sub_zero]
            _ = #((Finset.Ioc 0 (N + 1 - k)).image (fun m : ℕ ↦ (m : ℤ) + (k : ℤ))) :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ #(natIocFolnerSeq N ∩ (natIocFolnerSeq N).image (g + ·)) :=
                Finset.card_le_card hsub
        · have hsub : (Finset.Ioc k (N + 1)).image (fun m : ℕ ↦ (m : ℤ) - (k : ℤ)) ⊆
              natIocFolnerSeq N ∩ (natIocFolnerSeq N).image (g + ·) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
            rcases Finset.mem_Ioc.mp hm with ⟨hmgt, hmle⟩
            refine Finset.mem_inter.mpr ⟨?_, ?_⟩
            · rw [natIocFolnerSeq_apply, Finset.mem_image]
              refine ⟨m - k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
              simp only [Int.ofNat_eq_natCast]
              omega
            · rw [Finset.mem_image]
              refine ⟨Int.ofNat m, ?_, ?_⟩
              · rw [natIocFolnerSeq_apply, Finset.mem_image]
                exact ⟨m, Finset.mem_Ioc.mpr ⟨by omega, hmle⟩, rfl⟩
              · change g + (m : ℤ) = (m : ℤ) - (k : ℤ)
                have hgk : g = -(k : ℤ) := hg
                rw [hgk]
                ring
          have hinj : Function.Injective (fun m : ℕ ↦ (m : ℤ) - (k : ℤ)) := by
            intro a b h
            exact Int.ofNat.inj (sub_left_injective h)
          calc N + 1 - k
              = #(Finset.Ioc k (N + 1)) := (Nat.card_Ioc k (N + 1)).symm
            _ = #((Finset.Ioc k (N + 1)).image (fun m : ℕ ↦ (m : ℤ) - (k : ℤ))) :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ #(natIocFolnerSeq N ∩ (natIocFolnerSeq N).image (g + ·)) :=
                Finset.card_le_card hsub
      rw [card_natIocFolnerSeq]
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hcast : ((N + 1 : ℕ) : ℝ) - (k : ℝ) ≤
          (#(natIocFolnerSeq N ∩ (natIocFolnerSeq N).image (g + ·)) : ℝ) := by
        have h1 : ((N + 1 - k : ℕ) : ℝ) ≤
            (#(natIocFolnerSeq N ∩ (natIocFolnerSeq N).image (g + ·)) : ℝ) := by
          exact_mod_cast hcard_le
        rwa [Nat.cast_sub (by omega)] at h1
      calc 1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ)
          = (((N + 1 : ℕ) : ℝ) - (k : ℝ)) / ((N + 1 : ℕ) : ℝ) := by
              rw [sub_div, div_self hpos.ne']
        _ ≤ (#(natIocFolnerSeq N ∩ (natIocFolnerSeq N).image (g + ·)) : ℝ) /
              ((N + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hcast hpos.le
    have hup : ∀ᶠ N in atTop,
        (#(natIocFolnerSeq N ∩ (natIocFolnerSeq N).image (g + ·)) : ℝ) /
          (#(natIocFolnerSeq N) : ℝ) ≤ 1 := by
      refine Filter.Eventually.of_forall fun N ↦ ?_
      have hpos : (0 : ℝ) < (#(natIocFolnerSeq N) : ℝ) := by
        rw [card_natIocFolnerSeq]
        positivity
      rw [div_le_one hpos]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have htend_low : Tendsto (fun N : ℕ ↦ 1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun N : ℕ ↦ (k : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).comp (tendsto_add_atTop_nat 1)
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hdiv
      simpa using hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlow hup

/-- Schnirelmann density of `A ⊆ ℕ` is bounded above by the Følner upper density of its
canonical image `Int.ofNat '' A ⊆ ℤ` along `natIocFolnerSeq`. -/
theorem schnirelmannDensity_le_folnerUpperDensity_natCast (A : Set ℕ)
    [DecidablePred (· ∈ A)] :
    schnirelmannDensity A ≤
      AddCommGroup.folnerUpperDensity natIocFolnerSeq (Int.ofNat '' A) := by
  rw [← Set.familyDensity_schnirelmannFamily A, AddCommGroup.folnerUpperDensity_def]
  have hle : ∀ N : ℕ, Set.familyDensity Set.schnirelmannFamily A ≤
      AddCommGroup.folnerRelDensity (natIocFolnerSeq N) (Int.ofNat '' A) := by
    intro N
    have hmem : Set.Ioc 0 (N + 1) ∈ Set.schnirelmannFamily :=
      Set.Ioc_mem_schnirelmannFamily (Nat.succ_pos N)
    have hfam := Set.familyDensity_le_div (A := A) hmem
    have hset : (Int.ofNat '' A) ∩ (natIocFolnerSeq N : Set ℤ) =
        Int.ofNat '' (A ∩ Set.Ioc 0 (N + 1)) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, natIocFolnerSeq_apply,
        Finset.mem_image, Finset.mem_Ioc, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
        have hab : b = a := Int.ofNat_injective hba
        subst hab
        exact ⟨b, ⟨ha, hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, haI⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, ⟨a, haI, rfl⟩⟩
    have hncard_num : ((Int.ofNat '' A) ∩ (natIocFolnerSeq N : Set ℤ)).ncard =
        (A ∩ Set.Ioc 0 (N + 1)).ncard := by
      rw [hset, Set.ncard_image_of_injective _ Int.ofNat_injective]
    have hncard_den : (natIocFolnerSeq N).card = (Set.Ioc 0 (N + 1)).ncard := by
      rw [card_natIocFolnerSeq, ← Finset.coe_Ioc, Set.ncard_coe_finset,
        Nat.card_Ioc, Nat.sub_zero]
    rw [AddCommGroup.folnerRelDensity_def, hncard_num, hncard_den]
    exact hfam
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N ↦ AddCommGroup.folnerRelDensity (natIocFolnerSeq N) (Int.ofNat '' A)) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N ↦
      AddCommGroup.folnerRelDensity_le_one _ _)⟩
  exact Filter.le_limsup_of_le hbdd fun b hb ↦ by
    obtain ⟨N, hN⟩ := (hb.and (Filter.Eventually.of_forall hle)).exists
    exact le_trans hN.2 hN.1

private lemma multiset_sum_mem_card_nsmul {M : Type*} [AddCommMonoid M]
    {A : Set M} :
    ∀ S : Multiset M, (∀ x ∈ S, x ∈ A) → S.sum ∈ S.card • A := by
  intro S
  induction S using Multiset.induction_on with
  | empty =>
    intro _
    simp [Set.mem_zero]
  | @cons a s ih =>
    intro hmem
    have ha : a ∈ A := hmem a (Multiset.mem_cons_self a s)
    have hs : s.sum ∈ s.card • A :=
      ih fun x hx ↦ hmem x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, Multiset.card_cons, succ_nsmul, add_comm a s.sum]
    exact Set.add_mem_add hs ha

/-- Bridge from multiset additive bases (`Additive.IsAdditiveBasis`) to set additive bases
(`PaperLib.Set.IsAddBasis`) with an explicit order bound
`PaperLib.Set.addBasisOrder A ≤ max 1 B.card`. -/
theorem isAddBasis_of_additive_isAdditiveBasis {M : Type*} [AddCommMonoid M]
    {B : Multiset M} {A : Set M} (hB : Additive.IsAdditiveBasis B)
    (h0 : (0 : M) ∈ A) (hBA : ∀ x ∈ B, x ∈ A) :
    PaperLib.Set.IsAddBasis A ∧ PaperLib.Set.addBasisOrder A ≤ max 1 B.card := by
  have hcov : (max 1 B.card) • A = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨S, hSB, rfl⟩ := (Additive.isAdditiveBasis_iff B).mp hB x
    have hSmem : S.sum ∈ S.card • A :=
      multiset_sum_mem_card_nsmul S fun y hy ↦ hBA y (Multiset.mem_of_le hSB hy)
    have hle : S.card ≤ max 1 B.card :=
      le_trans (Multiset.card_le_card hSB) (le_max_right 1 B.card)
    exact PaperLib.Set.nsmul_subset_nsmul_of_zero_mem h0 hle hSmem
  have hpos : 0 < max 1 B.card := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 B.card)
  refine ⟨?_, PaperLib.Set.addBasisOrder_le hpos hcov⟩
  rw [PaperLib.Set.isAddBasis_def]
  exact ⟨max 1 B.card, hpos, hcov⟩

/-- Bridge from Alon–Linial–Meshulam basis families over `ZMod p` to `PaperLib.Set.IsAddBasis` and
`PaperLib.Set.addBasisOrder`: the union of `m ≥ additiveBasisNum p d` bases (together with `0`) is
an additive basis of order at most `(⌊(p - 1) log d⌋ + (p - 1)) * d`. -/
theorem addBasisOrder_le_alm_of_basis_family {p d m : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {V : Type*} [AddCommMonoid V] [Module (ZMod p) V]
    (B : Fin m → Module.Basis (Fin d) (ZMod p) V)
    (hm : Additive.additiveBasisNum p d ≤ m) :
    let S : Set V := insert 0 (Set.range fun q : Fin m × Fin d ↦ B q.1 q.2)
    PaperLib.Set.IsAddBasis S ∧
      PaperLib.Set.addBasisOrder S ≤ (Nat.floor ((p - 1 : ℝ) * Real.log d) + (p - 1)) * d := by
  intro S
  let k : ℕ := Additive.additiveBasisNum p d
  let B' : Fin k → Module.Basis (Fin d) (ZMod p) V := fun i ↦ B (Fin.castLE hm i)
  let M : Multiset V := Finset.univ.val.bind fun i : Fin k ↦ Finset.univ.val.map (B' i)
  have hM : Additive.IsAdditiveBasis M :=
    Additive.isAdditiveBasis_of_basis_family B' le_rfl
  have h0 : (0 : V) ∈ S := Set.mem_insert 0 _
  have hMS : ∀ v ∈ M, v ∈ S := by
    intro v hv
    simp only [M, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and,
      Multiset.mem_map] at hv
    rcases hv with ⟨i, j, rfl⟩
    exact Set.mem_insert_of_mem 0 ⟨(Fin.castLE hm i, j), rfl⟩
  obtain ⟨hbasis, hord⟩ := isAddBasis_of_additive_isAdditiveBasis hM h0 hMS
  have hMcard : M.card = k * d := by
    change (Finset.univ.val.bind fun i : Fin k ↦ Finset.univ.val.map (B' i)).card = k * d
    rw [Multiset.card_bind]
    change ∑ i : Fin k, (Finset.univ.val.map (B' i)).card = k * d
    have hsum : ∑ i : Fin k, (Finset.univ.val.map (B' i)).card = ∑ _i : Fin k, d := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hkpos : 1 ≤ k := Additive.additiveBasisNum_pos (p := p) d
  have hmax : max 1 M.card = k * d := by
    rw [hMcard]
    exact max_eq_right (Nat.mul_le_mul hkpos hd)
  have halm : k ≤ Nat.floor ((p - 1 : ℝ) * Real.log d) + (p - 1) :=
    Additive.additiveBasisNum_le_alm_nat hd
  refine ⟨hbasis, le_trans hord ?_⟩
  rw [hmax]
  exact Nat.mul_le_mul_right d halm

/-! ### 5. Kneser and Pigeonhole Full-Group Coverage -/

/-- Pigeonhole full-group coverage: if `#A + #B > |G|` in a finite abelian group `G`, then
`A + B = Finset.univ`. -/
theorem add_eq_univ_of_finset_card_sum_gt {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A B : Finset G} (h : Fintype.card G < #A + #B) :
    A + B = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  let B' : Finset G := B.image (fun b ↦ x - b)
  have hB'inj : Function.Injective (fun b : G ↦ x - b) := by
    intro b₁ b₂ hEq
    have hsub := congrArg (x - ·) hEq
    simpa [sub_sub_cancel] using hsub
  have hB'card : #B' = #B := Finset.card_image_of_injective B hB'inj
  have hnotdisj : ¬ Disjoint A B' := by
    intro hdisj
    have hunion := Finset.card_union_of_disjoint hdisj
    have hle : #(A ∪ B') ≤ Fintype.card G := Finset.card_le_univ _
    omega
  rw [Finset.not_disjoint_iff] at hnotdisj
  obtain ⟨a, haA, haB'⟩ := hnotdisj
  rcases Finset.mem_image.mp haB' with ⟨b, hbB, hba⟩
  have hsum : a + b = x := by
    rw [← hba]
    abel
  exact Finset.mem_add.mpr ⟨a, haA, b, hbB, hsum⟩

/-- Kneser stabilizer dichotomy in a finite abelian group: if `A` and `B` are nonempty and
`A + B ≠ univ`, then `#(A + B) + #(A + B).addStabilizer ≤ |G|` and `#A + #B ≤ |G|`. -/
theorem kneser_stabilizer_dichotomy_of_fintype {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hne : A + B ≠ Finset.univ) :
    #(A + B) + #(A + B).addStabilizer ≤ Fintype.card G ∧ #A + #B ≤ Fintype.card G := by
  have hAB : (A + B).Nonempty := hA.add hB
  have hdvd_AB : #(A + B).addStabilizer ∣ #(A + B) :=
    Finset.card_addStabilizer_dvd_card hAB
  have hdvd_G : #(A + B).addStabilizer ∣ Fintype.card G := by
    rw [Finset.card_addStabilizer_eq_natCard hAB, ← Nat.card_eq_fintype_card]
    exact ⟨(AddAction.stabilizer G (A + B)).index,
      (AddSubgroup.card_mul_index (AddAction.stabilizer G (A + B))).symm⟩
  have hlt : #(A + B) < Fintype.card G := by
    have hss : A + B ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
    simpa [Finset.card_univ] using Finset.card_lt_card hss
  have hdvd_sub : #(A + B).addStabilizer ∣ Fintype.card G - #(A + B) :=
    Nat.dvd_sub hdvd_G hdvd_AB
  have hle_sub : #(A + B).addStabilizer ≤ Fintype.card G - #(A + B) :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd_sub
  have hstab_le : #(A + B) + #(A + B).addStabilizer ≤ Fintype.card G := by omega
  have hkneser : #A + #B ≤ #(A + B) + #(A + B).addStabilizer :=
    Finset.card_add_card_le_card_add_add_card_stabilizer hA hB
  exact ⟨hstab_le, le_trans hkneser hstab_le⟩

/-- Full-group coverage in a finite abelian group from Følner relative densities summing
strictly above `1`. -/
theorem add_eq_univ_of_fintype_folnerDensity_sum_gt_one {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A B : Finset G}
    (h : 1 < AddCommGroup.folnerRelDensity Finset.univ (A : Set G) +
      AddCommGroup.folnerRelDensity Finset.univ (B : Set G)) :
    A + B = Finset.univ := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hdA : AddCommGroup.folnerRelDensity Finset.univ (A : Set G) =
      (#A : ℝ) / (Fintype.card G : ℝ) := by
    rw [AddCommGroup.folnerRelDensity_def, Finset.coe_univ, Set.inter_univ,
      Set.ncard_coe_finset, Finset.card_univ]
  have hdB : AddCommGroup.folnerRelDensity Finset.univ (B : Set G) =
      (#B : ℝ) / (Fintype.card G : ℝ) := by
    rw [AddCommGroup.folnerRelDensity_def, Finset.coe_univ, Set.inter_univ,
      Set.ncard_coe_finset, Finset.card_univ]
  rw [hdA, hdB, ← add_div, one_lt_div hGpos] at h
  have hnat : Fintype.card G < #A + #B := by exact_mod_cast h
  exact add_eq_univ_of_finset_card_sum_gt hnat

/-- In any abelian group admitting a Følner sequence `Φ`, if `1 / 2 < d̄_Φ(A)` then
`A - A = Set.univ`. -/
theorem sub_eq_univ_of_folnerUpperDensity_gt_half {G : Type*} [AddCommGroup G]
    {Φ : ℕ → Finset G} (hΦ : AddCommGroup.IsFolnerSeq Φ) {A : Set G}
    (hA : 1 / 2 < AddCommGroup.folnerUpperDensity Φ A) :
    A - A = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  by_contra hx
  have hdisj : Disjoint A ((x + ·) '' A) := by
    rw [Set.disjoint_left]
    rintro y hyA ⟨a, haA, rfl⟩
    have hdiff : x = (x + a) - a := by abel
    exact hx (hdiff ▸ Set.sub_mem_sub hyA haA)
  have htend := hΦ.tendsto_folnerRelDensity_image_add_left_sub A x
  have hle_half : AddCommGroup.folnerUpperDensity Φ A ≤ 1 / 2 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hball := (Metric.tendsto_atTop.mp htend) (2 * δ) (by linarith)
    have hev : ∀ᶠ N in atTop,
        AddCommGroup.folnerRelDensity (Φ N) A ≤ 1 / 2 + δ := by
      rw [Filter.eventually_atTop]
      rcases hball with ⟨N₀, hN₀⟩
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hdist := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_lt] at hdist
      have hunion : AddCommGroup.folnerRelDensity (Φ N) A +
          AddCommGroup.folnerRelDensity (Φ N) ((x + ·) '' A) ≤ 1 := by
        rw [← folnerRelDensity_union_eq_of_disjoint (Φ N) hdisj]
        exact AddCommGroup.folnerRelDensity_le_one (Φ N) _
      linarith
    exact AddCommGroup.folnerUpperDensity_le_of_eventually hev
  linarith

/-- In any abelian group admitting a Følner sequence `Φ`, if the Følner relative densities
of `A` and `B` eventually sum to at least `1 + ε` (`ε > 0`), then `A - B = Set.univ`. -/
theorem sub_eq_univ_of_folnerDensity_sum_gt_one {G : Type*} [AddCommGroup G]
    {Φ : ℕ → Finset G} (hΦ : AddCommGroup.IsFolnerSeq Φ) {A B : Set G} {ε : ℝ}
    (hε : 0 < ε)
    (hsum : ∀ᶠ N in atTop,
      1 + ε ≤ AddCommGroup.folnerRelDensity (Φ N) A +
        AddCommGroup.folnerRelDensity (Φ N) B) :
    A - B = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  by_contra hx
  have hdisj : Disjoint A ((x + ·) '' B) := by
    rw [Set.disjoint_left]
    rintro y hyA ⟨b, hbB, rfl⟩
    have hdiff : x = (x + b) - b := by abel
    exact hx (hdiff ▸ Set.sub_mem_sub hyA hbB)
  have htend := hΦ.tendsto_folnerRelDensity_image_add_left_sub B x
  have hclose : ∀ᶠ N in atTop,
      |AddCommGroup.folnerRelDensity (Φ N) ((x + ·) '' B) -
        AddCommGroup.folnerRelDensity (Φ N) B| < ε := by
    rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨N₀, hN₀⟩
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN ↦ ?_⟩
    simpa [Real.dist_eq, sub_zero] using hN₀ N hN
  obtain ⟨N, hNsum, hNclose⟩ := (hsum.and hclose).exists
  have hdiff_lt := (abs_lt.mp hNclose).1
  have hunion : AddCommGroup.folnerRelDensity (Φ N) A +
      AddCommGroup.folnerRelDensity (Φ N) ((x + ·) '' B) ≤ 1 := by
    rw [← folnerRelDensity_union_eq_of_disjoint (Φ N) hdisj]
    exact AddCommGroup.folnerRelDensity_le_one (Φ N) _
  linarith

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

private lemma zmultiples_two_index :
    (AddSubgroup.zmultiples (2 : ℤ)).index = 2 := by
  simp [Int.index_zmultiples]

private lemma zmultiples_three_index :
    (AddSubgroup.zmultiples (3 : ℤ)).index = 3 := by
  simp [Int.index_zmultiples]

/-- Sharpness witness for the spanning hypothesis in `schnirelmann_basis_of_folnerSumset`:
the even integers `2ℤ ⊆ ℤ` have Følner upper density `1 / 2` and syndetic difference set
`2ℤ - 2ℤ = 2ℤ`, yet fail to generate `ℤ` and are not an additive basis. -/
theorem exists_isFolnerSeq_even_int_diffSet_syndetic_addBasis :
    ∃ (Φ : ℕ → Finset ℤ) (A : Set ℤ),
      AddCommGroup.IsFolnerSeq Φ ∧
      AddCommGroup.folnerUpperDensity Φ A = 1 / 2 ∧
      Set.IsAddSyndeticSet (A - A) ∧
      AddSubgroup.closure (A - A) ≠ ⊤ ∧
      ¬ PaperLib.Set.IsAddBasis (A - A) := by
  let H : AddSubgroup ℤ := AddSubgroup.zmultiples (2 : ℤ)
  have : H.FiniteIndex := ⟨by rw [zmultiples_two_index]; decide⟩
  refine ⟨natIocFolnerSeq, (H : Set ℤ), isFolnerSeq_natIocFolnerSeq, ?_, ?_, ?_, ?_⟩
  · have htend := isFolnerSeq_natIocFolnerSeq.tendsto_folnerRelDensity_coset H 0
    have hcos : ((0 : ℤ) + ·) '' (H : Set ℤ) = (H : Set ℤ) := by
      ext z
      simp
    rw [hcos, zmultiples_two_index] at htend
    simpa using AddCommGroup.folnerUpperDensity_eq_of_tendsto htend
  · have hpos : 0 < AddCommGroup.folnerUpperDensity natIocFolnerSeq (H : Set ℤ) := by
      have htend := isFolnerSeq_natIocFolnerSeq.tendsto_folnerRelDensity_coset H 0
      have hcos : ((0 : ℤ) + ·) '' (H : Set ℤ) = (H : Set ℤ) := by
        ext z
        simp
      rw [hcos, zmultiples_two_index] at htend
      rw [AddCommGroup.folnerUpperDensity_eq_of_tendsto htend]
      norm_num
    exact (positiveFolnerDensity_diffSet_syndetic isFolnerSeq_natIocFolnerSeq hpos).1
  · have hdiff : (H : Set ℤ) - (H : Set ℤ) = (H : Set ℤ) := by
      ext z
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact H.sub_mem ha hb
      · intro hz
        exact ⟨z, hz, 0, H.zero_mem, sub_zero z⟩
    rw [hdiff, AddSubgroup.closure_eq]
    intro htop
    have h1 : (1 : ℤ) ∈ H := htop.symm ▸ AddSubgroup.mem_top 1
    rw [AddSubgroup.mem_zmultiples_iff] at h1
    rcases h1 with ⟨k, hk⟩
    simp only [zsmul_eq_mul] at hk
    omega
  · have hdiff : (H : Set ℤ) - (H : Set ℤ) = (H : Set ℤ) := by
      ext z
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact H.sub_mem ha hb
      · intro hz
        exact ⟨z, hz, 0, H.zero_mem, sub_zero z⟩
    rw [hdiff, PaperLib.Set.isAddBasis_iff]
    rintro ⟨h, _, hcov⟩
    have hsub : ∀ n : ℕ, n • (H : Set ℤ) ⊆ (H : Set ℤ) := by
      intro n
      induction n with
      | zero =>
        intro z hz
        simp only [zero_nsmul, Set.mem_zero] at hz
        subst hz
        exact H.zero_mem
      | succ n ih =>
        intro z hz
        rw [succ_nsmul] at hz
        rcases Set.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
        exact H.add_mem (ih ha) hb
    have h1 : (1 : ℤ) ∈ H := hsub h (hcov 1)
    rw [AddSubgroup.mem_zmultiples_iff] at h1
    rcases h1 with ⟨k, hk⟩
    simp only [zsmul_eq_mul] at hk
    omega

/-- Non-vacuity witness for `sub_eq_univ_of_folnerUpperDensity_gt_half` and
`schnirelmann_basis_of_folnerSumset`: the union of two residue classes modulo `3` in `ℤ`
has Følner upper density `2 / 3 > 1 / 2`, hence `A - A = Set.univ` and
`PaperLib.Set.IsAddBasis (A - A)`. -/
theorem exists_set_pos_folnerUpperDensity_diffSet_isAddBasis_int :
    ∃ (Φ : ℕ → Finset ℤ) (A : Set ℤ),
      AddCommGroup.IsFolnerSeq Φ ∧
      1 / 2 < AddCommGroup.folnerUpperDensity Φ A ∧
      A - A = Set.univ ∧
      PaperLib.Set.IsAddBasis (A - A) := by
  let H : AddSubgroup ℤ := AddSubgroup.zmultiples (3 : ℤ)
  have : H.FiniteIndex := ⟨by rw [zmultiples_three_index]; decide⟩
  let A : Set ℤ := ((0 : ℤ) + ·) '' (H : Set ℤ) ∪ ((1 : ℤ) + ·) '' (H : Set ℤ)
  have hdisj : Disjoint (((0 : ℤ) + ·) '' (H : Set ℤ)) (((1 : ℤ) + ·) '' (H : Set ℤ)) := by
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    change a ∈ AddSubgroup.zmultiples (3 : ℤ) at ha
    change b ∈ AddSubgroup.zmultiples (3 : ℤ) at hb
    rw [AddSubgroup.mem_zmultiples_iff] at ha hb
    rcases ha with ⟨k₁, rfl⟩
    rcases hb with ⟨k₂, rfl⟩
    simp only [zsmul_eq_mul] at hba
    omega
  have ht0 := isFolnerSeq_natIocFolnerSeq.tendsto_folnerRelDensity_coset H 0
  have ht1 := isFolnerSeq_natIocFolnerSeq.tendsto_folnerRelDensity_coset H 1
  rw [zmultiples_three_index] at ht0 ht1
  have htA : Tendsto (fun N ↦ AddCommGroup.folnerRelDensity (natIocFolnerSeq N) A)
      atTop (𝓝 (1 / (3 : ℝ) + 1 / (3 : ℝ))) := by
    have hfun : (fun N ↦ AddCommGroup.folnerRelDensity (natIocFolnerSeq N) A) =
        fun N ↦ AddCommGroup.folnerRelDensity (natIocFolnerSeq N) (((0 : ℤ) + ·) '' (H : Set ℤ)) +
          AddCommGroup.folnerRelDensity (natIocFolnerSeq N) (((1 : ℤ) + ·) '' (H : Set ℤ)) := by
      ext N
      exact folnerRelDensity_union_eq_of_disjoint (natIocFolnerSeq N) hdisj
    rw [hfun]
    exact ht0.add ht1
  have hdens : AddCommGroup.folnerUpperDensity natIocFolnerSeq A = 1 / 3 + 1 / 3 :=
    AddCommGroup.folnerUpperDensity_eq_of_tendsto htA
  have hgt : 1 / 2 < AddCommGroup.folnerUpperDensity natIocFolnerSeq A := by
    rw [hdens]
    norm_num
  have huniv : A - A = Set.univ :=
    sub_eq_univ_of_folnerUpperDensity_gt_half isFolnerSeq_natIocFolnerSeq hgt
  refine ⟨natIocFolnerSeq, A, isFolnerSeq_natIocFolnerSeq, hgt, huniv, ?_⟩
  rw [huniv]
  exact PaperLib.Set.isAddBasis_univ

/-- Sharpness witness for additive expansion in `ℤ`: `{0, 1}` expands every finite set by
factor `1`, while no nonempty finite set in `ℤ` expands all finite sets by any factor
strictly exceeding `1`. -/
theorem exists_finset_addExpansion_not_isFolner :
    ∃ D : Finset ℤ, D.Nonempty ∧ HasAddExpansion D 1 ∧
      (∀ c : ℝ, 1 < c → ¬ HasAddExpansion D c) ∧
      (∀ D' : Finset ℤ, D'.Nonempty → ∀ c : ℝ, 1 < c → ¬ HasAddExpansion D' c) := by
  refine ⟨({0, 1} : Finset ℤ), by simp, ?_, ?_, ?_⟩
  · intro F
    rw [one_mul]
    have hsub : F.image ((0 : ℤ) + ·) ⊆ ({0, 1} : Finset ℤ) + F := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      exact Finset.add_mem_add (by simp) hy
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective F (add_right_injective (0 : ℤ))] at hle
    exact_mod_cast hle
  · intro c hc
    exact not_hasAddExpansion_of_isFolnerSeq isFolnerSeq_natIocFolnerSeq (by simp) hc
  · intro D' hD' c hc
    exact not_hasAddExpansion_of_isFolnerSeq isFolnerSeq_natIocFolnerSeq hD' hc

/-- Sharpness witness for full-group coverage in `ZMod 4`: `A = {0, 2}` achieves density sum
`1` without covering `ZMod 4`, whereas `B = {0, 1, 2}` has density sum strictly exceeding
`1` and satisfies `B + B = univ`. -/
theorem exists_fintype_density_half_add_ne_univ :
    ∃ A B : Finset (ZMod 4),
      AddCommGroup.folnerRelDensity Finset.univ (A : Set (ZMod 4)) +
        AddCommGroup.folnerRelDensity Finset.univ (A : Set (ZMod 4)) = 1 ∧
      A + A ≠ Finset.univ ∧
      1 < AddCommGroup.folnerRelDensity Finset.univ (B : Set (ZMod 4)) +
        AddCommGroup.folnerRelDensity Finset.univ (B : Set (ZMod 4)) ∧
      B + B = Finset.univ := by
  let A : Finset (ZMod 4) := {0, 2}
  let B : Finset (ZMod 4) := {0, 1, 2}
  have hdA : AddCommGroup.folnerRelDensity Finset.univ (A : Set (ZMod 4)) =
      (#A : ℝ) / (Fintype.card (ZMod 4) : ℝ) := by
    rw [AddCommGroup.folnerRelDensity_def, Finset.coe_univ, Set.inter_univ,
      Set.ncard_coe_finset, Finset.card_univ]
  have hdB : AddCommGroup.folnerRelDensity Finset.univ (B : Set (ZMod 4)) =
      (#B : ℝ) / (Fintype.card (ZMod 4) : ℝ) := by
    rw [AddCommGroup.folnerRelDensity_def, Finset.coe_univ, Set.inter_univ,
      Set.ncard_coe_finset, Finset.card_univ]
  have hAcard : #A = 2 := by decide
  have hBcard : #B = 3 := by decide
  have hZcard : Fintype.card (ZMod 4) = 4 := ZMod.card 4
  have hAeq : AddCommGroup.folnerRelDensity Finset.univ (A : Set (ZMod 4)) +
      AddCommGroup.folnerRelDensity Finset.univ (A : Set (ZMod 4)) = 1 := by
    rw [hdA, hAcard, hZcard]
    norm_num
  have hBgt : 1 < AddCommGroup.folnerRelDensity Finset.univ (B : Set (ZMod 4)) +
      AddCommGroup.folnerRelDensity Finset.univ (B : Set (ZMod 4)) := by
    rw [hdB, hBcard, hZcard]
    norm_num
  refine ⟨A, B, hAeq, ?_, hBgt, add_eq_univ_of_fintype_folnerDensity_sum_gt_one hBgt⟩
  intro h
  have h1 : (1 : ZMod 4) ∈ A + A := h.symm ▸ Finset.mem_univ (1 : ZMod 4)
  have hno : (1 : ZMod 4) ∉ A + A := by decide
  exact hno h1

end Combinatorics.AdditiveExpansionInterop
